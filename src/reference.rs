//! A deliberately naive implementation of the filter, used as a test oracle.
//!
//! It stores one `u32` per slot and scans windows slot by slot. Apart from
//! that it follows the same algorithm as the real filter (and as the Lean
//! model in `lean/WindowedCuckoo/Model.lean`, of which it is a
//! transliteration), so after any sequence of operations the two must agree
//! on every result and on every slot.

use std::collections::BTreeMap;

use crate::geometry::Geometry;
use crate::hash::next_rand;

pub(crate) struct Reference {
    pub(crate) geo: Geometry,
    pub(crate) slots: Vec<u32>,
    pub(crate) len: usize,
    pub(crate) max_kicks: u32,
    pub(crate) rng: u64,
    /// Overflow copies of saturated fingerprints: `(first window,
    /// fingerprint) -> count`. (A multiset of items in the Lean model.)
    pub(crate) overflow: BTreeMap<(usize, u32), u32>,
}

impl Reference {
    pub(crate) fn new(geo: Geometry, max_kicks: u32, rng: u64) -> Self {
        Reference {
            geo,
            slots: vec![0; geo.slots],
            len: 0,
            max_kicks,
            rng,
            overflow: BTreeMap::new(),
        }
    }

    fn windows_of(&self, hash: u64) -> (u32, [usize; 2]) {
        let (fp, w0) = self.geo.derive(hash);
        (fp, [w0, self.geo.forward(w0, self.geo.offset(fp))])
    }

    /// The two windows (first, second) of the fingerprint stored in the
    /// occupied slot `position`, recovered from its choice and offset bits.
    fn windows_at(&self, position: usize) -> [usize; 2] {
        let (fp, choice, j) = self.geo.decode(self.slots[position]);
        let current = position - j as usize;
        let offset = self.geo.offset(fp);
        if choice == 0 {
            [current, self.geo.forward(current, offset)]
        } else {
            [self.geo.backward(current, offset), current]
        }
    }

    fn first_empty(&self, w: usize) -> Option<usize> {
        (0..self.geo.l as usize).find(|&j| self.slots[w + j] == 0)
    }

    fn find(&self, w: usize, fp: u32, choice: u32) -> Option<usize> {
        (0..self.geo.l as usize)
            .find(|&j| self.slots[w + j] == self.geo.encode(fp, choice, j as u32))
    }

    fn place(&mut self, fp: u32, windows: [usize; 2]) -> bool {
        for (choice, &w) in windows.iter().enumerate() {
            if let Some(j) = self.first_empty(w) {
                self.slots[w + j] = self.geo.encode(fp, choice as u32, j as u32);
                return true;
            }
        }
        false
    }

    pub(crate) fn contains_hash(&self, hash: u64) -> bool {
        let (fp, windows) = self.windows_of(hash);
        self.find(windows[0], fp, 0).is_some() || self.find(windows[1], fp, 1).is_some()
    }

    pub(crate) fn remove_hash(&mut self, hash: u64) -> bool {
        let (fp, windows) = self.windows_of(hash);
        for (choice, &w) in windows.iter().enumerate() {
            if let Some(j) = self.find(w, fp, choice as u32) {
                // Overflow copies are released before copies in the table.
                match self.overflow.get_mut(&(windows[0], fp)) {
                    Some(count) => {
                        *count -= 1;
                        if *count == 0 {
                            self.overflow.remove(&(windows[0], fp));
                        }
                    }
                    None => self.slots[w + j] = 0,
                }
                self.len -= 1;
                return true;
            }
        }
        false
    }

    pub(crate) fn insert_hash(&mut self, hash: u64) -> bool {
        let (fp, windows) = self.windows_of(hash);
        if self.place(fp, windows) {
            self.len += 1;
            return true;
        }
        let l = self.geo.l as u64;
        // Saturated: every candidate slot already holds a copy of this very
        // item (same fingerprint, same windows). No eviction can make room,
        // so the extra copy is counted on the side, in 32 bits.
        let saturated = (0..2 * l).all(|index| {
            let position = windows[(index / l) as usize] + (index % l) as usize;
            self.slots[position] != 0 && {
                let (slot_fp, _, _) = self.geo.decode(self.slots[position]);
                slot_fp == fp && self.windows_at(position) == windows
            }
        });
        if saturated {
            let count = self.overflow.entry((windows[0], fp)).or_insert(0);
            if *count == u32::MAX {
                return false;
            }
            *count += 1;
            self.len += 1;
            return true;
        }
        let mut fp = fp;
        let mut windows = windows;
        let mut excluded: Option<u64> = None;
        let mut log: Vec<(usize, u32)> = Vec::new();
        for _ in 0..self.max_kicks {
            // One-step lookahead: the first candidate slot (other than the
            // one the carried fingerprint was just evicted from) whose
            // occupant has a free slot in one of its own two windows.
            let direct = (0..2 * l).find(|&index| {
                if excluded == Some(index) {
                    return false;
                }
                let position = windows[(index / l) as usize] + (index % l) as usize;
                let victim_windows = self.windows_at(position);
                self.first_empty(victim_windows[0]).is_some()
                    || self.first_empty(victim_windows[1]).is_some()
            });
            // Otherwise evict a random candidate. The generator only
            // advances in this case.
            let index = match direct {
                Some(index) => index,
                None => {
                    let r = next_rand(&mut self.rng) >> 32;
                    match excluded {
                        None => (r * (2 * l)) >> 32,
                        Some(x) => {
                            let i = (r * (2 * l - 1)) >> 32;
                            if i >= x {
                                i + 1
                            } else {
                                i
                            }
                        }
                    }
                }
            };
            let choice = (index / l) as u32;
            let j = (index % l) as u32;
            let position = windows[choice as usize] + j as usize;
            let victim = self.slots[position];
            assert!(victim != 0, "eviction walk hit an empty slot");
            let victim_windows = self.windows_at(position);
            log.push((position, victim));
            self.slots[position] = self.geo.encode(fp, choice, j);

            let (victim_fp, victim_choice, victim_j) = self.geo.decode(victim);
            if self.place(victim_fp, victim_windows) {
                self.len += 1;
                return true;
            }
            fp = victim_fp;
            windows = victim_windows;
            excluded = Some(victim_choice as u64 * l + victim_j as u64);
        }
        for &(position, previous) in log.iter().rev() {
            self.slots[position] = previous;
        }
        false
    }
}
