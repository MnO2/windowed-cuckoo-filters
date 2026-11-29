/-
# Windowed cuckoo filter: verified model

* `Model`    – executable model of the filter (mirrors `src/reference.rs`)
* `Arith`    – window arithmetic modulo an arbitrary number of windows
* `Basic`    – well-formedness invariant and the abstract view `count`
* `Spec`     – correctness of lookup, insertion (incl. rollback) and removal
* `Trace`    – no false negatives over arbitrary operation sequences
* `Encoding` – the bit layout of slots
* `Concrete` – the concrete hash arithmetic of `src/geometry.rs`
* `Swar`     – the bit-parallel window operations of `src/swar.rs`
* `Audit`    – axiom audit of the headline theorems
-/
import WindowedCuckoo.Model
import WindowedCuckoo.Arith
import WindowedCuckoo.Basic
import WindowedCuckoo.Spec
import WindowedCuckoo.Trace
import WindowedCuckoo.Encoding
import WindowedCuckoo.Concrete
import WindowedCuckoo.Swar
import WindowedCuckoo.Audit
