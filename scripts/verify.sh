#!/bin/sh
# Rebuilds and re-checks everything:
#   1. the Lean proofs, the axiom audit and the executable model,
#   2. the Rust unit, integration and doc tests,
#   3. the differential test of the Rust filter against the Lean model.
set -eu
cd "$(dirname "$0")/.."

echo "== Lean: proofs, axiom audit, model executable"
(cd lean && lake build)

echo "== Rust: tests (including the differential test against the Lean model)"
WCF_REQUIRE_LEAN_MODEL=1 cargo test --release

echo "== OK"
