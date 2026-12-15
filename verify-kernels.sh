#!/usr/bin/env bash
# Optional second pass on Linux with Bubblewrap, after the initial build.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export LEAN_ABORT_ON_PANIC=1
bash verify.sh --offline
cd HookMathlib
echo 'Replaying the two libraries against their imports.'
lake --no-cache env leanchecker HookLean HookMathlib
proofs=$(mktemp "${TMPDIR:-/tmp}/hook-proofs.XXXXXXXXXX")
trap 'rm -f -- "$proofs"' EXIT
lake --no-cache env lean --run ExportProofs.lean > "$proofs"
test -s "$proofs"
lake --no-cache check --paranoid --from-export "$proofs"
echo 'All six checkers accepted the exported declarations and their dependencies.'
