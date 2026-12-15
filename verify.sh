#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
case "${1:-}" in
  ''|--core|--offline) ;;
  *) echo 'Usage  bash verify.sh [--core|--offline]' >&2; exit 2 ;;
esac

(
  cd HookLean
  lean --version
  lake --no-cache build HookLean carry
  lake --no-cache env lean Audit.lean
  lake --no-cache env lean Demo.lean
  test "$(lake --no-cache env lean --run Compute.lean 2,2 3,1 3,1)" = 1
  test "$(.lake/build/bin/carry 2,2 3,1 3,1)" = 1
  test "$(.lake/build/bin/carry --tree 1,0/1,0 3,1 3,1)" = 1
  test "$(.lake/build/bin/carry 3,2,1 2,0/2,0)" = '[1, 2, 4, 4, 2, 1]'
  echo 'Core proofs and calculator checks passed.'
)
if [[ "${1:-}" == --core ]]; then exit 0; fi

(
  cd HookMathlib
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  if [[ "${1:-}" != --offline ]]; then
    # Retrieve exactly the transitive closure of the imported Mathlib modules.
    export MATHLIB_CACHE_DIR="${MATHLIB_CACHE_DIR:-$PWD/.cache}"
    mkdir -p "$MATHLIB_CACHE_DIR"
    imports=$(lake --no-cache env lean --run CacheImports.lean)
    test -n "$imports"
    # The names are printed one per line, including imports through Tau Ceti.
    mapfile -t roots <<< "$imports"
    lake --no-cache exe cache get "${roots[@]}"
  fi
  lake --no-cache build
  lake --no-cache env lean Audit.lean
  # Keep the reader's index in sync without printing every statement.
  lake --no-cache env lean Inspect.lean | sed -n '/depends on axioms/p; /error:/p'
)
echo 'Both projects and both axiom audits passed.'

