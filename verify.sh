#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
case "${1:-}" in
  ''|--core|--offline) ;;
  *) echo 'Usage  bash verify.sh [--core|--offline]' >&2; exit 2 ;;
esac

(
  cd HookLean
  lean --version
  lake build
  lake env lean Audit.lean
  lake env lean Demo.lean
  test "$(lake env lean --run Compute.lean 2,2 3,1 3,1)" = 1
)
if [[ "${1:-}" == --core ]]; then exit 0; fi

(
  cd HookMathlib
  export MATHLIB_NO_CACHE_ON_UPDATE=1
  if [[ "${1:-}" != --offline ]]; then
    # Retrieve exactly the transitive closure of the imported Mathlib modules.
    export MATHLIB_CACHE_DIR="${MATHLIB_CACHE_DIR:-$PWD/.cache}"
    mkdir -p "$MATHLIB_CACHE_DIR"
    imports=$(awk '$1=="import" && $2~/^Mathlib\./ {print $2}
                   $1=="public" && $2=="import" && $3~/^Mathlib\./ {print $3}' HookMathlib/*.lean | LC_ALL=C sort -u)
    test -n "$imports"
    # These are space-free Lean module names.
    # shellcheck disable=SC2086
    lake exe cache get $imports
  fi
  lake build
  lake env lean Audit.lean
)
echo 'Both projects and both axiom audits passed.'

