#!/usr/bin/env bash
# Run from any directory in a checkout with the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")/.."
if (( $# > 1 )) || [[ $# == 1 && $1 != --wfail ]]; then
  echo "usage: bash scripts/check.sh [--wfail]" >&2
  exit 2
fi
export LAKE_ARTIFACT_CACHE=false
lake build --wfail
lake env lean -DwarningAsError=true Verify.lean | python3 -I scripts/check_axioms.py
