#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
workers=${1:-2}
./replay.sh 6
./replay.sh 7
python3 replay-list.py certificates-8.json --workers "$workers"
python3 replay-list.py certificates-9.json --workers "$workers"
python3 verify.py ruet-12.json
lean RuetFixedPoint.lean
lean RuetLocalCycles.lean
lean_build=$(mktemp -d)
trap 'rm -rf "$lean_build"' EXIT
lean -o "$lean_build/PositiveClosure.olean" PositiveClosure.lean
LEAN_PATH="$lean_build" lean FiniteReduction.lean
LEAN_PATH="$lean_build" lean KernelReduction.lean
LEAN_PATH="$lean_build" lean ContextReduction.lean
LEAN_PATH="$lean_build" lean Switching.lean
lean SatEncoding.lean
printf '{"interval": ["10", "12"]}\n'
