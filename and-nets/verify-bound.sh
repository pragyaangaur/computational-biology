#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
workers=${1:-2}
python3 replay-direct.py
./replay.sh 6
./replay.sh 7
python3 replay-list.py certificates-8.json --workers "$workers"
python3 replay-list.py certificates-9.json --workers "$workers"
python3 replay-list.py certificates-10-partial.json --workers "$workers"
python3 replay-list.py certificates-10-triangle-subcases.json --workers "$workers"
python3 -c 'from coverage import covered_cases; assert len(covered_cases()) == 36'
python3 verify.py ruet-12.json
lean RuetFixedPoint.lean
lean RuetLocalCycles.lean
lean_build=$(mktemp -d)
trap 'rm -rf "$lean_build"' EXIT
lean -o "$lean_build/PositiveClosure.olean" PositiveClosure.lean
LEAN_PATH="$lean_build" lean -o "$lean_build/FiniteReduction.olean" FiniteReduction.lean
LEAN_PATH="$lean_build" lean KernelReduction.lean
LEAN_PATH="$lean_build" lean -o "$lean_build/CycleEncoding.olean" CycleEncoding.lean
lean -o "$lean_build/CircuitEncoding.olean" CircuitEncoding.lean
LEAN_PATH="$lean_build" lean -o "$lean_build/NetworkEncoding.olean" NetworkEncoding.lean
LEAN_PATH="$lean_build" lean -o "$lean_build/CycleAnchor.olean" CycleAnchor.lean
LEAN_PATH="$lean_build" lean Ordering.lean
LEAN_PATH="$lean_build" lean ContextReduction.lean
LEAN_PATH="$lean_build" lean -o "$lean_build/Switching.olean" Switching.lean
LEAN_PATH="$lean_build" lean UnaryNormalization.lean
lean SatEncoding.lean
printf '{"interval": ["11", "12"]}\n'
