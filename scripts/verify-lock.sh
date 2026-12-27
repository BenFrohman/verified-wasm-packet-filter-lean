#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/verify_truth_gate.py --require-locked
lake build
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake env lean VerifiedWasmFilter/VerifyAxioms.lean > "$log"
python3 scripts/verify_truth_gate.py --require-locked --axiom-log "$log"
