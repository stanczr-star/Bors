#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
# Do not overwrite or modify the original published Lean source.
cp 'RAR-TOV-with-Appendix-B 8.lean' RARTOVBase.lean
lake update
lake exe cache get
lake env lean --version
lake build RARTOVBase AppendixC PhysicalBridge 2>&1 | tee build.log
# Audit the source again explicitly; print transitive axiom dependencies.
lake env lean RARTOVBase.lean 2>&1 | tee base-audit.log
lake env lean AppendixC.lean 2>&1 | tee appendix-c-audit.log
lake env lean PhysicalBridge.lean 2>&1 | tee physical-bridge-audit.log
python3 scripts/check_audit.py base-audit.log appendix-c-audit.log physical-bridge-audit.log
