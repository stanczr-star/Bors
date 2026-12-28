#!/usr/bin/env bash
# Run from any directory. The legacy verification scripts remain independent.
set -euo pipefail
cd "$(dirname "$0")/.."
out=.lake/cmp-audit
mkdir -p "$out"
# Do not leave a successful report from a previous run after a failure.
rm -f "$out"/{build.log,statements.log,sharp-statements.log,examples.log,cache.log,toolchain.log,discovery.log,axioms.log,audit.log,mathlib-imports.txt,theorems.tsv,Discover.lean,AuditCMP.lean}

original='RAR-TOV-with-Appendix-B 8.lean'
if [[ -f "$original" ]]; then
    if [[ -e RARTOVBase.lean ]]; then
        if ! cmp -s -- "$original" RARTOVBase.lean; then
            echo "RARTOVBase.lean differs from $original. Both files left untouched." >&2
            exit 1
        fi
    else
        cp -- "$original" RARTOVBase.lean
    fi
elif [[ ! -f RARTOVBase.lean ]]; then
    echo "Missing $original and RARTOVBase.lean." >&2
    exit 1
fi

export MATHLIB_NO_CACHE_ON_UPDATE=1
if [[ ! -f lake-manifest.json ]]; then
    lake update
fi
lake env lean --version 2>&1 | tee "$out/toolchain.log"
python3 scripts/check_cmp.py imports > "$out/mathlib-imports.txt"
mapfile -t imports < "$out/mathlib-imports.txt"
(( ${#imports[@]} > 0 )) || exit 1
lake exe cache get "${imports[@]}" 2>&1 | tee "$out/cache.log"
lake build KineticCMP 2>&1 | tee "$out/build.log"
lake env lean -DwarningAsError=true tests/CMPExamples.lean 2>&1 | tee "$out/examples.log"
lake env lean -DwarningAsError=true tests/GlobalExamples.lean 2>&1 | tee -a "$out/examples.log"
lake env lean -DwarningAsError=true tests/SharpExamples.lean 2>&1 | tee -a "$out/examples.log"
echo "PASS: 22 applications (4 original, 7 global, 11 sharp slope and comparison)." | tee -a "$out/examples.log"
lake env lean -DwarningAsError=true tests/GlobalStatements.lean > "$out/statements.log" 2>&1 || { cat "$out/statements.log"; exit 1; }
lake env lean -DwarningAsError=true tests/SharpStatements.lean > "$out/sharp-statements.log" 2>&1 || { cat "$out/sharp-statements.log"; exit 1; }
python3 scripts/check_cmp.py audit 2>&1 | tee "$out/audit.log"
