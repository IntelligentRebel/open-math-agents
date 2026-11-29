#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
lab=$(CDPATH='' cd -- "$src/../../.." && pwd)
if [ -d "$lab/verification/lean-4.33.1-linux/bin" ]; then
  PATH="$lab/verification/lean-4.33.1-linux/bin:$PATH"
  export PATH
fi
statement=${STATEMENT_SOURCE:-$lab/catalogue/v2/continuous-1740-frontier/official/oeis-a381161.lean}
reduction=${REDUCTION_SOURCE:-$src/../reduction/reductions/oeis-a381161.R1.lean}
printf '%s  %s\n' 0ae9c71e01397d1c5c6fa76a0b0646b8fd8076e0a453413a7b34a8fad8810d95 "$statement" | sha256sum -c -
printf '%s  %s\n' 4b31f3b234ab6f6d95d1ce8e80d66a9fb31d0d092253ee2b9f68012c6760f174 "$reduction" | sha256sum -c -
cd "${MATHLIB_DIR:-$lab/verification/mathlib4-33}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
LEAN_PATH="$build${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_PATH
lean --version
git rev-parse HEAD
mkdir "$build/OMAStatements" "$build/OMAReductions"
cp "$statement" "$build/OMAStatements/S_oeis_a381161.lean"
cp "$reduction" "$build/OMAReductions/R_oeis_a381161_R1.lean"
cp "$src/proofs/oeis-a381161.R1.H2.lean" "$build/StepProof.lean"
cat >> "$build/StepProof.lean" <<'LEAN'

example : _root_.OMA.R_oeis_a381161_R1.H2 := _root_.OMA.solution
#print axioms OMA.solution
LEAN
lake env lean -t 0 -R "$build" -o "$build/OMAStatements/S_oeis_a381161.olean" "$build/OMAStatements/S_oeis_a381161.lean"
for mod in OMAReductions/R_oeis_a381161_R1 StepProof; do
  lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
lake env leanchecker StepProof
echo 'leanchecker passed StepProof'
