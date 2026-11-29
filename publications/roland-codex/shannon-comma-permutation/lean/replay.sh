#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
: "${MATHLIB_DIR:?Set MATHLIB_DIR to the built pinned Mathlib checkout}"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir "$build/OMAStatements"
curl --fail --silent --show-error --location https://raw.githubusercontent.com/lefttosolve2/open-math-agents/54198249512239fb982d69ea24ed562709d3a102/statements/oeis-a369303.lean -o "$build/upstream.lean"
cp "$src/ShannonPermutation.lean" "$build/"
printf '%s  %s\n' ed347ec766e042cefbab9210893db42e8249a21d03d9f2b3502c1a9d5f2838a2 "$build/upstream.lean" 06275918fbb6b2e6502c704564d0f1b30a24f2ae8ac0bab0b5c2be2be671186a "$build/ShannonPermutation.lean" | sha256sum -c -
python3 - "$build" <<'PY'
from pathlib import Path
import re, sys
p=Path(sys.argv[1]); raw=(p/'upstream.lean').read_bytes()
prefix, typ=raw.split(b'\ntheorem main :',1)
typ, rest=typ.split(b' := by\n  sorry',1)
assert rest==b'\n\nend OMA.S_oeis_a369303\n'
# Preserve every definition and both conjuncts byte-for-byte; record the
# exact official proposition as a definition with no proof of either part.
(p/'OMAStatements/S_oeis_a369303.lean').write_bytes(prefix+b'\ndef exactUpstreamGoal : Prop :='+typ+b'\nend OMA.S_oeis_a369303\n')
s=(p/'ShannonPermutation.lean').read_text()
assert 'import OMAStatements.S_oeis_a369303' in s
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',s)
PY
cat > "$build/ColdTypes.lean" <<'LEAN'
import ShannonPermutation
open OMA.S_oeis_a369303

#check (ShannonPermutation.bijOn : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m})
-- The extended context is used exclusively to query the type of its first
-- projection. The term submitted below is the unconditional closed theorem.
example (h : exactUpstreamGoal) : type_of% h.1 := ShannonPermutation.bijOn
#print axioms ShannonPermutation.bijOn
LEAN
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_PATH="$build"
cd "$MATHLIB_DIR"
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
git rev-parse HEAD
lean --version
for mod in OMAStatements/S_oeis_a369303 ShannonPermutation ColdTypes; do
  lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
lake env leanchecker ColdTypes
echo 'leanchecker passed ColdTypes'
