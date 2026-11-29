#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
lab=$(CDPATH='' cd -- "$src/../../.." && pwd)
if [ -d "$lab/verification/lean-4.33.1-linux/bin" ]; then
  PATH="$lab/verification/lean-4.33.1-linux/bin:$PATH"
  export PATH
fi
statement=${STATEMENT_SOURCE:-$lab/catalogue/v2/continuous-1840/official/oeis-a372368.lean}
printf '%s  %s\n' dd9c2206d61f280d46958adefaa116152f02708b63d565270ddeaaf80aab6e7d "$statement" | sha256sum -c -
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cd "${MATHLIB_DIR:-$lab/verification/mathlib4-33}"
if [ -n "${MERTENS_BUILD:-}" ]; then
  mertens=$(CDPATH='' cd -- "$MERTENS_BUILD" && pwd)
else
  mertens="$build/analytic"
  python3 "$src/../density-lean/replay.py" --build "$mertens" --mathlib "$PWD" --lean-bin "$(dirname "$(command -v lean)")"
fi
LEAN_PATH="$build:$mertens"
export LEAN_PATH
lean --version
git rev-parse HEAD
mkdir "$build/OMAStatements"
module="$build/OMAStatements/S_oeis_a372368.lean"
# Retain every upstream byte through the definitions of the sequence and a(n).
# Exclude the unproved downstream conjecture so every compiler warning is fatal.
python3 - "$statement" "$module" <<'PY'
from pathlib import Path
import sys
source = Path(sys.argv[1]).read_bytes()
prefix, rest = source.split(b'\ntheorem main :', 1)
assert rest.endswith(b'end OMA.S_oeis_a372368\n')
Path(sys.argv[2]).write_bytes(prefix + b'\nend OMA.S_oeis_a372368\n')
PY
for mod in FunnelBase PrimeBarrier FirstPrime RowCoverage TriangularRange DensityCount FunnelDensity; do
  cp "$src/$mod.lean" "$build/$mod.lean"
done
for mod in OMAStatements/S_oeis_a372368 FunnelBase PrimeBarrier FirstPrime RowCoverage TriangularRange DensityCount FunnelDensity; do
  lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean"
done
lake env leanchecker FunnelDensity
echo 'leanchecker passed FunnelDensity'
