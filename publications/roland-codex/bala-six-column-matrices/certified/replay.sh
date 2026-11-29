#!/bin/sh
set -eu
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
if [ -z "${MATHLIB_DIR:-}" ]; then
    lab=$(CDPATH='' cd -- "$src/../../.." && pwd)
    MATHLIB_DIR="$lab/verification/mathlib4-33"
    export PATH="$lab/verification/lean-4.33.1-linux/bin:$PATH"
fi
python3 "$src/check-source.py" "$@"
cd "$MATHLIB_DIR"
test "$(git rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
mkdir "$build/OMAStatements"
export LEAN_PATH="$build"
lean --version
git rev-parse HEAD
for mod in OMAStatements/S_oeis_a172572 EdgeResidues BinaryBlocks BinaryExceptional ArrayProfiles OddProfile
do
    lake env lean -t 0 -DwarningAsError=true -R "$src" -o "$build/$mod.olean" "$src/$mod.lean"
    name=$(echo "$mod" | tr / .)
    lake env leanchecker "$name"
    echo "$name passed leanchecker."
done
