#!/bin/sh
# Verify all eight modules against the recorded revision of Mathlib.
set -eu
if [ "$#" -ne 1 ]; then
  echo "Usage: sh replay.sh PATH_TO_MATHLIB" >&2
  exit 2
fi
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd -- "$1"
revision=$(git rev-parse HEAD)
if [ "$revision" != "0df444a360eaa60ab8c11dca51a86af692955474" ]; then
  echo "Expected Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, found $revision" >&2
  exit 1
fi
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export LEAN_PATH="$build"
lake env lean --version
echo "$revision"
for module in PrefixCylinder ThetaTail Ramanujan ExactGaps BoundaryGaps OddGaps EvenGaps BalaDigits
do
  echo "Building $module with -t 0 and warnings as errors"
  lake env lean -t 0 -DwarningAsError=true -R "$src" -o "$build/$module.olean" "$src/$module.lean"
  echo "Checking $module"
  lake env leanchecker "$module"
  echo "$module passed leanchecker."
done
