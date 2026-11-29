#!/bin/sh
set -eu
: "${MATHLIB_DIR:?Set to the pinned Mathlib checkout with compiled dependencies}"
: "${LEAN_BIN:?Set to the Lean 4.33.1 bin directory}"
: "${STATEMENT:?Set to the upstream statements/arxiv-2010.11023.lean}"
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
test "$(sha256sum "$STATEMENT" | cut -d' ' -f1)" = 7b7234fe172000b1cdb108e467ac3f2d9b7d3e7b445310fd342835c5b2282223
src=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
export PATH="$LEAN_BIN:$PATH" LEAN_PATH="$build"
lean --version | grep -F 'version 4.33.1'
mkdir "$build/OMAStatements"
cp "$STATEMENT" "$build/OMAStatements/S_arxiv_2010_11023.lean"
cp "$src/FiniteWindow.lean" "$build/"
cd "$MATHLIB_DIR"
lake env lean -t 0 -R "$build" -o "$build/OMAStatements/S_arxiv_2010_11023.olean" "$build/OMAStatements/S_arxiv_2010_11023.lean"
lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/FiniteWindow.olean" "$build/FiniteWindow.lean"
lake env leanchecker FiniteWindow
