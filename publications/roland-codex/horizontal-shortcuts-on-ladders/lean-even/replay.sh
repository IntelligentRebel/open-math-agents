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
cp "$src/EvenWindow.lean" "$src/EvenOfficial.lean" "$build/"
cd "$MATHLIB_DIR"
lake env lean -t 0 -R "$build" -o "$build/OMAStatements/S_arxiv_2010_11023.olean" "$build/OMAStatements/S_arxiv_2010_11023.lean"
for mod in EvenWindow EvenOfficial; do
  lake env lean -t 0 -DwarningAsError=true -R "$build" -o "$build/$mod.olean" "$build/$mod.lean" > "$build/$mod.log"
  cat "$build/$mod.log"
done
for lemma in collision_of_even_span collision_with_tails official_even_collision resolving_set_lower; do
  grep -hFx "'EvenChord.$lemma' depends on axioms: [propext, Classical.choice, Quot.sound]" "$build/EvenWindow.log" "$build/EvenOfficial.log" >/dev/null
done
for mod in EvenWindow EvenOfficial; do
  lake env leanchecker "$mod"
  echo "Independent kernel replay passed for $mod"
done
