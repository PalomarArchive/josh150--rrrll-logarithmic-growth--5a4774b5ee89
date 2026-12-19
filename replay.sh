#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version | grep -F 'Lean (version 4.37.0,'
test "$(cat lean-toolchain)" = leanprover/lean4:v4.37.0
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp *.lean lakefile.toml lake-manifest.json lean-toolchain comparator.json "$work/"
cd "$work"
unset LEAN_PATH LEAN_SRC_PATH
export LEAN_NUM_THREADS=1
# Check the statement copy against the physical walk and the proved wrappers.
sed '/^theorem inside/,$d' Plane.lean > model
head -n "$(wc -l < model)" Challenge.lean | cmp model -
sed -n '/^namespace Blank/,/^end Blank/p' Solution.lean |
 sed -E 's/by exact Ant\.[a-zA-Z]+ T h/by sorry/' > targets
sed -n '/^namespace Blank/,/^end Blank/p' Challenge.lean | cmp targets -
echo 'Physical definitions and target signatures match.'
for u in Search Root0 Root1 Check Debit Example Plane Traffic Upper Raw Reduce Visible Packed Geometry Debt Entry Stay Blocks Runs Main Order Solution; do
 echo "Checking $u"
 LEAN_PATH=. lean -j1 -s65536 -o "$u.olean" "$u.lean" > result 2>&1 || { cat result; exit 1; }
 cat result
 cat result >> all-results
 if grep -Eq 'sorryAx|warning:|error:|Lean.ofReduceBool' result; then exit 1; fi
done
for t in Worm.root0 Worm.root1 Worm.root; do
 grep -Fx "'$t' does not depend on any axioms" all-results >/dev/null
done
for t in Ant.logarithmicGrowth Ant.binaryOrder Blank.logarithmicGrowth Blank.binaryOrder; do
 grep -Fx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" all-results >/dev/null
done
lean Challenge.lean > result 2>&1 || { cat result; exit 1; }
cat result
test "$(grep -c 'declaration uses .sorry.' result)" = 2
test "$(grep -c warning: result)" = 2
echo 'Clean replay passed with two intentional Challenge holes.'
