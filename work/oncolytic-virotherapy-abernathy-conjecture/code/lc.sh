# compile one Lean file of the run (copied into the repo root), olean to scratchpad
export PATH=$HOME/.elan/bin:$PATH
RT=/home/user/lefttosolve-bio/left-to-solve-biology; SP=/tmp/claude-0/s/476360085920/scratchpad
f=$1; b=$(basename $f .lean)
cp $f $RT/$b.lean
(cd $RT && LEAN_PATH=$(lake env printenv LEAN_PATH):$SP timeout ${TO:-3600} lake env lean -o $SP/$b.olean $b.lean > $SP/$b.out 2>&1; echo "exit $?")
rm -f $RT/$b.lean
grep -A12 "error" $SP/$b.out | cut -c1-400 | head -${NL:-60}
