SP=/tmp/claude-0/s/476360085920/scratchpad
for iv in $(grep EXACT_OK ../results/tile7.log | awk '{print $1}'); do
  tag=J$(echo $iv | tr ',' '_' | tr '.' 'p')
  if [ -f $SP/M$tag.olean ] && ! grep -q error $SP/M$tag.out 2>/dev/null; then continue; fi
  echo "== $iv"
  OUT=c7 python3 gen_lean_interval.py $iv 2>&1 | tail -1
  ./lc.sh ../lean/$tag.lean
  python3 gen_lean_interval_main7.py $iv 2>&1 | tail -1
  NL=40 ./lc.sh ../lean/M$tag.lean
done
