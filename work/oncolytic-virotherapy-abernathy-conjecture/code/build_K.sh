# degree-4 pipeline: exact rounding -> key K*.lean -> main MK*.lean, sequential (key compile ~11 GB RAM)
export PATH=$HOME/.elan/bin:$PATH
SP=/tmp/claude-0/s/476360085920/scratchpad
for iv in $(grep " OK" ../results/tile4.log | awk '{print $1}'); do
  tag=K$(echo $iv | tr ',' '_' | tr '.' 'p')
  if [ -f $SP/M$tag.olean ] && ! grep -q error $SP/M$tag.out 2>/dev/null; then continue; fi
  echo "== $iv $(date -u +%T)"
  if [ ! -f ../results/exact_intervald4_$(echo $iv | tr ',' '_').pkl ]; then
    OUT=d4 python3 exact_interval4.py $iv 2>&1 | tail -2
  fi
  [ -f ../results/exact_intervald4_$(echo $iv | tr ',' '_').pkl ] || { echo "EXACT_FAIL $iv"; continue; }
  OUT=d4 python3 gen_lean_interval4.py $iv 2>&1 | tail -1
  TO=7200 NL=20 ./lc.sh ../lean/$tag.lean
  grep -q error $SP/$tag.out && { echo "KEY_ERR $iv"; continue; }
  python3 gen_lean_interval_main4.py $iv 2>&1 | tail -1
  NL=40 ./lc.sh ../lean/M$tag.lean
  grep -q error $SP/M$tag.out && echo "MAIN_ERR $iv" || echo "LEAN_OK $iv"
done
echo BUILD_K_DONE
