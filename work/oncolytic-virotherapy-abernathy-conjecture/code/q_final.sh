#!/bin/bash
# master queue: wait for build_K, then stage files, final keys, then mains (generated on the fly). One big Lean job at a time.
export PATH=$HOME/.elan/bin:$PATH; SP=/tmp/claude-0/s/476360085920/scratchpad
while pgrep -f build_K.sh >/dev/null; do sleep 60; done
comp(){ f=$1; [ -f $SP/$f.olean ] && grep -q "^OK $f" ../results/q_final.log 2>/dev/null && return
  echo "== $f $(date -u +%T)"; TO=7200 NL=40 ./lc.sh ../lean/$f.lean >/dev/null; grep -q error $SP/$f.out && echo "ERR $f" || echo "OK $f"; }
for f in SB1_0p01_0p03 SC1_0p0075_0p01215; do comp $f; done
declare -A ST=( [A]="0.03,0.118 A1" [B]="0.01,0.03 B1" [C]="0.0075,0.01215 C1" )
for T in A B C; do for iv in $(grep EXACT_OK ../results/tile_final_$T.log | awk '{print $1}'); do
  tag=$(echo $iv | tr ',.' '_p'); comp F$tag
  python3 gen_lean_main_final.py $iv ${ST[$T]} > /dev/null 2>&1 || { echo "GEN_ERR MF$tag"; continue; }
  comp MF$tag
done; done
echo "QFINAL_DONE $(date -u +%T)"
