#!/bin/bash
# numerics: 2%->0.8% (L3) and 0.8%->0.3% (L4) stages on sub-intervals of [0.0008,0.0075] (caps of [0.0008,0.0075]); memory-capped
export OMP_NUM_THREADS=2 MALLOC_ARENA_MAX=2
C=$(python3 caps7.py 0.0008,0.0075)
box(){ python3 -c "
U,I,E,V,Z=[float(x) for x in '$C'.split(',')]; f=$1
print(','.join('%.6g'%x for x in [U,I*f,E*f**0.5,V*f,Z*f]))"; }
tg(){ python3 -c "
U,I,E,V,Z=[float(x) for x in '$C'.split(',')]; f=$1
print(','.join('%.6g'%x for x in [I*f,Z*f,V*f]))"; }
st(){ ( ulimit -v 4500000; OUT=$1 FLOOR=1e-9 FLOORM=1e-7 timeout 7200 python3 sos_stage_interval.py $2 $(box $3) $(tg $4) 2>&1 | grep -aE "eps|Error|Killed|MemoryError" ); }
for iv in 0.0008,0.00086 0.00086,0.001 0.001,0.0013 0.0013,0.002; do st L3 $iv 0.02 0.008; done
for iv in 0.0008,0.00086 0.00086,0.001 0.001,0.0013 0.0013,0.002 0.002,0.004; do st L4 $iv 0.008 0.003; done
echo LOWCHAIN4_DONE
