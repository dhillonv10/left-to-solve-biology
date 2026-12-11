# NUMERICS + EXACT: adaptive tiling of [lo, start] by interval certificates with C7 caps (OUT=c7 files).
import subprocess, os, sys, re
start=float(sys.argv[1]); stop=float(sys.argv[2]); w=float(sys.argv[3]) if len(sys.argv)>3 else 0.1
env=dict(os.environ,OUT='c7')
b=start; log=open('../results/tile7.log','a')
def run(cmd,extra={}):
    e=dict(env,**extra); return subprocess.run(cmd,shell=True,capture_output=True,text=True,env=e).stdout
while b>stop+1e-9:
    a=round(max(stop,b-w),4); iv='%g,%g'%(a,b)
    caps=run(f'python3 caps7.py {iv}').strip()
    out=run(f'timeout 2400 python3 sos_interval.py {iv} {caps}')
    m=re.search(r'tau (\S+)',out); tau=float(m.group(1)) if m else -1
    ok=False
    if tau>0.02:
        t=f'{int(tau*500)}/1000'
        for fl in ['1e-6','2e-5','1e-4']:
            if fl!='1e-6': run(f'timeout 2400 python3 sos_interval.py {iv} {caps}',{'MSFLOOR':fl})
            ex=run(f'timeout 3000 python3 exact_interval.py {iv} {t}')
            br=run(f'python3 check_bracket.py {iv}')
            if 'ALL OK True' in ex and 'BRACKET True' in br: ok=True; break
    print(iv,'caps',caps,'tau',tau,'EXACT_OK' if ok else 'FAIL',flush=True); log.write(f'{iv} caps {caps} tau {tau} {"EXACT_OK" if ok else "FAIL"}\n'); log.flush()
    if ok: b=a; w=min(w*1.5,0.5)
    else:
        w=w/2
        if w<0.005: print('STUCK at',b,flush=True); log.write(f'STUCK at {b}\n'); break
