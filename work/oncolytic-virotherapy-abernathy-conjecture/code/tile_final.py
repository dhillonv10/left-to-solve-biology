# NUMERICS: final-stage (deg-4 Lyapunov) tiling inside one stage interval [A,B] whose stage-1 certificate
# shrinks the region to factor f (I,V,Z x f; E x sqrt f). Caps fixed for the whole stage interval.
import subprocess, os, sys, re
A=float(sys.argv[1]); B=float(sys.argv[2]); f=float(sys.argv[3]); w=float(sys.argv[4]); tag=sys.argv[5]
C=subprocess.run(f'python3 caps7.py {A},{B}',shell=True,capture_output=True,text=True).stdout.strip()
UC,IC,EC,VC,ZC=[float(x) for x in C.split(',')]
caps=','.join('%.6g'%x for x in [UC,IC*f,EC*f**0.5,VC*f,ZC*f])
env=dict(os.environ,OUT='fm',M0FLOOR='0',MSFLOOR='0',CENTER=os.environ.get('TCEN','0.3'))
b=float(sys.argv[6]) if len(sys.argv)>6 else B; log=open(f'../results/tile_final_{tag}.log','a'); log.write(f'# stage [{A},{B}] f={f} caps {caps}\n')
while b>A+1e-12:
    a=float('%.4g'%max(A,b-w)); iv='%.6g,%.6g'%(a,b)
    out=subprocess.run(f'timeout 5400 python3 sos_interval4m.py {iv} {caps}',shell=True,capture_output=True,text=True,env=env).stdout
    m=re.search(r'tau (\S+)',out); tau=float(m.group(1)) if m else -1
    ok=False
    mt=re.search(r'minM0 (\S+) minMs (\S+)',out)
    if tau>0.05 and mt and min(float(mt.group(1)),float(mt.group(2)))>1e-6:
        ex=subprocess.run(f'timeout 5400 python3 exact_interval4m.py {iv}',shell=True,capture_output=True,text=True,env=env).stdout
        ok='ALL OK True' in ex
    line=f'{iv} caps {caps} tau {tau} {"EXACT_OK" if ok else "FAIL"} | {out.strip()[-80:]}'
    print(line,flush=True); log.write(line+'\n'); log.flush()
    if ok: b=a; w=min(w*2,(b-A) if b>A else w)
    else:
        w=w/2
        if w<b*0.002: log.write(f'STUCK at {b}\n'); print('STUCK',b); break
log.write('DONE\n')
