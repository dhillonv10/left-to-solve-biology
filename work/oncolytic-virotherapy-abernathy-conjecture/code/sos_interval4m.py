# NUMERICS: interval certificate with W = Vol(U) + P(s), P of degree DEG (2..DEG), shared over the N-interval.
# Same corner scheme as sos_interval.py: shared P and multipliers sigma_k, one sigma0 per (N,p)-corner.
import numpy as np, sympy as sp, cvxpy as cp, sys, mpmath as mp, pickle, itertools, os
R=sp.Rational
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
a,b=[R(x) for x in sys.argv[1].split(',')]; UC,IC,EC,VC,ZC=[R(x) for x in sys.argv[2].split(',')]
DEG=int(os.environ.get('DEG','4')); OUT=os.environ.get('OUT','fm')
Np,pp=sp.symbols('N p'); Eof=c*pp/dE; Vof=(Np+al*dI*pp)/dV; Uof=1-pp-Vof-Eof; h=sp.expand(Uof*Vof-pp*(g*Eof+dI))
mp.mp.dps=40
def root(N):
    f=sp.lambdify(pp,h.subs(Np,N),'mpmath'); pmax=(1-N/dV)/(1+al*dI/dV+c/dE)
    return mp.findroot(f,(mp.mpf(1e-15),mp.mpf(str(float(pmax)))*mp.mpf('0.999999')),solver='bisect')
pa,pb=root(a),root(b)
Ns=[a+(b-a)*R(k,40) for k in range(41)]
dev=[float(root(N)-(pa+(pb-pa)*float((N-a)/(b-a)))) for N in Ns]
w=max(abs(min(dev)),abs(max(dev)))*1.5+1e-12*float(pa)
lo=min(min(dev),0)-0.25*w; hi=max(max(dev),0)+0.25*w
sig=lambda x: R('%.14e'%x)
pa_r,pb_r,lo_r,hi_r=sig(float(pa)),sig(float(pb)),sig(lo),sig(hi)
l1=lambda N: pa_r+(pb_r-pa_r)*(N-a)/(b-a)+lo_r
l2=lambda N: pa_r+(pb_r-pa_r)*(N-a)/(b-a)+hi_r
corners=[(a,l1(a)),(a,l2(a)),(b,l1(b)),(b,l2(b))]
Cap=[UC,IC,EC,VC]; S=sp.symbols('s0:4'); d=[Cap[k]*S[k] for k in range(4)]
def mons(hi_,lo_=0): return [m for m in itertools.product(range(hi_+1),repeat=4) if lo_<=sum(m)<=hi_]
mono=lambda m: sp.prod([S[k]**m[k] for k in range(4)])
def coeffs(e):
    q=sp.Poly(sp.expand(e),*S); return {mm:float(v) for mm,v in zip(q.monoms(),q.coeffs())}
Pm=mons(DEG,2); pc=cp.Variable(len(Pm)); tv=cp.Variable()
cons=[cp.abs(pc)<=100]
mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EPS=R(1,10000)
i0=lambda L: L*UC*VC/(c-dE*L)
eE=[c*p/dE for (N,p) in corners]; elo,ehi=min(eE),max(eE)
top=DEG+1 if (DEG+1)%2==0 else DEG+2
B0=[m for m in mons(top//2,1) if sum(m)<top//2 or m[2]>=1]; Bk=mons((top-1)//2,1)
NG=10+len(LAMS)+1
Ms=[cp.Variable((len(Bk),len(Bk)),symmetric=True) for _ in range(NG)]
MSF=float(os.environ.get('MSFLOOR','1e-6')); cons+=[M>>MSF*np.eye(len(Bk)) for M in Ms]
NORM=[]; M0s=[]; EQ=[]
for (N,p) in corners:
    x0=[v.subs({pp:p,Np:N}) for v in [Uof,pp,Eof,Vof]]
    X=[x0[k]+d[k] for k in range(4)]; U,I,E,V=X; us=sum(d)
    Fd=[-(U)*us, x0[0]*d[3]+x0[3]*d[0]+d[0]*d[3]-x0[1]*d[2]-x0[2]*d[1]-d[1]*d[2]-dI*d[1], c*d[1]-dE*d[2], al*dI*d[1]-dV*d[3]]
    T={}
    for mm,v in coeffs(d[0]*us).items(): T[mm]=T.get(mm,0)+v
    for i,m in enumerate(Pm):
        e=sum(sp.diff(mono(m),S[k])*Fd[k]/Cap[k] for k in range(4))
        for mm,v in coeffs(e).items(): T[mm]=T.get(mm,0)-v*pc[i]
    for bm in B0:
        mm=tuple(2*x for x in bm); T[mm]=T.get(mm,0)-1e-2*tv
    G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*N/dV,VC-V,E-139*(V-N/dE)+EPS,1+EPS-U-I-mu*E]+[E-L*(I-i0(L))+EPS for L in LAMS]+[ZC-I-((elo+ehi)*x0[2]-((elo+ehi)/2)**2+2*x0[2]*d[2]+d[2]**2)/(2*c)]
    Gc=[coeffs(x) for x in G]
    if not NORM: NORM.extend(R('%.3e'%max(abs(u) for u in gc.values())) for gc in Gc)
    Gc=[{m:v/float(nk) for m,v in gc.items()} for gc,nk in zip(Gc,NORM)]
    M0=cp.Variable((len(B0),len(B0)),symmetric=True); M0s.append(M0); cons.append(M0>>float(os.environ.get('M0FLOOR','0'))*np.eye(len(B0)))
    ex={}
    def add(m,e): ex[m]=ex.get(m,0)+e
    for i,ma in enumerate(B0):
        for j,mb in enumerate(B0): add(tuple(x+y for x,y in zip(ma,mb)),M0[i,j])
    for gc,Mk in zip(Gc,Ms):
        for i,ma in enumerate(Bk):
            for j,mb in enumerate(Bk):
                for mg,cg in gc.items():
                    if cg: add(tuple(x+y+z for x,y,z in zip(ma,mb,mg)),cg*Mk[i,j])
    for m in set(ex)|set(T):
        Lx=ex.get(m,0); Rx=T.get(m,0)
        if not isinstance(Lx,cp.Expression) and not isinstance(Rx,cp.Expression):
            if abs(Lx-Rx)>0: print('CONST ROW',m)
            continue
        cons.append(Lx==Rx); EQ.append((Lx,Rx))
CEN=os.environ.get('CENTER')
if CEN:
    tc=cp.Variable(); cons+=[tv>=100*float(CEN),tc<=1]+[M>>tc*np.eye(M.shape[0]) for M in Ms+M0s]
    prob=cp.Problem(cp.Maximize(tc),cons)
else: prob=cp.Problem(cp.Maximize(tv),cons)
try: prob.solve(solver='CLARABEL',max_iter=400,tol_feas=1e-11,tol_gap_abs=1e-11,tol_gap_rel=1e-11,static_regularization_constant=1e-7,dynamic_regularization_eps=1e-12,iterative_refinement_reltol=1e-14,iterative_refinement_max_iter=50,max_step_fraction=0.9)
except Exception as e:
    try: prob.solve(solver='CLARABEL',max_iter=400,equilibrate_enable=False)
    except Exception as e2: print(sys.argv[1],'solver fail'); sys.exit()
tau=1e-2*tv.value
val=lambda e: e.value if isinstance(e,cp.Expression) else e
res=max(abs(float(val(L))-float(val(Rr))) for L,Rr in EQ)
print(sys.argv[1],'DEG',DEG,'status',prob.status,'tau',tau,' maxres %.2e minM0 %.2e minMs %.2e'%(res,min(min(np.linalg.eigvalsh(M.value)) for M in M0s),min(min(np.linalg.eigvalsh(M.value)) for M in Ms)))
pickle.dump(dict(DEG=DEG,Pm=Pm,pc=pc.value,NORM=NORM,M0=[M.value for M in M0s],Ms=[M.value for M in Ms],tau=tau,a=a,b=b,caps=sys.argv[2],corners=corners,l=(pa_r,pb_r,lo_r,hi_r),B0=B0,Bk=Bk),open('../results/interval%s_%s.pkl'%(OUT,sys.argv[1].replace(',','_')),'wb'))
