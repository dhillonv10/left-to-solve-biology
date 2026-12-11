# NUMERICS: stage certificate on N in [a,b] (two corners, shared multipliers). Absolute coords s = x/Cap (region caps).
#  (i)  -W1' - LAM*(W1-1) - eps = s0_c + sum_k sig_k G_k(.;N_c)       (c = a, b)
#  (ii) T_j - MU*(1-W1)        = t0_jc + sum_k tau_jk G_k(.;N_c)     targets T = I2-I, Z2-Z, V2-V
import numpy as np, sympy as sp, cvxpy as cp, sys, itertools, os, pickle
R=sp.Rational
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
a,b=[R(x) for x in sys.argv[1].split(',')]; UC,IC,EC,VC,ZC=[R(x) for x in sys.argv[2].split(',')]; I2,Z2,V2=[R(x) for x in sys.argv[3].split(',')]
DEG=int(os.environ.get('DEG','4')); LAM=R(os.environ.get('LAM','1')); MU=R(os.environ.get('MU','1')); OUT=os.environ.get('OUT','st')
S=sp.symbols('s0:4'); n=sp.Symbol('n'); Cap=[UC,IC,EC,VC]
import mpmath as mp
def pstar(N):
    pp=sp.Symbol('p'); Eof=c*pp/dE; Vof=(N+al*dI*pp)/dV; Uof=1-pp-Vof-Eof
    mp.mp.dps=40; f=sp.lambdify(pp,sp.expand(Uof*Vof-pp*(Eof+dI)),'mpmath')
    pmax=(1-N/dV)/(1+al*dI/dV+c/dE); p0=mp.findroot(f,(mp.mpf(1e-15),mp.mpf(str(float(pmax)))*mp.mpf('0.999999')),solver='bisect')
    return [sp.nsimplify(float(v.subs(pp,R(str(p0)))),rational=True,tolerance=1e-12) for v in [Uof,pp,Eof,Vof]]
XB=pstar((a+b)/2) if os.environ.get('CENTER','1')=='1' else [0,0,0,0]
XB=[R(str(round(float(x),12))) for x in XB]
U,I,E,V=[XB[k]+Cap[k]*S[k] for k in range(4)]
F=[U*(1-I-U)-U*V-U*E, U*V-g*I*E-dI*I, c*I-dE*E, n+al*dI*I-dV*V]
def mons(maxdeg,mindeg=0): return [m for m in itertools.product(range(maxdeg+1),repeat=4) if mindeg<=sum(m)<=maxdeg]
mono=lambda m: sp.prod([S[k]**m[k] for k in range(4)])
def coeffs(e,N):
    q=sp.Poly(sp.expand(e.subs(n,N)),*S); return {mm:float(v) for mm,v in zip(q.monoms(),q.coeffs())}
mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EPS=R(1,10000)
i0=lambda L: L*UC*VC/(c-dE*L)
G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*n/dV,VC-V,E-139*(V-n/dE)+EPS,1+EPS-U-I-mu*E]+[E-L*(I-i0(L))+EPS for L in LAMS]+[ZC-I-E**2/(2*c)]
# corner-independent normalisation
NORM=[max(abs(v) for v in coeffs(gk,(a+b)/2).values()) for gk in G]
Pm=mons(DEG,0); pc=cp.Variable(len(Pm))
dWsym=[sum(sp.diff(mono(m),S[k])*F[k]/Cap[k] for k in range(4)) for m in Pm]   # dmono/dt
top=DEG+1 if (DEG+1)%2==0 else DEG+2
B0=[m for m in mons(top//2,0) if sum(m)<top//2 or m[2]>=1]; Bk=mons((top-1)//2,0)
def gram(B,M,ex,scale=None,gc=None):
    for i_,ma in enumerate(B):
        for j_,mb in enumerate(B):
            base=tuple(x+y for x,y in zip(ma,mb))
            if gc is None: ex[base]=ex.get(base,0)+M[i_,j_]
            else:
                for mg,cg in gc.items():
                    mm=tuple(x+y for x,y in zip(base,mg)); ex[mm]=ex.get(mm,0)+cg*M[i_,j_]
ep=cp.Variable(); cons=[]; Ms=[cp.Variable((len(Bk),len(Bk)),PSD=True) for _ in G]
FL=float(os.environ.get('FLOOR','1e-6')); TM0=[]; TMs=[]
W={m:pc[i] for i,m in enumerate(Pm)}; z0=(0,0,0,0)
M0s=[]
for Nc in [a,b]:
    T={}
    for i,m in enumerate(Pm):
        for mm,v in coeffs(dWsym[i],Nc).items(): T[mm]=T.get(mm,0)-v*pc[i]
    for m,e in W.items(): T[m]=T.get(m,0)-float(LAM)*e
    T[z0]=T.get(z0,0)+float(LAM)
    for bm in B0:
        mm=tuple(2*x for x in bm); T[mm]=T.get(mm,0)-ep/len(B0)
    ex={}; M0=cp.Variable((len(B0),len(B0)),PSD=True); M0s.append(M0); cons.append(M0>>FL*np.eye(len(B0))); gram(B0,M0,ex)
    for k,gk in enumerate(G):
        gc={m:v/float(NORM[k]) for m,v in coeffs(gk,Nc).items()}; gram(Bk,Ms[k],ex,gc=gc)
    cons+=[ex.get(m,0)==T.get(m,0) for m in set(ex)|set(T)]
Ts=[]
td=DEG if DEG%2==0 else DEG+1
Bt0=mons(td//2,0); Btk=mons((td-1)//2,0)
TB=os.environ.get('TGT_BALL')
TGTS=[I2-I, Z2-I-E**2/(2*c), V2-V] if not TB else [1-sum(((X_-XB[k_])/(R(TB)*XB[k_]))**2 for k_,X_ in enumerate([U,I,E,V]))]
for tgt in TGTS:
    Mt=[cp.Variable((len(Btk),len(Btk)),PSD=True) for _ in G]; TMs.append(Mt); TM0.append([])
    for Nc in [a,b]:
        T=coeffs(tgt,Nc); T={m:T.get(m,0) for m in set(T)|set(W)}
        for m,e in W.items(): T[m]=T[m]+float(MU)*e
        T[z0]=T.get(z0,0)-float(MU)
        ex={}; M0=cp.Variable((len(Bt0),len(Bt0)),PSD=True); TM0[-1].append(M0); cons.append(M0>>FL*np.eye(len(Bt0))); gram(Bt0,M0,ex)
        for k,gk in enumerate(G):
            gc={m:v/float(NORM[k]) for m,v in coeffs(gk,Nc).items()}; gram(Btk,Mt[k],ex,gc=gc)
        cons+=[ex.get(m,0)==T.get(m,0) for m in set(ex)|set(T)]
FLM=float(os.environ.get('FLOORM','1e-7')); cons+=[M>>FLM*np.eye(len(Bk)) for M in Ms]+[M>>FL*np.eye(len(Btk)) for Mt in TMs for M in Mt]
cons+=[cp.abs(pc)<=float(os.environ.get('PB','1e4'))]
prob=cp.Problem(cp.Maximize(ep),cons)
try: prob.solve(solver='CLARABEL',max_iter=400,tol_feas=1e-10,tol_gap_abs=1e-10,tol_gap_rel=1e-10,static_regularization_constant=1e-7)
except Exception as ex:
    print('retry without equilibration',flush=True)
    try: prob.solve(solver='CLARABEL',max_iter=400,tol_feas=1e-9,tol_gap_abs=1e-9,tol_gap_rel=1e-9,static_regularization_constant=1e-7,equilibrate_enable=False)
    except Exception as ex2:
        print('retry SCS',flush=True); prob.solve(solver='SCS',max_iters=100000,eps=1e-8)
print(sys.argv[1],'R',sys.argv[2],'->',sys.argv[3],'DEG',DEG,'LAM',LAM,'status',prob.status,'eps',ep.value,flush=True)

if ep.value is not None and ep.value>0:
    v=lambda M: np.array(M.value)
    pickle.dump(dict(a=a,b=b,caps=sys.argv[2],targets=sys.argv[3],DEG=DEG,LAM=LAM,MU=MU,XB=XB,NORM=NORM,Pm=Pm,pc=pc.value,eps=ep.value,
        B0=B0,Bk=Bk,Bt0=Bt0,Btk=Btk,M0=[v(M) for M in M0s],Ms=[v(M) for M in Ms],TM0=[[v(M) for M in L] for L in TM0],TMs=[[v(M) for M in L] for L in TMs]),
        open('../results/stage%s_%s.pkl'%(OUT,sys.argv[1].replace(',','_')),'wb'))
    print('saved',flush=True)
