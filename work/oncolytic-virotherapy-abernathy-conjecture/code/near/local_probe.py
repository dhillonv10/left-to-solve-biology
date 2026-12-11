# NUMERICS probe: local Lyapunov W (deg 4, PD) near P*(t) on relative ball |s|<=1, s_k=(x_k-x*_k)/(r*x*_k):
#   W - EW*|s|^2 in SOS ;  -W' - ep*(|s|^2)^2 - EQ*H*|s|^2 in Putinar cone of ball.  maximize ep.
import numpy as np, sympy as sp, cvxpy as cp, sys, itertools, os
R=sp.Rational
g=1; dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
tv=sp.nsimplify(sys.argv[1]) ; r=R(sys.argv[2]); k=c/dE
p=(tv-dI)/(tv*(1+k)+tv**2+g*k); V0=tv*p; E0=k*p; U0=1-p-V0-E0; N=p*(dV*tv-al*dI)
print('N',float(N))
x0=[U0,p,E0,V0]; S=sp.symbols('s0:4'); Cap=[r*x for x in x0]
X=[x0[i]+Cap[i]*S[i] for i in range(4)]; U,I,E,V=X
F=[U*(1-I-U)-U*V-U*E, U*V-g*I*E-dI*I, c*I-dE*E, N+al*dI*I-dV*V]
def mons(maxdeg,mindeg=0): return [m for m in itertools.product(range(maxdeg+1),repeat=4) if mindeg<=sum(m)<=maxdeg]
mono=lambda m: sp.prod([S[q]**m[q] for q in range(4)])
def coeffs(e):
    q=sp.Poly(sp.expand(e),*S); return {mm:float(v) for mm,v in zip(q.monoms(),q.coeffs())}
DEG=int(os.environ.get('DEG','4'))
Pm=mons(DEG,2); pc=cp.Variable(len(Pm))
T={}
for i,m in enumerate(Pm):
    for mm,v in coeffs(sum(sp.diff(mono(m),S[q])*F[q]/Cap[q] for q in range(4))).items(): T[mm]=T.get(mm,0)-v*pc[i]
ep=cp.Variable(); s2=sum(x**2 for x in S)
kv=cp.Variable(nonneg=True)
if os.environ.get('VOL'):
    dvol=(U-x0[0])*(-sum(Cap[q]*S[q] for q in range(4)))   # d/dt [U - U* - U* ln(U/U*)]
    for mm,v in coeffs(dvol).items(): T[mm]=T.get(mm,0)-v*kv
for mm,v in coeffs(s2**2).items(): T[mm]=T.get(mm,0)-v*ep
def putinar(target,top,G):
    ex={}; cons=[]
    def add(m,e): ex[m]=ex.get(m,0)+e
    B0=mons(top//2,1); M0=cp.Variable((len(B0),len(B0)),PSD=True)
    for a,ma in enumerate(B0):
        for b,mb in enumerate(B0): add(tuple(x+y for x,y in zip(ma,mb)),M0[a,b])
    for gc in G:
        Bk=mons((top-2)//2,1); Mk=cp.Variable((len(Bk),len(Bk)),PSD=True)
        for a,ma in enumerate(Bk):
            for b,mb in enumerate(Bk):
                for mg,cg in gc.items(): add(tuple(x+y+z for x,y,z in zip(ma,mb,mg)),cg*Mk[a,b])
    return [ex.get(m,0)==target.get(m,0) for m in set(ex)|set(target)]
top=DEG+2
BOX=os.environ.get('BOX')
if BOX:
    bc=[R(x) for x in BOX.split(',')]
    G=[]
    for q in range(4):
        G+= [X[q], bc[q]-X[q]]
    G=[coeffs(gq) for gq in G]; G=[{m:v/max(abs(u) for u in gc.values()) for m,v in gc.items()} for gc in G]
    print('box relative extents', [float(bc[q]/x0[q]) for q in range(4)])
else: G=[coeffs(1-s2)]
cons=putinar(T,top,G)
W={m:pc[i] for i,m in enumerate(Pm)}
Wt=dict(W)
if os.environ.get('VOL'):
    for mm,v in coeffs((Cap[0]*S[0])**2/(2*max(x0[0]*(1+r),R(1)))).items(): Wt[mm]=Wt.get(mm,0)+v*kv
for mm,v in coeffs(s2).items(): Wt[mm]=Wt[mm]-1e-3*v
cons+=putinar(Wt,DEG,G)
cons+=[sum(pc[i] for i,m in enumerate(Pm) if sum(m)==2 and max(m)==2)+kv==1, ep<=10]
prob=cp.Problem(cp.Maximize(ep),cons)
prob.solve(solver='CLARABEL',max_iter=500)
print('kv',kv.value);print('t',sys.argv[1],'r',r,'N %.10g'%float(N),'status',prob.status,'ep',ep.value,flush=True)
