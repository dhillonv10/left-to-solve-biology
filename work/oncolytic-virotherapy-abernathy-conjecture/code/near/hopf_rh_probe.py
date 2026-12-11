# NUMERICS probe (RH-form: sigma~=0, pi~=a1/a3; centre decay certified as rho*s'G1 s, rho=-sigma_true)
# based on: NUMERICS probe (single parameter point): structured certificate near Hopf
#  -W' - EPS*|s|^4 = (-sig)*m1'G1 m1 + m2'G2 m2 + (1-|s|^2)*m3'G3 m3,   m2,m3 use L s, L = A^2 - sig A + pi I (kills centre plane)
#  maximize common eigenvalue floor of G1,G2,G3 (robustness).  s = (x-x*)/(r x*).
import numpy as np, sympy as sp, cvxpy as cp, sys, itertools, os
R=sp.Rational
g=1; dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
tv=sp.nsimplify(sys.argv[1]); r=R(sys.argv[2]); EPS=float(os.environ.get('EPS','1e-6')); k=c/dE
p=(tv-dI)/(tv*(1+k)+tv**2+g*k); V0=tv*p; E0=k*p; U0=1-p-V0-E0; N=p*(dV*tv-al*dI)
x0=[U0,p,E0,V0]; S=sp.symbols('s0:4'); Cap=[r*x for x in x0]
X=[x0[i]+Cap[i]*S[i] for i in range(4)]; U,I,E,V=X
F=[U*(1-I-U)-U*V-U*E, U*V-g*I*E-dI*I, c*I-dE*E, N+al*dI*I-dV*V]
Fs=[sp.expand(F[q]/Cap[q]) for q in range(4)]
A=np.array([[float(sp.diff(Fs[q],S[j]).subs({x:0 for x in S})) for j in range(4)] for q in range(4)])
ev=np.linalg.eigvals(A); i_=np.argmin(abs(ev.real)); sigtrue=2*ev[i_].real
coef=np.poly(np.linalg.eigvals(A)).real; a3,a2,a1,a0=coef[1:]; RH=a3*a2*a1-a1**2-a3**2*a0
import os as _o
sig=0.0 if _o.environ.get('SIG0') else -RH/(a1*a3**2+a2**2*a3-4*a0*a3); pi=(a1+sig*a2+sig**2*(a3+sig))/(a3+2*sig); beta=a3+sig; delta=a2+sig*beta-pi; rho=-sigtrue; print('sigtilde',sig,'e0',pi*delta-a0); print('RH',RH,'sigtrue',sigtrue)
M=A@A+beta*A+delta*np.eye(4)
L=(A@A-sig*A+pi*np.eye(4))/np.linalg.norm(A@A-sig*A+pi*np.eye(4),2); print('N %.9g sig %.3e pi %.4f rankL sv'%(float(N),sig,pi), np.round(np.linalg.svd(L)[1],6))
def mons(maxdeg,mindeg=0): return [m for m in itertools.product(range(maxdeg+1),repeat=4) if mindeg<=sum(m)<=maxdeg]
mono=lambda m: sp.prod([S[q]**m[q] for q in range(4)])
def coeffs(e):
    q=sp.Poly(sp.expand(e),*S); return {mm:float(v) for mm,v in zip(q.monoms(),q.coeffs())}
CLOSED=os.environ.get('CLOSED')
Pm=mons(4,3 if CLOSED else 2); pc=cp.Variable(len(Pm)); T={}
kap=cp.Variable(nonneg=True)
if CLOSED:
    Pc=M.T@(A.T@A-sig*(A+A.T)/2+pi*np.eye(4))@M; Ps=L.T@(A.T@A+beta*(A+A.T)/2+delta*np.eye(4))@L
    sc=1/np.trace(Pc); Pc=Pc*sc
    print('Pc eig',np.round(np.linalg.eigvalsh(Pc),6),'Ps eig',np.round(np.linalg.eigvalsh(Ps/np.trace(Ps)),6))
    Ps=Ps/np.trace(Ps)
    w2=sum(Pc[i_,j_]*S[i_]*S[j_] for i_ in range(4) for j_ in range(4)); w2c=w2
    for mm,v in coeffs(sum(sp.diff(w2,S[q])*Fs[q] for q in range(4))).items(): T[mm]=T.get(mm,0)-v
    Jv=cp.Variable((4,4),symmetric=True); JC=[Jv>>0]
    Lsym=[sum(L[q,j]*S[j] for j in range(4)) for q in range(4)]
    for a_ in range(4):
        for b_ in range(4):
            w2=Lsym[a_]*Lsym[b_]
            for mm,v in coeffs(sum(sp.diff(w2,S[q])*Fs[q] for q in range(4))).items(): T[mm]=T.get(mm,0)-v*Jv[a_,b_]
for i,m in enumerate(Pm):
    for mm,v in coeffs(sum(sp.diff(mono(m),S[q])*Fs[q] for q in range(4))).items(): T[mm]=T.get(mm,0)-v*pc[i]
for mm,v in coeffs(sum(x**2 for x in S)**2).items(): T[mm]=T.get(mm,0)-EPS*v
Ls=[sum(L[q,j]*S[j] for j in range(4)) for q in range(4)]
c3=[m for m in mons(3,3) if (m[2]>=1 or not os.environ.get('BOX'))]
m1=[mono(m) for m in mons(2,1)+c3]
m2=Ls+[mono(m) for m in mons(2,2)+c3]
m3=Ls+[mono(m) for m in mons(2,2)]
fl=cp.Variable(); ex={}
def addgram(basis,mult,scale,floor=True):
    G=cp.Variable((len(basis),len(basis)),symmetric=True); cons.append(G>>(fl if floor else 0)*np.eye(len(basis)))
    for a in range(len(basis)):
        for b in range(a,len(basis)):
            for mm,v in coeffs(basis[a]*basis[b]*mult).items():
                ex[mm]=ex.get(mm,0)+(1 if a==b else 2)*scale*v*G[a,b]
    return G
cons=[]
kv=cp.Variable(nonneg=True)
BOX=os.environ.get('BOX')
if BOX:
    SD=sum(Cap[q]*S[q] for q in range(4)); dU=Cap[0]*S[0]
    dvol=(dU**2*SD/x0[0]) if CLOSED else (-dU*SD)     # d/dt(Vol-vol2) resp. d/dt Vol
    for mm,v in coeffs(dvol).items(): T[mm]=T.get(mm,0)-v*kv
    bc=[R(x) for x in BOX.split(',')]
    if os.environ.get('STRICT'):
        G1=addgram([S[q] for q in range(4)],1,rho); G2=addgram(m2,1,1)
    else:
        G1=addgram(m1,1,-sig); G2=addgram(m2,1,1)
    if len(bc)==5:
        UC,IC,EC,VC,ZC=bc; mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EP=R(1,10000); i0=lambda L_: L_*UC*VC/(c-dE*L_)
        GL=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*N/dV,VC-V,E-139*(V-N/dE)+EP,1+EP-U-I-mu*E]+[E-L_*(I-i0(L_))+EP for L_ in LAMS]+[ZC-I-E**2/(2*c)]
    else: GL=[gq for q in range(4) for gq in [X[q], bc[q]-X[q]]]
    for gq in GL:
        nrm=max(abs(v) for v in coeffs(gq).values()); addgram(m3,gq/nrm,1,False)
else:
    if os.environ.get('STRICT'):
        for mm,v in coeffs(-sig*w2c).items(): ex[mm]=ex.get(mm,0)+v
    else: G1=addgram(m1,1,-sig)
    G2=addgram(m2,1,1); G3=addgram(m3,1-sum(x**2 for x in S),1,False)
cons+=[ex.get(m,0)==T.get(m,0) for m in set(ex)|set(T)]
cons+=([kv==float(os.environ['KV'])] if os.environ.get('KV') else [])
cons+=(([fl<=1]+JC) if CLOSED else [sum(pc[i] for i,m in enumerate(Pm) if sum(m)==2 and max(m)==2)+kv==1, fl<=1])
prob=cp.Problem(cp.Maximize(fl),cons)
try: prob.solve(solver=os.environ.get('SOLVER','CLARABEL'),**({'max_iter':500} if os.environ.get('SOLVER','CLARABEL')=='CLARABEL' else {'max_iters':400000,'eps':1e-9}))
except Exception:
    try: prob.solve(solver='CLARABEL',max_iter=500,equilibrate_enable=False)
    except Exception: prob.solve(solver='SCS',max_iters=200000,eps=1e-9)
import numpy as _np
res=max(abs(float(_np.squeeze(c_.args[0].value-c_.args[1].value))) if hasattr(c_.args[0],'value') and hasattr(c_.args[1],'value') else 0 for c_ in cons if isinstance(c_,cp.constraints.zero.Equality));print('kv',kv.value,'maxres',res);print('t',sys.argv[1],'solver',prob.solver_stats.solver_name,'r',r,'status',prob.status,'floor',fl.value,flush=True)
