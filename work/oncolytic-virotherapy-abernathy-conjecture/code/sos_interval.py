# NUMERICS: one certificate for all N in [a,b]. theta=(U*,p,E*,V*) affine in (N,p); P(d;N,p) and all region
# constraints g_k(theta+d;N) are affine in (N,p) for fixed d. Q and the multipliers sigma_k are shared; each corner
# (N,p) of the quadrilateral {a<=N<=b, l1(N)<=p<=l2(N)} gets its own SOS sigma0 => holds on the whole quadrilateral.
import numpy as np, sympy as sp, cvxpy as cp, sys, mpmath as mp, pickle
R=sp.Rational
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
a,b=[R(x) for x in sys.argv[1].split(',')]          # interval
UC,IC,EC,VC,ZC=[R(x) for x in sys.argv[2].split(',')]  # caps valid on whole interval
Np,pp=sp.symbols('N p')
Eof=c*pp/dE; Vof=(Np+al*dI*pp)/dV; Uof=1-pp-Vof-Eof
h=sp.expand(Uof*Vof-pp*(g*Eof+dI))
mp.mp.dps=40
def root(N):
    f=sp.lambdify(pp,h.subs(Np,N),'mpmath'); return mp.findroot(f,mp.mpf('5e-6'))
pa,pb=root(a),root(b)
# chord l(N); max deviation of root from chord
Ns=[a+(b-a)*R(k,40) for k in range(41)]
dev=[float(root(N)-(pa+(pb-pa)*float((N-a)/(b-a)))) for N in Ns]
w=max(abs(min(dev)),abs(max(dev)))*1.5+1e-12*float(pa)
lo=min(min(dev),0)-0.25*w; hi=max(max(dev),0)+0.25*w
sig=lambda x: R('%.14e'%x)
pa_r,pb_r=sig(float(pa)),sig(float(pb)); lo_r,hi_r=sig(lo),sig(hi)
l1=lambda N: pa_r+(pb_r-pa_r)*(N-a)/(b-a)+lo_r
l2=lambda N: pa_r+(pb_r-pa_r)*(N-a)/(b-a)+hi_r
corners=[(a,l1(a)),(a,l2(a)),(b,l1(b)),(b,l2(b))]
if 'ONE' in sys.argv: corners=[(b,R(str(pb)))]
if 'PB' in sys.argv: corners=[(b,l1(b)),(b,l2(b))]
if 'AB' in sys.argv: corners=[(a,R(str(pa))),(b,R(str(pb)))]
print('p(a)',mp.nstr(pa,8),'p(b)',mp.nstr(pb,8),'dev range',min(dev),max(dev),'bracket',float(lo_r),float(hi_r))
# shared scaling from mid equilibrium
pm=root((a+b)/2); x0m=[float(v.subs({pp:R(str(pm)),Np:(a+b)/2})) for v in [Uof,pp,Eof,Vof]]
D=[R('%.4e'%v) for v in x0m]
Cap=[UC,IC,EC,VC]
S=sp.symbols('s0:4'); lin=[tuple(int(k==j) for k in range(4)) for j in range(4)]
Z0=lin+[tuple(int(k==i)+int(k==2) for k in range(4)) for i in range(4)]
def coeffs(e):
    q=sp.Poly(sp.expand(e),*S); return {m:float(v) for m,v in zip(q.monoms(),q.coeffs())}
Dm=np.diag([float(Cap[k]/D[k]) for k in range(4)])
Qs=cp.Variable((4,4),symmetric=True); Qy=Qs; tv=cp.Variable()
cons=[Qs>>0, cp.trace(Qs)<=100]
mu=R(99,100)*dI/c; EPS=R(1,10000)
i0=lambda L: L*UC*VC/(c-dE*L)
LS=[1,3,10,30,100,300,1000,3000]
NG=10+len(LS)+1
Ms=[cp.Variable((4,4),symmetric=True) for _ in range(NG)]
import os
MSF=float(os.environ.get('MSFLOOR','1e-6'))
cons+=[M>>MSF*np.eye(4) for M in Ms]
d=[Cap[k]*S[k] for k in range(4)]
Yc=coeffs(sum(S[k]**2 for k in range(4)))
eE=[c*p/dE for (N,p) in corners]; elo,ehi=min(eE),max(eE)
M0s=[]; EQ=[]; NORM=[]
for (N,p) in corners:
    x0=[v.subs({pp:p,Np:N}) for v in [Uof,pp,Eof,Vof]]
    X=[x0[k]+d[k] for k in range(4)]; U,I,E,V=X
    # F(X)-F(x0): drop equilibrium residual (exact affine-in-theta form; theta need not be an equilibrium at corners)
    us=sum(d)
    Fd=[-(U)*us, x0[0]*d[3]+x0[3]*d[0]+d[0]*d[3]-x0[1]*d[2]-x0[2]*d[1]-d[1]*d[2]-dI*d[1], c*d[1]-dE*d[2], al*dI*d[1]-dV*d[3]]
    base=coeffs(d[0]*us)   # -(dVol/dt) = (U-U*) s
    QT={(i,j):coeffs(-2*S[i]*Fd[j]/Cap[j]) for i in range(4) for j in range(4)}
    G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*N/dV,VC-V,E-139*(V-N/dE)+EPS,1+EPS-U-I-mu*E]+[E-L*(I-i0(L))+EPS for L in LS]+[ZC-I-((elo+ehi)*x0[2]-((elo+ehi)/2)**2+2*x0[2]*d[2]+d[2]**2)/(2*c)]
    Gc=[coeffs(x) for x in G]
    if not NORM: NORM.extend(R('%.3e'%max(abs(u) for u in gc.values())) for gc in Gc)
    Gc=[{m:v/float(n) for m,v in gc.items()} for gc,n in zip(Gc,NORM)]
    M0=cp.Variable((8,8),PSD=True); M0s.append(M0)
    ex={}; add=lambda m,e: ex.__setitem__(m,ex.get(m,0)+e)
    for i in range(8):
        for j in range(8): add(tuple(Z0[i][k]+Z0[j][k] for k in range(4)),M0[i,j])
    for gc,Mk in zip(Gc,Ms):
        for i in range(4):
            for j in range(4):
                for mg,cg in gc.items():
                    if cg: add(tuple(lin[i][k]+lin[j][k]+mg[k] for k in range(4)),cg*Mk[i,j])
    rhs={}
    for m,v in base.items(): rhs[m]=rhs.get(m,0)+v
    for m,v in Yc.items(): rhs[m]=rhs.get(m,0)-1e-4*tv*v
    for (i,j),cm in QT.items():
        for m,v in cm.items(): rhs[m]=rhs.get(m,0)+v*Qs[i,j]
    for m in set(ex)|set(rhs):
        L=ex.get(m,0); Rr=rhs.get(m,0)
        if not isinstance(L,cp.Expression) and not isinstance(Rr,cp.Expression):
            if abs(L-Rr)>0: print('CONST ROW',m,L,Rr)
            continue
        cons.append(L==Rr); EQ.append((L,Rr))
prob=cp.Problem(cp.Maximize(tv),cons); SOLV=[x[4:] for x in sys.argv if x.startswith('SOL=')]
if SOLV and SOLV[0]=='SCS': prob.solve(solver='SCS',eps=1e-9,max_iters=200000,verbose=('-v' in sys.argv))
elif SOLV and SOLV[0]=='CLT': prob.solve(solver='CLARABEL',verbose=('-v' in sys.argv),max_iter=400,static_regularization_constant=1e-10,equilibrate_max_iter=50,tol_ktratio=1e-5)
elif SOLV and SOLV[0]=='CL2': prob.solve(solver='CLARABEL',verbose=('-v' in sys.argv),max_iter=400,equilibrate_enable=False)
elif SOLV and SOLV[0]=='CL3': prob.solve(solver='CLARABEL',verbose=('-v' in sys.argv),max_iter=400,static_regularization_constant=1e-7,dynamic_regularization_eps=1e-12,iterative_refinement_reltol=1e-14,iterative_refinement_max_iter=50,max_step_fraction=0.9)
else:
    try: prob.solve(solver='CLARABEL',max_iter=400,tol_feas=1e-12,tol_gap_abs=1e-12,tol_gap_rel=1e-12,tol_ktratio=1e-10,static_regularization_constant=1e-7,dynamic_regularization_eps=1e-12,iterative_refinement_reltol=1e-14,iterative_refinement_max_iter=50,max_step_fraction=0.9)
    except Exception: prob.solve(solver='CLARABEL',max_iter=400,equilibrate_enable=False)
print(sys.argv[1],'status',prob.status,'tau',1e-4*tv.value)
val=lambda e: e.value if isinstance(e,cp.Expression) else e
res=max(abs(float(val(L))-float(val(Rr))) for L,Rr in EQ)
print(' maxres %.2e  min eig Qs %.2e M0 %.2e Ms %.2e'%(res,min(np.linalg.eigvalsh(Qs.value)),min(min(np.linalg.eigvalsh(M.value)) for M in M0s),min(min(np.linalg.eigvalsh(M.value)) for M in Ms)))
pickle.dump(dict(NORM=NORM,M0=[M.value for M in M0s],Ms=[M.value for M in Ms],Qs=Qs.value,Qy=Qy.value,tau=1e-4*tv.value,a=a,b=b,caps=sys.argv[2],corners=corners,D=D,l=(pa_r,pb_r,lo_r,hi_r)),open('../results/interval%s_%s.pkl'%(os.environ.get('OUT',''),sys.argv[1].replace(',','_')),'wb'))
