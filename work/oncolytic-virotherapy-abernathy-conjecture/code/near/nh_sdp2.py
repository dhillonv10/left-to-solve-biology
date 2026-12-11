# NUMERICS: near-Hopf structured certificate, several t-samples, shared free data (design for exact parametric version)
#  sigma~ = -RH/Dsig (Newton step, rational), pi~ = formula; L~ = A^2 - sig~ A + pi~, M~ = A^2 + (a3+sig~)A + delta~
#  W = kap (Vol - vol2) + sc q~(M~s) + w12'J w12 + sum_i w_i Q_i(s) + phi_t(y) + W4(s),  w12 = rows 0,1 of L~ (normed), y=(s_I,s_E)
#  -W' - EPS|s|^4 = rho z'G1 z + b'G2 b + sum_k g_k b'M_k b,  z=(y,w12), b=(w12, s(x)s), rho=-sig~ ; G1,G2 per sample, M_k shared
import numpy as np, sympy as sp, cvxpy as cp, sys, itertools, os, pickle
R=sp.Rational
g=1; dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935'); k=c/dE
ts=[sp.nsimplify(x) for x in sys.argv[1].split(',')]
BOX=[R(x) for x in os.environ.get('BOX','0.35,0.000073,0.95,0.0011,0.00009').split(',')]
Cap=[R('0.2654'),R('0.000061'),R('0.7336'),R('0.00091')]
EPS=float(os.environ.get('EPS','1e-8')); KV=os.environ.get('KV')
S=sp.symbols('s0:4')
def mons(maxdeg,mindeg=0): return [m for m in itertools.product(range(maxdeg+1),repeat=4) if mindeg<=sum(m)<=maxdeg]
mono=lambda m: sp.prod([S[q]**m[q] for q in range(4)])
def coeffs(e):
    q=sp.Poly(sp.expand(e),*S); return {mm:float(v) for mm,v in zip(q.monoms(),q.coeffs())}
def addto(D,e,var):
    for mm,v in coeffs(e).items(): D[mm]=D.get(mm,0)+v*var
# shared variables
kap=cp.Variable(); Jv=cp.Variable((2,2),symmetric=True)
Q2m=mons(2,2); Qv=cp.Variable((2,len(Q2m))); W4m=mons(4,4); W4v=cp.Variable(len(W4m))
fl=cp.Variable(); cons=[]
bQ=[mono(m) for m in Q2m]
Mk=None; LN=None; SC=None; out=[]
SHARE=os.environ.get('SHARE'); G2sh=None
from nh_struct import Lh,Mh,Qh,sg0,curve,p as Pp,V as VV,sg as SG,p0 as P0,V0 as VV0,cD,cpi
import nh_sym
for it,tv in enumerate(ts):
    pv,Vvv=curve(tv); sb={Pp:pv,VV:Vvv}; sgv=sg0.subs(sb); sb2=dict(sb); sb2[SG]=sgv
    p=pv; V0=Vvv; E0=k*p; U0=1-p-V0-E0; N=dV*V0-al*dI*p; x0=[U0,p,E0,V0]
    X=[x0[q]+Cap[q]*S[q] for q in range(4)]; U,I,E,V=X
    Fs=[sp.expand(f.subs(sb)) for f in nh_sym.Fs]
    A=np.array(nh_sym.A.subs(sb),dtype=float)
    Ln=np.array(Lh.subs(sb2),dtype=float); Mn=np.array(Mh.subs(sb2),dtype=float); Qn=np.array(Qh.subs(sb2),dtype=float)
    if LN is None:
        sb0={Pp:P0,VV:VV0,SG:0}; L0=np.array(Lh.subs(sb0).evalf(30),dtype=float); M0_=np.array(Mh.subs(sb0).evalf(30),dtype=float); Q0_=np.array(Qh.subs(sb0).evalf(30),dtype=float)
        LN=[float(sp.nsimplify(x,rational=True,tolerance=1e-6)) for x in np.linalg.norm(L0[:2],axis=1)]; LN=np.array(LN)
        SC=float(sp.nsimplify(1/np.trace(M0_.T@Q0_@M0_),rational=True,tolerance=1e-12)); print('LN',LN,'SC',SC)
    Lr=Ln[:2]/LN[:,None]; Pc=SC*Mn.T@Qn@Mn; rho=-float(sgv)
    ev=np.linalg.eigvals(A); print('t',tv,'N %.10g'%float(N),'sg %.4g sigtrue %.4g'%(float(sgv),2*ev[np.argmin(abs(ev.real))].real),flush=True)
    w=[sum(Lr[i,j]*S[j] for j in range(4)) for i in range(2)]
    dot=lambda P: sp.expand(sum(sp.diff(P,S[q])*Fs[q] for q in range(4)))
    T={}
    addto(T,-dot(sum(Pc[i,j]*S[i]*S[j] for i in range(4) for j in range(4))),1)
    SD=sum(Cap[q]*S[q] for q in range(4)); addto(T,-(Cap[0]*S[0])**2*SD/U0,kap)
    for i in range(2):
        for j in range(2): addto(T,-dot(w[i]*w[j]),Jv[i,j])
        for l,bm in enumerate(bQ): addto(T,-dot(w[i]*bm),Qv[i,l])
    for l,m in enumerate(W4m): addto(T,-dot(mono(m)),W4v[l])
    phi=cp.Variable(4); y=[S[1],S[2]]
    for l,e in enumerate([y[0]**3,y[0]**2*y[1],y[0]*y[1]**2,y[1]**3]): addto(T,-dot(e),phi[l])
    addto(T,-sum(x**2 for x in S)**2,EPS)
    ex={}
    def addgram(basis,mult,scale,floor):
        G=cp.Variable((len(basis),len(basis)),symmetric=True); cons.append(G>>(fl*np.eye(len(basis)) if floor else 0))
        for a_ in range(len(basis)):
            for b_ in range(a_,len(basis)):
                for mm,v in coeffs(basis[a_]*basis[b_]*mult).items(): ex[mm]=ex.get(mm,0)+(1 if a_==b_ else 2)*scale*v*G[a_,b_]
        return G
    z=[y[0],y[1],w[0],w[1]]; b=[w[0],w[1]]+bQ
    G1=addgram(z,1,rho,True); G2=addgram(b,1,1,True)
    if SHARE:
        nq=len(bQ); canon={}
        for a_ in range(nq):
            for b_ in range(a_,nq):
                m=tuple(x+y_ for x,y_ in zip(Q2m[a_],Q2m[b_]))
                if m not in canon or a_==b_: canon[m]=(a_,b_)
        slack=set(canon.values())
        if G2sh is None: G2sh=cp.Variable((nq,nq),symmetric=True); print('QQ slack',len(slack),'shared',nq*(nq+1)//2-len(slack))
        cons+=[G2[2+a_,2+b_]==G2sh[a_,b_] for a_ in range(nq) for b_ in range(a_,nq) if (a_,b_) not in slack]
    UC,IC,EC,VC,ZC=BOX; mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EP=R(1,10000); i0=lambda L_: L_*UC*VC/(c-dE*L_)
    GL=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*N/dV,VC-V,E-139*(V-N/dE)+EP,1+EP-U-I-mu*E]+[E-L_*(I-i0(L_))+EP for L_ in LAMS]+[ZC-I-E**2/(2*c)]
    if Mk is None:
        NRM=[max(abs(v) for v in coeffs(gq).values()) for gq in GL]
        Mk=[cp.Variable((len(b),len(b)),PSD=True) for _ in GL]; FM=float(os.environ.get('FM','0')); cons+=[M>>FM*np.eye(len(b)) for M in Mk[:-1]]
    for kq,gq in enumerate(GL):
        gcf=coeffs(gq/NRM[kq])
        nbk=2 if (os.environ.get('ZW') and kq==len(GL)-1) else len(b)
        for a_ in range(nbk):
            for b_ in range(a_,nbk):
                for mm,v in coeffs(b[a_]*b[b_]).items():
                    for mg,cg in gcf.items():
                        m2=tuple(x+y_ for x,y_ in zip(mm,mg)); ex[m2]=ex.get(m2,0)+(1 if a_==b_ else 2)*v*cg*Mk[kq][a_,b_]
    cons+=[ex.get(m,0)==T.get(m,0) for m in set(ex)|set(T)]
    out.append(dict(t=tv,G1=G1,G2=G2,phi=phi,rho=rho))
cons+=[fl<=1]+([kap==float(KV)] if KV else [kap>=0])
prob=cp.Problem(cp.Maximize(fl),cons)
opts=dict(max_iter=800)
if os.environ.get('NOEQ'): opts['equilibrate_enable']=False
if os.environ.get('SREG'): opts['static_regularization_constant']=float(os.environ['SREG'])
try: prob.solve(solver='CLARABEL',verbose=bool(os.environ.get('VERB')),**opts)
except Exception as e_:
    print('clarabel fail',e_); prob.solve(solver='SCS',max_iters=200000,eps=1e-9)
res=max(abs(float(np.squeeze(c_.args[0].value-c_.args[1].value))) for c_ in cons if isinstance(c_,cp.constraints.zero.Equality) and hasattr(c_.args[0],'value') and hasattr(c_.args[1],'value'))
print('status',prob.status,'floor',fl.value,'kap',kap.value,'maxres',res,flush=True)
if fl.value is not None and fl.value>0 and os.environ.get('SAVE'):
    pickle.dump(dict(cD=cD,cpi=cpi,ts=ts,BOX=BOX,Cap=Cap,LN=LN,SC=SC,kap=kap.value,J=Jv.value,Q=Qv.value,W4=W4v.value,Q2m=Q2m,W4m=W4m,EPS=EPS,
        Mk=[M.value for M in Mk],NRM=NRM,samples=[dict(t=o['t'],G1=o['G1'].value,G2=o['G2'].value,phi=o['phi'].value) for o in out]),open(os.environ['SAVE'],'wb'))
