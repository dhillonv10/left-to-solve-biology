# EXACT near-Hopf certificate in atoms p,V (free!) + uo(=1/U0) + ia(=1/a1^2).  No sg/io/ea/f atoms.
#  W = kap(Vol-vol2) + SC (M0 s)'Q0(M0 s) + rho s'P1 s + w'Jw + sum w_i Q_i(s) + W3c + W4 ,  w = L0[0:2] s / LN
#  hats at sg=0:  L0=a3A^2+a1, M0=a3A^2+a3^2A+(a3a2-a1), Q0=a3A'A+a1 ;  rho = cD*RH(p,V)
#  W3c = -(a3^2 L^3 + 10 a1 a3 L)(d)/(9 a1^2),  L(c)=grad c . A s,  d = cubic part of [-grad W2 . F - vol]  (normal-form inverse on centre cubics)
#  identities (per s-degree; z = Z s = (s1,s2,w0,w1), det = det Z):
#   deg2: det^2 Rem2_2(s) = rho z'G1h z + w'G2ww w           (G1h yy,yw = (adj'C adj)/rho exact)
#   deg3: det^3 a1^2 Rem2_3(s) = sum_i w_i Qi(Zs) + rho Ct(s1,s2)
#   deg4: Rem2_4(s) = mons2(s)'G2QQ mons2(s) + rho (y(x)y)'K(y(x)y) ;  deg5: 0
import flint, pickle, sys, itertools, os, numpy as np
from fractions import Fraction as Fr
Q=flint.fmpq
D=pickle.load(open(sys.argv[1],'rb'))
names=['s0','s1','s2','s3','p','V','uo','ia','id']
NG=len(names); ctx=flint.fmpq_mpoly_ctx.get(tuple(names),'degrevlex'); G=ctx.gens()
s=G[0:4]; p,V,uo,ia,idt=G[4:9]
one=ctx.from_dict({(0,)*NG:1}); zero=ctx.from_dict({})
def rq(x,den=10**10): return Q(int(round(float(x)*den)),den)
def frac(x,tol=1e-6): return Q(*Fr(float(x)).limit_denominator(int(1/tol)).as_integer_ratio())
gam=Q(1); dI=Q(322581,100000); c=Q(135796,10); dE=Q(112903,100000); al=Q(301451,10000); dV=Q(741935,100000); k=c/dE
Cap=[Q(2654,10000),Q(61,1000000),Q(7336,10000),Q(91,100000)]
U0=1-p-V-k*p; E0=k*p; N=dV*V-al*dI*p; x0=[U0,p,E0,V]
X=[x0[q]+Cap[q]*s[q] for q in range(4)]; U,I,E,Vv=X
Fx=[U*(1-I-U)-U*Vv-U*E, U*Vv-gam*I*E-dI*I, c*I-dE*E, N+al*dI*I-dV*Vv]
def sdeg(P,lo,hi=None):
    hi=lo if hi is None else hi
    return ctx.from_dict({m:v for m,v in P.to_dict().items() if lo<=sum(m[:4])<=hi})
Fs=[sdeg(Fx[q],1,2)*(1/Cap[q]) for q in range(4)]            # constant term = hc (I-eq) or 0
def dcoef(P,q): return ctx.from_dict({m[:q]+(0,)+m[q+1:]:v for m,v in P.to_dict().items() if sum(m[:4])==1 and m[q]==1})
A=[[dcoef(Fs[i],j) for j in range(4)] for i in range(4)]
As=[sum((A[i][j]*s[j] for j in range(4)),zero) for i in range(4)]
Fq=[sdeg(Fs[q],2) for q in range(4)]
def mm(X_,Y_): return [[sum((X_[i][l]*Y_[l][j] for l in range(4)),zero) for j in range(4)] for i in range(4)]
def madd(*ts): return [[sum((t[i][j] for t in ts),zero) for j in range(4)] for i in range(4)]
def msc(a,X_): return [[a*X_[i][j] for j in range(4)] for i in range(4)]
Id=[[one if i==j else zero for j in range(4)] for i in range(4)]
At=[[A[j][i] for j in range(4)] for i in range(4)]; A2=mm(A,A)
def tr(X_): return sum((X_[i][i] for i in range(4)),zero)
M1=A; a3=-tr(M1); M2=mm(A,madd(M1,msc(a3,Id))); a2=-tr(M2)*Q(1,2); M3=mm(A,madd(M2,msc(a2,Id))); a1=-tr(M3)*Q(1,3)
M4=mm(A,madd(M3,msc(a1,Id))); a0=-tr(M4)*Q(1,4)
RH=a3*a2*a1-a1**2-a3**2*a0
print('deg a',[x.total_degree() for x in (a3,a2,a1,a0)],'RH',RH.total_degree(),len(RH.to_dict()),flush=True)
cD=Q(*Fr(int(D['cD'].p),int(D['cD'].q)).limit_denominator(10**6).as_integer_ratio()); rho=cD*RH
L0=madd(msc(a3,A2),msc(a1,Id)); M0=madd(msc(a3,A2),msc(a3*a3,A),msc(a3*a2-a1,Id)); Q0=madd(msc(a3,mm(At,A)),msc(a1,Id))
LN=[frac(x,1e-9) for x in D['LN']]; SC=frac(D['SC'],1e-12)
wr=[[L0[i][j]*(1/LN[i]) for j in range(4)] for i in range(2)]
w=[sum((wr[i][j]*s[j] for j in range(4)),zero) for i in range(2)]
KAP=frac(D['kap'],1e-4); J=[[rq(D['J'][i][j]) for j in range(2)] for i in range(2)]; J[1][0]=J[0][1]
P1=[[rq(D['P1'][i][j]) for j in range(4)] for i in range(4)]
for i in range(4):
    for j in range(i): P1[i][j]=P1[j][i]
Q2m=D['Q2m']; W4m=D['W4m']
def smono(m): return ctx.from_dict({tuple(m)+(0,)*(NG-4):1})
bQ=[smono(m) for m in Q2m]
Qc=[[rq(D['Q'][i][l]) for l in range(len(Q2m))] for i in range(2)]; W4c=[rq(x) for x in D['W4']]
EPS=Q(1,10**8)
M0s=[sum((M0[i][j]*s[j] for j in range(4)),zero) for i in range(4)]
W2=SC*sum((M0s[i]*Q0[i][j]*M0s[j] for i in range(4) for j in range(4)),zero) + rho*sum((P1[i][j]*s[i]*s[j] for i in range(4) for j in range(4)),zero) \
   + sum((J[i][j]*w[i]*w[j] for i in range(2) for j in range(2)),zero)
W3a=sum((w[i]*sum((Qc[i][l]*bQ[l] for l in range(len(bQ))),zero) for i in range(2)),zero)
W4=sum((W4c[l]*smono(m) for l,m in enumerate(W4m)),zero)
def Lop(cf): return sum((cf.derivative(q)*As[q] for q in range(4)),zero)
def dot(P_): return sum((P_.derivative(q)*Fs[q] for q in range(4)),zero)
SD=sum((Cap[q]*s[q] for q in range(4)),zero); vol=KAP*(Cap[0]*s[0])**2*SD*uo
dcub=sdeg(-dot(W2),3)-vol
L1d=Lop(dcub); L3d=Lop(Lop(L1d))
W3c=-(a3*a3*L3d+10*a1*a3*L1d)*ia*Q(1,9)
print('W3c terms',len(W3c.to_dict()),'deg',W3c.total_degree(),flush=True)
w00,w01,w02,w03=wr[0]; w10,w11,w12,w13=wr[1]
det=w00*w13-w03*w10
r00=-w01*s[1]-w02*s[2]; r10=-w11*s[1]-w12*s[2]
adj0=[w13*r00-w03*r10, det*s[1], det*s[2], -w10*r00+w00*r10]      # det * (point of ker w with (s1,s2))
Wphi=W3c.compose(*adj0,*G[4:])*idt**3
print('Wphi terms',len(Wphi.to_dict()),'deg',Wphi.total_degree(),flush=True)
ycub=[(0,3,0,0),(0,2,1,0),(0,1,2,0),(0,0,3,0)]
F1=[Q(*Fr(x).limit_denominator(10**6).as_integer_ratio()) for x in os.environ.get('F1','0,0,0,0').split(',')]; F2=[Q(0)]*4
if 'F1' in D and D['F1'] is not None:
    F1=[rq(x,10**6) for x in D['F1']]; F2=[rq(x,10**5) for x in D['F2']]
Wf1=rho*sum((F1[j]*smono(m) for j,m in enumerate(ycub)),zero)+rho*rho*sum((F2[j]*smono(m) for j,m in enumerate(ycub)),zero)
W=W2+W3a+Wphi+Wf1+W4
Rem=-dot(W)-vol-EPS*(sum((x**2 for x in s),zero))**2
RemF=[sdeg(-dot(rho*smono(m)),3) for m in ycub]    # d Rem3 / d F1_j
# region constraints and multipliers (as nh_sdp3, Z-cut on w block only)
UC,IC,EC,VC,ZC=[frac(float(x),1e-15) for x in D['BOX']]
mu=Q(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EP=Q(1,10000); i0=lambda L_: L_*UC*VC/(c-dE*L_)
GL=[U,UC-U,I,IC-I,E,EC-E,Vv-Q(99,100)*N/dV,VC-Vv,E-139*(Vv-N/dE)+EP,1+EP-U-I-mu*E]+[E-L_*(I-i0(Q(L_)))+EP for L_ in LAMS]+[ZC-I-E**2/(2*c)]
NRM=[frac(x,1e-12) for x in D['NRM']]
b=w+bQ; nb=len(b)
Mk=[[[rq(D['Mk'][kq][a_][b_],10**12) for b_ in range(nb)] for a_ in range(nb)] for kq in range(len(GL))]
for kq in range(len(GL)):
    for a_ in range(nb):
        for b_ in range(a_): Mk[kq][a_][b_]=Mk[kq][b_][a_]
ZK=len(GL)-1
for a_ in range(nb):
    for b_ in range(nb):
        if a_>=2 or b_>=2: Mk[ZK][a_][b_]=Q(0)
for kq in range(ZK):
    for m_,v in sdeg(GL[kq],1).to_dict().items(): assert sum(m_[4:])==0
def multcontrib(kq):
    tot=zero
    for a_ in range(nb):
        for b_ in range(a_,nb):
            if Mk[kq][a_][b_]==0: continue
            tot+=(1 if a_==b_ else 2)*Mk[kq][a_][b_]*b[a_]*b[b_]
    return GL[kq]*(1/NRM[kq])*tot
canon={}
for a_ in range(len(Q2m)):
    for b_ in range(a_,len(Q2m)):
        mm_=tuple(x+y for x,y in zip(Q2m[a_],Q2m[b_]))
        if mm_ not in canon or a_==b_: canon[mm_]=(a_,b_)
r5=sdeg(Rem,5)
for kq in range(len(GL)): r5-=sdeg(multcontrib(kq),5)
LB={0:0,1:2,2:4,3:6}
for m_,v in r5.to_dict().items():
    assert sum(m_[4:])==0,'quintic atom-dependent'
    q=next(i for i in range(4) if m_[i]>=1); kq=LB[q]; q4=tuple(m_[i]-(1 if i==q else 0) for i in range(4))
    a_,b_=canon[q4]; coef=Cap[q]/NRM[kq]*(1 if a_==b_ else 2)
    Mk[kq][2+a_][2+b_]+=v/coef; Mk[kq][2+b_][2+a_]=Mk[kq][2+a_][2+b_]
mult=[multcontrib(kq) for kq in range(len(GL))]
Rem2=Rem-sum(mult,zero)
print('quintic left',len(sdeg(Rem2,5).to_dict()),'deg6+',len(sdeg(Rem2,6,12).to_dict()),'deg<2',len(sdeg(Rem2,0,1).to_dict()),flush=True)
# ---- z = Z s ; adj: det*s = adj z
zg=[s[0],s[1],s[2],s[3]]   # reuse s-gens as z-gens in compositions
y0,y1,z2,z3=zg
r0=z2-w01*y0-w02*y1; r1=z3-w11*y0-w12*y1
adj=[w13*r0-w03*r1, det*y0, det*y1, -w10*r0+w00*r1]     # det*s as polynomials in z (z-gens = s-gens)
def toz(P_): return P_.compose(*adj,*G[4:])
print('det deg',det.total_degree(),len(det.to_dict()),flush=True)
def zcoef(P_,mz): return ctx.from_dict({(0,0,0,0)+m_[4:]:v for m_,v in P_.to_dict().items() if m_[:4]==tuple(mz)})
R2z=toz(sdeg(Rem2,2))
G1h={}
for i in range(4):
    for j in range(i,4):
        mz=[0]*4; mz[i]+=1; mz[j]+=1; Xq=zcoef(R2z,mz)*(1 if i==j else Q(1,2))
        if i<2:
            assert sum(m_[6]+m_[7] for m_ in Xq.to_dict())==0
            qq,r=divmod(Xq,rho)
            print('G1h',i,j,'rem terms',len(r.to_dict()),'quot terms',len(qq.to_dict()),'deg',qq.total_degree(),flush=True)
            assert r==0,'NOT DIVISIBLE'
            G1h[(i,j)]=qq
        else: G1h[(i,j)]=Xq     # ww part of adj'C adj (to be split rho*G1ww + G2ww)
R3z=toz(sdeg(Rem2,3))
def clear(P_,gi,base):     # multiply by base^K and use atom*base=1  (atom = gen gi)
    dd=P_.to_dict(); K=max([m_[gi] for m_ in dd]+[0]); out=zero; byE={}
    for m_,v in dd.items():
        e=m_[gi]; mm_=list(m_); mm_[gi]=0; byE.setdefault(e,{})[tuple(mm_)]=v
    for e,dct in byE.items(): out+=ctx.from_dict(dct)*base**(K-e)
    return K,out
Kia,P3=clear(R3z,7,a1*a1); Kid,P3=clear(P3,8,det); Kia=int(Kia); Kid=int(Kid)
print('cubic scale: a1^2^%d det^(3+%d)'%(Kia,Kid),flush=True)
def yonly_of(Pz): return ctx.from_dict({m_:v for m_,v in Pz.to_dict().items() if m_[2]==0 and m_[3]==0})
# numeric suggestion for F1: y-only cubic of Rem2 on ker w at sample points, per unit rho
def atomsub0(t):
    t=Q(*Fr(t).limit_denominator(10**9).as_integer_ratio()); pp=(t-dI)/((t+1)*(t+k)); VV=t*pp; sub={'p':pp,'V':VV}
    def e_(P_): d_=P_.subs(sub).to_dict(); return Q(list(d_.values())[0]) if d_ else Q(0)
    sub['uo']=1/e_(U0); sub['ia']=1/e_(a1)**2; sub['id']=1/e_(det); return sub
def ycoefs(P3s,sub):
    Ps=P3s.subs(sub); Pz=Ps.compose(*[ctx.from_dict({})+x for x in [x_.subs(sub) for x_ in adj0]],*G[4:]) if False else None
    a0s=[x.subs(sub) for x in adj0]; dv=float(list(det.subs(sub).to_dict().values())[0])
    Py=Ps.compose(*a0s,*G[4:]); dd=Py.to_dict()
    return np.array([float(dd.get(m+(0,)*5,0))/dv**3 for m in ycub])
r3=sdeg(Rem2,3); rows=[];rhs=[]
for tq in ['14.93','14.98','15.03','15.08']:
    sub=atomsub0(tq); rv=float(list(rho.subs(sub).to_dict().values())[0])
    base=ycoefs(r3,sub); Mf=np.array([ycoefs(RemF[j],sub) for j in range(4)]).T
    rows.append(Mf/rv); rhs.append(-base/rv); print('t',tq,'yyy/rho',np.round(base/rv,2),flush=True)
F1s=np.linalg.lstsq(np.vstack(rows),np.concatenate(rhs),rcond=None)[0]+np.array([float(x) for x in F1])
print('suggest F1=%s'%(','.join('%.6g'%x for x in F1s)),flush=True)
yonly=ctx.from_dict({m_:v for m_,v in P3.to_dict().items() if m_[2]==0 and m_[3]==0})
Ct,r=divmod(yonly,rho)
print('cubic y-only terms',len(yonly.to_dict()),'rem',len(r.to_dict()),'Ct terms',len(Ct.to_dict()),'deg',Ct.total_degree(),flush=True)
assert r==0,'CUBIC NOT DIVISIBLE'
pickle.dump(dict(G1h={k_:v.to_dict() for k_,v in G1h.items()},Ct=Ct.to_dict(),P3=P3.to_dict(),Rem2=Rem2.to_dict(),Mk=Mk,names=names,
   det=det.to_dict(),rho=rho.to_dict(),a1=a1.to_dict(),wr=[[x.to_dict() for x in r_] for r_ in wr],KAP=KAP,cD=cD,SC=SC),open('nh_pv_part.pkl','wb'))
print('PV_PART_DONE',flush=True)
# ================= part 2 (v4): mirror pinned SDP; G1 on z7=(y0,y1,w0,w1,y0^2,y0y1,y1^2) scaled by rho =================
S0=D['samples']; nq=len(Q2m); idx={tuple(m):l for l,m in enumerate(Q2m)}
yyl=[idx[(0,2,0,0)],idx[(0,1,1,0)],idx[(0,0,2,0)]]
SCL3=lambda dv,a1v: dv**(3+Kid)*a1v**(2*Kia)
Qz=[{},{}]
for m_,v in P3.to_dict().items():
    if m_[2]==0 and m_[3]==0: continue
    i=0 if m_[2]>0 else 1; mm_=list(m_); mm_[2+i]-=1; Qz[i][tuple(mm_)]=v
Qz=[ctx.from_dict(x) for x in Qz]; Zs=[s[1],s[2],w[0],w[1]]
Qs=[x.compose(*Zs,*G[4:]) for x in Qz]
def s2coef(P_):
    out=[zero]*nq
    for m_,v in P_.to_dict().items(): out[idx[m_[:4]]]+=ctx.from_dict({(0,0,0,0)+m_[4:]:v})
    return out
GwQt=[[x*Q(1,2) for x in s2coef(Qs[i])] for i in range(2)]          # total w x mons2 cross (hat scale SCL3)
NULL=[[[x*Q(1,2) for x in s2coef(s[a_]*w[1])],[-x*Q(1,2) for x in s2coef(s[a_]*w[0])]] for a_ in range(4)]
ctm=[zcoef(Ct,(3,0,0,0)),zcoef(Ct,(2,1,0,0)),zcoef(Ct,(1,2,0,0)),zcoef(Ct,(0,3,0,0))]   # hat scale SCL3 (y-only cubic = rho*Ct/SCL3)
def atomsub(tq):
    t=Q(*Fr(str(tq)).limit_denominator(10**9).as_integer_ratio()); pp=(t-dI)/((t+1)*(t+k)); VV=t*pp; sub={'p':pp,'V':VV}
    sub['uo']=1/ev(U0,sub); sub['ia']=1/ev(a1,sub)**2; sub['id']=1/ev(det,sub); return sub
def ev(P_,sub):
    d_=P_.subs(sub).to_dict(); return Q(list(d_.values())[0]) if d_ else Q(0)
def evf(P_,sub): return float(ev(P_,sub))
# collect per-sample free parts from SDP
fits={'Y':[],'Gwy':[],'K':[],'ab':[],'cf':[],'rho':[]}
for smp in S0:
    sub=atomsub(float(smp['t'])); dv=evf(det,sub); a1v=evf(a1,sub); rv=evf(rho,sub); sc3=SCL3(dv,a1v)
    G1s=np.array(smp['G1']); G2s=np.array(smp['G2'])
    fits['rho'].append(rv); fits['Y'].append(G1s[2:4,2:4]); fits['Gwy'].append(G1s[2:4,4:7]); fits['K'].append(G1s[4:7,4:7])
    fits['ab'].append([G1s[0,5],G1s[1,5]])
    # cross: total(mine) = G2wQ_sdp + rho*G1_{w,yy} (on yy columns) + null
    tot=np.array([[evf(GwQt[i][l],sub)/sc3 for l in range(nq)] for i in range(2)])
    sdp=G2s[:2,2:].copy()
    for i in range(2):
        for a_ in range(3): sdp[i,yyl[a_]]+=rv*G1s[2+i,4+a_]
    Nm=np.array([[evf(NULL[a_][i][l],sub) for i in range(2) for l in range(nq)] for a_ in range(4)]).T
    cf=np.linalg.lstsq(Nm,(sdp-tot).ravel(),rcond=None)[0]; fits['cf'].append(cf*sc3)
    g1y=np.array([[evf(G1h[(min(i,j),max(i,j))],sub)/dv**2 for j in range(2)] for i in range(2)])
    ctv=[evf(c_,sub)/sc3 for c_ in ctm]
    print('t %.4f rho %.3g  G1yy err %.2g  nullres %.3g  y0^3: mine %.4g sdp %.4g'%(smp['t'],rv,np.abs(g1y-G1s[:2,:2]).max(),np.abs(Nm@cf-(sdp-tot).ravel()).max(),ctv[0],2*G1s[0,4]),flush=True)
DEG=int(os.environ.get('FDEG','2')); rs=np.array(fits['rho'])
def pfit(arr,den=10**8):   # polynomial in rho with rational coeffs -> mpoly in atoms
    arr=np.array(arr); cf=np.polyfit(rs,arr.reshape(len(rs),-1),DEG)
    return [[sum((rq(cf[DEG-e][j],den)*rho**e for e in range(DEG+1)),zero)] for j in range(arr.reshape(len(rs),-1).shape[1])]
Yp=pfit(fits['Y']); Gwyp=pfit(fits['Gwy']); Kp=pfit(fits['K']); abp=pfit(fits['ab']); cfp=pfit(fits['cf'],10**6)

if os.environ.get('POLISH'):
    # polish SDP: free data = polynomials in u=rho/rmax (deg DEG), maximise min eig of EXACT G1,G2 on a dense t-grid
    import cvxpy as cp
    pg=[float(x) for x in os.environ['POLISH'].split(',')]
    rmax=float(max(rs)); G2shq=D['G2sh']
    acc0=sdeg(Rem2,4)
    for a_ in range(nq):
        for b_ in range(a_,nq):
            if (a_,b_) in set(canon.values()): continue
            acc0-=(1 if a_==b_ else 2)*rq(G2shq[a_][b_],10**10)*bQ[a_]*bQ[b_]
    slot={v_:m_ for m_,v_ in canon.items()}; slotP={k_:zcoef(acc0,m_) for k_,m_ in slot.items()}
    Kslot={}
    for a_ in range(3):
        for b_ in range(3):
            mm_=tuple(x+y_ for x,y_ in zip(Q2m[yyl[a_]],Q2m[yyl[b_]])); Kslot.setdefault(canon[mm_],[]).append((a_,b_))
    cY=cp.Variable((DEG+1,4)); cGy=cp.Variable((DEG+1,6)); cK=cp.Variable((DEG+1,9)); cab=cp.Variable((DEG+1,2)); ccf=cp.Variable((DEG+1,4))
    # init from fits
    def init(arr): 
        arr=np.array(arr); return np.polyfit(rs/rmax,arr.reshape(len(rs),-1),DEG)[::-1]
    for v_,arr in ((cY,fits['Y']),(cGy,fits['Gwy']),(cK,fits['K']),(cab,fits['ab']),(ccf,fits['cf'])): v_.value=init(arr)
    cfscale=np.abs(ccf.value).max(axis=0)+1e-12
    flp=cp.Variable(); cons=[cY[:,1]==cY[:,2]]+[cK[:,3*a_+b_]==cK[:,3*b_+a_] for a_ in range(3) for b_ in range(a_+1,3)]
    for tq in pg:
        sub=atomsub(tq); dv=evf(det,sub); a1v=evf(a1,sub); rv=evf(rho,sub); sc3=SCL3(dv,a1v); u=rv/rmax
        P_=lambda C: sum(C[e]*u**e for e in range(DEG+1))
        Yv=P_(cY); Gyv=P_(cGy); Kv=P_(cK); abv=P_(cab); cfv=P_(ccf)
        ct=[evf(c_,sub)/sc3 for c_ in ctm]
        g1c=np.zeros((7,7))
        for i in range(2):
            for j in range(i,4): g1c[i,j]=g1c[j,i]=evf(G1h[(i,j)],sub)/dv**2
        E=lambda i,j: (lambda M: (M.__setitem__((i,j),1),M.__setitem__((j,i),1),M)[2])(np.zeros((7,7)))
        g1=g1c
        g1=g1+Yv[0]*E(2,2)+Yv[1]*E(2,3)+Yv[3]*E(3,3)
        for i in range(2):
            for a_ in range(3): g1=g1+Gyv[3*i+a_]*E(2+i,4+a_)
        for a_ in range(3):
            for b_ in range(a_,3): g1=g1+Kv[3*a_+b_]*E(4+a_,4+b_)
        cxc=np.array([[ct[0]/2,0,ct[2]/2],[ct[1]/2,0,ct[3]/2]])
        for i in range(2):
            for a_ in range(3): g1=g1+cxc[i,a_]*E(i,4+a_)
        g1=g1+abv[0]*(E(0,5)-E(1,4))+abv[1]*(E(1,5)-E(0,6))
        nb2=2+nq; E2=lambda i,j: (lambda M: (M.__setitem__((i,j),1),M.__setitem__((j,i),1),M)[2])(np.zeros((nb2,nb2)))
        g2=np.zeros((nb2,nb2))
        for i in range(2):
            for j in range(i,2): g2[i,j]=g2[j,i]=evf(G1h[(2+i,2+j)],sub)/dv**2
            for l in range(nq): g2[i,2+l]=g2[2+l,i]=evf(GwQt[i][l],sub)/sc3
        for a_ in range(nq):
            for b_ in range(a_,nq):
                if (a_,b_) in slot: g2[2+a_,2+b_]=g2[2+b_,2+a_]=evf(slotP[(a_,b_)],sub)*(1 if a_==b_ else 0.5)
                else: g2[2+a_,2+b_]=g2[2+b_,2+a_]=float(G2shq[a_][b_])
        G2e=g2
        G2e=G2e-rv*(Yv[0]*E2(0,0)+Yv[1]*E2(0,1)+Yv[3]*E2(1,1))
        Nn=[[[evf(NULL[a_][i][l],sub)/sc3 for l in range(nq)] for i in range(2)] for a_ in range(4)]
        for a_ in range(4):
            M_=np.zeros((nb2,nb2))
            for i in range(2):
                for l in range(nq): M_[i,2+l]=M_[2+l,i]=Nn[a_][i][l]
            G2e=G2e+cfv[a_]*M_
        for i in range(2):
            for a_ in range(3): G2e=G2e-rv*Gyv[3*i+a_]*E2(i,2+yyl[a_])
        for sl_,lst in Kslot.items():
            fac=1 if sl_[0]==sl_[1] else 0.5
            for (a_,b_) in lst: G2e=G2e-rv*fac*Kv[3*a_+b_]*E2(2+sl_[0],2+sl_[1])
        cons+=[g1>>flp*np.eye(7),G2e>>flp*np.eye(nb2)]
    prob=cp.Problem(cp.Maximize(flp),cons+[flp<=1])
    prob.solve(solver='CLARABEL'); print('POLISH',prob.status,'floor',flp.value,flush=True)
    def topoly(C,den=10**8):
        return [[sum((rq(C.value[e][j]/rmax**e,den)*rho**e for e in range(DEG+1)),zero)] for j in range(C.shape[1])]
    Yp=topoly(cY); Gwyp=topoly(cGy); Kp=topoly(cK); abp=topoly(cab); cfp=topoly(ccf,10**6)
Yp=[[Yp[0][0],Yp[1][0]],[Yp[2][0],Yp[3][0]]]; Gwy=[[Gwyp[3*i+a_][0] for a_ in range(3)] for i in range(2)]
Kpm=[[Kp[3*a_+b_][0] for b_ in range(3)] for a_ in range(3)]
for a_ in range(3):
    for b_ in range(a_): Kpm[a_][b_]=Kpm[b_][a_]
Yp[1][0]=Yp[0][1]
# G2 cross (hat scale): GwQ = total + null(cf) - rho*SCL3*Gwy on yy columns  (SCL3 symbolic)
SC3=det**(3+Kid)*(a1*a1)**Kia
GwQ=[[GwQt[i][l]+sum((cfp[a_][0]*NULL[a_][i][l] for a_ in range(4)),zero) for l in range(nq)] for i in range(2)]
for i in range(2):
    for a_ in range(3): GwQ[i][yyl[a_]]-=rho*SC3*Gwy[i][a_]
# G1 y x yy (hat scale SCL3): y0^3:(y0,y0^2) ; y0^2y1: (y0,y0y1)=a,(y1,y0^2)=rest ; y0y1^2: (y1,y0y1)=b,(y0,y1^2)=rest ; y1^3:(y1,y1^2)
aH=abp[0][0]*SC3; bH=abp[1][0]*SC3
Cx=[[ctm[0]*Q(1,2), aH, ctm[2]*Q(1,2)-bH],[ctm[1]*Q(1,2)-aH, bH, ctm[3]*Q(1,2)]]
G1ww={(i,j):det*det*Yp[i-2][j-2] for i in range(2,4) for j in range(i,4)}
G2ww={(i,j):G1h[(i,j)]-rho*G1ww[(i,j)] for i in range(2,4) for j in range(i,4)}
# quartic slack: Rem2_4 - rho*(yy)'K(yy) - shared - rho*... (G1 w x yy is cubic; K quartic)
G2sh=D['G2sh']
acc=sdeg(Rem2,4)
for a_ in range(3):
    for b_ in range(3): acc-=rho*Kpm[a_][b_]*bQ[yyl[a_]]*bQ[yyl[b_]]
QQ={}; slack=set(canon.values())
for a_ in range(nq):
    for b_ in range(a_,nq):
        if (a_,b_) in slack: continue
        QQ[(a_,b_)]=rq(G2sh[a_][b_],10**10)*one; acc-=(1 if a_==b_ else 2)*rq(G2sh[a_][b_],10**10)*bQ[a_]*bQ[b_]
for m_,(a_,b_) in canon.items(): QQ[(a_,b_)]=zcoef(acc,m_)*(1 if a_==b_ else Q(1,2))
print('QQ slack max terms',max(len(v.to_dict()) for v in QQ.values()),flush=True)
def mats(sub):
    dv=evf(det,sub); a1v=evf(a1,sub); rv=evf(rho,sub); sc3=SCL3(dv,a1v)
    g1=np.zeros((7,7))
    for i in range(4):
        for j in range(i,4): g1[i,j]=g1[j,i]=evf(G1h[(i,j)] if i<2 else G1ww[(i,j)],sub)/dv**2
    for i in range(2):
        for a_ in range(3): g1[i,4+a_]=g1[4+a_,i]=evf(Cx[i][a_],sub)/sc3; g1[2+i,4+a_]=g1[4+a_,2+i]=evf(Gwy[i][a_],sub)
    for a_ in range(3):
        for b_ in range(3): g1[4+a_,4+b_]=evf(Kpm[a_][b_],sub)
    g2=np.zeros((2+nq,2+nq))
    for i in range(2):
        for j in range(i,2): g2[i,j]=g2[j,i]=evf(G2ww[(2+i,2+j)],sub)/dv**2
        for l in range(nq): g2[i,2+l]=g2[2+l,i]=evf(GwQ[i][l],sub)/sc3
    for (a_,b_),v_ in QQ.items(): g2[2+a_,2+b_]=g2[2+b_,2+a_]=evf(v_,sub)
    return g1,g2,rv
tg=[float(x) for x in os.environ.get('TGRID','14.91687,14.918,14.92,14.93,14.94,14.95,14.965,14.98,15.0,15.015,15.03,15.05,15.07,15.085,15.1').split(',')]
for tq in tg:
    g1,g2,rv=mats(atomsub(tq))
    print('t %.5f rho %.3g eigG1 %.4g eigG2 %.4g'%(tq,rv,np.linalg.eigvalsh(g1).min(),np.linalg.eigvalsh(g2).min()),flush=True)
print('PV_DONE',flush=True)
# ---------- exact rational check of the full identity at rational t (atoms exact on the curve) ----------
def exact_check(tq):
    sub=atomsub(tq); E_=lambda P_: ev(P_,sub); rv=E_(rho); dv=E_(det); sc3=E_(SC3)
    wv=[x.subs(sub) for x in w]; z=[s[1],s[2],wv[0],wv[1],s[1]*s[1],s[1]*s[2],s[2]*s[2]]; bv=wv+[x for x in bQ]
    G1e={}
    for i in range(4):
        for j in range(i,4): G1e[(i,j)]=E_(G1h[(i,j)])/dv**2 if i<2 else E_(G1ww[(i,j)])/dv**2
    for i in range(2):
        for a_ in range(3): G1e[(i,4+a_)]=E_(Cx[i][a_])/sc3; G1e[(2+i,4+a_)]=E_(Gwy[i][a_])
    for a_ in range(3):
        for b_ in range(a_,3): G1e[(4+a_,4+b_)]=E_(Kpm[a_][b_])
    G2e={}
    for i in range(2):
        for j in range(i,2): G2e[(i,j)]=E_(G2ww[(2+i,2+j)])/dv**2
        for l in range(nq): G2e[(i,2+l)]=E_(GwQ[i][l])/sc3
    for (a_,b_),v_ in QQ.items(): G2e[(2+a_,2+b_)]=E_(v_)
    rhs=zero
    for (i,j),v_ in G1e.items(): rhs+=(1 if i==j else 2)*rv*v_*z[i]*z[j]
    for (i,j),v_ in G2e.items(): rhs+=(1 if i==j else 2)*v_*bv[i]*bv[j]
    diff=Rem2.subs(sub)-rhs
    g1=np.zeros((7,7)); g2=np.zeros((2+nq,2+nq))
    for (i,j),v_ in G1e.items(): g1[i,j]=g1[j,i]=float(v_)
    for (i,j),v_ in G2e.items(): g2[i,j]=g2[j,i]=float(v_)
    print('EXACT t',tq,'identity residual terms',len(diff.to_dict()),'eigs',np.linalg.eigvalsh(g1).min(),np.linalg.eigvalsh(g2).min(),flush=True)
    return len(diff.to_dict())==0
ok=all(exact_check(x) for x in (14.91687,14.95,15.0333,15.1))
print('EXACT_IDENTITY_OK' if ok else 'EXACT_IDENTITY_FAIL',flush=True)
cert=dict(rho=rho.to_dict(),det=det.to_dict(),a1=a1.to_dict(),G1h={k_:v.to_dict() for k_,v in G1h.items()},G1ww={k_:v.to_dict() for k_,v in G1ww.items()},
  Cx=[[x.to_dict() for x in r_] for r_ in Cx],Gwy=[[x.to_dict() for x in r_] for r_ in Gwy],K=[[x.to_dict() for x in r_] for r_ in Kpm],
  G2ww={k_:v.to_dict() for k_,v in G2ww.items()},GwQ=[[x.to_dict() for x in r_] for r_ in GwQ],QQ={k_:v.to_dict() for k_,v in QQ.items()},
  Rem2=Rem2.to_dict(),w=[x.to_dict() for x in w],names=names,Kid=Kid,Kia=Kia,Q2m=Q2m)
pickle.dump(cert,open(os.environ.get('CERT','nh_pv_cert.pkl'),'wb')); print('CERT_SAVED',flush=True)
