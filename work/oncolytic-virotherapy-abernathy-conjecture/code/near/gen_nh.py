# Near-Hopf tile -> univariate (in t) integer-polynomial data for Lean reflection.
# Objects from nh_pv cert (atoms p,V,uo,ia,id,U; s0..s3).  Along the curve:
#   q=(t+1)(t+k), pn=t-dI, p=pn/q, V=t pn/q, U=U0n/q (U0n=q-pn-t pn-k pn), uo=q/U0n,
#   a1=a1n/q^ea, det=detn/q^ed  (a1,det polys in p,V,U), ia=q^(2ea)/a1n^2, id=q^ed/detn.
# A rational function is stored as (N, e) with N in Q[t] (fmpq_poly) and e=(eq,eU,ea,ed): value = N / (q^eq U0n^eU a1n^(2ea) detn^ed)
import pickle, sys
from flint import fmpq_poly as QP, fmpq as Q, fmpz_poly as ZP, fmpz
k=Q(135796,10)/Q(112903,100000); dI=Q(322581,100000)
T=QP([0,1]); q=(T+1)*(T+k); pn=T-dI; U0n=q-pn-T*pn-k*pn
class Conv:
    def __init__(s,names,a1d,detd):
        s.names=names; s.ix={n:i for i,n in enumerate(names)}
        s.cache={}
        s.a1n,s.ea=s.pvU(a1d); s.detn,s.ed=s.pvU(detd)
        s.basis=[q,U0n,s.a1n**2,s.detn]
    def P(s,base,e,tag):
        key=(tag,e)
        if key not in s.cache: s.cache[key]=base**e
        return s.cache[key]
    def ex(s,m,nm): return int(m[s.ix[nm]]) if nm in s.ix else 0
    def pvU(s,d):
        # poly in p,V,U only -> (num, qpow): value = num/q^qpow
        D=max(s.ex(m,'p')+s.ex(m,'V')+s.ex(m,'U') for m in d); num=QP([0])
        for m,c in d.items():
            a,b,u=s.ex(m,'p'),s.ex(m,'V'),s.ex(m,'U')
            num+=c*s.P(pn,a+b,'pn')*s.P(T,b,'t')*s.P(U0n,u,'U0n')*s.P(q,D-a-b-u,'q')
        return num,D
    def coef(s,d):
        # atom polynomial (dict over full names with s-exps zero) -> (N,(eq,eU,ea,ed))
        if not d: return QP([0]),(0,0,0,0)
        tm=[]
        for m,c in d.items():
            a,b,u,cc,dd,ee=[s.ex(m,n) for n in ('p','V','U','uo','ia','id')]
            qe=(a+b+u)-cc-2*s.ea*dd-s.ed*ee          # net q power in the denominator
            tm.append((c,a,b,u,cc,dd,ee,qe))
        eq=max(x[-1] for x in tm); eU=max(x[4] for x in tm); ea=max(x[5] for x in tm); ed=max(x[6] for x in tm)
        N=QP([0])
        for c,a,b,u,cc,dd,ee,qe in tm:
            N+=c*s.P(pn,a+b,'pn')*s.P(T,b,'t')*s.P(U0n,u+eU-cc,'U0n')*s.P(s.a1n,2*(ea-dd),'a1n')*s.P(s.detn,ed-ee,'detn')*s.P(q,eq-qe,'q')
        if eq<0: N=N*s.P(q,-eq,'q'); eq=0
        return N,(eq,eU,ea,ed)
    def obj(s,d):
        # polynomial in s with atom coeffs -> {smon:(N,e)}
        by={}
        for m,c in d.items():
            sm=tuple(int(x) for x in m[:4]); rest=tuple(0 for _ in range(4))+tuple(m[4:])
            by.setdefault(sm,{})[rest]=c
        return {sm:s.coef(dd) for sm,dd in by.items()}
    def lift(s,N,e,E):
        # N/den(e) = (N * den(E)/den(e)) / den(E)   (requires E>=e componentwise)
        f=[E[i]-e[i] for i in range(4)]; assert min(f)>=0,(e,E)
        return N*s.P(q,f[0],'q')*s.P(U0n,f[1],'U0n')*s.P(s.a1n,2*f[2],'a1n')*s.P(s.detn,f[3],'detn')
    def common(s,objs):
        # objs: dict key->(N,e) ; returns (dict key->N over common den, E)
        E=tuple(max(e[i] for N,e in objs.values()) for i in range(4))
        return {k_:s.lift(N,e,E) for k_,(N,e) in objs.items()},E
def emax(*es): return tuple(max(e[i] for e in es) for i in range(4))
def eadd(*es): return tuple(sum(e[i] for e in es) for i in range(4))
def esub(a,b): return tuple(a[i]-b[i] for i in range(4))

# ---------------------------------------------------------------- assembly
def build(certfile):
    C=pickle.load(open(certfile,'rb')); names=C['names']
    cv=Conv(names,C['a1'],C['det'])
    NA=len(names)-4
    def atomdict(d): return {tuple(m):c for m,c in d.items()}
    def divdet(Ne,a,b):     # divide (N,e) by det^a * (a1^2)^b
        N,e=Ne; eq=e[0]-a*cv.ed-2*b*cv.ea
        if eq<0: N=N*q**(-eq); eq=0
        return N,(eq,e[1],e[2]+b,e[3]+a)
    def lin(d): return cv.obj(atomdict(d))
    out={}
    out['W']=lin(C['W']); out['F']=[lin(f) for f in C['Fs']]; out['vol']=lin(C['vol'])
    out['g']=[lin(g) for g in C['GL']]; out['w']=[lin(x) for x in C['w']]
    out['rho']=cv.coef(atomdict(C['rho']))
    Kid,Kia=C['Kid'],C['Kia']
    G1={}
    for (i,j),d in C['G1h'].items():
        if i<2: G1[(i,j)]=divdet(cv.coef(atomdict(d)),2,0)
    for (i,j),d in C['G1ww'].items(): G1[(i,j)]=divdet(cv.coef(atomdict(d)),2,0)
    for i in range(2):
        for a in range(3):
            G1[(i,4+a)]=divdet(cv.coef(atomdict(C['Cx'][i][a])),3+Kid,Kia); G1[(2+i,4+a)]=cv.coef(atomdict(C['Gwy'][i][a]))
    for a in range(3):
        for b in range(a,3): G1[(4+a,4+b)]=cv.coef(atomdict(C['K'][a][b]))
    nq=len(C['Q2m']); G2={}
    for (i,j),d in C['G2ww'].items(): G2[(i-2,j-2)]=divdet(cv.coef(atomdict(d)),2,0)
    for i in range(2):
        for l in range(nq): G2[(i,2+l)]=divdet(cv.coef(atomdict(C['GwQ'][i][l])),3+Kid,Kia)
    for (a,b),d in C['QQ'].items(): G2[(2+a,2+b)]=cv.coef(atomdict(d))
    out['G1']=G1; out['G2']=G2; out['cv']=cv; out['C']=C
    return out

# ---------------- MP helpers (dict smon -> QP) ----------------
def mp_add(*Ps):
    out={}
    for P in Ps:
        for m,c in P.items():
            out[m]=out.get(m,QP([0]))+c
    return {m:c for m,c in out.items() if c!=0}
def mp_mul(P,R):
    out={}
    for m,c in P.items():
        for n,d in R.items():
            k_=tuple(a+b for a,b in zip(m,n)); out[k_]=out.get(k_,QP([0]))+c*d
    return {m:c for m,c in out.items() if c!=0}
def mp_scale(P,c): return {m:v*c for m,v in P.items()}
def mp_lie(P,F):
    out={}
    for m,c in P.items():
        for i in range(4):
            if m[i]==0: continue
            mm=list(m); mm[i]-=1; out=mp_add(out,mp_mul({tuple(mm):c*m[i]},F[i]))
    return out
def mp_qf(G,v):     # G dict (i,j)->QP upper-tri ; v list of MP
    out={}
    for (i,j),g in G.items():
        f=1 if i==j else 2
        out=mp_add(out,mp_scale(mp_mul(v[i],v[j]),g*f))
    return out
def smon(m): return {tuple(m):QP([1])}

def make_even(cv,P,E):
    if E[3]%2==1:
        P={m:c*cv.detn for m,c in P.items()} if isinstance(P,dict) else P*cv.detn
        E=(E[0],E[1],E[2],E[3]+1)
    return P,E
def assemble(B):
    cv=B['cv']; C=B['C']
    W,EW=cv.common(B['W']); W,EW=make_even(cv,W,EW)
    Fall={}
    for i,f in enumerate(B['F']):
        for m,v in f.items(): Fall[(i,m)]=v
    Fc,EF=cv.common(Fall); Fc,EF=make_even(cv,Fc,EF)
    F=[{m:v for (i_,m),v in Fc.items() if i_==i} for i in range(4)]
    vol,Ev=cv.common(B['vol']); vol,Ev=make_even(cv,vol,Ev)
    wall={}
    for i,f in enumerate(B['w']):
        for m,v in f.items(): wall[(i,m)]=v
    wc,Ew=cv.common(wall); wc,Ew=make_even(cv,wc,Ew)
    wh=[{m:v for (i_,m),v in wc.items() if i_==i} for i in range(2)]
    dw=cv.lift(QP([1]),(0,0,0,0),Ew)          # den(Ew) as polynomial
    bQ=[smon(m) for m in C['Q2m']]
    bh=wh+[mp_scale(x,dw) for x in bQ]
    zh=[mp_scale(smon((0,1,0,0)),dw),mp_scale(smon((0,0,1,0)),dw),wh[0],wh[1],
        mp_scale(smon((0,2,0,0)),dw),mp_scale(smon((0,1,1,0)),dw),mp_scale(smon((0,0,2,0)),dw)]
    rhoN,Er=B['rho']; rhoN,Er=make_even(cv,rhoN,Er)
    G1,EG1=cv.common(B['G1']); G1,EG1=make_even(cv,G1,EG1)
    G2,EG2=cv.common(B['G2']); G2,EG2=make_even(cv,G2,EG2)
    gs=[]; Egs=[]
    for g in B['g']:
        gc,Eg=cv.common(g); gc,Eg=make_even(cv,gc,Eg); gs.append(gc); Egs.append(Eg)
    pieces={'lie':eadd(EW,EF),'vol':Ev,'rho':eadd(Er,Ew,Ew,EG1),'G2':eadd(Ew,Ew,EG2)}
    for kq,Eg in enumerate(Egs): pieces['m%d'%kq]=eadd(Eg,Ew,Ew)
    Et=emax(*pieces.values()); Et=(Et[0],Et[1],Et[2],Et[3]+(Et[3]%2))
    cof={k_:cv.lift(QP([1]),E_,Et) for k_,E_ in pieces.items()}
    Dt=cv.lift(QP([1]),(0,0,0,0),Et)
    # identity pieces (all multiplied by den(Et)):
    EPS=C['EPS']; s2={(2,0,0,0):QP([1]),(0,2,0,0):QP([1]),(0,0,2,0):QP([1]),(0,0,0,2):QP([1])}
    P_lie=mp_lie(mp_scale(W,cof['lie']),F)
    P_vol=mp_scale(vol,cof['vol'])
    P_eps=mp_scale(mp_mul(s2,s2),Dt*EPS)
    P_rho=mp_scale(mp_qf(G1,zh),rhoN*cof['rho'])
    P_G2=mp_scale(mp_qf(G2,bh),cof['G2'])
    Mk=C['Mk']; NRM=C['NRM']; nb=len(bh); P_m=[]
    for kq in range(len(gs)):
        Mq={(i,j):QP([Mk[kq][i][j]]) for i in range(nb) for j in range(i,nb) if Mk[kq][i][j]!=0}
        P_m.append(mp_scale(mp_mul(gs[kq],mp_qf(Mq,bh)),cof['m%d'%kq]*(1/NRM[kq])))
    tot=mp_add(P_lie,P_vol,P_eps,P_rho,P_G2,*P_m)
    return dict(W=W,EW=EW,F=F,EF=EF,vol=vol,Ev=Ev,wh=wh,Ew=Ew,bh=bh,zh=zh,rho=rhoN,Er=Er,G1=G1,EG1=EG1,G2=G2,EG2=EG2,
                gs=gs,Egs=Egs,cof=cof,Et=Et,Dt=Dt,tot=tot,pieces=pieces)

if __name__=='__main__':
    import time; t0=time.time()
    B=build(sys.argv[1]); print('built %.0fs'%(time.time()-t0),flush=True)
    A=assemble(B); print('assembled %.0fs'%(time.time()-t0),flush=True)
    print('Et',A['Et'],'Dt deg',A['Dt'].degree(),'pieces',A['pieces'])
    print('IDENTITY residual monomials:',len(A['tot']),flush=True)
    print('max deg W',max(v.degree() for v in A['W'].values()),'G1',max(v.degree() for v in A['G1'].values()),'G2',max(v.degree() for v in A['G2'].values()))
