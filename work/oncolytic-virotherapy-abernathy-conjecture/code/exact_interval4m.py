# EXACT rounding of a degree-4 interval certificate (sos_interval4.py output, OUT=d4).
import numpy as np, sympy as sp, pickle, sys, os, itertools
R=sp.Rational
iv=sys.argv[1]; OUT=os.environ.get('OUT','fm')
sol=pickle.load(open('../results/interval%s_%s.pkl'%(OUT,iv.replace(',','_')),'rb'))
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
UC,IC,EC,VC,ZC=[R(x) for x in sol['caps'].split(',')]; Cap=[UC,IC,EC,VC]
corners=sol['corners']; Pm=sol['Pm']; B0=sol['B0']; Bk=sol['Bk']; NORM=sol['NORM']
tau=R(int(sol['tau']*500),1000)
S=sp.symbols('s0:4'); d=[Cap[k]*S[k] for k in range(4)]
rat=lambda v,den: R(int(round(float(v)*den)),den)
mono=lambda m: sp.prod([S[k]**m[k] for k in range(4)])
madd=lambda *ms: tuple(sum(m[k] for m in ms) for k in range(4))
pc=[rat(v,10**9) for v in sol['pc']]
P=sum(cf*mono(m) for cf,m in zip(pc,Pm))
def polyd(e):
    q=sp.Poly(sp.expand(e),*S); return dict(zip(q.monoms(),q.coeffs()))
mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EPS=R(1,10000)
i0=lambda L: L*UC*VC/(c-dE*L)
eE=[c*p/dE for (N,p) in corners]; elo,ehi=min(eE),max(eE)
NG=len(NORM); nb=len(Bk); n0=len(B0)
Ms=[sp.Matrix(nb,nb,lambda i,j: rat((sol['Ms'][k][i][j]+sol['Ms'][k][j][i])/2,10**12)) for k in range(NG)]
T=[];Gd=[]
for (N,p) in corners:
    Eof=c*p/dE; Vof=(N+al*dI*p)/dV; Uof=1-p-Vof-Eof; x0=[Uof,p,Eof,Vof]
    X=[x0[k]+d[k] for k in range(4)]; U,I,E,V=X; us=sum(d)
    Fd=[-(U)*us, x0[0]*d[3]+x0[3]*d[0]+d[0]*d[3]-x0[1]*d[2]-x0[2]*d[1]-d[1]*d[2]-dI*d[1], c*d[1]-dE*d[2], al*dI*d[1]-dV*d[3]]
    Pdot=sum(sp.diff(P,S[k])*Fd[k]/Cap[k] for k in range(4))
    T.append(polyd(d[0]*us-Pdot-tau*sum(mono(tuple(2*x for x in bm)) for bm in B0)))
    G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*N/dV,VC-V,E-139*(V-N/dE)+EPS,1+EPS-U-I-mu*E]+[E-L*(I-i0(L))+EPS for L in LAMS]+[ZC-I-((elo+ehi)*x0[2]-((elo+ehi)/2)**2+2*x0[2]*d[2]+d[2]**2)/(2*c)]
    Gd.append([{m:v/nk for m,v in polyd(x).items()} for x,nk in zip(G,NORM)])
# multiplier contributions per corner: monomial -> sum
def mult_contrib(j):
    ex={}
    for k in range(NG):
        M=Ms[k]
        for a in range(nb):
            for b_ in range(nb):
                if M[a,b_]==0: continue
                for mg,cg in Gd[j][k].items():
                    m=madd(Bk[a],Bk[b_],mg); ex[m]=ex.get(m,0)+cg*M[a,b_]
    return ex
m0set={}
for a in range(n0):
    for b_ in range(a,n0): m0set.setdefault(madd(B0[a],B0[b_]),[]).append((a,b_))
# rows with no M0 entry: must be satisfied via shared multipliers (check corner independence, pivot)
iU,iI,iV=0,2,6
def resid_free(j):
    ex=mult_contrib(j); rows={}
    for m in set(ex)|set(T[j]):
        if m in m0set: continue
        r=T[j].get(m,0)-ex.get(m,0)
        if r!=0: rows[m]=r
    return rows
for it in range(3):
    rows=[resid_free(j) for j in range(len(corners))]
    allm=set().union(*[set(r) for r in rows])
    if not allm: break
    for m in sorted(allm,key=lambda m:(-sum(m),m)):
        vals=[rows[j].get(m,0) for j in range(len(corners))]
        assert all(v==vals[0] for v in vals), ('corner-dependent free row',m)
        # pivot: multiplier k with g linear part in direction ix, entry (a,b) with Bk[a]+Bk[b]+e_ix = m
        done=False
        for k,ix in [(iU,0),(iI,1),(iV,3)]:
            if m[ix]<1: continue
            mm=list(m); mm[ix]-=1; mm=tuple(mm)
            cg=Gd[0][k].get(tuple(int(t==ix) for t in range(4)),0)
            for a in range(nb):
                for b_ in range(a,nb):
                    if madd(Bk[a],Bk[b_])==mm:
                        w=cg*(1 if a==b_ else 2); delta=vals[0]/w
                        Ms[k][a,b_]+=delta
                        if a!=b_: Ms[k][b_,a]+=delta
                        done=True; break
                if done: break
            if done: break
        assert done, ('no pivot',m)
rows=[resid_free(j) for j in range(len(corners))]; assert all(not r for r in rows), 'free rows remain'
# M0 projection per corner
M0=[]
for j in range(len(corners)):
    ex=mult_contrib(j)
    M=sp.Matrix(n0,n0,lambda a,b_: rat((sol['M0'][j][a][b_]+sol['M0'][j][b_][a])/2,10**12))
    for m,ents in m0set.items():
        need=T[j].get(m,0)-ex.get(m,0)
        cur=sum(M[a,b_]*(1 if a==b_ else 2) for a,b_ in ents)
        wsum=sum(1 if a==b_ else 2 for a,b_ in ents); x=(need-cur)/wsum
        for a,b_ in ents:
            M[a,b_]+=x
            if a!=b_: M[b_,a]+=x
    M0.append(M)
# exact identity check per corner
for j in range(len(corners)):
    ex=mult_contrib(j)
    for a in range(n0):
        for b_ in range(n0):
            m=madd(B0[a],B0[b_]); ex[m]=ex.get(m,0)+M0[j][a,b_]
    bad=[m for m in set(ex)|set(T[j]) if ex.get(m,0)!=T[j].get(m,0)]
    assert not bad, ('identity',j,bad[:3])
print('identity exact at all corners')
def ldl_pd(M,strict):
    n=M.shape[0]; Dv=[0]*n; L=sp.eye(n)
    for j in range(n):
        Dv[j]=M[j,j]-sum(L[j,k]**2*Dv[k] for k in range(j))
        if Dv[j]<0 or (strict and Dv[j]==0): return False,None
        if Dv[j]==0:
            if any(M[i,j]-sum(L[i,k]*L[j,k]*Dv[k] for k in range(j))!=0 for i in range(j+1,n)): return False,None
            continue
        for i in range(j+1,n): L[i,j]=(M[i,j]-sum(L[i,k]*L[j,k]*Dv[k] for k in range(j)))/Dv[j]
    return True,(L,Dv)
ok=True
for j in range(len(corners)):
    r,_=ldl_pd(M0[j],True); ok&=r
    if not r: print('M0 not PD',j)
for k in range(NG):
    r,_=ldl_pd(Ms[k],False); ok&=r
    if not r: print('Ms not PSD',k)
print('ALL OK',ok,'tau',tau)
if ok:
    pickle.dump(dict(iv=iv,pc=[str(x) for x in pc],Pm=Pm,B0=B0,Bk=Bk,NORM=NORM,tau=str(tau),caps=sol['caps'],corners=corners,elo=elo,ehi=ehi,l=sol['l'],a=sol['a'],b=sol['b'],
        M0=[[[str(t) for t in row] for row in M.tolist()] for M in M0],Ms=[[[str(t) for t in row] for row in M.tolist()] for M in Ms]),
        open('../results/exact_interval%s_%s.pkl'%(OUT,iv.replace(',','_')),'wb'))
