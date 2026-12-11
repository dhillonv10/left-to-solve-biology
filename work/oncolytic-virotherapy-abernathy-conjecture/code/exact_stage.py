# EXACT rounding of a stage certificate (sos_stage_interval.py output).
import numpy as np, sympy as sp, pickle, sys, os, itertools
from fractions import Fraction as Fr
R=sp.Rational
iv=sys.argv[1]; OUT=os.environ.get('OUT','st')
sol=pickle.load(open('../results/stage%s_%s.pkl'%(OUT,iv.replace(',','_')),'rb'))
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
a,b=sol['a'],sol['b']; UC,IC,EC,VC,ZC=[R(x) for x in sol['caps'].split(',')]; I2,Z2,V2=[R(x) for x in sol['targets'].split(',')]
Cap=[UC,IC,EC,VC]; XB=[R(x) for x in sol['XB']]; LAM=R(sol['LAM']); MU=R(sol['MU']); NORM=[R(x) for x in sol['NORM']]
Pm,B0,Bk,Bt0,Btk=sol['Pm'],sol['B0'],sol['Bk'],sol['Bt0'],sol['Btk']
S=sp.symbols('s0:4'); n=sp.Symbol('n')
U,I,E,V=[XB[k]+Cap[k]*S[k] for k in range(4)]
F=[U*(1-I-U)-U*V-U*E, U*V-g*I*E-dI*I, c*I-dE*E, n+al*dI*I-dV*V]
rat=lambda v,den: R(int(round(float(v)*den)),den)
mono=lambda m: sp.prod([S[k]**m[k] for k in range(4)])
madd=lambda *ms: tuple(sum(m[k] for m in ms) for k in range(4))
def polyd(e):
    q=sp.Poly(sp.expand(e),*S); return dict(zip(q.monoms(),q.coeffs()))
pc=[rat(v,10**9) for v in sol['pc']]
W1=sum(cf*mono(m) for cf,m in zip(pc,Pm))
dW=sp.expand(sum(sp.diff(W1,S[k])*F[k]/Cap[k] for k in range(4)))
eps=R(int(sol['eps']*0.5*10**6),10**6); assert eps>0
mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EPS=R(1,10000)
i0=lambda L: L*UC*VC/(c-dE*L)
G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*n/dV,VC-V,E-139*(V-n/dE)+EPS,1+EPS-U-I-mu*E]+[E-L*(I-i0(L))+EPS for L in LAMS]+[ZC-I-E**2/(2*c)]
NG=len(G)
Gd={Nc:[{m:v/NORM[k] for m,v in polyd(G[k].subs(n,Nc)).items()} for k in range(NG)] for Nc in (a,b)}
def symm(M,den): 
    M=np.array(M); return sp.Matrix(M.shape[0],M.shape[0],lambda i,j: rat((M[i,j]+M[j,i])/2,den))
def ldl_pd(M,strict=True):
    n_=M.shape[0]; Dv=[0]*n_; L=[[Fr(0)]*n_ for _ in range(n_)]
    A=[[Fr(int(M[i,j].p),int(M[i,j].q)) for j in range(n_)] for i in range(n_)]
    for j in range(n_):
        Dv[j]=A[j][j]-sum(L[j][k]**2*Dv[k] for k in range(j))
        if Dv[j]<0 or (strict and Dv[j]==0): return False
        if Dv[j]==0: continue
        for i in range(j+1,n_): L[i][j]=(A[i][j]-sum(L[i][k]*L[j][k]*Dv[k] for k in range(j)))/Dv[j]
    return True
def contrib(Ms,Bm,Nc):
    ex={}
    for k in range(NG):
        M=Ms[k]
        for i_ in range(len(Bm)):
            for j_ in range(len(Bm)):
                if M[i_,j_]==0: continue
                for mg,cg in Gd[Nc][k].items():
                    m=madd(Bm[i_],Bm[j_],mg); ex[m]=ex.get(m,0)+cg*M[i_,j_]
    return ex
def project(Mnum,B,T,ex):
    n0=len(B); M=symm(Mnum,10**14)
    ents={}
    for i_ in range(n0):
        for j_ in range(i_,n0): ents.setdefault(madd(B[i_],B[j_]),[]).append((i_,j_))
    bad=[m for m in set(T)|set(ex) if m not in ents and T.get(m,0)!=ex.get(m,0)]
    assert not bad, ('monomial outside gram',bad[:3])
    for m,el in ents.items():
        need=T.get(m,0)-ex.get(m,0); cur=sum(M[i_,j_]*(1 if i_==j_ else 2) for i_,j_ in el)
        x=(need-cur)/sum(1 if i_==j_ else 2 for i_,j_ in el)
        for i_,j_ in el:
            M[i_,j_]+=x
            if i_!=j_: M[j_,i_]+=x
    return M
ok=True; out=dict(iv=iv,a=a,b=b,caps=sol['caps'],targets=sol['targets'],XB=[str(x) for x in XB],LAM=str(LAM),MU=str(MU),NORM=[str(x) for x in NORM],
    Pm=Pm,pc=[str(x) for x in pc],eps=str(eps),B0=B0,Bk=Bk,Bt0=Bt0,Btk=Btk)
# main certificate
Ms=[symm(M,10**14) for M in sol['Ms']]
for k in range(NG):
    if not ldl_pd(Ms[k]): print('Ms not PD',k); ok=False
def pivot_fix(Ms,Bm,B,Tfun):
    ents=set(madd(B[i_],B[j_]) for i_ in range(len(B)) for j_ in range(i_,len(B)))
    for it in range(4):
        rows=[]
        for Nc in (a,b):
            T=Tfun(Nc); ex=contrib(Ms,Bm,Nc)
            rows.append({m:T.get(m,0)-ex.get(m,0) for m in set(T)|set(ex) if m not in ents and T.get(m,0)!=ex.get(m,0)})
        allm=set(rows[0])|set(rows[1])
        if not allm: return Ms
        for m in sorted(allm,key=lambda m:(-sum(m),m)):
            v0,v1=rows[0].get(m,0),rows[1].get(m,0); assert v0==v1,('corner-dependent free row',m)
            done=False
            for k,ix in [(0,0),(2,1),(6,3),(4,2)]:
                if m[ix]<1: continue
                mm=list(m); mm[ix]-=1; mm=tuple(mm)
                cg=Gd[a][k].get(tuple(int(t==ix) for t in range(4)),0)
                if cg==0: continue
                for i_ in range(len(Bm)):
                    for j_ in range(i_,len(Bm)):
                        if madd(Bm[i_],Bm[j_])==mm:
                            dlt=v0/(cg*(1 if i_==j_ else 2)); Ms[k][i_,j_]+=dlt
                            if i_!=j_: Ms[k][j_,i_]+=dlt
                            done=True; break
                    if done: break
                if done: break
            assert done,('no pivot',m)
    raise Exception('free rows remain')
mainT=lambda Nc: polyd(-dW.subs(n,Nc)-LAM*(W1-1)-eps*sum(mono(tuple(2*x for x in bm)) for bm in B0)/len(B0))
Ms=pivot_fix(Ms,Bk,B0,mainT)
for k in range(NG):
    if not ldl_pd(Ms[k]): print('Ms not PD after pivot',k); ok=False
M0=[]
for ci,Nc in enumerate((a,b)):
    T=polyd(-dW.subs(n,Nc)-LAM*(W1-1)-eps*sum(mono(tuple(2*x for x in bm)) for bm in B0)/len(B0))
    M=project(sol['M0'][ci],B0,T,contrib(Ms,Bk,Nc))
    if not ldl_pd(M): print('M0 not PD corner',ci); ok=False
    M0.append(M)
out['M0']=[[[str(x) for x in M.row(i)] for i in range(M.shape[0])] for M in M0]
out['Ms']=[[[str(x) for x in M.row(i)] for i in range(M.shape[0])] for M in Ms]
TM0o=[];TMso=[]
for j,tgt in enumerate([I2-I, Z2-I-E**2/(2*c), V2-V]):
    Mt=[symm(M,10**14) for M in sol['TMs'][j]]
    Mt=pivot_fix(Mt,Btk,Bt0,lambda Nc,tgt=tgt: polyd(tgt-MU*(1-W1)))
    for k in range(NG):
        if not ldl_pd(Mt[k]): print('TMs not PD',j,k); ok=False
    L0=[]
    for ci,Nc in enumerate((a,b)):
        T=polyd(tgt-MU*(1-W1))
        M=project(sol['TM0'][j][ci],Bt0,T,contrib(Mt,Btk,Nc))
        if not ldl_pd(M): print('TM0 not PD',j,ci); ok=False
        L0.append(M)
    TM0o.append([[[str(x) for x in M.row(i)] for i in range(M.shape[0])] for M in L0])
    TMso.append([[[str(x) for x in M.row(i)] for i in range(M.shape[0])] for M in Mt])
out['TM0']=TM0o; out['TMs']=TMso
print('STAGE EXACT', 'ALL OK' if ok else 'FAIL', 'eps', eps)
if ok: pickle.dump(out,open('../results/exact_stage%s_%s.pkl'%(OUT,iv.replace(',','_')),'wb'))
