# EXACT rounding of an interval certificate (sos_interval.py output). Shared Q and sigma_k (k=1..NG), one sigma0 per
# corner. Triangular pivots: per corner, deg-2 and s_e-containing monomials -> that corner's M0; deg-3 monomials
# without s_e -> shared multipliers of g=U, g=I, g=V-lo (these equations are identical at all corners; asserted).
import numpy as np, sympy as sp, pickle, sys
R=sp.Rational
iv=sys.argv[1]; tau=R(sys.argv[2]); RD=int(sys.argv[3]) if len(sys.argv)>3 else 10**8
import os
OUT=os.environ.get('OUT','')
sol=pickle.load(open('../results/interval%s_%s.pkl'%(OUT,iv.replace(',','_')),'rb'))
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
UC,IC,EC,VC,ZC=[R(x) for x in sol['caps'].split(',')]; Cap=[UC,IC,EC,VC]
corners=sol['corners']
S=sp.symbols('s0:4'); d=[Cap[k]*S[k] for k in range(4)]
rat=lambda v,den: R(int(round(float(v)*den)),den)
Qs=[[rat((sol['Qs'][i][j]+sol['Qs'][j][i])/2,10**6) for j in range(4)] for i in range(4)]
assert sp.Matrix(Qs).is_positive_definite
mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EPS=R(1,10000)
i0=lambda L: L*UC*VC/(c-dE*L)
eE=[c*p/dE for (N,p) in corners]; elo,ehi=min(eE),max(eE)
lin=[tuple(int(k==j) for k in range(4)) for j in range(4)]
Z0=lin+[tuple(int(k==i)+int(k==2) for k in range(4)) for i in range(4)]
madd=lambda *ms: tuple(sum(m[k] for m in ms) for k in range(4))
def polyd(e):
    q=sp.Poly(sp.expand(e),*S); return dict(zip(q.monoms(),q.coeffs()))
NC=len(corners); data=[]
for (N,p) in corners:
    Eof=c*p/dE; Vof=(N+al*dI*p)/dV; Uof=1-p-Vof-Eof; x0=[Uof,p,Eof,Vof]
    X=[x0[k]+d[k] for k in range(4)]; U,I,E,V=X; us=sum(d)
    Fd=[-(U)*us, x0[0]*d[3]+x0[3]*d[0]+d[0]*d[3]-x0[1]*d[2]-x0[2]*d[1]-d[1]*d[2]-dI*d[1], c*d[1]-dE*d[2], al*dI*d[1]-dV*d[3]]
    P=d[0]*us - 2*sum(Qs[i][j]*S[i]*Fd[j]/Cap[j] for i in range(4) for j in range(4)) - tau*sum(S[k]**2 for k in range(4))
    G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*N/dV,VC-V,E-139*(V-N/dE)+EPS,1+EPS-U-I-mu*E]+[E-L*(I-i0(L))+EPS for L in LAMS]+[ZC-I-((elo+ehi)*x0[2]-((elo+ehi)/2)**2+2*x0[2]*d[2]+d[2]**2)/(2*c)]
    Gd=[polyd(x) for x in G]
    Gd=[{m:v/n for m,v in gd.items()} for gd,n in zip(Gd,sol['NORM'])]
    data.append((polyd(P),Gd))
NG=len(data[0][1])
# variables: ('M0',j,a,b) per corner, ('Ms',k,a,b) shared
var=[];cols={}  # cols[v] = {(j,m): coeff}
for j in range(NC):
    for a in range(8):
        for b in range(a,8):
            v=('M0',j,a,b); var.append(v); cols[v]={(j,madd(Z0[a],Z0[b])):(1 if a==b else 2)}
for k in range(NG):
    for a in range(4):
        for b in range(a,4):
            v=('Ms',k,a,b); var.append(v); col={}
            for j in range(NC):
                for mg,cg in data[j][1][k].items():
                    key=(j,madd(lin[a],lin[b],mg)); col[key]=col.get(key,0)+(1 if a==b else 2)*cg
            cols[v]=col
def num(v): return sol['M0'][v[1]][v[2]][v[3]] if v[0]=='M0' else sol['Ms'][v[1]][v[2]][v[3]]
xv={v:rat(num(v),RD) for v in var}
rows=set(); [rows.update(col) for col in cols.values()]
for j in range(NC): rows.update((j,m) for m in data[j][0])
rows=sorted(rows,key=lambda r:(-sum(r[1]),r))
Pc=lambda r: data[r[0]][0].get(r[1],0)
iU,iI,iVl=0,2,6
def pivot(r):
    j,m=r; deg=sum(m)
    if deg==2 or m[2]>=1:
        for a in range(8):
            for b in range(a,8):
                if madd(Z0[a],Z0[b])==m and (deg==2 or sum(Z0[b])==2): return ('M0',j,a,b)
    for k,ix in [(iU,0),(iI,1),(iVl,3)]:
        if m[ix]>=1:
            mm=list(m); mm[ix]-=1; mm=tuple(mm)
            for a in range(4):
                for b in range(a,4):
                    if madd(lin[a],lin[b])==mm: return ('Ms',k,a,b)
    raise Exception(r)
# shared rows: deg-3 without s_e must be the SAME equation at every corner (check, then pivot once using corner 0)
byvar={}
for r in rows:
    if sum(r[1])<2: assert all(cols[w].get(r,0)==0 for w in var) and Pc(r)==0; continue
    byvar.setdefault(pivot(r),[]).append(r)
def lhs(r,skip=None): return sum(cols[w][r]*xv[w] for w in var if w!=skip and r in cols[w])
for v,rs in sorted(byvar.items(),key=lambda kv:-sum(kv[1][0][1])):
    r=rs[0]; xv[v]=(Pc(r)-lhs(r,v))/cols[v][r]
bad=[r for r in rows if sum(r[1])>=2 and lhs(r)!=Pc(r)]
print('identity rows',len(rows),'violated',len(bad), bad[:5])
ok=True; mats={}
for j in range(NC):
    M=sp.zeros(8,8)
    for a in range(8):
        for b in range(a,8): M[a,b]=M[b,a]=xv[('M0',j,a,b)]
    mats[('M0',j)]=M
for k in range(NG):
    M=sp.zeros(4,4)
    for a in range(4):
        for b in range(a,4): M[a,b]=M[b,a]=xv[('Ms',k,a,b)]
    mats[('Ms',k)]=M
for key,M in mats.items():
    pd=M.is_positive_semidefinite if key[0]=='Ms' else M.is_positive_definite
    if not pd: ok=False; print('NOT PSD/PD',key,np.linalg.eigvalsh(np.array(M.evalf(),dtype=float)).min())
print('ALL OK',ok and not bad,' max digits',max(len(str(t)) for t in xv.values()))
if ok and not bad:
    pickle.dump(dict(iv=iv,Qs=Qs,tau=tau,Cap=Cap,caps=sol['caps'],corners=corners,elo=elo,ehi=ehi,l=sol['l'],mats={k:[[str(t) for t in row] for row in M.tolist()] for k,M in mats.items()}),open('../results/exact_interval%s_%s.pkl'%(OUT,iv.replace(',','_')),'wb'))
if '-dbg' in sys.argv:
    for v in var:
        dv=float(xv[v])-num(v)
        if abs(dv)>1e-3: print('MOVED',v,num(v),float(xv[v]))
