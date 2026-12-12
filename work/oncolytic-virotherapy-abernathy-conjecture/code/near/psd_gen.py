# Generate subtile PSD certificates (G1, G2) + constant multiplier matrices M_k for a near-Hopf tile, and emit Lean.
# Mirrors NHPsd.lean: entA = d^D g(a/d), entB = e d^(D-1) g'(a/d),
#   entC = d^D(|g|((|a|+e)/d) - |g|(|a|/d)) - e d^(D-1) |g|'(|a|/d);  r_i = ceil((rowsum|C|_i + colsum|C|_i)/2)
import pickle, sys, time
sys.path.insert(0,'.')
from psd_cert import psd_cert, check, lean_mat, lean_list
D_=pickle.load(open(sys.argv[1],'rb')); out=sys.argv[2]; ns=sys.argv[3]
VLO,VHI,NSUB,DEN=float(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7])
def sev(a,d,D,g):
    assert len(g)<=D+1
    return sum(c*a**i*d**(D-i) for i,c in enumerate(g))
def der(g): return [i*g[i] for i in range(1,len(g))]
def ab(g): return [abs(c) for c in g]
def mats(G,a,e,d,D):
    n=len(G); A=[[0]*n for _ in range(n)]; B=[[0]*n for _ in range(n)]; C=[[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            g=G[i][j]
            if not g: continue
            A[i][j]=sev(a,d,D,g); B[i][j]=e*sev(a,d,D-1,der(g)) if len(g)>1 else 0
            gg=ab(g); C[i][j]=sev(abs(a)+e,d,D,gg)-sev(abs(a),d,D,gg)-(e*sev(abs(a),d,D-1,der(gg)) if len(g)>1 else 0)
    return A,B,C
def rvec(C):
    n=len(C); return [-(-(sum(abs(C[i][j]) for j in range(n))+sum(abs(C[j][i]) for j in range(n)))//2) for i in range(n)]
def comb(A,B,r,sg): n=len(A); return [[A[i][j]+sg*B[i][j]-(r[i] if i==j else 0) for j in range(n)] for i in range(n)]
G1=D_['G1H']; G2=D_['G2H']; MH=D_['MH']
DG1=max(len(p) for row in G1 for p in row)-1; DG2=max(len(p) for row in G2 for p in row)-1
w=(VHI-VLO)/NSUB; e0=int(round(w/2*DEN))+1; a0=int(round(VLO*DEN))
todo=[(a0+e0+2*e0*k,e0) for k in range(NSUB)]; t0=time.time(); certs=[]
def try_sub(a,e):
    row={'a':a,'e':e}
    for nm,G,Dg in (('G1',G1,DG1),('G2',G2,DG2)):
        A,B,C=mats(G,a,e,DEN,Dg); r=rvec(C)
        for sg in (1,-1):
            try: row[(nm,sg)]=psd_cert(comb(A,B,r,sg))
            except Exception as ex: return None
        row[nm+'r']=r
    return row
while todo:
    a,e=todo.pop(0); row=try_sub(a,e)
    if row is None:
        assert e>=2, 'cannot split'
        e2=(e+1)//2; print('split a',a,'e',e,flush=True)
        todo=[(a-e+e2,e2),(a+e-e2,e2)]+todo; continue
    certs.append(row); print('sub',len(certs)-1,'a',a,'e',e,'%.0fs'%(time.time()-t0),flush=True)
mcert=[]
for kq,M in enumerate(MH):
    Mi=[[int(p[0]) if p else 0 for p in rw] for rw in M]; n=len(Mi)
    keep=[i for i in range(n) if any(Mi[i][j]!=0 for j in range(n))]
    assert all(Mi[i][i]>0 for i in keep), ('zero diag with nonzero row',kq)
    s_,K_,D_k=psd_cert([[Mi[i][j] for j in keep] for i in keep])
    K=[[0]*len(keep) for _ in range(n)]
    for ii,i in enumerate(keep): K[i]=K_[ii]
    assert check(Mi,s_,K,D_k); mcert.append((s_,K,D_k))
print('M certs done',flush=True)
with open(out,'w') as f:
    W=f.write
    W('import NHPsd\nimport %s\nopen NHPoly\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nnamespace %s\n'%(ns,ns))
    W('-- subtiles: v = (a + e u)/d, d = %d, |u| <= 1 ; t = SHIFT + v ; list (a,e): %s\n'%(DEN,[(r_['a'],r_['e']) for r_ in certs]))
    for k,row in enumerate(certs):
        for nm,Dg in (('G1',DG1),('G2',DG2)):
            (s1,K1,D1),(s2,K2,D2)=row[(nm,1)],row[(nm,-1)]
            W('theorem psd_%s_%d (u : ℝ) (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (x : List ℝ) (hx : x.length ≤ %d) :\n'%(nm,k,len(row[nm+'r'])))
            W('    0 ≤ lqf (%s.map (List.map (eval (((%d:ℤ):ℝ) + ((%d:ℤ):ℝ) * u) / ((%d:ℤ):ℝ)))) x x :=\n'%(nm,row['a'],row['e'],DEN))
            W('  subtile_psd %s %d %d %d %d (by decide) (by decide) (by decide) (by decide +kernel) %s %d %d\n    %s\n    %s\n    %s %s (by decide +kernel) (by decide +kernel) (by decide +kernel) u hu1 hu2 x (by simpa using hx)\n'%(
                nm,row['a'],row['e'],DEN,Dg,lean_list(row[nm+'r']),s1,s2,lean_mat(K1),lean_mat(K2),lean_list(D1),lean_list(D2)))
    for kq,(s,K,Dd) in enumerate(mcert):
        W('theorem psdM_%d : psdCheck (M%d.map (List.map (fun p => p.headD 0))) %d %s %s = true := by decide +kernel\n'%(kq,kq,s,lean_mat(K),lean_list(Dd)))
    W('end %s\n'%ns)
print('PSD_LEAN_WRITTEN',out,flush=True)
