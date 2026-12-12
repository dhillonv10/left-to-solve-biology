# Subtile PSD feasibility for G1 (with rho>=0 factor) and G2 on a near-Hopf tile, via first-order Taylor + majorant tail.
import pickle, sys, numpy as np, mpmath as mp
from fractions import Fraction as Fr
D=pickle.load(open(sys.argv[1],'rb'))
T0,T1=float(sys.argv[2]),float(sys.argv[3]); NS=int(sys.argv[4]); DEN=int(sys.argv[5]) if len(sys.argv)>5 else 10**6
def ev(p,x):           # exact Fraction Horner
    r=Fr(0)
    for c in reversed(p): r=r*x+c
    return r
def der(p): return [i*p[i] for i in range(1,len(p))]
def absp(p): return [abs(c) for c in p]
def mats(Mp,tc,h):
    n=len(Mp); A=[[mp.mpf(0)]*n for _ in range(n)]; B=[[mp.mpf(0)]*n for _ in range(n)]; C=[[mp.mpf(0)]*n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            p=Mp[i][j]
            if not p: continue
            f=lambda x: mp.mpf(x.numerator)/x.denominator
            A[i][j]=f(ev(p,tc)); B[i][j]=f(h*ev(der(p),tc)); a=absp(p)
            Y=abs(tc); C[i][j]=f(ev(a,Y+h)-ev(a,Y)-h*ev(der(a),Y))
    sc=max(abs(A[i][i]) for i in range(n))
    cv=lambda M: np.array([[float(M[i][j]/sc) for j in range(n)] for i in range(n)])
    return cv(A),cv(B),cv(C)
def margin(A,B,C):
    d=np.sqrt(np.maximum(np.abs(np.diag(A)),1e-300)); S=np.diag(1/d)
    r=C.sum(1)            # symmetric C: rowsum
    out=[]
    for sg in (1,-1):
        M=S@(A+sg*B-np.diag(r))@S; out.append(np.linalg.eigvalsh((M+M.T)/2).min())
    return min(out), float((S@np.diag(r)@S).diagonal().max())
from flint import fmpz_poly as ZP
SH=int(sys.argv[6]) if len(sys.argv)>6 else 0
def shift(M): return [[[int(x) for x in ZP(p)(ZP([SH,1])).coeffs()] if p else [] for p in row] for row in M]
G1=shift(D['G1H']); G2=shift(D['G2H'])
edges=[Fr(round(T0*DEN),DEN)+Fr(round((T1-T0)*DEN),DEN)*Fr(k,NS) for k in range(NS+1)]
worst=1e9
for k in range(NS):
    a,b=edges[k],edges[k+1]; tc=(a+b)/2-SH; h=(b-a)/2
    m1,r1=margin(*mats(G1,tc,h)); m2,r2=margin(*mats(G2,tc,h))
    worst=min(worst,m1,m2)
    print('sub %d tc %.5f h %.5f  G1 marg %.3e (tailr %.2e)  G2 marg %.3e (tailr %.2e)'%(k,float(tc),float(h),m1,r1,m2,r2),flush=True)
print('WORST',worst)
