# convert a free-atom near-Hopf certificate (pV atoms) to univariate-in-t form: each object -> (integer numerator poly, denominator exponents)
# atoms along the curve: p=pn/q, V=t pn/q, uo=q/U0n, ia=(q^(2*a1D))/a1n^2, id=q^detD/detn   (U0n,a1n,detn integer-coefficient after scaling)
import pickle, sys, time
from flint import fmpq_poly as QP, fmpq as Q, fmpz_poly as ZP
C=pickle.load(open(sys.argv[1],'rb'))
k=Q(135796,10)/Q(112903,100000); dI=Q(322581,100000)
t=QP([0,1]); q=(t+1)*(t+k); pn=t-dI; U0n=q-pn-t*pn-k*pn
def subs2(d):
    D=max(int(m[4])+int(m[5]) for m in d); num=QP([0])
    for m,c in d.items(): a,b=int(m[4]),int(m[5]); num+=c*pn**(a+b)*t**b*q**(D-a-b)
    return num,D
a1n,a1D=subs2(C['a1']); detn,detD=subs2(C['det'])
pw={}
def P(base,e):
    key=(id(base),e)
    if key not in pw: pw[key]=base**e
    return pw[key]
def univ(d):
    # returns num, (eq, eU, ea, ed): value = num / (q^eq U0n^eU a1n^(2 ea) detn^ed)
    E=[max(int(m[i]) for m in d) for i in range(4,9)]
    terms=[]
    for m,c in d.items():
        a,b,cc,dd,ee=[int(x) for x in m[4:9]]
        terms.append((c,a,b,cc,dd,ee,-(a+b)+cc+2*a1D*dd+detD*ee))
    lo=min(x[-1] for x in terms); hi=max(x[-1] for x in terms)
    num=QP([0])
    for c,a,b,cc,dd,ee,qe in terms:
        num+=c*P(pn,a+b)*P(t,b)*P(q,qe-lo)*P(U0n,E[2]-cc)*P(a1n,2*(E[3]-dd))*P(detn,E[4]-ee)
    return num,(-lo,E[2],E[3],E[4])
if __name__=='__main__':
    tot=0; t0=time.time(); worst=(0,0)
    objs=[]
    for k_,d in C['G1h'].items(): objs.append(d)
    for k_,d in C['G1ww'].items(): objs.append(d)
    for k_,d in C['G2ww'].items(): objs.append(d)
    for r in C['Cx']+C['Gwy']+C['K']+C['GwQ']: objs+= [x for x in r]
    for k_,d in C['QQ'].items(): objs.append(d)
    from collections import defaultdict
    rem=defaultdict(dict)
    for m,c in C['Rem2'].items(): rem[tuple(m[:4])][(0,0,0,0)+tuple(m[4:])]=c
    objs+=list(rem.values())
    for d in objs:
        if not d: continue
        num,ex=univ(d); den=num.denom(); zn=num*den
        dig=sum(len(str(x)) for x in zn.coeffs()); tot+=dig; worst=max(worst,(num.degree(),dig))
    print('objects',len(objs),'total digits %.3g'%tot,'worst (deg,digits)',worst,'time %.0fs'%(time.time()-t0))
