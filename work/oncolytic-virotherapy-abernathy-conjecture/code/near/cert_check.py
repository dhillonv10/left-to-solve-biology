# independent exact check of a saved near-Hopf certificate:  Rem2 == rho z'G1 z + b'G2 b  at arbitrary rational (p,V)
# (atoms uo=1/U0, ia=1/a1^2, id=1/det), also reports min eigenvalues (float)
import sys, pickle, numpy as np
from fractions import Fraction as Fr
from flint import fmpq_mpoly_ctx, fmpq as Q
C=pickle.load(open(sys.argv[1],'rb')); names=C['names']; ctx=fmpq_mpoly_ctx.get(names)
P=lambda d: ctx.from_dict(d); G=ctx.gens(); s=G[:4]; zero=ctx.from_dict({})
k=Q(135796,10)/Q(112903,100000)
def ev(Pp,sub):
    d=Pp.subs(sub).to_dict(); return Q(list(d.values())[0]) if d else Q(0)
def check(pv,Vv):
    sub={'p':pv,'V':Vv}; sub['uo']=1/(1-pv-Vv-k*pv); a1v=ev(P(C['a1']),sub); sub['ia']=1/a1v**2; dv=ev(P(C['det']),sub); sub['id']=1/dv
    E_=lambda d: ev(P(d),sub); rv=E_(C['rho']); sc3=dv**(3+C['Kid'])*(a1v*a1v)**C['Kia']
    w=[P(x).subs(sub) for x in C['w']]; z=[s[1],s[2],w[0],w[1],s[1]*s[1],s[1]*s[2],s[2]*s[2]]
    mono=lambda m: ctx.from_dict({tuple(m)+(0,)*5:1}); b=w+[mono(m) for m in C['Q2m']]; nq=len(C['Q2m'])
    G1={}; G2={}
    for (i,j),d in C['G1h'].items():
        if i<2: G1[(i,j)]=E_(d)/dv**2
    for (i,j),d in C['G1ww'].items(): G1[(i,j)]=E_(d)/dv**2
    for i in range(2):
        for a in range(3): G1[(i,4+a)]=E_(C['Cx'][i][a])/sc3; G1[(2+i,4+a)]=E_(C['Gwy'][i][a])
    for a in range(3):
        for c in range(a,3): G1[(4+a,4+c)]=E_(C['K'][a][c])
    for (i,j),d in C['G2ww'].items(): G2[(i-2,j-2)]=E_(d)/dv**2
    for i in range(2):
        for l in range(nq): G2[(i,2+l)]=E_(C['GwQ'][i][l])/sc3
    for (a,c),d in C['QQ'].items(): G2[(2+a,2+c)]=E_(d)
    rhs=zero
    for (i,j),v in G1.items(): rhs+=(1 if i==j else 2)*rv*v*z[i]*z[j]
    for (i,j),v in G2.items(): rhs+=(1 if i==j else 2)*v*b[i]*b[j]
    diff=P(C['Rem2']).subs(sub)-rhs
    g1=np.zeros((7,7)); g2=np.zeros((2+nq,2+nq))
    for (i,j),v in G1.items(): g1[i,j]=g1[j,i]=float(v)
    for (i,j),v in G2.items(): g2[i,j]=g2[j,i]=float(v)
    return len(diff.to_dict()), float(rv), np.linalg.eigvalsh(g1).min(), np.linalg.eigvalsh(g2).min()
dI=Q(322581,100000)
for tq,pert in [('14.95',0),('14.95',Q(1,10**6)),('15.05',Q(-3,10**7)),('16',Q(1,10**5))]:
    t=Q(*Fr(tq).as_integer_ratio()); pv=(t-dI)/((t+1)*(t+k)); Vv=t*pv+pert
    print('t',tq,'Vpert',float(pert),'-> residual terms, rho, eigG1, eigG2:',check(pv,Vv),flush=True)
