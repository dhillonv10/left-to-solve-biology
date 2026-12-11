# NUMERICS ONLY: first Lyapunov coefficient at Hopf point N0 (Kuznetsov formula; system is quadratic so C=0)
import mpmath as mp
mp.mp.dps=50
g=mp.mpf(1);dI=mp.mpf('3.22581');c=mp.mpf('13579.6');dE=mp.mpf('1.12903');al=mp.mpf('30.1451');dV=mp.mpf('7.41935')
def f(x,N):
    U,I,E,V=x
    return mp.matrix([U*(1-I-U)-U*V-U*E, U*V-g*I*E-dI*I, c*I-dE*E, N+al*dI*I-dV*V])
def eq(N):
    # solve for p=I*: E=cI/dE, V=(N+al dI I)/dV, U=1-I-V-E, hp=UV-I(gE+dI)=0
    def h(p):
        E=c*p/dE;V=(N+al*dI*p)/dV;U=1-p-V-E
        return U*V-p*(g*E+dI)
    # bracket smallest positive root with U>0
    pmax=(1-N/dV)/(1+al*dI/dV+c/dE)
    p=mp.findroot(h,(mp.mpf(0)+1e-30,pmax),solver='anderson') if False else mp.findroot(h,(mp.mpf('1e-40'),pmax*(1-mp.mpf('1e-30'))),solver='illinois')
    E=c*p/dE;V=(N+al*dI*p)/dV;U=1-p-V-E
    return mp.matrix([U,p,E,V])
def J(x):
    U,I,E,V=x
    return mp.matrix([[1-I-2*U-V-E,-U,-U,-U],[V,-g*E-dI,-g*I,U],[0,c,-dE,0],[0,al*dI,0,-dV]])
def hur(N):
    A=J(eq(N)); cp=mp.matrix(A)  # char poly coefficients via eig
    ev=mp.eig(A,left=False,right=False)
    # coefficients
    import itertools
    co=[mp.mpf(1),0,0,0,0]
    from functools import reduce
    poly=[mp.mpc(1)]
    for l in ev:
        poly=[ (poly[i] if i<len(poly) else 0) - l*(poly[i-1] if i>=1 else 0) for i in range(len(poly)+1)]
    a3,a2,a1,a0=[mp.re(poly[k]) for k in range(1,5)]
    return a3*a2*a1-a1**2-a3**2*a0
N0=mp.findroot(hur,(mp.mpf('8.1e-4'),mp.mpf('8.3e-4')),solver='illinois')
print('N0',N0)
x=eq(N0); A=J(x)
ev,Rv=mp.eig(A); print('eigs',[mp.nstr(e,8) for e in ev])
k=max(range(4),key=lambda i: mp.im(ev[i])); om=mp.im(ev[k]); q=Rv[:,k]
evl,Lv=mp.eig(A.T); kk=min(range(4),key=lambda i: abs(evl[i]-(-1j*om)) )
# want p with A^T p = -i om p  (so that p^H A = i om p^H)
p=Lv[:,kk]
# normalize <p,q> = conj(p)^T q =1
s=sum(mp.conj(p[i])*q[i] for i in range(4)); p=p*mp.conj(1/s)
print('check', sum(mp.conj(p[i])*q[i] for i in range(4)))
def B(u,v):
    U1,I1,E1,V1=u;U2,I2,E2,V2=v
    # second derivative bilinear form of quadratic vector field
    return mp.matrix([-2*U1*U2-(U1*I2+I1*U2)-(U1*V2+V1*U2)-(U1*E2+E1*U2), (U1*V2+V1*U2)-g*(I1*E2+E1*I2), 0, 0])
qb=mp.matrix([mp.conj(t) for t in q])
inner=lambda a,b: sum(mp.conj(a[i])*b[i] for i in range(4))
t1=B(q,mp.lu_solve(A,B(q,qb)))
M=2j*om*mp.eye(4)-A
t2=B(qb,mp.lu_solve(M,B(q,q)))
l1=mp.re(-2*inner(p,t1)+inner(p,t2))/(2*om)
print('omega',om,'l1',l1)
# transversality: d Re lambda / dN
def re_max(N):
    return max(mp.re(e) for e in mp.eig(J(eq(N)),left=False,right=False))
print('dRe/dN', mp.diff(re_max,N0))
