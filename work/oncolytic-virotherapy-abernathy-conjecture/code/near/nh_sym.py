# exact symbolic structure for the near-Hopf key (atoms p,V,sg; hats avoid 1/a3)
import sympy as sp, pickle, os
R=sp.Rational
g=1; dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935'); k=c/dE
p,V,sg=sp.symbols('p V sg'); S=sp.symbols('s0:4')
Cap=[R('0.2654'),R('0.000061'),R('0.7336'),R('0.00091')]
U0=1-p-V-k*p; E0=k*p; N=dV*V-al*dI*p; x0=[U0,p,E0,V]
X=[x0[q]+Cap[q]*S[q] for q in range(4)]; U,I,E,Vv=X
F=[U*(1-I-U)-U*Vv-U*E, U*Vv-g*I*E-dI*I, c*I-dE*E, N+al*dI*I-dV*Vv]
z0={x:0 for x in S}
Fs=[sp.expand((F[q]-F[q].subs(z0))/Cap[q]) for q in range(4)]
A=sp.Matrix(4,4,lambda q,j: sp.expand(sp.diff(Fs[q],S[j]).subs(z0)))
lam=sp.Symbol('lam'); cpoly=sp.Poly(sp.expand((lam*sp.eye(4)-A).det()),lam).all_coeffs()
a3,a2,a1,a0=[sp.expand(x) for x in cpoly[1:]]
RH=sp.expand(a3*a2*a1-a1**2-a3**2*a0); Ds=sp.expand(a1*a3**2+a2**2*a3-4*a0*a3)
if __name__=='__main__':
    print('A=',A); print('deg a', [sp.Poly(x,p,V).total_degree() for x in [a3,a2,a1,a0]], 'RH terms',len(sp.Poly(RH,p,V).terms()))
    pickle.dump(dict(Fs=Fs,A=A,a=[a3,a2,a1,a0],RH=RH,Ds=Ds),open('nh_sym.pkl','wb'))
