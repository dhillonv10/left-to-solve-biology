# NUMERICS/EXACT ALGEBRA: rational parametrisation of the equilibrium by t = V*/I*, and Hurwitz polynomial in t.
import sympy as sp
R=sp.Rational
g=1; dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
t=sp.symbols('t'); k=c/dE
p=(t-dI)/(t*(1+k)+t**2+g*k); V=t*p; E=k*p; U=1-p-V-E; N=sp.factor(p*(dV*t-al*dI))
u,i,e,v=sp.symbols('u i e v')
F=[u*(1-i-u)-u*v-u*e, u*v-g*i*e-dI*i, c*i-dE*e, al*dI*i-dV*v]
J=sp.Matrix(F).jacobian([u,i,e,v]).subs({u:U,i:p,e:E,v:V})
lam=sp.symbols('lam'); cp_=sp.Poly(sp.factor((lam*sp.eye(4)-J).det()),lam)
a=[sp.together(cp_.coeff_monomial(lam**j)/cp_.LC()) for j in range(4)]  # a0..a3
H=sp.together(a[3]*a[2]*a[1]-a[1]**2-a[3]**2*a[0])
num,den=sp.fraction(sp.factor(H)); print('H num factors:',[ (sp.degree(f,t),m) for f,m in sp.factor_list(num)[1]])
print('den',sp.factor(den))
Nn=sp.lambdify(t,N)
for f,m in sp.factor_list(num)[1]:
    rts=[r for r in sp.Poly(f,t).nroots(n=30) if abs(sp.im(r))<1e-20]
    print(sp.degree(f,t),[ (sp.re(r), Nn(sp.re(r))) for r in rts])
import pickle; pickle.dump(dict(N=N,p=p,H=H,num=num,den=den),open('tparam.pkl','wb'))
