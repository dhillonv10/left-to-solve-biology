# EXACT ALGEBRA: S(sig,t) = prod_{i<j} (sig - (lam_i+lam_j)) for the Jacobian at P*(t) (monic in sig, rational in t).
import sympy as sp, pickle
R=sp.Rational
g=1; dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
t,lam,sig=sp.symbols('t lam sig'); k=c/dE
p=(t-dI)/(t*(1+k)+t**2+g*k); V=t*p; E=k*p; U=1-p-V-E
u,i,e,v=sp.symbols('u i e v')
F=[u*(1-i-u)-u*v-u*e, u*v-g*i*e-dI*i, c*i-dE*e, al*dI*i-dV*v]
J=sp.Matrix(F).jacobian([u,i,e,v]).subs({u:U,i:p,e:E,v:V})
chi=sp.Poly(sp.together((lam*sp.eye(4)-J).det()),lam)
a=[sp.cancel(chi.coeff_monomial(lam**j)/chi.LC()) for j in range(5)]
# symmetric functions: build S via resultant with generic coefficients then substitute
A=sp.symbols('A0:4')
chig=lam**4+A[3]*lam**3+A[2]*lam**2+A[1]*lam+A[0]
r=sp.resultant(chig, chig.subs(lam,sig-lam), lam)     # prod_{i,j}(sig - li - lj), degree 16
dsub=sp.expand(16*chig.subs(lam,sig/2))                # prod_i (sig-2 li)
q,rem=sp.div(sp.Poly(r,sig),sp.Poly(dsub,sig)); assert rem.is_zero
Sg=sp.sqrt(sp.factor(q.as_expr()))
Sg=sp.factor(q.as_expr()); print('factored form type', type(Sg))
pickle.dump(dict(q=q.as_expr(),a=a,A=A,J=J),open('pairsum.pkl','wb'))
