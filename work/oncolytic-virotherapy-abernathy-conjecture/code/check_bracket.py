# EXACT: for all N in [a,b], h(N,l1(N)) and h(N,l2(N)) have opposite strict signs (=> IVT root p in (l1,l2)),
# and the corner quadrilateral is exactly {a<=N<=b, l1(N)<=p<=l2(N)}.
import sympy as sp, pickle, sys
R=sp.Rational
iv=sys.argv[1]; import os
sol=pickle.load(open('../results/interval%s_%s.pkl'%(os.environ.get('OUT',''),iv.replace(',','_')),'rb'))
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
N,p=sp.symbols('N p'); a,b=sol['a'],sol['b']; pa,pb,lo,hi=sol['l']
Eof=c*p/dE; Vof=(N+al*dI*p)/dV; Uof=1-p-Vof-Eof; h=sp.expand(Uof*Vof-p*(g*Eof+dI))
l1=pa+(pb-pa)*(N-a)/(b-a)+lo; l2=pa+(pb-pa)*(N-a)/(b-a)+hi
ok=True
for nm,l,sgn in [('l1',l1,1),('l2',l2,-1)]:
    q=sp.Poly(sp.expand(h.subs(p,l)),N)
    rts=[r for r in q.real_roots() if a<=r<=b]
    va,vb=q.eval(a),q.eval(b)
    good=(not rts) and sp.sign(va)==sgn and sp.sign(vb)==sgn
    print(nm,'deg',q.degree(),'roots in [a,b]:',len(rts),'sign at a,b',sp.sign(va),sp.sign(vb),'OK' if good else 'FAIL')
    ok&=good
# also: Uof>0 at the corners (positivity of the equilibrium)
for (Nc,pc) in sol['corners']: ok&=bool(Uof.subs({N:Nc,p:pc})>0 and pc>0)
print('BRACKET',ok)
