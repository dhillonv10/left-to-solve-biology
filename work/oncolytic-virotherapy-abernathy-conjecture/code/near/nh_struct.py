# structural objects (hats) in atoms p,V,sg  + constants c_D, c_pi, SC, LN at t0
import sympy as sp, mpmath as mp
from nh_sym import *
mp.mp.dps=50
t0=mp.mpf('14.9168643849488069919891863459')
def curve(t):
    t=sp.nsimplify(t) if not isinstance(t,sp.Basic) else t
    pp=(t-dI)/(t**2+(1+k)*t+g*k); return pp, t*pp
p0,V0=curve(sp.Float(str(t0),50))
sub0={p:p0,V:V0}
cD=sp.nsimplify(1/Ds.subs(sub0).evalf(40),rational=True,tolerance=sp.Float('1e-35',40))
a3v,a2v,a1v=[x.subs(sub0).evalf(40) for x in (a3,a2,a1)]
cpi=sp.nsimplify(a2v/a3v-2*a1v/a3v**2,rational=True,tolerance=sp.Float('1e-35',40))
I4=sp.eye(4); A2=A*A
Lh=(a3*A2-a3*sg*A+(a1+cpi*a3*sg)*I4).applyfunc(sp.expand)
Mh=(a3*A2+a3*(a3+sg)*A+(a3*a2+a3*sg*(a3+sg)-a1-cpi*a3*sg)*I4).applyfunc(sp.expand)
Qh=(a3*(A.T*A-sg*(A+A.T)/2)+(a1+cpi*a3*sg)*I4).applyfunc(sp.expand)
sg0=-cD*RH
if __name__=='__main__':
    print('cD',float(cD),'cpi',float(cpi))
    # check: L~M~ - chi(A) residual at sample t, scaled
    for t in ['14.9168643849488069919891863459','14.94']:
        pv,Vv_=curve(sp.Float(t,50)); sb={p:pv,V:Vv_}; sgv=sg0.subs(sb)
        Ln=sp.N(Lh.subs(sb).subs(sg,sgv)); Mn=sp.N(Mh.subs(sb).subs(sg,sgv)); a3n=a3.subs(sb)
        print(t,'sg',sp.N(sgv,8),'|LM|/a3^2',sp.N((Ln*Mn).norm()/a3n**2,8))
