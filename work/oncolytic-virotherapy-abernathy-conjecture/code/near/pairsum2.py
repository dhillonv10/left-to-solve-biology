import pickle, sympy as sp
d=pickle.load(open('pairsum.pkl','rb')); sig=sp.Symbol('sig'); t=sp.Symbol('t')
S6=sp.factor(d['q']).args[0]; S6=sp.expand(S6); 
if sp.Poly(S6,sig).LC()<0: S6=-S6
A=d['A']; print('S6 generic:', S6)
print('S6(0) vs RH:', sp.expand(S6.subs(sig,0)))
a=d['a']; sub={A[j]:a[j] for j in range(4)}
St=sp.together(S6.subs(sub)); num,den=sp.fraction(St); num=sp.expand(num)
P=sp.Poly(num,sig,t); print('deg sig,t', sp.degree(num,sig), sp.degree(num,t), 'den', sp.factor(den))
import mpmath as mp
for tv in ['14.9','14.9168643849488','14.95','15.2']:
    f=sp.Poly(num.subs(t,sp.Rational(tv)),sig); rts=sorted([complex(r) for r in f.nroots()],key=lambda z:abs(z))
    print(tv, rts[:2])
pickle.dump(dict(S6=S6,num=num,den=den),open('S6.pkl','wb'))
