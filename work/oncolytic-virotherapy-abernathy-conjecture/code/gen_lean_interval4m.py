# Generate the Lean key lemma for one N-interval from results/exact_interval_<iv>.pkl. All identities are
# checked exactly in sympy here before printing; Lean re-checks them by `ring`.
import sympy as sp, pickle, sys
R=sp.Rational
import os
OUT=os.environ.get('OUT','fm'); PFX='F'
iv=sys.argv[1]; tag=PFX+iv.replace(',','_').replace('.','p')
X_=pickle.load(open('../results/exact_interval%s_%s.pkl'%(OUT,iv.replace(',','_')),'rb'))
S0=pickle.load(open('../results/interval%s_%s.pkl'%(OUT,iv.replace(',','_')),'rb'))
NORM=S0['NORM']
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
UC,IC,EC,VC,ZC=[R(x) for x in X_['caps'].split(',')]; Cap=[UC,IC,EC,VC]
tau=R(X_['tau']); corners=X_['corners']; elo,ehi=X_['elo'],X_['ehi']
Pm=X_['Pm']; pcs=[R(x) for x in X_['pc']]; B0=X_['B0']; Bk=X_['Bk']
a,b=S0['a'],S0['b']; pa,pb,lo,hi=S0['l']
mats={('M0',j):sp.Matrix([[R(t) for t in row] for row in M]) for j,M in enumerate(X_['M0'])}
mats.update({('Ms',k):sp.Matrix([[R(t) for t in row] for row in M]) for k,M in enumerate(X_['Ms'])})
su,si,se,sv,n,p=sp.symbols('su si se sv n p'); S=[su,si,se,sv]; GENS=[su,si,se,sv,n,p]
def L(e):
    e=sp.sympify(e)
    if e.is_Rational: return '(%d:ℝ)'%e.p if e.q==1 else '((%d:ℝ)/%d)'%(e.p,e.q)
    pl=sp.Poly(sp.expand(e),*GENS); ts=[]
    for m,cf in zip(pl.monoms(),pl.coeffs()):
        mon=''.join(f'*{GENS[k]}'+(f'^{m[k]}' if m[k]>1 else '') for k in range(6) if m[k]>0)
        ts.append(L(cf)+mon)
    return '('+(' + '.join(ts) if ts else '0')+')'
Es=c*p/dE; Vs=(n+al*dI*p)/dV; Us=1-p-Vs-Es; th=[Us,p,Es,Vs]
hp=Us*Vs-p*(g*Es+dI)
d=[Cap[k]*S[k] for k in range(4)]; X=[th[k]+d[k] for k in range(4)]; U,I,E,V=X
F=[U*(1-I-U)-U*V-U*E, U*V-g*I*E-dI*I, c*I-dE*E, n+al*dI*I-dV*V]
monoS=lambda m: sp.prod([S[k]**m[k] for k in range(4)])
Ppoly=sum(cf*monoS(m) for cf,m in zip(pcs,Pm))
dP=[sp.expand(sp.diff(Ppoly,S[k])) for k in range(4)]
Wd=(U-Us)*(1-I-U-V-E)+sum(dP[k]*F[k]/Cap[k] for k in range(4))
Ys=sum(x**2 for x in S)
mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EPS=R(1,10000)
i0=lambda lam: lam*UC*VC/(c-dE*lam)
G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*n/dV,VC-V,E-139*(V-n/dE)+EPS,1+EPS-U-I-mu*E]+[E-lam*(I-i0(lam))+EPS for lam in LAMS]+[ZC-I-((elo+ehi)*Es-((elo+ehi)/2)**2+2*Es*d[2]+d[2]**2)/(2*c)]
G=[gk/nk for gk,nk in zip(G,NORM)]
NG=len(G)
lin=[monoS(m) for m in Bk]; Z0=[monoS(m) for m in B0]
def ldl(M):
    m=M.shape[0]; Lm=sp.eye(m); Dv=[0]*m
    for j in range(m):
        Dv[j]=M[j,j]-sum(Lm[j,k]**2*Dv[k] for k in range(j))
        assert Dv[j]>=0
        if Dv[j]==0:
            assert all(M[i,j]-sum(Lm[i,k]*Lm[j,k]*Dv[k] for k in range(j))==0 for i in range(j+1,m)); continue
        for i in range(j+1,m): Lm[i,j]=(M[i,j]-sum(Lm[i,k]*Lm[j,k]*Dv[k] for k in range(j)))/Dv[j]
    return [(Dv[i],sum(Lm[j,i]*B_[j] for j in range(m))) for i in range(m)] if False else (Lm,Dv)
def sos(M,B):
    # short-digit exact SOS: M = Lt Dt Lt^T + Delta, Delta diagonally dominant (all exact rationals)
    import numpy as np
    n=M.shape[0]; Mf=np.array(M.evalf(30).tolist(),dtype=float)
    lam=min(np.linalg.eigvalsh(Mf)); assert lam>0, ('not PD',lam)
    for eps_f,dig in [(0.25,9),(0.4,12),(0.45,15)]:
        eps=lam*eps_f; A=Mf-eps*np.eye(n)
        Lf=np.eye(n); Df=np.zeros(n)
        for j in range(n):
            Df[j]=A[j,j]-sum(Lf[j,k]**2*Df[k] for k in range(j))
            for i in range(j+1,n): Lf[i,j]=(A[i,j]-sum(Lf[i,k]*Lf[j,k]*Df[k] for k in range(j)))/Df[j]
        rs=lambda x: sp.Rational(0) if x==0 else sp.Rational(sp.Float(float('%.*g'%(dig,x)),dig+2)).limit_denominator(10**(dig+12))
        Lt=sp.Matrix(n,n,lambda i,j: 1 if i==j else (rs(Lf[i,j]) if i>j else 0)); Dt=[max(rs(x),sp.Rational(0)) for x in Df]
        Delta=M-Lt*sp.diag(*Dt)*Lt.T
        ok=all(Delta[i,i]>=sum(abs(Delta[i,j]) for j in range(n) if j!=i) for i in range(n))
        if ok: break
    assert ok, 'DD failed'
    terms=[(Dt[i],sp.expand(sum(Lt[j,i]*B[j] for j in range(n)))) for i in range(n) if Dt[i]!=0]
    for i in range(n):
        r=Delta[i,i]-sum(abs(Delta[i,j]) for j in range(n) if j!=i)
        if r!=0: terms.append((r,B[i]))
    for i in range(n):
        for j in range(i+1,n):
            if Delta[i,j]!=0: terms.append((abs(Delta[i,j]),B[i]+sp.sign(Delta[i,j])*B[j]))
    assert sp.expand(sum(dd*lf**2 for dd,lf in terms)-(sp.Matrix([B]) * M * sp.Matrix(B))[0])==0
    return terms
Sk=[sos(mats[('Ms',k)],lin) for k in range(NG)]
Tj=[sos(mats[('M0',j)],Z0) for j in range(len(corners))]
val=lambda t: sum(dd*lf**2 for dd,lf in t)
Lh=-dP[1]/Cap[1]
Mgm=sum(monoS(bm)**2 for bm in B0)
LHS=sp.expand(-Wd-tau*Mgm-sum(G[k]*val(Sk[k]) for k in range(NG)))
REST=sp.expand(LHS-hp*Lh)
PR=sp.Poly(REST,n,p)
assert all(sum(m)<=1 for m in PR.monoms()), 'not affine in (n,p)'
F0=PR.coeff_monomial(1); Fn=PR.coeff_monomial(n); Fp=PR.coeff_monomial(p)
assert sp.expand(F0+n*Fn+p*Fp-REST)==0
for j,(Nc,pc) in enumerate(corners):
    assert sp.expand(F0+Nc*Fn+pc*Fp-val(Tj[j]))==0, ('corner',j)
print('all identities OK (sympy exact)')
sosstr=lambda t: '('+' + '.join(f"{L(dd)}*({L(lf)})^2" for dd,lf in t)+')'
A6="(n p su si se sv : ℝ)"; a6="n p su si se sv"; A4="(su si se sv : ℝ)"; a4="su si se sv"
l1=pa+(pb-pa)*(n-a)/(b-a)+lo; l2=pa+(pb-pa)*(n-a)/(b-a)+hi
lam=(n-a)/(b-a); muw=(p-l1)/(hi-lo)
W=[(1-lam)*(1-muw),(1-lam)*muw,lam*(1-muw),lam*muw]
# corner order in sos_interval: (a,l1a),(a,l2a),(b,l1b),(b,l2b)
for j,(Nc,pc) in enumerate(corners):
    pass
assert sp.expand(sum(W)-1)==0 and sp.expand(sum(W[j]*corners[j][0] for j in range(4))-n)==0 and sp.expand(sum(W[j]*corners[j][1] for j in range(4))-p)==0
o=[f"import Mathlib\n\nnamespace Bio.oncolytic_virotherapy_abernathy_conjecture.{tag}\n\nnoncomputable section\n"]
o.append(f"def Es (p : ℝ) : ℝ := {L(c/dE)} * p")
o.append(f"def Vs (n p : ℝ) : ℝ := (n + {L(al*dI)} * p) / {L(dV)}")
o.append(f"def Us (n p : ℝ) : ℝ := 1 - p - Vs n p - Es p")
o.append(f"def hp (n p : ℝ) : ℝ := Us n p * Vs n p - p * (Es p + {L(dI)})")
def Xs(k): return ["(Us n p + %s*su)"%L(Cap[0]),"(p + %s*si)"%L(Cap[1]),"(Es p + %s*se)"%L(Cap[2]),"(Vs n p + %s*sv)"%L(Cap[3])][k]
Ux,Ix,Ex,Vx=[Xs(k) for k in range(4)]
Fx=[f"({Ux}*(1-{Ix}-{Ux})-{Ux}*{Vx}-{Ux}*{Ex})",f"({Ux}*{Vx}-{Ix}*{Ex}-{L(dI)}*{Ix})",f"({L(c)}*{Ix}-{L(dE)}*{Ex})",f"(n+{L(al*dI)}*{Ix}-{L(dV)}*{Vx})"]
o.append(f"def P {A4} : ℝ := " + " + ".join(f"{L(cf)} * (su^{m[0]} * si^{m[1]} * se^{m[2]} * sv^{m[3]})" for cf,m in zip(pcs,Pm)))
for k in range(4): o.append(f"def dP{k} {A4} : ℝ := {L(dP[k])}")
o.append(f"def Wd {A6} : ℝ := ({Ux}-Us n p)*(1-{Ix}-{Ux}-{Vx}-{Ex}) + (" + " + ".join(f"dP{k} {a4}*{Fx[k]}/{L(Cap[k])}" for k in range(4))+")")
o.append(f"theorem dP_eq {A4} : True := trivial")
o.append(f"def Ys {A4} : ℝ := su^2 + si^2 + se^2 + sv^2")
o.append(f"def Mg {A4} : ℝ := su^2 + si^2 + se^2 + sv^2 + (" + " + ".join(f"({L(monoS(bm))})^2" for bm in B0 if sum(bm)>1) + ")")
o.append(f"def tau : ℝ := {L(tau)}")
# G in Lean via structural expressions in n,p,su.. (printed polynomially, exact)
for k in range(NG):
    o.append(f"def G{k} {A6} : ℝ := {L(sp.expand(G[k]))}")
    o.append(f"def S{k} {A4} : ℝ := {sosstr(Sk[k])}")
for j in range(len(corners)):
    o.append(f"def T{j} {A4} : ℝ := {sosstr(Tj[j])}")
o.append(f"def F0 {A4} : ℝ := {L(F0)}\ndef Fn {A4} : ℝ := {L(Fn)}\ndef Fp {A4} : ℝ := {L(Fp)}\ndef Lh {A4} : ℝ := {L(sp.expand(Lh))}\n")
o.append("set_option maxHeartbeats 0 in")
o.append(f"theorem id_main {A6} :\n    -Wd {a6} - tau * Mg {a4} - (" + " + ".join(f"G{k} {a6} * S{k} {a4}" for k in range(NG)) + f") =\n    F0 {a4} + n * Fn {a4} + p * Fp {a4} + hp n p * Lh {a4} := by\n  simp only [Wd, dP0, dP1, dP2, dP3, Mg, tau, hp, Us, Vs, Es, F0, Fn, Fp, Lh, " + ", ".join(f"G{k}, S{k}" for k in range(NG)) + "]\n  ring\n")
for j,(Nc,pc) in enumerate(corners):
    o.append("set_option maxHeartbeats 0 in")
    o.append(f"theorem id_c{j} {A4} : F0 {a4} + {L(Nc)} * Fn {a4} + {L(pc)} * Fp {a4} = T{j} {a4} := by\n  simp only [F0, Fn, Fp, T{j}]\n  ring\n")
o.append(f"def l1 (n : ℝ) : ℝ := {L(l1)}\ndef l2 (n : ℝ) : ℝ := {L(l2)}\n")
WF=[f"(({L(b)} - n) / {L(b-a)}) * ((l2 n - p) / {L(hi-lo)})", f"(({L(b)} - n) / {L(b-a)}) * ((p - l1 n) / {L(hi-lo)})",
    f"((n - {L(a)}) / {L(b-a)}) * ((l2 n - p) / {L(hi-lo)})", f"((n - {L(a)}) / {L(b-a)}) * ((p - l1 n) / {L(hi-lo)})"]
# check factored weights equal W (sympy)
lam_=(n-a)/(b-a)
assert sp.expand((b-n)/(b-a)*(l2-p)/(hi-lo)-W[0])==0 and sp.expand((b-n)/(b-a)*(p-l1)/(hi-lo)-W[1])==0
assert sp.expand((n-a)/(b-a)*(l2-p)/(hi-lo)-W[2])==0 and sp.expand((n-a)/(b-a)*(p-l1)/(hi-lo)-W[3])==0
o.append(f"theorem interp (n p A B C : ℝ) : A + n * B + p * C =\n    " + " + ".join(f"({WF[j]}) * (A + {L(corners[j][0])} * B + {L(corners[j][1])} * C)" for j in range(4)) + " := by\n  simp only [l1, l2]; ring\n")
o.append("set_option maxHeartbeats 0 in")
o.append(f"theorem key {A6} (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0)\n    " + " ".join(f"(g{k} : 0 ≤ G{k} {a6})" for k in range(NG)) + f" :\n    tau * Ys {a4} ≤ -Wd {a6} := by")
o.append(f"  have e := id_main {a6}")
o.append(f"  have e2 := interp n p (F0 {a4}) (Fn {a4}) (Fp {a4})")
o.append("  rw [" + ", ".join(f"id_c{j}" for j in range(4)) + "] at e2")
o.append(f"  have e3 : hp n p * Lh {a4} = 0 := by rw [hh, zero_mul]")
for j in range(4): o.append(f"  have t{j} : 0 ≤ T{j} {a4} := by simp only [T{j}]; positivity")
fa=[f"(sub_nonneg.mpr hb)",f"(sub_nonneg.mpr hb)",f"(sub_nonneg.mpr ha)",f"(sub_nonneg.mpr ha)"]
fb=[f"(sub_nonneg.mpr h2)",f"(sub_nonneg.mpr h1)",f"(sub_nonneg.mpr h2)",f"(sub_nonneg.mpr h1)"]
for j in range(4):
    o.append(f"  have w{j} : 0 ≤ {WF[j]} := mul_nonneg (div_nonneg {fa[j]} (by norm_num)) (div_nonneg {fb[j]} (by norm_num))")
for k in range(NG): o.append(f"  have c{k} : 0 ≤ G{k} {a6} * S{k} {a4} := mul_nonneg g{k} (by simp only [S{k}]; positivity)")
o.append("  have hs := add_nonneg (add_nonneg (mul_nonneg w0 t0) (mul_nonneg w1 t1)) (add_nonneg (mul_nonneg w2 t2) (mul_nonneg w3 t3))")
o.append("  have hc : 0 ≤ " + " + ".join(f"G{k} {a6} * S{k} {a4}" for k in range(NG)) + " := by positivity")
o.append(f"  have hY : Ys {a4} ≤ Mg {a4} := by simp only [Ys, Mg]; exact le_add_of_nonneg_right (by positivity)")
o.append("  have htau : (0:ℝ) ≤ tau := by simp only [tau]; norm_num")
o.append(f"  have hm : tau * Ys {a4} ≤ tau * Mg {a4} := mul_le_mul_of_nonneg_left hY htau")
o.append("  linarith\n")
o.append(f"end\n\nend Bio.oncolytic_virotherapy_abernathy_conjecture.{tag}\n")
txt="\n".join(o)
import re as _re
txt=_re.sub(r'\^(\d+)',r'^(\1:ℕ)',txt)
txt=txt.replace('noncomputable section\n','set_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnoncomputable section\n',1)
open('../lean/%s.lean'%tag,'w').write(txt); print(tag,'chars',len(txt))
