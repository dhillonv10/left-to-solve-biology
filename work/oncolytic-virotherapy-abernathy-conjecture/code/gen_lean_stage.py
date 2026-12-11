# Generate the Lean key lemmas of a stage certificate (exact_stage<OUT>_<iv>.pkl): prefix S.
import sympy as sp, pickle, sys, os, re
R=sp.Rational
OUT=os.environ.get('OUT','st'); iv=sys.argv[1]; tag='S'+OUT+'_'+iv.replace(',','_').replace('.','p')
X_=pickle.load(open('../results/exact_stage%s_%s.pkl'%(OUT,iv.replace(',','_')),'rb'))
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
a,b=X_['a'],X_['b']; UC,IC,EC,VC,ZC=[R(x) for x in X_['caps'].split(',')]; I2,Z2,V2=[R(x) for x in X_['targets'].split(',')]
Cap=[UC,IC,EC,VC]; XB=[R(x) for x in X_['XB']]; LAM=R(X_['LAM']); MU=R(X_['MU']); NORM=[R(x) for x in X_['NORM']]; eps=R(X_['eps'])
Pm,B0,Bk,Bt0,Btk=X_['Pm'],X_['B0'],X_['Bk'],X_['Bt0'],X_['Btk']; pcs=[R(x) for x in X_['pc']]
M=lambda A: sp.Matrix([[R(t) for t in row] for row in A])
su,si,se,sv,n=sp.symbols('su si se sv n'); S=[su,si,se,sv]; GENS=[su,si,se,sv,n,sp.Symbol('p')]
def L(e):
    e=sp.sympify(e)
    if e.is_Rational: return '(%d:ℝ)'%e.p if e.q==1 else '((%d:ℝ)/%d)'%(e.p,e.q)
    pl=sp.Poly(sp.expand(e),*GENS); ts=[]
    for m,cf in zip(pl.monoms(),pl.coeffs()):
        mon=''.join(f'*{GENS[k]}'+(f'^{m[k]}' if m[k]>1 else '') for k in range(6) if m[k]>0)
        ts.append(L(cf)+mon)
    return '('+(' + '.join(ts) if ts else '0')+')'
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

monoS=lambda m: sp.prod([S[k]**m[k] for k in range(4)])
U,I,E,V=[XB[k]+Cap[k]*S[k] for k in range(4)]
F=[U*(1-I-U)-U*V-U*E, U*V-g*I*E-dI*I, c*I-dE*E, n+al*dI*I-dV*V]
W1=sum(cf*monoS(m) for cf,m in zip(pcs,Pm)); dW=[sp.expand(sp.diff(W1,S[k])) for k in range(4)]
Wd1=sum(dW[k]*F[k]/Cap[k] for k in range(4))
Mg=sum(monoS(bm)**2 for bm in B0); assert (0,0,0,0) in B0
mu=R(99,100)*dI/c; LAMS=[1,3,10,30,100,300,1000,3000]; EPS=R(1,10000)
i0=lambda L_: L_*UC*VC/(c-dE*L_)
G=[U,UC-U,I,IC-I,E,EC-E,V-R(99,100)*n/dV,VC-V,E-139*(V-n/dE)+EPS,1+EPS-U-I-mu*E]+[E-L_*(I-i0(L_))+EPS for L_ in LAMS]+[ZC-I-E**2/(2*c)]
G=[sp.expand(gk/nk) for gk,nk in zip(G,NORM)]; NG=len(G)
lin=[monoS(m) for m in Bk]; Z0=[monoS(m) for m in B0]; lint=[monoS(m) for m in Btk]; Zt=[monoS(m) for m in Bt0]
val=lambda t: sum(dd*lf**2 for dd,lf in t)
sosstr=lambda t: '('+' + '.join(f"{L(dd)}*({L(lf)})^2" for dd,lf in t)+')'
TG=[I2-I, Z2-I-E**2/(2*c), V2-V]
certs=[]   # (name, lhs_expr_without_multipliers, mult sos list, corner sos list)
Sk=[sos(M(X_['Ms'][k]),lin) for k in range(NG)]; T0=[sos(M(X_['M0'][j]),Z0) for j in range(2)]
certs.append(('m', -Wd1-LAM*(W1-1)-eps*Mg/len(B0), Sk, T0))
for j in range(3):
    certs.append((f't{j}', TG[j]-MU*(1-W1), [sos(M(X_['TMs'][j][k]),lint) for k in range(NG)], [sos(M(X_['TM0'][j][ci]),Zt) for ci in range(2)]))
A5="(n su si se sv : ℝ)"; a5="n su si se sv"; A4="(su si se sv : ℝ)"; a4="su si se sv"
o=[f"import Mathlib\n\nnamespace Bio.oncolytic_virotherapy_abernathy_conjecture.{tag}\n\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\nnoncomputable section\n"]
o.append(f"def W1 {A4} : ℝ := {L(sp.expand(W1))}")
for k in range(4): o.append(f"def dW{k} {A4} : ℝ := {L(dW[k])}")
Fx=[f"({L(sp.expand(F[k]))})" for k in range(4)]
o.append(f"def Wd1 {A5} : ℝ := " + " + ".join(f"dW{k} {a4} * {Fx[k]} / {L(Cap[k])}" for k in range(4)))
o.append(f"def Mg {A4} : ℝ := 1 + (" + " + ".join(f"({L(monoS(bm))})^2" for bm in B0 if sum(bm)>0) + ")")
o.append(f"def TG0 {A4} : ℝ := {L(sp.expand(TG[0]))}\ndef TG1 {A4} : ℝ := {L(sp.expand(TG[1]))}\ndef TG2 {A4} : ℝ := {L(sp.expand(TG[2]))}")
for k in range(NG): o.append(f"def G{k} {A5} : ℝ := {L(G[k])}")
LHSL={'m':f"-Wd1 {a5} - {L(LAM)} * (W1 {a4} - 1) - {L(eps/len(B0))} * Mg {a4}",
      't0':f"TG0 {a4} - {L(MU)} * (1 - W1 {a4})",'t1':f"TG1 {a4} - {L(MU)} * (1 - W1 {a4})",'t2':f"TG2 {a4} - {L(MU)} * (1 - W1 {a4})"}
for nm,lhs,SK,TC in certs:
    for k in range(NG): o.append(f"def S{nm}{k} {A4} : ℝ := {sosstr(SK[k])}")
    for ci in range(2): o.append(f"def T{nm}{ci} {A4} : ℝ := {sosstr(TC[ci])}")
    X=sp.expand(lhs-sum(G[k]*val(SK[k]) for k in range(NG)))
    PX=sp.Poly(X,n); assert PX.degree()<=1
    F0=PX.coeff_monomial(1); Fn=PX.coeff_monomial(n)
    for ci,Nc in enumerate((a,b)): assert sp.expand(F0+Nc*Fn-val(TC[ci]))==0, ('corner',nm,ci)
    o.append(f"def F0{nm} {A4} : ℝ := {L(F0)}\ndef Fn{nm} {A4} : ℝ := {L(Fn)}")
    unf=", ".join(["W1","Wd1","dW0","dW1","dW2","dW3","Mg","TG0","TG1","TG2",f"F0{nm}",f"Fn{nm}"]+[f"G{k}" for k in range(NG)]+[f"S{nm}{k}" for k in range(NG)])
    o.append(f"set_option maxHeartbeats 0 in\ntheorem id_{nm} {A5} :\n    {LHSL[nm]} - (" + " + ".join(f"G{k} {a5} * S{nm}{k} {a4}" for k in range(NG)) + f") =\n    F0{nm} {a4} + n * Fn{nm} {a4} := by\n  simp only [{unf}]\n  ring\n")
    for ci,Nc in enumerate((a,b)):
        o.append(f"set_option maxHeartbeats 0 in\ntheorem idc_{nm}{ci} {A4} : F0{nm} {a4} + {L(Nc)} * Fn{nm} {a4} = T{nm}{ci} {a4} := by\n  simp only [F0{nm}, Fn{nm}, T{nm}{ci}]\n  ring\n")
    o.append(f"theorem key_{nm} {A5} (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) " + " ".join(f"(g{k} : 0 ≤ G{k} {a5})" for k in range(NG)) + f" :\n    0 ≤ {LHSL[nm]} := by")
    o.append(f"  have e := id_{nm} {a5}")
    o.append(f"  have e0 := idc_{nm}0 {a4}\n  have e1 := idc_{nm}1 {a4}")
    o.append(f"  have t0 : 0 ≤ T{nm}0 {a4} := by simp only [T{nm}0]; positivity\n  have t1 : 0 ≤ T{nm}1 {a4} := by simp only [T{nm}1]; positivity")
    o.append(f"  have hab : F0{nm} {a4} + n * Fn{nm} {a4} = (({L(b)} - n) / {L(b-a)}) * T{nm}0 {a4} + ((n - {L(a)}) / {L(b-a)}) * T{nm}1 {a4} := by\n    rw [← e0, ← e1]; ring")
    o.append(f"  have w : 0 ≤ (({L(b)} - n) / {L(b-a)}) * T{nm}0 {a4} + ((n - {L(a)}) / {L(b-a)}) * T{nm}1 {a4} :=\n    add_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr hb) (by norm_num)) t0) (mul_nonneg (div_nonneg (sub_nonneg.mpr ha) (by norm_num)) t1)")
    for k in range(NG): o.append(f"  have c{k} : 0 ≤ G{k} {a5} * S{nm}{k} {a4} := mul_nonneg g{k} (by simp only [S{nm}{k}]; positivity)")
    o.append("  linarith\n")
o.append(f"theorem dec {A5} (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) " + " ".join(f"(g{k} : 0 ≤ G{k} {a5})" for k in range(NG)) + f" (hW : 1 ≤ W1 {a4}) :\n    Wd1 {a5} ≤ -{L(eps/len(B0))} := by")
o.append(f"  have h := key_m {a5} ha hb " + " ".join(f"g{k}" for k in range(NG)))
o.append(f"  have hm : 1 ≤ Mg {a4} := by simp only [Mg]; exact le_add_of_nonneg_right (by positivity)")
o.append("  nlinarith\n")
for j in range(3):
    o.append(f"theorem tgt{j} {A5} (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) " + " ".join(f"(g{k} : 0 ≤ G{k} {a5})" for k in range(NG)) + f" (hW : W1 {a4} ≤ 1) :\n    0 ≤ TG{j} {a4} := by")
    o.append(f"  have h := key_t{j} {a5} ha hb " + " ".join(f"g{k}" for k in range(NG)))
    o.append("  nlinarith\n")
o.append(f"end\n\nend Bio.oncolytic_virotherapy_abernathy_conjecture.{tag}\n")
txt="\n".join(o)
txt=re.sub(r'\^(\d+)',r'^(\1:ℕ)',txt)
open('../lean/%s.lean'%tag,'w').write(txt); print(tag,'chars',len(txt),'all identities OK (sympy exact)')
