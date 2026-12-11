# Generate IM_<tag>.lean: (a) for every n in [a,b], from the Lean key lemma in I<tag>.lean.
import sympy as sp, pickle, sys, math
R=sp.Rational
iv=sys.argv[1]; tag='K'+iv.replace(',','_').replace('.','p'); NS='Bio.oncolytic_virotherapy_abernathy_conjecture'
S0=pickle.load(open('../results/intervald4_%s.pkl'%iv.replace(',','_'),'rb'))
X_=pickle.load(open('../results/exact_intervald4_%s.pkl'%iv.replace(',','_'),'rb'))
NORM=S0['NORM']; a,b=S0['a'],S0['b']; pa,pb,lo,hi=S0['l']
g=R(1); dI=R('3.22581'); c=R('13579.6'); dE=R('1.12903'); al=R('30.1451'); dV=R('7.41935')
UC,IC,EC,VC,ZC=[R(x) for x in X_['caps'].split(',')]; Cap=[UC,IC,EC,VC]
PC=[R(x) for x in X_['pc']]; PM=X_['Pm']; CB=sum(abs(x) for x in PC); tau=X_['tau']; elo,ehi=X_['elo'],X_['ehi']; em=(elo+ehi)/2
U_,I_,E_,V_,n,p=sp.symbols('U I E V n p'); GENS=[U_,I_,E_,V_,n,p]
def L(e):
    e=sp.sympify(e)
    if e.is_Rational: return '(%d:ℝ)'%e.p if e.q==1 else '((%d:ℝ)/%d)'%(e.p,e.q)
    pl=sp.Poly(sp.expand(e),*GENS); ts=[]
    for m,cf in zip(pl.monoms(),pl.coeffs()):
        mon=''.join(f'*{GENS[k]}'+(f'^{m[k]}' if m[k]>1 else '') for k in range(6) if m[k]>0)
        ts.append(L(cf)+mon)
    return '('+(' + '.join(ts) if ts else '0')+')'
up=lambda x,dig=6: R(math.ceil(float(x)*10**dig)+1,10**dig)
# ---------- bracket polynomials
Es=c*p/dE; Vs=(n+al*dI*p)/dV; Us=1-p-Vs-Es; hp=sp.expand(Us*Vs-p*(Es+dI))
l1=pa+(pb-pa)*(n-a)/(b-a)+lo; l2=pa+(pb-pa)*(n-a)/(b-a)+hi
q1=sp.Poly(sp.expand(hp.subs(p,l1)),n); q2=sp.Poly(sp.expand(hp.subs(p,l2)),n)
assert q1.eval(a)>0 and q1.eval(b)>0 and q1.coeff_monomial(n**2)<=0
c2=q2.coeff_monomial(n**2); assert c2<0
vert=-q2.coeff_monomial(n)/(2*c2); m=min(max(vert,a),b); m=R(int(m*10**6),10**6) if a<=R(int(m*10**6),10**6)<=b else m
T=lambda x: q2.eval(m)+sp.diff(q2.as_expr(),n).subs(n,m)*(x-m)
assert T(a)<0 and T(b)<0, 'tangent bound fails'
# positivity bounds of equilibrium on the bracket: p in [pmin,pmax]
pmin=min(l1.subs(n,a),l1.subs(n,b)); pmax=max(l2.subs(n,a),l2.subs(n,b))
assert pmin>0
# ---------- C7 chain
LAM7=[1,3,10,30,100,300,1000,3000,10000]
def isqrt_up(x):
    r=R(math.isqrt(int(x*10**30))+1,10**15); return r
Ik=R(10001,10000); chain=[]
while True:
    Vk=up((b+al*dI*Ik)/dV+R(1,10**6),7)
    best=None
    for lam in LAM7:
        i0=lam*UC*Vk/(c-dE*lam); B=lam*i0+R(1,10**4)-dI; F=UC*Vk
        r=(B+isqrt_up(B*B+4*lam*F))/(2*lam)
        if best is None or r<best[0]: best=(r,lam,i0,B,F)
    r,lam,i0,B,F=best
    Inext=up(r*(1+R(1,10**7)),9)
    if Inext<=IC: Inext=IC
    assert B<=2*lam*Inext and lam*Inext**2-B*Inext-F>0
    chain.append((Ik,Vk,lam,Inext))
    if Inext==IC: break
    assert Inext<Ik, ('stall',float(Ik),float(Inext)); Ik=Inext
    assert len(chain)<400
print('C7 chain length',len(chain))
assert 1-a/dV+R(2,10**5)<=UC and (b+al*dI*IC)/dV+R(1,10**6)<=VC and UC*VC/(2*dE)+R(1,10**6)<=ZC and 2*c*ZC<=EC**2
LAMS=[1,3,10,30,100,300,1000,3000]; mu=R(99,100)*dI/c; EPS=R(1,10000)
i0=lambda lam: lam*UC*VC/(c-dE*lam)
# natural-form constraints (must match gen_lean_interval.py's G list, divided by NORM)
Gnat=[U_,UC-U_,I_,IC-I_,E_,EC-E_,V_-R(99,100)*n/dV,VC-V_,E_-139*(V_-n/dE)+EPS,1+EPS-U_-I_-mu*E_]+[E_-lam*(I_-i0(lam))+EPS for lam in LAMS]+[ZC-I_-((elo+ehi)*Es-em**2+2*Es*(E_-Es)+(E_-Es)**2)/(2*c)]
NG=len(Gnat)
# Lipschitz bounds for F_k / Cap_k on the region
BF=[UC*(1+IC+UC+VC+EC)/UC, (UC*VC+IC*EC+dI*IC)/IC, (c*IC+dE*EC)/EC, (b+al*dI*IC+dV*VC)/VC]
BF=[R(math.ceil(float(x))+1) for x in BF]
SN=['su','si','se','sv']
o=[]
o.append(f"""import Mathlib
import «Defs»
import «Elementary»
import «Cuts»
import «Cuts2»
import «Cuts3»
import «Chain»
import «Lyap»
import «Converge»
import «Positivity»
import «Nonneg»
import «IGen»
import «Cuts7»
import «IGen7»
import «IGen4»
import «{tag}»

open Set Filter Topology

namespace {NS}

noncomputable section

namespace M{tag}

open Aux IGen IGen4 {tag}

theorem br1 (n : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) : 0 < hp n (l1 n) := by
  have e : hp n (l1 n) = {L(q1.as_expr())} := by simp only [hp, Us, Vs, Es, l1]; ring
  rw [e]; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem br2 (n : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) : hp n (l2 n) < 0 := by
  have e : hp n (l2 n) = {L(q2.as_expr())} := by simp only [hp, Us, Vs, Es, l2]; ring
  rw [e]; nlinarith [sq_nonneg (n - {L(m)})]

theorem exists_root (n : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) : ∃ p, l1 n ≤ p ∧ p ≤ l2 n ∧ hp n p = 0 := by
  have hle : l1 n ≤ l2 n := by simp only [l1, l2]; linarith
  have hc : Continuous (fun p => hp n p) := by unfold hp Us Vs Es; fun_prop
  obtain ⟨p, hp', hz⟩ := intermediate_value_Icc' hle hc.continuousOn ⟨(br2 n ha hb).le, (br1 n ha hb).le⟩
  exact ⟨p, hp'.1, hp'.2, hz⟩

theorem pbounds (n p : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) :
    {L(pmin)} ≤ p ∧ p ≤ {L(pmax)} := by
  simp only [l1, l2] at h1 h2; constructor <;> linarith

theorem equil (n p : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0) :
    IsPosEquilibrium n (Us n p) p (Es p) (Vs n p) := by
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  simp only [l1, l2] at h1 h2
  have hh' := hh
  simp only [hp] at hh'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Us, Vs, Es]; linarith
  · linarith
  · simp only [Es]; linarith
  · simp only [Vs]; linarith
  · simp only [Us, Es, Vs, γ, δI, c, δE, α, δV]; norm_num; ring
  · simp only [Us, Es, Vs, γ, δI, c, δE, α, δV] at hh' ⊢; norm_num at hh' ⊢; linear_combination hh'
  · simp only [Es, c, δE]; norm_num; ring
  · simp only [Vs, α, δI, δV]; norm_num; ring
""")
# ---------- region
o.append(f"""set_option maxHeartbeats 4000000 in
theorem region (n : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      U t ≤ {L(UC)} ∧ n / δV - 1 / 100000 ≤ V t ∧
      V t ≤ (n + α * δI * {L(IC)}) / δV + 1 / 1000000 ∧ I t ≤ {L(IC)} ∧
      I t + γ * E t ^ 2 / (2 * c) ≤ {L(ZC)} ∧
      139 * (V t - n / δE) - 1 / 10000 ≤ E t ∧
      U t + I t + (99 / 100 * δI / c) * E t ≤ 1 + 1 / 10000 ∧
      (∀ lam ∈ ({{1, 3, 10, 30, 100, 300, 1000, 3000}} : Finset ℝ),
        lam * (I t - lam * {L(UC)} * {L(VC)} / (c - δE * lam)) - E t ≤ 1 / 10000) := by
  have hn0 : (0:ℝ) ≤ n := by linarith
  have hU := fun t ht => (hsol t ht).1
  have hI := fun t ht => (hsol t ht).2.1
  have hE := fun t ht => (hsol t ht).2.2.1
  have hV := fun t ht => (hsol t ht).2.2.2
  obtain ⟨T1, hT1, hVlo⟩ := V_eventually_ge I V n α δI δV (1 / 100000) (by norm_num)
    (by norm_num [δV]) (by norm_num [α, δI]) hV hI0
  have hvlo : n / δV - 1 / 100000 ≤ 1 := by rw [eδV]; linarith
  obtain ⟨T2, hT2, hUc⟩ := cut_C0 U I E V (n / δV - 1 / 100000) (1 / 100000) T1 (by norm_num)
    hT1 hvlo hU hI0 hE0 hVlo
  have hUcap : 1 - (n / δV - 1 / 100000) + 1 / 100000 ≤ {L(UC)} := by rw [eδV]; linarith
  have hUc' : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ {L(UC)} :=
    ⟨T2, hT2, fun t ht => le_trans (hUc t ht) hUcap⟩
  obtain ⟨T3, hT3, hC2⟩ := cut_C2 U I E V γ δI c δE (99 / 100 * δI / c) (1 / 10000)
    (by norm_num [γ]) (by norm_num [δE]) (by norm_num [δI, c]) (by norm_num [δI, c])
    (by norm_num [δI, c]) (by norm_num) hU hI hE hU0 hI0 hE0
  have z0 : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t ≤ 10001 / 10000 := by
    refine ⟨T3, hT3, fun t ht => ?_⟩
    have := hC2 t ht; have u := hU0 t (le_trans hT3 ht); have e := hE0 t (le_trans hT3 ht)
    have : 0 ≤ (99 / 100 * δI / c) * E t := by
      apply mul_nonneg _ e; norm_num [δI, c]
    linarith
""")
prev='z0'
for k,(Ik,Vk,lam,Inext) in enumerate(chain):
    o.append(f"  have z{k+1} := c7step n {L(b)} hb U I E V hsol hU0 hI0 hE0 hV0 {L(UC)} {L(Ik)} {L(Vk)} {lam} {L(Inext)} hUc' {prev}\n    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])")
    prev=f'z{k+1}'
o.append(f"""  have zF := {prev}
  obtain ⟨T4, hT4, hVc⟩ := cut_Vcap I V n α δI δV {L(IC)} (1 / 1000000) _
    (by norm_num [α, δI]) (by norm_num [δV]) (by norm_num) zF.choose_spec.1 hV zF.choose_spec.2
  obtain ⟨T5, hT5, hC1⟩ := cut_C1 I E V c δE α δI δV n 139 (1 / 10000) (by norm_num [δE])
    (by norm_num) (by norm_num [α, δI, c]) (by norm_num [δE, δV]) (by norm_num) hE hV hI0 hV0
  have hVcap : (n + α * δI * {L(IC)}) / δV + 1 / 1000000 ≤ {L(VC)} := by
    rw [eδV, eα, eδI]; linarith
  have hU5 : ∀ t, T2 ≤ t → U t ≤ {L(UC)} := fun t ht => le_trans (hUc t ht) hUcap
  have hV5 : ∀ t, T4 ≤ t → V t ≤ {L(VC)} := fun t ht => le_trans (hVc t ht) hVcap
  obtain ⟨T6, hT6, hb6⟩ := ev_and ⟨T2, hT2, hU5⟩ ⟨T4, hT4, hV5⟩
  have C5 : ∀ lam : ℝ, 0 < lam → δE * lam < c →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
        lam * (I t - lam * {L(UC)} * {L(VC)} / (c - δE * lam)) - E t ≤ 1 / 10000 :=
    fun lam hl hcl => cut_C5 U I E V γ δI c δE lam {L(UC)} {L(VC)} (1 / 10000) T6
      (by norm_num [γ]) (by norm_num [δI]) (by norm_num [δE]) hl hcl (by norm_num) hT6 hI hE
      hU0 hI0 hE0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  obtain ⟨S1, hS1, l1'⟩ := C5 1 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S2, hS2, l2'⟩ := C5 3 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S3, hS3, l3'⟩ := C5 10 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S4, hS4, l4'⟩ := C5 30 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S5, hS5, l5'⟩ := C5 100 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S6, hS6, l6'⟩ := C5 300 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S7, hS7, l7'⟩ := C5 1000 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S8, hS8, l8'⟩ := C5 3000 (by norm_num) (by norm_num [δE, c])
  obtain ⟨TZ, hTZ, hZ'⟩ := cut_C6 U I E V γ δI c δE (2 * δE) {L(UC)} {L(VC)} (1 / 1000000) T6
    (by norm_num [γ]) (by norm_num [c]) (by norm_num [δE]) (by norm_num [δE, δI]) le_rfl (by norm_num) hT6
    hI hE hU0 hI0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  have hZc : ({L(UC)}:ℝ) * {L(VC)} / (2 * δE) + 1 / 1000000 ≤ {L(ZC)} := by norm_num [δE]
  obtain ⟨TI, hTI, hIc⟩ := zF
  refine ⟨T1 + T2 + T3 + T4 + T5 + TZ + TI + S1 + S2 + S3 + S4 + S5 + S6 + S7 + S8, by positivity,
    fun t ht => ?_⟩
  refine ⟨hU5 t (by linarith), hVlo t (by linarith), hVc t (by linarith), hIc t (by linarith),
    le_trans (hZ' t (by linarith)) hZc,
    hC1 t (by linarith), hC2 t (by linarith), ?_⟩
  intro lam hlam
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
  rcases hlam with h | h | h | h | h | h | h | h <;> subst h
  · exact l1' t (by linarith)
  · exact l2' t (by linarith)
  · exact l3' t (by linarith)
  · exact l4' t (by linarith)
  · exact l5' t (by linarith)
  · exact l6' t (by linarith)
  · exact l7' t (by linarith)
  · exact l8' t (by linarith)
""")
# ---------- G equations and key_x
sx=[f"((U - Us n p) / {L(Cap[0])})",f"((I - p) / {L(Cap[1])})",f"((E - Es p) / {L(Cap[2])})",f"((V - Vs n p) / {L(Cap[3])})"]
SX=" ".join(sx)
for k in range(NG):
    o.append(f"theorem Geq{k} (n p U I E V : ℝ) : G{k} n p {SX} = {L(sp.expand(Gnat[k]))} / {L(NORM[k])} := by\n  simp only [G{k}, Us, Vs, Es]; ring\n")
facts=["(hU0 : 0 ≤ U)","(hI0 : 0 ≤ I)","(hE0 : 0 ≤ E)",f"(r1 : U ≤ {L(UC)})","(r4 : n / δV - 1 / 100000 ≤ V)",
 f"(r5 : V ≤ (n + α * δI * {L(IC)}) / δV + 1 / 1000000)",f"(rI : I ≤ {L(IC)})",f"(r6 : I + γ * E ^ 2 / (2 * c) ≤ {L(ZC)})",
 "(r7 : 139 * (V - n / δE) - 1 / 10000 ≤ E)","(r8 : U + I + (99 / 100 * δI / c) * E ≤ 1 + 1 / 10000)"]+\
 [f"(c5_{j} : ({lam}:ℝ) * (I - ({lam}:ℝ) * {L(UC)} * {L(VC)} / (c - δE * ({lam}:ℝ))) - E ≤ 1 / 10000)" for j,lam in enumerate(LAMS)]
o.append("set_option maxHeartbeats 4000000 in")
o.append(f"theorem key_x (n p U I E V : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0)\n    "+" ".join(facts)+f" :\n    tau * Ys {SX} ≤ -Wd n p {SX} := by")
o.append("  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 r7 r8 " + " ".join(f"c5_{j}" for j in range(8)))
o.append("  norm_num at r4 r5 r6 r7 r8 " + " ".join(f"c5_{j}" for j in range(8)))
o.append("  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2")
o.append("  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E")
o.append(f"  have hEc : E ≤ {L(EC)} := by nlinarith")
o.append(f"  have hEm := sq_nonneg ({L(c/dE)} * p - {L(em)})")
o.append("  apply key n p _ _ _ _ ha hb h1 h2 hh " + " ".join(f"(by rw [Geq{k}]; apply div_nonneg _ (by norm_num); linarith)" for k in range(NG)))
# ---------- P derivative / lower bound
FN='abcd'
def mono_fun(m): 
    f=[FN[k]+' x' for k in range(4) for _ in range(m[k])]; return ' * '.join(f)
def mono_chain(m):
    f=['h'+FN[k] for k in range(4) for _ in range(m[k])]
    e=f[0]
    for g_ in f[1:]: e=f'({e}.mul {g_})'
    return e
terms=[(cf,m) for cf,m in zip(PC,PM) if cf!=0]
funP=" + ".join(f"{L(cf)} * ({mono_fun(m)})" for cf,m in terms)
expr=f"({mono_chain(terms[0][1])}.const_mul {L(terms[0][0])})"
for cf,m in terms[1:]: expr=f"({expr}.add ({mono_chain(m)}.const_mul {L(cf)}))"
lbs=[]
for k,(cf,m) in enumerate(terms):
    lem='term_lb_pos' if cf>0 else 'term_lb_neg'
    sgn='(by norm_num)'
    lbs.append(f"  have t{k} := {lem} {L(cf)} _ {sgn} (mono_le su si se sv {m[0]} {m[1]} {m[2]} {m[3]} h1 h2 h3 h4)")
o.append(f"""
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_hasDeriv {{a b c d : ℝ → ℝ}} {{a' b' c' d' t : ℝ}} {{s : Set ℝ}} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => P (a x) (b x) (c x) (d x)) (dP0 (a t) (b t) (c t) (d t) * a' + dP1 (a t) (b t) (c t) (d t) * b' + dP2 (a t) (b t) (c t) (d t) * c' + dP3 (a t) (b t) (c t) (d t) * d') s t := by
  have e : (fun x => P (a x) (b x) (c x) (d x)) = fun x => {funP} := by
    funext x; simp only [P]; ring
  rw [e]
  exact {expr}.congr_deriv (by simp only [dP0, dP1, dP2, dP3, Pi.mul_apply]; ring)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_lb (su si se sv : ℝ) (h1 : |su| ≤ 1) (h2 : |si| ≤ 1) (h3 : |se| ≤ 1) (h4 : |sv| ≤ 1) :
    -{L(CB)} ≤ P su si se sv := by
"""+"\n".join(lbs)+"""
  simp only [P]; linarith

theorem Ys_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => Ys (a x) (b x) (c x) (d x)) ((a' * a t + a t * a') + (b' * b t + b t * b') + (c' * c t + c t * c') + (d' * d t + d t * d')) s t := by
  have e : (fun x => Ys (a x) (b x) (c x) (d x)) = fun x => a x * a x + b x * b x + c x * c x + d x * d x := by
    funext x; simp only [Ys]; ring
  rw [e]
  exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add (hd.mul hd)).congr_deriv (by ring)
""")
# bounds_at
o.append(f"""set_option maxHeartbeats 4000000 in
theorem bounds_at (n p U I E V : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ {L(UC)}) (r4 : n / δV - 1 / 100000 ≤ V)
    (r5 : V ≤ (n + α * δI * {L(IC)}) / δV + 1 / 1000000) (rI : I ≤ {L(IC)}) (r6 : I + γ * E ^ 2 / (2 * c) ≤ {L(ZC)}) :
    |(U - Us n p) / {L(UC)}| ≤ 1 ∧ |(I - p) / {L(IC)}| ≤ 1 ∧ |(E - Es p) / {L(EC)}| ≤ 1 ∧ |(V - Vs n p) / {L(VC)}| ≤ 1 ∧
    |(U * (1 - I - U) - U * V - U * E) / {L(UC)}| ≤ {L(BF[0])} ∧
    |(U * V - γ * I * E - δI * I) / {L(IC)}| ≤ {L(BF[1])} ∧
    |(c * I - δE * E) / {L(EC)}| ≤ {L(BF[2])} ∧
    |(n + α * δI * I - δV * V) / {L(VC)}| ≤ {L(BF[3])} := by
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  simp only [l1, l2] at h1 h2
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 ⊢
  norm_num at r4 r5 r6 ⊢
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hI1 : I ≤ {L(IC)} := rI
  have hE1 : E ≤ {L(EC)} := by nlinarith
  have hV1 : V ≤ {L(VC)} := by linarith
  have hV2 : 0 ≤ V := by linarith
  have hUs : 0 ≤ Us n p ∧ Us n p ≤ {L(UC)} := by simp only [Us, Vs, Es]; constructor <;> linarith
  have hEs : 0 ≤ Es p ∧ Es p ≤ {L(EC)} := by simp only [Es]; constructor <;> linarith
  have hVs : 0 ≤ Vs n p ∧ Vs n p ≤ {L(VC)} ∧ V - Vs n p ≥ -{L(VC)} := by simp only [Vs]; refine ⟨by linarith, by linarith, by linarith⟩
  have uI : U * I ≤ {L(UC)} * {L(IC)} := mul_le_mul r1 hI1 hI0 (by norm_num)
  have uU : U * U ≤ {L(UC)} * {L(UC)} := mul_le_mul r1 r1 hU0 (by norm_num)
  have uV : U * V ≤ {L(UC)} * {L(VC)} := mul_le_mul r1 hV1 hV2 (by norm_num)
  have uE : U * E ≤ {L(UC)} * {L(EC)} := mul_le_mul r1 hE1 hE0 (by norm_num)
  have iE : I * E ≤ {L(IC)} * {L(EC)} := mul_le_mul hI1 hE1 hE0 (by norm_num)
  have p1 := mul_nonneg hU0 hI0; have p2 := mul_nonneg hU0 hU0
  have p3 := mul_nonneg hU0 hV2; have p4 := mul_nonneg hU0 hE0; have p5 := mul_nonneg hI0 hE0
  refine ⟨bound_div _ (-(Us n p)) ({L(UC)} - Us n p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-p) ({L(IC)} - p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-(Es p)) ({L(EC)} - Es p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-{L(VC)}) ({L(VC)}) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith)⟩
""")
cu,ci,ce,cv=[L(x) for x in Cap]
Lip=f"2 * {L(BF[0])} + 2 * {L(BF[1])} + 2 * {L(BF[2])} + 2 * {L(BF[3])}"
o.append(f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem main (n : ℝ) (ha : {L(a)} ≤ n) (hb : n ≤ {L(b)}) :
    ∃ Us' Is Es' Vs' : ℝ, IsPosEquilibrium n Us' Is Es' Vs' ∧
      ∀ U I E V : ℝ → ℝ, IsSolution n U I E V →
        0 < U 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ V 0 →
        Tendsto U atTop (𝓝 Us') ∧ Tendsto I atTop (𝓝 Is) ∧
        Tendsto E atTop (𝓝 Es') ∧ Tendsto V atTop (𝓝 Vs') := by
  obtain ⟨p, hp1, hp2, hh⟩ := exists_root n ha hb
  refine ⟨Us n p, p, Es p, Vs n p, equil n p ha hb hp1 hp2 hh, ?_⟩
  intro U I E V hsol hU0 hI0 hE0 hV0
  have eq := equil n p ha hb hp1 hp2 hh
  have Uspos : 0 < Us n p := eq.1
  have hU := fun t ht => (hsol t ht).1
  have hI := fun t ht => (hsol t ht).2.1
  have hE := fun t ht => (hsol t ht).2.2.1
  have hV := fun t ht => (hsol t ht).2.2.2
  have cU : ContinuousOn U (Ici 0) := fun t ht => (hU t ht).continuousWithinAt
  have cI : ContinuousOn I (Ici 0) := fun t ht => (hI t ht).continuousWithinAt
  have cE : ContinuousOn E (Ici 0) := fun t ht => (hE t ht).continuousWithinAt
  have cV : ContinuousOn V (Ici 0) := fun t ht => (hV t ht).continuousWithinAt
  have Upos : ∀ t, 0 ≤ t → 0 < U t :=
    pos_of_linear_ode U (fun t => 1 - I t - U t - V t - E t)
      (((continuousOn_const.sub cI).sub cU).sub cV |>.sub cE)
      (fun t ht => (hU t ht).congr_deriv (by ring)) hU0
  have nn := Aux.IEV_nonneg γ δI c δE α δV n (by norm_num [γ]) (by norm_num [δI]) (by norm_num [c])
    (by norm_num [δE]) (by norm_num [α]) (by norm_num [δV]) (by linarith) U I E V hI hE hV cU
    (fun t ht => (Upos t ht).le) hI0 hE0 hV0
  obtain ⟨T, hT, hR⟩ := region n ha hb U I E V hsol (fun t ht => (Upos t ht).le) (fun t ht => (nn t ht).1)
    (fun t ht => (nn t ht).2.1) (fun t ht => (nn t ht).2.2)
  set su : ℝ → ℝ := fun t => (U t - Us n p) / {cu} with hsu
  set si : ℝ → ℝ := fun t => (I t - p) / {ci} with hsi
  set se : ℝ → ℝ := fun t => (E t - Es p) / {ce} with hse
  set sv : ℝ → ℝ := fun t => (V t - Vs n p) / {cv} with hsv
  have dsu := fun t ht => ((hU t ht).sub_const (Us n p)).div_const {cu}
  have dsi := fun t ht => ((hI t ht).sub_const p).div_const {ci}
  have dse := fun t ht => ((hE t ht).sub_const (Es p)).div_const {ce}
  have dsv := fun t ht => ((hV t ht).sub_const (Vs n p)).div_const {cv}
  have keyT : ∀ t, T ≤ t → tau * Ys (su t) (si t) (se t) (sv t) ≤ -Wd n p (su t) (si t) (se t) (sv t) := by
    intro t ht
    have t0 : 0 ≤ t := le_trans hT ht
    obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t ht
    exact key_x n p (U t) (I t) (E t) (V t) ha hb hp1 hp2 hh (Upos t t0).le (nn t t0).1 (nn t t0).2.1
      h1 h2 h3 hI' h4 h5 h6 (h7 1 (by simp)) (h7 3 (by simp)) (h7 10 (by simp)) (h7 30 (by simp))
      (h7 100 (by simp)) (h7 300 (by simp)) (h7 1000 (by simp)) (h7 3000 (by simp))
  set w : ℝ → ℝ := fun t => (U t - Us n p - Us n p * Real.log (U t / Us n p)) +
    (P (su t) (si t) (se t) (sv t) + {L(CB)}) with hw
  have dw : ∀ t, 0 ≤ t → HasDerivWithinAt w (Wd n p (su t) (si t) (se t) (sv t)) (Ici 0) t := by
    intro t ht
    have h1 := Aux.vol_hasDeriv (hU t ht) (Upos t ht) Uspos
    have h2 := (P_hasDeriv (dsu t ht) (dsi t ht) (dse t ht) (dsv t ht)).add_const {L(CB)}
    refine (h1.add h2).congr_deriv ?_
    have hne : U t ≠ 0 := (Upos t ht).ne'
    simp only [hsu, hsi, hse, hsv, Wd, Us, Es, Vs, γ, δI, c, δE, α, δV]
    field_simp
    ring
  have hwc : ContinuousOn w (Ici T) := fun t ht =>
    ((dw t (le_trans hT ht)).continuousWithinAt).mono (Ici_subset_Ici.mpr hT)
  have hwd : ∀ t, T ≤ t → HasDerivWithinAt w (Wd n p (su t) (si t) (se t) (sv t)) (Ici t) t :=
    fun t ht => (dw t (le_trans hT ht)).mono (Ici_subset_Ici.mpr (le_trans hT ht))
  set g : ℝ → ℝ := fun t => Ys (su t) (si t) (se t) (sv t) with hg
  have hdec : ∀ t, T ≤ t → Wd n p (su t) (si t) (se t) (sv t) ≤ -tau * g t :=
    fun t ht => by have := keyT t ht; simp only [hg]; linarith
  have hg0 : ∀ t, T ≤ t → 0 ≤ g t := fun t _ => by simp only [hg, Ys]; positivity
  have hlb : ∀ t, T ≤ t → 0 ≤ w t := fun t ht => by
    have t0 : 0 ≤ t := le_trans hT ht
    obtain ⟨h1, h2, h3, hI', h4, -, -, -⟩ := hR t ht
    obtain ⟨b1, b2, b3, b4, -, -, -, -⟩ := bounds_at n p (U t) (I t) (E t) (V t) ha hb hp1 hp2
      (Upos t t0).le (nn t t0).1 (nn t t0).2.1 h1 h2 h3 hI' h4
    have := Aux.vol_nonneg (Upos t t0) Uspos
    have := P_lb (su t) (si t) (se t) (sv t) b1 b2 b3 b4
    simp only [hw]; linarith
  set FU : ℝ → ℝ := fun t => (U t * (1 - I t - U t) - U t * V t - U t * E t) / {cu} with hFU
  set FI : ℝ → ℝ := fun t => (U t * V t - γ * I t * E t - δI * I t) / {ci} with hFI
  set FE : ℝ → ℝ := fun t => (c * I t - δE * E t) / {ce} with hFE
  set FV : ℝ → ℝ := fun t => (n + α * δI * I t - δV * V t) / {cv} with hFV
  have hLip := Aux.lip_of_deriv_bound (g := g) (T := T)
      (g' := fun t => (FU t * su t + su t * FU t) + (FI t * si t + si t * FI t) +
        (FE t * se t + se t * FE t) + (FV t * sv t + sv t * FV t))
      (L := {Lip})
      (fun t ht => Ys_hasDeriv ((dsu t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsi t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dse t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsv t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT)))
      (fun t ht => by
        have t0 : 0 ≤ t := le_trans hT ht
        obtain ⟨h1, h2, h3, hI', h4, -, -, -⟩ := hR t ht
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bounds_at n p (U t) (I t) (E t) (V t) ha hb hp1 hp2
          (Upos t t0).le (nn t t0).1 (nn t t0).2.1 h1 h2 h3 hI' h4
        have a1 := abs_term 1 (su t) (FU t) {L(BF[0])} (by norm_num) b1 b5
        have a2 := abs_term 1 (si t) (FI t) {L(BF[1])} (by norm_num) b2 b6
        have a3 := abs_term 1 (se t) (FE t) {L(BF[2])} (by norm_num) b3 b7
        have a4 := abs_term 1 (sv t) (FV t) {L(BF[3])} (by norm_num) b4 b8
        simp only [one_mul] at a1 a2 a3 a4
        have s1 := abs_add_le ((FU t * su t + su t * FU t) + (FI t * si t + si t * FI t) +
          (FE t * se t + se t * FE t)) (FV t * sv t + sv t * FV t)
        have s2 := abs_add_le ((FU t * su t + su t * FU t) + (FI t * si t + si t * FI t))
          (FE t * se t + se t * FE t)
        have s3 := abs_add_le (FU t * su t + su t * FU t) (FI t * si t + si t * FI t)
        show |_| ≤ _
        linarith)
  have hgT := Aux.tendsto_zero_of_lyap (w := w) (g := g) (κ := tau)
    (by simp only [tau]; norm_num) (by norm_num) hwc hwd hdec hg0 hlb hLip
  have tsu : Tendsto su atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (si t), sq_nonneg (se t), sq_nonneg (sv t)]) hgT
  have tsi : Tendsto si atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (su t), sq_nonneg (se t), sq_nonneg (sv t)]) hgT
  have tse : Tendsto se atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (si t), sq_nonneg (su t), sq_nonneg (sv t)]) hgT
  have tsv : Tendsto sv atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (si t), sq_nonneg (se t), sq_nonneg (su t)]) hgT
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (tendsto_const_nhds (x := Us n p)).add (tsu.const_mul {cu})
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsu]; field_simp; ring
  · have := (tendsto_const_nhds (x := p)).add (tsi.const_mul {ci})
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsi]; field_simp; ring
  · have := (tendsto_const_nhds (x := Es p)).add (tse.const_mul {ce})
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hse]; field_simp; ring
  · have := (tendsto_const_nhds (x := Vs n p)).add (tsv.const_mul {cv})
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsv]; field_simp; ring

end M{tag}

end

end {NS}
""")
txt="\n".join(o); open('../lean/M%s.lean'%tag,'w').write(txt); print('M'+tag,'chars',len(txt))
