import NHQF
import Mathlib.Algebra.Polynomial.Roots

/-! Point-value certificate for identities between `MP`s.
    Each Z[t]-coefficient is shadowed by `(value at an integer point x, upper bound on its length)`.
    The shadow numbers are small (no Kronecker packing), so each kernel check is cheap in memory.
    If, at every point `x = 0, 1, …, L-1`, every collected shadow is `0` with length bound `≤ L`,
    then every collected polynomial coefficient vanishes identically (a nonzero polynomial with
    at most `L` coefficients has fewer than `L` roots). -/

namespace NHPoly

/-! lengths -/
theorem len_add : ∀ p q : Poly, (add p q).length ≤ max p.length q.length
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by
      simp only [add, List.length_cons]
      have := len_add p q; omega

theorem len_smul (c : Int) : ∀ p : Poly, (smul c p).length = p.length
  | [] => rfl
  | a :: p => by simp only [smul, List.length_cons, len_smul c p]

theorem len_mul : ∀ p q : Poly, (mul p q).length ≤ p.length + q.length
  | [], q => by simp [mul]
  | a :: p, q => by
      simp only [mul, List.length_cons]
      have h1 := len_add (smul a q) (0 :: mul p q)
      have h2 := len_mul p q
      simp only [len_smul, List.length_cons] at h1
      omega

theorem len_neg (p : Poly) : (neg p).length = p.length := len_smul _ p

/-! root counting: a polynomial with at most `L` coefficients vanishing at `0, …, L-1` is zero -/
open Polynomial in
noncomputable def toP : Poly → ℤ[X]
  | [] => 0
  | a :: p => C a + X * toP p

open Polynomial in
theorem eval_toP (x : ℤ) : ∀ p : Poly, (toP p).eval x = eval x p
  | [] => by simp [toP]
  | a :: p => by simp [toP, eval_toP x p]

open Polynomial in
theorem natDegree_toP : ∀ p : Poly, (toP p).natDegree + 1 ≤ max p.length 1
  | [] => by simp [toP]
  | [a] => by simp [toP]
  | a :: b :: p => by
      have ih := natDegree_toP (b :: p)
      have h1 := natDegree_add_le (C a) (X * toP (b :: p))
      have h2 : (X * toP (b :: p)).natDegree ≤ (X : ℤ[X]).natDegree + (toP (b :: p)).natDegree := natDegree_mul_le
      have h3 : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
      simp only [natDegree_C] at h1
      simp only [List.length_cons] at ih ⊢
      rw [show toP (a :: b :: p) = C a + X * toP (b :: p) from rfl]
      omega

open Polynomial in
theorem allZero_of_toP : ∀ p : Poly, toP p = 0 → allZero p = true
  | [] => fun _ => rfl
  | a :: p => fun h => by
      simp only [toP] at h
      have h0 := congrArg (fun q => q.coeff 0) h
      simp only [coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero, coeff_zero] at h0
      have hX : X * toP p = 0 := by rw [h0, map_zero, zero_add] at h; exact h
      have hp : toP p = 0 := (mul_eq_zero.mp hX).resolve_left X_ne_zero
      simp only [allZero, Bool.and_eq_true, beq_iff_eq]
      exact ⟨h0, allZero_of_toP p hp⟩

open Polynomial in
theorem allZero_of_points (L : Nat) (p : Poly) (hL : p.length ≤ L)
    (h : ∀ i : Nat, i < L → eval ((i : Int)) p = 0) : allZero p = true := by
  rcases Nat.eq_zero_or_pos L with hL0 | hLpos
  · subst hL0
    have : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; rfl
  apply allZero_of_toP
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ ((Finset.range L).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩)
  · intro i hi
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    rw [eval_toP]; exact h j hj
  · rw [Finset.card_map, Finset.card_range]
    have := natDegree_toP p
    omega

/-! value shadows: a signed value is a pair of naturals (pos, neg), so the kernel only does GMP `Nat` arithmetic -/
abbrev V := (Nat × Nat) × Nat
def vadd (x y : V) : V := ((Nat.add x.1.1 y.1.1, Nat.add x.1.2 y.1.2), max x.2 y.2)
def vmul (x y : V) : V := ((Nat.add (Nat.mul x.1.1 y.1.1) (Nat.mul x.1.2 y.1.2), Nat.add (Nat.mul x.1.1 y.1.2) (Nat.mul x.1.2 y.1.1)), x.2 + y.2)
def vsmulN (c : Nat) (x : V) : V := ((Nat.mul c x.1.1, Nat.mul c x.1.2), x.2)
def vneg (x : V) : V := ((x.1.2, x.1.1), x.2)

def Rv (x : Int) (k : V) (p : Poly) : Prop := eval x p = (k.1.1 : Int) - (k.1.2 : Int) ∧ p.length ≤ k.2

theorem Rv_add {x k1 k2 p1 p2} (h1 : Rv x k1 p1) (h2 : Rv x k2 p2) : Rv x (vadd k1 k2) (add p1 p2) := by
  refine ⟨by simp only [eval_add, h1.1, h2.1, vadd, Nat.add_eq]; push_cast; ring, ?_⟩
  have := len_add p1 p2; simp only [vadd]; have := h1.2; have := h2.2; omega
theorem Rv_mul {x k1 k2 p1 p2} (h1 : Rv x k1 p1) (h2 : Rv x k2 p2) : Rv x (vmul k1 k2) (mul p1 p2) := by
  refine ⟨by simp only [eval_mul, h1.1, h2.1, vmul, Nat.add_eq, Nat.mul_eq]; push_cast; ring, ?_⟩
  have := len_mul p1 p2; simp only [vmul]; have := h1.2; have := h2.2; omega
theorem Rv_smulN {x k p} (c : Nat) (h : Rv x k p) : Rv x (vsmulN c k) (smul (c : Int) p) := by
  refine ⟨by simp only [eval_smul, h.1, vsmulN, Nat.mul_eq]; push_cast; ring, ?_⟩
  rw [len_smul]; exact h.2
theorem Rv_neg {x k p} (h : Rv x k p) : Rv x (vneg k) (neg p) := by
  refine ⟨by simp only [eval_neg, h.1, vneg]; ring, ?_⟩
  rw [len_neg]; exact h.2

abbrev MV := List (Ex × V)

def RVM (x : Int) : MV → MP → Prop
  | [], [] => True
  | (e, k) :: K', (f, p) :: P => e = f ∧ Rv x k p ∧ RVM x K' P
  | _, _ => False

def vscale (e : Ex) (c : V) : MV → MV
  | [] => []
  | (f, d) :: Q => (e.add f, vmul c d) :: vscale e c Q
def vapp : MV → MV → MV
  | [], Q => Q
  | x :: P, Q => x :: vapp P Q
def vmulM : MV → MV → MV
  | [], _ => []
  | (e, c) :: P, Q => vapp (vscale e c Q) (vmulM P Q)
def vinsert (e : Ex) (c : V) : MV → MV
  | [] => [(e, c)]
  | (f, d) :: P => if exB e f then (f, vadd c d) :: P else (f, d) :: vinsert e c P
def vcollect : MV → MV
  | [] => []
  | (e, c) :: P => vinsert e c (vcollect P)
def vd0 : MV → MV
  | [] => []
  | (e, c) :: P => (⟨e.a - 1, e.b, e.c, e.d⟩, vsmulN e.a c) :: vd0 P
def vd1 : MV → MV
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b - 1, e.c, e.d⟩, vsmulN e.b c) :: vd1 P
def vd2 : MV → MV
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b, e.c - 1, e.d⟩, vsmulN e.c c) :: vd2 P
def vd3 : MV → MV
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b, e.c, e.d - 1⟩, vsmulN e.d c) :: vd3 P
def vlie (P F0 F1 F2 F3 : MV) : MV :=
  vapp (vmulM (vd0 P) F0) (vapp (vmulM (vd1 P) F1) (vapp (vmulM (vd2 P) F2) (vmulM (vd3 P) F3)))
def vallZero (L : Nat) : MV → Bool
  | [] => true
  | (_, c) :: P => (Nat.beq c.1.1 c.1.2 && decide (c.2 ≤ L)) && vallZero L P

/-- Nat Horner evaluation (kernel: GMP only). -/
def evalN (x : Nat) : List Nat → Nat
  | [] => 0
  | a :: p => Nat.add a (Nat.mul x (evalN x p))
/-- data polynomials are stored as (positive parts, negative parts) -/
abbrev PN := List Nat × List Nat
def negL : List Nat → Poly
  | [] => []
  | b :: q => (-(b : Int)) :: negL q
/-- structural in the first list, so that the kernel can reduce it. -/
def ofPN' : List Nat → List Nat → Poly
  | [], q => negL q
  | a :: p, [] => (a : Int) :: ofPN' p []
  | a :: p, b :: q => ((a : Int) - (b : Int)) :: ofPN' p q
def ofPN (d : PN) : Poly := ofPN' d.1 d.2
theorem eval_negL (x : Nat) : ∀ q : List Nat, eval (x : Int) (negL q) = - (evalN x q : Int)
  | [] => by simp [negL, eval, evalN]
  | b :: q => by simp only [negL, eval, evalN, Nat.add_eq, Nat.mul_eq, eval_negL x q]; push_cast; ring
theorem len_negL : ∀ q : List Nat, (negL q).length = q.length
  | [] => rfl
  | b :: q => by simp only [negL, List.length_cons, len_negL q]
theorem eval_ofPN' (x : Nat) : ∀ p q : List Nat, eval (x : Int) (ofPN' p q) = (evalN x p : Int) - (evalN x q : Int)
  | [], q => by simp only [ofPN', eval_negL, evalN]; push_cast; ring
  | a :: p, [] => by simp only [ofPN', eval, evalN, Nat.add_eq, Nat.mul_eq, eval_ofPN' x p []]; push_cast; ring
  | a :: p, b :: q => by simp only [ofPN', eval, evalN, Nat.add_eq, Nat.mul_eq, eval_ofPN' x p q]; push_cast; ring
theorem len_ofPN' : ∀ p q : List Nat, (ofPN' p q).length ≤ max p.length q.length
  | [], q => by simp only [ofPN', len_negL, List.length_nil]; omega
  | a :: p, [] => by simp only [ofPN', List.length_cons]; have := len_ofPN' p []; simp at this ⊢; omega
  | a :: p, b :: q => by simp only [ofPN', List.length_cons]; have := len_ofPN' p q; omega
def vOfP (x : Nat) (d : PN) : V := ((evalN x d.1, evalN x d.2), max d.1.length d.2.length)
abbrev MPN := List (Ex × PN)
def toMP : MPN → MP
  | [] => []
  | (e, d) :: P => (e, ofPN d) :: toMP P
def vOf (x : Nat) : MPN → MV
  | [] => []
  | (e, d) :: P => (e, vOfP x d) :: vOf x P

theorem Rv_vOfP (x : Nat) (d : PN) : Rv (x : Int) (vOfP x d) (ofPN d) := ⟨eval_ofPN' x d.1 d.2, len_ofPN' d.1 d.2⟩

theorem RVM_vOf (x : Nat) : ∀ P : MPN, RVM (x : Int) (vOf x P) (toMP P)
  | [] => trivial
  | (e, d) :: P => ⟨rfl, Rv_vOfP x d, RVM_vOf x P⟩

variable {x : Int}

theorem RVM_vscale (e : Ex) {c : V} {p : Poly} (hc : Rv x c p) : ∀ {K' : MV} {Q : MP}, RVM x K' Q → RVM x (vscale e c K') (mpscale e p Q)
  | [], [], _ => trivial
  | (f, d) :: K', (g, q) :: Q, h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1], Rv_mul hc h2, RVM_vscale e hc h3⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RVM_vapp : ∀ {K1 : MV} {P1 : MP} {K2 : MV} {P2 : MP}, RVM x K1 P1 → RVM x K2 P2 → RVM x (vapp K1 K2) (mpapp P1 P2)
  | [], [], _, _, _, h2 => h2
  | (e, k) :: K1, (f, p) :: P1, _, _, h1, h2 => ⟨h1.1, h1.2.1, RVM_vapp h1.2.2 h2⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem RVM_vmulM : ∀ {K1 : MV} {P1 : MP} {K2 : MV} {P2 : MP}, RVM x K1 P1 → RVM x K2 P2 → RVM x (vmulM K1 K2) (mpmul P1 P2)
  | [], [], _, _, _, _ => trivial
  | (e, k) :: K1, (f, p) :: P1, _, _, h1, h2 => by
      obtain ⟨he, hk, hr⟩ := h1
      subst he
      exact RVM_vapp (RVM_vscale e hk h2) (RVM_vmulM hr h2)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem RVM_vinsert (e : Ex) {c : V} {p : Poly} (hc : Rv x c p) : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vinsert e c K1) (insertT e p P1)
  | [], [], _ => ⟨rfl, hc, trivial⟩
  | (f, d) :: K1, (g, q) :: P1, h => by
      obtain ⟨hfg, hd, hr⟩ := h
      subst hfg
      by_cases hef : exB e f = true
      · simp only [vinsert, insertT, hef, if_true]; exact ⟨rfl, Rv_add hc hd, hr⟩
      · simp only [vinsert, insertT, hef, if_false, Bool.false_eq_true]; exact ⟨rfl, hd, RVM_vinsert e hc hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RVM_vcollect : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vcollect K1) (collect P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h
      subst he
      exact RVM_vinsert e hk (RVM_vcollect hr)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RVM_vd0 : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vd0 K1) (d0 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, Rv_smulN _ hk, RVM_vd0 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem RVM_vd1 : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vd1 K1) (d1 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, Rv_smulN _ hk, RVM_vd1 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem RVM_vd2 : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vd2 K1) (d2 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, Rv_smulN _ hk, RVM_vd2 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem RVM_vd3 : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vd3 K1) (d3 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, Rv_smulN _ hk, RVM_vd3 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RVM_vlie {KP KF0 KF1 KF2 KF3 : MV} {P F0 F1 F2 F3 : MP} (h : RVM x KP P) (h0 : RVM x KF0 F0)
    (h1 : RVM x KF1 F1) (h2 : RVM x KF2 F2) (h3 : RVM x KF3 F3) : RVM x (vlie KP KF0 KF1 KF2 KF3) (lie P F0 F1 F2 F3) :=
  RVM_vapp (RVM_vmulM (RVM_vd0 h) h0) (RVM_vapp (RVM_vmulM (RVM_vd1 h) h1)
    (RVM_vapp (RVM_vmulM (RVM_vd2 h) h2) (RVM_vmulM (RVM_vd3 h) h3)))

/-! quadratic forms -/
def vrowqf (bi : MV) : List V → List MV → MV
  | g :: r, b :: bs => vapp (vmulM (vscale e0 g bi) b) (vrowqf bi r bs)
  | _, _ => []
def vqf : List (List V) → List MV → List MV → MV
  | row :: G, bi :: bis, bs => vapp (vrowqf bi row bs) (vqf G bis bs)
  | _, _, _ => []

def RVL (x : Int) : List V → List Poly → Prop
  | [], [] => True
  | k :: ks, p :: ps => Rv x k p ∧ RVL x ks ps
  | _, _ => False
def RVLL (x : Int) : List (List V) → List (List Poly) → Prop
  | [], [] => True
  | k :: ks, p :: ps => RVL x k p ∧ RVLL x ks ps
  | _, _ => False
def RVLM (x : Int) : List MV → List MP → Prop
  | [], [] => True
  | k :: ks, p :: ps => RVM x k p ∧ RVLM x ks ps
  | _, _ => False

def toL : List PN → List Poly
  | [] => []
  | d :: l => ofPN d :: toL l
def toLL : List (List PN) → List (List Poly)
  | [] => []
  | r :: l => toL r :: toLL l
def toLM : List MPN → List MP
  | [] => []
  | P :: l => toMP P :: toLM l
def vOfL (x : Nat) : List PN → List V
  | [] => []
  | d :: l => vOfP x d :: vOfL x l
def vOfLL (x : Nat) : List (List PN) → List (List V)
  | [] => []
  | r :: l => vOfL x r :: vOfLL x l
def vOfLM (x : Nat) : List MPN → List MV
  | [] => []
  | P :: l => vOf x P :: vOfLM x l

theorem RVL_vOfL (x : Nat) : ∀ l : List PN, RVL (x : Int) (vOfL x l) (toL l)
  | [] => trivial
  | p :: l => ⟨Rv_vOfP x p, RVL_vOfL x l⟩
theorem RVLL_vOfLL (x : Nat) : ∀ l : List (List PN), RVLL (x : Int) (vOfLL x l) (toLL l)
  | [] => trivial
  | p :: l => ⟨RVL_vOfL x p, RVLL_vOfLL x l⟩
theorem RVLM_vOfLM (x : Nat) : ∀ l : List MPN, RVLM (x : Int) (vOfLM x l) (toLM l)
  | [] => trivial
  | p :: l => ⟨RVM_vOf x p, RVLM_vOfLM x l⟩

theorem RVM_vrowqf {kb : MV} {b : MP} (hb : RVM x kb b) : ∀ {kr : List V} {r : List Poly} {kbs : List MV} {bs : List MP},
    RVL x kr r → RVLM x kbs bs → RVM x (vrowqf kb kr kbs) (rowqf b r bs)
  | [], [], _, _, _, _ => by cases ‹List MV› <;> cases ‹List MP› <;> simp [vrowqf, rowqf, RVM]
  | k :: kr, p :: r, [], [], _, _ => trivial
  | k :: kr, p :: r, kb' :: kbs, b' :: bs, h1, h2 =>
      RVM_vapp (RVM_vmulM (RVM_vscale e0 h1.1 hb) h2.1) (RVM_vrowqf hb h1.2 h2.2)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem RVM_vqf {kbs : List MV} {bs : List MP} (hbs : RVLM x kbs bs) : ∀ {kG : List (List V)} {G : List (List Poly)}
    {kbi : List MV} {bi : List MP}, RVLL x kG G → RVLM x kbi bi → RVM x (vqf kG kbi kbs) (mpqf G bi bs)
  | [], [], _, _, _, _ => by cases ‹List MV› <;> cases ‹List MP› <;> simp [vqf, mpqf, RVM]
  | k :: kG, p :: G, [], [], _, _ => trivial
  | k :: kG, p :: G, kb :: kbi, b :: bi, h1, h2 =>
      RVM_vapp (RVM_vrowqf h2.1 h1.1 hbs) (RVM_vqf hbs h1.2 h2.2)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

/-! filters -/
def vfilt (d : Nat) : MV → MV
  | [] => []
  | (e, c) :: P => if exDeg e == d then (e, c) :: vfilt d P else vfilt d P
def vfiltN (d : Nat) : MV → MV
  | [] => []
  | (e, c) :: P => if exDeg e == d then vfiltN d P else (e, c) :: vfiltN d P

theorem RVM_vfilt (d : Nat) : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vfilt d K1) (mfilt d P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he
      by_cases hd : exDeg e == d
      · simp only [vfilt, mfilt, hd, if_true]; exact ⟨rfl, hk, RVM_vfilt d hr⟩
      · simp only [vfilt, mfilt, hd, if_false, Bool.false_eq_true]; exact RVM_vfilt d hr
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RVM_vfiltN (d : Nat) : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → RVM x (vfiltN d K1) (mfiltN d P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he
      by_cases hd : exDeg e == d
      · simp only [vfiltN, mfiltN, hd, if_true]; exact RVM_vfiltN d hr
      · simp only [vfiltN, mfiltN, hd, if_false, Bool.false_eq_true]; exact ⟨rfl, hk, RVM_vfiltN d hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-! per-point degree-chained check, and its meaning on the `MP` side -/
def vcheckDeg (L : Nat) : List Nat → MV → Bool
  | [], K => K.isEmpty
  | d :: ds, K => vallZero L (vcollect (vfilt d K)) && vcheckDeg L ds (vfiltN d K)

def ZeroAt (x : Int) (L : Nat) : MP → Prop
  | [] => True
  | (_, p) :: P => (eval x p = 0 ∧ p.length ≤ L) ∧ ZeroAt x L P

def mcheckAt (x : Int) (L : Nat) : List Nat → MP → Prop
  | [], P => P = []
  | d :: ds, P => ZeroAt x L (collect (mfilt d P)) ∧ mcheckAt x L ds (mfiltN d P)

theorem ZeroAt_of_vallZero {L : Nat} : ∀ {K1 : MV} {P1 : MP}, RVM x K1 P1 → vallZero L K1 = true → ZeroAt x L P1
  | [], [], _, _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h, hz => by
      obtain ⟨_, ⟨hv, hl⟩, hr⟩ := h
      simp only [vallZero, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
      obtain ⟨⟨hk0, hkb⟩, hrest⟩ := hz
      exact ⟨⟨by rw [hv, Nat.eq_of_beq_eq_true hk0, sub_self], by omega⟩, ZeroAt_of_vallZero hr hrest⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem mcheckAt_of_vcheckDeg {L : Nat} : ∀ (ds : List Nat) {K : MV} {P : MP}, RVM x K P →
    vcheckDeg L ds K = true → mcheckAt x L ds P
  | [], K, P, hR, h => by
      simp only [vcheckDeg, List.isEmpty_iff] at h
      subst h
      cases P with
      | nil => rfl
      | cons y P => exact hR.elim
  | d :: ds, K, P, hR, h => by
      simp only [vcheckDeg, Bool.and_eq_true] at h
      exact ⟨ZeroAt_of_vallZero (RVM_vcollect (RVM_vfilt d hR)) h.1,
        mcheckAt_of_vcheckDeg ds (RVM_vfiltN d hR) h.2⟩

theorem allZeroMP_of_ZeroAt (L : Nat) (hL : 0 < L) : ∀ P : MP, (∀ i : Nat, i < L → ZeroAt (i : Int) L P) → allZeroMP P = true
  | [], _ => rfl
  | (e, p) :: P, h => by
      simp only [allZeroMP, Bool.and_eq_true]
      exact ⟨allZero_of_points L p (h 0 hL).1.2 (fun i hi => (h i hi).1.1),
        allZeroMP_of_ZeroAt L hL P (fun i hi => (h i hi).2)⟩

theorem evalMP_zero_of_points {R' : Type*} [CommRing R'] (t s0 s1 s2 s3 : R') (L : Nat) (hL : 0 < L) :
    ∀ (ds : List Nat) (P : MP), (∀ i : Nat, i < L → mcheckAt (i : Int) L ds P) → evalMP t s0 s1 s2 s3 P = 0
  | [], P, h => by
      have := h 0 hL
      simp only [mcheckAt] at this
      subst this; rfl
  | d :: ds, P, h => by
      rw [evalMP_filt_split t s0 s1 s2 s3 d P, ← evalMP_collect t s0 s1 s2 s3 (mfilt d P),
        evalMP_of_allZeroMP t s0 s1 s2 s3 _ (allZeroMP_of_ZeroAt L hL _ (fun i hi => (h i hi).1)),
        evalMP_zero_of_points t s0 s1 s2 s3 L hL ds _ (fun i hi => (h i hi).2), add_zero]

/-! assembling `∀ i < L` from separately checked points -/
def AllLt (Q : Nat → Prop) : Nat → Prop
  | 0 => True
  | n + 1 => Q n ∧ AllLt Q n

theorem forall_of_AllLt {Q : Nat → Prop} : ∀ n : Nat, AllLt Q n → ∀ i, i < n → Q i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact forall_of_AllLt n h.2 i hlt
      · subst heq; exact h.1

end NHPoly
