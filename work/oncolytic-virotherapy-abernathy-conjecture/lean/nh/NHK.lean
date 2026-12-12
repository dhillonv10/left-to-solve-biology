import NHMP

/-! Kronecker-substitution certificate for identities between `MP`s.
    Each Z[t]-coefficient is shadowed by `(value at t = 2^B, upper bound on its l1-norm)`.
    The shadow operations use only a few big-integer products (GMP in the kernel); if every collected
    shadow value is `0` and its bound is `< 2^B / 2`, then the polynomial coefficient is identically zero. -/

namespace NHPoly

def l1 : Poly → Nat
  | [] => 0
  | a :: p => a.natAbs + l1 p

theorem l1_add : ∀ p q : Poly, l1 (add p q) ≤ l1 p + l1 q
  | [], q => by simp [add, l1]
  | a :: p, [] => by simp [add, l1]
  | a :: p, b :: q => by
      simp only [add, l1]
      have := l1_add p q; have := Int.natAbs_add_le a b; omega

theorem l1_smul (c : Int) : ∀ p : Poly, l1 (smul c p) = c.natAbs * l1 p
  | [] => by simp [smul, l1]
  | a :: p => by simp only [smul, l1, l1_smul c p, Int.natAbs_mul]; ring

theorem l1_mul : ∀ p q : Poly, l1 (mul p q) ≤ l1 p * l1 q
  | [], q => by simp [mul, l1]
  | a :: p, q => by
      simp only [mul, l1]
      have h1 := l1_add (smul a q) (0 :: mul p q)
      have h2 := l1_mul p q
      simp only [l1, l1_smul, Int.natAbs_zero, zero_add] at h1
      calc l1 (add (smul a q) (0 :: mul p q)) ≤ a.natAbs * l1 q + l1 (mul p q) := h1
        _ ≤ a.natAbs * l1 q + l1 p * l1 q := by omega
        _ = (a.natAbs + l1 p) * l1 q := by ring

theorem l1_neg (p : Poly) : l1 (neg p) = l1 p := by simp [neg, l1_smul]

/-- Kronecker: small l1-norm and a zero at `2^B` force the polynomial to vanish. -/
theorem allZero_of_kron (B : Nat) : ∀ p : Poly, 2 * l1 p < 2 ^ B → eval ((2:Int) ^ B) p = 0 → allZero p = true
  | [], _, _ => rfl
  | a :: p, hb, he => by
      simp only [l1] at hb
      simp only [eval_cons, Int.cast_id] at he
      have hX : (0:Int) < 2 ^ B := by positivity
      have key : eval ((2:Int) ^ B) p = 0 := by
        by_contra hne
        have h1 : a = -(2 ^ B * eval ((2:Int) ^ B) p) := by linarith
        have h2 : (2:Int) ^ B ≤ |2 ^ B * eval ((2:Int) ^ B) p| := by
          rw [abs_mul, abs_of_pos hX]
          have : (1:Int) ≤ |eval ((2:Int) ^ B) p| := Int.one_le_abs hne
          nlinarith
        have h3 : |a| = |2 ^ B * eval ((2:Int) ^ B) p| := by rw [h1, abs_neg]
        have h4 : ((2 * (a.natAbs + l1 p) : Nat) : Int) < ((2 ^ B : Nat) : Int) := by exact_mod_cast hb
        push_cast at h4
        have : (0:Int) ≤ (l1 p : Int) := by positivity
        linarith
      have ha : a = 0 := by rw [key] at he; linarith
      simp only [allZero, Bool.and_eq_true, beq_iff_eq]
      exact ⟨ha, allZero_of_kron B p (by omega) key⟩

/-! shadows -/
abbrev K := Int × Nat
def kadd (x y : K) : K := (x.1 + y.1, x.2 + y.2)
def kmul (x y : K) : K := (x.1 * y.1, x.2 * y.2)
def ksmul (c : Int) (x : K) : K := (c * x.1, c.natAbs * x.2)
def kneg (x : K) : K := (-x.1, x.2)

def R (B : Nat) (k : K) (p : Poly) : Prop := eval ((2:Int) ^ B) p = k.1 ∧ l1 p ≤ k.2

theorem R_add {B k1 k2 p1 p2} (h1 : R B k1 p1) (h2 : R B k2 p2) : R B (kadd k1 k2) (add p1 p2) := by
  refine ⟨by simp [eval_add, h1.1, h2.1, kadd], ?_⟩
  have := l1_add p1 p2; simp only [kadd]; have := h1.2; have := h2.2; omega
theorem R_mul {B k1 k2 p1 p2} (h1 : R B k1 p1) (h2 : R B k2 p2) : R B (kmul k1 k2) (mul p1 p2) := by
  refine ⟨by simp [eval_mul, h1.1, h2.1, kmul], ?_⟩
  exact (l1_mul p1 p2).trans (Nat.mul_le_mul h1.2 h2.2)
theorem R_smul {B k p} (c : Int) (h : R B k p) : R B (ksmul c k) (smul c p) := by
  refine ⟨by simp [eval_smul, h.1, ksmul], ?_⟩
  rw [l1_smul]; exact Nat.mul_le_mul_left _ h.2
theorem R_neg {B k p} (h : R B k p) : R B (kneg k) (neg p) := by
  refine ⟨by simp [eval_neg, h.1, kneg], ?_⟩
  rw [l1_neg]; exact h.2

abbrev MK := List (Ex × K)

def RM (B : Nat) : MK → MP → Prop
  | [], [] => True
  | (e, k) :: K', (f, p) :: P => e = f ∧ R B k p ∧ RM B K' P
  | _, _ => False

def kscale (e : Ex) (c : K) : MK → MK
  | [] => []
  | (f, d) :: Q => (e.add f, kmul c d) :: kscale e c Q
def kapp : MK → MK → MK
  | [], Q => Q
  | x :: P, Q => x :: kapp P Q
def kmulM : MK → MK → MK
  | [], _ => []
  | (e, c) :: P, Q => kapp (kscale e c Q) (kmulM P Q)
def knegM : MK → MK
  | [] => []
  | (e, c) :: P => (e, kneg c) :: knegM P
def kinsert (e : Ex) (c : K) : MK → MK
  | [] => [(e, c)]
  | (f, d) :: P => if exB e f then (f, kadd c d) :: P else (f, d) :: kinsert e c P
def kcollect : MK → MK
  | [] => []
  | (e, c) :: P => kinsert e c (kcollect P)
def kd0 : MK → MK
  | [] => []
  | (e, c) :: P => (⟨e.a - 1, e.b, e.c, e.d⟩, ksmul (e.a : Int) c) :: kd0 P
def kd1 : MK → MK
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b - 1, e.c, e.d⟩, ksmul (e.b : Int) c) :: kd1 P
def kd2 : MK → MK
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b, e.c - 1, e.d⟩, ksmul (e.c : Int) c) :: kd2 P
def kd3 : MK → MK
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b, e.c, e.d - 1⟩, ksmul (e.d : Int) c) :: kd3 P
def klie (P F0 F1 F2 F3 : MK) : MK :=
  kapp (kmulM (kd0 P) F0) (kapp (kmulM (kd1 P) F1) (kapp (kmulM (kd2 P) F2) (kmulM (kd3 P) F3)))
def kallZero (B : Nat) : MK → Bool
  | [] => true
  | (_, c) :: P => (c.1 == 0 && decide (2 * c.2 < 2 ^ B)) && kallZero B P

/-- shadow of a concrete `MP` -/
def kOf (B : Nat) : MP → MK
  | [] => []
  | (e, p) :: P => (e, (eval ((2:Int) ^ B) p, l1 p)) :: kOf B P

variable {B : Nat}

theorem RM_kOf : ∀ P : MP, RM B (kOf B P) P
  | [] => trivial
  | (e, p) :: P => ⟨rfl, ⟨rfl, le_rfl⟩, RM_kOf P⟩

theorem RM_kscale (e : Ex) {c : K} {p : Poly} (hc : R B c p) : ∀ {K' : MK} {Q : MP}, RM B K' Q → RM B (kscale e c K') (mpscale e p Q)
  | [], [], _ => trivial
  | (f, d) :: K', (g, q) :: Q, h => by
      obtain ⟨h1, h2, h3⟩ := h
      exact ⟨by rw [h1], R_mul hc h2, RM_kscale e hc h3⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RM_kapp : ∀ {K1 : MK} {P1 : MP} {K2 : MK} {P2 : MP}, RM B K1 P1 → RM B K2 P2 → RM B (kapp K1 K2) (mpapp P1 P2)
  | [], [], _, _, _, h2 => h2
  | (e, k) :: K1, (f, p) :: P1, _, _, h1, h2 => ⟨h1.1, h1.2.1, RM_kapp h1.2.2 h2⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem RM_kmulM : ∀ {K1 : MK} {P1 : MP} {K2 : MK} {P2 : MP}, RM B K1 P1 → RM B K2 P2 → RM B (kmulM K1 K2) (mpmul P1 P2)
  | [], [], _, _, _, _ => trivial
  | (e, k) :: K1, (f, p) :: P1, _, _, h1, h2 => by
      obtain ⟨he, hk, hr⟩ := h1
      subst he
      exact RM_kapp (RM_kscale e hk h2) (RM_kmulM hr h2)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem RM_knegM : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (knegM K1) (mpneg P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => ⟨h.1, R_neg h.2.1, RM_knegM h.2.2⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RM_kinsert (e : Ex) {c : K} {p : Poly} (hc : R B c p) : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kinsert e c K1) (insertT e p P1)
  | [], [], _ => ⟨rfl, hc, trivial⟩
  | (f, d) :: K1, (g, q) :: P1, h => by
      obtain ⟨hfg, hd, hr⟩ := h
      subst hfg
      by_cases hef : exB e f = true
      · simp only [kinsert, insertT, hef, if_true]; exact ⟨rfl, R_add hc hd, hr⟩
      · simp only [kinsert, insertT, hef, if_false, Bool.false_eq_true]; exact ⟨rfl, hd, RM_kinsert e hc hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RM_kcollect : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kcollect K1) (collect P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h
      subst he
      exact RM_kinsert e hk (RM_kcollect hr)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RM_kd0 : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kd0 K1) (d0 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, R_smul _ hk, RM_kd0 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem RM_kd1 : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kd1 K1) (d1 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, R_smul _ hk, RM_kd1 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem RM_kd2 : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kd2 K1) (d2 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, R_smul _ hk, RM_kd2 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
theorem RM_kd3 : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kd3 K1) (d3 P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he; exact ⟨rfl, R_smul _ hk, RM_kd3 hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RM_klie {KP KF0 KF1 KF2 KF3 : MK} {P F0 F1 F2 F3 : MP} (h : RM B KP P) (h0 : RM B KF0 F0)
    (h1 : RM B KF1 F1) (h2 : RM B KF2 F2) (h3 : RM B KF3 F3) : RM B (klie KP KF0 KF1 KF2 KF3) (lie P F0 F1 F2 F3) :=
  RM_kapp (RM_kmulM (RM_kd0 h) h0) (RM_kapp (RM_kmulM (RM_kd1 h) h1)
    (RM_kapp (RM_kmulM (RM_kd2 h) h2) (RM_kmulM (RM_kd3 h) h3)))

theorem allZeroMP_of_kallZero : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → kallZero B K1 = true → allZeroMP P1 = true
  | [], [], _, _ => rfl
  | (e, k) :: K1, (f, p) :: P1, h, hz => by
      obtain ⟨_, ⟨hv, hl⟩, hr⟩ := h
      simp only [kallZero, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
      obtain ⟨⟨hk0, hkb⟩, hrest⟩ := hz
      simp only [allZeroMP, Bool.and_eq_true]
      exact ⟨allZero_of_kron B p (by omega) (by rw [hv, hk0]), allZeroMP_of_kallZero hr hrest⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

/-- main reflection principle: check the shadow, conclude the real identity. -/
theorem evalMP_zero_of_kcheck {R' : Type*} [CommRing R'] (t s0 s1 s2 s3 : R') (P : MP) (KP : MK)
    (hR : RM B KP P) (h : kallZero B (kcollect KP) = true) : evalMP t s0 s1 s2 s3 P = 0 :=
  evalMP_zero_of_check t s0 s1 s2 s3 P (allZeroMP_of_kallZero (RM_kcollect hR) h)

end NHPoly

/-! ### splitting an identity check by total s-degree (keeps each kernel check small) -/
namespace NHPoly

def exDeg (e : Ex) : Nat := e.a + e.b + e.c + e.d

def mfilt (d : Nat) : MP → MP
  | [] => []
  | (e, c) :: P => if exDeg e == d then (e, c) :: mfilt d P else mfilt d P
def mfiltN (d : Nat) : MP → MP
  | [] => []
  | (e, c) :: P => if exDeg e == d then mfiltN d P else (e, c) :: mfiltN d P
def kfilt (d : Nat) : MK → MK
  | [] => []
  | (e, c) :: P => if exDeg e == d then (e, c) :: kfilt d P else kfilt d P
def kfiltN (d : Nat) : MK → MK
  | [] => []
  | (e, c) :: P => if exDeg e == d then kfiltN d P else (e, c) :: kfiltN d P

variable {B : Nat}

theorem RM_kfilt (d : Nat) : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kfilt d K1) (mfilt d P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he
      by_cases hd : exDeg e == d
      · simp only [kfilt, mfilt, hd, if_true]; exact ⟨rfl, hk, RM_kfilt d hr⟩
      · simp only [kfilt, mfilt, hd, if_false, Bool.false_eq_true]; exact RM_kfilt d hr
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem RM_kfiltN (d : Nat) : ∀ {K1 : MK} {P1 : MP}, RM B K1 P1 → RM B (kfiltN d K1) (mfiltN d P1)
  | [], [], _ => trivial
  | (e, k) :: K1, (f, p) :: P1, h => by
      obtain ⟨he, hk, hr⟩ := h; subst he
      by_cases hd : exDeg e == d
      · simp only [kfiltN, mfiltN, hd, if_true]; exact RM_kfiltN d hr
      · simp only [kfiltN, mfiltN, hd, if_false, Bool.false_eq_true]; exact ⟨rfl, hk, RM_kfiltN d hr⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

section
variable {R' : Type*} [CommRing R'] (t s0 s1 s2 s3 : R')
theorem evalMP_filt_split (d : Nat) : ∀ P : MP,
    evalMP t s0 s1 s2 s3 P = evalMP t s0 s1 s2 s3 (mfilt d P) + evalMP t s0 s1 s2 s3 (mfiltN d P)
  | [] => by simp [mfilt, mfiltN, evalMP]
  | (e, c) :: P => by
      have ih := evalMP_filt_split d P
      by_cases hd : exDeg e == d
      · simp only [mfilt, mfiltN, hd, if_true, evalMP]; rw [ih]; ring
      · simp only [mfilt, mfiltN, hd, if_false, Bool.false_eq_true, evalMP]; rw [ih]; ring
end

/-- chained per-degree check -/
def kcheckDeg (B : Nat) : List Nat → MK → Bool
  | [], K => K.isEmpty
  | d :: ds, K => kallZero B (kcollect (kfilt d K)) && kcheckDeg B ds (kfiltN d K)

theorem kcheckDeg_cons {d : Nat} {ds : List Nat} {K : MK} (h1 : kallZero B (kcollect (kfilt d K)) = true)
    (h2 : kcheckDeg B ds (kfiltN d K) = true) : kcheckDeg B (d :: ds) K = true := by
  simp only [kcheckDeg, h1, h2, Bool.and_self]

theorem kcheckDeg_nil {K : MK} (h : K.isEmpty = true) : kcheckDeg B [] K = true := h

theorem evalMP_zero_of_kcheckDeg {R' : Type*} [CommRing R'] (t s0 s1 s2 s3 : R') :
    ∀ (ds : List Nat) (P : MP) (K : MK), RM B K P → kcheckDeg B ds K = true → evalMP t s0 s1 s2 s3 P = 0
  | [], P, K, hR, h => by
      simp only [kcheckDeg, List.isEmpty_iff] at h
      subst h
      cases P with
      | nil => rfl
      | cons x P => exact hR.elim
  | d :: ds, P, K, hR, h => by
      simp only [kcheckDeg, Bool.and_eq_true] at h
      rw [evalMP_filt_split t s0 s1 s2 s3 d P,
        evalMP_zero_of_kcheck t s0 s1 s2 s3 _ _ (RM_kfilt d hR) h.1,
        evalMP_zero_of_kcheckDeg t s0 s1 s2 s3 ds _ _ (RM_kfiltN d hR) h.2, add_zero]

end NHPoly
