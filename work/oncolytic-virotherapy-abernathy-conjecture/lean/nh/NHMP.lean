import NHPoly
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! Sparse polynomials in s0..s3 with coefficients in Z[t] (dense `Poly`), for proof by reflection. -/

namespace NHPoly

structure Ex where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq

/-- fast key comparison (kernel-accelerated `Nat.beq`) -/
def exB (e f : Ex) : Bool := (e.a == f.a && e.b == f.b) && (e.c == f.c && e.d == f.d)

theorem exB_iff (e f : Ex) : exB e f = true ↔ e = f := by
  cases e; cases f; simp [exB, Ex.mk.injEq, and_assoc]

def Ex.add (e f : Ex) : Ex := ⟨e.a + f.a, e.b + f.b, e.c + f.c, e.d + f.d⟩

abbrev MP := List (Ex × Poly)

def mpscale (e : Ex) (c : Poly) : MP → MP
  | [] => []
  | (f, d) :: Q => (e.add f, mul c d) :: mpscale e c Q

def mpapp : MP → MP → MP
  | [], Q => Q
  | x :: P, Q => x :: mpapp P Q

def mpmul : MP → MP → MP
  | [], _ => []
  | (e, c) :: P, Q => mpapp (mpscale e c Q) (mpmul P Q)

def mpneg : MP → MP
  | [] => []
  | (e, c) :: P => (e, neg c) :: mpneg P

def insertT (e : Ex) (c : Poly) : MP → MP
  | [] => [(e, c)]
  | (f, d) :: P => if exB e f then (f, add c d) :: P else (f, d) :: insertT e c P

def collect : MP → MP
  | [] => []
  | (e, c) :: P => insertT e c (collect P)

def allZeroMP : MP → Bool
  | [] => true
  | (_, c) :: P => allZero c && allZeroMP P

def d0 : MP → MP
  | [] => []
  | (e, c) :: P => (⟨e.a - 1, e.b, e.c, e.d⟩, smul (e.a : Int) c) :: d0 P
def d1 : MP → MP
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b - 1, e.c, e.d⟩, smul (e.b : Int) c) :: d1 P
def d2 : MP → MP
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b, e.c - 1, e.d⟩, smul (e.c : Int) c) :: d2 P
def d3 : MP → MP
  | [] => []
  | (e, c) :: P => (⟨e.a, e.b, e.c, e.d - 1⟩, smul (e.d : Int) c) :: d3 P

/-- Lie derivative of `P` along the vector field `(F0,F1,F2,F3)`. -/
def lie (P F0 F1 F2 F3 : MP) : MP :=
  mpapp (mpmul (d0 P) F0) (mpapp (mpmul (d1 P) F1) (mpapp (mpmul (d2 P) F2) (mpmul (d3 P) F3)))

section
variable {R : Type*} [CommRing R]

def mon (s0 s1 s2 s3 : R) (e : Ex) : R := s0 ^ e.a * s1 ^ e.b * s2 ^ e.c * s3 ^ e.d

def evalMP (t s0 s1 s2 s3 : R) : MP → R
  | [] => 0
  | (e, c) :: P => eval t c * mon s0 s1 s2 s3 e + evalMP t s0 s1 s2 s3 P

variable (t s0 s1 s2 s3 : R)

theorem mon_add (e f : Ex) : mon s0 s1 s2 s3 (e.add f) = mon s0 s1 s2 s3 e * mon s0 s1 s2 s3 f := by
  simp only [mon, Ex.add, pow_add]; ring

theorem evalMP_mpapp : ∀ P Q : MP, evalMP t s0 s1 s2 s3 (mpapp P Q) = evalMP t s0 s1 s2 s3 P + evalMP t s0 s1 s2 s3 Q
  | [], Q => by simp [mpapp, evalMP]
  | (e, c) :: P, Q => by simp only [mpapp, evalMP, evalMP_mpapp P Q]; ring

theorem evalMP_mpscale (e : Ex) (c : Poly) : ∀ Q : MP,
    evalMP t s0 s1 s2 s3 (mpscale e c Q) = eval t c * mon s0 s1 s2 s3 e * evalMP t s0 s1 s2 s3 Q
  | [] => by simp [mpscale, evalMP]
  | (f, d) :: Q => by
      simp only [mpscale, evalMP, evalMP_mpscale e c Q, mon_add, eval_mul]; ring

theorem evalMP_mpmul : ∀ P Q : MP, evalMP t s0 s1 s2 s3 (mpmul P Q) = evalMP t s0 s1 s2 s3 P * evalMP t s0 s1 s2 s3 Q
  | [], Q => by simp [mpmul, evalMP]
  | (e, c) :: P, Q => by
      simp only [mpmul, evalMP_mpapp, evalMP_mpscale, evalMP_mpmul P Q, evalMP]; ring

theorem evalMP_mpneg : ∀ P : MP, evalMP t s0 s1 s2 s3 (mpneg P) = - evalMP t s0 s1 s2 s3 P
  | [] => by simp [mpneg, evalMP]
  | (e, c) :: P => by simp only [mpneg, evalMP, evalMP_mpneg P, eval_neg]; ring

theorem evalMP_insertT (e : Ex) (c : Poly) : ∀ P : MP,
    evalMP t s0 s1 s2 s3 (insertT e c P) = eval t c * mon s0 s1 s2 s3 e + evalMP t s0 s1 s2 s3 P
  | [] => by simp [insertT, evalMP]
  | (f, d) :: P => by
      unfold insertT
      split
      · next h => rw [exB_iff] at h; subst h; simp only [evalMP, eval_add]; ring
      · simp only [evalMP, evalMP_insertT e c P]; ring

theorem evalMP_collect : ∀ P : MP, evalMP t s0 s1 s2 s3 (collect P) = evalMP t s0 s1 s2 s3 P
  | [] => rfl
  | (e, c) :: P => by simp only [collect, evalMP_insertT, evalMP_collect P, evalMP]

theorem evalMP_of_allZeroMP : ∀ P : MP, allZeroMP P = true → evalMP t s0 s1 s2 s3 P = 0
  | [], _ => rfl
  | (e, c) :: P, h => by
      simp only [allZeroMP, Bool.and_eq_true] at h
      simp [evalMP, eval_of_allZero t c h.1, evalMP_of_allZeroMP P h.2]

/-- reflection principle for identities `P = Q`. -/
theorem evalMP_eq_of_check (P Q : MP) (h : allZeroMP (collect (mpapp P (mpneg Q))) = true) :
    evalMP t s0 s1 s2 s3 P = evalMP t s0 s1 s2 s3 Q := by
  have := evalMP_of_allZeroMP t s0 s1 s2 s3 _ h
  rw [evalMP_collect, evalMP_mpapp, evalMP_mpneg] at this
  linear_combination this

theorem evalMP_zero_of_check (P : MP) (h : allZeroMP (collect P) = true) :
    evalMP t s0 s1 s2 s3 P = 0 := by
  have := evalMP_of_allZeroMP t s0 s1 s2 s3 _ h
  rwa [evalMP_collect] at this

end

/-- chain rule: derivative of `evalMP` along a curve `s(τ)` (coefficients fixed, `t` constant). -/
theorem hasDerivAt_evalMP (t : ℝ) {s0 s1 s2 s3 : ℝ → ℝ} {v0 v1 v2 v3 τ : ℝ}
    (h0 : HasDerivAt s0 v0 τ) (h1 : HasDerivAt s1 v1 τ) (h2 : HasDerivAt s2 v2 τ) (h3 : HasDerivAt s3 v3 τ) :
    ∀ P : MP, HasDerivAt (fun x => evalMP t (s0 x) (s1 x) (s2 x) (s3 x) P)
      (evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) (d0 P) * v0 + evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) (d1 P) * v1 +
       evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) (d2 P) * v2 + evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) (d3 P) * v3) τ
  | [] => by simpa [evalMP, d0, d1, d2, d3] using hasDerivAt_const τ (0:ℝ)
  | (e, c) :: P => by
      have hm := ((((h0.pow e.a).mul (h1.pow e.b)).mul (h2.pow e.c)).mul (h3.pow e.d)).const_mul (eval t c)
      have hr := hasDerivAt_evalMP t h0 h1 h2 h3 P
      have := hm.add hr
      refine this.congr_deriv ?_
      simp only [evalMP, d0, d1, d2, d3, mon, eval_smul, Pi.pow_apply, Pi.mul_apply]
      push_cast
      ring

theorem hasDerivAt_lie (t : ℝ) {s0 s1 s2 s3 : ℝ → ℝ} {τ : ℝ} (F0 F1 F2 F3 : MP)
    (h0 : HasDerivAt s0 (evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) F0) τ)
    (h1 : HasDerivAt s1 (evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) F1) τ)
    (h2 : HasDerivAt s2 (evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) F2) τ)
    (h3 : HasDerivAt s3 (evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) F3) τ) (P : MP) :
    HasDerivAt (fun x => evalMP t (s0 x) (s1 x) (s2 x) (s3 x) P)
      (evalMP t (s0 τ) (s1 τ) (s2 τ) (s3 τ) (lie P F0 F1 F2 F3)) τ := by
  refine (hasDerivAt_evalMP t h0 h1 h2 h3 P).congr_deriv ?_
  simp only [lie, evalMP_mpapp, evalMP_mpmul]; ring

end NHPoly
