import Mathlib.Tactic.Ring
import Mathlib.Data.Int.Cast.Lemmas

/-! Dense univariate integer polynomials (lowest degree first), evaluated in any commutative ring.
    Used by proof by reflection: identities are checked with `decide +kernel` (kernel GMP arithmetic). -/

namespace NHPoly

abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : Int) : Poly → Poly
  | [] => []
  | a :: p => (c * a) :: smul c p

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

def neg (p : Poly) : Poly := smul (-1) p

def allZero : Poly → Bool
  | [] => true
  | a :: p => a == 0 && allZero p

section
variable {R : Type*} [CommRing R]

def eval (x : R) : Poly → R
  | [] => 0
  | a :: p => (a : R) + x * eval x p

@[simp] theorem eval_nil (x : R) : eval x [] = 0 := rfl
@[simp] theorem eval_cons (x : R) (a : Int) (p : Poly) : eval x (a :: p) = (a : R) + x * eval x p := rfl

theorem eval_add (x : R) : ∀ p q : Poly, eval x (add p q) = eval x p + eval x q
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by
      simp only [add, eval_cons, eval_add x p q, Int.cast_add]; ring

theorem eval_smul (x : R) (c : Int) : ∀ p : Poly, eval x (smul c p) = (c : R) * eval x p
  | [] => by simp [smul]
  | a :: p => by simp only [smul, eval_cons, eval_smul x c p, Int.cast_mul]; ring

theorem eval_mul (x : R) : ∀ p q : Poly, eval x (mul p q) = eval x p * eval x q
  | [], q => by simp [mul]
  | a :: p, q => by
      simp only [mul, eval_add, eval_smul, eval_cons, eval_mul x p q, Int.cast_zero]; ring

theorem eval_neg (x : R) (p : Poly) : eval x (neg p) = - eval x p := by
  simp [neg, eval_smul]

theorem eval_of_allZero (x : R) : ∀ p : Poly, allZero p = true → eval x p = 0
  | [], _ => rfl
  | a :: p, h => by
      simp only [allZero, Bool.and_eq_true, beq_iff_eq] at h
      simp [h.1, eval_of_allZero x p h.2]

/-- reflection principle: if `add p (neg q)` is identically zero then `eval p = eval q`. -/
theorem eval_eq_of_check (x : R) (p q : Poly) (h : allZero (add p (neg q)) = true) :
    eval x p = eval x q := by
  have := eval_of_allZero x _ h
  rw [eval_add, eval_neg] at this
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using this)

end
end NHPoly
