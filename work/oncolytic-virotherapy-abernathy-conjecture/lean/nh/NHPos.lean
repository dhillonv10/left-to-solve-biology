import NHShift

/-! Positivity of a univariate polynomial on `[a, ∞)` from nonnegative coefficients after the shift `x = a + u`. -/

namespace NHPoly

def allNN : Poly → Bool
  | [] => true
  | c :: r => decide (0 ≤ c) && allNN r

def posC : Poly → Bool
  | [] => false
  | c :: r => decide (0 < c) && allNN r

theorem eval_nonneg_of_allNN (u : ℝ) (hu : 0 ≤ u) : ∀ p : Poly, allNN p = true → 0 ≤ eval u p
  | [] => fun _ => by simp
  | c :: r => fun h => by
      simp only [allNN, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := eval_nonneg_of_allNN u hu r h.2
      have hc : (0:ℝ) ≤ (c : ℝ) := by exact_mod_cast h.1
      simp only [eval_cons]; positivity

theorem eval_pos_of_posC (u : ℝ) (hu : 0 ≤ u) : ∀ p : Poly, posC p = true → 0 < eval u p
  | [] => fun h => by simp [posC] at h
  | c :: r => fun h => by
      simp only [posC, Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := eval_nonneg_of_allNN u hu r h.2
      have hc : (0:ℝ) < (c : ℝ) := by exact_mod_cast h.1
      simp only [eval_cons]; positivity

/-- if `p(a + u)` has a positive constant term and nonnegative coefficients, `p > 0` on `[a, ∞)` -/
theorem eval_pos_shift (p : Poly) (a : Int) (h : posC (comp a 1 1 p) = true) (x : ℝ) (hx : (a : ℝ) ≤ x) :
    0 < eval x p := by
  have h1 := eval_pos_of_posC (x - a) (by linarith) _ h
  rw [eval_comp a 1 1 (by norm_num) (x - a) p] at h1
  simpa using h1

end NHPoly
