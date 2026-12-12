import NHPoly
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! First-order Taylor bounds for integer polynomials on real intervals (majorant `|g|`). -/

namespace NHPoly

def absP : Poly → Poly
  | [] => []
  | a :: p => (a.natAbs : Int) :: absP p

def deriv : Poly → Poly
  | [] => []
  | [_] => []
  | _ :: r => add r (0 :: deriv r)

theorem eval_deriv_cons (x : ℝ) (c : Int) (r : Poly) :
    eval x (deriv (c :: r)) = eval x r + x * eval x (deriv r) := by
  rcases r with _ | ⟨c', r'⟩
  · simp [deriv]
  · simp only [deriv, eval_add, eval_cons, Int.cast_zero, zero_add]

theorem abs_eval_le (y Y : ℝ) (hy : |y| ≤ Y) : ∀ g : Poly, |eval y g| ≤ eval Y (absP g)
  | [] => by simp [absP]
  | c :: r => by
      have ih := abs_eval_le y Y hy r
      simp only [eval_cons, absP]
      have hY : 0 ≤ Y := (abs_nonneg y).trans hy
      calc |(c:ℝ) + y * eval y r| ≤ |(c:ℝ)| + |y| * |eval y r| := by rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |(c:ℝ)| + Y * eval Y (absP r) := by gcongr
        _ = _ := by simp [Nat.cast_natAbs]

theorem taylor0 (y e Y h : ℝ) (hy : |y| ≤ Y) (he : |e| ≤ h) : ∀ g : Poly,
    |eval (y + e) g - eval y g| ≤ eval (Y + h) (absP g) - eval Y (absP g)
  | [] => by simp [absP]
  | c :: r => by
      have ih := taylor0 y e Y h hy he r
      have hb := abs_eval_le (y + e) (Y + h) ((abs_add_le y e).trans (by linarith)) r
      have hY : 0 ≤ Y := (abs_nonneg y).trans hy
      have hh : 0 ≤ h := (abs_nonneg e).trans he
      simp only [eval_cons, absP]
      have key : (c:ℝ) + (y + e) * eval (y + e) r - ((c:ℝ) + y * eval y r)
          = y * (eval (y + e) r - eval y r) + e * eval (y + e) r := by ring
      rw [key]
      calc |y * (eval (y + e) r - eval y r) + e * eval (y + e) r|
          ≤ |y| * |eval (y + e) r - eval y r| + |e| * |eval (y + e) r| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ Y * (eval (Y + h) (absP r) - eval Y (absP r)) + h * eval (Y + h) (absP r) := by
            gcongr
        _ = _ := by ring

theorem taylor1 (y e Y h : ℝ) (hy : |y| ≤ Y) (he : |e| ≤ h) : ∀ g : Poly,
    |eval (y + e) g - eval y g - e * eval y (deriv g)| ≤
      eval (Y + h) (absP g) - eval Y (absP g) - h * eval Y (deriv (absP g))
  | [] => by simp [absP, deriv]
  | c :: r => by
      have ih := taylor1 y e Y h hy he r
      have h0 := taylor0 y e Y h hy he r
      have hY : 0 ≤ Y := (abs_nonneg y).trans hy
      have hh : 0 ≤ h := (abs_nonneg e).trans he
      simp only [absP]
      rw [eval_deriv_cons, eval_deriv_cons]
      simp only [eval_cons]
      have key : (c:ℝ) + (y + e) * eval (y + e) r - ((c:ℝ) + y * eval y r) - e * (eval y r + y * eval y (deriv r))
          = y * (eval (y + e) r - eval y r - e * eval y (deriv r)) + e * (eval (y + e) r - eval y r) := by ring
      rw [key]
      calc |y * (eval (y + e) r - eval y r - e * eval y (deriv r)) + e * (eval (y + e) r - eval y r)|
          ≤ |y| * |eval (y + e) r - eval y r - e * eval y (deriv r)| + |e| * |eval (y + e) r - eval y r| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ Y * (eval (Y + h) (absP r) - eval Y (absP r) - h * eval Y (deriv (absP r)))
              + h * (eval (Y + h) (absP r) - eval Y (absP r)) := by
            gcongr
        _ = _ := by ring

end NHPoly
