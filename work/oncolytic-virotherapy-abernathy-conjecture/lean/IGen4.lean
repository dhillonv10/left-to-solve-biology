import Mathlib

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.IGen4

theorem mono_le (x y z w : ℝ) (i j k l : ℕ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hw : |w| ≤ 1) :
    |x ^ i * y ^ j * z ^ k * w ^ l| ≤ 1 := by
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_pow]
  have a1 := pow_le_one₀ (n := i) (abs_nonneg x) hx
  have a2 := pow_le_one₀ (n := j) (abs_nonneg y) hy
  have a3 := pow_le_one₀ (n := k) (abs_nonneg z) hz
  have a4 := pow_le_one₀ (n := l) (abs_nonneg w) hw
  exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ a1 (pow_nonneg (abs_nonneg _) _) a2)
    (pow_nonneg (abs_nonneg _) _) a3) (pow_nonneg (abs_nonneg _) _) a4

theorem term_lb_pos (cf m : ℝ) (hc : 0 ≤ cf) (hm : |m| ≤ 1) : -cf ≤ cf * m := by
  have := (abs_le.mp hm).1; nlinarith

theorem term_lb_neg (cf m : ℝ) (hc : cf ≤ 0) (hm : |m| ≤ 1) : cf ≤ cf * m := by
  have := (abs_le.mp hm).2; nlinarith

end Bio.oncolytic_virotherapy_abernathy_conjecture.IGen4
