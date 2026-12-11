import Mathlib
import «Cuts2»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Cut C6: `Z = I + γ E²/(2c)` satisfies `Z' = UV - δI I - (γ δE / c) E² ≤ Uc Vc - m Z`,
hence eventually `Z ≤ Uc Vc / m + ε`. -/
theorem cut_C6 (U I E V : ℝ → ℝ) (γ δI c δE m Uc Vc ε T : ℝ) (hγ : 0 ≤ γ) (hc : 0 < c)
    (hm : 0 < m) (hmI : m ≤ δI) (hmE : m ≤ 2 * δE) (hε : 0 < ε) (hT : 0 ≤ T)
    (hI : ∀ t, 0 ≤ t → HasDerivWithinAt I (U t * V t - γ * I t * E t - δI * I t) (Ici 0) t)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (c * I t - δE * E t) (Ici 0) t)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hUc : ∀ t, T ≤ t → U t ≤ Uc) (hVc : ∀ t, T ≤ t → V t ≤ Vc) :
    ∃ T', 0 ≤ T' ∧ ∀ t, T' ≤ t → I t + γ * E t ^ 2 / (2 * c) ≤ Uc * Vc / m + ε := by
  apply eventually_le_of_deriv_neg_from (T0 := T) hT (δ := m * ε) (by positivity)
    (f := fun t => I t + γ * E t ^ 2 / (2 * c))
    (fun t ht => (hI t ht).add (((hE t ht).pow 2).const_mul γ |>.div_const (2 * c)))
  intro t ht hb
  have t0 : 0 ≤ t := le_trans hT ht
  have u := hU0 t t0; have i := hI0 t t0; have v := hV0 t t0
  have huc := hUc t ht; have hvc := hVc t ht
  have hUV : U t * V t ≤ Uc * Vc := mul_le_mul huc hvc v (le_trans u huc)
  have hid : U t * V t - γ * I t * E t - δI * I t
      + γ * (((2:ℕ):ℝ) * E t ^ (2 - 1) * (c * I t - δE * E t)) / (2 * c)
      = U t * V t - δI * I t - 2 * δE * (γ * E t ^ 2 / (2 * c)) := by
    field_simp; ring
  rw [hid]
  have hz : 0 ≤ γ * E t ^ 2 / (2 * c) := by positivity
  have h1 : m * I t ≤ δI * I t := mul_le_mul_of_nonneg_right hmI i
  have h2 : m * (γ * E t ^ 2 / (2 * c)) ≤ 2 * δE * (γ * E t ^ 2 / (2 * c)) :=
    mul_le_mul_of_nonneg_right hmE hz
  have hb' : m * (Uc * Vc / m + ε) ≤ m * (I t + γ * E t ^ 2 / (2 * c)) :=
    mul_le_mul_of_nonneg_left hb hm.le
  have : m * (Uc * Vc / m + ε) = Uc * Vc + m * ε := by field_simp
  nlinarith

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
