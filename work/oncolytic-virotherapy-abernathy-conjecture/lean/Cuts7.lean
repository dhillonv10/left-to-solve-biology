import Mathlib
import «Cuts2»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Cut C7 (new): if eventually `U ≤ Uc`, `V ≤ Vc` and (cut C5) `λ (I - i0) - E ≤ ε1`, then `I` is
eventually below any `b` with `B ≤ 2 A b` and `η ≤ A b² - B b - Uc Vc`, where `A = γ λ`,
`B = γ λ i0 + γ ε1 - δI`: for `I ≥ b`, `I' ≤ Uc Vc + B I - A I² ≤ -η`. -/
theorem cut_C7 (U I E V : ℝ → ℝ) (γ δI lam i0 ε1 Uc Vc b η T : ℝ) (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hη : 0 < η) (hT : 0 ≤ T)
    (hI : ∀ t, 0 ≤ t → HasDerivWithinAt I (U t * V t - γ * I t * E t - δI * I t) (Ici 0) t)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hUc : ∀ t, T ≤ t → U t ≤ Uc) (hVc : ∀ t, T ≤ t → V t ≤ Vc)
    (hC5 : ∀ t, T ≤ t → lam * (I t - i0) - E t ≤ ε1)
    (h1 : γ * lam * i0 + γ * ε1 - δI ≤ 2 * (γ * lam) * b)
    (h2 : η ≤ γ * lam * b ^ 2 - (γ * lam * i0 + γ * ε1 - δI) * b - Uc * Vc) :
    ∃ T', 0 ≤ T' ∧ ∀ t, T' ≤ t → I t ≤ b := by
  apply eventually_le_of_deriv_neg_from (T0 := T) hT hη hI
  intro t ht hb
  have t0 : 0 ≤ t := le_trans hT ht
  have u := hU0 t t0; have i := hI0 t t0; have v := hV0 t t0
  have huc := hUc t ht; have hvc := hVc t ht; have h5 := hC5 t ht
  have hUV : U t * V t ≤ Uc * Vc := mul_le_mul huc hvc v (le_trans u huc)
  have hgi : 0 ≤ γ * I t := mul_nonneg hγ i
  have hE : γ * I t * (lam * (I t - i0) - ε1) ≤ γ * I t * E t :=
    mul_le_mul_of_nonneg_left (by linarith) hgi
  have hfac : 0 ≤ (I t - b) * (γ * lam * (I t + b) - (γ * lam * i0 + γ * ε1 - δI)) := by
    apply mul_nonneg (by linarith)
    have : γ * lam * b ≤ γ * lam * I t := mul_le_mul_of_nonneg_left hb (mul_nonneg hγ hlam)
    linarith
  nlinarith

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
