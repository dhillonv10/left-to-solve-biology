import Mathlib
import «Eventually»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Eventually `U ≤ 1 + ε`, for any solution with `U, I, E, V ≥ 0`. -/
theorem U_eventually_le (U I E V : ℝ → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU : ∀ t, 0 ≤ t → HasDerivWithinAt U (U t * (1 - I t - U t) - U t * V t - U t * E t) (Ici 0) t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hE : ∀ t, 0 ≤ t → 0 ≤ E t) (hV : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ 1 + ε := by
  apply eventually_le_of_deriv_neg (δ := (1 + ε) * ε) (by positivity) hU
  intro t ht hb
  have h1 := hI t ht; have h2 := hE t ht; have h3 := hV t ht
  have hU0 : 0 ≤ U t := by linarith
  have : U t * (1 - U t) ≤ -((1 + ε) * ε) := by nlinarith
  nlinarith [mul_nonneg hU0 h1, mul_nonneg hU0 h2, mul_nonneg hU0 h3]

/-- Eventually `V ≥ n / δV - ε`, for any solution with `I ≥ 0` (all rates positive). -/
theorem V_eventually_ge (I V : ℝ → ℝ) (n α δI δV ε : ℝ) (hε : 0 < ε) (hδV : 0 < δV)
    (hαδ : 0 ≤ α * δI)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (n + α * δI * I t - δV * V t) (Ici 0) t)
    (hI : ∀ t, 0 ≤ t → 0 ≤ I t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → n / δV - ε ≤ V t := by
  obtain ⟨T, hT, h⟩ := eventually_le_of_deriv_neg (f := fun t => -V t)
    (f' := fun t => -(n + α * δI * I t - δV * V t)) (b := -(n / δV - ε)) (δ := δV * ε)
    (by positivity) (fun t ht => (hV t ht).neg)
    (by
      intro t ht hb

      have := hI t ht
      have hdiv : δV * (n / δV) = n := by field_simp
      nlinarith [mul_nonneg hαδ this])
  exact ⟨T, hT, fun t ht => by have := h t ht; linarith⟩

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
