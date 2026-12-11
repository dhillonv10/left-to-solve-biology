import Mathlib
import «Eventually»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Cut C2: eventually `U + I + μ E ≤ 1 + η`, when `0 < μ ≤ 1`, `μ c < δI`, rates positive. -/
theorem cut_C2 (U I E V : ℝ → ℝ) (γ δI c δE μ η : ℝ) (hγ : 0 ≤ γ) (hδE : 0 < δE)
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hμc : μ * c < δI) (hη : 0 < η)
    (hU : ∀ t, 0 ≤ t → HasDerivWithinAt U (U t * (1 - I t - U t) - U t * V t - U t * E t) (Ici 0) t)
    (hI : ∀ t, 0 ≤ t → HasDerivWithinAt I (U t * V t - γ * I t * E t - δI * I t) (Ici 0) t)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (c * I t - δE * E t) (Ici 0) t)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t + I t + μ * E t ≤ 1 + η := by
  set m := min η (min (δI - μ * c) (μ * δE)) with hm
  have hmpos : 0 < m := lt_min hη (lt_min (by linarith) (mul_pos hμ hδE))
  apply eventually_le_of_deriv_neg (δ := m) hmpos
    (f := fun t => U t + I t + μ * E t)
    (fun t ht => ((hU t ht).add (hI t ht)).add ((hE t ht).const_mul μ))
  intro t ht hb
  have u := hU0 t ht; have i := hI0 t ht; have e := hE0 t ht
  have m1 : m ≤ η := min_le_left _ _
  have m2 : m ≤ δI - μ * c := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : m ≤ μ * δE := (min_le_right _ _).trans (min_le_right _ _)
  -- 1 - U - I - E ≤ -η since E ≥ μ E
  have hEμ : μ * E t ≤ E t := by nlinarith
  have key : U t * (1 - U t - I t - E t) ≤ -η * U t := by nlinarith
  have hsum : 1 ≤ U t + I t + E t := by linarith
  have h1 : -η * U t ≤ -m * U t := by nlinarith
  have h2 : -(δI - μ * c) * I t ≤ -m * I t := by nlinarith
  have h3 : -(μ * δE) * E t ≤ -m * E t := by nlinarith
  have hγIE : 0 ≤ γ * I t * E t := by positivity
  have : U t * (1 - I t - U t) - U t * V t - U t * E t + (U t * V t - γ * I t * E t - δI * I t)
      + μ * (c * I t - δE * E t)
      = U t * (1 - U t - I t - E t) - γ * I t * E t - (δI - μ * c) * I t - (μ * δE) * E t := by ring
  rw [this]
  nlinarith

/-- Cut C1: eventually `E ≥ κ (V - n/δE) - ε`, for `0 ≤ κ`, `κ α δI ≤ c`, `δE ≤ δV`. -/
theorem cut_C1 (I E V : ℝ → ℝ) (c δE α δI δV n κ ε : ℝ) (hδE : 0 < δE) (hκ : 0 ≤ κ)
    (hκc : κ * (α * δI) ≤ c) (hδ : δE ≤ δV) (hε : 0 < ε)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (c * I t - δE * E t) (Ici 0) t)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (n + α * δI * I t - δV * V t) (Ici 0) t)
    (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → κ * (V t - n / δE) - ε ≤ E t := by
  -- f = κ (V - n/δE) - E ;  f ≥ ε ⇒ f' ≤ -δE ε
  obtain ⟨T, hT, h⟩ := eventually_le_of_deriv_neg (δ := δE * ε) (by positivity) (b := ε)
    (f := fun t => κ * (V t - n / δE) - E t)
    (f' := fun t => κ * (n + α * δI * I t - δV * V t) - (c * I t - δE * E t))
    (fun t ht => (((hV t ht).sub_const (n / δE)).const_mul κ).sub (hE t ht))
    (by
      intro t ht hb
      have i := hI0 t ht; have v := hV0 t ht
      have hdiv : δE * (n / δE) = n := by field_simp
      -- f' = (κ α δI - c) I - δE f - κ (δV - δE) V
      have : κ * (n + α * δI * I t - δV * V t) - (c * I t - δE * E t)
          = (κ * (α * δI) - c) * I t - δE * (κ * (V t - n / δE) - E t) - κ * (δV - δE) * V t := by
        have : κ * n = κ * (δE * (n / δE)) := by rw [hdiv]
        linear_combination this
      rw [this]
      have a1 : (κ * (α * δI) - c) * I t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) i
      have a2 : 0 ≤ κ * (δV - δE) * V t := by
        have := sub_nonneg.mpr hδ; positivity
      nlinarith)
  exact ⟨T, hT, fun t ht => by have := h t ht; linarith⟩

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
