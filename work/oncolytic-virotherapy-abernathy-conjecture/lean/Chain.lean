import Mathlib
import «Cuts2»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- V cap from an I cap: if eventually `I ≤ Ic`, then eventually `V ≤ (n + α δI Ic)/δV + ε`. -/
theorem cut_Vcap (I V : ℝ → ℝ) (n α δI δV Ic ε T : ℝ) (hαδ : 0 ≤ α * δI) (hδV : 0 < δV)
    (hε : 0 < ε) (hT : 0 ≤ T)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (n + α * δI * I t - δV * V t) (Ici 0) t)
    (hIc : ∀ t, T ≤ t → I t ≤ Ic) :
    ∃ T', 0 ≤ T' ∧ ∀ t, T' ≤ t → V t ≤ (n + α * δI * Ic) / δV + ε := by
  apply eventually_le_of_deriv_neg_from (T0 := T) hT (δ := δV * ε) (by positivity) hV
  intro t ht hb
  have h1 : α * δI * I t ≤ α * δI * Ic := mul_le_mul_of_nonneg_left (hIc t ht) hαδ
  have h2 : δV * ((n + α * δI * Ic) / δV + ε) ≤ δV * V t := mul_le_mul_of_nonneg_left hb hδV.le
  have h3 : δV * ((n + α * δI * Ic) / δV + ε) = n + α * δI * Ic + δV * ε := by field_simp
  linarith

/-- Eventual bounds combine: two eventual properties hold together from some time on. -/
theorem ev_and {P Q : ℝ → Prop} (h1 : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → P t)
    (h2 : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → Q t) : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → P t ∧ Q t := by
  obtain ⟨T1, h1T, h1⟩ := h1; obtain ⟨T2, h2T, h2⟩ := h2
  exact ⟨max T1 T2, le_max_of_le_left h1T, fun t ht =>
    ⟨h1 t (le_trans (le_max_left _ _) ht), h2 t (le_trans (le_max_right _ _) ht)⟩⟩

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
