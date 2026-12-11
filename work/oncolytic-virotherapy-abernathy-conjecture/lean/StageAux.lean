import Mathlib
import «Eventually»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Time-shifted form of `eventually_le_of_deriv_neg`: from time `T` on, `f' ≤ -δ` wherever `f ≥ b`. -/
theorem stage_eventually_le {f f' : ℝ → ℝ} {b δ T : ℝ} (hT : 0 ≤ T) (hδ : 0 < δ)
    (hf : ∀ t, T ≤ t → HasDerivWithinAt f (f' t) (Ici T) t)
    (hneg : ∀ t, T ≤ t → b ≤ f t → f' t ≤ -δ) :
    ∃ T', T ≤ T' ∧ ∀ t, T' ≤ t → f t ≤ b := by
  have hg : ∀ t, 0 ≤ t → HasDerivWithinAt (fun s => f (s + T)) (f' (t + T)) (Ici 0) t := by
    intro t ht
    have h1 : HasDerivWithinAt (fun s : ℝ => s + T) 1 (Ici 0) t := (hasDerivWithinAt_id t _).add_const T
    have h2 := (hf (t + T) (by linarith)).scomp t h1 (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)
    simpa [Function.comp_def] using h2
  obtain ⟨S, hS, hle⟩ := eventually_le_of_deriv_neg (f := fun s => f (s + T)) (f' := fun s => f' (s + T))
    hδ hg (fun t ht hb => hneg (t + T) (by linarith) hb)
  refine ⟨S + T, by linarith, fun t ht => ?_⟩
  have := hle (t - T) (by linarith)
  simpa using this

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
