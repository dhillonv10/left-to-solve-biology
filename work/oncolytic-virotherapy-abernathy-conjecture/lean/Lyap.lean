import Mathlib

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Volterra term is nonnegative. -/
theorem vol_nonneg {u us : ℝ} (hu : 0 < u) (hus : 0 < us) : 0 ≤ u - us - us * Real.log (u / us) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hus)
  have : us * Real.log (u / us) ≤ us * (u / us - 1) := mul_le_mul_of_nonneg_left h hus.le
  have e : us * (u / us - 1) = u - us := by field_simp
  linarith

/-- Derivative of the Volterra term along a positive trajectory. -/
theorem vol_hasDeriv {U : ℝ → ℝ} {u' us t : ℝ} {s : Set ℝ} (hU : HasDerivWithinAt U u' s t)
    (hpos : 0 < U t) (hus : 0 < us) :
    HasDerivWithinAt (fun t => U t - us - us * Real.log (U t / us)) ((U t - us) / U t * u') s t := by
  have h1 : HasDerivWithinAt (fun t => U t / us) (u' / us) s t := hU.div_const us
  have h2 := (Real.hasDerivAt_log (ne_of_gt (div_pos hpos hus))).comp_hasDerivWithinAt t h1
  have hne : U t ≠ 0 := ne_of_gt hpos
  have hne2 : us ≠ 0 := ne_of_gt hus
  have e : (U t - us) / U t * u' = u' - us * ((U t / us)⁻¹ * (u' / us)) := by
    field_simp
  rw [e]
  exact (hU.sub_const us).sub (h2.const_mul us)

/-- Lipschitz bound on `[T, ∞)` from a bounded right-derivative. -/
theorem lip_of_deriv_bound {g g' : ℝ → ℝ} {T L : ℝ}
    (hd : ∀ t, T ≤ t → HasDerivWithinAt g (g' t) (Ici T) t)
    (hb : ∀ t, T ≤ t → |g' t| ≤ L) :
    ∀ s t, T ≤ s → T ≤ t → |g s - g t| ≤ L * |s - t| := by
  intro s t hs ht
  have := (convex_Ici T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := g') (C := L) (fun x hx => hd x hx) (fun x hx => by
      simpa [Real.norm_eq_abs] using hb x hx) (show t ∈ Ici T from ht) (show s ∈ Ici T from hs)
  simpa [Real.norm_eq_abs] using this

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
