import Mathlib
import «Eventually»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Shifted version: hypotheses only from time `T0` on. -/
theorem eventually_le_of_deriv_neg_from {f f' : ℝ → ℝ} {b δ T0 : ℝ} (hT0 : 0 ≤ T0) (hδ : 0 < δ)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (hneg : ∀ t, T0 ≤ t → b ≤ f t → f' t ≤ -δ) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → f t ≤ b := by
  obtain ⟨S, hS, h⟩ := eventually_le_of_deriv_neg (f := fun s => f (s + T0))
    (f' := fun s => f' (s + T0)) (b := b) hδ
    (by
      intro s hs
      have hd := hf (s + T0) (by linarith)
      have hshift : HasDerivAt (fun s : ℝ => s + T0) 1 s := (hasDerivAt_id s).add_const T0
      have hmaps : MapsTo (fun s : ℝ => s + T0) (Ici 0) (Ici 0) := fun x hx => by
        simp only [mem_Ici] at hx ⊢; linarith
      have := hd.comp s hshift.hasDerivWithinAt hmaps
      rw [mul_one] at this; exact this)
    (fun s hs hb => hneg (s + T0) (by linarith) hb)
  exact ⟨S + T0, by linarith, fun t ht => by have := h (t - T0) (by linarith); simpa using this⟩

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Cut C3: from C2 (after time `T2`), eventually `E ≤ c (1+η)/(c μ + δE) + ε`. -/
theorem cut_C3 (U I E : ℝ → ℝ) (c δE μ η ε T2 : ℝ) (hc : 0 ≤ c) (hδE : 0 < δE) (hμ : 0 < μ)
    (hε : 0 < ε) (hT2 : 0 ≤ T2)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (c * I t - δE * E t) (Ici 0) t)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t)
    (hC2 : ∀ t, T2 ≤ t → U t + I t + μ * E t ≤ 1 + η) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → E t ≤ c * (1 + η) / (c * μ + δE) + ε := by
  have hden : 0 < c * μ + δE := by positivity
  apply eventually_le_of_deriv_neg_from (T0 := T2) hT2 (δ := (c * μ + δE) * ε) (by positivity) hE
  intro t ht hb
  have h2 := hC2 t ht
  have u := hU0 t (le_trans hT2 ht)
  have hI : I t ≤ 1 + η - μ * E t := by linarith
  have hcI : c * I t ≤ c * (1 + η - μ * E t) := mul_le_mul_of_nonneg_left hI hc
  have hb' : (c * μ + δE) * (c * (1 + η) / (c * μ + δE) + ε) ≤ (c * μ + δE) * E t :=
    mul_le_mul_of_nonneg_left hb hden.le
  have : (c * μ + δE) * (c * (1 + η) / (c * μ + δE) + ε) = c * (1 + η) + (c * μ + δE) * ε := by
    field_simp
  nlinarith

/-- Cut C4: from C1 and C2 (after time `T`), eventually `V ≤ A / B + ε` with
`A = n + αδI (1 + η + μ κ n/δE + μ ε1)`, `B = δV + αδI μ κ`. -/
theorem cut_C4 (U I E V : ℝ → ℝ) (α δI δV δE n μ κ η ε1 ε T : ℝ) (hαδ : 0 ≤ α * δI)
    (hδV : 0 < δV) (hμ : 0 ≤ μ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hT : 0 ≤ T)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (n + α * δI * I t - δV * V t) (Ici 0) t)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t)
    (hC1 : ∀ t, T ≤ t → κ * (V t - n / δE) - ε1 ≤ E t)
    (hC2 : ∀ t, T ≤ t → U t + I t + μ * E t ≤ 1 + η) :
    ∃ T', 0 ≤ T' ∧ ∀ t, T' ≤ t →
      V t ≤ (n + α * δI * (1 + η + μ * κ * (n / δE) + μ * ε1)) / (δV + α * δI * μ * κ) + ε := by
  set B := δV + α * δI * μ * κ with hB
  have hBpos : 0 < B := by have : 0 ≤ α * δI * μ * κ := by positivity
                           linarith
  apply eventually_le_of_deriv_neg_from (T0 := T) hT (δ := B * ε) (by positivity) hV
  intro t ht hb
  have h1 := hC1 t ht; have h2 := hC2 t ht; have u := hU0 t (le_trans hT ht)
  have hI : I t ≤ 1 + η - μ * (κ * (V t - n / δE) - ε1) := by
    have : μ * (κ * (V t - n / δE) - ε1) ≤ μ * E t := mul_le_mul_of_nonneg_left h1 hμ
    linarith
  have hI' : α * δI * I t ≤ α * δI * (1 + η - μ * (κ * (V t - n / δE) - ε1)) :=
    mul_le_mul_of_nonneg_left hI hαδ
  have hb' : B * ((n + α * δI * (1 + η + μ * κ * (n / δE) + μ * ε1)) / B + ε) ≤ B * V t :=
    mul_le_mul_of_nonneg_left hb hBpos.le
  have : B * ((n + α * δI * (1 + η + μ * κ * (n / δE) + μ * ε1)) / B + ε)
      = (n + α * δI * (1 + η + μ * κ * (n / δE) + μ * ε1)) + B * ε := by field_simp
  rw [hB] at hb' this
  nlinarith

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Cut C5: if eventually `U ≤ Uc` and `V ≤ Vc` (from time `T`), then for `0 < λ` with `δE λ < c`,
eventually `λ (I - i0) - E ≤ ε`, where `i0 = λ Uc Vc / (c - δE λ)`. -/
theorem cut_C5 (U I E V : ℝ → ℝ) (γ δI c δE lam Uc Vc ε T : ℝ) (hγ : 0 ≤ γ) (hδI : 0 ≤ δI)
    (hδE : 0 ≤ δE) (hlam : 0 < lam) (hcl : δE * lam < c) (hε : 0 < ε) (hT : 0 ≤ T)
    (hI : ∀ t, 0 ≤ t → HasDerivWithinAt I (U t * V t - γ * I t * E t - δI * I t) (Ici 0) t)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (c * I t - δE * E t) (Ici 0) t)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hUc : ∀ t, T ≤ t → U t ≤ Uc) (hVc : ∀ t, T ≤ t → V t ≤ Vc) :
    ∃ T', 0 ≤ T' ∧ ∀ t, T' ≤ t → lam * (I t - lam * Uc * Vc / (c - δE * lam)) - E t ≤ ε := by
  have hd : 0 < c - δE * lam := by linarith
  set i0 := lam * Uc * Vc / (c - δE * lam) with hi0
  have hi0e : (c - δE * lam) * i0 = lam * Uc * Vc := by rw [hi0]; field_simp
  apply eventually_le_of_deriv_neg_from (T0 := T) hT (δ := (c - δE * lam) * ε / lam)
    (by positivity) (f := fun t => lam * (I t - i0) - E t)
    (fun t ht => ((hI t ht).sub_const i0 |>.const_mul lam).sub (hE t ht))
  intro t ht hb
  have t0 : 0 ≤ t := le_trans hT ht
  have u := hU0 t t0; have i := hI0 t t0; have e := hE0 t t0; have v := hV0 t t0
  have huc := hUc t ht; have hvc := hVc t ht
  have hUV : U t * V t ≤ Uc * Vc := mul_le_mul huc hvc v (le_trans u huc)
  have hIE : 0 ≤ γ * I t * E t := by positivity
  -- from hb: E ≤ λ(I - i0) - ε, hence λ I ≥ λ i0 + ε
  have hEle : E t ≤ lam * (I t - i0) - ε := by linarith
  have hlamI : lam * i0 + ε ≤ lam * I t := by linarith
  have key : lam * (U t * V t - γ * I t * E t - δI * I t) - (c * I t - δE * E t)
      ≤ lam * (Uc * Vc) - (c - δE * lam) * I t - δE * lam * i0 - δE * ε := by
    have h1 : lam * (U t * V t) ≤ lam * (Uc * Vc) := mul_le_mul_of_nonneg_left hUV hlam.le
    have h2 : δE * E t ≤ δE * (lam * (I t - i0) - ε) := mul_le_mul_of_nonneg_left hEle hδE
    have h3 : 0 ≤ lam * (γ * I t * E t) := mul_nonneg hlam.le hIE
    have h4 : 0 ≤ lam * (δI * I t) := mul_nonneg hlam.le (mul_nonneg hδI i)
    nlinarith
  -- (c - δE λ) I ≥ (c - δE λ)(i0 + ε/λ) = λ Uc Vc + (c - δE λ) ε / λ
  have hI2 : (c - δE * lam) * (i0 + ε / lam) ≤ (c - δE * lam) * I t := by
    apply mul_le_mul_of_nonneg_left _ hd.le
    have : i0 + ε / lam = (lam * i0 + ε) / lam := by field_simp
    rw [this, div_le_iff₀ hlam]; linarith
  have hexp : (c - δE * lam) * (i0 + ε / lam) = lam * Uc * Vc + (c - δE * lam) * ε / lam := by
    rw [mul_add, hi0e]; ring
  have hpos : 0 ≤ δE * lam * i0 + δE * ε := by
    have : 0 ≤ i0 := by rw [hi0]; have := le_trans u huc; have := le_trans v hvc; positivity
    positivity
  nlinarith

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Cut C0: if eventually `V ≥ vlo` (from time `T`), then eventually `U ≤ 1 - vlo + ε`. -/
theorem cut_C0 (U I E V : ℝ → ℝ) (vlo ε T : ℝ) (hε : 0 < ε) (hT : 0 ≤ T) (hvlo : vlo ≤ 1)
    (hU : ∀ t, 0 ≤ t → HasDerivWithinAt U (U t * (1 - I t - U t) - U t * V t - U t * E t) (Ici 0) t)
    (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV : ∀ t, T ≤ t → vlo ≤ V t) :
    ∃ T', 0 ≤ T' ∧ ∀ t, T' ≤ t → U t ≤ 1 - vlo + ε := by
  apply eventually_le_of_deriv_neg_from (T0 := T) hT (δ := (1 - vlo + ε) * ε) (by nlinarith) hU
  intro t ht hb
  have t0 : 0 ≤ t := le_trans hT ht
  have i := hI0 t t0; have e := hE0 t t0; have v := hV t ht
  have hUpos : 0 ≤ U t := by linarith
  have h1 : U t * (1 - U t - V t) ≤ U t * (-ε) := by
    apply mul_le_mul_of_nonneg_left _ hUpos; linarith
  have h2 : U t * (-ε) ≤ (1 - vlo + ε) * (-ε) := by nlinarith
  nlinarith [mul_nonneg hUpos i, mul_nonneg hUpos e]

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
