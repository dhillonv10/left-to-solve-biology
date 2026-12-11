import Mathlib

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- Decrease bound: if `w' ≤ -m` on `[a,b)`, then `w b ≤ w a - m (b - a)`. -/
theorem drop_of_deriv_le {w w' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b) (hc : ContinuousOn w (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt w (w' x) (Ici x) x) (hm : ∀ x ∈ Ico a b, w' x ≤ -m) :
    w b ≤ w a - m * (b - a) := by
  have g := le_gronwallBound_of_liminf_deriv_right_le (f := w) (f' := w')
    (δ := w a) (K := 0) (ε := -m) (a := a) (b := b) hc
    (fun x hx r hr => (hd x hx).liminf_right_slope_le hr) (le_refl _)
    (by intro x hx; simp only [zero_mul, zero_add]; exact hm x hx) b ⟨hab, le_refl _⟩
  rw [gronwallBound_K0] at g
  linarith

/-- Lyapunov convergence without LaSalle or integrals: `w ≥ 0`, `w' ≤ -κ g`, `g ≥ 0` Lipschitz
on `[T,∞)` imply `g → 0`. -/
theorem tendsto_zero_of_lyap {w w' g : ℝ → ℝ} {T κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hwc : ContinuousOn w (Ici T))
    (hw : ∀ t, T ≤ t → HasDerivWithinAt w (w' t) (Ici t) t)
    (hdec : ∀ t, T ≤ t → w' t ≤ -κ * g t) (hg0 : ∀ t, T ≤ t → 0 ≤ g t)
    (hlb : ∀ t, T ≤ t → 0 ≤ w t)
    (hLip : ∀ s t, T ≤ s → T ≤ t → |g s - g t| ≤ L * |s - t|) :
    Tendsto g atTop (𝓝 0) := by
  -- w is antitone on [T, ∞)
  have anti : ∀ s t, T ≤ s → s ≤ t → w t ≤ w s := by
    intro s t hs hst
    have := drop_of_deriv_le (m := 0) hst (hwc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs)))
      (fun x hx => hw x (le_trans hs hx.1))
      (fun x hx => by
        have := hdec x (le_trans hs hx.1); have := hg0 x (le_trans hs hx.1); nlinarith)
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra hcon
  push Not at hcon
  -- infinitely often g ≥ ε; each time w drops by at least κ (ε/2) δ with δ = ε/(2L)
  set δ := ε / (2 * L) with hδ
  have hδpos : 0 < δ := by positivity
  set q := κ * (ε / 2) * δ with hq
  have hqpos : 0 < q := by positivity
  -- one bump: for any s ≥ T there is t ≥ s with w (t + δ) ≤ w s - q
  have bump : ∀ s, T ≤ s → w (s + 0) - q ≥ 0 → ∃ t, s ≤ t ∧ w (t + δ) ≤ w s - q := by
    intro s hs _
    obtain ⟨t, hts, hgt⟩ := hcon (max s T)
    have hTt : T ≤ t := le_trans (le_max_right _ _) hts
    have hst : s ≤ t := le_trans (le_max_left _ _) hts
    refine ⟨t, hst, ?_⟩
    have hgt' : ε ≤ g t := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 t hTt)] at hgt; exact hgt
    have hdrop := drop_of_deriv_le (a := t) (b := t + δ) (m := κ * (ε / 2)) (by linarith)
      (hwc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hTt)))
      (fun x hx => hw x (le_trans hTt hx.1))
      (by
        intro x hx
        have hTx : T ≤ x := le_trans hTt hx.1
        have hl := hLip x t hTx hTt
        have hxt : |x - t| ≤ δ := by
          rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
        have : L * |x - t| ≤ ε / 2 := by
          calc L * |x - t| ≤ L * δ := by gcongr
            _ = ε / 2 := by rw [hδ]; field_simp
        have hgx : ε / 2 ≤ g x := by
          have := abs_sub_le_iff.mp hl; linarith [this.2]
        have := hdec x hTx
        nlinarith)
    have := anti s t hs hst
    have e : κ * (ε / 2) * (t + δ - t) = q := by rw [hq]; ring
    linarith
  -- iterate n times to push w below 0
  have iter : ∀ n : ℕ, ∃ s, T ≤ s ∧ w s ≤ w T - n * q := by
    intro n
    induction n with
    | zero => exact ⟨T, le_refl _, by simp⟩
    | succ n ih =>
      obtain ⟨s, hs, hws⟩ := ih
      by_cases hpos : w (s + 0) - q ≥ 0
      · obtain ⟨t, hst, hwt⟩ := bump s hs hpos
        refine ⟨t + δ, by linarith, ?_⟩
        push_cast; linarith
      · exfalso
        obtain ⟨t, hst, hwt⟩ := hcon (max s T)
        -- w s < q, but a bump from s still drops w by q, below zero
        have hTt : T ≤ t := le_trans (le_max_right _ _) hst
        have hgt' : ε ≤ g t := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hg0 t hTt)] at hwt; exact hwt
        have hdrop := drop_of_deriv_le (a := t) (b := t + δ) (m := κ * (ε / 2)) (by linarith)
          (hwc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hTt)))
          (fun x hx => hw x (le_trans hTt hx.1))
          (by
            intro x hx
            have hTx : T ≤ x := le_trans hTt hx.1
            have hl := hLip x t hTx hTt
            have hxt : |x - t| ≤ δ := by
              rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2]
            have : L * |x - t| ≤ ε / 2 := by
              calc L * |x - t| ≤ L * δ := by gcongr
                _ = ε / 2 := by rw [hδ]; field_simp
            have hgx : ε / 2 ≤ g x := by
              have := abs_sub_le_iff.mp hl; linarith [this.2]
            have := hdec x hTx
            nlinarith)
        have h1 := anti s t hs (le_trans (le_max_left _ _) hst)
        have h2 := hlb (t + δ) (by linarith)
        have e : κ * (ε / 2) * (t + δ - t) = q := by rw [hq]; ring
        simp only [add_zero] at hpos
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (w T / q)
  obtain ⟨s, hs, hws⟩ := iter n
  have := hlb s hs
  have : w T < n * q := by rwa [div_lt_iff₀ hqpos] at hn
  linarith

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
