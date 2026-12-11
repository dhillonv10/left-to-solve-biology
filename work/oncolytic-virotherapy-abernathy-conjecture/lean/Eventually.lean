import Mathlib

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- If `f` has right derivative `f'` on `[0,∞)` and `f' ≤ -δ` wherever `f ≥ b` (`δ > 0`), then
eventually `f ≤ b` for good. -/
theorem eventually_le_of_deriv_neg {f f' : ℝ → ℝ} {b δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (hneg : ∀ t, 0 ≤ t → b ≤ f t → f' t ≤ -δ) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → f t ≤ b := by
  have hc : ContinuousOn f (Ici 0) := fun t ht => (hf t ht).continuousWithinAt
  have hd : ∀ x, 0 ≤ x → HasDerivWithinAt f (f' x) (Ici x) x :=
    fun x hx => (hf x hx).mono (Ici_subset_Ici.mpr hx)
  -- Part 1: once at or below `b`, stays there.
  have stay : ∀ t0, 0 ≤ t0 → f t0 ≤ b → ∀ t1, t0 ≤ t1 → f t1 ≤ b := by
    intro t0 ht0 hb t1 ht01
    by_contra hgt
    rw [not_le] at hgt
    set S := {t ∈ Icc t0 t1 | f t ≤ b} with hS
    have hSc : IsClosed S := by
      have := (hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht0) :
        Icc t0 t1 ⊆ Ici 0)).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := b))
      convert this using 1
      ext t; simp [hS]
    have hSne : S.Nonempty := ⟨t0, ⟨le_refl _, ht01⟩, hb⟩
    have hSbdd : BddAbove S := ⟨t1, fun t ht => ht.1.2⟩
    set s := sSup S
    have hsS : s ∈ S := hSc.csSup_mem hSne hSbdd
    have hs1 : s < t1 := lt_of_le_of_ne hsS.1.2 (fun h => by rw [← h] at hgt; exact absurd hsS.2 (not_le.mpr hgt))
    have above : ∀ t ∈ Ioc s t1, b < f t := by
      intro t ht
      by_contra h; rw [not_lt] at h
      have : t ∈ S := ⟨⟨le_trans hsS.1.1 ht.1.le, ht.2⟩, h⟩
      exact absurd (le_csSup hSbdd this) (not_le.mpr ht.1)
    -- on [s, t1], f - f s has derivative ≤ 0
    have hs0 : 0 ≤ s := le_trans ht0 hsS.1.1
    have g := le_gronwallBound_of_liminf_deriv_right_le (f := fun t => f t - f s) (f' := f')
      (δ := 0) (K := 0) (ε := 0) (a := s) (b := t1)
      ((hc.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs0))).sub continuousOn_const)
      (fun x hx r hr => ((hd x (le_trans hs0 hx.1)).sub_const (f s)).liminf_right_slope_le hr)
      (by simp)
      (by
        intro x hx
        have hbx : b ≤ f x := by
          rcases eq_or_lt_of_le hx.1 with h | h
          · rw [← h]
            by_contra hlt; rw [not_le] at hlt
            have hcw : ContinuousWithinAt f (Ioc s t1) s :=
              ((hd s hs0).continuousWithinAt).mono (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)
            have hne : (𝓝[Ioc s t1] s).NeBot := by
              rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hs1.ne]; exact ⟨le_refl _, hs1.le⟩
            have : b ≤ f s := ge_of_tendsto hcw (eventually_nhdsWithin_of_forall
              (fun t ht => (above t ht).le))
            exact absurd this (not_le.mpr hlt)
          · exact (above x ⟨h, hx.2.le⟩).le
        have := hneg x (le_trans hs0 hx.1) hbx
        simp only [zero_mul, add_zero]; linarith)
      t1 ⟨hs1.le, le_refl _⟩
    simp [gronwallBound_ε0_δ0] at g
    linarith [hsS.2]
  -- Part 2: f reaches `b` before time `T`.
  refine ⟨max 0 ((f 0 - b) / δ + 1), le_max_left _ _, ?_⟩
  set T := max 0 ((f 0 - b) / δ + 1)
  have reach : ∃ t0, 0 ≤ t0 ∧ t0 ≤ T ∧ f t0 ≤ b := by
    by_contra hno
    push Not at hno
    have hT0 : 0 ≤ T := le_max_left _ _
    have g := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := f')
      (δ := f 0) (K := 0) (ε := -δ) (a := 0) (b := T)
      (hc.mono Icc_subset_Ici_self)
      (fun x hx r hr => (hd x hx.1).liminf_right_slope_le hr) (le_refl _)
      (by
        intro x hx
        have := hneg x hx.1 (hno x hx.1 hx.2.le).le
        simp only [zero_mul, zero_add]; linarith)
      T ⟨hT0, le_refl _⟩
    rw [gronwallBound_K0] at g
    have h1 := hno T hT0 (le_refl _)
    have h2 : (f 0 - b) / δ + 1 ≤ T := le_max_right _ _
    have h3 : f 0 - b < δ * T := by
      have : (f 0 - b) / δ < T := by linarith
      rwa [div_lt_iff₀ hδ, mul_comm] at this
    simp at g
    nlinarith
  obtain ⟨t0, ht0, ht0T, hb⟩ := reach
  intro t ht
  exact stay t0 ht0 hb t (le_trans ht0T ht)

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
