import Mathlib

open Set Filter Topology NNReal

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

/-- A function solving a scalar linear ODE `u' = g(t) u` on `[0,∞)` with continuous coefficient
and positive initial value stays positive. -/
theorem pos_of_linear_ode (u g : ℝ → ℝ) (hg : ContinuousOn g (Ici 0))
    (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (g t * u t) (Ici 0) t) (h0 : 0 < u 0) :
    ∀ t, 0 ≤ t → 0 < u t := by
  have hcont : ContinuousOn u (Ici 0) := fun t ht => (hu t ht).continuousWithinAt
  -- u never vanishes
  have hne : ∀ t, 0 ≤ t → u t ≠ 0 := by
    intro t1 ht1 hz
    have ht1pos : 0 < t1 := by
      rcases ht1.lt_or_eq with h | h
      · exact h
      · subst h; exact absurd hz h0.ne'
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t1)).exists_bound_of_continuousOn
      (hg.mono Icc_subset_Ici_self)
    have hlip : ∀ t ∈ Ioc (0:ℝ) t1,
        LipschitzOnWith (Real.toNNReal K) (fun x => g t * x) (univ : Set ℝ) := by
      intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hb : |g t| ≤ K := by simpa [Real.norm_eq_abs] using hK t (Ioc_subset_Icc_self ht)
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
      calc |g t| * |x - y| ≤ K * |x - y| := by gcongr
        _ ≤ (Real.toNNReal K : ℝ) * |x - y| := by gcongr; exact Real.le_coe_toNNReal K
    have key := ODE_solution_unique_of_mem_Icc_left (v := fun t x => g t * x)
      (s := fun _ => (univ : Set ℝ)) (f := u) (g := fun _ => (0:ℝ)) (a := 0) (b := t1)
      hlip (hcont.mono Icc_subset_Ici_self)
      (by
        intro t ht
        have hd := hu t (le_of_lt ht.1)
        have : HasDerivAt u (g t * u t) t :=
          hd.hasDerivAt (Ici_mem_nhds ht.1)
        exact this.hasDerivWithinAt)
      (fun _ _ => mem_univ _) continuousOn_const
      (by intro t _; simpa using (hasDerivWithinAt_const t (Iic t) (0:ℝ)))
      (fun _ _ => mem_univ _) hz
    have := key ⟨le_refl 0, ht1⟩
    simp at this
    exact absurd this h0.ne'
  intro t ht
  by_contra hneg
  rw [not_lt] at hneg
  -- intermediate value theorem on [0, t]
  have hIcc : ContinuousOn u (Icc 0 t) := hcont.mono Icc_subset_Ici_self
  obtain ⟨s, hs, hus⟩ := intermediate_value_Icc' ht hIcc ⟨hneg, h0.le⟩
  exact hne s hs.1 hus

end Bio.oncolytic_virotherapy_abernathy_conjecture
