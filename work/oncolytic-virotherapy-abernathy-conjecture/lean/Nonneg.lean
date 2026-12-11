import Mathlib

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.Aux

/-- `x ↦ (min x 0)^2` is differentiable with derivative `2 * min x 0`. -/
theorem hasDerivAt_negPartSq (x : ℝ) :
    HasDerivAt (fun y : ℝ => (min y 0) ^ 2) (2 * min x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have hev : (fun y : ℝ => (min y 0) ^ 2) =ᶠ[𝓝 x] fun y => y ^ 2 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [min_eq_left (le_of_lt hy)]
    rw [min_eq_left h.le]
    have := (hasDerivAt_pow 2 x)
    simp at this
    exact (this.congr_of_eventuallyEq hev).congr_deriv (by ring)
  · subst h
    simp only [min_self, mul_zero]
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, min_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, smul_zero]
    apply Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => h ^ 2)
    · apply Asymptotics.IsBigO.of_bound 1
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (sq_nonneg _), one_mul]
      rcases le_total y 0 with hy | hy
      · rw [min_eq_left hy]
      · rw [min_eq_right hy]; nlinarith [sq_nonneg y]
    · have := (Asymptotics.isLittleO_pow_id (n := 2) (by norm_num) : (fun x : ℝ => x ^ 2) =o[𝓝 0] fun x => x)
      exact this
  · have hev : (fun y : ℝ => (min y 0) ^ 2) =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [min_eq_right (le_of_lt hy)]; ring
    rw [min_eq_right h.le, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq hev

/-- Grönwall with zero data: a continuous `f ≥ 0`... we only need `f ≤ 0` from `f a ≤ 0` and `f' ≤ K f`. -/
theorem le_zero_of_deriv_le {f f' : ℝ → ℝ} {K a b : ℝ} (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x) (ha : f a ≤ 0)
    (bound : ∀ x ∈ Ico a b, f' x ≤ K * f x) : ∀ x ∈ Icc a b, f x ≤ 0 := by
  intro x hx
  have := le_gronwallBound_of_liminf_deriv_right_le (δ := 0) (ε := 0) hf
    (fun x hx r hr => (hf' x hx).liminf_right_slope_le hr) ha (by simpa using bound) x hx
  simpa [gronwallBound_ε0_δ0] using this

/-- Nonnegativity of `I, E, V` for any solution with `U ≥ 0`, `n ≥ 0` and nonnegative data:
the (I,E,V) system is linear with nonnegative off-diagonal coefficients and nonnegative forcing.
Proof: `f = Σ (min x 0)^2` satisfies `f' ≤ K f` on every `[0,T]`, `f 0 = 0`. -/
theorem IEV_nonneg (γ δI c δE α δV n : ℝ) (hγ : 0 ≤ γ) (hδI : 0 ≤ δI) (hc : 0 ≤ c) (hδE : 0 ≤ δE)
    (hα : 0 ≤ α) (hδV : 0 ≤ δV) (hn : 0 ≤ n) (U I E V : ℝ → ℝ)
    (hI : ∀ t, 0 ≤ t → HasDerivWithinAt I (U t * V t - γ * I t * E t - δI * I t) (Ici 0) t)
    (hE : ∀ t, 0 ≤ t → HasDerivWithinAt E (c * I t - δE * E t) (Ici 0) t)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt V (n + α * δI * I t - δV * V t) (Ici 0) t)
    (hUc : ContinuousOn U (Ici 0)) (hU : ∀ t, 0 ≤ t → 0 ≤ U t)
    (hI0 : 0 ≤ I 0) (hE0 : 0 ≤ E 0) (hV0 : 0 ≤ V 0) :
    ∀ t, 0 ≤ t → 0 ≤ I t ∧ 0 ≤ E t ∧ 0 ≤ V t := by
  intro T hT
  have hEc : ContinuousOn E (Ici 0) := fun t ht => (hE t ht).continuousWithinAt
  have hIc : ContinuousOn I (Ici 0) := fun t ht => (hI t ht).continuousWithinAt
  have hVc : ContinuousOn V (Ici 0) := fun t ht => (hV t ht).continuousWithinAt
  obtain ⟨BU, hBU⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (hUc.mono Icc_subset_Ici_self)
  obtain ⟨BE, hBE⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_bound_of_continuousOn
    (hEc.mono Icc_subset_Ici_self)
  set m : ℝ → ℝ := fun x => min x 0 with hm
  let f : ℝ → ℝ := fun t => m (I t) ^ 2 + m (E t) ^ 2 + m (V t) ^ 2
  let f' : ℝ → ℝ := fun t =>
    2 * m (I t) * (U t * V t - γ * I t * E t - δI * I t) + 2 * m (E t) * (c * I t - δE * E t)
      + 2 * m (V t) * (n + α * δI * I t - δV * V t)
  have hmc : Continuous m := continuous_id.min continuous_const
  have hfc : ContinuousOn f (Icc 0 T) := by
    have h1 := (hIc.mono (Icc_subset_Ici_self : Icc (0:ℝ) T ⊆ Ici 0))
    have h2 := (hEc.mono (Icc_subset_Ici_self : Icc (0:ℝ) T ⊆ Ici 0))
    have h3 := (hVc.mono (Icc_subset_Ici_self : Icc (0:ℝ) T ⊆ Ici 0))
    exact (((hmc.comp_continuousOn h1).pow 2).add ((hmc.comp_continuousOn h2).pow 2)).add
      ((hmc.comp_continuousOn h3).pow 2)
  have hderiv : ∀ x ∈ Ico 0 T, HasDerivWithinAt f (f' x) (Ici x) x := by
    intro x hx
    have sub : Ici x ⊆ Ici (0:ℝ) := Ici_subset_Ici.mpr hx.1
    have d1 := (hasDerivAt_negPartSq (I x)).comp_hasDerivWithinAt x ((hI x hx.1).mono sub)
    have d2 := (hasDerivAt_negPartSq (E x)).comp_hasDerivWithinAt x ((hE x hx.1).mono sub)
    have d3 := (hasDerivAt_negPartSq (V x)).comp_hasDerivWithinAt x ((hV x hx.1).mono sub)
    have := (d1.add d2).add d3
    exact this
  -- key facts about m
  have mle : ∀ x, m x ≤ 0 := fun x => min_le_right x 0
  have mlex : ∀ x, m x ≤ x := fun x => min_le_left x 0
  have mmul : ∀ x, m x * x = m x ^ 2 := by
    intro x; simp only [hm]
    rcases le_total x 0 with h | h
    · rw [min_eq_left h]; ring
    · rw [min_eq_right h]; ring
  set K : ℝ := 2 * (|BU| + 1) + 2 * (γ * |BE| + δI) + c + α * δI + 2 with hK
  have bound : ∀ x ∈ Ico 0 T, f' x ≤ K * f x := by
    intro x hx
    have hx' : x ∈ Icc 0 T := Ico_subset_Icc_self hx
    have bU : U x ≤ |BU| := by
      have := hBU x hx'; rw [Real.norm_eq_abs] at this
      exact le_trans (le_abs_self _) (this.trans (le_abs_self _))
    have bE : |E x| ≤ |BE| := by
      have := hBE x hx'; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
    have U0 := hU x hx.1
    set a := m (I x); set e := m (E x); set v := m (V x)
    have ha := mle (I x); have he := mle (E x); have hv := mle (V x)
    have haI := mlex (I x); have heE := mlex (E x); have hvV := mlex (V x)
    have h1 : a * (U x * V x) ≤ U x * (a * v) := by
      have : a * V x ≤ a * v := mul_le_mul_of_nonpos_left hvV ha
      nlinarith
    have h2 : a * (- γ * I x * E x - δI * I x) ≤ (γ * |BE| + δI) * a ^ 2 := by
      have hm' : a * I x = a ^ 2 := mmul (I x)
      have : a * (- γ * I x * E x - δI * I x) = (-(γ * E x) - δI) * a ^ 2 := by
        rw [← hm']; ring
      rw [this]
      have : -(γ * E x) ≤ γ * |BE| := by
        have := neg_abs_le (E x); nlinarith [abs_nonneg (E x)]
      have : 0 ≤ a ^ 2 := sq_nonneg a
      nlinarith
    have h3 : e * (c * I x) ≤ c * (e * a) := by
      have : e * I x ≤ e * a := mul_le_mul_of_nonpos_left haI he
      nlinarith
    have h4 : e * (- δE * E x) ≤ 0 := by
      have : e * E x = e ^ 2 := mmul (E x); nlinarith [sq_nonneg e]
    have h5 : v * (n + α * δI * I x - δV * V x) ≤ α * δI * (v * a) := by
      have : v * V x = v ^ 2 := mmul (V x)
      have : v * I x ≤ v * a := mul_le_mul_of_nonpos_left haI hv
      have : v * n ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hv hn
      have : 0 ≤ α * δI := mul_nonneg hα hδI
      nlinarith [sq_nonneg v]
    have hBU0 : 0 ≤ |BU| := abs_nonneg _
    have hfx : f x = a ^ 2 + e ^ 2 + v ^ 2 := rfl
    have hf'x : f' x = 2 * a * (U x * V x) + 2 * a * (- γ * I x * E x - δI * I x)
        + 2 * e * (c * I x) + 2 * e * (- δE * E x) + 2 * v * (n + α * δI * I x - δV * V x) := by
      simp only [f']; ring
    rw [hfx, hf'x, hK]
    have hav : 0 ≤ a * v := mul_nonneg_of_nonpos_of_nonpos ha hv
    have q1 : U x * (a * v) ≤ |BU| * (a ^ 2 + v ^ 2) / 2 := by
      have : U x * (a * v) ≤ |BU| * (a * v) := mul_le_mul_of_nonneg_right bU hav
      have h2 : a * v ≤ (a ^ 2 + v ^ 2) / 2 := by
        have : (a ^ 2 + v ^ 2) / 2 - a * v = (a - v) ^ 2 / 2 := by ring
        linarith [sq_nonneg (a - v)]
      have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg BU)
      linarith
    have q2 : c * (e * a) ≤ c * (e ^ 2 + a ^ 2) / 2 := by
      have : c * (e ^ 2 + a ^ 2) / 2 - c * (e * a) = c * (e - a) ^ 2 / 2 := by ring
      have := mul_nonneg hc (sq_nonneg (e - a)); linarith
    have q3 : α * δI * (v * a) ≤ α * δI * (v ^ 2 + a ^ 2) / 2 := by
      have : α * δI * (v ^ 2 + a ^ 2) / 2 - α * δI * (v * a) = α * δI * (v - a) ^ 2 / 2 := by ring
      have := mul_nonneg (mul_nonneg hα hδI) (sq_nonneg (v - a)); linarith
    have s1 : 0 ≤ a ^ 2 := sq_nonneg a
    have s2 : 0 ≤ e ^ 2 := sq_nonneg e
    have s3 : 0 ≤ v ^ 2 := sq_nonneg v
    have hg : 0 ≤ γ * |BE| + δI := by positivity
    have step1 : 2 * a * (U x * V x) + 2 * a * (- γ * I x * E x - δI * I x)
        + 2 * e * (c * I x) + 2 * e * (- δE * E x) + 2 * v * (n + α * δI * I x - δV * V x)
        ≤ |BU| * (a ^ 2 + v ^ 2) + 2 * (γ * |BE| + δI) * a ^ 2 + c * (e ^ 2 + a ^ 2)
          + α * δI * (v ^ 2 + a ^ 2) := by linarith
    have step2 : (2 * (|BU| + 1) + 2 * (γ * |BE| + δI) + c + α * δI + 2) * (a ^ 2 + e ^ 2 + v ^ 2)
        - (|BU| * (a ^ 2 + v ^ 2) + 2 * (γ * |BE| + δI) * a ^ 2 + c * (e ^ 2 + a ^ 2)
          + α * δI * (v ^ 2 + a ^ 2))
        = a ^ 2 * (|BU| + 4) + e ^ 2 * (2 * |BU| + 4 + 2 * (γ * |BE| + δI) + α * δI)
          + v ^ 2 * (|BU| + 4 + 2 * (γ * |BE| + δI) + c) := by ring
    have step3 : 0 ≤ a ^ 2 * (|BU| + 4) + e ^ 2 * (2 * |BU| + 4 + 2 * (γ * |BE| + δI) + α * δI)
          + v ^ 2 * (|BU| + 4 + 2 * (γ * |BE| + δI) + c) := by positivity
    linarith
  have hf0 : f 0 ≤ 0 := by
    simp only [f, hm, min_eq_right hI0, min_eq_right hE0, min_eq_right hV0]; norm_num
  have key := le_zero_of_deriv_le hfc hderiv hf0 bound T ⟨hT, le_refl T⟩
  have s1 := sq_nonneg (m (I T)); have s2 := sq_nonneg (m (E T)); have s3 := sq_nonneg (m (V T))
  have e1 : m (I T) = 0 := by
    have : m (I T) ^ 2 = 0 := by simp only [f] at key; linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have e2 : m (E T) = 0 := by
    have : m (E T) ^ 2 = 0 := by simp only [f] at key; linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have e3 : m (V T) = 0 := by
    have : m (V T) ^ 2 = 0 := by simp only [f] at key; linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  refine ⟨?_, ?_, ?_⟩
  · simpa [hm] using e1
  · simpa [hm] using e2
  · simpa [hm] using e3

end Bio.oncolytic_virotherapy_abernathy_conjecture.Aux
