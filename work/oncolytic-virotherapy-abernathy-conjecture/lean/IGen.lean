import Mathlib
import «Defs»
import «Elementary»
import «Cuts»
import «Cuts2»
import «Cuts3»
import «Chain»

/-! Generic (symbolic `n`) helpers for the interval theorems. -/

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

noncomputable section

namespace IGen

open Aux

theorem eγ : γ = 1 := rfl
theorem eδI : δI = (322581:ℝ)/100000 := by norm_num [δI]
theorem ec : c = (135796:ℝ)/10 := by norm_num [c]
theorem eδE : δE = (112903:ℝ)/100000 := by norm_num [δE]
theorem eα : α = (301451:ℝ)/10000 := by norm_num [α]
theorem eδV : δV = (741935:ℝ)/100000 := by norm_num [δV]

/-- The `Z`-step check is monotone in `n`: it suffices to check it at the right end `b`. -/
theorem mono_chk (n b Uc z z' : ℝ) (hb : n ≤ b) (hU : 0 ≤ Uc)
    (h : Uc * ((b + α * δI * z) / δV + 1 / 1000000) / (2 * δE) + 1 / 1000000 ≤ z') :
    Uc * ((n + α * δI * z) / δV + 1 / 1000000) / (2 * δE) + 1 / 1000000 ≤ z' := by
  have hδV : (0:ℝ) < δV := by norm_num [δV]
  have hδE : (0:ℝ) < 2 * δE := by norm_num [δE]
  have h1 : (n + α * δI * z) / δV ≤ (b + α * δI * z) / δV :=
    div_le_div_of_nonneg_right (by linarith) hδV.le
  have h2 : Uc * ((n + α * δI * z) / δV + 1 / 1000000) ≤ Uc * ((b + α * δI * z) / δV + 1 / 1000000) :=
    mul_le_mul_of_nonneg_left (by linarith) hU
  have h3 := div_le_div_of_nonneg_right h2 hδE.le
  linarith

theorem zstep (n b : ℝ) (hb : n ≤ b) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t)
    (Uc z z' : ℝ) (hUc0 : 0 ≤ Uc) (hUc : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ Uc)
    (hI : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t ≤ z)
    (hchk : Uc * ((b + α * δI * z) / δV + 1 / 1000000) / (2 * δE) + 1 / 1000000 ≤ z') :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t + γ * E t ^ 2 / (2 * c) ≤ z' := by
  obtain ⟨T1, hT1, hI⟩ := hI
  obtain ⟨T2, hT2, hV⟩ := cut_Vcap I V n α δI δV z (1 / 1000000) T1 (by norm_num [α, δI])
    (by norm_num [δV]) (by norm_num) hT1 (fun t ht => (hsol t ht).2.2.2) hI
  obtain ⟨T3, hT3, hb'⟩ := ev_and hUc ⟨T2, hT2, hV⟩
  obtain ⟨T4, hT4, hZ⟩ := cut_C6 U I E V γ δI c δE (2 * δE) Uc ((n + α * δI * z) / δV + 1 / 1000000)
    (1 / 1000000) T3 (by norm_num [γ]) (by norm_num [c]) (by norm_num [δE]) (by norm_num [δE, δI])
    le_rfl (by norm_num) hT3 (fun t ht => (hsol t ht).2.1) (fun t ht => (hsol t ht).2.2.1)
    hU0 hI0 hV0 (fun t ht => (hb' t ht).1) (fun t ht => (hb' t ht).2)
  exact ⟨T4, hT4, fun t ht => le_trans (hZ t ht) (mono_chk n b Uc z z' hb hUc0 hchk)⟩

theorem I_of_Z {I E : ℝ → ℝ} {z : ℝ} (h : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t + γ * E t ^ 2 / (2 * c) ≤ z) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t ≤ z := by
  obtain ⟨T, hT, h⟩ := h
  refine ⟨T, hT, fun t ht => ?_⟩
  have : 0 ≤ γ * E t ^ 2 / (2 * c) := by
    have := sq_nonneg (E t); simp only [γ, c]; positivity
  linarith [h t ht]

theorem abs_term (w a a' B : ℝ) (hw : 0 ≤ w) (ha : |a| ≤ 1) (ha' : |a'| ≤ B) :
    |w * (a' * a + a * a')| ≤ 2 * w * B := by
  have e : w * (a' * a + a * a') = 2 * w * (a' * a) := by ring
  rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg hw, abs_two]
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ha'
  have : |a'| * |a| ≤ B * 1 := mul_le_mul ha' ha (abs_nonneg _) hB
  have h2 : 0 ≤ 2 * w := by positivity
  nlinarith

theorem tendsto_of_sq {f g : ℝ → ℝ} {k T : ℝ} (hk : 0 < k) (h : ∀ t, T ≤ t → k * f t ^ 2 ≤ g t)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have h2 : Tendsto (fun t => f t ^ 2) atTop (𝓝 0) := by
    have hg' : Tendsto (fun t => g t / k) atTop (𝓝 0) := by simpa using hg.div_const k
    apply squeeze_zero' (Eventually.of_forall fun t => sq_nonneg (f t)) _ hg'
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [le_div_iff₀ hk]; linarith [h t ht]
  have h3 : Tendsto (fun t => |f t|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    simp only [Real.sqrt_zero] at this
    refine this.congr (fun t => ?_)
    simp [Function.comp, Real.sqrt_sq_eq_abs]
  exact (tendsto_zero_iff_abs_tendsto_zero f).mpr h3

theorem bound_div (x lo hi C : ℝ) (hC : 0 < C) (h1 : lo ≤ x) (h2 : x ≤ hi) (h3 : -C ≤ lo) (h4 : hi ≤ C) :
    |x / C| ≤ 1 := by
  rw [abs_le]; constructor
  · rw [le_div_iff₀ hC]; linarith
  · rw [div_le_iff₀ hC]; linarith

theorem bound_divB (x B C : ℝ) (hC : 0 < C) (h1 : -(B * C) ≤ x) (h2 : x ≤ B * C) : |x / C| ≤ B := by
  rw [abs_le]; constructor
  · rw [le_div_iff₀ hC]; linarith
  · rw [div_le_iff₀ hC]; linarith

end IGen

end

end Bio.oncolytic_virotherapy_abernathy_conjecture
