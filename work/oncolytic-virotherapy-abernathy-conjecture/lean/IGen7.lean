import Mathlib
import «Defs»
import «Elementary»
import «Cuts2»
import «Chain»
import «Cuts7»
import «IGen»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

noncomputable section

namespace IGen

open Aux

theorem vmono (n b Ik : ℝ) (hb : n ≤ b) :
    (n + α * δI * Ik) / δV + 1 / 1000000 ≤ (b + α * δI * Ik) / δV + 1 / 1000000 := by
  have hδV : (0:ℝ) < δV := by norm_num [δV]
  have := div_le_div_of_nonneg_right (by linarith : n + α * δI * Ik ≤ b + α * δI * Ik) hδV.le
  linarith

/-- One step of the C7 chain: `I ≤ Ik` ⟹ `V ≤ Vk` ⟹ (C5 at `λ`) ⟹ (C7) `I ≤ Inext`. -/
theorem c7step (n b : ℝ) (hb : n ≤ b) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t)
    (Uc Ik Vk lam Inext : ℝ) (hUc : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ Uc)
    (hI : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t ≤ Ik)
    (hVk : (b + α * δI * Ik) / δV + 1 / 1000000 ≤ Vk)
    (hlam : 0 < lam) (hcl : δE * lam < c)
    (h1 : γ * lam * (lam * Uc * Vk / (c - δE * lam)) + γ * (1 / 10000) - δI ≤ 2 * (γ * lam) * Inext)
    (h2 : 0 < γ * lam * Inext ^ 2 - (γ * lam * (lam * Uc * Vk / (c - δE * lam)) + γ * (1 / 10000) - δI) * Inext
      - Uc * Vk) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t ≤ Inext := by
  obtain ⟨T1, hT1, hI'⟩ := hI
  obtain ⟨T2, hT2, hV⟩ := cut_Vcap I V n α δI δV Ik (1 / 1000000) T1 (by norm_num [α, δI])
    (by norm_num [δV]) (by norm_num) hT1 (fun t ht => (hsol t ht).2.2.2) hI'
  have hV' : ∀ t, T2 ≤ t → V t ≤ Vk := fun t ht => le_trans (hV t ht) (le_trans (vmono n b Ik hb) hVk)
  obtain ⟨T3, hT3, hb3⟩ := ev_and hUc ⟨T2, hT2, hV'⟩
  obtain ⟨T4, hT4, h5⟩ := cut_C5 U I E V γ δI c δE lam Uc Vk (1 / 10000) T3
    (by norm_num [γ]) (by norm_num [δI]) (by norm_num [δE]) hlam hcl (by norm_num) hT3
    (fun t ht => (hsol t ht).2.1) (fun t ht => (hsol t ht).2.2.1) hU0 hI0 hE0 hV0
    (fun t ht => (hb3 t ht).1) (fun t ht => (hb3 t ht).2)
  obtain ⟨T5, hT5, hb5⟩ := ev_and ⟨T3, hT3, fun t ht => hb3 t ht⟩ ⟨T4, hT4, h5⟩
  exact cut_C7 U I E V γ δI lam (lam * Uc * Vk / (c - δE * lam)) (1 / 10000) Uc Vk Inext _ T5
    (by norm_num [γ]) hlam.le h2 hT5 (fun t ht => (hsol t ht).2.1) hU0 hI0 hV0
    (fun t ht => (hb5 t ht).1.1) (fun t ht => (hb5 t ht).1.2) (fun t ht => (hb5 t ht).2) h1 le_rfl

end IGen

end

end Bio.oncolytic_virotherapy_abernathy_conjecture
