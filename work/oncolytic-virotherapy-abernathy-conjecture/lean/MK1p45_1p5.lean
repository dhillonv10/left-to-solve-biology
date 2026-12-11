import Mathlib
import «Defs»
import «Elementary»
import «Cuts»
import «Cuts2»
import «Cuts3»
import «Chain»
import «Lyap»
import «Converge»
import «Positivity»
import «Nonneg»
import «IGen»
import «Cuts7»
import «IGen7»
import «IGen4»
import «K1p45_1p5»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

noncomputable section

namespace MK1p45_1p5

open Aux IGen IGen4 K1p45_1p5

theorem br1 (n : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) : 0 < hp n (l1 n) := by
  have e : hp n (l1 n) = (((-61823431532371750164287573235957403217865323470830437863:ℝ)/388433982160219843750000000000000000000000000000000000000000)*n^2 + ((521111063666581746186191834171767734432604286419664141550062229:ℝ)/1109811377600628125000000000000000000000000000000000000000000000000)*n + ((-215145366181201747997948171423331759696403463182159455524503026070378543:ℝ)/621494371456351750000000000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l1]; ring
  rw [e]; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem br2 (n : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) : hp n (l2 n) < 0 := by
  have e : hp n (l2 n) = (((-61823431532371750164287573235957403217865323470830437863:ℝ)/388433982160219843750000000000000000000000000000000000000000)*n^2 + ((130245268398387648321472047444586128094956344298757368690047543:ℝ)/277452844400157031250000000000000000000000000000000000000000000000)*n + ((-13446636589749872944110012498174159371436793182021335841074877900519127:ℝ)/38843398216021984375000000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l2]; ring
  rw [e]; nlinarith [sq_nonneg (n - ((147471:ℝ)/100000))]

theorem exists_root (n : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) : ∃ p, l1 n ≤ p ∧ p ≤ l2 n ∧ hp n p = 0 := by
  have hle : l1 n ≤ l2 n := by simp only [l1, l2]; linarith
  have hc : Continuous (fun p => hp n p) := by unfold hp Us Vs Es; fun_prop
  obtain ⟨p, hp', hz⟩ := intermediate_value_Icc' hle hc.continuousOn ⟨(br2 n ha hb).le, (br1 n ha hb).le⟩
  exact ⟨p, hp'.1, hp'.2, hz⟩

theorem pbounds (n p : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) :
    ((661460293336136485189:ℝ)/10000000000000000000000000) ≤ p ∧ p ≤ ((166752212449251053863:ℝ)/2500000000000000000000000) := by
  simp only [l1, l2] at h1 h2; constructor <;> linarith

theorem equil (n p : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0) :
    IsPosEquilibrium n (Us n p) p (Es p) (Vs n p) := by
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  simp only [l1, l2] at h1 h2
  have hh' := hh
  simp only [hp] at hh'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Us, Vs, Es]; linarith
  · linarith
  · simp only [Es]; linarith
  · simp only [Vs]; linarith
  · simp only [Us, Es, Vs, γ, δI, c, δE, α, δV]; norm_num; ring
  · simp only [Us, Es, Vs, γ, δI, c, δE, α, δV] at hh' ⊢; norm_num at hh' ⊢; linear_combination hh'
  · simp only [Es, c, δE]; norm_num; ring
  · simp only [Vs, α, δI, δV]; norm_num; ring

set_option maxHeartbeats 4000000 in
theorem region (n : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      U t ≤ ((160953:ℝ)/200000) ∧ n / δV - 1 / 100000 ≤ V t ∧
      V t ≤ (n + α * δI * ((12779:ℝ)/250000)) / δV + 1 / 1000000 ∧ I t ≤ ((12779:ℝ)/250000) ∧
      I t + γ * E t ^ 2 / (2 * c) ≤ ((9757:ℝ)/31250) ∧
      139 * (V t - n / δE) - 1 / 10000 ≤ E t ∧
      U t + I t + (99 / 100 * δI / c) * E t ≤ 1 + 1 / 10000 ∧
      (∀ lam ∈ ({1, 3, 10, 30, 100, 300, 1000, 3000} : Finset ℝ),
        lam * (I t - lam * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * lam)) - E t ≤ 1 / 10000) := by
  have hn0 : (0:ℝ) ≤ n := by linarith
  have hU := fun t ht => (hsol t ht).1
  have hI := fun t ht => (hsol t ht).2.1
  have hE := fun t ht => (hsol t ht).2.2.1
  have hV := fun t ht => (hsol t ht).2.2.2
  obtain ⟨T1, hT1, hVlo⟩ := V_eventually_ge I V n α δI δV (1 / 100000) (by norm_num)
    (by norm_num [δV]) (by norm_num [α, δI]) hV hI0
  have hvlo : n / δV - 1 / 100000 ≤ 1 := by rw [eδV]; linarith
  obtain ⟨T2, hT2, hUc⟩ := cut_C0 U I E V (n / δV - 1 / 100000) (1 / 100000) T1 (by norm_num)
    hT1 hvlo hU hI0 hE0 hVlo
  have hUcap : 1 - (n / δV - 1 / 100000) + 1 / 100000 ≤ ((160953:ℝ)/200000) := by rw [eδV]; linarith
  have hUc' : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ ((160953:ℝ)/200000) :=
    ⟨T2, hT2, fun t ht => le_trans (hUc t ht) hUcap⟩
  obtain ⟨T3, hT3, hC2⟩ := cut_C2 U I E V γ δI c δE (99 / 100 * δI / c) (1 / 10000)
    (by norm_num [γ]) (by norm_num [δE]) (by norm_num [δI, c]) (by norm_num [δI, c])
    (by norm_num [δI, c]) (by norm_num) hU hI hE hU0 hI0 hE0
  have z0 : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → I t ≤ 10001 / 10000 := by
    refine ⟨T3, hT3, fun t ht => ?_⟩
    have := hC2 t ht; have u := hU0 t (le_trans hT3 ht); have e := hE0 t (le_trans hT3 ht)
    have : 0 ≤ (99 / 100 * δI / c) * E t := by
      apply mul_nonneg _ e; norm_num [δI, c]
    linarith

  have z1 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((10001:ℝ)/10000) ((6655037:ℝ)/500000) 300 ((33767593:ℝ)/100000000) hUc' z0
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z2 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((33767593:ℝ)/100000000) ((9255909:ℝ)/2000000) 300 ((4817571:ℝ)/31250000) hUc' z1
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z3 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((4817571:ℝ)/31250000) ((11113583:ℝ)/5000000) 300 ((93527597:ℝ)/1000000000) hUc' z2
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z4 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((93527597:ℝ)/1000000000) ((14280029:ℝ)/10000000) 300 ((70005307:ℝ)/1000000000) hUc' z3
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z5 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((70005307:ℝ)/1000000000) ((11197059:ℝ)/10000000) 300 ((5985029:ℝ)/100000000) hUc' z4
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z6 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((5985029:ℝ)/100000000) ((9866083:ℝ)/10000000) 300 ((55191021:ℝ)/1000000000) hUc' z5
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z7 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((55191021:ℝ)/1000000000) ((2313853:ℝ)/2500000) 300 ((26491801:ℝ)/500000000) hUc' z6
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z8 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((26491801:ℝ)/500000000) ((4483047:ℝ)/5000000) 300 ((6490079:ℝ)/125000000) hUc' z7
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z9 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((6490079:ℝ)/125000000) ((353071:ℝ)/400000) 300 ((51404601:ℝ)/1000000000) hUc' z8
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z10 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((51404601:ℝ)/1000000000) ((8759141:ℝ)/10000000) 300 ((12788271:ℝ)/250000000) hUc' z9
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z11 := c7step n ((3:ℝ)/2) hb U I E V hsol hU0 hI0 hE0 hV0 ((160953:ℝ)/200000) ((12788271:ℝ)/250000000) ((272693:ℝ)/312500) 300 ((12779:ℝ)/250000) hUc' z10
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have zF := z11
  obtain ⟨T4, hT4, hVc⟩ := cut_Vcap I V n α δI δV ((12779:ℝ)/250000) (1 / 1000000) _
    (by norm_num [α, δI]) (by norm_num [δV]) (by norm_num) zF.choose_spec.1 hV zF.choose_spec.2
  obtain ⟨T5, hT5, hC1⟩ := cut_C1 I E V c δE α δI δV n 139 (1 / 10000) (by norm_num [δE])
    (by norm_num) (by norm_num [α, δI, c]) (by norm_num [δE, δV]) (by norm_num) hE hV hI0 hV0
  have hVcap : (n + α * δI * ((12779:ℝ)/250000)) / δV + 1 / 1000000 ≤ ((872567:ℝ)/1000000) := by
    rw [eδV, eα, eδI]; linarith
  have hU5 : ∀ t, T2 ≤ t → U t ≤ ((160953:ℝ)/200000) := fun t ht => le_trans (hUc t ht) hUcap
  have hV5 : ∀ t, T4 ≤ t → V t ≤ ((872567:ℝ)/1000000) := fun t ht => le_trans (hVc t ht) hVcap
  obtain ⟨T6, hT6, hb6⟩ := ev_and ⟨T2, hT2, hU5⟩ ⟨T4, hT4, hV5⟩
  have C5 : ∀ lam : ℝ, 0 < lam → δE * lam < c →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
        lam * (I t - lam * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * lam)) - E t ≤ 1 / 10000 :=
    fun lam hl hcl => cut_C5 U I E V γ δI c δE lam ((160953:ℝ)/200000) ((872567:ℝ)/1000000) (1 / 10000) T6
      (by norm_num [γ]) (by norm_num [δI]) (by norm_num [δE]) hl hcl (by norm_num) hT6 hI hE
      hU0 hI0 hE0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  obtain ⟨S1, hS1, l1'⟩ := C5 1 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S2, hS2, l2'⟩ := C5 3 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S3, hS3, l3'⟩ := C5 10 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S4, hS4, l4'⟩ := C5 30 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S5, hS5, l5'⟩ := C5 100 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S6, hS6, l6'⟩ := C5 300 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S7, hS7, l7'⟩ := C5 1000 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S8, hS8, l8'⟩ := C5 3000 (by norm_num) (by norm_num [δE, c])
  obtain ⟨TZ, hTZ, hZ'⟩ := cut_C6 U I E V γ δI c δE (2 * δE) ((160953:ℝ)/200000) ((872567:ℝ)/1000000) (1 / 1000000) T6
    (by norm_num [γ]) (by norm_num [c]) (by norm_num [δE]) (by norm_num [δE, δI]) le_rfl (by norm_num) hT6
    hI hE hU0 hI0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  have hZc : (((160953:ℝ)/200000):ℝ) * ((872567:ℝ)/1000000) / (2 * δE) + 1 / 1000000 ≤ ((9757:ℝ)/31250) := by norm_num [δE]
  obtain ⟨TI, hTI, hIc⟩ := zF
  refine ⟨T1 + T2 + T3 + T4 + T5 + TZ + TI + S1 + S2 + S3 + S4 + S5 + S6 + S7 + S8, by positivity,
    fun t ht => ?_⟩
  refine ⟨hU5 t (by linarith), hVlo t (by linarith), hVc t (by linarith), hIc t (by linarith),
    le_trans (hZ' t (by linarith)) hZc,
    hC1 t (by linarith), hC2 t (by linarith), ?_⟩
  intro lam hlam
  simp only [Finset.mem_insert, Finset.mem_singleton] at hlam
  rcases hlam with h | h | h | h | h | h | h | h <;> subst h
  · exact l1' t (by linarith)
  · exact l2' t (by linarith)
  · exact l3' t (by linarith)
  · exact l4' t (by linarith)
  · exact l5' t (by linarith)
  · exact l6' t (by linarith)
  · exact l7' t (by linarith)
  · exact l8' t (by linarith)

theorem Geq0 (n p U I E V : ℝ) : G0 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((1:ℝ)*U) / ((503:ℝ)/625) := by
  simp only [G0, Us, Vs, Es]; ring

theorem Geq1 (n p U I E V : ℝ) : G1 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1:ℝ)*U + ((160953:ℝ)/200000)) / ((503:ℝ)/625) := by
  simp only [G1, Us, Vs, Es]; ring

theorem Geq2 (n p U I E V : ℝ) : G2 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((1:ℝ)*I) / ((639:ℝ)/12500) := by
  simp only [G2, Us, Vs, Es]; ring

theorem Geq3 (n p U I E V : ℝ) : G3 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1:ℝ)*I + ((12779:ℝ)/250000)) / ((639:ℝ)/12500) := by
  simp only [G3, Us, Vs, Es]; ring

theorem Geq4 (n p U I E V : ℝ) : G4 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((1:ℝ)*E) / ((4609:ℝ)/50) := by
  simp only [G4, Us, Vs, Es]; ring

theorem Geq5 (n p U I E V : ℝ) : G5 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1:ℝ)*E + ((57611:ℝ)/625)) / ((4609:ℝ)/50) := by
  simp only [G5, Us, Vs, Es]; ring

theorem Geq6 (n p U I E V : ℝ) : G6 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((1:ℝ)*V + ((-19800:ℝ)/148387)*n) / ((4363:ℝ)/5000) := by
  simp only [G6, Us, Vs, Es]; ring

theorem Geq7 (n p U I E V : ℝ) : G7 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1:ℝ)*V + ((872567:ℝ)/1000000)) / ((4363:ℝ)/5000) := by
  simp only [G7, Us, Vs, Es]; ring

theorem Geq8 (n p U I E V : ℝ) : G8 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((1:ℝ)*E + (-139:ℝ)*V + ((13900000:ℝ)/112903)*n + ((1:ℝ)/10000)) / (152:ℝ) := by
  simp only [G8, Us, Vs, Es]; ring

theorem Geq9 (n p U I E V : ℝ) : G9 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1:ℝ)*U + (-1:ℝ)*I + ((-31935519:ℝ)/135796000000)*E + ((10001:ℝ)/10000)) / ((1997:ℝ)/2000) := by
  simp only [G9, Us, Vs, Es]; ring

theorem Geq10 (n p U I E V : ℝ) : G10 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1:ℝ)*I + (1:ℝ)*E + ((137337231917:ℝ)/905231398000000)) / ((4609:ℝ)/50) := by
  simp only [G10, Us, Vs, Es]; ring

theorem Geq11 (n p U I E V : ℝ) : G11 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-3:ℝ)*I + (1:ℝ)*E + ((118115749643:ℝ)/208864814000000)) / ((4609:ℝ)/50) := by
  simp only [G11, Us, Vs, Es]; ring

theorem Geq12 (n p U I E V : ℝ) : G12 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-10:ℝ)*I + (1:ℝ)*E + ((47718646097:ℝ)/9045539800000)) / ((4609:ℝ)/50) := by
  simp only [G12, Us, Vs, Es]; ring

theorem Geq13 (n p U I E V : ℝ) : G13 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-30:ℝ)*I + (1:ℝ)*E + ((1266689632979:ℝ)/27091458200000)) / ((4609:ℝ)/50) := by
  simp only [G13, Us, Vs, Es]; ring

theorem Geq14 (n p U I E V : ℝ) : G14 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-100:ℝ)*I + (1:ℝ)*E + ((9364613983:ℝ)/17955596000)) / ((4609:ℝ)/50) := by
  simp only [G14, Us, Vs, Es]; ring

theorem Geq15 (n p U I E V : ℝ) : G15 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-300:ℝ)*I + (1:ℝ)*E + ((1264006968941:ℝ)/264817820000)) / ((4609:ℝ)/50) := by
  simp only [G15, Us, Vs, Es]; ring

theorem Geq16 (n p U I E V : ℝ) : G16 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1000:ℝ)*I + (1:ℝ)*E + ((58517718901:ℝ)/1037547500)) / ((4609:ℝ)/50) := by
  simp only [G16, Us, Vs, Es]; ring

theorem Geq17 (n p U I E V : ℝ) : G17 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-3000:ℝ)*I + (1:ℝ)*E + ((3159951727523:ℝ)/5096255000)) / ((6207:ℝ)/10) := by
  simp only [G17, Us, Vs, Es]; ring

theorem Geq18 (n p U I E V : ℝ) : G18 n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) = ((-1:ℝ)*I + ((-5:ℝ)/135796)*E^2 + ((67898000000000:ℝ)/12747087409)*p^2 + ((-45100198940226993646061309:ℝ)/63735437045000000000000000)*p + ((796049238060164457534560399820106305844850301599069:ℝ)/2549417481800000000000000000000000000000000000000000)) / ((391:ℝ)/1250) := by
  simp only [G18, Us, Vs, Es]; ring

set_option maxHeartbeats 4000000 in
theorem key_x (n p U I E V : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((160953:ℝ)/200000)) (r4 : n / δV - 1 / 100000 ≤ V) (r5 : V ≤ (n + α * δI * ((12779:ℝ)/250000)) / δV + 1 / 1000000) (rI : I ≤ ((12779:ℝ)/250000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((9757:ℝ)/31250)) (r7 : 139 * (V - n / δE) - 1 / 10000 ≤ E) (r8 : U + I + (99 / 100 * δI / c) * E ≤ 1 + 1 / 10000) (c5_0 : (1:ℝ) * (I - (1:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (1:ℝ))) - E ≤ 1 / 10000) (c5_1 : (3:ℝ) * (I - (3:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (3:ℝ))) - E ≤ 1 / 10000) (c5_2 : (10:ℝ) * (I - (10:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (10:ℝ))) - E ≤ 1 / 10000) (c5_3 : (30:ℝ) * (I - (30:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (30:ℝ))) - E ≤ 1 / 10000) (c5_4 : (100:ℝ) * (I - (100:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (100:ℝ))) - E ≤ 1 / 10000) (c5_5 : (300:ℝ) * (I - (300:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (300:ℝ))) - E ≤ 1 / 10000) (c5_6 : (1000:ℝ) * (I - (1000:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (1000:ℝ))) - E ≤ 1 / 10000) (c5_7 : (3000:ℝ) * (I - (3000:ℝ) * ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) / (c - δE * (3000:ℝ))) - E ≤ 1 / 10000) :
    tau * Ys ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) ≤ -Wd n p ((U - Us n p) / ((160953:ℝ)/200000)) ((I - p) / ((12779:ℝ)/250000)) ((E - Es p) / ((57611:ℝ)/625)) ((V - Vs n p) / ((872567:ℝ)/1000000)) := by
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  norm_num at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hEc : E ≤ ((57611:ℝ)/625) := by nlinarith
  have hEm := sq_nonneg (((1357960000:ℝ)/112903) * p - ((45100198940226993646061309:ℝ)/56451500000000000000000000))
  apply key n p _ _ _ _ ha hb h1 h2 hh (by rw [Geq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq18]; apply div_nonneg _ (by norm_num); linarith)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => P (a x) (b x) (c x) (d x)) (dP0 (a t) (b t) (c t) (d t) * a' + dP1 (a t) (b t) (c t) (d t) * b' + dP2 (a t) (b t) (c t) (d t) * c' + dP3 (a t) (b t) (c t) (d t) * d') s t := by
  have e : (fun x => P (a x) (b x) (c x) (d x)) = fun x => ((1616533553:ℝ)/125000000) * (d x * d x) + ((-2478917629:ℝ)/1000000000) * (d x * d x * d x) + ((58668288653:ℝ)/1000000000) * (d x * d x * d x * d x) + ((732348321:ℝ)/1000000000) * (c x * d x) + ((6702075217:ℝ)/500000000) * (c x * d x * d x) + ((-48607764627:ℝ)/1000000000) * (c x * d x * d x * d x) + ((4361124479:ℝ)/500000000) * (c x * c x) + ((99999979429:ℝ)/1000000000) * (c x * c x * d x) + ((12499989879:ℝ)/125000000) * (c x * c x * d x * d x) + ((43520027339:ℝ)/500000000) * (c x * c x * c x) + ((-49999980233:ℝ)/500000000) * (c x * c x * c x * d x) + ((99999989073:ℝ)/1000000000) * (c x * c x * c x * c x) + ((-20626077179:ℝ)/1000000000) * (b x * d x) + ((19814692309:ℝ)/1000000000) * (b x * d x * d x) + ((136783871:ℝ)/25000000) * (b x * d x * d x * d x) + ((26912823977:ℝ)/1000000000) * (b x * c x) + ((104074341:ℝ)/25000000) * (b x * c x * d x) + ((-117533387:ℝ)/5000000) * (b x * c x * d x * d x) + ((4956931619:ℝ)/62500000) * (b x * c x * c x) + ((24574050277:ℝ)/1000000000) * (b x * c x * c x * d x) + ((-40719121371:ℝ)/1000000000) * (b x * c x * c x * c x) + ((47116855507:ℝ)/1000000000) * (b x * b x) + ((374124431:ℝ)/250000000) * (b x * b x * d x) + ((755405597:ℝ)/100000000) * (b x * b x * d x * d x) + ((-11846161313:ℝ)/1000000000) * (b x * b x * c x) + ((-562358201:ℝ)/62500000) * (b x * b x * c x * d x) + ((15417863111:ℝ)/1000000000) * (b x * b x * c x * c x) + ((3918513261:ℝ)/1000000000) * (b x * b x * b x) + ((-293338431:ℝ)/200000000) * (b x * b x * b x * d x) + ((-1397323867:ℝ)/250000000) * (b x * b x * b x * c x) + ((1975306061:ℝ)/500000000) * (b x * b x * b x * b x) + ((869454701:ℝ)/250000000) * (a x * d x) + ((754103613:ℝ)/100000000) * (a x * d x * d x) + ((2443089817:ℝ)/1000000000) * (a x * d x * d x * d x) + ((-41561674323:ℝ)/1000000000) * (a x * c x) + ((-12598702803:ℝ)/1000000000) * (a x * c x * d x) + ((-14045285013:ℝ)/1000000000) * (a x * c x * d x * d x) + ((19999999069:ℝ)/200000000) * (a x * c x * c x) + ((6417378763:ℝ)/500000000) * (a x * c x * c x * d x) + ((-37294975249:ℝ)/1000000000) * (a x * c x * c x * c x) + ((-4186674007:ℝ)/62500000) * (a x * b x) + ((730896221:ℝ)/125000000) * (a x * b x * d x) + ((549280581:ℝ)/1000000000) * (a x * b x * d x * d x) + ((-16036011471:ℝ)/500000000) * (a x * b x * c x) + ((-607738031:ℝ)/125000000) * (a x * b x * c x * d x) + ((216282029:ℝ)/31250000) * (a x * b x * c x * c x) + ((2181176741:ℝ)/500000000) * (a x * b x * b x) + ((-631371:ℝ)/800000) * (a x * b x * b x * d x) + ((-4581852699:ℝ)/1000000000) * (a x * b x * b x * c x) + ((-63724903:ℝ)/200000000) * (a x * b x * b x * b x) + ((249999999:ℝ)/2500000) * (a x * a x) + ((-203144913:ℝ)/12500000) * (a x * a x * d x) + ((142308901:ℝ)/10000000) * (a x * a x * d x * d x) + ((-27916737111:ℝ)/1000000000) * (a x * a x * c x) + ((-145153251:ℝ)/40000000) * (a x * a x * c x * d x) + ((12746950533:ℝ)/1000000000) * (a x * a x * c x * c x) + ((-3414509903:ℝ)/250000000) * (a x * a x * b x) + ((688431857:ℝ)/200000000) * (a x * a x * b x * d x) + ((-95818461:ℝ)/20000000) * (a x * a x * b x * c x) + ((655735369:ℝ)/125000000) * (a x * a x * b x * b x) + ((13400530629:ℝ)/1000000000) * (a x * a x * a x) + ((249048087:ℝ)/100000000) * (a x * a x * a x * d x) + ((-3830081359:ℝ)/1000000000) * (a x * a x * a x * c x) + ((-121490479:ℝ)/1000000000) * (a x * a x * a x * b x) + ((3494152381:ℝ)/1000000000) * (a x * a x * a x * a x) := by
    funext x; simp only [P]; ring
  rw [e]
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((hd.mul hd).const_mul ((1616533553:ℝ)/125000000)).add (((hd.mul hd).mul hd).const_mul ((-2478917629:ℝ)/1000000000))).add ((((hd.mul hd).mul hd).mul hd).const_mul ((58668288653:ℝ)/1000000000))).add ((hc.mul hd).const_mul ((732348321:ℝ)/1000000000))).add (((hc.mul hd).mul hd).const_mul ((6702075217:ℝ)/500000000))).add ((((hc.mul hd).mul hd).mul hd).const_mul ((-48607764627:ℝ)/1000000000))).add ((hc.mul hc).const_mul ((4361124479:ℝ)/500000000))).add (((hc.mul hc).mul hd).const_mul ((99999979429:ℝ)/1000000000))).add ((((hc.mul hc).mul hd).mul hd).const_mul ((12499989879:ℝ)/125000000))).add (((hc.mul hc).mul hc).const_mul ((43520027339:ℝ)/500000000))).add ((((hc.mul hc).mul hc).mul hd).const_mul ((-49999980233:ℝ)/500000000))).add ((((hc.mul hc).mul hc).mul hc).const_mul ((99999989073:ℝ)/1000000000))).add ((hb.mul hd).const_mul ((-20626077179:ℝ)/1000000000))).add (((hb.mul hd).mul hd).const_mul ((19814692309:ℝ)/1000000000))).add ((((hb.mul hd).mul hd).mul hd).const_mul ((136783871:ℝ)/25000000))).add ((hb.mul hc).const_mul ((26912823977:ℝ)/1000000000))).add (((hb.mul hc).mul hd).const_mul ((104074341:ℝ)/25000000))).add ((((hb.mul hc).mul hd).mul hd).const_mul ((-117533387:ℝ)/5000000))).add (((hb.mul hc).mul hc).const_mul ((4956931619:ℝ)/62500000))).add ((((hb.mul hc).mul hc).mul hd).const_mul ((24574050277:ℝ)/1000000000))).add ((((hb.mul hc).mul hc).mul hc).const_mul ((-40719121371:ℝ)/1000000000))).add ((hb.mul hb).const_mul ((47116855507:ℝ)/1000000000))).add (((hb.mul hb).mul hd).const_mul ((374124431:ℝ)/250000000))).add ((((hb.mul hb).mul hd).mul hd).const_mul ((755405597:ℝ)/100000000))).add (((hb.mul hb).mul hc).const_mul ((-11846161313:ℝ)/1000000000))).add ((((hb.mul hb).mul hc).mul hd).const_mul ((-562358201:ℝ)/62500000))).add ((((hb.mul hb).mul hc).mul hc).const_mul ((15417863111:ℝ)/1000000000))).add (((hb.mul hb).mul hb).const_mul ((3918513261:ℝ)/1000000000))).add ((((hb.mul hb).mul hb).mul hd).const_mul ((-293338431:ℝ)/200000000))).add ((((hb.mul hb).mul hb).mul hc).const_mul ((-1397323867:ℝ)/250000000))).add ((((hb.mul hb).mul hb).mul hb).const_mul ((1975306061:ℝ)/500000000))).add ((ha.mul hd).const_mul ((869454701:ℝ)/250000000))).add (((ha.mul hd).mul hd).const_mul ((754103613:ℝ)/100000000))).add ((((ha.mul hd).mul hd).mul hd).const_mul ((2443089817:ℝ)/1000000000))).add ((ha.mul hc).const_mul ((-41561674323:ℝ)/1000000000))).add (((ha.mul hc).mul hd).const_mul ((-12598702803:ℝ)/1000000000))).add ((((ha.mul hc).mul hd).mul hd).const_mul ((-14045285013:ℝ)/1000000000))).add (((ha.mul hc).mul hc).const_mul ((19999999069:ℝ)/200000000))).add ((((ha.mul hc).mul hc).mul hd).const_mul ((6417378763:ℝ)/500000000))).add ((((ha.mul hc).mul hc).mul hc).const_mul ((-37294975249:ℝ)/1000000000))).add ((ha.mul hb).const_mul ((-4186674007:ℝ)/62500000))).add (((ha.mul hb).mul hd).const_mul ((730896221:ℝ)/125000000))).add ((((ha.mul hb).mul hd).mul hd).const_mul ((549280581:ℝ)/1000000000))).add (((ha.mul hb).mul hc).const_mul ((-16036011471:ℝ)/500000000))).add ((((ha.mul hb).mul hc).mul hd).const_mul ((-607738031:ℝ)/125000000))).add ((((ha.mul hb).mul hc).mul hc).const_mul ((216282029:ℝ)/31250000))).add (((ha.mul hb).mul hb).const_mul ((2181176741:ℝ)/500000000))).add ((((ha.mul hb).mul hb).mul hd).const_mul ((-631371:ℝ)/800000))).add ((((ha.mul hb).mul hb).mul hc).const_mul ((-4581852699:ℝ)/1000000000))).add ((((ha.mul hb).mul hb).mul hb).const_mul ((-63724903:ℝ)/200000000))).add ((ha.mul ha).const_mul ((249999999:ℝ)/2500000))).add (((ha.mul ha).mul hd).const_mul ((-203144913:ℝ)/12500000))).add ((((ha.mul ha).mul hd).mul hd).const_mul ((142308901:ℝ)/10000000))).add (((ha.mul ha).mul hc).const_mul ((-27916737111:ℝ)/1000000000))).add ((((ha.mul ha).mul hc).mul hd).const_mul ((-145153251:ℝ)/40000000))).add ((((ha.mul ha).mul hc).mul hc).const_mul ((12746950533:ℝ)/1000000000))).add (((ha.mul ha).mul hb).const_mul ((-3414509903:ℝ)/250000000))).add ((((ha.mul ha).mul hb).mul hd).const_mul ((688431857:ℝ)/200000000))).add ((((ha.mul ha).mul hb).mul hc).const_mul ((-95818461:ℝ)/20000000))).add ((((ha.mul ha).mul hb).mul hb).const_mul ((655735369:ℝ)/125000000))).add (((ha.mul ha).mul ha).const_mul ((13400530629:ℝ)/1000000000))).add ((((ha.mul ha).mul ha).mul hd).const_mul ((249048087:ℝ)/100000000))).add ((((ha.mul ha).mul ha).mul hc).const_mul ((-3830081359:ℝ)/1000000000))).add ((((ha.mul ha).mul ha).mul hb).const_mul ((-121490479:ℝ)/1000000000))).add ((((ha.mul ha).mul ha).mul ha).const_mul ((3494152381:ℝ)/1000000000))).congr_deriv (by simp only [dP0, dP1, dP2, dP3, Pi.mul_apply]; ring)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_lb (su si se sv : ℝ) (h1 : |su| ≤ 1) (h2 : |si| ≤ 1) (h3 : |se| ≤ 1) (h4 : |sv| ≤ 1) :
    -((1569375152779:ℝ)/1000000000) ≤ P su si se sv := by
  have t0 := term_lb_pos ((1616533553:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 0 0 0 2 h1 h2 h3 h4)
  have t1 := term_lb_neg ((-2478917629:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 0 3 h1 h2 h3 h4)
  have t2 := term_lb_pos ((58668288653:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 0 4 h1 h2 h3 h4)
  have t3 := term_lb_pos ((732348321:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 1 1 h1 h2 h3 h4)
  have t4 := term_lb_pos ((6702075217:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 0 1 2 h1 h2 h3 h4)
  have t5 := term_lb_neg ((-48607764627:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 1 3 h1 h2 h3 h4)
  have t6 := term_lb_pos ((4361124479:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 0 2 0 h1 h2 h3 h4)
  have t7 := term_lb_pos ((99999979429:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 2 1 h1 h2 h3 h4)
  have t8 := term_lb_pos ((12499989879:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 0 0 2 2 h1 h2 h3 h4)
  have t9 := term_lb_pos ((43520027339:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 0 3 0 h1 h2 h3 h4)
  have t10 := term_lb_neg ((-49999980233:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 0 3 1 h1 h2 h3 h4)
  have t11 := term_lb_pos ((99999989073:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 4 0 h1 h2 h3 h4)
  have t12 := term_lb_neg ((-20626077179:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 0 1 h1 h2 h3 h4)
  have t13 := term_lb_pos ((19814692309:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 0 2 h1 h2 h3 h4)
  have t14 := term_lb_pos ((136783871:ℝ)/25000000) _ (by norm_num) (mono_le su si se sv 0 1 0 3 h1 h2 h3 h4)
  have t15 := term_lb_pos ((26912823977:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 1 0 h1 h2 h3 h4)
  have t16 := term_lb_pos ((104074341:ℝ)/25000000) _ (by norm_num) (mono_le su si se sv 0 1 1 1 h1 h2 h3 h4)
  have t17 := term_lb_neg ((-117533387:ℝ)/5000000) _ (by norm_num) (mono_le su si se sv 0 1 1 2 h1 h2 h3 h4)
  have t18 := term_lb_pos ((4956931619:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 0 1 2 0 h1 h2 h3 h4)
  have t19 := term_lb_pos ((24574050277:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 2 1 h1 h2 h3 h4)
  have t20 := term_lb_neg ((-40719121371:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 3 0 h1 h2 h3 h4)
  have t21 := term_lb_pos ((47116855507:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 2 0 0 h1 h2 h3 h4)
  have t22 := term_lb_pos ((374124431:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 2 0 1 h1 h2 h3 h4)
  have t23 := term_lb_pos ((755405597:ℝ)/100000000) _ (by norm_num) (mono_le su si se sv 0 2 0 2 h1 h2 h3 h4)
  have t24 := term_lb_neg ((-11846161313:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 2 1 0 h1 h2 h3 h4)
  have t25 := term_lb_neg ((-562358201:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 0 2 1 1 h1 h2 h3 h4)
  have t26 := term_lb_pos ((15417863111:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 2 2 0 h1 h2 h3 h4)
  have t27 := term_lb_pos ((3918513261:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 3 0 0 h1 h2 h3 h4)
  have t28 := term_lb_neg ((-293338431:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 0 3 0 1 h1 h2 h3 h4)
  have t29 := term_lb_neg ((-1397323867:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 3 1 0 h1 h2 h3 h4)
  have t30 := term_lb_pos ((1975306061:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 4 0 0 h1 h2 h3 h4)
  have t31 := term_lb_pos ((869454701:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 1 0 0 1 h1 h2 h3 h4)
  have t32 := term_lb_pos ((754103613:ℝ)/100000000) _ (by norm_num) (mono_le su si se sv 1 0 0 2 h1 h2 h3 h4)
  have t33 := term_lb_pos ((2443089817:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 0 3 h1 h2 h3 h4)
  have t34 := term_lb_neg ((-41561674323:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 1 0 h1 h2 h3 h4)
  have t35 := term_lb_neg ((-12598702803:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 1 1 h1 h2 h3 h4)
  have t36 := term_lb_neg ((-14045285013:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 1 2 h1 h2 h3 h4)
  have t37 := term_lb_pos ((19999999069:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 0 2 0 h1 h2 h3 h4)
  have t38 := term_lb_pos ((6417378763:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 0 2 1 h1 h2 h3 h4)
  have t39 := term_lb_neg ((-37294975249:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 3 0 h1 h2 h3 h4)
  have t40 := term_lb_neg ((-4186674007:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 1 1 0 0 h1 h2 h3 h4)
  have t41 := term_lb_pos ((730896221:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 1 1 0 1 h1 h2 h3 h4)
  have t42 := term_lb_pos ((549280581:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 0 2 h1 h2 h3 h4)
  have t43 := term_lb_neg ((-16036011471:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 1 1 0 h1 h2 h3 h4)
  have t44 := term_lb_neg ((-607738031:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 1 1 1 1 h1 h2 h3 h4)
  have t45 := term_lb_pos ((216282029:ℝ)/31250000) _ (by norm_num) (mono_le su si se sv 1 1 2 0 h1 h2 h3 h4)
  have t46 := term_lb_pos ((2181176741:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 2 0 0 h1 h2 h3 h4)
  have t47 := term_lb_neg ((-631371:ℝ)/800000) _ (by norm_num) (mono_le su si se sv 1 2 0 1 h1 h2 h3 h4)
  have t48 := term_lb_neg ((-4581852699:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 2 1 0 h1 h2 h3 h4)
  have t49 := term_lb_neg ((-63724903:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 3 0 0 h1 h2 h3 h4)
  have t50 := term_lb_pos ((249999999:ℝ)/2500000) _ (by norm_num) (mono_le su si se sv 2 0 0 0 h1 h2 h3 h4)
  have t51 := term_lb_neg ((-203144913:ℝ)/12500000) _ (by norm_num) (mono_le su si se sv 2 0 0 1 h1 h2 h3 h4)
  have t52 := term_lb_pos ((142308901:ℝ)/10000000) _ (by norm_num) (mono_le su si se sv 2 0 0 2 h1 h2 h3 h4)
  have t53 := term_lb_neg ((-27916737111:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 1 0 h1 h2 h3 h4)
  have t54 := term_lb_neg ((-145153251:ℝ)/40000000) _ (by norm_num) (mono_le su si se sv 2 0 1 1 h1 h2 h3 h4)
  have t55 := term_lb_pos ((12746950533:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 2 0 h1 h2 h3 h4)
  have t56 := term_lb_neg ((-3414509903:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 2 1 0 0 h1 h2 h3 h4)
  have t57 := term_lb_pos ((688431857:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 2 1 0 1 h1 h2 h3 h4)
  have t58 := term_lb_neg ((-95818461:ℝ)/20000000) _ (by norm_num) (mono_le su si se sv 2 1 1 0 h1 h2 h3 h4)
  have t59 := term_lb_pos ((655735369:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 2 2 0 0 h1 h2 h3 h4)
  have t60 := term_lb_pos ((13400530629:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 3 0 0 0 h1 h2 h3 h4)
  have t61 := term_lb_pos ((249048087:ℝ)/100000000) _ (by norm_num) (mono_le su si se sv 3 0 0 1 h1 h2 h3 h4)
  have t62 := term_lb_neg ((-3830081359:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 3 0 1 0 h1 h2 h3 h4)
  have t63 := term_lb_neg ((-121490479:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 3 1 0 0 h1 h2 h3 h4)
  have t64 := term_lb_pos ((3494152381:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 4 0 0 0 h1 h2 h3 h4)
  simp only [P]; linarith

theorem Ys_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => Ys (a x) (b x) (c x) (d x)) ((a' * a t + a t * a') + (b' * b t + b t * b') + (c' * c t + c t * c') + (d' * d t + d t * d')) s t := by
  have e : (fun x => Ys (a x) (b x) (c x) (d x)) = fun x => a x * a x + b x * b x + c x * c x + d x * d x := by
    funext x; simp only [Ys]; ring
  rw [e]
  exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add (hd.mul hd)).congr_deriv (by ring)

set_option maxHeartbeats 4000000 in
theorem bounds_at (n p U I E V : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((160953:ℝ)/200000)) (r4 : n / δV - 1 / 100000 ≤ V)
    (r5 : V ≤ (n + α * δI * ((12779:ℝ)/250000)) / δV + 1 / 1000000) (rI : I ≤ ((12779:ℝ)/250000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((9757:ℝ)/31250)) :
    |(U - Us n p) / ((160953:ℝ)/200000)| ≤ 1 ∧ |(I - p) / ((12779:ℝ)/250000)| ≤ 1 ∧ |(E - Es p) / ((57611:ℝ)/625)| ≤ 1 ∧ |(V - Vs n p) / ((872567:ℝ)/1000000)| ≤ 1 ∧
    |(U * (1 - I - U) - U * V - U * E) / ((160953:ℝ)/200000)| ≤ (96:ℝ) ∧
    |(U * V - γ * I * E - δI * I) / ((12779:ℝ)/250000)| ≤ (111:ℝ) ∧
    |(c * I - δE * E) / ((57611:ℝ)/625)| ≤ (10:ℝ) ∧
    |(n + α * δI * I - δV * V) / ((872567:ℝ)/1000000)| ≤ (16:ℝ) := by
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  simp only [l1, l2] at h1 h2
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 ⊢
  norm_num at r4 r5 r6 ⊢
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hI1 : I ≤ ((12779:ℝ)/250000) := rI
  have hE1 : E ≤ ((57611:ℝ)/625) := by nlinarith
  have hV1 : V ≤ ((872567:ℝ)/1000000) := by linarith
  have hV2 : 0 ≤ V := by linarith
  have hUs : 0 ≤ Us n p ∧ Us n p ≤ ((160953:ℝ)/200000) := by simp only [Us, Vs, Es]; constructor <;> linarith
  have hEs : 0 ≤ Es p ∧ Es p ≤ ((57611:ℝ)/625) := by simp only [Es]; constructor <;> linarith
  have hVs : 0 ≤ Vs n p ∧ Vs n p ≤ ((872567:ℝ)/1000000) ∧ V - Vs n p ≥ -((872567:ℝ)/1000000) := by simp only [Vs]; refine ⟨by linarith, by linarith, by linarith⟩
  have uI : U * I ≤ ((160953:ℝ)/200000) * ((12779:ℝ)/250000) := mul_le_mul r1 hI1 hI0 (by norm_num)
  have uU : U * U ≤ ((160953:ℝ)/200000) * ((160953:ℝ)/200000) := mul_le_mul r1 r1 hU0 (by norm_num)
  have uV : U * V ≤ ((160953:ℝ)/200000) * ((872567:ℝ)/1000000) := mul_le_mul r1 hV1 hV2 (by norm_num)
  have uE : U * E ≤ ((160953:ℝ)/200000) * ((57611:ℝ)/625) := mul_le_mul r1 hE1 hE0 (by norm_num)
  have iE : I * E ≤ ((12779:ℝ)/250000) * ((57611:ℝ)/625) := mul_le_mul hI1 hE1 hE0 (by norm_num)
  have p1 := mul_nonneg hU0 hI0; have p2 := mul_nonneg hU0 hU0
  have p3 := mul_nonneg hU0 hV2; have p4 := mul_nonneg hU0 hE0; have p5 := mul_nonneg hI0 hE0
  refine ⟨bound_div _ (-(Us n p)) (((160953:ℝ)/200000) - Us n p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-p) (((12779:ℝ)/250000) - p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-(Es p)) (((57611:ℝ)/625) - Es p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-((872567:ℝ)/1000000)) (((872567:ℝ)/1000000)) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem main (n : ℝ) (ha : ((29:ℝ)/20) ≤ n) (hb : n ≤ ((3:ℝ)/2)) :
    ∃ Us' Is Es' Vs' : ℝ, IsPosEquilibrium n Us' Is Es' Vs' ∧
      ∀ U I E V : ℝ → ℝ, IsSolution n U I E V →
        0 < U 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ V 0 →
        Tendsto U atTop (𝓝 Us') ∧ Tendsto I atTop (𝓝 Is) ∧
        Tendsto E atTop (𝓝 Es') ∧ Tendsto V atTop (𝓝 Vs') := by
  obtain ⟨p, hp1, hp2, hh⟩ := exists_root n ha hb
  refine ⟨Us n p, p, Es p, Vs n p, equil n p ha hb hp1 hp2 hh, ?_⟩
  intro U I E V hsol hU0 hI0 hE0 hV0
  have eq := equil n p ha hb hp1 hp2 hh
  have Uspos : 0 < Us n p := eq.1
  have hU := fun t ht => (hsol t ht).1
  have hI := fun t ht => (hsol t ht).2.1
  have hE := fun t ht => (hsol t ht).2.2.1
  have hV := fun t ht => (hsol t ht).2.2.2
  have cU : ContinuousOn U (Ici 0) := fun t ht => (hU t ht).continuousWithinAt
  have cI : ContinuousOn I (Ici 0) := fun t ht => (hI t ht).continuousWithinAt
  have cE : ContinuousOn E (Ici 0) := fun t ht => (hE t ht).continuousWithinAt
  have cV : ContinuousOn V (Ici 0) := fun t ht => (hV t ht).continuousWithinAt
  have Upos : ∀ t, 0 ≤ t → 0 < U t :=
    pos_of_linear_ode U (fun t => 1 - I t - U t - V t - E t)
      (((continuousOn_const.sub cI).sub cU).sub cV |>.sub cE)
      (fun t ht => (hU t ht).congr_deriv (by ring)) hU0
  have nn := Aux.IEV_nonneg γ δI c δE α δV n (by norm_num [γ]) (by norm_num [δI]) (by norm_num [c])
    (by norm_num [δE]) (by norm_num [α]) (by norm_num [δV]) (by linarith) U I E V hI hE hV cU
    (fun t ht => (Upos t ht).le) hI0 hE0 hV0
  obtain ⟨T, hT, hR⟩ := region n ha hb U I E V hsol (fun t ht => (Upos t ht).le) (fun t ht => (nn t ht).1)
    (fun t ht => (nn t ht).2.1) (fun t ht => (nn t ht).2.2)
  set su : ℝ → ℝ := fun t => (U t - Us n p) / ((160953:ℝ)/200000) with hsu
  set si : ℝ → ℝ := fun t => (I t - p) / ((12779:ℝ)/250000) with hsi
  set se : ℝ → ℝ := fun t => (E t - Es p) / ((57611:ℝ)/625) with hse
  set sv : ℝ → ℝ := fun t => (V t - Vs n p) / ((872567:ℝ)/1000000) with hsv
  have dsu := fun t ht => ((hU t ht).sub_const (Us n p)).div_const ((160953:ℝ)/200000)
  have dsi := fun t ht => ((hI t ht).sub_const p).div_const ((12779:ℝ)/250000)
  have dse := fun t ht => ((hE t ht).sub_const (Es p)).div_const ((57611:ℝ)/625)
  have dsv := fun t ht => ((hV t ht).sub_const (Vs n p)).div_const ((872567:ℝ)/1000000)
  have keyT : ∀ t, T ≤ t → tau * Ys (su t) (si t) (se t) (sv t) ≤ -Wd n p (su t) (si t) (se t) (sv t) := by
    intro t ht
    have t0 : 0 ≤ t := le_trans hT ht
    obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t ht
    exact key_x n p (U t) (I t) (E t) (V t) ha hb hp1 hp2 hh (Upos t t0).le (nn t t0).1 (nn t t0).2.1
      h1 h2 h3 hI' h4 h5 h6 (h7 1 (by simp)) (h7 3 (by simp)) (h7 10 (by simp)) (h7 30 (by simp))
      (h7 100 (by simp)) (h7 300 (by simp)) (h7 1000 (by simp)) (h7 3000 (by simp))
  set w : ℝ → ℝ := fun t => (U t - Us n p - Us n p * Real.log (U t / Us n p)) +
    (P (su t) (si t) (se t) (sv t) + ((1569375152779:ℝ)/1000000000)) with hw
  have dw : ∀ t, 0 ≤ t → HasDerivWithinAt w (Wd n p (su t) (si t) (se t) (sv t)) (Ici 0) t := by
    intro t ht
    have h1 := Aux.vol_hasDeriv (hU t ht) (Upos t ht) Uspos
    have h2 := (P_hasDeriv (dsu t ht) (dsi t ht) (dse t ht) (dsv t ht)).add_const ((1569375152779:ℝ)/1000000000)
    refine (h1.add h2).congr_deriv ?_
    have hne : U t ≠ 0 := (Upos t ht).ne'
    simp only [hsu, hsi, hse, hsv, Wd, Us, Es, Vs, γ, δI, c, δE, α, δV]
    field_simp
    ring
  have hwc : ContinuousOn w (Ici T) := fun t ht =>
    ((dw t (le_trans hT ht)).continuousWithinAt).mono (Ici_subset_Ici.mpr hT)
  have hwd : ∀ t, T ≤ t → HasDerivWithinAt w (Wd n p (su t) (si t) (se t) (sv t)) (Ici t) t :=
    fun t ht => (dw t (le_trans hT ht)).mono (Ici_subset_Ici.mpr (le_trans hT ht))
  set g : ℝ → ℝ := fun t => Ys (su t) (si t) (se t) (sv t) with hg
  have hdec : ∀ t, T ≤ t → Wd n p (su t) (si t) (se t) (sv t) ≤ -tau * g t :=
    fun t ht => by have := keyT t ht; simp only [hg]; linarith
  have hg0 : ∀ t, T ≤ t → 0 ≤ g t := fun t _ => by simp only [hg, Ys]; positivity
  have hlb : ∀ t, T ≤ t → 0 ≤ w t := fun t ht => by
    have t0 : 0 ≤ t := le_trans hT ht
    obtain ⟨h1, h2, h3, hI', h4, -, -, -⟩ := hR t ht
    obtain ⟨b1, b2, b3, b4, -, -, -, -⟩ := bounds_at n p (U t) (I t) (E t) (V t) ha hb hp1 hp2
      (Upos t t0).le (nn t t0).1 (nn t t0).2.1 h1 h2 h3 hI' h4
    have := Aux.vol_nonneg (Upos t t0) Uspos
    have := P_lb (su t) (si t) (se t) (sv t) b1 b2 b3 b4
    simp only [hw]; linarith
  set FU : ℝ → ℝ := fun t => (U t * (1 - I t - U t) - U t * V t - U t * E t) / ((160953:ℝ)/200000) with hFU
  set FI : ℝ → ℝ := fun t => (U t * V t - γ * I t * E t - δI * I t) / ((12779:ℝ)/250000) with hFI
  set FE : ℝ → ℝ := fun t => (c * I t - δE * E t) / ((57611:ℝ)/625) with hFE
  set FV : ℝ → ℝ := fun t => (n + α * δI * I t - δV * V t) / ((872567:ℝ)/1000000) with hFV
  have hLip := Aux.lip_of_deriv_bound (g := g) (T := T)
      (g' := fun t => (FU t * su t + su t * FU t) + (FI t * si t + si t * FI t) +
        (FE t * se t + se t * FE t) + (FV t * sv t + sv t * FV t))
      (L := 2 * (96:ℝ) + 2 * (111:ℝ) + 2 * (10:ℝ) + 2 * (16:ℝ))
      (fun t ht => Ys_hasDeriv ((dsu t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsi t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dse t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsv t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT)))
      (fun t ht => by
        have t0 : 0 ≤ t := le_trans hT ht
        obtain ⟨h1, h2, h3, hI', h4, -, -, -⟩ := hR t ht
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bounds_at n p (U t) (I t) (E t) (V t) ha hb hp1 hp2
          (Upos t t0).le (nn t t0).1 (nn t t0).2.1 h1 h2 h3 hI' h4
        have a1 := abs_term 1 (su t) (FU t) (96:ℝ) (by norm_num) b1 b5
        have a2 := abs_term 1 (si t) (FI t) (111:ℝ) (by norm_num) b2 b6
        have a3 := abs_term 1 (se t) (FE t) (10:ℝ) (by norm_num) b3 b7
        have a4 := abs_term 1 (sv t) (FV t) (16:ℝ) (by norm_num) b4 b8
        simp only [one_mul] at a1 a2 a3 a4
        have s1 := abs_add_le ((FU t * su t + su t * FU t) + (FI t * si t + si t * FI t) +
          (FE t * se t + se t * FE t)) (FV t * sv t + sv t * FV t)
        have s2 := abs_add_le ((FU t * su t + su t * FU t) + (FI t * si t + si t * FI t))
          (FE t * se t + se t * FE t)
        have s3 := abs_add_le (FU t * su t + su t * FU t) (FI t * si t + si t * FI t)
        show |_| ≤ _
        linarith)
  have hgT := Aux.tendsto_zero_of_lyap (w := w) (g := g) (κ := tau)
    (by simp only [tau]; norm_num) (by norm_num) hwc hwd hdec hg0 hlb hLip
  have tsu : Tendsto su atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (si t), sq_nonneg (se t), sq_nonneg (sv t)]) hgT
  have tsi : Tendsto si atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (su t), sq_nonneg (se t), sq_nonneg (sv t)]) hgT
  have tse : Tendsto se atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (si t), sq_nonneg (su t), sq_nonneg (sv t)]) hgT
  have tsv : Tendsto sv atTop (𝓝 0) := tendsto_of_sq (k := 1) (T := 0)
    (by norm_num) (fun t _ => by simp only [hg, Ys]; nlinarith [sq_nonneg (si t), sq_nonneg (se t), sq_nonneg (su t)]) hgT
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := (tendsto_const_nhds (x := Us n p)).add (tsu.const_mul ((160953:ℝ)/200000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsu]; field_simp; ring
  · have := (tendsto_const_nhds (x := p)).add (tsi.const_mul ((12779:ℝ)/250000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsi]; field_simp; ring
  · have := (tendsto_const_nhds (x := Es p)).add (tse.const_mul ((57611:ℝ)/625))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hse]; field_simp; ring
  · have := (tendsto_const_nhds (x := Vs n p)).add (tsv.const_mul ((872567:ℝ)/1000000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsv]; field_simp; ring

end MK1p45_1p5

end

end Bio.oncolytic_virotherapy_abernathy_conjecture
