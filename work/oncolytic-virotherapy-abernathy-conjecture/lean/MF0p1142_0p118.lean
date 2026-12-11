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
import «StageAux»
import «SA1_0p03_0p118»
import «F0p1142_0p118»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

noncomputable section

namespace MF0p1142_0p118

open Aux IGen IGen4 F0p1142_0p118

theorem br1 (n : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) : 0 < hp n (l1 n) := by
  have e : hp n (l1 n) = (((-1116797953943146204665332429190263294024429799786915049:ℝ)/51282164136169824400000000000000000000000000000000000000)*n^2 + ((2269158651788439612492714063451037681792329163524870410346406553:ℝ)/448718936191485963500000000000000000000000000000000000000000000000)*n + ((-658411074993204421781802020837818485907766860203251662483060163865276463:ℝ)/2243594680957429817500000000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l1]; ring
  rw [e]; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem br2 (n : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) : hp n (l2 n) < 0 := by
  have e : hp n (l2 n) = (((-1116797953943146204665332429190263294024429799786915049:ℝ)/51282164136169824400000000000000000000000000000000000000)*n^2 + ((1134335705227354646180049520195333036374307042346853288830028623:ℝ)/224359468095742981750000000000000000000000000000000000000000000000)*n + ((-164609225975490746218443569124426076247438901920146276760839085756240703:ℝ)/560898670239357454375000000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l2]; ring
  rw [e]; nlinarith [sq_nonneg (n - ((1451:ℝ)/12500))]

theorem exists_root (n : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) : ∃ p, l1 n ≤ p ∧ p ≤ l2 n ∧ hp n p = 0 := by
  have hle : l1 n ≤ l2 n := by simp only [l1, l2]; linarith
  have hc : Continuous (fun p => hp n p) := by unfold hp Us Vs Es; fun_prop
  obtain ⟨p, hp', hz⟩ := intermediate_value_Icc' hle hc.continuousOn ⟨(br2 n ha hb).le, (br1 n ha hb).le⟩
  exact ⟨p, hp'.1, hp'.2, hz⟩

theorem pbounds (n p : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) :
    ((80071736623080340199:ℝ)/1000000000000000000000000) ≤ p ∧ p ≤ ((40040424125587969009:ℝ)/500000000000000000000000) := by
  simp only [l1, l2] at h1 h2; constructor <;> linarith

theorem equil (n p : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0) :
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
theorem region0 (n : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      U t ≤ ((996157:ℝ)/1000000) ∧ n / δV - 1 / 100000 ≤ V t ∧
      V t ≤ (n + α * δI * ((487811:ℝ)/10000000)) / δV + 1 / 1000000 ∧ I t ≤ ((487811:ℝ)/10000000) ∧
      I t + γ * E t ^ 2 / (2 * c) ≤ ((72593:ℝ)/250000) ∧
      139 * (V t - n / δE) - 1 / 10000 ≤ E t ∧
      U t + I t + (99 / 100 * δI / c) * E t ≤ 1 + 1 / 10000 ∧
      (∀ lam ∈ ({1, 3, 10, 30, 100, 300, 1000, 3000} : Finset ℝ),
        lam * (I t - lam * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * lam)) - E t ≤ 1 / 10000) := by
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
  have hUcap : 1 - (n / δV - 1 / 100000) + 1 / 100000 ≤ ((996157:ℝ)/1000000) := by rw [eδV]; linarith
  have hUc' : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ ((996157:ℝ)/1000000) :=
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

  have z1 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((10001:ℝ)/10000) ((131238043:ℝ)/10000000) 100 ((395432019:ℝ)/1000000000) hUc' z0
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z2 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((395432019:ℝ)/1000000000) ((51986701:ℝ)/10000000) 300 ((48768291:ℝ)/250000000) hUc' z1
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z3 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((48768291:ℝ)/250000000) ((25726491:ℝ)/10000000) 300 ((23812283:ℝ)/200000000) hUc' z2
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z4 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((23812283:ℝ)/200000000) ((1970493:ℝ)/1250000) 300 ((42910089:ℝ)/500000000) hUc' z3
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z5 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((42910089:ℝ)/500000000) ((712947:ℝ)/625000) 300 ((6949659:ℝ)/100000000) hUc' z4
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z6 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((6949659:ℝ)/100000000) ((9267687:ℝ)/10000000) 300 ((60788681:ℝ)/1000000000) hUc' z5
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z7 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((60788681:ℝ)/1000000000) ((8126377:ℝ)/10000000) 300 ((55878803:ℝ)/1000000000) hUc' z6
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z8 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((55878803:ℝ)/1000000000) ((374143:ℝ)/500000) 300 ((53009353:ℝ)/1000000000) hUc' z7
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z9 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((53009353:ℝ)/1000000000) ((7106773:ℝ)/10000000) 300 ((51293697:ℝ)/1000000000) hUc' z8
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z10 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((51293697:ℝ)/1000000000) ((6881909:ℝ)/10000000) 300 ((25126529:ℝ)/500000000) hUc' z9
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z11 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((25126529:ℝ)/500000000) ((1686379:ℝ)/2500000) 300 ((9923229:ℝ)/200000000) hUc' z10
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z12 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((9923229:ℝ)/200000000) ((6662039:ℝ)/10000000) 300 ((24612069:ℝ)/500000000) hUc' z11
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z13 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((24612069:ℝ)/500000000) ((330533:ℝ)/500000) 300 ((48982017:ℝ)/1000000000) hUc' z12
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z14 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((48982017:ℝ)/1000000000) ((3289463:ℝ)/5000000) 300 ((9766429:ℝ)/200000000) hUc' z13
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z15 := c7step n ((59:ℝ)/500) hb U I E V hsol hU0 hI0 hE0 hV0 ((996157:ℝ)/1000000) ((9766429:ℝ)/200000000) ((6559283:ℝ)/10000000) 300 ((487811:ℝ)/10000000) hUc' z14
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have zF := z15
  obtain ⟨T4, hT4, hVc⟩ := cut_Vcap I V n α δI δV ((487811:ℝ)/10000000) (1 / 1000000) _
    (by norm_num [α, δI]) (by norm_num [δV]) (by norm_num) zF.choose_spec.1 hV zF.choose_spec.2
  obtain ⟨T5, hT5, hC1⟩ := cut_C1 I E V c δE α δI δV n 139 (1 / 10000) (by norm_num [δE])
    (by norm_num) (by norm_num [α, δI, c]) (by norm_num [δE, δV]) (by norm_num) hE hV hI0 hV0
  have hVcap : (n + α * δI * ((487811:ℝ)/10000000)) / δV + 1 / 1000000 ≤ ((131117:ℝ)/200000) := by
    rw [eδV, eα, eδI]; linarith
  have hU5 : ∀ t, T2 ≤ t → U t ≤ ((996157:ℝ)/1000000) := fun t ht => le_trans (hUc t ht) hUcap
  have hV5 : ∀ t, T4 ≤ t → V t ≤ ((131117:ℝ)/200000) := fun t ht => le_trans (hVc t ht) hVcap
  obtain ⟨T6, hT6, hb6⟩ := ev_and ⟨T2, hT2, hU5⟩ ⟨T4, hT4, hV5⟩
  have C5 : ∀ lam : ℝ, 0 < lam → δE * lam < c →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
        lam * (I t - lam * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * lam)) - E t ≤ 1 / 10000 :=
    fun lam hl hcl => cut_C5 U I E V γ δI c δE lam ((996157:ℝ)/1000000) ((131117:ℝ)/200000) (1 / 10000) T6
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
  obtain ⟨TZ, hTZ, hZ'⟩ := cut_C6 U I E V γ δI c δE (2 * δE) ((996157:ℝ)/1000000) ((131117:ℝ)/200000) (1 / 1000000) T6
    (by norm_num [γ]) (by norm_num [c]) (by norm_num [δE]) (by norm_num [δE, δI]) le_rfl (by norm_num) hT6
    hI hE hU0 hI0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  have hZc : (((996157:ℝ)/1000000):ℝ) * ((131117:ℝ)/200000) / (2 * δE) + 1 / 1000000 ≤ ((72593:ℝ)/250000) := by norm_num [δE]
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

theorem SGeq0 (n U I E V : ℝ) : SA1_0p03_0p118.G0 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((1:ℝ)*U) / ((4486292294002511:ℝ)/4503599627370496) := by
  simp only [SA1_0p03_0p118.G0]; ring

theorem SGeq1 (n U I E V : ℝ) : SA1_0p03_0p118.G1 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*U + ((996157:ℝ)/1000000)) / ((4486292294002511:ℝ)/4503599627370496) := by
  simp only [SA1_0p03_0p118.G1]; ring

theorem SGeq2 (n U I E V : ℝ) : SA1_0p03_0p118.G2 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((1:ℝ)*I) / ((7030097401047133:ℝ)/144115188075855872) := by
  simp only [SA1_0p03_0p118.G2]; ring

theorem SGeq3 (n U I E V : ℝ) : SA1_0p03_0p118.G3 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*I + ((487811:ℝ)/10000000)) / ((7030097401047133:ℝ)/144115188075855872) := by
  simp only [SA1_0p03_0p118.G3]; ring

theorem SGeq4 (n U I E V : ℝ) : SA1_0p03_0p118.G4 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((1:ℝ)*E) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G4]; ring

theorem SGeq5 (n U I E V : ℝ) : SA1_0p03_0p118.G5 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*E + ((177787:ℝ)/2000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G5]; ring

theorem SGeq6 (n U I E V : ℝ) : SA1_0p03_0p118.G6 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((1:ℝ)*V + ((-19800:ℝ)/148387)*n) / ((5904984723419373:ℝ)/9007199254740992) := by
  simp only [SA1_0p03_0p118.G6]; ring

theorem SGeq7 (n U I E V : ℝ) : SA1_0p03_0p118.G7 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*V + ((131117:ℝ)/200000)) / ((5904984723419373:ℝ)/9007199254740992) := by
  simp only [SA1_0p03_0p118.G7]; ring

theorem SGeq8 (n U I E V : ℝ) : SA1_0p03_0p118.G8 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((1:ℝ)*E + (-139:ℝ)*V + ((13900000:ℝ)/112903)*n + ((1:ℝ)/10000)) / ((3206222174044113:ℝ)/35184372088832) := by
  simp only [SA1_0p03_0p118.G8]; ring

theorem SGeq9 (n U I E V : ℝ) : SA1_0p03_0p118.G9 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*U + (-1:ℝ)*I + ((-31935519:ℝ)/135796000000)*E + ((10001:ℝ)/10000)) / ((4486292294002511:ℝ)/4503599627370496) := by
  simp only [SA1_0p03_0p118.G9]; ring

theorem SGeq10 (n U I E V : ℝ) : SA1_0p03_0p118.G10 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*I + (1:ℝ)*E + ((402182536769:ℝ)/2715694194000000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G10]; ring

theorem SGeq11 (n U I E V : ℝ) : SA1_0p03_0p118.G11 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-3:ℝ)*I + (1:ℝ)*E + ((1447042314521:ℝ)/2715242582000000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G11]; ring

theorem SGeq12 (n U I E V : ℝ) : SA1_0p03_0p118.G12 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-10:ℝ)*I + (1:ℝ)*E + ((133326779309:ℝ)/27136619400000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G12]; ring

theorem SGeq13 (n U I E V : ℝ) : SA1_0p03_0p118.G13 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-30:ℝ)*I + (1:ℝ)*E + ((1178227202141:ℝ)/27091458200000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G13]; ring

theorem SGeq14 (n U I E V : ℝ) : SA1_0p03_0p118.G14 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-100:ℝ)*I + (1:ℝ)*E + ((130640050763:ℝ)/269333940000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G14]; ring

theorem SGeq15 (n U I E V : ℝ) : SA1_0p03_0p118.G15 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-300:ℝ)*I + (1:ℝ)*E + ((1175544538103:ℝ)/264817820000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G15]; ring

theorem SGeq16 (n U I E V : ℝ) : SA1_0p03_0p118.G16 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1000:ℝ)*I + (1:ℝ)*E + ((326533415951:ℝ)/6225285000)) / ((6255323960557175:ℝ)/70368744177664) := by
  simp only [SA1_0p03_0p118.G16]; ring

theorem SGeq17 (n U I E V : ℝ) : SA1_0p03_0p118.G17 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-3000:ℝ)*I + (1:ℝ)*E + ((734698912607:ℝ)/1274063750)) / ((2539332728556223:ℝ)/4398046511104) := by
  simp only [SA1_0p03_0p118.G17]; ring

theorem SGeq18 (n U I E V : ℝ) : SA1_0p03_0p118.G18 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*I + ((-5:ℝ)/135796)*E^2 + ((72593:ℝ)/250000)) / ((1310336423429943:ℝ)/4503599627370496) := by
  simp only [SA1_0p03_0p118.G18]; ring

theorem STGeq0 (U I E V : ℝ) : SA1_0p03_0p118.TG0 ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*I + ((487811:ℝ)/50000000)) := by
  simp only [SA1_0p03_0p118.TG0]; ring

theorem STGeq1 (U I E V : ℝ) : SA1_0p03_0p118.TG1 ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*I + ((-5:ℝ)/135796)*E^2 + ((72593:ℝ)/1250000)) := by
  simp only [SA1_0p03_0p118.TG1]; ring

theorem STGeq2 (U I E V : ℝ) : SA1_0p03_0p118.TG2 ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) = ((-1:ℝ)*V + ((131117:ℝ)/1000000)) := by
  simp only [SA1_0p03_0p118.TG2]; ring

set_option maxHeartbeats 4000000 in
theorem stage_dec_x (n U I E V : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((996157:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V) (r5 : V ≤ (n + α * δI * ((487811:ℝ)/10000000)) / δV + 1 / 1000000) (rI : I ≤ ((487811:ℝ)/10000000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((72593:ℝ)/250000)) (r7 : 139 * (V - n / δE) - 1 / 10000 ≤ E) (r8 : U + I + (99 / 100 * δI / c) * E ≤ 1 + 1 / 10000) (c5_0 : (1:ℝ) * (I - (1:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (1:ℝ))) - E ≤ 1 / 10000) (c5_1 : (3:ℝ) * (I - (3:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (3:ℝ))) - E ≤ 1 / 10000) (c5_2 : (10:ℝ) * (I - (10:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (10:ℝ))) - E ≤ 1 / 10000) (c5_3 : (30:ℝ) * (I - (30:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (30:ℝ))) - E ≤ 1 / 10000) (c5_4 : (100:ℝ) * (I - (100:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (100:ℝ))) - E ≤ 1 / 10000) (c5_5 : (300:ℝ) * (I - (300:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (300:ℝ))) - E ≤ 1 / 10000) (c5_6 : (1000:ℝ) * (I - (1000:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (1000:ℝ))) - E ≤ 1 / 10000) (c5_7 : (3000:ℝ) * (I - (3000:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (3000:ℝ))) - E ≤ 1 / 10000) (hW : 1 ≤ SA1_0p03_0p118.W1 ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000))) :
    SA1_0p03_0p118.Wd1 n ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) ≤ -((1327:ℝ)/312500) := by
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  norm_num at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hEc : E ≤ ((177787:ℝ)/2000) := by nlinarith
  exact SA1_0p03_0p118.dec n _ _ _ _ (by linarith) (by linarith) (by rw [SGeq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq18]; apply div_nonneg _ (by norm_num); linarith) hW

set_option maxHeartbeats 4000000 in
theorem stage_tgt_x (n U I E V : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((996157:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V) (r5 : V ≤ (n + α * δI * ((487811:ℝ)/10000000)) / δV + 1 / 1000000) (rI : I ≤ ((487811:ℝ)/10000000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((72593:ℝ)/250000)) (r7 : 139 * (V - n / δE) - 1 / 10000 ≤ E) (r8 : U + I + (99 / 100 * δI / c) * E ≤ 1 + 1 / 10000) (c5_0 : (1:ℝ) * (I - (1:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (1:ℝ))) - E ≤ 1 / 10000) (c5_1 : (3:ℝ) * (I - (3:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (3:ℝ))) - E ≤ 1 / 10000) (c5_2 : (10:ℝ) * (I - (10:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (10:ℝ))) - E ≤ 1 / 10000) (c5_3 : (30:ℝ) * (I - (30:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (30:ℝ))) - E ≤ 1 / 10000) (c5_4 : (100:ℝ) * (I - (100:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (100:ℝ))) - E ≤ 1 / 10000) (c5_5 : (300:ℝ) * (I - (300:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (300:ℝ))) - E ≤ 1 / 10000) (c5_6 : (1000:ℝ) * (I - (1000:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (1000:ℝ))) - E ≤ 1 / 10000) (c5_7 : (3000:ℝ) * (I - (3000:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/200000) / (c - δE * (3000:ℝ))) - E ≤ 1 / 10000) (hW : SA1_0p03_0p118.W1 ((U - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)) ≤ 1) :
    I ≤ ((487811:ℝ)/50000000) ∧ I + E ^ 2 / (2 * c) ≤ ((72593:ℝ)/1250000) ∧ V ≤ ((131117:ℝ)/1000000) := by
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  norm_num at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hEc : E ≤ ((177787:ℝ)/2000) := by nlinarith
  have t0 := SA1_0p03_0p118.tgt0 n _ _ _ _ (by linarith) (by linarith) (by rw [SGeq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq18]; apply div_nonneg _ (by norm_num); linarith) hW
  rw [STGeq0] at t0
  have t1 := SA1_0p03_0p118.tgt1 n _ _ _ _ (by linarith) (by linarith) (by rw [SGeq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq18]; apply div_nonneg _ (by norm_num); linarith) hW
  rw [STGeq1] at t1
  have t2 := SA1_0p03_0p118.tgt2 n _ _ _ _ (by linarith) (by linarith) (by rw [SGeq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [SGeq18]; apply div_nonneg _ (by norm_num); linarith) hW
  rw [STGeq2] at t2
  refine ⟨by linarith, ?_, by linarith⟩
  rw [ec]; ring_nf; ring_nf at t1; linarith

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem W1_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => SA1_0p03_0p118.W1 (a x) (b x) (c x) (d x)) (SA1_0p03_0p118.dW0 (a t) (b t) (c t) (d t) * a' + SA1_0p03_0p118.dW1 (a t) (b t) (c t) (d t) * b' + SA1_0p03_0p118.dW2 (a t) (b t) (c t) (d t) * c' + SA1_0p03_0p118.dW3 (a t) (b t) (c t) (d t) * d') s t := by
  have e : (fun x => SA1_0p03_0p118.W1 (a x) (b x) (c x) (d x)) = fun x => ((990632487:ℝ)/1000000000) + ((-683319:ℝ)/500000000) * (d x) + ((197379683:ℝ)/250000000) * (d x * d x) + ((-4196918011:ℝ)/1000000000) * (d x * d x * d x) + ((19686452497:ℝ)/125000000) * (d x * d x * d x * d x) + ((-9040593:ℝ)/500000000) * (c x) + ((10441401:ℝ)/500000000) * (c x * d x) + ((-17482871051:ℝ)/1000000000) * (c x * d x * d x) + ((1056195129:ℝ)/100000000) * (c x * d x * d x * d x) + ((347413507:ℝ)/250000000) * (c x * c x) + ((11587069447:ℝ)/1000000000) * (c x * c x * d x) + ((127340953059:ℝ)/500000000) * (c x * c x * d x * d x) + ((-2840704287:ℝ)/100000000) * (c x * c x * c x) + ((-97537126863:ℝ)/500000000) * (c x * c x * c x * d x) + ((11874820457:ℝ)/62500000) * (c x * c x * c x * c x) + ((-84675579:ℝ)/1000000000) * (b x) + ((-536712281:ℝ)/1000000000) * (b x * d x) + ((-55404220989:ℝ)/1000000000) * (b x * d x * d x) + ((13484380489:ℝ)/200000000) * (b x * d x * d x * d x) + ((-82956697:ℝ)/200000000) * (b x * c x) + ((-29651722833:ℝ)/500000000) * (b x * c x * d x) + ((20462188579:ℝ)/500000000) * (b x * c x * d x * d x) + ((25096236231:ℝ)/1000000000) * (b x * c x * c x) + ((33160384759:ℝ)/1000000000) * (b x * c x * c x * d x) + ((22032923171:ℝ)/1000000000) * (b x * c x * c x * c x) + ((22596758497:ℝ)/1000000000) * (b x * b x) + ((-7009371321:ℝ)/500000000) * (b x * b x * d x) + ((11962490651:ℝ)/250000000) * (b x * b x * d x * d x) + ((-461872363:ℝ)/500000000) * (b x * b x * c x) + ((34219769:ℝ)/6250000) * (b x * b x * c x * d x) + ((9690200613:ℝ)/500000000) * (b x * b x * c x * c x) + ((836210919:ℝ)/100000000) * (b x * b x * b x) + ((137993567:ℝ)/100000000) * (b x * b x * b x * d x) + ((-3252382541:ℝ)/1000000000) * (b x * b x * b x * c x) + ((144883343:ℝ)/10000000) * (b x * b x * b x * b x) + ((3481673:ℝ)/500000000) * (a x) + ((-213237:ℝ)/10000000) * (a x * d x) + ((4789136433:ℝ)/500000000) * (a x * d x * d x) + ((-255590889:ℝ)/200000000) * (a x * d x * d x * d x) + ((-12917393:ℝ)/1000000000) * (a x * c x) + ((12485673:ℝ)/31250000) * (a x * c x * d x) + ((-16338699411:ℝ)/1000000000) * (a x * c x * d x * d x) + ((-3057757:ℝ)/10000000) * (a x * c x * c x) + ((13611462031:ℝ)/200000000) * (a x * c x * c x * d x) + ((-9702117061:ℝ)/500000000) * (a x * c x * c x * c x) + ((-98521377:ℝ)/62500000) * (a x * b x) + ((-17348104517:ℝ)/1000000000) * (a x * b x * d x) + ((9751412019:ℝ)/1000000000) * (a x * b x * d x * d x) + ((-7137226011:ℝ)/200000000) * (a x * b x * c x) + ((5425138371:ℝ)/200000000) * (a x * b x * c x * d x) + ((-1394280351:ℝ)/1000000000) * (a x * b x * c x * c x) + ((-155456151:ℝ)/50000000) * (a x * b x * b x) + ((-1618529291:ℝ)/200000000) * (a x * b x * b x * d x) + ((-4138502219:ℝ)/500000000) * (a x * b x * b x * c x) + ((-8060574701:ℝ)/1000000000) * (a x * b x * b x * b x) + ((30065859:ℝ)/1000000000) * (a x * a x) + ((176680333:ℝ)/250000000) * (a x * a x * d x) + ((4672581797:ℝ)/200000000) * (a x * a x * d x * d x) + ((254905437:ℝ)/250000000) * (a x * a x * c x) + ((-201992397:ℝ)/15625000) * (a x * a x * c x * d x) + ((28313796263:ℝ)/1000000000) * (a x * a x * c x * c x) + ((48745981:ℝ)/100000000) * (a x * a x * b x) + ((-2373731853:ℝ)/200000000) * (a x * a x * b x * d x) + ((16619774957:ℝ)/1000000000) * (a x * a x * b x * c x) + ((1848451109:ℝ)/250000000) * (a x * a x * b x * b x) + ((-20131667:ℝ)/1000000000) * (a x * a x * a x) + ((-17257603:ℝ)/1000000000) * (a x * a x * a x * d x) + ((-457984861:ℝ)/500000000) * (a x * a x * a x * c x) + ((5508871:ℝ)/100000000) * (a x * a x * a x * b x) + ((16355061:ℝ)/1000000000) * (a x * a x * a x * a x) := by
    funext x; simp only [SA1_0p03_0p118.W1]; ring
  rw [e]
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((hasDerivWithinAt_const t s ((990632487:ℝ)/1000000000)).add (hd.const_mul ((-683319:ℝ)/500000000))).add ((hd.mul hd).const_mul ((197379683:ℝ)/250000000))).add (((hd.mul hd).mul hd).const_mul ((-4196918011:ℝ)/1000000000))).add ((((hd.mul hd).mul hd).mul hd).const_mul ((19686452497:ℝ)/125000000))).add (hc.const_mul ((-9040593:ℝ)/500000000))).add ((hc.mul hd).const_mul ((10441401:ℝ)/500000000))).add (((hc.mul hd).mul hd).const_mul ((-17482871051:ℝ)/1000000000))).add ((((hc.mul hd).mul hd).mul hd).const_mul ((1056195129:ℝ)/100000000))).add ((hc.mul hc).const_mul ((347413507:ℝ)/250000000))).add (((hc.mul hc).mul hd).const_mul ((11587069447:ℝ)/1000000000))).add ((((hc.mul hc).mul hd).mul hd).const_mul ((127340953059:ℝ)/500000000))).add (((hc.mul hc).mul hc).const_mul ((-2840704287:ℝ)/100000000))).add ((((hc.mul hc).mul hc).mul hd).const_mul ((-97537126863:ℝ)/500000000))).add ((((hc.mul hc).mul hc).mul hc).const_mul ((11874820457:ℝ)/62500000))).add (hb.const_mul ((-84675579:ℝ)/1000000000))).add ((hb.mul hd).const_mul ((-536712281:ℝ)/1000000000))).add (((hb.mul hd).mul hd).const_mul ((-55404220989:ℝ)/1000000000))).add ((((hb.mul hd).mul hd).mul hd).const_mul ((13484380489:ℝ)/200000000))).add ((hb.mul hc).const_mul ((-82956697:ℝ)/200000000))).add (((hb.mul hc).mul hd).const_mul ((-29651722833:ℝ)/500000000))).add ((((hb.mul hc).mul hd).mul hd).const_mul ((20462188579:ℝ)/500000000))).add (((hb.mul hc).mul hc).const_mul ((25096236231:ℝ)/1000000000))).add ((((hb.mul hc).mul hc).mul hd).const_mul ((33160384759:ℝ)/1000000000))).add ((((hb.mul hc).mul hc).mul hc).const_mul ((22032923171:ℝ)/1000000000))).add ((hb.mul hb).const_mul ((22596758497:ℝ)/1000000000))).add (((hb.mul hb).mul hd).const_mul ((-7009371321:ℝ)/500000000))).add ((((hb.mul hb).mul hd).mul hd).const_mul ((11962490651:ℝ)/250000000))).add (((hb.mul hb).mul hc).const_mul ((-461872363:ℝ)/500000000))).add ((((hb.mul hb).mul hc).mul hd).const_mul ((34219769:ℝ)/6250000))).add ((((hb.mul hb).mul hc).mul hc).const_mul ((9690200613:ℝ)/500000000))).add (((hb.mul hb).mul hb).const_mul ((836210919:ℝ)/100000000))).add ((((hb.mul hb).mul hb).mul hd).const_mul ((137993567:ℝ)/100000000))).add ((((hb.mul hb).mul hb).mul hc).const_mul ((-3252382541:ℝ)/1000000000))).add ((((hb.mul hb).mul hb).mul hb).const_mul ((144883343:ℝ)/10000000))).add (ha.const_mul ((3481673:ℝ)/500000000))).add ((ha.mul hd).const_mul ((-213237:ℝ)/10000000))).add (((ha.mul hd).mul hd).const_mul ((4789136433:ℝ)/500000000))).add ((((ha.mul hd).mul hd).mul hd).const_mul ((-255590889:ℝ)/200000000))).add ((ha.mul hc).const_mul ((-12917393:ℝ)/1000000000))).add (((ha.mul hc).mul hd).const_mul ((12485673:ℝ)/31250000))).add ((((ha.mul hc).mul hd).mul hd).const_mul ((-16338699411:ℝ)/1000000000))).add (((ha.mul hc).mul hc).const_mul ((-3057757:ℝ)/10000000))).add ((((ha.mul hc).mul hc).mul hd).const_mul ((13611462031:ℝ)/200000000))).add ((((ha.mul hc).mul hc).mul hc).const_mul ((-9702117061:ℝ)/500000000))).add ((ha.mul hb).const_mul ((-98521377:ℝ)/62500000))).add (((ha.mul hb).mul hd).const_mul ((-17348104517:ℝ)/1000000000))).add ((((ha.mul hb).mul hd).mul hd).const_mul ((9751412019:ℝ)/1000000000))).add (((ha.mul hb).mul hc).const_mul ((-7137226011:ℝ)/200000000))).add ((((ha.mul hb).mul hc).mul hd).const_mul ((5425138371:ℝ)/200000000))).add ((((ha.mul hb).mul hc).mul hc).const_mul ((-1394280351:ℝ)/1000000000))).add (((ha.mul hb).mul hb).const_mul ((-155456151:ℝ)/50000000))).add ((((ha.mul hb).mul hb).mul hd).const_mul ((-1618529291:ℝ)/200000000))).add ((((ha.mul hb).mul hb).mul hc).const_mul ((-4138502219:ℝ)/500000000))).add ((((ha.mul hb).mul hb).mul hb).const_mul ((-8060574701:ℝ)/1000000000))).add ((ha.mul ha).const_mul ((30065859:ℝ)/1000000000))).add (((ha.mul ha).mul hd).const_mul ((176680333:ℝ)/250000000))).add ((((ha.mul ha).mul hd).mul hd).const_mul ((4672581797:ℝ)/200000000))).add (((ha.mul ha).mul hc).const_mul ((254905437:ℝ)/250000000))).add ((((ha.mul ha).mul hc).mul hd).const_mul ((-201992397:ℝ)/15625000))).add ((((ha.mul ha).mul hc).mul hc).const_mul ((28313796263:ℝ)/1000000000))).add (((ha.mul ha).mul hb).const_mul ((48745981:ℝ)/100000000))).add ((((ha.mul ha).mul hb).mul hd).const_mul ((-2373731853:ℝ)/200000000))).add ((((ha.mul ha).mul hb).mul hc).const_mul ((16619774957:ℝ)/1000000000))).add ((((ha.mul ha).mul hb).mul hb).const_mul ((1848451109:ℝ)/250000000))).add (((ha.mul ha).mul ha).const_mul ((-20131667:ℝ)/1000000000))).add ((((ha.mul ha).mul ha).mul hd).const_mul ((-17257603:ℝ)/1000000000))).add ((((ha.mul ha).mul ha).mul hc).const_mul ((-457984861:ℝ)/500000000))).add ((((ha.mul ha).mul ha).mul hb).const_mul ((5508871:ℝ)/100000000))).add ((((ha.mul ha).mul ha).mul ha).const_mul ((16355061:ℝ)/1000000000))).congr_deriv (by simp only [SA1_0p03_0p118.dW0, SA1_0p03_0p118.dW1, SA1_0p03_0p118.dW2, SA1_0p03_0p118.dW3, Pi.mul_apply]; ring)

set_option maxHeartbeats 8000000 in
theorem region (n : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      U t ≤ ((996157:ℝ)/1000000) ∧ n / δV - 1 / 100000 ≤ V t ∧
      V t ≤ ((131117:ℝ)/1000000) ∧ I t ≤ ((487811:ℝ)/50000000) ∧
      I t + γ * E t ^ 2 / (2 * c) ≤ ((72593:ℝ)/1250000) ∧
      139 * (V t - n / δE) - 1 / 10000 ≤ E t ∧
      U t + I t + (99 / 100 * δI / c) * E t ≤ 1 + 1 / 10000 ∧
      (∀ lam ∈ ({1, 3, 10, 30, 100, 300, 1000, 3000} : Finset ℝ),
        lam * (I t - lam * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * lam)) - E t ≤ 1 / 10000) := by
  obtain ⟨T0, hT0, hR⟩ := region0 n ha hb U I E V hsol hU0 hI0 hE0 hV0
  have hU := fun t ht => (hsol t ht).1
  have hI := fun t ht => (hsol t ht).2.1
  have hE := fun t ht => (hsol t ht).2.2.1
  have hV := fun t ht => (hsol t ht).2.2.2
  have dw : ∀ t, T0 ≤ t → HasDerivWithinAt (fun t => SA1_0p03_0p118.W1 ((U t - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I t - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E t - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V t - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000)))
      (SA1_0p03_0p118.Wd1 n ((U t - ((1513403209:ℝ)/50000000000)) / ((996157:ℝ)/1000000)) ((I t - ((39851181:ℝ)/500000000000)) / ((487811:ℝ)/10000000)) ((E t - ((239658421969:ℝ)/250000000000)) / ((177787:ℝ)/2000)) ((V t - ((5509272791:ℝ)/500000000000)) / ((131117:ℝ)/200000))) (Ici T0) t := by
    intro t ht
    have t0 : 0 ≤ t := le_trans hT0 ht
    have m := Ici_subset_Ici.mpr hT0
    have h2 := W1_hasDeriv ((((hU t t0).sub_const ((1513403209:ℝ)/50000000000)).div_const ((996157:ℝ)/1000000)).mono m)
      ((((hI t t0).sub_const ((39851181:ℝ)/500000000000)).div_const ((487811:ℝ)/10000000)).mono m)
      ((((hE t t0).sub_const ((239658421969:ℝ)/250000000000)).div_const ((177787:ℝ)/2000)).mono m)
      ((((hV t t0).sub_const ((5509272791:ℝ)/500000000000)).div_const ((131117:ℝ)/200000)).mono m)
    refine h2.congr_deriv ?_
    simp only [SA1_0p03_0p118.Wd1, γ, δI, c, δE, α, δV]
    ring
  obtain ⟨T1, hT1, hW⟩ := Aux.stage_eventually_le (b := 1) (δ := ((1327:ℝ)/312500)) hT0 (by norm_num) dw
    (fun t ht hb1 => by
      obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t ht
      have t0 : 0 ≤ t := le_trans hT0 ht
      exact stage_dec_x n (U t) (I t) (E t) (V t) ha hb (hU0 t t0) (hI0 t t0) (hE0 t t0) h1 h2 h3 hI' h4 h5 h6 (h7 1 (by simp)) (h7 3 (by simp)) (h7 10 (by simp)) (h7 30 (by simp)) (h7 100 (by simp)) (h7 300 (by simp)) (h7 1000 (by simp)) (h7 3000 (by simp)) hb1)
  have tg : ∀ t, T1 ≤ t → I t ≤ ((487811:ℝ)/50000000) ∧ I t + E t ^ 2 / (2 * c) ≤ ((72593:ℝ)/1250000) ∧ V t ≤ ((131117:ℝ)/1000000) := by
    intro t ht
    obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t (by linarith)
    have t0 : 0 ≤ t := by linarith
    exact stage_tgt_x n (U t) (I t) (E t) (V t) ha hb (hU0 t t0) (hI0 t t0) (hE0 t t0) h1 h2 h3 hI' h4 h5 h6 (h7 1 (by simp)) (h7 3 (by simp)) (h7 10 (by simp)) (h7 30 (by simp)) (h7 100 (by simp)) (h7 300 (by simp)) (h7 1000 (by simp)) (h7 3000 (by simp)) (hW t ht)
  have hT1' : 0 ≤ T1 := by linarith
  have hb6 : ∀ t, T1 ≤ t → U t ≤ ((996157:ℝ)/1000000) ∧ V t ≤ ((131117:ℝ)/1000000) := fun t ht =>
    ⟨(hR t (by linarith)).1, by have := (tg t ht).2.2; linarith⟩
  have C5 : ∀ lam : ℝ, 0 < lam → δE * lam < c →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
        lam * (I t - lam * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * lam)) - E t ≤ 1 / 10000 :=
    fun lam hl hcl => cut_C5 U I E V γ δI c δE lam ((996157:ℝ)/1000000) ((131117:ℝ)/1000000) (1 / 10000) T1
      (by norm_num [γ]) (by norm_num [δI]) (by norm_num [δE]) hl hcl (by norm_num) hT1' hI hE
      hU0 hI0 hE0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  obtain ⟨S1, hS1, l1'⟩ := C5 1 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S2, hS2, l2'⟩ := C5 3 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S3, hS3, l3'⟩ := C5 10 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S4, hS4, l4'⟩ := C5 30 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S5, hS5, l5'⟩ := C5 100 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S6, hS6, l6'⟩ := C5 300 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S7, hS7, l7'⟩ := C5 1000 (by norm_num) (by norm_num [δE, c])
  obtain ⟨S8, hS8, l8'⟩ := C5 3000 (by norm_num) (by norm_num [δE, c])
  refine ⟨T1 + S1 + S2 + S3 + S4 + S5 + S6 + S7 + S8, by positivity, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t (by linarith)
  obtain ⟨g1, g2, g3⟩ := tg t (by linarith)
  refine ⟨h1, h2, by linarith, by linarith, by simp only [γ, one_mul]; linarith, h5, h6, ?_⟩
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

theorem Geq0 (n p U I E V : ℝ) : G0 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((1:ℝ)*U) / ((4981:ℝ)/5000) := by
  simp only [G0, Us, Vs, Es]; ring

theorem Geq1 (n p U I E V : ℝ) : G1 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1:ℝ)*U + ((996157:ℝ)/1000000)) / ((4981:ℝ)/5000) := by
  simp only [G1, Us, Vs, Es]; ring

theorem Geq2 (n p U I E V : ℝ) : G2 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((1:ℝ)*I) / ((2439:ℝ)/250000) := by
  simp only [G2, Us, Vs, Es]; ring

theorem Geq3 (n p U I E V : ℝ) : G3 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1:ℝ)*I + ((487811:ℝ)/50000000)) / ((2439:ℝ)/250000) := by
  simp only [G3, Us, Vs, Es]; ring

theorem Geq4 (n p U I E V : ℝ) : G4 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((1:ℝ)*E) / ((159:ℝ)/4) := by
  simp only [G4, Us, Vs, Es]; ring

theorem Geq5 (n p U I E V : ℝ) : G5 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1:ℝ)*E + ((49693:ℝ)/1250)) / ((159:ℝ)/4) := by
  simp only [G5, Us, Vs, Es]; ring

theorem Geq6 (n p U I E V : ℝ) : G6 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((1:ℝ)*V + ((-19800:ℝ)/148387)*n) / ((1311:ℝ)/10000) := by
  simp only [G6, Us, Vs, Es]; ring

theorem Geq7 (n p U I E V : ℝ) : G7 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1:ℝ)*V + ((131117:ℝ)/1000000)) / ((1311:ℝ)/10000) := by
  simp only [G7, Us, Vs, Es]; ring

theorem Geq8 (n p U I E V : ℝ) : G8 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((1:ℝ)*E + (-139:ℝ)*V + ((13900000:ℝ)/112903)*n + ((1:ℝ)/10000)) / ((159:ℝ)/4) := by
  simp only [G8, Us, Vs, Es]; ring

theorem Geq9 (n p U I E V : ℝ) : G9 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1:ℝ)*U + (-1:ℝ)*I + ((-31935519:ℝ)/135796000000)*E + ((10001:ℝ)/10000)) / ((4981:ℝ)/5000) := by
  simp only [G9, Us, Vs, Es]; ring

theorem Geq10 (n p U I E V : ℝ) : G10 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1:ℝ)*I + (1:ℝ)*E + ((1488460214369:ℝ)/13578470970000000)) / ((159:ℝ)/4) := by
  simp only [G10, Us, Vs, Es]; ring

theorem Geq11 (n p U I E V : ℝ) : G11 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-3:ℝ)*I + (1:ℝ)*E + ((2533139347321:ℝ)/13576212910000000)) / ((159:ℝ)/4) := by
  simp only [G11, Us, Vs, Es]; ring

theorem Geq12 (n p U I E V : ℝ) : G12 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-10:ℝ)*I + (1:ℝ)*E + ((144181427069:ℝ)/135683097000000)) / ((159:ℝ)/4) := by
  simp only [G12, Us, Vs, Es]; ring

theorem Geq13 (n p U I E V : ℝ) : G13 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-30:ℝ)*I + (1:ℝ)*E + ((1189063785421:ℝ)/135457291000000)) / ((159:ℝ)/4) := by
  simp only [G13, Us, Vs, Es]; ring

theorem Geq14 (n p U I E V : ℝ) : G14 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-100:ℝ)*I + (1:ℝ)*E + ((130747784339:ℝ)/1346669700000)) / ((159:ℝ)/4) := by
  simp only [G14, Us, Vs, Es]; ring

theorem Geq15 (n p U I E V : ℝ) : G15 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-300:ℝ)*I + (1:ℝ)*E + ((1175650465231:ℝ)/1324089100000)) / ((159:ℝ)/4) := by
  simp only [G15, Us, Vs, Es]; ring

theorem Geq16 (n p U I E V : ℝ) : G16 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1000:ℝ)*I + (1:ℝ)*E + ((65307181213:ℝ)/6225285000)) / ((159:ℝ)/4) := by
  simp only [G16, Us, Vs, Es]; ring

theorem Geq17 (n p U I E V : ℝ) : G17 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-3000:ℝ)*I + (1:ℝ)*E + ((293879768893:ℝ)/2548127500)) / ((1161:ℝ)/10) := by
  simp only [G17, Us, Vs, Es]; ring

theorem Geq18 (n p U I E V : ℝ) : G18 n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) = ((-1:ℝ)*I + ((-5:ℝ)/135796)*E^2 + ((67898000000000:ℝ)/12747087409)*p^2 + ((-5437020103896126389188933:ℝ)/6373543704500000000000000)*p + ((1481429658874111462069442431402328227429825372461:ℝ)/25494174818000000000000000000000000000000000000000)) / ((5819:ℝ)/100000) := by
  simp only [G18, Us, Vs, Es]; ring

set_option maxHeartbeats 4000000 in
theorem key_x (n p U I E V : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((996157:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V) (r5 : V ≤ ((131117:ℝ)/1000000)) (rI : I ≤ ((487811:ℝ)/50000000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((72593:ℝ)/1250000)) (r7 : 139 * (V - n / δE) - 1 / 10000 ≤ E) (r8 : U + I + (99 / 100 * δI / c) * E ≤ 1 + 1 / 10000) (c5_0 : (1:ℝ) * (I - (1:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (1:ℝ))) - E ≤ 1 / 10000) (c5_1 : (3:ℝ) * (I - (3:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (3:ℝ))) - E ≤ 1 / 10000) (c5_2 : (10:ℝ) * (I - (10:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (10:ℝ))) - E ≤ 1 / 10000) (c5_3 : (30:ℝ) * (I - (30:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (30:ℝ))) - E ≤ 1 / 10000) (c5_4 : (100:ℝ) * (I - (100:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (100:ℝ))) - E ≤ 1 / 10000) (c5_5 : (300:ℝ) * (I - (300:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (300:ℝ))) - E ≤ 1 / 10000) (c5_6 : (1000:ℝ) * (I - (1000:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (1000:ℝ))) - E ≤ 1 / 10000) (c5_7 : (3000:ℝ) * (I - (3000:ℝ) * ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) / (c - δE * (3000:ℝ))) - E ≤ 1 / 10000) :
    tau * Ys ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) ≤ -Wd n p ((U - Us n p) / ((996157:ℝ)/1000000)) ((I - p) / ((487811:ℝ)/50000000)) ((E - Es p) / ((49693:ℝ)/1250)) ((V - Vs n p) / ((131117:ℝ)/1000000)) := by
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  norm_num at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hEc : E ≤ ((49693:ℝ)/1250) := by nlinarith
  have hEm := sq_nonneg (((1357960000:ℝ)/112903) * p - ((5437020103896126389188933:ℝ)/5645150000000000000000000))
  apply key n p _ _ _ _ ha hb h1 h2 hh (by rw [Geq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq18]; apply div_nonneg _ (by norm_num); linarith)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => P (a x) (b x) (c x) (d x)) (dP0 (a t) (b t) (c t) (d t) * a' + dP1 (a t) (b t) (c t) (d t) * b' + dP2 (a t) (b t) (c t) (d t) * c' + dP3 (a t) (b t) (c t) (d t) * d') s t := by
  have e : (fun x => P (a x) (b x) (c x) (d x)) = fun x => ((18991117701:ℝ)/1000000000) * (d x * d x) + ((-5118830881:ℝ)/500000000) * (d x * d x * d x) + ((99999998313:ℝ)/1000000000) * (d x * d x * d x * d x) + ((57485463:ℝ)/1000000000) * (c x * d x) + ((-19999999939:ℝ)/200000000) * (c x * d x * d x) + ((-99999997831:ℝ)/1000000000) * (c x * d x * d x * d x) + ((29858235323:ℝ)/1000000000) * (c x * c x) + ((19999999979:ℝ)/200000000) * (c x * c x * d x) + ((24999998213:ℝ)/250000000) * (c x * c x * d x * d x) + ((99999999913:ℝ)/1000000000) * (c x * c x * c x) + ((-99999999447:ℝ)/1000000000) * (c x * c x * c x * d x) + ((99999998829:ℝ)/1000000000) * (c x * c x * c x * c x) + ((1103378651:ℝ)/250000000) * (b x * d x) + ((30102975489:ℝ)/1000000000) * (b x * d x * d x) + ((-9651365209:ℝ)/500000000) * (b x * d x * d x * d x) + ((1779435183:ℝ)/31250000) * (b x * c x) + ((-1249999993:ℝ)/12500000) * (b x * c x * d x) + ((-99999994899:ℝ)/1000000000) * (b x * c x * d x * d x) + ((12499999993:ℝ)/125000000) * (b x * c x * c x) + ((3999999961:ℝ)/40000000) * (b x * c x * c x * d x) + ((-99999999197:ℝ)/1000000000) * (b x * c x * c x * c x) + ((1684648113:ℝ)/25000000) * (b x * b x) + ((-1223862873:ℝ)/200000000) * (b x * b x * d x) + ((99999985671:ℝ)/1000000000) * (b x * b x * d x * d x) + ((-49999999753:ℝ)/500000000) * (b x * b x * c x) + ((34384303103:ℝ)/1000000000) * (b x * b x * c x * d x) + ((24999999881:ℝ)/250000000) * (b x * b x * c x * c x) + ((-12243669:ℝ)/625000) * (b x * b x * b x) + ((-19999996249:ℝ)/200000000) * (b x * b x * b x * d x) + ((13016372871:ℝ)/200000000) * (b x * b x * b x * c x) + ((66531166689:ℝ)/1000000000) * (b x * b x * b x * b x) + ((-15415572073:ℝ)/1000000000) * (a x * d x) + ((-14912074651:ℝ)/1000000000) * (a x * d x * d x) + ((8460189457:ℝ)/250000000) * (a x * d x * d x * d x) + ((-13401969311:ℝ)/200000000) * (a x * c x) + ((99999999:ℝ)/1000000) * (a x * c x * d x) + ((-12499999737:ℝ)/125000000) * (a x * c x * d x * d x) + ((99999999981:ℝ)/1000000000) * (a x * c x * c x) + ((49999999339:ℝ)/500000000) * (a x * c x * c x * d x) + ((-99999998569:ℝ)/1000000000) * (a x * c x * c x * c x) + ((-99999999973:ℝ)/1000000000) * (a x * b x) + ((830891471:ℝ)/200000000) * (a x * b x * d x) + ((16390671223:ℝ)/1000000000) * (a x * b x * d x * d x) + ((80405461859:ℝ)/1000000000) * (a x * b x * c x) + ((-99999997487:ℝ)/1000000000) * (a x * b x * c x * d x) + ((99999999367:ℝ)/1000000000) * (a x * b x * c x * c x) + ((24999999471:ℝ)/250000000) * (a x * b x * b x) + ((-49999995233:ℝ)/500000000) * (a x * b x * b x * d x) + ((-99999998489:ℝ)/1000000000) * (a x * b x * b x * c x) + ((-68933746889:ℝ)/1000000000) * (a x * b x * b x * b x) + ((64193685863:ℝ)/1000000000) * (a x * a x) + ((-99999997757:ℝ)/1000000000) * (a x * a x * d x) + ((24999999437:ℝ)/250000000) * (a x * a x * d x * d x) + ((49999999959:ℝ)/500000000) * (a x * a x * c x) + ((-24999999757:ℝ)/250000000) * (a x * a x * c x * d x) + ((12499999939:ℝ)/125000000) * (a x * a x * c x * c x) + ((-79552935317:ℝ)/1000000000) * (a x * a x * b x) + ((3124999487:ℝ)/31250000) * (a x * a x * b x * d x) + ((-24999999849:ℝ)/250000000) * (a x * a x * b x * c x) + ((49999997893:ℝ)/500000000) * (a x * a x * b x * b x) + ((84561647619:ℝ)/1000000000) * (a x * a x * a x) + ((-29836322693:ℝ)/500000000) * (a x * a x * a x * d x) + ((-6249999979:ℝ)/62500000) * (a x * a x * a x * c x) + ((-24999999651:ℝ)/250000000) * (a x * a x * a x * b x) + ((49999998459:ℝ)/500000000) * (a x * a x * a x * a x) := by
    funext x; simp only [P]; ring
  rw [e]
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((hd.mul hd).const_mul ((18991117701:ℝ)/1000000000)).add (((hd.mul hd).mul hd).const_mul ((-5118830881:ℝ)/500000000))).add ((((hd.mul hd).mul hd).mul hd).const_mul ((99999998313:ℝ)/1000000000))).add ((hc.mul hd).const_mul ((57485463:ℝ)/1000000000))).add (((hc.mul hd).mul hd).const_mul ((-19999999939:ℝ)/200000000))).add ((((hc.mul hd).mul hd).mul hd).const_mul ((-99999997831:ℝ)/1000000000))).add ((hc.mul hc).const_mul ((29858235323:ℝ)/1000000000))).add (((hc.mul hc).mul hd).const_mul ((19999999979:ℝ)/200000000))).add ((((hc.mul hc).mul hd).mul hd).const_mul ((24999998213:ℝ)/250000000))).add (((hc.mul hc).mul hc).const_mul ((99999999913:ℝ)/1000000000))).add ((((hc.mul hc).mul hc).mul hd).const_mul ((-99999999447:ℝ)/1000000000))).add ((((hc.mul hc).mul hc).mul hc).const_mul ((99999998829:ℝ)/1000000000))).add ((hb.mul hd).const_mul ((1103378651:ℝ)/250000000))).add (((hb.mul hd).mul hd).const_mul ((30102975489:ℝ)/1000000000))).add ((((hb.mul hd).mul hd).mul hd).const_mul ((-9651365209:ℝ)/500000000))).add ((hb.mul hc).const_mul ((1779435183:ℝ)/31250000))).add (((hb.mul hc).mul hd).const_mul ((-1249999993:ℝ)/12500000))).add ((((hb.mul hc).mul hd).mul hd).const_mul ((-99999994899:ℝ)/1000000000))).add (((hb.mul hc).mul hc).const_mul ((12499999993:ℝ)/125000000))).add ((((hb.mul hc).mul hc).mul hd).const_mul ((3999999961:ℝ)/40000000))).add ((((hb.mul hc).mul hc).mul hc).const_mul ((-99999999197:ℝ)/1000000000))).add ((hb.mul hb).const_mul ((1684648113:ℝ)/25000000))).add (((hb.mul hb).mul hd).const_mul ((-1223862873:ℝ)/200000000))).add ((((hb.mul hb).mul hd).mul hd).const_mul ((99999985671:ℝ)/1000000000))).add (((hb.mul hb).mul hc).const_mul ((-49999999753:ℝ)/500000000))).add ((((hb.mul hb).mul hc).mul hd).const_mul ((34384303103:ℝ)/1000000000))).add ((((hb.mul hb).mul hc).mul hc).const_mul ((24999999881:ℝ)/250000000))).add (((hb.mul hb).mul hb).const_mul ((-12243669:ℝ)/625000))).add ((((hb.mul hb).mul hb).mul hd).const_mul ((-19999996249:ℝ)/200000000))).add ((((hb.mul hb).mul hb).mul hc).const_mul ((13016372871:ℝ)/200000000))).add ((((hb.mul hb).mul hb).mul hb).const_mul ((66531166689:ℝ)/1000000000))).add ((ha.mul hd).const_mul ((-15415572073:ℝ)/1000000000))).add (((ha.mul hd).mul hd).const_mul ((-14912074651:ℝ)/1000000000))).add ((((ha.mul hd).mul hd).mul hd).const_mul ((8460189457:ℝ)/250000000))).add ((ha.mul hc).const_mul ((-13401969311:ℝ)/200000000))).add (((ha.mul hc).mul hd).const_mul ((99999999:ℝ)/1000000))).add ((((ha.mul hc).mul hd).mul hd).const_mul ((-12499999737:ℝ)/125000000))).add (((ha.mul hc).mul hc).const_mul ((99999999981:ℝ)/1000000000))).add ((((ha.mul hc).mul hc).mul hd).const_mul ((49999999339:ℝ)/500000000))).add ((((ha.mul hc).mul hc).mul hc).const_mul ((-99999998569:ℝ)/1000000000))).add ((ha.mul hb).const_mul ((-99999999973:ℝ)/1000000000))).add (((ha.mul hb).mul hd).const_mul ((830891471:ℝ)/200000000))).add ((((ha.mul hb).mul hd).mul hd).const_mul ((16390671223:ℝ)/1000000000))).add (((ha.mul hb).mul hc).const_mul ((80405461859:ℝ)/1000000000))).add ((((ha.mul hb).mul hc).mul hd).const_mul ((-99999997487:ℝ)/1000000000))).add ((((ha.mul hb).mul hc).mul hc).const_mul ((99999999367:ℝ)/1000000000))).add (((ha.mul hb).mul hb).const_mul ((24999999471:ℝ)/250000000))).add ((((ha.mul hb).mul hb).mul hd).const_mul ((-49999995233:ℝ)/500000000))).add ((((ha.mul hb).mul hb).mul hc).const_mul ((-99999998489:ℝ)/1000000000))).add ((((ha.mul hb).mul hb).mul hb).const_mul ((-68933746889:ℝ)/1000000000))).add ((ha.mul ha).const_mul ((64193685863:ℝ)/1000000000))).add (((ha.mul ha).mul hd).const_mul ((-99999997757:ℝ)/1000000000))).add ((((ha.mul ha).mul hd).mul hd).const_mul ((24999999437:ℝ)/250000000))).add (((ha.mul ha).mul hc).const_mul ((49999999959:ℝ)/500000000))).add ((((ha.mul ha).mul hc).mul hd).const_mul ((-24999999757:ℝ)/250000000))).add ((((ha.mul ha).mul hc).mul hc).const_mul ((12499999939:ℝ)/125000000))).add (((ha.mul ha).mul hb).const_mul ((-79552935317:ℝ)/1000000000))).add ((((ha.mul ha).mul hb).mul hd).const_mul ((3124999487:ℝ)/31250000))).add ((((ha.mul ha).mul hb).mul hc).const_mul ((-24999999849:ℝ)/250000000))).add ((((ha.mul ha).mul hb).mul hb).const_mul ((49999997893:ℝ)/500000000))).add (((ha.mul ha).mul ha).const_mul ((84561647619:ℝ)/1000000000))).add ((((ha.mul ha).mul ha).mul hd).const_mul ((-29836322693:ℝ)/500000000))).add ((((ha.mul ha).mul ha).mul hc).const_mul ((-6249999979:ℝ)/62500000))).add ((((ha.mul ha).mul ha).mul hb).const_mul ((-24999999651:ℝ)/250000000))).add ((((ha.mul ha).mul ha).mul ha).const_mul ((49999998459:ℝ)/500000000))).congr_deriv (by simp only [dP0, dP1, dP2, dP3, Pi.mul_apply]; ring)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_lb (su si se sv : ℝ) (h1 : |su| ≤ 1) (h2 : |si| ≤ 1) (h3 : |se| ≤ 1) (h4 : |sv| ≤ 1) :
    -((4918041483597:ℝ)/1000000000) ≤ P su si se sv := by
  have t0 := term_lb_pos ((18991117701:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 0 2 h1 h2 h3 h4)
  have t1 := term_lb_neg ((-5118830881:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 0 0 3 h1 h2 h3 h4)
  have t2 := term_lb_pos ((99999998313:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 0 4 h1 h2 h3 h4)
  have t3 := term_lb_pos ((57485463:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 1 1 h1 h2 h3 h4)
  have t4 := term_lb_neg ((-19999999939:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 0 0 1 2 h1 h2 h3 h4)
  have t5 := term_lb_neg ((-99999997831:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 1 3 h1 h2 h3 h4)
  have t6 := term_lb_pos ((29858235323:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 2 0 h1 h2 h3 h4)
  have t7 := term_lb_pos ((19999999979:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 0 0 2 1 h1 h2 h3 h4)
  have t8 := term_lb_pos ((24999998213:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 0 2 2 h1 h2 h3 h4)
  have t9 := term_lb_pos ((99999999913:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 3 0 h1 h2 h3 h4)
  have t10 := term_lb_neg ((-99999999447:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 3 1 h1 h2 h3 h4)
  have t11 := term_lb_pos ((99999998829:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 4 0 h1 h2 h3 h4)
  have t12 := term_lb_pos ((1103378651:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 1 0 1 h1 h2 h3 h4)
  have t13 := term_lb_pos ((30102975489:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 0 2 h1 h2 h3 h4)
  have t14 := term_lb_neg ((-9651365209:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 1 0 3 h1 h2 h3 h4)
  have t15 := term_lb_pos ((1779435183:ℝ)/31250000) _ (by norm_num) (mono_le su si se sv 0 1 1 0 h1 h2 h3 h4)
  have t16 := term_lb_neg ((-1249999993:ℝ)/12500000) _ (by norm_num) (mono_le su si se sv 0 1 1 1 h1 h2 h3 h4)
  have t17 := term_lb_neg ((-99999994899:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 1 2 h1 h2 h3 h4)
  have t18 := term_lb_pos ((12499999993:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 0 1 2 0 h1 h2 h3 h4)
  have t19 := term_lb_pos ((3999999961:ℝ)/40000000) _ (by norm_num) (mono_le su si se sv 0 1 2 1 h1 h2 h3 h4)
  have t20 := term_lb_neg ((-99999999197:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 3 0 h1 h2 h3 h4)
  have t21 := term_lb_pos ((1684648113:ℝ)/25000000) _ (by norm_num) (mono_le su si se sv 0 2 0 0 h1 h2 h3 h4)
  have t22 := term_lb_neg ((-1223862873:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 0 2 0 1 h1 h2 h3 h4)
  have t23 := term_lb_pos ((99999985671:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 2 0 2 h1 h2 h3 h4)
  have t24 := term_lb_neg ((-49999999753:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 2 1 0 h1 h2 h3 h4)
  have t25 := term_lb_pos ((34384303103:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 2 1 1 h1 h2 h3 h4)
  have t26 := term_lb_pos ((24999999881:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 2 2 0 h1 h2 h3 h4)
  have t27 := term_lb_neg ((-12243669:ℝ)/625000) _ (by norm_num) (mono_le su si se sv 0 3 0 0 h1 h2 h3 h4)
  have t28 := term_lb_neg ((-19999996249:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 0 3 0 1 h1 h2 h3 h4)
  have t29 := term_lb_pos ((13016372871:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 0 3 1 0 h1 h2 h3 h4)
  have t30 := term_lb_pos ((66531166689:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 4 0 0 h1 h2 h3 h4)
  have t31 := term_lb_neg ((-15415572073:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 0 1 h1 h2 h3 h4)
  have t32 := term_lb_neg ((-14912074651:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 0 2 h1 h2 h3 h4)
  have t33 := term_lb_pos ((8460189457:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 1 0 0 3 h1 h2 h3 h4)
  have t34 := term_lb_neg ((-13401969311:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 0 1 0 h1 h2 h3 h4)
  have t35 := term_lb_pos ((99999999:ℝ)/1000000) _ (by norm_num) (mono_le su si se sv 1 0 1 1 h1 h2 h3 h4)
  have t36 := term_lb_neg ((-12499999737:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 1 0 1 2 h1 h2 h3 h4)
  have t37 := term_lb_pos ((99999999981:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 2 0 h1 h2 h3 h4)
  have t38 := term_lb_pos ((49999999339:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 0 2 1 h1 h2 h3 h4)
  have t39 := term_lb_neg ((-99999998569:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 3 0 h1 h2 h3 h4)
  have t40 := term_lb_neg ((-99999999973:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 0 0 h1 h2 h3 h4)
  have t41 := term_lb_pos ((830891471:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 1 0 1 h1 h2 h3 h4)
  have t42 := term_lb_pos ((16390671223:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 0 2 h1 h2 h3 h4)
  have t43 := term_lb_pos ((80405461859:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 1 0 h1 h2 h3 h4)
  have t44 := term_lb_neg ((-99999997487:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 1 1 h1 h2 h3 h4)
  have t45 := term_lb_pos ((99999999367:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 2 0 h1 h2 h3 h4)
  have t46 := term_lb_pos ((24999999471:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 1 2 0 0 h1 h2 h3 h4)
  have t47 := term_lb_neg ((-49999995233:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 2 0 1 h1 h2 h3 h4)
  have t48 := term_lb_neg ((-99999998489:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 2 1 0 h1 h2 h3 h4)
  have t49 := term_lb_neg ((-68933746889:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 3 0 0 h1 h2 h3 h4)
  have t50 := term_lb_pos ((64193685863:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 0 0 h1 h2 h3 h4)
  have t51 := term_lb_neg ((-99999997757:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 0 1 h1 h2 h3 h4)
  have t52 := term_lb_pos ((24999999437:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 2 0 0 2 h1 h2 h3 h4)
  have t53 := term_lb_pos ((49999999959:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 2 0 1 0 h1 h2 h3 h4)
  have t54 := term_lb_neg ((-24999999757:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 2 0 1 1 h1 h2 h3 h4)
  have t55 := term_lb_pos ((12499999939:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 2 0 2 0 h1 h2 h3 h4)
  have t56 := term_lb_neg ((-79552935317:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 1 0 0 h1 h2 h3 h4)
  have t57 := term_lb_pos ((3124999487:ℝ)/31250000) _ (by norm_num) (mono_le su si se sv 2 1 0 1 h1 h2 h3 h4)
  have t58 := term_lb_neg ((-24999999849:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 2 1 1 0 h1 h2 h3 h4)
  have t59 := term_lb_pos ((49999997893:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 2 2 0 0 h1 h2 h3 h4)
  have t60 := term_lb_pos ((84561647619:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 3 0 0 0 h1 h2 h3 h4)
  have t61 := term_lb_neg ((-29836322693:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 3 0 0 1 h1 h2 h3 h4)
  have t62 := term_lb_neg ((-6249999979:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 3 0 1 0 h1 h2 h3 h4)
  have t63 := term_lb_neg ((-24999999651:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 3 1 0 0 h1 h2 h3 h4)
  have t64 := term_lb_pos ((49999998459:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 4 0 0 0 h1 h2 h3 h4)
  simp only [P]; linarith

theorem Ys_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => Ys (a x) (b x) (c x) (d x)) ((a' * a t + a t * a') + (b' * b t + b t * b') + (c' * c t + c t * c') + (d' * d t + d t * d')) s t := by
  have e : (fun x => Ys (a x) (b x) (c x) (d x)) = fun x => a x * a x + b x * b x + c x * c x + d x * d x := by
    funext x; simp only [Ys]; ring
  rw [e]
  exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add (hd.mul hd)).congr_deriv (by ring)

set_option maxHeartbeats 4000000 in
theorem bounds_at (n p U I E V : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((996157:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V)
    (r5 : V ≤ ((131117:ℝ)/1000000)) (rI : I ≤ ((487811:ℝ)/50000000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((72593:ℝ)/1250000)) :
    |(U - Us n p) / ((996157:ℝ)/1000000)| ≤ 1 ∧ |(I - p) / ((487811:ℝ)/50000000)| ≤ 1 ∧ |(E - Es p) / ((49693:ℝ)/1250)| ≤ 1 ∧ |(V - Vs n p) / ((131117:ℝ)/1000000)| ≤ 1 ∧
    |(U * (1 - I - U) - U * V - U * E) / ((996157:ℝ)/1000000)| ≤ (93:ℝ) ∧
    |(U * V - γ * I * E - δI * I) / ((487811:ℝ)/50000000)| ≤ (107:ℝ) ∧
    |(c * I - δE * E) / ((49693:ℝ)/1250)| ≤ (10:ℝ) ∧
    |(n + α * δI * I - δV * V) / ((131117:ℝ)/1000000)| ≤ (16:ℝ) := by
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  simp only [l1, l2] at h1 h2
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 ⊢
  norm_num at r4 r5 r6 ⊢
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hI1 : I ≤ ((487811:ℝ)/50000000) := rI
  have hE1 : E ≤ ((49693:ℝ)/1250) := by nlinarith
  have hV1 : V ≤ ((131117:ℝ)/1000000) := by linarith
  have hV2 : 0 ≤ V := by linarith
  have hUs : 0 ≤ Us n p ∧ Us n p ≤ ((996157:ℝ)/1000000) := by simp only [Us, Vs, Es]; constructor <;> linarith
  have hEs : 0 ≤ Es p ∧ Es p ≤ ((49693:ℝ)/1250) := by simp only [Es]; constructor <;> linarith
  have hVs : 0 ≤ Vs n p ∧ Vs n p ≤ ((131117:ℝ)/1000000) ∧ V - Vs n p ≥ -((131117:ℝ)/1000000) := by simp only [Vs]; refine ⟨by linarith, by linarith, by linarith⟩
  have uI : U * I ≤ ((996157:ℝ)/1000000) * ((487811:ℝ)/50000000) := mul_le_mul r1 hI1 hI0 (by norm_num)
  have uU : U * U ≤ ((996157:ℝ)/1000000) * ((996157:ℝ)/1000000) := mul_le_mul r1 r1 hU0 (by norm_num)
  have uV : U * V ≤ ((996157:ℝ)/1000000) * ((131117:ℝ)/1000000) := mul_le_mul r1 hV1 hV2 (by norm_num)
  have uE : U * E ≤ ((996157:ℝ)/1000000) * ((49693:ℝ)/1250) := mul_le_mul r1 hE1 hE0 (by norm_num)
  have iE : I * E ≤ ((487811:ℝ)/50000000) * ((49693:ℝ)/1250) := mul_le_mul hI1 hE1 hE0 (by norm_num)
  have p1 := mul_nonneg hU0 hI0; have p2 := mul_nonneg hU0 hU0
  have p3 := mul_nonneg hU0 hV2; have p4 := mul_nonneg hU0 hE0; have p5 := mul_nonneg hI0 hE0
  refine ⟨bound_div _ (-(Us n p)) (((996157:ℝ)/1000000) - Us n p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-p) (((487811:ℝ)/50000000) - p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-(Es p)) (((49693:ℝ)/1250) - Es p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-((131117:ℝ)/1000000)) (((131117:ℝ)/1000000)) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem main (n : ℝ) (ha : ((571:ℝ)/5000) ≤ n) (hb : n ≤ ((59:ℝ)/500)) :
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
  set su : ℝ → ℝ := fun t => (U t - Us n p) / ((996157:ℝ)/1000000) with hsu
  set si : ℝ → ℝ := fun t => (I t - p) / ((487811:ℝ)/50000000) with hsi
  set se : ℝ → ℝ := fun t => (E t - Es p) / ((49693:ℝ)/1250) with hse
  set sv : ℝ → ℝ := fun t => (V t - Vs n p) / ((131117:ℝ)/1000000) with hsv
  have dsu := fun t ht => ((hU t ht).sub_const (Us n p)).div_const ((996157:ℝ)/1000000)
  have dsi := fun t ht => ((hI t ht).sub_const p).div_const ((487811:ℝ)/50000000)
  have dse := fun t ht => ((hE t ht).sub_const (Es p)).div_const ((49693:ℝ)/1250)
  have dsv := fun t ht => ((hV t ht).sub_const (Vs n p)).div_const ((131117:ℝ)/1000000)
  have keyT : ∀ t, T ≤ t → tau * Ys (su t) (si t) (se t) (sv t) ≤ -Wd n p (su t) (si t) (se t) (sv t) := by
    intro t ht
    have t0 : 0 ≤ t := le_trans hT ht
    obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t ht
    exact key_x n p (U t) (I t) (E t) (V t) ha hb hp1 hp2 hh (Upos t t0).le (nn t t0).1 (nn t t0).2.1
      h1 h2 h3 hI' h4 h5 h6 (h7 1 (by simp)) (h7 3 (by simp)) (h7 10 (by simp)) (h7 30 (by simp))
      (h7 100 (by simp)) (h7 300 (by simp)) (h7 1000 (by simp)) (h7 3000 (by simp))
  set w : ℝ → ℝ := fun t => (U t - Us n p - Us n p * Real.log (U t / Us n p)) +
    (P (su t) (si t) (se t) (sv t) + ((4918041483597:ℝ)/1000000000)) with hw
  have dw : ∀ t, 0 ≤ t → HasDerivWithinAt w (Wd n p (su t) (si t) (se t) (sv t)) (Ici 0) t := by
    intro t ht
    have h1 := Aux.vol_hasDeriv (hU t ht) (Upos t ht) Uspos
    have h2 := (P_hasDeriv (dsu t ht) (dsi t ht) (dse t ht) (dsv t ht)).add_const ((4918041483597:ℝ)/1000000000)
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
  set FU : ℝ → ℝ := fun t => (U t * (1 - I t - U t) - U t * V t - U t * E t) / ((996157:ℝ)/1000000) with hFU
  set FI : ℝ → ℝ := fun t => (U t * V t - γ * I t * E t - δI * I t) / ((487811:ℝ)/50000000) with hFI
  set FE : ℝ → ℝ := fun t => (c * I t - δE * E t) / ((49693:ℝ)/1250) with hFE
  set FV : ℝ → ℝ := fun t => (n + α * δI * I t - δV * V t) / ((131117:ℝ)/1000000) with hFV
  have hLip := Aux.lip_of_deriv_bound (g := g) (T := T)
      (g' := fun t => (FU t * su t + su t * FU t) + (FI t * si t + si t * FI t) +
        (FE t * se t + se t * FE t) + (FV t * sv t + sv t * FV t))
      (L := 2 * (93:ℝ) + 2 * (107:ℝ) + 2 * (10:ℝ) + 2 * (16:ℝ))
      (fun t ht => Ys_hasDeriv ((dsu t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsi t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dse t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsv t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT)))
      (fun t ht => by
        have t0 : 0 ≤ t := le_trans hT ht
        obtain ⟨h1, h2, h3, hI', h4, -, -, -⟩ := hR t ht
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bounds_at n p (U t) (I t) (E t) (V t) ha hb hp1 hp2
          (Upos t t0).le (nn t t0).1 (nn t t0).2.1 h1 h2 h3 hI' h4
        have a1 := abs_term 1 (su t) (FU t) (93:ℝ) (by norm_num) b1 b5
        have a2 := abs_term 1 (si t) (FI t) (107:ℝ) (by norm_num) b2 b6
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
  · have := (tendsto_const_nhds (x := Us n p)).add (tsu.const_mul ((996157:ℝ)/1000000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsu]; field_simp; ring
  · have := (tendsto_const_nhds (x := p)).add (tsi.const_mul ((487811:ℝ)/50000000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsi]; field_simp; ring
  · have := (tendsto_const_nhds (x := Es p)).add (tse.const_mul ((49693:ℝ)/1250))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hse]; field_simp; ring
  · have := (tendsto_const_nhds (x := Vs n p)).add (tsv.const_mul ((131117:ℝ)/1000000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsv]; field_simp; ring

end MF0p1142_0p118

end

end Bio.oncolytic_virotherapy_abernathy_conjecture
