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
import «K0p131_0p1497»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

noncomputable section

namespace MK0p131_0p1497

open Aux IGen IGen4 K0p131_0p1497

theorem br1 (n : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) : 0 < hp n (l1 n) := by
  have e : hp n (l1 n) = (((-836739198673212499677228092981302637589422330640494208103:ℝ)/54332591688642910864375000000000000000000000000000000000000)*n^2 + ((11752719363056991523873236243607667805737898165801832477406502139:ℝ)/2716629584432145543218750000000000000000000000000000000000000000000)*n + ((-164070947753756525639056320538511550483004020703389384998144577861966207:ℝ)/543325916886429108643750000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l1]; ring
  rw [e]; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem br2 (n : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) : hp n (l2 n) < 0 := by
  have e : hp n (l2 n) = (((-836739198673212499677228092981302637589422330640494208103:ℝ)/54332591688642910864375000000000000000000000000000000000000)*n^2 + ((23420648102917925918952408249400441207027303063342109387502529147:ℝ)/5433259168864291086437500000000000000000000000000000000000000000000)*n + ((-656647188357640495677212288862163204163835011003379496025960292748671103:ℝ)/2173303667545716434575000000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l2]; ring
  rw [e]; nlinarith [sq_nonneg (n - ((139951:ℝ)/1000000))]

theorem exists_root (n : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) : ∃ p, l1 n ≤ p ∧ p ≤ l2 n ∧ hp n p = 0 := by
  have hle : l1 n ≤ l2 n := by simp only [l1, l2]; linarith
  have hc : Continuous (fun p => hp n p) := by unfold hp Us Vs Es; fun_prop
  obtain ⟨p, hp', hz⟩ := intermediate_value_Icc' hle hc.continuousOn ⟨(br2 n ha hb).le, (br1 n ha hb).le⟩
  exact ⟨p, hp'.1, hp'.2, hz⟩

theorem pbounds (n p : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) :
    ((4002732330864244329:ℝ)/50000000000000000000000) ≤ p ∧ p ≤ ((8009609560417169017:ℝ)/100000000000000000000000) := by
  simp only [l1, l2] at h1 h2; constructor <;> linarith

theorem equil (n p : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0) :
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
theorem region (n : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      U t ≤ ((982543:ℝ)/1000000) ∧ n / δV - 1 / 100000 ≤ V t ∧
      V t ≤ (n + α * δI * ((24099:ℝ)/500000)) / δV + 1 / 1000000 ∧ I t ≤ ((24099:ℝ)/500000) ∧
      I t + γ * E t ^ 2 / (2 * c) ≤ ((284931:ℝ)/1000000) ∧
      139 * (V t - n / δE) - 1 / 10000 ≤ E t ∧
      U t + I t + (99 / 100 * δI / c) * E t ≤ 1 + 1 / 10000 ∧
      (∀ lam ∈ ({1, 3, 10, 30, 100, 300, 1000, 3000} : Finset ℝ),
        lam * (I t - lam * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * lam)) - E t ≤ 1 / 10000) := by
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
  have hUcap : 1 - (n / δV - 1 / 100000) + 1 / 100000 ≤ ((982543:ℝ)/1000000) := by rw [eδV]; linarith
  have hUc' : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ ((982543:ℝ)/1000000) :=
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

  have z1 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((10001:ℝ)/10000) ((13128077:ℝ)/1000000) 300 ((391362393:ℝ)/1000000000) hUc' z0
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z2 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((391362393:ℝ)/1000000000) ((25748019:ℝ)/5000000) 300 ((191813451:ℝ)/1000000000) hUc' z1
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z3 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((191813451:ℝ)/1000000000) ((1267099:ℝ)/500000) 300 ((116752331:ℝ)/1000000000) hUc' z2
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z4 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((116752331:ℝ)/1000000000) ((3876007:ℝ)/2500000) 300 ((84123319:ℝ)/1000000000) hUc' z3
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z5 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((84123319:ℝ)/1000000000) ((5613739:ℝ)/5000000) 300 ((8522143:ℝ)/125000000) hUc' z4
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z6 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((8522143:ℝ)/125000000) ((9137479:ℝ)/10000000) 300 ((29854711:ℝ)/500000000) hUc' z5
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z7 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((29854711:ℝ)/500000000) ((8027649:ℝ)/10000000) 300 ((27479019:ℝ)/500000000) hUc' z6
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z8 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((27479019:ℝ)/500000000) ((1480981:ℝ)/2000000) 300 ((13048959:ℝ)/250000000) hUc' z7
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z9 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((13048959:ℝ)/250000000) ((3521437:ℝ)/5000000) 300 ((12638431:ℝ)/250000000) hUc' z8
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z10 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((12638431:ℝ)/250000000) ((136553:ℝ)/200000) 300 ((619547:ℝ)/12500000) hUc' z9
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z11 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((619547:ℝ)/12500000) ((6697899:ℝ)/10000000) 300 ((48961733:ℝ)/1000000000) hUc' z10
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z12 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((48961733:ℝ)/1000000000) ((3309497:ℝ)/5000000) 300 ((48593647:ℝ)/1000000000) hUc' z11
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z13 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((48593647:ℝ)/1000000000) ((26283:ℝ)/40000) 300 ((302299:ℝ)/6250000) hUc' z12
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z14 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((302299:ℝ)/6250000) ((1308231:ℝ)/2000000) 300 ((9645807:ℝ)/200000000) hUc' z13
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z15 := c7step n ((1497:ℝ)/10000) hb U I E V hsol hU0 hI0 hE0 hV0 ((982543:ℝ)/1000000) ((9645807:ℝ)/200000000) ((3261481:ℝ)/5000000) 300 ((24099:ℝ)/500000) hUc' z14
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have zF := z15
  obtain ⟨T4, hT4, hVc⟩ := cut_Vcap I V n α δI δV ((24099:ℝ)/500000) (1 / 1000000) _
    (by norm_num [α, δI]) (by norm_num [δV]) (by norm_num) zF.choose_spec.1 hV zF.choose_spec.2
  obtain ⟨T5, hT5, hC1⟩ := cut_C1 I E V c δE α δI δV n 139 (1 / 10000) (by norm_num [δE])
    (by norm_num) (by norm_num [α, δI, c]) (by norm_num [δE, δV]) (by norm_num) hE hV hI0 hV0
  have hVcap : (n + α * δI * ((24099:ℝ)/500000)) / δV + 1 / 1000000 ≤ ((326107:ℝ)/500000) := by
    rw [eδV, eα, eδI]; linarith
  have hU5 : ∀ t, T2 ≤ t → U t ≤ ((982543:ℝ)/1000000) := fun t ht => le_trans (hUc t ht) hUcap
  have hV5 : ∀ t, T4 ≤ t → V t ≤ ((326107:ℝ)/500000) := fun t ht => le_trans (hVc t ht) hVcap
  obtain ⟨T6, hT6, hb6⟩ := ev_and ⟨T2, hT2, hU5⟩ ⟨T4, hT4, hV5⟩
  have C5 : ∀ lam : ℝ, 0 < lam → δE * lam < c →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
        lam * (I t - lam * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * lam)) - E t ≤ 1 / 10000 :=
    fun lam hl hcl => cut_C5 U I E V γ δI c δE lam ((982543:ℝ)/1000000) ((326107:ℝ)/500000) (1 / 10000) T6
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
  obtain ⟨TZ, hTZ, hZ'⟩ := cut_C6 U I E V γ δI c δE (2 * δE) ((982543:ℝ)/1000000) ((326107:ℝ)/500000) (1 / 1000000) T6
    (by norm_num [γ]) (by norm_num [c]) (by norm_num [δE]) (by norm_num [δE, δI]) le_rfl (by norm_num) hT6
    hI hE hU0 hI0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  have hZc : (((982543:ℝ)/1000000):ℝ) * ((326107:ℝ)/500000) / (2 * δE) + 1 / 1000000 ≤ ((284931:ℝ)/1000000) := by norm_num [δE]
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

theorem Geq0 (n p U I E V : ℝ) : G0 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((1:ℝ)*U) / ((393:ℝ)/400) := by
  simp only [G0, Us, Vs, Es]; ring

theorem Geq1 (n p U I E V : ℝ) : G1 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1:ℝ)*U + ((982543:ℝ)/1000000)) / ((393:ℝ)/400) := by
  simp only [G1, Us, Vs, Es]; ring

theorem Geq2 (n p U I E V : ℝ) : G2 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((1:ℝ)*I) / ((241:ℝ)/5000) := by
  simp only [G2, Us, Vs, Es]; ring

theorem Geq3 (n p U I E V : ℝ) : G3 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1:ℝ)*I + ((24099:ℝ)/500000)) / ((241:ℝ)/5000) := by
  simp only [G3, Us, Vs, Es]; ring

theorem Geq4 (n p U I E V : ℝ) : G4 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((1:ℝ)*E) / ((4403:ℝ)/50) := by
  simp only [G4, Us, Vs, Es]; ring

theorem Geq5 (n p U I E V : ℝ) : G5 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1:ℝ)*E + ((880567:ℝ)/10000)) / ((4403:ℝ)/50) := by
  simp only [G5, Us, Vs, Es]; ring

theorem Geq6 (n p U I E V : ℝ) : G6 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((1:ℝ)*V + ((-19800:ℝ)/148387)*n) / ((3261:ℝ)/5000) := by
  simp only [G6, Us, Vs, Es]; ring

theorem Geq7 (n p U I E V : ℝ) : G7 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1:ℝ)*V + ((326107:ℝ)/500000)) / ((3261:ℝ)/5000) := by
  simp only [G7, Us, Vs, Es]; ring

theorem Geq8 (n p U I E V : ℝ) : G8 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((1:ℝ)*E + (-139:ℝ)*V + ((13900000:ℝ)/112903)*n + ((1:ℝ)/10000)) / ((4533:ℝ)/50) := by
  simp only [G8, Us, Vs, Es]; ring

theorem Geq9 (n p U I E V : ℝ) : G9 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1:ℝ)*U + (-1:ℝ)*I + ((-31935519:ℝ)/135796000000)*E + ((10001:ℝ)/10000)) / ((393:ℝ)/400) := by
  simp only [G9, Us, Vs, Es]; ring

theorem Geq10 (n p U I E V : ℝ) : G10 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1:ℝ)*I + (1:ℝ)*E + ((999337698601:ℝ)/6789235485000000)) / ((4403:ℝ)/50) := by
  simp only [G10, Us, Vs, Es]; ring

theorem Geq11 (n p U I E V : ℝ) : G11 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-3:ℝ)*I + (1:ℝ)*E + ((3562537996409:ℝ)/6788106455000000)) / ((4403:ℝ)/50) := by
  simp only [G11, Us, Vs, Es]; ring

theorem Geq12 (n p U I E V : ℝ) : G12 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-10:ℝ)*I + (1:ℝ)*E + ((327198304951:ℝ)/67841548500000)) / ((4403:ℝ)/50) := by
  simp only [G12, Us, Vs, Es]; ring

theorem Geq13 (n p U I E V : ℝ) : G13 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-30:ℝ)*I + (1:ℝ)*E + ((2890500215459:ℝ)/67728645500000)) / ((4403:ℝ)/50) := by
  simp only [G13, Us, Vs, Es]; ring

theorem Geq14 (n p U I E V : ℝ) : G14 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-100:ℝ)*I + (1:ℝ)*E + ((160240741793:ℝ)/336667425000)) / ((4403:ℝ)/50) := by
  simp only [G14, Us, Vs, Es]; ring

theorem Geq15 (n p U I E V : ℝ) : G15 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-300:ℝ)*I + (1:ℝ)*E + ((720948388841:ℝ)/165511137500)) / ((4403:ℝ)/50) := by
  simp only [G15, Us, Vs, Es]; ring

theorem Geq16 (n p U I E V : ℝ) : G16 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1000:ℝ)*I + (1:ℝ)*E + ((640829545259:ℝ)/12450570000)) / ((4403:ℝ)/50) := by
  simp only [G16, Us, Vs, Es]; ring

theorem Geq17 (n p U I E V : ℝ) : G17 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-3000:ℝ)*I + (1:ℝ)*E + ((5767455721069:ℝ)/10192510000)) / ((2833:ℝ)/5) := by
  simp only [G17, Us, Vs, Es]; ring

theorem Geq18 (n p U I E V : ℝ) : G18 n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) = ((-1:ℝ)*I + ((-5:ℝ)/135796)*E^2 + ((67898000000000:ℝ)/12747087409)*p^2 + ((-21747830190704917296343:ℝ)/25494174818000000000000)*p + ((116239223325667918376135327103961383944295301:ℝ)/407906797088000000000000000000000000000000000)) / ((571:ℝ)/2000) := by
  simp only [G18, Us, Vs, Es]; ring

set_option maxHeartbeats 4000000 in
theorem key_x (n p U I E V : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((982543:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V) (r5 : V ≤ (n + α * δI * ((24099:ℝ)/500000)) / δV + 1 / 1000000) (rI : I ≤ ((24099:ℝ)/500000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((284931:ℝ)/1000000)) (r7 : 139 * (V - n / δE) - 1 / 10000 ≤ E) (r8 : U + I + (99 / 100 * δI / c) * E ≤ 1 + 1 / 10000) (c5_0 : (1:ℝ) * (I - (1:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (1:ℝ))) - E ≤ 1 / 10000) (c5_1 : (3:ℝ) * (I - (3:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (3:ℝ))) - E ≤ 1 / 10000) (c5_2 : (10:ℝ) * (I - (10:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (10:ℝ))) - E ≤ 1 / 10000) (c5_3 : (30:ℝ) * (I - (30:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (30:ℝ))) - E ≤ 1 / 10000) (c5_4 : (100:ℝ) * (I - (100:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (100:ℝ))) - E ≤ 1 / 10000) (c5_5 : (300:ℝ) * (I - (300:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (300:ℝ))) - E ≤ 1 / 10000) (c5_6 : (1000:ℝ) * (I - (1000:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (1000:ℝ))) - E ≤ 1 / 10000) (c5_7 : (3000:ℝ) * (I - (3000:ℝ) * ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) / (c - δE * (3000:ℝ))) - E ≤ 1 / 10000) :
    tau * Ys ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) ≤ -Wd n p ((U - Us n p) / ((982543:ℝ)/1000000)) ((I - p) / ((24099:ℝ)/500000)) ((E - Es p) / ((880567:ℝ)/10000)) ((V - Vs n p) / ((326107:ℝ)/500000)) := by
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  norm_num at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hEc : E ≤ ((880567:ℝ)/10000) := by nlinarith
  have hEm := sq_nonneg (((1357960000:ℝ)/112903) * p - ((21747830190704917296343:ℝ)/22580600000000000000000))
  apply key n p _ _ _ _ ha hb h1 h2 hh (by rw [Geq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq18]; apply div_nonneg _ (by norm_num); linarith)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => P (a x) (b x) (c x) (d x)) (dP0 (a t) (b t) (c t) (d t) * a' + dP1 (a t) (b t) (c t) (d t) * b' + dP2 (a t) (b t) (c t) (d t) * c' + dP3 (a t) (b t) (c t) (d t) * d') s t := by
  have e : (fun x => P (a x) (b x) (c x) (d x)) = fun x => ((945410677:ℝ)/250000000) * (d x * d x) + ((5680780949:ℝ)/1000000000) * (d x * d x * d x) + ((99999945453:ℝ)/1000000000) * (d x * d x * d x * d x) + ((-2135095393:ℝ)/1000000000) * (c x * d x) + ((-99999999283:ℝ)/1000000000) * (c x * d x * d x) + ((2483115127:ℝ)/100000000) * (c x * d x * d x * d x) + ((1216758919:ℝ)/40000000) * (c x * c x) + ((999999997:ℝ)/10000000) * (c x * c x * d x) + ((19999999491:ℝ)/200000000) * (c x * c x * d x * d x) + ((-5868220553:ℝ)/62500000) * (c x * c x * c x) + ((11196643753:ℝ)/1000000000) * (c x * c x * c x * d x) + ((99999999689:ℝ)/1000000000) * (c x * c x * c x * c x) + ((349102027:ℝ)/62500000) * (b x * d x) + ((-99999999729:ℝ)/1000000000) * (b x * d x * d x) + ((24999980951:ℝ)/250000000) * (b x * d x * d x * d x) + ((43758241423:ℝ)/500000000) * (b x * c x) + ((-99999999847:ℝ)/1000000000) * (b x * c x * d x) + ((49999996899:ℝ)/500000000) * (b x * c x * d x * d x) + ((-99999999051:ℝ)/1000000000) * (b x * c x * c x) + ((49999999443:ℝ)/500000000) * (b x * c x * c x * d x) + ((49999999599:ℝ)/500000000) * (b x * c x * c x * c x) + ((99999999997:ℝ)/1000000000) * (b x * b x) + ((-499999999:ℝ)/5000000) * (b x * b x * d x) + ((-2022950989:ℝ)/25000000) * (b x * b x * d x * d x) + ((-24999999979:ℝ)/250000000) * (b x * b x * c x) + ((99999997137:ℝ)/1000000000) * (b x * b x * c x * d x) + ((12499999953:ℝ)/125000000) * (b x * b x * c x * c x) + ((3124999971:ℝ)/31250000) * (b x * b x * b x) + ((-49999997991:ℝ)/500000000) * (b x * b x * b x * d x) + ((3999999847:ℝ)/40000000) * (b x * b x * b x * c x) + ((99999998647:ℝ)/1000000000) * (b x * b x * b x * b x) + ((-1022585541:ℝ)/1000000000) * (a x * d x) + ((19999998911:ℝ)/200000000) * (a x * d x * d x) + ((-3124999929:ℝ)/31250000) * (a x * d x * d x * d x) + ((-860049567:ℝ)/50000000) * (a x * c x) + ((-49999999943:ℝ)/500000000) * (a x * c x * d x) + ((-95947773431:ℝ)/1000000000) * (a x * c x * d x * d x) + ((29833551589:ℝ)/500000000) * (a x * c x * c x) + ((49999999809:ℝ)/500000000) * (a x * c x * c x * d x) + ((19999999879:ℝ)/200000000) * (a x * c x * c x * c x) + ((-13142282947:ℝ)/500000000) * (a x * b x) + ((46224251899:ℝ)/1000000000) * (a x * b x * d x) + ((-24999999559:ℝ)/250000000) * (a x * b x * d x * d x) + ((-19999999983:ℝ)/200000000) * (a x * b x * c x) + ((-66527258627:ℝ)/1000000000) * (a x * b x * c x * d x) + ((99999999803:ℝ)/1000000000) * (a x * b x * c x * c x) + ((-4438034801:ℝ)/200000000) * (a x * b x * b x) + ((-19999999661:ℝ)/200000000) * (a x * b x * b x * d x) + ((-24999999007:ℝ)/250000000) * (a x * b x * b x * c x) + ((1812939771:ℝ)/62500000) * (a x * b x * b x * b x) + ((-1014697633:ℝ)/500000000) * (a x * a x) + ((9957319099:ℝ)/1000000000) * (a x * a x * d x) + ((99999997729:ℝ)/1000000000) * (a x * a x * d x * d x) + ((28224456317:ℝ)/1000000000) * (a x * a x * c x) + ((4999999979:ℝ)/50000000) * (a x * a x * c x * d x) + ((99999999953:ℝ)/1000000000) * (a x * a x * c x * c x) + ((56893459:ℝ)/10000000) * (a x * a x * b x) + ((950238287:ℝ)/62500000) * (a x * a x * b x * d x) + ((-5086530249:ℝ)/125000000) * (a x * a x * b x * c x) + ((99999999809:ℝ)/1000000000) * (a x * a x * b x * b x) + ((2674560297:ℝ)/200000000) * (a x * a x * a x) + ((-10625294083:ℝ)/500000000) * (a x * a x * a x * d x) + ((-11760442453:ℝ)/200000000) * (a x * a x * a x * c x) + ((-19470365611:ℝ)/500000000) * (a x * a x * a x * b x) + ((2387784207:ℝ)/500000000) * (a x * a x * a x * a x) := by
    funext x; simp only [P]; ring
  rw [e]
  exact ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((hd.mul hd).const_mul ((945410677:ℝ)/250000000)).add (((hd.mul hd).mul hd).const_mul ((5680780949:ℝ)/1000000000))).add ((((hd.mul hd).mul hd).mul hd).const_mul ((99999945453:ℝ)/1000000000))).add ((hc.mul hd).const_mul ((-2135095393:ℝ)/1000000000))).add (((hc.mul hd).mul hd).const_mul ((-99999999283:ℝ)/1000000000))).add ((((hc.mul hd).mul hd).mul hd).const_mul ((2483115127:ℝ)/100000000))).add ((hc.mul hc).const_mul ((1216758919:ℝ)/40000000))).add (((hc.mul hc).mul hd).const_mul ((999999997:ℝ)/10000000))).add ((((hc.mul hc).mul hd).mul hd).const_mul ((19999999491:ℝ)/200000000))).add (((hc.mul hc).mul hc).const_mul ((-5868220553:ℝ)/62500000))).add ((((hc.mul hc).mul hc).mul hd).const_mul ((11196643753:ℝ)/1000000000))).add ((((hc.mul hc).mul hc).mul hc).const_mul ((99999999689:ℝ)/1000000000))).add ((hb.mul hd).const_mul ((349102027:ℝ)/62500000))).add (((hb.mul hd).mul hd).const_mul ((-99999999729:ℝ)/1000000000))).add ((((hb.mul hd).mul hd).mul hd).const_mul ((24999980951:ℝ)/250000000))).add ((hb.mul hc).const_mul ((43758241423:ℝ)/500000000))).add (((hb.mul hc).mul hd).const_mul ((-99999999847:ℝ)/1000000000))).add ((((hb.mul hc).mul hd).mul hd).const_mul ((49999996899:ℝ)/500000000))).add (((hb.mul hc).mul hc).const_mul ((-99999999051:ℝ)/1000000000))).add ((((hb.mul hc).mul hc).mul hd).const_mul ((49999999443:ℝ)/500000000))).add ((((hb.mul hc).mul hc).mul hc).const_mul ((49999999599:ℝ)/500000000))).add ((hb.mul hb).const_mul ((99999999997:ℝ)/1000000000))).add (((hb.mul hb).mul hd).const_mul ((-499999999:ℝ)/5000000))).add ((((hb.mul hb).mul hd).mul hd).const_mul ((-2022950989:ℝ)/25000000))).add (((hb.mul hb).mul hc).const_mul ((-24999999979:ℝ)/250000000))).add ((((hb.mul hb).mul hc).mul hd).const_mul ((99999997137:ℝ)/1000000000))).add ((((hb.mul hb).mul hc).mul hc).const_mul ((12499999953:ℝ)/125000000))).add (((hb.mul hb).mul hb).const_mul ((3124999971:ℝ)/31250000))).add ((((hb.mul hb).mul hb).mul hd).const_mul ((-49999997991:ℝ)/500000000))).add ((((hb.mul hb).mul hb).mul hc).const_mul ((3999999847:ℝ)/40000000))).add ((((hb.mul hb).mul hb).mul hb).const_mul ((99999998647:ℝ)/1000000000))).add ((ha.mul hd).const_mul ((-1022585541:ℝ)/1000000000))).add (((ha.mul hd).mul hd).const_mul ((19999998911:ℝ)/200000000))).add ((((ha.mul hd).mul hd).mul hd).const_mul ((-3124999929:ℝ)/31250000))).add ((ha.mul hc).const_mul ((-860049567:ℝ)/50000000))).add (((ha.mul hc).mul hd).const_mul ((-49999999943:ℝ)/500000000))).add ((((ha.mul hc).mul hd).mul hd).const_mul ((-95947773431:ℝ)/1000000000))).add (((ha.mul hc).mul hc).const_mul ((29833551589:ℝ)/500000000))).add ((((ha.mul hc).mul hc).mul hd).const_mul ((49999999809:ℝ)/500000000))).add ((((ha.mul hc).mul hc).mul hc).const_mul ((19999999879:ℝ)/200000000))).add ((ha.mul hb).const_mul ((-13142282947:ℝ)/500000000))).add (((ha.mul hb).mul hd).const_mul ((46224251899:ℝ)/1000000000))).add ((((ha.mul hb).mul hd).mul hd).const_mul ((-24999999559:ℝ)/250000000))).add (((ha.mul hb).mul hc).const_mul ((-19999999983:ℝ)/200000000))).add ((((ha.mul hb).mul hc).mul hd).const_mul ((-66527258627:ℝ)/1000000000))).add ((((ha.mul hb).mul hc).mul hc).const_mul ((99999999803:ℝ)/1000000000))).add (((ha.mul hb).mul hb).const_mul ((-4438034801:ℝ)/200000000))).add ((((ha.mul hb).mul hb).mul hd).const_mul ((-19999999661:ℝ)/200000000))).add ((((ha.mul hb).mul hb).mul hc).const_mul ((-24999999007:ℝ)/250000000))).add ((((ha.mul hb).mul hb).mul hb).const_mul ((1812939771:ℝ)/62500000))).add ((ha.mul ha).const_mul ((-1014697633:ℝ)/500000000))).add (((ha.mul ha).mul hd).const_mul ((9957319099:ℝ)/1000000000))).add ((((ha.mul ha).mul hd).mul hd).const_mul ((99999997729:ℝ)/1000000000))).add (((ha.mul ha).mul hc).const_mul ((28224456317:ℝ)/1000000000))).add ((((ha.mul ha).mul hc).mul hd).const_mul ((4999999979:ℝ)/50000000))).add ((((ha.mul ha).mul hc).mul hc).const_mul ((99999999953:ℝ)/1000000000))).add (((ha.mul ha).mul hb).const_mul ((56893459:ℝ)/10000000))).add ((((ha.mul ha).mul hb).mul hd).const_mul ((950238287:ℝ)/62500000))).add ((((ha.mul ha).mul hb).mul hc).const_mul ((-5086530249:ℝ)/125000000))).add ((((ha.mul ha).mul hb).mul hb).const_mul ((99999999809:ℝ)/1000000000))).add (((ha.mul ha).mul ha).const_mul ((2674560297:ℝ)/200000000))).add ((((ha.mul ha).mul ha).mul hd).const_mul ((-10625294083:ℝ)/500000000))).add ((((ha.mul ha).mul ha).mul hc).const_mul ((-11760442453:ℝ)/200000000))).add ((((ha.mul ha).mul ha).mul hb).const_mul ((-19470365611:ℝ)/500000000))).add ((((ha.mul ha).mul ha).mul ha).const_mul ((2387784207:ℝ)/500000000))).congr_deriv (by simp only [dP0, dP1, dP2, dP3, Pi.mul_apply]; ring)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem P_lb (su si se sv : ℝ) (h1 : |su| ≤ 1) (h2 : |si| ≤ 1) (h3 : |se| ≤ 1) (h4 : |sv| ≤ 1) :
    -((2224483003243:ℝ)/500000000) ≤ P su si se sv := by
  have t0 := term_lb_pos ((945410677:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 0 0 2 h1 h2 h3 h4)
  have t1 := term_lb_pos ((5680780949:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 0 3 h1 h2 h3 h4)
  have t2 := term_lb_pos ((99999945453:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 0 4 h1 h2 h3 h4)
  have t3 := term_lb_neg ((-2135095393:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 1 1 h1 h2 h3 h4)
  have t4 := term_lb_neg ((-99999999283:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 1 2 h1 h2 h3 h4)
  have t5 := term_lb_pos ((2483115127:ℝ)/100000000) _ (by norm_num) (mono_le su si se sv 0 0 1 3 h1 h2 h3 h4)
  have t6 := term_lb_pos ((1216758919:ℝ)/40000000) _ (by norm_num) (mono_le su si se sv 0 0 2 0 h1 h2 h3 h4)
  have t7 := term_lb_pos ((999999997:ℝ)/10000000) _ (by norm_num) (mono_le su si se sv 0 0 2 1 h1 h2 h3 h4)
  have t8 := term_lb_pos ((19999999491:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 0 0 2 2 h1 h2 h3 h4)
  have t9 := term_lb_neg ((-5868220553:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 0 0 3 0 h1 h2 h3 h4)
  have t10 := term_lb_pos ((11196643753:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 3 1 h1 h2 h3 h4)
  have t11 := term_lb_pos ((99999999689:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 0 4 0 h1 h2 h3 h4)
  have t12 := term_lb_pos ((349102027:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 0 1 0 1 h1 h2 h3 h4)
  have t13 := term_lb_neg ((-99999999729:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 0 2 h1 h2 h3 h4)
  have t14 := term_lb_pos ((24999980951:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 1 0 3 h1 h2 h3 h4)
  have t15 := term_lb_pos ((43758241423:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 1 1 0 h1 h2 h3 h4)
  have t16 := term_lb_neg ((-99999999847:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 1 1 h1 h2 h3 h4)
  have t17 := term_lb_pos ((49999996899:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 1 1 2 h1 h2 h3 h4)
  have t18 := term_lb_neg ((-99999999051:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 1 2 0 h1 h2 h3 h4)
  have t19 := term_lb_pos ((49999999443:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 1 2 1 h1 h2 h3 h4)
  have t20 := term_lb_pos ((49999999599:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 1 3 0 h1 h2 h3 h4)
  have t21 := term_lb_pos ((99999999997:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 2 0 0 h1 h2 h3 h4)
  have t22 := term_lb_neg ((-499999999:ℝ)/5000000) _ (by norm_num) (mono_le su si se sv 0 2 0 1 h1 h2 h3 h4)
  have t23 := term_lb_neg ((-2022950989:ℝ)/25000000) _ (by norm_num) (mono_le su si se sv 0 2 0 2 h1 h2 h3 h4)
  have t24 := term_lb_neg ((-24999999979:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 0 2 1 0 h1 h2 h3 h4)
  have t25 := term_lb_pos ((99999997137:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 2 1 1 h1 h2 h3 h4)
  have t26 := term_lb_pos ((12499999953:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 0 2 2 0 h1 h2 h3 h4)
  have t27 := term_lb_pos ((3124999971:ℝ)/31250000) _ (by norm_num) (mono_le su si se sv 0 3 0 0 h1 h2 h3 h4)
  have t28 := term_lb_neg ((-49999997991:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 0 3 0 1 h1 h2 h3 h4)
  have t29 := term_lb_pos ((3999999847:ℝ)/40000000) _ (by norm_num) (mono_le su si se sv 0 3 1 0 h1 h2 h3 h4)
  have t30 := term_lb_pos ((99999998647:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 0 4 0 0 h1 h2 h3 h4)
  have t31 := term_lb_neg ((-1022585541:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 0 1 h1 h2 h3 h4)
  have t32 := term_lb_pos ((19999998911:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 0 0 2 h1 h2 h3 h4)
  have t33 := term_lb_neg ((-3124999929:ℝ)/31250000) _ (by norm_num) (mono_le su si se sv 1 0 0 3 h1 h2 h3 h4)
  have t34 := term_lb_neg ((-860049567:ℝ)/50000000) _ (by norm_num) (mono_le su si se sv 1 0 1 0 h1 h2 h3 h4)
  have t35 := term_lb_neg ((-49999999943:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 0 1 1 h1 h2 h3 h4)
  have t36 := term_lb_neg ((-95947773431:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 0 1 2 h1 h2 h3 h4)
  have t37 := term_lb_pos ((29833551589:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 0 2 0 h1 h2 h3 h4)
  have t38 := term_lb_pos ((49999999809:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 0 2 1 h1 h2 h3 h4)
  have t39 := term_lb_pos ((19999999879:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 0 3 0 h1 h2 h3 h4)
  have t40 := term_lb_neg ((-13142282947:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 1 1 0 0 h1 h2 h3 h4)
  have t41 := term_lb_pos ((46224251899:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 0 1 h1 h2 h3 h4)
  have t42 := term_lb_neg ((-24999999559:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 1 1 0 2 h1 h2 h3 h4)
  have t43 := term_lb_neg ((-19999999983:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 1 1 0 h1 h2 h3 h4)
  have t44 := term_lb_neg ((-66527258627:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 1 1 h1 h2 h3 h4)
  have t45 := term_lb_pos ((99999999803:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 1 1 2 0 h1 h2 h3 h4)
  have t46 := term_lb_neg ((-4438034801:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 2 0 0 h1 h2 h3 h4)
  have t47 := term_lb_neg ((-19999999661:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 1 2 0 1 h1 h2 h3 h4)
  have t48 := term_lb_neg ((-24999999007:ℝ)/250000000) _ (by norm_num) (mono_le su si se sv 1 2 1 0 h1 h2 h3 h4)
  have t49 := term_lb_pos ((1812939771:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 1 3 0 0 h1 h2 h3 h4)
  have t50 := term_lb_neg ((-1014697633:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 2 0 0 0 h1 h2 h3 h4)
  have t51 := term_lb_pos ((9957319099:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 0 1 h1 h2 h3 h4)
  have t52 := term_lb_pos ((99999997729:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 0 2 h1 h2 h3 h4)
  have t53 := term_lb_pos ((28224456317:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 1 0 h1 h2 h3 h4)
  have t54 := term_lb_pos ((4999999979:ℝ)/50000000) _ (by norm_num) (mono_le su si se sv 2 0 1 1 h1 h2 h3 h4)
  have t55 := term_lb_pos ((99999999953:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 0 2 0 h1 h2 h3 h4)
  have t56 := term_lb_pos ((56893459:ℝ)/10000000) _ (by norm_num) (mono_le su si se sv 2 1 0 0 h1 h2 h3 h4)
  have t57 := term_lb_pos ((950238287:ℝ)/62500000) _ (by norm_num) (mono_le su si se sv 2 1 0 1 h1 h2 h3 h4)
  have t58 := term_lb_neg ((-5086530249:ℝ)/125000000) _ (by norm_num) (mono_le su si se sv 2 1 1 0 h1 h2 h3 h4)
  have t59 := term_lb_pos ((99999999809:ℝ)/1000000000) _ (by norm_num) (mono_le su si se sv 2 2 0 0 h1 h2 h3 h4)
  have t60 := term_lb_pos ((2674560297:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 3 0 0 0 h1 h2 h3 h4)
  have t61 := term_lb_neg ((-10625294083:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 3 0 0 1 h1 h2 h3 h4)
  have t62 := term_lb_neg ((-11760442453:ℝ)/200000000) _ (by norm_num) (mono_le su si se sv 3 0 1 0 h1 h2 h3 h4)
  have t63 := term_lb_neg ((-19470365611:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 3 1 0 0 h1 h2 h3 h4)
  have t64 := term_lb_pos ((2387784207:ℝ)/500000000) _ (by norm_num) (mono_le su si se sv 4 0 0 0 h1 h2 h3 h4)
  simp only [P]; linarith

theorem Ys_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => Ys (a x) (b x) (c x) (d x)) ((a' * a t + a t * a') + (b' * b t + b t * b') + (c' * c t + c t * c') + (d' * d t + d t * d')) s t := by
  have e : (fun x => Ys (a x) (b x) (c x) (d x)) = fun x => a x * a x + b x * b x + c x * c x + d x * d x := by
    funext x; simp only [Ys]; ring
  rw [e]
  exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add (hd.mul hd)).congr_deriv (by ring)

set_option maxHeartbeats 4000000 in
theorem bounds_at (n p U I E V : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((982543:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V)
    (r5 : V ≤ (n + α * δI * ((24099:ℝ)/500000)) / δV + 1 / 1000000) (rI : I ≤ ((24099:ℝ)/500000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((284931:ℝ)/1000000)) :
    |(U - Us n p) / ((982543:ℝ)/1000000)| ≤ 1 ∧ |(I - p) / ((24099:ℝ)/500000)| ≤ 1 ∧ |(E - Es p) / ((880567:ℝ)/10000)| ≤ 1 ∧ |(V - Vs n p) / ((326107:ℝ)/500000)| ≤ 1 ∧
    |(U * (1 - I - U) - U * V - U * E) / ((982543:ℝ)/1000000)| ≤ (92:ℝ) ∧
    |(U * V - γ * I * E - δI * I) / ((24099:ℝ)/500000)| ≤ (106:ℝ) ∧
    |(c * I - δE * E) / ((880567:ℝ)/10000)| ≤ (10:ℝ) ∧
    |(n + α * δI * I - δV * V) / ((326107:ℝ)/500000)| ≤ (16:ℝ) := by
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  simp only [l1, l2] at h1 h2
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 ⊢
  norm_num at r4 r5 r6 ⊢
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hI1 : I ≤ ((24099:ℝ)/500000) := rI
  have hE1 : E ≤ ((880567:ℝ)/10000) := by nlinarith
  have hV1 : V ≤ ((326107:ℝ)/500000) := by linarith
  have hV2 : 0 ≤ V := by linarith
  have hUs : 0 ≤ Us n p ∧ Us n p ≤ ((982543:ℝ)/1000000) := by simp only [Us, Vs, Es]; constructor <;> linarith
  have hEs : 0 ≤ Es p ∧ Es p ≤ ((880567:ℝ)/10000) := by simp only [Es]; constructor <;> linarith
  have hVs : 0 ≤ Vs n p ∧ Vs n p ≤ ((326107:ℝ)/500000) ∧ V - Vs n p ≥ -((326107:ℝ)/500000) := by simp only [Vs]; refine ⟨by linarith, by linarith, by linarith⟩
  have uI : U * I ≤ ((982543:ℝ)/1000000) * ((24099:ℝ)/500000) := mul_le_mul r1 hI1 hI0 (by norm_num)
  have uU : U * U ≤ ((982543:ℝ)/1000000) * ((982543:ℝ)/1000000) := mul_le_mul r1 r1 hU0 (by norm_num)
  have uV : U * V ≤ ((982543:ℝ)/1000000) * ((326107:ℝ)/500000) := mul_le_mul r1 hV1 hV2 (by norm_num)
  have uE : U * E ≤ ((982543:ℝ)/1000000) * ((880567:ℝ)/10000) := mul_le_mul r1 hE1 hE0 (by norm_num)
  have iE : I * E ≤ ((24099:ℝ)/500000) * ((880567:ℝ)/10000) := mul_le_mul hI1 hE1 hE0 (by norm_num)
  have p1 := mul_nonneg hU0 hI0; have p2 := mul_nonneg hU0 hU0
  have p3 := mul_nonneg hU0 hV2; have p4 := mul_nonneg hU0 hE0; have p5 := mul_nonneg hI0 hE0
  refine ⟨bound_div _ (-(Us n p)) (((982543:ℝ)/1000000) - Us n p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-p) (((24099:ℝ)/500000) - p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-(Es p)) (((880567:ℝ)/10000) - Es p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-((326107:ℝ)/500000)) (((326107:ℝ)/500000)) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith)⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem main (n : ℝ) (ha : ((131:ℝ)/1000) ≤ n) (hb : n ≤ ((1497:ℝ)/10000)) :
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
  set su : ℝ → ℝ := fun t => (U t - Us n p) / ((982543:ℝ)/1000000) with hsu
  set si : ℝ → ℝ := fun t => (I t - p) / ((24099:ℝ)/500000) with hsi
  set se : ℝ → ℝ := fun t => (E t - Es p) / ((880567:ℝ)/10000) with hse
  set sv : ℝ → ℝ := fun t => (V t - Vs n p) / ((326107:ℝ)/500000) with hsv
  have dsu := fun t ht => ((hU t ht).sub_const (Us n p)).div_const ((982543:ℝ)/1000000)
  have dsi := fun t ht => ((hI t ht).sub_const p).div_const ((24099:ℝ)/500000)
  have dse := fun t ht => ((hE t ht).sub_const (Es p)).div_const ((880567:ℝ)/10000)
  have dsv := fun t ht => ((hV t ht).sub_const (Vs n p)).div_const ((326107:ℝ)/500000)
  have keyT : ∀ t, T ≤ t → tau * Ys (su t) (si t) (se t) (sv t) ≤ -Wd n p (su t) (si t) (se t) (sv t) := by
    intro t ht
    have t0 : 0 ≤ t := le_trans hT ht
    obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t ht
    exact key_x n p (U t) (I t) (E t) (V t) ha hb hp1 hp2 hh (Upos t t0).le (nn t t0).1 (nn t t0).2.1
      h1 h2 h3 hI' h4 h5 h6 (h7 1 (by simp)) (h7 3 (by simp)) (h7 10 (by simp)) (h7 30 (by simp))
      (h7 100 (by simp)) (h7 300 (by simp)) (h7 1000 (by simp)) (h7 3000 (by simp))
  set w : ℝ → ℝ := fun t => (U t - Us n p - Us n p * Real.log (U t / Us n p)) +
    (P (su t) (si t) (se t) (sv t) + ((2224483003243:ℝ)/500000000)) with hw
  have dw : ∀ t, 0 ≤ t → HasDerivWithinAt w (Wd n p (su t) (si t) (se t) (sv t)) (Ici 0) t := by
    intro t ht
    have h1 := Aux.vol_hasDeriv (hU t ht) (Upos t ht) Uspos
    have h2 := (P_hasDeriv (dsu t ht) (dsi t ht) (dse t ht) (dsv t ht)).add_const ((2224483003243:ℝ)/500000000)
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
  set FU : ℝ → ℝ := fun t => (U t * (1 - I t - U t) - U t * V t - U t * E t) / ((982543:ℝ)/1000000) with hFU
  set FI : ℝ → ℝ := fun t => (U t * V t - γ * I t * E t - δI * I t) / ((24099:ℝ)/500000) with hFI
  set FE : ℝ → ℝ := fun t => (c * I t - δE * E t) / ((880567:ℝ)/10000) with hFE
  set FV : ℝ → ℝ := fun t => (n + α * δI * I t - δV * V t) / ((326107:ℝ)/500000) with hFV
  have hLip := Aux.lip_of_deriv_bound (g := g) (T := T)
      (g' := fun t => (FU t * su t + su t * FU t) + (FI t * si t + si t * FI t) +
        (FE t * se t + se t * FE t) + (FV t * sv t + sv t * FV t))
      (L := 2 * (92:ℝ) + 2 * (106:ℝ) + 2 * (10:ℝ) + 2 * (16:ℝ))
      (fun t ht => Ys_hasDeriv ((dsu t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsi t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dse t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT))
          ((dsv t (le_trans hT ht)).mono (Ici_subset_Ici.mpr hT)))
      (fun t ht => by
        have t0 : 0 ≤ t := le_trans hT ht
        obtain ⟨h1, h2, h3, hI', h4, -, -, -⟩ := hR t ht
        obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := bounds_at n p (U t) (I t) (E t) (V t) ha hb hp1 hp2
          (Upos t t0).le (nn t t0).1 (nn t t0).2.1 h1 h2 h3 hI' h4
        have a1 := abs_term 1 (su t) (FU t) (92:ℝ) (by norm_num) b1 b5
        have a2 := abs_term 1 (si t) (FI t) (106:ℝ) (by norm_num) b2 b6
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
  · have := (tendsto_const_nhds (x := Us n p)).add (tsu.const_mul ((982543:ℝ)/1000000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsu]; field_simp; ring
  · have := (tendsto_const_nhds (x := p)).add (tsi.const_mul ((24099:ℝ)/500000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsi]; field_simp; ring
  · have := (tendsto_const_nhds (x := Es p)).add (tse.const_mul ((880567:ℝ)/10000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hse]; field_simp; ring
  · have := (tendsto_const_nhds (x := Vs n p)).add (tsv.const_mul ((326107:ℝ)/500000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsv]; field_simp; ring

end MK0p131_0p1497

end

end Bio.oncolytic_virotherapy_abernathy_conjecture
