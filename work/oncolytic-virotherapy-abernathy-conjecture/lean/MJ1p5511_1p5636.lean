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
import «J1p5511_1p5636»

open Set Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

noncomputable section

namespace MJ1p5511_1p5636

open Aux IGen J1p5511_1p5636

theorem br1 (n : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) : 0 < hp n (l1 n) := by
  have e : hp n (l1 n) = (((-866995071405887233132572543216351120082064665065225447:ℝ)/6069280971253435058593750000000000000000000000000000000000)*n^2 + ((1234485780805473001518297964943037215125299012489580839057263497:ℝ)/2774528444001570312500000000000000000000000000000000000000000000000)*n + ((-86127534934878768585465243970388198507269275923050637165139191630966793303:ℝ)/248597748582540700000000000000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l1]; ring
  rw [e]; nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem br2 (n : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) : hp n (l2 n) < 0 := by
  have e : hp n (l2 n) = (((-866995071405887233132572543216351120082064665065225447:ℝ)/6069280971253435058593750000000000000000000000000000000000)*n^2 + ((308617127067944829462909531245456370938260447073422819952782561:ℝ)/693632111000392578125000000000000000000000000000000000000000000000)*n + ((-5382972022332896793748250499146966117294011961505713861536645627349493607:ℝ)/15537359286408793750000000000000000000000000000000000000000000000000000000000)) := by simp only [hp, Us, Vs, Es, l2]; ring
  rw [e]; nlinarith [sq_nonneg (n - ((389333:ℝ)/250000))]

theorem exists_root (n : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) : ∃ p, l1 n ≤ p ∧ p ≤ l2 n ∧ hp n p = 0 := by
  have hle : l1 n ≤ l2 n := by simp only [l1, l2]; linarith
  have hc : Continuous (fun p => hp n p) := by unfold hp Us Vs Es; fun_prop
  obtain ⟨p, hp', hz⟩ := intermediate_value_Icc' hle hc.continuousOn ⟨(br2 n ha hb).le, (br1 n ha hb).le⟩
  exact ⟨p, hp'.1, hp'.2, hz⟩

theorem pbounds (n p : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) :
    ((13087981815163911673479:ℝ)/200000000000000000000000000) ≤ p ∧ p ≤ ((3278936727061181674927:ℝ)/50000000000000000000000000) := by
  simp only [l1, l2] at h1 h2; constructor <;> linarith

theorem equil (n p : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0) :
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
theorem region (n : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) (U I E V : ℝ → ℝ) (hsol : IsSolution n U I E V)
    (hU0 : ∀ t, 0 ≤ t → 0 ≤ U t) (hI0 : ∀ t, 0 ≤ t → 0 ≤ I t) (hE0 : ∀ t, 0 ≤ t → 0 ≤ E t)
    (hV0 : ∀ t, 0 ≤ t → 0 ≤ V t) :
    ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
      U t ≤ ((791139:ℝ)/1000000) ∧ n / δV - 1 / 100000 ≤ V t ∧
      V t ≤ (n + α * δI * ((506593:ℝ)/10000000)) / δV + 1 / 1000000 ∧ I t ≤ ((506593:ℝ)/10000000) ∧
      I t + γ * E t ^ 2 / (2 * c) ≤ ((307847:ℝ)/1000000) ∧
      139 * (V t - n / δE) - 1 / 10000 ≤ E t ∧
      U t + I t + (99 / 100 * δI / c) * E t ≤ 1 + 1 / 10000 ∧
      (∀ lam ∈ ({1, 3, 10, 30, 100, 300, 1000, 3000} : Finset ℝ),
        lam * (I t - lam * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * lam)) - E t ≤ 1 / 10000) := by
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
  have hUcap : 1 - (n / δV - 1 / 100000) + 1 / 100000 ≤ ((791139:ℝ)/1000000) := by rw [eδV]; linarith
  have hUc' : ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t → U t ≤ ((791139:ℝ)/1000000) :=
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

  have z1 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((10001:ℝ)/10000) ((66593231:ℝ)/5000000) 300 ((166673811:ℝ)/500000000) hUc' z0
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z2 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((166673811:ℝ)/500000000) ((22898987:ℝ)/5000000) 300 ((30242339:ℝ)/200000000) hUc' z1
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z3 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((30242339:ℝ)/200000000) ((2740771:ℝ)/1250000) 300 ((18328849:ℝ)/200000000) hUc' z2
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z4 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((18328849:ℝ)/200000000) ((3529727:ℝ)/2500000) 300 ((34364743:ℝ)/500000000) hUc' z3
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z5 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((34364743:ℝ)/500000000) ((2778891:ℝ)/2500000) 300 ((11784327:ℝ)/200000000) hUc' z4
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z6 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((11784327:ℝ)/200000000) ((983009:ℝ)/1000000) 300 ((54464523:ℝ)/1000000000) hUc' z5
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z7 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((54464523:ℝ)/1000000000) ((4622957:ℝ)/5000000) 300 ((10474989:ℝ)/200000000) hUc' z6
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z8 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((10474989:ℝ)/200000000) ((4486021:ℝ)/5000000) 300 ((51379921:ℝ)/1000000000) hUc' z7
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z9 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((51379921:ℝ)/1000000000) ((2210407:ℝ)/2500000) 300 ((50902459:ℝ)/1000000000) hUc' z8
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z10 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((50902459:ℝ)/1000000000) ((8779049:ℝ)/10000000) 300 ((50672491:ℝ)/1000000000) hUc' z9
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have z11 := c7step n ((3909:ℝ)/2500) hb U I E V hsol hU0 hI0 hE0 hV0 ((791139:ℝ)/1000000) ((50672491:ℝ)/1000000000) ((2187227:ℝ)/2500000) 300 ((506593:ℝ)/10000000) hUc' z10
    (by norm_num [α, δI, δV]) (by norm_num) (by norm_num [δE, c]) (by norm_num [γ, δI, c, δE]) (by norm_num [γ, δI, c, δE])
  have zF := z11
  obtain ⟨T4, hT4, hVc⟩ := cut_Vcap I V n α δI δV ((506593:ℝ)/10000000) (1 / 1000000) _
    (by norm_num [α, δI]) (by norm_num [δV]) (by norm_num) zF.choose_spec.1 hV zF.choose_spec.2
  obtain ⟨T5, hT5, hC1⟩ := cut_C1 I E V c δE α δI δV n 139 (1 / 10000) (by norm_num [δE])
    (by norm_num) (by norm_num [α, δI, c]) (by norm_num [δE, δV]) (by norm_num) hE hV hI0 hV0
  have hVcap : (n + α * δI * ((506593:ℝ)/10000000)) / δV + 1 / 1000000 ≤ ((437577:ℝ)/500000) := by
    rw [eδV, eα, eδI]; linarith
  have hU5 : ∀ t, T2 ≤ t → U t ≤ ((791139:ℝ)/1000000) := fun t ht => le_trans (hUc t ht) hUcap
  have hV5 : ∀ t, T4 ≤ t → V t ≤ ((437577:ℝ)/500000) := fun t ht => le_trans (hVc t ht) hVcap
  obtain ⟨T6, hT6, hb6⟩ := ev_and ⟨T2, hT2, hU5⟩ ⟨T4, hT4, hV5⟩
  have C5 : ∀ lam : ℝ, 0 < lam → δE * lam < c →
      ∃ T, 0 ≤ T ∧ ∀ t, T ≤ t →
        lam * (I t - lam * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * lam)) - E t ≤ 1 / 10000 :=
    fun lam hl hcl => cut_C5 U I E V γ δI c δE lam ((791139:ℝ)/1000000) ((437577:ℝ)/500000) (1 / 10000) T6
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
  obtain ⟨TZ, hTZ, hZ'⟩ := cut_C6 U I E V γ δI c δE (2 * δE) ((791139:ℝ)/1000000) ((437577:ℝ)/500000) (1 / 1000000) T6
    (by norm_num [γ]) (by norm_num [c]) (by norm_num [δE]) (by norm_num [δE, δI]) le_rfl (by norm_num) hT6
    hI hE hU0 hI0 hV0 (fun t ht => (hb6 t ht).1) (fun t ht => (hb6 t ht).2)
  have hZc : (((791139:ℝ)/1000000):ℝ) * ((437577:ℝ)/500000) / (2 * δE) + 1 / 1000000 ≤ ((307847:ℝ)/1000000) := by norm_num [δE]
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

theorem Geq0 (n p U I E V : ℝ) : G0 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((1:ℝ)*U) / ((7911:ℝ)/10000) := by
  simp only [G0, Us, Vs, Es]; ring

theorem Geq1 (n p U I E V : ℝ) : G1 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1:ℝ)*U + ((791139:ℝ)/1000000)) / ((7911:ℝ)/10000) := by
  simp only [G1, Us, Vs, Es]; ring

theorem Geq2 (n p U I E V : ℝ) : G2 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((1:ℝ)*I) / ((2533:ℝ)/50000) := by
  simp only [G2, Us, Vs, Es]; ring

theorem Geq3 (n p U I E V : ℝ) : G3 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1:ℝ)*I + ((506593:ℝ)/10000000)) / ((2533:ℝ)/50000) := by
  simp only [G3, Us, Vs, Es]; ring

theorem Geq4 (n p U I E V : ℝ) : G4 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((1:ℝ)*E) / ((9153:ℝ)/100) := by
  simp only [G4, Us, Vs, Es]; ring

theorem Geq5 (n p U I E V : ℝ) : G5 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1:ℝ)*E + ((915293:ℝ)/10000)) / ((9153:ℝ)/100) := by
  simp only [G5, Us, Vs, Es]; ring

theorem Geq6 (n p U I E V : ℝ) : G6 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((1:ℝ)*V + ((-19800:ℝ)/148387)*n) / ((547:ℝ)/625) := by
  simp only [G6, Us, Vs, Es]; ring

theorem Geq7 (n p U I E V : ℝ) : G7 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1:ℝ)*V + ((437577:ℝ)/500000)) / ((547:ℝ)/625) := by
  simp only [G7, Us, Vs, Es]; ring

theorem Geq8 (n p U I E V : ℝ) : G8 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((1:ℝ)*E + (-139:ℝ)*V + ((13900000:ℝ)/112903)*n + ((1:ℝ)/10000)) / ((813:ℝ)/5) := by
  simp only [G8, Us, Vs, Es]; ring

theorem Geq9 (n p U I E V : ℝ) : G9 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1:ℝ)*U + (-1:ℝ)*I + ((-31935519:ℝ)/135796000000)*E + ((10001:ℝ)/10000)) / ((4993:ℝ)/5000) := by
  simp only [G9, Us, Vs, Es]; ring

theorem Geq10 (n p U I E V : ℝ) : G10 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1:ℝ)*I + (1:ℝ)*E + ((341702592901:ℝ)/2263078495000000)) / ((9153:ℝ)/100) := by
  simp only [G10, Us, Vs, Es]; ring

theorem Geq11 (n p U I E V : ℝ) : G11 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-3:ℝ)*I + (1:ℝ)*E + ((3794468717327:ℝ)/6788106455000000)) / ((9153:ℝ)/100) := by
  simp only [G11, Us, Vs, Es]; ring

theorem Geq12 (n p U I E V : ℝ) : G12 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-10:ℝ)*I + (1:ℝ)*E + ((117656128351:ℝ)/22613849500000)) / ((9153:ℝ)/100) := by
  simp only [G12, Us, Vs, Es]; ring

theorem Geq13 (n p U I E V : ℝ) : G13 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-30:ℝ)*I + (1:ℝ)*E + ((3122430936377:ℝ)/67728645500000)) / ((9153:ℝ)/100) := by
  simp only [G13, Us, Vs, Es]; ring

theorem Geq14 (n p U I E V : ℝ) : G14 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-100:ℝ)*I + (1:ℝ)*E + ((14427148487:ℝ)/28055618750)) / ((9153:ℝ)/100) := by
  simp only [G14, Us, Vs, Es]; ring

theorem Geq15 (n p U I E V : ℝ) : G15 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-300:ℝ)*I + (1:ℝ)*E + ((1557862138141:ℝ)/331022275000)) / ((9153:ℝ)/100) := by
  simp only [G15, Us, Vs, Es]; ring

theorem Geq16 (n p U I E V : ℝ) : G16 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1000:ℝ)*I + (1:ℝ)*E + ((230789901821:ℝ)/4150190000)) / ((9153:ℝ)/100) := by
  simp only [G16, Us, Vs, Es]; ring

theorem Geq17 (n p U I E V : ℝ) : G17 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-3000:ℝ)*I + (1:ℝ)*E + ((1246263432581:ℝ)/2038502000)) / (612:ℝ) := by
  simp only [G17, Us, Vs, Es]; ring

theorem Geq18 (n p U I E V : ℝ) : G18 n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) = ((-1:ℝ)*I + ((-5:ℝ)/135796)*E^2 + ((67898000000000:ℝ)/12747087409)*p^2 + ((-889590386430999864131325463:ℝ)/1274708740900000000000000000)*p + ((313955519993034830181365661068942378816619126349560581:ℝ)/1019766992720000000000000000000000000000000000000000000)) / ((617:ℝ)/2000) := by
  simp only [G18, Us, Vs, Es]; ring

set_option maxHeartbeats 4000000 in
theorem key_x (n p U I E V : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n) (hh : hp n p = 0)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((791139:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V) (r5 : V ≤ (n + α * δI * ((506593:ℝ)/10000000)) / δV + 1 / 1000000) (rI : I ≤ ((506593:ℝ)/10000000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((307847:ℝ)/1000000)) (r7 : 139 * (V - n / δE) - 1 / 10000 ≤ E) (r8 : U + I + (99 / 100 * δI / c) * E ≤ 1 + 1 / 10000) (c5_0 : (1:ℝ) * (I - (1:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (1:ℝ))) - E ≤ 1 / 10000) (c5_1 : (3:ℝ) * (I - (3:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (3:ℝ))) - E ≤ 1 / 10000) (c5_2 : (10:ℝ) * (I - (10:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (10:ℝ))) - E ≤ 1 / 10000) (c5_3 : (30:ℝ) * (I - (30:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (30:ℝ))) - E ≤ 1 / 10000) (c5_4 : (100:ℝ) * (I - (100:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (100:ℝ))) - E ≤ 1 / 10000) (c5_5 : (300:ℝ) * (I - (300:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (300:ℝ))) - E ≤ 1 / 10000) (c5_6 : (1000:ℝ) * (I - (1000:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (1000:ℝ))) - E ≤ 1 / 10000) (c5_7 : (3000:ℝ) * (I - (3000:ℝ) * ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) / (c - δE * (3000:ℝ))) - E ≤ 1 / 10000) :
    tau * Ys ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) ≤ -Wd n p ((U - Us n p) / ((791139:ℝ)/1000000)) ((I - p) / ((506593:ℝ)/10000000)) ((E - Es p) / ((915293:ℝ)/10000)) ((V - Vs n p) / ((437577:ℝ)/500000)) := by
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  norm_num at r4 r5 r6 r7 r8 c5_0 c5_1 c5_2 c5_3 c5_4 c5_5 c5_6 c5_7
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hEc : E ≤ ((915293:ℝ)/10000) := by nlinarith
  have hEm := sq_nonneg (((1357960000:ℝ)/112903) * p - ((889590386430999864131325463:ℝ)/1129030000000000000000000000))
  apply key n p _ _ _ _ ha hb h1 h2 hh (by rw [Geq0]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq1]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq2]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq3]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq4]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq5]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq6]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq7]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq8]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq9]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq10]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq11]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq12]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq13]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq14]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq15]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq16]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq17]; apply div_nonneg _ (by norm_num); linarith) (by rw [Geq18]; apply div_nonneg _ (by norm_num); linarith)

theorem Qf_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => Qf (a x) (b x) (c x) (d x)) (((8601443:ℝ)/200000)*(a' * a t + a t * a') + ((-29155167:ℝ)/1000000)*(a' * b t + a t * b') + ((-30127:ℝ)/31250)*(a' * c t + a t * c') + ((-520447:ℝ)/100000)*(a' * d t + a t * d') + ((-29155167:ℝ)/1000000)*(b' * a t + b t * a') + ((28300229:ℝ)/1000000)*(b' * b t + b t * b') + ((724307:ℝ)/1000000)*(b' * c t + b t * c') + ((143483:ℝ)/250000)*(b' * d t + b t * d') + ((-30127:ℝ)/31250)*(c' * a t + c t * a') + ((724307:ℝ)/1000000)*(c' * b t + c t * b') + ((1522597:ℝ)/200000)*(c' * c t + c t * c') + ((-2793947:ℝ)/500000)*(c' * d t + c t * d') + ((-520447:ℝ)/100000)*(d' * a t + d t * a') + ((143483:ℝ)/250000)*(d' * b t + d t * b') + ((-2793947:ℝ)/500000)*(d' * c t + d t * c') + ((8979061:ℝ)/500000)*(d' * d t + d t * d')) s t := by
  have e : (fun x => Qf (a x) (b x) (c x) (d x)) = fun x => ((8601443:ℝ)/200000)*(a x * a x) + ((-29155167:ℝ)/1000000)*(a x * b x) + ((-30127:ℝ)/31250)*(a x * c x) + ((-520447:ℝ)/100000)*(a x * d x) + ((-29155167:ℝ)/1000000)*(b x * a x) + ((28300229:ℝ)/1000000)*(b x * b x) + ((724307:ℝ)/1000000)*(b x * c x) + ((143483:ℝ)/250000)*(b x * d x) + ((-30127:ℝ)/31250)*(c x * a x) + ((724307:ℝ)/1000000)*(c x * b x) + ((1522597:ℝ)/200000)*(c x * c x) + ((-2793947:ℝ)/500000)*(c x * d x) + ((-520447:ℝ)/100000)*(d x * a x) + ((143483:ℝ)/250000)*(d x * b x) + ((-2793947:ℝ)/500000)*(d x * c x) + ((8979061:ℝ)/500000)*(d x * d x) := by
    funext x; simp only [Qf]
  rw [e]
  exact (((((((((((((((((ha.mul ha).const_mul ((8601443:ℝ)/200000)).add ((ha.mul hb).const_mul ((-29155167:ℝ)/1000000))).add ((ha.mul hc).const_mul ((-30127:ℝ)/31250))).add ((ha.mul hd).const_mul ((-520447:ℝ)/100000))).add ((hb.mul ha).const_mul ((-29155167:ℝ)/1000000))).add ((hb.mul hb).const_mul ((28300229:ℝ)/1000000))).add ((hb.mul hc).const_mul ((724307:ℝ)/1000000))).add ((hb.mul hd).const_mul ((143483:ℝ)/250000))).add ((hc.mul ha).const_mul ((-30127:ℝ)/31250))).add ((hc.mul hb).const_mul ((724307:ℝ)/1000000))).add ((hc.mul hc).const_mul ((1522597:ℝ)/200000))).add ((hc.mul hd).const_mul ((-2793947:ℝ)/500000))).add ((hd.mul ha).const_mul ((-520447:ℝ)/100000))).add ((hd.mul hb).const_mul ((143483:ℝ)/250000))).add ((hd.mul hc).const_mul ((-2793947:ℝ)/500000))).add ((hd.mul hd).const_mul ((8979061:ℝ)/500000))).congr_deriv (by ring)

theorem Qf_nonneg (su si se sv : ℝ) : 0 ≤ Qf su si se sv := by
  have e : Qf su si se sv = ((8601443:ℝ)/200000)*((1:ℝ)*su + ((-29155167:ℝ)/43007215)*si + ((-964064:ℝ)/43007215)*se + ((-1040894:ℝ)/8601443)*sv)^2 + ((183545135177173:ℝ)/21503607500000)*((0:ℝ)*su + (1:ℝ)*si + ((434711422331:ℝ)/52441467193478)*se + ((-63526987538555:ℝ)/183545135177173)*sv)^2 + ((398072044139876618389:ℝ)/52441467193478000000)*((0:ℝ)*su + (0:ℝ)*si + (1:ℝ)*se + ((-297871204959233595094:ℝ)/398072044139876618389)*sv)^2 + ((16796354088614989094020664511:ℝ)/1393252154489568164361500000)*((0:ℝ)*su + (0:ℝ)*si + (0:ℝ)*se + (1:ℝ)*sv)^2 := by
    simp only [Qf]; ring
  rw [e]; positivity

theorem Ys_hasDeriv {a b c d : ℝ → ℝ} {a' b' c' d' t : ℝ} {s : Set ℝ} (ha : HasDerivWithinAt a a' s t) (hb : HasDerivWithinAt b b' s t) (hc : HasDerivWithinAt c c' s t) (hd : HasDerivWithinAt d d' s t) :
    HasDerivWithinAt (fun x => Ys (a x) (b x) (c x) (d x)) ((a' * a t + a t * a') + (b' * b t + b t * b') + (c' * c t + c t * c') + (d' * d t + d t * d')) s t := by
  have e : (fun x => Ys (a x) (b x) (c x) (d x)) = fun x => a x * a x + b x * b x + c x * c x + d x * d x := by
    funext x; simp only [Ys]; ring
  rw [e]
  exact ((((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)).add (hd.mul hd)).congr_deriv (by ring)

set_option maxHeartbeats 4000000 in
theorem bounds_at (n p U I E V : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) (h1 : l1 n ≤ p) (h2 : p ≤ l2 n)
    (hU0 : 0 ≤ U) (hI0 : 0 ≤ I) (hE0 : 0 ≤ E) (r1 : U ≤ ((791139:ℝ)/1000000)) (r4 : n / δV - 1 / 100000 ≤ V)
    (r5 : V ≤ (n + α * δI * ((506593:ℝ)/10000000)) / δV + 1 / 1000000) (rI : I ≤ ((506593:ℝ)/10000000)) (r6 : I + γ * E ^ 2 / (2 * c) ≤ ((307847:ℝ)/1000000)) :
    |(U - Us n p) / ((791139:ℝ)/1000000)| ≤ 1 ∧ |(I - p) / ((506593:ℝ)/10000000)| ≤ 1 ∧ |(E - Es p) / ((915293:ℝ)/10000)| ≤ 1 ∧ |(V - Vs n p) / ((437577:ℝ)/500000)| ≤ 1 ∧
    |(U * (1 - I - U) - U * V - U * E) / ((791139:ℝ)/1000000)| ≤ (96:ℝ) ∧
    |(U * V - γ * I * E - δI * I) / ((506593:ℝ)/10000000)| ≤ (110:ℝ) ∧
    |(c * I - δE * E) / ((915293:ℝ)/10000)| ≤ (10:ℝ) ∧
    |(n + α * δI * I - δV * V) / ((437577:ℝ)/500000)| ≤ (16:ℝ) := by
  obtain ⟨q1, q2⟩ := pbounds n p ha hb h1 h2
  simp only [l1, l2] at h1 h2
  simp only [eγ, eδI, ec, eδE, eα, eδV] at r4 r5 r6 ⊢
  norm_num at r4 r5 r6 ⊢
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hI1 : I ≤ ((506593:ℝ)/10000000) := rI
  have hE1 : E ≤ ((915293:ℝ)/10000) := by nlinarith
  have hV1 : V ≤ ((437577:ℝ)/500000) := by linarith
  have hV2 : 0 ≤ V := by linarith
  have hUs : 0 ≤ Us n p ∧ Us n p ≤ ((791139:ℝ)/1000000) := by simp only [Us, Vs, Es]; constructor <;> linarith
  have hEs : 0 ≤ Es p ∧ Es p ≤ ((915293:ℝ)/10000) := by simp only [Es]; constructor <;> linarith
  have hVs : 0 ≤ Vs n p ∧ Vs n p ≤ ((437577:ℝ)/500000) ∧ V - Vs n p ≥ -((437577:ℝ)/500000) := by simp only [Vs]; refine ⟨by linarith, by linarith, by linarith⟩
  have uI : U * I ≤ ((791139:ℝ)/1000000) * ((506593:ℝ)/10000000) := mul_le_mul r1 hI1 hI0 (by norm_num)
  have uU : U * U ≤ ((791139:ℝ)/1000000) * ((791139:ℝ)/1000000) := mul_le_mul r1 r1 hU0 (by norm_num)
  have uV : U * V ≤ ((791139:ℝ)/1000000) * ((437577:ℝ)/500000) := mul_le_mul r1 hV1 hV2 (by norm_num)
  have uE : U * E ≤ ((791139:ℝ)/1000000) * ((915293:ℝ)/10000) := mul_le_mul r1 hE1 hE0 (by norm_num)
  have iE : I * E ≤ ((506593:ℝ)/10000000) * ((915293:ℝ)/10000) := mul_le_mul hI1 hE1 hE0 (by norm_num)
  have p1 := mul_nonneg hU0 hI0; have p2 := mul_nonneg hU0 hU0
  have p3 := mul_nonneg hU0 hV2; have p4 := mul_nonneg hU0 hE0; have p5 := mul_nonneg hI0 hE0
  refine ⟨bound_div _ (-(Us n p)) (((791139:ℝ)/1000000) - Us n p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-p) (((506593:ℝ)/10000000) - p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-(Es p)) (((915293:ℝ)/10000) - Es p) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_div _ (-((437577:ℝ)/500000)) (((437577:ℝ)/500000)) _ (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith),
    bound_divB _ _ _ (by norm_num) (by nlinarith) (by nlinarith)⟩

set_option maxHeartbeats 8000000 in
theorem main (n : ℝ) (ha : ((15511:ℝ)/10000) ≤ n) (hb : n ≤ ((3909:ℝ)/2500)) :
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
  set su : ℝ → ℝ := fun t => (U t - Us n p) / ((791139:ℝ)/1000000) with hsu
  set si : ℝ → ℝ := fun t => (I t - p) / ((506593:ℝ)/10000000) with hsi
  set se : ℝ → ℝ := fun t => (E t - Es p) / ((915293:ℝ)/10000) with hse
  set sv : ℝ → ℝ := fun t => (V t - Vs n p) / ((437577:ℝ)/500000) with hsv
  have dsu := fun t ht => ((hU t ht).sub_const (Us n p)).div_const ((791139:ℝ)/1000000)
  have dsi := fun t ht => ((hI t ht).sub_const p).div_const ((506593:ℝ)/10000000)
  have dse := fun t ht => ((hE t ht).sub_const (Es p)).div_const ((915293:ℝ)/10000)
  have dsv := fun t ht => ((hV t ht).sub_const (Vs n p)).div_const ((437577:ℝ)/500000)
  have keyT : ∀ t, T ≤ t → tau * Ys (su t) (si t) (se t) (sv t) ≤ -Wd n p (su t) (si t) (se t) (sv t) := by
    intro t ht
    have t0 : 0 ≤ t := le_trans hT ht
    obtain ⟨h1, h2, h3, hI', h4, h5, h6, h7⟩ := hR t ht
    exact key_x n p (U t) (I t) (E t) (V t) ha hb hp1 hp2 hh (Upos t t0).le (nn t t0).1 (nn t t0).2.1
      h1 h2 h3 hI' h4 h5 h6 (h7 1 (by simp)) (h7 3 (by simp)) (h7 10 (by simp)) (h7 30 (by simp))
      (h7 100 (by simp)) (h7 300 (by simp)) (h7 1000 (by simp)) (h7 3000 (by simp))
  set w : ℝ → ℝ := fun t => (U t - Us n p - Us n p * Real.log (U t / Us n p)) +
    Qf (su t) (si t) (se t) (sv t) with hw
  have dw : ∀ t, 0 ≤ t → HasDerivWithinAt w (Wd n p (su t) (si t) (se t) (sv t)) (Ici 0) t := by
    intro t ht
    have h1 := Aux.vol_hasDeriv (hU t ht) (Upos t ht) Uspos
    have h2 := Qf_hasDeriv (dsu t ht) (dsi t ht) (dse t ht) (dsv t ht)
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
    have := Aux.vol_nonneg (Upos t t0) Uspos
    have := Qf_nonneg (su t) (si t) (se t) (sv t)
    simp only [hw]; linarith
  set FU : ℝ → ℝ := fun t => (U t * (1 - I t - U t) - U t * V t - U t * E t) / ((791139:ℝ)/1000000) with hFU
  set FI : ℝ → ℝ := fun t => (U t * V t - γ * I t * E t - δI * I t) / ((506593:ℝ)/10000000) with hFI
  set FE : ℝ → ℝ := fun t => (c * I t - δE * E t) / ((915293:ℝ)/10000) with hFE
  set FV : ℝ → ℝ := fun t => (n + α * δI * I t - δV * V t) / ((437577:ℝ)/500000) with hFV
  have hLip := Aux.lip_of_deriv_bound (g := g) (T := T)
      (g' := fun t => (FU t * su t + su t * FU t) + (FI t * si t + si t * FI t) +
        (FE t * se t + se t * FE t) + (FV t * sv t + sv t * FV t))
      (L := 2 * (96:ℝ) + 2 * (110:ℝ) + 2 * (10:ℝ) + 2 * (16:ℝ))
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
        have a2 := abs_term 1 (si t) (FI t) (110:ℝ) (by norm_num) b2 b6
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
  · have := (tendsto_const_nhds (x := Us n p)).add (tsu.const_mul ((791139:ℝ)/1000000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsu]; field_simp; ring
  · have := (tendsto_const_nhds (x := p)).add (tsi.const_mul ((506593:ℝ)/10000000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsi]; field_simp; ring
  · have := (tendsto_const_nhds (x := Es p)).add (tse.const_mul ((915293:ℝ)/10000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hse]; field_simp; ring
  · have := (tendsto_const_nhds (x := Vs n p)).add (tsv.const_mul ((437577:ℝ)/500000))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun t => ?_); simp only [hsv]; field_simp; ring

end MJ1p5511_1p5636

end

end Bio.oncolytic_virotherapy_abernathy_conjecture
