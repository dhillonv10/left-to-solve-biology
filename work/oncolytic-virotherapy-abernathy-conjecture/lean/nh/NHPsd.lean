import NHMat
import NHTaylor
import NHQF

/-! PSD of a polynomial matrix `G(v)` on a subtile `v = (a + e u)/d`, `|u| ≤ 1`,
    from integer data computed in the kernel (first-order Taylor + majorant remainder). -/

namespace NHPoly
open Finset

/-- `sev a d D g = d^D * g(a/d)` (for `g.length ≤ D+1`) -/
def sev (a d : Int) : Nat → Poly → Int
  | _, [] => 0
  | D, c :: r => c * d ^ D + a * sev a d (D - 1) r

theorem sev_eq (a d : Int) (hd : (d:ℝ) ≠ 0) : ∀ (D : Nat) (g : Poly), g.length ≤ D + 1 →
    (sev a d D g : ℝ) = (d:ℝ) ^ D * eval ((a:ℝ) / d) g
  | _, [], _ => by simp [sev]
  | D, c :: r, h => by
      simp only [List.length_cons] at h
      rcases r with _ | ⟨c', r'⟩
      · simp [sev]; ring
      · have hD : 1 ≤ D := by simp at h; omega
        have ih := sev_eq a d hd (D - 1) (c' :: r') (by simp at h ⊢; omega)
        have e0 : sev a d D (c :: c' :: r') = c * d ^ D + a * sev a d (D - 1) (c' :: r') := rfl
        rw [e0]; push_cast
        rw [ih]
        simp only [eval_cons]
        obtain ⟨k, rfl⟩ : ∃ k, D = k + 1 := ⟨D - 1, by omega⟩
        simp only [Nat.add_sub_cancel, eval_cons] at *
        field_simp
        ring

theorem length_add_le : ∀ p q : Poly, (add p q).length ≤ max p.length q.length
  | [], q => by simp [add]
  | a :: p, [] => by simp [add]
  | a :: p, b :: q => by simp only [add, List.length_cons]; have := length_add_le p q; omega

theorem length_deriv' : ∀ g : Poly, (deriv g).length ≤ g.length - 1
  | [] => by simp [deriv]
  | [_] => by simp [deriv]
  | _ :: c' :: r => by
      have ih := length_deriv' (c' :: r)
      simp only [deriv]
      refine (length_add_le _ _).trans ?_
      simp only [List.length_cons] at ih ⊢
      omega

theorem length_deriv (g : Poly) (D : Nat) (h : g.length ≤ D + 1) (_ : 1 ≤ D) : (deriv g).length ≤ D :=
  (length_deriv' g).trans (by omega)

theorem length_absP : ∀ g : Poly, (absP g).length = g.length
  | [] => rfl
  | _ :: r => by simp [absP, length_absP r]

/-- every entry has length `≤ D+1` -/
def lenOK (D : Nat) (G : List (List Poly)) : Bool := G.all (fun row => row.all (fun g => decide (g.length ≤ D + 1)))

def entA (a d : Int) (D : Nat) (g : Poly) : Int := sev a d D g
def entB (a e d : Int) (D : Nat) (g : Poly) : Int := e * sev a d (D - 1) (deriv g)
def entC (a e d : Int) (D : Nat) (g : Poly) : Int :=
  sev (|a| + e) d D (absP g) - sev |a| d D (absP g) - e * sev |a| d (D - 1) (deriv (absP g))
def matA (a d : Int) (D : Nat) (G : List (List Poly)) : List (List Int) := G.map (·.map (entA a d D))
def matB (a e d : Int) (D : Nat) (G : List (List Poly)) : List (List Int) := G.map (·.map (entB a e d D))
def matC (a e d : Int) (D : Nat) (G : List (List Poly)) : List (List Int) := G.map (·.map (entC a e d D))

/-- entrywise Taylor statement -/
theorem ent_taylor (a e d : Int) (D : Nat) (hd : 0 < d) (he : 0 ≤ e) (hD : 1 ≤ D) (g : Poly) (hg : g.length ≤ D + 1)
    (u : ℝ) (hu : |u| ≤ 1) :
    |(d:ℝ) ^ D * eval (((a:ℝ) + e * u) / d) g - entA a d D g - u * entB a e d D g| ≤ entC a e d D g := by
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hdg := length_deriv g D hg hD
  have hdga := length_deriv (absP g) D (by rw [length_absP]; exact hg) hD
  have hga : (absP g).length ≤ D + 1 := by rw [length_absP]; exact hg
  simp only [entA, entB, entC, Int.cast_sub, Int.cast_mul]
  rw [sev_eq a d hd' D g hg, sev_eq a d hd' (D - 1) (deriv g) (by omega),
    sev_eq _ d hd' D _ hga, sev_eq _ d hd' D _ hga, sev_eq _ d hd' (D - 1) _ (by omega)]
  have hY : |((a:ℝ) / d)| ≤ (|a| : ℤ) / (d:ℝ) := by
    rw [abs_div, abs_of_pos hdp]; push_cast; exact le_rfl
  have hE : |(e:ℝ) * u / d| ≤ (e:ℝ) / d := by
    rw [abs_div, abs_of_pos hdp, abs_mul, abs_of_nonneg (by exact_mod_cast he)]
    gcongr
    have : (e:ℝ) * |u| ≤ e * 1 := mul_le_mul_of_nonneg_left hu (by exact_mod_cast he)
    linarith
  have T := taylor1 ((a:ℝ) / d) ((e:ℝ) * u / d) ((|a| : ℤ) / (d:ℝ)) ((e:ℝ) / d) hY hE g
  have hsplit : ((a:ℝ) + e * u) / d = (a:ℝ) / d + (e:ℝ) * u / d := by ring
  have hYh : (((|a| + e : ℤ)) : ℝ) / d = ((|a| : ℤ) : ℝ) / d + (e:ℝ) / d := by push_cast; ring
  rw [hsplit]
  have hdD : (d:ℝ) ^ D = (d:ℝ) ^ (D - 1) * d := by
    rw [← pow_succ]; congr 1; omega
  have hpos : (0:ℝ) ≤ (d:ℝ) ^ D := by positivity
  have key : (d:ℝ) ^ D * eval ((a:ℝ) / d + (e:ℝ) * u / d) g - (d:ℝ) ^ D * eval ((a:ℝ) / d) g
      - u * ((e:ℝ) * ((d:ℝ) ^ (D - 1) * eval ((a:ℝ) / d) (deriv g)))
      = (d:ℝ) ^ D * (eval ((a:ℝ) / d + (e:ℝ) * u / d) g - eval ((a:ℝ) / d) g
          - (e:ℝ) * u / d * eval ((a:ℝ) / d) (deriv g)) := by
    rw [hdD]; field_simp
  rw [key, abs_mul, abs_of_nonneg hpos, hYh]
  have key2 : (d:ℝ) ^ D * eval (((|a| : ℤ) : ℝ) / d + (e:ℝ) / d) (absP g) - (d:ℝ) ^ D * eval (((|a| : ℤ) : ℝ) / d) (absP g)
      - (e:ℝ) * ((d:ℝ) ^ (D - 1) * eval (((|a| : ℤ) : ℝ) / d) (deriv (absP g)))
      = (d:ℝ) ^ D * (eval (((|a| : ℤ) : ℝ) / d + (e:ℝ) / d) (absP g) - eval (((|a| : ℤ) : ℝ) / d) (absP g)
          - (e:ℝ) / d * eval (((|a| : ℤ) : ℝ) / d) (deriv (absP g))) := by
    rw [hdD]; field_simp
  rw [key2]
  exact mul_le_mul_of_nonneg_left T hpos

/-- list quadratic form = `qfR` -/
theorem lrow_eq (ui : ℝ) : ∀ (row vs : List ℝ), lrow ui row vs = ui * dotW id row vs
  | [], vs => by cases vs <;> simp [lrow, dotW]
  | g :: r, [] => by simp [lrow, dotW]
  | g :: r, v :: vs => by simp only [lrow, dotW, lrow_eq ui r vs, id]; ring
theorem lqf_eq_qfW : ∀ (M : List (List ℝ)) (us vs : List ℝ), lqf M us vs = qfW id M us vs
  | [], us, vs => by cases us <;> simp [lqf, qfW]
  | row :: M, [], vs => by simp [lqf, qfW]
  | row :: M, ui :: us, vs => by simp only [lqf, qfW, lrow_eq, lqf_eq_qfW M us vs]

theorem gd_mem {α : Type _} (d : α) : ∀ (l : List α) (i : Nat), i < l.length → gd d l i ∈ l
  | [], _, h => by simp at h
  | x :: l, 0, _ => by simp [gd]
  | x :: l, i + 1, h => by
      simp only [gd_cons_succ]; exact List.mem_cons_of_mem _ (gd_mem d l i (by simpa using h))

theorem lenOK_spec {D : Nat} {G : List (List Poly)} (h : lenOK D G = true) (i j : Nat) :
    (gd [] (gd [] G i) j).length ≤ D + 1 := by
  simp only [lenOK, List.all_eq_true, decide_eq_true_eq] at h
  by_cases hi : i < G.length
  · by_cases hj : j < (gd [] G i).length
    · exact h _ (gd_mem [] G i hi) _ (gd_mem [] _ j hj)
    · rw [gd_of_le [] (gd [] G i) j (by omega)]; simp
  · rw [gd_of_le [] G i (by omega)]; simp [gd]

/-- **subtile PSD**: certificates for `A ± B - diag r` and `|R| ≤ C` give `0 ≤ xᵀ G(v) x`. -/
theorem subtile_psd (G : List (List Poly)) (a e d : Int) (D : Nat) (hd : 0 < d) (he : 0 ≤ e) (hD : 1 ≤ D)
    (hlen : lenOK D G = true) (r : List Nat) (s₁ s₂ : Nat) (K₁ K₂ : List (List Int)) (D₁ D₂ : List Nat)
    (h₁ : psdCheck (shiftComb 1 (matA a d D G) (matB a e d D G) r) s₁ K₁ D₁ = true)
    (h₂ : psdCheck (shiftComb (-1) (matA a d D G) (matB a e d D G) r) s₂ K₂ D₂ = true)
    (hC : bndCheck (matC a e d D G) r = true)
    (u : ℝ) (hu₁ : -1 ≤ u) (hu₂ : u ≤ 1) (x : List ℝ) (hx : x.length ≤ r.length) :
    0 ≤ lqf (G.map (List.map (eval (((a:ℝ) + e * u) / d)))) x x := by
  have hu : |u| ≤ 1 := abs_le.mpr ⟨hu₁, hu₂⟩
  set v : ℝ := ((a:ℝ) + e * u) / d
  let fR : Poly → ℝ := fun g => (d:ℝ) ^ D * eval v g - entA a d D g - u * entB a e d D g
  have hfR0 : fR [] = 0 := by simp [fR, entA, entB, sev, deriv]
  let R : List (List ℝ) := G.map (List.map fR)
  have hR : ∀ i < x.length, ∀ j < x.length, |entR R i j| ≤ (ent (matC a e d D G) i j : ℝ) := by
    intro i _ j _
    have e1 : entR R i j = fR (gd [] (gd [] G i) j) := by
      simp only [entR, R]
      rw [gd_map (List.map fR) [] [] rfl, gd_map fR [] 0 hfR0]
    have e2 : ent (matC a e d D G) i j = entC a e d D (gd [] (gd [] G i) j) := by
      simp only [ent, matC]
      rw [gd_map (List.map (entC a e d D)) [] [] rfl, gd_map (entC a e d D) [] 0 (by simp [entC, sev, absP, deriv])]
    rw [e1, e2]
    exact ent_taylor a e d D hd he hD _ (lenOK_spec hlen i j) u hu
  have hmain := interval_psd _ _ _ r s₁ s₂ K₁ K₂ D₁ D₂ h₁ h₂ hC u hu₁ hu₂ R x hx hR
  have hdp : (0:ℝ) < (d:ℝ) ^ D := pow_pos (by exact_mod_cast hd) D
  have hsum : qf (matA a d D G) x + u * qf (matB a e d D G) x + qfR R x =
      (d:ℝ) ^ D * lqf (G.map (List.map (eval v))) x x := by
    rw [lqf_eq_qfW, ← qfR, qf_sum, qf_sum, qfR_sum, qfR_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    have eA : ent (matA a d D G) i j = entA a d D (gd [] (gd [] G i) j) := by
      simp only [ent, matA]; rw [gd_map (List.map (entA a d D)) [] [] rfl, gd_map (entA a d D) [] 0 (by simp [entA, sev])]
    have eB : ent (matB a e d D G) i j = entB a e d D (gd [] (gd [] G i) j) := by
      simp only [ent, matB]; rw [gd_map (List.map (entB a e d D)) [] [] rfl, gd_map (entB a e d D) [] 0 (by simp [entB, sev, deriv])]
    have eR : entR R i j = fR (gd [] (gd [] G i) j) := by
      simp only [entR, R]; rw [gd_map (List.map fR) [] [] rfl, gd_map fR [] 0 hfR0]
    have eG : entR (G.map (List.map (eval v))) i j = eval v (gd [] (gd [] G i) j) := by
      simp only [entR]; rw [gd_map (List.map (eval v)) [] [] rfl, gd_map (eval v) [] 0 (by simp)]
    rw [eA, eB, eR, eG]; simp only [fR]; ring
  rw [hsum] at hmain
  by_contra hneg
  push_neg at hneg
  have := mul_neg_of_pos_of_neg hdp hneg
  linarith

/-- scalar positivity on a subtile -/
theorem subtile_pos (g : Poly) (a e d : Int) (D : Nat) (hd : 0 < d) (he : 0 ≤ e) (hD : 1 ≤ D)
    (hg : decide (g.length ≤ D + 1) = true)
    (h : decide (0 < entA a d D g - |entB a e d D g| - entC a e d D g) = true)
    (u : ℝ) (hu₁ : -1 ≤ u) (hu₂ : u ≤ 1) : 0 < eval (((a:ℝ) + e * u) / d) g := by
  have hu : |u| ≤ 1 := abs_le.mpr ⟨hu₁, hu₂⟩
  have T := ent_taylor a e d D hd he hD g (of_decide_eq_true hg) u hu
  have h' : (0:ℝ) < (entA a d D g : ℝ) - |(entB a e d D g : ℝ)| - entC a e d D g := by
    have := of_decide_eq_true h; exact_mod_cast this
  have hB : -|(entB a e d D g : ℝ)| ≤ u * entB a e d D g := by
    have := abs_mul u (entB a e d D g : ℝ)
    have h2 : |u * (entB a e d D g : ℝ)| ≤ |(entB a e d D g : ℝ)| := by
      rw [this]; calc |u| * |(entB a e d D g : ℝ)| ≤ 1 * |(entB a e d D g : ℝ)| := by gcongr
        _ = _ := one_mul _
    linarith [neg_abs_le (u * (entB a e d D g : ℝ))]
  have hlow := (abs_le.mp T).1
  have hdp : (0:ℝ) < (d:ℝ) ^ D := pow_pos (by exact_mod_cast hd) D
  by_contra hneg; push_neg at hneg
  have := mul_nonpos_of_nonneg_of_nonpos hdp.le hneg
  linarith

end NHPoly
