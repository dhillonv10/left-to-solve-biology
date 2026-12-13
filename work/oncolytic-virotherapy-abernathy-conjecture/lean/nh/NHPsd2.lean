import NHPsd

/-! Faster kernel evaluation of `sev` (no `d ^ D` per coefficient). -/

namespace NHPoly

def sevStep (c a d : Int) : Int × Int → Int × Int
  | (s, p) => (c * p + a * s, d * p)

/-- `(sevF a d g) = (Σ cᵢ aⁱ d^(n-1-i), d^n)` for `n = g.length`. -/
def sevF (a d : Int) : Poly → Int × Int
  | [] => (0, 1)
  | c :: r => sevStep c a d (sevF a d r)

theorem sevF_snd (a d : Int) : ∀ g : Poly, (sevF a d g).2 = d ^ g.length
  | [] => by simp [sevF]
  | c :: r => by
      have ih := sevF_snd a d r
      simp only [sevF, sevStep, List.length_cons]
      rw [ih]; ring

theorem sev_nil' (a d : Int) (D : Nat) : sev a d D [] = 0 := by cases D <;> rfl

theorem sevF_spec (a d : Int) : ∀ (g : Poly) (D : Nat), g.length ≤ D + 1 →
    sev a d D g = (sevF a d g).1 * d ^ (D + 1 - g.length)
  | [], D, _ => by simp [sev_nil', sevF]
  | [c], D, _ => by
      have h0 : sev a d D [c] = c * d ^ D + a * sev a d (D - 1) [] := by cases D <;> rfl
      rw [h0, sev_nil']
      simp [sevF, sevStep]
  | c :: c' :: r, D, h => by
      simp only [List.length_cons] at h
      have hD : 1 ≤ D := by omega
      have h0 : sev a d D (c :: c' :: r) = c * d ^ D + a * sev a d (D - 1) (c' :: r) := by cases D <;> rfl
      have ih := sevF_spec a d (c' :: r) (D - 1) (by simp only [List.length_cons]; omega)
      have hp := sevF_snd a d (c' :: r)
      rw [h0, ih]
      simp only [sevF, sevStep, List.length_cons] at hp ⊢
      rw [hp]
      have e1 : D - 1 + 1 - (r.length + 1) = D - (r.length + 1) := by omega
      have e2 : D + 1 - (r.length + 1 + 1) = D - (r.length + 1) := by omega
      have e3 : D = (r.length + 1) + (D - (r.length + 1)) := by omega
      rw [e1, e2]
      generalize D - (r.length + 1) = k at e3 ⊢
      subst e3
      rw [pow_add]; ring

def sevQ (a d : Int) (D : Nat) (g : Poly) : Int := (sevF a d g).1 * d ^ (D + 1 - g.length)

def entA' (a d : Int) (D : Nat) (g : Poly) : Int := sevQ a d D g
def entB' (a e d : Int) (D : Nat) (g : Poly) : Int := e * sevQ a d (D - 1) (deriv g)
def entC' (a e d : Int) (D : Nat) (g : Poly) : Int :=
  sevQ (|a| + e) d D (absP g) - sevQ |a| d D (absP g) - e * sevQ |a| d (D - 1) (deriv (absP g))
def matA' (a d : Int) (D : Nat) (G : List (List Poly)) : List (List Int) := G.map (·.map (entA' a d D))
def matB' (a e d : Int) (D : Nat) (G : List (List Poly)) : List (List Int) := G.map (·.map (entB' a e d D))
def matC' (a e d : Int) (D : Nat) (G : List (List Poly)) : List (List Int) := G.map (·.map (entC' a e d D))

theorem ent_eq' (a e d : Int) (D : Nat) (hD : 1 ≤ D) (g : Poly) (hg : g.length ≤ D + 1) :
    entA a d D g = entA' a d D g ∧ entB a e d D g = entB' a e d D g ∧ entC a e d D g = entC' a e d D g := by
  have hd1 : (deriv g).length ≤ D - 1 + 1 := by have := length_deriv g D hg hD; omega
  have hab : (absP g).length ≤ D + 1 := by rw [length_absP]; exact hg
  have hd2 : (deriv (absP g)).length ≤ D - 1 + 1 := by have := length_deriv (absP g) D hab hD; omega
  refine ⟨?_, ?_, ?_⟩
  · simp only [entA, entA', sevQ]; exact sevF_spec a d g D hg
  · simp only [entB, entB', sevQ]; rw [sevF_spec a d _ _ hd1]
  · simp only [entC, entC', sevQ]
    rw [sevF_spec _ d _ _ hab, sevF_spec _ d _ _ hab, sevF_spec _ d _ _ hd2]

theorem map2_congr {f f' : Poly → Int} (G : List (List Poly))
    (h : ∀ row ∈ G, ∀ g ∈ row, f g = f' g) : G.map (·.map f) = G.map (·.map f') :=
  List.map_congr_left (fun row hr => List.map_congr_left (fun g hg => h row hr g hg))

theorem lenOK_mem {D : Nat} {G : List (List Poly)} (h : lenOK D G = true) :
    ∀ row ∈ G, ∀ g ∈ row, g.length ≤ D + 1 := by
  intro row hr g hg
  simp only [lenOK, List.all_eq_true, decide_eq_true_eq] at h
  exact h row hr g hg

theorem mats_eq' (G : List (List Poly)) (a e d : Int) (D : Nat) (hD : 1 ≤ D) (hlen : lenOK D G = true) :
    matA a d D G = matA' a d D G ∧ matB a e d D G = matB' a e d D G ∧ matC a e d D G = matC' a e d D G :=
  ⟨map2_congr G (fun row hr g hg => (ent_eq' a e d D hD g (lenOK_mem hlen row hr g hg)).1),
   map2_congr G (fun row hr g hg => (ent_eq' a e d D hD g (lenOK_mem hlen row hr g hg)).2.1),
   map2_congr G (fun row hr g hg => (ent_eq' a e d D hD g (lenOK_mem hlen row hr g hg)).2.2)⟩

/-- `subtile_psd` with the fast evaluators in the kernel-checked hypotheses. -/
theorem subtile_psd2 (G : List (List Poly)) (a e d : Int) (D : Nat) (hd : 0 < d) (he : 0 ≤ e) (hD : 1 ≤ D)
    (hlen : lenOK D G = true) (r : List Nat) (s₁ s₂ : Nat) (K₁ K₂ : List (List Int)) (D₁ D₂ : List Nat)
    (h₁ : psdCheck (shiftComb 1 (matA' a d D G) (matB' a e d D G) r) s₁ K₁ D₁ = true)
    (h₂ : psdCheck (shiftComb (-1) (matA' a d D G) (matB' a e d D G) r) s₂ K₂ D₂ = true)
    (hC : bndCheck (matC' a e d D G) r = true)
    (u : ℝ) (hu₁ : -1 ≤ u) (hu₂ : u ≤ 1) (x : List ℝ) (hx : x.length ≤ r.length) :
    0 ≤ lqf (G.map (List.map (eval (((a:ℝ) + e * u) / d)))) x x := by
  obtain ⟨eA, eB, eC⟩ := mats_eq' G a e d D hD hlen
  rw [← eA, ← eB] at h₁ h₂
  rw [← eC] at hC
  exact subtile_psd G a e d D hd he hD hlen r s₁ s₂ K₁ K₂ D₁ D₂ h₁ h₂ hC u hu₁ hu₂ x hx

end NHPoly
