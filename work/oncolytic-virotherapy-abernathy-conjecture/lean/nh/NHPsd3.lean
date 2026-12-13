import NHPsd2

/-! One-pass evaluation of value and derivative (`ev3`), and a subtile PSD theorem whose
    matrix entries are supplied as literals with one small kernel check per entry. -/

namespace NHPoly

def ev3Step (c a d : Int) : Int × Int × Int → Int × Int × Int
  | (s, t, p) => (c * p + a * s, s + a * t, d * p)

/-- `(S, T, P)` with `S·d = dⁿ g(a/d)`, `T·d² = dⁿ g'(a/d)`, `P = dⁿ` (`n = g.length`). -/
def ev3 (a d : Int) : Poly → Int × Int × Int
  | [] => (0, 0, 1)
  | c :: r => ev3Step c a d (ev3 a d r)

theorem ev3_real' (a d : Int) (x : ℝ) (hx : x * d = a) : ∀ g : Poly,
    (((ev3 a d g).1 : Int) : ℝ) * d = (d:ℝ) ^ g.length * eval x g ∧
    (((ev3 a d g).2.1 : Int) : ℝ) * (d:ℝ) ^ 2 = (d:ℝ) ^ g.length * eval x (deriv g) ∧
    (((ev3 a d g).2.2 : Int) : ℝ) = (d:ℝ) ^ g.length
  | [] => by simp [ev3, deriv]
  | c :: r => by
      obtain ⟨h1, h2, h3⟩ := ev3_real' a d x hx r
      rcases hr : ev3 a d r with ⟨s, t, p⟩
      rw [hr] at h1 h2 h3
      simp only at h1 h2 h3
      refine ⟨?_, ?_, ?_⟩
      · simp only [ev3, hr, ev3Step, List.length_cons, eval_cons]
        push_cast
        linear_combination (c:ℝ) * d * h3 + (a:ℝ) * h1 - (d:ℝ) ^ r.length * eval x r * hx
      · simp only [ev3, hr, ev3Step, List.length_cons]
        rw [eval_deriv_cons]
        push_cast
        linear_combination (d:ℝ) * h1 + (a:ℝ) * h2 - (d:ℝ) ^ r.length * eval x (deriv r) * hx
      · simp only [ev3, hr, ev3Step, List.length_cons]
        push_cast
        rw [h3]; ring

theorem ev3_real (a d : Int) (hd : (d:ℝ) ≠ 0) (g : Poly) :
    (((ev3 a d g).1 : Int) : ℝ) * d = (d:ℝ) ^ g.length * eval ((a:ℝ) / d) g ∧
    (((ev3 a d g).2.1 : Int) : ℝ) * (d:ℝ) ^ 2 = (d:ℝ) ^ g.length * eval ((a:ℝ) / d) (deriv g) ∧
    (((ev3 a d g).2.2 : Int) : ℝ) = (d:ℝ) ^ g.length :=
  ev3_real' a d _ (div_mul_cancel₀ _ hd) g

theorem ev3_sev (a d : Int) (hd : 0 < d) (D : Nat) (g : Poly) (hg : g.length ≤ D + 1) :
    sev a d D g = (ev3 a d g).1 * d ^ (D + 1 - g.length) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := (ev3_real a d hd' g).1
  have hs := sev_eq a d hd' D g hg
  have key : ((sev a d D g : Int) : ℝ) * d = (((ev3 a d g).1 * d ^ (D + 1 - g.length) : Int) : ℝ) * d := by
    rw [hs]; push_cast
    have e : (d:ℝ) ^ (D + 1) = (d:ℝ) ^ g.length * (d:ℝ) ^ (D + 1 - g.length) := by
      rw [← pow_add]; congr 1; omega
    calc (d:ℝ) ^ D * eval ((a:ℝ) / d) g * d = (d:ℝ) ^ (D + 1) * eval ((a:ℝ) / d) g := by ring
      _ = ((ev3 a d g).1 : ℝ) * d * (d:ℝ) ^ (D + 1 - g.length) := by rw [e, h]; ring
      _ = _ := by ring
  exact_mod_cast mul_right_cancel₀ hd' key

theorem ev3_sev_deriv (a d : Int) (hd : 0 < d) (D : Nat) (hD : 1 ≤ D) (g : Poly) (hg : g.length ≤ D + 1) :
    sev a d (D - 1) (deriv g) = (ev3 a d g).2.1 * d ^ (D + 1 - g.length) := by
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h := (ev3_real a d hd' g).2.1
  have hl : (deriv g).length ≤ D - 1 + 1 := by have := length_deriv g D hg hD; omega
  have hs := sev_eq a d hd' (D - 1) (deriv g) hl
  have hd2 : ((d:ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hd'
  have key : ((sev a d (D - 1) (deriv g) : Int) : ℝ) * (d:ℝ) ^ 2 =
      (((ev3 a d g).2.1 * d ^ (D + 1 - g.length) : Int) : ℝ) * (d:ℝ) ^ 2 := by
    rw [hs]; push_cast
    have e : (d:ℝ) ^ (D + 1) = (d:ℝ) ^ g.length * (d:ℝ) ^ (D + 1 - g.length) := by
      rw [← pow_add]; congr 1; omega
    have e2 : (d:ℝ) ^ (D - 1) * (d:ℝ) ^ 2 = (d:ℝ) ^ (D + 1) := by
      rw [← pow_add]; congr 1; omega
    calc (d:ℝ) ^ (D - 1) * eval ((a:ℝ) / d) (deriv g) * (d:ℝ) ^ 2
        = ((d:ℝ) ^ (D - 1) * (d:ℝ) ^ 2) * eval ((a:ℝ) / d) (deriv g) := by ring
      _ = ((ev3 a d g).2.1 : ℝ) * (d:ℝ) ^ 2 * (d:ℝ) ^ (D + 1 - g.length) := by rw [e2, e, h]; ring
      _ = _ := by ring
  exact_mod_cast mul_right_cancel₀ hd2 key

def entE1 (pw : Int) : Int × Int × Int → Int × Int
  | (s, t, _) => (s * pw, t * pw)

/-- `(entA, entB, entC)` in one go. -/
def entE (a e d : Int) (D : Nat) (g : Poly) : Int × Int × Int :=
  ((entE1 (d ^ (D + 1 - g.length)) (ev3 a d g)).1,
   e * (entE1 (d ^ (D + 1 - g.length)) (ev3 a d g)).2,
   (entE1 (d ^ (D + 1 - g.length)) (ev3 (|a| + e) d (absP g))).1
     - (entE1 (d ^ (D + 1 - g.length)) (ev3 |a| d (absP g))).1
     - e * (entE1 (d ^ (D + 1 - g.length)) (ev3 |a| d (absP g))).2)

theorem entE1_eq (pw : Int) (x : Int × Int × Int) : entE1 pw x = (x.1 * pw, x.2.1 * pw) := by
  rcases x with ⟨s, t, p⟩; rfl

theorem entE_eq (a e d : Int) (D : Nat) (hd : 0 < d) (hD : 1 ≤ D) (g : Poly) (hg : g.length ≤ D + 1) :
    entE a e d D g = (entA a d D g, entB a e d D g, entC a e d D g) := by
  have hab : (absP g).length ≤ D + 1 := by rw [length_absP]; exact hg
  simp only [entE, entE1_eq, entA, entB, entC]
  rw [ev3_sev a d hd D g hg, ev3_sev_deriv a d hd D hD g hg,
      ev3_sev (|a| + e) d hd D _ hab, ev3_sev |a| d hd D _ hab, ev3_sev_deriv |a| d hd D hD _ hab,
      length_absP]

theorem forall₂_map {α β : Type} (F : α → β) : ∀ (xs : List α) (ys : List β),
    List.Forall₂ (fun g l => F g = l) xs ys → xs.map F = ys
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.map_cons, h, forall₂_map F _ _ t]

theorem forall₂_map2 {α β : Type} (F : α → β) : ∀ (G : List (List α)) (L : List (List β)),
    List.Forall₂ (List.Forall₂ (fun g l => F g = l)) G L → G.map (·.map F) = L
  | _, _, .nil => rfl
  | _, _, .cons h t => by simp only [List.map_cons, forall₂_map F _ _ h, forall₂_map2 F _ _ t]

theorem map2_comp {α β γ : Type} (f : α → β) (p : β → γ) (G : List (List α)) :
    (G.map (·.map f)).map (·.map p) = G.map (·.map (fun x => p (f x))) := by
  simp [List.map_map, Function.comp_def]

/-- `subtile_psd` with literal entry data `L` (`L i j = entE … (G i j)`, one kernel check per entry). -/
theorem subtile_psd4 (G : List (List Poly)) (L : List (List (Int × Int × Int))) (a e d : Int) (D : Nat)
    (hd : 0 < d) (he : 0 ≤ e) (hD : 1 ≤ D) (hlen : lenOK D G = true)
    (hL : List.Forall₂ (List.Forall₂ (fun g l => entE a e d D g = l)) G L)
    (r : List Nat) (s₁ s₂ : Nat) (K₁ K₂ : List (List Int)) (D₁ D₂ : List Nat)
    (h₁ : psdCheck (shiftComb 1 (L.map (·.map (·.1))) (L.map (·.map (·.2.1))) r) s₁ K₁ D₁ = true)
    (h₂ : psdCheck (shiftComb (-1) (L.map (·.map (·.1))) (L.map (·.map (·.2.1))) r) s₂ K₂ D₂ = true)
    (hC : bndCheck (L.map (·.map (·.2.2))) r = true)
    (u : ℝ) (hu₁ : -1 ≤ u) (hu₂ : u ≤ 1) (x : List ℝ) (hx : x.length ≤ r.length) :
    0 ≤ lqf (G.map (List.map (eval (((a:ℝ) + e * u) / d)))) x x := by
  have hGL := forall₂_map2 (entE a e d D) G L hL
  have hmem := lenOK_mem hlen
  have eA : matA a d D G = L.map (·.map (·.1)) := by
    rw [← hGL, map2_comp]
    exact map2_congr G (fun row hr g hg => by rw [entE_eq a e d D hd hD g (hmem row hr g hg)])
  have eB : matB a e d D G = L.map (·.map (·.2.1)) := by
    rw [← hGL, map2_comp]
    exact map2_congr G (fun row hr g hg => by rw [entE_eq a e d D hd hD g (hmem row hr g hg)])
  have eC : matC a e d D G = L.map (·.map (·.2.2)) := by
    rw [← hGL, map2_comp]
    exact map2_congr G (fun row hr g hg => by rw [entE_eq a e d D hd hD g (hmem row hr g hg)])
  rw [← eA, ← eB] at h₁ h₂
  rw [← eC] at hC
  exact subtile_psd G a e d D hd he hD hlen r s₁ s₂ K₁ K₂ D₁ D₂ h₁ h₂ hC u hu₁ hu₂ x hx

end NHPoly
