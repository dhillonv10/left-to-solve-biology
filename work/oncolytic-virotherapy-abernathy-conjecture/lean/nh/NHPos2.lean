import NHPos

/-! Positivity of a univariate polynomial on `(a/d, b/d]` from nonnegative coefficients after the
Möbius substitution `x = (b + a u) / (d (1 + u))`, `u ≥ 0`. -/

namespace NHPoly

def ppow (q : Poly) : Nat → Poly
  | 0 => [1]
  | k + 1 => mul q (ppow q k)

theorem eval_ppow (x : ℝ) (q : Poly) : ∀ k : Nat, eval x (ppow q k) = (eval x q) ^ k
  | 0 => by simp [ppow]
  | k + 1 => by simp only [ppow]; rw [eval_mul, eval_ppow x q k]; ring

/-- `mob g = (d (1+u))^(len g - 1) * g((b + a u)/(d (1+u)))` as a polynomial in `u`. -/
def mob (a b d : Int) : Poly → Poly
  | [] => []
  | [c] => [c]
  | c :: r => add (mul [c] (ppow [d, d] r.length)) (mul [b, a] (mob a b d r))

theorem eval_mob (a b d : Int) (u : ℝ) (hd : (d : ℝ) * (1 + u) ≠ 0) :
    ∀ g : Poly, eval u (mob a b d g) = ((d : ℝ) * (1 + u)) ^ (g.length - 1) * eval ((b + a * u) / (d * (1 + u))) g
  | [] => by simp [mob]
  | [c] => by simp [mob]
  | c :: c' :: r => by
      have ih := eval_mob a b d u hd (c' :: r)
      simp only [mob] at ih ⊢
      rw [eval_add, eval_mul, eval_mul, eval_ppow, ih]
      have hx : ((b:ℝ) + u * a) = ((b + a * u) / (d * (1 + u))) * (d * (1 + u)) := by rw [div_mul_cancel₀ _ hd]; ring
      generalize ((b:ℝ) + a * u) / (d * (1 + u)) = x at hx ⊢
      simp only [List.length_cons, eval_cons, eval_nil, mul_zero, add_zero, Nat.add_sub_cancel]
      rw [hx]; ring

theorem eval_pos_mob (p : Poly) (a b d : Int) (hd : 0 < d) (h : posC (mob a b d p) = true) (x : ℝ)
    (h1 : (a : ℝ) / d < x) (h2 : x ≤ (b : ℝ) / d) : 0 < eval x p := by
  have hdr : (0:ℝ) < (d : ℝ) := by exact_mod_cast hd
  have e1 : (0:ℝ) < d * x - a := by rw [div_lt_iff₀ hdr] at h1; linarith
  have e2 : (0:ℝ) ≤ b - d * x := by rw [le_div_iff₀ hdr] at h2; linarith
  set u : ℝ := (b - d * x) / (d * x - a) with hu
  have hu0 : 0 ≤ u := div_nonneg e2 e1.le
  have hpos : (0:ℝ) < d * (1 + u) := by positivity
  have h3 := eval_pos_of_posC u hu0 _ h
  rw [eval_mob a b d u hpos.ne' p] at h3
  have ex : ((b : ℝ) + a * u) / (d * (1 + u)) = x := by
    rw [hu]; field_simp; ring
  rw [ex] at h3
  exact (mul_pos_iff_of_pos_left (pow_pos hpos _)).mp h3
end NHPoly
