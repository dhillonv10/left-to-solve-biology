import NHK
import Mathlib.Tactic.FieldSimp

/-! Taylor shift `t = (a + b u)/d` checked by Kronecker shadows, and tail bounds on `|u| ≤ 1`. -/

namespace NHPoly

/-- `comp g = d^(len g - 1) * g((a + b u)/d)` as a polynomial in `u`. -/
def comp (a b d : Int) : Poly → Poly
  | [] => []
  | [c] => [c]
  | c :: r => add [c * d ^ r.length] (mul [a, b] (comp a b d r))

theorem eval_comp {R' : Type*} [Field R'] (a b d : Int) (hd : (d : R') ≠ 0) (u : R') :
    ∀ g : Poly, eval u (comp a b d g) = (d : R') ^ (g.length - 1) * eval ((a + b * u) / d) g
  | [] => by simp [comp]
  | [c] => by simp [comp]
  | c :: c' :: r => by
      have ih := eval_comp a b d hd u (c' :: r)
      simp only [comp] at ih ⊢
      rw [eval_add, eval_mul, ih]
      simp only [List.length_cons, eval_cons, eval_nil, Int.cast_mul, Int.cast_pow, mul_zero, add_zero,
        Nat.add_sub_cancel]
      field_simp
      ring

/-- shadow of `comp` -/
def kcompV (B : Nat) (a b d : Int) : Poly → Int
  | [] => 0
  | [c] => c
  | c :: r => c * d ^ r.length + (a + b * 2 ^ B) * kcompV B a b d r
def kcompN (a b d : Int) : Poly → Nat
  | [] => 0
  | [c] => c.natAbs
  | c :: r => c.natAbs * d.natAbs ^ r.length + (a.natAbs + b.natAbs) * kcompN a b d r

theorem R_comp (B : Nat) (a b d : Int) : ∀ g : Poly, R B (kcompV B a b d g, kcompN a b d g) (comp a b d g)
  | [] => ⟨by simp [comp, kcompV], by simp [comp, kcompN, l1]⟩
  | [c] => ⟨by simp [comp, kcompV], by simp [comp, kcompN, l1]⟩
  | c :: c' :: r => by
      have ih := R_comp B a b d (c' :: r)
      refine ⟨?_, ?_⟩
      · simp only [comp, kcompV]; rw [eval_add, eval_mul, ih.1]; simp only [eval_cons, eval_nil, Int.cast_id, mul_zero, add_zero]; ring
      · simp only [comp, kcompN]
        refine (l1_add _ _).trans ?_
        have hm := l1_mul [a, b] (comp a b d (c' :: r))
        have h1 : l1 [c * d ^ (c' :: r).length] = c.natAbs * d.natAbs ^ (c' :: r).length := by
          simp [l1, Int.natAbs_mul, Int.natAbs_pow]
        have h2 : l1 [a, b] = a.natAbs + b.natAbs := by simp [l1]
        rw [h1]; rw [h2] at hm
        have := Nat.mul_le_mul_left (a.natAbs + b.natAbs) ih.2
        exact Nat.add_le_add le_rfl (hm.trans this)

/-- polynomial equality from a single-shadow check -/
theorem eval_eq_of_kshadow {R' : Type*} [CommRing R'] (B : Nat) (p q : Poly) (kq : K) (hq : R B kq q)
    (h1 : eval ((2:Int) ^ B) p = kq.1) (h2 : 2 * (l1 p + kq.2) < 2 ^ B) (x : R') : eval x p = eval x q := by
  have hr : R B (kadd (eval ((2:Int) ^ B) p, l1 p) (kneg kq)) (add p (neg q)) := R_add ⟨rfl, le_rfl⟩ (R_neg hq)
  have hz : allZero (add p (neg q)) = true := by
    apply allZero_of_kron B
    · have := hr.2; simp only [kadd, kneg] at this; omega
    · rw [hr.1]; simp [kadd, kneg, h1]
  exact eval_eq_of_check x p q hz

/-- `|g(u)| ≤ l1 g` on `|u| ≤ 1` -/
theorem abs_eval_le_l1 (u : ℝ) (hu : |u| ≤ 1) : ∀ g : Poly, |eval u g| ≤ (l1 g : ℝ)
  | [] => by simp [l1]
  | c :: r => by
      have ih := abs_eval_le_l1 u hu r
      simp only [eval_cons, l1, Nat.cast_add, Nat.cast_natAbs]
      calc |(c : ℝ) + u * eval u r| ≤ |(c:ℝ)| + |u| * |eval u r| := by
              rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ |(c:ℝ)| + 1 * (l1 r : ℝ) := by
              gcongr
        _ = _ := by simp

/-- Taylor split: `g(u) = g0 + g1 u + u^2 tail(u)` -/
theorem eval_split (u : ℝ) (g0 g1 : Int) (tl : Poly) :
    eval u (g0 :: g1 :: tl) = g0 + g1 * u + u ^ 2 * eval u tl := by
  simp only [eval_cons]; ring

end NHPoly
