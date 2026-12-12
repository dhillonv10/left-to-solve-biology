import NHPoly
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positive semidefiniteness of integer matrices by reflection

Matrices are `List (List Int)` (row major), vectors are `List ℝ`.  All list operations use
"padding" semantics (missing entries are `0`), so every algebraic identity below holds without
dimension hypotheses.

* `qf M x = ∑ᵢ ∑ⱼ Mᵢⱼ xᵢ xⱼ` (`qfR` for real matrices).
* `psdCheck M s K D` : pure integer checker; `psd_sound` : it implies `0 ≤ qf M x`.
  Certificate: `E := s•M − K·diag(D)·Kᵀ` must satisfy `|row_i E|₁ + |col_i E|₁ ≤ 4 Eᵢᵢ`
  (for symmetric `E` this is exactly diagonal dominance with nonnegative diagonal).
* `interval_psd` : two certificates for `A ± B − diag r` plus an entrywise bound check on a real
  perturbation give `0 ≤ qf A x + u * qf B x + qfR R x` for all `u ∈ [-1,1]`.

All computational functions are structurally recursive on lists; use `by decide +kernel`. -/

namespace NHPoly
open Finset

/-! ### list access with default -/

def gd {α : Type _} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, n + 1 => gd d l n

@[simp] theorem gd_nil {α : Type _} (d : α) (n : Nat) : gd d [] n = d := rfl
@[simp] theorem gd_cons_zero {α : Type _} (d a : α) (l : List α) : gd d (a :: l) 0 = a := rfl
@[simp] theorem gd_cons_succ {α : Type _} (d a : α) (l : List α) (n : Nat) :
    gd d (a :: l) (n + 1) = gd d l n := rfl

theorem gd_of_le {α : Type _} (d : α) : ∀ (l : List α) (n : Nat), l.length ≤ n → gd d l n = d
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: l, n + 1, h => by simp only [gd_cons_succ]; exact gd_of_le d l n (by simpa using h)

theorem gd_map_comp {α β γ : Type _} (f : α → β) (h : β → γ) (da : α) (db : β)
    (hd : h (f da) = h db) : ∀ (l : List α) (n : Nat), h (gd db (l.map f) n) = h (f (gd da l n))
  | [], _ => by simp [hd]
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by simp only [List.map_cons, gd_cons_succ]; exact gd_map_comp f h da db hd l n

theorem gd_map {α β : Type _} (f : α → β) (da : α) (db : β) (hd : f da = db) (l : List α)
    (n : Nat) : gd db (l.map f) n = f (gd da l n) :=
  gd_map_comp f id da db hd l n

/-- entry `(i,j)` of an integer matrix (0 outside) -/
def ent (M : List (List Int)) (i j : Nat) : Int := gd 0 (gd [] M i) j
/-- entry `(i,j)` of a real matrix (0 outside) -/
def entR (R : List (List ℝ)) (i j : Nat) : ℝ := gd 0 (gd [] R i) j

/-! ### quadratic forms -/

def dotW {α : Type _} (c : α → ℝ) : List α → List ℝ → ℝ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: r, y :: ys => c a * y + dotW c r ys

def qfW {α : Type _} (c : α → ℝ) : List (List α) → List ℝ → List ℝ → ℝ
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | row :: M, y :: ys, x => y * dotW c row x + qfW c M ys x

/-- `qf M x = ∑ᵢ ∑ⱼ Mᵢⱼ xᵢ xⱼ` for an integer matrix. -/
def qf (M : List (List Int)) (x : List ℝ) : ℝ := qfW (fun a : Int => (a : ℝ)) M x x
/-- `qfR R x = ∑ᵢ ∑ⱼ Rᵢⱼ xᵢ xⱼ` for a real matrix. -/
def qfR (R : List (List ℝ)) (x : List ℝ) : ℝ := qfW id R x x

theorem dotW_eq {α : Type _} [Zero α] (c : α → ℝ) (hc : c 0 = 0) :
    ∀ (r : List α) (y : List ℝ), dotW c r y = ∑ j ∈ range y.length, c (gd 0 r j) * gd 0 y j
  | [], y => by simp [dotW, hc]
  | _ :: _, [] => by simp [dotW]
  | a :: r, y :: ys => by
      rw [List.length_cons, sum_range_succ', dotW, dotW_eq c hc r ys]
      simp only [gd_cons_succ, gd_cons_zero]; ring

theorem qfW_eq {α : Type _} (c : α → ℝ) (x : List ℝ) (h0 : dotW c [] x = 0) :
    ∀ (M : List (List α)) (y : List ℝ),
      qfW c M y x = ∑ i ∈ range y.length, gd 0 y i * dotW c (gd [] M i) x
  | [], y => by simp [qfW, h0]
  | _ :: _, [] => by simp [qfW]
  | row :: M, y :: ys => by
      rw [List.length_cons, sum_range_succ', qfW, qfW_eq c x h0 M ys]
      simp only [gd_cons_succ, gd_cons_zero]; ring

theorem qfW_sum {α : Type _} [Zero α] (c : α → ℝ) (hc : c 0 = 0) (M : List (List α))
    (x : List ℝ) :
    qfW c M x x = ∑ i ∈ range x.length, ∑ j ∈ range x.length,
      c (gd 0 (gd [] M i) j) * gd 0 x i * gd 0 x j := by
  rw [qfW_eq c x (by simp [dotW])]
  refine sum_congr rfl (fun i _ => ?_)
  rw [dotW_eq c hc, mul_sum]
  refine sum_congr rfl (fun j _ => ?_); ring

theorem qf_sum (M : List (List Int)) (x : List ℝ) :
    qf M x = ∑ i ∈ range x.length, ∑ j ∈ range x.length,
      (ent M i j : ℝ) * gd 0 x i * gd 0 x j :=
  qfW_sum _ (by simp) M x

theorem qfR_sum (R : List (List ℝ)) (x : List ℝ) :
    qfR R x = ∑ i ∈ range x.length, ∑ j ∈ range x.length,
      entR R i j * gd 0 x i * gd 0 x j :=
  qfW_sum id rfl R x

/-! ### real inequalities on index functions -/

theorem sum_sq_split (n : Nat) (c : Nat → Nat → ℝ) (X : Nat → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, c i j * (X i ^ 2 + X j ^ 2) / 2 =
      ∑ i ∈ range n, (∑ j ∈ range n, c i j + ∑ j ∈ range n, c j i) / 2 * X i ^ 2 := by
  have h1 : ∀ i j, c i j * (X i ^ 2 + X j ^ 2) / 2 = c i j * X i ^ 2 / 2 + c i j * X j ^ 2 / 2 :=
    fun i j => by ring
  simp only [h1, sum_add_distrib]
  rw [sum_comm (f := fun i j => c i j * X j ^ 2 / 2)]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [show ∀ a b : ℝ, (a + b) / 2 * X i ^ 2 = a * (X i ^ 2 / 2) + b * (X i ^ 2 / 2) from
    fun a b => by ring, sum_mul, sum_mul]
  congr 1 <;> refine sum_congr rfl (fun j _ => ?_) <;> ring

theorem abs_mul_le_sq (e a b : ℝ) : -(|e| * (a ^ 2 + b ^ 2) / 2) ≤ e * a * b := by
  have h0 : -(e * (a * b)) ≤ |e * (a * b)| := neg_le_abs _
  rw [abs_mul] at h0
  have h2 : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]
  have h3 : |e| * |a * b| ≤ |e| * ((a ^ 2 + b ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left h2 (abs_nonneg e)
  nlinarith

/-- diagonal dominance (row + column version) implies nonnegativity of the quadratic form -/
theorem dd_nonneg (n : Nat) (e : Nat → Nat → ℝ) (X : Nat → ℝ)
    (h : ∀ i < n, ∑ j ∈ range n, |e i j| + ∑ j ∈ range n, |e j i| ≤ 4 * e i i) :
    0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, e i j * X i * X j := by
  set T : Nat → Nat → ℝ := fun i j => e i j * X i * X j + |e i j| * (X i ^ 2 + X j ^ 2) / 2
  have hT : ∀ i j, 0 ≤ T i j := fun i j => by
    have := abs_mul_le_sq (e i j) (X i) (X j); simp only [T]; linarith
  have hsplit : ∑ i ∈ range n, ∑ j ∈ range n, e i j * X i * X j =
      ∑ i ∈ range n, ∑ j ∈ range n, T i j -
        ∑ i ∈ range n, (∑ j ∈ range n, |e i j| + ∑ j ∈ range n, |e j i|) / 2 * X i ^ 2 := by
    rw [← sum_sq_split n (fun i j => |e i j|) X, ← sum_sub_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← sum_sub_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [T]; ring
  have hdiag : ∀ i ∈ range n, T i i ≤ ∑ j ∈ range n, T i j :=
    fun i hi => single_le_sum (fun j _ => hT i j) hi
  rw [hsplit, sub_nonneg]
  calc ∑ i ∈ range n, (∑ j ∈ range n, |e i j| + ∑ j ∈ range n, |e j i|) / 2 * X i ^ 2
      ≤ ∑ i ∈ range n, T i i := by
        refine sum_le_sum (fun i hi => ?_)
        have h1 := h i (mem_range.1 hi)
        have h2 := le_abs_self (e i i)
        have h3 : T i i = (e i i + |e i i|) * X i ^ 2 := by simp only [T]; ring
        rw [h3]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, T i j := sum_le_sum hdiag

/-- entrywise bounded perturbation: `∑ Rᵢⱼ xᵢ xⱼ ≥ -∑ ρᵢ xᵢ²` -/
theorem pert_lower (n : Nat) (R c : Nat → Nat → ℝ) (ρ X : Nat → ℝ)
    (hR : ∀ i < n, ∀ j < n, |R i j| ≤ c i j)
    (hc : ∀ i < n, ∑ j ∈ range n, c i j + ∑ j ∈ range n, c j i ≤ 2 * ρ i) :
    -∑ i ∈ range n, ρ i * X i ^ 2 ≤ ∑ i ∈ range n, ∑ j ∈ range n, R i j * X i * X j := by
  have h1 : -∑ i ∈ range n, (∑ j ∈ range n, c i j + ∑ j ∈ range n, c j i) / 2 * X i ^ 2 ≤
      ∑ i ∈ range n, ∑ j ∈ range n, R i j * X i * X j := by
    rw [← sum_sq_split, ← sum_neg_distrib]
    refine sum_le_sum (fun i hi => ?_)
    rw [← sum_neg_distrib]
    refine sum_le_sum (fun j hj => ?_)
    have := abs_mul_le_sq (R i j) (X i) (X j)
    have h2 := hR i (mem_range.1 hi) j (mem_range.1 hj)
    have h3 : |R i j| * (X i ^ 2 + X j ^ 2) ≤ c i j * (X i ^ 2 + X j ^ 2) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  refine le_trans ?_ h1
  rw [neg_le_neg_iff]
  refine sum_le_sum (fun i hi => ?_)
  have := hc i (mem_range.1 hi)
  exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-! ### integer list computations -/

/-- row addition with padding -/
def addRow : List Int → List Int → List Int
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: addRow p q

/-- matrix addition with padding -/
def madd : List (List Int) → List (List Int) → List (List Int)
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => addRow a b :: madd A B

def msmul (c : Int) (A : List (List Int)) : List (List Int) := A.map (fun row => row.map (c * ·))

def absRow (r : List Int) : List Int := r.map (fun a => (a.natAbs : Int))

def absSum : List Int → Int
  | [] => 0
  | a :: l => (a.natAbs : Int) + absSum l

/-- absolute row sums -/
def rowAbs : List (List Int) → List Int
  | [] => []
  | r :: E => absSum r :: rowAbs E

/-- absolute column sums -/
def colAbs : List (List Int) → List Int
  | [] => []
  | r :: E => addRow (absRow r) (colAbs E)

/-- diagonal, starting at column `k` -/
def diagOf (k : Nat) : List (List Int) → List Int
  | [] => []
  | r :: E => gd 0 r k :: diagOf (k + 1) E

/-- `rs_i + cs_i ≤ c * ds_i` for all `i < ds.length` -/
def rcOK (c : Int) : List Int → List Int → List Int → Bool
  | [], _, _ => true
  | d :: ds, rs, cs => decide (rs.headD 0 + cs.headD 0 ≤ c * d) && rcOK c ds rs.tail cs.tail

/-- (row+column) diagonal dominance check -/
def ddCheck (E : List (List Int)) : Bool := rcOK 4 (diagOf 0 E) (rowAbs E) (colAbs E)

/-- `∑ₖ Dₖ aₖ bₖ` -/
def wdot : List Nat → List Int → List Int → Int
  | [], _, _ => 0
  | _ :: _, [], _ => 0
  | _ :: _, _ :: _, [] => 0
  | d :: D, a :: as, b :: bs => (d : Int) * a * b + wdot D as bs

/-- row `i` of `s•M − K diag(D) Kᵀ`: `mi` = row `i` of `M`, `ki` = row `i` of `K`,
    second list argument = (remaining) rows of `K` -/
def erow (s : Int) (D : List Nat) (ki : List Int) : List Int → List (List Int) → List Int
  | [], K => K.map (fun kj => -wdot D ki kj)
  | m :: ms, [] => (m :: ms).map (s * ·)
  | m :: ms, kj :: K => (s * m - wdot D ki kj) :: erow s D ki ms K

/-- `s•M − K diag(D) Kᵀ` (call as `emat s D K M K`) -/
def emat (s : Int) (D : List Nat) (K : List (List Int)) :
    List (List Int) → List (List Int) → List (List Int)
  | [], K' => K'.map (fun ki => erow s D ki [] K)
  | mi :: M, [] => (mi :: M).map (fun mi => erow s D [] mi K)
  | mi :: M, ki :: K' => erow s D ki mi K :: emat s D K M K'

/-- **PSD certificate checker.** Succeeds iff `s > 0` and `E = s•M − K·diag(D)·Kᵀ` satisfies
    `∑ⱼ|Eᵢⱼ| + ∑ⱼ|Eⱼᵢ| ≤ 4 Eᵢᵢ` for every row `i` (`K` row-major). -/
def psdCheck (M : List (List Int)) (s : Nat) (K : List (List Int)) (D : List Nat) : Bool :=
  decide (0 < s) && ddCheck (emat (s : Int) D K M K)

/-! ### lemmas about the computations -/

@[simp] theorem gd_addRow : ∀ (p q : List Int) (j : Nat),
    gd 0 (addRow p q) j = gd 0 p j + gd 0 q j
  | [], q, j => by simp [addRow]
  | a :: p, [], j => by simp [addRow]
  | a :: p, b :: q, 0 => by simp [addRow]
  | a :: p, b :: q, j + 1 => by simp [addRow, gd_addRow p q j]

theorem ent_madd : ∀ (A B : List (List Int)) (i j : Nat),
    ent (madd A B) i j = ent A i j + ent B i j
  | [], B, i, j => by simp [madd, ent]
  | a :: A, [], i, j => by simp [madd, ent]
  | a :: A, b :: B, 0, j => by simp [madd, ent]
  | a :: A, b :: B, i + 1, j => by simpa [madd, ent] using ent_madd A B i j

theorem ent_msmul (c : Int) (A : List (List Int)) (i j : Nat) :
    ent (msmul c A) i j = c * ent A i j := by
  unfold ent msmul
  rw [gd_map _ [] [] rfl, gd_map _ 0 0 (by simp)]

theorem length_madd : ∀ (A B : List (List Int)), (madd A B).length = max A.length B.length
  | [], B => by simp [madd]
  | a :: A, [] => by simp [madd]
  | a :: A, b :: B => by simp [madd, length_madd A B, Nat.succ_max_succ]

theorem absSum_eq : ∀ (r : List Int),
    absSum r = ∑ j ∈ range r.length, |gd 0 r j|
  | [] => by simp [absSum]
  | a :: r => by
      rw [List.length_cons, sum_range_succ', absSum, absSum_eq r]
      simp [add_comm]

theorem gd_rowAbs : ∀ (E : List (List Int)) (i : Nat), gd 0 (rowAbs E) i = absSum (gd [] E i)
  | [], i => by simp [rowAbs, absSum]
  | r :: E, 0 => by simp [rowAbs]
  | r :: E, i + 1 => by simp [rowAbs, gd_rowAbs E i]

theorem gd_colAbs : ∀ (E : List (List Int)) (j : Nat),
    gd 0 (colAbs E) j = ∑ i ∈ range E.length, |ent E i j|
  | [], j => by simp [colAbs]
  | r :: E, j => by
      rw [colAbs, gd_addRow, gd_colAbs E j, List.length_cons, sum_range_succ']
      simp only [ent, gd_cons_succ, gd_cons_zero, absRow]
      rw [gd_map _ 0 0 (by simp), Int.natCast_natAbs, add_comm]

theorem gd_diagOf : ∀ (E : List (List Int)) (k i : Nat), gd 0 (diagOf k E) i = gd 0 (gd [] E i) (k + i)
  | [], k, i => by simp [diagOf]
  | r :: E, k, 0 => by simp [diagOf]
  | r :: E, k, i + 1 => by
      simp only [diagOf, gd_cons_succ, gd_diagOf E (k + 1) i]; congr 1; omega

theorem length_diagOf : ∀ (E : List (List Int)) (k : Nat), (diagOf k E).length = E.length
  | [], _ => rfl
  | _ :: E, k => by simp [diagOf, length_diagOf E (k + 1)]

theorem rcOK_spec (c : Int) : ∀ (ds rs cs : List Int), rcOK c ds rs cs = true →
    ∀ i < ds.length, gd 0 rs i + gd 0 cs i ≤ c * gd 0 ds i
  | [], _, _, _, i, hi => by simp at hi
  | d :: ds, rs, cs, h, i, hi => by
      simp only [rcOK, Bool.and_eq_true, decide_eq_true_eq] at h
      cases i with
      | zero => cases rs <;> cases cs <;> simpa using h.1
      | succ i =>
        have := rcOK_spec c ds rs.tail cs.tail h.2 i (by simpa using hi)
        cases rs <;> cases cs <;> simpa using this

/-- partial sums of a nonnegative function vanishing beyond `N` are bounded by the sum up to `N` -/
theorem sum_range_le_of_vanish (g : Nat → ℝ) (N n : Nat) (hg : ∀ i, 0 ≤ g i)
    (hz : ∀ i, N ≤ i → g i = 0) : ∑ i ∈ range n, g i ≤ ∑ i ∈ range N, g i := by
  calc ∑ i ∈ range n, g i ≤ ∑ i ∈ range (max n N), g i :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (le_max_left _ _))
          (fun i _ _ => hg i)
    _ = ∑ i ∈ range N, g i := by
        refine (sum_subset (range_subset_range.2 (le_max_right _ _)) ?_).symm
        intro i _ hi; exact hz i (by simpa using hi)

theorem ent_of_le_row (E : List (List Int)) (i j : Nat) (h : E.length ≤ i) : ent E i j = 0 := by
  simp [ent, gd_of_le [] E i h]

theorem ent_of_le_col (E : List (List Int)) (i j : Nat) (h : (gd [] E i).length ≤ j) :
    ent E i j = 0 := gd_of_le 0 _ j h

/-- the two absolute sums over `range n` are bounded by the computed row/column sums -/
theorem rowcol_bound (E : List (List Int)) (n i : Nat) :
    ∑ j ∈ range n, |(ent E i j : ℝ)| + ∑ j ∈ range n, |(ent E j i : ℝ)| ≤
      ((gd 0 (rowAbs E) i + gd 0 (colAbs E) i : Int) : ℝ) := by
  rw [gd_rowAbs, gd_colAbs, absSum_eq]
  push_cast
  refine add_le_add ?_ ?_
  · exact sum_range_le_of_vanish (fun j => |(ent E i j : ℝ)|) _ n (fun _ => abs_nonneg _)
      (fun j hj => by rw [ent_of_le_col E i j hj]; simp)
  · exact sum_range_le_of_vanish (fun j => |(ent E j i : ℝ)|) _ n (fun _ => abs_nonneg _)
      (fun j hj => by rw [ent_of_le_row E j i hj]; simp)

theorem dd_sound (E : List (List Int)) (h : ddCheck E = true) (x : List ℝ)
    (hx : x.length ≤ E.length) : 0 ≤ qf E x := by
  rw [qf_sum]
  apply dd_nonneg
  intro i hi
  have h1 := rcOK_spec 4 _ _ _ h i (by rw [length_diagOf]; omega)
  rw [gd_diagOf, Nat.zero_add] at h1
  have h2 := rowcol_bound E x.length i
  have h3 : ((gd 0 (rowAbs E) i + gd 0 (colAbs E) i : Int) : ℝ) ≤ ((4 * ent E i i : Int) : ℝ) := by
    exact_mod_cast h1
  push_cast at h2 h3
  linarith

theorem wdot_eq : ∀ (D : List Nat) (a b : List Int),
    wdot D a b = ∑ k ∈ range D.length, ((gd 0 D k : Nat) : Int) * gd 0 a k * gd 0 b k
  | [], a, b => by simp [wdot]
  | d :: D, [], b => by simp [wdot]
  | d :: D, a :: as, [] => by simp [wdot]
  | d :: D, a :: as, b :: bs => by
      rw [wdot, wdot_eq D as bs, List.length_cons, sum_range_succ']
      simp only [gd_cons_succ, gd_cons_zero]; ring

theorem wdot_nil_left (D : List Nat) (b : List Int) : wdot D [] b = 0 := by
  cases D <;> rfl

theorem wdot_nil_right (D : List Nat) (a : List Int) : wdot D a [] = 0 := by
  cases D <;> cases a <;> rfl

theorem gd_erow (s : Int) (D : List Nat) (ki : List Int) : ∀ (mi : List Int)
    (K : List (List Int)) (j : Nat), gd 0 (erow s D ki mi K) j = s * gd 0 mi j - wdot D ki (gd [] K j)
  | [], K, j => by
      rw [erow, gd_map _ [] 0 (by simp [wdot_nil_right])]; simp
  | m :: ms, [], j => by
      rw [erow, gd_map _ 0 0 (by simp)]; simp [wdot_nil_right]
  | m :: ms, kj :: K, 0 => by simp [erow]
  | m :: ms, kj :: K, j + 1 => by simp [erow, gd_erow s D ki ms K j]

theorem ent_emat (s : Int) (D : List Nat) (K : List (List Int)) : ∀ (M K' : List (List Int))
    (i j : Nat), ent (emat s D K M K') i j = s * ent M i j - wdot D (gd [] K' i) (gd [] K j)
  | [], K', i, j => by
      unfold ent
      rw [emat, gd_map_comp _ (fun row => gd 0 row j) [] [] (by simp [gd_erow, wdot_nil_left])]
      simp [gd_erow]
  | mi :: M, [], i, j => by
      unfold ent
      rw [emat, gd_map_comp _ (fun row => gd 0 row j) [] [] (by simp [gd_erow, wdot_nil_left])]
      simp [gd_erow, wdot_nil_left]
  | mi :: M, ki :: K', 0, j => by simp [emat, ent, gd_erow]
  | mi :: M, ki :: K', i + 1, j => by
      simpa [emat, ent] using ent_emat s D K M K' i j

theorem length_emat (s : Int) (D : List Nat) (K : List (List Int)) : ∀ (M K' : List (List Int)),
    M.length ≤ (emat s D K M K').length
  | [], _ => Nat.zero_le _
  | mi :: M, [] => by simp [emat]
  | mi :: M, ki :: K' => by simp [emat, length_emat s D K M K']

/-- `qf (s•M − K diag(D) Kᵀ) x = s qf M x − ∑ₖ Dₖ (∑ᵢ Kᵢₖ xᵢ)²` -/
theorem qf_emat (s : Int) (D : List Nat) (K M : List (List Int)) (x : List ℝ) :
    qf (emat s D K M K) x = (s : ℝ) * qf M x - ∑ k ∈ range D.length, ((gd 0 D k : Nat) : ℝ) *
      (∑ i ∈ range x.length, (ent K i k : ℝ) * gd 0 x i) ^ 2 := by
  rw [qf_sum, qf_sum, mul_sum]
  simp only [ent_emat, wdot_eq, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast]
  have hk : ∀ k ∈ range D.length, ((gd 0 D k : Nat) : ℝ) *
      (∑ i ∈ range x.length, (ent K i k : ℝ) * gd 0 x i) ^ 2 =
      ∑ i ∈ range x.length, ∑ j ∈ range x.length, ((gd 0 D k : Nat) : ℝ) *
        ((gd 0 (gd [] K i) k : Int) : ℝ) * ((gd 0 (gd [] K j) k : Int) : ℝ) * gd 0 x i *
          gd 0 x j := by
    intro k _
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [mul_sum]
    refine sum_congr rfl (fun j _ => ?_)
    simp only [ent]; ring
  rw [sum_congr rfl hk, sum_comm (s := range D.length)]
  rw [← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [sum_comm (s := range D.length), mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl (fun j _ => ?_)
  rw [sub_mul, sub_mul, sum_mul, sum_mul]
  congr 1
  ring

/-- **Soundness of `psdCheck`.** -/
theorem psd_sound (M : List (List Int)) (s : Nat) (K : List (List Int)) (D : List Nat)
    (h : psdCheck M s K D = true) (x : List ℝ) (hx : x.length ≤ M.length) : 0 ≤ qf M x := by
  simp only [psdCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have hE := dd_sound _ h.2 x (hx.trans (length_emat _ D K M K))
  rw [qf_emat] at hE
  have hG : 0 ≤ ∑ k ∈ range D.length, ((gd 0 D k : Nat) : ℝ) *
      (∑ i ∈ range x.length, (ent K i k : ℝ) * gd 0 x i) ^ 2 :=
    sum_nonneg (fun k _ => by positivity)
  have hs : (0 : ℝ) < ((s : Int) : ℝ) := by exact_mod_cast h.1
  by_contra hneg
  replace hneg := lt_of_not_ge hneg
  have : ((s : Int) : ℝ) * qf M x < 0 := mul_neg_of_pos_of_neg hs hneg
  linarith

/-! ### interval / perturbation lemma -/

def unitRow : Nat → Int → List Int
  | 0, v => [v]
  | k + 1, v => 0 :: unitRow k v

/-- `diag(r)` starting at column `k` -/
def diagMat (k : Nat) : List Nat → List (List Int)
  | [] => []
  | v :: r => unitRow k (v : Int) :: diagMat (k + 1) r

/-- `A + σ B − diag r` -/
def shiftComb (σ : Int) (A B : List (List Int)) (r : List Nat) : List (List Int) :=
  madd (madd A (msmul σ B)) (msmul (-1) (diagMat 0 r))

def natToInt : List Nat → List Int
  | [] => []
  | v :: r => (v : Int) :: natToInt r

/-- `rowsum_i |C| + colsum_i |C| ≤ 2 rᵢ` for all `i < r.length` -/
def bndCheck (C : List (List Int)) (r : List Nat) : Bool :=
  rcOK 2 (natToInt r) (rowAbs C) (colAbs C)

theorem gd_natToInt : ∀ (r : List Nat) (i : Nat), gd 0 (natToInt r) i = ((gd 0 r i : Nat) : Int)
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: r, i + 1 => gd_natToInt r i

theorem length_natToInt : ∀ (r : List Nat), (natToInt r).length = r.length
  | [] => rfl
  | _ :: r => by simp [natToInt, length_natToInt r]

theorem gd_unitRow : ∀ (k : Nat) (v : Int) (j : Nat), gd 0 (unitRow k v) j = if j = k then v else 0
  | 0, v, 0 => rfl
  | 0, v, j + 1 => by simp [unitRow]
  | k + 1, v, 0 => by simp [unitRow]
  | k + 1, v, j + 1 => by simp [unitRow, gd_unitRow k v j]

theorem ent_diagMat : ∀ (r : List Nat) (k i j : Nat),
    ent (diagMat k r) i j = if j = k + i then ((gd 0 r i : Nat) : Int) else 0
  | [], k, i, j => by simp [diagMat, ent]
  | v :: r, k, 0, j => by simp [diagMat, ent, gd_unitRow]
  | v :: r, k, i + 1, j => by
      have := ent_diagMat r (k + 1) i j
      simp only [ent, diagMat, gd_cons_succ] at this ⊢
      rw [this]; congr 1; simp only [eq_iff_iff]; omega

theorem length_diagMat : ∀ (r : List Nat) (k : Nat), (diagMat k r).length = r.length
  | [], _ => rfl
  | _ :: r, k => by simp [diagMat, length_diagMat r (k + 1)]

theorem length_shiftComb (σ : Int) (A B : List (List Int)) (r : List Nat) :
    r.length ≤ (shiftComb σ A B r).length := by
  simp [shiftComb, length_madd, msmul, length_diagMat]

theorem ent_shiftComb (σ : Int) (A B : List (List Int)) (r : List Nat) (i j : Nat) :
    ent (shiftComb σ A B r) i j =
      ent A i j + σ * ent B i j - if j = i then ((gd 0 r i : Nat) : Int) else 0 := by
  simp only [shiftComb, ent_madd, ent_msmul, ent_diagMat, Nat.zero_add]
  split_ifs <;> ring

theorem qf_shiftComb (σ : Int) (A B : List (List Int)) (r : List Nat) (x : List ℝ) :
    qf (shiftComb σ A B r) x = qf A x + (σ : ℝ) * qf B x -
      ∑ i ∈ range x.length, ((gd 0 r i : Nat) : ℝ) * gd 0 x i ^ 2 := by
  rw [qf_sum, qf_sum, qf_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mul_sum, ← sum_add_distrib]
  have : ∀ j ∈ range x.length, (ent (shiftComb σ A B r) i j : ℝ) * gd 0 x i * gd 0 x j =
      ((ent A i j : ℝ) * gd 0 x i * gd 0 x j + (σ : ℝ) * ((ent B i j : ℝ) * gd 0 x i * gd 0 x j))
        - (if j = i then ((gd 0 r i : Nat) : ℝ) * gd 0 x i ^ 2 else 0) := by
    intro j _
    rw [ent_shiftComb]
    split_ifs with hji
    · subst hji; push_cast; ring
    · push_cast; ring
  rw [sum_congr rfl this, sum_sub_distrib, sum_ite_eq' (range x.length) i, if_pos hi]

theorem qfR_lower (C : List (List Int)) (r : List Nat) (hC : bndCheck C r = true)
    (R : List (List ℝ)) (x : List ℝ) (hx : x.length ≤ r.length)
    (hR : ∀ i < x.length, ∀ j < x.length, |entR R i j| ≤ (ent C i j : ℝ)) :
    -∑ i ∈ range x.length, ((gd 0 r i : Nat) : ℝ) * gd 0 x i ^ 2 ≤ qfR R x := by
  rw [qfR_sum]
  apply pert_lower x.length (entR R) (fun i j => (ent C i j : ℝ)) _ _ hR
  intro i hi
  have h1 := rcOK_spec 2 _ _ _ hC i (by rw [length_natToInt]; omega)
  rw [gd_natToInt] at h1
  have h2 := rowcol_bound C x.length i
  have h3 : ((gd 0 (rowAbs C) i + gd 0 (colAbs C) i : Int) : ℝ) ≤
      ((2 * ((gd 0 r i : Nat) : Int) : Int) : ℝ) := by exact_mod_cast h1
  push_cast at h2 h3
  have h4 : ∑ j ∈ range x.length, (ent C i j : ℝ) + ∑ j ∈ range x.length, (ent C j i : ℝ) ≤
      ∑ j ∈ range x.length, |(ent C i j : ℝ)| + ∑ j ∈ range x.length, |(ent C j i : ℝ)| := by
    gcongr <;> exact le_abs_self _
  linarith

/-- **Interval lemma.** If `A + B − diag r` and `A − B − diag r` have PSD certificates and the
    real perturbation `R` is bounded entrywise by `C` with `rowsum|C| + colsum|C| ≤ 2r`, then
    `qf A x + u qf B x + qfR R x ≥ 0` for every `u ∈ [-1,1]`. -/
theorem interval_psd (A B C : List (List Int)) (r : List Nat)
    (s₁ s₂ : Nat) (K₁ K₂ : List (List Int)) (D₁ D₂ : List Nat)
    (h₁ : psdCheck (shiftComb 1 A B r) s₁ K₁ D₁ = true)
    (h₂ : psdCheck (shiftComb (-1) A B r) s₂ K₂ D₂ = true)
    (hC : bndCheck C r = true)
    (u : ℝ) (hu₁ : -1 ≤ u) (hu₂ : u ≤ 1)
    (R : List (List ℝ)) (x : List ℝ) (hx : x.length ≤ r.length)
    (hR : ∀ i < x.length, ∀ j < x.length, |entR R i j| ≤ (ent C i j : ℝ)) :
    0 ≤ qf A x + u * qf B x + qfR R x := by
  have p₁ := psd_sound _ _ _ _ h₁ x (hx.trans (length_shiftComb _ _ _ _))
  have p₂ := psd_sound _ _ _ _ h₂ x (hx.trans (length_shiftComb _ _ _ _))
  rw [qf_shiftComb] at p₁ p₂
  have p₃ := qfR_lower C r hC R x hx hR
  push_cast at p₁ p₂
  set S := ∑ i ∈ range x.length, ((gd 0 r i : Nat) : ℝ) * gd 0 x i ^ 2
  have hp : 0 ≤ (1 + u) / 2 := by linarith
  have hm : 0 ≤ (1 - u) / 2 := by linarith
  nlinarith [mul_nonneg hp p₁, mul_nonneg hm p₂]

end NHPoly
