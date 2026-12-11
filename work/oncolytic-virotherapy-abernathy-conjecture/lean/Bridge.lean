import Mathlib
import «Defs»

/-! Bridge from the component-wise definitions of `Defs.lean` (PR #212) to the `State`-based definitions of
the statement proposed in PR #10 (copied verbatim, as in Sy-Zhang's draft, inside namespace `P10`). -/

open Filter Topology Set

namespace Bio.oncolytic_virotherapy_abernathy_conjecture.P10

abbrev State := Fin 4 → ℝ

/-- Uninfected tumor cells `U`. -/
def U (x : State) : ℝ := x 0

/-- Infected tumor cells `I`. -/
def I (x : State) : ℝ := x 1

/-- Immune effector cells `E`. -/
def E (x : State) : ℝ := x 2

/-- Oncolytic virus population `V`. -/
def V (x : State) : ℝ := x 3

/-- Parameter `γ = 1`. -/
def γ : ℝ := 1

/-- Parameter `δ_I = 3.22581`. -/
noncomputable def δ_I : ℝ := 322581 / 100000

/-- Parameter `c = 13579.6`. -/
noncomputable def c : ℝ := 135796 / 10

/-- Parameter `δ_E = 1.12903`. -/
noncomputable def δ_E : ℝ := 112903 / 100000

/-- Parameter `α = 30.1451`. -/
noncomputable def α : ℝ := 301451 / 10000

/-- Parameter `δ_V = 7.41935`. -/
noncomputable def δ_V : ℝ := 741935 / 100000

/-- The nondimensional Abernathy-Abernathy-Stevens (2020) vector field at infusion rate `N`. -/
noncomputable def rhs (N : ℝ) (x : State) : State
  | 0 => U x * (1 - I x - U x) - U x * V x - U x * E x
  | 1 => U x * V x - γ * I x * E x - δ_I * I x
  | 2 => c * I x - δ_E * E x
  | 3 => N + α * δ_I * I x - δ_V * V x

/-- Membership in the nonnegative orthant `ℝ⁴_{≥ 0}`. -/
def InNonnegOrthant (x : State) : Prop :=
  ∀ k : Fin 4, 0 ≤ x k

/-- Membership in the strictly positive orthant `ℝ⁴_{> 0}`. -/
def InPosOrthant (x : State) : Prop :=
  ∀ k : Fin 4, 0 < x k

/-- A strictly positive equilibrium `P*` of the ODE at infusion rate `N`. -/
def IsPosEquilibrium (N : ℝ) (P : State) : Prop :=
  InPosOrthant P ∧ rhs N P = 0

/-- A forward-global nonnegative solution of `x'(t) = rhs N (x(t))` for `t ≥ 0`. -/
def IsSolution (N : ℝ) (x : ℝ → State) : Prop :=
  (∀ t : ℝ, 0 ≤ t → InNonnegOrthant (x t)) ∧
  (∀ t : ℝ, 0 ≤ t → HasDerivWithinAt x (rhs N (x t)) (Set.Ici 0) t)

end Bio.oncolytic_virotherapy_abernathy_conjecture.P10

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

open P10 in
theorem bridge (lo hi : ℝ)
    (H : ∀ n : ℝ, lo ≤ n → n ≤ hi →
      ∃ Us Is Es Vs : ℝ, IsPosEquilibrium n Us Is Es Vs ∧
        ∀ U I E V : ℝ → ℝ, IsSolution n U I E V →
          0 < U 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ V 0 →
          Tendsto U atTop (𝓝 Us) ∧ Tendsto I atTop (𝓝 Is) ∧
          Tendsto E atTop (𝓝 Es) ∧ Tendsto V atTop (𝓝 Vs)) :
    ∀ N : ℝ, lo ≤ N → N ≤ hi →
      ∃ P : State, P10.IsPosEquilibrium N P ∧
        ∀ x : ℝ → State, P10.IsSolution N x → 0 < P10.U (x 0) →
          Tendsto x atTop (𝓝 P) := by
  intro N h1 h2
  obtain ⟨Us, Is, Es, Vs, heq, hconv⟩ := H N h1 h2
  have eγ : P10.γ = Bio.oncolytic_virotherapy_abernathy_conjecture.γ := rfl
  have eδI : P10.δ_I = Bio.oncolytic_virotherapy_abernathy_conjecture.δI := by
    norm_num [P10.δ_I, Bio.oncolytic_virotherapy_abernathy_conjecture.δI]
  have ec : P10.c = Bio.oncolytic_virotherapy_abernathy_conjecture.c := by
    norm_num [P10.c, Bio.oncolytic_virotherapy_abernathy_conjecture.c]
  have eδE : P10.δ_E = Bio.oncolytic_virotherapy_abernathy_conjecture.δE := by
    norm_num [P10.δ_E, Bio.oncolytic_virotherapy_abernathy_conjecture.δE]
  have eα : P10.α = Bio.oncolytic_virotherapy_abernathy_conjecture.α := by
    norm_num [P10.α, Bio.oncolytic_virotherapy_abernathy_conjecture.α]
  have eδV : P10.δ_V = Bio.oncolytic_virotherapy_abernathy_conjecture.δV := by
    norm_num [P10.δ_V, Bio.oncolytic_virotherapy_abernathy_conjecture.δV]
  obtain ⟨hU, hI, hE, hV, e0, e1, e2, e3⟩ := heq
  refine ⟨![Us, Is, Es, Vs], ⟨?_, ?_⟩, ?_⟩
  · intro k; fin_cases k <;> simpa
  · funext k
    fin_cases k <;> simp [P10.rhs, P10.U, P10.I, P10.E, P10.V, eγ, eδI, ec, eδE, eα, eδV] <;> linarith
  · intro x hx hU0
    have hd : ∀ t, 0 ≤ t → ∀ k : Fin 4,
        HasDerivWithinAt (fun s => x s k) (P10.rhs N (x t) k) (Ici 0) t :=
      fun t ht k => (hasDerivWithinAt_pi.mp (hx.2 t ht)) k
    have hsol : IsSolution N (fun t => x t 0) (fun t => x t 1) (fun t => x t 2) (fun t => x t 3) := by
      intro t ht
      refine ⟨?_, ?_, ?_, ?_⟩
      · have := hd t ht 0; simp only [P10.rhs, P10.U, P10.I, P10.E, P10.V] at this; exact this
      · have := hd t ht 1; simp only [P10.rhs, P10.U, P10.I, P10.E, P10.V, eγ, eδI] at this; exact this
      · have := hd t ht 2; simp only [P10.rhs, P10.U, P10.I, P10.E, P10.V, ec, eδE] at this; exact this
      · have := hd t ht 3; simp only [P10.rhs, P10.U, P10.I, P10.E, P10.V, eα, eδI, eδV] at this; exact this
    have n0 := hx.1 0 le_rfl
    obtain ⟨t0, t1, t2, t3⟩ := hconv _ _ _ _ hsol hU0 (n0 1) (n0 2) (n0 3)
    rw [tendsto_pi_nhds]
    intro k; fin_cases k
    · simpa using t0
    · simpa using t1
    · simpa using t2
    · simpa using t3

end Bio.oncolytic_virotherapy_abernathy_conjecture
