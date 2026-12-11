import Mathlib

/-!
# Abernathy–Abernathy–Stevens (2020) oncolytic virotherapy model: conjecture (a) at one explicit N

System (nondimensional), on the closed positive orthant:
  U' = U (1 - I - U) - U V - U E
  I' = U V - γ I E - δ_I I
  E' = c I - δ_E E
  V' = N + α δ_I I - δ_V V
with the Kim et al. parameter values used by AAS 2020 (exact decimals, hence exact rationals).

Partial target of the problem: conjecture (a) at one explicit rational `N` with `N₀ < N < δ_V`
(`N₀ ≈ 8.19e-4`): every solution with nonnegative data and `U(0) > 0` converges to the positive
equilibrium. Here `N = 7`. A solution is any quadruple of functions on `[0, ∞)` that is differentiable
there (one-sided at 0) and satisfies the equations; no existence theorem is assumed or needed.
-/

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

open Filter Topology Set

noncomputable section

def γ : ℝ := 1
def δI : ℝ := 3.22581
def c : ℝ := 13579.6
def δE : ℝ := 1.12903
def α : ℝ := 30.1451
def δV : ℝ := 7.41935

/-- The infusion rate studied here. `N₀ ≈ 8.19e-4 < 7 < δV ≈ 7.42`. -/
def N : ℝ := 7

/-- `(U, I, E, V)` is a positive equilibrium of the system with infusion rate `n`. -/
def IsPosEquilibrium (n U I E V : ℝ) : Prop :=
  0 < U ∧ 0 < I ∧ 0 < E ∧ 0 < V ∧
  U * (1 - I - U) - U * V - U * E = 0 ∧
  U * V - γ * I * E - δI * I = 0 ∧
  c * I - δE * E = 0 ∧
  n + α * δI * I - δV * V = 0

/-- `(U, I, E, V)` solves the system with infusion rate `n` on `[0, ∞)`. -/
def IsSolution (n : ℝ) (U I E V : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    HasDerivWithinAt U (U t * (1 - I t - U t) - U t * V t - U t * E t) (Ici 0) t ∧
    HasDerivWithinAt I (U t * V t - γ * I t * E t - δI * I t) (Ici 0) t ∧
    HasDerivWithinAt E (c * I t - δE * E t) (Ici 0) t ∧
    HasDerivWithinAt V (n + α * δI * I t - δV * V t) (Ici 0) t

end

end Bio.oncolytic_virotherapy_abernathy_conjecture
