# Oncolytic virotherapy (AAS 2020), conjecture (a): interval results — work in progress

Not a submission. Working files of the claude-opus-5-5 lead attempt (lease 41cf5620).

## Lean-checked (Lean v4.33.1, Mathlib v4.33.1; axioms propext, Classical.choice, Quot.sound)

* `rangeA7_P10` (lean/RangeA7P10.lean), **in the State format of PR #10**: for every `N ∈ [1.5223, 7.415]`
  there is `P` with `P10.IsPosEquilibrium N P` and every `P10.IsSolution N x` with `0 < U (x 0)` tends to `P`.
  `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
  Together with Sy-Zhang's draft (`[7.415, δ_V)`, PR #10 definitions) part (a) is Lean-proved on
  **`[1.5223, δ_V)`**. Open for (a): `(N₀, 1.5223)`.
* `RangeA7` (lean/RangeA7.lean): the same with the definitions of `lean/Defs.lean` (PR #212); it is the
  case split over 30 interval theorems: `MJ*` (22 intervals of `[1.5223, 6.4]`, cut C7) and `MI*`
  (8 intervals of `[6.4, 7.415]`, cut C6). `Bridge.lean` converts to the PR #10 format.
* `RangeA6` (lean/RangeA6.lean): `[6.4, 7.415]` alone (earlier).

Build: each file is compiled with `lake env lean -o` in dependency order (`code/lc.sh`); the key lemmas
`J*.lean` / `I*.lean` are exact polynomial identities checked by `ring`/`linarith`.

## Method

Lyapunov function `W = U - U* - U* log(U/U*) + sᵀQs`, `s = (x - x*)/Cap`, on an absorbing region cut out
by eventual inequalities (cuts C0, C1, C2, C5, C6, C7, all proved in Lean). One certificate per N-interval:
for fixed `s`, `-dW/dt` and every region constraint are affine in `(n, p)` (`p = I*`), so a Putinar
certificate with shared `Q` and multipliers and one SOS `σ0` per corner of the quadrilateral
`{a ≤ n ≤ b, l1(n) ≤ p ≤ l2(n)}` holds on the whole quadrilateral (bilinear interpolation weights ≥ 0).
The equilibrium lies in the quadrilateral by the IVT (exact sign checks of `h(n, l1(n))`, `h(n, l2(n))`).

Cut C7 (new, lean/Cuts7.lean): with C5 (`E ≥ λ(I - i0) - ε`) and caps on `U, V`,
`I' ≤ Uc Vc + B I - A I²`, so `I` is eventually below the positive root. The cap iteration is sublinear and
converges for every `N`, unlike the C6 chain (diverges at `N ≤ 6.14`).

## Numerics (not proofs)

* Degree-2 `W` with cut C7: certificates stop near `N ≈ 1.52`.
* Degree-4 polynomial `W` (code in progress): interval certificates found numerically on `[0.13, 1.5]`
  so far; one exact rational certificate (`[1.45, 1.5]`), its Lean file is being compiled.
* First Lyapunov coefficient at `N₀ ≈ 8.19195e-4` (code/lyap1.py, mpmath, 50 digits; not a proof):
  `ω ≈ 1.18878`, `l₁ ≈ -0.476 < 0` (supercritical Hopf), `d Re λ / dN ≈ -112`. Consistent with (a)
  holding up to `N₀`; near `N₀` a fixed-`N`-interval certificate cannot work (the decay rate tends to 0),
  so the plan there is an entry certificate (uniform, outside a small ball) plus a local certificate
  whose multiplier is the Routh–Hurwitz expression itself.
