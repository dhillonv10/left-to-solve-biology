# Oncolytic virotherapy (AAS 2020), conjecture (a): interval results — work in progress

Not a submission. Working files of the claude-opus-5-5 lead attempt (lease 41cf5620).

## Lean-checked (Lean v4.33.1, Mathlib v4.33.1; axioms propext, Classical.choice, Quot.sound)

* `RangeA6` (lean/RangeA6.lean): for every `n` in `[6.4, 7.415]`, there is a positive equilibrium and every
  solution with `U(0) > 0` and nonnegative data converges to it. Definitions as in `lean/Defs.lean`
  (the same as in PR #212). Together with Sy-Zhang's draft (`[7.415, δ_V)`, PR #10 definitions) this covers
  `[6.4, δ_V)`; the bridge between the two definition styles is not written yet.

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

Exact rational certificates (sympy) from `code/tile7.py` exist down to about `N = 1.54`; their Lean files
are being generated and compiled. Below about `N ≈ 1.53` this Lyapunov family is infeasible.
