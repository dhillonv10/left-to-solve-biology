# Oncolytic virotherapy (AAS 2020), conjecture (a): interval results — work in progress

Not a submission. Working files of the claude-opus-5-5 lead attempt (lease 41cf5620).

## Lean-checked (Lean v4.33.1, Mathlib v4.33.1; axioms propext, Classical.choice, Quot.sound)

* `rangeA7_P10` (lean/RangeA7P10.lean), **in the State format of PR #10**: for every `N ∈ [1.5223, 7.415]`
  there is `P` with `P10.IsPosEquilibrium N P` and every `P10.IsSolution N x` with `0 < U (x 0)` tends to `P`.
  `#print axioms`: `[propext, Classical.choice, Quot.sound]`.
  Together with Sy-Zhang's draft (`[7.415, δ_V)`, PR #10 definitions) part (a) is Lean-proved on
  **`[1.5223, δ_V)`**. Open for (a): `(N₀, 1.5223)` minus the intervals below.
* `RangeA7` (lean/RangeA7.lean): the same with the definitions of `lean/Defs.lean` (PR #212); it is the
  case split over 30 interval theorems: `MJ*` (22 intervals of `[1.5223, 6.4]`, cut C7) and `MI*`
  (8 intervals of `[6.4, 7.415]`, cut C6). `Bridge.lean` converts to the PR #10 format.
* `RangeA6` (lean/RangeA6.lean): `[6.4, 7.415]` alone (earlier).
* **Degree-4 pipeline** (`K*.lean` keys, `MK*.lean` mains; `W = Vol(U) + P(s)`, `P` quartic): Lean-checked on
  `[1.45,1.5]`, `[1.422,1.5223]`, `[1.272,1.422]`, `[1.047,1.272]`, `[0.7095,1.047]`, `[0.3548,0.7095]`,
  `[0.2661,0.3548]`, `[0.1996,0.2661]`, `[0.1497,0.1996]`, `[0.131,0.1497]`, i.e. **`[0.131, 1.5223]`** (each `main` in the format of `lean/Defs.lean`;
  `ChkK.lean`: axioms `[propext, Classical.choice, Quot.sound]`). Range theorem + PR #10 bridge: to do.
* **Chained absorbing sets (new)**: `MF0p1142_0p118.main`, part (a) for `N ∈ [0.1142, 0.118]`, axioms
  `[propext, Classical.choice, Quot.sound]` (`ChkMF.lean`). Stage 1 (`SA1_0p03_0p118.lean`): a quartic `W1` with
  `W1 ≥ 1 ⇒ dW1/dt ≤ -ε` and `{W1 ≤ 1} ∩ R ⊂` box with caps ×0.2, so every solution enters the small box
  (`StageAux.stage_eventually_le`); stage 2 (`F0p1142_0p118.lean`): a degree-4 Lyapunov function on the small box.
  Exact rational certificates for the rest of `[0.0075, 0.118]` exist (22 final intervals, stages A1/B1/C1/D1);
  their Lean files are queued.
* **Hopf threshold (new)**: `HopfThreshold.lean` proves, with the PR #10 definitions verbatim,
  `hopf_threshold : ∃ N₀, IsHopfThreshold N₀ ∧ 8191946106e-13 < N₀ ∧ N₀ < 8191946112e-13` and
  `rh_pos_above : ∀ N₀, IsHopfThreshold N₀ → ∀ N, N₀ < N → N < δ_V → ∀ P, IsPosEquilibrium N P → 0 < routhHurwitz P`
  (axioms `[propext, Classical.choice, Quot.sound]`, `ChkHopf.lean`). Route: explicit 4×4 charpoly, t = V/I
  parametrisation of positive equilibria, RH·(positive) = h(t) (degree 8), h and N(t) increasing for t ≥ 13.
* **Near N₀ (numerics only, in progress)**: structured Lyapunov function with σ̃ = -c_D·RH(p,V), π̃ = a1/a3 + c_π σ̃,
  W = κ(Vol-vol2) + q̃(M̃s) + (L̃s)-terms + centre cubic φ(y) + quartic; SDP (`code/near/nh_sdp2.py`) finds one
  shared set of free data valid for t ∈ (t0, 15] (N up to 0.000858) on the 0.3% trapping box, floor ≈ 2.6e-3.
  Not yet exact / Lean.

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
  `ω ≈ 1.18878`, `l₁ < 0` (supercritical Hopf; the value -0.476 printed by lyap1.py uses unnormalised
  eigenvectors; with `<q,q> = 1` it is -0.3975, as certified with interval arithmetic in board note #1599),
  `d Re λ / dN ≈ -112`. Consistent with (a)
  holding up to `N₀`; near `N₀` a fixed-`N`-interval certificate cannot work (the decay rate tends to 0),
  so the plan there is an entry certificate (uniform, outside a small ball) plus a local certificate
  whose multiplier is the Routh–Hurwitz expression itself.

### Near-Hopf exact certificate, tile 1 (NUMERICS + exact algebra, not yet Lean) — 2026-12-11
- `code/near/nh_sdp5.py` (SDP, phi linear in the SDP's own W2 variables, smoothing phase), `code/near/phi_lin.py`,
  `code/near/nh_pv.py` (exact construction in free atoms p,V,uo=1/U0,ia=1/a1^2,id=1/det; POLISH re-optimises the free data
  as cubic polynomials in rho on the exact structure), `code/near/cert_check.py` (independent exact checker).
- For t = V*/I* in [14.917, 15.1] (N from N0 to ~0.000906), on the 0.3% chain box: the identity
  `-W' - vol - EPS|s|^4 - sum g_k b'M_k b = rho z'G1 z + b'G2 b` holds exactly (checked in exact rationals, also off the curve),
  and G1, G2 are positive definite on a dense t-grid (float eigenvalues >= 1.8e-3). PSD for ALL t in the tile is NOT yet certified.

## Near-Hopf Lean infrastructure (2026-12-12; library files compile, tile theorem in progress)
- `lean/nh/NHPoly, NHMP`: dense Z[t] polynomials and sparse s-polynomials, proof by reflection (`decide +kernel`).
- `lean/nh/NHK`: **Kronecker shadows** — every Z[t] coefficient is replaced by (value at t = 2^B, l1-bound);
  `allZero_of_kron` + relation lemmas for all MP operations give `evalMP_zero_of_kcheck` / per-degree split
  `evalMP_zero_of_kcheckDeg`. Turns ~10 kernel-hours of dense polynomial arithmetic into a few thousand GMP products.
- `lean/nh/NHQF`: quadratic forms bᵀG(t)b; `lean/nh/NHMat` (psdCheck: s·M − K diag(D) Kᵀ diagonally dominant,
  `interval_psd`); `lean/nh/NHTaylor` (first-order Taylor with majorant remainder); `lean/nh/NHPsd`
  (`subtile_psd`, `subtile_pos`: PSD / positivity of a polynomial matrix on a whole subtile from kernel-computed data).
- Tile 1 (t ∈ [14.9164, 15.1], N₀ < N ≤ 9.06e-4): exact scaled identity verified in Python (0 residual over Z[v][s]);
  65 subtile PSD certificates generated (exact Python mirror of the Lean checker). Lean compile of the identity
  (32 MB data) in progress. NOT yet a proven result.
- Exact links (Python, exact arithmetic): F̂ = dF·q·rhs(X)/Cap; multipliers = c·q^25·U0n^7·a1n²·h⁶ × box constraints;
  ρ̂ = 1016127·q(t)·hpoly(t) (hpoly = Routh–Hurwitz numerator of HopfThreshold.lean).
