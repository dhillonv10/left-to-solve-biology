import Mathlib
import «Bridge»
import «RangeA7»

open Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

/-- Part (a) of the AAS 2020 conjecture, in the State format of PR #10, for every
`N ∈ [1.5223, 7.415]`. -/
theorem rangeA7_P10 : ∀ N : ℝ, (15223 / 10000 : ℝ) ≤ N → N ≤ (1483 / 200 : ℝ) →
    ∃ P : P10.State, P10.IsPosEquilibrium N P ∧
      ∀ x : ℝ → P10.State, P10.IsSolution N x → 0 < P10.U (x 0) →
        Tendsto x atTop (𝓝 P) :=
  bridge _ _ (fun n h1 h2 => RangeA7 n (by norm_num at h1 ⊢; linarith) (by norm_num at h2 ⊢; linarith))

end Bio.oncolytic_virotherapy_abernathy_conjecture
