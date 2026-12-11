import Mathlib
import «Defs»
import «MI6p4_6p45»
import «MI6p45_6p5»
import «MI6p5_6p575»
import «MI6p575_6p65»
import «MI6p65_6p8»
import «MI6p8_7»
import «MI7_7p2»
import «MI7p2_7p415»

open Filter Topology

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

/-- Conjecture (a) of AAS 2020 for every `n` in `[6.4, 7.415]`. -/
theorem RangeA6 (n : ℝ) (h1 : ((32:ℝ)/5) ≤ n) (h2 : n ≤ ((1483:ℝ)/200)) :
    ∃ Us Is Es Vs : ℝ, IsPosEquilibrium n Us Is Es Vs ∧
      ∀ U I E V : ℝ → ℝ, IsSolution n U I E V →
        0 < U 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ V 0 →
        Tendsto U atTop (𝓝 Us) ∧ Tendsto I atTop (𝓝 Is) ∧
        Tendsto E atTop (𝓝 Es) ∧ Tendsto V atTop (𝓝 Vs) := by
  rcases le_or_gt n ((129:ℝ)/20) with hb | hl
  · exact MI6p4_6p45.main n (by linarith) hb
  · have hl' : ((129:ℝ)/20) ≤ n := hl.le
    rcases le_or_gt n ((13:ℝ)/2) with hb | hl
    · exact MI6p45_6p5.main n (by linarith) hb
    · have hl' : ((13:ℝ)/2) ≤ n := hl.le
      rcases le_or_gt n ((263:ℝ)/40) with hb | hl
      · exact MI6p5_6p575.main n (by linarith) hb
      · have hl' : ((263:ℝ)/40) ≤ n := hl.le
        rcases le_or_gt n ((133:ℝ)/20) with hb | hl
        · exact MI6p575_6p65.main n (by linarith) hb
        · have hl' : ((133:ℝ)/20) ≤ n := hl.le
          rcases le_or_gt n ((34:ℝ)/5) with hb | hl
          · exact MI6p65_6p8.main n (by linarith) hb
          · have hl' : ((34:ℝ)/5) ≤ n := hl.le
            rcases le_or_gt n (7:ℝ) with hb | hl
            · exact MI6p8_7.main n (by linarith) hb
            · have hl' : (7:ℝ) ≤ n := hl.le
              rcases le_or_gt n ((36:ℝ)/5) with hb | hl
              · exact MI7_7p2.main n (by linarith) hb
              · have hl' : ((36:ℝ)/5) ≤ n := hl.le
                exact MI7p2_7p415.main n (by linarith) h2

end Bio.oncolytic_virotherapy_abernathy_conjecture
