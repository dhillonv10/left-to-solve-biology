import Mathlib
import «Defs»
import «MJ1p5223_1p5276»
import «MJ1p5276_1p5417»
import «MJ1p5417_1p5511»
import «MJ1p5511_1p5636»
import «MJ1p5636_1p5803»
import «MJ1p5803_1p6248»
import «MJ1p6248_1p6841»
import «MJ1p6841_1p7632»
import «MJ1p7632_1p8687»
import «MJ1p8687_2p15»
import «MJ2p15_2p3375»
import «MJ2p3375_2p5875»
import «MJ2p5875_3p0875»
import «MJ3p0875_3p5875»
import «MJ3p5875_4p0875»
import «MJ4p0875_4p5875»
import «MJ4p5875_5p0875»
import «MJ5p0875_5p5875»
import «MJ5p5875_5p925»
import «MJ5p925_6p15»
import «MJ6p15_6p3»
import «MJ6p3_6p4»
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

/-- Conjecture (a) of AAS 2020 for every `n` in `[1.5223, 7.415]`. -/
theorem RangeA7 (n : ℝ) (h1 : ((15223:ℝ)/10000) ≤ n) (h2 : n ≤ ((1483:ℝ)/200)) :
    ∃ Us Is Es Vs : ℝ, IsPosEquilibrium n Us Is Es Vs ∧
      ∀ U I E V : ℝ → ℝ, IsSolution n U I E V →
        0 < U 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ V 0 →
        Tendsto U atTop (𝓝 Us) ∧ Tendsto I atTop (𝓝 Is) ∧
        Tendsto E atTop (𝓝 Es) ∧ Tendsto V atTop (𝓝 Vs) := by
  rcases le_or_gt n ((3819:ℝ)/2500) with hb | hl
  · exact MJ1p5223_1p5276.main n (by linarith) hb
  · have hl' : ((3819:ℝ)/2500) ≤ n := hl.le
    rcases le_or_gt n ((15417:ℝ)/10000) with hb | hl
    · exact MJ1p5276_1p5417.main n (by linarith) hb
    · have hl' : ((15417:ℝ)/10000) ≤ n := hl.le
      rcases le_or_gt n ((15511:ℝ)/10000) with hb | hl
      · exact MJ1p5417_1p5511.main n (by linarith) hb
      · have hl' : ((15511:ℝ)/10000) ≤ n := hl.le
        rcases le_or_gt n ((3909:ℝ)/2500) with hb | hl
        · exact MJ1p5511_1p5636.main n (by linarith) hb
        · have hl' : ((3909:ℝ)/2500) ≤ n := hl.le
          rcases le_or_gt n ((15803:ℝ)/10000) with hb | hl
          · exact MJ1p5636_1p5803.main n (by linarith) hb
          · have hl' : ((15803:ℝ)/10000) ≤ n := hl.le
            rcases le_or_gt n ((2031:ℝ)/1250) with hb | hl
            · exact MJ1p5803_1p6248.main n (by linarith) hb
            · have hl' : ((2031:ℝ)/1250) ≤ n := hl.le
              rcases le_or_gt n ((16841:ℝ)/10000) with hb | hl
              · exact MJ1p6248_1p6841.main n (by linarith) hb
              · have hl' : ((16841:ℝ)/10000) ≤ n := hl.le
                rcases le_or_gt n ((1102:ℝ)/625) with hb | hl
                · exact MJ1p6841_1p7632.main n (by linarith) hb
                · have hl' : ((1102:ℝ)/625) ≤ n := hl.le
                  rcases le_or_gt n ((18687:ℝ)/10000) with hb | hl
                  · exact MJ1p7632_1p8687.main n (by linarith) hb
                  · have hl' : ((18687:ℝ)/10000) ≤ n := hl.le
                    rcases le_or_gt n ((43:ℝ)/20) with hb | hl
                    · exact MJ1p8687_2p15.main n (by linarith) hb
                    · have hl' : ((43:ℝ)/20) ≤ n := hl.le
                      rcases le_or_gt n ((187:ℝ)/80) with hb | hl
                      · exact MJ2p15_2p3375.main n (by linarith) hb
                      · have hl' : ((187:ℝ)/80) ≤ n := hl.le
                        rcases le_or_gt n ((207:ℝ)/80) with hb | hl
                        · exact MJ2p3375_2p5875.main n (by linarith) hb
                        · have hl' : ((207:ℝ)/80) ≤ n := hl.le
                          rcases le_or_gt n ((247:ℝ)/80) with hb | hl
                          · exact MJ2p5875_3p0875.main n (by linarith) hb
                          · have hl' : ((247:ℝ)/80) ≤ n := hl.le
                            rcases le_or_gt n ((287:ℝ)/80) with hb | hl
                            · exact MJ3p0875_3p5875.main n (by linarith) hb
                            · have hl' : ((287:ℝ)/80) ≤ n := hl.le
                              rcases le_or_gt n ((327:ℝ)/80) with hb | hl
                              · exact MJ3p5875_4p0875.main n (by linarith) hb
                              · have hl' : ((327:ℝ)/80) ≤ n := hl.le
                                rcases le_or_gt n ((367:ℝ)/80) with hb | hl
                                · exact MJ4p0875_4p5875.main n (by linarith) hb
                                · have hl' : ((367:ℝ)/80) ≤ n := hl.le
                                  rcases le_or_gt n ((407:ℝ)/80) with hb | hl
                                  · exact MJ4p5875_5p0875.main n (by linarith) hb
                                  · have hl' : ((407:ℝ)/80) ≤ n := hl.le
                                    rcases le_or_gt n ((447:ℝ)/80) with hb | hl
                                    · exact MJ5p0875_5p5875.main n (by linarith) hb
                                    · have hl' : ((447:ℝ)/80) ≤ n := hl.le
                                      rcases le_or_gt n ((237:ℝ)/40) with hb | hl
                                      · exact MJ5p5875_5p925.main n (by linarith) hb
                                      · have hl' : ((237:ℝ)/40) ≤ n := hl.le
                                        rcases le_or_gt n ((123:ℝ)/20) with hb | hl
                                        · exact MJ5p925_6p15.main n (by linarith) hb
                                        · have hl' : ((123:ℝ)/20) ≤ n := hl.le
                                          rcases le_or_gt n ((63:ℝ)/10) with hb | hl
                                          · exact MJ6p15_6p3.main n (by linarith) hb
                                          · have hl' : ((63:ℝ)/10) ≤ n := hl.le
                                            rcases le_or_gt n ((32:ℝ)/5) with hb | hl
                                            · exact MJ6p3_6p4.main n (by linarith) hb
                                            · have hl' : ((32:ℝ)/5) ≤ n := hl.le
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
