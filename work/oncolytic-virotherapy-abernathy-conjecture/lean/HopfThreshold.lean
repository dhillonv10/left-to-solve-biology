import Mathlib

namespace Bio.oncolytic_virotherapy_abernathy_conjecture

/-- State vector `(U, I, E, V)` represented as `Fin 4 → ℝ`. -/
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

/-- The exact Jacobian matrix `D(rhs N)(P)` (independent of `N`). -/
noncomputable def jacobian (P : State) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - I P - 2 * U P - V P - E P, -U P,               -U P,       -U P;
     V P,                           -γ * E P - δ_I,     -γ * I P,    U P;
     0,                              c,                 -δ_E,        0;
     0,                              α * δ_I,            0,         -δ_V]

/-- Routh-Hurwitz Hopf expression `a_3 * a_2 * a_1 - (a_1^2 + a_3^2 * a_0)` for the monic
characteristic polynomial `det(λ I - J(P)) = λ^4 + a_3 λ^3 + a_2 λ^2 + a_1 λ + a_0`. -/
noncomputable def routhHurwitz (P : State) : ℝ :=
  let p := (jacobian P).charpoly
  let a₀ := p.coeff 0
  let a₁ := p.coeff 1
  let a₂ := p.coeff 2
  let a₃ := p.coeff 3
  a₃ * a₂ * a₁ - (a₁ ^ 2 + a₃ ^ 2 * a₀)

/-- `N₀ ∈ (0, δ_V)` is the smallest positive root of `a_3 a_2 a_1 = a_1^2 + a_3^2 a_0`
evaluated at the positive equilibrium `P*(N₀)`. -/
def IsHopfThreshold (N₀ : ℝ) : Prop :=
  0 < N₀ ∧ N₀ < δ_V ∧
  (∃ P : State, IsPosEquilibrium N₀ P ∧ routhHurwitz P = 0) ∧
  (∀ N' : ℝ, 0 < N' → N' < N₀ → ∀ P : State, IsPosEquilibrium N' P → routhHurwitz P ≠ 0)

/-! ## Explicit characteristic polynomial of a 4×4 matrix -/

namespace HopfAux

open Polynomial

def A0 (m : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  m 0 0*m 1 1*m 2 2*m 3 3 - m 0 0*m 1 1*m 2 3*m 3 2 - m 0 0*m 1 2*m 2 1*m 3 3 + m 0 0*m 1 2*m 2 3*m 3 1 + m 0 0*m 1 3*m 2 1*m 3 2 - m 0 0*m 1 3*m 2 2*m 3 1 - m 0 1*m 1 0*m 2 2*m 3 3 + m 0 1*m 1 0*m 2 3*m 3 2 + m 0 1*m 1 2*m 2 0*m 3 3 - m 0 1*m 1 2*m 2 3*m 3 0 - m 0 1*m 1 3*m 2 0*m 3 2 + m 0 1*m 1 3*m 2 2*m 3 0 + m 0 2*m 1 0*m 2 1*m 3 3 - m 0 2*m 1 0*m 2 3*m 3 1 - m 0 2*m 1 1*m 2 0*m 3 3 + m 0 2*m 1 1*m 2 3*m 3 0 + m 0 2*m 1 3*m 2 0*m 3 1 - m 0 2*m 1 3*m 2 1*m 3 0 - m 0 3*m 1 0*m 2 1*m 3 2 + m 0 3*m 1 0*m 2 2*m 3 1 + m 0 3*m 1 1*m 2 0*m 3 2 - m 0 3*m 1 1*m 2 2*m 3 0 - m 0 3*m 1 2*m 2 0*m 3 1 + m 0 3*m 1 2*m 2 1*m 3 0

def A1 (m : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -m 0 0*m 1 1*m 2 2 - m 0 0*m 1 1*m 3 3 + m 0 0*m 1 2*m 2 1 + m 0 0*m 1 3*m 3 1 - m 0 0*m 2 2*m 3 3 + m 0 0*m 2 3*m 3 2 + m 0 1*m 1 0*m 2 2 + m 0 1*m 1 0*m 3 3 - m 0 1*m 1 2*m 2 0 - m 0 1*m 1 3*m 3 0 - m 0 2*m 1 0*m 2 1 + m 0 2*m 1 1*m 2 0 + m 0 2*m 2 0*m 3 3 - m 0 2*m 2 3*m 3 0 - m 0 3*m 1 0*m 3 1 + m 0 3*m 1 1*m 3 0 - m 0 3*m 2 0*m 3 2 + m 0 3*m 2 2*m 3 0 - m 1 1*m 2 2*m 3 3 + m 1 1*m 2 3*m 3 2 + m 1 2*m 2 1*m 3 3 - m 1 2*m 2 3*m 3 1 - m 1 3*m 2 1*m 3 2 + m 1 3*m 2 2*m 3 1

def A2 (m : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  m 0 0*m 1 1 + m 0 0*m 2 2 + m 0 0*m 3 3 - m 0 1*m 1 0 - m 0 2*m 2 0 - m 0 3*m 3 0 + m 1 1*m 2 2 + m 1 1*m 3 3 - m 1 2*m 2 1 - m 1 3*m 3 1 + m 2 2*m 3 3 - m 2 3*m 3 2

def A3 (m : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  -m 0 0 - m 1 1 - m 2 2 - m 3 3

theorem charpoly4 (m : Matrix (Fin 4) (Fin 4) ℝ) :
    m.charpoly = X ^ 4 + C (A3 m) * X ^ 3 + C (A2 m) * X ^ 2 + C (A1 m) * X + C (A0 m) := by
  have hm : m.charpoly = Matrix.det
      !![X - C (m 0 0), -C (m 0 1), -C (m 0 2), -C (m 0 3);
         -C (m 1 0), X - C (m 1 1), -C (m 1 2), -C (m 1 3);
         -C (m 2 0), -C (m 2 1), X - C (m 2 2), -C (m 2 3);
         -C (m 3 0), -C (m 3 1), -C (m 3 2), X - C (m 3 3)] := by
    unfold Matrix.charpoly
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.charmatrix, Matrix.diagonal, sub_eq_add_neg]
  rw [hm]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [Fin.succAbove, Fin.lt_def, Matrix.submatrix, A0, A1, A2, A3, map_mul, map_add, map_neg,
    map_sub]
  ring

theorem rh_eq (P : State) :
    routhHurwitz P = A3 (jacobian P) * A2 (jacobian P) * A1 (jacobian P) -
      (A1 (jacobian P) ^ 2 + A3 (jacobian P) ^ 2 * A0 (jacobian P)) := by
  unfold routhHurwitz
  simp only [charpoly4]
  simp [coeff_X_pow, coeff_X, coeff_C]

end HopfAux

/-! ## The Hopf polynomial along the equilibrium curve -/

namespace HopfAux

/-- `k = c / δ_E`. -/
noncomputable def kk : ℝ := 1357960000 / 112903

/-- Numerator of the Routh-Hurwitz expression along the equilibrium curve, `t = V/I`. -/
noncomputable def hpoly (t : ℝ) : ℝ :=
  (2007035452575743136597152863766833807776391081749179705048222143541527093450350000) + 3196010239929691972123270208257324955151583499143018700858279890706644371867989235 * t - 1890472727984463125552832237899523108253661725267457569158794330525723611872959 * t ^ 2 - 117143003146133754628690043810271513066181242944220114664979398396966166644829778 * t ^ 3 + 6828816828078020713159683227611255594928399335753092149090959897364885507352209 * t ^ 4 + 1961991489532237619262596230647239065312653371861279859730188065893662535741 * t ^ 5 + 209773601376796219246042816740058213193970109276895642235872235213505948 * t ^ 6 + 9901351668864176179264405033123178798321120824860924965014073640000 * t ^ 7 + 173996402395760869851148603851299994457091689097330256000000000 * t ^ 8

/-- Positive denominator. -/
noncomputable def den (t : ℝ) : ℝ := 10 ^ 38 * ((t + 1) * (112903 * t + 1357960000)) ^ 4

/-- The point of the equilibrium curve with coordinate `i = I` and `t = V/I`. -/
noncomputable def pt (i t : ℝ) : State := ![1 - i - t * i - kk * i, i, kk * i, t * i]

set_option maxHeartbeats 4000000 in
theorem key (i t : ℝ)
    (hrel : i * ((t + 1) * (112903 * t + 1357960000)) = 112903 * t - 112903 * 322581 / 100000) :
    routhHurwitz (pt i t) * den t = hpoly t := by
  rw [rh_eq]
  simp only [A0, A1, A2, A3, jacobian, pt, U, I, E, V, Matrix.of_apply, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [hpoly, den, kk, γ, δ_I, c, δ_E, α, δ_V]
  linear_combination (-1983575069714450157961074627400000000000000000000000000000*i^4*t^11 - 143343709358959778942694042264078100000000000000000000000000000*i^4*t^10 - 4318473247589698636278027860969985293200000000000000000000000000000*i^4*t^9 - 69452335184219694986945716301420091513253500000000000000000000000000000*i^4*t^8 - 71069036133513882719755936797988217809731677253555000000000000000000000000000000*i^4*t^7/112903 - 38965363004544132844190069555654083652911486159463367761489100000000000000000000000000000*i^4*t^6/12747087409 - 9064186053736084928438984347128737613485808850171797955413584895439200000000000000000000000000000*i^4*t^5/1439184409738327 - 95157816105197808720033757542156332978449917671762209151224273608549134249700000000000000000000000000000*i^4*t^4/162488237412686333281 - 370407456759085632606471089394313813952431110113729539586561083964228016000000000000000000000000000000000*i^4*t^3/162488237412686333281 - 550501763350592027579625877049845400111463497971303281726580675679680000000000000000000000000000000000000*i^4*t^2/162488237412686333281 - 365298531308042553725917274324711317474722879181764834726685158400000000000000000000000000000000000000000*i^4*t/162488237412686333281 - 91069285816745337223111259427164122119475568563582659465472000000000000000000000000000000000000000000000*i^4/162488237412686333281 - 27127475279691278680388173592055946593449400000000000000000000*i^3*t^10 - 1636259380237477944187018686705332038466747471700000000000000000000*i^3*t^9 - 39536295845494280246853200644773927113835452938617500000000000000000000*i^3*t^8 - 479054511145213926887626715343616982488736967422259741000000000000000000000*i^3*t^7 - 330068257143278886185628662402203847123399120795430577147167082000000000000000000000*i^3*t^6/112903 - 93572191099327560171228288827761253581302179696675168700838107320324616100000000000000000000*i^3*t^5/12747087409 - 1793936358938207578262049464645982742433143925611925350488094474089478113131076900000000000000000000*i^3*t^4/1439184409738327 - 9174204707675150009445151822949213258320905313057119580552519558794467369290020191000000000000000000000000*i^3*t^3/162488237412686333281 - 26319289947814322995966939527825035017492853070934182570027573253963603125952280000000000000000000000000000*i^3*t^2/162488237412686333281 - 25920167944670729173115647534901564170101090218313146602226598529631800814400000000000000000000000000000000*i^3*t/162488237412686333281 - 8573734205746094985711231429739698422540862383211488037438601913123392000000000000000000000000000000000000*i^3/162488237412686333281 + 25354646096354192839048758934395418873064488137000000000000000*i^2*t^9 + 1204584483105052399301517439656682105318181355302247000000000000000*i^2*t^8 + 21272381236839734070244211332603570181682128100026159673000000000000000*i^2*t^7 + 163150521634167721159798200379253610295608968700046174648962000000000000000*i^2*t^6 + 6822722523033290625428027844727392654537052086585173177830272872927000000000000000*i^2*t^5/16129 - 4220949873275885345208879247644223360391561968023559003535520888941011238129000000000000000*i^2*t^4/12747087409 - 52328395170595066831078428794786440181518440564130097231540599543805229710239288015000000000000000*i^2*t^3/1439184409738327 - 128052595972240290126392215336277057763399083726352565291899699903414597590041750000000000000000000*i^2*t^2/1439184409738327 - 101029280582670312163063595443544887635102641591545416638565311508044039612000000000000000000000000*i^2*t/1439184409738327 - 24827913323373116406738225790734996778633135778656461935743623137106160000000000000000000000000000*i^2/1439184409738327 + 3078759680985838602376042702536630825660344625731560000000000*i*t^8 + 148571473909547120105427182494445572323507168285821241830000000000*i*t^7 + 2694025574662700210371919228372061031438730693763135723336500000000000*i*t^6 + 21820018414851641979861267696970837167269071818331913516446934570000000000*i*t^5 + 7630200485323061998398587433749023008763062314796624654453458468696557830000000000*i*t^4/112903 + 121043909263614480586707910540473096035657425112665602927790380224343136316863480000000000*i*t^3/12747087409 + 534071727050536687913489609231098855967764708963794133571355888188344415095574050000000000*i*t^2/12747087409 + 627331586663519277220830254874441052670667354133154460726736836687005148926500000000000000*i*t/12747087409 + 213442574458545554660759739853874358971977824476694921781913160418647260000000000000000000*i/12747087409 - 10529916452460299793289117309513839470550604185108000000000*t^7 - 493129865873718655589163407273517056018589847291327525563600000*t^6 - 8623437532079708891521079988727637303006694824829832507610068700000*t^5 - 66705508876551654723933469750514292145035927935759887390949378996300000*t^4 - 3107878964988490091390984069855345954260485822744362051748840814257843346600000*t^3/16129 - 301464815866641809498775674715844648383052534265165921939833170704653822166100000*t^2/112903 - 1145526992748667443919231591515861164947091615925788824158168066721305069693500000*t/112903 - 613338580375693890807198920833519842298801400616357644203540240603608735000000000/112903) * hrel

theorem hpoly_shift (s : ℝ) : hpoly (13 + s) = (-18360174940020096062466156932231641413163857757143424730467756711037482579770777988) + (4047647493174113085150662194054530411116872753209315025651892361870815377145325636) * s + (2397147568652238806315681116856441548863285121352336220171839866419226678102767815) * s ^ 2 + (241280464884632780152226535212028676374357088634871071498185948118723401995642500) * s ^ 3 + (6956878812689408701556140839947493072972790755971907799368934703434552357553554) * s ^ 4 + (1978388991743825902880299119252941189136479200087589844270022991379664359685) * s ^ 5 + (210675447729638996018792013233265846816191102229830794974459907914745948) * s ^ 6 + (9919447294713335309728924487923713997744658360527047311638073640000) * s ^ 7 + (173996402395760869851148603851299994457091689097330256000000000) * s ^ 8 := by
  simp only [hpoly]; ring

theorem hpoly_strictMono {t1 t2 : ℝ} (ht1 : 13 ≤ t1) (h12 : t1 < t2) : hpoly t1 < hpoly t2 := by
  obtain ⟨s1, rfl⟩ : ∃ s, t1 = 13 + s := ⟨t1 - 13, by ring⟩
  obtain ⟨s2, rfl⟩ : ∃ s, t2 = 13 + s := ⟨t2 - 13, by ring⟩
  have h1 : 0 ≤ s1 := by linarith
  have h2 : s1 < s2 := by linarith
  rw [hpoly_shift, hpoly_shift]
  have p2 : s1 ^ 2 ≤ s2 ^ 2 := pow_le_pow_left₀ h1 h2.le 2
  have p3 : s1 ^ 3 ≤ s2 ^ 3 := pow_le_pow_left₀ h1 h2.le 3
  have p4 : s1 ^ 4 ≤ s2 ^ 4 := pow_le_pow_left₀ h1 h2.le 4
  have p5 : s1 ^ 5 ≤ s2 ^ 5 := pow_le_pow_left₀ h1 h2.le 5
  have p6 : s1 ^ 6 ≤ s2 ^ 6 := pow_le_pow_left₀ h1 h2.le 6
  have p7 : s1 ^ 7 ≤ s2 ^ 7 := pow_le_pow_left₀ h1 h2.le 7
  have p8 : s1 ^ 8 ≤ s2 ^ 8 := pow_le_pow_left₀ h1 h2.le 8
  linarith [mul_le_mul_of_nonneg_left p2 (by norm_num : (0:ℝ) ≤ 2397147568652238806315681116856441548863285121352336220171839866419226678102767815), mul_le_mul_of_nonneg_left p3 (by norm_num : (0:ℝ) ≤ 241280464884632780152226535212028676374357088634871071498185948118723401995642500), mul_le_mul_of_nonneg_left p4 (by norm_num : (0:ℝ) ≤ 6956878812689408701556140839947493072972790755971907799368934703434552357553554), mul_le_mul_of_nonneg_left p5 (by norm_num : (0:ℝ) ≤ 1978388991743825902880299119252941189136479200087589844270022991379664359685), mul_le_mul_of_nonneg_left p6 (by norm_num : (0:ℝ) ≤ 210675447729638996018792013233265846816191102229830794974459907914745948), mul_le_mul_of_nonneg_left p7 (by norm_num : (0:ℝ) ≤ 9919447294713335309728924487923713997744658360527047311638073640000), mul_le_mul_of_nonneg_left p8 (by norm_num : (0:ℝ) ≤ 173996402395760869851148603851299994457091689097330256000000000)]

theorem den_pos {t : ℝ} (ht : 0 < t) : 0 < den t := by unfold den; positivity

/-- Scaled denominator `(t+1)(δ_E t + c)` (times `10^5`). -/
noncomputable def Dd (t : ℝ) : ℝ := (t + 1) * (112903 * t + 1357960000)

/-- `N · Dd t = Nn t` along the equilibrium curve. -/
noncomputable def Nn (t : ℝ) : ℝ :=
  112903 * (t - 322581 / 100000) * (741935 / 100000 * t - 301451 / 10000 * (322581 / 100000))

theorem Dd_pos {t : ℝ} (ht : 0 < t) : 0 < Dd t := by unfold Dd; positivity

/-- `N` is nondecreasing in `t` on `[13, ∞)`. -/
theorem Nmono {t1 t2 N1 N2 : ℝ} (h1 : 13 ≤ t1) (h12 : t1 ≤ t2)
    (hN1 : N1 * Dd t1 = Nn t1) (hN2 : N2 * Dd t2 = Nn t2) : N1 ≤ N2 := by
  have hD1 : 0 < Dd t1 := Dd_pos (by linarith)
  have hD2 : 0 < Dd t2 := Dd_pos (by linarith)
  have hx : 0 ≤ t1 - 13 := by linarith
  have hy : 0 ≤ t2 - 13 := by linarith
  have hQ : 0 ≤ 2278314640539518189158781 / 2000000000 * (t1 - 13) * (t2 - 13) +
      1594256469530345699858522103501 / 100000000000000 * (t1 - 13) +
      1594256469530345699858522103501 / 100000000000000 * (t2 - 13) +
      15531315649780474464911653014527 / 100000000000000 := by positivity
  have hk : Nn t2 * Dd t1 - Nn t1 * Dd t2 = (t2 - t1) *
      (2278314640539518189158781 / 2000000000 * (t1 - 13) * (t2 - 13) +
      1594256469530345699858522103501 / 100000000000000 * (t1 - 13) +
      1594256469530345699858522103501 / 100000000000000 * (t2 - 13) +
      15531315649780474464911653014527 / 100000000000000) := by
    simp only [Nn, Dd]; ring
  have hk' : 0 ≤ Nn t2 * Dd t1 - Nn t1 * Dd t2 := by
    rw [hk]; exact mul_nonneg (by linarith) hQ
  have a : N1 * (Dd t1 * Dd t2) = Nn t1 * Dd t2 := by rw [← hN1]; ring
  have b : N2 * (Dd t1 * Dd t2) = Nn t2 * Dd t1 := by rw [← hN2]; ring
  refine le_of_mul_le_mul_right ?_ (mul_pos hD1 hD2)
  rw [a, b]; linarith

/-- Parametrisation of a positive equilibrium by `t = V/I`. -/
theorem eq_param {N : ℝ} {P : State} (h : IsPosEquilibrium N P) :
    0 < I P ∧ 0 < V P / I P ∧ P = pt (I P) (V P / I P) ∧
    I P * ((V P / I P + 1) * (112903 * (V P / I P) + 1357960000)) =
      112903 * (V P / I P) - 112903 * 322581 / 100000 ∧
    N = I P * (741935 / 100000 * (V P / I P) - 301451 / 10000 * (322581 / 100000)) := by
  obtain ⟨hpos, hr⟩ := h
  have hU : 0 < U P := hpos 0
  have hI : 0 < I P := hpos 1
  have hV : 0 < V P := hpos 3
  have e0 : U P * (1 - I P - U P) - U P * V P - U P * E P = 0 := congrFun hr 0
  have e1 : U P * V P - γ * I P * E P - δ_I * I P = 0 := congrFun hr 1
  have e2 : c * I P - δ_E * E P = 0 := congrFun hr 2
  have e3 : N + α * δ_I * I P - δ_V * V P = 0 := congrFun hr 3
  simp only [γ, δ_I, c, δ_E, α, δ_V] at e1 e2 e3
  set t := V P / I P with ht
  have hVt : V P = t * I P := by rw [ht]; field_simp
  have hu0 : U P * (1 - I P - U P - V P - E P) = 0 := by linear_combination e0
  have hu1 : 1 - I P - U P - V P - E P = 0 :=
    (mul_eq_zero.mp hu0).resolve_left hU.ne'
  have hE : E P = kk * I P := by simp only [kk]; linear_combination (-100000 / 112903) * e2
  have hU' : U P = 1 - I P - t * I P - kk * I P := by rw [← hE, ← hVt]; linarith
  have f : I P * (U P * t - E P - 322581 / 100000) = 0 := by
    rw [hVt] at e1; linear_combination e1
  have g : U P * t - E P - 322581 / 100000 = 0 :=
    (mul_eq_zero.mp f).resolve_left hI.ne'
  rw [hU', hE] at g
  simp only [kk] at g
  refine ⟨hI, div_pos hV hI, ?_, ?_, ?_⟩
  · funext j
    fin_cases j
    · exact hU'
    · rfl
    · exact hE
    · exact hVt
  · linear_combination (-112903) * g
  · linear_combination e3 + (741935 / 100000) * hVt

/-- Points of the curve are positive equilibria. -/
theorem pt_eq {i t N : ℝ} (ht : 0 < t) (hi : 0 < i)
    (hrel : i * Dd t = 112903 * t - 112903 * 322581 / 100000)
    (hN : N = i * (741935 / 100000 * t - 301451 / 10000 * (322581 / 100000))) :
    IsPosEquilibrium N (pt i t) := by
  have hU : U (pt i t) = 1 - i - t * i - kk * i := rfl
  have hI : I (pt i t) = i := rfl
  have hE : E (pt i t) = kk * i := rfl
  have hV : V (pt i t) = t * i := rfl
  have hD := Dd_pos ht
  have hUD : (1 - i - t * i - kk * i) * Dd t =
      112903 * (kk + 322581 / 100000 * (1 + t + kk)) := by
    simp only [Dd, kk] at hrel ⊢
    linear_combination (-(1 + t + 1357960000 / 112903)) * hrel
  have hkk : 0 < kk := by unfold kk; norm_num
  have hR : 0 < 112903 * (kk + 322581 / 100000 * (1 + t + kk)) := by positivity
  have hUpos : 0 < 1 - i - t * i - kk * i := by nlinarith
  refine ⟨?_, ?_⟩
  · intro j
    fin_cases j
    · exact hUpos
    · exact hi
    · show 0 < kk * i; positivity
    · show 0 < t * i; positivity
  · funext j
    fin_cases j
    · show U (pt i t) * (1 - I (pt i t) - U (pt i t)) - U (pt i t) * V (pt i t) -
        U (pt i t) * E (pt i t) = 0
      rw [hU, hI, hE, hV]; ring
    · show U (pt i t) * V (pt i t) - γ * I (pt i t) * E (pt i t) - δ_I * I (pt i t) = 0
      rw [hU, hI, hE, hV]
      simp only [Dd, kk, γ, δ_I] at hrel ⊢
      linear_combination (-i / 112903) * hrel
    · show c * I (pt i t) - δ_E * E (pt i t) = 0
      rw [hI, hE]; simp only [c, δ_E, kk]; ring
    · show N + α * δ_I * I (pt i t) - δ_V * V (pt i t) = 0
      rw [hI, hV, hN]; simp only [α, δ_I, δ_V]; ring

theorem hpoly_cont : Continuous hpoly := by unfold hpoly; fun_prop

theorem exists_root : ∃ t0 : ℝ, 14916864384 / 1000000000 ≤ t0 ∧
    t0 ≤ 14916864385 / 1000000000 ∧ hpoly t0 = 0 := by
  have hl : hpoly (14916864384 / 1000000000) < 0 := by simp only [hpoly]; norm_num
  have hu : 0 < hpoly (14916864385 / 1000000000) := by simp only [hpoly]; norm_num
  obtain ⟨t0, ⟨h1, h2⟩, h3⟩ := intermediate_value_Icc
    (by norm_num : (14916864384 / 1000000000 : ℝ) ≤ 14916864385 / 1000000000)
    hpoly_cont.continuousOn ⟨hl.le, hu.le⟩
  exact ⟨t0, h1, h2, h3⟩

/-- From a positive equilibrium with `0 < N`: the curve parameter is `≥ 13`. -/
theorem t_ge {N : ℝ} {P : State} (hN : 0 < N) (h : IsPosEquilibrium N P) :
    13 ≤ V P / I P ∧ N * Dd (V P / I P) = Nn (V P / I P) ∧
    routhHurwitz P * den (V P / I P) = hpoly (V P / I P) ∧ 0 < den (V P / I P) := by
  obtain ⟨hi, ht, hP, hrel, hNe⟩ := eq_param h
  set t := V P / I P
  have hx : 0 < 741935 / 100000 * t - 301451 / 10000 * (322581 / 100000) :=
    pos_of_mul_pos_right (hNe ▸ hN) hi.le
  refine ⟨by linarith, ?_, ?_, den_pos ht⟩
  · rw [hNe]; simp only [Dd, Nn]
    linear_combination (741935 / 100000 * t - 301451 / 10000 * (322581 / 100000)) * hrel
  · have := key (I P) t hrel
    rwa [← hP] at this

/-- The Hopf threshold exists and lies in an explicit tiny bracket. -/
theorem hopf_threshold_aux : ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
    (8191946106 / 10000000000000 : ℝ) < N₀ ∧ N₀ < 8191946112 / 10000000000000 := by
  obtain ⟨t0, hl, hu, hz⟩ := exists_root
  have ht0 : 0 < t0 := by linarith
  have hD0 := Dd_pos ht0
  set i0 := (112903 * t0 - 112903 * 322581 / 100000) / Dd t0 with hi0def
  have hrel0 : i0 * Dd t0 = 112903 * t0 - 112903 * 322581 / 100000 :=
    div_mul_cancel₀ _ hD0.ne'
  have hi0 : 0 < i0 := div_pos (by linarith) hD0
  set N0 := i0 * (741935 / 100000 * t0 - 301451 / 10000 * (322581 / 100000)) with hN0def
  have hN0D : N0 * Dd t0 = Nn t0 := by
    simp only [Nn]
    linear_combination (741935 / 100000 * t0 - 301451 / 10000 * (322581 / 100000)) * hrel0
  have hlo : (8191946106 / 10000000000000 : ℝ) < N0 := by
    have hDl := Dd_pos (by norm_num : (0:ℝ) < 14916864384 / 1000000000)
    have m := Nmono (N1 := Nn (14916864384 / 1000000000) / Dd (14916864384 / 1000000000))
      (by norm_num) hl (div_mul_cancel₀ _ hDl.ne') hN0D
    have : (8191946106 / 10000000000000 : ℝ) <
        Nn (14916864384 / 1000000000) / Dd (14916864384 / 1000000000) := by
      simp only [Nn, Dd]; norm_num
    linarith
  have hhi : N0 < 8191946112 / 10000000000000 := by
    have hDu := Dd_pos (by norm_num : (0:ℝ) < 14916864385 / 1000000000)
    have m := Nmono (N2 := Nn (14916864385 / 1000000000) / Dd (14916864385 / 1000000000))
      (by linarith) hu hN0D (div_mul_cancel₀ _ hDu.ne')
    have : Nn (14916864385 / 1000000000) / Dd (14916864385 / 1000000000) <
        (8191946112 / 10000000000000 : ℝ) := by
      simp only [Nn, Dd]; norm_num
    linarith
  have ht13 : 13 ≤ t0 := by linarith
  refine ⟨N0, ⟨by linarith, by simp only [δ_V]; linarith, ⟨pt i0 t0, pt_eq ht0 hi0 hrel0 rfl, ?_⟩,
    ?_⟩, hlo, hhi⟩
  · have := key i0 t0 (by simpa only [Dd] using hrel0)
    rw [hz] at this
    exact (mul_eq_zero.mp this).resolve_right (den_pos ht0).ne'
  · intro N' hN'pos hN'lt P hP
    obtain ⟨ht13', hND, hk, hden⟩ := t_ge hN'pos hP
    have hlt : V P / I P < t0 := by
      by_contra hge'
      have hge := not_lt.mp hge'
      have := Nmono ht13 hge hN0D hND
      linarith
    have hneg : hpoly (V P / I P) < 0 := by
      have := hpoly_strictMono ht13' hlt
      rwa [hz] at this
    intro h0
    rw [h0, zero_mul] at hk
    linarith

/-- Above any Hopf threshold the Routh-Hurwitz expression is positive. -/
theorem rh_pos_above_aux : ∀ N₀ : ℝ, IsHopfThreshold N₀ → ∀ N : ℝ, N₀ < N → N < δ_V →
    ∀ P : State, IsPosEquilibrium N P → 0 < routhHurwitz P := by
  intro N₀ hH N hN _ P hP
  obtain ⟨hN0pos, _, ⟨P0, hP0, hRH0⟩, _⟩ := hH
  obtain ⟨h13, hND0, hk0, hden0⟩ := t_ge hN0pos hP0
  obtain ⟨h13', hND, hk, hden⟩ := t_ge (by linarith) hP
  rw [hRH0, zero_mul] at hk0
  have hlt : V P0 / I P0 < V P / I P := by
    by_contra hge'
    have hge := not_lt.mp hge'
    have := Nmono h13' hge hND hND0
    linarith
  have hpos : 0 < hpoly (V P / I P) := by
    have := hpoly_strictMono h13 hlt
    rwa [← hk0] at this
  rw [← hk] at hpos
  exact pos_of_mul_pos_left hpos hden.le

end HopfAux

open HopfAux in
/-- **Hopf threshold.** There is a Hopf threshold `N₀` (smallest positive root of the
Routh-Hurwitz expression along the positive equilibrium branch), and
`8.191946106e-4 < N₀ < 8.191946112e-4`. -/
theorem hopf_threshold : ∃ N₀ : ℝ, IsHopfThreshold N₀ ∧
    (8191946106 / 10000000000000 : ℝ) < N₀ ∧ N₀ < 8191946112 / 10000000000000 :=
  hopf_threshold_aux

open HopfAux in
/-- **Sign above the threshold.** For every Hopf threshold `N₀` and every `N ∈ (N₀, δ_V)`,
the Routh-Hurwitz expression at any positive equilibrium is strictly positive. -/
theorem rh_pos_above : ∀ N₀ : ℝ, IsHopfThreshold N₀ → ∀ N : ℝ, N₀ < N → N < δ_V →
    ∀ P : State, IsPosEquilibrium N P → 0 < routhHurwitz P :=
  rh_pos_above_aux

end Bio.oncolytic_virotherapy_abernathy_conjecture
