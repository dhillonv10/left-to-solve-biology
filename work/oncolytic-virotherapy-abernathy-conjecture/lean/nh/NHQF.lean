import NHK

/-! Quadratic forms `bᵀ G b` with a polynomial-in-t matrix `G` (full rows) and an `MP`-vector `b`. -/

namespace NHPoly

def e0 : Ex := ⟨0, 0, 0, 0⟩

/-- `Σ_j g_j * bi * b_j` -/
def rowqf (bi : MP) : List Poly → List MP → MP
  | g :: r, b :: bs => mpapp (mpmul (mpscale e0 g bi) b) (rowqf bi r bs)
  | _, _ => []
def mpqf : List (List Poly) → List MP → List MP → MP
  | row :: G, bi :: bis, bs => mpapp (rowqf bi row bs) (mpqf G bis bs)
  | _, _, _ => []

def krowqf (bi : MK) : List K → List MK → MK
  | g :: r, b :: bs => kapp (kmulM (kscale e0 g bi) b) (krowqf bi r bs)
  | _, _ => []
def kqf : List (List K) → List MK → List MK → MK
  | row :: G, bi :: bis, bs => kapp (krowqf bi row bs) (kqf G bis bs)
  | _, _, _ => []

def RL (B : Nat) : List K → List Poly → Prop
  | [], [] => True
  | k :: ks, p :: ps => R B k p ∧ RL B ks ps
  | _, _ => False
def RLL (B : Nat) : List (List K) → List (List Poly) → Prop
  | [], [] => True
  | k :: ks, p :: ps => RL B k p ∧ RLL B ks ps
  | _, _ => False
def RLM (B : Nat) : List MK → List MP → Prop
  | [], [] => True
  | k :: ks, p :: ps => RM B k p ∧ RLM B ks ps
  | _, _ => False

def kOfL (B : Nat) (l : List Poly) : List K := l.map fun p => (eval ((2:Int) ^ B) p, l1 p)
def kOfLL (B : Nat) (l : List (List Poly)) : List (List K) := l.map (kOfL B)
def kOfLM (B : Nat) (l : List MP) : List MK := l.map (kOf B)

variable {B : Nat}

theorem RL_kOfL : ∀ l : List Poly, RL B (kOfL B l) l
  | [] => trivial
  | p :: l => ⟨⟨rfl, le_rfl⟩, RL_kOfL l⟩
theorem RLL_kOfLL : ∀ l : List (List Poly), RLL B (kOfLL B l) l
  | [] => trivial
  | p :: l => ⟨RL_kOfL p, RLL_kOfLL l⟩
theorem RLM_kOfLM : ∀ l : List MP, RLM B (kOfLM B l) l
  | [] => trivial
  | p :: l => ⟨RM_kOf p, RLM_kOfLM l⟩

theorem RM_krowqf {kb : MK} {b : MP} (hb : RM B kb b) : ∀ {kr : List K} {r : List Poly} {kbs : List MK} {bs : List MP},
    RL B kr r → RLM B kbs bs → RM B (krowqf kb kr kbs) (rowqf b r bs)
  | [], [], _, _, _, _ => by cases ‹List MK› <;> cases ‹List MP› <;> simp [krowqf, rowqf, RM]
  | k :: kr, p :: r, [], [], _, _ => trivial
  | k :: kr, p :: r, kb' :: kbs, b' :: bs, h1, h2 =>
      RM_kapp (RM_kmulM (RM_kscale e0 h1.1 hb) h2.1) (RM_krowqf hb h1.2 h2.2)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

theorem RM_kqf {kbs : List MK} {bs : List MP} (hbs : RLM B kbs bs) : ∀ {kG : List (List K)} {G : List (List Poly)}
    {kbi : List MK} {bi : List MP}, RLL B kG G → RLM B kbi bi → RM B (kqf kG kbi kbs) (mpqf G bi bs)
  | [], [], _, _, _, _ => by cases ‹List MK› <;> cases ‹List MP› <;> simp [kqf, mpqf, RM]
  | k :: kG, p :: G, [], [], _, _ => trivial
  | k :: kG, p :: G, kb :: kbi, b :: bi, h1, h2 =>
      RM_kapp (RM_krowqf h2.1 h1.1 hbs) (RM_kqf hbs h1.2 h2.2)
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, _ :: _, [], _ :: _, _, h => h.elim
  | _ :: _, _ :: _, _ :: _, [], _, h => h.elim

/-! real semantics: `lqf M u v = Σ_i Σ_j M_ij u_i v_j` (list form) -/
section
variable {R' : Type*} [CommRing R']
def lrow (ui : R') : List R' → List R' → R'
  | g :: r, v :: vs => g * ui * v + lrow ui r vs
  | _, _ => 0
def lqf : List (List R') → List R' → List R' → R'
  | row :: G, ui :: us, vs => lrow ui row vs + lqf G us vs
  | _, _, _ => 0

variable (t s0 s1 s2 s3 : R')
theorem evalMP_rowqf (bi : MP) : ∀ (r : List Poly) (bs : List MP),
    evalMP t s0 s1 s2 s3 (rowqf bi r bs) =
      lrow (evalMP t s0 s1 s2 s3 bi) (r.map (eval t)) (bs.map (evalMP t s0 s1 s2 s3))
  | [], bs => by cases bs <;> rfl
  | g :: r, [] => rfl
  | g :: r, b :: bs => by
      simp only [rowqf, lrow, List.map_cons, evalMP_mpapp, evalMP_mpmul, evalMP_mpscale, evalMP_rowqf bi r bs]
      simp [mon, e0]
theorem evalMP_mpqf (bs : List MP) : ∀ (G : List (List Poly)) (bi : List MP),
    evalMP t s0 s1 s2 s3 (mpqf G bi bs) =
      lqf (G.map (List.map (eval t))) (bi.map (evalMP t s0 s1 s2 s3)) (bs.map (evalMP t s0 s1 s2 s3))
  | [], bi => by cases bi <;> rfl
  | row :: G, [] => rfl
  | row :: G, b :: bi => by
      simp only [mpqf, lqf, List.map_cons, evalMP_mpapp, evalMP_rowqf, evalMP_mpqf bs G bi]
end

end NHPoly

namespace NHPoly
def kOfP (B : Nat) (p : Poly) : K := (eval ((2:Int) ^ B) p, l1 p)
theorem R_kOfP {B : Nat} (p : Poly) : R B (kOfP B p) p := ⟨rfl, le_rfl⟩
end NHPoly
