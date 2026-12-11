# Combine contiguous interval theorems into one: (a) for all n in [lo, hi].
import sys, sympy as sp
R=sp.Rational
NS='Bio.oncolytic_virotherapy_abernathy_conjecture'
name=sys.argv[1]; ivs=[]   # args: name then a,b,PFX ...
for arg in sys.argv[2:]:
    ab,pfx=arg.split(':'); a,b=ab.split(','); ivs.append((R(a),R(b),pfx+ab.replace(',','_').replace('.','p'),a,b))
ivs.sort()
for x,y in zip(ivs,ivs[1:]): assert x[1]==y[0], ('gap',x,y)
L=lambda e: '(%d:ℝ)'%e.p if e.q==1 else '((%d:ℝ)/%d)'%(e.p,e.q)
lo,hi=ivs[0][0],ivs[-1][1]
o=["import Mathlib\nimport «Defs»"]+[f"import «M{t}»" for *_,t,_,_ in ivs]
o.append(f"""
open Filter Topology

namespace {NS}

/-- Conjecture (a) of AAS 2020 for every `n` in `[{ivs[0][3]}, {ivs[-1][4]}]`. -/
theorem {name} (n : ℝ) (h1 : {L(lo)} ≤ n) (h2 : n ≤ {L(hi)}) :
    ∃ Us Is Es Vs : ℝ, IsPosEquilibrium n Us Is Es Vs ∧
      ∀ U I E V : ℝ → ℝ, IsSolution n U I E V →
        0 < U 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ V 0 →
        Tendsto U atTop (𝓝 Us) ∧ Tendsto I atTop (𝓝 Is) ∧
        Tendsto E atTop (𝓝 Es) ∧ Tendsto V atTop (𝓝 Vs) := by""")
ind="  "
for k,(a,b,t,_,_) in enumerate(ivs):
    lowh = "h1" if k==0 else "hl.le"
    if k<len(ivs)-1:
        o.append(f"{ind}rcases le_or_gt n {L(b)} with hb | hl")
        o.append(f"{ind}· exact M{t}.main n (by linarith) hb")
        o.append(f"{ind}· have hl' : {L(b)} ≤ n := hl.le")
        ind+="  "
    else:
        o.append(f"{ind}exact M{t}.main n (by linarith) h2")
o.append(f"\nend {NS}\n")
open('../lean/%s.lean'%name,'w').write("\n".join(o)); print('written',name,len(ivs),'intervals [%s,%s]'%(lo,hi))
