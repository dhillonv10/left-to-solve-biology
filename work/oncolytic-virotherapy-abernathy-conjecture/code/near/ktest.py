# synthetic benchmark for NHK: identity lie(W,F) - R = 0 with realistic sizes
import random, itertools, sys
from flint import fmpz_poly as ZP
random.seed(1)
DEG=int(sys.argv[1]); DIG=int(sys.argv[2]); out=sys.argv[3]
def rp(): return ZP([random.randint(-10**DIG,10**DIG) for _ in range(DEG+1)])
mons=lambda d:[m for m in itertools.product(range(d+1),repeat=4) if 2<=sum(m)<=d]
W={m:rp() for m in mons(4)}
F=[{m:rp() for m in itertools.product(range(3),repeat=4) if 1<=sum(m)<=2} for _ in range(4)]
R={}
for m,c in W.items():
    for i in range(4):
        if m[i]==0: continue
        mm=list(m); mm[i]-=1
        for n,d in F[i].items():
            k=tuple(a+b for a,b in zip(mm,n)); R[k]=R.get(k,ZP([]))+c*d*m[i]
def l1(p): return sum(abs(int(x)) for x in p.coeffs())
# bound for B: crude
bnd=sum(l1(c) for c in W.values())*4*max(sum(l1(d) for d in f.values()) for f in F)*4+sum(l1(c) for c in R.values())
B=bnd.bit_length()+2
def lp(p): return '['+','.join(str(int(x)) for x in p.coeffs())+']'
def lmp(P): return '['+',\n '.join('mk %d %d %d %d %s'%(m+(lp(c),)) for m,c in P.items())+']'
with open(out,'w') as f:
    f.write('import NHK\nopen NHPoly\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\ndef mk (a b c d : Nat) (p : Poly) : Ex × Poly := (⟨a,b,c,d⟩, p)\n')
    f.write('def W : MP := %s\n'%lmp(W))
    for i in range(4): f.write('def F%d : MP := %s\n'%(i,lmp(F[i])))
    f.write('def RR : MP := %s\n'%lmp(R))
    f.write('def BB : Nat := %d\n'%B)
    f.write('theorem chk : kallZero BB (kcollect (kapp (klie (kOf BB W) (kOf BB F0) (kOf BB F1) (kOf BB F2) (kOf BB F3)) (knegM (kOf BB RR)))) = true := by decide +kernel\n')
    f.write('''theorem ident (t s0 s1 s2 s3 : ℝ) : evalMP t s0 s1 s2 s3 (mpapp (lie W F0 F1 F2 F3) (mpneg RR)) = 0 :=
  evalMP_zero_of_kcheck (B := BB) t s0 s1 s2 s3 _ _ (RM_kapp (RM_klie (RM_kOf W) (RM_kOf F0) (RM_kOf F1) (RM_kOf F2) (RM_kOf F3)) (RM_knegM (RM_kOf RR))) chk
#print axioms ident
''')
print('B',B,'W',len(W),'R',len(R))
