# Emit Lean data + Kronecker-checked identity for a near-Hopf tile (univariate-in-t integer data).
import sys, pickle, time, os
from math import lcm
from flint import fmpz_poly as ZP, fmpq_poly as QP, fmpq as Q, fmpz
sys.path.insert(0,'.')
from gen_nh import build, assemble, mp_lie, mp_mul, mp_add, mp_qf, mp_scale
t0=time.time()
B_=build(sys.argv[1]); A=assemble(B_); C=B_['C']; out=sys.argv[2]; tag=sys.argv[3] if len(sys.argv)>3 else 'T1'
print('assembled %.0fs'%(time.time()-t0),flush=True)
def den_poly(p): return int(p.denom())
def den_mp(P): return lcm(*[den_poly(v) for v in P.values()]) if P else 1
def zmp(P,f): # QP-MP times rational f -> integer MP (asserts integral)
    o={}
    for m,v in P.items():
        w=v*f; assert w.denom()==1,(m,); o[m]=ZP([int(x) for x in w.numer().coeffs()]) if w!=0 else None
    return {m:v for m,v in o.items() if v is not None}
cof=A['cof']; Dt=A['Dt']; EPS=C['EPS']
# raw rational objects
Wc=mp_scale(A['W'],cof['lie']); dW=den_mp(Wc)
F=A['F']; dF=lcm(*[den_mp(f) for f in F])
VOL=mp_scale(A['vol'],cof['vol']); dV_=den_mp(VOL)
s2={(2,0,0,0):QP([1]),(0,2,0,0):QP([1]),(0,0,2,0):QP([1]),(0,0,0,2):QP([1])}
EPSP=mp_scale(mp_mul(s2,s2),Dt*EPS); dE_=den_mp(EPSP)
bh=A['bh']; db=lcm(*[den_mp(x) for x in bh]); zh=A['zh']; dz=lcm(*[den_mp(x) for x in zh])
Mk=C['Mk']; NRM=C['NRM']; nb=len(bh)
gk=[]; dg=[]; dM=[]
for kq,g in enumerate(A['gs']):
    gg=mp_scale(g,cof['m%d'%kq]*(1/NRM[kq])); gk.append(gg); dg.append(den_mp(gg))
    dM.append(lcm(*[int(Q(Mk[kq][i][j]).q) for i in range(nb) for j in range(nb)]))
rhoc=A['rho']*cof['rho']; dr=int(rhoc.denom())
G1=A['G1']; n1=len(zh); dG1=lcm(*[den_poly(v) for v in G1.values()])
G2c={k_:v*cof['G2'] for k_,v in A['G2'].items()}; dG2=lcm(*[den_poly(v) for v in G2c.values()])
f={'lie':Q(1,dW*dF),'vol':Q(1,dV_),'eps':Q(1,dE_),'rho':Q(1,dr*dG1*dz*dz),'G2':Q(1,dG2*db*db)}
for kq in range(len(gk)): f['m%d'%kq]=Q(1,dg[kq]*dM[kq]*db*db)
L=lcm(*[int(v.q) for v in f.values()])
print('L bits',L.bit_length(),flush=True)
WL=zmp(Wc,Q(dW)); cc={k_:int(L*v) for k_,v in f.items()}; assert all(Q(cc[k_])==L*v for k_,v in f.items()); Fh=[zmp(x,Q(dF)) for x in F]
VOLh=zmp(VOL,Q(dV_)); EPSh=zmp(EPSP,Q(dE_))
bH=[zmp(x,Q(db)) for x in bh]; zH=[zmp(x,Q(dz)) for x in zh]
gH=[zmp(gk[kq],Q(dg[kq])) for kq in range(len(gk))]
MH=[[[ZP([int(Q(Mk[kq][i][j])*dM[kq])]) for j in range(nb)] for i in range(nb)] for kq in range(len(gk))]
rhoH=rhoc*Q(dr); assert rhoH.denom()==1; rhoH=ZP([int(x) for x in rhoH.numer().coeffs()])
def full(G,n,sc):
    M=[[ZP([]) for _ in range(n)] for _ in range(n)]
    for (i,j),v in G.items():
        w=v*sc; assert w.denom()==1; w=ZP([int(x) for x in w.numer().coeffs()]); M[i][j]=w; M[j][i]=w
    return M
G1H=full(G1,n1,Q(dG1)); G2H=full(G2c,nb,Q(dG2))
print('integerized %.0fs'%(time.time()-t0),flush=True)
SH=int(os.environ.get('SHIFT','0'))
if SH:
    X=ZP([SH,1]); sp=lambda p: p(X)
    smp=lambda P:{m:sp(c) for m,c in P.items()}
    WL=smp(WL); Fh=[smp(x) for x in Fh]; VOLh=smp(VOLh); EPSh=smp(EPSh); bH=[smp(x) for x in bH]; zH=[smp(x) for x in zH]
    gH=[smp(x) for x in gH]; rhoH=sp(rhoH); G1H=[[sp(p) for p in row] for row in G1H]; G2H=[[sp(p) for p in row] for row in G2H]
    print('shifted t = %d + v'%SH,flush=True)
# exact integer check (ZP MP ops)
def zadd(*Ps):
    o={}
    for P in Ps:
        for m,c in P.items(): o[m]=o.get(m,ZP([]))+c
    return {m:c for m,c in o.items() if c!=0}
def zmul(P,R_):
    o={}
    for m,c in P.items():
        for n,d in R_.items():
            k_=tuple(a+b for a,b in zip(m,n)); o[k_]=o.get(k_,ZP([]))+c*d
    return o
def zlie(P,F_):
    o={}
    for m,c in P.items():
        for i in range(4):
            if m[i]==0: continue
            mm=list(m); mm[i]-=1; o=zadd(o,zmul({tuple(mm):c*m[i]},F_[i]))
    return o
def zqf(G,u,v):
    o={}
    for i in range(len(u)):
        for j in range(len(v)):
            if G[i][j]!=0: o=zadd(o,zmul({(0,0,0,0):G[i][j]},zmul(u[i],v[j])))
    return o
def zs(P,c): return {m:v*c for m,v in P.items()}
tot=zadd(zs(zlie(WL,Fh),cc['lie']),zs(VOLh,cc['vol']),zs(EPSh,cc['eps']),*[zs(zmul(gH[kq],zqf(MH[kq],bH,bH)),cc['m%d'%kq]) for kq in range(len(gH))],
         zs(zmul({(0,0,0,0):rhoH},zqf(G1H,zH,zH)),cc['rho']),zs(zqf(G2H,bH,bH),cc['G2']))
print('INTEGER IDENTITY residual monomials',len(tot),'(%.0fs)'%(time.time()-t0),flush=True)
assert len(tot)==0
# Kronecker bound: sum over all term l1 products (safe global bound for every coefficient)
def l1(p): return sum(abs(int(x)) for x in p.coeffs())
def l1m(P): return sum(l1(c) for c in P.values())
def degm(P): return max(sum(m) for m in P)
bnd=cc['lie']*l1m(WL)*4*degm(WL)*max(l1m(x) for x in Fh)+cc['vol']*l1m(VOLh)+cc['eps']*l1m(EPSh)
for kq in range(len(gH)): bnd+=cc['m%d'%kq]*l1m(gH[kq])*sum(l1(MH[kq][i][j])*l1m(bH[i])*l1m(bH[j]) for i in range(nb) for j in range(nb))
bnd+=cc['rho']*l1(rhoH)*sum(l1(G1H[i][j])*l1m(zH[i])*l1m(zH[j]) for i in range(n1) for j in range(n1))
bnd+=cc['G2']*sum(l1(G2H[i][j])*l1m(bH[i])*l1m(bH[j]) for i in range(nb) for j in range(nb))
BB=(2*bnd).bit_length()+1
print('B',BB,flush=True)
def dig(P): return sum(len(str(abs(int(x)))) for c in P.values() for x in c.coeffs())
def digM(M): return sum(len(str(abs(int(x)))) for row in M for p in row for x in p.coeffs())
print('DIGITS WL',dig(WL),'F',[dig(x) for x in Fh],'VOL',dig(VOLh),'EPS',dig(EPSh),'b',sum(dig(x) for x in bH),'z',sum(dig(x) for x in zH),
  'g',sum(dig(x) for x in gH),'M',sum(digM(x) for x in MH),'rho',len(str(rhoH)),'G1',digM(G1H),'G2',digM(G2H),flush=True)
print('dens',[x.bit_length() if isinstance(x,int) else x for x in (dW,dF,dV_,dE_,db,dz,dr,dG1,dG2)],flush=True)
print('fbits',{k_:int(v.q).bit_length() for k_,v in f.items()},flush=True)
if os.environ.get('MEASURE'): sys.exit(0)
# ---- emit Lean
def lp(p): return '['+','.join(str(int(x)) for x in p.coeffs())+']'
def lmp(P): return '['+',\n  '.join('mk %d %d %d %d %s'%(tuple(m)+(lp(c),)) for m,c in P.items())+']'
def lmat(M): return '['+',\n '.join('['+','.join(lp(x) for x in row)+']' for row in M)+']'
nk=len(gH); ns='NH'+tag
with open(out,'w') as fo:
    w=fo.write
    w('import NHQF\nopen NHPoly\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n')
    w('namespace %s\n'%ns)
    w('def mk (a b c d : Nat) (p : Poly) : Ex × Poly := (⟨a,b,c,d⟩, p)\n')
    w('/-- data are polynomials in v with t = %d + v -/\ndef SHIFT : Int := %d\n'%(SH,SH))
    w('def BB : Nat := %d\n'%BB)
    for k_,v in cc.items(): w('def c_%s : Poly := [%d]\n'%(k_,v))
    w('def WL : MP := %s\n'%lmp(WL))
    for i in range(4): w('def F%d : MP := %s\n'%(i,lmp(Fh[i])))
    w('def VOL : MP := %s\n'%lmp(VOLh)); w('def EPSP : MP := %s\n'%lmp(EPSh))
    w('def bv : List MP := [%s]\n'%',\n '.join(lmp(x) for x in bH))
    w('def zv : List MP := [%s]\n'%',\n '.join(lmp(x) for x in zH))
    for kq in range(nk):
        w('def g%d : MP := %s\n'%(kq,lmp(gH[kq]))); w('def M%d : List (List Poly) := %s\n'%(kq,lmat(MH[kq])))
    w('def rhoM : MP := [mk 0 0 0 0 %s]\n'%lp(rhoH))
    for nm,M_ in (('G1',G1H),('G2',G2H)):
        n_=len(M_)
        for i in range(n_):
            for j in range(i,n_): w('def %s_%d_%d : Poly := %s\n'%(nm,i,j,lp(M_[i][j])))
        w('def %s : List (List Poly) := [%s]\n'%(nm,',\n '.join('['+','.join('%s_%d_%d'%(nm,min(i,j),max(i,j)) for j in range(n_))+']' for i in range(n_))))
    mult=' (mpapp '.join('(mpmul (mpscale e0 c_m%d g%d) (mpqf M%d bv bv))'%(kq,kq,kq) for kq in range(nk))+' []'+')'*(nk-1)
    multk=' (kapp '.join('(kmulM (kscale e0 (kOfP BB c_m%d) (kOf BB g%d)) (kqf (kOfLL BB M%d) (kOfLM BB bv) (kOfLM BB bv)))'%(kq,kq,kq) for kq in range(nk))+' []'+')'*(nk-1)
    # mpapp chain: mult list as nested mpapp with [] at the end
    mult='(mpapp '+mult+')' ; multk='(kapp '+multk+')'
    w('def MULT : MP := %s\n'%mult)
    w('def ID : MP := mpapp (lie (mpscale e0 c_lie WL) F0 F1 F2 F3) (mpapp (mpscale e0 c_vol VOL) (mpapp (mpscale e0 c_eps EPSP) (mpapp MULT (mpapp (mpmul (mpscale e0 c_rho rhoM) (mpqf G1 zv zv)) (mpscale e0 c_G2 (mpqf G2 bv bv))))))\n')
    w('def KID : MK := kapp (klie (kscale e0 (kOfP BB c_lie) (kOf BB WL)) (kOf BB F0) (kOf BB F1) (kOf BB F2) (kOf BB F3)) (kapp (kscale e0 (kOfP BB c_vol) (kOf BB VOL)) (kapp (kscale e0 (kOfP BB c_eps) (kOf BB EPSP)) (kapp %s (kapp (kmulM (kscale e0 (kOfP BB c_rho) (kOf BB rhoM)) (kqf (kOfLL BB G1) (kOfLM BB zv) (kOfLM BB zv))) (kscale e0 (kOfP BB c_G2) (kqf (kOfLL BB G2) (kOfLM BB bv) (kOfLM BB bv)))))))\n'%multk)
    multr=' '.join('(RM_kapp (RM_kmulM (RM_kscale e0 (R_kOfP c_m%d) (RM_kOf g%d)) (RM_kqf (RLM_kOfLM bv) (RLL_kOfLL M%d) (RLM_kOfLM bv)))'%(kq,kq,kq) for kq in range(nk))+' (trivial : RM BB [] [])'+')'*nk
    w('theorem RM_ID : RM BB KID ID := RM_kapp (RM_klie (RM_kscale e0 (R_kOfP c_lie) (RM_kOf WL)) (RM_kOf F0) (RM_kOf F1) (RM_kOf F2) (RM_kOf F3)) (RM_kapp (RM_kscale e0 (R_kOfP c_vol) (RM_kOf VOL)) (RM_kapp (RM_kscale e0 (R_kOfP c_eps) (RM_kOf EPSP)) (RM_kapp %s (RM_kapp (RM_kmulM (RM_kscale e0 (R_kOfP c_rho) (RM_kOf rhoM)) (RM_kqf (RLM_kOfLM zv) (RLL_kOfLL G1) (RLM_kOfLM zv))) (RM_kscale e0 (R_kOfP c_G2) (RM_kqf (RLM_kOfLM bv) (RLL_kOfLL G2) (RLM_kOfLM bv)))))))\n'%multr)
    DS=[5,4,3,2,6,1,0,7]
    pre='KID'
    for d_ in DS:
        w('theorem chk_%d : kallZero BB (kcollect (kfilt %d (%s))) = true := by decide +kernel\n'%(d_,d_,pre))
        pre='kfiltN %d (%s)'%(d_,pre)
    w('theorem chk_rest : (%s).isEmpty = true := by decide +kernel\n'%pre)
    chain='kcheckDeg_nil chk_rest'
    for d_ in reversed(DS): chain='kcheckDeg_cons chk_%d (%s)'%(d_,chain)
    w('theorem chk : kcheckDeg BB %s KID = true := %s\n'%(str(DS).replace(' ',''),chain))
    w('theorem ident {R\' : Type*} [CommRing R\'] (t s0 s1 s2 s3 : R\') : evalMP t s0 s1 s2 s3 ID = 0 :=\n  evalMP_zero_of_kcheckDeg t s0 s1 s2 s3 %s ID KID RM_ID chk\n'%str(DS).replace(' ',''))
    w('end %s\n#print axioms %s.ident\n'%(ns,ns))
import os; print('LEAN_WRITTEN',out,os.path.getsize(out),'bytes (%.0fs)'%(time.time()-t0),flush=True)
def cvt(o):
    if isinstance(o,ZP): return [int(x) for x in o.coeffs()]
    if isinstance(o,dict): return {k_:cvt(v) for k_,v in o.items()}
    if isinstance(o,(list,tuple)): return type(o)(cvt(v) for v in o)
    if isinstance(o,QP): return [(int(x.p),int(x.q)) for x in o.coeffs()]
    if isinstance(o,Q): return (int(o.p),int(o.q))
    return o
pickle.dump(cvt(dict(cc=cc,WL=WL,Fh=Fh,VOLh=VOLh,EPSh=EPSh,bH=bH,zH=zH,gH=gH,MH=MH,rhoH=rhoH,G1H=G1H,G2H=G2H,L=L,dF=dF,BB=BB,
                 SHIFT=SH,Et=A['Et'],EF=A['EF'],EW=A['EW'],Dt=Dt,f={k_:(int(v.p),int(v.q)) for k_,v in f.items()},dims=(dW,dF,dV_,dE_,db,dz,dr,dG1,dG2,dg,dM))),
            open(out.replace('.lean','_data.pkl'),'wb'))
