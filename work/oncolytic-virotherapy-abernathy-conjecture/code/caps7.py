# NUMERICS: cap iteration with the new cut C7: I' <= F - g*lam*I*(I - i0(lam)) - dI*I  (uses C5: E >= lam(I-i0)).
import math, sys
dI=3.22581; c=13579.6; dE=1.12903; al=30.1451; dV=7.41935; g=1.0
LAMS=[1,3,10,30,100,300,1000,3000,10000]
def caps7(a,b,pad=2e-4,it=200,verbose=False):
    Uc=1-a/dV+pad; Ic=1.0001
    for k in range(it):
        Vc=(b+al*dI*Ic)/dV+1e-6; F=Uc*Vc
        best=Ic
        for lam in LAMS:
            if dE*lam>=c: continue
            i0=lam*F/(c-dE*lam)
            A=g*lam; B=-(g*lam*i0-dI); C=-F   # A I^2 + B I + C = 0, I' <= -(A I^2 + B I + C)
            r=(-B+math.sqrt(B*B-4*A*C))/(2*A)
            best=min(best,r)
        if verbose and k<8: print(k,'Ic %.5g Vc %.4g'%(Ic,Vc))
        if abs(best-Ic)<1e-12: break
        Ic=best
    Vc=(b+al*dI*Ic)/dV+1e-6
    return Uc,Ic,Vc,k
def _demo():
  for N in [7,6.4,6,5,4,3,2,1,0.5,0.1,0.01,0.001]:
    Uc,Ic,Vc,k=caps7(N,N)
    print('N=%g  Uc %.4f  Ic %.5f  Vc %.4f  (iters %d)   [C6 chain Z* would be %s]'%(N,Uc,Ic,Vc,k, 'diverge' if Uc*al*dI/(dV*2*dE)>=1 else '%.4f'%(Uc*N/(dV*2*dE)/(1-Uc*al*dI/(dV*2*dE)))))
def capsnew(a,b):
    Uc,Ic,Vc,k=caps7(a,b)
    Ic*=1.004; Vc=(b+al*dI*Ic)/dV*1.0005
    Zc=Uc*Vc/(2*dE)*1.004; Ec=math.sqrt(2*c*Zc)*1.001
    return [Uc,Ic,Ec,Vc,Zc]
if __name__=='__main__' and len(sys.argv)>1:
    a,b=map(float,sys.argv[1].split(','))
    print(','.join('%.6g'%x for x in capsnew(a,b)))
