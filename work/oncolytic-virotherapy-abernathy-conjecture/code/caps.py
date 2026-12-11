import sys, math
dI=3.22581; c=13579.6; dE=1.12903; al=30.1451; dV=7.41935
def caps(a,b,padU=2e-4,padZ=1.004):
    Uc=1-a/dV+padU; k=Uc*al*dI/(dV*2*dE)
    if k>=1: return None
    Z=Uc*b/(dV*2*dE)/(1-k)*padZ
    Vc=(b+al*dI*Z)/dV*1.0005; Ec=math.sqrt(2*c*Z)*1.001
    return [Uc,Z,Ec,Vc,Z]
if __name__=='__main__':
    a,b=map(float,sys.argv[1].split(','))
    print(','.join('%.6g'%x for x in caps(a,b)))
