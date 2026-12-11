# phi formula decomposed linearly in the SDP's W2 variables: pf = pf_SC + sum P1_ij pfP_ij + sum J_ij pfJ_ij + kap*pfK
# usage: python3 phi_lin.py <any pkl for LN/SC/cD/BOX/Q2m...> t1,t2,...   -> <pkl>_philin.json
import sys, os, json
ts=sys.argv[2].split(','); sys.argv=sys.argv[:2]; os.environ.setdefault('F1','0,0,0,0')
exec(open('nh_pv.py').read().split("W3c=-(a3*a3*L3d")[0])
SD=sum((Cap[q]*s[q] for q in range(4)),zero)
pieces={'SC':(SC*sum((M0s[i]*Q0[i][j]*M0s[j] for i in range(4) for j in range(4)),zero),zero)}
for i in range(4):
    for j in range(i,4): pieces['P%d%d'%(i,j)]=((1 if i==j else 2)*rho*s[i]*s[j],zero)
for i in range(2):
    for j in range(i,2): pieces['J%d%d'%(i,j)]=((1 if i==j else 2)*w[i]*w[j],zero)
pieces['K']=(zero,(Cap[0]*s[0])**2*SD*uo)
w00,w01,w02,w03=wr[0]; w10,w11,w12,w13=wr[1]
det=w00*w13-w03*w10
out={}
for tq in ts:
    t=Q(*Fr(tq).limit_denominator(10**9).as_integer_ratio()); pp=(t-dI)/((t+1)*(t+k)); VV=t*pp; sub={'p':pp,'V':VV}
    def e_(P_): d_=P_.subs(sub).to_dict(); return Q(list(d_.values())[0]) if d_ else Q(0)
    sub['uo']=1/e_(U0); sub['ia']=1/e_(a1)**2; sub['id']=1/e_(det)
    Ast=[x.subs(sub) for x in As]; Fst=[x.subs(sub) for x in Fs]
    a1t=e_(a1); a3t=e_(a3); iat=sub['ia']; idv=sub['id']
    wt=[[e_(x) for x in r_] for r_ in wr]; dett=e_(det)
    r00=-wt[0][1]*s[1]-wt[0][2]*s[2]; r10=-wt[1][1]*s[1]-wt[1][2]*s[2]
    adj=[wt[1][3]*r00-wt[0][3]*r10, dett*s[1], dett*s[2], -wt[1][0]*r00+wt[0][0]*r10]
    L=lambda cf: sum((cf.derivative(q)*Ast[q] for q in range(4)),zero)
    dt_=lambda P_: sum((P_.derivative(q)*Fst[q] for q in range(4)),zero)
    res={}
    for nm,(W2p,volp) in pieces.items():
        dc=sdeg(-dt_(W2p.subs(sub)),3)-volp.subs(sub)
        L1=L(dc); L3=L(L(L1)); W3=-(a3t*a3t*L3+10*a1t*a3t*L1)*iat*Q(1,9)
        Wp=W3.compose(*adj,*G[4:])*idv**3
        d_=Wp.to_dict(); res[nm]=[float(d_.get(m+(0,)*(NG-4),0)) for m in [(0,3,0,0),(0,2,1,0),(0,1,2,0),(0,0,3,0)]]
    out[tq]=res; print(tq,res['SC'],res['K'],flush=True)
json.dump(out,open(sys.argv[1].replace('.pkl','')+'_philin.json','w'))
