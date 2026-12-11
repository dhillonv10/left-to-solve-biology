s=open('gen_lean_interval_main4.py').read()
def rep(old,new,cnt=1):
    global s
    assert s.count(old)==cnt,(old[:70],s.count(old)); s=s.replace(old,new)
def rep_last(old,new):
    global s
    i=s.rfind(old); assert i>=0; s=s[:i]+new+s[i+len(old):]
rep("iv=sys.argv[1]; tag='K'+","iv=sys.argv[1]; siv=sys.argv[2]; SOUT=sys.argv[3]; STAG='S'+SOUT+'_'+siv.replace(',','_').replace('.','p'); tag='F'+")
rep("'../results/intervald4_%s.pkl'","'../results/intervalfm_%s.pkl'")
rep("'../results/exact_intervald4_%s.pkl'","'../results/exact_intervalfm_%s.pkl'")
rep("# ---------- C7 chain\n",open('mmf_part1.txt').read())
rep("print('C7 chain length',len(chain))\nassert 1-a/dV+R(2,10**5)<=UC and (b+al*dI*IC)/dV+R(1,10**6)<=VC and UC*VC/(2*dE)+R(1,10**6)<=ZC and 2*c*ZC<=EC**2",
    "print('C7 chain length',len(chain))\nassert 1-a/dV+R(2,10**5)<=UC and (b+al*dI*IC)/dV+R(1,10**6)<=VC and UC*VC/(2*dE)+R(1,10**6)<=ZC and 2*c*ZC<=EC**2\nCAPS0=(UC,IC,EC,VC,ZC)")
rep("import «IGen4»\n","import «IGen4»\nimport «StageAux»\nimport «{STAG}»\n")
rep('o.append(f"""set_option maxHeartbeats 4000000 in\ntheorem region (n','o.append(f"""set_option maxHeartbeats 4000000 in\ntheorem region0 (n')
rep("# ---------- G equations and key_x\n",open('mmf_part2.txt').read())
rep_last('f"(r5 : V ≤ (n + α * δI * {L(IC)}) / δV + 1 / 1000000)"','f"(r5 : V ≤ {L(VC)})"')
rep("(r5 : V ≤ (n + α * δI * {L(IC)}) / δV + 1 / 1000000) (rI : I ≤ {L(IC)})","(r5 : V ≤ {L(VC)}) (rI : I ≤ {L(IC)})")
open('gen_lean_main_final.py','w').write(s); print('written')
