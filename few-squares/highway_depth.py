# the steady highway: how long ago was a square visited that is read again; how far does the ant go back and ahead
DX=[0,1,0,-1];DY=[1,0,-1,0]
black=set();last={};x=y=d=0;T=20000;gaps={};pos=[]
for t in range(T):
    p=(x,y);pos.append(p)
    if t>=12000:
        g=t-last[p] if p in last else None
        gaps[(t%104,g)]=gaps.get((t%104,g),0)+1
    last[p]=t
    if p in black: black.discard(p);d=(d-1)%4
    else: black.add(p);d=(d+1)%4
    x+=DX[d];y+=DY[d]
gs=sorted({g for (_,g) in gaps if g is not None})
print('phases',len({k for k,_ in gaps}),'kinds',len(gaps),'new per period',sum(1 for (_,g) in gaps if g is None),'longest gap',gs[-1],'largest ones',gs[-8:])
v=[-(a+b) for a,b in pos]
back=max(max(v[12000:t+1])-v[t] for t in range(12500,16000,1)) if False else None
top=-10**9;b=0
for t in range(12000,T):
    top=max(top,v[t]);b=max(b,top-v[t])
print('back',b)
# rounds: how many whole stretches of 312 steps before a moment suffice: for every phase s after the stretch the read square was visited inside of it or never
bad=0
for t in range(13000,13104):
    for s in range(0,3000):
        g=[k for (ph,k) in gaps if ph==(t+s)%104][0]
        if g is not None and t+s-g<t-312: bad+=1
print('reads that look further back than the stretch:',bad)
