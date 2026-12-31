# independent check: (1) every witness, (2) every rejection by a differently organised search
import sys,re,time
from multiprocessing import Pool
d=sys.argv[1]; A=list(map(int,sys.argv[2].split(',')))
def wit():
    n=len(A);cnt=0
    for S,l in enumerate(open(d+'/wit.txt')):
        s=1
        for e in map(int,l.split()):
            assert e>0; s|=s<<e
        assert all((s>>a&1)==(S>>i&1) for i,a in enumerate(A)),(S,l); cnt+=1
    assert cnt==2**n; return cnt
def refute(job):
    """True iff no multiset hits exactly S among prev+[c]. Branch on the smallest unmet need r:
    some new part e<=r must be present; after trying e, forbid further copies of e."""
    c,S=job; prev=[a for a in A if a<c]; assert set(S)<=set(prev)
    full=(2<<c)-1; need=sum(1<<x for x in S); bad=sum(1<<x for x in prev+[c] if x not in S)
    seen=set(); mx=max(S); t0=time.time()
    def go(s,forb):
        miss=need&~s
        if not miss: return True
        if (s,forb) in seen: return False
        seen.add((s,forb))
        ok=[]
        for e in range(1,mx+1):
            if not forb>>e&1:
                t=(s|s<<e)&full
                if t&bad: forb|=1<<e   # stays impossible as s grows
                else: ok.append((e,t))
        r=(miss&-miss).bit_length()-1
        # over-approximation of reachable sums
        u=s
        for e,_ in ok:
            k=e
            while k<=mx: u|=u<<k; k*=2
            u&=full
        if need&~u: return False
        for e,t in ok:
            if e>r: break
            if t!=s and go(t,forb): return True
            forb|=1<<e
        return False
    sys.setrecursionlimit(10000)
    return c,S,not go(1,0),len(seen),time.time()-t0
if __name__=='__main__':
    t=time.time(); print('witnesses ok',wit(),time.time()-t,flush=True)
    jobs=[]
    for l in open(d+'/log.txt'):
        m=re.match(r'reject n=\d+ c=(\d+) S=([\d,]*)',l); c=int(m[1])
        if c<A[-1]: jobs.append((c,[int(x) for x in m[2].split(',') if x]))
    assert sorted([c for c,_ in jobs]+A)==list(range(1,A[-1]+1))
    with Pool(2) as p:
        bad=0;slow=0;n=0
        for c,S,ok,k,dt in p.imap_unordered(refute,jobs):
            n+=1; slow=max(slow,dt)
            if not ok: bad+=1; print('NOT REFUTED',c,S)
    print('rejections checked',n,'failed',bad,'slowest',round(slow,1),'total',time.time()-t)
