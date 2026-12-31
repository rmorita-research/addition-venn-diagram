#!/usr/bin/env python3
"""Generate A402167/Data.lean, A402167/Fill/*, A402167/Reject/* and A402167/Main.lean.

usage: generate.py WITNESSES REJECTIONS
  WITNESSES   output file of search/a402167.cpp for 23 terms (line S = multiset for region S)
  REJECTIONS  lines "reject n=.. c=.. S=.." from the search log

Nothing here has to be trusted: Lean's kernel checks everything that is generated.
"""
import itertools, pathlib, re, sys
sys.setrecursionlimit(10000)
ROOT = pathlib.Path(__file__).resolve().parents[1] / "A402167"
A = [1, 2, 3, 6, 7, 11, 16, 20, 25, 33, 42, 52, 78, 86, 113, 123, 158, 212, 247, 255, 398, 478, 496]

def cert(c,S):
    prev=[a for a in A if a<c]; full=(2<<c)-1
    need=sum(1<<x for x in S); bad=sum(1<<x for x in prev+[c] if x not in S); mx=max(S)
    def go(s,P):
        assert need&~s
        P=[e for e in P if not (s<<e)&bad]
        u=s&full
        for e in P:
            k=e
            while k<=c: u|=(u<<k)&full; k*=2
        if need&~u: return ('u',u)
        best=None
        for r in S:
            if s>>r&1: continue
            o=[e for e in P if e<=r and u>>(r-e)&1 and (s|s<<e)&full!=s&full]
            if best is None or len(o)<len(best): best=o
        useless=[e for e in P if (s|s<<e)&full==s&full]
        e=max(best)
        return ('b',e,go(s|s<<e,P),go(s,[x for x in P if x!=e]))
    return go(1,list(range(1,c+1)))
def size(t): return 1 if t[0]=='u' else 1+size(t[2])+size(t[3])
def jobs():
    for l in open(sys.argv[2]):
        m=re.match(r'reject n=\d+ c=(\d+) S=([\d,]*)',l)
        c=int(m[1])
        if c<A[-1]: yield c,[int(x) for x in m[2].split(',') if x]

D = str(ROOT) + '/'
def num(x): return hex(x)
def ct(t): return f'.u {num(t[1])}' if t[0]=='u' else f'.b {t[1]} ({ct(t[2])}) ({ct(t[3])})'
def enc(lines):
    d=0;sh=0;out=[]
    v=[]
    for l in lines: v+= [int(x) for x in l.split()]+[0]
    d=0
    for x in reversed(v): d=d<<9|x
    return num(d)
LEAF,CHUNK,FILE=6,12,16   # log2 regions per literal, theorem, file
N=22
bits=A[:N][::-1]
def tree(ls,k):
    if k==LEAF: return f'.l {enc(ls)}'
    h=len(ls)//2; return f'.n ({tree(ls[:h],k-1)}) ({tree(ls[h:],k-1)})'
AM=sum(1<<a for a in A[:23])
def tgt(i,k): return sum(1<<A[k+j] for j in range(N-k) if i>>j&1)
def chunk(i,ls):
    hi=bits[N-CHUNK:N-LEAF];lo=bits[N-LEAF:]
    return f'theorem c{i} : Cov amask {bits[N-CHUNK:]} {num(tgt(i,CHUNK))} :=\n  Tree.ok_sound (low := {lo}) ({tree(ls,CHUNK)}) {hi} _ (by decide +kernel)\n'
L=A[:23]
open(D+'Data.lean','w').write(f'''module

public import A402167.Checker

@[expose] public section

/-! # The 23 claimed terms -/
namespace A402167

/-- a(1), …, a(23) of OEIS A402167; the last nine are new. -/
def known : List ℕ := {L}

/-- Bit mask of `known`. -/
abbrev amask : ℕ := {num(AM)}

/-- The known terms below `c`. -/
def prevOf (c : ℕ) : List ℕ := known.filter fun x => Nat.blt x c

/-- The candidate `c` is rejected. -/
def Rej (c : ℕ) : Prop := ¬ Complete (insert c (prevOf c).toFinset)

end A402167
''')
H='module\n\npublic import A402167.Data\n\npublic section\nset_option maxRecDepth 100000\nset_option linter.all false\nnamespace A402167\n'
for d in ('Fill', 'Reject'): (ROOT / d).mkdir(exist_ok=True)
def comb(i,k,base,name):
    if k==base: return name(i)
    return f'(Cov.node {comb(2*i,k-1,base,name)} {comb(2*i+1,k-1,base,name)} : Cov amask {bits[N-k:]} {num(tgt(i,k))})'
js=list(jobs()); js.sort(key=lambda j:-size(cert(*j)))
NR=24; B=[[] for _ in range(NR)]
for i,j in enumerate(js): B[i%NR].append(j)
for i,b in enumerate(B):
    open(D+f'Reject/R{i}.lean','w').write(H+''.join(f'theorem r{c} : Rej {c} :=\n  rejOK_sound (prev := {[a for a in A if a<c]}) (c := {c}) (S := {S}) (t := {ct(cert(c,S))}) (by decide +kernel)\n' for c,S in sorted(b))+'end A402167\n')
f=open(sys.argv[1])
for j in range(1<<(N-FILE)):
    o=[H]
    for q in range(16): o.append(chunk(16*j+q,[next(f) for _ in range(4096)]))
    o.append(f'theorem f{j} : Cov amask {bits[N-FILE:]} {num(tgt(j,FILE))} :=\n  {comb(j,FILE,CHUNK,lambda i:f"c{i}")}\nend A402167\n')
    open(D+f'Fill/F{j}.lean','w').write(''.join(o))
imp=''.join(f'public import A402167.Fill.F{j}\n' for j in range(64))+''.join(f'public import A402167.Reject.R{i}\n' for i in range(NR))
cases=''.join('  · exact absurd (by decide) h2\n' if c in L else f'  · exact r{c}\n' for c in range(1,496))
open(D+'Main.lean','w').write('module\n\n'+imp+f'''
public section

/-! # Main theorem: a(1), …, a(23) of OEIS A402167 -/
set_option maxRecDepth 100000
namespace A402167

theorem cov_all : Cov amask {bits} 0 :=
  {comb(0,N,FILE,lambda i:f"f{i}")}

theorem known_complete : Complete known.toFinset := by
  have h := complete_of_cov (l := {bits}) (c := 496) (by decide) (by decide)
    (show Cov (maskOf _) _ 0 from (by decide +kernel : amask = maskOf (496 :: {bits})) ▸ cov_all)
  have e : known.toFinset = insert 496 (List.toFinset {bits}) := by decide +kernel
  rw [e]; exact h

theorem rejected (c : ℕ) (h0 : 0 < c) (h1 : c < 496) (h2 : c ∉ known) : Rej c := by
  interval_cases c
{cases}
/-- `a` takes the claimed values. Index 0 here is index 1 in the OEIS. -/
theorem greedy_values {{a : ℕ → ℕ}} (ha : IsGreedy a) : ∀ n < 23, a n = known.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have ih' : ∀ i < n, a i = known.getD i 0 := fun i hi => ih i hi (by omega)
    have himg : (Finset.range n).image a = (Finset.range n).image (known.getD · 0) :=
      Finset.image_congr fun i hi => ih' i (by simpa using hi)
    have hlt : (∀ i < n, a i < known.getD n 0) := by
      intro i hi; rw [ih' i hi]
      have : ∀ n < 23, ∀ i < n, known.getD i 0 < known.getD n 0 := by decide +kernel
      exact this n hn i hi
    have h1 := (ha n).2 (show known.getD n 0 ∈ _ from ⟨by
        have : ∀ n < 23, 0 < known.getD n 0 := by decide +kernel
        exact this n hn, hlt, known_complete.mono (by
        rw [himg]
        have : ∀ n < 23, insert (known.getD n 0) ((Finset.range n).image (known.getD · 0)) ⊆
          known.toFinset := by decide +kernel
        exact this n hn)⟩)
    refine le_antisymm h1 (not_lt.1 fun h => ?_)
    obtain ⟨g0, g1, g2⟩ := (ha n).1
    -- the known terms below `a n` are exactly the first `n`
    have key : ∀ n ∈ List.range 23, ∀ c ∈ List.range (known.getD n 0),
        (∀ i ∈ List.range n, known.getD i 0 < c) →
        (c ∉ known ∧ c < 496) ∧
          (prevOf c).toFinset = (Finset.range n).image (known.getD · 0) := by
      decide +kernel
    obtain ⟨⟨k1, k3⟩, k2⟩ := key n (List.mem_range.2 hn) (a n) (List.mem_range.2 h) fun i hi => by
      have hi := List.mem_range.1 hi
      rw [← ih' i hi]; exact g1 i hi
    refine rejected (a n) g0 k3 k1 ?_
    rw [k2, ← himg]; exact g2

/-- The greedy sequence exists and is unique. -/
theorem existsUnique_greedy : ∃! a : ℕ → ℕ, IsGreedy a := by
  obtain ⟨a, ha⟩ := exists_greedy
  exact ⟨a, ha, fun b hb => hb.unique ha⟩

/-- **OEIS A402167**, first 23 terms (index 0 here is index 1 in the OEIS). -/
theorem first_terms {{a : ℕ → ℕ}} (ha : IsGreedy a) : (List.range 23).map a =
    [1, 2, 3, 6, 7, 11, 16, 20, 25, 33, 42, 52, 78, 86, 113, 123, 158, 212, 247, 255, 398, 478,
      496] := by
  have h : (List.range 23).map a = (List.range 23).map (known.getD · 0) :=
    List.map_congr_left fun i hi => greedy_values ha i (List.mem_range.1 hi)
  rw [h]; decide +kernel

end A402167
''')
