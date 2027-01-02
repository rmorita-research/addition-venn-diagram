# The greedy addition Venn diagram (OEIS A402167): 23 terms and growth, proved in Lean

This Lean 4 / Mathlib project proves the first 23 terms of
[OEIS A402167](https://oeis.org/A402167), and lower and upper bounds on how fast the sequence grows:

> 1, 2, 3, 6, 7, 11, 16, 20, 25, 33, 42, 52, 78, 86, **113, 123, 158, 212, 247, 255, 398, 478, 496**

The sequence is due to Gordon Hamilton. The OEIS entry listed 14 terms (up to 86) on
31 December 2026. The nine terms in bold were computed in this project.

## The problem

For positive integers `a₁ < … < aₙ`, ask of a multiset of positive integers the `n` questions
"Do one or more elements of the multiset sum to `aₖ`?". The answers place the multiset in one of
`2^n` regions of a Venn diagram. In the greedy sequence, `a(n)` is the least integer greater than
`a(n-1)` such that all `2^n` regions can be filled.

For example `a(4)` is not 4: no multiset has sub-sums 1 and 3 but neither 2 nor 4.

## Results (statements in [`Challenge.lean`](Challenge.lean))

| Lean name | Statement |
| --- | --- |
| `A402167.existsUnique_greedy` | exactly one sequence satisfies the greedy definition |
| `A402167.first_terms` | its first 23 terms are the numbers above |
| `A402167.greedy_superlinear` | `a(n) / n → ∞` |
| `A402167.greedy_golden` | if `β < φ = (1 + √5)/2 = 1.618…`, then `a(n) > n^β` for infinitely many `n` |
| `A402167.greedy_exponent_two` | if `β < 2`, then `a(n) > n^β` for infinitely many `n` |
| `A402167.greedy_all_n` | if `r ≥ 1` and `n - 1 ≥ 2^(8r²)`, then `r (n - 1) ≤ 6 a(n)`; so `a(n) ≥ c n √(log n)` for some `c > 0` and every large `n` |
| `A402167.greedy_lower` | if `r ≥ 1` and `n - 1 ≥ 4 (r+1)^(r+2)`, then `r (n - 1) ≤ 6 a(n)`; so `a(n) ≥ c n log n / log log n` for some `c > 0` and every large `n` |
| `A402167.greedy_upper` | `a(n) + 1 ≤ 2 · 1.81^(n-1)` for every `n` |
| `A402167.greedy_progression` | an arithmetic progression with difference `h ≥ 1` among the terms (not necessarily consecutive ones) has at most `3 (2h-1)^(2h-2)` terms |
| `A402167.greedy_lower_of_ratio` | *conditional:* if `a(i+1) ≤ R a(i)` for all `i`, then `r (n - 1) ≤ 6 a(n)` whenever `r ≥ 1` and `n - 1 ≥ 7 (R+1) (r+1)³ (R+1)^r`; so `a(n) ≥ c n log n` for every large `n`, with `c > 0` depending on `R` |
| `A402167.all_n_of_poly` | if `a(n) ≤ n^C` for every large `n`, with `C ≥ 1`, then `a(n) > n^β` for every large `n` and every `β < 1 + 1/C` |
| `A402167.complete_exponent_two` | for every increasing sequence with complete prefixes (defined below): if `β < 2`, then `a(n) > n^β` for infinitely many `n` |
| `A402167.no_general_bound` | for each `w(n) → ∞`, some increasing sequence with complete prefixes has `a(n) ≤ n w(n)` infinitely often |

Call a finite set *complete* if all regions of its diagram can be filled. The first theorems on growth need
little of the greedy rule: `greedy_superlinear` and `greedy_golden` hold for every increasing sequence whose
finite prefixes are all complete (`superlinear`, `golden`). In that form they extend two theorems
of Erdős (1962) on sum-free sequences, with the same exponent; see [Related work](#related-work).
`complete_exponent_two` raises the exponent of `golden` from `φ` to 2, for the same class of sequences, and
`greedy_exponent_two` is its case A402167; `greedy_golden` is kept because it was published first. For sum-free
sequences a stronger bound was known (Łuczak and Schoen, see [Related work](#related-work)); their examples of
sum-free sequences also show that the exponent 2 cannot be raised for the whole class. For A402167 itself we do not
know whether it can. (Here *complete* refers to the Venn diagram; it is not the "complete sequences" of additive
number theory, whose subset sums contain all large integers.) Also, `all_n_of_poly` is stated for such sequences.
By `no_general_bound`, a power bound `n^β` with `β > 1` for every large `n` fails for such sequences in
general, so proving one for A402167 needs more of the greedy rule.
`greedy_all_n` uses completeness and the bound `a(n) ≤ 2^(n-1)`, which comes from the greedy rule. Its
constants are weak: it says nothing beyond `a(n) ≥ n` until `r = 7`, that is `n > 2^392`.
`greedy_lower` is stronger and implies it; `greedy_all_n` is kept because it was published first. The new bound
becomes better than `a(n) ≥ n` at `r = 7`, that is for `n` above about `5.4 · 10^8`.
`greedy_lower`, `greedy_upper` and `greedy_progression` use the greedy rule in an essential way. In
`greedy_lower_of_ratio` the hypothesis on the ratio takes the place of the greedy step; apart from complete
prefixes, its proof uses the greedy rule only through `a(1) = 1`.

The table uses the OEIS index, `a(1) = 1`. In Lean, sequences are indexed from 0.

**Not known to us:**

* whether the sequence grows exponentially. The bounds proved here, of order `n log n / log log n` from below and
  `1.81^n` from above (and `n^β`, `β < 2`, infinitely often), leave this open; so a polynomial upper bound is not known either, nor whether
  `a(n) > n^β` for every large `n` with some `β > 1`;
* whether the ratio `a(n+1)/a(n)` is bounded, which is the hypothesis of `greedy_lower_of_ratio`. Among the 23 terms
  its largest value is 2;
* a formula for the terms.

The 24th term is not determined: our search rejected 497 to 503, which is not part of the
Lean proof, and did not decide 504.

## How the terms are proved

1. **Criterion** ([`Defs.lean`](A402167/Defs.lean)). A candidate `c` above all earlier terms is
   accepted when every region of the *previous* diagram can be filled without making `c`; adding `c`
   itself as a part fills the other half. This is the criterion in the comment of the OEIS entry.
2. **Accepted terms** (`A402167/Fill/`). For the diagram of all 23 terms, the files store one multiset for
   each of the `2^22 = 4,194,304` regions that avoid 496. Smaller diagrams follow by restriction.
3. **Rejected numbers** (`A402167/Reject/`). For each of the 473 numbers below 496 that are not
   terms, the files store a region that cannot be filled and a refutation tree. A node of the tree
   splits on whether a further part `e` is used. A leaf gives a set of sums that contains
   everything still reachable but misses a required value.
4. **Checkers** ([`Checker.lean`](A402167/Checker.lean)). Two small checkers read this data and are
   proved sound. Subset sums are kept as the binary digits of a natural number.
5. **Assembly** ([`Main.lean`](A402167/Main.lean)).

All computation is done by Lean's kernel (`decide +kernel`); `native_decide` is not used. The only
axioms are `propext`, `Classical.choice` and `Quot.sound`.

## How the growth theorems are proved

([`Growth.lean`](A402167/Growth.lean), [`GrowthAll.lean`](A402167/GrowthAll.lean),
[`Progression.lean`](A402167/Progression.lean), [`Ratio.lean`](A402167/Ratio.lean), [`Upper.lean`](A402167/Upper.lean),
[`ExponentTwo.lean`](A402167/ExponentTwo.lean))

1. **Many parts are needed.** Some region of the diagram of the small terms can only be filled with
   more than `r` parts. For the first two theorems this follows by counting multisets; for
   `greedy_all_n` it follows from a count based on linear independence (`needs_many_rank`).
2. **Sparseness lemma.** Let `Q` be the set of sub-sums of small parts `p₁, …, p_q`, and let `Y ⊆ [1, m]`. If each
   `y ∈ Y` lies in a translate of `Q` that contains no other point of `Y`, then
   `|Y| (q + 2) ≤ 2 (m + Σ pᵢ)`.
3. **Counting.** Fix a region from step 1 and combine it with every set of large terms. Multisets that
   use the same small parts shatter only sets `Y` as in step 2. The Sauer–Shelah lemma (in Mathlib)
   then bounds the number of large terms up to `m`.
4. The theorems follow by choosing the cut between small and large terms. For `no_general_bound`, a
   complete set stays complete after adding `L(t+1), …, L(2t)` for a suitable `L` and every `t`.
5. **Few parts force a small range** (`range_of_few`, due to ChatGPT). If every region of the diagram of the terms up
   to `L` can be filled with at most `K` parts, then, by the greedy rule, each term up to `L` is followed by a
   term at most `K` times as large, plus 1. Take a multiset that makes all terms up to `L`, and repeatedly pick a term just above the sum of the
   parts chosen so far; each such term needs a further part. This would give `K + 1` parts unless `L < (K+1)^K`. Used in
   step 1, it gives `greedy_lower`. If the ratio of consecutive terms is at most `R`, the bound
   becomes `L < (R+1)^K`, which gives `greedy_lower_of_ratio`.
6. **Progressions** (`greedy_progression`, due to ChatGPT). Suppose a multiset makes the middle term of a long
   progression with difference `h`, but none of the nearest `L` terms of it on either side. Among any `h` parts of size at most `L` some have a sum divisible by `h`, and
   adding or removing them would make another term. So there are at most `2h - 2` parts of size at most `L`, and `range_of_few`
   applies.
7. **Exponent 2** (`complete_exponent_two`, in [`E2/`](A402167/E2) and [`W/`](A402167/W); for who contributed what
   see [Authorship](#authorship-and-ai-use)). Suppose `a(n) ≤ n^β` for every large `n`, with `β < 2`. Cut the terms
   into blocks `a(2^k), …, a(2^(k+1) − 1)`. By counting, each late block has a subset `T_k` that no set with period at
   most `k` cuts out of the block, and that can only be produced by multisets with more than `2^k / (8k + 12)`
   distinct part values up to `a(2^(k+1))`. By compactness, one multiset, possibly infinite, fills the region formed
   by all the `T_k` in the diagram of the whole sequence. Its distinct part values `p₁ < p₂ < …` satisfy `p_n ≤ n^c`
   for some `c < 2`. An arithmetic-progression theorem for subset sums then shows that the signed sub-sums of the part
   values, for every choice of signs with finitely many minus signs, contain all large multiples of some `D`
   (Lemma 3, a signed form of Theorem 2 of Łuczak and Schoen). Starting from any sum of the multiset, one may remove
   parts that it uses and add parts that it does not use; so the set of sums of the multiset is eventually periodic
   (Lemma 4). This contradicts the choice of `T_k` for large `k`.
   The progression theorem used is weak: for `1/2 < g < 1` and every large `N`, if `E ⊆ [1, N]` has at least `N^g`
   elements, then the sub-sums of `E` contain `(k+j) d` for `j = 0, …, 4N`, with `1 ≤ d ≤ N^(1−g/2)` (`weakAP_lt`;
   `weakAP_all` covers every `g > 1/2`, with `d ≤ N^(1−η)` for some `η > 0`).
   Its proof is elementary (pairing close elements, doubling the length in boxes, a reserve that fills all residues,
   and a short representation in a cyclic group); it replaces a theorem of Sárközy that the first hand proof used.
   The files in `E2/` also contain a version with Sárközy's theorem as an explicit hypothesis (`Sarkozy`,
   `exponent_two`); `complete_exponent_two` does not use it. The steps that join progressions from different
   blocks are variants of Fact 5 and Lemma 6 of Łuczak and Schoen.
8. **Upper bound** (`greedy_upper`, case analysis due to ChatGPT). If every region can be filled with total at most
   `U`, then `U + 1` cannot be made, so the next term is at most `U + 1`. The total is bounded by cases: which of the
   three largest terms lie in the region, and how far apart the four largest are.

## Building

```text
lake exe cache get
lake build                        # about 20 minutes on 4 cores
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh    # needs bubblewrap
```

The Lean toolchain is `leanprover/lean4:v4.37.1` with Mathlib `v4.37.1`.

## Search code

* `search/a402167.cpp`: the search. Build with `g++ -O3 -march=native -pthread`; the arguments are
  the number of terms, the number of threads and the witness output file.
  It also writes a log, `log2.txt`.
* `search/check.py`: a second check of the search output, written separately in Python. Its arguments are a
  folder and the comma-separated terms. The folder must hold the witness file as `wit.txt` and the
  `reject` lines of the log for numbers below the last term as `log.txt`.
* `search/rejections.txt`: for each rejected number, a region that cannot be filled. The last seven
  lines (497 to 503) concern the 24th term and are not part of the Lean proof.
* `generate/generate.py`: turns the search output into the Lean data files.

None of this has to be trusted, since Lean checks the generated data. The witness file itself is not included.

## Related work

We found no earlier computation of the new terms, and no earlier proof of the growth theorems for A402167
or for sequences with complete prefixes. Close results for sum-free sequences are older; see the first item below. (Search
on 31 December 2026: OEIS, SeqFan, Palomar, Hexagon, arXiv, zbMATH, Crossref, GitHub,
the literature on sum-free sequences and the web. For the four theorems added on 1 January 2027 we searched
OEIS, GitHub, zbMATH, Crossref and the web again, and found no earlier proof; likewise on 2 January 2027 (twice, the second time
also the Erdős problems site and its forum) for exponent 2 for sequences with complete prefixes.) That search cannot rule one out. A program for the sequence by Sean A. Irvine exists in the joeis project; we found no
values published from it. We have not read the works below
in full.

* **Sum-free sequences in the sense of Erdős** (no term is a sum of distinct smaller terms). Every such
  sequence has complete prefixes: the region `S` is filled by `S` itself. For these sequences P. Erdős proved
  in 1962 that the density is zero and that `A(x) < x^γ` for arbitrarily large `x` whenever `γ > (√5 − 1)/2`,
  where `A(x)` counts the terms up to `x` (Mat. Lapok 13 (1962), 28–38, in Hungarian; see J.-M. Deshouillers,
  P. Erdős and G. Melfi, *On a question about sum-free sequences*
  ([1999](https://doi.org/10.1016/S0012-365X(98)00322-7)), Theorems 1 and 2). In terms of the `n`-th term these
  say that `a(n)/n → ∞` and that `a(n) > n^β` infinitely often for `β < φ`. So `superlinear` and `golden` extend
  these two theorems, with the same exponent, from sum-free sequences to all increasing sequences with
  complete prefixes, and the sparseness lemma is an argument of the same kind as Erdős's disjoint
  translates. A402167 is not sum-free (`3 = 1 + 2`), so the earlier theorems do not apply to it.
  For sum-free sequences more is known: T. Łuczak and T. Schoen, *On the maximal density of sum-free sets*
  ([2000](https://doi.org/10.4064/aa-95-3-225-229)), proved `A(n) ≤ 403 √(n log n)` for infinitely many `n`,
  and constructed sum-free sequences with `A(n) ≥ n^(1/2) (log n)^(−1/2−ε)` for every large `n`. In terms of the
  `n`-th term their bound gives `a(n) ≥ c n² / log n` infinitely often, which is stronger than `complete_exponent_two`
  for sum-free sequences. S. Korsky noted on the Erdős problems forum
  ([problem 876](https://www.erdosproblems.com/876), comment of 23 June 2026, credited there to GPT-5.5) that
  results of D. Conlon, J. Fox and H. T. Pham, *Subset sums, completeness and colorings*
  ([arXiv:2104.14766](https://arxiv.org/abs/2104.14766)), remove the logarithm: `A(x) ≤ C √x` for infinitely many `x`;
  we have not checked this. `complete_exponent_two` extends exponent 2, in the weaker form `n^β` for every `β < 2`,
  to all sequences with complete prefixes, including A402167. Their Theorem 3 is this bound. It follows in a few lines from their
  Theorem 2: if `A(n) > 402 √(n log n)` for every large `n`, then all multiples of some `d₀` are subset sums of `A`.
  Theorem 2 strengthens a theorem of J. Folkman, *On the representation of integers as sums of distinct terms from a
  fixed sequence* ([1966](https://doi.org/10.4153/CJM-1966-065-2)): if `A(n) ≥ n^(1/2+ε)` for every large `n`, the
  subset sums contain an infinite arithmetic progression. Lemma 3 of the exponent-2 proof is a signed form of their
  Theorem 2, and its proof follows theirs: the set is split into two halves, long progressions are built from one half
  block by block (their Lemma 6 and Fact 5), and the other half extends them (they quote a fact from Folkman; here a
  pigeonhole argument is used). Their proof uses Sárközy's theorem below; ours uses the weaker `weakAP_all`. What the
  exponent-2 proof adds for sequences with complete prefixes is the passage from the sequence to the parts of one
  multiset (compactness and a choice of region), the signs, and the periodicity argument. Their construction of
  sum-free sequences
  shows that sequences with complete prefixes and polynomial growth exist, so the hypothesis of
  `all_n_of_poly` can hold; by `complete_exponent_two` it can hold only with `C ≥ 2`, and then the exponent in its
  conclusion is below 3/2.
* **Arithmetic progressions in subset sums.** A. Sárközy, *Finite addition theorems* II
  ([1994](https://doi.org/10.1006/jnth.1994.1062)), proved that a set of about `√(N log N)` integers in `[1, N]` has a
  long homogeneous progression among its subset sums (Łuczak and Schoen quote it together with part I,
  [1989](https://doi.org/10.1016/0022-314X(89)90102-9), as their Theorem 4); see also G. A. Freiman, *New analytical
  results in subset-sum problem* ([1993](https://doi.org/10.1016/0012-365X(93)90367-3)). V. F. Lev, *Blocks and
  progressions in subset sum sets* ([2003](https://doi.org/10.4064/aa106-2-3)), refined these results; we have not
  read this paper, but according to its zbMATH review (Zbl 1027.11009) its Theorem 2 gives, for `A ⊆ [1, l]` with
  `n = |A| > 10 √(l log n)`, a homogeneous progression `yd, (y+1)d, …, zd` of subset sums with `d < 6l/n` and
  `z − y > n²/20`, and it improves the constant 402 of Łuczak and Schoen to 5.
  E. Szemerédi and V. Vu, *Finite and infinite arithmetic progressions in sumsets*
  ([2006](https://doi.org/10.4007/annals.2006.163.1)), proved sharper results. The progression theorem `weakAP_all`
  proved here is much weaker and is not new: it follows from Sárközy's theorem in the form quoted by Łuczak and Schoen,
  and from Lev's Theorem 2 as stated in the review. The proof here is short and self-contained; we do not claim that
  its method is new, and we have not compared it with the earlier proofs. We found no earlier formalization.
* Sets of integers represented by the subset sums of a partition: P. Erdős, J.-L. Nicolas and A. Sárközy, *On the
  number of partitions of n without a given subsum* I ([1989](https://doi.org/10.1016/0012-365X(89)90086-1))
  and II ([1990](https://doi.org/10.1007/978-1-4612-3464-7_14)); M. Deléglise, P. Erdős and J.-L. Nicolas, *Sur les
  ensembles représentés par les partitions d'un entier n* ([1999](https://doi.org/10.1016/S0012-365X(98)00330-6));
  J.-C. Aval, *On sets represented by partitions* ([1999](https://doi.org/10.1006/eujc.1999.0300)).
* How many parts are needed to represent given numbers as subset sums, which is close to step 1 of the growth
  proofs: D. Moulton, *Representing powers of numbers as subset sums of small sets*
  ([2001](https://doi.org/10.1006/jnth.2000.2646)); M. Develin, *On optimal subset representations of
  integer sets* ([2001](https://doi.org/10.1006/jnth.2000.2647)); M. Collins, D. Kempe, J. Saia and M. Young,
  *Nonnegative integral subset representations of integer sets*
  ([2007](https://doi.org/10.1016/j.ipl.2006.08.007));
  D. Grozev, *Ordered linear dependence and subset-sum rank* ([arXiv:2612.10695](https://arxiv.org/abs/2612.10695), 2026).

## Authorship and AI use

The search programs, the Lean proofs and this text were produced by an AI agent (Claude Opus 5.6, in Claude Code;
the exponent-2 part by Claude Opus 5.5)
at the request of Ryosuke Morita, who asked for the sequence to be extended, for the result
to be formalized and for general rules to be sought, and who passed questions written by Claude to ChatGPT (OpenAI, GPT-6.3 Astra)
and brought back its answers; five of them are used here. One more answer, from Gemini (Google, model "Neon"),
contributed to the exponent-2 proof, as described below.

**Contributions of ChatGPT** (answers received on 1 January 2027 (UTC), as hand proofs; Claude checked them and wrote the Lean proofs):

* `greedy_upper`: the case analysis is ChatGPT's. It proved the bound with base 1.85. It had first stated
  1.81 and then withdrew it; that the same cases do give 1.81 was checked by Claude.
* `range_of_few`: statement and proof are ChatGPT's. Its use in `greedy_lower`, and the variant behind
  `greedy_lower_of_ratio`, are Claude's.
* `greedy_progression`: statement and proof are ChatGPT's.
* `complete_exponent_two` (answers received on 1 and 2 January 2027 (UTC), also from GPT-6.3 Astra):
  the strategy is ChatGPT's: compactness over infinite realisations, a choice of regions that need many parts,
  signed sub-sums that contain all large multiples of some `D` (Lemma 3), eventual periodicity (Lemma 4) and the final
  contradiction. Its hand proof relied on Sárközy's theorem and gave `a(n) ≥ c n² / (log n)³` infinitely often; that
  form is not proved in Lean. Claude showed that the weak progression theorem `weakAP_all` is enough (splitting
  blocks by the 2-adic valuation), replaced a probabilistic step by counting, and wrote the Lean proofs.
  ChatGPT then gave the elementary proof of `weakAP_all`. That proof builds on a partial proof by Gemini (model
  "Neon"), valid only for sets of at least `N^g` elements with `g > 2/3`, which Claude summarised in the question:
  the division by common factors, the choice between covering all residues and a common factor, and the pairing
  inside boxes are already in Gemini's proof. The second pairing of differences (seed) and the reduction of the
  difference according to the number of residue classes, which bring `g` down to `1/2`, are ChatGPT's.
  Lemma 3 and its proof adapt Theorem 2 of Łuczak and Schoen to signed sums; ChatGPT's answer cited that paper only
  for Sárközy's theorem.

No human has checked the definitions, the proofs or the code.
Correctness rests on the Lean kernel; see `formalization.yaml` for the structured disclosure.

A second AI agent (also Claude Opus 5.6) reviewed the statements, the text and the related work,
and a third (Claude Fable 5.2) then did a final review of the same kind, which found the link to Erdős's theorems.
The four theorems added on 1 January 2027 (UTC) were then reviewed in the same way, first by Claude Opus 5.6 and then by
Claude Fable 5.2. Neither found a mathematical error; their corrections to the text were applied.
The exponent-2 theorems added on 2 January 2027 (UTC) were reviewed in the same way, first by Claude Opus 5.6 and
then by Claude Fable 5.2. Neither found a mathematical error; their corrections to the text were applied. The second
review found that Lemma 3 is a signed form of Theorem 2 of Łuczak and Schoen.

Submission to Palomar goes through <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
