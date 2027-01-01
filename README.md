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
| `A402167.greedy_all_n` | if `r ≥ 1` and `n - 1 ≥ 2^(8r²)`, then `r (n - 1) ≤ 6 a(n)`; so `a(n) ≥ c n √(log n)` for some `c > 0` and every large `n` |
| `A402167.greedy_lower` | if `r ≥ 1` and `n - 1 ≥ 4 (r+1)^(r+2)`, then `r (n - 1) ≤ 6 a(n)`; so `a(n) ≥ c n log n / log log n` for some `c > 0` and every large `n` |
| `A402167.greedy_upper` | `a(n) + 1 ≤ 2 · 1.81^(n-1)` for every `n` |
| `A402167.greedy_progression` | an arithmetic progression with difference `h ≥ 1` among the terms (not necessarily consecutive ones) has at most `3 (2h-1)^(2h-2)` terms |
| `A402167.greedy_lower_of_ratio` | *conditional:* if `a(i+1) ≤ R a(i)` for all `i`, then `r (n - 1) ≤ 6 a(n)` whenever `r ≥ 1` and `n - 1 ≥ 7 (R+1) (r+1)³ (R+1)^r`; so `a(n) ≥ c n log n` for every large `n`, with `c > 0` depending on `R` |
| `A402167.all_n_of_poly` | if `a(n) ≤ n^C` for every large `n`, with `C ≥ 1`, then `a(n) > n^β` for every large `n` and every `β < 1 + 1/C` |
| `A402167.no_general_bound` | for each `w(n) → ∞`, some increasing sequence with complete prefixes has `a(n) ≤ n w(n)` infinitely often |

Call a finite set *complete* if all regions of its diagram can be filled. The first theorems on growth need
little of the greedy rule: `greedy_superlinear` and `greedy_golden` hold for every increasing sequence whose
finite prefixes are all complete (`superlinear`, `golden`). In that form they extend two theorems
of Erdős (1962) on sum-free sequences, with the same exponent; see [Related work](#related-work). Also, `all_n_of_poly` is stated for such sequences.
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
  `1.81^n` from above, leave this open; so a polynomial upper bound is not known either, nor whether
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
[`Progression.lean`](A402167/Progression.lean), [`Ratio.lean`](A402167/Ratio.lean), [`Upper.lean`](A402167/Upper.lean))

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
7. **Upper bound** (`greedy_upper`, case analysis due to ChatGPT). If every region can be filled with total at most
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
OEIS, GitHub, zbMATH, Crossref and the web again, and found no earlier proof.) That search cannot rule one out. A program for the sequence by Sean A. Irvine exists in the joeis project; we found no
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
  and constructed sum-free sequences with `A(n) ≥ n^(1/2) (log n)^(−1/2−ε)` for every large `n`. This repository does
  not prove a bound with exponent 2 for sequences with complete prefixes or for A402167. The construction
  shows that sequences with complete prefixes and polynomial growth exist, so the hypothesis of
  `all_n_of_poly` can hold.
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

The search programs, the Lean proofs and this text were produced by an AI agent (Claude Opus 5.6, in Claude Code)
at the request of Ryosuke Morita, who asked for the sequence to be extended, for the result
to be formalized and for general rules to be sought, and who passed questions written by Claude to ChatGPT (OpenAI, GPT-6.3 Astra)
and brought back its answers; three of them are used here.

**Contributions of ChatGPT** (answers received on 1 January 2027 (UTC), as hand proofs; Claude checked them and wrote the Lean proofs):

* `greedy_upper`: the case analysis is ChatGPT's. It proved the bound with base 1.85. It had first stated
  1.81 and then withdrew it; that the same cases do give 1.81 was checked by Claude.
* `range_of_few`: statement and proof are ChatGPT's. Its use in `greedy_lower`, and the variant behind
  `greedy_lower_of_ratio`, are Claude's.
* `greedy_progression`: statement and proof are ChatGPT's.

No human has checked the definitions, the proofs or the code.
Correctness rests on the Lean kernel; see `formalization.yaml` for the structured disclosure.

A second AI agent (also Claude Opus 5.6) reviewed the statements, the text and the related work,
and a third (Claude Fable 5.2) then did a final review of the same kind, which found the link to Erdős's theorems.
The four theorems added on 1 January 2027 (UTC) were then reviewed in the same way, first by Claude Opus 5.6 and then by
Claude Fable 5.2. Neither found a mathematical error; their corrections to the text were applied.

Submission to Palomar goes through <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
