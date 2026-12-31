# The greedy addition Venn diagram (OEIS A402167): 23 terms and growth, proved in Lean

This Lean 4 / Mathlib project proves the first 23 terms of
[OEIS A402167](https://oeis.org/A402167), and lower bounds on how fast the sequence grows:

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
| `A402167.greedy_all_n` | if `r ≥ 1` and `n ≥ 2^(8r²)`, then `r n ≤ 6 a(n)`; so `a(n) ≥ c n √(log n)` for some `c > 0` and every large `n` |
| `A402167.all_n_of_poly` | if `a(n) ≤ n^C` for every large `n`, with `C ≥ 1`, then `a(n) > n^β` for every large `n` and every `β < 1 + 1/C` |
| `A402167.no_general_bound` | for each `w(n) → ∞`, some increasing sequence with complete prefixes has `a(n) ≤ n w(n)` infinitely often |

Call a finite set *complete* if all regions of its diagram can be filled. The theorems on growth need
little of the greedy rule: `greedy_superlinear` and `greedy_golden` hold for every increasing sequence whose
finite prefixes are all complete (`superlinear`, `golden`), and `all_n_of_poly` is stated for such sequences.
By `no_general_bound`, a power bound `n^β` with `β > 1` for every large `n` fails for such sequences in
general, so proving one for A402167 needs more of the greedy rule.
In Lean, sequences are indexed from 0.

**Not known:** a formula for the terms, a polynomial upper bound, and whether `a(n) > n^β` for every
large `n` with some `β > 1`. The best upper bound here is `a(n) ≤ 2^(n-1)`. The 24th term is not determined: our search rejected 497 to 503, which is not part of the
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

([`Growth.lean`](A402167/Growth.lean), [`GrowthAll.lean`](A402167/GrowthAll.lean))

1. **Many parts are needed.** Counting multisets shows that some region of the diagram of the small
   terms can only be filled with more than `r` parts.
2. **Sparseness lemma.** Let `Q` be the set of sub-sums of small parts `p₁, …, p_q`, and let `Y ⊆ [1, m]`. If each
   `y ∈ Y` lies in a translate of `Q` that contains no other point of `Y`, then
   `|Y| (q + 2) ≤ 2 (m + Σ pᵢ)`.
3. **Counting.** Fix a region from step 1 and combine it with every set of large terms. Multisets that
   use the same small parts shatter only sets `Y` as in step 2. The Sauer–Shelah lemma (in Mathlib)
   then bounds the number of large terms up to `m`.
4. The theorems follow by choosing the cut between small and large terms. For `no_general_bound`, a
   complete set stays complete after adding `L(t+1), …, L(2t)` for a suitable `L` and every `t`.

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
* `search/check.py`: a second check of the search output, written separately in Python.
* `search/rejections.txt`: for each rejected number, a region that cannot be filled.
* `generate/generate.py`: turns the search output into the Lean data files.

None of this has to be trusted, since Lean checks the generated data. The witness file itself is not included.

## Authorship and AI use

The search programs, the Lean proofs and this text were produced by an AI agent (Claude Opus 5.6, in Claude Code)
at the request of Ryosuke Morita, who asked for the sequence to be extended, for the result
to be formalized and for general rules to be sought. No human has checked the definitions, the proofs or the code.
Correctness rests on the Lean kernel; see `formalization.yaml` for the structured disclosure.

We found no earlier computation of these terms and no earlier proof of the growth theorems (search on 31 December 2026: OEIS, SeqFan, Palomar,
Hexagon, GitHub and the web). That search cannot rule one out. Gordon Hamilton has not been contacted.

Submission to Palomar goes through <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
