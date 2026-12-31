# The greedy addition Venn diagram (OEIS A402167): 23 terms, proved in Lean

This Lean 4 / Mathlib project proves the first 23 terms of
[OEIS A402167](https://oeis.org/A402167):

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

This is a computation with a machine-checked proof. It gives no formula or growth rate for the
sequence. The 24th term is not determined: our search rejected 497 to 503, which is not part of the
Lean proof, and did not decide 504.

## How the proof works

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
at the request of Ryosuke Morita, who asked for the sequence to be extended and for the result
to be formalized. No human has checked the definitions, the proofs or the code.
Correctness rests on the Lean kernel; see `formalization.yaml` for the structured disclosure.

We found no earlier computation of these terms (search on 31 December 2026: OEIS, SeqFan, Palomar,
Hexagon, GitHub and the web). That search cannot rule one out. Gordon Hamilton has not been contacted.

Submission to Palomar goes through <https://submit.palomar-registry.org/>.

## Licence

Apache-2.0, see [`LICENSE`](LICENSE).
