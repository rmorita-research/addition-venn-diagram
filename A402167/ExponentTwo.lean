module

public import A402167.Growth
public import A402167.W.Unconditional

@[expose] public section

/-!
# Exponent 2

Every increasing sequence whose initial diagrams are all complete satisfies `a n > n ^ β` for
infinitely many `n`, for every `β < 2`; in particular so does A402167. This improves
`golden` and `greedy_golden` (exponent below the golden ratio).

The proof is in `A402167.E2` (reduction to an arithmetic-progression theorem for subset sums) and
`A402167.W` (that theorem, in a weak form). The hand proofs of both parts are due to ChatGPT;
see the README.
-/

open Finset
namespace A402167

/-- Exponent 2 for every increasing sequence with complete prefixes. -/
theorem complete_exponent_two {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((range (n + 1)).image a)) (β : ℝ) (hβ : β < 2) :
    ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β < a n :=
  W.exponent_two_unconditional hmono hcomp β hβ

/-- Exponent 2 for A402167. -/
theorem greedy_exponent_two {a : ℕ → ℕ} (ha : IsGreedy a) (β : ℝ) (hβ : β < 2) :
    ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β < a n :=
  complete_exponent_two ha.strictMono ha.complete β hβ

end A402167
