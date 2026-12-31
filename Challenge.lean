module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Insert
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio

public section

/-!
# The greedy minimal addition Venn diagram (OEIS A402167)

For positive integers `a₁ < … < aₙ`, ask of a multiset of positive integers the `n` questions
"Do one or more elements of the multiset sum to `aₖ`?". The answers place the multiset in one of
the `2 ^ n` regions of a Venn diagram. OEIS A402167 (Gordon Hamilton) is the greedy sequence:
`a(n)` is the least integer greater than `a(n-1)` such that all `2 ^ n` regions can be filled.

* `existsUnique_greedy`: exactly one sequence satisfies this definition;
* `first_terms`: its first 23 terms. The OEIS entry listed the first 14 (up to 86) on
  31 December 2026; the terms 113, 123, 158, 212, 247, 255, 398, 478, 496 were computed in this
  project;
* `greedy_superlinear`: `a(n) / n → ∞`;
* `greedy_golden`: if `β < φ = 1.618…`, then `a(n) > n ^ β` for infinitely many `n`;
* `greedy_all_n`: an explicit bound of order `n √(log n)` for every large `n`;
* `all_n_of_poly`: a polynomial upper bound would give a stronger lower bound for every large `n`;
* `no_general_bound`: for increasing sequences with complete prefixes in general, `a(n) ≤ n w(n)`
  can hold infinitely often, however slowly `w` tends to infinity.

Sequences are indexed from 0 here and from 1 in the OEIS.
-/

namespace A402167

/-- `k` is the sum of one or more elements of the multiset `M`. -/
@[expose] def Hits (M : Multiset ℕ) (k : ℕ) : Prop := ∃ T ≤ M, T ≠ 0 ∧ T.sum = k

/-- The multiset `M` of positive integers fills the region `S` of the diagram of `A`. -/
@[expose] def Fills (M : Multiset ℕ) (A S : Finset ℕ) : Prop :=
  (∀ x ∈ M, 0 < x) ∧ ∀ a ∈ A, (Hits M a ↔ a ∈ S)

/-- All `2 ^ |A|` regions of the diagram of `A` can be filled. -/
@[expose] def Complete (A : Finset ℕ) : Prop := ∀ S ⊆ A, ∃ M, Fills M A S

/-- `a` (indexed from 0) is the greedy sequence: `a n` is the least positive integer greater than
all earlier terms for which every region of the diagram of `a 0, …, a n` can be filled. -/
@[expose] def IsGreedy (a : ℕ → ℕ) : Prop := ∀ n,
  IsLeast {c | 0 < c ∧ (∀ i < n, a i < c) ∧ Complete (insert c ((Finset.range n).image a))} (a n)

/-- Exactly one sequence satisfies the greedy definition. -/
theorem existsUnique_greedy : ∃! a : ℕ → ℕ, IsGreedy a := by
  sorry

/-- The first 23 terms of OEIS A402167. -/
theorem first_terms {a : ℕ → ℕ} (ha : IsGreedy a) : (List.range 23).map a =
    [1, 2, 3, 6, 7, 11, 16, 20, 25, 33, 42, 52, 78, 86, 113, 123, 158, 212, 247, 255, 398, 478,
      496] := by
  sorry

/-- The sequence grows faster than every linear function. -/
theorem greedy_superlinear {a : ℕ → ℕ} (ha : IsGreedy a) (C : ℕ) :
    ∃ N, ∀ n ≥ N, C * n ≤ a n := by
  sorry

/-- For `β` below the golden ratio, the sequence exceeds `n ^ β` infinitely often. -/
theorem greedy_golden {a : ℕ → ℕ} (ha : IsGreedy a) (β : ℝ) (hβ : β < Real.goldenRatio) :
    ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β < a n := by
  sorry

/-- A bound for every large `n`; taking `r` of order `√(log n)` gives `a n ≥ c n √(log n)`. -/
theorem greedy_all_n {a : ℕ → ℕ} (ha : IsGreedy a) (r : ℕ) (hr : 1 ≤ r) (n : ℕ)
    (hn : 2 ^ (8 * r ^ 2) ≤ n) : r * n ≤ 6 * a n := by
  sorry

/-- If `a n ≤ n ^ C` for all large `n`, then `a n > n ^ β` for all large `n`, for every
`β < 1 + 1 / C`. This holds for every increasing sequence with complete prefixes. -/
theorem all_n_of_poly {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((Finset.range (n + 1)).image a)) (C β₀ : ℝ) (hC : 1 ≤ C)
    (hup : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (n : ℝ) ^ C) (hβ₀ : β₀ < 1 + 1 / C) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β₀ < a n := by
  sorry

/-- For increasing sequences with complete prefixes in general, no fixed lower bound `n * w n` with
`w → ∞` holds for every large `n`. -/
theorem no_general_bound (w : ℕ → ℕ) (hw : Filter.Tendsto w Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, Complete ((Finset.range (n + 1)).image a)) ∧
      ∃ᶠ n in Filter.atTop, a n ≤ n * w n := by
  sorry

end A402167
