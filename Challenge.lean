module

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Insert
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.Bounds.Basic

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
  project.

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

end A402167
