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
* `greedy_exponent_two`: the same for every `β < 2`;
* `greedy_all_n`: an explicit bound of order `n √(log n)` for every large `n`;
* `greedy_lower`: a stronger one, of order `n log n / log log n`;
* `greedy_upper`: `a(n) + 1 ≤ 2 * 1.81 ^ (n - 1)` in the OEIS index;
* `greedy_progression`: a bound on the length of arithmetic progressions among the terms;
* `greedy_lower_of_ratio`: a bound of order `n log n`, if consecutive terms grow by a bounded factor;
* `all_n_of_poly`: a polynomial upper bound would give a stronger lower bound for every large `n`;
* `complete_exponent_two`: every increasing sequence with complete prefixes has `a(n) > n ^ β`
  for infinitely many `n`, for every `β < 2`;
* `no_general_bound`: for every `w → ∞` there is an increasing sequence with complete prefixes and
  `a(n) ≤ n w(n)` for infinitely many `n`.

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

/-- A stronger bound for every large `n`; taking `r` of order `log n / log log n` gives
`a n ≥ c n log n / log log n`. -/
theorem greedy_lower {a : ℕ → ℕ} (ha : IsGreedy a) (r : ℕ) (hr : 1 ≤ r) (n : ℕ)
    (hn : 4 * (r + 1) ^ (r + 2) ≤ n) : r * n ≤ 6 * a n := by
  sorry

/-- An upper bound with base below 2. -/
theorem greedy_upper {a : ℕ → ℕ} (ha : IsGreedy a) (n : ℕ) :
    (a n : ℝ) + 1 ≤ 2 * (181 / 100 : ℝ) ^ n := by
  sorry

/-- If `b, b + h, …, b + (t - 1) h` are all terms, with `h ≥ 1`, then `t ≤ 3 (2h-1) ^ (2h-2)`.
The terms need not be consecutive in the sequence. -/
theorem greedy_progression {a : ℕ → ℕ} (ha : IsGreedy a) (h b t : ℕ) (hh : 1 ≤ h)
    (hAP : ∀ i < t, ∃ n, a n = b + i * h) : t ≤ 3 * (2 * h - 1) ^ (2 * h - 2) := by
  sorry

/-- If consecutive terms grow by a factor at most `R`, taking `r` of order `log n` gives
`a n ≥ c n log n`, with `c > 0` depending on `R`. Whether such an `R` exists is not known. -/
theorem greedy_lower_of_ratio {a : ℕ → ℕ} (ha : IsGreedy a) {R : ℕ} (hR : ∀ i, a (i + 1) ≤ R * a i)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ)
    (hn : 7 * (R + 1) * (r + 1) ^ 3 * (R + 1) ^ r ≤ n) : r * n ≤ 6 * a n := by
  sorry

/-- If `a n ≤ n ^ C` for all large `n`, then `a n > n ^ β` for all large `n`, for every
`β < 1 + 1 / C`. This holds for every increasing sequence with complete prefixes. -/
theorem all_n_of_poly {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((Finset.range (n + 1)).image a)) (C β₀ : ℝ) (hC : 1 ≤ C)
    (hup : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (n : ℝ) ^ C) (hβ₀ : β₀ < 1 + 1 / C) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β₀ < a n := by
  sorry

/-- For every `w → ∞` there is an increasing sequence with complete prefixes and `a n ≤ n * w n` for
infinitely many `n`. -/
theorem no_general_bound (w : ℕ → ℕ) (hw : Filter.Tendsto w Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, Complete ((Finset.range (n + 1)).image a)) ∧
      ∃ᶠ n in Filter.atTop, a n ≤ n * w n := by
  sorry

/-- For every `β < 2`, every increasing sequence with complete prefixes exceeds `n ^ β` infinitely
often. -/
theorem complete_exponent_two {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((Finset.range (n + 1)).image a)) (β : ℝ) (hβ : β < 2) :
    ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β < a n := by
  sorry

/-- For every `β < 2`, the sequence exceeds `n ^ β` infinitely often. -/
theorem greedy_exponent_two {a : ℕ → ℕ} (ha : IsGreedy a) (β : ℝ) (hβ : β < 2) :
    ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β < a n := by
  sorry

end A402167
