module

public import Mathlib

@[expose] public section

open Finset

namespace A402167.E2

/-- Homogeneous progression `{(k+j)d : 0 ≤ j ≤ m}` in `ℤ`. -/
def HAP (d : ℕ) (k : ℤ) (m : ℕ) : Set ℤ := {x | ∃ j : ℕ, j ≤ m ∧ x = (k + j) * d}

/-- Signed subset sums of a finite set of positive integers, signs given by `σ`. -/
def SQ (U : Finset ℕ) (σ : ℕ → ℤ) : Set ℤ := {x | ∃ F ⊆ U, x = ∑ p ∈ F, σ p * p}

theorem SQ_add {U V : Finset ℕ} (h : Disjoint U V) (σ : ℕ → ℤ) {x y : ℤ}
    (hx : x ∈ SQ U σ) (hy : y ∈ SQ V σ) : x + y ∈ SQ (U ∪ V) σ := by
  obtain ⟨F, hF, rfl⟩ := hx
  obtain ⟨G, hG, rfl⟩ := hy
  refine ⟨F ∪ G, union_subset_union hF hG, ?_⟩
  rw [sum_union (disjoint_of_subset_left hF (disjoint_of_subset_right hG h))]

theorem SQ_mono {U V : Finset ℕ} (h : U ⊆ V) (σ : ℕ → ℤ) : SQ U σ ⊆ SQ V σ := by
  rintro x ⟨F, hF, rfl⟩; exact ⟨F, hF.trans h, rfl⟩

theorem zero_mem_SQ (U : Finset ℕ) (σ : ℕ → ℤ) : (0 : ℤ) ∈ SQ U σ := ⟨∅, empty_subset _, by simp⟩

/-- Merging two progressions (cf. Łuczak–Schoen, Fact 5). -/
theorem merge {X Y : Set ℤ} {d e M m : ℕ} {k u : ℤ} (hd : 1 ≤ d) (hde : d ≤ e) (heM : e ≤ M)
    (hm : 2 * d ≤ m) (hX : HAP d k M ⊆ X) (hY : HAP e u m ⊆ Y) :
    ∃ k', HAP d k' (M + m - 2 * d) ⊆ {z | ∃ x ∈ X, ∃ y ∈ Y, z = x + y} := by
  -- v = ⌈u/d⌉, r = number of extra steps
  set v : ℤ := -((-u) / d) with hv
  have hdz : (0 : ℤ) < d := by exact_mod_cast hd
  have hv1 : u ≤ v * d := by
    have := Int.ediv_mul_le (-u) hdz.ne'
    nlinarith
  have hv2 : v * d < u + d := by
    have := Int.lt_ediv_add_one_mul_self (-u) hdz
    nlinarith
  -- r = ⌊(u+m - v d)/d⌋ ≥ 0
  set r : ℕ := ((u + m - v * d) / d).toNat with hr
  have hr0 : (0 : ℤ) ≤ (u + m - v * d) / d := Int.ediv_nonneg (by omega) hdz.le
  have hrz : (r : ℤ) = (u + m - v * d) / d := Int.toNat_of_nonneg hr0
  have hr1 : (r : ℤ) * d ≤ u + m - v * d := by rw [hrz]; exact Int.ediv_mul_le _ hdz.ne'
  have hr2 : u + m - v * d < ((r : ℤ) + 1) * d := by
    rw [hrz]; exact Int.lt_ediv_add_one_mul_self _ hdz
  refine ⟨k + v * e, fun z hz => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hz
  -- choose t
  set t : ℕ := min r (s / e) with ht
  have hez : (0 : ℤ) < e := by exact_mod_cast (hd.trans hde)
  have hte : (t : ℤ) * e ≤ s := by
    have : t ≤ s / e := min_le_right _ _
    have h2 : (s / e) * e ≤ s := Nat.div_mul_le_self s e
    exact_mod_cast (Nat.mul_le_mul_right e this).trans h2
  have hsZ : (s : ℤ) ≤ M + m - 2 * d := by omega
  have hrd : (m : ℤ) - 2 * d ≤ r * d := by nlinarith
  have hi : s - t * e ≤ M := by
    rcases le_total r (s / e) with h | h
    · have htr : t = r := min_eq_left h
      have h4 : (r : ℤ) * d ≤ r * e := by exact_mod_cast Nat.mul_le_mul_left r hde
      have : (s : ℤ) - t * e ≤ M := by rw [htr]; linarith
      omega
    · have htr : t = s / e := min_eq_right h
      have h6 := Nat.mod_add_div s e
      have h7 := Nat.mod_lt s (show 0 < e by omega)
      rw [htr]
      have : s / e * e = e * (s / e) := mul_comm _ _
      omega
  have htr : (t : ℤ) ≤ r := by exact_mod_cast min_le_left _ _
  have h0 : 0 ≤ (v + t) * d - u := by nlinarith [Nat.zero_le t]
  have h1 : (v + t) * d - u ≤ m := by nlinarith
  refine ⟨(k + (s - t * e : ℕ)) * d, hX ⟨s - t * e, hi, rfl⟩, (u + ((v + t) * d - u).toNat) * e,
    hY ⟨((v + t) * d - u).toNat, by omega, rfl⟩, ?_⟩
  rw [Int.toNat_of_nonneg h0]
  have : ((s - t * e : ℕ) : ℤ) = s - t * e := by
    rw [Nat.cast_sub (by exact_mod_cast hte)]; push_cast; ring
  rw [this]; ring

end A402167.E2
