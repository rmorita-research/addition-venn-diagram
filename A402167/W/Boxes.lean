module

public import A402167.W.Pairs

@[expose] public section

open Finset

namespace A402167.W

def gain (n : ℕ) : ℕ := (n / 2) * (n - n / 2)

theorem four_gain (n : ℕ) : n * n ≤ 4 * gain n + 1 := by
  unfold gain
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have : (k + k) / 2 = k := by omega
    rw [this, show k + k - k = k by omega]; nlinarith
  · have : (2 * k + 1) / 2 = k := by omega
    rw [this, show 2 * k + 1 - k = k + 1 by omega]; nlinarith

/-- Outer pairs in every box at once. -/
theorem boxes_gain {κ : Type*} [DecidableEq κ] {F Y : Finset ℕ} (hdis : Disjoint F Y) {a d t : ℕ}
    (h : APin F a d t) (key : ℕ → κ)
    (hres : ∀ x ∈ Y, ∀ y ∈ Y, key x = key y → x % d = y % d)
    (hspan : ∀ x ∈ Y, ∀ y ∈ Y, key x = key y → y ≤ x + (t + 1) * d) :
    ∃ a', a ≤ a' ∧ APin (F ∪ Y) a' d
      (t + ∑ b ∈ Y.image key, gain (Y.filter (fun x => key x = b)).card) := by
  classical
  suffices H : ∀ B : Finset κ, ∃ a', a ≤ a' ∧ APin (F ∪ Y.filter (fun x => key x ∈ B)) a' d
      (t + ∑ b ∈ B, gain (Y.filter (fun x => key x = b)).card) by
    obtain ⟨a', ha', h'⟩ := H (Y.image key)
    refine ⟨a', ha', h'.mono (union_subset_union le_rfl (filter_subset _ _))⟩
  intro B
  induction B using Finset.induction_on with
  | empty => exact ⟨a, le_rfl, by simpa using h⟩
  | insert b B hb ih =>
    obtain ⟨a1, ha1, h1⟩ := ih
    set X := Y.filter (fun x => key x = b)
    have hdis2 : Disjoint (F ∪ Y.filter (fun x => key x ∈ B)) X := by
      rw [disjoint_union_left]
      refine ⟨disjoint_of_subset_right (filter_subset _ _) hdis, ?_⟩
      rw [disjoint_filter]
      intro x _ hx hxb; rw [hxb] at hx; exact hb hx
    obtain ⟨a2, ha2, h2⟩ := box_gain hdis2 h1
      (fun x hx y hy => hres x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
        ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm))
      (fun x hx y hy => (hspan x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
        ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)).trans (by
          have : t ≤ t + ∑ b ∈ B, gain (Y.filter (fun x => key x = b)).card := Nat.le_add_right _ _
          nlinarith))
    refine ⟨a2, ha1.trans ha2, ?_⟩
    have e1 : F ∪ Y.filter (fun x => key x ∈ insert b B) = F ∪ Y.filter (fun x => key x ∈ B) ∪ X := by
      ext x; simp only [mem_union, mem_filter, mem_insert, X]; tauto
    rw [e1, sum_insert hb]
    refine h2.shorten ?_
    change t + (gain X.card + _) ≤ _
    have : gain X.card = X.card / 2 * (X.card - X.card / 2) := rfl
    omega

/-- The total gain is at least `(m^2/K - K)/4` where `K` is the number of boxes. -/
theorem gain_sum_ge {κ : Type*} [DecidableEq κ] (Y : Finset ℕ) (key : ℕ → κ) :
    Y.card * Y.card ≤ (Y.image key).card * (4 * ∑ b ∈ Y.image key, gain (Y.filter (fun x => key x = b)).card
      + (Y.image key).card) := by
  classical
  set B := Y.image key
  set n : κ → ℕ := fun b => (Y.filter (fun x => key x = b)).card
  have hsum : ∑ b ∈ B, n b = Y.card := by
    simp only [n, B]
    rw [card_eq_sum_card_image key Y]
  have hcs : (∑ b ∈ B, n b) ^ 2 ≤ B.card * ∑ b ∈ B, n b ^ 2 := sq_sum_le_card_mul_sum_sq
  have hg : ∑ b ∈ B, n b ^ 2 ≤ 4 * ∑ b ∈ B, gain (n b) + B.card := by
    rw [mul_sum, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_le_sum fun b _ => by rw [sq]; exact four_gain _
  rw [hsum] at hcs
  calc Y.card * Y.card = Y.card ^ 2 := (sq _).symm
    _ ≤ B.card * ∑ b ∈ B, n b ^ 2 := hcs
    _ ≤ B.card * (4 * ∑ b ∈ B, gain (n b) + B.card) := Nat.mul_le_mul_left _ hg

end A402167.W
