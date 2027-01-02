module

public import Mathlib

@[expose] public section

open Finset

namespace A402167.W

/-- Dyadic pigeonhole on multiplicities. -/
theorem dyadic {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) (H : ℕ)
    (hf : ∀ a ∈ S, 1 ≤ f a ∧ f a < 2 ^ H) (hS : S.Nonempty) :
    ∃ k < H, ∃ B ⊆ S, (∀ b ∈ B, 2 ^ k ≤ f b) ∧ ∑ a ∈ S, f a ≤ 2 * H * (2 ^ k * B.card) := by
  classical
  set C : ℕ → Finset α := fun k => S.filter (fun a => Nat.log 2 (f a) = k)
  have hlog : ∀ a ∈ S, Nat.log 2 (f a) < H := fun a ha =>
    Nat.log_lt_of_lt_pow (by have := (hf a ha).1; omega) (hf a ha).2
  have hsplit : ∑ a ∈ S, f a = ∑ k ∈ range H, ∑ a ∈ C k, f a := by
    rw [sum_fiberwise_of_maps_to (g := fun a => Nat.log 2 (f a))]
    intro a ha; exact mem_range.2 (hlog a ha)
  have hC : ∀ k, ∑ a ∈ C k, f a ≤ 2 * (2 ^ k * (C k).card) := by
    intro k
    calc ∑ a ∈ C k, f a ≤ ∑ _a ∈ C k, 2 ^ (k + 1) := by
          refine sum_le_sum fun a ha => ?_
          obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
          have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (f a)
          rw [ha2] at this; exact this.le
      _ = 2 * (2 ^ k * (C k).card) := by rw [sum_const, smul_eq_mul, pow_succ]; ring
  have hH : 0 < H := by
    obtain ⟨a, ha⟩ := hS; have := hf a ha; by_contra h; push Not at h
    interval_cases H; simp at this; omega
  obtain ⟨k, hk, hmax⟩ := exists_max_image (range H) (fun k => 2 ^ k * (C k).card) ⟨0, by simp [hH]⟩
  refine ⟨k, mem_range.1 hk, C k, filter_subset _ _, fun b hb => ?_, ?_⟩
  · obtain ⟨hb1, hb2⟩ := mem_filter.1 hb
    have := Nat.pow_log_le_self 2 (show f b ≠ 0 by have := (hf b hb1).1; omega)
    rw [hb2] at this; exact this
  · rw [hsplit]
    calc ∑ k ∈ range H, ∑ a ∈ C k, f a ≤ ∑ _j ∈ range H, 2 * (2 ^ k * (C k).card) :=
          sum_le_sum fun j hj => (hC j).trans (Nat.mul_le_mul_left _ (hmax j hj))
      _ = 2 * H * (2 ^ k * (C k).card) := by rw [sum_const, card_range, smul_eq_mul]; ring

end A402167.W
