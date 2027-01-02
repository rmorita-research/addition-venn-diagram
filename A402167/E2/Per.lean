module

public import Mathlib

@[expose] public section

open Finset

namespace A402167.E2

/-- The sets `{y ∈ I : y mod D ∈ R}` for `1 ≤ D ≤ k` (and `D = 0`, harmless). -/
def perFam (I : Finset ℕ) (k : ℕ) : Finset (Finset ℕ) :=
  (range (k + 1)).biUnion fun D => (range D).powerset.image fun R => I.filter (fun y => y % D ∈ R)

theorem geom_lt (n : ℕ) : ∑ D ∈ range n, 2 ^ D < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, pow_succ]; omega

theorem card_perFam (I : Finset ℕ) (k : ℕ) : (perFam I k).card ≤ 2 ^ (k + 1) := by
  unfold perFam
  calc _ ≤ ∑ D ∈ range (k + 1), ((range D).powerset.image fun R => I.filter (fun y => y % D ∈ R)).card :=
        card_biUnion_le
    _ ≤ ∑ D ∈ range (k + 1), 2 ^ D := by
        gcongr with D; exact card_image_le.trans (by simp)
    _ ≤ 2 ^ (k + 1) := (geom_lt _).le

theorem iter_per {P : ℕ → Prop} {x0 D : ℕ} (h : ∀ x ≥ x0, P x ↔ P (x + D)) :
    ∀ j x, x0 ≤ x → (P x ↔ P (x + j * D)) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro x hx
    rw [ih x hx, h (x + j * D) (by omega)]
    ring_nf

theorem mem_perFam {P : ℕ → Prop} [DecidablePred P] {x0 D k : ℕ} (hD : 1 ≤ D) (hDk : D ≤ k)
    (h : ∀ x ≥ x0, P x ↔ P (x + D)) (I : Finset ℕ) (hI : ∀ y ∈ I, D * (x0 + 1) ≤ y) :
    I.filter P ∈ perFam I k := by
  classical
  unfold perFam
  refine mem_biUnion.2 ⟨D, mem_range.2 (by omega), mem_image.2
    ⟨(range D).filter (fun ρ => P (ρ + D * x0)), mem_powerset.2 (filter_subset _ _), ?_⟩⟩
  ext y
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hy, h1, h2⟩; refine ⟨hy, ?_⟩
    have hyD : x0 + 1 ≤ y / D := (Nat.le_div_iff_mul_le hD).2 (by have := hI y hy; linarith)
    have e : y = (y % D + D * x0) + (y / D - x0) * D := by
      have := Nat.mod_add_div y D
      have h3 : (y / D - x0) * D = D * (y / D) - D * x0 := by
        rw [Nat.sub_mul, mul_comm]; ring_nf
      have h4 : D * x0 ≤ D * (y / D) := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [e, ← iter_per h _ _ (by have : x0 ≤ D * x0 := Nat.le_mul_of_pos_left x0 hD; omega)]; exact h2
  · rintro ⟨hy, hP⟩
    refine ⟨hy, Nat.mod_lt _ (by omega), ?_⟩
    have hyD : x0 + 1 ≤ y / D := (Nat.le_div_iff_mul_le hD).2 (by have := hI y hy; linarith)
    have e : y = (y % D + D * x0) + (y / D - x0) * D := by
      have := Nat.mod_add_div y D
      have h3 : (y / D - x0) * D = D * (y / D) - D * x0 := by
        rw [Nat.sub_mul, mul_comm]; ring_nf
      have h4 : D * x0 ≤ D * (y / D) := Nat.mul_le_mul_left _ (by omega)
      omega
    rw [e, ← iter_per h _ _ (by have : x0 ≤ D * x0 := Nat.le_mul_of_pos_left x0 hD; omega)] at hP; exact hP

end A402167.E2
