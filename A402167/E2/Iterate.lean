module

public import A402167.E2.Groups

@[expose] public section

open Finset

namespace A402167.E2

/-- Iterating `extend_step` over disjoint groups. -/
theorem iterate_ext (V : Finset ℕ) (G : ℕ → Finset ℕ) (σ : ℕ → ℤ) (d L : ℕ) (k : ℤ)
    (η : ℕ → ℤ) (b : ℕ → ℕ)
    (hVG : ∀ i, Disjoint V (G i)) (hGG : ∀ i j, i ≠ j → Disjoint (G i) (G j))
    (hη : ∀ i, η i = 1 ∨ η i = -1) (hX : HAP d k L ⊆ SQ V σ)
    (hG : ∀ i, ∑ p ∈ G i, σ p * p = η i * d * b i)
    (hb : ∀ i, b i ≤ L + 1 + ∑ j ∈ range i, b j) (r : ℕ) :
    HAP d (k + ∑ i ∈ range r, min (η i * b i) 0) (L + ∑ i ∈ range r, b i) ⊆
      SQ (V ∪ (range r).biUnion G) σ := by
  induction r with
  | zero => simpa using hX
  | succ r ih =>
    have hdisj : Disjoint (V ∪ (range r).biUnion G) (G r) := by
      rw [disjoint_union_left, disjoint_biUnion_left]
      exact ⟨hVG r, fun i hi => hGG i r (by simp at hi; omega)⟩
    have := extend_step hdisj σ (hη r) ih (hG r) (by have := hb r; omega)
    rw [sum_range_succ, sum_range_succ, ← add_assoc, ← add_assoc]
    refine this.trans (SQ_mono ?_ σ)
    intro p hp
    simp only [mem_union, mem_biUnion, mem_range] at hp ⊢
    rcases hp with (hp | ⟨i, hi, hp⟩) | hp
    · exact Or.inl hp
    · exact Or.inr ⟨i, by omega, hp⟩
    · exact Or.inr ⟨r, by omega, hp⟩

end A402167.E2
