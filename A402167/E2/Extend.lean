module

public import A402167.E2.Chain

@[expose] public section

open Finset

namespace A402167.E2

/-- One extension step (ChatGPT's answer, §4.4). -/
theorem extend_step {V G : Finset ℕ} (hVG : Disjoint V G) (σ : ℕ → ℤ) {d : ℕ} {k : ℤ} {L b : ℕ}
    {η : ℤ} (hη : η = 1 ∨ η = -1) (hX : HAP d k L ⊆ SQ V σ) (hG : ∑ p ∈ G, σ p * p = η * d * b)
    (hb : b ≤ L + 1) :
    HAP d (k + min (η * b) 0) (L + b) ⊆ SQ (V ∪ G) σ := by
  have hG' : (η * d * b : ℤ) ∈ SQ G σ := ⟨G, subset_rfl, hG.symm⟩
  rintro x ⟨j, hj, rfl⟩
  rcases hη with rfl | rfl
  · have : min ((1 : ℤ) * b) 0 = 0 := by simp
    rw [this, add_zero]
    by_cases hjL : j ≤ L
    · exact SQ_mono subset_union_left σ (hX ⟨j, hjL, rfl⟩)
    · have h1 := hX ⟨j - b, by omega, rfl⟩
      have := SQ_add hVG σ h1 hG'
      convert this using 1
      push_cast [Nat.cast_sub (by omega : b ≤ j)]; ring
  · have : min ((-1 : ℤ) * b) 0 = -b := by simp
    rw [this]
    by_cases hjb : b ≤ j
    · have h1 := hX ⟨j - b, by omega, rfl⟩
      convert SQ_mono subset_union_left σ h1 using 1
      push_cast [Nat.cast_sub hjb]; ring
    · have h1 := hX ⟨j, by omega, rfl⟩
      have := SQ_add hVG σ h1 hG'
      convert this using 1
      ring

end A402167.E2
