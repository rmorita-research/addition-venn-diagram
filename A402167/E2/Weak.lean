module

public import A402167.E2.Lemma3
public import A402167.E2.Real

@[expose] public section

open Finset Filter Real

namespace A402167.E2

/-- **The weak AP theorem actually needed.** Sets of size `≥ N^g` in `[1, N]` have, among their
subset sums, a homogeneous progression of length `4N` with common difference `≤ N^(1-η)`.
(It follows from Sárközy's theorem; it is proved without it in `A402167.W.weakAP_all`.) -/
def WeakAP (g η : ℝ) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ E : Finset ℕ, (∀ a ∈ E, 1 ≤ a ∧ a ≤ N) → (N : ℝ) ^ g ≤ E.card →
    ∃ d k : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
      ∀ j ≤ 4 * N, ∃ F ⊆ E, F.Nonempty ∧ ∑ x ∈ F, x = (k + j) * d

/-- Signed version. -/
theorem block_ap_weak {g η : ℝ} {N₀ : ℕ} (hW : ∀ N ≥ N₀, ∀ E : Finset ℕ, (∀ a ∈ E, 1 ≤ a ∧ a ≤ N) →
      (N : ℝ) ^ g ≤ E.card → ∃ d k : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧
        ∀ j ≤ 4 * N, ∃ F ⊆ E, F.Nonempty ∧ ∑ x ∈ F, x = (k + j) * d)
    {N : ℕ} (hN : N₀ ≤ N) {E : Finset ℕ} (hE : ∀ a ∈ E, 1 ≤ a ∧ a ≤ N)
    (hc : 2 * (N : ℝ) ^ g ≤ E.card) (σ : ℕ → ℤ) (hσ : ∀ p, σ p = 1 ∨ σ p = -1) :
    ∃ d : ℕ, ∃ k : ℤ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ HAP d k (4 * N) ⊆ SQ E σ := by
  classical
  set Ep := E.filter (fun p => σ p = 1)
  set En := E.filter (fun p => ¬ σ p = 1)
  have hsplit : Ep.card + En.card = E.card := card_filter_add_card_filter_not _
  have key : ∀ (G : Finset ℕ) (s : ℤ), G ⊆ E → (∀ p ∈ G, σ p = s) → (s = 1 ∨ s = -1) →
      (E.card : ℝ) ≤ 2 * G.card →
      ∃ d : ℕ, ∃ k : ℤ, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 - η) ∧ HAP d k (4 * N) ⊆ SQ E σ := by
    intro G s hG hGs hs hGc
    obtain ⟨d, k, hd, hdb, hAP⟩ := hW N hN G (fun a ha => hE a (hG ha)) (by linarith)
    rcases hs with rfl | rfl
    · refine ⟨d, k, hd, hdb, ?_⟩
      rintro x ⟨j, hj, rfl⟩
      obtain ⟨F, hF, -, hsum⟩ := hAP j hj
      refine ⟨F, hF.trans hG, ?_⟩
      rw [sum_congr rfl fun p hp => by rw [hGs p (hF hp), one_mul]]
      rw [← Nat.cast_sum, hsum]; push_cast; ring
    · refine ⟨d, -(k : ℤ) - (4 * N : ℕ), hd, hdb, ?_⟩
      rintro x ⟨j, hj, rfl⟩
      obtain ⟨F, hF, -, hsum⟩ := hAP (4 * N - j) (Nat.sub_le _ _)
      refine ⟨F, hF.trans hG, ?_⟩
      rw [sum_congr rfl fun p hp => by rw [hGs p (hF hp)]]
      have : (∑ x ∈ F, (x : ℤ)) = (k + (4 * N - j : ℕ)) * d := by
        rw [← Nat.cast_sum, hsum]; push_cast; ring
      simp only [neg_mul, one_mul, sum_neg_distrib, this]
      push_cast [Nat.cast_sub hj]; ring
  rcases le_total (E.card : ℝ) (2 * Ep.card) with h | h
  · exact key Ep 1 (filter_subset _ _) (fun p hp => (mem_filter.1 hp).2) (Or.inl rfl) h
  · refine key En (-1) (filter_subset _ _) (fun p hp => ((hσ p).resolve_left (mem_filter.1 hp).2))
      (Or.inr rfl) ?_
    have : (Ep.card : ℝ) + En.card = E.card := by exact_mod_cast hsplit
    linarith

/-- Residue class `(j+1) % 2^(i+1) = 2^i`: these classes are disjoint. -/
def cls (i j : ℕ) : Prop := (j + 1) % 2 ^ (i + 1) = 2 ^ i

instance (i j : ℕ) : Decidable (cls i j) := by unfold cls; infer_instance

theorem cls_unique {i i' j : ℕ} (h : cls i j) (h' : cls i' j) : i = i' := by
  unfold cls at h h'
  wlog hlt : i < i' generalizing i i'
  · rcases Nat.lt_or_ge i' i with h2 | h2
    · exact (this h' h h2).symm
    · omega
  have hd : 2 ^ (i + 1) ∣ 2 ^ (i' + 1) := pow_dvd_pow 2 (by omega)
  have h3 := Nat.mod_mod_of_dvd (j + 1) hd
  rw [h'] at h3
  have h4 : 2 ^ i' % 2 ^ (i + 1) = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega))
  rw [h4, h] at h3
  exact absurd h3 (by positivity)

theorem card_cls (i X : ℕ) :
    X / 2 ^ (i + 1) ≤ ((range X).filter (fun j => cls i j)).card := by
  set q := 2 ^ (i + 1)
  have hq : q = 2 * 2 ^ i := by simp [q, pow_succ]; ring
  have hpos : 0 < 2 ^ i := by positivity
  have : (range (X / q)).image (fun t => q * t + 2 ^ i - 1) ⊆ (range X).filter (fun j => cls i j) := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hj
    rw [mem_range] at ht
    refine mem_filter.2 ⟨mem_range.2 ?_, ?_⟩
    · have h1 : q * (t + 1) ≤ X := by
        have := (Nat.le_div_iff_mul_le (by positivity)).1 ht; linarith
      rw [mul_add] at h1; omega
    · unfold cls
      show (q * t + 2 ^ i - 1 + 1) % q = 2 ^ i
      rw [show q * t + 2 ^ i - 1 + 1 = 2 ^ i + q * t by omega, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
  calc X / q = ((range (X / q)).image (fun t => q * t + 2 ^ i - 1)).card := by
        rw [card_image_of_injective _ (fun a b hab => by
          have : q * a = q * b := by have h2 : 0 < 2 ^ i := hpos; omega
          exact Nat.eq_of_mul_eq_mul_left (by positivity) this), card_range]
    _ ≤ _ := card_le_card this

end A402167.E2
