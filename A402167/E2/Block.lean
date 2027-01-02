module

public import A402167.E2.Basic

@[expose] public section

open Finset

namespace A402167.E2

/-- **Sárközy's finite addition theorem** in the form of Łuczak–Schoen (Acta Arith. 95 (2000),
p. 226, Theorem 4). Stated as a proposition; it is NOT proved here and is used as a hypothesis. -/
def Sarkozy : Prop := ∀ (n : ℕ) (E : Finset ℕ), 2500 ≤ n → (∀ a ∈ E, 1 ≤ a ∧ a ≤ n) →
  200 * Real.sqrt (n * Real.log n) < E.card →
  ∃ d k m : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ 10000 * n / E.card ∧ k ≤ n ∧ (E.card : ℝ) ^ 2 / 70000 - n ≤ m ∧
    ∀ j ≤ m, ∃ F ⊆ E, F.Nonempty ∧ ∑ x ∈ F, x = (k + j) * d

/-- Signed version on one block. -/
theorem block_ap (hS : Sarkozy) {N : ℕ} (hN : 2500 ≤ N) {E : Finset ℕ}
    (hE : ∀ a ∈ E, 1 ≤ a ∧ a ≤ N) (hc : 400 * Real.sqrt (N * Real.log N) < E.card)
    (σ : ℕ → ℤ) (hσ : ∀ p, σ p = 1 ∨ σ p = -1) :
    ∃ d : ℕ, ∃ k : ℤ, ∃ m : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ 20000 * N / E.card ∧
      (E.card : ℝ) ^ 2 / 280000 - N ≤ m ∧ HAP d k m ⊆ SQ E σ := by
  classical
  set Ep := E.filter (fun p => σ p = 1)
  set En := E.filter (fun p => ¬ σ p = 1)
  have hsplit : Ep.card + En.card = E.card := card_filter_add_card_filter_not _
  have hEpos : (0 : ℝ) < E.card := lt_of_le_of_lt (by positivity) hc
  -- one half is large
  have key : ∀ (G : Finset ℕ) (s : ℤ), G ⊆ E → (∀ p ∈ G, σ p = s) → (s = 1 ∨ s = -1) →
      (E.card : ℝ) ≤ 2 * G.card →
      ∃ d : ℕ, ∃ k : ℤ, ∃ m : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ 20000 * N / E.card ∧
        (E.card : ℝ) ^ 2 / 280000 - N ≤ m ∧ HAP d k m ⊆ SQ E σ := by
    intro G s hG hGs hs hGc
    have hGpos : (0 : ℝ) < G.card := by linarith
    have hc' : 200 * Real.sqrt (N * Real.log N) < G.card := by linarith
    obtain ⟨d, k, m, hd, hdb, -, hm, hAP⟩ := hS N G hN (fun a ha => hE a (hG ha)) hc'
    have hdb' : (d : ℝ) ≤ 20000 * N / E.card := by
      calc (d : ℝ) ≤ 10000 * N / G.card := hdb
        _ ≤ 20000 * N / E.card := by
          rw [div_le_div_iff₀ hGpos hEpos]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hm' : (E.card : ℝ) ^ 2 / 280000 - N ≤ m := by
      have : (E.card : ℝ) ^ 2 / 280000 ≤ (G.card : ℝ) ^ 2 / 70000 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
      linarith
    rcases hs with rfl | rfl
    · refine ⟨d, k, m, hd, hdb', hm', ?_⟩
      rintro x ⟨j, hj, rfl⟩
      obtain ⟨F, hF, -, hsum⟩ := hAP j hj
      refine ⟨F, hF.trans hG, ?_⟩
      rw [sum_congr rfl fun p hp => by rw [hGs p (hF hp), one_mul]]
      rw [← Nat.cast_sum, hsum]; push_cast; ring
    · refine ⟨d, -(k : ℤ) - m, m, hd, hdb', hm', ?_⟩
      rintro x ⟨j, hj, rfl⟩
      obtain ⟨F, hF, -, hsum⟩ := hAP (m - j) (Nat.sub_le _ _)
      refine ⟨F, hF.trans hG, ?_⟩
      rw [sum_congr rfl fun p hp => by rw [hGs p (hF hp)]]
      have : (∑ x ∈ F, (x : ℤ)) = (k + (m - j : ℕ)) * d := by rw [← Nat.cast_sum, hsum]; push_cast; ring
      simp only [neg_mul, one_mul, sum_neg_distrib, this]
      push_cast [Nat.cast_sub hj]; ring
  rcases le_total (E.card : ℝ) (2 * Ep.card) with h | h
  · exact key Ep 1 (filter_subset _ _) (fun p hp => (mem_filter.1 hp).2) (Or.inl rfl) h
  · refine key En (-1) (filter_subset _ _) (fun p hp => ((hσ p).resolve_left (mem_filter.1 hp).2))
      (Or.inr rfl) ?_
    have : (Ep.card : ℝ) + En.card = E.card := by exact_mod_cast hsplit
    linarith

end A402167.E2
