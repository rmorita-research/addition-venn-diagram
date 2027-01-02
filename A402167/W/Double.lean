module

public import A402167.W.Boxes

@[expose] public section

open Finset

namespace A402167.W

theorem double_step (F G : Finset ℕ) (hdis : Disjoint F G) (N a d t m : ℕ)
    (hG : ∀ x ∈ G, 1 ≤ x ∧ x ≤ N) (hGc : G.card = m) (h : APin F a d t) (hd : 1 ≤ d)
    (ht : 1 ≤ t) (htd : t * d < N) (hK : 8 * N ≤ m * t) (hm : 16 * N ≤ m * m) :
    ∃ a', APin (F ∪ G) a' d (2 * t) := by
  classical
  set L := (N - 1) / (t * d) with hL
  set key : ℕ → ℕ × ℕ := fun x => ((x - 1) / (t * d), x % d) with hkey
  have htd0 : 0 < t * d := Nat.mul_pos (by omega) (by omega)
  obtain ⟨a', -, hAP⟩ := boxes_gain hdis h key
    (fun x _ y _ hxy => by simp only [hkey, Prod.mk.injEq] at hxy; exact hxy.2)
    (fun x hx y hy hxy => by
      simp only [hkey, Prod.mk.injEq] at hxy
      have h1 := Nat.div_add_mod (x - 1) (t * d)
      have h2 := Nat.div_add_mod (y - 1) (t * d)
      have h3 := Nat.mod_lt (y - 1) htd0
      rw [hxy.1] at h1
      have := (hG x hx).1; have := (hG y hy).1
      have : (t + 1) * d = t * d + d := by ring
      omega)
  refine ⟨a', hAP.shorten ?_⟩
  set K := (G.image key).card
  set SG := ∑ b ∈ G.image key, gain (G.filter (fun x => key x = b)).card
  have hsq := gain_sum_ge G key
  rw [hGc] at hsq
  have hKb : K ≤ (L + 1) * d := by
    have : G.image key ⊆ range (L + 1) ×ˢ range d := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      simp only [mem_product, mem_range, hkey]
      refine ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (by have := (hG x hx).2; omega)),
        Nat.mod_lt _ (by omega)⟩
    exact (card_le_card this).trans (by simp)
  have hLt : L * (t * d) ≤ N - 1 := Nat.div_mul_le_self _ _
  have hKt : K * t < 2 * N := by
    have : K * t ≤ (L + 1) * d * t := Nat.mul_le_mul_right _ hKb
    have e : (L + 1) * d * t = L * (t * d) + t * d := by ring
    omega
  have h4K : 4 * K < m := by
    by_contra hc; push Not at hc
    have : m * t ≤ 4 * K * t := Nat.mul_le_mul_right _ hc
    have e : 4 * K * t = 4 * (K * t) := by ring
    omega
  by_contra hc; push Not at hc
  -- SG < t
  have hS : SG + 1 ≤ t := by omega
  change m * m ≤ K * (4 * SG + K) at hsq
  have e0 : K * (4 * (SG + 1)) ≤ K * (4 * t) := Nat.mul_le_mul_left _ (by omega)
  have e1 : K * (4 * SG + K) + 4 * K ≤ 4 * (K * t) + K * K := by
    have : K * (4 * SG + K) + 4 * K = K * (4 * (SG + 1)) + K * K := by ring
    have : K * (4 * t) = 4 * (K * t) := by ring
    omega
  have e2 : 16 * (K * K) < m * m := by
    have := Nat.mul_lt_mul'' h4K h4K
    have e : 4 * K * (4 * K) = 16 * (K * K) := by ring
    omega
  omega

theorem double_iter (N d m : ℕ) (hd : 1 ≤ d) (hm : 16 * N ≤ m * m) :
    ∀ i, ∀ (F R : Finset ℕ) (a t : ℕ), Disjoint F R → (∀ x ∈ R, 1 ≤ x ∧ x ≤ N) →
      i * m ≤ R.card → APin F a d t → 1 ≤ t → 8 * N ≤ m * t →
      ∃ R' ⊆ R, R'.card ≤ i * m ∧ ∃ a' t', APin (F ∪ R') a' d t' ∧ t ≤ t' ∧
        (N ≤ t' * d ∨ 2 ^ i * t ≤ t') := by
  classical
  intro i
  induction i with
  | zero =>
    intro F R a t _ _ _ h _ _
    exact ⟨∅, empty_subset _, by simp, a, t, by simpa using h, le_rfl, Or.inr (by simp)⟩
  | succ i ih =>
    intro F R a t hdis hR hRc h ht hK
    by_cases hN : N ≤ t * d
    · exact ⟨∅, empty_subset _, by simp, a, t, by simpa using h, le_rfl, Or.inl hN⟩
    push Not at hN
    obtain ⟨G, hGR, hGc⟩ := exists_subset_card_eq (show m ≤ R.card by nlinarith)
    obtain ⟨a1, h1⟩ := double_step F G (disjoint_of_subset_right hGR hdis) N a d t m
      (fun x hx => hR x (hGR hx)) hGc h hd ht hN hK hm
    have hdis' : Disjoint (F ∪ G) (R \ G) := by
      rw [disjoint_union_left]
      exact ⟨disjoint_of_subset_right sdiff_subset hdis, disjoint_sdiff⟩
    have hc' : i * m ≤ (R \ G).card := by
      rw [card_sdiff_of_subset hGR, hGc]
      have : (i + 1) * m = i * m + m := by ring
      omega
    obtain ⟨R'', hR''sub, hR''c, a', t', hAP, htt, hfin⟩ := ih (F ∪ G) (R \ G) a1 (2 * t) hdis'
      (fun x hx => hR x (mem_sdiff.1 hx).1) hc' h1 (by omega) (by nlinarith)
    refine ⟨G ∪ R'', union_subset hGR (hR''sub.trans sdiff_subset), ?_, a', t', ?_, by omega, ?_⟩
    · calc (G ∪ R'').card ≤ G.card + R''.card := card_union_le _ _
        _ ≤ m + i * m := by omega
        _ = (i + 1) * m := by ring
    · rwa [← union_assoc]
    · rcases hfin with h | h
      · exact Or.inl h
      · right; rw [pow_succ]; nlinarith

end A402167.W
