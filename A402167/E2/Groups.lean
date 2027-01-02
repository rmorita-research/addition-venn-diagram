module

public import A402167.E2.Extend
public import A402167.Progression

@[expose] public section

open Finset

namespace A402167.E2

theorem strictMono_ge {c : ℕ → ℕ} (hc : StrictMono c) (hc0 : 1 ≤ c 0) (n : ℕ) : n + 1 ≤ c n := by
  induction n with
  | zero => simpa using hc0
  | succ n ih =>
    have : c n < c (n + 1) := hc (Nat.lt_succ_self n)
    omega

/-- Picking, in each group of `2d` consecutive parts, a same-sign sub-group whose sum is a
multiple of `d` (ChatGPT's answer, §4.3). -/
theorem group_pick {c : ℕ → ℕ} (hc : StrictMono c) (hc0 : 1 ≤ c 0) (σ : ℕ → ℤ)
    (hσ : ∀ p, σ p = 1 ∨ σ p = -1) {d : ℕ} (hd : 1 ≤ d) (i : ℕ) :
    ∃ G ⊆ (Ico (2 * d * i) (2 * d * i + 2 * d)).image c, ∃ η : ℤ, (η = 1 ∨ η = -1) ∧
      ∃ b : ℕ, 2 * i + 1 ≤ b ∧ b ≤ c (2 * d * i + 2 * d - 1) ∧
        ∑ p ∈ G, σ p * p = η * d * b ∧
        ((∀ p ∈ (Ico (2 * d * i) (2 * d * i + 2 * d)).image c, σ p = 1) → η = 1) := by
  classical
  set T := (Ico (2 * d * i) (2 * d * i + 2 * d)).image c with hT
  have hTc : T.card = 2 * d := by rw [hT, card_image_of_injective _ hc.injective]; simp
  set L := c (2 * d * i + 2 * d - 1)
  have hTmem : ∀ p ∈ T, c (2 * d * i) ≤ p ∧ p ≤ L := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hp
    rw [mem_Ico] at hj
    exact ⟨hc.monotone hj.1, hc.monotone (by omega)⟩
  have hlow := strictMono_ge hc hc0 (2 * d * i)
  -- generic construction from a same-sign subset
  have key : ∀ (W : Finset ℕ) (η : ℤ), W ⊆ T → d ≤ W.card → (∀ p ∈ W, σ p = η) →
      ∃ G ⊆ T, ∃ b : ℕ, 2 * i + 1 ≤ b ∧ b ≤ L ∧ ∑ p ∈ G, σ p * p = η * d * b := by
    intro W η hW hWc hWs
    obtain ⟨V, hV, hV0, u, hu1, hu2, hsum⟩ := zero_sum hd W.val hWc (fun x hx => by
      have := hTmem x (hW hx)
      exact ⟨lt_of_lt_of_le (by omega) this.1, this.2⟩)
    have hVnd : V.Nodup := Multiset.nodup_of_le hV W.nodup
    set G := V.toFinset
    have hGW : G ⊆ W := fun x hx => Multiset.mem_of_le hV (Multiset.mem_toFinset.1 hx)
    have hGsum : ∑ p ∈ G, p = u * d := by
      rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, hVnd.dedup]; simpa using hsum
    refine ⟨G, hGW.trans hW, u, ?_, hu2, ?_⟩
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hV0
      have hxG : x ∈ G := Multiset.mem_toFinset.2 hx
      have h1 : x ≤ u * d := hGsum ▸ single_le_sum (f := fun p => p) (fun _ _ => Nat.zero_le _) hxG
      have h2 := (hTmem x (hW (hGW hxG))).1
      by_contra hcon
      have : u * d ≤ 2 * i * d := Nat.mul_le_mul_right d (by omega)
      nlinarith
    · rw [sum_congr rfl fun p hp => by rw [hWs p (hGW hp)], ← mul_sum]
      have : (∑ p ∈ G, (p : ℤ)) = u * d := by rw [← Nat.cast_sum, hGsum]; push_cast; ring
      rw [this]; ring
  set Tp := T.filter (fun p => σ p = 1)
  set Tn := T.filter (fun p => ¬ σ p = 1)
  have hsplit : Tp.card + Tn.card = T.card := card_filter_add_card_filter_not _
  by_cases hp : d ≤ Tp.card
  · obtain ⟨G, hG, b, h1, h2, h3⟩ := key Tp 1 (filter_subset _ _) hp (fun p hp => (mem_filter.1 hp).2)
    exact ⟨G, hG, 1, Or.inl rfl, b, h1, h2, h3, fun _ => rfl⟩
  · obtain ⟨G, hG, b, h1, h2, h3⟩ := key Tn (-1) (filter_subset _ _) (by omega)
      (fun p hp => (hσ p).resolve_left (mem_filter.1 hp).2)
    refine ⟨G, hG, -1, Or.inr rfl, b, h1, h2, h3, fun hall => ?_⟩
    exfalso; apply hp
    have : Tp = T := filter_true_of_mem hall
    rw [this, hTc]; omega

end A402167.E2
