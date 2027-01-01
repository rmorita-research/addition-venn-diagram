module

public import A402167.Progression

@[expose] public section

/-!
# A conditional lower bound of order `n log n`

If consecutive terms of the greedy sequence grow by a bounded factor, the argument of `range_of_few`
improves and gives `a n ≥ c n log n`. Whether the factor is bounded is not known.
-/

open Finset
namespace A402167

/-- Variant of `range_of_few`: if consecutive terms grow by a factor at most `R`, then
`L < (R+1)^K`. -/
theorem range_of_few_ratio {a : ℕ → ℕ} (ha : IsGreedy a) {R K L n : ℕ} (hR : ∀ i, a (i + 1) ≤ R * a i)
    (hLn : L ≤ a n)
    (h : ∀ S ⊆ {x ∈ (range (n + 1)).image a | x ≤ L},
      ∃ M, Fills M {x ∈ (range (n + 1)).image a | x ≤ L} S ∧ M.card ≤ K) : L < (R + 1) ^ K := by
  have hmono := ha.strictMono
  have h0 : a 0 = 1 := by
    have h1 := greedy_le_two_pow ha 0
    have h2 := (ha 0).1.1
    simp at h1; omega
  have hmem : ∀ i, a i ≤ L → a i ∈ ({x ∈ (range (n + 1)).image a | x ≤ L} : Finset ℕ) := fun i hi =>
    mem_filter.2 ⟨mem_image_of_mem _ (mem_range.2 (by
      have := hmono.le_iff_le.1 (hi.trans hLn); omega)), hi⟩
  obtain ⟨M, hM, hc⟩ := h _ Subset.rfl
  by_contra hcon
  push Not at hcon
  have key : ∀ j ≤ K + 1, ∃ T ≤ M, T.card = j ∧ R * T.sum + 1 ≤ (R + 1) ^ j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, Multiset.zero_le _, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨T, hT, hTc, hTs⟩ := ih (by omega)
      have hTL : R * T.sum + 1 ≤ L :=
        hTs.trans ((Nat.pow_le_pow_right (by omega) (by omega : j ≤ K)).trans hcon)
      have hx : ∃ i, T.sum < a i ∧ a i ≤ R * T.sum + 1 := by
        rcases Nat.eq_zero_or_pos T.sum with hz | hpos
        · exact ⟨0, by omega, by omega⟩
        have hex : ∃ i, T.sum < a i :=
          ⟨T.sum + 1, by have := hmono.id_le (T.sum + 1); simp at this; omega⟩
        classical
        have hs := Nat.find_spec hex
        rcases hfi : Nat.find hex with _ | i
        · rw [hfi] at hs; omega
        · have hl : a i ≤ T.sum := not_lt.1 (Nat.find_min hex (by omega))
          refine ⟨i + 1, hfi ▸ hs, (hR i).trans ?_⟩
          have := Nat.mul_le_mul_left R hl
          omega
      obtain ⟨i, hi1, hi2⟩ := hx
      have hiL' := hmem i (by omega)
      obtain ⟨T', h1, -, h3⟩ := (hM.2 _ hiL').2 hiL'
      have hne : T' - T ≠ 0 := fun h0 => by
        obtain ⟨U, hU⟩ := Multiset.le_iff_exists_add.1 (tsub_eq_zero_iff_le.1 h0)
        rw [hU, Multiset.sum_add] at hi1; omega
      obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero hne
      have hp1 : p ≤ a i := h3 ▸ Multiset.single_le_sum (fun _ _ => Nat.zero_le _) p
        (Multiset.mem_of_le (Multiset.sub_le_self _ _) hp)
      have hp2 : p ∈ M - T := Multiset.mem_of_le (tsub_le_tsub_right h1 T) hp
      refine ⟨T + {p}, ?_, by simp [hTc], ?_⟩
      · calc T + {p} ≤ T + (M - T) := by gcongr; exact Multiset.singleton_le.2 hp2
          _ = M := add_tsub_cancel_of_le hT
      · rw [Multiset.sum_add, Multiset.sum_singleton, pow_succ]
        nlinarith
  obtain ⟨T, h1, h2, -⟩ := key (K + 1) le_rfl
  have := Multiset.card_le_card h1
  omega

/-- **Conditional lower bound `n log n`**: if consecutive terms grow by a factor at most `R`,
then `r n ≤ 6 a n` once `n ≥ 7 (R+1) (r+1)^3 (R+1)^r`. -/
theorem greedy_lower_of_ratio {a : ℕ → ℕ} (ha : IsGreedy a) {R : ℕ} (hR : ∀ i, a (i + 1) ≤ R * a i)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ)
    (hn : 7 * (R + 1) * (r + 1) ^ 3 * (R + 1) ^ r ≤ n) : r * n ≤ 6 * a n := by
  classical
  have hmono := ha.strictMono
  set B := R + 1 with hB
  set k := B ^ r with hk
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hna : n ≤ a n := hmono.id_le n
  have hkn : k ≤ n := by
    have : 0 < 7 * B * (r + 1) ^ 3 := by positivity
    nlinarith
  have hD : ∃ D' ⊆ {x ∈ (range (n + 1)).image a | x ≤ k}, ∀ M : Multiset ℕ, (∀ x ∈ M, x ≤ k) →
      Fills M {x ∈ (range (n + 1)).image a | x ≤ k} D' → r < M.card := by
    by_contra hcon
    push Not at hcon
    refine lt_irrefl k (range_of_few_ratio ha hR (hkn.trans hna) (K := r) fun S hS => ?_)
    obtain ⟨M, -, h2, h3⟩ := hcon S hS
    exact ⟨M, h2, h3⟩
  set c := B * (r * (r + 1)) with hc
  have hcc : k ^ (r + 1) ≤ 3 ^ c := by
    have h1 : B ≤ 3 ^ B := (Nat.lt_pow_self (by norm_num : 1 < 3)).le
    calc k ^ (r + 1) = B ^ (r * (r + 1)) := by rw [hk, ← pow_mul]
      _ ≤ (3 ^ B) ^ (r * (r + 1)) := by gcongr
      _ = 3 ^ c := by rw [← pow_mul]
  have hmain := main_linear (ha.complete n) k (a n) r c (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact hmono.monotone (by have := mem_range.1 hj; omega)) hD hcc
  have hlow : #{x ∈ (range (n + 1)).image a | x ≤ k} ≤ k := by
    have : ({x ∈ (range (n + 1)).image a | x ≤ k} : Finset ℕ) ⊆ Icc 1 k := fun x hx => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hx
      exact mem_Icc.2 ⟨complete_pos (ha.complete n) x h1, h2⟩
    simpa using card_le_card this
  have htot := card_filter_add_card_filter_not (s := (range (n + 1)).image a) (fun x => x ≤ k)
  rw [card_image_of_injective _ hmono.injective, card_range] at htot
  simp only [not_le] at htot
  have hdiv := Nat.div_mul_le_self (2 * (a n + (r + 1) * k)) (r + 3)
  set d := 2 * (a n + (r + 1) * k) / (r + 3)
  have hn1 : n ≤ k + (3 * d + 3 * c) := by omega
  have hmul := Nat.mul_le_mul_right (r + 3) hn1
  -- (r+3)(k + 3c) + 6(r+1)k ≤ 3n
  have hA : (r + 3) * k + 6 * (r + 1) * k ≤ 9 * (r + 1) ^ 3 * B * k := by
    have h1 : (r + 3) + 6 * (r + 1) ≤ 9 * (r + 1) ^ 3 * B := by
      have : 1 ≤ B := by omega
      have : (r + 1) ≤ (r + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
      nlinarith
    nlinarith [Nat.mul_le_mul_right k h1]
  have hC : 3 * ((r + 3) * c) ≤ 12 * (r + 1) ^ 3 * B * k := by
    have h1 : (r + 3) * (r * (r + 1)) ≤ 4 * (r + 1) ^ 3 := by nlinarith
    have h2 : 3 * ((r + 3) * c) ≤ 12 * (r + 1) ^ 3 * B := by
      rw [hc]; nlinarith [Nat.mul_le_mul_left B h1]
    nlinarith [Nat.mul_le_mul_left (12 * (r + 1) ^ 3 * B) hk1]
  have hpoly : (r + 3) * (k + 3 * c) + 6 * (r + 1) * k ≤ 3 * n := by
    have : 21 * (r + 1) ^ 3 * B * k ≤ 3 * n := by nlinarith
    nlinarith
  nlinarith

end A402167
