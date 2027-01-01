module

public import A402167.GrowthAll

@[expose] public section

/-!
# Number of parts, arithmetic progressions, and a lower bound of order `n log n / log log n`

* `range_of_few`: if every region of the diagram of the terms up to `L` can be filled with at most `K`
  parts, then `L < (K + 1) ^ K`. Statement and argument by ChatGPT.
* `greedy_lower`: this lemma combined with `main_linear`.
* `greedy_progression`: an arithmetic progression with difference `h` among the terms has at most
  `3 (2h-1) ^ (2h-2)` terms. Theorem and proof by ChatGPT.

All three use the greedy rule.
-/

open Finset
namespace A402167

theorem hits_filter {M : Multiset ℕ} {x t : ℕ} (hx : x ≤ t) :
    Hits (M.filter (· ≤ t)) x ↔ Hits M x := by
  constructor
  · rintro ⟨T, h1, h2, h3⟩
    exact ⟨T, h1.trans (Multiset.filter_le _ _), h2, h3⟩
  · rintro ⟨T, h1, h2, h3⟩
    refine ⟨T, Multiset.le_filter.2 ⟨h1, fun p hp => ?_⟩, h2, h3⟩
    have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) p hp
    omega

/-- Greedy step: if every region below `L` needs at most `K` parts, terms up to `L` grow by a
factor at most `K` (plus one). -/
theorem next_le {a : ℕ → ℕ} (ha : IsGreedy a) {K L n : ℕ} (hLn : L ≤ a n)
    (h : ∀ S ⊆ {x ∈ (range (n + 1)).image a | x ≤ L},
      ∃ M, Fills M {x ∈ (range (n + 1)).image a | x ≤ L} S ∧ M.card ≤ K) (hK : 1 ≤ K)
    (i : ℕ) (hi : a i ≤ L) : a (i + 1) ≤ K * a i + 1 := by
  have hmono := ha.strictMono
  have hin : i ≤ n := hmono.le_iff_le.1 (hi.trans hLn)
  have hle : ∀ x ∈ (range (i + 1)).image a, x ≤ a i := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact hmono.monotone (by have := mem_range.1 hj; omega)
  have hsub : (range (i + 1)).image a ⊆ {x ∈ (range (n + 1)).image a | x ≤ L} := by
    intro x hx
    refine mem_filter.2 ⟨?_, (hle x hx).trans hi⟩
    exact image_subset_image (range_subset_range.2 (by omega)) hx
  have hKa : a i ≤ K * a i := Nat.le_mul_of_pos_left _ hK
  have hlt : ∀ x ∈ (range (i + 1)).image a, x < K * a i + 1 := fun x hx => by
    have := hle x hx; omega
  refine (ha (i + 1)).2 ⟨by omega, fun j hj => hlt _ (mem_image_of_mem _ (mem_range.2 hj)), ?_⟩
  refine complete_insert (by omega) hlt fun S hS => ?_
  obtain ⟨M, hM, hc⟩ := h S (hS.trans hsub)
  refine ⟨M.filter (· ≤ a i), fun x hx => hM.1 x (Multiset.mem_of_mem_filter hx), fun x hx => ?_⟩
  rcases mem_insert.1 hx with rfl | hx
  · constructor
    · rintro ⟨T, hT, -, hs⟩
      exfalso
      have h1 : T.sum ≤ T.card * a i := by
        simpa using Multiset.sum_le_card_nsmul T (a i) fun p hp =>
          (Multiset.mem_filter.1 (Multiset.mem_of_le hT hp)).2
      have h2 : T.card ≤ K :=
        (Multiset.card_le_card (hT.trans (Multiset.filter_le _ _))).trans hc
      have := Nat.mul_le_mul_right (a i) h2
      omega
    · intro hx; exact absurd (hlt _ (hS hx)) (lt_irrefl _)
  · rw [hits_filter (hle x hx)]; exact hM.2 x (hsub hx)

/-- **Number of parts versus range** (uses greediness; argument by ChatGPT). -/
theorem range_of_few {a : ℕ → ℕ} (ha : IsGreedy a) {K L n : ℕ} (hL : 1 ≤ L) (hLn : L ≤ a n)
    (h : ∀ S ⊆ {x ∈ (range (n + 1)).image a | x ≤ L},
      ∃ M, Fills M {x ∈ (range (n + 1)).image a | x ≤ L} S ∧ M.card ≤ K) : L < (K + 1) ^ K := by
  have hmono := ha.strictMono
  have h0 : a 0 = 1 := by
    have h1 := greedy_le_two_pow ha 0
    have h2 := (ha 0).1.1
    simp at h1; omega
  have hmem : ∀ i, a i ≤ L → a i ∈ ({x ∈ (range (n + 1)).image a | x ≤ L} : Finset ℕ) := fun i hi =>
    mem_filter.2 ⟨mem_image_of_mem _ (mem_range.2 (by
      have := hmono.le_iff_le.1 (hi.trans hLn); omega)), hi⟩
  obtain ⟨M, hM, hc⟩ := h _ Subset.rfl
  have hK : 1 ≤ K := by
    obtain ⟨T, h1, h2, -⟩ := (hM.2 _ (hmem 0 (by omega))).2 (hmem 0 (by omega))
    have h3 := Multiset.card_pos.2 h2
    have h4 := Multiset.card_le_card h1
    omega
  by_contra hcon
  push Not at hcon
  have key : ∀ j ≤ K + 1, ∃ T ≤ M, T.card = j ∧ K * T.sum + 1 ≤ (K + 1) ^ j := by
    intro j
    induction j with
    | zero => intro _; exact ⟨0, Multiset.zero_le _, by simp, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨T, hT, hTc, hTs⟩ := ih (by omega)
      have hKL : K * T.sum + 1 ≤ L :=
        hTs.trans ((Nat.pow_le_pow_right (by omega) (by omega : j ≤ K)).trans hcon)
      -- a term just above the total of `T`
      have hx : ∃ i, T.sum < a i ∧ a i ≤ K * T.sum + 1 := by
        rcases Nat.eq_zero_or_pos T.sum with hz | hpos
        · exact ⟨0, by omega, by omega⟩
        have hex : ∃ i, T.sum < a i := ⟨T.sum + 1, by have := hmono.id_le (T.sum + 1); simp at this; omega⟩
        classical
        have hs := Nat.find_spec hex
        rcases hfi : Nat.find hex with _ | i
        · rw [hfi] at hs; omega
        · have hl : a i ≤ T.sum := not_lt.1 (Nat.find_min hex (by omega))
          have hTL : T.sum ≤ L := by nlinarith
          refine ⟨i + 1, hfi ▸ hs, (next_le ha hLn h hK i (hl.trans hTL)).trans ?_⟩
          have := Nat.mul_le_mul_left K hl
          omega
      obtain ⟨i, hi1, hi2⟩ := hx
      have hiL := hmem i (by omega)
      obtain ⟨T', h1, -, h3⟩ := (hM.2 _ hiL).2 hiL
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

/-- A bound for every large `n`; taking `r` of order `log n / log log n` gives
`a n ≥ c n log n / log log n`. -/
theorem greedy_lower {a : ℕ → ℕ} (ha : IsGreedy a) (r : ℕ) (hr : 1 ≤ r) (n : ℕ)
    (hn : 4 * (r + 1) ^ (r + 2) ≤ n) : r * n ≤ 6 * a n := by
  classical
  have hmono := ha.strictMono
  set k := (r + 1) ^ r with hk
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
  have hna : n ≤ a n := hmono.id_le n
  have hpk : (r + 1) ^ (r + 2) = k * (r + 1) ^ 2 := by rw [pow_add]
  have hkn : k ≤ n := by rw [hpk] at hn; nlinarith [Nat.zero_le (k * r), Nat.zero_le (k * r ^ 2)]
  have hD : ∃ D' ⊆ {x ∈ (range (n + 1)).image a | x ≤ k}, ∀ M : Multiset ℕ, (∀ x ∈ M, x ≤ k) →
      Fills M {x ∈ (range (n + 1)).image a | x ≤ k} D' → r < M.card := by
    by_contra hcon
    push Not at hcon
    refine lt_irrefl k (range_of_few ha hk1 (hkn.trans hna) (K := r) fun S hS => ?_)
    obtain ⟨M, -, h2, h3⟩ := hcon S hS
    exact ⟨M, h2, h3⟩
  have hc : k ^ (r + 1) ≤ 3 ^ (r ^ 2 * (r + 1)) := by
    have h1 : r + 1 ≤ 3 ^ r := (Nat.lt_pow_self (by norm_num : 1 < 3))
    calc k ^ (r + 1) ≤ ((3 ^ r) ^ r) ^ (r + 1) := by rw [hk]; gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul]; ring_nf
  have hmain := main_linear (ha.complete n) k (a n) r _ (fun x hx => by
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact hmono.monotone (by have := mem_range.1 hj; omega)) hD hc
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
  have hn1 : n ≤ k + (3 * d + 3 * (r ^ 2 * (r + 1))) := by omega
  have hmul := Nat.mul_le_mul_right (r + 3) hn1
  have hpoly : (r + 3) * (k + 3 * (r ^ 2 * (r + 1))) + 6 * (r + 1) * k ≤ 3 * n := by
    have hq : 3 * (r + 3) * (r ^ 2 * (r + 1)) ≤ 8 * (k * (r + 1) ^ 2) := by
      rcases Nat.lt_or_ge r 2 with h2 | h2
      · obtain rfl : r = 1 := by omega
        simp [hk]
      · have h3 : (r + 1) ^ 2 ≤ k := Nat.pow_le_pow_right (by omega) h2
        have h4 := Nat.mul_le_mul_right ((r + 1) ^ 2) h3
        refine le_trans ?_ (Nat.mul_le_mul_left 8 h4)
        nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 4), Nat.zero_le (r ^ 2)]
    have h5 : (r + 3) * k + 6 * (r + 1) * k ≤ 4 * (k * (r + 1) ^ 2) := by
      have : (r + 3) + 6 * (r + 1) ≤ 4 * (r + 1) ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_right k this]
    rw [hpk] at hn
    nlinarith
  nlinarith

/-- Among `h` positive parts of size at most `L`, some have a sum `u * h` with `1 ≤ u ≤ L`. -/
theorem zero_sum {h L : ℕ} (hh : 1 ≤ h) (U : Multiset ℕ) (hU : h ≤ U.card)
    (hp : ∀ x ∈ U, 0 < x ∧ x ≤ L) : ∃ V ≤ U, V ≠ 0 ∧ ∃ u, 1 ≤ u ∧ u ≤ L ∧ V.sum = u * h := by
  obtain ⟨W, hW, hWc⟩ := exists_le_card U h hU
  induction W using Quotient.inductionOn with | _ l =>
  have hl : l.length = h := by simpa using hWc
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (h + 1)) (t := range h) (f := fun i => (l.take i).sum % h) (by simp)
    (fun i _ => mem_coe.2 (mem_range.2 (Nat.mod_lt _ hh)))
  wlog hlt : i < j generalizing i j
  · exact this j hj i hi hij.symm he.symm (by omega)
  have hjh : j ≤ h := by have := mem_range.1 hj; omega
  set V := (l.take j).drop i with hV
  have hsum : (l.take i).sum + V.sum = (l.take j).sum := by
    have := congrArg List.sum (List.take_append_drop i (l.take j))
    rwa [List.sum_append, List.take_take, min_eq_left hlt.le] at this
  have hVle : (V : Multiset ℕ) ≤ U := le_trans
    (Multiset.coe_le.2 ((List.drop_sublist _ _).trans (List.take_sublist _ _)).subperm) hW
  have hlen : V.length = j - i := by simp [hV, hl, min_eq_left hjh]
  have hV0 : (V : Multiset ℕ) ≠ 0 := by
    intro h0
    have := congrArg Multiset.card h0
    simp at this; rw [this] at hlen; simp at hlen; omega
  have hpos : 0 < V.sum := by
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hV0
    have h1 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
    have h2 := (hp x (Multiset.mem_of_le hVle hx)).1
    rw [Multiset.sum_coe] at h1; omega
  have hle : V.sum ≤ h * L := by
    have h1 := Multiset.sum_le_card_nsmul (V : Multiset ℕ) L
      fun x hx => (hp x (Multiset.mem_of_le hVle hx)).2
    simp only [Multiset.sum_coe, Multiset.coe_card, smul_eq_mul] at h1
    exact h1.trans (Nat.mul_le_mul_right _ (by omega))
  have hdvd : h ∣ V.sum := by
    have h1 : (l.take i).sum ≡ (l.take i).sum + V.sum [MOD h] := by rw [hsum]; exact he
    have h2 : (l.take i).sum + 0 ≡ (l.take i).sum + V.sum [MOD h] := by simpa using h1
    exact (Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' _ h2).symm)
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨V, hVle, hV0, u, ?_, ?_, by rw [Multiset.sum_coe, hu, mul_comm]⟩
  · rcases Nat.eq_zero_or_pos u with rfl | h1
    · simp at hu; omega
    · exact h1
  · rw [hu] at hle; exact Nat.le_of_mul_le_mul_left hle hh

/-- If only the middle of a progression is made, there are few small parts. -/
theorem few_small {M : Multiset ℕ} {h L y : ℕ} (hh : 1 ≤ h) (hM : ∀ x ∈ M, 0 < x) (hy : L * h < y)
    (h1 : Hits M y) (h2 : ∀ u, 1 ≤ u → u ≤ L → ¬ Hits M (y + u * h) ∧ ¬ Hits M (y - u * h)) :
    (M.filter (· ≤ L)).card ≤ 2 * h - 2 := by
  obtain ⟨T, hT, hT0, hs⟩ := h1
  obtain ⟨R, rfl⟩ := Multiset.le_iff_exists_add.1 hT
  have hP : ∀ U ≤ T + R, ∀ x ∈ U.filter (· ≤ L), 0 < x ∧ x ≤ L := fun U hU x hx =>
    ⟨hM x (Multiset.mem_of_le hU (Multiset.mem_of_mem_filter hx)), (Multiset.mem_filter.1 hx).2⟩
  have c1 : (T.filter (· ≤ L)).card < h := by
    by_contra hc
    obtain ⟨V, hV, hV0, u, hu1, hu2, hu3⟩ := zero_sum hh _ (not_lt.1 hc)
      (hP T (Multiset.le_add_right _ _))
    have hVT := hV.trans (Multiset.filter_le _ _)
    have h3 : (T - V).sum + V.sum = T.sum := by
      rw [← Multiset.sum_add, tsub_add_cancel_of_le hVT]
    have h4 := Nat.mul_le_mul_right h hu2
    refine (h2 u hu1 hu2).2 ⟨T - V, (Multiset.sub_le_self _ _).trans (Multiset.le_add_right _ _),
      fun h0 => ?_, by omega⟩
    rw [h0] at h3; simp at h3; omega
  have c2 : (R.filter (· ≤ L)).card < h := by
    by_contra hc
    obtain ⟨V, hV, hV0, u, hu1, hu2, hu3⟩ := zero_sum hh _ (not_lt.1 hc)
      (hP R (Multiset.le_add_left _ _))
    refine (h2 u hu1 hu2).1 ⟨T + V, add_le_add le_rfl (hV.trans (Multiset.filter_le _ _)),
      fun h0 => hT0 (Multiset.le_zero.1 (h0 ▸ Multiset.le_add_right T V)), ?_⟩
    rw [Multiset.sum_add, hs, hu3]
  rw [Multiset.filter_add, Multiset.card_add]; omega

/-- **Arithmetic progressions** in the greedy sequence (theorem of ChatGPT): a progression with
difference `h ≥ 1` has at most `3 (2h-1)^(2h-2)` terms. For `h = 1` the bound is `3`. -/
theorem greedy_progression {a : ℕ → ℕ} (ha : IsGreedy a) (h b t : ℕ) (hh : 1 ≤ h)
    (hAP : ∀ i < t, ∃ n, a n = b + i * h) : t ≤ 3 * (2 * h - 1) ^ (2 * h - 2) := by
  have hmono := ha.strictMono
  set K := 2 * h - 2 with hK
  have hK1 : 2 * h - 1 = K + 1 := by omega
  rw [hK1]
  set L := (K + 1) ^ K with hLd
  have hL : 1 ≤ L := Nat.one_le_pow _ _ (by omega)
  by_contra hcon
  push Not at hcon
  have hb : 0 < b := by
    obtain ⟨n, hn⟩ := hAP 0 (by omega)
    have := (ha n).1.1
    simp at hn; omega
  obtain ⟨n, hn⟩ := hAP (3 * L) hcon
  have hLh : L ≤ L * h := Nat.le_mul_of_pos_right _ hh
  have e3 : 3 * L * h = 3 * (L * h) := by ring
  have hLn : L ≤ a n := by rw [hn, e3]; omega
  refine lt_irrefl L (range_of_few ha hL hLn (K := K) fun S hS => ?_)
  have hmem : ∀ i ≤ 3 * L, b + i * h ∈ (range (n + 1)).image a := fun i hi => by
    obtain ⟨m, hm⟩ := hAP i (by omega)
    rw [← hm]
    refine mem_image_of_mem _ (mem_range.2 ?_)
    have h1 : a m ≤ a n := by rw [hm, hn]; have := Nat.mul_le_mul_right h hi; omega
    have := hmono.le_iff_le.1 h1; omega
  have hyA := hmem (2 * L) (by omega)
  have e2 : 2 * L * h = 2 * (L * h) := by ring
  have hSL : ∀ s ∈ S, s ≤ L := fun s hs => (mem_filter.1 (hS hs)).2
  obtain ⟨M, hM⟩ := ha.complete n (insert (b + 2 * L * h) S)
    (insert_subset hyA (hS.trans (filter_subset _ _)))
  refine ⟨M.filter (· ≤ L), ⟨fun x hx => hM.1 x (Multiset.mem_of_mem_filter hx), fun x hx => ?_⟩, ?_⟩
  · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    rw [hits_filter hx2, hM.2 x hx1, mem_insert]
    constructor
    · rintro (h1 | h1)
      · omega
      · exact h1
    · exact Or.inr
  · refine few_small hh hM.1 (y := b + 2 * L * h) (by omega)
      ((hM.2 _ hyA).2 (mem_insert_self _ _)) fun u hu1 hu2 => ?_
    have hu := Nat.mul_le_mul_right h hu2
    have hu0 : 1 * 1 ≤ u * h := Nat.mul_le_mul hu1 hh
    have no : ∀ i ≤ 3 * L, L ≤ i → b + i * h ≠ b + 2 * L * h → ¬ Hits M (b + i * h) := by
      intro i hi hi2 hne hH
      rcases mem_insert.1 ((hM.2 _ (hmem i hi)).1 hH) with h1 | h1
      · exact hne h1
      · have := hSL _ h1
        have := Nat.mul_le_mul_right h hi2
        omega
    have e4 : (2 * L + u) * h = 2 * L * h + u * h := by ring
    have e5 : (2 * L - u) * h = 2 * L * h - u * h := Nat.sub_mul _ _ _
    constructor
    · have := no (2 * L + u) (by omega) (by omega) (by omega)
      rwa [e4, ← add_assoc] at this
    · have := no (2 * L - u) (by omega) (by omega) (by omega)
      rwa [e5, ← Nat.add_sub_assoc (by omega)] at this

end A402167
