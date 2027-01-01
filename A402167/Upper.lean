module

public import A402167.GrowthAll

@[expose] public section

/-!
# An upper bound with base below 2

`a n + 1 ≤ 2 * 1.81 ^ n` for the greedy sequence, indexed from 0. If every region of the diagram of the
earlier terms can be filled with total at most `U`, then `U + 1` is an admissible next term. The bound on
the total distinguishes which of the three largest terms lie in the region, and how far apart the four
largest are. This case analysis is due to ChatGPT.
-/

open Finset
namespace A402167

theorem sum_le_of_le {S T : Multiset ℕ} (h : S ≤ T) : S.sum ≤ T.sum := by
  obtain ⟨V, rfl⟩ := Multiset.le_iff_exists_add.1 h; rw [Multiset.sum_add]; omega

/-- If every region can be filled with total at most `U`, every `c > U` above `A` is allowed. -/
theorem complete_of_total {A : Finset ℕ} {U c : ℕ} (hc : U < c) (hA : ∀ a ∈ A, a < c)
    (h : ∀ S ⊆ A, ∃ M, Fills M A S ∧ M.sum ≤ U) : Complete (insert c A) := by
  refine complete_insert (by omega) hA fun S hS => ?_
  obtain ⟨M, hM, ht⟩ := h S hS
  refine ⟨M, hM.1, fun a ha => ?_⟩
  rcases mem_insert.1 ha with rfl | ha
  · refine ⟨?_, fun hx => absurd (hA _ (hS hx)) (lt_irrefl _)⟩
    rintro ⟨T, hT, -, hs⟩
    have := sum_le_of_le hT; omega
  · exact hM.2 a ha

/-- Fill `S ∩ A'` on a prefix `A'` cheaply, then add parts `P` larger than every forbidden value. -/
theorem fill_prefix {A A' S : Finset ℕ} (hA' : Complete A') (f : ℕ)
    (hf : ∀ a ∈ A, a ∉ S → a ≤ f ∧ a ∈ A') (P : Multiset ℕ) (hP : ∀ x ∈ P, f < x)
    (hc : ∀ M0 : Multiset ℕ, (∀ a ∈ S ∩ A', Hits M0 a) → ∀ a ∈ S, a ∈ A → a ∉ A' → Hits (M0 + P) a) :
    ∃ M, Fills M A S ∧ M.sum ≤ ∑ a ∈ S ∩ A', a + P.sum := by
  classical
  obtain ⟨M1, hM1⟩ := hA' (S ∩ A') inter_subset_right
  obtain ⟨M0, hM, ht⟩ := small_total inter_subset_right hM1
  have hh : ∀ a ∈ S ∩ A', Hits M0 a := fun a ha => (hM.2 a (mem_inter.1 ha).2).2 ha
  refine ⟨M0 + P, ⟨?_, fun a ha => ⟨?_, fun haS => ?_⟩⟩, by rw [Multiset.sum_add]; omega⟩
  · intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact hM.1 x h
    · have := hP x h; omega
  · rintro ⟨T, hT, h0, hs⟩
    by_contra haS
    obtain ⟨h1, h2⟩ := hf a ha haS
    have h3 : T - M0 ≤ P := by rwa [Multiset.sub_le_iff_le_add, add_comm]
    have h4 : T - M0 = 0 := by
      rcases Multiset.empty_or_exists_mem (T - M0) with h | ⟨x, hx⟩
      · exact h
      · have h5 := hP x (Multiset.mem_of_le h3 hx)
        have h6 := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x
          (Multiset.mem_of_le (Multiset.sub_le_self T M0) hx)
        omega
    exact haS (mem_inter.1 ((hM.2 a h2).1 ⟨T, tsub_eq_zero_iff_le.1 h4, h0, hs⟩)).1
  · by_cases h : a ∈ A'
    · obtain ⟨T, h1, h2⟩ := hh a (mem_inter.2 ⟨haS, h⟩)
      exact ⟨T, h1.trans (Multiset.le_add_right _ _), h2⟩
    · exact hc M0 hh a haS ha h

theorem hits_add {M P : Multiset ℕ} {a d : ℕ} (h : Hits M a) (hd : d ∈ P) : Hits (M + P) (a + d) := by
  obtain ⟨T, h1, h2, h3⟩ := h
  refine ⟨T + {d}, add_le_add h1 (Multiset.singleton_le.2 hd), by simp, by simp [h3]⟩

/-- **Upper bound with base 1.81.** The case analysis is ChatGPT's, which used it to prove the bound
with base 1.85; the same cases give 1.81. -/
theorem greedy_upper {a : ℕ → ℕ} (ha : IsGreedy a) (n : ℕ) :
    (a n : ℝ) + 1 ≤ 2 * (181 / 100 : ℝ) ^ n := by
  classical
  induction n using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.lt_or_ge N 4 with hN | hN
  · have h : (a N : ℝ) ≤ 2 ^ N := by exact_mod_cast greedy_le_two_pow ha N
    generalize (a N : ℝ) = y at h
    clear ih
    interval_cases N <;> norm_num at h ⊢ <;> linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hmono := ha.strictMono
  have geo : ∀ i ≤ j + 1, (∑ t ∈ range i, (a t : ℝ)) ≤ 100 / 81 * (2 * (181 / 100 : ℝ) ^ i - 2) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ihi =>
      intro hi
      have h1 := ihi (by omega)
      have h2 := ih i (by omega)
      rw [sum_range_succ, pow_succ]; linarith
  have gT := geo (j + 1) le_rfl
  have i0 := ih j (by omega)
  have i1 := ih (j + 1) (by omega)
  have i2 := ih (j + 2) (by omega)
  have i3 := ih (j + 3) (by omega)
  have hx : (1 : ℝ) ≤ (181 / 100 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have l01 := hmono (show j < j + 1 by omega)
  have l12 := hmono (show j + 1 < j + 2 by omega)
  have l23 := hmono (show j + 2 < j + 3 by omega)
  have hcomp := ha.complete (j + 3)
  have hcomp2 := ha.complete (j + 2)
  have hcomp1 := ha.complete (j + 1)
  set A := (range (j + 3 + 1)).image a with hA
  set A2 := (range (j + 2 + 1)).image a with hA2
  set A1 := (range (j + 1 + 1)).image a with hA1
  have mA : ∀ x, x ∈ A ↔ ∃ i ≤ j + 3, a i = x := fun x => by simp [hA]
  have mA2 : ∀ x, x ∈ A2 ↔ ∃ i ≤ j + 2, a i = x := fun x => by simp [hA2]
  have mA1 : ∀ x, x ∈ A1 ↔ ∃ i ≤ j + 1, a i = x := fun x => by simp [hA1]
  have top3 : ∀ x ∈ A, x ∉ A2 → x = a (j + 3) := by
    intro x hx hx2; obtain ⟨i, hi, rfl⟩ := (mA x).1 hx
    rcases Nat.lt_or_ge i (j + 3) with h | h
    · exact absurd ((mA2 _).2 ⟨i, by omega, rfl⟩) hx2
    · rw [show i = j + 3 by omega]
  have top2 : ∀ x ∈ A, x ∉ A1 → x = a (j + 3) ∨ x = a (j + 2) := by
    intro x hx hx2; obtain ⟨i, hi, rfl⟩ := (mA x).1 hx
    rcases Nat.lt_or_ge i (j + 2) with h | h
    · exact absurd ((mA1 _).2 ⟨i, by omega, rfl⟩) hx2
    · rcases (show i = j + 3 ∨ i = j + 2 by omega) with h | h <;> simp [h]
  set T := ∑ t ∈ range (j + 1), a t with hT
  have gT' : (T : ℝ) ≤ 100 / 81 * (2 * (181 / 100 : ℝ) ^ (j + 1) - 2) := by
    rw [hT]; push_cast; exact gT
  -- sums over subsets of prefixes
  have ss : ∀ (I : Finset ℕ) (X : Finset ℕ), (∀ x ∈ X, ∃ i ∈ I, a i = x) →
      ∑ x ∈ X, x ≤ ∑ i ∈ I, a i := by
    intro I X hX
    rw [← sum_image (s := I) (g := a) (f := fun x => x) fun i _ j _ h => hmono.injective h]
    exact sum_le_sum_of_subset fun x hx => by
      obtain ⟨i, hi, rfl⟩ := hX x hx; exact mem_image_of_mem a hi
  have r1 : ∑ t ∈ range (j + 2), a t = T + a (j + 1) := sum_range_succ _ _
  have r2 : ∑ t ∈ range (j + 3), a t = T + a (j + 1) + a (j + 2) := by rw [sum_range_succ, r1]
  have r2' : ∑ t ∈ insert (j + 2) (range (j + 1)), a t = a (j + 2) + T := sum_insert (by simp)
  have r3' : ∑ t ∈ insert (j + 3) (range (j + 2)), a t = a (j + 3) + (T + a (j + 1)) := by
    rw [sum_insert (by simp), r1]
  have r3'' : ∑ t ∈ insert (j + 3) (insert (j + 2) (range (j + 1))), a t = a (j + 3) + (a (j + 2) + T) := by
    rw [sum_insert (by simp), r2']
  -- a natural number bound in each case
  have main : ∀ S ⊆ A, ∃ M, Fills M A S ∧ (M.sum : ℝ) + 2 ≤ 2 * (181 / 100 : ℝ) ^ (j + 4) := by
    intro S hS
    have direct : ∀ I : Finset ℕ, (∀ x ∈ S, ∃ i ∈ I, a i = x) →
        ∃ M, Fills M A S ∧ M.sum ≤ ∑ i ∈ I, a i := by
      intro I hI
      obtain ⟨M, hM⟩ := hcomp S hS
      obtain ⟨M', h1, h2⟩ := small_total hS hM
      exact ⟨M', h1, h2.trans (ss I S hI)⟩
    have idx : ∀ x ∈ S, ∃ i ≤ j + 3, a i = x := fun x hx => (mA x).1 (hS hx)
    suffices H : ∃ M, Fills M A S ∧ (M.sum ≤ T + a (j + 1) + a (j + 2) ∨
        M.sum ≤ a (j + 3) + T + a (j + 1) ∨ M.sum ≤ 2 * a (j + 2) + a (j + 1) + T ∨
        M.sum ≤ 3 * a (j + 1) + 3 * a j + T) by
      obtain ⟨M, hM, h⟩ := H
      refine ⟨M, hM, ?_⟩
      have h' : (M.sum : ℝ) ≤ T + a (j + 1) + a (j + 2) ∨
        (M.sum : ℝ) ≤ a (j + 3) + T + a (j + 1) ∨ (M.sum : ℝ) ≤ 2 * a (j + 2) + a (j + 1) + T ∨
        (M.sum : ℝ) ≤ 3 * a (j + 1) + 3 * a j + T := by exact_mod_cast h
      clear h hM geo gT
      clear_value T
      generalize (a j : ℝ) = y0 at *
      generalize (a (j + 1) : ℝ) = y1 at *
      generalize (a (j + 2) : ℝ) = y2 at *
      generalize (a (j + 3) : ℝ) = y3 at *
      generalize (M.sum : ℝ) = w at *
      generalize (T : ℝ) = t at *
      simp only [pow_add] at i1 i2 i3 gT' ⊢
      norm_num at i1 i2 i3 gT' ⊢
      rcases h' with h | h | h | h <;> linarith
    by_cases c3 : a (j + 3) ∈ S
    swap
    · obtain ⟨M, h1, h2⟩ := direct (range (j + 3)) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := idx x hx
        refine ⟨i, mem_range.2 (lt_of_le_of_ne hi ?_), rfl⟩; rintro rfl; exact c3 hx)
      exact ⟨M, h1, Or.inl (by omega)⟩
    by_cases c2 : a (j + 2) ∈ S
    swap
    · obtain ⟨M, h1, h2⟩ := direct (insert (j + 3) (range (j + 2))) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := idx x hx
        refine ⟨i, ?_, rfl⟩
        have : i ≠ j + 2 := by rintro rfl; exact c2 hx
        simp only [mem_insert, mem_range]; omega)
      exact ⟨M, h1, Or.inr (Or.inl (by omega))⟩
    have h2A : a (j + 2) ∈ S ∩ A2 := mem_inter.2 ⟨c2, (mA2 _).2 ⟨_, le_rfl, rfl⟩⟩
    by_cases c1 : a (j + 1) ∈ S
    swap
    · rcases Nat.lt_or_ge (a (j + 2) + a (j + 1)) (a (j + 3)) with hgap | hgap
      · obtain ⟨M, h1, h2⟩ := fill_prefix (S := S) hcomp2 (a (j + 1)) (fun x hx hxS => by
            obtain ⟨i, hi, rfl⟩ := (mA x).1 hx
            have n3 : i ≠ j + 3 := by rintro rfl; exact hxS c3
            have n2 : i ≠ j + 2 := by rintro rfl; exact hxS c2
            exact ⟨hmono.monotone (by omega), (mA2 _).2 ⟨i, by omega, rfl⟩⟩)
          {a (j + 3) - a (j + 2)} (fun x hx => by rw [Multiset.mem_singleton.1 hx]; omega)
          (fun M0 h0 x _ hx hx2 => by
            rw [top3 x hx hx2]
            have := hits_add (h0 _ h2A) (Multiset.mem_singleton_self (a (j + 3) - a (j + 2)))
            rwa [Nat.add_sub_cancel' l23.le] at this)
        rw [Multiset.sum_singleton] at h2
        have h3 := ss (insert (j + 2) (range (j + 1))) (S ∩ A2) (fun x hx => by
          obtain ⟨hxS, hx2⟩ := mem_inter.1 hx
          obtain ⟨i, hi, rfl⟩ := (mA2 x).1 hx2
          refine ⟨i, ?_, rfl⟩
          have : i ≠ j + 1 := by rintro rfl; exact c1 hxS
          simp only [mem_insert, mem_range]; omega)
        exact ⟨M, h1, Or.inr (Or.inl (by omega))⟩
      · obtain ⟨M, h1, h2⟩ := direct (insert (j + 3) (insert (j + 2) (range (j + 1)))) (fun x hx => by
          obtain ⟨i, hi, rfl⟩ := idx x hx
          refine ⟨i, ?_, rfl⟩
          have : i ≠ j + 1 := by rintro rfl; exact c1 hx
          simp only [mem_insert, mem_range]; omega)
        exact ⟨M, h1, Or.inr (Or.inr (Or.inl (by omega)))⟩
    have hforb : ∀ x ∈ A, x ∉ S → x ≤ a j ∧ x ∈ A1 := fun x hx hxS => by
      obtain ⟨i, hi, rfl⟩ := (mA x).1 hx
      have n3 : i ≠ j + 3 := by rintro rfl; exact hxS c3
      have n2 : i ≠ j + 2 := by rintro rfl; exact hxS c2
      have n1 : i ≠ j + 1 := by rintro rfl; exact hxS c1
      exact ⟨hmono.monotone (by omega), (mA1 _).2 ⟨i, by omega, rfl⟩⟩
    rcases Nat.lt_or_ge (a (j + 2) + a j) (a (j + 3)) with hgap | hgap
    · obtain ⟨M, h1, h2⟩ := fill_prefix (S := S) hcomp2 (a j) (fun x hx hxS => by
          obtain ⟨h1, h2⟩ := hforb x hx hxS
          obtain ⟨i, hi, rfl⟩ := (mA1 x).1 h2
          exact ⟨h1, (mA2 _).2 ⟨i, by omega, rfl⟩⟩)
        {a (j + 3) - a (j + 2)} (fun x hx => by rw [Multiset.mem_singleton.1 hx]; omega)
        (fun M0 h0 x _ hx hx2 => by
          rw [top3 x hx hx2]
          have := hits_add (h0 _ h2A) (Multiset.mem_singleton_self (a (j + 3) - a (j + 2)))
          rwa [Nat.add_sub_cancel' l23.le] at this)
      rw [Multiset.sum_singleton] at h2
      have h3 := ss (range (j + 3)) (S ∩ A2) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (mA2 x).1 (mem_inter.1 hx).2
        exact ⟨i, mem_range.2 (by omega), rfl⟩)
      exact ⟨M, h1, Or.inr (Or.inl (by omega))⟩
    rcases Nat.lt_or_ge (a (j + 1) + a j) (a (j + 2)) with hgap2 | hgap2
    · have h1A : a (j + 1) ∈ S ∩ A1 := mem_inter.2 ⟨c1, (mA1 _).2 ⟨_, le_rfl, rfl⟩⟩
      obtain ⟨M, h1, h2⟩ := fill_prefix (S := S) hcomp1 (a j) hforb
        {a (j + 2) - a (j + 1), a (j + 3) - a (j + 1)} (fun x hx => by
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> omega)
        (fun M0 h0 x _ hx hx2 => by
          rcases top2 x hx hx2 with rfl | rfl
          · have := hits_add (P := {a (j + 2) - a (j + 1), a (j + 3) - a (j + 1)})
              (d := a (j + 3) - a (j + 1)) (h0 _ h1A) (by simp)
            rwa [Nat.add_sub_cancel' (by omega)] at this
          · have := hits_add (P := {a (j + 2) - a (j + 1), a (j + 3) - a (j + 1)})
              (d := a (j + 2) - a (j + 1)) (h0 _ h1A) (by simp)
            rwa [Nat.add_sub_cancel' (by omega)] at this)
      have h4 : ({a (j + 2) - a (j + 1), a (j + 3) - a (j + 1)} : Multiset ℕ).sum
          = (a (j + 2) - a (j + 1)) + (a (j + 3) - a (j + 1)) := by simp
      rw [h4] at h2
      have h3 := ss (range (j + 2)) (S ∩ A1) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (mA1 x).1 (mem_inter.1 hx).2
        exact ⟨i, mem_range.2 (by omega), rfl⟩)
      exact ⟨M, h1, Or.inr (Or.inr (Or.inl (by omega)))⟩
    · obtain ⟨M, h1, h2⟩ := direct (range (j + 4)) (fun x hx => by
        obtain ⟨i, hi, rfl⟩ := idx x hx; exact ⟨i, mem_range.2 (by omega), rfl⟩)
      have r4 : ∑ t ∈ range (j + 4), a t = T + a (j + 1) + a (j + 2) + a (j + 3) := by
        rw [sum_range_succ, r2]
      exact ⟨M, h1, Or.inr (Or.inr (Or.inr (by omega)))⟩
  have h0 : (0 : ℝ) ≤ 2 * (181 / 100 : ℝ) ^ (j + 4) - 2 := by
    have : (1 : ℝ) ≤ (181 / 100 : ℝ) ^ (j + 4) := one_le_pow₀ (by norm_num)
    linarith
  set U := ⌊2 * (181 / 100 : ℝ) ^ (j + 4) - 2⌋₊ with hU
  have hU1 : (U : ℝ) ≤ 2 * (181 / 100 : ℝ) ^ (j + 4) - 2 := Nat.floor_le h0
  have hU2 : ∀ S ⊆ A, ∃ M, Fills M A S ∧ M.sum ≤ U := fun S hS => by
    obtain ⟨M, hM, h⟩ := main S hS
    exact ⟨M, hM, Nat.le_floor (by linarith)⟩
  have hlt : ∀ x ∈ A, x < U + 1 := by
    intro x hx
    obtain ⟨M, hM, h⟩ := hU2 A Subset.rfl
    obtain ⟨T, hT, -, hs⟩ := (hM.2 x hx).2 hx
    have := sum_le_of_le hT; omega
  have : a (j + 4) ≤ U + 1 := (ha (j + 4)).2 ⟨by omega, fun i hi => hlt _ ((mA _).2 ⟨i, by omega, rfl⟩),
    complete_of_total (Nat.lt_succ_self U) hlt hU2⟩
  have : (a (j + 4) : ℝ) ≤ U + 1 := by exact_mod_cast this
  linarith
end A402167
