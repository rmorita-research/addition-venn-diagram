module

public import A402167.E2.Lemma3

@[expose] public section

open Finset

namespace A402167.E2

/-- `x` is a sum of one or more parts of the (possibly infinite) multiset with multiplicities `m`. -/
def IHits (m : ℕ → ℕ∞) (x : ℕ) : Prop :=
  ∃ T : Multiset ℕ, (∀ d, (T.count d : ℕ∞) ≤ m d) ∧ T ≠ 0 ∧ T.sum = x

/-- Toggling: from one representation of `y`, signed sums give more hits. -/
theorem toggle {m : ℕ → ℕ∞} {T : Multiset ℕ} (hT : ∀ d, (T.count d : ℕ∞) ≤ m d)
    (σ : ℕ → ℤ) (hσ : ∀ q, σ q = if 0 < T.count q then -1 else 1)
    (F : Finset ℕ) (hF : ∀ q ∈ F, m q ≠ 0) (z : ℕ) (hz : (z : ℤ) = T.sum + ∑ q ∈ F, σ q * q)
    (hz0 : 0 < z) : IHits m z := by
  classical
  set Fn := F.filter (fun q => 0 < T.count q)
  set Fp := F.filter (fun q => ¬ 0 < T.count q)
  have hFn : Fn.val ≤ T := by
    rw [Multiset.le_iff_count]; intro q
    by_cases hq : q ∈ Fn
    · rw [Multiset.count_eq_one_of_mem Fn.nodup hq]; exact (mem_filter.1 hq).2
    · rw [Multiset.count_eq_zero_of_notMem hq]; exact Nat.zero_le _
  have hsplit : ∑ q ∈ F, σ q * (q : ℤ) = ∑ q ∈ Fp, (q : ℤ) - ∑ q ∈ Fn, (q : ℤ) := by
    rw [← sum_filter_add_sum_filter_not F (fun q => 0 < T.count q)]
    have h1 : ∑ q ∈ Fn, σ q * (q : ℤ) = ∑ q ∈ Fn, -(q : ℤ) :=
      sum_congr rfl fun q hq => by rw [hσ q, if_pos (mem_filter.1 hq).2]; ring
    have h2 : ∑ q ∈ Fp, σ q * (q : ℤ) = ∑ q ∈ Fp, (q : ℤ) :=
      sum_congr rfl fun q hq => by rw [hσ q, if_neg (mem_filter.1 hq).2]; ring
    rw [h1, h2, sum_neg_distrib]; ring
  have e1 : Fn.val.sum = ∑ q ∈ Fn, q := by rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  have e2 : Fp.val.sum = ∑ q ∈ Fp, q := by rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
  have h2 : (T - Fn.val).sum + Fn.val.sum = T.sum := by
    rw [← Multiset.sum_add, tsub_add_cancel_of_le hFn]
  have hsumZ : (((T - Fn.val + Fp.val).sum : ℕ) : ℤ) = z := by
    rw [Multiset.sum_add, hz, hsplit, ← Nat.cast_sum, ← Nat.cast_sum, ← e1, ← e2]
    have := congrArg (fun n : ℕ => (n : ℤ)) h2
    simp only [Nat.cast_add] at this
    push_cast
    linarith
  refine ⟨T - Fn.val + Fp.val, fun d => ?_, ?_, ?_⟩
  · rw [Multiset.count_add, Multiset.count_sub]
    by_cases hd : d ∈ Fp
    · have h1 : T.count d = 0 := by have := (mem_filter.1 hd).2; omega
      rw [Multiset.count_eq_one_of_mem Fp.nodup hd, h1]
      have := hF d (mem_filter.1 hd).1
      simp only [zero_tsub, zero_add, Nat.cast_one]
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr this)
    · rw [Multiset.count_eq_zero_of_notMem (s := Fp.val) hd, add_zero]
      exact le_trans (by exact_mod_cast Nat.sub_le _ _) (hT d)
  · intro h0
    rw [h0] at hsumZ; simp at hsumZ; omega
  · exact_mod_cast hsumZ

/-- **Lemma 4**: if the distinct parts satisfy the conclusion of Lemma 3, the set of
hits is eventually periodic. -/
theorem lemma4 (m : ℕ → ℕ∞) (p : ℕ → ℕ) (hp : StrictMono p) (hpm : ∀ i, m (p i) ≠ 0)
    (D H : ℕ) (hD : 1 ≤ D)
    (hL3 : ∀ σ : ℕ → ℤ, (∀ q, σ q = 1 ∨ σ q = -1) → (∃ i1, ∀ j ≥ i1, σ (p j) = 1) →
      ∀ j ≥ H, ∃ F : Finset ℕ, (∀ q ∈ F, ∃ i, q = p i) ∧ ((j * D : ℕ) : ℤ) = ∑ q ∈ F, σ q * q) :
    ∃ x0, ∀ x ≥ x0, IHits m x ↔ IHits m (x + D) := by
  classical
  -- step A
  have stepA : ∀ y, IHits m y → ∀ j, H + 1 ≤ j → IHits m (y + j * D) := by
    intro y ⟨T, hT, hT0, hTs⟩ j hj
    set σ : ℕ → ℤ := fun q => if 0 < T.count q then -1 else 1
    have hσ : ∀ q, σ q = 1 ∨ σ q = -1 := fun q => by
      by_cases h : 0 < T.count q <;> simp [σ, h]
    have hev : ∃ i1, ∀ j ≥ i1, σ (p j) = 1 := by
      refine ⟨T.sup + 1, fun j hj => ?_⟩
      have h1 : j ≤ p j := hp.id_le j
      have h2 : T.count (p j) = 0 := by
        rw [Multiset.count_eq_zero]; intro hm
        have := Multiset.le_sup hm
        omega
      simp [σ, h2]
    obtain ⟨F, hF, hsum⟩ := hL3 σ hσ hev j (by omega)
    refine toggle hT σ (fun q => rfl) F (fun q hq => by obtain ⟨i, rfl⟩ := hF q hq; exact hpm i)
      (y + j * D) ?_ (by have : 0 < j * D := Nat.mul_pos (by omega) (by omega); omega)
    rw [← hTs]; push_cast; rw [← hsum]; push_cast; ring
  -- least hit in each class
  let hasHit : ℕ → Prop := fun r => ∃ y, y % D = r ∧ IHits m y
  let yr : ℕ → ℕ := fun r => if h : hasHit r then Nat.find h else 0
  have hyr : ∀ r (h : hasHit r), (yr r) % D = r ∧ IHits m (yr r) ∧ ∀ y, y % D = r → IHits m y → yr r ≤ y := by
    intro r h
    have hs := Nat.find_spec h
    refine ⟨?_, ?_, fun y hy hh => ?_⟩
    · simp only [yr, dite_cond_eq_true (eq_true h)]; exact hs.1
    · simp only [yr, dite_cond_eq_true (eq_true h)]; exact hs.2
    · simp only [yr, dite_cond_eq_true (eq_true h)]; exact Nat.find_min' h ⟨hy, hh⟩
  set x0 := ∑ r ∈ range D, yr r + (H + 1) * D
  have hyr_le : ∀ r < D, yr r ≤ ∑ r ∈ range D, yr r := fun r hr =>
    single_le_sum (f := yr) (fun _ _ => Nat.zero_le _) (mem_range.2 hr)
  have shift : ∀ a b, a % D = b % D → b ≤ a → H + 1 ≤ (a - b) / D → IHits m b → IHits m a := by
    intro a b hab hba hj hb
    have h0 : (a - b) % D = 0 := Nat.sub_mod_eq_zero_of_mod_eq hab
    have h1 : (a - b) / D * D = a - b := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h0)
    have := stepA b hb _ hj
    rwa [h1, Nat.add_sub_cancel' hba] at this
  have hDpos : 0 < D := by omega
  refine ⟨x0, fun x hx => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hh : hasHit (x % D) := ⟨x, rfl, h⟩
    obtain ⟨h1, h2, h3⟩ := hyr _ hh
    have hle := hyr_le (x % D) (Nat.mod_lt _ hDpos)
    refine shift (x + D) (yr (x % D)) (by rw [h1]; simp) (by omega) ?_ h2
    rw [Nat.le_div_iff_mul_le hDpos]
    have : (H + 1) * D ≤ x - ∑ r ∈ range D, yr r := by omega
    omega
  · have hmod : (x + D) % D = x % D := by simp
    have hh : hasHit (x % D) := ⟨x + D, hmod, h⟩
    obtain ⟨h1, h2, h3⟩ := hyr _ hh
    have hle := hyr_le (x % D) (Nat.mod_lt _ hDpos)
    refine shift x (yr (x % D)) h1.symm (by omega) ?_ h2
    rw [Nat.le_div_iff_mul_le hDpos]
    omega

end A402167.E2
