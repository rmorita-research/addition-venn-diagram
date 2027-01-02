module

public import A402167.E2.Lemma4
public import A402167.Defs

@[expose] public section

open Finset Filter Topology

namespace A402167.E2

theorem count_le_of_sum {T : Multiset ℕ} {x d : ℕ} (hd : 1 ≤ d) (hs : T.sum = x) :
    T.count d ≤ x := by
  have h1 : Multiset.replicate (T.count d) d ≤ T := Multiset.le_count_iff_replicate_le.1 le_rfl
  obtain ⟨R, hR⟩ := Multiset.le_iff_exists_add.1 h1
  have h2 : (Multiset.replicate (T.count d) d).sum ≤ T.sum := by
    conv_rhs => rw [hR]
    rw [Multiset.sum_add]; omega
  have : T.count d * d ≤ x := by
    rw [← hs]; simpa [Multiset.sum_replicate] using h2
  nlinarith

/-- `IHits m x` depends only on the values `min (m d) x`, `d ≤ x`. -/
theorem ihits_local {m m' : ℕ → ℕ∞} {x : ℕ} (hx : 1 ≤ x)
    (h : ∀ d ≤ x, min (m d) x = min (m' d) x) (H : IHits m x) : IHits m' x := by
  classical
  obtain ⟨T, hT, hT0, hTs⟩ := H
  set T' := T.filter (· ≠ 0)
  have hs : T'.sum = x := by
    change (T.filter (· ≠ 0)).sum = x
    rw [← hTs]
    conv_rhs => rw [← Multiset.filter_add_not (· ≠ 0) T]
    rw [Multiset.sum_add]
    have : (T.filter fun y => ¬ y ≠ 0).sum = 0 :=
      Multiset.sum_eq_zero fun y hy => by simpa using (Multiset.mem_filter.1 hy).2
    omega
  refine ⟨T', fun d => ?_, fun h0 => by rw [h0] at hs; simp at hs; omega, hs⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [T']
  · have hc : T'.count d = T.count d := by
      simp only [T', Multiset.count_filter]; simp [hd.ne']
    rw [hc]
    by_cases h0 : T.count d = 0
    · simp [h0]
    · have hmem : d ∈ T := Multiset.count_ne_zero.1 h0
      have hdx : d ≤ x := hTs ▸ Multiset.le_sum_of_mem hmem
      have h1 : (T.count d : ℕ∞) ≤ min (m d) x :=
        le_min (hT d) (by exact_mod_cast count_le_of_sum hd hTs)
      rw [h d hdx] at h1
      exact h1.trans (min_le_left _ _)

theorem ihits_count (M : Multiset ℕ) (x : ℕ) :
    IHits (fun d => (M.count d : ℕ∞)) x ↔ Hits M x := by
  constructor
  · rintro ⟨T, hT, hT0, hs⟩
    exact ⟨T, Multiset.le_iff_count.2 fun d => by have := hT d; simp only at this; exact_mod_cast this, hT0, hs⟩
  · rintro ⟨T, hT, hT0, hs⟩
    exact ⟨T, fun d => by simp only; exact_mod_cast Multiset.le_iff_count.1 hT d, hT0, hs⟩

theorem nhds_min (t : ℕ∞) {x : ℕ} (hx : 1 ≤ x) : {s : ℕ∞ | min s x = min t x} ∈ 𝓝 t := by
  by_cases ht : t < x
  · have htop : t ≠ ⊤ := ne_top_of_lt ht
    exact mem_of_superset ((ENat.isOpen_singleton htop).mem_nhds rfl) (by
      intro s hs; rw [Set.mem_singleton_iff] at hs; simp [hs])
  · push Not at ht
    have h1 : (((x - 1 : ℕ)) : ℕ∞) < t :=
      lt_of_lt_of_le (by exact_mod_cast (show x - 1 < x by omega)) ht
    refine mem_of_superset (isOpen_Ioi.mem_nhds h1) ?_
    intro s hs
    have h2 : (((x - 1 : ℕ)) : ℕ∞) + 1 ≤ s := Order.add_one_le_of_lt hs
    have h3 : (x : ℕ∞) ≤ s := by
      have : (((x - 1 : ℕ)) : ℕ∞) + 1 = x := by
        rw [show x = (x - 1) + 1 from by omega]; push_cast; simp
      rwa [this] at h2
    simp only [Set.mem_ofPred_eq, min_eq_right h3, min_eq_right ht]

/-- **Lemma 1** (compactness): a set realised on every initial segment of `A` is realised on all
of `A` by a single multiset with possibly infinite multiplicities. -/
theorem lemma1 (a : ℕ → ℕ) (hpos : ∀ n, 1 ≤ a n) (hC : ∀ n, Complete ((range n).image a))
    (S : Set ℕ) : ∃ m : ℕ → ℕ∞, m 0 = 0 ∧ ∀ n, IHits m (a n) ↔ a n ∈ S := by
  classical
  have hM : ∀ n, ∃ M, Fills M ((range (n + 1)).image a) (((range (n + 1)).image a).filter (· ∈ S)) :=
    fun n => hC (n + 1) _ (filter_subset _ _)
  choose M hM using hM
  set f : ℕ → ℕ → ℕ∞ := fun n d => ((M n).count d : ℕ∞)
  obtain ⟨m, -, hm⟩ := (isCompact_univ (X := ℕ → ℕ∞)).exists_mapClusterPt (f := atTop) (u := f)
    (by simp)
  rw [mapClusterPt_iff_frequently] at hm
  refine ⟨m, ?_, fun n => ?_⟩
  · by_contra h0
    have hV : {g : ℕ → ℕ∞ | g 0 ≠ 0} ∈ 𝓝 m :=
      (continuous_apply 0).continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds h0)
    obtain ⟨k, hk⟩ := (hm _ hV).exists
    apply hk
    simp only [f, Nat.cast_eq_zero, Multiset.count_eq_zero]
    intro h; have := (hM k).1 0 h; omega
  · set x := a n
    have hx := hpos n
    set U : Set (ℕ → ℕ∞) := ⋂ d ∈ range (x + 1), (fun g => g d) ⁻¹' {s | min s x = min (m d) x}
    have hU : U ∈ 𝓝 m := by
      refine (biInter_finset_mem _).2 fun d _ => ?_
      exact (continuous_apply d).continuousAt.preimage_mem_nhds (nhds_min (m d) hx)
    obtain ⟨k, hkU, hkn⟩ := ((hm U hU).and_eventually (eventually_ge_atTop n)).exists
    have hloc : ∀ d ≤ x, min (m d) x = min (f k d) x := by
      intro d hd
      have := Set.mem_iInter₂.1 hkU d (mem_range.2 (by omega))
      exact this.symm
    have hxk : x ∈ (range (k + 1)).image a := mem_image.2 ⟨n, mem_range.2 (by omega), rfl⟩
    have e1 : IHits m x ↔ IHits (f k) x :=
      ⟨ihits_local hx hloc, ihits_local hx fun d hd => (hloc d hd).symm⟩
    rw [e1, ihits_count, (hM k).2 x hxk, mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hxk, h⟩⟩

end A402167.E2
