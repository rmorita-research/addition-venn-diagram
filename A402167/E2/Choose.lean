module

public import A402167.E2.Compact

@[expose] public section

open Finset

namespace A402167.E2

/-- The multiset with `(g i).2` copies of `(g i).1` for each `i`. -/
def mult {r : ℕ} (g : Fin r → ℕ × ℕ) : Multiset ℕ :=
  ∑ i, Multiset.replicate (g i).2 (g i).1

theorem count_mult {r : ℕ} (g : Fin r → ℕ × ℕ) (d : ℕ) :
    (mult g).count d = ∑ i, if (g i).1 = d then (g i).2 else 0 := by
  classical
  unfold mult
  rw [Multiset.count_sum']
  refine sum_congr rfl fun i _ => ?_
  rw [Multiset.count_replicate]

/-- A multiset with at most `r` part values up to `x` behaves, up to `x`, like some `mult g`. -/
theorem few_parts (m : ℕ → ℕ∞) (hm0 : m 0 = 0) (x r : ℕ)
    (hr : #((range (x + 1)).filter (fun d => m d ≠ 0)) ≤ r) :
    ∃ g ∈ Fintype.piFinset (fun _ : Fin r => range (x + 1) ×ˢ range (x + 1)),
      ∀ y, 1 ≤ y → y ≤ x → (IHits m y ↔ Hits (mult g) y) := by
  classical
  set E := (range (x + 1)).filter (fun d => m d ≠ 0)
  set e := E.equivFin
  let g : Fin r → ℕ × ℕ := fun i =>
    if h : (i : ℕ) < E.card then ((e.symm ⟨i, h⟩ : ℕ), (min (m (e.symm ⟨i, h⟩)) x).toNat) else (0, 0)
  have hval : ∀ d ∈ E, (min (m d) x).toNat ≤ x := by
    intro d _
    have : min (m d) (x : ℕ∞) ≤ x := min_le_right _ _
    have hne : min (m d) (x : ℕ∞) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top x) this
    exact (ENat.toNat_le_toNat this (ENat.natCast_ne_top x)).trans (by simp)
  refine ⟨g, Fintype.mem_piFinset.2 fun i => ?_, fun y hy1 hyx => ?_⟩
  · simp only [g]
    split_ifs with h
    · have hmem := (e.symm ⟨i, h⟩).2
      refine mem_product.2 ⟨(mem_filter.1 hmem).1, mem_range.2 ?_⟩
      have := hval _ hmem; omega
    · simp
  · -- counts of `mult g`
    have hcount : ∀ d, 1 ≤ d → d ≤ x → ((mult g).count d : ℕ∞) = min (m d) x := by
      intro d hd1 hdx
      rw [count_mult]
      by_cases hdE : d ∈ E
      · set j := e ⟨d, hdE⟩
        have hj : (j : ℕ) < r := lt_of_lt_of_le j.2 hr
        rw [sum_eq_single ⟨j, hj⟩]
        · simp only [g, dif_pos j.2]
          have : e.symm ⟨(j : ℕ), j.2⟩ = ⟨d, hdE⟩ := by simp [j]
          simp only [this, if_true]
          rw [ENat.natCast_toNat]
          exact ne_top_of_le_ne_top (ENat.natCast_ne_top x) (min_le_right _ _)
        · intro i _ hi
          by_cases h1 : (i : ℕ) < E.card
          · by_cases h2 : ((e.symm ⟨i, h1⟩ : ℕ)) = d
            · exfalso; apply hi
              have : e.symm ⟨i, h1⟩ = ⟨d, hdE⟩ := Subtype.ext h2
              have h3 : (⟨i, h1⟩ : Fin E.card) = e ⟨d, hdE⟩ := by rw [← this]; simp
              exact Fin.ext (by have := congrArg Fin.val h3; simpa [j] using this)
            · simp [g, h1, h2]
          · have : (0 : ℕ) ≠ d := by omega
            simp [g, h1, this]
        · simp
      · have hmd : m d = 0 := by
          by_contra h; exact hdE (mem_filter.2 ⟨mem_range.2 (by omega), h⟩)
        rw [hmd]
        simp only [zero_le, min_eq_left, Nat.cast_eq_zero]
        refine sum_eq_zero fun i _ => ?_
        by_cases h1 : (i : ℕ) < E.card
        · by_cases h2 : ((e.symm ⟨i, h1⟩ : ℕ)) = d
          · exfalso; apply hdE; rw [← h2]; exact (e.symm ⟨i, h1⟩).2
          · simp [g, h1, h2]
        · have : (0 : ℕ) ≠ d := by omega
          simp [g, h1, this]
    rw [← ihits_count]
    have hloc : ∀ d ≤ y, min (m d) y = min ((mult g).count d : ℕ∞) y := by
      intro d hdy
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [hm0]
        have : ((mult g).count 0 : ℕ∞) = 0 ∨ True := Or.inr trivial
        -- count of 0 is irrelevant only through `min`; compute it
        rw [count_mult]
        have h0 : (∑ i, if (g i).1 = 0 then (g i).2 else 0) = 0 := by
          refine sum_eq_zero fun i _ => ?_
          by_cases h1 : (i : ℕ) < E.card
          · by_cases h2 : ((e.symm ⟨i, h1⟩ : ℕ)) = 0
            · exfalso
              have hmem := (e.symm ⟨i, h1⟩).2
              have : m (e.symm ⟨i, h1⟩) ≠ 0 := (mem_filter.1 hmem).2
              rw [h2, hm0] at this; exact this rfl
            · simp [g, h1, h2]
          · simp [g, h1]
        rw [h0]; simp
      · rw [hcount d hd (by omega)]
        rw [min_assoc, min_eq_right (by exact_mod_cast hyx : (y : ℕ∞) ≤ x)]
    exact ⟨ihits_local hy1 hloc, ihits_local hy1 fun d hd => (hloc d hd).symm⟩

/-- Choose the part of `S` on one block: it avoids a given family, and every multiset realising it
needs more than `r` part values up to `x`. -/
theorem exists_block (I : Finset ℕ) (x r : ℕ) (hI : ∀ y ∈ I, 1 ≤ y ∧ y ≤ x)
    (Fam : Finset (Finset ℕ)) (hcount : (x + 1) ^ (2 * r) + Fam.card < 2 ^ I.card) :
    ∃ T ⊆ I, T ∉ Fam ∧ ∀ m : ℕ → ℕ∞, m 0 = 0 → (∀ y ∈ I, IHits m y ↔ y ∈ T) →
      r < #((range (x + 1)).filter (fun d => m d ≠ 0)) := by
  classical
  set G := Fintype.piFinset (fun _ : Fin r => range (x + 1) ×ˢ range (x + 1))
  set bad := G.image (fun g => I.filter (fun y => Hits (mult g) y)) ∪ Fam
  have hG : G.card = (x + 1) ^ (2 * r) := by
    simp [G, Fintype.card_piFinset, card_product, pow_mul]; ring
  have hbad : bad.card < I.powerset.card := by
    rw [card_powerset]
    calc bad.card ≤ (G.image _).card + Fam.card := card_union_le _ _
      _ ≤ G.card + Fam.card := by gcongr; exact card_image_le
      _ < _ := by rw [hG]; exact hcount
  obtain ⟨T, hT, hTb⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨T, mem_powerset.1 hT, fun h => hTb (mem_union_right _ h), fun m hm0 hmT => ?_⟩
  by_contra hle
  push Not at hle
  obtain ⟨g, hg, hgm⟩ := few_parts m hm0 x r hle
  apply hTb
  refine mem_union_left _ (mem_image.2 ⟨g, hg, ?_⟩)
  ext y
  simp only [mem_filter]
  constructor
  · rintro ⟨hy, h⟩
    exact (hmT y hy).1 ((hgm y (hI y hy).1 (hI y hy).2).2 h)
  · intro hy
    have hyI := mem_powerset.1 hT hy
    exact ⟨hyI, (hgm y (hI y hyI).1 (hI y hyI).2).1 ((hmT y hyI).2 hy)⟩

end A402167.E2
