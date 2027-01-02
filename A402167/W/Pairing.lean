module

public import A402167.W.Sums

@[expose] public section

open Finset

namespace A402167.W

/-- Pairs with distinct coordinates. -/
def PD (P : Finset (ℕ × ℕ)) : Prop :=
  Set.InjOn Prod.fst (P : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (P : Set (ℕ × ℕ)) ∧
    ∀ x ∈ P, ∀ y ∈ P, x.1 ≠ y.2

def elts (P : Finset (ℕ × ℕ)) : Finset ℕ := P.image Prod.fst ∪ P.image Prod.snd

theorem PD.mono {P Q : Finset (ℕ × ℕ)} (h : PD Q) (hPQ : P ⊆ Q) : PD P :=
  ⟨h.1.mono (by simpa using hPQ), h.2.1.mono (by simpa using hPQ),
    fun x hx y hy => h.2.2 x (hPQ hx) y (hPQ hy)⟩

theorem elts_mono {P Q : Finset (ℕ × ℕ)} (hPQ : P ⊆ Q) : elts P ⊆ elts Q :=
  union_subset_union (image_subset_image hPQ) (image_subset_image hPQ)

theorem elts_disj {P Q : Finset (ℕ × ℕ)} (h : PD (P ∪ Q)) (hd : Disjoint P Q) :
    Disjoint (elts P) (elts Q) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [elts, mem_union, mem_image] at ha hb
  have hP : ∀ x ∈ P, x ∈ P ∪ Q := fun x hx => mem_union_left _ hx
  have hQ : ∀ x ∈ Q, x ∈ P ∪ Q := fun x hx => mem_union_right _ hx
  have hne : ∀ x ∈ P, ∀ y ∈ Q, x ≠ y := fun x hx y hy hxy =>
    Finset.disjoint_left.1 hd hx (hxy ▸ hy)
  rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> rcases hb with ⟨y, hy, hxy⟩ | ⟨y, hy, hxy⟩
  · exact hne x hx y hy (h.1 (hP x hx) (hQ y hy) hxy.symm)
  · exact h.2.2 x (hP x hx) y (hQ y hy) hxy.symm
  · exact h.2.2 y (hQ y hy) x (hP x hx) hxy
  · exact hne x hx y hy (h.2.1 (hP x hx) (hQ y hy) hxy.symm)

/-- Pairs with a common gap `b` give an AP of length `#P` with difference `b`. -/
theorem pairs_sums (P : Finset (ℕ × ℕ)) (hP : PD P) (b : ℕ) (hb : ∀ x ∈ P, x.2 = x.1 + b) :
    APin (elts P) (∑ x ∈ P, x.1) b P.card := by
  classical
  intro j hj
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hj
  refine ⟨(P \ T).image Prod.fst ∪ T.image Prod.snd,
    union_subset_union (image_subset_image sdiff_subset) (image_subset_image hT), ?_⟩
  have hdisj : Disjoint ((P \ T).image Prod.fst) (T.image Prod.snd) := by
    rw [Finset.disjoint_left]; intro a ha hb'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 ha; obtain ⟨y, hy, hxy⟩ := mem_image.1 hb'
    exact hP.2.2 x (mem_sdiff.1 hx).1 y (hT hy) hxy.symm
  rw [sum_union hdisj, sum_image (fun x hx y hy h => hP.1 (by simpa using (mem_sdiff.1 hx).1)
      (by simpa using (mem_sdiff.1 hy).1) h),
    sum_image (fun x hx y hy h => hP.2.1 (by simpa using hT hx) (by simpa using hT hy) h)]
  rw [sum_congr rfl (fun x hx => hb x (hT hx)), sum_add_distrib, sum_const, smul_eq_mul, hTc,
    ← add_assoc, sum_sdiff hT]

/-- Pairing consecutive elements: many disjoint pairs with small gaps. -/
theorem pairing (A : Finset ℕ) (X : ℕ) (hA : ∀ a ∈ A, a ≤ X) :
    ∃ P : Finset (ℕ × ℕ), PD P ∧ elts P ⊆ A ∧ A.card / 2 ≤ 2 * P.card ∧
      ∀ x ∈ P, x.1 < x.2 ∧ (x.2 - x.1) * (A.card / 2) ≤ 2 * X := by
  classical
  set n := A.card
  set e := A.orderEmbOfFin rfl
  set f : ℕ → ℕ := fun j => if h : j < n then e ⟨j, h⟩ else X with hf
  have fmono : Monotone f := by
    intro i j hij
    simp only [hf]
    split_ifs with h1 h2 h2
    · exact e.monotone (Fin.mk_le_mk.2 hij)
    · exact hA _ (A.orderEmbOfFin_mem rfl _)
    · omega
    · exact le_rfl
  have fsm : ∀ i j, i < j → j < n → f i < f j := by
    intro i j hij hj
    simp only [hf, dif_pos hj, dif_pos (show i < n by omega)]
    exact e.strictMono (Fin.mk_lt_mk.2 hij)
  have fmem : ∀ j < n, f j ∈ A := by
    intro j hj; simp only [hf, dif_pos hj]; exact A.orderEmbOfFin_mem rfl _
  set p := n / 2
  have tele : ∀ k, ∑ i ∈ range k, (f (2 * i + 1) - f (2 * i)) ≤ f (2 * k) - f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h1 := fmono (show 2 * k + 1 ≤ 2 * (k + 1) by omega)
      have h2 := fmono (show 0 ≤ 2 * k by omega)
      have h3 := fmono (show 2 * k ≤ 2 * k + 1 by omega)
      omega
  have hsum : ∑ i ∈ range p, (f (2 * i + 1) - f (2 * i)) ≤ X := by
    refine (tele p).trans ?_
    have : f (2 * p) ≤ X := by
      simp only [hf]; split_ifs with h
      · exact hA _ (A.orderEmbOfFin_mem rfl _)
      · exact le_rfl
    omega
  set good := (range p).filter (fun i => (f (2 * i + 1) - f (2 * i)) * p ≤ 2 * X)
  set bad := (range p).filter (fun i => ¬ (f (2 * i + 1) - f (2 * i)) * p ≤ 2 * X)
  have hgb : good.card + bad.card = p := by
    rw [card_filter_add_card_filter_not, card_range]
  have hbad : 2 * bad.card ≤ p := by
    by_cases hX : X = 0
    · have : bad = ∅ := by
        rw [filter_eq_empty_iff]; intro i hi; push Not
        have := hsum; rw [hX] at this; rw [hX]
        have hle := single_le_sum (f := fun i => f (2 * i + 1) - f (2 * i))
          (fun _ _ => Nat.zero_le _) hi
        have : f (2 * i + 1) - f (2 * i) = 0 := by omega
        rw [this]; simp
      simp [this]
    · by_contra hc; push Not at hc
      have : bad.card * (2 * X) < p * X := by
        calc bad.card * (2 * X) < ∑ i ∈ bad, (f (2 * i + 1) - f (2 * i)) * p := by
              rw [← smul_eq_mul, ← sum_const]
              refine sum_lt_sum_of_nonempty ?_ fun i hi => by
                have := (mem_filter.1 hi).2; push Not at this; exact this
              rw [← card_pos]; omega
          _ = (∑ i ∈ bad, (f (2 * i + 1) - f (2 * i))) * p := by rw [sum_mul]
          _ ≤ X * p := Nat.mul_le_mul_right _
              ((sum_le_sum_of_subset (filter_subset _ _)).trans hsum)
          _ = p * X := mul_comm _ _
      have hX' : 0 < X := Nat.pos_of_ne_zero hX
      nlinarith
  have hinj : ∀ i ∈ good, ∀ j ∈ good, f (2 * i) = f (2 * j) → i = j := by
    intro i hi j hj h
    have hi' := mem_range.1 (mem_filter.1 hi).1; have hj' := mem_range.1 (mem_filter.1 hj).1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have := fsm (2 * i) (2 * j) (by omega) (by omega); omega
    · have := fsm (2 * j) (2 * i) (by omega) (by omega); omega
  refine ⟨good.image (fun i => (f (2 * i), f (2 * i + 1))), ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ hx _ hy h
    simp only [coe_image, Set.mem_image, mem_coe] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    simp only at h; rw [hinj i hi j hj h]
  · rintro _ hx _ hy h
    simp only [coe_image, Set.mem_image, mem_coe] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    simp only at h
    have hi' := mem_range.1 (mem_filter.1 hi).1; have hj' := mem_range.1 (mem_filter.1 hj).1
    have : i = j := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := fsm (2 * i + 1) (2 * j + 1) (by omega) (by omega); omega
      · have := fsm (2 * j + 1) (2 * i + 1) (by omega) (by omega); omega
    rw [this]
  · intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx; obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
    have hi' := mem_range.1 (mem_filter.1 hi).1; have hj' := mem_range.1 (mem_filter.1 hj).1
    simp only
    intro h
    rcases Nat.lt_or_gt_of_ne (show 2 * i ≠ 2 * j + 1 by omega) with hlt | hlt
    · have := fsm _ _ hlt (by omega); omega
    · have := fsm _ _ hlt (by omega); omega
  · intro a ha
    simp only [elts, mem_union, mem_image] at ha
    rcases ha with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ <;> obtain ⟨i, hi, rfl⟩ := hx <;>
      have hi' := mem_range.1 (mem_filter.1 hi).1 <;> exact fmem _ (by omega)
  · rw [card_image_of_injOn]
    · omega
    · intro i hi j hj h; simp only [Prod.mk.injEq] at h; exact hinj i hi j hj h.1
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have hi' := mem_range.1 (mem_filter.1 hi).1
    exact ⟨fsm _ _ (by omega) (by omega), (mem_filter.1 hi).2⟩

end A402167.W
