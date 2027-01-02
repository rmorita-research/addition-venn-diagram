module

public import A402167.W.Seed
public import A402167.W.Double
public import A402167.W.Final4

@[expose] public section

open Finset

namespace A402167.W

set_option maxHeartbeats 4000000 in
/-- One attempt in the current units: success, or a common factor of almost all elements. -/
theorem core_step (N X H m : ℕ) (E : Finset ℕ) (hE : ∀ x ∈ E, 1 ≤ x ∧ x ≤ X) (hXN : X ≤ N)
    (hN1 : 1 ≤ N) (hHN : 2 * N ≤ 2 ^ H) (hm4 : 4 ≤ m) (hmN : m ≤ N)
    (h1 : 12 * H * (2 * N / (m / 2)) ≤ m / 2 / 2)
    (h2 : 384 * H * N ≤ m * (m / 2))
    (h3 : 16 * (H * H) * ((2 * N / (m / 2)) * (2 * N / (m / 2)) + 44 * N) ≤ m * m)
    (h4 : 16 * N ≤ m * m)
    (hcard : (H + 3) * m ≤ E.card) :
    (∃ e k, 1 ≤ e ∧ e * (m / 2) ≤ 2 * X ∧ 1 ≤ k ∧ ∀ j ≤ 4 * N, (k + j) * e ∈ S0 E) ∨
    (∃ p, 2 ≤ p ∧ ∃ E' ⊆ E, E.card ≤ E'.card + 2 * m ∧ ∀ x ∈ E', p ∣ x) := by
  classical
  have hH1 : 1 ≤ H := by
    by_contra hc; push Not at hc; have : H = 0 := by omega
    rw [this] at hHN; simp at hHN; omega
  set D1 := 2 * N / (m / 2) with hD1
  obtain ⟨E1, hE1, hE1c⟩ := exists_subset_card_eq (show m ≤ E.card by nlinarith)
  have hmH : m < 2 ^ H := by omega
  obtain ⟨F1, hF1, a, d, t, hd1, hdX, hmt, hAP⟩ := seed E1 X H
    (fun x hx => (hE x (hE1 hx)).2) (by omega) (by omega)
    (by rw [hE1c]; exact le_trans (Nat.mul_le_mul_left _
      (Nat.div_le_div_right (by omega))) h1)
  rw [hE1c] at hdX hmt
  have hm2 : 0 < m / 2 := by omega
  have hdD : d ≤ D1 := by
    rw [hD1, Nat.le_div_iff_mul_le hm2]
    exact hdX.trans (by omega)
  have h48 : 48 * H * D1 ≤ m := by
    have : 48 * H * D1 = 4 * (12 * H * D1) := by ring
    omega
  have hdm : d ≤ m := by nlinarith
  obtain ⟨Rv, hRvsub, hRvc, hres⟩ := reserve d hd1 (E \ E1)
  rcases hres with hall | ⟨p, hp, hpdiv⟩
  swap
  · right
    refine ⟨p, hp, (E \ E1) \ Rv, sdiff_subset.trans sdiff_subset, ?_, hpdiv⟩
    rw [card_sdiff_of_subset hRvsub, card_sdiff_of_subset hE1]
    omega
  left
  set R := (E \ E1) \ Rv with hR
  have hRc : (H + 1) * m ≤ R.card := by
    rw [hR, card_sdiff_of_subset hRvsub, card_sdiff_of_subset hE1]
    have : (H + 3) * m = (H + 1) * m + 2 * m := by ring
    omega
  have hRsub : R ⊆ E := sdiff_subset.trans sdiff_subset
  have hF1R : Disjoint F1 R := by
    rw [Finset.disjoint_left]; intro x hx hxR
    exact (mem_sdiff.1 (mem_sdiff.1 hxR).1).2 (hF1 hx)
  have ht1 : 1 ≤ t := by
    by_contra hc; push Not at hc; have : t = 0 := by omega
    rw [this] at hmt; simp at hmt; omega
  have h8 : 8 * N ≤ m * t := by
    have : 48 * H * (8 * N) ≤ 48 * H * (m * t) := by
      calc 48 * H * (8 * N) = 384 * H * N := by ring
        _ ≤ m * (m / 2) := h2
        _ ≤ m * (48 * H * t) := Nat.mul_le_mul_left _ hmt
        _ = 48 * H * (m * t) := by ring
    exact Nat.le_of_mul_le_mul_left this (by omega)
  obtain ⟨R', hR'sub, hR'c, a', t', hAP', htt, hfin⟩ := double_iter N d m hd1 h4 H F1 R a t hF1R
    (fun x hx => ⟨(hE x (hRsub hx)).1, (hE x (hRsub hx)).2.trans hXN⟩)
    (by nlinarith) hAP ht1 h8
  have htd : N ≤ t' * d := by
    rcases hfin with h | h
    · exact h
    · have : 2 ^ H ≤ t' := le_trans (Nat.le_mul_of_pos_right _ ht1) h
      nlinarith
  obtain ⟨G4, hG4, hG4c⟩ := exists_subset_card_eq (show m ≤ (R \ R').card by
    rw [card_sdiff_of_subset hR'sub]
    have : (H + 1) * m = H * m + m := by ring
    omega)
  set S := G4.image (· % d) with hS
  set f : ℕ → ℕ := fun c => (G4.filter (fun x => x % d = c)).card with hf
  have hfS : ∀ c ∈ S, 1 ≤ f c ∧ f c < 2 ^ H := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
    refine ⟨card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩, ?_⟩
    exact lt_of_le_of_lt ((card_le_card (filter_subset _ _)).trans hG4c.le) hmH
  have hSne : S.Nonempty := by
    refine Nonempty.image ?_ _; rw [← card_pos]; omega
  have hsumS : ∑ c ∈ S, f c = m := by rw [← hG4c]; exact (card_eq_sum_card_image _ G4).symm
  obtain ⟨k, hk, Bc, hBcS, hBcr, hsumle⟩ := dyadic S f H hfS hSne
  rw [hsumS] at hsumle
  set r := 2 ^ k with hr
  set s := Bc.card with hs
  have hBc : ∀ c ∈ Bc, c < d := by
    intro c hc; obtain ⟨x, _, rfl⟩ := mem_image.1 (hBcS hc); exact Nat.mod_lt _ (by omega)
  have hsd : s ≤ d := by
    have : Bc ⊆ range d := fun c hc => mem_range.2 (hBc c hc)
    simpa using card_le_card this
  set B := 3 * (d / s) with hB
  have hs1 : 1 ≤ s := by
    by_contra hc; push Not at hc; have : s = 0 := by omega
    rw [this] at hsumle; simp at hsumle; omega
  have h4B : 4 * B ≤ r := by
    have e1 : 24 * H * d ≤ m := by nlinarith
    have e2 : 12 * d ≤ r * s := by nlinarith
    have e3 : d / s * s ≤ d := Nat.div_mul_le_self d s
    have e4 : 12 * (d / s) * s ≤ r * s := by nlinarith
    have := Nat.le_of_mul_le_mul_right e4 hs1
    omega
  set np := r - 2 * B with hnp
  -- choose the class sets
  have hch1 : ∀ c, ∃ Cl ⊆ G4.filter (fun x => x % d = c), (c ∈ Bc → Cl.card = r) := by
    intro c
    by_cases hc : c ∈ Bc
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (hBcr c hc); exact ⟨T, hT, fun _ => hTc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hc⟩
  choose Cl hClsub hClc using hch1
  have hch2 : ∀ c, ∃ L ⊆ Cl c, (c ∈ Bc → L.card = B) := by
    intro c
    by_cases hc : c ∈ Bc
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show B ≤ (Cl c).card by rw [hClc c hc]; omega)
      exact ⟨T, hT, fun _ => hTc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hc⟩
  choose L hLsub hLc using hch2
  have hch3 : ∀ c, ∃ U ⊆ Cl c \ L c, (c ∈ Bc → U.card = B) := by
    intro c
    by_cases hc : c ∈ Bc
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (show B ≤ (Cl c \ L c).card by
        rw [card_sdiff_of_subset (hLsub c), hClc c hc, hLc c hc]; omega)
      exact ⟨T, hT, fun _ => hTc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hc⟩
  choose U hUsub hUc using hch3
  set Pp : ℕ → Finset ℕ := fun c => (Cl c \ L c) \ U c with hPp
  have hClG : ∀ c, Cl c ⊆ G4 := fun c => (hClsub c).trans (filter_subset _ _)
  have hPLU : ∀ c, Pp c ∪ L c ∪ U c ⊆ Cl c := by
    intro c
    refine union_subset (union_subset (sdiff_subset.trans sdiff_subset) (hLsub c))
      ((hUsub c).trans sdiff_subset)
  set Bu := Bc.biUnion (fun c => Pp c ∪ L c ∪ U c) with hBu
  have hBuG : Bu ⊆ G4 := by
    intro x hx; obtain ⟨c, _, hxc⟩ := mem_biUnion.1 hx; exact hClG c (hPLU c hxc)
  have hG4R : G4 ⊆ R \ R' := hG4
  -- numeric condition for the final step
  have hbig : 11 * N ≤ s * (s * gain np) := by
    have e1 : r ≤ 2 * np := by omega
    have e2 : np * np ≤ 4 * gain np + 1 := four_gain np
    have e3 : m ≤ 4 * H * (np * s) := by
      have : r * s ≤ 2 * np * s := Nat.mul_le_mul_right _ e1
      calc m ≤ 2 * H * (r * s) := hsumle
        _ ≤ 2 * H * (2 * np * s) := Nat.mul_le_mul_left _ this
        _ = 4 * H * (np * s) := by ring
    have e4 : m * m ≤ 16 * (H * H) * (s * s * (np * np)) := by
      have := Nat.mul_le_mul e3 e3
      calc m * m ≤ 4 * H * (np * s) * (4 * H * (np * s)) := this
        _ = 16 * (H * H) * (s * s * (np * np)) := by ring
    have e5 : s * s ≤ D1 * D1 := Nat.mul_le_mul (hsd.trans hdD) (hsd.trans hdD)
    have e7 : s * s * (np * np) ≤ 4 * (s * (s * gain np)) + s * s := by
      have := Nat.mul_le_mul_left (s * s) e2
      calc s * s * (np * np) ≤ s * s * (4 * gain np + 1) := this
        _ = 4 * (s * (s * gain np)) + s * s := by ring
    have e6 : 16 * (H * H) * (44 * N) ≤ 16 * (H * H) * (4 * (s * (s * gain np))) := by
      have a1 := Nat.mul_le_mul_left (16 * (H * H)) e7
      have a2 := Nat.mul_le_mul_left (16 * (H * H)) e5
      have a3 : 16 * (H * H) * (D1 * D1 + 44 * N) = 16 * (H * H) * (D1 * D1) +
        16 * (H * H) * (44 * N) := by ring
      have a4 : 16 * (H * H) * (4 * (s * (s * gain np)) + s * s) =
        16 * (H * H) * (4 * (s * (s * gain np))) + 16 * (H * H) * (s * s) := by ring
      omega
    have : 44 * N ≤ 4 * (s * (s * gain np)) :=
      Nat.le_of_mul_le_mul_left e6 (by positivity)
    omega
  obtain ⟨e, k', he1, hed, hk1, hfinal⟩ := final_step N d t' a' hd1 hN1 (F1 ∪ R') Rv hAP' htd
    hall Bc hBc np Pp L U
    (fun c hc x hx => by
      have hxC := hPLU c hx
      refine ⟨(mem_filter.1 (hClsub c hxC)).2, ?_⟩
      have := hG4R (hClG c hxC)
      exact (hE x (hRsub (mem_sdiff.1 this).1)).2.trans hXN)
    (fun c hc => by
      refine ⟨?_, by rw [hLc c hc], by rw [hUc c hc]⟩
      simp only [hPp]
      rw [card_sdiff_of_subset ((hUsub c)), card_sdiff_of_subset (hLsub c), hClc c hc,
        hLc c hc, hUc c hc]
      omega)
    (fun c _ => by
      rw [Finset.disjoint_left]; intro x hx hx'
      exact (mem_sdiff.1 (mem_sdiff.1 hx).1).2 hx')
    (fun c _ => by
      rw [Finset.disjoint_left]; intro x hx hx'
      exact (mem_sdiff.1 hx).2 hx')
    (fun c _ => by
      rw [Finset.disjoint_left]; intro x hx hx'
      exact (mem_sdiff.1 (hUsub c hx')).2 hx)
    (by
      rw [Finset.disjoint_left]; intro x hx hx'
      have hxG : x ∈ Rv ∨ x ∈ R \ R' := by
        rcases mem_union.1 hx' with h | h
        · exact Or.inl h
        · exact Or.inr (hG4R (hBuG h))
      rcases mem_union.1 hx with h | h
      · have hxE1 := hF1 h
        rcases hxG with h' | h'
        · exact (mem_sdiff.1 (hRvsub h')).2 hxE1
        · exact (mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h').1).1).2 hxE1
      · have hxR := hR'sub h
        rcases hxG with h' | h'
        · exact (mem_sdiff.1 hxR).2 h'
        · exact (mem_sdiff.1 h').2 h)
    (by
      rw [Finset.disjoint_left]; intro x hx hx'
      have := (mem_sdiff.1 (hG4R (hBuG hx'))).1
      exact (mem_sdiff.1 this).2 hx)
    hbig
  refine ⟨e, k', he1, le_trans (Nat.mul_le_mul_right _ hed) hdX, hk1, fun j hj => ?_⟩
  refine S0_mono ?_ (hfinal j hj)
  intro x hx
  simp only [mem_union] at hx
  rcases hx with ((h | h) | h) | h
  · exact hE1 (hF1 h)
  · exact hRsub (hR'sub h)
  · exact (mem_sdiff.1 (hRvsub h)).1
  · exact hRsub (mem_sdiff.1 (hG4R (hBuG h))).1

end A402167.W
