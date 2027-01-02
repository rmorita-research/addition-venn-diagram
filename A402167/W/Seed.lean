module

public import A402167.W.Pairing
public import A402167.W.Dyadic

@[expose] public section

open Finset

namespace A402167.W

theorem APin.extend_multi_family {ι : Type*} [DecidableEq ι] (I : Finset ι) (G : ι → Finset ℕ)
    (hG : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (G i) (G j)) (F : Finset ℕ)
    (hFG : ∀ i ∈ I, Disjoint F (G i)) {a d t : ℕ} (h : APin F a d t) (x q C : ι → ℕ)
    (hx : ∀ i ∈ I, ∀ c ≤ C i, x i + c * q i * d ∈ S0 (G i))
    (hq : ∀ i ∈ I, q i ≤ t + 1) :
    ∃ a', APin (F ∪ I.biUnion G) a' d (t + ∑ i ∈ I, C i * q i) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨a, by simpa using h⟩
  | insert i I hi ih =>
    obtain ⟨a', ih'⟩ := ih (fun a ha b hb hab => hG a (mem_insert_of_mem ha) b
      (mem_insert_of_mem hb) hab) (fun j hj => hFG j (mem_insert_of_mem hj))
      (fun j hj => hx j (mem_insert_of_mem hj)) (fun j hj => hq j (mem_insert_of_mem hj))
    have hdis : Disjoint (F ∪ I.biUnion G) (G i) := by
      rw [disjoint_union_left]
      refine ⟨hFG i (mem_insert_self _ _), ?_⟩
      rw [disjoint_biUnion_left]
      intro j hj
      exact hG j (mem_insert_of_mem hj) i (mem_insert_self _ _) (fun h => hi (h ▸ hj))
    have := ih'.extend_multi hdis (hx i (mem_insert_self _ _))
      ((hq i (mem_insert_self _ _)).trans (by omega))
    refine ⟨a' + x i, ?_⟩
    rw [sum_insert hi, biUnion_insert]
    have e1 : F ∪ I.biUnion G ∪ G i = F ∪ (G i ∪ I.biUnion G) := by
      ext; simp only [mem_union]; tauto
    rw [e1] at this
    rw [show t + (C i * q i + ∑ i ∈ I, C i * q i) = t + ∑ i ∈ I, C i * q i + C i * q i by ring]
    exact this

theorem elts_union (P Q : Finset (ℕ × ℕ)) : elts (P ∪ Q) = elts P ∪ elts Q := by
  ext; simp only [elts, image_union, mem_union]; tauto

theorem arith1 (S1 S2 r j y1 y2 : ℕ) (hj : j ≤ r) (hy : y1 < y2) :
    S1 + (r - j) * y1 + (S2 + j * y2) = S1 + S2 + r * y1 + j * (y2 - y1) := by
  obtain ⟨c, rfl⟩ : ∃ c, y2 = y1 + c := ⟨y2 - y1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = j + s := ⟨r - j, by omega⟩
  rw [show j + s - j = s by omega, show y1 + c - y1 = c by omega]; ring

/-- **Seed** (Section 1). -/
theorem seed (E1 : Finset ℕ) (X H : ℕ) (hX : ∀ a ∈ E1, a ≤ X) (hH : E1.card < 2 ^ H)
    (h4 : 4 ≤ E1.card)
    (hbig : 12 * H * (2 * X / (E1.card / 2)) ≤ E1.card / 2 / 2) :
    ∃ F ⊆ E1, ∃ a d t, 1 ≤ d ∧ d * (E1.card / 2) ≤ 2 * X ∧ E1.card / 2 ≤ 48 * H * t ∧
      APin F a d t := by
  classical
  obtain ⟨P1, hPD, hsub, hcard, hgap⟩ := pairing E1 X hX
  set p := E1.card / 2 with hp
  have hp2 : 2 ≤ p := by omega
  set D1 := 2 * X / p with hD1
  set g : ℕ × ℕ → ℕ := fun x => x.2 - x.1 with hg
  have hgD : ∀ x ∈ P1, 1 ≤ g x ∧ g x ≤ D1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := hgap x hx
    exact ⟨by simp only [hg]; omega, (Nat.le_div_iff_mul_le (by omega)).2 h2⟩
  have hP1card : P1.card ≤ E1.card := by
    rw [← card_image_of_injOn hPD.1]
    exact card_le_card ((subset_union_left).trans hsub)
  set S := P1.image g
  set f : ℕ → ℕ := fun b => (P1.filter (fun x => g x = b)).card with hf
  have hfS : ∀ b ∈ S, 1 ≤ f b ∧ f b < 2 ^ H := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
    refine ⟨card_pos.2 ⟨x, mem_filter.2 ⟨hx, rfl⟩⟩, ?_⟩
    exact lt_of_le_of_lt ((card_le_card (filter_subset _ _)).trans hP1card) hH
  have hP1ne : P1.Nonempty := by rw [← card_pos]; omega
  have hSne : S.Nonempty := hP1ne.image _
  have hsumS : ∑ b ∈ S, f b = P1.card := (card_eq_sum_card_image g P1).symm
  obtain ⟨k, hk, B, hBS, hBr, hsumle⟩ := dyadic S f H hfS hSne
  rw [hsumS] at hsumle
  set r := 2 ^ k with hr
  have hr1 : 1 ≤ r := Nat.one_le_two_pow
  have hch : ∀ b, ∃ T ⊆ P1.filter (fun x => g x = b), (b ∈ B → T.card = r) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq (hBr b hb)
      exact ⟨T, hT, fun _ => hTc⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hb⟩
  choose sel hselsub hselcard using hch
  have hselP : ∀ b, sel b ⊆ P1 := fun b => (hselsub b).trans (filter_subset _ _)
  have hselg : ∀ b, ∀ x ∈ sel b, x.2 = x.1 + b := by
    intro b x hx
    have := mem_filter.1 (hselsub b hx)
    have h1 := (hgap x this.1).1
    have h2 := this.2; simp only [hg] at h2; omega
  have hseldis : ∀ b b', b ≠ b' → Disjoint (sel b) (sel b') := by
    intro b b' hbb
    rw [Finset.disjoint_left]; intro x hx hx'
    have := (mem_filter.1 (hselsub b hx)).2; have := (mem_filter.1 (hselsub b' hx')).2
    exact hbb (by omega)
  have APb : ∀ b ∈ B, APin (elts (sel b)) (∑ x ∈ sel b, x.1) b r := by
    intro b hb
    have := pairs_sums (sel b) (hPD.mono (hselP b)) b (hselg b)
    rwa [hselcard b hb] at this
  have hBD : ∀ b ∈ B, 1 ≤ b ∧ b ≤ D1 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.1 (hBS hb)
    exact hgD x hx
  have heltsE : ∀ Q ⊆ P1, elts Q ⊆ E1 := fun Q hQ => (elts_mono hQ).trans hsub
  have hH1 : 1 ≤ H := by
    by_contra hc; push Not at hc
    have h0 : H = 0 := by omega
    rw [h0] at hsumle; simp only [mul_zero, zero_mul] at hsumle
    have := card_pos.2 hP1ne; omega
  by_cases hB1 : B.card ≤ 1
  · -- one value
    have hBne : B.Nonempty := by
      by_contra hc; rw [not_nonempty_iff_eq_empty] at hc; rw [hc] at hsumle
      simp only [card_empty, mul_zero] at hsumle
      have := card_pos.2 hP1ne; omega
    obtain ⟨b, hb⟩ := hBne
    have hBc : B.card = 1 := by have := card_pos.2 ⟨b, hb⟩; omega
    refine ⟨elts (sel b), heltsE _ (hselP b), _, b, r, (hBD b hb).1, ?_, ?_, APb b hb⟩
    · exact (Nat.mul_le_mul_right _ (hBD b hb).2).trans (Nat.div_mul_le_self _ _)
    · rw [hBc] at hsumle
      calc p ≤ 2 * P1.card := hcard
        _ ≤ 2 * (2 * H * (r * 1)) := Nat.mul_le_mul_left _ hsumle
        _ ≤ 48 * H * r := by nlinarith
  · push Not at hB1
    set h := B.card with hh
    obtain ⟨P2, hPD2, hsub2, hcard2, hgap2⟩ := pairing B D1 (fun b hb => (hBD b hb).2)
    have hP2mem : ∀ y ∈ P2, y.1 ∈ B ∧ y.2 ∈ B := fun y hy =>
      ⟨hsub2 (mem_union_left _ (mem_image_of_mem _ hy)),
        hsub2 (mem_union_right _ (mem_image_of_mem _ hy))⟩
    have hP2ne : P2.Nonempty := by rw [← card_pos]; omega
    set U : ℕ × ℕ → Finset (ℕ × ℕ) := fun y => sel y.1 ∪ sel y.2 with hU
    have hUP : ∀ y, U y ⊆ P1 := fun y => union_subset (hselP _) (hselP _)
    set z : ℕ × ℕ → ℕ := fun y => ∑ x ∈ sel y.1, x.1 + ∑ x ∈ sel y.2, x.1 + r * y.1 with hz
    set q : ℕ × ℕ → ℕ := fun y => y.2 - y.1 with hq
    have APy : ∀ y ∈ P2, APin (elts (U y)) (z y) (q y) r := by
      intro y hy j hj
      have hlt := (hgap2 y hy).1
      have hd := hseldis y.1 y.2 (by omega)
      have hed : Disjoint (elts (sel y.1)) (elts (sel y.2)) :=
        elts_disj (hPD.mono (hUP y)) hd
      have := S0_add hed (APb y.1 (hP2mem y hy).1 (r - j) (by omega))
        (APb y.2 (hP2mem y hy).2 j hj)
      rw [← elts_union, arith1 _ _ _ _ _ _ hj hlt] at this
      exact this
    -- disjointness of different value pairs
    have hUdis : ∀ y ∈ P2, ∀ y' ∈ P2, y ≠ y' → Disjoint (U y) (U y') := by
      intro y hy y' hy' hne
      have a1 : y.1 ≠ y'.1 := fun h => hne (hPD2.1 (by simpa using hy) (by simpa using hy') h)
      have a2 : y.2 ≠ y'.2 := fun h => hne (hPD2.2.1 (by simpa using hy) (by simpa using hy') h)
      have a3 := hPD2.2.2 y hy y' hy'
      have a4 := hPD2.2.2 y' hy' y hy
      simp only [hU, disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hseldis _ _ a1, hseldis _ _ (Ne.symm a4)⟩, ⟨hseldis _ _ a3, hseldis _ _ a2⟩⟩
    have hEdis : ∀ y ∈ P2, ∀ y' ∈ P2, y ≠ y' → Disjoint (elts (U y)) (elts (U y')) :=
      fun y hy y' hy' hne => elts_disj (hPD.mono (union_subset (hUP y) (hUP y')))
        (hUdis y hy y' hy' hne)
    obtain ⟨y0, hy0, hmin⟩ := exists_min_image P2 q hP2ne
    set d := q y0 with hd
    -- bound q ≤ r
    have hqr : ∀ y ∈ P2, q y ≤ r := by
      intro y hy
      have hh2 : 1 ≤ h / 2 := by omega
      have e1 : q y * (h / 2) ≤ 2 * D1 := (hgap2 y hy).2
      have e2 : 6 * H * (2 * D1) ≤ 6 * H * (r * (h / 2)) := by
        have : h ≤ 3 * (h / 2) := by omega
        have : P1.card ≤ 2 * H * (r * h) := hsumle
        have : p / 2 ≤ P1.card := by omega
        calc 6 * H * (2 * D1) = 12 * H * D1 := by ring
          _ ≤ p / 2 := hbig
          _ ≤ 2 * H * (r * h) := by omega
          _ ≤ 2 * H * (r * (3 * (h / 2))) := by gcongr
          _ = 6 * H * (r * (h / 2)) := by ring
      have e3 : 2 * D1 ≤ r * (h / 2) := Nat.le_of_mul_le_mul_left e2 (by omega)
      exact Nat.le_of_mul_le_mul_right (e1.trans e3) hh2
    have hd1 : 1 ≤ d := by have := (hgap2 y0 hy0).1; simp only [hd, hq]; omega
    have hdr : d ≤ r := hqr y0 hy0
    set I := P2.erase y0
    obtain ⟨a', hAP⟩ := APin.extend_multi_family I (fun y => elts (U y))
      (fun i hi j hj hij => hEdis i (mem_of_mem_erase hi) j (mem_of_mem_erase hj) hij)
      (elts (U y0)) (fun i hi => hEdis y0 hy0 i (mem_of_mem_erase hi) (ne_of_mem_erase hi).symm)
      (APy y0 hy0) z q (fun _ => r / d)
      (fun i hi c hc => by
        have := APy i (mem_of_mem_erase hi) (c * d)
          ((Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self r d))
        rwa [show c * d * q i = c * q i * d by ring] at this)
      (fun i hi => (hqr i (mem_of_mem_erase hi)).trans (by omega))
    refine ⟨_, ?_, a', d, _, hd1, ?_, ?_, hAP⟩
    · refine union_subset (heltsE _ (hUP y0)) ?_
      intro x hx
      obtain ⟨i, _, hx⟩ := mem_biUnion.1 hx
      exact heltsE _ (hUP i) hx
    · have : d ≤ D1 := by
        have := (hBD _ (hP2mem y0 hy0).2).2; simp only [hd, hq]; omega
      exact (Nat.mul_le_mul_right _ this).trans (Nat.div_mul_le_self _ _)
    · -- length bound
      have hterm : ∀ i ∈ I, r ≤ 2 * (r / d * q i) := by
        intro i hi
        have h1 : d ≤ q i := hmin i (mem_of_mem_erase hi)
        have h2 : r ≤ 2 * (r / d * d) := by
          have := Nat.div_add_mod r d
          have := Nat.mod_lt r (show 0 < d by omega)
          have : 1 ≤ r / d := (Nat.one_le_div_iff (by omega)).2 hdr
          nlinarith
        exact h2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
      have hsumI : I.card * r ≤ 2 * ∑ i ∈ I, r / d * q i := by
        rw [mul_sum, ← smul_eq_mul, ← sum_const]; exact sum_le_sum hterm
      have hIc : I.card + 1 = P2.card := card_erase_add_one hy0
      have hh3 : h ≤ 3 * (h / 2) := by omega
      have : p ≤ 2 * P1.card := hcard
      have hs : P1.card ≤ 2 * H * (r * h) := hsumle
      have hP2r : P2.card * r ≤ 2 * (r + ∑ i ∈ I, r / d * q i) := by
        rw [← hIc]; nlinarith
      calc p ≤ 2 * (2 * H * (r * h)) := by omega
        _ ≤ 2 * (2 * H * (r * (3 * (2 * P2.card)))) := by gcongr; omega
        _ = 24 * H * (P2.card * r) := by ring
        _ ≤ 24 * H * (2 * (r + ∑ i ∈ I, r / d * q i)) := Nat.mul_le_mul_left _ hP2r
        _ = 48 * H * (r + ∑ i ∈ I, r / d * q i) := by ring

end A402167.W
