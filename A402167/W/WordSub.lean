module

public import A402167.W.Short
public import A402167.W.Sums

@[expose] public section

open Finset

namespace A402167.W

theorem cast_of_mod {d x c : ℕ} (h : x % d = c) : (x : ZMod d) = (c : ZMod d) := by
  rw [← h, ZMod.natCast_mod]

/-- Realise a short word by adding elements of `U` and removing elements of `L`. -/
theorem word_subset (d N : ℕ) (Bc : Finset ℕ) :
    ∀ w : List (ℕ × Bool), (∀ p ∈ w, p.1 ∈ Bc) →
    ∀ L U : ℕ → Finset ℕ,
      (∀ c ∈ Bc, ∀ x ∈ L c ∪ U c, x % d = c ∧ x ≤ N) →
      (∀ c ∈ Bc, Disjoint (L c) (U c)) →
      (∀ c ∈ Bc, w.length ≤ (L c).card ∧ w.length ≤ (U c).card) →
      ∃ G ⊆ Bc.biUnion (fun c => L c ∪ U c),
        ((∑ x ∈ G, x : ℕ) : ZMod d) = ((∑ c ∈ Bc, ∑ x ∈ L c, x : ℕ) : ZMod d) + wsum d w ∧
        ∑ x ∈ G, x ≤ ∑ c ∈ Bc, ∑ x ∈ L c, x + w.length * N ∧
        ∑ c ∈ Bc, ∑ x ∈ L c, x ≤ ∑ x ∈ G, x + w.length * N := by
  classical
  intro w
  induction w with
  | nil =>
    intro _ L U hLU hdis _
    refine ⟨Bc.biUnion L, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [mem_biUnion] at hx ⊢
      obtain ⟨c, hc, hx⟩ := hx
      exact ⟨c, hc, mem_union_left _ hx⟩
    · rw [sum_biUnion]
      · simp [wsum]
      · intro c hc c' hc' hne
        simp only [Function.onFun]
        rw [Finset.disjoint_left]; intro x hx hx'
        exact hne ((hLU c hc x (mem_union_left _ hx)).1.symm.trans
          (hLU c' hc' x (mem_union_left _ hx')).1)
    · rw [sum_biUnion]; · simp
      intro c hc c' hc' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx hx'
      exact hne ((hLU c hc x (mem_union_left _ hx)).1.symm.trans
        (hLU c' hc' x (mem_union_left _ hx')).1)
    · rw [sum_biUnion]; · simp
      intro c hc c' hc' hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]; intro x hx hx'
      exact hne ((hLU c hc x (mem_union_left _ hx)).1.symm.trans
        (hLU c' hc' x (mem_union_left _ hx')).1)
  | cons p w ih =>
    intro hw L U hLU hdis hlen
    obtain ⟨c0, b⟩ := p
    have hc0 : c0 ∈ Bc := hw _ (List.mem_cons_self)
    have hw' : ∀ p ∈ w, p.1 ∈ Bc := fun p hp => hw p (List.mem_cons_of_mem _ hp)
    have hl := hlen c0 hc0
    simp only [List.length_cons] at hl
    cases b with
    | true =>
      obtain ⟨x, hx⟩ : (U c0).Nonempty := by rw [← card_pos]; omega
      set U' : ℕ → Finset ℕ := fun c => if c = c0 then (U c0).erase x else U c with hU'
      have hU'sub : ∀ c, U' c ⊆ U c := by
        intro c; simp only [hU']; split_ifs with h
        · subst h; exact erase_subset _ _
        · exact le_rfl
      obtain ⟨G', hG'sub, hG'1, hG'2, hG'3⟩ := ih hw' L U'
        (fun c hc y hy => hLU c hc y (union_subset_union le_rfl (hU'sub c) hy))
        (fun c hc => disjoint_of_subset_right (hU'sub c) (hdis c hc))
        (fun c hc => by
          refine ⟨by have := (hlen c hc).1; simp at this; omega, ?_⟩
          simp only [hU']; split_ifs with h
          · subst h; rw [card_erase_of_mem hx]; omega
          · have := (hlen c hc).2; simp at this; omega)
      have hxG' : x ∉ G' := by
        intro hxG
        obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 (hG'sub hxG)
        have hxr := (hLU c0 hc0 x (mem_union_right _ hx)).1
        rcases mem_union.1 hxc with h | h
        · have := (hLU c hc x (mem_union_left _ h)).1
          have hcc : c = c0 := by omega
          subst hcc
          exact Finset.disjoint_left.1 (hdis c hc) h hx
        · by_cases hcc : c = c0
          · subst hcc; simp [hU'] at h
          · simp only [hU'] at h; rw [if_neg hcc] at h
            have := (hLU c hc x (mem_union_right _ h)).1
            exact hcc (by omega)
      have hxN := (hLU c0 hc0 x (mem_union_right _ hx)).2
      refine ⟨insert x G', ?_, ?_, ?_, ?_⟩
      · refine insert_subset (mem_biUnion.2 ⟨c0, hc0, mem_union_right _ hx⟩) ?_
        refine hG'sub.trans ?_
        · intro y hy; simp only [mem_biUnion] at hy ⊢
          obtain ⟨c, hc, hy⟩ := hy
          exact ⟨c, hc, union_subset_union le_rfl (hU'sub c) hy⟩
      · rw [sum_insert hxG', Nat.cast_add, hG'1,
          cast_of_mod (hLU c0 hc0 x (mem_union_right _ hx)).1]
        simp [wsum, wval]; ring
      · rw [sum_insert hxG']; simp only [List.length_cons]; nlinarith
      · rw [sum_insert hxG']; simp only [List.length_cons]; nlinarith
    | false =>
      obtain ⟨x, hx⟩ : (L c0).Nonempty := by rw [← card_pos]; omega
      set L' : ℕ → Finset ℕ := fun c => if c = c0 then (L c0).erase x else L c with hL'
      have hL'sub : ∀ c, L' c ⊆ L c := by
        intro c; simp only [hL']; split_ifs with h
        · subst h; exact erase_subset _ _
        · exact le_rfl
      obtain ⟨G', hG'sub, hG'1, hG'2, hG'3⟩ := ih hw' L' U
        (fun c hc y hy => hLU c hc y (union_subset_union (hL'sub c) le_rfl hy))
        (fun c hc => disjoint_of_subset_left (hL'sub c) (hdis c hc))
        (fun c hc => by
          refine ⟨?_, by have := (hlen c hc).2; simp at this; omega⟩
          simp only [hL']; split_ifs with h
          · subst h; rw [card_erase_of_mem hx]; omega
          · have := (hlen c hc).1; simp at this; omega)
      have hsumL : ∑ c ∈ Bc, ∑ y ∈ L c, y = ∑ c ∈ Bc, ∑ y ∈ L' c, y + x := by
        rw [← add_sum_erase Bc _ hc0, ← add_sum_erase Bc (fun c => ∑ y ∈ L' c, y) hc0]
        have e1 : ∑ c ∈ Bc.erase c0, ∑ y ∈ L c, y = ∑ c ∈ Bc.erase c0, ∑ y ∈ L' c, y :=
          sum_congr rfl (fun c hc => by simp [hL', ne_of_mem_erase hc])
        have e2 : ∑ y ∈ L' c0, y + x = ∑ y ∈ L c0, y := by
          simp only [hL', if_pos rfl]; exact sum_erase_add _ _ hx
        rw [e1]; omega
      have hxN := (hLU c0 hc0 x (mem_union_left _ hx)).2
      refine ⟨G', ?_, ?_, ?_, ?_⟩
      · refine hG'sub.trans ?_
        intro y hy; simp only [mem_biUnion] at hy ⊢
        obtain ⟨c, hc, hy⟩ := hy
        exact ⟨c, hc, union_subset_union (hL'sub c) le_rfl hy⟩
      · rw [hG'1, hsumL, Nat.cast_add, cast_of_mod (hLU c0 hc0 x (mem_union_left _ hx)).1]
        simp [wsum, wval]
      · simp only [List.length_cons]; rw [hsumL]; nlinarith
      · simp only [List.length_cons]; rw [hsumL]; nlinarith

end A402167.W
