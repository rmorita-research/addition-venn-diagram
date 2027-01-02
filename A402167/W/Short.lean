module

public import Mathlib

@[expose] public section

open Finset

namespace A402167.W

/-- Letter value: `c` or `-c`. -/
def wval (d : ℕ) (p : ℕ × Bool) : ZMod d := if p.2 then (p.1 : ZMod d) else -(p.1 : ZMod d)

def wsum (d : ℕ) (w : List (ℕ × Bool)) : ZMod d := (w.map (wval d)).sum

theorem wsum_append (d : ℕ) (u v : List (ℕ × Bool)) : wsum d (u ++ v) = wsum d u + wsum d v := by
  simp [wsum]

/-- **Short representation**: a shortest word has `(l/3+1) s ≤ d`. -/
theorem short (d : ℕ) (hd : 1 ≤ d) (Bc : Finset ℕ) (hBc : ∀ c ∈ Bc, c < d) (z : ZMod d)
    (hz : ∃ w : List (ℕ × Bool), (∀ p ∈ w, p.1 ∈ Bc) ∧ wsum d w = z) :
    ∃ w : List (ℕ × Bool), (∀ p ∈ w, p.1 ∈ Bc) ∧ wsum d w = z ∧
      (w.length / 3 + 1) * Bc.card ≤ d := by
  classical
  haveI : NeZero d := ⟨by omega⟩
  have hex : ∃ l, ∃ w : List (ℕ × Bool), (∀ p ∈ w, p.1 ∈ Bc) ∧ wsum d w = z ∧ w.length = l := by
    obtain ⟨w, hw, hs⟩ := hz; exact ⟨_, w, hw, hs, rfl⟩
  obtain ⟨w, hw, hs, hl⟩ := Nat.find_spec hex
  set l := Nat.find hex
  have hmin : ∀ w' : List (ℕ × Bool), (∀ p ∈ w', p.1 ∈ Bc) → wsum d w' = z → l ≤ w'.length :=
    fun w' h1 h2 => Nat.find_min' hex ⟨w', h1, h2, rfl⟩
  refine ⟨w, hw, hs, ?_⟩
  rw [hl]
  set v : ℕ → ZMod d := fun i => wsum d (w.take i)
  set A : ℕ → Finset (ZMod d) := fun i => Finset.image (fun c : ℕ => v (3 * i) + (c : ZMod d)) Bc
  have hinj : Set.InjOn (fun c : ℕ => (c : ZMod d)) (Bc : Set ℕ) := by
    intro a ha b hb h
    have := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at this
    rwa [Nat.mod_eq_of_lt (hBc a ha), Nat.mod_eq_of_lt (hBc b hb)] at this
  have hcard : ∀ i, (A i).card = Bc.card := by
    intro i
    rw [card_image_of_injOn]
    intro a ha b hb h
    exact hinj ha hb (add_left_cancel h)
  have hdisj : ∀ i ∈ range (l / 3 + 1), ∀ j ∈ range (l / 3 + 1), i ≠ j → Disjoint (A i) (A j) := by
    -- it suffices to treat i < j
    suffices H : ∀ i j, i < j → j ≤ l / 3 → Disjoint (A i) (A j) by
      intro i hi j hj hij
      have hi' := mem_range.1 hi; have hj' := mem_range.1 hj
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · exact H i j h (by omega)
      · exact (H j i h (by omega)).symm
    intro i j hij hj
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨c', hc', hcc⟩ := mem_image.1 hx'
    set w' := w.take (3 * i) ++ [(c, true), (c', false)] ++ w.drop (3 * j)
    have hw' : ∀ p ∈ w', p.1 ∈ Bc := by
      intro p hp
      simp only [w', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (hp | hp | hp) | hp
      · exact hw p (List.mem_of_mem_take hp)
      · rw [hp]; exact hc
      · rw [hp]; exact hc'
      · exact hw p (List.mem_of_mem_drop hp)
    have hsum' : wsum d w' = z := by
      have h1 : wsum d w = v (3 * j) + wsum d (w.drop (3 * j)) := by
        rw [← wsum_append, List.take_append_drop]
      have h2 : wsum d [(c, true), (c', false)] = (c : ZMod d) - c' := by
        simp [wsum, wval]; ring
      have : v (3 * j) = v (3 * i) + (c : ZMod d) - (c' : ZMod d) := by
        rw [← hcc]; ring
      simp only [w', wsum_append]
      rw [← hs, h1, this, h2]
      simp only [v]; ring
    have hlen : w'.length < l := by
      simp only [w', List.length_append, List.length_take, List.length_drop, List.length_cons,
        List.length_nil, hl]
      omega
    exact absurd (hmin w' hw' hsum') (not_le.2 hlen)
  have := card_le_univ ((range (l / 3 + 1)).biUnion A)
  rw [card_biUnion hdisj, ZMod.card] at this
  simpa [hcard] using this

end A402167.W
