module

public import Mathlib

@[expose] public section

/-! # OEIS A402167: greedy minimal addition Venn diagram — definitions and general facts -/
namespace A402167

/-- `k` is the sum of one or more elements of the multiset `M`. -/
def Hits (M : Multiset ℕ) (k : ℕ) : Prop := ∃ T ≤ M, T ≠ 0 ∧ T.sum = k

/-- The multiset `M` of positive integers fills the region `S` of the diagram of `A`. -/
def Fills (M : Multiset ℕ) (A S : Finset ℕ) : Prop :=
  (∀ x ∈ M, 0 < x) ∧ ∀ a ∈ A, (Hits M a ↔ a ∈ S)

/-- All `2 ^ |A|` regions of the diagram of `A` can be filled. -/
def Complete (A : Finset ℕ) : Prop := ∀ S ⊆ A, ∃ M, Fills M A S

/-- `a` (indexed from 0) is the greedy sequence: `a n` is the least positive integer greater than
all earlier terms for which every region of the diagram of `a 0, …, a n` can be filled. -/
def IsGreedy (a : ℕ → ℕ) : Prop := ∀ n,
  IsLeast {c | 0 < c ∧ (∀ i < n, a i < c) ∧ Complete (insert c ((Finset.range n).image a))} (a n)

theorem Complete.mono {A B : Finset ℕ} (h : Complete A) (hB : B ⊆ A) : Complete B := by
  intro S hS
  obtain ⟨M, h1, h2⟩ := h S (hS.trans hB)
  exact ⟨M, h1, fun a ha => h2 a (hB ha)⟩

/-- The criterion in the OEIS comment: it is enough to fill the old regions avoiding `c`. -/
theorem complete_insert {A : Finset ℕ} {c : ℕ} (hc : 0 < c) (hA : ∀ a ∈ A, a < c)
    (h : ∀ S ⊆ A, ∃ M, Fills M (insert c A) S) : Complete (insert c A) := by
  intro S hS
  by_cases hcS : c ∈ S
  · obtain ⟨M, h1, h2⟩ := h (S.erase c) (by
      intro x hx
      have := hS (Finset.mem_of_mem_erase hx)
      exact (Finset.mem_insert.1 this).resolve_left (Finset.ne_of_mem_erase hx))
    refine ⟨c ::ₘ M, ?_, ?_⟩
    · intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hc
      · exact h1 x hx
    · intro a ha
      rcases Finset.mem_insert.1 ha with rfl | haA
      · exact ⟨fun _ => hcS, fun _ => ⟨{a}, by simp, by simp, by simp⟩⟩
      · have hac := hA a haA
        have := h2 a ha
        rw [Finset.mem_erase] at this
        rw [show (a ∈ S ↔ Hits M a) by rw [this]; simp [hac.ne]]
        constructor
        · rintro ⟨T, hT, hT0, hs⟩
          refine ⟨T, ?_, hT0, hs⟩
          have hcT : c ∉ T := fun hm => by
            have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) c hm
            omega
          exact (Multiset.le_cons_of_notMem hcT).1 hT
        · rintro ⟨T, hT, hT0, hs⟩
          exact ⟨T, hT.trans (Multiset.le_cons_self _ _), hT0, hs⟩
  · exact h S fun x hx => (Finset.mem_insert.1 (hS hx)).resolve_left (fun h => hcS (h ▸ hx))

theorem complete_empty : Complete ∅ := fun _ _ => ⟨0, by simp, by simp⟩

/-- A complete diagram can always be extended. -/
theorem exists_extend {A : Finset ℕ} (h : Complete A) :
    ∃ c, 0 < c ∧ (∀ a ∈ A, a < c) ∧ Complete (insert c A) := by
  choose! f hf using h
  let c := A.sup id + (A.powerset.sup fun S => (f S).sum) + 1
  have hA : ∀ a ∈ A, a < c := fun a ha => by
    have := Finset.le_sup (f := id) ha
    simp only [id] at this; omega
  refine ⟨c, by omega, hA, complete_insert (by omega) hA fun S hS => ⟨f S, (hf S hS).1, ?_⟩⟩
  intro a ha
  rcases Finset.mem_insert.1 ha with rfl | ha
  · constructor
    · rintro ⟨T, hT, -, hs⟩
      have h1 : T.sum ≤ (f S).sum := by
        obtain ⟨U, hU⟩ := Multiset.le_iff_exists_add.1 hT
        rw [hU, Multiset.sum_add]; omega
      have h2 := Finset.le_sup (f := fun S => (f S).sum) (Finset.mem_powerset.2 hS)
      have h3 : c = A.sup id + (A.powerset.sup fun S => (f S).sum) + 1 := rfl
      change (f S).sum ≤ _ at h2
      omega
    · intro hx; exact absurd (hA _ (hS hx)) (lt_irrefl _)
  · exact (hf S hS).2 a ha

theorem IsGreedy.unique {a b : ℕ → ℕ} (ha : IsGreedy a) (hb : IsGreedy b) : a = b := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h1 := ha n
    have h2 := hb n
    have e : (Finset.range n).image a = (Finset.range n).image b :=
      Finset.image_congr fun i hi => ih i (by simpa using hi)
    have e2 : ∀ c, (∀ i < n, a i < c) ↔ (∀ i < n, b i < c) := fun c =>
      forall₂_congr fun i hi => by rw [ih i hi]
    simp only [e, e2] at h1
    exact h1.unique h2

open Classical in
/-- State: the finite set of terms so far. -/
noncomputable def nextTerm (A : Finset ℕ) : ℕ :=
  sInf {c | 0 < c ∧ (∀ a ∈ A, a < c) ∧ Complete (insert c A)}

noncomputable def terms : ℕ → Finset ℕ
  | 0 => ∅
  | n + 1 => insert (nextTerm (terms n)) (terms n)

theorem nextTerm_mem {A : Finset ℕ} (h : Complete A) :
    nextTerm A ∈ {c | 0 < c ∧ (∀ a ∈ A, a < c) ∧ Complete (insert c A)} :=
  Nat.sInf_mem (exists_extend h)

theorem terms_complete (n : ℕ) : Complete (terms n) := by
  induction n with
  | zero => exact complete_empty
  | succ n ih => exact (nextTerm_mem ih).2.2

/-- The greedy sequence exists. -/
theorem exists_greedy : ∃ a, IsGreedy a := by
  refine ⟨fun n => nextTerm (terms n), fun n => ?_⟩
  have e : ∀ n, (Finset.range n).image (fun n => nextTerm (terms n)) = terms n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.range_add_one, Finset.image_insert, ih]; rfl
  have e2 : ∀ c, (∀ i < n, nextTerm (terms i) < c) ↔ ∀ a ∈ terms n, a < c := by
    intro c; rw [← e n]; simp
  simp only [e, e2]
  exact ⟨nextTerm_mem (terms_complete n), fun c hc => Nat.sInf_le hc⟩

end A402167
