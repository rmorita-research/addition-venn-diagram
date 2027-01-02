module

public import A402167.W.Sums

@[expose] public section

open Finset

namespace A402167.W

theorem step_of_mod {d a b : ℕ} (hab : a < b) (h : a % d = b % d) : a + d ≤ b ∧ d ∣ b - a := by
  have hdvd : d ∣ b - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq h.symm)
  refine ⟨?_, hdvd⟩
  obtain ⟨c, hc⟩ := hdvd
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0; simp at hc; omega
  · have : d ≤ b - a := by rw [hc]; exact Nat.le_mul_of_pos_right d h0
    omega

/-- **Outer pairs in one box.** Elements of one residue class mod `d`, spread over at most
`(t+1) d`, lengthen a progression of difference `d` by `⌊n/2⌋ ⌈n/2⌉`. -/
theorem box_gain {F X : Finset ℕ} (hdis : Disjoint F X) {a d t : ℕ} (h : APin F a d t)
    (hres : ∀ x ∈ X, ∀ y ∈ X, x % d = y % d) (hspan : ∀ x ∈ X, ∀ y ∈ X, y ≤ x + (t + 1) * d) :
    ∃ a', a ≤ a' ∧ APin (F ∪ X) a' d (t + (X.card / 2) * (X.card - X.card / 2)) := by
  classical
  set n := X.card with hn
  set k := n - n / 2 with hk
  set e := X.orderEmbOfFin hn.symm
  have he_mem : ∀ i, e i ∈ X := fun i => orderEmbOfFin_mem X hn.symm i
  have he_mono : StrictMono e := e.strictMono
  -- spacing
  let f : ℕ → ℕ := fun i => if h : i < n then e ⟨i, h⟩ else 0
  have hf : ∀ i (h : i < n), f i = e ⟨i, h⟩ := fun i h => by simp [f, h]
  have hspN : ∀ i j, i ≤ j → j < n → f i + (j - i) * d ≤ f j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j hij ih =>
      have h1 := ih (by omega)
      have hlt : e ⟨j, by omega⟩ < e ⟨j + 1, hj⟩ := he_mono (by simp [Fin.lt_def])
      have h2 := (step_of_mod hlt (hres _ (he_mem _) _ (he_mem _))).1
      rw [← hf j (by omega), ← hf (j + 1) hj] at h2
      have : (j + 1 - i) * d = (j - i) * d + d := by
        rw [show j + 1 - i = (j - i) + 1 by omega]; ring
      omega
  have hsp : ∀ i j : Fin n, i ≤ j → e i + (j - i : ℕ) * d ≤ e j := by
    intro i j hij
    have := hspN i j hij j.2
    rwa [hf i i.2, hf j j.2] at this
  let lo : Fin (n / 2) → Fin n := fun i => ⟨i, by omega⟩
  let hi : Fin (n / 2) → Fin n := fun i => ⟨i + k, by omega⟩
  let G : Fin (n / 2) → Finset ℕ := fun i => {e (lo i), e (hi i)}
  let q : Fin (n / 2) → ℕ := fun i => (e (hi i) - e (lo i)) / d
  have hlohi : ∀ i, lo i < hi i := fun i => by
    have h1 := i.2; rw [Fin.lt_def]; show (i : ℕ) < i + k; omega
  have hq : ∀ i, e (lo i) + q i * d = e (hi i) := by
    intro i
    have h1 := (step_of_mod (he_mono (hlohi i)) (hres _ (he_mem _) _ (he_mem _))).2
    have h2 := he_mono (hlohi i)
    simp only [q]
    rw [Nat.div_mul_cancel h1]; omega
  have hqk : ∀ i, k ≤ q i := by
    intro i
    have h1 := hsp (lo i) (hi i) (hlohi i).le
    have h2 : ((hi i : ℕ) - (lo i : ℕ)) = k := by simp [lo, hi]
    rw [h2] at h1
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · -- d = 0: all residues equal means equal elements, impossible for distinct
      exfalso
      have := hres _ (he_mem (lo i)) _ (he_mem (hi i))
      simp [h0] at this
      exact (hlohi i).ne this
    · have := hq i
      have : k * d ≤ q i * d := by omega
      exact Nat.le_of_mul_le_mul_right this h0
  have hqt : ∀ i, q i ≤ t + 1 := by
    intro i
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · exfalso
      have := hres _ (he_mem (lo i)) _ (he_mem (hi i))
      simp [h0] at this
      exact (hlohi i).ne this
    · have h1 := hspan _ (he_mem (lo i)) _ (he_mem (hi i))
      have h2 := hq i
      have : q i * d ≤ (t + 1) * d := by omega
      exact Nat.le_of_mul_le_mul_right this h0
  have hGdis : ∀ i ∈ (univ : Finset (Fin (n / 2))), ∀ j ∈ univ, i ≠ j → Disjoint (G i) (G j) := by
    intro i _ j _ hij
    have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp only [G, disjoint_insert_left, disjoint_insert_right, mem_insert, mem_singleton,
      disjoint_singleton_left, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> intro heq <;> have := e.injective heq <;>
      simp [lo, hi, Fin.ext_iff] at this <;> omega
  have hGsub : (univ : Finset (Fin (n / 2))).biUnion G ⊆ X := by
    intro x hx
    obtain ⟨i, -, hi'⟩ := mem_biUnion.1 hx
    simp only [G, mem_insert, mem_singleton] at hi'
    rcases hi' with rfl | rfl <;> exact he_mem _
  have hFG : ∀ i ∈ (univ : Finset (Fin (n / 2))), Disjoint F (G i) := fun i _ =>
    disjoint_of_subset_right ((subset_biUnion_of_mem G (mem_univ i)).trans hGsub) hdis
  have hext := h.extend_family univ G hGdis F hFG (fun i => e (lo i)) q
    (fun i _ => mem_S0_self (by simp [G]))
    (fun i _ => by rw [hq i]; exact mem_S0_self (by simp [G])) (fun i _ => hqt i)
  refine ⟨a + ∑ i, e (lo i), Nat.le_add_right _ _, ?_⟩
  refine (hext.mono (union_subset_union le_rfl hGsub)).shorten ?_
  have : (n / 2) * k ≤ ∑ i : Fin (n / 2), q i := by
    calc (n / 2) * k = ∑ _i : Fin (n / 2), k := by simp
      _ ≤ _ := sum_le_sum fun i _ => hqk i
  omega

end A402167.W
