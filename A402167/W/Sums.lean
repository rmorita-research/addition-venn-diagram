module

public import Mathlib

@[expose] public section

open Finset

namespace A402167.W

/-- Subset sums, the empty sum included. -/
def S0 (F : Finset ℕ) : Set ℕ := {x | ∃ G ⊆ F, ∑ y ∈ G, y = x}

theorem zero_mem_S0 (F : Finset ℕ) : 0 ∈ S0 F := ⟨∅, empty_subset _, by simp⟩

theorem mem_S0_self {F : Finset ℕ} {x : ℕ} (hx : x ∈ F) : x ∈ S0 F :=
  ⟨{x}, by simpa using hx, by simp⟩

theorem S0_mono {F G : Finset ℕ} (h : F ⊆ G) : S0 F ⊆ S0 G := by
  rintro x ⟨H, hH, rfl⟩; exact ⟨H, hH.trans h, rfl⟩

theorem S0_add {F G : Finset ℕ} (hd : Disjoint F G) {x y : ℕ} (hx : x ∈ S0 F) (hy : y ∈ S0 G) :
    x + y ∈ S0 (F ∪ G) := by
  classical
  obtain ⟨A, hA, rfl⟩ := hx
  obtain ⟨B, hB, rfl⟩ := hy
  refine ⟨A ∪ B, union_subset_union hA hB, ?_⟩
  rw [sum_union (disjoint_of_subset_left hA (disjoint_of_subset_right hB hd))]

/-- `a + d·[0,t] ⊆ S0 F`. -/
def APin (F : Finset ℕ) (a d t : ℕ) : Prop := ∀ j ≤ t, a + j * d ∈ S0 F

theorem APin.mono {F G : Finset ℕ} {a d t : ℕ} (h : APin F a d t) (hFG : F ⊆ G) : APin G a d t :=
  fun j hj => S0_mono hFG (h j hj)

theorem APin.shorten {F : Finset ℕ} {a d t t' : ℕ} (h : APin F a d t) (ht : t' ≤ t) :
    APin F a d t' := fun j hj => h j (hj.trans ht)

/-- Adding a two-way choice `x` or `x + q d` with `q ≤ t + 1` lengthens the progression by `q`. -/
theorem APin.extend {F G : Finset ℕ} (hd : Disjoint F G) {a d t x q : ℕ} (h : APin F a d t)
    (hx : x ∈ S0 G) (hxq : x + q * d ∈ S0 G) (hq : q ≤ t + 1) : APin (F ∪ G) (a + x) d (t + q) := by
  intro j hj
  by_cases hjt : j ≤ t
  · have := S0_add hd (h j hjt) hx
    rwa [show a + j * d + x = a + x + j * d by ring] at this
  · have h1 : j - q ≤ t := by omega
    have := S0_add hd (h (j - q) h1) hxq
    have e : a + (j - q) * d + (x + q * d) = a + x + j * d := by
      have : j - q + q = j := by omega
      calc a + (j - q) * d + (x + q * d) = a + x + (j - q + q) * d := by ring
        _ = a + x + j * d := by rw [this]
    rwa [e] at this

/-- Adding a set `G` whose subset sums contain `x + c·q·d` for all `c ≤ C` (with `q ≤ t+1`)
lengthens the progression by `C q`. -/
theorem APin.extend_multi {F G : Finset ℕ} (hd : Disjoint F G) {a d t x q C : ℕ} (h : APin F a d t)
    (hx : ∀ c ≤ C, x + c * q * d ∈ S0 G) (hq : q ≤ t + 1) : APin (F ∪ G) (a + x) d (t + C * q) := by
  intro j hj
  -- write j = j' + c q with j' ≤ t, c ≤ C
  by_cases hjt : j ≤ t
  · have := S0_add hd (h j hjt) (by simpa using hx 0 (Nat.zero_le _))
    rwa [show a + j * d + x = a + x + j * d by ring] at this
  · set c := min C (j / q) with hc
    have hcC : c ≤ C := min_le_left _ _
    have h1 : c * q ≤ j ∧ j - c * q ≤ t := by
      rcases le_total C (j / q) with h2 | h2
      · have : c = C := min_eq_left h2
        rw [this]
        have : C * q ≤ j / q * q := Nat.mul_le_mul_right _ h2
        have := Nat.div_mul_le_self j q
        omega
      · have : c = j / q := min_eq_right h2
        rw [this]
        have h3 := Nat.div_add_mod j q
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · subst h0; simp at hj; omega
        · have := Nat.mod_lt j h0
          constructor
          · exact Nat.div_mul_le_self j q
          · have h4 := Nat.div_add_mod' j q
            omega
    have := S0_add hd (h (j - c * q) h1.2) (hx c hcC)
    have e : a + (j - c * q) * d + (x + c * q * d) = a + x + j * d := by
      have : j - c * q + c * q = j := by omega
      calc a + (j - c * q) * d + (x + c * q * d) = a + x + (j - c * q + c * q) * d := by ring
        _ = a + x + j * d := by rw [this]
    rwa [e] at this

/-- Iterated two-way choices over disjoint sets. -/
theorem APin.extend_family {ι : Type*} [DecidableEq ι] (I : Finset ι) (G : ι → Finset ℕ)
    (hG : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (G i) (G j)) (F : Finset ℕ)
    (hFG : ∀ i ∈ I, Disjoint F (G i)) {a d t : ℕ} (h : APin F a d t) (x q : ι → ℕ)
    (hx : ∀ i ∈ I, x i ∈ S0 (G i)) (hxq : ∀ i ∈ I, x i + q i * d ∈ S0 (G i))
    (hq : ∀ i ∈ I, q i ≤ t + 1) :
    APin (F ∪ I.biUnion G) (a + ∑ i ∈ I, x i) d (t + ∑ i ∈ I, q i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using h
  | insert i I hi ih =>
    have ih' := ih (fun a ha b hb hab => hG a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab)
      (fun j hj => hFG j (mem_insert_of_mem hj)) (fun j hj => hx j (mem_insert_of_mem hj))
      (fun j hj => hxq j (mem_insert_of_mem hj)) (fun j hj => hq j (mem_insert_of_mem hj))
    have hdis : Disjoint (F ∪ I.biUnion G) (G i) := by
      rw [disjoint_union_left]
      refine ⟨hFG i (mem_insert_self _ _), ?_⟩
      rw [disjoint_biUnion_left]
      intro j hj
      exact hG j (mem_insert_of_mem hj) i (mem_insert_self _ _) (fun h => hi (h ▸ hj))
    have := ih'.extend hdis (hx i (mem_insert_self _ _)) (hxq i (mem_insert_self _ _))
      ((hq i (mem_insert_self _ _)).trans (by omega))
    rw [sum_insert hi, sum_insert hi, biUnion_insert]
    have e1 : F ∪ I.biUnion G ∪ G i = F ∪ (G i ∪ I.biUnion G) := by
      ext; simp only [mem_union]; tauto
    rw [e1] at this
    rw [show a + (x i + ∑ i ∈ I, x i) = a + ∑ i ∈ I, x i + x i by ring,
      show t + (q i + ∑ i ∈ I, q i) = t + ∑ i ∈ I, q i + q i by ring]
    exact this

end A402167.W
