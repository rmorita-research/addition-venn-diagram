module

public import A402167.E2.Iterate

@[expose] public section

open Finset

namespace A402167.E2

theorem sum_odd (i : ℕ) : ∑ j ∈ range i, (2 * j + 1) = i ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [sum_range_succ, ih]; ring

/-- **Lemma 3** (ChatGPT's answer, §4): signed subset sums of the parts contain all large
multiples of a fixed `D`, for every sign pattern with finitely many minus signs. The block
hypothesis `HB` is where Sárközy's theorem enters. -/
theorem lemma3 (p : ℕ → ℕ) (hp : StrictMono p) (hp0 : 1 ≤ p 0)
    (HB : ∃ D0, 1 ≤ D0 ∧ ∀ L, ∃ U : Finset ℕ, (∀ u ∈ U, ∃ j, u = p (2 * j)) ∧
      ∀ σ : ℕ → ℤ, (∀ q, σ q = 1 ∨ σ q = -1) → ∃ d, 1 ≤ d ∧ d ≤ D0 ∧ ∃ k : ℤ, HAP d k L ⊆ SQ U σ)
    (HC : ∀ K : ℕ, ∃ j0, ∀ j ≥ j0, K * p (2 * j + 1) ≤ j ^ 2) :
    ∃ D H : ℕ, 1 ≤ D ∧ ∀ σ : ℕ → ℤ, (∀ q, σ q = 1 ∨ σ q = -1) → (∃ i1, ∀ j ≥ i1, σ (p j) = 1) →
      ∀ j ≥ H, ∃ F : Finset ℕ, (∀ q ∈ F, ∃ i, q = p i) ∧ ((j * D : ℕ) : ℤ) = ∑ q ∈ F, σ q * q := by
  classical
  obtain ⟨D0, hD0, HB⟩ := HB
  set c : ℕ → ℕ := fun j => p (2 * j + 1) with hcdef
  have hc : StrictMono c := fun a b h => hp (by omega)
  have hc0 : 1 ≤ c 0 := le_trans hp0 (hp.monotone (by omega))
  obtain ⟨j0, hj0⟩ := HC (16 * D0 ^ 2)
  set i0 := j0 + 1
  set L := c (2 * D0 * i0 + 2 * D0)
  obtain ⟨U, hUB, hU⟩ := HB L
  refine ⟨D0.factorial, 1 + ∑ u ∈ U, u, Nat.factorial_pos _, fun σ hσ ⟨i1, hi1⟩ j hj => ?_⟩
  obtain ⟨d, hd1, hdD, k, hk⟩ := hU σ hσ
  -- groups
  have hgp := fun i => group_pick hc hc0 σ hσ hd1 i
  choose G hGsub η hη b hb1 hb2 hGsum hpos using hgp
  -- growth condition
  have hbL : ∀ i, b i ≤ L + 1 + ∑ j ∈ range i, b j := by
    intro i
    have hsum : i ^ 2 ≤ ∑ j ∈ range i, b j := by
      rw [← sum_odd]; exact sum_le_sum fun j _ => hb1 j
    rcases Nat.lt_or_ge i i0 with h | h
    · have : c (2 * d * i + 2 * d - 1) ≤ L := hc.monotone (by
        have h1 : d * i ≤ D0 * i0 := Nat.mul_le_mul hdD h.le
        have e1 : 2 * d * i = 2 * (d * i) := by ring
        have e2 : 2 * D0 * i0 = 2 * (D0 * i0) := by ring
        omega)
      have := hb2 i; omega
    · set J := 2 * D0 * (i + 1)
      have hJ : j0 ≤ J := by
        have : i + 1 ≤ 2 * D0 * (i + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      have h1 := hj0 J hJ
      have h2 : c (2 * d * i + 2 * d - 1) ≤ c J := hc.monotone (by
        have h1 : d * (i + 1) ≤ D0 * (i + 1) := Nat.mul_le_mul_right _ hdD
        have e1 : 2 * d * i + 2 * d = 2 * (d * (i + 1)) := by ring
        have e2 : J = 2 * (D0 * (i + 1)) := by ring
        omega)
      have h3 : 16 * D0 ^ 2 * c J ≤ 4 * D0 ^ 2 * (i + 1) ^ 2 := by
        have : J ^ 2 = 4 * D0 ^ 2 * (i + 1) ^ 2 := by ring
        simpa [this, hcdef] using h1
      have h4 : 4 * c J ≤ (i + 1) ^ 2 := by
        have : 0 < 4 * D0 ^ 2 := by positivity
        refine Nat.le_of_mul_le_mul_left ?_ this
        calc 4 * D0 ^ 2 * (4 * c J) = 16 * D0 ^ 2 * c J := by ring
          _ ≤ _ := h3
      have h5 : (i + 1) ^ 2 ≤ 4 * i ^ 2 := by
        have : 1 ≤ i := by omega
        nlinarith
      have := hb2 i
      omega
  -- disjointness
  have hUG : ∀ i, Disjoint U (G i) := by
    intro i
    rw [disjoint_left]; intro x hxU hxG
    obtain ⟨a, rfl⟩ := hUB x hxU
    obtain ⟨m, -, hm⟩ := mem_image.1 (hGsub i hxG)
    have := hp.injective hm; omega
  have hGG : ∀ i i', i ≠ i' → Disjoint (G i) (G i') := by
    intro i i' hii
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨m, hm, rfl⟩ := mem_image.1 (hGsub i hx)
    obtain ⟨m', hm', he⟩ := mem_image.1 (hGsub i' hx')
    have := hc.injective he
    subst this
    rw [mem_Ico] at hm hm'
    rcases Nat.lt_or_gt_of_ne hii with h | h
    · have : d * i + d ≤ d * i' := by nlinarith
      have e1 : 2 * d * i = 2 * (d * i) := by ring
      have e2 : 2 * d * i' = 2 * (d * i') := by ring
      omega
    · have : d * i' + d ≤ d * i := by nlinarith
      have e1 : 2 * d * i = 2 * (d * i) := by ring
      have e2 : 2 * d * i' = 2 * (d * i') := by ring
      omega
  -- eventually positive
  have hηpos : ∀ i ≥ i1, η i = 1 := by
    intro i hi
    apply hpos
    intro q hq
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hq
    rw [mem_Ico] at hm
    apply hi1
    have : i ≤ d * i := Nat.le_mul_of_pos_left i hd1
    have e1 : 2 * d * i = 2 * (d * i) := by ring
    omega
  have hit := iterate_ext U G σ d L k η b hUG hGG hη hk hGsum hbL
  -- the target
  have hdvd : d ∣ D0.factorial := Nat.dvd_factorial hd1 hdD
  obtain ⟨e, he⟩ := hdvd
  set t : ℕ := j * e
  have htd : j * D0.factorial = t * d := by rw [he]; ring
  -- lower bound: k < t
  have hkd : |(k : ℤ) * d| ≤ ∑ u ∈ U, (u : ℤ) := by
    have h0 : (k : ℤ) * d ∈ HAP d k L := ⟨0, Nat.zero_le _, by simp⟩
    obtain ⟨F, hF, hsum⟩ := hk h0
    rw [hsum]
    calc |∑ q ∈ F, σ q * (q : ℤ)| ≤ ∑ q ∈ F, |σ q * (q : ℤ)| := abs_sum_le_sum_abs _ _
      _ = ∑ q ∈ F, (q : ℤ) := sum_congr rfl fun q _ => by
          rcases hσ q with h | h <;> simp [h, abs_of_nonneg (Nat.cast_nonneg (α := ℤ) q)]
      _ ≤ ∑ u ∈ U, (u : ℤ) := sum_le_sum_of_subset_of_nonneg hF fun _ _ _ => Nat.cast_nonneg _
  have hkt : k < t := by
    have h1 : (k : ℤ) * d ≤ ∑ u ∈ U, (u : ℤ) := (le_abs_self _).trans hkd
    have h2 : (∑ u ∈ U, (u : ℤ)) < j := by
      have : (∑ u ∈ U, (u : ℤ)) = ((∑ u ∈ U, u : ℕ) : ℤ) := by push_cast; rfl
      rw [this]; exact_mod_cast (by omega : ∑ u ∈ U, u < j)
    have h3 : (j : ℤ) ≤ t * d := by
      have : (j : ℤ) ≤ j * D0.factorial := by
        have := Nat.factorial_pos D0
        exact_mod_cast Nat.le_mul_of_pos_right j this
      rw [show ((j : ℤ) * D0.factorial) = ((j * D0.factorial : ℕ) : ℤ) by push_cast; ring, htd] at this
      push_cast at this; exact this
    have hdpos : (0 : ℤ) < d := by exact_mod_cast hd1
    by_contra hcon
    push Not at hcon
    nlinarith
  -- choose r
  set N0 : ℤ := ∑ i ∈ range i1, min (η i * b i) 0
  have hN0le : N0 ≤ 0 := sum_nonpos fun i _ => min_le_right _ _
  set g : ℕ := (t - (k + N0)).toNat
  set r := i1 + g
  have hnegr : ∑ i ∈ range r, min (η i * b i) 0 = N0 := by
    rw [show r = i1 + g from rfl, sum_range_add]
    have : ∑ x ∈ range g, min (η (i1 + x) * b (i1 + x)) 0 = 0 :=
      sum_eq_zero fun x _ => by rw [hηpos (i1 + x) (by omega)]; simp
    rw [this, add_zero]
  have hbig : g ≤ ∑ i ∈ range r, b i := by
    have h1 : r ^ 2 ≤ ∑ i ∈ range r, b i := by rw [← sum_odd]; exact sum_le_sum fun j _ => hb1 j
    have : r ≤ r ^ 2 := Nat.le_self_pow (by norm_num) r
    omega
  have hg0 : (0 : ℤ) ≤ t - (k + N0) := by linarith
  have hmem : ((t : ℤ) * d) ∈ HAP d (k + N0) (L + ∑ i ∈ range r, b i) :=
    ⟨g, by omega, by rw [Int.toNat_of_nonneg hg0]; ring⟩
  rw [← hnegr] at hmem
  obtain ⟨F, hF, hsum⟩ := hit r hmem
  refine ⟨F, fun q hq => ?_, ?_⟩
  · rcases mem_union.1 (hF hq) with h | h
    · obtain ⟨a, rfl⟩ := hUB q h; exact ⟨_, rfl⟩
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
      obtain ⟨m, -, rfl⟩ := mem_image.1 (hGsub i hi); exact ⟨_, rfl⟩
  · rw [← hsum, htd]; push_cast; ring

end A402167.E2
