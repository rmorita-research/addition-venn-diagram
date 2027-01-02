module

public import A402167.E2.Periodic
public import A402167.E2.Choose
public import A402167.E2.Per
public import A402167.E2.Growth2

@[expose] public section

open Finset Filter Real

namespace A402167.E2

theorem two_pow_ineq {k : ℕ} (hk : 2 ≤ k) : 2 ^ (2 ^ k / 2) + 2 ^ (k + 1) < 2 ^ (2 ^ k) := by
  have h1 : k ≤ 2 ^ (k - 1) := by
    have := Nat.lt_two_pow_self (n := k - 1); omega
  have e : 2 ^ k / 2 = 2 ^ (k - 1) := by
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    omega
  rw [e]
  have h2 : 2 ^ (k + 1) ≤ 2 ^ (2 ^ (k - 1) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (k - 1) + 2 ≤ 2 ^ k := by
    have : 2 ≤ 2 ^ (k - 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ k = 2 ^ (k - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    omega
  have h4 : 2 ^ (2 ^ (k - 1) + 2) ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by norm_num) h3
  rw [pow_succ] at h2; rw [pow_add] at h4
  have : 0 < 2 ^ 2 ^ (k - 1) := by positivity
  omega

/-- Eventual periodicity of the subset sums whenever the part values grow like `n ^ c`, `c < 2`. -/
def PerOracle : Prop := ∀ (m : ℕ → ℕ∞) (p : ℕ → ℕ), StrictMono p → 1 ≤ p 0 → (∀ i, m (p i) ≠ 0) →
  ∀ c : ℝ, 1 ≤ c → c < 2 → (∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ c) →
    ∃ D, 1 ≤ D ∧ ∃ x0, ∀ x ≥ x0, IHits m x ↔ IHits m (x + D)

/-- The main argument, from the periodicity statement. -/
theorem exponent_two_of_per (hP : PerOracle) {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((range (n + 1)).image a)) (β₀ : ℝ) (hβ₀ : β₀ < 2) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ β₀ < a n := by
  classical
  by_contra hcon
  rw [not_frequently] at hcon
  set β := max β₀ 1 with hβdef
  have hβ1 : 1 ≤ β := le_max_right _ _
  have hβ2 : β < 2 := max_lt hβ₀ (by norm_num)
  have hle : ∀ᶠ n : ℕ in atTop, (a n : ℝ) ≤ (n : ℝ) ^ β := by
    filter_upwards [hcon, eventually_ge_atTop 1] with n hn hn1
    push Not at hn
    exact hn.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_max_left _ _))
  -- positivity of the terms
  have ha0 : 1 ≤ a 0 := by
    by_contra h0
    have h0 : a 0 = 0 := by omega
    obtain ⟨M, hMpos, hM⟩ := hcomp 0 {a 0} (by simp)
    obtain ⟨T, hT, hT0, hs⟩ := (hM (a 0) (by simp)).2 (by simp)
    obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hT0
    have := hMpos t (Multiset.mem_of_le hT ht)
    have := Multiset.le_sum_of_mem ht
    omega
  have hpos : ∀ n, 1 ≤ a n := fun n => ha0.trans (hmono.monotone (Nat.zero_le n))
  have hcomp' : ∀ n, Complete ((range n).image a) := fun n =>
    (hcomp n).mono (image_subset_image (range_subset_range.2 (by omega)))
  -- blocks
  set I : ℕ → Finset ℕ := fun k => (Ico (2 ^ k) (2 ^ (k + 1))).image a with hIdef
  set X : ℕ → ℕ := fun k => a (2 ^ (k + 1)) with hXdef
  set r : ℕ → ℕ := fun k => 2 ^ k / (4 * (Nat.log 2 (X k + 1) + 1)) with hrdef
  have hIcard : ∀ k, (I k).card = 2 ^ k := fun k => by
    simp only [hIdef]; rw [card_image_of_injective _ hmono.injective, Nat.card_Ico, pow_succ]; omega
  have hIX : ∀ k, ∀ y ∈ I k, 1 ≤ y ∧ y ≤ X k := by
    intro k y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact ⟨hpos i, hmono.monotone (mem_Ico.1 hi).2.le⟩
  have hIlow : ∀ k, ∀ y ∈ I k, 2 ^ k ≤ y := by
    intro k y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
    exact (mem_Ico.1 hi).1.trans (hmono.id_le i)
  have hIdisj : ∀ j k y, y ∈ I j → y ∈ I k → j = k := by
    intro j k y hj hk
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    obtain ⟨i', hi', he⟩ := mem_image.1 hk
    have := hmono.injective he; subst this
    have h1 := mem_Ico.1 hi; have h2 := mem_Ico.1 hi'
    have a1 : j < k + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.1.trans_lt h2.2)
    have a2 : k < j + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h2.1.trans_lt h1.2)
    omega
  have hcount : ∀ k, 2 ≤ k → (X k + 1) ^ (2 * r k) + (perFam (I k) k).card < 2 ^ (I k).card := by
    intro k hk
    rw [hIcard]
    set L := Nat.log 2 (X k + 1)
    have h1 : X k + 1 < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : (X k + 1) ^ (2 * r k) ≤ 2 ^ (2 ^ k / 2) := by
      calc (X k + 1) ^ (2 * r k) ≤ (2 ^ (L + 1)) ^ (2 * r k) := Nat.pow_le_pow_left h1.le _
        _ = 2 ^ ((L + 1) * (2 * r k)) := by rw [← pow_mul]
        _ ≤ 2 ^ (2 ^ k / 2) := by
          apply Nat.pow_le_pow_right (by norm_num)
          have : r k * (4 * (L + 1)) ≤ 2 ^ k := Nat.div_mul_le_self _ _
          have e : (L + 1) * (2 * r k) * 2 = r k * (4 * (L + 1)) := by ring
          omega
    have h3 := card_perFam (I k) k
    have h4 := two_pow_ineq hk
    omega
  -- choose the set `S` block by block
  have hT : ∀ k, ∃ T : Finset ℕ, T ⊆ I k ∧ (2 ≤ k → T ∉ perFam (I k) k ∧
      ∀ m : ℕ → ℕ∞, m 0 = 0 → (∀ y ∈ I k, IHits m y ↔ y ∈ T) →
        r k < #((range (X k + 1)).filter (fun d => m d ≠ 0))) := by
    intro k
    by_cases hk : 2 ≤ k
    · obtain ⟨T, h1, h2, h3⟩ := exists_block (I k) (X k) (r k) (hIX k) _ (hcount k hk)
      exact ⟨T, h1, fun _ => ⟨h2, h3⟩⟩
    · exact ⟨∅, empty_subset _, fun h => absurd h hk⟩
  choose T hTI hTprop using hT
  set S : Set ℕ := {y | ∃ k, y ∈ T k}
  have hSI : ∀ k, ∀ y ∈ I k, y ∈ S ↔ y ∈ T k := by
    intro k y hy
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => ⟨k, h⟩⟩
    have := hIdisj j k y (hTI j hj) hy; subst this; exact hj
  obtain ⟨m, hm0, hm⟩ := lemma1 a hpos hcomp' S
  have hmI : ∀ k, ∀ y ∈ I k, IHits m y ↔ y ∈ T k := by
    intro k y hy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hy
    rw [hm i, hSI k _ hy]
  set P : ℕ → Prop := fun d => m d ≠ 0
  have hmany : ∀ k, 2 ≤ k → r k < Nat.count P (X k + 1) := by
    intro k hk
    rw [Nat.count_eq_card_filter_range]
    exact (hTprop k hk).2 m hm0 (hmI k)
  -- size of the blocks
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hle
  have hXb : ∀ᶠ k : ℕ in atTop, (X k : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * β) := by
    filter_upwards [eventually_ge_atTop N0] with k hk
    have hk' : N0 ≤ 2 ^ (k + 1) := hk.trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have := hN0 _ hk'
    calc (X k : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) ^ β := this
      _ = (2 : ℝ) ^ (((k : ℝ) + 1) * β) := by
        push_cast
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; push_cast; ring_nf
  have hcnt : ∀ᶠ k : ℕ in atTop, 2 ^ k / (8 * k + 12) < Nat.count P (X k + 1) := by
    filter_upwards [hXb, eventually_ge_atTop 2] with k hk hk2
    refine lt_of_le_of_lt ?_ (hmany k hk2)
    simp only [hrdef]
    apply Nat.div_le_div_left _ (by positivity)
    -- Nat.log 2 (X k + 1) ≤ 2k+2
    have h1 : (X k : ℝ) ≤ (2 : ℝ) ^ (2 * k + 2) := by
      refine hk.trans ?_
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; nlinarith)
    have h2 : X k + 1 < 2 ^ (2 * k + 3) := by
      have : X k ≤ 2 ^ (2 * k + 2) := by exact_mod_cast h1
      have h4 : 2 ≤ 2 ^ (2 * k + 2) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (2 * k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega
    have h3 : Nat.log 2 (X k + 1) < 2 * k + 3 := Nat.log_lt_of_lt_pow (by omega) h2
    omega
  obtain ⟨hinf, c, hc1, hc2, hgrow⟩ := growth_of_counts P X hβ1 hβ2 hXb hcnt
  -- periodicity
  set p := Nat.nth P
  have hp : StrictMono p := Nat.nth_strictMono hinf
  have hpm : ∀ i, m (p i) ≠ 0 := fun i => Nat.nth_mem_of_infinite hinf i
  have hp0 : 1 ≤ p 0 := by
    by_contra h; have : p 0 = 0 := by omega
    exact hpm 0 (by rw [this, hm0])
  obtain ⟨D, hD, x0, hper⟩ := hP m p hp hp0 hpm c hc1 hc2 hgrow
  -- contradiction on a late block
  set k := D * (x0 + 1) + 2
  have hk2 : 2 ≤ k := by omega
  have hDk : D ≤ k := by
    have : D ≤ D * (x0 + 1) := Nat.le_mul_of_pos_right D (by omega)
    omega
  have hlow : ∀ y ∈ I k, D * (x0 + 1) ≤ y := fun y hy =>
    (show D * (x0 + 1) ≤ 2 ^ k from (show D * (x0 + 1) ≤ k by omega).trans Nat.lt_two_pow_self.le).trans
      (hIlow k y hy)
  have hmem := mem_perFam (P := fun y => IHits m y) hD hDk hper (I k) hlow
  have heq : (I k).filter (fun y => IHits m y) = T k := by
    ext y
    simp only [mem_filter]
    exact ⟨fun ⟨hy, h⟩ => (hmI k y hy).1 h, fun h => ⟨hTI k h, (hmI k y (hTI k h)).2 h⟩⟩
  rw [heq] at hmem
  exact (hTprop k hk2).1 hmem

/-- **Main theorem (conditional on Sárközy's theorem).** Every increasing sequence all of whose
initial diagrams are complete satisfies `a n > n ^ β` for infinitely many `n`, for every `β < 2`. -/
theorem exponent_two (hS : Sarkozy) {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((range (n + 1)).image a)) (β₀ : ℝ) (hβ₀ : β₀ < 2) :
    ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ β₀ < a n :=
  exponent_two_of_per (fun m p hp hp0 hpm _ hc1 hc2 hgrow =>
    periodic_of_growth hS m p hp hp0 hpm hc1 hc2 hgrow) hmono hcomp β₀ hβ₀

end A402167.E2
