module

public import A402167.E2.Real

@[expose] public section

open Filter Real

namespace A402167.E2

theorem nat_div_gt (m n : ℕ) (hn : 0 < n) : (m : ℝ) / n - 1 < ((m / n : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod m n
  have h2 := Nat.mod_lt m hn
  have h3 : m < n * (m / n + 1) := by nlinarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hnR]
  have : (m : ℝ) < n * ((m / n : ℕ) + 1) := by exact_mod_cast h3
  linarith

/-- `2^(kθ) + 1 ≤ 2^k/(8k+12)` eventually, for `θ < 1`. -/
theorem ev_two_pow {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ∀ᶠ k : ℕ in atTop, (2 : ℝ) ^ ((k : ℝ) * θ) + 1 ≤ (2 : ℝ) ^ k / (8 * k + 12) := by
  set r0 : ℝ := (2 : ℝ) ^ (1 - θ)
  have hr0 : 1 < r0 := one_lt_rpow (by norm_num) (by linarith)
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr0
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 40 by norm_num)),
    eventually_ge_atTop 1] with k hk hk1
  simp only [pow_one] at hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hrk : 0 < r0 ^ k := pow_pos (by linarith) k
  have h40 : 40 * (k : ℝ) < r0 ^ k := by
    rw [div_lt_iff₀ hrk] at hk; linarith
  have he : (2 : ℝ) ^ ((k : ℝ) * θ) * r0 ^ k = 2 ^ k := by
    rw [← rpow_natCast r0, ← rpow_mul (by norm_num), ← rpow_add (by norm_num), ← rpow_natCast]
    ring_nf
  have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * θ) := one_le_rpow (by norm_num) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith

/-- From many part values up to `X k` (with `X k ≤ 2^((k+1)β)`), the enumeration of the part values
grows at most like `n ^ c` for some `c < 2`. -/
theorem growth_of_counts (P : ℕ → Prop) [DecidablePred P] (X : ℕ → ℕ) {β : ℝ} (h1 : 1 ≤ β)
    (h2 : β < 2) (hX : ∀ᶠ k : ℕ in atTop, (X k : ℝ) ≤ (2 : ℝ) ^ (((k : ℝ) + 1) * β))
    (hc : ∀ᶠ k : ℕ in atTop, 2 ^ k / (8 * k + 12) < Nat.count P (X k + 1)) :
    (Set.ofPred P).Infinite ∧ ∃ c : ℝ, 1 ≤ c ∧ c < 2 ∧
      ∀ᶠ n : ℕ in atTop, (Nat.nth P n : ℝ) ≤ (n : ℝ) ^ c := by
  set θ := (β / 2 + 1) / 2 with hθdef
  have hθ0 : 0 < θ := by rw [hθdef]; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  have hbθ : β / θ < 2 := by rw [div_lt_iff₀ hθ0, hθdef]; linarith
  have hbθ1 : 1 ≤ β / θ := by rw [le_div_iff₀ hθ0]; linarith
  set c := (β / θ + 2) / 2 with hcdef
  have hcb : β / θ < c := by rw [hcdef]; linarith
  obtain ⟨K0, hK0⟩ := eventually_atTop.1 ((ev_two_pow hθ0.le hθ1).and (hX.and hc))
  -- core: for large n some block has more than n part values and is small
  have core : ∀ᶠ n : ℕ in atTop, ∃ k, n < Nat.count P (X k + 1) ∧ (X k : ℝ) ≤ (n : ℝ) ^ c := by
    filter_upwards [ev_nat (ev_pow_lt hcb 16), eventually_ge_atTop (2 ^ K0), eventually_ge_atTop 1]
      with n hn hnK hn1
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hnpos : (0 : ℝ) < n := by linarith
    set l := Real.logb 2 n with hl
    have hl0 : 0 ≤ l := Real.logb_nonneg (by norm_num) hnR
    have hlK : (K0 : ℝ) ≤ l := by
      rw [hl, Real.le_logb_iff_rpow_le (by norm_num) hnpos, rpow_natCast]
      exact_mod_cast hnK
    set k := ⌈l / θ⌉₊ with hk
    have hlθ : l ≤ l / θ := by rw [le_div_iff₀ hθ0]; nlinarith
    have hk1 : l / θ ≤ k := Nat.le_ceil _
    have hk2 : (k : ℝ) < l / θ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hkK : K0 ≤ k := by exact_mod_cast (hlK.trans (hlθ.trans hk1))
    obtain ⟨hA, hB, hC⟩ := hK0 k hkK
    refine ⟨k, ?_, ?_⟩
    · -- n ≤ 2^(kθ) < count
      have h3 : (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * θ) := by
        have : (n : ℝ) = (2 : ℝ) ^ l := (Real.rpow_logb (by norm_num) (by norm_num) hnpos).symm
        rw [this]
        exact rpow_le_rpow_of_exponent_le (by norm_num) (by rw [div_le_iff₀ hθ0] at hk1; linarith)
      have h4 := nat_div_gt (2 ^ k) (8 * k + 12) (by omega)
      have h5 : ((2 ^ k / (8 * k + 12) : ℕ) : ℝ) < Nat.count P (X k + 1) := by exact_mod_cast hC
      push_cast at h4 h5
      have : (n : ℝ) < Nat.count P (X k + 1) := by linarith
      exact_mod_cast this
    · -- X k ≤ 2^((k+1)β) ≤ 16 n^(β/θ) < n^c
      have h3 : ((k : ℝ) + 1) * β ≤ l * (β / θ) + 4 := by
        have : ((k : ℝ) + 1) * β ≤ (l / θ + 2) * β := by nlinarith
        have e : (l / θ + 2) * β = l * (β / θ) + 2 * β := by field_simp
        linarith
      have h4 : (2 : ℝ) ^ (((k : ℝ) + 1) * β) ≤ (2 : ℝ) ^ (l * (β / θ) + 4) :=
        rpow_le_rpow_of_exponent_le (by norm_num) h3
      have h5 : (2 : ℝ) ^ (l * (β / θ) + 4) = 16 * (n : ℝ) ^ (β / θ) := by
        rw [rpow_add (by norm_num), rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hnpos]
        norm_num; ring
      linarith
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 core
  have hinf : (Set.ofPred P).Infinite := by
    intro hfin
    obtain ⟨k, hk, -⟩ := hn0 (n0 + hfin.toFinset.card) (by omega)
    have : Nat.count P (X k + 1) ≤ hfin.toFinset.card := by
      rw [Nat.count_eq_card_filter_range]
      exact Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter] at hx
        simpa using hx.2
    omega
  refine ⟨hinf, c, by rw [hcdef]; linarith, by rw [hcdef]; linarith, ?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn
  obtain ⟨k, hk, hX'⟩ := hn0 n hn
  have := Nat.nth_lt_of_lt_count hk
  have : (Nat.nth P n : ℝ) ≤ X k := by exact_mod_cast (show Nat.nth P n ≤ X k by omega)
  linarith

end A402167.E2
