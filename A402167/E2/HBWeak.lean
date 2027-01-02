module

public import A402167.E2.Weak
public import A402167.E2.Chain
public import A402167.E2.Growth2

@[expose] public section

open Finset Filter Real

namespace A402167.E2

/-- Exponents `a (i+1) = ⌊a i * r⌋`. -/
noncomputable def expSeq (a0 : ℕ) (r : ℝ) : ℕ → ℕ
  | 0 => a0
  | i + 1 => ⌊(expSeq a0 r i : ℝ) * r⌋₊

/-- The block hypothesis of Lemma 3 from the weak AP theorem and a growth bound `p n ≤ n^c`. -/
theorem HB_weak {g η c : ℝ} (hW : WeakAP g η) (hg : 0 < g) (hη : 0 < η) (hη1 : η < 1)
    (p : ℕ → ℕ) (hp : StrictMono p) (hp0 : 1 ≤ p 0) (hc1 : 1 ≤ c) (hcg : g < 1 / c)
    (hev : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ c) :
    ∃ D0, 1 ≤ D0 ∧ ∀ L, ∃ U : Finset ℕ, (∀ u ∈ U, ∃ j, u = p (2 * j)) ∧
      ∀ σ : ℕ → ℤ, (∀ q, σ q = 1 ∨ σ q = -1) → ∃ d, 1 ≤ d ∧ d ≤ D0 ∧ ∃ k : ℤ, HAP d k L ⊆ SQ U σ := by
  classical
  obtain ⟨N₁, hW⟩ := hW
  have hc0 : 0 < c := by linarith
  set ε := 1 / c - g with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set r := 1 / (1 - η) with hr
  have hr1 : 1 < r := by rw [hr, lt_div_iff₀ (by linarith)]; linarith
  have hr_eta : r * (1 - η) = 1 := by rw [hr]; field_simp
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  -- choice of the base
  have hb1 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ ε := (tendsto_rpow_atTop hε0).eventually_ge_atTop 16
  have hb2 : ∀ᶠ x : ℝ in atTop, (n0 : ℝ) + 4 ≤ x ^ (1 / c) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 ((ev_nat hb1).and ((ev_nat hb2).and
    ((eventually_ge_atTop N₁).and (eventually_ge_atTop 2))))
  obtain ⟨hN0a, hN0b, hN0c, hN0d⟩ := hN0 N0 le_rfl
  have hN0R : (1 : ℝ) ≤ N0 := by exact_mod_cast (show 1 ≤ N0 by omega)
  -- exponents
  set a0 := ⌈2 / (r - 1)⌉₊ + 1 with ha0
  have ha0r : 2 ≤ (a0 : ℝ) * (r - 1) := by
    have h1 : 2 / (r - 1) ≤ ⌈2 / (r - 1)⌉₊ := Nat.le_ceil _
    have h2 : (2 / (r - 1)) * (r - 1) = 2 := by field_simp
    have : (2 / (r - 1)) ≤ a0 := by rw [ha0]; push_cast; linarith
    nlinarith
  set a : ℕ → ℕ := expSeq a0 r with hadef
  have ha_zero : a 0 = a0 := rfl
  have ha_succ : ∀ i, a (i + 1) = ⌊(a i : ℝ) * r⌋₊ := fun i => rfl
  have ha_le : ∀ i, (a (i + 1) : ℝ) ≤ a i * r := fun i => by
    rw [ha_succ]; exact Nat.floor_le (by positivity)
  have ha_grow : ∀ i, a0 + i ≤ a i := by
    intro i
    induction i with
    | zero => simp [ha_zero]
    | succ i ih =>
      have h1 : (a i : ℝ) * r - 1 < a (i + 1) := by rw [ha_succ]; exact Nat.sub_one_lt_floor _
      have h2 : (a0 : ℝ) * (r - 1) ≤ a i * (r - 1) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (show a0 ≤ a i by omega)) (by linarith)
      have h3 : (a i : ℝ) + 1 < a (i + 1) := by nlinarith
      have : a i + 1 < a (i + 1) + 1 := by exact_mod_cast (show (a i : ℝ) + 1 < a (i + 1) + 1 by linarith)
      omega
  have ha_mono : ∀ i, a i ≤ a (i + 1) := fun i => by
    have h1 : (a i : ℝ) * r - 1 < a (i + 1) := by rw [ha_succ]; exact Nat.sub_one_lt_floor _
    have h2 : (a0 : ℝ) * (r - 1) ≤ a i * (r - 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show a0 ≤ a i by have := ha_grow i; omega))
        (by linarith)
    have : (a i : ℝ) < a (i + 1) + 1 := by nlinarith
    exact_mod_cast (show (a i : ℝ) ≤ a (i + 1) by
      have : a i < a (i + 1) + 1 := by exact_mod_cast this
      exact_mod_cast (show a i ≤ a (i + 1) by omega))
  set N : ℕ → ℕ := fun i => N0 ^ a i with hNdef
  have hNR : ∀ i, ((N i : ℕ) : ℝ) = (N0 : ℝ) ^ ((a i : ℕ) : ℝ) := fun i => by
    simp only [hNdef]; push_cast; rw [rpow_natCast]
  have hNge : ∀ i, N0 ≤ N i := fun i => by
    simp only [hNdef]
    calc N0 = N0 ^ 1 := (pow_one _).symm
      _ ≤ N0 ^ a i := Nat.pow_le_pow_right (by omega) (by have := ha_grow i; omega)
  have hNmono : ∀ i, N i ≤ N (i + 1) := fun i => Nat.pow_le_pow_right (by omega) (ha_mono i)
  -- (R1): a difference allowed at scale `N (i+1)` is at most `N i`
  have hR1 : ∀ i (d : ℕ), (d : ℝ) ≤ (N (i + 1) : ℝ) ^ (1 - η) → d ≤ N i := by
    intro i d hd
    have h1 : (N (i + 1) : ℝ) ^ (1 - η) ≤ N i := by
      rw [hNR, hNR, ← rpow_mul (by linarith)]
      apply rpow_le_rpow_of_exponent_le hN0R
      have := ha_le i
      calc (a (i + 1) : ℝ) * (1 - η) ≤ (a i * r) * (1 - η) :=
            mul_le_mul_of_nonneg_right this (by linarith)
        _ = a i := by rw [mul_assoc, hr_eta, mul_one]
    exact_mod_cast hd.trans h1
  -- blocks
  set U : ℕ → Finset ℕ := fun i =>
    ((range (N i + 1)).filter (fun j => cls i j ∧ p (2 * j) ≤ N i)).image (fun j => p (2 * j))
  have hUmem : ∀ i, ∀ x ∈ U i, 1 ≤ x ∧ x ≤ N i := by
    intro i x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact ⟨hp0.trans (hp.monotone (Nat.zero_le _)), (mem_filter.1 hj).2.2⟩
  have hUdisj : ∀ i i', i ≠ i' → Disjoint (U i) (U i') := by
    intro i i' hii
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    obtain ⟨j', hj', he⟩ := mem_image.1 hx'
    have : j' = j := by have := hp.injective he; omega
    subst this
    exact hii (cls_unique (mem_filter.1 hj).2.1 (mem_filter.1 hj').2.1)
  have hUcard : ∀ i, 2 * (N i : ℝ) ^ g ≤ (U i).card := by
    intro i
    have hNi : (1 : ℝ) ≤ N i := by exact_mod_cast (show 1 ≤ N i by have := hNge i; omega)
    have hNpos : (0 : ℝ) < N i := by linarith
    set M := ⌊(N i : ℝ) ^ (1 / c) / 2⌋₊ with hM
    have hMle : (M : ℝ) ≤ (N i : ℝ) ^ (1 / c) / 2 := Nat.floor_le (by positivity)
    have hMgt : (N i : ℝ) ^ (1 / c) / 2 < M + 1 := Nat.lt_floor_add_one _
    have hbig : (n0 : ℝ) + 4 ≤ (N i : ℝ) ^ (1 / c) :=
      hN0b.trans (rpow_le_rpow (by positivity) (by exact_mod_cast hNge i) (by positivity))
    have h2M : n0 ≤ 2 * M := by
      have : (n0 : ℝ) ≤ 2 * M := by linarith
      exact_mod_cast this
    have hpM : p (2 * M) ≤ N i := by
      have h1 := hn0 (2 * M) h2M
      have h3 : ((2 * M : ℕ) : ℝ) ≤ (N i : ℝ) ^ (1 / c) := by push_cast; linarith
      have h4 : ((2 * M : ℕ) : ℝ) ^ c ≤ ((N i : ℝ) ^ (1 / c)) ^ c :=
        rpow_le_rpow (by positivity) h3 hc0.le
      rw [← rpow_mul hNpos.le, one_div_mul_cancel hc0.ne', rpow_one] at h4
      exact_mod_cast h1.trans h4
    have hMN : M ≤ N i := by
      exact le_trans (by omega : M ≤ 2 * M) ((hp.id_le (2 * M)).trans hpM)
    have hsub : (range (M + 1)).filter (fun j => cls i j) ⊆
        (range (N i + 1)).filter (fun j => cls i j ∧ p (2 * j) ≤ N i) := by
      intro j hj
      obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
      rw [mem_range] at hj1
      exact mem_filter.2 ⟨mem_range.2 (by omega), hj2,
        (hp.monotone (show 2 * j ≤ 2 * M by omega)).trans hpM⟩
    have hcardU : (U i).card = ((range (N i + 1)).filter (fun j => cls i j ∧ p (2 * j) ≤ N i)).card :=
      card_image_of_injective _ (fun x y h => by have := hp.injective h; omega)
    have hc1' : (M + 1) / 2 ^ (i + 1) ≤ (U i).card :=
      (card_cls i (M + 1)).trans (hcardU ▸ card_le_card hsub)
    have hdiv := nat_div_gt (M + 1) (2 ^ (i + 1)) (by positivity)
    have hc2 : ((M + 1 : ℕ) : ℝ) / ((2 ^ (i + 1) : ℕ) : ℝ) - 1 < (U i).card :=
      lt_of_lt_of_le hdiv (by exact_mod_cast hc1')
    push_cast at hc2
    -- N^(1/c) = N^g * N^ε and N^ε ≥ 16^(i+1)
    have hsplit : (N i : ℝ) ^ (1 / c) = (N i : ℝ) ^ g * (N i : ℝ) ^ ε := by
      rw [← rpow_add hNpos, hε]; ring_nf
    have hNe : (16 : ℝ) ^ (i + 1) ≤ (N i : ℝ) ^ ε := by
      rw [hNR, ← rpow_mul (by linarith), mul_comm, rpow_mul (by linarith), rpow_natCast]
      calc (16 : ℝ) ^ (i + 1) ≤ 16 ^ a i := pow_le_pow_right₀ (by norm_num) (by have := ha_grow i; omega)
        _ ≤ ((N0 : ℝ) ^ ε) ^ a i := pow_le_pow_left₀ (by norm_num) hN0a _
    have hg1 : (1 : ℝ) ≤ (N i : ℝ) ^ g := one_le_rpow hNi hg.le
    have h16 : (3 : ℝ) * 2 ^ (i + 2) ≤ 16 ^ (i + 1) := by
      have : (3 : ℝ) * 2 ^ (i + 2) = 12 * 2 ^ i := by ring
      rw [this, pow_succ]
      have : (2 : ℝ) ^ i ≤ 16 ^ i := pow_le_pow_left₀ (by norm_num) (by norm_num) i
      have h0 : (0 : ℝ) ≤ 16 ^ i := by positivity
      linarith
    have hpow : (0 : ℝ) < 2 ^ (i + 1) := by positivity
    have key : 2 * (N i : ℝ) ^ g + 1 ≤ ((M : ℝ) + 1) / 2 ^ (i + 1) := by
      rw [le_div_iff₀ hpow]
      have e : (2 : ℝ) ^ (i + 2) = 2 * 2 ^ (i + 1) := by ring
      have h5 : 3 * 2 ^ (i + 2) * (N i : ℝ) ^ g ≤ (N i : ℝ) ^ (1 / c) := by
        rw [hsplit]; nlinarith
      nlinarith
    linarith
  -- assemble
  refine ⟨N 0, by have := hNge 0; omega, fun L => ?_⟩
  have hJ : L ≤ N L := by
    have h1 : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ N0 ^ a L := (Nat.pow_le_pow_left (by omega) L).trans
      (Nat.pow_le_pow_right (by omega) (by have := ha_grow L; omega))
    simp only [hNdef]; omega
  refine ⟨(range (L + 1)).biUnion U, fun u hu => ?_, fun σ hσ => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hu
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    exact ⟨j, rfl⟩
  · have hblock : ∀ i, ∃ d : ℕ, ∃ k : ℤ, 1 ≤ d ∧ (d : ℝ) ≤ (N i : ℝ) ^ (1 - η) ∧
        HAP d k (4 * N i) ⊆ SQ (U i) σ := fun i =>
      block_ap_weak hW ((hN0 N0 le_rfl).2.2.1.trans (hNge i)) (hUmem i) (hUcard i) σ hσ
    choose d k hd1 hdb hAP using hblock
    have hd0 : d 0 ≤ N 0 := by
      have h1 : (N 0 : ℝ) ^ (1 - η) ≤ N 0 := by
        have hN1 : (1 : ℝ) ≤ N 0 := by exact_mod_cast (show 1 ≤ N 0 by have := hNge 0; omega)
        calc (N 0 : ℝ) ^ (1 - η) ≤ (N 0 : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le hN1 (by linarith)
          _ = N 0 := rpow_one _
      exact_mod_cast (hdb 0).trans h1
    obtain ⟨e, he1, heD, c', hc'⟩ := chain U hUdisj σ N d (fun i => 4 * N i) k (N 0) L
      (fun i _ => hAP i) (fun i _ => hd1 i) (fun i _ => le_rfl)
      (fun i _ => hR1 i (d (i + 1)) (hdb (i + 1))) (fun i _ => hNmono i) hd0 le_rfl
    exact ⟨e, he1, heD, c', (HAP_mono hJ).trans hc'⟩

end A402167.E2
