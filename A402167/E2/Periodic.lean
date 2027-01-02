module

public import A402167.E2.HB
public import A402167.E2.Lemma3

@[expose] public section

open Finset Filter Real

namespace A402167.E2

/-- If the parts grow at most like `n ^ c` with `c < 2`, the even parts are dense enough. -/
theorem HD_of_growth {p : ℕ → ℕ} (hp : StrictMono p) {c : ℝ} (hc1 : 1 ≤ c) (hc : c < 2)
    (hev : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ ((1 / 2 + 1 / c) / 2) ≤ cnt p (Nat.sqrt N) N := by
  have hc0 : 0 < c := by linarith
  set g := (1 / 2 + 1 / c) / 2 with hg
  have h12 : (1 : ℝ) / 2 < 1 / c := by rw [div_lt_div_iff₀ (by norm_num) hc0]; linarith
  have hgc : g < 1 / c := by rw [hg]; linarith
  have hgh : 1 / 2 < g := by rw [hg]; linarith
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  have h1 := ev_nat (ev_pow_lt hgc 4)
  filter_upwards [h1, eventually_ge_atTop ((n0 + 1) ^ 2), eventually_ge_atTop 1] with N hN hNn0 hN1
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set M := ⌊(N : ℝ) ^ (1 / c) / 2⌋₊ with hM
  have hMle : (M : ℝ) ≤ (N : ℝ) ^ (1 / c) / 2 := Nat.floor_le (by positivity)
  have hMgt : (N : ℝ) ^ (1 / c) / 2 < M + 1 := Nat.lt_floor_add_one _
  have hsq : n0 + 1 ≤ Nat.sqrt N := Nat.le_sqrt'.2 hNn0
  -- j in [sqrt N, M] are counted
  have hsub : Icc (Nat.sqrt N) M ⊆
      (range (N + 1)).filter (fun j => Nat.sqrt N < p (2 * j) ∧ p (2 * j) ≤ N) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := mem_Icc.1 hj
    have hpj : 2 * j ≤ p (2 * j) := hp.id_le (2 * j)
    have hpN : p (2 * j) ≤ N := by
      have h2 := hn0 (2 * j) (by omega)
      have h3 : ((2 * j : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / c) := by
        push_cast; have : (j : ℝ) ≤ M := by exact_mod_cast hj2
        linarith
      have h4 : ((2 * j : ℕ) : ℝ) ^ c ≤ ((N : ℝ) ^ (1 / c)) ^ c :=
        rpow_le_rpow (by positivity) h3 hc0.le
      rw [← rpow_mul hNpos.le, one_div_mul_cancel hc0.ne', rpow_one] at h4
      exact_mod_cast h2.trans h4
    refine mem_filter.2 ⟨mem_range.2 (by omega), by omega, hpN⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Icc] at hcard
  have hs : (Nat.sqrt N : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.nat_sqrt_le_real_sqrt
  have hs2 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ g :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hgh.le
  have hcR : (M : ℝ) + 1 - Nat.sqrt N ≤ cnt p (Nat.sqrt N) N := by
    have : M + 1 - Nat.sqrt N ≤ cnt p (Nat.sqrt N) N := hcard
    have h' : (M + 1 : ℝ) - Nat.sqrt N ≤ ((M + 1 - Nat.sqrt N : ℕ) : ℝ) := by
      rcases le_total (Nat.sqrt N) (M + 1) with h | h
      · rw [Nat.cast_sub h]; push_cast; linarith
      · have : ((M : ℝ) + 1) ≤ Nat.sqrt N := by exact_mod_cast h
        have : (0 : ℝ) ≤ ((M + 1 - Nat.sqrt N : ℕ) : ℝ) := Nat.cast_nonneg _
        linarith
    exact h'.trans (by exact_mod_cast this)
  have h4 : 4 * (N : ℝ) ^ g < (N : ℝ) ^ (1 / c) := hN
  have hgpos : 0 < (N : ℝ) ^ g := rpow_pos_of_pos hNpos g
  linarith

theorem HC_of_growth {p : ℕ → ℕ} {c : ℝ} (hc1 : 1 ≤ c) (hc : c < 2)
    (hev : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ c) :
    ∀ K : ℕ, ∃ j0, ∀ j ≥ j0, K * p (2 * j + 1) ≤ j ^ 2 := by
  intro K
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hev
  have h1 := ev_nat (ev_pow_lt (show c < 2 from hc) (K * 3 ^ c))
  obtain ⟨j1, hj1⟩ := eventually_atTop.1 h1
  refine ⟨n0 + j1 + 1, fun j hj => ?_⟩
  have hjpos : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have h2 := hn0 (2 * j + 1) (by omega)
  have h3 : ((2 * j + 1 : ℕ) : ℝ) ^ c ≤ (3 * (j : ℝ)) ^ c :=
    rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith)
  rw [mul_rpow (by norm_num) (by linarith)] at h3
  have h4 := hj1 j (by omega)
  rw [show ((j : ℝ) ^ (2 : ℝ)) = (j : ℝ) ^ 2 from rpow_two _] at h4
  have h5 : ((K * p (2 * j + 1) : ℕ) : ℝ) ≤ ((j ^ 2 : ℕ) : ℝ) := by
    push_cast
    have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    calc (K : ℝ) * p (2 * j + 1) ≤ K * (3 ^ c * (j : ℝ) ^ c) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) hK
      _ = K * 3 ^ c * (j : ℝ) ^ c := by ring
      _ ≤ (j : ℝ) ^ 2 := h4.le
  exact_mod_cast h5

/-- Lemma 3 with its hypotheses discharged: parts growing like `n ^ c`, `c < 2`, under Sárközy. -/
theorem lemma3_of_growth (hS : Sarkozy) (p : ℕ → ℕ) (hp : StrictMono p) (hp0 : 1 ≤ p 0)
    {c : ℝ} (hc1 : 1 ≤ c) (hc : c < 2) (hev : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ c) :
    ∃ D H : ℕ, 1 ≤ D ∧ ∀ σ : ℕ → ℤ, (∀ q, σ q = 1 ∨ σ q = -1) → (∃ i1, ∀ j ≥ i1, σ (p j) = 1) →
      ∀ j ≥ H, ∃ F : Finset ℕ, (∀ q ∈ F, ∃ i, q = p i) ∧ ((j * D : ℕ) : ℤ) = ∑ q ∈ F, σ q * q := by
  have hc0 : 0 < c := by linarith
  have h12 : (1 : ℝ) / 2 < 1 / c := by rw [div_lt_div_iff₀ (by norm_num) hc0]; linarith
  have h1c : 1 / c ≤ 1 := by rw [div_le_one hc0]; exact hc1
  exact lemma3 p hp hp0
    (HB_of hS p hp (g := (1 / 2 + 1 / c) / 2) (by linarith) (by linarith) (HD_of_growth hp hc1 hc hev))
    (HC_of_growth hc1 hc hev)

end A402167.E2

namespace A402167.E2
theorem periodic_of_growth (hS : Sarkozy) (m : ℕ → ℕ∞) (p : ℕ → ℕ) (hp : StrictMono p)
    (hp0 : 1 ≤ p 0) (hpm : ∀ i, m (p i) ≠ 0) {c : ℝ} (hc1 : 1 ≤ c) (hc : c < 2)
    (hev : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ c) :
    ∃ D, 1 ≤ D ∧ ∃ x0, ∀ x ≥ x0, IHits m x ↔ IHits m (x + D) := by
  obtain ⟨D, H, hD, h⟩ := lemma3_of_growth hS p hp hp0 hc1 hc hev
  exact ⟨D, hD, lemma4 m p hp hpm D H hD h⟩
end A402167.E2
