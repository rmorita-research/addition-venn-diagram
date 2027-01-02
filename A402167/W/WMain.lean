module

public import A402167.W.Loop
public import A402167.W.Conds
public import A402167.E2.MainWeak

@[expose] public section

open Finset Filter Real

namespace A402167.W

theorem natlog_le (N : ℕ) (hN : 1 ≤ N) : (Nat.log 2 N : ℝ) ≤ 2 * Real.log N := by
  have h := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have h' : ((2 : ℝ)) ^ (Nat.log 2 N) ≤ (N : ℝ) := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  rw [Real.log_pow] at hl
  have h2 := Real.log_two_gt_d9
  have hN0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hk : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
  nlinarith

theorem H_le {δ : ℝ} (hδ : 0 < δ) (N : ℕ) (hN : 1 ≤ N) :
    ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ (2 / δ + 2) * (N : ℝ) ^ δ := by
  have h1 := natlog_le N hN
  have h2 : Real.log N ≤ (N : ℝ) ^ δ / δ := Real.log_le_rpow_div (Nat.cast_nonneg _) hδ
  have h3 : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hN) hδ.le
  push_cast
  have : 2 * ((N : ℝ) ^ δ / δ) = 2 / δ * (N : ℝ) ^ δ := by ring
  nlinarith

theorem weakAP_lt (g : ℝ) (hg : 1 / 2 < g) (hg1 : g < 1) : A402167.E2.WeakAP g (g / 2) := by
  set δ := (2 * g - 1) / 20 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set C0 := 2 / δ + 2 with hC0
  have hC0pos : 0 < C0 := by positivity
  have ev1 := A402167.E2.ev_nat (A402167.E2.ev_pow_lt (show g / 2 < g - δ by rw [hδ]; linarith)
    (48 * C0))
  have ev2 := A402167.E2.ev_nat (A402167.E2.ev_pow_lt
    (show 1 + 3 * δ < 2 * g - 2 * δ by rw [hδ]; linarith) (576000 * C0 ^ 5))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (ev1.and (ev2.and (eventually_ge_atTop (2 : ℕ))))
  refine ⟨N₀, fun N hN E hE hEc => ?_⟩
  obtain ⟨e1, e2, hN2⟩ := hN₀ N hN
  set x : ℝ := (N : ℝ) with hx
  have hx1 : (1 : ℝ) ≤ x := by rw [hx]; exact_mod_cast (show 1 ≤ N by omega)
  have hx0 : (0 : ℝ) < x := by linarith
  set M := E.card with hM
  set H := Nat.log 2 N + 2 with hH
  set m := M / (3 * H + 3) with hm
  set q := m / 2 with hq
  have hH1 : 1 ≤ H := by omega
  have hHN : 2 * N ≤ 2 ^ H := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) N
    rw [hH, pow_succ, pow_succ]; rw [pow_succ] at this; omega
  have hMN : M ≤ N := by
    have : E ⊆ Icc 1 N := fun a ha => mem_Icc.2 (hE a ha)
    simpa using card_le_card this
  -- real lower bound for q
  have hHr : (H : ℝ) ≤ C0 * x ^ δ := H_le hδ0 N (by omega)
  have hxd1 : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow hx1 hδ0.le
  have hxg2 : (1 : ℝ) ≤ x ^ (g / 2) := Real.one_le_rpow hx1 (by linarith)
  set Y := x ^ (g - δ) / (12 * C0) with hY
  have hqY : Y - 2 ≤ (q : ℝ) := by
    have hm1 : (M : ℝ) / (3 * H + 3) - 1 ≤ m := by
      have h := Nat.lt_div_mul_add (a := M) (show 0 < 3 * H + 3 by omega)
      have hpos : (0 : ℝ) < 3 * H + 3 := by positivity
      rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
      have : (M : ℝ) < (m : ℝ) * (3 * H + 3) + (3 * H + 3) := by
        rw [hm]; exact_mod_cast (by nlinarith [h] : M < M / (3 * H + 3) * (3 * H + 3) + (3 * H + 3))
      linarith
    have hq1 : (m : ℝ) / 2 - 1 ≤ q := by
      have : m < 2 * q + 2 := by omega
      have : (m : ℝ) < 2 * q + 2 := by exact_mod_cast this
      linarith
    have hMg : x ^ g ≤ (M : ℝ) := hEc
    have hC2 : (2 : ℝ) ≤ C0 := by
      have : 0 < 2 / δ := by positivity
      rw [hC0]; linarith
    have hCx : (2 : ℝ) ≤ C0 * x ^ δ := by nlinarith
    have hH' : (3 * (H : ℝ) + 3) ≤ 6 * C0 * x ^ δ := by nlinarith
    have hdiv : Y ≤ (M : ℝ) / (3 * H + 3) / 2 := by
      rw [hY, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have e : x ^ g = x ^ (g - δ) * x ^ δ := by rw [← Real.rpow_add hx0]; ring_nf
      have hp : 0 ≤ x ^ (g - δ) := (Real.rpow_pos_of_pos hx0 _).le
      calc x ^ (g - δ) * ((3 * H + 3) * 2) ≤ x ^ (g - δ) * (12 * C0 * x ^ δ) := by
            apply mul_le_mul_of_nonneg_left _ hp; nlinarith
        _ = x ^ g * (12 * C0) := by rw [e]; ring
        _ ≤ M * (12 * C0) := by apply mul_le_mul_of_nonneg_right hMg; positivity
    linarith
  have hY4 : 4 * x ^ (g / 2) < Y := by
    rw [hY, lt_div_iff₀ (by positivity)]; linarith
  have hq2x : 2 * x ^ (g / 2) ≤ (q : ℝ) := by linarith
  have hq2 : 2 ≤ q := by
    have : (2 : ℝ) ≤ q := by linarith
    exact_mod_cast this
  have hqY2 : Y / 2 ≤ (q : ℝ) := by linarith
  have hqq : 1000 * (H * H * H) * N ≤ q * q := by
    have hpos : 0 < x ^ (2 * g - 2 * δ) := Real.rpow_pos_of_pos hx0 _
    have hYsq : Y * Y = x ^ (2 * g - 2 * δ) / (144 * C0 ^ 2) := by
      rw [hY, div_mul_div_comm, ← Real.rpow_add hx0]; ring_nf
    have hH3 : (H : ℝ) * H * H ≤ C0 ^ 3 * x ^ (3 * δ) := by
      have : x ^ (3 * δ) = x ^ δ * x ^ δ * x ^ δ := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
      rw [this]
      have h0 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
      have := mul_le_mul hHr hHr h0 (by positivity)
      have := mul_le_mul this hHr h0 (by positivity)
      nlinarith
    have hx3 : x * x ^ (3 * δ) = x ^ (1 + 3 * δ) := by
      rw [Real.rpow_add hx0, Real.rpow_one]
    have key : (1000 : ℝ) * (H * H * H) * x ≤ (q : ℝ) * q := by
      have hY0 : 0 ≤ Y / 2 := by positivity
      have hqq' : Y / 2 * (Y / 2) ≤ (q : ℝ) * q := mul_le_mul hqY2 hqY2 hY0 (by positivity)
      have : (1000 : ℝ) * (H * H * H) * x ≤ 1000 * C0 ^ 3 * x ^ (1 + 3 * δ) := by
        rw [← hx3]; nlinarith
      have h2' : 1000 * C0 ^ 3 * x ^ (1 + 3 * δ) ≤ Y / 2 * (Y / 2) := by
        have : Y / 2 * (Y / 2) = x ^ (2 * g - 2 * δ) / (576 * C0 ^ 2) := by
          rw [show Y / 2 * (Y / 2) = Y * Y / 4 by ring, hYsq]; ring
        rw [this, le_div_iff₀ (by positivity)]
        have : 1000 * C0 ^ 3 * x ^ (1 + 3 * δ) * (576 * C0 ^ 2) =
          576000 * C0 ^ 5 * x ^ (1 + 3 * δ) := by ring
        rw [this]; exact e2.le
      linarith
    have key' : ((1000 * (H * H * H) * N : ℕ) : ℝ) ≤ ((q * q : ℕ) : ℝ) := by
      push_cast; exact key
    exact_mod_cast key'
  obtain ⟨hm4, h1, h2, h3, h4⟩ := conds N H m (by omega) hH1 hq2 hqq
  obtain ⟨e, k, he, hek, hk, hAP⟩ := W_finite N H m E hE (by omega) hHN hm4
    ((Nat.div_le_self _ _).trans hMN) h1 h2 h3 h4 (Nat.div_mul_le_self M _ |>.trans' (by
      rw [mul_comm]))
  refine ⟨e, k, he, ?_, fun j hj => ?_⟩
  · -- e ≤ N^(1 - g/2)
    have hek' : (e : ℝ) * q ≤ 2 * x := by
      have : ((e * q : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hek
      push_cast at this; exact this
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have : (e : ℝ) * (2 * x ^ (g / 2)) ≤ 2 * x := le_trans (mul_le_mul_of_nonneg_left hq2x he0) hek'
    have e3 : x = x ^ (1 - g / 2) * x ^ (g / 2) := by rw [← Real.rpow_add hx0]; ring_nf; simp
    have hpos : 0 < x ^ (g / 2) := Real.rpow_pos_of_pos hx0 _
    nlinarith
  · obtain ⟨G, hG, hGs⟩ := hAP j hj
    refine ⟨G, hG, ?_, hGs⟩
    rw [← ne_empty_iff_nonempty]; intro h; rw [h, sum_empty] at hGs
    have : 1 ≤ (k + j) * e := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega

/-- **W(g) for every g > 1/2**, proved (ChatGPT's elementary argument). -/
theorem weakAP_all (g : ℝ) (hg : 1 / 2 < g) : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ A402167.E2.WeakAP g η := by
  by_cases hg1 : g < 1
  · exact ⟨g / 2, by linarith, by linarith, weakAP_lt g hg hg1⟩
  · push Not at hg1
    refine ⟨(3 / 4) / 2, by norm_num, by norm_num, ?_⟩
    obtain ⟨N₀, hN₀⟩ := weakAP_lt (3 / 4) (by norm_num) (by norm_num)
    refine ⟨max N₀ 1, fun N hN E hE hEc => hN₀ N (le_of_max_le_left hN) E hE ?_⟩
    refine le_trans ?_ hEc
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (le_of_max_le_right hN))
      (by norm_num; linarith)

end A402167.W
