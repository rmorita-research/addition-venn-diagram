module

public import Mathlib

@[expose] public section

open Filter Real

namespace A402167.E2

/-- `a * x^s < x^t` eventually, for `s < t`. -/
theorem ev_pow_lt {s t : ℝ} (hst : s < t) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, a * x ^ s < x ^ t := by
  have h := tendsto_rpow_atTop (sub_pos.2 hst)
  filter_upwards [h.eventually_gt_atTop a, eventually_gt_atTop 0] with x hx hx0
  have e : x ^ t = x ^ (t - s) * x ^ s := by rw [← rpow_add hx0]; ring_nf
  rw [e]
  have : 0 < x ^ s := rpow_pos_of_pos hx0 s
  nlinarith

/-- `log x ≤ x ^ ε / ε`. -/
theorem log_le_pow {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) : log x ≤ x ^ ε / ε :=
  Real.log_le_rpow_div hx hε

/-- `a * sqrt (x log x) < x ^ g` eventually, for `g > 1/2`. -/
theorem ev_sqrt_log {g : ℝ} (hg : 1 / 2 < g) (a : ℝ) :
    ∀ᶠ x : ℝ in atTop, a * Real.sqrt (x * Real.log x) < x ^ g := by
  set ε := g - 1 / 2 with hε
  have hε0 : 0 < ε := by linarith
  -- sqrt (x log x) ≤ sqrt (x * x^ε / ε) = x^(1/2+ε/2) / sqrt ε
  have h1 := ev_pow_lt (show 1 / 2 + ε / 2 < g by linarith) (|a| / Real.sqrt ε + 1)
  filter_upwards [h1, eventually_gt_atTop 1] with x hx hx1
  have hx0 : 0 < x := by linarith
  have hlog : Real.log x ≤ x ^ ε / ε := log_le_pow hx0.le hε0
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1.le
  have hs : Real.sqrt (x * Real.log x) ≤ x ^ (1 / 2 + ε / 2) / Real.sqrt ε := by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hε0), ← Real.sqrt_mul (by positivity)]
    have e : x ^ (1 / 2 + ε / 2) = Real.sqrt (x * x ^ ε) := by
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hx0.le (by positivity), ← rpow_mul hx0.le,
        ← rpow_add hx0]; ring_nf
    rw [e]
    apply Real.sqrt_le_sqrt
    have : Real.log x * ε ≤ x ^ ε := by rwa [le_div_iff₀ hε0] at hlog
    nlinarith
  have hpos : 0 < x ^ (1 / 2 + ε / 2) := rpow_pos_of_pos hx0 _
  calc a * Real.sqrt (x * Real.log x) ≤ |a| * Real.sqrt (x * Real.log x) :=
        mul_le_mul_of_nonneg_right (le_abs_self a) (Real.sqrt_nonneg _)
    _ ≤ |a| * (x ^ (1 / 2 + ε / 2) / Real.sqrt ε) := mul_le_mul_of_nonneg_left hs (abs_nonneg a)
    _ ≤ (|a| / Real.sqrt ε + 1) * x ^ (1 / 2 + ε / 2) := by
        rw [mul_div_assoc']
        have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε0
        rw [div_le_iff₀ hsq]
        have : (|a| / Real.sqrt ε + 1) * x ^ (1 / 2 + ε / 2) * Real.sqrt ε =
            |a| * x ^ (1 / 2 + ε / 2) + Real.sqrt ε * x ^ (1 / 2 + ε / 2) := by
          field_simp
        rw [this]; nlinarith
    _ < x ^ g := hx

/-- Transfer along `ℕ → ℝ`. -/
theorem ev_nat {P : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, P x) : ∀ᶠ n : ℕ in atTop, P n :=
  tendsto_natCast_atTop_atTop.eventually h

end A402167.E2
