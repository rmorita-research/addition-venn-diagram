module

public import Mathlib

@[expose] public section

namespace A402167.W

/-- The five numeric conditions follow from `q ≥ 2` and `q² ≥ 1000 H³ N`, `q = m/2`. -/
theorem conds (N H m : ℕ) (hN : 1 ≤ N) (hH : 1 ≤ H) (hq : 2 ≤ m / 2)
    (hqq : 1000 * (H * H * H) * N ≤ (m / 2) * (m / 2)) :
    4 ≤ m ∧ 12 * H * (2 * N / (m / 2)) ≤ m / 2 / 2 ∧ 384 * H * N ≤ m * (m / 2) ∧
      16 * (H * H) * ((2 * N / (m / 2)) * (2 * N / (m / 2)) + 44 * N) ≤ m * m ∧
      16 * N ≤ m * m := by
  set q := m / 2 with hqdef
  set D := 2 * N / q with hD
  have hm : 2 * q ≤ m := by omega
  have hDq : D * q ≤ 2 * N := Nat.div_mul_le_self _ _
  have hH3 : H ≤ H * H * H := by nlinarith
  have hHH : H * H ≤ H * H * H := by nlinarith
  have hq1 : 1000 * H * N ≤ q * q := le_trans (by nlinarith) hqq
  have hq2 : 1000 * (H * H) * N ≤ q * q := le_trans (by nlinarith) hqq
  have hmm : 4 * (q * q) ≤ m * m := by nlinarith
  refine ⟨by omega, ?_, ?_, ?_, by nlinarith⟩
  · -- 12 H D ≤ q / 2
    have a1 : 12 * H * D * q ≤ 24 * H * N := by
      calc 12 * H * D * q = 12 * H * (D * q) := by ring
        _ ≤ 12 * H * (2 * N) := Nat.mul_le_mul_left _ hDq
        _ = 24 * H * N := by ring
    have a2 : 24 * H * D * q + 2 * q ≤ q * q := by nlinarith
    have a3 : (24 * H * D + 2) * q ≤ q * q := by nlinarith
    have a4 : 24 * H * D + 2 ≤ q := Nat.le_of_mul_le_mul_right a3 (by omega)
    have : 24 * H * D = 2 * (12 * H * D) := by ring
    omega
  · nlinarith
  · have a1 : D * D * (q * q) ≤ 4 * (N * N) := by
      have := Nat.mul_le_mul hDq hDq
      calc D * D * (q * q) = D * q * (D * q) := by ring
        _ ≤ 2 * N * (2 * N) := this
        _ = 4 * (N * N) := by ring
    have a2 : 16 * (H * H) * (D * D) * (q * q) ≤ 2 * (q * q) * (q * q) := by
      have b1 : 16 * (H * H) * (D * D) * (q * q) ≤ 16 * (H * H) * (4 * (N * N)) := by
        calc 16 * (H * H) * (D * D) * (q * q) = 16 * (H * H) * (D * D * (q * q)) := by ring
          _ ≤ 16 * (H * H) * (4 * (N * N)) := Nat.mul_le_mul_left _ a1
      have b2 : 64 * (H * H) * (N * N) ≤ 2 * (q * q) * (q * q) := by
        have := Nat.mul_le_mul hq2 hq1
        nlinarith
      nlinarith
    have a3 : 16 * (H * H) * (D * D) ≤ 2 * (q * q) :=
      Nat.le_of_mul_le_mul_right a2 (by positivity)
    have a4 : 16 * (H * H) * (44 * N) ≤ 2 * (q * q) := by nlinarith
    nlinarith

end A402167.W
