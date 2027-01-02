module

public import Mathlib

@[expose] public section

namespace A402167.W

/-- An additively closed subset of `ZMod d` containing `0` consists of the multiples of its least
positive element `e`, and `e ∣ d`. -/
theorem min_gen (d : ℕ) (hd : 1 ≤ d) (T : Set (ZMod d)) (h0 : (0 : ZMod d) ∈ T)
    (hadd : ∀ x ∈ T, ∀ y ∈ T, x + y ∈ T) :
    ∃ e, 1 ≤ e ∧ e ∣ d ∧ (∀ x ∈ T, e ∣ x.val) ∧ (∀ k : ℕ, ((k * e : ℕ) : ZMod d) ∈ T) := by
  classical
  haveI : NeZero d := ⟨by omega⟩
  have hex : ∃ k : ℕ, 1 ≤ k ∧ (k : ZMod d) ∈ T := ⟨d, hd, by simpa using h0⟩
  set e := Nat.find hex with he
  obtain ⟨he1, heT⟩ := Nat.find_spec hex
  have hmin : ∀ r, 1 ≤ r → r < e → (r : ZMod d) ∉ T := fun r hr hre hrT =>
    Nat.find_min hex hre ⟨hr, hrT⟩
  have hmul : ∀ k : ℕ, ((k * e : ℕ) : ZMod d) ∈ T := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      have := hadd _ ih _ heT
      rwa [show (k + 1) * e = k * e + e by ring, Nat.cast_add]
  -- reduction: if `(n : ZMod d) ∈ T` then `e ∣ n`
  have hred : ∀ n : ℕ, (n : ZMod d) ∈ T → e ∣ n := by
    intro n hn
    set q := n / e; set r := n % e
    have hnr : n = q * e + r := by rw [mul_comm]; exact (Nat.div_add_mod n e).symm
    have hr : r < e := Nat.mod_lt _ (by omega)
    have hcast : (r : ZMod d) = (n : ZMod d) + (((d - 1) * q * e : ℕ) : ZMod d) := by
      have e1 : n + (d - 1) * q * e = r + d * (q * e) := by
        rw [hnr]
        have : (d - 1) * q * e + q * e = d * (q * e) := by
          rw [show (d - 1) * q * e + q * e = ((d - 1) + 1) * (q * e) by ring]
          rw [Nat.sub_add_cancel hd]
        omega
      rw [← Nat.cast_add, e1, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    by_contra hdvd
    have hr1 : 1 ≤ r := by
      by_contra h; push Not at h
      exact hdvd (Nat.dvd_of_mod_eq_zero (by simp only [r] at h; omega))
    have hT : (n : ZMod d) + (((d - 1) * q * e : ℕ) : ZMod d) ∈ T :=
      hadd _ hn _ (by simpa [mul_assoc] using hmul ((d - 1) * q))
    rw [← hcast] at hT
    exact hmin r hr1 hr hT
  refine ⟨e, he1, hred d (by simpa using h0), fun x hx => hred x.val (by simpa using hx), hmul⟩

end A402167.W
