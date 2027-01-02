module

public import A402167.E2.Main
public import A402167.E2.HBWeak

@[expose] public section

open Finset Filter Real

namespace A402167.E2

/-- **Main theorem from the weak AP theorem.** If for every `g > 1/2` the weak AP theorem holds
with some `η > 0`, then every increasing sequence with complete initial diagrams has
`a n > n ^ β` for infinitely many `n`, for every `β < 2`. -/
theorem exponent_two_of_weak (hW : ∀ g : ℝ, 1 / 2 < g → ∃ η : ℝ, 0 < η ∧ η < 1 ∧ WeakAP g η)
    {a : ℕ → ℕ} (hmono : StrictMono a) (hcomp : ∀ n, Complete ((range (n + 1)).image a))
    (β₀ : ℝ) (hβ₀ : β₀ < 2) : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ β₀ < a n := by
  refine exponent_two_of_per (fun m p hp hp0 hpm c hc1 hc2 hgrow => ?_) hmono hcomp β₀ hβ₀
  have hc0 : 0 < c := by linarith
  have h12 : (1 : ℝ) / 2 < 1 / c := by rw [div_lt_div_iff₀ (by norm_num) hc0]; linarith
  obtain ⟨η, hη, hη1, hWg⟩ := hW ((1 / 2 + 1 / c) / 2) (by linarith)
  have HB := HB_weak hWg (by linarith) hη hη1 p hp hp0 hc1 (by linarith) hgrow
  obtain ⟨D, H, hD, h⟩ := lemma3 p hp hp0 HB (HC_of_growth hc1 hc2 hgrow)
  exact ⟨D, hD, lemma4 m p hp hpm D H hD h⟩

/-- Sárközy's theorem implies the weak AP theorem (consistency check of the hypothesis). -/
theorem weak_of_sarkozy (hS : Sarkozy) {g : ℝ} (hg : 1 / 2 < g) (hg1 : g < 1) :
    WeakAP g ((1 - g) / 2) := by
  have h1 := ev_nat (ev_sqrt_log hg 200)
  have h2 := ev_nat (ev_pow_lt (show 1 - g < 1 - (1 - g) / 2 by linarith) 10000)
  have h3 := ev_nat (ev_pow_lt (show (1 : ℝ) < 2 * g by linarith) (5 * 70000))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (h1.and (h2.and (h3.and (eventually_ge_atTop 2500))))
  refine ⟨N₀, fun N hN E hE hEc => ?_⟩
  obtain ⟨hb, hd, hm, h2500⟩ := hN₀ N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hgpos : 0 < (N : ℝ) ^ g := rpow_pos_of_pos hNpos g
  have hEpos : (0 : ℝ) < E.card := lt_of_lt_of_le hgpos hEc
  obtain ⟨d, k, m, hd1, hdb, -, hmb, hAP⟩ := hS N E h2500 hE (lt_of_lt_of_le hb hEc)
  refine ⟨d, k, hd1, ?_, fun j hj => hAP j ?_⟩
  · refine hdb.trans ?_
    rw [div_le_iff₀ hEpos]
    have e : (N : ℝ) = (N : ℝ) ^ (1 - g) * (N : ℝ) ^ g := by rw [← rpow_add hNpos]; simp
    have hp1 : 0 ≤ (N : ℝ) ^ (1 - g) := (rpow_pos_of_pos hNpos _).le
    have hp2 : 0 ≤ (N : ℝ) ^ (1 - (1 - g) / 2) := (rpow_pos_of_pos hNpos _).le
    calc 10000 * (N : ℝ) = 10000 * (N : ℝ) ^ (1 - g) * (N : ℝ) ^ g := by rw [mul_assoc, ← e]
      _ ≤ (N : ℝ) ^ (1 - (1 - g) / 2) * E.card := by
        apply mul_le_mul hd.le hEc hgpos.le hp2
  · have h4 : 5 * 70000 * (N : ℝ) < (N : ℝ) ^ (2 * g) := by simpa using hm
    have h5 : (N : ℝ) ^ (2 * g) ≤ (E.card : ℝ) ^ 2 := by
      rw [mul_comm, rpow_mul hNpos.le, rpow_two]; exact pow_le_pow_left₀ hgpos.le hEc 2
    have key : ∀ e n : ℝ, 5 * 70000 * n < n ^ (2 * g) → n ^ (2 * g) ≤ e ^ 2 →
        e ^ 2 / 70000 - n ≤ m → 4 * n ≤ (m : ℝ) := by
      intro e n a1 a2 a3
      have : 5 * n ≤ e ^ 2 / 70000 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have h7 : ((4 * N : ℕ) : ℝ) ≤ m := by push_cast; exact key _ _ h4 h5 hmb
    have : 4 * N ≤ m := by exact_mod_cast h7
    omega

end A402167.E2
