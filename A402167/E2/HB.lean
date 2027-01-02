module

public import A402167.E2.Lemma4
public import A402167.E2.Real
public import A402167.E2.Block

@[expose] public section

open Finset Filter Real

namespace A402167.E2

/-- Number of even-indexed parts `p (2j)` in `(lo, hi]`. -/
def cnt (p : ℕ → ℕ) (lo hi : ℕ) : ℕ :=
  ((range (hi + 1)).filter (fun j => lo < p (2 * j) ∧ p (2 * j) ≤ hi)).card

def blk (p : ℕ → ℕ) (lo hi : ℕ) : Finset ℕ :=
  ((range (hi + 1)).filter (fun j => lo < p (2 * j) ∧ p (2 * j) ≤ hi)).image (fun j => p (2 * j))

theorem blk_card {p : ℕ → ℕ} (hp : StrictMono p) (lo hi : ℕ) : (blk p lo hi).card = cnt p lo hi :=
  card_image_of_injective _ (fun a b h => by have := hp.injective h; omega)

/-- The block hypothesis of Lemma 3, from Sárközy's theorem and a density assumption. -/
theorem HB_of (hS : Sarkozy) (p : ℕ → ℕ) (hp : StrictMono p) {g : ℝ} (hg : 1 / 2 < g) (hg1 : g ≤ 1)
    (HD : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ g ≤ cnt p (Nat.sqrt N) N) :
    ∃ D0, 1 ≤ D0 ∧ ∀ L, ∃ U : Finset ℕ, (∀ u ∈ U, ∃ j, u = p (2 * j)) ∧
      ∀ σ : ℕ → ℤ, (∀ q, σ q = 1 ∨ σ q = -1) → ∃ d, 1 ≤ d ∧ d ≤ D0 ∧ ∃ k : ℤ, HAP d k L ⊆ SQ U σ := by
  classical
  have hb := ev_nat (ev_sqrt_log hg 400)
  have hc := ev_nat (ev_pow_lt (show 1 - g < 1 / 2 by linarith) 20001)
  have hd := ev_nat (ev_pow_lt (show (1 : ℝ) < 2 * g by linarith) (5 * 280000))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hb.and (hc.and (hd.and (HD.and (eventually_ge_atTop 2500)))))
  set N : ℕ → ℕ := fun i => N0 ^ (2 ^ i) with hNdef
  have hN0' : 2500 ≤ N0 := (hN0 N0 le_rfl).2.2.2.2
  have hNge : ∀ i, N0 ≤ N i := fun i => by
    simp only [hNdef]
    calc N0 = N0 ^ 1 := (pow_one _).symm
      _ ≤ N0 ^ (2 ^ i) := Nat.pow_le_pow_right (by omega) (Nat.one_le_two_pow)
  have hNsucc : ∀ i, N (i + 1) = N i * N i := fun i => by
    simp only [hNdef, pow_succ, pow_mul]; ring
  have hsqrt : ∀ i, Nat.sqrt (N (i + 1)) = N i := fun i => by rw [hNsucc]; exact Nat.sqrt_eq _
  have hNmono : ∀ i, N i ≤ N (i + 1) := fun i => by rw [hNsucc]; exact Nat.le_mul_of_pos_left _ (by have := hNge i; omega)
  set U : ℕ → Finset ℕ := fun i => blk p (Nat.sqrt (N i)) (N i)
  -- disjointness: block i lies in (sqrt (N i), N i]
  have hUmem : ∀ i, ∀ x ∈ U i, Nat.sqrt (N i) < x ∧ x ≤ N i := by
    intro i x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    exact (mem_filter.1 hj).2
  have hNlt : ∀ i j, i < j → N i ≤ Nat.sqrt (N j) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => rw [hsqrt]
    | succ j hij ih => rw [hsqrt]; exact ih.trans (Nat.sqrt_le_self _)
  have hUdisj : ∀ i j, i ≠ j → Disjoint (U i) (U j) := by
    intro i j hij
    rw [disjoint_left]; intro x hx hx'
    have h1 := hUmem i x hx; have h2 := hUmem j x hx'
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have := hNlt i j h; omega
    · have := hNlt j i h; omega
  -- per-block facts
  have hblock : ∀ i, ∀ σ : ℕ → ℤ, (∀ q, σ q = 1 ∨ σ q = -1) →
      ∃ d : ℕ, ∃ k : ℤ, ∃ m : ℕ, 1 ≤ d ∧ d ≤ Nat.sqrt (N i) ∧ 4 * N i ≤ m ∧
        HAP d k m ⊆ SQ (U i) σ := by
    intro i σ hσ
    obtain ⟨hbi, hci, hdi, hDi, h2500⟩ := hN0 (N i) (hNge i)
    have hcard : (N i : ℝ) ^ g ≤ (U i).card := by
      simp only [U]; rw [blk_card hp]; exact_mod_cast hDi
    have hNpos : (0 : ℝ) < N i := by have := hNge i; exact_mod_cast (show 0 < N i by omega)
    have hgpos : 0 < (N i : ℝ) ^ g := rpow_pos_of_pos hNpos g
    have hEpos : (0 : ℝ) < (U i).card := lt_of_lt_of_le hgpos hcard
    obtain ⟨d, k, m, hd1, hdb, hm, hAP⟩ := block_ap hS h2500
      (fun a ha => ⟨by have := (hUmem i a ha).1; omega, (hUmem i a ha).2⟩)
      (lt_of_lt_of_le hbi hcard) σ hσ
    refine ⟨d, k, m, hd1, ?_, ?_, hAP⟩
    · -- d ≤ 20000 N^(1-g) < sqrt N - 1
      have h1 : (d : ℝ) ≤ 20000 * (N i : ℝ) ^ (1 - g) := by
        refine hdb.trans ?_
        rw [div_le_iff₀ hEpos]
        have e : (N i : ℝ) = (N i : ℝ) ^ (1 - g) * (N i : ℝ) ^ g := by
          rw [← rpow_add hNpos]; simp
        have hpos1 : 0 ≤ (N i : ℝ) ^ (1 - g) := (rpow_pos_of_pos hNpos _).le
        calc 20000 * (N i : ℝ) = 20000 * ((N i : ℝ) ^ (1 - g) * (N i : ℝ) ^ g) := by rw [← e]
          _ ≤ 20000 * (N i : ℝ) ^ (1 - g) * (U i).card := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hcard (by positivity)
      have h2 : (1 : ℝ) ≤ (N i : ℝ) ^ (1 - g) :=
        one_le_rpow (by exact_mod_cast (show 1 ≤ N i by have := hNge i; omega)) (by linarith)
      have h3 : 20001 * (N i : ℝ) ^ (1 - g) < (N i : ℝ) ^ ((1 : ℝ) / 2) := hci
      have h4 : (N i : ℝ) ^ ((1 : ℝ) / 2) = Real.sqrt (N i) := (Real.sqrt_eq_rpow _).symm
      have h5 : Real.sqrt (N i) < Nat.sqrt (N i) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        have := Nat.lt_succ_sqrt (N i)
        exact_mod_cast (by nlinarith : N i < (Nat.sqrt (N i) + 1) ^ 2)
      have : (d : ℝ) < Nat.sqrt (N i) + 1 - 1 := by linarith
      have : (d : ℝ) < Nat.sqrt (N i) := by linarith
      exact_mod_cast this.le
    · -- m ≥ card^2/280000 - N ≥ 4N
      have h1 : 5 * 280000 * (N i : ℝ) ^ (1 : ℝ) < (N i : ℝ) ^ (2 * g) := hdi
      rw [rpow_one] at h1
      have h2 : (N i : ℝ) ^ (2 * g) ≤ ((U i).card : ℝ) ^ 2 := by
        rw [mul_comm, rpow_mul hNpos.le, rpow_two]
        exact pow_le_pow_left₀ hgpos.le hcard 2
      have key : ∀ c n : ℝ, 5 * 280000 * n < n ^ (2 * g) → n ^ (2 * g) ≤ c ^ 2 →
          c ^ 2 / 280000 - n ≤ m → 4 * n ≤ (m : ℝ) := by
        intro c n a1 a2 a3
        have h3 : 5 * n ≤ c ^ 2 / 280000 := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        linarith
      have h4 : ((4 * N i : ℕ) : ℝ) ≤ m := by push_cast; exact key _ _ h1 h2 hm
      exact_mod_cast h4
  refine ⟨N0, by omega, fun L => ?_⟩
  -- enough blocks
  set J := L
  have hJ : L ≤ N J := by
    have : L < 2 ^ L := Nat.lt_two_pow_self
    have h2 : 2 ^ L ≤ N0 ^ (2 ^ L) := by
      calc 2 ^ L ≤ 2 ^ (2 ^ L) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
        _ ≤ N0 ^ (2 ^ L) := Nat.pow_le_pow_left (by omega) _
    simp only [J, hNdef]; omega
  refine ⟨(range (J + 1)).biUnion U, fun u hu => ?_, fun σ hσ => ?_⟩
  · obtain ⟨i, -, hi⟩ := mem_biUnion.1 hu
    obtain ⟨j, -, rfl⟩ := mem_image.1 hi
    exact ⟨j, rfl⟩
  · choose d k m hd1 hdN hm hAP using fun i => hblock i σ hσ
    obtain ⟨e, he1, heD, c, hc'⟩ := chain U hUdisj σ N d m k N0 J (fun i _ => hAP i)
      (fun i _ => hd1 i) (fun i _ => hm i) (fun i _ => by rw [← hsqrt]; exact hdN (i + 1))
      (fun i _ => hNmono i) ((hdN 0).trans (Nat.sqrt_le_self _) |>.trans (by simp [hNdef]))
      (hNge 0)
    exact ⟨e, he1, heD, c, (HAP_mono hJ).trans hc'⟩

end A402167.E2
