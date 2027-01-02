module

public import A402167.E2.Basic

@[expose] public section

open Finset

namespace A402167.E2

theorem HAP_mono {d : ℕ} {k : ℤ} {m m' : ℕ} (h : m' ≤ m) : HAP d k m' ⊆ HAP d k m := by
  rintro x ⟨j, hj, rfl⟩; exact ⟨j, hj.trans h, rfl⟩

/-- Chaining progressions from disjoint blocks (cf. Łuczak–Schoen, Lemma 6). -/
theorem chain (U : ℕ → Finset ℕ) (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j)) (σ : ℕ → ℤ)
    (N d m : ℕ → ℕ) (k : ℕ → ℤ) (D0 J : ℕ)
    (hAP : ∀ i ≤ J, HAP (d i) (k i) (m i) ⊆ SQ (U i) σ) (hd1 : ∀ i ≤ J, 1 ≤ d i)
    (hm : ∀ i ≤ J, 4 * N i ≤ m i) (hdN : ∀ i < J, d (i + 1) ≤ N i) (hN : ∀ i < J, N i ≤ N (i + 1))
    (hd0 : d 0 ≤ D0) (hD0 : D0 ≤ N 0) :
    ∃ e, 1 ≤ e ∧ e ≤ D0 ∧ ∃ c : ℤ, HAP e c (N J) ⊆ SQ ((range (J + 1)).biUnion U) σ := by
  classical
  -- index of the minimal difference
  obtain ⟨s, hs, hmin⟩ : ∃ s ∈ range (J + 1), ∀ i ∈ range (J + 1), d s ≤ d i :=
    exists_min_image _ d ⟨0, by simp⟩
  have hsJ : s ≤ J := by simpa [Nat.lt_succ_iff] using hs
  have hNmono : ∀ i j, i ≤ j → j ≤ J → N i ≤ N j := by
    intro i j hij hj
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih => exact (ih (by omega)).trans (hN j (by omega))
  have hds0 : d s ≤ D0 := (hmin 0 (by simp)).trans hd0
  -- induction along the blocks
  have step : ∀ t, s + t ≤ J → ∃ c : ℤ, ∃ M, N (s + t) ≤ M ∧
      HAP (d s) c M ⊆ SQ ((Icc s (s + t)).biUnion U) σ := by
    intro t
    induction t with
    | zero =>
      intro h
      refine ⟨k s, m s, by have := hm s hsJ; simp; omega, ?_⟩
      simpa using hAP s hsJ
    | succ t ih =>
      show s + t + 1 ≤ J → ∃ c : ℤ, ∃ M, N (s + t + 1) ≤ M ∧
        HAP (d s) c M ⊆ SQ ((Icc s (s + t + 1)).biUnion U) σ
      intro h
      obtain ⟨c, M, hM, hsub⟩ := ih (by omega)
      have he1 : d s ≤ d (s + t + 1) := hmin _ (by simp; omega)
      have he2 : d (s + t + 1) ≤ M := (hdN (s + t) (by omega)).trans hM
      have hN0 : D0 ≤ N (s + t + 1) := hD0.trans (hNmono 0 _ (by omega) (by omega))
      have h2 : d s ≤ N (s + t + 1) := hds0.trans hN0
      have hm2 : 2 * d s ≤ m (s + t + 1) := by
        have h1 := hm (s + t + 1) (by omega)
        omega
      obtain ⟨c', hc'⟩ := merge (hd1 s hsJ) he1 he2 hm2 hsub (hAP (s + t + 1) (by omega))
      refine ⟨c', M + m (s + t + 1) - 2 * d s, ?_, ?_⟩
      · have := hm (s + t + 1) (by omega); omega
      · intro z hz
        obtain ⟨x, hx, y, hy, rfl⟩ := hc' hz
        have hdisj : Disjoint ((Icc s (s + t)).biUnion U) (U (s + t + 1)) := by
          rw [disjoint_biUnion_left]; intro i hi; rw [mem_Icc] at hi; exact hU i _ (by omega)
        have := SQ_add hdisj σ hx hy
        refine SQ_mono ?_ σ this
        intro p hp
        rcases mem_union.1 hp with hp | hp
        · obtain ⟨i, hi, hpi⟩ := mem_biUnion.1 hp
          exact mem_biUnion.2 ⟨i, by rw [mem_Icc] at hi ⊢; omega, hpi⟩
        · exact mem_biUnion.2 ⟨s + t + 1, by rw [mem_Icc]; omega, hp⟩
  obtain ⟨c, M, hM, hsub⟩ := step (J - s) (by omega)
  refine ⟨d s, hd1 s hsJ, hds0, c, fun z hz => ?_⟩
  have h1 : J = s + (J - s) := by omega
  have := hsub (HAP_mono (by rw [← h1] at hM; exact hM) hz)
  refine SQ_mono ?_ σ this
  intro p hp
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.1 hp
  exact mem_biUnion.2 ⟨i, by simp at hi ⊢; omega, hpi⟩

end A402167.E2
