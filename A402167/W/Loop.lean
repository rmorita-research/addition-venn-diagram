module

public import A402167.W.Core

@[expose] public section

open Finset

namespace A402167.W

theorem S0_scale {F : Finset ℕ} {p x : ℕ} (hp : 1 ≤ p) (hF : ∀ y ∈ F, p ∣ y) (E : Finset ℕ)
    (hFE : ∀ y ∈ F, y ∈ E) (hx : x ∈ S0 (F.image (· / p))) : x * p ∈ S0 E := by
  classical
  obtain ⟨G, hG, rfl⟩ := hx
  refine ⟨G.image (· * p), ?_, ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 (hG hy)
    rw [Nat.div_mul_cancel (hF w hw)]; exact hFE w hw
  · rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_right hp h), sum_mul]

theorem loop (N H m : ℕ) (hN1 : 1 ≤ N) (hHN : 2 * N ≤ 2 ^ H) (hm4 : 4 ≤ m) (hmN : m ≤ N)
    (h1 : 12 * H * (2 * N / (m / 2)) ≤ m / 2 / 2)
    (h2 : 384 * H * N ≤ m * (m / 2))
    (h3 : 16 * (H * H) * ((2 * N / (m / 2)) * (2 * N / (m / 2)) + 44 * N) ≤ m * m)
    (h4 : 16 * N ≤ m * m) :
    ∀ L, ∀ X (E : Finset ℕ), X < 2 ^ L → X ≤ N → (∀ x ∈ E, 1 ≤ x ∧ x ≤ X) →
      (H + 3 + 2 * L) * m ≤ E.card →
      ∃ e k, 1 ≤ e ∧ e * (m / 2) ≤ 2 * X ∧ 1 ≤ k ∧ ∀ j ≤ 4 * N, (k + j) * e ∈ S0 E := by
  classical
  intro L
  induction L with
  | zero =>
    intro X E hX _ hE hc
    have : E = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro x hx; have := hE x hx; simp at hX; omega
    rw [this] at hc; simp at hc; nlinarith
  | succ L ih =>
    intro X E hX hXN hE hc
    rcases core_step N X H m E hE hXN hN1 hHN hm4 hmN h1 h2 h3 h4 (by nlinarith) with
      hs | ⟨p, hp, E', hE'sub, hE'c, hpdiv⟩
    · exact hs
    set E'' := E'.image (· / p)
    have hinj : Set.InjOn (· / p) (E' : Set ℕ) := by
      intro x hx y hy h
      simp only at h
      rw [← Nat.div_mul_cancel (hpdiv x hx), ← Nat.div_mul_cancel (hpdiv y hy), h]
    have hc'' : E''.card = E'.card := card_image_of_injOn hinj
    have hX' : X / p < 2 ^ L := by
      have : X / p ≤ X / 2 := Nat.div_le_div_left hp (by norm_num)
      rw [pow_succ] at hX; omega
    obtain ⟨e, k, he, hek, hk, hAP⟩ := ih (X / p) E'' hX' ((Nat.div_le_self _ _).trans hXN)
      (fun y hy => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
        have h1x := hE x (hE'sub hx)
        refine ⟨?_, Nat.div_le_div_right h1x.2⟩
        have := Nat.le_of_dvd (by omega) (hpdiv x hx)
        exact (Nat.one_le_div_iff (by omega)).2 this)
      (by rw [hc'']; have : (H + 3 + 2 * (L + 1)) * m = (H + 3 + 2 * L) * m + 2 * m := by ring
          omega)
    refine ⟨e * p, k, Nat.one_le_iff_ne_zero.2 (by positivity), ?_, hk, fun j hj => ?_⟩
    · have : e * (m / 2) * p ≤ 2 * (X / p) * p := Nat.mul_le_mul_right _ hek
      have h2 : X / p * p ≤ X := Nat.div_mul_le_self _ _
      calc e * p * (m / 2) = e * (m / 2) * p := by ring
        _ ≤ 2 * (X / p) * p := this
        _ ≤ 2 * X := by nlinarith
    · have := S0_scale (show 1 ≤ p by omega) hpdiv E (fun y hy => hE'sub hy) (hAP j hj)
      rwa [show (k + j) * e * p = (k + j) * (e * p) by ring] at this

/-- **Finite form of W(g)**. -/
theorem W_finite (N H m : ℕ) (E : Finset ℕ) (hE : ∀ x ∈ E, 1 ≤ x ∧ x ≤ N)
    (hN1 : 1 ≤ N) (hHN : 2 * N ≤ 2 ^ H) (hm4 : 4 ≤ m) (hmN : m ≤ N)
    (h1 : 12 * H * (2 * N / (m / 2)) ≤ m / 2 / 2)
    (h2 : 384 * H * N ≤ m * (m / 2))
    (h3 : 16 * (H * H) * ((2 * N / (m / 2)) * (2 * N / (m / 2)) + 44 * N) ≤ m * m)
    (h4 : 16 * N ≤ m * m) (hc : (3 * H + 3) * m ≤ E.card) :
    ∃ e k, 1 ≤ e ∧ e * (m / 2) ≤ 2 * N ∧ 1 ≤ k ∧ ∀ j ≤ 4 * N, (k + j) * e ∈ S0 E :=
  loop N H m hN1 hHN hm4 hmN h1 h2 h3 h4 H N E (by omega) le_rfl hE
    (by have : H + 3 + 2 * H = 3 * H + 3 := by ring
        rw [this]; exact hc)

end A402167.W
