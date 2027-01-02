module

public import A402167.W.Sums
public import A402167.W.ZSub

@[expose] public section

open Finset

namespace A402167.W

/-- Residues mod `d` of the subset sums. -/
def Ares (d : ℕ) (R : Finset ℕ) : Finset (ZMod d) :=
  R.powerset.image (fun G => (((∑ x ∈ G, x : ℕ)) : ZMod d))

theorem mem_Ares {d : ℕ} {R : Finset ℕ} {z : ZMod d} :
    z ∈ Ares d R ↔ ∃ w ∈ S0 R, (w : ZMod d) = z := by
  constructor
  · intro h; obtain ⟨G, hG, rfl⟩ := mem_image.1 h; exact ⟨_, ⟨G, mem_powerset.1 hG, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨G, hG, rfl⟩, rfl⟩; exact mem_image.2 ⟨G, mem_powerset.2 hG, rfl⟩

theorem zero_mem_Ares (d : ℕ) (R : Finset ℕ) : (0 : ZMod d) ∈ Ares d R :=
  mem_Ares.2 ⟨0, zero_mem_S0 R, by simp⟩

theorem Ares_insert {d : ℕ} {R : Finset ℕ} {x : ℕ} (hx : x ∉ R) (z : ZMod d) (hz : z ∈ Ares d R) :
    z ∈ Ares d (insert x R) ∧ z + x ∈ Ares d (insert x R) := by
  classical
  obtain ⟨w, ⟨G, hG, rfl⟩, rfl⟩ := mem_Ares.1 hz
  refine ⟨mem_Ares.2 ⟨_, ⟨G, hG.trans (subset_insert _ _), rfl⟩, rfl⟩,
    mem_Ares.2 ⟨_, ⟨insert x G, insert_subset_insert _ hG, rfl⟩, ?_⟩⟩
  rw [sum_insert (fun h => hx (hG h))]; push_cast; ring

/-- **Reserve** (Section 2): either few elements whose subset sums cover all residues mod `d`, or
all but fewer than `d` elements share a factor `p ≥ 2`. -/
theorem reserve (d : ℕ) (hd : 1 ≤ d) (R0 : Finset ℕ) :
    ∃ Rv ⊆ R0, Rv.card < d ∧ ((∀ z : ZMod d, z ∈ Ares d Rv) ∨
      ∃ p, 2 ≤ p ∧ ∀ x ∈ R0 \ Rv, p ∣ x) := by
  classical
  haveI : NeZero d := ⟨by omega⟩
  have hcardle : ∀ R : Finset ℕ, (Ares d R).card ≤ d := fun R =>
    (card_le_univ _).trans (by simp [ZMod.card])
  -- greedy growth
  suffices H : ∀ k, ∀ Rv ⊆ R0, Rv.card + 1 ≤ (Ares d Rv).card → d - (Ares d Rv).card = k →
      ∃ Rv' ⊆ R0, Rv'.card + 1 ≤ (Ares d Rv').card ∧
        ∀ x ∈ R0 \ Rv', ∀ z ∈ Ares d Rv', z + x ∈ Ares d Rv' by
    obtain ⟨Rv, hRv, hc, hstab⟩ := H _ ∅ (empty_subset _) (by simp [Ares]) rfl
    refine ⟨Rv, hRv, by have := hcardle Rv; omega, ?_⟩
    by_cases hall : ∀ z : ZMod d, z ∈ Ares d Rv
    · exact Or.inl hall
    · right
      set T : Set (ZMod d) := {y | ∀ z ∈ Ares d Rv, z + y ∈ Ares d Rv}
      obtain ⟨p, hp1, hpd, hpT, hpmul⟩ := min_gen d hd T (by intro z hz; simpa using hz)
        (fun x hx y hy z hz => by rw [← add_assoc]; exact hy _ (hx z hz))
      refine ⟨p, ?_, fun x hx => ?_⟩
      · by_contra hp; push Not at hp
        have hp1' : p = 1 := by omega
        subst hp1'
        apply hall
        intro z
        have h1 : (1 : ZMod d) ∈ T := by simpa using hpmul 1
        have : ∀ k : ℕ, (k : ZMod d) ∈ Ares d Rv := by
          intro k
          induction k with
          | zero => simpa using zero_mem_Ares d Rv
          | succ k ih => simpa using h1 _ ih
        simpa using this z.val
      · have hxT : (x : ZMod d) ∈ T := fun z hz => hstab x hx z hz
        have h1 := hpT _ hxT
        rw [ZMod.val_natCast] at h1
        have hx' := Nat.mod_add_div x d
        have h2 : p ∣ d * (x / d) := Dvd.dvd.mul_right hpd _
        rw [← hx']; exact Nat.dvd_add h1 h2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro Rv hRv hc hk
    by_cases hex : ∃ x ∈ R0 \ Rv, ∃ z ∈ Ares d Rv, z + x ∉ Ares d Rv
    · obtain ⟨x, hx, z, hz, hzx⟩ := hex
      obtain ⟨hxR0, hxRv⟩ := mem_sdiff.1 hx
      have hsub : Ares d Rv ⊆ Ares d (insert x Rv) := fun y hy => (Ares_insert hxRv y hy).1
      have hnew : z + x ∈ Ares d (insert x Rv) := (Ares_insert hxRv z hz).2
      have hlt : (Ares d Rv).card < (Ares d (insert x Rv)).card :=
        card_lt_card ⟨hsub, fun h => hzx (h hnew)⟩
      have := hcardle (insert x Rv)
      exact ih (d - (Ares d (insert x Rv)).card) (by omega) (insert x Rv)
        (insert_subset hxR0 hRv) (by rw [card_insert_of_notMem hxRv]; omega) rfl
    · push Not at hex
      exact ⟨Rv, hRv, hc, hex⟩

end A402167.W
