module

public import A402167.Defs

@[expose] public section

/-!
# Growth of complete sequences: superlinear, and above `n ^ β` infinitely often for `β < φ`

The results hold for every increasing sequence all of whose finite prefixes are complete. For sum-free
sequences, a special case, both are theorems of Erdős (1962); see the README.
-/

open Finset
namespace A402167

/-- One-sided chain lemma. `p 0, …, p (q-1)` are the small parts, `val y` the target,
`e y ⊆ range q` the small parts used by `y`. If the translate of the subset-sum set through `val y`
contains no other target, then the targets are sparse. -/
theorem chain_count {ι : Type*} (Y : Finset ι) (val : ι → ℕ) (p : ℕ → ℕ)
    (q m : ℕ) (e : ι → Finset ℕ) (hp : ∀ i < q, 0 < p i)
    (hv : ∀ y ∈ Y, 0 < val y ∧ val y ≤ m) (he : ∀ y ∈ Y, e y ⊆ range q)
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ E ⊆ range q,
      val y' + ∑ i ∈ e y, p i = val y + ∑ i ∈ E, p i → y' = y) :
    ∑ y ∈ Y, (q - #(e y) + 1) ≤ m + ∑ i ∈ range q, p i := by
  classical
  let J : ι → Finset ℕ := fun y => insert q (range q \ e y)
  let w : (Σ _ : ι, ℕ) → ℕ := fun x => val x.1 + ∑ i ∈ Ico x.2 q \ e x.1, p i
  have hJ : ∀ y ∈ Y, #(J y) = q - #(e y) + 1 := by
    intro y hy
    rw [card_insert_of_notMem (by simp), card_sdiff_of_subset (he y hy), card_range]
  have key : ∀ y1 ∈ Y, ∀ y2 ∈ Y, ∀ j1 ∈ J y1, ∀ j2 ∈ J y2, j1 ≤ j2 →
      w ⟨y1, j1⟩ = w ⟨y2, j2⟩ → y1 = y2 ∧ j1 = j2 := by
    intro y1 h1 y2 h2 j1 hj1 j2 hj2 hle hw
    have hj1q : j1 ≤ q := by simp [J] at hj1; omega
    have hj2q : j2 ≤ q := by simp [J] at hj2; omega
    simp only [w] at hw
    have hy : y2 = y1 := by
      refine h y1 h1 y2 h2 ((e y1 ∩ range j1) ∪ (Ico j1 j2 ∪ (e y2 ∩ Ico j2 q))) ?_ ?_
      · intro i hi
        simp only [mem_union, mem_inter, mem_range, mem_Ico] at hi ⊢
        omega
      · rw [sum_union, sum_union]
        · have a1 : ∑ i ∈ e y1, p i = ∑ i ∈ e y1 ∩ range j1, p i + ∑ i ∈ e y1 ∩ Ico j1 q, p i := by
            rw [← sum_union]
            · congr 1; ext i
              have := @he y1 h1 i
              simp only [mem_union, mem_inter, mem_range, mem_Ico] at this ⊢
              constructor
              · intro hi; have := this hi; by_cases i < j1 <;> simp_all <;> omega
              · tauto
            · rw [disjoint_left]; intro i; simp only [mem_inter, mem_range, mem_Ico]; omega
          have a2 : ∀ y j, ∑ i ∈ Ico j q, p i
              = ∑ i ∈ e y ∩ Ico j q, p i + ∑ i ∈ Ico j q \ e y, p i := by
            intro y j
            rw [← sum_inter_add_sum_sdiff (Ico j q) (e y), inter_comm]
          have a3 : ∑ i ∈ Ico j1 q, p i = ∑ i ∈ Ico j1 j2, p i + ∑ i ∈ Ico j2 q, p i :=
            (sum_Ico_consecutive p hle hj2q).symm
          have b1 := a2 y1 j1
          have b2 := a2 y2 j2
          omega
        · rw [disjoint_left]; intro i; simp only [mem_inter, mem_Ico]; omega
        · rw [disjoint_left]; intro i; simp only [mem_union, mem_inter, mem_range, mem_Ico]; omega
    subst hy
    refine ⟨rfl, ?_⟩
    by_contra hne
    have hlt : j1 < j2 := by omega
    have hj1' : j1 ∉ e y2 ∧ j1 < q := by simp [J] at hj1; constructor <;> [skip; omega]; rcases hj1 with r | r <;> [omega; exact r.2]
    have : ∑ i ∈ Ico j2 q \ e y2, p i < ∑ i ∈ Ico j1 q \ e y2, p i := by
      refine sum_lt_sum_of_subset (i := j1) ?_ ?_ ?_ (hp j1 hj1'.2) (fun _ _ _ => Nat.zero_le _)
      · intro i; simp only [mem_sdiff, mem_Ico]; rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · simp only [mem_sdiff, mem_Ico]; exact ⟨by omega, hj1'.1⟩
      · simp only [mem_sdiff, mem_Ico]; omega
    omega
  calc ∑ y ∈ Y, (q - #(e y) + 1) = #(Y.sigma J) := by
        rw [card_sigma]; exact sum_congr rfl fun y hy => (hJ y hy).symm
    _ ≤ #(Icc 1 (m + ∑ i ∈ range q, p i)) := by
        refine card_le_card_of_injOn w ?_ ?_
        · rintro ⟨y, j⟩ hx
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hx
          have h1 := hv y hx.1
          have h2 : ∑ i ∈ Ico j q \ e y, p i ≤ ∑ i ∈ range q, p i :=
            sum_le_sum_of_subset (by intro i; simp only [mem_sdiff, mem_Ico, mem_range]; omega)
          simp only [w, coe_Icc, Set.mem_Icc]; omega
        · rintro ⟨y1, j1⟩ hx ⟨y2, j2⟩ hy hw
          simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at hx hy
          rcases le_total j1 j2 with hl | hl
          · obtain ⟨rfl, rfl⟩ := key y1 hx.1 y2 hy.1 j1 hx.2 j2 hy.2 hl hw; rfl
          · obtain ⟨rfl, rfl⟩ := key y2 hy.1 y1 hx.1 j2 hy.2 j1 hx.2 hl hw.symm; rfl
    _ = _ := by simp

/-- **Sparsity lemma.** If every `y ∈ Y ⊆ [1,m]` lies in a translate of the subset-sum set of
`p 0, …, p (q-1)` containing no other point of `Y`, then `|Y| (q+2) ≤ 2 (m + ∑ p)`. -/
theorem sparse (Y : Finset ℕ) (p : ℕ → ℕ) (q m : ℕ) (e : ℕ → Finset ℕ)
    (hp : ∀ i < q, 0 < p i) (hv : ∀ y ∈ Y, 0 < y ∧ y ≤ m) (he : ∀ y ∈ Y, e y ⊆ range q)
    (h : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ E ⊆ range q,
      y' + ∑ i ∈ e y, p i = y + ∑ i ∈ E, p i → y' = y) :
    #Y * (q + 2) ≤ 2 * (m + ∑ i ∈ range q, p i) := by
  have h1 := chain_count Y id p q m e hp hv he h
  have h2 := chain_count Y (fun y => m + 1 - y) p q m (fun y => range q \ e y) hp
    (fun y hy => by have := hv y hy; omega) (fun y _ => sdiff_subset)
    (fun y hy y' hy' E hE heq => by
      refine h y hy y' hy' (range q \ E) sdiff_subset ?_
      have a1 := sum_sdiff (f := p) (he y hy)
      have a2 := sum_sdiff (f := p) hE
      have := hv y hy; have := hv y' hy'
      omega)
  have h3 : ∑ y ∈ Y, (q - #(e y) + 1) + ∑ y ∈ Y, (q - #(range q \ e y) + 1) = #Y * (q + 2) := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    have := card_le_card (he y hy)
    rw [card_sdiff_of_subset (he y hy)]
    simp only [card_range] at *; omega
  omega
end A402167

namespace A402167

theorem le_map_exists {α β : Type*} (f : α → β) (s : Multiset α) (t : Multiset β)
    (h : t ≤ s.map f) : ∃ u ≤ s, u.map f = t := by
  induction s using Quotient.inductionOn with | _ l =>
  induction t using Quotient.inductionOn with | _ k =>
  obtain ⟨k', hk, hs⟩ := (Multiset.coe_le.1 h : k.Subperm (l.map f))
  obtain ⟨u, hu, rfl⟩ := List.sublist_map_iff.1 hs
  exact ⟨u, Multiset.coe_le.2 hu.subperm, Quotient.sound hk⟩

theorem exists_le_card {α : Type*} (s : Multiset α) (n : ℕ) (h : n ≤ s.card) :
    ∃ u ≤ s, u.card = n := by
  induction s using Quotient.inductionOn with | _ l =>
  exact ⟨(l.take n : List α), Multiset.coe_le.2 (List.take_sublist n l).subperm, by simpa using h⟩

/-- Replacing the small parts used by a sub-multiset by any other small parts. -/
theorem swap_parts (M T : Multiset ℕ) (p : ℕ → ℕ) (q : ℕ) (hP : (range q).val.map p ≤ M)
    (hT : T ≤ M) : ∃ e ⊆ range q, ∀ E ⊆ range q, ∃ T' ≤ M,
      T'.sum + ∑ i ∈ e, p i = T.sum + ∑ i ∈ E, p i := by
  set P := (range q).val.map p with hPd
  obtain ⟨u, hu, hu2⟩ := le_map_exists p (range q).val (T ∩ P) (hPd ▸ Multiset.inter_le_right)
  have hnd : u.Nodup := Multiset.nodup_of_le hu (range q).nodup
  refine ⟨⟨u, hnd⟩, fun i hi => Multiset.mem_of_le hu hi, fun E hE => ?_⟩
  refine ⟨T - P + E.val.map p, ?_, ?_⟩
  · have h1 : E.val.map p ≤ P := Multiset.map_le_map (val_le_iff.2 hE)
    calc _ ≤ T - P + P := by gcongr
      _ = T ∪ P := rfl
      _ ≤ M := Multiset.union_le hT hP
  · have h2 : T - P + T ∩ P = T := by
      rw [add_comm]; ext a; simp only [Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
    have h3 := congrArg Multiset.sum h2
    rw [Multiset.sum_add, ← hu2] at h3
    rw [Multiset.sum_add]
    have h4 : ∑ i ∈ (⟨u, hnd⟩ : Finset ℕ), p i = (u.map p).sum := rfl
    have h5 : ∑ i ∈ E, p i = (E.val.map p).sum := rfl
    omega

/-- Counting: some pattern on `D ⊆ [1,k]` needs more than `r` parts. -/
theorem needs_many {D : Finset ℕ} {k r : ℕ} (hc : (k + 1) ^ r < 2 ^ #D) :
    ∃ D' ⊆ D, ∀ M : Multiset ℕ, (∀ x ∈ M, x ≤ k) → Fills M D D' → r < M.card := by
  classical
  by_contra hcon
  push Not at hcon
  let F : (Fin r → Fin (k + 1)) → Finset ℕ := fun f =>
    D.filter (Hits (((List.ofFn fun i => (f i : ℕ)) : Multiset ℕ).filter (0 < ·)))
  have : D.powerset ⊆ univ.image F := by
    intro D' hD'
    obtain ⟨M, hk, hf, hr⟩ := hcon D' (mem_powerset.1 hD')
    obtain ⟨l, hl⟩ := Quotient.exists_rep (M + Multiset.replicate (r - M.card) 0)
    have hl' : (l : Multiset ℕ) = M + Multiset.replicate (r - M.card) 0 := hl
    have hlen : l.length = r := by
      have := congrArg Multiset.card hl'; simp at this; omega
    subst hlen
    refine mem_image.2 ⟨fun i => ⟨l.get i, ?_⟩, mem_univ _, ?_⟩
    · have : l.get i ∈ (l : Multiset ℕ) := l.get_mem i
      rw [hl', Multiset.mem_add, Multiset.mem_replicate] at this
      rcases this with h | h
      · exact Nat.lt_succ_of_le (hk _ h)
      · omega
    · have e : ((List.ofFn fun i => l.get i : List ℕ) : Multiset ℕ).filter (0 < ·) = M := by
        rw [List.ofFn_get, hl', Multiset.filter_add, Multiset.filter_eq_self.2 hf.1,
          Multiset.filter_eq_nil.2]
        · simp
        · intro a ha; have := (Multiset.mem_replicate.1 ha).2; omega
      simp only [F]
      rw [e]
      ext a
      rw [mem_filter]
      exact ⟨fun h => (hf.2 a h.1).1 h.2, fun h => ⟨mem_powerset.1 hD' h, (hf.2 a (mem_powerset.1 hD' h)).2 h⟩⟩
  have h1 := (card_le_card this).trans card_image_le
  simp only [card_powerset, card_univ, Fintype.card_fun, Fintype.card_fin] at h1
  omega

/-- Covering all of `D` needs more than `r` parts once `2^r < |D|`. -/
theorem needs_many' {D : Finset ℕ} {r : ℕ} (hc : 2 ^ r < #D) (M : Multiset ℕ) (h : Fills M D D) :
    r < M.card := by
  classical
  have : D ⊆ (M.powerset.map Multiset.sum).toFinset := fun a ha => by
    obtain ⟨T, hT, -, hs⟩ := (h.2 a ha).2 ha
    exact Multiset.mem_toFinset.2 (Multiset.mem_map.2 ⟨T, Multiset.mem_powerset.2 hT, hs⟩)
  have h1 := (card_le_card this).trans (Multiset.toFinset_card_le _)
  rw [Multiset.card_map, Multiset.card_powerset] at h1
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (hc.trans_le h1)

/-- A family of subsets of `B` all of whose shattered sets have at most `d` elements is small. -/
theorem family_bound {α : Type*} [DecidableEq α] (B : Finset α) (F : Finset (Finset α)) (d : ℕ)
    (hF : F ⊆ B.powerset) (hd : ∀ s, F.Shatters s → #s ≤ d) :
    3 ^ #B * #F ≤ 3 ^ d * 4 ^ #B := by
  calc 3 ^ #B * #F ≤ 3 ^ #B * #F.shatterer := by exact Nat.mul_le_mul_left _ F.card_le_card_shatterer
    _ = ∑ s ∈ F.shatterer, 3 ^ #B := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ B.powerset, 3 ^ d * (1 ^ #s * 3 ^ (#B - #s)) := by
        refine (sum_le_sum fun s hs => ?_).trans (sum_le_sum_of_subset ?_)
        · rw [one_pow, one_mul, ← pow_add]
          have := hd s (mem_shatterer.1 hs)
          exact Nat.pow_le_pow_right (by norm_num) (by omega)
        · intro s hs
          obtain ⟨t, ht, hst⟩ := (mem_shatterer.1 hs).exists_superset
          exact mem_powerset.2 (hst.trans (mem_powerset.1 (hF ht)))
    _ = _ := by rw [← mul_sum, sum_pow_mul_eq_add_pow]

/-- **Main inequality.** Let `A ⊆ [1,m]` be complete, and suppose some pattern `D'` on
`A ∩ [1,k]` can only be filled with more than `r` parts (see `needs_many`, `needs_many'`). Then `b = |A ∩ (k,m]|` satisfies
`3^b ≤ 2^b · k^(r+1) · 3^(2(m+(r+1)k)/(r+3))`. -/
theorem main_ineq {A : Finset ℕ} (hA : Complete A) (k m r : ℕ) (hm : ∀ a ∈ A, a ≤ m)
    (hr : ∃ D' ⊆ {a ∈ A | a ≤ k}, ∀ M : Multiset ℕ, (∀ x ∈ M, x ≤ k) →
      Fills M {a ∈ A | a ≤ k} D' → r < M.card) :
    3 ^ #{a ∈ A | k < a} ≤
      2 ^ #{a ∈ A | k < a} * k ^ (r + 1) * 3 ^ (2 * (m + (r + 1) * k) / (r + 3)) := by
  classical
  set D := {a ∈ A | a ≤ k} with hD
  set B := {a ∈ A | k < a} with hB
  set q := r + 1 with hq
  set d := 2 * (m + q * k) / (r + 3) with hdd
  obtain ⟨D', hD', hmany⟩ := hr
  let ext : (Fin q → ℕ) → ℕ → ℕ := fun f i => if h : i < q then f ⟨i, h⟩ else 0
  let types : Finset (Fin q → ℕ) := Fintype.piFinset fun _ => Icc 1 k
  -- for each pattern on `B` a multiset and `q` of its small parts
  have ex : ∀ X ∈ B.powerset, ∃ f ∈ types, ∃ M : Multiset ℕ,
      (range q).val.map (ext f) ≤ M ∧ Fills M A (D' ∪ X) := by
    intro X hX
    have hX := mem_powerset.1 hX
    obtain ⟨M, hM0, hM⟩ := hA (D' ∪ X) (union_subset (hD'.trans (filter_subset _ _)) (hX.trans (filter_subset _ _)))
    have hcard : r < (M.filter (· ≤ k)).card := by
      refine hmany _ (fun x hx => (Multiset.mem_filter.1 hx).2) ⟨fun x hx => hM0 x (Multiset.mem_filter.1 hx).1, ?_⟩
      intro a ha
      have ha' := mem_filter.1 ha
      have h1 : a ∈ D' ∪ X ↔ a ∈ D' := by
        rw [mem_union, or_iff_left]
        intro h; have := (mem_filter.1 (hX h)).2; omega
      rw [← h1, ← hM a ha'.1]
      constructor
      · rintro ⟨T, hT, h⟩; exact ⟨T, hT.trans (Multiset.filter_le _ _), h⟩
      · rintro ⟨T, hT, h0, hs⟩
        refine ⟨T, Multiset.le_filter.2 ⟨hT, fun x hx => ?_⟩, h0, hs⟩
        have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
        omega
    obtain ⟨P, hP, hPc⟩ := exists_le_card _ q hcard
    obtain ⟨l, rfl⟩ := Quotient.exists_rep P
    have hlen : l.length = q := hPc
    refine ⟨fun i => l.get (i.cast hlen.symm), ?_, M, ?_, hM0, hM⟩
    · refine Fintype.mem_piFinset.2 fun i => ?_
      have := Multiset.mem_filter.1 (Multiset.mem_of_le hP (l.get_mem (i.cast hlen.symm)))
      exact mem_Icc.2 ⟨hM0 _ this.1, this.2⟩
    · refine le_trans (le_of_eq ?_) (hP.trans (Multiset.filter_le _ _))
      change (((List.range q).map _ : List ℕ) : Multiset ℕ) = (l : Multiset ℕ)
      congr 1
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
      simp only [List.length_map, List.length_range] at h1
      simp [ext, h1]
  choose! f hf M hPM hfill using ex
  -- for a fixed type, shattered sets are sparse
  have fib : ∀ t ∈ types, 3 ^ #B * #{X ∈ B.powerset | f X = t} ≤ 3 ^ d * 4 ^ #B := by
    intro t ht
    refine family_bound B _ d (filter_subset _ _) fun Y hY => ?_
    have hYB : Y ⊆ B := by
      obtain ⟨X, hX, hs⟩ := hY.exists_superset
      exact hs.trans (mem_powerset.1 (mem_filter.1 hX).1)
    have htp : ∀ i < q, 0 < ext t i ∧ ext t i ≤ k := fun i hi => by
      simp only [ext, hi, dite_true]; exact mem_Icc.1 (Fintype.mem_piFinset.1 ht _)
    have ee : ∀ y ∈ Y, ∃ e ⊆ range q, ∀ y' ∈ Y, ∀ E ⊆ range q,
        y' + ∑ i ∈ e, ext t i = y + ∑ i ∈ E, ext t i → y' = y := by
      intro y hy
      obtain ⟨X, hX, hXy⟩ := hY.exists_inter_eq_singleton hy
      obtain ⟨hXB, rfl⟩ := mem_filter.1 hX
      have fl := hfill X hXB
      have hAof : ∀ z ∈ Y, z ∈ A ∧ k < z := fun z hz => mem_filter.1 (hYB hz)
      have hyX : y ∈ X := by
        have : y ∈ Y ∩ X := by rw [hXy]; simp
        exact (mem_inter.1 this).2
      obtain ⟨T, hT, -, hTs⟩ := (fl.2 y (hAof y hy).1).2 (mem_union_right _ hyX)
      obtain ⟨e, he, hE⟩ := swap_parts (M X) T _ q (hPM X hXB) hT
      refine ⟨e, he, fun y' hy' E hEq heq => ?_⟩
      obtain ⟨T', hT', hs⟩ := hE E hEq
      have hs' : T'.sum = y' := by omega
      have hk := (hAof y' hy').2
      have : y' ∈ D' ∪ X := (fl.2 y' (hAof y' hy').1).1
        ⟨T', hT', by rintro rfl; simp at hs'; omega, hs'⟩
      rcases mem_union.1 this with h | h
      · have := (mem_filter.1 (hD' h)).2; omega
      · have : y' ∈ Y ∩ X := mem_inter.2 ⟨hy', h⟩
        rw [hXy] at this; exact mem_singleton.1 this
    choose! e he1 he2 using ee
    have := sparse Y (ext t) q m e (fun i hi => (htp i hi).1)
      (fun y hy => by have := mem_filter.1 (hYB hy); exact ⟨by omega, hm y this.1⟩) he1 he2
    have hs : ∑ i ∈ range q, ext t i ≤ q * k := by
      simpa using sum_le_card_nsmul (range q) (ext t) k fun i hi => (htp i (mem_range.1 hi)).2
    rw [hdd, Nat.le_div_iff_mul_le (by omega)]
    calc _ = #Y * (q + 2) := by rw [hq]
      _ ≤ _ := this
      _ ≤ _ := by gcongr
  have tot : 3 ^ #B * 2 ^ #B ≤ k ^ q * (3 ^ d * 4 ^ #B) := by
    have hc : 2 ^ #B = ∑ t ∈ types, #{X ∈ B.powerset | f X = t} := by
      rw [← card_powerset]; exact card_eq_sum_card_fiberwise fun X hX => hf X hX
    rw [hc, mul_sum]
    refine (sum_le_sum fib).trans ?_
    rw [sum_const, smul_eq_mul]
    simp [types]
  have h4 : (4 : ℕ) ^ #B = 2 ^ #B * 2 ^ #B := by rw [← mul_pow]; norm_num
  rw [h4] at tot
  refine Nat.le_of_mul_le_mul_right (tot.trans (le_of_eq ?_)) (pow_pos two_pos #B)
  ring
/-- Linearised form. -/
theorem main_linear {A : Finset ℕ} (hA : Complete A) (k m r c : ℕ) (hm : ∀ a ∈ A, a ≤ m)
    (hr : ∃ D' ⊆ {a ∈ A | a ≤ k}, ∀ M : Multiset ℕ, (∀ x ∈ M, x ≤ k) →
      Fills M {a ∈ A | a ≤ k} D' → r < M.card) (hc : k ^ (r + 1) ≤ 3 ^ c) :
    #{a ∈ A | k < a} ≤ 3 * (2 * (m + (r + 1) * k) / (r + 3)) + 3 * c := by
  have h := main_ineq hA k m r hm hr
  set b := #{a ∈ A | k < a}
  set d := 2 * (m + (r + 1) * k) / (r + 3)
  have h1 : 3 ^ b ≤ 2 ^ b * 3 ^ (c + d) := by
    rw [pow_add, ← mul_assoc]; exact h.trans (by gcongr)
  have h2 : 8 ^ b * 3 ^ b ≤ 8 ^ b * 3 ^ (3 * d + 3 * c) := by
    calc 8 ^ b * 3 ^ b = 24 ^ b := by rw [← mul_pow]; norm_num
      _ ≤ 27 ^ b := Nat.pow_le_pow_left (by norm_num) b
      _ = (3 ^ b) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (2 ^ b * 3 ^ (c + d)) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = (2 ^ b) ^ 3 * 3 ^ (3 * d + 3 * c) := by rw [mul_pow, ← pow_mul 3]; congr 2; ring
      _ = _ := by rw [← pow_mul 2, mul_comm b 3, pow_mul]; norm_num
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 (Nat.le_of_mul_le_mul_left h2 (by positivity))

theorem IsGreedy.strictMono {a : ℕ → ℕ} (ha : IsGreedy a) : StrictMono a :=
  fun i j hij => (ha j).1.2.1 i hij

theorem IsGreedy.complete {a : ℕ → ℕ} (ha : IsGreedy a) (n : ℕ) :
    Complete ((range (n + 1)).image a) := by
  rw [range_add_one, image_insert]; exact (ha n).1.2.2

section seq
variable {a : ℕ → ℕ} (hmono : StrictMono a)
include hmono
theorem card_low {j n : ℕ} (h : j ≤ n) : #{x ∈ (range (n + 1)).image a | x ≤ a j} = j + 1 := by
  have : {x ∈ (range (n + 1)).image a | x ≤ a j} = (range (j + 1)).image a := by
    ext x; simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, h2⟩; exact ⟨i, by have := hmono.le_iff_le.1 h2; omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, by omega, rfl⟩, hmono.monotone (by omega)⟩
  rw [this, card_image_of_injective _ hmono.injective, card_range]

theorem card_high {j n : ℕ} (h : j ≤ n) : #{x ∈ (range (n + 1)).image a | a j < x} = n - j := by
  have h1 := card_low hmono h
  have h2 := card_filter_add_card_filter_not (s := (range (n + 1)).image a) (fun x => x ≤ a j)
  rw [card_image_of_injective _ hmono.injective, card_range] at h2
  simp only [not_le] at h2
  omega
end seq

/-- **Growth theorem.** Any increasing sequence all of whose finite initial diagrams are complete
grows faster than every linear function. -/
theorem superlinear {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((range (n + 1)).image a)) (C : ℕ) : ∃ N, ∀ n ≥ N, C * n ≤ a n := by
  set r := 12 * C with hr
  set j := 2 ^ r with hj
  set k := a j
  set c := (r + 1) * k
  refine ⟨2 * j + 6 * c + 2 * c + j, fun n hn => ?_⟩
  have hjn : j ≤ n := by omega
  have h := main_linear (hcomp n) k (a n) r c
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact hmono.monotone (by have := mem_range.1 hi; omega))
    ⟨_, Subset.rfl, fun M _ hf => needs_many' (by rw [card_low hmono hjn]; omega) M hf⟩
    (by
      calc k ^ (r + 1) ≤ (3 ^ k) ^ (r + 1) := by gcongr; exact (Nat.lt_pow_self (by norm_num)).le
        _ = 3 ^ c := by rw [← pow_mul, mul_comm])
  rw [card_high hmono hjn] at h
  set d := 2 * (a n + (r + 1) * k) / (r + 3) with hd
  have h1 : d * (r + 3) ≤ 2 * (a n + c) := Nat.div_mul_le_self _ _
  have h2 : n ≤ 6 * d := by omega
  have h3 : C * n ≤ C * (6 * d) := Nat.mul_le_mul_left _ h2
  have h4 : d * (r + 3) = 2 * (C * (6 * d)) + 3 * d := by rw [hr]; ring
  omega
/-- The greedy sequence A402167 satisfies `a n / n → ∞`. -/
theorem greedy_superlinear {a : ℕ → ℕ} (ha : IsGreedy a) (C : ℕ) : ∃ N, ∀ n ≥ N, C * n ≤ a n :=
  superlinear ha.strictMono ha.complete C

theorem ev_small {e : ℝ} (he : e < 1) (K : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, K * (n : ℝ) ^ e ≤ n := by
  have h := (tendsto_rpow_atTop (sub_pos.2 he)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop K, Filter.eventually_gt_atTop 0] with n hn h0
  have h0' : (0 : ℝ) < n := by exact_mod_cast h0
  calc K * (n : ℝ) ^ e ≤ (n : ℝ) ^ (1 - e) * (n : ℝ) ^ e := by gcongr; exact hn
    _ = n := by rw [← Real.rpow_add h0']; simp

theorem ev_log {s g : ℝ} (h : s < g) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ s * (2 * Real.logb 2 n) ≤ (n : ℝ) ^ g := by
  have h1 := (isLittleO_log_rpow_atTop (sub_pos.2 h)).bound (c := Real.log 2 / 2) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, Filter.eventually_ge_atTop 1] with n hn h0
  have h0' : (1 : ℝ) ≤ n := by exact_mod_cast h0
  have hp : (0 : ℝ) < n := by linarith
  rw [Real.norm_of_nonneg (Real.log_nonneg h0'), Real.norm_of_nonneg (by positivity)] at hn
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : 2 * Real.logb 2 n ≤ (n : ℝ) ^ (g - s) := by
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hl]; linarith
  calc _ ≤ (n : ℝ) ^ s * (n : ℝ) ^ (g - s) := by gcongr
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

/-- **Golden-ratio lower bound.** For every `β < φ = 1.618…`, `a n > n ^ β` for infinitely many `n`,
for any increasing sequence with all initial diagrams complete. -/
theorem golden {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((range (n + 1)).image a)) (β₀ : ℝ) (hβ₀ : β₀ < Real.goldenRatio) :
    ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β₀ < a n := by
  have hphi : (3 / 2 : ℝ) < Real.goldenRatio := by
    have : (2 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    unfold Real.goldenRatio; linarith
  obtain ⟨β, hb1, hb2⟩ := exists_between (max_lt hβ₀ hphi)
  have hb0 : β₀ < β := (le_max_left _ _).trans_lt hb1
  have hb3 : 3 / 2 < β := (le_max_right _ _).trans_lt hb1
  have hlt2 : β < 2 := hb2.trans Real.goldenRatio_lt_two
  have hsq : β * β < β + 1 := by
    have := Real.goldenRatio_sq
    nlinarith
  have hbi : β - 1 < 1 / β := by rw [lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨g, hg1, hg2⟩ := exists_between hbi
  obtain ⟨s, hs1, hs2⟩ := exists_between hg1
  have hgb : g * β < 1 := (lt_div_iff₀ (by linarith)).1 hg2
  have hg0 : g < 1 := by nlinarith
  by_contra hcon
  rw [Filter.not_frequently] at hcon
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hcon
  have hNb : ∀ n ≥ N + 1, (a n : ℝ) ≤ (n : ℝ) ^ β := fun n hn => by
    refine (not_lt.1 (hN n (by omega))).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) hb0.le
  have hgpos : 0 < g := by linarith
  have ej : ∀ᶠ n : ℕ in Filter.atTop, ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ g :=
    ((tendsto_rpow_atTop hgpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hs0 : 0 < s := by linarith
  have er : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (n : ℝ) ^ s :=
    ((tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7⟩ := (ej.and (er.and ((ev_log hs2).and
    ((ev_small hg0 100).and ((ev_small (show β - s < 1 by linarith) 100).and
    ((ev_small hgb 100).and (Filter.eventually_ge_atTop 1000))))))).exists
  have hn1 : (1000 : ℝ) ≤ n := by exact_mod_cast h7
  have hnp : (0 : ℝ) < n := by linarith
  set j := ⌈(n : ℝ) ^ g⌉₊ with hj
  set r := ⌊(n : ℝ) ^ s⌋₊ with hr
  have j1 : (n : ℝ) ^ g ≤ j := Nat.le_ceil _
  have j2 : (j : ℝ) < (n : ℝ) ^ g + 1 := Nat.ceil_lt_add_one (by positivity)
  have hg1' : (1 : ℝ) ≤ (n : ℝ) ^ g := Real.one_le_rpow (by linarith) hgpos.le
  have r1 : (r : ℝ) ≤ (n : ℝ) ^ s := Nat.floor_le (by positivity)
  have r2 : (n : ℝ) ^ s < r + 1 := Nat.lt_floor_add_one _
  have r3 : 1 ≤ r := (Nat.one_le_floor_iff _).2 h2
  have jN : N + 1 ≤ j := by exact_mod_cast h1.trans j1
  have hjn : j ≤ n := by exact_mod_cast (by linarith : (j : ℝ) ≤ n)
  set k := a j with hk
  have k1 : (k : ℝ) ≤ 4 * (n : ℝ) ^ (g * β) := by
    calc (k : ℝ) ≤ (j : ℝ) ^ β := hNb j jN
      _ ≤ (2 * (n : ℝ) ^ g) ^ β := by gcongr; linarith
      _ = 2 ^ β * (n : ℝ) ^ (g * β) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hnp.le]
      _ ≤ 2 ^ (2 : ℝ) * (n : ℝ) ^ (g * β) := by gcongr; norm_num
      _ = _ := by norm_num
  have k2 : (k : ℝ) + 1 ≤ (n : ℝ) ^ 2 := by nlinarith
  have pw : (k + 1) ^ r < 2 ^ (j + 1) := by
    have : ((k : ℝ) + 1) ^ r < 2 ^ (j + 1) := by
      calc ((k : ℝ) + 1) ^ r ≤ ((n : ℝ) ^ 2) ^ r := by gcongr
        _ = (2 : ℝ) ^ ((r : ℝ) * (2 * Real.logb 2 n)) := by
          rw [show (r : ℝ) * (2 * Real.logb 2 n) = Real.logb 2 n * ((2 * r : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hnp,
            Real.rpow_natCast, pow_mul]
        _ < (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) := by
          refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
          have hl : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by linarith)
          have : (r : ℝ) * (2 * Real.logb 2 n) ≤ (n : ℝ) ^ s * (2 * Real.logb 2 n) := by gcongr
          push_cast; linarith
        _ = _ := Real.rpow_natCast _ _
    exact_mod_cast this
  have h := main_linear (hcomp n) k (a n) r (2 * (j + 1))
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact hmono.monotone (by have := mem_range.1 hi; omega))
    (needs_many (by rw [card_low hmono hjn]; exact pw))
    (by
      have hk' : k ^ r ≤ 2 ^ (j + 1) := (Nat.pow_le_pow_left (by omega) r).trans pw.le
      have hk2 : k ≤ 2 ^ (j + 1) := (Nat.le_succ k).trans ((Nat.le_self_pow (by omega) _).trans pw.le)
      calc k ^ (r + 1) = k ^ r * k := pow_succ _ _
        _ ≤ 2 ^ (j + 1) * 2 ^ (j + 1) := Nat.mul_le_mul hk' hk2
        _ = 2 ^ (2 * (j + 1)) := by rw [← pow_add]; congr 1; ring
        _ ≤ _ := Nat.pow_le_pow_left (by norm_num) _)
  rw [card_high hmono hjn] at h
  set d := 2 * (a n + (r + 1) * k) / (r + 3) with hd
  have d1 : d * (r + 1) ≤ 2 * (a n + (r + 1) * k) :=
    (Nat.mul_le_mul_left _ (by omega)).trans (Nat.div_mul_le_self _ (r + 3))
  have d2 : (d : ℝ) * (r + 1) ≤ 2 * (a n + (r + 1) * k) := by exact_mod_cast d1
  have rp : (0 : ℝ) < r + 1 := by positivity
  have an : (a n : ℝ) ≤ (n : ℝ) ^ (β - s) * (r + 1) := by
    calc (a n : ℝ) ≤ (n : ℝ) ^ β := hNb n (by omega)
      _ = (n : ℝ) ^ (β - s) * (n : ℝ) ^ s := by rw [← Real.rpow_add hnp]; congr 1; ring
      _ ≤ _ := by gcongr
  have d3 : (d : ℝ) ≤ 2 * (n : ℝ) ^ (β - s) + 2 * k := by
    refine le_of_mul_le_mul_right (d2.trans ?_) rp
    nlinarith
  have h' : (n : ℝ) ≤ j + 3 * d + 3 * (2 * (j + 1)) := by
    have : n ≤ j + 3 * d + 3 * (2 * (j + 1)) := by omega
    exact_mod_cast this
  linarith

theorem greedy_golden {a : ℕ → ℕ} (ha : IsGreedy a) (β : ℝ) (hβ : β < Real.goldenRatio) :
    ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β < a n := golden ha.strictMono ha.complete β hβ

end A402167
