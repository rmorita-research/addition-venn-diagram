module

public import A402167.Growth

@[expose] public section

/-!
# Lower bounds for every large `n`, and a limit on what holds for general complete sequences
-/

open Finset
namespace A402167

/-- Linear-algebra counting: independently of how large the elements of `D` are, some pattern on
`D` needs more than `r` parts, once `(2^r |D| + 1)^r < 2^|D|`. -/
theorem needs_many_rank {D : Finset ℕ} {r : ℕ} (hpos : ∀ d ∈ D, 0 < d)
    (hc : (2 ^ r * #D + 1) ^ r < 2 ^ #D) :
    ∃ D' ⊆ D, ∀ M : Multiset ℕ, Fills M D D' → r < M.card := by
  classical
  by_contra hcon
  push Not at hcon
  let vec : Finset (Fin r) → (Fin r → ℚ) := fun s i => if i ∈ s then 1 else 0
  let G : (Fin r → Option (Finset (Fin r) × D)) → Finset ℕ := fun h =>
    D.filter fun d => ∃ v : Finset (Fin r), ∃ l : Fin r → ℚ,
      vec v = ∑ i, l i • (h i).elim 0 (fun x => vec x.1) ∧
      (d : ℚ) = ∑ i, l i * (h i).elim 0 (fun x => ((x.2 : ℕ) : ℚ))
  have : D.powerset ⊆ univ.image G := by
    intro D' hD'
    have hsub := mem_powerset.1 hD'
    obtain ⟨M, hf, hr⟩ := hcon D' hsub
    -- `M` as a function on `Fin r`, padded with zeros
    obtain ⟨l, hl⟩ := Quotient.exists_rep (M + Multiset.replicate (r - M.card) 0)
    have hl' : (l : Multiset ℕ) = M + Multiset.replicate (r - M.card) 0 := hl
    have hlen : l.length = r := by
      have := congrArg Multiset.card hl'; simp at this; omega
    subst hlen
    set p : Fin l.length → ℕ := l.get with hp
    have hmap : (univ : Finset (Fin l.length)).val.map p = (l : Multiset ℕ) := by
      rw [Fin.univ_val_map, List.ofFn_get]
    have dot : ∀ s : Finset (Fin l.length), ∑ i, vec s i * (p i : ℚ) = ((∑ i ∈ s, p i : ℕ) : ℚ) := by
      intro s; simp [vec, ite_mul, sum_ite_mem]
    -- subset sums of `p` are sums of sub-multisets of `M`
    have s1 : ∀ s : Finset (Fin l.length), ∃ T ≤ M, T.sum = ∑ i ∈ s, p i := by
      intro s
      refine ⟨(s.val.map p).filter (0 < ·), ?_, ?_⟩
      · have h1 : s.val.map p ≤ M + Multiset.replicate (l.length - M.card) 0 := by
          rw [← hl', ← hmap]; exact Multiset.map_le_map (val_le_iff.2 (subset_univ s))
        refine (Multiset.filter_le_filter _ h1).trans (le_of_eq ?_)
        rw [Multiset.filter_add, Multiset.filter_eq_self.2 hf.1, Multiset.filter_eq_nil.2, add_zero]
        intro a ha; have := (Multiset.mem_replicate.1 ha).2; omega
      · have h2 := congrArg Multiset.sum (Multiset.filter_add_not (fun x => 0 < x) (s.val.map p))
        rw [Multiset.sum_add, Multiset.sum_eq_zero (s := Multiset.filter (fun a => ¬0 < a) _)] at h2
        · simpa using h2
        · intro x hx; have := (Multiset.mem_filter.1 hx).2; omega
    have s2 : ∀ T ≤ M, ∃ s : Finset (Fin l.length), T.sum = ∑ i ∈ s, p i := by
      intro T hT
      obtain ⟨u, hu, hu2⟩ := le_map_exists p univ.val T
        (by rw [hmap, hl']; exact hT.trans (Multiset.le_add_right _ _))
      exact ⟨⟨u, Multiset.nodup_of_le hu univ.nodup⟩, by rw [← hu2]; rfl⟩
    -- for each element of `D'` a subset
    have s3 : ∀ d : D', ∃ s : Finset (Fin l.length), ((d : ℕ)) = ∑ i ∈ s, p i := by
      intro d
      obtain ⟨T, hT, -, hs⟩ := (hf.2 d (hsub d.2)).2 d.2
      obtain ⟨s, hs'⟩ := s2 T hT
      exact ⟨s, by omega⟩
    choose S hS using s3
    obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range fun d : D' => vec (S d))
    have hbf : b.Finite := (Set.finite_range _).subset hbs
    have := hbf.fintype
    have hbc : Fintype.card b ≤ Fintype.card (Fin l.length) := by
      have := hli.fintype_card_le_finrank
      simpa using this
    obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hbc
    have hb' : ∀ x : b, ∃ d : D', vec (S d) = x := fun x => hbs x.2
    choose dd hdd using hb'
    let h : Fin l.length → Option (Finset (Fin l.length) × D) := fun i =>
      if hi : ∃ x, emb x = i then some (S (dd hi.choose), ⟨dd hi.choose, hsub (dd hi.choose).2⟩) else none
    have hemb : ∀ x, h (emb x) = some (S (dd x), ⟨dd x, hsub (dd x).2⟩) := by
      intro x
      have hi : ∃ y, emb y = emb x := ⟨x, rfl⟩
      have : hi.choose = x := emb.injective hi.choose_spec
      simp only [h, dite_eq_left hi, this]
    refine mem_image.2 ⟨h, mem_univ _, ?_⟩
    -- values are dot products with `p`
    have hval : ∀ i, (h i).elim 0 (fun x => ((x.2 : ℕ) : ℚ))
        = ∑ t, ((h i).elim 0 (fun x => vec x.1)) t * (p t : ℚ) := by
      intro i
      by_cases hi : ∃ x, emb x = i
      · obtain ⟨x, rfl⟩ := hi
        rw [hemb]; simp only [Option.elim]
        rw [dot, ← hS]
      · have hn : h i = none := dite_eq_right hi
        simp [hn]
    have hcomb : ∀ (v : Finset (Fin l.length)) (c : Fin l.length → ℚ),
        vec v = ∑ i, c i • (h i).elim 0 (fun x => vec x.1) →
        ((∑ i ∈ v, p i : ℕ) : ℚ) = ∑ i, c i * (h i).elim 0 (fun x => ((x.2 : ℕ) : ℚ)) := by
      intro v c hv
      rw [← dot, hv]
      simp only [hval, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_sum]
      rw [sum_comm]
      simp only [mul_assoc]
    ext d
    simp only [G, mem_filter]
    constructor
    · rintro ⟨hdD, v, c, h1, h2⟩
      have h3 := hcomb v c h1
      rw [← h2] at h3
      have h4 : ∑ i ∈ v, p i = d := by exact_mod_cast h3
      obtain ⟨T, hT, hs⟩ := s1 v
      exact (hf.2 d hdD).1 ⟨T, hT, by rintro rfl; have := hpos d hdD; simp at hs; omega, by omega⟩
    · intro hd
      refine ⟨hsub hd, S ⟨d, hd⟩, ?_⟩
      have h1 : vec (S ⟨d, hd⟩) ∈ Submodule.span ℚ (Set.range (Subtype.val : b → _)) := by
        rw [Subtype.range_coe, hspan]; exact Submodule.subset_span ⟨_, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h1
      let c' : Fin l.length → ℚ := fun i => if hi : ∃ x, emb x = i then c hi.choose else 0
      have hc' : ∀ x, c' (emb x) = c x := by
        intro x
        have hi : ∃ y, emb y = emb x := ⟨x, rfl⟩
        have : hi.choose = x := emb.injective hi.choose_spec
        simp only [c', dite_eq_left hi, this]
      have e1 : vec (S ⟨d, hd⟩) = ∑ i, c' i • (h i).elim 0 (fun x => vec x.1) := by
        rw [← hc]
        rw [← sum_subset (subset_univ (univ.map emb))]
        · rw [sum_map]
          refine sum_congr rfl fun x _ => ?_
          rw [hc', hemb]; simp only [Option.elim]; rw [hdd]
        · intro i _ hi
          have : ¬ ∃ x, emb x = i := by simpa using hi
          have hn : c' i = 0 := dite_eq_right this
          rw [hn, zero_smul]
      exact ⟨c', e1, by rw [← hcomb _ _ e1, ← hS]⟩
  have h1 := (card_le_card this).trans card_image_le
  simp only [card_powerset, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
    Fintype.card_prod, Fintype.card_finset, Fintype.card_coe] at h1
  rw [mul_comm] at hc
  rw [mul_comm] at hc
  omega

/-- Any filling contains one whose total is at most the sum of the region. -/
theorem small_total {A S : Finset ℕ} {M : Multiset ℕ} (hS : S ⊆ A) (h : Fills M A S) :
    ∃ M', Fills M' A S ∧ M'.sum ≤ ∑ s ∈ S, s := by
  classical
  have : ∀ s ∈ S, ∃ T ≤ M, T ≠ 0 ∧ T.sum = s := fun s hs => (h.2 s (hS hs)).2 hs
  choose! T hT h0 hs using this
  have hU : S.sup T ≤ M := Finset.sup_le hT
  refine ⟨S.sup T, ⟨fun x hx => h.1 x (Multiset.mem_of_le hU hx), fun a ha => ⟨?_, fun haS => ?_⟩⟩, ?_⟩
  · rintro ⟨T', h1, h2⟩; exact (h.2 a ha).1 ⟨T', h1.trans hU, h2⟩
  · exact ⟨T a, Finset.le_sup haS, h0 a haS, hs a haS⟩
  · rw [← sum_congr rfl hs]
    clear hU h hS hs h0 hT
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ih =>
      rw [sup_insert, sum_insert hx]
      have e : T x ⊔ S.sup T ≤ T x + S.sup T :=
        sup_le (Multiset.le_add_right _ _) (Multiset.le_add_left _ _)
      obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.1 e
      have := congrArg Multiset.sum hV
      rw [Multiset.sum_add, Multiset.sum_add] at this
      omega

theorem complete_sum_succ {A : Finset ℕ} (h : Complete A) :
    Complete (insert (∑ a ∈ A, a + 1) A) := by
  have hA : ∀ a ∈ A, a < ∑ a ∈ A, a + 1 := fun a ha =>
    Nat.lt_succ_of_le (single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) ha)
  refine complete_insert (by omega) hA fun S hS => ?_
  obtain ⟨M, hM⟩ := h S hS
  obtain ⟨M', hf, ht⟩ := small_total hS hM
  refine ⟨M', hf.1, fun a ha => ?_⟩
  rcases mem_insert.1 ha with rfl | ha
  · constructor
    · rintro ⟨T, hT, -, hs⟩
      obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.1 hT
      have h1 := congrArg Multiset.sum hV
      rw [Multiset.sum_add] at h1
      have h2 : ∑ s ∈ S, s ≤ ∑ a ∈ A, a := sum_le_sum_of_subset hS
      omega
    · intro hx; exact absurd (hA _ (hS hx)) (lt_irrefl _)
  · exact hf.2 a ha

/-- Upper bound for the greedy sequence. -/
theorem greedy_le_two_pow {a : ℕ → ℕ} (ha : IsGreedy a) (n : ℕ) : a n ≤ 2 ^ n := by
  have step : ∀ n, a n ≤ ∑ i ∈ range n, a i + 1 := by
    intro n
    have hs : ∑ x ∈ (range n).image a, x = ∑ i ∈ range n, a i :=
      sum_image fun i _ j _ h => ha.strictMono.injective h
    refine (ha n).2 ⟨by omega, fun i hi => ?_, ?_⟩
    · exact Nat.lt_succ_of_le (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_range.2 hi))
    · rw [← hs]
      refine complete_sum_succ ?_
      rcases n with _ | n
      · exact complete_empty
      · exact ha.complete n
  have : ∀ n, ∑ i ∈ range n, a i + 1 ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, pow_succ]; have := step n; omega
  exact (step n).trans (this n)

theorem complete_pos {A : Finset ℕ} (h : Complete A) : ∀ a ∈ A, 0 < a := by
  intro a ha
  by_contra h0
  obtain rfl : a = 0 := by omega
  obtain ⟨M, h1, h2⟩ := h {0} (by simpa using ha)
  obtain ⟨T, hT, hT0, hs⟩ := (h2 0 ha).2 (by simp)
  obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hT0
  have := h1 x (Multiset.mem_of_le hT hx)
  have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) x hx
  omega

/-- **Lower bound for every large `n`.** If moreover `a n ≤ 2^n`, then `a n ≥ r n / 6` as soon as
`n ≥ 2^(8 r^2)`; that is, `a n ≥ c n √(log n)` for all `n`. -/
theorem all_n {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((range (n + 1)).image a)) (hup : ∀ n, a n ≤ 2 ^ n)
    (r : ℕ) (hr : 1 ≤ r) (n : ℕ) (hn : 2 ^ (8 * r ^ 2) ≤ n) : r * n ≤ 6 * a n := by
  set j := 4 * r ^ 2 with hj
  set k := a j with hk
  have hk1 : k ≤ 2 ^ j := hup j
  have hjj : j < 2 ^ j := Nat.lt_two_pow_self
  have hn' : 2 ^ j * 2 ^ j ≤ n := by rw [← pow_add]; convert hn using 2; omega
  have h16 : 2 ^ 4 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hjn : j ≤ n := by nlinarith
  have hrj : r ≤ j := by nlinarith
  have cnt : (2 ^ r * (j + 1) + 1) ^ r < 2 ^ (j + 1) := by
    have h1 : 2 ^ r * (j + 1) + 1 ≤ 2 ^ (4 * r) := by
      have h2 : 4 * r ^ 2 + 2 ≤ 2 ^ (3 * r) := by
        clear * - hr
        induction r, hr using Nat.le_induction with
        | base => norm_num
        | succ r hr ih => rw [show 3 * (r + 1) = 3 * r + 3 by ring, pow_add]; nlinarith
      have h3 : 2 ^ (4 * r) = 2 ^ r * 2 ^ (3 * r) := by rw [← pow_add]; congr 1; ring
      have h4 : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [h3]; nlinarith
    calc _ ≤ (2 ^ (4 * r)) ^ r := Nat.pow_le_pow_left h1 r
      _ = 2 ^ j := by rw [← pow_mul]; congr 1; rw [hj]; ring
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨D', hD', hD⟩ := needs_many_rank (D := {x ∈ (range (n + 1)).image a | x ≤ k}) (r := r)
    (fun d hd => complete_pos (hcomp n) d (mem_filter.1 hd).1) (by rw [card_low hmono hjn]; exact cnt)
  have h := main_linear (hcomp n) k (a n) r (j * (r + 1))
    (fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact hmono.monotone (by have := mem_range.1 hi; omega))
    ⟨D', hD', fun M _ hf => hD M hf⟩
    (by
      calc k ^ (r + 1) ≤ (2 ^ j) ^ (r + 1) := Nat.pow_le_pow_left hk1 _
        _ = 2 ^ (j * (r + 1)) := (pow_mul _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_left (by norm_num) _)
  rw [card_high hmono hjn] at h
  set d := 2 * (a n + (r + 1) * k) / (r + 3) with hd
  have d1 : d * (r + 3) ≤ 2 * (a n + (r + 1) * k) := Nat.div_mul_le_self _ _
  have h' : n ≤ j + 3 * d + 3 * (j * (r + 1)) := by omega
  have h2 : n * (r + 3) ≤ (j + 3 * (j * (r + 1))) * (r + 3) + 3 * (d * (r + 3)) := by nlinarith
  -- lower-order terms are at most `3 n`
  have low : (j + 3 * (j * (r + 1))) * (r + 3) + 6 * ((r + 1) * k) ≤ 3 * (2 ^ j * 2 ^ j) := by
    have p1 : j * j ≤ 2 ^ j := by
      have : 4 ≤ j := by nlinarith
      clear_value j
      clear * - this
      induction j, this using Nat.le_induction with
      | base => norm_num
      | succ i hi ih => rw [pow_succ]; nlinarith
    have p2 : 8 * (r + 1) ≤ 2 ^ j := by
      have b1 : 4 ≤ j := by nlinarith
      have b2 : 4 * j ≤ j * j := Nat.mul_le_mul_right _ b1
      have b3 : r ≤ r ^ 2 := by nlinarith
      omega
    have p3 : (r + 1) * k ≤ (r + 1) * 2 ^ j := Nat.mul_le_mul_left _ hk1
    have p4 : 8 * (r + 1) * 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ p2
    have p5 : (j + 3 * (j * (r + 1))) * (r + 3) ≤ 7 * (j * j) := by
      have q1 : (4 + 3 * r) * (r + 3) ≤ 28 * r ^ 2 := by nlinarith
      calc _ = j * ((4 + 3 * r) * (r + 3)) := by ring
        _ ≤ j * (28 * r ^ 2) := Nat.mul_le_mul_left _ q1
        _ = _ := by rw [hj]; ring
    have p6 : 16 * 2 ^ j ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ (by simpa using h16)
    nlinarith
  nlinarith

theorem greedy_all_n {a : ℕ → ℕ} (ha : IsGreedy a) (r : ℕ) (hr : 1 ≤ r) (n : ℕ)
    (hn : 2 ^ (8 * r ^ 2) ≤ n) : r * n ≤ 6 * a n :=
  all_n ha.strictMono ha.complete (greedy_le_two_pow ha) r hr n hn

/-- Conditional sharper bound: if `a n ≤ n ^ C` for all large `n`, then `a n > n ^ β` for all
large `n`, for every `β < 1 + 1 / C`. -/
theorem all_n_of_poly {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, Complete ((range (n + 1)).image a)) (C β₀ : ℝ) (hC : 1 ≤ C)
    (hup : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) ≤ (n : ℝ) ^ C) (hβ₀ : β₀ < 1 + 1 / C) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ β₀ < a n := by
  have hC0 : 0 < C := by linarith
  obtain ⟨β, hb1, hb2⟩ := exists_between (max_lt hβ₀ (show (1 : ℝ) < 1 + 1 / C by
    have : 0 < 1 / C := by positivity
    linarith))
  have hb0 : β₀ < β := (le_max_left _ _).trans_lt hb1
  have hb3 : 1 < β := (le_max_right _ _).trans_lt hb1
  obtain ⟨g, hg1, hg2⟩ := exists_between (show β - 1 < 1 / C by linarith)
  obtain ⟨s, hs1, hs2⟩ := exists_between hg1
  have hgb : g * C < 1 := (lt_div_iff₀ hC0).1 hg2
  have hgpos : 0 < g := by linarith
  have hg0 : g < 1 := by nlinarith
  have hs0 : 0 < s := by linarith
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hup
  have ej : ∀ᶠ n : ℕ in Filter.atTop, ((N + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ g :=
    ((tendsto_rpow_atTop hgpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have er : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (n : ℝ) ^ s :=
    ((tendsto_rpow_atTop hs0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hKpos : (0 : ℝ) < 2 ^ C := by positivity
  filter_upwards [ej, er, ev_log hs2, ev_small hg0 100, ev_small (show β - s < 1 by linarith) 100,
    ev_small hgb (100 * 2 ^ C), Filter.eventually_ge_atTop 1000] with n h1 h2 h3 h4 h5 h6 h7
  have hn1 : (1000 : ℝ) ≤ n := by exact_mod_cast h7
  have hnp : (0 : ℝ) < n := by linarith
  refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hb0.le).trans_lt ?_
  by_contra hcon
  have hcon := not_lt.1 hcon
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
  have k1 : (k : ℝ) ≤ 2 ^ C * (n : ℝ) ^ (g * C) := by
    calc (k : ℝ) ≤ (j : ℝ) ^ C := hN j (by omega)
      _ ≤ (2 * (n : ℝ) ^ g) ^ C := by gcongr; linarith
      _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hnp.le]
  have k3 : 100 * (k : ℝ) ≤ n := by nlinarith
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
    calc (a n : ℝ) ≤ (n : ℝ) ^ β := hcon
      _ = (n : ℝ) ^ (β - s) * (n : ℝ) ^ s := by rw [← Real.rpow_add hnp]; congr 1; ring
      _ ≤ _ := by gcongr
  have d3 : (d : ℝ) ≤ 2 * (n : ℝ) ^ (β - s) + 2 * k := by
    refine le_of_mul_le_mul_right (d2.trans ?_) rp
    nlinarith
  have h' : (n : ℝ) ≤ j + 3 * d + 3 * (2 * (j + 1)) := by
    have : n ≤ j + 3 * d + 3 * (2 * (j + 1)) := by omega
    exact_mod_cast this
  linarith

/-- **Dense end-extensions.** A complete diagram can be extended by `t` equally spaced
larger numbers, the spacing `L` not depending on `t`. -/
theorem extend_dense {D : Finset ℕ} (hD : Complete D) : ∃ L, 0 < L ∧ (∀ d ∈ D, d < L) ∧
    ∀ t, Complete (D ∪ (Ioc t (2 * t)).image (L * ·)) := by
  classical
  choose! f hf using hD
  let L := D.sup id + (D.powerset.sup fun S => (f S).sum) + 1
  have hL1 : ∀ d ∈ D, d < L := fun d hd => by
    have := Finset.le_sup (f := id) hd
    simp only [id] at this; omega
  have hL2 : ∀ S ⊆ D, (f S).sum < L := fun S hS => by
    have : (f S).sum ≤ _ := Finset.le_sup (f := fun S => (f S).sum) (mem_powerset.2 hS)
    omega
  refine ⟨L, by omega, hL1, fun t S hS => ?_⟩
  have hL0 : 0 < L := by omega
  set B := (Ioc t (2 * t)).image (L * ·) with hB
  have hBm : ∀ x ∈ B, ∃ i, t < i ∧ i ≤ 2 * t ∧ x = L * i := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact ⟨i, (mem_Ioc.1 hi).1, (mem_Ioc.1 hi).2, rfl⟩
  have hBL : ∀ x ∈ B, L ≤ x := by
    intro x hx; obtain ⟨i, h1, -, rfl⟩ := hBm x hx
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hSD : S ∩ D ⊆ D := inter_subset_right
  obtain ⟨hp, hh⟩ := hf (S ∩ D) hSD
  refine ⟨f (S ∩ D) + (S ∩ B).val, ?_, fun a ha => ⟨?_, fun haS => ?_⟩⟩
  · intro x hx
    rcases Multiset.mem_add.1 hx with h | h
    · exact hp x h
    · have := hBL x (mem_inter.1 h).2; omega
  · rintro ⟨T, hT, hT0, hs⟩
    set T1 := T ∩ f (S ∩ D)
    have hT1 : T1 ≤ f (S ∩ D) := Multiset.inter_le_right
    have hT2 : T - f (S ∩ D) ≤ (S ∩ B).val := by rwa [Multiset.sub_le_iff_le_add, add_comm]
    have hsum : T1.sum + (T - f (S ∩ D)).sum = a := by
      rw [← Multiset.sum_add, ← hs]; congr 1
      ext x; simp only [T1, Multiset.count_add, Multiset.count_inter, Multiset.count_sub]; omega
    have hs1 : T1.sum < L := by
      obtain ⟨V, hV⟩ := Multiset.le_iff_exists_add.1 hT1
      have h1 := congrArg Multiset.sum hV
      rw [Multiset.sum_add] at h1
      have := hL2 _ hSD; omega
    generalize hU : T - f (S ∩ D) = U at hT2 hsum
    have hUm : ∀ x ∈ U, x ∈ S ∧ x ∈ B := fun x hx => mem_inter.1 (Multiset.mem_of_le hT2 hx)
    have haU : a ∈ D ∨ a ∈ B := mem_union.1 ha
    rcases Multiset.empty_or_exists_mem U with h0 | ⟨x, hx⟩
    · subst h0
      simp only [Multiset.sum_zero, add_zero] at hsum
      rcases haU with h | h
      · have hle : T ≤ f (S ∩ D) := tsub_eq_zero_iff_le.1 hU
        exact (mem_inter.1 ((hh a h).1 ⟨T, hle, hT0, hs⟩)).1
      · have := hBL a h; omega
    · obtain ⟨U', rfl⟩ := Multiset.exists_cons_of_mem hx
      obtain ⟨hxS, hxB⟩ := hUm x hx
      obtain ⟨i, hi1, hi2, hxi⟩ := hBm x hxB
      rw [Multiset.sum_cons] at hsum
      have hxL := hBL x hxB
      rcases haU with h | h
      · have := hL1 a h; omega
      obtain ⟨i', h1', h2', hai⟩ := hBm a h
      rcases Multiset.empty_or_exists_mem U' with h0 | ⟨y, hy⟩
      · subst h0
        simp only [Multiset.sum_zero, add_zero] at hsum
        have : i' = i := by
          have e : T1.sum + L * i = L * i' := by omega
          have e1 : L * i ≤ L * i' := by omega
          have e2 : L * i' < L * (i + 1) := by rw [mul_add]; omega
          have := Nat.le_of_mul_le_mul_left e1 hL0
          have := Nat.lt_of_mul_lt_mul_left e2
          omega
        rw [hai, this, ← hxi]; exact hxS
      · exfalso
        obtain ⟨i2, h12, h22, hyi⟩ := hBm y (hUm y (Multiset.mem_cons_of_mem hy)).2
        have := Multiset.single_le_sum (fun _ _ => Nat.zero_le _) y hy
        have e1 : L * (i + i2) ≤ L * i' := by rw [mul_add]; omega
        have := Nat.le_of_mul_le_mul_left e1 hL0
        omega
  · rcases mem_union.1 ha with h | h
    · obtain ⟨T, h1, h2⟩ := (hh a h).2 (mem_inter.2 ⟨haS, h⟩)
      exact ⟨T, h1.trans (Multiset.le_add_right _ _), h2⟩
    · refine ⟨{a}, Multiset.singleton_le.2 (Multiset.mem_add.2 (Or.inr (mem_inter.2 ⟨haS, h⟩))), by simp, by simp⟩

/-- **No bound `a n ≥ n · w n` can hold for all large `n` for general complete sequences**,
however slowly `w` tends to infinity: greediness is needed. -/
theorem no_general_bound (w : ℕ → ℕ) (hw : Filter.Tendsto w Filter.atTop Filter.atTop) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, Complete ((range (n + 1)).image a)) ∧
      ∃ᶠ n in Filter.atTop, a n ≤ n * w n := by
  classical
  -- one step
  have step : ∀ (D : {D : Finset ℕ // Complete D}) (N : ℕ), ∃ E : {D : Finset ℕ // Complete D},
      D.1 ⊆ E.1 ∧ (∀ x ∈ E.1, x ∉ D.1 → ∀ d ∈ D.1, d < x) ∧ N + 1 < #E.1 ∧
      ∃ M ∈ E.1, (∀ x ∈ E.1, x ≤ M) ∧ M ≤ (#E.1 - 1) * w (#E.1 - 1) := by
    rintro ⟨D, hD⟩ N
    obtain ⟨L, hL0, hL, hE⟩ := extend_dense hD
    obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.1 (hw.eventually_ge_atTop (4 * L))
    set t := n0 + N + 3 with ht
    have hdisj : Disjoint D ((Ioc t (2 * t)).image (L * ·)) := by
      rw [disjoint_left]; intro x hx hx2
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx2
      have := hL _ hx; have := Nat.le_mul_of_pos_right L (show 0 < i by have := mem_Ioc.1 hi; omega)
      omega
    have hc : #(D ∪ (Ioc t (2 * t)).image (L * ·)) = #D + t := by
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left hL0 h),
        Nat.card_Ioc]; omega
    have big : ∀ x ∈ (Ioc t (2 * t)).image (L * ·), L ≤ x ∧ x ≤ L * (2 * t) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      have := mem_Ioc.1 hi
      exact ⟨Nat.le_mul_of_pos_right _ (by omega), Nat.mul_le_mul_left _ this.2⟩
    refine ⟨⟨_, hE t⟩, subset_union_left, ?_, by dsimp only; rw [hc]; omega, L * (2 * t), ?_, ?_, ?_⟩
    · intro x hx hxD d hd
      have := big x ((mem_union.1 hx).resolve_left hxD); have := hL d hd; omega
    · exact mem_union_right _ (mem_image.2 ⟨2 * t, mem_Ioc.2 ⟨by omega, le_rfl⟩, rfl⟩)
    · intro x hx
      rcases mem_union.1 hx with h | h
      · have := hL x h; have := Nat.le_mul_of_pos_right L (show 0 < 2 * t by omega); omega
      · exact (big x h).2
    · dsimp only; rw [hc]
      have h1 := hn0 (#D + t - 1) (by omega)
      calc L * (2 * t) ≤ (#D + t - 1) * (4 * L) := by
            have : 2 * t ≤ (#D + t - 1) * 4 := by omega
            calc _ ≤ L * ((#D + t - 1) * 4) := Nat.mul_le_mul_left _ this
              _ = _ := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h1
  choose nxt s1 s2 s3 s4 using step
  let D : ℕ → {D : Finset ℕ // Complete D} := fun i => Nat.rec ⟨∅, complete_empty⟩ (fun i d => nxt d i) i
  have Dsucc : ∀ i, D (i + 1) = nxt (D i) i := fun i => rfl
  have mono : ∀ i j, i ≤ j → (D i).1 ⊆ (D j).1 := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => exact Subset.rfl
    | succ j _ ih => exact ih.trans (s1 _ _)
  have endx : ∀ i j, i ≤ j → ∀ x ∈ (D j).1, x ∉ (D i).1 → ∀ d ∈ (D i).1, d < x := fun i j h => by
    induction j, h using Nat.le_induction with
    | base => exact fun x hx hx' => absurd hx hx'
    | succ j hij ih =>
      intro x hx hx' d hd
      by_cases hxj : x ∈ (D j).1
      · exact ih x hxj hx' d hd
      · exact s2 (D j) j x hx hxj d (mono i j hij hd)
  let P : ℕ → Prop := fun x => ∃ i, x ∈ (D i).1
  have hinf : (Set.ofPred P).Infinite := by
    intro hfin
    have h1 : (D (#hfin.toFinset + 1)).1 ⊆ hfin.toFinset := fun x hx => by
      rw [Set.Finite.mem_toFinset]; exact (show P x from ⟨#hfin.toFinset + 1, hx⟩)
    have h2 := card_le_card h1
    have h3 := s3 (D #hfin.toFinset) #hfin.toFinset
    rw [← Dsucc] at h3; omega
  refine ⟨Nat.nth P, Nat.nth_strictMono hinf, fun n => ?_, ?_⟩
  · have hmem : ∀ i, P (Nat.nth P i) := Nat.nth_mem_of_infinite hinf
    choose idx hidx using hmem
    refine (D ((range (n + 1)).sup idx)).2.mono fun x hx => ?_
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact mono _ _ (Finset.le_sup hi) (hidx i)
  · rw [Filter.frequently_atTop]
    intro N
    obtain ⟨M, hM, hmax, hle⟩ := s4 (D N) N
    have h3 := s3 (D N) N
    rw [← Dsucc] at hM hmax hle h3
    have hcount : Nat.count P M = #(D (N + 1)).1 - 1 := by
      rw [Nat.count_eq_card_filter_range, ← card_erase_of_mem hM]
      congr 1; ext x
      simp only [mem_filter, mem_range, mem_erase]
      constructor
      · rintro ⟨hx, i, hi⟩
        refine ⟨by omega, ?_⟩
        by_contra hx'
        have := endx (N + 1) (max i (N + 1)) (le_max_right _ _) x (mono _ _ (le_max_left _ _) hi) hx' M hM
        omega
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_le_of_ne (hmax x h2) h1, N + 1, h2⟩
    refine ⟨#(D (N + 1)).1 - 1, by omega, ?_⟩
    have : Nat.nth P (Nat.count P M) = M := Nat.nth_count ⟨N + 1, hM⟩
    rw [hcount] at this
    rw [this]; exact hle

end A402167
