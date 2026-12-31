module

public import A402167.Defs

@[expose] public section

/-! # Kernel-friendly checkers, with soundness proofs -/
namespace A402167

/-- `k` is a (possibly empty) sub-sum of `M`. -/
def SS (M : Multiset ℕ) (k : ℕ) : Prop := ∃ T ≤ M, T.sum = k

theorem hits_iff_SS {M k} (hk : 0 < k) : Hits M k ↔ SS M k := by
  constructor
  · rintro ⟨T, h, -, e⟩; exact ⟨T, h, e⟩
  · rintro ⟨T, h, e⟩; exact ⟨T, h, by rintro rfl; simp at e; omega, e⟩

theorem SS.mono {M N k} (h : SS M k) (hMN : M ≤ N) : SS N k := by
  obtain ⟨T, h, e⟩ := h; exact ⟨T, h.trans hMN, e⟩

theorem SS_cons {e M k} : SS (e ::ₘ M) k ↔ SS M k ∨ ∃ j, SS M j ∧ k = j + e := by
  constructor
  · rintro ⟨T, h, rfl⟩
    by_cases he : e ∈ T
    · obtain ⟨U, rfl⟩ := Multiset.exists_cons_of_mem he
      exact .inr ⟨U.sum, ⟨U, (Multiset.cons_le_cons_iff _).1 h, rfl⟩, by simp [add_comm]⟩
    · exact .inl ⟨T, (Multiset.le_cons_of_notMem he).1 h, rfl⟩
  · rintro (h | ⟨j, ⟨T, h, rfl⟩, rfl⟩)
    · exact h.mono (Multiset.le_cons_self _ _)
    · exact ⟨e ::ₘ T, (Multiset.cons_le_cons_iff _).2 h, by simp [add_comm]⟩

/-- The binary digits of `s` are exactly the sub-sums of `M`. -/
def IsMask (s : ℕ) (M : Multiset ℕ) : Prop := ∀ k, s.testBit k = true ↔ SS M k

theorem isMask_zero : IsMask 1 0 := by
  intro k
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
  constructor
  · rintro rfl; exact ⟨0, le_rfl, rfl⟩
  · rintro ⟨T, h, rfl⟩; rw [Multiset.le_zero.1 h]; rfl

theorem testBit_shl {s e k : ℕ} :
    (Nat.shiftLeft s e).testBit k = true ↔ ∃ j, s.testBit j = true ∧ k = j + e := by
  change (s <<< e).testBit k = true ↔ _
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, h2⟩; exact ⟨k - e, h2, by omega⟩
  · rintro ⟨j, h, rfl⟩; exact ⟨by omega, by simpa using h⟩

theorem testBit_lor' {a b k : ℕ} :
    (Nat.lor a b).testBit k = true ↔ a.testBit k = true ∨ b.testBit k = true := by
  change (a ||| b).testBit k = true ↔ _
  simp

theorem testBit_land' {a b k : ℕ} :
    (Nat.land a b).testBit k = true ↔ a.testBit k = true ∧ b.testBit k = true := by
  change (a &&& b).testBit k = true ↔ _
  simp

theorem IsMask.cons {s M} (h : IsMask s M) (e : ℕ) :
    IsMask (Nat.lor s (Nat.shiftLeft s e)) (e ::ₘ M) := by
  intro k
  rw [testBit_lor', testBit_shl, SS_cons, h k]
  simp only [h _]

/-- Evaluate `d` to a literal before passing it on (kernel call-by-value). -/
@[reducible] def force (d : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun n _ => f (Nat.succ n)) d

theorem force_eq (d f) : force d f = f d := by cases d <;> rfl

def maskOf (l : List ℕ) : ℕ := l.foldr (fun a m => Nat.lor (Nat.shiftLeft 1 a) m) 0

theorem testBit_maskOf {l k} : (maskOf l).testBit k = true ↔ k ∈ l := by
  induction l with
  | nil => simp [maskOf]
  | cons a l ih =>
    change (Nat.lor (Nat.shiftLeft 1 a) (maskOf l)).testBit k = true ↔ _
    rw [testBit_lor', testBit_shl, ih, List.mem_cons]
    simp only [Nat.testBit_one_eq_true_iff_self_eq_zero]
    simp

/-! ### Refutations -/

/-- A refutation tree. `u m`: `m` over-approximates all sums still reachable and misses a needed
one. `b e y n`: either a further part `e` is used (`y`) or it is not (`n`). -/
inductive Cert where
  | u (m : ℕ)
  | b (e : ℕ) (y n : Cert)

def filt (bad s : ℕ) (P : List ℕ) : List ℕ :=
  P.filter fun e => Nat.beq (Nat.land (Nat.shiftLeft s e) bad) 0

def refOK (full need bad : ℕ) : Cert → ℕ → List ℕ → Bool
  | .u m, s, P =>
    !(Nat.beq (Nat.land need m) need) && (Nat.beq (Nat.lor (Nat.land s full) m) m &&
      (filt bad s P).all fun e => Nat.beq (Nat.lor (Nat.land (Nat.shiftLeft m e) full) m) m)
  | .b e y n, s, P =>
    refOK full need bad y (Nat.lor s (Nat.shiftLeft s e)) (filt bad s P) &&
      refOK full need bad n s ((filt bad s P).filter fun x => !(Nat.beq x e))

def Sol (need bad : ℕ) (M : Multiset ℕ) : Prop :=
  (∀ r, need.testBit r = true → SS M r) ∧ ∀ r, bad.testBit r = true → ¬ SS M r

theorem lor_eq_right {a b k : ℕ} (h : Nat.lor a b = b) (hk : a.testBit k = true) :
    b.testBit k = true := by rw [← h, testBit_lor']; exact .inl hk

theorem filt_ok {bad need s c P M N} (hs : IsMask s M) (hP : ∀ e ∈ N, e ∈ P ∨ c < e)
    (h : Sol need bad (M + N)) : ∀ e ∈ N, e ∈ filt bad s P ∨ c < e := by
  intro e he
  refine (hP e he).imp_left fun hp => ?_
  rw [filt, List.mem_filter]
  refine ⟨hp, ?_⟩
  rw [Nat.beq_eq]
  by_contra hne
  obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [testBit_land'] at hk
  have h1 := ((hs.cons e) k).1 (testBit_lor'.2 (.inr hk.1))
  refine h.2 k hk.2 (h1.mono ?_)
  rw [← Multiset.singleton_add, add_comm]
  exact add_le_add le_rfl (Multiset.singleton_le.2 he)

theorem reach {c full m : ℕ} (hfull : ∀ k, full.testBit k = true ↔ k ≤ c) {Q : List ℕ}
    (hQ : ∀ e ∈ Q, Nat.lor (Nat.land (Nat.shiftLeft m e) full) m = m)
    {M : Multiset ℕ} (hM : ∀ k ≤ c, SS M k → m.testBit k = true) (N : Multiset ℕ)
    (hN : ∀ e ∈ N, e ∈ Q ∨ c < e) : ∀ k ≤ c, SS (M + N) k → m.testBit k = true := by
  induction N using Multiset.induction_on with
  | empty => simpa using hM
  | cons e N ih =>
    intro k hk h
    have ih := ih fun x hx => hN x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.add_cons, SS_cons] at h
    rcases h with h | ⟨j, h, rfl⟩
    · exact ih k hk h
    · rcases hN e (Multiset.mem_cons_self _ _) with he | he
      · exact lor_eq_right (hQ e he)
          (testBit_land'.2 ⟨testBit_shl.2 ⟨j, ih j (by omega) h, rfl⟩, (hfull _).2 hk⟩)
      · omega

theorem refOK_sound {c full need bad : ℕ} (hfull : ∀ k, full.testBit k = true ↔ k ≤ c)
    (hneed : ∀ k, need.testBit k = true → k ≤ c) (t : Cert) :
    ∀ (s : ℕ) (P : List ℕ), refOK full need bad t s P = true → ∀ M N : Multiset ℕ, IsMask s M →
      (∀ e ∈ N, e ∈ P ∨ c < e) → ¬ Sol need bad (M + N) := by
  induction t with
  | u m =>
    intro s P h M N hs hP hsol
    simp only [refOK, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, Nat.beq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have h1 : Nat.land need m ≠ need := fun e => by rw [← Nat.beq_eq, h1] at e; cases e
    apply h1
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Bool.eq_iff_iff, testBit_land']
    refine ⟨And.left, fun hk => ⟨hk, ?_⟩⟩
    refine reach hfull h3 (M := M) ?_ N (filt_ok hs hP hsol) k (hneed k hk) (hsol.1 k hk)
    intro j hj hM
    exact lor_eq_right h2 (testBit_land'.2 ⟨(hs j).2 hM, (hfull j).2 hj⟩)
  | b e y n ihy ihn =>
    intro s P h M N hs hP hsol
    simp only [refOK, Bool.and_eq_true] at h
    have hf := filt_ok hs hP hsol
    by_cases he : e ∈ N
    · obtain ⟨N', rfl⟩ := Multiset.exists_cons_of_mem he
      refine ihy _ _ h.1 (e ::ₘ M) N' (hs.cons e)
        (fun x hx => hf x (Multiset.mem_cons_of_mem hx)) ?_
      rwa [Multiset.cons_add, ← Multiset.add_cons]
    · refine ihn _ _ h.2 M N hs (fun x hx => ?_) hsol
      refine (hf x hx).imp_left fun hq => List.mem_filter.2 ⟨hq, ?_⟩
      have : x ≠ e := fun h => he (h ▸ hx)
      rw [Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq]; exact this

def fullMask (c : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 (Nat.succ c)) 1

theorem testBit_fullMask (c k) : (fullMask c).testBit k = true ↔ k ≤ c := by
  change ((1 <<< (c + 1)) - 1).testBit k = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
  simp

def mem (a : ℕ) (l : List ℕ) : Bool := l.any fun x => Nat.beq x a

theorem mem_iff {a l} : mem a l = true ↔ a ∈ l := by simp [mem, Nat.beq_eq]

/-- `prev` is the list of accepted terms, `c` the candidate, `S` an unfillable region. -/
def rejOK (prev : List ℕ) (c : ℕ) (S : List ℕ) (t : Cert) : Bool :=
  S.all (fun a => mem a prev && Nat.ble a c) && (prev.all (fun a => Nat.blt 0 a) && (Nat.blt 0 c &&
    (!(mem c S) &&
    force (fullMask c) fun full => force (maskOf S) fun need =>
    force (maskOf ((c :: prev).filter fun a => !(mem a S))) fun bad =>
      refOK full need bad t 1 (List.range' 1 c))))

theorem rejOK_sound {prev c S t} (h : rejOK prev c S t = true) :
    ¬ Complete (insert c prev.toFinset) := by
  simp only [rejOK, force_eq, Bool.and_eq_true, List.all_eq_true, mem_iff, Nat.ble_eq,
    Nat.blt_eq, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, -, h5⟩ := h
  intro hC
  obtain ⟨M, hpos, hM⟩ := hC S.toFinset (by
    intro x hx
    simp only [List.mem_toFinset] at hx
    simp [(h1 x hx).1])
  refine refOK_sound (testBit_fullMask c) (fun k hk => (h1 k (testBit_maskOf.1 hk)).2) t _ _ h5
    0 M isMask_zero ?_ ⟨?_, ?_⟩
  · intro e he
    have := hpos e he
    rw [List.mem_range'_1]; omega
  · intro r hr
    have hr := testBit_maskOf.1 hr
    have hp := (h1 r hr).1
    rw [zero_add]
    exact (hits_iff_SS (h2 r hp)).1 ((hM r (by simp [hp])).2 (by simpa using hr))
  · intro r hr hss
    have hr := testBit_maskOf.1 hr
    rw [List.mem_filter, List.mem_cons] at hr
    rw [zero_add] at hss
    have hr0 : 0 < r := by
      rcases hr.1 with h | h
      · rw [h]; exact h3
      · exact h2 r h
    have := (hM r (by simpa using hr.1)).1 ((hits_iff_SS hr0).2 hss)
    have h6 : mem r S = true := mem_iff.2 (by simpa using this)
    simp [h6] at hr

/-! ### Witnesses -/

/-- Region `t` (as a bit mask) of the diagram with mask `A` is filled by some multiset. -/
def W (A t : ℕ) : Prop := ∃ M s, (∀ x ∈ M, 0 < x) ∧ IsMask s M ∧ Nat.land s A = t

/-- All regions `tgt ∪ S`, `S` a sublist of `l`, are filled. -/
def Cov (A : ℕ) (l : List ℕ) (tgt : ℕ) : Prop := ∀ S, S.Sublist l → W A (Nat.lor tgt (maskOf S))

theorem Cov.node {A a l tgt} (h1 : Cov A l tgt) (h2 : Cov A l (Nat.lor tgt (Nat.shiftLeft 1 a))) :
    Cov A (a :: l) tgt := by
  intro S hS
  rcases List.sublist_cons_iff.1 hS with h | ⟨S', rfl, h⟩
  · exact h1 S h
  · have := h2 S' h
    rwa [show Nat.lor tgt (maskOf (a :: S')) =
      Nat.lor (Nat.lor tgt (Nat.shiftLeft 1 a)) (maskOf S') from (Nat.or_assoc _ _ _).symm]

/-- Read base-512 digits of `d` as parts until a zero digit; then compare and continue. -/
def part (A tgt : ℕ) (k : ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => false)
    (fun _ ih d s => Nat.rec (motive := fun _ => Bool)
      (and (Nat.beq (Nat.land s A) tgt) (force (Nat.shiftRight d 9) k))
      (fun x _ => force (Nat.shiftRight d 9) fun d' =>
        force (Nat.lor s (Nat.shiftLeft s (Nat.succ x))) fun s' => ih d' s')
      (Nat.land d 511)) fuel

theorem part_succ (A tgt k n d s) : part A tgt k (n + 1) d s =
    Nat.rec (motive := fun _ => Bool)
      (and (Nat.beq (Nat.land s A) tgt) (force (Nat.shiftRight d 9) k))
      (fun x _ => force (Nat.shiftRight d 9) fun d' =>
        force (Nat.lor s (Nat.shiftLeft s (Nat.succ x))) fun s' => part A tgt k n d' s')
      (Nat.land d 511) := rfl

theorem part_sound {A tgt k} (fuel : ℕ) : ∀ d s M, (∀ x ∈ M, 0 < x) → IsMask s M →
    part A tgt k fuel d s = true → W A tgt ∧ ∃ d', k d' = true := by
  induction fuel with
  | zero => intro d s M _ _ h; cases h
  | succ n ih =>
    intro d s M hM hs h
    rw [part_succ] at h
    cases hx : Nat.land d 511 with
    | zero =>
      rw [hx] at h
      replace h : (Nat.beq (Nat.land s A) tgt && force (Nat.shiftRight d 9) k) = true := h
      rw [force_eq, Bool.and_eq_true, Nat.beq_eq] at h
      exact ⟨⟨M, s, hM, hs, h.1⟩, _, h.2⟩
    | succ x =>
      simp only [hx, force_eq] at h
      exact ih _ _ ((x + 1) ::ₘ M) (by
        intro y hy
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · omega
        · exact hM y hy) (hs.cons _) h

def leaf (A : ℕ) : List ℕ → ℕ → (ℕ → Bool) → ℕ → Bool
  | [], tgt, k, d => part A tgt k 200 d 1
  | a :: l, tgt, k, d => leaf A l tgt
      (fun d' => force (Nat.lor tgt (Nat.shiftLeft 1 a)) fun t => leaf A l t k d') d

theorem leaf_sound {A} (l : List ℕ) : ∀ tgt k d, leaf A l tgt k d = true →
    Cov A l tgt ∧ ∃ d', k d' = true := by
  induction l with
  | nil =>
    intro tgt k d h
    have := part_sound _ d 1 0 (by simp) isMask_zero h
    refine ⟨fun S hS => ?_, this.2⟩
    rw [List.sublist_nil.1 hS]
    simpa [maskOf, show Nat.lor tgt 0 = tgt from Nat.or_zero _] using this.1
  | cons a l ih =>
    intro tgt k d h
    obtain ⟨h1, d', h2⟩ := ih _ _ _ h
    rw [force_eq] at h2
    obtain ⟨h3, h4⟩ := ih _ _ _ h2
    exact ⟨h1.node h3, h4⟩

/-- Many leaves: a binary tree of data literals. -/
inductive Tree where
  | l (d : ℕ)
  | n (x y : Tree)

def Tree.ok (A : ℕ) (low : List ℕ) : Tree → List ℕ → ℕ → Bool
  | .l d, [], tgt => leaf A low tgt (fun _ => true) d
  | .n x y, a :: hi, tgt => x.ok A low hi tgt &&
      force (Nat.lor tgt (Nat.shiftLeft 1 a)) fun t => y.ok A low hi t
  | _, _, _ => false

theorem Tree.ok_sound {A low} (T : Tree) : ∀ hi tgt, T.ok A low hi tgt = true →
    Cov A (hi ++ low) tgt := by
  induction T with
  | l d =>
    intro hi tgt h
    cases hi with
    | nil => exact (leaf_sound _ _ _ _ h).1
    | cons => cases h
  | n x y hx hy =>
    intro hi tgt h
    cases hi with
    | nil => cases h
    | cons a hi =>
      simp only [Tree.ok, force_eq, Bool.and_eq_true] at h
      exact (hx _ _ h.1).node (hy _ _ h.2)

theorem complete_of_cov {l : List ℕ} {c : ℕ} (hc : 0 < c) (hl : ∀ a ∈ l, 0 < a ∧ a < c)
    (h : Cov (maskOf (c :: l)) l 0) : Complete (insert c l.toFinset) := by
  refine complete_insert hc (by simpa using fun a ha => (hl a ha).2) fun S hS => ?_
  obtain ⟨M, s, h1, h2, h3⟩ := h (l.filter (· ∈ S)) List.filter_sublist
  refine ⟨M, h1, fun a ha => ?_⟩
  have ha' : a ∈ c :: l := by simpa using ha
  have ha0 : 0 < a := by
    rcases List.mem_cons.1 ha' with rfl | h
    · exact hc
    · exact (hl a h).1
  rw [hits_iff_SS ha0, ← h2 a]
  have h4 : s.testBit a = true ↔ (Nat.land s (maskOf (c :: l))).testBit a = true := by
    rw [testBit_land', testBit_maskOf]; simp [ha']
  rw [h4, h3, testBit_lor', testBit_maskOf, List.mem_filter]
  simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨by simpa using hS h, h⟩⟩

end A402167
