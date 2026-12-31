module

public import A402167.Checker

@[expose] public section

/-! # The 23 claimed terms -/
namespace A402167

/-- a(1), …, a(23) of OEIS A402167; the last nine are new. -/
def known : List ℕ := [1, 2, 3, 6, 7, 11, 16, 20, 25, 33, 42, 52, 78, 86, 113, 123, 158, 212, 247, 255, 398, 478, 496]

/-- Bit mask of `known`. -/
abbrev amask : ℕ := 0x100004000000000000000000040000000000000000000000000000000000080800000001000000000000040000000080200000040400000100402021108ce

/-- The known terms below `c`. -/
def prevOf (c : ℕ) : List ℕ := known.filter fun x => Nat.blt x c

/-- The candidate `c` is rejected. -/
def Rej (c : ℕ) : Prop := ¬ Complete (insert c (prevOf c).toFinset)

end A402167
