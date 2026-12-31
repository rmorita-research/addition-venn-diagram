module

public import A402167.Fill.F0
public import A402167.Fill.F1
public import A402167.Fill.F2
public import A402167.Fill.F3
public import A402167.Fill.F4
public import A402167.Fill.F5
public import A402167.Fill.F6
public import A402167.Fill.F7
public import A402167.Fill.F8
public import A402167.Fill.F9
public import A402167.Fill.F10
public import A402167.Fill.F11
public import A402167.Fill.F12
public import A402167.Fill.F13
public import A402167.Fill.F14
public import A402167.Fill.F15
public import A402167.Fill.F16
public import A402167.Fill.F17
public import A402167.Fill.F18
public import A402167.Fill.F19
public import A402167.Fill.F20
public import A402167.Fill.F21
public import A402167.Fill.F22
public import A402167.Fill.F23
public import A402167.Fill.F24
public import A402167.Fill.F25
public import A402167.Fill.F26
public import A402167.Fill.F27
public import A402167.Fill.F28
public import A402167.Fill.F29
public import A402167.Fill.F30
public import A402167.Fill.F31
public import A402167.Fill.F32
public import A402167.Fill.F33
public import A402167.Fill.F34
public import A402167.Fill.F35
public import A402167.Fill.F36
public import A402167.Fill.F37
public import A402167.Fill.F38
public import A402167.Fill.F39
public import A402167.Fill.F40
public import A402167.Fill.F41
public import A402167.Fill.F42
public import A402167.Fill.F43
public import A402167.Fill.F44
public import A402167.Fill.F45
public import A402167.Fill.F46
public import A402167.Fill.F47
public import A402167.Fill.F48
public import A402167.Fill.F49
public import A402167.Fill.F50
public import A402167.Fill.F51
public import A402167.Fill.F52
public import A402167.Fill.F53
public import A402167.Fill.F54
public import A402167.Fill.F55
public import A402167.Fill.F56
public import A402167.Fill.F57
public import A402167.Fill.F58
public import A402167.Fill.F59
public import A402167.Fill.F60
public import A402167.Fill.F61
public import A402167.Fill.F62
public import A402167.Fill.F63
public import A402167.Reject.R0
public import A402167.Reject.R1
public import A402167.Reject.R2
public import A402167.Reject.R3
public import A402167.Reject.R4
public import A402167.Reject.R5
public import A402167.Reject.R6
public import A402167.Reject.R7
public import A402167.Reject.R8
public import A402167.Reject.R9
public import A402167.Reject.R10
public import A402167.Reject.R11
public import A402167.Reject.R12
public import A402167.Reject.R13
public import A402167.Reject.R14
public import A402167.Reject.R15
public import A402167.Reject.R16
public import A402167.Reject.R17
public import A402167.Reject.R18
public import A402167.Reject.R19
public import A402167.Reject.R20
public import A402167.Reject.R21
public import A402167.Reject.R22
public import A402167.Reject.R23

public section

/-! # Main theorem: a(1), …, a(23) of OEIS A402167 -/
set_option maxRecDepth 100000
namespace A402167

theorem cov_all : Cov amask [478, 398, 255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0 :=
  (Cov.node (Cov.node (Cov.node (Cov.node (Cov.node (Cov.node f0 f1 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x0) (Cov.node f2 f3 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x0) (Cov.node (Cov.node f4 f5 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x80000000000000000000000000000000000000000000000000000000000000) (Cov.node f6 f7 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x80000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x80000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x0) (Cov.node (Cov.node (Cov.node f8 f9 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x8000000000000000000000000000000000000000000000000000000000000000) (Cov.node f10 f11 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x8000000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x8000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node f12 f13 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x8080000000000000000000000000000000000000000000000000000000000000) (Cov.node f14 f15 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x8080000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x8080000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x8000000000000000000000000000000000000000000000000000000000000000) : Cov amask [255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x0) (Cov.node (Cov.node (Cov.node (Cov.node f16 f17 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node f18 f19 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node f20 f21 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000) (Cov.node f22 f23 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000080000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node (Cov.node f24 f25 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) (Cov.node f26 f27 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000008000000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node f28 f29 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000) (Cov.node f30 f31 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000008080000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) : Cov amask [255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : Cov amask [398, 255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x0) (Cov.node (Cov.node (Cov.node (Cov.node (Cov.node f32 f33 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node f34 f35 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node f36 f37 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000) (Cov.node f38 f39 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000080000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node (Cov.node f40 f41 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) (Cov.node f42 f43 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000008000000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node f44 f45 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000) (Cov.node f46 f47 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000008080000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) : Cov amask [255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node (Cov.node (Cov.node f48 f49 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node f50 f51 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node f52 f53 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000) (Cov.node f54 f55 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000080000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000080000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node (Cov.node f56 f57 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) (Cov.node f58 f59 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000008000000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) (Cov.node (Cov.node f60 f61 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000) (Cov.node f62 f63 : Cov amask [158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000008080000000100000000000000000000000000000000000000000000000000000) : Cov amask [212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000008080000000000000000000000000000000000000000000000000000000000000) : Cov amask [247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000000) : Cov amask [255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : Cov amask [398, 255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) : Cov amask [478, 398, 255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1] 0x0)

theorem known_complete : Complete known.toFinset := by
  have h := complete_of_cov (l := [478, 398, 255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1]) (c := 496) (by decide) (by decide)
    (show Cov (maskOf _) _ 0 from (by decide +kernel : amask = maskOf (496 :: [478, 398, 255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1])) ▸ cov_all)
  have e : known.toFinset = insert 496 (List.toFinset [478, 398, 255, 247, 212, 158, 123, 113, 86, 78, 52, 42, 33, 25, 20, 16, 11, 7, 6, 3, 2, 1]) := by decide +kernel
  rw [e]; exact h

theorem rejected (c : ℕ) (h0 : 0 < c) (h1 : c < 496) (h2 : c ∉ known) : Rej c := by
  interval_cases c
  · exact absurd (by decide) h2
  · exact absurd (by decide) h2
  · exact absurd (by decide) h2
  · exact r4
  · exact r5
  · exact absurd (by decide) h2
  · exact absurd (by decide) h2
  · exact r8
  · exact r9
  · exact r10
  · exact absurd (by decide) h2
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact absurd (by decide) h2
  · exact r17
  · exact r18
  · exact r19
  · exact absurd (by decide) h2
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact absurd (by decide) h2
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
  · exact r32
  · exact absurd (by decide) h2
  · exact r34
  · exact r35
  · exact r36
  · exact r37
  · exact r38
  · exact r39
  · exact r40
  · exact r41
  · exact absurd (by decide) h2
  · exact r43
  · exact r44
  · exact r45
  · exact r46
  · exact r47
  · exact r48
  · exact r49
  · exact r50
  · exact r51
  · exact absurd (by decide) h2
  · exact r53
  · exact r54
  · exact r55
  · exact r56
  · exact r57
  · exact r58
  · exact r59
  · exact r60
  · exact r61
  · exact r62
  · exact r63
  · exact r64
  · exact r65
  · exact r66
  · exact r67
  · exact r68
  · exact r69
  · exact r70
  · exact r71
  · exact r72
  · exact r73
  · exact r74
  · exact r75
  · exact r76
  · exact r77
  · exact absurd (by decide) h2
  · exact r79
  · exact r80
  · exact r81
  · exact r82
  · exact r83
  · exact r84
  · exact r85
  · exact absurd (by decide) h2
  · exact r87
  · exact r88
  · exact r89
  · exact r90
  · exact r91
  · exact r92
  · exact r93
  · exact r94
  · exact r95
  · exact r96
  · exact r97
  · exact r98
  · exact r99
  · exact r100
  · exact r101
  · exact r102
  · exact r103
  · exact r104
  · exact r105
  · exact r106
  · exact r107
  · exact r108
  · exact r109
  · exact r110
  · exact r111
  · exact r112
  · exact absurd (by decide) h2
  · exact r114
  · exact r115
  · exact r116
  · exact r117
  · exact r118
  · exact r119
  · exact r120
  · exact r121
  · exact r122
  · exact absurd (by decide) h2
  · exact r124
  · exact r125
  · exact r126
  · exact r127
  · exact r128
  · exact r129
  · exact r130
  · exact r131
  · exact r132
  · exact r133
  · exact r134
  · exact r135
  · exact r136
  · exact r137
  · exact r138
  · exact r139
  · exact r140
  · exact r141
  · exact r142
  · exact r143
  · exact r144
  · exact r145
  · exact r146
  · exact r147
  · exact r148
  · exact r149
  · exact r150
  · exact r151
  · exact r152
  · exact r153
  · exact r154
  · exact r155
  · exact r156
  · exact r157
  · exact absurd (by decide) h2
  · exact r159
  · exact r160
  · exact r161
  · exact r162
  · exact r163
  · exact r164
  · exact r165
  · exact r166
  · exact r167
  · exact r168
  · exact r169
  · exact r170
  · exact r171
  · exact r172
  · exact r173
  · exact r174
  · exact r175
  · exact r176
  · exact r177
  · exact r178
  · exact r179
  · exact r180
  · exact r181
  · exact r182
  · exact r183
  · exact r184
  · exact r185
  · exact r186
  · exact r187
  · exact r188
  · exact r189
  · exact r190
  · exact r191
  · exact r192
  · exact r193
  · exact r194
  · exact r195
  · exact r196
  · exact r197
  · exact r198
  · exact r199
  · exact r200
  · exact r201
  · exact r202
  · exact r203
  · exact r204
  · exact r205
  · exact r206
  · exact r207
  · exact r208
  · exact r209
  · exact r210
  · exact r211
  · exact absurd (by decide) h2
  · exact r213
  · exact r214
  · exact r215
  · exact r216
  · exact r217
  · exact r218
  · exact r219
  · exact r220
  · exact r221
  · exact r222
  · exact r223
  · exact r224
  · exact r225
  · exact r226
  · exact r227
  · exact r228
  · exact r229
  · exact r230
  · exact r231
  · exact r232
  · exact r233
  · exact r234
  · exact r235
  · exact r236
  · exact r237
  · exact r238
  · exact r239
  · exact r240
  · exact r241
  · exact r242
  · exact r243
  · exact r244
  · exact r245
  · exact r246
  · exact absurd (by decide) h2
  · exact r248
  · exact r249
  · exact r250
  · exact r251
  · exact r252
  · exact r253
  · exact r254
  · exact absurd (by decide) h2
  · exact r256
  · exact r257
  · exact r258
  · exact r259
  · exact r260
  · exact r261
  · exact r262
  · exact r263
  · exact r264
  · exact r265
  · exact r266
  · exact r267
  · exact r268
  · exact r269
  · exact r270
  · exact r271
  · exact r272
  · exact r273
  · exact r274
  · exact r275
  · exact r276
  · exact r277
  · exact r278
  · exact r279
  · exact r280
  · exact r281
  · exact r282
  · exact r283
  · exact r284
  · exact r285
  · exact r286
  · exact r287
  · exact r288
  · exact r289
  · exact r290
  · exact r291
  · exact r292
  · exact r293
  · exact r294
  · exact r295
  · exact r296
  · exact r297
  · exact r298
  · exact r299
  · exact r300
  · exact r301
  · exact r302
  · exact r303
  · exact r304
  · exact r305
  · exact r306
  · exact r307
  · exact r308
  · exact r309
  · exact r310
  · exact r311
  · exact r312
  · exact r313
  · exact r314
  · exact r315
  · exact r316
  · exact r317
  · exact r318
  · exact r319
  · exact r320
  · exact r321
  · exact r322
  · exact r323
  · exact r324
  · exact r325
  · exact r326
  · exact r327
  · exact r328
  · exact r329
  · exact r330
  · exact r331
  · exact r332
  · exact r333
  · exact r334
  · exact r335
  · exact r336
  · exact r337
  · exact r338
  · exact r339
  · exact r340
  · exact r341
  · exact r342
  · exact r343
  · exact r344
  · exact r345
  · exact r346
  · exact r347
  · exact r348
  · exact r349
  · exact r350
  · exact r351
  · exact r352
  · exact r353
  · exact r354
  · exact r355
  · exact r356
  · exact r357
  · exact r358
  · exact r359
  · exact r360
  · exact r361
  · exact r362
  · exact r363
  · exact r364
  · exact r365
  · exact r366
  · exact r367
  · exact r368
  · exact r369
  · exact r370
  · exact r371
  · exact r372
  · exact r373
  · exact r374
  · exact r375
  · exact r376
  · exact r377
  · exact r378
  · exact r379
  · exact r380
  · exact r381
  · exact r382
  · exact r383
  · exact r384
  · exact r385
  · exact r386
  · exact r387
  · exact r388
  · exact r389
  · exact r390
  · exact r391
  · exact r392
  · exact r393
  · exact r394
  · exact r395
  · exact r396
  · exact r397
  · exact absurd (by decide) h2
  · exact r399
  · exact r400
  · exact r401
  · exact r402
  · exact r403
  · exact r404
  · exact r405
  · exact r406
  · exact r407
  · exact r408
  · exact r409
  · exact r410
  · exact r411
  · exact r412
  · exact r413
  · exact r414
  · exact r415
  · exact r416
  · exact r417
  · exact r418
  · exact r419
  · exact r420
  · exact r421
  · exact r422
  · exact r423
  · exact r424
  · exact r425
  · exact r426
  · exact r427
  · exact r428
  · exact r429
  · exact r430
  · exact r431
  · exact r432
  · exact r433
  · exact r434
  · exact r435
  · exact r436
  · exact r437
  · exact r438
  · exact r439
  · exact r440
  · exact r441
  · exact r442
  · exact r443
  · exact r444
  · exact r445
  · exact r446
  · exact r447
  · exact r448
  · exact r449
  · exact r450
  · exact r451
  · exact r452
  · exact r453
  · exact r454
  · exact r455
  · exact r456
  · exact r457
  · exact r458
  · exact r459
  · exact r460
  · exact r461
  · exact r462
  · exact r463
  · exact r464
  · exact r465
  · exact r466
  · exact r467
  · exact r468
  · exact r469
  · exact r470
  · exact r471
  · exact r472
  · exact r473
  · exact r474
  · exact r475
  · exact r476
  · exact r477
  · exact absurd (by decide) h2
  · exact r479
  · exact r480
  · exact r481
  · exact r482
  · exact r483
  · exact r484
  · exact r485
  · exact r486
  · exact r487
  · exact r488
  · exact r489
  · exact r490
  · exact r491
  · exact r492
  · exact r493
  · exact r494
  · exact r495

/-- `a` takes the claimed values. Index 0 here is index 1 in the OEIS. -/
theorem greedy_values {a : ℕ → ℕ} (ha : IsGreedy a) : ∀ n < 23, a n = known.getD n 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    have ih' : ∀ i < n, a i = known.getD i 0 := fun i hi => ih i hi (by omega)
    have himg : (Finset.range n).image a = (Finset.range n).image (known.getD · 0) :=
      Finset.image_congr fun i hi => ih' i (by simpa using hi)
    have hlt : (∀ i < n, a i < known.getD n 0) := by
      intro i hi; rw [ih' i hi]
      have : ∀ n < 23, ∀ i < n, known.getD i 0 < known.getD n 0 := by decide +kernel
      exact this n hn i hi
    have h1 := (ha n).2 (show known.getD n 0 ∈ _ from ⟨by
        have : ∀ n < 23, 0 < known.getD n 0 := by decide +kernel
        exact this n hn, hlt, known_complete.mono (by
        rw [himg]
        have : ∀ n < 23, insert (known.getD n 0) ((Finset.range n).image (known.getD · 0)) ⊆
          known.toFinset := by decide +kernel
        exact this n hn)⟩)
    refine le_antisymm h1 (not_lt.1 fun h => ?_)
    obtain ⟨g0, g1, g2⟩ := (ha n).1
    -- the known terms below `a n` are exactly the first `n`
    have key : ∀ n ∈ List.range 23, ∀ c ∈ List.range (known.getD n 0),
        (∀ i ∈ List.range n, known.getD i 0 < c) →
        (c ∉ known ∧ c < 496) ∧
          (prevOf c).toFinset = (Finset.range n).image (known.getD · 0) := by
      decide +kernel
    obtain ⟨⟨k1, k3⟩, k2⟩ := key n (List.mem_range.2 hn) (a n) (List.mem_range.2 h) fun i hi => by
      have hi := List.mem_range.1 hi
      rw [← ih' i hi]; exact g1 i hi
    refine rejected (a n) g0 k3 k1 ?_
    rw [k2, ← himg]; exact g2

/-- The greedy sequence exists and is unique. -/
theorem existsUnique_greedy : ∃! a : ℕ → ℕ, IsGreedy a := by
  obtain ⟨a, ha⟩ := exists_greedy
  exact ⟨a, ha, fun b hb => hb.unique ha⟩

/-- **OEIS A402167**, first 23 terms (index 0 here is index 1 in the OEIS). -/
theorem first_terms {a : ℕ → ℕ} (ha : IsGreedy a) : (List.range 23).map a =
    [1, 2, 3, 6, 7, 11, 16, 20, 25, 33, 42, 52, 78, 86, 113, 123, 158, 212, 247, 255, 398, 478,
      496] := by
  have h : (List.range 23).map a = (List.range 23).map (known.getD · 0) :=
    List.map_congr_left fun i hi => greedy_values ha i (List.mem_range.1 hi)
  rw [h]; decide +kernel

end A402167
