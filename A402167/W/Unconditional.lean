module

public import A402167.W.WMain

@[expose] public section

open Finset Filter

namespace A402167.W

/-- **Exponent-2 theorem, unconditional.** Every strictly increasing sequence whose initial
diagrams are all complete has `a n > n ^ β` for infinitely many `n`, for every `β < 2`.
(No hypothesis: the weak AP theorem is proved in `weakAP_all`, following ChatGPT's argument.) -/
theorem exponent_two_unconditional {a : ℕ → ℕ} (hmono : StrictMono a)
    (hcomp : ∀ n, A402167.Complete ((range (n + 1)).image a))
    (β : ℝ) (hβ : β < 2) : ∃ᶠ n : ℕ in atTop, (n : ℝ) ^ β < a n :=
  A402167.E2.exponent_two_of_weak weakAP_all hmono hcomp β hβ


end A402167.W
