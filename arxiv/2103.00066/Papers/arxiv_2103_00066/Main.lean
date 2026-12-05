/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtěch Dvořák, "Waiter–Client
   triangle-factor game on the edges of the complete graph", arXiv:2103.00066,
   https://arxiv.org/abs/2103.00066, DOI: https://doi.org/10.1016/j.ejc.2021.103356. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_00066.ClientStrategy
public import Papers.arxiv_2103_00066.WaiterUpperBound

/-!
# Integrated Main Results and Non-Vacuity Witnesses (`arxiv-2103.00066`)

This module unites Waiter's constructive winning strategy for large `n` divisible by `3`
(`Papers.«arxiv-2103.00066».WaiterStrategy`), Waiter's fast `7/6 * n + O(1)` upper bound and
two-sided Clemens et al. theorem (`Papers.«arxiv-2103.00066».WaiterUpperBound`), and Client's
`7/6 * n` delay lower bound (`Papers.«arxiv-2103.00066».ClientStrategy`), yielding the full
asymptotic evaluation $\tau_{WC}(\mathcal{F}_{n, K_3\text{-fac}}, 1) = \frac{7}{6} n + o(n)$ and a
concrete intended-domain joint non-vacuity witness on $K_{1521}$.

## Main declarations

* `Papers.«arxiv-2103.00066».unbiased_triangleFactor_lower_bound_of_large`: for all `n ≥ 1521`
  with `3 ∣ n`, Waiter wins the unbiased triangle-factor game on `K_n` and requires at least
  `7 * n / 6` rounds.
* `Papers.«arxiv-2103.00066».exists_threshold_unbiased_triangleFactor_lower_bound`: existential
  threshold form of the unconditional real-valued duration lower bound `(7 / 6 : ℝ) * n ≤ τ_WC`.
* `Papers.«arxiv-2103.00066».unbiased_triangleFactor_asymptotic`: full combined two-sided bounds and
  verified conjecture equality `τ_WC = (7 / 6) * n + o(n)` (with `O(1)` error bound) along
  multiples of `3`.
* `Papers.«arxiv-2103.00066».major_joint_witness_1521`: concrete non-degenerate intended-domain
  witness at `n = 1521` (`0 < 1521`, `3 ∣ 1521`, Waiter wins, `7 * 1521 ≤ 6 * τ_WC`,
  `τ_WC ≤ 7 * 1521 / 6 + 1524 * 1524`, and Client delays for `1774` rounds).

## Source correspondence

* Abstract (line 79), Section 1 line 98, Theorem 1.1 (lines 100–102), conjecture
  verification (line 104), and Theorem 1.2 (lines 107–109) of
  `finalversion.tex`.
-/

@[expose] public section

namespace Papers.arxiv_2103_00066

open Combinatorics SimpleGraph

/-- Unconditional large-`n` theorem combining Waiter's winning strategy (Section 1, line 98) and
Client's duration lower bound (Theorem 1.2): for every `n ≥ 1521` divisible by `3`, Waiter wins the
unbiased triangle-factor game on `K_n` and
`7 * n ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily n)`. -/
theorem unbiased_triangleFactor_lower_bound_of_large {n : ℕ} (hLarge : 1521 ≤ n) (hDiv : 3 ∣ n) :
    PickerWins 2 (triangleFactorFamily n) ∧
      7 * n ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily n) :=
  let hWin := pickerWins_triangleFactorFamily_of_large hLarge hDiv
  ⟨hWin, waiterClientMinRounds_triangleFactorFamily_ge hWin⟩

/-- Existential threshold form of the unconditional lower bound for the unbiased Waiter–Client
triangle-factor game on `K_n`. -/
theorem exists_threshold_unbiased_triangleFactor_lower_bound :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 ∣ n →
      PickerWins 2 (triangleFactorFamily n) ∧
        (7 : ℝ) / 6 * (n : ℝ) ≤ (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) :=
  ⟨1521, fun _ hn hDiv ↦
    let hWin := pickerWins_triangleFactorFamily_of_large hn hDiv
    ⟨hWin, real_le_waiterClientMinRounds_triangleFactorFamily hWin⟩⟩

/-- Combined asymptotic evaluation verifying the Clemens et al. conjecture (Abstract line 79,
Theorem 1.1, line 104, and Theorem 1.2): for all `n ≥ 1521` with `3 ∣ n`, Waiter
wins and `waiterClientMinRounds 1 (triangleFactorFamily n)` is bounded below by `(7 / 6 : ℝ) * n`
(`7 * n ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily n)`) and above by
`7 * n / 6 + 1524 * 1524`, so
`waiterClientMinRounds 1 (triangleFactorFamily n) - (7 / 6 : ℝ) * n = o(n)` along multiples of
`3`. -/
theorem unbiased_triangleFactor_asymptotic :
    (∀ {n : ℕ}, 1521 ≤ n → 3 ∣ n →
      PickerWins 2 (triangleFactorFamily n) ∧
        7 * n ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily n) ∧
        waiterClientMinRounds 1 (triangleFactorFamily n) ≤ 7 * n / 6 + 1524 * 1524) ∧
      (fun n : ℕ ↦ (waiterClientMinRounds 1 (triangleFactorFamily n) : ℝ) -
          (7 : ℝ) / 6 * (n : ℝ)) =o[Filter.atTop ⊓ Filter.principal {n : ℕ | 3 ∣ n}]
        (fun n : ℕ ↦ (n : ℝ)) :=
  ⟨fun hn hDiv ↦
    let hWin := pickerWins_triangleFactorFamily_of_large hn hDiv
    ⟨hWin, waiterClientMinRounds_triangleFactorFamily_ge hWin,
      waiterClientMinRounds_triangleFactorFamily_le_add hWin⟩,
    isLittleO_waiterClientMinRounds_sub_seven_sixths⟩

/-- Concrete intended-domain joint non-vacuity witness on `K_1521`: `0 < 1521`, `3 ∣ 1521`, Waiter
wins the unbiased triangle-factor game on `K_1521`, the optimal duration satisfies both
`7 * 1521 ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily 1521)` and
`waiterClientMinRounds 1 (triangleFactorFamily 1521) ≤ 7 * 1521 / 6 + 1524 * 1524`, and Client
delays Waiter for at least `1774` rounds. -/
theorem major_joint_witness_1521 :
    0 < 1521 ∧ 3 ∣ 1521 ∧ PickerWins 2 (triangleFactorFamily 1521) ∧
      7 * 1521 ≤ 6 * waiterClientMinRounds 1 (triangleFactorFamily 1521) ∧
      waiterClientMinRounds 1 (triangleFactorFamily 1521) ≤ 7 * 1521 / 6 + 1524 * 1524 ∧
      ChooserDelays 2 (triangleFactorFamily 1521) 1774 := by
  have hWin := pickerWins_triangleFactorFamily_witness
  have hGe := waiterClientMinRounds_triangleFactorFamily_ge hWin
  have hLe := waiterClientMinRounds_triangleFactorFamily_le_add hWin
  have hDelay := chooserDelays_triangleFactorFamily (by decide : 0 < 1521) hWin
  norm_num at hDelay
  exact ⟨by decide, ⟨507, rfl⟩, hWin, hGe, hLe, hDelay⟩

end Papers.arxiv_2103_00066
