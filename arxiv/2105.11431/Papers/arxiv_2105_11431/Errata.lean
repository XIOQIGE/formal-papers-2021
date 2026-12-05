module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zur Luria, Michael Simkin, "A lower bound
   for the $n$-queens problem", arXiv:2105.11431 (v2), https://arxiv.org/abs/2105.11431.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11431.BalancedPositions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Note: Balanced-Band Inclusion Claim in `torus.tex`

Formal counterexamples and boundary note for the unlabelled balanced-set inclusion claim in
Luria and Simkin (`arXiv:2105.11431v2`, `torus.tex`, lines
`466-470, 479-487`):

* **Unlabelled balanced-band inclusion claim (`torus.tex:466-470, 479-487`)**: when `10 ∣ n`,
  every square in `balancedBandSet n` is balanced (`isBalanced_of_mem_balancedBandSet_of_dvd_ten`
  in `BalancedPositions`). When `10 ∤ n`, the off-by-one anti-diagonal band condition admits
  unbalanced squares: `erratum_balancedBandSet_n15` exhibits `(9, 6)` (1-indexed `(10, 7)`) in
  `balancedBandSet 15` with `¬IsBalanced 15 (9, 6)`, and `erratum_balancedBandSet_family`
  generalizes this to `n = 10 * k + 5` for every `k ≥ 1`. Centering the anti-diagonal band at
  `n + 1` via `BalancedPositions.repairedBalancedSet` resolves this discrepancy for all `n`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_11431

/-! ### Formalization Note: Balanced-Band Set Inclusion (`torus.tex:466-470, 479-487`) -/

/-- For `k ≥ 1`, `n = 10 * k + 5`, and `p = (6 * k + 3, 5 * k + 1)` (1-indexed
`(6 * k + 4, 5 * k + 2)`), `p` lies in `balancedBandSet n` while `(farDiag1 p).card = k`, so `p`
is not balanced. -/
theorem erratum_balancedBandSet_family {k : ℕ} (hk : 1 ≤ k) :
    let n : ℕ := 10 * k + 5
    let p : Board n := (⟨6 * k + 3, by omega⟩, ⟨5 * k + 1, by omega⟩)
    p ∈ balancedBandSet n ∧ ¬IsBalanced n p := by
  intro n p
  have hmem : p ∈ balancedBandSet n := by
    rw [mem_balancedBandSet_iff]
    have hp1 : (p.1 : ℝ) = 6 * (k : ℝ) + 3 := by dsimp [p]; push_cast; ring
    have hp2 : (p.2 : ℝ) = 5 * (k : ℝ) + 1 := by dsimp [p]; push_cast; ring
    have hn_real : (n : ℝ) = 10 * (k : ℝ) + 5 := by dsimp [n]; push_cast; ring
    rw [hp1, hp2, hn_real]
    constructor
    · rintro ⟨h1, _⟩; linarith
    · rintro ⟨_, h2⟩; linarith
  have hcard_int : ((farDiag1 p).card : ℤ) = (k : ℤ) := by
    rw [card_farDiag1]
    have hp1 : (p.1 : ℤ) = 6 * (k : ℤ) + 3 := by dsimp [p]
    have hp2 : (p.2 : ℤ) = 5 * (k : ℤ) + 1 := by dsimp [p]
    have hn_int : (n : ℤ) = 10 * (k : ℤ) + 5 := by dsimp [n]
    rw [hp1, hp2, hn_int]
    have hsimp : (6 * (k : ℤ) + 3) + (5 * (k : ℤ) + 1) - (10 * (k : ℤ) + 5 - 1) = (k : ℤ) := by
      ring
    rw [hsimp, abs_of_nonneg (Int.natCast_nonneg k)]
  have hcard : (farDiag1 p).card = k := by exact_mod_cast hcard_int
  have hnotbal : ¬IsBalanced n p := by
    rw [isBalanced_iff, hcard]
    rintro ⟨h1, _⟩
    have hn_real : (n : ℝ) = 10 * (k : ℝ) + 5 := by dsimp [n]; push_cast; ring
    rw [hn_real] at h1
    linarith
  exact ⟨hmem, hnotbal⟩

/-- Concrete counterexample on `n = 15`: `(9, 6)` (1-indexed `(10, 7)`) lies in
`balancedBandSet 15` with `(farDiag1 ((9 : Fin 15), (6 : Fin 15))).card = 1 < 15 / 10`, so
`¬IsBalanced 15 (9, 6)`. -/
theorem erratum_balancedBandSet_n15 :
    (9, 6) ∈ balancedBandSet 15 ∧ ¬IsBalanced 15 (9, 6) ∧
      (farDiag1 ((9 : Fin 15), (6 : Fin 15))).card = 1 := by
  have hfam := erratum_balancedBandSet_family (k := 1) le_rfl
  refine ⟨hfam.1, hfam.2, ?_⟩
  have hcard_int : ((farDiag1 ((9 : Fin 15), (6 : Fin 15))).card : ℤ) = 1 := by
    rw [card_farDiag1]
    norm_num
  exact_mod_cast hcard_int

end Papers.arxiv_2105_11431
