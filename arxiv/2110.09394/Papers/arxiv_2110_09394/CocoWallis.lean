module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephane Ouvry, Alexios P. Polychronakos,
   "Signed area enumeration for lattice walks", arXiv:2110.09394 (v3),
   https://arxiv.org/abs/2110.09394, DOI: https://doi.org/10.48550/arXiv.2110.09394. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wallis Upper Bound for Squared Central Binomial Coefficients

Sharp Wallis upper bound (`OuvryPolychronakos.tex:384`) for the squared central binomial
coefficient `((2 * n).choose n)^2` in Ouvry--Polychronakos (*Signed area enumeration for lattice
walks*, `arXiv:2110.09394v3`), proved under standard Lean axioms:

* `centralBinom_sq_lt_sixteen_pow_div_pi_mul`: for all `n ≥ 1`,
  `((2 * n).choose n : ℝ)^2 < 16^n / (π * n)` (noting the printed `>` at
  `OuvryPolychronakos.tex:384`).
-/

public section

namespace Papers.arxiv_2110_09394

/-- Sharp Wallis upper bound on the squared central binomial coefficient (`n ≥ 1`):
`((2 * n).choose n : ℝ)^2 < 16^n / (π * n)` (note the true inequality is `<`, whereas
`OuvryPolychronakos.tex:384` prints `>`). -/
theorem centralBinom_sq_lt_sixteen_pow_div_pi_mul {n : ℕ} (hn : 1 ≤ n) :
    (((2 * n).choose n : ℝ) ^ 2) < 16 ^ n / (Real.pi * n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hcb_pos : (0 : ℝ) < (2 * n).choose n := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hfac_ne : (Nat.factorial n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcomb : (Nat.factorial (2 * n) : ℝ) =
      ((2 * n).choose n : ℝ) * (Nat.factorial n : ℝ) ^ 2 := by
    have hnat :
        (2 * n).choose n * Nat.factorial n * Nat.factorial (2 * n - n) = Nat.factorial (2 * n) :=
      Nat.choose_mul_factorial_mul_factorial (by omega)
    rw [show 2 * n - n = n by omega] at hnat
    have hreal :
        ((2 * n).choose n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) =
          (Nat.factorial (2 * n) : ℝ) := by
      exact_mod_cast hnat
    linarith [show ((2 * n).choose n : ℝ) * (Nat.factorial n : ℝ) ^ 2 =
      ((2 * n).choose n : ℝ) * (Nat.factorial n : ℝ) * (Nat.factorial n : ℝ) by ring]
  have hW : Real.Wallis.W n = 16 ^ n / (((2 * n).choose n : ℝ) ^ 2 * (2 * n + 1)) := by
    rw [Real.Wallis.W_eq_factorial_ratio n, hcomb,
      show (2 : ℝ) ^ (4 * n) = (16 : ℝ) ^ n by rw [pow_mul]; norm_num]
    field_simp
  have hle := Real.Wallis.le_W n
  rw [hW, le_div_iff₀ (by positivity)] at hle
  have hcmp : (n : ℝ) < (2 * n + 1) * (((2 : ℝ) * n + 1) / (2 * n + 2) / 2) := by
    rw [div_div, mul_div_assoc', lt_div_iff₀ (by positivity)]
    nlinarith
  have hcb_sq_pos : 0 < ((2 * n).choose n : ℝ) ^ 2 := pow_pos hcb_pos 2
  have hmul := mul_lt_mul_of_pos_left hcmp (mul_pos hcb_sq_pos Real.pi_pos)
  rw [show (((2 * n).choose n : ℝ) ^ 2 * Real.pi) * n =
      (((2 * n).choose n : ℝ) ^ 2) * (Real.pi * n) by ring,
    show (((2 * n).choose n : ℝ) ^ 2 * Real.pi) *
        ((2 * n + 1) * (((2 : ℝ) * n + 1) / (2 * n + 2) / 2)) =
      ((2 * n + 1) / (2 * n + 2) * (Real.pi / 2)) *
        (((2 * n).choose n : ℝ) ^ 2 * (2 * n + 1)) by ring] at hmul
  exact (lt_div_iff₀ (mul_pos Real.pi_pos hn_pos)).mpr (lt_of_lt_of_le hmul hle)

end Papers.arxiv_2110_09394
