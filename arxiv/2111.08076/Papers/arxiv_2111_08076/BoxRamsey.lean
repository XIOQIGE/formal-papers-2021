module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel A. Espinosa-García, Amanda
   Montejano, Edgardo Roldán-Pensado, J. David Suárez, "Sidon-Ramsey and $B_{h}$-Ramsey
   numbers", arXiv:2111.08076, https://arxiv.org/abs/2111.08076. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08076.BoxDensity
public import Papers.arxiv_2111_08076.BoxLargeDensity
public import Papers.arxiv_2111_08076.IntervalRamsey

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Dimensional Box $B_h$-Ramsey Theorems and Two-Sided Box Bounds

This module formalizes higher-dimensional integer-box density and Ramsey bounds from Section 3 of
`arXiv:2111.08076v2` in `namespace Papers.arxiv_2111_08076`. The sharp Baker–Harman–Pintz
($c = 21 / 40 = 0.525$) upper and two-sided Ramsey bounds `boxBhRamsey_upper_bound`,
`boxBhRamsey_bounds`, `boxSidonRamsey_symm_bounds`, `boxSidonRamsey_bounds`,
`boxBhRamsey_symm_bounds`, and `boxBhRamsey_symm_bounds_large` use
`PaperLib.Nat.baker_harman_pintz_short_interval_primes`; all other declarations in this
module—including all two-sided box density bounds, the lower-bound function
$\gamma_h(n_1, \dots, n_d)$, the general box Ramsey lower bound `boxBhRamsey_lower_bound`, the
large-$h$ `boxBhRamsey` lower-bound corollaries, all `*_standard` Heath–Brown
$\theta \in (7 / 12, 1]$ Ramsey bounds, and the concrete intended-domain joint-satisfiability
witnesses—are proved under standard Lean axioms.

## Main declarations

* `maxSidonCardBox_ge_sub_rpow`, `maxSidonCardBox_ge_one_sub_mul_sqrt`,
  `maxSidonCardBox_two_sided`, `maxSidonCardBox_symm_two_sided`:
  two-sided asymmetric and symmetric box Sidon density bounds.
* `maxBhCardBox_ge_sub_rpow`, `maxBhCardBox_ge_one_sub_mul_rpow`, `maxBhCardBox_symm_two_sided`:
  two-sided symmetric box $B_h$ density bounds.
* `boxGammaLower`, `boxGammaLower_even`, `boxGammaLower_odd`, `boxGammaLower_two`,
  `boxGammaLower_symm`, `boxBhRamsey_lower_bound`:
  $\gamma_h(n_1, \dots, n_d)$ and the general lower bound
  $\gamma_h(n_1, \dots, n_d) \le \mathrm{br}_h(n_1, \dots, n_d)$ under standard Lean axioms.
* `boxBhRamsey_upper_bound_standard`, `boxBhRamsey_bounds_standard`,
  `boxSidonRamsey_symm_bounds_standard`, `boxSidonRamsey_bounds_standard`,
  `boxBhRamsey_symm_bounds_standard`:
  two-sided box Ramsey bounds and symmetric/Sidon specializations under standard Lean axioms for
  every Heath–Brown exponent $\theta \in (7 / 12, 1]$.
* `boxBhRamsey_upper_bound`, `boxBhRamsey_bounds`, `boxSidonRamsey_symm_bounds`,
  `boxSidonRamsey_bounds`, `boxBhRamsey_symm_bounds`:
  sharp two-sided box Ramsey bounds and symmetric/Sidon specializations at the
  Baker–Harman–Pintz exponent $c = 21 / 40 = 0.525$.
* `boxBhRamsey_lower_bound_large_enclosing`, `boxBhRamsey_lower_bound_large_near_symm`,
  `boxBhRamsey_symm_lower_bound_large`, `boxBhRamsey_symm_bounds_large_standard`,
  `boxBhRamsey_symm_bounds_large`:
  large-$h$ `boxBhRamsey` lower and two-sided bounds via Equation (11).
* `example_asymmetric_box_cutoff_eq_one`, `example_nondegenerate_box_witness`:
  concrete non-symmetric higher-dimensional witnesses verifying nontrivial `boxCutoffIdx = 1` and
  joint satisfiability of the box hypotheses.

## Source correspondence

In `elbueno3107.tex` (`arXiv:2111.08076v2`, Section 3):
* Lines 224–254: `maxSidonCardBox_symm_two_sided` (Equation (6)),
  `maxSidonCardBox_two_sided` (Equation (8)),
  `maxBhCardBox_symm_two_sided` (Equation (10)).
* Lines 367–380 (Theorem 6): `boxGammaLower`, `boxBhRamsey_lower_bound`,
  `boxBhRamsey_upper_bound_standard`, `boxBhRamsey_bounds_standard`,
  `boxBhRamsey_upper_bound`, `boxBhRamsey_bounds`.
* Lines 360, 385: `boxBhRamsey_lower_bound_large_enclosing`,
  `boxBhRamsey_lower_bound_large_near_symm`, `boxBhRamsey_symm_lower_bound_large`,
  `boxBhRamsey_symm_bounds_large_standard`, `boxBhRamsey_symm_bounds_large`.
* Lines 386–402: `boxSidonRamsey_symm_bounds_standard` & `boxSidonRamsey_symm_bounds`
  (Equation (13)), `boxSidonRamsey_bounds_standard` & `boxSidonRamsey_bounds`
  (Equation (14)), `boxBhRamsey_symm_bounds_standard` & `boxBhRamsey_symm_bounds`
  (Equation (15)).

## Formalization notes

None.
-/

public section

open Finset Function

namespace Papers.arxiv_2111_08076

section RpowHelpers

private lemma natCast_pow_rpow {m d : ℕ} {a : ℝ} :
    (((m ^ d : ℕ) : ℝ)) ^ a = (m : ℝ) ^ ((d : ℝ) * a) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg m)]

private lemma prod_const_rpow {d m : ℕ} {a : ℝ} :
    (∏ _j : Fin d, m : ℝ) ^ a = (m : ℝ) ^ ((d : ℝ) * a) := by
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast natCast_pow_rpow (m := m) (d := d) (a := a)

end RpowHelpers

/-! ### 1. Two-Sided Box Density Bounds -/

section Table2LowerAndTwoSided

/-- Quantitative Sidon density lower bound in a $d$-dimensional integer box:
$N^{1 / 2} - C \, N^{1 / 3} \le F_2(n_1, \dots, n_d)$ whenever `∀ j, 1 ≤ n j`. -/
theorem maxSidonCardBox_ge_sub_rpow {d : ℕ} :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) →
      (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) - C * (∏ j, n j : ℝ) ^ (1 / 3 : ℝ) ≤
        (maxBhCardBox 2 n : ℝ) := by
  obtain ⟨C, hC, hsub⟩ := exists_maxSidonCardIcc_ge_sqrt_sub
  refine ⟨C, hC, fun n hpos ↦ ?_⟩
  have hN1 : 1 ≤ ∏ j, n j := Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hpos j)
  have h1 := hsub (∏ j, n j) hN1
  rw [Nat.cast_prod] at h1
  have h2 : (PaperLib.Int.maxSidonCardIcc (∏ j, n j) : ℝ) ≤ (maxBhCardBox 2 n : ℝ) := by
    exact_mod_cast (maxBhCardIcc_two_eq (∏ j, n j) ▸ maxBhCardIcc_le_maxBhCardBox hpos)
  exact h1.trans h2

/-- Asymptotic box Sidon lower bound $(1 - \varepsilon) N^{1 / 2} \le F_2(n_1, \dots, n_d)$. -/
theorem maxSidonCardBox_ge_one_sub_mul_sqrt {d : ℕ} :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → N₀ ≤ ∏ j, n j →
      (1 - ε) * (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) ≤ (maxBhCardBox 2 n : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_maxSidonCardIcc_ge_one_sub_mul_sqrt ε hε
  refine ⟨N₀, fun n hpos hN ↦ ?_⟩
  have h1 := hN₀ (∏ j, n j) hN
  rw [Nat.cast_prod] at h1
  have h2 : (PaperLib.Int.maxSidonCardIcc (∏ j, n j) : ℝ) ≤ (maxBhCardBox 2 n : ℝ) := by
    exact_mod_cast (maxBhCardIcc_two_eq (∏ j, n j) ▸ maxBhCardIcc_le_maxBhCardBox hpos)
  exact h1.trans h2

/-- Two-sided asymmetric box Sidon asymptotic bounds:
$N^{1 / 2} (1 - o(1)) \le F_2(n_1, \dots, n_d) \le N^{1 / 2} (1 + C \, \mathrm{err}_2(n))$. -/
theorem maxSidonCardBox_two_sided {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → N₀ ≤ ∏ j, n j →
        (1 - ε) * (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) ≤ (maxBhCardBox 2 n : ℝ)) ∧
      (∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
        (maxBhCardBox 2 n : ℝ) ≤
          (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) * (1 + C * boxAsymmetryTerm 2 n)) := by
  obtain ⟨C, hC, hub⟩ := maxSidonCardBox_le_cilleruelo hd
  exact ⟨C, hC, maxSidonCardBox_ge_one_sub_mul_sqrt, hub⟩

/-- Two-sided symmetric box Sidon asymptotic bounds:
$m^{d / 2} (1 - o(1)) \le F_2(m, \dots, m) \le m^{d / 2} + C \, m^{d^2 / (2 d + 2)}$. -/
theorem maxSidonCardBox_symm_two_sided {d : ℕ} (hd : 1 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
        (1 - ε) * (m : ℝ) ^ ((d : ℝ) / 2) ≤ (maxBhCardBox 2 (fun _ : Fin d ↦ m) : ℝ)) ∧
      (∀ m : ℕ, 1 ≤ m →
        (m : ℝ) ^ ((d : ℝ) / 2) - C₁ * (m : ℝ) ^ ((d : ℝ) / 3) ≤
          (maxBhCardBox 2 (fun _ : Fin d ↦ m) : ℝ) ∧
        (maxBhCardBox 2 (fun _ : Fin d ↦ m) : ℝ) ≤
          (m : ℝ) ^ ((d : ℝ) / 2) +
            C₂ * (m : ℝ) ^ ((d : ℝ) ^ 2 / (2 * (d : ℝ) + 2))) := by
  obtain ⟨C₁, hC₁, hlo⟩ := maxSidonCardBox_ge_sub_rpow (d := d)
  obtain ⟨C₂, hC₂, hub⟩ := maxSidonCardBox_symm_le_lindstrom hd
  refine ⟨C₁, C₂, hC₁, hC₂, fun ε hε ↦ ?_, fun m hm ↦ ⟨?_, hub m hm⟩⟩
  · obtain ⟨N₀, hN₀⟩ := maxSidonCardBox_ge_one_sub_mul_sqrt (d := d) ε hε
    refine ⟨N₀ + 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hN_ge : N₀ ≤ ∏ _j : Fin d, m := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (by omega : N₀ ≤ m).trans (Nat.le_self_pow (by omega) m)
    have hbound := hN₀ (fun _ : Fin d ↦ m) (fun _ ↦ hm1) hN_ge
    rwa [prod_const_rpow, mul_one_div] at hbound
  · have hbound := hlo (fun _ : Fin d ↦ m) (fun _ ↦ hm)
    rwa [prod_const_rpow, prod_const_rpow, mul_one_div, mul_one_div] at hbound

/-- Quantitative $B_h$ density lower bound in a $d$-dimensional integer box:
$N^{1 / h} - C \, N^{(2 / 3) / h} \le F_h(n_1, \dots, n_d)$ for `2 ≤ h` and `∀ j, 1 ≤ n j`. -/
theorem maxBhCardBox_ge_sub_rpow {d h : ℕ} (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) →
      (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) - C * (∏ j, n j : ℝ) ^ ((2 / 3 : ℝ) / (h : ℝ)) ≤
        (maxBhCardBox h n : ℝ) := by
  obtain ⟨C, hC, hsub⟩ := exists_maxBhCardIcc_ge_sub_rpow hh
  refine ⟨C, hC, fun n hpos ↦ ?_⟩
  have h1 := hsub (∏ j, n j) (Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hpos j))
  rw [Nat.cast_prod] at h1
  have h2 : (maxBhCardIcc h (∏ j, n j) : ℝ) ≤ (maxBhCardBox h n : ℝ) := by
    exact_mod_cast maxBhCardIcc_le_maxBhCardBox hpos
  exact h1.trans h2

/-- Asymptotic box $B_h$ lower bound $(1 - \varepsilon) N^{1 / h} \le F_h(n_1, \dots, n_d)$. -/
theorem maxBhCardBox_ge_one_sub_mul_rpow {d h : ℕ} (hh : 2 ≤ h) :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → N₀ ≤ ∏ j, n j →
      (1 - ε) * (∏ j, n j : ℝ) ^ (1 / (h : ℝ)) ≤ (maxBhCardBox h n : ℝ) := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_maxBhCardIcc_ge_one_sub_mul_rpow hh ε hε
  refine ⟨N₀, fun n hpos hN ↦ ?_⟩
  have h1 := hN₀ (∏ j, n j) hN
  rw [Nat.cast_prod] at h1
  have h2 : (maxBhCardIcc h (∏ j, n j) : ℝ) ≤ (maxBhCardBox h n : ℝ) := by
    exact_mod_cast maxBhCardIcc_le_maxBhCardBox hpos
  exact h1.trans h2

/-- Two-sided symmetric box $B_h$ asymptotic bounds:
$(1 - o(1)) m^{d / h} \le F_h(m, \dots, m) \le
\mathrm{boxBhLeadFactor}(d, h) \, m^{d / h} + C \, m^{d^2 / (h (d + 1))}$. -/
theorem maxBhCardBox_symm_two_sided {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 ≤ C₂ ∧
      (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ m : ℕ, M₀ ≤ m →
        (1 - ε) * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) ≤ (maxBhCardBox h (fun _ : Fin d ↦ m) : ℝ)) ∧
      (∀ m : ℕ, 1 ≤ m →
        (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) - C₁ * (m : ℝ) ^ ((2 / 3 : ℝ) * (d : ℝ) / (h : ℝ)) ≤
          (maxBhCardBox h (fun _ : Fin d ↦ m) : ℝ) ∧
        (maxBhCardBox h (fun _ : Fin d ↦ m) : ℝ) ≤
          boxBhLeadFactor d h * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
            C₂ * (m : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1)))) := by
  obtain ⟨C₁, hC₁, hlo⟩ := maxBhCardBox_ge_sub_rpow (d := d) hh
  obtain ⟨C₂, hC₂, hub⟩ := maxBhCardBox_symm_le_rackhamSarka hd hh
  refine ⟨C₁, C₂, hC₁, hC₂, fun ε hε ↦ ?_, fun m hm ↦ ⟨?_, hub m hm⟩⟩
  · obtain ⟨N₀, hN₀⟩ := maxBhCardBox_ge_one_sub_mul_rpow (d := d) hh ε hε
    refine ⟨N₀ + 1, fun m hm ↦ ?_⟩
    have hm1 : 1 ≤ m := by omega
    have hN_ge : N₀ ≤ ∏ _j : Fin d, m := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (by omega : N₀ ≤ m).trans (Nat.le_self_pow (by omega) m)
    have hbound := hN₀ (fun _ : Fin d ↦ m) (fun _ ↦ hm1) hN_ge
    rwa [prod_const_rpow, mul_one_div] at hbound
  · have hbound := hlo (fun _ : Fin d ↦ m) (fun _ ↦ hm)
    rwa [prod_const_rpow, prod_const_rpow, mul_one_div,
      show (d : ℝ) * ((2 / 3 : ℝ) / (h : ℝ)) = (2 / 3 : ℝ) * (d : ℝ) / (h : ℝ) by ring] at hbound

end Table2LowerAndTwoSided

/-! ### 2. Box Ramsey Lower Bound $\gamma_h$ -/

section BoxGammaLower

/-- The higher-dimensional box $B_h$-Ramsey lower-bound function $\gamma_h(n_1, \dots, n_d)$:
`(∏ j, n j)^((h - 1) / h) / boxBhLeadFactor d h * (1 - C * boxAsymmetryTerm h n)`. -/
noncomputable def boxGammaLower {d : ℕ} (h : ℕ) (C : ℝ) (n : Fin d → ℕ) : ℝ :=
  (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) / boxBhLeadFactor d h *
    (1 - C * boxAsymmetryTerm h n)

theorem boxGammaLower_def {d : ℕ} (h : ℕ) (C : ℝ) (n : Fin d → ℕ) :
    boxGammaLower h C n =
      (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) / boxBhLeadFactor d h *
        (1 - C * boxAsymmetryTerm h n) := by rfl

theorem boxGammaLower_even {d t : ℕ} (C : ℝ) (n : Fin d → ℕ) :
    boxGammaLower (2 * t) C n =
      (∏ j, n j : ℝ) ^ ((((2 * t : ℕ) : ℝ) - 1) / ((2 * t : ℕ) : ℝ)) /
        ((t.factorial : ℝ) ^ (2 / ((2 * t : ℕ) : ℝ)) * (t : ℝ) ^ ((d : ℝ) / ((2 * t : ℕ) : ℝ))) *
        (1 - C * boxAsymmetryTerm (2 * t) n) := by
  rw [boxGammaLower_def, boxBhLeadFactor_even]

theorem boxGammaLower_odd {d t : ℕ} (ht : 1 ≤ t) (C : ℝ) (n : Fin d → ℕ) :
    boxGammaLower (2 * t - 1) C n =
      (∏ j, n j : ℝ) ^ ((((2 * t - 1 : ℕ) : ℝ) - 1) / ((2 * t - 1 : ℕ) : ℝ)) /
        ((t.factorial : ℝ) ^ (2 / ((2 * t - 1 : ℕ) : ℝ)) *
          (t : ℝ) ^ (((d : ℝ) - 1) / ((2 * t - 1 : ℕ) : ℝ))) *
        (1 - C * boxAsymmetryTerm (2 * t - 1) n) := by
  rw [boxGammaLower_def, boxBhLeadFactor_odd ht]

@[simp]
theorem boxGammaLower_two {d : ℕ} (C : ℝ) (n : Fin d → ℕ) :
    boxGammaLower 2 C n =
      (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) * (1 - C * boxAsymmetryTerm 2 n) := by
  rw [boxGammaLower_def, boxBhLeadFactor_two, div_one]
  norm_num

theorem boxGammaLower_symm {d h m : ℕ} (hd : 1 ≤ d) (hh : 1 ≤ h) (hm : 1 ≤ m) (C : ℝ) :
    boxGammaLower h C (fun _ : Fin d ↦ m) =
      ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
        C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
          (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) / boxBhLeadFactor d h := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [boxGammaLower_def, prod_const_rpow, boxAsymmetryTerm_const hd hh hm]
  have hmul_pow :
      (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) *
        (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1))) =
      (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
        (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1))) := by
    rw [← Real.rpow_add hm_pos, sub_eq_add_neg]; ring_nf
  rw [div_mul_eq_mul_div, mul_sub_left_distrib, mul_one,
    show (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) *
        (C * (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) =
      C * ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) *
        (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) by ring,
    hmul_pow]

/-- Box $B_h$-Ramsey lower bound proved under standard Lean axioms:
for `1 ≤ d` and `2 ≤ h`, there exists `C ≥ 0` depending only on `d` and `h` such that
`boxGammaLower h C n ≤ boxBhRamsey h n` for every monotone positive box `n : Fin d → ℕ`. -/
theorem boxBhRamsey_lower_bound {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      boxGammaLower h C n ≤ (boxBhRamsey h n : ℝ) := by
  obtain ⟨C₀, hC₀, hF⟩ := maxBhCardBox_le_boxBhLeadFactor hd hh
  let L : ℝ := boxBhLeadFactor d h
  have hL_pos : 0 < L := boxBhLeadFactor_pos hh
  let C : ℝ := C₀ + L
  have hC0 : 0 ≤ C := add_nonneg hC₀ hL_pos.le
  refine ⟨C, hC0, fun n hpos hmono ↦ ?_⟩
  let N : ℝ := (∏ j, n j : ℝ)
  let M : ℝ := boxAsymmetryTerm h n
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ ((∏ j, n j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hpos j)
    simpa [N, Nat.cast_prod] using h1
  have hN_pos : 0 < N := by linarith
  have hM0 : 0 ≤ M := boxAsymmetryTerm_nonneg h n
  have hbr_nonneg : (0 : ℝ) ≤ (boxBhRamsey h n : ℝ) := Nat.cast_nonneg _
  by_cases hneg : 1 - C * M ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (Real.rpow_nonneg hN_pos.le _) hL_pos.le) hneg).trans hbr_nonneg
  · have hpig : N ≤ ((boxBhRamsey h n : ℝ) + 1) * (maxBhCardBox h n : ℝ) := by
      have h1 : ((∏ j, n j : ℕ) : ℝ) ≤ ((boxBhRamsey h n : ℝ) + 1) * (maxBhCardBox h n : ℝ) := by
        exact_mod_cast prod_le_succ_boxBhRamsey_mul_maxBhCardBox h n
      simpa [N, Nat.cast_prod] using h1
    have hF_ub : (maxBhCardBox h n : ℝ) ≤ L * N ^ (1 / (h : ℝ)) * (1 + C₀ * M) :=
      hF n hpos hmono
    have hprod_ub : N ≤ ((boxBhRamsey h n : ℝ) + 1) * (L * N ^ (1 / (h : ℝ)) * (1 + C₀ * M)) :=
      hpig.trans (mul_le_mul_of_nonneg_left hF_ub (by positivity))
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hN_split : N = N ^ (((h : ℝ) - 1) / (h : ℝ)) * N ^ (1 / (h : ℝ)) := by
      rw [← Real.rpow_add hN_pos, show (((h : ℝ) - 1) / (h : ℝ)) + (1 / (h : ℝ)) = 1 by
        field_simp [hh_pos.ne']; ring, Real.rpow_one]
    have hred1 : N ^ (((h : ℝ) - 1) / (h : ℝ)) ≤
        ((boxBhRamsey h n : ℝ) + 1) * (L * (1 + C₀ * M)) := by
      have h1 : N ^ (((h : ℝ) - 1) / (h : ℝ)) * N ^ (1 / (h : ℝ)) ≤
          (((boxBhRamsey h n : ℝ) + 1) * (L * (1 + C₀ * M))) * N ^ (1 / (h : ℝ)) := by
        calc
          N ^ (((h : ℝ) - 1) / (h : ℝ)) * N ^ (1 / (h : ℝ)) = N := hN_split.symm
          _ ≤ ((boxBhRamsey h n : ℝ) + 1) * (L * N ^ (1 / (h : ℝ)) * (1 + C₀ * M)) := hprod_ub
          _ = (((boxBhRamsey h n : ℝ) + 1) * (L * (1 + C₀ * M))) * N ^ (1 / (h : ℝ)) := by ring
      exact le_of_mul_le_mul_right h1 (Real.rpow_pos_of_pos hN_pos _)
    have h1CM_pos : 0 < 1 + C₀ * M := by positivity
    have hred2 : N ^ (((h : ℝ) - 1) / (h : ℝ)) / L * (1 / (1 + C₀ * M)) ≤
        (boxBhRamsey h n : ℝ) + 1 := by
      have hdiv := (div_le_iff₀ (mul_pos hL_pos h1CM_pos)).mpr hred1
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hdiv
    have hinv_le : 1 - C₀ * M ≤ 1 / (1 + C₀ * M) := by
      rw [le_div_iff₀ h1CM_pos]
      linarith [sq_nonneg (C₀ * M), show (1 - C₀ * M) * (1 + C₀ * M) = 1 - (C₀ * M) ^ 2 by ring]
    have hmain : N ^ (((h : ℝ) - 1) / (h : ℝ)) / L * (1 - C₀ * M) ≤
        (boxBhRamsey h n : ℝ) + 1 :=
      (mul_le_mul_of_nonneg_left hinv_le
        (div_nonneg (Real.rpow_nonneg hN_pos.le _) hL_pos.le)).trans hred2
    have hM_inv : 1 / N ^ (1 / (h : ℝ)) ≤ M :=
      inv_prod_rpow_le_boxAsymmetryTerm hd (by omega) hpos
    have hh2_r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hpow_ge1 : 1 ≤ N ^ (((h : ℝ) - 2) / (h : ℝ)) :=
      Real.one_le_rpow hN1 (div_nonneg (by linarith) hh_pos.le)
    have hN_sub : N ^ (((h : ℝ) - 1) / (h : ℝ)) * (1 / N ^ (1 / (h : ℝ))) =
        N ^ (((h : ℝ) - 2) / (h : ℝ)) := by
      rw [one_div, ← Real.rpow_neg hN_pos.le, ← Real.rpow_add hN_pos]
      congr 1; field_simp [hh_pos.ne']; ring
    have hLM_ge1 : 1 ≤ (N ^ (((h : ℝ) - 1) / (h : ℝ)) / L) * (L * M) := by
      calc
        1 ≤ N ^ (((h : ℝ) - 2) / (h : ℝ)) := hpow_ge1
        _ = N ^ (((h : ℝ) - 1) / (h : ℝ)) * (1 / N ^ (1 / (h : ℝ))) := hN_sub.symm
        _ ≤ N ^ (((h : ℝ) - 1) / (h : ℝ)) * M :=
            mul_le_mul_of_nonneg_left hM_inv (Real.rpow_nonneg hN_pos.le _)
        _ = (N ^ (((h : ℝ) - 1) / (h : ℝ)) / L) * (L * M) := by
            field_simp [hL_pos.ne']
    have hgamma_eq : boxGammaLower h C n =
        N ^ (((h : ℝ) - 1) / (h : ℝ)) / L * (1 - C₀ * M) -
          (N ^ (((h : ℝ) - 1) / (h : ℝ)) / L) * (L * M) := by
      rw [boxGammaLower_def]; dsimp only [N, L, M, C]; ring
    linarith

end BoxGammaLower

/-! ### 3. Box Ramsey Upper Bounds and Symmetric/Sidon Specializations -/

section BoxRamseyUpper

private lemma pow_add_le_add_mul_three_pow {z δ : ℝ} (hz : 0 ≤ z) (hδ0 : 0 ≤ δ) (hδz : δ ≤ z) :
    ∀ n : ℕ, (z + δ) ^ n ≤ z ^ n + (3 ^ n : ℝ) * z ^ (n - 1) * δ := by
  intro n
  induction n with
  | zero => simp [hδ0]
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp; linarith
    · have hzm_eq : z ^ m = z * z ^ (m - 1) := by
        cases m with | zero => omega | succ k => simp [pow_succ']
      have h1_le_3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hδ_le_z : (3 : ℝ) ^ m * z ^ (m - 1) * δ ^ 2 ≤ (3 : ℝ) ^ m * z ^ m * δ := by
        calc
          (3 : ℝ) ^ m * z ^ (m - 1) * δ ^ 2
              = (3 : ℝ) ^ m * (z ^ (m - 1) * δ) * δ := by ring
          _ ≤ (3 : ℝ) ^ m * (z ^ (m - 1) * δ) * z :=
              mul_le_mul_of_nonneg_left hδz (by positivity)
          _ = (3 : ℝ) ^ m * (z * z ^ (m - 1)) * δ := by ring
          _ = (3 : ℝ) ^ m * z ^ m * δ := by rw [← hzm_eq]
      have hmul : (z + δ) ^ (m + 1) ≤ (z ^ m + (3 ^ m : ℝ) * z ^ (m - 1) * δ) * (z + δ) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (add_nonneg hz hδ0)
      have hexp : (z ^ m + (3 ^ m : ℝ) * z ^ (m - 1) * δ) * (z + δ) =
          z ^ (m + 1) + (1 + (3 : ℝ) ^ m) * z ^ m * δ + (3 : ℝ) ^ m * z ^ (m - 1) * δ ^ 2 := by
        rw [pow_succ z m, hzm_eq]; ring
      have hcoef :
          (1 + (3 : ℝ) ^ m + (3 : ℝ) ^ m) * z ^ m * δ ≤ (3 : ℝ) ^ (m + 1) * z ^ m * δ := by
        have hc : 1 + (3 : ℝ) ^ m + (3 : ℝ) ^ m ≤ (3 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hz m)) hδ0
      rw [Nat.succ_sub_one]
      linarith

private lemma pow_add_ge_add_mul {z δ : ℝ} (hz : 0 ≤ z) (hδ : 0 ≤ δ) :
    ∀ n : ℕ, z ^ n + (n : ℝ) * z ^ (n - 1) * δ ≤ (z + δ) ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hzm_eq : z ^ m = z * z ^ (m - 1) := by
        cases m with | zero => omega | succ k => simp [pow_succ']
      have hmul : (z ^ m + (m : ℝ) * z ^ (m - 1) * δ) * (z + δ) ≤ (z + δ) ^ (m + 1) := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih (add_nonneg hz hδ)
      have hexp : (z ^ m + (m : ℝ) * z ^ (m - 1) * δ) * (z + δ) =
          z ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * z ^ m * δ + (m : ℝ) * z ^ (m - 1) * δ ^ 2 := by
        rw [pow_succ z m, hzm_eq]; push_cast; ring
      have hrem : 0 ≤ (m : ℝ) * z ^ (m - 1) * δ ^ 2 := by positivity
      rw [Nat.succ_sub_one]
      linarith

private lemma boxBhRamsey_upper_bound_of_bhRamseyNumber_lower {d h : ℕ} (hh : 2 ≤ h) {θ A : ℝ}
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1) (hA : 0 ≤ A)
    (hBR : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) - A * (k : ℝ) ^ (1 + θ / ((h : ℝ) - 1)) ≤
        (bhRamseyNumber h k : ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) →
      (boxBhRamsey h n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
          (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (h : ℝ))) := by
  let q : ℕ := h - 1
  have hq1 : 1 ≤ q := by omega
  have hhq : h = q + 1 := by omega
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hq_real : (q : ℝ) = (h : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hq1_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  let c : ℝ := (A * 9 + 2) / (h : ℝ)
  have hc_pos : 0 < c := by positivity
  let B₀ : ℝ := c * (3 : ℝ) ^ q
  have hB₀_pos : 0 < B₀ := by positivity
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  let M : ℝ := max 1 (max c (B₀ + 1))
  have hM1 : 1 ≤ M := le_max_left _ _
  let Z₀ : ℝ := max 2 (M ^ (1 / (1 - θ)))
  have hZ₀_ge2 : 2 ≤ Z₀ := le_max_left _ _
  let N₀ : ℝ := Z₀ ^ h
  let B : ℝ := max B₀ N₀
  have hB0 : 0 ≤ B := le_max_of_le_left hB₀_pos.le
  refine ⟨B, hB0, fun n hpos ↦ ?_⟩
  let N : ℝ := (∏ j, n j : ℝ)
  have hN1 : 1 ≤ N := by
    have h1 : (1 : ℝ) ≤ ((∏ j, n j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hpos j)
    simpa [N, Nat.cast_prod] using h1
  have hN_pos : 0 < N := by linarith
  have hexp_split : (((h : ℝ) - 1) / (h : ℝ)) + ((-1 + θ) / (h : ℝ)) =
      ((h : ℝ) - 2 + θ) / (h : ℝ) := by field_simp [hh_pos.ne']; ring
  have hsplit_pow :
      N ^ (((h : ℝ) - 1) / (h : ℝ)) * (1 + B * N ^ ((-1 + θ) / (h : ℝ))) =
        N ^ (((h : ℝ) - 1) / (h : ℝ)) + B * N ^ (((h : ℝ) - 2 + θ) / (h : ℝ)) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm _ B, mul_assoc, ← Real.rpow_add hN_pos, hexp_split]
  rw [hsplit_pow]
  rcases lt_or_ge N N₀ with hN_small | hN_big
  · have hbr_le_N : (boxBhRamsey h n : ℝ) ≤ N := by
      have h1 : (boxBhRamsey h n : ℝ) ≤ ((∏ j, n j : ℕ) : ℝ) := by
        exact_mod_cast boxBhRamsey_le_prod h n
      simpa [N, Nat.cast_prod] using h1
    have hpow_ge1 : 1 ≤ N ^ (((h : ℝ) - 2 + θ) / (h : ℝ)) := by
      refine Real.one_le_rpow hN1 (div_nonneg ?_ hh_pos.le)
      have hh2 : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      linarith
    have hN₀_le_B : N₀ ≤ B := le_max_right _ _
    have hbr_le_B : (boxBhRamsey h n : ℝ) ≤ B * N ^ (((h : ℝ) - 2 + θ) / (h : ℝ)) := by
      calc
        (boxBhRamsey h n : ℝ) ≤ N := hbr_le_N
        _ ≤ N₀ := hN_small.le
        _ ≤ B := hN₀_le_B
        _ ≤ B * N ^ (((h : ℝ) - 2 + θ) / (h : ℝ)) := le_mul_of_one_le_right hB0 hpow_ge1
    linarith [Real.rpow_nonneg hN_pos.le (((h : ℝ) - 1) / (h : ℝ))]
  · let z : ℝ := N ^ (1 / (h : ℝ))
    have hz_ge_Z₀ : Z₀ ≤ z := by
      have hr := Real.rpow_le_rpow (by positivity) hN_big (by positivity : 0 ≤ 1 / (h : ℝ))
      have hz₀ : (Z₀ ^ h) ^ (1 / (h : ℝ)) = Z₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_one_div_cancel hh_pos.ne',
          Real.rpow_one]
      exact hz₀ ▸ hr
    have hz_ge2 : 2 ≤ z := hZ₀_ge2.trans hz_ge_Z₀
    have hz_pos : 0 < z := by linarith
    have hz_pow_h : z ^ h = N := by
      dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        one_div_mul_cancel hh_pos.ne', Real.rpow_one]
    have hz_pow_q : z ^ q = N ^ (((h : ℝ) - 1) / (h : ℝ)) := by
      dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le, one_div_mul_eq_div, hq_real]
    have hz_1θ : M ≤ z ^ (1 - θ) := by
      have hr := Real.rpow_le_rpow (by positivity) ((le_max_right 2 _).trans hz_ge_Z₀) h1θ_pos.le
      have hM : (M ^ (1 / (1 - θ))) ^ (1 - θ) = M := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ_pos.ne', Real.rpow_one]
      exact hM ▸ hr
    have hM_mul : M * z ^ θ ≤ z := calc
      M * z ^ θ ≤ z ^ (1 - θ) * z ^ θ := mul_le_mul_of_nonneg_right hz_1θ (by positivity)
      _ = z := by rw [← Real.rpow_add hz_pos, sub_add_cancel, Real.rpow_one]
    let δ : ℝ := c * z ^ θ
    have hδ_pos : 0 < δ := by positivity
    have hc_le_M : c ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hB₀1_le_M : B₀ + 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have hδ_le_z : δ ≤ z := (mul_le_mul_of_nonneg_right hc_le_M (by positivity)).trans hM_mul
    let x : ℝ := (z + δ) ^ q
    have hx_ge_1 : 1 ≤ x := one_le_pow₀ (by linarith)
    have hx_le : x ≤ z ^ q + B₀ * z ^ (((q : ℝ) - 1) + θ) := by
      have hpow := pow_add_le_add_mul_three_pow hz_pos.le hδ_pos.le hδ_le_z q
      have hz_q1 : z ^ (q - 1) * δ = c * z ^ (((q : ℝ) - 1) + θ) := by
        rw [← Real.rpow_natCast z (q - 1), Nat.cast_sub hq1, Nat.cast_one]
        dsimp [δ]
        rw [show z ^ ((q : ℝ) - 1) * (c * z ^ θ) = c * (z ^ ((q : ℝ) - 1) * z ^ θ) by ring,
          ← Real.rpow_add hz_pos]
      rw [mul_assoc, hz_q1] at hpow
      linarith [hpow, show (3 : ℝ) ^ q * (c * z ^ (((q : ℝ) - 1) + θ)) =
        B₀ * z ^ (((q : ℝ) - 1) + θ) by dsimp [B₀]; ring]
    have hB₀1_mul : B₀ * z ^ (((q : ℝ) - 1) + θ) + 1 ≤ z ^ q := by
      have hpow1 : 1 ≤ z ^ (((q : ℝ) - 1) + θ) := by
        refine Real.one_le_rpow (by linarith) (by linarith)
      have hz_split : z ^ (1 - θ) * z ^ (((q : ℝ) - 1) + θ) = z ^ q := by
        rw [← Real.rpow_add hz_pos,
          show (1 - θ) + ((q : ℝ) - 1 + θ) = (q : ℝ) by ring, Real.rpow_natCast]
      calc
        B₀ * z ^ (((q : ℝ) - 1) + θ) + 1
            ≤ (B₀ + 1) * z ^ (((q : ℝ) - 1) + θ) := by nlinarith
        _ ≤ M * z ^ (((q : ℝ) - 1) + θ) := mul_le_mul_of_nonneg_right hB₀1_le_M (by positivity)
        _ ≤ z ^ (1 - θ) * z ^ (((q : ℝ) - 1) + θ) :=
            mul_le_mul_of_nonneg_right hz_1θ (by positivity)
        _ = z ^ q := hz_split
    let k : ℕ := ⌈x⌉₊
    have hk1 : 1 ≤ k := Nat.ceil_pos.mpr (by linarith)
    have hx_le_k : x ≤ (k : ℝ) := Nat.le_ceil x
    have hk_le_x1 : (k : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
    have hk_le_3zq : (k : ℝ) ≤ 3 * z ^ q := by linarith
    have hk_rpow_ge :
        z ^ h + (h : ℝ) * z ^ (h - 1) * δ ≤ (k : ℝ) ^ ((h : ℝ) / ((h : ℝ) - 1)) := by
      have hbern := pow_add_ge_add_mul hz_pos.le hδ_pos.le h
      have hxhq : x ^ ((h : ℝ) / ((h : ℝ) - 1)) = (z + δ) ^ h := by
        dsimp [x]
        rw [← Real.rpow_natCast (z + δ) q, ← Real.rpow_mul (by positivity), hq_real,
          mul_div_cancel₀ _ (by linarith : (h : ℝ) - 1 ≠ 0), Real.rpow_natCast]
      have hexp_hq : 0 ≤ (h : ℝ) / ((h : ℝ) - 1) := div_nonneg hh_pos.le (by linarith)
      have hk_mono := Real.rpow_le_rpow (zero_le_one.trans hx_ge_1) hx_le_k hexp_hq
      rw [hxhq] at hk_mono
      exact hbern.trans hk_mono
    have hzh1_δ : (h : ℝ) * z ^ (h - 1) * δ = (A * 9 + 2) * z ^ ((h : ℝ) - 1 + θ) := by
      rw [← Real.rpow_natCast z (h - 1), Nat.cast_sub (by omega : 1 ≤ h), Nat.cast_one]
      dsimp [δ]
      rw [show (h : ℝ) * z ^ ((h : ℝ) - 1) * (c * z ^ θ) =
          (c * (h : ℝ)) * (z ^ ((h : ℝ) - 1) * z ^ θ) by ring,
        show c * (h : ℝ) = A * 9 + 2 by dsimp [c]; field_simp [hh_pos.ne'],
        ← Real.rpow_add hz_pos]
    have hA_err : A * (k : ℝ) ^ (1 + θ / ((h : ℝ) - 1)) ≤
        (A * 9) * z ^ ((h : ℝ) - 1 + θ) := by
      have hh1_ge1 : (1 : ℝ) ≤ (h : ℝ) - 1 := by linarith
      have hexp_nonneg : 0 ≤ 1 + θ / ((h : ℝ) - 1) :=
        add_nonneg zero_le_one (div_nonneg hθ_pos.le (by linarith))
      have hexp_le2 : 1 + θ / ((h : ℝ) - 1) ≤ 2 := by
        have hdiv1 : θ / ((h : ℝ) - 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      have hk_pow := Real.rpow_le_rpow (by positivity) hk_le_3zq hexp_nonneg
      rw [Real.mul_rpow (by norm_num) (pow_nonneg hz_pos.le q)] at hk_pow
      have h3_le9 : (3 : ℝ) ^ (1 + θ / ((h : ℝ) - 1)) ≤ 9 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le2).trans_eq (by norm_num)
      have hzq_pow : (z ^ q) ^ (1 + θ / ((h : ℝ) - 1)) = z ^ ((h : ℝ) - 1 + θ) := by
        rw [← Real.rpow_natCast z q, ← Real.rpow_mul hz_pos.le, hq_real]
        congr 1; field_simp [hq_real ▸ hq_pos.ne']
      rw [hzq_pow] at hk_pow
      calc
        A * (k : ℝ) ^ (1 + θ / ((h : ℝ) - 1))
            ≤ A * (9 * z ^ ((h : ℝ) - 1 + θ)) :=
              mul_le_mul_of_nonneg_left (hk_pow.trans (mul_le_mul_of_nonneg_right h3_le9
                (Real.rpow_nonneg hz_pos.le _))) hA
        _ = (A * 9) * z ^ ((h : ℝ) - 1 + θ) := by ring
    have hz_h1θ_ge1 : 1 ≤ z ^ ((h : ℝ) - 1 + θ) :=
      Real.one_le_rpow (by linarith)
        (by linarith [show (2 : ℝ) ≤ (h : ℝ) by exact_mod_cast hh])
    have hBR_gt : N < (bhRamseyNumber h k : ℝ) := by
      have hlower := hBR k hk1
      rw [hz_pow_h, hzh1_δ] at hk_rpow_ge
      linarith
    have hprod_lt : ∏ j, n j < bhRamseyNumber h k := by
      have h1 : ((∏ j, n j : ℕ) : ℝ) < (bhRamseyNumber h k : ℝ) := by
        simpa [N, Nat.cast_prod] using hBR_gt
      exact Nat.cast_lt (α := ℝ).mp h1
    have hbr_lt : boxBhRamsey h n < k :=
      boxBhRamsey_lt_of_prod_lt_bhRamseyNumber hpos hk1 hprod_lt
    have hbr_le_pred : (boxBhRamsey h n : ℝ) ≤ (k : ℝ) - 1 := by
      have h1 : boxBhRamsey h n ≤ k - 1 := Nat.le_pred_of_lt hbr_lt
      have h2 : ((boxBhRamsey h n : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_sub hk1, Nat.cast_one] at h2
    have hq1θ_eq : z ^ (((q : ℝ) - 1) + θ) = N ^ (((h : ℝ) - 2 + θ) / (h : ℝ)) := by
      dsimp [z]
      rw [← Real.rpow_mul hN_pos.le, one_div_mul_eq_div, hq_real,
        show (h : ℝ) - 1 - 1 + θ = (h : ℝ) - 2 + θ by ring]
    have hB₀_le_B : B₀ ≤ B := le_max_left _ _
    have hfinal := mul_le_mul_of_nonneg_right hB₀_le_B
      (Real.rpow_nonneg hN_pos.le (((h : ℝ) - 2 + θ) / (h : ℝ)))
    rw [hz_pow_q, hq1θ_eq] at hx_le
    linarith only [hbr_le_pred, hk_le_x1, hx_le, hfinal]

private lemma boxBhRamsey_upper_bound_lt {d h : ℕ} (hh : 2 ≤ h) {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_lt : θ < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) →
      (boxBhRamsey h n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
          (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (h : ℝ))) := by
  obtain ⟨A, _, hA, _, hBR⟩ := bhRamseyNumber_bounds_standard hh hθ_gt hθ_lt.le
  exact boxBhRamsey_upper_bound_of_bhRamseyNumber_lower hh (by linarith) hθ_lt hA
    fun k hk ↦ (hBR k hk).1

/-- Box $B_h$-Ramsey upper bound proved under standard Lean axioms for every Heath–Brown
exponent $\theta \in (7 / 12, 1]$:
$\mathrm{br}_h(n_1, \dots, n_d) \le N^{(h - 1) / h} (1 + B \, N^{(-1 + \theta) / h})$. -/
theorem boxBhRamsey_upper_bound_standard {d h : ℕ} (hh : 2 ≤ h) {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) →
      (boxBhRamsey h n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
          (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (h : ℝ))) := by
  rcases eq_or_lt_of_le hθ_le with rfl | hθ_lt
  · obtain ⟨B, hB, hub⟩ :=
      boxBhRamsey_upper_bound_lt (d := d) hh (θ := 3 / 4) (by norm_num) (by norm_num)
    refine ⟨B, hB, fun n hpos ↦ ?_⟩
    have hN1 : (1 : ℝ) ≤ (∏ j, n j : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((∏ j, n j : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.prod_pos fun j _ ↦ hpos j)
      simpa [Nat.cast_prod] using h1
    have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
    have hrpow : (∏ j, n j : ℝ) ^ ((-1 + (3 / 4 : ℝ)) / (h : ℝ)) ≤
        (∏ j, n j : ℝ) ^ ((-1 + (1 : ℝ)) / (h : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (div_le_div_of_nonneg_right (by norm_num) hh_pos.le)
    refine (hub n hpos).trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by linarith) _))
    linarith [mul_le_mul_of_nonneg_left hrpow hB]
  · exact boxBhRamsey_upper_bound_lt hh hθ_gt hθ_lt

/-- Two-sided box $B_h$-Ramsey bounds proved under standard Lean axioms for every Heath–Brown
exponent $\theta \in (7 / 12, 1]$:
$\gamma_h(n_1, \dots, n_d) \le \mathrm{br}_h(n_1, \dots, n_d) \le
N^{(h - 1) / h} (1 + B \, N^{(-1 + \theta) / h})$. -/
theorem boxBhRamsey_bounds_standard {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      boxGammaLower h C n ≤ (boxBhRamsey h n : ℝ) ∧
        (boxBhRamsey h n : ℝ) ≤
          (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
            (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (h : ℝ))) := by
  obtain ⟨C, hC, hlo⟩ := boxBhRamsey_lower_bound (d := d) hd hh
  obtain ⟨B, hB, hub⟩ := boxBhRamsey_upper_bound_standard (d := d) hh hθ_gt hθ_le
  exact ⟨C, B, hC, hB, fun n hpos hmono ↦ ⟨hlo n hpos hmono, hub n hpos⟩⟩

private lemma boxSidonRamsey_symm_of_boxBhRamsey_bounds {d : ℕ} (hd : 1 ≤ d) {θ C B : ℝ}
    (hbd : ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      boxGammaLower 2 C n ≤ (boxBhRamsey 2 n : ℝ) ∧
        (boxBhRamsey 2 n : ℝ) ≤
          (∏ j, n j : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) *
            (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (2 : ℝ))))
    {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ ((d : ℝ) / 2) - C * (m : ℝ) ^ ((d : ℝ) ^ 2 / (2 * (d : ℝ) + 2)) ≤
        (boxBhRamsey 2 (fun _ : Fin d ↦ m) : ℝ) ∧
      (boxBhRamsey 2 (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) / 2) + B * (m : ℝ) ^ ((d : ℝ) * θ / 2) := by
  obtain ⟨hlo, hub⟩ := hbd (fun _ : Fin d ↦ m) (fun _ ↦ hm) (fun _ _ _ ↦ le_rfl)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hlo_eq : boxGammaLower 2 C (fun _ : Fin d ↦ m) =
      (m : ℝ) ^ ((d : ℝ) / 2) - C * (m : ℝ) ^ ((d : ℝ) ^ 2 / (2 * (d : ℝ) + 2)) := by
    rw [boxGammaLower_two, prod_const_rpow, boxAsymmetryTerm_const hd (by decide) hm]
    have hexp : (d : ℝ) * (1 / 2 : ℝ) + (-(d : ℝ) / ((2 : ℝ) * ((d : ℝ) + 1))) =
        (d : ℝ) ^ 2 / (2 * (d : ℝ) + 2) := by
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hd1]; ring
    rw [mul_sub_left_distrib, mul_one,
      show (m : ℝ) ^ ((d : ℝ) * (1 / 2 : ℝ)) *
          (C * (m : ℝ) ^ (-(d : ℝ) / (((2 : ℕ) : ℝ) * ((d : ℝ) + 1)))) =
        C * ((m : ℝ) ^ ((d : ℝ) * (1 / 2 : ℝ)) *
          (m : ℝ) ^ (-(d : ℝ) / ((2 : ℝ) * ((d : ℝ) + 1)))) by norm_num; ring,
      ← Real.rpow_add hm_pos, hexp]
    ring_nf
  have hub_eq : (∏ _j : Fin d, m : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) *
        (1 + B * (∏ _j : Fin d, m : ℝ) ^ ((-1 + θ) / (2 : ℝ))) =
      (m : ℝ) ^ ((d : ℝ) / 2) + B * (m : ℝ) ^ ((d : ℝ) * θ / 2) := by
    rw [show (∏ _j : Fin d, m : ℝ) = (∏ _j : Fin d, (m : ℝ)) from rfl]
    rw [mul_add, mul_one, ← mul_assoc, mul_comm _ B, mul_assoc,
      prod_const_rpow, prod_const_rpow, ← Real.rpow_add hm_pos,
      show (d : ℝ) * (((2 : ℝ) - 1) / (2 : ℝ)) = (d : ℝ) / 2 by ring,
      show (d : ℝ) / 2 + (d : ℝ) * ((-1 + θ) / (2 : ℝ)) = (d : ℝ) * θ / 2 by ring]
  exact ⟨hlo_eq ▸ hlo, hub.trans_eq hub_eq⟩

private lemma boxSidonRamsey_of_boxBhRamsey_bounds {d : ℕ} {θ C B : ℝ}
    (hbd : ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      boxGammaLower 2 C n ≤ (boxBhRamsey 2 n : ℝ) ∧
        (boxBhRamsey 2 n : ℝ) ≤
          (∏ j, n j : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) *
            (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (2 : ℝ))))
    {n : Fin d → ℕ} (hpos : ∀ j, 1 ≤ n j) (hmono : Monotone n) :
    (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) * (1 - C * boxAsymmetryTerm 2 n) ≤
        (boxBhRamsey 2 n : ℝ) ∧
      (boxBhRamsey 2 n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) + B * (∏ j, n j : ℝ) ^ (θ / 2) := by
  obtain ⟨hlo, hub⟩ := hbd n hpos hmono
  have hN_pos : (0 : ℝ) < (∏ j, n j : ℝ) := by exact_mod_cast Finset.prod_pos fun j _ ↦ hpos j
  rw [boxGammaLower_two] at hlo
  have hub_eq : (∏ j, n j : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ)) *
        (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (2 : ℝ))) =
      (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) + B * (∏ j, n j : ℝ) ^ (θ / 2) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm _ B, mul_assoc, ← Real.rpow_add hN_pos]
    congr 2 <;> ring_nf
  exact ⟨hlo, hub.trans_eq hub_eq⟩

private lemma boxBhRamsey_symm_of_boxBhRamsey_bounds {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h)
    {θ C B : ℝ}
    (hbd : ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      boxGammaLower h C n ≤ (boxBhRamsey h n : ℝ) ∧
        (boxBhRamsey h n : ℝ) ≤
          (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
            (1 + B * (∏ j, n j : ℝ) ^ ((-1 + θ) / (h : ℝ))))
    {m : ℕ} (hm : 1 ≤ m) :
    ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
        C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
          (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) / boxBhLeadFactor d h ≤
      (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ∧
    (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ≤
      (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) +
        B * (m : ℝ) ^ ((d : ℝ) * (θ + (h : ℝ) - 2) / (h : ℝ)) := by
  obtain ⟨hlo, hub⟩ := hbd (fun _ : Fin d ↦ m) (fun _ ↦ hm) (fun _ _ _ ↦ le_rfl)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  rw [boxGammaLower_symm hd (by omega) hm] at hlo
  have hub_eq : (∏ _j : Fin d, m : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
        (1 + B * (∏ _j : Fin d, m : ℝ) ^ ((-1 + θ) / (h : ℝ))) =
      (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) +
        B * (m : ℝ) ^ ((d : ℝ) * (θ + (h : ℝ) - 2) / (h : ℝ)) := by
    rw [mul_add, mul_one, ← mul_assoc, mul_comm _ B, mul_assoc,
      prod_const_rpow, prod_const_rpow, ← Real.rpow_add hm_pos]
    congr 2
    field_simp [hh_pos.ne']; ring_nf
  exact ⟨hlo, hub.trans_eq hub_eq⟩

/-- Symmetric Sidon-box Ramsey bounds proved under standard Lean axioms for any Heath–Brown
exponent $\theta \in (7 / 12, 1]$:
$m^{d / 2} - C \, m^{d^2 / (2 d + 2)} \le \mathrm{br}_2(m, \dots, m) \le
m^{d / 2} + B \, m^{d \theta / 2}$. -/
theorem boxSidonRamsey_symm_bounds_standard {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ ((d : ℝ) / 2) - C * (m : ℝ) ^ ((d : ℝ) ^ 2 / (2 * (d : ℝ) + 2)) ≤
        (boxBhRamsey 2 (fun _ : Fin d ↦ m) : ℝ) ∧
      (boxBhRamsey 2 (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) / 2) + B * (m : ℝ) ^ ((d : ℝ) * θ / 2) := by
  obtain ⟨C, B, hC, hB, hbd⟩ := boxBhRamsey_bounds_standard (d := d) (h := 2) hd le_rfl hθ_gt hθ_le
  exact ⟨C, B, hC, hB, fun _ hm ↦ boxSidonRamsey_symm_of_boxBhRamsey_bounds hd hbd hm⟩

/-- Asymmetric Sidon-box Ramsey bounds proved under standard Lean axioms for any Heath–Brown
exponent $\theta \in (7 / 12, 1]$:
$N^{1 / 2} (1 - C \, \mathrm{err}_2(n)) \le \mathrm{br}_2(n_1, \dots, n_d) \le
N^{1 / 2} + B \, N^{\theta / 2}$. -/
theorem boxSidonRamsey_bounds_standard {d : ℕ} (hd : 1 ≤ d) {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) * (1 - C * boxAsymmetryTerm 2 n) ≤
        (boxBhRamsey 2 n : ℝ) ∧
      (boxBhRamsey 2 n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) + B * (∏ j, n j : ℝ) ^ (θ / 2) := by
  obtain ⟨C, B, hC, hB, hbd⟩ := boxBhRamsey_bounds_standard (d := d) (h := 2) hd le_rfl hθ_gt hθ_le
  exact ⟨C, B, hC, hB, fun _ hpos hmono ↦ boxSidonRamsey_of_boxBhRamsey_bounds hbd hpos hmono⟩

/-- Symmetric $B_h$-box Ramsey bounds proved under standard Lean axioms for any Heath–Brown
exponent $\theta \in (7 / 12, 1]$ and `2 ≤ h`:
$\gamma_h(m, \dots, m) \le \mathrm{br}_h(m, \dots, m) \le
m^{d (h - 1) / h} + B \, m^{d (\theta + h - 2) / h}$. -/
theorem boxBhRamsey_symm_bounds_standard {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
          C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
            (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) / boxBhLeadFactor d h ≤
        (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ∧
      (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) +
          B * (m : ℝ) ^ ((d : ℝ) * (θ + (h : ℝ) - 2) / (h : ℝ)) := by
  obtain ⟨C, B, hC, hB, hbd⟩ := boxBhRamsey_bounds_standard (d := d) hd hh hθ_gt hθ_le
  exact ⟨C, B, hC, hB, fun _ hm ↦ boxBhRamsey_symm_of_boxBhRamsey_bounds hd hh hbd hm⟩

/-- Sharp box $B_h$-Ramsey upper bound at the Baker–Harman–Pintz prime-gap exponent
$21 / 40 = 0.525$: for every `2 ≤ h`,
$\mathrm{br}_h(n_1, \dots, n_d) \le N^{(h - 1) / h} (1 + B \, N^{(-1 + 0.525) / h})$. -/
theorem boxBhRamsey_upper_bound {d h : ℕ} (hh : 2 ≤ h) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) →
      (boxBhRamsey h n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
          (1 + B * (∏ j, n j : ℝ) ^ ((-1 + (525 / 1000 : ℝ)) / (h : ℝ))) := by
  obtain ⟨A, _, hA, _, hBR⟩ := bhRamseyNumber_bounds hh
  exact boxBhRamsey_upper_bound_of_bhRamseyNumber_lower hh (by norm_num) (by norm_num) hA
    fun k hk ↦ (hBR k hk).1

/-- Sharp two-sided box $B_h$-Ramsey bounds at the Baker–Harman–Pintz prime-gap exponent
$21 / 40 = 0.525$: for `1 ≤ d` and `2 ≤ h`,
$\gamma_h(n_1, \dots, n_d) \le \mathrm{br}_h(n_1, \dots, n_d) \le
N^{(h - 1) / h} (1 + B \, N^{(-1 + 0.525) / h})$. -/
theorem boxBhRamsey_bounds {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      boxGammaLower h C n ≤ (boxBhRamsey h n : ℝ) ∧
        (boxBhRamsey h n : ℝ) ≤
          (∏ j, n j : ℝ) ^ (((h : ℝ) - 1) / (h : ℝ)) *
            (1 + B * (∏ j, n j : ℝ) ^ ((-1 + (525 / 1000 : ℝ)) / (h : ℝ))) := by
  obtain ⟨C, hC, hlo⟩ := boxBhRamsey_lower_bound (d := d) hd hh
  obtain ⟨B, hB, hub⟩ := boxBhRamsey_upper_bound (d := d) hh
  exact ⟨C, B, hC, hB, fun n hpos hmono ↦ ⟨hlo n hpos hmono, hub n hpos⟩⟩

/-- Sharp symmetric Sidon-box Ramsey bounds at the Baker–Harman–Pintz prime-gap exponent
$21 / 40 = 0.525$:
$m^{d / 2} - C \, m^{d^2 / (2 d + 2)} \le \mathrm{br}_2(m, \dots, m) \le
m^{d / 2} + B \, m^{0.525 d / 2}$. -/
theorem boxSidonRamsey_symm_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      (m : ℝ) ^ ((d : ℝ) / 2) - C * (m : ℝ) ^ ((d : ℝ) ^ 2 / (2 * (d : ℝ) + 2)) ≤
        (boxBhRamsey 2 (fun _ : Fin d ↦ m) : ℝ) ∧
      (boxBhRamsey 2 (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) / 2) + B * (m : ℝ) ^ ((d : ℝ) * (525 / 1000 : ℝ) / 2) := by
  obtain ⟨C, B, hC, hB, hbd⟩ := boxBhRamsey_bounds (d := d) (h := 2) hd le_rfl
  exact ⟨C, B, hC, hB, fun _ hm ↦ boxSidonRamsey_symm_of_boxBhRamsey_bounds hd hbd hm⟩

/-- Sharp asymmetric Sidon-box Ramsey bounds at the Baker–Harman–Pintz prime-gap exponent
$21 / 40 = 0.525$:
$N^{1 / 2} (1 - C \, \mathrm{err}_2(n)) \le \mathrm{br}_2(n_1, \dots, n_d) \le
N^{1 / 2} + B \, N^{0.525 / 2}$. -/
theorem boxSidonRamsey_bounds {d : ℕ} (hd : 1 ≤ d) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) * (1 - C * boxAsymmetryTerm 2 n) ≤
        (boxBhRamsey 2 n : ℝ) ∧
      (boxBhRamsey 2 n : ℝ) ≤
        (∏ j, n j : ℝ) ^ (1 / 2 : ℝ) + B * (∏ j, n j : ℝ) ^ ((525 / 1000 : ℝ) / 2) := by
  obtain ⟨C, B, hC, hB, hbd⟩ := boxBhRamsey_bounds (d := d) (h := 2) hd le_rfl
  exact ⟨C, B, hC, hB, fun _ hpos hmono ↦ boxSidonRamsey_of_boxBhRamsey_bounds hbd hpos hmono⟩

/-- Sharp symmetric $B_h$-box Ramsey bounds at the Baker–Harman–Pintz prime-gap exponent
$21 / 40 = 0.525$ for `2 ≤ h`:
$\gamma_h(m, \dots, m) \le \mathrm{br}_h(m, \dots, m) \le
m^{d (h - 1) / h} + B \, m^{d (0.525 + h - 2) / h}$. -/
theorem boxBhRamsey_symm_bounds {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
          C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
            (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) / boxBhLeadFactor d h ≤
        (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ∧
      (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) +
          B * (m : ℝ) ^ ((d : ℝ) * ((525 / 1000 : ℝ) + (h : ℝ) - 2) / (h : ℝ)) := by
  obtain ⟨C, B, hC, hB, hbd⟩ := boxBhRamsey_bounds (d := d) hd hh
  exact ⟨C, B, hC, hB, fun _ hm ↦ boxBhRamsey_symm_of_boxBhRamsey_bounds hd hh hbd hm⟩

end BoxRamseyUpper

/-! ### 4. Large-$h$ Box Ramsey Bounds via Equation (11) -/

section LargeHRamseyBounds

/-- Enclosing-box large-$h$ lower bound for `boxBhRamsey` (`elbueno3107.tex:360, 385`) under
standard Lean axioms: for `1 ≤ d`, `2 ≤ h`, and every monotone positive box `n` with largest
side `m = n ⟨d - 1, _⟩`,
`(∏ j, n j) / (boxBhLargeLeadFactor d h (boxBhLargeEps h) * m^(d/h)) *`
`(1 - C * m^(-d/(h(d+1)))) - 1 ≤ boxBhRamsey h n`. -/
theorem boxBhRamsey_lower_bound_large_enclosing {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      let m : ℕ := n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
      (∏ j, n j : ℝ) /
          (boxBhLargeLeadFactor d h (boxBhLargeEps h) * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) *
          (1 - C * (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) - 1 ≤
        (boxBhRamsey h n : ℝ) := by
  obtain ⟨C₀, hC₀, hF⟩ := maxBhCardBox_le_rackhamSarka_large_enclosing (d := d) (h := h) hd hh
  let L : ℝ := boxBhLargeLeadFactor d h (boxBhLargeEps h)
  have hL_pos : 0 < L :=
    boxBhLargeLeadFactor_pos hd hh (by linarith [boxBhLargeEps_nonneg h])
  let C : ℝ := C₀ / L
  have hC0 : 0 ≤ C := div_nonneg hC₀ hL_pos.le
  refine ⟨C, hC0, fun n hpos hmono ↦ ?_⟩
  let m : ℕ := n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hm1 : 1 ≤ m := hpos ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  let N : ℝ := (∏ j, n j : ℝ)
  have hN_pos : 0 < N := by
    have h1 : (0 : ℝ) < ((∏ j, n j : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun j _ ↦ hpos j
    simpa [N, Nat.cast_prod] using h1
  let M : ℝ := (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))
  have hbr_nonneg : (0 : ℝ) ≤ (boxBhRamsey h n : ℝ) := Nat.cast_nonneg _
  by_cases hneg : 1 - C * M ≤ 0
  · have hmul_nonpos : N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * (1 - C * M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (div_nonneg hN_pos.le (mul_nonneg hL_pos.le (Real.rpow_nonneg hm_pos.le _))) hneg
    linarith
  · have hpig : N ≤ ((boxBhRamsey h n : ℝ) + 1) * (maxBhCardBox h n : ℝ) := by
      have h1 : ((∏ j, n j : ℕ) : ℝ) ≤ ((boxBhRamsey h n : ℝ) + 1) * (maxBhCardBox h n : ℝ) := by
        exact_mod_cast prod_le_succ_boxBhRamsey_mul_maxBhCardBox h n
      simpa [N, Nat.cast_prod] using h1
    have hF_raw := hF n hpos hmono
    have hm_err : (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) * M =
        (m : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := by
      dsimp only [M]; rw [← Real.rpow_add hm_pos]; congr 1
      have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hh_pos.ne', hd1]; ring
    have hF_ub : (maxBhCardBox h n : ℝ) ≤ L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C * M) := by
      have hLC : L * C = C₀ := mul_div_cancel₀ C₀ hL_pos.ne'
      calc (maxBhCardBox h n : ℝ)
          ≤ L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) +
              C₀ * (m : ℝ) ^ ((d : ℝ) ^ 2 / ((h : ℝ) * ((d : ℝ) + 1))) := hF_raw
        _ = L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C * M) := by
            rw [← hm_err, ← hLC]; ring
    have hprod_ub :
        N ≤ ((boxBhRamsey h n : ℝ) + 1) * (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C * M)) :=
      hpig.trans (mul_le_mul_of_nonneg_left hF_ub (by positivity))
    have hM0 : 0 ≤ M := by positivity
    have h1CM_pos : 0 < 1 + C * M := by positivity
    have hden_pos : 0 < L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) * (1 + C * M) := by positivity
    have hdiv : N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * (1 / (1 + C * M)) ≤
        (boxBhRamsey h n : ℝ) + 1 := by
      have h1 := (div_le_iff₀ hden_pos).mpr hprod_ub
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h1
    have hinv_le : 1 - C * M ≤ 1 / (1 + C * M) := by
      rw [le_div_iff₀ h1CM_pos]
      linarith [sq_nonneg (C * M), show (1 - C * M) * (1 + C * M) = 1 - (C * M) ^ 2 by ring]
    have hmain : N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * (1 - C * M) ≤
        (boxBhRamsey h n : ℝ) + 1 :=
      (mul_le_mul_of_nonneg_left hinv_le
        (div_nonneg hN_pos.le (mul_nonneg hL_pos.le (Real.rpow_nonneg hm_pos.le _)))).trans hdiv
    linarith

/-- Sufficiently symmetric enclosing-box large-$h$ lower bound for `boxBhRamsey`
(`elbueno3107.tex:360, 385`) under standard Lean axioms: whenever `c * m^d ≤ ∏ j, n j` for
fixed `0 < c`, the `- 1` additive loss is absorbed into the lower-order error term. -/
theorem boxBhRamsey_lower_bound_large_near_symm {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h)
    {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : Fin d → ℕ), (∀ j, 1 ≤ n j) → Monotone n →
      let m : ℕ := n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
      c * (m : ℝ) ^ d ≤ (∏ j, n j : ℝ) →
      (∏ j, n j : ℝ) /
          (boxBhLargeLeadFactor d h (boxBhLargeEps h) * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) *
          (1 - C * (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) ≤
        (boxBhRamsey h n : ℝ) := by
  obtain ⟨C₀, hC₀, hlo⟩ := boxBhRamsey_lower_bound_large_enclosing (d := d) (h := h) hd hh
  let L : ℝ := boxBhLargeLeadFactor d h (boxBhLargeEps h)
  have hL_pos : 0 < L :=
    boxBhLargeLeadFactor_pos hd hh (by linarith [boxBhLargeEps_nonneg h])
  let C : ℝ := C₀ + L / c
  have hC0 : 0 ≤ C := add_nonneg hC₀ (div_nonneg hL_pos.le hc.le)
  refine ⟨C, hC0, fun n hpos hmono hnear ↦ ?_⟩
  let m : ℕ := n ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hm1 : 1 ≤ m := hpos ⟨d - 1, Nat.sub_lt hd Nat.zero_lt_one⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  let N : ℝ := (∏ j, n j : ℝ)
  let M : ℝ := (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))
  have habsorb : 1 ≤ N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * ((L / c) * M) := by
    have hexp_nonneg : 0 ≤ (d : ℝ) - (d : ℝ) / (h : ℝ) -
        (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)) := by
      have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hh2_r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
      have hnum_nonneg : 0 ≤ (d : ℝ) * (((h : ℝ) - 1) * ((d : ℝ) + 1) - 1) :=
        mul_nonneg (by positivity) (by nlinarith)
      have heq : (d : ℝ) - (d : ℝ) / (h : ℝ) - (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)) =
          (d : ℝ) * (((h : ℝ) - 1) * ((d : ℝ) + 1) - 1) / ((h : ℝ) * ((d : ℝ) + 1)) := by
        have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hh_pos.ne', hd1_ne]
      rw [heq]; exact div_nonneg hnum_nonneg (by positivity)
    have hm_pow_ge1 : 1 ≤ (m : ℝ) ^ ((d : ℝ) - (d : ℝ) / (h : ℝ) -
        (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1))) :=
      Real.one_le_rpow hm1_r hexp_nonneg
    have hm_prod_eq : (m : ℝ) ^ d * (m : ℝ) ^ (-((d : ℝ) / (h : ℝ))) * M =
        (m : ℝ) ^ ((d : ℝ) - (d : ℝ) / (h : ℝ) - (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1))) := by
      dsimp only [M]
      rw [← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      congr 1; ring
    have hNc : (m : ℝ) ^ d ≤ N / c := (le_div_iff₀ hc).mpr (by simpa [N, mul_comm] using hnear)
    have h1 : 1 ≤ (N / c) * ((m : ℝ) ^ (-((d : ℝ) / (h : ℝ))) * M) := by
      calc (1 : ℝ) ≤ (m : ℝ) ^ d * ((m : ℝ) ^ (-((d : ℝ) / (h : ℝ))) * M) := by
              simpa [mul_assoc] using hm_pow_ge1.trans_eq hm_prod_eq.symm
        _ ≤ (N / c) * ((m : ℝ) ^ (-((d : ℝ) / (h : ℝ))) * M) :=
              mul_le_mul_of_nonneg_right hNc (by positivity)
    have heq_lhs : N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * ((L / c) * M) =
        (N / c) * ((m : ℝ) ^ (-((d : ℝ) / (h : ℝ))) * M) := by
      rw [Real.rpow_neg hm_pos.le, div_eq_mul_inv, mul_inv]
      field_simp [hL_pos.ne', hc.ne']
    exact h1.trans_eq heq_lhs.symm
  have hsplit : N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * (1 - C * M) =
      (N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * (1 - C₀ * M) - 1) -
        (N / (L * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) * ((L / c) * M) - 1) := by
    dsimp only [C]; ring
  linarith [hlo n hpos hmono]

/-- Symmetric-box large-$h$ lower bound for `boxBhRamsey` (`elbueno3107.tex:385`) under standard
Lean axioms:
`(m^(d(h-1)/h) - C * m^(d(h-1)/h - d/(h(d+1)))) / boxBhLargeLeadFactor d h (boxBhLargeEps h)`
`≤ boxBhRamsey h (fun _ ↦ m)`. -/
theorem boxBhRamsey_symm_lower_bound_large {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
          C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
            (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) /
        boxBhLargeLeadFactor d h (boxBhLargeEps h) ≤
        (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) := by
  obtain ⟨C, hC0, hlo⟩ :=
    boxBhRamsey_lower_bound_large_near_symm (d := d) (h := h) hd hh (c := 1) zero_lt_one
  refine ⟨C, hC0, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hprod_eq : (∏ _j : Fin d, m : ℝ) = (m : ℝ) ^ d := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hnear : (1 : ℝ) * (m : ℝ) ^ d ≤ (∏ _j : Fin d, m : ℝ) := by rw [one_mul, hprod_eq]
  have hbound := hlo (fun _ : Fin d ↦ m) (fun _ ↦ hm) (fun _ _ _ ↦ le_rfl) hnear
  have hdiv_pow : (∏ _j : Fin d, m : ℝ) / (m : ℝ) ^ ((d : ℝ) / (h : ℝ)) =
      (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) := by
    rw [hprod_eq, ← Real.rpow_natCast (m : ℝ) d, ← Real.rpow_sub hm_pos]
    congr 1; field_simp [hh_pos.ne']
  have hmul_pow : (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) *
        (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1))) =
      (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
        (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1))) := by
    rw [← Real.rpow_add hm_pos, sub_eq_add_neg]; ring_nf
  have hrew : (∏ _j : Fin d, m : ℝ) /
        (boxBhLargeLeadFactor d h (boxBhLargeEps h) * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) *
        (1 - C * (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) =
      ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
          C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
            (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) /
        boxBhLargeLeadFactor d h (boxBhLargeEps h) := by
    rw [show (∏ _j : Fin d, m : ℝ) /
          (boxBhLargeLeadFactor d h (boxBhLargeEps h) * (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) =
        ((∏ _j : Fin d, m : ℝ) / (m : ℝ) ^ ((d : ℝ) / (h : ℝ))) /
          boxBhLargeLeadFactor d h (boxBhLargeEps h) by ring,
      hdiv_pow, div_mul_eq_mul_div, mul_sub_left_distrib, mul_one,
      show (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) *
          (C * (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) =
        C * ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) *
          (m : ℝ) ^ (-(d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) by ring,
      hmul_pow]
  exact hrew ▸ hbound

/-- Two-sided large-$h$ symmetric $B_h$-box Ramsey bounds under standard Lean axioms for every
Heath–Brown exponent $\theta \in (7 / 12, 1]$ (`elbueno3107.tex:385`), strictly improving the
lower-bound leading factor over `boxBhRamsey_symm_bounds_standard` for all large `h`. -/
theorem boxBhRamsey_symm_bounds_large_standard {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) {θ : ℝ}
    (hθ_gt : 7 / 12 < θ) (hθ_le : θ ≤ 1) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
          C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
            (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) /
        boxBhLargeLeadFactor d h (boxBhLargeEps h) ≤
        (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ∧
      (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) +
          B * (m : ℝ) ^ ((d : ℝ) * (θ + (h : ℝ) - 2) / (h : ℝ)) := by
  obtain ⟨C, hC, hlo⟩ := boxBhRamsey_symm_lower_bound_large (d := d) (h := h) hd hh
  obtain ⟨_, B, _, hB, hbd⟩ := boxBhRamsey_symm_bounds_standard (d := d) hd hh hθ_gt hθ_le
  exact ⟨C, B, hC, hB, fun m hm ↦ ⟨hlo m hm, (hbd m hm).2⟩⟩

/-- Sharp two-sided large-$h$ symmetric $B_h$-box Ramsey bounds at the Baker–Harman–Pintz
prime-gap exponent $21 / 40 = 0.525$ (`elbueno3107.tex:385`), strictly improving the lower-bound
leading factor over `boxBhRamsey_symm_bounds` for all large `h`. -/
theorem boxBhRamsey_symm_bounds_large {d h : ℕ} (hd : 1 ≤ d) (hh : 2 ≤ h) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) -
          C * (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ)) -
            (d : ℝ) / ((h : ℝ) * ((d : ℝ) + 1)))) /
        boxBhLargeLeadFactor d h (boxBhLargeEps h) ≤
        (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ∧
      (boxBhRamsey h (fun _ : Fin d ↦ m) : ℝ) ≤
        (m : ℝ) ^ ((d : ℝ) * (((h : ℝ) - 1) / (h : ℝ))) +
          B * (m : ℝ) ^ ((d : ℝ) * ((525 / 1000 : ℝ) + (h : ℝ) - 2) / (h : ℝ)) := by
  obtain ⟨C, hC, hlo⟩ := boxBhRamsey_symm_lower_bound_large (d := d) (h := h) hd hh
  obtain ⟨_, B, _, hB, hbd⟩ := boxBhRamsey_symm_bounds (d := d) hd hh
  exact ⟨C, B, hC, hB, fun m hm ↦ ⟨hlo m hm, (hbd m hm).2⟩⟩

end LargeHRamseyBounds

/-! ### 5. Concrete Non-Degenerate Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Concrete asymmetric 2-dimensional box `[1, 2] × [1, 100]` witnessing a strictly positive
cutoff index `boxCutoffIdx 2 ![2, 100] = 1` (so the 1-based cutoff index $s = 2$ exceeds $1$). -/
theorem example_asymmetric_box_cutoff_eq_one :
    boxCutoffIdx 2 ![2, 100] = 1 := by
  have h0 : ¬ ((∏ k, (![2, 100] : Fin 2 → ℕ) k : ℝ) ^ (1 / (2 : ℝ)) ≤
      ((![2, 100] : Fin 2 → ℕ) ⟨0, by decide⟩ : ℝ) ^ (2 - 0 + 1) *
        (boxPrefixProd ![2, 100] 0 : ℝ)) := by
    have hprod : (∏ k, (![2, 100] : Fin 2 → ℕ) k : ℝ) = 200 := by
      simp [Fin.prod_univ_two]; norm_num
    rw [hprod, boxPrefixProd_zero]
    norm_num
    have hpow : (64 : ℝ) < (200 : ℝ) := by norm_num
    have h64 : (8 : ℝ) = (64 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hlt := Real.rpow_lt_rpow (by positivity) hpow (by norm_num : (0 : ℝ) < 1 / 2)
    exact h64 ▸ hlt
  have h1 : (1 : ℕ) ∈ {s : ℕ | ∃ hs : s < 2,
      (∏ k, (![2, 100] : Fin 2 → ℕ) k : ℝ) ^ (1 / (2 : ℝ)) ≤
        ((![2, 100] : Fin 2 → ℕ) ⟨s, hs⟩ : ℝ) ^ (2 - s + 1) *
          (boxPrefixProd ![2, 100] s : ℝ)} := by
    refine ⟨by decide, ?_⟩
    have hprod : (∏ k, (![2, 100] : Fin 2 → ℕ) k : ℝ) = 200 := by
      simp [Fin.prod_univ_two]; norm_num
    have hpref : (boxPrefixProd ![2, 100] 1 : ℝ) = 2 := by
      have h := boxPrefixProd_succ_of_lt ![2, 100] (i := 0) (by decide)
      rw [boxPrefixProd_zero] at h
      simpa using congrArg (Nat.cast (R := ℝ)) h
    rw [hprod, hpref]
    norm_num
    have hle : (200 : ℝ) ^ (1 / 2 : ℝ) ≤ (200 : ℝ) := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 200)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  refine le_antisymm (Nat.sInf_le h1) ?_
  by_contra hlt
  have hzero : boxCutoffIdx 2 ![2, 100] = 0 := by omega
  have hmem := Nat.sInf_mem ⟨1, h1⟩
  change boxCutoffIdx 2 ![2, 100] ∈ _ at hmem
  rw [hzero] at hmem
  exact h0 hmem.2

/-- Non-degenerate joint-satisfiability witness on the asymmetric 2-dimensional box
`[1, 4] × [1, 9]` at order `h = 3`: the box hypotheses hold simultaneously, with
`1 ≤ boxBhRamsey 3 ![4, 9]` and `boxBhRamsey 3 ![4, 9] ≤ 36`. -/
theorem example_nondegenerate_box_witness :
    (∀ j : Fin 2, 1 ≤ (![4, 9] : Fin 2 → ℕ) j) ∧
      Monotone (![4, 9] : Fin 2 → ℕ) ∧
      3 ≤ ∏ j : Fin 2, (![4, 9] : Fin 2 → ℕ) j ∧
      1 ≤ boxBhRamsey 3 ![4, 9] ∧
      boxBhRamsey 3 ![4, 9] ≤ 36 := by
  have hpos : ∀ j : Fin 2, 1 ≤ (![4, 9] : Fin 2 → ℕ) j := fun j ↦ by fin_cases j <;> decide
  have hmono : Monotone (![4, 9] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hprod_eq : ∏ j : Fin 2, (![4, 9] : Fin 2 → ℕ) j = 36 := by
    simp [Fin.prod_univ_two]
  have h3 : 3 ≤ ∏ j : Fin 2, (![4, 9] : Fin 2 → ℕ) j := hprod_eq ▸ (by decide : 3 ≤ 36)
  refine ⟨hpos, hmono, h3, one_le_boxBhRamsey (by decide) h3, ?_⟩
  exact (boxBhRamsey_le_prod 3 ![4, 9]).trans_eq hprod_eq

end ConcreteWitnesses

end Papers.arxiv_2111_08076
