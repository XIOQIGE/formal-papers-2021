module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adolfas Dargys, Arturas Acus, "Exponentials
   of general multivector (MV) in 3D Clifford algebras", arXiv:2104.01905,
   https://arxiv.org/abs/2104.01905. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01905.Applications
public import Papers.arxiv_2104_01905.Isomorphisms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies in `arXiv:2104.01905`

Constructs concrete Clifford-algebra counterexamples satisfying all standing and local assumptions
of the printed claims in Dargys and Acus (`arXiv:2104.01905`, `expdim3D.tex`), proving each of the
9 verified source discrepancies false using standard Lean axioms:

1. **Erratum 1 (`Sec. 3.1`)**: Nonzero `v + B` in `Cl(0, 3)` can have `a_S^2 = a_I^2`, and even
   when `a_S > 0` and `a_S^2 > a_I^2`, the branch-2 denominator `a_S - √(a_S^2 - a_I^2)` vanishes
   when `a_I = 0`.
2. **Erratum 2 (`Sec. 4`)**: The alternative correspondence `Cl(1, 2) ↔ Cl(3, 0)` fails in both
   directions (`e₁^2 = 1 ≠ -1 = e₁₂^2` and `e₁₂ * e₁₃ = -e₂₃ ≠ e₂₃`).
3. **Erratum 3 (`Sec. 4.1`, `Eq. (4.3)`)**: Printed `Det(v + B) = (a_S^2 + a_I^2)^2 = a₊^2 + a₋^2`
   fails in both `Cl(3, 0)` and `Cl(1, 2)`.
4. **Erratum 4 (`Sec. 4.1`)**: `|c| = 0` in `Cl(3, 0)` does not force vector and bivector
   coefficients of `exp A` to vanish.
5. **Erratum 5 (`Sec. 5.1`)**: `a₊^2 = a₋^2 = 0` in `Cl(2, 1)` does not force vector and bivector
   coefficients of `exp A` to vanish.
6. **Erratum 6 (`Sec. 7`, `Eq. (7.2)`)**: Omitting `I` in the `i / 2` prefactor for `Cl(0, 3)` and
   `Cl(2, 1)` yields `(sin 1) • I ≠ sin 1`.
7. **Erratum 7 (`Sec. 8.1`)**: Printed intermediate `B_rot`, `t`-omitting `Eq. (8.5)`, unnormalized
   and frequency-halved `Eq. (8.6)`, `Eq. (8.7)`, and anticlockwise resonance `ω - ω₀ = 0` all fail.
8. **Erratum 8 (`Sec. 8.2`, Tables 1 and 4)**: Unrepaired sign correspondences
   `Cl⁺(1, 3) → Cl(3, 0)` and `Cl⁺(3, 1) → Cl(3, 0)` are incompatible with algebra multiplication.
9. **Erratum 9 (`Sec. 9`, `Eqs. (9.2)–(9.3)`)**: Coordinate-free `v^2 + B^2 + 2 i I (v ∧ B)` equals
   `H^2` rather than `H`, and `v^2 - B^2 ± 2 I (v ∧ B)` fails `a_±^2` in `Cl(0, 3)`.
-/

public section

open CliffordAlgebra TauCeti

namespace Papers.arxiv_2104_01905

/-! ### 0. Private Helpers -/

private lemma algebraMap_mk (p q : ℕ) (hpq : p + q = 3) (r : ℝ) :
    algebraMap ℝ (CliffordAlgebra (realCliffordForm p q)) r =
      mkMV p q hpq r 0 0 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₁_mk (p q : ℕ) (hpq : p + q = 3) :
    e₁ p q hpq = mkMV p q hpq 0 1 0 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₂_mk (p q : ℕ) (hpq : p + q = 3) :
    e₂ p q hpq = mkMV p q hpq 0 0 1 0 0 0 0 0 := by simp [mkMV_def]
private lemma e₃_mk (p q : ℕ) (hpq : p + q = 3) :
    e₃ p q hpq = mkMV p q hpq 0 0 0 1 0 0 0 0 := by simp [mkMV_def]
private lemma e₁₂_mk (p q : ℕ) (hpq : p + q = 3) :
    e₁₂ p q hpq = mkMV p q hpq 0 0 0 0 1 0 0 0 := by simp [mkMV_def]
private lemma e₁₃_mk (p q : ℕ) (hpq : p + q = 3) :
    e₁₃ p q hpq = mkMV p q hpq 0 0 0 0 0 1 0 0 := by simp [mkMV_def]
private lemma e₂₃_mk (p q : ℕ) (hpq : p + q = 3) :
    e₂₃ p q hpq = mkMV p q hpq 0 0 0 0 0 0 1 0 := by simp [mkMV_def]

private lemma mkMV_ne_zero_of_coeff₁ (p q : ℕ) (hpq : p + q = 3)
    {a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ : ℝ} (ha : a₁ ≠ 0) :
    mkMV p q hpq a₀ a₁ a₂ a₃ a₁₂ a₁₃ a₂₃ a₁₂₃ ≠ 0 := fun h => by
  have hc := congrArg (coeff₁ p q hpq) h
  rw [← mkMV_zero p q hpq, coeff₁_mkMV, coeff₁_mkMV] at hc; exact ha hc

private lemma sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
private lemma sin_half_pos : 0 < Real.sin (1 / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
private lemma sin_quarter_pos : 0 < Real.sin (1 / 4) :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])

/-! ### 1. Erratum 1 (`Sec. 3.1, L367, L373–376`) -/

/-- Erratum 1(a): At `e₁ + e₂₃ ≠ 0` in `Cl(0, 3)`, `a_S = 2` and `a_I = -2`, refuting the paper's
claim that `a_S^2 > a_I^2` for every nonzero vector-plus-bivector multivector (`L373–376`). -/
theorem erratum1_cl03_aS_sq_gt_aI_sq_counterexample :
    mkMV 0 3 rfl 0 1 0 0 0 0 1 0 ≠ 0 ∧
      expCl03AS 1 0 0 0 0 1 = 2 ∧ expCl03AI 1 0 0 0 0 1 = -2 ∧
      ¬ (expCl03AI 1 0 0 0 0 1 ^ 2 < expCl03AS 1 0 0 0 0 1 ^ 2) := by
  refine ⟨mkMV_ne_zero_of_coeff₁ 0 3 rfl one_ne_zero, ?_, ?_, ?_⟩ <;>
    simp only [expCl03AS_def, expCl03AI_def] <;> norm_num

/-- Erratum 1(b): At `e₁ ≠ 0` in `Cl(0, 3)`, both standing assumptions `a_S > 0` and
`a_S^2 > a_I^2` hold, yet the branch-2 denominator `a_S - √(a_S^2 - a_I^2)` of `Eq. (3.5)`
(`L367`) vanishes. -/
theorem erratum1_cl03_branch2_denom_zero_counterexample :
    mkMV 0 3 rfl 0 1 0 0 0 0 0 0 ≠ 0 ∧
      0 < expCl03AS 1 0 0 0 0 0 ∧
      expCl03AI 1 0 0 0 0 0 ^ 2 < expCl03AS 1 0 0 0 0 0 ^ 2 ∧
      let aS := expCl03AS 1 0 0 0 0 0; let aI := expCl03AI 1 0 0 0 0 0
      aS - Real.sqrt (aS ^ 2 - aI ^ 2) = 0 ∧
        Real.sqrt 2 * Real.sqrt (aS - Real.sqrt (aS ^ 2 - aI ^ 2)) = 0 := by
  refine ⟨mkMV_ne_zero_of_coeff₁ 0 3 rfl one_ne_zero, ?_, ?_, ?_, ?_⟩ <;>
    simp only [expCl03AS_def, expCl03AI_def] <;> norm_num

/-! ### 2. Erratum 2 (`Sec. 4, L476–480`) -/

/-- Erratum 2(a): No `ℝ`-algebra homomorphism `Cl(1, 2) →ₐ[ℝ] Cl(3, 0)` can send `e₁ ↦ e₁₂`, since
`e₁^2 = 1` in `Cl(1, 2)` while `e₁₂^2 = -1` in `Cl(3, 0)` (`L476–480`). -/
theorem erratum2_cl12_to_cl30_alt_impossible :
    ¬ ∃ f : CliffordAlgebra (realCliffordForm 1 2) →ₐ[ℝ]
        CliffordAlgebra (realCliffordForm 3 0), f (e₁ 1 2 rfl) = e₁₂ 3 0 rfl := by
  rintro ⟨f, hf⟩
  have hsq : f (e₁ 1 2 rfl * e₁ 1 2 rfl) = e₁₂ 3 0 rfl * e₁₂ 3 0 rfl := by rw [map_mul, hf]
  rw [e₁_sq, sigWeight_12.1, map_one, map_one, e₁₂_sq, sigWeight_30.1, sigWeight_30.2.1,
    mul_one] at hsq
  have hc := congrArg (coeff₀ 3 0) hsq
  rw [← map_one (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 0))), algebraMap_mk 3 0 rfl,
    algebraMap_mk 3 0 rfl, coeff₀_mkMV, coeff₀_mkMV] at hc
  norm_num at hc

/-- Erratum 2(b): No `ℝ`-algebra homomorphism `Cl(3, 0) →ₐ[ℝ] Cl(1, 2)` satisfies the printed
alternative generator rules `e₁ ↦ e₁₂, e₂ ↦ e₁₃, e₃ ↦ e₁, e₁₂ ↦ e₂₃`, because
`e₁₂ * e₁₃ = -e₂₃ ≠ e₂₃` in `Cl(1, 2)` (`L476–480`). -/
theorem erratum2_cl30_to_cl12_alt_impossible :
    ¬ ∃ f : CliffordAlgebra (realCliffordForm 3 0) →ₐ[ℝ]
        CliffordAlgebra (realCliffordForm 1 2),
      f (e₁ 3 0 rfl) = e₁₂ 1 2 rfl ∧ f (e₂ 3 0 rfl) = e₁₃ 1 2 rfl ∧
        f (e₃ 3 0 rfl) = e₁ 1 2 rfl ∧ f (e₁₂ 3 0 rfl) = e₂₃ 1 2 rfl := by
  rintro ⟨f, h1, h2, _, h12⟩
  have hmul : f (e₁₂ 3 0 rfl) = f (e₁ 3 0 rfl) * f (e₂ 3 0 rfl) := by rw [e₁₂_def, map_mul]
  rw [h12, h1, h2, show e₁₂ 1 2 rfl * e₁₃ 1 2 rfl = -e₂₃ 1 2 rfl by
    rw [e₁₂_mk, e₁₃_mk, e₂₃_mk, mkMV_mul, mkMV_neg]; simp [sigWeight_12]] at hmul
  have hc := congrArg (coeff₂₃ 1 2 rfl) hmul
  rw [e₂₃_mk 1 2 rfl, mkMV_neg, coeff₂₃_mkMV, coeff₂₃_mkMV] at hc; norm_num at hc

/-- Contrasting `cl30ToCl12Iso2Repaired` with the printed rules of `Sec. 4` (`L476–480`): the
bivectors and pseudoscalar all acquire minus signs. -/
theorem erratum2_cl30_to_cl12_repaired_signs :
    cl30ToCl12Iso2Repaired (e₁₂ 3 0 rfl) = -e₂₃ 1 2 rfl ∧
      cl30ToCl12Iso2Repaired (e₁₂ 3 0 rfl) ≠ e₂₃ 1 2 rfl ∧
      cl30ToCl12Iso2Repaired (e₁₃ 3 0 rfl) = -e₂ 1 2 rfl ∧
      cl30ToCl12Iso2Repaired (e₂₃ 3 0 rfl) = -e₃ 1 2 rfl ∧
      cl30ToCl12Iso2Repaired (pseudoscalarI 3 0 rfl) = -pseudoscalarI 1 2 rfl := by
  refine ⟨cl30ToCl12Iso2Repaired_e₁₂, fun h => ?_, cl30ToCl12Iso2Repaired_e₁₃,
    cl30ToCl12Iso2Repaired_e₂₃, cl30ToCl12Iso2Repaired_I⟩
  rw [cl30ToCl12Iso2Repaired_e₁₂] at h
  have hc := congrArg (coeff₂₃ 1 2 rfl) h
  rw [e₂₃_mk 1 2 rfl, mkMV_neg, coeff₂₃_mkMV, coeff₂₃_mkMV] at hc; norm_num at hc

/-! ### 3. Erratum 3 (`Sec. 4.1, Eq. (4.3), L487–490`) -/

/-- Erratum 3(a): At `e₁ + e₂` in `Cl(3, 0)`, `Det(e₁ + e₂) = 4`, refuting both printed formulas
`(a_S^2 + a_I^2)^2` (`= 16`) and `a₊^2 + a₋^2` (`= 2`) in `Eq. (4.3)`. -/
theorem erratum3_cl30_det_eq_4_3_counterexample :
    mvDetReal (mkMV 3 0 rfl 0 1 1 0 0 0 0 0) = 4 ∧
      (expCl3012AS 1 1 1 0 0 0 0 ^ 2 + expCl3012AI 1 1 0 0 0 0 ^ 2) ^ 2 = 16 ∧
      expCl3012APos 1 1 1 0 0 0 0 ^ 2 + expCl3012ANeg 1 1 1 0 0 0 0 ^ 2 = 2 ∧
      mvDetReal (mkMV 3 0 rfl 0 1 1 0 0 0 0 0) ≠
        (expCl3012AS 1 1 1 0 0 0 0 ^ 2 + expCl3012AI 1 1 0 0 0 0 ^ 2) ^ 2 ∧
      mvDetReal (mkMV 3 0 rfl 0 1 1 0 0 0 0 0) ≠
        expCl3012APos 1 1 1 0 0 0 0 ^ 2 + expCl3012ANeg 1 1 1 0 0 0 0 ^ 2 := by
  have hdet : mvDetReal (mkMV 3 0 rfl 0 1 1 0 0 0 0 0) = 4 := by
    rw [mvDetReal_mkMV, sigWeight_30.1, sigWeight_30.2.1, sigWeight_30.2.2]; norm_num
  have h1 : (expCl3012AS 1 1 1 0 0 0 0 ^ 2 + expCl3012AI 1 1 0 0 0 0 ^ 2) ^ 2 = 16 := by
    rw [expCl3012AS_def, expCl3012AI_def]; norm_num
  have h2 : expCl3012APos 1 1 1 0 0 0 0 ^ 2 + expCl3012ANeg 1 1 1 0 0 0 0 ^ 2 = 2 := by
    rw [expCl3012_aPos_sq_add_aNeg_sq, expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def,
      show (1 ^ 2 + 1 * 1 ^ 2 + 1 * 0 ^ 2 - 1 * 0 ^ 2 - 1 * 0 ^ 2 - 0 ^ 2 : ℝ) ^ 2 +
        (2 * (0 * 0 - 1 * 0 + 1 * 0)) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hdet, h1, h2, by linarith, by linarith⟩

/-- Erratum 3(b): At `2 • e₁` in `Cl(1, 2)`, `Det(2 e₁) = 16`, refuting both printed formulas
`(a_S^2 + a_I^2)^2` (`= 256`) and `a₊^2 + a₋^2` (`= 4`) in `Eq. (4.3)`. -/
theorem erratum3_cl12_det_eq_4_3_counterexample :
    mvDetReal (mkMV 1 2 rfl 0 2 0 0 0 0 0 0) = 16 ∧
      (expCl3012AS (-1) 2 0 0 0 0 0 ^ 2 + expCl3012AI 2 0 0 0 0 0 ^ 2) ^ 2 = 256 ∧
      expCl3012APos (-1) 2 0 0 0 0 0 ^ 2 + expCl3012ANeg (-1) 2 0 0 0 0 0 ^ 2 = 4 ∧
      mvDetReal (mkMV 1 2 rfl 0 2 0 0 0 0 0 0) ≠
        (expCl3012AS (-1) 2 0 0 0 0 0 ^ 2 + expCl3012AI 2 0 0 0 0 0 ^ 2) ^ 2 ∧
      mvDetReal (mkMV 1 2 rfl 0 2 0 0 0 0 0 0) ≠
        expCl3012APos (-1) 2 0 0 0 0 0 ^ 2 + expCl3012ANeg (-1) 2 0 0 0 0 0 ^ 2 := by
  have hdet : mvDetReal (mkMV 1 2 rfl 0 2 0 0 0 0 0 0) = 16 := by
    rw [mvDetReal_mkMV, sigWeight_12.1, sigWeight_12.2.1, sigWeight_12.2.2]; norm_num
  have h1 : (expCl3012AS (-1) 2 0 0 0 0 0 ^ 2 + expCl3012AI 2 0 0 0 0 0 ^ 2) ^ 2 = 256 := by
    rw [expCl3012AS_def, expCl3012AI_def]; norm_num
  have h2 : expCl3012APos (-1) 2 0 0 0 0 0 ^ 2 + expCl3012ANeg (-1) 2 0 0 0 0 0 ^ 2 = 4 := by
    rw [expCl3012_aPos_sq_add_aNeg_sq, expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def,
      show (2 ^ 2 + (-1) * 0 ^ 2 + (-1) * 0 ^ 2 - (-1) * 0 ^ 2 - (-1) * 0 ^ 2 - 0 ^ 2 : ℝ) ^ 2 +
        (2 * (0 * 0 - 0 * 0 + 2 * 0)) ^ 2 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hdet, h1, h2, by linarith, by linarith⟩

/-! ### 4. Erratum 4 (`Sec. 4.1, L515–520`) -/

/-- Erratum 4: For `A = e₁ + e₁₂` in `Cl(3, 0)`, `|c| = 0`, yet the `e₁` and `e₁₂` coefficients of
`exp A = 1 + e₁ + e₁₂` equal `1 ≠ 0`, refuting `L515–520`. -/
theorem erratum4_cl30_normC_eq_zero_counterexample :
    expCl3012NormC 1 1 0 0 1 0 0 = 0 ∧
      coeff₁ 3 0 rfl (NormedSpace.exp (mkMV 3 0 rfl 0 1 0 0 1 0 0 0)) = 1 ∧
      coeff₁₂ 3 0 rfl (NormedSpace.exp (mkMV 3 0 rfl 0 1 0 0 1 0 0 0)) = 1 ∧
      coeff₁ 3 0 rfl (NormedSpace.exp (mkMV 3 0 rfl 0 1 0 0 1 0 0 0)) ≠ 0 ∧
      coeff₁₂ 3 0 rfl (NormedSpace.exp (mkMV 3 0 rfl 0 1 0 0 1 0 0 0)) ≠ 0 := by
  have hnc : expCl3012NormC 1 1 0 0 1 0 0 = 0 := by
    rw [expCl3012NormC_def, expCl3012AS_def, expCl3012AI_def]; norm_num
  have hexp := (exp_cl3012_of_normC_eq_zero 3 0 rfl 1 (Or.inl ⟨rfl, rfl, rfl⟩)
    0 1 0 0 1 0 0 0 hnc).2
  have hsimp : NormedSpace.exp (mkMV 3 0 rfl 0 1 0 0 1 0 0 0) =
      mkMV 3 0 rfl 1 1 0 0 1 0 0 0 := by
    rw [hexp, Real.exp_zero, Real.cos_zero, Real.sin_zero]
    simp only [one_smul, zero_smul, add_zero, one_mul]
    rw [← mkMV_one 3 0 rfl, mkMV_add]; norm_num
  rw [hsimp, coeff₁_mkMV, coeff₁₂_mkMV]
  exact ⟨hnc, rfl, rfl, one_ne_zero, one_ne_zero⟩

/-! ### 5. Erratum 5 (`Sec. 5.1, L625–628`) -/

/-- Erratum 5: For `A = e₂ + e₃` in `Cl(2, 1)`, both `a₊^2 = 0` and `a₋^2 = 0`, yet the `e₂` and
`e₃` coefficients of `exp A = 1 + e₂ + e₃` equal `1 ≠ 0`, refuting `L625–628`. -/
theorem erratum5_cl21_both_zero_counterexample :
    expCl21APosSq 0 1 1 0 0 0 = 0 ∧ expCl21ANegSq 0 1 1 0 0 0 = 0 ∧
      coeff₂ 2 1 rfl (NormedSpace.exp (mkMV 2 1 rfl 0 0 1 1 0 0 0 0)) = 1 ∧
      coeff₃ 2 1 rfl (NormedSpace.exp (mkMV 2 1 rfl 0 0 1 1 0 0 0 0)) = 1 ∧
      coeff₂ 2 1 rfl (NormedSpace.exp (mkMV 2 1 rfl 0 0 1 1 0 0 0 0)) ≠ 0 ∧
      coeff₃ 2 1 rfl (NormedSpace.exp (mkMV 2 1 rfl 0 0 1 1 0 0 0 0)) ≠ 0 := by
  have hp : expCl21APosSq 0 1 1 0 0 0 = 0 := by rw [expCl21APosSq_def]; norm_num
  have hm : expCl21ANegSq 0 1 1 0 0 0 = 0 := by rw [expCl21ANegSq_def]; norm_num
  have hexp := exp_cl21_of_both_zero 0 0 1 1 0 0 0 0 hp hm
  have hsimp : NormedSpace.exp (mkMV 2 1 rfl 0 0 1 1 0 0 0 0) =
      mkMV 2 1 rfl 1 0 1 1 0 0 0 0 := by
    rw [hexp, Real.exp_zero, neg_zero, Real.exp_zero]; congr 1 <;> norm_num
  rw [hsimp, coeff₂_mkMV, coeff₃_mkMV]
  exact ⟨hp, hm, rfl, rfl, one_ne_zero, one_ne_zero⟩

/-! ### 6. Erratum 6 (`Sec. 7, Eq. (7.2), L770`) -/

private lemma pseudoscalarIC_involute (p q : ℕ) (hpq : p + q = 3) :
    CliffordAlgebra.involute (pseudoscalarIC p q hpq) = -pseudoscalarIC p q hpq := by
  simp only [pseudoscalarIC_def, pseudoscalarI_def, e₁_def, e₂_def, e₃_def, basisVec_def,
    map_mul, realToComplexClifford_ι, involute_ι, neg_mul, mul_neg, neg_neg]

private lemma gaSinC_one_eq (p q : ℕ) :
    gaSinC (1 : CliffordAlgebra (complexCliffordForm p q)) =
      Real.sin 1 • (1 : CliffordAlgebra (complexCliffordForm p q)) := by
  let A := CliffordAlgebra (complexCliffordForm p q)
  have _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _
  let φ : ℂ →ₐ[ℝ] A := (Algebra.ofId ℂ A).restrictScalars ℝ
  have hφ_exp : ∀ z : ℂ, NormedSpace.exp (algebraMap ℂ A z) = algebraMap ℂ A (Complex.exp z) :=
    fun z => by
      simpa [φ, Complex.exp_eq_exp_ℂ] using
        (NormedSpace.map_exp φ (LinearMap.continuous_of_finiteDimensional φ.toLinearMap) z).symm
  rw [gaSinC_def, Algebra.smul_def Complex.I (1 : A), mul_one, ← map_neg, hφ_exp, hφ_exp,
    ← map_sub, Algebra.smul_def, ← map_mul]
  have hsin : ((1 / 2 : ℂ) * Complex.I) * (Complex.exp (-Complex.I) - Complex.exp Complex.I) =
      (Real.sin 1 : ℂ) := by
    rw [← Complex.ofReal_one, Complex.ofReal_sin, Complex.sin]
    simp only [Complex.ofReal_one, one_mul, neg_mul]; ring
  rw [hsin, ← Complex.coe_algebraMap, ← IsScalarTower.algebraMap_apply ℝ ℂ A,
    Algebra.algebraMap_eq_smul_one]

/-- Erratum 6: For both `Cl(0, 3)` and `Cl(2, 1)`, the printed `Eq. (7.2)` expression
`(i / 2) * (exp (-i I A) - exp (i I A))` (`L770`) at `A = 1` evaluates to `(sin 1) • I`, which
differs from `gaSinC 1 = (sin 1) • 1`. -/
theorem erratum6_cl03_cl21_sin_eq_7_2 (p q : ℕ) (hpq : p + q = 3)
    (h : (p = 0 ∧ q = 3) ∨ (p = 2 ∧ q = 1)) :
    let Ic := pseudoscalarIC p q hpq
    let printed := ((1 / 2 : ℂ) * Complex.I) •
      (NormedSpace.exp (-(Complex.I • Ic * (1 : CliffordAlgebra (complexCliffordForm p q)))) -
        NormedSpace.exp (Complex.I • Ic * 1))
    printed = Real.sin 1 • Ic ∧
      gaSinC (1 : CliffordAlgebra (complexCliffordForm p q)) =
        Real.sin 1 • (1 : CliffordAlgebra (complexCliffordForm p q)) ∧
      printed ≠ gaSinC (1 : CliffordAlgebra (complexCliffordForm p q)) := by
  dsimp only
  set Ic := pseudoscalarIC p q hpq
  set printed := ((1 / 2 : ℂ) * Complex.I) •
    (NormedSpace.exp (-(Complex.I • Ic * (1 : CliffordAlgebra (complexCliffordForm p q)))) -
      NormedSpace.exp (Complex.I • Ic * 1))
  have htrue := gaSinC_one_eq p q
  have hIc2 : Ic * Ic = 1 := pseudoscalarIC_sq_one hpq h
  have hrep := gaSinC_eq_cl03_cl21 hpq h (1 : CliffordAlgebra (complexCliffordForm p q))
  have hmul : Ic * gaSinC (1 : CliffordAlgebra (complexCliffordForm p q)) = printed := by
    rw [hrep, ← mul_assoc, mul_smul_comm, mul_smul_comm, hIc2, smul_mul_assoc, smul_mul_assoc,
      one_mul, ← mul_smul]
  have hprint : printed = Real.sin 1 • Ic := by rw [← hmul, htrue, mul_smul_comm, mul_one]
  refine ⟨hprint, htrue, fun heq => ?_⟩
  rw [hprint, htrue, Algebra.smul_def, Algebra.smul_def, mul_one,
    IsScalarTower.algebraMap_apply ℝ ℂ (CliffordAlgebra (complexCliffordForm p q))] at heq
  have hinv := congrArg CliffordAlgebra.involute heq
  rw [map_mul, AlgHom.commutes, pseudoscalarIC_involute p q hpq, mul_neg] at hinv
  have hneg : -(algebraMap ℂ (CliffordAlgebra (complexCliffordForm p q))
      (algebraMap ℝ ℂ (Real.sin 1))) =
      algebraMap ℂ (CliffordAlgebra (complexCliffordForm p q)) (algebraMap ℝ ℂ (Real.sin 1)) := by
    calc -(algebraMap ℂ _ (algebraMap ℝ ℂ (Real.sin 1)))
        = -(algebraMap ℂ _ (algebraMap ℝ ℂ (Real.sin 1)) * Ic) := by rw [heq]
      _ = algebraMap ℂ _ (algebraMap ℝ ℂ (Real.sin 1)) := hinv
  have htr := congrArg (CliffordAlgebra.scalarTrace (complexCliffordForm p q)) hneg
  rw [map_neg, scalarTrace_algebraMap, Complex.coe_algebraMap, ← Complex.ofReal_neg,
    Complex.ofReal_inj] at htr
  linarith [sin_one_pos]

/-- Specialization of `erratum6_cl03_cl21_sin_eq_7_2` to `Cl(0, 3)`. -/
theorem erratum6_cl03_sin_eq_7_2 :
    let Ic := pseudoscalarIC 0 3 rfl
    let printed := ((1 / 2 : ℂ) * Complex.I) •
      (NormedSpace.exp (-(Complex.I • Ic * (1 : CliffordAlgebra (complexCliffordForm 0 3)))) -
        NormedSpace.exp (Complex.I • Ic * 1))
    printed = Real.sin 1 • Ic ∧
      gaSinC (1 : CliffordAlgebra (complexCliffordForm 0 3)) =
        Real.sin 1 • (1 : CliffordAlgebra (complexCliffordForm 0 3)) ∧
      printed ≠ gaSinC (1 : CliffordAlgebra (complexCliffordForm 0 3)) :=
  erratum6_cl03_cl21_sin_eq_7_2 0 3 rfl (Or.inl ⟨rfl, rfl⟩)

/-- Specialization of `erratum6_cl03_cl21_sin_eq_7_2` to `Cl(2, 1)`. -/
theorem erratum6_cl21_sin_eq_7_2 :
    let Ic := pseudoscalarIC 2 1 rfl
    let printed := ((1 / 2 : ℂ) * Complex.I) •
      (NormedSpace.exp (-(Complex.I • Ic * (1 : CliffordAlgebra (complexCliffordForm 2 1)))) -
        NormedSpace.exp (Complex.I • Ic * 1))
    printed = Real.sin 1 • Ic ∧
      gaSinC (1 : CliffordAlgebra (complexCliffordForm 2 1)) =
        Real.sin 1 • (1 : CliffordAlgebra (complexCliffordForm 2 1)) ∧
      printed ≠ gaSinC (1 : CliffordAlgebra (complexCliffordForm 2 1)) :=
  erratum6_cl03_cl21_sin_eq_7_2 2 1 rfl (Or.inr ⟨rfl, rfl⟩)

/-! ### 7. Erratum 7 (`Sec. 8.1, L872–874, L885, L891–896, L910–913, L923`) -/

/-- Erratum 7(a): Printed intermediate `B_rot` (`L872–874`) at `σ = 1, B0 = 0, B1 = 1, ω = 1,
t = π / 4` has `e₂`-coefficient `1 ≠ 0` and therefore does not equal `B₁ e₁ + B₀ e₃` or
`S̃ B S`. -/
theorem erratum7a_rotatingFrame_printed_counterexample :
    let B0 : ℝ := 0; let B1 : ℝ := 1; let ω : ℝ := 1; let σ : ℝ := 1; let t := Real.pi / 4
    let printed := B0 • e₃ 3 0 rfl +
      B1 • Real.cos (σ * ω * t) •
        (Real.cos (ω * t) • e₁ 3 0 rfl + (σ * Real.sin (ω * t)) • e₂ 3 0 rfl) +
      B1 • Real.sin (σ * ω * t) •
        (Real.cos (ω * t) • e₂ 3 0 rfl + (σ * Real.sin (ω * t)) • e₁ 3 0 rfl)
    σ ^ 2 = 1 ∧ coeff₁ 3 0 rfl printed = 1 ∧ coeff₂ 3 0 rfl printed = 1 ∧
      coeff₂ 3 0 rfl printed ≠ 0 ∧ printed ≠ B1 • e₁ 3 0 rfl + B0 • e₃ 3 0 rfl ∧
      printed ≠ reversion (spinRotor ω σ t) * magneticField B0 B1 ω σ t * spinRotor ω σ t := by
  dsimp only
  have hs2 : 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 := by
    rw [show 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = Real.sin (2 * (Real.pi / 4)) by
        rw [Real.sin_two_mul]; ring,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hmk : (0 : ℝ) • e₃ 3 0 rfl +
      (1 : ℝ) • Real.cos (1 * 1 * (Real.pi / 4)) •
        (Real.cos (1 * (Real.pi / 4)) • e₁ 3 0 rfl +
          (1 * Real.sin (1 * (Real.pi / 4))) • e₂ 3 0 rfl) +
      (1 : ℝ) • Real.sin (1 * 1 * (Real.pi / 4)) •
        (Real.cos (1 * (Real.pi / 4)) • e₂ 3 0 rfl +
          (1 * Real.sin (1 * (Real.pi / 4))) • e₁ 3 0 rfl) =
      mkMV 3 0 rfl 0 1 1 0 0 0 0 0 := by
    rw [e₁_mk, e₂_mk, e₃_mk]; simp only [mkMV_smul, mkMV_add]
    apply ext_mv 3 0 rfl <;>
      simp only [coeff₀_mkMV, coeff₁_mkMV, coeff₂_mkMV, coeff₃_mkMV,
        coeff₁₂_mkMV, coeff₁₃_mkMV, coeff₂₃_mkMV, coeff₁₂₃_mkMV] <;>
      ring_nf
    · simp
    · rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring]; linarith [hs2]
  have htrue : (1 : ℝ) • e₁ 3 0 rfl + (0 : ℝ) • e₃ 3 0 rfl = mkMV 3 0 rfl 0 1 0 0 0 0 0 0 := by
    rw [e₁_mk, e₃_mk, mkMV_smul, mkMV_smul, mkMV_add]; congr 1 <;> ring
  have hneq : mkMV 3 0 rfl 0 1 1 0 0 0 0 0 ≠ mkMV 3 0 rfl 0 1 0 0 0 0 0 0 := fun h => by
    have hc := congrArg (coeff₂ 3 0 rfl) h; rw [coeff₂_mkMV, coeff₂_mkMV] at hc; norm_num at hc
  refine ⟨by norm_num, by rw [hmk, coeff₁_mkMV], by rw [hmk, coeff₂_mkMV],
    by rw [hmk, coeff₂_mkMV]; norm_num, by rw [hmk, htrue]; exact hneq, ?_⟩
  rw [rotatingFrame_magneticField 0 1 1 1 (Real.pi / 4) (by norm_num), hmk, htrue]; exact hneq

/-- Repaired intermediate expansion of `S̃(t) B(t) S(t)` (`expdim3D.tex:872–874`): restoring the
minus sign on `e₂ cos(ω t)` in the final term (`-e₂ cos(ω t) + σ e₁ sin(ω t)`) yields an exact
identity for all `B0 B1 ω σ t : ℝ`. -/
theorem erratum7a_rotatingFrame_repaired_intermediate (B0 B1 ω σ t : ℝ) :
    reversion (spinRotor ω σ t) * magneticField B0 B1 ω σ t * spinRotor ω σ t =
      B0 • e₃ 3 0 rfl +
        B1 • Real.cos (σ * ω * t) •
          (Real.cos (ω * t) • e₁ 3 0 rfl + (σ * Real.sin (ω * t)) • e₂ 3 0 rfl) +
        B1 • Real.sin (σ * ω * t) •
          (-(Real.cos (ω * t) • e₂ 3 0 rfl) + (σ * Real.sin (ω * t)) • e₁ 3 0 rfl) := by
  rw [reversion_spinRotor, spinRotor_eq_cos_sin, magneticField_def, sub_eq_add_neg, ← neg_smul,
    ← mkMV_one 3 0 rfl, e₁_mk, e₂_mk, e₃_mk, e₁₂_mk]
  simp only [mkMV_smul, mkMV_add, mkMV_neg, mkMV_mul, sigWeight_30]
  set θ : ℝ := σ * ω * t / 2
  have hc2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = Real.cos (σ * ω * t) := by
    rw [← Real.cos_two_mul', show 2 * θ = σ * ω * t by ring]
  have hs2 : 2 * Real.sin θ * Real.cos θ = Real.sin (σ * ω * t) := by
    rw [show 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) by rw [Real.sin_two_mul],
      show 2 * θ = σ * ω * t by ring]
  apply ext_mv 3 0 rfl <;>
    simp only [coeff₀_mkMV, coeff₁_mkMV, coeff₂_mkMV, coeff₃_mkMV,
      coeff₁₂_mkMV, coeff₁₃_mkMV, coeff₂₃_mkMV, coeff₁₂₃_mkMV]
  · ring
  · calc _ = B1 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * Real.cos (ω * t) +
          (2 * Real.sin θ * Real.cos θ) * (σ * Real.sin (ω * t))) := by ring
      _ = _ := by rw [hc2, hs2]; ring
  · calc _ = B1 * ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (σ * Real.sin (ω * t)) -
          (2 * Real.sin θ * Real.cos θ) * Real.cos (ω * t)) := by ring
      _ = _ := by rw [hc2, hs2]; ring
  · calc _ = B0 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = _ := by rw [Real.cos_sq_add_sin_sq]; ring
  all_goals ring

/-- Flipping only `+ σ e₁ sin(ω t)` to `- σ e₁ sin(ω t)` in `expdim3D.tex:872–874` (leaving
`+ e₂ cos(ω t)`) yields `e₂ ≠ e₁` at `σ = 1, B0 = 0, B1 = 1, ω = 1, t = π / 4`. -/
theorem erratum7a_single_sign_flip_counterexample :
    let B0 : ℝ := 0; let B1 : ℝ := 1; let ω : ℝ := 1; let σ : ℝ := 1; let t := Real.pi / 4
    let flipped := B0 • e₃ 3 0 rfl +
      B1 • Real.cos (σ * ω * t) •
        (Real.cos (ω * t) • e₁ 3 0 rfl + (σ * Real.sin (ω * t)) • e₂ 3 0 rfl) +
      B1 • Real.sin (σ * ω * t) •
        (Real.cos (ω * t) • e₂ 3 0 rfl - (σ * Real.sin (ω * t)) • e₁ 3 0 rfl)
    σ ^ 2 = 1 ∧ flipped = e₂ 3 0 rfl ∧ flipped ≠ B1 • e₁ 3 0 rfl + B0 • e₃ 3 0 rfl ∧
      flipped ≠ reversion (spinRotor ω σ t) * magneticField B0 B1 ω σ t * spinRotor ω σ t := by
  dsimp only
  have hc2 : Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 2 = 0 := by
    rw [← Real.cos_two_mul', show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hs2 : 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = 1 := by
    rw [show 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) = Real.sin (2 * (Real.pi / 4)) by
        rw [Real.sin_two_mul]; ring,
      show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hfl : (0 : ℝ) • e₃ 3 0 rfl +
      (1 : ℝ) • Real.cos (1 * 1 * (Real.pi / 4)) •
        (Real.cos (1 * (Real.pi / 4)) • e₁ 3 0 rfl +
          (1 * Real.sin (1 * (Real.pi / 4))) • e₂ 3 0 rfl) +
      (1 : ℝ) • Real.sin (1 * 1 * (Real.pi / 4)) •
        (Real.cos (1 * (Real.pi / 4)) • e₂ 3 0 rfl -
          (1 * Real.sin (1 * (Real.pi / 4))) • e₁ 3 0 rfl) = e₂ 3 0 rfl := by
    rw [e₁_mk, e₂_mk, e₃_mk, sub_eq_add_neg]; simp only [mkMV_smul, mkMV_add, mkMV_neg]
    apply ext_mv 3 0 rfl <;>
      simp only [coeff₀_mkMV, coeff₁_mkMV, coeff₂_mkMV, coeff₃_mkMV,
        coeff₁₂_mkMV, coeff₁₃_mkMV, coeff₂₃_mkMV, coeff₁₂₃_mkMV]
    · ring
    · rw [show (1 : ℝ) * 1 * (Real.pi / 4) = Real.pi / 4 by ring, one_mul]
      calc _ = Real.cos (Real.pi / 4) ^ 2 - Real.sin (Real.pi / 4) ^ 2 := by ring
        _ = 0 := hc2
    · rw [show (1 : ℝ) * 1 * (Real.pi / 4) = Real.pi / 4 by ring, one_mul]
      calc _ = 2 * Real.cos (Real.pi / 4) * Real.sin (Real.pi / 4) := by ring
        _ = 1 := hs2
    all_goals ring
  have htrue : (1 : ℝ) • e₁ 3 0 rfl + (0 : ℝ) • e₃ 3 0 rfl = e₁ 3 0 rfl := by
    simp only [zero_smul, add_zero, one_smul]
  have hneq : e₂ 3 0 rfl ≠ e₁ 3 0 rfl := fun h => by
    have hc := congrArg (coeff₁ 3 0 rfl) h
    rw [e₁_mk, e₂_mk, coeff₁_mkMV, coeff₁_mkMV] at hc; norm_num at hc
  refine ⟨by norm_num, hfl, by rw [hfl, htrue]; exact hneq, ?_⟩
  rw [rotatingFrame_magneticField 0 1 1 1 (Real.pi / 4) (by norm_num), hfl, htrue]; exact hneq

/-- Erratum 7(b): Printed `Eq. (8.5)` (`L885`) omits the time variable `t` inside `exp`, so at
`B0 = 0, B1 = 1, γ = 1, ω = 0, σ = 1` it defines a constant spinor with zero derivative that fails
the rotating-frame ODE `Eq. (8.4)` (and the initial condition `ψ(0) = 1`). -/
theorem erratum7b_eq_8_5_missing_t_counterexample :
    let ψPrinted : ℝ → CliffordAlgebra (realCliffordForm 3 0) :=
      fun s => spinRotor 0 1 s * NormedSpace.exp (rotatingGenerator 0 1 1 0 1) * 1
    (1 : ℝ) ^ 2 = 1 ∧
      ¬ HasDerivAt (fun s => reversion (spinRotor 0 1 s) * ψPrinted s)
        (rotatingGenerator 0 1 1 0 1 * (reversion (spinRotor 0 1 0) * ψPrinted 0)) 0 ∧
      ψPrinted 0 ≠ 1 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> dsimp only
  · have hconst : (fun s => reversion (spinRotor 0 1 s) *
        (spinRotor 0 1 s * NormedSpace.exp (rotatingGenerator 0 1 1 0 1) * 1)) =
        fun _ => NormedSpace.exp (rotatingGenerator 0 1 1 0 1) := by
      ext s; rw [mul_one, ← mul_assoc, rev_mul_spinRotor, one_mul]
    rw [hconst]; intro hd
    have h0 := (hasDerivAt_const (0 : ℝ) (NormedSpace.exp (rotatingGenerator 0 1 1 0 1))).unique hd
    rw [spinRotor_zero, ← mkMV_one 3 0 rfl, reversion_mkMV, neg_zero, mkMV_one,
      one_mul, mul_one, one_mul] at h0
    have hG0 : rotatingGenerator 0 1 1 0 1 = 0 := by
      calc rotatingGenerator 0 1 1 0 1
          = (rotatingGenerator 0 1 1 0 1 * NormedSpace.exp (rotatingGenerator 0 1 1 0 1)) *
              NormedSpace.exp (-rotatingGenerator 0 1 1 0 1) := by
            rw [mul_assoc, exp_mul_exp_neg_clifford, mul_one]
        _ = 0 * NormedSpace.exp (-rotatingGenerator 0 1 1 0 1) := by rw [← h0]
        _ = 0 := zero_mul _
    rw [rotatingGenerator_def, e₁₂_mk, e₂₃_mk, mkMV_smul, mkMV_smul, mkMV_add, mkMV_smul] at hG0
    have hc := congrArg (coeff₂₃ 3 0 rfl) hG0
    rw [← mkMV_zero 3 0 rfl, coeff₂₃_mkMV, coeff₂₃_mkMV] at hc; norm_num at hc
  · rw [spinRotor_zero, one_mul, mul_one]
    have hexp := exp_bivector_cl30_sinc 0 0 (1 / 2); dsimp only at hexp
    have hG : rotatingGenerator 0 1 1 0 1 = mkMV 3 0 rfl 0 0 0 0 0 0 (1 / 2) 0 := by
      rw [rotatingGenerator_def, e₁₂_mk, e₂₃_mk, mkMV_smul, mkMV_smul, mkMV_add, mkMV_smul]
      congr 1 <;> norm_num
    rw [hG, hexp, show Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2 + (1 / 2) ^ 2) = 1 / 2 by
      rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (1 / 2) ^ 2 = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
    intro h1
    have hc := congrArg (coeff₂₃ 3 0 rfl) h1
    rw [← mkMV_one 3 0 rfl] at hc
    simp only [mkMV_smul, mkMV_add, coeff₂₃_mkMV] at hc
    rw [Real.sinc_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hc
    linarith [sin_half_pos]

/-- Erratum 7(c): Printed `Eq. (8.6)` (`L891–896`) at `B0 = 0, B1 = 2, γ = 1, ω = 0, σ = 1, t = 1`
(`α = 1`) fails unitarity `ψ(1) ψ̃(1) = 1` (since `1 + 3 sin²(1/2) > 1`), fails the `Eq. (8.2)`
derivative at `t = 1`, and differs from `pauliSchrodingerSolution 0 2 1 0 1 1 1`. -/
theorem erratum7c_eq_8_6_printed_counterexample :
    let α := (1 / 2 : ℝ) * Real.sqrt ((1 * 0 + 1 * 0) ^ 2 + (1 * 2) ^ 2)
    let ψPrinted : ℝ → CliffordAlgebra (realCliffordForm 3 0) := fun s =>
      spinRotor 0 1 s *
        (Real.cos (α * s / 2) • 1 + α⁻¹ • Real.sin (α * s / 2) •
          ((1 * 2 : ℝ) • e₂₃ 3 0 rfl + (1 * 0 + 1 * 0 : ℝ) • e₁₂ 3 0 rfl)) * 1
    α = 1 ∧ ψPrinted 1 * reversion (ψPrinted 1) =
        (1 + 3 * Real.sin (1 / 2) ^ 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) ∧
      1 < 1 + 3 * Real.sin (1 / 2) ^ 2 ∧ ψPrinted 1 * reversion (ψPrinted 1) ≠ 1 ∧
      ¬ HasDerivAt ψPrinted
        ((1 / 2 * 1 : ℝ) • (pseudoscalarI 3 0 rfl * magneticField 0 2 0 1 1 * ψPrinted 1)) 1 ∧
      ψPrinted 1 ≠ pauliSchrodingerSolution 0 2 1 0 1 1 1 := by
  have hα : (1 / 2 : ℝ) * Real.sqrt ((1 * 0 + 1 * 0) ^ 2 + (1 * 2) ^ 2) = 1 := by
    rw [show (1 * 0 + 1 * 0 : ℝ) ^ 2 + (1 * 2) ^ 2 = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  dsimp only; rw [hα]
  have hval : ∀ s : ℝ, spinRotor 0 1 s * (Real.cos (1 * s / 2) • 1 +
      (1 : ℝ)⁻¹ • Real.sin (1 * s / 2) •
        ((1 * 2 : ℝ) • e₂₃ 3 0 rfl + (1 * 0 + 1 * 0 : ℝ) • e₁₂ 3 0 rfl)) * 1 =
      mkMV 3 0 rfl (Real.cos (s / 2)) 0 0 0 0 0 (2 * Real.sin (s / 2)) 0 := by
    intro s
    rw [show spinRotor 0 1 s = 1 by rw [spinRotor_eq_cos_sin]; simp, one_mul, mul_one,
      inv_one, one_smul, one_mul, ← mkMV_one 3 0 rfl, e₂₃_mk, e₁₂_mk]
    simp only [mkMV_smul, mkMV_add]; congr 1 <;> ring
  have h1_lt : 1 < 1 + 3 * Real.sin (1 / 2) ^ 2 := by linarith [sq_pos_of_pos sin_half_pos]
  have hnorm : mkMV 3 0 rfl (Real.cos (1 / 2)) 0 0 0 0 0 (2 * Real.sin (1 / 2)) 0 *
      reversion (mkMV 3 0 rfl (Real.cos (1 / 2)) 0 0 0 0 0 (2 * Real.sin (1 / 2)) 0) =
      (1 + 3 * Real.sin (1 / 2) ^ 2) • (1 : CliffordAlgebra (realCliffordForm 3 0)) := by
    rw [reversion_mkMV, mkMV_mul, ← mkMV_one 3 0 rfl, mkMV_smul]; simp only [sigWeight_30]
    congr 1
    · calc _ = (Real.cos (1 / 2) ^ 2 + Real.sin (1 / 2) ^ 2) + 3 * Real.sin (1 / 2) ^ 2 := by ring
        _ = (1 + 3 * Real.sin (1 / 2) ^ 2) * 1 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    all_goals ring
  refine ⟨rfl, by rw [hval 1]; exact hnorm, h1_lt, ?_, ?_, ?_⟩
  · rw [hval 1, hnorm]; intro heq; have hc := congrArg (coeff₀ 3 0) heq
    rw [← mkMV_one 3 0 rfl, mkMV_smul, coeff₀_mkMV, coeff₀_mkMV, mul_one] at hc; linarith
  · rw [funext hval]; intro hd
    have hcos : HasDerivAt (fun u : ℝ => Real.cos (u / 2)) (-Real.sin (1 / 2) * (1 / 2)) 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).div_const 2).cos
    have hsin : HasDerivAt (fun u : ℝ => 2 * Real.sin (u / 2)) (Real.cos (1 / 2)) 1 :=
      (((hasDerivAt_id (1 : ℝ)).div_const 2).sin.const_mul 2).congr_deriv
        (by change 2 * (Real.cos (1 / 2) * (1 / 2)) = Real.cos (1 / 2); ring)
    have hd_calc := hasDerivAt_mkMV 3 0 rfl hcos (hasDerivAt_const 1 0) (hasDerivAt_const 1 0)
      (hasDerivAt_const 1 0) (hasDerivAt_const 1 0) (hasDerivAt_const 1 0) hsin
      (hasDerivAt_const 1 0)
    have heq := hd_calc.unique hd
    rw [hval 1, magneticField_def, e₁_mk, e₂_mk, e₃_mk, show pseudoscalarI 3 0 rfl =
        mkMV 3 0 rfl 0 0 0 0 0 0 0 1 by simp [mkMV_def]] at heq
    simp only [mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, sub_zero,
      Real.cos_zero, Real.sin_zero, mkMV_smul, mkMV_add, mkMV_mul, sigWeight_30] at heq
    have hc := congrArg (coeff₀ 3 0) heq; rw [coeff₀_mkMV, coeff₀_mkMV] at hc
    linarith [sin_half_pos]
  · rw [hval 1]; intro hsol; have hc := congrArg (coeff₀ 3 0) hsol
    have htrue : pauliSchrodingerSolution 0 2 1 0 1 1 1 =
        mkMV 3 0 rfl (Real.cos 1) 0 0 0 0 0 (Real.sin 1) 0 := by
      rw [pauliSchrodingerSolution_eq_expanded 0 2 1 0 1 1 1 (by norm_num)]
      rw [hα, show spinRotor 0 1 1 = 1 by rw [spinRotor_eq_cos_sin]; simp,
        one_mul, mul_one, ← mkMV_one 3 0 rfl, e₂₃_mk, e₁₂_mk]
      simp only [one_mul, mul_one, mul_zero, add_zero, zero_add,
        mkMV_smul, mkMV_add]; congr 1; ring
    rw [htrue, coeff₀_mkMV, coeff₀_mkMV] at hc
    have hlt : Real.cos 1 < Real.cos (1 / 2) :=
      Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.two_le_pi]⟩
        ⟨by norm_num, by linarith [Real.two_le_pi]⟩ (by norm_num)
    linarith

/-- Erratum 7(d): Printed `Eq. (8.7)` (`L910–913`) at `B0 = 0, B1 = 1, γ = 1, ω = 0, σ = 1, t = 1`
has nonzero scalar coefficient `-2 sin²(1/4) ≠ 0`, whereas the true `spinDownComponent` has scalar
coefficient `0`. -/
theorem erratum7d_eq_8_7_printed_counterexample :
    let α := (1 / 2 : ℝ) * Real.sqrt ((1 * 0 + 1 * 0) ^ 2 + (1 * 1) ^ 2)
    let ψDownPrinted := α⁻¹ • (Real.sin (α * 1 / 2) •
      (Real.cos (α * 1 / 2) • e₁₂ 3 0 rfl - Real.sin (1 * α * 1 / 2) • 1))
    α = 1 / 2 ∧ coeff₀ 3 0 ψDownPrinted = -2 * Real.sin (1 / 4) ^ 2 ∧
      coeff₀ 3 0 ψDownPrinted ≠ 0 ∧
      coeff₀ 3 0 (spinDownComponent (pauliSchrodingerSolution 0 1 1 0 1 1 1)) = 0 ∧
      ψDownPrinted ≠ spinDownComponent (pauliSchrodingerSolution 0 1 1 0 1 1 1) := by
  have hα : (1 / 2 : ℝ) * Real.sqrt ((1 * 0 + 1 * 0) ^ 2 + (1 * 1) ^ 2) = 1 / 2 := by norm_num
  dsimp only; rw [hα]
  have htrue : spinDownComponent (pauliSchrodingerSolution 0 1 1 0 1 1 1) =
      mkMV 3 0 rfl 0 0 0 0 (Real.sin (1 / 2)) 0 0 0 := by
    rw [spinDownComponent_pauliSchrodinger 0 1 1 0 1 1 (by norm_num) (by norm_num)]
    rw [show (1 / 2 : ℝ) * Real.sqrt ((1 * 0 + 1 * 0) ^ 2 + (1 * 1) ^ 2) = 1 / 2 by norm_num,
      ← mkMV_one 3 0 rfl, e₁₂_mk]
    simp only [mul_zero, zero_div, mul_one, Real.cos_zero, Real.sin_zero, mkMV_smul, mkMV_sub]
    congr 1 <;> ring
  have hpr : (1 / 2 : ℝ)⁻¹ • (Real.sin (1 / 2 * 1 / 2) •
      (Real.cos (1 / 2 * 1 / 2) • e₁₂ 3 0 rfl - Real.sin (1 * (1 / 2) * 1 / 2) • 1)) =
      mkMV 3 0 rfl (-2 * Real.sin (1 / 4) ^ 2) 0 0 0
        (2 * Real.sin (1 / 4) * Real.cos (1 / 4)) 0 0 0 := by
    rw [show (1 / 2 : ℝ) * 1 / 2 = 1 / 4 by norm_num,
      show (1 : ℝ) * (1 / 2) * 1 / 2 = 1 / 4 by norm_num,
      ← mkMV_one 3 0 rfl, e₁₂_mk]
    simp only [mkMV_smul, mkMV_sub]; congr 1 <;> ring
  have hne0 : -2 * Real.sin (1 / 4) ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos sin_quarter_pos]
  refine ⟨rfl, by rw [hpr, coeff₀_mkMV], by rw [hpr, coeff₀_mkMV]; exact hne0,
    by rw [htrue, coeff₀_mkMV], fun heq => ?_⟩
  have hc := congrArg (coeff₀ 3 0) heq
  rw [hpr, htrue, coeff₀_mkMV, coeff₀_mkMV] at hc; exact hne0 hc

/-- Erratum 7(e): The printed anticlockwise (`σ = 1`) resonance condition `ω - ω₀ = 0` (`L923`)
fails at `ω = 1, ω0 = 1, σ = 1, ω1 = 1, t = π`: even though `ω - ω₀ = 0`,
`spinDownProb 1 1 1 1 π ≤ 1 / 5 < 1 = sin(ω₁ π / 2)^2`. -/
theorem erratum7e_anticlockwise_resonance_counterexample :
    (1 : ℝ) - 1 = 0 ∧ (1 : ℝ) ^ 2 = 1 ∧ (1 : ℝ) ≠ 0 ∧
      spinDownProb 1 1 1 1 Real.pi ≤ 1 / 5 ∧ Real.sin (1 * Real.pi / 2) ^ 2 = 1 ∧
      spinDownProb 1 1 1 1 Real.pi < Real.sin (1 * Real.pi / 2) ^ 2 ∧
      spinDownProb 1 1 1 1 Real.pi ≠ Real.sin (1 * Real.pi / 2) ^ 2 := by
  have hprob : spinDownProb 1 1 1 1 Real.pi =
      Real.sin ((1 / 2) * Real.pi * Real.sqrt 5) ^ 2 / 5 := by
    rw [spinDownProb_def, show ((1 : ℝ) * 1 + 1) ^ 2 + 1 ^ 2 = 5 by norm_num, one_mul,
      div_pow, Real.sq_sqrt (by norm_num)]
  have hle : spinDownProb 1 1 1 1 Real.pi ≤ 1 / 5 := by
    rw [hprob]; exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by norm_num)
  have hsin : Real.sin (1 * Real.pi / 2) ^ 2 = 1 := by
    rw [one_mul, Real.sin_pi_div_two, one_pow]
  have hlt : spinDownProb 1 1 1 1 Real.pi < Real.sin (1 * Real.pi / 2) ^ 2 := by linarith
  exact ⟨sub_self 1, one_pow 2, one_ne_zero, hle, hsin, hlt, hlt.ne⟩

/-! ### 8. Erratum 8 (`Sec. 8.2, L962–967, L988–993`) -/

/-- Erratum 8(a): Table 1 (`L962–967`) fails as an `ℝ`-algebra homomorphism `Cl⁺(1, 3) →ₐ[ℝ]
Cl(3, 0)`, because `e₁₂ * e₁₃ = -e₂₃` in `Cl⁺(1, 3)` whereas `e₁ * e₂ = e₁₂` in `Cl(3, 0)`. -/
theorem erratum8_cl13_table1_impossible :
    ¬ ∃ f : even (realCliffordForm 1 3) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0),
      f (e13_ij 0 1) = e₁ 3 0 rfl ∧ f (e13_ij 0 2) = e₂ 3 0 rfl ∧
        f (e13_ij 1 2) = e₁₂ 3 0 rfl := by
  rintro ⟨f, h01, h02, h12⟩
  have heq : e13_ij 0 1 * e13_ij 0 2 = -e13_ij 1 2 := by
    have h12' := cl13EvenToCl30Iso1Repaired_e23
    apply cl13EvenToCl30Iso1Repaired.injective
    rw [map_mul, map_neg, cl13EvenToCl30Iso1Repaired_e12, cl13EvenToCl30Iso1Repaired_e13, h12',
      neg_neg, e₁₂_def]
  have hf := congrArg f heq
  rw [map_mul, map_neg, h01, h02, h12, ← e₁₂_def] at hf
  have hc := congrArg (coeff₁₂ 3 0 rfl) hf
  rw [e₁₂_mk 3 0 rfl, mkMV_neg, coeff₁₂_mkMV, coeff₁₂_mkMV] at hc; norm_num at hc

/-- Erratum 8(b): Table 4 (`L988–993`) fails as an `ℝ`-algebra homomorphism `Cl⁺(3, 1) →ₐ[ℝ]
Cl(3, 0)`, because `e₁₄ * e₂₄ = e₁₂` in `Cl⁺(3, 1)` whereas `e₃ * e₂ = -e₂₃` in `Cl(3, 0)`. -/
theorem erratum8_cl31_table4_impossible :
    ¬ ∃ f : even (realCliffordForm 3 1) →ₐ[ℝ] CliffordAlgebra (realCliffordForm 3 0),
      f (e31_ij 0 3) = e₃ 3 0 rfl ∧ f (e31_ij 1 3) = e₂ 3 0 rfl ∧
        f (e31_ij 0 1) = e₂₃ 3 0 rfl := by
  rintro ⟨f, h03, h13, h01⟩
  have heq : e31_ij 0 3 * e31_ij 1 3 = e31_ij 0 1 := by
    apply cl31EvenToCl30Iso2Repaired.injective
    rw [map_mul, cl31EvenToCl30Iso2Repaired_e14, cl31EvenToCl30Iso2Repaired_e24,
      cl31EvenToCl30Iso2Repaired_e12, e₃_mul_e₂]
  have hf := congrArg f heq
  rw [map_mul, h03, h13, h01, e₃_mul_e₂] at hf
  have hc := congrArg (coeff₂₃ 3 0 rfl) hf
  rw [e₂₃_mk 3 0 rfl, mkMV_neg, coeff₂₃_mkMV, coeff₂₃_mkMV] at hc; norm_num at hc

/-- Repaired Table 1 and Table 4 signs from `cl13EvenToCl30Iso1Repaired` and
`cl31EvenToCl30Iso2Repaired` (`Sec. 8.2`). -/
theorem erratum8_even_repaired_signs :
    cl13EvenToCl30Iso1Repaired (e13_ij 1 2) = -e₁₂ 3 0 rfl ∧
      cl13EvenToCl30Iso1Repaired e13_1234 = -pseudoscalarI 3 0 rfl ∧
      cl31EvenToCl30Iso2Repaired (e31_ij 0 1) = -e₂₃ 3 0 rfl ∧
      cl31EvenToCl30Iso2Repaired e31_1234 = -pseudoscalarI 3 0 rfl :=
  ⟨cl13EvenToCl30Iso1Repaired_e23, cl13EvenToCl30Iso1Repaired_e1234,
    cl31EvenToCl30Iso2Repaired_e12, cl31EvenToCl30Iso2Repaired_e1234⟩

/-! ### 9. Erratum 9 (`Sec. 9, Eqs. (9.2)–(9.3), L1024, L1031–1032`) -/

/-- Erratum 9(a): Printed `Eq. (9.2)` (`L1024`) writes `H` for `v^2 + B^2 + 2 i I (v ∧ B)`, which
instead equals `H^2`. At `v = 2 e₁, B = 0` in `Cl(3, 0)`, the RHS equals `4`, whereas any square
root `H` of `hSqCoords 2 0 0 0 0 0 = 4` satisfies `H = ±2 ≠ 4`. -/
theorem erratum9a_eq_9_2_h_vs_hSq_counterexample :
    let v := realToComplexClifford 3 0 (mkMV 3 0 rfl 0 2 0 0 0 0 0 0)
    let B := realToComplexClifford 3 0 (mkMV 3 0 rfl 0 0 0 0 0 0 0 0)
    let vWedgeB := (1 / 2 : ℂ) • (v * B + B * v)
    let I3 := pseudoscalarIC 3 0 rfl
    hSqCoords 2 0 0 0 0 0 = 4 ∧
      v ^ 2 + B ^ 2 + (2 * Complex.I) • (I3 * vWedgeB) = algebraMap ℂ _ (4 : ℂ) ∧
      v ^ 2 + B ^ 2 + (2 * Complex.I) • (I3 * vWedgeB) ≠ algebraMap ℂ _ (2 : ℂ) ∧
      ∀ H : ℂ, H ^ 2 = hSqCoords 2 0 0 0 0 0 →
        v ^ 2 + B ^ 2 + (2 * Complex.I) • (I3 * vWedgeB) ≠ algebraMap ℂ _ H := by
  have hh : hSqCoords 2 0 0 0 0 0 = 4 := by rw [hSqCoords_def]; norm_num
  have hcf := (hSqCoords_coordinateFree 2 0 0 0 0 0).1
  dsimp only at hcf ⊢; rw [hh] at hcf
  have hne : ∀ z : ℂ, z ≠ 4 →
      algebraMap ℂ (CliffordAlgebra (complexCliffordForm 3 0)) (4 : ℂ) ≠ algebraMap ℂ _ z := by
    intro z hz heq
    have htr := congrArg (CliffordAlgebra.scalarTrace (complexCliffordForm 3 0)) heq
    rw [scalarTrace_algebraMap, scalarTrace_algebraMap] at htr; exact hz htr.symm
  refine ⟨hh, hcf, by rw [hcf]; exact hne 2 (by norm_num), fun H hH2 => ?_⟩
  rw [hcf]; rw [hh] at hH2
  have hsq : (H - 2) * (H + 2) = 0 := by linear_combination hH2
  rcases mul_eq_zero.mp hsq with h2 | h2 <;>
    exact hne H (fun h4 => by rw [h4] at h2; norm_num at h2)

/-- Erratum 9(b): Printed `Eq. (9.3)` (`L1031–1032`) writes `v^2 - B^2 ± 2 I (v ∧ B)` for
`a_±^2` in `Cl(0, 3)`. At `v = e₁, B = 0`, both printed radicands evaluate to `-1`, whereas
`a₊^2 = a₋^2 = 1`. -/
theorem erratum9b_eq_9_3_cl03_counterexample :
    let v := mkMV 0 3 rfl 0 1 0 0 0 0 0 0
    let B := mkMV 0 3 rfl 0 0 0 0 0 0 0 0
    let vWedgeB := (1 / 2 : ℝ) • (v * B + B * v)
    let I03 := pseudoscalarI 0 3 rfl
    v ^ 2 - B ^ 2 + (2 : ℝ) • (I03 * vWedgeB) = algebraMap ℝ _ (-1 : ℝ) ∧
      v ^ 2 - B ^ 2 - (2 : ℝ) • (I03 * vWedgeB) = algebraMap ℝ _ (-1 : ℝ) ∧
      expCl03APos 1 0 0 0 0 0 ^ 2 = 1 ∧ expCl03ANeg 1 0 0 0 0 0 ^ 2 = 1 ∧
      v ^ 2 - B ^ 2 + (2 : ℝ) • (I03 * vWedgeB) ≠
        algebraMap ℝ _ (expCl03APos 1 0 0 0 0 0 ^ 2) ∧
      v ^ 2 - B ^ 2 - (2 : ℝ) • (I03 * vWedgeB) ≠
        algebraMap ℝ _ (expCl03ANeg 1 0 0 0 0 0 ^ 2) := by
  dsimp only
  have hB : mkMV 0 3 rfl 0 0 0 0 0 0 0 0 = 0 := mkMV_zero 0 3 rfl
  have hv : mkMV 0 3 rfl 0 1 0 0 0 0 0 0 ^ 2 = algebraMap ℝ _ (-1 : ℝ) := by
    rw [vector_sq_cl03]; congr 1; norm_num
  have hpos : expCl03APos 1 0 0 0 0 0 ^ 2 = 1 := by rw [expCl03APos_sq]; norm_num
  have hneg : expCl03ANeg 1 0 0 0 0 0 ^ 2 = 1 := by rw [expCl03ANeg_sq]; norm_num
  have hrad : mkMV 0 3 rfl 0 1 0 0 0 0 0 0 ^ 2 -
      mkMV 0 3 rfl 0 0 0 0 0 0 0 0 ^ 2 = algebraMap ℝ _ (-1 : ℝ) := by
    rw [hB, zero_pow two_ne_zero, sub_zero, hv]
  have hw : (1 / 2 : ℝ) • (mkMV 0 3 rfl 0 1 0 0 0 0 0 0 * mkMV 0 3 rfl 0 0 0 0 0 0 0 0 +
      mkMV 0 3 rfl 0 0 0 0 0 0 0 0 * mkMV 0 3 rfl 0 1 0 0 0 0 0 0) = 0 := by
    rw [hB, mul_zero, zero_mul, add_zero, smul_zero]
  have h1 : mkMV 0 3 rfl 0 1 0 0 0 0 0 0 ^ 2 - mkMV 0 3 rfl 0 0 0 0 0 0 0 0 ^ 2 +
      (2 : ℝ) • (pseudoscalarI 0 3 rfl * ((1 / 2 : ℝ) •
        (mkMV 0 3 rfl 0 1 0 0 0 0 0 0 * mkMV 0 3 rfl 0 0 0 0 0 0 0 0 +
          mkMV 0 3 rfl 0 0 0 0 0 0 0 0 * mkMV 0 3 rfl 0 1 0 0 0 0 0 0))) =
      algebraMap ℝ _ (-1 : ℝ) := by rw [hw, mul_zero, smul_zero, add_zero, hrad]
  have h2 : mkMV 0 3 rfl 0 1 0 0 0 0 0 0 ^ 2 - mkMV 0 3 rfl 0 0 0 0 0 0 0 0 ^ 2 -
      (2 : ℝ) • (pseudoscalarI 0 3 rfl * ((1 / 2 : ℝ) •
        (mkMV 0 3 rfl 0 1 0 0 0 0 0 0 * mkMV 0 3 rfl 0 0 0 0 0 0 0 0 +
          mkMV 0 3 rfl 0 0 0 0 0 0 0 0 * mkMV 0 3 rfl 0 1 0 0 0 0 0 0))) =
      algebraMap ℝ _ (-1 : ℝ) := by rw [hw, mul_zero, smul_zero, sub_zero, hrad]
  have hne : algebraMap ℝ (CliffordAlgebra (realCliffordForm 0 3)) (-1 : ℝ) ≠
      algebraMap ℝ _ (1 : ℝ) := fun heq => by
    have hc := congrArg (coeff₀ 0 3) heq
    rw [algebraMap_mk 0 3 rfl, algebraMap_mk 0 3 rfl, coeff₀_mkMV, coeff₀_mkMV] at hc
    norm_num at hc
  exact ⟨h1, h2, hpos, hneg, by rw [h1, hpos]; exact hne, by rw [h2, hneg]; exact hne⟩

end Papers.arxiv_2104_01905
