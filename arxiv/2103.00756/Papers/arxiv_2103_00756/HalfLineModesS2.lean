module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizhum Rahman, Robert Marangell, Dietmar
   Oelz, "Classification and stability analysis of polarising and depolarising travelling wave
   solutions for a model of collective cell migration", arXiv:2103.00756v1,
   https://arxiv.org/abs/2103.00756, DOI: https://doi.org/10.1016/j.amc.2022.126954. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2103_00756.JumpAndHalfLineModes

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Negative Half-Line S2 Eigenmodes, `\eqref{equ_XY_2}` Repair, and Asymptotic Eigenvector `v₃`

This module formalizes under standard Lean axioms the Appendix B closed-form negative half-line
eigenmodes, the distributional jump decomposition at $z = 0$ repairing `\eqref{equ_XY_2}`, and
the asymptotic eigenvector $v_3$ for the depolarising S2 wave from Nizhum Rahman, Robert Marangell,
and Dietmar Oelz, *Classification and stability analysis of polarising and depolarising travelling
wave solutions for a model of collective cell migration* (`arXiv:2103.00756v1`).

## Main declarations

- **Appendix B negative half-line closed-form S2 modes & `\eqref{equ_XY_2}` repair**:
  `negMode2VecS2`, `negHalfLineSolS2`,
  `hasDerivAt_negHalfLineSolS2`,
  `negHalfLineSolS2_zero`,
  `tendsto_negHalfLineSolS2_zero_left`,
  `exists_exp_decay_negHalfLineSolS2`,
  `memLp_two_negHalfLineSolS2`,
  `evansVecXMinusS2`, `evansVecYMinusS2`,
  `negHalfLineSolS2_add_jumpVector_eq`,
  `evansVecXMinusS2Printed`,
  `evansVecXMinusS2Printed_ne_evansVecXMinusS2`,
  `evansVecXMinusS2Printed_counterexample`,
  `asymptoticEigvecS2`,
  `asymptoticEigvecS2_eq_nonsingular`,
  `asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2`,
  `differentiableOn_asymptoticEigvecS2`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2103.00756v1`):
- Appendix B (``, `lines 772–862`): `\eqref{eqevan3_S2}`, negative
  half-line solution, `\eqref{equ_XY_2}` jump combination, and asymptotic eigenvector $v_3$.

## Formalization Notes

1. **Sign of $X^-(0, \lambda)$ in `\eqref{equ_XY_2}` (`arXiv:2103.00756v1`, `main.tex` lines
   838–841)**:
   After adding the jump $(-1) C_1 / (A'(0) \kappa) (R(0)^3, R(0) s, 0)^T$ at $z = 0$ with
   $R(0) = s / (s - 1)$ and $A'(0) = (\alpha - 1) / (s - 1) < 0$ (Appendix B, lines 818–831), the
   first two entries of the $C_1$ vector are correctly $-s^3 / ((s - 1)^2 (\alpha - 1) \kappa)$ and
   $-s^2 / ((\alpha - 1) \kappa)$ (`evansVecXMinusS2`). The summary equation
   `\eqref{equ_XY_2}` (lines 838–841) drops the minus signs and prints
   `evansVecXMinusS2Printed`, which disagrees with
   `evansVecXMinusS2` for all $0 < \alpha < 1$, $1 < s$, and $0 < \kappa$
   (`evansVecXMinusS2Printed_ne_evansVecXMinusS2`, specialized at
   $\alpha = 1/5, \kappa = 1, s = 2$ in
   `evansVecXMinusS2Printed_counterexample`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Interval Real

namespace Papers.arxiv_2103_00756

/-- Unstable `2`-vector mode of `posBlock2x2` corresponding to $\mu_2^-$ for S2
(`\eqref{eqevan3_S2}`). -/
noncomputable def negMode2VecS2 (s κ : ℝ) (ζ : ℂ) : Fin 2 → ℂ :=
  ![-(s : ℂ) ^ 2 * ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
      (((s : ℂ) - 1) ^ 2 * (κ : ℂ)),
    2 * ζ]

theorem negMode2VecS2_def (s κ : ℝ) (ζ : ℂ) :
    negMode2VecS2 s κ ζ =
      ![-(s : ℂ) ^ 2 * ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
          (((s : ℂ) - 1) ^ 2 * (κ : ℂ)),
        2 * ζ] := by rfl

/-- `negMode2VecS2 s κ ζ` is an eigenvector of `posBlock2x2 s κ ζ` with eigenvalue
`spatialEigPlus2 s κ ζ`. -/
theorem posBlock2x2_mulVec_negMode2VecS2 {s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ : ℂ) :
    Matrix.mulVec (posBlock2x2 s κ ζ) (negMode2VecS2 s κ ζ) =
      spatialEigPlus2 s κ ζ • negMode2VecS2 s κ ζ := by
  have hs0c : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hs1)
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ
  have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
    rw [sq_principalSqrt, spectralDisc_def]
  ext i
  rw [posBlock2x2_def, negMode2VecS2_def, spatialEigPlus2_def]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      zero_mul, zero_add]
    rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs1c, hκc]
    have hmul :
        ((s : ℂ) - principalSqrt (spectralDisc s κ ζ)) *
            ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) =
          (s : ℂ) ^ 2 - (principalSqrt (spectralDisc s κ ζ)) ^ 2 := by ring
    rw [hmul, hsq]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    rw [show 1 - (s : ℂ) = -((s : ℂ) - 1) by ring]
    field_simp [hs0c, hs1c, hκc]
    ring

/-- Explicit negative half-line solution $y(z)$ on $z < 0$ of $y' = A(z, \zeta) y$ for S2. -/
noncomputable def negHalfLineSolS2 (α s κ : ℝ) (ζ C₁ C₂ : ℂ) (z : ℝ) : Fin 3 → ℂ :=
  ![C₂ * negMode2VecS2 s κ ζ 0 * Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)),
    C₂ * (2 * ζ) * Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)),
    C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) +
      (2 * ζ / ((s : ℂ) - 1)) * C₂ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
        ∫ u in (0 : ℝ)..z,
          Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))]

theorem negHalfLineSolS2_def (α s κ : ℝ) (ζ C₁ C₂ : ℂ) (z : ℝ) :
    negHalfLineSolS2 α s κ ζ C₁ C₂ z =
      ![C₂ * negMode2VecS2 s κ ζ 0 * Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)),
        C₂ * (2 * ζ) * Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)),
        C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) +
          (2 * ζ / ((s : ℂ) - 1)) * C₂ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))] := by rfl

/-- Global ODE verification: `negHalfLineSolS2 α s κ ζ C₁ C₂` solves $y' = A(z, \zeta) y$ on all
of $\mathbb{R}$ whenever $s \neq 0, s \neq 1, \kappa \neq 0$. -/
theorem hasDerivAt_negHalfLineSolS2 {α s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ C₁ C₂ : ℂ) (z : ℝ) :
    HasDerivAt (negHalfLineSolS2 α s κ ζ C₁ C₂)
      (Matrix.mulVec (constDensityMatrix α s κ ζ z) (negHalfLineSolS2 α s κ ζ C₁ C₂ z)) z := by
  have hvec := posBlock2x2_mulVec_negMode2VecS2 hs0 hs1 hκ ζ
  have hrow0 := congrFun hvec 0
  have hrow1 := congrFun hvec 1
  simp only [posBlock2x2_def, negMode2VecS2_def, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.sum_univ_two, Pi.smul_apply,
    smul_eq_mul] at hrow0 hrow1
  have hd0 : HasDerivAt (fun t ↦ negHalfLineSolS2 α s κ ζ C₁ C₂ t 0)
      ((Matrix.mulVec (constDensityMatrix α s κ ζ z) (negHalfLineSolS2 α s κ ζ C₁ C₂ z)) 0) z := by
    have hraw := (hasDerivAt_complex_exp_mul (spatialEigPlus2 s κ ζ) z).const_mul
      (C₂ * negMode2VecS2 s κ ζ 0)
    refine hraw.congr_deriv ?_
    rw [constDensityMatrix_def, negHalfLineSolS2_def, negMode2VecS2_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_three, zero_mul, zero_add, add_zero]
    have h0eq :
        -(s : ℂ) ^ 3 / ((κ : ℂ) * ((s : ℂ) - 1) ^ 3) *
            (C₂ * (2 * ζ) * Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ))) =
          C₂ * ((spatialEigPlus2 s κ ζ) *
            (-(s : ℂ) ^ 2 * ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
              (((s : ℂ) - 1) ^ 2 * (κ : ℂ)))) *
            Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)) := by
      rw [← hrow0]
      ring
    simpa [negMode2VecS2_def, mul_assoc, mul_left_comm, mul_comm] using h0eq.symm
  have hd1 : HasDerivAt (fun t ↦ negHalfLineSolS2 α s κ ζ C₁ C₂ t 1)
      ((Matrix.mulVec (constDensityMatrix α s κ ζ z) (negHalfLineSolS2 α s κ ζ C₁ C₂ z)) 1) z := by
    have hraw := (hasDerivAt_complex_exp_mul (spatialEigPlus2 s κ ζ) z).const_mul (C₂ * (2 * ζ))
    refine hraw.congr_deriv ?_
    rw [constDensityMatrix_def, negHalfLineSolS2_def, negMode2VecS2_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_three, zero_mul, add_zero]
    have h1eq :
        (1 / (s : ℂ) - 1) * ζ *
              (C₂ *
                (-(s : ℂ) ^ 2 * ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
                  (((s : ℂ) - 1) ^ 2 * (κ : ℂ))) *
                Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ))) +
            (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))) *
              (C₂ * (2 * ζ) * Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ))) =
          C₂ * (spatialEigPlus2 s κ ζ * (2 * ζ)) *
            Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)) := by
      calc
        _ = C₂ * (((1 / (s : ℂ) - 1) * ζ *
              (-(s : ℂ) ^ 2 * ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
                (((s : ℂ) - 1) ^ 2 * (κ : ℂ))) +
              (s : ℂ) ^ 2 / ((κ : ℂ) * (1 - (s : ℂ))) * (2 * ζ))) *
            Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)) := by ring
        _ = C₂ * (spatialEigPlus2 s κ ζ * (2 * ζ)) *
            Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)) := by rw [hrow1]
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1eq.symm
  have hd2 : HasDerivAt (fun t ↦ negHalfLineSolS2 α s κ ζ C₁ C₂ t 2)
      ((Matrix.mulVec (constDensityMatrix α s κ ζ z) (negHalfLineSolS2 α s κ ζ C₁ C₂ z)) 2) z := by
    let g_int : ℝ → ℂ := fun u ↦
      Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
        ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))
    have hg_cont : Continuous g_int := by
      refine Continuous.mul ?_ (Complex.continuous_ofReal.comp ?_)
      · fun_prop
      · fun_prop
    have hint_g : HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g_int u) (g_int z) z :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 z)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hexp1 : HasDerivAt (fun t : ℝ ↦ Complex.exp (spatialEigPlus1 s ζ * (t : ℂ)))
        (spatialEigPlus1 s ζ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ))) z :=
      hasDerivAt_complex_exp_mul (spatialEigPlus1 s ζ) z
    have hprod := (hexp1.const_mul ((2 * ζ / ((s : ℂ) - 1)) * C₂)).mul hint_g
    have hsum := (hexp1.const_mul C₁).add hprod
    have hexp_sum :
        Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (z : ℂ)) =
          Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have hlin : (ζ + 1) / ((s : ℂ) - 1) = spatialEigPlus1 s ζ := (spatialEigPlus1_def s ζ).symm
    refine hsum.congr_deriv ?_
    rw [constDensityMatrix_def, negHalfLineSolS2_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Fin.sum_univ_three, zero_mul, zero_add]
    rw [hlin]
    dsimp only [g_int]
    have hterm :
        2 * ζ / ((s : ℂ) - 1) * C₂ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            (Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (z : ℂ)) *
              ((((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1 : ℝ) : ℂ))) =
          2 * ζ / ((s : ℂ) - 1) * C₂ * Complex.exp (spatialEigPlus2 s κ ζ * (z : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (z / (s - 1)) - 1 : ℝ) : ℂ)) := by
      rw [← mul_assoc (2 * ζ / ((s : ℂ) - 1) * C₂ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ))),
        mul_assoc (2 * ζ / ((s : ℂ) - 1) * C₂), hexp_sum]
    rw [hterm]
    ring
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hd0
  · exact hd1
  · exact hd2

/-- Value of `negHalfLineSolS2` at $z = 0$ (`main.tex` lines 797–806). -/
theorem negHalfLineSolS2_zero (α s κ : ℝ) (ζ C₁ C₂ : ℂ) :
    negHalfLineSolS2 α s κ ζ C₁ C₂ 0 = ![C₂ * negMode2VecS2 s κ ζ 0, C₂ * (2 * ζ), C₁] := by
  ext i
  rw [negHalfLineSolS2_def]
  fin_cases i <;> simp

/-- Left limit of `negHalfLineSolS2` as $z \to 0^-$ (`main.tex` lines 797–806). -/
theorem tendsto_negHalfLineSolS2_zero_left {α s κ : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hκ : κ ≠ 0)
    (ζ C₁ C₂ : ℂ) :
    Tendsto (negHalfLineSolS2 α s κ ζ C₁ C₂) (𝓝[<] 0)
      (𝓝 ![C₂ * negMode2VecS2 s κ ζ 0, C₂ * (2 * ζ), C₁]) := by
  rw [← negHalfLineSolS2_zero α s κ ζ C₁ C₂]
  exact (hasDerivAt_negHalfLineSolS2 hs0 hs1 hκ ζ C₁ C₂ 0).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds

/-- Exponential decay of `negHalfLineSolS2 α s κ ζ C₁ C₂` as $z \to -\infty$ when
$1 < s$, $0 < \kappa$, and $0 < \mathrm{Re}(\zeta)$. -/
theorem exists_exp_decay_negHalfLineSolS2 {α s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ}
    (hζ : 0 < ζ.re) (C₁ C₂ : ℂ) :
    ∃ c > 0, ∃ M ≥ 0, ∀ z ≤ 0, ‖negHalfLineSolS2 α s κ ζ C₁ C₂ z‖ ≤ M * Real.exp (c * z) := by
  have hmu1 : 0 < (spatialEigPlus1 s ζ).re := re_spatialEigPlus1_pos_of_s2 hs hζ
  have hmu2 : 0 < (spatialEigPlus2 s κ ζ).re := re_spatialEigPlus2_pos_of_s2 hs hκ hζ
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs
  let c : ℝ := min ((spatialEigPlus1 s ζ).re / 2) ((spatialEigPlus2 s κ ζ).re / 2)
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  have hc_mu1 : c ≤ (spatialEigPlus1 s ζ).re := (min_le_left _ _).trans (by linarith)
  have hc_mu2 : c ≤ (spatialEigPlus2 s κ ζ).re := (min_le_right _ _).trans (by linarith)
  let A_coeff : ℝ := |((α - 1) / (s - 1))| + 1
  have hA_nn : 0 ≤ A_coeff := by positivity
  have hbound_coeff : ∀ u : ℝ, u ≤ 0 →
      ‖((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤ A_coeff := by
    intro u hu
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hexp_le : Real.exp (u / (s - 1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hu hs1_pos.le)
    have h1 : |(α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1| ≤
        |(α - 1) / (s - 1) * Real.exp (u / (s - 1))| + |(-1 : ℝ)| := by
      simpa [sub_eq_add_neg] using abs_add_le ((α - 1) / (s - 1) * Real.exp (u / (s - 1))) (-1)
    have h2 : |(α - 1) / (s - 1) * Real.exp (u / (s - 1))| ≤ |(α - 1) / (s - 1)| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _) hexp_le
    simpa [A_coeff] using h1.trans (by linarith [show |(-1 : ℝ)| = 1 by norm_num])
  have hmu_gap : ∃ K > 0, ∀ z : ℝ, z ≤ 0 →
      ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
        ∫ u in (0 : ℝ)..z,
          Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
        K * Real.exp (c * z) := by
    let b := (spatialEigPlus1 s ζ).re
    let a := (spatialEigPlus2 s κ ζ).re
    have hnorm_int : ∀ z ≤ 0,
        ‖∫ u in (0 : ℝ)..z,
          Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
          A_coeff * ∫ u in z..0, Real.exp ((a - b) * u) := by
      intro z hz
      rw [intervalIntegral.integral_symm z 0, norm_neg]
      have hle_u : ∀ u ∈ Set.Ioc z 0,
          ‖Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
            A_coeff * Real.exp ((a - b) * u) := by
        intro u hu
        rw [norm_mul, norm_exp_mul_ofReal, Complex.sub_re]
        calc
          Real.exp ((a - b) * u) * ‖((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
            ≤ Real.exp ((a - b) * u) * A_coeff :=
              mul_le_mul_of_nonneg_left (hbound_coeff u hu.2) (Real.exp_pos _).le
          _ = A_coeff * Real.exp ((a - b) * u) := by ring
      have hint_rhs : IntervalIntegrable (fun u ↦ A_coeff * Real.exp ((a - b) * u)) volume z 0 :=
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul
          A_coeff).intervalIntegrable z 0
      calc
        ‖∫ u in z..0,
            Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
              ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          ≤ ∫ u in z..0, A_coeff * Real.exp ((a - b) * u) :=
              intervalIntegral.norm_integral_le_of_norm_le hz (ae_of_all _ hle_u) hint_rhs
        _ = A_coeff * ∫ u in z..0, Real.exp ((a - b) * u) :=
              intervalIntegral.integral_const_mul _ _
    have hint_neg_eq : ∀ z : ℝ,
        ∫ u in z..0, Real.exp ((a - b) * u) = ∫ v in (0 : ℝ)..(-z), Real.exp ((-(a - b)) * v) := by
      intro z
      have hcomp := intervalIntegral.integral_comp_neg (f := fun v ↦ Real.exp ((-(a - b)) * v))
        (a := z) (b := 0)
      simpa only [neg_zero, mul_neg, neg_mul, neg_neg] using hcomp
    by_cases hab : a = b
    · have hpos_b : 0 < b / 2 := by linarith
      refine ⟨A_coeff * (1 / (b / 2) + 1), by positivity, fun z hz ↦ ?_⟩
      have hval : ∫ u in z..0, Real.exp ((a - b) * u) = -z := by
        simp [hab]
      have hz_bound : (-z) * Real.exp (b * z) ≤ (1 / (b / 2)) * Real.exp ((b / 2) * z) := by
        have hle_exp : (b / 2) * (-z) ≤ Real.exp ((b / 2) * (-z)) := by
          linarith [Real.add_one_le_exp ((b / 2) * (-z))]
        have hz_le : -z ≤ (1 / (b / 2)) * Real.exp ((b / 2) * (-z)) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hpos_b]
          linarith
        calc
          (-z) * Real.exp (b * z)
            ≤ ((1 / (b / 2)) * Real.exp ((b / 2) * (-z))) * Real.exp (b * z) :=
              mul_le_mul_of_nonneg_right hz_le (Real.exp_pos _).le
          _ = (1 / (b / 2)) * (Real.exp ((b / 2) * (-z)) * Real.exp (b * z)) := by ring
          _ = (1 / (b / 2)) * Real.exp ((b / 2) * z) := by
              rw [← Real.exp_add]; congr 2; ring
      have hc_half : c * z ≥ (b / 2) * z := by
        have : c ≤ b / 2 := min_le_left _ _
        nlinarith
      calc
        ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          = Real.exp (b * z) * ‖∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ := by
              rw [norm_mul, norm_exp_mul_ofReal]
        _ ≤ Real.exp (b * z) * (A_coeff * (-z)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
              calc
                ‖∫ u in (0 : ℝ)..z,
                    Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                      ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
                  ≤ A_coeff * ∫ u in z..0, Real.exp ((a - b) * u) := hnorm_int z hz
                _ = A_coeff * (-z) := by rw [hval]
        _ = A_coeff * ((-z) * Real.exp (b * z)) := by ring
        _ ≤ A_coeff * ((1 / (b / 2)) * Real.exp ((b / 2) * z)) :=
              mul_le_mul_of_nonneg_left hz_bound hA_nn
        _ ≤ A_coeff * ((1 / (b / 2) + 1) * Real.exp (c * z)) := by
              refine mul_le_mul_of_nonneg_left ?_ hA_nn
              have h1 : Real.exp ((b / 2) * z) ≤ Real.exp (c * z) :=
                Real.exp_le_exp.mpr hc_half
              nlinarith [show 0 < 1 / (b / 2) by positivity, Real.exp_pos (c * z)]
        _ = (A_coeff * (1 / (b / 2) + 1)) * Real.exp (c * z) := by ring
    · obtain ⟨C, hC, hC_bnd⟩ := norm_exp_integral_bound (a := -a) (b := -b)
        (fun h ↦ hab (by linarith))
      refine ⟨A_coeff * C + 1, by positivity, fun z hz ↦ ?_⟩
      have hC_z := hC_bnd (-z) (by linarith)
      have hmax_le : max (-a) (-b) * (-z) ≤ c * z := by
        have hmin_ge : c ≤ min a b := le_min hc_mu2 hc_mu1
        have hmax_eq : max (-a) (-b) = -min a b := by
          rcases le_total a b with h | h
          · simp [min_eq_left h, max_eq_left (neg_le_neg h)]
          · simp [min_eq_right h, max_eq_right (neg_le_neg h)]
        rw [hmax_eq]
        nlinarith
      have heq_int :
          Real.exp (b * z) * (A_coeff * ∫ u in z..0, Real.exp ((a - b) * u)) =
            A_coeff *
              (Real.exp ((-b) * (-z)) * ∫ v in (0 : ℝ)..(-z), Real.exp ((-a - -b) * v)) := by
        rw [hint_neg_eq]
        have heq1 : Real.exp (b * z) = Real.exp ((-b) * (-z)) := by congr 1; ring
        have heq2 : ∫ v in (0 : ℝ)..(-z), Real.exp (-(a - b) * v) =
            ∫ v in (0 : ℝ)..(-z), Real.exp ((-a - -b) * v) := by
          refine intervalIntegral.integral_congr fun v _ ↦ ?_
          congr 1; ring
        rw [heq1, heq2]; ring
      calc
        ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          = Real.exp (b * z) * ‖∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ := by
              rw [norm_mul, norm_exp_mul_ofReal]
        _ ≤ Real.exp (b * z) * (A_coeff * ∫ u in z..0, Real.exp ((a - b) * u)) :=
              mul_le_mul_of_nonneg_left (hnorm_int z hz) (Real.exp_pos _).le
        _ = A_coeff * (Real.exp ((-b) * (-z)) * ∫ v in (0 : ℝ)..(-z), Real.exp ((-a - -b) * v)) :=
              heq_int
        _ ≤ A_coeff * (C * Real.exp (max (-a) (-b) * (-z))) :=
              mul_le_mul_of_nonneg_left hC_z hA_nn
        _ ≤ A_coeff * (C * Real.exp (c * z)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmax_le) hC.le) hA_nn
        _ ≤ (A_coeff * C + 1) * Real.exp (c * z) := by
              nlinarith [Real.exp_pos (c * z)]
  obtain ⟨K, hK, hK_bnd⟩ := hmu_gap
  let M : ℝ := max (‖C₂ * negMode2VecS2 s κ ζ 0‖)
    (max (‖C₂ * (2 * ζ)‖) (‖C₁‖ + ‖2 * ζ / ((s : ℂ) - 1) * C₂‖ * K))
  refine ⟨c, hc, M, le_trans (norm_nonneg _) (le_max_left _ _), fun z hz ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_trans (norm_nonneg _) (le_max_left _ _))
    (Real.exp_pos _).le)]
  intro i
  rw [negHalfLineSolS2_def]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [norm_mul, norm_exp_mul_ofReal]
    have hexp : Real.exp ((spatialEigPlus2 s κ ζ).re * z) ≤ Real.exp (c * z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖C₂ * negMode2VecS2 s κ ζ 0‖ * Real.exp ((spatialEigPlus2 s κ ζ).re * z)
        ≤ M * Real.exp ((spatialEigPlus2 s κ ζ).re * z) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      _ ≤ M * Real.exp (c * z) :=
          mul_le_mul_of_nonneg_left hexp (le_trans (norm_nonneg _) (le_max_left _ _))
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [norm_mul, norm_exp_mul_ofReal]
    have hexp : Real.exp ((spatialEigPlus2 s κ ζ).re * z) ≤ Real.exp (c * z) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc
      ‖C₂ * (2 * ζ)‖ * Real.exp ((spatialEigPlus2 s κ ζ).re * z)
        ≤ M * Real.exp ((spatialEigPlus2 s κ ζ).re * z) :=
          mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
            (Real.exp_pos _).le
      _ ≤ M * Real.exp (c * z) :=
          mul_le_mul_of_nonneg_left hexp (le_trans (norm_nonneg _) (le_max_left _ _))
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    have htri := norm_add_le (C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)))
      ((2 * ζ / ((s : ℂ) - 1)) * C₂ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
        ∫ u in (0 : ℝ)..z,
          Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
            ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ)))
    have h1 : ‖C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ))‖ ≤ ‖C₁‖ * Real.exp (c * z) := by
      rw [norm_mul, norm_exp_mul_ofReal]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    have h2 :
        ‖(2 * ζ / ((s : ℂ) - 1)) * C₂ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖ ≤
          (‖2 * ζ / ((s : ℂ) - 1) * C₂‖ * K) * Real.exp (c * z) := by
      rw [mul_assoc, norm_mul]
      calc
        ‖2 * ζ / ((s : ℂ) - 1) * C₂‖ *
            ‖Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
              ∫ u in (0 : ℝ)..z,
                Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                  ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
          ≤ ‖2 * ζ / ((s : ℂ) - 1) * C₂‖ * (K * Real.exp (c * z)) :=
            mul_le_mul_of_nonneg_left (hK_bnd z hz) (norm_nonneg _)
        _ = (‖2 * ζ / ((s : ℂ) - 1) * C₂‖ * K) * Real.exp (c * z) := by ring
    have hM3 : ‖C₁‖ + ‖2 * ζ / ((s : ℂ) - 1) * C₂‖ * K ≤ M :=
      (le_max_right _ _).trans (le_max_right _ _)
    calc
      ‖C₁ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) +
          2 * ζ / ((s : ℂ) - 1) * C₂ * Complex.exp (spatialEigPlus1 s ζ * (z : ℂ)) *
            ∫ u in (0 : ℝ)..z,
              Complex.exp ((spatialEigPlus2 s κ ζ - spatialEigPlus1 s ζ) * (u : ℂ)) *
                ((((α - 1) / (s - 1) * Real.exp (u / (s - 1)) - 1 : ℝ) : ℂ))‖
        ≤ (‖C₁‖ + ‖2 * ζ / ((s : ℂ) - 1) * C₂‖ * K) * Real.exp (c * z) := by linarith
      _ ≤ M * Real.exp (c * z) := mul_le_mul_of_nonneg_right hM3 (Real.exp_pos _).le

/-- Square-integrability on $(-\infty, 0)$ of `negHalfLineSolS2 α s κ ζ C₁ C₂` when
$1 < s$, $0 < \kappa$, and $0 < \mathrm{Re}(\zeta)$. -/
theorem memLp_two_negHalfLineSolS2 {α s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) {ζ : ℂ} (hζ : 0 < ζ.re)
    (C₁ C₂ : ℂ) :
    MemLp (negHalfLineSolS2 α s κ ζ C₁ C₂) 2 (volume.restrict (Set.Iic 0)) := by
  have hs0 : s ≠ 0 := by linarith
  have hs1 : s ≠ 1 := hs.ne'
  have hcont : Continuous (negHalfLineSolS2 α s κ ζ C₁ C₂) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_negHalfLineSolS2 hs0 hs1 hκ.ne' ζ C₁ C₂ z).continuousAt
  obtain ⟨c, hc, M, hM_nn, hbound⟩ :=
    exists_exp_decay_negHalfLineSolS2 (α := α) hs hκ hζ C₁ C₂
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable.restrict]
  have hint_exp : IntegrableOn (fun z : ℝ ↦ M ^ 2 * Real.exp ((2 * c) * z)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (by linarith : 0 < 2 * c) 0).const_mul (M ^ 2)
  refine hint_exp.mono' (hcont.norm.pow 2).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with z (hz : z ≤ 0)
  have hnz : ‖negHalfLineSolS2 α s κ ζ C₁ C₂ z‖ ≤ M * Real.exp (c * z) := hbound z hz
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖negHalfLineSolS2 α s κ ζ C₁ C₂ z‖ ^ 2
      ≤ (M * Real.exp (c * z)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnz 2
    _ = M ^ 2 * Real.exp ((2 * c) * z) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring

/-- Repaired first closed-form S2 mode $X^-(0, \lambda)$ at $z = 0^+$ (`main.tex` lines 828–831).
-/
noncomputable def evansVecXMinusS2 (α s κ : ℝ) : Fin 3 → ℂ :=
  ![-(s : ℂ) ^ 3 / (((s : ℂ) - 1) ^ 2 * ((α : ℂ) - 1) * (κ : ℂ)),
    -(s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ)),
    1]

theorem evansVecXMinusS2_def (α s κ : ℝ) :
    evansVecXMinusS2 α s κ =
      ![-(s : ℂ) ^ 3 / (((s : ℂ) - 1) ^ 2 * ((α : ℂ) - 1) * (κ : ℂ)),
        -(s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ)),
        1] := by rfl

/-- Second closed-form S2 mode $Y^-(0, \lambda)$ at $z = 0^+$ (`\eqref{equ_XY_2}`). -/
noncomputable def evansVecYMinusS2 (s κ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  ![-(s : ℂ) ^ 2 * ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
      (((s : ℂ) - 1) ^ 2 * (κ : ℂ)),
    2 * ζ,
    0]

theorem evansVecYMinusS2_def (s κ : ℝ) (ζ : ℂ) :
    evansVecYMinusS2 s κ ζ =
      ![-(s : ℂ) ^ 2 * ((s : ℂ) + principalSqrt (spectralDisc s κ ζ)) /
          (((s : ℂ) - 1) ^ 2 * (κ : ℂ)),
        2 * ζ,
        0] := by rfl

/-- Exact jump decomposition at $z = 0$ for S2 (`main.tex` lines 810–831): adding the jump vector
`jumpVector s κ (s / (s - 1)) ((α - 1) / (s - 1)) C₁` (where $A'(0) = (\alpha - 1)/(s - 1) < 0$)
to `negHalfLineSolS2 ... 0` yields `C₂ • evansVecYMinusS2 s κ ζ + C₁ • evansVecXMinusS2 α s κ`. -/
theorem negHalfLineSolS2_add_jumpVector_eq {α s κ : ℝ} (hα₁ : α < 1) (hs : 1 < s) (hκ : 0 < κ)
    (ζ C₁ C₂ : ℂ) :
    negHalfLineSolS2 α s κ ζ C₁ C₂ 0 +
        jumpVector s κ (s / (s - 1)) ((α - 1) / (s - 1)) C₁ =
      C₂ • evansVecYMinusS2 s κ ζ + C₁ • evansVecXMinusS2 α s κ := by
  have hA'0_neg : (α - 1) / (s - 1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hs1c : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : s ≠ 1))
  have hα1c : (α : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : α ≠ 1))
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  rw [negHalfLineSolS2_zero, jumpVector_of_neg hA'0_neg]
  ext i
  rw [negMode2VecS2_def, evansVecYMinusS2_def, evansVecXMinusS2_def]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hs1c, hα1c, hκc]
  · simp only [Fin.mk_one, Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hs1c, hα1c, hκc]
  · simp only [Fin.reduceFinMk, Fin.isValue, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]

/-- Printed $X^-(0, \lambda)$ formula from `\eqref{equ_XY_2}` (`main.tex` lines 838–841), which
drops the minus signs on the first two entries. -/
noncomputable def evansVecXMinusS2Printed (α s κ : ℝ) : Fin 3 → ℂ :=
  ![(s : ℂ) ^ 3 / (((s : ℂ) - 1) ^ 2 * ((α : ℂ) - 1) * (κ : ℂ)),
    (s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ)),
    1]

theorem evansVecXMinusS2Printed_def (α s κ : ℝ) :
    evansVecXMinusS2Printed α s κ =
      ![(s : ℂ) ^ 3 / (((s : ℂ) - 1) ^ 2 * ((α : ℂ) - 1) * (κ : ℂ)),
        (s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ)),
        1] := by rfl

/-- General discrepancy for `\eqref{equ_XY_2}`: under $0 < \alpha < 1$, $1 < s$, and $0 < \kappa$,
the printed vector `evansVecXMinusS2Printed α s κ` differs from the exact jump vector
`evansVecXMinusS2 α s κ`. -/
theorem evansVecXMinusS2Printed_ne_evansVecXMinusS2 {α s κ : ℝ} (hα₁ : α < 1) (hs : 1 < s)
    (hκ : 0 < κ) :
    evansVecXMinusS2Printed α s κ ≠ evansVecXMinusS2 α s κ := by
  intro heq
  have h1 := congrFun heq 1
  rw [evansVecXMinusS2Printed_def, evansVecXMinusS2_def] at h1
  simp only [Fin.isValue, Matrix.cons_val_one] at h1
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hα1c : (α : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by linarith : α ≠ 1))
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hden : ((α : ℂ) - 1) * (κ : ℂ) ≠ 0 := mul_ne_zero hα1c hκc
  have h2 : 2 * ((s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ))) = 0 := by
    have h1' : (s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ)) =
        -((s : ℂ) ^ 2 / (((α : ℂ) - 1) * (κ : ℂ))) := by
      simpa [neg_div] using h1
    linear_combination h1'
  have hs2 : (s : ℂ) ^ 2 = 0 :=
    (div_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)).resolve_right hden
  exact hsc (pow_eq_zero_iff (by norm_num) |>.mp hs2)

/-- Concrete standing-assumption counterexample to `\eqref{equ_XY_2}` at $\alpha = 1/5 \in (0, 1)$,
$\kappa = 1 > 0$, and $s_2 = \sqrt{\kappa(1/\alpha - 1)} = 2 > 1$: the printed vector equals
`![-10, -5, 1]` while the jump derivation gives `![10, 5, 1]`. -/
theorem evansVecXMinusS2Printed_counterexample :
    Real.sqrt ((1 : ℝ) * (1 / (1 / 5 : ℝ) - 1)) = 2 ∧
      (1 : ℝ) < 2 ∧
      evansVecXMinusS2 (1 / 5) 2 1 = ![10, 5, 1] ∧
      evansVecXMinusS2Printed (1 / 5) 2 1 = ![-10, -5, 1] ∧
      evansVecXMinusS2Printed (1 / 5) 2 1 ≠ evansVecXMinusS2 (1 / 5) 2 1 := by
  refine ⟨?_, by norm_num, ?_, ?_, evansVecXMinusS2Printed_ne_evansVecXMinusS2 (by norm_num)
    (by norm_num) (by norm_num)⟩
  · rw [show (1 : ℝ) * (1 / (1 / 5 : ℝ) - 1) = (2 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · ext i; rw [evansVecXMinusS2_def]; fin_cases i <;> norm_num
  · ext i; rw [evansVecXMinusS2Printed_def]; fin_cases i <;> norm_num

/-- Asymptotic eigenvector $v_3$ of $B^+(\zeta)$ corresponding to $\mu_3^+(\zeta)$ in Appendix B
(`main.tex` lines 850–861). -/
noncomputable def asymptoticEigvecS2 (s κ : ℝ) (ζ : ℂ) : Fin 3 → ℂ :=
  asymptoticEigvecS1 s κ ζ

theorem asymptoticEigvecS2_def (s κ : ℝ) (ζ : ℂ) :
    asymptoticEigvecS2 s κ ζ = asymptoticEigvecS1 s κ ζ := by rfl

private lemma spatialEigMinus3_ne_zero_of_s2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) (ζ : ℂ) :
    spatialEigMinus3 s κ ζ ≠ 0 := by
  intro h0
  have hre := congrArg Complex.re h0
  rw [Complex.zero_re] at hre
  have hneg : (spatialEigMinus3 s κ ζ).re < 0 := by
    rw [re_spatialEigMinus3]
    exact div_neg_of_neg_of_pos (by linarith [principalSqrt_re_nonneg (spectralDisc s κ ζ)])
      (by positivity)
  exact hneg.ne hre

private lemma spatialEigMinus3_denom3_ne_zero {s κ : ℝ} (hs : 1 < s) {ζ : ℂ}
    (hζ : ζ ∈ evansDomain (-s) κ) :
    ζ + 1 - (s : ℂ) * spatialEigMinus3 s κ ζ ≠ 0 := by
  intro h0
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have h1 : (ζ + 1) / (s : ℂ) = spatialEigMinus3 s κ ζ := by
    rw [div_eq_iff hsc]
    linear_combination h0
  have hre := congrArg Complex.re h1
  rw [show ((ζ + 1) / (s : ℂ)).re = -((spatialEigMinus1 (-s) ζ).re) by
    rw [re_spatialEigMinus1, Complex.div_ofReal_re, Complex.add_re, Complex.one_re]; ring] at hre
  have heq : (spatialEigMinus1 (-s) ζ).re = (spatialEigMinus2 (-s) κ ζ).re := by
    rw [spatialEigMinus2_neg, Complex.neg_re]; linarith
  rw [mem_evansDomain_iff, max_lt_iff] at hζ
  linarith [hζ.1]

/-- Nonsingular rational identity for $v_3$ for $1 < s, 0 < \kappa$, and all $\zeta \in \mathbb{C}$:
`asymptoticEigvecS2 s κ ζ = ![-1 / (κ * μ₃⁻(ζ)), 1, 1 / (ζ + 1 - s * μ₃⁻(ζ))]`. -/
theorem asymptoticEigvecS2_eq_nonsingular {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) (ζ : ℂ) :
    asymptoticEigvecS2 s κ ζ =
      ![-1 / ((κ : ℂ) * spatialEigMinus3 s κ ζ),
        1,
        1 / (ζ + 1 - (s : ℂ) * spatialEigMinus3 s κ ζ)] := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hs0 : 0 < s := by linarith
  have hmu3_nz := spatialEigMinus3_ne_zero_of_s2 hs hκ ζ
  have hdisc_eq : (s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ =
      (s : ℂ) ^ 2 * spectralDisc s κ ζ := by
    rw [spectralDisc_def]; ring
  have hsqrt_eq : principalSqrt ((s : ℂ) ^ 4 + 4 * (s : ℂ) ^ 2 * (κ : ℂ) * ζ) =
      (s : ℂ) * principalSqrt (spectralDisc s κ ζ) := by
    rw [hdisc_eq, principalSqrt_ofReal_sq_mul hs0]
  have hquad : spatialEigMinus3 s κ ζ * ((s : ℂ) + (κ : ℂ) * spatialEigMinus3 s κ ζ) = ζ := by
    rw [spatialEigMinus3_def]
    have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
      rw [sq_principalSqrt, spectralDisc_def]
    field_simp [hκc]
    linear_combination hsq
  by_cases hζ : ζ = 0
  · subst hζ
    have hmu3_val : spatialEigMinus3 s κ 0 = -(s : ℂ) / (κ : ℂ) := by
      rw [spatialEigMinus3_def, principalSqrt_spectralDisc_zero, abs_of_pos hs0]
      ring
    have hs2k : (s : ℂ) ^ 2 + (κ : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re, sq, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero] at hre
      nlinarith
    rw [asymptoticEigvecS2_def, asymptoticEigvecS1_def, ite_eq_left rfl, hmu3_val]
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      field_simp [hκc, hsc]
    · rfl
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hdenom_z : (0 : ℂ) + 1 - (s : ℂ) * (-(s : ℂ) / (κ : ℂ)) ≠ 0 := by
        intro h0
        apply hs2k
        field_simp [hκc] at h0
        linear_combination h0
      rw [show (κ : ℂ) / ((s : ℂ) ^ 2 + (κ : ℂ)) =
          1 / ((0 : ℂ) + 1 - (s : ℂ) * (-(s : ℂ) / (κ : ℂ))) by
        field_simp [hκc, hs2k, hdenom_z]
        rw [eq_div_iff (by intro h0; apply hs2k; linear_combination h0)]
        ring]
  · rw [asymptoticEigvecS2_def, asymptoticEigvecS1_def, ite_eq_right hζ, hsqrt_eq]
    have hdenom1 : (s : ℂ) ^ 2 + 2 * (κ : ℂ) * (1 + ζ) +
        (s : ℂ) * principalSqrt (spectralDisc s κ ζ) =
        2 * (κ : ℂ) * (ζ + 1 - (s : ℂ) * spatialEigMinus3 s κ ζ) := by
      rw [spatialEigMinus3_def]
      field_simp [hκc]; ring
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      have hnum : -(s : ℂ) ^ 2 + (s : ℂ) * principalSqrt (spectralDisc s κ ζ) =
          -(2 * (s : ℂ) * (κ : ℂ)) * (spatialEigMinus3 s κ ζ + (s : ℂ) / (κ : ℂ)) := by
        rw [spatialEigMinus3_def]
        field_simp [hκc]; ring
      rw [hnum]
      have hleft :
          -(2 * (s : ℂ) * (κ : ℂ)) * (spatialEigMinus3 s κ ζ + (s : ℂ) / (κ : ℂ)) /
              (2 * ζ * (s : ℂ) * (κ : ℂ)) =
            -((spatialEigMinus3 s κ ζ + (s : ℂ) / (κ : ℂ)) / ζ) := by
        field_simp [hζ, hsc, hκc]
      rw [hleft, eq_comm, show -1 / ((κ : ℂ) * spatialEigMinus3 s κ ζ) =
          -(1 / ((κ : ℂ) * spatialEigMinus3 s κ ζ)) by ring]
      congr 1
      rw [div_eq_div_iff (mul_ne_zero hκc hmu3_nz) hζ]
      field_simp [hκc]
      linear_combination -hquad
    · rfl
    · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rw [hdenom1]
      field_simp [hκc]

/-- `asymptoticEigvecS2 s κ ζ` is an eigenvector of `asymptoticMatrixS2Plus s κ ζ` with eigenvalue
`spatialEigMinus3 s κ ζ` for all $\zeta \in \mathrm{evansDomain}\ (-s)\ \kappa$ (including
$\zeta = 0$). -/
theorem asymptoticMatrixS2Plus_mulVec_asymptoticEigvecS2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ)
    {ζ : ℂ} (hζ : ζ ∈ evansDomain (-s) κ) :
    Matrix.mulVec (asymptoticMatrixS2Plus s κ ζ) (asymptoticEigvecS2 s κ ζ) =
      spatialEigMinus3 s κ ζ • asymptoticEigvecS2 s κ ζ := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  have hmu3_nz := spatialEigMinus3_ne_zero_of_s2 hs hκ ζ
  have hd3_nz := spatialEigMinus3_denom3_ne_zero hs hζ
  have hquad : spatialEigMinus3 s κ ζ * ((s : ℂ) + (κ : ℂ) * spatialEigMinus3 s κ ζ) = ζ := by
    rw [spatialEigMinus3_def]
    have hsq : (principalSqrt (spectralDisc s κ ζ)) ^ 2 = (s : ℂ) ^ 2 + 4 * (κ : ℂ) * ζ := by
      rw [sq_principalSqrt, spectralDisc_def]
    field_simp [hκc]
    linear_combination hsq
  rw [asymptoticMatrixS2Plus_eq, asymptoticEigvecS2_eq_nonsingular hs hκ ζ,
    asymptoticMatrixMinus_def]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add,
      add_zero, mul_one]
    field_simp [hκc, hmu3_nz]
  · simp only [Fin.mk_one, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero,
      mul_one]
    field_simp [hκc, hmu3_nz]
    linear_combination -hquad
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add,
      mul_one]
    field_simp [hsc, hd3_nz]
    ring

/-- Holomorphicity of every entry of `asymptoticEigvecS2 s κ` on `evansDomain (-s) κ` for
$1 < s, \kappa > 0$. -/
theorem differentiableOn_asymptoticEigvecS2 {s κ : ℝ} (hs : 1 < s) (hκ : 0 < κ) (i : Fin 3) :
    DifferentiableOn ℂ (fun ζ ↦ asymptoticEigvecS2 s κ ζ i) (evansDomain (-s) κ) := by
  have hcongr : Set.EqOn (fun ζ ↦ asymptoticEigvecS2 s κ ζ i)
      (fun ζ ↦ (![-1 / ((κ : ℂ) * spatialEigMinus3 s κ ζ),
        1, 1 / (ζ + 1 - (s : ℂ) * spatialEigMinus3 s κ ζ)] : Fin 3 → ℂ) i)
      (evansDomain (-s) κ) := fun ζ _ ↦ congrFun (asymptoticEigvecS2_eq_nonsingular hs hκ ζ) i
  refine DifferentiableOn.congr ?_ hcongr
  intro ζ hζ
  have hmu3_diff : DifferentiableAt ℂ (spatialEigMinus3 s κ) ζ := by
    have heq : spatialEigMinus3 s κ = fun w ↦ -spatialEigMinus2 (-s) κ w := by
      ext w; rw [spatialEigMinus2_neg, neg_neg]
    rw [heq]
    exact ((differentiableOn_spatialEigMinus2_evansDomain hκ).differentiableAt
      ((isOpen_evansDomain (-s) κ).mem_nhds hζ)).neg
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ.ne'
  fin_cases i
  · exact ((differentiableAt_const (-1 : ℂ)).div ((differentiableAt_const _).mul hmu3_diff)
      (mul_ne_zero hκc (spatialEigMinus3_ne_zero_of_s2 hs hκ ζ))).differentiableWithinAt
  · exact (differentiableAt_const (1 : ℂ)).differentiableWithinAt
  · exact ((differentiableAt_const (1 : ℂ)).div
      ((differentiableAt_id.add (differentiableAt_const 1)).sub
        ((differentiableAt_const _).mul hmu3_diff))
      (spatialEigMinus3_denom3_ne_zero hs hζ)).differentiableWithinAt

end Papers.arxiv_2103_00756
