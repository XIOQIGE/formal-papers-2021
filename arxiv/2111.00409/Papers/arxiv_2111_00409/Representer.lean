module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Papers.arxiv_2111_00409.Defs

/-!
# Empirical Losses, Radial Regularizers, and the Hilbert-Space Representer Theorem

This module formalizes empirical loss functions (squared error, Huber loss via
`VariationalAnalysis.huberLoss`, and pseudo-Huber loss), radial norm regularizers (convexity,
automatic continuity, linear coercivity, strict convexity, and the ray non-strict-convexity
counterexample for `ρ = id`), and the general Hilbert-space representer theorem (both for
extended-real objectives `e : ℝ^I → ℝ ∪ {+∞}` on `H` and for constrained subsets) from Sections
IV-B and IV-D of Mohammad Khosravi and Roy S. Smith, *"Kernel-based Impulse Response Identification
with Side-Information on Steady-State Gain"* (`arXiv:2111.00409v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_00409.huberLoss`, `Papers.arxiv_2111_00409.huberLoss_def`,
  `Papers.arxiv_2111_00409.huberLoss_apply`, `Papers.arxiv_2111_00409.huberLoss_of_abs_le`,
  `Papers.arxiv_2111_00409.huberLoss_of_lt_abs`, `Papers.arxiv_2111_00409.huberLoss_neg`,
  `Papers.arxiv_2111_00409.huberLoss_nonneg`, `Papers.arxiv_2111_00409.fenchel_le_huberLoss`,
  `Papers.arxiv_2111_00409.convexOn_huberLoss`,
  `Papers.arxiv_2111_00409.huberEmpiricalLoss`,
  `Papers.arxiv_2111_00409.huberEmpiricalLoss_nonneg`, and
  `Papers.arxiv_2111_00409.convexOn_huberEmpiricalLoss`: the Huber loss `L_σ` (via
  `VariationalAnalysis.huberLoss`), its quadratic/linear branches, symmetry, non-negativity, affine
  Fenchel lower bound, convexity, and the Huber empirical loss.
* `Papers.arxiv_2111_00409.pseudoHuberLoss` and
  `Papers.arxiv_2111_00409.convexOn_pseudoHuberLoss`: the printed pseudo-Huber loss and its
  continuity and convexity on `ℝ`.
* `Papers.arxiv_2111_00409.repairedPseudoHuberLoss`,
  `Papers.arxiv_2111_00409.repairedPseudoHuberLoss_def`,
  `Papers.arxiv_2111_00409.repairedPseudoHuberLoss_neg`,
  `Papers.arxiv_2111_00409.repairedPseudoHuberLoss_zero_of_nonneg`,
  `Papers.arxiv_2111_00409.repairedPseudoHuberLoss_nonneg`,
  `Papers.arxiv_2111_00409.continuous_repairedPseudoHuberLoss`, and
  `Papers.arxiv_2111_00409.convexOn_repairedPseudoHuberLoss`: the standard nonnegative
  pseudo-Huber loss `(e² + σ²)^{1/2} - σ` and its symmetry, non-negativity, continuity, and
  convexity on `ℝ`.
* `Papers.arxiv_2111_00409.empiricalLossSq` and
  `Papers.arxiv_2111_00409.convexOn_empiricalLossSq`: the squared-error empirical loss and its
  non-negativity and convexity.
* `Papers.arxiv_2111_00409.radialRegularizer`,
  `Papers.arxiv_2111_00409.convexOn_radialRegularizer`,
  `Papers.arxiv_2111_00409.continuous_radialRegularizer`,
  `Papers.arxiv_2111_00409.coercive_of_convexOn_strictMonoOn_Ici`,
  `Papers.arxiv_2111_00409.strictConvexOn_radialRegularizer`, and
  `Papers.arxiv_2111_00409.not_strictConvexOn_radialRegularizer_id`: the radial norm regularizer
  `R(g) = ρ(‖g‖)`, its convexity, continuity, coercivity, strict convexity, and the ray
  counterexample when `ρ = id`.
* `Papers.arxiv_2111_00409.representerSubspace`, `Papers.arxiv_2111_00409.representerProj`,
  `Papers.arxiv_2111_00409.representerObj`, `Papers.arxiv_2111_00409.representerObjWithTop`,
  `Papers.arxiv_2111_00409.isMinOn_representerProj_withTop`,
  `Papers.arxiv_2111_00409.isMinOn_representerProj_of_isMinOn`, and
  `Papers.arxiv_2111_00409.mem_representerSubspace_of_isMinOn`: the general Hilbert-space
  representer theorem.

## Source correspondence

* `sec_04_MainOptimization.tex`, `\label{eqn:Emprical_loss_sum_of_squared_error}`:
  `empiricalLossSq`.
* `sec_04_MainOptimization.tex`, line 150, `\label{eqn:Huber}`: `huberLoss` (via
  `VariationalAnalysis.huberLoss`), `huberLoss_def`, `huberLoss_apply`, `huberLoss_of_abs_le`,
  `huberLoss_of_lt_abs`, `huberLoss_neg`, `huberLoss_nonneg`, `fenchel_le_huberLoss`,
  `convexOn_huberLoss`, `huberEmpiricalLoss`, `huberEmpiricalLoss_nonneg`,
  `convexOn_huberEmpiricalLoss`.
* `sec_04_MainOptimization.tex`, lines 158–159, `\label{eqn:smoothed-Huber}`: `pseudoHuberLoss`,
  `convexOn_pseudoHuberLoss`, and the standard nonnegative variant `repairedPseudoHuberLoss`
  (`repairedPseudoHuberLoss_def`, `repairedPseudoHuberLoss_neg`,
  `repairedPseudoHuberLoss_zero_of_nonneg`, `repairedPseudoHuberLoss_nonneg`,
  `continuous_repairedPseudoHuberLoss`, `convexOn_repairedPseudoHuberLoss`).
* `sec_04_MainOptimization.tex`, lines 163–165, and `sec_99_Appendix.tex`, line 414:
  `radialRegularizer`, `convexOn_radialRegularizer`,
  `continuous_radialRegularizer`, `coercive_of_convexOn_strictMonoOn_Ici`,
  `strictConvexOn_radialRegularizer`, `not_strictConvexOn_radialRegularizer_id`.
* `sec_99_Appendix.tex`, lines 1168–1173, `\label{eqn:opt_representer_thm}`:
  `representerSubspace`, `representerProj`, `representerObj`, `representerObjWithTop`,
  `isMinOn_representerProj_withTop`, `isMinOn_representerProj_of_isMinOn`,
  `mem_representerSubspace_of_isMinOn`.

## Formalization notes

* **Section IV-B / Proof of Main Theorem (`sec_99_Appendix.tex`, line 414)**:
  The text states that if `ρ : ℝ₊ → ℝ₊` is convex and strictly increasing, then `R(g) = ρ(‖g‖)` is
  strictly convex on `H`. When `ρ(r) = r` (which is convex and strictly increasing on `[0, ∞)`),
  `R(g) = ‖g‖` is affine along every non-zero ray and therefore not strictly convex
  (`not_strictConvexOn_radialRegularizer_id`). Strict convexity of `R` on a Hilbert space holds
  when `ρ` is strictly convex and strictly increasing on `[0, ∞)`
  (`strictConvexOn_radialRegularizer`).
* **Section IV-B (`sec_04_MainOptimization.tex`, lines 158–159)**:
  The printed pseudo-Huber expression `(e² + σ²)^{1/2} - σ²` (`pseudoHuberLoss`) is convex and
  continuous on `ℝ`, while taking value `σ - σ²` at `e = 0` for `σ ≥ 0`. The standard nonnegative
  variant `(e² + σ²)^{1/2} - σ` is provided alongside it as `repairedPseudoHuberLoss`, which
  vanishes at `e = 0` and is nonnegative on `ℝ` for every `0 ≤ σ`
  (`repairedPseudoHuberLoss_zero_of_nonneg`, `repairedPseudoHuberLoss_nonneg`).
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix

/-! ### Section 1: Empirical Losses and Radial Regularization -/

section LossesAndRegularizers

/-- The Huber loss function `L_σ : ℝ → ℝ` with threshold parameter `σ`, defined via
`VariationalAnalysis.huberLoss` (`σ * VariationalAnalysis.huberLoss σ e`). -/
noncomputable def huberLoss (σ e : ℝ) : ℝ :=
  σ * VariationalAnalysis.huberLoss σ e

/-- Definitional unfolding of `huberLoss`. -/
theorem huberLoss_def (σ e : ℝ) :
    huberLoss σ e = σ * VariationalAnalysis.huberLoss σ e := by rfl

/-- Piecewise quadratic-linear expansion of `huberLoss`. -/
theorem huberLoss_apply (σ e : ℝ) :
    huberLoss σ e =
      if |e| ≤ σ then (1 / 2 : ℝ) * e ^ 2 else σ * |e| - (1 / 2 : ℝ) * σ ^ 2 := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [huberLoss_def, zero_mul]
    split_ifs with he
    · rw [abs_nonpos_iff.mp he]; ring
    · ring
  · split_ifs with he
    · have h2σ : (2 : ℝ) * σ ≠ 0 := mul_ne_zero two_ne_zero hσ
      rw [huberLoss_def, VariationalAnalysis.huberLoss_of_abs_le he, ← mul_div_assoc]
      exact (div_eq_iff h2σ).mpr (by ring)
    · rw [huberLoss_def, VariationalAnalysis.huberLoss_of_lt_abs (not_le.mp he)]
      ring

/-- Quadratic-regime formula for `huberLoss` when `|e| ≤ σ`. -/
theorem huberLoss_of_abs_le {σ e : ℝ} (h : |e| ≤ σ) :
    huberLoss σ e = (1 / 2 : ℝ) * e ^ 2 := by
  simp [huberLoss_apply, h]

/-- Linear-regime formula for `huberLoss` when `σ < |e|`. -/
theorem huberLoss_of_lt_abs {σ e : ℝ} (h : σ < |e|) :
    huberLoss σ e = σ * |e| - (1 / 2 : ℝ) * σ ^ 2 := by
  simp [huberLoss_apply, not_le.mpr h]

/-- The Huber loss is an even function of the residual `e`. -/
@[simp, grind =]
theorem huberLoss_neg (σ e : ℝ) : huberLoss σ (-e) = huberLoss σ e := by
  rw [huberLoss_def, VariationalAnalysis.huberLoss_neg, ← huberLoss_def]

/-- For `0 ≤ σ`, the Huber loss `huberLoss σ` is nonnegative for every `e ∈ ℝ`. -/
theorem huberLoss_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (e : ℝ) : 0 ≤ huberLoss σ e := by
  by_cases he : |e| ≤ σ
  · rw [huberLoss_of_abs_le he]
    positivity
  · have hlt : σ < |e| := not_le.mp he
    rw [huberLoss_of_lt_abs hlt]
    have hsplit :
        σ * |e| - (1 / 2 : ℝ) * σ ^ 2 = σ * (|e| - σ) + (1 / 2 : ℝ) * σ ^ 2 := by ring
    rw [hsplit]
    have hmul : 0 ≤ σ * (|e| - σ) := mul_nonneg hσ (sub_nonneg.mpr hlt.le)
    linarith [sq_nonneg σ]

/-- Fenchel affine lower bound for the Huber loss: for every dual slope `v` with `|v| ≤ σ` and
every residual `e ∈ ℝ`, `v * e - (1 / 2) * v ^ 2 ≤ huberLoss σ e`. -/
theorem fenchel_le_huberLoss {σ e v : ℝ} (hv : |v| ≤ σ) :
    v * e - (1 / 2 : ℝ) * v ^ 2 ≤ huberLoss σ e := by
  have hve : v * e ≤ |v| * |e| := by rw [← abs_mul]; exact le_abs_self (v * e)
  by_cases he : |e| ≤ σ
  · rw [huberLoss_of_abs_le he]
    linarith [sq_nonneg (e - v)]
  · have hlt : σ < |e| := not_le.mp he
    rw [huberLoss_of_lt_abs hlt]
    have h1 : 0 ≤ (σ - |v|) * (|e| - σ) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 / 2 : ℝ) * (σ - |v|) ^ 2 := by positivity
    have h3 :
        σ * |e| - (1 / 2 : ℝ) * σ ^ 2 - (v * e - (1 / 2 : ℝ) * v ^ 2) =
          (σ - |v|) * (|e| - σ) + (1 / 2 : ℝ) * (σ - |v|) ^ 2 + (|v| * |e| - v * e) := by
      rw [← sq_abs v]; ring
    linarith

/-- For `0 ≤ σ`, the Huber loss `huberLoss σ` is convex on `ℝ`. -/
theorem convexOn_huberLoss {σ : ℝ} (hσ : 0 ≤ σ) : ConvexOn ℝ Set.univ (huberLoss σ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  let z : ℝ := a * x + b * y
  have hz_def : z = a * x + b * y := rfl
  let v : ℝ := max (-σ) (min σ z)
  have hv_def : v = max (-σ) (min σ z) := rfl
  have hv_abs : |v| ≤ σ :=
    abs_le.mpr ⟨le_max_left (-σ) (min σ z), max_le (neg_le_self hσ) (min_le_left σ z)⟩
  have hv_eq : v * z - (1 / 2 : ℝ) * v ^ 2 = huberLoss σ z := by
    by_cases hz : |z| ≤ σ
    · have hz_bounds : -σ ≤ z ∧ z ≤ σ := abs_le.mp hz
      have hvz : v = z := by
        rw [hv_def, min_eq_right hz_bounds.2, max_eq_right hz_bounds.1]
      rw [hvz, huberLoss_of_abs_le hz]
      ring
    · have hgt : σ < |z| := not_le.mp hz
      rw [huberLoss_of_lt_abs hgt]
      rcases le_or_gt 0 z with hz0 | hz0
      · have hσz : σ ≤ z := by linarith [abs_of_nonneg hz0]
        have hvσ : v = σ := by
          rw [hv_def, min_eq_left hσz, max_eq_right (neg_le_self hσ)]
        rw [hvσ, abs_of_nonneg hz0]
      · have hzneg : z ≤ -σ := by linarith [abs_of_neg hz0]
        have hzσ : z ≤ σ := hz0.le.trans hσ
        have hv_negσ : v = -σ := by
          rw [hv_def, min_eq_right hzσ, max_eq_left hzneg]
        rw [hv_negσ, abs_of_neg hz0]
        ring
  have hx_le : v * x - (1 / 2 : ℝ) * v ^ 2 ≤ huberLoss σ x := fenchel_le_huberLoss hv_abs
  have hy_le : v * y - (1 / 2 : ℝ) * v ^ 2 ≤ huberLoss σ y := fenchel_le_huberLoss hv_abs
  have hlin :
      v * z - (1 / 2 : ℝ) * v ^ 2 =
        a * (v * x - (1 / 2 : ℝ) * v ^ 2) + b * (v * y - (1 / 2 : ℝ) * v ^ 2) := by
    calc
      v * z - (1 / 2 : ℝ) * v ^ 2 =
          v * (a * x + b * y) - (a + b) * ((1 / 2 : ℝ) * v ^ 2) := by
        rw [hz_def, hab, one_mul]
      _ = a * (v * x - (1 / 2 : ℝ) * v ^ 2) + b * (v * y - (1 / 2 : ℝ) * v ^ 2) := by ring
  change huberLoss σ z ≤ a * huberLoss σ x + b * huberLoss σ y
  rw [← hv_eq]
  calc
    v * z - (1 / 2 : ℝ) * v ^ 2 =
        a * (v * x - (1 / 2 : ℝ) * v ^ 2) + b * (v * y - (1 / 2 : ℝ) * v ^ 2) := hlin
    _ ≤ a * huberLoss σ x + b * huberLoss σ y :=
      add_le_add (mul_le_mul_of_nonneg_left hx_le ha) (mul_le_mul_of_nonneg_left hy_le hb)

/-- The pseudo-Huber loss function `L_σ(e) = √(e² + σ²) - σ²`. -/
noncomputable def pseudoHuberLoss (σ e : ℝ) : ℝ :=
  Real.sqrt (e ^ 2 + σ ^ 2) - σ ^ 2

/-- Definitional expansion of `pseudoHuberLoss`. -/
theorem pseudoHuberLoss_def (σ e : ℝ) :
    pseudoHuberLoss σ e = Real.sqrt (e ^ 2 + σ ^ 2) - σ ^ 2 := by rfl

/-- The pseudo-Huber loss is an even function of the residual `e`. -/
@[simp, grind =]
theorem pseudoHuberLoss_neg (σ e : ℝ) : pseudoHuberLoss σ (-e) = pseudoHuberLoss σ e := by
  simp [pseudoHuberLoss]

/-- The pseudo-Huber loss is continuous on `ℝ` for every `σ ∈ ℝ`. -/
theorem continuous_pseudoHuberLoss (σ : ℝ) : Continuous (pseudoHuberLoss σ) := by
  unfold pseudoHuberLoss; fun_prop

/-- The pseudo-Huber loss is convex on `ℝ` for every `σ ∈ ℝ`. -/
theorem convexOn_pseudoHuberLoss (σ : ℝ) : ConvexOn ℝ Set.univ (pseudoHuberLoss σ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [pseudoHuberLoss, smul_eq_mul]
  have hx_nonneg : 0 ≤ x ^ 2 + σ ^ 2 := by positivity
  have hy_nonneg : 0 ≤ y ^ 2 + σ ^ 2 := by positivity
  have hxy_cs : x * y + σ ^ 2 ≤ Real.sqrt (x ^ 2 + σ ^ 2) * Real.sqrt (y ^ 2 + σ ^ 2) := by
    have hprod_nonneg : 0 ≤ Real.sqrt (x ^ 2 + σ ^ 2) * Real.sqrt (y ^ 2 + σ ^ 2) := by positivity
    have hsq_le :
        (x * y + σ ^ 2) ^ 2 ≤
          (Real.sqrt (x ^ 2 + σ ^ 2) * Real.sqrt (y ^ 2 + σ ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hx_nonneg, Real.sq_sqrt hy_nonneg]
      have hdiff : 0 ≤ σ ^ 2 * (x - y) ^ 2 := by positivity
      linarith
    exact (abs_le_of_sq_le_sq' hsq_le hprod_nonneg).2
  have hrhs_nonneg :
      0 ≤ a * Real.sqrt (x ^ 2 + σ ^ 2) + b * Real.sqrt (y ^ 2 + σ ^ 2) := by positivity
  have hsqrt_le :
      Real.sqrt ((a * x + b * y) ^ 2 + σ ^ 2) ≤
        a * Real.sqrt (x ^ 2 + σ ^ 2) + b * Real.sqrt (y ^ 2 + σ ^ 2) := by
    rw [← Real.sqrt_sq hrhs_nonneg]
    refine Real.sqrt_le_sqrt ?_
    have hsigma : σ ^ 2 = (a + b) ^ 2 * σ ^ 2 := by rw [hab, one_pow, one_mul]
    have hsq_expand :
        (a * Real.sqrt (x ^ 2 + σ ^ 2) + b * Real.sqrt (y ^ 2 + σ ^ 2)) ^ 2 =
          a ^ 2 * (x ^ 2 + σ ^ 2) + b ^ 2 * (y ^ 2 + σ ^ 2) +
            2 * (a * b) * (Real.sqrt (x ^ 2 + σ ^ 2) * Real.sqrt (y ^ 2 + σ ^ 2)) := by
      calc
        (a * Real.sqrt (x ^ 2 + σ ^ 2) + b * Real.sqrt (y ^ 2 + σ ^ 2)) ^ 2 =
            a ^ 2 * Real.sqrt (x ^ 2 + σ ^ 2) ^ 2 + b ^ 2 * Real.sqrt (y ^ 2 + σ ^ 2) ^ 2 +
              2 * (a * b) * (Real.sqrt (x ^ 2 + σ ^ 2) * Real.sqrt (y ^ 2 + σ ^ 2)) := by ring
        _ = a ^ 2 * (x ^ 2 + σ ^ 2) + b ^ 2 * (y ^ 2 + σ ^ 2) +
              2 * (a * b) * (Real.sqrt (x ^ 2 + σ ^ 2) * Real.sqrt (y ^ 2 + σ ^ 2)) := by
          rw [Real.sq_sqrt hx_nonneg, Real.sq_sqrt hy_nonneg]
    have hab_nonneg : 0 ≤ a * b := mul_nonneg ha hb
    have hmul :
        2 * (a * b) * (x * y + σ ^ 2) ≤
          2 * (a * b) * (Real.sqrt (x ^ 2 + σ ^ 2) * Real.sqrt (y ^ 2 + σ ^ 2)) := by nlinarith
    linarith
  have hsub :
      a * (Real.sqrt (x ^ 2 + σ ^ 2) - σ ^ 2) + b * (Real.sqrt (y ^ 2 + σ ^ 2) - σ ^ 2) =
        a * Real.sqrt (x ^ 2 + σ ^ 2) + b * Real.sqrt (y ^ 2 + σ ^ 2) - (a + b) * σ ^ 2 := by ring
  rw [hsub, hab, one_mul]
  exact sub_le_sub_right hsqrt_le (σ ^ 2)

/-- The standard nonnegative pseudo-Huber loss function `√(e² + σ²) - σ`. -/
noncomputable def repairedPseudoHuberLoss (σ e : ℝ) : ℝ :=
  Real.sqrt (e ^ 2 + σ ^ 2) - σ

/-- Definitional expansion of `repairedPseudoHuberLoss`. -/
theorem repairedPseudoHuberLoss_def (σ e : ℝ) :
    repairedPseudoHuberLoss σ e = Real.sqrt (e ^ 2 + σ ^ 2) - σ := by rfl

/-- The repaired pseudo-Huber loss is an even function of the residual `e`. -/
@[simp, grind =]
theorem repairedPseudoHuberLoss_neg (σ e : ℝ) :
    repairedPseudoHuberLoss σ (-e) = repairedPseudoHuberLoss σ e := by
  simp [repairedPseudoHuberLoss]

/-- For `0 ≤ σ`, the repaired pseudo-Huber loss vanishes at `e = 0`. -/
theorem repairedPseudoHuberLoss_zero_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) :
    repairedPseudoHuberLoss σ 0 = 0 := by
  simp [repairedPseudoHuberLoss, Real.sqrt_sq hσ]

/-- For `0 ≤ σ`, the repaired pseudo-Huber loss is nonnegative for every `e ∈ ℝ`. -/
theorem repairedPseudoHuberLoss_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (e : ℝ) :
    0 ≤ repairedPseudoHuberLoss σ e := by
  rw [repairedPseudoHuberLoss_def, sub_nonneg]
  calc
    σ = Real.sqrt (σ ^ 2) := (Real.sqrt_sq hσ).symm
    _ ≤ Real.sqrt (e ^ 2 + σ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg e))

/-- The repaired pseudo-Huber loss is continuous on `ℝ` for every `σ ∈ ℝ`. -/
theorem continuous_repairedPseudoHuberLoss (σ : ℝ) : Continuous (repairedPseudoHuberLoss σ) := by
  unfold repairedPseudoHuberLoss; fun_prop

/-- The repaired pseudo-Huber loss is convex on `ℝ` for every `σ ∈ ℝ`. -/
theorem convexOn_repairedPseudoHuberLoss (σ : ℝ) :
    ConvexOn ℝ Set.univ (repairedPseudoHuberLoss σ) := by
  have h : repairedPseudoHuberLoss σ = pseudoHuberLoss σ + (fun _ ↦ σ ^ 2 - σ) := by
    ext e
    simp only [Pi.add_apply, repairedPseudoHuberLoss, pseudoHuberLoss]
    ring
  rw [h]
  exact (convexOn_pseudoHuberLoss σ).add (convexOn_const (σ ^ 2 - σ) convex_univ)

/-- The sum-of-squared-errors empirical loss `∑ i, (pred i - y i)²`. -/
def empiricalLossSq {n : ℕ} (pred y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (pred i - y i) ^ 2

/-- Definitional expansion of `empiricalLossSq`. -/
theorem empiricalLossSq_def {n : ℕ} (pred y : Fin n → ℝ) :
    empiricalLossSq pred y = ∑ i : Fin n, (pred i - y i) ^ 2 := by rfl

/-- The squared-error empirical loss is non-negative. -/
theorem empiricalLossSq_nonneg {n : ℕ} (pred y : Fin n → ℝ) :
    0 ≤ empiricalLossSq pred y :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (pred i - y i)

/-- For fixed `y`, the squared-error empirical loss `pred ↦ empiricalLossSq pred y` is convex on
`ℝ^n`. -/
theorem convexOn_empiricalLossSq {n : ℕ} (y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun pred : Fin n → ℝ ↦ empiricalLossSq pred y) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [empiricalLossSq, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomb : a * u i + b * v i - y i = a * (u i - y i) + b * (v i - y i) := by
    calc
      a * u i + b * v i - y i = a * u i + b * v i - (a + b) * y i := by rw [hab, one_mul]
      _ = a * (u i - y i) + b * (v i - y i) := by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcomb]
  have hdiff :
      a * (u i - y i) ^ 2 + b * (v i - y i) ^ 2 -
        (a * (u i - y i) + b * (v i - y i)) ^ 2 =
        a * b * ((u i - y i) - (v i - y i)) ^ 2 := by
    calc
      a * (u i - y i) ^ 2 + b * (v i - y i) ^ 2 -
          (a * (u i - y i) + b * (v i - y i)) ^ 2 =
        (a + b) * (a * (u i - y i) ^ 2 + b * (v i - y i) ^ 2) -
          (a * (u i - y i) + b * (v i - y i)) ^ 2 := by rw [hab, one_mul]
      _ = a * b * ((u i - y i) - (v i - y i)) ^ 2 := by ring
  have hnn : 0 ≤ a * b * ((u i - y i) - (v i - y i)) ^ 2 := by positivity
  linarith

/-- The Huber empirical loss `∑ i, L_σ(pred i - y i)`. -/
noncomputable def huberEmpiricalLoss {n : ℕ} (σ : ℝ) (pred y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, huberLoss σ (pred i - y i)

/-- Definitional expansion of `huberEmpiricalLoss`. -/
theorem huberEmpiricalLoss_def {n : ℕ} (σ : ℝ) (pred y : Fin n → ℝ) :
    huberEmpiricalLoss σ pred y = ∑ i : Fin n, huberLoss σ (pred i - y i) := by rfl

/-- For `0 ≤ σ`, the Huber empirical loss is non-negative. -/
theorem huberEmpiricalLoss_nonneg {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (pred y : Fin n → ℝ) :
    0 ≤ huberEmpiricalLoss σ pred y :=
  Finset.sum_nonneg fun i _ ↦ huberLoss_nonneg hσ (pred i - y i)

/-- For `0 ≤ σ` and fixed `y`, `pred ↦ huberEmpiricalLoss σ pred y` is convex on `ℝ^n`. -/
theorem convexOn_huberEmpiricalLoss {n : ℕ} {σ : ℝ} (hσ : 0 ≤ σ) (y : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (fun pred : Fin n → ℝ ↦ huberEmpiricalLoss σ pred y) := by
  refine ⟨convex_univ, ?_⟩
  intro u _ v _ a b ha hb hab
  simp only [huberEmpiricalLoss, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcomb : a * u i + b * v i - y i = a • (u i - y i) + b • (v i - y i) := by
    simp only [smul_eq_mul]
    calc
      a * u i + b * v i - y i = a * u i + b * v i - (a + b) * y i := by rw [hab, one_mul]
      _ = a * (u i - y i) + b * (v i - y i) := by ring
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hcomb]
  exact (convexOn_huberLoss hσ).2 (by trivial) (by trivial) ha hb hab

/-- The radial norm regularizer `R(g) = ρ(‖g‖)` on a normed space `H`. -/
def radialRegularizer {H : Type*} [NormedAddCommGroup H] (ρ : ℝ → ℝ) (g : H) : ℝ :=
  ρ ‖g‖

/-- Unapplied definitional expansion of `radialRegularizer`. -/
theorem radialRegularizer_def {H : Type*} [NormedAddCommGroup H] (ρ : ℝ → ℝ) :
    radialRegularizer (H := H) ρ = fun g ↦ ρ ‖g‖ := by rfl

@[simp, grind =]
theorem radialRegularizer_apply {H : Type*} [NormedAddCommGroup H] (ρ : ℝ → ℝ) (g : H) :
    radialRegularizer ρ g = ρ ‖g‖ := by rfl

/-- If `ρ : ℝ → ℝ` is convex and non-decreasing on `[0, ∞)`, then `ρ` is continuous on `[0, ∞)`
(including right-continuity at `0`). -/
theorem continuousOn_of_convexOn_monotoneOn_Ici {ρ : ℝ → ℝ}
    (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_mono : MonotoneOn ρ (Set.Ici 0)) :
    ContinuousOn ρ (Set.Ici 0) := by
  refine hρ_conv.continuousOn_Ici ?_
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have h01 : ρ 0 ≤ ρ 1 := hρ_mono h0_mem (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_le_one
  rcases eq_or_lt_of_le h01 with heq | hlt
  · refine ⟨1, zero_lt_one, fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx] at hdist
    have hx1 : x ≤ 1 := le_of_lt hdist
    have hlo : ρ 0 ≤ ρ x := hρ_mono h0_mem hx hx
    have hhi : ρ x ≤ ρ 1 := hρ_mono hx (by norm_num : (1 : ℝ) ∈ Set.Ici 0) hx1
    have hxeq : ρ x = ρ 0 := le_antisymm (hhi.trans heq.symm.le) hlo
    simpa [hxeq] using hε
  · have hpos : 0 < ρ 1 - ρ 0 := sub_pos.mpr hlt
    refine ⟨min 1 (ε / (ρ 1 - ρ 0)), lt_min zero_lt_one (div_pos hε hpos), fun x hx hdist ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx] at hdist
    have hx1 : x ≤ 1 := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
    have hx_div : x < ε / (ρ 1 - ρ 0) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hmul : x * (ρ 1 - ρ 0) < ε := (lt_div_iff₀ hpos).mp hx_div
    have hlo : ρ 0 ≤ ρ x := hρ_mono h0_mem hx hx
    have hconv_x : ρ x ≤ (1 - x) * ρ 0 + x * ρ 1 := by
      have h := hρ_conv.2 h0_mem (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
        (sub_nonneg.mpr hx1) hx (by ring)
      simpa [smul_eq_mul] using h
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
    linarith

/-- If `ρ : ℝ → ℝ` is convex and non-decreasing on `[0, ∞)`, then the radial regularizer
`g ↦ ρ(‖g‖)` is continuous on any normed group `H`. -/
theorem continuous_radialRegularizer {H : Type*} [NormedAddCommGroup H] {ρ : ℝ → ℝ}
    (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_mono : MonotoneOn ρ (Set.Ici 0)) :
    Continuous (radialRegularizer ρ : H → ℝ) :=
  (continuousOn_of_convexOn_monotoneOn_Ici hρ_conv hρ_mono).comp_continuous
    continuous_norm fun g ↦ norm_nonneg g

/-- Linear coercivity lower bound for any convex strictly increasing function `ρ` on `[0, ∞)`:
`0 < ρ 1 - ρ 0` and for all `r ≥ 1`, `ρ 0 + (ρ 1 - ρ 0) * r ≤ ρ r`. -/
theorem coercive_of_convexOn_strictMonoOn_Ici {ρ : ℝ → ℝ}
    (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0)) :
    0 < ρ 1 - ρ 0 ∧ ∀ r : ℝ, 1 ≤ r → ρ 0 + (ρ 1 - ρ 0) * r ≤ ρ r := by
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have h01 : ρ 0 < ρ 1 :=
    hρ_smono h0_mem (by norm_num : (1 : ℝ) ∈ Set.Ici 0) zero_lt_one
  refine ⟨sub_pos.mpr h01, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr_mem : r ∈ Set.Ici (0 : ℝ) := le_of_lt hr_pos
  have ha : 0 ≤ 1 - 1 / r := by
    rw [sub_nonneg, div_le_one hr_pos]
    exact hr
  have hb : 0 ≤ 1 / r := by positivity
  have hcomb : (1 - 1 / r) • (0 : ℝ) + (1 / r) • r = 1 := by
    simp only [smul_eq_mul]
    field_simp
    ring
  have hle := hρ_conv.2 h0_mem hr_mem ha hb (by ring)
  rw [hcomb] at hle
  simp only [smul_eq_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hr_pos)
  have h1 : r * ((1 - 1 / r) * ρ 0 + 1 / r * ρ r) = (r - 1) * ρ 0 + ρ r := by
    field_simp
  linarith

/-- If `ρ : ℝ → ℝ` is convex and non-decreasing on `[0, ∞)`, then the radial regularizer
`g ↦ ρ(‖g‖)` is convex on any real normed space `H`. -/
theorem convexOn_radialRegularizer {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : ℝ → ℝ} (hρ_conv : ConvexOn ℝ (Set.Ici 0) ρ) (hρ_mono : MonotoneOn ρ (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (radialRegularizer ρ : H → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [radialRegularizer_apply, smul_eq_mul]
  have hnorm_le : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le (a • x) (b • y)
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hcomb_nonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
  exact le_trans (hρ_mono (norm_nonneg _) hcomb_nonneg hnorm_le)
    (hρ_conv.2 (norm_nonneg x) (norm_nonneg y) ha hb hab)

/-- On a real inner product space `H`, if `ρ : ℝ → ℝ` is strictly convex and strictly increasing
on `[0, ∞)`, then the radial regularizer `g ↦ ρ(‖g‖)` is strictly convex on `H`. -/
theorem strictConvexOn_radialRegularizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {ρ : ℝ → ℝ}
    (hρ_sconv : StrictConvexOn ℝ (Set.Ici 0) ρ) (hρ_smono : StrictMonoOn ρ (Set.Ici 0)) :
    StrictConvexOn ℝ Set.univ (radialRegularizer ρ : H → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  simp only [radialRegularizer_apply, smul_eq_mul]
  have ha0 : 0 ≤ a := le_of_lt ha
  have hb0 : 0 ≤ b := le_of_lt hb
  have hnorm_le : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le (a • x) (b • y)
      _ = a * ‖x‖ + b * ‖y‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb0]
  have hcomb_nonneg : 0 ≤ a * ‖x‖ + b * ‖y‖ := by positivity
  by_cases hnorm_eq : ‖x‖ = ‖y‖
  · have hnorm_lt : ‖a • x + b • y‖ < a * ‖x‖ + b * ‖y‖ := by
      have hsub_pos : 0 < ‖x - y‖ ^ 2 := by
        have hne : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
        positivity
      have hsub_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
      have hadd_sq :
          ‖a • x + b • y‖ ^ 2 =
            a ^ 2 * ‖x‖ ^ 2 + 2 * (a * b * ⟪x, y⟫_ℝ) + b ^ 2 * ‖y‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha0,
          Real.norm_of_nonneg hb0, real_inner_smul_left, real_inner_smul_right]
        ring
      have hsq_lt : ‖a • x + b • y‖ ^ 2 < (a * ‖x‖ + b * ‖y‖) ^ 2 := by
        have hdiff :
            (a * ‖x‖ + b * ‖y‖) ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
          rw [hadd_sq, hsub_sq, hnorm_eq]; ring
        have hprod_pos : 0 < a * b * ‖x - y‖ ^ 2 := mul_pos (mul_pos ha hb) hsub_pos
        linarith
      nlinarith [norm_nonneg (a • x + b • y), hcomb_nonneg]
    exact lt_of_lt_of_le (hρ_smono (norm_nonneg _) hcomb_nonneg hnorm_lt)
      (hρ_sconv.convexOn.2 (norm_nonneg x) (norm_nonneg y) ha0 hb0 hab)
  · exact lt_of_le_of_lt (hρ_smono.monotoneOn (norm_nonneg _) hcomb_nonneg hnorm_le)
      (hρ_sconv.2 (norm_nonneg x) (norm_nonneg y) hnorm_eq ha hb hab)

/-- When `ρ = id` (`r ↦ r`), which is convex and strictly increasing on `[0, ∞)`, the radial
regularizer `R(g) = ‖g‖` is not strictly convex along any non-zero ray `v ≠ 0`. -/
theorem not_strictConvexOn_radialRegularizer_id {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {v : H} (hv : v ≠ 0) :
    ¬ StrictConvexOn ℝ Set.univ (radialRegularizer (id : ℝ → ℝ) : H → ℝ) := by
  intro hsc
  have hne : v ≠ (2 : ℝ) • v := by
    intro h
    have hsub : (2 : ℝ) • v - (1 : ℝ) • v = 0 := by rw [one_smul, ← h, sub_self]
    rw [← sub_smul] at hsub
    norm_num at hsub
    exact hv hsub
  have hlt :=
    hsc.2 (by trivial : v ∈ Set.univ) (by trivial : (2 : ℝ) • v ∈ Set.univ) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [radialRegularizer_apply, id_eq, smul_smul, smul_eq_mul] at hlt
  have hcomb : (1 / 2 : ℝ) • v + (1 / 2 * 2 : ℝ) • v = (3 / 2 : ℝ) • v := by
    rw [← add_smul]; norm_num
  rw [hcomb, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hlt
  linarith

end LossesAndRegularizers

/-! ### Section 2: General Hilbert-Space Representer Theorem -/

section RepresenterTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {I : Type*}

/-- The representer subspace `W = span {w_i}_{i ∈ I}` spanned by a family `w : I → H` in a real
inner product space `H`. -/
def representerSubspace (w : I → H) : Submodule ℝ H :=
  Submodule.span ℝ (Set.range w)

/-- Definitional expansion of `representerSubspace`. -/
theorem representerSubspace_def (w : I → H) :
    representerSubspace w = Submodule.span ℝ (Set.range w) := by rfl

/-- Every generator `w i` belongs to `representerSubspace w`. -/
@[simp]
theorem mem_representerSubspace_self (w : I → H) (i : I) :
    w i ∈ representerSubspace w :=
  Submodule.subset_span (Set.mem_range_self i)

variable [Finite I]

/-- When `I` is finite, `representerSubspace w` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalRepresenterSubspace (w : I → H) :
    FiniteDimensional ℝ (representerSubspace w) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range w)

/-- When `I` is finite, `representerSubspace w` is a complete subspace of `H`. -/
instance instCompleteSpaceRepresenterSubspace (w : I → H) :
    CompleteSpace (representerSubspace w) :=
  FiniteDimensional.completeSpace ℝ (representerSubspace w)

/-- The orthogonal projection `P_W(g)` of `g ∈ H` onto `representerSubspace w`. -/
noncomputable def representerProj (w : I → H) (g : H) : H :=
  (representerSubspace w).starProjection g

/-- Definitional expansion of `representerProj`. -/
theorem representerProj_def (w : I → H) (g : H) :
    representerProj w g = (representerSubspace w).starProjection g := by rfl

/-- The orthogonal projection `representerProj w g` lies in `representerSubspace w`. -/
@[simp]
theorem representerProj_mem (w : I → H) (g : H) :
    representerProj w g ∈ representerSubspace w :=
  Submodule.starProjection_apply_mem (representerSubspace w) g

/-- Orthogonal projection onto `representerSubspace w` fixes every element of
`representerSubspace w`. -/
theorem representerProj_eq_self_of_mem {w : I → H} {g : H} (hg : g ∈ representerSubspace w) :
    representerProj w g = g :=
  Submodule.starProjection_eq_self_iff.mpr hg

/-- The residual `g - representerProj w g` is orthogonal to `representerSubspace w`. -/
theorem sub_representerProj_mem_orthogonal (w : I → H) (g : H) :
    g - representerProj w g ∈ (representerSubspace w)ᗮ :=
  Submodule.sub_starProjection_mem_orthogonal g

/-- Orthogonal projection onto `representerSubspace w` preserves all evaluation inner products
`⟪w i, g⟫_ℝ`. -/
@[simp]
theorem inner_representerProj_eq (w : I → H) (g : H) (i : I) :
    ⟪w i, representerProj w g⟫_ℝ = ⟪w i, g⟫_ℝ := by
  have horth : ⟪w i, g - representerProj w g⟫_ℝ = 0 :=
    (sub_representerProj_mem_orthogonal w g) (w i) (mem_representerSubspace_self w i)
  rw [inner_sub_right, sub_eq_zero] at horth
  exact horth.symm

/-- Pythagorean decomposition `‖g‖² = ‖representerProj w g‖² + ‖g - representerProj w g‖²`. -/
theorem norm_sq_eq_representerProj_add_sub (w : I → H) (g : H) :
    ‖g‖ ^ 2 = ‖representerProj w g‖ ^ 2 + ‖g - representerProj w g‖ ^ 2 := by
  have horth : ⟪representerProj w g, g - representerProj w g⟫_ℝ = 0 :=
    (sub_representerProj_mem_orthogonal w g) (representerProj w g) (representerProj_mem w g)
  have hsum : representerProj w g + (g - representerProj w g) = g := add_sub_cancel _ _
  calc
    ‖g‖ ^ 2 = ‖representerProj w g + (g - representerProj w g)‖ ^ 2 := by rw [hsum]
    _ = ‖representerProj w g‖ ^ 2 + 2 * ⟪representerProj w g, g - representerProj w g⟫_ℝ +
          ‖g - representerProj w g‖ ^ 2 := norm_add_sq_real _ _
    _ = ‖representerProj w g‖ ^ 2 + ‖g - representerProj w g‖ ^ 2 := by rw [horth]; ring

/-- Orthogonal projection onto `representerSubspace w` does not increase the Hilbert-space norm:
`‖representerProj w g‖ ≤ ‖g‖`. -/
theorem norm_representerProj_le (w : I → H) (g : H) :
    ‖representerProj w g‖ ≤ ‖g‖ := by
  have hpyth := norm_sq_eq_representerProj_add_sub w g
  have hnonneg : 0 ≤ ‖g - representerProj w g‖ ^ 2 := sq_nonneg _
  have hsq : ‖representerProj w g‖ ^ 2 ≤ ‖g‖ ^ 2 := by linarith
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg g)).2

/-- If `g ∉ representerSubspace w`, then orthogonal projection strictly decreases the Hilbert-space
norm: `‖representerProj w g‖ < ‖g‖`. -/
theorem norm_representerProj_lt_of_notMem {w : I → H} {g : H} (hg : g ∉ representerSubspace w) :
    ‖representerProj w g‖ < ‖g‖ := by
  have hne : g - representerProj w g ≠ 0 := by
    intro hzero
    apply hg
    rw [sub_eq_zero.mp hzero]
    exact representerProj_mem w g
  have hpos : 0 < ‖g - representerProj w g‖ ^ 2 := by
    have hnorm_ne : ‖g - representerProj w g‖ ≠ 0 := norm_ne_zero_iff.mpr hne
    positivity
  have hsq : ‖representerProj w g‖ ^ 2 < ‖g‖ ^ 2 := by
    have hpyth := norm_sq_eq_representerProj_add_sub w g
    linarith
  nlinarith [norm_nonneg (representerProj w g), norm_nonneg g]

omit [Finite I] in
/-- The real-valued objective functional `e(⟪w_i, g⟫_{i ∈ I}) + r(‖g‖)` of the general
Hilbert-space representer theorem. -/
def representerObj (w : I → H) (e : (I → ℝ) → ℝ) (r : ℝ → ℝ) (g : H) : ℝ :=
  e (fun i ↦ ⟪w i, g⟫_ℝ) + r ‖g‖

omit [Finite I] in
/-- Definitional expansion of `representerObj`. -/
theorem representerObj_def (w : I → H) (e : (I → ℝ) → ℝ) (r : ℝ → ℝ) (g : H) :
    representerObj w e r g = e (fun i ↦ ⟪w i, g⟫_ℝ) + r ‖g‖ := by rfl

omit [Finite I] in
/-- The `ℝ ∪ {+∞}`-valued (`WithTop ℝ`) objective functional `e(⟪w_i, g⟫_{i ∈ I}) + r(‖g‖)` of
the Hilbert-space representer theorem for extended-real losses `e : ℝ^I → ℝ ∪ {+∞}`. -/
def representerObjWithTop (w : I → H) (e : (I → ℝ) → WithTop ℝ) (r : ℝ → ℝ)
    (g : H) : WithTop ℝ :=
  e (fun i ↦ ⟪w i, g⟫_ℝ) + (r ‖g‖ : WithTop ℝ)

omit [Finite I] in
/-- Definitional expansion of `representerObjWithTop`. -/
theorem representerObjWithTop_def (w : I → H) (e : (I → ℝ) → WithTop ℝ) (r : ℝ → ℝ) (g : H) :
    representerObjWithTop w e r g = e (fun i ↦ ⟪w i, g⟫_ℝ) + (r ‖g‖ : WithTop ℝ) := by rfl

/-- General Hilbert-space representer theorem for extended-real losses `e : ℝ^I → ℝ ∪ {+∞}`:
if `r : ℝ → ℝ` is non-decreasing on `[0, ∞)` and `g ∈ H` minimizes `representerObjWithTop w e r`
over `H`, then `representerProj w g ∈ representerSubspace w` is also a global minimizer over `H`. -/
theorem isMinOn_representerProj_withTop (w : I → H) (e : (I → ℝ) → WithTop ℝ) {r : ℝ → ℝ}
    (hr : MonotoneOn r (Set.Ici 0)) {g : H}
    (hg_min : IsMinOn (representerObjWithTop w e r) Set.univ g) :
    representerProj w g ∈ representerSubspace w ∧
      IsMinOn (representerObjWithTop w e r) Set.univ (representerProj w g) := by
  have hle : representerObjWithTop w e r (representerProj w g) ≤ representerObjWithTop w e r g := by
    simp only [representerObjWithTop, inner_representerProj_eq]
    gcongr
    exact hr (norm_nonneg _) (norm_nonneg _) (norm_representerProj_le w g)
  exact ⟨representerProj_mem w g, fun h hh ↦ le_trans hle (hg_min hh)⟩

/-- If `r : ℝ → ℝ` is non-decreasing on `[0, ∞)`, then orthogonal projection onto
`representerSubspace w` does not increase `representerObj w e r`. -/
theorem representerObj_representerProj_le (w : I → H) (e : (I → ℝ) → ℝ) {r : ℝ → ℝ}
    (hr : MonotoneOn r (Set.Ici 0)) (g : H) :
    representerObj w e r (representerProj w g) ≤ representerObj w e r g := by
  simp only [representerObj, inner_representerProj_eq]
  gcongr
  exact hr (norm_nonneg _) (norm_nonneg _) (norm_representerProj_le w g)

/-- If `r : ℝ → ℝ` is non-decreasing on `[0, ∞)` and `g` minimizes `representerObj w e r` over a
measurement-constrained feasible set `{h : H | (fun i ↦ ⟪w i, h⟫_ℝ) ∈ C}`, then
`representerProj w g ∈ representerSubspace w` is also a minimizer over the same feasible set. -/
theorem isMinOn_representerProj_of_isMinOn (w : I → H) (e : (I → ℝ) → ℝ)
    (C : Set (I → ℝ)) {r : ℝ → ℝ} (hr : MonotoneOn r (Set.Ici 0)) {g : H}
    (hg_mem : (fun i ↦ ⟪w i, g⟫_ℝ) ∈ C)
    (hg_min : IsMinOn (representerObj w e r) {h : H | (fun i ↦ ⟪w i, h⟫_ℝ) ∈ C} g) :
    representerProj w g ∈ representerSubspace w ∧
      (fun i ↦ ⟪w i, representerProj w g⟫_ℝ) ∈ C ∧
      IsMinOn (representerObj w e r) {h : H | (fun i ↦ ⟪w i, h⟫_ℝ) ∈ C}
        (representerProj w g) := by
  refine ⟨representerProj_mem w g, by simpa using hg_mem, ?_⟩
  intro h hh
  exact le_trans (representerObj_representerProj_le w e hr g) (hg_min hh)

/-- If `r : ℝ → ℝ` is strictly increasing on `[0, ∞)` and `g ∉ representerSubspace w`, then
orthogonal projection onto `representerSubspace w` strictly decreases `representerObj w e r`. -/
theorem representerObj_representerProj_lt_of_notMem (w : I → H) (e : (I → ℝ) → ℝ) {r : ℝ → ℝ}
    (hr : StrictMonoOn r (Set.Ici 0)) {g : H} (hg : g ∉ representerSubspace w) :
    representerObj w e r (representerProj w g) < representerObj w e r g := by
  simp only [representerObj, inner_representerProj_eq]
  gcongr
  exact hr (norm_nonneg _) (norm_nonneg _) (norm_representerProj_lt_of_notMem hg)

/-- If `r : ℝ → ℝ` is strictly increasing on `[0, ∞)`, then every minimizer `g` of
`representerObj w e r` on `{h : H | (fun i ↦ ⟪w i, h⟫_ℝ) ∈ C}` belongs to
`representerSubspace w`. -/
theorem mem_representerSubspace_of_isMinOn (w : I → H) (e : (I → ℝ) → ℝ)
    (C : Set (I → ℝ)) {r : ℝ → ℝ} (hr : StrictMonoOn r (Set.Ici 0)) {g : H}
    (hg_mem : (fun i ↦ ⟪w i, g⟫_ℝ) ∈ C)
    (hg_min : IsMinOn (representerObj w e r) {h : H | (fun i ↦ ⟪w i, h⟫_ℝ) ∈ C} g) :
    g ∈ representerSubspace w := by
  by_contra hg_notMem
  have hproj_mem : (fun i ↦ ⟪w i, representerProj w g⟫_ℝ) ∈ C := by simpa using hg_mem
  have hle : representerObj w e r g ≤ representerObj w e r (representerProj w g) :=
    hg_min hproj_mem
  have hlt : representerObj w e r (representerProj w g) < representerObj w e r g :=
    representerObj_representerProj_lt_of_notMem w e hr hg_notMem
  exact lt_irrefl _ (lt_of_le_of_lt hle hlt)

end RepresenterTheorem

end Papers.arxiv_2111_00409
