module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dihan Dai, Yekaterina Epshteyn, Akil
   Narayan, "Hyperbolicity-Preserving and Well-Balanced Stochastic Galerkin Method for
   Two-Dimensional Shallow Water Equations", arXiv:2104.11268, https://arxiv.org/abs/2104.11268,
   DOI: https://doi.org/10.1016/j.jcp.2021.110901. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2104_11268.Hyperbolicity

/-!
# Mixed Error Norm, Stochastic Collocation, and Section 5 Benchmark Setups

Formalizes the Section 5 error metric, stochastic collocation projection, Beta–Jacobi
distributions, and benchmark test setups (`Dai_Epshteyn_Narayan_2D.tex`, lines 650–858):

1. **Beta–Jacobi distributions and $4 \times 4$ tensor index set** (`\eqref{eq:betafamily}`,
   `\eqref{eq:index1}`): `jacobiPDFReal_eq_betafamily`, `jacobiPDFReal_neg`,
   `integral_id_jacobiMeasure` (with `(0, 0)`, `(1, 3)`, `(3, 1)`), and `tensorIndexFinset 4 4`.
2. **Mixed $L^1(\Omega_{xy}; L^2_\rho(\Omega_\xi; \mathbb{R}^3))$ error norm** (`\eqref{eq:err}`):
   `stochL2Norm` (`eLpNorm` bridge, Minkowski inequality, Parseval identity), `sgMixedNorm`,
   `sgMixedErrorNorm` (symmetry, homogeneity, triangle inequality, Parseval reduction
   `sgMixedErrorNorm_pceEval`, and $K = 2$ Legendre witness on $[0, 2] \times [0, 1]$).
3. **Stochastic collocation (SC) operator** (Example 2): `scPceCoeff`, `scPceEval`, exact
   recovery on $P_\Lambda$ ($K \le M$, including $K = 8, M = 100$) and affine functions.
4. **Section 5 constants and Examples 1–5**: `exGravConst`, `exMinmodTheta`, `exSubIslandTheta`,
   `exFilterDelta`, domains, initial states/topographies, strict positivity $0 < w_0 - B$,
   `PosDef` and directional `IsRealDiagonalizable` certificates, and non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2104_11268.jacobiPDFReal_eq_betafamily`,
  `Papers.arxiv_2104_11268.jacobiPDFReal_neg`,
  `Papers.arxiv_2104_11268.integral_id_jacobiMeasure`,
  `Papers.arxiv_2104_11268.mem_tensorIndexFinset_four_iff`,
  `Papers.arxiv_2104_11268.card_tensorIndexFinset_four`.
- `Papers.arxiv_2104_11268.stochL2Norm`,
  `Papers.arxiv_2104_11268.stochL2Norm_eq_toReal_eLpNorm`,
  `Papers.arxiv_2104_11268.stochL2Norm_add_le`, `Papers.arxiv_2104_11268.memLp_pceEval`,
  `Papers.arxiv_2104_11268.stochL2Norm_pceEval_eq_norm_toLp`.
- `Papers.arxiv_2104_11268.sgMixedNorm`, `Papers.arxiv_2104_11268.sgMixedErrorNorm`,
  `Papers.arxiv_2104_11268.sgMixedNorm_add_le`,
  `Papers.arxiv_2104_11268.sgMixedErrorNorm_triangle`,
  `Papers.arxiv_2104_11268.sgMixedNorm_pceEval`,
  `Papers.arxiv_2104_11268.sgMixedErrorNorm_pceEval`,
  `Papers.arxiv_2104_11268.sgMixedNorm_legendre_two_const_witness`.
- `Papers.arxiv_2104_11268.scPceCoeff`, `Papers.arxiv_2104_11268.scPceEval`,
  `Papers.arxiv_2104_11268.scPceCoeff_pceEval_eq`,
  `Papers.arxiv_2104_11268.scPceEval_pceEval_eq`,
  `Papers.arxiv_2104_11268.scPceEval_affine_eq`,
  `Papers.arxiv_2104_11268.scPceEval_pceEval_ex2_collocation`.
- `Papers.arxiv_2104_11268.exGravConst`, `Papers.arxiv_2104_11268.exMinmodTheta`,
  `Papers.arxiv_2104_11268.exSubIslandTheta`, `Papers.arxiv_2104_11268.exFilterDelta`,
  `Papers.arxiv_2104_11268.exRectDomain`, `Papers.arxiv_2104_11268.exSubIslandDomain`,
  `Papers.arxiv_2104_11268.ex1InitSurface`–`Papers.arxiv_2104_11268.ex5Bottom`,
  `Papers.arxiv_2104_11268.ex1_init_height_pos`–`Papers.arxiv_2104_11268.ex5_init_height_pos`,
  `Papers.arxiv_2104_11268.posDef_pceMulMatrix_ex1`–
  `Papers.arxiv_2104_11268.posDef_pceMulMatrix_ex5`,
  `Papers.arxiv_2104_11268.isRealDiagonalizable_directional_jac_ex1`–
  `Papers.arxiv_2104_11268.isRealDiagonalizable_directional_jac_ex5`,
  `Papers.arxiv_2104_11268.ex1_scPceCoeff_hyperbolic_witness`,
  `Papers.arxiv_2104_11268.ex2_scPceCoeff_hyperbolic_witness`,
  `Papers.arxiv_2104_11268.ex3_tensor_hyperbolic_witness`,
  `Papers.arxiv_2104_11268.ex4_tensor_hyperbolic_witness`,
  `Papers.arxiv_2104_11268.ex5_tensor_hyperbolic_witness`.

## Source correspondence

- `Dai_Epshteyn_Narayan_2D.tex` (Section 5, lines 650–858):
  `\label{eq:betafamily}`,
  `\label{eq:initex1-1uq-conv}`–`\label{eq:bottomex1-3-ten-uq}`, Example 2 SC operator (line 733).

## Formalization Notes

None.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Polynomial
open scoped BigOperators

namespace Papers.arxiv_2104_11268

noncomputable section BetaFamilyAndTensorIndex

/-- Exact shifted Beta density `\eqref{eq:betafamily}` on `(-1, 1)`. -/
theorem jacobiPDFReal_eq_betafamily {α β ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    jacobiPDFReal α β ξ =
      (2 ^ (α + β + 1) * ProbabilityTheory.beta (β + 1) (α + 1))⁻¹ *
        (1 - ξ) ^ α * (1 + ξ) ^ β := by
  rw [jacobiPDFReal_of_mem hξ, jacobiDensityConst_def]
  ring

/-- Reflection symmetry of the shifted Beta density:
$\rho^{(\alpha, \beta)}(-\xi) = \rho^{(\beta, \alpha)}(\xi)$. -/
theorem jacobiPDFReal_neg (α β ξ : ℝ) : jacobiPDFReal α β (-ξ) = jacobiPDFReal β α ξ := by
  have hmem : (-ξ ∈ Set.Ioo (-1 : ℝ) 1) ↔ (ξ ∈ Set.Ioo (-1 : ℝ) 1) := by
    simp only [Set.mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hconst : jacobiDensityConst α β = jacobiDensityConst β α := by
    rw [jacobiDensityConst_def, jacobiDensityConst_def, ProbabilityTheory.beta,
      ProbabilityTheory.beta]
    ring_nf
  simp only [jacobiPDFReal_def, hmem]
  split_ifs
  · rw [hconst]; ring_nf
  · rfl

/-- On `(-1, 1)`, the `(0, 0)` shifted Beta density is the uniform density `1 / 2`. -/
theorem jacobiPDFReal_zero_zero {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    jacobiPDFReal 0 0 ξ = 1 / 2 := by
  rw [jacobiPDFReal_of_mem hξ, Real.rpow_zero, Real.rpow_zero, jacobiDensityConst_zero_zero]
  norm_num

/-- Expectation of the coordinate $\xi$ under `jacobiMeasure α β` equals
$(\beta - \alpha) / (\alpha + \beta + 2)$. -/
theorem integral_id_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    ∫ ξ, ξ ∂jacobiMeasure α β = (β - α) / (α + β + 2) := by
  have hprob := isProbabilityMeasure_jacobiMeasure hα hβ
  have hint_id : Integrable (fun ξ : ℝ ↦ ξ) (jacobiMeasure α β) :=
    integrable_of_continuousOn_jacobiMeasure hα hβ continuous_id.continuousOn
  have horth := integral_orthoJacobiPoly_mul_jacobiMeasure hα hβ 1 0
  simp only [Nat.one_ne_zero, ↓reduceIte, orthoJacobiPoly_zero hα hβ, Polynomial.eval_one,
    mul_one] at horth
  let c := Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β 1)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr
    (div_pos (Polynomial.jacobiNormSq_pos hα hβ 0) (Polynomial.jacobiNormSq_pos hα hβ 1))
  have hev : (fun ξ ↦ (orthoJacobiPoly α β 1).eval ξ) =
      fun ξ ↦ (c * ((α + β + 2) / 2)) * ξ + c * ((α - β) / 2) := by
    ext ξ
    rw [orthoJacobiPoly_def, Polynomial.jacobiPoly_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [c]
    ring
  rw [hev, integral_add (hint_id.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    at horth
  have hden : α + β + 2 ≠ 0 := by linarith
  have hzero : ((α + β + 2) / 2) * (∫ ξ, ξ ∂jacobiMeasure α β) + (α - β) / 2 = 0 :=
    (mul_eq_zero.mp (by linarith : c * (((α + β + 2) / 2) *
      (∫ ξ, ξ ∂jacobiMeasure α β) + (α - β) / 2) = 0)).resolve_left hc_pos.ne'
  field_simp [hden]
  linarith

/-- Symmetric `U(-1, 1)` expectation `∫ ξ, ξ ∂jacobiMeasure 0 0 = 0`. -/
theorem integral_id_jacobiMeasure_zero_zero : ∫ ξ, ξ ∂jacobiMeasure 0 0 = 0 := by
  rw [integral_id_jacobiMeasure (by norm_num) (by norm_num)]; norm_num

/-- Skewed `(1, 3)` Beta expectation `∫ ξ, ξ ∂jacobiMeasure 1 3 = 1 / 3` (positive skew). -/
theorem integral_id_jacobiMeasure_one_three : ∫ ξ, ξ ∂jacobiMeasure 1 3 = 1 / 3 := by
  rw [integral_id_jacobiMeasure (by norm_num) (by norm_num)]; norm_num

/-- Skewed `(3, 1)` Beta expectation `∫ ξ, ξ ∂jacobiMeasure 3 1 = -(1 / 3)` (negative skew). -/
theorem integral_id_jacobiMeasure_three_one : ∫ ξ, ξ ∂jacobiMeasure 3 1 = -(1 / 3) := by
  rw [integral_id_jacobiMeasure (by norm_num) (by norm_num)]; norm_num

/-- First-coordinate expectation under `tensorBetaMeasure α₁ β₁ α₂ β₂`. -/
theorem integral_coord0_tensorBetaMeasure {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) :
    ∫ ζ, ζ 0 ∂tensorBetaMeasure α₁ β₁ α₂ β₂ = (β₁ - α₁) / (α₁ + β₁ + 2) := by
  have hprob := isProbabilityMeasure_jacobiMeasure hα₂ hβ₂
  have hprod := integral_tensorBetaMeasure_prod hα₁ hβ₁ hα₂ hβ₂ (fun x ↦ x) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one] at hprod
  rw [hprod, integral_id_jacobiMeasure hα₁ hβ₁]

/-- Second-coordinate expectation under `tensorBetaMeasure α₁ β₁ α₂ β₂`. -/
theorem integral_coord1_tensorBetaMeasure {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) :
    ∫ ζ, ζ 1 ∂tensorBetaMeasure α₁ β₁ α₂ β₂ = (β₂ - α₂) / (α₂ + β₂ + 2) := by
  have hprob := isProbabilityMeasure_jacobiMeasure hα₁ hβ₁
  have hprod := integral_tensorBetaMeasure_prod hα₁ hβ₁ hα₂ hβ₂ (fun _ ↦ (1 : ℝ)) (fun y ↦ y)
  simp only [one_mul, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
    ENNReal.toReal_one] at hprod
  rw [hprod, integral_id_jacobiMeasure hα₂ hβ₂]

/-- Membership characterization for the $4 \times 4$ tensor-product multi-index set
`\eqref{eq:index1}`: $\nu \in \Lambda \iff \nu_0 \le 3 \wedge \nu_1 \le 3$. -/
theorem mem_tensorIndexFinset_four_iff {ν : Fin 2 → ℕ} :
    ν ∈ tensorIndexFinset 4 4 ↔ ν 0 ≤ 3 ∧ ν 1 ≤ 3 := by
  rw [mem_tensorIndexFinset_iff]; omega

/-- Cardinality of the $4 \times 4$ tensor multi-index set `\eqref{eq:index1}` is `16`. -/
theorem card_tensorIndexFinset_four : (tensorIndexFinset 4 4).card = 16 := by
  rw [card_tensorIndexFinset]

/-- The zero multi-index belongs to `tensorIndexFinset 4 4`. -/
theorem zero_mem_tensorIndexFinset_four : (0 : Fin 2 → ℕ) ∈ tensorIndexFinset 4 4 :=
  zero_mem_tensorIndexFinset (by norm_num) (by norm_num)

end BetaFamilyAndTensorIndex

noncomputable section MixedErrorNorm

/-- Stochastic $L^2_\rho(\Omega_\xi)$ norm
$\|f\|_{L^2_\rho} = (\int f(\xi)^2\,\mathrm{d}\rho(\xi))^{1/2}$. -/
def stochL2Norm {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ ξ, f ξ ^ 2 ∂ρ)
theorem stochL2Norm_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → ℝ) :
    stochL2Norm ρ f = Real.sqrt (∫ ξ, f ξ ^ 2 ∂ρ) := rfl
theorem stochL2Norm_nonneg {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (f : Ω → ℝ) :
    0 ≤ stochL2Norm ρ f := Real.sqrt_nonneg _
@[simp, grind =] theorem stochL2Norm_zero {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) :
    stochL2Norm ρ (0 : Ω → ℝ) = 0 := by simp [stochL2Norm_def]
@[simp, grind =] theorem stochL2Norm_neg {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (f : Ω → ℝ) : stochL2Norm ρ (-f) = stochL2Norm ρ f := by simp [stochL2Norm_def]

/-- Absolute homogeneity of `stochL2Norm` for pointwise scalar multiplication. -/
theorem stochL2Norm_const_mul {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (c : ℝ) (f : Ω → ℝ) :
    stochL2Norm ρ (fun ξ ↦ c * f ξ) = |c| * stochL2Norm ρ f := by
  rw [stochL2Norm_def, stochL2Norm_def]
  have hfun : (fun ξ ↦ (c * f ξ) ^ 2) = fun ξ ↦ c ^ 2 * f ξ ^ 2 := funext fun ξ ↦ by ring
  rw [hfun, integral_const_mul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp, grind =] theorem stochL2Norm_smul {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (c : ℝ) (f : Ω → ℝ) :
    stochL2Norm ρ (c • f) = |c| * stochL2Norm ρ f := stochL2Norm_const_mul ρ c f

/-- Bridge between `stochL2Norm` and Mathlib's `MeasureTheory.eLpNorm f 2 ρ`. -/
theorem stochL2Norm_eq_toReal_eLpNorm {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 ρ) : stochL2Norm ρ f = (eLpNorm f 2 ρ).toReal := by
  rw [stochL2Norm_def, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  have hnn : 0 ≤ (∫ a, ‖f a‖ ^ (2 : ℝ) ∂ρ) ^ (2 : ℝ)⁻¹ :=
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _
  rw [ENNReal.toReal_ofReal hnn, Real.sqrt_eq_rpow]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun a ↦ ?_)
    change f a ^ 2 = ‖f a‖ ^ (2 : ℝ)
    rw [Real.norm_eq_abs, ← Real.rpow_natCast]; simp [sq_abs]
  · norm_num

/-- Minkowski triangle inequality for `stochL2Norm` under `MemLp _ 2 ρ`. -/
theorem stochL2Norm_add_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 ρ) (hg : MemLp g 2 ρ) :
    stochL2Norm ρ (f + g) ≤ stochL2Norm ρ f + stochL2Norm ρ g := by
  rw [stochL2Norm_eq_toReal_eLpNorm (hf.add hg), stochL2Norm_eq_toReal_eLpNorm hf,
    stochL2Norm_eq_toReal_eLpNorm hg,
    ← ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_lt_top.ne, hg.eLpNorm_lt_top.ne⟩)
    (eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2))

/-- Triangle inequality for `stochL2Norm` differences under `MemLp _ 2 ρ`. -/
theorem stochL2Norm_sub_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f g h : Ω → ℝ} (hfg : MemLp (f - g) 2 ρ) (hgh : MemLp (g - h) 2 ρ) :
    stochL2Norm ρ (f - h) ≤ stochL2Norm ρ (f - g) + stochL2Norm ρ (g - h) := by
  rw [show f - h = (f - g) + (g - h) from (sub_add_sub_cancel f g h).symm]
  exact stochL2Norm_add_le hfg hgh

/-- Every finite $K$-term PCE expansion belongs to $L^2_\rho(\Omega)$. -/
theorem memLp_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) : MemLp (pceEval φ v) 2 ρ := by
  refine (memLp_two_iff_integrable_sq (measurable_pceEval hφ v).aestronglyMeasurable).mpr ?_
  simpa only [sq] using integrable_pceEval_mul hφ v v

/-- Parseval identity in sum-of-squares form (line 695). -/
theorem stochL2Norm_pceEval_eq_sqrt_sum_sq {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    stochL2Norm ρ (pceEval φ v) = Real.sqrt (∑ k : Fin K, v k ^ 2) := by
  rw [stochL2Norm_def, integral_pceEval_sq hφ v]

/-- Parseval identity in Euclidean `PiLp 2` norm form (line 695):
$\|z_\Lambda\|_{L^2_\rho} = \|\widehat{z}\|_2$. -/
theorem stochL2Norm_pceEval_eq_norm_toLp {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {K : ℕ} {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (v : Fin K → ℝ) :
    stochL2Norm ρ (pceEval φ v) = ‖WithLp.toLp 2 v‖ := by
  rw [stochL2Norm_pceEval_eq_sqrt_sum_sq hφ v, PiLp.norm_eq_of_L2]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [Real.norm_eq_abs, sq_abs]

/-- Mixed physical-stochastic norm `\eqref{eq:err}` (line 691) on `S ⊆ ℝ × ℝ`. -/
def sgMixedNorm {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (h qx qy : ℝ × ℝ → Ω → ℝ) : ℝ :=
  ∫ p in S, (stochL2Norm ρ (h p) + stochL2Norm ρ (qx p) + stochL2Norm ρ (qy p))
theorem sgMixedNorm_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (h qx qy : ℝ × ℝ → Ω → ℝ) :
    sgMixedNorm ρ S h qx qy =
      ∫ p in S, (stochL2Norm ρ (h p) + stochL2Norm ρ (qx p) + stochL2Norm ρ (qy p)) := rfl

/-- Exact agreement with the $|\cdot|$ integrand formula on line 691 of the paper. -/
theorem sgMixedNorm_eq_integral_abs {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (S : Set (ℝ × ℝ)) (h qx qy : ℝ × ℝ → Ω → ℝ) :
    sgMixedNorm ρ S h qx qy =
      ∫ p in S, |stochL2Norm ρ (h p) + stochL2Norm ρ (qx p) + stochL2Norm ρ (qy p)| := by
  rw [sgMixedNorm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  exact (abs_of_nonneg (add_nonneg (add_nonneg (stochL2Norm_nonneg ρ (h p))
    (stochL2Norm_nonneg ρ (qx p))) (stochL2Norm_nonneg ρ (qy p)))).symm

/-- Nonnegativity of `sgMixedNorm`. -/
theorem sgMixedNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (h qx qy : ℝ × ℝ → Ω → ℝ) : 0 ≤ sgMixedNorm ρ S h qx qy := by
  rw [sgMixedNorm_def]
  exact integral_nonneg fun p ↦ add_nonneg (add_nonneg (stochL2Norm_nonneg ρ (h p))
    (stochL2Norm_nonneg ρ (qx p))) (stochL2Norm_nonneg ρ (qy p))

@[simp, grind =] theorem sgMixedNorm_zero {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (S : Set (ℝ × ℝ)) : sgMixedNorm ρ S (0 : ℝ × ℝ → Ω → ℝ) 0 0 = 0 := by simp [sgMixedNorm_def]

/-- Absolute homogeneity of `sgMixedNorm` under scalar multiplication. -/
theorem sgMixedNorm_smul {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (c : ℝ) (h qx qy : ℝ × ℝ → Ω → ℝ) :
    sgMixedNorm ρ S (c • h) (c • qx) (c • qy) = |c| * sgMixedNorm ρ S h qx qy := by
  rw [sgMixedNorm_def, sgMixedNorm_def]
  have hfun : (fun p ↦ stochL2Norm ρ ((c • h) p) + stochL2Norm ρ ((c • qx) p) +
        stochL2Norm ρ ((c • qy) p)) =
      fun p ↦ |c| * (stochL2Norm ρ (h p) + stochL2Norm ρ (qx p) + stochL2Norm ρ (qy p)) := by
    ext p; simp only [Pi.smul_apply, stochL2Norm_smul]; ring
  rw [hfun, integral_const_mul]

/-- Triangle inequality for `sgMixedNorm` under explicit `MemLp` and `IntegrableOn` hypotheses. -/
theorem sgMixedNorm_add_le {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {h₁ qx₁ qy₁ h₂ qx₂ qy₂ : ℝ × ℝ → Ω → ℝ}
    (hh₁ : ∀ p ∈ S, MemLp (h₁ p) 2 ρ) (hqx₁ : ∀ p ∈ S, MemLp (qx₁ p) 2 ρ)
    (hqy₁ : ∀ p ∈ S, MemLp (qy₁ p) 2 ρ) (hh₂ : ∀ p ∈ S, MemLp (h₂ p) 2 ρ)
    (hqx₂ : ∀ p ∈ S, MemLp (qx₂ p) 2 ρ) (hqy₂ : ∀ p ∈ S, MemLp (qy₂ p) 2 ρ)
    (hint₁ : IntegrableOn (fun p ↦ stochL2Norm ρ (h₁ p) + stochL2Norm ρ (qx₁ p) +
      stochL2Norm ρ (qy₁ p)) S)
    (hint₂ : IntegrableOn (fun p ↦ stochL2Norm ρ (h₂ p) + stochL2Norm ρ (qx₂ p) +
      stochL2Norm ρ (qy₂ p)) S)
    (hint₁₂ : IntegrableOn (fun p ↦ stochL2Norm ρ ((h₁ + h₂) p) +
      stochL2Norm ρ ((qx₁ + qx₂) p) + stochL2Norm ρ ((qy₁ + qy₂) p)) S) :
    sgMixedNorm ρ S (h₁ + h₂) (qx₁ + qx₂) (qy₁ + qy₂) ≤
      sgMixedNorm ρ S h₁ qx₁ qy₁ + sgMixedNorm ρ S h₂ qx₂ qy₂ := by
  rw [sgMixedNorm_def, sgMixedNorm_def, sgMixedNorm_def, ← integral_add hint₁ hint₂]
  refine setIntegral_mono_on hint₁₂ (hint₁.add hint₂) hS fun p hp ↦ ?_
  have h1 := stochL2Norm_add_le (hh₁ p hp) (hh₂ p hp)
  have h2 := stochL2Norm_add_le (hqx₁ p hp) (hqx₂ p hp)
  have h3 := stochL2Norm_add_le (hqy₁ p hp) (hqy₂ p hp)
  dsimp only [Pi.add_apply] at h1 h2 h3 ⊢; linarith

/-- Mixed $L^1(\Omega_{xy}; L^2_\rho(\Omega_\xi; \mathbb{R}^3))$ error norm `\eqref{eq:err}`
between `(hd, qxd, qyd)` and `(href, qxref, qyref)`. -/
def sgMixedErrorNorm {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (hd qxd qyd href qxref qyref : ℝ × ℝ → Ω → ℝ) : ℝ :=
  sgMixedNorm ρ S (hd - href) (qxd - qxref) (qyd - qyref)
theorem sgMixedErrorNorm_def {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (hd qxd qyd href qxref qyref : ℝ × ℝ → Ω → ℝ) :
    sgMixedErrorNorm ρ S hd qxd qyd href qxref qyref =
      sgMixedNorm ρ S (hd - href) (qxd - qxref) (qyd - qyref) := rfl
theorem sgMixedErrorNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (hd qxd qyd href qxref qyref : ℝ × ℝ → Ω → ℝ) :
    0 ≤ sgMixedErrorNorm ρ S hd qxd qyd href qxref qyref := sgMixedNorm_nonneg ρ S _ _ _
@[simp, grind =] theorem sgMixedErrorNorm_self {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    (S : Set (ℝ × ℝ)) (h qx qy : ℝ × ℝ → Ω → ℝ) :
    sgMixedErrorNorm ρ S h qx qy h qx qy = 0 := by
  rw [sgMixedErrorNorm_def, sub_self, sub_self, sub_self, sgMixedNorm_zero]

/-- Symmetry of `sgMixedErrorNorm`. -/
theorem sgMixedErrorNorm_symm {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (hd qxd qyd href qxref qyref : ℝ × ℝ → Ω → ℝ) :
    sgMixedErrorNorm ρ S hd qxd qyd href qxref qyref =
      sgMixedErrorNorm ρ S href qxref qyref hd qxd qyd := by
  rw [sgMixedErrorNorm_def, sgMixedErrorNorm_def, sgMixedNorm_def, sgMixedNorm_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  have hn : ∀ a b : ℝ × ℝ → Ω → ℝ, stochL2Norm ρ ((a - b) p) = stochL2Norm ρ ((b - a) p) := by
    intro a b; rw [← stochL2Norm_neg ρ ((b - a) p)]; congr 1; ext ξ; simp [Pi.sub_apply]
  dsimp only
  rw [hn hd href, hn qxd qxref, hn qyd qyref]

/-- Absolute homogeneity of `sgMixedErrorNorm` under uniform scaling of both states. -/
theorem sgMixedErrorNorm_smul {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) (S : Set (ℝ × ℝ))
    (c : ℝ) (hd qxd qyd href qxref qyref : ℝ × ℝ → Ω → ℝ) :
    sgMixedErrorNorm ρ S (c • hd) (c • qxd) (c • qyd) (c • href) (c • qxref) (c • qyref) =
      |c| * sgMixedErrorNorm ρ S hd qxd qyd href qxref qyref := by
  rw [sgMixedErrorNorm_def, ← smul_sub, ← smul_sub, ← smul_sub, sgMixedNorm_smul,
    sgMixedErrorNorm_def]

/-- Triangle inequality for `sgMixedErrorNorm` under explicit `MemLp` and `IntegrableOn`
hypotheses on `S`. -/
theorem sgMixedErrorNorm_triangle {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {h₁ qx₁ qy₁ h₂ qx₂ qy₂ h₃ qx₃ qy₃ : ℝ × ℝ → Ω → ℝ}
    (hh₁ : ∀ p ∈ S, MemLp (h₁ p) 2 ρ) (hqx₁ : ∀ p ∈ S, MemLp (qx₁ p) 2 ρ)
    (hqy₁ : ∀ p ∈ S, MemLp (qy₁ p) 2 ρ) (hh₂ : ∀ p ∈ S, MemLp (h₂ p) 2 ρ)
    (hqx₂ : ∀ p ∈ S, MemLp (qx₂ p) 2 ρ) (hqy₂ : ∀ p ∈ S, MemLp (qy₂ p) 2 ρ)
    (hh₃ : ∀ p ∈ S, MemLp (h₃ p) 2 ρ) (hqx₃ : ∀ p ∈ S, MemLp (qx₃ p) 2 ρ)
    (hqy₃ : ∀ p ∈ S, MemLp (qy₃ p) 2 ρ)
    (hint₁₂ : IntegrableOn (fun p ↦ stochL2Norm ρ ((h₁ - h₂) p) +
      stochL2Norm ρ ((qx₁ - qx₂) p) + stochL2Norm ρ ((qy₁ - qy₂) p)) S)
    (hint₂₃ : IntegrableOn (fun p ↦ stochL2Norm ρ ((h₂ - h₃) p) +
      stochL2Norm ρ ((qx₂ - qx₃) p) + stochL2Norm ρ ((qy₂ - qy₃) p)) S)
    (hint₁₃ : IntegrableOn (fun p ↦ stochL2Norm ρ ((h₁ - h₃) p) +
      stochL2Norm ρ ((qx₁ - qx₃) p) + stochL2Norm ρ ((qy₁ - qy₃) p)) S) :
    sgMixedErrorNorm ρ S h₁ qx₁ qy₁ h₃ qx₃ qy₃ ≤
      sgMixedErrorNorm ρ S h₁ qx₁ qy₁ h₂ qx₂ qy₂ +
        sgMixedErrorNorm ρ S h₂ qx₂ qy₂ h₃ qx₃ qy₃ := by
  rw [sgMixedErrorNorm_def, sgMixedErrorNorm_def, sgMixedErrorNorm_def,
    show h₁ - h₃ = (h₁ - h₂) + (h₂ - h₃) from (sub_add_sub_cancel h₁ h₂ h₃).symm,
    show qx₁ - qx₃ = (qx₁ - qx₂) + (qx₂ - qx₃) from (sub_add_sub_cancel qx₁ qx₂ qx₃).symm,
    show qy₁ - qy₃ = (qy₁ - qy₂) + (qy₂ - qy₃) from (sub_add_sub_cancel qy₁ qy₂ qy₃).symm]
  exact sgMixedNorm_add_le hS (fun p hp ↦ (hh₁ p hp).sub (hh₂ p hp))
    (fun p hp ↦ (hqx₁ p hp).sub (hqx₂ p hp)) (fun p hp ↦ (hqy₁ p hp).sub (hqy₂ p hp))
    (fun p hp ↦ (hh₂ p hp).sub (hh₃ p hp)) (fun p hp ↦ (hqx₂ p hp).sub (hqx₃ p hp))
    (fun p hp ↦ (hqy₂ p hp).sub (hqy₃ p hp)) hint₁₂ hint₂₃ (by
      simpa only [sub_add_sub_cancel] using hint₁₃)

/-- Full Parseval reduction of `sgMixedNorm` for a $K$-term PCE coefficient field `U`. -/
theorem sgMixedNorm_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (S : Set (ℝ × ℝ))
    (U : ℝ × ℝ → Fin 3 × Fin K → ℝ) :
    sgMixedNorm ρ S (fun p ↦ pceEval φ (stateHeight (U p)))
        (fun p ↦ pceEval φ (stateQx (U p))) (fun p ↦ pceEval φ (stateQy (U p))) =
      ∫ p in S, (‖WithLp.toLp 2 (stateHeight (U p))‖ +
        ‖WithLp.toLp 2 (stateQx (U p))‖ + ‖WithLp.toLp 2 (stateQy (U p))‖) := by
  rw [sgMixedNorm_def]
  simp_rw [stochL2Norm_pceEval_eq_norm_toLp hφ]

/-- Full Parseval reduction of `sgMixedErrorNorm` between two $K$-term PCE coefficient fields
`Ud` and `Uref` in terms of Euclidean `WithLp.toLp 2` norms of coefficient differences
(`\eqref{eq:err}`, line 695). -/
theorem sgMixedErrorNorm_pceEval {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {K : ℕ}
    {φ : Fin K → Ω → ℝ} (hφ : IsPceBasis ρ φ) (S : Set (ℝ × ℝ))
    (Ud Uref : ℝ × ℝ → Fin 3 × Fin K → ℝ) :
    sgMixedErrorNorm ρ S (fun p ↦ pceEval φ (stateHeight (Ud p)))
        (fun p ↦ pceEval φ (stateQx (Ud p))) (fun p ↦ pceEval φ (stateQy (Ud p)))
        (fun p ↦ pceEval φ (stateHeight (Uref p))) (fun p ↦ pceEval φ (stateQx (Uref p)))
        (fun p ↦ pceEval φ (stateQy (Uref p))) =
      ∫ p in S, (‖WithLp.toLp 2 (stateHeight (Ud p - Uref p))‖ +
        ‖WithLp.toLp 2 (stateQx (Ud p - Uref p))‖ +
        ‖WithLp.toLp 2 (stateQy (Ud p - Uref p))‖) := by
  rw [sgMixedErrorNorm_def]
  have hdiff : ∀ (proj : (Fin 3 × Fin K → ℝ) → Fin K → ℝ)
      (hlin : ∀ u v, proj (u - v) = proj u - proj v),
      (fun p ↦ pceEval φ (proj (Ud p))) - (fun p ↦ pceEval φ (proj (Uref p))) =
        fun p ↦ pceEval φ (proj (Ud p - Uref p)) := by
    intro proj hlin
    ext p ξ
    rw [Pi.sub_apply, Pi.sub_apply, hlin (Ud p) (Uref p), pceEval_def, pceEval_def, pceEval_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.sub_apply, sub_mul]
  rw [hdiff stateHeight stateHeight_sub, hdiff stateQx stateQx_sub, hdiff stateQy stateQy_sub]
  exact sgMixedNorm_pceEval hφ S (fun p ↦ Ud p - Uref p)

/-- Concrete non-vacuity witness: `sgMixedNorm` on `[0, 2] × [0, 1]` for a spatially constant
$K = 2$ Legendre PCE state equals `2 * (‖h‖₂ + ‖qx‖₂ + ‖qy‖₂)`. -/
theorem sgMixedNorm_legendre_two_const_witness (h qx qy : Fin 2 → ℝ) :
    let φ : Fin 2 → (Fin 1 → ℝ) → ℝ := fun k ζ ↦ (univariateJacobiBasis 0 0 2 k).eval ζ
    sgMixedNorm (jacobiMeasureOne 0 0) (Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1)
      (fun _ ↦ pceEval φ h) (fun _ ↦ pceEval φ qx) (fun _ ↦ pceEval φ qy) =
      2 * (‖WithLp.toLp 2 h‖ + ‖WithLp.toLp 2 qx‖ + ‖WithLp.toLp 2 qy‖) := by
  intro φ
  have hbasis : IsPceBasis (jacobiMeasureOne 0 0) φ :=
    (isPcePolyBasis_univariateJacobi (α := 0) (β := 0) (by norm_num) (by norm_num)
      (K := 2) (by norm_num)).eval_isPceBasis
  rw [sgMixedNorm_def]
  simp_rw [stochL2Norm_pceEval_eq_norm_toLp hbasis]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  norm_num

end MixedErrorNorm

noncomputable section StochasticCollocation

/-- $M$-point Gauss–Jacobi stochastic collocation (SC) PCE coefficients (Example 2, line 733). -/
def scPceCoeff (α β : ℝ) (K M : ℕ) (f : (Fin 1 → ℝ) → ℝ) (k : Fin K) : ℝ :=
  ∑ m : Fin M, f (gaussJacobiProbNode α β M m) *
    (univariateJacobiBasis α β K k).eval (gaussJacobiProbNode α β M m) *
    gaussJacobiProbWeight α β M m
theorem scPceCoeff_def (α β : ℝ) (K M : ℕ) (f : (Fin 1 → ℝ) → ℝ) (k : Fin K) :
    scPceCoeff α β K M f k = ∑ m : Fin M, f (gaussJacobiProbNode α β M m) *
      (univariateJacobiBasis α β K k).eval (gaussJacobiProbNode α β M m) *
      gaussJacobiProbWeight α β M m := rfl
theorem scPceCoeff_add (α β : ℝ) (K M : ℕ) (f g : (Fin 1 → ℝ) → ℝ) :
    scPceCoeff α β K M (f + g) = scPceCoeff α β K M f + scPceCoeff α β K M g := by
  ext k; simp only [scPceCoeff_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]
theorem scPceCoeff_smul (α β : ℝ) (K M : ℕ) (c : ℝ) (f : (Fin 1 → ℝ) → ℝ) :
    scPceCoeff α β K M (c • f) = c • scPceCoeff α β K M f := by
  ext k; simp only [scPceCoeff_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- $K$-term stochastic collocation PCE evaluation (Example 2, line 733). -/
def scPceEval (α β : ℝ) (K M : ℕ) (f : (Fin 1 → ℝ) → ℝ) (ζ : Fin 1 → ℝ) : ℝ :=
  pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) (scPceCoeff α β K M f) ζ
theorem scPceEval_def (α β : ℝ) (K M : ℕ) (f : (Fin 1 → ℝ) → ℝ) (ζ : Fin 1 → ℝ) :
    scPceEval α β K M f ζ =
      pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) (scPceCoeff α β K M f) ζ := rfl

/-- Exact coefficient recovery of `scPceCoeff` on $P_\Lambda$ whenever $2(K - 1) < 2M$. -/
theorem scPceCoeff_pceEval_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K M : ℕ} (hK : 0 < K)
    (hM : 2 * (K - 1) < 2 * M) (v : Fin K → ℝ) :
    scPceCoeff α β K M (pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) v) = v := by
  have hpoly := isPcePolyBasis_univariateJacobi hα hβ hK
  ext l; rw [scPceCoeff_def]
  have hsum : ∑ m : Fin M,
      pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) v (gaussJacobiProbNode α β M m) *
        (univariateJacobiBasis α β K l).eval (gaussJacobiProbNode α β M m) *
        gaussJacobiProbWeight α β M m =
      ∑ k : Fin K, v k * ∑ m : Fin M,
        (univariateJacobiBasis α β K k * univariateJacobiBasis α β K l).eval
          (gaussJacobiProbNode α β M m) * gaussJacobiProbWeight α β M m := by
    simp_rw [pceEval_def, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [MvPolynomial.eval_mul]; ring
  rw [hsum]
  have hquad : ∀ k : Fin K, ∑ m : Fin M,
      (univariateJacobiBasis α β K k * univariateJacobiBasis α β K l).eval
        (gaussJacobiProbNode α β M m) * gaussJacobiProbWeight α β M m =
      if k = l then 1 else 0 := by
    intro k
    let q : Fin 2 → MvPolynomial (Fin 1) ℝ :=
      ![univariateJacobiBasis α β K k, univariateJacobiBasis α β K l]
    have hq_mem : (univariateJacobiBasis α β K k * univariateJacobiBasis α β K l) ∈
        pcePowerSubspace (univariateIndexFinset K) 2 := by
      rw [show univariateJacobiBasis α β K k * univariateJacobiBasis α β K l = ∏ j : Fin 2, q j
        from by simp [q, Fin.prod_univ_two]]
      refine prod_mem_pcePowerSubspace fun j ↦ ?_
      fin_cases j <;> exact univariateJacobiBasis_mem_pceSubspace α β K _
    rw [← integral_jacobiMeasureOne_eval_eq_sum_gaussJacobi hα hβ hK hM hq_mem]
    simp only [MvPolynomial.eval_mul]
    exact hpoly.eval_isPceBasis.integral_mul k l
  simp only [hquad, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact functional recovery of `scPceEval` on $P_\Lambda$ whenever $2(K - 1) < 2M$. -/
theorem scPceEval_pceEval_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K M : ℕ} (hK : 0 < K)
    (hM : 2 * (K - 1) < 2 * M) (v : Fin K → ℝ) :
    scPceEval α β K M (pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) v) =
      pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) v := by
  ext ζ; rw [scPceEval_def, scPceCoeff_pceEval_eq hα hβ hK hM v]

/-- Any affine function $\zeta \mapsto c_0 + c_1 \zeta_0$ has an exact $K$-term Jacobi PCE
representation when $K \ge 2$. -/
theorem exists_pceCoeff_affine {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K : ℕ} (hK : 2 ≤ K)
    (c₀ c₁ : ℝ) :
    ∃ v : Fin K → ℝ, ∀ ζ : Fin 1 → ℝ,
      c₀ + c₁ * ζ 0 = pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) v ζ := by
  let c := Real.sqrt (Polynomial.jacobiNormSq α β 0 / Polynomial.jacobiNormSq α β 1)
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr
    (div_pos (Polynomial.jacobiNormSq_pos hα hβ 0) (Polynomial.jacobiNormSq_pos hα hβ 1))).ne'
  have hden : (α + β + 2) / 2 ≠ 0 := by linarith
  let a₁ : ℝ := c₁ / (c * ((α + β + 2) / 2))
  let a₀ : ℝ := c₀ - a₁ * (c * ((α - β) / 2))
  let k0 : Fin K := ⟨0, by omega⟩; let k1 : Fin K := ⟨1, by omega⟩
  refine ⟨fun k ↦ if k = k0 then a₀ else if k = k1 then a₁ else 0, fun ζ ↦ ?_⟩
  have hne : k1 ≠ k0 := by simp [k0, k1, Fin.ext_iff]
  rw [pceEval_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k1⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase k0).erase k1,
      (if x = k0 then a₀ else if x = k1 then a₁ else 0) *
        (univariateJacobiBasis α β K x).eval ζ = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp [(Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  rw [hrest, add_zero]; simp only [↓reduceIte, hne]
  rw [eval_univariateJacobiBasis, eval_univariateJacobiBasis]
  simp only [k0, k1, orthoJacobiPoly_zero hα hβ, Polynomial.eval_one, mul_one]
  rw [orthoJacobiPoly_def, Polynomial.jacobiPoly_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  change c₀ + c₁ * ζ 0 = a₀ + a₁ * (c * (((α + β + 2) / 2) * ζ 0 + (α - β) / 2))
  have hmul : a₁ * (c * ((α + β + 2) / 2)) = c₁ :=
    div_mul_cancel₀ c₁ (mul_ne_zero hc_ne hden)
  calc c₀ + c₁ * ζ 0 = c₀ + (a₁ * (c * ((α + β + 2) / 2))) * ζ 0 := by rw [hmul]
    _ = a₀ + a₁ * (c * (((α + β + 2) / 2) * ζ 0 + (α - β) / 2)) := by dsimp only [a₀]; ring

/-- Exact recovery of `scPceEval` on any affine function $\zeta \mapsto c_0 + c_1 \zeta_0$ when
$2 \le K \le M$. -/
theorem scPceEval_affine_eq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K M : ℕ}
    (hK : 2 ≤ K) (hM : K ≤ M) (c₀ c₁ : ℝ) :
    scPceEval α β K M (fun ζ ↦ c₀ + c₁ * ζ 0) = fun ζ ↦ c₀ + c₁ * ζ 0 := by
  obtain ⟨v, hv⟩ := exists_pceCoeff_affine hα hβ hK c₀ c₁
  rw [show (fun ζ : Fin 1 → ℝ ↦ c₀ + c₁ * ζ 0) =
    pceEval (fun k x ↦ (univariateJacobiBasis α β K k).eval x) v from funext hv]
  exact scPceEval_pceEval_eq hα hβ (by omega) (by omega) v

/-- Example 2 stochastic collocation recovery specialization (line 733): `(α, β) = (1, 3)`,
$K = 8$, and $M = 100$ collocation points. -/
theorem scPceEval_pceEval_ex2_collocation (v : Fin 8 → ℝ) :
    scPceEval 1 3 8 100 (pceEval (fun k x ↦ (univariateJacobiBasis 1 3 8 k).eval x) v) =
      pceEval (fun k x ↦ (univariateJacobiBasis 1 3 8 k).eval x) v :=
  scPceEval_pceEval_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) v

end StochasticCollocation

noncomputable section BenchmarkExamples

/-- Gravitational constant $g = 1$ used throughout Section 5 (line 665). -/
def exGravConst : ℝ := 1
theorem exGravConst_def : exGravConst = 1 := rfl
theorem exGravConst_pos : 0 < exGravConst := by rw [exGravConst_def]; norm_num

/-- Generalized minmod parameter $\theta = 1.3$ used in Examples 1–3 and 5 (line 665). -/
def exMinmodTheta : ℝ := 1.3
theorem exMinmodTheta_def : exMinmodTheta = 1.3 := rfl
theorem exMinmodTheta_mem_Icc : exMinmodTheta ∈ Set.Icc (1 : ℝ) 2 := by
  rw [exMinmodTheta_def]; constructor <;> norm_num

/-- Generalized minmod parameter $\theta = 1.0$ used in Example 4 (line 665). -/
def exSubIslandTheta : ℝ := 1
theorem exSubIslandTheta_def : exSubIslandTheta = 1 := rfl
theorem exSubIslandTheta_mem_Icc : exSubIslandTheta ∈ Set.Icc (1 : ℝ) 2 := by
  rw [exSubIslandTheta_def]; constructor <;> norm_num

/-- Hyperbolicity filtering tolerance $\delta = 10^{-10}$ (line 665). -/
def exFilterDelta : ℝ := 1e-10
theorem exFilterDelta_def : exFilterDelta = 1e-10 := rfl
theorem exFilterDelta_pos : 0 < exFilterDelta := by rw [exFilterDelta_def]; norm_num

/-- Rectangular physical domain $[0, 2] \times [0, 1]$ used in Examples 1, 2, 3, and 5. -/
def exRectDomain : Set (ℝ × ℝ) := Set.Icc 0 2 ×ˢ Set.Icc 0 1
theorem exRectDomain_def : exRectDomain = Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1 := rfl
theorem measurableSet_exRectDomain : MeasurableSet exRectDomain :=
  measurableSet_Icc.prod measurableSet_Icc

/-- Rectangular physical domain $[-0.5, 0.5] \times [-0.5, 0.5]$ used in Example 4. -/
def exSubIslandDomain : Set (ℝ × ℝ) := Set.Icc (-0.5) 0.5 ×ˢ Set.Icc (-0.5) 0.5
theorem exSubIslandDomain_def :
    exSubIslandDomain = Set.Icc (-0.5 : ℝ) 0.5 ×ˢ Set.Icc (-0.5 : ℝ) 0.5 := rfl
theorem measurableSet_exSubIslandDomain : MeasurableSet exSubIslandDomain :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma tensorGaussJacobiNode_mem_Ioo {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : -1 < α₁) (hβ₁ : -1 < β₁)
    (hα₂ : -1 < α₂) (hβ₂ : -1 < β₂) (M₁ M₂ : ℕ) (m : Fin (M₁ * M₂)) :
    ∀ i : Fin 2, (tensorGaussJacobiNode α₁ β₁ α₂ β₂ M₁ M₂ m) i ∈ Set.Ioo (-1 : ℝ) 1 := by
  intro i
  rcases i with ⟨i, hi⟩
  interval_cases i
  · rw [show (⟨0, hi⟩ : Fin 2) = 0 from rfl, tensorGaussJacobiNode_zero]
    exact Polynomial.jacobiZero_mem_Ioo hα₁ hβ₁ M₁ _
  · rw [show (⟨1, hi⟩ : Fin 2) = 1 from rfl, tensorGaussJacobiNode_one]
    exact Polynomial.jacobiZero_mem_Ioo hα₂ hβ₂ M₂ _

private lemma posDef_univariate_of_nodal {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) {K M : ℕ}
    (hK : 0 < K) (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ))
    (g : ℝ → ℝ) (hg : ∀ {ξ}, ξ ∈ Set.Ioo (-1 : ℝ) 1 → 0 < g ξ) (h : Fin K → ℝ)
    (hmatch : ∀ m : Fin M,
      pceEval (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) h
        (gaussJacobiProbNode α β M m) = g (Polynomial.jacobiZero α β M m)) :
    (pceMulMatrix (jacobiMeasureOne α β)
      (fun k ζ ↦ (univariateJacobiBasis α β K k).eval ζ) h).PosDef := by
  refine posDef_pceMulMatrix_of_gaussJacobi hα hβ hK hM h fun m ↦ ?_
  have hm : ∑ k : Fin K, h k * (orthoJacobiPoly α β k.1).eval (Polynomial.jacobiZero α β M m) =
      g (Polynomial.jacobiZero α β M m) := by
    simpa only [pceEval_def, eval_univariateJacobiBasis, gaussJacobiProbNode_def] using hmatch m
  rw [hm]
  exact hg (Polynomial.jacobiZero_mem_Ioo hα hβ M m)

/-- Example 1 initial surface $w = 1$ (`\eqref{eq:initex1-1uq-conv}`). -/
def ex1InitSurface : ℝ → ℝ → ℝ := fun _ _ ↦ 1
theorem ex1InitSurface_def : ex1InitSurface = fun _ _ ↦ (1 : ℝ) := rfl
/-- Example 1 initial $x$-velocity $u = 0.3$ (`\eqref{eq:initex1-1uq-conv}`). -/
def ex1InitVelX : ℝ → ℝ → ℝ := fun _ _ ↦ 0.3
theorem ex1InitVelX_def : ex1InitVelX = fun _ _ ↦ (0.3 : ℝ) := rfl
/-- Example 1 initial $y$-velocity $v = 0$ (`\eqref{eq:initex1-1uq-conv}`). -/
def ex1InitVelY : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex1InitVelY_def : ex1InitVelY = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 1 bottom topography (`\eqref{eq:bottomex1-1uq-conv}`). -/
def ex1Bottom (x y ξ : ℝ) : ℝ :=
  0.5 * Real.exp (-25 * (x - 1) ^ 2 - 50 * (y - 0.5) ^ 2) + 0.1 * (ξ + 1)
theorem ex1Bottom_def (x y ξ : ℝ) : ex1Bottom x y ξ =
    0.5 * Real.exp (-25 * (x - 1) ^ 2 - 50 * (y - 0.5) ^ 2) + 0.1 * (ξ + 1) := rfl

/-- Strict initial water-height positivity for Example 1 for all $(x, y)$ and $\xi \in (-1, 1)$. -/
theorem ex1_init_height_pos (x y : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < ex1InitSurface x y - ex1Bottom x y ξ := by
  rw [ex1InitSurface_def, ex1Bottom_def]
  have hexp : Real.exp (-25 * (x - 1) ^ 2 - 50 * (y - 0.5) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 0.5)])
  have hξ_lt : ξ < 1 := hξ.2; linarith

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ for Example 1 (`U(-1, 1)`). -/
theorem posDef_pceMulMatrix_ex1 {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) (x y : ℝ) (h : Fin K → ℝ)
    (hmatch : ∀ m : Fin M, pceEval (fun k ζ ↦ (univariateJacobiBasis 0 0 K k).eval ζ) h
      (gaussJacobiProbNode 0 0 M m) =
      ex1InitSurface x y - ex1Bottom x y (Polynomial.jacobiZero 0 0 M m)) :
    (pceMulMatrix (jacobiMeasureOne 0 0)
      (fun k ζ ↦ (univariateJacobiBasis 0 0 K k).eval ζ) h).PosDef :=
  posDef_univariate_of_nodal (by norm_num) (by norm_num) hK hM
    (fun ξ ↦ ex1InitSurface x y - ex1Bottom x y ξ) (ex1_init_height_pos x y) h hmatch

/-- Directional hyperbolicity for Example 1 (`U(-1, 1)`) at `g = exGravConst`. -/
theorem isRealDiagonalizable_directional_jac_ex1 {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) (x y : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hmatch : ∀ m : Fin M, pceEval (fun k ζ ↦ (univariateJacobiBasis 0 0 K k).eval ζ)
      (stateHeight U) (gaussJacobiProbNode 0 0 M m) =
      ex1InitSurface x y - ex1Bottom x y (Polynomial.jacobiZero 0 0 M m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac (jacobiMeasureOne 0 0) (fun k ζ ↦ (univariateJacobiBasis 0 0 K k).eval ζ)
        exGravConst U +
      ny • sgFluxYJac (jacobiMeasureOne 0 0) (fun k ζ ↦ (univariateJacobiBasis 0 0 K k).eval ζ)
        exGravConst U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac exGravConst_pos
    (posDef_pceMulMatrix_ex1 hK hM x y (stateHeight U) hmatch) hn

/-- Example 2 initial surface (`\eqref{eq:initwb1-1uq-conv}`). -/
def ex2InitSurface (x _y : ℝ) : ℝ := if 0.05 < x ∧ x < 0.15 then 1.01 else 1
theorem ex2InitSurface_def (x y : ℝ) :
    ex2InitSurface x y = if 0.05 < x ∧ x < 0.15 then 1.01 else 1 := rfl
/-- Example 2 initial $x$-velocity $u = 0$ (`\eqref{eq:initwb1-1uq-conv}`). -/
def ex2InitVelX : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex2InitVelX_def : ex2InitVelX = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 2 initial $y$-velocity $v = 0$ (`\eqref{eq:initwb1-1uq-conv}`). -/
def ex2InitVelY : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex2InitVelY_def : ex2InitVelY = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 2 bottom topography (`\eqref{eq:bottomwb1-1uq-conv}`). -/
def ex2Bottom (x y ξ : ℝ) : ℝ :=
  0.8 * Real.exp (-5 * (x - 0.9) ^ 2 - 50 * (y - 0.5) ^ 2) + 0.1 * (ξ + 1)
theorem ex2Bottom_def (x y ξ : ℝ) : ex2Bottom x y ξ =
    0.8 * Real.exp (-5 * (x - 0.9) ^ 2 - 50 * (y - 0.5) ^ 2) + 0.1 * (ξ + 1) := rfl

/-- Strict initial water-height positivity for Example 2 for all $(x, y)$ and $\xi \in (-1, 1)$. -/
theorem ex2_init_height_pos (x y : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < ex2InitSurface x y - ex2Bottom x y ξ := by
  rw [ex2InitSurface_def, ex2Bottom_def]
  have hw : 1 ≤ if 0.05 < x ∧ x < 0.15 then (1.01 : ℝ) else 1 := by split_ifs <;> norm_num
  have hexp : Real.exp (-5 * (x - 0.9) ^ 2 - 50 * (y - 0.5) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 0.9), sq_nonneg (y - 0.5)])
  have hξ_lt : ξ < 1 := hξ.2; linarith

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ for Example 2 (`Beta(1, 3)`). -/
theorem posDef_pceMulMatrix_ex2 {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) (x y : ℝ) (h : Fin K → ℝ)
    (hmatch : ∀ m : Fin M, pceEval (fun k ζ ↦ (univariateJacobiBasis 1 3 K k).eval ζ) h
      (gaussJacobiProbNode 1 3 M m) =
      ex2InitSurface x y - ex2Bottom x y (Polynomial.jacobiZero 1 3 M m)) :
    (pceMulMatrix (jacobiMeasureOne 1 3)
      (fun k ζ ↦ (univariateJacobiBasis 1 3 K k).eval ζ) h).PosDef :=
  posDef_univariate_of_nodal (by norm_num) (by norm_num) hK hM
    (fun ξ ↦ ex2InitSurface x y - ex2Bottom x y ξ) (ex2_init_height_pos x y) h hmatch

/-- Directional hyperbolicity for Example 2 (`Beta(1, 3)`) at `g = exGravConst`. -/
theorem isRealDiagonalizable_directional_jac_ex2 {K M : ℕ} (hK : 0 < K)
    (hM : Int.ceil (3 * (K : ℝ) / 2) - 1 ≤ (M : ℤ)) (x y : ℝ) (U : Fin 3 × Fin K → ℝ)
    (hmatch : ∀ m : Fin M, pceEval (fun k ζ ↦ (univariateJacobiBasis 1 3 K k).eval ζ)
      (stateHeight U) (gaussJacobiProbNode 1 3 M m) =
      ex2InitSurface x y - ex2Bottom x y (Polynomial.jacobiZero 1 3 M m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac (jacobiMeasureOne 1 3) (fun k ζ ↦ (univariateJacobiBasis 1 3 K k).eval ζ)
        exGravConst U +
      ny • sgFluxYJac (jacobiMeasureOne 1 3) (fun k ζ ↦ (univariateJacobiBasis 1 3 K k).eval ζ)
        exGravConst U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac exGravConst_pos
    (posDef_pceMulMatrix_ex2 hK hM x y (stateHeight U) hmatch) hn

/-- Example 3 initial surface (`\eqref{eq:initwb1-2-ten-uq}`). -/
def ex3InitSurface (x _y : ℝ) : ℝ := if 0.05 < x ∧ x < 0.15 then 1.01 else 1
theorem ex3InitSurface_def (x y : ℝ) :
    ex3InitSurface x y = if 0.05 < x ∧ x < 0.15 then 1.01 else 1 := rfl
/-- Example 3 initial $x$-velocity $u = 0$ (`\eqref{eq:initwb1-2-ten-uq}`). -/
def ex3InitVelX : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex3InitVelX_def : ex3InitVelX = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 3 initial $y$-velocity $v = 0$ (`\eqref{eq:initwb1-2-ten-uq}`). -/
def ex3InitVelY : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex3InitVelY_def : ex3InitVelY = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 3 bottom topography (`\eqref{eq:bottomwb1-2-ten-uq}`). -/
def ex3Bottom (x y : ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  0.8 * Real.exp (-5 * (x - 0.9 + 0.1 * ξ 0) ^ 2 - 50 * (y - 0.5 + 0.1 * ξ 1) ^ 2)
theorem ex3Bottom_def (x y : ℝ) (ξ : Fin 2 → ℝ) : ex3Bottom x y ξ =
    0.8 * Real.exp (-5 * (x - 0.9 + 0.1 * ξ 0) ^ 2 - 50 * (y - 0.5 + 0.1 * ξ 1) ^ 2) := rfl

/-- Strict initial water-height positivity for Example 3 for all $(x, y)$ and $\xi \in \mathbb{R}^2$
(in fact $0.2 \le w_0 - B$). -/
theorem ex3_init_height_pos (x y : ℝ) (ξ : Fin 2 → ℝ) :
    0 < ex3InitSurface x y - ex3Bottom x y ξ := by
  rw [ex3InitSurface_def, ex3Bottom_def]
  have hw : 1 ≤ if 0.05 < x ∧ x < 0.15 then (1.01 : ℝ) else 1 := by split_ifs <;> norm_num
  have hexp : Real.exp (-5 * (x - 0.9 + 0.1 * ξ 0) ^ 2 - 50 * (y - 0.5 + 0.1 * ξ 1) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (by nlinarith [sq_nonneg (x - 0.9 + 0.1 * ξ 0), sq_nonneg (y - 0.5 + 0.1 * ξ 1)])
  linarith

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ for Example 3 (`Beta(1, 3) × U(-1, 1)`,
$4 \times 4$ tensor PCE, $25$ Gauss–Jacobi nodes). -/
theorem posDef_pceMulMatrix_ex3 (x y : ℝ) (h : Fin 16 → ℝ)
    (hdom : ∀ m : Fin 25,
      ex3InitSurface x y - ex3Bottom x y (tensorGaussJacobiNode 1 3 0 0 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h
          (tensorGaussJacobiNode 1 3 0 0 5 5 m)) :
    (pceMulMatrix (tensorBetaMeasure 1 3 0 0)
      (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_ex3_beta_uniform h fun m ↦ lt_of_lt_of_le (ex3_init_height_pos x y _) (hdom m)

/-- Directional hyperbolicity for Example 3 (`Beta(1, 3) × U(-1, 1)`, $K = 16$, $25$ nodes). -/
theorem isRealDiagonalizable_directional_jac_ex3 (x y : ℝ) (U : Fin 3 × Fin 16 → ℝ)
    (hdom : ∀ m : Fin 25,
      ex3InitSurface x y - ex3Bottom x y (tensorGaussJacobiNode 1 3 0 0 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ)
          (stateHeight U) (tensorGaussJacobiNode 1 3 0 0 5 5 m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac (tensorBetaMeasure 1 3 0 0)
        (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) exGravConst U +
      ny • sgFluxYJac (tensorBetaMeasure 1 3 0 0)
        (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ)
        exGravConst U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac exGravConst_pos
    (posDef_pceMulMatrix_ex3 x y (stateHeight U) hdom) hn

/-- Example 4 initial surface (`\eqref{eq:initwb3-4-tenuq}`). -/
def ex4InitSurface (x _y : ℝ) : ℝ := if -0.4 < x ∧ x < -0.3 then 1.0001 else 1
theorem ex4InitSurface_def (x y : ℝ) :
    ex4InitSurface x y = if -0.4 < x ∧ x < -0.3 then 1.0001 else 1 := rfl
/-- Example 4 initial $x$-velocity $u = 0$ (`\eqref{eq:initwb3-4-tenuq}`). -/
def ex4InitVelX : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex4InitVelX_def : ex4InitVelX = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 4 initial $y$-velocity $v = 0$ (`\eqref{eq:initwb3-4-tenuq}`). -/
def ex4InitVelY : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex4InitVelY_def : ex4InitVelY = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 4 uncertain radius (`\eqref{eq:bottomwb3-4-tenuq}`). -/
def ex4Radius (x y : ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (x ^ 2 + y ^ 2) + 0.0001 * (ξ 1 + 1)
theorem ex4Radius_def (x y : ℝ) (ξ : Fin 2 → ℝ) :
    ex4Radius x y ξ = Real.sqrt (x ^ 2 + y ^ 2) + 0.0001 * (ξ 1 + 1) := rfl
/-- Example 4 submerged flat-plateau bottom topography (`\eqref{eq:bottomwb3-4-tenuq}`). -/
def ex4Bottom (x y : ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  let r := ex4Radius x y ξ
  if r ≤ 0.1 then 0.9998 else if r ≤ 0.2 then 9.997 * (0.2 - r) + 0.0001 * (ξ 0 + 1) else 0.0001
theorem ex4Bottom_def (x y : ℝ) (ξ : Fin 2 → ℝ) : ex4Bottom x y ξ =
    let r := ex4Radius x y ξ
    if r ≤ 0.1 then 0.9998
    else if r ≤ 0.2 then 9.997 * (0.2 - r) + 0.0001 * (ξ 0 + 1) else 0.0001 := rfl

/-- Strict upper bound `ex4Bottom x y ξ < 0.9999` whenever $\xi^{(1)} \in (-1, 1)$. -/
theorem ex4Bottom_lt (x y : ℝ) {ξ : Fin 2 → ℝ} (hξ0 : ξ 0 ∈ Set.Ioo (-1 : ℝ) 1) :
    ex4Bottom x y ξ < 0.9999 := by
  rw [ex4Bottom_def]; dsimp only
  split_ifs with h1 h2
  · norm_num
  · have hr : 0.1 < ex4Radius x y ξ := lt_of_not_ge h1
    have hξ_lt : ξ 0 < 1 := hξ0.2; nlinarith
  · norm_num

/-- Strict initial water-height positivity for Example 4 for all $(x, y)$ and
$\xi \in (-1, 1)^2$ (with uniform margin $0.0001 < w_0 - B$). -/
theorem ex4_init_height_pos (x y : ℝ) {ξ : Fin 2 → ℝ}
    (hξ : ∀ i : Fin 2, ξ i ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < ex4InitSurface x y - ex4Bottom x y ξ := by
  rw [ex4InitSurface_def]
  have hw : 1 ≤ if -0.4 < x ∧ x < -0.3 then (1.0001 : ℝ) else 1 := by split_ifs <;> norm_num
  have hB : ex4Bottom x y ξ < 0.9999 := ex4Bottom_lt x y (hξ 0); linarith

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ for Example 4 (`U(-1, 1) × Beta(1, 3)`,
$4 \times 4$ tensor PCE, $25$ Gauss–Jacobi nodes). -/
theorem posDef_pceMulMatrix_ex4 (x y : ℝ) (h : Fin 16 → ℝ)
    (hdom : ∀ m : Fin 25,
      ex4InitSurface x y - ex4Bottom x y (tensorGaussJacobiNode 0 0 1 3 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) h
          (tensorGaussJacobiNode 0 0 1 3 5 5 m)) :
    (pceMulMatrix (tensorBetaMeasure 0 0 1 3)
      (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_ex4_uniform_beta h fun m ↦
    lt_of_lt_of_le (ex4_init_height_pos x y
      (tensorGaussJacobiNode_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        5 5 m)) (hdom m)

/-- Directional hyperbolicity for Example 4 (`U(-1, 1) × Beta(1, 3)`, $K = 16$, $25$ nodes). -/
theorem isRealDiagonalizable_directional_jac_ex4 (x y : ℝ) (U : Fin 3 × Fin 16 → ℝ)
    (hdom : ∀ m : Fin 25,
      ex4InitSurface x y - ex4Bottom x y (tensorGaussJacobiNode 0 0 1 3 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ)
          (stateHeight U) (tensorGaussJacobiNode 0 0 1 3 5 5 m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac (tensorBetaMeasure 0 0 1 3)
        (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) exGravConst U +
      ny • sgFluxYJac (tensorBetaMeasure 0 0 1 3)
        (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ)
        exGravConst U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac exGravConst_pos
    (posDef_pceMulMatrix_ex4 x y (stateHeight U) hdom) hn

/-- Example 5 initial surface $w = 1$ (`\eqref{eq:initex1-3-ten-uq}`). -/
def ex5InitSurface : ℝ → ℝ → ℝ := fun _ _ ↦ 1
theorem ex5InitSurface_def : ex5InitSurface = fun _ _ ↦ (1 : ℝ) := rfl
/-- Example 5 initial $x$-velocity $u = 0.3$ (`\eqref{eq:initex1-3-ten-uq}`). -/
def ex5InitVelX : ℝ → ℝ → ℝ := fun _ _ ↦ 0.3
theorem ex5InitVelX_def : ex5InitVelX = fun _ _ ↦ (0.3 : ℝ) := rfl
/-- Example 5 initial $y$-velocity $v = 0$ (`\eqref{eq:initex1-3-ten-uq}`). -/
def ex5InitVelY : ℝ → ℝ → ℝ := fun _ _ ↦ 0
theorem ex5InitVelY_def : ex5InitVelY = fun _ _ ↦ (0 : ℝ) := rfl
/-- Example 5 bottom topography (`\eqref{eq:bottomex1-3-ten-uq}`). -/
def ex5Bottom (x y : ℝ) (ξ : Fin 2 → ℝ) : ℝ :=
  0.5 * Real.exp (-12.5 * (ξ 0 + 1) * (x - 1) ^ 2 - 25 * (ξ 1 + 1) * (y - 0.5) ^ 2)
theorem ex5Bottom_def (x y : ℝ) (ξ : Fin 2 → ℝ) : ex5Bottom x y ξ =
    0.5 * Real.exp (-12.5 * (ξ 0 + 1) * (x - 1) ^ 2 - 25 * (ξ 1 + 1) * (y - 0.5) ^ 2) := rfl

/-- Strict initial water-height positivity for Example 5 for all $(x, y)$ and
$\xi \in (-1, 1)^2$ (with uniform margin $0.5 \le w_0 - B$). -/
theorem ex5_init_height_pos (x y : ℝ) {ξ : Fin 2 → ℝ}
    (hξ : ∀ i : Fin 2, ξ i ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < ex5InitSurface x y - ex5Bottom x y ξ := by
  rw [ex5InitSurface_def, ex5Bottom_def]
  have h0 : 0 ≤ ξ 0 + 1 := by linarith [(hξ 0).1]
  have h1 : 0 ≤ ξ 1 + 1 := by linarith [(hξ 1).1]
  have hexp :
      Real.exp (-12.5 * (ξ 0 + 1) * (x - 1) ^ 2 - 25 * (ξ 1 + 1) * (y - 0.5) ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (x - 1), sq_nonneg (y - 0.5)])
  linarith

/-- Positive definiteness of $\mathcal{P}(\widehat{h})$ for Example 5 (`Beta(3, 1) × U(-1, 1)`,
$4 \times 4$ tensor PCE, $25$ Gauss–Jacobi nodes). -/
theorem posDef_pceMulMatrix_ex5 (x y : ℝ) (h : Fin 16 → ℝ)
    (hdom : ∀ m : Fin 25,
      ex5InitSurface x y - ex5Bottom x y (tensorGaussJacobiNode 3 1 0 0 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h
          (tensorGaussJacobiNode 3 1 0 0 5 5 m)) :
    (pceMulMatrix (tensorBetaMeasure 3 1 0 0)
      (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef :=
  posDef_pceMulMatrix_ex5_beta_uniform h fun m ↦
    lt_of_lt_of_le (ex5_init_height_pos x y
      (tensorGaussJacobiNode_mem_Ioo (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        5 5 m)) (hdom m)

/-- Directional hyperbolicity for Example 5 (`Beta(3, 1) × U(-1, 1)`, $K = 16$, $25$ nodes). -/
theorem isRealDiagonalizable_directional_jac_ex5 (x y : ℝ) (U : Fin 3 × Fin 16 → ℝ)
    (hdom : ∀ m : Fin 25,
      ex5InitSurface x y - ex5Bottom x y (tensorGaussJacobiNode 3 1 0 0 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ)
          (stateHeight U) (tensorGaussJacobiNode 3 1 0 0 5 5 m))
    {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    (nx • sgFluxXJac (tensorBetaMeasure 3 1 0 0)
        (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) exGravConst U +
      ny • sgFluxYJac (tensorBetaMeasure 3 1 0 0)
        (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ)
        exGravConst U).IsRealDiagonalizable :=
  isRealDiagonalizable_directional_jac exGravConst_pos
    (posDef_pceMulMatrix_ex5 x y (stateHeight U) hdom) hn

/-- Non-vacuity witness on Example 1 ($K = 4$, $M = 5$): `scPceCoeff` reproduces $w_0 - B$ at
every Gauss–Legendre node and certifies `PosDef` and directional hyperbolicity on $\mathbb{R}^2$. -/
theorem ex1_scPceCoeff_hyperbolic_witness (x y : ℝ) {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    let h := scPceCoeff 0 0 4 5 (fun ζ ↦ ex1InitSurface x y - ex1Bottom x y (ζ 0))
    let qx := scPceCoeff 0 0 4 5
      (fun ζ ↦ ex1InitVelX x y * (ex1InitSurface x y - ex1Bottom x y (ζ 0)))
    let U := mkSgState h qx 0
    (pceMulMatrix (jacobiMeasureOne 0 0)
      (fun k ζ ↦ (univariateJacobiBasis 0 0 4 k).eval ζ) h).PosDef ∧
      (nx • sgFluxXJac (jacobiMeasureOne 0 0) (fun k ζ ↦ (univariateJacobiBasis 0 0 4 k).eval ζ)
          exGravConst U +
        ny • sgFluxYJac (jacobiMeasureOne 0 0) (fun k ζ ↦ (univariateJacobiBasis 0 0 4 k).eval ζ)
          exGravConst U).IsRealDiagonalizable := by
  intro h qx U
  have hfun : (fun ζ : Fin 1 → ℝ ↦ ex1InitSurface x y - ex1Bottom x y (ζ 0)) =
      fun ζ ↦ (1 - 0.5 * Real.exp (-25 * (x - 1) ^ 2 - 50 * (y - 0.5) ^ 2) - 0.1) +
        (-0.1) * ζ 0 := by ext ζ; rw [ex1InitSurface_def, ex1Bottom_def]; ring
  have hmatch : ∀ m : Fin 5,
      pceEval (fun k ζ ↦ (univariateJacobiBasis 0 0 4 k).eval ζ) h
        (gaussJacobiProbNode 0 0 5 m) =
        ex1InitSurface x y - ex1Bottom x y (Polynomial.jacobiZero 0 0 5 m) := by
    intro m
    change scPceEval 0 0 4 5 (fun ζ ↦ ex1InitSurface x y - ex1Bottom x y (ζ 0))
      (gaussJacobiProbNode 0 0 5 m) = _
    rw [hfun, scPceEval_affine_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simpa only [gaussJacobiProbNode_def] using (congr_fun hfun (gaussJacobiProbNode 0 0 5 m)).symm
  exact ⟨posDef_pceMulMatrix_ex1 (K := 4) (M := 5) (by norm_num) (by norm_num) x y h hmatch,
    isRealDiagonalizable_directional_jac_ex1 (K := 4) (M := 5) (by norm_num) (by norm_num)
      x y U (by simpa [U] using hmatch) hn⟩

/-- Non-vacuity witness on Example 2 ($K = 4$, $M = 5$): `scPceCoeff` reproduces $w_0 - B$ at
every `(1, 3)` Gauss–Jacobi node and certifies `PosDef` and directional hyperbolicity on
$\mathbb{R}^2$. -/
theorem ex2_scPceCoeff_hyperbolic_witness (x y : ℝ) {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    let h := scPceCoeff 1 3 4 5 (fun ζ ↦ ex2InitSurface x y - ex2Bottom x y (ζ 0))
    let U := mkSgState h 0 0
    (pceMulMatrix (jacobiMeasureOne 1 3)
      (fun k ζ ↦ (univariateJacobiBasis 1 3 4 k).eval ζ) h).PosDef ∧
      (nx • sgFluxXJac (jacobiMeasureOne 1 3) (fun k ζ ↦ (univariateJacobiBasis 1 3 4 k).eval ζ)
          exGravConst U +
        ny • sgFluxYJac (jacobiMeasureOne 1 3) (fun k ζ ↦ (univariateJacobiBasis 1 3 4 k).eval ζ)
          exGravConst U).IsRealDiagonalizable := by
  intro h U
  have hfun : (fun ζ : Fin 1 → ℝ ↦ ex2InitSurface x y - ex2Bottom x y (ζ 0)) =
      fun ζ ↦ (ex2InitSurface x y - 0.8 * Real.exp (-5 * (x - 0.9) ^ 2 - 50 * (y - 0.5) ^ 2) -
        0.1) + (-0.1) * ζ 0 := by ext ζ; rw [ex2Bottom_def]; ring
  have hmatch : ∀ m : Fin 5,
      pceEval (fun k ζ ↦ (univariateJacobiBasis 1 3 4 k).eval ζ) h
        (gaussJacobiProbNode 1 3 5 m) =
        ex2InitSurface x y - ex2Bottom x y (Polynomial.jacobiZero 1 3 5 m) := by
    intro m
    change scPceEval 1 3 4 5 (fun ζ ↦ ex2InitSurface x y - ex2Bottom x y (ζ 0))
      (gaussJacobiProbNode 1 3 5 m) = _
    rw [hfun, scPceEval_affine_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    simpa only [gaussJacobiProbNode_def] using (congr_fun hfun (gaussJacobiProbNode 1 3 5 m)).symm
  exact ⟨posDef_pceMulMatrix_ex2 (K := 4) (M := 5) (by norm_num) (by norm_num) x y h hmatch,
    isRealDiagonalizable_directional_jac_ex2 (K := 4) (M := 5) (by norm_num) (by norm_num)
      x y U (by simpa [U] using hmatch) hn⟩

/-- Non-vacuity witness on Example 3 ($4 \times 4$ tensor PCE, $25$ nodes): constant state
$\widehat{h} = (1.01, 0, \ldots, 0)$ dominates $w_0 - B$ at all nodes and certifies `PosDef` and
directional hyperbolicity. -/
theorem ex3_tensor_hyperbolic_witness (x y : ℝ) {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    let h : Fin 16 → ℝ := Pi.single 0 1.01
    let U := mkSgState h 0 0
    (pceMulMatrix (tensorBetaMeasure 1 3 0 0)
      (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef ∧
      (nx • sgFluxXJac (tensorBetaMeasure 1 3 0 0)
          (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) exGravConst U +
        ny • sgFluxYJac (tensorBetaMeasure 1 3 0 0)
          (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ)
          exGravConst U).IsRealDiagonalizable := by
  intro h U
  have hbasis := (isPcePolyBasis_tensorJacobi (α₁ := 1) (β₁ := 3) (α₂ := 0) (β₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K₁ := 4) (K₂ := 4)
    (by norm_num) (by norm_num)).eval_isPceBasis
  have hz : zeroIdx hbasis = (0 : Fin 16) := rfl
  have hdom : ∀ m : Fin 25,
      ex3InitSurface x y - ex3Bottom x y (tensorGaussJacobiNode 1 3 0 0 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 1 3 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h
          (tensorGaussJacobiNode 1 3 0 0 5 5 m) := by
    intro m; dsimp only [h]
    rw [← hz, pceEval_single_zero hbasis, ex3InitSurface_def, ex3Bottom_def]
    have hw : (if 0.05 < x ∧ x < 0.15 then (1.01 : ℝ) else 1) ≤ 1.01 := by split_ifs <;> norm_num
    have hbot : 0 ≤ 0.8 * Real.exp
        (-5 * (x - 0.9 + 0.1 * tensorGaussJacobiNode 1 3 0 0 5 5 m 0) ^ 2 -
          50 * (y - 0.5 + 0.1 * tensorGaussJacobiNode 1 3 0 0 5 5 m 1) ^ 2) :=
      mul_nonneg (by norm_num) (Real.exp_pos _).le
    linarith
  exact ⟨posDef_pceMulMatrix_ex3 x y h hdom,
    isRealDiagonalizable_directional_jac_ex3 x y U (by simpa [U] using hdom) hn⟩

/-- Non-vacuity witness on Example 4 ($4 \times 4$ tensor PCE, $25$ nodes): constant state
$\widehat{h} = (1.0001, 0, \ldots, 0)$ dominates $w_0 - B$ at all nodes and certifies `PosDef` and
directional hyperbolicity. -/
theorem ex4_tensor_hyperbolic_witness (x y : ℝ) {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    let h : Fin 16 → ℝ := Pi.single 0 1.0001
    let U := mkSgState h 0 0
    (pceMulMatrix (tensorBetaMeasure 0 0 1 3)
      (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef ∧
      (nx • sgFluxXJac (tensorBetaMeasure 0 0 1 3)
          (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) exGravConst U +
        ny • sgFluxYJac (tensorBetaMeasure 0 0 1 3)
          (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ)
          exGravConst U).IsRealDiagonalizable := by
  intro h U
  have hbasis := (isPcePolyBasis_tensorJacobi (α₁ := 0) (β₁ := 0) (α₂ := 1) (β₂ := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K₁ := 4) (K₂ := 4)
    (by norm_num) (by norm_num)).eval_isPceBasis
  have hz : zeroIdx hbasis = (0 : Fin 16) := rfl
  have hdom : ∀ m : Fin 25,
      ex4InitSurface x y - ex4Bottom x y (tensorGaussJacobiNode 0 0 1 3 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 0 0 1 3 (K₁ := 4) (K₂ := 4) k).eval ζ) h
          (tensorGaussJacobiNode 0 0 1 3 5 5 m) := by
    intro m; dsimp only [h]
    rw [← hz, pceEval_single_zero hbasis, ex4InitSurface_def, ex4Bottom_def]
    have hw : (if -0.4 < x ∧ x < -0.3 then (1.0001 : ℝ) else 1) ≤ 1.0001 := by
      split_ifs <;> norm_num
    have hξ0 := (tensorGaussJacobiNode_mem_Ioo (α₁ := 0) (β₁ := 0) (α₂ := 1) (β₂ := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) 5 5 m 0).1
    have hbot : 0 ≤ let r := ex4Radius x y (tensorGaussJacobiNode 0 0 1 3 5 5 m)
        if r ≤ 0.1 then (0.9998 : ℝ)
        else if r ≤ 0.2 then 9.997 * (0.2 - r) +
          0.0001 * (tensorGaussJacobiNode 0 0 1 3 5 5 m 0 + 1)
        else 0.0001 := by
      dsimp only; split_ifs with h1 h2
      · norm_num
      · nlinarith
      · norm_num
    linarith
  exact ⟨posDef_pceMulMatrix_ex4 x y h hdom,
    isRealDiagonalizable_directional_jac_ex4 x y U (by simpa [U] using hdom) hn⟩

/-- Non-vacuity witness on Example 5 ($4 \times 4$ tensor PCE, $25$ nodes): constant state
$\widehat{h} = (1, 0, \ldots, 0)$ dominates $w_0 - B$ at all nodes and certifies `PosDef` and
directional hyperbolicity. -/
theorem ex5_tensor_hyperbolic_witness (x y : ℝ) {nx ny : ℝ} (hn : nx ^ 2 + ny ^ 2 = 1) :
    let h : Fin 16 → ℝ := Pi.single 0 1
    let U := mkSgState h 0 0
    (pceMulMatrix (tensorBetaMeasure 3 1 0 0)
      (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h).PosDef ∧
      (nx • sgFluxXJac (tensorBetaMeasure 3 1 0 0)
          (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) exGravConst U +
        ny • sgFluxYJac (tensorBetaMeasure 3 1 0 0)
          (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ)
          exGravConst U).IsRealDiagonalizable := by
  intro h U
  have hbasis := (isPcePolyBasis_tensorJacobi (α₁ := 3) (β₁ := 1) (α₂ := 0) (β₂ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (K₁ := 4) (K₂ := 4)
    (by norm_num) (by norm_num)).eval_isPceBasis
  have hz : zeroIdx hbasis = (0 : Fin 16) := rfl
  have hdom : ∀ m : Fin 25,
      ex5InitSurface x y - ex5Bottom x y (tensorGaussJacobiNode 3 1 0 0 5 5 m) ≤
        pceEval (fun k ζ ↦ (tensorJacobiBasis 3 1 0 0 (K₁ := 4) (K₂ := 4) k).eval ζ) h
          (tensorGaussJacobiNode 3 1 0 0 5 5 m) := by
    intro m; dsimp only [h]
    rw [← hz, pceEval_single_zero hbasis, ex5InitSurface_def, ex5Bottom_def]
    have hbot : 0 ≤ 0.5 * Real.exp
        (-12.5 * (tensorGaussJacobiNode 3 1 0 0 5 5 m 0 + 1) * (x - 1) ^ 2 -
          25 * (tensorGaussJacobiNode 3 1 0 0 5 5 m 1 + 1) * (y - 0.5) ^ 2) :=
      mul_nonneg (by norm_num) (Real.exp_pos _).le
    linarith
  exact ⟨posDef_pceMulMatrix_ex5 x y h hdom,
    isRealDiagonalizable_directional_jac_ex5 x y U (by simpa [U] using hdom) hn⟩

end BenchmarkExamples

end Papers.arxiv_2104_11268
