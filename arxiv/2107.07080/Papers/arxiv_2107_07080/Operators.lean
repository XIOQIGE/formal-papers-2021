module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Leng, Xiaochuan Tian, Leszek Demkowicz,
   Hector Gomez, John T. Foster, "A Petrov-Galerkin method for nonlocal convection-dominated
   diffusion problems", arXiv:2107.07080v1, https://arxiv.org/abs/2107.07080v1, DOI:
   https://doi.org/10.1016/j.jcp.2021.110919. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.NonlocalEnergy.Space

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonlocal Calculus Operators, Scaled Kernel Bounds, and Zero-Extension Invariance

This module develops the continuous nonlocal vector-calculus operators, scaled radial kernel
bounds, and indicator/zero-extension measure-theoretic foundations on
`NonlocalPDE.NonlocalEnergySpace`:

1. **Directions, influence regions, and scaled kernel bounds**: `unitVec`, `IsInfluenceRegion`,
   uniform pointwise bounds on `nonlocalDiffKernelScaled` and `nonlocalConvKernelScaled` under the
   kernel coupling relation, and finite essential supremum bound `essSupBound`.
2. **Nonlocal differential operators and asymmetric weights**: pointwise operators `nlDiffusion`,
   `nlGradient`, `nlDivergence`, `nlConvectField`, and `nlDivProd`, together with asymmetric
   product weights `convWeightL` and `convWeightR` and swap antisymmetry `convWeight_swap`.
3. **Measure-theoretic foundations and zero-extension invariance**: integral Cauchy-Schwarz
   `integral_mul_sq_le`, indicator agreement `indicator_ae_eq_toLp` on `extendedDomain Ω δ`,
   zero-extension invariance on $\Omega$ (`_indicator_eq`), ball/influence-region integrability,
   and product-measure measurability and uniform bounds `convWeights_meas_and_bdd`.

## Main declarations

* `Papers.arxiv_2107_07080.unitVec`, `Papers.arxiv_2107_07080.IsInfluenceRegion`,
  `Papers.arxiv_2107_07080.essSupBound`.
* `Papers.arxiv_2107_07080.nlDiffusion`, `Papers.arxiv_2107_07080.nlGradient`,
  `Papers.arxiv_2107_07080.nlDivergence`, `Papers.arxiv_2107_07080.nlConvectField`,
  `Papers.arxiv_2107_07080.nlDivProd`.
* `Papers.arxiv_2107_07080.convWeightL`, `Papers.arxiv_2107_07080.convWeightR`,
  `Papers.arxiv_2107_07080.convWeight_swap`,
  `Papers.arxiv_2107_07080.convWeights_meas_and_bdd`.
* `Papers.arxiv_2107_07080.nlDiffusion_indicator_eq`,
  `Papers.arxiv_2107_07080.nlGradient_indicator_eq`,
  `Papers.arxiv_2107_07080.nlConvectField_indicator_eq`,
  `Papers.arxiv_2107_07080.nlDivProd_indicator_eq`.

## Source correspondence

* `main.tex` (`arXiv:2107.07080v1`, Section 3.1, lines 255–345):
  - Equation (9): `nlDiffusion`, `nlDiffusion_indicator_eq`.
  - Equation (12): `nlGradient`, `nlConvectField`, `nlGradient_indicator_eq`,
    `nlConvectField_indicator_eq`.
  - Equations (20) and (26): `nlDivergence`, `nlDivProd`,
    `nlDivProd_indicator_eq`.
  - Equation (16): `le_of_nonlocalKernelRel`, `nonlocalConvKernelScaled_le_const`.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_07080

open _root_.MeasureTheory Set NonlocalPDE ContinuousLinearMap Module
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Unit Direction, Influence Regions, and Scaled Kernel Bounds -/

section DirectionAndKernels

section Direction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unit direction vector `‖z‖⁻¹ • z`, taking the value `0` when `z = 0`. -/
def unitVec (z : E) : E := ‖z‖⁻¹ • z

/-- Definitional formula for `unitVec`. -/
lemma unitVec_def (z : E) : unitVec z = ‖z‖⁻¹ • z := by rfl

/-- Vanishing of `unitVec` at the origin. -/
@[simp, grind =]
lemma unitVec_zero : unitVec (0 : E) = 0 := by simp [unitVec_def]

/-- Oddness of `unitVec` under negation. -/
@[simp, grind =]
lemma unitVec_neg (z : E) : unitVec (-z) = -unitVec z := by simp [unitVec_def, smul_neg]

/-- Upper bound `‖unitVec z‖ ≤ 1` for all `z : E`. -/
lemma norm_unitVec_le (z : E) : ‖unitVec z‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitVec_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Unit norm `‖unitVec z‖ = 1` whenever `z ≠ 0`. -/
lemma norm_unitVec_of_ne_zero {z : E} (hz : z ≠ 0) : ‖unitVec z‖ = 1 := by
  rw [unitVec_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

end Direction

section KernelBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Borel measurability of `unitVec : E → E`. -/
lemma measurable_unitVec : Measurable (unitVec : E → E) :=
  continuous_norm.measurable.inv.smul measurable_id

/-- Admissible nonlocal influence region `H : E → Set E` of horizon `δ`: each `H x` is a
null-measurable subset of `Metric.ball x δ`, its dual slice `{y | x ∈ H y}` is null-measurable,
and the product incidence set `{(x, y) | y ∈ H x}` is null-measurable on `E × E`. -/
def IsInfluenceRegion (δ : ℝ) (H : E → Set E) : Prop :=
  (∀ x, H x ⊆ Metric.ball x δ) ∧ (∀ x, NullMeasurableSet (H x) volume) ∧
    (∀ x, NullMeasurableSet {y | x ∈ H y} volume) ∧
    NullMeasurableSet {p : E × E | p.2 ∈ H p.1} (volume.prod volume)

/-- Definitional formula for `IsInfluenceRegion`. -/
lemma isInfluenceRegion_def (δ : ℝ) (H : E → Set E) :
    IsInfluenceRegion δ H =
      ((∀ x, H x ⊆ Metric.ball x δ) ∧ (∀ x, NullMeasurableSet (H x) volume) ∧
        (∀ x, NullMeasurableSet {y | x ∈ H y} volume) ∧
        NullMeasurableSet {p : E × E | p.2 ∈ H p.1} (volume.prod volume)) := by rfl

/-- Characterization of `IsInfluenceRegion`. -/
@[simp, grind =]
lemma isInfluenceRegion_iff {δ : ℝ} {H : E → Set E} :
    IsInfluenceRegion δ H ↔
      (∀ x, H x ⊆ Metric.ball x δ) ∧ (∀ x, NullMeasurableSet (H x) volume) ∧
        (∀ x, NullMeasurableSet {y | x ∈ H y} volume) ∧
        NullMeasurableSet {p : E × E | p.2 ∈ H p.1} (volume.prod volume) := by rfl

/-- Every normalized diffusive kernel satisfies `γ_diff r ≤ γ_diff 0` for `0 ≤ r`. -/
lemma le_zero_of_isNonlocalDiffKernel {γ_diff : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ_diff)
    {r : ℝ} (hr : 0 ≤ r) : γ_diff r ≤ γ_diff 0 := by
  by_cases hr1 : r ≤ 1
  · exact hγ.antitoneOn ⟨le_rfl, zero_le_one⟩ ⟨hr, hr1⟩ hr
  · rw [hγ.support r (lt_of_not_ge hr1)]; exact hγ.nonneg 0

/-- Uniform upper bound on `nonlocalDiffKernelScaled E γ_diff δ r` for `r ≥ 0`. -/
lemma nonlocalDiffKernelScaled_le_const {γ_diff : ℝ → ℝ} (hγ : IsNonlocalDiffKernel E γ_diff)
    {δ : ℝ} (hδ : 0 < δ) {r : ℝ} (hr : 0 ≤ r) :
    nonlocalDiffKernelScaled E γ_diff δ r ≤
      (1 / δ ^ (Module.finrank ℝ E + 2)) * γ_diff 0 := by
  rw [nonlocalDiffKernelScaled_def]
  split_ifs
  · exact mul_le_mul_of_nonneg_left
      (le_zero_of_isNonlocalDiffKernel hγ (div_nonneg hr hδ.le))
      (one_div_nonneg.mpr (pow_nonneg hδ.le _))
  · exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg hδ.le _)) (hγ.nonneg 0)

/-- Uniform upper bound `γ_conv r ≤ (1 / η) * γ_diff 0` for `r ≥ 0` under the kernel coupling. -/
lemma le_of_nonlocalKernelRel {η : ℝ} (hη : 0 < η) {γ_conv γ_diff : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {r : ℝ} (hr : 0 ≤ r) :
    γ_conv r ≤ (1 / η) * γ_diff 0 := by
  rw [hrel r hr]
  by_cases hr1 : r ≤ 1
  · exact mul_le_mul (div_le_div_of_nonneg_right hr1 hη.le)
      (le_zero_of_isNonlocalDiffKernel hγ hr) (hγ.nonneg r) (one_div_nonneg.mpr hη.le)
  · rw [hγ.support r (lt_of_not_ge hr1), mul_zero]
    exact mul_nonneg (one_div_nonneg.mpr hη.le) (hγ.nonneg 0)

/-- Nonnegativity of `nonlocalConvKernelScaled E γ_conv δ r` for `r ≥ 0` under the kernel
coupling. -/
lemma nonlocalConvKernelScaled_nonneg_of_rel {η : ℝ} (hη : 0 < η) {γ_conv γ_diff : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {δ r : ℝ} (hr : 0 ≤ r) :
    0 ≤ nonlocalConvKernelScaled E γ_conv δ r := by
  rw [nonlocalConvKernelScaled_def]
  split_ifs with h
  · have hnn : 0 ≤ γ_conv (r / δ) := by
      rw [hrel (r / δ) (div_nonneg hr h.1.le)]
      exact mul_nonneg (div_nonneg (div_nonneg hr h.1.le) hη.le) (hγ.nonneg _)
    exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg h.1.le _)) hnn
  · exact le_rfl

/-- Uniform upper bound on `nonlocalConvKernelScaled E γ_conv δ r` for `r ≥ 0` under the kernel
coupling. -/
lemma nonlocalConvKernelScaled_le_const {η : ℝ} (hη : 0 < η) {γ_conv γ_diff : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r) :
    nonlocalConvKernelScaled E γ_conv δ r ≤
      (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 := by
  rw [nonlocalConvKernelScaled_def]
  split_ifs
  · calc (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_conv (r / δ)
        ≤ (1 / δ ^ (Module.finrank ℝ E + 1)) * ((1 / η) * γ_diff 0) :=
          mul_le_mul_of_nonneg_left (le_of_nonlocalKernelRel hη hγ hrel (div_nonneg hr hδ.le))
            (one_div_nonneg.mpr (pow_nonneg hδ.le _))
      _ = (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 := by ring
  · exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hη.le)
      (one_div_nonneg.mpr (pow_nonneg hδ.le _))) (hγ.nonneg 0)

/-- Borel measurability of `s ↦ nonlocalConvKernelScaled E γ_conv δ ‖s‖` under the kernel
coupling. -/
lemma measurable_nonlocalConvKernelScaled_comp_norm {η : ℝ} {γ_conv γ_diff : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun s : E ↦ nonlocalConvKernelScaled E γ_conv δ ‖s‖) := by
  have heq : (fun s : E ↦ nonlocalConvKernelScaled E γ_conv δ ‖s‖) =
      fun s : E ↦ (‖s‖ / η) * nonlocalDiffKernelScaled E γ_diff δ ‖s‖ := by
    ext s; exact nonlocalConvKernelScaled_eq_of_rel E hδ (norm_nonneg s) hrel
  rw [heq]; exact (continuous_norm.measurable.div_const η).mul (hγ.measurable_comp_norm hδ)

/-- Product Borel measurability of `(x, y) ↦ nonlocalConvKernelScaled E γ_conv δ ‖y - x‖`. -/
lemma measurable_nonlocalConvKernelScaled_comp_norm_sub {η : ℝ} {γ_conv γ_diff : ℝ → ℝ}
    (hγ : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {δ : ℝ} (hδ : 0 < δ) :
    Measurable (fun z : E × E ↦ nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖) :=
  (measurable_nonlocalConvKernelScaled_comp_norm hγ hrel hδ).comp
    (continuous_snd.sub continuous_fst).measurable

/-- Finite $L^\infty$ norm upper bound `‖b‖_{L^\infty}` extracted from
`eLpNormEssSup b volume`. -/
def essSupBound (b : E → E) : ℝ := (eLpNormEssSup b volume).toReal

/-- Definitional formula for `essSupBound`. -/
lemma essSupBound_def (b : E → E) : essSupBound b = (eLpNormEssSup b volume).toReal := by rfl

/-- Nonnegativity of `essSupBound b`. -/
lemma essSupBound_nonneg (b : E → E) : 0 ≤ essSupBound b := ENNReal.toReal_nonneg

/-- Almost-everywhere pointwise bound `‖b x‖ ≤ essSupBound b` for `b ∈ L^\infty(E; E)`. -/
lemma ae_norm_le_essSupBound {b : E → E} (hb : MemLp b ⊤ volume) :
    ∀ᵐ x : E ∂volume, ‖b x‖ ≤ essSupBound b := by
  have hlt : eLpNormEssSup b volume < ⊤ := by
    simpa [eLpNorm_exponent_top hb.aestronglyMeasurable] using hb.eLpNorm_lt_top
  filter_upwards [eNorm_ae_le_eLpNormEssSup b volume] with x hx
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal hlt.ne] at hx
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hx

end KernelBounds

end DirectionAndKernels

/-! ### 2. Nonlocal Operators and Asymmetric Convection Weights -/

section OperatorDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pointwise nonlocal diffusion operator $\mathcal{L}_\delta u(x) = 2 \int_{B_\delta(x)}
\gamma^{\mathrm{diff}}_\delta(\|y - x\|) (u(y) - u(x)) \, dy$. -/
def nlDiffusion (γ_diff : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) (x : E) : ℝ :=
  2 * ∫ y in Metric.ball x δ, nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ * (u y - u x)

/-- Definitional formula for `nlDiffusion`. -/
lemma nlDiffusion_def (γ_diff : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) (x : E) :
    nlDiffusion γ_diff δ u x =
      2 * ∫ y in Metric.ball x δ, nonlocalDiffKernelScaled E γ_diff δ ‖y - x‖ * (u y - u x) := by
  rfl

/-- Pointwise nonlocal gradient operator $\mathcal{G}_\delta u(x) = \int_{\mathcal{H}_\delta(x)}
\gamma^{\mathrm{conv}}_\delta(\|y - x\|) (u(y) - u(x)) \frac{y - x}{\|y - x\|} \, dy$. -/
def nlGradient (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (u : E → ℝ) (x : E) : E :=
  ∫ y in H x,
    (nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ * (u y - u x)) • unitVec (y - x)

/-- Definitional formula for `nlGradient`. -/
lemma nlGradient_def (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (u : E → ℝ) (x : E) :
    nlGradient γ_conv δ H u x =
      ∫ y in H x,
        (nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ * (u y - u x)) • unitVec (y - x) := by rfl

/-- Pointwise nonlocal divergence operator $\mathcal{D}_\delta F(x) = \int_{E}
\langle F(x)\mathbf{1}_{\mathcal{H}_\delta(x)}(y) + F(y)\mathbf{1}_{\mathcal{H}_\delta(y)}(x),
\frac{y - x}{\|y - x\|}\rangle \gamma^{\mathrm{conv}}_\delta(\|y - x\|) \, dy$. -/
def nlDivergence (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (F : E → E) (x : E) : ℝ :=
  ∫ y, ⟪(H x).indicator (fun _ ↦ F x) y + (H y).indicator (fun _ ↦ F y) x,
    unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖

/-- Definitional formula for `nlDivergence`. -/
lemma nlDivergence_def (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (F : E → E) (x : E) :
    nlDivergence γ_conv δ H F x =
      ∫ y, ⟪(H x).indicator (fun _ ↦ F x) y + (H y).indicator (fun _ ↦ F y) x,
        unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ := by rfl

/-- Pointwise nonlocal convection field $(\mathbf{b} \cdot \mathcal{G}_\delta u)(x) =
\langle \mathbf{b}(x), \mathcal{G}_\delta u(x) \rangle$. -/
def nlConvectField (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (u : E → ℝ)
    (x : E) : ℝ :=
  ⟪b x, nlGradient γ_conv δ H u x⟫_ℝ

/-- Definitional formula for `nlConvectField`. -/
lemma nlConvectField_def (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (u : E → ℝ) :
    nlConvectField γ_conv δ H b u = fun x ↦ ⟪b x, nlGradient γ_conv δ H u x⟫_ℝ := by rfl

/-- Pointwise evaluation of `nlConvectField`. -/
@[simp, grind =]
lemma nlConvectField_apply (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (u : E → ℝ)
    (x : E) : nlConvectField γ_conv δ H b u x = ⟪b x, nlGradient γ_conv δ H u x⟫_ℝ := by rfl

/-- Pointwise nonlocal divergence of the velocity-weighted scalar field $\mathbf{b} v$, namely
$\mathcal{D}_\delta(\mathbf{b} v)(x)$. -/
def nlDivProd (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (v : E → ℝ) (x : E) : ℝ :=
  nlDivergence γ_conv δ H (fun y ↦ v y • b y) x

/-- Definitional formula for `nlDivProd`. -/
lemma nlDivProd_def (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (v : E → ℝ) :
    nlDivProd γ_conv δ H b v =
      fun x ↦ nlDivergence γ_conv δ H (fun y ↦ v y • b y) x := by rfl

/-- Pointwise evaluation of `nlDivProd`. -/
@[simp, grind =]
lemma nlDivProd_apply (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (v : E → ℝ)
    (x : E) : nlDivProd γ_conv δ H b v x = nlDivergence γ_conv δ H (fun y ↦ v y • b y) x := by rfl

end OperatorDefs

section ConvWeights

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Left asymmetric convection weight
$\mathbf{1}_{\mathcal{H}_\delta(x)}(y)\langle\mathbf{b}(x),\frac{y-x}{\|y-x\|}\rangle
\gamma^{\mathrm{conv}}_\delta(\|y-x\|)$. -/
def convWeightL (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (z : E × E) : ℝ :=
  (H z.1).indicator (fun _ ↦ (1 : ℝ)) z.2 * ⟪b z.1, unitVec (z.2 - z.1)⟫_ℝ *
    nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖

/-- Definitional formula for `convWeightL`. -/
lemma convWeightL_def (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (z : E × E) :
    convWeightL γ_conv δ H b z =
      (H z.1).indicator (fun _ ↦ (1 : ℝ)) z.2 * ⟪b z.1, unitVec (z.2 - z.1)⟫_ℝ *
        nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖ := by rfl

/-- Right asymmetric convection weight
$\mathbf{1}_{\mathcal{H}_\delta(y)}(x)\langle\mathbf{b}(y),\frac{y-x}{\|y-x\|}\rangle
\gamma^{\mathrm{conv}}_\delta(\|y-x\|)$. -/
def convWeightR (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (z : E × E) : ℝ :=
  (H z.2).indicator (fun _ ↦ (1 : ℝ)) z.1 * ⟪b z.2, unitVec (z.2 - z.1)⟫_ℝ *
    nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖

/-- Definitional formula for `convWeightR`. -/
lemma convWeightR_def (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (z : E × E) :
    convWeightR γ_conv δ H b z =
      (H z.2).indicator (fun _ ↦ (1 : ℝ)) z.1 * ⟪b z.2, unitVec (z.2 - z.1)⟫_ℝ *
        nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖ := by rfl

/-- Antisymmetry of `convWeightL` and `convWeightR` under swapping $(x, y) \leftrightarrow
(y, x)$. -/
lemma convWeight_swap (γ_conv : ℝ → ℝ) (δ : ℝ) (H : E → Set E) (b : E → E) (z : E × E) :
    convWeightL γ_conv δ H b z.swap = -convWeightR γ_conv δ H b z ∧
      convWeightR γ_conv δ H b z.swap = -convWeightL γ_conv δ H b z := by
  simp only [convWeightL_def, convWeightR_def, Prod.fst_swap, Prod.snd_swap, norm_sub_rev,
    show unitVec (z.1 - z.2) = -unitVec (z.2 - z.1) by rw [← neg_sub z.2 z.1, unitVec_neg],
    inner_neg_right]
  exact ⟨by ring, by ring⟩

end ConvWeights

/-! ### 3. Measure-Theoretic Foundations and Zero-Extension Invariance -/

/-- Integral Cauchy-Schwarz inequality on an arbitrary measure space. -/
lemma integral_mul_sq_le {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {f g : α → ℝ} (hf2 : Integrable (fun x ↦ f x ^ 2) μ)
    (hg2 : Integrable (fun x ↦ g x ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * (∫ x, g x ^ 2 ∂μ) := by
  let A : ℝ := ∫ x, f x ^ 2 ∂μ
  let B : ℝ := ∫ x, f x * g x ∂μ
  let C : ℝ := ∫ x, g x ^ 2 ∂μ
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := fun t ↦ by
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h12 : Integrable (fun x ↦ t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) μ :=
      (hf2.const_mul (t ^ 2)).add (hfg.const_mul (2 * t))
    have hint : ∫ x, (t * f x + g x) ^ 2 ∂μ = t ^ 2 * A + 2 * t * B + C := by
      have heq : (fun x ↦ (t * f x + g x) ^ 2) =
          fun x ↦ (t ^ 2 * f x ^ 2 + 2 * t * (f x * g x)) + g x ^ 2 := by ext x; ring
      rw [heq, integral_add h12 hg2, integral_add (hf2.const_mul (t ^ 2)) (hfg.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    linarith
  have hC_nn : 0 ≤ C := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hlt; push Not at hlt
    have hB0 : B ≠ 0 := fun hb0 ↦ by
      dsimp only [A, B] at hb0 hA0; rw [hb0, hA0] at hlt; norm_num at hlt
    have hq := hquad (-(C + 1) / (2 * B))
    rw [hA0, mul_zero, zero_add] at hq
    have h2 : 2 * (-(C + 1) / (2 * B)) * B = -(C + 1) := by field_simp
    linarith
  · have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    have hmul := mul_nonneg (hquad (-B / A)) hA_nn
    have heq : ((-B / A) ^ 2 * A + 2 * (-B / A) * B + C) * A = A * C - B ^ 2 := by
      field_simp; ring
    linarith

section MeasureAndIndicators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost-everywhere agreement of `Ω.indicator u.toLp` and `u.toLp` on `extendedDomain Ω δ`. -/
lemma indicator_ae_eq_toLp {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_diff : ℝ → ℝ} (u : NonlocalEnergySpace E Ω δ γ_diff) :
    Ω.indicator u.toLp =ᵐ[volume.restrict (extendedDomain Ω δ)] u.toLp := by
  have hΩ : Ω.indicator u.toLp =ᵐ[volume.restrict Ω] u.toLp := by
    filter_upwards [ae_restrict_mem hΩ_meas] with x hx; exact Set.indicator_of_mem hx _
  have hint : Ω.indicator u.toLp =ᵐ[volume.restrict (interactionDomain Ω δ)] u.toLp := by
    filter_upwards [ae_restrict_mem (measurableSet_interactionDomain hΩ_meas δ),
      u.ae_zero_interactionDomain] with x hx h0
    have hnot : x ∉ Ω := fun hmem ↦ Set.disjoint_left.mp (disjoint_interactionDomain Ω δ) hmem hx
    rw [Set.indicator_of_notMem hnot, h0, Pi.zero_apply]
  have hle : volume.restrict (extendedDomain Ω δ) ≤
      volume.restrict Ω + volume.restrict (interactionDomain Ω δ) := by
    rw [extendedDomain_def]; exact Measure.restrict_union_le Ω (interactionDomain Ω δ)
  exact ae_mono hle (ae_add_measure_iff.mpr ⟨hΩ, hint⟩)

/-- Membership of the zero-extended representative `Ω.indicator u.toLp` in
$L^2(\widetilde{\Omega}_\delta)$. -/
lemma memLp_indicator_toLp {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_diff : ℝ → ℝ} (u : NonlocalEnergySpace E Ω δ γ_diff) :
    MemLp (Ω.indicator u.toLp) 2 (volume.restrict (extendedDomain Ω δ)) :=
  (Lp.memLp u.toLp).ae_eq (indicator_ae_eq_toLp hΩ_meas u).symm

/-- Integrability of `Ω.indicator u.toLp` on `extendedDomain Ω δ` when `Ω` is bounded. -/
lemma integrable_indicator_toLp {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ : ℝ} {γ_diff : ℝ → ℝ}
    (u : NonlocalEnergySpace E Ω δ γ_diff) :
    Integrable (Ω.indicator u.toLp) (volume.restrict (extendedDomain Ω δ)) := by
  have _ : IsFiniteMeasure (volume.restrict (extendedDomain Ω δ)) :=
    isFiniteMeasure_restrict.mpr (isBounded_extendedDomain hΩ_bdd δ).measure_lt_top.ne
  exact (memLp_indicator_toLp hΩ_meas u).integrable one_le_two

/-- Integrability of `(Ω.indicator u.toLp)^2` on `extendedDomain Ω δ`. -/
lemma integrable_indicator_sq_toLp {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_diff : ℝ → ℝ} (u : NonlocalEnergySpace E Ω δ γ_diff) :
    Integrable (fun x ↦ (Ω.indicator u.toLp x) ^ 2)
      (volume.restrict (extendedDomain Ω δ)) :=
  (memLp_indicator_toLp hΩ_meas u).integrable_sq

/-- Almost-everywhere strong measurability of `Ω.indicator u.toLp` on `extendedDomain Ω δ`. -/
lemma indicator_aestronglyMeasurable {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_diff : ℝ → ℝ} (u : NonlocalEnergySpace E Ω δ γ_diff) :
    AEStronglyMeasurable (Ω.indicator u.toLp) (volume.restrict (extendedDomain Ω δ)) :=
  (Lp.aestronglyMeasurable u.toLp).indicator hΩ_meas

/-- Almost-everywhere strong measurability of a null-measurable indicator on a product measure
absolutely continuous with respect to `volume.prod volume`. -/
lemma prod_indicator_aestronglyMeasurable {S : Set (E × E)}
    (hS : NullMeasurableSet S (volume.prod volume)) {μ₁ μ₂ : Measure E}
    (hμ₁ : μ₁ ≪ volume) (hμ₂ : μ₂ ≪ volume) :
    AEStronglyMeasurable (S.indicator (fun _ ↦ (1 : ℝ))) (μ₁.prod μ₂) :=
  aestronglyMeasurable_const.indicator₀ (hS.mono_ac (hμ₁.prod hμ₂))

/-- Almost-everywhere joint coordinate bound `‖b p.1‖ ≤ essSupBound b ∧ ‖b p.2‖ ≤ essSupBound b`
under absolutely continuous product measures. -/
lemma ae_norm_le_prod {b : E → E} (hb : MemLp b ⊤ volume) {μ₁ μ₂ : Measure E}
    (hμ₁ : μ₁ ≪ volume) (hμ₂ : μ₂ ≪ volume) :
    ∀ᵐ p : E × E ∂(μ₁.prod μ₂), ‖b p.1‖ ≤ essSupBound b ∧ ‖b p.2‖ ≤ essSupBound b :=
  (Measure.quasiMeasurePreserving_fst.ae (hμ₁.ae_le (ae_norm_le_essSupBound hb))).and
    (Measure.quasiMeasurePreserving_snd.ae (hμ₂.ae_le (ae_norm_le_essSupBound hb)))

/-- Restriction of an integral on `extendedDomain Ω δ` to `Ω` when `f` vanishes outside `Ω`. -/
lemma integral_ext_omega_eq {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {f : E → ℝ} (hf : Integrable f (volume.restrict (extendedDomain Ω δ)))
    (hzero : ∀ x ∉ Ω, f x = 0) :
    ∫ x in extendedDomain Ω δ, f x = ∫ x in Ω, f x := by
  rw [← integral_add_compl hΩ_meas hf]
  have hc : ∫ x in Ωᶜ, f x ∂volume.restrict (extendedDomain Ω δ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hzero
  rw [hc, add_zero, Measure.restrict_restrict hΩ_meas,
    Set.inter_eq_left.mpr (subset_extendedDomain Ω δ)]

/-- Agreement of `nlDiffusion γ_diff δ u.toLp x` and `nlDiffusion γ_diff δ (Ω.indicator u.toLp) x`
for every `x ∈ Ω`. -/
theorem nlDiffusion_indicator_eq {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_diff : ℝ → ℝ} (u : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    nlDiffusion γ_diff δ u.toLp x = nlDiffusion γ_diff δ (Ω.indicator u.toLp) x := by
  rw [nlDiffusion_def, nlDiffusion_def]; congr 1
  refine setIntegral_congr_ae Metric.isOpen_ball.measurableSet ?_
  filter_upwards [(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp (ae_mono
    (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)
    (indicator_ae_eq_toLp hΩ_meas u))] with y hy hyb
  rw [hy hyb, Set.indicator_of_mem hx]

/-- Agreement of `nlGradient γ_conv δ H u.toLp x` and
`nlGradient γ_conv δ H (Ω.indicator u.toLp) x` for every `x ∈ Ω` when `H x ⊆ Metric.ball x δ`. -/
theorem nlGradient_indicator_eq {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_conv γ_diff : ℝ → ℝ} {H : E → Set E} (hH : ∀ z, H z ⊆ Metric.ball z δ)
    (u : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    nlGradient γ_conv δ H u.toLp x = nlGradient γ_conv δ H (Ω.indicator u.toLp) x := by
  rw [nlGradient_def, nlGradient_def]; refine integral_congr_ae ?_
  filter_upwards [ae_mono (Measure.restrict_mono ((hH x).trans (ball_subset_extendedDomain hx))
    le_rfl) (indicator_ae_eq_toLp hΩ_meas u)] with y hy
  rw [hy, Set.indicator_of_mem hx]

/-- Agreement of `nlConvectField` on `u.toLp` and `Ω.indicator u.toLp` for every `x ∈ Ω`. -/
theorem nlConvectField_indicator_eq {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_conv γ_diff : ℝ → ℝ} {H : E → Set E} (hH : ∀ z, H z ⊆ Metric.ball z δ)
    (b : E → E) (u : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    nlConvectField γ_conv δ H b u.toLp x =
      nlConvectField γ_conv δ H b (Ω.indicator u.toLp) x := by
  rw [nlConvectField_apply, nlConvectField_apply, nlGradient_indicator_eq hΩ_meas hH u hx]

/-- Agreement of `nlDivProd` on `v.toLp` and `Ω.indicator v.toLp` for every `x ∈ Ω` when
`∀ z, H z ⊆ Metric.ball z δ`. -/
theorem nlDivProd_indicator_eq {Ω : Set E} (hΩ_meas : MeasurableSet Ω) {δ : ℝ}
    {γ_conv γ_diff : ℝ → ℝ} {H : E → Set E} (hH : ∀ z, H z ⊆ Metric.ball z δ)
    (b : E → E) (v : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    nlDivProd γ_conv δ H b v.toLp x = nlDivProd γ_conv δ H b (Ω.indicator v.toLp) x := by
  rw [nlDivProd_apply, nlDivProd_apply, nlDivergence_def, nlDivergence_def]
  refine integral_congr_ae ?_
  have hae_vol : ∀ᵐ y ∂volume, y ∈ Metric.ball x δ → Ω.indicator v.toLp y = v.toLp y :=
    (ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp
      (ae_mono (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)
        (indicator_ae_eq_toLp hΩ_meas v))
  filter_upwards [hae_vol] with y hy_eq
  by_cases hyb : y ∈ Metric.ball x δ
  · rw [hy_eq hyb, Set.indicator_of_mem hx]
  · have hy1 : y ∉ H x := fun hmem ↦ hyb (hH x hmem)
    have hy2 : x ∉ H y := fun hmem ↦
      hyb (by simpa [Metric.mem_ball, dist_comm] using hH y hmem)
    simp [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2]

/-- Scalar integrability of the nonlocal gradient difference integrand on `Metric.ball x δ` for
`x ∈ Ω`. -/
lemma integrable_nlGradient_ball {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r)
    (u : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    IntegrableOn (fun y : E ↦ nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
        |Ω.indicator u.toLp y - Ω.indicator u.toLp x|) (Metric.ball x δ) volume := by
  have _ : IsFiniteMeasure (volume.restrict (Metric.ball x δ)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hu_diff : IntegrableOn (fun y : E ↦ |Ω.indicator u.toLp y - Ω.indicator u.toLp x|)
      (Metric.ball x δ) volume :=
    (((integrable_indicator_toLp hΩ_meas hΩ_bdd u).mono_measure
      (Measure.restrict_mono (ball_subset_extendedDomain hx) le_rfl)).sub
      (integrableOn_const (hs := measure_ball_lt_top.ne))).norm
  have hK_meas : Measurable (fun y : E ↦ nonlocalConvKernelScaled E γ_conv δ ‖y - x‖) :=
    (measurable_nonlocalConvKernelScaled_comp_norm hγd hrel hδ).comp
      (continuous_id.sub continuous_const).measurable
  refine Integrable.mono' (hu_diff.const_mul
      ((1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0))
    (hK_meas.aestronglyMeasurable.mul hu_diff.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hK_nn := nonlocalConvKernelScaled_nonneg_of_rel hη hγd hrel (δ := δ) (norm_nonneg (y - x))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn, abs_abs]
  exact mul_le_mul_of_nonneg_right (nonlocalConvKernelScaled_le_const hη hγd hrel hδ
    (norm_nonneg _)) (abs_nonneg _)

/-- Vector integrability of the nonlocal gradient integrand on `H x` for `x ∈ Ω`. -/
lemma nlConvect_integrableOn_H {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {H : E → Set E}
    (hH : IsInfluenceRegion δ H) (u : NonlocalEnergySpace E Ω δ γ_diff) {x : E} (hx : x ∈ Ω) :
    IntegrableOn (fun y : E ↦ (nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
        (Ω.indicator u.toLp y - Ω.indicator u.toLp x)) • unitVec (y - x)) (H x) volume := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  have hdom := (integrable_nlGradient_ball hΩ_meas hΩ_bdd hδ hη hγd hrel u hx).mono_set (hH_sub x)
  have hu_ball : AEStronglyMeasurable (Ω.indicator u.toLp) (volume.restrict (H x)) :=
    (indicator_aestronglyMeasurable hΩ_meas u).mono_measure
      (Measure.restrict_mono ((hH_sub x).trans (ball_subset_extendedDomain hx)) le_rfl)
  have hK_meas : Measurable (fun y : E ↦ nonlocalConvKernelScaled E γ_conv δ ‖y - x‖) :=
    (measurable_nonlocalConvKernelScaled_comp_norm hγd hrel hδ).comp
      (continuous_id.sub continuous_const).measurable
  refine Integrable.mono hdom ((hK_meas.aestronglyMeasurable.mul
    (hu_ball.sub aestronglyMeasurable_const)).smul (measurable_unitVec.comp
      (continuous_id.sub continuous_const).measurable).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hK_nn := nonlocalConvKernelScaled_nonneg_of_rel hη hγd hrel (δ := δ) (norm_nonneg (y - x))
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hK_nn,
    Real.norm_of_nonneg (mul_nonneg hK_nn (abs_nonneg _))]
  exact mul_le_of_le_one_right (mul_nonneg hK_nn (abs_nonneg _)) (norm_unitVec_le _)

/-- Scalar-integral formula for `nlConvectField γ_conv δ H b u.toLp x` over `H x` when `x ∈ Ω`. -/
lemma nlConvectField_eq_H_integral {Ω : Set E} (hΩ_meas : MeasurableSet Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {H : E → Set E}
    (hH : IsInfluenceRegion δ H) (b : E → E) (u : NonlocalEnergySpace E Ω δ γ_diff)
    {x : E} (hx : x ∈ Ω) :
    nlConvectField γ_conv δ H b u.toLp x =
      ∫ y in H x, ⟪b x, unitVec (y - x)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖y - x‖ *
        (Ω.indicator u.toLp y - Ω.indicator u.toLp x) := by
  obtain ⟨hH_sub, _, _, _⟩ := isInfluenceRegion_iff.mp hH
  rw [nlConvectField_indicator_eq hΩ_meas hH_sub b u hx, nlConvectField_apply, nlGradient_def]
  have hcomm := (innerSL ℝ (b x)).integral_comp_comm
    (nlConvect_integrableOn_H hΩ_meas hΩ_bdd hδ hη hγd hrel hH u hx)
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [real_inner_smul_right]; ring

/-- Measurability and almost-everywhere uniform bounds for `convWeightL` and `convWeightR` on
the product measure of `extendedDomain Ω δ`. -/
lemma convWeights_meas_and_bdd {Ω : Set E} {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    {γ_conv γ_diff : ℝ → ℝ} (hγd : IsNonlocalDiffKernel E γ_diff)
    (hrel : ∀ r, 0 ≤ r → γ_conv r = (r / η) * γ_diff r) {H : E → Set E}
    (hH : IsInfluenceRegion δ H) {b : E → E} (hb : MemLp b ⊤ volume) :
    let ν := (volume.restrict (extendedDomain Ω δ)).prod (volume.restrict (extendedDomain Ω δ))
    AEStronglyMeasurable (convWeightL γ_conv δ H b) ν ∧
      AEStronglyMeasurable (convWeightR γ_conv δ H b) ν ∧
      (∀ᵐ z ∂ν, |convWeightL γ_conv δ H b z| ≤
        (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b ∧
        |convWeightR γ_conv δ H b z| ≤
          (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b) := by
  obtain ⟨_, _, _, hH_prod⟩ := isInfluenceRegion_iff.mp hH
  let μ_ext : Measure E := volume.restrict (extendedDomain Ω δ)
  let ν : Measure (E × E) := μ_ext.prod μ_ext
  have hμ_ac : μ_ext ≪ volume := Measure.restrict_le_self.absolutelyContinuous
  have hS1 : AEStronglyMeasurable (fun z : E × E ↦ (H z.1).indicator (fun _ ↦ (1 : ℝ)) z.2) ν :=
    (prod_indicator_aestronglyMeasurable hH_prod hμ_ac hμ_ac).congr (Filter.Eventually.of_forall
      fun z ↦ by
        by_cases h : z.2 ∈ H z.1 <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h])
  have hS2_null : NullMeasurableSet {p : E × E | p.1 ∈ H p.2} (volume.prod volume) := by
    have heq : {p : E × E | p.1 ∈ H p.2} = Prod.swap ⁻¹' {p : E × E | p.2 ∈ H p.1} := by
      ext p; simp
    rw [heq]
    exact hH_prod.preimage
      (Measure.measurePreserving_swap (μ := (volume : Measure E))
        (ν := (volume : Measure E))).quasiMeasurePreserving
  have hS2 : AEStronglyMeasurable (fun z : E × E ↦ (H z.2).indicator (fun _ ↦ (1 : ℝ)) z.1) ν :=
    (prod_indicator_aestronglyMeasurable hS2_null hμ_ac hμ_ac).congr (Filter.Eventually.of_forall
      fun z ↦ by
        by_cases h : z.1 ∈ H z.2 <;>
          simp [Set.indicator_of_mem, Set.indicator_of_notMem, h])
  have hb1 : AEStronglyMeasurable (fun z : E × E ↦ b z.1) ν :=
    (hb.aestronglyMeasurable.mono_ac hμ_ac).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hb2 : AEStronglyMeasurable (fun z : E × E ↦ b z.2) ν :=
    (hb.aestronglyMeasurable.mono_ac hμ_ac).comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hvec : AEStronglyMeasurable (fun z : E × E ↦ unitVec (z.2 - z.1)) ν :=
    (measurable_unitVec.comp (continuous_snd.sub continuous_fst).measurable).aestronglyMeasurable
  have hKc : AEStronglyMeasurable
      (fun z : E × E ↦ nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖) ν :=
    (measurable_nonlocalConvKernelScaled_comp_norm_sub hγd hrel hδ).aestronglyMeasurable
  have hWL : convWeightL γ_conv δ H b = fun z ↦ (H z.1).indicator (fun _ ↦ (1 : ℝ)) z.2 *
      ⟪b z.1, unitVec (z.2 - z.1)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖ := by
    ext z; exact convWeightL_def ..
  have hWR : convWeightR γ_conv δ H b = fun z ↦ (H z.2).indicator (fun _ ↦ (1 : ℝ)) z.1 *
      ⟪b z.2, unitVec (z.2 - z.1)⟫_ℝ * nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖ := by
    ext z; exact convWeightR_def ..
  refine ⟨hWL ▸ (hS1.mul (hb1.inner hvec)).mul hKc,
    hWR ▸ (hS2.mul (hb2.inner hvec)).mul hKc, ?_⟩
  filter_upwards [ae_norm_le_prod hb hμ_ac hμ_ac] with z ⟨hb1z, hb2z⟩
  have hK_nn := nonlocalConvKernelScaled_nonneg_of_rel hη hγd hrel (δ := δ)
    (norm_nonneg (z.2 - z.1))
  have hK_le := nonlocalConvKernelScaled_le_const hη hγd hrel hδ (norm_nonneg (z.2 - z.1))
  have hbd : ∀ (s : Set E) (y v : E), ‖v‖ ≤ essSupBound b →
      |s.indicator (fun _ ↦ (1 : ℝ)) y * ⟪v, unitVec (z.2 - z.1)⟫_ℝ *
        nonlocalConvKernelScaled E γ_conv δ ‖z.2 - z.1‖| ≤
      (1 / η) * (1 / δ ^ (Module.finrank ℝ E + 1)) * γ_diff 0 * essSupBound b := by
    intro s y v hv
    have hI : |s.indicator (fun _ ↦ (1 : ℝ)) y| ≤ 1 := by
      by_cases hy : y ∈ s <;> simp [hy]
    have hin : |⟪v, unitVec (z.2 - z.1)⟫_ℝ| ≤ essSupBound b :=
      (abs_real_inner_le_norm _ _).trans (by
        simpa using mul_le_mul hv (norm_unitVec_le _) (norm_nonneg _) (essSupBound_nonneg b))
    have h12 : |s.indicator (fun _ ↦ (1 : ℝ)) y| * |⟪v, unitVec (z.2 - z.1)⟫_ℝ| ≤
        essSupBound b := by simpa using mul_le_mul hI hin (abs_nonneg _) zero_le_one
    rw [abs_mul, abs_mul, abs_of_nonneg hK_nn]
    exact (mul_le_mul h12 hK_le hK_nn (essSupBound_nonneg b)).trans_eq (by ring)
  rw [convWeightL_def, convWeightR_def]
  exact ⟨hbd (H z.1) z.2 (b z.1) hb1z, hbd (H z.2) z.1 (b z.2) hb2z⟩

end MeasureAndIndicators

end Papers.arxiv_2107_07080

end
