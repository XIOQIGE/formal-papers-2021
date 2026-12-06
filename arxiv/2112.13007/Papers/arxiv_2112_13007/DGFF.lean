module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Carl
Mueller, Eyal Neuman, "The Effective Radius of Self Repelling Elastic Manifolds", arXiv:2112.13007
(staged source; published in The Annals of Applied Probability, 2023,
https://doi.org/10.1214/23-aap1956), https://arxiv.org/abs/2112.13007. Original paper copyright (c)
2021-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2112_13007.DriftAndCoefficients

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Discrete Gaussian Free Field with Neumann Boundary Conditions and Increment Variance Bounds

This module formalizes the discrete Gaussian free field (DGFF) with Neumann boundary conditions
from Sections 1.2, 2.2, 3, and 7 of Mueller and Neuman (*The Effective Radius of Self Repelling
Elastic Manifolds*, `arXiv:2112.13007`):

1. **Karhunen--Loève mode expansion and DGFF law (eq. (1.3)--eq. (1.4))**:
   `ModeIdx`, `modeVariance` $(2 \beta \lambda_{\mathbf{k}})^{-1}$, `modeLaw`,
   `modeCoordsToField`, `dgffMeasure` $P_{N,d,D,\beta}$, `dgffZeroSumMeasure` on
   `zeroSumSubspace`, and `hasLaw_dgff_of_iIndepFun` connecting any collection of independent
   centered Gaussian mode random variables $(X_{\mathbf{k}}^{(i)})$ on an ambient probability
   space to `dgffMeasure`.
2. **Joint Gaussian density on $\mathbf{V}_{N,d}$ (eq. (1.5), eq. (2.5))**:
   `dgffNormConst` $C_{N,\beta,d,D}$, `modeLaw_eq_withDensity`,
   `integral_exp_neg_mul_dirichletEnergy`, and `dgffZeroSumMeasure_eq_withDensity`.
3. **Gaussianity and exact spectral variance of increments**: `hasGaussianLaw_dgff_increment`,
   `variance_dgff_increment_eq_sum`, and `variance_dgff_increment_of_hasLaw`.
4. **Increment variance bounds (Proposition 3.1)**: uniform lower bound
   $(4 d \beta)^{-1} \le \mathrm{Var}(u^{(i)}(\mathbf{z}) - u^{(i)}(\mathbf{w}))$ for
   $\mathbf{w} \ne \mathbf{z}$ (`variance_dgff_increment_ge`), upper bound
   $\le C_2 \beta^{-1} (\log N)^2$ in $d = 2$ for $N \ge 2$ (`variance_dgff_increment_le_two`,
   plus the $N \ge 1$ variant with $\max((\log N)^2, 1)$ and compiling counterexample
   `not_prop_lem_cov_at_one` at $N = 1$), and uniform upper bound $\le C_2(d) \beta^{-1}$ in
   $d \ge 3$ (`variance_dgff_increment_le_three`).

## Main declarations

* `Papers.arxiv_2112_13007.ModeIdx`, `Papers.arxiv_2112_13007.modeVariance`,
  `Papers.arxiv_2112_13007.modeLaw`, `Papers.arxiv_2112_13007.modeCoordsToField`,
  `Papers.arxiv_2112_13007.dgffMeasure`, `Papers.arxiv_2112_13007.dgffZeroSumMeasure`,
  `Papers.arxiv_2112_13007.hasLaw_dgff_of_iIndepFun`: DGFF mode law, field synthesis, and
  ambient probability-space characterization.
* `Papers.arxiv_2112_13007.dgffNormConst`,
  `Papers.arxiv_2112_13007.dgffZeroSumMeasure_eq_withDensity`: Section 2.2 joint Gaussian
  density (eq. (1.5)) and partition constant (eq. (2.5)).
* `Papers.arxiv_2112_13007.hasGaussianLaw_dgff_increment`,
  `Papers.arxiv_2112_13007.variance_dgff_increment_eq_sum`: Gaussian law and spectral variance
  identity for field increments.
* `Papers.arxiv_2112_13007.variance_dgff_increment_ge`,
  `Papers.arxiv_2112_13007.variance_dgff_increment_le_two`,
  `Papers.arxiv_2112_13007.variance_dgff_increment_le_three`,
  `Papers.arxiv_2112_13007.not_prop_lem_cov_at_one`: Proposition 3.1 and the $N = 1$
  boundary counterexample.

## Source correspondence

* Section 1.2 (eq. (1.3)--eq. (1.5), `main.tex` lines 204--243):
  `ModeIdx`, `modeVariance`, `modeLaw`, `modeCoordsToField`, `dgffMeasure`,
  `hasLaw_dgff_of_iIndepFun`.
* Section 2.2 (eq. (2.5), `main.tex` lines 392--422, 489--498):
  `zeroSumLebesgueMeasure`, `dgffZeroSumMeasure`, `dgffNormConst`,
  `dgffZeroSumMeasure_eq_withDensity`, `integral_exp_neg_mul_dirichletEnergy`.
* Section 3 & Section 7 (Proposition 3.1, `main.tex` lines 668--682, 1114--1426):
  `variance_dgff_increment_ge`, `variance_dgff_increment_le_two`,
  `variance_dgff_increment_le_three`, `prop_lem_cov_two`, `prop_lem_cov_three`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2112_13007

/-! ### 1. Karhunen--Loève Mode Expansion and DGFF Law -/

section DGFFConstruction

/-- Index set `Fin D × NonzeroMode d N` for the independent Gaussian mode coefficients
`X_k^{(i)}` (`i ∈ {1, ..., D}`, `k ∈ S_N^d \ {0}`). -/
abbrev ModeIdx (d D N : ℕ) : Type :=
  Fin D × NonzeroMode d N

/-- Variance `(2 β λ_k)^{-1}` of each nonzero-mode Gaussian coefficient `X_k^{(i)}`. -/
@[expose] def modeVariance (d N : ℕ) (β : ℝ) (k : NonzeroMode d N) : ℝ≥0 :=
  ((2 * β * eigVal k.1)⁻¹).toNNReal

/-- Definitional unfolding of `modeVariance`. -/
theorem modeVariance_def (d N : ℕ) (β : ℝ) (k : NonzeroMode d N) :
    modeVariance d N β k = ((2 * β * eigVal k.1)⁻¹).toNNReal :=
  rfl

/-- Coercion of `modeVariance` to `ℝ` for `0 < β`. -/
@[simp]
theorem coe_modeVariance_of_pos {d N : ℕ} {β : ℝ} (hβ : 0 < β) (k : NonzeroMode d N) :
    (modeVariance d N β k : ℝ) = (2 * β * eigVal k.1)⁻¹ := by
  rw [modeVariance_def, Real.coe_toNNReal]
  have hk_pos : 0 < eigVal k.1 := eigVal_nonzeroMode_pos k
  positivity

/-- Positivity (non-vanishing) of `modeVariance` for `0 < β`. -/
theorem modeVariance_ne_zero {d N : ℕ} {β : ℝ} (hβ : 0 < β) (k : NonzeroMode d N) :
    modeVariance d N β k ≠ 0 := by
  intro h
  have hv := congrArg NNReal.toReal h
  rw [coe_modeVariance_of_pos hβ k, NNReal.coe_zero] at hv
  have hk_pos : 0 < eigVal k.1 := eigVal_nonzeroMode_pos k
  exact absurd hv (inv_ne_zero (by positivity))

/-- Product Gaussian law `∏_{i, k} N(0, (2 β λ_k)^{-1})` on mode coordinates `ModeIdx d D N → ℝ`. -/
@[expose] def modeLaw (d D N : ℕ) (β : ℝ) : Measure (ModeIdx d D N → ℝ) :=
  Measure.pi fun idx : ModeIdx d D N ↦ gaussianReal 0 (modeVariance d N β idx.2)

/-- Definitional unfolding of `modeLaw`. -/
theorem modeLaw_def (d D N : ℕ) (β : ℝ) :
    modeLaw d D N β =
      Measure.pi fun idx : ModeIdx d D N ↦ gaussianReal 0 (modeVariance d N β idx.2) :=
  rfl

instance isProbabilityMeasure_modeLaw (d D N : ℕ) (β : ℝ) :
    IsProbabilityMeasure (modeLaw d D N β) := by
  rw [modeLaw_def]
  infer_instance

/-- Synthesize a vector-valued field `u : S_N^d → ℝ^D` from mode coordinates
`x : ModeIdx d D N → ℝ` via `u^{(i)}(z) = ∑_{k ≠ 0} x_k^{(i)} φ_k(z)` (eq. (1.3)). -/
@[expose] def modeCoordsToField {d D N : ℕ} (x : ModeIdx d D N → ℝ) : FieldSpace d D N :=
  fun z ↦ WithLp.toLp 2 fun i : Fin D ↦ ∑ k : NonzeroMode d N, x (i, k) * eigMode k.1 z

/-- Definitional unfolding of `modeCoordsToField`. -/
theorem modeCoordsToField_def {d D N : ℕ} (x : ModeIdx d D N → ℝ) :
    modeCoordsToField x =
      fun z ↦ WithLp.toLp 2 fun i : Fin D ↦ ∑ k : NonzeroMode d N, x (i, k) * eigMode k.1 z :=
  rfl

/-- Componentwise evaluation of `modeCoordsToField`. -/
@[simp, grind =]
theorem modeCoordsToField_apply {d D N : ℕ} (x : ModeIdx d D N → ℝ) (z : CubePoint d N)
    (i : Fin D) :
    (modeCoordsToField x z).ofLp i = ∑ k : NonzeroMode d N, x (i, k) * eigMode k.1 z :=
  rfl

/-- `modeCoordsToField` agrees with `modeSynthesisField` applied to the `ℝ^D`-valued mode
vectors. -/
theorem modeCoordsToField_eq_modeSynthesisField {d D N : ℕ} (x : ModeIdx d D N → ℝ) :
    modeCoordsToField x =
      modeSynthesisField
        (fun k : NonzeroMode d N ↦ WithLp.toLp 2 (fun i : Fin D ↦ x (i, k))) := by
  ext z i
  rw [modeCoordsToField_apply, modeSynthesisField_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Every synthesized DGFF realization has zero total sum: `∑_{z ∈ S_N^d} u(z) = 0`. -/
theorem sum_modeCoordsToField_eq_zero {d D N : ℕ} (x : ModeIdx d D N → ℝ) :
    ∑ z : CubePoint d N, modeCoordsToField x z = 0 := by
  rw [modeCoordsToField_eq_modeSynthesisField]
  exact (mem_zeroSumSubspace_iff _).mp
    (toLp_modeSynthesisField_mem_zeroSumSubspace
      (fun k : NonzeroMode d N ↦ WithLp.toLp 2 (fun i : Fin D ↦ x (i, k))))

/-- Dirichlet energy of `modeCoordsToField x`:
`H(u) = ∑_{i, k} λ_k (x_k^{(i)})^2`. -/
theorem dirichletEnergy_modeCoordsToField {d D N : ℕ} (x : ModeIdx d D N → ℝ) :
    dirichletEnergy (modeCoordsToField x) =
      ∑ idx : ModeIdx d D N, eigVal idx.2.1 * x idx ^ 2 := by
  let c : NonzeroMode d N → EuclideanSpace ℝ (Fin D) :=
    fun k ↦ WithLp.toLp 2 (fun i : Fin D ↦ x (i, k))
  rw [modeCoordsToField_eq_modeSynthesisField,
    dirichletEnergy_modeSynthesisField (d := d) (D := D) (N := N) c]
  rw [Fintype.sum_prod_type (f := fun idx : ModeIdx d D N ↦ eigVal idx.2.1 * x idx ^ 2),
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- `ℝ`-linear map `modeCoordsToFieldLinearMap : (ModeIdx d D N → ℝ) →ₗ[ℝ] FieldSpace d D N`. -/
@[expose]
def modeCoordsToFieldLinearMap (d D N : ℕ) : (ModeIdx d D N → ℝ) →ₗ[ℝ] FieldSpace d D N where
  toFun := modeCoordsToField
  map_add' x y := by
    ext z i
    simp only [modeCoordsToField_apply, Pi.add_apply, WithLp.ofLp_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' r x := by
    ext z i
    simp only [modeCoordsToField_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      WithLp.ofLp_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-- Continuous `ℝ`-linear map
`modeCoordsToFieldCLM : (ModeIdx d D N → ℝ) →L[ℝ] FieldSpace d D N`. -/
def modeCoordsToFieldCLM (d D N : ℕ) : (ModeIdx d D N → ℝ) →L[ℝ] FieldSpace d D N :=
  (modeCoordsToFieldLinearMap d D N).toContinuousLinearMap

/-- Continuity of `modeCoordsToField`. -/
theorem continuous_modeCoordsToField (d D N : ℕ) :
    Continuous (modeCoordsToField (d := d) (D := D) (N := N)) :=
  (modeCoordsToFieldCLM d D N).continuous

/-- Measurability of `modeCoordsToField`. -/
theorem measurable_modeCoordsToField (d D N : ℕ) :
    Measurable (modeCoordsToField (d := d) (D := D) (N := N)) :=
  (continuous_modeCoordsToField d D N).measurable

/-- The law `P_{N, d, D, β}` of the `ℝ^D`-valued Neumann DGFF on `FieldSpace d D N`. -/
@[expose] def dgffMeasure (d D N : ℕ) (β : ℝ) : Measure (FieldSpace d D N) :=
  (modeLaw d D N β).map modeCoordsToField

/-- Definitional unfolding of `dgffMeasure`. -/
theorem dgffMeasure_def (d D N : ℕ) (β : ℝ) :
    dgffMeasure d D N β = (modeLaw d D N β).map modeCoordsToField :=
  rfl

instance isProbabilityMeasure_dgffMeasure (d D N : ℕ) (β : ℝ) :
    IsProbabilityMeasure (dgffMeasure d D N β) where
  measure_univ := by
    rw [dgffMeasure_def, Measure.map_apply (measurable_modeCoordsToField d D N) MeasurableSet.univ]
    simp

/-- Map from mode coordinates into the zero-sum subspace `zeroSumSubspace d D N`. -/
def modeCoordsToZeroSum (d D N : ℕ) (x : ModeIdx d D N → ℝ) : zeroSumSubspace d D N :=
  ⟨WithLp.toLp 2 (modeCoordsToField x),
    (mem_zeroSumSubspace_iff _).mpr (sum_modeCoordsToField_eq_zero x)⟩

/-- `ℝ`-linear equivalence between `(ModeIdx d D N → ℝ)` and `zeroSumSubspace d D N`. -/
def modeCoordsToZeroSumLinearEquiv (d D N : ℕ) :
    (ModeIdx d D N → ℝ) ≃ₗ[ℝ] zeroSumSubspace d D N :=
  { toFun := modeCoordsToZeroSum d D N
    invFun := fun u idx ↦ (modeCoeff (WithLp.ofLp u.1) idx.2.1).ofLp idx.1
    map_add' := fun x y ↦ by
      refine Subtype.ext (PiLp.ext fun z ↦ PiLp.ext fun i ↦ ?_)
      change (modeCoordsToField (x + y) z).ofLp i =
        (modeCoordsToField x z).ofLp i + (modeCoordsToField y z).ofLp i
      simp only [modeCoordsToField_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    map_smul' := fun r x ↦ by
      refine Subtype.ext (PiLp.ext fun z ↦ PiLp.ext fun i ↦ ?_)
      change (modeCoordsToField (r • x) z).ofLp i = r * (modeCoordsToField x z).ofLp i
      simp only [modeCoordsToField_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [mul_assoc, ← Finset.mul_sum]
    left_inv := fun x ↦ by
      ext ⟨i, k⟩
      change (modeCoeff (modeCoordsToField x) k.1).ofLp i = x (i, k)
      rw [modeCoordsToField_eq_modeSynthesisField, modeCoeff_modeSynthesisField_nonzero]
    right_inv := fun u ↦ by
      let c : ModeCoordSpace d D N :=
        WithLp.toLp 2 (fun k : NonzeroMode d N ↦ modeCoeff (WithLp.ofLp u.1) k.1)
      have heq :
          modeCoordsToZeroSum d D N
            (fun idx ↦ (modeCoeff (WithLp.ofLp u.1) idx.2.1).ofLp idx.1) =
          modeSynthesisEquiv d D N c := by
        refine Subtype.ext (PiLp.ext fun z ↦ ?_)
        change modeCoordsToField (fun idx ↦ (modeCoeff (WithLp.ofLp u.1) idx.2.1).ofLp idx.1) z =
          modeSynthesisField (WithLp.ofLp c) z
        rw [modeCoordsToField_eq_modeSynthesisField]
      rw [heq]
      exact (modeSynthesisEquiv d D N).right_inv u }

/-- Measurable equivalence `(ModeIdx d D N → ℝ) ≃ᵐ zeroSumSubspace d D N`. -/
def modeCoordsToZeroSumMeasEquiv (d D N : ℕ) :
    (ModeIdx d D N → ℝ) ≃ᵐ zeroSumSubspace d D N :=
  let e := modeCoordsToZeroSumLinearEquiv d D N
  ({ toEquiv := e.toEquiv
     continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
     continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional } :
    (ModeIdx d D N → ℝ) ≃ₜ zeroSumSubspace d D N).toMeasurableEquiv

/-- Canonical Lebesgue measure `μ_{N,d,D}` on the zero-sum subspace `zeroSumSubspace d D N`
induced by the orthonormal eigenbasis (`Section 2.2`). -/
def zeroSumLebesgueMeasure (d D N : ℕ) : Measure (zeroSumSubspace d D N) :=
  (MeasureTheory.volume : Measure (ModeIdx d D N → ℝ)).map (modeCoordsToZeroSumMeasEquiv d D N)

/-- The DGFF probability measure on the zero-sum subspace `zeroSumSubspace d D N`. -/
def dgffZeroSumMeasure (d D N : ℕ) (β : ℝ) : Measure (zeroSumSubspace d D N) :=
  (modeLaw d D N β).map (modeCoordsToZeroSumMeasEquiv d D N)

/-- Any collection `(X_k^{(i)})` of independent centered Gaussian variables with variances
`(2 β λ_k)^{-1}` on an ambient probability space `(Ω, P)` synthesizes a DGFF realization
eq. (1.3)--eq. (1.4) with law `dgffMeasure d D N β`. -/
theorem hasLaw_dgff_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d D N : ℕ} {β : ℝ} {X : ModeIdx d D N → Ω → ℝ}
    (hX_law : ∀ idx : ModeIdx d D N,
      HasLaw (X idx) (gaussianReal 0 (modeVariance d N β idx.2)) P)
    (hX_indep : iIndepFun X P) :
    HasLaw (fun ω ↦ modeCoordsToField (fun idx ↦ X idx ω)) (dgffMeasure d D N β) P where
  aemeasurable :=
    (measurable_modeCoordsToField d D N).comp_aemeasurable
      (AEMeasurable.of_eval fun idx ↦ (hX_law idx).aemeasurable)
  map_eq := by
    have hpi : P.map (fun ω idx ↦ X idx ω) = modeLaw d D N β := by
      rw [hX_indep.map_fun_eq_pi_map fun idx ↦ (hX_law idx).aemeasurable, modeLaw_def]
      congr 1
      funext idx
      exact (hX_law idx).map_eq
    have hcomp :
        (fun ω ↦ modeCoordsToField (fun idx ↦ X idx ω)) =
          modeCoordsToField ∘ (fun ω idx ↦ X idx ω) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable
      (measurable_modeCoordsToField d D N).aemeasurable
      (AEMeasurable.of_eval fun idx ↦ (hX_law idx).aemeasurable), hpi, dgffMeasure_def]

end DGFFConstruction

/-! ### 2. Joint Gaussian Density Formula on the Zero-Sum Subspace -/

section JointDensity

/-- Normalizing constant `C_{N, β, d, D} = ∏_{i, k} √(2 π (2 β λ_k)^{-1})` (eq. (2.5)). -/
@[expose] def dgffNormConst (d D N : ℕ) (β : ℝ) : ℝ :=
  ∏ idx : ModeIdx d D N, Real.sqrt (2 * Real.pi * (modeVariance d N β idx.2 : ℝ))

/-- Definitional unfolding of `dgffNormConst`. -/
theorem dgffNormConst_def (d D N : ℕ) (β : ℝ) :
    dgffNormConst d D N β =
      ∏ idx : ModeIdx d D N, Real.sqrt (2 * Real.pi * (modeVariance d N β idx.2 : ℝ)) :=
  rfl

/-- Positivity of `dgffNormConst` for `0 < β`. -/
theorem dgffNormConst_pos {d D N : ℕ} {β : ℝ} (hβ : 0 < β) :
    0 < dgffNormConst d D N β := by
  rw [dgffNormConst]
  refine Finset.prod_pos fun idx _ ↦ ?_
  rw [coe_modeVariance_of_pos hβ idx.2]
  have hk_pos : 0 < eigVal idx.2.1 := eigVal_nonzeroMode_pos idx.2
  positivity

/-- Closed-form product representation of `dgffNormConst`:
`C_{N, β, d, D} = ∏_{k ≠ 0} (√(π / (β λ_k)))^D` (eq. (2.5)). -/
theorem dgffNormConst_eq_prod {d D N : ℕ} {β : ℝ} (hβ : 0 < β) :
    dgffNormConst d D N β =
      ∏ k : NonzeroMode d N, (Real.sqrt (Real.pi / (β * eigVal k.1))) ^ D := by
  rw [dgffNormConst, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin D)),
      Real.sqrt (2 * Real.pi * (modeVariance d N β k : ℝ)) =
        Real.sqrt (Real.pi / (β * eigVal k.1)) := fun _ _ ↦ by
    rw [coe_modeVariance_of_pos hβ k]
    congr 1
    have hk_ne : eigVal k.1 ≠ 0 := (eigVal_nonzeroMode_pos k).ne'
    field_simp [hβ.ne', hk_ne]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Joint Gaussian density of `modeLaw d D N β` with respect to Lebesgue measure on
`ModeIdx d D N → ℝ` (eq. (1.5)). -/
theorem modeLaw_eq_withDensity {d D N : ℕ} {β : ℝ} (hβ : 0 < β) :
    modeLaw d D N β =
      (MeasureTheory.volume : Measure (ModeIdx d D N → ℝ)).withDensity (fun x ↦
        ENNReal.ofReal ((dgffNormConst d D N β)⁻¹ *
          Real.exp (-β * dirichletEnergy (modeCoordsToField x)))) := by
  let f : ModeIdx d D N → ℝ → ℝ≥0∞ := fun idx ↦ gaussianPDF 0 (modeVariance d N β idx.2)
  have hf_meas : ∀ idx : ModeIdx d D N, Measurable (f idx) :=
    fun idx ↦ measurable_gaussianPDF 0 (modeVariance d N β idx.2)
  have hpi :
      modeLaw d D N β =
        Measure.pi fun idx : ModeIdx d D N ↦ MeasureTheory.volume.withDensity (f idx) := by
    rw [modeLaw_def]
    congr 1
    funext idx
    exact gaussianReal_of_var_ne_zero 0 (modeVariance_ne_zero hβ idx.2)
  have hsf : ∀ idx : ModeIdx d D N, SigmaFinite (MeasureTheory.volume.withDensity (f idx)) :=
    fun idx ↦ by
      rw [← gaussianReal_of_var_ne_zero 0 (modeVariance_ne_zero hβ idx.2)]
      infer_instance
  rw [hpi, MeasureTheory.volume_pi,
    TauCeti.pi_withDensity (fun _ ↦ (MeasureTheory.volume : Measure ℝ)) hf_meas]
  congr 1
  funext x
  have hprod :
      (∏ idx : ModeIdx d D N, f idx (x idx)) =
        ENNReal.ofReal (∏ idx : ModeIdx d D N,
          gaussianPDFReal 0 (modeVariance d N β idx.2) (x idx)) := by
    simp_rw [f, gaussianPDF_def]
    exact (ENNReal.ofReal_prod_of_nonneg fun idx _ ↦ gaussianPDFReal_nonneg _ _ _).symm
  rw [hprod]
  congr 1
  simp_rw [gaussianPDFReal_def, sub_zero, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    ← Real.exp_sum]
  congr 1
  rw [dirichletEnergy_modeCoordsToField,
    Finset.mul_sum (s := (Finset.univ : Finset (ModeIdx d D N)))]
  congr 2
  funext idx
  rw [coe_modeVariance_of_pos hβ idx.2]
  have hk_ne : eigVal idx.2.1 ≠ 0 := (eigVal_nonzeroMode_pos idx.2).ne'
  field_simp [hβ.ne', hk_ne]

private lemma continuous_dirichletEnergy (d D N : ℕ) :
    Continuous (dirichletEnergy (d := d) (D := D) (N := N)) := by
  have hcoeff : ∀ k : NonzeroMode d N, Continuous (fun f : FieldSpace d D N ↦ modeCoeff f k.1) :=
    fun k ↦
      ({ toFun := fun f ↦ modeCoeff f k.1
         map_add' := fun f g ↦ by
           simp only [modeCoeff_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]
         map_smul' := fun r f ↦ by
           simp only [modeCoeff_def, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
           refine Finset.sum_congr rfl fun x _ ↦ smul_comm _ _ _ } :
        FieldSpace d D N →ₗ[ℝ] EuclideanSpace ℝ (Fin D)).continuous_of_finiteDimensional
  have heq :
      (dirichletEnergy (d := d) (D := D) (N := N)) =
        fun f ↦ ∑ k : NonzeroMode d N, eigVal k.1 * ‖modeCoeff f k.1‖ ^ 2 := by
    ext f
    exact dirichletEnergy_eq_sum_eigVal f
  rw [heq]
  exact Finset.induction_on Finset.univ (by simp [continuous_const]) fun k s _ ih ↦ by
    simp only [Finset.sum_insert ‹k ∉ s›]
    exact (continuous_const.mul ((hcoeff k).norm.pow 2)).add ih

/-- Normalization integral (eq. (2.5)):
`∫ exp(-β H(u(x))) dx = C_{N, β, d, D}`. -/
theorem integral_exp_neg_mul_dirichletEnergy {d D N : ℕ} {β : ℝ} (hβ : 0 < β) :
    ∫ x : ModeIdx d D N → ℝ, Real.exp (-β * dirichletEnergy (modeCoordsToField x)) =
      dgffNormConst d D N β := by
  have hc_pos : 0 < dgffNormConst d D N β := dgffNormConst_pos hβ
  have hmeas : AEMeasurable
      (fun x : ModeIdx d D N → ℝ ↦
        (dgffNormConst d D N β)⁻¹ * Real.exp (-β * dirichletEnergy (modeCoordsToField x)))
      MeasureTheory.volume := by
    refine AEMeasurable.const_mul ?_ _
    exact (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_dirichletEnergy d D N).comp
        (continuous_modeCoordsToField d D N)))).aemeasurable
  have hnn : 0 ≤ᵐ[MeasureTheory.volume]
      fun x : ModeIdx d D N → ℝ ↦
        (dgffNormConst d D N β)⁻¹ * Real.exp (-β * dirichletEnergy (modeCoordsToField x)) :=
    Filter.Eventually.of_forall fun _ ↦ by positivity
  have hint1 :
      ∫ _ : ModeIdx d D N → ℝ, (1 : ℝ) ∂(modeLaw d D N β) = 1 := by
    simp
  rw [modeLaw_eq_withDensity hβ, TauCeti.Probability.integral_withDensity_ofReal hmeas hnn] at hint1
  simp only [smul_eq_mul, mul_one] at hint1
  rw [integral_const_mul] at hint1
  exact ((inv_mul_eq_one₀ hc_pos.ne').mp hint1).symm

/-- Joint Gaussian density on the zero-sum subspace `\mathbf{V}_{N,d}` (eq. (1.5)):
`d P_{N,d,D,β} / d μ_{N,d,D}(u) = C_{N,β,d,D}^{-1} exp(-β H(u))`. -/
theorem dgffZeroSumMeasure_eq_withDensity {d D N : ℕ} {β : ℝ} (hβ : 0 < β) :
    dgffZeroSumMeasure d D N β =
      (zeroSumLebesgueMeasure d D N).withDensity (fun u ↦
        ENNReal.ofReal ((dgffNormConst d D N β)⁻¹ *
          Real.exp (-β * dirichletEnergy (WithLp.ofLp u.1)))) := by
  let e := modeCoordsToZeroSumMeasEquiv d D N
  ext s hs
  rw [dgffZeroSumMeasure, e.measurableEmbedding.map_apply, modeLaw_eq_withDensity hβ,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs, zeroSumLebesgueMeasure,
    ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs,
    lintegral_map_equiv _ e]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : e x ∈ s
  · have hx' : x ∈ e ⁻¹' s := hx
    rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    have hval : WithLp.ofLp (e x).1 = modeCoordsToField x := rfl
    rw [hval]
  · have hx' : x ∉ e ⁻¹' s := hx
    rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

end JointDensity

/-! ### 3. Gaussian Law and Spectral Variance of Linear Combinations and Increments -/

section IncrementVariance

/-- The identity map on `ModeIdx d D N → ℝ` has a Gaussian law under `modeLaw d D N β`. -/
theorem hasGaussianLaw_id_modeLaw (d D N : ℕ) (β : ℝ) :
    HasGaussianLaw (id : (ModeIdx d D N → ℝ) → (ModeIdx d D N → ℝ)) (modeLaw d D N β) := by
  have heval : ∀ idx : ModeIdx d D N,
      HasGaussianLaw (fun x : ModeIdx d D N → ℝ ↦ x idx) (modeLaw d D N β) := fun idx ↦ by
    refine ⟨(measurable_pi_apply idx).aemeasurable, ?_⟩
    rw [modeLaw_def, (measurePreserving_eval _ idx).map_eq]
    infer_instance
  have hindep : iIndepFun (fun idx (x : ModeIdx d D N → ℝ) ↦ x idx) (modeLaw d D N β) := by
    rw [modeLaw_def]
    exact iIndepFun_pi fun idx ↦ aemeasurable_id
  exact hindep.hasGaussianLaw heval

/-- Every linear functional on mode coordinates has a Gaussian law under `modeLaw d D N β`. -/
theorem hasGaussianLaw_linearMap_modeLaw (d D N : ℕ) (β : ℝ)
    (L : (ModeIdx d D N → ℝ) →ₗ[ℝ] ℝ) :
    HasGaussianLaw (fun x : ModeIdx d D N → ℝ ↦ L x) (modeLaw d D N β) :=
  (hasGaussianLaw_id_modeLaw d D N β).map_fun L.toContinuousLinearMap

/-- Variance of any linear combination `∑ idx, c idx * x idx` under `modeLaw d D N β`:
`Var(∑ c_idx X_idx) = ∑ c_idx^2 Var(X_idx)`. -/
theorem variance_sum_modeLaw {d D N : ℕ} {β : ℝ} (c : ModeIdx d D N → ℝ) :
    Var[fun x : ModeIdx d D N → ℝ ↦ ∑ idx : ModeIdx d D N, c idx * x idx; modeLaw d D N β] =
      ∑ idx : ModeIdx d D N, c idx ^ 2 * (modeVariance d N β idx.2 : ℝ) := by
  let Y : ModeIdx d D N → (ModeIdx d D N → ℝ) → ℝ := fun idx x ↦ c idx * x idx
  have heval : ∀ idx : ModeIdx d D N,
      HasGaussianLaw (fun x : ModeIdx d D N → ℝ ↦ x idx) (modeLaw d D N β) := fun idx ↦ by
    refine ⟨(measurable_pi_apply idx).aemeasurable, ?_⟩
    rw [modeLaw_def, (measurePreserving_eval _ idx).map_eq]
    infer_instance
  have hY_gauss : ∀ idx : ModeIdx d D N, HasGaussianLaw (Y idx) (modeLaw d D N β) :=
    fun idx ↦ (heval idx).fun_smul (c idx)
  have hY_memLp : ∀ idx ∈ (Finset.univ : Finset (ModeIdx d D N)),
      MemLp (Y idx) 2 (modeLaw d D N β) :=
    fun idx _ ↦ (hY_gauss idx).memLp_two
  have hindep_eval : iIndepFun (fun idx (x : ModeIdx d D N → ℝ) ↦ x idx) (modeLaw d D N β) := by
    rw [modeLaw_def]
    exact iIndepFun_pi fun idx ↦ aemeasurable_id
  have hindep_Y : iIndepFun Y (modeLaw d D N β) :=
    hindep_eval.comp (fun idx t ↦ c idx * t) (fun idx ↦ measurable_const_mul (c idx))
  have hsum_fn : (fun x : ModeIdx d D N → ℝ ↦ ∑ idx : ModeIdx d D N, c idx * x idx) =
      ∑ idx : ModeIdx d D N, Y idx := by
    ext x
    simp [Y]
  rw [hsum_fn, IndepFun.variance_sum hY_memLp (fun i _ j _ hij ↦ hindep_Y.indepFun hij)]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hmap : (modeLaw d D N β).map (Y idx) =
      gaussianReal 0 (.mk (c idx ^ 2) (sq_nonneg _) * modeVariance d N β idx.2) := by
    have hcomp : Y idx = (fun t : ℝ ↦ c idx * t) ∘ (fun x : ModeIdx d D N → ℝ ↦ x idx) := rfl
    rw [hcomp, ← Measure.map_map (measurable_const_mul (c idx)) (measurable_pi_apply idx),
      modeLaw_def, (measurePreserving_eval _ idx).map_eq, gaussianReal_map_const_mul, mul_zero]
  rw [← variance_id_map (hY_gauss idx).aemeasurable, hmap, variance_id_gaussianReal]
  simp

private lemma measurable_field_coord_sub (d D N : ℕ) (i : Fin D) (z w : CubePoint d N) :
    Measurable (fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i) := by
  have hcoord : ∀ y : CubePoint d N,
      Continuous (fun u : FieldSpace d D N ↦ (u y).ofLp i) := fun y ↦ by
    have heq : (fun u : FieldSpace d D N ↦ (u y).ofLp i) =
        fun u ↦ @inner ℝ (EuclideanSpace ℝ (Fin D)) _ (u y) (EuclideanSpace.single i 1) := by
      ext u
      simp [EuclideanSpace.inner_single_right]
    rw [heq]
    exact (continuous_apply y).inner continuous_const
  exact ((hcoord z).sub (hcoord w)).measurable

/-- Each field increment `u^{(i)}(z) - u^{(i)}(w)` has a Gaussian law under `dgffMeasure`. -/
theorem hasGaussianLaw_dgff_increment (d D N : ℕ) (β : ℝ) (i : Fin D) (z w : CubePoint d N) :
    HasGaussianLaw (fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i)
      (dgffMeasure d D N β) := by
  let L : (ModeIdx d D N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (modeCoordsToField x z).ofLp i - (modeCoordsToField x w).ofLp i
      map_add' := fun x y ↦ by
        simp only [modeCoordsToField_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r x ↦ by
        simp only [modeCoordsToField_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        ring }
  have hL : HasGaussianLaw (fun x ↦ L x) (modeLaw d D N β) :=
    hasGaussianLaw_linearMap_modeLaw d D N β L
  have hmeas := measurable_field_coord_sub d D N i z w
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [dgffMeasure_def, Measure.map_map hmeas (measurable_modeCoordsToField d D N)]
  exact hL.isGaussian_map

/-- Exact spectral variance of a DGFF increment under `dgffMeasure`:
`Var(u^{(i)}(z) - u^{(i)}(w)) = ∑_{k ≠ 0} (φ_k(z) - φ_k(w))^2 / (2 β λ_k)`. -/
theorem variance_dgff_increment_eq_sum {d D N : ℕ} {β : ℝ} (hβ : 0 < β) (i : Fin D)
    (z w : CubePoint d N) :
    Var[fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure d D N β] =
      ∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := by
  let f : FieldSpace d D N → ℝ := fun u ↦ (u z).ofLp i - (u w).ofLp i
  have hf_meas : Measurable f := measurable_field_coord_sub d D N i z w
  rw [dgffMeasure_def, variance_map hf_meas.aemeasurable
    (measurable_modeCoordsToField d D N).aemeasurable]
  let c : ModeIdx d D N → ℝ :=
    fun idx ↦ if idx.1 = i then eigMode idx.2.1 z - eigMode idx.2.1 w else 0
  have hcomp_eq : (f ∘ modeCoordsToField) =
      fun x : ModeIdx d D N → ℝ ↦ ∑ idx : ModeIdx d D N, c idx * x idx := by
    ext x
    simp only [Function.comp_apply, f, modeCoordsToField_apply, ← Finset.sum_sub_distrib,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, ite_true]
      ring
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [c, hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hcomp_eq, variance_sum_modeLaw, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, ite_true, coe_modeVariance_of_pos hβ k, div_eq_mul_inv]
  · intro j _ hji
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [c, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Transfer of `variance_dgff_increment_eq_sum` to any ambient random field `u` with law
`dgffMeasure d D N β`. -/
theorem variance_dgff_increment_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d D N : ℕ} {β : ℝ} (hβ : 0 < β) {u : Ω → FieldSpace d D N}
    (hu : HasLaw u (dgffMeasure d D N β) P) (i : Fin D) (z w : CubePoint d N) :
    Var[fun ω ↦ (u ω z).ofLp i - (u ω w).ofLp i; P] =
      ∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := by
  let f : FieldSpace d D N → ℝ := fun v ↦ (v z).ofLp i - (v w).ofLp i
  have hf_meas : Measurable f := measurable_field_coord_sub d D N i z w
  have h1 : Var[f ∘ u; P] = Var[f; dgffMeasure d D N β] := by
    rw [← hu.map_eq, variance_map hf_meas.aemeasurable hu.aemeasurable]
  exact h1.trans (variance_dgff_increment_eq_sum hβ i z w)

end IncrementVariance

/-! ### 4. Increment Variance Bounds (Proposition 3.1) and `N = 1` Counterexample -/

section PropositionLemCov

/-- Uniform lower bound in Proposition 3.1: for `1 ≤ d`, `0 < β`, and `w ≠ z`,
`(4 d β)^{-1} ≤ Var(u^{(i)}(z) - u^{(i)}(w))`. -/
theorem variance_dgff_increment_ge {d D N : ℕ} (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) (i : Fin D)
    {w z : CubePoint d N} (hwz : w ≠ z) :
    (4 * (d : ℝ))⁻¹ * β⁻¹ ≤
      Var[fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure d D N β] := by
  rw [variance_dgff_increment_eq_sum hβ i z w]
  have hsum_all :
      (∑ k : CubePoint d N, (eigMode k z - eigMode k w) ^ 2) = 2 := by
    have hexp : ∀ k : CubePoint d N,
        (eigMode k z - eigMode k w) ^ 2 =
          eigMode k z * eigMode k z - 2 * (eigMode k z * eigMode k w) +
            eigMode k w * eigMode k w := fun _ ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_eigMode_dual_eq_ite]
    have hzw : z ≠ w := hwz.symm
    simp [hzw]
    norm_num
  have hzero_term :
      (eigMode (CubePoint.zero d N) z - eigMode (CubePoint.zero d N) w) ^ 2 = 0 := by
    rw [eigMode_zero_left, eigMode_zero_left, sub_self, sq, zero_mul]
  have hsum_nz :
      (∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2) = 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k : CubePoint d N ↦ (eigMode k z - eigMode k w) ^ 2)
      (Finset.mem_univ (CubePoint.zero d N))
    rw [hzero_term, zero_add] at hsplit
    rw [← Finset.sum_subtype (Finset.univ.erase (CubePoint.zero d N)) (fun k ↦ by simp)
      (fun k ↦ (eigMode k z - eigMode k w) ^ 2), hsplit, hsum_all]
  have hterm_ge : ∀ k : NonzeroMode d N,
      (eigMode k.1 z - eigMode k.1 w) ^ 2 / (8 * (d : ℝ) * β) ≤
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := fun k ↦ by
    have hk_pos : 0 < eigVal k.1 := eigVal_nonzeroMode_pos k
    have hk_lt : eigVal k.1 < 4 * (d : ℝ) := eigVal_nonzeroMode_lt_four_mul k
    have hden_pos : 0 < 2 * β * eigVal k.1 := by positivity
    have hden_le : 2 * β * eigVal k.1 ≤ 8 * (d : ℝ) * β := by nlinarith
    exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  calc
    (4 * (d : ℝ))⁻¹ * β⁻¹
      = 2 / (8 * (d : ℝ) * β) := by
          field_simp [hd_pos.ne', hβ.ne']
          ring
    _ = (∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2) / (8 * (d : ℝ) * β) := by
          rw [hsum_nz]
    _ = ∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (8 * (d : ℝ) * β) := by
          rw [Finset.sum_div]
    _ ≤ ∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) :=
          Finset.sum_le_sum fun k _ ↦ hterm_ge k

/-- Sup-norm frequency shell index `max_i |k_i|` of a mode `k ∈ S_N^d`. -/
@[expose] def modeMaxFreq {d N : ℕ} (k : CubePoint d N) : ℕ :=
  Finset.univ.sup fun i : Fin d ↦ (k.coord i).1.natAbs

/-- Definitional unfolding of `modeMaxFreq`. -/
theorem modeMaxFreq_def {d N : ℕ} (k : CubePoint d N) :
    modeMaxFreq k = Finset.univ.sup fun i : Fin d ↦ (k.coord i).1.natAbs :=
  rfl

/-- Every nonzero mode `k ∈ S_N^d \ {0}` has `1 ≤ modeMaxFreq k ≤ N`. -/
theorem modeMaxFreq_mem_Icc {d N : ℕ} (k : NonzeroMode d N) :
    modeMaxFreq k.1 ∈ Finset.Icc 1 N := by
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · have hex : ∃ i : Fin d, (k.1.coord i).1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply k.2
      ext i
      exact hall i
    obtain ⟨i, hi⟩ := hex
    have h1 : 1 ≤ (k.1.coord i).1.natAbs := Int.natAbs_pos.mpr hi
    exact h1.trans (Finset.le_sup (f := fun r : Fin d ↦ (k.1.coord r).1.natAbs) (Finset.mem_univ i))
  · refine Finset.sup_le fun i _ ↦ ?_
    obtain ⟨hk1, hk2⟩ := (mem_cube1D_iff N (k.1.coord i).1).mp (k.1.coord i).2
    omega

/-- Eigenvalue lower bound in terms of the shell index:
`4 (modeMaxFreq k)^2 / (2 N + 1)^2 ≤ λ_k`. -/
theorem eigVal_ge_four_mul_modeMaxFreq_sq_div {d N : ℕ} (k : NonzeroMode d N) :
    4 * (modeMaxFreq k.1 : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 ≤ eigVal k.1 := by
  have hm_pos : 1 ≤ modeMaxFreq k.1 := (Finset.mem_Icc.mp (modeMaxFreq_mem_Icc k)).1
  have hd_pos : 0 < d := by
    by_contra hd0
    have h0 : d = 0 := by omega
    subst h0
    exact k.2 (Subsingleton.elim _ _)
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin d ↦ (k.1.coord i).1.natAbs)
  have hsq_eq : ((k.1.coord i₀).1 : ℝ) ^ 2 = (modeMaxFreq k.1 : ℝ) ^ 2 := by
    rw [modeMaxFreq_def, hi₀]
    have hsq : ((k.1.coord i₀).1) ^ 2 = (((k.1.coord i₀).1.natAbs : ℤ)) ^ 2 :=
      (Int.natAbs_sq _).symm
    have hsq_r : (((k.1.coord i₀).1) ^ 2 : ℝ) = ((((k.1.coord i₀).1.natAbs : ℤ)) ^ 2 : ℝ) := by
      exact_mod_cast hsq
    simp
  calc
    4 * (modeMaxFreq k.1 : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2
      = 4 * ((k.1.coord i₀).1 : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2 := by rw [hsq_eq]
    _ ≤ eigVal1D N (k.1.coord i₀) := eigVal1D_ge_four_mul_sq_div N (k.1.coord i₀)
    _ ≤ ∑ i : Fin d, eigVal1D N (k.1.coord i) :=
        Finset.single_le_sum (fun i _ ↦ eigVal1D_nonneg N (k.1.coord i)) (Finset.mem_univ i₀)
    _ = eigVal k.1 := rfl

/-- Pointwise squared increment bound on `eigMode`:
`(φ_k(z) - φ_k(w))^2 ≤ 4 (2 / (2 N + 1))^d`. -/
private lemma eigMode_sub_sq_le {d N : ℕ} (k : CubePoint d N) (z w : CubePoint d N) :
    (eigMode k z - eigMode k w) ^ 2 ≤ 4 * (2 / (2 * (N : ℝ) + 1)) ^ d := by
  have hpt : ∀ x : CubePoint d N, eigMode k x ^ 2 ≤ (2 / (2 * (N : ℝ) + 1)) ^ d := fun x ↦ by
    rw [eigMode_def, ← Finset.prod_pow]
    have hterm : ∀ i : Fin d, eigMode1D N (k.coord i) (x.coord i) ^ 2 ≤
        2 / (2 * (N : ℝ) + 1) := fun i ↦ by
      have habs := abs_eigMode1D_le N (k.coord i) (x.coord i)
      have hsq : |eigMode1D N (k.coord i) (x.coord i)| ^ 2 ≤
          (Real.sqrt (2 / (2 * (N : ℝ) + 1))) ^ 2 := by
        nlinarith [abs_nonneg (eigMode1D N (k.coord i) (x.coord i))]
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hprod :
        (∏ i : Fin d, eigMode1D N (k.coord i) (x.coord i) ^ 2) ≤
          ∏ _i : Fin d, (2 / (2 * (N : ℝ) + 1)) := by
      refine Finset.induction_on Finset.univ (by simp) fun i s hi ih ↦ ?_
      simp only [Finset.prod_insert hi]
      exact mul_le_mul (hterm i) ih (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    exact hprod.trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have hzw : (eigMode k z - eigMode k w) ^ 2 ≤ 2 * (eigMode k z ^ 2 + eigMode k w ^ 2) := by
    nlinarith [sq_nonneg (eigMode k z + eigMode k w)]
  linarith [hpt z, hpt w]

/-- Cardinality of the frequency shell `{k ∈ NonzeroMode d N | modeMaxFreq k = m}` is at most
`2 d (2 m + 1)^{d - 1}` for `1 ≤ m`. -/
private lemma card_modeMaxFreq_eq_le (d N m : ℕ) (hm : 1 ≤ m) :
    (Finset.univ.filter fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m).card ≤
      2 * d * (2 * m + 1) ^ (d - 1) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · have hemp :
        (Finset.univ.filter fun k : NonzeroMode 0 N ↦ modeMaxFreq k.1 = m) = ∅ := by
      ext k
      exact absurd (Subsingleton.elim k.1 (CubePoint.zero 0 N)) k.2
    rw [hemp, Finset.card_empty]
    simp
  · let B : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
    have hB_card : Fintype.card {z : ℤ // z ∈ B} = 2 * m + 1 := by
      rw [Fintype.card_coe]
      dsimp [B]
      rw [Int.card_Icc]
      omega
    let embed : (i₀ : Fin d) → Bool → ({r : Fin d // r ≠ i₀} → {z : ℤ // z ∈ B}) → (Fin d → ℤ) :=
      fun i₀ b g r ↦ if hr : r = i₀ then (if b then (m : ℤ) else -(m : ℤ)) else (g ⟨r, hr⟩).1
    have hembed_inj : ∀ (i₀ : Fin d) (b : Bool), Function.Injective (embed i₀ b) := by
      intro i₀ b g₁ g₂ heq
      ext ⟨r, hr⟩
      have hval := congrFun heq r
      dsimp [embed] at hval
      rw [dite_eq_right hr, dite_eq_right hr] at hval
      exact hval
    have hcard_other : ∀ i₀ : Fin d, Fintype.card {r : Fin d // r ≠ i₀} = d - 1 := by
      intro i₀
      rw [← Finset.card_univ]
      have hsub :
          (Finset.univ : Finset {r : Fin d // r ≠ i₀}).map
            ⟨Subtype.val, Subtype.val_injective⟩ = Finset.univ.erase i₀ := by
        ext r
        simp
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hsub,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    let unionFibers : Finset (Fin d → ℤ) :=
      Finset.univ.biUnion fun p : Fin d × Bool ↦ Finset.univ.image (embed p.1 p.2)
    have hunion_card : unionFibers.card ≤ 2 * d * (2 * m + 1) ^ (d - 1) := by
      calc
        unionFibers.card
          ≤ ∑ p : Fin d × Bool, (Finset.univ.image (embed p.1 p.2)).card :=
            Finset.card_biUnion_le
        _ = ∑ p : Fin d × Bool, (2 * m + 1) ^ (d - 1) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [Finset.card_image_of_injective _ (hembed_inj p.1 p.2), Finset.card_univ,
              Fintype.card_fun, hB_card, hcard_other p.1]
        _ = 2 * d * (2 * m + 1) ^ (d - 1) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_bool, smul_eq_mul]
            ring
    let S := Finset.univ.filter fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m
    have hS_inj : Function.Injective (fun k : NonzeroMode d N ↦ k.1.1) :=
      fun k₁ k₂ h ↦ Subtype.ext (Subtype.ext h)
    have hS_sub : S.image (fun k : NonzeroMode d N ↦ k.1.1) ⊆ unionFibers := by
      intro x hx
      obtain ⟨k, hkS, rfl⟩ := Finset.mem_image.mp hx
      have hm_eq : modeMaxFreq k.1 = m := (Finset.mem_filter.mp hkS).2
      have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
        ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, Finset.mem_univ _⟩
      obtain ⟨i₀, _, hi₀⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hne (fun i : Fin d ↦ (k.1.coord i).1.natAbs)
      have habs_m : (k.1.coord i₀).1.natAbs = m := by
        rw [← hm_eq, modeMaxFreq_def, hi₀]
      let b : Bool := decide ((k.1.coord i₀).1 = (m : ℤ))
      let g : {r : Fin d // r ≠ i₀} → {z : ℤ // z ∈ B} := fun r ↦
        ⟨(k.1.coord r.1).1, by
          have hle : (k.1.coord r.1).1.natAbs ≤ m := by
            rw [← hm_eq]
            exact Finset.le_sup (f := fun i : Fin d ↦ (k.1.coord i).1.natAbs)
              (Finset.mem_univ r.1)
          have hcoord_eq : (k.1.coord r.1).1 = k.1.1 r.1 := rfl
          dsimp [B]
          rw [Finset.mem_Icc]
          omega⟩
      refine Finset.mem_biUnion.mpr
        ⟨(i₀, b), Finset.mem_univ _, Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩⟩
      ext r
      dsimp [embed, g]
      by_cases hri : r = i₀
      · subst hri
        rw [ite_eq_left rfl]
        by_cases hpos : (k.1.coord r).1 = (m : ℤ)
        · have hb : b = true := decide_eq_true hpos
          rw [ite_eq_left hb]
          exact hpos.symm
        · have hb : b = false := decide_eq_false hpos
          rw [ite_eq_right (by simp [hb])]
          have hcoord : (k.1.coord r).1 = k.1.1 r := rfl
          omega
      · rw [ite_eq_right hri]
    calc
      S.card = (S.image (fun k : NonzeroMode d N ↦ k.1.1)).card :=
        (Finset.card_image_of_injective _ hS_inj).symm
      _ ≤ unionFibers.card := Finset.card_le_card hS_sub
      _ ≤ 2 * d * (2 * m + 1) ^ (d - 1) := hunion_card

/-- Harmonic sum bound: `∑_{m = 1}^N 1 / m ≤ 1 + log N`. -/
private lemma sum_inv_Icc_le_one_add_log (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · rcases eq_or_ne N 1 with rfl | hN1
    · simp
    · have hN2 : 2 ≤ N := by omega
      have hsplit :
          (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) =
            1 + ∑ m ∈ Finset.Icc 2 N, (1 : ℝ) / (m : ℝ) := by
        have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        have hnot : (1 : ℕ) ∉ Finset.Icc 2 N := by simp
        rw [h1, Finset.sum_insert hnot]
        norm_num
      have hterm : ∀ m ∈ Finset.Icc 2 N,
          (1 : ℝ) / (m : ℝ) ≤ Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ) := by
        intro m hm
        have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1_eq : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
          rw [hm1_eq]
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        have hratio_pos : 0 < (m : ℝ) / ((m - 1 : ℕ) : ℝ) := div_pos hm_pos hm1_pos
        have hlog := Real.one_sub_inv_le_log_of_pos hratio_pos
        rw [Real.log_div hm_pos.ne' hm1_pos.ne', inv_div] at hlog
        have halg : 1 - ((m - 1 : ℕ) : ℝ) / (m : ℝ) = (1 : ℝ) / (m : ℝ) := by
          rw [hm1_eq]
          field_simp [hm_pos.ne']
          ring
        linarith
      have htel :
          (∑ m ∈ Finset.Icc 2 N, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ))) =
            Real.log (N : ℝ) := by
        have hbij :
            (∑ m ∈ Finset.Icc 2 N, (Real.log (m : ℝ) - Real.log ((m - 1 : ℕ) : ℝ))) =
              ∑ r ∈ Finset.range (N - 1),
                (Real.log (((r + 1) + 1 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun m _ ↦ m - 2) ?_ ?_ ?_ ?_
          · intro m hm; rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega
          · intro m₁ hm₁ m₂ hm₂ h; rw [Finset.mem_Icc] at hm₁ hm₂; omega
          · intro r hr; rw [Finset.mem_range] at hr
            exact ⟨r + 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; rw [Finset.mem_Icc] at hm
            have h1 : m - 2 + 1 + 1 = m := by omega
            have h2 : m - 2 + 1 = m - 1 := by omega
            rw [h1, h2]
        rw [hbij, Finset.sum_range_sub (fun r : ℕ ↦ Real.log ((r + 1 : ℕ) : ℝ)) (N - 1)]
        have hN_eq : N - 1 + 1 = N := by omega
        rw [hN_eq]
        simp
      rw [hsplit]
      linarith [Finset.sum_le_sum hterm]

/-- Elementary lower bound `1 / 2 ≤ log N` for `2 ≤ N`. -/
private lemma half_le_log_of_two_le {N : ℕ} (hN : 2 ≤ N) : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) := by
  have hexp_neg : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    linarith
  have hexp_le : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
    have hprod : Real.exp ((1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add, show (1 : ℝ) / 2 + -(1 / 2 : ℝ) = 0 by ring, Real.exp_zero]
    have hpos : 0 < Real.exp ((1 : ℝ) / 2) := Real.exp_pos _
    nlinarith
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    rw [← Real.log_exp ((1 : ℝ) / 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact hlog2.trans (Real.log_le_log (by norm_num) h2N)

/-- Sharp `O(β^{-1} log N)` upper bound on the `d = 2` increment variance for `N ≥ 2`:
`Var(u^{(i)}(z) - u^{(i)}(w)) ≤ 72 β^{-1} log N`. -/
theorem variance_dgff_increment_le_two_log {D N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β)
    (i : Fin D) (w z : CubePoint 2 N) :
    Var[fun u : FieldSpace 2 D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure 2 D N β] ≤
      72 * β⁻¹ * Real.log (N : ℝ) := by
  rw [variance_dgff_increment_eq_sum hβ i z w]
  have hpart :
      (∑ k : NonzeroMode 2 N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)) =
        ∑ m ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m),
            (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨modeMaxFreq k.1, modeMaxFreq_mem_Icc k, rfl⟩
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
      rw [Finset.mem_filter] at hk₁ hk₂
      exact hk₁.2.symm.trans hk₂.2
  have hshell : ∀ m ∈ Finset.Icc 1 N,
      (∑ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)) ≤
      24 * β⁻¹ * ((1 : ℝ) / (m : ℝ)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hM_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
    have hsingle : ∀ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) ≤
          2 * β⁻¹ * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
      intro k hk
      have hkm : modeMaxFreq k.1 = m := (Finset.mem_filter.mp hk).2
      have hnum := eigMode_sub_sq_le k.1 z w
      have hden := eigVal_ge_four_mul_modeMaxFreq_sq_div k
      rw [hkm] at hden
      have hden_pos : 0 < 2 * β * (4 * (m : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2) := by positivity
      calc
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)
          ≤ (4 * (2 / (2 * (N : ℝ) + 1)) ^ 2) /
              (2 * β * (4 * (m : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2)) :=
            div_le_div₀ (by positivity) hnum hden_pos
              (mul_le_mul_of_nonneg_left hden (by positivity))
        _ = 2 * β⁻¹ * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
            field_simp [hβ.ne', hm_pos.ne', hM_pos.ne']
    have hcard_nat := card_modeMaxFreq_eq_le 2 N m hm1
    have hcard_real :
        ((Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m)).card : ℝ) ≤
          12 * (m : ℝ) := by
      have hc : ((Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m)).card : ℝ) ≤
          ((2 * 2 * (2 * m + 1) ^ (2 - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      simp only [Nat.reduceSubDiff, pow_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add,
        Nat.cast_one] at hc
      linarith
    calc
      (∑ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1))
        ≤ ∑ _k ∈ Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m),
            (2 * β⁻¹ * ((1 : ℝ) / ((m : ℝ) ^ 2))) := Finset.sum_le_sum hsingle
      _ = ((Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m)).card : ℝ) *
            (2 * β⁻¹ * ((1 : ℝ) / ((m : ℝ) ^ 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (12 * (m : ℝ)) * (2 * β⁻¹ * ((1 : ℝ) / ((m : ℝ) ^ 2))) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = 24 * β⁻¹ * ((1 : ℝ) / (m : ℝ)) := by
          field_simp [hm_pos.ne']
          ring
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) := half_le_log_of_two_le hN
  have hlog_lin : 1 + Real.log (N : ℝ) ≤ 3 * Real.log (N : ℝ) := by linarith
  calc
    (∑ k : NonzeroMode 2 N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1))
      = ∑ m ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 N ↦ modeMaxFreq k.1 = m),
            (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := hpart
    _ ≤ ∑ m ∈ Finset.Icc 1 N, 24 * β⁻¹ * ((1 : ℝ) / (m : ℝ)) := Finset.sum_le_sum hshell
    _ = 24 * β⁻¹ * ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ 24 * β⁻¹ * (1 + Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_Icc_le_one_add_log N) (by positivity)
    _ ≤ 24 * β⁻¹ * (3 * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_lin (by positivity)
    _ = 72 * β⁻¹ * Real.log (N : ℝ) := by ring

/-- Upper bound in Proposition 3.1(i) for `d = 2` and `N ≥ 2`:
`Var(u^{(i)}(z) - u^{(i)}(w)) ≤ 144 β^{-1} (log N)^2`. -/
theorem variance_dgff_increment_le_two {D N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) (i : Fin D)
    (w z : CubePoint 2 N) :
    Var[fun u : FieldSpace 2 D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure 2 D N β] ≤
      144 * β⁻¹ * (Real.log (N : ℝ)) ^ 2 := by
  have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (N : ℝ) := half_le_log_of_two_le hN
  have hlog_sq : Real.log (N : ℝ) ≤ 2 * (Real.log (N : ℝ)) ^ 2 := by nlinarith
  have hmul : 72 * β⁻¹ * Real.log (N : ℝ) ≤ 72 * β⁻¹ * (2 * (Real.log (N : ℝ)) ^ 2) :=
    mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  exact (variance_dgff_increment_le_two_log hN hβ i w z).trans (by linarith)

/-- Repaired `d = 2` upper bound valid for all `N ≥ 1` using `max ((log N)^2) 1`. -/
theorem variance_dgff_increment_le_two_of_one_le {D N : ℕ} (hN : 1 ≤ N) {β : ℝ} (hβ : 0 < β)
    (i : Fin D) (w z : CubePoint 2 N) :
    Var[fun u : FieldSpace 2 D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure 2 D N β] ≤
      144 * β⁻¹ * max ((Real.log (N : ℝ)) ^ 2) 1 := by
  rcases eq_or_ne N 1 with rfl | hN1
  · rw [variance_dgff_increment_eq_sum hβ i z w]
    have hpart :
        (∑ k : NonzeroMode 2 1, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)) =
          ∑ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 1 ↦ modeMaxFreq k.1 = 1),
            (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := by
      congr 1
    rw [hpart]
    have hsingle : ∀ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 1 ↦ modeMaxFreq k.1 = 1),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) ≤ 2 * β⁻¹ := by
      intro k hk
      have hkm : modeMaxFreq k.1 = 1 := (Finset.mem_filter.mp hk).2
      have hnum := eigMode_sub_sq_le k.1 z w
      have hden := eigVal_ge_four_mul_modeMaxFreq_sq_div k
      rw [hkm] at hden
      have hden_pos : 0 < 2 * β * (4 * ((1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℕ) : ℝ) + 1) ^ 2) := by
        positivity
      calc
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)
          ≤ (4 * (2 / (2 * ((1 : ℕ) : ℝ) + 1)) ^ 2) /
              (2 * β * (4 * ((1 : ℕ) : ℝ) ^ 2 / (2 * ((1 : ℕ) : ℝ) + 1) ^ 2)) :=
            div_le_div₀ (by positivity) hnum hden_pos
              (mul_le_mul_of_nonneg_left hden (by positivity))
        _ = 2 * β⁻¹ := by
            field_simp [hβ.ne']
            norm_num
    have hcard_nat := card_modeMaxFreq_eq_le 2 1 1 le_rfl
    have hcard_real :
        ((Finset.univ.filter (fun k : NonzeroMode 2 1 ↦ modeMaxFreq k.1 = 1)).card : ℝ) ≤ 12 := by
      have hc : (Finset.univ.filter (fun k : NonzeroMode 2 1 ↦ modeMaxFreq k.1 = 1)).card ≤ 12 :=
        hcard_nat.trans (by norm_num)
      exact_mod_cast hc
    simp only [Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_le_one, max_eq_right, mul_one]
    calc
      (∑ k ∈ Finset.univ.filter (fun k : NonzeroMode 2 1 ↦ modeMaxFreq k.1 = 1),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1))
        ≤ ∑ _k ∈ Finset.univ.filter (fun k : NonzeroMode 2 1 ↦ modeMaxFreq k.1 = 1),
            (2 * β⁻¹) := Finset.sum_le_sum hsingle
      _ = ((Finset.univ.filter (fun k : NonzeroMode 2 1 ↦ modeMaxFreq k.1 = 1)).card : ℝ) *
            (2 * β⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 12 * (2 * β⁻¹) := mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ ≤ 144 * β⁻¹ := by nlinarith [inv_pos.mpr hβ]
  · have hN2 : 2 ≤ N := by omega
    calc
      Var[fun u : FieldSpace 2 D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure 2 D N β]
        ≤ 144 * β⁻¹ * (Real.log (N : ℝ)) ^ 2 := variance_dgff_increment_le_two hN2 hβ i w z
      _ ≤ 144 * β⁻¹ * max ((Real.log (N : ℝ)) ^ 2) 1 :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)

/-- Uniform upper bound in Proposition 3.1(ii) for `d ≥ 3` and `N ≥ 1`:
`Var(u^{(i)}(z) - u^{(i)}(w)) ≤ (2^d d 3^{d - 1}) β^{-1}`. -/
theorem variance_dgff_increment_le_three {d D N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N) {β : ℝ}
    (hβ : 0 < β) (i : Fin D) (w z : CubePoint d N) :
    Var[fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure d D N β] ≤
      (2 ^ d * (d : ℝ) * 3 ^ (d - 1)) * β⁻¹ := by
  rw [variance_dgff_increment_eq_sum hβ i z w]
  have hpart :
      (∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)) =
        ∑ m ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m),
            (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
      exact ⟨modeMaxFreq k.1, modeMaxFreq_mem_Icc k, rfl⟩
    · intro m₁ _ m₂ _ hne
      refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ hne ?_
      rw [Finset.mem_filter] at hk₁ hk₂
      exact hk₁.2.symm.trans hk₂.2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hM_pos : 0 < 2 * (N : ℝ) + 1 := by positivity
  have hshell : ∀ m ∈ Finset.Icc 1 N,
      (∑ k ∈ Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)) ≤
      (2 ^ d * (d : ℝ) * 3 ^ (d - 1)) * β⁻¹ / (N : ℝ) := by
    intro m hm
    obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hsingle : ∀ k ∈ Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) ≤
          2 ^ (d - 1) * β⁻¹ / ((2 * (N : ℝ) + 1) ^ (d - 2) * (m : ℝ) ^ 2) := by
      intro k hk
      have hkm : modeMaxFreq k.1 = m := (Finset.mem_filter.mp hk).2
      have hnum := eigMode_sub_sq_le k.1 z w
      have hden := eigVal_ge_four_mul_modeMaxFreq_sq_div k
      rw [hkm] at hden
      have hden_pos : 0 < 2 * β * (4 * (m : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2) := by positivity
      have hd_pow2 : (2 : ℝ) ^ d = 2 ^ (d - 1) * 2 := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
      have hd_powM :
          (2 * (N : ℝ) + 1) ^ d = (2 * (N : ℝ) + 1) ^ (d - 2) * (2 * (N : ℝ) + 1) ^ 2 := by
        conv_lhs => rw [show d = (d - 2) + 2 by omega, pow_add]
      calc
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1)
          ≤ (4 * (2 / (2 * (N : ℝ) + 1)) ^ d) /
              (2 * β * (4 * (m : ℝ) ^ 2 / (2 * (N : ℝ) + 1) ^ 2)) :=
            div_le_div₀ (by positivity) hnum hden_pos
              (mul_le_mul_of_nonneg_left hden (by positivity))
        _ = 2 ^ (d - 1) * β⁻¹ / ((2 * (N : ℝ) + 1) ^ (d - 2) * (m : ℝ) ^ 2) := by
            rw [div_pow, hd_pow2, hd_powM]
            field_simp [hβ.ne', hm_pos.ne', hM_pos.ne']
    have hcard_nat := card_modeMaxFreq_eq_le d N m hm1
    have hcard_real :
        ((Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m)).card : ℝ) ≤
          2 * (d : ℝ) * 3 ^ (d - 1) * (N : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
      have hc : ((Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m)).card : ℝ) ≤
          2 * (d : ℝ) * ((2 * (m : ℝ) + 1) ^ (d - 1)) := by
        have hc' : ((Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m)).card : ℝ) ≤
            ((2 * d * (2 * m + 1) ^ (d - 1) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
        push_cast at hc'
        exact hc'
      have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have h2m1 : 2 * (m : ℝ) + 1 ≤ 3 * (m : ℝ) := by linarith
      have hpow_3m : (2 * (m : ℝ) + 1) ^ (d - 1) ≤ 3 ^ (d - 1) * (m : ℝ) ^ (d - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) h2m1 (d - 1)
      have hmN_r : (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
      have hpow_mN : (m : ℝ) ^ (d - 1) ≤ (N : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by
        conv_lhs => rw [show d - 1 = (d - 3) + 2 by omega, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm_pos.le hmN_r (d - 3)) (sq_nonneg _)
      calc
        ((Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m)).card : ℝ)
          ≤ 2 * (d : ℝ) * ((2 * (m : ℝ) + 1) ^ (d - 1)) := hc
        _ ≤ 2 * (d : ℝ) * (3 ^ (d - 1) * (m : ℝ) ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hpow_3m (by positivity)
        _ ≤ 2 * (d : ℝ) * (3 ^ (d - 1) * ((N : ℝ) ^ (d - 3) * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_mN (by positivity))
              (by positivity)
        _ = 2 * (d : ℝ) * 3 ^ (d - 1) * (N : ℝ) ^ (d - 3) * (m : ℝ) ^ 2 := by ring
    have hM_ge_N : (N : ℝ) * (N : ℝ) ^ (d - 3) ≤ (2 * (N : ℝ) + 1) ^ (d - 2) := by
      conv_rhs => rw [show d - 2 = 1 + (d - 3) by omega, pow_add, pow_one]
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ hN_pos.le (by linarith) (d - 3))
        (by positivity) (by positivity)
    have h2pow : (2 : ℝ) * 2 ^ (d - 1) = 2 ^ d := by
      conv_rhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    calc
      (∑ k ∈ Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m),
        (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1))
        ≤ ∑ _k ∈ Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m),
            (2 ^ (d - 1) * β⁻¹ / ((2 * (N : ℝ) + 1) ^ (d - 2) * (m : ℝ) ^ 2)) :=
          Finset.sum_le_sum hsingle
      _ = ((Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m)).card : ℝ) *
            (2 ^ (d - 1) * β⁻¹ / ((2 * (N : ℝ) + 1) ^ (d - 2) * (m : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (d : ℝ) * 3 ^ (d - 1) * (N : ℝ) ^ (d - 3) * (m : ℝ) ^ 2) *
            (2 ^ (d - 1) * β⁻¹ / ((N : ℝ) * (N : ℝ) ^ (d - 3) * (m : ℝ) ^ 2)) := by
          refine mul_le_mul hcard_real ?_ (by positivity) (by positivity)
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right hM_ge_N (sq_nonneg _))
      _ = (2 ^ d * (d : ℝ) * 3 ^ (d - 1)) * β⁻¹ / (N : ℝ) := by
          rw [← h2pow]
          field_simp [hN_pos.ne', hm_pos.ne', hβ.ne']
  calc
    (∑ k : NonzeroMode d N, (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1))
      = ∑ m ∈ Finset.Icc 1 N,
          ∑ k ∈ Finset.univ.filter (fun k : NonzeroMode d N ↦ modeMaxFreq k.1 = m),
            (eigMode k.1 z - eigMode k.1 w) ^ 2 / (2 * β * eigVal k.1) := hpart
    _ ≤ ∑ _m ∈ Finset.Icc 1 N, (2 ^ d * (d : ℝ) * 3 ^ (d - 1)) * β⁻¹ / (N : ℝ) :=
        Finset.sum_le_sum hshell
    _ = (N : ℝ) * ((2 ^ d * (d : ℝ) * 3 ^ (d - 1)) * β⁻¹ / (N : ℝ)) := by
        rw [Finset.sum_const, Nat.card_Icc]
        have hcard : N + 1 - 1 = N := by omega
        rw [hcard, nsmul_eq_mul]
    _ = (2 ^ d * (d : ℝ) * 3 ^ (d - 1)) * β⁻¹ := by
        field_simp [hN_pos.ne']

/-- Proposition 3.1(i) (for `d = 2` and `N ≥ 2`): there exist `C₁, C₂ > 0`
independent of `N, β, w, z, i` such that for all `w ≠ z` in `S_N^2`, `β > 0`, and `i : Fin D`,
`C₁ β^{-1} ≤ Var(u^{(i)}(z) - u^{(i)}(w)) ≤ C₂ β^{-1} (log N)^2`. -/
theorem prop_lem_cov_two {D : ℕ} :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ (β : ℝ), 0 < β → ∀ (w z : CubePoint 2 N), w ≠ z → ∀ (i : Fin D),
        C₁ * β⁻¹ ≤
          Var[fun u : FieldSpace 2 D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure 2 D N β] ∧
        Var[fun u : FieldSpace 2 D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure 2 D N β] ≤
          C₂ * β⁻¹ * (Real.log (N : ℝ)) ^ 2 :=
  ⟨(4 * (2 : ℝ))⁻¹, 144, by norm_num, by norm_num, fun N hN β hβ w z hwz i ↦
    ⟨variance_dgff_increment_ge (by norm_num : 1 ≤ 2) hβ i hwz,
     variance_dgff_increment_le_two hN hβ i w z⟩⟩

/-- Proposition 3.1(ii) (for `d ≥ 3` and `N ≥ 1`): there exist `C₁, C₂ > 0`
independent of `N, β, w, z, i` such that for all `w ≠ z` in `S_N^d`, `β > 0`, and `i : Fin D`,
`C₁ β^{-1} ≤ Var(u^{(i)}(z) - u^{(i)}(w)) ≤ C₂ β^{-1}`. -/
theorem prop_lem_cov_three {d D : ℕ} (hd : 3 ≤ d) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (β : ℝ), 0 < β → ∀ (w z : CubePoint d N), w ≠ z → ∀ (i : Fin D),
        C₁ * β⁻¹ ≤
          Var[fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure d D N β] ∧
        Var[fun u : FieldSpace d D N ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure d D N β] ≤
          C₂ * β⁻¹ := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  exact ⟨(4 * (d : ℝ))⁻¹, 2 ^ d * (d : ℝ) * 3 ^ (d - 1), by positivity, by positivity,
    fun N hN β hβ w z hwz i ↦
      ⟨variance_dgff_increment_ge (by omega) hβ i hwz,
       variance_dgff_increment_le_three hd hN hβ i w z⟩⟩

/-- Counterexample at `d = 2, N = 1, β = 1` showing Proposition 3.1(i) fails at
`N = 1` without a `max ((log N)^2) 1` floor:
`(log 1)^2 = 0 < 1 / 8 ≤ Var(u^{(0)}(1) - u^{(0)}(0))`. -/
theorem not_prop_lem_cov_at_one :
    ¬ ∃ C₂ : ℝ, ∀ (w z : CubePoint 2 1), w ≠ z → ∀ i : Fin 2,
      Var[fun u : FieldSpace 2 2 1 ↦ (u z).ofLp i - (u w).ofLp i; dgffMeasure 2 2 1 1] ≤
        C₂ * (1 : ℝ)⁻¹ * (Real.log (1 : ℕ)) ^ 2 := by
  rintro ⟨C₂, hC₂⟩
  let z : CubePoint 2 1 := CubePoint.zero 2 1
  let w : CubePoint 2 1 := ⟨fun _ ↦ 1, (mem_cube_iff 2 1 _).mpr fun _ ↦ ⟨by omega, by omega⟩⟩
  have hwz : w ≠ z := by
    intro h
    have hv := congrFun (congrArg Subtype.val h) 0
    simp [w, z] at hv
  have hlb :=
    variance_dgff_increment_ge (d := 2) (D := 2) (N := 1) (by omega) one_pos (0 : Fin 2) hwz
  have hub := hC₂ w z hwz 0
  simp only [Nat.cast_one, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hub
  norm_num at hlb
  linarith

end PropositionLemCov

end Papers.arxiv_2112_13007
