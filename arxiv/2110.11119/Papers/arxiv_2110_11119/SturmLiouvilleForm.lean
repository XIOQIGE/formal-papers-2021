module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhael Balabane, "On the Burgers dynamical
   system with an external force and its Koopman decomposition", arXiv:2110.11119,
   https://arxiv.org/abs/2110.11119. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.CompactCoercive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2110_11119.Basic

import PaperLib.Analysis.Sobolev.OneDimensionalHigher
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Variational Schrödinger Form for `A = -∂ₓₓ² + V` with Neumann Boundary Conditions

This module defines the symmetric coercive bilinear form `schrodingerForm V hV` on `H¹(0, 1)`
associated with the Neumann Sturm--Liouville operator $A = -\partial_{xx}^2 + V(x)$ for a regular
strictly positive potential $V \in C^\infty([0, 1])$, establishes compactness and dense range of
`H¹(0, 1) →L[ℝ] L²(0, 1)` and infinite dimensionality of `L²(0, 1)`, and extracts a raw monotone
divergent variational eigenbasis of `L²(0, 1)` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.11119».integrable_value_sq`,
  `Papers.«arxiv-2110.11119».integrable_gradient_sq`,
  `Papers.«arxiv-2110.11119».infPot_mul_norm_value_sq_le_pot_integral`
* `Papers.«arxiv-2110.11119».schrodingerForm`,
  `Papers.«arxiv-2110.11119».schrodingerForm_apply`,
  `Papers.«arxiv-2110.11119».schrodingerForm_symm`,
  `Papers.«arxiv-2110.11119».schrodingerForm_self_eq`,
  `Papers.«arxiv-2110.11119».schrodingerForm_self_le`,
  `Papers.«arxiv-2110.11119».min_one_infPot_mul_norm_sq_le_schrodingerForm`,
  `Papers.«arxiv-2110.11119».infPot_mul_norm_value_sq_le_schrodingerForm`,
  `Papers.«arxiv-2110.11119».isCoercive_schrodingerForm`,
  `Papers.«arxiv-2110.11119».schrodingerForm_sq_le`,
  `Papers.«arxiv-2110.11119».schrodingerForm_sum_eigen`
* `Papers.«arxiv-2110.11119».isCompactOperator_valueL_unitInterval`,
  `Papers.«arxiv-2110.11119».denseRange_valueL_unitInterval`,
  `Papers.«arxiv-2110.11119».not_finiteDimensional_l2UnitInterval`,
  `Papers.«arxiv-2110.11119».exists_spectral_raw`

## Source correspondence

`main.tex` (`arXiv:2110.11119v1`):
* Section 4.1.3 `\label{sssHeig}`: variational bilinear form for $A = -\partial_{xx}^2 + V$,
  coercivity, Rellich compactness of $H^1(0, 1) \hookrightarrow L^2(0, 1)$, and spectral theorem.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2110_11119

section VariationalForm

/-- Square integrability of `TauCeti.W1p.value u ^ 2` on `(0, 1)` for `u : H1UnitInterval`. -/
theorem integrable_value_sq (u : H1UnitInterval) :
    Integrable (fun x ↦ TauCeti.W1p.value u x ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  simpa only [coe_unitOpenInterval, Real.norm_eq_abs, sq_abs] using
    (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_sq

/-- Square integrability of `TauCeti.W1p.gradient u ^ 2` on `(0, 1)` for `u : H1UnitInterval`. -/
theorem integrable_gradient_sq (u : H1UnitInterval) :
    Integrable (fun x ↦ TauCeti.W1p.gradient u x ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
  simpa only [coe_unitOpenInterval, Real.norm_eq_abs, sq_abs] using
    (Lp.memLp (TauCeti.W1p.gradient u)).norm.integrable_sq

private lemma integrable_pot_mul_value_mul_value {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u w : H1UnitInterval) :
    Integrable (fun x ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have huw : Integrable (fun x ↦ TauCeti.W1p.value u x * TauCeti.W1p.value w x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp (TauCeti.W1p.value u)).integrable_mul (Lp.memLp (TauCeti.W1p.value w))
  have hmeas : AEStronglyMeasurable
      (fun x ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (((hV.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
  refine (huw.norm.const_mul (supPot V)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (hV.nonneg hxI), mul_assoc]
  exact mul_le_mul_of_nonneg_right (hV.le_supPot hxI) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

private lemma abs_integral_pot_mul_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u w : H1UnitInterval) :
    |∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x| ≤
      supPot V * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ := by
  have h1 : |∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x| ≤
      ∫ x in Ioo (0 : ℝ) 1, |V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x ↦ V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
  have huw_abs : Integrable (fun x ↦ |TauCeti.W1p.value u x| * |TauCeti.W1p.value w x|)
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp (TauCeti.W1p.value u)).norm.integrable_mul (Lp.memLp (TauCeti.W1p.value w)).norm
  have h2 : ∫ x in Ioo (0 : ℝ) 1, |V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x| ≤
      supPot V * ∫ x in Ioo (0 : ℝ) 1, |TauCeti.W1p.value u x| * |TauCeti.W1p.value w x| := by
    rw [← integral_const_mul]
    refine integral_mono_ae (integrable_pot_mul_value_mul_value hV u w).abs
      (huw_abs.const_mul (supPot V)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
    rw [abs_mul, abs_mul, abs_of_nonneg (hV.nonneg hxI), mul_assoc]
    exact mul_le_mul_of_nonneg_right (hV.le_supPot hxI) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h3 : ∫ x in Ioo (0 : ℝ) 1, |TauCeti.W1p.value u x| * |TauCeti.W1p.value w x| ≤
      ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ := by
    have hcs := abs_real_inner_le_norm
      ((Lp.memLp (TauCeti.W1p.value u)).norm.toLp fun x ↦ ‖TauCeti.W1p.value u x‖)
      ((Lp.memLp (TauCeti.W1p.value w)).norm.toLp fun x ↦ ‖TauCeti.W1p.value w x‖)
    have hlhs : ⟪(Lp.memLp (TauCeti.W1p.value u)).norm.toLp fun x ↦ ‖TauCeti.W1p.value u x‖,
        (Lp.memLp (TauCeti.W1p.value w)).norm.toLp fun x ↦ ‖TauCeti.W1p.value w x‖⟫_ℝ =
        ∫ x in Ioo (0 : ℝ) 1, |TauCeti.W1p.value u x| * |TauCeti.W1p.value w x| := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(Lp.memLp (TauCeti.W1p.value u)).norm.coeFn_toLp,
        (Lp.memLp (TauCeti.W1p.value w)).norm.coeFn_toLp] with x hxu hxw
      rw [hxu, hxw, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        Real.norm_eq_abs, Real.norm_eq_abs, mul_comm]
    have hnu : ‖(Lp.memLp (TauCeti.W1p.value u)).norm.toLp fun x ↦ ‖TauCeti.W1p.value u x‖‖ =
        ‖TauCeti.W1p.value u‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
    have hnw : ‖(Lp.memLp (TauCeti.W1p.value w)).norm.toLp fun x ↦ ‖TauCeti.W1p.value w x‖‖ =
        ‖TauCeti.W1p.value w‖ := by
      rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable _), Lp.norm_def]
    have hnn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, |TauCeti.W1p.value u x| * |TauCeti.W1p.value w x| :=
      integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rwa [hlhs, abs_of_nonneg hnn, hnu, hnw] at hcs
  calc |∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x|
      ≤ supPot V * (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖) :=
        (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 hV.supPot_pos.le)
    _ = supPot V * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ := (mul_assoc _ _ _).symm

private def schrodingerFormLinear (V : ℝ → ℝ) (hV : IsRegularPosPotential V) :
    H1UnitInterval →ₗ[ℝ] H1UnitInterval →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u w ↦ ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ +
      ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x)
    (fun u₁ u₂ w ↦ by
      rw [TauCeti.W1p.gradient_add, inner_add_left]
      have hint : ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value (u₁ + u₂) x *
          TauCeti.W1p.value w x =
          (∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u₁ x * TauCeti.W1p.value w x) +
          ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u₂ x * TauCeti.W1p.value w x := by
        rw [← integral_add (integrable_pot_mul_value_mul_value hV u₁ w)
          (integrable_pot_mul_value_mul_value hV u₂ w)]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_add_ae u₁ u₂] with x hx
        rw [hx, Pi.add_apply]; ring
      rw [hint]; ring)
    (fun c u w ↦ by
      have hgrad : TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
        rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
      rw [hgrad, inner_smul_left, RCLike.conj_to_real]
      have hint : ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value (c • u) x *
          TauCeti.W1p.value w x =
          c * ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_smul_ae c u] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring
      rw [hint, smul_eq_mul]; ring)
    (fun u w₁ w₂ ↦ by
      rw [TauCeti.W1p.gradient_add, inner_add_right]
      have hint : ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x *
          TauCeti.W1p.value (w₁ + w₂) x =
          (∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w₁ x) +
          ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w₂ x := by
        rw [← integral_add (integrable_pot_mul_value_mul_value hV u w₁)
          (integrable_pot_mul_value_mul_value hV u w₂)]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_add_ae w₁ w₂] with x hx
        rw [hx, Pi.add_apply]; ring
      rw [hint]; ring)
    (fun c u w ↦ by
      have hgrad : TauCeti.W1p.gradient (c • w) = c • TauCeti.W1p.gradient w := by
        rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply]
      rw [hgrad, inner_smul_right]
      have hint : ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x *
          TauCeti.W1p.value (c • w) x =
          c * ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x := by
        rw [← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.W1p.value_smul_ae c w] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]; ring
      rw [hint, smul_eq_mul]; ring)

private lemma schrodingerFormLinear_bound {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u w : H1UnitInterval) :
    schrodingerFormLinear V hV u w ≤ potConst V * ‖u‖ * ‖w‖ := by
  change ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ +
      ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x ≤
      potConst V * ‖u‖ * ‖w‖
  have hgrad : ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ ≤
      ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hpot : ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x ≤
      supPot V * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ :=
    (le_abs_self _).trans (abs_integral_pot_mul_le hV u w)
  have hpot2 : supPot V * ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ ≤
      potConst V * (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (supPot_le_potConst V) (by positivity)
  have hgrad2 : ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖ ≤
      potConst V * (‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_potConst V)
      (mul_nonneg (norm_nonneg (TauCeti.W1p.gradient u)) (norm_nonneg (TauCeti.W1p.gradient w)))
  have hcs : ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ +
      ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖ ≤ ‖u‖ * ‖w‖ := by
    have hsq : (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ +
        ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖) ^ 2 ≤ (‖u‖ * ‖w‖) ^ 2 := by
      have hdiff : (‖u‖ * ‖w‖) ^ 2 - (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ +
          ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖) ^ 2 =
          (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient w‖ -
            ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value w‖) ^ 2 := by
        rw [mul_pow, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u,
          TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w]; ring
      nlinarith [sq_nonneg (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.gradient w‖ -
        ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.value w‖)]
    nlinarith [Real.sqrt_le_sqrt hsq,
      Real.sqrt_sq (by positivity : 0 ≤ ‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ +
        ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖),
      Real.sqrt_sq (by positivity : 0 ≤ ‖u‖ * ‖w‖)]
  calc ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ +
        ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x
      ≤ potConst V * (‖TauCeti.W1p.value u‖ * ‖TauCeti.W1p.value w‖ +
          ‖TauCeti.W1p.gradient u‖ * ‖TauCeti.W1p.gradient w‖) := by linarith
    _ ≤ potConst V * (‖u‖ * ‖w‖) := mul_le_mul_of_nonneg_left hcs (potConst_pos V).le
    _ = potConst V * ‖u‖ * ‖w‖ := (mul_assoc _ _ _).symm

/-- Coercive symmetric bilinear form on `H¹(0, 1)` associated with $A = -\partial_{xx}^2 + V(x)$
with homogeneous Neumann boundary conditions:
$a_V(u, w) = \int_0^1 u' w' + \int_0^1 V u w$. -/
def schrodingerForm (V : ℝ → ℝ) (hV : IsRegularPosPotential V) :
    H1UnitInterval →L[ℝ] H1UnitInterval →L[ℝ] ℝ :=
  (schrodingerFormLinear V hV).mkContinuousOfOneSidedBound (potConst V)
    (schrodingerFormLinear_bound hV)

/-- Evaluation formula for `schrodingerForm`. -/
@[simp, grind =]
theorem schrodingerForm_apply {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u w : H1UnitInterval) :
    schrodingerForm V hV u w =
      ⟪TauCeti.W1p.gradient u, TauCeti.W1p.gradient w⟫_ℝ +
        ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x * TauCeti.W1p.value w x := by
  rw [schrodingerForm, LinearMap.mkContinuousOfOneSidedBound_apply]
  rfl

/-- Symmetry of `schrodingerForm`. -/
theorem schrodingerForm_symm {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u w : H1UnitInterval) :
    schrodingerForm V hV u w = schrodingerForm V hV w u := by
  simp only [schrodingerForm_apply]
  congr 1
  · exact real_inner_comm _ _
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Diagonal formula for `schrodingerForm`. -/
theorem schrodingerForm_self_eq {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u : H1UnitInterval) :
    schrodingerForm V hV u u =
      ‖TauCeti.W1p.gradient u‖ ^ 2 + ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x ^ 2 := by
  rw [schrodingerForm_apply, real_inner_self_eq_norm_sq]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)

/-- Quadratic upper bound `schrodingerForm V hV u u ≤ potConst V * ‖u‖ ^ 2`. -/
theorem schrodingerForm_self_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u : H1UnitInterval) :
    schrodingerForm V hV u u ≤ potConst V * ‖u‖ ^ 2 := by
  rw [schrodingerForm, LinearMap.mkContinuousOfOneSidedBound_apply]
  simpa only [sq, mul_assoc] using schrodingerFormLinear_bound hV u u

/-- Lower bound on the potential energy integral by `infPot V * ‖TauCeti.W1p.value u‖ ^ 2`. -/
theorem infPot_mul_norm_value_sq_le_pot_integral {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : H1UnitInterval) :
    infPot V * ‖TauCeti.W1p.value u‖ ^ 2 ≤
      ∫ x in Ioo (0 : ℝ) 1, V x * TauCeti.W1p.value u x ^ 2 := by
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq, ← integral_const_mul]
  have hpot_sq : Integrable (fun x ↦ V x * TauCeti.W1p.value u x ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa only [sq, mul_assoc] using integrable_pot_mul_value_mul_value hV u u
  refine integral_mono_ae ((integrable_value_sq u).const_mul (infPot V)) hpot_sq ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact mul_le_mul_of_nonneg_right (hV.infPot_le (Ioo_subset_Icc_self hx)) (sq_nonneg _)

/-- Quantitative quadratic lower bound `min 1 (infPot V) * ‖u‖ ^ 2 ≤ schrodingerForm V hV u u`. -/
theorem min_one_infPot_mul_norm_sq_le_schrodingerForm {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : H1UnitInterval) :
    min 1 (infPot V) * ‖u‖ ^ 2 ≤ schrodingerForm V hV u u := by
  rw [schrodingerForm_self_eq, TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  have h1 : min 1 (infPot V) * ‖TauCeti.W1p.gradient u‖ ^ 2 ≤ ‖TauCeti.W1p.gradient u‖ ^ 2 := by
    nlinarith [min_le_left 1 (infPot V), sq_nonneg ‖TauCeti.W1p.gradient u‖]
  have h2 : min 1 (infPot V) * ‖TauCeti.W1p.value u‖ ^ 2 ≤
      infPot V * ‖TauCeti.W1p.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right 1 (infPot V)) (sq_nonneg _)
  linarith [infPot_mul_norm_value_sq_le_pot_integral hV u]

/-- Lower bound `infPot V * ‖value u‖ ^ 2 ≤ schrodingerForm V hV u u`. -/
theorem infPot_mul_norm_value_sq_le_schrodingerForm {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    (u : H1UnitInterval) :
    infPot V * ‖TauCeti.W1p.value u‖ ^ 2 ≤ schrodingerForm V hV u u := by
  rw [schrodingerForm_self_eq]
  linarith [infPot_mul_norm_value_sq_le_pot_integral hV u, sq_nonneg ‖TauCeti.W1p.gradient u‖]

/-- Coercivity of `schrodingerForm V hV` on `H1UnitInterval`. -/
theorem isCoercive_schrodingerForm {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    IsCoercive (schrodingerForm V hV) :=
  IsCoercive.isCoercive_mkContinuousOfOneSidedBound (schrodingerFormLinear V hV)
    (schrodingerFormLinear_bound hV) (lt_min zero_lt_one hV.infPot_pos)
    (fun u ↦ by
      have h := min_one_infPot_mul_norm_sq_le_schrodingerForm hV u
      rwa [schrodingerForm, LinearMap.mkContinuousOfOneSidedBound_apply] at h)

/-- Cauchy--Schwarz inequality for the symmetric positive semidefinite form `schrodingerForm`. -/
theorem schrodingerForm_sq_le {V : ℝ → ℝ} (hV : IsRegularPosPotential V) (u w : H1UnitInterval) :
    (schrodingerForm V hV u w) ^ 2 ≤ schrodingerForm V hV u u * schrodingerForm V hV w w := by
  have hpos : ∀ t : ℝ, 0 ≤ schrodingerForm V hV (u + t • w) (u + t • w) := fun t ↦
    (isCoercive_schrodingerForm hV).apply_self_nonneg _
  have hexp : ∀ t : ℝ, schrodingerForm V hV (u + t • w) (u + t • w) =
      schrodingerForm V hV u u + 2 * t * schrodingerForm V hV u w +
        t ^ 2 * schrodingerForm V hV w w := fun t ↦ by
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, schrodingerForm_symm hV w u]
    ring
  by_cases hw : schrodingerForm V hV w w = 0
  · have hb : schrodingerForm V hV u w = 0 := by
      by_contra hne
      have h := hpos (-(schrodingerForm V hV u u + 1) / (2 * schrodingerForm V hV u w))
      rw [hexp, hw, mul_zero, add_zero] at h
      have hcalc : 2 * (-(schrodingerForm V hV u u + 1) / (2 * schrodingerForm V hV u w)) *
          schrodingerForm V hV u w = -(schrodingerForm V hV u u + 1) := by field_simp [hne]
      linarith
    rw [hb, hw, zero_pow two_ne_zero, mul_zero]
  · have hw_pos : 0 < schrodingerForm V hV w w :=
      lt_of_le_of_ne ((isCoercive_schrodingerForm hV).apply_self_nonneg w) (Ne.symm hw)
    have hmin := hpos (-schrodingerForm V hV u w / schrodingerForm V hV w w)
    rw [hexp] at hmin
    have hcalc : (schrodingerForm V hV u u +
        2 * (-schrodingerForm V hV u w / schrodingerForm V hV w w) *
          schrodingerForm V hV u w +
        (-schrodingerForm V hV u w / schrodingerForm V hV w w) ^ 2 *
          schrodingerForm V hV w w) * schrodingerForm V hV w w =
        schrodingerForm V hV u u * schrodingerForm V hV w w - (schrodingerForm V hV u w) ^ 2 := by
      field_simp [hw]; ring
    linarith [mul_nonneg hmin hw_pos.le]

/-- Diagonal evaluation of `schrodingerForm` on finite orthogonal linear combinations. -/
theorem schrodingerForm_sum_eigen {V : ℝ → ℝ} (hV : IsRegularPosPotential V)
    {ι : Type*} (s : Finset ι) (eigval : ι → ℝ) (eigvec : ι → H1UnitInterval)
    (hself : ∀ i ∈ s, schrodingerForm V hV (eigvec i) (eigvec i) = eigval i)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → schrodingerForm V hV (eigvec i) (eigvec j) = 0)
    (c : ι → ℝ) :
    schrodingerForm V hV (∑ i ∈ s, c i • eigvec i) (∑ i ∈ s, c i • eigvec i) =
      ∑ i ∈ s, eigval i * (c i) ^ 2 := by
  classical
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hinner : ∑ j ∈ s, c j * schrodingerForm V hV (eigvec j) (eigvec i) = eigval i * c i := by
    rw [Finset.sum_eq_single i]
    · rw [hself i hi]; ring
    · intro j hj hji; rw [horth j hj i hi hji, mul_zero]
    · intro hi'; exact absurd hi hi'
  rw [hinner]; ring

/-- Compactness of the canonical Sobolev embedding `H¹(0, 1) →L[ℝ] L²(0, 1)`. -/
theorem isCompactOperator_valueL_unitInterval :
    IsCompactOperator (TauCeti.W1p.valueL : H1UnitInterval →L[ℝ] L2UnitInterval) :=
  TauCeti.W1p.isCompactOperator_valueL_interval ENNReal.ofNat_ne_top zero_lt_one

/-- Dense range of the canonical Sobolev embedding `H¹(0, 1) →L[ℝ] L²(0, 1)`. -/
theorem denseRange_valueL_unitInterval :
    DenseRange (TauCeti.W1p.valueL : H1UnitInterval →L[ℝ] L2UnitInterval) := by
  have hsub : Set.range (TauCeti.W1p0.valueL (mu := volume) (Omega := unitOpenInterval) (p := 2)) ⊆
      Set.range (TauCeti.W1p.valueL : H1UnitInterval →L[ℝ] L2UnitInterval) := by
    rintro _ ⟨u, rfl⟩
    exact ⟨(u : H1UnitInterval), by rw [TauCeti.W1p.valueL_apply, TauCeti.W1p0.valueL_apply]⟩
  exact (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := unitOpenInterval)).mono hsub

/-- The Hilbert space `L²(0, 1)` is infinite-dimensional. -/
theorem not_finiteDimensional_l2UnitInterval : ¬ FiniteDimensional ℝ L2UnitInterval :=
  L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume isOpen_Ioo
    ⟨1 / 2, by norm_num, by norm_num⟩

/-- Existence of a raw orthonormal `L²(0, 1)` variational eigenbasis for `schrodingerForm V hV`
with positive nondecreasing divergent eigenvalues. -/
theorem exists_spectral_raw {V : ℝ → ℝ} (hV : IsRegularPosPotential V) :
    ∃ (basis : HilbertBasis ℕ ℝ L2UnitInterval) (eigval : ℕ → ℝ) (eigvec : ℕ → H1UnitInterval),
      (∀ n, 0 < eigval n) ∧
      Monotone eigval ∧
      Tendsto eigval atTop atTop ∧
      (∀ n, TauCeti.W1p.value (eigvec n) = basis n) ∧
      (∀ (n : ℕ) (w : H1UnitInterval),
        schrodingerForm V hV (eigvec n) w =
          eigval n * ⟪TauCeti.W1p.value (eigvec n), TauCeti.W1p.value w⟫_ℝ) := by
  obtain ⟨basis, eigval, eigvec, hpos, hmono, htend, hval, heig, -⟩ :=
    (isCoercive_schrodingerForm hV).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      isCompactOperator_valueL_unitInterval denseRange_valueL_unitInterval
      (schrodingerForm_symm hV) not_finiteDimensional_l2UnitInterval
  exact ⟨basis, eigval, eigvec, hpos, hmono, htend,
    fun n ↦ by simpa only [TauCeti.W1p.valueL_apply] using hval n,
    fun n w ↦ by simpa only [TauCeti.W1p.valueL_apply] using heig n w⟩

end VariationalForm

end Papers.arxiv_2110_11119
