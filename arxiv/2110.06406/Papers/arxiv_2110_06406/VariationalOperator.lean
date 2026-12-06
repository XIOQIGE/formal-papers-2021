module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semion Gutman, Junhong Ha, Sudeok Shon,
   "Variational setting for cracked beams and shallow arches", arXiv:2110.06406 (v1),
   https://arxiv.org/abs/2110.06406, DOI: https://doi.org/10.1007/s00419-022-02174-6. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.CompactCoercive
public import Papers.arxiv_2110_06406.HilbertEmbeddings
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import TauCeti.Topology.Order.Interval

/-!
# Variational Operator `𝒜` and Domain Regularity for Cracked Beams

Formalizes Sections 4.1–4.2 of S. Gutman, J. Ha, and S. Shon, *Variational setting for cracked
beams and
shallow arches* (`arXiv:2110.06406v1`), building on `Papers.arxiv-2110.06406.PartitionSpaces` and
`Papers.arxiv-2110.06406.HilbertEmbeddings`.

## Main declarations

* `Papers.arxiv_2110_06406.crackedBilin`, `Papers.arxiv_2110_06406.crackedOperator`: the
  variational
  bilinear form `\eqref{var:eq8}` and bounded linear operator `𝒜 : V →L[ℝ] V'`, together with
  `crackedBilin_eq_sum` and `crackedBilin_uniformPartition` (`\eqref{var:eq70}`).
* `Papers.arxiv_2110_06406.crackedCoerciveConst`,
  `Papers.arxiv_2110_06406.isCoercive_crackedBilin`,
  `Papers.arxiv_2110_06406.crackedOperator_symm`,
  `Papers.arxiv_2110_06406.crackedOperator_surjective`,
  `Papers.arxiv_2110_06406.crackedOperatorCLE`: symmetry, coercivity, and surjectivity of `𝒜` onto
  `V'`.
* `Papers.arxiv_2110_06406.operatorDomain`, `Papers.arxiv_2110_06406.operatorActionH`,
  `Papers.arxiv_2110_06406.crackedUnboundedOp`, `Papers.arxiv_2110_06406.solveOperator`: the
  domain
  `D(𝒜) = {u ∈ V : 𝒜 u ∈ H}`, the action `𝒜 u ∈ H`, its unbounded operator realization
  `LinearPMap ℝ (HSpace P) (HSpace P)`, and Lax–Milgram solution map `\label{var:thm2}`(ii).
* `Papers.arxiv_2110_06406.bendingMomentH2`,
  `Papers.arxiv_2110_06406.existsUnique_wkpFour_of_mem_operatorDomain`,
  `Papers.arxiv_2110_06406.wkpFour`, `Papers.arxiv_2110_06406.wkpFourDeriv4L2`,
  `Papers.arxiv_2110_06406.wkpFourDeriv4L2_eq_operatorActionH`,
  `Papers.arxiv_2110_06406.crackedBilin_eq_inner_add_boundary_terms`,
  `Papers.arxiv_2110_06406.existsUnique_crackedOperator_eq_embedDualH`: subinterval `H⁴(lᵢ)`
  regularity, piecewise integration by parts `\eqref{var:eq62}`, and unique solvability.

## Source correspondence

* `g37ar.tex` (`arXiv:2110.06406v1`):
  * `\label{var:def2}`, `\label{var:eq70}`: `crackedBilin`, `crackedOperator`,
    `crackedBilin_eq_sum`, `crackedBilin_uniformPartition`.
  * `\label{var:lemma1}`: `crackedBilin_symm`, `crackedOperator_symm`, `crackedCoerciveConst`,
    `isCoercive_crackedBilin`, `exists_coercive_crackedOperator`, `crackedOperator_surjective`,
    `crackedOperatorCLE`.
  * `\label{var:thm2}`, `\label{var:eq62}`: `operatorDomain`, `operatorActionH`,
    `crackedUnboundedOp`, `bendingMomentH2`, `existsUnique_wkpFour_of_mem_operatorDomain`,
    `wkpFour`, `wkpFourDeriv4L2`, `wkpFourDeriv4L2_eq_operatorActionH`,
    `crackedBilin_eq_inner_add_boundary_terms`, `existsUnique_crackedOperator_eq_embedDualH`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Real Topology

namespace Papers.arxiv_2110_06406

open TauCeti

private local instance instFactOneLeTwoVar : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

private local instance instFiniteSubintervalVar {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) : IsFiniteMeasure (volume.restrict (P.subinterval i)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private local instance instFiniteSubintervalOpensVar {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) :
    IsFiniteMeasure (volume.restrict ((P.subintervalOpens i : Opens ℝ) : Set ℝ)) :=
  ⟨by simp [CrackPartition.subintervalOpens]⟩

/-! ### Section 1: Variational Bilinear Form, Operator `𝒜`, and Lax–Milgram Solvability -/

section BilinearAndLaxMilgram

private def crackedBilinBound {m : ℕ} (θ : Fin m → ℝ) : ℝ := 1 + ∑ j : Fin m, |1 / θ j|

private lemma abs_jumpDeriv1_le_norm {m : ℕ} {P : CrackPartition m}
    (u : VSpace P) (j : Fin m) : |u.jumpDeriv1 j| ≤ ‖u‖ := by
  have hnorm := VSpace.norm_sq_eq u
  change ‖u‖ ^ 2 = ‖u.deriv2H‖ ^ 2 + ∑ k : Fin m, (u.jumpDeriv1 k) ^ 2 at hnorm
  have hsingle : (u.jumpDeriv1 j) ^ 2 ≤ ∑ k : Fin m, (u.jumpDeriv1 k) ^ 2 :=
    Finset.single_le_sum (fun k _ ↦ sq_nonneg (u.jumpDeriv1 k)) (Finset.mem_univ j)
  exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg u)).mp
    (by rw [sq_abs]; linarith [sq_nonneg ‖u.deriv2H‖])

private def crackedBilinLinear {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    VSpace P →ₗ[ℝ] VSpace P →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ⟪u.deriv2H, v.deriv2H⟫_ℝ + ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j)
    (fun u₁ u₂ v ↦ by
      simp only [VSpace.deriv2H_add, inner_add_left, VSpace.jumpDeriv1_add, mul_add, add_mul,
        Finset.sum_add_distrib]; ring)
    (fun c u v ↦ by
      simp only [VSpace.deriv2H_smul, inner_smul_left, RCLike.conj_to_real, VSpace.jumpDeriv1_smul]
      rw [smul_eq_mul, mul_add, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    (fun u v₁ v₂ ↦ by
      simp only [VSpace.deriv2H_add, inner_add_right, VSpace.jumpDeriv1_add, mul_add,
        Finset.sum_add_distrib]; ring)
    (fun c u v ↦ by
      simp only [VSpace.deriv2H_smul, inner_smul_right, VSpace.jumpDeriv1_smul]
      rw [smul_eq_mul, mul_add, Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma norm_crackedBilinLinear_le {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u v : VSpace P) :
    ‖crackedBilinLinear P θ u v‖ ≤ crackedBilinBound θ * ‖u‖ * ‖v‖ := by
  rw [Real.norm_eq_abs]
  change |⟪u.deriv2H, v.deriv2H⟫_ℝ +
    ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j| ≤ crackedBilinBound θ * ‖u‖ * ‖v‖
  have h1 : |⟪u.deriv2H, v.deriv2H⟫_ℝ| ≤ ‖u‖ * ‖v‖ := by
    have hcs : |⟪u.deriv2H, v.deriv2H⟫_ℝ| ≤ ‖u.deriv2H‖ * ‖v.deriv2H‖ := by
      simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) u.deriv2H v.deriv2H
    exact hcs.trans (mul_le_mul u.norm_deriv2H_le v.norm_deriv2H_le (norm_nonneg _)
      (norm_nonneg _))
  have h2 : |∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j| ≤
      (∑ j : Fin m, |1 / θ j|) * (‖u‖ * ‖v‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
      (Finset.sum_mul _ _ _).symm)
    rw [abs_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_jumpDeriv1_le_norm u j)
      (abs_jumpDeriv1_le_norm v j) (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  calc |⟪u.deriv2H, v.deriv2H⟫_ℝ + ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j|
      ≤ |⟪u.deriv2H, v.deriv2H⟫_ℝ| +
          |∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j| := abs_add_le _ _
    _ ≤ ‖u‖ * ‖v‖ + (∑ j : Fin m, |1 / θ j|) * (‖u‖ * ‖v‖) := add_le_add h1 h2
    _ = crackedBilinBound θ * ‖u‖ * ‖v‖ := by unfold crackedBilinBound; ring

/-- Continuous bilinear form associated with the cracked beam variational
problem: `crackedBilin P θ u v = ⟪u'', v''⟫_H + ∑ j, (1 / θ j) J[u'](xⱼ) J[v'](xⱼ)`. -/
def crackedBilin {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    VSpace P →L[ℝ] VSpace P →L[ℝ] ℝ :=
  (crackedBilinLinear P θ).mkContinuous₂ (crackedBilinBound θ) (norm_crackedBilinLinear_le P θ)

/-- Explicit evaluation formula for `crackedBilin P θ`. -/
theorem crackedBilin_def {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u v : VSpace P) :
    crackedBilin P θ u v =
      ⟪u.deriv2H, v.deriv2H⟫_ℝ + ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j := by
  rw [crackedBilin, LinearMap.mkContinuous₂_apply]; rfl

@[simp, grind =]
theorem crackedBilin_apply {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u v : VSpace P) :
    crackedBilin P θ u v =
      ⟪u.deriv2H, v.deriv2H⟫_ℝ + ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j :=
  crackedBilin_def P θ u v

/-- Explicit subinterval-sum expansion of `crackedBilin P θ u v`. -/
theorem crackedBilin_eq_sum {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u v : VSpace P) :
    crackedBilin P θ u v =
      (∑ i : Fin (m + 1), ⟪u.deriv2H i, v.deriv2H i⟫_ℝ) +
        ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j := by
  rw [crackedBilin_apply, HSpace.inner_eq_sum]

/-- Uniform-beam specialization: when `P = CrackPartition.uniformPartition`,
`crackedBilin CrackPartition.uniformPartition θ u v = ⟪u.deriv2H, v.deriv2H⟫_ℝ`. -/
theorem crackedBilin_uniformPartition (θ : Fin 0 → ℝ)
    (u v : VSpace CrackPartition.uniformPartition) :
    crackedBilin CrackPartition.uniformPartition θ u v = ⟪u.deriv2H, v.deriv2H⟫_ℝ := by
  simp [crackedBilin_apply]

/-- Symmetry of the bilinear form `crackedBilin P θ`. -/
theorem crackedBilin_symm {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u v : VSpace P) :
    crackedBilin P θ u v = crackedBilin P θ v u := by
  simp only [crackedBilin_apply, real_inner_comm u.deriv2H v.deriv2H]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The continuous linear variational operator `𝒜 : VSpace P →L[ℝ] StrongDual ℝ (VSpace P)`
associated with `crackedBilin P θ`. -/
@[expose] def crackedOperator {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    VSpace P →L[ℝ] StrongDual ℝ (VSpace P) := crackedBilin P θ

/-- Definitional relation between `crackedOperator` and `crackedBilin`. -/
theorem crackedOperator_def {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u : VSpace P) :
    crackedOperator P θ u = crackedBilin P θ u := rfl

@[simp, grind =]
theorem crackedOperator_apply {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u v : VSpace P) :
    crackedOperator P θ u v =
      ⟪u.deriv2H, v.deriv2H⟫_ℝ + ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j :=
  crackedBilin_apply P θ u v

/-- Symmetry of `crackedOperator P θ`. -/
theorem crackedOperator_symm {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u v : VSpace P) :
    crackedOperator P θ u v = crackedOperator P θ v u :=
  crackedBilin_symm P θ u v

/-- Explicit positive coercivity constant `min (1, min_j (1 / θ j))` for `crackedBilin P θ`. -/
@[expose] def crackedCoerciveConst {m : ℕ} (θ : Fin m → ℝ) : ℝ :=
  if h : 0 < m then min 1 (Finset.univ.inf'
    ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦ 1 / θ j) else 1

/-- Definitional formula for `crackedCoerciveConst`. -/
theorem crackedCoerciveConst_def {m : ℕ} (θ : Fin m → ℝ) :
    crackedCoerciveConst θ =
      if h : 0 < m then min 1 (Finset.univ.inf'
        ⟨⟨0, h⟩, Finset.mem_univ _⟩ fun j ↦ 1 / θ j) else 1 := rfl

/-- Positivity of `crackedCoerciveConst θ` when all flexibilities `θ j` are positive. -/
theorem crackedCoerciveConst_pos {m : ℕ} {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) :
    0 < crackedCoerciveConst θ := by
  rw [crackedCoerciveConst_def]; split_ifs with hm
  · exact lt_min zero_lt_one
      ((Finset.lt_inf'_iff ⟨⟨0, hm⟩, Finset.mem_univ _⟩).mpr fun j _ ↦ div_pos zero_lt_one (hθ j))
  · exact zero_lt_one

/-- `crackedCoerciveConst θ` is at most `1`. -/
theorem crackedCoerciveConst_le_one {m : ℕ} (θ : Fin m → ℝ) : crackedCoerciveConst θ ≤ 1 := by
  rw [crackedCoerciveConst_def]; split_ifs; exacts [min_le_left _ _, le_rfl]

/-- `crackedCoerciveConst θ` is bounded above by `1 / θ j` for every `j : Fin m`. -/
theorem crackedCoerciveConst_le_inv {m : ℕ} (θ : Fin m → ℝ) (j : Fin m) :
    crackedCoerciveConst θ ≤ 1 / θ j := by
  rw [crackedCoerciveConst_def, dite_eq_left (Nat.pos_of_ne_zero (Fin.pos j).ne')]
  exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j))

/-- Coercivity of `crackedBilin P θ` on `VSpace P` when all flexibilities `θ j` are positive. -/
theorem isCoercive_crackedBilin {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : IsCoercive (crackedBilin P θ) := by
  refine ⟨crackedCoerciveConst θ, crackedCoerciveConst_pos hθ, fun u ↦ ?_⟩
  have hnorm := VSpace.norm_sq_eq u
  change ‖u‖ ^ 2 = ‖u.deriv2H‖ ^ 2 + ∑ j : Fin m, (u.jumpDeriv1 j) ^ 2 at hnorm
  have h1 : crackedCoerciveConst θ * ‖u.deriv2H‖ ^ 2 ≤ ⟪u.deriv2H, u.deriv2H⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
    exact mul_le_of_le_one_left (sq_nonneg _) (crackedCoerciveConst_le_one θ)
  have h2 : ∑ j : Fin m, crackedCoerciveConst θ * (u.jumpDeriv1 j) ^ 2 ≤
      ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * u.jumpDeriv1 j :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [show (1 / θ j) * u.jumpDeriv1 j * u.jumpDeriv1 j = (1 / θ j) * (u.jumpDeriv1 j) ^ 2 by
        ring]
      exact mul_le_mul_of_nonneg_right (crackedCoerciveConst_le_inv θ j) (sq_nonneg _)
  have hbound : crackedCoerciveConst θ * ‖u‖ * ‖u‖ =
      crackedCoerciveConst θ * ‖u.deriv2H‖ ^ 2 +
        ∑ j : Fin m, crackedCoerciveConst θ * (u.jumpDeriv1 j) ^ 2 := by
    rw [← Finset.mul_sum, mul_assoc, ← sq, hnorm, mul_add]
  rw [crackedBilin_apply]; linarith

/-- Coercivity inequality for `crackedOperator P θ`. -/
theorem exists_coercive_crackedOperator {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) :
    ∃ c > 0, ∀ u : VSpace P, c * ‖u‖ ^ 2 ≤ crackedOperator P θ u u := by
  obtain ⟨c, hc, hle⟩ := isCoercive_crackedBilin P hθ
  exact ⟨c, hc, fun u ↦ by rw [crackedOperator_def]; simpa only [sq, mul_assoc] using hle u⟩

/-- Surjectivity of `crackedOperator P θ` onto `StrongDual ℝ (VSpace P)` when all flexibilities
`θ j` are positive. -/
theorem crackedOperator_surjective {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : Function.Surjective (crackedOperator P θ) := fun ℓ ↦
  let ⟨u, hu, _⟩ := (isCoercive_crackedBilin P hθ).existsUnique_forall_eq ℓ
  ⟨u, ContinuousLinearMap.ext fun v ↦ hu v⟩

/-- Injectivity of `crackedOperator P θ` when all flexibilities `θ j` are positive. -/
theorem crackedOperator_injective {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : Function.Injective (crackedOperator P θ) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨c, hc, hle⟩ := exists_coercive_crackedOperator P hθ
  have hcu := hle u
  have huu : crackedOperator P θ u u = 0 := by rw [hu]; rfl
  rw [huu] at hcu
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hcu hc) (sq_nonneg _)))

/-- Bundled continuous linear equivalence `VSpace P ≃L[ℝ] StrongDual ℝ (VSpace P)` induced by
`crackedOperator P θ` via Lax–Milgram. -/
@[expose] def crackedOperatorCLE {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) : VSpace P ≃L[ℝ] StrongDual ℝ (VSpace P) where
  toLinearMap := (crackedOperator P θ).toLinearMap
  invFun := (isCoercive_crackedBilin P hθ).solutionOfFunctional
  left_inv u := by
    refine ((isCoercive_crackedBilin P hθ).eq_solutionOfFunctional (ℓ := crackedOperator P θ u)
      fun v ↦ rfl).symm
  right_inv ℓ := by
    ext v
    exact (isCoercive_crackedBilin P hθ).apply_solutionOfFunctional_eq ℓ v
  continuous_toFun := (crackedOperator P θ).continuous
  continuous_invFun := (isCoercive_crackedBilin P hθ).solutionOfFunctional.continuous

/-- Definitional formula for `crackedOperatorCLE`. -/
theorem crackedOperatorCLE_def {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (u : VSpace P) :
    crackedOperatorCLE P hθ u = crackedOperator P θ u := rfl

@[simp, grind =]
theorem crackedOperatorCLE_apply {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (u : VSpace P) :
    crackedOperatorCLE P hθ u = crackedOperator P θ u := rfl

@[simp, grind =]
theorem crackedOperatorCLE_symm_apply {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (ℓ : StrongDual ℝ (VSpace P)) :
    (crackedOperatorCLE P hθ).symm ℓ =
      (isCoercive_crackedBilin P hθ).solutionOfFunctional ℓ := rfl

end BilinearAndLaxMilgram

/-! ### Section 2: Domain `D(𝒜)`, `H`-Action, and Unique Solvability -/

section DomainAndSolvability

/-- Domain `D(𝒜) = {u ∈ V : 𝒜 u ∈ H}` of the variational operator `crackedOperator P θ`. -/
@[expose] def operatorDomain {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    Submodule ℝ (VSpace P) :=
  (LinearMap.range (embedDualH P : HSpace P →ₗ[ℝ] StrongDual ℝ (VSpace P))).comap
    (crackedOperator P θ : VSpace P →ₗ[ℝ] StrongDual ℝ (VSpace P))

/-- Definitional formula for `operatorDomain`. -/
theorem operatorDomain_def {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    operatorDomain P θ =
      (LinearMap.range (embedDualH P : HSpace P →ₗ[ℝ] StrongDual ℝ (VSpace P))).comap
        (crackedOperator P θ : VSpace P →ₗ[ℝ] StrongDual ℝ (VSpace P)) := rfl

@[simp, grind =]
theorem mem_operatorDomain_iff {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u : VSpace P) :
    u ∈ operatorDomain P θ ↔ ∃ f : HSpace P, crackedOperator P θ u = embedDualH P f := by
  rw [operatorDomain_def, Submodule.mem_comap, LinearMap.mem_range]
  simp only [ContinuousLinearMap.coe_coe, eq_comm]

private noncomputable def operatorActionHFun {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) : HSpace P :=
  ((mem_operatorDomain_iff P θ u.1).mp u.2).choose

private lemma embedDualH_operatorActionHFun {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) :
    embedDualH P (operatorActionHFun P θ u) = crackedOperator P θ u.1 :=
  (((mem_operatorDomain_iff P θ u.1).mp u.2).choose_spec).symm

/-- Action of `𝒜` into `HSpace P` on `operatorDomain P θ`, uniquely defined via
`embedDualH_injective P`. -/
def operatorActionH {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    operatorDomain P θ →ₗ[ℝ] HSpace P where
  toFun := operatorActionHFun P θ
  map_add' u v := embedDualH_injective P <| by
    rw [map_add, embedDualH_operatorActionHFun, embedDualH_operatorActionHFun,
      embedDualH_operatorActionHFun, Submodule.coe_add, map_add]
  map_smul' c u := embedDualH_injective P <| by
    rw [RingHom.id_apply, map_smul, embedDualH_operatorActionHFun, embedDualH_operatorActionHFun,
      Submodule.coe_smul, map_smul]

/-- Characterizing dual-embedding identity `embedDualH P (operatorActionH P θ u) = 𝒜 u`. -/
@[simp]
theorem embedDualH_operatorActionH {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) :
    embedDualH P (operatorActionH P θ u) = crackedOperator P θ u.1 :=
  embedDualH_operatorActionHFun P θ u

/-- Uniqueness characterization of `operatorActionH P θ u`. -/
theorem eq_operatorActionH_of_crackedOperator_eq {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) {u : operatorDomain P θ} {f : HSpace P}
    (h : crackedOperator P θ u.1 = embedDualH P f) :
    operatorActionH P θ u = f :=
  embedDualH_injective P ((embedDualH_operatorActionH P θ u).trans h)

/-- Variational pairing identity `crackedBilin P θ u.1 v = ⟪operatorActionH P θ u, v.valH⟫_ℝ`. -/
theorem crackedBilin_eq_inner_operatorActionH {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) (v : VSpace P) :
    crackedBilin P θ u.1 v = ⟪operatorActionH P θ u, v.valH⟫_ℝ := by
  have h := congrArg (fun ℓ : StrongDual ℝ (VSpace P) ↦ ℓ v) (embedDualH_operatorActionH P θ u)
  simpa only [embedDualH_apply, embedH_apply, crackedOperator_def] using h.symm

/-- Unbounded realization of `𝒜` as a partial linear operator `LinearPMap ℝ (HSpace P) (HSpace P)`
on `HSpace P` with domain `(operatorDomain P θ).map (embedH P).toLinearMap`. -/
@[expose] def crackedUnboundedOp {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    HSpace P →ₗ.[ℝ] HSpace P where
  domain := (operatorDomain P θ).map (embedH P).toLinearMap
  toFun :=
    (operatorActionH P θ).comp
      ((Submodule.equivMapOfInjective (embedH P).toLinearMap
        (embedH_injective P) (operatorDomain P θ)).symm.toLinearMap)

/-- Domain of `crackedUnboundedOp P θ`. -/
theorem domain_crackedUnboundedOp {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) :
    (crackedUnboundedOp P θ).domain = (operatorDomain P θ).map (embedH P).toLinearMap := rfl

@[simp]
theorem mem_crackedUnboundedOp_domain_iff {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (x : HSpace P) :
    x ∈ (crackedUnboundedOp P θ).domain ↔ ∃ u : operatorDomain P θ, u.1.valH = x := by
  rw [domain_crackedUnboundedOp, Submodule.mem_map]
  exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨⟨u, hu⟩, by simpa using h⟩, fun ⟨u, h⟩ ↦ ⟨u.1, u.2, by simpa using h⟩⟩

/-- Evaluation of `crackedUnboundedOp P θ` on `u.1.valH` for `u : operatorDomain P θ`. -/
theorem crackedUnboundedOp_apply_valH {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ)
    (hu : u.1.valH ∈ (crackedUnboundedOp P θ).domain :=
      (mem_crackedUnboundedOp_domain_iff P θ u.1.valH).mpr ⟨u, rfl⟩) :
    crackedUnboundedOp P θ ⟨u.1.valH, hu⟩ = operatorActionH P θ u := by
  change operatorActionH P θ
    ((Submodule.equivMapOfInjective (embedH P).toLinearMap (embedH_injective P)
      (operatorDomain P θ)).symm ⟨u.1.valH, hu⟩) = operatorActionH P θ u
  congr 1
  apply (Submodule.equivMapOfInjective (embedH P).toLinearMap (embedH_injective P)
    (operatorDomain P θ)).injective
  ext1
  rw [LinearEquiv.apply_symm_apply, Submodule.coe_equivMapOfInjective_apply]; simp

/-- Unique solvability of `𝒜 u = f` in `V'` for every `f : HSpace P` when all flexibilities `θ j`
are positive. -/
theorem existsUnique_crackedOperator_eq_embedDualH {m : ℕ} (P : CrackPartition m)
    {θ : Fin m → ℝ} (hθ : ∀ j : Fin m, 0 < θ j) (f : HSpace P) :
    ∃! u : VSpace P, crackedOperator P θ u = embedDualH P f :=
  ⟨(crackedOperatorCLE P hθ).symm (embedDualH P f),
    (crackedOperatorCLE P hθ).apply_symm_apply (embedDualH P f),
    fun _ hu ↦ ((crackedOperatorCLE P hθ).eq_symm_apply).2 hu⟩

/-- Solution in `operatorDomain P θ` to `𝒜 u = f` for `f : HSpace P`. -/
@[expose] def solveOperator {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (f : HSpace P) : operatorDomain P θ :=
  ⟨(crackedOperatorCLE P hθ).symm (embedDualH P f),
    (mem_operatorDomain_iff P θ _).mpr ⟨f, by
      rw [← crackedOperatorCLE_apply P hθ]
      exact (crackedOperatorCLE P hθ).apply_symm_apply (embedDualH P f)⟩⟩

/-- Definitional formula for `solveOperator`. -/
theorem solveOperator_def {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (f : HSpace P) :
    (solveOperator P hθ f).1 = (crackedOperatorCLE P hθ).symm (embedDualH P f) := rfl

@[simp]
theorem crackedOperator_solveOperator {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (f : HSpace P) :
    crackedOperator P θ (solveOperator P hθ f).1 = embedDualH P f := by
  rw [solveOperator_def, ← crackedOperatorCLE_apply P hθ]
  exact (crackedOperatorCLE P hθ).apply_symm_apply (embedDualH P f)

@[simp]
theorem operatorActionH_solveOperator {m : ℕ} (P : CrackPartition m) {θ : Fin m → ℝ}
    (hθ : ∀ j : Fin m, 0 < θ j) (f : HSpace P) :
    operatorActionH P θ (solveOperator P hθ f) = f :=
  eq_operatorActionH_of_crackedOperator_eq P θ (crackedOperator_solveOperator P hθ f)

end DomainAndSolvability

/-! ### Section 3: 1D Elliptic Bootstrap and `H⁴(lᵢ)` Subinterval Regularity -/

section RegularityAndAbsorption

/-- Re-exports `repValL` via `W1p.intervalRepresentativeL` on subinterval `i`. -/
theorem repValL_eq_intervalRepresentativeL {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repValL P i u =
      TauCeti.W1p.intervalRepresentativeL (p := 2) (P.node_lt_succ i)
        (TauCeti.Wkp.lowerOrder 1 (u i).wkp) := by
  refine ((TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.lowerOrder 1 (u i).wkp) (repValL P i u)).2 ?_).symm
  have h := repValL_ae_eq P i u
  rwa [valH_apply, SubintervalH2.val_def, ← TauCeti.Wkp.value_lowerOrder_one] at h

/-- Re-exports `repDeriv1L` via `Wkp.derivIntervalRepresentativeL` on subinterval `i`. -/
theorem repDeriv1L_eq_derivIntervalRepresentativeL {m : ℕ} (P : CrackPartition m)
    (i : Fin (m + 1)) (u : PiecewiseH2 P) :
    repDeriv1L P i u =
      TauCeti.Wkp.derivIntervalRepresentativeL (p := 2) (P.node_lt_succ i) (u i).wkp := by
  rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
  refine ((TauCeti.W1p.intervalRepresentativeL_eq_iff (p := 2) (P.node_lt_succ i)
    (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u i).wkp)
    (repDeriv1L P i u)).2 ?_).symm
  have h := repDeriv1L_ae_eq P i u
  rwa [deriv1H_apply, SubintervalH2.deriv1_def, ← TauCeti.Wkp.value_derivW1pL] at h

/-- Almost-everywhere evaluation of `deriv2H P u i` as `iteratedGradient 1 (u i).wkp _ 1`. -/
theorem deriv2H_ae_eq_iteratedGradient_one {m : ℕ} (P : CrackPartition m)
    (u : PiecewiseH2 P) (i : Fin (m + 1)) :
    (deriv2H P u i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 (u i).wkp x 1 := by
  filter_upwards [SubintervalH2.evalOneCLM.coeFn_compLpL (μ := volume.restrict (P.subinterval i))
    (p := 2) (TauCeti.Wkp.iteratedGradient 1 (u i).wkp)] with x hx2
  rw [deriv2H_apply, SubintervalH2.deriv2_def, hx2]; rfl

private lemma deriv2H_eq_gradient_derivW1pL_ae {m : ℕ} (P : CrackPartition m)
    (u : PiecewiseH2 P) (i : Fin (m + 1)) :
    (deriv2H P u i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      (TauCeti.W1p.gradient
        (TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (u i).wkp) : ℝ → ℝ) := by
  filter_upwards [deriv2H_ae_eq_iteratedGradient_one P u i,
    TauCeti.Wkp.gradient_derivW1pL_ae (p := 2) (a := P.node i.castSucc)
      (b := P.node i.succ) (u i).wkp] with x hx1 hx2
  exact hx1.trans hx2.symm

private def liftSmoothSubinterval {m : ℕ} (P : CrackPartition m) {i : Fin (m + 1)} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ P.subinterval i) : VSpace P :=
  let hsub : tsupport ψ ⊆ Set.Ioo 0 Real.pi := hψs.trans (P.subinterval_subset_Ioo i)
  VSpace.ofContDiffOn P (hψ.of_le (by simp)).contDiffOn
    (image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hsub h).1])
    (image_eq_zero_of_notMem_tsupport fun h ↦ by linarith [(hsub h).2])

private lemma integral_deriv2_smooth_eq_integral_val {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) (u : operatorDomain P θ) (i : Fin (m + 1))
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ P.subinterval i) :
    ∫ x in P.subinterval i, (u.1.deriv2H i : ℝ → ℝ) x * deriv (deriv ψ) x =
      ∫ x in P.subinterval i, (operatorActionH P θ u i : ℝ → ℝ) x * ψ x := by
  let v := liftSmoothSubinterval P hψ hψs
  have hrel := crackedBilin_eq_inner_operatorActionH P θ u v
  rw [crackedBilin_apply] at hrel
  have hj0 : ∀ j : Fin m, v.jumpDeriv1 j = 0 := fun j ↦
    VSpace.jumpDeriv1_ofContDiffOn P _ _ _ j
  simp only [hj0, mul_zero, Finset.sum_const_zero, add_zero, HSpace.inner_eq_sum] at hrel
  have hL_term : ∀ k : Fin (m + 1),
      ⟪u.1.deriv2H k, v.deriv2H k⟫_ℝ =
        ∫ x in P.subinterval k, (u.1.deriv2H k : ℝ → ℝ) x * deriv (deriv ψ) x := fun k ↦ by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [VSpace.deriv2H_ofContDiffOn_ae P (hψ.of_le (by simp)).contDiffOn _ _ k]
      with x hx
    rw [show v = liftSmoothSubinterval P hψ hψs from rfl, liftSmoothSubinterval, hx,
      RCLike.inner_apply, conj_trivial, mul_comm]
  have hR_term : ∀ k : Fin (m + 1),
      ⟪operatorActionH P θ u k, v.valH k⟫_ℝ =
        ∫ x in P.subinterval k, (operatorActionH P θ u k : ℝ → ℝ) x * ψ x := fun k ↦ by
    rw [MeasureTheory.L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [repValL_ae_eq P k v.toPiecewiseH2,
      ae_restrict_mem (measurableSet_Ioo : MeasurableSet (P.subinterval k))] with x hx hxk
    rw [VSpace.valH_def, hx, projIcc_of_mem (P.node_lt_succ k).le (Set.Ioo_subset_Icc_self hxk),
      ← v.evalVal_eq_repValL k (Set.Ioo_subset_Icc_self hxk)]
    rw [show v = liftSmoothSubinterval P hψ hψs from rfl, liftSmoothSubinterval,
      VSpace.evalVal_ofContDiffOn P _ _ _
        (P.closedSubinterval_subset_Icc k (Set.Ioo_subset_Icc_self hxk)),
      RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [hL_term, hR_term] at hrel
  have hL_zero : ∀ k ≠ i,
      ∫ x in P.subinterval k, (u.1.deriv2H k : ℝ → ℝ) x * deriv (deriv ψ) x = 0 :=
    fun k hik ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have hnot := (P.pairwise_disjoint_subinterval hik).notMem_of_mem_left hx
      simp [deriv_of_notMem_tsupport fun h ↦ hnot (hψs (tsupport_deriv_subset h))]
  have hR_zero : ∀ k ≠ i,
      ∫ x in P.subinterval k, (operatorActionH P θ u k : ℝ → ℝ) x * ψ x = 0 :=
    fun k hik ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have hnot := (P.pairwise_disjoint_subinterval hik).notMem_of_mem_left hx
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hnot (hψs h)]
  rw [Finset.sum_eq_single i (fun k _ hik ↦ hL_zero k hik) (fun hi ↦ absurd (Finset.mem_univ i) hi),
    Finset.sum_eq_single i (fun k _ hik ↦ hR_zero k hik) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    at hrel
  exact hrel

private lemma contDiff_deriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  hg.iterate_deriv 1

private lemma integral_subinterval_doublePrim {m : ℕ} (P : CrackPartition m) (i : Fin (m + 1))
    (f : SubintervalL2 P i) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ P.subinterval i) :
    let a := P.node i.castSucc
    let f1 : ℝ → ℝ := fun x ↦ ∫ s in a..x, (f : ℝ → ℝ) s
    let F2 : ℝ → ℝ := fun x ↦ ∫ s in a..x, f1 s
    ∫ x in P.subinterval i, F2 x * deriv (deriv ψ) x =
      ∫ x in P.subinterval i, (f : ℝ → ℝ) x * ψ x := by
  intro a f1 F2
  have hab : a < P.node i.succ := P.node_lt_succ i
  have hf_int : IntegrableOn (f : ℝ → ℝ) (P.subinterval i) volume :=
    (Lp.memLp f).integrable one_le_two
  have hf1_cont : ContinuousOn f1 (P.closedSubinterval i) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
      (P.left_mem_closedSubinterval i)
  have hf1_int : IntegrableOn f1 (P.subinterval i) volume :=
    hf1_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hF2_cont : ContinuousOn F2 (P.closedSubinterval i) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf1_int
      (P.left_mem_closedSubinterval i)
  have hw1 : HasWeakLineDerivOn volume (P.subintervalOpens i) F2 f1 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hf1_int
  have hw2 : HasWeakLineDerivOn volume (P.subintervalOpens i) f1 (f : ℝ → ℝ) 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hf_int
  have hψ0 : ∀ x ∉ P.subinterval i, ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hψs h)
  have hdψ0 : ∀ x ∉ P.subinterval i, deriv ψ x = 0 := fun x hx ↦
    deriv_of_notMem_tsupport (f := ψ) fun h ↦ hx (hψs h)
  have ha_mem : a ∉ P.subinterval i := fun h ↦ h.1.ne rfl
  have hb_mem : P.node i.succ ∉ P.subinterval i := fun h ↦ h.2.ne rfl
  have hibp1 := hw1.integral_deriv_smul_eq_sub hf1_int hF2_cont EventuallyEq.rfl hab.le
    ((contDiff_deriv_infty hψ).of_le (by simp))
  have hibp2 := hw2.integral_deriv_smul_eq_sub hf_int hf1_cont EventuallyEq.rfl hab.le
    (hψ.of_le (by simp))
  change ∫ t in a..P.node i.succ, deriv (deriv ψ) t • F2 t =
    deriv ψ (P.node i.succ) • F2 (P.node i.succ) -
      deriv ψ a • F2 a - ∫ t in a..P.node i.succ, deriv ψ t • f1 t at hibp1
  change ∫ t in a..P.node i.succ, deriv ψ t • f1 t =
    ψ (P.node i.succ) • f1 (P.node i.succ) -
      ψ a • f1 a - ∫ t in a..P.node i.succ, ψ t • (f : ℝ → ℝ) t at hibp2
  simp only [smul_eq_mul, hdψ0 a ha_mem, hdψ0 (P.node i.succ) hb_mem, hψ0 a ha_mem,
    hψ0 (P.node i.succ) hb_mem, zero_mul, sub_zero, zero_sub] at hibp1 hibp2
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  linarith [intervalIntegral.integral_congr (μ := volume) (a := a) (b := P.node i.succ)
      (fun t _ ↦ mul_comm (F2 t) (deriv (deriv ψ) t)),
    intervalIntegral.integral_congr (μ := volume) (a := a) (b := P.node i.succ)
      (fun t _ ↦ mul_comm (ψ t) ((f : ℝ → ℝ) t))]

private lemma integral_id_mul_deriv_compactSupport_eq_neg {a b : ℝ} (hab : a < b)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ Set.Ioo a b) :
    ∫ x, x * deriv g x = -∫ x, g x := by
  have hgc : HasCompactSupport g :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hgs.trans Set.Ioo_subset_Icc_self)
  obtain ⟨α, β, hsub, _⟩ :=
    IsCompact.exists_Icc_between (hgc.isCompact.insert ((a + b) / 2))
      (Set.insert_nonempty _ _) (Set.insert_subset ⟨by linarith, by linarith⟩ hgs)
  have hαβ : α ≤ β := ((hsub (Set.mem_insert _ _)).1.trans (hsub (Set.mem_insert _ _)).2).le
  have hg0 : ∀ t ∉ Set.Ioo α β, g t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ ht (hsub (Set.mem_insert_of_mem _ h))
  have hxdg0 : ∀ t ∉ Set.Ioo α β, t * deriv g t = 0 := fun t ht ↦ by
    simp [deriv_of_notMem_tsupport (f := g) fun h ↦ ht (hsub (Set.mem_insert_of_mem _ h))]
  have hset1 : ∫ t, t * deriv g t = ∫ t in α..β, t * deriv g t := by
    rw [intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo α β) hxdg0]
  have hset2 : ∫ t, g t = ∫ t in α..β, g t := by
    rw [intervalIntegral.integral_of_le hαβ, integral_Ioc_eq_integral_Ioo,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioo α β) hg0]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ ↦ t) (u' := fun _ ↦ 1) (v := g) (v' := deriv g)
    (fun t _ ↦ hasDerivAt_id t) (fun t _ ↦ ((hg.differentiable (by simp)) t).hasDerivAt)
    (continuous_const.intervalIntegrable α β)
    ((contDiff_deriv_infty hg).continuous.intervalIntegrable α β)
  simp only [one_mul, hg0 α (by simp), hg0 β (by simp), mul_zero, sub_zero, zero_sub] at hibp
  rw [hset1, hibp, hset2]

private lemma exists_ae_eq_affine_of_integral_deriv2_eq_zero {a b : ℝ} (hab : a < b)
    {h : ℝ → ℝ} (hh : LocallyIntegrableOn h (Set.Ioo a b) volume)
    (horth : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo a b →
      ∫ x, deriv (deriv ψ) x • h x = 0) :
    ∃ α β : ℝ, h =ᵐ[volume.restrict (Set.Ioo a b)] fun x ↦ α + β * x := by
  let Ω : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
  let β_bump : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 8, (b - a) / 4, by linarith, by linarith⟩
  have hrOut : β_bump.rOut = (b - a) / 4 := rfl
  let ρ : ℝ → ℝ := β_bump.normed volume
  have hρ_cd : ContDiff ℝ ∞ ρ := β_bump.contDiff_normed
  have hρ_cs : HasCompactSupport ρ := β_bump.hasCompactSupport_normed
  have hρ_ts : tsupport ρ ⊆ Set.Ioo a b := by
    rw [show ρ = β_bump.normed volume from rfl, β_bump.tsupport_normed_eq, hrOut,
      Real.closedBall_eq_Icc]
    exact Set.Icc_subset_Ioo (by linarith) (by linarith)
  have hρ_int : ∫ x, ρ x = 1 := β_bump.integral_normed
  let dρ_tf : 𝓓(Ω, ℝ) := ⟨deriv ρ, contDiff_deriv_infty hρ_cd, hρ_cs.deriv,
    tsupport_deriv_subset.trans hρ_ts⟩
  have hdρh_i : Integrable (fun x ↦ deriv ρ x * h x) volume := TestFunction.integrable_smul dρ_tf hh
  let B : ℝ := -(∫ x, deriv ρ x * h x)
  have hfirst : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo a b →
      ∫ x, deriv φ x • (h x - B * x) = 0 := by
    intro φ hφ hφs
    have hφc : HasCompactSupport φ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport φ) (hφs.trans Set.Ioo_subset_Icc_self)
    have hφi : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hφc
    have hρi : Integrable ρ volume := hρ_cd.continuous.integrable_of_hasCompactSupport hρ_cs
    let c := ∫ y, φ y
    let φ₀ : ℝ → ℝ := fun x ↦ φ x - c * ρ x
    have hφ₀_cd : ContDiff ℝ ∞ φ₀ := hφ.sub (contDiff_const.mul hρ_cd)
    have hφ₀_ts : tsupport φ₀ ⊆ Set.Ioo a b :=
      (tsupport_sub _ _).trans (Set.union_subset hφs
        ((tsupport_mul_subset_right (f := fun _ : ℝ ↦ c)).trans hρ_ts))
    have hφ₀_int : ∫ x, φ₀ x = 0 := by
      have hs := integral_sub hφi (hρi.const_mul c)
      simpa only [φ₀, Pi.sub_apply, MeasureTheory.integral_const_mul, hρ_int, mul_one, c,
        sub_self] using hs
    obtain ⟨ψ, hψ_cd, hψ_ts, hψ_d⟩ :=
      hφ₀_cd.exists_contDiff_deriv_eq_of_integral_eq_zero hφ₀_ts hφ₀_int
    have hdφ : ∀ x, deriv φ x = deriv (deriv ψ) x + c * deriv ρ x := fun x ↦ by
      have h1 : φ = φ₀ + fun y ↦ c * ρ y := by ext y; simp [φ₀]
      have hd1 := ((hφ₀_cd.differentiable (by simp) x).hasDerivAt.add
        (((hρ_cd.differentiable (by simp) x).hasDerivAt).const_mul c)).deriv
      rw [h1]; simpa only [hψ_d] using hd1
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψ_ts.trans Set.Ioo_subset_Icc_self)
    let ddψ_tf : 𝓓(Ω, ℝ) := ⟨deriv (deriv ψ), contDiff_deriv_infty (contDiff_deriv_infty hψ_cd),
      hψc.deriv.deriv, tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hψ_ts)⟩
    have hddψh_i : Integrable (fun x ↦ deriv (deriv ψ) x * h x) volume :=
      TestFunction.integrable_smul ddψ_tf hh
    have hdφh_eq : ∫ x, deriv φ x * h x = -c * B := by
      have hcongr : ∫ x, deriv φ x * h x =
          ∫ x, (deriv (deriv ψ) x * h x + c * (deriv ρ x * h x)) :=
        MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ by
          dsimp only; rw [hdφ x]; ring)
      have hadd := integral_add hddψh_i (hdρh_i.const_mul c)
      change ∫ x, (deriv (deriv ψ) x * h x + c * (deriv ρ x * h x)) = _ at hadd
      have h0 : ∫ x, deriv (deriv ψ) x * h x = 0 := by
        simpa only [smul_eq_mul] using horth ψ hψ_cd hψ_ts
      rw [hcongr, hadd, h0, MeasureTheory.integral_const_mul]; dsimp [B]; ring
    have hdφh_i : Integrable (fun x ↦ deriv φ x * h x) volume :=
      (hddψh_i.add (hdρh_i.const_mul c)).congr (ae_of_all _ fun x ↦ by dsimp; rw [hdφ x]; ring)
    have hxdφ_i : Integrable (fun x ↦ deriv φ x * (B * x)) volume :=
      ((contDiff_deriv_infty hφ).continuous.mul
        (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport hφc.deriv.mul_right
    have hxdφ_eq : ∫ x, deriv φ x * (B * x) = -c * B := by
      have hcongr : ∫ x, deriv φ x * (B * x) = ∫ x, B * (x * deriv φ x) :=
        MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ by ring)
      rw [hcongr, MeasureTheory.integral_const_mul,
        integral_id_mul_deriv_compactSupport_eq_neg hab hφ hφs]
      dsimp [c]; ring
    have hsub := integral_sub hdφh_i hxdφ_i
    change ∫ x, (deriv φ x * h x - deriv φ x * (B * x)) = _ at hsub
    have hcongr : ∫ x, deriv φ x • (h x - B * x) =
        ∫ x, (deriv φ x * h x - deriv φ x * (B * x)) :=
      MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
    rw [hcongr, hsub, hdφh_eq, hxdφ_eq, sub_self]
  have hloc : LocallyIntegrableOn (fun x ↦ h x - B * x) (Set.Ioo a b) volume :=
    hh.sub ((continuous_const.mul continuous_id).continuousOn.locallyIntegrableOn measurableSet_Ioo)
  obtain ⟨α, hα⟩ := hloc.exists_ae_eq_const_Ioo_of_integral_deriv_smul_eq_zero hfirst
  refine ⟨α, B, ?_⟩
  filter_upwards [hα] with x hx
  have h0 : h x - B * x = α := hx
  linarith

private lemma exists_subintervalH2_deriv2_of_mem_operatorDomain {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) (u : operatorDomain P θ) (i : Fin (m + 1)) :
    ∃ m₂ : SubintervalH2 P i,
      m₂.val = u.1.deriv2H i ∧ m₂.deriv2 = operatorActionH P θ u i := by
  let a := P.node i.castSucc
  have hab : a < P.node i.succ := P.node_lt_succ i
  let f : SubintervalL2 P i := operatorActionH P θ u i
  have hf_int : IntegrableOn (f : ℝ → ℝ) (P.subinterval i) volume :=
    (Lp.memLp f).integrable one_le_two
  let f1 : ℝ → ℝ := fun x ↦ ∫ s in a..x, (f : ℝ → ℝ) s
  let F2 : ℝ → ℝ := fun x ↦ ∫ s in a..x, f1 s
  have hf1_cont : ContinuousOn f1 (P.closedSubinterval i) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf_int
      (P.left_mem_closedSubinterval i)
  have hf1_int : IntegrableOn f1 (P.subinterval i) volume :=
    hf1_cont.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hF2_cont : ContinuousOn F2 (P.closedSubinterval i) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hf1_int
      (P.left_mem_closedSubinterval i)
  have hw2 : HasWeakLineDerivOn volume (P.subintervalOpens i) f1 (f : ℝ → ℝ) 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hf_int
  have hw1 : HasWeakLineDerivOn volume (P.subintervalOpens i) F2 f1 1 :=
    hasWeakLineDerivOn_intervalIntegral_left hf1_int
  have hdiff_loc : LocallyIntegrableOn (fun x ↦ (u.1.deriv2H i : ℝ → ℝ) x - F2 x)
      (P.subinterval i) volume :=
    (Lp.locallyIntegrableOn (u.1.deriv2H i) one_le_two).sub
      ((hF2_cont.mono Set.Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
  have horth : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ P.subinterval i →
      ∫ x, deriv (deriv ψ) x • ((u.1.deriv2H i : ℝ → ℝ) x - F2 x) = 0 := by
    intro ψ hψ hψs
    have hψc : HasCompactSupport ψ :=
      isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Set.Ioo_subset_Icc_self)
    let ddψ_tf : 𝓓(P.subintervalOpens i, ℝ) := ⟨deriv (deriv ψ),
      contDiff_deriv_infty (contDiff_deriv_infty hψ), hψc.deriv.deriv,
      tsupport_deriv_subset.trans (tsupport_deriv_subset.trans hψs)⟩
    have hi1 : IntegrableOn (fun x ↦ (u.1.deriv2H i : ℝ → ℝ) x * deriv (deriv ψ) x)
        (P.subinterval i) volume := by
      have hg := TestFunction.integrable_smul ddψ_tf
        (Lp.locallyIntegrableOn (u.1.deriv2H i) one_le_two)
      exact (hg.congr (ae_of_all _ fun x ↦ by
        dsimp [ddψ_tf]; rw [mul_comm])).integrableOn
    have hi2 : IntegrableOn (fun x ↦ F2 x * deriv (deriv ψ) x) (P.subinterval i) volume :=
      (hF2_cont.mul (contDiff_deriv_infty (contDiff_deriv_infty hψ)).continuous.continuousOn
        ).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    have hcompl : ∀ x ∉ P.subinterval i,
        deriv (deriv ψ) x • ((u.1.deriv2H i : ℝ → ℝ) x - F2 x) = 0 := fun x hx ↦ by
      simp [deriv_of_notMem_tsupport (f := deriv ψ) fun h ↦ hx (hψs (tsupport_deriv_subset h))]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hcongr : ∫ x in P.subinterval i,
        deriv (deriv ψ) x • ((u.1.deriv2H i : ℝ → ℝ) x - F2 x) =
        ∫ x in P.subinterval i,
          ((u.1.deriv2H i : ℝ → ℝ) x * deriv (deriv ψ) x - F2 x * deriv (deriv ψ) x) :=
      integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_eq_mul]; ring)
    have hsub := integral_sub hi1 hi2
    change ∫ x in P.subinterval i,
      ((u.1.deriv2H i : ℝ → ℝ) x * deriv (deriv ψ) x - F2 x * deriv (deriv ψ) x) = _ at hsub
    have h1 := integral_deriv2_smooth_eq_integral_val P θ u i hψ hψs
    have h2 := integral_subinterval_doublePrim P i f hψ hψs
    dsimp [f, F2, f1] at h2
    rw [hcongr, hsub, h1, h2, sub_self]
  obtain ⟨α, β, hae_aff⟩ := exists_ae_eq_affine_of_integral_deriv2_eq_zero hab hdiff_loc horth
  let mVal : ℝ → ℝ := fun x ↦ F2 x + α + β * x
  let mDeriv1 : ℝ → ℝ := fun x ↦ f1 x + β
  have hmVal_ae : (u.1.deriv2H i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)] mVal := by
    filter_upwards [hae_aff] with x hx; dsimp [mVal]; linarith
  have hmVal_memLp : MemLp mVal 2 (volume.restrict (P.subinterval i)) :=
    ((hF2_cont.add continuousOn_const).add
      (continuous_const.mul continuous_id).continuousOn).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  have hmDeriv1_memLp : MemLp mDeriv1 2 (volume.restrict (P.subinterval i)) :=
    (hf1_cont.add continuousOn_const).memLp_restrict_of_subset_isCompact
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self 2
  have haff_weak1 : HasWeakLineDerivOn volume (P.subintervalOpens i)
      (fun x : ℝ ↦ α + β * x) (fun _ ↦ β) 1 := by
    refine hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuous_const.add (continuous_const.mul continuous_id)
        ).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      (locallyIntegrableOn_const β) fun x _ ↦ ?_
    have hd : HasDerivAt (fun y : ℝ ↦ α + β * y) β x := by
      simpa using ((hasDerivAt_id x).const_mul β).const_add α
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd_mVal : HasWeakLineDerivOn volume (P.subintervalOpens i) mVal mDeriv1 1 :=
    (hw1.add haff_weak1).congr_ae (ae_of_all _ fun x ↦ by dsimp [mVal]; ring)
  have hd_mDeriv1 : HasWeakLineDerivOn volume (P.subintervalOpens i) mDeriv1 (f : ℝ → ℝ) 1 :=
    (hw2.add (hasWeakLineDerivOn_const (μ := volume) (Ω := P.subintervalOpens i)
      (v := (1 : ℝ)) β)).congr_ae_deriv (ae_of_all _ fun _ ↦ by simp)
  obtain ⟨w, hw0, -, hw2_ae⟩ := TauCeti.Wkp.exists_two_of_hasWeakLineDerivOn
    hmVal_memLp hmDeriv1_memLp (Lp.memLp f) hd_mVal hd_mDeriv1
  refine ⟨⟨w⟩, Lp.ext (by rw [SubintervalH2.val_def]; exact hw0.trans hmVal_ae.symm), Lp.ext ?_⟩
  filter_upwards [SubintervalH2.evalOneCLM.coeFn_compLpL
    (μ := volume.restrict (P.subinterval i)) (p := 2) (TauCeti.Wkp.iteratedGradient 1 w),
    hw2_ae] with x hx1 hx2
  rw [SubintervalH2.deriv2_def, hx1]; exact hx2

/-- Existence and uniqueness of the bending-moment lift `m₂ : PiecewiseH2 P` for any
`u : operatorDomain P θ`: `valH P m₂ = u.1.deriv2H` and `deriv2H P m₂ = operatorActionH P θ u`. -/
theorem existsUnique_bendingMomentH2 {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) :
    ∃! m₂ : PiecewiseH2 P,
      valH P m₂ = u.1.deriv2H ∧ deriv2H P m₂ = operatorActionH P θ u := by
  let m₂ : PiecewiseH2 P := WithLp.toLp 2 fun i ↦
    (exists_subintervalH2_deriv2_of_mem_operatorDomain P θ u i).choose
  have hm_val : valH P m₂ = u.1.deriv2H := by
    ext1 i; rw [valH_apply]
    exact (exists_subintervalH2_deriv2_of_mem_operatorDomain P θ u i).choose_spec.1
  have hm_d2 : deriv2H P m₂ = operatorActionH P θ u := by
    ext1 i; rw [deriv2H_apply]
    exact (exists_subintervalH2_deriv2_of_mem_operatorDomain P θ u i).choose_spec.2
  exact ⟨m₂, ⟨hm_val, hm_d2⟩, fun m₂' hm₂' ↦ valH_injective P (hm₂'.1.trans hm_val.symm)⟩

/-- Canonical bending-moment lift `u'' ∈ ⨁ i, H²(lᵢ)` of `u : operatorDomain P θ`. -/
def bendingMomentH2 {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) : PiecewiseH2 P :=
  (existsUnique_bendingMomentH2 P θ u).choose

@[simp]
theorem valH_bendingMomentH2 {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) :
    valH P (bendingMomentH2 P θ u) = u.1.deriv2H :=
  (existsUnique_bendingMomentH2 P θ u).choose_spec.1.1

@[simp]
theorem deriv2H_bendingMomentH2 {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) :
    deriv2H P (bendingMomentH2 P θ u) = operatorActionH P θ u :=
  (existsUnique_bendingMomentH2 P θ u).choose_spec.1.2

/-- Uniqueness of `bendingMomentH2 P θ u` from its `L²` value family `u.1.deriv2H`. -/
theorem eq_bendingMomentH2_of_valH_eq {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) {m₂ : PiecewiseH2 P} (hm₂ : valH P m₂ = u.1.deriv2H) :
    m₂ = bendingMomentH2 P θ u :=
  valH_injective P (hm₂.trans (valH_bendingMomentH2 P θ u).symm)

/-! #### Genuine `H⁴(lᵢ) = W^{4,2}(lᵢ)` Subinterval Regularity -/

private lemma exists_wkp_succ_of_hasWeakLineDerivOn_one {a b : ℝ} {k : ℕ}
    {g : Lp ℝ 2 (volume.restrict ((⟨Set.Ioo a b, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ))}
    (d : TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 k)
    (hd : HasWeakLineDerivOn volume ⟨Set.Ioo a b, isOpen_Ioo⟩ g (TauCeti.Wkp.value k d) 1) :
    ∃ w : TauCeti.Wkp volume ⟨Set.Ioo a b, isOpen_Ioo⟩ 2 (k + 1),
      TauCeti.Wkp.value (k + 1) w = g := by
  refine (TauCeti.Wkp.exists_value_eq_iff_forall_exists_hasWeakLineDerivOn k g).2 fun c ↦
    ⟨c • d, ?_⟩
  have hsmul := hd.smul_direction c
  simp only [smul_eq_mul, mul_one] at hsmul
  rw [TauCeti.Wkp.value_smul]
  exact hsmul.congr_ae_deriv (Lp.coeFn_smul c (TauCeti.Wkp.value k d)).symm

/-- Subinterval `H⁴(lᵢ)` regularity: for every `u : operatorDomain P θ`
and subinterval `i : Fin (m + 1)`, there exists a unique
`w₄ : TauCeti.Wkp volume (P.subintervalOpens i) 2 4` whose second lower-order projection recovers
`(u.1.toPiecewiseH2 i).wkp`. -/
theorem existsUnique_wkpFour_of_mem_operatorDomain {m : ℕ} (P : CrackPartition m)
    (θ : Fin m → ℝ) (u : operatorDomain P θ) (i : Fin (m + 1)) :
    ∃! w₄ : TauCeti.Wkp volume (P.subintervalOpens i) 2 4,
      TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 w₄) = (u.1.toPiecewiseH2 i).wkp := by
  let Ω : Opens ℝ := P.subintervalOpens i
  let u₂ := (u.1.toPiecewiseH2 i).wkp
  let m₂ := (bendingMomentH2 P θ u i).wkp
  have hm₂_val_ae : (TauCeti.Wkp.value 2 m₂ : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u₂ x 1 := by
    have h := congrArg (fun z : HSpace P ↦ z i) (valH_bendingMomentH2 P θ u)
    rw [valH_apply, SubintervalH2.val_def, VSpace.deriv2H_def] at h
    rw [h]
    exact deriv2H_ae_eq_iteratedGradient_one P u.1.toPiecewiseH2 i
  let u' : Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) :=
    TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u₂)
  have hu'_m₂ : HasWeakLineDerivOn volume Ω u' (TauCeti.Wkp.value 2 m₂) 1 :=
    (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder u₂).congr_ae_deriv hm₂_val_ae.symm
  obtain ⟨u'₃, hu'₃⟩ := exists_wkp_succ_of_hasWeakLineDerivOn_one m₂ hu'_m₂
  have hu_u'₃ : HasWeakLineDerivOn volume Ω (TauCeti.Wkp.value 2 u₂)
      (TauCeti.Wkp.value 3 u'₃) 1 := by
    rw [hu'₃, ← TauCeti.Wkp.value_lowerOrder_one]
    simpa using (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.lowerOrder 1 u₂)).hasWeakLineDerivOn 1
  obtain ⟨w₄, hw₄⟩ := exists_wkp_succ_of_hasWeakLineDerivOn_one u'₃ hu_u'₃
  have hlo : TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 w₄) = u₂ :=
    TauCeti.Wkp.ext 2 (by rw [← TauCeti.Wkp.value_succ 2, ← TauCeti.Wkp.value_succ 3, hw₄])
  exact ⟨w₄, hlo, fun w₄' hw₄' ↦
    TauCeti.Wkp.ext_lowerOrder 3 (TauCeti.Wkp.ext_lowerOrder 2 (hw₄'.trans hlo.symm))⟩

/-- Canonical `W^{4,2}(lᵢ)` Sobolev element associated with `u : operatorDomain P θ` on the `i`-th
subinterval `lᵢ`. -/
def wkpFour {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ) (u : operatorDomain P θ)
    (i : Fin (m + 1)) : TauCeti.Wkp volume (P.subintervalOpens i) 2 4 :=
  (existsUnique_wkpFour_of_mem_operatorDomain P θ u i).choose

@[simp]
theorem lowerOrder_wkpFour {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) (i : Fin (m + 1)) :
    TauCeti.Wkp.lowerOrder 2 (TauCeti.Wkp.lowerOrder 3 (wkpFour P θ u i)) =
      (u.1.toPiecewiseH2 i).wkp :=
  (existsUnique_wkpFour_of_mem_operatorDomain P θ u i).choose_spec.1

/-- Evaluation of a 4th-order one-dimensional iterated gradient at `(1, 1, 1)`. -/
@[expose] def evalFourOneCLM : TauCeti.IteratedGradient ℝ 3 →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
    ((ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ 1) (1 : ℝ)).comp
      (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ 2) (1 : ℝ)))

/-- Applying `evalFourOneCLM` evaluates a 4th-order one-dimensional iterated gradient at
`(1, 1, 1)`. -/
theorem evalFourOneCLM_apply (A : TauCeti.IteratedGradient ℝ 3) :
    evalFourOneCLM A = ((A 1) 1) 1 := rfl

/-- Scalar 4th weak derivative `u'''' ∈ L²(lᵢ)` extracted from `wkpFour P θ u i`. -/
def wkpFourDeriv4L2 {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) (i : Fin (m + 1)) : SubintervalL2 P i :=
  evalFourOneCLM.compLpL 2 (volume.restrict (P.subinterval i))
    (TauCeti.Wkp.iteratedGradient 3 (wkpFour P θ u i))

/-- On each subinterval `lᵢ`, the scalar 4th weak derivative of `wkpFour P θ u i` equals
`operatorActionH P θ u i` in `SubintervalL2 P i` (`𝒜 u = u''''` a.e. on `lᵢ`). -/
theorem wkpFourDeriv4L2_eq_operatorActionH {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    (u : operatorDomain P θ) (i : Fin (m + 1)) :
    wkpFourDeriv4L2 P θ u i = operatorActionH P θ u i := by
  let Ω : Opens ℝ := P.subintervalOpens i
  let w₄ := wkpFour P θ u i
  let w₃ := TauCeti.Wkp.lowerOrder 3 w₄
  let u₂ := (u.1.toPiecewiseH2 i).wkp
  let m₂ := (bendingMomentH2 P θ u i).wkp
  have hw₂ : TauCeti.Wkp.lowerOrder 2 w₃ = u₂ := lowerOrder_wkpFour P θ u i
  let eval2 : TauCeti.IteratedGradient ℝ 1 →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let eval3 : TauCeti.IteratedGradient ℝ 2 →L[ℝ] ℝ :=
    eval2.comp (ContinuousLinearMap.apply ℝ (TauCeti.IteratedGradient ℝ 1) (1 : ℝ))
  have hm₂_val_ae : (TauCeti.Wkp.value 2 m₂ : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      fun x ↦ eval2 (TauCeti.Wkp.iteratedGradient 1 u₂ x) := by
    have h := congrArg (fun z : HSpace P ↦ z i) (valH_bendingMomentH2 P θ u)
    rw [valH_apply, SubintervalH2.val_def, VSpace.deriv2H_def] at h
    rw [h]
    exact deriv2H_ae_eq_iteratedGradient_one P u.1.toPiecewiseH2 i
  have hw_step2 : HasWeakLineDerivOn volume Ω
      (fun x ↦ eval2 (TauCeti.Wkp.iteratedGradient 1 u₂ x))
      (fun x ↦ eval3 (TauCeti.Wkp.iteratedGradient 2 w₃ x)) 1 := by
    have h := ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 1 w₃).clm_comp eval2
      ).hasWeakLineDerivOn 1
    rwa [hw₂] at h
  have hm₂_step1 : HasWeakLineDerivOn volume Ω
      (TauCeti.Wkp.value 2 m₂) (TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 m₂)) 1 := by
    rw [← TauCeti.Wkp.value_lowerOrder_one]
    simpa using (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.lowerOrder 1 m₂)).hasWeakLineDerivOn 1
  have hae3 := hm₂_step1.ae_eq (hw_step2.congr_ae hm₂_val_ae.symm)
  have hw_step3 : HasWeakLineDerivOn volume Ω
      (fun x ↦ eval3 (TauCeti.Wkp.iteratedGradient 2 w₃ x))
      (fun x ↦ evalFourOneCLM (TauCeti.Wkp.iteratedGradient 3 w₄ x)) 1 :=
    ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 2 w₄).clm_comp eval3).hasWeakLineDerivOn 1
  have hae4 := (hw_step3.congr_ae hae3.symm).ae_eq
    (TauCeti.Wkp.hasWeakLineDerivOn_gradient_lowerOrder m₂)
  have hf_ae : (operatorActionH P θ u i : ℝ → ℝ) =ᵐ[volume.restrict (P.subinterval i)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 m₂ x 1 := by
    rw [← deriv2H_bendingMomentH2 P θ u]
    exact deriv2H_ae_eq_iteratedGradient_one P (bendingMomentH2 P θ u) i
  apply Lp.ext
  filter_upwards [evalFourOneCLM.coeFn_compLpL (μ := volume.restrict (P.subinterval i)) (p := 2)
    (TauCeti.Wkp.iteratedGradient 3 w₄), hae4, hf_ae] with x hx1 hx2 hx3
  rw [wkpFourDeriv4L2, hx1, hx2, hx3]

/-! #### Integration by Parts `\eqref{var:eq62}` -/

/-- Auxiliary crack bending-moment × slope jump pairing difference at `x_{j+1}`. -/
@[expose] def crackMomentSlopeDiff {m : ℕ} (P : CrackPartition m) (m₂ : PiecewiseH2 P)
    (v : VSpace P) (j : Fin m) : ℝ :=
  repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ *
      repDeriv1L P j.succ v.toPiecewiseH2
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ -
    repValL P j.castSucc m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ *
      repDeriv1L P j.castSucc v.toPiecewiseH2
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩

/-- Definitional formula for `crackMomentSlopeDiff`. -/
theorem crackMomentSlopeDiff_def {m : ℕ} (P : CrackPartition m) (m₂ : PiecewiseH2 P)
    (v : VSpace P) (j : Fin m) :
    crackMomentSlopeDiff P m₂ v j =
      repValL P j.succ m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ *
          repDeriv1L P j.succ v.toPiecewiseH2
            ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩ -
        repValL P j.castSucc m₂ ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ *
          repDeriv1L P j.castSucc v.toPiecewiseH2
            ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩ := rfl

private lemma inner_subinterval_m2_val_deriv2 {m : ℕ} (P : CrackPartition m)
    (m₂ : PiecewiseH2 P) (v : VSpace P) (i : Fin (m + 1)) :
    let a : P.closedSubinterval i := ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩
    let b : P.closedSubinterval i := ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩
    ⟪valH P m₂ i, v.deriv2H i⟫_ℝ =
      ⟪deriv2H P m₂ i, v.valH i⟫_ℝ +
        (repValL P i m₂ b * repDeriv1L P i v.toPiecewiseH2 b -
          repValL P i m₂ a * repDeriv1L P i v.toPiecewiseH2 a) -
        (repDeriv1L P i m₂ b * v.evalVal (P.node i.succ) -
          repDeriv1L P i m₂ a * v.evalVal (P.node i.castSucc)) := by
  intro a b
  have hab : P.node i.castSucc < P.node i.succ := P.node_lt_succ i
  let mW1 : TauCeti.W1p volume (P.subintervalOpens i) 2 := TauCeti.Wkp.lowerOrder 1 (m₂ i).wkp
  let m'W1 : TauCeti.W1p volume (P.subintervalOpens i) 2 :=
    TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (m₂ i).wkp
  let vW1 : TauCeti.W1p volume (P.subintervalOpens i) 2 :=
    TauCeti.Wkp.lowerOrder 1 (v.toPiecewiseH2 i).wkp
  let v'W1 : TauCeti.W1p volume (P.subintervalOpens i) 2 :=
    TauCeti.Wkp.derivW1pL (P.node i.castSucc) (P.node i.succ) 2 (v.toPiecewiseH2 i).wkp
  have hibp1 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab mW1 v'W1
  have hibp2 := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab m'W1 vW1
  have h1 : ⟪valH P m₂ i, v.deriv2H i⟫_ℝ =
      ∫ t in P.node i.castSucc..P.node i.succ,
        TauCeti.W1p.intervalRepresentativeL hab mW1 (projIcc _ _ hab.le t) *
          TauCeti.W1p.gradient v'W1 t := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [repValL_ae_eq P i m₂,
      deriv2H_eq_gradient_derivW1pL_ae P v.toPiecewiseH2 i] with t ht1 ht2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, ht1, VSpace.deriv2H_def, ht2,
      repValL_eq_intervalRepresentativeL]
  have h2 : ∫ t in P.node i.castSucc..P.node i.succ,
      TauCeti.W1p.gradient mW1 t *
        TauCeti.W1p.intervalRepresentativeL hab v'W1 (projIcc _ _ hab.le t) =
      ∫ t in P.node i.castSucc..P.node i.succ,
        TauCeti.W1p.intervalRepresentativeL hab m'W1 (projIcc _ _ hab.le t) *
          TauCeti.W1p.gradient vW1 t := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (p := 2)
        hab (m₂ i).wkp,
      TauCeti.Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL (p := 2)
        hab (v.toPiecewiseH2 i).wkp] with t hm' hv'
    rw [TauCeti.Wkp.derivIntervalRepresentativeL_def] at hm' hv'
    rw [hm', hv']
  have h3 : ⟪deriv2H P m₂ i, v.valH i⟫_ℝ =
      ∫ t in P.node i.castSucc..P.node i.succ,
        TauCeti.W1p.gradient m'W1 t *
          TauCeti.W1p.intervalRepresentativeL hab vW1 (projIcc _ _ hab.le t) := by
    rw [MeasureTheory.L2.inner_def, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [deriv2H_eq_gradient_derivW1pL_ae P m₂ i,
      repValL_ae_eq P i v.toPiecewiseH2] with t ht1 ht2
    rw [RCLike.inner_apply, conj_trivial, mul_comm, ht1, VSpace.valH_def, ht2,
      repValL_eq_intervalRepresentativeL]
  rw [TauCeti.W1p.intervalTraceL_apply, TauCeti.W1p.intervalTraceL_apply] at hibp1 hibp2
  have hm_a : TauCeti.W1p.intervalRepresentativeL hab mW1 a = repValL P i m₂ a :=
    congrArg (· a) (repValL_eq_intervalRepresentativeL P i m₂).symm
  have hm_b : TauCeti.W1p.intervalRepresentativeL hab mW1 b = repValL P i m₂ b :=
    congrArg (· b) (repValL_eq_intervalRepresentativeL P i m₂).symm
  have hv_a : TauCeti.W1p.intervalRepresentativeL hab vW1 a = repValL P i v.toPiecewiseH2 a :=
    congrArg (· a) (repValL_eq_intervalRepresentativeL P i v.toPiecewiseH2).symm
  have hv_b : TauCeti.W1p.intervalRepresentativeL hab vW1 b = repValL P i v.toPiecewiseH2 b :=
    congrArg (· b) (repValL_eq_intervalRepresentativeL P i v.toPiecewiseH2).symm
  have hm'_a : TauCeti.W1p.intervalRepresentativeL hab m'W1 a = repDeriv1L P i m₂ a := by
    rw [repDeriv1L_eq_derivIntervalRepresentativeL, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hm'_b : TauCeti.W1p.intervalRepresentativeL hab m'W1 b = repDeriv1L P i m₂ b := by
    rw [repDeriv1L_eq_derivIntervalRepresentativeL, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hv'_a : TauCeti.W1p.intervalRepresentativeL hab v'W1 a =
      repDeriv1L P i v.toPiecewiseH2 a := by
    rw [repDeriv1L_eq_derivIntervalRepresentativeL, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hv'_b : TauCeti.W1p.intervalRepresentativeL hab v'W1 b =
      repDeriv1L P i v.toPiecewiseH2 b := by
    rw [repDeriv1L_eq_derivIntervalRepresentativeL, TauCeti.Wkp.derivIntervalRepresentativeL_def]
  have hva := (v.evalVal_eq_repValL i (P.left_mem_closedSubinterval i)).symm
  have hvb := (v.evalVal_eq_repValL i (P.right_mem_closedSubinterval i)).symm
  rw [h1, hibp1, h2, hibp2, ← h3]
  dsimp only [a, b] at hm_a hm_b hv_a hv_b hm'_a hm'_b hv'_a hv'_b hva hvb ⊢
  rw [hm_a, hm_b, hv_a, hv_b, hm'_a, hm'_b, hv'_a, hv'_b, hva, hvb]; ring

private lemma fin_telescoping_boundary_sum :
    ∀ (m : ℕ) (L R : Fin (m + 1) → ℝ),
      ∑ i : Fin (m + 1), (R i - L i) =
        (R (Fin.last m) - L 0) - ∑ j : Fin m, (L j.succ - R j.castSucc)
  | 0, L, R => by simp
  | m + 1, L, R => by
    have hL1 := Fin.sum_univ_castSucc (n := m + 1) fun i ↦ R i - L i
    have hstep := fin_telescoping_boundary_sum m (fun i ↦ L i.castSucc) (fun i ↦ R i.castSucc)
    simp only [Fin.castSucc_zero] at hstep
    have hR1 := Fin.sum_univ_castSucc (n := m) fun j : Fin (m + 1) ↦ L j.succ - R j.castSucc
    simp only [Fin.succ_castSucc] at hR1
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast] at hR1; linarith

/-- **Piecewise fourth-order integration-by-parts identity:**
for any `u, v : VSpace P` and `m₂ : PiecewiseH2 P` satisfying `valH P m₂ = u.deriv2H`,
`crackedBilin P θ u v` expands into `⟪deriv2H P m₂, v.valH⟫_ℝ` plus the boundary and interior
crack terms at `0`, `π`, and `x₁, …, xₘ`. -/
theorem crackedBilin_eq_inner_add_boundary_terms {m : ℕ} (P : CrackPartition m) (θ : Fin m → ℝ)
    {u : VSpace P} {m₂ : PiecewiseH2 P} (hm₂ : valH P m₂ = u.deriv2H) (v : VSpace P) :
    crackedBilin P θ u v =
      ⟪deriv2H P m₂, v.valH⟫_ℝ +
        (∑ j : Fin m, jumpDeriv1L P j m₂ * v.evalVal (P.crackPoint j)) +
        (rightPiValL P m₂ *
            repDeriv1L P (Fin.last m) v.toPiecewiseH2 ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ -
          leftZeroValL P m₂ *
            repDeriv1L P 0 v.toPiecewiseH2 ⟨0, P.zero_mem_closedSubinterval_zero⟩) -
        (∑ j : Fin m, crackMomentSlopeDiff P m₂ v j) +
        ∑ j : Fin m, (1 / θ j) * u.jumpDeriv1 j * v.jumpDeriv1 j := by
  rw [crackedBilin_eq_sum, ← hm₂, HSpace.inner_eq_sum]
  have hpiece : ∀ i : Fin (m + 1), ⟪valH P m₂ i, v.deriv2H i⟫_ℝ =
      ⟪deriv2H P m₂ i, v.valH i⟫_ℝ +
        (repValL P i m₂ ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ *
            repDeriv1L P i v.toPiecewiseH2 ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ -
          repValL P i m₂ ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ *
            repDeriv1L P i v.toPiecewiseH2 ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩) -
        (repDeriv1L P i m₂ ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ *
            v.evalVal (P.node i.succ) -
          repDeriv1L P i m₂ ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ *
            v.evalVal (P.node i.castSucc)) := inner_subinterval_m2_val_deriv2 P m₂ v
  have hsum_piece : ∑ i : Fin (m + 1), ⟪valH P m₂ i, v.deriv2H i⟫_ℝ =
      (∑ i : Fin (m + 1), ⟪deriv2H P m₂ i, v.valH i⟫_ℝ) +
        (∑ i : Fin (m + 1),
          (repValL P i m₂ ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ *
              repDeriv1L P i v.toPiecewiseH2 ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ -
            repValL P i m₂ ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ *
              repDeriv1L P i v.toPiecewiseH2 ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩)) -
        ∑ i : Fin (m + 1),
          (repDeriv1L P i m₂ ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ *
              v.evalVal (P.node i.succ) -
            repDeriv1L P i m₂ ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ *
              v.evalVal (P.node i.castSucc)) := by
    simp_rw [hpiece]; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have htel1 := fin_telescoping_boundary_sum m
    (fun i ↦ repValL P i m₂ ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ *
      repDeriv1L P i v.toPiecewiseH2 ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩)
    (fun i ↦ repValL P i m₂ ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ *
      repDeriv1L P i v.toPiecewiseH2 ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩)
  have htel2 := fin_telescoping_boundary_sum m
    (fun i ↦ repDeriv1L P i m₂ ⟨P.node i.castSucc, P.left_mem_closedSubinterval i⟩ *
      v.evalVal (P.node i.castSucc))
    (fun i ↦ repDeriv1L P i m₂ ⟨P.node i.succ, P.right_mem_closedSubinterval i⟩ *
      v.evalVal (P.node i.succ))
  have h0_node : P.node (0 : Fin (m + 1)).castSucc = 0 := by rw [Fin.castSucc_zero, P.node_zero]
  have hpi_node : P.node (Fin.last m).succ = Real.pi := by rw [Fin.succ_last, P.node_last]
  have hend1 : repValL P (Fin.last m) m₂
        ⟨P.node (Fin.last m).succ, P.right_mem_closedSubinterval (Fin.last m)⟩ *
      repDeriv1L P (Fin.last m) v.toPiecewiseH2
        ⟨P.node (Fin.last m).succ, P.right_mem_closedSubinterval (Fin.last m)⟩ -
      repValL P 0 m₂ ⟨P.node (0 : Fin (m + 1)).castSucc, P.left_mem_closedSubinterval 0⟩ *
      repDeriv1L P 0 v.toPiecewiseH2
        ⟨P.node (0 : Fin (m + 1)).castSucc, P.left_mem_closedSubinterval 0⟩ =
      rightPiValL P m₂ *
        repDeriv1L P (Fin.last m) v.toPiecewiseH2 ⟨Real.pi, P.pi_mem_closedSubinterval_last⟩ -
      leftZeroValL P m₂ *
        repDeriv1L P 0 v.toPiecewiseH2 ⟨0, P.zero_mem_closedSubinterval_zero⟩ := by
    rw [rightPiValL_apply, leftZeroValL_apply]
    congr 2
    · exact congrArg _ (Subtype.ext hpi_node)
    · exact congrArg _ (Subtype.ext hpi_node)
    · exact congrArg _ (Subtype.ext h0_node)
    · exact congrArg _ (Subtype.ext h0_node)
  have hend2 : repDeriv1L P (Fin.last m) m₂
        ⟨P.node (Fin.last m).succ, P.right_mem_closedSubinterval (Fin.last m)⟩ *
      v.evalVal (P.node (Fin.last m).succ) -
      repDeriv1L P 0 m₂ ⟨P.node (0 : Fin (m + 1)).castSucc, P.left_mem_closedSubinterval 0⟩ *
      v.evalVal (P.node (0 : Fin (m + 1)).castSucc) = 0 := by
    have hvpi : v.evalVal (P.node (Fin.last m).succ) = 0 := by simp only [hpi_node, v.evalVal_pi]
    have hv0 : v.evalVal (P.node (0 : Fin (m + 1)).castSucc) = 0 := by
      simp only [h0_node, v.evalVal_zero_point]
    rw [hvpi, hv0, mul_zero, mul_zero, sub_zero]
  have hsum1 : ∑ j : Fin m,
      (repValL P j.succ m₂ ⟨P.node j.succ.castSucc, P.left_mem_closedSubinterval j.succ⟩ *
          repDeriv1L P j.succ v.toPiecewiseH2
            ⟨P.node j.succ.castSucc, P.left_mem_closedSubinterval j.succ⟩ -
        repValL P j.castSucc m₂
            ⟨P.node j.castSucc.succ, P.right_mem_closedSubinterval j.castSucc⟩ *
          repDeriv1L P j.castSucc v.toPiecewiseH2
            ⟨P.node j.castSucc.succ, P.right_mem_closedSubinterval j.castSucc⟩) =
      ∑ j : Fin m, crackMomentSlopeDiff P m₂ v j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcp1 : P.node j.succ.castSucc = P.crackPoint j := (P.crackPoint_def j).symm
    have hcp2 : P.node j.castSucc.succ = P.crackPoint j := by
      rw [Fin.succ_castSucc, P.crackPoint_def]
    dsimp only [crackMomentSlopeDiff]
    refine congrArg₂ (· - ·) (congrArg₂ (· * ·) ?_ ?_) (congrArg₂ (· * ·) ?_ ?_)
    · exact congrArg _ (Subtype.ext hcp1)
    · exact congrArg _ (Subtype.ext hcp1)
    · exact congrArg _ (Subtype.ext hcp2)
    · exact congrArg _ (Subtype.ext hcp2)
  have hsum2 : ∑ j : Fin m,
      (repDeriv1L P j.succ m₂ ⟨P.node j.succ.castSucc, P.left_mem_closedSubinterval j.succ⟩ *
          v.evalVal (P.node j.succ.castSucc) -
        repDeriv1L P j.castSucc m₂
            ⟨P.node j.castSucc.succ, P.right_mem_closedSubinterval j.castSucc⟩ *
          v.evalVal (P.node j.castSucc.succ)) =
      ∑ j : Fin m, jumpDeriv1L P j m₂ * v.evalVal (P.crackPoint j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcp1 : P.node j.succ.castSucc = P.crackPoint j := (P.crackPoint_def j).symm
    have hcp2 : P.node j.castSucc.succ = P.crackPoint j := by
      rw [Fin.succ_castSucc, P.crackPoint_def]
    have hr := congrArg (repDeriv1L P j.succ m₂) (Subtype.ext hcp1 :
      (⟨P.node j.succ.castSucc, P.left_mem_closedSubinterval j.succ⟩ : P.closedSubinterval j.succ) =
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_succ j⟩)
    have hl := congrArg (repDeriv1L P j.castSucc m₂) (Subtype.ext hcp2 :
      (⟨P.node j.castSucc.succ, P.right_mem_closedSubinterval j.castSucc⟩ :
        P.closedSubinterval j.castSucc) =
        ⟨P.crackPoint j, P.crackPoint_mem_closedSubinterval_castSucc j⟩)
    rw [hr, hl, congrArg v.evalVal hcp1, congrArg v.evalVal hcp2, jumpDeriv1L_apply, sub_mul]
  rw [hsum_piece, htel1, htel2, hend1, hend2, hsum1, hsum2]
  ring

end RegularityAndAbsorption

end Papers.arxiv_2110_06406

end
