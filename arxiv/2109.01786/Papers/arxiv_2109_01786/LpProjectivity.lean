module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A.Ya. Helemskii, T. Oikhberg, "Free and
   projective generalized multinormed spaces", arXiv:2109.01786 (v1),
   https://arxiv.org/abs/2109.01786v1, DOI: https://doi.org/10.1016/j.jmaa.2022.126660. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.NormedSpace.L1DirectSum.Defs
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2109_01786.Defs
public import Papers.arxiv_2109_01786.Functors
public import Papers.arxiv_2109_01786.L1SumAndMin
public import Papers.arxiv_2109_01786.LpEquivalence
public import Papers.arxiv_2109_01786.LpPartitions
public import Papers.arxiv_2109_01786.Projectivity

import PaperLib.Analysis.NormedSpace.L1DirectSum.Theory
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Papers.arxiv_2109_01786.FiniteLpProjections
import Papers.arxiv_2109_01786.PolyhedralNoLift

/-!
# Projectivity of `L_p(X)`-Spaces and `L_p^0(X)`-Spaces

This module formalizes the second half of Section 3 (`\label{l:LpX vs Lp0X projectvity}` through
`\label{t:projective LpX}`) and connects the Section 3 obstruction
(`\label{p:not a strict coisometry}`) directly to `IsWellComposed` for Helemskii and Oikhberg
(*Free and projective generalized multinormed spaces*, arXiv:2109.01786v1) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

Specifically, we establish:
1. **Proper presentation of `L_p^0(X)`**: the finite-partition subspaces `L^ν` equip
   `LpSimple 𝕜 p μ` with a `ComplementedFamily` `lpSimplePartitionFamily` satisfying
   `ComplementedFamily.IsProperlyPresented`, giving `IsProperlyPresentedLSpace 𝕜 (LpSimple 𝕜 p μ)`.
2. **Comparison of coisometries and retractions between `L_p(X)` and `L_p^0(X)`**:
   - Every `L_p(X)`-coisometric (resp. `L_p(X)`-strictly coisometric) map is `L_p^0(X)`-coisometric
     (resp. `L_p^0(X)`-strictly coisometric).
   - Every `L_p^0(X)`-coisometric map is `L_p(X)`-coisometric, so `L_p(X)`-coisometricity and
     `L_p^0(X)`-coisometricity are equivalent.
   - Retractions, near-retractions, retracts, and near-retracts coincide in the categories of
     `L_p(X)`-spaces and `L_p^0(X)`-spaces.
3. **Description of well-composed `L_p^0(X)`-spaces**: every well-composed `L_p^0(X)`-space is
   `L_p^0(X)`-isometrically isomorphic to an `ℓ_1`-sum `⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` (`1/p + 1/q = 1`),
   and the converse holds whenever `LpSimple 𝕜 p μ` is infinite-dimensional.
4. **Characterization of projective `L_p^0(X)`- and `L_p(X)`-spaces**:
   - An `L_p^0(X)`-space is metrically (resp. extremely) projective if and only if it is a retract
     (resp. near-retract) of a well-composed `L_p^0(X)`-space.
   - An `L_p(X)`-space is extremely projective if and only if it is a near-retract of a
     well-composed `L_p^0(X)`-space.
   - Every `L_p(X)`-space that is a retract of a well-composed `L_p^0(X)`-space is metrically
     projective.
   - Every `L_p^0(X)`-space (resp. `L_p(X)`-space) is an `L_p^0(X)`-strictly coisometric (resp.
     `L_p(X)`-coisometric) image of a well-composed `L_p^0(X)`-space.
5. **Failure of `L_1(0, 1)`-strict coisometric presentation by well-composed spaces**: there exists
   an `L_1(0, 1)`-space (`MIN(C(Circle, ℝ))`) that is not an `L_1(0, 1)`-strictly coisometric image
   of `lp0ToLpLSpace S₀` for any well-composed `L_1^0(0, 1)`-space `(W, S₀)`.

## Main declarations

- `Papers.arxiv_2109_01786.lpSimplePartitionProj`,
  `Papers.arxiv_2109_01786.lpSimplePartitionFamily`,
  `Papers.arxiv_2109_01786.lpSimplePartitionFamily_isProperlyPresented`,
  `Papers.arxiv_2109_01786.lpSimple_isProperlyPresentedLSpace`: proper presentation of
  `LpSimple 𝕜 p μ`.
- `Papers.arxiv_2109_01786.IsLStrictlyCoisometric.lpToLp0`,
  `Papers.arxiv_2109_01786.IsLCoisometric.lpToLp0`,
  `Papers.arxiv_2109_01786.IsLCoisometric.lp0ToLp`,
  `Papers.arxiv_2109_01786.isLCoisometric_lpToLp0_iff`,
  `Papers.arxiv_2109_01786.isLCoisometric_lp0ToLp_iff`: transfer of (strict) coisometricity
  between `L_p(X)` and `L_p^0(X)`.
- `Papers.arxiv_2109_01786.isRetraction_lpToLp0_iff`,
  `Papers.arxiv_2109_01786.isNearRetraction_lpToLp0_iff`,
  `Papers.arxiv_2109_01786.isRetract_lpToLp0_iff`,
  `Papers.arxiv_2109_01786.isNearRetract_lpToLp0_iff`: equivalence of (near-)retractions and
  (near-)retracts over `L_p(X)` and `L_p^0(X)`.
- `Papers.arxiv_2109_01786.lp0MinPiLpSum`,
  `Papers.arxiv_2109_01786.IsLp0MinPiLpSum`,
  `Papers.arxiv_2109_01786.IsWellComposed.isLp0MinPiLpSum`,
  `Papers.arxiv_2109_01786.IsLp0MinPiLpSum.isWellComposed`,
  `Papers.arxiv_2109_01786.lp0_isWellComposed_iff_isLp0MinPiLpSum`: identification of
  well-composed `L_p^0(X)`-spaces with `ℓ_1`-sums `⊕_1 MIN(ℓ_q^{n_i})`.
- `Papers.arxiv_2109_01786.lpSimple_isMetricallyProjective_iff`,
  `Papers.arxiv_2109_01786.lpSimple_isExtremelyProjective_iff`,
  `Papers.arxiv_2109_01786.lp_isExtremelyProjective_iff`,
  `Papers.arxiv_2109_01786.lp_isMetricallyProjective_of_retract_wellComposed`,
  `Papers.arxiv_2109_01786.lpSimple_exists_strictlyCoisometric_of_wellComposed`,
  `Papers.arxiv_2109_01786.lp_exists_coisometric_of_wellComposed`: characterizations of
  projective `L_p^0(X)`- and `L_p(X)`-spaces and canonical coisometric presentations.
- `Papers.arxiv_2109_01786.not_exists_strictCoisometry_minCircle_of_isWellComposed`,
  `Papers.arxiv_2109_01786.exists_l1Space_not_strictCoisometric_image_of_isWellComposed`:
  non-representability of `MIN(C(Circle, ℝ))` as an `L_1(0, 1)`-strictly coisometric image of any
  well-composed `L_1^0(0, 1)`-space.

## Source correspondence

- Section 3 (`L_p^0(X)` proper presentation, `main.tex` L1242): `lpSimplePartitionProj`,
  `lpSimplePartitionFamily`, `lpSimplePartitionFamily_isProperlyPresented`,
  `lpSimple_isProperlyPresentedLSpace`.
- `\label{l:LpX vs Lp0X projectvity}` (`main.tex` L1217–1240):
  `IsLStrictlyCoisometric.lpToLp0`, `IsLCoisometric.lpToLp0`, `IsLCoisometric.of_lpToLp0`,
  `IsLCoisometric.lp0ToLp`, `isLCoisometric_lpToLp0_iff`, `isLCoisometric_lp0ToLp_iff`,
  `isRetraction_lpToLp0_iff`, `isNearRetraction_lpToLp0_iff`, `isRetract_lpToLp0_iff`,
  `isNearRetract_lpToLp0_iff`, `isRetraction_lp0ToLp_iff`, `isNearRetraction_lp0ToLp_iff`,
  `isRetract_lp0ToLp_iff`, `isNearRetract_lp0ToLp_iff`.
- `\label{l:well composed}` (`main.tex` L1244–1247): `lp0MinPiLpSum`, `IsLp0MinPiLpSum`,
  `finDimComplementedSubspace_strongDual_equiv_piLp`, `IsWellComposed.isLp0MinPiLpSum`,
  `IsLp0MinPiLpSum.isWellComposed`, `lp0_isWellComposed_iff_isLp0MinPiLpSum`.
- `\label{t:projective LpX}` (`main.tex` L1251–1284):
  `lpSimple_isMetricallyProjective_iff`,
  `lpSimple_isMetricallyProjective_iff_retract_wellComposedLSpace`,
  `lpSimple_isMetricallyProjective_iff_retract_lp0MinPiLpSum`,
  `lpSimple_isExtremelyProjective_iff`,
  `lpSimple_isExtremelyProjective_iff_nearRetract_wellComposedLSpace`,
  `lpSimple_isExtremelyProjective_iff_nearRetract_lp0MinPiLpSum`,
  `isExtremelyProjective_lpToLp0_iff`, `lp_isExtremelyProjective_iff`,
  `lp_isExtremelyProjective_iff_lpToLp0`,
  `lp_isExtremelyProjective_iff_nearRetract_lp0MinPiLpSum`,
  `lp_isMetricallyProjective_of_retract_wellComposed`,
  `lp_isMetricallyProjective_of_lpToLp0_retract_wellComposed`,
  `lpSimple_exists_strictlyCoisometric_of_wellComposed`,
  `lp_exists_coisometric_of_wellComposed`.
- `\label{p:not a strict coisometry}` (`main.tex` L1309–1311):
  `not_exists_strictCoisometry_minCircle_of_isWellComposed`,
  `exists_l1Space_not_strictCoisometric_image_of_isWellComposed`.

## Formalization Notes

In `\label{l:well composed}` (`main.tex` L1244–1247, arXiv:2109.01786v1), the forward implication
(every well-composed `L_p^0(X)`-space is `L_p^0(X)`-isometric to `⊕_1 MIN(ℓ_q^{n_i})`) holds
unconditionally, whereas the converse implication requires `¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ)`
so that `LpSimple 𝕜 p μ` contains contractively complemented copies of `ℓ_p^n` of arbitrary finite
dimension `n`. When `LpSimple 𝕜 p μ` is finite-dimensional (for example `X = Unit` with Dirac
measure and `p = 2`), every subspace `Z ≤ LpSimple 𝕜 2 μ` has `dim Z ≤ 1`, whereas `MIN(ℓ_2^2)` has
dimension `2` and is not isometric to an `ℓ_1`-sum of at-most-one-dimensional spaces.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators DirectSum ENNReal NNReal TensorProduct

namespace Papers.arxiv_2109_01786

open NormedSpace (L1DirectSum)

/-! ### Part 1: Proper presentation of `LpSimple 𝕜 p μ` (`L_p^0(X)`) -/

section ProperPresentation

variable (𝕜 : Type*) [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure α) [SigmaFinite μ]

/-- Contractive linear projection from `LpSimple 𝕜 p μ` onto `partitionSimpleSubmodule 𝕜 p μ ν`
obtained by corestricting `QνSimple 𝕜 p μ ν`. -/
def lpSimplePartitionProj (ν : FiniteMeasPartition μ p) :
    LpSimple 𝕜 p μ →L[𝕜] partitionSimpleSubmodule 𝕜 p μ ν :=
  (QνSimple 𝕜 p μ ν).codRestrict (partitionSimpleSubmodule 𝕜 p μ ν) fun f ↦ by
    rw [← range_QνSimple ν]
    exact ⟨f, rfl⟩

/-- Definitional equality for `lpSimplePartitionProj`. -/
theorem lpSimplePartitionProj_def (ν : FiniteMeasPartition μ p) :
    lpSimplePartitionProj 𝕜 p μ ν =
      (QνSimple 𝕜 p μ ν).codRestrict (partitionSimpleSubmodule 𝕜 p μ ν) (fun f ↦ by
        rw [← range_QνSimple ν]; exact ⟨f, rfl⟩) := by
  unfold lpSimplePartitionProj; rfl

variable {𝕜 p μ} in
/-- Coercing `lpSimplePartitionProj 𝕜 p μ ν f` back to `LpSimple 𝕜 p μ` recovers `QνSimple`. -/
@[simp, grind =]
theorem coe_lpSimplePartitionProj (ν : FiniteMeasPartition μ p) (f : LpSimple 𝕜 p μ) :
    (lpSimplePartitionProj 𝕜 p μ ν f : LpSimple 𝕜 p μ) = QνSimple 𝕜 p μ ν f := by
  rw [lpSimplePartitionProj_def]; rfl

variable {𝕜 p μ} in
/-- `lpSimplePartitionProj` has operator norm at most `1`. -/
theorem opNorm_lpSimplePartitionProj_le (ν : FiniteMeasPartition μ p) :
    ‖lpSimplePartitionProj 𝕜 p μ ν‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
  rw [one_mul]
  change ‖(lpSimplePartitionProj 𝕜 p μ ν f : LpSimple 𝕜 p μ)‖ ≤ ‖f‖
  rw [coe_lpSimplePartitionProj]
  exact ((QνSimple 𝕜 p μ ν).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (opNorm_QνSimple_le ν))

variable {𝕜 p μ} in
/-- `lpSimplePartitionProj` acts as the identity on `partitionSimpleSubmodule 𝕜 p μ ν`. -/
@[simp]
theorem lpSimplePartitionProj_apply_coe (ν : FiniteMeasPartition μ p)
    (y : partitionSimpleSubmodule 𝕜 p μ ν) :
    lpSimplePartitionProj 𝕜 p μ ν y = y :=
  Subtype.ext ((coe_lpSimplePartitionProj ν (y : LpSimple 𝕜 p μ)).trans
    (QνSimple_apply_of_mem ν y.2))

/-- Canonical `ComplementedFamily` on `LpSimple 𝕜 p μ` indexed by finite measurable partitions
`FiniteMeasPartition μ p`, with subspaces `partitionSimpleSubmodule` and projections
`lpSimplePartitionProj`. -/
@[expose] def lpSimplePartitionFamily :
    ComplementedFamily 𝕜 (LpSimple 𝕜 p μ) (FiniteMeasPartition μ p) where
  subspace ν := partitionSimpleSubmodule 𝕜 p μ ν
  proj ν := lpSimplePartitionProj 𝕜 p μ ν
  norm_proj_le ν := opNorm_lpSimplePartitionProj_le ν
  proj_apply_coe ν := lpSimplePartitionProj_apply_coe ν

/-- Subspace of `lpSimplePartitionFamily` at partition `ν`. -/
@[simp, grind =]
theorem lpSimplePartitionFamily_subspace (ν : FiniteMeasPartition μ p) :
    (lpSimplePartitionFamily 𝕜 p μ).subspace ν = partitionSimpleSubmodule 𝕜 p μ ν :=
  rfl

/-- Projection of `lpSimplePartitionFamily` at partition `ν`. -/
@[simp, grind =]
theorem lpSimplePartitionFamily_proj (ν : FiniteMeasPartition μ p) :
    (lpSimplePartitionFamily 𝕜 p μ).proj ν = lpSimplePartitionProj 𝕜 p μ ν :=
  rfl

/-- Ambient projection endomorphism of `lpSimplePartitionFamily` equals `QνSimple`. -/
@[simp]
theorem lpSimplePartitionFamily_projEndo (ν : FiniteMeasPartition μ p) :
    (lpSimplePartitionFamily 𝕜 p μ).projEndo ν = QνSimple 𝕜 p μ ν := by
  ext1 f
  rw [ComplementedFamily.projEndo_apply]
  exact coe_lpSimplePartitionProj ν f

/-- Every subspace in `lpSimplePartitionFamily 𝕜 p μ` is finite-dimensional. -/
theorem lpSimplePartitionFamily_finiteDimensional (ν : FiniteMeasPartition μ p) :
    FiniteDimensional 𝕜 ((lpSimplePartitionFamily 𝕜 p μ).subspace ν) := by
  rw [lpSimplePartitionFamily_subspace]
  infer_instance

/-- `LpSimple 𝕜 p μ` is properly presented relative to `lpSimplePartitionFamily 𝕜 p μ`. -/
theorem lpSimplePartitionFamily_isProperlyPresented :
    (lpSimplePartitionFamily 𝕜 p μ).IsProperlyPresented := by
  rw [ComplementedFamily.isProperlyPresented_iff]
  intro n f
  exact lpSimple_isProperlyPresented f

/-- `LpSimple 𝕜 p μ` (`L_p^0(X)`) is a properly presented normed space. -/
theorem lpSimple_isProperlyPresentedLSpace :
    IsProperlyPresentedLSpace 𝕜 (LpSimple 𝕜 p μ) :=
  (lpSimplePartitionFamily_isProperlyPresented 𝕜 p μ).isProperlyPresentedLSpace
    (lpSimplePartitionFamily_finiteDimensional 𝕜 p μ)

end ProperPresentation

/-! ### Part 2: Coisometricity and retractions over `L_p(X)` vs `L_p^0(X)` -/

section LpVsLp0Coisometries

private theorem exists_fin_sum_tmul_local {R M N : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] (u : M ⊗[R] N) :
    ∃ (n : ℕ) (ξ : Fin n → M) (x : Fin n → N), u = ∑ k : Fin n, ξ k ⊗ₜ[R] x k := by
  induction u using TensorProduct.inductionOn with
  | tmul ξ x => exact ⟨1, fun _ ↦ ξ, fun _ ↦ x, by simp⟩
  | add _ _ h₁ h₂ =>
      obtain ⟨n₁, ξ₁, x₁, rfl⟩ := h₁
      obtain ⟨n₂, ξ₂, x₂, rfl⟩ := h₂
      refine ⟨n₁ + n₂, Fin.append ξ₁ ξ₂, Fin.append x₁ x₂, ?_⟩
      simp [Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem tensorNorm_sum_le_local {𝕜 L E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [AddCommGroup E] [Module 𝕜 E]
    (S : LSpace 𝕜 L E) {n : ℕ} (f : Fin n → L ⊗[𝕜] E) :
    S.tensorNorm (∑ k : Fin n, f k) ≤ ∑ k : Fin n, S.tensorNorm (f k) := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk]
      exact (S.tensorNorm_add_le _ _).trans (add_le_add le_rfl ih)

private theorem exists_unit_vec_local (𝕜 L : Type*) [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [Nontrivial L] :
    ∃ η : L, ‖η‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  refine ⟨(‖x‖⁻¹ : 𝕜) • x, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos (norm_pos_iff.mpr hx),
    inv_mul_cancel₀ hxnorm]

/-- Quantitative open-lifting property for any `L`-coisometric operator: every tensor `u ∈ L ⊗ E`
admits for each `δ > 0` a preimage `w ∈ L ⊗ G` with `S_G.tensorNorm w < S_E.tensorNorm u + δ`. -/
theorem IsLCoisometric.exists_lift_lt {𝕜 L G E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLCoisometric S_G S_E τ) (u : L ⊗[𝕜] E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ w : L ⊗[𝕜] G, S_G.tensorNorm w < S_E.tensorNorm u + δ ∧ lTensorMap L τ w = u := by
  obtain ⟨_, hsurj⟩ := isLCoisometric_iff.mp hτ
  let r : ℝ := S_E.tensorNorm u + δ / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [S_E.tensorNorm_nonneg u]
  let c : 𝕜 := ((r⁻¹ : ℝ) : 𝕜)
  have hcnorm : ‖c‖ = r⁻¹ := by rw [RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hr_pos)]
  let d : 𝕜 := (r : 𝕜)
  have hdnorm : ‖d‖ = r := by rw [RCLike.norm_ofReal, abs_of_pos hr_pos]
  have hdc : d * c = 1 := by dsimp [d, c]; norm_cast; exact mul_inv_cancel₀ hr_pos.ne'
  have hcu_lt : S_E.tensorNorm (c • u) < 1 := by
    rw [S_E.tensorNorm_smul, hcnorm, inv_mul_lt_iff₀ hr_pos, mul_one]
    dsimp [r]; linarith
  obtain ⟨z, hz_lt, hz_eq⟩ := hsurj (c • u) hcu_lt
  refine ⟨d • z, ?_, ?_⟩
  · rw [S_G.tensorNorm_smul, hdnorm]
    calc r * S_G.tensorNorm z ≤ r * 1 := mul_le_mul_of_nonneg_left hz_lt.le hr_pos.le
      _ < S_E.tensorNorm u + δ := by dsimp [r]; linarith
  · rw [map_smul, hz_eq, smul_smul, hdc, one_smul]

/-- When `[Nontrivial L]`, an `L`-coisometric operator is coisometric with respect to the induced
norms `S_G.norm` and `S_E.norm`: every `x : E` and `δ > 0` admits `y : G` with `τ y = x` and
`S_G.norm y < S_E.norm x + δ`. -/
theorem IsLCoisometric.exists_preimage_norm_lt {𝕜 L G E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [Nontrivial L]
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLCoisometric S_G S_E τ) (x : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : G, S_G.norm y < S_E.norm x + δ ∧ τ y = x := by
  obtain ⟨η, hη⟩ := exists_unit_vec_local 𝕜 L
  have hη_ne : ‖η‖ ≠ 0 := by rw [hη]; exact one_ne_zero
  obtain ⟨f, hf_norm, hfη⟩ := exists_dual_vector 𝕜 η hη_ne
  rw [hη, RCLike.ofReal_one] at hfη
  obtain ⟨z, hz_lt, hz_eq⟩ := hτ.exists_lift_lt (η ⊗ₜ[𝕜] x) hδ
  rw [S_E.tensorNorm_tmul, hη, one_mul] at hz_lt
  let y : G := TensorProduct.lid 𝕜 G (LinearMap.rTensor G f.toLinearMap z)
  have hcomm : ∀ w : L ⊗[𝕜] G,
      τ (TensorProduct.lid 𝕜 G (LinearMap.rTensor G f.toLinearMap w)) =
        TensorProduct.lid 𝕜 E (LinearMap.rTensor E f.toLinearMap (lTensorMap L τ w)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul ξ g =>
        simp only [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe,
          TensorProduct.lid_tmul, map_smul, lTensorMap_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hτy : τ y = x := by
    dsimp [y]
    rw [hcomm z, hz_eq, LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, hfη,
      TensorProduct.lid_tmul, one_smul]
  let a : L →L[𝕜] L := f.smulRight η
  have ha_norm : ‖a‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
    change ‖f ξ • η‖ ≤ 1 * ‖ξ‖
    rw [norm_smul, hη, mul_one, one_mul]
    exact (f.le_opNorm ξ).trans_eq (by rw [hf_norm, one_mul])
  have ha_tmul : ∀ w : L ⊗[𝕜] G,
      LinearMap.rTensor G a.toLinearMap w =
        η ⊗ₜ[𝕜] TensorProduct.lid 𝕜 G (LinearMap.rTensor G f.toLinearMap w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul ξ g =>
        simp only [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, a,
          ContinuousLinearMap.smulRight_apply, TensorProduct.smul_tmul, TensorProduct.lid_tmul]
    | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]
  have hy_le : S_G.norm y ≤ S_G.tensorNorm z := by
    calc S_G.norm y = S_G.tensorNorm (η ⊗ₜ[𝕜] y) := S_G.norm_eq_tensorNorm hη y
      _ = S_G.tensorNorm (LinearMap.rTensor G a.toLinearMap z) := by rw [ha_tmul z]
      _ ≤ ‖a‖ * S_G.tensorNorm z := S_G.tensorNorm_rTensor_le a z
      _ ≤ 1 * S_G.tensorNorm z := mul_le_mul_of_nonneg_right ha_norm (S_G.tensorNorm_nonneg z)
      _ = S_G.tensorNorm z := one_mul _
  exact ⟨y, hy_le.trans_lt hz_lt, hτy⟩

/-- Every `L`-coisometric operator over a nontrivial base space `L` is surjective. -/
theorem IsLCoisometric.surjective {𝕜 L G E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] [Nontrivial L]
    [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]
    {S_G : LSpace 𝕜 L G} {S_E : LSpace 𝕜 L E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLCoisometric S_G S_E τ) :
    Function.Surjective τ :=
  fun x ↦ let ⟨y, _, hy⟩ := hτ.exists_preimage_norm_lt x one_pos; ⟨y, hy⟩

variable {𝕜 : Type*} [RCLike 𝕜] {α : Type*} [MeasurableSpace α]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α} [SigmaFinite μ]
  {G E : Type*} [AddCommGroup G] [Module 𝕜 G] [AddCommGroup E] [Module 𝕜 E]

private theorem lTensorMap_rTensor_QνToSimple_local (ν : FiniteMeasPartition μ p)
    (φ : G →ₗ[𝕜] E) (v : Lp 𝕜 p μ ⊗[𝕜] G) :
    lTensorMap (LpSimple 𝕜 p μ) φ (LinearMap.rTensor G (QνToSimple 𝕜 p μ ν).toLinearMap v) =
      LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap (lTensorMap (Lp 𝕜 p μ) φ v) := by
  induction v using TensorProduct.inductionOn with
  | tmul ξ x => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

omit [Fact (1 ≤ p)] [SigmaFinite μ] in
private theorem lTensorMap_rTensor_subtype_local (φ : G →ₗ[𝕜] E)
    (w : LpSimple 𝕜 p μ ⊗[𝕜] G) :
    lTensorMap (Lp 𝕜 p μ) φ (LinearMap.rTensor G (LpSimpleSubmodule 𝕜 p μ).subtype w) =
      LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype
        (lTensorMap (LpSimple 𝕜 p μ) φ w) := by
  induction w using TensorProduct.inductionOn with
  | tmul ξ x => simp
  | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

private theorem lpToLp0_tensorNorm_rTensor_QνToSimple_le (S_G : LSpace 𝕜 (Lp 𝕜 p μ) G)
    (ν : FiniteMeasPartition μ p) (v : Lp 𝕜 p μ ⊗[𝕜] G) :
    (lpToLp0LSpace S_G).tensorNorm
        (LinearMap.rTensor G (QνToSimple 𝕜 p μ ν).toLinearMap v) ≤
      S_G.tensorNorm v := by
  have hcomp : (LpSimpleSubmodule 𝕜 p μ).subtype.comp (QνToSimple 𝕜 p μ ν).toLinearMap =
      (Qν 𝕜 p μ ν).toLinearMap := by
    ext1 f; exact coe_QνToSimple ν f
  rw [lpToLp0LSpace_tensorNorm, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp]
  exact (S_G.tensorNorm_rTensor_le (Qν 𝕜 p μ ν) v).trans
    (mul_le_of_le_one_left (S_G.tensorNorm_nonneg v) (opNorm_Qν_le ν))

private theorem rTensor_QνToSimple_subtype_eq_self_of_mem {n : ℕ}
    {ξ : Fin n → LpSimple 𝕜 p μ} {x : Fin n → E} {ν : FiniteMeasPartition μ p}
    (hν : ∀ k : Fin n, ξ k ∈ partitionSimpleSubmodule 𝕜 p μ ν) :
    LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap
        (LinearMap.rTensor E (LpSimpleSubmodule 𝕜 p μ).subtype
          (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k)) =
      ∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k := by
  have hcomp : (QνToSimple 𝕜 p μ ν).toLinearMap.comp (LpSimpleSubmodule 𝕜 p μ).subtype =
      (QνSimple 𝕜 p μ ν).toLinearMap := by
    ext1 f; exact (QνSimple_apply ν f).symm
  rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.rTensor_tmul, ContinuousLinearMap.coe_coe, QνSimple_apply_of_mem ν (hν k)]

/-- Every `L_p(X)`-strictly coisometric map is `L_p^0(X)`-strictly coisometric. -/
theorem IsLStrictlyCoisometric.lpToLp0 {S_G : LSpace 𝕜 (Lp 𝕜 p μ) G}
    {S_E : LSpace 𝕜 (Lp 𝕜 p μ) E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLStrictlyCoisometric S_G S_E τ) :
    IsLStrictlyCoisometric (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) τ := by
  obtain ⟨hτc, hsurj⟩ := isLStrictlyCoisometric_iff.mp hτ
  refine isLStrictlyCoisometric_iff.mpr ⟨(isLContractive_lpToLp0_iff S_G S_E τ).mpr hτc, ?_⟩
  intro u hu
  obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_local u
  obtain ⟨ν, hν⟩ := lpSimple_isProperlyPresented ξ
  rw [lpToLp0LSpace_tensorNorm] at hu
  obtain ⟨v, hv_le, hv_eq⟩ := hsurj _ hu
  refine ⟨LinearMap.rTensor G (QνToSimple 𝕜 p μ ν).toLinearMap v,
    (lpToLp0_tensorNorm_rTensor_QνToSimple_le S_G ν v).trans hv_le, ?_⟩
  rw [lTensorMap_rTensor_QνToSimple_local, hv_eq]
  exact rTensor_QνToSimple_subtype_eq_self_of_mem hν

/-- Symmetric form: if `τ` is `L_p(X)`-strictly coisometric between `lp0ToLpLSpace S₀_G` and
`lp0ToLpLSpace S₀_E`, then `τ` is `L_p^0(X)`-strictly coisometric between `S₀_G` and `S₀_E`. -/
theorem IsLStrictlyCoisometric.of_lp0ToLp {S₀_G : LSpace 𝕜 (LpSimple 𝕜 p μ) G}
    {S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLStrictlyCoisometric (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) τ) :
    IsLStrictlyCoisometric S₀_G S₀_E τ := by
  simpa only [lpToLp0_lp0ToLp] using hτ.lpToLp0

/-- Every `L_p(X)`-coisometric map is `L_p^0(X)`-coisometric. -/
theorem IsLCoisometric.lpToLp0 {S_G : LSpace 𝕜 (Lp 𝕜 p μ) G}
    {S_E : LSpace 𝕜 (Lp 𝕜 p μ) E} {τ : G →ₗ[𝕜] E}
    (hτ : IsLCoisometric S_G S_E τ) :
    IsLCoisometric (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) τ := by
  obtain ⟨hτc, hsurj⟩ := isLCoisometric_iff.mp hτ
  refine isLCoisometric_iff.mpr ⟨(isLContractive_lpToLp0_iff S_G S_E τ).mpr hτc, ?_⟩
  intro u hu
  obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_local u
  obtain ⟨ν, hν⟩ := lpSimple_isProperlyPresented ξ
  rw [lpToLp0LSpace_tensorNorm] at hu
  obtain ⟨v, hv_lt, hv_eq⟩ := hsurj _ hu
  refine ⟨LinearMap.rTensor G (QνToSimple 𝕜 p μ ν).toLinearMap v,
    (lpToLp0_tensorNorm_rTensor_QνToSimple_le S_G ν v).trans_lt hv_lt, ?_⟩
  rw [lTensorMap_rTensor_QνToSimple_local, hv_eq]
  exact rTensor_QνToSimple_subtype_eq_self_of_mem hν

/-- Every `L_p^0(X)`-coisometric map between `lpToLp0LSpace S_G` and `lpToLp0LSpace S_E` is
`L_p(X)`-coisometric between `S_G` and `S_E`. -/
theorem IsLCoisometric.of_lpToLp0 {S_G : LSpace 𝕜 (Lp 𝕜 p μ) G}
    {S_E : LSpace 𝕜 (Lp 𝕜 p μ) E} {τ : G →ₗ[𝕜] E}
    (hτ₀ : IsLCoisometric (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) τ) :
    IsLCoisometric S_G S_E τ := by
  have hτc : IsLContractive S_G S_E τ :=
    (isLContractive_lpToLp0_iff S_G S_E τ).mp (isLCoisometric_iff.mp hτ₀).1
  refine isLCoisometric_iff.mpr ⟨hτc, fun u hu ↦ ?_⟩
  by_cases hnt : Nontrivial (LpSimple 𝕜 p μ)
  · have hnt_lp : Nontrivial (Lp 𝕜 p μ) := nontrivial_lpSimple_iff.mp hnt
    let ε : ℝ := 1 - S_E.tensorNorm u
    have hε : 0 < ε := sub_pos.mpr hu
    obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_local u
    have hex_y : ∀ k : Fin n, ∃ y : G, τ y = x k := fun k ↦ hτ₀.surjective (x k)
    choose y hy_eq using hex_y
    let M : ℝ := (∑ k : Fin n, S_G.norm (y k)) + 1
    have hM_pos : 0 < M := by
      dsimp [M]
      linarith [Finset.sum_nonneg (s := Finset.univ) fun k : Fin n ↦ fun _ ↦ S_G.norm_nonneg (y k)]
    obtain ⟨ν, hν⟩ := exists_partition_norm_Qν_sub_lt ξ (div_pos (half_pos hε) hM_pos)
    let u₀ : LpSimple 𝕜 p μ ⊗[𝕜] E :=
      LinearMap.rTensor E (QνToSimple 𝕜 p μ ν).toLinearMap (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k)
    have hu₀_le : (lpToLp0LSpace S_E).tensorNorm u₀ ≤
        S_E.tensorNorm (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) :=
      lpToLp0_tensorNorm_rTensor_QνToSimple_le S_E ν _
    obtain ⟨w₀, hw₀_lt, hw₀_eq⟩ := hτ₀.exists_lift_lt u₀ (half_pos hε)
    let w : Lp 𝕜 p μ ⊗[𝕜] G := LinearMap.rTensor G (LpSimpleSubmodule 𝕜 p μ).subtype w₀
    let rem : Lp 𝕜 p μ ⊗[𝕜] G := ∑ k : Fin n, (ξ k - Qν 𝕜 p μ ν (ξ k)) ⊗ₜ[𝕜] y k
    have hw_norm : S_G.tensorNorm w < S_E.tensorNorm (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) + ε / 2 := by
      rw [← lpToLp0LSpace_tensorNorm S_G w₀]
      linarith
    have hrem_norm : S_G.tensorNorm rem < ε / 2 := by
      have hle1 : S_G.tensorNorm rem ≤
          (∑ k : Fin n, S_G.norm (y k)) * ((ε / 2) / M) := by
        refine (tensorNorm_sum_le_local S_G _).trans ?_
        calc ∑ k : Fin n, S_G.tensorNorm ((ξ k - Qν 𝕜 p μ ν (ξ k)) ⊗ₜ[𝕜] y k)
            = ∑ k : Fin n, ‖ξ k - Qν 𝕜 p μ ν (ξ k)‖ * S_G.norm (y k) :=
              Finset.sum_congr rfl fun k _ ↦ S_G.tensorNorm_tmul _ _
          _ ≤ ∑ k : Fin n, ((ε / 2) / M) * S_G.norm (y k) := Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_right
                (by rw [norm_sub_rev]; exact (hν k).le) (S_G.norm_nonneg _)
          _ = (∑ k : Fin n, S_G.norm (y k)) * ((ε / 2) / M) := by
              rw [← Finset.mul_sum, mul_comm]
      have hlt2 : (∑ k : Fin n, S_G.norm (y k)) * ((ε / 2) / M) < ε / 2 :=
        (mul_lt_mul_of_pos_right (lt_add_one _) (div_pos (half_pos hε) hM_pos)).trans_eq
          (mul_div_cancel₀ (ε / 2) hM_pos.ne')
      exact hle1.trans_lt hlt2
    refine ⟨w + rem, ?_, ?_⟩
    · calc S_G.tensorNorm (w + rem)
          ≤ S_G.tensorNorm w + S_G.tensorNorm rem := S_G.tensorNorm_add_le w rem
        _ < (S_E.tensorNorm (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) + ε / 2) + ε / 2 :=
            add_lt_add hw_norm hrem_norm
        _ = 1 := by dsimp [ε]; ring
    · have hw_map : lTensorMap (Lp 𝕜 p μ) τ w = ∑ k : Fin n, Qν 𝕜 p μ ν (ξ k) ⊗ₜ[𝕜] x k := by
        have hcomp : (LpSimpleSubmodule 𝕜 p μ).subtype.comp (QνToSimple 𝕜 p μ ν).toLinearMap =
            (Qν 𝕜 p μ ν).toLinearMap := by ext1 f; exact coe_QνToSimple ν f
        dsimp [w]
        rw [lTensorMap_rTensor_subtype_local, hw₀_eq]
        dsimp [u₀]
        rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hcomp, map_sum]
        exact Finset.sum_congr rfl fun k _ ↦ rfl
      have hrem_map : lTensorMap (Lp 𝕜 p μ) τ rem =
          ∑ k : Fin n, (ξ k - Qν 𝕜 p μ ν (ξ k)) ⊗ₜ[𝕜] x k := by
        dsimp [rem]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lTensorMap_tmul, hy_eq k]
      rw [map_add, hw_map, hrem_map, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← TensorProduct.add_tmul, add_sub_cancel]
  · have hsub : Subsingleton (Lp 𝕜 p μ) := by
      rw [← not_nontrivial_iff_subsingleton, ← nontrivial_lpSimple_iff]
      exact hnt
    obtain ⟨n, ξ, x, rfl⟩ := exists_fin_sum_tmul_local u
    have hu0 : (∑ k : Fin n, ξ k ⊗ₜ[𝕜] x k) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [Subsingleton.elim (ξ k) 0, TensorProduct.zero_tmul]
    exact ⟨0, by simp, by rw [map_zero, hu0]⟩

/-- Every `L_p^0(X)`-coisometric map extends to an `L_p(X)`-coisometric map via
`lp0ToLpLSpace`. -/
theorem IsLCoisometric.lp0ToLp {S₀_G : LSpace 𝕜 (LpSimple 𝕜 p μ) G}
    {S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E} {τ : G →ₗ[𝕜] E}
    (hτ₀ : IsLCoisometric S₀_G S₀_E τ) :
    IsLCoisometric (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) τ := by
  refine IsLCoisometric.of_lpToLp0 ?_
  simpa only [lpToLp0_lp0ToLp] using hτ₀

/-- Equivalence of `L_p^0(X)`-coisometricity and `L_p(X)`-coisometricity under `lpToLp0LSpace`. -/
theorem isLCoisometric_lpToLp0_iff (S_G : LSpace 𝕜 (Lp 𝕜 p μ) G)
    (S_E : LSpace 𝕜 (Lp 𝕜 p μ) E) (τ : G →ₗ[𝕜] E) :
    IsLCoisometric (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) τ ↔ IsLCoisometric S_G S_E τ :=
  ⟨IsLCoisometric.of_lpToLp0, IsLCoisometric.lpToLp0⟩

/-- Equivalence of `L_p(X)`-coisometricity and `L_p^0(X)`-coisometricity under `lp0ToLpLSpace`. -/
theorem isLCoisometric_lp0ToLp_iff (S₀_G : LSpace 𝕜 (LpSimple 𝕜 p μ) G)
    (S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (τ : G →ₗ[𝕜] E) :
    IsLCoisometric (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) τ ↔ IsLCoisometric S₀_G S₀_E τ :=
  ⟨fun h ↦ by simpa only [lpToLp0_lp0ToLp] using h.lpToLp0, IsLCoisometric.lp0ToLp⟩

/-- Being a retraction over `L_p^0(X)` is equivalent to being a retraction over `L_p(X)`. -/
theorem isRetraction_lpToLp0_iff (S_G : LSpace 𝕜 (Lp 𝕜 p μ) G)
    (S_E : LSpace 𝕜 (Lp 𝕜 p μ) E) (σ : G →ₗ[𝕜] E) :
    IsRetraction (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) σ ↔ IsRetraction S_G S_E σ := by
  rw [isRetraction_def, isRetraction_def, isLContractive_lpToLp0_iff]
  exact and_congr_right' (exists_congr fun ρ ↦
    and_congr_left' (isLContractive_lpToLp0_iff S_E S_G ρ))

/-- Being a retraction over `L_p(X)` is equivalent to being a retraction over `L_p^0(X)`
(`lp0ToLpLSpace` form). -/
theorem isRetraction_lp0ToLp_iff (S₀_G : LSpace 𝕜 (LpSimple 𝕜 p μ) G)
    (S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (σ : G →ₗ[𝕜] E) :
    IsRetraction (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) σ ↔ IsRetraction S₀_G S₀_E σ := by
  simpa only [lpToLp0_lp0ToLp] using
    (isRetraction_lpToLp0_iff (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) σ).symm

/-- Being a near-retraction over `L_p^0(X)` is equivalent to being a near-retraction over
`L_p(X)`. -/
theorem isNearRetraction_lpToLp0_iff (S_G : LSpace 𝕜 (Lp 𝕜 p μ) G)
    (S_E : LSpace 𝕜 (Lp 𝕜 p μ) E) (σ : G →ₗ[𝕜] E) :
    IsNearRetraction (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) σ ↔ IsNearRetraction S_G S_E σ := by
  rw [isNearRetraction_def, isNearRetraction_def, isLContractive_lpToLp0_iff]
  refine and_congr_right' (forall₂_congr fun ε _ ↦ exists_congr fun ρ ↦ ?_)
  rw [isLBounded_lpToLp0_iff, lbNorm_lpToLp0]

/-- Being a near-retraction over `L_p(X)` is equivalent to being a near-retraction over
`L_p^0(X)` (`lp0ToLpLSpace` form). -/
theorem isNearRetraction_lp0ToLp_iff (S₀_G : LSpace 𝕜 (LpSimple 𝕜 p μ) G)
    (S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E) (σ : G →ₗ[𝕜] E) :
    IsNearRetraction (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) σ ↔
      IsNearRetraction S₀_G S₀_E σ := by
  simpa only [lpToLp0_lp0ToLp] using
    (isNearRetraction_lpToLp0_iff (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) σ).symm

/-- Being a retract over `L_p^0(X)` is equivalent to being a retract over `L_p(X)`. -/
theorem isRetract_lpToLp0_iff (S_E : LSpace 𝕜 (Lp 𝕜 p μ) E)
    (S_G : LSpace 𝕜 (Lp 𝕜 p μ) G) :
    IsRetract (lpToLp0LSpace S_E) (lpToLp0LSpace S_G) ↔ IsRetract S_E S_G := by
  rw [isRetract_def, isRetract_def]
  exact exists_congr (isRetraction_lpToLp0_iff S_G S_E)

/-- Being a retract over `L_p(X)` is equivalent to being a retract over `L_p^0(X)`
(`lp0ToLpLSpace` form). -/
theorem isRetract_lp0ToLp_iff (S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E)
    (S₀_G : LSpace 𝕜 (LpSimple 𝕜 p μ) G) :
    IsRetract (lp0ToLpLSpace S₀_E) (lp0ToLpLSpace S₀_G) ↔ IsRetract S₀_E S₀_G := by
  rw [isRetract_def, isRetract_def]
  exact exists_congr (isRetraction_lp0ToLp_iff S₀_G S₀_E)

/-- Being a near-retract over `L_p^0(X)` is equivalent to being a near-retract over `L_p(X)`. -/
theorem isNearRetract_lpToLp0_iff (S_E : LSpace 𝕜 (Lp 𝕜 p μ) E)
    (S_G : LSpace 𝕜 (Lp 𝕜 p μ) G) :
    IsNearRetract (lpToLp0LSpace S_E) (lpToLp0LSpace S_G) ↔ IsNearRetract S_E S_G := by
  rw [isNearRetract_def, isNearRetract_def]
  exact exists_congr (isNearRetraction_lpToLp0_iff S_G S_E)

/-- Being a near-retract over `L_p(X)` is equivalent to being a near-retract over `L_p^0(X)`
(`lp0ToLpLSpace` form). -/
theorem isNearRetract_lp0ToLp_iff (S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E)
    (S₀_G : LSpace 𝕜 (LpSimple 𝕜 p μ) G) :
    IsNearRetract (lp0ToLpLSpace S₀_E) (lp0ToLpLSpace S₀_G) ↔ IsNearRetract S₀_E S₀_G := by
  rw [isNearRetract_def, isNearRetract_def]
  exact exists_congr (isNearRetraction_lp0ToLp_iff S₀_G S₀_E)

end LpVsLp0Coisometries

/-! ### Part 3: Characterization of well-composed `L_p^0(X)`-spaces -/

section WellComposedLp0

universe u𝕜 uα uW uι

/-- Canonical `L_p^0(X)`-space structure `⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` on
`L1DirectSum 𝕜 (fun i : ι ↦ PiLp q (fun _ : Fin (n i) ↦ 𝕜))`. -/
def lp0MinPiLpSum (𝕜 : Type u𝕜) [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (μ : Measure α)
    {ι : Type uι} (n : ι → ℕ) :
    LSpace 𝕜 (LpSimple 𝕜 p μ)
      (L1DirectSum 𝕜 (fun i : ι ↦ PiLp q (fun _ : Fin (n i) ↦ 𝕜))) :=
  l1DirectSumLSpace (fun i : ι ↦
    minLSpace 𝕜 (LpSimple 𝕜 p μ) (PiLp q (fun _ : Fin (n i) ↦ 𝕜)))

/-- Definitional equality for `lp0MinPiLpSum`. -/
theorem lp0MinPiLpSum_def (𝕜 : Type u𝕜) [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (μ : Measure α)
    {ι : Type uι} (n : ι → ℕ) :
    lp0MinPiLpSum 𝕜 p q μ n =
      l1DirectSumLSpace (fun i : ι ↦
        minLSpace 𝕜 (LpSimple 𝕜 p μ) (PiLp q (fun _ : Fin (n i) ↦ 𝕜))) := by
  unfold lp0MinPiLpSum; rfl

/-- Extending `lp0MinPiLpSum` to `Lp 𝕜 p μ` yields the `ℓ_1`-sum of minimal `Lp 𝕜 p μ`-spaces
`⊕_{i ∈ ι} MIN(ℓ_q^{n_i})`. -/
@[simp]
theorem lp0ToLp_lp0MinPiLpSum (𝕜 : Type u𝕜) [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (μ : Measure α) [SigmaFinite μ]
    {ι : Type uι} (n : ι → ℕ) :
    lp0ToLpLSpace (lp0MinPiLpSum 𝕜 p q μ n) =
      l1DirectSumLSpace (fun i : ι ↦ minLSpace 𝕜 (Lp 𝕜 p μ) (PiLp q (fun _ : Fin (n i) ↦ 𝕜))) := by
  rw [lp0MinPiLpSum_def, lp0ToLp_l1DirectSumLSpace]
  congr 1; funext i; exact lp0ToLp_minLSpace

/-- Predicate asserting that an `L_p^0(X)`-space `(W, S_W)` is `L_p^0(X)`-isometrically
isomorphic to `lp0MinPiLpSum 𝕜 p q μ n` for some index type `ι : Type uι` and dimension family
`n : ι → ℕ`. -/
def IsLp0MinPiLpSum {𝕜 : Type u𝕜} [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) [Fact (1 ≤ q)] {μ : Measure α}
    {W : Type uW} [AddCommGroup W] [Module 𝕜 W]
    (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W) : Prop :=
  ∃ (ι : Type uι) (n : ι → ℕ)
    (e : W ≃ₗ[𝕜] L1DirectSum 𝕜 (fun i : ι ↦ PiLp q (fun _ : Fin (n i) ↦ 𝕜))),
    IsLIsometric S_W (lp0MinPiLpSum 𝕜 p q μ n) e.toLinearMap

/-- Definitional equality for `IsLp0MinPiLpSum`. -/
theorem isLp0MinPiLpSum_def {𝕜 : Type u𝕜} [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) [Fact (1 ≤ q)] {μ : Measure α}
    {W : Type uW} [AddCommGroup W] [Module 𝕜 W]
    (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W) :
    IsLp0MinPiLpSum.{u𝕜, uα, uW, uι} q S_W =
      (∃ (ι : Type uι) (n : ι → ℕ)
        (e : W ≃ₗ[𝕜] L1DirectSum 𝕜 (fun i : ι ↦ PiLp q (fun _ : Fin (n i) ↦ 𝕜))),
        IsLIsometric S_W (lp0MinPiLpSum 𝕜 p q μ n) e.toLinearMap) := by
  unfold IsLp0MinPiLpSum; rfl

/-- Characterization of `IsLp0MinPiLpSum`. -/
@[simp]
theorem isLp0MinPiLpSum_iff {𝕜 : Type u𝕜} [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) [Fact (1 ≤ q)] {μ : Measure α}
    {W : Type uW} [AddCommGroup W] [Module 𝕜 W]
    (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W) :
    IsLp0MinPiLpSum.{u𝕜, uα, uW, uι} q S_W ↔
      ∃ (ι : Type uι) (n : ι → ℕ)
        (e : W ≃ₗ[𝕜] L1DirectSum 𝕜 (fun i : ι ↦ PiLp q (fun _ : Fin (n i) ↦ 𝕜))),
        IsLIsometric S_W (lp0MinPiLpSum 𝕜 p q μ n) e.toLinearMap := by
  rw [isLp0MinPiLpSum_def]

/-- Every canonical `lp0MinPiLpSum 𝕜 p q μ n` satisfies `IsLp0MinPiLpSum`. -/
theorem lp0MinPiLpSum_isLp0MinPiLpSum (𝕜 : Type u𝕜) [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (μ : Measure α)
    {ι : Type uι} (n : ι → ℕ) :
    IsLp0MinPiLpSum.{u𝕜, uα, max uι u𝕜, uι} q (lp0MinPiLpSum 𝕜 p q μ n) :=
  ⟨ι, n, LinearEquiv.refl 𝕜 _, (isLIsometric_def _ _ _).mpr fun u ↦ by simp⟩

private def strongDualCongrLIE {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (e : E ≃ₗᵢ[𝕜] F) :
    StrongDual 𝕜 E ≃ₗᵢ[𝕜] StrongDual 𝕜 F where
  toFun φ := φ.comp e.symm.toLinearIsometry.toContinuousLinearMap
  invFun ψ := ψ.comp e.toLinearIsometry.toContinuousLinearMap
  left_inv φ := ContinuousLinearMap.ext fun x ↦ by simp
  right_inv ψ := ContinuousLinearMap.ext fun y ↦ by simp
  map_add' _ _ := ContinuousLinearMap.ext fun y ↦ by simp
  map_smul' _ _ := ContinuousLinearMap.ext fun y ↦ by simp
  norm_map' φ := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ) fun y ↦ by
      simpa [e.symm.norm_map y] using φ.le_opNorm (e.symm y))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      simpa [e.norm_map x] using
        (φ.comp e.symm.toLinearIsometry.toContinuousLinearMap).le_opNorm (e x))

private theorem mapLIE_isLIsometric_min {𝕜 L : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L] {ι : Type*} {X Y : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]
    (e : ∀ i, X i ≃ₗᵢ[𝕜] Y i) :
    IsLIsometric
      (l1DirectSumLSpace fun i ↦ minLSpace 𝕜 L (X i))
      (l1DirectSumLSpace fun i ↦ minLSpace 𝕜 L (Y i))
      (L1DirectSum.mapLIE e).toLinearEquiv.toLinearMap := by
  rw [isLIsometric_def]
  intro u
  rw [l1DirectSumLSpace_tensorNorm_eq_tsum, l1DirectSumLSpace_tensorNorm_eq_tsum]
  refine tsum_congr fun i ↦ ?_
  have hcoord : L1DirectSum.tensorRightDirectSumEquiv 𝕜 L Y
      (lTensorMap L (L1DirectSum.mapLIE e).toLinearEquiv.toLinearMap u) i =
      lTensorMap L (e i).toLinearIsometry.toLinearMap
        (L1DirectSum.tensorRightDirectSumEquiv 𝕜 L X u i) := by
    induction u using TensorProduct.inductionOn with
    | tmul ξ x =>
        rw [lTensorMap_tmul, L1DirectSum.tensorRightDirectSumEquiv_tmul,
          L1DirectSum.tensorRightDirectSumEquiv_tmul, lTensorMap_tmul]
        change ξ ⊗ₜ[𝕜] (L1DirectSum.mapLIE e x i) = ξ ⊗ₜ[𝕜] (e i (x i))
        rw [L1DirectSum.mapLIE_apply]
    | add _ _ h₁ h₂ => simp only [map_add, DirectSum.add_apply, h₁, h₂]
  rw [hcoord]
  exact (isLIsometric_def _ _ _).mp (isLIsometric_minLSpace_minLSpace (e i).toLinearIsometry) _

/-- For every contractively complemented finite-dimensional subspace `Z` of `LpSimple 𝕜 p μ` and
Hölder conjugate `1 ≤ q ≤ ∞`, `StrongDual 𝕜 Z.subspace` is linearly isometric to
`PiLp q (fun _ : Fin (Module.finrank 𝕜 Z.subspace) ↦ 𝕜)`. -/
theorem finDimComplementedSubspace_strongDual_equiv_piLp {𝕜 : Type u𝕜} [RCLike 𝕜]
    {α : Type uα} [MeasurableSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    [p.HolderConjugate q] {μ : Measure α}
    (Z : FinDimComplementedSubspace 𝕜 (LpSimple 𝕜 p μ)) :
    Nonempty (StrongDual 𝕜 Z.subspace ≃ₗᵢ[𝕜]
      PiLp q (fun _ : Fin (Module.finrank 𝕜 Z.subspace) ↦ 𝕜)) := by
  let P_endo : LpSimple 𝕜 p μ →L[𝕜] LpSimple 𝕜 p μ := Z.subspace.subtypeL.comp Z.proj
  have hPe_norm : ‖P_endo‖ ≤ 1 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul Z.subspace.subtypeₗᵢ.norm_toContinuousLinearMap_le Z.norm_proj_le
        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  have hPe_idem : P_endo.comp P_endo = P_endo := by
    ext1 f
    change (Z.proj (Z.proj f) : LpSimple 𝕜 p μ) = Z.proj f
    rw [Z.proj_apply_coe (Z.proj f)]
  have hPe_range : LinearMap.range P_endo.toLinearMap = Z.subspace := by
    ext f
    constructor
    · rintro ⟨g, rfl⟩; exact (Z.proj g).2
    · intro hf; exact ⟨f, congrArg Subtype.val (Z.proj_apply_coe ⟨f, hf⟩)⟩
  obtain ⟨ν, Pπ, hPπ_norm, hPπ_idem, ⟨e₁⟩⟩ :=
    exists_partition_contractive_proj_of_finiteDimensional Z.subspace P_endo hPe_norm hPe_idem
      hPe_range
  obtain ⟨e₂⟩ := piLp_range_equiv_piLp_of_contractive_idem Pπ hPπ_norm hPπ_idem
  have hdim : Module.finrank 𝕜 (LinearMap.range Pπ.toLinearMap) = Module.finrank 𝕜 Z.subspace :=
    e₁.symm.toLinearEquiv.finrank_eq
  let eZ : Z.subspace ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin (Module.finrank 𝕜 Z.subspace) ↦ 𝕜) :=
    (e₁.trans e₂).trans (LinearIsometryEquiv.piLpCongrLeft p 𝕜 𝕜 (finCongr hdim))
  exact ⟨(strongDualCongrLIE eZ).trans
    (piLpStrongDualEquiv 𝕜 (Fin (Module.finrank 𝕜 Z.subspace)) p q).symm⟩

/-- **Unconditional forward direction**: every well-composed `L_p^0(X)`-space is
`L_p^0(X)`-isometrically isomorphic to `⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` (`1/p + 1/q = 1`). -/
theorem IsWellComposed.isLp0MinPiLpSum {𝕜 : Type u𝕜} [RCLike 𝕜]
    {α : Type uα} [MeasurableSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    [p.HolderConjugate q] {μ : Measure α}
    {W : Type uW} [AddCommGroup W] [Module 𝕜 W] {S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W}
    (hwc : IsWellComposed.{u𝕜, max u𝕜 uα, uW, uι} S_W) :
    IsLp0MinPiLpSum.{u𝕜, uα, uW, uι} q S_W := by
  obtain ⟨ι, Z, e₀, he₀⟩ := (isWellComposed_iff S_W).mp hwc
  let n : ι → ℕ := fun i ↦ Module.finrank 𝕜 (Z i).subspace
  let eD : ∀ i : ι, StrongDual 𝕜 (Z i).subspace ≃ₗᵢ[𝕜] PiLp q (fun _ : Fin (n i) ↦ 𝕜) :=
    fun i ↦ (finDimComplementedSubspace_strongDual_equiv_piLp q (Z i)).some
  have hmap : IsLIsometric (wellComposedLSpace Z) (lp0MinPiLpSum 𝕜 p q μ n)
      (L1DirectSum.mapLIE eD).toLinearEquiv.toLinearMap := by
    rw [wellComposedLSpace_def, lp0MinPiLpSum_def]
    exact mapLIE_isLIsometric_min eD
  exact ⟨ι, n, e₀.trans (L1DirectSum.mapLIE eD).toLinearEquiv, hmap.comp he₀⟩

private theorem exists_linearIndependent_fin_of_not_finiteDimensional {K V : Type*}
    [DivisionRing K] [AddCommGroup V] [Module K V] (hinf : ¬ FiniteDimensional K V) :
    ∀ m : ℕ, ∃ f : Fin m → V, LinearIndependent K f
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | m + 1 => by
      obtain ⟨f, hf⟩ := exists_linearIndependent_fin_of_not_finiteDimensional hinf m
      let S : Submodule K V := Submodule.span K (Set.range f)
      have : FiniteDimensional K S := FiniteDimensional.span_of_finite K (Set.finite_range f)
      have hnot_top : ¬ ∀ x : V, x ∈ S := fun hall ↦
        hinf (Module.Finite.equiv (LinearEquiv.ofTop S (Submodule.eq_top_iff'.mpr hall)))
      push Not at hnot_top
      obtain ⟨x, hx⟩ := hnot_top
      exact ⟨Fin.cons x f, hf.finCons hx⟩

private theorem exists_finDimComplementedSubspace_strongDual_equiv_piLp {𝕜 : Type u𝕜} [RCLike 𝕜]
    {α : Type uα} [MeasurableSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    [p.HolderConjugate q] {μ : Measure α} [SigmaFinite μ]
    (hinf : ¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ)) (m : ℕ) :
    ∃ Z : FinDimComplementedSubspace 𝕜 (LpSimple 𝕜 p μ),
      Nonempty (StrongDual 𝕜 Z.subspace ≃ₗᵢ[𝕜] PiLp q (fun _ : Fin m ↦ 𝕜)) := by
  obtain ⟨f, hf⟩ := exists_linearIndependent_fin_of_not_finiteDimensional hinf m
  obtain ⟨ν, hν⟩ := lpSimple_isProperlyPresented f
  let f' : Fin m → partitionSimpleSubmodule 𝕜 p μ ν := fun k ↦ ⟨f k, hν k⟩
  have hf' : LinearIndependent 𝕜 f' :=
    LinearIndependent.of_comp (partitionSimpleSubmodule 𝕜 p μ ν).subtype hf
  have hcard_eq : Module.finrank 𝕜 (partitionSimpleSubmodule 𝕜 p μ ν) = ν.card := by
    have h1 := (partitionSimpleSubmodule_linearIsometryEquiv 𝕜 p μ ν).toLinearEquiv.finrank_eq
    have h2 := (WithLp.linearEquiv p 𝕜 (Fin ν.card → 𝕜)).finrank_eq
    rw [h1, h2, Module.finrank_fin_fun]
  have hm_le : m ≤ ν.card := by
    simpa [hcard_eq] using hf'.fintype_card_le_finrank
  let ν' : FiniteMeasPartition μ p :=
    { card := m
      sets := fun i ↦ ν.sets (Fin.castLE hm_le i)
      measurableSet := fun i ↦ ν.measurableSet (Fin.castLE hm_le i)
      pairwise_disjoint := fun i j hij ↦
        ν.pairwise_disjoint ((Fin.castLE_injective hm_le).ne hij)
      measure_pos := fun i ↦ ν.measure_pos (Fin.castLE hm_le i)
      measure_ne_top_or_top := fun i ↦ ν.measure_ne_top_or_top (Fin.castLE hm_le i) }
  let Z : FinDimComplementedSubspace 𝕜 (LpSimple 𝕜 p μ) :=
    { subspace := partitionSimpleSubmodule 𝕜 p μ ν'
      finiteDimensional := inferInstance
      proj := lpSimplePartitionProj 𝕜 p μ ν'
      norm_proj_le := opNorm_lpSimplePartitionProj_le ν'
      proj_coe := lpSimplePartitionProj_apply_coe ν' }
  let eZ : Z.subspace ≃ₗᵢ[𝕜] PiLp p (fun _ : Fin m ↦ 𝕜) :=
    partitionSimpleSubmodule_linearIsometryEquiv 𝕜 p μ ν'
  exact ⟨Z, ⟨(strongDualCongrLIE eZ).trans (piLpStrongDualEquiv 𝕜 (Fin m) p q).symm⟩⟩

/-- **Converse direction** (when `LpSimple 𝕜 p μ` is infinite-dimensional): every `ℓ_1`-sum
`⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` (`1/p + 1/q = 1`) is a well-composed `L_p^0(X)`-space. -/
theorem IsLp0MinPiLpSum.isWellComposed {𝕜 : Type u𝕜} [RCLike 𝕜]
    {α : Type uα} [MeasurableSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [p.HolderConjugate q] {μ : Measure α} [SigmaFinite μ]
    (hinf : ¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ))
    {W : Type uW} [AddCommGroup W] [Module 𝕜 W] {S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W}
    (hsum : IsLp0MinPiLpSum.{u𝕜, uα, uW, uι} q S_W) :
    IsWellComposed.{u𝕜, max u𝕜 uα, uW, uι} S_W := by
  obtain ⟨ι, n, e₀, he₀⟩ := (isLp0MinPiLpSum_iff q S_W).mp hsum
  choose Z hZ using fun i : ι ↦
    exists_finDimComplementedSubspace_strongDual_equiv_piLp q hinf (n i)
  let eInv : ∀ i : ι, PiLp q (fun _ : Fin (n i) ↦ 𝕜) ≃ₗᵢ[𝕜] StrongDual 𝕜 (Z i).subspace :=
    fun i ↦ (hZ i).some.symm
  have hmap : IsLIsometric (lp0MinPiLpSum 𝕜 p q μ n) (wellComposedLSpace Z)
      (L1DirectSum.mapLIE eInv).toLinearEquiv.toLinearMap := by
    rw [lp0MinPiLpSum_def, wellComposedLSpace_def]
    exact mapLIE_isLIsometric_min eInv
  rw [isWellComposed_iff]
  exact ⟨ι, Z, e₀.trans (L1DirectSum.mapLIE eInv).toLinearEquiv, hmap.comp he₀⟩

/-- When `LpSimple 𝕜 p μ` is infinite-dimensional, an `L_p^0(X)`-space is well-composed if and
only if it is `L_p^0(X)`-isometrically isomorphic to `⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` (`1/p + 1/q = 1`).
-/
theorem lp0_isWellComposed_iff_isLp0MinPiLpSum {𝕜 : Type u𝕜} [RCLike 𝕜]
    {α : Type uα} [MeasurableSpace α] {p : ℝ≥0∞} [Fact (1 ≤ p)] (q : ℝ≥0∞) [Fact (1 ≤ q)]
    [p.HolderConjugate q] {μ : Measure α} [SigmaFinite μ]
    (hinf : ¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ))
    {W : Type uW} [AddCommGroup W] [Module 𝕜 W] (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W) :
    IsWellComposed.{u𝕜, max u𝕜 uα, uW, uι} S_W ↔
      IsLp0MinPiLpSum.{u𝕜, uα, uW, uι} q S_W :=
  ⟨fun h ↦ h.isLp0MinPiLpSum q, fun h ↦ h.isWellComposed hinf⟩

end WellComposedLp0

/-! ### Part 4: Characterization of projective `L_p^0(X)`- and `L_p(X)`-spaces -/

section LpProjectivityCharacterization

universe u𝕜 uα uP uE uW uι v w

private def uliftPullbackLSpace {𝕜 L E' E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [AddCommGroup E'] [Module 𝕜 E'] [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) (e : E' ≃ₗ[𝕜] E) : LSpace 𝕜 L E' where
  tensorNorm := S_E.tensorNorm.comp (lTensorMap L e.toLinearMap)
  eq_zero_of_tensorNorm_eq_zero {u} hu := by
    have h0 : lTensorMap L e.toLinearMap u = 0 := S_E.eq_zero_of_tensorNorm_eq_zero hu
    have hcomp : lTensorMap L e.symm.toLinearMap (lTensorMap L e.toLinearMap u) = u := by
      rw [← LinearMap.comp_apply, ← lTensorMap_comp]
      have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
      rw [hid, lTensorMap_id, LinearMap.id_apply]
    rw [← hcomp, h0, map_zero]
  tensorNorm_rTensor_le a u := by
    change S_E.tensorNorm (lTensorMap L e.toLinearMap (LinearMap.rTensor E' a.toLinearMap u)) ≤
      ‖a‖ * S_E.tensorNorm (lTensorMap L e.toLinearMap u)
    have hcomm : lTensorMap L e.toLinearMap (LinearMap.rTensor E' a.toLinearMap u) =
        LinearMap.rTensor E a.toLinearMap (lTensorMap L e.toLinearMap u) := by
      induction u using TensorProduct.inductionOn with
      | tmul _ _ => simp
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
    rw [hcomm]
    exact S_E.tensorNorm_rTensor_le a _

private theorem uliftPullbackLSpace_isLIsometric {𝕜 L E' E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup L] [NormedSpace 𝕜 L]
    [AddCommGroup E'] [Module 𝕜 E'] [AddCommGroup E] [Module 𝕜 E]
    (S_E : LSpace 𝕜 L E) (e : E' ≃ₗ[𝕜] E) :
    IsLIsometric (uliftPullbackLSpace S_E e) S_E e.toLinearMap :=
  (isLIsometric_def _ _ _).mpr fun _ ↦ rfl

private theorem isMetricallyProjective_lower_codomain.{u₁, u₂, u₃, u₄, u₅, u₆}
    {𝕜 : Type u₁} {L : Type u₂} {P : Type u₃}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] [AddCommGroup P] [Module 𝕜 P]
    {S_P : LSpace 𝕜 L P}
    (hmp : IsMetricallyProjective.{u₁, u₂, u₃, u₄, max u₅ u₆} S_P) :
    IsMetricallyProjective.{u₁, u₂, u₃, u₄, u₅} S_P := by
  rw [isMetricallyProjective_iff] at hmp ⊢
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  let e : ULift.{u₆, u₅} E ≃ₗ[𝕜] E := ULift.moduleEquiv
  let S_E' := uliftPullbackLSpace S_E e
  have he : IsLIsometric S_E S_E' e.symm.toLinearMap :=
    (uliftPullbackLSpace_isLIsometric S_E e).symm
  obtain ⟨hτc, hτs⟩ := isLStrictlyCoisometric_iff.mp hτ
  have hτ' : IsLStrictlyCoisometric S_G S_E' (e.symm.toLinearMap.comp τ) := by
    refine isLStrictlyCoisometric_iff.mpr ⟨he.isLContractive.comp hτc, fun v' hv' ↦ ?_⟩
    have hv : S_E.tensorNorm (lTensorMap L e.toLinearMap v') ≤ 1 := by
      rwa [(isLIsometric_def _ _ _).mp (uliftPullbackLSpace_isLIsometric S_E e) v']
    obtain ⟨u, hu_le, hu_eq⟩ := hτs _ hv
    refine ⟨u, hu_le, ?_⟩
    rw [lTensorMap_comp, LinearMap.comp_apply, hu_eq, ← LinearMap.comp_apply, ← lTensorMap_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
    rw [hid, lTensorMap_id, LinearMap.id_apply]
  obtain ⟨ψ, hψc, hψ_eq⟩ := hmp S_G S_E' _ (e.symm.toLinearMap.comp φ) hτ'
    (he.isLContractive.comp hφ)
  refine ⟨ψ, hψc, ?_⟩
  ext x
  exact e.symm.injective (LinearMap.congr_fun hψ_eq x)

private theorem isExtremelyProjective_lower_codomain.{u₁, u₂, u₃, u₄, u₅, u₆}
    {𝕜 : Type u₁} {L : Type u₂} {P : Type u₃}
    [RCLike 𝕜] [NormedAddCommGroup L] [NormedSpace 𝕜 L] [AddCommGroup P] [Module 𝕜 P]
    {S_P : LSpace 𝕜 L P}
    (hep : IsExtremelyProjective.{u₁, u₂, u₃, u₄, max u₅ u₆} S_P) :
    IsExtremelyProjective.{u₁, u₂, u₃, u₄, u₅} S_P := by
  rw [isExtremelyProjective_iff] at hep ⊢
  intro G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
  let e : ULift.{u₆, u₅} E ≃ₗ[𝕜] E := ULift.moduleEquiv
  let S_E' := uliftPullbackLSpace S_E e
  have he : IsLIsometric S_E S_E' e.symm.toLinearMap :=
    (uliftPullbackLSpace_isLIsometric S_E e).symm
  obtain ⟨hτc, hτs⟩ := isLCoisometric_iff.mp hτ
  have hτ' : IsLCoisometric S_G S_E' (e.symm.toLinearMap.comp τ) := by
    refine isLCoisometric_iff.mpr ⟨he.isLContractive.comp hτc, fun v' hv' ↦ ?_⟩
    have hv : S_E.tensorNorm (lTensorMap L e.toLinearMap v') < 1 := by
      rwa [(isLIsometric_def _ _ _).mp (uliftPullbackLSpace_isLIsometric S_E e) v']
    obtain ⟨u, hu_lt, hu_eq⟩ := hτs _ hv
    refine ⟨u, hu_lt, ?_⟩
    rw [lTensorMap_comp, LinearMap.comp_apply, hu_eq, ← LinearMap.comp_apply, ← lTensorMap_comp]
    have hid : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by ext x; simp
    rw [hid, lTensorMap_id, LinearMap.id_apply]
  have hφ'b : IsLBounded S_P S_E' (e.symm.toLinearMap.comp φ) :=
    he.isLContractive.isLBounded.comp hφb
  have hφ'lt : lbNorm S_P S_E' (e.symm.toLinearMap.comp φ) < 1 :=
    (lbNorm_comp_le he.isLContractive.isLBounded hφb).trans_lt
      ((mul_le_of_le_one_left (lbNorm_nonneg _ _ _) he.isLContractive.lbNorm_le_one).trans_lt hφlt)
  obtain ⟨ψ, hψc, hψ_eq⟩ := hep S_G S_E' _ (e.symm.toLinearMap.comp φ) hτ' hφ'b hφ'lt
  refine ⟨ψ, hψc, ?_⟩
  ext x
  exact e.symm.injective (LinearMap.congr_fun hψ_eq x)

variable {𝕜 : Type u𝕜} [RCLike 𝕜] {α : Type uα} [MeasurableSpace α]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α} [SigmaFinite μ]

/-- An `L_p^0(X)`-space `S₀_P` is metrically projective if and only if it is a retract of a
well-composed `L_p^0(X)`-space. -/
theorem lpSimple_isMetricallyProjective_iff {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S₀_P : LSpace 𝕜 (LpSimple 𝕜 p μ) P) :
    IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S₀_P ↔
      ∃ (W : Type (max uP u𝕜 uα)) (_ : AddCommGroup W) (_ : Module 𝕜 W)
        (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W),
        IsWellComposed.{u𝕜, max u𝕜 uα, max uP u𝕜 uα, max uP u𝕜 uα} S_W ∧
          IsRetract S₀_P S_W := by
  constructor
  · intro hmp
    have hmp' : IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP} S₀_P :=
      isMetricallyProjective_lower_codomain.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP, max u𝕜 uα} hmp
    exact hmp'.exists_isWellComposed_isRetract (lpSimple_isProperlyPresentedLSpace 𝕜 p μ)
  · rintro ⟨W, _, _, S_W, hwc, hret⟩
    exact hret.isMetricallyProjective_of_isWellComposed hwc

/-- Explicit `wellComposedLSpace` form of `lpSimple_isMetricallyProjective_iff`. -/
theorem lpSimple_isMetricallyProjective_iff_retract_wellComposedLSpace
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S₀_P : LSpace 𝕜 (LpSimple 𝕜 p μ) P) :
    IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S₀_P ↔
      ∃ (ι : Type (max uP u𝕜 uα))
        (Z : ι → FinDimComplementedSubspace 𝕜 (LpSimple 𝕜 p μ)),
        IsRetract S₀_P (wellComposedLSpace Z) := by
  constructor
  · intro hmp
    have hmp' : IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP} S₀_P :=
      isMetricallyProjective_lower_codomain.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP, max u𝕜 uα} hmp
    exact hmp'.exists_isRetract_wellComposedLSpace (lpSimple_isProperlyPresentedLSpace 𝕜 p μ)
  · rintro ⟨ι, Z, hret⟩
    exact hret.isMetricallyProjective_of_isWellComposed (wellComposedLSpace_isWellComposed Z)

/-- When `LpSimple 𝕜 p μ` is infinite-dimensional, an `L_p^0(X)`-space is metrically projective
if and only if it is a retract of `⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` (`1/p + 1/q = 1`). -/
theorem lpSimple_isMetricallyProjective_iff_retract_lp0MinPiLpSum
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hinf : ¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ))
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S₀_P : LSpace 𝕜 (LpSimple 𝕜 p μ) P) :
    IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S₀_P ↔
      ∃ (ι : Type (max uP u𝕜 uα)) (n : ι → ℕ),
        IsRetract S₀_P (lp0MinPiLpSum 𝕜 p q μ n) := by
  rw [lpSimple_isMetricallyProjective_iff_retract_wellComposedLSpace]
  constructor
  · rintro ⟨ι, Z, hret⟩
    obtain ⟨ι', n, e, he⟩ := (wellComposedLSpace_isWellComposed Z).isLp0MinPiLpSum q
    exact ⟨ι', n, hret.of_isLIsometric_right he⟩
  · rintro ⟨ι, n, hret⟩
    have hwc := (lp0MinPiLpSum_isLp0MinPiLpSum 𝕜 p q μ n).isWellComposed hinf
    obtain ⟨ι', Z, e, he⟩ := (isWellComposed_iff _).mp hwc
    exact ⟨ι', Z, hret.of_isLIsometric_right he⟩

/-- An `L_p^0(X)`-space `S₀_P` is extremely projective if and only if it is a near-retract of a
well-composed `L_p^0(X)`-space. -/
theorem lpSimple_isExtremelyProjective_iff {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S₀_P : LSpace 𝕜 (LpSimple 𝕜 p μ) P) :
    IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S₀_P ↔
      ∃ (W : Type (max uP u𝕜 uα)) (_ : AddCommGroup W) (_ : Module 𝕜 W)
        (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W),
        IsWellComposed.{u𝕜, max u𝕜 uα, max uP u𝕜 uα, max uP u𝕜 uα} S_W ∧
          IsNearRetract S₀_P S_W := by
  constructor
  · intro hep
    have hep' : IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP} S₀_P :=
      isExtremelyProjective_lower_codomain.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP, max u𝕜 uα} hep
    exact hep'.exists_isWellComposed_isNearRetract (lpSimple_isProperlyPresentedLSpace 𝕜 p μ)
  · rintro ⟨W, _, _, S_W, hwc, hnear⟩
    exact hnear.isExtremelyProjective_of_isWellComposed hwc

/-- Explicit `wellComposedLSpace` form of `lpSimple_isExtremelyProjective_iff`. -/
theorem lpSimple_isExtremelyProjective_iff_nearRetract_wellComposedLSpace
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S₀_P : LSpace 𝕜 (LpSimple 𝕜 p μ) P) :
    IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S₀_P ↔
      ∃ (ι : Type (max uP u𝕜 uα))
        (Z : ι → FinDimComplementedSubspace 𝕜 (LpSimple 𝕜 p μ)),
        IsNearRetract S₀_P (wellComposedLSpace Z) := by
  constructor
  · intro hep
    have hep' : IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP} S₀_P :=
      isExtremelyProjective_lower_codomain.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, uP, max u𝕜 uα} hep
    exact hep'.exists_isNearRetract_wellComposedLSpace (lpSimple_isProperlyPresentedLSpace 𝕜 p μ)
  · rintro ⟨ι, Z, hnear⟩
    exact hnear.isExtremelyProjective_of_isWellComposed (wellComposedLSpace_isWellComposed Z)

/-- When `LpSimple 𝕜 p μ` is infinite-dimensional, an `L_p^0(X)`-space is extremely projective
if and only if it is a near-retract of `⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` (`1/p + 1/q = 1`). -/
theorem lpSimple_isExtremelyProjective_iff_nearRetract_lp0MinPiLpSum
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hinf : ¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ))
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S₀_P : LSpace 𝕜 (LpSimple 𝕜 p μ) P) :
    IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S₀_P ↔
      ∃ (ι : Type (max uP u𝕜 uα)) (n : ι → ℕ),
        IsNearRetract S₀_P (lp0MinPiLpSum 𝕜 p q μ n) := by
  rw [lpSimple_isExtremelyProjective_iff_nearRetract_wellComposedLSpace]
  constructor
  · rintro ⟨ι, Z, hnear⟩
    obtain ⟨ι', n, e, he⟩ := (wellComposedLSpace_isWellComposed Z).isLp0MinPiLpSum q
    exact ⟨ι', n, hnear.of_isLIsometric_right he⟩
  · rintro ⟨ι, n, hnear⟩
    have hwc := (lp0MinPiLpSum_isLp0MinPiLpSum 𝕜 p q μ n).isWellComposed hinf
    obtain ⟨ι', Z, e, he⟩ := (isWellComposed_iff _).mp hwc
    exact ⟨ι', Z, hnear.of_isLIsometric_right he⟩

/-- Extreme projectivity over `L_p(X)` is equivalent to extreme projectivity over `L_p^0(X)` across
arbitrary target universes `v, w`. -/
theorem isExtremelyProjective_lpToLp0_iff {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 (Lp 𝕜 p μ) P) :
    IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, v, w} (lpToLp0LSpace S_P) ↔
      IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, v, w} S_P := by
  rw [isExtremelyProjective_iff, isExtremelyProjective_iff]
  constructor
  · intro hep G E _ _ _ _ S_G S_E τ φ hτ hφb hφlt
    have hφ₀b := (isLBounded_lpToLp0_iff S_P S_E φ).mpr hφb
    have hφ₀lt : lbNorm (lpToLp0LSpace S_P) (lpToLp0LSpace S_E) φ < 1 := by
      rwa [lbNorm_lpToLp0]
    obtain ⟨ψ, hψ₀c, hψ_eq⟩ := hep (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) τ φ
      hτ.lpToLp0 hφ₀b hφ₀lt
    exact ⟨ψ, (isLContractive_lpToLp0_iff S_P S_G ψ).mp hψ₀c, hψ_eq⟩
  · intro hep G E _ _ _ _ S₀_G S₀_E τ φ hτ₀ hφ₀b hφ₀lt
    have hφb : IsLBounded S_P (lp0ToLpLSpace S₀_E) φ := by
      rw [← isLBounded_lpToLp0_iff, lpToLp0_lp0ToLp]; exact hφ₀b
    have hφlt : lbNorm S_P (lp0ToLpLSpace S₀_E) φ < 1 := by
      rw [← lbNorm_lpToLp0, lpToLp0_lp0ToLp]; exact hφ₀lt
    obtain ⟨ψ, hψc, hψ_eq⟩ := hep (lp0ToLpLSpace S₀_G) (lp0ToLpLSpace S₀_E) τ φ
      hτ₀.lp0ToLp hφb hφlt
    refine ⟨ψ, ?_, hψ_eq⟩
    have h1 := (isLContractive_lpToLp0_iff S_P (lp0ToLpLSpace S₀_G) ψ).mpr hψc
    rwa [lpToLp0_lp0ToLp] at h1

/-- An `L_p(X)`-space `S_P` is extremely projective if and only if it is an `L_p(X)`-near-retract
of `lp0ToLpLSpace S_W` for some well-composed `L_p^0(X)`-space `S_W`. -/
theorem lp_isExtremelyProjective_iff {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 (Lp 𝕜 p μ) P) :
    IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S_P ↔
      ∃ (W : Type (max uP u𝕜 uα)) (_ : AddCommGroup W) (_ : Module 𝕜 W)
        (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W),
        IsWellComposed.{u𝕜, max u𝕜 uα, max uP u𝕜 uα, max uP u𝕜 uα} S_W ∧
          IsNearRetract S_P (lp0ToLpLSpace S_W) := by
  rw [← isExtremelyProjective_lpToLp0_iff, lpSimple_isExtremelyProjective_iff]
  refine exists_congr fun W ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun S_W ↦
    and_congr_right' ?_
  simpa only [lpToLp0_lp0ToLp] using (isNearRetract_lpToLp0_iff S_P (lp0ToLpLSpace S_W))

/-- Equivalent `L_p^0(X)`-formulation of `lp_isExtremelyProjective_iff`: `S_P` is extremely
projective over `L_p(X)` iff `lpToLp0LSpace S_P` is a near-retract of a well-composed
`L_p^0(X)`-space. -/
theorem lp_isExtremelyProjective_iff_lpToLp0 {P : Type uP} [AddCommGroup P] [Module 𝕜 P]
    (S_P : LSpace 𝕜 (Lp 𝕜 p μ) P) :
    IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S_P ↔
      ∃ (W : Type (max uP u𝕜 uα)) (_ : AddCommGroup W) (_ : Module 𝕜 W)
        (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W),
        IsWellComposed.{u𝕜, max u𝕜 uα, max uP u𝕜 uα, max uP u𝕜 uα} S_W ∧
          IsNearRetract (lpToLp0LSpace S_P) S_W := by
  rw [← isExtremelyProjective_lpToLp0_iff, lpSimple_isExtremelyProjective_iff]

/-- When `LpSimple 𝕜 p μ` is infinite-dimensional, an `L_p(X)`-space `S_P` is extremely projective
if and only if it is an `L_p(X)`-near-retract of `⊕_{i ∈ ι} MIN(ℓ_q^{n_i})` (`1/p + 1/q = 1`). -/
theorem lp_isExtremelyProjective_iff_nearRetract_lp0MinPiLpSum
    (q : ℝ≥0∞) [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hinf : ¬ FiniteDimensional 𝕜 (LpSimple 𝕜 p μ))
    {P : Type uP} [AddCommGroup P] [Module 𝕜 P] (S_P : LSpace 𝕜 (Lp 𝕜 p μ) P) :
    IsExtremelyProjective.{u𝕜, max u𝕜 uα, uP, max uP u𝕜 uα, max uP u𝕜 uα} S_P ↔
      ∃ (ι : Type (max uP u𝕜 uα)) (n : ι → ℕ),
        IsNearRetract S_P (lp0ToLpLSpace (lp0MinPiLpSum 𝕜 p q μ n)) := by
  rw [← isExtremelyProjective_lpToLp0_iff,
    lpSimple_isExtremelyProjective_iff_nearRetract_lp0MinPiLpSum q hinf]
  refine exists_congr fun ι ↦ exists_congr fun n ↦ ?_
  simpa only [lpToLp0_lp0ToLp] using
    (isNearRetract_lpToLp0_iff S_P (lp0ToLpLSpace (lp0MinPiLpSum 𝕜 p q μ n)))

/-- Every `L_p(X)`-space `S_P` whose restriction `lpToLp0LSpace S_P` is a retract of a
well-composed `L_p^0(X)`-space is metrically projective across arbitrary target universes `v, w`. -/
theorem lp_isMetricallyProjective_of_lpToLp0_retract_wellComposed
    {P : Type uP} {W : Type uW} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup W] [Module 𝕜 W]
    {S_P : LSpace 𝕜 (Lp 𝕜 p μ) P} {S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W}
    (hret : IsRetract (lpToLp0LSpace S_P) S_W)
    (hwc : IsWellComposed.{u𝕜, max u𝕜 uα, uW, uι} S_W) :
    IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, v, w} S_P := by
  have hmp₀ : IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, v, w} (lpToLp0LSpace S_P) :=
    hret.isMetricallyProjective_of_isWellComposed hwc
  rw [isMetricallyProjective_iff] at hmp₀ ⊢
  intro G E _ _ _ _ S_G S_E τ φ hτ hφ
  obtain ⟨ψ, hψ₀c, hψ_eq⟩ := hmp₀ (lpToLp0LSpace S_G) (lpToLp0LSpace S_E) τ φ
    hτ.lpToLp0 ((isLContractive_lpToLp0_iff S_P S_E φ).mpr hφ)
  exact ⟨ψ, (isLContractive_lpToLp0_iff S_P S_G ψ).mp hψ₀c, hψ_eq⟩

/-- Every `L_p(X)`-space `S_P` that is an `L_p(X)`-retract of `lp0ToLpLSpace S_W` for a
well-composed `L_p^0(X)`-space `S_W` is metrically projective across arbitrary target universes
`v, w`. -/
theorem lp_isMetricallyProjective_of_retract_wellComposed
    {P : Type uP} {W : Type uW} [AddCommGroup P] [Module 𝕜 P] [AddCommGroup W] [Module 𝕜 W]
    {S_P : LSpace 𝕜 (Lp 𝕜 p μ) P} {S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W}
    (hret : IsRetract S_P (lp0ToLpLSpace S_W))
    (hwc : IsWellComposed.{u𝕜, max u𝕜 uα, uW, uι} S_W) :
    IsMetricallyProjective.{u𝕜, max u𝕜 uα, uP, v, w} S_P := by
  have hret₀ : IsRetract (lpToLp0LSpace S_P) S_W := by
    have h1 := (isRetract_lpToLp0_iff S_P (lp0ToLpLSpace S_W)).mpr hret
    rwa [lpToLp0_lp0ToLp] at h1
  exact lp_isMetricallyProjective_of_lpToLp0_retract_wellComposed hret₀ hwc

/-- In particular, `lp0ToLpLSpace S_W` is metrically projective as an `L_p(X)`-space for every
well-composed `L_p^0(X)`-space `S_W`. -/
theorem IsWellComposed.lp0ToLp_isMetricallyProjective
    {W : Type uW} [AddCommGroup W] [Module 𝕜 W] {S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W}
    (hwc : IsWellComposed.{u𝕜, max u𝕜 uα, uW, uι} S_W) :
    IsMetricallyProjective.{u𝕜, max u𝕜 uα, uW, v, w} (lp0ToLpLSpace S_W) := by
  refine lp_isMetricallyProjective_of_retract_wellComposed ?_ hwc
  rw [isRetract_def]
  exact ⟨LinearMap.id, by
    rw [isRetraction_def]
    exact ⟨isLContractive_id _, LinearMap.id, isLContractive_id _, LinearMap.comp_id _⟩⟩

/-- Every `L_p^0(X)`-space `S₀_E` is an `L_p^0(X)`-strictly coisometric image of a well-composed
`L_p^0(X)`-space. -/
theorem lpSimple_exists_strictlyCoisometric_of_wellComposed
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E) :
    ∃ (W : Type (max uE u𝕜 uα)) (_ : AddCommGroup W) (_ : Module 𝕜 W)
      (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W) (π : W →ₗ[𝕜] E),
      IsWellComposed.{u𝕜, max u𝕜 uα, max uE u𝕜 uα, max uE u𝕜 uα} S_W ∧
        IsLStrictlyCoisometric S_W S₀_E π :=
  exists_isWellComposed_isLStrictlyCoisometric (lpSimple_isProperlyPresentedLSpace 𝕜 p μ) S₀_E

/-- Explicit `wellComposedLSpace` form of `lpSimple_exists_strictlyCoisometric_of_wellComposed`. -/
theorem lpSimple_exists_strictlyCoisometric_wellComposedLSpace
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S₀_E : LSpace 𝕜 (LpSimple 𝕜 p μ) E) :
    ∃ (ι : Type (max uE u𝕜 uα)) (Z : ι → FinDimComplementedSubspace 𝕜 (LpSimple 𝕜 p μ))
      (π : L1DirectSum 𝕜 (fun i : ι ↦ StrongDual 𝕜 (Z i).subspace) →ₗ[𝕜] E),
      IsLStrictlyCoisometric (wellComposedLSpace Z) S₀_E π :=
  exists_isLStrictlyCoisometric_wellComposedLSpace (lpSimple_isProperlyPresentedLSpace 𝕜 p μ) S₀_E

/-- Every `L_p(X)`-space `S_E` is an `L_p(X)`-coisometric image of `lp0ToLpLSpace S_W` for some
well-composed `L_p^0(X)`-space `S_W`. -/
theorem lp_exists_coisometric_of_wellComposed
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 (Lp 𝕜 p μ) E) :
    ∃ (W : Type (max uE u𝕜 uα)) (_ : AddCommGroup W) (_ : Module 𝕜 W)
      (S_W : LSpace 𝕜 (LpSimple 𝕜 p μ) W) (π : W →ₗ[𝕜] E),
      IsWellComposed.{u𝕜, max u𝕜 uα, max uE u𝕜 uα, max uE u𝕜 uα} S_W ∧
        IsLCoisometric (lp0ToLpLSpace S_W) S_E π := by
  obtain ⟨W, _, _, S_W, π, hwc, hπ⟩ :=
    lpSimple_exists_strictlyCoisometric_of_wellComposed (lpToLp0LSpace S_E)
  refine ⟨W, inferInstance, inferInstance, S_W, π, hwc, ?_⟩
  have hco := hπ.isLCoisometric.lp0ToLp
  rwa [lp0ToLp_lpToLp0] at hco

/-- Explicit `wellComposedLSpace` form of `lp_exists_coisometric_of_wellComposed`. -/
theorem lp_exists_coisometric_wellComposedLSpace
    {E : Type uE} [AddCommGroup E] [Module 𝕜 E] (S_E : LSpace 𝕜 (Lp 𝕜 p μ) E) :
    ∃ (ι : Type (max uE u𝕜 uα)) (Z : ι → FinDimComplementedSubspace 𝕜 (LpSimple 𝕜 p μ))
      (π : L1DirectSum 𝕜 (fun i : ι ↦ StrongDual 𝕜 (Z i).subspace) →ₗ[𝕜] E),
      IsLCoisometric (lp0ToLpLSpace (wellComposedLSpace Z)) S_E π := by
  obtain ⟨ι, Z, π, hπ⟩ := lpSimple_exists_strictlyCoisometric_wellComposedLSpace (lpToLp0LSpace S_E)
  refine ⟨ι, Z, π, ?_⟩
  have hco := hπ.isLCoisometric.lp0ToLp
  rwa [lp0ToLp_lpToLp0] at hco

end LpProjectivityCharacterization

/-! ### Part 5: Non-existence of `L_1(0, 1)`-strict coisometry from any well-composed space -/

section NotStrictCoisometry

universe uW uι

/-- For every well-composed `L_1^0(0, 1)`-space `(W, S₀)`, there does not exist any
`L_1(0, 1)`-strictly coisometric map from `lp0ToLpLSpace S₀` onto `MIN(C(Circle, ℝ))`. -/
theorem not_exists_strictCoisometry_minCircle_of_isWellComposed
    {W : Type uW} [AddCommGroup W] [Module ℝ W]
    (S₀ : LSpace ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) W)
    (hwc : IsWellComposed.{0, 0, uW, uι} S₀) :
    ¬ ∃ τ : W →ₗ[ℝ] C(Circle, ℝ),
      IsLStrictlyCoisometric (lp0ToLpLSpace S₀)
        (minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ))
        τ := by
  obtain ⟨ι, Z, e, he⟩ := (isWellComposed_iff S₀).mp hwc
  rw [wellComposedLSpace_def] at he
  exact not_exists_strictCoisometry_of_lp0Isometric_strongDualSum S₀
    (fun i ↦ (Z i).subspace) (fun i ↦ (Z i).proj) (fun i ↦ (Z i).norm_proj_le)
    (fun i ↦ (Z i).proj_coe) e he

/-- **Obstruction to strict coisometric presentation over `L_1(0, 1)`**: there exists an
`L_1(0, 1)`-space `(E, S_E)` (namely `C(Circle, ℝ)` with its minimal `L_1(0, 1)`-space structure)
that cannot be represented as an `L_1(0, 1)`-strictly coisometric image of `lp0ToLpLSpace S₀` for
any well-composed `L_1^0(0, 1)`-space `(W, S₀)`. -/
theorem exists_l1Space_not_strictCoisometric_image_of_isWellComposed :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E)
      (S_E : LSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) E),
      ∀ {W : Type uW} [AddCommGroup W] [Module ℝ W]
        (S₀ : LSpace ℝ (LpSimple ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) W),
        IsWellComposed.{0, 0, uW, uι} S₀ →
        ¬ ∃ τ : W →ₗ[ℝ] E, IsLStrictlyCoisometric (lp0ToLpLSpace S₀) S_E τ :=
  ⟨C(Circle, ℝ), inferInstance, inferInstance,
    minLSpace ℝ (Lp ℝ 1 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) C(Circle, ℝ),
    fun {_ _ _} S₀ hwc ↦ not_exists_strictCoisometry_minCircle_of_isWellComposed S₀ hwc⟩

end NotStrictCoisometry

end Papers.arxiv_2109_01786

end
