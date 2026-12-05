module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Klatt, "A Generalization of Thorpe's
   Inequality", arXiv:2106.13848, https://arxiv.org/abs/2106.13848. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13848.CharacteristicForms

import TauCeti.Analysis.InnerProductSpace.HodgeStar.Isometry

/-!
# Generalized Thorpe Identities, Pointwise Inequalities, and Levi-Civita Specialization

Lean 4 formalization (under standard Lean axioms) of Section 3.2 (Theorem *Generalized Thorpe
Inequalities*, Remark on oriented top-degree line bundles, and Klatt's explicit orthonormal
component proof for the Levi-Civita specialization) of Brian Klatt, *A Generalization of Thorpe's
Inequality* (`main.tex`, `arXiv:2106.13848v1`, lines 182–233).

## Main declarations (in `Papers.arxiv_2106_13848`)

* `choose_mul_eulerDensity_add_pontryaginDensity`,
  `choose_mul_eulerDensity_sub_pontryaginDensity`: algebraic sum and difference identities
  relating `binom(2k, k) * e(ξ) ± p_k(ξ)` to `‖(R^k)⁺₊‖² - ‖(R^k)⁻₊‖²` and
  `‖(R^k)⁻₋‖² - ‖(R^k)⁺₋‖²`, together with top-form counterparts
  `choose_smul_eulerForm_add_pontryaginForm` and `choose_smul_eulerForm_sub_pontryaginForm`.
* `topForm_smul_volumeForm_apply_nonneg_iff`: orientation positivity on top-degree forms.
* `generalized_thorpe_add_nonneg_at`, `generalized_thorpe_form_add_nonneg_at`,
  `generalized_thorpe_sub_nonneg_at`, `generalized_thorpe_form_sub_nonneg_at`,
  `generalized_thorpe_abs_le_at`, `generalized_thorpe_abs_le_at_of_hodgeStar_eq_self`: pointwise
  generalized Thorpe inequalities (`\eqref{GThorpe1}`, `\eqref{GThorpe2}`, `\eqref{Thorpe}`).
* `posNegPart_component_eq`, `negPosPart_component_eq`,
  `posNegPart_component_eq_negPosPart_swap_of_isCurvatureStructure`,
  `posNegPart_eq_zero_iff_negPosPart_eq_zero_via_components`: Klatt's explicit orthonormal
  component proof (`(T⁺₋)^{IJ} = (T⁻₊)^{JI}`), and `curvaturePower_posNeg_eq_zero_iff_negPos`,
  `thorpe_pointwise_tangent_of_negPos_eq_zero`, `thorpe_pointwise_tangent_of_posNeg_eq_zero` for
  the Levi-Civita connection on `TM`.

## Source correspondence

Corresponds to `main.tex`, Section 3.2 (`lines 182–233`):
* Theorem *Generalized Thorpe Inequalities* (`lines 184–207`): identities
  `choose_mul_eulerDensity_add_pontryaginDensity`,
  `choose_mul_eulerDensity_sub_pontryaginDensity`, `choose_smul_eulerForm_add_pontryaginForm`,
  `choose_smul_eulerForm_sub_pontryaginForm`; inequalities `\eqref{GThorpe1}`
  (`generalized_thorpe_add_nonneg_at`, `generalized_thorpe_form_add_nonneg_at`),
  `\eqref{GThorpe2}` (`generalized_thorpe_sub_nonneg_at`, `generalized_thorpe_form_sub_nonneg_at`),
  `\eqref{Thorpe}` (`generalized_thorpe_abs_le_at`,
  `generalized_thorpe_abs_le_at_of_hodgeStar_eq_self`, `thorpe_pointwise_tangent_of_negPos_eq_zero`,
  `thorpe_pointwise_tangent_of_posNeg_eq_zero`).
* Remark on oriented top-form line bundle (`lines 209–212`):
  `topForm_smul_volumeForm_apply_nonneg_iff`.
* Proof of Levi-Civita equivalence (`lines 214–233`): `posNegPart_component_eq`,
  `negPosPart_component_eq`, `posNegPart_component_eq_negPosPart_swap_of_isCurvatureStructure`,
  `posNegPart_eq_zero_iff_negPosPart_eq_zero_via_components`,
  `curvaturePower_posNeg_eq_zero_iff_negPos`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_13848

open Bundle FiberBundle Module TauCeti exteriorPower DifferentialGeometry
open scoped ContDiff Manifold RealInnerProductSpace TensorProduct

/-! ### Section 3.2: Generalized Thorpe Identities and Pointwise Inequalities -/

section TopFormRemark

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]

/-- Remark (`main.tex:209`): on an oriented manifold, evaluating `c • riemannianVolumeForm oM x` on
any positively oriented frame `v` preserves nonnegativity (`0 ≤ (c • vol) v ↔ 0 ≤ c`). -/
theorem topForm_smul_volumeForm_apply_nonneg_iff {n : ℕ}
    (oM : Manifold.Orientation I M (Fin n)) (x : M)
    (v : Basis (Fin n) ℝ (TangentSpace I x)) (hv : v.orientation = oM.orientationAt x) (c : ℝ) :
    0 ≤ (c • riemannianVolumeForm oM x) v ↔ 0 ≤ c := by
  let _ := oM.fact_finrank_tangentSpace x
  have hpos : 0 < riemannianVolumeForm oM x v := by
    rw [riemannianVolumeForm_apply]
    exact Orientation.volumeForm_apply_pos_iff.mpr hv
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_right hpos]

end TopFormRemark

section PointwiseThorpe

private lemma choose_two_mul_mul_factorial_sq (k : ℕ) :
    (Nat.choose (2 * k) k : ℝ) * (k.factorial : ℝ) ^ 2 = ((2 * k).factorial : ℝ) := by
  have h : Nat.choose (2 * k) k * k.factorial * (2 * k - k).factorial = (2 * k).factorial :=
    Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 2 * k)
  rw [show 2 * k - k = k by omega, mul_assoc, ← sq] at h
  exact_mod_cast h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {ξ : M → Type*} [TopologicalSpace (TotalSpace F ξ)]
  [∀ x, NormedAddCommGroup (ξ x)] [∀ x, InnerProductSpace ℝ (ξ x)]
  [FiberBundle F ξ] [VectorBundle ℝ F ξ] [ContMDiffVectorBundle ∞ F ξ I]
  [IsContMDiffRiemannianBundle I ∞ F ξ]
  (cov : CovariantDerivative I F ξ) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]

/-- **First Generalized Thorpe Identity (density level)**:
`choose (2 * k) k * e(ξ)(x) + p_k(ξ)(x) = (2 / ((2π)^(2k) (k!)^2)) (‖(R^k)⁺₊‖² - ‖(R^k)⁻₊‖²)`.
-/
theorem choose_mul_eulerDensity_add_pontryaginDensity (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (Nat.choose (2 * k) k : ℝ) * eulerDensity cov hcov oM oξ hdimF x +
        pontryaginDensity cov hdimF k oM x =
      (2 / ((2 * Real.pi) ^ (2 * k) * (k.factorial : ℝ) ^ 2)) *
        (‖curvaturePowerPosPos cov hcov oM oξ hdimF x‖ ^ 2 -
          ‖curvaturePowerNegPos cov hcov oM oξ hdimF x‖ ^ 2) := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  have he := eulerDensity_eq_four_way cov hcov oM oξ hdimF x
  have hp := pontryaginDensity_eq_four_way cov hcov oM oξ hdimF x
  dsimp only at he hp ⊢
  rw [he, hp, ← choose_two_mul_mul_factorial_sq k]
  have hpi : (2 * Real.pi) ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfac : (k.factorial : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hch : (Nat.choose (2 * k) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
  field_simp
  ring

/-- **Second Generalized Thorpe Identity (density level)**:
`choose (2 * k) k * e(ξ)(x) - p_k(ξ)(x) = (2 / ((2π)^(2k) (k!)^2)) (‖(R^k)⁻₋‖² - ‖(R^k)⁺₋‖²)`.
-/
theorem choose_mul_eulerDensity_sub_pontryaginDensity (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (Nat.choose (2 * k) k : ℝ) * eulerDensity cov hcov oM oξ hdimF x -
        pontryaginDensity cov hdimF k oM x =
      (2 / ((2 * Real.pi) ^ (2 * k) * (k.factorial : ℝ) ^ 2)) *
        (‖curvaturePowerNegNeg cov hcov oM oξ hdimF x‖ ^ 2 -
          ‖curvaturePowerPosNeg cov hcov oM oξ hdimF x‖ ^ 2) := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  have he := eulerDensity_eq_four_way cov hcov oM oξ hdimF x
  have hp := pontryaginDensity_eq_four_way cov hcov oM oξ hdimF x
  dsimp only at he hp ⊢
  rw [he, hp, ← choose_two_mul_mul_factorial_sq k]
  have hpi : (2 * Real.pi) ^ (2 * k) ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hfac : (k.factorial : ℝ) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hch : (Nat.choose (2 * k) k : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k ≤ 2 * k)).ne'
  field_simp
  ring

/-- **First Generalized Thorpe Identity (top-form level)** in `Λ^{4k} T^*_x M`. -/
theorem choose_smul_eulerForm_add_pontryaginForm (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (Nat.choose (2 * k) k : ℝ) • eulerForm cov hcov oξ hdimF x +
        pontryaginForm cov hdimF k x =
      ((2 / ((2 * Real.pi) ^ (2 * k) * (k.factorial : ℝ) ^ 2)) *
        (‖curvaturePowerPosPos cov hcov oM oξ hdimF x‖ ^ 2 -
          ‖curvaturePowerNegPos cov hcov oM oξ hdimF x‖ ^ 2)) •
        riemannianVolumeForm oM x := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  rw [eulerForm_eq_eulerDensity_smul_volumeForm cov hcov oM oξ hdimF x,
    pontryaginForm_eq_pontryaginDensity_smul_volumeForm cov hdimF k oM x,
    smul_smul, ← add_smul, choose_mul_eulerDensity_add_pontryaginDensity]

/-- **Second Generalized Thorpe Identity (top-form level)** in `Λ^{4k} T^*_x M`. -/
theorem choose_smul_eulerForm_sub_pontryaginForm (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M) :
    let _ := VectorBundle.finiteDimensional ℝ F ξ x
    (Nat.choose (2 * k) k : ℝ) • eulerForm cov hcov oξ hdimF x -
        pontryaginForm cov hdimF k x =
      ((2 / ((2 * Real.pi) ^ (2 * k) * (k.factorial : ℝ) ^ 2)) *
        (‖curvaturePowerNegNeg cov hcov oM oξ hdimF x‖ ^ 2 -
          ‖curvaturePowerPosNeg cov hcov oM oξ hdimF x‖ ^ 2)) •
        riemannianVolumeForm oM x := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  rw [eulerForm_eq_eulerDensity_smul_volumeForm cov hcov oM oξ hdimF x,
    pontryaginForm_eq_pontryaginDensity_smul_volumeForm cov hdimF k oM x,
    smul_smul, ← sub_smul, choose_mul_eulerDensity_sub_pontryaginDensity]

/-- **First Generalized Thorpe Inequality (`\eqref{GThorpe1}`, pointwise)**:
if `(R^k)⁻₊(x) = 0`, then `choose (2 * k) k * e(ξ)(x) + p_k(ξ)(x) ≥ 0`. -/
theorem generalized_thorpe_add_nonneg_at (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (hnp : curvaturePowerNegPos cov hcov oM oξ hdimF x = 0) :
    0 ≤ (Nat.choose (2 * k) k : ℝ) * eulerDensity cov hcov oM oξ hdimF x +
      pontryaginDensity cov hdimF k oM x := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  rw [choose_mul_eulerDensity_add_pontryaginDensity cov hcov oM oξ hdimF x, hnp, norm_zero,
    zero_pow two_ne_zero, sub_zero]
  positivity

/-- Form-level version of `\eqref{GThorpe1}` evaluated on a positively oriented frame `v`. -/
theorem generalized_thorpe_form_add_nonneg_at (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (hnp : curvaturePowerNegPos cov hcov oM oξ hdimF x = 0)
    (v : Basis (Fin (4 * k)) ℝ (TangentSpace I x)) (hv : v.orientation = oM.orientationAt x) :
    0 ≤ ((Nat.choose (2 * k) k : ℝ) • eulerForm cov hcov oξ hdimF x +
      pontryaginForm cov hdimF k x) v := by
  rw [eulerForm_eq_eulerDensity_smul_volumeForm cov hcov oM oξ hdimF x,
    pontryaginForm_eq_pontryaginDensity_smul_volumeForm cov hdimF k oM x, smul_smul, ← add_smul,
    topForm_smul_volumeForm_apply_nonneg_iff oM x v hv]
  exact generalized_thorpe_add_nonneg_at cov hcov oM oξ hdimF x hnp

/-- **Second Generalized Thorpe Inequality (`\eqref{GThorpe2}`, pointwise)**:
if `(R^k)⁺₋(x) = 0`, then `choose (2 * k) k * e(ξ)(x) - p_k(ξ)(x) ≥ 0`. -/
theorem generalized_thorpe_sub_nonneg_at (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (hpn : curvaturePowerPosNeg cov hcov oM oξ hdimF x = 0) :
    0 ≤ (Nat.choose (2 * k) k : ℝ) * eulerDensity cov hcov oM oξ hdimF x -
      pontryaginDensity cov hdimF k oM x := by
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  rw [choose_mul_eulerDensity_sub_pontryaginDensity cov hcov oM oξ hdimF x, hpn, norm_zero,
    zero_pow two_ne_zero, sub_zero]
  positivity

/-- Form-level version of `\eqref{GThorpe2}` evaluated on a positively oriented frame `v`. -/
theorem generalized_thorpe_form_sub_nonneg_at (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (hpn : curvaturePowerPosNeg cov hcov oM oξ hdimF x = 0)
    (v : Basis (Fin (4 * k)) ℝ (TangentSpace I x)) (hv : v.orientation = oM.orientationAt x) :
    0 ≤ ((Nat.choose (2 * k) k : ℝ) • eulerForm cov hcov oξ hdimF x -
      pontryaginForm cov hdimF k x) v := by
  rw [eulerForm_eq_eulerDensity_smul_volumeForm cov hcov oM oξ hdimF x,
    pontryaginForm_eq_pontryaginDensity_smul_volumeForm cov hdimF k oM x, smul_smul, ← sub_smul,
    topForm_smul_volumeForm_apply_nonneg_iff oM x v hv]
  exact generalized_thorpe_sub_nonneg_at cov hcov oM oξ hdimF x hpn

/-- **Combined Generalized Thorpe Inequality (`\eqref{Thorpe}`, pointwise)**:
if both `(R^k)⁻₊(x) = 0` and `(R^k)⁺₋(x) = 0`, then
`|p_k(ξ)(x)| ≤ choose (2 * k) k * e(ξ)(x)`. -/
theorem generalized_thorpe_abs_le_at (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (hnp : curvaturePowerNegPos cov hcov oM oξ hdimF x = 0)
    (hpn : curvaturePowerPosNeg cov hcov oM oξ hdimF x = 0) :
    |pontryaginDensity cov hdimF k oM x| ≤
      (Nat.choose (2 * k) k : ℝ) * eulerDensity cov hcov oM oξ hdimF x :=
  abs_le.mpr ⟨by linarith [generalized_thorpe_add_nonneg_at cov hcov oM oξ hdimF x hnp],
    by linarith [generalized_thorpe_sub_nonneg_at cov hcov oM oξ hdimF x hpn]⟩

/-- Star-self-duality version of `\eqref{Thorpe}` at a point `x`. -/
theorem generalized_thorpe_abs_le_at_of_hodgeStar_eq_self (hcov : cov.IsMetricCompatible) {k : ℕ}
    (oM : Manifold.Orientation I M (Fin (4 * k)))
    (oξ : VectorBundleOrientation F ξ (Fin (4 * k))) (hdimF : finrank ℝ F = 4 * k) (x : M)
    (hstar :
      let _ := oM.fact_finrank_tangentSpace x
      let _ := VectorBundle.finiteDimensional ℝ F ξ x
      let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
      BiForm.hodgeStar (oM.orientationAt x) (oξ x) (finrank_tangentSpace_four_mul oM x)
        (finrank_fiber_four_mul hdimF x) (curvaturePower cov hcov k x) =
      curvaturePower cov hcov k x) :
    |pontryaginDensity cov hdimF k oM x| ≤
      (Nat.choose (2 * k) k : ℝ) * eulerDensity cov hcov oM oξ hdimF x := by
  let _ := oM.fact_finrank_tangentSpace x
  let _ := VectorBundle.finiteDimensional ℝ F ξ x
  let _ : Fact (finrank ℝ (ξ x) = 4 * k) := ⟨(finrank_fiber_eq (F := F) x).trans hdimF⟩
  have hvan := (curvaturePower_hodgeStar_eq_self_iff cov hcov oM oξ hdimF x).mp hstar
  exact generalized_thorpe_abs_le_at cov hcov oM oξ hdimF x hvan.2 hvan.1

end PointwiseThorpe

/-! ### Klatt's Orthonormal Component Proof and Levi-Civita Specialization (`L214–233`) -/

section ComponentProof

section AlgebraicComponents

section TransposeHelper

private lemma inner_transpose_symm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {r : ℕ} (T₁ T₂ : DifferentialGeometry.DoubleForm ℝ V r r) :
    ⟪DifferentialGeometry.DoubleForm.transpose ℝ V r r T₁, T₂⟫ =
      ⟪T₁, DifferentialGeometry.DoubleForm.transpose ℝ V r r T₂⟫ := by
  induction T₁ using TensorProduct.inductionOn generalizing T₂ with
  | add _ _ h₁ h₂ => simp only [map_add, inner_add_left, h₁, h₂]
  | tmul x₁ y₁ =>
    induction T₂ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]
    | tmul x₂ y₂ =>
      simp only [DifferentialGeometry.DoubleForm.transpose_tmul, TensorProduct.inner_tmul,
        mul_comm]

private lemma inner_tmul_symm_of_isCurvatureStructure {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : ℕ}
    {T : DifferentialGeometry.DoubleForm ℝ V r r}
    (hT : T.IsCurvatureStructure) (u v : ⋀[ℝ]^r V) :
    ⟪T, u ⊗ₜ[ℝ] v⟫ = ⟪T, v ⊗ₜ[ℝ] u⟫ := by
  conv_lhs => rw [← DifferentialGeometry.DoubleForm.transpose_tmul (R := ℝ) v u,
    ← inner_transpose_symm, (DifferentialGeometry.DoubleForm.isCurvatureStructure_iff T).mp hT]

private lemma eq_zero_of_forall_inner_exteriorPower_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ}
    (b : OrthonormalBasis (Fin (4 * k)) ℝ V)
    {S : DifferentialGeometry.DoubleForm ℝ V (2 * k) (2 * k)}
    (hS : ∀ I J : Set.powersetCard (Fin (4 * k)) (2 * k),
      ⟪S, b.toBasis.exteriorPower (2 * k) I ⊗ₜ[ℝ] b.toBasis.exteriorPower (2 * k) J⟫ = 0) :
    S = 0 := by
  refine TensorProduct.ext_iff_inner_right.mpr fun x y ↦ ?_
  let B := b.toBasis.exteriorPower (2 * k)
  rw [← B.sum_repr x, ← B.sum_repr y, TensorProduct.sum_tmul, inner_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  rw [TensorProduct.tmul_sum, inner_sum]
  refine Finset.sum_eq_zero fun J _ ↦ ?_
  rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, real_inner_smul_right,
    real_inner_smul_right, hS I J, mul_zero, mul_zero]

end TransposeHelper

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {k : ℕ} [Fact (finrank ℝ V = 4 * k)] (o : _root_.Orientation ℝ V (Fin (4 * k)))

private lemma inner_selfDualPart_eq (hkk : 2 * k + 2 * k = finrank ℝ V)
    (x y : ⋀[ℝ]^(2 * k) V) :
    ⟪o.selfDualPart hkk x, y⟫ =
      (1 / 2 : ℝ) * (⟪x, y⟫ + ⟪x, o.hodgeStar hkk y⟫) := by
  have hsym : ⟪o.hodgeStar hkk x, y⟫ = ⟪x, o.hodgeStar hkk y⟫ :=
    o.isSymmetric_hodgeStar_of_even (even_two_mul k) hkk x y
  rw [Orientation.selfDualPart_apply, real_inner_smul_left, inner_add_left, hsym]
  ring

private lemma inner_antiSelfDualPart_eq (hkk : 2 * k + 2 * k = finrank ℝ V)
    (x y : ⋀[ℝ]^(2 * k) V) :
    ⟪o.antiSelfDualPart hkk x, y⟫ =
      (1 / 2 : ℝ) * (⟪x, y⟫ - ⟪x, o.hodgeStar hkk y⟫) := by
  have hsym : ⟪o.hodgeStar hkk x, y⟫ = ⟪x, o.hodgeStar hkk y⟫ :=
    o.isSymmetric_hodgeStar_of_even (even_two_mul k) hkk x y
  rw [Orientation.antiSelfDualPart_apply, real_inner_smul_left, inner_sub_left, hsym]
  ring

private lemma inner_posNegPart_tmul (hkk : 2 * k + 2 * k = finrank ℝ V)
    (T : DifferentialGeometry.DoubleForm ℝ V (2 * k) (2 * k))
    (u v : ⋀[ℝ]^(2 * k) V) :
    ⟪BiForm.posNegPart o o hkk hkk T, u ⊗ₜ[ℝ] v⟫ =
      (1 / 4 : ℝ) *
        (⟪T, u ⊗ₜ[ℝ] v⟫ - ⟪T, u ⊗ₜ[ℝ] o.hodgeStar hkk v⟫ +
          ⟪T, o.hodgeStar hkk u ⊗ₜ[ℝ] v⟫ -
          ⟪T, o.hodgeStar hkk u ⊗ₜ[ℝ] o.hodgeStar hkk v⟫) := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [BiForm.posNegPart_tmul, TensorProduct.inner_tmul, inner_selfDualPart_eq,
      inner_antiSelfDualPart_eq]
    ring
  | add _ _ h₁ h₂ =>
    simp only [map_add, inner_add_left]
    linarith

private lemma inner_negPosPart_tmul (hkk : 2 * k + 2 * k = finrank ℝ V)
    (T : DifferentialGeometry.DoubleForm ℝ V (2 * k) (2 * k))
    (u v : ⋀[ℝ]^(2 * k) V) :
    ⟪BiForm.negPosPart o o hkk hkk T, u ⊗ₜ[ℝ] v⟫ =
      (1 / 4 : ℝ) *
        (⟪T, u ⊗ₜ[ℝ] v⟫ + ⟪T, u ⊗ₜ[ℝ] o.hodgeStar hkk v⟫ -
          ⟪T, o.hodgeStar hkk u ⊗ₜ[ℝ] v⟫ -
          ⟪T, o.hodgeStar hkk u ⊗ₜ[ℝ] o.hodgeStar hkk v⟫) := by
  induction T using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [BiForm.negPosPart_tmul, TensorProduct.inner_tmul, inner_selfDualPart_eq,
      inner_antiSelfDualPart_eq]
    ring
  | add _ _ h₁ h₂ =>
    simp only [map_add, inner_add_left]
    linarith

/-- Component formula for `T⁺₋` in an oriented orthonormal `2k`-multi-vector basis (`main.tex:222`):
`(T⁺₋)^{IJ} = (1 / 4) (T^{IJ} - T^{IJ'} + T^{I'J} - T^{I'J'})`. -/
theorem posNegPart_component_eq (hkk : 2 * k + 2 * k = finrank ℝ V)
    (b : OrthonormalBasis (Fin (4 * k)) ℝ V) (hb : b.toBasis.orientation = o)
    (T : DifferentialGeometry.DoubleForm ℝ V (2 * k) (2 * k))
    (I J : Set.powersetCard (Fin (4 * k)) (2 * k)) :
    let e : Set.powersetCard (Fin (4 * k)) (2 * k) → ⋀[ℝ]^(2 * k) V :=
      fun S ↦ b.toBasis.exteriorPower (2 * k) S
    let compl : Set.powersetCard (Fin (4 * k)) (2 * k) → Set.powersetCard (Fin (4 * k)) (2 * k) :=
      Set.powersetCard.compl (by rw [Fintype.card_fin]; omega :
        2 * k + 2 * k = Fintype.card (Fin (4 * k)))
    ⟪BiForm.posNegPart o o hkk hkk T, e I ⊗ₜ[ℝ] e J⟫ =
      (1 / 4 : ℝ) *
        (⟪T, e I ⊗ₜ[ℝ] e J⟫ -
          (Set.powersetCard.sign J : ℝ) * ⟪T, e I ⊗ₜ[ℝ] e (compl J)⟫ +
          (Set.powersetCard.sign I : ℝ) * ⟪T, e (compl I) ⊗ₜ[ℝ] e J⟫ -
          (Set.powersetCard.sign I : ℝ) * (Set.powersetCard.sign J : ℝ) *
            ⟪T, e (compl I) ⊗ₜ[ℝ] e (compl J)⟫) := by
  dsimp only
  rw [inner_posNegPart_tmul, o.hodgeStar_basis b hb hkk I, o.hodgeStar_basis b hb hkk J]
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, real_inner_smul_right]
  ring

/-- Component formula for `T⁻₊` in an oriented orthonormal `2k`-multi-vector basis (`main.tex:229`):
`(T⁻₊)^{IJ} = (1 / 4) (T^{IJ} + T^{IJ'} - T^{I'J} - T^{I'J'})`. -/
theorem negPosPart_component_eq (hkk : 2 * k + 2 * k = finrank ℝ V)
    (b : OrthonormalBasis (Fin (4 * k)) ℝ V) (hb : b.toBasis.orientation = o)
    (T : DifferentialGeometry.DoubleForm ℝ V (2 * k) (2 * k))
    (I J : Set.powersetCard (Fin (4 * k)) (2 * k)) :
    let e : Set.powersetCard (Fin (4 * k)) (2 * k) → ⋀[ℝ]^(2 * k) V :=
      fun S ↦ b.toBasis.exteriorPower (2 * k) S
    let compl : Set.powersetCard (Fin (4 * k)) (2 * k) → Set.powersetCard (Fin (4 * k)) (2 * k) :=
      Set.powersetCard.compl (by rw [Fintype.card_fin]; omega :
        2 * k + 2 * k = Fintype.card (Fin (4 * k)))
    ⟪BiForm.negPosPart o o hkk hkk T, e I ⊗ₜ[ℝ] e J⟫ =
      (1 / 4 : ℝ) *
        (⟪T, e I ⊗ₜ[ℝ] e J⟫ +
          (Set.powersetCard.sign J : ℝ) * ⟪T, e I ⊗ₜ[ℝ] e (compl J)⟫ -
          (Set.powersetCard.sign I : ℝ) * ⟪T, e (compl I) ⊗ₜ[ℝ] e J⟫ -
          (Set.powersetCard.sign I : ℝ) * (Set.powersetCard.sign J : ℝ) *
            ⟪T, e (compl I) ⊗ₜ[ℝ] e (compl J)⟫) := by
  dsimp only
  rw [inner_negPosPart_tmul, o.hodgeStar_basis b hb hkk I, o.hodgeStar_basis b hb hkk J]
  simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℝ, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, real_inner_smul_right]
  ring

/-- Klatt's key symmetry (`main.tex:231`): for `T ∈ C^{2k} V`, `(T⁺₋)^{IJ} = (T⁻₊)^{JI}`. -/
theorem posNegPart_component_eq_negPosPart_swap_of_isCurvatureStructure
    (hkk : 2 * k + 2 * k = finrank ℝ V) (b : OrthonormalBasis (Fin (4 * k)) ℝ V)
    (_hb : b.toBasis.orientation = o) {T : DifferentialGeometry.DoubleForm ℝ V (2 * k) (2 * k)}
    (hT : T.IsCurvatureStructure) (I J : Set.powersetCard (Fin (4 * k)) (2 * k)) :
    ⟪BiForm.posNegPart o o hkk hkk T,
        b.toBasis.exteriorPower (2 * k) I ⊗ₜ[ℝ] b.toBasis.exteriorPower (2 * k) J⟫ =
      ⟪BiForm.negPosPart o o hkk hkk T,
        b.toBasis.exteriorPower (2 * k) J ⊗ₜ[ℝ] b.toBasis.exteriorPower (2 * k) I⟫ := by
  let e : Set.powersetCard (Fin (4 * k)) (2 * k) → ⋀[ℝ]^(2 * k) V :=
    fun S ↦ b.toBasis.exteriorPower (2 * k) S
  rw [inner_posNegPart_tmul, inner_negPosPart_tmul,
    inner_tmul_symm_of_isCurvatureStructure hT (e I) (e J),
    inner_tmul_symm_of_isCurvatureStructure hT (e I) (o.hodgeStar hkk (e J)),
    inner_tmul_symm_of_isCurvatureStructure hT (o.hodgeStar hkk (e I)) (e J),
    inner_tmul_symm_of_isCurvatureStructure hT (o.hodgeStar hkk (e I)) (o.hodgeStar hkk (e J))]
  ring

/-- Explicit deduction from Klatt's component formula: for `T ∈ C^{2k} V`,
`T⁺₋ = 0 ↔ T⁻₊ = 0`. -/
theorem posNegPart_eq_zero_iff_negPosPart_eq_zero_via_components
    (hkk : 2 * k + 2 * k = finrank ℝ V) (b : OrthonormalBasis (Fin (4 * k)) ℝ V)
    (hb : b.toBasis.orientation = o) {T : DifferentialGeometry.DoubleForm ℝ V (2 * k) (2 * k)}
    (hT : T.IsCurvatureStructure) :
    BiForm.posNegPart o o hkk hkk T = 0 ↔ BiForm.negPosPart o o hkk hkk T = 0 := by
  constructor
  · intro h
    refine eq_zero_of_forall_inner_exteriorPower_eq_zero b fun J I ↦ ?_
    rw [← posNegPart_component_eq_negPosPart_swap_of_isCurvatureStructure o hkk b hb hT I J, h,
      inner_zero_left]
  · intro h
    refine eq_zero_of_forall_inner_exteriorPower_eq_zero b fun I J ↦ ?_
    rw [posNegPart_component_eq_negPosPart_swap_of_isCurvatureStructure o hkk b hb hT I J, h,
      inner_zero_left]

end AlgebraicComponents

section LeviCivitaSpecialization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]

/-- For the Levi-Civita connection on `TM` (`main.tex:205`), `(R^k)⁺₋(x) = 0 ↔ (R^k)⁻₊(x) = 0`. -/
theorem curvaturePower_posNeg_eq_zero_iff_negPos {k : ℕ}
    (hdim : finrank ℝ E = 4 * k) (oM : Manifold.Orientation I M (Fin (4 * k))) (x : M) :
    curvaturePowerPosNeg (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
        oM.toVectorBundleOrientation hdim x = 0 ↔
      curvaturePowerNegPos (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
        (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
        oM.toVectorBundleOrientation hdim x = 0 := by
  let _ := oM.fact_finrank_tangentSpace x
  rw [curvaturePowerPosNeg_def, curvaturePowerNegPos_def]
  open DifferentialGeometry.DoubleForm in
  simpa only [Manifold.Orientation.toVectorBundleOrientation_apply] using
    posNegPart_eq_zero_iff_negPosPart_eq_zero_of_isCurvatureStructure
      (oM.orientationAt x) (finrank_tangentSpace_four_mul oM x)
      (curvaturePower_isCurvatureStructure k x)

/-- Pointwise original Thorpe inequality for the Levi-Civita connection assuming only
`(R^k)⁻₊(x) = 0`. -/
theorem thorpe_pointwise_tangent_of_negPos_eq_zero {k : ℕ}
    (hdim : finrank ℝ E = 4 * k) (oM : Manifold.Orientation I M (Fin (4 * k))) (x : M)
    (hnp : curvaturePowerNegPos (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
      oM.toVectorBundleOrientation hdim x = 0) :
    |pontryaginDensity (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
        hdim k oM x| ≤
      (Nat.choose (2 * k) k : ℝ) *
        eulerDensity (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
          oM.toVectorBundleOrientation hdim x :=
  generalized_thorpe_abs_le_at (ξ := (TangentSpace I : M → Type _))
    (CovariantDerivative.leviCivitaConnection I M)
    (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
    oM.toVectorBundleOrientation hdim x hnp
    ((curvaturePower_posNeg_eq_zero_iff_negPos hdim oM x).mpr hnp)

/-- Pointwise original Thorpe inequality for the Levi-Civita connection assuming only
`(R^k)⁺₋(x) = 0`. -/
theorem thorpe_pointwise_tangent_of_posNeg_eq_zero {k : ℕ}
    (hdim : finrank ℝ E = 4 * k) (oM : Manifold.Orientation I M (Fin (4 * k))) (x : M)
    (hpn : curvaturePowerPosNeg (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
      oM.toVectorBundleOrientation hdim x = 0) :
    |pontryaginDensity (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
        hdim k oM x| ≤
      (Nat.choose (2 * k) k : ℝ) *
        eulerDensity (ξ := TangentSpace I) (CovariantDerivative.leviCivitaConnection I M)
          (CovariantDerivative.isMetricCompatible_leviCivitaConnection I) oM
          oM.toVectorBundleOrientation hdim x :=
  thorpe_pointwise_tangent_of_negPos_eq_zero hdim oM x
    ((curvaturePower_posNeg_eq_zero_iff_negPos hdim oM x).mp hpn)

end LeviCivitaSpecialization

end ComponentProof

end Papers.arxiv_2106_13848
