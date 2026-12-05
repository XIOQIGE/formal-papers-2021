module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Boscaggin, Walter Dambrosio, Duccio
   Papini, "Unbounded solutions to a system of coupled asymmetric oscillators at resonance",
   arXiv:2103.06699 (v1), https://arxiv.org/abs/2103.06699, DOI:
   https://doi.org/10.1007/s10884-022-10200-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Planar Jacobians, `𝒟±`-Matrices, and Spectral Contraction Estimates

This module formalizes in Lean under standard Lean axioms Subsection 3.1 of A. Boscaggin,
W. Dambrosio, and D. Papini, *Unbounded solutions to a system of coupled asymmetric oscillators
at resonance* (`arXiv:2103.06699v1`), together with the `2 × 2` planar Jacobian interface used in
Sections 3 and 4.

## Main declarations

- **Planar Jacobian (`ODE`)**:
  - `planarJacobian`: the `2 × 2` Jacobian matrix of a planar map
    `L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` in the standard orthonormal basis.
  - `planarJacobian_apply_eq_deriv`, `toEuclideanCLM_planarJacobian`,
    `hasFDerivAt_planarJacobian`, `continuous_planarJacobian`,
    `planarJacobian_comp_neg`: directional-derivative, `ContinuousLinearMap`, Fréchet
    derivative, continuity, and reflection identities.
- **`𝒟±`-matrices, perturbations, and cones (`Matrix`)**:
  - `IsDPlus`, `IsDMinus`: `𝒟⁺`- and `𝒟⁻`-matrices (`\label{def-dpiumeno}`),
    with negation duality (`isDPlus_neg_iff`, `isDMinus_neg_iff`), diagonal
    characterizations (`isDPlus_diagonal_iff`, `isDMinus_diagonal_iff`), openness
    (`isOpen_setOf_isDPlus`, `isOpen_setOf_isDMinus`), and concrete positive and
    negative benchmarks.
  - `dPerturb`: the two-parameter perturbation matrix `B_ε = I + diag(ε₀, ε₁) A`
    (`\label{eq-matriceb}`) and its Euclidean operator action
    `toEuclideanCLM_dPerturb_apply`.
  - `dCone`: the truncated positive sector `C_{ε₀, η}` (`\label{eq-defcono}`), with
    negation invariance (`dCone_neg`), monotonicity (`dCone_mono`), and
    nonemptiness (`dCone_nonempty`).
- **Spectral `2`-norm contraction and `𝒟⁻` formalization notes (`Matrix`)**:
  - `exists_l2_opNorm_dPerturb_le_of_isDPlus`: the Euclidean `2`-operator norm contraction
    bound `‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` on `dCone A ε₀ η` for `𝒟⁺`-matrices
    (`\label{lem-matrici}`).
  - `exists_l2_opNorm_dPerturb_neg_le_of_isDMinus`: the corresponding contraction bound
    `‖dPerturb (-A) ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` on `dCone A ε₀ η` for `𝒟⁻`-matrices (representing
    the backward-time perturbation `I - diag(ε₀, ε₁) A`).
  - `one_lt_l2_opNorm_dPerturb_of_pos`,
    `not_exists_l2_opNorm_dPerturb_le_of_isDMinus`, `isDMinus_one`,
    `not_exists_l2_opNorm_dPerturb_one_le`: witnesses showing that the unnegated formula
    `I + diag(ε₀, ε₁) A` satisfies `1 < ‖dPerturb A ε‖` on the positive quadrant whenever
    `0 < A 0 0`.

## Source correspondence

- Definition 3.1 (`\label{def-dpiumeno}`, equations `\label{eq-dipiu}` and `\label{eq-dimeno}`):
  `IsDPlus`, `IsDMinus`, `isDPlus_diagonal_iff`,
  `isDMinus_diagonal_iff`.
- Equation (3.1) (`\label{eq-matriceb}`): `dPerturb`.
- Equation (3.2) (`\label{eq-defcono}`): `dCone`.
- Lemma 3.2 (`\label{lem-matrici}`, equation `\label{eq-spettro}`):
  `exists_l2_opNorm_dPerturb_le_of_isDPlus` and
  `exists_l2_opNorm_dPerturb_neg_le_of_isDMinus`.

## Formalization notes

- **Statement discrepancy in Lemma 3.2 (`\label{lem-matrici}`) of `arXiv:2103.06699v1` for
  `𝒟⁻`-matrices**: Equation (3.1) (`\label{eq-matriceb}`) defines a single perturbation family
  `B_ε = I + diag(ε₁, ε₂) A` with `(1, 1)`-entry `1 + ε₁ a₁₁`, and Lemma 3.2 states that for
  every `𝒟±`-matrix `A` there exist `a₀, ε₀, η > 0` such that `‖B_ε‖₂ ≤ 1 - (a₀ / 2) ‖ε‖` for
  all `ε ∈ C_{ε₀, η}`. When `A` is a `𝒟⁻`-matrix, `a₁₁ > 0` and `a₂₂ > 0`, so `C_{ε₀, η}` is
  nonempty for every `ε₀, η > 0` (`IsDMinus.dCone_nonempty`), while for every `ε` with
  `ε₁ > 0` evaluating `B_ε` on the first standard basis vector gives `‖B_ε‖₂ ≥ 1 + ε₁ a₁₁ > 1`
  (`one_lt_l2_opNorm_dPerturb_of_pos`). Consequently, no `𝒟⁻`-matrix satisfies the
  contraction estimate for the unnegated matrix `B_ε = I + diag(ε₁, ε₂) A`
  (`not_exists_l2_opNorm_dPerturb_le_of_isDMinus`, illustrated on the identity matrix by
  `isDMinus_one` and `not_exists_l2_opNorm_dPerturb_one_le`). In backward-time
  applications (`t ↦ -t` or inverse Poincaré iterates, cf. Remarks 3.5 and 4.2), the resonance
  drift reverses sign (`A ↦ -A`), replacing `B_ε` by `dPerturb (-A) ε = I - diag(ε₁, ε₂) A`;
  for that negated perturbation, the contraction estimate holds on `dCone A ε₀ η` for every
  `𝒟⁻`-matrix `A` (`exists_l2_opNorm_dPerturb_neg_le_of_isDMinus`).
-/

public section

namespace Papers.arxiv_2103_06699

/-- The `2 × 2` Jacobian matrix of a planar map
`L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` at `ω`, whose `(i, j)`-entry is the
`i`-th coordinate of `fderiv ℝ L ω` evaluated at `EuclideanSpace.single j 1`. -/
noncomputable def planarJacobian
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ L ω (EuclideanSpace.single j 1)) i

/-- Explicit `Matrix.of` formula for `planarJacobian`. -/
theorem planarJacobian_def
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    planarJacobian L ω = Matrix.of fun i j ↦ (fderiv ℝ L ω (EuclideanSpace.single j 1)) i := by
  rfl

@[simp, grind =]
theorem planarJacobian_apply
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    planarJacobian L ω i j = (fderiv ℝ L ω (EuclideanSpace.single j 1)) i := by
  rfl

/-- At a point of differentiability, the `(i, j)`-entry of `planarJacobian L ω` agrees with the
directional derivative `deriv (fun s : ℝ ↦ L (ω + s • EuclideanSpace.single j 1) i) 0`. -/
theorem planarJacobian_apply_eq_deriv
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)} (hL : DifferentiableAt ℝ L ω) (i j : Fin 2) :
    planarJacobian L ω i j =
      deriv (fun s : ℝ ↦ L (ω + s • EuclideanSpace.single j 1) i) 0 := by
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single j 1
  have hcurve : HasDerivAt (fun s : ℝ ↦ ω + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add ω
  have hL0 : HasFDerivAt L (fderiv ℝ L ω) (ω + (0 : ℝ) • e) := by
    simpa using hL.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ L (ω + s • e)) (fderiv ℝ L ω e) 0 :=
    hL0.comp_hasDerivAt 0 hcurve
  let proj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i
  have hproj : HasDerivAt (fun s : ℝ ↦ L (ω + s • e) i) ((fderiv ℝ L ω e) i) 0 :=
    proj.hasFDerivAt.comp_hasDerivAt 0 hcomp
  exact hproj.deriv.symm

/-- The continuous linear endomorphism on `EuclideanSpace ℝ (Fin 2)` associated with
`planarJacobian L ω` coincides with `fderiv ℝ L ω`. -/
@[simp]
theorem toEuclideanCLM_planarJacobian
    (L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (ω : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (planarJacobian L ω) = fderiv ℝ L ω := by
  ext v i
  have hv : v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  conv_rhs => rw [hv]
  simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hclm :
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarJacobian L ω) v) i =
        planarJacobian L ω i 0 * v 0 + planarJacobian L ω i 1 * v 1 := by
    change (Matrix.mulVec (planarJacobian L ω) v.ofLp) i = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hclm, planarJacobian_apply, planarJacobian_apply]
  ring

/-- If `L` is differentiable at `ω`, then `Matrix.toEuclideanCLM (planarJacobian L ω)` is the
Fréchet derivative of `L` at `ω`. -/
theorem hasFDerivAt_planarJacobian
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)} (hL : DifferentiableAt ℝ L ω) :
    HasFDerivAt L (Matrix.toEuclideanCLM (𝕜 := ℝ) (planarJacobian L ω)) ω := by
  simpa only [toEuclideanCLM_planarJacobian] using hL.hasFDerivAt

/-- If `L` is `C¹` on `EuclideanSpace ℝ (Fin 2)`, then `planarJacobian L` is continuous. -/
theorem continuous_planarJacobian
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hL : ContDiff ℝ 1 L) :
    Continuous (planarJacobian L) := by
  have hfderiv : Continuous (fderiv ℝ L) := hL.continuous_fderiv one_ne_zero
  refine continuous_matrix fun i j ↦ ?_
  have heval : Continuous fun ω ↦ fderiv ℝ L ω (EuclideanSpace.single j 1) :=
    hfderiv.clm_apply continuous_const
  exact (PiLp.continuous_apply 2 _ i).comp heval

/-- Chain rule for `planarJacobian` under reflection `θ ↦ -θ`. -/
theorem planarJacobian_comp_neg
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {ω : EuclideanSpace ℝ (Fin 2)} (hL : DifferentiableAt ℝ L (-ω)) :
    planarJacobian (fun θ ↦ L (-θ)) ω = -planarJacobian L (-ω) := by
  have hneg : HasFDerivAt (fun θ : EuclideanSpace ℝ (Fin 2) ↦ -θ)
      (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ω :=
    (hasFDerivAt_id ω).neg
  have hcomp : HasFDerivAt (fun θ ↦ L (-θ))
      ((fderiv ℝ L (-ω)).comp (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) ω :=
    hL.hasFDerivAt.comp ω hneg
  have hfderiv := hcomp.fderiv
  ext i j
  simp [planarJacobian_apply, hfderiv]

section DMatrixSection
open Matrix

/-! ### `𝒟±`-matrices -/

/-- A `2 × 2` real matrix `A` is a `𝒟⁺`-matrix if `A 0 0 < 0`, `A 1 1 < 0`, and
`|A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1`. -/
def IsDPlus (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  A 0 0 < 0 ∧ A 1 1 < 0 ∧ |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1

/-- A `2 × 2` real matrix `A` is a `𝒟⁻`-matrix if `0 < A 0 0`, `0 < A 1 1`, and
`|A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1`. -/
def IsDMinus (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  0 < A 0 0 ∧ 0 < A 1 1 ∧ |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1

/-- Definitional expansion of `IsDPlus`. -/
theorem isDPlus_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDPlus A = (A 0 0 < 0 ∧ A 1 1 < 0 ∧ |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1) := by
  rfl

/-- Definitional expansion of `IsDMinus`. -/
theorem isDMinus_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsDMinus A = (0 < A 0 0 ∧ 0 < A 1 1 ∧ |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1) := by
  rfl

@[simp, grind =]
theorem isDPlus_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsDPlus A ↔ A 0 0 < 0 ∧ A 1 1 < 0 ∧ |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1 := by
  rfl

@[simp, grind =]
theorem isDMinus_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsDMinus A ↔ 0 < A 0 0 ∧ 0 < A 1 1 ∧ |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1 := by
  rfl

/-- First diagonal sign bound for a `𝒟⁺`-matrix. -/
theorem IsDPlus.apply_zero_zero_neg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDPlus A) :
    A 0 0 < 0 := hA.1

/-- Second diagonal sign bound for a `𝒟⁺`-matrix. -/
theorem IsDPlus.apply_one_one_neg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDPlus A) :
    A 1 1 < 0 := hA.2.1

/-- Off-diagonal coupling bound for a `𝒟⁺`-matrix. -/
theorem IsDPlus.abs_lt {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDPlus A) :
    |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1 := hA.2.2

/-- The ratio of diagonal entries of a `𝒟⁺`-matrix is strictly positive. -/
theorem IsDPlus.div_diag_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDPlus A) :
    0 < A 0 0 / A 1 1 := div_pos_of_neg_of_neg hA.1 hA.2.1

/-- First diagonal sign bound for a `𝒟⁻`-matrix. -/
theorem IsDMinus.apply_zero_zero_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDMinus A) :
    0 < A 0 0 := hA.1

/-- Second diagonal sign bound for a `𝒟⁻`-matrix. -/
theorem IsDMinus.apply_one_one_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDMinus A) :
    0 < A 1 1 := hA.2.1

/-- Off-diagonal coupling bound for a `𝒟⁻`-matrix. -/
theorem IsDMinus.abs_lt {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDMinus A) :
    |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1 := hA.2.2

/-- The ratio of diagonal entries of a `𝒟⁻`-matrix is strictly positive. -/
theorem IsDMinus.div_diag_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDMinus A) :
    0 < A 0 0 / A 1 1 := div_pos hA.1 hA.2.1

/-- No `2 × 2` matrix is simultaneously `𝒟⁺` and `𝒟⁻`. -/
theorem IsDPlus.not_isDMinus {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDPlus A) :
    ¬ IsDMinus A := fun hM ↦ (lt_asymm hA.1 hM.1).elim

/-- No `2 × 2` matrix is simultaneously `𝒟⁻` and `𝒟⁺`. -/
theorem IsDMinus.not_isDPlus {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDMinus A) :
    ¬ IsDPlus A := fun hP ↦ hP.not_isDMinus hA

/-- The negation `-A` is a `𝒟⁺`-matrix if and only if `A` is a `𝒟⁻`-matrix. -/
@[grind =]
theorem isDPlus_neg_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsDPlus (-A) ↔ IsDMinus A := by
  simp only [isDPlus_iff, isDMinus_iff, Matrix.neg_apply, Left.neg_neg_iff]
  rw [show (-A 0 1) * (-A 1 1) + (-A 0 0) * (-A 1 0) = A 0 1 * A 1 1 + A 0 0 * A 1 0 by ring,
    show 2 * (-A 0 0) * (-A 1 1) = 2 * A 0 0 * A 1 1 by ring]

/-- The negation `-A` is a `𝒟⁻`-matrix if and only if `A` is a `𝒟⁺`-matrix. -/
@[grind =]
theorem isDMinus_neg_iff {A : Matrix (Fin 2) (Fin 2) ℝ} :
    IsDMinus (-A) ↔ IsDPlus A := by
  rw [← isDPlus_neg_iff, neg_neg]

/-- Negating a `𝒟⁺`-matrix yields a `𝒟⁻`-matrix. -/
theorem IsDPlus.neg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDPlus A) :
    IsDMinus (-A) := isDMinus_neg_iff.mpr hA

/-- Negating a `𝒟⁻`-matrix yields a `𝒟⁺`-matrix. -/
theorem IsDMinus.neg {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDMinus A) :
    IsDPlus (-A) := isDPlus_neg_iff.mpr hA

/-- A diagonal `2 × 2` real matrix is a `𝒟⁺`-matrix if and only if both diagonal entries are
strictly negative. -/
@[grind =]
theorem isDPlus_diagonal_iff {d : Fin 2 → ℝ} :
    IsDPlus (diagonal d) ↔ d 0 < 0 ∧ d 1 < 0 := by
  simp only [isDPlus_iff, diagonal_apply_eq]
  have h01 : diagonal d 0 1 = 0 := diagonal_apply_ne _ (by decide)
  have h10 : diagonal d 1 0 = 0 := diagonal_apply_ne _ (by decide)
  rw [h01, h10]
  simp only [zero_mul, mul_zero, add_zero, abs_zero]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h0, h1⟩ ↦
    ⟨h0, h1, by nlinarith [mul_pos_of_neg_of_neg h0 h1]⟩⟩

/-- A diagonal `2 × 2` real matrix is a `𝒟⁻`-matrix if and only if both diagonal entries are
strictly positive. -/
@[grind =]
theorem isDMinus_diagonal_iff {d : Fin 2 → ℝ} :
    IsDMinus (diagonal d) ↔ 0 < d 0 ∧ 0 < d 1 := by
  simp only [isDMinus_iff, diagonal_apply_eq]
  have h01 : diagonal d 0 1 = 0 := diagonal_apply_ne _ (by decide)
  have h10 : diagonal d 1 0 = 0 := diagonal_apply_ne _ (by decide)
  rw [h01, h10]
  simp only [zero_mul, mul_zero, add_zero, abs_zero]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, h1, by positivity⟩⟩

/-- The set of `𝒟⁺`-matrices is open in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isOpen_setOf_isDPlus : IsOpen {A : Matrix (Fin 2) (Fin 2) ℝ | IsDPlus A} := by
  have hEq : {A : Matrix (Fin 2) (Fin 2) ℝ | IsDPlus A} =
      {A | A 0 0 < 0} ∩ ({A | A 1 1 < 0} ∩
        {A | |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1}) := by
    ext A; rfl
  rw [hEq]
  have h00 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 0 := continuous_apply_apply 0 0
  have h01 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1 := continuous_apply_apply 0 1
  have h10 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 0 := continuous_apply_apply 1 0
  have h11 : Continuous fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 1 1 := continuous_apply_apply 1 1
  exact (isOpen_lt h00 continuous_const).inter <|
    (isOpen_lt h11 continuous_const).inter <|
    isOpen_lt ((h01.mul h11).add (h00.mul h10)).abs ((continuous_const.mul h00).mul h11)

/-- The set of `𝒟⁻`-matrices is open in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isOpen_setOf_isDMinus : IsOpen {A : Matrix (Fin 2) (Fin 2) ℝ | IsDMinus A} := by
  have hEq : {A : Matrix (Fin 2) (Fin 2) ℝ | IsDMinus A} =
      (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ -A) ⁻¹' {A | IsDPlus A} := by
    ext A
    exact isDPlus_neg_iff.symm
  rw [hEq]
  exact isOpen_setOf_isDPlus.preimage continuous_neg

/-- The `2 × 2` identity matrix is a `𝒟⁻`-matrix. -/
theorem isDMinus_one : IsDMinus (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [← diagonal_one, isDMinus_diagonal_iff]
  norm_num

/-- The negated `2 × 2` identity matrix `-1` is a `𝒟⁺`-matrix. -/
theorem isDPlus_neg_one : IsDPlus (-1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  isDPlus_neg_iff.mpr isDMinus_one

/-- The `2 × 2` identity matrix is not a `𝒟⁺`-matrix. -/
theorem not_isDPlus_one : ¬ IsDPlus (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  isDMinus_one.not_isDPlus

/-- The negated `2 × 2` identity matrix `-1` is not a `𝒟⁻`-matrix. -/
theorem not_isDMinus_neg_one : ¬ IsDMinus (-1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  isDPlus_neg_one.not_isDMinus

/-- The zero `2 × 2` matrix is not a `𝒟⁺`-matrix. -/
theorem not_isDPlus_zero : ¬ IsDPlus (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp

/-- The zero `2 × 2` matrix is not a `𝒟⁻`-matrix. -/
theorem not_isDMinus_zero : ¬ IsDMinus (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
  simp

/-- Non-diagonal benchmark: the coupled matrix `(-2, 1; 1, -2)` is a `𝒟⁺`-matrix. -/
theorem isDPlus_coupled_benchmark :
    IsDPlus (Matrix.of fun i j : Fin 2 ↦ if i = j then (-2 : ℝ) else 1) := by
  simp only [isDPlus_iff, of_apply]
  norm_num

/-- Sharpness benchmark: negative diagonal entries (`-1, -1`) do not suffice for `IsDPlus`
when off-diagonal coupling (`2, 2`) violates `|A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1`.
-/
theorem not_isDPlus_strong_coupling_benchmark :
    ¬ IsDPlus (Matrix.of fun i j : Fin 2 ↦ if i = j then (-1 : ℝ) else 2) := by
  simp only [isDPlus_iff, of_apply]
  norm_num

/-! ### Perturbation matrix `B_ε` and truncated positive cone `C_{ε₀, η}` -/

/-- The two-parameter perturbation matrix `B_ε = I + diag(ε₀, ε₁) A` associated with a
`2 × 2` real matrix `A` and step vector `ε : EuclideanSpace ℝ (Fin 2)`. -/
def dPerturb (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ (if i = j then 1 else 0) + ε i * A i j

/-- Explicit `Matrix.of` formula for `dPerturb`. -/
theorem dPerturb_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb A ε = Matrix.of fun i j ↦ (if i = j then 1 else 0) + ε i * A i j := by
  rfl

/-- Entrywise formula for `dPerturb`. -/
theorem dPerturb_apply (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    dPerturb A ε i j = (if i = j then 1 else 0) + ε i * A i j := by
  rfl

@[simp, grind =]
theorem dPerturb_zero_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb A ε 0 0 = 1 + ε 0 * A 0 0 := by
  rfl

@[simp, grind =]
theorem dPerturb_zero_one (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb A ε 0 1 = ε 0 * A 0 1 := by
  simp [dPerturb_apply]

@[simp, grind =]
theorem dPerturb_one_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb A ε 1 0 = ε 1 * A 1 0 := by
  simp [dPerturb_apply]

@[simp, grind =]
theorem dPerturb_one_one (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb A ε 1 1 = 1 + ε 1 * A 1 1 := by
  rfl

@[simp]
theorem dPerturb_zero (A : Matrix (Fin 2) (Fin 2) ℝ) :
    dPerturb A 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Matrix-algebraic factorization `dPerturb A ε = 1 + diagonal (fun i ↦ ε i) * A`. -/
theorem dPerturb_eq_one_add_diagonal_mul (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb A ε = 1 + diagonal (fun i ↦ ε i) * A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise formula for the negated-matrix perturbation `dPerturb (-A) ε = I - diag(ε₀, ε₁) A`. -/
theorem dPerturb_neg_eq (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb (-A) ε = Matrix.of fun i j ↦ (if i = j then 1 else 0) - ε i * A i j := by
  ext i j
  simp [dPerturb_apply, sub_eq_add_neg]

/-- Negating `A` in `dPerturb` coincides with negating the step vector `ε`. -/
theorem dPerturb_neg_left (A : Matrix (Fin 2) (Fin 2) ℝ) (ε : EuclideanSpace ℝ (Fin 2)) :
    dPerturb (-A) ε = dPerturb A (-ε) := by
  ext i j
  simp [dPerturb_apply]

/-- Coordinatewise action of `Matrix.toEuclideanCLM (dPerturb A ε)` on a planar vector `v`. -/
theorem toEuclideanCLM_dPerturb_apply (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ε v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) v) i = v i + ε i * (A i 0 * v 0 + A i 1 * v 1) := by
  change (dPerturb A ε *ᵥ v.ofLp) i = v i + ε i * (A i 0 * v 0 + A i 1 * v 1)
  fin_cases i <;>
    · simp only [Fin.zero_eta, Fin.mk_one, mulVec, dotProduct, Fin.sum_univ_two,
        dPerturb_zero_zero, dPerturb_zero_one, dPerturb_one_zero, dPerturb_one_one]
      ring

/-- Coordinatewise decomposition `(toEuclideanCLM (dPerturb A ε) v) i = v i + ε i * (A v)_i`. -/
theorem toEuclideanCLM_dPerturb_apply_eq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ε v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) v) i =
      v i + ε i * (toEuclideanCLM (𝕜 := ℝ) A v) i := by
  rw [toEuclideanCLM_dPerturb_apply]
  congr 2
  change _ = (A *ᵥ v.ofLp) i
  simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- The truncated positive sector `C_{ε₀, η}` of step vectors `ε = (ε₀, ε₁)` in `(0, +∞)²`
whose slope `ε₁ / ε₀` lies within `η` of `A 0 0 / A 1 1` and whose Euclidean norm satisfies
`‖ε‖ ≤ ε₀`. -/
def dCone (A : Matrix (Fin 2) (Fin 2) ℝ) (ε₀ η : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ε | 0 < ε 0 ∧ 0 < ε 1 ∧ A 0 0 / A 1 1 - η ≤ ε 1 / ε 0 ∧
    ε 1 / ε 0 ≤ A 0 0 / A 1 1 + η ∧ ‖ε‖ ≤ ε₀}

/-- Definitional expansion of `dCone`. -/
theorem dCone_def (A : Matrix (Fin 2) (Fin 2) ℝ) (ε₀ η : ℝ) :
    dCone A ε₀ η = {ε | 0 < ε 0 ∧ 0 < ε 1 ∧ A 0 0 / A 1 1 - η ≤ ε 1 / ε 0 ∧
      ε 1 / ε 0 ≤ A 0 0 / A 1 1 + η ∧ ‖ε‖ ≤ ε₀} := by
  rfl

@[simp, grind =]
theorem mem_dCone_iff {A : Matrix (Fin 2) (Fin 2) ℝ} {ε₀ η : ℝ}
    {ε : EuclideanSpace ℝ (Fin 2)} :
    ε ∈ dCone A ε₀ η ↔ 0 < ε 0 ∧ 0 < ε 1 ∧ A 0 0 / A 1 1 - η ≤ ε 1 / ε 0 ∧
      ε 1 / ε 0 ≤ A 0 0 / A 1 1 + η ∧ ‖ε‖ ≤ ε₀ := by
  rfl

/-- Negating the matrix leaves `dCone` unchanged because
`(-A 0 0) / (-A 1 1) = A 0 0 / A 1 1`. -/
@[simp]
theorem dCone_neg (A : Matrix (Fin 2) (Fin 2) ℝ) (ε₀ η : ℝ) :
    dCone (-A) ε₀ η = dCone A ε₀ η := by
  ext ε
  simp [Matrix.neg_apply, neg_div_neg_eq]

/-- Monotonicity of `dCone` in both radius `ε₀` and angular half-width `η`. -/
theorem dCone_mono {A : Matrix (Fin 2) (Fin 2) ℝ} {ε₀ ε₀' η η' : ℝ}
    (hε : ε₀ ≤ ε₀') (hη : η ≤ η') :
    dCone A ε₀ η ⊆ dCone A ε₀' η' := by
  intro ε h
  simp only [mem_dCone_iff] at h ⊢
  exact ⟨h.1, h.2.1, by linarith, by linarith, h.2.2.2.2.trans hε⟩

/-- Whenever `0 < A 0 0 / A 1 1`, `0 < ε₀`, and `0 ≤ η`, the cone `dCone A ε₀ η` is nonempty. -/
theorem dCone_nonempty {A : Matrix (Fin 2) (Fin 2) ℝ} {ε₀ η : ℝ}
    (hratio : 0 < A 0 0 / A 1 1) (hε₀ : 0 < ε₀) (hη : 0 ≤ η) :
    (dCone A ε₀ η).Nonempty := by
  let r : ℝ := A 0 0 / A 1 1
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else r
  have hu0 : u 0 = 1 := rfl
  have hu1 : u 1 = r := rfl
  have hu_ne : u ≠ 0 := by
    intro h0
    have : u 0 = 0 := by simp [h0]
    linarith
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  let t : ℝ := ε₀ / ‖u‖
  have ht_pos : 0 < t := div_pos hε₀ hu_pos
  refine ⟨t • u, ?_⟩
  rw [mem_dCone_iff]
  have hε0 : (t • u) 0 = t := by simp [hu0]
  have hε1 : (t • u) 1 = t * r := by simp [hu1]
  have hdiv : (t • u) 1 / (t • u) 0 = r := by
    rw [hε0, hε1, mul_div_cancel_left₀ r ht_pos.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hε0]
    exact ht_pos
  · rw [hε1]
    exact mul_pos ht_pos hratio
  · rw [hdiv]
    linarith
  · rw [hdiv]
    linarith
  · rw [norm_smul, Real.norm_of_nonneg ht_pos.le, div_mul_cancel₀ ε₀ hu_pos.ne']

/-- For any `𝒟⁺`-matrix `A`, `dCone A ε₀ η` is nonempty whenever `0 < ε₀` and `0 ≤ η`. -/
theorem IsDPlus.dCone_nonempty {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDPlus A)
    {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 ≤ η) :
    (dCone A ε₀ η).Nonempty :=
  Papers.arxiv_2103_06699.dCone_nonempty hA.div_diag_pos hε₀ hη

/-- For any `𝒟⁻`-matrix `A`, `dCone A ε₀ η` is nonempty whenever `0 < ε₀` and `0 ≤ η`. -/
theorem IsDMinus.dCone_nonempty {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsDMinus A)
    {ε₀ η : ℝ} (hε₀ : 0 < ε₀) (hη : 0 ≤ η) :
    (dCone A ε₀ η).Nonempty :=
  Papers.arxiv_2103_06699.dCone_nonempty hA.div_diag_pos hε₀ hη

/-! ### Spectral `2`-norm contraction estimates and `𝒟⁻` counterexamples -/

open scoped Matrix.Norms.L2Operator

private lemma norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma coord_abs_le_norm_fin_two (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |v i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

private lemma abs_linear_fin_two_le_norm (c₀ c₁ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    |c₀ * v 0 + c₁ * v 1| ≤ (|c₀| + |c₁|) * ‖v‖ := by
  calc
    |c₀ * v 0 + c₁ * v 1| ≤ |c₀ * v 0| + |c₁ * v 1| := abs_add_le _ _
    _ = |c₀| * |v 0| + |c₁| * |v 1| := by rw [abs_mul, abs_mul]
    _ ≤ |c₀| * ‖v‖ + |c₁| * ‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (coord_abs_le_norm_fin_two v 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (coord_abs_le_norm_fin_two v 1) (abs_nonneg _))
    _ = (|c₀| + |c₁|) * ‖v‖ := by ring

private lemma sqrt_add_sq_le_abs_add (x y : ℝ) :
    Real.sqrt (x ^ 2 + y ^ 2) ≤ |x| + |y| := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  calc
    x ^ 2 + y ^ 2 = |x| ^ 2 + |y| ^ 2 := by simp [sq_abs]
    _ ≤ |x| ^ 2 + 2 * (|x| * |y|) + |y| ^ 2 := by
      linarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
    _ = (|x| + |y|) ^ 2 := by ring

private lemma quad_form_le_max_eig {p q s x y : ℝ} :
    p * x ^ 2 + 2 * q * x * y + s * y ^ 2 ≤
      ((p + s + Real.sqrt ((p - s) ^ 2 + 4 * q ^ 2)) / 2) * (x ^ 2 + y ^ 2) := by
  set R := Real.sqrt ((p - s) ^ 2 + 4 * q ^ 2)
  set lam := (p + s + R) / 2
  have hdisc_nonneg : 0 ≤ (p - s) ^ 2 + 4 * q ^ 2 := by positivity
  have hR_sq : R ^ 2 = (p - s) ^ 2 + 4 * q ^ 2 := Real.sq_sqrt hdisc_nonneg
  have h_abs_le_R : |p - s| ≤ R := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg q])
  have ha : 0 ≤ lam - p := by
    have : p - s ≤ R := (le_abs_self (p - s)).trans h_abs_le_R
    dsimp [lam]
    linarith
  have hab : (lam - p) * (lam - s) = q ^ 2 := by
    have hmul : (lam - p) * (lam - s) = (R ^ 2 - (p - s) ^ 2) / 4 := by
      dsimp [lam]
      ring
    rw [hmul, hR_sq]
    ring
  suffices hdiff : 0 ≤ (lam - p) * x ^ 2 - 2 * q * x * y + (lam - s) * y ^ 2 by linarith
  by_cases ha0 : lam - p = 0
  · have hq0 : q = 0 := by
      rw [ha0, zero_mul] at hab
      exact sq_eq_zero_iff.mp hab.symm
    have hb : 0 ≤ lam - s := by
      have : -(p - s) ≤ R := (neg_le_abs (p - s)).trans h_abs_le_R
      dsimp [lam]
      linarith
    rw [ha0, hq0]
    nlinarith [sq_nonneg y]
  · have ha_pos : 0 < lam - p := lt_of_le_of_ne ha (Ne.symm ha0)
    have hprod :
        0 ≤ (lam - p) * ((lam - p) * x ^ 2 - 2 * q * x * y + (lam - s) * y ^ 2) := by
      have hid :
          (lam - p) * ((lam - p) * x ^ 2 - 2 * q * x * y + (lam - s) * y ^ 2) =
            ((lam - p) * x - q * y) ^ 2 + ((lam - p) * (lam - s) - q ^ 2) * y ^ 2 := by ring
      rw [hid, hab, sub_self, zero_mul, add_zero]
      exact sq_nonneg _
    exact nonneg_of_mul_nonneg_right hprod ha_pos

private lemma l2_opNorm_le_of_max_eig_le_sq (B : Matrix (Fin 2) (Fin 2) ℝ) {M : ℝ}
    (hM : 0 ≤ M)
    (heig :
      ((B 0 0 ^ 2 + B 1 0 ^ 2) + (B 0 1 ^ 2 + B 1 1 ^ 2) +
        Real.sqrt (((B 0 0 ^ 2 + B 1 0 ^ 2) - (B 0 1 ^ 2 + B 1 1 ^ 2)) ^ 2 +
          4 * (B 0 0 * B 0 1 + B 1 0 * B 1 1) ^ 2)) / 2 ≤ M ^ 2) :
    ‖B‖ ≤ M := by
  rw [← l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)]
  refine (toEuclideanCLM (𝕜 := ℝ) B).opNorm_le_bound hM fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg v))).mp ?_
  have hv_norm : ‖toEuclideanCLM (𝕜 := ℝ) B v‖ ^ 2 =
      (B 0 0 ^ 2 + B 1 0 ^ 2) * (v 0) ^ 2 +
        2 * (B 0 0 * B 0 1 + B 1 0 * B 1 1) * (v 0) * (v 1) +
        (B 0 1 ^ 2 + B 1 1 ^ 2) * (v 1) ^ 2 := by
    rw [norm_sq_fin_two]
    change ((B *ᵥ v.ofLp) 0) ^ 2 + ((B *ᵥ v.ofLp) 1) ^ 2 = _
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    ring
  rw [hv_norm]
  have hq := quad_form_le_max_eig (p := B 0 0 ^ 2 + B 1 0 ^ 2)
    (q := B 0 0 * B 0 1 + B 1 0 * B 1 1) (s := B 0 1 ^ 2 + B 1 1 ^ 2) (x := v 0) (y := v 1)
  rw [← norm_sq_fin_two] at hq
  exact hq.trans ((mul_le_mul_of_nonneg_right heig (sq_nonneg _)).trans_eq (by ring))

private lemma dPerturb_gram_disc_eq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) :
    (((dPerturb A ε 0 0) ^ 2 + (dPerturb A ε 1 0) ^ 2) -
        ((dPerturb A ε 0 1) ^ 2 + (dPerturb A ε 1 1) ^ 2)) ^ 2 +
      4 * (dPerturb A ε 0 0 * dPerturb A ε 0 1 +
        dPerturb A ε 1 0 * dPerturb A ε 1 1) ^ 2 =
      ((A 0 0 * ε 0 - A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 + A 1 0 * ε 1) ^ 2) *
        ((2 + A 0 0 * ε 0 + A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 - A 1 0 * ε 1) ^ 2) := by
  simp only [dPerturb_zero_zero, dPerturb_zero_one, dPerturb_one_zero, dPerturb_one_one]
  ring

private lemma dPerturb_gram_trace_eq (A : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : EuclideanSpace ℝ (Fin 2)) :
    (dPerturb A ε 0 0) ^ 2 + (dPerturb A ε 1 0) ^ 2 +
      ((dPerturb A ε 0 1) ^ 2 + (dPerturb A ε 1 1) ^ 2) =
      2 + 2 * (A 0 0 * ε 0 + A 1 1 * ε 1) +
        (A 0 0 ^ 2 + A 0 1 ^ 2) * (ε 0) ^ 2 + (A 1 1 ^ 2 + A 1 0 ^ 2) * (ε 1) ^ 2 := by
  simp only [dPerturb_zero_zero, dPerturb_zero_one, dPerturb_one_zero, dPerturb_one_one]
  ring

/-- Homogeneous first-order cone estimate `g(ε) ≤ -2 a₀ ‖ε‖` for `𝒟⁺`-matrices. -/
private lemma exists_homogeneous_cone_bound_of_isDPlus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsDPlus A) :
    ∃ a₀ > 0, ∃ η > 0, η < A 0 0 / A 1 1 ∧
      ∀ ε : EuclideanSpace ℝ (Fin 2),
        0 < ε 0 → 0 < ε 1 →
        A 0 0 / A 1 1 - η ≤ ε 1 / ε 0 →
        ε 1 / ε 0 ≤ A 0 0 / A 1 1 + η →
        A 0 0 * ε 0 + A 1 1 * ε 1 +
          Real.sqrt ((A 0 0 * ε 0 - A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 + A 1 0 * ε 1) ^ 2) ≤
            -2 * a₀ * ‖ε‖ := by
  have ha11 : A 1 1 < 0 := hA.apply_one_one_neg
  have ha11_ne : A 1 1 ≠ 0 := ha11.ne
  have habs : |A 0 1 * A 1 1 + A 0 0 * A 1 0| < 2 * A 0 0 * A 1 1 := hA.abs_lt
  obtain ⟨lam, hlam_def⟩ : ∃ lam : ℝ, lam = A 0 0 / A 1 1 := ⟨_, rfl⟩
  have hlam_pos : 0 < lam := hlam_def ▸ hA.div_diag_pos
  obtain ⟨gap, hgap_def⟩ :
      ∃ gap : ℝ, gap = (2 * A 0 0 * A 1 1 - |A 0 1 * A 1 1 + A 0 0 * A 1 0|) / (-A 1 1) :=
    ⟨_, rfl⟩
  have hgap_pos : 0 < gap := hgap_def ▸ div_pos (sub_pos.mpr habs) (neg_pos.mpr ha11)
  obtain ⟨lip, hlip_def⟩ : ∃ lip : ℝ, lip = 2 * (-A 1 1) + |A 1 0| := ⟨_, rfl⟩
  have hlip_pos : 0 < lip := by linarith [abs_nonneg (A 1 0)]
  obtain ⟨η, hη_def⟩ : ∃ η : ℝ, η = min (lam / 2) (gap / (2 * lip)) := ⟨_, rfl⟩
  have hη_pos : 0 < η :=
    hη_def ▸ lt_min (half_pos hlam_pos) (div_pos hgap_pos (by positivity))
  have hη_lt_lam : η < lam :=
    (hη_def ▸ min_le_left (lam / 2) (gap / (2 * lip))).trans_lt (half_lt_self hlam_pos)
  have hη_lip : lip * η ≤ gap / 2 := by
    have hle : η ≤ gap / (2 * lip) := hη_def ▸ min_le_right _ _
    calc
      lip * η ≤ lip * (gap / (2 * lip)) := mul_le_mul_of_nonneg_left hle hlip_pos.le
      _ = gap / 2 := by field_simp [hlip_pos.ne']
  obtain ⟨scale, hscale_def⟩ : ∃ scale : ℝ, scale = 1 + lam + η := ⟨_, rfl⟩
  have hscale_pos : 0 < scale := by linarith
  obtain ⟨a₀, ha₀_def⟩ : ∃ a₀ : ℝ, a₀ = gap / (4 * scale) := ⟨_, rfl⟩
  have ha₀_pos : 0 < a₀ := ha₀_def ▸ div_pos hgap_pos (by positivity)
  refine ⟨a₀, ha₀_pos, η, hη_pos, hlam_def ▸ hη_lt_lam, ?_⟩
  intro ε hε0_pos hε1_pos hslope_lo hslope_hi
  rw [← hlam_def] at hslope_lo hslope_hi
  have hε0_nonneg : 0 ≤ ε 0 := hε0_pos.le
  have hε1_nonneg : 0 ≤ ε 1 := hε1_pos.le
  have hε1_le_slope : ε 1 ≤ (lam + η) * ε 0 := (div_le_iff₀ hε0_pos).mp hslope_hi
  have hnorm_le_scale : ‖ε‖ ≤ scale * ε 0 := by
    refine (sq_le_sq₀ (norm_nonneg ε) (by positivity)).mp ?_
    rw [norm_sq_fin_two]
    have h1_sq := (sq_le_sq₀ hε1_nonneg (by positivity)).mpr hε1_le_slope
    have hlam_eta : 0 ≤ lam + η := by positivity
    calc
      (ε 0) ^ 2 + (ε 1) ^ 2 ≤ (ε 0) ^ 2 + ((lam + η) * ε 0) ^ 2 := by linarith
      _ ≤ (ε 0) ^ 2 + 2 * (lam + η) * (ε 0) ^ 2 + ((lam + η) * ε 0) ^ 2 := by
        nlinarith [sq_nonneg (ε 0)]
      _ = (scale * ε 0) ^ 2 := by rw [hscale_def]; ring
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = ε 1 - lam * ε 0 := ⟨_, rfl⟩
  have hδ_abs : |δ| ≤ η * ε 0 := by
    have hlo := (le_div_iff₀ hε0_pos).mp hslope_lo
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hε1_eq : ε 1 = lam * ε 0 + δ := by linarith
  have h_diag_diff_abs : |A 0 0 * ε 0 - A 1 1 * ε 1| ≤ (-A 1 1) * (η * ε 0) := by
    have h_diff : A 0 0 * ε 0 - A 1 1 * ε 1 = -A 1 1 * δ := by
      rw [hε1_eq, hlam_def]; field_simp [ha11_ne]; ring
    rw [h_diff, abs_mul, abs_of_pos (neg_pos.mpr ha11)]
    exact mul_le_mul_of_nonneg_left hδ_abs (neg_pos.mpr ha11).le
  have h_off_sum_abs :
      |A 0 1 * ε 0 + A 1 0 * ε 1| ≤
        (|A 0 1 * A 1 1 + A 0 0 * A 1 0| / (-A 1 1)) * ε 0 + |A 1 0| * (η * ε 0) := by
    have h_off : A 0 1 * ε 0 + A 1 0 * ε 1 =
        ((A 0 1 * A 1 1 + A 0 0 * A 1 0) / A 1 1) * ε 0 + A 1 0 * δ := by
      rw [hε1_eq, hlam_def]; field_simp [ha11_ne]; ring
    rw [h_off]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_div, abs_of_neg ha11, abs_of_pos hε0_pos, abs_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ_abs (abs_nonneg _))
  have h_diag_sum :
      A 0 0 * ε 0 + A 1 1 * ε 1 ≤
        -(2 * A 0 0 * A 1 1 / (-A 1 1)) * ε 0 + (-A 1 1) * (η * ε 0) := by
    have h1 : A 0 0 * ε 0 + A 1 1 * ε 1 = 2 * A 0 0 * ε 0 + A 1 1 * δ := by
      rw [hε1_eq, hlam_def]; field_simp [ha11_ne]; ring
    have h2 : 2 * A 0 0 * ε 0 = -(2 * A 0 0 * A 1 1 / (-A 1 1)) * ε 0 := by field_simp [ha11_ne]
    have h3 : A 1 1 * δ ≤ (-A 1 1) * |δ| := by nlinarith [neg_le_abs δ]
    have h4 := mul_le_mul_of_nonneg_left hδ_abs (neg_pos.mpr ha11).le
    rw [h1, h2]
    linarith
  have hsqrt_cone :
      Real.sqrt ((A 0 0 * ε 0 - A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 + A 1 0 * ε 1) ^ 2) ≤
        (|A 0 1 * A 1 1 + A 0 0 * A 1 0| / (-A 1 1)) * ε 0 +
          ((-A 1 1) + |A 1 0|) * (η * ε 0) :=
    (sqrt_add_sq_le_abs_add _ _).trans <|
      (add_le_add h_diag_diff_abs h_off_sum_abs).trans_eq (by ring)
  have hcomb :
      -(2 * A 0 0 * A 1 1 / (-A 1 1)) * ε 0 + (-A 1 1) * (η * ε 0) +
        ((|A 0 1 * A 1 1 + A 0 0 * A 1 0| / (-A 1 1)) * ε 0 +
          ((-A 1 1) + |A 1 0|) * (η * ε 0)) =
        (-gap + lip * η) * ε 0 := by rw [hgap_def, hlip_def]; ring
  have hstep1 :
      A 0 0 * ε 0 + A 1 1 * ε 1 +
          Real.sqrt ((A 0 0 * ε 0 - A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 + A 1 0 * ε 1) ^ 2) ≤
        -(gap / 2) * ε 0 :=
    (show _ ≤ (-gap + lip * η) * ε 0 by
      linarith [add_le_add h_diag_sum hsqrt_cone, hcomb]).trans
      (mul_le_mul_of_nonneg_right (by linarith) hε0_nonneg)
  have hstep2 : -(gap / 2) * ε 0 ≤ -2 * a₀ * ‖ε‖ := by
    have h1 := mul_le_mul_of_nonneg_left hnorm_le_scale (by positivity : 0 ≤ gap / 2)
    have h2 : (-2 * a₀ * ‖ε‖) * scale = -(gap / 2 * ‖ε‖) := by
      rw [ha₀_def]; field_simp [hscale_pos.ne']; ring
    have h3 : (-(gap / 2) * ε 0) * scale = -(gap / 2 * (scale * ε 0)) := by ring
    exact le_of_mul_le_mul_right (by linarith) hscale_pos
  exact hstep1.trans hstep2

/-- Quadratic remainder bound deducing `‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` whenever the
homogeneous first-order cone bound holds and `‖ε‖` is sufficiently small. -/
private lemma l2_opNorm_dPerturb_le_of_cone_bound {A : Matrix (Fin 2) (Fin 2) ℝ}
    (ha00 : A 0 0 < 0) (ha11 : A 1 1 < 0)
    {a₀ M_A : ℝ} (ha₀_pos : 0 < a₀) (hMA_pos : 0 < M_A)
    (hMA_sum : |A 0 0| + |A 0 1| + |A 1 0| + |A 1 1| ≤ M_A)
    {ε : EuclideanSpace ℝ (Fin 2)} (hε0_pos : 0 < ε 0) (hε1_pos : 0 < ε 1)
    (hg :
      A 0 0 * ε 0 + A 1 1 * ε 1 +
        Real.sqrt ((A 0 0 * ε 0 - A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 + A 1 0 * ε 1) ^ 2) ≤
          -2 * a₀ * ‖ε‖)
    (hnorm_two : ‖ε‖ ≤ 2 / M_A)
    (hnorm_quad : ‖ε‖ ≤ a₀ / (2 * M_A ^ 2))
    (hnorm_inv : ‖ε‖ ≤ 1 / a₀) :
    ‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := by
  obtain ⟨d2, hd2_def⟩ :
      ∃ d2 : ℝ, d2 = (A 0 0 * ε 0 - A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 + A 1 0 * ε 1) ^ 2 :=
    ⟨_, rfl⟩
  have hd2_nonneg : 0 ≤ d2 := hd2_def ▸ by positivity
  rw [← hd2_def] at hg
  have h_two_add_nonneg : 0 ≤ 2 + A 0 0 * ε 0 + A 1 1 * ε 1 := by
    have hlin : |A 0 0 * ε 0 + A 1 1 * ε 1| ≤ M_A * ‖ε‖ :=
      (abs_linear_fin_two_le_norm (A 0 0) (A 1 1) ε).trans <|
        mul_le_mul_of_nonneg_right
          (by linarith [abs_nonneg (A 0 1), abs_nonneg (A 1 0)]) (norm_nonneg ε)
    have hle2 : M_A * ‖ε‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_left hnorm_two hMA_pos.le).trans_eq (mul_div_cancel₀ 2 hMA_pos.ne')
    linarith [neg_abs_le (A 0 0 * ε 0 + A 1 1 * ε 1)]
  have h_two_add_le_two : 2 + A 0 0 * ε 0 + A 1 1 * ε 1 ≤ 2 := by
    linarith [mul_neg_of_neg_of_pos ha00 hε0_pos, mul_neg_of_neg_of_pos ha11 hε1_pos]
  have hsqrt_d2_norm : Real.sqrt d2 ≤ M_A * ‖ε‖ := by
    rw [hd2_def]
    have h1 := abs_linear_fin_two_le_norm (A 0 0) (-A 1 1) ε
    have h2 := abs_linear_fin_two_le_norm (A 0 1) (A 1 0) ε
    rw [show A 0 0 * ε 0 + -A 1 1 * ε 1 = A 0 0 * ε 0 - A 1 1 * ε 1 by ring, abs_neg] at h1
    exact (sqrt_add_sq_le_abs_add _ _).trans <| (add_le_add h1 h2).trans <|
      (show (|A 0 0| + |A 1 1|) * ‖ε‖ + (|A 0 1| + |A 1 0|) * ‖ε‖ =
          (|A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|) * ‖ε‖ by ring).trans_le <|
        mul_le_mul_of_nonneg_right hMA_sum (norm_nonneg ε)
  have h_off_diff_norm : |A 0 1 * ε 0 - A 1 0 * ε 1| ≤ M_A * ‖ε‖ := by
    have h1 := abs_linear_fin_two_le_norm (A 0 1) (-A 1 0) ε
    rw [show A 0 1 * ε 0 + -A 1 0 * ε 1 = A 0 1 * ε 0 - A 1 0 * ε 1 by ring, abs_neg] at h1
    exact h1.trans <| mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg (A 0 0), abs_nonneg (A 1 1)]) (norm_nonneg ε)
  have h_disc_sqrt :
      Real.sqrt ((((dPerturb A ε 0 0) ^ 2 + (dPerturb A ε 1 0) ^ 2) -
          ((dPerturb A ε 0 1) ^ 2 + (dPerturb A ε 1 1) ^ 2)) ^ 2 +
        4 * (dPerturb A ε 0 0 * dPerturb A ε 0 1 +
          dPerturb A ε 1 0 * dPerturb A ε 1 1) ^ 2) ≤
        2 * Real.sqrt d2 + M_A ^ 2 * ‖ε‖ ^ 2 := by
    rw [dPerturb_gram_disc_eq, ← hd2_def, Real.sqrt_mul hd2_nonneg]
    have hfactor :
        Real.sqrt ((2 + A 0 0 * ε 0 + A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 - A 1 0 * ε 1) ^ 2) ≤
          2 + M_A * ‖ε‖ := by
      calc
        Real.sqrt ((2 + A 0 0 * ε 0 + A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 - A 1 0 * ε 1) ^ 2) ≤
            |2 + A 0 0 * ε 0 + A 1 1 * ε 1| + |A 0 1 * ε 0 - A 1 0 * ε 1| :=
          sqrt_add_sq_le_abs_add _ _
        _ = (2 + A 0 0 * ε 0 + A 1 1 * ε 1) + |A 0 1 * ε 0 - A 1 0 * ε 1| := by
          rw [abs_of_nonneg h_two_add_nonneg]
        _ ≤ 2 + M_A * ‖ε‖ := add_le_add h_two_add_le_two h_off_diff_norm
    calc
      Real.sqrt d2 *
          Real.sqrt ((2 + A 0 0 * ε 0 + A 1 1 * ε 1) ^ 2 + (A 0 1 * ε 0 - A 1 0 * ε 1) ^ 2) ≤
          Real.sqrt d2 * (2 + M_A * ‖ε‖) :=
        mul_le_mul_of_nonneg_left hfactor (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt d2 + Real.sqrt d2 * (M_A * ‖ε‖) := by ring
      _ ≤ 2 * Real.sqrt d2 + (M_A * ‖ε‖) * (M_A * ‖ε‖) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hsqrt_d2_norm (by positivity))
      _ = 2 * Real.sqrt d2 + M_A ^ 2 * ‖ε‖ ^ 2 := by ring
  have h_quad_trace :
      ((A 0 0 ^ 2 + A 0 1 ^ 2) * (ε 0) ^ 2 + (A 1 1 ^ 2 + A 1 0 ^ 2) * (ε 1) ^ 2) / 2 ≤
        M_A ^ 2 * ‖ε‖ ^ 2 := by
    have h0_sq : (ε 0) ^ 2 ≤ ‖ε‖ ^ 2 := by rw [norm_sq_fin_two]; linarith [sq_nonneg (ε 1)]
    have h1_sq : (ε 1) ^ 2 ≤ ‖ε‖ ^ 2 := by rw [norm_sq_fin_two]; linarith [sq_nonneg (ε 0)]
    have hsum_sq : A 0 0 ^ 2 + A 0 1 ^ 2 + (A 1 1 ^ 2 + A 1 0 ^ 2) ≤ M_A ^ 2 := by
      have hsq := (sq_le_sq₀ (by positivity) hMA_pos.le).mpr hMA_sum
      have hdiff :
          0 ≤ (|A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|) ^ 2 -
            (|A 0 0| ^ 2 + |A 0 1| ^ 2 + (|A 1 1| ^ 2 + |A 1 0| ^ 2)) := by
        rw [show (|A 0 0| + |A 0 1| + |A 1 0| + |A 1 1|) ^ 2 -
            (|A 0 0| ^ 2 + |A 0 1| ^ 2 + (|A 1 1| ^ 2 + |A 1 0| ^ 2)) =
          2 * (|A 0 0| * |A 0 1| + |A 0 0| * |A 1 0| + |A 0 0| * |A 1 1| +
            |A 0 1| * |A 1 0| + |A 0 1| * |A 1 1| + |A 1 0| * |A 1 1|) by ring]
        positivity
      simp only [sq_abs] at hdiff
      linarith
    have hstep0 := mul_le_mul_of_nonneg_left h0_sq (by positivity : 0 ≤ A 0 0 ^ 2 + A 0 1 ^ 2)
    have hstep1 := mul_le_mul_of_nonneg_left h1_sq (by positivity : 0 ≤ A 1 1 ^ 2 + A 1 0 ^ 2)
    have hstep2 := mul_le_mul_of_nonneg_right hsum_sq (sq_nonneg ‖ε‖)
    linarith [show 0 ≤ M_A ^ 2 * ‖ε‖ ^ 2 by positivity]
  have h_quad_small : (3 / 2 : ℝ) * M_A ^ 2 * ‖ε‖ ^ 2 ≤ a₀ * ‖ε‖ := by
    have h2MA_pos : 0 < 2 * M_A ^ 2 := mul_pos zero_lt_two (pow_pos hMA_pos 2)
    have h1 : 2 * M_A ^ 2 * ‖ε‖ ≤ a₀ :=
      (mul_le_mul_of_nonneg_left hnorm_quad h2MA_pos.le).trans_eq (mul_div_cancel₀ a₀ h2MA_pos.ne')
    calc
      (3 / 2 : ℝ) * M_A ^ 2 * ‖ε‖ ^ 2 ≤ (2 * M_A ^ 2 * ‖ε‖) * ‖ε‖ := by
        linarith [show 0 ≤ M_A ^ 2 * ‖ε‖ ^ 2 by positivity,
          show (2 * M_A ^ 2 * ‖ε‖) * ‖ε‖ = 2 * M_A ^ 2 * ‖ε‖ ^ 2 by ring]
      _ ≤ a₀ * ‖ε‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg ε)
  have hM_nonneg : 0 ≤ 1 - a₀ / 2 * ‖ε‖ := by
    have := (mul_le_mul_of_nonneg_left hnorm_inv ha₀_pos.le).trans_eq
      (mul_one_div_cancel ha₀_pos.ne')
    linarith
  refine l2_opNorm_le_of_max_eig_le_sq (dPerturb A ε) hM_nonneg ?_
  rw [dPerturb_gram_trace_eq]
  have heig_le :
      (2 + 2 * (A 0 0 * ε 0 + A 1 1 * ε 1) +
        (A 0 0 ^ 2 + A 0 1 ^ 2) * (ε 0) ^ 2 + (A 1 1 ^ 2 + A 1 0 ^ 2) * (ε 1) ^ 2 +
        Real.sqrt ((((dPerturb A ε 0 0) ^ 2 + (dPerturb A ε 1 0) ^ 2) -
            ((dPerturb A ε 0 1) ^ 2 + (dPerturb A ε 1 1) ^ 2)) ^ 2 +
          4 * (dPerturb A ε 0 0 * dPerturb A ε 0 1 +
            dPerturb A ε 1 0 * dPerturb A ε 1 1) ^ 2)) / 2 ≤
        1 - a₀ * ‖ε‖ := by
    linarith [hg, h_disc_sqrt, h_quad_trace, h_quad_small]
  exact heig_le.trans <| (show 1 - a₀ * ‖ε‖ ≤ 1 - a₀ * ‖ε‖ + (a₀ / 2 * ‖ε‖) ^ 2 by
      linarith [sq_nonneg (a₀ / 2 * ‖ε‖)]).trans_eq (by ring)

/-- Strengthened contraction estimate for `𝒟⁺`-matrices with explicit cone half-width bound
`η < A 0 0 / A 1 1`: there exist `a₀ > 0`, `ε₀ > 0`, and `η ∈ (0, A 0 0 / A 1 1)` such that
`‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` for every `ε ∈ dCone A ε₀ η`. -/
theorem exists_lt_div_l2_opNorm_dPerturb_le_of_isDPlus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsDPlus A) :
    ∃ a₀ > 0, ∃ ε₀ > 0, ∃ η > 0, η < A 0 0 / A 1 1 ∧
      ∀ ε ∈ dCone A ε₀ η, ‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := by
  obtain ⟨a₀, ha₀_pos, η, hη_pos, hη_lt, hcone⟩ := exists_homogeneous_cone_bound_of_isDPlus hA
  obtain ⟨M_A, hMA_def⟩ : ∃ M_A : ℝ, M_A = 1 + |A 0 0| + |A 0 1| + |A 1 0| + |A 1 1| := ⟨_, rfl⟩
  have hMA_pos : 0 < M_A := by
    rw [hMA_def]
    positivity
  have hMA_sum : |A 0 0| + |A 0 1| + |A 1 0| + |A 1 1| ≤ M_A := by linarith
  obtain ⟨ε₀, hε₀_def⟩ :
      ∃ ε₀ : ℝ, ε₀ = min (2 / M_A) (min (a₀ / (2 * M_A ^ 2)) (1 / a₀)) := ⟨_, rfl⟩
  have hε₀_pos : 0 < ε₀ :=
    hε₀_def ▸ lt_min (div_pos zero_lt_two hMA_pos)
      (lt_min (div_pos ha₀_pos (by positivity)) (div_pos zero_lt_one ha₀_pos))
  refine ⟨a₀, ha₀_pos, ε₀, hε₀_pos, η, hη_pos, hη_lt, fun ε hε ↦ ?_⟩
  rw [mem_dCone_iff] at hε
  obtain ⟨hε0, hε1, hlo, hhi, hnorm⟩ := hε
  rw [hε₀_def] at hnorm
  exact l2_opNorm_dPerturb_le_of_cone_bound hA.apply_zero_zero_neg hA.apply_one_one_neg
    ha₀_pos hMA_pos hMA_sum hε0 hε1 (hcone ε hε0 hε1 hlo hhi)
    (hnorm.trans (min_le_left _ _))
    (hnorm.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hnorm.trans ((min_le_right _ _).trans (min_le_right _ _)))

/-- Spectral `2`-operator norm contraction estimate for `𝒟⁺`-matrices: for every `𝒟⁺`-matrix
`A`, there exist `a₀ > 0`, `ε₀ > 0`, and `η > 0` such that
`‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` for all `ε ∈ dCone A ε₀ η`. -/
theorem exists_l2_opNorm_dPerturb_le_of_isDPlus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsDPlus A) :
    ∃ a₀ > 0, ∃ ε₀ > 0, ∃ η > 0, ∀ ε ∈ dCone A ε₀ η,
      ‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := by
  obtain ⟨a₀, ha₀, ε₀, hε₀, η, hη, _, hbound⟩ :=
    exists_lt_div_l2_opNorm_dPerturb_le_of_isDPlus hA
  exact ⟨a₀, ha₀, ε₀, hε₀, η, hη, hbound⟩

/-- Strengthened backward-time contraction estimate for `𝒟⁻`-matrices with explicit cone
half-width bound `η < A 0 0 / A 1 1`: there exist `a₀ > 0`, `ε₀ > 0`, and
`η ∈ (0, A 0 0 / A 1 1)` such that `‖dPerturb (-A) ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` for all
`ε ∈ dCone A ε₀ η`. -/
theorem exists_lt_div_l2_opNorm_dPerturb_neg_le_of_isDMinus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsDMinus A) :
    ∃ a₀ > 0, ∃ ε₀ > 0, ∃ η > 0, η < A 0 0 / A 1 1 ∧
      ∀ ε ∈ dCone A ε₀ η, ‖dPerturb (-A) ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := by
  obtain ⟨a₀, ha₀, ε₀, hε₀, η, hη, hη_lt, hbound⟩ :=
    exists_lt_div_l2_opNorm_dPerturb_le_of_isDPlus hA.neg
  rw [Matrix.neg_apply, Matrix.neg_apply, neg_div_neg_eq] at hη_lt
  rw [dCone_neg] at hbound
  exact ⟨a₀, ha₀, ε₀, hε₀, η, hη, hη_lt, hbound⟩

/-- Repaired spectral `2`-operator norm contraction estimate for `𝒟⁻`-matrices: for every
`𝒟⁻`-matrix `A`, the backward-time perturbation `dPerturb (-A) ε = I - diag(ε₀, ε₁) A`
satisfies `‖dPerturb (-A) ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` on `dCone A ε₀ η` for suitable
`a₀, ε₀, η > 0`. -/
theorem exists_l2_opNorm_dPerturb_neg_le_of_isDMinus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsDMinus A) :
    ∃ a₀ > 0, ∃ ε₀ > 0, ∃ η > 0, ∀ ε ∈ dCone A ε₀ η,
      ‖dPerturb (-A) ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := by
  obtain ⟨a₀, ha₀, ε₀, hε₀, η, hη, hbound⟩ :=
    exists_l2_opNorm_dPerturb_le_of_isDPlus hA.neg
  rw [dCone_neg] at hbound
  exact ⟨a₀, ha₀, ε₀, hε₀, η, hη, hbound⟩

/-- Whenever `0 < A 0 0` and `0 < ε 0`, the unnegated perturbation matrix `dPerturb A ε` has
Euclidean `2`-operator norm strictly greater than `1`. -/
theorem one_lt_l2_opNorm_dPerturb_of_pos {A : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : 0 < A 0 0) {ε : EuclideanSpace ℝ (Fin 2)} (hε0 : 0 < ε 0) :
    1 < ‖dPerturb A ε‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have heval0 : (toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) e₀) 0 = 1 + ε 0 * A 0 0 := by
    rw [toEuclideanCLM_dPerturb_apply]
    simp [e₀]
  have h1_lt : 1 < 1 + ε 0 * A 0 0 := by
    linarith [mul_pos hε0 h00]
  have hcoord :
      |(toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) e₀) 0| ≤
        ‖toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) e₀‖ :=
    coord_abs_le_norm_fin_two _ 0
  have hop : ‖toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) e₀‖ ≤ ‖dPerturb A ε‖ := by
    calc
      ‖toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) e₀‖ ≤
          ‖toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε)‖ * ‖e₀‖ :=
        (toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε)).le_opNorm e₀
      _ = ‖dPerturb A ε‖ := by
        rw [l2_opNorm_toEuclideanCLM (n := Fin 2) (𝕜 := ℝ), he₀_norm, mul_one]
  calc
    1 < 1 + ε 0 * A 0 0 := h1_lt
    _ ≤ |1 + ε 0 * A 0 0| := le_abs_self _
    _ = |(toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) e₀) 0| := by rw [heval0]
    _ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (dPerturb A ε) e₀‖ := hcoord
    _ ≤ ‖dPerturb A ε‖ := hop

/-- Disproof of the unnegated contraction inequality for `𝒟⁻`-matrices: for every `𝒟⁻`-matrix
`A`, there do not exist `a₀ > 0`, `ε₀ > 0`, and `η > 0` such that
`‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖` for all `ε ∈ dCone A ε₀ η`. -/
theorem not_exists_l2_opNorm_dPerturb_le_of_isDMinus {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : IsDMinus A) :
    ¬ ∃ a₀ > 0, ∃ ε₀ > 0, ∃ η > 0, ∀ ε ∈ dCone A ε₀ η,
      ‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := by
  rintro ⟨a₀, ha₀, ε₀, hε₀, η, hη, hbound⟩
  obtain ⟨ε, hε⟩ := hA.dCone_nonempty hε₀ hη.le
  have hε0 : 0 < ε 0 := (mem_dCone_iff.mp hε).1
  have hgt : 1 < ‖dPerturb A ε‖ :=
    one_lt_l2_opNorm_dPerturb_of_pos hA.apply_zero_zero_pos hε0
  have hle : ‖dPerturb A ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ := hbound ε hε
  have hnonneg : 0 ≤ a₀ / 2 * ‖ε‖ := by positivity
  linarith

/-- Concrete counterexample on the `2 × 2` identity matrix `1`: although `(1 : Matrix (Fin 2)
(Fin 2) ℝ)` is a `𝒟⁻`-matrix, the unnegated perturbation
`dPerturb (1 : Matrix (Fin 2) (Fin 2) ℝ)` never satisfies `‖dPerturb 1 ε‖ ≤ 1 - a₀ / 2 * ‖ε‖`
on `dCone 1 ε₀ η`. -/
theorem not_exists_l2_opNorm_dPerturb_one_le :
    ¬ ∃ a₀ > 0, ∃ ε₀ > 0, ∃ η > 0, ∀ ε ∈ dCone (1 : Matrix (Fin 2) (Fin 2) ℝ) ε₀ η,
      ‖dPerturb (1 : Matrix (Fin 2) (Fin 2) ℝ) ε‖ ≤ 1 - a₀ / 2 * ‖ε‖ :=
  not_exists_l2_opNorm_dPerturb_le_of_isDMinus isDMinus_one

end DMatrixSection

end Papers.arxiv_2103_06699

end
