module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Gergelits, Bjørn Fredrik Nielsen,
   Zdeněk Strakoš, "Numerical approximation of the spectrum of self-adjoint continuously
   invertible operators", arXiv:2103.00849, https://arxiv.org/abs/2103.00849. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2103_00849.AbstractSetting
public import Papers.arxiv_2103_00849.EllipticOperatorSpectrum
public import Papers.arxiv_2103_00849.MatrixEigenvalueLocalization

/-!
# Galerkin Discretization, Pointwise Convergence, and Spectral Approximation

This module formalizes the Galerkin discretization theory and spectral approximation results from
Section 4 (**Theorem 4.2** and **Corollary 4.3**, `GNS_2021.tex:820-1063`) and Section 2
(**Theorem 2.3**, `GNS_2021.tex:258-328`) of Tomáš Gergelits, Bjørn Fredrik Nielsen, and
Zdeněk Strakoš, *"Numerical approximation of the spectrum of self-adjoint continuously
invertible operators"* (`arXiv:2103.00849v1`).

All results are proved under standard Lean axioms.

## Main Definitions and Results

* `SubspaceApproximationProperty`, `subspaceApproximationProperty_iff_forall_eps`,
  `subspaceApproximationProperty_iff_energySpace`: the Galerkin subspace approximation property
  `\lim_{n \to \infty} \inf_{v \in V_n} \|w - v\|_V = 0` (Eqs. (8) and (33)) and its equivalence
  in the ambient and energy norms.
* `galerkinOperator`, `discretizedPreconditionedOperator`, `galerkinMatrix`: the restricted
  Galerkin operators `\mathcal{A}_n, \mathcal{B}_n : V_n \to V_n^\#`, the discretized
  preconditioned operator `\mathcal{B}_n^{-1}\mathcal{A}_n : V_n \to V_n`, the stiffness matrix
  representations `\mathbf{A}_n, \mathbf{B}_n`, their positive definiteness and algebraic
  `\mathbf{B}_n`-self-adjointness, and equivalence of the spectrum of
  `\mathcal{B}_n^{-1}\mathcal{A}_n` with the eigenvalues of `\mathbf{B}_n^{-1}\mathbf{A}_n`.
* `energyProjection`, `extendedGalerkinOperator`: the `\mathcal{B}`-orthogonal Galerkin projection
  `\Pi_{\mathcal{B}}^n : V \to V_n` and the extended operator
  `\mathcal{Z}_n = \mathcal{B}_n^{-1}\mathcal{A}_n\Pi_{\mathcal{B}}^n : V \to V` (Eq. (37)),
  together with `\mathcal{B}`-self-adjointness of `\mathcal{Z}_n` and coincidence of nonzero
  spectral points of `\mathcal{Z}_n` and `\mathcal{B}_n^{-1}\mathcal{A}_n`.
* `cea_lemma_bound`, `energyProjection_tendsto_self`,
  `extendedGalerkinOperator_energyProjection_eq`,
  `exists_norm_extendedGalerkinOperator_le`, `pointwise_convergence_extendedGalerkinOperator`:
  Céa's lemma, **Theorem 4.2**, and **Corollary 4.3**
  (`spectral_approximation_galerkin_subspaces`,
  `spectral_approximation_by_preconditioned_matrices`).
* `galerkinMatrix_scalarEllipticOperator_eq_ellipticStiffnessMatrix`,
  `laplacian_preconditioned_spectrum_point_taylor_bound`,
  `spectrum_approximation_laplacian_preconditioning`,
  `spectrum_approximation_laplacian_preconditioning_c2`: **Theorem 2.3** and the quantitative
  Taylor spectral point bounds (Eqs. (11)–(12)).
-/

public section

namespace Papers.arxiv_2103_00849

open ContinuousLinearMap InnerProductSpace Filter Topology MeasureTheory Set TopologicalSpace
open scoped BigOperators InnerProductSpace Matrix NNReal ENNReal

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-! ### 1. Abstract Galerkin Discretization and Subspace Approximation Property -/

/-- The Galerkin subspace approximation property (Eqs. (8) and (33)): a sequence of subspaces
`V_n \subset V`
approximates `V` if `\lim_{n \to \infty} \inf_{v \in V_n} \|w - v\|_V = 0` for every `w \in V`. -/
def SubspaceApproximationProperty (V_n : ℕ → Submodule ℝ V) : Prop :=
  ∀ w : V, Tendsto (fun n ↦ Metric.infDist w (V_n n : Set V)) atTop (𝓝 0)

omit [CompleteSpace V] in
@[simp]
theorem subspaceApproximationProperty_iff (V_n : ℕ → Submodule ℝ V) :
    SubspaceApproximationProperty V_n ↔
      ∀ w : V, Tendsto (fun n ↦ Metric.infDist w (V_n n : Set V)) atTop (𝓝 0) := by rfl

omit [CompleteSpace V] in
theorem subspaceApproximationProperty_def (V_n : ℕ → Submodule ℝ V) :
    SubspaceApproximationProperty V_n =
      (∀ w : V, Tendsto (fun n ↦ Metric.infDist w (V_n n : Set V)) atTop (𝓝 0)) :=
  propext (subspaceApproximationProperty_iff V_n)

omit [CompleteSpace V] in
/-- Epsilon-`N` characterization of `SubspaceApproximationProperty`: for every `w ∈ V` and `ε > 0`,
for all sufficiently large `n` there exists `v ∈ V_n` with `‖w - v‖ < ε`. -/
theorem subspaceApproximationProperty_iff_forall_eps (V_n : ℕ → Submodule ℝ V) :
    SubspaceApproximationProperty V_n ↔
      ∀ w : V, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ v ∈ V_n n, ‖w - v‖ < ε := by
  rw [subspaceApproximationProperty_iff]
  refine forall_congr' fun w ↦ ?_
  rw [Metric.tendsto_atTop]
  refine forall₂_congr fun ε hε ↦ exists_congr fun N ↦ forall₂_congr fun n _ ↦ ?_
  have hne : (V_n n : Set V).Nonempty := ⟨0, (V_n n).zero_mem⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg, Metric.infDist_lt_iff hne]
  simp_rw [SetLike.mem_coe, dist_eq_norm]

omit [CompleteSpace V] in
/-- Equivalence of the Galerkin subspace approximation property in the ambient norm `‖·‖` and in
the `\mathcal{B}`-energy norm `‖·‖_{\mathcal{B}}` (`GNS_2021.tex:828-829`, Footnote 5). -/
theorem subspaceApproximationProperty_iff_energySpace {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (V_n : ℕ → Submodule ℝ V) :
    SubspaceApproximationProperty V_n ↔
      ∀ w : V, ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ v ∈ V_n n,
        ‖toEnergySpace hB hBsym (w - v)‖ < ε := by
  rw [subspaceApproximationProperty_iff_forall_eps]
  constructor
  · intro h w ε hε
    have hdenom : 0 < Real.sqrt ‖B‖ + 1 := by positivity
    obtain ⟨N, hN⟩ := h w (ε / (Real.sqrt ‖B‖ + 1)) (div_pos hε hdenom)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨v, hv, hlt⟩ := hN n hn
    refine ⟨v, hv, ?_⟩
    have hle := EnergySpace.norm_le_sqrt_norm_mul hB hBsym (toEnergySpace hB hBsym (w - v))
    rw [ofEnergy_toEnergySpace] at hle
    calc ‖toEnergySpace hB hBsym (w - v)‖
        ≤ Real.sqrt ‖B‖ * ‖w - v‖ := hle
      _ ≤ (Real.sqrt ‖B‖ + 1) * ‖w - v‖ := by nlinarith [norm_nonneg (w - v)]
      _ < (Real.sqrt ‖B‖ + 1) * (ε / (Real.sqrt ‖B‖ + 1)) :=
          mul_lt_mul_of_pos_left hlt hdenom
      _ = ε := mul_div_cancel₀ ε hdenom.ne'
  · intro h w ε hε
    obtain ⟨C, hC, hcoer⟩ := EnergySpace.exists_sqrt_mul_le_norm hB hBsym
    have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
    obtain ⟨N, hN⟩ := h w (Real.sqrt C * ε) (mul_pos hsqrtC hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨v, hv, hlt⟩ := hN n hn
    refine ⟨v, hv, ?_⟩
    have hle := hcoer (toEnergySpace hB hBsym (w - v))
    rw [ofEnergy_toEnergySpace] at hle
    exact lt_of_mul_lt_mul_left (hle.trans_lt hlt) hsqrtC.le

/-! ### 2. Galerkin Restricted Operators and Discretized Preconditioned Operator -/

/-- The Galerkin restriction `\mathcal{A}_W : W →L[ℝ] StrongDual ℝ W` of a bounded operator
`A : V →L[ℝ] StrongDual ℝ V` to a subspace `W \subset V`, defined by
`\langle \mathcal{A}_W u, v \rangle = \langle A u, v \rangle` for all `u, v \in W`
(Eq. (34)). -/
noncomputable def galerkinOperator (W : Submodule ℝ V)
    (A : V →L[ℝ] StrongDual ℝ V) : W →L[ℝ] StrongDual ℝ W :=
  (W.subtypeL.precomp ℝ : StrongDual ℝ V →L[ℝ] StrongDual ℝ W).comp (A.comp W.subtypeL)

omit [CompleteSpace V] in
theorem galerkinOperator_def (W : Submodule ℝ V) (A : V →L[ℝ] StrongDual ℝ V) :
    galerkinOperator W A =
      (W.subtypeL.precomp ℝ : StrongDual ℝ V →L[ℝ] StrongDual ℝ W).comp (A.comp W.subtypeL) := by
  rfl

omit [CompleteSpace V] in
@[simp]
theorem galerkinOperator_apply (W : Submodule ℝ V) (A : V →L[ℝ] StrongDual ℝ V) (w v : W) :
    galerkinOperator W A w v = A (w : V) (v : V) := by
  rw [galerkinOperator_def]
  rfl

omit [CompleteSpace V] in
/-- The operator norm of the Galerkin restriction `galerkinOperator W A` is at most `‖A‖`. -/
theorem norm_galerkinOperator_le (W : Submodule ℝ V) (A : V →L[ℝ] StrongDual ℝ V) :
    ‖galerkinOperator W A‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun w ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg A) (norm_nonneg w)) fun v ↦ ?_
  rw [galerkinOperator_apply]
  simpa only [Submodule.norm_coe] using A.le_opNorm₂ (w : V) (v : V)

omit [CompleteSpace V] in
/-- Coercivity of `A` on `V` transfers to `galerkinOperator W A` on any subspace `W` with the
same coercivity constant (`GNS_2021.tex:849-850`). -/
theorem IsCoercive.galerkinOperator {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    (W : Submodule ℝ V) : IsCoercive (galerkinOperator W A) := by
  obtain ⟨C, hC, hcoer⟩ := hA
  exact ⟨C, hC, fun w ↦ by simpa only [galerkinOperator_apply, Submodule.norm_coe] using hcoer w⟩

omit [CompleteSpace V] in
/-- Duality self-adjointness of `A` on `V` transfers to `galerkinOperator W A` on any subspace
`W`. -/
theorem IsDualitySelfAdjoint.galerkinOperator {A : V →L[ℝ] StrongDual ℝ V}
    (hA : IsDualitySelfAdjoint A) (W : Submodule ℝ V) :
    IsDualitySelfAdjoint (galerkinOperator W A) := by
  rw [isDualitySelfAdjoint_iff] at hA ⊢
  intro u v
  simp only [galerkinOperator_apply]
  exact hA (u : V) (v : V)

/-- The discretized preconditioned operator `\mathcal{B}_W^{-1}\mathcal{A}_W : W →L[ℝ] W` on a
complete subspace `W \subset V` (`GNS_2021.tex:868-874`). -/
noncomputable def discretizedPreconditionedOperator {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] :
    W →L[ℝ] W :=
  preconditionedOperator (IsCoercive.galerkinOperator hB W) (galerkinOperator W A)

omit [CompleteSpace V] in
theorem discretizedPreconditionedOperator_def {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] :
    discretizedPreconditionedOperator hB A W =
      preconditionedOperator (IsCoercive.galerkinOperator hB W) (galerkinOperator W A) := by rfl

omit [CompleteSpace V] in
/-- Variational characterization of `discretizedPreconditionedOperator`:
`\langle B (\mathcal{B}_W^{-1}\mathcal{A}_W u), v \rangle = \langle A u, v \rangle` for all
`u, v \in W`. -/
@[simp]
theorem apply_discretizedPreconditionedOperator {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W]
    (u v : W) :
    B (discretizedPreconditionedOperator hB A W u : V) (v : V) = A (u : V) (v : V) := by
  simpa only [discretizedPreconditionedOperator_def, galerkinOperator_apply] using
    apply_preconditionedOperator (IsCoercive.galerkinOperator hB W) (galerkinOperator W A) u v

omit [CompleteSpace V] in
/-- Uniqueness characterization of `discretizedPreconditionedOperator hB A W u`. -/
theorem eq_discretizedPreconditionedOperator {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W]
    {u w : W} (hw : ∀ v : W, B (w : V) (v : V) = A (u : V) (v : V)) :
    w = discretizedPreconditionedOperator hB A W u := by
  rw [discretizedPreconditionedOperator_def]
  exact eq_preconditionedOperator (IsCoercive.galerkinOperator hB W) (galerkinOperator W A)
    (fun v ↦ by simpa only [galerkinOperator_apply] using hw v)

omit [CompleteSpace V] in
/-- `\mathcal{B}`-self-adjointness of the discretized preconditioned operator
`\mathcal{B}_W^{-1}\mathcal{A}_W` on `W` (`GNS_2021.tex:868-870`). -/
theorem discretizedPreconditionedOperator_symm {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    (W : Submodule ℝ V) [CompleteSpace W] (u v : W) :
    B (discretizedPreconditionedOperator hB A W u : V) (v : V) =
      B (u : V) (discretizedPreconditionedOperator hB A W v : V) := by
  simpa only [discretizedPreconditionedOperator_def, galerkinOperator_apply] using
    preconditionedOperator_symm_of_isDualitySelfAdjoint
      (IsCoercive.galerkinOperator hB W) (hBsym.galerkinOperator W) (hAsym.galerkinOperator W) u v

omit [CompleteSpace V] in
/-- When both `B` and `A` are coercive, `discretizedPreconditionedOperator hB A W` is a unit in
`W →L[ℝ] W`. -/
theorem isUnit_discretizedPreconditionedOperator {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hA : IsCoercive A) (W : Submodule ℝ V) [CompleteSpace W] :
    IsUnit (discretizedPreconditionedOperator hB A W) :=
  isUnit_preconditionedOperator
    (IsCoercive.galerkinOperator hB W) (IsCoercive.galerkinOperator hA W)

omit [CompleteSpace V] in
/-- When both `B` and `A` are coercive, `0` does not belong to the spectrum of
`discretizedPreconditionedOperator hB A W`. -/
theorem zero_notMem_spectrum_discretizedPreconditionedOperator {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hA : IsCoercive A) (W : Submodule ℝ V) [CompleteSpace W] :
    (0 : ℝ) ∉ spectrum ℝ (discretizedPreconditionedOperator hB A W) :=
  spectrum.zero_notMem ℝ (isUnit_discretizedPreconditionedOperator hB hA W)

/-! ### 3. Galerkin Matrix Representation and Eigenvalue Equivalence -/

/-- The abstract Galerkin matrix `[\mathbf{A}_n]_{ij} = \langle A \phi_j, \phi_i \rangle`
associated with a bounded operator `A : V →L[ℝ] StrongDual ℝ V` and a family of vectors
`\phi_1, \dots, \phi_n \in V` (Eqs. (35)–(36)). -/
def galerkinMatrix (A : V →L[ℝ] StrongDual ℝ V) {n : ℕ} (ϕ : Fin n → V) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ A (ϕ j) (ϕ i)

omit [CompleteSpace V] in
theorem galerkinMatrix_def (A : V →L[ℝ] StrongDual ℝ V) {n : ℕ} (ϕ : Fin n → V) :
    galerkinMatrix A ϕ = Matrix.of fun i j ↦ A (ϕ j) (ϕ i) := by rfl

omit [CompleteSpace V] in
@[simp]
theorem galerkinMatrix_apply (A : V →L[ℝ] StrongDual ℝ V) {n : ℕ} (ϕ : Fin n → V)
    (i j : Fin n) :
    galerkinMatrix A ϕ i j = A (ϕ j) (ϕ i) := by
  rw [galerkinMatrix_def, Matrix.of_apply]

omit [CompleteSpace V] in
/-- If `A` is duality self-adjoint, its Galerkin matrix `galerkinMatrix A ϕ` is symmetric. -/
theorem isSymm_galerkinMatrix {A : V →L[ℝ] StrongDual ℝ V} (hAsym : IsDualitySelfAdjoint A)
    {n : ℕ} (ϕ : Fin n → V) :
    (galerkinMatrix A ϕ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinMatrix_apply,
    (isDualitySelfAdjoint_iff A).mp hAsym (ϕ i) (ϕ j)]

omit [CompleteSpace V] in
/-- If `A` is duality self-adjoint, its Galerkin matrix `galerkinMatrix A ϕ` is Hermitian. -/
theorem isHermitian_galerkinMatrix {A : V →L[ℝ] StrongDual ℝ V} (hAsym : IsDualitySelfAdjoint A)
    {n : ℕ} (ϕ : Fin n → V) :
    (galerkinMatrix A ϕ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_galerkinMatrix hAsym ϕ

omit [CompleteSpace V] in
/-- Matrix-vector multiplication by `galerkinMatrix A ϕ` evaluates `A` on the linear combination
`\sum_j c_j \phi_j` against each basis vector `\phi_i` (`GNS_2021.tex:852-867`). -/
theorem mulVec_galerkinMatrix_apply (A : V →L[ℝ] StrongDual ℝ V) {n : ℕ} (ϕ : Fin n → V)
    (c : Fin n → ℝ) (i : Fin n) :
    (galerkinMatrix A ϕ *ᵥ c) i = A (∑ j : Fin n, c j • ϕ j) (ϕ i) := by
  simp only [Matrix.mulVec, dotProduct, galerkinMatrix_apply, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, mul_comm]

omit [CompleteSpace V] in
/-- Bilinear form identity for `galerkinMatrix A ϕ`:
`c ⬝ᵥ (galerkinMatrix A ϕ *ᵥ d) = A (∑ j, d j • ϕ j) (∑ i, c i • ϕ i)`. -/
theorem dotProduct_mulVec_galerkinMatrix (A : V →L[ℝ] StrongDual ℝ V) {n : ℕ} (ϕ : Fin n → V)
    (c d : Fin n → ℝ) :
    c ⬝ᵥ (galerkinMatrix A ϕ *ᵥ d) = A (∑ j : Fin n, d j • ϕ j) (∑ i : Fin n, c i • ϕ i) := by
  simp only [dotProduct, mulVec_galerkinMatrix_apply, map_sum, map_smul, smul_eq_mul]

omit [CompleteSpace V] in
/-- If `A` is coercive and duality self-adjoint and `ϕ` is linearly independent, then
`galerkinMatrix A ϕ` is symmetric positive definite (`GNS_2021.tex:866-867`). -/
theorem posDef_galerkinMatrix {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    (hAsym : IsDualitySelfAdjoint A) {n : ℕ} {ϕ : Fin n → V}
    (hϕ : LinearIndependent ℝ ϕ) :
    (galerkinMatrix A ϕ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_galerkinMatrix hAsym ϕ, ?_⟩
  intro c hc
  rw [star_trivial, dotProduct_mulVec_galerkinMatrix]
  obtain ⟨C, hC, hcoer⟩ := hA
  set u : V := ∑ j : Fin n, c j • ϕ j
  have hu_ne : u ≠ 0 := fun h0 ↦ hc (funext (Fintype.linearIndependent_iff.mp hϕ c h0))
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  exact (mul_pos (mul_pos hC hpos) hpos).trans_le (hcoer u)

omit [CompleteSpace V] in
/-- If `A` is coercive and duality self-adjoint and `ϕ` is linearly independent, then
`galerkinMatrix A ϕ` is invertible. -/
theorem isUnit_galerkinMatrix {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    (hAsym : IsDualitySelfAdjoint A) {n : ℕ} {ϕ : Fin n → V}
    (hϕ : LinearIndependent ℝ ϕ) :
    IsUnit (galerkinMatrix A ϕ) :=
  (posDef_galerkinMatrix hA hAsym hϕ).isUnit

omit [CompleteSpace V] in
/-- Algebraic `\mathbf{B}_n`-self-adjointness of `\mathbf{B}_n^{-1}\mathbf{A}_n`
(`GNS_2021.tex:871-873`): `(B_n⁻¹ A_n)ᵀ B_n = B_n (B_n⁻¹ A_n)`. -/
theorem transpose_preconditioned_galerkinMatrix_mul {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    {n : ℕ} {ϕ : Fin n → V} (hϕ : LinearIndependent ℝ ϕ) :
    ((galerkinMatrix B ϕ)⁻¹ * galerkinMatrix A ϕ)ᵀ * galerkinMatrix B ϕ =
      galerkinMatrix B ϕ * ((galerkinMatrix B ϕ)⁻¹ * galerkinMatrix A ϕ) := by
  set B_mat := galerkinMatrix B ϕ
  set A_mat := galerkinMatrix A ϕ
  have hB_unit : IsUnit B_mat.det :=
    (Matrix.isUnit_iff_isUnit_det B_mat).mp (isUnit_galerkinMatrix hB hBsym hϕ)
  have hB_symm : B_matᵀ = B_mat := isSymm_galerkinMatrix hBsym ϕ
  have hA_symm : A_matᵀ = A_mat := isSymm_galerkinMatrix hAsym ϕ
  rw [Matrix.transpose_mul, hA_symm, Matrix.transpose_nonsing_inv, hB_symm,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul B_mat hB_unit, Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B_mat hB_unit, Matrix.one_mul]

omit [CompleteSpace V] in
/-- Inner product form of `\mathbf{B}_n`-self-adjointness of `\mathbf{B}_n^{-1}\mathbf{A}_n`
(`GNS_2021.tex:871-873`): `(\mathbf{B}_n^{-1}\mathbf{A}_n x, y)_{\mathbf{B}_n} =
(x, \mathbf{B}_n^{-1}\mathbf{A}_n y)_{\mathbf{B}_n}`. -/
theorem dotProduct_preconditioned_galerkinMatrix_symm {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    {n : ℕ} {ϕ : Fin n → V} (hϕ : LinearIndependent ℝ ϕ) (x y : Fin n → ℝ) :
    (((galerkinMatrix B ϕ)⁻¹ * galerkinMatrix A ϕ) *ᵥ x) ⬝ᵥ (galerkinMatrix B ϕ *ᵥ y) =
      x ⬝ᵥ (galerkinMatrix B ϕ *ᵥ (((galerkinMatrix B ϕ)⁻¹ * galerkinMatrix A ϕ) *ᵥ y)) := by
  set B_mat := galerkinMatrix B ϕ
  set M := (galerkinMatrix B ϕ)⁻¹ * galerkinMatrix A ϕ
  calc (M *ᵥ x) ⬝ᵥ (B_mat *ᵥ y)
      = ((M *ᵥ x) ᵥ* B_mat) ⬝ᵥ y := Matrix.dotProduct_mulVec (M *ᵥ x) B_mat y
    _ = ((x ᵥ* Mᵀ) ᵥ* B_mat) ⬝ᵥ y := by rw [← Matrix.vecMul_transpose]
    _ = (x ᵥ* (Mᵀ * B_mat)) ⬝ᵥ y := by rw [Matrix.vecMul_vecMul]
    _ = (x ᵥ* (B_mat * M)) ⬝ᵥ y := by
        rw [transpose_preconditioned_galerkinMatrix_mul hB hBsym hAsym hϕ]
    _ = x ⬝ᵥ ((B_mat * M) *ᵥ y) := (Matrix.dotProduct_mulVec x (B_mat * M) y).symm
    _ = x ⬝ᵥ (B_mat *ᵥ (M *ᵥ y)) := by rw [Matrix.mulVec_mulVec]

omit [CompleteSpace V] in
/-- Coordinate representation of `discretizedPreconditionedOperator hB A W` with respect to a
basis `Φ` of `W` (`GNS_2021.tex:868-874`):
`\Phi.\mathrm{repr}(\mathcal{B}_W^{-1}\mathcal{A}_W u) =
(\mathbf{B}_n^{-1}\mathbf{A}_n)\,\Phi.\mathrm{repr}(u)`. -/
theorem basis_repr_discretizedPreconditionedOperator {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (A : V →L[ℝ] StrongDual ℝ V)
    (W : Submodule ℝ V) [CompleteSpace W] {n : ℕ} (Φ : Module.Basis (Fin n) ℝ W) (u : W) :
    ⇑(Φ.repr (discretizedPreconditionedOperator hB A W u)) =
      ((galerkinMatrix B (fun i ↦ (Φ i : V)))⁻¹ *
        galerkinMatrix A (fun i ↦ (Φ i : V))) *ᵥ ⇑(Φ.repr u) := by
  set ϕ : Fin n → V := fun i ↦ (Φ i : V)
  set B_mat := galerkinMatrix B ϕ
  set A_mat := galerkinMatrix A ϕ
  have hϕ : LinearIndependent ℝ ϕ := Φ.linearIndependent.map' W.subtype W.ker_subtype
  have hB_unit : IsUnit B_mat.det :=
    (Matrix.isUnit_iff_isUnit_det B_mat).mp (isUnit_galerkinMatrix hB hBsym hϕ)
  have hsum : ∀ w : W, (∑ j : Fin n, (Φ.repr w) j • ϕ j) = (w : V) := fun w ↦ by
    have h := Φ.sum_repr w
    have hcoe := congrArg (W.subtype : W →ₗ[ℝ] V) h
    simpa only [map_sum, map_smul, Submodule.coe_subtype, ϕ] using hcoe
  have hB_mul : B_mat *ᵥ ⇑(Φ.repr (discretizedPreconditionedOperator hB A W u)) =
      A_mat *ᵥ ⇑(Φ.repr u) := by
    ext i
    rw [mulVec_galerkinMatrix_apply, hsum, apply_discretizedPreconditionedOperator,
      mulVec_galerkinMatrix_apply, hsum]
  calc ⇑(Φ.repr (discretizedPreconditionedOperator hB A W u))
      = (B_mat⁻¹ * B_mat) *ᵥ ⇑(Φ.repr (discretizedPreconditionedOperator hB A W u)) := by
        rw [Matrix.nonsing_inv_mul B_mat hB_unit, Matrix.one_mulVec]
    _ = B_mat⁻¹ *ᵥ (B_mat *ᵥ ⇑(Φ.repr (discretizedPreconditionedOperator hB A W u))) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = B_mat⁻¹ *ᵥ (A_mat *ᵥ ⇑(Φ.repr u)) := by rw [hB_mul]
    _ = (B_mat⁻¹ * A_mat) *ᵥ ⇑(Φ.repr u) := Matrix.mulVec_mulVec _ _ _

omit [CompleteSpace V] in
/-- Equivalence between the spectrum of `discretizedPreconditionedOperator hB A W` on a
finite-dimensional subspace `W` with basis `Φ : Module.Basis (Fin n) ℝ W` and the eigenvalues of
the preconditioned Galerkin matrix `\mathbf{B}_n^{-1}\mathbf{A}_n` (`GNS_2021.tex:868-874`). -/
theorem mem_spectrum_discretizedPreconditionedOperator_iff_matrix_eigenvalue
    {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W]
    {n : ℕ} (Φ : Module.Basis (Fin n) ℝ W) (μ : ℝ) :
    μ ∈ spectrum ℝ (discretizedPreconditionedOperator hB A W) ↔
      ∃ c : Fin n → ℝ, c ≠ 0 ∧
        ((galerkinMatrix B (fun i ↦ (Φ i : V)))⁻¹ *
          galerkinMatrix A (fun i ↦ (Φ i : V))) *ᵥ c = μ • c := by
  set Z_W := discretizedPreconditionedOperator hB A W
  set M := (galerkinMatrix B (fun i ↦ (Φ i : V)))⁻¹ * galerkinMatrix A (fun i ↦ (Φ i : V))
  set T := algebraMap ℝ (W →L[ℝ] W) μ - Z_W
  have hT_repr : ∀ u : W, ⇑(Φ.repr (T u)) = μ • ⇑(Φ.repr u) - M *ᵥ ⇑(Φ.repr u) := fun u ↦ by
    have hZ := basis_repr_discretizedPreconditionedOperator hB hBsym A W Φ u
    ext i
    simp only [T, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply]
    rw [congrFun hZ i]
  constructor
  · intro hμ
    by_contra! hno
    have hker : LinearMap.ker (T : W →ₗ[ℝ] W) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro u hu
      by_contra hu_ne
      have hc_ne : (⇑(Φ.repr u) : Fin n → ℝ) ≠ 0 := by
        intro hc0
        apply hu_ne
        exact Φ.equivFun.injective (by simpa [Module.Basis.equivFun_apply] using hc0)
      have hu' : T u = 0 := hu
      have hTu : ⇑(Φ.repr (T u)) = 0 := by rw [hu', map_zero, Finsupp.coe_zero]
      rw [hT_repr u, sub_eq_zero] at hTu
      exact hno ⇑(Φ.repr u) hc_ne hTu.symm
    have : FiniteDimensional ℝ W := Module.Finite.of_basis Φ
    have hrange : LinearMap.range (T : W →ₗ[ℝ] W) = ⊤ :=
      LinearMap.range_eq_top.mpr
        (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hker))
    let e : W ≃L[ℝ] W := ContinuousLinearEquiv.ofBijective T hker hrange
    exact hμ ⟨e.toUnit, rfl⟩
  · rintro ⟨c, hc_ne, hc_eig⟩ hunit
    let u : W := Φ.equivFun.symm c
    have hrepr_u : ⇑(Φ.repr u) = c := Φ.equivFun.apply_symm_apply c
    have hu_ne : u ≠ 0 := by
      intro hu0
      apply hc_ne
      rw [← hrepr_u, hu0, map_zero, Finsupp.coe_zero]
    have hTu : T u = 0 := by
      apply Φ.repr.injective
      ext i
      have h := congrFun (hT_repr u) i
      rw [hrepr_u, hc_eig, sub_self] at h
      simpa using h
    obtain ⟨e, he⟩ := hunit
    have heT : (e : W →L[ℝ] W) = T := he
    have hu0 : u = 0 := by
      calc u = ((e⁻¹ : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) (T u) := by
            have hmul : ((e⁻¹ : (W →L[ℝ] W)ˣ) : W →L[ℝ] W) * T = 1 := by
              rw [← heT]
              exact e.inv_mul
            exact (DFunLike.congr_fun hmul u).symm
        _ = 0 := by rw [hTu, map_zero]
    exact hu_ne hu0

/-! ### 4. `\mathcal{B}`-Orthogonal Projection and Extended Galerkin Operator `\mathcal{Z}_n` -/

/-- The `\mathcal{B}`-orthogonal Galerkin projection `\Pi_{\mathcal{B}}^W : V →L[ℝ] W` onto a
complete subspace `W \subset V`, characterized by
`\langle B (\Pi_{\mathcal{B}}^W u), v \rangle = \langle B u, v \rangle` for all `v \in W`
(`GNS_2021.tex:875-882`). -/
noncomputable def energyProjection {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] : V →L[ℝ] W :=
  (IsCoercive.galerkinOperator hB W).solutionOfFunctional.comp
    ((W.subtypeL.precomp ℝ : StrongDual ℝ V →L[ℝ] StrongDual ℝ W).comp B)

omit [CompleteSpace V] in
theorem energyProjection_def {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] :
    energyProjection hB W =
      (IsCoercive.galerkinOperator hB W).solutionOfFunctional.comp
        ((W.subtypeL.precomp ℝ : StrongDual ℝ V →L[ℝ] StrongDual ℝ W).comp B) := by rfl

omit [CompleteSpace V] in
/-- Galerkin projection identity:
`\langle B (\Pi_{\mathcal{B}}^W u), v \rangle = \langle B u, v \rangle` for all `u \in V` and
`v \in W` (`GNS_2021.tex:880, 948`). -/
@[simp]
theorem apply_energyProjection {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (u : V) (v : W) :
    B (energyProjection hB W u : V) (v : V) = B u (v : V) := by
  simpa only [energyProjection_def, ContinuousLinearMap.comp_apply, galerkinOperator_apply,
    ContinuousLinearMap.precomp_apply, Submodule.subtypeL_apply] using
    (IsCoercive.galerkinOperator hB W).apply_solutionOfFunctional_eq
      ((W.subtypeL.precomp ℝ : StrongDual ℝ V →L[ℝ] StrongDual ℝ W) (B u)) v

omit [CompleteSpace V] in
/-- Uniqueness characterization of `energyProjection hB W u`. -/
theorem eq_energyProjection {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] {u : V} {w : W}
    (hw : ∀ v : W, B (w : V) (v : V) = B u (v : V)) :
    w = energyProjection hB W u := by
  rw [energyProjection_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  exact (IsCoercive.galerkinOperator hB W).eq_solutionOfFunctional
    (fun v ↦ by
      simpa only [galerkinOperator_apply, ContinuousLinearMap.precomp_apply,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hw v)

omit [CompleteSpace V] in
/-- `energyProjection hB W` acts as the identity on elements of `W`. -/
@[simp]
theorem energyProjection_coe {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (v : W) :
    energyProjection hB W (v : V) = v :=
  (eq_energyProjection hB W fun _ ↦ rfl).symm

omit [CompleteSpace V] in
/-- Galerkin orthogonality (`GNS_2021.tex:948`):
`\langle B (u - \Pi_{\mathcal{B}}^W u), v \rangle = 0` for all `u \in V` and `v \in W`. -/
theorem energyProjection_sub_orthog {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (W : Submodule ℝ V) [CompleteSpace W] (u : V) (v : W) :
    B (u - (energyProjection hB W u : V)) (v : V) = 0 := by
  rw [map_sub, sub_apply, apply_energyProjection, sub_self]

omit [CompleteSpace V] in
/-- `\mathcal{B}`-symmetry of the Galerkin projection `\Pi_{\mathcal{B}}^W` when `B` is duality
self-adjoint. -/
theorem energyProjection_symm {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (hBsym : IsDualitySelfAdjoint B) (W : Submodule ℝ V) [CompleteSpace W] (u w : V) :
    B (energyProjection hB W u : V) w = B u (energyProjection hB W w : V) := by
  have hBsym' := (isDualitySelfAdjoint_iff B).mp hBsym
  calc B (energyProjection hB W u : V) w
      = B w (energyProjection hB W u : V) := hBsym' _ _
    _ = B (energyProjection hB W w : V) (energyProjection hB W u : V) :=
        (apply_energyProjection hB W w (energyProjection hB W u)).symm
    _ = B (energyProjection hB W u : V) (energyProjection hB W w : V) := hBsym' _ _
    _ = B u (energyProjection hB W w : V) :=
        apply_energyProjection hB W u (energyProjection hB W w)

/-- The extended Galerkin preconditioned operator
`\mathcal{Z}_W = \mathcal{B}_W^{-1}\mathcal{A}_W \Pi_{\mathcal{B}}^W : V →L[ℝ] V`
(Eq. (37)). -/
noncomputable def extendedGalerkinOperator {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] : V →L[ℝ] V :=
  W.subtypeL.comp ((discretizedPreconditionedOperator hB A W).comp (energyProjection hB W))

omit [CompleteSpace V] in
theorem extendedGalerkinOperator_def {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] :
    extendedGalerkinOperator hB A W =
      W.subtypeL.comp ((discretizedPreconditionedOperator hB A W).comp (energyProjection hB W)) :=
  by rfl

omit [CompleteSpace V] in
@[simp]
theorem extendedGalerkinOperator_apply {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] (u : V) :
    extendedGalerkinOperator hB A W u =
      (discretizedPreconditionedOperator hB A W (energyProjection hB W u) : V) := by
  rw [extendedGalerkinOperator_def]
  rfl

omit [CompleteSpace V] in
theorem extendedGalerkinOperator_mem {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] (u : V) :
    extendedGalerkinOperator hB A W u ∈ W := by
  rw [extendedGalerkinOperator_apply]
  exact (discretizedPreconditionedOperator hB A W (energyProjection hB W u)).2

omit [CompleteSpace V] in
theorem extendedGalerkinOperator_coe {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] (v : W) :
    extendedGalerkinOperator hB A W (v : V) =
      (discretizedPreconditionedOperator hB A W v : V) := by
  rw [extendedGalerkinOperator_apply, energyProjection_coe]

omit [CompleteSpace V] in
theorem energyProjection_extendedGalerkinOperator {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] (u : V) :
    energyProjection hB W (extendedGalerkinOperator hB A W u) =
      discretizedPreconditionedOperator hB A W (energyProjection hB W u) := by
  rw [extendedGalerkinOperator_apply, energyProjection_coe]

omit [CompleteSpace V] in
/-- For `u \in V` and `v \in W`, `\langle B (\mathcal{Z}_W u), v \rangle =
\langle A (\Pi_{\mathcal{B}}^W u), v \rangle`. -/
theorem apply_extendedGalerkinOperator_mem {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B)
    (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W] (u : V) (v : W) :
    B (extendedGalerkinOperator hB A W u) (v : V) =
      A (energyProjection hB W u : V) (v : V) := by
  rw [extendedGalerkinOperator_apply, apply_discretizedPreconditionedOperator]

omit [CompleteSpace V] in
/-- `\mathcal{B}`-self-adjointness of the extended Galerkin operator
`\mathcal{Z}_W = \mathcal{B}_W^{-1}\mathcal{A}_W \Pi_{\mathcal{B}}^W` on `V`
(`GNS_2021.tex:883-903`). -/
theorem extendedGalerkinOperator_symm {B A : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    (W : Submodule ℝ V) [CompleteSpace W] (u w : V) :
    B (extendedGalerkinOperator hB A W u) w =
      B u (extendedGalerkinOperator hB A W w) := by
  have hBsym' := (isDualitySelfAdjoint_iff B).mp hBsym
  set u_W := energyProjection hB W u
  set w_W := energyProjection hB W w
  set Z_W := discretizedPreconditionedOperator hB A W
  calc B (extendedGalerkinOperator hB A W u) w
      = B (Z_W u_W : V) w := by rw [extendedGalerkinOperator_apply]
    _ = B w (Z_W u_W : V) := hBsym' (Z_W u_W : V) w
    _ = B (w_W : V) (Z_W u_W : V) := (apply_energyProjection hB W w (Z_W u_W)).symm
    _ = B (Z_W u_W : V) (w_W : V) := hBsym' (w_W : V) (Z_W u_W : V)
    _ = B (u_W : V) (Z_W w_W : V) :=
        discretizedPreconditionedOperator_symm hB hBsym hAsym W u_W w_W
    _ = B u (Z_W w_W : V) :=
        apply_energyProjection hB W u (Z_W w_W)
    _ = B u (extendedGalerkinOperator hB A W w) := by rw [extendedGalerkinOperator_apply]

omit [CompleteSpace V] in
/-- Every spectral point of `discretizedPreconditionedOperator hB A W` belongs to the spectrum of
`extendedGalerkinOperator hB A W` (`GNS_2021.tex:890-895`). -/
theorem spectrum_discretizedPreconditionedOperator_subset_extendedGalerkinOperator
    {B : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V)
    (W : Submodule ℝ V) [CompleteSpace W] :
    spectrum ℝ (discretizedPreconditionedOperator hB A W) ⊆
      spectrum ℝ (extendedGalerkinOperator hB A W) := by
  intro μ hμ hunit
  apply hμ
  rw [spectrum.mem_resolventSet_iff] at hunit ⊢
  set Z_V := extendedGalerkinOperator hB A W
  set Z_W := discretizedPreconditionedOperator hB A W
  set T_V := algebraMap ℝ (V →L[ℝ] V) μ - Z_V
  set T_W := algebraMap ℝ (W →L[ℝ] W) μ - Z_W
  obtain ⟨e, he⟩ := hunit
  let R_V : V →L[ℝ] V := ↑e⁻¹
  have hTR : ∀ u : V, T_V (R_V u) = u := fun u ↦ by
    have hmul : T_V * R_V = 1 := he ▸ e.mul_inv
    exact DFunLike.congr_fun hmul u
  have hRT : ∀ u : V, R_V (T_V u) = u := fun u ↦ by
    have hmul : R_V * T_V = 1 := he ▸ e.inv_mul
    exact DFunLike.congr_fun hmul u
  let R_W : W →L[ℝ] W := (energyProjection hB W).comp (R_V.comp W.subtypeL)
  have h_inter_coe : ∀ v : W, T_V (v : V) = (T_W v : V) := fun v ↦ by
    simp [T_V, T_W, Z_V, Z_W, Algebra.algebraMap_eq_smul_one]
  have h_inter_proj : ∀ u : V, energyProjection hB W (T_V u) = T_W (energyProjection hB W u) :=
    fun u ↦ by
      simp [T_V, T_W, Z_V, Z_W, Algebra.algebraMap_eq_smul_one, map_sub, map_smul]
  let e_W : W ≃L[ℝ] W :=
    ContinuousLinearEquiv.equivOfInverse T_W R_W
      (fun v ↦ by
        dsimp [R_W]
        rw [← h_inter_coe v, hRT (v : V), energyProjection_coe])
      (fun v ↦ by
        dsimp [R_W]
        rw [← h_inter_proj (R_V (v : V)), hTR (v : V), energyProjection_coe])
  exact ⟨e_W.toUnit, rfl⟩

omit [CompleteSpace V] in
/-- For any nonzero scalar `μ ≠ 0`, `μ` belongs to the spectrum of `extendedGalerkinOperator hB A W`
if and only if `μ` belongs to the spectrum of `discretizedPreconditionedOperator hB A W`
(`GNS_2021.tex:890-895`). -/
theorem mem_spectrum_extendedGalerkinOperator_iff {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V) (W : Submodule ℝ V) [CompleteSpace W]
    {μ : ℝ} (hμ0 : μ ≠ 0) :
    μ ∈ spectrum ℝ (extendedGalerkinOperator hB A W) ↔
      μ ∈ spectrum ℝ (discretizedPreconditionedOperator hB A W) := by
  refine ⟨fun hμ ↦ ?_,
    fun hμ ↦ spectrum_discretizedPreconditionedOperator_subset_extendedGalerkinOperator hB A W hμ⟩
  by_contra hnot
  apply hμ
  rw [spectrum.notMem_iff] at hnot
  rw [spectrum.mem_resolventSet_iff]
  set Z_V := extendedGalerkinOperator hB A W
  set Z_W := discretizedPreconditionedOperator hB A W
  set T_V := algebraMap ℝ (V →L[ℝ] V) μ - Z_V
  set T_W := algebraMap ℝ (W →L[ℝ] W) μ - Z_W
  obtain ⟨e, he⟩ := hnot
  let R_W : W →L[ℝ] W := ↑e⁻¹
  have hTR : ∀ v : W, T_W (R_W v) = v := fun v ↦ by
    have hmul : T_W * R_W = 1 := he ▸ e.mul_inv
    exact DFunLike.congr_fun hmul v
  have hRT : ∀ v : W, R_W (T_W v) = v := fun v ↦ by
    have hmul : R_W * T_W = 1 := he ▸ e.inv_mul
    exact DFunLike.congr_fun hmul v
  have h_inter_coe : ∀ v : W, T_V (v : V) = (T_W v : V) := fun v ↦ by
    simp [T_V, T_W, Z_V, Z_W, Algebra.algebraMap_eq_smul_one]
  have h_inter_proj : ∀ u : V, energyProjection hB W (T_V u) = T_W (energyProjection hB W u) :=
    fun u ↦ by
      simp [T_V, T_W, Z_V, Z_W, Algebra.algebraMap_eq_smul_one, map_sub, map_smul]
  have h_comm : ∀ v : W, Z_W (T_W v) = T_W (Z_W v) := fun v ↦ by
    simp [T_W, Algebra.algebraMap_eq_smul_one, map_sub, map_smul]
  let R_V : V →L[ℝ] V :=
    μ⁻¹ • ContinuousLinearMap.id ℝ V +
      μ⁻¹ • (W.subtypeL.comp (R_W.comp (Z_W.comp (energyProjection hB W))))
  let e_V : V ≃L[ℝ] V :=
    ContinuousLinearEquiv.equivOfInverse T_V R_V
      (fun u ↦ by
        simp only [R_V, add_apply, smul_apply, comp_apply, id_apply, Submodule.subtypeL_apply]
        rw [h_inter_proj u, h_comm, hRT (Z_W (energyProjection hB W u))]
        simp only [T_V, Z_V, Z_W, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, extendedGalerkinOperator_apply,
          smul_sub, smul_smul, inv_mul_cancel₀ hμ0, one_smul, sub_add_cancel])
      (fun u ↦ by
        simp only [R_V, add_apply, smul_apply, comp_apply, id_apply, Submodule.subtypeL_apply,
          map_add, map_smul]
        rw [h_inter_coe (R_W (Z_W (energyProjection hB W u))),
          hTR (Z_W (energyProjection hB W u))]
        simp only [T_V, Z_V, Z_W, sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, extendedGalerkinOperator_apply,
          smul_sub, smul_smul, inv_mul_cancel₀ hμ0, one_smul, sub_add_cancel])
  exact ⟨e_V.toUnit, rfl⟩

/-! ### 5. Céa's Lemma, Pointwise Convergence, and Spectral Approximation -/

omit [CompleteSpace V] in
/-- **Céa's Lemma** (`GNS_2021.tex:933-935, 1010-1033`): if `A` has coercivity constant `C > 0`
(`∀ u, C * ‖u‖ * ‖u‖ ≤ A u u`), then the `\mathcal{A}`-Galerkin projection
`w_W = energyProjection hA W w` satisfies
`‖w - w_W‖ ≤ (‖A‖ / C) * ‖w - v‖` for all `v ∈ W`. -/
theorem cea_lemma_bound {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    {C : ℝ} (hC : 0 < C) (hcoer : ∀ u : V, C * ‖u‖ * ‖u‖ ≤ A u u)
    (W : Submodule ℝ V) [CompleteSpace W] (w : V) (v : W) :
    ‖w - (energyProjection hA W w : V)‖ ≤ (‖A‖ / C) * ‖w - (v : V)‖ := by
  set w_W := energyProjection hA W w
  set e := w - (w_W : V)
  by_cases he : e = 0
  · rw [he, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg A) hC.le) (norm_nonneg _)
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
    have horth : A e ((w_W - v : W) : V) = 0 := energyProjection_sub_orthog hA W w (w_W - v)
    have hsplit : e = (w - (v : V)) - ((w_W - v : W) : V) := by
      simp [e]
    have hAe : A e e = A e (w - (v : V)) := by
      nth_rw 2 [hsplit]
      rw [map_sub, horth, sub_zero]
    have h1 : C * ‖e‖ * ‖e‖ ≤ ‖A‖ * ‖e‖ * ‖w - (v : V)‖ := by
      calc C * ‖e‖ * ‖e‖ ≤ A e e := hcoer e
        _ = A e (w - (v : V)) := hAe
        _ ≤ ‖A e (w - (v : V))‖ := le_abs_self _
        _ ≤ ‖A‖ * ‖e‖ * ‖w - (v : V)‖ := A.le_opNorm₂ e (w - (v : V))
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]
    nlinarith

omit [CompleteSpace V] in
/-- Infimum-distance form of Céa's lemma (`GNS_2021.tex:1032`):
`‖w - energyProjection hA W w‖ ≤ (‖A‖ / C) * Metric.infDist w W`. -/
theorem cea_lemma_infDist_bound {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    {C : ℝ} (hC : 0 < C) (hcoer : ∀ u : V, C * ‖u‖ * ‖u‖ ≤ A u u)
    (W : Submodule ℝ V) [CompleteSpace W] (w : V) :
    ‖w - (energyProjection hA W w : V)‖ ≤ (‖A‖ / C) * Metric.infDist w (W : Set V) := by
  by_cases hA0 : ‖A‖ = 0
  · have h0 := cea_lemma_bound hA hC hcoer W w 0
    rw [hA0, zero_div, zero_mul] at h0
    have heq : ‖w - (energyProjection hA W w : V)‖ = 0 :=
      le_antisymm h0 (norm_nonneg _)
    rw [heq, hA0, zero_div, zero_mul]
  · have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA0)
    have hratio : 0 < ‖A‖ / C := div_pos hA_pos hC
    rw [← div_le_iff₀' hratio, Metric.le_infDist ⟨0, W.zero_mem⟩]
    intro v hv
    rw [dist_eq_norm, div_le_iff₀' hratio]
    exact cea_lemma_bound hA hC hcoer W w ⟨v, hv⟩

omit [CompleteSpace V] in
/-- Norm bound on the Galerkin projection: if `A` has coercivity constant `C > 0`, then
`‖energyProjection hA W u‖ ≤ (‖A‖ / C) * ‖u‖`. -/
theorem norm_energyProjection_le {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    {C : ℝ} (hC : 0 < C) (hcoer : ∀ u : V, C * ‖u‖ * ‖u‖ ≤ A u u)
    (W : Submodule ℝ V) [CompleteSpace W] (u : V) :
    ‖(energyProjection hA W u : V)‖ ≤ (‖A‖ / C) * ‖u‖ := by
  set u_W := energyProjection hA W u
  by_cases hu : (u_W : V) = 0
  · rw [hu, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg A) hC.le) (norm_nonneg u)
  · have hpos : 0 < ‖(u_W : V)‖ := norm_pos_iff.mpr hu
    have h1 : C * ‖(u_W : V)‖ * ‖(u_W : V)‖ ≤ ‖A‖ * ‖u‖ * ‖(u_W : V)‖ := by
      calc C * ‖(u_W : V)‖ * ‖(u_W : V)‖ ≤ A (u_W : V) (u_W : V) := hcoer (u_W : V)
        _ = A u (u_W : V) := apply_energyProjection hA W u u_W
        _ ≤ ‖A u (u_W : V)‖ := le_abs_self _
        _ ≤ ‖A‖ * ‖u‖ * ‖(u_W : V)‖ := A.le_opNorm₂ u (u_W : V)
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]
    nlinarith

omit [CompleteSpace V] in
/-- Norm bound on `discretizedPreconditionedOperator`: if `B` has coercivity constant `C > 0`,
then `‖discretizedPreconditionedOperator hB A W v‖ ≤ (‖A‖ / C) * ‖v‖`. -/
theorem norm_discretizedPreconditionedOperator_le {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V)
    {C : ℝ} (hC : 0 < C) (hcoer : ∀ u : V, C * ‖u‖ * ‖u‖ ≤ B u u)
    (W : Submodule ℝ V) [CompleteSpace W] (v : W) :
    ‖(discretizedPreconditionedOperator hB A W v : V)‖ ≤ (‖A‖ / C) * ‖(v : V)‖ := by
  set z := discretizedPreconditionedOperator hB A W v
  by_cases hz : (z : V) = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (div_nonneg (norm_nonneg A) hC.le) (norm_nonneg _)
  · have hpos : 0 < ‖(z : V)‖ := norm_pos_iff.mpr hz
    have h1 : C * ‖(z : V)‖ * ‖(z : V)‖ ≤ ‖A‖ * ‖(v : V)‖ * ‖(z : V)‖ := by
      calc C * ‖(z : V)‖ * ‖(z : V)‖ ≤ B (z : V) (z : V) := hcoer (z : V)
        _ = A (v : V) (z : V) := apply_discretizedPreconditionedOperator hB A W v z
        _ ≤ ‖A (v : V) (z : V)‖ := le_abs_self _
        _ ≤ ‖A‖ * ‖(v : V)‖ * ‖(z : V)‖ := A.le_opNorm₂ (v : V) (z : V)
    rw [div_mul_eq_mul_div, le_div_iff₀ hC]
    nlinarith

omit [CompleteSpace V] in
/-- Uniform norm bound on the extended Galerkin operators `\mathcal{Z}_W` independent of the
subspace `W` (`GNS_2021.tex:1008-1009`): there exists `M > 0` depending only on `A` and `B`
such that `‖extendedGalerkinOperator hB A W u‖ ≤ M * ‖u‖` for all closed subspaces `W` and
`u ∈ V`. -/
theorem exists_norm_extendedGalerkinOperator_le {B : V →L[ℝ] StrongDual ℝ V}
    (hB : IsCoercive B) (A : V →L[ℝ] StrongDual ℝ V) :
    ∃ M > 0, ∀ (W : Submodule ℝ V) [CompleteSpace W] (u : V),
      ‖extendedGalerkinOperator hB A W u‖ ≤ M * ‖u‖ := by
  obtain ⟨C, hC, hcoer⟩ := id hB
  refine ⟨(‖A‖ / C) * (‖B‖ / C) + 1, by positivity, fun W _ u ↦ ?_⟩
  rw [extendedGalerkinOperator_apply]
  calc ‖(discretizedPreconditionedOperator hB A W (energyProjection hB W u) : V)‖
      ≤ (‖A‖ / C) * ‖(energyProjection hB W u : V)‖ :=
        norm_discretizedPreconditionedOperator_le hB A hC hcoer W (energyProjection hB W u)
    _ ≤ (‖A‖ / C) * ((‖B‖ / C) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (norm_energyProjection_le hB hC hcoer W u)
          (div_nonneg (norm_nonneg A) hC.le)
    _ ≤ ((‖A‖ / C) * (‖B‖ / C) + 1) * ‖u‖ := by nlinarith [norm_nonneg u]

omit [CompleteSpace V] in
/-- Under `SubspaceApproximationProperty V_n`, the Galerkin projections
`energyProjection hA (V_n n) w` converge to `w` in norm (Eq. (39)). -/
theorem energyProjection_tendsto_self {A : V →L[ℝ] StrongDual ℝ V} (hA : IsCoercive A)
    {V_n : ℕ → Submodule ℝ V} [∀ n, CompleteSpace (V_n n)]
    (happrox : SubspaceApproximationProperty V_n) (w : V) :
    Tendsto (fun n ↦ ‖w - (energyProjection hA (V_n n) w : V)‖) atTop (𝓝 0) := by
  obtain ⟨C, hC, hcoer⟩ := id hA
  have hlim : Tendsto (fun n ↦ (‖A‖ / C) * Metric.infDist w (V_n n : Set V)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (happrox w).const_mul (‖A‖ / C)
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ cea_lemma_infDist_bound hA hC hcoer (V_n n) w) hlim

/-- Galerkin factorization identity (`GNS_2021.tex:930-994`): for any `w ∈ V`, the action of
`discretizedPreconditionedOperator hB A W` on the `\mathcal{A}`-Galerkin projection
`energyProjection hA W w` equals the `\mathcal{B}`-Galerkin projection of the exact
preconditioned image `preconditionedOperator hB A w`. -/
theorem discretizedPreconditionedOperator_energyProjection_eq
    {B A : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hA : IsCoercive A)
    (W : Submodule ℝ V) [CompleteSpace W] (w : V) :
    discretizedPreconditionedOperator hB A W (energyProjection hA W w) =
      energyProjection hB W (preconditionedOperator hB A w) := by
  apply eq_energyProjection hB W
  intro v
  rw [apply_discretizedPreconditionedOperator, apply_energyProjection,
    apply_preconditionedOperator]

/-- Extended Galerkin operator identity (`GNS_2021.tex:994`):
`\mathcal{Z}_n w_n = \Pi_{\mathcal{B}}^n \mathcal{Z} w` where `w_n = \Pi_{\mathcal{A}}^n w`. -/
theorem extendedGalerkinOperator_energyProjection_eq
    {B A : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hA : IsCoercive A)
    (W : Submodule ℝ V) [CompleteSpace W] (w : V) :
    extendedGalerkinOperator hB A W (energyProjection hA W w : V) =
      (energyProjection hB W (preconditionedOperator hB A w) : V) := by
  rw [extendedGalerkinOperator_coe,
    discretizedPreconditionedOperator_energyProjection_eq hB hA W w]

/-- **Theorem 4.2** (norm convergence form):
Under the subspace approximation property Eq. (33), for every `w ∈ V`,
`\lim_{n \to \infty} \|\mathcal{Z} w - \mathcal{Z}_n w\|_V = 0`. -/
theorem tendsto_norm_preconditionedOperator_sub_extendedGalerkinOperator
    {B A : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hA : IsCoercive A)
    {V_n : ℕ → Submodule ℝ V} [∀ n, CompleteSpace (V_n n)]
    (happrox : SubspaceApproximationProperty V_n) (w : V) :
    Tendsto
      (fun n ↦ ‖preconditionedOperator hB A w - extendedGalerkinOperator hB A (V_n n) w‖)
      atTop (𝓝 0) := by
  set Z := preconditionedOperator hB A
  obtain ⟨M, _, hM⟩ := exists_norm_extendedGalerkinOperator_le hB A
  have hlim1 :
      Tendsto (fun n ↦ ‖Z w - (energyProjection hB (V_n n) (Z w) : V)‖) atTop (𝓝 0) :=
    energyProjection_tendsto_self hB happrox (Z w)
  have hlim2 :
      Tendsto (fun n ↦ M * ‖w - (energyProjection hA (V_n n) w : V)‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (energyProjection_tendsto_self hA happrox w).const_mul M
  have hlim : Tendsto
      (fun n ↦ ‖Z w - (energyProjection hB (V_n n) (Z w) : V)‖ +
        M * ‖w - (energyProjection hA (V_n n) w : V)‖)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hlim1.add hlim2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  set w_n := (energyProjection hA (V_n n) w : V)
  set Z_n := extendedGalerkinOperator hB A (V_n n)
  have hsplit : Z w - Z_n w =
      (Z w - (energyProjection hB (V_n n) (Z w) : V)) + Z_n (w_n - w) := by
    rw [← extendedGalerkinOperator_energyProjection_eq hB hA (V_n n) w, map_sub]
    abel
  rw [hsplit]
  calc ‖(Z w - (energyProjection hB (V_n n) (Z w) : V)) + Z_n (w_n - w)‖
      ≤ ‖Z w - (energyProjection hB (V_n n) (Z w) : V)‖ + ‖Z_n (w_n - w)‖ :=
        norm_add_le _ _
    _ ≤ ‖Z w - (energyProjection hB (V_n n) (Z w) : V)‖ + M * ‖w - w_n‖ := by
        gcongr
        rw [norm_sub_rev w w_n]
        exact hM (V_n n) (w_n - w)

/-- **Theorem 4.2**:
Let `\mathcal{A}, \mathcal{B} : V \to V^\#` be bounded, coercive, and self-adjoint with respect
to the duality pairing, and let `\{V_n\}_{n=1}^\infty` be a sequence of closed subspaces of `V`
satisfying the approximation property Eq. (33). Then
`\mathcal{Z} = \mathcal{B}^{-1}\mathcal{A}` and the extended Galerkin operators
`\mathcal{Z}_n = \mathcal{B}_n^{-1}\mathcal{A}_n \Pi_{\mathcal{B}}^n : V \to V` are self-adjoint
in the `\mathcal{B}`-energy inner product and `\mathcal{Z}_n` converges pointwise on `V` to
`\mathcal{Z}`. -/
theorem pointwise_convergence_extendedGalerkinOperator
    {B A : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hA : IsCoercive A)
    (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    {V_n : ℕ → Submodule ℝ V} [∀ n, CompleteSpace (V_n n)]
    (happrox : SubspaceApproximationProperty V_n) :
    IsSelfAdjoint (toEnergyOperator hB hBsym (preconditionedOperator hB A)) ∧
      (∀ n, IsSelfAdjoint
        (toEnergyOperator hB hBsym (extendedGalerkinOperator hB A (V_n n)))) ∧
      ConvergesPointwise (fun n ↦ extendedGalerkinOperator hB A (V_n n))
        (preconditionedOperator hB A) := by
  refine ⟨isSelfAdjoint_toEnergyOperator_preconditionedOperator hB hBsym hAsym,
    fun n ↦ (isSelfAdjoint_toEnergyOperator_iff hB hBsym _).mpr
      (extendedGalerkinOperator_symm hB hBsym hAsym (V_n n)), ?_⟩
  rw [convergesPointwise_iff_norm_tendsto_zero]
  exact tendsto_norm_preconditionedOperator_sub_extendedGalerkinOperator hB hA happrox

/-- **Corollary 4.3** (subspace operator form):
Under the assumptions of Theorem 4.2, for any `\mu \in \sigma(\mathcal{B}^{-1}\mathcal{A})` and
any `\varepsilon > 0`, there exist `n \in \mathbb{N}` and
`\mu_* \in \sigma(\mathcal{B}_n^{-1}\mathcal{A}_n)` such that `|\mu - \mu_*| < \varepsilon`. -/
theorem spectral_approximation_galerkin_subspaces
    {B A : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hA : IsCoercive A)
    (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    {V_n : ℕ → Submodule ℝ V} [∀ n, CompleteSpace (V_n n)]
    (happrox : SubspaceApproximationProperty V_n)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (preconditionedOperator hB A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ μ_star ∈ spectrum ℝ (discretizedPreconditionedOperator hB A (V_n n)),
      |μ - μ_star| < ε := by
  set Z := preconditionedOperator hB A
  set Z_n := fun n ↦ extendedGalerkinOperator hB A (V_n n)
  have hμ0 : μ ≠ 0 := fun h0 ↦
    spectrum.zero_notMem ℝ (isUnit_preconditionedOperator hB hA) (h0 ▸ hμ)
  have hε' : 0 < min ε (|μ| / 2) := lt_min hε (half_pos (abs_pos.mpr hμ0))
  obtain ⟨hZ_sa, hZn_sa, hconv_V⟩ :=
    pointwise_convergence_extendedGalerkinOperator hB hA hBsym hAsym happrox
  have hconv_E : ConvergesPointwise (fun n ↦ toEnergyOperator hB hBsym (Z_n n))
      (toEnergyOperator hB hBsym Z) := by
    rw [convergesPointwise_iff]
    intro x
    have hx := (convergesPointwise_iff Z_n Z).mp hconv_V ((toEnergySpace hB hBsym).symm x)
    simpa only [toEnergyOperator_apply, Function.comp_def] using
      (toEnergySpace hB hBsym).continuous.continuousAt.tendsto.comp hx
  have hμ_E : μ ∈ spectrum ℝ (toEnergyOperator hB hBsym Z) := by
    rwa [spectrum_toEnergyOperator]
  obtain ⟨n, μ_star, hμ_star_E, hdist⟩ :=
    kato_chatelin_spectrum_approximation_ball hZ_sa hZn_sa hconv_E hμ_E hε'
  rw [spectrum_toEnergyOperator] at hμ_star_E
  have hμ_star_ne : μ_star ≠ 0 := by
    intro h0
    have hlt : |μ - μ_star| < |μ| / 2 := hdist.trans_le (min_le_right _ _)
    rw [h0, sub_zero] at hlt
    linarith [abs_pos.mpr hμ0]
  have hμ_star_W : μ_star ∈ spectrum ℝ (discretizedPreconditionedOperator hB A (V_n n)) :=
    (mem_spectrum_extendedGalerkinOperator_iff hB A (V_n n) hμ_star_ne).mp hμ_star_E
  exact ⟨n, μ_star, hμ_star_W, hdist.trans_le (min_le_left _ _)⟩

/-- **Corollary 4.3** (matrix eigenvalue form):
Let `V_n \subset V` be finite-dimensional subspaces with bases `\Phi_n` satisfying the subspace
approximation property Eq. (33). Then any point
`\mu \in \sigma(\mathcal{B}^{-1}\mathcal{A})` is approximated to arbitrary accuracy
`\varepsilon > 0` by an eigenvalue `\mu_*` of the preconditioned Galerkin matrix
`\mathbf{B}_n^{-1}\mathbf{A}_n`. -/
theorem spectral_approximation_by_preconditioned_matrices
    {B A : V →L[ℝ] StrongDual ℝ V} (hB : IsCoercive B) (hA : IsCoercive A)
    (hBsym : IsDualitySelfAdjoint B) (hAsym : IsDualitySelfAdjoint A)
    {d : ℕ → ℕ} {V_n : ℕ → Submodule ℝ V}
    (Φ : ∀ n, Module.Basis (Fin (d n)) ℝ (V_n n))
    (happrox : SubspaceApproximationProperty V_n)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (preconditionedOperator hB A))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∃ μ_star : ℝ, ∃ c : Fin (d n) → ℝ, c ≠ 0 ∧
      ((galerkinMatrix B (fun i ↦ (Φ n i : V)))⁻¹ *
        galerkinMatrix A (fun i ↦ (Φ n i : V))) *ᵥ c = μ_star • c ∧
      |μ - μ_star| < ε := by
  have hcomp : ∀ n, CompleteSpace (V_n n) := fun n ↦ by
    have : FiniteDimensional ℝ (V_n n) := Module.Finite.of_basis (Φ n)
    infer_instance
  obtain ⟨n, μ_star, hμ_star, hdist⟩ :=
    spectral_approximation_galerkin_subspaces hB hA hBsym hAsym happrox hμ hε
  obtain ⟨c, hc_ne, hc_eig⟩ :=
    (mem_spectrum_discretizedPreconditionedOperator_iff_matrix_eigenvalue
      hB hBsym A (V_n n) (Φ n) μ_star).mp hμ_star
  exact ⟨n, μ_star, c, hc_ne, hc_eig, hdist⟩

/-! ### 6. Section 2 Spectrum Approximation for Laplacian Preconditioning (Theorem 2.3) -/

/-- The abstract Galerkin matrix `galerkinMatrix (scalarEllipticOperator Ω k) ϕ` coincides with the
concrete elliptic stiffness matrix `ellipticStiffnessMatrix Ω k ϕ` for any continuous coefficient
`k` on `\overline{\Omega}`. -/
theorem galerkinMatrix_scalarEllipticOperator_eq_ellipticStiffnessMatrix
    {Ω : Opens EuclideanPlane} {k : EuclideanPlane → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    (hk_cont : ContinuousOn k (closure (Ω : Set EuclideanPlane)))
    {n : ℕ} (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    galerkinMatrix (scalarEllipticOperator Ω k) ϕ = ellipticStiffnessMatrix Ω k ϕ := by
  ext i j
  rw [galerkinMatrix_apply, scalarEllipticOperator_apply_of_continuousOn hΩ hk_cont,
    scalarEllipticPairing_apply, ellipticStiffnessMatrix_apply]

/-- The abstract Galerkin matrix `galerkinMatrix (laplacianOperator Ω) ϕ` coincides with the
concrete Laplacian stiffness matrix `laplacianStiffnessMatrix Ω ϕ`. -/
theorem galerkinMatrix_laplacianOperator_eq_laplacianStiffnessMatrix
    (Ω : Opens EuclideanPlane) {n : ℕ} (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    galerkinMatrix (laplacianOperator Ω) ϕ = laplacianStiffnessMatrix Ω ϕ := by
  ext i j
  rw [galerkinMatrix_apply, laplacianOperator_apply, scalarEllipticPairing_apply,
    laplacianStiffnessMatrix_apply]
  simp only [one_mul]

/-- Every spectral point `\mu \in \sigma(\mathcal{L}^{-1}\mathcal{A})` of the Laplacian-
preconditioned elliptic operator on a bounded connected open domain `\Omega \subset \mathbb{R}^2`
is attained as `\mu = k(y)` for some point `y \in \overline{\Omega}` (`GNS_2021.tex:272-274`). -/
theorem exists_mem_closure_eq_of_mem_spectrum_laplacian_preconditioning
    {Ω : Opens EuclideanPlane} {k : EuclideanPlane → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    (hΩ_conn : IsConnected (Ω : Set EuclideanPlane))
    (hk_cont : ContinuousOn k (closure (Ω : Set EuclideanPlane)))
    (hL : IsCoercive (scalarEllipticOperator Ω (fun _ ↦ 1)))
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (preconditionedEllipticOperator Ω k (fun _ ↦ 1) hL)) :
    ∃ y ∈ closure (Ω : Set EuclideanPlane), k y = μ := by
  rw [laplacian_preconditioning_operator_spectrum hΩ hΩ_conn hk_cont hL] at hμ
  let I := k '' closure (Ω : Set EuclideanPlane)
  have hcomp : IsCompact I := hΩ.isCompact_closure.image_of_continuousOn hk_cont
  have hconn : IsConnected I := hΩ_conn.closure.image k hk_cont
  exact hconn.isPreconnected.Icc_subset
    (hcomp.sInf_mem hconn.nonempty) (hcomp.sSup_mem hconn.nonempty) hμ

/-- Quantitative Taylor approximation of a spectral point
`\mu \in \sigma(\mathcal{L}^{-1}\mathcal{A})` by a localized eigenvalue `\lambda_{\pi(j)}` of
`\mathbf{L}_n^{-1}\mathbf{A}_n` when `\mu = k(y)` with `y \in \mathcal{T}_j`
(Eqs. (11)–(12)). -/
theorem laplacian_preconditioned_spectrum_point_taylor_bound
    {Ω : Opens EuclideanPlane} {k : EuclideanPlane → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    (hΩ_conn : IsConnected (Ω : Set EuclideanPlane))
    (hk_cont : ContinuousOn k (closure (Ω : Set EuclideanPlane)))
    (hL : IsCoercive (scalarEllipticOperator Ω (fun _ ↦ 1)))
    {n : ℕ} {T : Fin n → Set EuclideanPlane}
    (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (hT_ne : ∀ j : Fin n, (T j).Nonempty)
    (hT_conv : ∀ j : Fin n, Convex ℝ (T j))
    (hT_bdd : ∀ j : Fin n, Bornology.IsBounded (T j))
    (hT_sub : ∀ j : Fin n, T j ⊆ closure (Ω : Set EuclideanPlane))
    (hT_cover : closure (Ω : Set EuclideanPlane) ⊆ ⋃ j : Fin n, T j)
    {M₂ : ℝ} (hk_c2 : ∀ j : Fin n, ∀ x ∈ T j, ContDiffAt ℝ 2 k x)
    (hk_d2_bdd : ∀ j : Fin n, ∀ x ∈ T j, ‖fderiv ℝ (fderiv ℝ k) x‖ ≤ M₂)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (hL_mat : (laplacianStiffnessMatrix Ω ϕ).PosDef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (preconditionedEllipticOperator Ω k (fun _ ↦ 1) hL)) :
    ∃ (π : Equiv.Perm (Fin n)) (j : Fin n) (y : EuclideanPlane),
      y ∈ T j ∧ y ∈ closure (Ω : Set EuclideanPlane) ∧ k y = μ ∧
      |preconditionedMatrixEigenvalues Ω (fun _ ↦ 1) k ϕ hL_mat (π j) - μ| ≤
        sSup ((fun x ↦ |k x - k y|) '' T j) ∧
      sSup ((fun x ↦ |k x - k y|) '' T j) ≤
        Metric.diam (T j) * ‖fderiv ℝ k y‖ +
          (1 / 2 : ℝ) * (Metric.diam (T j)) ^ 2 *
            sSup ((fun x ↦ ‖fderiv ℝ (fderiv ℝ k) x‖) '' T j) := by
  obtain ⟨y, hy_cl, hky⟩ :=
    exists_mem_closure_eq_of_mem_spectrum_laplacian_preconditioning hΩ hΩ_conn hk_cont hL hμ
  obtain ⟨j, hy_Tj⟩ := Set.mem_iUnion.mp (hT_cover hy_cl)
  have hk_bdd_cl : BddAbove ((fun x ↦ |k x|) '' closure (Ω : Set EuclideanPlane)) :=
    (hΩ.isCompact_closure.image_of_continuousOn hk_cont.abs).bddAbove
  let Mk := sSup ((fun x ↦ |k x|) '' closure (Ω : Set EuclideanPlane))
  have hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ i : Fin n, T i, |k x| ≤ Mk := by
    intro x hx
    have hx_cl : x ∈ closure (Ω : Set EuclideanPlane) := by
      rcases hx with hxΩ | hxT
      · exact subset_closure hxΩ
      · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxT
        exact hT_sub i hxi
    exact le_csSup hk_bdd_cl ⟨x, hx_cl, rfl⟩
  obtain ⟨π, hπ⟩ := laplacian_preconditioned_matrix_eigenvalue_localization Ω hT_meas hT_ne
    (aestronglyMeasurable_of_continuousOn hk_cont) hk_bound ϕ hT_supp hL_mat
  refine ⟨π, j, y, hy_Tj, hy_cl, hky, ?_, ?_⟩
  · have h_osc_bdd : BddAbove ((fun x ↦ |k x - k y|) '' T j) := by
      refine ⟨Mk + |k y|, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hkx : |k x| ≤ Mk := le_csSup hk_bdd_cl ⟨x, hT_sub j hx, rfl⟩
      exact (abs_sub _ _).trans (add_le_add hkx le_rfl)
    have hlow : k y - sSup ((fun x ↦ |k x - k y|) '' T j) ≤ sInf (k '' T j) := by
      refine le_csInf ⟨k y, y, hy_Tj, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : |k x - k y| ≤ sSup ((fun x ↦ |k x - k y|) '' T j) :=
        le_csSup h_osc_bdd ⟨x, hx, rfl⟩
      linarith [(abs_le.mp h1).1]
    have hhigh : sSup (k '' T j) ≤ k y + sSup ((fun x ↦ |k x - k y|) '' T j) := by
      refine csSup_le ⟨k y, y, hy_Tj, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have h1 : |k x - k y| ≤ sSup ((fun x ↦ |k x - k y|) '' T j) :=
        le_csSup h_osc_bdd ⟨x, hx, rfl⟩
      linarith [(abs_le.mp h1).2]
    rcases hπ j with ⟨hπ_low, hπ_high⟩
    rw [← hky, abs_le]
    constructor <;> linarith
  · exact second_order_taylor_bound_on_convex (hT_conv j) (hT_bdd j) hy_Tj
      (hk_c2 j) (hk_d2_bdd j)

/-- **Theorem 2.3**:
Let `\Omega \subset \mathbb{R}^2` be a bounded connected open domain and `k` be continuous on
`\overline{\Omega}`. Consider a sequence of Galerkin discretizations with basis functions
`\phi_1^{(n)}, \dots, \phi_{d_n}^{(n)} \in H_0^1(\Omega)` whose supports
`\mathcal{T}_j^{(n)} \subseteq \overline{\Omega}` cover `\overline{\Omega}` and whose maximal
support diameter `h_{\max}^{(n)}` converges to `0` as `n \to \infty`. Then any point
`\mu \in \sigma(\mathcal{L}^{-1}\mathcal{A})` is approximated to arbitrary accuracy
`\varepsilon > 0` by an eigenvalue of `\mathbf{L}_n^{-1}\mathbf{A}_n` for all sufficiently large
`n`. -/
theorem spectrum_approximation_laplacian_preconditioning
    {Ω : Opens EuclideanPlane} {k : EuclideanPlane → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    (hΩ_conn : IsConnected (Ω : Set EuclideanPlane))
    (hk_cont : ContinuousOn k (closure (Ω : Set EuclideanPlane)))
    (hL : IsCoercive (scalarEllipticOperator Ω (fun _ ↦ 1)))
    {d : ℕ → ℕ} {T : ∀ n, Fin (d n) → Set EuclideanPlane}
    (hT_meas : ∀ n (j : Fin (d n)), MeasurableSet (T n j))
    (hT_ne : ∀ n (j : Fin (d n)), (T n j).Nonempty)
    (hT_bdd : ∀ n (j : Fin (d n)), Bornology.IsBounded (T n j))
    (hT_sub : ∀ n (j : Fin (d n)), T n j ⊆ closure (Ω : Set EuclideanPlane))
    (hT_cover : ∀ n, closure (Ω : Set EuclideanPlane) ⊆ ⋃ j : Fin (d n), T n j)
    {h_max : ℕ → ℝ} (hh_lim : Tendsto h_max atTop (𝓝 0))
    (hh_diam : ∀ n (j : Fin (d n)), Metric.diam (T n j) ≤ h_max n)
    (ϕ : ∀ n, Fin (d n) → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ n (j : Fin (d n)), ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T n j → TauCeti.W1p.gradient (ϕ n j : TauCeti.W1p volume Ω 2) x = 0)
    (hL_mat : ∀ n, (laplacianStiffnessMatrix Ω (ϕ n)).PosDef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (preconditionedEllipticOperator Ω k (fun _ ↦ 1) hL))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ i : Fin (d n),
      |preconditionedMatrixEigenvalues Ω (fun _ ↦ 1) k (ϕ n) (hL_mat n) i - μ| < ε := by
  obtain ⟨y, hy_cl, hky⟩ :=
    exists_mem_closure_eq_of_mem_spectrum_laplacian_preconditioning hΩ hΩ_conn hk_cont hL hμ
  have hk_unif : UniformContinuousOn k (closure (Ω : Set EuclideanPlane)) :=
    hΩ.isCompact_closure.uniformContinuousOn_of_continuous hk_cont
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp hk_unif (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ :=
    (Metric.tendsto_atTop.mp hh_lim δ hδ_pos)
  have hk_bdd_cl : BddAbove ((fun x ↦ |k x|) '' closure (Ω : Set EuclideanPlane)) :=
    (hΩ.isCompact_closure.image_of_continuousOn hk_cont.abs).bddAbove
  let Mk := sSup ((fun x ↦ |k x|) '' closure (Ω : Set EuclideanPlane))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin (d n), T n j, |k x| ≤ Mk := by
    intro x hx
    have hx_cl : x ∈ closure (Ω : Set EuclideanPlane) := by
      rcases hx with hxΩ | hxT
      · exact subset_closure hxΩ
      · obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxT
        exact hT_sub n j hxj
    exact le_csSup hk_bdd_cl ⟨x, hx_cl, rfl⟩
  obtain ⟨π, hπ⟩ := laplacian_preconditioned_matrix_eigenvalue_localization Ω
    (hT_meas n) (hT_ne n) (aestronglyMeasurable_of_continuousOn hk_cont)
    hk_bound (ϕ n) (hT_supp n) (hL_mat n)
  obtain ⟨j, hy_Tj⟩ := Set.mem_iUnion.mp (hT_cover n hy_cl)
  refine ⟨π j, ?_⟩
  have hh_lt : h_max n < δ := by
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero] at h1
    exact (le_abs_self _).trans_lt h1
  have hpt : ∀ x ∈ T n j, |k x - μ| ≤ ε / 2 := by
    intro x hx
    have hdist : dist x y < δ :=
      (Metric.dist_le_diam_of_mem (hT_bdd n j) hx hy_Tj).trans_lt
        ((hh_diam n j).trans_lt hh_lt)
    have hkx := hδ x (hT_sub n j hx) y hy_cl hdist
    rw [Real.dist_eq, hky] at hkx
    exact hkx.le
  have hlow : μ - ε / 2 ≤ sInf (k '' T n j) := by
    refine le_csInf ⟨k y, y, hy_Tj, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_le.mp (hpt x hx)).1]
  have hhigh : sSup (k '' T n j) ≤ μ + ε / 2 := by
    refine csSup_le ⟨k y, y, hy_Tj, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [(abs_le.mp (hpt x hx)).2]
  rcases hπ j with ⟨hπ_low, hπ_high⟩
  have habs : |preconditionedMatrixEigenvalues Ω (fun _ ↦ 1) k (ϕ n) (hL_mat n) (π j) - μ| ≤
      ε / 2 := by
    rw [abs_le]
    constructor <;> linarith
  exact habs.trans_lt (half_lt_self hε)

/-- **Theorem 2.3** for a twice continuously differentiable uniformly positive scalar coefficient
`k \in C^2(\overline{\Omega})`: -/
theorem spectrum_approximation_laplacian_preconditioning_c2
    {Ω : Opens EuclideanPlane} {k : EuclideanPlane → ℝ}
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    (hΩ_conn : IsConnected (Ω : Set EuclideanPlane))
    (hk_c2 : ContDiffOn ℝ 2 k (closure (Ω : Set EuclideanPlane)))
    (hk_pos : IsUniformlyPositiveOn k (closure (Ω : Set EuclideanPlane)))
    (hL : IsCoercive (scalarEllipticOperator Ω (fun _ ↦ 1)))
    {d : ℕ → ℕ} {T : ∀ n, Fin (d n) → Set EuclideanPlane}
    (hT_meas : ∀ n (j : Fin (d n)), MeasurableSet (T n j))
    (hT_ne : ∀ n (j : Fin (d n)), (T n j).Nonempty)
    (hT_bdd : ∀ n (j : Fin (d n)), Bornology.IsBounded (T n j))
    (hT_sub : ∀ n (j : Fin (d n)), T n j ⊆ closure (Ω : Set EuclideanPlane))
    (hT_cover : ∀ n, closure (Ω : Set EuclideanPlane) ⊆ ⋃ j : Fin (d n), T n j)
    {h_max : ℕ → ℝ} (hh_lim : Tendsto h_max atTop (𝓝 0))
    (hh_diam : ∀ n (j : Fin (d n)), Metric.diam (T n j) ≤ h_max n)
    (ϕ : ∀ n, Fin (d n) → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ n (j : Fin (d n)), ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T n j → TauCeti.W1p.gradient (ϕ n j : TauCeti.W1p volume Ω 2) x = 0)
    (hL_mat : ∀ n, (laplacianStiffnessMatrix Ω (ϕ n)).PosDef)
    {μ : ℝ} (hμ : μ ∈ spectrum ℝ (preconditionedEllipticOperator Ω k (fun _ ↦ 1) hL))
    {ε : ℝ} (hε : 0 < ε) :
    0 < μ ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ i : Fin (d n),
      |preconditionedMatrixEigenvalues Ω (fun _ ↦ 1) k (ϕ n) (hL_mat n) i - μ| < ε := by
  obtain ⟨y, hy_cl, hky⟩ :=
    exists_mem_closure_eq_of_mem_spectrum_laplacian_preconditioning
      hΩ hΩ_conn hk_c2.continuousOn hL hμ
  obtain ⟨ck, hck_pos, hck⟩ := (isUniformlyPositiveOn_iff k _).mp hk_pos
  have hμ_pos : 0 < μ := hky ▸ lt_of_lt_of_le hck_pos (hck y hy_cl)
  exact ⟨hμ_pos, spectrum_approximation_laplacian_preconditioning hΩ hΩ_conn hk_c2.continuousOn hL
    hT_meas hT_ne hT_bdd hT_sub hT_cover hh_lim hh_diam ϕ hT_supp hL_mat hμ hε⟩

end Papers.arxiv_2103_00849

end
