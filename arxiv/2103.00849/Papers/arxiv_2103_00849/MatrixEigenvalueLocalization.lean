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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Combinatorics.Hall.Finite
public import TauCeti.Analysis.Sobolev.Poincare.W1p0
public import TauCeti.Analysis.Sobolev.W1p.Zero
public import PaperLib.Analysis.Matrix.AscendingWeyl
public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix

/-!
# Eigenvalue Localization for Preconditioned Galerkin Stiffness Matrices

This module formalizes the finite-dimensional matrix eigenvalue localization theory of
Tomáš Gergelits, Bjørn Fredrik Nielsen, and Zdeněk Strakoš, *Numerical approximation of the
spectrum of self-adjoint continuously invertible operators* (`arXiv:2103.00849v1`):

- **Galerkin finite element stiffness matrices** (Eqs. (5)–(7)): `ellipticStiffnessMatrix`
  ($\mathbf{A}_n, \mathbf{B}_n$) and `laplacianStiffnessMatrix` ($\mathbf{L}_n$) on
  $H_0^1(\Omega)$ (`TauCeti.W1p0 MeasureTheory.volume Ω 2`), their symmetry, quadratic form
  identity, positive definiteness on bounded domains under linearly independent basis functions and
  uniformly positive bounded measurable coefficients, and the ascending eigenvalues
  $0 < \lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ (`preconditionedMatrixEigenvalues`) of the
  preconditioned matrix $\mathbf{B}_n^{-1}\mathbf{A}_n$ via the similarity transformation
  $\mathbf{B}_n^{-1/2}\mathbf{A}_n\mathbf{B}_n^{-1/2}$ (`preconditionedSymmetrizedMatrix`).
- **Local coefficient perturbation and Lemma 3.4** (Eqs. (26)–(30)): union of basis supports
  `supportUnion` ($\mathcal{T}_{\mathcal{J}}$), locally perturbed coefficient `perturbedCoeff`
  ($\tilde{k}_{\mathcal{J}}$), column invariance
  $\tilde{\mathbf{A}}_{\mathcal{J}, n}\mathbf{e}_j = K\mathbf{B}_n\mathbf{e}_j$ for $j \in
  \mathcal{J}$, Rayleigh quotient bound on $\mathbf{B}_n^{-1}(\mathbf{A}_n -
  \tilde{\mathbf{A}}_{\mathcal{J}, n})$, Weyl perturbation eigenvalue count, and
  `eigenvalue_count_in_support_union_interval`.
- **Hall's Marriage Theorem reduction, Theorem 3.2, Theorem 2.2, and Corollary 3.3**
  (Eqs. (10), (14), (15), (16)): interval-hull strong induction establishing Hall's marriage
  condition (`hall_condition_of_interval_hull_count`), one-to-one eigenvalue localization to
  individual basis supports (`preconditioned_matrix_eigenvalue_localization` and
  `laplacian_preconditioned_matrix_eigenvalue_localization`), and first- and second-order Taylor
  nodal value pairing bounds (`eigenvalue_nodal_value_pairing_loose` and
  `eigenvalue_nodal_value_pairing_taylor`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2103_00849

open MeasureTheory TopologicalSpace
open scoped BigOperators InnerProductSpace Matrix MatrixOrder

/-- Two-dimensional Euclidean space $\mathbb{R}^2$ hosting the bounded open domain $\Omega$. -/
abbrev EuclideanPlane := EuclideanSpace ℝ (Fin 2)

attribute [local instance]
  TauCeti.W1p0.instNormedAddCommGroup
  TauCeti.W1p0.instInnerProductSpace

/-! ### 1. Galerkin Stiffness Matrices and Preconditioned Matrix Eigenvalues -/

/-- The Galerkin finite element stiffness matrix $[\mathbf{A}_n]_{ij} =
\int_\Omega k(x)\,\nabla\phi_j(x)\cdot\nabla\phi_i(x)\,dx$ (Eqs. (6)–(7)) associated with a
scalar coefficient $k : \mathbb{R}^2 \to \mathbb{R}$ and basis functions
$\phi_1, \dots, \phi_n \in H_0^1(\Omega)$. -/
noncomputable def ellipticStiffnessMatrix (Ω : Opens EuclideanPlane)
    (k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ x in (Ω : Set EuclideanPlane),
      k x * ⟪TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x,
        TauCeti.W1p.gradient (ϕ i : TauCeti.W1p volume Ω 2) x⟫_ℝ

theorem ellipticStiffnessMatrix_def (Ω : Opens EuclideanPlane)
    (k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    ellipticStiffnessMatrix Ω k ϕ = Matrix.of fun i j ↦
      ∫ x in (Ω : Set EuclideanPlane),
        k x * ⟪TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (ϕ i : TauCeti.W1p volume Ω 2) x⟫_ℝ := by rfl

@[simp]
theorem ellipticStiffnessMatrix_apply (Ω : Opens EuclideanPlane)
    (k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) (i j : Fin n) :
    ellipticStiffnessMatrix Ω k ϕ i j =
      ∫ x in (Ω : Set EuclideanPlane),
        k x * ⟪TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (ϕ i : TauCeti.W1p volume Ω 2) x⟫_ℝ := by rfl

/-- The Galerkin stiffness matrix $\mathbf{A}_n$ is symmetric. -/
theorem isSymm_ellipticStiffnessMatrix (Ω : Opens EuclideanPlane)
    (k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    (ellipticStiffnessMatrix Ω k ϕ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, ellipticStiffnessMatrix_apply, real_inner_comm]

/-- The Galerkin stiffness matrix $\mathbf{A}_n$ is Hermitian over $\mathbb{R}$. -/
theorem isHermitian_ellipticStiffnessMatrix (Ω : Opens EuclideanPlane)
    (k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    (ellipticStiffnessMatrix Ω k ϕ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_ellipticStiffnessMatrix Ω k ϕ

/-- The Laplacian Galerkin stiffness matrix $[\mathbf{L}_n]_{ij} =
\int_\Omega \nabla\phi_j(x)\cdot\nabla\phi_i(x)\,dx$ (`GNS_2021.tex:155, 200-201, 234-235`),
obtained from `ellipticStiffnessMatrix` with unit coefficient $g(x) = 1$. -/
@[expose]
noncomputable def laplacianStiffnessMatrix (Ω : Opens EuclideanPlane) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) : Matrix (Fin n) (Fin n) ℝ :=
  ellipticStiffnessMatrix Ω (fun _ ↦ 1) ϕ

theorem laplacianStiffnessMatrix_def (Ω : Opens EuclideanPlane) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    laplacianStiffnessMatrix Ω ϕ = ellipticStiffnessMatrix Ω (fun _ ↦ 1) ϕ := by rfl

@[simp]
theorem laplacianStiffnessMatrix_apply (Ω : Opens EuclideanPlane) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) (i j : Fin n) :
    laplacianStiffnessMatrix Ω ϕ i j =
      ∫ x in (Ω : Set EuclideanPlane),
        ⟪TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x,
          TauCeti.W1p.gradient (ϕ i : TauCeti.W1p volume Ω 2) x⟫_ℝ := by
  simp [laplacianStiffnessMatrix_def]

theorem isSymm_laplacianStiffnessMatrix (Ω : Opens EuclideanPlane) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    (laplacianStiffnessMatrix Ω ϕ).IsSymm :=
  isSymm_ellipticStiffnessMatrix Ω (fun _ ↦ 1) ϕ

theorem isHermitian_laplacianStiffnessMatrix (Ω : Opens EuclideanPlane) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    (laplacianStiffnessMatrix Ω ϕ).IsHermitian :=
  isHermitian_ellipticStiffnessMatrix Ω (fun _ ↦ 1) ϕ

private lemma integrable_coeff_mul_inner_gradient (Ω : Opens EuclideanPlane)
    {k : EuclideanPlane → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {M : ℝ} (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane), |k x| ≤ M)
    (u v : TauCeti.W1p volume Ω 2) :
    Integrable (fun x ↦ k x * ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set EuclideanPlane)) := by
  have h_inner : Integrable
      (fun x ↦ ⟪TauCeti.W1p.gradient u x, TauCeti.W1p.gradient v x⟫_ℝ)
      (volume.restrict (Ω : Set EuclideanPlane)) :=
    L2.integrable_inner (TauCeti.W1p.gradient u) (TauCeti.W1p.gradient v)
  refine h_inner.bdd_mul (c := M) hk_meas ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  simpa only [Real.norm_eq_abs] using hk_bound x hx

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrest : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfn : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha, integral_add (hf a (Finset.mem_insert_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma gradient_smul (Ω : Opens EuclideanPlane) (c : ℝ)
    (u : TauCeti.W1p volume Ω 2) :
    TauCeti.W1p.gradient (c • u) = c • TauCeti.W1p.gradient u := by
  rw [← TauCeti.W1p.gradientL_apply (c • u), map_smul, TauCeti.W1p.gradientL_apply]

private lemma gradient_finset_sum_smul_ae (Ω : Opens EuclideanPlane) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) (c : Fin n → ℝ) (s : Finset (Fin n)) :
    ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      TauCeti.W1p.gradient ((∑ j ∈ s, c j • ϕ j : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2) x =
        ∑ j ∈ s, c j • TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x := by
  induction s using Finset.induction_on with
  | empty =>
    have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
      rw [← TauCeti.W1p.gradientL_apply 0, map_zero]
    filter_upwards [Lp.coeFn_zero EuclideanPlane 2 (volume.restrict (Ω : Set EuclideanPlane))]
      with x hx
    have hg0_x : TauCeti.W1p.gradient
        ((∑ j ∈ (∅ : Finset (Fin n)), c j • ϕ j : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2) x =
        (0 : Lp EuclideanPlane 2 (volume.restrict (Ω : Set EuclideanPlane))) x := by
      simp only [Finset.sum_empty, ZeroMemClass.coe_zero, hg0]
    rw [hg0_x, hx, Pi.zero_apply, Finset.sum_empty]
  | insert a s ha ih =>
    let u_a : TauCeti.W1p volume Ω 2 := (ϕ a : TauCeti.W1p volume Ω 2)
    let u_s : TauCeti.W1p volume Ω 2 :=
      ((∑ j ∈ s, c j • ϕ j : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)
    have hcoe : (((∑ j ∈ insert a s, c j • ϕ j : TauCeti.W1p0 volume Ω 2) :
        TauCeti.W1p volume Ω 2)) = c a • u_a + u_s := by
      simp [u_a, u_s, Finset.sum_insert ha]
    have hgrad : TauCeti.W1p.gradient
        (((∑ j ∈ insert a s, c j • ϕ j : TauCeti.W1p0 volume Ω 2) :
          TauCeti.W1p volume Ω 2)) =
        c a • TauCeti.W1p.gradient u_a + TauCeti.W1p.gradient u_s :=
      (congrArg TauCeti.W1p.gradient hcoe).trans
        ((TauCeti.W1p.gradient_add (c a • u_a) u_s).trans
          (congrArg (· + TauCeti.W1p.gradient u_s) (gradient_smul Ω (c a) u_a)))
    filter_upwards [Lp.coeFn_add (c a • TauCeti.W1p.gradient u_a) (TauCeti.W1p.gradient u_s),
      Lp.coeFn_smul (c a) (TauCeti.W1p.gradient u_a), ih]
      with x hx_add hx_smul hx_sum
    have hgrad_x := congrArg
      (fun f : Lp EuclideanPlane 2 (volume.restrict (Ω : Set EuclideanPlane)) ↦
        (f : EuclideanPlane → EuclideanPlane) x) hgrad
    rw [hgrad_x, hx_add, Pi.add_apply, hx_smul, Pi.smul_apply, hx_sum, Finset.sum_insert ha]

private lemma mul_norm_sum_smul_sq_eq {n : ℕ} (a : ℝ) (c : Fin n → ℝ)
    (v : Fin n → EuclideanPlane) :
    a * ‖∑ j : Fin n, c j • v j‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, c i * (c j * (a * ⟪v j, v i⟫_ℝ)) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [real_inner_smul_left, inner_sum, real_inner_smul_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (v i) (v j)]
  ring

private lemma sum_mul_integral_mul_eq_integral_sum {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Fin n → α → ℝ)
    (hf : ∀ i j : Fin n, Integrable (f i j) μ) :
    (∑ i : Fin n, ∑ j : Fin n, c i * ((∫ x, f i j x ∂μ) * c j)) =
      ∫ x, (∑ i : Fin n, ∑ j : Fin n, c i * (c j * f i j x)) ∂μ := by
  have hint : ∀ i j : Fin n, Integrable (fun x ↦ c i * (c j * f i j x)) μ :=
    fun i j ↦ ((hf i j).const_mul (c j)).const_mul (c i)
  have hrow : ∀ i : Fin n,
      (∑ j : Fin n, c i * ((∫ x, f i j x ∂μ) * c j)) =
        ∫ x, (∑ j : Fin n, c i * (c j * f i j x)) ∂μ := fun i ↦ by
    rw [integral_finset_sum_fun _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm _ (c j), ← integral_const_mul, ← integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ ↦ hrow i,
    ← integral_finset_sum_fun _ fun i _ ↦
      integrable_finset_sum_fun _ fun j _ ↦ hint i j]

/-- Quadratic form representation of the Galerkin stiffness matrix (`GNS_2021.tex:703-707`):
for any coefficient vector $\mathbf{c} \in \mathbb{R}^n$ with $q = \sum_{j=1}^n c_j \phi_j \in
H_0^1(\Omega)$, $\mathbf{c}^T \mathbf{A}_n \mathbf{c} = \int_\Omega k(x)\,\|\nabla q(x)\|^2\,dx$. -/
theorem dotProduct_ellipticStiffnessMatrix_mulVec (Ω : Opens EuclideanPlane)
    {k : EuclideanPlane → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {M : ℝ} (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane), |k x| ≤ M)
    {n : ℕ} (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) (c : Fin n → ℝ) :
    dotProduct c (ellipticStiffnessMatrix Ω k ϕ *ᵥ c) =
      ∫ x in (Ω : Set EuclideanPlane),
        k x * ‖TauCeti.W1p.gradient
          ((∑ j : Fin n, c j • ϕ j : TauCeti.W1p0 volume Ω 2) :
            TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, ellipticStiffnessMatrix_apply, Finset.mul_sum]
  rw [sum_mul_integral_mul_eq_integral_sum c
    (fun i j x ↦ k x * ⟪TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x,
      TauCeti.W1p.gradient (ϕ i : TauCeti.W1p volume Ω 2) x⟫_ℝ)
    (fun i j ↦ integrable_coeff_mul_inner_gradient Ω hk_meas hk_bound _ _)]
  refine integral_congr_ae ?_
  filter_upwards [gradient_finset_sum_smul_ae Ω ϕ c Finset.univ] with x hx
  rw [hx]
  exact (mul_norm_sum_smul_sq_eq (k x) c
    (fun j ↦ TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x)).symm

private lemma w1p0_eq_zero_of_gradient_eq_zero (Ω : Opens EuclideanPlane)
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    {u : TauCeti.W1p0 volume Ω 2}
    (hgrad : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) = 0) : u = 0 := by
  obtain ⟨R, -, hball⟩ := hΩ.subset_ball_lt 0 0
  have hval : ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2)‖ ≤ 0 := by
    have hpoinc := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_ball
      (n := 1) hball u.2
    simpa [hgrad] using hpoinc
  have hval0 : TauCeti.W1p.value (u : TauCeti.W1p volume Ω 2) = 0 :=
    norm_le_zero_iff.mp hval
  have hv0 : TauCeti.W1p.value (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.valueL_apply 0, map_zero]
  have hg0 : TauCeti.W1p.gradient (0 : TauCeti.W1p volume Ω 2) = 0 := by
    rw [← TauCeti.W1p.gradientL_apply 0, map_zero]
  apply Subtype.ext
  exact TauCeti.W1p.ext (hval0.trans hv0.symm) (hgrad.trans hg0.symm)

/-- Positive definiteness of the Galerkin stiffness matrix $\mathbf{B}_n$ on a bounded domain
$\Omega \subset \mathbb{R}^2$ for linearly independent basis functions $\phi_1, \dots, \phi_n \in
H_0^1(\Omega)$ and a bounded measurable uniformly positive coefficient $g$. -/
theorem posDef_ellipticStiffnessMatrix (Ω : Opens EuclideanPlane)
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    {g : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ M : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane), c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ M)
    {n : ℕ} {ϕ : Fin n → TauCeti.W1p0 volume Ω 2} (hϕ : LinearIndependent ℝ ϕ) :
    (ellipticStiffnessMatrix Ω g ϕ).PosDef := by
  have hg_abs : ∀ x ∈ (Ω : Set EuclideanPlane), |g x| ≤ max |c₀| |M| := fun x hx ↦
    abs_le_max_abs_abs (hg_low x hx) (hg_high x hx)
  refine (Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_ellipticStiffnessMatrix Ω g ϕ, ?_⟩)
  intro c hc
  rw [star_trivial, dotProduct_ellipticStiffnessMatrix_mulVec Ω hg_meas hg_abs ϕ c]
  let u : TauCeti.W1p0 volume Ω 2 := ∑ j : Fin n, c j • ϕ j
  have hu_ne : u ≠ 0 := fun h0 ↦ hc (funext (Fintype.linearIndependent_iff.mp hϕ c h0))
  have hgrad_ne : TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) ≠ 0 := fun hg0 ↦
    hu_ne (w1p0_eq_zero_of_gradient_eq_zero Ω hΩ hg0)
  have hgrad_pos : 0 < ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2)‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
  rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq] at hgrad_pos
  have hint_sq : Integrable
      (fun x ↦ ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2)
      (volume.restrict (Ω : Set EuclideanPlane)) :=
    (Lp.memLp (TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2))).norm.integrable_sq
  have hint_g : Integrable
      (fun x ↦ g x * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2)
      (volume.restrict (Ω : Set EuclideanPlane)) := by
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_coeff_mul_inner_gradient Ω hg_meas hg_abs
        (u : TauCeti.W1p volume Ω 2) (u : TauCeti.W1p volume Ω 2)
  calc 0 < c₀ * ∫ x in (Ω : Set EuclideanPlane),
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 :=
        mul_pos hc₀ hgrad_pos
    _ = ∫ x in (Ω : Set EuclideanPlane),
          c₀ * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
        rw [← integral_const_mul]
    _ ≤ ∫ x in (Ω : Set EuclideanPlane),
          g x * ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω 2) x‖ ^ 2 := by
        refine integral_mono_ae (hint_sq.const_mul c₀) hint_g ?_
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact mul_le_mul_of_nonneg_right (hg_low x hx) (sq_nonneg _)

/-- Every positive-definite Galerkin stiffness matrix $\mathbf{B}_n$ is invertible. -/
theorem isUnit_ellipticStiffnessMatrix (Ω : Opens EuclideanPlane)
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    {g : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ M : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane), c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ M)
    {n : ℕ} {ϕ : Fin n → TauCeti.W1p0 volume Ω 2} (hϕ : LinearIndependent ℝ ϕ) :
    IsUnit (ellipticStiffnessMatrix Ω g ϕ) :=
  (posDef_ellipticStiffnessMatrix Ω hΩ hg_meas hc₀ hg_low hg_high hϕ).isUnit

/-- The Laplacian Galerkin stiffness matrix $\mathbf{L}_n$ is positive definite on a bounded domain
$\Omega \subset \mathbb{R}^2$ for linearly independent basis functions $\phi_1, \dots, \phi_n \in
H_0^1(\Omega)$. -/
theorem posDef_laplacianStiffnessMatrix (Ω : Opens EuclideanPlane)
    (hΩ : Bornology.IsBounded (Ω : Set EuclideanPlane))
    {n : ℕ} {ϕ : Fin n → TauCeti.W1p0 volume Ω 2} (hϕ : LinearIndependent ℝ ϕ) :
    (laplacianStiffnessMatrix Ω ϕ).PosDef :=
  posDef_ellipticStiffnessMatrix Ω hΩ aestronglyMeasurable_const zero_lt_one
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hϕ

/-- The symmetrized preconditioned matrix $\mathbf{B}_n^{-1/2}\mathbf{A}_n\mathbf{B}_n^{-1/2}$
(`GNS_2021.tex:680-683`), which is symmetric and similar to $\mathbf{B}_n^{-1}\mathbf{A}_n$. -/
noncomputable def preconditionedSymmetrizedMatrix (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  hB.invSqrt * ellipticStiffnessMatrix Ω k ϕ * hB.invSqrt

theorem preconditionedSymmetrizedMatrix_def (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    preconditionedSymmetrizedMatrix Ω g k ϕ hB =
      hB.invSqrt * ellipticStiffnessMatrix Ω k ϕ * hB.invSqrt := by rfl

theorem isSymm_preconditionedSymmetrizedMatrix (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    (preconditionedSymmetrizedMatrix Ω g k ϕ hB).IsSymm :=
  hB.isSymm_invSqrt_mul_mul_invSqrt (isSymm_ellipticStiffnessMatrix Ω k ϕ)

theorem isHermitian_preconditionedSymmetrizedMatrix (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    (preconditionedSymmetrizedMatrix Ω g k ϕ hB).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_preconditionedSymmetrizedMatrix Ω g k ϕ hB

theorem posDef_preconditionedSymmetrizedMatrix (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef)
    (hA : (ellipticStiffnessMatrix Ω k ϕ).PosDef) :
    (preconditionedSymmetrizedMatrix Ω g k ϕ hB).PosDef :=
  hB.posDef_invSqrt_mul_mul_invSqrt hA

/-- The ascending eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ of the
preconditioned stiffness matrix $\mathbf{B}_n^{-1}\mathbf{A}_n$ (`GNS_2021.tex:233, 424,
680-683`), defined as the ascending eigenvalues of the similar symmetric matrix
$\mathbf{B}_n^{-1/2}\mathbf{A}_n\mathbf{B}_n^{-1/2}$. -/
noncomputable def preconditionedMatrixEigenvalues (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) : Fin n → ℝ :=
  fun i ↦ (isHermitian_preconditionedSymmetrizedMatrix Ω g k ϕ hB).eigenvaluesInc
    (Fin.cast (Fintype.card_fin n).symm i)

theorem preconditionedMatrixEigenvalues_def (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    preconditionedMatrixEigenvalues Ω g k ϕ hB =
      fun i ↦ (isHermitian_preconditionedSymmetrizedMatrix Ω g k ϕ hB).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i) := by rfl

@[simp]
theorem preconditionedMatrixEigenvalues_apply (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) (i : Fin n) :
    preconditionedMatrixEigenvalues Ω g k ϕ hB i =
      (isHermitian_preconditionedSymmetrizedMatrix Ω g k ϕ hB).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i) := by rfl

/-- The eigenvalues $\lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ of
$\mathbf{B}_n^{-1}\mathbf{A}_n$ are arranged in nondecreasing order. -/
theorem monotone_preconditionedMatrixEigenvalues (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    Monotone (preconditionedMatrixEigenvalues Ω g k ϕ hB) :=
  fun _ _ hij ↦ (isHermitian_preconditionedSymmetrizedMatrix Ω g k ϕ hB).eigenvaluesInc_mono hij

/-- Every ascending eigenvalue $\lambda_i$ of $\mathbf{B}_n^{-1}\mathbf{A}_n$ is a genuine
eigenvalue of $\mathbf{B}_n^{-1}\mathbf{A}_n$ with a nonzero eigenvector $\mathbf{v} \in
\mathbb{R}^n$ (`GNS_2021.tex:680-683`). -/
theorem exists_eigenvector_preconditionedMatrixEigenvalues (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) (i : Fin n) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧
      ((ellipticStiffnessMatrix Ω g ϕ)⁻¹ * ellipticStiffnessMatrix Ω k ϕ) *ᵥ v =
        (preconditionedMatrixEigenvalues Ω g k ϕ hB i) • v := by
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_preconditionedSymmetrizedMatrix Ω g k ϕ hB)
  set r : Fin (Fintype.card (Fin n)) := (Fin.cast (Fintype.card_fin n).symm i).rev
  set w : EuclideanSpace ℝ (Fin n) := hT.eigenvectorBasis finrank_euclideanSpace r
  have hw_norm : ‖w‖ = 1 :=
    (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 r
  have hw_ne : w.ofLp ≠ 0 := fun h0 ↦ by
    have : w = 0 := WithLp.ofLp_injective 2 h0
    rw [this, norm_zero] at hw_norm
    norm_num at hw_norm
  have hw_eig : preconditionedSymmetrizedMatrix Ω g k ϕ hB *ᵥ w.ofLp =
      (preconditionedMatrixEigenvalues Ω g k ϕ hB i) • w.ofLp :=
    congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace r)
  refine ⟨hB.invSqrt *ᵥ w.ofLp, ?_, ?_⟩
  · intro hv0
    apply hw_ne
    calc w.ofLp = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ w.ofLp := (Matrix.one_mulVec _).symm
      _ = (CFC.sqrt (ellipticStiffnessMatrix Ω g ϕ) * hB.invSqrt) *ᵥ w.ofLp := by
          rw [hB.sqrt_mul_invSqrt]
      _ = CFC.sqrt (ellipticStiffnessMatrix Ω g ϕ) *ᵥ (hB.invSqrt *ᵥ w.ofLp) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]
  · calc ((ellipticStiffnessMatrix Ω g ϕ)⁻¹ * ellipticStiffnessMatrix Ω k ϕ) *ᵥ
          (hB.invSqrt *ᵥ w.ofLp)
        = ((hB.invSqrt * hB.invSqrt) * ellipticStiffnessMatrix Ω k ϕ) *ᵥ
            (hB.invSqrt *ᵥ w.ofLp) := by rw [hB.invSqrt_mul_invSqrt]
      _ = hB.invSqrt *ᵥ (preconditionedSymmetrizedMatrix Ω g k ϕ hB *ᵥ w.ofLp) := by
          simp only [preconditionedSymmetrizedMatrix_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (preconditionedMatrixEigenvalues Ω g k ϕ hB i) • (hB.invSqrt *ᵥ w.ofLp) := by
          rw [hw_eig, Matrix.mulVec_smul]

/-- When both $\mathbf{B}_n$ and $\mathbf{A}_n$ are positive definite, every eigenvalue
$0 < \lambda_1 \le \dots \le \lambda_n$ of $\mathbf{B}_n^{-1}\mathbf{A}_n$ is strictly positive
(`GNS_2021.tex:233, 424`). -/
theorem preconditionedMatrixEigenvalues_pos (Ω : Opens EuclideanPlane)
    (g k : EuclideanPlane → ℝ) {n : ℕ}
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef)
    (hA : (ellipticStiffnessMatrix Ω k ϕ).PosDef) (i : Fin n) :
    0 < preconditionedMatrixEigenvalues Ω g k ϕ hB i := by
  have hSPos := posDef_preconditionedSymmetrizedMatrix Ω g k ϕ hB hA
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_preconditionedSymmetrizedMatrix Ω g k ϕ hB)
  set r : Fin (Fintype.card (Fin n)) := (Fin.cast (Fintype.card_fin n).symm i).rev
  set w : EuclideanSpace ℝ (Fin n) := hT.eigenvectorBasis finrank_euclideanSpace r
  have hw_norm : ‖w‖ = 1 :=
    (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 r
  have hw_ne : w.ofLp ≠ 0 := fun h0 ↦ by
    have : w = 0 := WithLp.ofLp_injective 2 h0
    rw [this, norm_zero] at hw_norm
    norm_num at hw_norm
  have hw_eig : preconditionedSymmetrizedMatrix Ω g k ϕ hB *ᵥ w.ofLp =
      (preconditionedMatrixEigenvalues Ω g k ϕ hB i) • w.ofLp :=
    congrArg WithLp.ofLp (hT.apply_eigenvectorBasis finrank_euclideanSpace r)
  have hSw_pos : 0 < dotProduct w.ofLp
      (preconditionedSymmetrizedMatrix Ω g k ϕ hB *ᵥ w.ofLp) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hSPos).2 hw_ne
  have hww_nonneg : 0 ≤ dotProduct w.ofLp w.ofLp :=
    Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (w.ofLp j)
  rw [hw_eig, dotProduct_smul, smul_eq_mul] at hSw_pos
  exact pos_of_mul_pos_left hSw_pos hww_nonneg

/-! ### 2. Local Coefficient Perturbation and Lemma 3.4 -/

private lemma abs_div_le_div_of_bounds {c₀ Mk gx kx : ℝ} (hc₀ : 0 < c₀)
    (hgx_low : c₀ ≤ gx) (hkx : |kx| ≤ Mk) : |kx / gx| ≤ Mk / c₀ := by
  have hgx_pos : 0 < gx := hc₀.trans_le hgx_low
  have hMk0 : 0 ≤ Mk := (abs_nonneg kx).trans hkx
  rw [abs_div, abs_of_pos hgx_pos]
  exact div_le_div₀ hMk0 hkx hc₀ hgx_low

private lemma bddAbove_abs_ratio_sub_image {S : Set EuclideanPlane}
    {g k : EuclideanPlane → ℝ} {c₀ Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ S, c₀ ≤ g x) (hk_bound : ∀ x ∈ S, |k x| ≤ Mk) (K : ℝ) :
    BddAbove ((fun x ↦ |k x / g x - K|) '' S) := by
  refine ⟨Mk / c₀ + |K|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_sub _ _).trans
    (add_le_add (abs_div_le_div_of_bounds hc₀ (hg_low x hx) (hk_bound x hx)) le_rfl)

private lemma bddAbove_ratio_image {S : Set EuclideanPlane}
    {g k : EuclideanPlane → ℝ} {c₀ Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ S, c₀ ≤ g x) (hk_bound : ∀ x ∈ S, |k x| ≤ Mk) :
    BddAbove ((fun x ↦ k x / g x) '' S) := by
  refine ⟨Mk / c₀, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans (abs_div_le_div_of_bounds hc₀ (hg_low x hx) (hk_bound x hx))

private lemma bddBelow_ratio_image {S : Set EuclideanPlane}
    {g k : EuclideanPlane → ℝ} {c₀ Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ S, c₀ ≤ g x) (hk_bound : ∀ x ∈ S, |k x| ≤ Mk) :
    BddBelow ((fun x ↦ k x / g x) '' S) := by
  refine ⟨-(Mk / c₀), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (abs_le.mp (abs_div_le_div_of_bounds hc₀ (hg_low x hx) (hk_bound x hx))).1

/-- The union $\mathcal{T}_{\mathcal{J}} = \bigcup_{j \in \mathcal{J}} \mathcal{T}_j$ of the
supports of the basis functions indexed by $\mathcal{J} \subseteq \{1, \dots, n\}$
(`GNS_2021.tex:633`). -/
def supportUnion {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n)) :
    Set EuclideanPlane :=
  ⋃ j ∈ J, T j

theorem supportUnion_def {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n)) :
    supportUnion T J = ⋃ j ∈ J, T j := by rfl

@[simp]
theorem mem_supportUnion_iff {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n))
    (x : EuclideanPlane) :
    x ∈ supportUnion T J ↔ ∃ j ∈ J, x ∈ T j := by
  simp [supportUnion_def]

theorem subset_supportUnion {n : ℕ} (T : Fin n → Set EuclideanPlane) {J : Finset (Fin n)}
    {j : Fin n} (hj : j ∈ J) : T j ⊆ supportUnion T J :=
  fun _ hx ↦ (mem_supportUnion_iff T J _).mpr ⟨j, hj, hx⟩

/-- The locally perturbed coefficient function $\tilde{k}_{\mathcal{J}}(x)$ equal to $K \cdot g(x)$
on $\mathcal{T}_{\mathcal{J}}$ and $k(x)$ elsewhere (Eq. (27)). -/
noncomputable def perturbedCoeff {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n))
    (g k : EuclideanPlane → ℝ) (K : ℝ) (x : EuclideanPlane) : ℝ := by
  classical
  exact if x ∈ supportUnion T J then K * g x else k x

theorem perturbedCoeff_of_mem {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n))
    (g k : EuclideanPlane → ℝ) (K : ℝ) {x : EuclideanPlane} (hx : x ∈ supportUnion T J) :
    perturbedCoeff T J g k K x = K * g x := by
  classical simp [perturbedCoeff, hx]

theorem perturbedCoeff_of_notMem {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n))
    (g k : EuclideanPlane → ℝ) (K : ℝ) {x : EuclideanPlane} (hx : x ∉ supportUnion T J) :
    perturbedCoeff T J g k K x = k x := by
  classical simp [perturbedCoeff, hx]

/-- Column invariance of the perturbed stiffness matrix $\tilde{\mathbf{A}}_{\mathcal{J}, n}$ on
indices $j \in \mathcal{J}$: $[\tilde{\mathbf{A}}_{\mathcal{J}, n}]_{lj} = K [\mathbf{B}_n]_{lj}$
(`GNS_2021.tex:675`). -/
theorem ellipticStiffnessMatrix_perturbedCoeff_apply (Ω : Opens EuclideanPlane)
    {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n))
    (g k : EuclideanPlane → ℝ) (K : ℝ)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (l : Fin n) {j : Fin n} (hj : j ∈ J) :
    ellipticStiffnessMatrix Ω (perturbedCoeff T J g k K) ϕ l j =
      K * ellipticStiffnessMatrix Ω g ϕ l j := by
  simp only [ellipticStiffnessMatrix_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hT_supp j] with x hxj
  by_cases hx : x ∈ supportUnion T J
  · rw [perturbedCoeff_of_mem T J g k K hx, mul_assoc]
  · have hxj0 : TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0 :=
      hxj fun hmem ↦ hx (subset_supportUnion T hj hmem)
    simp [hxj0]

/-- Action of the perturbed stiffness matrix on standard basis vectors $\mathbf{e}_j$ for
$j \in \mathcal{J}$: $\tilde{\mathbf{A}}_{\mathcal{J}, n}\mathbf{e}_j = K\mathbf{B}_n\mathbf{e}_j$
(`GNS_2021.tex:675`). -/
theorem ellipticStiffnessMatrix_perturbedCoeff_mulVec_single (Ω : Opens EuclideanPlane)
    {n : ℕ} (T : Fin n → Set EuclideanPlane) (J : Finset (Fin n))
    (g k : EuclideanPlane → ℝ) (K : ℝ)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    {j : Fin n} (hj : j ∈ J) :
    ellipticStiffnessMatrix Ω (perturbedCoeff T J g k K) ϕ *ᵥ Pi.single j 1 =
      K • (ellipticStiffnessMatrix Ω g ϕ *ᵥ Pi.single j 1) := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
  exact ellipticStiffnessMatrix_perturbedCoeff_apply Ω T J g k K ϕ hT_supp l hj

private lemma aestronglyMeasurable_perturbedCoeff (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (J : Finset (Fin n)) {g k : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane))) (K : ℝ) :
    AEStronglyMeasurable (perturbedCoeff T J g k K)
      (volume.restrict (Ω : Set EuclideanPlane)) := by
  classical
  have hU : MeasurableSet (supportUnion T J) := by
    rw [supportUnion_def]
    exact Finset.measurableSet_biUnion J fun j _ ↦ hT_meas j
  have heq : perturbedCoeff T J g k K = (supportUnion T J).piecewise (fun x ↦ K * g x) k := by
    ext x; simp [perturbedCoeff, Set.piecewise]
  rw [heq]
  exact AEStronglyMeasurable.piecewise hU.nullMeasurableSet
    (hg_meas.const_mul K).restrict hk_meas.restrict

private lemma ellipticStiffnessMatrix_sub (Ω : Opens EuclideanPlane)
    {k₁ k₂ : EuclideanPlane → ℝ}
    (hk₁_meas : AEStronglyMeasurable k₁ (volume.restrict (Ω : Set EuclideanPlane)))
    (hk₂_meas : AEStronglyMeasurable k₂ (volume.restrict (Ω : Set EuclideanPlane)))
    {M₁ M₂ : ℝ}
    (hk₁_bound : ∀ x ∈ (Ω : Set EuclideanPlane), |k₁ x| ≤ M₁)
    (hk₂_bound : ∀ x ∈ (Ω : Set EuclideanPlane), |k₂ x| ≤ M₂)
    {n : ℕ} (ϕ : Fin n → TauCeti.W1p0 volume Ω 2) :
    ellipticStiffnessMatrix Ω k₁ ϕ - ellipticStiffnessMatrix Ω k₂ ϕ =
      ellipticStiffnessMatrix Ω (fun x ↦ k₁ x - k₂ x) ϕ := by
  ext i j
  simp only [Matrix.sub_apply, ellipticStiffnessMatrix_apply, sub_mul]
  exact (integral_sub
    (integrable_coeff_mul_inner_gradient Ω hk₁_meas hk₁_bound _ _)
    (integrable_coeff_mul_inner_gradient Ω hk₂_meas hk₂_bound _ _)).symm

private lemma abs_integral_perturbedCoeff_sub_mul_le (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane}
    (hT_ne : ∀ j : Fin n, (T j).Nonempty)
    {J : Finset (Fin n)} (hJ : J.Nonempty)
    {g k : EuclideanPlane → ℝ} {K : ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hdiff_meas : AEStronglyMeasurable (fun x ↦ k x - perturbedCoeff T J g k K x)
      (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ Mg Mk Mdiff : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, c₀ ≤ g x)
    (hg_abs : ∀ x ∈ (Ω : Set EuclideanPlane), |g x| ≤ Mg)
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, |k x| ≤ Mk)
    (hdiff_abs : ∀ x ∈ (Ω : Set EuclideanPlane), |k x - perturbedCoeff T J g k K x| ≤ Mdiff)
    (u : TauCeti.W1p volume Ω 2) :
    |∫ x in (Ω : Set EuclideanPlane),
      (k x - perturbedCoeff T J g k K x) * ‖TauCeti.W1p.gradient u x‖ ^ 2| ≤
    sSup ((fun x ↦ |k x / g x - K|) '' supportUnion T J) *
      ∫ x in (Ω : Set EuclideanPlane), g x * ‖TauCeti.W1p.gradient u x‖ ^ 2 := by
  let Θ := sSup ((fun x ↦ |k x / g x - K|) '' supportUnion T J)
  have hU_ne : (supportUnion T J).Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hJ
    obtain ⟨x₀, hx₀⟩ := hT_ne j₀
    exact ⟨x₀, subset_supportUnion T hj₀ hx₀⟩
  have hU_bdd : BddAbove ((fun x ↦ |k x / g x - K|) '' supportUnion T J) :=
    bddAbove_abs_ratio_sub_image hc₀ (fun x hx ↦ hg_low x (Or.inr hx))
      (fun x hx ↦ hk_bound x (Or.inr hx)) K
  have hΘ_nonneg : 0 ≤ Θ := by
    obtain ⟨x₀, hx₀⟩ := hU_ne
    exact (abs_nonneg _).trans (le_csSup hU_bdd ⟨x₀, hx₀, rfl⟩)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  have hint_g : Integrable
      (fun x ↦ Θ * (g x * ‖TauCeti.W1p.gradient u x‖ ^ 2))
      (volume.restrict (Ω : Set EuclideanPlane)) := by
    refine Integrable.const_mul ?_ Θ
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_coeff_mul_inner_gradient Ω hg_meas hg_abs u u
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ hint_g ?_)
  · refine Integrable.norm ?_
    simpa only [real_inner_self_eq_norm_sq] using
      integrable_coeff_mul_inner_gradient Ω hdiff_meas hdiff_abs u u
  · filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖TauCeti.W1p.gradient u x‖)]
    have hgx_pos : 0 < g x := hc₀.trans_le (hg_low x (Or.inl hx))
    by_cases hmem : x ∈ supportUnion T J
    · rw [perturbedCoeff_of_mem T J g k K hmem]
      have hfactor : |k x - K * g x| = |k x / g x - K| * g x := by
        have : k x - K * g x = (k x / g x - K) * g x := by
          rw [sub_mul, div_mul_cancel₀ _ hgx_pos.ne']
        rw [this, abs_mul, abs_of_pos hgx_pos]
      rw [hfactor, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_csSup hU_bdd ⟨x, hmem, rfl⟩)
        (mul_nonneg hgx_pos.le (sq_nonneg _))
    · rw [perturbedCoeff_of_notMem T J g k K hmem, sub_self, abs_zero, zero_mul]
      exact mul_nonneg hΘ_nonneg (mul_nonneg hgx_pos.le (sq_nonneg _))

/-- Rayleigh quotient bound (Eq. (29)) on the perturbation matrix
$\mathbf{A}_n - \tilde{\mathbf{A}}_{\mathcal{J}, n}$ with respect to $\mathbf{B}_n$: for every
nonzero vector $\mathbf{q} \in \mathbb{R}^n$,
$$\frac{|\mathbf{q}^T (\mathbf{A}_n - \tilde{\mathbf{A}}_{\mathcal{J}, n})\mathbf{q}|}
{\mathbf{q}^T \mathbf{B}_n \mathbf{q}} \le
\sup_{x \in \mathcal{T}_{\mathcal{J}}} \left|\frac{k(x)}{g(x)} - K\right|.$$ -/
theorem abs_rayleighQuotient_perturbation_le (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (hT_ne : ∀ j : Fin n, (T j).Nonempty)
    {J : Finset (Fin n)} (hJ : J.Nonempty)
    {g k : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ Mg Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ Mg)
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, |k x| ≤ Mk)
    (K : ℝ) (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef)
    {q : Fin n → ℝ} (hq : q ≠ 0) :
    |dotProduct q
        ((ellipticStiffnessMatrix Ω k ϕ -
          ellipticStiffnessMatrix Ω (perturbedCoeff T J g k K) ϕ) *ᵥ q) /
      dotProduct q (ellipticStiffnessMatrix Ω g ϕ *ᵥ q)| ≤
      sSup ((fun x ↦ |k x / g x - K|) '' supportUnion T J) := by
  have hg_abs : ∀ x ∈ (Ω : Set EuclideanPlane), |g x| ≤ max |c₀| |Mg| := fun x hx ↦
    abs_le_max_abs_abs (hg_low x (Or.inl hx)) (hg_high x hx)
  have hk_abs : ∀ x ∈ (Ω : Set EuclideanPlane), |k x| ≤ Mk := fun x hx ↦
    hk_bound x (Or.inl hx)
  have hp_meas := aestronglyMeasurable_perturbedCoeff Ω hT_meas J hg_meas hk_meas K
  have hp_abs : ∀ x ∈ (Ω : Set EuclideanPlane),
      |perturbedCoeff T J g k K x| ≤ max (|K| * max |c₀| |Mg|) Mk := fun x hx ↦ by
    by_cases hmem : x ∈ supportUnion T J
    · rw [perturbedCoeff_of_mem T J g k K hmem, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hg_abs x hx) (abs_nonneg K)).trans (le_max_left _ _)
    · rw [perturbedCoeff_of_notMem T J g k K hmem]
      exact (hk_abs x hx).trans (le_max_right _ _)
  have hdiff_meas : AEStronglyMeasurable (fun x ↦ k x - perturbedCoeff T J g k K x)
      (volume.restrict (Ω : Set EuclideanPlane)) := hk_meas.sub hp_meas
  have hdiff_abs : ∀ x ∈ (Ω : Set EuclideanPlane),
      |k x - perturbedCoeff T J g k K x| ≤ Mk + max (|K| * max |c₀| |Mg|) Mk := fun x hx ↦
    (abs_sub _ _).trans (add_le_add (hk_abs x hx) (hp_abs x hx))
  have hBq_pos : 0 < dotProduct q (ellipticStiffnessMatrix Ω g ϕ *ᵥ q) := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hq
  rw [abs_div, abs_of_pos hBq_pos, div_le_iff₀ hBq_pos,
    ellipticStiffnessMatrix_sub Ω hk_meas hp_meas hk_abs hp_abs ϕ,
    dotProduct_ellipticStiffnessMatrix_mulVec Ω hdiff_meas hdiff_abs ϕ q,
    dotProduct_ellipticStiffnessMatrix_mulVec Ω hg_meas hg_abs ϕ q]
  exact abs_integral_perturbedCoeff_sub_mul_le Ω hT_ne hJ hg_meas hdiff_meas hc₀
    hg_low hg_abs hk_bound hdiff_abs
    ((∑ j : Fin n, q j • ϕ j : TauCeti.W1p0 volume Ω 2) : TauCeti.W1p volume Ω 2)

private lemma card_le_filter_eigenvaluesInc_eq_of_subspace {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian)
    (J : Finset (Fin n)) (K : ℝ)
    (Ψ : (J → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (hΨ_inj : Function.Injective Ψ)
    (hΨ_eig : ∀ u : J → ℝ, S *ᵥ Ψ u = K • Ψ u) :
    J.card ≤ (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
      hS.eigenvaluesInc i = K).card := by
  classical
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS
  set I_K := Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦ hS.eigenvaluesInc i = K
  set e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  obtain ⟨Φ, hΦ_inj⟩ : ∃ Φ : (J → ℝ) →ₗ[ℝ] (I_K → ℝ), Function.Injective Φ := by
    let Φ : (J → ℝ) →ₗ[ℝ] (I_K → ℝ) :=
      { toFun := fun u i ↦ (hT.eigenvectorBasis finrank_euclideanSpace).repr (e (Ψ u)) i.1.rev
        map_add' := fun u v ↦ by ext i; simp
        map_smul' := fun c u ↦ by ext i; simp }
    refine ⟨Φ, ?_⟩
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hrepr : (hT.eigenvectorBasis finrank_euclideanSpace).repr (e (Ψ u)) = 0 := by
      ext r
      by_cases hr : hS.eigenvaluesInc r.rev = K
      · have hmem : r.rev ∈ I_K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
        have h0 := congrFun hu ⟨r.rev, hmem⟩
        simpa only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Fin.rev_rev,
          WithLp.ofLp_zero, Pi.zero_apply] using h0
      · have hSu : S.toEuclideanLin (e (Ψ u)) = K • e (Ψ u) :=
          WithLp.ofLp_injective 2 (hΨ_eig u)
        have h1 := hT.eigenvectorBasis_apply_self_apply finrank_euclideanSpace (e (Ψ u)) r
        rw [hSu, map_smul, PiLp.smul_apply, smul_eq_mul] at h1
        have heig : (hT.eigenvalues finrank_euclideanSpace r : ℝ) = hS.eigenvaluesInc r.rev := by
          simp [Matrix.IsHermitian.eigenvalues₀]
        rw [heig, RCLike.ofReal_real_eq_id, id_eq] at h1
        have hsub : (K - hS.eigenvaluesInc r.rev) *
            ((hT.eigenvectorBasis finrank_euclideanSpace).repr (e (Ψ u))).ofLp r = 0 := by
          linear_combination h1
        exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Ne.symm hr))
    exact hΨ_inj (e.injective
      ((hT.eigenvectorBasis finrank_euclideanSpace).repr.injective (by simp [hrepr])))
  have hrank := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe] at hrank
  exact hrank

private lemma weyl_card_le_filter_eigenvaluesInc_mem_Icc {n : ℕ}
    {S S_tilde S_diff : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.IsHermitian) (hS_tilde : S_tilde.IsHermitian) (hS_diff : S_diff.IsHermitian)
    (hS_add : S_tilde + S_diff = S)
    {J : Finset (Fin n)} (hJ : J.Nonempty) (K Θ : ℝ)
    (hcard_K : J.card ≤ (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
      hS_tilde.eigenvaluesInc i = K).card)
    (hray_diff : ∀ y : Fin n → ℝ, y ≠ 0 → |Matrix.rayleighQuotient S_diff y| ≤ Θ) :
    J.card ≤ (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
      hS.eigenvaluesInc i ∈ Set.Icc (K - Θ) (K + Θ)).card := by
  classical
  obtain ⟨j₀, _⟩ := hJ
  have : Nonempty (Fin n) := ⟨j₀⟩
  have hn_pos : 0 < Fintype.card (Fin n) := Fintype.card_pos
  have heig_diff_abs : ∀ r : Fin (Fintype.card (Fin n)), |hS_diff.eigenvaluesInc r| ≤ Θ :=
      fun r ↦ by
    have hT_diff := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_diff
    set w := hT_diff.eigenvectorBasis finrank_euclideanSpace r.rev
    have hw1 : ‖w‖ = 1 :=
      (hT_diff.eigenvectorBasis finrank_euclideanSpace).orthonormal.1 r.rev
    have hw_ne : w.ofLp ≠ 0 := fun h0 ↦ by
      have : w = 0 := WithLp.ofLp_injective 2 h0
      rw [this, norm_zero] at hw1; norm_num at hw1
    have hray_w : Matrix.rayleighQuotient S_diff w.ofLp = hS_diff.eigenvaluesInc r := by
      rw [Matrix.rayleighQuotient_eq_inner_of_norm_eq_one S_diff hw1,
        hT_diff.apply_eigenvectorBasis finrank_euclideanSpace r.rev,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hw1, one_pow, mul_one,
        Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀]
      rfl
    rw [← hray_w]
    exact hray_diff w.ofLp hw_ne
  have hmin_diff : -Θ ≤ hS_diff.eigenvaluesInc ⟨0, hn_pos⟩ :=
    (abs_le.mp (heig_diff_abs ⟨0, hn_pos⟩)).1
  have hmax_diff :
      hS_diff.eigenvaluesInc ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hn_pos zero_lt_one⟩ ≤ Θ :=
    (abs_le.mp (heig_diff_abs ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hn_pos zero_lt_one⟩)).2
  have hsub : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
      hS_tilde.eigenvaluesInc i = K) ⊆
      Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
        hS.eigenvaluesInc i ∈ Set.Icc (K - Θ) (K + Θ) := by
    intro i hi
    have hiK : hS_tilde.eigenvaluesInc i = K := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_, ?_⟩
    · have hlow := hS_tilde.le_eigenvaluesInc_add hS_diff (hS_add.symm ▸ hS) i ⟨0, hn_pos⟩
        (Nat.zero_le _)
      simp only [Nat.sub_zero, Fin.eta, hiK,
        Matrix.IsHermitian.eigenvaluesInc_congr hS_add (hS_add.symm ▸ hS) hS] at hlow
      linarith
    · have hhigh := hS_tilde.eigenvaluesInc_add_le hS_diff (hS_add.symm ▸ hS) i
        (j := 0) (by simpa using i.isLt)
      simp only [Nat.add_zero, Nat.sub_zero, Fin.eta, hiK,
        Matrix.IsHermitian.eigenvaluesInc_congr hS_add (hS_add.symm ▸ hS) hS] at hhigh
      linarith
  exact hcard_K.trans (Finset.card_le_card hsub)

/-- Perturbation eigenvalue count (Eqs. (28) and (30)): for any scalar $K \in \mathbb{R}$ and
nonempty index subset
$\mathcal{J} \subseteq \{1, \dots, n\}$, at least $|\mathcal{J}|$ eigenvalues of
$\mathbf{B}_n^{-1}\mathbf{A}_n$ lie in the interval
$$\left[K - \sup_{x \in \mathcal{T}_{\mathcal{J}}} \left|\frac{k(x)}{g(x)} - K\right|,\;
K + \sup_{x \in \mathcal{T}_{\mathcal{J}}} \left|\frac{k(x)}{g(x)} - K\right|\right].$$ -/
theorem eigenvalue_count_in_perturbation_interval (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (hT_ne : ∀ j : Fin n, (T j).Nonempty)
    {J : Finset (Fin n)} (hJ : J.Nonempty)
    {g k : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ Mg Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ Mg)
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, |k x| ≤ Mk)
    (K : ℝ) (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    J.card ≤ (Finset.univ.filter fun i : Fin n ↦
      preconditionedMatrixEigenvalues Ω g k ϕ hB i ∈
        Set.Icc
          (K - sSup ((fun x ↦ |k x / g x - K|) '' supportUnion T J))
          (K + sSup ((fun x ↦ |k x / g x - K|) '' supportUnion T J))).card := by
  classical
  let B_n := ellipticStiffnessMatrix Ω g ϕ
  let A_n := ellipticStiffnessMatrix Ω k ϕ
  let A_tilde := ellipticStiffnessMatrix Ω (perturbedCoeff T J g k K) ϕ
  let S := preconditionedSymmetrizedMatrix Ω g k ϕ hB
  let S_tilde := preconditionedSymmetrizedMatrix Ω g (perturbedCoeff T J g k K) ϕ hB
  let S_diff := hB.invSqrt * (A_n - A_tilde) * hB.invSqrt
  have hS : S.IsHermitian := isHermitian_preconditionedSymmetrizedMatrix Ω g k ϕ hB
  have hS_tilde : S_tilde.IsHermitian :=
    isHermitian_preconditionedSymmetrizedMatrix Ω g (perturbedCoeff T J g k K) ϕ hB
  have hS_diff : S_diff.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hB.isSymm_invSqrt_mul_mul_invSqrt
      ((isSymm_ellipticStiffnessMatrix Ω k ϕ).sub
        (isSymm_ellipticStiffnessMatrix Ω (perturbedCoeff T J g k K) ϕ))
  have hS_add : S_tilde + S_diff = S := by
    simp only [S, S_tilde, S_diff, preconditionedSymmetrizedMatrix_def, A_n, A_tilde]
    rw [Matrix.mul_sub, Matrix.sub_mul, add_sub_cancel]
  let ι_J : (J → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun u i ↦ if h : i ∈ J then u ⟨i, h⟩ else 0
      map_add' := fun u v ↦ by ext i; by_cases h : i ∈ J <;> simp [h]
      map_smul' := fun c u ↦ by ext i; by_cases h : i ∈ J <;> simp [h] }
  have hι_inj : Function.Injective ι_J := fun u v huv ↦ by
    ext ⟨i, hi⟩
    have h1 := congrFun huv i
    simpa [ι_J, hi] using h1
  let Ψ : (J → ℝ) →ₗ[ℝ] (Fin n → ℝ) := (Matrix.toLin' (CFC.sqrt B_n)).comp ι_J
  have hΨ_inv : ∀ u : J → ℝ, hB.invSqrt *ᵥ Ψ u = ι_J u := fun u ↦ by
    change hB.invSqrt *ᵥ (CFC.sqrt B_n *ᵥ ι_J u) = ι_J u
    rw [Matrix.mulVec_mulVec, hB.invSqrt_mul_sqrt, Matrix.one_mulVec]
  have hΨ_inj : Function.Injective Ψ := fun u v huv ↦
    hι_inj (by rw [← hΨ_inv u, ← hΨ_inv v, huv])
  have hι_eq_sum : ∀ u : J → ℝ, ι_J u = ∑ j : J, u j • Pi.single j.1 (1 : ℝ) := fun u ↦ by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ι_J, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hi
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · rintro ⟨j, hj⟩ _ hne
        have hji : i ≠ j := fun hij ↦ hne (Subtype.ext hij.symm)
        simp [hji]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hji : i ≠ j.1 := fun hij ↦ hi (hij ▸ j.2)
      simp [hji]
  have hA_tilde_ι : ∀ u : J → ℝ, A_tilde *ᵥ ι_J u = K • (B_n *ᵥ ι_J u) := fun u ↦ by
    rw [hι_eq_sum u, Matrix.mulVec_sum, Matrix.mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul,
      ellipticStiffnessMatrix_perturbedCoeff_mulVec_single Ω T J g k K ϕ hT_supp j.2,
      smul_comm]
  have hΨ_eig : ∀ u : J → ℝ, S_tilde *ᵥ Ψ u = K • Ψ u := fun u ↦ by
    calc S_tilde *ᵥ Ψ u
        = hB.invSqrt *ᵥ (A_tilde *ᵥ (hB.invSqrt *ᵥ Ψ u)) := by
          simp only [S_tilde, preconditionedSymmetrizedMatrix_def, A_tilde, ← Matrix.mulVec_mulVec]
      _ = hB.invSqrt *ᵥ (K • (B_n *ᵥ ι_J u)) := by rw [hΨ_inv u, hA_tilde_ι u]
      _ = K • ((hB.invSqrt * B_n * hB.invSqrt) *ᵥ Ψ u) := by
          rw [Matrix.mulVec_smul, ← hΨ_inv u, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = K • Ψ u := by rw [hB.invSqrt_mul_self_mul_invSqrt, Matrix.one_mulVec]
  have hcard_K := card_le_filter_eigenvaluesInc_eq_of_subspace hS_tilde J K Ψ hΨ_inj hΨ_eig
  let Θ := sSup ((fun x ↦ |k x / g x - K|) '' supportUnion T J)
  have hray_diff : ∀ y : Fin n → ℝ, y ≠ 0 → |Matrix.rayleighQuotient S_diff y| ≤ Θ :=
      fun y hy ↦ by
    let q := hB.invSqrt *ᵥ y
    have hq_ne : q ≠ 0 := fun hq0 ↦ hy <| by
      calc y = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y := (Matrix.one_mulVec y).symm
        _ = (CFC.sqrt B_n * hB.invSqrt) *ᵥ y := by rw [hB.sqrt_mul_invSqrt]
        _ = CFC.sqrt B_n *ᵥ q := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hq0, Matrix.mulVec_zero]
    have hnum : dotProduct y (S_diff *ᵥ y) = dotProduct q ((A_n - A_tilde) *ᵥ q) := by
      calc dotProduct y ((hB.invSqrt * (A_n - A_tilde) * hB.invSqrt) *ᵥ y)
          = dotProduct (y ᵥ* hB.invSqrt) ((A_n - A_tilde) *ᵥ q) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec]
        _ = dotProduct q ((A_n - A_tilde) *ᵥ q) := by
            rw [← Matrix.mulVec_transpose, hB.isSymm_invSqrt.eq]
    have hden : dotProduct y y = dotProduct q (B_n *ᵥ q) := by
      calc dotProduct y y
          = dotProduct y ((1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ y) := by rw [Matrix.one_mulVec]
        _ = dotProduct y ((hB.invSqrt * B_n * hB.invSqrt) *ᵥ y) := by
            rw [hB.invSqrt_mul_self_mul_invSqrt]
        _ = dotProduct (y ᵥ* hB.invSqrt) (B_n *ᵥ q) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec]
        _ = dotProduct q (B_n *ᵥ q) := by
            rw [← Matrix.mulVec_transpose, hB.isSymm_invSqrt.eq]
    rw [Matrix.rayleighQuotient_def, hnum, hden]
    exact abs_rayleighQuotient_perturbation_le Ω hT_meas hT_ne hJ hg_meas hk_meas hc₀
      hg_low hg_high hk_bound K ϕ hB hq_ne
  have hweyl := weyl_card_le_filter_eigenvaluesInc_mem_Icc hS hS_tilde hS_diff hS_add
    hJ K Θ hcard_K hray_diff
  have hbij : (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
      hS.eigenvaluesInc i ∈ Set.Icc (K - Θ) (K + Θ)).card =
      (Finset.univ.filter fun i : Fin n ↦
        preconditionedMatrixEigenvalues Ω g k ϕ hB i ∈ Set.Icc (K - Θ) (K + Θ)).card := by
    refine Finset.card_bij (fun i _ ↦ Fin.cast (Fintype.card_fin n) i)
      (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨Fin.cast (Fintype.card_fin n).symm j, ?_, by ext; rfl⟩)
    · simpa [preconditionedMatrixEigenvalues_apply] using (Finset.mem_filter.mp hi).2
    · simpa [preconditionedMatrixEigenvalues_apply] using (Finset.mem_filter.mp hj).2
  exact hweyl.trans (le_of_eq hbij)

/-- **Lemma 3.4** (Eq. (26)):
for any nonempty subset of basis indices $\mathcal{J} \subseteq \{1, \dots, n\}$ with support union
$\mathcal{T}_{\mathcal{J}} = \bigcup_{j \in \mathcal{J}} \mathcal{T}_j$, at least $|\mathcal{J}|$
eigenvalues of the preconditioned stiffness matrix $\mathbf{B}_n^{-1}\mathbf{A}_n$ lie in the
interval $\left[\inf_{x \in \mathcal{T}_{\mathcal{J}}} \frac{k(x)}{g(x)},\;
\sup_{x \in \mathcal{T}_{\mathcal{J}}} \frac{k(x)}{g(x)}\right]$. -/
theorem eigenvalue_count_in_support_union_interval (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (hT_ne : ∀ j : Fin n, (T j).Nonempty)
    {J : Finset (Fin n)} (hJ : J.Nonempty)
    {g k : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ Mg Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ Mg)
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ supportUnion T J, |k x| ≤ Mk)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    J.card ≤ (Finset.univ.filter fun i : Fin n ↦
      preconditionedMatrixEigenvalues Ω g k ϕ hB i ∈
        Set.Icc
          (sInf ((fun x ↦ k x / g x) '' supportUnion T J))
          (sSup ((fun x ↦ k x / g x) '' supportUnion T J))).card := by
  classical
  let a_J := sInf ((fun x ↦ k x / g x) '' supportUnion T J)
  let b_J := sSup ((fun x ↦ k x / g x) '' supportUnion T J)
  let K := (1 / 2 : ℝ) * (a_J + b_J)
  let Θ := sSup ((fun x ↦ |k x / g x - K|) '' supportUnion T J)
  have hU_ne : (supportUnion T J).Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hJ
    obtain ⟨x₀, hx₀⟩ := hT_ne j₀
    exact ⟨x₀, subset_supportUnion T hj₀ hx₀⟩
  have hr_bddAbove : BddAbove ((fun x ↦ k x / g x) '' supportUnion T J) :=
    bddAbove_ratio_image hc₀ (fun x hx ↦ hg_low x (Or.inr hx))
      (fun x hx ↦ hk_bound x (Or.inr hx))
  have hr_bddBelow : BddBelow ((fun x ↦ k x / g x) '' supportUnion T J) :=
    bddBelow_ratio_image hc₀ (fun x hx ↦ hg_low x (Or.inr hx))
      (fun x hx ↦ hk_bound x (Or.inr hx))
  have hΘ_le : Θ ≤ (1 / 2 : ℝ) * (b_J - a_J) := by
    refine csSup_le (hU_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hlow : a_J ≤ k x / g x := csInf_le hr_bddBelow ⟨x, hx, rfl⟩
    have hhigh : k x / g x ≤ b_J := le_csSup hr_bddAbove ⟨x, hx, rfl⟩
    rw [abs_le]
    dsimp only [K]
    constructor <;> linarith
  have hK := eigenvalue_count_in_perturbation_interval Ω hT_meas hT_ne hJ hg_meas hk_meas hc₀
    hg_low hg_high hk_bound K ϕ hT_supp hB
  refine hK.trans (Finset.card_le_card fun i hi ↦ ?_)
  rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
  change K - Θ ≤ _ at h1
  change _ ≤ K + Θ at h2
  dsimp only [K] at h1 h2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by linarith, by linarith⟩

/-! ### 3. Hall's Marriage Theorem Reduction, Theorems 3.2 & 2.2, and Corollary 3.3 -/

/-- Interval-hull strong induction lemma (`GNS_2021.tex:625-627`): if intervals $[a_j, b_j]$
($a_j \le b_j$) and values $\lambda_1, \dots, \lambda_n \in \mathbb{R}$ satisfy that for every
nonempty index subset $\mathcal{J} \subseteq \{1, \dots, n\}$, at least $|\mathcal{J}|$ indices $i$
satisfy $\lambda_i \in [\min_{j \in \mathcal{J}} a_j, \max_{j \in \mathcal{J}} b_j]$, then Hall's
marriage condition holds for the bipartite neighborhood family
$F(j) = \{i \mid \lambda_i \in [a_j, b_j]\}$. -/
theorem hall_condition_of_interval_hull_count {n : ℕ}
    (a b lam : Fin n → ℝ) (hab : ∀ j : Fin n, a j ≤ b j)
    (h_hull : ∀ (J : Finset (Fin n)) (hJ : J.Nonempty),
      J.card ≤ (Finset.univ.filter fun i : Fin n ↦
        lam i ∈ Set.Icc (J.inf' hJ a) (J.sup' hJ b)).card)
    (S : Finset (Fin n)) :
    S.card ≤ (S.biUnion fun j ↦
      Finset.univ.filter fun i : Fin n ↦ lam i ∈ Set.Icc (a j) (b j)).card := by
  classical
  set F : Fin n → Finset (Fin n) :=
    fun j ↦ Finset.univ.filter fun i : Fin n ↦ lam i ∈ Set.Icc (a j) (b j)
  suffices h_ind : ∀ (k : ℕ) (S : Finset (Fin n)), S.card = k → S.card ≤ (S.biUnion F).card from
    h_ind S.card S rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro S hSk
    by_cases hS : S.Nonempty
    · set A := S.inf' hS a
      set B := S.sup' hS b
      set H := Finset.univ.filter fun i : Fin n ↦ lam i ∈ Set.Icc A B
      by_cases hsub : H ⊆ S.biUnion F
      · exact (h_hull S hS).trans (Finset.card_le_card hsub)
      · obtain ⟨i₀, hi₀H, hi₀_not⟩ := Finset.not_subset.mp hsub
        rcases (Finset.mem_filter.mp hi₀H).2 with ⟨hAi₀, hi₀B⟩
        set S₁ := S.filter fun j ↦ b j < lam i₀
        set S₂ := S.filter fun j ↦ lam i₀ < a j
        have h_split : ∀ j ∈ S, b j < lam i₀ ∨ lam i₀ < a j := fun j hj ↦ by
          have hj_not : i₀ ∉ F j := fun hmem ↦
            hi₀_not (Finset.mem_biUnion.mpr ⟨j, hj, hmem⟩)
          have hnot_Icc : ¬ (a j ≤ lam i₀ ∧ lam i₀ ≤ b j) := fun hIcc ↦
            hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIcc⟩)
          rcases not_and_or.mp hnot_Icc with h1 | h2
          · exact Or.inr (lt_of_not_ge h1)
          · exact Or.inl (lt_of_not_ge h2)
        have h_union : S₁ ∪ S₂ = S := by
          ext j
          simp only [Finset.mem_union, Finset.mem_filter, S₁, S₂]
          exact ⟨fun h ↦ h.elim And.left And.left,
            fun hj ↦ (h_split j hj).elim (fun h1 ↦ Or.inl ⟨hj, h1⟩) (fun h2 ↦ Or.inr ⟨hj, h2⟩)⟩
        have h_disj_S : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ by
          have h1 : b j < lam i₀ := (Finset.mem_filter.mp hj₁).2
          have h2 : lam i₀ < a j := (Finset.mem_filter.mp hj₂).2
          linarith [hab j]
        have h_card_add : S.card = S₁.card + S₂.card := by
          rw [← h_union, Finset.card_union_of_disjoint h_disj_S]
        obtain ⟨j₁, hj₁S, hj₁A⟩ := Finset.exists_mem_eq_inf' hS a
        have hj₁_mem : j₁ ∈ S₁ := Finset.mem_filter.mpr ⟨hj₁S,
          (h_split j₁ hj₁S).resolve_right (by linarith)⟩
        obtain ⟨j₂, hj₂S, hj₂B⟩ := Finset.exists_mem_eq_sup' hS b
        have hj₂_mem : j₂ ∈ S₂ := Finset.mem_filter.mpr ⟨hj₂S,
          (h_split j₂ hj₂S).resolve_left (by linarith)⟩
        have hS₁_pos : 0 < S₁.card := Finset.card_pos.mpr ⟨j₁, hj₁_mem⟩
        have hS₂_pos : 0 < S₂.card := Finset.card_pos.mpr ⟨j₂, hj₂_mem⟩
        have h_disj_F : Disjoint (S₁.biUnion F) (S₂.biUnion F) :=
          Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
            obtain ⟨u₁, hu₁, hi_u₁⟩ := Finset.mem_biUnion.mp hi₁
            obtain ⟨u₂, hu₂, hi_u₂⟩ := Finset.mem_biUnion.mp hi₂
            have hbu₁ : b u₁ < lam i₀ := (Finset.mem_filter.mp hu₁).2
            have hau₂ : lam i₀ < a u₂ := (Finset.mem_filter.mp hu₂).2
            have hiu₁ : lam i ≤ b u₁ := (Finset.mem_filter.mp hi_u₁).2.2
            have hiu₂ : a u₂ ≤ lam i := (Finset.mem_filter.mp hi_u₂).2.1
            linarith
        have h_biUnion : (S.biUnion F).card = (S₁.biUnion F).card + (S₂.biUnion F).card := by
          rw [← h_union, Finset.union_biUnion, Finset.card_union_of_disjoint h_disj_F]
        rw [h_card_add, h_biUnion]
        exact add_le_add (ih S₁.card (by omega) S₁ rfl) (ih S₂.card (by omega) S₂ rfl)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
      exact Nat.zero_le _

/-- Existence of a one-to-one eigenvalue-to-interval pairing permutation from the interval-hull
eigenvalue count condition, via Hall's Marriage Theorem
(`Finset.all_card_le_biUnion_card_iff_existsInjective'`). -/
theorem exists_perm_mem_Icc_of_interval_hull_count {n : ℕ}
    (a b lam : Fin n → ℝ) (hab : ∀ j : Fin n, a j ≤ b j)
    (h_hull : ∀ (J : Finset (Fin n)) (hJ : J.Nonempty),
      J.card ≤ (Finset.univ.filter fun i : Fin n ↦
        lam i ∈ Set.Icc (J.inf' hJ a) (J.sup' hJ b)).card) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, lam (π j) ∈ Set.Icc (a j) (b j) := by
  classical
  have hHall := hall_condition_of_interval_hull_count a b lam hab h_hull
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective'
      (fun j ↦ Finset.univ.filter fun i : Fin n ↦ lam i ∈ Set.Icc (a j) (b j))).mp hHall
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), fun j ↦ ?_⟩
  rw [Equiv.ofBijective_apply]
  exact (Finset.mem_filter.mp (hf_mem j)).2

/-- **Theorem 3.2** (Eq. (14)):
Let $0 < \lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ be the eigenvalues of the preconditioned
Galerkin stiffness matrix $\mathbf{B}_n^{-1}\mathbf{A}_n$. For bounded, uniformly positive,
measurable coefficients $g$ and $k$, there exists a permutation $\pi \in S_n$ such that
$$\lambda_{\pi(j)} \in \left[\inf_{x \in \mathcal{T}_j} \frac{k(x)}{g(x)},\;
\sup_{x \in \mathcal{T}_j} \frac{k(x)}{g(x)}\right], \quad j = 1, \dots, n.$$ -/
theorem preconditioned_matrix_eigenvalue_localization (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (hT_ne : ∀ j : Fin n, (T j).Nonempty)
    {g k : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ Mg Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin n, T j, c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ Mg)
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin n, T j, |k x| ≤ Mk)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n,
      preconditionedMatrixEigenvalues Ω g k ϕ hB (π j) ∈
        Set.Icc
          (sInf ((fun x ↦ k x / g x) '' T j))
          (sSup ((fun x ↦ k x / g x) '' T j)) := by
  classical
  let r : EuclideanPlane → ℝ := fun x ↦ k x / g x
  let a : Fin n → ℝ := fun j ↦ sInf (r '' T j)
  let b : Fin n → ℝ := fun j ↦ sSup (r '' T j)
  have hr_bddAbove : ∀ j : Fin n, BddAbove (r '' T j) := fun j ↦
    bddAbove_ratio_image hc₀
      (fun x hx ↦ hg_low x (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
      (fun x hx ↦ hk_bound x (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
  have hr_bddBelow : ∀ j : Fin n, BddBelow (r '' T j) := fun j ↦
    bddBelow_ratio_image hc₀
      (fun x hx ↦ hg_low x (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
      (fun x hx ↦ hk_bound x (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
  have hab : ∀ j : Fin n, a j ≤ b j := fun j ↦ by
    obtain ⟨x₀, hx₀⟩ := hT_ne j
    exact (csInf_le (hr_bddBelow j) ⟨x₀, hx₀, rfl⟩).trans
      (le_csSup (hr_bddAbove j) ⟨x₀, hx₀, rfl⟩)
  refine exists_perm_mem_Icc_of_interval_hull_count a b
    (preconditionedMatrixEigenvalues Ω g k ϕ hB) hab fun J hJ ↦ ?_
  have hU_sub : (Ω : Set EuclideanPlane) ∪ supportUnion T J ⊆
      (Ω : Set EuclideanPlane) ∪ ⋃ i : Fin n, T i :=
    Set.union_subset_union_right _ fun x hx ↦ by
      obtain ⟨j, _, hxj⟩ := (mem_supportUnion_iff T J x).mp hx
      exact Set.mem_iUnion.mpr ⟨j, hxj⟩
  have hlem := eigenvalue_count_in_support_union_interval Ω hT_meas hT_ne hJ hg_meas hk_meas hc₀
    (fun x hx ↦ hg_low x (hU_sub hx)) hg_high (fun x hx ↦ hk_bound x (hU_sub hx)) ϕ hT_supp hB
  have hU_ne : (supportUnion T J).Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hJ
    obtain ⟨x₀, hx₀⟩ := hT_ne j₀
    exact ⟨x₀, subset_supportUnion T hj₀ hx₀⟩
  have hinf_le : J.inf' hJ a ≤ sInf (r '' supportUnion T J) := by
    refine le_csInf (hU_ne.image r) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hjJ, hxj⟩ := (mem_supportUnion_iff T J x).mp hx
    exact (Finset.inf'_le a hjJ).trans (csInf_le (hr_bddBelow j) ⟨x, hxj, rfl⟩)
  have hsup_le : sSup (r '' supportUnion T J) ≤ J.sup' hJ b := by
    refine csSup_le (hU_ne.image r) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, hjJ, hxj⟩ := (mem_supportUnion_iff T J x).mp hx
    exact (le_csSup (hr_bddAbove j) ⟨x, hxj, rfl⟩).trans (Finset.le_sup' b hjJ)
  refine hlem.trans (Finset.card_le_card fun i hi ↦ ?_)
  rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hinf_le.trans h1, h2.trans hsup_le⟩

/-- **Theorem 2.2** (Eq. (10)):
Let $0 < \lambda_1 \le \lambda_2 \le \dots \le \lambda_n$ be the eigenvalues of the
Laplacian-preconditioned Galerkin stiffness matrix $\mathbf{L}_n^{-1}\mathbf{A}_n$ ($g(x) = 1$).
Then there exists a permutation $\pi \in S_n$ such that
$$\lambda_{\pi(j)} \in \left[\inf_{x \in \mathcal{T}_j} k(x),\;
\sup_{x \in \mathcal{T}_j} k(x)\right], \quad j = 1, \dots, n.$$ -/
theorem laplacian_preconditioned_matrix_eigenvalue_localization (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (hT_ne : ∀ j : Fin n, (T j).Nonempty)
    {k : EuclideanPlane → ℝ}
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {Mk : ℝ}
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin n, T j, |k x| ≤ Mk)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (hL : (laplacianStiffnessMatrix Ω ϕ).PosDef) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n,
      preconditionedMatrixEigenvalues Ω (fun _ ↦ 1) k ϕ hL (π j) ∈
        Set.Icc (sInf (k '' T j)) (sSup (k '' T j)) := by
  have h := preconditioned_matrix_eigenvalue_localization Ω hT_meas hT_ne
    aestronglyMeasurable_const hk_meas zero_lt_one
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hk_bound ϕ hT_supp hL
  simpa only [div_one] using h

/-- **Corollary 3.3 (Loose Nodal Value Pairing Bound)** (Eq. (15)):
Under the assumptions of Theorem 3.2, for any chosen nodal points $\hat{x}_j \in \mathcal{T}_j$
($j = 1, \dots, n$) and ratio function $r(x) = k(x) / g(x)$, the paired eigenvalues
$\lambda_{\pi(j)}$ of $\mathbf{B}_n^{-1}\mathbf{A}_n$ satisfy
$$|\lambda_{\pi(j)} - r(\hat{x}_j)| \le \sup_{x \in \mathcal{T}_j} |r(x) - r(\hat{x}_j)|,
\quad j = 1, \dots, n.$$ -/
theorem eigenvalue_nodal_value_pairing_loose (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    {x_hat : Fin n → EuclideanPlane} (hx_hat : ∀ j : Fin n, x_hat j ∈ T j)
    {g k : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ Mg Mk : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin n, T j, c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ Mg)
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin n, T j, |k x| ≤ Mk)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n,
      |preconditionedMatrixEigenvalues Ω g k ϕ hB (π j) - k (x_hat j) / g (x_hat j)| ≤
        sSup ((fun x ↦ |k x / g x - k (x_hat j) / g (x_hat j)|) '' T j) := by
  have hT_ne : ∀ j : Fin n, (T j).Nonempty := fun j ↦ ⟨x_hat j, hx_hat j⟩
  obtain ⟨π, hπ⟩ := preconditioned_matrix_eigenvalue_localization Ω hT_meas hT_ne
    hg_meas hk_meas hc₀ hg_low hg_high hk_bound ϕ hT_supp hB
  refine ⟨π, fun j ↦ ?_⟩
  let r : EuclideanPlane → ℝ := fun x ↦ k x / g x
  let M_j := sSup ((fun x ↦ |r x - r (x_hat j)|) '' T j)
  have h_bdd : BddAbove ((fun x ↦ |r x - r (x_hat j)|) '' T j) :=
    bddAbove_abs_ratio_sub_image hc₀
      (fun x hx ↦ hg_low x (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
      (fun x hx ↦ hk_bound x (Or.inr (Set.mem_iUnion.mpr ⟨j, hx⟩)))
      (r (x_hat j))
  have hlow : r (x_hat j) - M_j ≤ sInf (r '' T j) := by
    refine le_csInf ⟨r (x_hat j), x_hat j, hx_hat j, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : |r x - r (x_hat j)| ≤ M_j := le_csSup h_bdd ⟨x, hx, rfl⟩
    linarith [(abs_le.mp h1).1]
  have hhigh : sSup (r '' T j) ≤ r (x_hat j) + M_j := by
    refine csSup_le ⟨r (x_hat j), x_hat j, hx_hat j, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 : |r x - r (x_hat j)| ≤ M_j := le_csSup h_bdd ⟨x, hx, rfl⟩
    linarith [(abs_le.mp h1).2]
  rcases hπ j with ⟨hπ_low, hπ_high⟩
  rw [abs_le]
  constructor <;> linarith

/-- Second-order $C^2$ Taylor oscillation bound on a bounded convex set $\mathcal{T} \subseteq
\mathbb{R}^2$ (Eq. (16)): for any $\hat{x} \in \mathcal{T}$
and $r \in C^2(\mathcal{T})$ with bounded second derivative on $\mathcal{T}$,
$$\sup_{x \in \mathcal{T}} |r(x) - r(\hat{x})| \le
\mathrm{diam}(\mathcal{T})\,\|\nabla r(\hat{x})\| +
\frac{1}{2}\,\mathrm{diam}(\mathcal{T})^2 \sup_{x \in \mathcal{T}} \|D^2 r(x)\|.$$ -/
theorem second_order_taylor_bound_on_convex {T : Set EuclideanPlane}
    (hT_conv : Convex ℝ T) (hT_bdd : Bornology.IsBounded T)
    {x₀ : EuclideanPlane} (hx₀ : x₀ ∈ T)
    {r : EuclideanPlane → ℝ} (hr_c2 : ∀ x ∈ T, ContDiffAt ℝ 2 r x)
    {M₂ : ℝ} (hr_d2_bdd : ∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ r) x‖ ≤ M₂) :
    sSup ((fun x ↦ |r x - r x₀|) '' T) ≤
      Metric.diam T * ‖fderiv ℝ r x₀‖ +
        (1 / 2 : ℝ) * (Metric.diam T) ^ 2 *
          sSup ((fun x ↦ ‖fderiv ℝ (fderiv ℝ r) x‖) '' T) := by
  set D₂ := sSup ((fun x ↦ ‖fderiv ℝ (fderiv ℝ r) x‖) '' T)
  have hD₂_bdd : BddAbove ((fun x ↦ ‖fderiv ℝ (fderiv ℝ r) x‖) '' T) := by
    refine ⟨M₂, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hr_d2_bdd x hx
  have hD₂_nonneg : 0 ≤ D₂ :=
    (norm_nonneg (fderiv ℝ (fderiv ℝ r) x₀)).trans
      (le_csSup hD₂_bdd (Set.mem_image_of_mem _ hx₀))
  have hpt : ∀ x ∈ T, |r x - r x₀| ≤
      Metric.diam T * ‖fderiv ℝ r x₀‖ + (1 / 2 : ℝ) * (Metric.diam T) ^ 2 * D₂ := by
    intro x hx
    set v := x - x₀
    set γ : ℝ → EuclideanPlane := fun t ↦ x₀ + t • v
    have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ T := fun t ht ↦ by
      have : γ t = (1 - t) • x₀ + t • x := by
        simp only [γ, v, smul_sub, sub_smul, one_smul]; abel
      rw [this]
      exact hT_conv hx₀ hx (by linarith [ht.2]) ht.1 (by ring)
    have hγ_deriv (t : ℝ) := by
      have h := ((hasDerivAt_id t).smul_const v).const_add x₀
      rw [one_smul] at h
      exact h
    set Φ : ℝ → ℝ := fun t ↦ r (γ t) - r x₀ - t * fderiv ℝ r x₀ v
    set Φ' : ℝ → ℝ := fun t ↦ fderiv ℝ r (γ t) v - fderiv ℝ r x₀ v
    have hΦ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := fun t ht ↦ by
      have hr_diff : DifferentiableAt ℝ r (γ t) :=
        (hr_c2 (γ t) (hγ_mem t ht)).differentiableAt (by decide)
      have h1 : HasDerivAt (fun s ↦ r (γ s)) (fderiv ℝ r (γ t) v) t :=
        hr_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
      have h2 : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ r x₀ v) (fderiv ℝ r x₀ v) t := by
        simpa using (hasDerivAt_id t).mul_const (fderiv ℝ r x₀ v)
      exact (h1.sub_const (r x₀)).sub h2
    have hΦ'_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |Φ' t| ≤ (D₂ * ‖v‖ ^ 2) * t := fun t ht ↦ by
      have h_fderiv_diff : ∀ z ∈ T, DifferentiableAt ℝ (fderiv ℝ r) z := fun z hz ↦
        ((hr_c2 z hz).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
      have h_mvt : ‖fderiv ℝ r (γ t) - fderiv ℝ r x₀‖ ≤ D₂ * ‖γ t - x₀‖ :=
        hT_conv.norm_image_sub_le_of_norm_fderiv_le h_fderiv_diff
          (fun z hz ↦ le_csSup hD₂_bdd (Set.mem_image_of_mem _ hz)) hx₀ (hγ_mem t ht)
      have hγ_sub : ‖γ t - x₀‖ = t * ‖v‖ := by
        simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [hγ_sub] at h_mvt
      calc |Φ' t| = ‖(fderiv ℝ r (γ t) - fderiv ℝ r x₀) v‖ := Real.norm_eq_abs _
        _ ≤ ‖fderiv ℝ r (γ t) - fderiv ℝ r x₀‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
        _ ≤ (D₂ * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right h_mvt (norm_nonneg v)
        _ = (D₂ * ‖v‖ ^ 2) * t := by ring
    set C := D₂ * ‖v‖ ^ 2
    have hquad_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * C * s ^ 2) (C * t) t :=
        fun t ↦ by
      have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert hpow.const_mul ((1 / 2 : ℝ) * C) using 1
      ring
    have hψ_pos : Φ 1 ≤ (1 / 2 : ℝ) * C := by
      set ψ_pos : ℝ → ℝ := fun t ↦ Φ t - (1 / 2 : ℝ) * C * t ^ 2
      have h_antitone : AntitoneOn ψ_pos (Set.Icc (0 : ℝ) 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
          (fun t ht ↦ ((hΦ_deriv t ht).sub (hquad_deriv t)).continuousAt.continuousWithinAt)
          (fun t ht ↦ ((hΦ_deriv t (interior_subset ht)).sub (hquad_deriv t)).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        have h := (abs_le.mp (hΦ'_bound t (interior_subset ht))).2
        linarith
      have h10 := h_antitone (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
      have hψ0 : ψ_pos 0 = 0 := by simp [ψ_pos, Φ, γ]
      have hψ1 : ψ_pos 1 = Φ 1 - (1 / 2 : ℝ) * C := by simp [ψ_pos]
      linarith
    have hψ_neg : -(1 / 2 : ℝ) * C ≤ Φ 1 := by
      set ψ_neg : ℝ → ℝ := fun t ↦ -Φ t - (1 / 2 : ℝ) * C * t ^ 2
      have h_antitone : AntitoneOn ψ_neg (Set.Icc (0 : ℝ) 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
          (fun t ht ↦ ((hΦ_deriv t ht).neg.sub (hquad_deriv t)).continuousAt.continuousWithinAt)
          (fun t ht ↦
            ((hΦ_deriv t (interior_subset ht)).neg.sub (hquad_deriv t)).hasDerivWithinAt)
          (fun t ht ↦ ?_)
        have h := (abs_le.mp (hΦ'_bound t (interior_subset ht))).1
        linarith
      have h10 := h_antitone (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
      have hψ0 : ψ_neg 0 = 0 := by simp [ψ_neg, Φ, γ]
      have hψ1 : ψ_neg 1 = -Φ 1 - (1 / 2 : ℝ) * C := by simp [ψ_neg]
      linarith
    have hΦ1_abs : |Φ 1| ≤ (1 / 2 : ℝ) * C := abs_le.mpr ⟨by linarith, hψ_pos⟩
    have hΦ1_eq : r x - r x₀ = fderiv ℝ r x₀ v + Φ 1 := by
      simp only [Φ, γ, one_smul, one_mul, v, add_sub_cancel]
    have hv_le : ‖v‖ ≤ Metric.diam T := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hT_bdd hx hx₀
    calc |r x - r x₀| = |fderiv ℝ r x₀ v + Φ 1| := by rw [hΦ1_eq]
      _ ≤ |fderiv ℝ r x₀ v| + |Φ 1| := abs_add_le _ _
      _ ≤ ‖fderiv ℝ r x₀‖ * ‖v‖ + (1 / 2 : ℝ) * (D₂ * ‖v‖ ^ 2) := by
          refine add_le_add ?_ hΦ1_abs
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ Metric.diam T * ‖fderiv ℝ r x₀‖ + (1 / 2 : ℝ) * (Metric.diam T) ^ 2 * D₂ := by
          have h1 : ‖fderiv ℝ r x₀‖ * ‖v‖ ≤ Metric.diam T * ‖fderiv ℝ r x₀‖ := by
            rw [mul_comm (Metric.diam T)]
            exact mul_le_mul_of_nonneg_left hv_le (norm_nonneg _)
          have h2 : (1 / 2 : ℝ) * (D₂ * ‖v‖ ^ 2) ≤
              (1 / 2 : ℝ) * (Metric.diam T) ^ 2 * D₂ := by
            have hsq : ‖v‖ ^ 2 ≤ (Metric.diam T) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg v) hv_le 2
            nlinarith
          linarith
  exact csSup_le ⟨|r x₀ - r x₀|, Set.mem_image_of_mem _ hx₀⟩
    (by rintro _ ⟨x, hx, rfl⟩; exact hpt x hx)

/-- **Corollary 3.3 (Second-Order $C^2$ Taylor Nodal Pairing Bound)** (Eq. (16)):
Under the assumptions of Theorem 3.2, if each basis support $\mathcal{T}_j$ is convex and bounded
and the ratio function $r(x) = k(x) / g(x)$ is $C^2$ on $\mathcal{T}_j$ with bounded second
derivative on $\mathcal{T}_j$, then for any nodal points $\hat{x}_j \in \mathcal{T}_j$, the paired
eigenvalues $\lambda_{\pi(j)}$ of $\mathbf{B}_n^{-1}\mathbf{A}_n$ satisfy
$$|\lambda_{\pi(j)} - r(\hat{x}_j)| \le \sup_{x \in \mathcal{T}_j} |r(x) - r(\hat{x}_j)| \le
\mathrm{diam}(\mathcal{T}_j)\,\|\nabla r(\hat{x}_j)\| +
\frac{1}{2}\,\mathrm{diam}(\mathcal{T}_j)^2 \sup_{x \in \mathcal{T}_j} \|D^2 r(x)\|.$$ -/
theorem eigenvalue_nodal_value_pairing_taylor (Ω : Opens EuclideanPlane)
    {n : ℕ} {T : Fin n → Set EuclideanPlane} (hT_meas : ∀ j : Fin n, MeasurableSet (T j))
    (hT_conv : ∀ j : Fin n, Convex ℝ (T j))
    (hT_bdd : ∀ j : Fin n, Bornology.IsBounded (T j))
    {x_hat : Fin n → EuclideanPlane} (hx_hat : ∀ j : Fin n, x_hat j ∈ T j)
    {g k : EuclideanPlane → ℝ}
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ω : Set EuclideanPlane)))
    (hk_meas : AEStronglyMeasurable k (volume.restrict (Ω : Set EuclideanPlane)))
    {c₀ Mg Mk M₂ : ℝ} (hc₀ : 0 < c₀)
    (hg_low : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin n, T j, c₀ ≤ g x)
    (hg_high : ∀ x ∈ (Ω : Set EuclideanPlane), g x ≤ Mg)
    (hk_bound : ∀ x ∈ (Ω : Set EuclideanPlane) ∪ ⋃ j : Fin n, T j, |k x| ≤ Mk)
    (hr_c2 : ∀ j : Fin n, ∀ x ∈ T j, ContDiffAt ℝ 2 (fun y ↦ k y / g y) x)
    (hr_d2_bdd : ∀ j : Fin n, ∀ x ∈ T j, ‖fderiv ℝ (fderiv ℝ (fun y ↦ k y / g y)) x‖ ≤ M₂)
    (ϕ : Fin n → TauCeti.W1p0 volume Ω 2)
    (hT_supp : ∀ j : Fin n, ∀ᵐ x ∂volume.restrict (Ω : Set EuclideanPlane),
      x ∉ T j → TauCeti.W1p.gradient (ϕ j : TauCeti.W1p volume Ω 2) x = 0)
    (hB : (ellipticStiffnessMatrix Ω g ϕ).PosDef) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n,
      |preconditionedMatrixEigenvalues Ω g k ϕ hB (π j) - k (x_hat j) / g (x_hat j)| ≤
        sSup ((fun x ↦ |k x / g x - k (x_hat j) / g (x_hat j)|) '' T j) ∧
      sSup ((fun x ↦ |k x / g x - k (x_hat j) / g (x_hat j)|) '' T j) ≤
        Metric.diam (T j) * ‖fderiv ℝ (fun y ↦ k y / g y) (x_hat j)‖ +
          (1 / 2 : ℝ) * (Metric.diam (T j)) ^ 2 *
            sSup ((fun x ↦ ‖fderiv ℝ (fderiv ℝ (fun y ↦ k y / g y)) x‖) '' T j) := by
  obtain ⟨π, hπ⟩ := eigenvalue_nodal_value_pairing_loose Ω hT_meas hx_hat
    hg_meas hk_meas hc₀ hg_low hg_high hk_bound ϕ hT_supp hB
  exact ⟨π, fun j ↦ ⟨hπ j,
    second_order_taylor_bound_on_convex (hT_conv j) (hT_bdd j) (hx_hat j)
      (hr_c2 j) (hr_d2_bdd j)⟩⟩

end Papers.arxiv_2103_00849
