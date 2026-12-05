module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Lopez, Sabrina Francesca
   Pellegrino, "Computation of Eigenvalues for Nonlocal Models by Spectral Methods",
   arXiv:2105.14483v2, https://arxiv.org/abs/2105.14483. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2105_14483.VariationalTheory

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General Galerkin Spectral Approximation and Eigenpair Convergence

Formalization of Section 3 (general discrete variational problem `\eqref{eq:variat-discr}`, basis
expansion `\eqref{eq:Ftransf}`, generalized matrix eigenvalue problem `\eqref{eq:geneigpb}`,
and Lemma 2 `\label{lm:sort}`) and Subsection 3.1 (Definition 2 energy Ritz projection $P_N$,
Definition 3 interpolant $I_N$, Remark 2 `\eqref{eq:est1}`, Lemma 3 `\eqref{eq:est2}`, Aubin–Nitsche
Lemma 4 `\label{lm:L2proj}`, Theorem 3 `\label{th:conv}`, and Theorem 4 `\label{th:conveigenf}`)
of L. Lopez and S. F. Pellegrino, *Computation of Eigenvalues for Nonlocal Models by Spectral
Methods* (`arXiv:2105.14483v2`), under standard Lean axioms.

## Source correspondence & errata

* **Section 3** (`\eqref{eq:variat-discr}`, `\eqref{eq:Ftransf}`, `\eqref{eq:geneigpb}`,
  Lemma 2 `\label{lm:sort}`): `IsDiscreteWeakEigenpair`, `galerkinExpansion`,
  `galerkinStiffnessMatrix`, `galerkinMassMatrix`,
  `isDiscreteWeakEigenpair_galerkinExpansion_iff`, `discreteMinMaxEigenvalue`, and
  `peridynamicMinMaxEigenvalue_le_discreteMinMaxEigenvalue`.
* **Line 517 boundary-horizon erratum**: factoring out $+\beta \int_a^b \psi_k \psi_h\,dx$ with
  $\beta = \int_{B_\delta(0)} C(x)\,dx$ requires constant local horizon weight
  `peridynamicHorizonWeight Ω δ C x = β` on `Ω`
  (`galerkinStiffnessMatrix_eq_factored_of_const_horizon`), which fails near endpoints of a
  bounded interval `[a, b]` (`boundary_horizon_truncation_counterexample`).
* **Subsection 3.1** (Definition 2 `\eqref{eq:ort1}`–`\eqref{eq:ort2}`, Definition 3
  `\eqref{eq:IN}`, Remark 2 `\eqref{eq:est1}`, Lemma 3 `\eqref{eq:est2}`, Lemma 4
  `\label{lm:L2proj}`, Theorem 3 `\label{th:conv}`, Theorem 4 `\label{th:conveigenf}`):
  `IsEnergyRitzProjection`, `ritzProjection_pythagoras`, `ritzProjection_seminorm_minimizer`,
  `not_ritzProjection_iff_vNorm_minimizer`, `nodalInterpolant`,
  `ritzProjection_seminorm_le_interpolant`, `peridynamicSeminorm_le_of_l2_approx`,
  `aubinNitsche_l2_projection_bound`, `theorem3_eigenvalue_convergence`,
  `theorem4_eigenfunction_convergence`, and `witness_spectralConvergence_rankTwo`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2105_14483

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Topology

/-! ### Section 1: Discrete Galerkin Problem and Generalized Matrix Eigenvalue Equivalence -/
section DiscreteGalerkin

/-- Discrete Galerkin weak eigenvalue problem (`\eqref{eq:variat-discr}`) on `V_N ≤ L^2(Ω)`:
`w_N ∈ V_N`, `w_N ≠ 0`, and `a_C(w_N, v_N) = λ_N ⟪w_N, v_N⟫` for all `v_N ∈ V_N`. -/
def IsDiscreteWeakEigenpair (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (V_N : Submodule ℝ (L2Domain Ω)) (lamN : ℝ) (wN : L2Domain Ω) : Prop :=
  wN ∈ V_N ∧ wN ≠ 0 ∧
    ∀ vN ∈ V_N, peridynamicDirichletPairing Ω δ C wN vN = lamN * ⟪wN, vN⟫_ℝ

@[grind =]
theorem isDiscreteWeakEigenpair_iff {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    {V_N : Submodule ℝ (L2Domain Ω)} {lamN : ℝ} {wN : L2Domain Ω} :
    IsDiscreteWeakEigenpair Ω δ C V_N lamN wN ↔
      wN ∈ V_N ∧ wN ≠ 0 ∧
        ∀ vN ∈ V_N, peridynamicDirichletPairing Ω δ C wN vN = lamN * ⟪wN, vN⟫_ℝ :=
  Iff.rfl

theorem isDiscreteWeakEigenpair_iff_isGenEigenvec {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)}
    {lamN : ℝ} {wN : L2Domain Ω} :
    IsDiscreteWeakEigenpair Ω δ C V_N lamN wN ↔
      (peridynamicDirichletForm Ω δ C hΩ hC).IsGenEigenvec (l2InnerBilinForm Ω) V_N lamN wN := by
  rw [isDiscreteWeakEigenpair_iff, LinearMap.BilinForm.isGenEigenvec_iff,
    LinearMap.BilinForm.mem_genEigenspace_iff]
  simp only [peridynamicDirichletForm_apply, l2InnerBilinForm_apply]
  tauto

theorem IsDiscreteWeakEigenpair.nonneg {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)} {lamN : ℝ}
    {wN : L2Domain Ω} (hw : IsDiscreteWeakEigenpair Ω δ C V_N lamN wN) : 0 ≤ lamN := by
  have h1 := hw.2.2 wN hw.1
  rw [real_inner_self_eq_norm_sq] at h1
  have hnn := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC wN
  rw [peridynamicDirichletForm_apply] at hnn
  nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hw.2.1)]

/-- Finite basis expansion (`\eqref{eq:Ftransf}`): `w_N = ∑_h w̃_h ψ_h`. -/
def galerkinExpansion {Ω : Set ℝ} {ι : Type*} [Fintype ι] (ψ : ι → L2Domain Ω) (wTilde : ι → ℝ) :
    L2Domain Ω :=
  ∑ h : ι, wTilde h • ψ h

@[simp, grind =]
theorem galerkinExpansion_apply {Ω : Set ℝ} {ι : Type*} [Fintype ι] (ψ : ι → L2Domain Ω)
    (wTilde : ι → ℝ) :
    galerkinExpansion ψ wTilde = ∑ h : ι, wTilde h • ψ h := rfl

/-- Galerkin stiffness matrix `A` (`\eqref{eq:geneigpb}`): `A_{k,h} = a_C(ψ_h, ψ_k)`. -/
def galerkinStiffnessMatrix (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) {ι : Type*}
    (ψ : ι → L2Domain Ω) : Matrix ι ι ℝ :=
  Matrix.of fun k h ↦ peridynamicDirichletPairing Ω δ C (ψ h) (ψ k)

@[simp, grind =]
theorem galerkinStiffnessMatrix_apply (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) {ι : Type*}
    (ψ : ι → L2Domain Ω) (k h : ι) :
    galerkinStiffnessMatrix Ω δ C ψ k h = peridynamicDirichletPairing Ω δ C (ψ h) (ψ k) := rfl

/-- Galerkin mass matrix `M` (`\eqref{eq:geneigpb}`): `M_{k,h} = ⟪ψ_h, ψ_k⟫`. -/
def galerkinMassMatrix (Ω : Set ℝ) {ι : Type*} (ψ : ι → L2Domain Ω) : Matrix ι ι ℝ :=
  Matrix.of fun k h ↦ ⟪ψ h, ψ k⟫_ℝ

@[simp, grind =]
theorem galerkinMassMatrix_apply (Ω : Set ℝ) {ι : Type*} (ψ : ι → L2Domain Ω) (k h : ι) :
    galerkinMassMatrix Ω ψ k h = ⟪ψ h, ψ k⟫_ℝ := rfl

/-- **Equivalence of `\eqref{eq:variat-discr}` and `\eqref{eq:geneigpb}`**: for a linearly
independent basis `ψ` spanning `V_N`, `w_N = ∑_h w̃_h ψ_h` solves the discrete weak eigenvalue
problem iff `w̃ ≠ 0` and `A w̃ = λ_N M w̃`. -/
theorem isDiscreteWeakEigenpair_galerkinExpansion_iff {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {ι : Type*} [Fintype ι]
    {ψ : ι → L2Domain Ω} (hli : LinearIndependent ℝ ψ) {V_N : Submodule ℝ (L2Domain Ω)}
    (hspan : Submodule.span ℝ (Set.range ψ) = V_N) (lamN : ℝ) (wTilde : ι → ℝ) :
    IsDiscreteWeakEigenpair Ω δ C V_N lamN (galerkinExpansion ψ wTilde) ↔
      wTilde ≠ 0 ∧
        (galerkinStiffnessMatrix Ω δ C ψ).mulVec wTilde =
          lamN • (galerkinMassMatrix Ω ψ).mulVec wTilde := by
  let a := peridynamicDirichletForm Ω δ C hΩ hC
  have hmem : galerkinExpansion ψ wTilde ∈ V_N := by
    rw [← hspan, galerkinExpansion_apply]
    exact (Submodule.span ℝ (Set.range ψ)).sum_mem (t := Finset.univ) fun h _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)
  have hne_iff : galerkinExpansion ψ wTilde ≠ 0 ↔ wTilde ≠ 0 := by
    rw [ne_eq, ne_eq, not_iff_not, galerkinExpansion_apply]
    exact ⟨fun h ↦ funext (Fintype.linearIndependent_iff.mp hli wTilde h), fun h ↦ by simp [h]⟩
  have hlhs : ∀ k : ι,
      peridynamicDirichletPairing Ω δ C (galerkinExpansion ψ wTilde) (ψ k) =
        ((galerkinStiffnessMatrix Ω δ C ψ).mulVec wTilde) k := fun k ↦ by
    have h1 : peridynamicDirichletPairing Ω δ C (galerkinExpansion ψ wTilde) (ψ k) =
        a (∑ h : ι, wTilde h • ψ h) (ψ k) := rfl
    rw [h1, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, galerkinStiffnessMatrix_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrhs : ∀ k : ι,
      lamN * ⟪galerkinExpansion ψ wTilde, ψ k⟫_ℝ =
        (lamN • (galerkinMassMatrix Ω ψ).mulVec wTilde) k := fun k ↦ by
    rw [galerkinExpansion_apply, sum_inner]
    simp only [inner_smul_left, conj_trivial, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
      dotProduct, galerkinMassMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [isDiscreteWeakEigenpair_iff, hne_iff]
  refine ⟨fun ⟨_, hwne, hvar⟩ ↦ ⟨hwne, funext fun k ↦ ?_⟩,
    fun ⟨hwne, hmat⟩ ↦ ⟨hmem, hwne, fun vN hvN ↦ ?_⟩⟩
  · have hk_mem : ψ k ∈ V_N := by rw [← hspan]; exact Submodule.subset_span ⟨k, rfl⟩
    exact (hlhs k).symm.trans ((hvar (ψ k) hk_mem).trans (hrhs k))
  · rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hvN
    obtain ⟨c, rfl⟩ := hvN
    have h1 : peridynamicDirichletPairing Ω δ C (⇑(galerkinExpansion ψ wTilde))
        (⇑(∑ k : ι, c k • ψ k)) = a (galerkinExpansion ψ wTilde) (∑ k : ι, c k • ψ k) := rfl
    rw [h1, map_sum]
    simp only [map_smul, smul_eq_mul, inner_sum, inner_smul_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk := congr_fun hmat k
    rw [← hlhs k, ← hrhs k] at hk
    calc c k * peridynamicDirichletPairing Ω δ C (galerkinExpansion ψ wTilde) (ψ k)
        = c k * (lamN * ⟪galerkinExpansion ψ wTilde, ψ k⟫_ℝ) := by rw [hk]
      _ = lamN * (c k * ⟪galerkinExpansion ψ wTilde, ψ k⟫_ℝ) := by ring

/-- When `{ψ_h}` is an orthogonal basis of nonzero functions in `L^2(Ω)`, `M` is diagonal and
strictly positive definite (`Matrix.PosDef`). -/
theorem isDiag_and_posDef_galerkinMassMatrix {Ω : Set ℝ} {ι : Type*} [Finite ι]
    {ψ : ι → L2Domain Ω} (horth : ∀ h k, h ≠ k → ⟪ψ h, ψ k⟫_ℝ = 0) (hne : ∀ h, ψ h ≠ 0) :
    (galerkinMassMatrix Ω ψ).IsDiag ∧ (galerkinMassMatrix Ω ψ).PosDef := by
  have : Fintype ι := Fintype.ofFinite ι
  have hdiag : (galerkinMassMatrix Ω ψ).IsDiag := fun k h hkh ↦ horth h k hkh.symm
  refine ⟨hdiag, ?_⟩
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext k h; simp [galerkinMassMatrix_apply, real_inner_comm]
  · intro x hx
    obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx
    have hsum : star x ⬝ᵥ (galerkinMassMatrix Ω ψ).mulVec x =
        ∑ k : ι, x k ^ 2 * ‖ψ k‖ ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, galerkinMassMatrix_apply, star_trivial]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single k
        (fun h _ hhk ↦ by rw [horth h k hhk]; ring)
        (fun hk ↦ absurd (Finset.mem_univ k) hk), real_inner_self_eq_norm_sq]
      ring
    rw [hsum]
    exact Finset.sum_pos' (fun k _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i, Finset.mem_univ i, mul_pos (sq_pos_of_ne_zero hxi)
        (sq_pos_of_pos (norm_pos_iff.mpr (hne i)))⟩

/-- **Interior-horizon stiffness splitting** (validating line 517 when `peridynamicHorizonWeight`
is constant `β` on `Ω`):
`a_{k,h} = -∫_Ω ψ_k(x) (∫_{Ω ∩ B_δ(x)} C(x-x') ψ_h(x') dx') dx + β ⟪ψ_h, ψ_k⟫`. -/
theorem galerkinStiffnessMatrix_eq_factored_of_const_horizon {Ω : Set ℝ} (hΩ : volume Ω < ⊤)
    {δ : ℝ} {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {β : ℝ}
    (hconst : ∀ x ∈ Ω, peridynamicHorizonWeight Ω δ C x = β) (hΩ_meas : MeasurableSet Ω)
    {ι : Type*} (ψ : ι → L2Domain Ω) (k h : ι) :
    galerkinStiffnessMatrix Ω δ C ψ k h =
      -(∫ x in Ω, ψ k x * ∫ x' in peridynamicBall Ω δ x, C (x - x') * ψ h x') +
        β * ⟪ψ h, ψ k⟫_ℝ := by
  let μ := volume.restrict Ω
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.ne
  have hM := hC.exists_bound.choose_spec.2
  have h1 : galerkinStiffnessMatrix Ω δ C ψ k h =
      ∫ x in Ω, (-peridynamicOp Ω δ C (ψ h) x) * ψ k x :=
    (integral_neg_peridynamicOp_mul_eq hΩ hC (Lp.memLp (ψ h)) (Lp.memLp (ψ k))).symm
  have hK_int (x : ℝ) : Integrable (fun x' ↦ C (x - x') * ψ h x')
      (volume.restrict (peridynamicBall Ω δ x)) := by
    have hsub : peridynamicBall Ω δ x ⊆ Ω := peridynamicBall_subset Ω δ x
    refine (((Lp.memLp (ψ h)).integrable one_le_two).mono_measure
      (Measure.restrict_mono hsub le_rfl)).abs.const_mul hC.exists_bound.choose |>.mono'
      ((hC.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable (ψ h)).mono_measure (Measure.restrict_mono hsub le_rfl)))
      (ae_of_all _ fun x' ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM (x - x')) (abs_nonneg _)
  have hC_int (x : ℝ) : Integrable (fun x' ↦ C (x - x'))
      (volume.restrict (peridynamicBall Ω δ x)) := by
    have hsub : peridynamicBall Ω δ x ⊆ Ω := peridynamicBall_subset Ω δ x
    have hfin : IsFiniteMeasure (volume.restrict (peridynamicBall Ω δ x)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono hsub).trans_lt hΩ).ne
    exact (integrable_const hC.exists_bound.choose).mono'
      (hC.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun x' ↦ by rw [Real.norm_eq_abs]; exact hM (x - x'))
  have hpoint : ∀ x ∈ Ω, (-peridynamicOp Ω δ C (ψ h) x) * ψ k x =
      -(ψ k x * ∫ x' in peridynamicBall Ω δ x, C (x - x') * ψ h x') +
        β * (ψ h x * ψ k x) := fun x hx ↦ by
    rw [peridynamicOp_apply]
    have hsub : ∫ x' in peridynamicBall Ω δ x, C (x' - x) * (ψ h x' - ψ h x) =
        (∫ x' in peridynamicBall Ω δ x, C (x - x') * ψ h x') -
          (∫ x' in peridynamicBall Ω δ x, C (x - x')) * ψ h x := by
      have hcongr : ∫ x' in peridynamicBall Ω δ x, C (x' - x) * (ψ h x' - ψ h x) =
          ∫ x' in peridynamicBall Ω δ x, (C (x - x') * ψ h x' - C (x - x') * ψ h x) :=
        integral_congr_ae (ae_of_all _ fun x' ↦ by
          dsimp only; rw [show x' - x = -(x - x') by ring, hC.even]; ring)
      rw [hcongr, integral_sub (hK_int x) ((hC_int x).mul_const (ψ h x)), integral_mul_const]
    have hw : (∫ x' in peridynamicBall Ω δ x, C (x - x')) = β := by
      have hcongr : ∫ x' in peridynamicBall Ω δ x, C (x - x') =
          peridynamicHorizonWeight Ω δ C x :=
        integral_congr_ae (ae_of_all _ fun x' ↦ by
          dsimp only; rw [show x - x' = -(x' - x) by ring, hC.even])
      rw [hcongr, hconst x hx]
    rw [hsub, hw]; ring
  have hint_prod : Integrable (fun x ↦ ψ h x * ψ k x) μ :=
    (memLp_one_iff_integrable.mp ((Lp.memLp (ψ h)).mul (Lp.memLp (ψ k)))).congr
      (ae_of_all _ fun _ ↦ rfl)
  have hint_lhs : Integrable (fun x ↦ (-peridynamicOp Ω δ C (ψ h) x) * ψ k x) μ := by
    have hprod := integrable_peridynamic_ibp_prod (δ := δ) hΩ hC.measurable ⟨_, hM⟩
      (Lp.memLp (ψ h)) (Lp.memLp (ψ k))
    refine hprod.integral_prod_left.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [peridynamicOp_eq_neg_nonlocalOperator, TauCeti.PDE.nonlocalOperator_apply,
      show (fun y ↦ (ψ h x - ψ h y) * ψ k x * peridynamicKernel δ C x y) =
        fun y ↦ ((ψ h x - ψ h y) * peridynamicKernel δ C x y) * ψ k x from funext fun y ↦ by ring,
      integral_mul_const]
    ring
  have hint_sub : IntegrableOn
      ((fun x ↦ -peridynamicOp Ω δ C (ψ h) x * ψ k x) - fun x ↦ β * (ψ h x * ψ k x)) Ω volume :=
    hint_lhs.sub (hint_prod.const_mul β)
  have hint_1 : IntegrableOn
      (fun x ↦ -(ψ k x * ∫ x' in peridynamicBall Ω δ x, C (x - x') * ψ h x')) Ω volume :=
    hint_sub.congr_fun (fun x hx ↦ by rw [Pi.sub_apply]; linarith [hpoint x hx]) hΩ_meas
  rw [h1, setIntegral_congr_fun hΩ_meas hpoint,
    integral_add hint_1 (hint_prod.const_mul β),
    integral_neg, integral_const_mul, L2.inner_def]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

/-- **Boundary-truncation counterexample to line 517**: on `[0, 2π]` with `C ≡ 1` and `δ = π`, at
`x = 0` the truncated horizon weight is `∫_{[0, π]} 1 = π`, whereas `β = ∫_{[-π, π]} 1 = 2π`. -/
theorem boundary_horizon_truncation_counterexample :
    let Ω := Set.Icc (0 : ℝ) (2 * Real.pi)
    let C : ℝ → ℝ := fun _ ↦ 1
    peridynamicHorizonWeight Ω Real.pi C 0 = Real.pi ∧
      (∫ y in Metric.closedBall (0 : ℝ) Real.pi, C y) = 2 * Real.pi ∧
      peridynamicHorizonWeight Ω Real.pi C 0 ≠
        ∫ y in Metric.closedBall (0 : ℝ) Real.pi, C y := by
  intro Ω C
  have hball : peridynamicBall Ω Real.pi 0 = Set.Icc 0 Real.pi := by
    ext y
    simp only [mem_peridynamicBall_iff, Ω, Set.mem_Icc, sub_zero]
    constructor
    · rintro ⟨⟨hy0, _⟩, hyabs⟩; exact ⟨hy0, (abs_le.mp hyabs).2⟩
    · rintro ⟨hy0, hypi⟩
      exact ⟨⟨hy0, by linarith [Real.pi_pos]⟩, abs_le.mpr ⟨by linarith [Real.pi_pos], hypi⟩⟩
  have hw0 : peridynamicHorizonWeight Ω Real.pi C 0 = Real.pi := by
    change ∫ x' in peridynamicBall Ω Real.pi 0, C (x' - 0) = Real.pi
    rw [hball, setIntegral_const, Measure.real, Real.volume_Icc,
      sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le, smul_eq_mul, mul_one]
  have hbeta : (∫ y in Metric.closedBall (0 : ℝ) Real.pi, C y) = 2 * Real.pi := by
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add, setIntegral_const, Measure.real,
      Real.volume_Icc, sub_neg_eq_add, ← two_mul,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
  exact ⟨hw0, hbeta, by linarith [Real.pi_pos]⟩

end DiscreteGalerkin

/-! ### Section 2: Discrete Courant–Fischer Min-Max and Lemma 2 (`\label{lm:sort}`) -/
section DiscreteMinMax

/-- Discrete `k`-th Courant–Fischer min-max eigenvalue `λ_N^k` on `V_N ≤ L^2(Ω)` (0-indexed). -/
def discreteMinMaxEigenvalue (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) (V_N : Submodule ℝ (L2Domain Ω)) (k : ℕ) : ℝ :=
  (peridynamicDirichletForm Ω δ C hΩ hC).courantFischer (l2InnerBilinForm Ω) V_N k

theorem discreteMinMaxEigenvalue_def (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ) (hΩ : volume Ω < ⊤)
    (hC : IsBoundedEvenNonnegKernel C) (V_N : Submodule ℝ (L2Domain Ω)) (k : ℕ) :
    discreteMinMaxEigenvalue Ω δ C hΩ hC V_N k =
      (peridynamicDirichletForm Ω δ C hΩ hC).courantFischer (l2InnerBilinForm Ω) V_N k := rfl

private lemma zero_le_courantFischerSet_subspace {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) (V_N : Submodule ℝ (L2Domain Ω)) (k : ℕ) :
    ∀ r ∈ (peridynamicDirichletForm Ω δ C hΩ hC).courantFischerSet
      (l2InnerBilinForm Ω) V_N k, 0 ≤ r := by
  rintro r ⟨W, ⟨_, hFin, hdim⟩, rfl⟩
  obtain ⟨u, huW, hune⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hnn : 0 ≤ (peridynamicDirichletForm Ω δ C hΩ hC).rayleighQuotient (l2InnerBilinForm Ω) u :=
    (rayleighQuotientNegL_eq_rayleighQuotient hΩ hC u).symm ▸ rayleighQuotientNegL_nonneg hΩ hC u
  exact hnn.trans (le_csSup (LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
    (isPosDefOn_l2InnerBilinForm Ω |>.mono le_top)) ⟨u, ⟨huW, hune⟩, rfl⟩)

theorem discreteMinMaxEigenvalue_nonneg {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) (V_N : Submodule ℝ (L2Domain Ω)) (k : ℕ) :
    0 ≤ discreteMinMaxEigenvalue Ω δ C hΩ hC V_N k := by
  rw [discreteMinMaxEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
  by_cases hne : ((peridynamicDirichletForm Ω δ C hΩ hC).courantFischerSet
      (l2InnerBilinForm Ω) V_N k).Nonempty
  · exact le_csInf hne (zero_le_courantFischerSet_subspace hΩ hC V_N k)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem discreteMinMaxEigenvalue_mono {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)}
    [Module.Finite ℝ V_N] {k : ℕ} (hk : k + 1 < Module.finrank ℝ V_N) :
    discreteMinMaxEigenvalue Ω δ C hΩ hC V_N k ≤
      discreteMinMaxEigenvalue Ω δ C hΩ hC V_N (k + 1) := by
  obtain ⟨W, hWV, hFin, hdim⟩ :=
    LinearMap.BilinForm.exists_submodule_le_finrank_eq (W' := V_N) (m := k + 2) (by omega)
  exact LinearMap.BilinForm.courantFischer_le_succ ⟨_, ⟨W, ⟨hWV, hFin, hdim⟩, rfl⟩⟩
    ⟨0, zero_le_courantFischerSet_subspace hΩ hC V_N k⟩ fun W' _ hFin' _ ↦
    LinearMap.BilinForm.bddAbove_subspaceRayleighSet_of_finite
      (isPosDefOn_l2InnerBilinForm Ω |>.mono le_top)

/-- **Lemma 2 (`\label{lm:sort}`)**: for any finite-dimensional subspace `V_N ≤ L^2(Ω)` and any
`k < finrank ℝ V_N`, the `k`-th continuous eigenvalue bounds the `k`-th discrete eigenvalue from
below: `λ_k ≤ λ_N^k`. -/
theorem peridynamicMinMaxEigenvalue_le_discreteMinMaxEigenvalue {Ω : Set ℝ} (hΩ : volume Ω < ⊤)
    {δ : ℝ} {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)}
    [Module.Finite ℝ V_N] {k : ℕ} (hk : k < Module.finrank ℝ V_N) :
    peridynamicMinMaxEigenvalue Ω δ C hΩ hC k ≤
      discreteMinMaxEigenvalue Ω δ C hΩ hC V_N k := by
  obtain ⟨W, hWV, hFin, hdim⟩ :=
    LinearMap.BilinForm.exists_submodule_le_finrank_eq (W' := V_N) (m := k + 1) (by omega)
  exact LinearMap.BilinForm.courantFischer_le_of_le (le_top : V_N ≤ ⊤)
    ⟨_, ⟨W, ⟨hWV, hFin, hdim⟩, rfl⟩⟩ ⟨0, zero_le_courantFischerSet_subspace hΩ hC ⊤ k⟩

end DiscreteMinMax

/-! ### Section 3: Ritz Projection (`Definition 2`), Interpolant (`Definition 3`), and Lemmas 3–4 -/
section RitzProjectionAndInterpolant

/-- Energy Ritz projection `P_N v ∈ V_N` (`\eqref{eq:ort1}`): `a_C(v - P_N v, v_N) = 0` for all
`v_N ∈ V_N`. -/
def IsEnergyRitzProjection (Ω : Set ℝ) (δ : ℝ) (C : ℝ → ℝ)
    (V_N : Submodule ℝ (L2Domain Ω)) (v pN : L2Domain Ω) : Prop :=
  pN ∈ V_N ∧ ∀ vN ∈ V_N, peridynamicDirichletPairing Ω δ C (⇑(v - pN)) vN = 0

@[grind =]
theorem isEnergyRitzProjection_iff {Ω : Set ℝ} {δ : ℝ} {C : ℝ → ℝ}
    {V_N : Submodule ℝ (L2Domain Ω)} {v pN : L2Domain Ω} :
    IsEnergyRitzProjection Ω δ C V_N v pN ↔
      pN ∈ V_N ∧ ∀ vN ∈ V_N, peridynamicDirichletPairing Ω δ C (⇑(v - pN)) vN = 0 :=
  Iff.rfl

theorem IsEnergyRitzProjection.pairing_eq {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)} {v pN : L2Domain Ω}
    (hP : IsEnergyRitzProjection Ω δ C V_N v pN) {vN : L2Domain Ω} (hvN : vN ∈ V_N) :
    peridynamicDirichletPairing Ω δ C pN vN = peridynamicDirichletPairing Ω δ C v vN := by
  have h1 := hP.2 vN hvN
  rw [sub_eq_add_neg, peridynamicDirichletPairing_add_left hΩ hC, ← neg_one_smul ℝ pN,
    peridynamicDirichletPairing_smul_left] at h1
  linarith

theorem IsEnergyRitzProjection.unique_of_isPosDefOn {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)}
    (hpos : ∀ w ∈ V_N, w ≠ 0 → 0 < peridynamicDirichletPairing Ω δ C w w)
    {v p₁ p₂ : L2Domain Ω} (h1 : IsEnergyRitzProjection Ω δ C V_N v p₁)
    (h2 : IsEnergyRitzProjection Ω δ C V_N v p₂) : p₁ = p₂ := by
  by_contra hne
  have hsub : p₁ - p₂ ∈ V_N := V_N.sub_mem h1.1 h2.1
  have h0 : peridynamicDirichletPairing Ω δ C (⇑(p₁ - p₂)) (⇑(p₁ - p₂)) = 0 := by
    conv_lhs => arg 4; rw [sub_eq_add_neg, ← neg_one_smul ℝ p₂]
    rw [peridynamicDirichletPairing_add_left hΩ hC, peridynamicDirichletPairing_smul_left,
      h1.pairing_eq hΩ hC hsub, h2.pairing_eq hΩ hC hsub]; ring
  linarith [hpos (p₁ - p₂) hsub (sub_ne_zero.mpr hne)]

/-- **Galerkin Pythagorean identity** for the energy Ritz projection `P_N`:
`|v - v_N|_V^2 = |v - P_N v|_V^2 + |P_N v - v_N|_V^2` for all `v_N ∈ V_N`. -/
theorem ritzProjection_pythagoras {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)} {v pN vN : L2Domain Ω}
    (hP : IsEnergyRitzProjection Ω δ C V_N v pN) (hvN : vN ∈ V_N) :
    peridynamicSeminormSq Ω δ C (v - vN) =
      peridynamicSeminormSq Ω δ C (v - pN) + peridynamicSeminormSq Ω δ C (pN - vN) := by
  have hsplit : v - vN = (v - pN) + (pN - vN) := by abel
  rw [peridynamicSeminormSq_def, peridynamicSeminormSq_def, peridynamicSeminormSq_def, hsplit,
    peridynamicDirichletPairing_add_left hΩ hC,
    peridynamicDirichletPairing_add_right hΩ hC,
    peridynamicDirichletPairing_add_right hΩ hC,
    peridynamicDirichletPairing_comm Ω δ C (⇑(pN - vN)) (⇑(v - pN)),
    hP.2 (pN - vN) (V_N.sub_mem hP.1 hvN)]
  ring

/-- **Energy-seminorm best approximation (`\eqref{eq:ort2}` in the energy seminorm)**:
`|v - P_N v|_V ≤ |v - v_N|_V` for all `v_N ∈ V_N`. -/
theorem ritzProjection_seminorm_minimizer {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)} {v pN vN : L2Domain Ω}
    (hP : IsEnergyRitzProjection Ω δ C V_N v pN) (hvN : vN ∈ V_N) :
    peridynamicSeminorm Ω δ C (v - pN) ≤ peridynamicSeminorm Ω δ C (v - vN) := by
  rw [peridynamicSeminorm_def, peridynamicSeminorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [ritzProjection_pythagoras hΩ hC hP hvN, peridynamicSeminormSq_def, peridynamicSeminormSq_def]
  have hnn := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC (pN - vN)
  rw [peridynamicDirichletForm_apply] at hnn
  linarith

/-- **Source erratum on Definition 2 (`\eqref{eq:ort1}` vs `\eqref{eq:ort2}`)**:
`a_C(v - P_N v, v_N) = 0` characterizes minimization of the energy seminorm `|v - v_N|_V`, NOT the
sum norm `‖v - v_N‖_V = ‖v - v_N‖_{L^2} + |v - v_N|_V`: on `[0, 2π]` with `C ≡ 1`, `δ = 3π`, and
`V_N = ℝ · 1`, `a_C(v - P_N v, 1) = 0` holds for `P_N v = 0`, whereas `‖v - P_N v‖_V > ‖v - v_N‖_V`
for `v = 1` and `v_N = 1`. -/
theorem not_ritzProjection_iff_vNorm_minimizer :
    let Ω := Set.Icc (0 : ℝ) (2 * Real.pi)
    let δ := 3 * Real.pi
    let C : ℝ → ℝ := fun _ ↦ 1
    let hΩ : volume Ω < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    let c1 : L2Domain Ω := @Lp.const ℝ ℝ _ 2 (volume.restrict Ω) _
      (isFiniteMeasure_restrict.mpr hΩ.ne) (1 : ℝ)
    let V_N : Submodule ℝ (L2Domain Ω) := Submodule.span ℝ {c1}
    IsEnergyRitzProjection Ω δ C V_N c1 0 ∧
      peridynamicVNorm Ω δ C (c1 - c1) < peridynamicVNorm Ω δ C (c1 - 0) := by
  intro Ω δ C hΩ c1 V_N
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hΩ.ne
  have hC : IsBoundedEvenNonnegKernel C :=
    ⟨measurable_const, fun _ ↦ rfl, fun _ ↦ zero_le_one, 1, fun _ ↦ le_rfl⟩
  have hpair_zero : ∀ u : L2Domain Ω, peridynamicDirichletPairing Ω δ C u c1 = 0 := fun u ↦ by
    rw [peridynamicDirichletPairing_def, TauCeti.PDE.nonlocalDirichletForm_apply, mul_eq_zero]
    right
    refine integral_eq_zero_of_ae ?_
    have hc1_ae : (⇑c1 : ℝ → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
      Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (β := ℝ)
        (ν := volume.restrict Ω)).tendsto_ae.eventually hc1_ae,
      (Measure.quasiMeasurePreserving_snd (α := ℝ)
        (μ := volume.restrict Ω)).tendsto_ae.eventually hc1_ae] with z hz1 hz2
    change (u z.1 - u z.2) * (c1 z.1 - c1 z.2) * peridynamicKernel δ C z.1 z.2 = 0
    rw [hz1, hz2]; simp
  have hritz : IsEnergyRitzProjection Ω δ C V_N c1 0 := by
    refine ⟨V_N.zero_mem, fun vN hvN ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hvN
    rw [peridynamicDirichletPairing_smul_right, hpair_zero, mul_zero]
  have hc1_ne : c1 ≠ 0 := fun h0 ↦ by
    have hnorm : ∫ x in Ω, c1 x ^ 2 = 2 * Real.pi := by
      have hc1_ae : (⇑c1 : ℝ → ℝ) =ᵐ[volume.restrict Ω] fun _ ↦ (1 : ℝ) :=
        Lp.coeFn_const 2 (volume.restrict Ω) (1 : ℝ)
      rw [show ∫ x in Ω, c1 x ^ 2 = ∫ _ in Ω, (1 : ℝ) from integral_congr_ae
        (hc1_ae.mono fun x hx ↦ by
          dsimp only; rw [hx, one_pow]), setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]; ring
    have hsq : ∫ x in Ω, c1 x ^ 2 = 0 := by
      have : ‖c1‖ ^ 2 = 0 := by rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [← real_inner_self_eq_norm_sq, L2.inner_def] at this
      exact (integral_congr_ae (ae_of_all _ fun x ↦ by
        rw [RCLike.inner_apply, conj_trivial, sq])).symm.trans this
    linarith [Real.pi_pos]
  have hv0 : peridynamicVNorm Ω δ C (c1 - c1) = 0 := by
    rw [sub_self, peridynamicVNorm_def, norm_zero, zero_add, peridynamicSeminorm_def,
      peridynamicSeminormSq_def]
    have hp := peridynamicDirichletPairing_smul_left (Ω := Ω) (δ := δ) (C := C) 0 0 0
    rw [zero_smul, zero_mul] at hp
    rw [hp, mul_zero, Real.sqrt_zero]
  have hv1 : 0 < peridynamicVNorm Ω δ C (c1 - 0) := by
    rw [sub_zero, peridynamicVNorm_def]
    linarith [norm_pos_iff.mpr hc1_ne, Real.sqrt_nonneg (peridynamicSeminormSq Ω δ C c1),
      peridynamicSeminorm_def Ω δ C c1]
  exact ⟨hritz, hv0 ▸ hv1⟩

/-- Nodal interpolant operator `I_N v = ∑_{j=0}^{N-1} v(x_j) ψ_j` (`\eqref{eq:IN}`). -/
def nodalInterpolant {N : ℕ} (ψ : Fin N → ℝ → ℝ) (xNodes : Fin N → ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ j : Fin N, v (xNodes j) * ψ j x

@[simp, grind =]
theorem nodalInterpolant_apply {N : ℕ} (ψ : Fin N → ℝ → ℝ) (xNodes : Fin N → ℝ) (v : ℝ → ℝ)
    (x : ℝ) : nodalInterpolant ψ xNodes v x = ∑ j : Fin N, v (xNodes j) * ψ j x := rfl

theorem lagrange_interpolant_eq_at_nodes {N : ℕ} {ψ : Fin N → ℝ → ℝ} {xNodes : Fin N → ℝ}
    (hcard : ∀ i j : Fin N, ψ j (xNodes i) = if j = i then 1 else 0) (v : ℝ → ℝ) (i : Fin N) :
    nodalInterpolant ψ xNodes v (xNodes i) = v (xNodes i) := by
  simp [nodalInterpolant_apply, hcard]

/-- **Remark 2 (`\eqref{eq:est1}`)**: for any interpolant `I_N v ∈ V_N`, the Ritz projection
error in the energy seminorm satisfies `|v - P_N v|_V ≤ |v - I_N v|_V`. -/
theorem ritzProjection_seminorm_le_interpolant {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ}
    {C : ℝ → ℝ} (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)}
    {v pN iN : L2Domain Ω} (hP : IsEnergyRitzProjection Ω δ C V_N v pN) (hiN : iN ∈ V_N) :
    peridynamicSeminorm Ω δ C (v - pN) ≤ peridynamicSeminorm Ω δ C (v - iN) :=
  ritzProjection_seminorm_minimizer hΩ hC hP hiN

/-- **Lemma 3 (`\eqref{eq:est2}`)**: given an `O(N^{-2})` `L^2`-interpolation estimate
`‖v - I_N v‖_{L^2} ≤ (C_0 / N^2) R`, the energy seminorm and `V`-norm satisfy
`|v - I_N v|_V ≤ (M_1 / N^2) R` and `‖v - I_N v‖_V ≤ (M_2 / N^2) R`. -/
theorem peridynamicSeminorm_le_of_l2_approx {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {N : ℕ} {v iN : L2Domain Ω} {C₀ R : ℝ}
    (hl2 : ‖v - iN‖ ≤ (C₀ / (N : ℝ) ^ 2) * R) :
    peridynamicSeminorm Ω δ C (v - iN) ≤
      (2 * Real.sqrt (hC.exists_bound.choose * (volume Ω).toReal) * C₀ / (N : ℝ) ^ 2) * R ∧
      peridynamicVNorm Ω δ C (v - iN) ≤
        ((1 + 2 * Real.sqrt (hC.exists_bound.choose * (volume Ω).toReal)) *
          C₀ / (N : ℝ) ^ 2) * R := by
  let M₀ := hC.exists_bound.choose
  have hM₀0 := hC.exists_bound.choose_spec.1
  have hM₀ := hC.exists_bound.choose_spec.2
  have hsemi := peridynamicSeminorm_le_mul_norm (δ := δ) hΩ hC hM₀0 hM₀ (v - iN)
  have h1 : peridynamicSeminorm Ω δ C (v - iN) ≤
      (2 * Real.sqrt (M₀ * (volume Ω).toReal) * C₀ / (N : ℝ) ^ 2) * R := by
    calc peridynamicSeminorm Ω δ C (v - iN)
        ≤ (2 * Real.sqrt (M₀ * (volume Ω).toReal)) * ‖v - iN‖ := hsemi
      _ ≤ (2 * Real.sqrt (M₀ * (volume Ω).toReal)) * ((C₀ / (N : ℝ) ^ 2) * R) :=
          mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (2 * Real.sqrt (M₀ * (volume Ω).toReal) * C₀ / (N : ℝ) ^ 2) * R := by ring
  refine ⟨h1, ?_⟩
  rw [peridynamicVNorm_def]
  calc ‖v - iN‖ + peridynamicSeminorm Ω δ C (v - iN)
      ≤ (C₀ / (N : ℝ) ^ 2) * R +
          (2 * Real.sqrt (M₀ * (volume Ω).toReal) * C₀ / (N : ℝ) ^ 2) * R :=
        add_le_add hl2 h1
    _ = ((1 + 2 * Real.sqrt (M₀ * (volume Ω).toReal)) * C₀ / (N : ℝ) ^ 2) * R := by ring

/-- **Aubin–Nitsche duality bound (`Lemma 4`, `\label{lm:L2proj}`, `\eqref{eq:est3}`)**:
if `P_N v ∈ V_N` satisfies `a_C(v - P_N v, v_N) = 0` for all `v_N ∈ V_N`, `w` solves the dual
problem `a_C(w, ṽ) = ⟪v - P_N v, ṽ⟫` with `‖w‖_{L^2} ≤ C_reg ‖v - P_N v‖_{L^2}`, and
`i_N ∈ V_N` approximates `w` with `|w - i_N|_V ≤ (C_int / N^2) ‖w‖_{L^2}`, then
`‖v - P_N v‖_{L^2} ≤ ((C_int * C_reg) / (2 * N^2)) |v - P_N v|_V`. -/
theorem aubinNitsche_l2_projection_bound {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)}
    {v pN w iN : L2Domain Ω} (hP : IsEnergyRitzProjection Ω δ C V_N v pN)
    (hdual : ∀ vTilde : L2Domain Ω,
      peridynamicDirichletPairing Ω δ C w vTilde = ⟪v - pN, vTilde⟫_ℝ)
    {C_reg C_int : ℝ} {N : ℕ} (hN : 0 < N) (hC_reg : 0 ≤ C_reg) (hC_int : 0 ≤ C_int)
    (hreg : ‖w‖ ≤ C_reg * ‖v - pN‖)
    (hiN : iN ∈ V_N) (hinterp : peridynamicSeminorm Ω δ C (w - iN) ≤
      (C_int / (N : ℝ) ^ 2) * ‖w‖) :
    ‖v - pN‖ ≤ ((C_int * C_reg) / (2 * (N : ℝ) ^ 2)) * peridynamicSeminorm Ω δ C (v - pN) := by
  by_cases herr0 : ‖v - pN‖ = 0
  · rw [herr0]
    exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have herr_pos : 0 < ‖v - pN‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm herr0)
  let e₁ : L2Domain Ω := w - iN
  let e₂ : L2Domain Ω := v - pN
  have hsq_eq : ‖v - pN‖ ^ 2 = peridynamicDirichletPairing Ω δ C e₁ e₂ := by
    rw [← real_inner_self_eq_norm_sq, ← hdual (v - pN)]
    have hsym : peridynamicDirichletPairing Ω δ C (⇑(v - pN)) (⇑w) =
        peridynamicDirichletPairing Ω δ C (⇑w) (⇑(v - pN)) :=
      peridynamicDirichletPairing_comm Ω δ C (⇑(v - pN)) (⇑w)
    have hw_split : w = (w - iN) + iN := (sub_add_cancel w iN).symm
    rw [← hsym]
    conv_lhs => rw [hw_split]
    rw [peridynamicDirichletPairing_add_right hΩ hC, hP.2 iN hiN, add_zero]
    exact peridynamicDirichletPairing_comm Ω δ C (⇑(v - pN)) (⇑(w - iN))
  have hcs := sq_peridynamicDirichletPairing_le (δ := δ) hΩ hC e₁ e₂
  have hsemi_prod : peridynamicDirichletPairing Ω δ C e₁ e₂ ≤
      (1 / 2 : ℝ) * peridynamicSeminorm Ω δ C e₁ * peridynamicSeminorm Ω δ C e₂ := by
    rw [peridynamicSeminorm_def, peridynamicSeminorm_def, peridynamicSeminormSq_def,
      peridynamicSeminormSq_def]
    have ha := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC e₁
    have hb := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC e₂
    rw [peridynamicDirichletForm_apply] at ha hb
    have hsq1 := Real.sq_sqrt (show 0 ≤ 2 * peridynamicDirichletPairing Ω δ C e₁ e₁ by linarith)
    have hsq2 := Real.sq_sqrt (show 0 ≤ 2 * peridynamicDirichletPairing Ω δ C e₂ e₂ by linarith)
    have hsq_le : peridynamicDirichletPairing Ω δ C e₁ e₂ ^ 2 ≤
        ((1 / 2 : ℝ) * Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₁ e₁) *
          Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₂ e₂)) ^ 2 := by
      calc peridynamicDirichletPairing Ω δ C e₁ e₂ ^ 2
          ≤ peridynamicDirichletPairing Ω δ C e₁ e₁ *
              peridynamicDirichletPairing Ω δ C e₂ e₂ := hcs
        _ = (1 / 4 : ℝ) * ((2 * peridynamicDirichletPairing Ω δ C e₁ e₁) *
              (2 * peridynamicDirichletPairing Ω δ C e₂ e₂)) := by ring
        _ = (1 / 4 : ℝ) * (Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₁ e₁) ^ 2 *
              Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₂ e₂) ^ 2) := by
            rw [hsq1, hsq2]
        _ = ((1 / 2 : ℝ) * Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₁ e₁) *
              Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₂ e₂)) ^ 2 := by ring
    have hB0 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₁ e₁) *
        Real.sqrt (2 * peridynamicDirichletPairing Ω δ C e₂ e₂) := by positivity
    nlinarith
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hsemi_nn : 0 ≤ peridynamicSeminorm Ω δ C (v - pN) := Real.sqrt_nonneg _
  have hbound : ‖v - pN‖ ^ 2 ≤
      (((C_int * C_reg) / (2 * (N : ℝ) ^ 2)) * peridynamicSeminorm Ω δ C (v - pN)) *
        ‖v - pN‖ := by
    calc ‖v - pN‖ ^ 2
        = peridynamicDirichletPairing Ω δ C e₁ e₂ := hsq_eq
      _ ≤ (1 / 2 : ℝ) * peridynamicSeminorm Ω δ C e₁ * peridynamicSeminorm Ω δ C e₂ := hsemi_prod
      _ ≤ (1 / 2 : ℝ) * ((C_int / (N : ℝ) ^ 2) * ‖w‖) *
            peridynamicSeminorm Ω δ C (v - pN) := by
          gcongr
      _ ≤ (1 / 2 : ℝ) * ((C_int / (N : ℝ) ^ 2) * (C_reg * ‖v - pN‖)) *
            peridynamicSeminorm Ω δ C (v - pN) := by
          gcongr
      _ = (((C_int * C_reg) / (2 * (N : ℝ) ^ 2)) * peridynamicSeminorm Ω δ C (v - pN)) *
            ‖v - pN‖ := by ring
  nlinarith

end RitzProjectionAndInterpolant

/-! ### Section 4: Theorems 3 & 4 — Eigenvalue and Eigenfunction Convergence -/
section ConvergenceTheorems

private lemma inv_one_sub_sq_le_one_add_eight {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 2) :
    1 / (1 - η) ^ 2 ≤ 1 + 8 * η := by
  have hpos : 0 < (1 - η) ^ 2 := by nlinarith
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg h0 (sq_nonneg (2 * η - 1)),
    mul_nonneg (sq_nonneg η) (sub_nonneg.mpr h1)]

/-- **Theorem 3 (`\label{th:conv}`, `\eqref{eq:dist-eig}`)**: if `w_0, ..., w_k` are orthonormal
weak eigenfunctions with monotone eigenvalues `λ_0 ≤ ... ≤ λ_k` and `P_N : L^2(Ω) → V_N` is a
linear Ritz projection onto `V_N` satisfying `a_C(u - P_N u, v_N) = 0` (`v_N ∈ V_N`) and
`‖u - P_N u‖ ≤ (C_P / N^2) ‖u‖` on `E_k = span{w_0, ..., w_k}`, then for `C_P / N^2 ≤ 1 / 2`
and `k < finrank ℝ V_N`,
`λ_k ≤ λ_N^k ≤ λ_k (1 + 8 C_P / N^2)`. -/
theorem theorem3_eigenvalue_convergence {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)} [Module.Finite ℝ V_N]
    {k N : ℕ} (hk : k < Module.finrank ℝ V_N) {w : Fin (k + 1) → L2Domain Ω}
    {lam : Fin (k + 1) → ℝ} (hlam_mono : Monotone lam)
    (heig : ∀ i, IsWeakEigenpair Ω δ C (lam i) (w i))
    (horth : ∀ i j, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0)
    (hlam_k : peridynamicMinMaxEigenvalue Ω δ C hΩ hC k = lam (Fin.last k))
    (P_N : L2Domain Ω →ₗ[ℝ] L2Domain Ω)
    (hPN_range : ∀ u, P_N u ∈ V_N)
    (hPN_ritz : ∀ u ∈ Submodule.span ℝ (Set.range w),
      IsEnergyRitzProjection Ω δ C V_N u (P_N u))
    {C_P : ℝ} (hCP0 : 0 ≤ C_P) (hsmall : C_P / (N : ℝ) ^ 2 ≤ 1 / 2)
    (hPN_l2 : ∀ u ∈ Submodule.span ℝ (Set.range w),
      ‖u - P_N u‖ ≤ (C_P / (N : ℝ) ^ 2) * ‖u‖) :
    peridynamicMinMaxEigenvalue Ω δ C hΩ hC k ≤
      discreteMinMaxEigenvalue Ω δ C hΩ hC V_N k ∧
    discreteMinMaxEigenvalue Ω δ C hΩ hC V_N k ≤
      peridynamicMinMaxEigenvalue Ω δ C hΩ hC k * (1 + (8 * C_P) / (N : ℝ) ^ 2) := by
  refine ⟨peridynamicMinMaxEigenvalue_le_discreteMinMaxEigenvalue hΩ hC hk, ?_⟩
  let E_k : Submodule ℝ (L2Domain Ω) := Submodule.span ℝ (Set.range w)
  have hli : LinearIndependent ℝ w :=
    LinearMap.BilinForm.linearIndependent_of_b_orthonormal (l2InnerBilinForm Ω) horth
  have hdim_Ek : Module.finrank ℝ E_k = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hPN_norm_lower : ∀ u ∈ E_k, (1 - C_P / (N : ℝ) ^ 2) * ‖u‖ ≤ ‖P_N u‖ := fun u hu ↦ by
    have htri : ‖u‖ ≤ ‖u - P_N u‖ + ‖P_N u‖ := by
      simpa using norm_add_le (u - P_N u) (P_N u)
    linarith [hPN_l2 u hu]
  have hinj : LinearMap.ker (P_N.domRestrict E_k) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro ⟨u, hu⟩ hker
    rw [LinearMap.mem_ker, LinearMap.domRestrict_apply] at hker
    have hlow := hPN_norm_lower u hu
    rw [hker, norm_zero] at hlow
    have hpos : 0 < 1 - C_P / (N : ℝ) ^ 2 := by linarith
    have hu0 : ‖u‖ ≤ 0 := by nlinarith [norm_nonneg u]
    exact Subtype.ext (norm_le_zero_iff.mp hu0)
  let Etilde_k : Submodule ℝ (L2Domain Ω) := E_k.map P_N
  have hEtilde_le : Etilde_k ≤ V_N := by
    rintro _ ⟨u, _, rfl⟩; exact hPN_range u
  have hE_fin : Module.Finite ℝ E_k := Module.Finite.span_of_finite ℝ (Set.finite_range w)
  have hEtilde_fin : Module.Finite ℝ Etilde_k := @Module.Finite.map _ _ _ _ _ _ _ _ E_k hE_fin P_N
  have hEtilde_dim : Module.finrank ℝ Etilde_k = k + 1 := by
    have hmap_eq : Etilde_k = LinearMap.range (P_N.domRestrict E_k) := by
      ext y; simp [Etilde_k]
    rw [hmap_eq, LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.mp hinj), hdim_Ek]
  have hcf_le : discreteMinMaxEigenvalue Ω δ C hΩ hC V_N k ≤
      (peridynamicDirichletForm Ω δ C hΩ hC).subspaceRayleighSup (l2InnerBilinForm Ω) Etilde_k :=
    csInf_le ⟨0, zero_le_courantFischerSet_subspace hΩ hC V_N k⟩
      ⟨Etilde_k, ⟨hEtilde_le, hEtilde_fin, hEtilde_dim⟩, rfl⟩
  obtain ⟨v₀, hv₀, hv₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ Etilde_k)
  have hsup_le : (peridynamicDirichletForm Ω δ C hΩ hC).subspaceRayleighSup
      (l2InnerBilinForm Ω) Etilde_k ≤
      lam (Fin.last k) * (1 + (8 * C_P) / (N : ℝ) ^ 2) := by
    refine csSup_le ⟨_, v₀, ⟨hv₀, hv₀ne⟩, rfl⟩ ?_
    rintro r ⟨vN, ⟨⟨u, huE, rfl⟩, hPNne⟩, rfl⟩
    have hune : u ≠ 0 := fun hu0 ↦ hPNne (by rw [hu0, map_zero])
    rw [LinearMap.BilinForm.rayleighQuotient_def, peridynamicDirichletForm_apply,
      l2InnerBilinForm_apply, real_inner_self_eq_norm_sq]
    have ha_PN : peridynamicDirichletPairing Ω δ C (P_N u) (P_N u) ≤
        peridynamicDirichletPairing Ω δ C u u := by
      have hpyth := ritzProjection_pythagoras hΩ hC (hPN_ritz u huE) V_N.zero_mem
      rw [sub_zero, sub_zero, peridynamicSeminormSq_def, peridynamicSeminormSq_def,
        peridynamicSeminormSq_def] at hpyth
      have hnn := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC (u - P_N u)
      rw [peridynamicDirichletForm_apply] at hnn
      linarith
    have ha_u : peridynamicDirichletPairing Ω δ C u u ≤ lam (Fin.last k) * ‖u‖ ^ 2 := by
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp huE
      let a := peridynamicDirichletForm Ω δ C hΩ hC
      let b := l2InnerBilinForm Ω
      have hgen : ∀ i, w i ∈ a.genEigenspace b ⊤ (lam i) := fun i ↦
        ⟨Submodule.mem_top, fun v _ ↦ (heig i).2 v⟩
      have ha_sum := LinearMap.BilinForm.apply_sum_smul_of_b_orthonormal_eigenvecs hgen horth c
      have hb_sum := b.b_apply_sum_smul_of_b_orthonormal horth c
      simp only [a, b, peridynamicDirichletForm_apply, l2InnerBilinForm_apply,
        real_inner_self_eq_norm_sq] at ha_sum hb_sum
      rw [ha_sum, hb_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by
        rw [mul_comm (c i ^ 2) (lam i)]
        exact mul_le_mul_of_nonneg_right (hlam_mono (Fin.le_last i)) (sq_nonneg _)
    have hlam_nn : 0 ≤ lam (Fin.last k) := (heig (Fin.last k)).nonneg hΩ hC
    have hlow := hPN_norm_lower u huE
    have h1m_pos : 0 < 1 - C_P / (N : ℝ) ^ 2 := by linarith
    have hlow_sq : ((1 - C_P / (N : ℝ) ^ 2) * ‖u‖) ^ 2 ≤ ‖P_N u‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1m_pos.le (norm_nonneg u)) hlow 2
    have hPN_pos : 0 < ‖P_N u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hPNne)
    have h1m_sq_pos : 0 < (1 - C_P / (N : ℝ) ^ 2) ^ 2 := sq_pos_of_pos h1m_pos
    calc peridynamicDirichletPairing Ω δ C (P_N u) (P_N u) / ‖P_N u‖ ^ 2
        ≤ (lam (Fin.last k) * ‖u‖ ^ 2) / (((1 - C_P / (N : ℝ) ^ 2) * ‖u‖) ^ 2) :=
          div_le_div₀ (mul_nonneg hlam_nn (sq_nonneg _)) (ha_PN.trans ha_u)
            (sq_pos_of_pos (mul_pos h1m_pos (norm_pos_iff.mpr hune))) hlow_sq
      _ = lam (Fin.last k) * (1 / (1 - C_P / (N : ℝ) ^ 2) ^ 2) := by
          have hu_ne : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hune
          field_simp [hu_ne, h1m_sq_pos.ne']
      _ ≤ lam (Fin.last k) * (1 + 8 * (C_P / (N : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (inv_one_sub_sq_le_one_add_eight (by positivity) hsmall) hlam_nn
      _ = lam (Fin.last k) * (1 + (8 * C_P) / (N : ℝ) ^ 2) := by ring
  rw [hlam_k]; exact hcf_le.trans hsup_le

/-- **Theorem 4 (`\label{th:conveigenf}`, `\eqref{eq:dist-eigenf}`)**: for a normalized continuous
eigenpair `(λ_k, w_k)` and an orthonormal discrete eigenbasis `(w_N^i)_{i : Fin m}` of `V_N` with
spectral isolation `δ_gap ≤ |λ_N^i - λ_k|` (`i ≠ k`) and aligned sign `0 ≤ ⟪P_N w_k, w_N^k⟫`,
`‖w_k - w_N^k‖_{L^2} ≤ (2 (1 + λ_k / δ_gap) C_P) / N^2`. -/
theorem theorem4_eigenfunction_convergence {Ω : Set ℝ} (hΩ : volume Ω < ⊤) {δ : ℝ} {C : ℝ → ℝ}
    (hC : IsBoundedEvenNonnegKernel C) {V_N : Submodule ℝ (L2Domain Ω)}
    {m N : ℕ} {k : Fin m} {lamk : ℝ} {wk : L2Domain Ω}
    (heig_k : IsWeakEigenpair Ω δ C lamk wk) (hwk_norm : ‖wk‖ = 1)
    {wN : Fin m → L2Domain Ω} {lamN : Fin m → ℝ}
    (heig_N : ∀ i, IsDiscreteWeakEigenpair Ω δ C V_N (lamN i) (wN i))
    (horth_N : ∀ i j, ⟪wN i, wN j⟫_ℝ = if i = j then 1 else 0)
    (hspan_N : Submodule.span ℝ (Set.range wN) = V_N)
    {pN : L2Domain Ω} (hP : IsEnergyRitzProjection Ω δ C V_N wk pN)
    {δ_gap : ℝ} (hgap_pos : 0 < δ_gap) (hgap : ∀ i : Fin m, i ≠ k → δ_gap ≤ |lamN i - lamk|)
    (hsign : 0 ≤ ⟪pN, wN k⟫_ℝ) {C_P : ℝ}
    (hPN_l2 : ‖wk - pN‖ ≤ (C_P / (N : ℝ) ^ 2) * ‖wk‖) :
    ‖wk - wN k‖ ≤ (2 * (1 + lamk / δ_gap) * C_P) / (N : ℝ) ^ 2 := by
  let vNk : L2Domain Ω := ⟪pN, wN k⟫_ℝ • wN k
  have hwNk_norm : ‖wN k‖ = 1 := by
    have h1 := horth_N k k; simp only [↓reduceIte, real_inner_self_eq_norm_sq] at h1
    nlinarith [norm_nonneg (wN k)]
  -- Step 1: `‖v_N^k - w_N^k‖ ≤ ‖w_k - P_N w_k‖ + ‖P_N w_k - v_N^k‖` (`\eqref{eq:est8}`)
  have hvNk_norm : ‖vNk‖ = ⟪pN, wN k⟫_ℝ := by
    rw [norm_smul, hwNk_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg hsign]
  have hvNk_sub_wNk : ‖vNk - wN k‖ ≤ ‖wk - pN‖ + ‖pN - vNk‖ := by
    have hdiff : vNk - wN k = (⟪pN, wN k⟫_ℝ - 1) • wN k := by
      dsimp only [vNk]; rw [sub_smul, one_smul]
    calc ‖vNk - wN k‖
        = |⟪pN, wN k⟫_ℝ - 1| * ‖wN k‖ := by rw [hdiff, norm_smul, Real.norm_eq_abs]
      _ = |‖vNk‖ - ‖wk‖| := by rw [hwNk_norm, mul_one, hvNk_norm, hwk_norm]
      _ ≤ ‖vNk - wk‖ := abs_norm_sub_norm_le vNk wk
      _ = ‖wk - vNk‖ := norm_sub_rev vNk wk
      _ ≤ ‖wk - pN‖ + ‖pN - vNk‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (wk - pN) (pN - vNk)
  have htri_total : ‖wk - wN k‖ ≤ 2 * ‖wk - pN‖ + 2 * ‖pN - vNk‖ := by
    have h1 : ‖wk - wN k‖ ≤ ‖wk - pN‖ + (‖pN - vNk‖ + ‖vNk - wN k‖) := by
      calc ‖wk - wN k‖
          = ‖(wk - pN) + ((pN - vNk) + (vNk - wN k))‖ := by congr 1; abel
        _ ≤ ‖wk - pN‖ + ‖(pN - vNk) + (vNk - wN k)‖ := norm_add_le _ _
        _ ≤ ‖wk - pN‖ + (‖pN - vNk‖ + ‖vNk - wN k‖) := by gcongr; exact norm_add_le _ _
    linarith
  -- Step 2: Expand `pN - vNk` in the discrete orthonormal basis `(wN i)`
  have hpN_expand : pN = ∑ i : Fin m, ⟪pN, wN i⟫_ℝ • wN i := by
    have hpN_span : pN ∈ Submodule.span ℝ (Set.range wN) := hspan_N ▸ hP.1
    rw [Submodule.mem_span_range_iff_exists_fun] at hpN_span
    obtain ⟨c, rfl⟩ := hpN_span
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [sum_inner]
    simp only [inner_smul_left, conj_trivial, horth_N, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpN_sub_vNk_eq : pN - vNk =
      ∑ i : Fin m, (if i = k then (0 : ℝ) else ⟪pN, wN i⟫_ℝ) • wN i := by
    conv_lhs => rw [hpN_expand, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_smul, zero_add, add_sub_cancel_left, vNk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right (fun h ↦ absurd h (Finset.mem_erase.mp hi).1)]
  have hnorm_sq_proj : ‖pN - vNk‖ ^ 2 =
      ∑ i ∈ Finset.univ.erase k, ⟪pN, wN i⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hpN_sub_vNk_eq, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, horth_N]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_mul, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≠ k := (Finset.mem_erase.mp hi).1
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hik, hji.symm])
      (fun hi' ↦ absurd (Finset.mem_univ i) hi')]
    simp [hik, sq]
  -- Step 3: Spectral identity `(λ_N^i - λ_k) ⟪P_N w_k, w_N^i⟫ = λ_k ⟪w_k - P_N w_k, w_N^i⟫`
  have hcoeff_bound : ∀ i : Fin m, i ≠ k →
      ⟪pN, wN i⟫_ℝ ^ 2 ≤ (lamk / δ_gap) ^ 2 * ⟪wk - pN, wN i⟫_ℝ ^ 2 := fun i hik ↦ by
    have hlamk_nn : 0 ≤ lamk := heig_k.nonneg hΩ hC
    have hid : (lamN i - lamk) * ⟪pN, wN i⟫_ℝ = lamk * ⟪wk - pN, wN i⟫_ℝ := by
      have h1 := (heig_N i).2.2 pN hP.1
      rw [peridynamicDirichletPairing_comm, hP.pairing_eq hΩ hC (heig_N i).1,
        heig_k.2 (wN i)] at h1
      rw [real_inner_comm pN (wN i)] at h1
      rw [inner_sub_left]
      linarith
    have habs : δ_gap * |⟪pN, wN i⟫_ℝ| ≤ lamk * |⟪wk - pN, wN i⟫_ℝ| := by
      calc δ_gap * |⟪pN, wN i⟫_ℝ|
          ≤ |lamN i - lamk| * |⟪pN, wN i⟫_ℝ| :=
            mul_le_mul_of_nonneg_right (hgap i hik) (abs_nonneg _)
        _ = |(lamN i - lamk) * ⟪pN, wN i⟫_ℝ| := (abs_mul _ _).symm
        _ = |lamk * ⟪wk - pN, wN i⟫_ℝ| := by rw [hid]
        _ = lamk * |⟪wk - pN, wN i⟫_ℝ| := by rw [abs_mul, abs_of_nonneg hlamk_nn]
    have habs' : |⟪pN, wN i⟫_ℝ| ≤ (lamk / δ_gap) * |⟪wk - pN, wN i⟫_ℝ| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hgap_pos]; linarith
    calc ⟪pN, wN i⟫_ℝ ^ 2
        = |⟪pN, wN i⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ ((lamk / δ_gap) * |⟪wk - pN, wN i⟫_ℝ|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs' 2
      _ = (lamk / δ_gap) ^ 2 * ⟪wk - pN, wN i⟫_ℝ ^ 2 := by rw [mul_pow, sq_abs]
  -- Step 4: Bessel's inequality on `wk - pN` in the orthonormal family `(wN i)`
  have hbessel : ∑ i : Fin m, ⟪wk - pN, wN i⟫_ℝ ^ 2 ≤ ‖wk - pN‖ ^ 2 := by
    let projErr : L2Domain Ω := ∑ i : Fin m, ⟪wk - pN, wN i⟫_ℝ • wN i
    have hnorm_projErr : ‖projErr‖ ^ 2 = ∑ i : Fin m, ⟪wk - pN, wN i⟫_ℝ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      dsimp only [projErr]
      rw [sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, conj_trivial, horth_N]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji.symm])
        (fun hi' ↦ absurd (Finset.mem_univ i) hi')]
      simp [sq]
    have horth_rem : ⟪(wk - pN) - projErr, projErr⟫_ℝ = 0 := by
      rw [inner_sub_left, sub_eq_zero]
      dsimp only [projErr]
      rw [inner_sum]
      simp only [inner_smul_right, real_inner_self_eq_norm_sq]
      rw [hnorm_projErr]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpyth_err : ‖wk - pN‖ ^ 2 = ‖(wk - pN) - projErr‖ ^ 2 + ‖projErr‖ ^ 2 := by
      have hdecomp : wk - pN = ((wk - pN) - projErr) + projErr := (sub_add_cancel _ _).symm
      have hcomm : ⟪projErr, (wk - pN) - projErr⟫_ℝ = 0 := by rw [real_inner_comm, horth_rem]
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      conv_lhs => rw [hdecomp]
      rw [inner_add_left, inner_add_right, inner_add_right, hcomm, horth_rem]
      ring
    nlinarith [sq_nonneg ‖(wk - pN) - projErr‖]
  have hproj_le : ‖pN - vNk‖ ≤ (lamk / δ_gap) * ‖wk - pN‖ := by
    have hlamk_nn : 0 ≤ lamk := heig_k.nonneg hΩ hC
    have hsub_sum : ∑ i ∈ Finset.univ.erase k, ⟪wk - pN, wN i⟫_ℝ ^ 2 ≤
        ∑ i : Fin m, ⟪wk - pN, wN i⟫_ℝ ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ sq_nonneg _
    have hsq : ‖pN - vNk‖ ^ 2 ≤ ((lamk / δ_gap) * ‖wk - pN‖) ^ 2 := by
      calc ‖pN - vNk‖ ^ 2
          = ∑ i ∈ Finset.univ.erase k, ⟪pN, wN i⟫_ℝ ^ 2 := hnorm_sq_proj
        _ ≤ ∑ i ∈ Finset.univ.erase k, (lamk / δ_gap) ^ 2 * ⟪wk - pN, wN i⟫_ℝ ^ 2 :=
            Finset.sum_le_sum fun i hi ↦ hcoeff_bound i (Finset.mem_erase.mp hi).1
        _ = (lamk / δ_gap) ^ 2 * ∑ i ∈ Finset.univ.erase k, ⟪wk - pN, wN i⟫_ℝ ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (lamk / δ_gap) ^ 2 * ∑ i : Fin m, ⟪wk - pN, wN i⟫_ℝ ^ 2 :=
            mul_le_mul_of_nonneg_left hsub_sum (sq_nonneg _)
        _ ≤ (lamk / δ_gap) ^ 2 * ‖wk - pN‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hbessel (sq_nonneg _)
        _ = ((lamk / δ_gap) * ‖wk - pN‖) ^ 2 := by ring
    nlinarith [norm_nonneg (pN - vNk),
      mul_nonneg (div_nonneg hlamk_nn hgap_pos.le) (norm_nonneg (wk - pN))]
  rw [hwk_norm, mul_one] at hPN_l2
  have hlamk_nn : 0 ≤ lamk := heig_k.nonneg hΩ hC
  calc ‖wk - wN k‖
      ≤ 2 * ‖wk - pN‖ + 2 * ‖pN - vNk‖ := htri_total
    _ ≤ 2 * ‖wk - pN‖ + 2 * ((lamk / δ_gap) * ‖wk - pN‖) := by gcongr
    _ = 2 * (1 + lamk / δ_gap) * ‖wk - pN‖ := by ring
    _ ≤ 2 * (1 + lamk / δ_gap) * (C_P / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hPN_l2 (by positivity)
    _ = (2 * (1 + lamk / δ_gap) * C_P) / (N : ℝ) ^ 2 := by ring

/-- **Non-vacuity witness for Section 3 & Subsection 3.1**: on `Ω = [0, 2π]` with
`periodicTrigMicromodulus (3π)` and the 2-dimensional Fourier subspace `V_N = span{e_0, e_1}`
where `e_0(x) = (2π)^{-1/2}` (`λ_0 = 0`) and `e_1(x) = π^{-1/2} cos x` (`λ_1 = π`), `P_N` is the
exact `L^2` orthogonal projection onto `V_N`, satisfying Lemma 2, Theorem 3, and Theorem 4. -/
theorem witness_spectralConvergence_rankTwo :
    let Ω := Set.Icc (0 : ℝ) (2 * Real.pi)
    let δ := 3 * Real.pi
    let C := periodicTrigMicromodulus
    let hΩ : volume Ω < ⊤ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    let hC := isMicromodulus_periodicTrigMicromodulus.isBoundedEvenNonnegKernel
    let e₀ : L2Domain Ω := (MemLp.of_bound
      (continuous_const (y := (Real.sqrt (2 * Real.pi))⁻¹)).aestronglyMeasurable
      (Real.sqrt (2 * Real.pi))⁻¹ (ae_of_all _ fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))])).toLp
      (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹)
    let e₁ : L2Domain Ω := (MemLp.of_bound
      ((continuous_const (y := (Real.sqrt Real.pi)⁻¹)).mul Real.continuous_cos).aestronglyMeasurable
      (Real.sqrt Real.pi)⁻¹ (ae_of_all _ fun x ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.abs_cos_le_one x))).toLp
      (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.cos x)
    let w : Fin 2 → L2Domain Ω := ![e₀, e₁]
    let lam : Fin 2 → ℝ := ![0, Real.pi]
    let V_N : Submodule ℝ (L2Domain Ω) := Submodule.span ℝ (Set.range w)
    IsWeakEigenpair Ω δ C (lam 0) (w 0) ∧
      IsWeakEigenpair Ω δ C (lam 1) (w 1) ∧
      peridynamicMinMaxEigenvalue Ω δ C hΩ hC 0 ≤
        discreteMinMaxEigenvalue Ω δ C hΩ hC V_N 0 ∧
      discreteMinMaxEigenvalue Ω δ C hΩ hC V_N 0 ≤
        peridynamicMinMaxEigenvalue Ω δ C hΩ hC 0 * (1 + 0 / (4 : ℝ) ^ 2) ∧
      ‖w 1 - w 1‖ ≤ (2 * (1 + lam 1 / Real.pi) * 0) / (4 : ℝ) ^ 2 := by
  intro Ω δ C hΩ hC e₀ e₁ w lam V_N
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hmem0 : MemLp (fun _ : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹) 2 (volume.restrict Ω) :=
    MemLp.of_bound (continuous_const.aestronglyMeasurable) _ (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))])
  have hmem1 : MemLp (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.cos x) 2 (volume.restrict Ω) :=
    MemLp.of_bound ((continuous_const.mul Real.continuous_cos).aestronglyMeasurable) _
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
          (Real.abs_cos_le_one x))
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : ∫ x in Ω, inner ℝ (e₀ x) (e₀ x) =
          ∫ _ in Ω, ((Real.sqrt (2 * Real.pi))⁻¹) ^ 2 :=
        integral_congr_ae ((MemLp.coeFn_toLp hmem0).mono fun x hx ↦ by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, sq])
      rw [h1, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal h2pi_pos.le, inv_pow, Real.sq_sqrt h2pi_pos.le]
      field_simp [h2pi_pos.ne']
    nlinarith [norm_nonneg e₀]
  have he₁_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : ∫ x in Ω, inner ℝ (e₁ x) (e₁ x) =
          ∫ x in Ω, ((Real.sqrt Real.pi)⁻¹) ^ 2 * Real.cos x ^ 2 :=
        integral_congr_ae ((MemLp.coeFn_toLp hmem1).mono fun x hx ↦ by
          dsimp only; rw [hx, RCLike.inner_apply, conj_trivial]; ring)
      have hcos_int : ∫ x in Ω, Real.cos x ^ 2 = Real.pi := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi_pos.le]
        simp_rw [show ∀ x : ℝ, Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 from
          fun x ↦ by linarith [Real.cos_two_mul x]]
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const
            (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
          sub_zero, smul_eq_mul, mul_one,
          intervalIntegral.integral_comp_mul_left Real.cos (by norm_num : (2 : ℝ) ≠ 0),
          integral_cos, show Real.sin (2 * (2 * Real.pi)) = 0 from by
            rw [show (2 : ℝ) * (2 * Real.pi) = ((4 : ℤ) : ℝ) * Real.pi by ring,
              Real.sin_int_mul_pi]]
        simp
      rw [h1, integral_const_mul, hcos_int, inv_pow, Real.sq_sqrt Real.pi_pos.le]
      field_simp [Real.pi_pos.ne']
    nlinarith [norm_nonneg e₁]
  have he01_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have h1 : ∫ x in Ω, inner ℝ (e₀ x) (e₁ x) =
        ∫ x in Ω, ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt Real.pi)⁻¹) * Real.cos x :=
      integral_congr_ae ((MemLp.coeFn_toLp hmem0).mp ((MemLp.coeFn_toLp hmem1).mono
        fun x hx1 hx0 ↦ by
          dsimp only; rw [hx0, hx1, RCLike.inner_apply, conj_trivial]; ring))
    rw [h1, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h2pi_pos.le, integral_cos, Real.sin_two_pi,
      Real.sin_zero, sub_self, mul_zero]
  have horth : ∀ i j : Fin 2, ⟪w i, w j⟫_ℝ = if i = j then 1 else 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · simp [w, he₀_norm]
    · simp [w, he01_orth]
    · rw [real_inner_comm]; simp [w, he01_orth]
    · simp [w, he₁_norm]
  have heig0 : IsWeakEigenpair Ω δ C (lam 0) (w 0) := by
    simp only [w, lam, Matrix.cons_val_zero]
    refine ⟨fun h0 ↦ by rw [h0, norm_zero] at he₀_norm; norm_num at he₀_norm, fun v ↦ ?_⟩
    rw [peridynamicDirichletPairing_def, TauCeti.PDE.nonlocalDirichletForm_apply, zero_mul,
      mul_eq_zero]
    right
    refine integral_eq_zero_of_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (β := ℝ)
        (ν := volume.restrict Ω)).tendsto_ae.eventually (MemLp.coeFn_toLp hmem0),
      (Measure.quasiMeasurePreserving_snd (α := ℝ)
        (μ := volume.restrict Ω)).tendsto_ae.eventually (MemLp.coeFn_toLp hmem0)] with z hz1 hz2
    change (e₀ z.1 - e₀ z.2) * (v z.1 - v z.2) * peridynamicKernel δ C z.1 z.2 = 0
    rw [hz1, hz2]; simp
  have heig1 : IsWeakEigenpair Ω δ C (lam 1) (w 1) := by
    have hclass1 : IsClassicalEigenpair Ω δ C Real.pi
        (fun x ↦ (Real.sqrt Real.pi)⁻¹ * Real.cos x) := by
      refine ⟨fun x hx ↦ ?_, 0, ⟨le_rfl, h2pi_pos.le⟩, ?_⟩
      · have hsmul := peridynamicOp_smul Ω δ C (Real.sqrt Real.pi)⁻¹ Real.cos x
        change peridynamicOp Ω δ C (fun y ↦ (Real.sqrt Real.pi)⁻¹ * Real.cos y) x = _ at hsmul
        have hcos := isClassicalEigenpair_periodicTrig_cos.1 x hx
        have hcos' : peridynamicOp Ω δ C Real.cos x = -(Real.pi * Real.cos x) := by linarith
        rw [hsmul, hcos']; ring
      · simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
    have hw1_ne : e₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he₁_norm; norm_num at he₁_norm
    simpa [w, lam] using classical_to_weak_eigenpair measurableSet_Icc hΩ hC hclass1 hmem1 hw1_ne
  have hli : LinearIndependent ℝ w :=
    LinearMap.BilinForm.linearIndependent_of_b_orthonormal (l2InnerBilinForm Ω) horth
  have hdim_VN : Module.finrank ℝ V_N = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hlam0_eq : peridynamicMinMaxEigenvalue Ω δ C hΩ hC 0 =
      (fun _ : Fin 1 ↦ lam 0) (Fin.last 0) :=
    peridynamicMinMaxEigenvalue_eq_of_orthonormal_eigenpairs hΩ hC
      (e := fun _ : Fin 1 ↦ w 0) (μ := fun _ : Fin 1 ↦ lam 0)
      (fun _ _ _ ↦ le_rfl) (fun _ ↦ heig0)
      (fun i j ↦ by fin_cases i; fin_cases j; simpa using horth 0 0)
      (fun v _ ↦ by
        simp only [lam, Matrix.cons_val_zero, zero_mul]
        have hnn := peridynamicDirichletForm_self_nonneg Ω δ C hΩ hC v
        rwa [peridynamicDirichletForm_apply] at hnn)
  let P_N : L2Domain Ω →ₗ[ℝ] L2Domain Ω :=
    { toFun := fun u ↦ ∑ i : Fin 2, ⟪w i, u⟫_ℝ • w i
      map_add' := fun u₁ u₂ ↦ by
        simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [inner_smul_right, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hPN_range : ∀ u, P_N u ∈ V_N := fun u ↦
    V_N.sum_mem (t := Finset.univ) fun i _ ↦ V_N.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hPN_id : ∀ u ∈ V_N, P_N u = u := fun u hu ↦ by
    rw [Submodule.mem_span_range_iff_exists_fun] at hu
    obtain ⟨c, rfl⟩ := hu
    dsimp only [P_N, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [inner_sum]
    simp only [inner_smul_right, horth, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hPN_ritz : ∀ u ∈ Submodule.span ℝ (Set.range fun _ : Fin 1 ↦ w 0),
      IsEnergyRitzProjection Ω δ C V_N u (P_N u) := fun u hu ↦ by
    have hu' : u ∈ V_N := Submodule.span_mono
      (by rintro _ ⟨i, rfl⟩; exact ⟨0, rfl⟩) hu
    rw [hPN_id u hu', isEnergyRitzProjection_iff]
    refine ⟨hu', fun vN _ ↦ ?_⟩
    rw [sub_self]
    have hp := peridynamicDirichletPairing_smul_left (Ω := Ω) (δ := δ) (C := C) 0 0 vN
    rwa [zero_smul, zero_mul] at hp
  have : Module.Finite ℝ V_N := Module.Finite.span_of_finite ℝ (Set.finite_range w)
  have hconv3 := theorem3_eigenvalue_convergence hΩ hC (V_N := V_N) (k := 0) (N := 4)
    (by omega) (fun _ _ _ ↦ le_rfl) (fun _ ↦ heig0)
    (fun i j ↦ by fin_cases i; fin_cases j; simpa using horth 0 0) hlam0_eq
    P_N hPN_range hPN_ritz (C_P := 0) le_rfl (by norm_num)
    (fun u hu ↦ by
      have hu' : u ∈ V_N := Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨0, rfl⟩) hu
      rw [hPN_id u hu', sub_self, norm_zero]; simp)
  have hdisc_eig : ∀ i : Fin 2, IsDiscreteWeakEigenpair Ω δ C V_N (lam i) (w i) := fun i ↦ by
    have hwi : IsWeakEigenpair Ω δ C (lam i) (w i) := by fin_cases i <;> assumption
    exact ⟨Submodule.subset_span ⟨i, rfl⟩, hwi.1, fun vN _ ↦ hwi.2 vN⟩
  have hritz1 : IsEnergyRitzProjection Ω δ C V_N (w 1) (w 1) := by
    rw [isEnergyRitzProjection_iff]
    refine ⟨Submodule.subset_span ⟨1, rfl⟩, fun vN _ ↦ ?_⟩
    rw [sub_self]
    have hp := peridynamicDirichletPairing_smul_left (Ω := Ω) (δ := δ) (C := C) 0 0 vN
    rwa [zero_smul, zero_mul] at hp
  have hconv4 := theorem4_eigenfunction_convergence hΩ hC (V_N := V_N) (m := 2) (N := 4)
    (k := 1) heig1 (by simpa [w] using he₁_norm) hdisc_eig horth rfl hritz1
    (δ_gap := Real.pi) Real.pi_pos
    (fun i hik ↦ by
      fin_cases i
      · simp [lam, abs_of_pos Real.pi_pos]
      · exact absurd rfl hik)
    (by simp [w, he₁_norm]) (C_P := 0)
    (by simp)
  exact ⟨heig0, heig1, hconv3.1, by simpa using hconv3.2, hconv4⟩

end ConvergenceTheorems
end Papers.arxiv_2105_14483
end
