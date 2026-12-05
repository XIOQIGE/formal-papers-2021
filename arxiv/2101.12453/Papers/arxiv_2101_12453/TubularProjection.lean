module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenyuan Wu, Changbo Chen, "A Companion
   Curve Tracing Method for Rank-deficient Polynomial Systems", arXiv:2101.12453v1,
   https://arxiv.org/abs/2101.12453. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Papers.arxiv_2101_12453.Defs
public import Papers.arxiv_2101_12453.Embeddings
public import TauCeti.Geometry.Manifold.TubularNeighborhood.VectorBundle

import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.Manifold.RegularValue.Polynomial
import TauCeti.Geometry.Manifold.TubularNeighborhood.LocalInverse
import TauCeti.Geometry.Manifold.TubularNeighborhood.WholeBundle.GlobalInverse
import TauCeti.Topology.MetricSpace.ContinuousRadius

/-!
# Tubular Neighborhoods and Isolated Simple Lagrangian Zeros (Section 6.1)

First half of Section 6.1 of Wenyuan Wu and Changbo Chen,
*"A Companion Curve Tracing Method for Rank-deficient Polynomial Systems"* (`arXiv:2101.12453v1`):

- Nonsingular / isolated simple zeros over `ℝ` and `ℂ` (`IsSimpleZero` and isolation/bijectivity
  API).
- General tubular neighborhood theorem (`thm_tubular`, Theorem 6.1) for arbitrary
  `C^∞` embedded boundaryless submanifolds of `EuclideanSpace ℝ (Fin m)`, plus the polynomial
  complete-intersection specialization (`thm_tubular_realVariety`) and non-algebraic / non-closed
  submanifold witnesses (`thm_tubular_expGraph_witness`, `thm_tubular_openInterval_witness`).
- Unique distance-minimizing projection and isolated simple Lagrangian zero in a shrunk tubular
  neighborhood (`lem_regular2_affineZeroLocus`, `lem_regular2`, Lemma 6.2).

## Main declarations

- `IsSimpleZero`, `isSimpleZero_iff`, `isSimpleZero_of_injective_mulVec`,
  `IsSimpleZero.bijective_mulVec`, `IsSimpleZero.exists_isOpen_inter_eq_singleton`,
  `IsSimpleZero.complex_mem_affineZeroLocus`, `IsSimpleZero.complex_det_ne_zero`,
  `IsSimpleZero.complex_bijective_mulVec`,
  `IsSimpleZero.exists_isOpen_inter_complex_eq_singleton`.
- `thm_tubular`, `thm_tubular_realVariety`, `thm_tubular_expGraph_witness`,
  `thm_tubular_openInterval_witness`, `lem_regular2_affineZeroLocus`, `lem_regular2`.

## Source correspondence

- Theorem 6.1 (Section 6.1): `thm_tubular`,
  `thm_tubular_realVariety`, `thm_tubular_expGraph_witness`, `thm_tubular_openInterval_witness`.
- Lemma 6.2 (Section 6.1): `lem_regular2_affineZeroLocus`,
  `lem_regular2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_12453

open Filter MvPolynomial Set Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix

section IsolatedSimpleZeros

/-- A point `z : σ → ℝ` is a simple zero of a square polynomial system `P : σ → MvPolynomial σ ℝ`
when `z ∈ TauCeti.affineZeroLocus P` and `(TauCeti.jacobiMatrixAt P z).det ≠ 0`. -/
def IsSimpleZero {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : σ → MvPolynomial σ ℝ) (z : σ → ℝ) : Prop :=
  z ∈ TauCeti.affineZeroLocus P ∧ (TauCeti.jacobiMatrixAt P z).det ≠ 0

/-- Definitional characterization of `IsSimpleZero`. -/
theorem isSimpleZero_iff {σ : Type*} [Fintype σ] [DecidableEq σ]
    (P : σ → MvPolynomial σ ℝ) (z : σ → ℝ) :
    IsSimpleZero P z ↔ z ∈ TauCeti.affineZeroLocus P ∧ (TauCeti.jacobiMatrixAt P z).det ≠ 0 :=
  Iff.rfl

theorem isSimpleZero_of_injective_mulVec {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : z ∈ TauCeti.affineZeroLocus P)
    (hinj : Function.Injective (TauCeti.jacobiMatrixAt P z).mulVec) :
    IsSimpleZero P z := by
  refine ⟨hz, ?_⟩
  have hunit : IsUnit (TauCeti.jacobiMatrixAt P z) :=
    (Matrix.mulVec_injective_iff_isUnit).mp hinj
  exact (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero

theorem IsSimpleZero.mem_affineZeroLocus {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    z ∈ TauCeti.affineZeroLocus P :=
  hz.1

theorem IsSimpleZero.det_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    (TauCeti.jacobiMatrixAt P z).det ≠ 0 :=
  hz.2

private lemma bijective_mulVec_of_det_ne_zero {𝕜 σ : Type*} [Field 𝕜] [Fintype σ] [DecidableEq σ]
    {A : Matrix σ σ 𝕜} (hdet : A.det ≠ 0) :
    Function.Bijective A.mulVec := by
  have hunit : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hinj : Function.Injective A.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  have hsurj : Function.Surjective A.mulVec :=
    (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mp hinj
  exact ⟨hinj, hsurj⟩

private lemma eval_map_ofReal {σ : Type*} (p : MvPolynomial σ ℝ) (z : σ → ℝ) :
    MvPolynomial.eval (fun j ↦ (z j : ℂ)) (MvPolynomial.map (algebraMap ℝ ℂ) p) =
      (MvPolynomial.eval z p : ℂ) := by
  rw [MvPolynomial.eval_map]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
      rw [MvPolynomial.eval₂_add, MvPolynomial.eval_add, Complex.ofReal_add, hp, hq]
  | mul_X p j hp =>
      rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval_mul,
        MvPolynomial.eval_X, Complex.ofReal_mul, hp]

private lemma exists_isOpen_inter_affineZeroLocus_eq_singleton_of_det_ne_zero
    {𝕜 σ : Type*} [RCLike 𝕜] [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ 𝕜} {z : σ → 𝕜} (hz : z ∈ TauCeti.affineZeroLocus P)
    (hdet : (TauCeti.jacobiMatrixAt P z).det ≠ 0) :
    ∃ W : Set (σ → 𝕜), IsOpen W ∧ z ∈ W ∧ W ∩ TauCeti.affineZeroLocus P = {z} := by
  let F : (σ → 𝕜) → (σ → 𝕜) := fun y i ↦ MvPolynomial.eval y (P i)
  have hF_an : AnalyticOnNhd 𝕜 F Set.univ := TauCeti.analyticOnNhd_eval_family P
  have hF_cd : ContDiffAt 𝕜 1 F z := (hF_an.contDiff.contDiffAt).of_le le_top
  have hbij : Function.Bijective (fderiv 𝕜 F z : (σ → 𝕜) →ₗ[𝕜] (σ → 𝕜)) := by
    have hfun := congrArg (fun T : (σ → 𝕜) →ₗ[𝕜] (σ → 𝕜) ↦ ⇑T) (TauCeti.fderiv_eval_family P z)
    change Function.Bijective (fderiv 𝕜 F z)
    rw [show ⇑(fderiv 𝕜 F z) = (TauCeti.jacobiMatrixAt P z).mulVec from hfun]
    exact bijective_mulVec_of_det_ne_zero hdet
  let e : (σ → 𝕜) ≃L[𝕜] (σ → 𝕜) :=
    (LinearEquiv.ofBijective (fderiv 𝕜 F z : (σ → 𝕜) →ₗ[𝕜] (σ → 𝕜)) hbij).toContinuousLinearEquiv
  have he : (e : (σ → 𝕜) →L[𝕜] (σ → 𝕜)) = fderiv 𝕜 F z := by ext v i; rfl
  have hstr : HasStrictFDerivAt F (e : (σ → 𝕜) →L[𝕜] (σ → 𝕜)) z := by
    rw [he]
    exact hF_cd.hasStrictFDerivAt_fderiv one_ne_zero
  let Φ := hstr.toOpenPartialHomeomorph F
  refine ⟨Φ.source, Φ.open_source, hstr.mem_toOpenPartialHomeomorph_source, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hyΦ, hyZ⟩ ↦ ?_, ?_⟩
  · have hFy : F y = 0 := funext fun i ↦ (TauCeti.mem_affineZeroLocus.mp hyZ) i
    have hFz : F z = 0 := funext fun i ↦ (TauCeti.mem_affineZeroLocus.mp hz) i
    exact Φ.injOn hyΦ hstr.mem_toOpenPartialHomeomorph_source (by simp [Φ, hFy, hFz])
  · rintro rfl
    exact ⟨hstr.mem_toOpenPartialHomeomorph_source, hz⟩

/-- At a simple zero `z` of `P`, `(jacobiMatrixAt P z).mulVec` is bijective over `ℝ`. -/
theorem IsSimpleZero.bijective_mulVec {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    Function.Bijective (TauCeti.jacobiMatrixAt P z).mulVec :=
  bijective_mulVec_of_det_ne_zero hz.det_ne_zero

/-- A simple zero `z` of `P` is isolated in `TauCeti.affineZeroLocus P ⊆ ℝ^σ`. -/
theorem IsSimpleZero.exists_isOpen_inter_eq_singleton {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    ∃ W : Set (σ → ℝ), IsOpen W ∧ z ∈ W ∧ W ∩ TauCeti.affineZeroLocus P = {z} :=
  exists_isOpen_inter_affineZeroLocus_eq_singleton_of_det_ne_zero hz.1 hz.2

/-- The real embedding of a simple zero of `P` lies in the complex affine zero locus of `P`. -/
theorem IsSimpleZero.complex_mem_affineZeroLocus {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    (fun j ↦ (z j : ℂ)) ∈
      TauCeti.affineZeroLocus (fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P i)) := by
  rw [TauCeti.mem_affineZeroLocus]
  intro i
  rw [eval_map_ofReal, TauCeti.mem_affineZeroLocus.mp hz.1 i, Complex.ofReal_zero]

/-- At a simple zero `z` of `P`, the complexified Jacobian determinant is nonzero. -/
theorem IsSimpleZero.complex_det_ne_zero {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    (TauCeti.jacobiMatrixAt (fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P i))
      (fun j ↦ (z j : ℂ))).det ≠ 0 := by
  have hmat : TauCeti.jacobiMatrixAt (fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P i))
      (fun j ↦ (z j : ℂ)) = (algebraMap ℝ ℂ).mapMatrix (TauCeti.jacobiMatrixAt P z) := by
    ext i j
    simp only [TauCeti.jacobiMatrixAt_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      MvPolynomial.pderiv_map]
    exact eval_map_ofReal (MvPolynomial.pderiv j (P i)) z
  rw [hmat, ← RingHom.map_det (algebraMap ℝ ℂ)]
  simpa using hz.2

/-- At a simple zero `z` of `P`, the complexified Jacobian linear map is bijective over `ℂ`. -/
theorem IsSimpleZero.complex_bijective_mulVec {σ : Type*} [Fintype σ] [DecidableEq σ]
    {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    Function.Bijective
      (TauCeti.jacobiMatrixAt (fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P i))
        (fun j ↦ (z j : ℂ))).mulVec :=
  bijective_mulVec_of_det_ne_zero hz.complex_det_ne_zero

/-- A simple zero `z` of `P` is isolated in the complex zero locus of `P` in `ℂ^σ`. -/
theorem IsSimpleZero.exists_isOpen_inter_complex_eq_singleton {σ : Type*} [Fintype σ]
    [DecidableEq σ] {P : σ → MvPolynomial σ ℝ} {z : σ → ℝ} (hz : IsSimpleZero P z) :
    ∃ W : Set (σ → ℂ), IsOpen W ∧ (fun j ↦ (z j : ℂ)) ∈ W ∧
      W ∩ TauCeti.affineZeroLocus (fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (P i)) =
        {fun j ↦ (z j : ℂ)} :=
  exists_isOpen_inter_affineZeroLocus_eq_singleton_of_det_ne_zero
    hz.complex_mem_affineZeroLocus hz.complex_det_ne_zero

end IsolatedSimpleZeros

section TubularHelpers

private lemma card_le_of_full_row_rank {σ ι : Type*} [Fintype σ] [Fintype ι]
    {h : ι → MvPolynomial σ ℝ} (hne : {x : EuclideanSpace ℝ σ |
      x.ofLp ∈ TauCeti.affineZeroLocus h}.Nonempty)
    (hfull : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec) :
    Fintype.card ι ≤ Fintype.card σ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hle := LinearMap.finrank_le_finrank_of_surjective
    (f := (TauCeti.jacobiMatrixAt h x₀.ofLp).mulVecLin) (hfull x₀.ofLp hx₀)
  simpa [Module.finrank_fintype_fun_eq_card] using hle

private lemma pderiv_inl_rename_inl {σ ι : Type*} (r : σ) (p : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv (Sum.inl (β := ι) r) (MvPolynomial.rename Sum.inl p) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv r p) :=
  MvPolynomial.pderiv_rename Sum.inl_injective r p

private lemma pderiv_inr_rename_inl_gen {σ ι : Type*} (l : ι) (p : MvPolynomial σ ℝ) :
    MvPolynomial.pderiv (Sum.inr (α := σ) l) (MvPolynomial.rename Sum.inl p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma jacobiMatrixAt_lagrangianSys_mulVec_inr {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ) (b x Δx : σ → ℝ) (lam Δlam : ι → ℝ) (j : ι) :
    ((TauCeti.jacobiMatrixAt (lagrangianSys h b) (Sum.elim x lam)).mulVec
      (Sum.elim Δx Δlam)) (Sum.inr j) =
      ((TauCeti.jacobiMatrixAt h x).mulVec Δx) j := by
  classical
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, lagrangianSys_inr, pderiv_inr_rename_inl_gen,
    pderiv_inl_rename_inl, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
    MvPolynomial.eval_rename, Function.comp_def]

private lemma jacobiMatrixAt_lagrangianSys_mulVec_inl {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ) (b x Δx : σ → ℝ) (lam Δlam : ι → ℝ) (i : σ) :
    ((TauCeti.jacobiMatrixAt (lagrangianSys h b) (Sum.elim x lam)).mulVec
      (Sum.elim Δx Δlam)) (Sum.inl i) =
      Δx i - ∑ j : ι, ((∑ r : σ, MvPolynomial.eval x (pderiv r (pderiv i (h j))) * Δx r) *
        lam j + MvPolynomial.eval x (pderiv i (h j)) * Δlam j) := by
  classical
  simp only [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, lagrangianSys_inl]
  have h1 : (∑ r : σ, MvPolynomial.eval (Sum.elim x lam)
      (MvPolynomial.pderiv (Sum.inl r) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
        ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) *
      Δx r) =
      Δx i - ∑ j : ι, (∑ r : σ, MvPolynomial.eval x (pderiv r (pderiv i (h j))) * Δx r) *
        lam j := by
    have hpd : ∀ r : σ, MvPolynomial.eval (Sum.elim x lam)
        (MvPolynomial.pderiv (Sum.inl r) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
          ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) =
        (if r = i then (1 : ℝ) else 0) -
          ∑ j : ι, MvPolynomial.eval x (pderiv r (pderiv i (h j))) * lam j := fun r ↦ by
      simp only [map_sub, map_sum, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, sub_zero,
        MvPolynomial.pderiv_mul, pderiv_inl_rename_inl, MvPolynomial.pderiv_X,
        Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_zero, add_zero,
        map_mul, MvPolynomial.eval_X, Sum.elim_inr, MvPolynomial.eval_rename,
        Function.comp_def, Sum.elim_inl]
      simp [eq_comm]
    simp only [hpd, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : (∑ l : ι, MvPolynomial.eval (Sum.elim x lam)
      (MvPolynomial.pderiv (Sum.inr l) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
        ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) *
      Δlam l) =
      - ∑ j : ι, MvPolynomial.eval x (pderiv i (h j)) * Δlam j := by
    have hpd : ∀ l : ι, MvPolynomial.eval (Sum.elim x lam)
        (MvPolynomial.pderiv (Sum.inr l) (MvPolynomial.X (Sum.inl i) - MvPolynomial.C (b i) -
          ∑ j : ι, MvPolynomial.rename Sum.inl (pderiv i (h j)) * MvPolynomial.X (Sum.inr j))) =
        - MvPolynomial.eval x (pderiv i (h l)) := fun l ↦ by
      simp only [map_sub, map_sum, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, sub_zero,
        MvPolynomial.pderiv_mul, pderiv_inr_rename_inl_gen, zero_mul, zero_add,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, Sum.inr.injEq, mul_ite, mul_one, mul_zero,
        zero_sub, map_neg, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        MvPolynomial.eval_rename, Function.comp_def, Sum.elim_inl]
    simp only [hpd, neg_mul, Finset.sum_neg_distrib]
  rw [h1, h2]
  simp only [Finset.sum_add_distrib]
  ring

private lemma unique_lagrangian_kkt_of_min {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ)
    (hfull : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec)
    {b x_b : EuclideanSpace ℝ σ} (hmem : x_b.ofLp ∈ TauCeti.affineZeroLocus h)
    (hmin : IsMinOn (dist · b)
      {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h} x_b) :
    ∃! lam_b : ι → ℝ,
      Sum.elim x_b.ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp) := by
  let V := EuclideanSpace ℝ σ
  let P : Optimization.NonlinearProgram V ι Empty :=
    { obj := fun x ↦ ‖x - b‖ ^ 2
      eqCon := fun i x ↦ MvPolynomial.eval x.ofLp (h i)
      ineqCon := isEmptyElim }
  have hfeas : P.IsFeasible x_b := ⟨fun i ↦ TauCeti.mem_affineZeroLocus.mp hmem i, isEmptyElim⟩
  have hloc : IsLocalMinOn P.obj P.feasibleSet x_b := by
    refine IsMinOn.isLocalMinOn fun z hz ↦ ?_
    have hzM : z.ofLp ∈ TauCeti.affineZeroLocus h := TauCeti.mem_affineZeroLocus.mpr hz.1
    have hd : dist x_b b ≤ dist z b := hmin hzM
    change ‖x_b - b‖ ^ 2 ≤ ‖z - b‖ ^ 2
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg hd 2
  have hObj : DifferentiableAt ℝ P.obj x_b :=
    (((hasFDerivAt_id x_b).sub_const b).norm_sq).differentiableAt
  have hEq_cd : ∀ i : ι, ContDiff ℝ ∞ (P.eqCon i) := fun i ↦ by
    have heq : P.eqCon i = ((fun g : Unit → ℝ ↦ g ()) ∘
        (fun y : σ → ℝ ↦ fun _ : Unit ↦ MvPolynomial.eval y (h i))) ∘
        (EuclideanSpace.equiv σ ℝ) := rfl
    rw [heq]
    have h1 : ContDiff ℝ ∞ (fun y : σ → ℝ ↦ fun _ : Unit ↦ MvPolynomial.eval y (h i)) :=
      (TauCeti.analyticOnNhd_eval_family (fun _ : Unit ↦ h i)).contDiff.of_le le_top
    exact (((ContinuousLinearMap.proj () : (Unit → ℝ) →L[ℝ] ℝ).contDiff.of_le le_top).comp
      h1).comp ((EuclideanSpace.equiv σ ℝ).contDiff.of_le le_top)
  have hlicq : P.HasLICQ x_b := by
    rw [P.hasLICQ_iff_forall_sum_eq_zero x_b]
    intro μ ν _ hsum
    obtain ⟨u, hu⟩ := hfull x_b.ofLp hmem μ
    have hfd_eval : ∀ i : ι, fderiv ℝ (P.eqCon i) x_b (WithLp.toLp 2 u) =
        ((TauCeti.jacobiMatrixAt h x_b.ofLp).mulVec u) i := fun i ↦ by
      have hcomp := (MvPolynomial.hasFDerivAt_eval (h i) x_b.ofLp).comp x_b
        (EuclideanSpace.equiv σ ℝ).toContinuousLinearMap.hasFDerivAt
      have heq : (fun y ↦ MvPolynomial.eval y (h i)) ∘ WithLp.ofLp = P.eqCon i := rfl
      rw [heq] at hcomp
      rw [hcomp.fderiv]
      simp [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply]
      rfl
    have hval := congrArg (fun L : StrongDual ℝ V ↦ L (WithLp.toLp 2 u)) hsum
    simp only [sum_apply, smul_apply, smul_eq_mul, Fintype.sum_empty, add_zero] at hval
    have hsq : ∑ i : ι, μ i ^ 2 = 0 := by
      calc ∑ i : ι, μ i ^ 2 = ∑ i : ι, μ i * ((TauCeti.jacobiMatrixAt h x_b.ofLp).mulVec u) i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [congrFun hu i, sq]
        _ = ∑ i : ι, μ i * fderiv ℝ (P.eqCon i) x_b (WithLp.toLp 2 u) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hfd_eval i]
        _ = 0 := hval
    have hμ0 : μ = 0 := funext fun i ↦
      sq_eq_zero_iff.mp (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hsq i
        (Finset.mem_univ i))
    exact ⟨hμ0, funext isEmptyElim⟩
  obtain ⟨⟨μ, ν⟩, hkkt_p, hkkt_uniq⟩ :=
    P.existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ hfeas hloc hObj
      (fun i ↦ (hEq_cd i).contDiffAt.of_le (by simp)) isEmptyElim hlicq
  have hgrad_iff : ∀ lam : ι → ℝ,
      Sum.elim x_b.ofLp lam ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp) ↔
      P.IsKKTPoint x_b (2 • lam) (fun _ ↦ 0) := fun lam ↦ by
    rw [mem_affineZeroLocus_lagrangianSys_iff, P.isKKTPoint_iff, P.isFeasible_iff]
    have hObj_fd : fderiv ℝ P.obj x_b =
        2 • (InnerProductSpace.toDual ℝ V) (x_b - b) := by
      have h := ((hasFDerivAt_id x_b).sub_const b).norm_sq
      have hd : (2 • (innerSL ℝ (id x_b - b)).comp (ContinuousLinearMap.id ℝ V)) =
          2 • (InnerProductSpace.toDual ℝ V) (x_b - b) := by
        ext v; simp [two_smul]
      exact hd ▸ h.fderiv
    have hEq_fd : ∀ i : ι, fderiv ℝ (P.eqCon i) x_b =
        (InnerProductSpace.toDual ℝ V)
          (WithLp.toLp 2 fun j ↦ MvPolynomial.eval x_b.ofLp (pderiv j (h i))) := fun i ↦ by
      have hcomp := (MvPolynomial.hasFDerivAt_eval (h i) x_b.ofLp).comp x_b
        (EuclideanSpace.equiv σ ℝ).toContinuousLinearMap.hasFDerivAt
      have heq : (fun y ↦ MvPolynomial.eval y (h i)) ∘ WithLp.ofLp = P.eqCon i := rfl
      rw [heq] at hcomp
      rw [hcomp.fderiv]
      ext v
      dsimp only [V]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_sum,
        Finset.sum_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul,
        ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]
      rfl
    have hstat_iff : (∀ i : σ, x_b.ofLp i - b.ofLp i =
        ∑ j : ι, MvPolynomial.eval x_b.ofLp (pderiv i (h j)) * lam j) ↔
        fderiv ℝ P.obj x_b - ∑ i : ι, (2 • lam) i • fderiv ℝ (P.eqCon i) x_b -
          ∑ j : Empty, (0 : ℝ) • fderiv ℝ (P.ineqCon j) x_b = 0 := by
      rw [hObj_fd]
      simp only [hEq_fd, Fintype.sum_empty, sub_zero, Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat]
      have heq_dual : (2 • (InnerProductSpace.toDual ℝ V) (x_b - b) -
          ∑ i : ι, (2 * lam i) • (InnerProductSpace.toDual ℝ V)
            (WithLp.toLp 2 fun j ↦ MvPolynomial.eval x_b.ofLp (pderiv j (h i)))) =
          (InnerProductSpace.toDual ℝ V) (2 • (x_b - b -
            WithLp.toLp 2 fun j ↦ ∑ i : ι,
              MvPolynomial.eval x_b.ofLp (pderiv j (h i)) * lam i)) := by
        ext v
        dsimp only [V]
        simp only [sub_apply, smul_apply, sum_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
          InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct, PiLp.smul_apply, PiLp.sub_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hs : (∑ x : ι, 2 * lam x * (v.ofLp j *
            MvPolynomial.eval x_b.ofLp (pderiv j (h x)))) =
            v.ofLp j * (2 * ∑ x : ι,
              MvPolynomial.eval x_b.ofLp (pderiv j (h x)) * lam x) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ ↦ by ring
        rw [hs]
        ring
      rw [heq_dual, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ V).injective,
        two_smul, ← two_smul ℝ, smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0), sub_eq_zero]
      constructor
      · intro hi; ext j; exact hi j
      · intro heq i; exact congrFun (congrArg WithLp.ofLp heq) i
    rw [hstat_iff]
    refine ⟨fun ⟨hs, hz⟩ ↦ ⟨⟨hz, isEmptyElim⟩, isEmptyElim, isEmptyElim, hs⟩,
      fun ⟨hf, _, _, hs⟩ ↦ ⟨hs, hf.1⟩⟩
  refine ⟨(2⁻¹ : ℝ) • μ, ?_, fun lam hlam ↦ ?_⟩
  · dsimp only
    rw [hgrad_iff]
    have h2μ : 2 • ((2⁻¹ : ℝ) • μ) = μ := by ext i; simp
    have hν : ν = fun _ ↦ 0 := funext isEmptyElim
    rw [h2μ, ← hν]
    exact hkkt_p
  · have hlam' := (hgrad_iff lam).mp hlam
    have heq := congrArg Prod.fst (hkkt_uniq (2 • lam, fun _ ↦ 0) hlam')
    ext i
    have hi := congrFun heq i
    simp only [Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hi ⊢
    linarith

private lemma chart_curve_hasDerivAt {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ)
    (hfull : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec)
    (x_M : TauCeti.affineZeroLocus h) {Δx : σ → ℝ}
    (hker : TauCeti.jacobiMatrixAt h x_M.1 *ᵥ Δx = 0) :
    let := TauCeti.affineZeroLocusChartedSpace hfull
    ∃ γ : ℝ → TauCeti.affineZeroLocus h, γ 0 = x_M ∧
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℝ) ∞ γ 0 ∧
      HasDerivAt (fun t ↦ (γ t : σ → ℝ)) Δx 0 := by
  let E := Fin (Fintype.card σ - Fintype.card ι) → ℝ
  let := TauCeti.affineZeroLocusChartedSpace hfull
  have : IsManifold 𝓘(ℝ, E) ∞ (TauCeti.affineZeroLocus h) :=
    TauCeti.isManifold_affineZeroLocus hfull ∞
  have hΔx_range : Δx ∈ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val x_M).range := by
    rw [TauCeti.range_mfderiv_coe_affineZeroLocus hfull x_M]
    exact LinearMap.mem_ker.mpr hker
  obtain ⟨v₀, hv₀⟩ := hΔx_range
  let v₀' : E := v₀
  let c_M := extChartAt 𝓘(ℝ, E) x_M
  let line : ℝ → E := fun t ↦ c_M x_M + t • v₀'
  let γ : ℝ → TauCeti.affineZeroLocus h := fun t ↦ c_M.symm (line t)
  have hγ0 : γ 0 = x_M := by
    change c_M.symm (c_M x_M + (0 : ℝ) • v₀') = x_M
    rw [zero_smul, add_zero, extChartAt_to_inv]
  have hline_cd : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hline_0 : line 0 ∈ c_M.target := by
    change c_M x_M + (0 : ℝ) • v₀' ∈ c_M.target
    rw [zero_smul, add_zero]
    exact mem_extChartAt_target x_M
  have hγ_cd : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ 0 :=
    ((contMDiffOn_extChartAt_symm x_M).contMDiffAt
      ((isOpen_extChartAt_target x_M).mem_nhds hline_0)).comp 0 hline_cd.contMDiff.contMDiffAt
  have hline_ev : ∀ᶠ t in 𝓝 (0 : ℝ), line t ∈ c_M.target :=
    hline_cd.continuous.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_target x_M).mem_nhds hline_0)
  have hcγ_ev : c_M ∘ γ =ᶠ[𝓝 (0 : ℝ)] line := by
    filter_upwards [hline_ev] with t ht
    exact c_M.right_inv ht
  have hline_deriv : HasDerivAt line v₀' 0 := by
    simpa only [line, id_def, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v₀').const_add (c_M x_M)
  let oneT : TangentSpace 𝓘(ℝ, ℝ) (0 : ℝ) := (NormedSpace.fromTangentSpace (0 : ℝ)).symm 1
  have hγ_mfderiv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0 oneT : E) = v₀' := by
    have hcomp :
        HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c_M (γ 0) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_M (γ 0)) :=
      hγ0 ▸ (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) (mem_chart_source E x_M)).hasMFDerivAt
    have hmf := (hcomp.comp 0 (hγ_cd.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (c_M ∘ γ) 0 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) line 0 :=
      hcγ_ev.mfderiv_eq
    rw [hmf] at h1
    have h1a := congrArg (fun T : TangentSpace 𝓘(ℝ, ℝ) 0 →L[ℝ] TangentSpace 𝓘(ℝ, E) (c_M (γ 0)) ↦
      (T oneT : E)) h1
    rw [ContinuousLinearMap.comp_apply] at h1a
    have hsub : ∀ (y₁ y₂ : TauCeti.affineZeroLocus h) (hy : y₁ = y₂)
        (w : TangentSpace 𝓘(ℝ, E) y₁) (w' : TangentSpace 𝓘(ℝ, E) y₂), (w : E) = (w' : E) →
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_M y₁) w : E) =
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_M y₂) w' : E) := by
      rintro y₁ _ rfl w w' hww'; exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_M y₁) hww'
    have h2 : ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c_M x_M) ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0) oneT) : E) =
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) line 0) oneT : E) := by
      rw [← hsub (γ 0) x_M hγ0 _ _ rfl]
      exact h1a
    rw [mfderiv_extChartAt_self] at h2
    have h2' : ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0) oneT : E) =
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) line 0) oneT : E) := h2
    have hrhs : ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) line 0) oneT : E) = v₀' := by
      rw [mfderiv_eq_fderiv, hline_deriv.hasFDerivAt.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      simp only [oneT, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul]
      rfl
    exact h2'.trans hrhs
  have hvalγ_cd : ContDiffAt ℝ ∞ (fun t ↦ (γ t : σ → ℝ)) 0 :=
    contMDiffAt_iff_contDiffAt.mp
      ((TauCeti.contMDiff_coe_affineZeroLocus hfull ∞).contMDiffAt.comp 0 hγ_cd)
  refine ⟨γ, hγ0, hγ_cd, ?_⟩
  have hmf_comp := mfderiv_comp (0 : ℝ)
    ((TauCeti.contMDiff_coe_affineZeroLocus hfull ∞).mdifferentiableAt (by simp) (x := γ 0))
    (hγ_cd.mdifferentiableAt (by simp))
  have h1 : fderiv ℝ (fun t ↦ (γ t : σ → ℝ)) 0 1 = Δx := by
    have hmf_eq : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, σ → ℝ) (Subtype.val ∘ γ) 0 oneT =
        (NormedSpace.fromTangentSpace (γ 0 : σ → ℝ)).symm Δx := by
      rw [hmf_comp, ContinuousLinearMap.comp_apply]
      have hstep : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val (γ 0))
          ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0) oneT) =
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val x_M) v₀ := by
        have heq1 : ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ 0) oneT : E) = v₀ := hγ_mfderiv
        have heq2 : ∀ (y₁ y₂ : TauCeti.affineZeroLocus h) (hy : y₁ = y₂) (w₁ w₂ : E),
            w₁ = w₂ →
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val y₁) w₁ : σ → ℝ) =
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val y₂) w₂ : σ → ℝ) := by
          rintro y₁ _ rfl w₁ _ rfl; rfl
        exact heq2 (γ 0) x_M hγ0 _ v₀ heq1
      exact hstep.trans hv₀
    have hmf_eq' := congrArg (NormedSpace.fromTangentSpace (γ 0 : σ → ℝ)) hmf_eq
    rw [ContinuousLinearEquiv.apply_symm_apply] at hmf_eq'
    have hlhs : (NormedSpace.fromTangentSpace (γ 0 : σ → ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, σ → ℝ) (Subtype.val ∘ γ) 0 oneT) =
        fderiv ℝ (fun t ↦ (γ t : σ → ℝ)) 0 1 := by
      rw [mfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      simp only [oneT, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
      rfl
    exact hlhs.symm.trans hmf_eq'
  rw [← h1]
  exact (hvalγ_cd.differentiableAt (by simp)).hasDerivAt

private lemma normalSubspace_of_min {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ)
    (hfull : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec)
    (b : EuclideanSpace ℝ σ) (y : TauCeti.affineZeroLocus h)
    (hmin : IsMinOn (fun z : TauCeti.affineZeroLocus h ↦
      ‖WithLp.toLp 2 (z : σ → ℝ) - b‖ ^ 2) Set.univ y) :
    let := TauCeti.affineZeroLocusChartedSpace hfull
    b - WithLp.toLp 2 (y : σ → ℝ) ∈
      TauCeti.normalSubspace 𝓘(ℝ, Fin (Fintype.card σ - Fintype.card ι) → ℝ)
        (fun z : TauCeti.affineZeroLocus h ↦ WithLp.toLp 2 (z : σ → ℝ)) y := by
  let V := EuclideanSpace ℝ σ
  let E := Fin (Fintype.card σ - Fintype.card ι) → ℝ
  let emb : TauCeti.affineZeroLocus h → V := fun z ↦ WithLp.toLp 2 (z : σ → ℝ)
  let := TauCeti.affineZeroLocusChartedSpace hfull
  have : IsManifold 𝓘(ℝ, E) ∞ (TauCeti.affineZeroLocus h) :=
    TauCeti.isManifold_affineZeroLocus hfull ∞
  have hf_inf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ emb :=
    (EuclideanSpace.equiv σ ℝ).symm.contDiff.contMDiff.comp
      (TauCeti.contMDiff_coe_affineZeroLocus hfull ∞)
  rw [TauCeti.mem_normalSubspace_iff]
  intro u
  let c := extChartAt 𝓘(ℝ, E) y
  have hyc : y ∈ c.source := mem_extChartAt_source y
  have hc_symm_mem : c.symm (c y) = y := extChartAt_to_inv y
  let F_c : E → ℝ := fun w ↦ ‖emb (c.symm w) - b‖ ^ 2
  have hmin_c : IsLocalMin F_c (c y) := by
    have hmin_y : IsMinFilter (fun z ↦ ‖emb z - b‖ ^ 2) (𝓝 (c.symm (c y))) (c.symm (c y)) :=
      hc_symm_mem.symm ▸ hmin.isLocalMin Filter.univ_mem
    have hcont : ContinuousAt c.symm (c y) := continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) y
    have htend : Tendsto c.symm (𝓝 (c y)) (𝓝 (c.symm (c y))) := by
      simpa [hc_symm_mem] using hcont.tendsto
    exact hmin_y.comp_of_tendsto htend
  have hfd0 : fderiv ℝ F_c (c y) = 0 := hmin_c.fderiv_eq_zero
  have hemb_diff : DifferentiableAt ℝ (emb ∘ c.symm) (c y) :=
    ((hf_inf y).contDiffAt_comp_extChartAt_symm).differentiableAt (by simp)
  have hF_fd : HasFDerivAt F_c
      ((2 • (InnerProductSpace.toDual ℝ V) (emb y - b)).comp
        (fderiv ℝ (emb ∘ c.symm) (c y))) (c y) := by
    have hsq : HasFDerivAt (fun v : V ↦ ‖v - b‖ ^ 2)
        (2 • (InnerProductSpace.toDual ℝ V) (emb (c.symm (c y)) - b))
        (emb (c.symm (c y))) := by
      have h := ((hasFDerivAt_id (emb (c.symm (c y)))).sub_const b).norm_sq
      have hd : (2 • (innerSL ℝ (id (emb (c.symm (c y))) - b)).comp
          (ContinuousLinearMap.id ℝ V)) =
          2 • (InnerProductSpace.toDual ℝ V) (emb (c.symm (c y)) - b) := by
        ext v; simp [two_smul]
      exact hd ▸ h
    have hcomp := hsq.comp (c y) hemb_diff.hasFDerivAt
    rwa [hc_symm_mem] at hcomp
  have h0 := congrArg (fun L : E →L[ℝ] ℝ ↦ L u) (hF_fd.fderiv.symm.trans hfd0)
  have hmf : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) emb y : E →L[ℝ] V) u = fderiv ℝ (emb ∘ c.symm) (c y) u := by
    rw [TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hyc hemb_diff, mfderiv_extChartAt_self]
    rfl
  simp only [ContinuousLinearMap.comp_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
    InnerProductSpace.toDual_apply_apply, zero_apply] at h0
  have hsub : ⟪emb y - b, fderiv ℝ (emb ∘ c.symm) (c y) u⟫_ℝ = 0 := by linarith
  rw [hmf, show b - emb y = -(emb y - b) by abel, inner_neg_left, hsub, neg_zero]

private lemma normalVec_hasDerivAt {σ ι : Type*} [Fintype σ] [Fintype ι]
    (h : ι → MvPolynomial σ ℝ) {γ : ℝ → σ → ℝ} {x₀ Δx : σ → ℝ}
    (lam_b Δlam : ι → ℝ) (hγ0 : γ 0 = x₀) (hγ_deriv : HasDerivAt γ Δx 0) :
    HasDerivAt
      (fun t ↦ WithLp.toLp 2 (-((TauCeti.jacobiMatrixAt h (γ t))ᵀ *ᵥ (lam_b + t • Δlam))))
      (WithLp.toLp 2 fun i : σ ↦ -∑ j : ι,
        ((∑ r : σ, MvPolynomial.eval x₀ (pderiv r (pderiv i (h j))) * Δx r) * lam_b j +
          MvPolynomial.eval x₀ (pderiv i (h j)) * Δlam j)) 0 := by
  let L_i : σ → ℝ →L[ℝ] ℝ := fun i ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
    (-∑ j : ι, ((∑ r : σ, MvPolynomial.eval x₀ (pderiv r (pderiv i (h j))) * Δx r) *
      lam_b j + MvPolynomial.eval x₀ (pderiv i (h j)) * Δlam j))
  have hcoord : ∀ i : σ, HasFDerivAt
      (fun t : ℝ ↦ -∑ j : ι, MvPolynomial.eval (γ t) (pderiv i (h j)) *
        (lam_b j + t * Δlam j)) (L_i i) (0 : ℝ) := fun i ↦ by
    let f_j : ι → ℝ → ℝ := fun j t ↦ MvPolynomial.eval (γ t) (pderiv i (h j))
    let df_j : ι → ℝ →L[ℝ] ℝ := fun j ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight
      (∑ r : σ, MvPolynomial.eval x₀ (pderiv r (pderiv i (h j))) * Δx r)
    have hev : ∀ j : ι, HasFDerivAt (f_j j) (df_j j) (0 : ℝ) := fun j ↦ by
      have hfd := (MvPolynomial.hasFDerivAt_eval (pderiv i (h j)) (γ 0)).comp
        (0 : ℝ) hγ_deriv.hasFDerivAt
      have heq : ((∑ r : σ, MvPolynomial.eval (γ 0) (pderiv r (pderiv i (h j))) •
          (ContinuousLinearMap.proj r : (σ → ℝ) →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ Δx)) = df_j j := by
        apply ContinuousLinearMap.ext_ring
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, FunLike.coe_smul,
          ContinuousLinearMap.proj_apply, ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, one_mul, df_j, hγ0]
      exact heq ▸ hfd
    let g_j : ι → ℝ → ℝ := fun j t ↦ lam_b j + t * Δlam j
    let dg_j : ι → ℝ →L[ℝ] ℝ := fun j ↦ (ContinuousLinearMap.id ℝ ℝ).smulRight (Δlam j)
    have hlin : ∀ j : ι, HasFDerivAt (g_j j) (dg_j j) (0 : ℝ) := fun j ↦ by
      have h : HasFDerivAt (fun t : ℝ ↦ lam_b j + id t • Δlam j)
          (0 + (ContinuousLinearMap.id ℝ ℝ).smulRight (Δlam j)) (0 : ℝ) :=
        (hasFDerivAt_const (lam_b j) (0 : ℝ)).fun_add
          ((hasFDerivAt_id (0 : ℝ)).smul_const (Δlam j))
      rw [zero_add] at h
      simpa [g_j, smul_eq_mul] using h
    have hsum : HasFDerivAt (fun t : ℝ ↦ -∑ j : ι, f_j j t * g_j j t)
        (-∑ j : ι, (f_j j 0 • dg_j j + g_j j 0 • df_j j)) (0 : ℝ) :=
      HasFDerivAt.fun_neg (HasFDerivAt.fun_sum fun j _ ↦ (hev j).fun_mul (hlin j))
    have heq_sum : -∑ j : ι, (f_j j 0 • dg_j j + g_j j 0 • df_j j) = L_i i := by
      apply ContinuousLinearMap.ext_ring
      simp only [neg_apply, sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        one_mul, L_i, f_j, g_j, df_j, dg_j, hγ0, zero_mul, add_zero, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    exact heq_sum ▸ hsum
  have hpi : HasFDerivAt (fun t i ↦ -∑ j : ι,
      MvPolynomial.eval (γ t) (pderiv i (h j)) * (lam_b j + t * Δlam j))
      (ContinuousLinearMap.pi L_i) (0 : ℝ) := hasFDerivAt_pi.mpr hcoord
  have heq_nv :
      (fun t ↦ WithLp.toLp 2 (-((TauCeti.jacobiMatrixAt h (γ t))ᵀ *ᵥ (lam_b + t • Δlam)))) =
      (EuclideanSpace.equiv σ ℝ).symm.toContinuousLinearMap ∘ fun t i ↦
        -∑ j : ι, MvPolynomial.eval (γ t) (pderiv i (h j)) * (lam_b j + t * Δlam j) := by
    funext t; ext i
    simp [Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, mul_comm]
  have htot := ((EuclideanSpace.equiv σ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp
    (0 : ℝ) hpi).hasDerivAt
  rw [← heq_nv] at htot
  have hder : (((EuclideanSpace.equiv σ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi L_i)) (1 : ℝ)) =
      WithLp.toLp 2 fun i : σ ↦ -∑ j : ι,
        ((∑ r : σ, MvPolynomial.eval x₀ (pderiv r (pderiv i (h j))) * Δx r) * lam_b j +
          MvPolynomial.eval x₀ (pderiv i (h j)) * Δlam j) := by
    ext i
    simp [L_i]
  exact hder ▸ htot

private lemma exists_shrunk_tubular_data {σ ι : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] (h : ι → MvPolynomial σ ℝ)
    (hne : {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h}.Nonempty)
    (hfull : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec) :
    ∃ (U : Set (EuclideanSpace ℝ σ)) (proj : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ)
      (δ : {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h} → ℝ),
      IsOpen U ∧ {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h} ⊆ U ∧
      Continuous δ ∧ (∀ x, 0 < δ x) ∧ ContDiffOn ℝ ∞ proj U ∧
      (∀ b ∈ U, (proj b).ofLp ∈ TauCeti.affineZeroLocus h ∧
        IsMinOn (dist · b) {x | x.ofLp ∈ TauCeti.affineZeroLocus h} (proj b) ∧
        (∀ y, y.ofLp ∈ TauCeti.affineZeroLocus h →
          IsMinOn (dist · b) {x | x.ofLp ∈ TauCeti.affineZeroLocus h} y → y = proj b) ∧
        (∀ w : EuclideanSpace ℝ σ, TauCeti.jacobiMatrixAt h (proj b).ofLp *ᵥ w.ofLp = 0 →
          ⟪b - proj b, w⟫_ℝ = 0) ∧
        ∃ hmem : (proj b).ofLp ∈ TauCeti.affineZeroLocus h, ‖b - proj b‖ < δ ⟨proj b, hmem⟩) ∧
      (∀ (x : {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h})
        (v : EuclideanSpace ℝ σ),
        (∀ w : EuclideanSpace ℝ σ, TauCeti.jacobiMatrixAt h x.1.ofLp *ᵥ w.ofLp = 0 →
          ⟪v, w⟫_ℝ = 0) →
        ‖v‖ < δ x → x.1 + v ∈ U ∧ proj (x.1 + v) = x.1) ∧
      (∀ b ∈ U, ∃! lam_b : ι → ℝ,
        Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp)) ∧
      (∀ b ∈ U, ∀ lam_b : ι → ℝ,
        Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp) →
        IsSimpleZero (lagrangianSys h b.ofLp) (Sum.elim (proj b).ofLp lam_b)) := by
  let V := EuclideanSpace ℝ σ
  let E := Fin (Fintype.card σ - Fintype.card ι) → ℝ
  let F := EuclideanSpace ℝ ι
  let M := TauCeti.affineZeroLocus h
  let emb : M → V := fun x ↦ WithLp.toLp 2 (x : σ → ℝ)
  have hcard : Fintype.card ι ≤ Fintype.card σ := card_le_of_full_row_rank hne hfull
  have hdim : Module.finrank ℝ F = Module.finrank ℝ V - Module.finrank ℝ E := by
    rw [finrank_euclideanSpace, finrank_euclideanSpace, Module.finrank_fin_fun]
    omega
  let := TauCeti.affineZeroLocusChartedSpace hfull
  have : IsManifold 𝓘(ℝ, E) ∞ M := TauCeti.isManifold_affineZeroLocus hfull ∞
  have : Nonempty M := let ⟨x₀, hx₀⟩ := hne; ⟨⟨x₀.ofLp, hx₀⟩⟩
  have hemb_eq : emb = (EuclideanSpace.equiv σ ℝ).symm ∘ (Subtype.val : M → σ → ℝ) := rfl
  have hf_inf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ emb := by
    rw [hemb_eq]
    exact (EuclideanSpace.equiv σ ℝ).symm.contDiff.contMDiff.comp
      (TauCeti.contMDiff_coe_affineZeroLocus hfull ∞)
  have hf_2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) 2 emb := hf_inf.of_le (by simp)
  have himm : ∀ x : M, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) emb x) := fun x ↦ by
    let e := (EuclideanSpace.equiv σ ℝ).symm
    have hval := TauCeti.contMDiff_coe_affineZeroLocus hfull 2 x
    intro u v huv
    rw [hemb_eq, mfderiv_comp x e.differentiableAt.mdifferentiableAt
      (hval.mdifferentiableAt two_ne_zero)] at huv
    simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
      ContinuousLinearEquiv.coe_coe, e.fderiv, NormedSpace.fromTangentSpace_apply,
      NormedSpace.fromTangentSpace_symm_apply] at huv
    exact TauCeti.injective_mfderiv_coe_affineZeroLocus hfull x (e.injective huv)
  have hind : Topology.IsInducing emb :=
    (EuclideanSpace.equiv σ ℝ).symm.toHomeomorph.isInducing.comp IsInducing.subtypeVal
  have hlocal :
      let := TauCeti.normalFiberBundle (hf_2.of_le (by simp)) himm hdim
      ∀ x : M, IsLocalDiffeomorphAt (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
        (fun p : Bundle.TotalSpace F (fun y ↦ TauCeti.normalSubspace 𝓘(ℝ, E) emb y) ↦
          emb p.proj + p.2)
        (Bundle.zeroSection F (fun y ↦ TauCeti.normalSubspace 𝓘(ℝ, E) emb y) x) := fun x ↦ by
    have : IsManifold 𝓘(ℝ, E) ((∞ : WithTop ℕ∞) + 1) M :=
      TauCeti.isManifold_affineZeroLocus hfull ((∞ : WithTop ℕ∞) + 1)
    have hf_top : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ((∞ : WithTop ℕ∞) + 1) emb := by simpa using hf_inf
    simpa using TauCeti.isLocalDiffeomorphAt_normalBundle_add_zeroSection
      hf_top himm hdim x (by simp)
  let := TauCeti.normalFiberBundle (hf_2.of_le (by simp)) himm hdim
  obtain ⟨r₀, hr₀, Φ, hΦsrc, -, hΦapply⟩ :=
    TauCeti.exists_partialDiffeomorph_normalBundle_add_subset
      hf_2 himm hind hdim hlocal isOpen_univ (Set.subset_univ _)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := hind.exists_continuous_radius_subordinate
    (fun i : M ↦ {y : M | r₀ i / 2 < r₀ y})
    (fun i ↦ isOpen_lt continuous_const r₀.contMDiff.continuous)
    (fun x ↦ ⟨x, half_lt_self (hr₀ x)⟩) (fun i ↦ r₀ i / 4) (fun i ↦ by linarith [hr₀ i])
  have hr₁_lt_r₀ : ∀ x : M, r₁ x < r₀ x := fun x ↦ by
    obtain ⟨i, hxi, hri, _⟩ := hr₁_sub x
    have hi : 0 < r₀ i := hr₀ i
    dsimp at hxi
    linarith
  have hr₁_ball_r₀ : ∀ x y : M, dist (emb x) (emb y) < 2 * r₁ x → r₁ x < r₀ y := fun x y hxy ↦ by
    obtain ⟨i, _, hri, hball⟩ := hr₁_sub x
    have hyi : r₀ i / 2 < r₀ y := hball y hxy
    have hi : 0 < r₀ i := hr₀ i
    linarith
  let S₁ : Set (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, E) emb x)) :=
    {p | ‖(p.2 : V)‖ < r₁ p.proj}
  have hS₁_open : IsOpen S₁ := by
    have he :=
      (TauCeti.isEmbedding_totalSpace_normalSubspace (I := 𝓘(ℝ, E)) (F := F) emb).continuous
    exact isOpen_lt (continuous_norm.comp he.snd) (r₁.continuous.comp he.fst)
  have hS₁_sub : S₁ ⊆ Φ.source := by
    intro p hp
    rw [hΦsrc]
    exact lt_trans hp (hr₁_lt_r₀ p.proj)
  obtain ⟨Ψ, hΨ_src, hΨ_tgt, hΨ_tgt_iff, hΨ_apply, hΨ_symm⟩ :
      ∃ Ψ : PartialDiffeomorph (𝓘(ℝ, E).prod 𝓘(ℝ, F)) 𝓘(ℝ, V)
        (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, E) emb x)) V ∞,
        Ψ.source = S₁ ∧
        Ψ.target = Φ '' S₁ ∧
        Ψ.target = Φ.target ∩ Φ.symm ⁻¹' S₁ ∧
        (∀ p, Ψ p = Φ p) ∧
        (∀ b, Ψ.symm b = Φ.symm b) := by
    let Ψ₀ := Φ.restrOpen S₁ hS₁_open
    refine ⟨Ψ₀, ?_, ?_, Φ.restrOpen_target hS₁_open, ?_, ?_⟩
    · rw [PartialDiffeomorph.restrOpen_source, Set.inter_eq_right.mpr hS₁_sub]
    · ext y
      rw [PartialDiffeomorph.restrOpen_target, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨hy, hys⟩
        refine ⟨Φ.symm y, hys, Φ.right_inv hy⟩
      · rintro ⟨p, hp, rfl⟩
        refine ⟨Φ.map_source (hS₁_sub hp), ?_⟩
        change Φ.toPartialEquiv.symm (Φ.toPartialEquiv p) ∈ S₁
        rwa [Φ.toPartialEquiv.left_inv (hS₁_sub hp)]
    · intro p
      rw [PartialDiffeomorph.coe_restrOpen]
    · intro b
      have h1 := congrFun (Φ.coe_restrOpen_symm hS₁_open) b
      simpa only [← PartialDiffeomorph.symm_toPartialEquiv] using h1
  let U : Set V := Ψ.target
  let proj : V → V := fun b ↦ emb (Ψ.symm b).proj
  let toM : {x : V | x.ofLp ∈ M} → M := fun x ↦ ⟨x.1.ofLp, x.2⟩
  let δ : {x : V | x.ofLp ∈ M} → ℝ := fun x ↦ r₁ (toM x)
  have htoM_cont : Continuous toM :=
    ((EuclideanSpace.equiv σ ℝ).continuous.comp continuous_subtype_val).subtype_mk _
  have hU_open : IsOpen U := Ψ.open_target
  have hvar_sub : {x : V | x.ofLp ∈ M} ⊆ U := fun x hx ↦ by
    dsimp only [U]
    rw [hΨ_tgt]
    refine ⟨Bundle.zeroSection F _ (toM ⟨x, hx⟩), ?_, ?_⟩
    · simp [S₁, Bundle.zeroSection, hr₁_pos]
    · rw [hΦapply]
      ext i
      simp [emb, toM, Bundle.zeroSection]
  have hproj_cd : ContDiffOn ℝ ∞ proj U := by
    have hΨsymm : ContMDiffOn 𝓘(ℝ, V) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞ Ψ.symm U := Ψ.symm.contMDiffOn
    have hcomp : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ proj U :=
      (hf_inf.comp (Bundle.contMDiff_proj _)).comp_contMDiffOn hΨsymm
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hrange_emb : ∀ (y : M) (w : V),
      (∀ u : V, TauCeti.jacobiMatrixAt h y.1 *ᵥ u.ofLp = 0 → ⟪w, u⟫_ℝ = 0) ↔
      w ∈ TauCeti.normalSubspace 𝓘(ℝ, E) emb y := fun y w ↦ by
    rw [TauCeti.mem_normalSubspace_iff]
    constructor
    · intro hw u
      let z : σ → ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val y) u
      have hz_ker : TauCeti.jacobiMatrixAt h y.1 *ᵥ z = 0 := by
        have hz_mem : z ∈ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val y).range := ⟨u, rfl⟩
        rw [TauCeti.range_mfderiv_coe_affineZeroLocus hfull y] at hz_mem
        exact LinearMap.mem_ker.mp hz_mem
      have hmf : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) emb y) u = WithLp.toLp 2 z := by
        let e := (EuclideanSpace.equiv σ ℝ).symm
        have hval := TauCeti.contMDiff_coe_affineZeroLocus hfull 2 y
        rw [hemb_eq, mfderiv_comp y e.differentiableAt.mdifferentiableAt
          (hval.mdifferentiableAt two_ne_zero)]
        simp only [mfderiv_eq_fderiv, e.fderiv]
        rfl
      rw [hmf]
      exact hw (WithLp.toLp 2 z) hz_ker
    · intro hw u hu
      have hu_ker : u.ofLp ∈ LinearMap.ker (TauCeti.jacobiMatrixAt h y.1).mulVecLin :=
        LinearMap.mem_ker.mpr hu
      rw [← TauCeti.range_mfderiv_coe_affineZeroLocus hfull y] at hu_ker
      obtain ⟨v, hv⟩ := hu_ker
      have hmf : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) emb y) v = u := by
        let e := (EuclideanSpace.equiv σ ℝ).symm
        have hval := TauCeti.contMDiff_coe_affineZeroLocus hfull 2 y
        rw [hemb_eq, mfderiv_comp y e.differentiableAt.mdifferentiableAt
          (hval.mdifferentiableAt two_ne_zero)]
        simp only [ContinuousLinearMap.comp_apply, mfderiv_eq_fderiv,
          ContinuousLinearEquiv.coe_coe, e.fderiv, NormedSpace.fromTangentSpace_symm_apply]
        have hv' : NormedSpace.fromTangentSpace y.1
            ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, σ → ℝ) Subtype.val y) v) = u.ofLp := by
          rw [NormedSpace.fromTangentSpace_apply]
          exact hv
        rw [hv']
        exact (EuclideanSpace.equiv σ ℝ).symm_apply_apply u
      rw [← hmf]
      exact hw v
  have hmin_props : ∀ b ∈ U,
      (proj b).ofLp ∈ M ∧
      IsMinOn (dist · b) {x : V | x.ofLp ∈ M} (proj b) ∧
      (∀ y : V, y.ofLp ∈ M → IsMinOn (dist · b) {x : V | x.ofLp ∈ M} y → y = proj b) ∧
      (∀ w : V, TauCeti.jacobiMatrixAt h (proj b).ofLp *ᵥ w.ofLp = 0 → ⟪b - proj b, w⟫_ℝ = 0) ∧
      ∃ hmem : (proj b).ofLp ∈ M, ‖b - proj b‖ < δ ⟨proj b, hmem⟩ := by
    intro b hbU
    have hbU' : b ∈ Φ.target ∩ Φ.symm ⁻¹' S₁ := hΨ_tgt_iff ▸ hbU
    have hbΦ : b ∈ Φ.target := hbU'.1
    obtain ⟨p₀, hp₀_def⟩ : ∃ p₀, p₀ = Φ.symm b := ⟨Φ.symm b, rfl⟩
    let x_M : M := p₀.proj
    have hp₀S₁ : p₀ ∈ S₁ := hp₀_def ▸ hbU'.2
    have hproj_eq : proj b = emb x_M := by
      dsimp only [proj, x_M]
      rw [hΨ_symm, ← hp₀_def]
    have hm : (proj b).ofLp ∈ M := by
      rw [hproj_eq]
      exact x_M.2
    have hp₀_src : p₀ ∈ Φ.source := hS₁_sub hp₀S₁
    have hΦp₀ : Φ p₀ = b := hp₀_def ▸ Φ.right_inv hbΦ
    have hb_eq : b = emb x_M + (p₀.2 : V) := by rw [← hΦp₀, hΦapply]
    have hdist_lt : dist (emb x_M) b < r₁ x_M := by
      have hsub : emb x_M - b = -(p₀.2 : V) := by rw [hb_eq]; abel
      rw [dist_eq_norm, hsub, norm_neg]
      exact hp₀S₁
    have hnorm_b : ∀ y : M, IsMinOn (fun z : M ↦ ‖emb z - b‖ ^ 2) Set.univ y → y = x_M := by
      intro y hy
      have hle_sq : ‖emb y - b‖ ^ 2 ≤ ‖emb x_M - b‖ ^ 2 := hy (Set.mem_univ x_M)
      have hle_dist : dist (emb y) b ≤ dist (emb x_M) b := by
        rw [dist_eq_norm, dist_eq_norm]
        nlinarith [norm_nonneg (emb y - b), norm_nonneg (emb x_M - b)]
      have hxy_dist : dist (emb x_M) (emb y) < 2 * r₁ x_M :=
        (dist_triangle_right (emb x_M) (emb y) b).trans_lt (by linarith)
      have hr₀_y : ‖b - emb y‖ < r₀ y := by
        rw [← dist_eq_norm, dist_comm]
        exact hle_dist.trans_lt (hdist_lt.trans (hr₁_ball_r₀ x_M y hxy_dist))
      have hny := normalSubspace_of_min h hfull b y hy
      let q : Bundle.TotalSpace F (fun z ↦ TauCeti.normalSubspace 𝓘(ℝ, E) emb z) :=
        ⟨y, ⟨b - emb y, hny⟩⟩
      have hq_src : q ∈ Φ.source := by rw [hΦsrc]; exact hr₀_y
      have hΦq : Φ q = b := by rw [hΦapply]; simp [q]
      have hqp : q = p₀ := Φ.injOn hq_src hp₀_src (hΦq.trans hΦp₀.symm)
      exact congrArg Bundle.TotalSpace.proj hqp
    have hproper := TauCeti.isProperMap_norm_sq_sub_toLp_affineZeroLocus h b
    let g : M → ℝ := fun z ↦ ‖emb z - b‖ ^ 2
    have hK_cpt : IsCompact (g ⁻¹' Set.Icc 0 (g x_M)) := hproper.isCompact_preimage isCompact_Icc
    have hx_in_K : x_M ∈ g ⁻¹' Set.Icc 0 (g x_M) := ⟨sq_nonneg _, le_rfl⟩
    obtain ⟨y_min, _, hy_min⟩ :=
      hK_cpt.exists_isMinOn ⟨x_M, hx_in_K⟩ hproper.continuous.continuousOn
    have hy_glob : IsMinOn g Set.univ y_min := fun z _ ↦ by
      by_cases hz : z ∈ g ⁻¹' Set.Icc 0 (g x_M)
      · exact hy_min hz
      · have hg0 : 0 ≤ g z := sq_nonneg _
        have hgt : g x_M < g z := lt_of_not_ge fun hle ↦ hz ⟨hg0, hle⟩
        exact (hy_min hx_in_K).trans hgt.le
    have hx_glob : IsMinOn g Set.univ x_M := hnorm_b y_min hy_glob ▸ hy_glob
    have hmin_dist : IsMinOn (dist · b) {x : V | x.ofLp ∈ M} (proj b) := by
      intro z hz
      change dist (proj b) b ≤ dist z b
      rw [hproj_eq]
      have hsq0 : g x_M ≤ g ⟨z.ofLp, hz⟩ := hx_glob (Set.mem_univ (⟨z.ofLp, hz⟩ : M))
      have hemb_z : emb ⟨z.ofLp, hz⟩ = z := (EuclideanSpace.equiv σ ℝ).symm_apply_apply z
      have hsq : ‖emb x_M - b‖ ^ 2 ≤ ‖z - b‖ ^ 2 := by
        simpa only [g, hemb_z] using hsq0
      rw [dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg (emb x_M - b), norm_nonneg (z - b)]
    have huniq_dist : ∀ y : V, y.ofLp ∈ M →
        IsMinOn (dist · b) {x : V | x.ofLp ∈ M} y → y = proj b := fun y hy hmin_y ↦ by
      have hyM : IsMinOn g Set.univ ⟨y.ofLp, hy⟩ := fun z _ ↦ by
        have hd : dist y b ≤ dist (emb z) b := hmin_y (show (emb z).ofLp ∈ M from z.2)
        have hemb_y : emb ⟨y.ofLp, hy⟩ = y := (EuclideanSpace.equiv σ ℝ).symm_apply_apply y
        change ‖emb ⟨y.ofLp, hy⟩ - b‖ ^ 2 ≤ ‖emb z - b‖ ^ 2
        rw [hemb_y, ← dist_eq_norm, ← dist_eq_norm]
        exact pow_le_pow_left₀ dist_nonneg hd 2
      have heqM := hnorm_b ⟨y.ofLp, hy⟩ hyM
      rw [hproj_eq]
      exact congrArg emb heqM
    refine ⟨hm, hmin_dist, huniq_dist, ?_, ?_⟩
    · intro w hw
      have hw' : TauCeti.jacobiMatrixAt h x_M.1 *ᵥ w.ofLp = 0 := by
        simpa only [hproj_eq] using hw
      rw [hproj_eq]
      have hnorm : b - emb x_M ∈ TauCeti.normalSubspace 𝓘(ℝ, E) emb x_M := by
        rw [hb_eq, add_sub_cancel_left]
        exact p₀.2.2
      exact (hrange_emb x_M (b - emb x_M)).mpr hnorm w hw'
    · refine ⟨hm, ?_⟩
      have htoM : toM ⟨proj b, hm⟩ = x_M := Subtype.ext (congrArg WithLp.ofLp hproj_eq)
      rw [show δ ⟨proj b, hm⟩ = r₁ x_M from congrArg r₁ htoM, hproj_eq,
        ← dist_eq_norm, dist_comm]
      exact hdist_lt
  have htube : ∀ (x : {x : V | x.ofLp ∈ M}) (v : V),
      (∀ w : V, TauCeti.jacobiMatrixAt h x.1.ofLp *ᵥ w.ofLp = 0 → ⟪v, w⟫_ℝ = 0) →
      ‖v‖ < δ x → x.1 + v ∈ U ∧ proj (x.1 + v) = x.1 := by
    intro x v hv hvδ
    have hv_norm : v ∈ TauCeti.normalSubspace 𝓘(ℝ, E) emb (toM x) :=
      (hrange_emb (toM x) v).mp hv
    let p : Bundle.TotalSpace F (fun z ↦ TauCeti.normalSubspace 𝓘(ℝ, E) emb z) :=
      ⟨toM x, ⟨v, hv_norm⟩⟩
    have hpS₁ : p ∈ S₁ := hvδ
    have hp_src : p ∈ Ψ.source := hΨ_src ▸ hpS₁
    have hΨp : Ψ p = x.1 + v := by
      rw [hΨ_apply, hΦapply]
    refine ⟨hΨp ▸ Ψ.map_source hp_src, ?_⟩
    rw [← hΨp]
    have hleft : Ψ.symm (Ψ p) = p := by
      simpa [PartialDiffeomorph.symm_toPartialEquiv] using Ψ.left_inv hp_src
    change emb (Ψ.symm (Ψ p)).proj = x.1
    rw [hleft]
  have hkkt : ∀ b ∈ U, ∃! lam_b : ι → ℝ,
      Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp) := by
    intro b hbU
    obtain ⟨hmem, hmin, _, _, _⟩ := hmin_props b hbU
    exact unique_lagrangian_kkt_of_min h hfull hmem hmin
  have hsimp : ∀ b ∈ U, ∀ lam_b : ι → ℝ,
      Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp) →
      IsSimpleZero (lagrangianSys h b.ofLp) (Sum.elim (proj b).ofLp lam_b) := by
    intro b hbU lam_b hlam_mem
    refine isSimpleZero_of_injective_mulVec hlam_mem ?_
    rw [← Matrix.coe_mulVecLin, LinearMap.ker_eq_bot.symm, Submodule.eq_bot_iff]
    intro Δ hΔ
    let Δx : σ → ℝ := fun i ↦ Δ (Sum.inl i)
    let Δlam : ι → ℝ := fun j ↦ Δ (Sum.inr j)
    have hΔ_eq : Δ = Sum.elim Δx Δlam := by ext (i | j) <;> rfl
    rw [hΔ_eq] at hΔ
    have hbU' : b ∈ Φ.target ∩ Φ.symm ⁻¹' S₁ := hΨ_tgt_iff ▸ hbU
    have hbΦ : b ∈ Φ.target := hbU'.1
    obtain ⟨p₀, hp₀_def⟩ : ∃ p₀, p₀ = Φ.symm b := ⟨Φ.symm b, rfl⟩
    let x_M : M := p₀.proj
    have hp₀S₁ : p₀ ∈ S₁ := hp₀_def ▸ hbU'.2
    have hΦp₀ : Φ p₀ = b := hp₀_def ▸ Φ.right_inv hbΦ
    have hb_eq : b = emb x_M + (p₀.2 : V) := by rw [← hΦp₀, hΦapply]
    have hx_M_eq : x_M.1 = (proj b).ofLp := by
      dsimp only [proj, x_M]
      rw [hΨ_symm, ← hp₀_def]
    have hker_Δx : TauCeti.jacobiMatrixAt h x_M.1 *ᵥ Δx = 0 := by
      ext j
      have hj := congrFun (LinearMap.mem_ker.mp hΔ) (Sum.inr j)
      rw [Matrix.mulVecLin_apply, jacobiMatrixAt_lagrangianSys_mulVec_inr] at hj
      simpa only [hx_M_eq, Pi.zero_apply] using hj
    obtain ⟨γ, hγ0, hγ_cd, hvalγ_deriv⟩ := chart_curve_hasDerivAt h hfull x_M hker_Δx
    let normalVec : ℝ → V := fun t ↦
      WithLp.toLp 2 (-((TauCeti.jacobiMatrixAt h (γ t : σ → ℝ))ᵀ *ᵥ (lam_b + t • Δlam)))
    have hnormal_mem : ∀ t : ℝ, normalVec t ∈ TauCeti.normalSubspace 𝓘(ℝ, E) emb (γ t) := by
      intro t
      refine (hrange_emb (γ t) (normalVec t)).mp fun w hw ↦ ?_
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [normalVec, star_trivial, dotProduct_neg, neg_eq_zero]
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hw, zero_dotProduct]
    have hnormal_0 : normalVec 0 = b - emb x_M := by
      ext i
      have h0 := (mem_affineZeroLocus_lagrangianSys_iff h b.ofLp (proj b).ofLp lam_b).mp hlam_mem
        |>.1 i
      have hb_sub : (b - emb x_M).ofLp i = b.ofLp i - (proj b).ofLp i := by
        rw [PiLp.sub_apply]
        change b.ofLp i - (emb x_M).ofLp i = b.ofLp i - (proj b).ofLp i
        rw [← hx_M_eq]
      have hnv0 : (normalVec 0).ofLp i =
          -∑ j : ι, MvPolynomial.eval (proj b).ofLp (pderiv i (h j)) * lam_b j := by
        simp only [normalVec, zero_smul, add_zero, hγ0, hx_M_eq]
        change -(((TauCeti.jacobiMatrixAt h (proj b).ofLp)ᵀ *ᵥ lam_b) i) = _
        simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct,
          TauCeti.jacobiMatrixAt_apply]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      change (normalVec 0).ofLp i = (b - emb x_M).ofLp i
      rw [hnv0, hb_sub]
      linarith
    have hnormal_deriv : HasDerivAt normalVec
        (WithLp.toLp 2 fun i : σ ↦ -∑ j : ι,
          ((∑ r : σ, MvPolynomial.eval x_M.1 (pderiv r (pderiv i (h j))) * Δx r) * lam_b j +
            MvPolynomial.eval x_M.1 (pderiv i (h j)) * Δlam j)) 0 :=
      normalVec_hasDerivAt h lam_b Δlam (congrArg Subtype.val hγ0) hvalγ_deriv
    have hemb_deriv : HasDerivAt (fun t ↦ emb (γ t)) (WithLp.toLp 2 Δx) 0 := by
      have heq : (fun t ↦ emb (γ t)) = (EuclideanSpace.equiv σ ℝ).symm ∘ fun t ↦ (γ t : σ → ℝ) :=
        rfl
      rw [heq]
      exact (EuclideanSpace.equiv σ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) hvalγ_deriv
    let c : ℝ → V := fun t ↦ emb (γ t) + normalVec t
    have hc0 : c 0 = b := by simp [c, hγ0, hnormal_0]
    have hc_deriv : HasDerivAt c 0 0 := by
      have hsum := hemb_deriv.add hnormal_deriv
      have hzero : WithLp.toLp 2 Δx + (WithLp.toLp 2 fun i : σ ↦ -∑ j : ι,
          ((∑ r : σ, MvPolynomial.eval x_M.1 (pderiv r (pderiv i (h j))) * Δx r) * lam_b j +
            MvPolynomial.eval x_M.1 (pderiv i (h j)) * Δlam j)) = 0 := by
        ext i
        have hi := congrFun (LinearMap.mem_ker.mp hΔ) (Sum.inl i)
        rw [Matrix.mulVecLin_apply, jacobiMatrixAt_lagrangianSys_mulVec_inl] at hi
        simpa [hx_M_eq, sub_eq_add_neg] using hi
      exact hzero ▸ hsum
    let σ_curve : ℝ → Bundle.TotalSpace F (fun y ↦ TauCeti.normalSubspace 𝓘(ℝ, E) emb y) :=
      fun t ↦ ⟨γ t, ⟨normalVec t, hnormal_mem t⟩⟩
    have hσ0 : σ_curve 0 = p₀ := by
      apply (TauCeti.isEmbedding_totalSpace_normalSubspace (I := 𝓘(ℝ, E)) (F := F) emb).injective
      refine Prod.ext hγ0 ?_
      change normalVec 0 = (p₀.2 : V)
      rw [hnormal_0, hb_eq]
      abel
    have hσ_cont : ContinuousAt σ_curve 0 := by
      rw [(TauCeti.isEmbedding_totalSpace_normalSubspace (I := 𝓘(ℝ, E)) (F := F)
        emb).isInducing.continuousAt_iff]
      exact hγ_cd.continuousAt.prodMk hnormal_deriv.continuousAt
    have hσ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), σ_curve t ∈ Ψ.source :=
      hσ_cont.preimage_mem_nhds (Ψ.open_source.mem_nhds (by rw [hσ0, hΨ_src]; exact hp₀S₁))
    have hprojc_ev : (fun t ↦ proj (c t)) =ᶠ[𝓝 (0 : ℝ)] fun t ↦ emb (γ t) := by
      filter_upwards [hσ_ev] with t ht
      have hΦσ : Ψ (σ_curve t) = c t := by
        rw [hΨ_apply, hΦapply]
      have hleft : Ψ.symm (Ψ (σ_curve t)) = σ_curve t := by
        simpa [PartialDiffeomorph.symm_toPartialEquiv] using Ψ.left_inv ht
      change emb (Ψ.symm (c t)).proj = emb (γ t)
      rw [← hΦσ, hleft]
    have hproj_diff : DifferentiableAt ℝ proj (c 0) := by
      rw [hc0]
      exact (hproj_cd.contDiffAt (hU_open.mem_nhds hbU)).differentiableAt (by simp)
    have hprojc_deriv : HasDerivAt (fun t ↦ proj (c t)) 0 0 := by
      have hcomp := (hproj_diff.hasFDerivAt.comp (0 : ℝ) hc_deriv.hasFDerivAt).hasDerivAt
      simpa [Function.comp_def] using hcomp
    have hprojc_deriv' : HasDerivAt (fun t ↦ emb (γ t)) 0 0 :=
      hprojc_deriv.congr_of_eventuallyEq hprojc_ev.symm
    have hΔx0 : Δx = 0 := by
      have heq := hemb_deriv.unique hprojc_deriv'
      ext i
      exact congrFun (congrArg WithLp.ofLp heq) i
    have hΔlam0 : Δlam = 0 := by
      have hker_inl : (TauCeti.jacobiMatrixAt h x_M.1)ᵀ *ᵥ Δlam = 0 := by
        ext i
        have hi := congrFun (LinearMap.mem_ker.mp hΔ) (Sum.inl i)
        rw [Matrix.mulVecLin_apply, jacobiMatrixAt_lagrangianSys_mulVec_inl] at hi
        simp only [hΔx0, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, zero_add,
          zero_sub, neg_eq_zero] at hi
        simpa [Matrix.mulVec, dotProduct, mul_comm, hx_M_eq] using hi
      obtain ⟨u, hu⟩ := hfull x_M.1 x_M.2 Δlam
      have hsq : ∑ j : ι, Δlam j ^ 2 = 0 := by
        calc ∑ j : ι, Δlam j ^ 2 = dotProduct Δlam Δlam := by simp [dotProduct, sq]
          _ = dotProduct Δlam (TauCeti.jacobiMatrixAt h x_M.1 *ᵥ u) := by rw [hu]
          _ = dotProduct ((TauCeti.jacobiMatrixAt h x_M.1)ᵀ *ᵥ Δlam) u := by
              rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
          _ = 0 := by rw [hker_inl, zero_dotProduct]
      ext j
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsq j
          (Finset.mem_univ j))
    rw [hΔ_eq, hΔx0, hΔlam0]
    ext (i | j) <;> rfl
  exact ⟨U, proj, δ, hU_open, hvar_sub, r₁.continuous.comp htoM_cont, fun x ↦ hr₁_pos (toM x),
    hproj_cd, hmin_props, htube, hkkt, hsimp⟩

end TubularHelpers

section RegularNeighborhoods

/-- **Tubular Neighborhood Theorem (Theorem 6.1)**: every `C^∞` embedded
boundaryless submanifold `M` of `EuclideanSpace ℝ (Fin m)` admits an open neighborhood `U` of
`Set.range emb` and a positive continuous normal radius `δ : M → ℝ` such that normal addition
`(x, v) ↦ emb x + v` restricts to a `C^∞` diffeomorphism from the open normal disc bundle
`V_δ = {p | ‖(p.2 : V)‖ < δ p.proj}` onto `U`, sending each `emb x` back to the zero section. -/
theorem thm_tubular {m : ℕ} {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (emb : M → EuclideanSpace ℝ (Fin m))
    (hemb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ emb) :
    let V := EuclideanSpace ℝ (Fin m)
    let F := EuclideanSpace ℝ (Fin (m - Module.finrank ℝ E))
    have hdim : Module.finrank ℝ F = Module.finrank ℝ V - Module.finrank ℝ E := by
      rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    let := TauCeti.normalFiberBundle (hemb.contMDiff.of_le (by simp))
      (fun x ↦ hemb.isImmersion.mfderiv_injective (by simp) x) hdim
    ∃ (U : TopologicalSpace.Opens V) (δ : M → ℝ)
      (V_δ : TopologicalSpace.Opens
        (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace I emb x)))
      (Φ : V_δ ≃ₘ^∞⟮I.prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ U),
      Set.range emb ⊆ (U : Set V) ∧ Continuous δ ∧ (∀ x, 0 < δ x) ∧
      (V_δ : Set (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace I emb x))) =
        {p | ‖(p.2 : V)‖ < δ p.proj} ∧
      (∀ p : V_δ, (Φ p : V) = emb p.1.proj + p.1.2) ∧
      (∀ (x : M) (hx : emb x ∈ (U : Set V)),
        (Φ.symm ⟨emb x, hx⟩ :
          Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace I emb x)) =
          Bundle.zeroSection F _ x) := by
  classical
  let V := EuclideanSpace ℝ (Fin m)
  let F := EuclideanSpace ℝ (Fin (m - Module.finrank ℝ E))
  have hdim : Module.finrank ℝ F = Module.finrank ℝ V - Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  have hcd : ContMDiff I 𝓘(ℝ, V) ∞ emb := hemb.contMDiff
  have himm : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) emb x) := fun x ↦
    hemb.isImmersion.mfderiv_injective (by simp) x
  let := TauCeti.normalFiberBundle (hcd.of_le (by simp)) himm hdim
  rcases isEmpty_or_nonempty M with hM | hM
  · have : IsEmpty (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace I emb x)) :=
      ⟨fun p ↦ hM.false p.proj⟩
    have : IsEmpty (⊥ : TopologicalSpace.Opens
        (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace I emb x))) := ⟨fun p ↦ p.2⟩
    have : IsEmpty (⊥ : TopologicalSpace.Opens V) := ⟨fun y ↦ y.2⟩
    refine ⟨⊥, isEmptyElim, ⊥,
      { Equiv.equivOfIsEmpty _ _ with
        contMDiff_toFun := fun p ↦ (IsEmpty.false p).elim
        contMDiff_invFun := fun y ↦ (IsEmpty.false y).elim },
      ?_, continuous_of_discreteTopology, fun x ↦ (hM.false x).elim,
      ?_, fun p ↦ (IsEmpty.false p).elim, fun x ↦ (hM.false x).elim⟩
    · exact fun _ ⟨x, _⟩ ↦ (hM.false x).elim
    · exact Set.ext fun p ↦ (hM.false p.proj).elim
  · have : Nonempty M := hM
    have htop : (∞ : WithTop ℕ∞) + 1 = ∞ := by simp
    have hlocal :
        ∀ x : M, IsLocalDiffeomorphAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, V) ∞
          (fun p : Bundle.TotalSpace F (fun y ↦ TauCeti.normalSubspace I emb y) ↦
            emb p.proj + p.2)
          (Bundle.zeroSection F (fun y ↦ TauCeti.normalSubspace I emb y) x) := fun x ↦ by
      have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M :=
        htop.symm ▸ (inferInstance : IsManifold I ∞ M)
      exact TauCeti.isLocalDiffeomorphAt_normalBundle_add_zeroSection
        (htop.symm ▸ hcd) himm hdim x (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    obtain ⟨r, hr, Ψ, hΨsrc, -, hΨapply⟩ :=
      TauCeti.exists_partialDiffeomorph_normalBundle_add_subset
        (hcd.of_le (by simp)) himm hemb.isEmbedding.isInducing hdim hlocal
        isOpen_univ (Set.subset_univ _)
    let V_δ : TopologicalSpace.Opens
        (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace I emb x)) :=
      ⟨Ψ.source, Ψ.open_source⟩
    let U : TopologicalSpace.Opens V := ⟨Ψ.target, Ψ.open_target⟩
    let Φ : V_δ ≃ₘ^∞⟮I.prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ U := Ψ.toDiffeomorphSourceTarget
    have hzero_mem : ∀ x : M,
        Bundle.zeroSection F (fun y ↦ TauCeti.normalSubspace I emb y) x ∈ Ψ.source := fun x ↦ by
      rw [hΨsrc]
      change ‖((0 : TauCeti.normalSubspace I emb x) : V)‖ < r x
      rw [ZeroMemClass.coe_zero, norm_zero]
      exact hr x
    refine ⟨U, r, V_δ, Φ, ?_, r.contMDiff.continuous, hr, hΨsrc,
      fun p ↦ (Ψ.toDiffeomorphSourceTarget_apply_coe p).trans (hΨapply p.1), ?_⟩
    · rintro _ ⟨x, rfl⟩
      have hmem := Ψ.map_source (hzero_mem x)
      rw [hΨapply] at hmem
      simpa [U, Bundle.zeroSection] using hmem
    · intro x hx
      let z : V_δ := ⟨Bundle.zeroSection F (fun y ↦ TauCeti.normalSubspace I emb y) x,
        hzero_mem x⟩
      have hΦz : Φ z = ⟨emb x, hx⟩ := Subtype.ext <| by
        rw [(Ψ.toDiffeomorphSourceTarget_apply_coe z).trans (hΨapply z.1)]
        exact add_zero (emb x)
      have hsymm : Φ.symm ⟨emb x, hx⟩ = z := by rw [← hΦz]; exact Φ.symm_apply_apply z
      exact congrArg Subtype.val hsymm

/-- Polynomial complete-intersection specialization of Theorem 6.1: every
nonempty smooth affine complete intersection `realVariety h` admits an open neighborhood `U`,
positive continuous normal radius `δ`, and `C^∞` nearest-point retraction `proj : U → V_ℝ(h)`. -/
theorem thm_tubular_realVariety {m k : ℕ} (h : Fin k → MvPolynomial (Fin m) ℝ)
    (hne : (realVariety h).Nonempty)
    (hfull : ∀ x ∈ realVariety h, IsFullRowRankAt h x) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (proj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (δ : realVariety h → ℝ),
      IsOpen U ∧ realVariety h ⊆ U ∧ Continuous δ ∧ (∀ x, 0 < δ x) ∧
      ContDiffOn ℝ ∞ proj U ∧ (∀ x ∈ realVariety h, proj x = x) ∧
      (∀ b ∈ U, proj b ∈ realVariety h ∧
        (∀ w : EuclideanSpace ℝ (Fin m),
          TauCeti.jacobiMatrixAt h (proj b).ofLp *ᵥ w.ofLp = 0 → ⟪b - proj b, w⟫_ℝ = 0) ∧
        ∃ hmem : proj b ∈ realVariety h, ‖b - proj b‖ < δ ⟨proj b, hmem⟩) ∧
      (∀ (x : realVariety h) (v : EuclideanSpace ℝ (Fin m)),
        (∀ w : EuclideanSpace ℝ (Fin m),
          TauCeti.jacobiMatrixAt h x.1.ofLp *ᵥ w.ofLp = 0 → ⟪v, w⟫_ℝ = 0) →
        ‖v‖ < δ x → x.1 + v ∈ U ∧ proj (x.1 + v) = x.1) := by
  have hfull' : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec := fun x hx ↦
    hfull (WithLp.toLp 2 x) hx
  obtain ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, hmin, htube, _, _⟩ :=
    exists_shrunk_tubular_data h hne hfull'
  refine ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, fun x hx ↦ ?_, fun b hbU ↦ ?_, htube⟩
  · have h0 := (htube ⟨x, hx⟩ 0 (fun _ _ ↦ inner_zero_left _) (by simpa using hδp ⟨x, hx⟩)).2
    simpa using h0
  · obtain ⟨hm, _, _, hn, hδb⟩ := hmin b hbU
    exact ⟨hm, hn, hδb⟩

private def prodEquivFin2 : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
     invFun := fun v ↦ (v 0, v 1)
     left_inv := fun ⟨_, _⟩ ↦ rfl
     right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
     map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ by ext i; fin_cases i <;> simp
     map_smul' := fun _ ⟨_, _⟩ ↦ by ext i; fin_cases i <;> simp } :
    (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).toContinuousLinearEquiv

private lemma contDiff_shear_fin2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    ContDiff ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![v 0, v 1 + s * f (v 0)]) := by
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.add
      (contDiff_const.mul (hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff))

private def graphShearChart {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  toFun v := WithLp.toLp 2 ![v 0, v 1 + (-1 : ℝ) * f (v 0)]
  invFun w := WithLp.toLp 2 ![w 0, w 1 + (1 : ℝ) * f (w 0)]
  source := Set.univ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := Set.mem_univ _
  left_inv' v _ := by ext i; fin_cases i <;> [rfl; (dsimp; ring)]
  right_inv' w _ := by ext i; fin_cases i <;> [rfl; (dsimp; ring)]
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (contDiff_shear_fin2 hf (-1)).continuous.continuousOn
  continuousOn_invFun := (contDiff_shear_fin2 hf 1).continuous.continuousOn

private lemma graphShearChart_mem_maximalAtlas {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    graphShearChart hf ∈
      IsManifold.maximalAtlas 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (EuclideanSpace ℝ (Fin 2)) :=
  OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contDiff_shear_fin2 hf (-1)).contMDiff.contMDiffOn
    (contDiff_shear_fin2 hf 1).contMDiff.contMDiffOn

private lemma isEmbedding_graph_fin2 {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    Topology.IsEmbedding (fun t : ℝ ↦ WithLp.toLp 2 ![t, f t]) := by
  have hleft : Function.LeftInverse (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 : ℝ))
      (fun t : ℝ ↦ WithLp.toLp 2 ![t, f t]) := fun _ ↦ rfl
  exact hleft.isEmbedding (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_id; exact hf.continuous]))

/-- Non-vacuity witness for `thm_tubular` on the non-algebraic embedded smooth curve
`{(t, exp t) | t ∈ ℝ} ⊆ ℝ²`. -/
theorem thm_tubular_expGraph_witness :
    let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, Real.exp t]
    ∃ hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ emb,
      Set.range emb = {x : EuclideanSpace ℝ (Fin 2) | x 1 = Real.exp (x 0)} ∧
      (let V := EuclideanSpace ℝ (Fin 2)
      let F := EuclideanSpace ℝ (Fin (2 - Module.finrank ℝ ℝ))
      have hdim : Module.finrank ℝ F = Module.finrank ℝ V - Module.finrank ℝ ℝ := by
        rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      let := TauCeti.normalFiberBundle (hemb.contMDiff.of_le (by simp))
        (fun x ↦ hemb.isImmersion.mfderiv_injective (by simp) x) hdim
      ∃ (U : TopologicalSpace.Opens V) (δ : ℝ → ℝ)
        (V_δ : TopologicalSpace.Opens
          (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, ℝ) emb x)))
        (Φ : V_δ ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ U),
        Set.range emb ⊆ (U : Set V) ∧ Continuous δ ∧ (∀ x, 0 < δ x) ∧
        (V_δ : Set (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, ℝ) emb x))) =
          {p | ‖(p.2 : V)‖ < δ p.proj} ∧
        (∀ p : V_δ, (Φ p : V) = emb p.1.proj + p.1.2) ∧
        (∀ (x : ℝ) (hx : emb x ∈ (U : Set V)),
          (Φ.symm ⟨emb x, hx⟩ :
            Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, ℝ) emb x)) =
            Bundle.zeroSection F _ x)) := by
  let emb : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, Real.exp t]
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ emb := by
    refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x ↦ ?_,
      isEmbedding_graph_fin2 Real.contDiff_exp⟩
    refine Manifold.IsImmersionAtOfComplement.mk_of_charts prodEquivFin2
      (OpenPartialHomeomorph.refl ℝ) (graphShearChart Real.contDiff_exp)
      (Set.mem_univ _) (Set.mem_univ _) (IsManifold.chart_mem_maximalAtlas x)
      (graphShearChart_mem_maximalAtlas Real.contDiff_exp) (Set.subset_univ _) fun u _ ↦ ?_
    ext i; fin_cases i <;> [rfl; (dsimp [emb, graphShearChart, prodEquivFin2]; ring)]
  have hrange : Set.range emb = {x : EuclideanSpace ℝ (Fin 2) | x 1 = Real.exp (x 0)} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq]
    exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ rfl, fun hx ↦ ⟨x 0, by ext i; fin_cases i <;> [rfl; exact hx.symm]⟩⟩
  exact ⟨hemb, hrange, thm_tubular emb hemb⟩

/-- Non-vacuity witness for `thm_tubular` on the non-closed embedded smooth submanifold
`(0, 1) × {0} ⊆ ℝ²`. -/
theorem thm_tubular_openInterval_witness :
    let I₀ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
    let emb : I₀ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t.1, 0]
    ∃ hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ emb,
      Set.range emb = {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 = 0} ∧
      ¬ IsClosed (Set.range emb) ∧
      (let V := EuclideanSpace ℝ (Fin 2)
      let F := EuclideanSpace ℝ (Fin (2 - Module.finrank ℝ ℝ))
      have hdim : Module.finrank ℝ F = Module.finrank ℝ V - Module.finrank ℝ ℝ := by
        rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
      let := TauCeti.normalFiberBundle (hemb.contMDiff.of_le (by simp))
        (fun x ↦ hemb.isImmersion.mfderiv_injective (by simp) x) hdim
      ∃ (U : TopologicalSpace.Opens V) (δ : I₀ → ℝ)
        (V_δ : TopologicalSpace.Opens
          (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, ℝ) emb x)))
        (Φ : V_δ ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod 𝓘(ℝ, F), 𝓘(ℝ, V)⟯ U),
        Set.range emb ⊆ (U : Set V) ∧ Continuous δ ∧ (∀ x, 0 < δ x) ∧
        (V_δ : Set (Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, ℝ) emb x))) =
          {p | ‖(p.2 : V)‖ < δ p.proj} ∧
        (∀ p : V_δ, (Φ p : V) = emb p.1.proj + p.1.2) ∧
        (∀ (x : I₀) (hx : emb x ∈ (U : Set V)),
          (Φ.symm ⟨emb x, hx⟩ :
            Bundle.TotalSpace F (fun x ↦ TauCeti.normalSubspace 𝓘(ℝ, ℝ) emb x)) =
            Bundle.zeroSection F _ x)) := by
  let I₀ : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
  let emb : I₀ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t.1, 0]
  have hemb : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ emb := by
    refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x ↦ ?_,
      (isEmbedding_graph_fin2 contDiff_const).comp Topology.IsEmbedding.subtypeVal⟩
    refine Manifold.IsImmersionAtOfComplement.mk_of_charts prodEquivFin2 (chartAt ℝ x)
      (graphShearChart (contDiff_const (c := (0 : ℝ))))
      (mem_chart_source ℝ x) (Set.mem_univ _) (IsManifold.chart_mem_maximalAtlas x)
      (graphShearChart_mem_maximalAtlas contDiff_const) (Set.subset_univ _) fun u hu ↦ ?_
    have hut : u ∈ (chartAt ℝ x).target := by simpa [OpenPartialHomeomorph.extend_target] using hu
    have hsub : ((chartAt ℝ x).symm u).1 = u := by
      simpa [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq] using (chartAt ℝ x).right_inv hut
    change graphShearChart (contDiff_const (c := (0 : ℝ)))
      (WithLp.toLp 2 ![((chartAt ℝ x).symm u).1, 0]) = prodEquivFin2 (u, 0)
    rw [hsub]; ext i; fin_cases i <;> simp [graphShearChart, prodEquivFin2]
  have hrange : Set.range emb =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 = 0} := by
    ext x; simp only [Set.mem_range, Set.mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨ht, rfl⟩,
      fun ⟨h0, h1⟩ ↦ ⟨x 0, h0, by ext i; fin_cases i <;> [rfl; exact h1.symm]⟩⟩
  have hnotclosed : ¬ IsClosed (Set.range emb) := by
    intro hcl
    have h0_not : (0 : EuclideanSpace ℝ (Fin 2)) ∉ Set.range emb := by
      rw [hrange]; exact fun ⟨h0, _⟩ ↦ lt_irrefl (0 : ℝ) h0.1
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl 0 h0_not
    let t : ℝ := min (1 / 2) (ε / 2)
    have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
    have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hnorm : ‖emb ⟨t, ht_pos, ht_lt⟩‖ = t := (sq_eq_sq₀ (norm_nonneg _) ht_pos.le).mp <| by
      rw [EuclideanSpace.norm_sq_eq]; simp [emb, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    refine hball ?_ (Set.mem_range_self ⟨t, ht_pos, ht_lt⟩)
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact (min_le_right _ _).trans_lt (half_lt_self hε)
  exact ⟨hemb, hrange, hnotclosed, thm_tubular emb hemb⟩

/-- General `Fintype`-indexed version of Lemma 6.2 for arbitrary finite
variable and equation index types `σ` and `ι`, exposing the continuous normal radius `δ` and
normal-bundle diffeomorphism property. -/
theorem lem_regular2_affineZeroLocus {σ ι : Type*} [Fintype σ] [Fintype ι]
    [DecidableEq σ] [DecidableEq ι] (h : ι → MvPolynomial σ ℝ)
    (hne : ({x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h}).Nonempty)
    (hfull : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec) :
    ∃ (U : Set (EuclideanSpace ℝ σ)) (proj : EuclideanSpace ℝ σ → EuclideanSpace ℝ σ)
      (δ : {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h} → ℝ),
      IsOpen U ∧ {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h} ⊆ U ∧
      Continuous δ ∧ (∀ x, 0 < δ x) ∧ ContDiffOn ℝ ∞ proj U ∧
      (∀ x : {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h},
        proj x.1 = x.1) ∧
      (∀ (x : {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h})
        (v : EuclideanSpace ℝ σ),
        (∀ w : EuclideanSpace ℝ σ, TauCeti.jacobiMatrixAt h x.1.ofLp *ᵥ w.ofLp = 0 →
          ⟪v, w⟫_ℝ = 0) →
        ‖v‖ < δ x → x.1 + v ∈ U ∧ proj (x.1 + v) = x.1) ∧
      ∀ b ∈ U,
        (proj b).ofLp ∈ TauCeti.affineZeroLocus h ∧
        IsMinOn (dist · b)
          {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h} (proj b) ∧
        (∀ y : EuclideanSpace ℝ σ, y.ofLp ∈ TauCeti.affineZeroLocus h →
          IsMinOn (dist · b) {x : EuclideanSpace ℝ σ | x.ofLp ∈ TauCeti.affineZeroLocus h} y →
          y = proj b) ∧
        (∀ w : EuclideanSpace ℝ σ, TauCeti.jacobiMatrixAt h (proj b).ofLp *ᵥ w.ofLp = 0 →
          ⟪b - proj b, w⟫_ℝ = 0) ∧
        (∃ hmem : (proj b).ofLp ∈ TauCeti.affineZeroLocus h, ‖b - proj b‖ < δ ⟨proj b, hmem⟩) ∧
        (∃! lam_b : ι → ℝ,
          Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp)) ∧
        (∀ lam_b : ι → ℝ,
          Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp) →
          IsSimpleZero (lagrangianSys h b.ofLp) (Sum.elim (proj b).ofLp lam_b)) := by
  obtain ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, hmin, htube, hkkt, hsimp⟩ :=
    exists_shrunk_tubular_data h hne hfull
  refine ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, fun x ↦ ?_, htube, fun b hbU ↦ ?_⟩
  · have h0 := (htube x 0 (fun _ _ ↦ inner_zero_left _) (by simpa using hδp x)).2
    simpa using h0
  · obtain ⟨hm, hmd, hund, hnorm, hrad⟩ := hmin b hbU
    exact ⟨hm, hmd, hund, hnorm, hrad, hkkt b hbU, hsimp b hbU⟩

/-- **Lemma 6.2**: on a shrunk tubular neighborhood `U` of
`realVariety h` (with continuous positive normal radius `δ`), every `b ∈ U` has a unique
minimum-distance normal projection `proj b ∈ realVariety h` (`dist · b` and `distSq b`) with
`‖b - proj b‖ < δ ⟨proj b, _⟩`, and `proj b` lifts to a unique isolated simple zero
`(proj b, lam_b)` of `lagrangianSys h b.ofLp` over both `ℝ` and `ℂ`. -/
theorem lem_regular2 {m k : ℕ} (h : Fin k → MvPolynomial (Fin m) ℝ)
    (hne : (realVariety h).Nonempty)
    (hfull : ∀ x ∈ realVariety h, IsFullRowRankAt h x) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin m)))
      (proj : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
      (δ : realVariety h → ℝ),
      IsOpen U ∧ realVariety h ⊆ U ∧ Continuous δ ∧ (∀ x, 0 < δ x) ∧
      ContDiffOn ℝ ∞ proj U ∧ (∀ x ∈ realVariety h, proj x = x) ∧
      (∀ (x : realVariety h) (v : EuclideanSpace ℝ (Fin m)),
        (∀ w : EuclideanSpace ℝ (Fin m),
          TauCeti.jacobiMatrixAt h x.1.ofLp *ᵥ w.ofLp = 0 → ⟪v, w⟫_ℝ = 0) →
        ‖v‖ < δ x → x.1 + v ∈ U ∧ proj (x.1 + v) = x.1) ∧
      ∀ b ∈ U,
        proj b ∈ realVariety h ∧
        IsMinOn (dist · b) (realVariety h) (proj b) ∧
        IsMinOn (distSq b) (realVariety h) (proj b) ∧
        (∀ y ∈ realVariety h, IsMinOn (dist · b) (realVariety h) y → y = proj b) ∧
        (∀ y ∈ realVariety h, IsMinOn (distSq b) (realVariety h) y → y = proj b) ∧
        (∀ w : EuclideanSpace ℝ (Fin m),
          TauCeti.jacobiMatrixAt h (proj b).ofLp *ᵥ w.ofLp = 0 → ⟪b - proj b, w⟫_ℝ = 0) ∧
        (∃ hmem : proj b ∈ realVariety h, ‖b - proj b‖ < δ ⟨proj b, hmem⟩) ∧
        (∃! lam_b : Fin k → ℝ,
          Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp)) ∧
        (∀ lam_b : Fin k → ℝ,
          Sum.elim (proj b).ofLp lam_b ∈ TauCeti.affineZeroLocus (lagrangianSys h b.ofLp) →
          IsSimpleZero (lagrangianSys h b.ofLp) (Sum.elim (proj b).ofLp lam_b)) := by
  have hfull' : ∀ x ∈ TauCeti.affineZeroLocus h,
      Function.Surjective (TauCeti.jacobiMatrixAt h x).mulVec := fun x hx ↦
    hfull (WithLp.toLp 2 x) hx
  obtain ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, hfix, htube, hprops⟩ :=
    lem_regular2_affineZeroLocus h hne hfull'
  refine ⟨U, proj, δ, hUo, hsub, hδc, hδp, hprojcd, fun x hx ↦ hfix ⟨x, hx⟩, htube,
    fun b hbU ↦ ?_⟩
  obtain ⟨hm, hmd, hund, hnorm, hrad, hkkt, hsimp⟩ := hprops b hbU
  have hsq_of_dist : ∀ x : EuclideanSpace ℝ (Fin m),
      IsMinOn (dist · b) (realVariety h) x → IsMinOn (distSq b) (realVariety h) x :=
    fun x hx y hy ↦ by
      change ‖x - b‖ ^ 2 ≤ ‖y - b‖ ^ 2
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hx hy) 2
  have hdist_of_sq : ∀ x : EuclideanSpace ℝ (Fin m),
      IsMinOn (distSq b) (realVariety h) x → IsMinOn (dist · b) (realVariety h) x :=
    fun x hx y hy ↦ by
      have hle := hx hy
      change ‖x - b‖ ^ 2 ≤ ‖y - b‖ ^ 2 at hle
      change dist x b ≤ dist y b
      rw [dist_eq_norm, dist_eq_norm]
      nlinarith [norm_nonneg (x - b), norm_nonneg (y - b)]
  exact ⟨hm, hmd, hsq_of_dist (proj b) hmd, hund,
    fun y hy hsq ↦ hund y hy (hdist_of_sq y hsq), hnorm, hrad, hkkt, hsimp⟩

end RegularNeighborhoods

end Papers.arxiv_2101_12453
