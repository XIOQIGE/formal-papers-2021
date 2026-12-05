module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin-long Luo, Jia-hui Lv, Hang Xiao,
   "Explicit continuation methods with L-BFGS updating formulas for linearly constrained
   optimization problems", arXiv:2101.07055, https://arxiv.org/abs/2101.07055. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_07055.Defs
public import PaperLib.NumericalAnalysis.LinearAlgebra.SubspacePreconditioning
public import PaperLib.Optimization.NonlinearProgramming.LagrangeNewton.KKTEnvelope
public import PaperLib.Optimization.NonlinearProgramming.DebreuQuadForm

import PaperLib.Optimization.NonlinearProgramming.NullSpaceProjection
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Linearly Constrained KKT Optimality, Null-Space Projector, and DAE Reduction

Formalizes the linearly equality-constrained problem geometry, Lagrangian gradient, first-order
Karush–Kuhn–Tucker (KKT) necessary and convex sufficient conditions, full-row-rank equivalences,
orthogonal null-space projection matrix `projMatrix A` (algebra, rank, `{0, 1}`-spectrum, and
spectral `2`-norm `1` for `m < n` and `0` for `m = n`), differential-algebraic equation (DAE)
reduction, and Moore–Penrose pseudoinverse analysis of `(P B)⁺` from Sections 1 and 2.1 of
Xin-long Luo, Jia-hui Lv, and Hang Xiao, *"Explicit continuation methods with L-BFGS updating
formulas for linearly constrained optimization problems"* (`arXiv:2101.07055v1`).

## Formalization notes

In `arXiv:2101.07055v1`, Section 2.1, equation `(13)` (`\eqref{GINVBP}`, `ptctrlbfgs.tex`), the
reverse-order pseudoinverse law `(P B)⁺ = B⁺ P⁺ = B⁻¹ P` is stated for any nonsingular matrix
`B ∈ ℝ^{n × n}` and projection matrix `P = I - Aᵀ (A Aᵀ)⁻¹ A`. While `B⁻¹ P` is always a
Penrose `{1,2,3}`-inverse (`isReflexiveInverse_projMatrix_mul_inv_mul`,
`isLeastSquaresInverse_projMatrix_mul_inv_mul`), the fourth Penrose condition holds iff
`B⁻¹ P B` is symmetric (`pinv_projMatrix_mul_eq_inv_mul_iff`), equivalently `B P = P B` for
positive-definite `B` (`pinv_projMatrix_mul_eq_inv_mul_iff_comm_of_posDef`), refuted in general
by `pinv_projMatrix_mul_ne_inv_mul_projMatrix_counterexample`. Also, `‖P‖ = 1` in equation `(10)`
(`\eqref{MATNP}`) requires `Fintype.card m < Fintype.card n` (`l2_opNorm_projMatrix_eq_one`),
whereas `‖P‖ = 0` when `Fintype.card m = Fintype.card n` (`l2_opNorm_projMatrix_eq_zero_of_card_eq`)
and `‖P‖ ≤ 1` in general (`l2_opNorm_projMatrix_le_one`).
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_07055

open Optimization

/-! ### Internal Euclidean Linear-Algebra Helpers -/

section PrivateHelpers

private lemma toEuclideanLin_mul_apply {p q r : Type*} [Fintype q] [DecidableEq q]
    [Fintype r] [DecidableEq r] (M : Matrix p q ℝ) (N : Matrix q r ℝ) (v : EuclideanSpace ℝ r) :
    (M * N).toEuclideanLin v = M.toEuclideanLin (N.toEuclideanLin v) :=
  WithLp.ofLp_injective 2 (Matrix.mulVec_mulVec v.ofLp M N).symm

private lemma toEuclideanLin_one_apply {p : Type*} [Fintype p] [DecidableEq p]
    (v : EuclideanSpace ℝ p) : (1 : Matrix p p ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

private lemma inner_toEuclideanLin_transpose_left {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (M : Matrix p q ℝ)
    (u : EuclideanSpace ℝ p) (v : EuclideanSpace ℝ q) :
    ⟪Mᵀ.toEuclideanLin u, v⟫_ℝ = ⟪u, M.toEuclideanLin v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, star_trivial]
  change v.ofLp ⬝ᵥ (Mᵀ *ᵥ u.ofLp) = (M *ᵥ v.ofLp) ⬝ᵥ u.ofLp
  rw [dotProduct_comm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

private lemma norm_sq_eq_dotProduct_ofLp {p : Type*} [Fintype p] (u : EuclideanSpace ℝ p) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]

end PrivateHelpers

/-! ### Section 1 & Section 2.1: Feasible Set and Lagrangian Bridges -/

section LinearFeasibleSetBasic
variable {m n : Type*} [Fintype n] [DecidableEq n]

/-- The affine feasible set `linearFeasibleSet A b` is convex over `ℝ`. -/
theorem convex_linearFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    Convex ℝ (linearFeasibleSet A b) := by
  intro x hx y hy u v _ _ huv
  rw [mem_linearFeasibleSet_iff] at hx hy ⊢
  rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, huv, one_smul]

end LinearFeasibleSetBasic

section LinearFeasibleSetClosed
open PaperLib
variable {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]

/-- The affine feasible set `linearFeasibleSet A b` is topologically closed. -/
theorem isClosed_linearFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    IsClosed (linearFeasibleSet A b) := by
  have := Fintype.ofFinite m
  have heq : linearFeasibleSet A b =
      Optimization.eqFeasibleSet A.toEuclideanLin.toContinuousLinearMap b := by
    ext x; simp [Optimization.mem_eqFeasibleSet_iff]
  rw [heq]
  exact Optimization.isClosed_eqFeasibleSet A.toEuclideanLin.toContinuousLinearMap b

end LinearFeasibleSetClosed

section LinearFeasibleSetNormed
open PaperLib
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Identification of `linearFeasibleSet` with `Optimization.eqFeasibleSet`. -/
theorem linearFeasibleSet_eq_eqFeasibleSet (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) :
    linearFeasibleSet A b =
      Optimization.eqFeasibleSet A.toEuclideanLin.toContinuousLinearMap b := by
  ext x; simp [Optimization.mem_eqFeasibleSet_iff]

/-- At any feasible point `x ∈ linearFeasibleSet A b`, `linearLagrangianFn` equals `f x`. -/
theorem linearLagrangianFn_of_mem_linearFeasibleSet {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hx : x ∈ linearFeasibleSet A b) (lam : EuclideanSpace ℝ m) :
    linearLagrangianFn f A b x lam = f x := by
  rw [linearLagrangianFn_def, mem_linearFeasibleSet_iff.mp hx, sub_self, inner_zero_right, add_zero]

section
open PaperLib

/-- Bridge relating `linearLagrangianFn` to `Optimization.eqLagrangian` via `-lam`. -/
theorem linearLagrangianFn_eq_eqLagrangian (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) (lam : EuclideanSpace ℝ m) :
    linearLagrangianFn f A b x lam =
      Optimization.eqLagrangian f A.toEuclideanLin.toContinuousLinearMap b x (-lam) := by
  rw [linearLagrangianFn_def, Optimization.eqLagrangian_def, inner_neg_left, sub_neg_eq_add]; rfl

end

end LinearFeasibleSetNormed

/-! ### Full-Row-Rank Equivalences -/

section FullRowRankNoDecidable
variable {m n : Type*} [Fintype m] [Fintype n]

/-- Full-row-rank equivalence: `A.rank = Fintype.card m` iff `Aᵀ.mulVec` is injective. -/
theorem rank_eq_card_iff_injective_transpose_mulVec (A : Matrix m n ℝ) :
    A.rank = Fintype.card m ↔ Function.Injective Aᵀ.mulVec := by
  classical
  have hvec : A.vecMul = Aᵀ.mulVec := funext fun v ↦ (Matrix.mulVec_transpose A v).symm
  have h1 := Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A
  have h2 := Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective A
  rw [← h1, h2, hvec]

/-- Full-row-rank equivalence: `A.rank = Fintype.card m` iff `(A * Aᵀ).PosDef`. -/
theorem rank_eq_card_iff_posDef_mul_transpose (A : Matrix m n ℝ) :
    A.rank = Fintype.card m ↔ (A * Aᵀ).PosDef := by
  classical
  rw [rank_eq_card_iff_injective_transpose_mulVec]
  refine ⟨Optimization.posDef_mul_transpose_of_injective, fun hpd ↦ ?_⟩
  have hu : IsUnit (A * Aᴴ) := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hpd.isUnit
  have hvec : A.vecMul = Aᵀ.mulVec := funext fun v ↦ (Matrix.mulVec_transpose A v).symm
  rwa [← hvec, ← Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective]

end FullRowRankNoDecidable

section FullRowRankRowDecidable
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]

/-- Full-row-rank equivalence: `A.rank = Fintype.card m` iff `IsUnit (A * Aᵀ)`. -/
theorem rank_eq_card_iff_isUnit_mul_transpose (A : Matrix m n ℝ) :
    A.rank = Fintype.card m ↔ IsUnit (A * Aᵀ) := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card A).symm

/-- Gram positivity equivalence: `IsUnit (A * Aᵀ)` iff `(A * Aᵀ).PosDef`. -/
private lemma isUnit_mul_transpose_iff_posDef (A : Matrix m n ℝ) :
    IsUnit (A * Aᵀ) ↔ (A * Aᵀ).PosDef := by
  rw [← rank_eq_card_iff_isUnit_mul_transpose, rank_eq_card_iff_posDef_mul_transpose]

end FullRowRankRowDecidable

/-! ### Section 2.1: KKT Optimality, Projection Matrix, DAE Reduction, and Pseudoinverses -/

section LinearKKTAndMultipliers
variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Primal gradient `HasGradientAt` of `z ↦ linearLagrangianFn f A b z lam` at `x`. -/
theorem hasGradientAt_linearLagrangianFn {f : EuclideanSpace ℝ n → ℝ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {x : EuclideanSpace ℝ n} (lam : EuclideanSpace ℝ m)
    (hf : DifferentiableAt ℝ f x) :
    HasGradientAt (fun z ↦ linearLagrangianFn f A b z lam)
      (gradient f x + Aᵀ.toEuclideanLin lam) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf' : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (gradient f x)) x :=
    hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := A.toEuclideanLin.toContinuousLinearMap
  have hlin : HasFDerivAt (fun z ↦ ⟪lam, A.toEuclideanLin z - b⟫_ℝ) ((innerSL ℝ lam).comp L) x :=
    (innerSL ℝ lam).hasFDerivAt.comp x (L.hasFDerivAt.sub_const b)
  have hadj : (innerSL ℝ lam).comp L =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (Aᵀ.toEuclideanLin lam) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      InnerProductSpace.toDual_apply_apply, L, LinearMap.coe_toContinuousLinearMap']
    exact (inner_toEuclideanLin_transpose_left A lam v).symm
  rw [map_add, ← hadj]; exact hf'.add hlin

/-- Primal gradient formula for `linearLagrangianFn` when `DifferentiableAt ℝ f x`. -/
theorem gradient_linearLagrangianFn {f : EuclideanSpace ℝ n → ℝ} (A : Matrix m n ℝ)
    (b : EuclideanSpace ℝ m) {x : EuclideanSpace ℝ n} (lam : EuclideanSpace ℝ m)
    (hf : DifferentiableAt ℝ f x) :
    gradient (fun z ↦ linearLagrangianFn f A b z lam) x =
      gradient f x + Aᵀ.toEuclideanLin lam :=
  (hasGradientAt_linearLagrangianFn A b lam hf).gradient

section
open PaperLib

/-- Equivalence between `IsLinearKKT` and `Optimization.IsEqKKTPoint` via `-lam`. -/
theorem isLinearKKT_iff_isEqKKTPoint {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {lam : EuclideanSpace ℝ m} :
    IsLinearKKT f A b x lam ↔
      Optimization.IsEqKKTPoint (gradient f) A.toEuclideanLin.toContinuousLinearMap b x (-lam) := by
  rw [isLinearKKT_iff, Optimization.isEqKKTPoint_iff]
  refine and_congr_left fun _ ↦ ⟨fun h v ↦ ?_, fun h ↦ ?_⟩
  · have hv : ⟪gradient f x + Aᵀ.toEuclideanLin lam, v⟫_ℝ = 0 := by rw [h, inner_zero_left]
    rw [inner_add_left, inner_toEuclideanLin_transpose_left] at hv
    simp only [LinearMap.coe_toContinuousLinearMap', inner_neg_left, sub_neg_eq_add]; exact hv
  · refine ext_inner_right ℝ fun v ↦ ?_
    have hv := h v
    simp only [LinearMap.coe_toContinuousLinearMap', inner_neg_left, sub_neg_eq_add] at hv
    rw [inner_add_left, inner_toEuclideanLin_transpose_left, inner_zero_left]; exact hv

end

/-- **First-order KKT necessity (unconditional rank)**: if `x ∈ linearFeasibleSet A b` is a local
minimizer of `f` on `linearFeasibleSet A b` and `DifferentiableAt ℝ f x`, then `∃ lam`,
`IsLinearKKT f A b x lam`. -/
theorem exists_isLinearKKT_of_isLocalMinOn {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hx : x ∈ linearFeasibleSet A b) (hmin : IsLocalMinOn f (linearFeasibleSet A b) x)
    (hf : DifferentiableAt ℝ f x) :
    ∃ lam : EuclideanSpace ℝ m, IsLinearKKT f A b x lam := by
  have horth : gradient f x ∈ (LinearMap.ker A.toEuclideanLin)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro d hd; rw [LinearMap.mem_ker] at hd
    let γ : ℝ → EuclideanSpace ℝ n := fun t ↦ x + t • d
    have hγ_cont : ContinuousAt γ 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hγ0 : γ 0 = x := by simp [γ]
    have hγ_feas : ∀ t : ℝ, γ t ∈ linearFeasibleSet A b := fun t ↦ by
      rw [mem_linearFeasibleSet_iff, map_add, map_smul, mem_linearFeasibleSet_iff.mp hx, hd,
        smul_zero, add_zero]
    have hloc : IsLocalMin (f ∘ γ) 0 := by
      have hnhds : Tendsto γ (𝓝 0) (𝓝[linearFeasibleSet A b] x) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
          (hγ0 ▸ hγ_cont.tendsto) (Eventually.of_forall hγ_feas)
      simpa only [IsLocalMin, IsMinFilter, Function.comp_apply, hγ0] using hnhds.eventually hmin
    have hγ_deriv : HasDerivAt γ d 0 := by
      have hid := ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x; rwa [one_smul] at hid
    have hf_fderiv : HasFDerivAt f
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n) (gradient f x)) (γ 0) :=
      hγ0.symm ▸ hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt
    have hcomp : HasDerivAt (f ∘ γ) ⟪gradient f x, d⟫_ℝ 0 := by
      simpa only [InnerProductSpace.toDual_apply_apply] using hf_fderiv.comp_hasDerivAt 0 hγ_deriv
    rw [real_inner_comm]; exact hloc.hasDerivAt_eq_zero hcomp
  have hproj0 : A.nullSpaceProj.toEuclideanLin (gradient f x) = 0 := by
    rw [Matrix.toEuclideanLin_nullSpaceProj_eq_starProjection_ker]
    exact (Submodule.starProjection_apply_eq_zero_iff (LinearMap.ker A.toEuclideanLin)).mpr horth
  have hsplit : gradient f x = (A.pinv * A).toEuclideanLin (gradient f x) := by
    have h1 : gradient f x = (A.pinv * A + A.nullSpaceProj).toEuclideanLin (gradient f x) := by
      rw [Matrix.pinv_mul_add_nullSpaceProj, toEuclideanLin_one_apply]
    conv_lhs => rw [h1]
    rw [map_add, LinearMap.add_apply, hproj0, add_zero]
  have hsymm : A.pinv * A = Aᵀ * A.pinvᵀ := by
    have hH : (A.pinv * A).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_pinv_mul A)
    simpa only [Matrix.transpose_mul] using hH.eq.symm
  have hgrad : gradient f x = Aᵀ.toEuclideanLin (A.pinvᵀ.toEuclideanLin (gradient f x)) := by
    rw [← toEuclideanLin_mul_apply, ← hsymm, ← hsplit]
  refine ⟨-(A.pinvᵀ.toEuclideanLin (gradient f x)), ?_, mem_linearFeasibleSet_iff.mp hx⟩
  rw [map_neg, ← hgrad, add_neg_cancel]

/-- **First-order KKT sufficiency for convex problems**: if `f` is convex on `Set.univ` and
differentiable at `x`, then `IsLinearKKT f A b x lam` implies `IsMinOn f (linearFeasibleSet A b) x`.
-/
theorem isMinOn_of_isLinearKKT {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n} {lam : EuclideanSpace ℝ m}
    (hf : ConvexOn ℝ univ f) (hdiff : DifferentiableAt ℝ f x)
    (hkkt : IsLinearKKT f A b x lam) :
    IsMinOn f (linearFeasibleSet A b) x := by
  intro y hy
  have hf_fderiv : HasFDerivAt f (innerSL ℝ (gradient f x)) x := by
    convert hasGradientAt_iff_hasFDerivAt.mp hdiff.hasGradientAt using 1
    ext v; simp
  have htan := hf.add_inner_le_of_hasFDerivAt hf_fderiv y
  have hgrad : gradient f x = -Aᵀ.toEuclideanLin lam := eq_neg_of_add_eq_zero_left hkkt.1
  have hinner : ⟪gradient f x, y - x⟫_ℝ = 0 := by
    rw [hgrad, inner_neg_left, inner_toEuclideanLin_transpose_left, map_sub,
      mem_linearFeasibleSet_iff.mp hy, hkkt.2, sub_self, inner_zero_right, neg_zero]
  change f x ≤ f y; linarith

/-- Elimination identity `gradient f x + Aᵀ (kktMultiplier f A x) = (projMatrix A) (gradient f x)`.
-/
theorem grad_add_transpose_kktMultiplier (f : EuclideanSpace ℝ n → ℝ) (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    gradient f x + Aᵀ.toEuclideanLin (kktMultiplier f A x) =
      (projMatrix A).toEuclideanLin (gradient f x) := by
  rw [kktMultiplier_def, projMatrix_def, map_neg, map_sub, LinearMap.sub_apply,
    toEuclideanLin_one_apply, ← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply,
    sub_eq_add_neg]

/-! ### Projection Matrix Algebra and Euclidean APIs -/

/-- Under full row rank, `projMatrix A` equals `Optimization.kerProjector A`. -/
theorem projMatrix_eq_kerProjector {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    projMatrix A = Optimization.kerProjector A := by
  rw [projMatrix_def]
  exact (Optimization.kerProjector_eq_one_sub_transpose_mul_inv_mul
    ((rank_eq_card_iff_injective_transpose_mulVec A).mp hA)).symm

/-- Under full row rank, `projMatrix A` equals `Matrix.nullSpaceProj A`. -/
theorem projMatrix_eq_nullSpaceProj {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    projMatrix A = A.nullSpaceProj := by
  have hvec : Function.Injective A.vecMul := by
    have hfun : A.vecMul = Aᵀ.mulVec := funext fun v ↦ (Matrix.mulVec_transpose A v).symm
    rw [hfun]; exact (rank_eq_card_iff_injective_transpose_mulVec A).mp hA
  have hpinv : A.pinv = Aᵀ * (A * Aᵀ)⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.pinv_eq_of_vecMul_injective hvec
  rw [projMatrix_def, Matrix.nullSpaceProj_def, hpinv]

/-- Under full row rank, `projMatrix A` is Hermitian. -/
theorem isHermitian_projMatrix {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    (projMatrix A).IsHermitian := by
  rw [projMatrix_eq_kerProjector hA]; exact Optimization.isHermitian_kerProjector A
/-- Under full row rank, `projMatrix A` is real symmetric. -/
theorem isSymm_projMatrix {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    (projMatrix A).IsSymm := Matrix.isHermitian_iff_isSymm.mp (isHermitian_projMatrix hA)
/-- Under full row rank, `(projMatrix A)ᵀ = projMatrix A`. -/
theorem transpose_projMatrix {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    (projMatrix A)ᵀ = projMatrix A := (isSymm_projMatrix hA).eq
/-- Under full row rank, `projMatrix A` is positive semidefinite. -/
theorem posSemidef_projMatrix {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    (projMatrix A).PosSemidef := by
  rw [projMatrix_eq_kerProjector hA]; exact Optimization.posSemidef_kerProjector A
/-- Under full row rank, `projMatrix A * projMatrix A = projMatrix A`. -/
theorem projMatrix_mul_self {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    projMatrix A * projMatrix A = projMatrix A := by
  rw [projMatrix_eq_kerProjector hA]; exact Optimization.kerProjector_mul_self A
/-- Under full row rank, `A * projMatrix A = 0`. -/
theorem mul_projMatrix_eq_zero {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    A * projMatrix A = 0 := by
  rw [projMatrix_eq_kerProjector hA]; exact Optimization.mul_kerProjector A
/-- Under full row rank, `projMatrix A * Aᵀ = 0`. -/
theorem projMatrix_mul_transpose_eq_zero {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    projMatrix A * Aᵀ = 0 := by
  rw [projMatrix_eq_kerProjector hA]; exact Optimization.kerProjector_mul_transpose A
/-- Under full row rank, `(projMatrix A).rank = Fintype.card n - Fintype.card m`. -/
theorem rank_projMatrix {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    (projMatrix A).rank = Fintype.card n - Fintype.card m := by
  rw [projMatrix_eq_nullSpaceProj hA, Matrix.rank_nullSpaceProj, hA]
/-- Under full row rank and `Fintype.card m = Fintype.card n`, `projMatrix A = 0`. -/
theorem projMatrix_eq_zero_of_card_eq {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (hmn : Fintype.card m = Fintype.card n) : projMatrix A = 0 := by
  have hr : (projMatrix A).rank = 0 := by rw [rank_projMatrix hA, hmn, Nat.sub_self]
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hr
  ext i j
  have hcol := congrFun (hr ▸ LinearMap.zero_apply (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hcol

/-- Under full row rank, `(projMatrix A).toEuclideanLin` is the orthogonal projection onto
`LinearMap.ker A.toEuclideanLin`. -/
theorem toEuclideanLin_projMatrix_eq_starProjection_ker {A : Matrix m n ℝ}
    (hA : A.rank = Fintype.card m) :
    (projMatrix A).toEuclideanLin =
      (LinearMap.ker A.toEuclideanLin).starProjection.toLinearMap := by
  rw [projMatrix_eq_kerProjector hA]; exact Optimization.toEuclideanLin_kerProjector A
/-- Euclidean idempotence of `(projMatrix A).toEuclideanLin` under full row rank. -/
theorem toEuclideanLin_projMatrix_idem {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (v : EuclideanSpace ℝ n) :
    (projMatrix A).toEuclideanLin ((projMatrix A).toEuclideanLin v) =
      (projMatrix A).toEuclideanLin v := by
  rw [← toEuclideanLin_mul_apply, projMatrix_mul_self hA]
/-- Euclidean kernel annihilation `A.toEuclideanLin ((projMatrix A).toEuclideanLin v) = 0`. -/
theorem toEuclideanLin_mul_projMatrix_eq_zero {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (v : EuclideanSpace ℝ n) : A.toEuclideanLin ((projMatrix A).toEuclideanLin v) = 0 := by
  rw [← toEuclideanLin_mul_apply, mul_projMatrix_eq_zero hA, map_zero, LinearMap.zero_apply]
/-- Self-adjointness of `(projMatrix A).toEuclideanLin` under full row rank. -/
theorem inner_projMatrix_toEuclideanLin_left {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (u v : EuclideanSpace ℝ n) :
    ⟪(projMatrix A).toEuclideanLin u, v⟫_ℝ = ⟪u, (projMatrix A).toEuclideanLin v⟫_ℝ := by
  conv_lhs => rw [← transpose_projMatrix hA]
  exact inner_toEuclideanLin_transpose_left (projMatrix A) u v
/-- Quadratic-form norm-square identity for `(projMatrix A).toEuclideanLin` under full row rank. -/
theorem inner_projMatrix_toEuclideanLin_self {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (u : EuclideanSpace ℝ n) :
    ⟪u, (projMatrix A).toEuclideanLin u⟫_ℝ = ‖(projMatrix A).toEuclideanLin u‖ ^ 2 := by
  conv_lhs => rw [← toEuclideanLin_projMatrix_idem hA u]
  rw [← inner_projMatrix_toEuclideanLin_left hA, real_inner_self_eq_norm_sq]
/-- Euclidean norm non-expansiveness `‖(projMatrix A).toEuclideanLin v‖ ≤ ‖v‖` under full row rank.
-/
theorem norm_projMatrix_toEuclideanLin_le {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (v : EuclideanSpace ℝ n) : ‖(projMatrix A).toEuclideanLin v‖ ≤ ‖v‖ := by
  rw [projMatrix_eq_kerProjector hA, Optimization.toEuclideanLin_kerProjector_apply]
  exact (LinearMap.ker A.toEuclideanLin).norm_starProjection_apply_le v
/-- Under full row rank, `(projMatrix A).toEuclideanLin v = v` iff `A.toEuclideanLin v = 0`. -/
theorem toEuclideanLin_projMatrix_eq_self_iff {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (v : EuclideanSpace ℝ n) :
    (projMatrix A).toEuclideanLin v = v ↔ A.toEuclideanLin v = 0 := by
  rw [projMatrix_eq_kerProjector hA, Optimization.toEuclideanLin_kerProjector_apply,
    Submodule.starProjection_eq_self_iff, LinearMap.mem_ker]

/-! ### Spectrum and Matrix 2-Norm of `projMatrix A` -/

/-- Under full row rank, every eigenvalue of `projMatrix A` is either `0` or `1`. -/
theorem eigenvalues_projMatrix_eq_zero_or_one {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (i : n) :
    (isHermitian_projMatrix hA).eigenvalues i = 0 ∨
      (isHermitian_projMatrix hA).eigenvalues i = 1 := by
  let hH := isHermitian_projMatrix hA
  let v : EuclideanSpace ℝ n := hH.eigenvectorBasis i
  set μ : ℝ := hH.eigenvalues i
  have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
    rw [← norm_sq_eq_dotProduct_ofLp, hH.eigenvectorBasis.norm_eq_one i, one_pow]
  have heig : projMatrix A *ᵥ v.ofLp = μ • v.ofLp := hH.mulVec_eigenvectorBasis i
  have hidem : projMatrix A *ᵥ (projMatrix A *ᵥ v.ofLp) = projMatrix A *ᵥ v.ofLp := by
    rw [mulVec_mulVec, projMatrix_mul_self hA]
  have hsq : μ * μ = μ := by
    have h1 : v.ofLp ⬝ᵥ (projMatrix A *ᵥ (projMatrix A *ᵥ v.ofLp)) = μ * μ := by
      rw [heig, mulVec_smul, heig, smul_smul, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    have h2 : v.ofLp ⬝ᵥ (projMatrix A *ᵥ v.ofLp) = μ := by
      rw [heig, dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
    rw [hidem, h2] at h1; exact h1.symm
  rcases mul_eq_zero.mp (show μ * (μ - 1) = 0 by linear_combination hsq) with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Under full row rank, the matrix spectral `2`-norm of `projMatrix A` is at most `1`. -/
theorem l2_opNorm_projMatrix_le_one {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    ‖projMatrix A‖ ≤ 1 := by
  rw [projMatrix_eq_kerProjector hA]; exact Optimization.l2_opNorm_kerProjector_le_one A
/-- Under full row rank and `Fintype.card m < Fintype.card n`, `projMatrix A ≠ 0`. -/
theorem projMatrix_ne_zero {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (hmn : Fintype.card m < Fintype.card n) : projMatrix A ≠ 0 := by
  intro h0; have hr := rank_projMatrix hA; rw [h0, Matrix.rank_zero] at hr; omega
/-- Under full row rank and `Fintype.card m < Fintype.card n`, `‖projMatrix A‖ = 1`. -/
theorem l2_opNorm_projMatrix_eq_one {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (hmn : Fintype.card m < Fintype.card n) : ‖projMatrix A‖ = 1 := by
  refine le_antisymm (l2_opNorm_projMatrix_le_one hA) ?_
  have hne : (projMatrix A).toEuclideanLin ≠ 0 := fun hlin ↦
    projMatrix_ne_zero hA hmn (Matrix.toEuclideanLin.injective (by simpa using hlin))
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ n, (projMatrix A).toEuclideanLin v ≠ 0 := by
    by_contra! hall; exact hne (LinearMap.ext hall)
  let w : EuclideanSpace ℝ n := (projMatrix A).toEuclideanLin v
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hv
  have hw_idem : (projMatrix A).toEuclideanLin w = w := toEuclideanLin_projMatrix_idem hA v
  have hbound : ‖(projMatrix A).toEuclideanLin w‖ ≤ ‖projMatrix A‖ * ‖w‖ := by
    simpa only [Matrix.l2_opNorm_def] using
      ((Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap) (projMatrix A)).le_opNorm w
  rw [hw_idem] at hbound
  exact (mul_le_mul_iff_left₀ hw_pos).mp (by simpa only [one_mul] using hbound)
/-- Under full row rank and `Fintype.card m = Fintype.card n`, `‖projMatrix A‖ = 0`. -/
theorem l2_opNorm_projMatrix_eq_zero_of_card_eq {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m)
    (hmn : Fintype.card m = Fintype.card n) : ‖projMatrix A‖ = 0 := by
  rw [projMatrix_eq_zero_of_card_eq hA hmn, norm_zero]

/-! ### DAE Reduction and KKT Stationarity Equivalence -/

/-- Differentiating `A x(s) = b` along `dx/dt = -(∇f(x) + Aᵀ λ)` yields
`A (-(∇f(x(t)) + Aᵀ λ(t))) = 0`. -/
theorem dae_constraint_deriv_eq_zero {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : ℝ → EuclideanSpace ℝ n} {lam : ℝ → EuclideanSpace ℝ m} {t : ℝ}
    (hx_deriv : HasDerivAt x (-(gradient f (x t) + Aᵀ.toEuclideanLin (lam t))) t)
    (hx_feas : ∀ s : ℝ, A.toEuclideanLin (x s) = b) :
    A.toEuclideanLin (-(gradient f (x t) + Aᵀ.toEuclideanLin (lam t))) = 0 := by
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m := A.toEuclideanLin.toContinuousLinearMap
  have h1 : HasDerivAt (fun s ↦ L (x s)) (L (-(gradient f (x t) + Aᵀ.toEuclideanLin (lam t)))) t :=
    L.hasFDerivAt.comp_hasDerivAt t hx_deriv
  have hconst : (fun s ↦ L (x s)) = fun _ ↦ b := funext hx_feas
  exact h1.unique (hconst ▸ hasDerivAt_const t b)

/-- Under full row rank `A.rank = Fintype.card m`, any DAE trajectory `(x, lam)` satisfying
`dx/dt = -(∇f(x) + Aᵀ λ)` and `∀ s, A x(s) = b` satisfies `lam t = kktMultiplier f A (x t)`. -/
theorem dae_multiplier_eq_kktMultiplier {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : ℝ → EuclideanSpace ℝ n} {lam : ℝ → EuclideanSpace ℝ m} {t : ℝ}
    (hA : A.rank = Fintype.card m)
    (hx_deriv : HasDerivAt x (-(gradient f (x t) + Aᵀ.toEuclideanLin (lam t))) t)
    (hx_feas : ∀ s : ℝ, A.toEuclideanLin (x s) = b) :
    lam t = kktMultiplier f A (x t) := by
  have hd := dae_constraint_deriv_eq_zero hx_deriv hx_feas
  rw [map_neg, neg_eq_zero, map_add, ← toEuclideanLin_mul_apply] at hd
  have hAAt : (A * Aᵀ).toEuclideanLin (lam t) = -A.toEuclideanLin (gradient f (x t)) :=
    eq_neg_of_add_eq_zero_right hd
  have hdet : IsUnit (A * Aᵀ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((rank_eq_card_iff_isUnit_mul_transpose A).mp hA)
  calc lam t = (1 : Matrix m m ℝ).toEuclideanLin (lam t) := (toEuclideanLin_one_apply _).symm
    _ = ((A * Aᵀ)⁻¹ * (A * Aᵀ)).toEuclideanLin (lam t) := by rw [(A * Aᵀ).nonsing_inv_mul hdet]
    _ = ((A * Aᵀ)⁻¹).toEuclideanLin ((A * Aᵀ).toEuclideanLin (lam t)) :=
        toEuclideanLin_mul_apply _ _ _
    _ = -((A * Aᵀ)⁻¹).toEuclideanLin (A.toEuclideanLin (gradient f (x t))) := by rw [hAAt, map_neg]
    _ = kktMultiplier f A (x t) := (kktMultiplier_def f A (x t)).symm

/-- Under full row rank `A.rank = Fintype.card m`, the constrained DAE reduces to the projected
gradient ODE `HasDerivAt x (-(projMatrix A).toEuclideanLin (gradient f (x t))) t`. -/
theorem dae_reduces_to_projected_ode {f : EuclideanSpace ℝ n → ℝ} {A : Matrix m n ℝ}
    {b : EuclideanSpace ℝ m} {x : ℝ → EuclideanSpace ℝ n} {lam : ℝ → EuclideanSpace ℝ m} {t : ℝ}
    (hA : A.rank = Fintype.card m)
    (hx_deriv : HasDerivAt x (-(gradient f (x t) + Aᵀ.toEuclideanLin (lam t))) t)
    (hx_feas : ∀ s : ℝ, A.toEuclideanLin (x s) = b) :
    HasDerivAt x (-(projMatrix A).toEuclideanLin (gradient f (x t))) t := by
  have hlam := dae_multiplier_eq_kktMultiplier hA hx_deriv hx_feas
  rwa [hlam, grad_add_transpose_kktMultiplier] at hx_deriv

/-- For `x ∈ linearFeasibleSet A b`, `(projMatrix A).toEuclideanLin (gradient f x) = 0` iff
`IsLinearKKT f A b x (kktMultiplier f A x)`. -/
theorem toEuclideanLin_projMatrix_grad_eq_zero_iff_isLinearKKT {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hx : x ∈ linearFeasibleSet A b) :
    (projMatrix A).toEuclideanLin (gradient f x) = 0 ↔
      IsLinearKKT f A b x (kktMultiplier f A x) := by
  rw [isLinearKKT_iff, grad_add_transpose_kktMultiplier]
  exact ⟨fun h ↦ ⟨h, mem_linearFeasibleSet_iff.mp hx⟩, fun h ↦ h.1⟩

/-- Under full row rank, for `x ∈ linearFeasibleSet A b`,
`(projMatrix A).toEuclideanLin (gradient f x) = 0` iff `∃ lam, IsLinearKKT f A b x lam`. -/
theorem toEuclideanLin_projMatrix_grad_eq_zero_iff_exists_isLinearKKT {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hx : x ∈ linearFeasibleSet A b) :
    (projMatrix A).toEuclideanLin (gradient f x) = 0 ↔
      ∃ lam : EuclideanSpace ℝ m, IsLinearKKT f A b x lam := by
  refine ⟨fun h ↦ ⟨kktMultiplier f A x,
    (toEuclideanLin_projMatrix_grad_eq_zero_iff_isLinearKKT hx).mp h⟩, ?_⟩
  rintro ⟨lam, hstat, _⟩
  have hproj := congrArg (projMatrix A).toEuclideanLin hstat
  rw [map_add, map_zero, ← toEuclideanLin_mul_apply, projMatrix_mul_transpose_eq_zero hA,
    map_zero, LinearMap.zero_apply, add_zero] at hproj
  exact hproj

/-- Under full row rank, any local minimizer `x` of differentiable `f` on `linearFeasibleSet A b`
satisfies `IsLinearKKT f A b x (kktMultiplier f A x)`. -/
theorem isLinearKKT_kktMultiplier_of_isLocalMinOn {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hx : x ∈ linearFeasibleSet A b)
    (hmin : IsLocalMinOn f (linearFeasibleSet A b) x) (hf : DifferentiableAt ℝ f x) :
    IsLinearKKT f A b x (kktMultiplier f A x) := by
  rw [← toEuclideanLin_projMatrix_grad_eq_zero_iff_isLinearKKT hx,
    toEuclideanLin_projMatrix_grad_eq_zero_iff_exists_isLinearKKT hA hx]
  exact exists_isLinearKKT_of_isLocalMinOn hx hmin hf

/-- Under full row rank, any local minimizer `x` of differentiable `f` on `linearFeasibleSet A b`
admits a unique KKT multiplier `kktMultiplier f A x`. -/
theorem existsUnique_isLinearKKT_of_isLocalMinOn {f : EuclideanSpace ℝ n → ℝ}
    {A : Matrix m n ℝ} {b : EuclideanSpace ℝ m} {x : EuclideanSpace ℝ n}
    (hA : A.rank = Fintype.card m) (hx : x ∈ linearFeasibleSet A b)
    (hmin : IsLocalMinOn f (linearFeasibleSet A b) x) (hf : DifferentiableAt ℝ f x) :
    ∃! lam : EuclideanSpace ℝ m, IsLinearKKT f A b x lam := by
  have hkkt := isLinearKKT_kktMultiplier_of_isLocalMinOn hA hx hmin hf
  refine ⟨kktMultiplier f A x, hkkt, fun lam hlam ↦ ?_⟩
  have hinj : Function.Injective Aᵀ.mulVec :=
    (rank_eq_card_iff_injective_transpose_mulVec A).mp hA
  have heq : Aᵀ.toEuclideanLin lam = Aᵀ.toEuclideanLin (kktMultiplier f A x) :=
    (eq_neg_of_add_eq_zero_right hlam.1).trans (eq_neg_of_add_eq_zero_right hkkt.1).symm
  exact WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp heq))

/-! ### Moore–Penrose Pseudoinverse of `projMatrix A` and Analysis of `(projMatrix A * B).pinv` -/

/-- Under full row rank, `(projMatrix A).pinv = projMatrix A`. -/
theorem pinv_projMatrix {A : Matrix m n ℝ} (hA : A.rank = Fintype.card m) :
    (projMatrix A).pinv = projMatrix A := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff,
    projMatrix_mul_self hA, projMatrix_mul_self hA]
  exact ⟨rfl, rfl, isHermitian_projMatrix hA, isHermitian_projMatrix hA⟩

/-- Under full row rank and `IsUnit B`, `B⁻¹ * projMatrix A` is always a Penrose `{1,2}` reflexive
generalized inverse of `projMatrix A * B`. -/
theorem isReflexiveInverse_projMatrix_mul_inv_mul {A : Matrix m n ℝ} {B : Matrix n n ℝ}
    (hA : A.rank = Fintype.card m) (hB : IsUnit B) :
    Matrix.IsReflexiveInverse (projMatrix A * B) (B⁻¹ * projMatrix A) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [Matrix.isReflexiveInverse_iff]
  refine ⟨?_, ?_⟩
  · calc (projMatrix A * B) * (B⁻¹ * projMatrix A) * (projMatrix A * B)
        = projMatrix A * ((B * B⁻¹) * (projMatrix A * projMatrix A)) * B := by
            simp only [Matrix.mul_assoc]
      _ = projMatrix A * B := by
            rw [B.mul_nonsing_inv hdet, projMatrix_mul_self hA, Matrix.one_mul,
              projMatrix_mul_self hA]
  · calc (B⁻¹ * projMatrix A) * (projMatrix A * B) * (B⁻¹ * projMatrix A)
        = B⁻¹ * ((projMatrix A * projMatrix A) * (B * B⁻¹)) * projMatrix A := by
            simp only [Matrix.mul_assoc]
      _ = B⁻¹ * projMatrix A := by
            rw [projMatrix_mul_self hA, B.mul_nonsing_inv hdet, Matrix.mul_one, Matrix.mul_assoc,
              projMatrix_mul_self hA]

/-- Under full row rank and `IsUnit B`, `B⁻¹ * projMatrix A` is always a Penrose `{1,3}`
least-squares generalized inverse of `projMatrix A * B`. -/
theorem isLeastSquaresInverse_projMatrix_mul_inv_mul {A : Matrix m n ℝ} {B : Matrix n n ℝ}
    (hA : A.rank = Fintype.card m) (hB : IsUnit B) :
    Matrix.IsLeastSquaresInverse (projMatrix A * B) (B⁻¹ * projMatrix A) := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  have hprod : (projMatrix A * B) * (B⁻¹ * projMatrix A) = projMatrix A := by
    calc (projMatrix A * B) * (B⁻¹ * projMatrix A)
        = projMatrix A * (B * B⁻¹) * projMatrix A := by simp only [Matrix.mul_assoc]
      _ = projMatrix A := by rw [B.mul_nonsing_inv hdet, Matrix.mul_one, projMatrix_mul_self hA]
  exact ⟨(isReflexiveInverse_projMatrix_mul_inv_mul hA hB).isInnerInverse,
    hprod.symm ▸ isHermitian_projMatrix hA⟩

/-- Exact Moore–Penrose characterization: under `A.rank = Fintype.card m` and `IsUnit B`,
`(projMatrix A * B).pinv = B⁻¹ * projMatrix A` iff `(B⁻¹ * projMatrix A * B).IsSymm`. -/
theorem pinv_projMatrix_mul_eq_inv_mul_iff {A : Matrix m n ℝ} {B : Matrix n n ℝ}
    (hA : A.rank = Fintype.card m) (hB : IsUnit B) :
    (projMatrix A * B).pinv = B⁻¹ * projMatrix A ↔ (B⁻¹ * projMatrix A * B).IsSymm := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse,
    Matrix.isMoorePenroseInverse_iff_reflexive_leastSquares_minNorm]
  have hrefl := isReflexiveInverse_projMatrix_mul_inv_mul hA hB
  have hls := isLeastSquaresInverse_projMatrix_mul_inv_mul hA hB
  have hprod : (B⁻¹ * projMatrix A) * (projMatrix A * B) = B⁻¹ * projMatrix A * B := by
    calc (B⁻¹ * projMatrix A) * (projMatrix A * B)
        = B⁻¹ * (projMatrix A * projMatrix A) * B := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * projMatrix A * B := by rw [projMatrix_mul_self hA]
  rw [Matrix.isMinNormInverse_iff_inner_and_isHermitian, hprod, Matrix.isHermitian_iff_isSymm]
  exact ⟨fun h ↦ h.2.2.2, fun hsymm ↦ ⟨hrefl, hls, hrefl.isInnerInverse, hsymm⟩⟩

/-- For positive-definite `B` and full-row-rank `A`, `(projMatrix A * B).pinv = B⁻¹ * projMatrix A`
holds if and only if `B * projMatrix A = projMatrix A * B`. -/
theorem pinv_projMatrix_mul_eq_inv_mul_iff_comm_of_posDef {A : Matrix m n ℝ} {B : Matrix n n ℝ}
    (hA : A.rank = Fintype.card m) (hB : B.PosDef) :
    (projMatrix A * B).pinv = B⁻¹ * projMatrix A ↔ B * projMatrix A = projMatrix A * B := by
  have hu : IsUnit B := hB.isUnit
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hu
  rw [pinv_projMatrix_mul_eq_inv_mul_iff hA hu]
  refine ⟨fun hsymm ↦ ?_, fun hcomm ↦ ?_⟩
  · have hB_symm : B.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.isHermitian
    have hBinv_symm : B⁻¹.IsSymm := Matrix.isHermitian_iff_isSymm.mp hB.inv.isHermitian
    have hconj : B * projMatrix A * B⁻¹ = B⁻¹ * projMatrix A * B := by
      have ht := hsymm.eq
      rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_projMatrix hA, hB_symm.eq,
        hBinv_symm.eq] at ht
      simpa only [Matrix.mul_assoc] using ht
    have hB2_comm : (B * B) * projMatrix A = projMatrix A * (B * B) := by
      calc (B * B) * projMatrix A
          = B * (B * projMatrix A * B⁻¹) * B := by
              simp only [Matrix.mul_assoc, B.nonsing_inv_mul hdet, Matrix.mul_one]
        _ = B * (B⁻¹ * projMatrix A * B) * B := by rw [hconj]
        _ = (B * B⁻¹) * projMatrix A * (B * B) := by simp only [Matrix.mul_assoc]
        _ = projMatrix A * (B * B) := by rw [B.mul_nonsing_inv hdet, Matrix.one_mul]
    let hBH := hB.isHermitian
    let e := hBH.eigenvectorBasis
    let μ := hBH.eigenvalues
    have hBe : ∀ k : n, B.toEuclideanLin (e k) = μ k • e k := fun k ↦
      WithLp.ofLp_injective 2 (hBH.mulVec_eigenvectorBasis k)
    have hμ_pos : ∀ k : n, 0 < μ k := fun k ↦ by
      have hne : (e k).ofLp ≠ 0 := fun h0 ↦ by
        have hnorm := e.norm_eq_one k
        rw [show e k = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at hnorm; norm_num at hnorm
      have hpos := hB.dotProduct_mulVec_pos hne
      have hdot : (e k).ofLp ⬝ᵥ (e k).ofLp = 1 := by
        rw [← norm_sq_eq_dotProduct_ofLp, e.norm_eq_one k, one_pow]
      rwa [star_trivial, hBH.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, hdot,
        mul_one] at hpos
    have hinner_B : ∀ u v : EuclideanSpace ℝ n,
        ⟪B.toEuclideanLin u, v⟫_ℝ = ⟪u, B.toEuclideanLin v⟫_ℝ := fun u v ↦ by
      conv_lhs => rw [← hB_symm.eq]
      exact inner_toEuclideanLin_transpose_left B u v
    have hentry : ∀ i j : n, ⟪e i, (B * projMatrix A).toEuclideanLin (e j)⟫_ℝ =
        ⟪e i, (projMatrix A * B).toEuclideanLin (e j)⟫_ℝ := fun i j ↦ by
      have hsq_eq : ⟪e i, ((B * B) * projMatrix A).toEuclideanLin (e j)⟫_ℝ =
          ⟪e i, (projMatrix A * (B * B)).toEuclideanLin (e j)⟫_ℝ := by rw [hB2_comm]
      have hlhs : ⟪e i, ((B * B) * projMatrix A).toEuclideanLin (e j)⟫_ℝ =
          (μ i * μ i) * ⟪e i, (projMatrix A).toEuclideanLin (e j)⟫_ℝ := by
        rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← hinner_B, ← hinner_B, hBe i,
          map_smul, hBe i, smul_smul, inner_smul_left, RCLike.conj_to_real]
      have hrhs : ⟪e i, (projMatrix A * (B * B)).toEuclideanLin (e j)⟫_ℝ =
          (μ j * μ j) * ⟪e i, (projMatrix A).toEuclideanLin (e j)⟫_ℝ := by
        rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hBe j, map_smul, hBe j, smul_smul,
          map_smul, inner_smul_right]
      rw [hlhs, hrhs] at hsq_eq
      have hfac : (μ i + μ j) * ((μ i - μ j) *
          ⟪e i, (projMatrix A).toEuclideanLin (e j)⟫_ℝ) = 0 := by linear_combination hsq_eq
      have hdiff_zero := (mul_eq_zero.mp hfac).resolve_left (add_pos (hμ_pos i) (hμ_pos j)).ne'
      rw [toEuclideanLin_mul_apply, ← hinner_B, hBe i, inner_smul_left, RCLike.conj_to_real,
        toEuclideanLin_mul_apply, hBe j, map_smul, inner_smul_right]
      linear_combination hdiff_zero
    have hbasis_eq : ∀ j : n,
        (B * projMatrix A).toEuclideanLin (e j) = (projMatrix A * B).toEuclideanLin (e j) :=
      fun j ↦ e.repr.injective <| WithLp.ofLp_injective 2 <| funext fun i ↦ by
        simpa only [OrthonormalBasis.repr_apply_apply] using hentry i j
    apply Matrix.toEuclideanLin.injective; ext x : 1
    rw [← e.sum_repr x, map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, hbasis_eq j]
  · rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, B.nonsing_inv_mul hdet, Matrix.one_mul]
    exact isSymm_projMatrix hA

end LinearKKTAndMultipliers

section PinvCounterexample

/-- Concrete `Fin 1 × Fin 2` counterexample showing that for `A = [1, 0]` and symmetric
positive-definite `B = [[2, 1], [1, 1]]`, `A` has full row rank, `Fintype.card (Fin 1) <
Fintype.card (Fin 2)`, `‖projMatrix A‖ = 1`, `B.PosDef`, and `IsUnit B`, yet `B⁻¹ * projMatrix A` is
not the Moore–Penrose pseudoinverse of `projMatrix A * B`. -/
theorem pinv_projMatrix_mul_ne_inv_mul_projMatrix_counterexample :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = Fintype.card (Fin 1) ∧ Fintype.card (Fin 1) < Fintype.card (Fin 2) ∧
      ‖projMatrix A‖ = 1 ∧ B.PosDef ∧ IsUnit B ∧
      ¬ Matrix.IsMoorePenroseInverse (projMatrix A * B) (B⁻¹ * projMatrix A) ∧
      (projMatrix A * B).pinv ≠ B⁻¹ * projMatrix A := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else 1
  have hAAt : A * Aᵀ = 1 := by ext i j; fin_cases i; fin_cases j; simp [A, Matrix.mul_apply]
  have hA_rank : A.rank = Fintype.card (Fin 1) :=
    (rank_eq_card_iff_isUnit_mul_transpose A).mpr (hAAt ▸ isUnit_one)
  have hcard : Fintype.card (Fin 1) < Fintype.card (Fin 2) := by decide
  have hnorm : ‖projMatrix A‖ = 1 := l2_opNorm_projMatrix_eq_one hA_rank hcard
  have hB_herm : B.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  have hB_pd : B.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hB_herm fun x hx ↦ ?_
    rw [star_trivial]
    have hquad : x ⬝ᵥ (B *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 := by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]; ring
    rw [hquad]
    by_cases hx0 : x 0 = 0
    · have hx1 : x 1 ≠ 0 := fun hx1 ↦ hx <| funext fun i ↦ by fin_cases i <;> assumption
      rw [hx0, zero_add]; nlinarith [sq_pos_of_ne_zero hx1]
    · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 + x 1)]
  have hP_explicit : projMatrix A = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [projMatrix_def, hAAt, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply]
  have hnot_comm : B * projMatrix A ≠ projMatrix A * B := by
    intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    rw [hP_explicit] at h01; simp [B, Matrix.mul_apply] at h01
  have hpinv_ne : (projMatrix A * B).pinv ≠ B⁻¹ * projMatrix A :=
    mt (pinv_projMatrix_mul_eq_inv_mul_iff_comm_of_posDef hA_rank hB_pd).mp hnot_comm
  have hnot_mp : ¬ Matrix.IsMoorePenroseInverse (projMatrix A * B) (B⁻¹ * projMatrix A) :=
    mt Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr hpinv_ne
  exact ⟨A, B, hA_rank, hcard, hnorm, hB_pd, hB_pd.isUnit, hnot_mp, hpinv_ne⟩

end PinvCounterexample

end Papers.arxiv_2101_07055
