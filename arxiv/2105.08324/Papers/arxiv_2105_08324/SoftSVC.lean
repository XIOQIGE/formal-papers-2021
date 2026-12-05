module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weihua Wu, Runzi Liu, Qinghai Yang, Tony Q.
   S. Quek, "Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network",
   arXiv:2105.08324 (v1), https://arxiv.org/abs/2105.08324. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SupportVectorDomain

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Soft-Margin Support Vector Clustering for D2D CSI Uncertainty

This module formalizes the soft-margin Support Vector Clustering (SVC) formulation, Lagrangian,
dual QP, KKT optimality conditions, outlier/support bounds, and kernel uncertainty set
representation from Section IV-A (Equations (31)--(40)) of Wu, Liu, Yang, and Quek,
*"Learning-Based Robust Resource allocation for D2D Underlaying Cellular Network"*
(arXiv:2105.08324v1), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08324.svcPrimalObj`, `Papers.arxiv_2105_08324.IsSVCPrimalFeasible`,
  `Papers.arxiv_2105_08324.IsSVCDualFeasible`, `Papers.arxiv_2105_08324.svcDualMinObj`,
  `Papers.arxiv_2105_08324.svcLagrangian`, `Papers.arxiv_2105_08324.IsSVCKKT`: soft-margin
  SVC primal/dual formulations, Lagrangian, and KKT system (Equations (31)--(35)).
* `Papers.arxiv_2105_08324.exists_svc_kkt`, `Papers.arxiv_2105_08324.IsSVCKKT.interior_eq`,
  `Papers.arxiv_2105_08324.IsSVCKKT.boundary_eq`,
  `Papers.arxiv_2105_08324.IsSVCKKT.outlier_eq`: existence of soft-margin KKT solutions and
  sound KKT implications (Equation (36)).
* `Papers.arxiv_2105_08324.svcSupportSet`, `Papers.arxiv_2105_08324.svcBoundarySet`,
  `Papers.arxiv_2105_08324.svcOutlierSet`, `Papers.arxiv_2105_08324.svcInlierSet`,
  `Papers.arxiv_2105_08324.svcUncertaintySet`: support, boundary, outlier, and inlier index
  sets together with outlier/coverage and support-count bounds (Equations (37)--(40)).
* `Papers.arxiv_2105_08324.exists_svc_kkt_boundary_zero_multiplier`,
  `Papers.arxiv_2105_08324.exists_svc_kkt_boundary_empty_equality_witness`: concrete
  counterexamples for the boundary multiplier converse in Equation (36) and strictness in
  Equation (38).

## Formalization Notes

* Equation (36): the boundary implication `‖φ(ξᵢ) - ρ‖² = R² → 0 < λᵢ < C` fails when a
  point sits on the enclosing sphere with multiplier `λᵢ = 0`, as witnessed by
  `exists_svc_kkt_boundary_zero_multiplier`.
* Equation (38): strict `1 > n_out * C` requires nonempty boundary support vectors `ℬ_v`; when
  `ℬ_v = ∅`, equality `n_out * C = 1` can hold, as witnessed by
  `exists_svc_kkt_boundary_empty_equality_witness`.
-/

public section

namespace Papers.arxiv_2105_08324

open Matrix Set Finset
open scoped InnerProductSpace

section SoftSVC

/-- Soft-margin SVC primal objective `R2 + C * ∑ i, ψ i`. -/
def svcPrimalObj {N : ℕ} (C R2 : ℝ) (ψ : Fin N → ℝ) : ℝ :=
  Optimization.svddPrimalObj C R2 ψ

/-- Definitional unfolding of `svcPrimalObj`. -/
theorem svcPrimalObj_def {N : ℕ} (C R2 : ℝ) (ψ : Fin N → ℝ) :
    svcPrimalObj C R2 ψ = Optimization.svddPrimalObj C R2 ψ := by rfl

/-- Evaluation of `svcPrimalObj`. -/
@[simp, grind =]
theorem svcPrimalObj_apply {N : ℕ} (C R2 : ℝ) (ψ : Fin N → ℝ) :
    svcPrimalObj C R2 ψ = R2 + C * ∑ i : Fin N, ψ i := by
  rw [svcPrimalObj_def, Optimization.svddPrimalObj_apply]

/-- Dual feasibility predicate for soft-margin SVC: `0 ≤ lam i ≤ C` and `∑ i, lam i = 1`. -/
def IsSVCDualFeasible {N : ℕ} (C : ℝ) (lam : Fin N → ℝ) : Prop :=
  (∀ i, 0 ≤ lam i ∧ lam i ≤ C) ∧ ∑ i, lam i = 1

/-- Definitional unfolding of `IsSVCDualFeasible`. -/
theorem isSVCDualFeasible_def {N : ℕ} (C : ℝ) (lam : Fin N → ℝ) :
    IsSVCDualFeasible C lam = ((∀ i, 0 ≤ lam i ∧ lam i ≤ C) ∧ ∑ i, lam i = 1) := by rfl

/-- Characterization of `IsSVCDualFeasible`. -/
@[simp, grind =]
theorem isSVCDualFeasible_iff {N : ℕ} {C : ℝ} {lam : Fin N → ℝ} :
    IsSVCDualFeasible C lam ↔ (∀ i, 0 ≤ lam i ∧ lam i ≤ C) ∧ ∑ i, lam i = 1 := by rfl

/-- Bridge between `IsSVCDualFeasible` and `Optimization.IsSVDDDualFeasible`. -/
theorem isSVCDualFeasible_iff_svdd {N : ℕ} {C : ℝ} {lam : Fin N → ℝ} :
    IsSVCDualFeasible C lam ↔ Optimization.IsSVDDDualFeasible C lam := by
  rw [isSVCDualFeasible_iff, Optimization.isSVDDDualFeasible_iff]

/-- Minimized QP dual objective `∑ i, ∑ j, lam i * lam j * K i j - ∑ i, lam i * K i i`. -/
def svcDualMinObj {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) : ℝ :=
  ∑ i, ∑ j, lam i * lam j * K i j - ∑ i, lam i * K i i

/-- Definitional unfolding of `svcDualMinObj`. -/
theorem svcDualMinObj_def {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    svcDualMinObj K lam = ∑ i, ∑ j, lam i * lam j * K i j - ∑ i, lam i * K i i := by rfl

/-- Evaluation of `svcDualMinObj`. -/
@[simp, grind =]
theorem svcDualMinObj_apply {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ) (lam : Fin N → ℝ) :
    svcDualMinObj K lam = ∑ i, ∑ j, lam i * lam j * K i j - ∑ i, lam i * K i i := by rfl

/-- `svcDualMinObj` is the negation of `Optimization.svddDualObj`. -/
theorem svcDualMinObj_eq_neg_svddDualObj {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (lam : Fin N → ℝ) :
    svcDualMinObj K lam = -Optimization.svddDualObj K lam := by
  rw [svcDualMinObj_apply, Optimization.svddDualObj_apply]; ring

/-- Minimizing `svcDualMinObj K` over dual feasible vectors is equivalent to maximizing
`Optimization.svddDualObj K` over `Optimization.svddDualFeasibleSet C`. -/
theorem isMinOn_svcDualMinObj_iff_isMaxOn_svddDualObj {N : ℕ} (K : Matrix (Fin N) (Fin N) ℝ)
    (C : ℝ) (lam : Fin N → ℝ) :
    IsMinOn (svcDualMinObj K) {mu | IsSVCDualFeasible C mu} lam ↔
      IsMaxOn (Optimization.svddDualObj K) (Optimization.svddDualFeasibleSet C) lam := by
  constructor
  · intro hmin mu hmu
    have hle : svcDualMinObj K lam ≤ svcDualMinObj K mu :=
      hmin (isSVCDualFeasible_iff_svdd.mpr (Optimization.mem_svddDualFeasibleSet_iff.mp hmu))
    rw [svcDualMinObj_eq_neg_svddDualObj, svcDualMinObj_eq_neg_svddDualObj] at hle
    change Optimization.svddDualObj K mu ≤ Optimization.svddDualObj K lam
    linarith
  · intro hmax mu hmu
    have hle : Optimization.svddDualObj K mu ≤ Optimization.svddDualObj K lam :=
      hmax (Optimization.mem_svddDualFeasibleSet_iff.mpr (isSVCDualFeasible_iff_svdd.mp hmu))
    change svcDualMinObj K lam ≤ svcDualMinObj K mu
    rw [svcDualMinObj_eq_neg_svddDualObj, svcDualMinObj_eq_neg_svddDualObj]
    linarith

/-- Any positive-semidefinite kernel matrix `K` makes `svcDualMinObj K` convex on `Fin N → ℝ`
(strict positive definiteness `K ≻ 0` is unnecessary). -/
theorem convexOn_svcDualMinObj_of_posSemidef {N : ℕ} {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : K.PosSemidef) : ConvexOn ℝ Set.univ (svcDualMinObj K) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, svcDualMinObj_apply]
  have hlin :
      ∑ i, (a • x + b • y) i * K i i = a * ∑ i, x i * K i i + b * ∑ i, y i * K i i := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, Finset.mul_sum]
  have hq : ∀ u : Fin N → ℝ, ∑ i, ∑ j, u i * u j * K i j = u ⬝ᵥ K *ᵥ u := fun u ↦ by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hxy : x ⬝ᵥ K *ᵥ y = y ⬝ᵥ K *ᵥ x := by
    rw [dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hK.isHermitian.eq, dotProduct_comm]
  have hpsd : 0 ≤ (x - y) ⬝ᵥ K *ᵥ (x - y) := by
    simpa only [star_trivial] using hK.dotProduct_mulVec_nonneg (x - y)
  have hquad :
      (a • x + b • y) ⬝ᵥ K *ᵥ (a • x + b • y) + a * b * ((x - y) ⬝ᵥ K *ᵥ (x - y)) =
        a * (x ⬝ᵥ K *ᵥ x) + b * (y ⬝ᵥ K *ᵥ y) := by
    simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, Matrix.mulVec_add,
      Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    rw [hxy]
    have ha2 : a ^ 2 + a * b = a := by nlinarith
    have hb2 : b ^ 2 + a * b = b := by nlinarith
    linear_combination (x ⬝ᵥ K *ᵥ x) * ha2 + (y ⬝ᵥ K *ᵥ y) * hb2
  have hnonneg : 0 ≤ a * b * ((x - y) ⬝ᵥ K *ᵥ (x - y)) := mul_nonneg (mul_nonneg ha hb) hpsd
  rw [hlin, hq, hq, hq]
  linarith

/-- Support vector index set `{i | 0 < lam i}` (`ℱ`). -/
noncomputable def svcSupportSet {N : ℕ} (lam : Fin N → ℝ) : Finset (Fin N) :=
  Optimization.svddSupportSet lam

/-- Definitional unfolding of `svcSupportSet`. -/
theorem svcSupportSet_def {N : ℕ} (lam : Fin N → ℝ) :
    svcSupportSet lam = Optimization.svddSupportSet lam := by rfl

/-- Membership characterization for `svcSupportSet`. -/
@[simp, grind =]
theorem mem_svcSupportSet_iff {N : ℕ} {lam : Fin N → ℝ} {i : Fin N} :
    i ∈ svcSupportSet lam ↔ 0 < lam i := by
  rw [svcSupportSet_def, Optimization.mem_svddSupportSet_iff]

/-- Boundary support vector index set `{i | 0 < lam i ∧ lam i < C}` (`ℬ_v`). -/
noncomputable def svcBoundarySet {N : ℕ} (C : ℝ) (lam : Fin N → ℝ) : Finset (Fin N) :=
  Optimization.svddBoundarySupportSet C lam

/-- Definitional unfolding of `svcBoundarySet`. -/
theorem svcBoundarySet_def {N : ℕ} (C : ℝ) (lam : Fin N → ℝ) :
    svcBoundarySet C lam = Optimization.svddBoundarySupportSet C lam := by rfl

/-- Membership characterization for `svcBoundarySet`. -/
@[simp, grind =]
theorem mem_svcBoundarySet_iff {N : ℕ} {C : ℝ} {lam : Fin N → ℝ} {i : Fin N} :
    i ∈ svcBoundarySet C lam ↔ 0 < lam i ∧ lam i < C := by
  rw [svcBoundarySet_def, Optimization.mem_svddBoundarySupportSet_iff]

/-- Complexity lower bound: under `C = (ε * N)⁻¹`, `Nat.ceil (2 * N * ε) ≤ 2 * |ℱ|`. -/
theorem svcSupportSet_card_ceil_two_mul_le {N : ℕ} {C ε : ℝ} {lam : Fin N → ℝ}
    (hd : IsSVCDualFeasible C lam) (hC : C = (ε * (N : ℝ))⁻¹) :
    Nat.ceil (2 * (N : ℝ) * ε) ≤ 2 * (svcSupportSet lam).card := by
  rw [svcSupportSet_def]
  have hmul : 2 * (N : ℝ) * ε = 2 * ε * (Fintype.card (Fin N) : ℝ) := by
    simp [Fintype.card_fin]; ring
  rw [hmul]
  exact (isSVCDualFeasible_iff_svdd.mp hd).ceil_two_mul_le_two_mul_card_svddSupportSet
    (by simpa using hC)

section SoftSVCNormed

variable {H : Type*} [NormedAddCommGroup H]

/-- Primal feasibility predicate for soft-margin SVC: `‖φ (ξ i) - ρ‖ ^ 2 ≤ R2 + ψ i` and
`0 ≤ ψ i` for all `i`. -/
def IsSVCPrimalFeasible {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) (ψ : Fin N → ℝ) : Prop :=
  (∀ i, ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2 + ψ i) ∧ (∀ i, 0 ≤ ψ i)

/-- Definitional unfolding of `IsSVCPrimalFeasible`. -/
theorem isSVCPrimalFeasible_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) (ψ : Fin N → ℝ) :
    IsSVCPrimalFeasible φ ξ R2 ρ ψ =
      ((∀ i, ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2 + ψ i) ∧ (∀ i, 0 ≤ ψ i)) := by rfl

/-- Characterization of `IsSVCPrimalFeasible`. -/
@[simp, grind =]
theorem isSVCPrimalFeasible_iff {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {ψ : Fin N → ℝ} :
    IsSVCPrimalFeasible φ ξ R2 ρ ψ ↔
      (∀ i, ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2 + ψ i) ∧ (∀ i, 0 ≤ ψ i) := by rfl

/-- Bridge between `IsSVCPrimalFeasible` and `Optimization.IsSVDDPrimalFeasible`. -/
theorem isSVCPrimalFeasible_iff_svdd {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {ψ : Fin N → ℝ} :
    IsSVCPrimalFeasible φ ξ R2 ρ ψ ↔ Optimization.IsSVDDPrimalFeasible φ ξ R2 ρ ψ := by
  rw [isSVCPrimalFeasible_iff, Optimization.isSVDDPrimalFeasible_iff]

/-- Soft-margin SVC Lagrangian `L(R, ρ, ψ, λ, η)`. -/
def svcLagrangian {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) : ℝ :=
  R2 + C * ∑ i, ψ i - ∑ i, η i * ψ i + ∑ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i)

/-- Definitional unfolding of `svcLagrangian`. -/
theorem svcLagrangian_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) :
    svcLagrangian φ ξ C R2 ρ ψ lam η =
      R2 + C * ∑ i, ψ i - ∑ i, η i * ψ i +
        ∑ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i) := by rfl

/-- Evaluation of `svcLagrangian`. -/
@[simp, grind =]
theorem svcLagrangian_apply {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) :
    svcLagrangian φ ξ C R2 ρ ψ lam η =
      R2 + C * ∑ i, ψ i - ∑ i, η i * ψ i +
        ∑ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i) := by rfl

/-- Stationarity with respect to `R2` and `ψ` eliminates `(R2, ψ, η)` from `svcLagrangian`. -/
theorem svcLagrangian_eq_weighted_dist_sq_of_stationarity {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) (hsum : ∑ i, lam i = 1)
    (hdual : ∀ i, lam i + η i = C) :
    svcLagrangian φ ξ C R2 ρ ψ lam η = ∑ i, lam i * ‖φ (ξ i) - ρ‖ ^ 2 := by
  rw [svcLagrangian_apply]
  have hR2 : ∑ i, lam i * R2 = R2 := by rw [← Finset.sum_mul, hsum, one_mul]
  have hC : C * ∑ i, ψ i = ∑ i, lam i * ψ i + ∑ i, η i * ψ i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hdual i]; ring
  have hsplit :
      ∑ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i) =
        (∑ i, lam i * ‖φ (ξ i) - ρ‖ ^ 2) - (∑ i, lam i * R2) - ∑ i, lam i * ψ i := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit, hR2, hC]; ring

/-- Complementary slackness identifies `svcLagrangian` with `svcPrimalObj C R2 ψ`. -/
theorem svcLagrangian_eq_svcPrimalObj_of_compSlack {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) (hηψ : ∀ i, η i * ψ i = 0)
    (hslack : ∀ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i) = 0) :
    svcLagrangian φ ξ C R2 ρ ψ lam η = svcPrimalObj C R2 ψ := by
  rw [svcLagrangian_apply, svcPrimalObj_apply, Finset.sum_eq_zero fun i _ ↦ hηψ i,
    Finset.sum_eq_zero fun i _ ↦ hslack i, sub_zero, add_zero]

/-- Outlier index set `{i | R2 < ‖φ (ξ i) - ρ‖ ^ 2}`. -/
noncomputable def svcOutlierSet {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) : Finset (Fin N) :=
  Optimization.svddOutlierSet φ ξ R2 ρ

/-- Definitional unfolding of `svcOutlierSet`. -/
theorem svcOutlierSet_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) :
    svcOutlierSet φ ξ R2 ρ = Optimization.svddOutlierSet φ ξ R2 ρ := by rfl

/-- Membership characterization for `svcOutlierSet`. -/
@[simp, grind =]
theorem mem_svcOutlierSet_iff {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {i : Fin N} :
    i ∈ svcOutlierSet φ ξ R2 ρ ↔ R2 < ‖φ (ξ i) - ρ‖ ^ 2 := by
  rw [svcOutlierSet_def, Optimization.mem_svddOutlierSet_iff]

/-- Inlier index set `{i | ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2}`. -/
noncomputable def svcInlierSet {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) : Finset (Fin N) :=
  Optimization.svddInlierSet φ ξ R2 ρ

/-- Definitional unfolding of `svcInlierSet`. -/
theorem svcInlierSet_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H) :
    svcInlierSet φ ξ R2 ρ = Optimization.svddInlierSet φ ξ R2 ρ := by rfl

/-- Membership characterization for `svcInlierSet`. -/
@[simp, grind =]
theorem mem_svcInlierSet_iff {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {R2 : ℝ} {ρ : H} {i : Fin N} :
    i ∈ svcInlierSet φ ξ R2 ρ ↔ ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2 := by
  rw [svcInlierSet_def, Optimization.mem_svddInlierSet_iff]

/-- Data-driven SVC uncertainty set `{g | ‖φ g - ρ‖ ^ 2 ≤ R2}`. -/
def svcUncertaintySet (φ : EuclideanSpace ℝ (Fin 2) → H) (R2 : ℝ) (ρ : H) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | ‖φ g - ρ‖ ^ 2 ≤ R2}

/-- Definitional unfolding of `svcUncertaintySet`. -/
theorem svcUncertaintySet_def (φ : EuclideanSpace ℝ (Fin 2) → H) (R2 : ℝ) (ρ : H) :
    svcUncertaintySet φ R2 ρ = {g | ‖φ g - ρ‖ ^ 2 ≤ R2} := by rfl

/-- Membership characterization for `svcUncertaintySet`. -/
@[simp, grind =]
theorem mem_svcUncertaintySet_iff {φ : EuclideanSpace ℝ (Fin 2) → H} {R2 : ℝ} {ρ : H}
    {g : EuclideanSpace ℝ (Fin 2)} :
    g ∈ svcUncertaintySet φ R2 ρ ↔ ‖φ g - ρ‖ ^ 2 ≤ R2 := by rfl

/-- Sample indices lying in `svcUncertaintySet` coincide with `svcInlierSet`. -/
theorem filter_mem_svcUncertaintySet_eq_svcInlierSet {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (R2 : ℝ) (ρ : H)
    [DecidablePred fun i ↦ ξ i ∈ svcUncertaintySet φ R2 ρ] :
    Finset.univ.filter (fun i ↦ ξ i ∈ svcUncertaintySet φ R2 ρ) = svcInlierSet φ ξ R2 ρ := by
  ext i
  simp

end SoftSVCNormed

section SoftSVCKKT

variable {H : Type*} [NormedAddCommGroup H] [Module ℝ H]

/-- Complete soft-margin SVC KKT conditions combining primal feasibility, dual multiplier
nonnegativity, stationarity, and complementary slackness. -/
def IsSVCKKT {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) : Prop :=
  IsSVCPrimalFeasible φ ξ R2 ρ ψ ∧
    (∀ i, 0 ≤ lam i) ∧
    (∀ i, 0 ≤ η i) ∧
    ∑ i, lam i = 1 ∧
    ρ = Optimization.svddDualCenter φ ξ lam ∧
    (∀ i, lam i + η i = C) ∧
    (∀ i, η i * ψ i = 0) ∧
    ∀ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i) = 0

/-- Definitional unfolding of `IsSVCKKT`. -/
theorem isSVCKKT_def {N : ℕ} (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) :
    IsSVCKKT φ ξ C R2 ρ ψ lam η =
      (IsSVCPrimalFeasible φ ξ R2 ρ ψ ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ η i) ∧ ∑ i, lam i = 1 ∧
        ρ = Optimization.svddDualCenter φ ξ lam ∧ (∀ i, lam i + η i = C) ∧
        (∀ i, η i * ψ i = 0) ∧ ∀ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i) = 0) := by rfl

/-- Characterization of `IsSVCKKT`. -/
@[simp, grind =]
theorem isSVCKKT_iff {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ} :
    IsSVCKKT φ ξ C R2 ρ ψ lam η ↔
      IsSVCPrimalFeasible φ ξ R2 ρ ψ ∧
        (∀ i, 0 ≤ lam i) ∧ (∀ i, 0 ≤ η i) ∧ ∑ i, lam i = 1 ∧
        ρ = Optimization.svddDualCenter φ ξ lam ∧ (∀ i, lam i + η i = C) ∧
        (∀ i, η i * ψ i = 0) ∧ ∀ i, lam i * (‖φ (ξ i) - ρ‖ ^ 2 - R2 - ψ i) = 0 := by rfl

/-- Exact equivalence between `IsSVCKKT` and `Optimization.IsSVDDKKT` with `η i = C - lam i`. -/
theorem isSVCKKT_iff_isSVDDKKT {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ} :
    IsSVCKKT φ ξ C R2 ρ ψ lam η ↔
      Optimization.IsSVDDKKT φ ξ C R2 ρ ψ lam ∧ ∀ i, η i = C - lam i := by
  rw [isSVCKKT_iff, Optimization.isSVDDKKT_iff, isSVCPrimalFeasible_iff_svdd,
    Optimization.isSVDDDualFeasible_iff]
  constructor
  · rintro ⟨hp, hlam0, hη0, hsum, hρ, hdual, hηψ, hslack⟩
    have hη_eq : ∀ i, η i = C - lam i := fun i ↦ by linarith [hdual i]
    refine ⟨⟨hp, ⟨fun i ↦ ⟨hlam0 i, ?_⟩, hsum⟩, hρ, fun i ↦ ?_, fun i ↦ ?_⟩, hη_eq⟩
    · linarith [hη0 i, hdual i]
    · rw [← hη_eq i]; exact hηψ i
    · have := hslack i; linarith
  · rintro ⟨⟨hp, ⟨hbox, hsum⟩, hρ, hup, hsp⟩, hη_eq⟩
    refine ⟨hp, fun i ↦ (hbox i).1, fun i ↦ ?_, hsum, hρ, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · linarith [hη_eq i, (hbox i).2]
    · linarith [hη_eq i]
    · rw [hη_eq i]; exact hup i
    · have := hsp i; linarith

end SoftSVCKKT

section SoftSVCInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Stationarity eliminates `(R2, ρ, ψ, η)` from `svcLagrangian`, reducing it to
`Optimization.svddDualObj K lam`. -/
theorem svcLagrangian_eq_svddDualObj_of_stationarity {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : ∀ i j, K i j = ⟪φ (ξ i), φ (ξ j)⟫_ℝ)
    (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) (hsum : ∑ i, lam i = 1)
    (hρ : ρ = Optimization.svddDualCenter φ ξ lam) (hdual : ∀ i, lam i + η i = C) :
    svcLagrangian φ ξ C R2 ρ ψ lam η = Optimization.svddDualObj K lam := by
  rw [svcLagrangian_eq_weighted_dist_sq_of_stationarity φ ξ C R2 ρ ψ lam η hsum hdual, hρ,
    ← Optimization.svddDualObj_eq_weighted_dist_sq hK hsum]

/-- Stationarity reduces `svcLagrangian` to `-svcDualMinObj K lam`. -/
theorem svcLagrangian_eq_neg_svcDualMinObj_of_stationarity {N : ℕ}
    (φ : EuclideanSpace ℝ (Fin 2) → H) (ξ : Fin N → EuclideanSpace ℝ (Fin 2))
    {K : Matrix (Fin N) (Fin N) ℝ} (hK : ∀ i j, K i j = ⟪φ (ξ i), φ (ξ j)⟫_ℝ)
    (C R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ) (hsum : ∑ i, lam i = 1)
    (hρ : ρ = Optimization.svddDualCenter φ ξ lam) (hdual : ∀ i, lam i + η i = C) :
    svcLagrangian φ ξ C R2 ρ ψ lam η = -svcDualMinObj K lam := by
  rw [svcLagrangian_eq_svddDualObj_of_stationarity φ ξ hK C R2 ρ ψ lam η hsum hρ hdual,
    svcDualMinObj_eq_neg_svddDualObj, neg_neg]

/-- Existence of a soft-margin SVC KKT tuple with `0 ≤ R2` whenever `0 < N` and `1 ≤ N * C`. -/
theorem exists_svc_kkt {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℝ (Fin 2) → H)
    (ξ : Fin N → EuclideanSpace ℝ (Fin 2)) {C : ℝ} (hNC : 1 ≤ (N : ℝ) * C) :
    ∃ (R2 : ℝ) (ρ : H) (ψ lam η : Fin N → ℝ), 0 ≤ R2 ∧ IsSVCKKT φ ξ C R2 ρ ψ lam η := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hNC' : 1 ≤ (Fintype.card (Fin N) : ℝ) * C := by simpa using hNC
  obtain ⟨R2, ρ, ψ, lam, hR2, hkkt⟩ := Optimization.exists_nonneg_isSVDDKKT_of_nonempty φ ξ hNC'
  exact ⟨R2, ρ, ψ, lam, fun i ↦ C - lam i, hR2,
    isSVCKKT_iff_isSVDDKKT.mpr ⟨hkkt, fun _ ↦ rfl⟩⟩

/-- Sound interior KKT implication: `‖φ (ξ i) - ρ‖ ^ 2 < R2` forces `lam i = 0`, `η i = C`. -/
theorem IsSVCKKT.interior_eq {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η) {i : Fin N} (hlt : ‖φ (ξ i) - ρ‖ ^ 2 < R2) :
    lam i = 0 ∧ η i = C := by
  obtain ⟨hsvdd, hη⟩ := isSVCKKT_iff_isSVDDKKT.mp hkkt
  have h0 := (hsvdd.eq_zero_of_sq_norm_lt hlt).1
  exact ⟨h0, by rw [hη i, h0, sub_zero]⟩

/-- Sound boundary KKT implication: `0 < lam i ∧ lam i < C` forces `‖φ (ξ i) - ρ‖ ^ 2 = R2` and
`0 < η i ∧ η i < C`. -/
theorem IsSVCKKT.boundary_eq {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η) {i : Fin N} (hlo : 0 < lam i) (hhi : lam i < C) :
    ‖φ (ξ i) - ρ‖ ^ 2 = R2 ∧ 0 < η i ∧ η i < C := by
  obtain ⟨hsvdd, hη⟩ := isSVCKKT_iff_isSVDDKKT.mp hkkt
  have hbd := hsvdd.boundary_eq_of_mem_svddBoundarySupportSet
    (Optimization.mem_svddBoundarySupportSet_iff.mpr ⟨hlo, hhi⟩)
  exact ⟨hbd.2, by linarith [hη i], by linarith [hη i]⟩

/-- Sound outlier KKT implication: `R2 < ‖φ (ξ i) - ρ‖ ^ 2` forces `lam i = C`, `η i = 0`. -/
theorem IsSVCKKT.outlier_eq {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η) {i : Fin N} (hgt : R2 < ‖φ (ξ i) - ρ‖ ^ 2) :
    lam i = C ∧ η i = 0 := by
  obtain ⟨hsvdd, hη⟩ := isSVCKKT_iff_isSVDDKKT.mp hkkt
  have hlam := (hsvdd.pos_and_eq_of_mem_svddOutlierSet
    (Optimization.mem_svddOutlierSet_iff.mpr hgt)).2
  exact ⟨hlam, by rw [hη i, hlam, sub_self]⟩

/-- Outlier fraction upper bound `(svcOutlierSet φ ξ R2 ρ).card * C ≤ 1`. -/
theorem svcOutlierSet_card_mul_le_one {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η) :
    ((svcOutlierSet φ ξ R2 ρ).card : ℝ) * C ≤ 1 := by
  rw [svcOutlierSet_def]
  exact (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.card_svddOutlierSet_mul_le_one

/-- Strict outlier fraction upper bound `(svcOutlierSet φ ξ R2 ρ).card * C < 1` when
`svcBoundarySet C lam` is nonempty. -/
theorem svcOutlierSet_card_mul_lt_one_of_boundary_nonempty {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ} (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η)
    (hne : (svcBoundarySet C lam).Nonempty) :
    ((svcOutlierSet φ ξ R2 ρ).card : ℝ) * C < 1 := by
  rw [svcOutlierSet_def]
  rw [svcBoundarySet_def] at hne
  exact (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.card_svddOutlierSet_mul_lt_one_of_boundary_nonempty hne

/-- Under `C = (ε * N)⁻¹`, the number of SVC outliers is at most `ε * N`. -/
theorem svcOutlierSet_card_le_mul_eps {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 ε : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η) (hC : C = (ε * (N : ℝ))⁻¹) :
    ((svcOutlierSet φ ξ R2 ρ).card : ℝ) ≤ ε * (N : ℝ) := by
  rw [svcOutlierSet_def]
  simpa using (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.card_svddOutlierSet_le_mul (by simpa using hC)

/-- Under `C = (ε * N)⁻¹`, at least `(1 - ε) * N` sample points are SVC inliers. -/
theorem svcInlierSet_card_ge_one_sub_mul {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 ε : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η) (hC : C = (ε * (N : ℝ))⁻¹) :
    (1 - ε) * (N : ℝ) ≤ ((svcInlierSet φ ξ R2 ρ).card : ℝ) := by
  rw [svcInlierSet_def]
  simpa using (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.one_sub_mul_le_card_svddInlierSet
    (by simpa using hC)

/-- Exact kernel formula for `R2` at any boundary support vector `l ∈ svcBoundarySet C lam`. -/
theorem svc_radius_sq_eq_kernel {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η) {K : Matrix (Fin N) (Fin N) ℝ}
    (hK : ∀ i j, K i j = ⟪φ (ξ i), φ (ξ j)⟫_ℝ) {l : Fin N} (hl : l ∈ svcBoundarySet C lam) :
    R2 = K l l - 2 * ∑ i, lam i * K l i + ∑ i, ∑ j, lam i * lam j * K i j := by
  rw [svcBoundarySet_def] at hl
  exact (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.radius_sq_eq_of_mem_svddBoundarySupportSet hK hl

/-- Kernel representation of `svcUncertaintySet` relative to a boundary support vector `l`. -/
theorem mem_svcUncertaintySet_iff_kernel {N : ℕ} {φ : EuclideanSpace ℝ (Fin 2) → H}
    {ξ : Fin N → EuclideanSpace ℝ (Fin 2)} {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ}
    (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η)
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ) {l : Fin N} (hl : l ∈ svcBoundarySet C lam)
    (g : EuclideanSpace ℝ (Fin 2)) :
    g ∈ svcUncertaintySet φ R2 ρ ↔
      k g g - 2 * ∑ i ∈ svcSupportSet lam, lam i * k g (ξ i) ≤
        k (ξ l) (ξ l) - 2 * ∑ i ∈ svcSupportSet lam, lam i * k (ξ l) (ξ i) := by
  rw [mem_svcUncertaintySet_iff, svcSupportSet_def]
  rw [svcBoundarySet_def] at hl
  exact (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.sq_norm_sub_le_iff_kernel hk hl g

/-- Constant-diagonal kernel representation of `svcUncertaintySet` at a boundary support vector
`l ∈ svcBoundarySet C lam`. -/
theorem mem_svcUncertaintySet_iff_kernel_of_const_diag {N : ℕ}
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {C R2 : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ} (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η)
    {k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hk : ∀ u v, k u v = ⟪φ u, φ v⟫_ℝ) {κ₀ : ℝ} (hdiag : ∀ w, k w w = κ₀)
    {l : Fin N} (hl : l ∈ svcBoundarySet C lam) (g : EuclideanSpace ℝ (Fin 2)) :
    g ∈ svcUncertaintySet φ R2 ρ ↔
      ∑ i ∈ svcSupportSet lam, lam i * k (ξ l) (ξ i) ≤
        ∑ i ∈ svcSupportSet lam, lam i * k g (ξ i) := by
  rw [mem_svcUncertaintySet_iff, svcSupportSet_def]
  rw [svcBoundarySet_def] at hl
  exact (isSVCKKT_iff_isSVDDKKT.mp hkkt).1.sq_norm_sub_le_iff_kernel_of_const_diag hk hdiag hl g

/-- Empirical `(1 - ε)`-coverage of `svcUncertaintySet` when `0 < N` and `C = (ε * N)⁻¹`. -/
theorem svcUncertaintySet_empirical_rate_ge {N : ℕ} (hN : 0 < N)
    {φ : EuclideanSpace ℝ (Fin 2) → H} {ξ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {C R2 ε : ℝ} {ρ : H} {ψ lam η : Fin N → ℝ} (hkkt : IsSVCKKT φ ξ C R2 ρ ψ lam η)
    (hC : C = (ε * (N : ℝ))⁻¹) :
    1 - ε ≤ ((Finset.univ.filter fun i ↦ ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2).card : ℝ) / (N : ℝ) := by
  have heq : (Finset.univ.filter fun i ↦ ‖φ (ξ i) - ρ‖ ^ 2 ≤ R2) = svcInlierSet φ ξ R2 ρ := by
    ext i; simp
  rw [heq, le_div_iff₀ (Nat.cast_pos.mpr hN)]
  exact svcInlierSet_card_ge_one_sub_mul hkkt hC

end SoftSVCInner

private lemma fin3_circle_hardSVDDKKT :
    let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![!₂[-1, 0], !₂[1, 0], !₂[0, 1]]
    let R2 : ℝ := 1
    let ρ : EuclideanSpace ℝ (Fin 2) := 0
    let lam : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
    Function.Injective ξ ∧ 0 < R2 ∧ Optimization.IsHardSVDDKKT id ξ R2 ρ lam ∧
      ‖id (ξ 2) - ρ‖ ^ 2 = R2 ∧ lam 2 = 0 := by
  intro ξ R2 ρ lam
  have hinj : Function.Injective ξ := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [ξ] at h0
  have hnorm : ∀ i : Fin 3, ‖id (ξ i) - ρ‖ ^ 2 = 1 := fun i ↦ by
    rw [id_eq, sub_zero, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    fin_cases i <;> simp [ξ]
  have hρ : ρ = Optimization.svddDualCenter id ξ lam := by
    rw [Optimization.svddDualCenter_apply, Fin.sum_univ_three]
    ext k; fin_cases k <;> simp [ρ, ξ, lam]
  have hkkt : Optimization.IsHardSVDDKKT id ξ R2 ρ lam := by
    rw [Optimization.isHardSVDDKKT_iff, Optimization.isHardSVDDPrimalFeasible_iff,
      Optimization.isHardSVDDDualFeasible_iff]
    refine ⟨fun i ↦ (hnorm i).le, ⟨fun i ↦ ?_, ?_⟩, hρ, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [lam]
    · rw [Fin.sum_univ_three]; norm_num [lam]
    · rw [hnorm i]; ring
  exact ⟨hinj, by norm_num [R2], hkkt, hnorm 2, by simp [lam]⟩

/-- Counterexample refuting the reverse boundary arrow: on three distinct points of the unit
circle, KKT holds with `‖φ (ξ 2) - ρ‖ ^ 2 = R2` while `lam 2 = 0` and `η 2 = C`. -/
theorem exists_svc_kkt_boundary_zero_multiplier :
    ∃ (ξ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ)
      (ρ : EuclideanSpace ℝ (Fin 2)) (ψ lam η : Fin 3 → ℝ),
      Function.Injective ξ ∧ 0 < C ∧ 0 < R2 ∧ IsSVCKKT id ξ C R2 ρ ψ lam η ∧
      ‖id (ξ 2) - ρ‖ ^ 2 = R2 ∧ lam 2 = 0 ∧ η 2 = C := by
  obtain ⟨hinj, hR2, hkkt, hnorm2, hlam2⟩ := fin3_circle_hardSVDDKKT
  exact ⟨_, 1, _, _, 0, _, fun i ↦ 1 - ![1 / 2, 1 / 2, 0] i, hinj, one_pos, hR2,
    isSVCKKT_iff_isSVDDKKT.mpr ⟨hkkt.isSVDDKKT_of_one_le le_rfl, fun _ ↦ rfl⟩,
    hnorm2, hlam2, by norm_num [hlam2]⟩

/-- Sharpness witness refuting strict `>` in Eq. (38) when `svcBoundarySet C lam = ∅`: all three
samples are outliers with `n_out * C = 1`. -/
theorem exists_svc_kkt_boundary_empty_equality_witness :
    ∃ (ξ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (C R2 : ℝ)
      (ρ : EuclideanSpace ℝ (Fin 2)) (ψ lam η : Fin 3 → ℝ),
      0 < C ∧ 0 < R2 ∧ IsSVCKKT id ξ C R2 ρ ψ lam η ∧
      svcBoundarySet C lam = ∅ ∧ svcOutlierSet id ξ R2 ρ = Finset.univ ∧
      ((svcOutlierSet id ξ R2 ρ).card : ℝ) * C = 1 := by
  obtain ⟨ξ, C, R2, ρ, ψ, lam, hC, hR2, hsvdd, hbd, hout, heq⟩ :=
    Optimization.exists_svdd_kkt_boundary_empty_sharpness_witness_fin3
  refine ⟨ξ, C, R2, ρ, ψ, lam, fun i ↦ C - lam i, hC, hR2,
    isSVCKKT_iff_isSVDDKKT.mpr ⟨hsvdd, fun _ ↦ rfl⟩, ?_, ?_, ?_⟩
  · simpa [svcBoundarySet_def] using hbd
  · simpa [svcOutlierSet_def] using hout
  · simpa [svcOutlierSet_def] using heq

end SoftSVC

end Papers.arxiv_2105_08324

end
