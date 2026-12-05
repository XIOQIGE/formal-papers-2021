module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ge Yan, Sharanjeet Kaur, Jeffery W. Banks,
   Jason E. Hicken, "Entropy-stable discontinuous Galerkin difference methods for hyperbolic
   conservation laws", arXiv:2103.03826 (v1), https://arxiv.org/abs/2103.03826. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_03826.BasisProlongation

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.BoundedVariation.Hyperplane
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Concrete 2D Triangular Tessellation and Non-Vacuity of Theorems 1 and 2

Constructs a genuine 4-triangle unstructured-style tessellation of the unit square
$\Omega = (0, 1)^2$ along its two diagonals, proves exactness of degree-$2p$ ($p = 1$, 3-node
edge-midpoint) quadrature on every element, generates the element stencils $N_k$ via
`graphStencilFinset`, proves centroid Vandermonde unisolvency and full rank of the stacked
prolongation matrix $[\mathsf{P}_0^\top, \dots, \mathsf{P}_3^\top]$, and instantiates Theorems 1
and 2 unconditionally over $\Omega = (0, 1)^2$.

## Main declarations

- `Papers.«arxiv-2103.03826».unitSquare`, `isFinitePerimeterDomain_unitSquare`,
  `squareTriElem`, `isFinitePerimeterDomain_squareTriElem`, `pairwise_aedisjoint_squareTriElem`,
  `iUnion_squareTriElem_ae_eq_unitSquare`.
- `Papers.«arxiv-2103.03826».squareTriCentroids`, `squareTriQuadNodes`, `squareTriQuadWeights`,
  `isExactMvQuadrature_squareTri`.
- `Papers.«arxiv-2103.03826».monomialBasis2D1`, `squareDualGraph`, `squareStencil`,
  `graphStencilFinset_squareDualGraph`, `isUnit_gram_squareTri`,
  `rank_stackedProlongationTranspose_squareTri`.
- `Papers.«arxiv-2103.03826».squareTri_sbp_exists`, `squareTri_thm1_advection_equiv`,
  `squareTri_thm2_dgd_isMultidimSBP`, `dgdMassMatrix_squareTri_offDiag_ne_zero`.

## Source correspondence

- `template.tex` (`arXiv:2103.03826v1`):
  `\label{sec:basis}`, `\label{thm:DGD_SBP_equiv}`, `\label{thm:DGD_operators}`,
  `\label{sec:results}` (`template.tex:145-197, 314-316, 392-472, 704-712, 840`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_03826

open Bornology MeasureTheory NumericalAnalysis.SummationByParts Set TauCeti
open scoped ENNReal Matrix RealInnerProductSpace

/-! ### 1. Unit Square and 4-Triangle Diagonal Tessellation -/

/-- Outward unit normals of `unitSquare = (0, 1)^2`. -/
def squareNormal : Fin 4 → EuclideanSpace ℝ (Fin 2)
  | 0 => -EuclideanSpace.single 0 1
  | 1 => -EuclideanSpace.single 1 1
  | 2 => EuclideanSpace.single 0 1
  | 3 => EuclideanSpace.single 1 1

/-- Half-space thresholds corresponding to `squareNormal`. -/
def squareThreshold : Fin 4 → ℝ | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 1

private lemma norm_squareNormal (i : Fin 4) : ‖squareNormal i‖ = 1 := by
  fin_cases i <;> simp [squareNormal]

/-- Open unit square $(0, 1)^2$ in `EuclideanSpace ℝ (Fin 2)`. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.openPolyhedron squareNormal squareThreshold

theorem unitSquare_def :
    unitSquare = TauCeti.openPolyhedron squareNormal squareThreshold := by rfl

@[simp, grind =] theorem mem_unitSquare_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ unitSquare ↔ 0 < x 0 ∧ 0 < x 1 ∧ x 0 < 1 ∧ x 1 < 1 := by
  rw [unitSquare_def, TauCeti.mem_openPolyhedron_iff]
  have h0 : ⟪x, squareNormal 0⟫ < squareThreshold 0 ↔ 0 < x 0 := by
    simp [squareNormal, squareThreshold, EuclideanSpace.inner_single_right]
  have h1 : ⟪x, squareNormal 1⟫ < squareThreshold 1 ↔ 0 < x 1 := by
    simp [squareNormal, squareThreshold, EuclideanSpace.inner_single_right]
  have h2 : ⟪x, squareNormal 2⟫ < squareThreshold 2 ↔ x 0 < 1 := by
    simp [squareNormal, squareThreshold, EuclideanSpace.inner_single_right]
  have h3 : ⟪x, squareNormal 3⟫ < squareThreshold 3 ↔ x 1 < 1 := by
    simp [squareNormal, squareThreshold, EuclideanSpace.inner_single_right]
  refine ⟨fun h ↦ ⟨h0.1 (h 0), h1.1 (h 1), h2.1 (h 2), h3.1 (h 3)⟩, fun ⟨a, b, c, d⟩ i ↦ ?_⟩
  fin_cases i <;> [exact h0.2 a; exact h1.2 b; exact h2.2 c; exact h3.2 d]

theorem isBounded_unitSquare : Bornology.IsBounded unitSquare := by
  refine isBounded_iff_forall_norm_le.2 ⟨2, fun x hx ↦ ?_⟩
  rw [mem_unitSquare_iff] at hx
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_two).1 ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; nlinarith [hx.1, hx.2.1, hx.2.2]

theorem isFinitePerimeterDomain_unitSquare : IsFinitePerimeterDomain unitSquare :=
  isFinitePerimeterDomain_openPolyhedron norm_squareNormal squareThreshold isBounded_unitSquare

theorem interior_unitSquare_nonempty : (interior unitSquare).Nonempty := by
  rw [unitSquare_def, (TauCeti.isOpen_openPolyhedron squareNormal squareThreshold).interior_eq,
    ← unitSquare_def]
  exact ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by rw [mem_unitSquare_iff]; norm_num⟩

/-- Linear $90^\circ$ counterclockwise rotation $(u, v) \mapsto (-v, u)$ on $\mathbb{R}^2$. -/
def rot90Lin : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![-x 1, x 0]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_neg]
  invFun y := WithLp.toLp 2 ![y 1, -y 0]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp; ring

/-- Affine $90^\circ$ counterclockwise rotation $(x_0, x_1) \mapsto (1 - x_1, x_0)$ around
$(1/2, 1/2)$. -/
def rot90 : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (rot90Lin.toAffineIsometryEquiv).trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]))

/-- Iterated $90^\circ$ rotation `rot90^k` for `k : Fin 4`. -/
def rotPow : Fin 4 → (EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
  | 0 => AffineIsometryEquiv.refl ℝ _
  | 1 => rot90
  | 2 => rot90.trans rot90
  | 3 => (rot90.trans rot90).trans rot90

@[simp] theorem rot90_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rot90 x = WithLp.toLp 2 ![1 - x 1, x 0] := by
  ext i; fin_cases i <;> simp [rot90, rot90Lin, sub_eq_add_neg, add_comm]

@[simp] theorem rotPow_zero_apply (x : EuclideanSpace ℝ (Fin 2)) : rotPow 0 x = x := by rfl

@[simp] theorem rotPow_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotPow 1 x = WithLp.toLp 2 ![1 - x 1, x 0] := rot90_apply x

@[simp] theorem rotPow_two_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotPow 2 x = WithLp.toLp 2 ![1 - x 0, 1 - x 1] := by
  ext i; fin_cases i <;> simp [rotPow]

@[simp] theorem rotPow_three_apply (x : EuclideanSpace ℝ (Fin 2)) :
    rotPow 3 x = WithLp.toLp 2 ![x 1, 1 - x 0] := by
  ext i; fin_cases i <;> simp [rotPow]

@[simp] theorem rotPow_symm_zero_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (rotPow 0).symm x = x := by rfl

@[simp] theorem rotPow_symm_one_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (rotPow 1).symm x = WithLp.toLp 2 ![x 1, 1 - x 0] := by
  rw [(rotPow 1).symm_apply_eq]; ext i; fin_cases i <;> simp

@[simp] theorem rotPow_symm_two_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (rotPow 2).symm x = WithLp.toLp 2 ![1 - x 0, 1 - x 1] := by
  rw [(rotPow 2).symm_apply_eq]; ext i; fin_cases i <;> simp

@[simp] theorem rotPow_symm_three_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (rotPow 3).symm x = WithLp.toLp 2 ![1 - x 1, x 0] := by
  rw [(rotPow 3).symm_apply_eq]; ext i; fin_cases i <;> simp

private def triNormal₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => -EuclideanSpace.single 1 1
  | 1 => (1 / Real.sqrt 2) • (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)
  | 2 => (1 / Real.sqrt 2) • (-EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1)

private def triThreshold₀ : Fin 3 → ℝ | 0 => 0 | 1 => 1 / Real.sqrt 2 | 2 => 0

private lemma norm_triNormal₀ (i : Fin 3) : ‖triNormal₀ i‖ = 1 := by
  fin_cases i
  · simp [triNormal₀]
  · dsimp [triNormal₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1‖ =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [EuclideanSpace.single]; norm_num
    rw [hnorm, one_div_mul_cancel (Real.sqrt_ne_zero'.2 zero_lt_two)]
  · dsimp [triNormal₀]; rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hnorm : ‖-EuclideanSpace.single (0 : Fin 2) (1 : ℝ) + EuclideanSpace.single 1 1‖ =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [EuclideanSpace.single]; norm_num
    rw [hnorm, one_div_mul_cancel (Real.sqrt_ne_zero'.2 zero_lt_two)]

/-- Outward unit normals for triangle `k : Fin 4` obtained by rotating `triNormal₀`. -/
def triNormal (k : Fin 4) (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  (rotPow k).linearIsometryEquiv (triNormal₀ i)

/-- Half-space thresholds for triangle `k : Fin 4`. -/
def triThreshold (k : Fin 4) (i : Fin 3) : ℝ :=
  triThreshold₀ i + ⟪rotPow k 0, triNormal k i⟫

private lemma triNormal_zero (i : Fin 3) : triNormal 0 i = triNormal₀ i := rfl

private lemma triThreshold_zero (i : Fin 3) : triThreshold 0 i = triThreshold₀ i := by
  simp [triThreshold, rotPow]

theorem norm_triNormal (k : Fin 4) (i : Fin 3) : ‖triNormal k i‖ = 1 := by
  rw [triNormal, LinearIsometryEquiv.norm_map, norm_triNormal₀]

/-- Four-triangle partition `squareTriElem k` of `unitSquare = (0, 1)^2` cut along the two
diagonals $x = y$ and $x + y = 1$. -/
def squareTriElem (k : Fin 4) : Set (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.openPolyhedron (triNormal k) (triThreshold k)

theorem squareTriElem_def (k : Fin 4) :
    squareTriElem k = TauCeti.openPolyhedron (triNormal k) (triThreshold k) := by rfl

private lemma mem_squareTriElem_zero_raw {x : EuclideanSpace ℝ (Fin 2)} :
    (∀ i : Fin 3, ⟪x, triNormal₀ i⟫ < triThreshold₀ i) ↔
      0 < x 1 ∧ x 0 + x 1 < 1 ∧ x 1 < x 0 := by
  have hsqrt : 0 < 1 / Real.sqrt 2 := one_div_pos.2 (Real.sqrt_pos.2 zero_lt_two)
  have h0 : ⟪x, triNormal₀ 0⟫ < triThreshold₀ 0 ↔ 0 < x 1 := by
    simp [triNormal₀, triThreshold₀, EuclideanSpace.inner_single_right]
  have h1 : ⟪x, triNormal₀ 1⟫ < triThreshold₀ 1 ↔ x 0 + x 1 < 1 := by
    simp only [triNormal₀, triThreshold₀, real_inner_smul_right, inner_add_right,
      EuclideanSpace.inner_single_right, one_mul, show (starRingEnd ℝ) (x 0) = x 0 from rfl,
      show (starRingEnd ℝ) (x 1) = x 1 from rfl]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  have h2 : ⟪x, triNormal₀ 2⟫ < triThreshold₀ 2 ↔ x 1 < x 0 := by
    simp only [triNormal₀, triThreshold₀, real_inner_smul_right, inner_add_right, inner_neg_right,
      EuclideanSpace.inner_single_right, one_mul, show (starRingEnd ℝ) (x 0) = x 0 from rfl,
      show (starRingEnd ℝ) (x 1) = x 1 from rfl]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩
  refine ⟨fun h ↦ ⟨h0.1 (h 0), h1.1 (h 1), h2.1 (h 2)⟩, fun ⟨a, b, c⟩ i ↦ ?_⟩
  fin_cases i <;> [exact h0.2 a; exact h1.2 b; exact h2.2 c]

theorem mem_squareTriElem_symm_iff (k : Fin 4) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareTriElem k ↔ (rotPow k).symm x ∈ squareTriElem 0 := by
  let f := rotPow k
  have hx_eq : x - f 0 = f.linearIsometryEquiv (f.symm x) := by
    have hmap : f (f.symm x) = f.linearIsometryEquiv (f.symm x) +ᵥ f 0 := by
      simpa using f.map_vadd (0 : EuclideanSpace ℝ (Fin 2)) (f.symm x)
    rw [AffineIsometryEquiv.apply_symm_apply] at hmap
    exact (eq_sub_of_add_eq hmap.symm).symm
  have hiff : ∀ i : Fin 3, ⟪x, triNormal k i⟫ < triThreshold k i ↔
      ⟪f.symm x, triNormal₀ i⟫ < triThreshold₀ i := fun i ↦ by
    rw [triThreshold, ← sub_lt_iff_lt_add, ← inner_sub_left, hx_eq, triNormal,
      LinearIsometryEquiv.inner_map_map]
  have h0 : f.symm x ∈ squareTriElem 0 ↔ ∀ i, ⟪f.symm x, triNormal₀ i⟫ < triThreshold₀ i := by
    rw [squareTriElem_def, TauCeti.mem_openPolyhedron_iff]
    refine forall_congr' fun i ↦ ?_; rw [triNormal_zero, triThreshold_zero]
  rw [squareTriElem_def, TauCeti.mem_openPolyhedron_iff, h0]
  exact forall_congr' hiff

@[simp, grind =] theorem mem_squareTriElem_zero_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareTriElem 0 ↔ 0 < x 1 ∧ x 0 + x 1 < 1 ∧ x 1 < x 0 := by
  rw [mem_squareTriElem_symm_iff 0 x, rotPow_symm_zero_apply, squareTriElem_def,
    TauCeti.mem_openPolyhedron_iff]
  simp_rw [triNormal_zero, triThreshold_zero]
  exact mem_squareTriElem_zero_raw

@[simp, grind =] theorem mem_squareTriElem_one_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareTriElem 1 ↔ x 0 < 1 ∧ x 1 < x 0 ∧ 1 < x 0 + x 1 := by
  rw [mem_squareTriElem_symm_iff 1 x, mem_squareTriElem_zero_iff, rotPow_symm_one_apply]
  have h0 : (WithLp.toLp 2 ![x 1, 1 - x 0]) 0 = x 1 := rfl
  have h1 : (WithLp.toLp 2 ![x 1, 1 - x 0]) 1 = 1 - x 0 := rfl
  rw [h0, h1]; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

@[simp, grind =] theorem mem_squareTriElem_two_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareTriElem 2 ↔ x 1 < 1 ∧ 1 < x 0 + x 1 ∧ x 0 < x 1 := by
  rw [mem_squareTriElem_symm_iff 2 x, mem_squareTriElem_zero_iff, rotPow_symm_two_apply]
  have h0 : (WithLp.toLp 2 ![1 - x 0, 1 - x 1]) 0 = 1 - x 0 := rfl
  have h1 : (WithLp.toLp 2 ![1 - x 0, 1 - x 1]) 1 = 1 - x 1 := rfl
  rw [h0, h1]; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

@[simp, grind =] theorem mem_squareTriElem_three_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ squareTriElem 3 ↔ 0 < x 0 ∧ x 0 < x 1 ∧ x 0 + x 1 < 1 := by
  rw [mem_squareTriElem_symm_iff 3 x, mem_squareTriElem_zero_iff, rotPow_symm_three_apply]
  have h0 : (WithLp.toLp 2 ![1 - x 1, x 0]) 0 = 1 - x 1 := rfl
  have h1 : (WithLp.toLp 2 ![1 - x 1, x 0]) 1 = x 0 := rfl
  rw [h0, h1]; exact ⟨fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨a, b, c⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩

theorem squareTriElem_subset_unitSquare (k : Fin 4) : squareTriElem k ⊆ unitSquare := by
  intro x hx; rw [mem_unitSquare_iff]
  fin_cases k <;> dsimp at hx
  · rw [mem_squareTriElem_zero_iff] at hx; exact ⟨by linarith, hx.1, by linarith, by linarith⟩
  · rw [mem_squareTriElem_one_iff] at hx; exact ⟨by linarith, by linarith, hx.1, by linarith⟩
  · rw [mem_squareTriElem_two_iff] at hx; exact ⟨by linarith, by linarith, by linarith, hx.1⟩
  · rw [mem_squareTriElem_three_iff] at hx; exact ⟨hx.1, by linarith, by linarith, by linarith⟩

theorem isFinitePerimeterDomain_squareTriElem (k : Fin 4) :
    IsFinitePerimeterDomain (squareTriElem k) :=
  isFinitePerimeterDomain_openPolyhedron (norm_triNormal k) (triThreshold k)
    (isBounded_unitSquare.subset (squareTriElem_subset_unitSquare k))

theorem interior_squareTriElem_nonempty (k : Fin 4) :
    (interior (squareTriElem k)).Nonempty := by
  rw [squareTriElem_def, (TauCeti.isOpen_openPolyhedron (triNormal k) (triThreshold k)).interior_eq,
    ← squareTriElem_def]
  refine ⟨rotPow k (WithLp.toLp 2 ![1 / 2, 1 / 6]), ?_⟩
  rw [mem_squareTriElem_symm_iff, AffineIsometryEquiv.symm_apply_apply, mem_squareTriElem_zero_iff]
  norm_num

theorem pairwise_aedisjoint_squareTriElem :
    Pairwise (Function.onFun (AEDisjoint volume) squareTriElem) := by
  intro j k hjk
  refine Disjoint.aedisjoint (Set.disjoint_left.mpr fun x hxj hxk ↦ ?_)
  fin_cases j <;> fin_cases k <;> dsimp at hxj hxk ⊢
  all_goals
    first
    | exact hjk rfl
    | (simp only [mem_squareTriElem_zero_iff, mem_squareTriElem_one_iff,
         mem_squareTriElem_two_iff, mem_squareTriElem_three_iff] at hxj hxk
       linarith)

theorem iUnion_squareTriElem_ae_eq_unitSquare :
    (⋃ k : Fin 4, squareTriElem k) =ᵐ[volume] unitSquare := by
  let ν₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 - EuclideanSpace.single 1 1
  let ν₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  have hν₁ : ν₁ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [ν₁, EuclideanSpace.single] at h0
  have hν₂ : ν₂ ≠ 0 := fun h ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    simp [ν₂, EuclideanSpace.single] at h0
  have hz₁ : volume {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν₁⟫ = 0} = 0 :=
    Measure.addHaar_setOf_inner_eq volume hν₁ 0
  have hz₂ : volume {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν₂⟫ = 1} = 0 :=
    Measure.addHaar_setOf_inner_eq volume hν₂ 1
  have hsub_ex : (unitSquare \ ⋃ k : Fin 4, squareTriElem k) ⊆
      {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν₁⟫ = 0} ∪
        {x : EuclideanSpace ℝ (Fin 2) | ⟪x, ν₂⟫ = 1} := by
    intro x ⟨hx_sq, hx_not⟩
    rw [mem_unitSquare_iff] at hx_sq
    rw [mem_iUnion, not_exists] at hx_not
    have h0 := hx_not 0; have h1 := hx_not 1; have h2 := hx_not 2; have h3 := hx_not 3
    rw [mem_squareTriElem_zero_iff] at h0; rw [mem_squareTriElem_one_iff] at h1
    rw [mem_squareTriElem_two_iff] at h2; rw [mem_squareTriElem_three_iff] at h3
    by_cases hxy : x 0 = x 1
    · left; simp [ν₁, inner_sub_right, EuclideanSpace.inner_single_right, hxy]
    · right
      have hs : x 0 + x 1 = 1 := by
        rcases lt_or_gt_of_ne hxy with hlt | hgt
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt1 | hgt1
          · exact h3 ⟨hx_sq.1, hlt, hlt1⟩
          · exact h2 ⟨hx_sq.2.2.2, hgt1, hlt⟩
        · by_contra hne
          rcases lt_or_gt_of_ne hne with hlt1 | hgt1
          · exact h0 ⟨hx_sq.2.1, hlt1, hgt⟩
          · exact h1 ⟨hx_sq.2.2.1, hgt, hgt1⟩
      simp [ν₂, inner_add_right, EuclideanSpace.inner_single_right, hs]
  have hnull : volume (unitSquare \ ⋃ k : Fin 4, squareTriElem k) = 0 :=
    measure_mono_null hsub_ex (measure_union_null hz₁ hz₂)
  exact MeasureTheory.ae_eq_set.2
    ⟨by rw [Set.sdiff_eq_empty.2 (Set.iUnion_subset squareTriElem_subset_unitSquare),
          measure_empty],
      hnull⟩

/-! ### 2. Exact Degree-2 Quadrature on the 4-Triangle Partition -/

/-- Element centroids $\tilde{\bm{x}}_k$ of the 4-triangle mesh on $(0, 1)^2$. -/
def squareTriCentroids (k : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  rotPow k (WithLp.toLp 2 ![1 / 2, 1 / 6])

theorem squareTriCentroids_def (k : Fin 4) :
    squareTriCentroids k = rotPow k (WithLp.toLp 2 ![1 / 2, 1 / 6]) := by rfl

theorem squareTriCentroids_eq (k : Fin 4) :
    squareTriCentroids k = match k with
      | 0 => WithLp.toLp 2 ![1 / 2, 1 / 6]
      | 1 => WithLp.toLp 2 ![5 / 6, 1 / 2]
      | 2 => WithLp.toLp 2 ![1 / 2, 5 / 6]
      | 3 => WithLp.toLp 2 ![1 / 6, 1 / 2] := by
  fin_cases k <;> simp [squareTriCentroids_def] <;> norm_num

theorem squareTriCentroids_mem_elem (k : Fin 4) :
    squareTriCentroids k ∈ squareTriElem k := by
  rw [squareTriCentroids, mem_squareTriElem_symm_iff, AffineIsometryEquiv.symm_apply_apply,
    mem_squareTriElem_zero_iff]
  norm_num

theorem squareTriCentroids_mem_closure (k : Fin 4) :
    squareTriCentroids k ∈ closure unitSquare :=
  subset_closure (squareTriElem_subset_unitSquare k (squareTriCentroids_mem_elem k))

private def squareTriNodes₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![1 / 2, 0]
  | 1 => WithLp.toLp 2 ![3 / 4, 1 / 4]
  | 2 => WithLp.toLp 2 ![1 / 4, 1 / 4]

/-- Three edge-midpoint quadrature nodes on triangle `k : Fin 4` (exact for degree $2p = 2$). -/
def squareTriQuadNodes (k : Fin 4) (q : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  rotPow k (squareTriNodes₀ q)

/-- Uniform positive edge-midpoint quadrature weights $1 / 12 = |\Omega_k| / 3$ on
`squareTriElem k`. -/
def squareTriQuadWeights : Fin 4 → Fin 3 → ℝ := fun _ _ ↦ 1 / 12

@[simp] theorem squareTriQuadWeights_apply (k : Fin 4) (q : Fin 3) :
    squareTriQuadWeights k q = 1 / 12 := by rfl

private lemma squareTriNodes₀_mem_closure (q : Fin 3) :
    squareTriNodes₀ q ∈ closure (squareTriElem 0) := by
  have hseq : ∀ n : ℕ, ∃ y ∈ squareTriElem 0, ‖y - squareTriNodes₀ q‖ < 1 / ((n : ℝ) + 1) := by
    intro n
    let δ : ℝ := 1 / (8 * ((n : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    have hδ8 : δ ≤ 1 / 8 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hpow : (5 / 4 : ℝ) * δ ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by
      have h8 : δ = (1 / 8) * (1 / ((n : ℝ) + 1)) := by
        dsimp [δ]; rw [div_mul_div_comm, one_mul]
      have hpos : 0 < (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
      rw [h8, mul_pow]; nlinarith
    have hlt_norm : ∀ (y z : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
        ‖y - z‖ ^ 2 = r → r < (1 / ((n : ℝ) + 1)) ^ 2 → ‖y - z‖ < 1 / ((n : ℝ) + 1) := by
      intro y z r hy hr
      rwa [← Real.sqrt_sq (norm_nonneg _), Real.sqrt_lt' (by positivity), hy]
    fin_cases q
    · refine ⟨WithLp.toLp 2 ![1 / 2, δ], ?_, hlt_norm _ _ (δ ^ 2) ?_ (by nlinarith [sq_nonneg δ])⟩
      · rw [mem_squareTriElem_zero_iff]
        change 0 < δ ∧ 1 / 2 + δ < 1 ∧ δ < 1 / 2
        exact ⟨hδ, by linarith, by linarith⟩
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change (1 / 2 - 1 / 2 : ℝ) ^ 2 + (δ - 0) ^ 2 = δ ^ 2; ring
    · refine ⟨WithLp.toLp 2 ![3 / 4 - δ, 1 / 4 - δ / 2], ?_,
        hlt_norm _ _ ((5 / 4 : ℝ) * δ ^ 2) ?_ hpow⟩
      · rw [mem_squareTriElem_zero_iff]
        change 0 < 1 / 4 - δ / 2 ∧ (3 / 4 - δ) + (1 / 4 - δ / 2) < 1 ∧
          1 / 4 - δ / 2 < 3 / 4 - δ
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change ((3 / 4 - δ) - 3 / 4 : ℝ) ^ 2 + ((1 / 4 - δ / 2) - 1 / 4) ^ 2 =
          (5 / 4 : ℝ) * δ ^ 2
        ring
    · refine ⟨WithLp.toLp 2 ![1 / 4 + δ, 1 / 4 - δ / 2], ?_,
        hlt_norm _ _ ((5 / 4 : ℝ) * δ ^ 2) ?_ hpow⟩
      · rw [mem_squareTriElem_zero_iff]
        change 0 < 1 / 4 - δ / 2 ∧ (1 / 4 + δ) + (1 / 4 - δ / 2) < 1 ∧
          1 / 4 - δ / 2 < 1 / 4 + δ
        exact ⟨by linarith, by linarith, by linarith⟩
      · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        change ((1 / 4 + δ) - 1 / 4 : ℝ) ^ 2 + ((1 / 4 - δ / 2) - 1 / 4) ^ 2 =
          (5 / 4 : ℝ) * δ ^ 2
        ring
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨y, hy, hyd⟩ := hseq n
  exact ⟨y, hy, by rw [dist_comm, dist_eq_norm]; exact hyd.trans hn⟩

theorem squareTriQuadNodes_mem_closure (k : Fin 4) (q : Fin 3) :
    squareTriQuadNodes k q ∈ closure (squareTriElem k) := by
  have hpre : (rotPow k) ⁻¹' squareTriElem k = squareTriElem 0 := by
    ext x; rw [Set.mem_preimage, mem_squareTriElem_symm_iff, AffineIsometryEquiv.symm_apply_apply]
  have hcl : (rotPow k).toHomeomorph '' closure (squareTriElem 0) =
      closure ((rotPow k).toHomeomorph '' squareTriElem 0) :=
    (rotPow k).toHomeomorph.image_closure _
  have him : (rotPow k).toHomeomorph '' squareTriElem 0 = squareTriElem k := by
    ext x; simp only [Set.mem_image]
    refine ⟨?_, fun hx ↦ ⟨(rotPow k).symm x, (mem_squareTriElem_symm_iff k x).1 hx,
      AffineIsometryEquiv.apply_symm_apply _ _⟩⟩
    rintro ⟨y, hy, rfl⟩; exact (mem_squareTriElem_symm_iff k _).2 (by simpa using hy)
  rw [him] at hcl
  rw [← hcl]; exact ⟨squareTriNodes₀ q, squareTriNodes₀_mem_closure q, rfl⟩

private lemma setIntegral_squareTriElem_zero (f : ℝ → ℝ → ℝ)
    (hf : Continuous fun z : ℝ × ℝ ↦ f z.1 z.2) :
    ∫ x in squareTriElem 0, f (x 0) (x 1) =
      ∫ y in (0 : ℝ)..(1 / 2), ∫ x in y..(1 - y), f x y := by
  let e1 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ := e1.trans (MeasurableEquiv.prodComm)
  have he_mp : MeasurePreserving e volume (volume.prod volume) :=
    (Measure.measurePreserving_swap (μ := volume) (ν := volume)).comp
      ((volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)))
  let T : Set (ℝ × ℝ) := {z : ℝ × ℝ | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 + z.1 < 1}
  have hpre : e ⁻¹' T = squareTriElem 0 := by
    ext x; change (0 < x 1 ∧ x 1 < x 0 ∧ x 0 + x 1 < 1) ↔ x ∈ squareTriElem 0
    rw [mem_squareTriElem_zero_iff]; tauto
  have hset : ∫ x in squareTriElem 0, f (x 0) (x 1) =
      ∫ z in T, f z.2 z.1 ∂(volume.prod volume) := by
    rw [← hpre, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding]
    rfl
  have hT_meas : MeasurableSet T := by
    have : T = {z : ℝ × ℝ | 0 < z.1} ∩ {z : ℝ × ℝ | z.1 < z.2} ∩
        {z : ℝ × ℝ | z.2 + z.1 < 1} := by ext z; simp [T, and_assoc]
    rw [this]; exact ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)).inter
      (measurableSet_lt (measurable_snd.add measurable_fst) measurable_const)
  have hT_bdd : IsBounded T := isBounded_iff_forall_norm_le.2 ⟨2, fun z hz ↦ by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2.1, hz.2.2]⟩)
      (abs_le.2 ⟨by linarith [hz.1, hz.2.1], by linarith [hz.1, hz.2.2]⟩)⟩
  have hf_swap : Continuous fun z : ℝ × ℝ ↦ f z.2 z.1 :=
    hf.comp (continuous_snd.prodMk continuous_fst)
  have hT_int : IntegrableOn (fun z : ℝ × ℝ ↦ f z.2 z.1) T (volume.prod volume) :=
    (hf_swap.continuousOn.integrableOn_compact hT_bdd.isCompact_closure).mono_set subset_closure
  rw [hset, ← integral_indicator hT_meas, integral_prod _ (hT_int.integrable_indicator hT_meas)]
  have hslice : ∀ y : ℝ, (∫ x : ℝ, T.indicator (fun z : ℝ × ℝ ↦ f z.2 z.1) (y, x)) =
      (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun y ↦ ∫ x in y..(1 - y), f x y) y := fun y ↦ by
    by_cases hy : y ∈ Set.Ioo (0 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem hy, intervalIntegral.integral_of_le (by linarith [hy.2])]
      have hsub : (fun x : ℝ ↦ T.indicator (fun z : ℝ × ℝ ↦ f z.2 z.1) (y, x)) =
          (Set.Ioo y (1 - y)).indicator (fun x ↦ f x y) := by
        ext x; simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Set.mem_Ioo]
        split_ifs with h1 h2 h2 <;> [rfl; exact absurd ⟨h1.2.1, by linarith [h1.2.2]⟩ h2;
          exact absurd ⟨hy.1, h2.1, by linarith [h2.2]⟩ h1; rfl]
      rw [hsub, integral_indicator measurableSet_Ioo, integral_Ioc_eq_integral_Ioo]
    · rw [Set.indicator_of_notMem hy]
      have h0 : (fun x : ℝ ↦ T.indicator (fun z : ℝ × ℝ ↦ f z.2 z.1) (y, x)) = 0 := by
        ext x; simp only [Set.indicator_apply, T, Set.mem_ofPred_eq, Pi.zero_apply]
        split_ifs with h1
        · exact absurd ⟨h1.1, by linarith [h1.2.1, h1.2.2]⟩ hy
        · rfl
      rw [h0]; simp
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

private lemma integral_squareTriElem_zero_monomial {a b : ℕ} (hab : a + b ≤ 2) :
    (∑ q : Fin 3, (1 / 12 : ℝ) * (squareTriNodes₀ q 0 ^ a * squareTriNodes₀ q 1 ^ b)) =
      ∫ x in squareTriElem 0, (x 0 ^ a * x 1 ^ b) := by
  have hf_cont : Continuous fun z : ℝ × ℝ ↦ z.1 ^ a * z.2 ^ b := by fun_prop
  rw [setIntegral_squareTriElem_zero (fun x y ↦ x ^ a * y ^ b) hf_cont]
  have hinner : ∀ y : ℝ, (∫ x in y..(1 - y), x ^ a * y ^ b) =
      (((1 - y) ^ (a + 1) - y ^ (a + 1)) / ((a : ℝ) + 1)) * y ^ b := fun y ↦ by
    have hmul : (∫ x in y..(1 - y), x ^ a * y ^ b) =
        (∫ x in y..(1 - y), x ^ a) * y ^ b := intervalIntegral.integral_mul_const _ _
    rw [hmul]
    congr 1
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ (a + 1) / ((a : ℝ) + 1)) (fun x _ ↦ ?_)
      ((continuous_pow a).intervalIntegrable y (1 - y))).trans (sub_div _ _ _).symm
    have hd := (hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)
    refine hd.congr_deriv ?_
    have hne : (a : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [hne]
  simp_rw [hinner]
  have h_eval : ∀ (F : ℝ → ℝ) (f : ℝ → ℝ), Continuous f →
      (∀ y, HasDerivAt F (f y) y) → (∫ y in (0 : ℝ)..(1 / 2), f y) = F (1 / 2) - F 0 :=
    fun F f hcf hF ↦ intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hF y)
      (hcf.intervalIntegrable 0 (1 / 2))
  have ha2 : a ≤ 2 := by omega
  have hb2 : b ≤ 2 := by omega
  interval_cases a <;> interval_cases b <;> try omega
  · rw [h_eval (fun y ↦ y - y ^ 2) _ (by fun_prop) (fun y ↦ by
      simpa [sub_mul] using ((hasDerivAt_id y).fun_sub (hasDerivAt_pow 2 y)).congr_deriv (by ring))]
    norm_num [Fin.sum_univ_three, squareTriNodes₀]
  · rw [h_eval (fun y ↦ y ^ 2 / 2 - 2 * y ^ 3 / 3) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_pow 2 y).div_const 2).fun_sub
        (((hasDerivAt_pow 3 y).const_mul 2).div_const 3)).congr_deriv (by ring))]
    norm_num [Fin.sum_univ_three, squareTriNodes₀]
  · rw [h_eval (fun y ↦ y ^ 3 / 3 - y ^ 4 / 2) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_pow 3 y).div_const 3).fun_sub
        ((hasDerivAt_pow 4 y).div_const 2)).congr_deriv (by ring))]
    norm_num [Fin.sum_univ_three, squareTriNodes₀]
  · rw [h_eval (fun y ↦ y / 2 - y ^ 2 / 2) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_id y).div_const 2).fun_sub
        ((hasDerivAt_pow 2 y).div_const 2)).congr_deriv (by ring))]
    norm_num [Fin.sum_univ_three, squareTriNodes₀]
  · rw [h_eval (fun y ↦ y ^ 2 / 4 - y ^ 3 / 3) _ (by fun_prop) (fun y ↦
      (((hasDerivAt_pow 2 y).div_const 4).fun_sub
        ((hasDerivAt_pow 3 y).div_const 3)).congr_deriv (by ring))]
    norm_num [Fin.sum_univ_three, squareTriNodes₀]
  · rw [h_eval (fun y ↦ -((1 - y) ^ 4) / 12 - y ^ 4 / 12) _ (by fun_prop) (fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) y := by
        simpa using (hasDerivAt_const y (1 : ℝ)).fun_sub (hasDerivAt_id y)
      exact (((((h1.pow 4).neg).div_const 12).fun_sub
        ((hasDerivAt_pow 4 y).div_const 12))).congr_deriv (by ring))]
    norm_num [Fin.sum_univ_three, squareTriNodes₀]

private lemma isExactMvQuadrature_squareTri_zero :
    IsExactMvQuadrature (squareTriElem 0) (squareTriQuadNodes 0) (squareTriQuadWeights 0) 2 := by
  refine ⟨fun q ↦ by simpa [squareTriQuadNodes] using squareTriNodes₀_mem_closure q,
    fun _ ↦ by norm_num [squareTriQuadWeights], fun P hP ↦ ?_⟩
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, hs_deg, rfl⟩ := hs
    have hdeg : s 0 + s 1 ≤ 2 := by
      have hd : s.degree ≤ 2 := by simpa [Set.mem_ofPred_eq] using hs_deg
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    have heval : ∀ x : EuclideanSpace ℝ (Fin 2),
        evalMvPoly (MvPolynomial.monomial s (1 : ℝ)) x = x 0 ^ s 0 * x 1 ^ s 1 := fun x ↦ by
      rw [evalMvPoly_def, MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (by simp),
        Fin.prod_univ_two]
    simp_rw [heval]
    simpa [squareTriQuadNodes, squareTriQuadWeights] using integral_squareTriElem_zero_monomial hdeg
  | zero => simp
  | add f g _ _ hf hg =>
    simp only [evalMvPoly_add, mul_add, Finset.sum_add_distrib]
    have hbdd := (isFinitePerimeterDomain_squareTriElem 0).isBounded
    have hint_f : IntegrableOn (evalMvPoly f) (squareTriElem 0) :=
      ((contDiff_evalMvPoly f).continuous.continuousOn.integrableOn_compact
        hbdd.isCompact_closure).mono_set subset_closure
    have hint_g : IntegrableOn (evalMvPoly g) (squareTriElem 0) :=
      ((contDiff_evalMvPoly g).continuous.continuousOn.integrableOn_compact
        hbdd.isCompact_closure).mono_set subset_closure
    rw [hf, hg, ← integral_add hint_f hint_g]
  | smul r f _ hf =>
    have hlhs : ∑ q : Fin 3,
          squareTriQuadWeights 0 q * evalMvPoly (r • f) (squareTriQuadNodes 0 q) =
        r * ∑ q : Fin 3, squareTriQuadWeights 0 q * evalMvPoly f (squareTriQuadNodes 0 q) := by
      simp only [evalMvPoly_smul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlhs, hf]; simp only [evalMvPoly_smul, integral_const_mul]

private def rotCoordPoly : Fin 4 → Fin 2 → MvPolynomial (Fin 2) ℝ
  | 0 => ![MvPolynomial.X 0, MvPolynomial.X 1]
  | 1 => ![1 - MvPolynomial.X 1, MvPolynomial.X 0]
  | 2 => ![1 - MvPolynomial.X 0, 1 - MvPolynomial.X 1]
  | 3 => ![MvPolynomial.X 1, 1 - MvPolynomial.X 0]

private def rotPoly (k : Fin 4) (P : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (rotCoordPoly k) P

private lemma evalMvPoly_rotPoly (k : Fin 4) (P : MvPolynomial (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    evalMvPoly (rotPoly k P) y = evalMvPoly P (rotPow k y) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rotPoly, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, evalMvPoly_C]
  | add p q hp hq =>
    rw [rotPoly, map_add, evalMvPoly_add, ← rotPoly, ← rotPoly, hp, hq, evalMvPoly_add]
  | mul_X p i hp =>
    rw [rotPoly, map_mul, evalMvPoly_mul, ← rotPoly, hp, evalMvPoly_mul, evalMvPoly_X]
    congr 1; fin_cases k <;> fin_cases i <;> simp [rotCoordPoly]

private lemma rotPoly_mem_restrictTotalDegree {d_deg : ℕ} (k : Fin 4) {P : MvPolynomial (Fin 2) ℝ}
    (hP : P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d_deg) :
    rotPoly k P ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d_deg := by
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hP
  induction hP using Submodule.span_induction with
  | mem _ hs =>
    obtain ⟨s, hs_deg, rfl⟩ := hs
    have hdeg : s 0 + s 1 ≤ d_deg := by
      have hd : s.degree ≤ d_deg := by simpa [Set.mem_ofPred_eq] using hs_deg
      rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    have hmon : MvPolynomial.monomial s (1 : ℝ) =
        MvPolynomial.X 0 ^ s 0 * MvPolynomial.X 1 ^ s 1 := by
      rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
        Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    have hrot_deg : ∀ i : Fin 2, (rotCoordPoly k i).totalDegree ≤ 1 := fun i ↦ by
      fin_cases k <;> fin_cases i <;> simp only [rotCoordPoly]
      all_goals
        first
        | exact (MvPolynomial.totalDegree_X _).le
        | exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp)
            (MvPolynomial.totalDegree_X _).le)
    dsimp only
    rw [rotPoly, hmon, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.mem_restrictTotalDegree]
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add
      ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hrot_deg 0)))
      ((MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hrot_deg 1))) |>.trans
        (by nlinarith))
  | zero => simp [rotPoly]
  | add _ _ _ _ hp hq => simp only [rotPoly, map_add]; exact Submodule.add_mem _ hp hq
  | smul r _ _ hp => simp only [rotPoly, map_smul]; exact Submodule.smul_mem _ r hp

/-- Degree-$2p = 2$ exact positive-weight edge-midpoint quadrature on every triangle
`squareTriElem k`. -/
theorem isExactMvQuadrature_squareTri (k : Fin 4) :
    IsExactMvQuadrature (squareTriElem k) (squareTriQuadNodes k) (squareTriQuadWeights k)
      (2 * 1) := by
  refine ⟨squareTriQuadNodes_mem_closure k, fun _ ↦ by norm_num [squareTriQuadWeights],
    fun P hP ↦ ?_⟩
  have hpre : (rotPow k) ⁻¹' squareTriElem k = squareTriElem 0 := by
    ext y; rw [Set.mem_preimage, mem_squareTriElem_symm_iff, AffineIsometryEquiv.symm_apply_apply]
  have hint_eq : ∫ x in squareTriElem k, evalMvPoly P x =
      ∫ y in squareTriElem 0, evalMvPoly (rotPoly k P) y := by
    rw [← hpre, ← (AffineIsometryEquiv.measurePreserving (rotPow k)).setIntegral_preimage_emb
      (rotPow k).toHomeomorph.measurableEmbedding]
    exact setIntegral_congr_fun (hpre ▸ (isFinitePerimeterDomain_squareTriElem 0).measurableSet)
      fun y _ ↦ (evalMvPoly_rotPoly k P y).symm
  have hsum_eq : ∑ q : Fin 3, squareTriQuadWeights k q * evalMvPoly P (squareTriQuadNodes k q) =
      ∑ q : Fin 3,
        squareTriQuadWeights 0 q * evalMvPoly (rotPoly k P) (squareTriQuadNodes 0 q) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [squareTriQuadWeights, squareTriQuadWeights, squareTriQuadNodes, squareTriQuadNodes,
      rotPow_zero_apply, evalMvPoly_rotPoly]
  rw [hint_eq, hsum_eq]
  exact isExactMvQuadrature_squareTri_zero.exact
    (rotPoly_mem_restrictTotalDegree k (by simpa using hP))

/-! ### 3. $p = 1$ DGD Basis, Graph Stencils, Unisolvency, Rank, and Theorems 1 & 2 -/

private def fin2Deg1Equiv : Fin 3 ≃ {s : Fin 2 →₀ ℕ // s.degree ≤ 1} where
  toFun
    | 0 => ⟨0, by simp⟩
    | 1 => ⟨Finsupp.single 0 1, by rw [Finsupp.degree_single]⟩
    | 2 => ⟨Finsupp.single 1 1, by rw [Finsupp.degree_single]⟩
  invFun s := if s.1 0 = 1 then 1 else if s.1 1 = 1 then 2 else 0
  left_inv i := by fin_cases i <;> simp
  right_inv s := by
    have hdeg : s.1 0 + s.1 1 ≤ 1 := by
      have hd := s.2; rwa [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hd
    ext i
    by_cases h0 : s.1 0 = 1
    · have h1 : s.1 1 = 0 := by omega
      fin_cases i <;> simp [h0, h1]
    · by_cases h1 : s.1 1 = 1
      · have h0' : s.1 0 = 0 := by omega
        fin_cases i <;> simp [h0', h1]
      · have h0' : s.1 0 = 0 := by omega
        have h1' : s.1 1 = 0 := by omega
        fin_cases i <;> simp [h0', h1']

/-- Canonical 2D degree-$1$ monomial basis $\{1, x, y\}$ of
`MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1`. -/
def monomialBasis2D1 :
    Module.Basis (Fin 3) ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) :=
  (MvPolynomial.basisRestrictTotalDegree (Fin 2) ℝ 1).reindex fin2Deg1Equiv.symm

@[simp] theorem coe_monomialBasis2D1_zero :
    (monomialBasis2D1 0 : MvPolynomial (Fin 2) ℝ) = 1 := by
  simp [monomialBasis2D1, fin2Deg1Equiv]

@[simp] theorem coe_monomialBasis2D1_one :
    (monomialBasis2D1 1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.X 0 := by
  simp [monomialBasis2D1, fin2Deg1Equiv, MvPolynomial.X]

@[simp] theorem coe_monomialBasis2D1_two :
    (monomialBasis2D1 2 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.X 1 := by
  simp [monomialBasis2D1, fin2Deg1Equiv, MvPolynomial.X]

/-- Dual face-adjacency graph ($4$-cycle $0 - 1 - 2 - 3 - 0$) of the 4-triangle mesh
`squareTriElem`. -/
def squareDualGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromRel fun u v ↦
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)

@[simp] theorem squareDualGraph_adj (u v : Fin 4) :
    squareDualGraph.Adj u v ↔ u ≠ v ∧ (
      ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 0)) ∨
      ((v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 3) ∨ (v = 3 ∧ u = 0))) := by rfl

instance instDecidableRelSquareDualGraphAdj : DecidableRel squareDualGraph.Adj :=
  fun u v ↦ decidable_of_iff' _ (squareDualGraph_adj u v)

/-- Stencil map $\nu_k : \mathrm{Fin}\ 3 \to \mathrm{Fin}\ 4$ matching the $p = 1$ ($n_p = 3$)
face-neighbor graph stencil of each triangle `k : Fin 4`. -/
def squareStencil : Fin 4 → Fin 3 → Fin 4
  | 0 => ![0, 1, 3]
  | 1 => ![1, 2, 0]
  | 2 => ![2, 3, 1]
  | 3 => ![3, 0, 2]

theorem squareStencil_eq (k : Fin 4) :
    squareStencil k = match k with
      | 0 => ![0, 1, 3]
      | 1 => ![1, 2, 0]
      | 2 => ![2, 3, 1]
      | 3 => ![3, 0, 2] := by
  fin_cases k <;> rfl

@[simp] theorem squareStencil_zero (k : Fin 4) : squareStencil k 0 = k := by
  fin_cases k <;> rfl

theorem injective_squareStencil (k : Fin 4) : Function.Injective (squareStencil k) := by
  intro i j hij; fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all [squareStencil]

theorem graphStencilFinset_squareDualGraph (k : Fin 4) :
    graphStencilFinset squareDualGraph 3 k = Finset.image (squareStencil k) Finset.univ := by
  have h0 : ∀ j : Fin 4, (stencilIter squareDualGraph j 0).card < 3 := fun j ↦ by simp
  have h1 : ∀ j : Fin 4,
      stencilIter squareDualGraph j 1 = Finset.image (squareStencil j) Finset.univ := fun j ↦ by
    rw [stencilIter_succ, stencilIter_zero]
    ext u; fin_cases j <;> fin_cases u
    all_goals
      simp only [Finset.singleton_union, Finset.mem_insert, mem_faceNeighbors_iff,
        Finset.mem_singleton, squareDualGraph_adj, squareStencil, Finset.mem_image,
        Finset.mem_univ, true_and]
      decide
  have hcard : ∀ j : Fin 4, 3 ≤ (stencilIter squareDualGraph j 1).card := fun j ↦ by
    rw [h1 j, Finset.card_image_of_injective _ (injective_squareStencil j), Finset.card_fin]
  rw [graphStencilFinset_eq_first_ge squareDualGraph (j := 1) (hcard k)
    (fun i hi ↦ by interval_cases i; exact h0 k), h1 k]

private def centroidVInv : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![3 / 2, -1, 1 / 2; 0, 3 / 2, -3 / 2; -3, 3 / 2, 3 / 2]
  | 1 => !![-3 / 2, 1 / 2, 2; 3, -3 / 2, -3 / 2; 0, 3 / 2, -3 / 2]
  | 2 => !![-3 / 2, 2, 1 / 2; 0, -3 / 2, 3 / 2; 3, -3 / 2, -3 / 2]
  | 3 => !![3 / 2, 1 / 2, -1; -3, 3 / 2, 3 / 2; 0, -3 / 2, 3 / 2]

private lemma centroidVInv_mul_centroidVandermonde (k : Fin 4) :
    centroidVInv k *
      centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k) = 1 := by
  ext r s
  fin_cases k <;> fin_cases r <;> fin_cases s <;> dsimp <;>
    simp [centroidVInv, centroidVandermonde_apply, squareStencil, squareTriCentroids,
      Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- Invertibility of every $3 \times 3$ stencil centroid Vandermonde matrix $\tilde{\mathsf{V}}_k$
and its normal-equation Gram matrix $\tilde{\mathsf{V}}_k^\top \tilde{\mathsf{V}}_k$ on
`squareTriElem`. -/
theorem isUnit_gram_squareTri (k : Fin 4) :
    IsUnit (centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k)) ∧
    IsUnit ((centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k))ᵀ *
      centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k)) := by
  let V := centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k)
  have hd := congrArg Matrix.det (centroidVInv_mul_centroidVandermonde k)
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have hV : IsUnit V :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_dvd_one ⟨_, hd.symm.trans (mul_comm _ _)⟩)
  exact ⟨hV, (centroidVandermonde_mul_dgdCoeffMatrix (Equiv.refl (Fin 3)) hV).1⟩

/-- Full rank $\mathrm{rank}([\mathsf{P}_0^\top, \dots, \mathsf{P}_3^\top]) = 4$ of the stacked
prolongation matrices on the 4-triangle mesh. -/
theorem rank_stackedProlongationTranspose_squareTri :
    Matrix.rank (stackedProlongationTranspose fun k : Fin 4 ↦
      prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k)
        (squareTriQuadNodes k)) = 4 := by
  let P : Fin 4 → Matrix (Fin 3) (Fin 4) ℝ := fun k ↦
    prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) (squareTriQuadNodes k)
  have hinj : Function.Injective (stackedProlongationTranspose P).vecMul := by
    refine (injective_iff_map_eq_zero (stackedProlongationTranspose P).vecMulLinear).2 fun u hu ↦ ?_
    have hP0 : ∀ k : Fin 4, P k *ᵥ u = 0 := fun k ↦ by
      ext q
      have hkq := congr_fun hu ⟨k, q⟩
      simpa [Matrix.vecMul, dotProduct, stackedProlongationTranspose_apply, Matrix.mulVec,
        mul_comm] using hkq
    ext k
    have hVinj := mulVec_mvVandermonde_injective
      (isFinitePerimeterDomain_squareTriElem k).measurableSet
      (isFinitePerimeterDomain_squareTriElem k).isBounded
      (interior_squareTriElem_nonempty k) (isExactMvQuadrature_squareTri k) monomialBasis2D1
    have hP_fact : mvVandermonde monomialBasis2D1 (squareTriQuadNodes k) *ᵥ
        (dgdCoeffMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) *ᵥ
          (stencilExtract (squareStencil k) *ᵥ u)) = 0 := by
      have hk0 := hP0 k
      dsimp only [P] at hk0
      rwa [prolongationMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hk0
    have hC0 : dgdCoeffMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) *ᵥ
        (stencilExtract (squareStencil k) *ᵥ u) = 0 :=
      hVinj (by simpa only [Matrix.mulVec_zero] using hP_fact)
    have hVC := (centroidVandermonde_mul_dgdCoeffMatrix (Equiv.refl (Fin 3))
      (isUnit_gram_squareTri k).1).2
    have hZ0 : stencilExtract (squareStencil k) *ᵥ u = 0 := by
      have hm := congrArg
        (centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k) *ᵥ ·) hC0
      rwa [Matrix.mulVec_mulVec, hVC, Matrix.one_mulVec, Matrix.mulVec_zero] at hm
    have h0 := congr_fun hZ0 0
    rw [stencilExtract_mulVec_apply] at h0
    have hs0 : squareStencil k 0 = k := by fin_cases k <;> rfl
    rwa [hs0] at h0
  simpa using (Matrix.rank_eq_card_iff_vecMul_injective
    (B := stackedProlongationTranspose P)).mpr hinj

/-- Existence of diagonal-norm $p = 1$ multidimensional SBP operators on every triangle
`squareTriElem k` along direction `μ : Fin 2`. -/
theorem squareTri_sbp_exists (k : Fin 4) (μ : Fin 2) :
    ∃ Q S E D : Matrix (Fin 3) (Fin 3) ℝ,
      IsMultidimSBPOperator (squareTriElem k) 1 μ (squareTriQuadNodes k)
        (Matrix.diagonal (squareTriQuadWeights k)) Q S E D :=
  exists_diag_isMultidimSBPOperator_of_isExactMvQuadrature
    (isFinitePerimeterDomain_squareTriElem k) (interior_squareTriElem_nonempty k)
    (isExactMvQuadrature_squareTri k) μ

/-- Concrete joint instantiation of **Theorem 1** (`\label{thm:DGD_SBP_equiv}`) on the
4-triangle mesh with non-zero velocity $(\lambda_x, \lambda_y) = (1, 2)$ and time-varying
state $\tilde{\bm{u}}(\tau) = \tau \cdot [1, 2, 3, 4]^\top$. -/
theorem squareTri_thm1_advection_equiv :
    ∃ (Qx Sx Ex Dx Qy Sy Ey Dy : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ k, IsMultidimSBPOperator (squareTriElem k) 1 0 (squareTriQuadNodes k)
        (Matrix.diagonal (squareTriQuadWeights k)) (Qx k) (Sx k) (Ex k) (Dx k)) ∧
      (∀ k, IsMultidimSBPOperator (squareTriElem k) 1 1 (squareTriQuadNodes k)
        (Matrix.diagonal (squareTriQuadWeights k)) (Qy k) (Sy k) (Ey k) (Dy k)) ∧
      let utilde : ℝ → Fin 4 → ℝ := fun τ k ↦ τ * ((k : ℝ) + 1)
      let udot : Fin 4 → ℝ := fun k ↦ (k : ℝ) + 1
      ((∀ vtilde : Fin 4 → ℝ, sbpAdvectionWeakTerm2D
          (fun k ↦ Matrix.diagonal (squareTriQuadWeights k)) Qx Qy Ex Ey 1 2
          (fun k ↦ prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k)
            (squareTriQuadNodes k) *ᵥ utilde 1)
          (fun k ↦ deriv (fun τ ↦ prolongationMatrix monomialBasis2D1 squareTriCentroids
            (squareStencil k) (squareTriQuadNodes k) *ᵥ utilde τ) 1)
          (fun k ↦ prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k)
            (squareTriQuadNodes k) *ᵥ vtilde) = 0) ↔
        (∀ vtilde : Fin 4 → ℝ, dgdAdvectionWeakTerm2D
          (dgdMassMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil)
          (dgdStiffnessMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil 0)
          (dgdStiffnessMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil 1)
          (dgdBoundaryMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil 0)
          (dgdBoundaryMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil 1)
          1 2 (utilde 1) udot vtilde = 0)) := by
  choose Qx Sx Ex Dx hx using fun k ↦ squareTri_sbp_exists k 0
  choose Qy Sy Ey Dy hy using fun k ↦ squareTri_sbp_exists k 1
  refine ⟨Qx, Sx, Ex, Dx, Qy, Sy, Ey, Dy, hx, hy, ?_⟩
  dsimp only
  have hderiv : HasDerivAt (fun τ (k : Fin 4) ↦ τ * ((k : ℝ) + 1)) (fun k : Fin 4 ↦ (k : ℝ) + 1)
      1 := by
    rw [hasDerivAt_pi]; intro k
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const ((k : ℝ) + 1)
  exact (forall_sbpAdvectionWeakTerm2D_prolonged_hasDerivAt_iff monomialBasis2D1 squareTriCentroids
    squareStencil hx hy isExactMvQuadrature_squareTri 1 2 hderiv).2

/-- Concrete joint instantiation of **Theorem 2** (`\label{thm:DGD_operators}`) over
`unitSquare = (0, 1)^2` for both coordinate directions `μ = 0, 1`. -/
theorem squareTri_thm2_dgd_isMultidimSBP (μ : Fin 2) :
    IsMultidimSBPOperator unitSquare 1 μ squareTriCentroids
      (dgdMassMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil)
      (dgdStiffnessMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ)
      (dgdSkewMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ)
      (dgdBoundaryMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ)
      (dgdDerivMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil μ) :=
  isMultidimSBPOperator_dgdDerivMatrix squareTriElem unitSquare monomialBasis2D1
    squareTriCentroids squareStencil squareTriQuadNodes squareTriQuadWeights
    isFinitePerimeterDomain_squareTriElem interior_squareTriElem_nonempty
    isFinitePerimeterDomain_unitSquare pairwise_aedisjoint_squareTriElem
    iUnion_squareTriElem_ae_eq_unitSquare squareTriCentroids_mem_closure
    (fun k ↦ (isUnit_gram_squareTri k).2) isExactMvQuadrature_squareTri
    rank_stackedProlongationTranspose_squareTri μ

/-- Explicit entry matrix of the prolongation operator $\mathsf{P}_k$ on the 4-triangle mesh. -/
theorem prolongationMatrix_squareTri_explicit (k : Fin 4) :
    prolongationMatrix monomialBasis2D1 squareTriCentroids (squareStencil k)
        (squareTriQuadNodes k) =
      (match k with
      | 0 => !![3 / 2, -1 / 4, 0, -1 / 4; 3 / 4, 1 / 2, 0, -1 / 4; 3 / 4, -1 / 4, 0, 1 / 2]
      | 1 => !![-1 / 4, 3 / 2, -1 / 4, 0; -1 / 4, 3 / 4, 1 / 2, 0; 1 / 2, 3 / 4, -1 / 4, 0]
      | 2 => !![0, -1 / 4, 3 / 2, -1 / 4; 0, -1 / 4, 3 / 4, 1 / 2; 0, 1 / 2, 3 / 4, -1 / 4]
      | 3 => !![-1 / 4, 0, -1 / 4, 3 / 2; 1 / 2, 0, -1 / 4, 3 / 4; -1 / 4, 0, 1 / 2, 3 / 4]) := by
  have hC : dgdCoeffMatrix monomialBasis2D1 squareTriCentroids (squareStencil k) =
      centroidVInv k := by
    refine Eq.symm ((dgdCoeffMatrix_unique_of_mul_eq_one (Equiv.refl (Fin 3))
      (isUnit_gram_squareTri k).1 (centroidVInv k)).1 ?_)
    let V := centroidVandermonde monomialBasis2D1 squareTriCentroids (squareStencil k)
    have hVdet : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det _).1 (isUnit_gram_squareTri k).1
    have hleft := centroidVInv_mul_centroidVandermonde k
    have hCinv : centroidVInv k = V⁻¹ := by
      rw [← Matrix.mul_one (centroidVInv k), ← Matrix.mul_nonsing_inv V hVdet,
        ← Matrix.mul_assoc, hleft, Matrix.one_mul]
    rw [hCinv, Matrix.mul_nonsing_inv V hVdet]
  rw [prolongationMatrix_def, hC]
  ext q i
  fin_cases k <;> fin_cases q <;> fin_cases i <;> dsimp <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, mvVandermonde_apply,
      centroidVInv, stencilExtract_apply, squareStencil, squareTriQuadNodes, squareTriNodes₀] <;>
    norm_num

/-- Dense non-block-diagonal mass coupling $\tilde{\mathsf{H}}_{0,1} = -1/32 \ne 0$ on the
4-triangle mesh (`template.tex:314-316`). -/
theorem dgdMassMatrix_squareTri_offDiag_ne_zero :
    dgdMassMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil 0 1 = -1 / 32 ∧
      dgdMassMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil 0 1 ≠ 0 := by
  have hM := dgdMassMatrix_eq_sum_prolongation monomialBasis2D1 squareTriCentroids squareStencil
    isExactMvQuadrature_squareTri
  have heq : dgdMassMatrix squareTriElem monomialBasis2D1 squareTriCentroids squareStencil 0 1 =
      -1 / 32 := by
    rw [hM, Matrix.sum_apply, Fin.sum_univ_four]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      prolongationMatrix_squareTri_explicit, squareTriQuadWeights_apply, Fin.sum_univ_three]
    norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

end Papers.arxiv_2103_03826
