/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wu, Peng Chen, Omar Ghattas, "An
   efficient method for goal-oriented linear Bayesian optimal experimental design: Application
   to optimal sensor placement", arXiv:2102.06627, https://arxiv.org/abs/2102.06627. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Basic
public import TauCeti.Analysis.Matrix.PosSemidef.Basic

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Basic
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Topology.Instances.Matrix

/-!
# Randomized SVD Pipeline and Advection–Diffusion Model Setting

This module formalizes Appendix A (Algorithm A.1, lines 764–810)
and Section 4.1 (lines 603–639, together with the 9-sensor grid in
Section 4.2, line 644) of Wu, Chen, and Ghattas (`arXiv:2102.06627v2`):

1. **Randomized SVD algebraic pipeline (Appendix A, Algorithm A.1, lines 764–792)**:
   - Sketch product $\mathbf{Y} = \mathbf{H} \mathbf{\Omega}$, existence of an orthonormal range
     basis $\mathbf{Q}$ ($\mathbf{Q}^T \mathbf{Q} = \mathbf{I}$) whenever $\mathbf{Y}$ has
     injective column action, and Galerkin projection
     $\mathbf{B} = \mathbf{Q}^T \mathbf{H} \mathbf{Q}$ preserving symmetry and positive
     semidefiniteness.
   - Spectral truncation $\mathbf{U}_k = \mathbf{Q}\mathbf{Z}[1:k]$,
     $\mathbf{\Sigma}_k = \mathbf{\Sigma}[1:k, 1:k]$, and low-rank symmetric approximation
     $\hat{\mathbf{H}} = \mathbf{U}_k \mathbf{\Sigma}_k \mathbf{U}_k^T$, proving column
     orthonormality $\mathbf{U}_k^T \mathbf{U}_k = \mathbf{I}_k$ and positive semidefiniteness
     when $\mathbf{\Sigma} \ge 0$.
   - Operator application counts: $2(2l + k + p)$ forward applications $\mathbf{F}$,
     $2(l + k + p)$ adjoint applications $\mathbf{F}^*$, and $2(k + l + p)$ QoI and adjoint QoI
     applications $\mathbf{P}, \mathbf{P}^*$, together with the additive decomposition
     $2(2l + k + p) = 2(l + p) + 2(k + l)$.

2. **Contaminant transport domain, parameters, 9-sensor grid, and QoI strips
   (Section 4.1, lines 603–639, 644)**:
   - Open bounded domain $\mathcal{D} = (0, 1)^2 \setminus (\mathcal{B}_{\mathrm{left}} \cup
     \mathcal{B}_{\mathrm{right}})$ with rectangular building obstacles
     $[0.25, 0.5] \times [0.15, 0.4]$ and $[0.6, 0.75] \times [0.6, 0.85]$.
   - Steady-state Navier–Stokes Dirichlet boundary velocity data $\mathbf{g}$, physical and
     Matérn-like prior parameters ($k = 0.001$, $\mathrm{Re} = 50$, $T = 0.8$,
     $m_{\mathrm{pr}} = 0.25$, $\gamma = 1$, $\delta = 8$), and true initial concentration
     $m_{\mathrm{true}}(x) = \min(0.5, \exp(-100 \|x - (0.35, 0.7)\|^2))$ bounded in $[0, 0.5]$.
   - Candidate grid of $d = 9$ sensors $\{0.2, 0.55, 0.8\} \times \{0.25, 0.5, 0.75\} \subset
     \mathcal{D}$ and disjoint building-wall QoI observation strips of width $\delta = 0.02$.

## Main declarations

- `rsvdSketch`, `rsvd_exists_orthonormal_basis`, `rsvdProjectedMatrix`,
  `rsvdProjectedMatrix_isSymm`, `rsvdProjectedMatrix_posSemidef`, `rsvdApproxBasis`,
  `rsvdApproxEigvals`, `rsvdLowRankApprox`, `rsvdApproxBasis_orthonormal`,
  `rsvdLowRankApprox_posSemidef`, `rsvdForwardFCount`, `rsvdAdjointFCount`, `rsvdQoICount`,
  `rsvdForwardFCount_eq_decomp`.
- `leftBuilding`, `rightBuilding`, `contaminantDomain`, `contaminantDomain_isOpen`,
  `contaminantDomain_subset_unitSquare`, `contaminantDomain_isBounded`,
  `navierStokesBoundaryVelocity`, `trueInitialConcentration`,
  `trueInitialConcentration_nonneg`, `trueInitialConcentration_le_half`, `nineSensorGrid`,
  `nineSensorGrid_mem_contaminantDomain`, `leftWallQoIStrip`, `rightWallQoIStrip`,
  `bothWallsQoIStrip`, `disjoint_leftWallQoIStrip_rightWallQoIStrip`.

## Source correspondence

`paper.tex` (`arXiv:2102.06627v2`, Section 4.1 and Appendix A):
- Appendix A, Algorithm A.1, lines 764–790: `rsvdSketch`, `rsvd_exists_orthonormal_basis`,
  `rsvdProjectedMatrix`, `rsvdApproxBasis`, `rsvdApproxEigvals`, `rsvdLowRankApprox`,
  `rsvdApproxBasis_orthonormal`, `rsvdLowRankApprox_posSemidef`.
- Lines 791–792: `rsvdForwardFCount`, `rsvdAdjointFCount`, `rsvdQoICount`,
  `rsvdForwardFCount_eq_decomp`.
- Section 4.1, Equation (4.2), lines 614–639, 644: `leftBuilding`,
  `rightBuilding`, `contaminantDomain`, `navierStokesBoundaryVelocity`,
  `trueInitialConcentration`, `nineSensorGrid`, `leftWallQoIStrip`, `rightWallQoIStrip`,
  `bothWallsQoIStrip`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2102_06627

/-! ### 1. Randomized SVD Algebraic Pipeline and Operator Counts -/

section RandomizedSVD

/-- Randomized range-finder sketch matrix $\mathbf{Y} = \mathbf{H}\mathbf{\Omega}$ formed by
multiplying a symmetric operator $\mathbf{H}$ with a random test matrix $\mathbf{\Omega}$. -/
@[expose] def rsvdSketch {d m : Type*} [Fintype d]
    (H : Matrix d d ℝ) (Ω : Matrix d m ℝ) : Matrix d m ℝ :=
  H * Ω

/-- Unfolding lemma for `rsvdSketch`. -/
lemma rsvdSketch_def {d m : Type*} [Fintype d]
    (H : Matrix d d ℝ) (Ω : Matrix d m ℝ) :
    rsvdSketch H Ω = H * Ω :=
  rfl

/-- **Orthonormal range basis existence**: whenever the sketch matrix
$\mathbf{Y} = \mathbf{H}\mathbf{\Omega}$ has full column rank (injective Euclidean linear action),
there exists a column-orthonormal matrix $\mathbf{Q}$ ($\mathbf{Q}^T \mathbf{Q} = \mathbf{I}$)
whose column range equals the range of $\mathbf{Y}$. -/
theorem rsvd_exists_orthonormal_basis {d m : Type*} [Fintype d] [Fintype m] [DecidableEq m]
    (H : Matrix d d ℝ) (Ω : Matrix d m ℝ)
    (hY : Function.Injective (rsvdSketch H Ω).toEuclideanLin) :
    ∃ Q : Matrix d m ℝ, Qᵀ * Q = 1 ∧
      LinearMap.range (rsvdSketch H Ω).toEuclideanLin = LinearMap.range Q.toEuclideanLin := by
  classical
  set Y : Matrix d m ℝ := rsvdSketch H Ω
  set G : Matrix m m ℝ := Yᵀ * Y
  have hG_symm : G.IsHermitian := by
    simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self Y
  have hG_pd : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hG_symm fun x hx ↦ ?_
    let v : EuclideanSpace ℝ m := WithLp.toLp 2 x
    have hv : v ≠ 0 := fun hv0 ↦ hx (by simpa [v] using congrArg WithLp.ofLp hv0)
    have hYv : Y.toEuclideanLin v ≠ 0 := fun h0 ↦ hv (hY (h0.trans (map_zero _).symm))
    have hYx : Y *ᵥ x ≠ 0 := fun h0 ↦ hYv (by
      ext i
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, v] using congrFun h0 i)
    have hquad : star x ⬝ᵥ G *ᵥ x = ∑ i : d, (Y *ᵥ x) i ^ 2 := by
      have h1 : x ⬝ᵥ G *ᵥ x = (Y *ᵥ x) ⬝ᵥ (Y *ᵥ x) := by
        rw [show G = Yᵀ * Y from rfl, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]
      simpa only [star_trivial, dotProduct, sq] using h1
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hYx
    exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
  set S : Matrix m m ℝ := CFC.sqrt G
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)).isHermitian
  have hS_symm : Sᵀ = S := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.eq
  have hS_sq : S * S = G := CFC.sqrt_mul_sqrt_self G hG_pd.posSemidef.nonneg
  have hG_unit : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG_pd.isUnit
  rw [← hS_sq, Matrix.det_mul] at hG_unit
  have hS_unit : IsUnit S.det := isUnit_of_mul_isUnit_left hG_unit
  have hSl : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_unit
  have hSr : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_unit
  have hSinv_symm : S⁻¹ᵀ = S⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hS_symm]
  refine ⟨Y * S⁻¹, ?_, ?_⟩
  · calc (Y * S⁻¹)ᵀ * (Y * S⁻¹)
        = S⁻¹ᵀ * Yᵀ * (Y * S⁻¹) := by rw [Matrix.transpose_mul]
      _ = S⁻¹ * (Yᵀ * Y) * S⁻¹ := by rw [hSinv_symm]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * S) * S⁻¹ := by rw [show Yᵀ * Y = G from rfl, ← hS_sq]
      _ = (S⁻¹ * S) * (S * S⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSl, hSr, Matrix.mul_one]
  · ext z
    simp only [LinearMap.mem_range]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨S.toEuclideanLin x, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨S⁻¹.toEuclideanLin x, ?_⟩⟩
    · rw [← hx,
        show (Y * S⁻¹).toEuclideanLin (S.toEuclideanLin x) =
          ((Y * S⁻¹) * S).toEuclideanLin x by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same],
        Matrix.mul_assoc, hSl, Matrix.mul_one]
    · rw [← hx]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- Galerkin-projected matrix $\mathbf{B} = \mathbf{Q}^T \mathbf{H} \mathbf{Q}$ on the
column space of the orthonormal range basis $\mathbf{Q}$. -/
@[expose] def rsvdProjectedMatrix {d m : Type*} [Fintype d]
    (H : Matrix d d ℝ) (Q : Matrix d m ℝ) : Matrix m m ℝ :=
  Qᵀ * H * Q

/-- Unfolding lemma for `rsvdProjectedMatrix`. -/
lemma rsvdProjectedMatrix_def {d m : Type*} [Fintype d]
    (H : Matrix d d ℝ) (Q : Matrix d m ℝ) :
    rsvdProjectedMatrix H Q = Qᵀ * H * Q :=
  rfl

/-- Symmetry of the Galerkin-projected matrix $\mathbf{B} = \mathbf{Q}^T \mathbf{H} \mathbf{Q}$
whenever $\mathbf{H}$ is symmetric. -/
theorem rsvdProjectedMatrix_isSymm {d m : Type*} [Fintype d]
    {H : Matrix d d ℝ} (hH : H.IsSymm) (Q : Matrix d m ℝ) :
    (rsvdProjectedMatrix H Q).IsSymm := by
  ext i j
  simp only [rsvdProjectedMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hH.apply]
  ring

/-- Positive semidefiniteness of the Galerkin-projected matrix
$\mathbf{B} = \mathbf{Q}^T \mathbf{H} \mathbf{Q}$ whenever $\mathbf{H}$ is positive
semidefinite. -/
theorem rsvdProjectedMatrix_posSemidef {d m : Type*} [Fintype d] [Finite m]
    {H : Matrix d d ℝ} (hH : H.PosSemidef) (Q : Matrix d m ℝ) :
    (rsvdProjectedMatrix H Q).PosSemidef := by
  let _ := Fintype.ofFinite m
  rw [rsvdProjectedMatrix_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hH.conjTranspose_mul_mul_same Q

/-- Truncated Ritz basis $\mathbf{U}_k = \mathbf{Q} \mathbf{Z}[:, 1{:}k]$ obtained by lifting the
leading $k$ eigenvectors of $\mathbf{B}$ through $\mathbf{Q}$. -/
@[expose] def rsvdApproxBasis {d m : ℕ}
    (Q : Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ)
    (k : ℕ) (hk : k ≤ m) : Matrix (Fin d) (Fin k) ℝ :=
  Q * Z.submatrix id (Fin.castLE hk)

/-- Unfolding lemma for `rsvdApproxBasis`. -/
lemma rsvdApproxBasis_def {d m : ℕ}
    (Q : Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ)
    (k : ℕ) (hk : k ≤ m) :
    rsvdApproxBasis Q Z k hk = Q * Z.submatrix id (Fin.castLE hk) :=
  rfl

/-- Truncated diagonal eigenvalue matrix
$\mathbf{\Sigma}_k = \mathrm{diag}(\Sigma_1, \dots, \Sigma_k)$. -/
@[expose] def rsvdApproxEigvals {m : ℕ}
    (eigvals : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.diagonal fun i ↦ eigvals (Fin.castLE hk i)

/-- Unfolding lemma for `rsvdApproxEigvals`. -/
lemma rsvdApproxEigvals_def {m : ℕ}
    (eigvals : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    rsvdApproxEigvals eigvals k hk = Matrix.diagonal fun i ↦ eigvals (Fin.castLE hk i) :=
  rfl

/-- Low-rank randomized SVD symmetric approximation
$\hat{\mathbf{H}} = \mathbf{U}_k \mathbf{\Sigma}_k \mathbf{U}_k^T$. -/
@[expose] def rsvdLowRankApprox {d m : ℕ}
    (Q : Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ)
    (eigvals : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) : Matrix (Fin d) (Fin d) ℝ :=
  rsvdApproxBasis Q Z k hk * rsvdApproxEigvals eigvals k hk * (rsvdApproxBasis Q Z k hk)ᵀ

/-- Unfolding lemma for `rsvdLowRankApprox`. -/
lemma rsvdLowRankApprox_def {d m : ℕ}
    (Q : Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ)
    (eigvals : Fin m → ℝ) (k : ℕ) (hk : k ≤ m) :
    rsvdLowRankApprox Q Z eigvals k hk =
      rsvdApproxBasis Q Z k hk * rsvdApproxEigvals eigvals k hk * (rsvdApproxBasis Q Z k hk)ᵀ :=
  rfl

/-- **Column orthonormality of the truncated Ritz basis**: if $\mathbf{Q}^T \mathbf{Q} = \mathbf{I}$
and $\mathbf{Z}^T \mathbf{Z} = \mathbf{I}$, then $\mathbf{U}_k^T \mathbf{U}_k = \mathbf{I}_k$. -/
theorem rsvdApproxBasis_orthonormal {d m : ℕ}
    {Q : Matrix (Fin d) (Fin m) ℝ} {Z : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Qᵀ * Q = 1) (hZ : Zᵀ * Z = 1) (k : ℕ) (hk : k ≤ m) :
    (rsvdApproxBasis Q Z k hk)ᵀ * rsvdApproxBasis Q Z k hk = 1 := by
  let Zk : Matrix (Fin m) (Fin k) ℝ := Z.submatrix id (Fin.castLE hk)
  have hZk : Zkᵀ * Zk = 1 := by
    ext i j
    have hij := congrFun (congrFun hZ (Fin.castLE hk i)) (Fin.castLE hk j)
    simpa only [Zk, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply, (Fin.castLE_injective hk).eq_iff] using hij
  calc (rsvdApproxBasis Q Z k hk)ᵀ * rsvdApproxBasis Q Z k hk
      = (Q * Zk)ᵀ * (Q * Zk) := rfl
    _ = Zkᵀ * (Qᵀ * Q) * Zk := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Zkᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * Zk := by rw [hQ]
    _ = Zkᵀ * Zk := by rw [Matrix.mul_one]
    _ = 1 := hZk

/-- **Positive semidefiniteness of the randomized SVD low-rank approximation**: whenever the
Ritz values $\Sigma_i$ are nonnegative, $\hat{\mathbf{H}} = \mathbf{U}_k \mathbf{\Sigma}_k
\mathbf{U}_k^T$ is positive semidefinite. -/
theorem rsvdLowRankApprox_posSemidef {d m : ℕ}
    (Q : Matrix (Fin d) (Fin m) ℝ) (Z : Matrix (Fin m) (Fin m) ℝ)
    {eigvals : Fin m → ℝ} (heig : ∀ i, 0 ≤ eigvals i) (k : ℕ) (hk : k ≤ m) :
    (rsvdLowRankApprox Q Z eigvals k hk).PosSemidef := by
  have hdiag : (rsvdApproxEigvals eigvals k hk).PosSemidef :=
    Matrix.PosSemidef.diagonal fun i ↦ heig (Fin.castLE hk i)
  rw [rsvdLowRankApprox_def]
  have hconj := hdiag.conjTranspose_mul_mul_same (rsvdApproxBasis Q Z k hk)ᵀ
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using hconj

/-- Number of forward parameter-to-observable operator applications $\mathbf{F}$ required by the
two randomized SVD low-rank approximations for ranks $k, l$ and oversampling $p$:
$2(2l + k + p)$. -/
@[expose] def rsvdForwardFCount (k l p : ℕ) : ℕ :=
  2 * (2 * l + k + p)

/-- Number of adjoint parameter-to-observable operator applications $\mathbf{F}^*$ required by
the two randomized SVD low-rank approximations for ranks $k, l$ and oversampling $p$:
$2(l + k + p)$. -/
@[expose] def rsvdAdjointFCount (k l p : ℕ) : ℕ :=
  2 * (l + k + p)

/-- Number of prediction operator applications $\mathbf{P}$ (and equally of $\mathbf{P}^*$)
required by the two randomized SVD low-rank approximations for ranks $k, l$ and oversampling $p$:
$2(k + l + p)$. -/
@[expose] def rsvdQoICount (k l p : ℕ) : ℕ :=
  2 * (k + l + p)

/-- Additive decomposition of the forward operator count $2(2l + k + p)$ into the $2(l + p)$
evaluations from $\mathbf{H}_d$ in $\Delta\mathbf{H}_d = \mathbf{H}_d - \mathbf{H}_d^\rho$ plus
the $2(k + l)$ evaluations from $\mathbf{H}_d^\rho$. -/
theorem rsvdForwardFCount_eq_decomp (k l p : ℕ) :
    rsvdForwardFCount k l p = 2 * (l + p) + 2 * (k + l) := by
  simp only [rsvdForwardFCount]
  ring

/-- With an additional oversampling budget $2p$ when $\hat{\mathbf{H}}_d^\rho$ is evaluated on
$2(k + p)$ vectors separately from the $2(l + p)$ vectors of $\Delta\mathbf{H}_d$, the total
forward count splits as $2(l + p) + 2(k + l + p)$. -/
theorem rsvdForwardFCount_add_oversampling (k l p : ℕ) :
    rsvdForwardFCount k l p + 2 * p = 2 * (l + p) + 2 * (k + l + p) := by
  simp only [rsvdForwardFCount]
  ring

/-- Excess of forward $\mathbf{F}$ evaluations over adjoint $\mathbf{F}^*$ evaluations equals
$2l$, because $\mathbf{F}^* \mathbf{v}$ is shared between $\mathbf{H}_d \mathbf{v}$ and
$\mathbf{H}_d^\rho \mathbf{v}$ when applying $\Delta \mathbf{H}_d$. -/
theorem rsvdForwardFCount_eq_adjoint_add (k l p : ℕ) :
    rsvdForwardFCount k l p = rsvdAdjointFCount k l p + 2 * l := by
  simp only [rsvdForwardFCount, rsvdAdjointFCount]
  ring

/-- Adjoint $\mathbf{F}^*$ evaluation count equals the prediction operator $\mathbf{P}$
evaluation count $2(k + l + p)$. -/
theorem rsvdAdjointFCount_eq_qoiCount (k l p : ℕ) :
    rsvdAdjointFCount k l p = rsvdQoICount k l p := by
  simp only [rsvdAdjointFCount, rsvdQoICount]
  ring

end RandomizedSVD

/-! ### 2. Contaminant Transport Domain, Physical Setting, and 9-Sensor Grid -/

section ContaminantModelSetting

/-- Diffusion coefficient $k = 0.001$ in the advection–diffusion transport equation. -/
def diffusionCoeff : ℝ := 0.001

/-- Reynolds number $\mathrm{Re} = 50$ in the steady-state Navier–Stokes velocity equation. -/
def reynoldsNumber : ℝ := 50

/-- Final observation time $T = 0.8$ for sensor concentration measurements. -/
def observationTime : ℝ := 0.8

/-- Constant prior mean $m_{\mathrm{pr}} = 0.25$ for the initial concentration field. -/
def priorMeanValue : ℝ := 0.25

/-- Elliptic prior stiffness parameter $\gamma = 1$ in $\mathcal{A} = -\gamma \Delta + \delta I$. -/
def priorGamma : ℝ := 1

/-- Elliptic prior mass parameter $\delta = 8$ in $\mathcal{A} = -\gamma \Delta + \delta I$. -/
def priorDelta : ℝ := 8

/-- Left rectangular building obstacle $[0.25, 0.5] \times [0.15, 0.4] \subset [0, 1]^2$. -/
def leftBuilding : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0.25 : ℝ) 0.5 ∧ x 1 ∈ Set.Icc 0.15 0.4}

/-- Right rectangular building obstacle $[0.6, 0.75] \times [0.6, 0.85] \subset [0, 1]^2$. -/
def rightBuilding : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Icc (0.6 : ℝ) 0.75 ∧ x 1 ∈ Set.Icc 0.6 0.85}

/-- Spatial contaminant transport domain
$\mathcal{D} = (0, 1)^2 \setminus (\mathcal{B}_{\mathrm{left}} \cup \mathcal{B}_{\mathrm{right}})$,
formed by removing the two rectangular building blocks from the unit square. -/
def contaminantDomain : Set (Fin 2 → ℝ) :=
  {x | x 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ x 1 ∈ Set.Ioo 0 1} \ (leftBuilding ∪ rightBuilding)

/-- The left building block $[0.25, 0.5] \times [0.15, 0.4]$ is closed in $\mathbb{R}^2$. -/
theorem leftBuilding_isClosed : IsClosed leftBuilding :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_Icc.preimage (continuous_apply 1))

/-- The right building block $[0.6, 0.75] \times [0.6, 0.85]$ is closed in $\mathbb{R}^2$. -/
theorem rightBuilding_isClosed : IsClosed rightBuilding :=
  (isClosed_Icc.preimage (continuous_apply 0)).inter (isClosed_Icc.preimage (continuous_apply 1))

/-- The contaminant transport domain $\mathcal{D}$ is open in $\mathbb{R}^2$. -/
theorem contaminantDomain_isOpen : IsOpen contaminantDomain :=
  ((isOpen_Ioo.preimage (continuous_apply 0)).inter
    (isOpen_Ioo.preimage (continuous_apply 1))).sdiff
    (leftBuilding_isClosed.union rightBuilding_isClosed)

/-- Every point of the contaminant transport domain $\mathcal{D}$ lies in the closed unit square
$[0, 1]^2$. -/
theorem contaminantDomain_subset_unitSquare :
    contaminantDomain ⊆ {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc 0 1} := by
  intro x hx
  exact ⟨Set.Ioo_subset_Icc_self hx.1.1, Set.Ioo_subset_Icc_self hx.1.2⟩

/-- The contaminant transport domain $\mathcal{D}$ is bounded in $\mathbb{R}^2$. -/
theorem contaminantDomain_isBounded : Bornology.IsBounded contaminantDomain := by
  have hbox : IsCompact ({x : Fin 2 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc 0 1}) := by
    have heq : ({x : Fin 2 → ℝ | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc 0 1}) =
        Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1 := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_two]
    rw [heq]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hbox.isBounded.subset contaminantDomain_subset_unitSquare

/-- Prescribed Dirichlet velocity boundary condition $\mathbf{g} \in \mathbb{R}^2$ for the
steady-state Navier–Stokes flow: $(0, 1)$ on the left wall $x_0 = 0$, $(0, -1)$ on the right wall
$x_0 = 1$, and $(0, 0)$ on the remaining boundary components. -/
noncomputable def navierStokesBoundaryVelocity (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  if x 0 = 0 then ![0, 1] else if x 0 = 1 then ![0, -1] else ![0, 0]

/-- On the left boundary wall $x_0 = 0$, the prescribed velocity is $(0, 1)$. -/
@[simp]
lemma navierStokesBoundaryVelocity_left {x : Fin 2 → ℝ} (hx : x 0 = 0) :
    navierStokesBoundaryVelocity x = ![0, 1] := by
  simp [navierStokesBoundaryVelocity, hx]

/-- On the right boundary wall $x_0 = 1$, the prescribed velocity is $(0, -1)$. -/
@[simp]
lemma navierStokesBoundaryVelocity_right {x : Fin 2 → ℝ} (hx : x 0 = 1) :
    navierStokesBoundaryVelocity x = ![0, -1] := by
  simp [navierStokesBoundaryVelocity, hx]

/-- Away from the left and right walls ($x_0 \neq 0$ and $x_0 \neq 1$), the prescribed velocity
vanishes. -/
lemma navierStokesBoundaryVelocity_elsewhere {x : Fin 2 → ℝ} (hx0 : x 0 ≠ 0) (hx1 : x 0 ≠ 1) :
    navierStokesBoundaryVelocity x = ![0, 0] := by
  simp [navierStokesBoundaryVelocity, hx0, hx1]

/-- Synthesized true initial contaminant concentration field
$m_{\mathrm{true}}(x) = \min(0.5, \exp(-100 \|x - (0.35, 0.7)\|^2))$. -/
noncomputable def trueInitialConcentration (x : Fin 2 → ℝ) : ℝ :=
  min 0.5 (Real.exp (-100 * ((x 0 - 0.35) ^ 2 + (x 1 - 0.7) ^ 2)))

/-- Nonnegativity of the true initial contaminant concentration: $0 \le m_{\mathrm{true}}(x)$. -/
theorem trueInitialConcentration_nonneg (x : Fin 2 → ℝ) :
    0 ≤ trueInitialConcentration x :=
  le_min (by norm_num) (Real.exp_nonneg _)

/-- Upper bound on the true initial contaminant concentration: $m_{\mathrm{true}}(x) \le 0.5$. -/
theorem trueInitialConcentration_le_half (x : Fin 2 → ℝ) :
    trueInitialConcentration x ≤ 0.5 :=
  min_le_left _ _

/-- At the source center $(0.35, 0.7)$, the capped Gaussian initial concentration attains its
plateau value $0.5$. -/
theorem trueInitialConcentration_at_source :
    trueInitialConcentration ![0.35, 0.7] = 0.5 := by
  simp only [trueInitialConcentration, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero,
    Real.exp_zero]
  norm_num

/-- Grid of $d = 9$ candidate sensor coordinates
$\{0.2, 0.55, 0.8\} \times \{0.25, 0.5, 0.75\}$. -/
def nineSensorGrid (i : Fin 3) (j : Fin 3) : Fin 2 → ℝ :=
  ![(![0.2, 0.55, 0.8] : Fin 3 → ℝ) i, (![0.25, 0.5, 0.75] : Fin 3 → ℝ) j]

/-- Every point of the $3 \times 3$ candidate sensor grid lies strictly inside the open
contaminant transport domain $\mathcal{D}$ (outside both building blocks and away from the outer
walls). -/
theorem nineSensorGrid_mem_contaminantDomain (i j : Fin 3) :
    nineSensorGrid i j ∈ contaminantDomain := by
  fin_cases i <;> fin_cases j <;>
    simp [nineSensorGrid, contaminantDomain, leftBuilding, rightBuilding] <;>
    norm_num

/-- Collar width $\delta = 0.02$ around building boundaries defining the goal-oriented QoI
averaging strips. -/
def qoiStripWidth : ℝ := 0.02

/-- QoI observation strip within $\ell^\infty$-distance $\delta = 0.02$ of the left building
boundary inside $\mathcal{D}$ (supporting $\mathbf{P}_1$). -/
def leftWallQoIStrip : Set (Fin 2 → ℝ) :=
  {x ∈ contaminantDomain |
    x 0 ∈ Set.Icc (0.25 - qoiStripWidth) (0.5 + qoiStripWidth) ∧
    x 1 ∈ Set.Icc (0.15 - qoiStripWidth) (0.4 + qoiStripWidth)}

/-- QoI observation strip within $\ell^\infty$-distance $\delta = 0.02$ of the right building
boundary inside $\mathcal{D}$ (supporting $\mathbf{P}_2$). -/
def rightWallQoIStrip : Set (Fin 2 → ℝ) :=
  {x ∈ contaminantDomain |
    x 0 ∈ Set.Icc (0.6 - qoiStripWidth) (0.75 + qoiStripWidth) ∧
    x 1 ∈ Set.Icc (0.6 - qoiStripWidth) (0.85 + qoiStripWidth)}

/-- Combined QoI observation strip within $\ell^\infty$-distance $\delta = 0.02$ of both building
boundaries inside $\mathcal{D}$ (supporting $\mathbf{P}_3$). -/
def bothWallsQoIStrip : Set (Fin 2 → ℝ) :=
  leftWallQoIStrip ∪ rightWallQoIStrip

/-- The left building QoI strip is contained in $\mathcal{D}$. -/
theorem leftWallQoIStrip_subset_contaminantDomain :
    leftWallQoIStrip ⊆ contaminantDomain :=
  fun _ hx ↦ hx.1

/-- The right building QoI strip is contained in $\mathcal{D}$. -/
theorem rightWallQoIStrip_subset_contaminantDomain :
    rightWallQoIStrip ⊆ contaminantDomain :=
  fun _ hx ↦ hx.1

/-- The combined building QoI strip is contained in $\mathcal{D}$. -/
theorem bothWallsQoIStrip_subset_contaminantDomain :
    bothWallsQoIStrip ⊆ contaminantDomain :=
  Set.union_subset leftWallQoIStrip_subset_contaminantDomain
    rightWallQoIStrip_subset_contaminantDomain

/-- The left and right building QoI strips of width $\delta = 0.02$ are disjoint. -/
theorem disjoint_leftWallQoIStrip_rightWallQoIStrip :
    Disjoint leftWallQoIStrip rightWallQoIStrip := by
  rw [Set.disjoint_left]
  intro x hxL hxR
  have h1 : x 0 ≤ 0.5 + qoiStripWidth := hxL.2.1.2
  have h2 : 0.6 - qoiStripWidth ≤ x 0 := hxR.2.1.1
  norm_num [qoiStripWidth] at h1 h2
  linarith

end ContaminantModelSetting

end Papers.arxiv_2102_06627
