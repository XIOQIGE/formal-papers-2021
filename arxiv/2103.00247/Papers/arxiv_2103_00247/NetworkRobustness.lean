module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel,
   "Estimating and increasing the structural robustness of a network", arXiv:2103.00247,
   https://arxiv.org/abs/2103.00247. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormFrobenius
public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.Combinatorics.Digraph.WalkCounting
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Network Adjacency, SIS Epidemic Threshold, and First-Order Spectral Impact

This module formalizes the foundational network structural robustness theory from Section 1 and
Section 2 (up to Proposition 2.1) of Noschese and Reichel, *Estimating and increasing the
structural robustness of a network*, under standard Lean axioms:

1. **Weighted network adjacency and spectral monotonicity**: loop-free nonnegative network
   adjacency matrices (`IsNetworkAdjMatrix`), symmetry characterization of undirected edge-weight
   reversal (`isSymm_iff_forall_edgeWeight_eq`), entrywise edge-weight reduction monotonicity of
   the Perron root (`perronRoot_le_of_edgeWeight_le`), and strict Perron-root decrease for
   irreducible networks (`perronRoot_lt_of_edgeWeight_lt`).
2. **SIS network epidemic dynamics and subcritical exponential extinction**: the nonlinear
   Susceptible-Infectious-Susceptible vector field `sisVectorField`, its diagonal matrix-vector
   representation `ofLp_sisVectorField_eq_diagonal`, global existence, uniqueness, and `[0, 1]^ι`
   forward invariance on `[0, ∞)` (`existsUnique_sis_solution_on_Ici`), and exponential decay to
   zero whenever `Matrix.perronRoot ((δ⁻¹ * β) • A) < 1` or equivalently `β / δ < 1 / ρ(A)`
   (`sis_exponential_decay_of_perronRoot_lt_one`, `sis_exponential_decay_of_div_lt_inv_perronRoot`).
3. **Eigenvalue conditioning and first-order edge spectral impact**: simple-eigenvalue condition
   number `eigenvalueCondNumber`, Perron root condition number `perronCondNumber`, directed rank-1
   edge perturbation `perturbedAdj` and relative spectral impact `spectralImpact` with exact
   first-order sensitivity derivative `hasDerivAt_spectralImpact`, and symmetric undirected edge
   perturbation `symmPerturbedAdj` and `symmSpectralImpact` with exact first-order derivative
   `hasDerivAt_symmSpectralImpact`.
4. **Spectral power bounds, walk enumeration, and Frobenius row/column bounds**: complexification
   isometry for the Euclidean operator norm, universal lower bound `ρ(A)^k ≤ ‖A^k‖`, real and
   complex diagonalizable upper bounds `‖A^k‖ ≤ κ(X) ρ(A)^k`, symmetric exact equality
   `‖A^k‖ = ρ(A)^k`, unweighted and weighted walk-sum formulas for `(A^k)_{ij}`, and Frobenius
   row/column Euclidean norm decompositions bounding `ρ(A) ≤ ‖A‖ ≤ ‖A‖_F`.

## Main declarations

* `Papers.«arxiv-2103.00247».IsNetworkAdjMatrix`, `isSymm_iff_forall_edgeWeight_eq`,
  `perronRoot_le_of_edgeWeight_le`, `perronRoot_lt_of_edgeWeight_lt`
* `Papers.«arxiv-2103.00247».sisVectorField`, `ofLp_sisVectorField_eq_diagonal`,
  `existsUnique_sis_solution_on_Ici`, `sis_exponential_decay_of_perronRoot_lt_one`,
  `perronRoot_smul_lt_one_iff_div_lt_inv`, `sis_exponential_decay_of_div_lt_inv_perronRoot`
* `Papers.«arxiv-2103.00247».eigenvalueCondNumber`, `perronCondNumber`, `directedEdgePerturb`,
  `perturbedAdj`, `spectralImpact`, `edgeSensitivityCoeff`, `hasDerivAt_spectralImpact`,
  `symmEdgePerturb`, `symmPerturbedAdj`, `symmSpectralImpact`, `symmEdgeSensitivityCoeff`,
  `hasDerivAt_symmSpectralImpact`
* `Papers.«arxiv-2103.00247».perronRoot_pow_le_l2_opNorm_pow`,
  `l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_real`,
  `l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_complex`,
  `l2_opNorm_pow_eq_perronRoot_pow_of_isSymm`, `digraph_adjMatrix_pow_apply_eq_card_walk`,
  `pow_apply_eq_sum_weightedWalks`, `perronRoot_le_l2_opNorm_le_frobenius_norm`,
  `frobenius_norm_sq_eq_sum_row_norm_sq`, `frobenius_norm_sq_eq_sum_col_norm_sq`

## Source correspondence

Corresponds to `paper.tex`, Section 1 (`\label{sec1}`, lines 52–112)
and Section 2 (`\label{sec2}`, lines 114–261):
* Section 1 (`\label{sec1}`, lines 55–85): `IsNetworkAdjMatrix`, `isSymm_iff_forall_edgeWeight_eq`,
  `perronRoot_le_of_edgeWeight_le`, `perronRoot_lt_of_edgeWeight_lt`.
* Section 2 (`\label{sec2}`, lines 116–142): `sisVectorField`, `ofLp_sisVectorField_eq_diagonal`,
  `existsUnique_sis_solution_on_Ici`, `sis_exponential_decay_of_perronRoot_lt_one`,
  `perronRoot_smul_lt_one_iff_div_lt_inv`, `sis_exponential_decay_of_div_lt_inv_perronRoot`.
* Section 2 (`\label{sec2}`, lines 144–232, `\label{Atilde}`, `\label{sp_rad}`,
  `\label{alphacoeff}`): `eigenvalueCondNumber`, `perronCondNumber`, `directedEdgePerturb`,
  `perturbedAdj`, `spectralImpact`, `edgeSensitivityCoeff`, `hasDerivAt_spectralImpact`,
  `symmEdgePerturb`, `symmPerturbedAdj`, `symmSpectralImpact`, `symmEdgeSensitivityCoeff`,
  `hasDerivAt_symmSpectralImpact`.
* Section 2, Remark 1 (`\label{sec2}`, lines 234–261, `\label{rhobds}`):
  `perronRoot_pow_le_l2_opNorm_pow`, `l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_real`,
  `l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_complex`,
  `l2_opNorm_pow_eq_perronRoot_pow_of_isSymm`, `digraph_adjMatrix_pow_apply_eq_card_walk`,
  `pow_apply_eq_sum_weightedWalks`, `perronRoot_le_l2_opNorm_le_frobenius_norm`,
  `frobenius_norm_sq_eq_sum_row_norm_sq`, `frobenius_norm_sq_eq_sum_col_norm_sq`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2103_00247

/-! ### 1. Weighted Network Adjacency Matrices and Perron-Root Monotonicity -/

section NetworkAdjacency

/-- A real square matrix `A` is a loop-free weighted network adjacency matrix if all entries are
nonnegative and all diagonal entries vanish. -/
def IsNetworkAdjMatrix {ι : Type*} (A : Matrix ι ι ℝ) : Prop :=
  (∀ i j, 0 ≤ A i j) ∧ ∀ i, A i i = 0

/-- Definitional equality for `IsNetworkAdjMatrix`. -/
theorem isNetworkAdjMatrix_def {ι : Type*} (A : Matrix ι ι ℝ) :
    IsNetworkAdjMatrix A = ((∀ i j, 0 ≤ A i j) ∧ ∀ i, A i i = 0) := rfl

/-- Characterization of `IsNetworkAdjMatrix` in terms of nonnegativity and zero diagonal. -/
@[simp, grind =]
theorem isNetworkAdjMatrix_iff {ι : Type*} {A : Matrix ι ι ℝ} :
    IsNetworkAdjMatrix A ↔ (∀ i j, 0 ≤ A i j) ∧ ∀ i, A i i = 0 := Iff.rfl

/-- Every entry of a weighted network adjacency matrix is nonnegative. -/
theorem IsNetworkAdjMatrix.nonneg {ι : Type*} {A : Matrix ι ι ℝ} (hA : IsNetworkAdjMatrix A)
    (i j : ι) : 0 ≤ A i j := hA.1 i j

/-- Every diagonal entry of a loop-free weighted network adjacency matrix vanishes. -/
theorem IsNetworkAdjMatrix.diag_eq_zero {ι : Type*} {A : Matrix ι ι ℝ} (hA : IsNetworkAdjMatrix A)
    (i : ι) : A i i = 0 := hA.2 i

/-- Transposing a weighted network adjacency matrix reverses edge orientations while preserving
nonnegativity and loop-freeness. -/
theorem IsNetworkAdjMatrix.transpose {ι : Type*} {A : Matrix ι ι ℝ} (hA : IsNetworkAdjMatrix A) :
    IsNetworkAdjMatrix Aᵀ := ⟨fun i j ↦ hA.1 j i, fun i ↦ hA.2 i⟩

/-- An adjacency matrix is symmetric if and only if opposite directed edges carry equal weights. -/
theorem isSymm_iff_forall_edgeWeight_eq {ι : Type*} (A : Matrix ι ι ℝ) :
    A.IsSymm ↔ ∀ i j, A i j = A j i :=
  ⟨fun h i j ↦ h.apply j i, fun h ↦ Matrix.IsSymm.ext fun i j ↦ h j i⟩

/-- Reducing edge weights or removing edges of a nonnegative matrix does not increase its spectral
radius. -/
theorem perronRoot_le_of_edgeWeight_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) :
    Matrix.perronRoot B ≤ Matrix.perronRoot A :=
  Matrix.perronRoot_le_of_entrywise_le hB hBA

/-- Strictly reducing at least one edge weight of an irreducible network adjacency matrix strictly
decreases its Perron root. -/
theorem perronRoot_lt_of_edgeWeight_lt {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hB : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) {h k : ι}
    (hlt : B h k < A h k) :
    Matrix.perronRoot B < Matrix.perronRoot A :=
  Matrix.perronRoot_lt_of_entrywise_le_of_isIrreducible hB hBA
    (fun heq ↦ hlt.ne (by rw [heq])) hA

end NetworkAdjacency

/-! ### 2. SIS Network Epidemic ODE and Subcritical Exponential Extinction -/

section SISEpidemic

/-- Nonlinear Susceptible-Infectious-Susceptible (SIS) network epidemic vector field
`s ↦ -δ s + β diag(e - s) A s` on `EuclideanSpace ℝ ι`. -/
noncomputable def sisVectorField {ι : Type*} [Fintype ι] (β δ : ℝ) (A : Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ -δ * s.ofLp i + β * (1 - s.ofLp i) * (A *ᵥ s.ofLp) i)

/-- Definitional expansion of `sisVectorField`. -/
theorem sisVectorField_def {ι : Type*} [Fintype ι] (β δ : ℝ) (A : Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι) :
    sisVectorField β δ A s =
      WithLp.toLp 2 (fun i ↦ -δ * s.ofLp i + β * (1 - s.ofLp i) * (A *ᵥ s.ofLp) i) := rfl

/-- Underlying coordinate function of `sisVectorField`. -/
@[simp, grind =]
theorem ofLp_sisVectorField {ι : Type*} [Fintype ι] (β δ : ℝ) (A : Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι) :
    (sisVectorField β δ A s).ofLp =
      fun i ↦ -δ * s.ofLp i + β * (1 - s.ofLp i) * (A *ᵥ s.ofLp) i := rfl

/-- Coordinatewise evaluation formula for `sisVectorField`. -/
@[simp, grind =]
theorem sisVectorField_apply {ι : Type*} [Fintype ι] (β δ : ℝ) (A : Matrix ι ι ℝ)
    (s : EuclideanSpace ℝ ι) (i : ι) :
    sisVectorField β δ A s i = -δ * s.ofLp i + β * (1 - s.ofLp i) * (A *ᵥ s.ofLp) i := rfl

/-- The disease-free state `0` is an equilibrium of `sisVectorField`. -/
@[simp, grind =]
theorem sisVectorField_zero {ι : Type*} [Fintype ι] (β δ : ℝ) (A : Matrix ι ι ℝ) :
    sisVectorField β δ A 0 = 0 := by
  ext i; simp [sisVectorField_apply]

/-- Diagonal matrix-vector representation `-δ • s + β • (diag(1) - diag(s)) *ᵥ (A *ᵥ s)` of
`sisVectorField`. -/
theorem ofLp_sisVectorField_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] (β δ : ℝ)
    (A : Matrix ι ι ℝ) (s : EuclideanSpace ℝ ι) :
    (sisVectorField β δ A s).ofLp =
      -δ • s.ofLp +
        β • (Matrix.diagonal (fun _ : ι ↦ (1 : ℝ)) - Matrix.diagonal s.ofLp) *ᵥ (A *ᵥ s.ofLp) := by
  ext i
  simp only [ofLp_sisVectorField, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
    Pi.sub_apply, Matrix.mulVec_diagonal]
  ring

private lemma abs_coord_le_norm {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) (i : ι) :
    |x.ofLp i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private lemma abs_mulVec_le_sum_abs_mul_norm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (i : ι) :
    |(A *ᵥ x.ofLp) i| ≤ (∑ j : ι, |A i j|) * ‖x‖ := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_coord_le_norm x j) (abs_nonneg _)

private noncomputable def sisLipConst {ι : Type*} [Fintype ι] (β δ : ℝ) (A : Matrix ι ι ℝ)
    (M : ℝ) : ℝ≥0 :=
  ⟨Real.sqrt (Fintype.card ι : ℝ) *
      (|δ| + |β| * (1 + 2 * max M 0) * (∑ i : ι, ∑ j : ι, |A i j|)),
    by positivity⟩

private lemma sisVectorField_norm_sub_le_on_ball {ι : Type*} [Fintype ι] (β δ : ℝ)
    (A : Matrix ι ι ℝ) {M : ℝ} {x y : EuclideanSpace ℝ ι} (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖sisVectorField β δ A x - sisVectorField β δ A y‖ ≤
      (sisLipConst β δ A M : ℝ) * ‖x - y‖ := by
  set M' : ℝ := max M 0
  have hxM : ‖x‖ ≤ M' := hx.trans (le_max_left _ _)
  have hyM : ‖y‖ ≤ M' := hy.trans (le_max_left _ _)
  set KA : ℝ := ∑ i : ι, ∑ j : ι, |A i j|
  have hKA_nn : 0 ≤ KA := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrow_le (i : ι) : ∑ j : ι, |A i j| ≤ KA :=
    Finset.single_le_sum (f := fun k : ι ↦ ∑ j : ι, |A k j|)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  set C : ℝ := |δ| + |β| * (1 + 2 * M') * KA
  have hcoord (i : ι) :
      |(sisVectorField β δ A x - sisVectorField β δ A y).ofLp i| ≤ C * ‖x - y‖ := by
    have hid : (sisVectorField β δ A x - sisVectorField β δ A y).ofLp i =
        -δ * (x - y).ofLp i + β * (1 - x.ofLp i) * (A *ᵥ (x - y).ofLp) i -
          β * (x - y).ofLp i * (A *ᵥ y.ofLp) i := by
      simp only [WithLp.ofLp_sub, ofLp_sisVectorField, Pi.sub_apply, Matrix.mulVec_sub]
      ring
    rw [hid]
    have h1x : |1 - x.ofLp i| ≤ 1 + M' := by
      have hxi := (abs_coord_le_norm x i).trans hxM
      have hsub := abs_sub_le (1 : ℝ) 0 (x.ofLp i)
      rw [sub_zero, abs_one, zero_sub, abs_neg] at hsub
      linarith
    have hAxy : |(A *ᵥ (x - y).ofLp) i| ≤ KA * ‖x - y‖ :=
      (abs_mulVec_le_sum_abs_mul_norm A (x - y) i).trans
        (mul_le_mul_of_nonneg_right (hrow_le i) (norm_nonneg _))
    have hAy : |(A *ᵥ y.ofLp) i| ≤ KA * M' :=
      (abs_mulVec_le_sum_abs_mul_norm A y i).trans
        ((mul_le_mul_of_nonneg_right (hrow_le i) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hyM hKA_nn))
    have hdxy : |(x - y).ofLp i| ≤ ‖x - y‖ := abs_coord_le_norm (x - y) i
    have htri : |-δ * (x - y).ofLp i + β * (1 - x.ofLp i) * (A *ᵥ (x - y).ofLp) i -
          β * (x - y).ofLp i * (A *ᵥ y.ofLp) i| ≤
        |δ| * |(x - y).ofLp i| + |β| * (|1 - x.ofLp i| * |(A *ᵥ (x - y).ofLp) i|) +
          |β| * (|(x - y).ofLp i| * |(A *ᵥ y.ofLp) i|) := by
      calc |-δ * (x - y).ofLp i + β * (1 - x.ofLp i) * (A *ᵥ (x - y).ofLp) i -
            β * (x - y).ofLp i * (A *ᵥ y.ofLp) i|
          ≤ |-δ * (x - y).ofLp i + β * (1 - x.ofLp i) * (A *ᵥ (x - y).ofLp) i| +
              |β * (x - y).ofLp i * (A *ᵥ y.ofLp) i| := abs_sub _ _
        _ ≤ |-δ * (x - y).ofLp i| + |β * (1 - x.ofLp i) * (A *ᵥ (x - y).ofLp) i| +
              |β * (x - y).ofLp i * (A *ᵥ y.ofLp) i| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ = _ := by simp only [abs_mul, abs_neg, mul_assoc]
    have ht1 : |δ| * |(x - y).ofLp i| ≤ |δ| * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hdxy (abs_nonneg _)
    have ht2 : |β| * (|1 - x.ofLp i| * |(A *ᵥ (x - y).ofLp) i|) ≤
        |β| * ((1 + M') * (KA * ‖x - y‖)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul h1x hAxy (abs_nonneg _) (by positivity)) (abs_nonneg _)
    have ht3 : |β| * (|(x - y).ofLp i| * |(A *ᵥ y.ofLp) i|) ≤ |β| * (‖x - y‖ * (KA * M')) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hdxy hAy (abs_nonneg _) (by positivity)) (abs_nonneg _)
    exact htri.trans ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by dsimp [C]; ring))
  have hrhs_nn : 0 ≤ (sisLipConst β δ A M : ℝ) * ‖x - y‖ :=
    mul_nonneg (sisLipConst β δ A M).2 (norm_nonneg _)
  rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nn, EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : ι, ((sisVectorField β δ A x - sisVectorField β δ A y) i) ^ 2
      = ∑ i : ι, |(sisVectorField β δ A x - sisVectorField β δ A y).ofLp i| ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
    _ ≤ ∑ _i : ι, (C * ‖x - y‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = ((sisLipConst β δ A M : ℝ) * ‖x - y‖) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hcoe : (sisLipConst β δ A M : ℝ) = Real.sqrt (Fintype.card ι : ℝ) * C := rfl
        have hsq : Real.sqrt (Fintype.card ι : ℝ) ^ 2 = (Fintype.card ι : ℝ) :=
          Real.sq_sqrt (Nat.cast_nonneg _)
        rw [hcoe, mul_pow, mul_pow, mul_pow, hsq, mul_assoc]

private lemma norm_le_sqrt_card_of_mem_boxCube {ι : Type*} [Fintype ι] {x : EuclideanSpace ℝ ι}
    (hx : x ∈ ODE.boxCube ι 0 1) : ‖x‖ ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  calc ∑ i : ι, (x i) ^ 2 ≤ ∑ _i : ι, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi := ODE.mem_boxCube_iff.mp hx i; nlinarith [hi.1, hi.2]
    _ = (Fintype.card ι : ℝ) := by simp

/-- **Global existence, uniqueness, and `[0, 1]^ι` forward invariance for the SIS network ODE**:
for `0 ≤ β`, `0 ≤ δ`, entrywise nonnegative `A`, and any initial state `s₀ ∈ [0, 1]^ι`, there
exists a trajectory `s : ℝ → EuclideanSpace ℝ ι` on `[0, ∞)` remaining in `[0, 1]^ι` and solving
`s'(t) = sisVectorField β δ A (s t)` on `[0, ∞)`, and every trajectory solving the same initial
value problem on `[0, ∞)` agrees with `s` on `[0, ∞)`. -/
theorem existsUnique_sis_solution_on_Ici {ι : Type*} [Fintype ι] {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ : 0 ≤ δ) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) {s₀ : EuclideanSpace ℝ ι}
    (hs₀ : s₀ ∈ ODE.boxCube ι 0 1) :
    ∃ s : ℝ → EuclideanSpace ℝ ι,
      s 0 = s₀ ∧
      (∀ t ≥ 0, s t ∈ ODE.boxCube ι 0 1 ∧
        HasDerivWithinAt s (sisVectorField β δ A (s t)) (Ici 0) t) ∧
      ∀ s' : ℝ → EuclideanSpace ℝ ι,
        (s' 0 = s₀ ∧ ∀ t ≥ 0, HasDerivWithinAt s' (sisVectorField β δ A (s' t)) (Ici 0) t) →
          EqOn s' s (Ici 0) := by
  let M₀ : ℝ := Real.sqrt (Fintype.card ι : ℝ)
  let L₀ : ℝ≥0 := sisLipConst β δ A M₀
  let F_clamp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
    fun x ↦ sisVectorField β δ A (ODE.clampCube zero_le_one x)
  have hF_lip : LipschitzWith L₀ F_clamp := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [dist_eq_norm]
    have hcx := norm_le_sqrt_card_of_mem_boxCube (ODE.clampCube_mem_boxCube zero_le_one x)
    have hcy := norm_le_sqrt_card_of_mem_boxCube (ODE.clampCube_mem_boxCube zero_le_one y)
    have hclamp : ‖ODE.clampCube zero_le_one x - ODE.clampCube zero_le_one y‖ ≤ ‖x - y‖ := by
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using
        (ODE.lipschitzWith_one_clampCube (ι := ι) zero_le_one).dist_le_mul x y
    exact (sisVectorField_norm_sub_le_on_ball β δ A hcx hcy).trans
      (mul_le_mul_of_nonneg_left hclamp L₀.2)
  have hex (N : ℕ) := ODE.existsUnique_sol_on_Icc_of_lipschitz
    (v := fun _ ↦ F_clamp) (a := 0) (b := (N : ℝ) + 1) (by positivity)
    (fun _ ↦ continuousOn_const) (fun _ _ ↦ hF_lip) s₀
  choose xN hxN_cont hxN_zero hxN_dIcc hxN_dIoo _ hxN_uniq using hex
  have hxN_compat : ∀ {M N : ℕ}, M ≤ N → EqOn (xN N) (xN M) (Icc 0 ((M : ℝ) + 1)) := by
    intro M N hMN
    have hsub : Icc (0 : ℝ) ((M : ℝ) + 1) ⊆ Icc 0 ((N : ℝ) + 1) :=
      Icc_subset_Icc_right (by exact_mod_cast Nat.add_le_add_right hMN 1)
    exact hxN_uniq M (xN N) ((hxN_cont N).mono hsub) (hxN_zero N) fun t ht ↦
      hxN_dIoo N t ⟨ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast Nat.add_le_add_right hMN 1)⟩
  have hxN_box : ∀ N : ℕ, ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), xN N t ∈ ODE.boxCube ι 0 1 := by
    intro N
    have h_low : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), xN N t ∈ ODE.nonnegOrthant ι := by
      refine ODE.mem_nonnegOrthant_of_inward (v := fun _ ↦ F_clamp) (L := L₀) (hxN_cont N)
        (hxN_dIoo N) (ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
          rw [hxN_zero N]; exact (ODE.mem_boxCube_iff.mp hs₀ i).1)
        (fun _ _ y z ↦ hF_lip.norm_sub_le y z) ?_
      intro _ _ y _ i hyi
      let c := ODE.clampCube zero_le_one y
      have hc_box := ODE.clampCube_mem_boxCube zero_le_one y
      have hci : c.ofLp i = 0 := ODE.clampCube_apply_eq_left_of_le zero_le_one hyi.le
      change 0 ≤ sisVectorField β δ A c i
      rw [sisVectorField_apply, hci, mul_zero, sub_zero, zero_add, mul_one]
      exact mul_nonneg hβ (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (hA i j) (ODE.mem_boxCube_iff.mp hc_box j).1)
    let oneVec : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let G_clamp : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun w ↦ -F_clamp (oneVec - w)
    let zN : ℝ → EuclideanSpace ℝ ι := fun t ↦ oneVec - xN N t
    have hzN_cont : ContinuousOn zN (Icc 0 ((N : ℝ) + 1)) := continuousOn_const.sub (hxN_cont N)
    have hzN_dIoo : ∀ t ∈ Ioo (0 : ℝ) ((N : ℝ) + 1), HasDerivAt zN (G_clamp (zN t)) t := by
      intro t ht
      have hd := (hasDerivAt_const t oneVec).sub (hxN_dIoo N t ht)
      have heq : 0 - F_clamp (xN N t) = G_clamp (zN t) := by simp [G_clamp, zN, sub_sub_cancel]
      rwa [heq] at hd
    have hzN_zero : zN 0 ∈ ODE.nonnegOrthant ι := ODE.mem_nonnegOrthant_iff.mpr fun i ↦ by
      change 0 ≤ 1 - xN N 0 i
      rw [hxN_zero N]; exact sub_nonneg.mpr (ODE.mem_boxCube_iff.mp hs₀ i).2
    have h_high : ∀ t ∈ Icc (0 : ℝ) ((N : ℝ) + 1), zN t ∈ ODE.nonnegOrthant ι := by
      refine ODE.mem_nonnegOrthant_of_inward (v := fun _ ↦ G_clamp) (L := L₀) hzN_cont hzN_dIoo
        hzN_zero (fun _ _ w₁ w₂ ↦ ?_) ?_
      · dsimp [G_clamp]
        rw [neg_sub_neg]
        refine (hF_lip.norm_sub_le (oneVec - w₂) (oneVec - w₁)).trans_eq ?_
        rw [sub_sub_sub_cancel_left]
      · intro _ _ w _ i hwi
        let c := ODE.clampCube zero_le_one (oneVec - w)
        have h1_mem : (oneVec - w) i ∈ Icc (0 : ℝ) 1 := by
          change (1 : ℝ) - w i ∈ Icc 0 1; rw [hwi, sub_zero]; exact ⟨zero_le_one, le_rfl⟩
        have hci : c.ofLp i = 1 := by
          change ODE.clampCube zero_le_one (oneVec - w) i = 1
          rw [ODE.clampCube_apply, Set.projIcc_of_mem zero_le_one h1_mem]
          change (1 : ℝ) - w i = 1; rw [hwi, sub_zero]
        change 0 ≤ -(sisVectorField β δ A c i)
        rw [sisVectorField_apply, hci]; linarith
    intro t ht
    refine ODE.mem_boxCube_iff.mpr fun i ↦ ⟨ODE.mem_nonnegOrthant_iff.mp (h_low t ht) i, ?_⟩
    have hzi := ODE.mem_nonnegOrthant_iff.mp (h_high t ht) i
    change 0 ≤ 1 - xN N t i at hzi; linarith
  let s : ℝ → EuclideanSpace ℝ ι := fun t ↦ xN ⌊max t 0⌋₊ t
  have hs_eq_xN : ∀ (N : ℕ), EqOn s (xN N) (Icc 0 (N : ℝ)) := by
    intro N u hu
    dsimp [s]; rw [max_eq_left hu.1]
    exact (hxN_compat (Nat.floor_le_of_le hu.2) ⟨hu.1, (Nat.lt_floor_add_one u).le⟩).symm
  have hs0 : s 0 = s₀ := by
    have h0mem : (0 : ℝ) ∈ Icc 0 ((0 : ℕ) : ℝ) := ⟨le_rfl, by simp⟩
    rw [hs_eq_xN 0 h0mem, hxN_zero 0]
  have hs_main : ∀ t ≥ 0, s t ∈ ODE.boxCube ι 0 1 ∧
      HasDerivWithinAt s (sisVectorField β δ A (s t)) (Ici 0) t := by
    intro t ht
    let N : ℕ := ⌊t⌋₊ + 1
    have ht_lt : t < (N : ℝ) := by dsimp [N]; exact_mod_cast Nat.lt_floor_add_one t
    have ht_IccN : t ∈ Icc (0 : ℝ) (N : ℝ) := ⟨ht, ht_lt.le⟩
    have ht_IccN1 : t ∈ Icc (0 : ℝ) ((N : ℝ) + 1) := ⟨ht, by linarith⟩
    have hbox : s t ∈ ODE.boxCube ι 0 1 := by
      rw [hs_eq_xN N ht_IccN]; exact hxN_box N t ht_IccN1
    refine ⟨hbox, ?_⟩
    have hdN := hxN_dIcc N t ht_IccN1
    have hF_eq : F_clamp (xN N t) = sisVectorField β δ A (s t) := by
      dsimp [F_clamp]
      rw [ODE.clampCube_eq_self zero_le_one (hxN_box N t ht_IccN1), ← hs_eq_xN N ht_IccN]
    rw [hF_eq] at hdN
    have hdN_Icc : HasDerivWithinAt (xN N) (sisVectorField β δ A (s t)) (Icc 0 (N : ℝ)) t :=
      hdN.mono (Icc_subset_Icc_right (by linarith))
    have hd_s_Icc : HasDerivWithinAt s (sisVectorField β δ A (s t)) (Icc 0 (N : ℝ)) t :=
      hdN_Icc.congr (fun u hu ↦ hs_eq_xN N hu) (hs_eq_xN N ht_IccN)
    have hnhds : Icc (0 : ℝ) (N : ℝ) ∈ 𝓝[Ici 0] t :=
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht_lt)) fun _ hu ↦ ⟨hu.1, hu.2.le⟩
    exact hd_s_Icc.mono_of_mem_nhdsWithin hnhds
  refine ⟨s, hs0, hs_main, ?_⟩
  intro s' ⟨hs'0, hs'_deriv⟩ t (ht : 0 ≤ t)
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact hs'0.trans hs0.symm
  · have hcont_of_deriv : ∀ g : ℝ → EuclideanSpace ℝ ι,
        (∀ u ≥ 0, HasDerivWithinAt g (sisVectorField β δ A (g u)) (Ici 0) u) →
        ContinuousOn g (Icc 0 t) ∧
          ∀ u ∈ Ioo 0 t, HasDerivAt g (sisVectorField β δ A (g u)) u := fun g hg ↦
      ⟨fun u hu ↦ (hg u hu.1).continuousWithinAt.mono Icc_subset_Ici_self,
        fun u hu ↦ (hg u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)⟩
    obtain ⟨hs'_cont, hs'_dIoo⟩ := hcont_of_deriv s' hs'_deriv
    obtain ⟨hs_cont, hs_dIoo⟩ := hcont_of_deriv s fun u hu ↦ (hs_main u hu).2
    obtain ⟨R', hR'⟩ := (isCompact_Icc.image_of_continuousOn hs'_cont).isBounded.subset_closedBall 0
    let M : ℝ := max (max R' M₀) 1
    have hs'_mem (u : ℝ) (hu : u ∈ Ioo 0 t) :
        s' u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) M :=
      Metric.closedBall_subset_closedBall ((le_max_left R' M₀).trans (le_max_left _ 1))
        (hR' ⟨u, Ioo_subset_Icc_self hu, rfl⟩)
    have hs_mem (u : ℝ) (hu : u ∈ Ioo 0 t) :
        s u ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) M := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_sqrt_card_of_mem_boxCube (hs_main u hu.1.le).1).trans
        ((le_max_right R' M₀).trans (le_max_left _ 1))
    have hgr := ODE.norm_sol_sub_le_of_perturbed
      (v₁ := fun _ ↦ sisVectorField β δ A) (v₂ := fun _ ↦ sisVectorField β δ A)
      (s := fun _ ↦ Metric.closedBall 0 M) (L := sisLipConst β δ A M) (δ := 0)
      hs'_cont hs'_dIoo hs'_mem hs_cont hs_dIoo hs_mem
      (fun _ _ u hu w hw ↦ sisVectorField_norm_sub_le_on_ball β δ A
        (by simpa [Metric.mem_closedBall] using hu) (by simpa [Metric.mem_closedBall] using hw))
      (fun _ _ ↦ by simp) t ⟨ht_pos.le, le_rfl⟩
    rw [hs'0, hs0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

/-- Positive homogeneous scaling of `Matrix.perronRoot` for nonnegative scalars `c ≥ 0`. -/
theorem perronRoot_smul_of_nonneg {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (A : Matrix ι ι ℝ) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  classical
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  have hmap : (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext i j; simp
  rw [hmap]
  set M : Matrix ι ι ℂ := A.map Complex.ofReal
  refine tendsto_nhds_unique (tendsto_gelfandRadius ((c : ℂ) • M))
    (((tendsto_gelfandRadius M).const_mul c).congr' ?_)
  filter_upwards [eventually_ne_atTop 0] with k hk
  change c * ‖M ^ k‖ ^ (k : ℝ)⁻¹ = ‖((c : ℂ) • M) ^ k‖ ^ (k : ℝ)⁻¹
  rw [smul_pow, norm_smul ((c : ℂ) ^ k) (M ^ k), norm_pow (c : ℂ) k, Complex.norm_real,
    Real.norm_of_nonneg hc, Real.mul_rpow (pow_nonneg hc k) (norm_nonneg _),
    Real.pow_rpow_inv_natCast hc hk]

/-- Equivalence between the subcritical effective infection ratio `β / δ < 1 / ρ(A)` and
`ρ(δ⁻¹ β A) < 1` when `ρ(A) > 0`. -/
theorem perronRoot_smul_lt_one_iff_div_lt_inv {ι : Type*} [Fintype ι] {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ : 0 < δ) {A : Matrix ι ι ℝ} (hρ_pos : 0 < Matrix.perronRoot A) :
    β / δ < 1 / Matrix.perronRoot A ↔ Matrix.perronRoot ((δ⁻¹ * β) • A) < 1 := by
  have hc_nn : 0 ≤ δ⁻¹ * β := mul_nonneg (inv_nonneg.mpr hδ.le) hβ
  rw [perronRoot_smul_of_nonneg hc_nn A, lt_div_iff₀ hρ_pos]
  have heq : β / δ * Matrix.perronRoot A = δ⁻¹ * β * Matrix.perronRoot A := by ring
  rw [heq]

/-- **Subcritical SIS exponential extinction**: when `0 ≤ β`, `0 < δ`, `A` is entrywise
nonnegative, and `ρ(δ⁻¹ β A) < 1`, every nonnegative trajectory solving the SIS network ODE on
`[0, ∞)` decays exponentially to `0` as `t → ∞`. -/
theorem sis_exponential_decay_of_perronRoot_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ : Matrix.perronRoot ((δ⁻¹ * β) • A) < 1) {s : ℝ → EuclideanSpace ℝ ι}
    (hs : ∀ t ≥ 0, (∀ i, 0 ≤ (s t).ofLp i) ∧
      HasDerivWithinAt s (sisVectorField β δ A (s t)) (Ici 0) t) :
    ∃ C ≥ 0, ∃ c > 0, (∀ t ≥ 0, ‖s t‖ ≤ C * Real.exp (-c * t)) ∧
      Tendsto s atTop (𝓝 0) := by
  classical
  let L : Matrix ι ι ℝ := (δ⁻¹ * β) • Aᵀ
  have hL_nn : L.IsEntrywiseNonneg := fun i j ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr hδ.le) hβ) (hA j i)
  have hL_tr : L = ((δ⁻¹ * β) • A)ᵀ := by ext i j; rfl
  have hρL : Matrix.perronRoot L < 1 := by rw [hL_tr, Matrix.perronRoot_transpose]; exact hρ
  let γ : ℝ := (Matrix.perronRoot L + 1) / 2
  have hρL_nn : 0 ≤ Matrix.perronRoot L := Matrix.perronRoot_nonneg L
  have hρL_lt_γ : Matrix.perronRoot L < γ := by dsimp [γ]; linarith
  have hγ_lt_one : γ < 1 := by dsimp [γ]; linarith
  let p : ι → ℝ := Matrix.perronWeight L γ
  have hp_pos : ∀ i, 0 < p i := Matrix.perronWeight_pos hL_nn hρL_lt_γ
  have hp_sub (i : ι) : β * (Aᵀ *ᵥ p) i ≤ γ * δ * p i := by
    have hlt := Matrix.mulVec_perronWeight_lt hρL_lt_γ i
    have hLp : (L *ᵥ p) i = δ⁻¹ * (β * (Aᵀ *ᵥ p) i) := by
      simp only [L, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [hLp] at hlt
    have hmul := mul_le_mul_of_nonneg_left hlt.le hδ.le
    rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] at hmul
    exact hmul.trans_eq (by dsimp [p]; ring)
  let c : ℝ := (1 - γ) * δ
  have hc_pos : 0 < c := mul_pos (sub_pos.mpr hγ_lt_one) hδ
  let V : ℝ → ℝ := fun t ↦ ∑ i : ι, p i * (s t).ofLp i
  let W : ℝ → ℝ := fun t ↦ Real.exp (c * t) * V t
  let W' : ℝ → ℝ := fun t ↦
    Real.exp (c * t) * (c * V t + ∑ i : ι, p i * (sisVectorField β δ A (s t)).ofLp i)
  have hW_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt W (W' t) (Ici 0) t := by
    intro t ht
    have hV_d : HasDerivWithinAt V
        (∑ i : ι, p i * (sisVectorField β δ A (s t)).ofLp i) (Ici 0) t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ by
        have hsi : HasDerivWithinAt (fun τ ↦ (s τ).ofLp i)
            ((sisVectorField β δ A (s t)).ofLp i) (Ici 0) t := by
          change HasDerivWithinAt (EuclideanSpace.proj i ∘ s)
            (EuclideanSpace.proj i (sisVectorField β δ A (s t))) (Ici 0) t
          exact (EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivWithinAt t (hs t ht).2
        exact hsi.const_mul (p i)
    have hexp_d : HasDerivWithinAt (fun τ ↦ Real.exp (c * τ)) (Real.exp (c * t) * c) (Ici 0) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ c * τ) c t := by simpa using (hasDerivAt_id t).const_mul c
      exact h1.exp.hasDerivWithinAt
    exact (hexp_d.mul hV_d).congr_deriv (by dsimp [W']; ring)
  have hW'_nonpos : ∀ t ∈ Ici (0 : ℝ), W' t ≤ 0 := by
    intro t ht
    have hst_nn := (hs t ht).1
    have hcoord_le (i : ι) :
        (sisVectorField β δ A (s t)).ofLp i ≤ -δ * (s t).ofLp i + β * (A *ᵥ (s t).ofLp) i := by
      rw [ofLp_sisVectorField]
      have hAs_nn : 0 ≤ (A *ᵥ (s t).ofLp) i :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA i j) (hst_nn j)
      have hβ_le : β * (1 - (s t).ofLp i) * (A *ᵥ (s t).ofLp) i ≤ β * (A *ᵥ (s t).ofLp) i := by
        have hsub_nn : 0 ≤ β * (s t).ofLp i * (A *ᵥ (s t).ofLp) i :=
          mul_nonneg (mul_nonneg hβ (hst_nn i)) hAs_nn
        linarith [show β * (1 - (s t).ofLp i) * (A *ᵥ (s t).ofLp) i =
          β * (A *ᵥ (s t).ofLp) i - β * (s t).ofLp i * (A *ᵥ (s t).ofLp) i by ring]
      linarith
    have hsum_swap : ∑ i : ι, p i * (A *ᵥ (s t).ofLp) i =
        ∑ j : ι, (Aᵀ *ᵥ p) j * (s t).ofLp j := by
      change p ⬝ᵥ (A *ᵥ (s t).ofLp) = (Aᵀ *ᵥ p) ⬝ᵥ (s t).ofLp
      rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    have hsum_le : ∑ i : ι, p i * (sisVectorField β δ A (s t)).ofLp i ≤
        -δ * V t + γ * δ * V t := by
      have hs1 : ∑ i : ι, p i * (-δ * (s t).ofLp i + β * (A *ᵥ (s t).ofLp) i) =
          -δ * V t + β * ∑ i : ι, p i * (A *ᵥ (s t).ofLp) i := by
        dsimp [V]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hs2 : β * ∑ j : ι, (Aᵀ *ᵥ p) j * (s t).ofLp j =
          ∑ j : ι, (β * (Aᵀ *ᵥ p) j) * (s t).ofLp j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hs3 : ∑ j : ι, (γ * δ * p j) * (s t).ofLp j = γ * δ * V t := by
        dsimp [V]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      calc ∑ i : ι, p i * (sisVectorField β δ A (s t)).ofLp i
          ≤ ∑ i : ι, p i * (-δ * (s t).ofLp i + β * (A *ᵥ (s t).ofLp) i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord_le i) (hp_pos i).le
        _ = -δ * V t + ∑ j : ι, (β * (Aᵀ *ᵥ p) j) * (s t).ofLp j := by rw [hs1, hsum_swap, hs2]
        _ ≤ -δ * V t + ∑ j : ι, (γ * δ * p j) * (s t).ofLp j :=
            add_le_add_right (Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_right (hp_sub j) (hst_nn j)) _
        _ = -δ * V t + γ * δ * V t := by rw [hs3]
    have hinner : c * V t + ∑ i : ι, p i * (sisVectorField β δ A (s t)).ofLp i ≤ 0 := by
      linarith [show c * V t - δ * V t + γ * δ * V t = 0 by dsimp [c]; ring]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hinner
  have hW_cont : ContinuousOn W (Ici 0) := fun t ht ↦ (hW_deriv t ht).continuousWithinAt
  have hW_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) hW_cont
    (fun t ht ↦ (hW_deriv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ hW'_nonpos t (interior_subset ht))
  let p_min : ℝ := Finset.univ.inf' Finset.univ_nonempty p
  have hp_min_pos : 0 < p_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hp_pos i
  have hV0_nn : 0 ≤ V 0 := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp_pos i).le ((hs 0 le_rfl).1 i)
  let C : ℝ := V 0 / p_min
  have hC_nn : 0 ≤ C := div_nonneg hV0_nn hp_min_pos.le
  have hbound : ∀ t ≥ 0, ‖s t‖ ≤ C * Real.exp (-c * t) := by
    intro t ht
    have hWt : W t ≤ W 0 := hW_anti (le_rfl : (0 : ℝ) ∈ Ici 0) ht ht
    have hVt : V t ≤ V 0 * Real.exp (-c * t) := by
      have h1 : Real.exp (-c * t) * W t ≤ Real.exp (-c * t) * W 0 :=
        mul_le_mul_of_nonneg_left hWt (Real.exp_pos _).le
      have hlhs : Real.exp (-c * t) * W t = V t := by
        dsimp [W]; rw [← mul_assoc, ← Real.exp_add]
        rw [show -c * t + c * t = 0 by ring, Real.exp_zero, one_mul]
      have hrhs : Real.exp (-c * t) * W 0 = V 0 * Real.exp (-c * t) := by
        dsimp [W]; rw [mul_zero, Real.exp_zero, one_mul, mul_comm]
      linarith
    have hst_nn := (hs t ht).1
    have hsum_s_nn : 0 ≤ ∑ i : ι, (s t).ofLp i := Finset.sum_nonneg fun i _ ↦ hst_nn i
    have hnorm_le_sum : ‖s t‖ ≤ ∑ i : ι, (s t).ofLp i := by
      rw [← sq_le_sq₀ (norm_nonneg _) hsum_s_nn, EuclideanSpace.real_norm_sq_eq]
      have hle : ∑ i : ι, ((s t).ofLp i) ^ 2 ≤ ∑ i : ι, (s t).ofLp i * ∑ j : ι, (s t).ofLp j :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ hst_nn j) (Finset.mem_univ i)) (hst_nn i)
      simpa only [← Finset.sum_mul, sq] using hle
    have hpmin_mul : p_min * ∑ i : ι, (s t).ofLp i ≤ V t := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le p (Finset.mem_univ i)) (hst_nn i)
    have hsum_le : ∑ i : ι, (s t).ofLp i ≤ C * Real.exp (-c * t) := by
      dsimp [C]; rw [div_mul_eq_mul_div, le_div_iff₀ hp_min_pos, mul_comm]
      exact hpmin_mul.trans hVt
    exact hnorm_le_sum.trans hsum_le
  refine ⟨C, hC_nn, c, hc_pos, hbound, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hexp0 : Tendsto (fun t : ℝ ↦ C * Real.exp (-c * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -c * t) atTop atBot :=
      Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hc_pos)
    have hcomp := (Real.tendsto_exp_atBot.comp hneg).const_mul C
    rw [mul_zero] at hcomp
    exact hcomp
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact hbound t ht

/-- **Epidemic threshold ratio form of subcritical SIS exponential extinction**: when `0 ≤ β`,
`0 < δ`, `A` is entrywise nonnegative with `0 < ρ(A)`, and `β / δ < 1 / ρ(A)`, every nonnegative
SIS trajectory on `[0, ∞)` decays exponentially to `0`. -/
theorem sis_exponential_decay_of_div_lt_inv_perronRoot {ι : Type*} [Fintype ι] [Nonempty ι]
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hρ_pos : 0 < Matrix.perronRoot A) (hthr : β / δ < 1 / Matrix.perronRoot A)
    {s : ℝ → EuclideanSpace ℝ ι}
    (hs : ∀ t ≥ 0, (∀ i, 0 ≤ (s t).ofLp i) ∧
      HasDerivWithinAt s (sisVectorField β δ A (s t)) (Ici 0) t) :
    ∃ C ≥ 0, ∃ c > 0, (∀ t ≥ 0, ‖s t‖ ≤ C * Real.exp (-c * t)) ∧
      Tendsto s atTop (𝓝 0) :=
  sis_exponential_decay_of_perronRoot_lt_one hβ hδ hA
    ((perronRoot_smul_lt_one_iff_div_lt_inv hβ hδ hρ_pos).mp hthr) hs

end SISEpidemic

/-! ### 3. Eigenvalue Conditioning and First-Order Edge Spectral Impact -/

section SpectralImpact

/-- Condition number `‖x‖ ‖y‖ / |⟪x, y⟫|` of a simple eigenvalue with right and left eigenvectors
`x, y ∈ ℝ^ι`. -/
noncomputable def eigenvalueCondNumber {ι : Type*} [Fintype ι]
    (x y : EuclideanSpace ℝ ι) : ℝ :=
  ‖x‖ * ‖y‖ / |⟪x, y⟫_ℝ|

/-- Definitional expansion of `eigenvalueCondNumber`. -/
theorem eigenvalueCondNumber_def {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    eigenvalueCondNumber x y = ‖x‖ * ‖y‖ / |⟪x, y⟫_ℝ| := rfl

/-- Symmetry of `eigenvalueCondNumber` in the right and left eigenvectors. -/
theorem eigenvalueCondNumber_comm {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) :
    eigenvalueCondNumber x y = eigenvalueCondNumber y x := by
  rw [eigenvalueCondNumber_def, eigenvalueCondNumber_def, mul_comm ‖x‖ ‖y‖, real_inner_comm]

/-- Nonzero scalar rescaling invariance of `eigenvalueCondNumber`. -/
theorem eigenvalueCondNumber_smul {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    eigenvalueCondNumber (c₁ • x) (c₂ • y) = eigenvalueCondNumber x y := by
  rw [eigenvalueCondNumber_def, eigenvalueCondNumber_def, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right, abs_mul, abs_mul]
  have ha₁ : |c₁| ≠ 0 := abs_ne_zero.mpr hc₁
  have ha₂ : |c₂| ≠ 0 := abs_ne_zero.mpr hc₂
  calc |c₁| * ‖x‖ * (|c₂| * ‖y‖) / (|c₁| * (|c₂| * |⟪x, y⟫_ℝ|))
      = (|c₁| * |c₂|) * (‖x‖ * ‖y‖) / ((|c₁| * |c₂|) * |⟪x, y⟫_ℝ|) := by ring
    _ = ‖x‖ * ‖y‖ / |⟪x, y⟫_ℝ| := mul_div_mul_left _ _ (mul_ne_zero ha₁ ha₂)

/-- By Cauchy–Schwarz, `1 ≤ eigenvalueCondNumber x y` whenever `⟪x, y⟫_ℝ ≠ 0`. -/
theorem one_le_eigenvalueCondNumber {ι : Type*} [Fintype ι] {x y : EuclideanSpace ℝ ι}
    (hxy : ⟪x, y⟫_ℝ ≠ 0) : 1 ≤ eigenvalueCondNumber x y := by
  rw [eigenvalueCondNumber_def, one_le_div (abs_pos.mpr hxy)]
  exact abs_real_inner_le_norm x y

/-- Condition number `κ(ρ(A)) = 1 / (vᵀ u)` of the Perron root of `A`, expressed in terms of the
unit-norm left and right Perron vectors `v = perronVec Aᵀ` and `u = perronVec A`. -/
noncomputable def perronCondNumber {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) : ℝ :=
  1 / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A)

/-- Definitional expansion of `perronCondNumber`. -/
theorem perronCondNumber_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    perronCondNumber A = 1 / (Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A) := rfl

/-- Strict positivity of `perronCondNumber A` for an irreducible matrix on a nonempty index type. -/
theorem perronCondNumber_pos {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : 0 < perronCondNumber A := by
  rw [perronCondNumber_def]
  exact one_div_pos.mpr (Matrix.dotProduct_perronVec_transpose_pos hA)

/-- Agreement of `perronCondNumber A` with `eigenvalueCondNumber` evaluated on the unit right and
left Perron vectors of an irreducible matrix `A`. -/
theorem perronCondNumber_eq_eigenvalueCondNumber {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) :
    perronCondNumber A =
      eigenvalueCondNumber (WithLp.toLp 2 (Matrix.perronVec A))
        (WithLp.toLp 2 (Matrix.perronVec Aᵀ)) := by
  have hnorm_u : ‖WithLp.toLp 2 (Matrix.perronVec A)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : ι, (Matrix.perronVec A i) ^ 2 =
        Matrix.perronVec A ⬝ᵥ Matrix.perronVec A :=
      Finset.sum_congr rfl fun i _ ↦ sq (Matrix.perronVec A i)
    rw [hsum, Matrix.perronVec_dotProduct_self hA]
  have hnorm_v : ‖WithLp.toLp 2 (Matrix.perronVec Aᵀ)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    have hsum : ∑ i : ι, (Matrix.perronVec Aᵀ i) ^ 2 =
        Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec Aᵀ :=
      Finset.sum_congr rfl fun i _ ↦ sq (Matrix.perronVec Aᵀ i)
    rw [hsum, Matrix.perronVec_dotProduct_self hA.transpose]
  have hinner : ⟪WithLp.toLp 2 (Matrix.perronVec A), WithLp.toLp 2 (Matrix.perronVec Aᵀ)⟫_ℝ =
      Matrix.perronVec Aᵀ ⬝ᵥ Matrix.perronVec A := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; rfl
  rw [eigenvalueCondNumber_def, hnorm_u, hnorm_v, mul_one, hinner,
    abs_of_pos (Matrix.dotProduct_perronVec_transpose_pos hA), perronCondNumber_def]

/-- For an irreducible matrix `A` on a nonempty index type, `1 ≤ perronCondNumber A`. -/
theorem one_le_perronCondNumber {ι : Type*} [Fintype ι] [Nonempty ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) : 1 ≤ perronCondNumber A := by
  rw [perronCondNumber_eq_eigenvalueCondNumber hA]
  refine one_le_eigenvalueCondNumber ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  exact (Matrix.dotProduct_perronVec_transpose_pos hA).ne'

/-- When `A` is symmetric and irreducible on a nonempty index type, `perronCondNumber A = 1`. -/
theorem perronCondNumber_eq_one_of_isSymm {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hAs : A.IsSymm) :
    perronCondNumber A = 1 := by
  rw [perronCondNumber_def, hAs.eq, Matrix.perronVec_dotProduct_self hA, div_one]

/-- Rank-1 directed edge perturbation matrix `E_{hk} = -a_{hk} e_h e_kᵀ`. -/
def directedEdgePerturb {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) :
    Matrix ι ι ℝ :=
  -A h k • Matrix.single h k (1 : ℝ)

/-- Definitional expansion of `directedEdgePerturb`. -/
theorem directedEdgePerturb_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) :
    directedEdgePerturb A h k = -A h k • Matrix.single h k (1 : ℝ) := rfl

/-- Entrywise formula for `directedEdgePerturb`. -/
@[simp, grind =]
theorem directedEdgePerturb_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k i j : ι) :
    directedEdgePerturb A h k i j = if i = h ∧ j = k then -A h k else 0 := by
  rw [directedEdgePerturb_def, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  have heq : (h = i ∧ k = j) ↔ (i = h ∧ j = k) := by rw [eq_comm, @eq_comm _ k j]
  simp only [heq]
  split_ifs <;> ring

/-- Perturbed adjacency matrix `A + ε E_{hk}` reducing weight `A h k` by fraction `ε`. -/
def perturbedAdj {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) (ε : ℝ) :
    Matrix ι ι ℝ :=
  A + ε • directedEdgePerturb A h k

/-- Definitional expansion of `perturbedAdj`. -/
theorem perturbedAdj_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) (ε : ℝ) :
    perturbedAdj A h k ε = A + ε • directedEdgePerturb A h k := rfl

/-- Entrywise formula for `perturbedAdj`. -/
@[simp, grind =]
theorem perturbedAdj_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) (ε : ℝ)
    (i j : ι) :
    perturbedAdj A h k ε i j = if i = h ∧ j = k then (1 - ε) * A h k else A i j := by
  rw [perturbedAdj_def, Matrix.add_apply, Matrix.smul_apply, directedEdgePerturb_apply, smul_eq_mul]
  split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := hij; ring
  · ring

/-- At `ε = 0`, `perturbedAdj A h k 0 = A`. -/
@[simp, grind =]
theorem perturbedAdj_zero {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) :
    perturbedAdj A h k 0 = A := by
  ext i j; rw [perturbedAdj_apply]; split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := hij; ring
  · rfl

/-- Relative spectral impact `(ρ(A) - ρ(A + ε E_{hk})) / ρ(A)` of perturbing directed edge `(h, k)`.
-/
noncomputable def spectralImpact {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h k : ι) (ε : ℝ) : ℝ :=
  (Matrix.perronRoot A - Matrix.perronRoot (perturbedAdj A h k ε)) / Matrix.perronRoot A

/-- Definitional expansion of `spectralImpact`. -/
theorem spectralImpact_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι)
    (ε : ℝ) :
    spectralImpact A h k ε =
      (Matrix.perronRoot A - Matrix.perronRoot (perturbedAdj A h k ε)) / Matrix.perronRoot A :=
  rfl

/-- At `ε = 0`, `spectralImpact A h k 0 = 0`. -/
@[simp, grind =]
theorem spectralImpact_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) :
    spectralImpact A h k 0 = 0 := by
  simp [spectralImpact_def]

/-- Directed edge sensitivity coefficient `α_{hk} = a_{hk} v_h u_k`. -/
noncomputable def edgeSensitivityCoeff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (h k : ι) : ℝ :=
  A h k * Matrix.perronVec Aᵀ h * Matrix.perronVec A k

/-- Definitional expansion of `edgeSensitivityCoeff`. -/
theorem edgeSensitivityCoeff_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (h k : ι) :
    edgeSensitivityCoeff A h k = A h k * Matrix.perronVec Aᵀ h * Matrix.perronVec A k := rfl

/-- Factorization `edgeSensitivityCoeff A h k = A h k * wilkinsonMatrix A h k`. -/
theorem edgeSensitivityCoeff_eq_mul_wilkinsonMatrix {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (h k : ι) :
    edgeSensitivityCoeff A h k = A h k * Matrix.wilkinsonMatrix A h k := by
  rw [edgeSensitivityCoeff_def, Matrix.wilkinsonMatrix_apply, mul_assoc]

/-- Strict positivity of `edgeSensitivityCoeff A h k` on any positive edge of an irreducible
matrix. -/
theorem edgeSensitivityCoeff_pos {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    {h k : ι} (hAhk : 0 < A h k) : 0 < edgeSensitivityCoeff A h k := by
  rw [edgeSensitivityCoeff_eq_mul_wilkinsonMatrix]
  exact mul_pos hAhk (Matrix.wilkinsonMatrix_pos hA h k)

/-- Entrywise nonnegativity of `perturbedAdj A h k ε` for `ε ≤ 1` when `A` is nonnegative. -/
theorem perturbedAdj_nonneg {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h k : ι) {ε : ℝ} (hε : ε ≤ 1) (i j : ι) :
    0 ≤ perturbedAdj A h k ε i j := by
  rw [perturbedAdj_apply]
  split_ifs
  · exact mul_nonneg (sub_nonneg.mpr hε) (hA h k)
  · exact hA i j

/-- Entrywise upper bound `perturbedAdj A h k ε i j ≤ A i j` for `0 ≤ ε` and `0 ≤ A h k`. -/
theorem perturbedAdj_le {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ} (h k : ι)
    (hAhk : 0 ≤ A h k) {ε : ℝ} (hε : 0 ≤ ε) (i j : ι) :
    perturbedAdj A h k ε i j ≤ A i j := by
  rw [perturbedAdj_apply]
  split_ifs with hij
  · obtain ⟨rfl, rfl⟩ := hij; nlinarith
  · exact le_rfl

/-- Two-sided entrywise bounds `0 ≤ perturbedAdj A h k ε i j ≤ A i j` for `ε ∈ [0, 1]`. -/
theorem perturbedAdj_bounds {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h k : ι) {ε : ℝ} (hε : ε ∈ Icc 0 1) (i j : ι) :
    0 ≤ perturbedAdj A h k ε i j ∧ perturbedAdj A h k ε i j ≤ A i j :=
  ⟨perturbedAdj_nonneg hA h k hε.2 i j, perturbedAdj_le h k (hA h k) hε.1 i j⟩

private lemma isIrreducible_of_pos_imp {ι : Type*} {A B : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hB_nn : ∀ i j, 0 ≤ B i j)
    (hpos : ∀ i j, 0 < A i j → 0 < B i j) : B.IsIrreducible := by
  refine ⟨hB_nn, fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hA.connected u v
  have hmap : ∀ {w : ι} (q : @Quiver.Path ι (Matrix.toQuiver A) u w),
      ∃ q' : @Quiver.Path ι (Matrix.toQuiver B) u w,
        @Quiver.Path.length ι (Matrix.toQuiver B) u w q' =
          @Quiver.Path.length ι (Matrix.toQuiver A) u w q := by
    intro w q
    induction q with
    | nil => exact ⟨@Quiver.Path.nil ι (Matrix.toQuiver B) u, rfl⟩
    | @cons b c q e ih =>
      obtain ⟨q', hq'⟩ := ih
      exact ⟨@Quiver.Path.cons ι (Matrix.toQuiver B) u b c q' ⟨hpos b c e.down⟩,
        congrArg Nat.succ hq'⟩
  obtain ⟨p', hp'⟩ := hmap p
  exact ⟨p', hp'.symm ▸ hp⟩

/-- Irreducibility of `perturbedAdj A h k ε` for every `ε < 1` when `A` is irreducible. -/
theorem isIrreducible_perturbedAdj {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (h k : ι) {ε : ℝ} (hε : ε < 1) :
    (perturbedAdj A h k ε).IsIrreducible := by
  refine isIrreducible_of_pos_imp hA (perturbedAdj_nonneg hA.nonneg h k hε.le) fun i j hij ↦ ?_
  rw [perturbedAdj_apply]
  split_ifs with heq
  · obtain ⟨rfl, rfl⟩ := heq; exact mul_pos (sub_pos.mpr hε) hij
  · exact hij

/-- Strict positivity `0 < spectralImpact A h k ε` when `A` is irreducible, `0 < A h k`, and
`ε ∈ (0, 1]`. -/
theorem spectralImpact_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {h k : ι} (hAhk : 0 < A h k) {ε : ℝ}
    (hε : ε ∈ Ioc 0 1) : 0 < spectralImpact A h k ε := by
  rw [spectralImpact_def]
  have hρ_pos : 0 < Matrix.perronRoot A := Matrix.perronRoot_pos_of_isIrreducible hA
  have hlt : Matrix.perronRoot (perturbedAdj A h k ε) < Matrix.perronRoot A := by
    refine perronRoot_lt_of_edgeWeight_lt hA (perturbedAdj_nonneg hA.nonneg h k hε.2)
      (perturbedAdj_le h k hAhk.le hε.1.le) (h := h) (k := k) ?_
    have hval : perturbedAdj A h k ε h k = (1 - ε) * A h k := by
      rw [perturbedAdj_apply, ite_eq_left_iff.mpr fun hc ↦ (hc ⟨rfl, rfl⟩).elim]
    rw [hval]; nlinarith [hε.1, hAhk]
  exact div_pos (sub_pos.mpr hlt) hρ_pos

private lemma dotProduct_single_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v u : ι → ℝ) (p q : ι) :
    v ⬝ᵥ (Matrix.single p q (1 : ℝ) *ᵥ u) = v p * u q := by
  rw [dotProduct, Finset.sum_eq_single p]
  · simp [Matrix.mulVec, dotProduct, Matrix.single]
  · intro i _ hip
    have h0 : (Matrix.single p q (1 : ℝ) *ᵥ u) i = 0 := by
      simp [Matrix.mulVec, dotProduct, Matrix.single, hip.symm]
    simp [h0]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- **Exact first-order derivative of directed edge spectral impact**: for an irreducible matrix `A`
on a nonempty finite index type and any `(h, k)`, `ε ↦ spectralImpact A h k ε` is differentiable at
`0` with derivative `edgeSensitivityCoeff A h k * perronCondNumber A / perronRoot A`. -/
theorem hasDerivAt_spectralImpact {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (h k : ι) :
    HasDerivAt (spectralImpact A h k)
      (edgeSensitivityCoeff A h k * perronCondNumber A / Matrix.perronRoot A) 0 := by
  have hsupp : ∀ i j, A i j = 0 → directedEdgePerturb A h k i j = 0 := by
    intro i j hij; rw [directedEdgePerturb_apply]
    split_ifs with heq
    · obtain ⟨rfl, rfl⟩ := heq; simp [hij]
    · rfl
  have hd_ρ := hA.hasDerivAt_perronRoot_of_support hsupp
  have hdot : Matrix.perronVec Aᵀ ⬝ᵥ (directedEdgePerturb A h k *ᵥ Matrix.perronVec A) =
      -edgeSensitivityCoeff A h k := by
    rw [directedEdgePerturb_def, Matrix.smul_mulVec, dotProduct_smul, dotProduct_single_mulVec,
      smul_eq_mul, edgeSensitivityCoeff_def]
    ring
  have hd_pert : HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot (perturbedAdj A h k ε))
      (-(edgeSensitivityCoeff A h k * perronCondNumber A)) 0 :=
    hd_ρ.congr_deriv (by rw [hdot, perronCondNumber_def]; ring)
  have hd_num : HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot A -
      Matrix.perronRoot (perturbedAdj A h k ε))
      (edgeSensitivityCoeff A h k * perronCondNumber A) 0 := by
    simpa only [neg_neg] using hd_pert.const_sub (Matrix.perronRoot A)
  exact hd_num.div_const (Matrix.perronRoot A)

/-- Symmetric undirected edge perturbation matrix `E^{(S)}_{hk} = -a_{hk}(e_h e_kᵀ + e_k e_hᵀ)`. -/
def symmEdgePerturb {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) : Matrix ι ι ℝ :=
  -A h k • (Matrix.single h k (1 : ℝ) + Matrix.single k h (1 : ℝ))

/-- Definitional expansion of `symmEdgePerturb`. -/
theorem symmEdgePerturb_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) :
    symmEdgePerturb A h k = -A h k • (Matrix.single h k (1 : ℝ) + Matrix.single k h (1 : ℝ)) := rfl

/-- Entrywise formula for `symmEdgePerturb`. -/
@[simp, grind =]
theorem symmEdgePerturb_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k i j : ι) :
    symmEdgePerturb A h k i j =
      -A h k * ((if i = h ∧ j = k then 1 else 0) + (if i = k ∧ j = h then 1 else 0)) := by
  rw [symmEdgePerturb_def, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
    Matrix.single_apply, smul_eq_mul]
  have heq1 : (h = i ∧ k = j) ↔ (i = h ∧ j = k) := by rw [eq_comm, @eq_comm _ k j]
  have heq2 : (k = i ∧ h = j) ↔ (i = k ∧ j = h) := by rw [eq_comm, @eq_comm _ h j]
  simp only [heq1, heq2]

/-- `symmEdgePerturb A h k` is always a symmetric matrix. -/
theorem isSymm_symmEdgePerturb {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) :
    (symmEdgePerturb A h k).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, symmEdgePerturb_apply]
  have h1 : (j = h ∧ i = k) ↔ (i = k ∧ j = h) := and_comm
  have h2 : (j = k ∧ i = h) ↔ (i = h ∧ j = k) := and_comm
  simp only [h1, h2]; ring

/-- Symmetrically perturbed adjacency matrix `A + ε E^{(S)}_{hk}`. -/
def symmPerturbedAdj {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) (ε : ℝ) :
    Matrix ι ι ℝ :=
  A + ε • symmEdgePerturb A h k

/-- Definitional expansion of `symmPerturbedAdj`. -/
theorem symmPerturbedAdj_def {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) (ε : ℝ) :
    symmPerturbedAdj A h k ε = A + ε • symmEdgePerturb A h k := rfl

/-- Entrywise formula for `symmPerturbedAdj`. -/
@[simp, grind =]
theorem symmPerturbedAdj_apply {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) (ε : ℝ)
    (i j : ι) :
    symmPerturbedAdj A h k ε i j =
      A i j + ε * (-A h k *
        ((if i = h ∧ j = k then 1 else 0) + (if i = k ∧ j = h then 1 else 0))) := by
  rw [symmPerturbedAdj_def, Matrix.add_apply, Matrix.smul_apply, symmEdgePerturb_apply, smul_eq_mul]

/-- At `ε = 0`, `symmPerturbedAdj A h k 0 = A`. -/
@[simp, grind =]
theorem symmPerturbedAdj_zero {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℝ) (h k : ι) :
    symmPerturbedAdj A h k 0 = A := by
  ext i j; simp

/-- Symmetry preservation: `symmPerturbedAdj A h k ε` is symmetric whenever `A` is symmetric. -/
theorem isSymm_symmPerturbedAdj {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ} (hAs : A.IsSymm)
    (h k : ι) (ε : ℝ) : (symmPerturbedAdj A h k ε).IsSymm :=
  hAs.add ((isSymm_symmEdgePerturb A h k).smul ε)

private lemma symmPerturbedAdj_apply_of_isSymm_of_ne {ι : Type*} [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAs : A.IsSymm) {h k : ι} (hne : h ≠ k) (ε : ℝ) (i j : ι) :
    symmPerturbedAdj A h k ε i j =
      if (i = h ∧ j = k) ∨ (i = k ∧ j = h) then (1 - ε) * A i j else A i j := by
  rw [symmPerturbedAdj_apply]
  by_cases h1 : i = h ∧ j = k
  · obtain ⟨rfl, rfl⟩ := h1
    have h2 : ¬(i = j ∧ j = i) := fun hc ↦ hne hc.1
    rw [ite_eq_left_iff.mpr fun hc ↦ (hc ⟨rfl, rfl⟩).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inl ⟨rfl, rfl⟩)).elim]
    ring
  · by_cases h2 : i = k ∧ j = h
    · obtain ⟨rfl, rfl⟩ := h2
      have hkh : A j i = A i j := hAs.apply i j
      rw [ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc ⟨rfl, rfl⟩).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inr ⟨rfl, rfl⟩)).elim, hkh]
      ring
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h1 hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (h2 hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (hc.elim h1 h2).elim]
      ring

/-- Entrywise bounds `0 ≤ symmPerturbedAdj A h k ε i j ≤ A i j` for symmetric nonnegative `A`,
`h ≠ k`, and `ε ∈ [0, 1]`. -/
theorem symmPerturbedAdj_bounds {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hAs : A.IsSymm) (hA : ∀ i j, 0 ≤ A i j) {h k : ι} (hne : h ≠ k) {ε : ℝ} (hε : ε ∈ Icc 0 1)
    (i j : ι) :
    0 ≤ symmPerturbedAdj A h k ε i j ∧ symmPerturbedAdj A h k ε i j ≤ A i j := by
  rw [symmPerturbedAdj_apply_of_isSymm_of_ne hAs hne ε i j]
  split_ifs
  · exact ⟨mul_nonneg (sub_nonneg.mpr hε.2) (hA i j), by nlinarith [hε.1, hA i j]⟩
  · exact ⟨hA i j, le_rfl⟩

/-- Irreducibility preservation for `symmPerturbedAdj A h k ε` when `A` is symmetric and
irreducible, `h ≠ k`, and `ε < 1`. -/
theorem isIrreducible_symmPerturbedAdj {ι : Type*} [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) (hAs : A.IsSymm) {h k : ι} (hne : h ≠ k) {ε : ℝ} (hε : ε < 1) :
    (symmPerturbedAdj A h k ε).IsIrreducible := by
  refine isIrreducible_of_pos_imp hA (fun i j ↦ ?_) fun i j hij ↦ ?_
  · rw [symmPerturbedAdj_apply_of_isSymm_of_ne hAs hne ε i j]
    split_ifs
    · exact mul_nonneg (sub_nonneg.mpr hε.le) (hA.nonneg i j)
    · exact hA.nonneg i j
  · rw [symmPerturbedAdj_apply_of_isSymm_of_ne hAs hne ε i j]
    split_ifs
    · exact mul_pos (sub_pos.mpr hε) hij
    · exact hij

/-- Relative spectral impact `(ρ(A) - ρ(A + ε E^{(S)}_{hk})) / ρ(A)` of perturbing undirected
edge `{h, k}`. -/
noncomputable def symmSpectralImpact {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h k : ι) (ε : ℝ) : ℝ :=
  (Matrix.perronRoot A - Matrix.perronRoot (symmPerturbedAdj A h k ε)) / Matrix.perronRoot A

/-- Definitional expansion of `symmSpectralImpact`. -/
theorem symmSpectralImpact_def {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h k : ι) (ε : ℝ) :
    symmSpectralImpact A h k ε =
      (Matrix.perronRoot A - Matrix.perronRoot (symmPerturbedAdj A h k ε)) / Matrix.perronRoot A :=
  rfl

/-- At `ε = 0`, `symmSpectralImpact A h k 0 = 0`. -/
@[simp, grind =]
theorem symmSpectralImpact_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (h k : ι) : symmSpectralImpact A h k 0 = 0 := by
  simp [symmSpectralImpact_def]

/-- Symmetric undirected edge sensitivity coefficient `α_{hk} = 2 a_{hk} u_h u_k`. -/
noncomputable def symmEdgeSensitivityCoeff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (h k : ι) : ℝ :=
  2 * A h k * Matrix.perronVec A h * Matrix.perronVec A k

/-- Definitional expansion of `symmEdgeSensitivityCoeff`. -/
theorem symmEdgeSensitivityCoeff_def {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (h k : ι) :
    symmEdgeSensitivityCoeff A h k = 2 * A h k * Matrix.perronVec A h * Matrix.perronVec A k := rfl

/-- Strict positivity of `symmEdgeSensitivityCoeff A h k` on any positive edge of an irreducible
matrix. -/
theorem symmEdgeSensitivityCoeff_pos {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {h k : ι} (hAhk : 0 < A h k) :
    0 < symmEdgeSensitivityCoeff A h k := by
  rw [symmEdgeSensitivityCoeff_def]
  exact mul_pos (mul_pos (mul_pos two_pos hAhk) (Matrix.perronVec_pos hA h))
    (Matrix.perronVec_pos hA k)

/-- Strict positivity `0 < symmSpectralImpact A h k ε` for symmetric irreducible `A`, `h ≠ k`,
`0 < A h k`, and `ε ∈ (0, 1]`. -/
theorem symmSpectralImpact_pos {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hAs : A.IsSymm) {h k : ι} (hne : h ≠ k)
    (hAhk : 0 < A h k) {ε : ℝ} (hε : ε ∈ Ioc 0 1) :
    0 < symmSpectralImpact A h k ε := by
  rw [symmSpectralImpact_def]
  have hρ_pos : 0 < Matrix.perronRoot A := Matrix.perronRoot_pos_of_isIrreducible hA
  have hbds := symmPerturbedAdj_bounds hAs hA.nonneg hne ⟨hε.1.le, hε.2⟩
  have hlt : Matrix.perronRoot (symmPerturbedAdj A h k ε) < Matrix.perronRoot A := by
    refine perronRoot_lt_of_edgeWeight_lt hA (fun i j ↦ (hbds i j).1) (fun i j ↦ (hbds i j).2)
      (h := h) (k := k) ?_
    rw [symmPerturbedAdj_apply_of_isSymm_of_ne hAs hne ε h k,
      ite_eq_left_iff.mpr fun hc ↦ (hc (Or.inl ⟨rfl, rfl⟩)).elim]
    nlinarith [hε.1, hAhk]
  exact div_pos (sub_pos.mpr hlt) hρ_pos

/-- **Exact first-order derivative of symmetric undirected edge spectral impact**: for a symmetric
irreducible matrix `A` on a nonempty finite index type and any `h, k`, `ε ↦ symmSpectralImpact A h k
ε` has derivative `symmEdgeSensitivityCoeff A h k / perronRoot A` at `0`. -/
theorem hasDerivAt_symmSpectralImpact {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) (hAs : A.IsSymm) (h k : ι) :
    HasDerivAt (symmSpectralImpact A h k)
      (symmEdgeSensitivityCoeff A h k / Matrix.perronRoot A) 0 := by
  have hsupp : ∀ i j, A i j = 0 → symmEdgePerturb A h k i j = 0 := by
    intro i j hij; rw [symmEdgePerturb_apply]
    by_cases h1 : i = h ∧ j = k
    · obtain ⟨rfl, rfl⟩ := h1; simp [hij]
    · by_cases h2 : i = k ∧ j = h
      · obtain ⟨rfl, rfl⟩ := h2
        have hkh : A j i = A i j := hAs.apply i j
        simp [hkh, hij]
      · simp [h1, h2]
  have hd_ρ := hA.hasDerivAt_perronRoot_of_support hsupp
  have hdot : Matrix.perronVec Aᵀ ⬝ᵥ (symmEdgePerturb A h k *ᵥ Matrix.perronVec A) =
      -symmEdgeSensitivityCoeff A h k := by
    rw [hAs.eq, symmEdgePerturb_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
      dotProduct_add, dotProduct_single_mulVec, dotProduct_single_mulVec, smul_eq_mul,
      symmEdgeSensitivityCoeff_def]
    ring
  have hd_pert : HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot (symmPerturbedAdj A h k ε))
      (-symmEdgeSensitivityCoeff A h k) 0 :=
    hd_ρ.congr_deriv (by rw [hdot, hAs.eq, Matrix.perronVec_dotProduct_self hA, div_one])
  have hd_num : HasDerivAt (fun ε : ℝ ↦ Matrix.perronRoot A -
      Matrix.perronRoot (symmPerturbedAdj A h k ε))
      (symmEdgeSensitivityCoeff A h k) 0 := by
    simpa only [neg_neg] using hd_pert.const_sub (Matrix.perronRoot A)
  exact hd_num.div_const (Matrix.perronRoot A)

end SpectralImpact

/-! ### 4. Spectral Norm Power Bounds, Walk Enumeration, and Frobenius Row/Column Bounds -/

section SpectralPowerBounds

open scoped Matrix.Norms.L2Operator

private lemma map_ofReal_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero => ext i j; by_cases hij : i = j <;> simp [hij]
  | succ k ih => rw [pow_succ, pow_succ, ih]; ext i j; simp [Matrix.mul_apply]

/-- Complexifying a real matrix preserves its Euclidean spectral operator norm. -/
theorem l2_opNorm_map_ofReal_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    ‖M.map Complex.ofReal‖ = ‖M‖ := by
  set Mℂ : Matrix ι ι ℂ := M.map Complex.ofReal
  refine le_antisymm ?_ ?_
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun z ↦ ?_
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z.ofLp i).re)
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ (z.ofLp i).im)
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hMz_sq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Mℂ z‖ ^ 2 =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x‖ ^ 2 +
          ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.normSq_eq_norm_sq]
      have hre : ((Mℂ *ᵥ z.ofLp) i).re = (M *ᵥ x.ofLp) i := by
        simp [Mℂ, x, Matrix.mulVec, dotProduct]
      have him : ((Mℂ *ᵥ z.ofLp) i).im = (M *ᵥ y.ofLp) i := by
        simp [Mℂ, y, Matrix.mulVec, dotProduct]
      change Complex.normSq ((Mℂ *ᵥ z.ofLp) i) = ((M *ᵥ x.ofLp) i) ^ 2 + ((M *ᵥ y.ofLp) i) ^ 2
      rw [Complex.normSq_apply, hre, him]; ring
    have hx_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 := by
      have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M) x
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
    have hy_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M y‖ ^ 2 ≤ ‖M‖ ^ 2 * ‖y‖ ^ 2 := by
      have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M) y
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ 2)
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg M) (norm_nonneg z))).mp ?_
    calc ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Mℂ z‖ ^ 2
        ≤ ‖M‖ ^ 2 * ‖x‖ ^ 2 + ‖M‖ ^ 2 * ‖y‖ ^ 2 := by linarith [hMz_sq, hx_le, hy_le]
      _ = ‖M‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by ring
      _ = (‖M‖ * ‖z‖) ^ 2 := by rw [← hz_sq, mul_pow]
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Mℂ) fun x ↦ ?_
    let xℂ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ (x.ofLp i : ℂ))
    have hx_eq : ‖xℂ‖ = ‖x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ‖(x.ofLp i : ℂ)‖ ^ 2 = (x.ofLp i) ^ 2
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hMx_eq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) M x‖ =
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Mℂ xℂ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (Mℂ *ᵥ xℂ.ofLp) i = ((M *ᵥ x.ofLp) i : ℂ) := by
        simp [Mℂ, xℂ, Matrix.mulVec, dotProduct]
      change ((M *ᵥ x.ofLp) i) ^ 2 = ‖(Mℂ *ᵥ xℂ.ofLp) i‖ ^ 2
      rw [hi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hMx_eq, ← hx_eq]
    have h := ContinuousLinearMap.le_opNorm (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) Mℂ) xℂ
    rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

/-- **Universal lower bound `ρ(A)^k ≤ ‖A^k‖`** in the Euclidean spectral operator norm. -/
theorem perronRoot_pow_le_l2_opNorm_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    Matrix.perronRoot A ^ k ≤ ‖A ^ k‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hρ : Matrix.perronRoot A = gelfandRadius (A.map Complex.ofReal) := by
      rw [Matrix.perronRoot_def, spectrum.spectralRadius_eq_gelfandRadius,
        ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]
    rw [hρ, ← l2_opNorm_map_ofReal_eq (A ^ k), ← map_ofReal_pow]
    exact gelfandRadius_pow_le_norm_pow (A.map Complex.ofReal) hk.ne'

private lemma conj_diagonal_pow {ι K : Type*} [Fintype ι] [DecidableEq ι] [CommRing K]
    {X : Matrix ι ι K} (hX : IsUnit X) (d : ι → K) (k : ℕ) :
    (X * Matrix.diagonal d * X⁻¹) ^ k = X * Matrix.diagonal (d ^ k) * X⁻¹ := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    have hd1 : Matrix.diagonal (1 : ι → K) = 1 := Matrix.diagonal_one
    rw [hd1, Matrix.mul_one, Matrix.mul_nonsing_inv X hdet]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (X * Matrix.diagonal (d ^ k) * X⁻¹) * (X * Matrix.diagonal d * X⁻¹)
        = X * Matrix.diagonal (d ^ k) * (X⁻¹ * X) * Matrix.diagonal d * X⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = X * (Matrix.diagonal (d ^ k) * Matrix.diagonal d) * X⁻¹ := by
            rw [Matrix.nonsing_inv_mul X hdet, Matrix.mul_one, Matrix.mul_assoc X]
      _ = X * Matrix.diagonal (d ^ k * d) * X⁻¹ := by rw [Matrix.diagonal_mul_diagonal]; rfl

private lemma norm_diag_entry_le_perronRoot_of_conj_complex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {A : Matrix ι ι ℝ} {X : Matrix ι ι ℂ} {d : ι → ℂ} (hX : IsUnit X)
    (hA : A.map Complex.ofReal = X * Matrix.diagonal d * X⁻¹) (i : ι) :
    ‖d i‖ ≤ Matrix.perronRoot A := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  let v : ι → ℂ := X *ᵥ Pi.single i 1
  have hXinv_v : X⁻¹ *ᵥ v = Pi.single i 1 := by
    dsimp [v]; rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul X hdet, Matrix.one_mulVec]
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 : (Pi.single i (1 : ℂ) : ι → ℂ) i = 0 := by
      rw [← hXinv_v, hv0, Matrix.mulVec_zero, Pi.zero_apply]
    simp at h1
  have hAv : A.map Complex.ofReal *ᵥ v = d i • v := by
    have hps : Pi.single i (d i) = d i • Pi.single i (1 : ℂ) := by
      ext j; by_cases hij : j = i <;> simp [hij]
    calc A.map Complex.ofReal *ᵥ v
        = (X * Matrix.diagonal d) *ᵥ (X⁻¹ *ᵥ v) := by rw [hA, ← Matrix.mulVec_mulVec]
      _ = X *ᵥ (Matrix.diagonal d *ᵥ Pi.single i 1) := by rw [hXinv_v, Matrix.mulVec_mulVec]
      _ = X *ᵥ (d i • Pi.single i 1) := by rw [Matrix.diagonal_mulVec_single, mul_one, hps]
      _ = d i • v := by rw [Matrix.mulVec_smul]
  have hmem : d i ∈ spectrum ℂ (A.map Complex.ofReal) :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hAv⟩
  have hle : (‖d i‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map Complex.ofReal) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun (z : ℂ) (_ : z ∈ spectrum ℂ _) ↦ (‖z‖₊ : ℝ≥0∞)) (d i) hmem
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A, ENNReal.coe_nnreal_eq,
    coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)).mp hle

/-- **Complex-diagonalizable spectral power sandwich**: if `A.map Complex.ofReal = X * diag(d) *
X⁻¹` for nonsingular `X : Matrix ι ι ℂ`, then `ρ(A)^k ≤ ‖A^k‖ ≤ κ(X) ρ(A)^k` for all `k : ℕ`. -/
theorem l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_complex {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℝ} {X : Matrix ι ι ℂ} {d : ι → ℂ}
    (hX : IsUnit X) (hA : A.map Complex.ofReal = X * Matrix.diagonal d * X⁻¹) (k : ℕ) :
    Matrix.perronRoot A ^ k ≤ ‖A ^ k‖ ∧ ‖A ^ k‖ ≤ X.l2CondNumber * Matrix.perronRoot A ^ k := by
  refine ⟨perronRoot_pow_le_l2_opNorm_pow A k, ?_⟩
  rw [← l2_opNorm_map_ofReal_eq (A ^ k), ← map_ofReal_pow, hA, conj_diagonal_pow hX d k]
  have hdk_le : ‖d ^ k‖ ≤ Matrix.perronRoot A ^ k := by
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg (Matrix.perronRoot_nonneg A) k)).mpr fun i ↦ ?_
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_diag_entry_le_perronRoot_of_conj_complex hX hA i) k
  calc ‖X * Matrix.diagonal (d ^ k) * X⁻¹‖
      ≤ ‖X * Matrix.diagonal (d ^ k)‖ * ‖X⁻¹‖ := norm_mul_le _ _
    _ ≤ ‖X‖ * ‖Matrix.diagonal (d ^ k)‖ * ‖X⁻¹‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ = X.l2CondNumber * ‖d ^ k‖ := by rw [Matrix.l2_opNorm_diagonal, X.l2CondNumber_def]; ring
    _ ≤ X.l2CondNumber * Matrix.perronRoot A ^ k :=
        mul_le_mul_of_nonneg_left hdk_le X.l2CondNumber_nonneg

/-- **Real-diagonalizable spectral power sandwich**: if `A = X * diag(d) * X⁻¹` for nonsingular
`X : Matrix ι ι ℝ`, then `ρ(A)^k ≤ ‖A^k‖ ≤ κ(X) ρ(A)^k` for all `k : ℕ`. -/
theorem l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_real {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {A X : Matrix ι ι ℝ} {d : ι → ℝ} (hX : IsUnit X)
    (hA : A = X * Matrix.diagonal d * X⁻¹) (k : ℕ) :
    Matrix.perronRoot A ^ k ≤ ‖A ^ k‖ ∧ ‖A ^ k‖ ≤ X.l2CondNumber * Matrix.perronRoot A ^ k := by
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  let Xℂ : Matrix ι ι ℂ := X.map Complex.ofReal
  let Xinvℂ : Matrix ι ι ℂ := X⁻¹.map Complex.ofReal
  have hmul_r : Xℂ * Xinvℂ = 1 := by
    have h1 : X * X⁻¹ = 1 := Matrix.mul_nonsing_inv X hdet
    ext i j
    have hij := congr_fun (congr_fun h1 i) j
    have hsum : (Xℂ * Xinvℂ) i j = ((X * X⁻¹) i j : ℂ) := by
      simp [Xℂ, Xinvℂ, Matrix.mul_apply]
    rw [hsum, hij]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hXℂ_unit : IsUnit Xℂ := isUnit_iff_exists_inv.mpr ⟨Xinvℂ, hmul_r⟩
  have hXℂ_inv : Xℂ⁻¹ = Xinvℂ := Matrix.inv_eq_right_inv hmul_r
  have hAℂ : A.map Complex.ofReal = Xℂ * Matrix.diagonal (fun i ↦ (d i : ℂ)) * Xℂ⁻¹ := by
    rw [hXℂ_inv, hA]
    ext i j; simp [Xℂ, Xinvℂ, Matrix.mul_apply, Matrix.diagonal_apply]
  have hcond : Xℂ.l2CondNumber = X.l2CondNumber := by
    rw [Xℂ.l2CondNumber_def, X.l2CondNumber_def, hXℂ_inv, l2_opNorm_map_ofReal_eq,
      l2_opNorm_map_ofReal_eq]
  simpa only [hcond] using l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_complex hXℂ_unit hAℂ k

/-- **Symmetric spectral power identity**: for every symmetric real matrix `A` on a nonempty finite
index type and every `k : ℕ`, `‖A^k‖ = ρ(A)^k`. -/
theorem l2_opNorm_pow_eq_perronRoot_pow_of_isSymm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hAs : A.IsSymm) (k : ℕ) :
    ‖A ^ k‖ = Matrix.perronRoot A ^ k := by
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hAs
  let U : Matrix.unitaryGroup ι ℝ := hH.eigenvectorUnitary
  have hU_mul : (U : Matrix ι ι ℝ) * (star U : Matrix ι ι ℝ) = 1 := Unitary.coe_mul_star_self U
  have hU_unit : IsUnit (U : Matrix ι ι ℝ) := isUnit_iff_exists_inv.mpr ⟨_, hU_mul⟩
  have hU_inv : (U : Matrix ι ι ℝ)⁻¹ = (star U : Matrix ι ι ℝ) := Matrix.inv_eq_right_inv hU_mul
  have hdiag : A = (U : Matrix ι ι ℝ) * Matrix.diagonal hH.eigenvalues * (U : Matrix ι ι ℝ)⁻¹ := by
    rw [hU_inv]
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hH.spectral_theorem
  obtain ⟨hle, hge⟩ := l2_opNorm_pow_le_l2CondNumber_mul_perronRoot_pow_real hU_unit hdiag k
  rw [Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup U.2, one_mul] at hge
  exact le_antisymm hge hle

end SpectralPowerBounds

section WalkCountingAndFrobenius

/-- In an unweighted directed graph `D`, entry `(i, j)` of `(D.adjMatrix ℝ)^k` equals the number of
length-`k` directed walks from `i` to `j`. -/
theorem digraph_adjMatrix_pow_apply_eq_card_walk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Digraph ι) (k : ℕ) (i j : ι) :
    (D.adjMatrix ℝ ^ k) i j =
      (Fintype.card {p : TauCeti.ArrowWalk D.AdjHom i j // p.length = k} : ℝ) :=
  D.adjMatrix_pow_apply_eq_card_walk ℝ k i j

/-- **Weighted walk expansion of matrix powers**: for any real matrix `A`, `(A^k)_{ij}` equals the
sum over all `(k + 1)`-node sequences from `i` to `j` of the product of traversed edge weights. -/
theorem pow_apply_eq_sum_weightedWalks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) (i j : ι) :
    (A ^ k) i j =
      ∑ w : {w : Fin (k + 1) → ι // w 0 = i ∧ w (Fin.last k) = j},
        ∏ p : Fin k, A (w.1 p.castSucc) (w.1 p.succ) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero]
    simp only [Fin.last_zero, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      let uInst : Unique {w : Fin 1 → ι // w 0 = i ∧ w 0 = i} :=
        { default := ⟨fun _ ↦ i, rfl, rfl⟩
          uniq := fun ⟨w, hw, _⟩ ↦ Subtype.ext <| funext fun x ↦ by
            change w x = i
            rw [Fin.eq_zero x, hw] }
      have hcard : Fintype.card {w : Fin 1 → ι // w 0 = i ∧ w 0 = i} = 1 :=
        @Fintype.card_unique _ uInst _
      rw [hcard, Nat.cast_one]
    · rw [Matrix.one_apply_ne hij]
      have hemp : IsEmpty {w : Fin 1 → ι // w 0 = i ∧ w 0 = j} :=
        ⟨fun ⟨w, hi, hj⟩ ↦ hij (hi.symm.trans hj)⟩
      rw [@Fintype.card_eq_zero _ _ hemp, Nat.cast_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hstep (m : ι) : (A ^ k) i m * A m j =
        ∑ u : {u : Fin (k + 1) → ι // u 0 = i ∧ u (Fin.last k) = m},
          (∏ p : Fin k, A (u.1 p.castSucc) (u.1 p.succ)) * A m j := by
      rw [ih i m, Finset.sum_mul]
    simp_rw [hstep]
    let stepEquiv :
        {u : Fin (k + 1) → ι // u 0 = i} ≃
          {w : Fin (k + 2) → ι // w 0 = i ∧ w (Fin.last (k + 1)) = j} :=
      { toFun := fun ⟨u, hu0⟩ ↦
          ⟨@Fin.snoc (k + 1) (fun _ ↦ ι) u j, by
            change @Fin.snoc (k + 1) (fun _ ↦ ι) u j (0 : Fin (k + 1)).castSucc = i
            rw [Fin.snoc_castSucc, hu0],
            Fin.snoc_last _ _⟩
        invFun := fun ⟨w, hw0, _⟩ ↦
          ⟨Fin.init w, by change w (0 : Fin (k + 1)).castSucc = i; exact hw0⟩
        left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (@Fin.init_snoc (k + 1) (fun _ ↦ ι) j u)
        right_inv := fun ⟨w, _, hwlast⟩ ↦
          Subtype.ext (by simpa only [hwlast] using Fin.snoc_init_self w) }
    let fiberEquiv :
        (Σ m : ι, {u : Fin (k + 1) → ι // u 0 = i ∧ u (Fin.last k) = m}) ≃
          {u : Fin (k + 1) → ι // u 0 = i} :=
      { toFun := fun ⟨_, u, hu0, _⟩ ↦ ⟨u, hu0⟩
        invFun := fun ⟨u, hu0⟩ ↦ ⟨u (Fin.last k), u, hu0, rfl⟩
        left_inv := fun ⟨_, _, _, hulast⟩ ↦ by subst hulast; rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← Fintype.sum_sigma (f := fun s : Σ m : ι,
        {u : Fin (k + 1) → ι // u 0 = i ∧ u (Fin.last k) = m} ↦
        (∏ p : Fin k, A (s.2.1 p.castSucc) (s.2.1 p.succ)) * A s.1 j)]
    refine Fintype.sum_equiv (fiberEquiv.trans stepEquiv) _ _ fun ⟨m, u, hu0, hulast⟩ ↦ ?_
    have hval : ((fiberEquiv.trans stepEquiv) ⟨m, ⟨u, hu0, hulast⟩⟩).1 =
        @Fin.snoc (k + 1) (fun _ ↦ ι) u j := rfl
    rw [hval, Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun q _ ↦ ?_
      have h1 : @Fin.snoc (k + 1) (fun _ ↦ ι) u j q.castSucc.castSucc = u q.castSucc :=
        Fin.snoc_castSucc _ _ _
      have hsucc : q.castSucc.succ = q.succ.castSucc := Fin.ext rfl
      have h2 : @Fin.snoc (k + 1) (fun _ ↦ ι) u j q.castSucc.succ = u q.succ := by
        rw [hsucc, Fin.snoc_castSucc]
      rw [h1, h2]
    · have h1 : @Fin.snoc (k + 1) (fun _ ↦ ι) u j (Fin.last k).castSucc = m := by
        rw [Fin.snoc_castSucc, hulast]
      have h2 : @Fin.snoc (k + 1) (fun _ ↦ ι) u j (Fin.last k).succ = j := by
        rw [Fin.succ_last, Fin.snoc_last]
      rw [h1, h2]

section FrobeniusDecompositions

open scoped Matrix.Norms.Frobenius

/-- Squared Frobenius norm as the sum of squared Euclidean norms of the rows of `A`. -/
theorem frobenius_norm_sq_eq_sum_row_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ i : ι, ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Squared Frobenius norm as the sum of squared Euclidean norms of the columns of `A`. -/
theorem frobenius_norm_sq_eq_sum_col_norm_sq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ^ 2 = ∑ j : ι, ‖WithLp.toLp 2 (fun i ↦ A i j)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_sum_row_norm_sq]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

/-- Reducing entrywise magnitudes (in particular reducing nonnegative edge weights or removing a
row/column) does not increase the Frobenius norm. -/
theorem frobenius_norm_le_of_abs_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hBA : ∀ i j, |B i j| ≤ |A i j|) : ‖B‖ ≤ ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg B) (norm_nonneg A)).mp ?_
  rw [frobenius_norm_sq_eq_sum_row_norm_sq, frobenius_norm_sq_eq_sum_row_norm_sq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hBA i j) 2

private lemma frobenius_norm_eq_sqrt_sum_sq_aux {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) :
    ‖A‖ = Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) := by
  refine (sq_eq_sq₀ (norm_nonneg A) (Real.sqrt_nonneg _)).mp ?_
  have hrhs : Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) ^ 2 = ∑ i : ι, ∑ j : ι, A i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [frobenius_norm_sq_eq_sum_row_norm_sq, hrhs]
  exact Finset.sum_congr rfl fun i _ ↦ EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (A i))

end FrobeniusDecompositions

section SpectralFrobeniusChain

open scoped Matrix.Norms.L2Operator

/-- **Chain of spectral-radius, Euclidean operator-norm, and Frobenius-norm bounds**:
`ρ(A) ≤ ‖A‖ ≤ ‖A‖_F = √(∑_{i,j} a_{ij}^2)`. -/
theorem perronRoot_le_l2_opNorm_le_frobenius_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] (A : Matrix ι ι ℝ) :
    Matrix.perronRoot A ≤ ‖A‖ ∧
      ‖A‖ ≤ @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A ∧
      @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A =
        Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) := by
  have h1 : Matrix.perronRoot A ≤ ‖A‖ := by
    simpa only [pow_one] using perronRoot_pow_le_l2_opNorm_pow A 1
  have h2 : ‖A‖ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul A).1
  have hfrob : @Norm.norm (Matrix ι ι ℝ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A =
      Real.sqrt (∑ i : ι, ∑ j : ι, A i j ^ 2) := frobenius_norm_eq_sqrt_sum_sq_aux A
  exact ⟨h1, hfrob.symm ▸ h2, hfrob⟩

end SpectralFrobeniusChain

end WalkCountingAndFrobenius

end Papers.arxiv_2103_00247
