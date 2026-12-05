module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sikun Xu, Ruoyi Ma, Daniel K. Molzahn,
   Hassan Hijazi, Cédric Josz, "Verifying Global Optimality of Candidate Solutions to Polynomial
   Optimization Problems using a Determinant Relaxation Hierarchy", arXiv:2101.00621,
   https://arxiv.org/abs/2101.00621. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00621.BasisAndJacobi

import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# KKT Systems, Rank-One Collapse, and Global Optimality Certification

This module formalizes the nonlinear and linear KKT systems (`\eqref{eq:nonlin_feasibility}`,
`\eqref{eq:lp_feasibility}`), rank-one minor/comatrix collapse, Lasserre's non-convex
representation KKT sufficiency theorem (Footnote 3), and the global optimality certification
theorems in Section II of Xu, Ma, Molzahn, Hijazi, and Josz, *Verifying Global Optimality of
Candidate Solutions to Polynomial Optimization Problems using a Determinant Relaxation Hierarchy*
(`arXiv:2101.00621v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2101.00621».DetKKTMultipliers`,
  `Papers.«arxiv-2101.00621».lasserreDetLagrangian`,
  `Papers.«arxiv-2101.00621».detStationarityResidual`,
  `Papers.«arxiv-2101.00621».SatisfiesNonlinDetKKT`,
  `Papers.«arxiv-2101.00621».SatisfiesLinearDetKKT`.
- `Papers.«arxiv-2101.00621».principalMinor_lasserreMomentMatrix_candidate_eq_zero`,
  `Papers.«arxiv-2101.00621».principalComatrix_lasserreMomentMatrix_candidate_eq_zero`,
  `Papers.«arxiv-2101.00621».principalMinor_lasserreLocalizingMatrix_candidate_eq_zero`,
  `Papers.«arxiv-2101.00621».principalComatrix_lasserreLocalizingMatrix_candidate_eq_zero`,
  `Papers.«arxiv-2101.00621».satisfiesNonlinDetKKT_candidate_iff_satisfiesLinearDetKKT`.
- `Papers.«arxiv-2101.00621».isMinOn_of_convex_set_kkt`,
  `Papers.«arxiv-2101.00621».isMinOn_lasserreDetFeasible_of_satisfiesNonlinDetKKT`,
  `Papers.«arxiv-2101.00621».isGlobalMin_of_satisfiesLinearDetKKT`,
  `Papers.«arxiv-2101.00621».certify_globalMin_of_exists_linearDetKKT`.

## Source correspondence

- Section II (`\eqref{eq:nonlin_feasibility}`, `\eqref{eq:lp_feasibility}`, Footnote 3):
  `DetKKTMultipliers`, `lasserreDetLagrangian`, `detStationarityResidual`,
  `SatisfiesNonlinDetKKT`, `SatisfiesLinearDetKKT`,
  `principalMinor_lasserreMomentMatrix_candidate_eq_zero`,
  `principalComatrix_lasserreMomentMatrix_candidate_eq_zero`,
  `satisfiesNonlinDetKKT_candidate_iff_satisfiesLinearDetKKT`, `isMinOn_of_convex_set_kkt`,
  `isGlobalMin_of_satisfiesLinearDetKKT`, `certify_globalMin_of_exists_linearDetKKT`.

## Formalization Notes

- None.
-/

@[expose] public section

open MvPolynomial Optimization.SumOfSquares
open scoped Matrix Topology

namespace Papers.arxiv_2101_00621

/-- Bundle of KKT dual multipliers `(λ, λ_{0, I}, λ_{i, J_i})` for the order-`d` determinant
relaxation of `P`. -/
@[ext]
structure DetKKTMultipliers {n m : ℕ} (P : PolyOptProblem n m) (d : ℕ) where
  /-- Scalar multiplier `λ` associated with `y_0 = 1`. -/
  lamEq : ℝ
  /-- Multipliers `λ_{0, I}` associated with nonempty principal minors `det_I(M_d(y)) ≥ 0`. -/
  lamMom : Finset (BoundedDegreeIndex (Fin n) d) → ℝ
  /-- Multipliers `λ_{i, J_i}` associated with nonempty localizing principal minors. -/
  lamLoc : ∀ i : Fin m,
    Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) → ℝ

section KKTCertification

variable {n m d : ℕ}

/-- Dual nonnegativity `λ_{0, I} ≥ 0` and `λ_{i, J} ≥ 0` for all nonempty `I, J`. -/
def DetKKTMultipliers.Nonneg {P : PolyOptProblem n m} (μ : DetKKTMultipliers P d) : Prop :=
  (∀ I : Finset (BoundedDegreeIndex (Fin n) d), I.Nonempty → 0 ≤ μ.lamMom I) ∧
  ∀ (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))),
    J.Nonempty → 0 ≤ μ.lamLoc i J

@[simp, grind =]
theorem DetKKTMultipliers.nonneg_iff {P : PolyOptProblem n m} {μ : DetKKTMultipliers P d} :
    μ.Nonneg ↔ (∀ I : Finset (BoundedDegreeIndex (Fin n) d), I.Nonempty → 0 ≤ μ.lamMom I) ∧
      ∀ (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))),
        J.Nonempty → 0 ≤ μ.lamLoc i J := Iff.rfl

/-- Full nonlinear complementary slackness of `μ` at `y : MomentVec n d`. -/
def DetKKTMultipliers.ComplSlack {P : PolyOptProblem n m} (μ : DetKKTMultipliers P d)
    (y : MomentVec n d) : Prop :=
  (∀ I : Finset (BoundedDegreeIndex (Fin n) d),
    I.Nonempty → (lasserreMomentMatrix y).principalMinor I * μ.lamMom I = 0) ∧
  ∀ (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))),
    J.Nonempty → (lasserreLocalizingMatrix P d i y).principalMinor J * μ.lamLoc i J = 0

@[simp, grind =]
theorem DetKKTMultipliers.complSlack_iff {P : PolyOptProblem n m} {μ : DetKKTMultipliers P d}
    {y : MomentVec n d} :
    μ.ComplSlack y ↔
      (∀ I : Finset (BoundedDegreeIndex (Fin n) d),
        I.Nonempty → (lasserreMomentMatrix y).principalMinor I * μ.lamMom I = 0) ∧
      ∀ (i : Fin m) (J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))),
        J.Nonempty → (lasserreLocalizingMatrix P d i y).principalMinor J * μ.lamLoc i J = 0 :=
  Iff.rfl

/-- Singleton complementary slackness of `μ` at `\hat{y} := candidateMomentVec d xHat`. -/
def DetKKTMultipliers.SingletonComplSlack {P : PolyOptProblem n m} (μ : DetKKTMultipliers P d)
    (xHat : Fin n → ℝ) : Prop :=
  (∀ α : BoundedDegreeIndex (Fin n) d,
    candidateMomentVec d xHat
      ⟨α.1 + α.1, by rw [map_add]; have := α.2; omega⟩ * μ.lamMom {α} = 0) ∧
  ∀ (i : Fin m) (α : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))),
    lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) α α * μ.lamLoc i {α} = 0

@[simp, grind =]
theorem DetKKTMultipliers.singletonComplSlack_iff {P : PolyOptProblem n m}
    {μ : DetKKTMultipliers P d} {xHat : Fin n → ℝ} :
    μ.SingletonComplSlack xHat ↔
      (∀ α : BoundedDegreeIndex (Fin n) d,
        candidateMomentVec d xHat
          ⟨α.1 + α.1, by rw [map_add]; have := α.2; omega⟩ * μ.lamMom {α} = 0) ∧
      ∀ (i : Fin m) (α : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))),
        lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) α α * μ.lamLoc i {α} = 0 :=
  Iff.rfl

/-- Lagrangian function `L(y, λ, λ_0, λ_1)` of the order-`d` determinant relaxation. -/
noncomputable def lasserreDetLagrangian (P : PolyOptProblem n m) (d : ℕ)
    (μ : DetKKTMultipliers P d) (y : MomentVec n d) : ℝ :=
  rieszVal P.obj y + μ.lamEq * (1 - y (zeroMomentIdx n d))
    - ∑ I ∈ Finset.univ.erase ∅, μ.lamMom I * (lasserreMomentMatrix y).principalMinor I
    - ∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
        μ.lamLoc i J * (lasserreLocalizingMatrix P d i y).principalMinor J

theorem lasserreDetLagrangian_def (P : PolyOptProblem n m) (d : ℕ)
    (μ : DetKKTMultipliers P d) (y : MomentVec n d) :
    lasserreDetLagrangian P d μ y =
      rieszVal P.obj y + μ.lamEq * (1 - y (zeroMomentIdx n d))
        - ∑ I ∈ Finset.univ.erase ∅, μ.lamMom I * (lasserreMomentMatrix y).principalMinor I
        - ∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
            μ.lamLoc i J * (lasserreLocalizingMatrix P d i y).principalMinor J := rfl

/-- Coordinate `α` of the KKT stationarity residual (`∂L / ∂y_α`) at `(y, μ)`. -/
noncomputable def detStationarityResidual (P : PolyOptProblem n m) (d : ℕ) (y : MomentVec n d)
    (μ : DetKKTMultipliers P d) (α : BoundedDegreeIndex (Fin n) (2 * d)) : ℝ :=
  P.obj.coeff α.1 - (if α = zeroMomentIdx n d then μ.lamEq else 0)
    - (∑ I ∈ Finset.univ.erase ∅, μ.lamMom I *
        (principalComatrix (lasserreMomentMatrix y) I *
          principalSubmatrix (momentBasisMatrix n d α) I).trace)
    - (∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅, μ.lamLoc i J *
        (principalComatrix (lasserreLocalizingMatrix P d i y) J *
          principalSubmatrix (localizingBasisMatrix P d i α) J).trace)

@[simp, grind =]
theorem detStationarityResidual_apply (P : PolyOptProblem n m) (d : ℕ) (y : MomentVec n d)
    (μ : DetKKTMultipliers P d) (α : BoundedDegreeIndex (Fin n) (2 * d)) :
    detStationarityResidual P d y μ α =
      P.obj.coeff α.1 - (if α = zeroMomentIdx n d then μ.lamEq else 0)
        - (∑ I ∈ Finset.univ.erase ∅, μ.lamMom I *
            (principalComatrix (lasserreMomentMatrix y) I *
              principalSubmatrix (momentBasisMatrix n d α) I).trace)
        - (∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅, μ.lamLoc i J *
            (principalComatrix (lasserreLocalizingMatrix P d i y) J *
              principalSubmatrix (localizingBasisMatrix P d i α) J).trace) := rfl

/-- Nonlinear KKT feasibility conditions (`\eqref{eq:nonlin_feasibility}`) at `(y, μ)`. -/
def SatisfiesNonlinDetKKT (P : PolyOptProblem n m) (d : ℕ) (y : MomentVec n d)
    (μ : DetKKTMultipliers P d) : Prop :=
  (∀ α : BoundedDegreeIndex (Fin n) (2 * d), detStationarityResidual P d y μ α = 0) ∧
  IsLasserreDetFeasible P d y ∧ μ.Nonneg ∧ μ.ComplSlack y

@[simp, grind =]
theorem satisfiesNonlinDetKKT_iff {P : PolyOptProblem n m} {y : MomentVec n d}
    {μ : DetKKTMultipliers P d} :
    SatisfiesNonlinDetKKT P d y μ ↔
      (∀ α : BoundedDegreeIndex (Fin n) (2 * d), detStationarityResidual P d y μ α = 0) ∧
      IsLasserreDetFeasible P d y ∧ μ.Nonneg ∧ μ.ComplSlack y := Iff.rfl

/-- Linear KKT feasibility system (`\eqref{eq:lp_feasibility}`) in `μ` at
`\hat{y} := candidateMomentVec d xHat`. -/
def SatisfiesLinearDetKKT (P : PolyOptProblem n m) (d : ℕ) (xHat : Fin n → ℝ)
    (μ : DetKKTMultipliers P d) : Prop :=
  (∀ α : BoundedDegreeIndex (Fin n) (2 * d),
    detStationarityResidual P d (candidateMomentVec d xHat) μ α = 0) ∧
  μ.Nonneg ∧ μ.SingletonComplSlack xHat

@[simp, grind =]
theorem satisfiesLinearDetKKT_iff {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    {μ : DetKKTMultipliers P d} :
    SatisfiesLinearDetKKT P d xHat μ ↔
      (∀ α : BoundedDegreeIndex (Fin n) (2 * d),
        detStationarityResidual P d (candidateMomentVec d xHat) μ α = 0) ∧
      μ.Nonneg ∧ μ.SingletonComplSlack xHat := Iff.rfl

/-- Explicit diagonal formula `∑_β g_{i,β} \hat{y}_{2α + β}` when `k_i ≤ d`. -/
theorem localizingDiag_candidateMomentVec_eq_sum (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) :
    lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) α α =
      ∑ β : BoundedDegreeIndex (Fin n) (2 * polyHalfDegree (P.con i)),
        (P.con i).coeff β.1 * candidateMomentVec d xHat
          ⟨α.1 + α.1 + β.1, by rw [map_add, map_add]; have := α.2; have := β.2; omega⟩ :=
  lasserreLocalizingMatrix_apply_of_le P hk (candidateMomentVec d xHat) α α

/-- Point-evaluation factorization `g_i(\hat{x}) (\hat{x}^α)^2` when `k_i ≤ d`. -/
theorem localizingDiag_candidateMomentVec_eq_eval_mul_sq (P : PolyOptProblem n m) {i : Fin m}
    (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) :
    lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) α α =
      eval xHat (P.con i) * monomialVec (d - polyHalfDegree (P.con i)) xHat α ^ 2 := by
  rw [lasserreLocalizingMatrix_candidateMomentVec P hk xHat, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, sq]

private lemma principalSubmatrix_smul_vecMulVec_eq_mul {κ : Type*} (c : ℝ) (v : κ → ℝ)
    (I : Finset κ) :
    principalSubmatrix (c • Matrix.vecMulVec v v) I =
      Matrix.of (fun (a : I) (_ : Fin 1) ↦ c * v a.1) *
        Matrix.of (fun (_ : Fin 1) (b : I) ↦ v b.1) := by
  ext a b; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, mul_assoc]

private lemma principalMinor_smul_vecMulVec_eq_zero {κ : Type*} [DecidableEq κ] (c : ℝ)
    (v : κ → ℝ) {I : Finset κ} (hI : 2 ≤ I.card) :
    (c • Matrix.vecMulVec v v).principalMinor I = 0 := by
  rw [← det_principalSubmatrix_eq_principalMinor, principalSubmatrix_smul_vecMulVec_eq_mul]
  exact Matrix.det_mul_eq_zero_of_card_lt _ _ (by rw [Fintype.card_fin, Fintype.card_coe]; omega)

private lemma principalComatrix_smul_vecMulVec_eq_zero {κ : Type*} [DecidableEq κ] (c : ℝ)
    (v : κ → ℝ) {I : Finset κ} (hI : 3 ≤ I.card) :
    principalComatrix (c • Matrix.vecMulVec v v) I = 0 := by
  have hsymm : (c • Matrix.vecMulVec v v).IsSymm := by
    ext a b; simp [Matrix.vecMulVec_apply, mul_comm (v b) (v a)]
  rw [principalComatrix_eq_adjugate_of_isSymm hsymm]
  refine Matrix.adjugate_eq_zero_of_rank_add_two_le ?_
  have hr : (principalSubmatrix (c • Matrix.vecMulVec v v) I).rank ≤ 1 := by
    rw [principalSubmatrix_smul_vecMulVec_eq_mul]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  rw [Fintype.card_coe]; omega

/-- **Rank-One Moment Minor Vanishing**: `det_I(M_d(\hat{y})) = 0` for `2 ≤ I.card`. -/
theorem principalMinor_lasserreMomentMatrix_candidate_eq_zero (xHat : Fin n → ℝ)
    {I : Finset (BoundedDegreeIndex (Fin n) d)} (hI : 2 ≤ I.card) :
    (lasserreMomentMatrix (candidateMomentVec d xHat)).principalMinor I = 0 := by
  rw [lasserreMomentMatrix_candidateMomentVec, ← one_smul ℝ (Matrix.vecMulVec _ _)]
  exact principalMinor_smul_vecMulVec_eq_zero 1 _ hI

theorem principalMinor_lasserreMomentMatrix_candidate_singleton (xHat : Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) d) :
    (lasserreMomentMatrix (candidateMomentVec d xHat)).principalMinor {α} =
      candidateMomentVec d xHat ⟨α.1 + α.1, by rw [map_add]; have := α.2; omega⟩ := by
  rw [Matrix.principalMinor_singleton, lasserreMomentMatrix_apply]

/-- **Rank-One Moment Comatrix Vanishing**: `co_I(M_d(\hat{y})) = 0` for `3 ≤ I.card`. -/
theorem principalComatrix_lasserreMomentMatrix_candidate_eq_zero (xHat : Fin n → ℝ)
    {I : Finset (BoundedDegreeIndex (Fin n) d)} (hI : 3 ≤ I.card) :
    principalComatrix (lasserreMomentMatrix (candidateMomentVec d xHat)) I = 0 := by
  rw [lasserreMomentMatrix_candidateMomentVec, ← one_smul ℝ (Matrix.vecMulVec _ _)]
  exact principalComatrix_smul_vecMulVec_eq_zero 1 _ hI

/-- **Rank-One Localizing Minor Vanishing**: `det_J(M_{d - k_i}(g_i \hat{y})) = 0` when `k_i ≤ d`
and `2 ≤ J.card`. -/
theorem principalMinor_lasserreLocalizingMatrix_candidate_eq_zero (P : PolyOptProblem n m)
    {i : Fin m} (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ)
    {J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))} (hJ : 2 ≤ J.card) :
    (lasserreLocalizingMatrix P d i (candidateMomentVec d xHat)).principalMinor J = 0 := by
  rw [lasserreLocalizingMatrix_candidateMomentVec P hk xHat]
  exact principalMinor_smul_vecMulVec_eq_zero _ _ hJ

theorem principalMinor_lasserreLocalizingMatrix_candidate_singleton (P : PolyOptProblem n m)
    (d : ℕ) (i : Fin m) (xHat : Fin n → ℝ)
    (α : BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i))) :
    (lasserreLocalizingMatrix P d i (candidateMomentVec d xHat)).principalMinor {α} =
      lasserreLocalizingMatrix P d i (candidateMomentVec d xHat) α α :=
  Matrix.principalMinor_singleton _ α

/-- **Rank-One Localizing Comatrix Vanishing (`|J| ≥ 3`)**: `co_J(M_{d - k_i}(g_i \hat{y})) = 0`
when `k_i ≤ d` and `3 ≤ J.card`. -/
theorem principalComatrix_lasserreLocalizingMatrix_candidate_eq_zero (P : PolyOptProblem n m)
    {i : Fin m} (hk : polyHalfDegree (P.con i) ≤ d) (xHat : Fin n → ℝ)
    {J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))} (hJ : 3 ≤ J.card) :
    principalComatrix (lasserreLocalizingMatrix P d i (candidateMomentVec d xHat)) J = 0 := by
  rw [lasserreLocalizingMatrix_candidateMomentVec P hk xHat]
  exact principalComatrix_smul_vecMulVec_eq_zero _ _ hJ

/-- **Active-Constraint Localizing Comatrix Vanishing (`|J| ≥ 2`)**: when `k_i ≤ d`,
`eval xHat (P.con i) = 0`, and `2 ≤ J.card`, `co_J(M_{d - k_i}(g_i \hat{y})) = 0`. -/
theorem principalComatrix_lasserreLocalizingMatrix_candidate_eq_zero_of_eval_zero
    (P : PolyOptProblem n m) {i : Fin m} (hk : polyHalfDegree (P.con i) ≤ d) {xHat : Fin n → ℝ}
    (h0 : eval xHat (P.con i) = 0)
    {J : Finset (BoundedDegreeIndex (Fin n) (d - polyHalfDegree (P.con i)))} (hJ : 2 ≤ J.card) :
    principalComatrix (lasserreLocalizingMatrix P d i (candidateMomentVec d xHat)) J = 0 := by
  rw [lasserreLocalizingMatrix_candidateMomentVec P hk xHat, h0, zero_smul,
    principalComatrix_eq_adjugate_of_isSymm Matrix.isSymm_zero]
  refine Matrix.adjugate_eq_zero_of_rank_add_two_le ?_
  have hsub : principalSubmatrix (0 : Matrix _ _ ℝ) J = 0 := rfl
  rw [hsub, Matrix.rank_zero, Fintype.card_coe]; omega

/-- **Reduction Theorem**: for `xHat ∈ P.feasibleSet` and `P.minOrder ≤ d`,
`SatisfiesNonlinDetKKT P d (candidateMomentVec d xHat) μ` is equivalent to
`SatisfiesLinearDetKKT P d xHat μ`. -/
theorem satisfiesNonlinDetKKT_candidate_iff_satisfiesLinearDetKKT {P : PolyOptProblem n m}
    {xHat : Fin n → ℝ} (hx : P.IsFeasible xHat) (hd : P.minOrder ≤ d)
    (μ : DetKKTMultipliers P d) :
    SatisfiesNonlinDetKKT P d (candidateMomentVec d xHat) μ ↔
      SatisfiesLinearDetKKT P d xHat μ := by
  refine ⟨fun ⟨hstat, _, hnn, hmom_cs, hloc_cs⟩ ↦ ⟨hstat, hnn, fun α ↦ ?_, fun i α ↦ ?_⟩,
    fun ⟨hstat, hnn, hmom_cs1, hloc_cs1⟩ ↦
      ⟨hstat, isLasserreDetFeasible_candidateMomentVec hx hd, hnn, fun I hI ↦ ?_,
        fun i J hJ ↦ ?_⟩⟩
  · simpa only [principalMinor_lasserreMomentMatrix_candidate_singleton] using
      hmom_cs {α} (Finset.singleton_nonempty α)
  · simpa only [principalMinor_lasserreLocalizingMatrix_candidate_singleton] using
      hloc_cs i {α} (Finset.singleton_nonempty α)
  · by_cases hcard : I.card = 1
    · obtain ⟨α, rfl⟩ := Finset.card_eq_one.mp hcard
      simpa only [principalMinor_lasserreMomentMatrix_candidate_singleton] using hmom_cs1 α
    · have hpos := Finset.card_pos.mpr hI
      rw [principalMinor_lasserreMomentMatrix_candidate_eq_zero xHat (by omega), zero_mul]
  · have hk := (P.conHalfDegree_le_minOrder i).trans hd
    by_cases hcard : J.card = 1
    · obtain ⟨α, rfl⟩ := Finset.card_eq_one.mp hcard
      simpa only [principalMinor_lasserreLocalizingMatrix_candidate_singleton] using hloc_cs1 i α
    · have hpos := Finset.card_pos.mpr hJ
      rw [principalMinor_lasserreLocalizingMatrix_candidate_eq_zero P hk xHat (by omega), zero_mul]

private lemma sum_trace_comatrix_mul_basis {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {M : Matrix κ κ ℝ} (hM : M.IsSymm) (B : ι → Matrix κ κ ℝ) (y : ι → ℝ)
    (hsum : M = ∑ α : ι, y α • B α) (I : Finset κ) :
    (∑ α : ι, (principalComatrix M I * principalSubmatrix (B α) I).trace * y α) =
      I.card * M.principalMinor I := by
  have hsub : principalSubmatrix M I = ∑ α : ι, y α • principalSubmatrix (B α) I := by
    rw [hsum, principalSubmatrix_sum]; rfl
  rw [← trace_principalComatrix_mul_self_of_isSymm hM I]
  conv_rhs => rw [hsub, Finset.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, mul_comm]

/-- **Euler Multiplier Value Theorem**: at any nonlinear KKT point `(y, μ)`,
`μ.lamEq = rieszVal P.obj y`. -/
theorem DetKKTMultipliers.lamEq_eq_rieszVal_of_satisfiesNonlinDetKKT {P : PolyOptProblem n m}
    {y : MomentVec n d} {μ : DetKKTMultipliers P d} (hKKT : SatisfiesNonlinDetKKT P d y μ) :
    μ.lamEq = rieszVal P.obj y := by
  obtain ⟨hstat, hy, _, hmom_cs, hloc_cs⟩ := hKKT
  have hsum0 :
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d), detStationarityResidual P d y μ α * y α = 0 :=
    Finset.sum_eq_zero fun α _ ↦ by rw [hstat α, zero_mul]
  simp only [detStationarityResidual_apply, sub_mul, Finset.sum_sub_distrib] at hsum0
  have h2 : (∑ α : BoundedDegreeIndex (Fin n) (2 * d),
      (if α = zeroMomentIdx n d then μ.lamEq else 0) * y α) = μ.lamEq := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hy.1, mul_one]
  have h3 : (∑ α : BoundedDegreeIndex (Fin n) (2 * d),
      (∑ I ∈ Finset.univ.erase ∅, μ.lamMom I *
        (principalComatrix (lasserreMomentMatrix y) I *
          principalSubmatrix (momentBasisMatrix n d α) I).trace) * y α) = 0 := by
    simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    rw [← Finset.mul_sum, sum_trace_comatrix_mul_basis (lasserreMomentMatrix_isSymm y) _ y
      (lasserreMomentMatrix_eq_sum_basis y) I]
    have hIne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
    calc μ.lamMom I * ((I.card : ℝ) * (lasserreMomentMatrix y).principalMinor I)
        = (I.card : ℝ) * ((lasserreMomentMatrix y).principalMinor I * μ.lamMom I) := by ring
      _ = 0 := by rw [hmom_cs I hIne, mul_zero]
  have h4 : (∑ α : BoundedDegreeIndex (Fin n) (2 * d),
      (∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅, μ.lamLoc i J *
        (principalComatrix (lasserreLocalizingMatrix P d i y) J *
          principalSubmatrix (localizingBasisMatrix P d i α) J).trace) * y α) = 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp_rw [mul_assoc]; rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    rw [← Finset.mul_sum, sum_trace_comatrix_mul_basis (lasserreLocalizingMatrix_isSymm P d i y) _
      y (lasserreLocalizingMatrix_eq_sum_basis P d i y) J]
    have hJne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
    calc μ.lamLoc i J * ((J.card : ℝ) * (lasserreLocalizingMatrix P d i y).principalMinor J)
        = (J.card : ℝ) * ((lasserreLocalizingMatrix P d i y).principalMinor J * μ.lamLoc i J) := by
          ring
      _ = 0 := by rw [hloc_cs i J hJne, mul_zero]
  change rieszVal P.obj y - _ - _ - _ = 0 at hsum0
  rw [h2, h3, h4] at hsum0; linarith

/-- At `xHat ∈ P.feasibleSet` with `P.minOrder ≤ d` and `P.obj.totalDegree ≤ 2 * d`, any linear
KKT multiplier bundle `μ` satisfies `μ.lamEq = eval xHat P.obj`. -/
theorem DetKKTMultipliers.lamEq_eq_eval_of_satisfiesLinearDetKKT {P : PolyOptProblem n m}
    {xHat : Fin n → ℝ} {μ : DetKKTMultipliers P d} (hx : P.IsFeasible xHat)
    (hd : P.minOrder ≤ d) (hdeg : P.obj.totalDegree ≤ 2 * d)
    (hKKT : SatisfiesLinearDetKKT P d xHat μ) :
    μ.lamEq = eval xHat P.obj := by
  rw [μ.lamEq_eq_rieszVal_of_satisfiesNonlinDetKKT
      ((satisfiesNonlinDetKKT_candidate_iff_satisfiesLinearDetKKT hx hd μ).mpr hKKT),
    rieszVal_candidateMomentVec hdeg xHat]

private lemma isMinOn_of_lagrangian_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {yHat : E} (hyHat : yHat ∈ C)
    {f₀ L : E → ℝ} (hf₀ : ConvexOn ℝ C f₀) (hLyHat : L yHat = f₀ yHat)
    (hL_le : ∀ z ∈ C, L z ≤ f₀ z) (hL_fderiv0 : HasFDerivAt L (0 : E →L[ℝ] ℝ) yHat) :
    IsMinOn f₀ C yHat := by
  intro y hy; change f₀ yHat ≤ f₀ y
  let v : E := y - yHat
  have hline : HasDerivAt (fun t : ℝ ↦ yHat + t • v) v 0 := by
    simpa only [zero_smul, add_zero, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add yHat
  have hd0 := hL_fderiv0.comp_hasDerivAt_of_eq 0 hline (by simp)
  have htend := hd0.tendsto_slope_zero_right; rw [zero_apply] at htend
  refine sub_nonneg.mp (le_of_tendsto htend ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  dsimp only [Function.comp_def]; rw [zero_add, zero_smul, add_zero, smul_eq_mul, hLyHat]
  have hcomb : yHat + t • v = (1 - t) • yHat + t • y := by
    dsimp only [v]; rw [sub_smul, one_smul, smul_sub]; abel
  have hzC : yHat + t • v ∈ C := by
    rw [hcomb]; exact hC hyHat hy (by linarith [ht.2]) ht.1.le (by linarith)
  have hconv := hf₀.2 hyHat hy (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by linarith)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hconv
  have hdiff : L (yHat + t • v) - f₀ yHat ≤ t * (f₀ y - f₀ yHat) := by linarith [hL_le _ hzC]
  calc t⁻¹ * (L (yHat + t • v) - f₀ yHat)
      ≤ t⁻¹ * (t * (f₀ y - f₀ yHat)) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ht.1.le)
    _ = f₀ y - f₀ yHat := inv_mul_cancel_left₀ ht.1.ne' _

/-- **Lasserre's Non-Convex Representation KKT Sufficiency Theorem** (Footnote 3, following
Lasserre 2010 Theorem 2.3): on a convex feasible set `C`, KKT stationarity, dual nonnegativity,
and complementary slackness for differentiable constraints certify global optimality of `yHat`
without any constraint qualification or individual concavity of `q r`. -/
theorem isMinOn_of_convex_set_kkt {E κ ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype κ] [Fintype ι] {C : Set E} (hC : Convex ℝ C) {yHat : E} (hyHat : yHat ∈ C)
    {f₀ : E → ℝ} (hf₀_conv : ConvexOn ℝ C f₀) (hf₀_diff : DifferentiableAt ℝ f₀ yHat)
    {h : κ → E → ℝ} (hh_diff : ∀ k, DifferentiableAt ℝ (h k) yHat)
    (hh_zero : ∀ k, ∀ y ∈ C, h k y = 0) (ν : κ → ℝ)
    {q : ι → E → ℝ} (hq_diff : ∀ r, DifferentiableAt ℝ (q r) yHat)
    (hq_nonneg : ∀ r, ∀ y ∈ C, 0 ≤ q r y) (lam : ι → ℝ)
    (hlam_nonneg : ∀ r, 0 ≤ lam r) (hcs : ∀ r, q r yHat * lam r = 0)
    (hstat : fderiv ℝ f₀ yHat - ∑ k : κ, ν k • fderiv ℝ (h k) yHat
      - ∑ r : ι, lam r • fderiv ℝ (q r) yHat = 0) :
    IsMinOn f₀ C yHat := by
  let L : E → ℝ := fun z ↦ f₀ z - ∑ k : κ, ν k * h k z - ∑ r : ι, lam r * q r z
  have hLyHat : L yHat = f₀ yHat := by
    dsimp only [L]
    rw [Finset.sum_eq_zero fun k _ ↦ by rw [hh_zero k yHat hyHat, mul_zero],
      Finset.sum_eq_zero fun r _ ↦ by rw [mul_comm, hcs r]]
    ring
  have hL_le : ∀ z ∈ C, L z ≤ f₀ z := fun z hz ↦ by
    dsimp only [L]
    have h1 : ∑ k : κ, ν k * h k z = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by rw [hh_zero k z hz, mul_zero]
    have h2 : 0 ≤ ∑ r : ι, lam r * q r z :=
      Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam_nonneg r) (hq_nonneg r z hz)
    linarith
  have hL_fderiv : HasFDerivAt L
      (fderiv ℝ f₀ yHat - ∑ k : κ, ν k • fderiv ℝ (h k) yHat -
        ∑ r : ι, lam r • fderiv ℝ (q r) yHat) yHat :=
    (hf₀_diff.hasFDerivAt.sub
      (HasFDerivAt.fun_sum fun k _ ↦ (hh_diff k).hasFDerivAt.const_mul (ν k))).sub
      (HasFDerivAt.fun_sum fun r _ ↦ (hq_diff r).hasFDerivAt.const_mul (lam r))
  rw [hstat] at hL_fderiv
  exact isMinOn_of_lagrangian_bound hC hyHat hf₀_conv hLyHat hL_le hL_fderiv

/-- Differentiability of `lasserreDetLagrangian P d μ`. -/
theorem differentiable_lasserreDetLagrangian (P : PolyOptProblem n m) (d : ℕ)
    (μ : DetKKTMultipliers P d) :
    Differentiable ℝ (lasserreDetLagrangian P d μ) := by
  intro y
  let L₀ : MomentVec n d →L[ℝ] ℝ := ∑ α : BoundedDegreeIndex (Fin n) (2 * d),
    P.obj.coeff α.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α
  have h0 : (rieszVal P.obj : MomentVec n d → ℝ) = L₀ := by funext z; simp [L₀, rieszVal_apply]
  have hd_eq : DifferentiableAt ℝ (fun z : MomentVec n d ↦ μ.lamEq * (1 - z (zeroMomentIdx n d))) y
      := ((differentiableAt_const (1 : ℝ)).sub
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BoundedDegreeIndex (Fin n) (2 * d) ↦ ℝ)
          (zeroMomentIdx n d)).differentiableAt).const_mul μ.lamEq
  have hd_mom : DifferentiableAt ℝ (fun z : MomentVec n d ↦
      ∑ I ∈ Finset.univ.erase ∅, μ.lamMom I * (lasserreMomentMatrix z).principalMinor I) y :=
    DifferentiableAt.fun_sum fun I _ ↦
      (differentiable_principalMinor_lasserreMomentMatrix I y).const_mul _
  have hd_loc : DifferentiableAt ℝ (fun z : MomentVec n d ↦
      ∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
        μ.lamLoc i J * (lasserreLocalizingMatrix P d i z).principalMinor J) y :=
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun J _ ↦
      (differentiable_principalMinor_lasserreLocalizingMatrix P d i J y).const_mul _
  change DifferentiableAt ℝ (fun z ↦ rieszVal P.obj z + _ - _ - _) y; rw [h0]
  exact ((L₀.differentiableAt.add hd_eq).sub hd_mom).sub hd_loc

private lemma fderiv_sum_const_mul_apply {κ : Type*} {y h : MomentVec n d} (s : Finset κ)
    (c : κ → ℝ) (g : κ → MomentVec n d → ℝ) (hg : ∀ k ∈ s, DifferentiableAt ℝ (g k) y)
    (w : κ → BoundedDegreeIndex (Fin n) (2 * d) → ℝ)
    (hw : ∀ k ∈ s, fderiv ℝ (g k) y h = ∑ α, w k α * h α) :
    fderiv ℝ (fun z ↦ ∑ k ∈ s, c k * g k z) y h = ∑ α, (∑ k ∈ s, c k * w k α) * h α := by
  rw [fderiv_fun_sum fun k hk ↦ (hg k hk).const_mul (c k), sum_apply]
  trans ∑ k ∈ s, c k * ∑ α, w k α * h α
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fderiv_const_mul (hg k hk), FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hw k hk]
  · simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm

/-- Directional derivative of `lasserreDetLagrangian P d μ` equals the inner product with
`detStationarityResidual`. -/
theorem fderiv_lasserreDetLagrangian_apply (P : PolyOptProblem n m) (d : ℕ)
    (μ : DetKKTMultipliers P d) (y h : MomentVec n d) :
    fderiv ℝ (lasserreDetLagrangian P d μ) y h =
      ∑ α : BoundedDegreeIndex (Fin n) (2 * d), detStationarityResidual P d y μ α * h α := by
  let L₀ : MomentVec n d →L[ℝ] ℝ := ∑ α : BoundedDegreeIndex (Fin n) (2 * d),
    P.obj.coeff α.1 • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) α
  have h0_eq : (rieszVal P.obj : MomentVec n d → ℝ) = L₀ := by funext z; simp [L₀, rieszVal_apply]
  have hd0 : DifferentiableAt ℝ (rieszVal P.obj) y := by rw [h0_eq]; exact L₀.differentiableAt
  let p₀ : MomentVec n d →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) (zeroMomentIdx n d)
  let feq : MomentVec n d → ℝ := fun z ↦ μ.lamEq * (1 - p₀ z)
  have hfeq_diff : DifferentiableAt ℝ feq y :=
    ((differentiableAt_const (1 : ℝ)).sub p₀.differentiableAt).const_mul μ.lamEq
  let fmom : MomentVec n d → ℝ := fun z ↦
    ∑ I ∈ Finset.univ.erase ∅, μ.lamMom I * (lasserreMomentMatrix z).principalMinor I
  have hfmom_diff : DifferentiableAt ℝ fmom y := DifferentiableAt.fun_sum fun I _ ↦
    (differentiable_principalMinor_lasserreMomentMatrix I y).const_mul _
  let floc : MomentVec n d → ℝ := fun z ↦ ∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
    μ.lamLoc i J * (lasserreLocalizingMatrix P d i z).principalMinor J
  have hfloc_diff : DifferentiableAt ℝ floc y :=
    DifferentiableAt.fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun J _ ↦
      (differentiable_principalMinor_lasserreLocalizingMatrix P d i J y).const_mul _
  have hlag_eq : lasserreDetLagrangian P d μ = (rieszVal P.obj + feq) - fmom - floc := rfl
  rw [hlag_eq, fderiv_sub ((hd0.add hfeq_diff).sub hfmom_diff) hfloc_diff,
    fderiv_sub (hd0.add hfeq_diff) hfmom_diff, fderiv_add hd0 hfeq_diff]
  have hf0_val : fderiv ℝ (rieszVal P.obj) y h = ∑ α, P.obj.coeff α.1 * h α := by
    have hL₀_f : fderiv ℝ (⇑L₀) y = L₀ := L₀.fderiv; rw [h0_eq, hL₀_f]; simp [L₀]
  have hfeq_val : fderiv ℝ feq y h = -∑ α : BoundedDegreeIndex (Fin n) (2 * d),
      (if α = zeroMomentIdx n d then μ.lamEq else 0) * h α := by
    let q₀ : MomentVec n d →L[ℝ] ℝ := -(μ.lamEq • p₀)
    have hfeq_eq : feq = fun z ↦ μ.lamEq + q₀ z := by funext z; simp [feq, q₀]; ring
    have hq₀_f : fderiv ℝ (⇑q₀) y = q₀ := q₀.fderiv
    rw [hfeq_eq, fderiv_const_add, hq₀_f]
    simp only [q₀, neg_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, p₀,
      ContinuousLinearMap.proj_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hfmom_val : fderiv ℝ fmom y h = ∑ α : BoundedDegreeIndex (Fin n) (2 * d),
      (∑ I ∈ Finset.univ.erase ∅, μ.lamMom I *
        (principalComatrix (lasserreMomentMatrix y) I *
          principalSubmatrix (momentBasisMatrix n d α) I).trace) * h α :=
    fderiv_sum_const_mul_apply (Finset.univ.erase ∅) μ.lamMom
      (fun I z ↦ (lasserreMomentMatrix z).principalMinor I)
      (fun I _ ↦ differentiable_principalMinor_lasserreMomentMatrix I y) _
      (fun I _ ↦ fderiv_principalMinor_lasserreMomentMatrix_apply I y h)
  have hfloc_val : fderiv ℝ floc y h = ∑ α : BoundedDegreeIndex (Fin n) (2 * d),
      (∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅, μ.lamLoc i J *
        (principalComatrix (lasserreLocalizingMatrix P d i y) J *
          principalSubmatrix (localizingBasisMatrix P d i α) J).trace) * h α := by
    dsimp only [floc]
    rw [fderiv_fun_sum fun i _ ↦ DifferentiableAt.fun_sum fun J _ ↦
      (differentiable_principalMinor_lasserreLocalizingMatrix P d i J y).const_mul _, sum_apply]
    trans ∑ i : Fin m, ∑ α : BoundedDegreeIndex (Fin n) (2 * d),
        (∑ J ∈ Finset.univ.erase ∅, μ.lamLoc i J *
          (principalComatrix (lasserreLocalizingMatrix P d i y) J *
            principalSubmatrix (localizingBasisMatrix P d i α) J).trace) * h α
    · exact Finset.sum_congr rfl fun i _ ↦ fderiv_sum_const_mul_apply
        (Finset.univ.erase ∅) (μ.lamLoc i)
        (fun J z ↦ (lasserreLocalizingMatrix P d i z).principalMinor J)
        (fun J _ ↦ differentiable_principalMinor_lasserreLocalizingMatrix P d i J y) _
        (fun J _ ↦ fderiv_principalMinor_lasserreLocalizingMatrix_apply P d i J y h)
    · rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
  simp only [FunLike.coe_sub, add_apply, Pi.sub_apply, hf0_val, hfeq_val, hfmom_val, hfloc_val,
    detStationarityResidual_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- **Nonlinear KKT Global Optimality on the Determinant Hierarchy**: if
`SatisfiesNonlinDetKKT P d yHat μ`, then `yHat` globally minimizes `rieszVal P.obj` over
`{y | IsLasserreDetFeasible P d y}`. -/
theorem isMinOn_lasserreDetFeasible_of_satisfiesNonlinDetKKT {P : PolyOptProblem n m}
    {yHat : MomentVec n d} {μ : DetKKTMultipliers P d} (hKKT : SatisfiesNonlinDetKKT P d yHat μ) :
    IsMinOn (rieszVal P.obj) {y : MomentVec n d | IsLasserreDetFeasible P d y} yHat := by
  obtain ⟨hstat, hyHat, ⟨hmom_nn, hloc_nn⟩, ⟨hmom_cs, hloc_cs⟩⟩ := hKKT
  have hf₀_conv : ConvexOn ℝ {y : MomentVec n d | IsLasserreDetFeasible P d y} (rieszVal P.obj) :=
    ⟨convex_lasserreDetFeasibleSet P d, fun x _ y _ a b _ _ _ ↦ by
      rw [rieszVal_add_right, rieszVal_smul_right, rieszVal_smul_right, smul_eq_mul, smul_eq_mul]⟩
  have hLyHat : lasserreDetLagrangian P d μ yHat = rieszVal P.obj yHat := by
    have hm0 : (∑ I ∈ Finset.univ.erase ∅,
        μ.lamMom I * (lasserreMomentMatrix yHat).principalMinor I) = 0 :=
      Finset.sum_eq_zero fun I hI ↦ by
        rw [mul_comm, hmom_cs I (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1)]
    have hl0 : (∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
        μ.lamLoc i J * (lasserreLocalizingMatrix P d i yHat).principalMinor J) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun J hJ ↦ by
        rw [mul_comm, hloc_cs i J (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1)]
    dsimp only [lasserreDetLagrangian]; rw [hyHat.1, hm0, hl0]; ring
  have hL_le : ∀ z ∈ {y : MomentVec n d | IsLasserreDetFeasible P d y},
      lasserreDetLagrangian P d μ z ≤ rieszVal P.obj z := fun z hz ↦ by
    have hm_nn : 0 ≤ ∑ I ∈ Finset.univ.erase ∅,
        μ.lamMom I * (lasserreMomentMatrix z).principalMinor I :=
      Finset.sum_nonneg fun I hI ↦ by
        have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
        exact mul_nonneg (hmom_nn I hne) (hz.2.1 I hne)
    have hl_nn : 0 ≤ ∑ i : Fin m, ∑ J ∈ Finset.univ.erase ∅,
        μ.lamLoc i J * (lasserreLocalizingMatrix P d i z).principalMinor J :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun J hJ ↦ by
        have hne := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
        exact mul_nonneg (hloc_nn i J hne) (hz.2.2 i J hne)
    dsimp only [lasserreDetLagrangian]; rw [hz.1]; linarith
  have hL_fderiv0 : HasFDerivAt (lasserreDetLagrangian P d μ) (0 : MomentVec n d →L[ℝ] ℝ) yHat := by
    have hdf := (differentiable_lasserreDetLagrangian P d μ yHat).hasFDerivAt
    have hf0 : fderiv ℝ (lasserreDetLagrangian P d μ) yHat = 0 := by
      ext h; change fderiv ℝ (lasserreDetLagrangian P d μ) yHat h = 0
      rw [fderiv_lasserreDetLagrangian_apply P d μ yHat h]
      exact Finset.sum_eq_zero fun α _ ↦ by rw [hstat α, zero_mul]
    rwa [hf0] at hdf
  exact isMinOn_of_lagrangian_bound (convex_lasserreDetFeasibleSet P d) hyHat hf₀_conv hLyHat hL_le
    hL_fderiv0

/-- Linear KKT feasibility at `xHat` implies global optimality of `candidateMomentVec d xHat` on
the determinant hierarchy. -/
theorem isMinOn_lasserreDetFeasible_of_satisfiesLinearDetKKT {P : PolyOptProblem n m}
    {xHat : Fin n → ℝ} {μ : DetKKTMultipliers P d} (hx : P.IsFeasible xHat)
    (hd : P.minOrder ≤ d) (hKKT : SatisfiesLinearDetKKT P d xHat μ) :
    IsMinOn (rieszVal P.obj) {y : MomentVec n d | IsLasserreDetFeasible P d y}
      (candidateMomentVec d xHat) :=
  isMinOn_lasserreDetFeasible_of_satisfiesNonlinDetKKT
    ((satisfiesNonlinDetKKT_candidate_iff_satisfiesLinearDetKKT hx hd μ).mpr hKKT)

/-- Linear KKT feasibility at `xHat` implies global optimality of `candidateMomentVec d xHat` on
the Lasserre PSD hierarchy. -/
theorem isMinOn_lasserrePSDFeasible_of_satisfiesLinearDetKKT {P : PolyOptProblem n m}
    {xHat : Fin n → ℝ} {μ : DetKKTMultipliers P d} (hx : P.IsFeasible xHat)
    (hd : P.minOrder ≤ d) (hKKT : SatisfiesLinearDetKKT P d xHat μ) :
    IsMinOn (rieszVal P.obj) {y : MomentVec n d | IsLasserrePSDFeasible P d y}
      (candidateMomentVec d xHat) := by
  rw [lasserrePSDFeasibleSet_eq_lasserreDetFeasibleSet]
  exact isMinOn_lasserreDetFeasible_of_satisfiesLinearDetKKT hx hd hKKT

/-- **Main Global Optimality Certification Theorem**: any multiplier bundle `μ` satisfying
`SatisfiesLinearDetKKT P d xHat μ` at a feasible candidate `xHat` (`P.minOrder ≤ d`,
`P.obj.totalDegree ≤ 2 * d`) certifies `P.IsGlobalMin xHat`. -/
theorem isGlobalMin_of_satisfiesLinearDetKKT {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    {μ : DetKKTMultipliers P d} (hx : P.IsFeasible xHat) (hd : P.minOrder ≤ d)
    (hdeg : P.obj.totalDegree ≤ 2 * d) (hKKT : SatisfiesLinearDetKKT P d xHat μ) :
    P.IsGlobalMin xHat := by
  refine ⟨hx, fun x hx' ↦ ?_⟩; change eval xHat P.obj ≤ eval x P.obj
  have hle : rieszVal P.obj (candidateMomentVec d xHat) ≤
      rieszVal P.obj (candidateMomentVec d x) :=
    isMinOn_lasserreDetFeasible_of_satisfiesLinearDetKKT hx hd hKKT
      (isLasserreDetFeasible_candidateMomentVec hx' hd)
  rwa [rieszVal_candidateMomentVec hdeg xHat, rieszVal_candidateMomentVec hdeg x] at hle

/-- Combined certification theorem packaging relaxation optimality on both hierarchies, exact
multiplier value `μ.lamEq = eval xHat P.obj`, and `P.IsGlobalMin xHat`. -/
theorem certify_globalMin_of_exists_linearDetKKT {P : PolyOptProblem n m} {xHat : Fin n → ℝ}
    (hx : P.IsFeasible xHat) (hd : P.minOrder ≤ d) (hdeg : P.obj.totalDegree ≤ 2 * d)
    (hcert : ∃ μ : DetKKTMultipliers P d, SatisfiesLinearDetKKT P d xHat μ) :
    IsMinOn (rieszVal P.obj) {y : MomentVec n d | IsLasserreDetFeasible P d y}
      (candidateMomentVec d xHat) ∧
    IsMinOn (rieszVal P.obj) {y : MomentVec n d | IsLasserrePSDFeasible P d y}
      (candidateMomentVec d xHat) ∧
    (∀ μ : DetKKTMultipliers P d,
      SatisfiesLinearDetKKT P d xHat μ → μ.lamEq = eval xHat P.obj) ∧
    P.IsGlobalMin xHat := by
  obtain ⟨μ₀, hμ₀⟩ := hcert
  exact ⟨isMinOn_lasserreDetFeasible_of_satisfiesLinearDetKKT hx hd hμ₀,
    isMinOn_lasserrePSDFeasible_of_satisfiesLinearDetKKT hx hd hμ₀,
    fun μ hμ ↦ μ.lamEq_eq_eval_of_satisfiesLinearDetKKT hx hd hdeg hμ,
    isGlobalMin_of_satisfiesLinearDetKKT hx hd hdeg hμ₀⟩

end KKTCertification

end Papers.arxiv_2101_00621
