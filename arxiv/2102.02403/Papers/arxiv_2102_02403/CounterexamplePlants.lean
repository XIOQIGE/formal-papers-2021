module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty, "Optimal
   Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical Systems",
   arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02403.CodesignKOmega

import Mathlib.Tactic

/-!
# Explicit CPS Plant, Topology, and `N = 2` Discretization Witnesses

This module provides concrete small-dimensional cyber-physical system plants, LQR weights,
topologies, `N = 2` Chebyshev spectral discretization evaluations, and Hurwitz stability lemmas
shared across the errata counterexamples and joint non-vacuity witnesses for `arXiv:2102.02403v1`.

## Main declarations

- `Papers.arxiv_2102_02403.unitNegOnePlant`, `Papers.arxiv_2102_02403.unstableTwoPlant`,
  `Papers.arxiv_2102_02403.unitIdentityWeights`,
  `Papers.arxiv_2102_02403.twoNodeIdTopology`: concrete `2`-CN plant, LQR weight, and
  topology witnesses.
- `Papers.arxiv_2102_02403.lambdaScalarMat_two`, `Papers.arxiv_2102_02403.ndVec_two_zero_0`,
  `Papers.arxiv_2102_02403.ndVec_two_zero_1`, `Papers.arxiv_2102_02403.ndVec_two_one_0`,
  `Papers.arxiv_2102_02403.ndVec_two_one_1`, `Papers.arxiv_2102_02403.ndMat_two_zero`:
  closed-form `N = 2` Chebyshev discretization entries.
- `Papers.arxiv_2102_02403.twoBlockDiag_isHurwitzStable`,
  `Papers.arxiv_2102_02403.closedLoopMat_unitNegOne_zero_hurw`,
  `Papers.arxiv_2102_02403.inStabilitySet_unitNegOne_zero`,
  `Papers.arxiv_2102_02403.not_isHurwitz_unitNegOne_destab`: block Hurwitz stability criteria
  and concrete closed-loop stability witnesses.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator

/-! ### 1. Matrix Helpers and `N = 2` Discretization Evaluations -/

section DiscretizationAndMatrixHelpers

/-- Hurwitz stability of `-I_n` for any `n : \mathbb{N}`. -/
theorem neg_one_isHurwitzStable (n : ℕ) :
    (-(1 : Matrix (Fin n) (Fin n) ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmul
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have heq : -v i = z * v i := by
    have h := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.neg_apply, Matrix.one_apply,
      Complex.coe_algebraMap, Complex.ofReal_neg, apply_ite, Complex.ofReal_one,
      Complex.ofReal_zero, neg_zero, ite_mul, zero_mul, one_mul, neg_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h
    exact h
  have hz : z = -1 := mul_right_cancel₀ hi (by linear_combination -heq)
  rw [hz]
  simp only [Complex.neg_re, Complex.one_re]
  norm_num

/-- Continuous stabilizability of `(2 I_n, I_n)` via feedback `K = -3 I_n`. -/
theorem two_smul_one_stabilizable (n : ℕ) :
    Matrix.IsContinuousStabilizable ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [Matrix.isContinuousStabilizable_iff]
  refine ⟨-(3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ), ?_⟩
  have hid : ((2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) +
      (1 : Matrix (Fin n) (Fin n) ℝ) * (-(3 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      -(1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases hij : i = j <;> [ (simp [hij]; norm_num); simp [hij] ]
  rw [hid]
  exact neg_one_isHurwitzStable n

/-- Cancellation lemma producing `(M_1 + M_2 + Q_0 + \alpha I) \succeq 0` from `M_1 = -Q_0`,
`M_2 = S`, symmetric `S`, and `\|S\|_2 \le \alpha`. -/
theorem psd_cancel_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M1 M2 Q0 S : Matrix ι ι ℝ} {alpha : ℝ}
    (h1 : M1 = -Q0) (h2 : M2 = S) (hS : S.IsSymm) (halpha : ‖S‖ ≤ alpha) :
    (M1 + M2 + Q0 + alpha • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have heq : M1 + M2 + Q0 = S := by
    rw [h1, h2]
    abel
  rw [heq]
  exact posSemidef_add_norm_smul_one hS halpha

private lemma unitChebNode_two_zero : unitChebNode 2 0 = -1 := unitChebNode_zero (by decide)
private lemma unitChebNode_two_one : unitChebNode 2 1 = 0 := unitChebNode_last (by decide)

/-- Explicit `2 × 2` Chebyshev differentiation matrix entries. -/
theorem lambdaScalarMat_two (i j : Fin 2) :
    lambdaScalarMat 2 i j =
      if i = 0 then (if j = 0 then (-1 : ℝ) else 1) else 0 := by
  have h00 :
      (Polynomial.derivative (unitLagrangePoly 2 0)).eval (unitChebNode 2 0) = -1 := by
    rw [unitLagrangePoly_deriv_eval_self (by decide) 0]
    have her : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [her, Finset.sum_singleton, unitChebNode_two_zero, unitChebNode_two_one]
    norm_num
  have h01 : (Polynomial.derivative (unitLagrangePoly 2 1)).eval (unitChebNode 2 0) = 1 := by
    rw [unitLagrangePoly_deriv_eval_ne (by decide : (0 : Fin 2) ≠ 1)]
    have her : ((Finset.univ.erase (1 : Fin 2)).erase 0) = ∅ := by decide
    rw [her, Finset.prod_empty, mul_one, unitChebNode_two_zero, unitChebNode_two_one]
    norm_num
  fin_cases i <;> fin_cases j <;> simp [lambdaScalarMat_apply, h00, h01]

/-- First entry of `gammaMat 2 *ᵥ nuVec 2 0`. -/
theorem ndVec_two_zero_0 : (gammaMat 2 *ᵥ nuVec 2 0) 0 = 0 := by
  rw [gammaMat_mulVec_nuVec (by decide) 0 0, show -(0 : ℝ) = unitChebNode 2 1 by
    rw [neg_zero, unitChebNode_two_one]]
  exact unitLagrangePoly_eval_ne (by decide : (1 : Fin 2) ≠ 0)

/-- Second entry of `gammaMat 2 *ᵥ nuVec 2 0`. -/
theorem ndVec_two_zero_1 : (gammaMat 2 *ᵥ nuVec 2 0) 1 = 1 := by
  rw [gammaMat_mulVec_nuVec (by decide) 0 1, show -(0 : ℝ) = unitChebNode 2 1 by
    rw [neg_zero, unitChebNode_two_one]]
  exact unitLagrangePoly_eval_self (by decide) 1

/-- First entry of `gammaMat 2 *ᵥ nuVec 2 1`. -/
theorem ndVec_two_one_0 : (gammaMat 2 *ᵥ nuVec 2 1) 0 = 1 := by
  rw [gammaMat_mulVec_nuVec (by decide) 1 0, unitChebNode_two_zero.symm]
  exact unitLagrangePoly_eval_self (by decide) 0

/-- Second entry of `gammaMat 2 *ᵥ nuVec 2 1`. -/
theorem ndVec_two_one_1 : (gammaMat 2 *ᵥ nuVec 2 1) 1 = 0 := by
  rw [gammaMat_mulVec_nuVec (by decide) 1 1, unitChebNode_two_zero.symm]
  exact unitLagrangePoly_eval_ne (by decide : (0 : Fin 2) ≠ 1)

/-- Entrywise formula for `ndMat 2 n 0`. -/
theorem ndMat_two_zero (n : ℕ) (i : Fin 2) (a b : Fin n) :
    ndMat 2 n 0 (i, a) b = if a = b then (if i = 1 then 1 else 0) else 0 := by
  rw [ndMat_def, vecKronId_apply]
  fin_cases i <;> simp [ndVec_two_zero_0, ndVec_two_zero_1]

/-- Entrywise multiplication identity for `liftM 2 2 * (M * (vecKronId 2 2 v)ᵀ)`. -/
theorem liftM_two_mul_vecKronId_transpose (M : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ℝ) (i j a b : Fin 2) :
    (liftM 2 2 * (M * (vecKronId 2 2 v)ᵀ)) (i, a) (j, b) =
      if i = 1 then v j * M a b else 0 := by
  have hright : ∀ k, (M * (vecKronId 2 2 v)ᵀ) k (j, b) = M k b * v j := fun k ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply, vecKronId_apply]
    fin_cases b <;> simp
  rw [Matrix.mul_apply]
  simp_rw [hright, liftM_def, vecKronId_apply]
  fin_cases i <;> fin_cases a <;> simp [mul_comm]

/-- Hurwitz stability for upper block-triangular `2 × 2` block matrices with diagonal blocks
`d0 I_2`, `d1 I_2` and off-diagonal block `I_2`. -/
theorem twoBlockDiag_isHurwitzStable (d0 d1 : ℝ) (hd0 : d0 < 0) (hd1 : d1 < 0) :
    (Matrix.of fun p q : DiscIdx 2 2 ↦
      if p.1 = 0 ∧ q.1 = 0 then (if p.2 = q.2 then d0 else 0)
      else if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (1 : ℝ) else 0)
      else if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then d1 else 0)
      else 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmul
  by_cases h1 : ∃ a : Fin 2, v (1, a) ≠ 0
  · rcases h1 with ⟨a, ha⟩
    have hr' : (d1 : ℂ) * v (1, a) = z * v (1, a) := by
      have hr := congrFun hmul (1, a)
      fin_cases a <;>
        simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two] using hr
    simpa [mul_right_cancel₀ ha hr'.symm] using hd1
  · push Not at h1
    have h0 : ∃ a : Fin 2, v (0, a) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hv
      ext ⟨i, a⟩
      fin_cases i <;> [exact hcon a; exact h1 a]
    rcases h0 with ⟨a, ha⟩
    have ha0 := h1 0
    have ha1 := h1 1
    have hr' : (d0 : ℂ) * v (0, a) = z * v (0, a) := by
      have hr := congrFun hmul (0, a)
      fin_cases a <;> simpa [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        ha0, ha1] using hr
    simpa [mul_right_cancel₀ ha hr'.symm] using hd0

end DiscretizationAndMatrixHelpers

/-! ### 2. Shared `2`-CN Plants, Topology, and Stability Witnesses -/

section SharedTwoNodeWitnesses

/-- Stable `2 × 2` identity plant `(A = -I_2, B = I_2, B_w = I_2)`. -/
def unitNegOnePlant : CpsPlant 2 2 2 :=
  { A := -(1 : Matrix (Fin 2) (Fin 2) ℝ), B := 1, Bw := 1
    stabilizable := (neg_one_isHurwitzStable 2).isContinuousStabilizable _ }

/-- Evaluates `unitNegOnePlant.A`. -/
@[simp] theorem unitNegOnePlant_A :
    unitNegOnePlant.A = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Evaluates `unitNegOnePlant.B`. -/
@[simp] theorem unitNegOnePlant_B : unitNegOnePlant.B = 1 := rfl

/-- Evaluates `unitNegOnePlant.Bw`. -/
@[simp] theorem unitNegOnePlant_Bw : unitNegOnePlant.Bw = 1 := rfl

/-- Unstable `2 × 2` plant `(A = 2 I_2, B = I_2, B_w = I_2)`. -/
def unstableTwoPlant : CpsPlant 2 2 2 :=
  { A := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ), B := 1, Bw := 1
    stabilizable := two_smul_one_stabilizable 2 }

/-- Evaluates `unstableTwoPlant.A`. -/
@[simp] theorem unstableTwoPlant_A :
    unstableTwoPlant.A = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Evaluates `unstableTwoPlant.B`. -/
@[simp] theorem unstableTwoPlant_B : unstableTwoPlant.B = 1 := rfl

/-- Evaluates `unstableTwoPlant.Bw`. -/
@[simp] theorem unstableTwoPlant_Bw : unstableTwoPlant.Bw = 1 := rfl

/-- Identity LQR weights `(Q = I_2, R = I_2)` on `unitNegOnePlant`. -/
def unitIdentityWeights : LqrWeights unitNegOnePlant :=
  { Q := 1, R := 1, Q_posSemidef := Matrix.PosSemidef.one, R_posDef := Matrix.PosDef.one
    detectable := (neg_one_isHurwitzStable 2).isContinuousDetectable _ }

/-- Evaluates `unitIdentityWeights.Q`. -/
@[simp] theorem unitIdentityWeights_Q : unitIdentityWeights.Q = 1 := rfl

/-- Evaluates `unitIdentityWeights.R`. -/
@[simp] theorem unitIdentityWeights_R : unitIdentityWeights.R = 1 := rfl

/-- Symmetric `2`-CN topology with `nVec = [1, 1]` and `mVec = [1, 1]`. -/
def twoNodeIdTopology : CyberTopology 2 2 2 :=
  { two_le_ncn := le_rfl, statePerm := Equiv.refl _, inputPerm := Equiv.refl _
    nVec := ![1, 1], mVec := ![1, 1]
    nVec_pos := fun i ↦ by fin_cases i <;> decide
    mVec_pos := fun i ↦ by fin_cases i <;> decide
    sum_nVec := by decide, sum_mVec := by decide }

/-- Evaluates `twoNodeIdTopology.nVec`. -/
@[simp] theorem twoNodeIdTopology_nVec : twoNodeIdTopology.nVec = ![1, 1] := rfl

/-- Evaluates `twoNodeIdTopology.mVec`. -/
@[simp] theorem twoNodeIdTopology_mVec : twoNodeIdTopology.mVec = ![1, 1] := rfl

/-- Evaluates `twoNodeIdTopology.statePerm`. -/
@[simp] theorem twoNodeIdTopology_statePerm :
    twoNodeIdTopology.statePerm = Equiv.refl _ := rfl

/-- Evaluates `twoNodeIdTopology.inputPerm`. -/
@[simp] theorem twoNodeIdTopology_inputPerm :
    twoNodeIdTopology.inputPerm = Equiv.refl _ := rfl

/-- Evaluates `twoNodeIdTopology.inputMem`. -/
@[simp] theorem twoNodeIdTopology_inputMem (p i : Fin 2) :
    twoNodeIdTopology.inputMem p i ↔ p = i := by
  rw [CyberTopology.inputMem_def, groupPrefix_def]
  fin_cases p <;> fin_cases i <;> decide

/-- Evaluates `twoNodeIdTopology.stateMem`. -/
@[simp] theorem twoNodeIdTopology_stateMem (q j : Fin 2) :
    twoNodeIdTopology.stateMem q j ↔ q = j := by
  rw [CyberTopology.stateMem_def, groupPrefix_def]
  fin_cases q <;> fin_cases j <;> decide

private lemma twoNodeIdTopology_inputOwner (i : Fin 2) :
    twoNodeIdTopology.inputOwner i = i :=
  (twoNodeIdTopology.eq_inputOwner_of_inputMem ((twoNodeIdTopology_inputMem i i).mpr rfl)).symm

private lemma twoNodeIdTopology_stateOwner (j : Fin 2) :
    twoNodeIdTopology.stateOwner j = j :=
  (twoNodeIdTopology.eq_stateOwner_of_stateMem ((twoNodeIdTopology_stateMem j j).mpr rfl)).symm

/-- Inter-layer communication mask of `twoNodeIdTopology` equals the identity `I_2`. -/
theorem twoNodeIdTopology_interLayerMask : interLayerMask twoNodeIdTopology = 1 := by
  classical
  ext i j
  rw [interLayerMask_apply, twoNodeIdTopology_inputOwner, twoNodeIdTopology_stateOwner]
  by_cases hij : i = j <;> simp [hij, Matrix.one_apply]

/-- Intra-layer communication mask of `twoNodeIdTopology` is the off-diagonal swap matrix. -/
theorem twoNodeIdTopology_intraLayerMask :
    intraLayerMask twoNodeIdTopology =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1 := by
  classical
  ext i j
  rw [intraLayerMask_apply, twoNodeIdTopology_inputOwner, twoNodeIdTopology_stateOwner]
  fin_cases i <;> fin_cases j <;> simp

/-- Inter-layer projected gain of `c • 1` under `twoNodeIdTopology`. -/
theorem gainInter_twoNode_smul_one (c : ℝ) :
    gainInter twoNodeIdTopology (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [gainInter_def, twoNodeIdTopology_interLayerMask]
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.hadamard_apply]

/-- Intra-layer projected gain of `c • 1` under `twoNodeIdTopology` vanishes. -/
theorem gainIntra_twoNode_smul_one (c : ℝ) :
    gainIntra twoNodeIdTopology (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 0 := by
  rw [gainIntra_def, twoNodeIdTopology_intraLayerMask]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.hadamard_apply]

private lemma closedLoopMat_unitNegOne_zero :
    closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology 0 1 0 =
      Matrix.of fun p q : DiscIdx 2 2 ↦
        if p.1 = 0 ∧ q.1 = 0 then (if p.2 = q.2 then (-1 : ℝ) else 0)
        else if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (1 : ℝ) else 0)
        else if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then (-1 : ℝ) else 0)
        else 0 := by
  rw [closedLoopMat_eq_lemma1 (by decide) unitNegOnePlant twoNodeIdTopology 0 one_ne_zero 0]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [tildeC_def, gainInter_def, gainIntra_def, Matrix.zero_hadamard, Matrix.zero_mul,
    add_zero, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    lambdaMat_apply, lambdaScalarMat_two, barA_apply, unitNegOnePlant, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;> simp [hab]

/-- Hurwitz stability of `(unitNegOnePlant, twoNodeIdTopology)` at `(0, 1, 0)`. -/
theorem closedLoopMat_unitNegOne_zero_hurw :
    (closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology 0 1 0).IsHurwitzStable := by
  rw [closedLoopMat_unitNegOne_zero]
  exact twoBlockDiag_isHurwitzStable (-1) (-1) (by norm_num) (by norm_num)

/-- Membership of `(0, 1, 0)` in `InStabilitySet` for `(unitNegOnePlant, twoNodeIdTopology)`. -/
theorem inStabilitySet_unitNegOne_zero :
    InStabilitySet (N := 2) unitNegOnePlant twoNodeIdTopology (0, 1, 0) := by
  rw [inStabilitySet_iff]
  exact ⟨one_pos, closedLoopMat_unitNegOne_zero_hurw, le_rfl, zero_le_one⟩

/-- Destabilization of `(unitNegOnePlant, twoNodeIdTopology)` at `(-2 I_2, 1, 0)` with
eigenvalue `+1`. -/
theorem not_isHurwitz_unitNegOne_destab :
    ¬ (closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology
      (-(2 : ℝ) • 1) 1 0).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro hHurw
  let v : DiscIdx 2 2 → ℂ := fun p ↦
    if p.1 = 0 ∧ p.2 = 0 then (1 / 2 : ℂ) else if p.1 = 1 ∧ p.2 = 0 then 1 else 0
  have hv : v ≠ 0 := by
    intro h
    have hv10 : v (1, 0) = 0 := congrFun h (1, 0)
    simp [v] at hv10
  have heig : ((closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology
      (-(2 : ℝ) • 1) 1 0).map (algebraMap ℝ ℂ)) *ᵥ v = (1 : ℂ) • v := by
    have hAcl : closedLoopMat (N := 2) unitNegOnePlant twoNodeIdTopology (-(2 : ℝ) • 1) 1 0 =
        Matrix.of fun p q : DiscIdx 2 2 ↦
          if p.1 = 0 ∧ q.1 = 0 then -(if p.2 = q.2 then (1 : ℝ) else 0)
          else if p.1 = 0 ∧ q.1 = 1 then (if p.2 = q.2 then (1 : ℝ) else 0)
          else if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then (1 : ℝ) else 0)
          else 0 := by
      have htc : ∀ i j a b : Fin 2, (scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
          tildeC (N := 2) twoNodeIdTopology (-(2 : ℝ) • 1) 0) (i, a) (j, b) =
          if i = 1 ∧ j = 1 then (if a = b then -(2 : ℝ) else 0) else 0 := by
        intro i j a b
        rw [scriptB_def, Matrix.mul_one, tildeC_def, gainInter_twoNode_smul_one,
          gainIntra_twoNode_smul_one, Matrix.zero_mul, add_zero, ndMat_def,
          liftM_two_mul_vecKronId_transpose]
        fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
          simp [ndVec_two_zero_0, ndVec_two_zero_1]
      rw [closedLoopMat_eq_lemma1 (by decide) unitNegOnePlant twoNodeIdTopology (-(2 : ℝ) • 1)
        one_ne_zero 0]
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        lambdaMat_apply, lambdaScalarMat_two, barA_apply, unitNegOnePlant, htc, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;> simp [hab]
      norm_num
    rw [hAcl]
    ext ⟨i, a⟩
    fin_cases i <;> fin_cases a <;>
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, v]
    norm_num
  have hneg := hHurw 1 v hv heig
  norm_num at hneg

end SharedTwoNodeWitnesses

end Papers.arxiv_2102_02403
