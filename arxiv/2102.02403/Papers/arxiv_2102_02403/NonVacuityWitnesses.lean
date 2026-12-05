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

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2102_02403.CounterexamplePlants
public import Papers.arxiv_2102_02403.OuterAlgorithm

import Mathlib.Tactic

/-!
# Joint Intended-Domain Non-Vacuity Witnesses (`arXiv:2102.02403v1`)

This module constructs concrete non-degenerate cyber-physical system witnesses on canonical
`CpsPlant`, `LqrWeights`, `CyberTopology`, and `BandwidthParams` carriers jointly inhabiting the
nominal and co-design headline feasibility predicates and existence theorems:

1. Nominal `2`-CN witness (`diagNegFivePlant`, `diagNegFiveWeights`, `twoNodeIdTopology`,
   `diagKStar`, `bpWitness`) with nonzero inter-layer and intra-layer link counts
   (`n_{cp} = 4`, `n_{cc} = 2`), explicit Gramians `diagKStarP` and `diagKStarL`, and joint
   inhabitation of `IsO1Feasible` and `exists_bandwidths_of_isO1Feasible`.
2. Nonzero witnesses (`witnessDK1`, `witnessKHat`) inhabiting `IsCodesignKOmegaFeasible`,
   `IsO21Feasible`, `IsCodesignKCFeasible`, and `IsO22Feasible`.

Direct `c_{min}` minimization, certified inner-ADMM, outer-loop, and `3`-CN topology redesign
witnesses live in `Papers.arxiv_2102_02403.AlgorithmAndTopologyWitnesses`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Operator-Norm, Diagonal-Dominance, and `N = 2` Discretization Helpers -/

section MatrixWitnessHelpers

open scoped Matrix.Norms.L2Operator

/-- Rational Frobenius trace bound on the Euclidean `L^2`-operator norm: if `0 ≤ R` and
`Tr(Aᵀ A) ≤ R ^ 2`, then `‖A‖ ≤ R`. -/
theorem l2_opNorm_le_of_trace_mul_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {R : ℝ} (hR : 0 ≤ R)
    (htr : (Aᵀ * A).trace ≤ R ^ 2) : ‖A‖ ≤ R := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hR fun x ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR (norm_nonneg x)), mul_pow]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  change ∑ i : m, (∑ j : n, A i j * x j) ^ 2 ≤ R ^ 2 * ∑ j : n, x j ^ 2
  calc ∑ i : m, (∑ j : n, A i j * x j) ^ 2
      ≤ ∑ i : m, (∑ j : n, A i j ^ 2) * ∑ j : n, x j ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * ∑ j : n, x j ^ 2 := (Finset.sum_mul _ _ _).symm
    _ ≤ R ^ 2 * ∑ j : n, x j ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have htr_eq : (Aᵀ * A).trace = ∑ i : m, ∑ j : n, A i j ^ 2 := by
            simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
              Matrix.transpose_apply, sq]
            exact Finset.sum_comm
          linarith

/-- If `-(Aᵀ + A)` has nonnegative diagonal entries and is strictly row diagonally dominant, then
`A` is Hurwitz stable (via `P = I` in Lyapunov's criterion). -/
theorem isHurwitzStable_of_negSymm_sdd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hdiag : ∀ p : ι, 0 ≤ (-(Aᵀ + A)) p p)
    (hdom : (-(Aᵀ + A)).IsStrictlyRowDiagDominant) :
    A.IsHurwitzStable := by
  have hsymm : (-(Aᵀ + A)).IsSymm := by
    ext i j
    simp [add_comm]
  have hHerm : (-(Aᵀ + A)).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hsymm
  have hdiag' : ∀ p : ι, 0 ≤ RCLike.re ((-(Aᵀ + A)) p p) := fun p ↦ by
    simpa using hdiag p
  have hlyap : (-(Aᵀ * (1 : Matrix ι ι ℝ) + (1 : Matrix ι ι ℝ) * A)).PosDef := by
    simpa [Matrix.mul_one, Matrix.one_mul] using
      hHerm.posDef_of_isStrictlyRowDiagDominant hdiag' hdom
  exact Matrix.isHurwitzStable_of_posDef_lyapunov Matrix.PosDef.one hlyap

/-- Hurwitz stability of `-5 I_n` for any `n : \mathbb{N}`. -/
theorem neg_five_isHurwitzStable (n : ℕ) :
    (-(5 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
  intro z v hv hmul
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have heq : -(5 : ℂ) * v i = z * v i := by
    have h := congrFun hmul i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Complex.coe_algebraMap, apply_ite, Complex.ofReal_neg,
      Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_one] at h
    exact h
  have hz : z = -5 := mul_right_cancel₀ hi (by linear_combination -heq)
  rw [hz]
  simp only [Complex.neg_re, Complex.re_ofNat]
  norm_num

/-- Exact affine representation of `chiExact` matching `ndMat 2 2 c` for every `c : ℝ`. -/
def witnessChiExact : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 0) else if j = 0 then -1 else 1

/-- Exact entrywise formula for `ndMat 2 n c` at any delay ratio `c : ℝ`. -/
theorem ndMat_two_apply (n : ℕ) (c : ℝ) (i : Fin 2) (a b : Fin n) :
    ndMat 2 n c (i, a) b = if a = b then (if i = 0 then c else 1 - c) else 0 := by
  rw [← affineNdApprox_two_exact n c, affineNdApprox_apply]
  fin_cases i <;> (by_cases hab : a = b <;> simp [hab]); ring

end MatrixWitnessHelpers

/-! ### 2. Two-CN Nominal CPS Witness, Gramians, and `O1` Feasibility -/

section TwoNodeNominalWitness

open scoped Matrix.Norms.L2Operator

/-- Well-conditioned stable `2 × 2` plant `A = -5 I_2, B = B_w = I_2`. -/
def diagNegFivePlant : CpsPlant 2 2 2 :=
  { A := -(5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    B := 1
    Bw := 1
    stabilizable := (neg_five_isHurwitzStable 2).isContinuousStabilizable _ }

@[simp] theorem diagNegFivePlant_A :
    diagNegFivePlant.A = -(5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl
@[simp] theorem diagNegFivePlant_B : diagNegFivePlant.B = 1 := rfl
@[simp] theorem diagNegFivePlant_Bw : diagNegFivePlant.Bw = 1 := rfl

/-- Identity LQR weights `Q = I_2, R = I_2` for `diagNegFivePlant`. -/
def diagNegFiveWeights : LqrWeights diagNegFivePlant :=
  { Q := 1
    R := 1
    Q_posSemidef := Matrix.PosSemidef.one
    R_posDef := Matrix.PosDef.one
    detectable := (neg_five_isHurwitzStable 2).isContinuousDetectable _ }

@[simp] theorem diagNegFiveWeights_Q : diagNegFiveWeights.Q = 1 := rfl
@[simp] theorem diagNegFiveWeights_R : diagNegFiveWeights.R = 1 := rfl

/-- Nominal fully-coupled feedback gain `K^* = (1/2) [[1, 1], [1, 1]]`. -/
noncomputable def diagKStar : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ 1 / 2

theorem diagKStar_def : diagKStar = Matrix.of (fun _ _ : Fin 2 ↦ (1 / 2 : ℝ)) := rfl

@[simp] theorem diagKStar_apply (i j : Fin 2) : diagKStar i j = 1 / 2 := rfl

/-- Positive network delay and cost parameter bundle with unit weights. -/
noncomputable def bpWitness : BandwidthParams :=
  { kappa := 1
    tauCpr := 1 / 4
    tauDpr := 1 / 4
    mCc := 1
    mCp := 1
    kappa_pos := one_pos
    tauCpr_pos := by norm_num
    tauDpr_pos := by norm_num
    mCc_pos := one_pos
    mCp_pos := one_pos }

@[simp] theorem bpWitness_kappa : bpWitness.kappa = 1 := rfl
@[simp] theorem bpWitness_tauCpr : bpWitness.tauCpr = 1 / 4 := rfl
@[simp] theorem bpWitness_tauDpr : bpWitness.tauDpr = 1 / 4 := rfl
@[simp] theorem bpWitness_mCc : bpWitness.mCc = 1 := rfl
@[simp] theorem bpWitness_mCp : bpWitness.mCp = 1 := rfl

/-- Any entrywise constant `2 × 2` gain matrix `K_{ij} = r` with `r ≠ 0` has `n_{cp} = 4`
and `n_{cc} = 2` under `twoNodeIdTopology`. -/
theorem constMat_link_counts {r : ℝ} (hr : r ≠ 0) :
    let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ r
    interLinkCount K = 4 ∧ intraChannelCount twoNodeIdTopology K = 2 := by
  intro K
  classical
  have hrow : nonzeroRowCount K = 2 := by
    rw [nonzeroRowCount_def, @Finset.filter_true_of_mem _ _ (Classical.decPred _) _
      (fun i _ ↦ ⟨0, by simp [K, hr]⟩), Finset.card_fin]
  have hcol : nonzeroColCount K = 2 := by
    rw [nonzeroColCount_def, @Finset.filter_true_of_mem _ _ (Classical.decPred _) _
      (fun j _ ↦ ⟨0, by simp [K, hr]⟩), Finset.card_fin]
  have hblk : ∀ p q : Fin 2, blockNonzero twoNodeIdTopology K p q := fun p q ↦ by
    rw [blockNonzero_def]
    exact ⟨p, q, (twoNodeIdTopology_inputMem p p).mpr rfl,
      (twoNodeIdTopology_stateMem q q).mpr rfl, by simp [K, hr]⟩
  have hout : ∀ q : Fin 2, outgoingIntraLinks twoNodeIdTopology K q = 1 := fun q ↦ by
    rw [outgoingIntraLinks_def]
    have heq : (@Finset.filter (Fin 2) (fun p : Fin 2 ↦ p ≠ q ∧ blockNonzero twoNodeIdTopology
        K p q) (Classical.decPred _) Finset.univ) = {1 - q} := by
      ext p
      rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, Finset.mem_singleton, hblk, and_true]
      fin_cases p <;> fin_cases q <;> decide
    rw [heq, Finset.card_singleton]
  have hncp : interLinkCount K = 4 := by rw [interLinkCount_def, hrow, hcol]
  have hncc : intraChannelCount twoNodeIdTopology K = 2 := by
    rw [intraChannelCount_def, Fin.sum_univ_two, hout 0, hout 1, twoNodeIdTopology_nVec]
    decide
  exact ⟨hncp, hncc⟩

/-- Link counts for `diagKStar` under `twoNodeIdTopology`. -/
theorem diagKStar_cnt :
    interLinkCount diagKStar = 4 ∧ intraChannelCount twoNodeIdTopology diagKStar = 2 := by
  rw [diagKStar_def]
  exact constMat_link_counts (by norm_num : (1 / 2 : ℝ) ≠ 0)

/-- Closed-form entrywise evaluation of `closedLoopMat` on `(diagNegFivePlant, twoNodeIdTopology)`
for any constant matrix `K_{ij} = r` and `tauO ≠ 0`. -/
theorem closedLoopMat_diagNegFive_constGain (r : ℝ) {tauO : ℝ} (htau : tauO ≠ 0) (c : ℝ)
    (i j a b : Fin 2) :
    closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology (Matrix.of fun _ _ ↦ r) tauO c
        (i, a) (j, b) =
      if i = 0 ∧ j = 0 then (if a = b then -(1 / tauO) else 0)
      else if i = 0 ∧ j = 1 then (if a = b then 1 / tauO else 0)
      else if i = 1 ∧ j = 0 then (if a = b then -(r * c) else -r)
      else if i = 1 ∧ j = 1 then (if a = b then -5 - r * (1 - c) else 0)
      else 0 := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ r
  have htc : ∀ p q x y : Fin 2,
      (scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) * tildeC (N := 2) twoNodeIdTopology K c)
        (p, x) (q, y) =
        if p = 1 ∧ q = 0 then (if x = y then r * c else r)
        else if p = 1 ∧ q = 1 then (if x = y then r * (1 - c) else 0)
        else 0 := by
    intro p q x y
    rw [scriptB_def, Matrix.mul_one, liftM_def, tildeC_def, gainInter_def, gainIntra_def,
      twoNodeIdTopology_interLayerMask, twoNodeIdTopology_intraLayerMask, Matrix.mul_apply]
    simp only [vecKronId_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.hadamard_apply, Matrix.one_apply, Matrix.of_apply, ndMat_two_apply, noMat_apply,
      Fin.sum_univ_two, K]
    fin_cases p <;> fin_cases q <;> fin_cases x <;> fin_cases y <;> simp
  rw [closedLoopMat_eq_lemma1 (by decide) diagNegFivePlant twoNodeIdTopology K htau c]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, lambdaMat_apply,
    lambdaScalarMat_two, barA_apply, diagNegFivePlant_A, diagNegFivePlant_B, htc]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp

private lemma closedLoopMat_diagNegFive_diagKStar (i j a b : Fin 2) :
    closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)
        (i, a) (j, b) =
      if i = 0 ∧ j = 0 then (if a = b then (-1 : ℝ) else 0)
      else if i = 0 ∧ j = 1 then (if a = b then (1 : ℝ) else 0)
      else if i = 1 ∧ j = 0 then (if a = b then -(1 / 4 : ℝ) else -(1 / 2 : ℝ))
      else if i = 1 ∧ j = 1 then (if a = b then -(21 / 4 : ℝ) else 0)
      else 0 := by
  rw [diagKStar_def, closedLoopMat_diagNegFive_constGain (1 / 2) one_ne_zero (1 / 2) i j a b]
  fin_cases i <;> fin_cases j <;> (by_cases hab : a = b <;> simp [hab]) <;> norm_num

private lemma tildeC_diagKStar (a j b : Fin 2) :
    tildeC (N := 2) twoNodeIdTopology diagKStar (1 / 2) a (j, b) =
      if j = 0 then (if a = b then (1 / 4 : ℝ) else 1 / 2)
      else if a = b then (1 / 4 : ℝ) else 0 := by
  rw [tildeC_def, gainInter_def, gainIntra_def, twoNodeIdTopology_interLayerMask,
    twoNodeIdTopology_intraLayerMask]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.hadamard_apply,
    Matrix.one_apply, Matrix.of_apply, ndMat_two_apply, noMat_apply, diagKStar_apply]
  fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num

/-- Hurwitz stability of `(diagNegFivePlant, twoNodeIdTopology)` at `(diagKStar, 1, 1/2)`. -/
theorem diagKStar_hurw :
    (closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)).IsHurwitzStable
    := by
  refine isHurwitzStable_of_negSymm_sdd ?_ ?_
  · intro ⟨i, a⟩
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply,
      closedLoopMat_diagNegFive_diagKStar]
    fin_cases i <;> fin_cases a <;> norm_num
  · rw [Matrix.isStrictlyRowDiagDominant_iff]
    intro ⟨i, a⟩
    rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.neg_apply, Matrix.add_apply,
      Matrix.transpose_apply, closedLoopMat_diagNegFive_diagKStar, Real.norm_eq_abs]
    fin_cases i <;> fin_cases a <;> norm_num

/-- Membership of `(diagKStar, 1, 1/2)` in `InStabilitySet`. -/
theorem diagKStar_inStabilitySet :
    InStabilitySet (N := 2) diagNegFivePlant twoNodeIdTopology (diagKStar, 1, 1 / 2) := by
  rw [inStabilitySet_iff]
  exact ⟨one_pos, diagKStar_hurw, by norm_num, by norm_num⟩

/-- Exact closed-form observability Gramian `P^*` at `(diagKStar, 1, 1/2)`. -/
noncomputable def diagKStarP : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ :=
  Matrix.of fun p q : DiscIdx 2 2 ↦
    if p.1 = 0 ∧ q.1 = 0 then (if p.2 = q.2 then 271 / 2000 else 209 / 2000)
    else if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then 319 / 3000 else 2 / 375)
    else if p.2 = q.2 then 27 / 1000 else 7 / 250

/-- Exact closed-form controllability Gramian `L^*` at `(diagKStar, 1, 1/2)`. -/
noncomputable def diagKStarL : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ :=
  Matrix.of fun p q : DiscIdx 2 2 ↦
    if p.1 = 1 ∧ q.1 = 1 then (if p.2 = q.2 then 71 / 750 else -1 / 750)
    else if p.2 = q.2 then 11 / 750 else -1 / 750

/-- Exact verification `lyapunovP diagNegFiveWeights twoNodeIdTopology diagKStar 1 (1/2) =
diagKStarP`. -/
theorem diagKStar_lyapunovP_eq :
    lyapunovP (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar 1 (1 / 2) = diagKStarP := by
  symm
  refine (lyapunovP_spec (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar_hurw).2.2.2
    diagKStarP ?_
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [closedLoopOutputGram_def, tildeQ_def, liftM_def, diagNegFiveWeights_Q, diagNegFiveWeights_R,
    Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
    vecKronId_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    closedLoopMat_diagNegFive_diagKStar, tildeC_diagKStar]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [diagKStarP]

/-- Exact verification `lyapunovL diagNegFivePlant twoNodeIdTopology diagKStar 1 (1/2) =
diagKStarL`. -/
theorem diagKStar_lyapunovL_eq :
    lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2) = diagKStarL := by
  symm
  refine (lyapunovL_spec (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar_hurw).2.2.2
    diagKStarL ?_
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [scriptBw_def, liftM_def, diagNegFivePlant_Bw, Matrix.mul_one]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
    vecKronId_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    closedLoopMat_diagNegFive_diagKStar]
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [diagKStarL]

/-- Joint non-vacuity witness for `IsO1Feasible` and `exists_bandwidths_of_isO1Feasible` at
`(diagKStar, 1/2, 1)` with budget `S_b = 40`. -/
theorem diagKStar_isO1Feasible_and_bandwidths :
    IsO1Feasible (N := 2) diagNegFivePlant twoNodeIdTopology bpWitness 40 diagKStar (1 / 2) 1 ∧
      ∃ bcp bcc : ℝ,
        0 < bcp ∧ 0 < bcc ∧
        interDelay bpWitness diagKStar bcp = 1 / 2 ∧
        totalDelay (intraDelay twoNodeIdTopology bpWitness diagKStar bcc)
          (interDelay bpWitness diagKStar bcp) = 1 ∧
        bandwidthCostFromBandwidths bpWitness bcp bcc ≤ 40 := by
  have hcnt := diagKStar_cnt
  have hstab : InStabilitySet (N := 2) diagNegFivePlant twoNodeIdTopology
      (diagKStar, 1, (1 / 2 : ℝ) / 1) := by
    simpa using diagKStar_inStabilitySet
  have hfeas :
      IsO1Feasible (N := 2) diagNegFivePlant twoNodeIdTopology bpWitness 40
        diagKStar (1 / 2) 1 := by
    refine ⟨by norm_num [bpWitness], by norm_num [bpWitness], hstab, ?_⟩
    rw [bandwidthCostDelays_def, hcnt.1, hcnt.2]
    norm_num [bpWitness]
  exact ⟨hfeas, exists_bandwidths_of_isO1Feasible hfeas (by omega) (by omega)⟩

end TwoNodeNominalWitness

/-! ### 3. Repaired SDP and Direct `c_{min}` Non-Vacuity Witnesses -/

section CodesignWitnesses

open scoped Matrix.Norms.L2Operator

/-- Nonzero gain perturbation `dK_1 = (-1/100) [[1, 1], [1, 1]]`. -/
noncomputable def witnessDK1 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ -(1 / 100 : ℝ)

theorem witnessDK1_def :
    witnessDK1 = Matrix.of (fun _ _ : Fin 2 ↦ -(1 / 100 : ℝ)) := rfl

@[simp] theorem witnessDK1_apply (i j : Fin 2) : witnessDK1 i j = -(1 / 100 : ℝ) := rfl

/-- Updated feedback gain `\hat{K} = K^* + dK_1 = (49/100) [[1, 1], [1, 1]]`. -/
noncomputable def witnessKHat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun _ _ : Fin 2 ↦ (49 / 100 : ℝ)

theorem witnessKHat_def :
    witnessKHat = Matrix.of (fun _ _ : Fin 2 ↦ (49 / 100 : ℝ)) := rfl

@[simp] theorem witnessKHat_apply (i j : Fin 2) : witnessKHat i j = 49 / 100 := rfl

theorem witnessKHat_eq : diagKStar + witnessDK1 = witnessKHat := by
  ext i j
  simp [diagKStar_apply, witnessDK1_apply, witnessKHat_apply]
  norm_num

/-- Link counts for `witnessKHat` under `twoNodeIdTopology`. -/
theorem witnessKHat_cnt :
    interLinkCount witnessKHat = 4 ∧ intraChannelCount twoNodeIdTopology witnessKHat = 2 := by
  rw [witnessKHat_def]
  exact constMat_link_counts (by norm_num : (49 / 100 : ℝ) ≠ 0)

/-- Nonzero joint intended-domain witness inhabiting `IsCodesignKOmegaFeasible` and
`IsO21Feasible`. -/
theorem witness_isCodesignKOmega_and_isO21 :
    let dP : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ := (1 / 5 : ℝ) • 1
    witnessDK1 ≠ 0 ∧
      (-(1 / 100 : ℝ)) ≠ 0 ∧
      dP ≠ 0 ∧
      IsCodesignKOmegaFeasible (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar 1 (1 / 2)
        witnessDK1 (-(1 / 100)) dP (1 / 20) (1 / 100) (1 / 5) ∧
      IsO21Feasible (N := 2) diagNegFiveWeights twoNodeIdTopology bpWitness diagKStar 1 (1 / 2)
        witnessDK1 (-(1 / 100)) dP (1 / 20) (1 / 100) (1 / 5) := by
  let dP : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ := (1 / 5 : ℝ) • 1
  have hdK_ne : witnessDK1 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessDK1_apply] at h00
  have hdP_ne : dP ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h (0, 0)) (0, 0)
    simp [dP] at h00
  have hdP_symm : dP.IsSymm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [dP, Matrix.one_apply, eq_comm]
  have hdP_norm : ‖dP‖ ≤ (1 / 5 : ℝ) := by
    rw [show dP = Matrix.diagonal (fun _ : DiscIdx 2 2 ↦ (1 / 5 : ℝ)) by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp [dP, Matrix.one_apply, Matrix.diagonal_apply],
        Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num
  have hLam_norm : ‖(lambdaMat 2 2)ᵀ * dP‖ ≤ (2 / 5 : ℝ) := by
    refine l2_opNorm_le_of_trace_mul_le ((lambdaMat 2 2)ᵀ * dP) (by norm_num) ?_
    simp only [dP, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, lambdaMat_apply, lambdaScalarMat_two,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hdCt_entry : ∀ a j b : Fin 2,
      tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2) a (j, b) =
        if j = 0 then (if a = b then -(1 / 200 : ℝ) else -(1 / 100 : ℝ))
        else if a = b then -(1 / 200 : ℝ) else 0 := fun a j b ↦ by
    rw [tildeC_def, gainInter_def, gainIntra_def, twoNodeIdTopology_interLayerMask,
      twoNodeIdTopology_intraLayerMask]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.hadamard_apply,
      Matrix.one_apply, Matrix.of_apply, ndMat_two_apply, noMat_apply, witnessDK1_apply]
    fin_cases a <;> fin_cases j <;> fin_cases b <;> norm_num
  have hBdC_norm :
      ‖scriptB 2 diagNegFivePlant.B * tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2)‖ ≤
        (1 / 50 : ℝ) := by
    refine l2_opNorm_le_of_trace_mul_le _ (by norm_num) ?_
    rw [scriptB_def, liftM_def, diagNegFivePlant_B, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      vecKronId_apply, hdCt_entry, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hdC_norm :
      ‖CFC.sqrt diagNegFiveWeights.R * tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2)‖ ≤
        (1 / 50 : ℝ) := by
    refine l2_opNorm_le_of_trace_mul_le _ (by norm_num) ?_
    rw [diagNegFiveWeights_R, CFC.sqrt_one, Matrix.one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      hdCt_entry, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have halpha_bd :
      2 * (1 / 100 : ℝ) * ‖(lambdaMat 2 2)ᵀ * dP‖ +
        2 * (1 / 5 : ℝ) *
          ‖scriptB 2 diagNegFivePlant.B * tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2)‖ +
        ‖CFC.sqrt diagNegFiveWeights.R *
          tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2)‖ ^ 2 ≤ (1 / 20 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hLam_norm (by norm_num : (0 : ℝ) ≤ 2 * (1 / 100))
    have h2 := mul_le_mul_of_nonneg_left hBdC_norm (by norm_num : (0 : ℝ) ≤ 2 * (1 / 5))
    have h3 : ‖CFC.sqrt diagNegFiveWeights.R *
        tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2)‖ ^ 2 ≤ (1 / 50 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hdC_norm 2
    linarith
  have hPpsd := (lyapunovP_spec (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar_hurw).2.2.1
  have hPpd : (lyapunovP (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar (1 / 1) (1 / 2) +
      dP).PosDef := by
    rw [one_div_one]
    exact posSemidef_add_posDef hPpsd (smul_one_posDef_of_pos (by norm_num : (0 : ℝ) < 1 / 5))
  let LmiMat : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ :=
    -(codesignKOmegaPhi0
        (closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar (1 / 1) (1 / 2))
        (lyapunovP (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar (1 / 1)
          (1 / 2) + dP) +
      codesignKOmegaPhi1 (codesignKOmegaA1 (N := 2) diagNegFivePlant twoNodeIdTopology witnessDK1
        (-(1 / 100)) (1 / 2)) (lyapunovP (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar
        (1 / 1) (1 / 2)) +
      codesignKOmegaPsi0 (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar witnessDK1
        (1 / 2) +
      (1 / 20 : ℝ) • (1 : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ))
  have hLmi_expand :
      LmiMat =
        -(((closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2))ᵀ *
            (diagKStarP + dP) +
            (diagKStarP + dP) *
              closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)) +
          (((-(1 / 100 : ℝ)) • lambdaMat 2 2 -
              scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
                tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2))ᵀ * diagKStarP +
            diagKStarP * ((-(1 / 100 : ℝ)) • lambdaMat 2 2 -
              scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
                tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2))) +
          (tildeQ 2 1 +
            (tildeC (N := 2) twoNodeIdTopology diagKStar (1 / 2))ᵀ *
              (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              tildeC (N := 2) twoNodeIdTopology diagKStar (1 / 2) +
            (tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2))ᵀ *
              (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              tildeC (N := 2) twoNodeIdTopology diagKStar (1 / 2) +
            (tildeC (N := 2) twoNodeIdTopology diagKStar (1 / 2))ᵀ *
              (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              tildeC (N := 2) twoNodeIdTopology witnessDK1 (1 / 2)) +
          (1 / 20 : ℝ) • (1 : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ)) := by
    dsimp only [LmiMat]
    rw [one_div_one, diagKStar_lyapunovP_eq, codesignKOmegaPhi0_def, codesignKOmegaPhi1_def,
      codesignKOmegaA1_def, codesignKOmegaPsi0_def, diagNegFivePlant_B, diagNegFiveWeights_Q,
      diagNegFiveWeights_R]
  have hLmi_entry : ∀ i j a b : Fin 2, LmiMat (i, a) (j, b) =
      if i = 0 ∧ j = 0 then (if a = b then (4487 / 12500 : ℝ) else 709 / 100000)
      else if i = 1 ∧ j = 1 then (if a = b then (615593 / 300000 : ℝ) else 19 / 37500)
      else if a = b then -(29427 / 200000 : ℝ) else 20907 / 200000 := fun i j a b ↦ by
    rw [hLmi_expand, tildeQ_def, scriptB_def, liftM_def, Matrix.mul_one]
    simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      vecKronId_apply, lambdaMat_apply, lambdaScalarMat_two, Fintype.sum_prod_type,
      Fin.sum_univ_two, dP, closedLoopMat_diagNegFive_diagKStar, tildeC_diagKStar, hdCt_entry]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [diagKStarP]
  have hLmi_symm : LmiMat.IsSymm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.transpose_apply, hLmi_entry]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num
  have hLmi_posDef : LmiMat.PosDef := by
    have hHerm : LmiMat.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hLmi_symm
    refine hHerm.posDef_of_isStrictlyRowDiagDominant ?_ ?_
    · intro ⟨i, a⟩
      simp only [RCLike.re_to_real, hLmi_entry]
      fin_cases i <;> fin_cases a <;> norm_num
    · rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro ⟨i, a⟩
      rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hLmi_entry, Real.norm_eq_abs]
      fin_cases i <;> fin_cases a <;> norm_num
  have hKOm : IsCodesignKOmegaFeasible (N := 2) diagNegFiveWeights twoNodeIdTopology diagKStar
      1 (1 / 2) witnessDK1 (-(1 / 100)) dP (1 / 20) (1 / 100) (1 / 5) :=
    ⟨by norm_num, hdP_symm, hPpd, by norm_num, by norm_num, hdP_norm, halpha_bd, hLmi_posDef⟩
  have hcnt_star := diagKStar_cnt
  have hcnt_hat := witnessKHat_cnt
  have hSbw_eq : bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
      (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
      (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
      ((1 / 2 : ℝ) * 1) 1 = 40 := by
    rw [bandwidthCostDelays_def, hcnt_star.1, hcnt_star.2]
    norm_num [bpWitness]
  have hbwNum : bwDeltaTauNum (bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
      (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
      (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
      ((1 / 2 : ℝ) * 1) 1) (1 / 2) bpWitness.tauDpr bpWitness.tauCpr
      (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
      (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
      (1 / (1 + -(1 / 100 : ℝ))) ≤ 0 := by
    change (-bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
          (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
          (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
          ((1 / 2 : ℝ) * 1) 1 * ((1 / 2 : ℝ) * (1 - 1 / 2))) *
          (1 / (1 + -(1 / 100 : ℝ))) ^ 2 +
        (2 * (bpWitness.kappa * bpWitness.mCp) * ((interLinkCount diagKStar : ℕ) : ℝ) *
            (1 - 1 / 2) +
          (bpWitness.kappa * bpWitness.mCc) *
            ((intraChannelCount twoNodeIdTopology diagKStar : ℕ) : ℝ) * (1 / 2) +
          bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
            (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
            (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
            ((1 / 2 : ℝ) * 1) 1 *
            ((1 / 2 : ℝ) * bpWitness.tauCpr + (1 - 1 / 2) * bpWitness.tauDpr)) *
          (1 / (1 + -(1 / 100 : ℝ))) +
        -(bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
            (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
            (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
            ((1 / 2 : ℝ) * 1) 1 * bpWitness.tauDpr * bpWitness.tauCpr +
          2 * (bpWitness.kappa * bpWitness.mCp) * ((interLinkCount diagKStar : ℕ) : ℝ) *
            bpWitness.tauCpr +
          (bpWitness.kappa * bpWitness.mCc) *
            ((intraChannelCount twoNodeIdTopology diagKStar : ℕ) : ℝ) * bpWitness.tauDpr) ≤ 0
    rw [hSbw_eq, hcnt_star.1, hcnt_star.2]
    norm_num [bpWitness]
  refine ⟨hdK_ne, by norm_num, hdP_ne, hKOm, by norm_num, by norm_num, ?_,
    by norm_num [bpWitness], by norm_num [bpWitness], ?_, ?_, ?_⟩
  · rw [one_div_one]
    exact hKOm
  · rw [one_div_one]
    exact hbwNum
  · rw [witnessKHat_eq, hcnt_hat.1, hcnt_star.1]
  · rw [witnessKHat_eq, hcnt_hat.2, hcnt_star.2]

/-- Nonzero joint intended-domain witness inhabiting `IsCodesignKCFeasible` and `IsO22Feasible`. -/
theorem witness_isCodesignKC_and_isO22 :
    let dL : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ := (1 / 5 : ℝ) • 1
    let ndApprox := affineNdApprox 2 2 witnessChiExact
    witnessDK1 ≠ 0 ∧
      ((11 / 20 : ℝ) ≠ 1 / 2) ∧
      dL ≠ 0 ∧
      IsCodesignKCFeasible (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)
        witnessDK1 (11 / 20) dL ndApprox (1 / 20) (1 / 5) (1 / 10) 0 ∧
      IsO22Feasible (N := 2) diagNegFivePlant twoNodeIdTopology bpWitness diagKStar 1 (1 / 2)
        witnessDK1 (11 / 20) dL ndApprox (1 / 20) (1 / 5) (1 / 10) 0 := by
  let dL : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ := (1 / 5 : ℝ) • 1
  let ndApprox := affineNdApprox 2 2 witnessChiExact
  have hdK_ne : witnessDK1 ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    simp [witnessDK1_apply] at h00
  have hdL_ne : dL ≠ 0 := fun h ↦ by
    have h00 := congrFun (congrFun h (0, 0)) (0, 0)
    simp [dL] at h00
  have hdL_symm : dL.IsSymm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [dL, Matrix.one_apply, eq_comm]
  have hnd_approx : ∀ c : ℝ, ndApprox c = ndMat 2 2 c := affineNdApprox_two_exact 2
  have hndErr : ndMat 2 2 (11 / 20) - ndApprox (11 / 20) = 0 := by
    rw [hnd_approx, sub_self]
  have hdL_norm : ‖dL‖ ≤ (1 / 5 : ℝ) := by
    rw [show dL = Matrix.diagonal (fun _ : DiscIdx 2 2 ↦ (1 / 5 : ℝ)) by
          ext ⟨i, a⟩ ⟨j, b⟩
          simp [dL, Matrix.one_apply, Matrix.diagonal_apply],
        Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun _ ↦ by norm_num
  have hdNd_norm : ‖ndApprox (11 / 20) - ndMat 2 2 (1 / 2)‖ ≤ (1 / 10 : ℝ) := by
    refine l2_opNorm_le_of_trace_mul_le _ (by norm_num) ?_
    rw [hnd_approx]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, ndMat_two_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hBdK_mix :
      ‖scriptB 2 diagNegFivePlant.B *
          (gainInter twoNodeIdTopology witnessDK1 * (ndMat 2 2 (1 / 2))ᵀ +
            gainIntra twoNodeIdTopology witnessDK1 * (noMat 2 2)ᵀ)‖ ≤ (1 / 50 : ℝ) := by
    refine l2_opNorm_le_of_trace_mul_le _ (by norm_num) ?_
    rw [scriptB_def, liftM_def, diagNegFivePlant_B, Matrix.mul_one, gainInter_def, gainIntra_def,
      twoNodeIdTopology_interLayerMask, twoNodeIdTopology_intraLayerMask]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.hadamard_apply, Matrix.one_apply, Matrix.of_apply, vecKronId_apply,
      ndMat_two_apply, noMat_apply, witnessDK1_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hBdKd :
      ‖scriptB 2 diagNegFivePlant.B * gainInter twoNodeIdTopology witnessDK1‖ ≤ (1 / 50 : ℝ) := by
    refine l2_opNorm_le_of_trace_mul_le _ (by norm_num) ?_
    rw [scriptB_def, liftM_def, diagNegFivePlant_B, Matrix.mul_one, gainInter_def,
      twoNodeIdTopology_interLayerMask]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.hadamard_apply, Matrix.one_apply, vecKronId_apply, witnessDK1_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hBKdNd :
      ‖scriptB 2 diagNegFivePlant.B * gainInter twoNodeIdTopology diagKStar *
          (ndApprox (11 / 20) - ndMat 2 2 (1 / 2))ᵀ‖ ≤ (1 / 20 : ℝ) := by
    refine l2_opNorm_le_of_trace_mul_le _ (by norm_num) ?_
    rw [hnd_approx, scriptB_def, liftM_def, diagNegFivePlant_B, Matrix.mul_one, gainInter_def,
      twoNodeIdTopology_interLayerMask]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.hadamard_apply, Matrix.one_apply, vecKronId_apply,
      ndMat_two_apply, diagKStar_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  have hLstar_norm :
      ‖lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)‖ ≤
        (1 / 5 : ℝ) := by
    rw [diagKStar_lyapunovL_eq]
    refine l2_opNorm_le_of_trace_mul_le diagKStarL (by norm_num) ?_
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num [diagKStarL]
  have halpha_bd :
      2 * (1 / 5 : ℝ) * ‖scriptB 2 diagNegFivePlant.B *
            (gainInter twoNodeIdTopology witnessDK1 * (ndMat 2 2 (1 / 2))ᵀ +
              gainIntra twoNodeIdTopology witnessDK1 * (noMat 2 2)ᵀ)‖ +
        2 * ((1 / 5 : ℝ) * (1 / 10 : ℝ) *
              ‖scriptB 2 diagNegFivePlant.B * gainInter twoNodeIdTopology witnessDK1‖ +
            (1 / 5 : ℝ) * ‖scriptB 2 diagNegFivePlant.B * gainInter twoNodeIdTopology diagKStar *
              (ndApprox (11 / 20) - ndMat 2 2 (1 / 2))ᵀ‖ +
            (1 / 10 : ℝ) * ‖scriptB 2 diagNegFivePlant.B * gainInter twoNodeIdTopology witnessDK1‖ *
              ‖lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)‖ +
            0 * ‖scriptB 2 diagNegFivePlant.B *
              gainInter twoNodeIdTopology (diagKStar + witnessDK1)‖ *
              (‖lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)‖ +
                1 / 5)) ≤ (1 / 20 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hBdK_mix (by norm_num : (0 : ℝ) ≤ 2 * (1 / 5))
    have h2 := mul_le_mul_of_nonneg_left hBdKd
      (by norm_num : (0 : ℝ) ≤ 2 * ((1 / 5 : ℝ) * (1 / 10)))
    have h3 := mul_le_mul_of_nonneg_left hBKdNd (by norm_num : (0 : ℝ) ≤ 2 * (1 / 5 : ℝ))
    have h4 : (1 / 10 : ℝ) * ‖scriptB 2 diagNegFivePlant.B *
          gainInter twoNodeIdTopology witnessDK1‖ *
        ‖lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)‖ ≤
        (1 / 10) * (1 / 50) * (1 / 5) := by gcongr
    simp only [zero_mul, add_zero]
    linarith
  have hLpsd := (lyapunovL_spec (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar_hurw).2.2.1
  have hLpd : (lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2) +
      dL).PosDef :=
    posSemidef_add_posDef hLpsd (smul_one_posDef_of_pos (by norm_num : (0 : ℝ) < 1 / 5))
  let LmiMat : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ :=
    -(codesignKCPhi0 (closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2))
        (lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2) + dL) +
      codesignKCPhi1 (codesignKCA1 (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar witnessDK1
        (1 / 2) (ndApprox (11 / 20) - ndMat 2 2 (1 / 2)))
        (lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)) +
      scriptBw 2 diagNegFivePlant.Bw * (scriptBw 2 diagNegFivePlant.Bw)ᵀ +
      (1 / 20 : ℝ) • (1 : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ))
  have hLmi_expand :
      LmiMat =
        -((closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2) *
              (diagKStarL + dL) +
            (diagKStarL + dL) *
              (closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2))ᵀ) +
          ((-scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) * (gainInter twoNodeIdTopology diagKStar *
                (ndMat 2 2 (11 / 20) - ndMat 2 2 (1 / 2))ᵀ +
              gainInter twoNodeIdTopology witnessDK1 * (ndMat 2 2 (1 / 2))ᵀ +
              gainIntra twoNodeIdTopology witnessDK1 * (noMat 2 2)ᵀ)) * diagKStarL +
            diagKStarL * (-scriptB 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
              (gainInter twoNodeIdTopology diagKStar *
                (ndMat 2 2 (11 / 20) - ndMat 2 2 (1 / 2))ᵀ +
              gainInter twoNodeIdTopology witnessDK1 * (ndMat 2 2 (1 / 2))ᵀ +
              gainIntra twoNodeIdTopology witnessDK1 * (noMat 2 2)ᵀ))ᵀ) +
          scriptBw 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) *
            (scriptBw 2 (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ +
          (1 / 20 : ℝ) • (1 : Matrix (DiscIdx 2 2) (DiscIdx 2 2) ℝ)) := by
    dsimp only [LmiMat]
    rw [hnd_approx, diagKStar_lyapunovL_eq, codesignKCPhi0_def, codesignKCPhi1_def,
      codesignKCA1_def, diagNegFivePlant_B, diagNegFivePlant_Bw]
  have hLmi_entry : ∀ i j a b : Fin 2, LmiMat (i, a) (j, b) =
      if i = 0 ∧ j = 0 then (if a = b then (7 / 20 : ℝ) else 0)
      else if i = 1 ∧ j = 1 then (if a = b then (15337 / 7500 : ℝ) else -(1 / 3750))
      else if a = b then -(563 / 3750 : ℝ) else 749 / 7500 := fun i j a b ↦ by
    rw [hLmi_expand, scriptB_def, scriptBw_def, liftM_def, Matrix.mul_one]
    simp only [gainInter_def, gainIntra_def, twoNodeIdTopology_interLayerMask,
      twoNodeIdTopology_intraLayerMask, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.hadamard_apply, Matrix.of_apply, smul_eq_mul, vecKronId_apply, ndMat_two_apply,
      noMat_apply, Fintype.sum_prod_type, Fin.sum_univ_two, dL,
      closedLoopMat_diagNegFive_diagKStar, diagKStar_apply, witnessDK1_apply]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      norm_num [diagKStarL]
  have hLmi_symm : LmiMat.IsSymm := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.transpose_apply, hLmi_entry]
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> norm_num
  have hLmi_posDef : LmiMat.PosDef := by
    have hHerm : LmiMat.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hLmi_symm
    refine hHerm.posDef_of_isStrictlyRowDiagDominant ?_ ?_
    · intro ⟨i, a⟩
      simp only [RCLike.re_to_real, hLmi_entry]
      fin_cases i <;> fin_cases a <;> norm_num
    · rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro ⟨i, a⟩
      rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hLmi_entry, Real.norm_eq_abs]
      fin_cases i <;> fin_cases a <;> norm_num
  have hKC : IsCodesignKCFeasible (N := 2) diagNegFivePlant twoNodeIdTopology diagKStar 1 (1 / 2)
      witnessDK1 (11 / 20) dL ndApprox (1 / 20) (1 / 5) (1 / 10) 0 :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, hdL_symm, hLpd, hdL_norm, hdNd_norm,
      by simp [hndErr], halpha_bd, hLmi_posDef⟩
  have hcnt_star := diagKStar_cnt
  have hcnt_hat := witnessKHat_cnt
  have hSbw_eq : bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
      (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
      (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
      ((1 / 2 : ℝ) * 1) 1 = 40 := by
    rw [bandwidthCostDelays_def, hcnt_star.1, hcnt_star.2]
    norm_num [bpWitness]
  have hbwNum : bwDeltaCNum (bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
      (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
      (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
      ((1 / 2 : ℝ) * 1) 1) 1 bpWitness.tauDpr bpWitness.tauCpr
      (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
      (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
      (11 / 20) ≤ 0 := by
    change (bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
          (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
          (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
          ((1 / 2 : ℝ) * 1) 1 * (1 : ℝ) ^ 2) * (11 / 20 : ℝ) ^ 2 +
        ((1 : ℝ) * (-bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
            (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
            (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
            ((1 / 2 : ℝ) * 1) 1 * (1 + (bpWitness.tauDpr - bpWitness.tauCpr)) -
          2 * (bpWitness.kappa * bpWitness.mCp) * ((interLinkCount diagKStar : ℕ) : ℝ) +
          (bpWitness.kappa * bpWitness.mCc) *
            ((intraChannelCount twoNodeIdTopology diagKStar : ℕ) : ℝ))) * (11 / 20 : ℝ) +
        ((bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
            (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
            (interLinkCount diagKStar) (intraChannelCount twoNodeIdTopology diagKStar)
            ((1 / 2 : ℝ) * 1) 1 * bpWitness.tauDpr +
          2 * (bpWitness.kappa * bpWitness.mCp) * ((interLinkCount diagKStar : ℕ) : ℝ)) *
            (1 - bpWitness.tauCpr) -
          (bpWitness.kappa * bpWitness.mCc) *
            ((intraChannelCount twoNodeIdTopology diagKStar : ℕ) : ℝ) * bpWitness.tauDpr) ≤ 0
    rw [hSbw_eq, hcnt_star.1, hcnt_star.2]
    norm_num [bpWitness]
  refine ⟨hdK_ne, by norm_num, hdL_ne, hKC, hKC, by norm_num [bpWitness],
    by norm_num [bpWitness], hbwNum, ?_, ?_⟩
  · rw [witnessKHat_eq, hcnt_hat.1, hcnt_star.1]
  · rw [witnessKHat_eq, hcnt_hat.2, hcnt_star.2]

end CodesignWitnesses

end Papers.arxiv_2102_02403

