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

public import Papers.arxiv_2102_02403.ErrataADMMAndTopology
public import Papers.arxiv_2102_02403.NonVacuityWitnesses
public import Papers.arxiv_2102_02403.SpectralPartitioning

import Mathlib.Tactic

/-!
# Certified Algorithm and Topology Redesign Non-Vacuity Witnesses (`arXiv:2102.02403v1`)

This module constructs concrete non-degenerate witnesses inhabiting the direct `c_{min}`
minimization, hierarchical algorithm, and topology redesign theorems of `arXiv:2102.02403v1`:

1. `witness_isDirectCMinStep`: joint intended-domain witness inhabiting `IsDirectCMinStep` at
   `c_{min} = 701 / 1200`.
2. `witness_validInnerAdmmStep_armijo`: certified non-stationary Armijo step in `ValidInnerAdmmStep`
   starting from `(witnessKHat, 100 / 99, 701 / 1200)`.
3. `witness_validOuterLoopRun`: certified `1`-step execution (`ValidOuterLoopStep` and
   `ValidOuterLoopRun`) preserving `InStabilitySet` and `S_{BW} ≤ 40`.
4. `witness_topology_redesign_prop2_and_o3`: `3`-CN topology redesign witness (`unitNegThreePlant`,
   `unitNegThreeWeights`, `witnessK5c`, `prop2WitnessSamples`) jointly inhabiting
   `exists_repaired_prop2_of_le` (`8 ≤ 20`) and `exists_optimal_twoCnSplit`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Direct `c_{min}`, Certified Inner-ADMM Armijo Step, and Outer-Loop Run Witnesses -/

section AlgorithmWitnesses

/-- Joint intended-domain witness inhabiting `IsDirectCMinStep` at `c_{min} = 701 / 1200`. -/
theorem witness_isDirectCMinStep :
    IsDirectCMinStep (N := 2) diagNegFivePlant twoNodeIdTopology bpWitness witnessKHat
      (100 / 99) (1 / 2) (701 / 1200) := by
  have hcnt := witnessKHat_cnt
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩
  · constructor <;>
      norm_num [bpWitness_tauDpr, bpWitness_tauCpr]
  · constructor <;>
      norm_num [bpWitness_tauDpr, bpWitness_tauCpr]
  · intro c hc
    rcases hc with ⟨hc_lo, hc_hi⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [bandwidthCostDelays_def, bandwidthCostDelays_def, hcnt.1, hcnt.2]
    have hx : 0 < c * (100 / 99 : ℝ) - 1 / 4 := by
      have h' : bpWitness.tauDpr / (100 / 99) < c := hc_lo
      norm_num [bpWitness_tauDpr] at h'
      linarith
    have hy : 0 < 100 / 99 - c * (100 / 99 : ℝ) - 1 / 4 := by
      have h' : c < 1 - bpWitness.tauCpr / (100 / 99) := hc_hi
      norm_num [bpWitness_tauCpr] at h'
      linarith
    set x := c * (100 / 99 : ℝ) - 1 / 4
    set y := 100 / 99 - c * (100 / 99 : ℝ) - 1 / 4
    have hxy : x + y = 101 / 198 := by dsimp [x, y]; ring
    have hid :
        (2 * (bpWitness.kappa * bpWitness.mCp) * (4 : ℝ) / x +
            bpWitness.kappa * bpWitness.mCc * (2 : ℝ) / y) -
          (2 * (bpWitness.kappa * bpWitness.mCp) * (4 : ℝ) /
              (701 / 1200 * (100 / 99) - bpWitness.tauDpr) +
            bpWitness.kappa * bpWitness.mCc * (2 : ℝ) /
              (100 / 99 - 701 / 1200 * (100 / 99) - bpWitness.tauCpr)) =
          2 * (x - 2 * y) ^ 2 / (x * y * (x + y)) := by
      norm_num [bpWitness_kappa, bpWitness_mCp, bpWitness_mCc, bpWitness_tauDpr,
        bpWitness_tauCpr]
      have hx0 : x ≠ 0 := hx.ne'
      have hy0 : y ≠ 0 := hy.ne'
      have hxy0 : x + y ≠ 0 := by linarith
      rw [show (3564 / 101 : ℝ) = 18 / (x + y) by rw [hxy]; norm_num]
      field_simp [hx0, hy0, hxy0]
      ring
    have hnn : 0 ≤ 2 * (x - 2 * y) ^ 2 / (x * y * (x + y)) := by positivity
    change _ ≤ 2 * (bpWitness.kappa * bpWitness.mCp) * (4 : ℝ) / x +
      bpWitness.kappa * bpWitness.mCc * (2 : ℝ) / y
    linarith
  · have hA : ∀ i j a b : Fin 2,
        closedLoopMat (N := 2) diagNegFivePlant twoNodeIdTopology witnessKHat
          (100 / 99) (701 / 1200) (i, a) (j, b) =
          if i = 0 ∧ j = 0 then (if a = b then -(99 / 100 : ℝ) else 0)
          else if i = 0 ∧ j = 1 then (if a = b then (99 / 100 : ℝ) else 0)
          else if i = 1 ∧ j = 0 then (if a = b then -(34349 / 120000 : ℝ) else -(49 / 100 : ℝ))
          else if i = 1 ∧ j = 1 then (if a = b then -(624451 / 120000 : ℝ) else 0)
          else 0 := fun i j a b ↦ by
      rw [witnessKHat_def,
        closedLoopMat_diagNegFive_constGain (49 / 100) (by norm_num) (701 / 1200) i j a b]
      fin_cases i <;> fin_cases j <;> (by_cases hab : a = b <;> simp [hab]) <;> norm_num
    refine isHurwitzStable_of_negSymm_sdd ?_ ?_
    · intro ⟨i, a⟩
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.transpose_apply, hA]
      fin_cases i <;> fin_cases a <;> norm_num
    · rw [Matrix.isStrictlyRowDiagDominant_iff]
      intro ⟨i, a⟩
      rw [Matrix.offDiagRowSum_def, Finset.sum_erase_eq_sub (Finset.mem_univ _)]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.neg_apply, Matrix.add_apply,
        Matrix.transpose_apply, hA, Real.norm_eq_abs]
      fin_cases i <;> fin_cases a <;> norm_num

/-- Non-stationary Armijo descent step witness inhabiting the second branch of
`ValidInnerAdmmStep` at `(witnessKHat, 100 / 99, 701 / 1200)`. -/
theorem witness_validInnerAdmmStep_armijo (W : Matrix (Fin 2) (Fin 2) ℝ) :
    let g0 := admmGradPhi1 (N := 2) diagNegFiveWeights twoNodeIdTopology witnessKHat
      (100 / 99) (701 / 1200) 1 0
    let U : Matrix (Fin 2) (Fin 2) ℝ := if g0 = 0 then 1 else 0
    let sIn0 : InnerAdmmState 2 2 := ⟨witnessKHat, U, 0⟩
    ∃ (Kbar KNext : Matrix (Fin 2) (Fin 2) ℝ) (step : ℝ),
      0 < step ∧
      KNext = sIn0.K + step • (Kbar - sIn0.K) ∧
      repairedKMinSystem (lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology sIn0.K
          (100 / 99) (701 / 1200)) diagNegFiveWeights.R
          (ndMat 2 2 (701 / 1200)) (noMat 2 2) twoNodeIdTopology 1 *ᵥ Kbar.vec =
        kMinRhsMu diagNegFivePlant.B (lyapunovP (N := 2) diagNegFiveWeights twoNodeIdTopology
          sIn0.K (100 / 99) (701 / 1200)) (lyapunovL (N := 2) diagNegFivePlant twoNodeIdTopology
          sIn0.K (100 / 99) (701 / 1200)) (ndMat 2 2 (701 / 1200)) (noMat 2 2)
          twoNodeIdTopology 1 (admmU 1 sIn0.F sIn0.Theta) ∧
      InStabilitySetOpen (N := 2) diagNegFivePlant twoNodeIdTopology
        (KNext, 100 / 99, 701 / 1200) ∧
      kMinObj (N := 2) diagNegFiveWeights twoNodeIdTopology (100 / 99) (701 / 1200) 1
          (admmU 1 sIn0.F sIn0.Theta) KNext <
        kMinObj (N := 2) diagNegFiveWeights twoNodeIdTopology (100 / 99) (701 / 1200) 1
          (admmU 1 sIn0.F sIn0.Theta) sIn0.K ∧
      ValidInnerAdmmStep (N := 2) diagNegFiveWeights twoNodeIdTopology (100 / 99) (701 / 1200)
        1 1 W sIn0 (stepInnerADMM 1 1 W KNext sIn0) := by
  intro g0 U sIn0
  have hcmin := witness_isDirectCMinStep
  have hopen : InStabilitySetOpen (N := 2) diagNegFivePlant twoNodeIdTopology
      (witnessKHat, 100 / 99, 701 / 1200) := ⟨hcmin.1, hcmin.2.2.2.2⟩
  have hU_eq : admmU (1 : ℝ) sIn0.F sIn0.Theta = U := by
    simp [sIn0, admmU_def]
  have hgrad_ne : admmGradPhi1 (N := 2) diagNegFiveWeights twoNodeIdTopology witnessKHat
      (100 / 99) (701 / 1200) 1 U ≠ 0 := by
    have hshift : admmGradPhi1 (N := 2) diagNegFiveWeights twoNodeIdTopology witnessKHat
        (100 / 99) (701 / 1200) 1 U = g0 - U := by
      dsimp only [g0]
      rw [admmGradPhi1_def, admmGradPhi1_def, one_smul, one_smul, sub_zero]
      abel
    rw [hshift]
    dsimp only [U]
    split_ifs with hg
    · simp [hg]
    · simpa using hg
  obtain ⟨Kbar, hsolve, _⟩ := existsUnique_repairedKMin_sol (N := 2) diagNegFiveWeights
    twoNodeIdTopology hopen.2 one_pos U
  obtain ⟨s0, hs0, harm⟩ := kMinDescent_armijo_exists (by decide) diagNegFiveWeights
    twoNodeIdTopology hopen one_pos U Kbar hsolve hgrad_ne
  obtain ⟨hnext_open, hdec⟩ := harm (s0 / 2) ⟨half_pos hs0, half_lt_self hs0⟩
  let KNext := witnessKHat + (s0 / 2) • (Kbar - witnessKHat)
  refine ⟨Kbar, KNext, s0 / 2, half_pos hs0, rfl, ?_, hnext_open, ?_, ?_⟩
  · simpa only [sIn0, hU_eq] using hsolve
  · simpa only [sIn0, hU_eq] using hdec
  · exact Or.inr ⟨Kbar, KNext, s0 / 2, half_pos hs0, rfl,
      by simpa only [sIn0, hU_eq] using hsolve, hnext_open,
      by simpa only [sIn0, hU_eq] using hdec, rfl⟩

private lemma twoNode_link_counts_le (K : Matrix (Fin 2) (Fin 2) ℝ) :
    interLinkCount K ≤ 4 ∧ intraChannelCount twoNodeIdTopology K ≤ 2 := by
  classical
  have hncp : interLinkCount K ≤ 4 := by
    rw [interLinkCount_def]
    have hrow : nonzeroRowCount K ≤ 2 := by
      rw [nonzeroRowCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    have hcol : nonzeroColCount K ≤ 2 := by
      rw [nonzeroColCount_def]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 2)
    omega
  have hncc : intraChannelCount twoNodeIdTopology K ≤ 2 := by
    rw [intraChannelCount_def, Fin.sum_univ_two, twoNodeIdTopology_nVec]
    have h0 := outgoingIntraLinks_le_ncn_sub_one twoNodeIdTopology K 0
    have h1 := outgoingIntraLinks_le_ncn_sub_one twoNodeIdTopology K 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Nat.reduceSub] at h0 h1 ⊢
    omega
  exact ⟨hncp, hncc⟩

/-- Certified non-stationary `1`-step outer-loop execution (`ValidOuterLoopStep` and
`ValidOuterLoopRun`) preserving `InStabilitySet` and `S_{BW} ≤ 40`. -/
theorem witness_validOuterLoopRun :
    let s0 := stepOuterLoop 1 diagKStar 1 (1 / 2)
    ∃ s1 : OuterLoopState 2 2,
      ValidOuterLoopStep (N := 2) diagNegFiveWeights twoNodeIdTopology bpWitness 1 s0 s1 ∧
      ValidOuterLoopRun 2 diagNegFiveWeights twoNodeIdTopology bpWitness 1 1 s0 s1 ∧
      InStabilitySet (N := 2) diagNegFivePlant twoNodeIdTopology (s1.K, s1.tauO, s1.c) ∧
      bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr (bpWitness.kappa * bpWitness.mCp)
        (bpWitness.kappa * bpWitness.mCc) (interLinkCount s1.K)
        (intraChannelCount twoNodeIdTopology s1.K) (s1.c * s1.tauO) s1.tauO ≤ 40 := by
  intro s0
  have hs0_K : s0.K = diagKStar := rfl
  have hs0_tau : s0.tauO = 1 := rfl
  have hs0_c : s0.c = 1 / 2 := rfl
  have htau_eq : (1 : ℝ) / (1 / s0.tauO + -(1 / 100 : ℝ)) = 100 / 99 := by
    rw [hs0_tau]
    norm_num
  let g0 := admmGradPhi1 (N := 2) diagNegFiveWeights twoNodeIdTopology witnessKHat
    (100 / 99) (701 / 1200) 1 0
  let U : Matrix (Fin 2) (Fin 2) ℝ := if g0 = 0 then 1 else 0
  let sIn0 : InnerAdmmState 2 2 := ⟨witnessKHat, U, 0⟩
  obtain ⟨_Kbar, KNext, _step, _hstep_pos, _hKnext, _hsolve, _hopen, _hdec, hinner⟩ :=
    witness_validInnerAdmmStep_armijo s0.W
  let sInEnd := stepInnerADMM 1 1 s0.W KNext sIn0
  let s1 := stepOuterLoop 1 sInEnd.K (100 / 99) (701 / 1200)
  have ho21 := witness_isCodesignKOmega_and_isO21.2.2.2.2
  have hcmin := witness_isDirectCMinStep
  have hcnt_hat := witnessKHat_cnt
  have hle := twoNode_link_counts_le sInEnd.K
  have hncp_le : interLinkCount sInEnd.K ≤ interLinkCount witnessKHat := by
    rw [hcnt_hat.1]
    exact hle.1
  have hncc_le :
      intraChannelCount twoNodeIdTopology sInEnd.K ≤
        intraChannelCount twoNodeIdTopology witnessKHat := by
    rw [hcnt_hat.2]
    exact hle.2
  have ho21' : IsO21Feasible (N := 2) diagNegFiveWeights twoNodeIdTopology bpWitness
      s0.K s0.tauO s0.c witnessDK1 (-(1 / 100)) ((1 / 5 : ℝ) • 1) (1 / 20) (1 / 100) (1 / 5) := by
    rw [hs0_K, hs0_tau, hs0_c]
    exact ho21
  have hcmin' : IsDirectCMinStep (N := 2) diagNegFivePlant twoNodeIdTopology bpWitness
      (s0.K + witnessDK1) (1 / (1 / s0.tauO + -(1 / 100))) s0.c (701 / 1200) := by
    rw [hs0_K, hs0_c, witnessKHat_eq, htau_eq]
    exact hcmin
  have hinner' : ValidInnerAdmmStep (N := 2) diagNegFiveWeights twoNodeIdTopology
      (1 / (1 / s0.tauO + -(1 / 100 : ℝ))) (701 / 1200) 1 1 s0.W sIn0 sInEnd := by
    rw [htau_eq]
    exact hinner
  have hncp_le' : interLinkCount sInEnd.K ≤ interLinkCount witnessKHat := hncp_le
  have hncc_le' :
      intraChannelCount twoNodeIdTopology sInEnd.K ≤
        intraChannelCount twoNodeIdTopology witnessKHat := hncc_le
  have hstep : ValidOuterLoopStep (N := 2) diagNegFiveWeights twoNodeIdTopology bpWitness 1 s0 s1 :=
    ⟨witnessDK1, -(1 / 100), (1 / 5 : ℝ) • 1, 1 / 20, 1 / 100, 1 / 5, witnessKHat, 701 / 1200,
      1, 1, sIn0, sInEnd, ho21', Or.inr ⟨by rw [hs0_K, witnessKHat_eq], hcmin'⟩,
      zero_le_one, one_pos, rfl,
      ValidInnerAdmmTrace.tail (ValidInnerAdmmTrace.refl sIn0) hinner',
      hncp_le', hncc_le', by rw [htau_eq]⟩
  have hrun : ValidOuterLoopRun 2 diagNegFiveWeights twoNodeIdTopology bpWitness 1 1 s0 s1 :=
    ValidOuterLoopRun.succ (ValidOuterLoopRun.zero s0) hstep
  have hs0_stab :
      InStabilitySet (N := 2) diagNegFivePlant twoNodeIdTopology (s0.K, s0.tauO, s0.c) := by
    rw [hs0_K, hs0_tau, hs0_c]
    exact diagKStar_inStabilitySet
  have hs0_bw : bandwidthCostDelays bpWitness.tauDpr bpWitness.tauCpr
      (bpWitness.kappa * bpWitness.mCp) (bpWitness.kappa * bpWitness.mCc)
      (interLinkCount s0.K) (intraChannelCount twoNodeIdTopology s0.K)
      (s0.c * s0.tauO) s0.tauO ≤ 40 := by
    rw [hs0_K, hs0_tau, hs0_c, mul_one]
    exact diagKStar_isO1Feasible_and_bandwidths.1.2.2.2
  have hpres := validOuterLoopRun_preserves (by decide) diagNegFiveWeights twoNodeIdTopology
    bpWitness 1 40 hs0_stab hs0_bw hrun
  exact ⟨s1, hstep, hrun, hpres.1, hpres.2⟩

end AlgorithmWitnesses

/-! ### 2. Three-CN Topology Redesign and `O3` Optimization Witnesses -/

section TopologyRedesignWitnesses

/-- Hurwitz-stable `3 × 3` plant `A = -I_3, B = B_w = I_3`. -/
def unitNegThreePlant : CpsPlant 3 3 3 :=
  { A := -(1 : Matrix (Fin 3) (Fin 3) ℝ)
    B := 1
    Bw := 1
    stabilizable := (neg_one_isHurwitzStable 3).isContinuousStabilizable _ }

/-- Identity LQR weights `Q = I_3, R = I_3` on `unitNegThreePlant`. -/
def unitNegThreeWeights : LqrWeights unitNegThreePlant :=
  { Q := 1
    R := 1
    Q_posSemidef := Matrix.PosSemidef.one
    R_posDef := Matrix.PosDef.one
    detectable := (neg_one_isHurwitzStable 3).isContinuousDetectable _ }

/-- Sparse `3 × 3` gain matrix with a single off-diagonal entry at `(0, 1)`. -/
def witnessK5c : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0

/-- Strictly increasing CN rent sample vector `[1, 2, 3]`. -/
def prop2WitnessSamples : Fin (CyberTopology.maxNcn 3 3) → ℝ :=
  fun i ↦ ((i.val + 1 : ℕ) : ℝ)

private lemma prop2WitnessSamples_sort (k : Fin (CyberTopology.maxNcn 3 3)) :
    TauCeti.orderStatistic k prop2WitnessSamples = ((k.val + 1 : ℕ) : ℝ) := by
  have hmono : Monotone prop2WitnessSamples := fun i j hij ↦
    Nat.cast_le.mpr (Nat.add_le_add_right (Fin.val_le_of_le hij) 1)
  have hsort : prop2WitnessSamples ∘ Tuple.sort prop2WitnessSamples = prop2WitnessSamples :=
    Tuple.unique_monotone (Tuple.monotone_sort prop2WitnessSamples)
      (show Monotone (prop2WitnessSamples ∘ Equiv.refl _) from hmono)
  rw [TauCeti.orderStatistic_def]
  exact congrFun hsort k

private lemma witnessK5c_offDiag :
    totalOffDiagBlocks twoCnSplit21Topology3 witnessK5c = 0 ∧
      totalOffDiagBlocks diagTopology3 witnessK5c = 1 ∧
      intraChannelCount diagTopology3 witnessK5c = 1 := by
  have hout2 : ∀ q : Fin 2, outgoingIntraLinks twoCnSplit21Topology3 witnessK5c q = 0 := fun q ↦ by
    classical
    rw [outgoingIntraLinks_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro p hp
    rw [@Finset.mem_filter] at hp
    rcases hp.2 with ⟨hpq, i, j, hi, hj, hK⟩
    have hij : i = 0 ∧ j = 1 := by fin_cases i <;> fin_cases j <;> simp [witnessK5c] at hK ⊢
    rcases hij with ⟨rfl, rfl⟩
    rw [twoCnSplit21_inputMem] at hi
    rw [twoCnSplit21_stateMem] at hj
    simp only [Fin.reduceEq, ↓reduceIte] at hi hj
    exact hpq (hi.trans hj.symm)
  have hblk3 : ∀ p q : Fin 3, blockNonzero diagTopology3 witnessK5c p q ↔ p = 0 ∧ q = 1 := by
    intro p q
    rw [blockNonzero_def]
    simp only [diagTopology3_inputMem, diagTopology3_stateMem]
    constructor
    · rintro ⟨i, j, hi, hj, hK⟩
      fin_cases i <;> fin_cases j <;> simp [witnessK5c] at hK
      simp_all
    · rintro ⟨rfl, rfl⟩
      exact ⟨0, 1, rfl, rfl, by simp [witnessK5c]⟩
  have hout3 : ∀ q : Fin 3, outgoingIntraLinks diagTopology3 witnessK5c q =
      if q = 1 then 1 else 0 := fun q ↦ by
    classical
    rw [outgoingIntraLinks_def]
    have heq : (@Finset.filter (Fin 3) (fun p : Fin 3 ↦ p ≠ q ∧
        blockNonzero diagTopology3 witnessK5c p q) (Classical.decPred _) Finset.univ) =
        if q = 1 then {0} else ∅ := by
      ext p
      rw [@Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, hblk3]
      by_cases hq : q = 1
      · subst hq; simp only [↓reduceIte, Finset.mem_singleton]; fin_cases p <;> decide
      · simp [hq]
    rw [heq]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · simp [totalOffDiagBlocks_def, hout2]
  · rw [totalOffDiagBlocks_def, Fin.sum_univ_three, hout3 0, hout3 1, hout3 2]; decide
  · rw [intraChannelCount_def, Fin.sum_univ_three, hout3 0, hout3 1, hout3 2, diagTopology3_nVec]
    decide

/-- Joint non-vacuity witness inhabiting `exists_repaired_prop2_of_le` (`8 ≤ 20`) and
`exists_optimal_twoCnSplit` on `3`-CN topologies. -/
theorem witness_topology_redesign_prop2_and_o3 :
    (cnComputeCost twoCnSplit21Topology3 : ℝ) - (cnComputeCost diagTopology3 : ℝ) ≤
      cnTopologyRentCost diagTopology3 prop2WitnessSamples -
        cnTopologyRentCost twoCnSplit21Topology3 prop2WitnessSamples ∧
    (∃ (NStar : ℕ) (_h2 : 2 ≤ NStar) (_hlt : NStar < CyberTopology.maxNcn 3 3)
        (TStar : CyberTopology 3 3 NStar),
      intraTransDelay TStar bpWitness witnessK5c 1 <
        intraTransDelay diagTopology3 bpWitness witnessK5c 1 ∧
      cnTotalCost TStar prop2WitnessSamples ≤ cnTotalCost diagTopology3 prop2WitnessSamples) ∧
    (∃ TStar : CyberTopology 3 3 2,
      isOptimalO3 (N := 2) unitNegThreeWeights bpWitness witnessK5c 1 1 diagTopology3
        prop2WitnessSamples (fun T ↦ T.inputPerm = Equiv.refl _ ∧ T.statePerm = Equiv.refl _)
        TStar) := by
  have hcomp2 : cnComputeCost twoCnSplit21Topology3 = 20 := by
    rw [cnComputeCost_def, Fin.sum_univ_two, twoCnSplit21Topology3_nVec,
      twoCnSplit21Topology3_mVec]
    decide
  have hcomp3 : cnComputeCost diagTopology3 = 12 := by
    rw [cnComputeCost_def, Fin.sum_univ_three, diagTopology3_nVec, diagTopology3_mVec]
    decide
  have hrent2 : cnTopologyRentCost twoCnSplit21Topology3 prop2WitnessSamples = 40 := by
    rw [cnTopologyRentCost_def, cnRentCost_def, cnComputeCostMax_def]
    change (((3 + 3 - 2) ^ 2 + 4 : ℕ) : ℝ) *
      TauCeti.orderStatistic ⟨1, by rw [CyberTopology.maxNcn_def]; decide⟩
        prop2WitnessSamples = 40
    rw [prop2WitnessSamples_sort]
    norm_num
  have hrent3 : cnTopologyRentCost diagTopology3 prop2WitnessSamples = 60 := by
    rw [cnTopologyRentCost_def, cnRentCost_def, cnComputeCostMax_def]
    change (((3 + 3 - 2) ^ 2 + 4 : ℕ) : ℝ) *
      TauCeti.orderStatistic ⟨2, by rw [CyberTopology.maxNcn_def]; decide⟩
        prop2WitnessSamples = 60
    rw [prop2WitnessSamples_sort]
    norm_num
  have hcost : (cnComputeCost twoCnSplit21Topology3 : ℝ) - (cnComputeCost diagTopology3 : ℝ) ≤
      cnTopologyRentCost diagTopology3 prop2WitnessSamples -
        cnTopologyRentCost twoCnSplit21Topology3 prop2WitnessSamples := by
    rw [hcomp2, hcomp3, hrent2, hrent3]
    norm_num
  have hoff := witnessK5c_offDiag
  have hdens : offDiagDensityLe twoCnSplit21Topology3 diagTopology3 witnessK5c := by
    rw [offDiagDensityLe_iff_mul, hoff.1, hoff.2.1]
    norm_num
  have hncc3_pos : 0 < intraChannelCount diagTopology3 witnessK5c := hoff.2.2 ▸ one_pos
  have hprop2 := exists_repaired_prop2_of_le (n := 3) (m := 3) le_rfl le_rfl diagTopology3
    twoCnSplit21Topology3 bpWitness witnessK5c one_pos hncc3_pos
    hdens prop2WitnessSamples hcost
  let s21 : TwoCnSplit 3 3 := ⟨2, 2, by decide, by decide, by decide, by decide⟩
  have hs21_eq : twoCnSplitTopology s21 (Equiv.refl _) (Equiv.refl _) = twoCnSplit21Topology3 := by
    ext1
    · rfl
    · rfl
    · funext k; fin_cases k <;> rfl
    · funext k; fin_cases k <;> rfl
  have hfeas_o3 :
      ∃ s : TwoCnSplit 3 3, o3Feasible (twoCnSplitTopology s (Equiv.refl _) (Equiv.refl _))
        diagTopology3 prop2WitnessSamples := by
    refine ⟨s21, ?_⟩
    rw [hs21_eq, o3Feasible_def, cnTotalCost_def, cnTotalCost_def, hrent2, hrent3, hcomp2, hcomp3]
    norm_num
  exact ⟨hcost, hprop2, exists_optimal_twoCnSplit (N := 2) unitNegThreeWeights
    (Equiv.refl _) (Equiv.refl _) bpWitness witnessK5c 1 1 diagTopology3 prop2WitnessSamples
    hfeas_o3⟩

end TopologyRedesignWitnesses

end Papers.arxiv_2102_02403
