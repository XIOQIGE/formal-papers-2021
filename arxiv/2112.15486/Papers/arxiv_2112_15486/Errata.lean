module

public import Papers.arxiv_2112_15486.Convergence
public import Papers.arxiv_2112_15486.Stability
public import Papers.arxiv_2112_15486.TopologyDesign
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# Source Discrepancy Counterexamples for `arXiv:2112.15486v1`

This module formalizes concrete Lean counterexamples on genuine carriers for the mathematical
discrepancies identified in `main.tex` (`arXiv:2112.15486v1`):

1. **Lemma A.1 (`\label{lemma:for-stability}`, line 927)**:
   `exists_not_frobeniusNorm_consensus_le_sum_pred` instantiates the two-client complete graph
   `⊤ : SimpleGraph (Fin 2)` with `witnessMixingMatrix` (`IsMixingMatrix`, `mixingRate = 1 / 2`),
   `K = 1`, `η ≡ 1`, `β = 0`, `σ = 0`, `B = 1`, and linear local objectives `f 0 w = w`,
   `f 1 w = 0`. At round `t = 1`, the client consensus residual has Frobenius norm
   `1 / Real.sqrt 8 > 0`, whereas the printed upper bound
   `K * Real.sqrt N * (σ + B) * ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * λ ^ j` vanishes (`= 0`)
   because the upper summation index `t - 1 = 0` produces an empty sum (the exact unrolling sums
   over `j ∈ Finset.Icc 1 t`).
2. **Theorem 2.2 (`\label{thm:gen-nonconvexity}`, lines 275–279;
   `\label{thm:gen-nonconvexity-restate}`, lines 719–723)**:
   `cumulMomentumWeight_lt_paper_factor` shows at `K = 2`, `β = 1 / 2 ∈ (0, 1)` that the exact
   cumulative momentum weight `cumulMomentumWeight 2 (1 / 2) = 5 / 2` is strictly smaller than the
   printed factor `(K - β) / (1 - β) = 3`, so `repairedConvGamma 1 2 (1 / 2048) (1 / 2)` is
   strictly smaller than `convGamma 1 2 (1 / 2048) (1 / 2)`.
3. **Laplacian Mixing Matrix Diagonal Positivity (`\label{sec:network}`, line 364 vs line 210)**:
   `not_isMixingMatrix_laplacianMixingMatrix_cycleGraph_four_zero` shows on the connected
   2-regular 4-cycle `SimpleGraph.cycleGraph 4` that at $\theta = 0 \in [0, 1)$,
   `laplacianMixingMatrix (SimpleGraph.cycleGraph 4) 0 0 0 = 0`, violating `0 < M i i`.
4. **Lemma A.3 (`\label{lemma:bd-stepsize}`, lines 978–1038)**:
   `exists_not_stepsize_conv_le_paperStabilityConst` exhibits `λ = 49 / 50 ∈ (0, 1)`, `c = 1`,
   `η s = (s : ℝ)⁻¹`, and `t = 80` for which `∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * λ ^ j`
   strictly exceeds both `paperStabilityConst λ / t` and `paperStabilityConstMin λ / t`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2112_15486

/-! ### 1. Counterexample to Lemma A.1 Upper Summation Limit `t - 1` (`t = 1`) -/

/-- On the two-client graph `⊤ : SimpleGraph (Fin 2)` with symmetric mixing matrix
`witnessMixingMatrix` (`mixingRate = 1 / 2`), `K = 1`, `η ≡ 1`, `β = 0`, `σ = 0`, `B = 1`,
and `1`-smooth, `1`-gradient-bounded linear objectives `f 0 w = w`, `f 1 w = 0`, at round `t = 1`
the consensus residual has Frobenius norm `1 / Real.sqrt 8 > 0`, while the printed bound in
Lemma A.1 (`main.tex` line 927) with upper summation index `t - 1` evaluates to `0`. -/
theorem exists_not_frobeniusNorm_consensus_le_sum_pred :
    ∃ (G : SimpleGraph (Fin 2)) (M : Matrix (Fin 2) (Fin 2) ℝ)
      (η : ℕ → ℝ) (fLocal : Fin 2 → ℝ → ℝ) (gradF : Fin 2 → ℝ → ℝ)
      (gradSample : ℝ → ℝ → ℝ) (D : Fin 2 → Fin 1 → ℝ) (wInit : Fin 2 → ℝ) (t : ℕ),
      IsMixingMatrix G M ∧
      (∀ s : ℕ, 0 ≤ η s) ∧
      IsClientSmooth 1 fLocal gradF ∧
      HasBoundedLocalGradVar 0 gradF gradSample D ∧
      HasBoundedLocalGradNorm 1 gradF ∧
      (∀ i : Fin 2, wInit i = 0) ∧
      1 ≤ t ∧
      (1 : ℝ) * Real.sqrt (Fintype.card (Fin 2)) * (0 + 1) *
          (∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * mixingRate M ^ j) <
        frobeniusNorm (fun i ↦
          dfedAvgMRoundInit 1 M η 0 gradSample D wInit (fun _ _ _ ↦ 0) t i -
            meanClientState
              (dfedAvgMRoundInit 1 M η 0 gradSample D wInit (fun _ _ _ ↦ 0) t)) := by
  let fLocal : Fin 2 → ℝ → ℝ := fun i w ↦ if i = 0 then w else 0
  let gradF : Fin 2 → ℝ → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  let gradSample : ℝ → ℝ → ℝ := fun _ d ↦ d
  let D : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else 0
  let w0 : Fin 2 → ℝ := fun _ ↦ 0
  let ξ0 : ℕ → Fin 2 → ℕ → Fin 1 := fun _ _ _ ↦ 0
  refine ⟨⊤, witnessMixingMatrix, fun _ ↦ 1, fLocal, gradF, gradSample, D, w0, 1,
    isMixingMatrix_witness_fin_two, fun _ ↦ zero_le_one, ?_, ?_, ?_, fun _ ↦ rfl, le_rfl, ?_⟩
  · intro i
    refine ⟨zero_le_one, fun x ↦ ?_, fun w v ↦ ?_⟩
    · fin_cases i
      · exact (hasFDerivAt_id (𝕜 := ℝ) x).congr_fderiv (by ext; simp [gradF])
      · exact (hasFDerivAt_const (0 : ℝ) x).congr_fderiv (by ext; simp [gradF])
    · fin_cases i
      · simp [gradF]
      · simp [gradF]
  · refine ⟨le_rfl, fun i w ↦ ?_⟩
    fin_cases i <;>
      simp [gradF, gradSample, D, Finset.univ_unique]
  · refine ⟨zero_le_one, fun i _ ↦ ?_⟩
    fin_cases i <;> simp [gradF]
  · have hsum0 :
        (1 : ℝ) * Real.sqrt (Fintype.card (Fin 2)) * (0 + 1) *
          (∑ j ∈ Finset.Icc 1 (1 - 1), (1 : ℝ) * mixingRate witnessMixingMatrix ^ j) = 0 := by
      simp
    have hround0 :
        dfedAvgMRoundInit 1 witnessMixingMatrix (fun _ ↦ 1) 0 gradSample D w0 ξ0 1 0 = -3 / 4 := by
      rw [dfedAvgMRoundInit_succ]
      simp [dfedAvgMClientState_apply, dfedAvgMLocal_one, dfedAvgMLocalStep_apply,
        dfedAvgMRoundInit_zero, witnessMixingMatrix_apply, gradSample, D, w0, ξ0]
      norm_num
    have hround1 :
        dfedAvgMRoundInit 1 witnessMixingMatrix (fun _ ↦ 1) 0 gradSample D w0 ξ0 1 1 = -1 / 4 := by
      rw [dfedAvgMRoundInit_succ]
      simp [dfedAvgMClientState_apply, dfedAvgMLocal_one, dfedAvgMLocalStep_apply,
        dfedAvgMRoundInit_zero, witnessMixingMatrix_apply, gradSample, D, w0, ξ0]
      norm_num
    have hmean :
        meanClientState
          (dfedAvgMRoundInit 1 witnessMixingMatrix (fun _ ↦ 1) 0 gradSample D w0 ξ0 1) =
          -1 / 2 := by
      rw [meanClientState_apply, Fin.sum_univ_two, hround0, hround1]
      norm_num
    have hfrob_pos :
        0 < frobeniusNorm (fun i ↦
          dfedAvgMRoundInit 1 witnessMixingMatrix (fun _ ↦ 1) 0 gradSample D w0 ξ0 1 i -
          meanClientState
            (dfedAvgMRoundInit 1 witnessMixingMatrix (fun _ ↦ 1) 0 gradSample D w0 ξ0 1)) := by
      rw [frobeniusNorm_apply, Real.sqrt_pos, frobeniusNormSq_apply, Fin.sum_univ_two,
        hround0, hround1, hmean]
      norm_num
    linarith

/-! ### 2. Counterexample to `(K - β) / (1 - β)` Cumulative Momentum Weight in Theorem 2.2 -/

/-- For `K = 2` local updates and momentum `β = 1 / 2 ∈ (0, 1)`, the exact cumulative momentum
weight `cumulMomentumWeight 2 (1 / 2) = 5 / 2` is strictly smaller than the printed expression
`(K - β) / (1 - β) = 3` in Theorem 2.2 (`main.tex` lines 275–279 and 719–723), causing
`repairedConvGamma 1 2 (1 / 2048) (1 / 2)` to be strictly smaller than
`convGamma 1 2 (1 / 2048) (1 / 2)`. -/
theorem cumulMomentumWeight_lt_paper_factor :
    cumulMomentumWeight 2 (1 / 2) < ((2 : ℝ) - 1 / 2) / (1 - 1 / 2) ∧
      repairedConvGamma 1 2 (1 / 2048) (1 / 2) < convGamma 1 2 (1 / 2048) (1 / 2) := by
  have hcum : cumulMomentumWeight 2 (1 / 2) = 5 / 2 := by
    rw [cumulMomentumWeight_apply, Finset.sum_range_succ, Finset.sum_range_one,
      momentumWeight_apply, momentumWeight_apply]
    simp [Finset.sum_range_succ]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hcum]; norm_num
  · rw [repairedConvGamma_apply, convGamma_apply, hcum]
    norm_num

/-! ### 3. Counterexample to Laplacian Mixing Matrix Diagonal Positivity at `θ = 0` -/

/-- On the connected `2`-regular 4-cycle `SimpleGraph.cycleGraph 4` (`maxLapEigenvalue = 4`),
setting $\theta = 0 \in [0, 1)$ in `laplacianMixingMatrix` gives diagonal entry
`laplacianMixingMatrix (SimpleGraph.cycleGraph 4) 0 0 0 = 0`, violating the strict diagonal
positivity condition `0 < M i i` required by `IsMixingMatrix` (`Definition 2.1`, `main.tex`
line 210 vs line 364). -/
theorem not_isMixingMatrix_laplacianMixingMatrix_cycleGraph_four_zero :
    ¬ IsMixingMatrix (SimpleGraph.cycleGraph 4)
      (laplacianMixingMatrix (SimpleGraph.cycleGraph 4) 0) := by
  intro hM
  have hdiag : 0 < laplacianMixingMatrix (SimpleGraph.cycleGraph 4) 0 0 0 :=
    hM.2.1 0 0 (Or.inl rfl)
  have hdeg : (SimpleGraph.cycleGraph 4).degree 0 = 2 :=
    SimpleGraph.cycleGraph_degree_three_le (n := 1)
  have hmax : (SimpleGraph.cycleGraph 4).maxLapEigenvalue = 4 :=
    SimpleGraph.maxLapEigenvalue_cycleGraph_of_even (by norm_num) ⟨2, rfl⟩
  have hL00 : (SimpleGraph.cycleGraph 4).lapMatrix ℝ 0 0 = 2 := by
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix, hdeg]
  rw [laplacianMixingMatrix_apply] at hdiag
  simp [hL00, hmax] at hdiag
  norm_num at hdiag

/-! ### 4. Counterexample to Lemma A.3 (`\label{lemma:bd-stepsize}`, line 982) -/

/-- Re-export of the concrete counterexample in `Generalization.lean` showing that for `c = 1`,
`η s = (s : ℝ)⁻¹`, `λ = 49 / 50 ∈ (0, 1)`, and `t = 80`, the convolution sum
`∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * λ ^ j` exceeds both `paperStabilityConst λ / t` and
`paperStabilityConstMin λ / t`. -/
theorem exists_not_stepsize_conv_le_paperStabilityConst :
    ∃ (lam : ℝ) (η : ℕ → ℝ) (t : ℕ),
      lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      2 ≤ t ∧
      (∀ s : ℕ, 1 ≤ s → 0 ≤ η s ∧ η s ≤ 1 / (s : ℝ)) ∧
      paperStabilityConst lam / (t : ℝ) < ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * lam ^ j ∧
      paperStabilityConstMin lam / (t : ℝ) < ∑ j ∈ Finset.Icc 1 (t - 1), η (t - j) * lam ^ j :=
  exists_not_sum_stepsize_mul_pow_le_paperStabilityConst

end Papers.arxiv_2112_15486

end
