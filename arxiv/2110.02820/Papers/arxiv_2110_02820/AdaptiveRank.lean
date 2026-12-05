module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Frangella, Joel A. Tropp, Madeleine
   Udell, "Randomized Nyström Preconditioning", arXiv:2110.02820,
   https://arxiv.org/abs/2110.02820, DOI: https://doi.org/10.1137/21m1466244. Original paper
   copyright (c) 2021 Zachary Frangella, Joel A. Tropp, Madeleine Udell, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSubspaceCorrection.PreconditionedCG
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2110_02820.ConditionBounds
public import Papers.arxiv_2110_02820.Defs
public import Papers.arxiv_2110_02820.Preconditioner
public import Papers.arxiv_2110_02820.RandomizedNystrom

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Main Randomized Nyström Preconditioning Theorem and Adaptive Rank Selection

This module proves the main expected condition-number theorem for randomized Nyström
preconditioning (`` / ``), its Markov probability corollary,
and the adaptive rank-doubling guarantees (`` and its `τ = 44, δ = 1 / 4`
corollary).

## Main declarations

- **Main expected condition-number theorem (``, ``)**:
  `Papers.arxiv_2110_02820.integrable_l2CondNumber_symmPrecond_nystromPrecond`,
  `Papers.arxiv_2110_02820.nysPCGEffDimThm`,
  `Papers.arxiv_2110_02820.nysPCGEffDimThm_prob_le_56`.
- **Adaptive rank selection — Strategy 1 (`` and Corollary)**:
  `Papers.arxiv_2110_02820.adaptiveDoublingSketchSize`,
  `Papers.arxiv_2110_02820.adaptiveDoublingSketchSize_def`,
  `Papers.arxiv_2110_02820.adaptiveDoublingTerminationEvent`,
  `Papers.arxiv_2110_02820.adaptiveDoublingTerminationEvent_def`,
  `Papers.arxiv_2110_02820.adaptiveDoublingTerminationSteps`,
  `Papers.arxiv_2110_02820.adaptiveDoublingTerminationSteps_def`,
  `Papers.arxiv_2110_02820.adaptiveDoublingFinalRank`,
  `Papers.arxiv_2110_02820.adaptiveDoublingFinalRank_def`,
  `Papers.arxiv_2110_02820.adaNysRankThm_stage_error_expectation`,
  `Papers.arxiv_2110_02820.adaNysRankThm_stage_event_prob`,
  `Papers.arxiv_2110_02820.adaNysRankThm`,
  `Papers.arxiv_2110_02820.adaNysRankThm_corollary_44`.
- **Non-vacuity witness**:
  `Papers.arxiv_2110_02820.exists_mainThm_nontrivial_witness`.

## Source correspondence

Adapted from `arXiv:2110.02820`:
- ``, `` (`introduction.tex:91-104`),
  `` (`NystromPCG.tex:154-161`, `NystromPCG.tex:276-309`):
  `nysPCGEffDimThm`, `nysPCGEffDimThm_prob_le_56`.
- `` and Corollary (`NystromPCG.tex:349-369`, `Appendix.tex:201-233`,
  `arxiv_supplement.tex:294-334`): `adaNysRankThm`, `adaNysRankThm_corollary_44`. See
  `Papers/arxiv_2110_02820/README.md` (`## Formalization Notes`) for the `M`-norm vs.
  `A_μ`-energy-norm discrepancy in `ConvergenceCorollary` (the PCG convergence parts of
  `AdaNysRankThm` and its corollary are stated in the exact `A_μ`-energy norm proved in
  `ConditionBounds.lean`). In `AdaNysRankThm` (`NystromPCG.tex:349-359`), the statement assumes
  `τ ≥ 1`, `δ ∈ (0, 1]`, `μ > 0`, and initial sketch size `l₀ ≥ 1`; when `l₀ > l̃`,
  `⌈log₂(l̃ / l₀)⌉₊ = 0` and the initial stage has rank `l₀`, so the final sketch size bound is
  `max l₀ (4 ⌈2 d_eff(δ τ μ / 11)⌉₊ + 2)` (matching `≤ 2 l̃` whenever `l₀ ≤ l̃`, which is also
  provided as a hypothesis-explicit conjunct).
-/

public section

noncomputable section

namespace Papers.arxiv_2110_02820

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped InnerProductSpace Matrix MatrixOrder

/-! ### 1. Main Theorem: Expected Condition Number of Randomized Nyström Preconditioning -/

section MainTheorem

open scoped Matrix.Norms.L2Operator in
/-- Integrability of `Ω ↦ κ₂(P(Ω)⁻¹/² A_μ P(Ω)⁻¹/²)` under `stdGaussianMatrix n l` for any
positive semidefinite `A` and `μ > 0`. -/
theorem integrable_l2CondNumber_symmPrecond_nystromPrecond {n l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {μ : ℝ} (hμ : 0 < μ) :
    Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
        (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber)
      (TauCeti.Probability.stdGaussianMatrix n l) := by
  let ν := stdGaussianMatrix n l
  have hmeas : Measurable fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber :=
    (measurable_l2CondNumber_symmPrecond (regMatrix A μ)).comp
      ((measurable_nystromPrecond l μ).comp (measurable_nystromApprox A))
  have hdom : Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      (eigValOrZero A l + μ + ‖A - nystromApprox A Ω‖) / μ) ν :=
    ((integrable_const (eigValOrZero A l + μ)).add
      (integrable_opNorm_sub_nystromApprox hA)).div_const μ
  refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun Ω ↦ ?_)
  have hAhat : (nystromApprox A Ω).PosSemidef := posSemidef_nystromApprox hA Ω
  have hLe : nystromApprox A Ω ≤ A := nystromApprox_le hA Ω
  have hRank : (nystromApprox A Ω).rank ≤ l := rank_nystromApprox_le A Ω
  have hκ_nn : 0 ≤ (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ)
      (regMatrix A μ)).l2CondNumber := by
    rw [Matrix.l2CondNumber_def]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rw [Real.norm_of_nonneg hκ_nn]
  have h1 := nystromPrecond_cond_le_div_mu hA hAhat hLe hRank hμ
  have hσ_le : eigValOrZero (nystromApprox A Ω) l ≤ eigValOrZero A l :=
    eigValOrZero_le_of_le hLe l
  exact h1.trans (div_le_div_of_nonneg_right (by linarith) hμ.le)

/-- **Randomized Nyström Preconditioner (``, ``)**:
for any positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`, `μ > 0`, and sketch size
`l = 2 ⌈(3 / 2) d_eff(μ)⌉ + 1`, the expected condition number of the symmetrically preconditioned
system `P⁻¹/² (A + μ I) P⁻¹/²` satisfies `𝔼[κ₂(P⁻¹/² A_μ P⁻¹/²)] < 28`. -/
theorem nysPCGEffDimThm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    let l := 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A μ) + 1
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ,
        (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber
        ∂(TauCeti.Probability.stdGaussianMatrix n l) < 28 := by
  open scoped Matrix.Norms.L2Operator in
  intro l
  let ν := stdGaussianMatrix n l
  have hl_ge_1 : 1 ≤ l := by omega
  have hl_ge_2d : 2 * effDim A μ ≤ (l : ℝ) := by
    have hceil : (3 / 2 : ℝ) * effDim A μ ≤ (Nat.ceil ((3 / 2 : ℝ) * effDim A μ) : ℝ) :=
      Nat.le_ceil _
    have hd_nn : 0 ≤ effDim A μ := effDim_nonneg hA hμ
    have hl_cast : (l : ℝ) = 2 * (Nat.ceil ((3 / 2 : ℝ) * effDim A μ) : ℝ) + 1 := by
      dsimp [l]; push_cast; ring
    linarith
  have hsig_le : eigValOrZero A l ≤ μ := by
    rw [eigValOrZero_eq_nthEig hA.isHermitian hl_ge_1]
    have hle : (1 + (1 : ℝ)⁻¹) * effDim A μ ≤ (l : ℝ) := by norm_num; linarith
    simpa only [one_mul] using
      nthEig_le_of_effDim_le hA hμ (γ := 1) zero_lt_one hl_ge_1 hle
  have hpt : ∀ Ω : Matrix (Fin n) (Fin l) ℝ,
      (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber ≤
        2 + ‖A - nystromApprox A Ω‖ / μ := fun Ω ↦ by
    have hAhat : (nystromApprox A Ω).PosSemidef := posSemidef_nystromApprox hA Ω
    have hLe : nystromApprox A Ω ≤ A := nystromApprox_le hA Ω
    have hRank : (nystromApprox A Ω).rank ≤ l := rank_nystromApprox_le A Ω
    have h1 := nystromPrecond_cond_le_div_mu hA hAhat hLe hRank hμ
    have hσ_le : eigValOrZero (nystromApprox A Ω) l ≤ μ :=
      (eigValOrZero_le_of_le hLe l).trans hsig_le
    calc (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber
        ≤ (eigValOrZero (nystromApprox A Ω) l + μ + ‖A - nystromApprox A Ω‖) / μ := h1
      _ ≤ (μ + μ + ‖A - nystromApprox A Ω‖) / μ :=
          div_le_div_of_nonneg_right (by linarith) hμ.le
      _ = 2 + ‖A - nystromApprox A Ω‖ / μ := by field_simp [hμ.ne']; ring
  have hint_lhs := integrable_l2CondNumber_symmPrecond_nystromPrecond (l := l) hA hμ
  have hint_err := integrable_opNorm_sub_nystromApprox (l := l) hA
  have hint_rhs : Integrable (fun Ω : Matrix (Fin n) (Fin l) ℝ ↦
      2 + ‖A - nystromApprox A Ω‖ / μ) ν :=
    (integrable_const (2 : ℝ)).add (hint_err.div_const μ)
  have hmono := integral_mono hint_lhs hint_rhs hpt
  rw [integral_add (integrable_const (2 : ℝ)) (hint_err.div_const μ), integral_const,
    probReal_univ, one_smul, integral_div] at hmono
  have h26 := nysExpBound_effDim_lt_26 hA hμ
  have hdiv26 : (∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖ ∂ν) / μ < 26 := by
    rw [div_lt_iff₀ hμ]; exact h26
  linarith

/-- **Markov probability bound (`introduction.tex:101-104`)**: under the assumptions of
`nysPCGEffDimThm`, `ℙ{κ₂(P⁻¹/² A_μ P⁻¹/²) ≤ 56} > 1 / 2`. -/
theorem nysPCGEffDimThm_prob_le_56 {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ : ℝ} (hμ : 0 < μ) :
    let l := 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A μ) + 1
    (1 / 2 : ℝ) < (TauCeti.Probability.stdGaussianMatrix n l).real
      {Ω : Matrix (Fin n) (Fin l) ℝ |
        (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber ≤
          56} := by
  intro l
  let ν := stdGaussianMatrix n l
  let f : Matrix (Fin n) (Fin l) ℝ → ℝ := fun Ω ↦
    (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber
  have hf_meas : Measurable f :=
    (measurable_l2CondNumber_symmPrecond (regMatrix A μ)).comp
      ((measurable_nystromPrecond l μ).comp (measurable_nystromApprox A))
  have hf_nn : ∀ Ω, 0 ≤ f Ω := fun Ω ↦ by
    open scoped Matrix.Norms.L2Operator in
    dsimp [f]; rw [Matrix.l2CondNumber_def]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hf_int : Integrable f ν :=
    integrable_l2CondNumber_symmPrecond_nystromPrecond (l := l) hA hμ
  have hlt28 : ∫ Ω, f Ω ∂ν < 28 := nysPCGEffDimThm hA hμ
  have hset_gt : MeasurableSet {Ω | 56 < f Ω} := measurableSet_lt measurable_const hf_meas
  have hset_le : MeasurableSet {Ω | f Ω ≤ 56} := measurableSet_le hf_meas measurable_const
  have hmarkov : 56 * ν.real {Ω | 56 < f Ω} ≤ ∫ Ω, f Ω ∂ν := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nn) hf_int 56
    have hsub : {Ω | 56 < f Ω} ⊆ {Ω | 56 ≤ f Ω} := fun _ h ↦ le_of_lt (by simpa using h)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by norm_num)).trans h1
  have hgt_lt : ν.real {Ω | 56 < f Ω} < 1 / 2 := by linarith
  have hcompl : {Ω | f Ω ≤ 56} = ({Ω | 56 < f Ω})ᶜ := by
    ext Ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  have hprob_sum : ν.real {Ω | f Ω ≤ 56} + ν.real {Ω | 56 < f Ω} = 1 := by
    rw [hcompl, probReal_compl_eq_one_sub hset_gt]; ring
  linarith

end MainTheorem

/-! ### 2. Adaptive Rank Selection (Strategy 1: `` and Corollary) -/

section AdaptiveRankDoubling

/-- Sketch size at doubling round `k : ℕ` starting from initial sketch size `l₀`:
`l_k = 2 ^ k * l₀`. -/
def adaptiveDoublingSketchSize (l₀ k : ℕ) : ℕ := 2 ^ k * l₀

/-- Definitional formula for `adaptiveDoublingSketchSize`. -/
@[simp]
theorem adaptiveDoublingSketchSize_def (l₀ k : ℕ) :
    adaptiveDoublingSketchSize l₀ k = 2 ^ k * l₀ := by
  unfold adaptiveDoublingSketchSize; rfl

open scoped Matrix.Norms.L2Operator in
/-- Termination predicate `ℰ` at sketch size `l` (`Appendix.tex:207`, `NystromPCG.tex:342`):
`‖A - A⟨Ω⟩‖ ≤ τ μ` and `λ̂_l ≤ τ μ / 11`. -/
def adaptiveDoublingTerminationEvent {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) : Prop :=
  ‖A - nystromApprox A Ω‖ ≤ τ * μ ∧ eigValOrZero (nystromApprox A Ω) l ≤ τ * μ / 11

open scoped Matrix.Norms.L2Operator in
/-- Definitional characterization of `adaptiveDoublingTerminationEvent`. -/
@[simp]
theorem adaptiveDoublingTerminationEvent_def {n l : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (Ω : Matrix (Fin n) (Fin l) ℝ) :
    adaptiveDoublingTerminationEvent A μ τ Ω ↔
      ‖A - nystromApprox A Ω‖ ≤ τ * μ ∧ eigValOrZero (nystromApprox A Ω) l ≤ τ * μ / 11 := by
  unfold adaptiveDoublingTerminationEvent; rfl

/-- Number of sketch-size doublings executed by the rank-doubling loop
(``) when given a stage-indexed family of sketches
`Ωs k : Matrix (Fin n) (Fin (2 ^ k * l₀)) ℝ`: the first `k` at which
`adaptiveDoublingTerminationEvent A μ τ (Ωs k)` holds (or `0` if none exists). -/
def adaptiveDoublingTerminationSteps {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ) (l₀ : ℕ)
    (Ωs : ∀ k : ℕ, Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ k)) ℝ) : ℕ := by
  classical
  exact if h : ∃ k : ℕ, adaptiveDoublingTerminationEvent A μ τ (Ωs k) then Nat.find h else 0

/-- Definitional formula for `adaptiveDoublingTerminationSteps`. -/
theorem adaptiveDoublingTerminationSteps_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ)
    (l₀ : ℕ) (Ωs : ∀ k : ℕ, Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ k)) ℝ)
    (h : ∃ k : ℕ, adaptiveDoublingTerminationEvent A μ τ (Ωs k)) :
    adaptiveDoublingTerminationSteps A μ τ l₀ Ωs =
      @Nat.find (fun k ↦ adaptiveDoublingTerminationEvent A μ τ (Ωs k))
        (Classical.decPred _) h := by
  unfold adaptiveDoublingTerminationSteps
  simp only [h, ↓reduceDIte]

/-- Final sketch size returned by the rank-doubling loop (``). -/
def adaptiveDoublingFinalRank {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ) (l₀ : ℕ)
    (Ωs : ∀ k : ℕ, Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ k)) ℝ) : ℕ :=
  adaptiveDoublingSketchSize l₀ (adaptiveDoublingTerminationSteps A μ τ l₀ Ωs)

/-- Definitional formula for `adaptiveDoublingFinalRank`. -/
@[simp]
theorem adaptiveDoublingFinalRank_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (μ τ : ℝ) (l₀ : ℕ)
    (Ωs : ∀ k : ℕ, Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ k)) ℝ) :
    adaptiveDoublingFinalRank A μ τ l₀ Ωs =
      adaptiveDoublingSketchSize l₀ (adaptiveDoublingTerminationSteps A μ τ l₀ Ωs) := by
  unfold adaptiveDoublingFinalRank; rfl

open scoped Matrix.Norms.L2Operator in
/-- **Stage expectation bound (`Appendix.tex:219-227`)**: for any positive semidefinite `A`,
`μ > 0`, `τ > 0`, `δ > 0`, and sketch size `l ≥ 2 ⌈2 d_eff(δ τ μ / 11)⌉ + 1`, the expected
Nyström approximation error satisfies `𝔼[‖A - A⟨Ω⟩‖] ≤ δ τ μ`. -/
theorem adaNysRankThm_stage_error_expectation {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {μ τ δ : ℝ} (hμ : 0 < μ) (hτ : 0 < τ) (hδ : 0 < δ)
    (hl : 2 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 1 ≤ l) :
    ∫ Ω : Matrix (Fin n) (Fin l) ℝ, ‖A - nystromApprox A Ω‖
        ∂(TauCeti.Probability.stdGaussianMatrix n l) ≤ δ * τ * μ := by
  set α : ℝ := δ * τ * μ / 11
  have hα : 0 < α := by positivity
  by_cases hA0 : A = 0
  · subst hA0
    have hz : ∀ Ω : Matrix (Fin n) (Fin l) ℝ, ‖(0 : Matrix (Fin n) (Fin n) ℝ) -
        nystromApprox 0 Ω‖ = 0 := fun Ω ↦ by simp
    simp_rw [hz]; rw [integral_zero]; positivity
  have hd_pos : 0 < effDim A α :=
    lt_of_le_of_ne (effDim_nonneg hA hα) (Ne.symm (mt (effDim_eq_zero_iff hA hα).mp hA0))
  set k : ℕ := Nat.ceil (2 * effDim A α)
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr (by positivity)
  have hkl : k + 2 ≤ l := by omega
  set p : ℕ := l - k
  have hp_ge : k + 1 ≤ p := by omega
  have hp_gt_one : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have h2p : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by omega)
    linarith
  have hhmt := integral_opNorm_sub_nystromApprox_le_hmt hkl hA
  dsimp only at hhmt
  set lamK : ℝ := nthEig hA.isHermitian k
  set tailSum : ℝ := ∑ j ∈ Finset.Ico k n, nthEig hA.isHermitian j
  have hlam_nn : 0 ≤ lamK := nthEig_nonneg hA k
  have htail_nn : 0 ≤ tailSum := Finset.sum_nonneg fun j _ ↦ nthEig_nonneg hA j
  have hk_div_p1 : (k : ℝ) / ((p : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    have hkp1 : (k : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show k + 1 ≤ p by omega)
    linarith
  have hlp_le : effDim A α * ((l : ℝ) / (p : ℝ) ^ 2) ≤ 1 := by
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hp_ge_2d : 2 * effDim A α ≤ (p : ℝ) := by
      have h1 : 2 * effDim A α ≤ (k : ℝ) := Nat.le_ceil _
      have h2 : (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show k ≤ p by omega)
      linarith
    have h1 : (l : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast (show l ≤ 2 * p by omega)
    have h2 : effDim A α * (l : ℝ) ≤ effDim A α * (2 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hd_pos.le
    have h3 : effDim A α * (2 * (p : ℝ)) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [← mul_div_assoc, div_le_one (sq_pos_of_pos hp_pos)]
    exact h2.trans h3
  have hcs :
      (Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * Real.sqrt lamK +
        (Real.exp 1 * Real.sqrt (l : ℝ) / (p : ℝ)) * Real.sqrt tailSum) ^ 2 ≤
      9 * lamK + (9 / 8 : ℝ) * ((Real.exp 1 ^ 2 * (l : ℝ) / (p : ℝ) ^ 2) * tailSum) := by
    set u : ℝ := Real.sqrt ((k : ℝ) / ((p : ℝ) - 1)) * Real.sqrt lamK
    set v : ℝ := (Real.exp 1 * Real.sqrt (l : ℝ) / (p : ℝ)) * Real.sqrt tailSum
    have hu_sq : u ^ 2 ≤ lamK := by
      dsimp [u]
      rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k) (by linarith)),
        Real.sq_sqrt hlam_nn]
      exact mul_le_of_le_one_left hlam_nn hk_div_p1
    have hv_sq : v ^ 2 = (Real.exp 1 ^ 2 * (l : ℝ) / (p : ℝ) ^ 2) * tailSum := by
      dsimp [v]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg l), Real.sq_sqrt htail_nn]
    have huv : 2 * u * v ≤ 8 * u ^ 2 + (1 / 8 : ℝ) * v ^ 2 := by
      have hsq : 0 ≤ (8 * u - v) ^ 2 := sq_nonneg _
      nlinarith
    have huv' : (u + v) ^ 2 ≤ 9 * u ^ 2 + (9 / 8 : ℝ) * v ^ 2 := by
      have hexp : (u + v) ^ 2 = u ^ 2 + 2 * u * v + v ^ 2 := by ring
      linarith
    have hu_le : 9 * u ^ 2 ≤ 9 * lamK := by linarith
    rw [hv_sq] at huv'
    linarith
  have htrade : effDim A α * lamK + tailSum ≤ effDim A α * α := by
    have htr := effDim_tail_tradeoff hA hα k
    have hk_ge : 2 * effDim A α ≤ (k : ℝ) := Nat.le_ceil _
    have h1 : effDim A α * (lamK / α) ≤ ((k : ℝ) - effDim A α) * (lamK / α) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hlam_nn hα.le)
    have h2 : effDim A α * (lamK / α) + tailSum / α ≤ effDim A α := by linarith
    have hmul := mul_le_mul_of_nonneg_right h2 hα.le
    calc effDim A α * lamK + tailSum
        = (effDim A α * (lamK / α) + tailSum / α) * α := by field_simp [hα.ne']
      _ ≤ effDim A α * α := hmul
  have hexp_sq : Real.exp 1 ^ 2 < 8 := by
    have h1 : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
    have h2 : 0 < Real.exp 1 := Real.exp_pos 1
    have hmul : Real.exp 1 * Real.exp 1 <
        (27182818286 / 10000000000 : ℝ) * (27182818286 / 10000000000) :=
      mul_lt_mul'' h1 h1 h2.le h2.le
    rw [← sq] at hmul
    linarith
  have hcoeff2 : (9 / 8 : ℝ) * (Real.exp 1 ^ 2 * ((l : ℝ) / (p : ℝ) ^ 2)) * effDim A α ≤ 9 := by
    have h98 : (9 / 8 : ℝ) * Real.exp 1 ^ 2 ≤ 9 := by linarith
    calc (9 / 8 : ℝ) * (Real.exp 1 ^ 2 * ((l : ℝ) / (p : ℝ) ^ 2)) * effDim A α
        = ((9 / 8 : ℝ) * Real.exp 1 ^ 2) * (effDim A α * ((l : ℝ) / (p : ℝ) ^ 2)) := by ring
      _ ≤ 9 * 1 := mul_le_mul h98 hlp_le (by positivity) (by positivity)
      _ = 9 := mul_one 9
  have htot : lamK + (9 * lamK + (9 / 8 : ℝ) *
        ((Real.exp 1 ^ 2 * (l : ℝ) / (p : ℝ) ^ 2) * tailSum)) ≤ 11 * α := by
    have hlam_bound : lamK = (effDim A α * lamK) / effDim A α := by
      rw [mul_div_cancel_left₀ _ hd_pos.ne']
    have h10lam : 10 * lamK = 10 * (effDim A α * lamK) / effDim A α := by
      rw [mul_div_assoc, ← hlam_bound]
    have hterm2_bound : (9 / 8 : ℝ) * ((Real.exp 1 ^ 2 * (l : ℝ) / (p : ℝ) ^ 2) * tailSum) ≤
        10 * (tailSum / effDim A α) := by
      have hfac : (9 / 8 : ℝ) * (Real.exp 1 ^ 2 * ((l : ℝ) / (p : ℝ) ^ 2)) ≤ 10 / effDim A α :=
        (le_div_iff₀ hd_pos).mpr (hcoeff2.trans (by norm_num))
      calc (9 / 8 : ℝ) * ((Real.exp 1 ^ 2 * (l : ℝ) / (p : ℝ) ^ 2) * tailSum)
          = ((9 / 8 : ℝ) * (Real.exp 1 ^ 2 * ((l : ℝ) / (p : ℝ) ^ 2))) * tailSum := by ring
        _ ≤ (10 / effDim A α) * tailSum := mul_le_mul_of_nonneg_right hfac htail_nn
        _ = 10 * (tailSum / effDim A α) := by ring
    have hsum_eff : 10 * ((effDim A α * lamK + tailSum) / effDim A α) ≤ 10 * α := by
      rw [mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 10), div_le_iff₀ hd_pos]
      simpa only [mul_comm α (effDim A α)] using htrade
    linarith [h10lam, show 10 * (effDim A α * lamK) / effDim A α + 10 * (tailSum / effDim A α) =
      10 * ((effDim A α * lamK + tailSum) / effDim A α) by ring]
  have h1 := hhmt.trans (by exact add_le_add_right hcs lamK)
  have h2 : lamK + (9 * lamK + (9 / 8 : ℝ) *
      ((Real.exp 1 ^ 2 * (l : ℝ) / (p : ℝ) ^ 2) * tailSum)) ≤ δ * τ * μ := by
    calc lamK + (9 * lamK + (9 / 8 : ℝ) *
            ((Real.exp 1 ^ 2 * (l : ℝ) / (p : ℝ) ^ 2) * tailSum))
        ≤ 11 * α := htot
      _ = δ * τ * μ := by dsimp [α]; ring
  linarith

open scoped Matrix.Norms.L2Operator in
/-- **Stage event probability bound (`Appendix.tex:228-230`)**: for `A.PosSemidef`, `μ > 0`,
`τ ≥ 1`, `δ ∈ (0, 1]`, and `l ≥ 2 ⌈2 d_eff(δ τ μ / 11)⌉ + 1`, the termination event `ℰ` holds
with probability at least `1 - δ` under `stdGaussianMatrix n l`. -/
theorem adaNysRankThm_stage_event_prob {n l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {μ τ δ : ℝ} (hμ : 0 < μ) (hτ : 1 ≤ τ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hl : 2 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 1 ≤ l) :
    1 - δ ≤ (TauCeti.Probability.stdGaussianMatrix n l).real
      {Ω : Matrix (Fin n) (Fin l) ℝ | adaptiveDoublingTerminationEvent A μ τ Ω} := by
  let ν := stdGaussianMatrix n l
  set α : ℝ := δ * τ * μ / 11
  have hα : 0 < α := by positivity
  have hτ_pos : 0 < τ := by linarith
  have hl_ge_1 : 1 ≤ l := by omega
  have hsig_le : eigValOrZero A l ≤ α := by
    have hk_ge : 2 * effDim A α ≤ (Nat.ceil (2 * effDim A α) : ℝ) := Nat.le_ceil _
    have hkl : 2 * effDim A α ≤ (l : ℝ) := by
      have : Nat.ceil (2 * effDim A α) ≤ l := by omega
      have hcast : (Nat.ceil (2 * effDim A α) : ℝ) ≤ (l : ℝ) := by exact_mod_cast this
      linarith
    rw [eigValOrZero_eq_nthEig hA.isHermitian hl_ge_1]
    simpa only [one_mul] using
      nthEig_le_of_effDim_le hA hα (γ := 1) zero_lt_one hl_ge_1 (by norm_num; linarith)
  have hsig_hat_le : ∀ Ω : Matrix (Fin n) (Fin l) ℝ,
      eigValOrZero (nystromApprox A Ω) l ≤ τ * μ / 11 := fun Ω ↦ by
    have h1 := eigValOrZero_le_of_le (nystromApprox_le hA Ω) l
    have hα_le : α ≤ τ * μ / 11 := by
      dsimp [α]
      rw [mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (by positivity) hδ1) (by norm_num)
    exact (h1.trans hsig_le).trans hα_le
  let f : Matrix (Fin n) (Fin l) ℝ → ℝ := fun Ω ↦ ‖A - nystromApprox A Ω‖
  have hf_cont : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦
      ‖(A - M).toEuclideanLin.toContinuousLinearMap‖) := by
    have hcont : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
        ‖M.toEuclideanLin.toContinuousLinearMap‖ :=
      continuous_norm.comp Matrix.continuous_toEuclideanCLM
    exact hcont.comp (continuous_const.sub continuous_id)
  have hf_meas : Measurable f := hf_cont.measurable.comp (measurable_nystromApprox A)
  have hf_nn : ∀ Ω, 0 ≤ f Ω := fun _ ↦ norm_nonneg _
  have hf_int : Integrable f ν := integrable_opNorm_sub_nystromApprox hA
  have hexp : ∫ Ω, f Ω ∂ν ≤ δ * τ * μ := adaNysRankThm_stage_error_expectation hA hμ hτ_pos hδ0 hl
  have hset_gt : MeasurableSet {Ω | τ * μ < f Ω} := measurableSet_lt measurable_const hf_meas
  have hmarkov : (τ * μ) * ν.real {Ω | τ * μ < f Ω} ≤ ∫ Ω, f Ω ∂ν := by
    have h1 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hf_nn) hf_int (τ * μ)
    have hsub : {Ω | τ * μ < f Ω} ⊆ {Ω | τ * μ ≤ f Ω} := fun _ h ↦ le_of_lt (by simpa using h)
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans h1
  have hgt_le : ν.real {Ω | τ * μ < f Ω} ≤ δ := by
    have hτμ_pos : 0 < τ * μ := mul_pos hτ_pos hμ
    rw [← mul_le_mul_iff_right₀ hτμ_pos]
    calc (τ * μ) * ν.real {Ω | τ * μ < f Ω} ≤ ∫ Ω, f Ω ∂ν := hmarkov
      _ ≤ δ * τ * μ := hexp
      _ = (τ * μ) * δ := by ring
  have hcompl : {Ω : Matrix (Fin n) (Fin l) ℝ | adaptiveDoublingTerminationEvent A μ τ Ω} =
      ({Ω | τ * μ < f Ω})ᶜ := by
    ext Ω
    simp only [adaptiveDoublingTerminationEvent_def, Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt,
      f]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hsig_hat_le Ω⟩⟩
  rw [hcompl, probReal_compl_eq_one_sub hset_gt]
  linarith

private lemma rank_doubling_round_le {l₀ ltilde : ℕ} (hl₀ : 1 ≤ l₀) (hlt : 1 ≤ ltilde) :
    let N : ℕ := Nat.ceil (Real.logb 2 ((ltilde : ℝ) / l₀))
    ltilde ≤ adaptiveDoublingSketchSize l₀ N ∧
      (l₀ ≤ ltilde → adaptiveDoublingSketchSize l₀ N ≤ 2 * ltilde) := by
  intro N
  have hl₀_pos : (0 : ℝ) < l₀ := by exact_mod_cast hl₀
  have hlt_pos : (0 : ℝ) < ltilde := by exact_mod_cast hlt
  have h1lt2 : (1 : ℝ) < 2 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos h1lt2
  have hN_ge : Real.logb 2 ((ltilde : ℝ) / l₀) ≤ (N : ℝ) := Nat.le_ceil _
  have hpow_ge : (ltilde : ℝ) / l₀ ≤ (2 : ℝ) ^ N := by
    rw [← Real.rpow_natCast 2 N, ← Real.logb_le_iff_le_rpow h1lt2 (div_pos hlt_pos hl₀_pos)]
    exact hN_ge
  have hge_real : (ltilde : ℝ) ≤ (2 : ℝ) ^ N * l₀ := by
    have hmul := mul_le_mul_of_nonneg_right hpow_ge hl₀_pos.le
    rwa [div_mul_cancel₀ _ hl₀_pos.ne'] at hmul
  have hge_nat : ltilde ≤ adaptiveDoublingSketchSize l₀ N := by
    rw [adaptiveDoublingSketchSize_def]
    exact_mod_cast hge_real
  refine ⟨hge_nat, fun hl_le ↦ ?_⟩
  have hratio_ge : 1 ≤ (ltilde : ℝ) / l₀ := (one_le_div hl₀_pos).mpr (by exact_mod_cast hl_le)
  have hlog_nn : 0 ≤ Real.logb 2 ((ltilde : ℝ) / l₀) := Real.logb_nonneg h1lt2 hratio_ge
  have hN_lt : (N : ℝ) < Real.logb 2 ((ltilde : ℝ) / l₀) + 1 := Nat.ceil_lt_add_one hlog_nn
  have hpow_lt : (2 : ℝ) ^ N < 2 * ((ltilde : ℝ) / l₀) := by
    calc (2 : ℝ) ^ N = (2 : ℝ) ^ (N : ℝ) := (Real.rpow_natCast 2 N).symm
      _ < (2 : ℝ) ^ (Real.logb 2 ((ltilde : ℝ) / l₀) + 1) :=
          Real.rpow_lt_rpow_of_exponent_lt h1lt2 hN_lt
      _ = (2 : ℝ) ^ Real.logb 2 ((ltilde : ℝ) / l₀) * (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_add two_pos _ _
      _ = ((ltilde : ℝ) / l₀) * 2 := by
          rw [Real.rpow_logb two_pos h1lt2.ne' (div_pos hlt_pos hl₀_pos), Real.rpow_one]
      _ = 2 * ((ltilde : ℝ) / l₀) := mul_comm _ _
  have hle_real : (2 : ℝ) ^ N * l₀ ≤ 2 * ltilde := by
    have hmul := mul_le_mul_of_nonneg_right hpow_lt.le hl₀_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hl₀_pos.ne'] at hmul
  rw [adaptiveDoublingSketchSize_def]
  exact_mod_cast hle_real

open scoped Matrix.Norms.L2Operator in
/-- **Adaptive Nyström Rank Doubling Theorem (``)**:
run the rank-doubling loop (``) on a positive semidefinite matrix `A`
with regularization `μ > 0`, initial sketch size `l₀ ≥ 1`, tolerance `τ * μ` (`τ ≥ 1`), and
failure probability `δ ∈ (0, 1]`, and let `l̃ = 2 ⌈2 d_eff(δ τ μ / 11)⌉ + 1`.
On any probability space `(Ω, P)` where the stage-`N` Gaussian test matrix
`Ωs N` (`N = ⌈log₂(l̃ / l₀)⌉₊`) is distributed as `stdGaussianMatrix n (2 ^ N * l₀)` (or is
a stage-independent product sequence, which has this marginal), the event that:
1. the loop terminates in at most `N = ⌈log₂(l̃ / l₀)⌉₊` doublings;
2. the final sketch size `l` satisfies `l ≤ max l₀ (4 ⌈2 d_eff(δ τ μ / 11)⌉ + 2)` (and `l ≤ 2 l̃`
   whenever `l₀ ≤ l̃`); and
3. for every `ε > 0`, `b : EuclideanSpace ℝ (Fin n)`, and iteration count
   `t ≥ ⌈log(2 / ε) / log(1 / τ₀)⌉₊` with `τ₀ = (√(1 + 12 τ / 11) - 1) / (√(1 + 12 τ / 11) + 1)`,
   Nyström PCG with preconditioner `P` from the final sketch reaches relative error
   `‖x_t - x★‖_{A_μ} ≤ ε * ‖x★‖_{A_μ}`
holds with probability at least `1 - δ`. -/
theorem adaNysRankThm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {n l₀ : ℕ} (hl₀ : 1 ≤ l₀) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    {μ τ δ : ℝ} (hμ : 0 < μ) (hτ : 1 ≤ τ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (Ωs : ∀ k : ℕ, Ω → Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ k)) ℝ)
    (hΩs_meas : ∀ k, Measurable (Ωs k))
    (hΩs_law : let ltilde := 2 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 1
      let N := Nat.ceil (Real.logb 2 ((ltilde : ℝ) / l₀))
      P.map (Ωs N) = TauCeti.Probability.stdGaussianMatrix n (adaptiveDoublingSketchSize l₀ N)) :
    let ltilde := 2 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 1
    let N := Nat.ceil (Real.logb 2 ((ltilde : ℝ) / l₀))
    let C := 1 + 12 * τ / 11
    let τ₀ := (Real.sqrt C - 1) / (Real.sqrt C + 1)
    let good : Set Ω := {ω |
      let k := adaptiveDoublingTerminationSteps A μ τ l₀ (fun r ↦ Ωs r ω)
      let l := adaptiveDoublingFinalRank A μ τ l₀ (fun r ↦ Ωs r ω)
      let Ahat := nystromApprox A (Ωs k ω)
      let Prec := nystromPrecond Ahat l μ
      adaptiveDoublingTerminationEvent A μ τ (Ωs k ω) ∧
      k ≤ N ∧
      l ≤ max l₀ (4 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 2) ∧
      (l₀ ≤ ltilde → l ≤ 4 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 2) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {t : ℕ}, ⌈Real.log (2 / ε) / Real.log (1 / τ₀)⌉₊ ≤ t →
        ∀ b : EuclideanSpace ℝ (Fin n),
          let xStar := (regMatrix A μ)⁻¹.toEuclideanLin b
          (regMatrix A μ).energyNorm ((regMatrix A μ).pcgIterate Prec⁻¹ b 0 t - xStar) ≤
            ε * (regMatrix A μ).energyNorm xStar)}
    1 - δ ≤ P.real good := by
  intro ltilde N C τ₀ good
  have hlt_ge_1 : 1 ≤ ltilde := by omega
  obtain ⟨hlN_ge, hlN_le⟩ := rank_doubling_round_le hl₀ hlt_ge_1
  dsimp only [ltilde] at hlN_ge hlN_le
  have hprobN : 1 - δ ≤
      (stdGaussianMatrix n (adaptiveDoublingSketchSize l₀ N)).real
        {M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ |
          adaptiveDoublingTerminationEvent A μ τ M} :=
    adaNysRankThm_stage_event_prob hA hμ hτ hδ0 hδ1 hlN_ge
  let eventN : Set Ω := {ω | adaptiveDoublingTerminationEvent A μ τ (Ωs N ω)}
  have hgood_meas_sub : eventN ⊆ good := by
    intro ω hωN
    have hex : ∃ k : ℕ, adaptiveDoublingTerminationEvent A μ τ (Ωs k ω) := ⟨N, hωN⟩
    set k := adaptiveDoublingTerminationSteps A μ τ l₀ (fun r ↦ Ωs r ω)
    have hk_eq : k = @Nat.find (fun r ↦ adaptiveDoublingTerminationEvent A μ τ (Ωs r ω))
        (Classical.decPred _) hex :=
      adaptiveDoublingTerminationSteps_def A μ τ l₀ (fun r ↦ Ωs r ω) hex
    have hk_le : k ≤ N := by rw [hk_eq]; exact @Nat.find_min' _ (Classical.decPred _) hex N hωN
    have hωk : adaptiveDoublingTerminationEvent A μ τ (Ωs k ω) := by
      rw [hk_eq]; exact @Nat.find_spec _ (Classical.decPred _) hex
    set l := adaptiveDoublingFinalRank A μ τ l₀ (fun r ↦ Ωs r ω)
    have hl_le_N : l ≤ adaptiveDoublingSketchSize l₀ N := by
      change adaptiveDoublingSketchSize l₀ k ≤ adaptiveDoublingSketchSize l₀ N
      rw [adaptiveDoublingSketchSize_def, adaptiveDoublingSketchSize_def]
      exact Nat.mul_le_mul_right l₀ (Nat.pow_le_pow_right (by norm_num) hk_le)
    have hl_le_max : l ≤ max l₀ (4 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 2) := by
      by_cases hl0_le : l₀ ≤ ltilde
      · have hle2 : adaptiveDoublingSketchSize l₀ N ≤ 2 * ltilde := hlN_le hl0_le
        have h2lt : 2 * ltilde = 4 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 2 := by
          dsimp [ltilde]; ring
        exact (hl_le_N.trans hle2).trans (h2lt ▸ le_max_right _ _)
      · have hN0 : N = 0 := by
          rw [Nat.ceil_eq_zero]
          have hr : (ltilde : ℝ) / l₀ < 1 := by
            rw [div_lt_one (by exact_mod_cast hl₀)]; exact_mod_cast lt_of_not_ge hl0_le
          have hr_pos : 0 < (ltilde : ℝ) / l₀ :=
            div_pos (by exact_mod_cast hlt_ge_1) (by exact_mod_cast hl₀)
          exact (Real.logb_nonpos (by norm_num) hr_pos.le hr.le)
        have hl_eq : l = l₀ := by
          have hk0 : k = 0 := by omega
          change adaptiveDoublingSketchSize l₀ k = l₀
          rw [hk0, adaptiveDoublingSketchSize_def, pow_zero, one_mul]
        exact hl_eq ▸ le_max_left _ _
    have hl_le_cond : l₀ ≤ ltilde → l ≤ 4 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 2 := by
      intro hl0_le
      have h2lt : 2 * ltilde = 4 * Nat.ceil (2 * effDim A (δ * τ * μ / 11)) + 2 := by
        dsimp [ltilde]; ring
      exact (hl_le_N.trans (hlN_le hl0_le)).trans_eq h2lt
    refine ⟨hωk, hk_le, hl_le_max, hl_le_cond, ?_⟩
    intro ε hε t ht b xStar
    set Ahat := nystromApprox A (Ωs k ω)
    set Prec := nystromPrecond Ahat l μ
    have hAhat : Ahat.PosSemidef := posSemidef_nystromApprox hA (Ωs k ω)
    have hLe : Ahat ≤ A := nystromApprox_le hA (Ωs k ω)
    have hRank : Ahat.rank ≤ l := rank_nystromApprox_le A (Ωs k ω)
    have hσ_nn : 0 ≤ eigValOrZero Ahat l := eigValOrZero_nonneg hAhat l
    have hσμ : 0 < eigValOrZero Ahat l + μ := add_pos_of_nonneg_of_pos hσ_nn hμ
    have hPrec : Prec.PosDef := posDef_nystromPrecond hAhat hRank hμ.le hσμ
    have hAμ : (regMatrix A μ).PosDef := posDef_regMatrix hA hμ
    have hκ_le_C : (symmPrecond Prec (regMatrix A μ)).l2CondNumber ≤ C := by
      have h1 := nystromPrecond_cond_le_div_mu hA hAhat hLe hRank hμ
      rw [adaptiveDoublingTerminationEvent_def] at hωk
      have h_eig : eigValOrZero Ahat l = eigValOrZero Ahat (adaptiveDoublingSketchSize l₀ k) := rfl
      have h2 : (eigValOrZero Ahat l + μ + ‖A - Ahat‖) / μ ≤
          (τ * μ / 11 + μ + τ * μ) / μ := by
        refine div_le_div_of_nonneg_right ?_ hμ.le
        have h_err : ‖A - Ahat‖ ≤ τ * μ := hωk.1
        have h_eig_le : eigValOrZero Ahat l ≤ τ * μ / 11 := h_eig ▸ hωk.2
        linarith
      have h3 : (τ * μ / 11 + μ + τ * μ) / μ = C := by
        dsimp [C]; field_simp [hμ.ne']; ring
      exact h1.trans (h2.trans_eq h3)
    have hC_gt : 1 < C := by dsimp [C]; linarith
    exact pcg_convergence_iterations_of_tau0 hAμ hPrec hC_gt hκ_le_C hε ht b
  have hgood_meas : MeasurableSet {M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ |
      adaptiveDoublingTerminationEvent A μ τ M} := by
    have hm1 : Measurable fun M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ ↦
        ‖(A - nystromApprox A M).toEuclideanLin.toContinuousLinearMap‖ :=
      ((continuous_norm.comp Matrix.continuous_toEuclideanCLM).comp
        (continuous_const.sub continuous_id)).measurable.comp (measurable_nystromApprox A)
    have hm2 : Measurable fun M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ ↦
        eigValOrZero (nystromApprox A M) (adaptiveDoublingSketchSize l₀ N) :=
      (measurable_eigValOrZero (adaptiveDoublingSketchSize l₀ N)).comp (measurable_nystromApprox A)
    have heq : {M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ |
        adaptiveDoublingTerminationEvent A μ τ M} =
        {M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ |
          ‖(A - nystromApprox A M).toEuclideanLin.toContinuousLinearMap‖ ≤ τ * μ} ∩
        {M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ |
          eigValOrZero (nystromApprox A M) (adaptiveDoublingSketchSize l₀ N) ≤ τ * μ / 11} := by
      ext M; simp [adaptiveDoublingTerminationEvent_def, Matrix.l2_opNorm_def]
    rw [heq]
    exact (measurableSet_le hm1 measurable_const).inter (measurableSet_le hm2 measurable_const)
  have hevent_eq : eventN = Ωs N ⁻¹'
      {M : Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ N)) ℝ |
        adaptiveDoublingTerminationEvent A μ τ M} := rfl
  have hP_event : 1 - δ ≤ P.real eventN := by
    rw [hevent_eq, Measure.real,
      ← Measure.map_apply (hΩs_meas N) hgood_meas, hΩs_law]
    exact hprobN
  exact hP_event.trans (measureReal_mono hgood_meas_sub (measure_ne_top P good))

/-- **Adaptive Nyström Rank Doubling Corollary (`τ = 44`, `δ = 1 / 4`,
`NystromPCG.tex:362-369`)**: instantiating `adaNysRankThm` with `τ = 44` and `δ = 1 / 4`
gives `δ τ μ / 11 = μ`, probability at least `3 / 4`, actual termination at step `k ≤ N`, final
sketch size `l ≤ max l₀ (4 ⌈2 d_eff(μ)⌉ + 2)` (and `l ≤ 4 ⌈2 d_eff(μ)⌉ + 2` when
`l₀ ≤ 2 ⌈2 d_eff(μ)⌉ + 1`), and Nyström PCG relative error `‖x_t - x★‖_{A_μ} ≤ ε * ‖x★‖_{A_μ}`
for all `ε > 0` and `t ≥ ⌈(348 / 100) * log(2 / ε)⌉₊`. -/
theorem adaNysRankThm_corollary_44 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {n l₀ : ℕ} (hl₀ : 1 ≤ l₀) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) {μ : ℝ} (hμ : 0 < μ)
    (Ωs : ∀ k : ℕ, Ω → Matrix (Fin n) (Fin (adaptiveDoublingSketchSize l₀ k)) ℝ)
    (hΩs_meas : ∀ k, Measurable (Ωs k))
    (hΩs_law : let ltilde := 2 * Nat.ceil (2 * effDim A μ) + 1
      let N := Nat.ceil (Real.logb 2 ((ltilde : ℝ) / l₀))
      P.map (Ωs N) = TauCeti.Probability.stdGaussianMatrix n (adaptiveDoublingSketchSize l₀ N)) :
    let ltilde := 2 * Nat.ceil (2 * effDim A μ) + 1
    let N := Nat.ceil (Real.logb 2 ((ltilde : ℝ) / l₀))
    let good : Set Ω := {ω |
      let k := adaptiveDoublingTerminationSteps A μ 44 l₀ (fun r ↦ Ωs r ω)
      let l := adaptiveDoublingFinalRank A μ 44 l₀ (fun r ↦ Ωs r ω)
      let Ahat := nystromApprox A (Ωs k ω)
      let Prec := nystromPrecond Ahat l μ
      adaptiveDoublingTerminationEvent A μ 44 (Ωs k ω) ∧
      k ≤ N ∧
      l ≤ max l₀ (4 * Nat.ceil (2 * effDim A μ) + 2) ∧
      (l₀ ≤ ltilde → l ≤ 4 * Nat.ceil (2 * effDim A μ) + 2) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {t : ℕ}, ⌈(348 / 100 : ℝ) * Real.log (2 / ε)⌉₊ ≤ t →
        ∀ b : EuclideanSpace ℝ (Fin n),
          let xStar := (regMatrix A μ)⁻¹.toEuclideanLin b
          (regMatrix A μ).energyNorm ((regMatrix A μ).pcgIterate Prec⁻¹ b 0 t - xStar) ≤
            ε * (regMatrix A μ).energyNorm xStar)}
    (3 / 4 : ℝ) ≤ P.real good := by
  intro ltilde N good
  have harg : (1 / 4 : ℝ) * 44 * μ / 11 = μ := by ring
  have hC49 : (1 : ℝ) + 12 * 44 / 11 = 49 := by norm_num
  have hlaw : P.map (Ωs ⌈Real.logb 2
      ((2 * ⌈2 * effDim A ((1 / 4 : ℝ) * 44 * μ / 11)⌉₊ + 1 : ℕ) / (l₀ : ℝ))⌉₊) =
      stdGaussianMatrix n (adaptiveDoublingSketchSize l₀ ⌈Real.logb 2
        ((2 * ⌈2 * effDim A ((1 / 4 : ℝ) * 44 * μ / 11)⌉₊ + 1 : ℕ) / (l₀ : ℝ))⌉₊) := by
    rw [harg]; exact hΩs_law
  have hthm := adaNysRankThm P hl₀ hA hμ (τ := 44) (δ := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num) Ωs hΩs_meas hlaw
  dsimp only at hthm
  rw [harg, hC49] at hthm
  have hτ₀ : (Real.sqrt (49 : ℝ) - 1) / (Real.sqrt (49 : ℝ) + 1) = 3 / 4 := by
    rw [show (49 : ℝ) = 7 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hexp : Real.exp (25 / 87 : ℝ) < 4 / 3 := by
    have hle : Real.exp (25 / 87 : ℝ) ≤
        (∑ m ∈ Finset.range 4, (25 / 87 : ℝ) ^ m / m.factorial) +
          (25 / 87 : ℝ) ^ 4 * (4 + 1) / (Nat.factorial 4 * 4) := by
      simpa using Real.exp_bound' (x := (25 / 87 : ℝ)) (by norm_num) (by norm_num)
        (n := 4) (by norm_num)
    exact hle.trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hlog_gt : (25 / 87 : ℝ) < Real.log (4 / 3) := by
    rw [← Real.log_exp (25 / 87 : ℝ)]; exact Real.log_lt_log (Real.exp_pos _) hexp
  have hceil_le : ∀ ε > 0,
      ⌈Real.log (2 / ε) / Real.log (1 / ((Real.sqrt 49 - 1) / (Real.sqrt 49 + 1)))⌉₊ ≤
        ⌈(348 / 100 : ℝ) * Real.log (2 / ε)⌉₊ := fun ε hε ↦ by
    rw [hτ₀, show (1 : ℝ) / (3 / 4) = 4 / 3 by norm_num]
    by_cases hlog : 0 ≤ Real.log (2 / ε)
    · refine Nat.ceil_mono ?_
      rw [div_eq_mul_inv, mul_comm, ← one_div]
      exact mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by linarith)).mpr (by linarith)).le hlog
    · push Not at hlog
      rw [Nat.ceil_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg hlog.le (by linarith))]
      exact Nat.zero_le _
  have hsub : {ω |
      let k := adaptiveDoublingTerminationSteps A μ 44 l₀ (fun r ↦ Ωs r ω)
      let l := adaptiveDoublingFinalRank A μ 44 l₀ (fun r ↦ Ωs r ω)
      let Ahat := nystromApprox A (Ωs k ω)
      let Prec := nystromPrecond Ahat l μ
      adaptiveDoublingTerminationEvent A μ 44 (Ωs k ω) ∧
      k ≤ N ∧
      l ≤ max l₀ (4 * Nat.ceil (2 * effDim A μ) + 2) ∧
      (l₀ ≤ ltilde → l ≤ 4 * Nat.ceil (2 * effDim A μ) + 2) ∧
      (∀ {ε : ℝ}, 0 < ε → ∀ {t : ℕ},
        ⌈Real.log (2 / ε) / Real.log (1 / ((Real.sqrt 49 - 1) / (Real.sqrt 49 + 1)))⌉₊ ≤ t →
        ∀ b : EuclideanSpace ℝ (Fin n),
          let xStar := (regMatrix A μ)⁻¹.toEuclideanLin b
          (regMatrix A μ).energyNorm ((regMatrix A μ).pcgIterate Prec⁻¹ b 0 t - xStar) ≤
            ε * (regMatrix A μ).energyNorm xStar)} ⊆ good := by
    intro ω ⟨hterm, hk, hmax, hcond, hpcg⟩
    exact ⟨hterm, hk, hmax, hcond, fun hε t ht b ↦ hpcg hε ((hceil_le _ hε).trans ht) b⟩
  calc (3 / 4 : ℝ) = 1 - 1 / 4 := by norm_num
    _ ≤ _ := hthm
    _ ≤ P.real good := measureReal_mono hsub (measure_ne_top P good)

end AdaptiveRankDoubling

/-! ### 3. Non-Vacuity Witness -/

section Witness

/-- **Non-vacuity witness for `nysPCGEffDimThm` (`MainThm`)**: on `Fin 6` with non-scalar
positive definite matrix `A = diag(1, 1/9, 1/9, 1/9, 1/9, 1/9)` and `μ = 1`, `A.PosDef`,
`effDim A 1 = 1/2 + 5 * (1/10) = 1`, the sketch size `l = 2 * ⌈(3 / 2) * 1⌉₊ + 1 = 5 < 6 = n` is
genuinely low-rank, and the expected preconditioned condition number satisfies
`𝔼[κ₂(P⁻¹/² A_1 P⁻¹/²)] < 28`. -/
theorem exists_mainThm_nontrivial_witness :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ),
      A.PosDef ∧ 0 < μ ∧
      let l := 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A μ) + 1
      l < n ∧
      ∫ Ω : Matrix (Fin n) (Fin l) ℝ,
          (symmPrecond (nystromPrecond (nystromApprox A Ω) l μ) (regMatrix A μ)).l2CondNumber
          ∂(TauCeti.Probability.stdGaussianMatrix n l) < 28 := by
  let d : Fin 6 → ℝ := ![1, 1 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 9]
  let dμ : Fin 6 → ℝ := ![2, 10 / 9, 10 / 9, 10 / 9, 10 / 9, 10 / 9]
  let A : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal d
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> norm_num [d]
  have hAμ : regMatrix A 1 = Matrix.diagonal dμ := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [regMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        A, Matrix.diagonal_apply_eq]
      fin_cases i <;> norm_num [d, dμ]
    · simp [regMatrix_def, A, hij]
  have hAμ_inv : (regMatrix A 1)⁻¹ = Matrix.diagonal (fun i ↦ (dμ i)⁻¹) := by
    rw [hAμ]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num [dμ]
  have heff : effDim A 1 = 1 := by
    rw [effDim_def, hAμ_inv, show A * Matrix.diagonal (fun i ↦ (dμ i)⁻¹) =
      Matrix.diagonal (fun i ↦ d i * (dμ i)⁻¹) from Matrix.diagonal_mul_diagonal _ _,
      Matrix.trace_diagonal, Fin.sum_univ_six]
    norm_num [d, dμ]
  have hl_lt : 2 * Nat.ceil ((3 / 2 : ℝ) * effDim A 1) + 1 < 6 := by
    have hceil : Nat.ceil ((3 / 2 : ℝ) * 1) = 2 := by
      rw [Nat.ceil_eq_iff (by norm_num)]; norm_num
    rw [heff, hceil]; norm_num
  exact ⟨6, A, 1, hA, zero_lt_one, hl_lt, nysPCGEffDimThm hA.posSemidef zero_lt_one⟩

end Witness

end Papers.arxiv_2110_02820

