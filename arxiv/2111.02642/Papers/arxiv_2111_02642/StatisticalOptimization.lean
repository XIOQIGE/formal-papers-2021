module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhang, Jian Chen, Yuanwei Liu,
   Qingqing Wu, Bingtao He, Long Yang, "On the Secrecy Design of STAR-RIS assisted Uplink NOMA
   Networks", arXiv:2111.02642 (v1), https://arxiv.org/abs/2111.02642. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2111_02642.StatisticalSop
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Statistical-CSI Beamforming Subproblems, Closed-Form Power Policy, and Convergence

Formalization of the statistical-CSI SINR threshold equivalence and conservative linear slack
constraints, the `(38a)` rank-one penalty sign discrepancy and repair, the fixed-beamforming
transmit power minimization subproblem, a counterexample on `sampleStatProblem` showing that the
literal $2^{R_{\mathrm{c},\rho} - R_{\mathrm{s},\rho}} - 1$ exponent violates the constant
codeword rate constraint, the repaired closed-form optimal transmit power policy with exponent
$2^{R_{\mathrm{c},\rho}} - 1$ and its global optimality for both the surrogate objective and exact
worst-case SOP, convergence of the extended AHB algorithm, and concrete instantiations on
`sampleStatProblem`.

## Main declarations

- `Papers.arxiv_2111_02642.rcI_le_channelCapacity_sinrI_iff`,
  `Papers.arxiv_2111_02642.rcO_le_channelCapacity_sinrO_iff`,
  `Papers.arxiv_2111_02642.IsSlackSicFeasible`, `Papers.arxiv_2111_02642.IsSlackRateFeasible`,
  `Papers.arxiv_2111_02642.slack_constraints_imply_rate_and_sic`,
  `Papers.arxiv_2111_02642.isStatCsiFeasible_of_slack_constraints`: SINR threshold equivalence
  and conservative linear slack-variable constraints.
- `Papers.arxiv_2111_02642.literalEq38Obj`, `Papers.arxiv_2111_02642.repairedEq38Obj`,
  `Papers.arxiv_2111_02642.literalEq38Obj_unbounded_below`,
  `Papers.arxiv_2111_02642.repairedEq38Obj_ge_of_nonneg`: unboundedness below of the printed
  `-\tau(\varrho_{\mathrm{t}} + \varrho_{\mathrm{r}})` minimization objective in `(38a)` and
  nonnegative-penalty bound for the repaired `+\tau(\varrho_{\mathrm{t}} + \varrho_{\mathrm{r}})`
  objective.
- `Papers.arxiv_2111_02642.IsStatPowerFeasible`, `Papers.arxiv_2111_02642.literalEq40Power`,
  `Papers.arxiv_2111_02642.literalEq40Power_not_feasible_sampleStatProblem`: fixed-beamforming
  power feasibility and counterexample to the literal printed exponent.
- `Papers.arxiv_2111_02642.statOptimalPowerPolicy`,
  `Papers.arxiv_2111_02642.statOptimalPowerPolicy_coupled_eq`,
  `Papers.arxiv_2111_02642.statOptimalPowerPolicy_isOptimal`: closed-form optimal statistical-CSI
  transmit power policy and global optimality.
- `Papers.arxiv_2111_02642.ExtendedAhbSequence`,
  `Papers.arxiv_2111_02642.ExtendedAhbSequence.sop_antitone`,
  `Papers.arxiv_2111_02642.ExtendedAhbSequence.exists_tendsto_sop`,
  `Papers.arxiv_2111_02642.ExtendedAhbSequence.exists_stopping_step`,
  `Papers.arxiv_2111_02642.sampleStatProblem_sop_eq_exp`,
  `Papers.arxiv_2111_02642.sampleStatProblem_optimalPower_isOptimal`,
  `Papers.arxiv_2111_02642.sampleExtendedAhbSequence`: extended AHB convergence and concrete
  instantiations on `sampleStatProblem`.

## Source correspondence

`arXiv:2111.02642v1` (`STAR_NOMA_PLS_arxiv.tex`):

- Section IV-B.(1) (`STAR_NOMA_PLS_arxiv.tex:608-642`, eqs. `(36a)`–`(38b)`):
  `rcI_le_channelCapacity_sinrI_iff`, `rcO_le_channelCapacity_sinrO_iff`, `IsSlackSicFeasible`,
  `IsSlackRateFeasible`, `slack_constraints_imply_rate_and_sic`,
  `isStatCsiFeasible_of_slack_constraints`, `literalEq38Obj`, `repairedEq38Obj`,
  `literalEq38Obj_unbounded_below`, `repairedEq38Obj_ge_of_nonneg`.
- Section IV-B.(2), Proposition 3 (`STAR_NOMA_PLS_arxiv.tex:643-678`, eqs. `(39a)`–`(40)`):
  `IsStatPowerFeasible`, `literalEq40Power`, `literalEq40Power_not_feasible_sampleStatProblem`,
  `statOptimalPowerPolicy`, `statOptimalPowerPolicy_coupled_eq`,
  `statOptimalPowerPolicy_isOptimal`.
- Section IV-C, Algorithm-3 (`STAR_NOMA_PLS_arxiv.tex:679-702`): `ExtendedAhbSequence`,
  `ExtendedAhbSequence.iterate_feasible`, `ExtendedAhbSequence.power_step_maxSop_le`,
  `ExtendedAhbSequence.sop_antitone`, `ExtendedAhbSequence.exists_tendsto_sop`,
  `ExtendedAhbSequence.exists_stopping_step`, `sampleExtendedAhbSequence`.

## Formalization Notes

1. In Section IV-B, eq. `(37)` (`STAR_NOMA_PLS_arxiv.tex:621-628`) and Proposition 3, eq. `(40)`
   (`STAR_NOMA_PLS_arxiv.tex:653-670`) print $2^{R_{\mathrm{c},\rho} - R_{\mathrm{s},\rho}} - 1$
   in place of $2^{R_{\mathrm{c},\rho}} - 1$ from `(10c)` / `(36c)`. For $R_{\mathrm{s},\rho} >
   0$, the literal formula `(40)` violates `(10c)` on `sampleStatProblem`
   (`literalEq40Power_not_feasible_sampleStatProblem`). Using $2^{R_{\mathrm{c},\rho}} - 1$ in
   `IsSlackRateFeasible` and `statOptimalPowerPolicy` restores feasibility and global optimality.
2. In Section IV-B.(1), eq. `(38a)` (`STAR_NOMA_PLS_arxiv.tex:633-637`) prints the minimization
   objective $\max_{\rho \in \{\mathrm{I},\mathrm{O}\}} \varsigma_\rho - \tau(\varrho_{\mathrm{t}}
   + \varrho_{\mathrm{r}})$ with a minus sign (carried over from the maximization problem
   `(24a)`). For $\tau > 0$ and $\varrho_{\mathrm{t}}, \varrho_{\mathrm{r}}$ lower-bounded by
   `(23)`, `literalEq38Obj` is unbounded below (`literalEq38Obj_unbounded_below`); flipping the
   sign to $+\tau(\varrho_{\mathrm{t}} + \varrho_{\mathrm{r}})$ (`repairedEq38Obj`) restores a
   valid penalized minimization objective (`repairedEq38Obj_ge_of_nonneg`).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_02642

/-! ### Statistical-CSI beamforming SINR thresholds and linear slack constraints -/

section BeamformingSubproblem

variable {M N : ℕ}

private lemma two_rpow_rcI_sub_one_pos (prob : StatCsiProblem M N) :
    0 < (2 : ℝ) ^ prob.rcI - 1 := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ prob.rcI := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) prob.rcI_pos
  linarith

private lemma two_rpow_rcO_sub_one_pos (prob : StatCsiProblem M N) :
    0 < (2 : ℝ) ^ prob.rcO - 1 := by
  have hgt : (1 : ℝ) < (2 : ℝ) ^ prob.rcO := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) prob.rcO_pos
  linarith

/-- Equivalence between $R_{\mathrm{c},\mathrm{I}} \le \log_2(1 + \gamma_{\mathrm{I}})$ and
$2^{R_{\mathrm{c},\mathrm{I}}} - 1 \le \gamma_{\mathrm{I}}$ for nonnegative powers. -/
theorem rcI_le_channelCapacity_sinrI_iff (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (hE : Fin N → ℂ) {pI pO : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    prob.rcI ≤ channelCapacity (sinrI (prob.legChannel hE) S w order pI pO) ↔
      (2 : ℝ) ^ prob.rcI - 1 ≤ sinrI (prob.legChannel hE) S w order pI pO := by
  have hnn := sinrI_nonneg (prob.legChannel hE) S w order hpI hpO
  exact le_channelCapacity_iff (by linarith)

/-- Equivalence between $R_{\mathrm{c},\mathrm{O}} \le \log_2(1 + \gamma_{\mathrm{O}})$ and
$2^{R_{\mathrm{c},\mathrm{O}}} - 1 \le \gamma_{\mathrm{O}}$ for nonnegative powers. -/
theorem rcO_le_channelCapacity_sinrO_iff (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (hE : Fin N → ℂ) {pI pO : ℝ}
    (hpI : 0 ≤ pI) (hpO : 0 ≤ pO) :
    prob.rcO ≤ channelCapacity (sinrO (prob.legChannel hE) S w order pI pO) ↔
      (2 : ℝ) ^ prob.rcO - 1 ≤ sinrO (prob.legChannel hE) S w order pI pO := by
  have hnn := sinrO_nonneg (prob.legChannel hE) S w order hpI hpO
  exact le_channelCapacity_iff (by linarith)

/-- Conservative linear SIC ordering constraint in terms of lower and upper gain slack bounds. -/
def IsSlackSicFeasible (order : SicOrder) (pI pO tLowI tUpI tLowO tUpO : ℝ) : Prop :=
  match order with
  | .indoorFirst => pO * tUpO ≤ pI * tLowI
  | .outdoorFirst => pI * tUpI ≤ pO * tLowO

/-- Definitional unfolding of `IsSlackSicFeasible`. -/
theorem isSlackSicFeasible_def (order : SicOrder) (pI pO tLowI tUpI tLowO tUpO : ℝ) :
    IsSlackSicFeasible order pI pO tLowI tUpI tLowO tUpO =
      match order with
      | .indoorFirst => pO * tUpO ≤ pI * tLowI
      | .outdoorFirst => pI * tUpI ≤ pO * tLowO := by rfl

/-- Repaired linear conservative codeword-rate constraint in terms of gain slack bounds using the
exact codeword thresholds $2^{R_{\mathrm{c},\mathrm{I}}} - 1$ and
$2^{R_{\mathrm{c},\mathrm{O}}} - 1$. -/
def IsSlackRateFeasible (prob : StatCsiProblem M N) (order : SicOrder)
    (pI pO tLowI tUpI tLowO tUpO : ℝ) : Prop :=
  match order with
  | .indoorFirst =>
      (pO * tUpO + prob.noiseVar) * ((2 : ℝ) ^ prob.rcI - 1) ≤ pI * tLowI ∧
        (2 : ℝ) ^ prob.rcO - 1 ≤ (pO * tLowO) / prob.noiseVar
  | .outdoorFirst =>
      (2 : ℝ) ^ prob.rcI - 1 ≤ (pI * tLowI) / prob.noiseVar ∧
        (pI * tUpI + prob.noiseVar) * ((2 : ℝ) ^ prob.rcO - 1) ≤ pO * tLowO

/-- Definitional unfolding of `IsSlackRateFeasible`. -/
theorem isSlackRateFeasible_def (prob : StatCsiProblem M N) (order : SicOrder)
    (pI pO tLowI tUpI tLowO tUpO : ℝ) :
    IsSlackRateFeasible prob order pI pO tLowI tUpI tLowO tUpO =
      match order with
      | .indoorFirst =>
          (pO * tUpO + prob.noiseVar) * ((2 : ℝ) ^ prob.rcI - 1) ≤ pI * tLowI ∧
            (2 : ℝ) ^ prob.rcO - 1 ≤ (pO * tLowO) / prob.noiseVar
      | .outdoorFirst =>
          (2 : ℝ) ^ prob.rcI - 1 ≤ (pI * tLowI) / prob.noiseVar ∧
            (pI * tUpI + prob.noiseVar) * ((2 : ℝ) ^ prob.rcO - 1) ≤ pO * tLowO := by rfl

/-- Conservative soundness: lower and upper gain slack bounds satisfying `IsSlackSicFeasible` and
`IsSlackRateFeasible` imply `IsSicFeasible` and both constant codeword rate constraints. -/
theorem slack_constraints_imply_rate_and_sic (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (hE : Fin N → ℂ)
    {pI pO tLowI tUpI tLowO tUpO : ℝ} (hpI : 0 ≤ pI) (hpO : 0 ≤ pO)
    (htLowI : tLowI ≤ legGainI (prob.legChannel hE) S w)
    (htUpI : legGainI (prob.legChannel hE) S w ≤ tUpI)
    (htLowO : tLowO ≤ legGainO (prob.legChannel hE) S w)
    (htUpO : legGainO (prob.legChannel hE) S w ≤ tUpO)
    (hsic : IsSlackSicFeasible order pI pO tLowI tUpI tLowO tUpO)
    (hrate : IsSlackRateFeasible prob order pI pO tLowI tUpI tLowO tUpO) :
    IsSicFeasible (prob.legChannel hE) S w order pI pO ∧
      prob.rcI ≤ channelCapacity (sinrI (prob.legChannel hE) S w order pI pO) ∧
      prob.rcO ≤ channelCapacity (sinrO (prob.legChannel hE) S w order pI pO) := by
  rw [rcI_le_channelCapacity_sinrI_iff prob S w order hE hpI hpO,
    rcO_le_channelCapacity_sinrO_iff prob S w order hE hpI hpO]
  have hthI := (two_rpow_rcI_sub_one_pos prob).le
  have hthO := (two_rpow_rcO_sub_one_pos prob).le
  cases order with
  | indoorFirst =>
    rw [isSlackSicFeasible_def] at hsic; rw [isSlackRateFeasible_def] at hrate
    refine ⟨?_, ?_, ?_⟩
    · rw [isSicFeasible_indoorFirst]
      nlinarith [mul_le_mul_of_nonneg_left htUpO hpO, mul_le_mul_of_nonneg_left htLowI hpI]
    · rw [sinrI_indoorFirst, StatCsiProblem.legChannel_noiseVar,
        le_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg hpO (legGainO_nonneg _ _ _))
          prob.noiseVar_pos), mul_comm]
      have h1 : (pO * legGainO (prob.legChannel hE) S w + prob.noiseVar) *
          ((2 : ℝ) ^ prob.rcI - 1) ≤ (pO * tUpO + prob.noiseVar) * ((2 : ℝ) ^ prob.rcI - 1) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hthI
      nlinarith [hrate.1]
    · rw [sinrO_indoorFirst, StatCsiProblem.legChannel_noiseVar]
      exact hrate.2.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htLowO hpO) prob.noiseVar_pos.le)
  | outdoorFirst =>
    rw [isSlackSicFeasible_def] at hsic; rw [isSlackRateFeasible_def] at hrate
    refine ⟨?_, ?_, ?_⟩
    · rw [isSicFeasible_outdoorFirst]
      nlinarith [mul_le_mul_of_nonneg_left htUpI hpI, mul_le_mul_of_nonneg_left htLowO hpO]
    · rw [sinrI_outdoorFirst, StatCsiProblem.legChannel_noiseVar]
      exact hrate.1.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left htLowI hpI) prob.noiseVar_pos.le)
    · rw [sinrO_outdoorFirst, StatCsiProblem.legChannel_noiseVar,
        le_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg hpI (legGainI_nonneg _ _ _))
          prob.noiseVar_pos), mul_comm]
      have h1 : (pI * legGainI (prob.legChannel hE) S w + prob.noiseVar) *
          ((2 : ℝ) ^ prob.rcO - 1) ≤ (pI * tUpI + prob.noiseVar) * ((2 : ℝ) ^ prob.rcO - 1) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hthO
      nlinarith [hrate.2]

/-- Full statistical-CSI feasibility deduced from power budgets and conservative linear slack
constraints. -/
theorem isStatCsiFeasible_of_slack_constraints (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder)
    {pI pO tLowI tUpI tLowO tUpO : ℝ} (hpI : 0 ≤ pI) (hpIMax : pI ≤ prob.pIMax)
    (hpO : 0 ≤ pO) (hpOMax : pO ≤ prob.pOMax)
    (htLowI : tLowI ≤ legGainI (prob.legChannel 0) S w)
    (htUpI : legGainI (prob.legChannel 0) S w ≤ tUpI)
    (htLowO : tLowO ≤ legGainO (prob.legChannel 0) S w)
    (htUpO : legGainO (prob.legChannel 0) S w ≤ tUpO)
    (hsic : IsSlackSicFeasible order pI pO tLowI tUpI tLowO tUpO)
    (hrate : IsSlackRateFeasible prob order pI pO tLowI tUpI tLowO tUpO) :
    IsStatCsiFeasible prob order ⟨pI, pO, S, w⟩ := by
  rcases slack_constraints_imply_rate_and_sic prob S w order 0 hpI hpO htLowI htUpI htLowO htUpO
    hsic hrate with ⟨h1, h2, h3⟩
  rw [isStatCsiFeasible_def]
  exact ⟨hpI, hpIMax, hpO, hpOMax, h1, h2, h3⟩

end BeamformingSubproblem

/-! ### Fixed-beamforming power subproblem, literal counterexample, and closed-form optimum -/

section PowerSubproblem

variable {M N : ℕ}

/-- Fixed-beamforming statistical-CSI transmit power feasibility predicate. -/
def IsStatPowerFeasible (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) : Prop :=
  IsStatCsiFeasible prob order ⟨pI, pO, S, w⟩

/-- Definitional unfolding of `IsStatPowerFeasible`. -/
theorem isStatPowerFeasible_def (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) (pI pO : ℝ) :
    IsStatPowerFeasible prob S w order pI pO =
      IsStatCsiFeasible prob order ⟨pI, pO, S, w⟩ := by rfl

/-- Literal transmit power formula printed with the rate-difference exponent
$2^{R_{\mathrm{c},\rho} - R_{\mathrm{s},\rho}} - 1$. -/
def literalEq40Power (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) : ℝ × ℝ :=
  let zI := legGainI (prob.legChannel 0) S w
  let zO := legGainO (prob.legChannel 0) S w
  let thI := (2 : ℝ) ^ (prob.rcI - prob.rsI) - 1
  let thO := (2 : ℝ) ^ (prob.rcO - prob.rsO) - 1
  match order with
  | .indoorFirst =>
      let pO := (prob.noiseVar * thO) / zO
      let pI := max (((pO * zO + prob.noiseVar) * thI) / zI) ((pO * zO) / zI)
      (pI, pO)
  | .outdoorFirst =>
      let pI := (prob.noiseVar * thI) / zI
      let pO := max (((pI * zI + prob.noiseVar) * thO) / zO) ((pI * zI) / zO)
      (pI, pO)

/-- Definitional unfolding of `literalEq40Power`. -/
theorem literalEq40Power_def (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) :
    literalEq40Power prob S w order =
      let zI := legGainI (prob.legChannel 0) S w
      let zO := legGainO (prob.legChannel 0) S w
      let thI := (2 : ℝ) ^ (prob.rcI - prob.rsI) - 1
      let thO := (2 : ℝ) ^ (prob.rcO - prob.rsO) - 1
      match order with
      | .indoorFirst =>
          let pO := (prob.noiseVar * thO) / zO
          let pI := max (((pO * zO + prob.noiseVar) * thI) / zI) ((pO * zO) / zI)
          (pI, pO)
      | .outdoorFirst =>
          let pI := (prob.noiseVar * thI) / zI
          let pO := max (((pI * zI + prob.noiseVar) * thO) / zO) ((pI * zI) / zO)
          (pI, pO) := by rfl

private lemma sampleStatPowerFeasible_one_one :
    IsStatPowerFeasible sampleStatProblem sampleSurface sampleBeamformer .indoorFirst 1 1 := by
  rw [isStatPowerFeasible_def]
  have heq : (⟨1, 1, sampleSurface, sampleBeamformer⟩ : FullCsiCandidate 2 2) = sampleCandidate :=
    FullCsiCandidate.ext (by simp) (by simp) (by simp) (by simp)
  rw [heq]
  exact sampleCandidate_isStatCsiFeasible

/-- On the feasible `sampleStatProblem` instance, the literal
$2^{R_{\mathrm{c},\rho} - R_{\mathrm{s},\rho}} - 1$ formula produces an outdoor capacity of
$1 < 2 = R_{\mathrm{c},\mathrm{O}}$ and is therefore infeasible. -/
theorem literalEq40Power_not_feasible_sampleStatProblem :
    (∃ pI pO, IsStatPowerFeasible sampleStatProblem sampleSurface sampleBeamformer
      .indoorFirst pI pO) ∧
    ¬ IsStatPowerFeasible sampleStatProblem sampleSurface sampleBeamformer .indoorFirst
        (literalEq40Power sampleStatProblem sampleSurface sampleBeamformer .indoorFirst).1
        (literalEq40Power sampleStatProblem sampleSurface sampleBeamformer .indoorFirst).2 := by
  refine ⟨⟨1, 1, sampleStatPowerFeasible_one_one⟩, fun hfeas ↦ ?_⟩
  rw [isStatPowerFeasible_def, isStatCsiFeasible_def] at hfeas
  have hrcO := hfeas.2.2.2.2.2.2
  have hpO_lit : (literalEq40Power sampleStatProblem sampleSurface sampleBeamformer
      .indoorFirst).2 = 25 / 169 := by
    rw [literalEq40Power_def]
    simp only [sampleStatProblem_noiseVar, sampleStatProblem_rcO, sampleStatProblem_rsO,
      sampleStatProblem_legGainO]
    norm_num
  rw [sinrO_indoorFirst, hpO_lit, sampleStatProblem_legGainO, StatCsiProblem.legChannel_noiseVar,
    sampleStatProblem_noiseVar, sampleStatProblem_rcO] at hrcO
  have hcap : channelCapacity ((25 / 169 : ℝ) * (169 / 25) / 1) = 1 := by
    rw [show ((25 / 169 : ℝ) * (169 / 25) / 1) = 1 by norm_num, channelCapacity_def,
      show (1 : ℝ) + 1 = 2 by norm_num, Real.logb_self_eq_one (by norm_num)]
  linarith

/-- Closed-form optimal transmit power policy $(P_{\mathrm{I}}^*, P_{\mathrm{O}}^*)$ for the
fixed-beamforming statistical-CSI power subproblem using the repaired codeword thresholds
$2^{R_{\mathrm{c},\mathrm{I}}} - 1$ and $2^{R_{\mathrm{c},\mathrm{O}}} - 1$. -/
def statOptimalPowerPolicy (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) : ℝ × ℝ :=
  let zI := legGainI (prob.legChannel 0) S w
  let zO := legGainO (prob.legChannel 0) S w
  let thI := (2 : ℝ) ^ prob.rcI - 1
  let thO := (2 : ℝ) ^ prob.rcO - 1
  match order with
  | .indoorFirst =>
      let pO := (prob.noiseVar * thO) / zO
      let pI := max (((pO * zO + prob.noiseVar) * thI) / zI) ((pO * zO) / zI)
      (pI, pO)
  | .outdoorFirst =>
      let pI := (prob.noiseVar * thI) / zI
      let pO := max (((pI * zI + prob.noiseVar) * thO) / zO) ((pI * zI) / zO)
      (pI, pO)

/-- Definitional unfolding of `statOptimalPowerPolicy`. -/
theorem statOptimalPowerPolicy_def (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) :
    statOptimalPowerPolicy prob S w order =
      let zI := legGainI (prob.legChannel 0) S w
      let zO := legGainO (prob.legChannel 0) S w
      let thI := (2 : ℝ) ^ prob.rcI - 1
      let thO := (2 : ℝ) ^ prob.rcO - 1
      match order with
      | .indoorFirst =>
          let pO := (prob.noiseVar * thO) / zO
          let pI := max (((pO * zO + prob.noiseVar) * thI) / zI) ((pO * zO) / zI)
          (pI, pO)
      | .outdoorFirst =>
          let pI := (prob.noiseVar * thI) / zI
          let pO := max (((pI * zI + prob.noiseVar) * thO) / zO) ((pI * zI) / zO)
          (pI, pO) := by rfl

/-- Unified coupled representation of `statOptimalPowerPolicy` in terms of `order.uI` and
`order.uO`. -/
theorem statOptimalPowerPolicy_coupled_eq (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder) :
    let zI := legGainI (prob.legChannel 0) S w
    let zO := legGainO (prob.legChannel 0) S w
    let thI := (2 : ℝ) ^ prob.rcI - 1
    let thO := (2 : ℝ) ^ prob.rcO - 1
    let pStar := statOptimalPowerPolicy prob S w order
    pStar.1 = order.uI * max (((pStar.2 * zO + prob.noiseVar) * thI) / zI) ((pStar.2 * zO) / zI) +
        order.uO * ((prob.noiseVar * thI) / zI) ∧
      pStar.2 = order.uO * max (((pStar.1 * zI + prob.noiseVar) * thO) / zO) ((pStar.1 * zI) / zO) +
        order.uI * ((prob.noiseVar * thO) / zO) := by
  cases order <;> simp [statOptimalPowerPolicy_def]

private lemma coupled_power_opt_step {σ zA zB thA thB pA pB : ℝ}
    (hσ : 0 < σ) (hzA : 0 < zA) (hzB : 0 < zB) (hthA : 0 < thA) (hthB : 0 < thB)
    (hpB0 : 0 ≤ pB) (hsic : pB * zB ≤ pA * zA)
    (hrA : thA ≤ (pA * zA) / (pB * zB + σ)) (hrB : thB ≤ (pB * zB) / σ) :
    let pBStar := (σ * thB) / zB
    let pAStar := max (((pBStar * zB + σ) * thA) / zA) ((pBStar * zB) / zA)
    pAStar ≤ pA ∧ pBStar ≤ pB ∧ 0 ≤ pAStar ∧ 0 ≤ pBStar ∧
      pBStar * zB ≤ pAStar * zA ∧
      thA ≤ (pAStar * zA) / (pBStar * zB + σ) ∧ thB ≤ (pBStar * zB) / σ := by
  dsimp only
  set pBStar := (σ * thB) / zB
  set pAStar := max (((pBStar * zB + σ) * thA) / zA) ((pBStar * zB) / zA)
  have hpB_le : pBStar ≤ pB := by
    rw [div_le_iff₀ hzB, mul_comm σ]
    exact (le_div_iff₀ hσ).mp hrB
  have hpA_le : pAStar ≤ pA := by
    refine max_le ?_ ?_
    · rw [div_le_iff₀ hzA]
      have hden : 0 < pB * zB + σ := add_pos_of_nonneg_of_pos (mul_nonneg hpB0 hzB.le) hσ
      have h1 : (pBStar * zB + σ) * thA ≤ (pB * zB + σ) * thA :=
        mul_le_mul_of_nonneg_right (by nlinarith) hthA.le
      nlinarith [(le_div_iff₀ hden).mp hrA]
    · rw [div_le_iff₀ hzA]; nlinarith
  have hpBStar_nn : 0 ≤ pBStar := div_nonneg (mul_nonneg hσ.le hthB.le) hzB.le
  have hmaxR : (pBStar * zB) / zA ≤ pAStar := le_max_right _ _
  have hmaxL : ((pBStar * zB + σ) * thA) / zA ≤ pAStar := le_max_left _ _
  have hpAStar_nn : 0 ≤ pAStar := (div_nonneg (mul_nonneg hpBStar_nn hzB.le) hzA.le).trans hmaxR
  have hsic' : pBStar * zB ≤ pAStar * zA := (div_le_iff₀ hzA).mp hmaxR
  have hrA' : thA ≤ (pAStar * zA) / (pBStar * zB + σ) := by
    rw [le_div_iff₀ (add_pos_of_nonneg_of_pos (mul_nonneg hpBStar_nn hzB.le) hσ), mul_comm]
    exact (div_le_iff₀ hzA).mp hmaxL
  have hrB' : thB ≤ (pBStar * zB) / σ := by
    have heq : (pBStar * zB) / σ = thB := by
      simp only [pBStar]; have := hzB.ne'; have := hσ.ne'; field_simp
    linarith
  exact ⟨hpA_le, hpB_le, hpAStar_nn, hpBStar_nn, hsic', hrA', hrB'⟩

private lemma statOptimalPowerPolicy_le_of_feasible (prob : StatCsiProblem M N)
    (S : StarRisSurface N) (w : ReceiveBeamformer M) (order : SicOrder)
    {pI pO : ℝ} (h : IsStatPowerFeasible prob S w order pI pO) :
    (statOptimalPowerPolicy prob S w order).1 ≤ pI ∧
      (statOptimalPowerPolicy prob S w order).2 ≤ pO := by
  rcases h.pos_powers_and_weights with ⟨_, _, hzI, hzO, _, _⟩
  rw [isStatPowerFeasible_def, isStatCsiFeasible_def] at h
  rcases h with ⟨hpI0, _, hpO0, _, hsic, hrcI, hrcO⟩
  rw [rcI_le_channelCapacity_sinrI_iff prob S w order 0 hpI0 hpO0] at hrcI
  rw [rcO_le_channelCapacity_sinrO_iff prob S w order 0 hpI0 hpO0] at hrcO
  cases order with
  | indoorFirst =>
    rw [statOptimalPowerPolicy_def]; dsimp only at hzI hzO hsic hrcI hrcO ⊢
    rw [isSicFeasible_indoorFirst] at hsic
    rw [sinrI_indoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcI
    rw [sinrO_indoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcO
    have hstep := coupled_power_opt_step prob.noiseVar_pos hzI hzO
      (two_rpow_rcI_sub_one_pos prob) (two_rpow_rcO_sub_one_pos prob) hpO0 hsic hrcI hrcO
    exact ⟨hstep.1, hstep.2.1⟩
  | outdoorFirst =>
    rw [statOptimalPowerPolicy_def]; dsimp only at hzI hzO hsic hrcI hrcO ⊢
    rw [isSicFeasible_outdoorFirst] at hsic
    rw [sinrI_outdoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcI
    rw [sinrO_outdoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcO
    have hstep := coupled_power_opt_step prob.noiseVar_pos hzO hzI
      (two_rpow_rcO_sub_one_pos prob) (two_rpow_rcI_sub_one_pos prob) hpI0 hsic hrcO hrcI
    exact ⟨hstep.2.1, hstep.1⟩

/-- Feasibility, componentwise minimality, and global optimality of `statOptimalPowerPolicy` for
both the surrogate objective $\max(\varsigma_{\mathrm{I}}, \varsigma_{\mathrm{O}})$ and the exact
worst-case secrecy outage probability `prob.maxSop` under any eavesdropper law. -/
theorem statOptimalPowerPolicy_isOptimal (prob : StatCsiProblem M N) (S : StarRisSurface N)
    (w : ReceiveBeamformer M) (order : SicOrder)
    (hfeas : ∃ pI pO, IsStatPowerFeasible prob S w order pI pO) :
    let pStar := statOptimalPowerPolicy prob S w order
    IsStatPowerFeasible prob S w order pStar.1 pStar.2 ∧
      (∀ pI pO, IsStatPowerFeasible prob S w order pI pO → pStar.1 ≤ pI ∧ pStar.2 ≤ pO) ∧
      (∀ pI pO, IsStatPowerFeasible prob S w order pI pO →
        max (sopSurrogateI prob S pStar.1) (sopSurrogateO prob S pStar.2) ≤
            max (sopSurrogateI prob S pI) (sopSurrogateO prob S pO) ∧
          prob.maxSop S pStar.1 pStar.2 ≤ prob.maxSop S pI pO) := by
  dsimp only
  rcases hfeas with ⟨pI₀, pO₀, hfeas₀⟩
  rcases hfeas₀.pos_powers_and_weights with ⟨_, _, hzI, hzO, _, _⟩
  have hpStar_feas : IsStatPowerFeasible prob S w order
      (statOptimalPowerPolicy prob S w order).1 (statOptimalPowerPolicy prob S w order).2 := by
    rw [isStatPowerFeasible_def, isStatCsiFeasible_def] at hfeas₀ ⊢
    rcases hfeas₀ with ⟨hpI0, hpIMax, hpO0, hpOMax, hsic, hrcI, hrcO⟩
    rw [rcI_le_channelCapacity_sinrI_iff prob S w order 0 hpI0 hpO0] at hrcI
    rw [rcO_le_channelCapacity_sinrO_iff prob S w order 0 hpI0 hpO0] at hrcO
    cases order with
    | indoorFirst =>
      rw [statOptimalPowerPolicy_def]
      dsimp only at hzI hzO hpI0 hpIMax hpO0 hpOMax hsic hrcI hrcO ⊢
      rw [isSicFeasible_indoorFirst] at hsic ⊢
      rw [sinrI_indoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcI
      rw [sinrO_indoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcO
      rcases coupled_power_opt_step prob.noiseVar_pos hzI hzO
        (two_rpow_rcI_sub_one_pos prob) (two_rpow_rcO_sub_one_pos prob) hpO0 hsic hrcI hrcO with
        ⟨hleI, hleO, hnnI, hnnO, hsic', hrI', hrO'⟩
      refine ⟨hnnI, hleI.trans hpIMax, hnnO, hleO.trans hpOMax, hsic', ?_, ?_⟩
      · rwa [rcI_le_channelCapacity_sinrI_iff prob S w .indoorFirst 0 hnnI hnnO,
          sinrI_indoorFirst, StatCsiProblem.legChannel_noiseVar]
      · rwa [rcO_le_channelCapacity_sinrO_iff prob S w .indoorFirst 0 hnnI hnnO,
          sinrO_indoorFirst, StatCsiProblem.legChannel_noiseVar]
    | outdoorFirst =>
      rw [statOptimalPowerPolicy_def]
      dsimp only at hzI hzO hpI0 hpIMax hpO0 hpOMax hsic hrcI hrcO ⊢
      rw [isSicFeasible_outdoorFirst] at hsic ⊢
      rw [sinrI_outdoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcI
      rw [sinrO_outdoorFirst, StatCsiProblem.legChannel_noiseVar] at hrcO
      rcases coupled_power_opt_step prob.noiseVar_pos hzO hzI
        (two_rpow_rcO_sub_one_pos prob) (two_rpow_rcI_sub_one_pos prob) hpI0 hsic hrcO hrcI with
        ⟨hleO, hleI, hnnO, hnnI, hsic', hrO', hrI'⟩
      refine ⟨hnnI, hleI.trans hpIMax, hnnO, hleO.trans hpOMax, hsic', ?_, ?_⟩
      · rwa [rcI_le_channelCapacity_sinrI_iff prob S w .outdoorFirst 0 hnnI hnnO,
          sinrI_outdoorFirst, StatCsiProblem.legChannel_noiseVar]
      · rwa [rcO_le_channelCapacity_sinrO_iff prob S w .outdoorFirst 0 hnnI hnnO,
          sinrO_outdoorFirst, StatCsiProblem.legChannel_noiseVar]
  have hmin : ∀ pI pO, IsStatPowerFeasible prob S w order pI pO →
      (statOptimalPowerPolicy prob S w order).1 ≤ pI ∧
        (statOptimalPowerPolicy prob S w order).2 ≤ pO :=
    fun _ _ h ↦ statOptimalPowerPolicy_le_of_feasible prob S w order h
  refine ⟨hpStar_feas, hmin, fun pI pO h ↦ ?_⟩
  rcases hmin pI pO h with ⟨hleI, hleO⟩
  have hf := hpStar_feas
  rw [isStatPowerFeasible_def, isStatCsiFeasible_def] at hf
  exact ⟨max_le_max (sopSurrogateI_mono prob S hleI) (sopSurrogateO_mono prob S hleO),
    prob.maxSop_mono S hf.1 hf.2.2.1 hleI hleO⟩

end PowerSubproblem

/-! ### Extended AHB iteration convergence and concrete sample-network instantiations -/

/-- Alternating sequence of beamforming and closed-form power updates for the extended AHB
statistical-CSI SOP minimization algorithm. -/
structure ExtendedAhbSequence {M N : ℕ} (prob : StatCsiProblem M N) (order : SicOrder) where
  /-- STAR-RIS passive beamforming trajectory $n \mapsto \bm{\Theta}(n)$. -/
  surface : ℕ → StarRisSurface N
  /-- Base-station receive beamforming trajectory $n \mapsto \mathbf{w}(n)$. -/
  beamformer : ℕ → ReceiveBeamformer M
  /-- Indoor transmit power trajectory $n \mapsto P_{\mathrm{I}}(n)$. -/
  pI : ℕ → ℝ
  /-- Outdoor transmit power trajectory $n \mapsto P_{\mathrm{O}}(n)$. -/
  pO : ℕ → ℝ
  /-- Initial statistical-CSI feasibility at iteration $0$. -/
  init_feasible : IsStatPowerFeasible prob (surface 0) (beamformer 0) order (pI 0) (pO 0)
  /-- Feasibility of each updated beamforming pair $(S(n+1), w(n+1))$ at fixed power
  $(P_{\mathrm{I}}(n), P_{\mathrm{O}}(n))$. -/
  beamforming_feasible : ∀ n,
    IsStatPowerFeasible prob (surface (n + 1)) (beamformer (n + 1)) order (pI n) (pO n)
  /-- Non-increase of worst-case SOP across each beamforming update step at fixed transmit
  powers. -/
  beamforming_maxSop_le : ∀ n,
    prob.maxSop (surface (n + 1)) (pI n) (pO n) ≤ prob.maxSop (surface n) (pI n) (pO n)
  /-- Closed-form transmit power update rule $(P_{\mathrm{I}}(n+1), P_{\mathrm{O}}(n+1)) =
  (P_{\mathrm{I}}^*, P_{\mathrm{O}}^*)$ at $(S(n+1), w(n+1))$. -/
  power_update : ∀ n, (pI (n + 1), pO (n + 1)) =
    statOptimalPowerPolicy prob (surface (n + 1)) (beamformer (n + 1)) order

namespace ExtendedAhbSequence

section Convergence

variable {M N : ℕ} {prob : StatCsiProblem M N} {order : SicOrder}

/-- Worst-case SOP value $P_{\mathrm{SOP},\max}(n)$ along an `ExtendedAhbSequence`. -/
def sop (seq : ExtendedAhbSequence prob order) (n : ℕ) : ℝ :=
  prob.maxSop (seq.surface n) (seq.pI n) (seq.pO n)

/-- Definitional unfolding of `ExtendedAhbSequence.sop`. -/
theorem sop_def (seq : ExtendedAhbSequence prob order) (n : ℕ) :
    seq.sop n = prob.maxSop (seq.surface n) (seq.pI n) (seq.pO n) := by rfl

/-- Unconditional statistical-CSI feasibility of every iterate $(S(n), w(n), P_{\mathrm{I}}(n),
P_{\mathrm{O}}(n))$. -/
theorem iterate_feasible (seq : ExtendedAhbSequence prob order) :
    ∀ n, IsStatPowerFeasible prob (seq.surface n) (seq.beamformer n) order (seq.pI n) (seq.pO n)
  | 0 => seq.init_feasible
  | n + 1 => by
      have hopt := statOptimalPowerPolicy_isOptimal prob (seq.surface (n + 1))
        (seq.beamformer (n + 1)) order ⟨seq.pI n, seq.pO n, seq.beamforming_feasible n⟩
      have h1 : seq.pI (n + 1) =
          (statOptimalPowerPolicy prob (seq.surface (n + 1)) (seq.beamformer (n + 1)) order).1 :=
        congrArg Prod.fst (seq.power_update n)
      have h2 : seq.pO (n + 1) =
          (statOptimalPowerPolicy prob (seq.surface (n + 1)) (seq.beamformer (n + 1)) order).2 :=
        congrArg Prod.snd (seq.power_update n)
      rw [h1, h2]
      exact hopt.1

/-- Unconditional non-increase of `prob.maxSop` across the closed-form power update step. -/
theorem power_step_maxSop_le (seq : ExtendedAhbSequence prob order) (n : ℕ) :
    prob.maxSop (seq.surface (n + 1)) (seq.pI (n + 1)) (seq.pO (n + 1)) ≤
      prob.maxSop (seq.surface (n + 1)) (seq.pI n) (seq.pO n) := by
  have hopt := statOptimalPowerPolicy_isOptimal prob (seq.surface (n + 1))
    (seq.beamformer (n + 1)) order ⟨seq.pI n, seq.pO n, seq.beamforming_feasible n⟩
  have h1 : seq.pI (n + 1) =
      (statOptimalPowerPolicy prob (seq.surface (n + 1)) (seq.beamformer (n + 1)) order).1 :=
    congrArg Prod.fst (seq.power_update n)
  have h2 : seq.pO (n + 1) =
      (statOptimalPowerPolicy prob (seq.surface (n + 1)) (seq.beamformer (n + 1)) order).2 :=
    congrArg Prod.snd (seq.power_update n)
  rw [h1, h2]
  exact (hopt.2.2 (seq.pI n) (seq.pO n) (seq.beamforming_feasible n)).2

/-- Antitonicity (monotonic non-increase) of `seq.sop`. -/
theorem sop_antitone (seq : ExtendedAhbSequence prob order) : Antitone seq.sop := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  rw [sop_def, sop_def]
  exact (seq.power_step_maxSop_le n).trans (seq.beamforming_maxSop_le n)

/-- Every iterate's worst-case SOP lies in $[0, 1]$. -/
theorem sop_mem_Icc (seq : ExtendedAhbSequence prob order) (n : ℕ) :
    seq.sop n ∈ Set.Icc 0 1 := by
  rw [sop_def]
  exact ⟨prob.maxSop_nonneg _ _ _, prob.maxSop_le_one _ _ _⟩

/-- Convergence of `seq.sop` to a finite limit $L \in [0, \mathrm{sop}(0)]$. -/
theorem exists_tendsto_sop (seq : ExtendedAhbSequence prob order) :
    ∃ L ∈ Set.Icc 0 (seq.sop 0), Filter.Tendsto seq.sop Filter.atTop (nhds L) := by
  have hbdd : BddBelow (Set.range seq.sop) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (seq.sop_mem_Icc n).1
  refine ⟨⨅ n, seq.sop n, ⟨le_ciInf fun n ↦ (seq.sop_mem_Icc n).1, ciInf_le hbdd 0⟩, ?_⟩
  exact tendsto_atTop_ciInf seq.sop_antitone hbdd

/-- Finite-step satisfaction of the stopping criterion $|\mathrm{sop}(n) - \mathrm{sop}(n-1)| \le
\varepsilon$ for every accuracy threshold $\varepsilon > 0$. -/
theorem exists_stopping_step (seq : ExtendedAhbSequence prob order) {ε : ℝ} (hε : 0 < ε) :
    ∃ n ≥ 1, |seq.sop n - seq.sop (n - 1)| ≤ ε := by
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hKε : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
  by_contra hnot
  push Not at hnot
  have hstep : ∀ k : ℕ, ε < seq.sop k - seq.sop (k + 1) := by
    intro k
    have hk := hnot (k + 1) (Nat.succ_pos k)
    have hle : seq.sop (k + 1) ≤ seq.sop k := seq.sop_antitone (Nat.le_succ k)
    rwa [Nat.add_sub_cancel, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at hk
  have hsum_ge : (K : ℝ) * ε ≤ ∑ k ∈ Finset.range K, (seq.sop k - seq.sop (k + 1)) := by
    calc
      (K : ℝ) * ε = ∑ _k ∈ Finset.range K, ε := by simp
      _ ≤ ∑ k ∈ Finset.range K, (seq.sop k - seq.sop (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ (hstep k).le
  have htelesc : (∑ k ∈ Finset.range K, (seq.sop k - seq.sop (k + 1))) =
      seq.sop 0 - seq.sop K := Finset.sum_range_sub' seq.sop K
  linarith [(seq.sop_mem_Icc 0).2, (seq.sop_mem_Icc K).1]

end Convergence

end ExtendedAhbSequence

/-! ### Concrete instantiations on `sampleStatProblem` -/

private lemma sampleStatProblem_fadingWeights :
    fadingWeightI sampleSurface sampleStatProblem.hTildeI = 2 ∧
      fadingWeightO sampleSurface sampleStatProblem.hTildeO = 2 := by
  rw [fadingWeightI_def, fadingWeightO_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [sampleSurface_betaT, sampleSurface_betaR, sampleStatProblem_hTildeI,
    sampleStatProblem_hTildeO, sampleChannel_hI, sampleChannel_hO, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_neg, norm_mul, Complex.norm_I, mul_one]
  norm_num

/-- Exact closed-form SOP evaluation $P_{\mathrm{SOP},\mathrm{I}} = P_{\mathrm{SOP},\mathrm{O}} =
e^{-1/2}$ for `sampleCandidate` on `sampleStatProblem`. -/
theorem sampleStatProblem_sop_eq_exp :
    sampleStatProblem.sopI sampleSurface sampleCandidate.pI = Real.exp (-1 / 2) ∧
      sampleStatProblem.sopO sampleSurface sampleCandidate.pO = Real.exp (-1 / 2) := by
  rcases sampleCandidate_isStatCsiFeasible.sopI_and_sopO_eq_exp sampleStatProblem_eveMeasure with
    ⟨hI, hO⟩
  rcases sampleStatProblem_fadingWeights with ⟨hwI, hwO⟩
  simp only [sampleCandidate_surface, sampleCandidate_pI, sampleCandidate_pO,
    sampleStatProblem_rcI, sampleStatProblem_rsI, sampleStatProblem_rcO, sampleStatProblem_rsO,
    sampleStatProblem_noiseVar, sampleStatProblem_pathLossE, sampleStatProblem_pathLossI,
    sampleStatProblem_pathLossO, hwI, hwO] at hI hO
  refine ⟨?_, ?_⟩
  · rw [sampleCandidate_pI, hI]; congr 1; norm_num
  · rw [sampleCandidate_pO, hO]; congr 1; norm_num

/-- Closed-form optimal power evaluation $(12 / 49, 75 / 169)$ and global SOP optimality on
`sampleStatProblem`, `sampleSurface`, and `sampleBeamformer`. -/
theorem sampleStatProblem_optimalPower_isOptimal :
    statOptimalPowerPolicy sampleStatProblem sampleSurface sampleBeamformer .indoorFirst =
        (12 / 49, 75 / 169) ∧
      IsStatPowerFeasible sampleStatProblem sampleSurface sampleBeamformer .indoorFirst
        (12 / 49) (75 / 169) ∧
      ∀ pI pO, IsStatPowerFeasible sampleStatProblem sampleSurface sampleBeamformer
          .indoorFirst pI pO →
        sampleStatProblem.maxSop sampleSurface (12 / 49) (75 / 169) ≤
          sampleStatProblem.maxSop sampleSurface pI pO := by
  have hval : statOptimalPowerPolicy sampleStatProblem sampleSurface sampleBeamformer
      .indoorFirst = (12 / 49, 75 / 169) := by
    rw [statOptimalPowerPolicy_def]
    simp only [sampleStatProblem_noiseVar, sampleStatProblem_rcI, sampleStatProblem_rcO,
      sampleStatProblem_legGainI, sampleStatProblem_legGainO]
    norm_num
  have hopt := statOptimalPowerPolicy_isOptimal sampleStatProblem sampleSurface sampleBeamformer
    .indoorFirst ⟨1, 1, sampleStatPowerFeasible_one_one⟩
  dsimp only at hopt
  rw [hval] at hopt
  exact ⟨hval, hopt.1, fun pI pO hf ↦ (hopt.2.2 pI pO hf).2⟩

/-- Concrete non-degenerate `ExtendedAhbSequence` on `sampleStatProblem` initialized at
`sampleCandidate` and updating to the closed-form optimal powers $(12 / 49, 75 / 169)$. -/
def sampleExtendedAhbSequence : ExtendedAhbSequence sampleStatProblem .indoorFirst where
  surface := fun _ ↦ sampleSurface
  beamformer := fun _ ↦ sampleBeamformer
  pI := fun
    | 0 => 1
    | _ + 1 => (statOptimalPowerPolicy sampleStatProblem sampleSurface sampleBeamformer
        .indoorFirst).1
  pO := fun
    | 0 => 1
    | _ + 1 => (statOptimalPowerPolicy sampleStatProblem sampleSurface sampleBeamformer
        .indoorFirst).2
  init_feasible := sampleStatPowerFeasible_one_one
  beamforming_feasible := fun
    | 0 => sampleStatPowerFeasible_one_one
    | _ + 1 => (statOptimalPowerPolicy_isOptimal sampleStatProblem sampleSurface sampleBeamformer
        .indoorFirst ⟨1, 1, sampleStatPowerFeasible_one_one⟩).1
  beamforming_maxSop_le := fun _ ↦ le_rfl
  power_update := fun _ ↦ rfl

/-! ### Penalty sign in the statistical-CSI beamforming subproblem `(38a)` -/

section Eq38PenaltySign

/-- Literal minimization objective printed in eq. `(38a)`,
$\max(\varsigma_{\mathrm{I}}, \varsigma_{\mathrm{O}}) - \tau (\varrho_{\mathrm{t}} +
\varrho_{\mathrm{r}})$. -/
def literalEq38Obj (sI sO τ ϱt ϱr : ℝ) : ℝ := max sI sO - τ * (ϱt + ϱr)

/-- Definitional unfolding of `literalEq38Obj`. -/
theorem literalEq38Obj_def (sI sO τ ϱt ϱr : ℝ) :
    literalEq38Obj sI sO τ ϱt ϱr = max sI sO - τ * (ϱt + ϱr) := by rfl

/-- Repaired minimization objective for eq. `(38a)`,
$\max(\varsigma_{\mathrm{I}}, \varsigma_{\mathrm{O}}) + \tau (\varrho_{\mathrm{t}} +
\varrho_{\mathrm{r}})$. -/
def repairedEq38Obj (sI sO τ ϱt ϱr : ℝ) : ℝ := max sI sO + τ * (ϱt + ϱr)

/-- Definitional unfolding of `repairedEq38Obj`. -/
theorem repairedEq38Obj_def (sI sO τ ϱt ϱr : ℝ) :
    repairedEq38Obj sI sO τ ϱt ϱr = max sI sO + τ * (ϱt + ϱr) := by rfl

/-- Unboundedness below of the literal `(38a)` minimization objective: for any $\tau > 0$, lower
bound $B$, and DC penalty floor $p$, there exist $\varrho_{\mathrm{t}}, \varrho_{\mathrm{r}} \ge
\max(0, p)$ with `literalEq38Obj sI sO τ ϱt ϱr < B`. -/
theorem literalEq38Obj_unbounded_below (sI sO : ℝ) {τ : ℝ} (hτ : 0 < τ) (p B : ℝ) :
    ∃ ϱt ϱr : ℝ, 0 ≤ ϱt ∧ 0 ≤ ϱr ∧ p ≤ ϱt ∧ p ≤ ϱr ∧
      literalEq38Obj sI sO τ ϱt ϱr < B := by
  let r : ℝ := max (max 0 p) ((max sI sO - B + 1) / (2 * τ))
  refine ⟨r, r, le_trans (le_max_left 0 p) (le_max_left _ _),
    le_trans (le_max_left 0 p) (le_max_left _ _),
    le_trans (le_max_right 0 p) (le_max_left _ _),
    le_trans (le_max_right 0 p) (le_max_left _ _), ?_⟩
  rw [literalEq38Obj_def]
  have hr : (max sI sO - B + 1) / (2 * τ) ≤ r := le_max_right _ _
  have hmul : max sI sO - B + 1 ≤ τ * (r + r) := by
    have h2 : (max sI sO - B + 1) / (2 * τ) * (2 * τ) = max sI sO - B + 1 :=
      div_mul_cancel₀ _ (by positivity)
    nlinarith
  linarith

/-- For nonnegative penalty weight $\tau \ge 0$ and nonnegative DC penalty slacks
$\varrho_{\mathrm{t}}, \varrho_{\mathrm{r}} \ge 0$, the repaired `(38a)` minimization objective
upper bounds $\max(\varsigma_{\mathrm{I}}, \varsigma_{\mathrm{O}})$. -/
theorem repairedEq38Obj_ge_of_nonneg (sI sO : ℝ) {τ ϱt ϱr : ℝ}
    (hτ : 0 ≤ τ) (hϱt : 0 ≤ ϱt) (hϱr : 0 ≤ ϱr) :
    max sI sO ≤ repairedEq38Obj sI sO τ ϱt ϱr := by
  rw [repairedEq38Obj_def]
  nlinarith

end Eq38PenaltySign

end Papers.arxiv_2111_02642

end
