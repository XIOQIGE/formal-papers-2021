module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Koppel, Amrit Singh Bedi, Bhargav
   Ganguly, Vaneet Aggarwal, "Convergence Rates of Average-Reward Multi-agent Reinforcement
   Learning via Randomized Linear Programming", arXiv:2110.12929,
   https://arxiv.org/abs/2110.12929. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Papers.arxiv_2110_12929.Consensus
public import Papers.arxiv_2110_12929.Formulation

/-!
# Randomized Multi-Agent Primal-Dual (RMAPD) Algorithm and Trajectory Law

Formalization of Algorithm 1 (RMAPD), its pathwise feasibility invariants, and its canonical
Ionescu–Tulcea trajectory probability space from Koppel, Bedi, Ganguly, and Aggarwal
(`arXiv:2110.12929`).

## Main declarations

* `Papers.arxiv_2110_12929.AgentStep`, `Papers.arxiv_2110_12929.shiftParam`,
  `Papers.arxiv_2110_12929.consensusVec`, `Papers.arxiv_2110_12929.dualGrad`,
  `Papers.arxiv_2110_12929.primalGrad`, `Papers.arxiv_2110_12929.mirrorAscentUnproj`,
  `Papers.arxiv_2110_12929.rmapdStep`, `Papers.arxiv_2110_12929.rmapdPrefixState`:
  single-step consensus, stochastic primal/dual gradients, mirror ascent, and value projection.
* `Papers.arxiv_2110_12929.rmapdOccupancy`, `Papers.arxiv_2110_12929.rmapdValue`,
  `Papers.arxiv_2110_12929.rmapdConsensusOccupancy`,
  `Papers.arxiv_2110_12929.rmapdConsensusValue`, `Papers.arxiv_2110_12929.rmapdDualGrad`,
  `Papers.arxiv_2110_12929.rmapdPrimalGrad`, `Papers.arxiv_2110_12929.rmapdMeanOccupancy`,
  `Papers.arxiv_2110_12929.rmapdMeanValue`, `Papers.arxiv_2110_12929.rmapdValueIncrement`,
  `Papers.arxiv_2110_12929.rmapdOccupancyIncrement`: trajectory processes and feasibility
  invariants (`0 < μ_i^t`, `μ_i^t ∈ occupancySet τ`, `v_i^t ∈ valueBoundSet tMix`).
* `Papers.arxiv_2110_12929.rmapdStepKernel`, `Papers.arxiv_2110_12929.rmapdLaw`,
  `Papers.arxiv_2110_12929.condExp_rmapd_step`,
  `Papers.arxiv_2110_12929.condExp_rmapd_agent_step`: canonical Ionescu–Tulcea path measure
  and one-step conditional expectation formula with respect to `Filtration.piLE`.

## Source correspondence

* `prob_formulation.tex` (``), `algo.tex` (``–
  ``), `conv_analysis.tex` (``,
  ``): RMAPD iterates, invariants, and trajectory law.

## Formalization Notes

* `prob_formulation.tex` (``) / `algo.tex` line 101 print `μ_i = 0`, whereas
  `appendix.tex` lines 418 and 518 require a common strictly-positive initialization
  `μ_i^0 = uniformOccupancy ∈ occupancySet τ` (and `v_i^0 = 0`).
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2110_12929

/-! ### 1. RMAPD Algorithmic Parameters and One-Step Updates -/

/-- One-step sample across all agents `ι`: each agent observes `(s, a, s')`. -/
abbrev AgentStep (ι S : Type*) (A : ι → Type*) : Type _ := ι → S × JointAction A × S

section ParametersAndConsensus

/-- Dual gradient shift parameter `M = 4 * tMix + 1` ensuring `Δ_i^{t+1} ≤ 0`. -/
def shiftParam (tMix : ℕ) : ℝ := 4 * (tMix : ℝ) + 1

/-- Definitional unfolding of `shiftParam`. -/
lemma shiftParam_def (tMix : ℕ) : shiftParam tMix = 4 * (tMix : ℝ) + 1 := rfl

lemma shiftParam_pos (tMix : ℕ) : 0 < shiftParam tMix := by rw [shiftParam_def]; positivity

lemma one_le_shiftParam (tMix : ℕ) : 1 ≤ shiftParam tMix := by
  rw [shiftParam_def]; linarith [show (0 : ℝ) ≤ 4 * (tMix : ℝ) by positivity]

/-- Weighted consensus average `∑ j, W i j * x j` for agent-indexed vectors `x : ι → κ → ℝ`. -/
def consensusVec {ι κ : Type*} [Fintype ι] (Wmat : Matrix ι ι ℝ) (x : ι → κ → ℝ) (i : ι)
    (k : κ) : ℝ :=
  ∑ j : ι, Wmat i j * x j k

/-- Definitional unfolding of `consensusVec`. -/
lemma consensusVec_def {ι κ : Type*} [Fintype ι] (Wmat : Matrix ι ι ℝ) (x : ι → κ → ℝ) :
    consensusVec Wmat x = fun i k ↦ ∑ j : ι, Wmat i j * x j k := rfl

/-- Pointwise evaluation of `consensusVec`. -/
@[simp, grind =] lemma consensusVec_apply {ι κ : Type*} [Fintype ι] (Wmat : Matrix ι ι ℝ)
    (x : ι → κ → ℝ) (i : ι) (k : κ) :
    consensusVec Wmat x i k = ∑ j : ι, Wmat i j * x j k := rfl

/-- Average across agents `|ι|⁻¹ * ∑ i, x i k`. -/
noncomputable def agentMean {ι κ : Type*} [Fintype ι] (x : ι → κ → ℝ) (k : κ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i k

/-- Definitional unfolding of `agentMean`. -/
lemma agentMean_def {ι κ : Type*} [Fintype ι] (x : ι → κ → ℝ) :
    agentMean x = fun k ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i k := rfl

/-- Pointwise evaluation of `agentMean`. -/
@[simp, grind =] lemma agentMean_apply {ι κ : Type*} [Fintype ι] (x : ι → κ → ℝ) (k : κ) :
    agentMean x k = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, x i k := rfl

/-- Doubly stochastic consensus preserves the uniform agent mean:
`∑ i, consensusVec Wmat x i k = ∑ j, x j k`. -/
theorem sum_consensusVec_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Wmat : Matrix ι ι ℝ}
    (hW : Wmat ∈ doublyStochastic ℝ ι) (x : ι → κ → ℝ) (k : κ) :
    ∑ i : ι, consensusVec Wmat x i k = ∑ j : ι, x j k := by
  simp_rw [consensusVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hW j, one_mul]

/-- Doubly stochastic consensus preserves `agentMean`. -/
theorem agentMean_consensusVec {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Wmat : Matrix ι ι ℝ}
    (hW : Wmat ∈ doublyStochastic ℝ ι) (x : ι → κ → ℝ) :
    agentMean (consensusVec Wmat x) = agentMean x := by
  ext k; simp only [agentMean_apply, sum_consensusVec_eq hW]

/-- Doubly stochastic consensus preserves `occupancySet τ`. -/
theorem consensusVec_mem_occupancySet {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [∀ i, Fintype (A i)] {Wmat : Matrix ι ι ℝ} (hW : Wmat ∈ doublyStochastic ℝ ι)
    {μ : ι → S × JointAction A → ℝ} {τ : ℝ} (hμ : ∀ i, μ i ∈ occupancySet τ) (i : ι) :
    consensusVec Wmat μ i ∈ occupancySet τ :=
  sum_mul_mem_occupancySet (fun _ ↦ nonneg_of_mem_doublyStochastic hW)
    (sum_row_of_mem_doublyStochastic hW i) hμ

/-- Uniform positive diagonal `η ≤ Wmat i i` transfers strict positivity from `μ i` to
`consensusVec Wmat μ i`. -/
theorem consensusVec_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι] {Wmat : Matrix ι ι ℝ}
    (hW : Wmat ∈ doublyStochastic ℝ ι) {η : ℝ} (hη : 0 < η) (hdiag : ∀ i, η ≤ Wmat i i)
    {μ : ι → κ → ℝ} (hnn : ∀ j k, 0 ≤ μ j k) (hpos : ∀ i k, 0 < μ i k) (i : ι) (k : κ) :
    0 < consensusVec Wmat μ i k := by
  have hle : η * μ i k ≤ Wmat i i * μ i k := mul_le_mul_of_nonneg_right (hdiag i) (hnn i k)
  have hsingle : Wmat i i * μ i k ≤ ∑ j : ι, Wmat i j * μ j k :=
    Finset.single_le_sum (f := fun j ↦ Wmat i j * μ j k)
      (fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW) (hnn j k)) (Finset.mem_univ i)
  exact lt_of_lt_of_le (mul_pos hη (hpos i k)) (hle.trans hsingle)

/-- Self-diagonal domination `μ i k ≤ η⁻¹ * consensusVec Wmat μ i k`. -/
theorem self_le_inv_eta_mul_consensusVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {Wmat : Matrix ι ι ℝ} (hW : Wmat ∈ doublyStochastic ℝ ι) {η : ℝ} (hη : 0 < η)
    (hdiag : ∀ i, η ≤ Wmat i i) {μ : ι → κ → ℝ} (hnn : ∀ j k, 0 ≤ μ j k) (i : ι) (k : κ) :
    μ i k ≤ η⁻¹ * consensusVec Wmat μ i k := by
  have h1 : η * μ i k ≤ Wmat i i * μ i k := mul_le_mul_of_nonneg_right (hdiag i) (hnn i k)
  have h2 : Wmat i i * μ i k ≤ consensusVec Wmat μ i k :=
    Finset.single_le_sum (f := fun j ↦ Wmat i j * μ j k)
      (fun j _ ↦ mul_nonneg (nonneg_of_mem_doublyStochastic hW) (hnn j k)) (Finset.mem_univ i)
  calc μ i k = η⁻¹ * (η * μ i k) := by field_simp [hη.ne']
    _ ≤ η⁻¹ * consensusVec Wmat μ i k := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)

/-- Uniform mean `agentMean μ` belongs to `occupancySet τ`. -/
theorem agentMean_mem_occupancySet {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype S] [∀ i, Fintype (A i)] {μ : ι → S × JointAction A → ℝ} {τ : ℝ}
    (hμ : ∀ i, μ i ∈ occupancySet τ) :
    agentMean μ ∈ occupancySet τ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have heq : agentMean μ = fun sa ↦ ∑ j : ι, (Fintype.card ι : ℝ)⁻¹ * μ j sa := by
    ext sa; rw [agentMean_apply, Finset.mul_sum]
  rw [heq]
  exact sum_mul_mem_occupancySet (fun _ ↦ by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hN]) hμ

end ParametersAndConsensus

section GradientsAndUpdates

variable {ι S : Type*} {A : ι → Type*}

/-- Stochastic dual gradient `Δ_i^{t+1}` for agent `i` at state-action `sa`. -/
noncomputable def dualGrad [DecidableEq S] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (tMix : ℕ) (β : ℝ)
    (μtilde : ι → S × JointAction A → ℝ) (v : ι → S → ℝ) (z : AgentStep ι S A)
    (i : ι) (sa : S × JointAction A) : ℝ :=
  if sa = ((z i).1, (z i).2.1) then
    β * (v i (z i).2.2 - v i (z i).1 + rStep i (z i).1 (z i).2.1 (z i).2.2 - shiftParam tMix) /
      μtilde i ((z i).1, (z i).2.1)
  else 0

/-- Definitional unfolding of `dualGrad`. -/
lemma dualGrad_def [DecidableEq S] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (tMix : ℕ) (β : ℝ)
    (μtilde : ι → S × JointAction A → ℝ) (v : ι → S → ℝ) (z : AgentStep ι S A) :
    dualGrad rStep tMix β μtilde v z = fun i sa ↦
      if sa = ((z i).1, (z i).2.1) then
        β * (v i (z i).2.2 - v i (z i).1 + rStep i (z i).1 (z i).2.1 (z i).2.2 -
          shiftParam tMix) / μtilde i ((z i).1, (z i).2.1)
      else 0 := rfl

/-- Pointwise evaluation of `dualGrad`. -/
@[simp, grind =] lemma dualGrad_apply [DecidableEq S] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (tMix : ℕ) (β : ℝ)
    (μtilde : ι → S × JointAction A → ℝ) (v : ι → S → ℝ) (z : AgentStep ι S A)
    (i : ι) (sa : S × JointAction A) :
    dualGrad rStep tMix β μtilde v z i sa =
      if sa = ((z i).1, (z i).2.1) then
        β * (v i (z i).2.2 - v i (z i).1 + rStep i (z i).1 (z i).2.1 (z i).2.2 -
          shiftParam tMix) / μtilde i ((z i).1, (z i).2.1)
      else 0 := rfl

/-- Nonpositivity `dualGrad ≤ 0` when `0 ≤ β`, `0 ≤ μtilde`, `v i ∈ valueBoundSet tMix`, and
`IsLocalStepRewards rStep`. -/
theorem dualGrad_nonpos [DecidableEq S] [DecidableEq (JointAction A)]
    {rStep : ι → S → JointAction A → S → ℝ} {tMix : ℕ} {β : ℝ}
    {μtilde : ι → S × JointAction A → ℝ} {v : ι → S → ℝ} {i : ι} (hβ : 0 ≤ β)
    (hμtilde : ∀ sa, 0 ≤ μtilde i sa) (hv : v i ∈ valueBoundSet tMix)
    (hr : IsLocalStepRewards rStep) (z : AgentStep ι S A) (sa : S × JointAction A) :
    dualGrad rStep tMix β μtilde v z i sa ≤ 0 := by
  rw [dualGrad_apply]; split_ifs
  · have hs1 := abs_le.mp (hv (z i).2.2)
    have hs0 := abs_le.mp (hv (z i).1)
    have hrew := (hr.mem_Icc i (z i).1 (z i).2.1 (z i).2.2).2
    have hnum_le : v i (z i).2.2 - v i (z i).1 + rStep i (z i).1 (z i).2.1 (z i).2.2 -
        shiftParam tMix ≤ 0 := by
      rw [shiftParam_def]; linarith [hs1.2, hs0.1]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hβ hnum_le) (hμtilde _)
  · exact le_rfl

/-- Pointwise square bound `(dualGrad ...)^2 ≤ (2 * β * shiftParam tMix / μtilde i (s,a))^2` at
the realized state-action pair. -/
theorem dualGrad_sq_le [DecidableEq S] [DecidableEq (JointAction A)]
    {rStep : ι → S → JointAction A → S → ℝ} {tMix : ℕ} {β : ℝ}
    {μtilde : ι → S × JointAction A → ℝ} {v : ι → S → ℝ} {i : ι} (hβ : 0 ≤ β)
    (hμtilde : ∀ sa, 0 < μtilde i sa) (hv : v i ∈ valueBoundSet tMix)
    (hr : IsLocalStepRewards rStep) (z : AgentStep ι S A) (sa : S × JointAction A) :
    (dualGrad rStep tMix β μtilde v z i sa) ^ 2 ≤
      if sa = ((z i).1, (z i).2.1) then
        (2 * β * shiftParam tMix / μtilde i ((z i).1, (z i).2.1)) ^ 2
      else 0 := by
  rw [dualGrad_apply]; split_ifs
  · have hs1 := abs_le.mp (hv (z i).2.2)
    have hs0 := abs_le.mp (hv (z i).1)
    have hr_mem := hr.mem_Icc i (z i).1 (z i).2.1 (z i).2.2
    let d := v i (z i).2.2 - v i (z i).1 + rStep i (z i).1 (z i).2.1 (z i).2.2 - shiftParam tMix
    have hd_abs : |d| ≤ 2 * shiftParam tMix := by
      dsimp only [d]; rw [shiftParam_def, abs_le]
      refine ⟨by linarith [hs1.1, hs0.2, hr_mem.1], by linarith [hs1.2, hs0.1, hr_mem.2]⟩
    have hden_pos : 0 < μtilde i ((z i).1, (z i).2.1) := hμtilde _
    have habs : |β * d / μtilde i ((z i).1, (z i).2.1)| ≤
        2 * β * shiftParam tMix / μtilde i ((z i).1, (z i).2.1) := by
      rw [abs_div, abs_of_pos hden_pos, abs_mul, abs_of_nonneg hβ]
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hd_abs hβ).trans_eq (by ring)) hden_pos.le
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  · norm_num

/-- Stochastic primal gradient `d_i^{t+1}` for agent `i`. -/
noncomputable def primalGrad [DecidableEq S] (α : ℝ) (μ μtilde : ι → S × JointAction A → ℝ)
    (z : AgentStep ι S A) (i : ι) (s : S) : ℝ :=
  (μ i ((z i).1, (z i).2.1) / μtilde i ((z i).1, (z i).2.1)) * α *
    ((if s = (z i).1 then (1 : ℝ) else 0) - if s = (z i).2.2 then 1 else 0)

/-- Definitional unfolding of `primalGrad`. -/
lemma primalGrad_def [DecidableEq S] (α : ℝ) (μ μtilde : ι → S × JointAction A → ℝ)
    (z : AgentStep ι S A) :
    primalGrad α μ μtilde z = fun i s ↦
      (μ i ((z i).1, (z i).2.1) / μtilde i ((z i).1, (z i).2.1)) * α *
        ((if s = (z i).1 then (1 : ℝ) else 0) - if s = (z i).2.2 then 1 else 0) := rfl

/-- Pointwise evaluation of `primalGrad`. -/
@[simp, grind =] lemma primalGrad_apply [DecidableEq S] (α : ℝ)
    (μ μtilde : ι → S × JointAction A → ℝ) (z : AgentStep ι S A) (i : ι) (s : S) :
    primalGrad α μ μtilde z i s =
      (μ i ((z i).1, (z i).2.1) / μtilde i ((z i).1, (z i).2.1)) * α *
        ((if s = (z i).1 then (1 : ℝ) else 0) - if s = (z i).2.2 then 1 else 0) := rfl

/-- Exact Euclidean squared norm of `(if · = s then 1 else 0) - (if · = s' then 1 else 0)`. -/
lemma sum_indicator_sub_sq [Fintype S] [DecidableEq S] (s s' : S) :
    ∑ u : S, ((if u = s then (1 : ℝ) else 0) - if u = s' then 1 else 0) ^ 2 ≤ 2 := by
  have hle (u : S) :
      ((if u = s then (1 : ℝ) else 0) - if u = s' then 1 else 0) ^ 2 ≤
        (if u = s then (1 : ℝ) else 0) + if u = s' then 1 else 0 := by
    split_ifs <;> norm_num
  calc ∑ u : S, ((if u = s then (1 : ℝ) else 0) - if u = s' then 1 else 0) ^ 2
      ≤ ∑ u : S, ((if u = s then (1 : ℝ) else 0) + if u = s' then 1 else 0) :=
        Finset.sum_le_sum fun u _ ↦ hle u
    _ = (∑ u : S, if u = s then (1 : ℝ) else 0) + ∑ u : S, if u = s' then (1 : ℝ) else 0 :=
        Finset.sum_add_distrib
    _ = 2 := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; norm_num

/-- Euclidean squared norm bound on `primalGrad`. -/
theorem sum_sq_primalGrad_le [Fintype S] [DecidableEq S] (α : ℝ)
    (μ μtilde : ι → S × JointAction A → ℝ) (z : AgentStep ι S A) (i : ι) :
    ∑ u : S, (primalGrad α μ μtilde z i u) ^ 2 ≤
      2 * (μ i ((z i).1, (z i).2.1) / μtilde i ((z i).1, (z i).2.1)) ^ 2 * α ^ 2 := by
  have hterm (u : S) :
      (primalGrad α μ μtilde z i u) ^ 2 =
        ((μ i ((z i).1, (z i).2.1) / μtilde i ((z i).1, (z i).2.1)) ^ 2 * α ^ 2) *
          ((if u = (z i).1 then (1 : ℝ) else 0) - if u = (z i).2.2 then 1 else 0) ^ 2 := by
    rw [primalGrad_apply]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  calc ((μ i ((z i).1, (z i).2.1) / μtilde i ((z i).1, (z i).2.1)) ^ 2 * α ^ 2) *
        ∑ u : S, ((if u = (z i).1 then (1 : ℝ) else 0) - if u = (z i).2.2 then 1 else 0) ^ 2
      ≤ ((μ i ((z i).1, (z i).2.1) / μtilde i ((z i).1, (z i).2.1)) ^ 2 * α ^ 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_indicator_sub_sq _ _) (by positivity)
    _ = _ := by ring

/-- Partition function `Z_i = ∑ sa, μtilde i sa * exp (Δ i sa)` of mirror ascent. -/
noncomputable def mirrorNormalizer [Fintype ι] [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)]
    (μtilde : S × JointAction A → ℝ) (Δ : S × JointAction A → ℝ) : ℝ :=
  ∑ sa : S × JointAction A, μtilde sa * Real.exp (Δ sa)

/-- Definitional unfolding of `mirrorNormalizer`. -/
lemma mirrorNormalizer_def [Fintype ι] [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)]
    (μtilde : S × JointAction A → ℝ) (Δ : S × JointAction A → ℝ) :
    mirrorNormalizer μtilde Δ = ∑ sa : S × JointAction A, μtilde sa * Real.exp (Δ sa) := rfl

lemma mirrorNormalizer_pos [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {μtilde : S × JointAction A → ℝ} (hpos : ∀ sa, 0 < μtilde sa) (Δ : S × JointAction A → ℝ) :
    0 < mirrorNormalizer μtilde Δ :=
  Finset.sum_pos (fun sa _ ↦ mul_pos (hpos sa) (Real.exp_pos _)) Finset.univ_nonempty

/-- Unprojected multiplicative weights / mirror ascent iterate `μ_i^{t+1/2}`. -/
noncomputable def mirrorAscentUnproj [Fintype ι] [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)]
    (μtilde : S × JointAction A → ℝ) (Δ : S × JointAction A → ℝ) (sa : S × JointAction A) : ℝ :=
  μtilde sa * Real.exp (Δ sa) / mirrorNormalizer μtilde Δ

/-- Definitional unfolding of `mirrorAscentUnproj`. -/
lemma mirrorAscentUnproj_def [Fintype ι] [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)]
    (μtilde : S × JointAction A → ℝ) (Δ : S × JointAction A → ℝ) :
    mirrorAscentUnproj μtilde Δ =
      fun sa ↦ μtilde sa * Real.exp (Δ sa) / mirrorNormalizer μtilde Δ := rfl

/-- Pointwise evaluation of `mirrorAscentUnproj`. -/
@[simp, grind =] lemma mirrorAscentUnproj_apply [Fintype ι] [DecidableEq ι] [Fintype S]
    [∀ i, Fintype (A i)] (μtilde : S × JointAction A → ℝ) (Δ : S × JointAction A → ℝ)
    (sa : S × JointAction A) :
    mirrorAscentUnproj μtilde Δ sa =
      μtilde sa * Real.exp (Δ sa) / mirrorNormalizer μtilde Δ := rfl

lemma mirrorAscentUnproj_pos [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {μtilde : S × JointAction A → ℝ} (hpos : ∀ sa, 0 < μtilde sa)
    (Δ : S × JointAction A → ℝ) (sa : S × JointAction A) :
    0 < mirrorAscentUnproj μtilde Δ sa :=
  div_pos (mul_pos (hpos sa) (Real.exp_pos _)) (mirrorNormalizer_pos hpos Δ)

lemma sum_mirrorAscentUnproj [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {μtilde : S × JointAction A → ℝ} (hpos : ∀ sa, 0 < μtilde sa)
    (Δ : S × JointAction A → ℝ) :
    ∑ sa : S × JointAction A, mirrorAscentUnproj μtilde Δ sa = 1 := by
  simp_rw [mirrorAscentUnproj_apply, ← Finset.sum_div]
  exact div_self (mirrorNormalizer_pos hpos Δ).ne'

/-- Single deterministic RMAPD update step mapping `(μ^t, v^t)` and sample `z` under weight
matrix `Wmat` to `(μ^{t+1}, v^{t+1})`. -/
noncomputable def rmapdStep [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (Wmat : Matrix ι ι ℝ)
    (state : (ι → S × JointAction A → ℝ) × (ι → S → ℝ)) (z : AgentStep ι S A) :
    (ι → S × JointAction A → ℝ) × (ι → S → ℝ) :=
  let μtilde := consensusVec Wmat state.1
  let vtilde := consensusVec Wmat state.2
  let Δ := dualGrad rStep tMix β μtilde state.2 z
  let d := primalGrad α state.1 μtilde z
  (fun i ↦ projKLOccupancy τ (mirrorAscentUnproj (μtilde i) (Δ i)),
    fun i ↦ projValueSet tMix (fun s ↦ vtilde i s + d i s))

/-- Definitional unfolding of `rmapdStep`. -/
lemma rmapdStep_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (Wmat : Matrix ι ι ℝ)
    (state : (ι → S × JointAction A → ℝ) × (ι → S → ℝ)) (z : AgentStep ι S A) :
    rmapdStep rStep τ tMix α β Wmat state z =
      let μtilde := consensusVec Wmat state.1
      let vtilde := consensusVec Wmat state.2
      let Δ := dualGrad rStep tMix β μtilde state.2 z
      let d := primalGrad α state.1 μtilde z
      (fun i ↦ projKLOccupancy τ (mirrorAscentUnproj (μtilde i) (Δ i)),
        fun i ↦ projValueSet tMix (fun s ↦ vtilde i s + d i s)) := rfl

/-- History-indexed RMAPD state `statePrefix t h` computed from trajectory prefix `h : Iic t → ...`.
-/
noncomputable def rmapdPrefixState [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) :
    (t : ℕ) → ((_ : Iic t) → AgentStep ι S A) → (ι → S × JointAction A → ℝ) × (ι → S → ℝ)
  | 0, _ => (fun _ ↦ uniformOccupancy, fun _ ↦ 0)
  | t + 1, h =>
      rmapdStep rStep τ tMix α β (W t)
        (rmapdPrefixState rStep W τ tMix α β t
          (frestrictLe₂ (π := fun _ : ℕ ↦ AgentStep ι S A) t.le_succ h))
        (h ⟨t + 1, mem_Iic.2 le_rfl⟩)

@[simp] lemma rmapdPrefixState_zero [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (h : (_ : Iic 0) → AgentStep ι S A) :
    rmapdPrefixState rStep W τ tMix α β 0 h = (fun _ ↦ uniformOccupancy, fun _ ↦ 0) := rfl

@[simp] lemma rmapdPrefixState_succ [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (h : (_ : Iic (t + 1)) → AgentStep ι S A) :
    rmapdPrefixState rStep W τ tMix α β (t + 1) h =
      rmapdStep rStep τ tMix α β (W t)
        (rmapdPrefixState rStep W τ tMix α β t
          (frestrictLe₂ (π := fun _ : ℕ ↦ AgentStep ι S A) t.le_succ h))
        (h ⟨t + 1, mem_Iic.2 le_rfl⟩) := rfl

/-- Trajectory occupancy process `μ_i^t(ω)` along sample path `ω`. -/
noncomputable def rmapdOccupancy [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    ι → S × JointAction A → ℝ :=
  (rmapdPrefixState rStep W τ tMix α β t
    (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)).1

/-- Definitional unfolding of `rmapdOccupancy`. -/
lemma rmapdOccupancy_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    rmapdOccupancy rStep W τ tMix α β t = fun ω ↦
      (rmapdPrefixState rStep W τ tMix α β t
        (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)).1 := rfl

/-- Trajectory differential value process `v_i^t(ω)` along sample path `ω`. -/
noncomputable def rmapdValue [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    ι → S → ℝ :=
  (rmapdPrefixState rStep W τ tMix α β t
    (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)).2

/-- Definitional unfolding of `rmapdValue`. -/
lemma rmapdValue_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    rmapdValue rStep W τ tMix α β t = fun ω ↦
      (rmapdPrefixState rStep W τ tMix α β t
        (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)).2 := rfl

/-- Consensus occupancy process `μ̃_i^t(ω) = ∑ j, W t i j * μ_j^t(ω)`. -/
noncomputable def rmapdConsensusOccupancy [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) : ι → S × JointAction A → ℝ :=
  consensusVec (W t) (rmapdOccupancy rStep W τ tMix α β t ω)

/-- Definitional unfolding of `rmapdConsensusOccupancy`. -/
lemma rmapdConsensusOccupancy_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdConsensusOccupancy rStep W τ tMix α β t ω =
      consensusVec (W t) (rmapdOccupancy rStep W τ tMix α β t ω) := rfl

/-- Pointwise evaluation of `rmapdConsensusOccupancy`. -/
@[simp, grind =] lemma rmapdConsensusOccupancy_apply [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (sa : S × JointAction A) :
    rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa =
      consensusVec (W t) (rmapdOccupancy rStep W τ tMix α β t ω) i sa := rfl

/-- Consensus value process `ṽ_i^t(ω) = ∑ j, W t i j * v_j^t(ω)`. -/
noncomputable def rmapdConsensusValue [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) : ι → S → ℝ :=
  consensusVec (W t) (rmapdValue rStep W τ tMix α β t ω)

/-- Definitional unfolding of `rmapdConsensusValue`. -/
lemma rmapdConsensusValue_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdConsensusValue rStep W τ tMix α β t ω =
      consensusVec (W t) (rmapdValue rStep W τ tMix α β t ω) := rfl

/-- Pointwise evaluation of `rmapdConsensusValue`. -/
@[simp, grind =] lemma rmapdConsensusValue_apply [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (s : S) :
    rmapdConsensusValue rStep W τ tMix α β t ω i s =
      consensusVec (W t) (rmapdValue rStep W τ tMix α β t ω) i s := rfl

/-- Dual stochastic gradient process `Δ_i^{t+1}(ω)`. -/
noncomputable def rmapdDualGrad [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    ι → S × JointAction A → ℝ :=
  dualGrad rStep tMix β (rmapdConsensusOccupancy rStep W τ tMix α β t ω)
    (rmapdValue rStep W τ tMix α β t ω) (ω (t + 1))

/-- Definitional unfolding of `rmapdDualGrad`. -/
lemma rmapdDualGrad_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdDualGrad rStep W τ tMix α β t ω =
      dualGrad rStep tMix β (rmapdConsensusOccupancy rStep W τ tMix α β t ω)
        (rmapdValue rStep W τ tMix α β t ω) (ω (t + 1)) := rfl

/-- Primal stochastic gradient process `d_i^{t+1}(ω)`. -/
noncomputable def rmapdPrimalGrad [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    ι → S → ℝ :=
  primalGrad α (rmapdOccupancy rStep W τ tMix α β t ω)
    (rmapdConsensusOccupancy rStep W τ tMix α β t ω) (ω (t + 1))

/-- Definitional unfolding of `rmapdPrimalGrad`. -/
lemma rmapdPrimalGrad_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdPrimalGrad rStep W τ tMix α β t ω =
      primalGrad α (rmapdOccupancy rStep W τ tMix α β t ω)
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω) (ω (t + 1)) := rfl

/-- Network-averaged occupancy process `μ̄^t(ω) = n⁻¹ ∑ i, μ_i^t(ω)`. -/
noncomputable def rmapdMeanOccupancy [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) : S × JointAction A → ℝ :=
  agentMean (rmapdOccupancy rStep W τ tMix α β t ω)

/-- Definitional unfolding of `rmapdMeanOccupancy`. -/
lemma rmapdMeanOccupancy_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdMeanOccupancy rStep W τ tMix α β t ω =
      agentMean (rmapdOccupancy rStep W τ tMix α β t ω) := rfl

/-- Pointwise evaluation of `rmapdMeanOccupancy`. -/
@[simp, grind =] lemma rmapdMeanOccupancy_apply [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (sa : S × JointAction A) :
    rmapdMeanOccupancy rStep W τ tMix α β t ω sa =
      agentMean (rmapdOccupancy rStep W τ tMix α β t ω) sa := rfl

/-- Network-averaged value process `v̄^t(ω) = n⁻¹ ∑ i, v_i^t(ω)`. -/
noncomputable def rmapdMeanValue [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    S → ℝ :=
  agentMean (rmapdValue rStep W τ tMix α β t ω)

/-- Definitional unfolding of `rmapdMeanValue`. -/
lemma rmapdMeanValue_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdMeanValue rStep W τ tMix α β t ω =
      agentMean (rmapdValue rStep W τ tMix α β t ω) := rfl

/-- Pointwise evaluation of `rmapdMeanValue`. -/
@[simp, grind =] lemma rmapdMeanValue_apply [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A)
    (s : S) :
    rmapdMeanValue rStep W τ tMix α β t ω s =
      agentMean (rmapdValue rStep W τ tMix α β t ω) s := rfl

/-- Auxiliary value consensus increment `q_i^t(ω) = v_i^{t+1}(ω) - ṽ_i^t(ω)`. -/
noncomputable def rmapdValueIncrement [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (s : S) : ℝ :=
  rmapdValue rStep W τ tMix α β (t + 1) ω i s -
    rmapdConsensusValue rStep W τ tMix α β t ω i s

/-- Definitional unfolding of `rmapdValueIncrement`. -/
lemma rmapdValueIncrement_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdValueIncrement rStep W τ tMix α β t ω = fun i s ↦
      rmapdValue rStep W τ tMix α β (t + 1) ω i s -
        rmapdConsensusValue rStep W τ tMix α β t ω i s := rfl

/-- Pointwise evaluation of `rmapdValueIncrement`. -/
@[simp, grind =] lemma rmapdValueIncrement_apply [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (s : S) :
    rmapdValueIncrement rStep W τ tMix α β t ω i s =
      rmapdValue rStep W τ tMix α β (t + 1) ω i s -
        rmapdConsensusValue rStep W τ tMix α β t ω i s := rfl

/-- Auxiliary occupancy consensus increment `q̃_i^t(ω) = μ_i^{t+1}(ω) - μ̃_i^t(ω)`. -/
noncomputable def rmapdOccupancyIncrement [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (sa : S × JointAction A) : ℝ :=
  rmapdOccupancy rStep W τ tMix α β (t + 1) ω i sa -
    rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa

/-- Definitional unfolding of `rmapdOccupancyIncrement`. -/
lemma rmapdOccupancyIncrement_def [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
    [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    rmapdOccupancyIncrement rStep W τ tMix α β t ω = fun i sa ↦
      rmapdOccupancy rStep W τ tMix α β (t + 1) ω i sa -
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa := rfl

/-- Pointwise evaluation of `rmapdOccupancyIncrement`. -/
@[simp, grind =] lemma rmapdOccupancyIncrement_apply [Fintype ι] [DecidableEq ι] [Fintype S]
    [DecidableEq S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)]
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (sa : S × JointAction A) :
    rmapdOccupancyIncrement rStep W τ tMix α β t ω i sa =
      rmapdOccupancy rStep W τ tMix α β (t + 1) ω i sa -
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa := rfl

section StateRecurrence

variable [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [∀ i, Fintype (A i)]
  [DecidableEq (JointAction A)]

lemma rmapdOccupancy_zero (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ)
    (τ : ℝ) (tMix : ℕ) (α β : ℝ) (ω : ℕ → AgentStep ι S A) :
    rmapdOccupancy rStep W τ tMix α β 0 ω = fun _ ↦ uniformOccupancy := rfl

lemma rmapdValue_zero (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ)
    (τ : ℝ) (tMix : ℕ) (α β : ℝ) (ω : ℕ → AgentStep ι S A) :
    rmapdValue rStep W τ tMix α β 0 ω = fun _ ↦ 0 := rfl

lemma rmapdOccupancy_succ (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ)
    (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) :
    rmapdOccupancy rStep W τ tMix α β (t + 1) ω i =
      projKLOccupancy τ (mirrorAscentUnproj
        (rmapdConsensusOccupancy rStep W τ tMix α β t ω i)
        (rmapdDualGrad rStep W τ tMix α β t ω i)) := rfl

lemma rmapdValue_succ (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ)
    (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (s : S) :
    rmapdValue rStep W τ tMix α β (t + 1) ω i s =
      projValueSet tMix (fun u ↦ rmapdConsensusValue rStep W τ tMix α β t ω i u +
        rmapdPrimalGrad rStep W τ tMix α β t ω i u) s := rfl

lemma rmapdOccupancy_depends_frestrictLe (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ)
    {ω₁ ω₂ : ℕ → AgentStep ι S A}
    (h : frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω₁ =
      frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω₂) :
    rmapdOccupancy rStep W τ tMix α β t ω₁ = rmapdOccupancy rStep W τ tMix α β t ω₂ := by
  simp only [rmapdOccupancy, h]

lemma rmapdValue_depends_frestrictLe (rStep : ι → S → JointAction A → S → ℝ)
    (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ) (α β : ℝ) (t : ℕ)
    {ω₁ ω₂ : ℕ → AgentStep ι S A}
    (h : frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω₁ =
      frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω₂) :
    rmapdValue rStep W τ tMix α β t ω₁ = rmapdValue rStep W τ tMix α β t ω₂ := by
  simp only [rmapdValue, h]

end StateRecurrence

section StateInvariants

variable [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- Every prefix state `rmapdPrefixState t h` yields strictly positive occupancies in
`occupancySet τ` and bounded values in `valueBoundSet tMix`. -/
theorem rmapdPrefixState_invariant {rStep : ι → S → JointAction A → S → ℝ}
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (h : (_ : Iic t) → AgentStep ι S A) :
    (∀ i sa, 0 < (rmapdPrefixState rStep W τ tMix α β t h).1 i sa) ∧
      (∀ i, (rmapdPrefixState rStep W τ tMix α β t h).1 i ∈ occupancySet τ) ∧
      (∀ i, (rmapdPrefixState rStep W τ tMix α β t h).2 i ∈ valueBoundSet tMix) := by
  induction t with
  | zero =>
    refine ⟨fun _ sa ↦ uniformOccupancy_pos sa, fun _ ↦ uniformOccupancy_mem_occupancySet hτ,
      fun _ s ↦ ?_⟩
    simp only [rmapdPrefixState_zero, Pi.zero_apply, abs_zero]; positivity
  | succ t ih =>
    obtain ⟨hpos, hmemU, _⟩ :=
      ih (frestrictLe₂ (π := fun _ : ℕ ↦ AgentStep ι S A) t.le_succ h)
    let μt := (rmapdPrefixState rStep W τ tMix α β t
      (frestrictLe₂ (π := fun _ : ℕ ↦ AgentStep ι S A) t.le_succ h)).1
    let μtilde := consensusVec (W t) μt
    have hμtilde_pos (i : ι) (sa : S × JointAction A) : 0 < μtilde i sa :=
      consensusVec_pos (hW.doublyStochastic t) hW.eta_pos (hW.diag_ge t)
        (fun j sa' ↦ (hmemU j).1 sa') hpos i sa
    refine ⟨fun i sa ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [rmapdPrefixState_succ, rmapdStep_def]
      exact projKLOccupancy_pos hτ (fun sa' ↦ mirrorAscentUnproj_pos (hμtilde_pos i) _ sa') sa
    · simp only [rmapdPrefixState_succ, rmapdStep_def]
      exact projKLOccupancy_mem hτ (fun sa' ↦ mirrorAscentUnproj_pos (hμtilde_pos i) _ sa')
        (sum_mirrorAscentUnproj (hμtilde_pos i) _)
    · simp only [rmapdPrefixState_succ, rmapdStep_def]
      exact projValueSet_mem tMix _

/-- Pathwise strict positivity `0 < rmapdOccupancy ... t ω i sa`. -/
theorem rmapdOccupancy_pos {rStep : ι → S → JointAction A → S → ℝ}
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (sa : S × JointAction A) :
    0 < rmapdOccupancy rStep W τ tMix α β t ω i sa :=
  (rmapdPrefixState_invariant hW hτ tMix α β t
    (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)).1 i sa

/-- Pathwise feasibility `rmapdOccupancy ... t ω i ∈ occupancySet τ`. -/
theorem rmapdOccupancy_mem_occupancySet {rStep : ι → S → JointAction A → S → ℝ}
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) :
    rmapdOccupancy rStep W τ tMix α β t ω i ∈ occupancySet τ :=
  (rmapdPrefixState_invariant hW hτ tMix α β t
    (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)).2.1 i

/-- Pathwise feasibility `rmapdValue ... t ω i ∈ valueBoundSet tMix`. -/
theorem rmapdValue_mem_valueBoundSet {rStep : ι → S → JointAction A → S → ℝ}
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) :
    rmapdValue rStep W τ tMix α β t ω i ∈ valueBoundSet tMix :=
  (rmapdPrefixState_invariant hW hτ tMix α β t
    (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)).2.2 i

/-- Pathwise strict positivity `0 < rmapdConsensusOccupancy ... t ω i sa`. -/
theorem rmapdConsensusOccupancy_pos {rStep : ι → S → JointAction A → S → ℝ}
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) (sa : S × JointAction A) :
    0 < rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa :=
  consensusVec_pos (hW.doublyStochastic t) hW.eta_pos (hW.diag_ge t)
    (fun j sa' ↦ (rmapdOccupancy_mem_occupancySet hW hτ tMix α β t ω j).1 sa')
    (rmapdOccupancy_pos hW hτ tMix α β t ω) i sa

/-- Pathwise feasibility `rmapdConsensusOccupancy ... t ω i ∈ occupancySet τ`. -/
theorem rmapdConsensusOccupancy_mem_occupancySet {rStep : ι → S → JointAction A → S → ℝ}
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) (i : ι) :
    rmapdConsensusOccupancy rStep W τ tMix α β t ω i ∈ occupancySet τ :=
  consensusVec_mem_occupancySet (hW.doublyStochastic t)
    (rmapdOccupancy_mem_occupancySet hW hτ tMix α β t ω) i

/-- Pathwise feasibility `rmapdMeanOccupancy ... t ω ∈ occupancySet τ`. -/
theorem rmapdMeanOccupancy_mem_occupancySet [Nonempty ι]
    {rStep : ι → S → JointAction A → S → ℝ} {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α β : ℝ) (t : ℕ)
    (ω : ℕ → AgentStep ι S A) :
    rmapdMeanOccupancy rStep W τ tMix α β t ω ∈ occupancySet τ :=
  agentMean_mem_occupancySet (rmapdOccupancy_mem_occupancySet hW hτ tMix α β t ω)

/-- Pathwise boundedness `|rmapdMeanValue ... t ω s| ≤ 2 * tMix`. -/
theorem rmapdMeanValue_mem_valueBoundSet [Nonempty ι]
    {rStep : ι → S → JointAction A → S → ℝ} {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α β : ℝ) (t : ℕ)
    (ω : ℕ → AgentStep ι S A) :
    rmapdMeanValue rStep W τ tMix α β t ω ∈ valueBoundSet tMix := by
  intro s
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [rmapdMeanValue, agentMean_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN.le)]
  calc (Fintype.card ι : ℝ)⁻¹ * |∑ i : ι, rmapdValue rStep W τ tMix α β t ω i s|
      ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, |rmapdValue rStep W τ tMix α β t ω i s| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN.le)
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (2 * (tMix : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          rmapdValue_mem_valueBoundSet hW hτ tMix α β t ω i s) (inv_nonneg.mpr hN.le)
    _ = 2 * (tMix : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          inv_mul_cancel₀ hN.ne', one_mul]

end StateInvariants

end GradientsAndUpdates

/-! ### 2. Canonical Ionescu–Tulcea Trajectory Space and Conditional Expectations -/

section TrajectoryLaw

section StepProb

variable {ι S : Type*} {A : ι → Type*}

/-- Product probability distribution over `AgentStep ι S A` where agent `i` samples `(s, a, s')`
with probability `μtilde i (s, a) * P s a s'`. -/
noncomputable def rmapdStepProb [Fintype ι] (P : S → JointAction A → S → ℝ)
    (μtilde : ι → S × JointAction A → ℝ) (z : AgentStep ι S A) : ℝ :=
  ∏ i : ι, μtilde i ((z i).1, (z i).2.1) * P (z i).1 (z i).2.1 (z i).2.2

/-- Definitional unfolding of `rmapdStepProb`. -/
lemma rmapdStepProb_def [Fintype ι] (P : S → JointAction A → S → ℝ)
    (μtilde : ι → S × JointAction A → ℝ) :
    rmapdStepProb P μtilde =
      fun z ↦ ∏ i : ι, μtilde i ((z i).1, (z i).2.1) * P (z i).1 (z i).2.1 (z i).2.2 := rfl

/-- Pointwise evaluation of `rmapdStepProb`. -/
@[simp, grind =] lemma rmapdStepProb_apply [Fintype ι] (P : S → JointAction A → S → ℝ)
    (μtilde : ι → S × JointAction A → ℝ) (z : AgentStep ι S A) :
    rmapdStepProb P μtilde z =
      ∏ i : ι, μtilde i ((z i).1, (z i).2.1) * P (z i).1 (z i).2.1 (z i).2.2 := rfl

lemma isProbDist_rmapdStepProb [Fintype ι] [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)]
    {P : S → JointAction A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {μtilde : ι → S × JointAction A → ℝ} (hμ : ∀ i, IsProbDist (μtilde i)) :
    IsProbDist (rmapdStepProb P μtilde) := by
  rw [isProbDist_iff]
  refine ⟨fun z ↦ Finset.prod_nonneg fun i _ ↦
      mul_nonneg ((hμ i).nonneg _) (hP.nonneg _ _ _), ?_⟩
  simp_rw [rmapdStepProb_apply]
  rw [← Fintype.prod_sum (fun i (u : S × JointAction A × S) ↦
    μtilde i (u.1, u.2.1) * P u.1 u.2.1 u.2.2)]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  calc ∑ u : S × JointAction A × S, μtilde i (u.1, u.2.1) * P u.1 u.2.1 u.2.2
      = ∑ s : S, ∑ a : JointAction A, ∑ s' : S, μtilde i (s, a) * P s a s' := by
        rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    _ = ∑ s : S, ∑ a : JointAction A, μtilde i (s, a) := by
        refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
        rw [← Finset.mul_sum, hP.sum_eq_one s a, mul_one]
    _ = 1 := by rw [← Fintype.sum_prod_type, (hμ i).sum_eq_one]

/-- Marginalizing `rmapdStepProb` to a single agent `i` gives `μtilde i (s, a) * P s a s'`. -/
theorem sum_rmapdStepProb_mul_agent [Fintype ι] [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)]
    {P : S → JointAction A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {μtilde : ι → S × JointAction A → ℝ} (hμ : ∀ i, IsProbDist (μtilde i)) (i : ι)
    (f : S × JointAction A × S → ℝ) :
    ∑ z : AgentStep ι S A, rmapdStepProb P μtilde z * f (z i) =
      ∑ s : S, ∑ a : JointAction A, ∑ s' : S, μtilde i (s, a) * P s a s' * f (s, a, s') := by
  let q : ι → S × JointAction A × S → ℝ :=
    fun j u ↦ if j = i then μtilde i (u.1, u.2.1) * P u.1 u.2.1 u.2.2 * f u
      else μtilde j (u.1, u.2.1) * P u.1 u.2.1 u.2.2
  have hprod_eq (z : AgentStep ι S A) :
      rmapdStepProb P μtilde z * f (z i) = ∏ j : ι, q j (z j) := by
    rw [rmapdStepProb_apply,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i),
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
    have hrest : ∏ j ∈ Finset.univ \ {i}, q j (z j) =
        ∏ j ∈ Finset.univ \ {i}, μtilde j ((z j).1, (z j).2.1) * P (z j).1 (z j).2.1 (z j).2.2 :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hne : j ≠ i := by simpa using (Finset.mem_sdiff.mp hj).2
        simp [q, hne]
    simp only [q, ↓reduceIte, hrest]; ring
  simp_rw [hprod_eq]
  rw [← Fintype.prod_sum q]
  rw [Finset.prod_eq_single i]
  · simp [q, Fintype.sum_prod_type]
  · intro j _ hj
    simp only [q, hj, ↓reduceIte, Fintype.sum_prod_type]
    calc ∑ s : S, ∑ a : JointAction A, ∑ s' : S, μtilde j (s, a) * P s a s'
        = ∑ s : S, ∑ a : JointAction A, μtilde j (s, a) := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, hP.sum_eq_one s a, mul_one]
      _ = 1 := by rw [← Fintype.sum_prod_type, (hμ j).sum_eq_one]
  · intro hi; exact absurd (Finset.mem_univ i) hi

end StepProb

section PiLEHelpers

variable {ι S : Type*} {A : ι → Type*} [Finite ι] [Finite S] [∀ i, Finite (A i)]
  [MeasurableSpace (AgentStep ι S A)] [MeasurableSingletonClass (AgentStep ι S A)]

lemma integrable_piLE_comp {μ : Measure (ℕ → AgentStep ι S A)} [IsFiniteMeasure μ] (t : ℕ)
    (g : ((_ : Iic t) → AgentStep ι S A) → ℝ) :
    Integrable (fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)) μ := by
  let _ := Fintype.ofFinite ((_ : Iic t) → AgentStep ι S A)
  have hg : Measurable g := measurable_of_countable g
  have hmeas :
      Measurable (fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)) :=
    hg.comp (measurable_frestrictLe (X := fun _ : ℕ ↦ AgentStep ι S A) t)
  let M : ℝ := ∑ h : ((_ : Iic t) → AgentStep ι S A), |g h|
  refine Integrable.of_bound hmeas.aestronglyMeasurable M (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun h _ ↦ abs_nonneg (g h))
    (Finset.mem_univ (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω))

lemma integrable_piLE_step {μ : Measure (ℕ → AgentStep ι S A)} [IsFiniteMeasure μ] (t : ℕ)
    (g : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ) :
    Integrable
      (fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1))) μ := by
  let g' : ((_ : Iic (t + 1)) → AgentStep ι S A) → ℝ := fun h ↦
    g (frestrictLe₂ (π := fun _ : ℕ ↦ AgentStep ι S A) t.le_succ h)
      (h ⟨t + 1, mem_Iic.2 le_rfl⟩)
  change Integrable
    (fun ω ↦ g' (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) (t + 1) ω)) μ
  exact integrable_piLE_comp (t + 1) g'

lemma stronglyMeasurable_piLE_comp (t : ℕ) (g : ((_ : Iic t) → AgentStep ι S A) → ℝ) :
    StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t]
      (fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)) := by
  have hg : Measurable g := measurable_of_countable g
  have hmeas : Measurable[Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t]
      (fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω)) := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact hg.comp (comap_measurable (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t))
  exact hmeas.stronglyMeasurable

end PiLEHelpers

section KernelAndCondExp

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

/-- One-step Markov kernel for RMAPD at iteration `t`, given trajectory prefix up to time `t`. -/
noncomputable def rmapdStepKernel [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    Kernel ((_ : Iic t) → AgentStep ι S A) (AgentStep ι S A) where
  toFun h :=
    (isProbDist_rmapdStepProb hP fun i ↦ isProbDist_of_mem_occupancySet
      (consensusVec_mem_occupancySet (hW.doublyStochastic t)
        (rmapdPrefixState_invariant (rStep := rStep) hW hτ tMix α β t h).2.1 i)).toPMF.toMeasure
  measurable' := measurable_of_countable _

lemma rmapdStepKernel_apply [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (h : (_ : Iic t) → AgentStep ι S A) :
    rmapdStepKernel P hP rStep hW hτ tMix α β t h =
      (isProbDist_rmapdStepProb hP fun i ↦ isProbDist_of_mem_occupancySet
        (consensusVec_mem_occupancySet (hW.doublyStochastic t)
          (rmapdPrefixState_invariant (rStep := rStep) hW hτ tMix α β t h).2.1
          i)).toPMF.toMeasure := rfl

/-- `rmapdStepKernel` is a Markov kernel at every time `t`. -/
instance instIsMarkovKernelRmapdStepKernel [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    IsMarkovKernel (rmapdStepKernel P hP rStep hW hτ tMix α β t) :=
  ⟨fun h ↦ by rw [rmapdStepKernel_apply]; infer_instance⟩

lemma rmapdStepKernel_toReal_apply_singleton [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (h : (_ : Iic t) → AgentStep ι S A) (z : AgentStep ι S A) :
    (rmapdStepKernel P hP rStep hW hτ tMix α β t h {z}).toReal =
      rmapdStepProb P (consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).1) z := by
  rw [rmapdStepKernel_apply, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
    IsProbDist.toReal_toPMF_apply]

/-- Canonical deterministic time-0 seed for the Ionescu–Tulcea RMAPD trajectory. -/
noncomputable def rmapdSeed : (_ : Iic (0 : ℕ)) → AgentStep ι S A :=
  fun _ _ ↦ (Classical.arbitrary S, Classical.arbitrary (JointAction A), Classical.arbitrary S)

/-- Canonical Ionescu–Tulcea path measure on `ℕ → AgentStep ι S A` of Algorithm 1 (RMAPD). -/
noncomputable def rmapdLaw [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) : Measure (ℕ → AgentStep ι S A) :=
  Kernel.traj (rmapdStepKernel P hP rStep hW hτ tMix α β) 0 rmapdSeed

/-- `rmapdLaw` is a probability measure. -/
instance instIsProbabilityMeasureRmapdLaw [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) :
    IsProbabilityMeasure (rmapdLaw P hP rStep hW hτ tMix α β) := by
  rw [rmapdLaw]; infer_instance

private lemma condExp_traj_step {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (κ : (n : ℕ) → Kernel ((_ : Iic n) → α) α)
    [∀ n, IsMarkovKernel (κ n)] (x₀ : (_ : Iic (0 : ℕ)) → α) (t : ℕ)
    (g : ((_ : Iic t) → α) → α → ℝ) :
    (Kernel.traj κ 0 x₀)[
        fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ α) t ω) (ω (t + 1)) |
          Filtration.piLE (X := fun _ : ℕ ↦ α) t] =ᵐ[Kernel.traj κ 0 x₀]
      fun ω ↦ ∑ z : α,
        ((κ t (frestrictLe (π := fun _ : ℕ ↦ α) t ω) {z}).toReal) *
          g (frestrictLe (π := fun _ : ℕ ↦ α) t ω) z := by
  let f : (ℕ → α) → ℝ := fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ α) t ω) (ω (t + 1))
  have hf_int : Integrable f (Kernel.traj κ 0 x₀) := by
    let g' : ((_ : Iic (t + 1)) → α) → ℝ := fun h ↦
      g (frestrictLe₂ (π := fun _ : ℕ ↦ α) t.le_succ h) (h ⟨t + 1, mem_Iic.2 le_rfl⟩)
    let _ := Fintype.ofFinite ((_ : Iic (t + 1)) → α)
    have hmeas : Measurable (fun ω ↦ g' (frestrictLe (π := fun _ : ℕ ↦ α) (t + 1) ω)) :=
      (measurable_of_countable g').comp (measurable_frestrictLe (X := fun _ : ℕ ↦ α) (t + 1))
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (∑ h : ((_ : Iic (t + 1)) → α), |g' h|) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (fun h _ ↦ abs_nonneg (g' h))
      (Finset.mem_univ (frestrictLe (π := fun _ : ℕ ↦ α) (t + 1) ω))
  filter_upwards [Kernel.condExp_traj (Nat.zero_le t) hf_int] with ω hω
  rw [hω]
  let u := frestrictLe (π := fun _ : ℕ ↦ α) t ω
  let φ : (ℕ → α) → ((_ : Iic t) → α) × α :=
    fun y ↦ (frestrictLe (π := fun _ : ℕ ↦ α) t y, y (t + 1))
  have hφ : Measurable φ :=
    (measurable_frestrictLe (X := fun _ : ℕ ↦ α) t).prodMk (measurable_pi_apply (t + 1))
  have hmap1 : ∫ y, f y ∂Kernel.traj κ t u =
      ∫ p, Function.uncurry g p ∂(Kernel.traj κ t u).map φ :=
    (integral_map hφ.aemeasurable
      (measurable_of_countable (Function.uncurry g)).aestronglyMeasurable).symm
  have hmap2 : (Kernel.traj κ t u).map φ = (κ t u).map (Prod.mk u) := by
    have hpt := Kernel.partialTraj_compProd_eq_map_traj
      (X := fun _ : ℕ ↦ α) (κ := κ) (x₀ := u) (le_refl t)
    dsimp only [φ]
    rw [← hpt, Kernel.partialTraj_self, Kernel.id_apply]
    ext s hs
    rw [Measure.dirac_compProd_apply hs, Measure.map_apply measurable_prodMk_left hs]
  have hmap3 : ∫ p, Function.uncurry g p ∂(κ t u).map (Prod.mk u) = ∫ z, g u z ∂κ t u :=
    integral_map measurable_prodMk_left.aemeasurable
      (measurable_of_countable (Function.uncurry g)).aestronglyMeasurable
  change ∫ y, f y ∂Kernel.traj κ t u = _
  rw [hmap1, hmap2, hmap3, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [smul_eq_mul, Measure.real_def]

/-- Exact one-step conditional expectation formula under `rmapdLaw` with respect to
`Filtration.piLE t`. -/
theorem condExp_rmapd_step [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ)
    (g : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1)) |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] =ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun ω ↦ ∑ z : AgentStep ι S A,
        rmapdStepProb P (rmapdConsensusOccupancy rStep W τ tMix α β t ω) z *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) z := by
  rw [rmapdLaw]
  filter_upwards
    [condExp_traj_step (rmapdStepKernel P hP rStep hW hτ tMix α β) rmapdSeed t g] with ω hω
  rw [hω]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [rmapdStepKernel_toReal_apply_singleton]
  rfl

/-- Single-agent marginalization of `condExp_rmapd_step`. -/
theorem condExp_rmapd_agent_step [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (i : ι)
    (g : ((_ : Iic t) → AgentStep ι S A) → S × JointAction A × S → ℝ) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1) i) |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] =ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun ω ↦ ∑ s : S, ∑ a : JointAction A, ∑ s' : S,
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) * P s a s' *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s, a, s') := by
  filter_upwards
    [condExp_rmapd_step P hP rStep hW hτ tMix α β t (fun h z ↦ g h (z i))] with ω hω
  rw [hω]
  exact sum_rmapdStepProb_mul_agent hP (fun j ↦ isProbDist_of_mem_occupancySet
    (rmapdConsensusOccupancy_mem_occupancySet hW hτ tMix α β t ω j)) i
    (g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω))

end KernelAndCondExp

end TrajectoryLaw

end Papers.arxiv_2110_12929
