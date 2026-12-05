module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks Butler, Ciyuan Zhang, Ian Walter,
   Nishant Nair, Raphael Stern, Philip E. Paré, "The Effect of Population Flow on Epidemic
   Spread: Analysis and Control", arXiv:2104.07600 (v1), https://arxiv.org/abs/2104.07600.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.StochasticChain.PeriodicConsensus
public import Papers.arxiv_2104_07600.WellDefined

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section III: Network Consensus and Global Healthy Equilibrium Convergence

Formalization of Section III (discrete-time consensus and global healthy equilibrium convergence)
of Brooks Butler, Ciyuan Zhang, Ian Walter, Nishant Nair, Raphael Stern, and Philip E. Paré,
*"The Effect of Population Flow on Epidemic Spread: Analysis and Control"* (`arXiv:2104.07600v1`),
under standard Lean axioms (see `Papers/arxiv_2104_07600/SubthresholdStability.lean` for Lyapunov
stability and `Papers/arxiv_2104_07600/EquilibriumCounterexamples.lean` for counterexamples).

## Main declarations

1. **Discrete-time network consensus**: `consensus_of_isWindowStronglyConnected_bounds`.
2. **Healthy equilibrium fixed-point & susceptible transition matrix**:
   `seirFlowStep_healthyEquilibriumState`, `seirFlowTraj_healthyEquilibriumState`,
   `susceptibleFlowMatrix`, `susceptibleFlowMatrix_mem_rowStochastic`,
   `isWindowStronglyConnected_susceptibleFlowMatrix`, and `susceptibleFlowMatrix_chain_assumptions`.
3. **Global convergence to homogeneous healthy equilibria**:
   `tendsto_exposed_and_infected_zero`, `susceptiblePerturbation`,
   `norm_susceptiblePerturbation_le_of_pos`, `seirFlowTraj_s_succ_eq_mulVec_add`,
   `tendsto_susceptiblePerturbation_zero`, `theorem1_equilibrium_convergence`, and
   `theorem1_equilibrium_convergence_with_active_seed`.

## Source correspondence (`arXiv2021.tex`, `arXiv:2104.07600v1`)

- `` (lines 674–690): `consensus_of_isWindowStronglyConnected_bounds`
- `` (lines 692–860): `seirFlowStep_healthyEquilibriumState`,
  `seirFlowTraj_healthyEquilibriumState`, `susceptibleFlowMatrix`,
  `susceptibleFlowMatrix_mem_rowStochastic`, `isWindowStronglyConnected_susceptibleFlowMatrix`,
  `tendsto_exposed_and_infected_zero`, `theorem1_equilibrium_convergence`,
  `theorem1_equilibrium_convergence_with_active_seed`

## Formalization Notes

In ``, the preprint omits bounds on $h\sigma_i^k$, $h\delta_i^k$,
$1 - h\gamma_i^k$, and positive coupling entries $h F_{ij}^k / N_i$ needed for global convergence
when parameters vary with $k$, as well as the sub-threshold condition $\beta_i^k < \delta_i^k$
needed for Lyapunov stability (see `SubthresholdStability.lean` and
`EquilibriumCounterexamples.lean`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2104_07600

section NetworkConsensus

/-- Any `K`-window strongly connected sequence of nonnegative `n × n` matrices `L k` with row sums
`1`, diagonal entries at least `y > 0`, and off-diagonal entries in `{0} ∪ [y, 1]` is
row-stochastic, ergodic (for `n > 0`), and drives every trajectory `s (k + 1) = L k *ᵥ s k` to a
common consensus limit `α : ℝ`. -/
theorem consensus_of_isWindowStronglyConnected_bounds {n K : ℕ} {y : ℝ}
    {L : ℕ → Matrix (Fin n) (Fin n) ℝ} (hy_pos : 0 < y)
    (hconn : PaperLib.Matrix.IsWindowStronglyConnected L K) (hdiag : ∀ k i, y ≤ L k i i)
    (hoff : ∀ k i j, L k i j = 0 ∨ L k i j ∈ Set.Icc y 1)
    (hrow : ∀ k i, ∑ j : Fin n, L k i j = 1) :
    (∀ k, L k ∈ Matrix.rowStochastic ℝ (Fin n)) ∧
      (0 < n → PaperLib.Matrix.IsErgodicChain L) ∧
      (∀ s : ℕ → Fin n → ℝ, (∀ k, s (k + 1) = L k *ᵥ s k) →
        ∃ α : ℝ, ∀ i : Fin n, Filter.Tendsto (fun k ↦ s k i) Filter.atTop (nhds α)) := by
  have hnonneg : ∀ k i j, 0 ≤ L k i j := fun k i j ↦ by
    rcases hoff k i j with h0 | ⟨hy, _⟩
    · exact h0 ▸ le_rfl
    · exact hy_pos.le.trans hy
  have hL : ∀ k, L k ∈ Matrix.rowStochastic ℝ (Fin n) :=
    fun k ↦ Matrix.mem_rowStochastic_iff_sum.mpr ⟨hnonneg k, hrow k⟩
  have hpos : ∀ k i j, 0 < L k i j → y ≤ L k i j := fun k i j hij ↦ by
    rcases hoff k i j with h0 | ⟨hy, _⟩
    · exact absurd h0 hij.ne'
    · exact hy
  refine ⟨hL, fun hn ↦ ?_, fun s hs ↦ ?_⟩
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact PaperLib.Matrix.isErgodicChain_of_isWindowStronglyConnected hL hy_pos hdiag hpos hconn
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, fun i ↦ i.elim0⟩
    · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      exact PaperLib.Matrix.tendsto_consensus_of_isWindowStronglyConnected
        hL hy_pos hdiag hpos hconn hs

end NetworkConsensus

section HealthyEquilibriumAndTransition

variable {n : ℕ}

private lemma flow_outflow_cancel {N : Fin n → ℝ} {F : Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hdiag : ∀ i, F i i = 0)
    (hbal : ∀ i, ∑ j ∈ Finset.univ.erase i, F i j = ∑ j ∈ Finset.univ.erase i, F j i)
    (c : ℝ) (i : Fin n) :
    -outflowRate N F i * c + ∑ j ∈ Finset.univ.erase i,
      (N j / N i) * routingWeight F i j * outflowRate N F j * c = 0 := by
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (N j / N i) * routingWeight F i j * outflowRate N F j * c = (F i j / N i) * c := fun j _ ↦ by
    have hNi : N i ≠ 0 := hN i
    have h1 : (N j / N i) * routingWeight F i j * outflowRate N F j * c =
        ((outflowRate N F j * routingWeight F i j * N j) / N i) * c := by field_simp
    rw [h1, ← flow_eq_outflowRate_mul_routingWeight_mul_pop (hN j) (fun l ↦ hF l j) (hdiag j)]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Finset.sum_div, hbal i, ← outflowRate_apply]
  ring

/-- Every `healthyEquilibriumState α` is a fixed point of `seirFlowStep` under positive
populations and balanced flows. -/
theorem seirFlowStep_healthyEquilibriumState (α h : ℝ) {N β σ δ : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {px : Fin n → ℝ}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ i j, 0 ≤ F i j) (hdiag : ∀ i, F i i = 0)
    (hbal : ∀ i, ∑ j ∈ Finset.univ.erase i, F i j = ∑ j ∈ Finset.univ.erase i, F j i) :
    seirFlowStep h N β σ δ F px (healthyEquilibriumState α) = healthyEquilibriumState α := by
  have hpT : ∀ m, nonInfectedTravelProb N F px (healthyEquilibriumState α) m =
      outflowRate N F m := fun m ↦ by
    rw [nonInfectedTravelProb_apply, nonInfectedMass_apply]
    simp [healthyEquilibriumState_s, healthyEquilibriumState_e, healthyEquilibriumState_r]
  ext i
  · rw [seirFlowStep_s, healthyEquilibriumState_s]
    simp only [healthyEquilibriumState_s, healthyEquilibriumState_x, mul_zero, zero_add, hpT]
    rw [flow_outflow_cancel hN hF hdiag hbal α i, mul_zero, add_zero]
  · rw [seirFlowStep_e, healthyEquilibriumState_e]
    simp [healthyEquilibriumState_s, healthyEquilibriumState_e, healthyEquilibriumState_x]
  · rw [seirFlowStep_x, healthyEquilibriumState_x]
    simp [healthyEquilibriumState_e, healthyEquilibriumState_x]
  · rw [seirFlowStep_r, healthyEquilibriumState_r]
    simp only [healthyEquilibriumState_x, healthyEquilibriumState_r, mul_zero, hpT]
    rw [zero_sub, ← neg_mul, flow_outflow_cancel hN hF hdiag hbal (1 - α) i, mul_zero, add_zero]

/-- Every `healthyEquilibriumState α` is invariant along `seirFlowTraj` for all `k : ℕ`. -/
theorem seirFlowTraj_healthyEquilibriumState (α h : ℝ) {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    (hN : ∀ i, N i ≠ 0) (hF : ∀ k i j, 0 ≤ F k i j) (hdiag : ∀ k i, F k i i = 0)
    (hbal : IsFlowBalanced F) (k : ℕ) :
    seirFlowTraj h N β σ δ F px (healthyEquilibriumState α) k = healthyEquilibriumState α := by
  induction k with
  | zero => exact seirFlowTraj_zero h N β σ δ F px (healthyEquilibriumState α)
  | succ k ih =>
    rw [seirFlowTraj_succ, ih]
    exact seirFlowStep_healthyEquilibriumState α h hN (hF k) (hdiag k)
      ((isFlowBalanced_iff F).mp hbal k)

/-- Susceptible transition matrix `Q^k` at step `k`, with diagonal entries
`1 - h * outflowRate N F i` and off-diagonal entries `h * (F i j / N i)`. -/
noncomputable def susceptibleFlowMatrix (h : ℝ) (N : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 - h * outflowRate N F i else h * (F i j / N i)

lemma susceptibleFlowMatrix_def (h : ℝ) (N : Fin n → ℝ) (F : Matrix (Fin n) (Fin n) ℝ) :
    susceptibleFlowMatrix h N F =
      Matrix.of fun i j ↦ if i = j then 1 - h * outflowRate N F i else h * (F i j / N i) := rfl

@[simp, grind =] theorem susceptibleFlowMatrix_apply (h : ℝ) (N : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    susceptibleFlowMatrix h N F i j =
      if i = j then 1 - h * outflowRate N F i else h * (F i j / N i) := rfl

theorem susceptibleFlowMatrix_diag (h : ℝ) (N : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    susceptibleFlowMatrix h N F i i = 1 - h * outflowRate N F i := by
  simp [susceptibleFlowMatrix_apply]

theorem susceptibleFlowMatrix_of_ne (h : ℝ) (N : Fin n → ℝ)
    (F : Matrix (Fin n) (Fin n) ℝ) {i j : Fin n} (hij : i ≠ j) :
    susceptibleFlowMatrix h N F i j = h * (F i j / N i) := by
  simp [susceptibleFlowMatrix_apply, hij]

/-- Under nonnegative step size, positive populations, nonnegative balanced flows, and
`h * outflowRate N F i ≤ 1`, `susceptibleFlowMatrix h N F` is row-stochastic. -/
theorem susceptibleFlowMatrix_mem_rowStochastic {h : ℝ} {N : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} (hh : 0 ≤ h) (hN : ∀ i, 0 < N i)
    (hF : ∀ i j, 0 ≤ F i j)
    (hbal : ∀ i, ∑ j ∈ Finset.univ.erase i, F i j = ∑ j ∈ Finset.univ.erase i, F j i)
    (hle : ∀ i, h * outflowRate N F i ≤ 1) :
    susceptibleFlowMatrix h N F ∈ Matrix.rowStochastic ℝ (Fin n) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [susceptibleFlowMatrix_diag]; exact sub_nonneg.mpr (hle i)
    · rw [susceptibleFlowMatrix_of_ne h N F hij]
      exact mul_nonneg hh (div_nonneg (hF i j) (hN i).le)
  · rw [← Finset.add_sum_erase Finset.univ (fun j ↦ susceptibleFlowMatrix h N F i j)
      (Finset.mem_univ i), susceptibleFlowMatrix_diag]
    have hsum : ∑ j ∈ Finset.univ.erase i, susceptibleFlowMatrix h N F i j =
        h * outflowRate N F i := by
      rw [Finset.sum_congr rfl fun j hj ↦
        susceptibleFlowMatrix_of_ne h N F (Finset.ne_of_mem_erase hj).symm,
        ← Finset.mul_sum, ← Finset.sum_div, hbal i, ← outflowRate_apply]
    rw [hsum, sub_add_cancel]

/-- Uniform `K`-strong connectivity of `F` implies `K`-window strong connectivity of
`fun k ↦ susceptibleFlowMatrix h N (F k)` for any `h > 0`. -/
theorem isWindowStronglyConnected_susceptibleFlowMatrix {h : ℝ} {N : Fin n → ℝ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {K : ℕ} (hh : 0 < h) (hN : ∀ i, 0 < N i)
    (hF : ∀ k i j, 0 ≤ F k i j) (hconn : IsKStronglyConnectedNetwork N F K) :
    PaperLib.Matrix.IsWindowStronglyConnected (fun k ↦ susceptibleFlowMatrix h N (F k)) K := by
  rw [isKStronglyConnectedNetwork_iff_pos_flow hN hF] at hconn
  rw [PaperLib.Matrix.isWindowStronglyConnected_iff]
  refine ⟨hconn.1, fun k ↦ (hconn.2 k).mono fun u v huv ↦ ?_⟩
  simp only [Digraph.ofArcSet_adj, Set.mem_ofPred_eq, Finset.mem_Ico] at huv ⊢
  obtain ⟨hvu, t, ht, hpos⟩ := huv
  refine ⟨t, ht, ?_⟩
  rw [susceptibleFlowMatrix_of_ne h N (F t) hvu]
  exact mul_pos hh (div_pos hpos (hN v))

end HealthyEquilibriumAndTransition

section GlobalEquilibriumConvergence

variable {n : ℕ}

private lemma tendsto_coord_zero_of_weighted_step_zero {h μ : ℝ} {N : Fin n → ℝ}
    {rate : ℕ → Fin n → ℝ} {comp : ℕ → Fin n → ℝ} (hN : ∀ i, 0 < N i) (hμ : 0 < μ)
    (hcomp_nn : ∀ k i, 0 ≤ comp k i) (hrate_ge : ∀ k i, μ ≤ h * rate k i)
    (hstep0 : Filter.Tendsto (fun k ↦ h * ∑ i : Fin n, N i * rate k i * comp k i)
      Filter.atTop (nhds 0)) (i : Fin n) :
    Filter.Tendsto (fun k ↦ comp k i) Filter.atTop (nhds 0) := by
  have hNiμ : 0 < N i * μ := mul_pos (hN i) hμ
  have hmul : Filter.Tendsto (fun k ↦ (N i * μ) * comp k i) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun k ↦ mul_nonneg hNiμ.le (hcomp_nn k i)) (fun k ↦ ?_) hstep0
    have hterm : N i * μ * comp k i ≤ N i * (h * rate k i) * comp k i :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hrate_ge k i) (hN i).le)
        (hcomp_nn k i)
    have hsum : N i * (h * rate k i) * comp k i ≤
        ∑ j : Fin n, N j * (h * rate k j) * comp k j :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (mul_nonneg (hN j).le
        (le_trans hμ.le (hrate_ge k j))) (hcomp_nn k j)) (Finset.mem_univ i)
    have hrew : h * ∑ j : Fin n, N j * rate k j * comp k j =
        ∑ j : Fin n, N j * (h * rate k j) * comp k j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
    linarith
  have hNi : N i ≠ 0 := (hN i).ne'
  have hμne : μ ≠ 0 := hμ.ne'
  have hfn : (fun k ↦ comp k i) = fun k ↦ (N i * μ)⁻¹ * ((N i * μ) * comp k i) :=
    funext fun k ↦ by field_simp
  rw [hfn]; simpa using hmul.const_mul (N i * μ)⁻¹

/-- Under balanced flows, well-posed parameters, simplex initial state, and uniform positive lower
bounds `μ ≤ h * σ k i, h * δ k i`, both exposed and infected proportions converge to `0` at every
node. -/
theorem tendsto_exposed_and_infected_zero {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n} (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀)
    (hμ : ∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i) :
    ∀ i : Fin n,
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).e i) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).x i) Filter.atTop (nhds 0) := by
  obtain ⟨μ, hμ_pos, hμ_bd⟩ := hμ
  have hzk := fun k ↦ (isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k)
  intro i
  exact ⟨tendsto_coord_zero_of_weighted_step_zero hwp.2.1 hμ_pos (fun k j ↦ (hzk k j).2.1.1)
      (fun k j ↦ (hμ_bd k j).1) (tendsto_weightedExposed_step_zero hbal hwp hz₀) i,
    tendsto_coord_zero_of_weighted_step_zero hwp.2.1 hμ_pos (fun k j ↦ (hzk k j).2.2.1.1)
      (fun k j ↦ (hμ_bd k j).2) (tendsto_weightedInfected_step_zero hbal hwp hz₀) i⟩

/-- Additive perturbation `u k` in the susceptible update equation
`(z (k + 1)).s = susceptibleFlowMatrix h N (F k) *ᵥ (z k).s + u k`. -/
noncomputable def susceptiblePerturbation (h : ℝ) (N : Fin n → ℝ) (β : ℕ → Fin n → ℝ)
    (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ)
    (z : ℕ → PopulationProportions n) (k : ℕ) (i : Fin n) : ℝ :=
  -h * β k i * (z k).x i * (z k).s i +
    h * (outflowRate N (F k) i - nonInfectedTravelProb N (F k) (px k) (z k) i) * (z k).s i +
    h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
      (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) * (z k).s j

lemma susceptiblePerturbation_def (h : ℝ) (N : Fin n → ℝ) (β : ℕ → Fin n → ℝ)
    (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ)
    (z : ℕ → PopulationProportions n) (k : ℕ) (i : Fin n) :
    susceptiblePerturbation h N β F px z k i =
      -h * β k i * (z k).x i * (z k).s i +
        h * (outflowRate N (F k) i - nonInfectedTravelProb N (F k) (px k) (z k) i) * (z k).s i +
        h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
          (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) *
            (z k).s j := rfl

@[simp, grind =] theorem susceptiblePerturbation_apply (h : ℝ) (N : Fin n → ℝ)
    (β : ℕ → Fin n → ℝ) (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ)
    (z : ℕ → PopulationProportions n) (k : ℕ) (i : Fin n) :
    susceptiblePerturbation h N β F px z k i =
      -h * β k i * (z k).x i * (z k).s i +
        h * (outflowRate N (F k) i - nonInfectedTravelProb N (F k) (px k) (z k) i) * (z k).s i +
        h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
          (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) *
            (z k).s j := rfl

/-- Exact perturbed row-stochastic decomposition of the susceptible state along `seirFlowTraj`. -/
theorem seirFlowTraj_s_succ_eq_mulVec_add (h : ℝ) (N : Fin n → ℝ)
    (β σ δ : ℕ → Fin n → ℝ) (F : ℕ → Matrix (Fin n) (Fin n) ℝ) (px : ℕ → Fin n → ℝ)
    (z₀ : PopulationProportions n) (hN : ∀ i, N i ≠ 0) (hF : ∀ k i j, 0 ≤ F k i j)
    (hdiag : ∀ k i, F k i i = 0) (k : ℕ) :
    (seirFlowTraj h N β σ δ F px z₀ (k + 1)).s =
      susceptibleFlowMatrix h N (F k) *ᵥ (seirFlowTraj h N β σ δ F px z₀ k).s +
        susceptiblePerturbation h N β F px (seirFlowTraj h N β σ δ F px z₀) k := by
  ext i
  let z := seirFlowTraj h N β σ δ F px z₀
  rw [Pi.add_apply, seirFlowTraj_succ, seirFlowStep_s, susceptiblePerturbation_apply]
  have hmul : (susceptibleFlowMatrix h N (F k) *ᵥ (z k).s) i =
      (1 - h * outflowRate N (F k) i) * (z k).s i +
        h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
          outflowRate N (F k) j * (z k).s j := by
    rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase Finset.univ
      (fun j ↦ susceptibleFlowMatrix h N (F k) i j * (z k).s j) (Finset.mem_univ i),
      susceptibleFlowMatrix_diag, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hNi : N i ≠ 0 := hN i
    rw [susceptibleFlowMatrix_of_ne h N (F k) (Finset.ne_of_mem_erase hj).symm]
    have hflow := flow_eq_outflowRate_mul_routingWeight_mul_pop (hN j) (fun l ↦ hF k l j)
      (hdiag k j) (i := i)
    have h1 : h * (F k i j / N i) * (z k).s j = h * ((F k i j / N i) * (z k).s j) := by ring
    have h2 : h * ((N j / N i) * routingWeight (F k) i j * outflowRate N (F k) j * (z k).s j) =
        h * (((outflowRate N (F k) j * routingWeight (F k) i j * N j) / N i) * (z k).s j) := by
      field_simp
    rw [h1, h2, ← hflow]
  have hadd : h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
        outflowRate N (F k) j * (z k).s j +
      h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
        (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) * (z k).s j =
      h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
        nonInfectedTravelProb N (F k) (px k) (z k) j * (z k).s j := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 2; ext j; ring
  dsimp only [z] at hmul hadd; linarith

private lemma abs_outflow_sub_travel_mul_s_le {N px : Fin n → ℝ}
    {F : Matrix (Fin n) (Fin n) ℝ} {z : PopulationProportions n} (m : Fin n)
    (hz : IsSimplexState z) (hpx : 0 ≤ px m) (hγ : 0 ≤ outflowRate N F m) :
    |(outflowRate N F m - nonInfectedTravelProb N F px z m) * z.s m| ≤
      (px m + outflowRate N F m) * z.x m := by
  have hzm := (isSimplexState_iff z).mp hz m
  have hm_eq : nonInfectedMass z m = z.s m + z.e m + z.r m := nonInfectedMass_apply z m
  have hm_add : nonInfectedMass z m + z.x m = 1 := by linarith [hzm.2.2.2.2, nodeMass_apply z m]
  by_cases hm0 : nonInfectedMass z m = 0
  · have hs0 : z.s m = 0 := by linarith [hzm.1.1, hzm.2.1.1, hzm.2.2.2.1.1]
    rw [hs0, mul_zero, abs_zero]
    exact mul_nonneg (add_nonneg hpx hγ) hzm.2.2.1.1
  · have hm_pos : 0 < nonInfectedMass z m := lt_of_le_of_ne
      (by linarith [hzm.1.1, hzm.2.1.1, hzm.2.2.2.1.1]) (Ne.symm hm0)
    have hprod : (outflowRate N F m - nonInfectedTravelProb N F px z m) * z.s m =
        (px m - outflowRate N F m) * (z.s m / nonInfectedMass z m) * z.x m := by
      rw [nonInfectedTravelProb_apply]
      have hnum : outflowRate N F m - (outflowRate N F m - px m * z.x m) / nonInfectedMass z m =
          (px m - outflowRate N F m) * z.x m / nonInfectedMass z m := by
        have h1m : nonInfectedMass z m = 1 - z.x m := by linarith
        field_simp; rw [h1m]; ring
      rw [hnum]; ring
    rw [hprod, abs_mul, abs_mul, abs_of_nonneg hzm.2.2.1.1]
    have hdiv_le : |z.s m / nonInfectedMass z m| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hzm.1.1 hm_pos.le), div_le_one hm_pos]
      linarith [hzm.2.1.1, hzm.2.2.2.1.1]
    have habs_sub : |px m - outflowRate N F m| ≤ px m + outflowRate N F m := by
      calc |px m - outflowRate N F m| ≤ |px m| + |outflowRate N F m| := abs_sub _ _
        _ = px m + outflowRate N F m := by rw [abs_of_nonneg hpx, abs_of_nonneg hγ]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul habs_sub hdiv_le (abs_nonneg _)
      (add_nonneg hpx hγ)) hzm.2.2.1.1).trans_eq (by rw [mul_one])

private lemma routingWeight_le_one_of_nonneg {F : Matrix (Fin n) (Fin n) ℝ}
    (hF : ∀ i j, 0 ≤ F i j) (i j : Fin n) : routingWeight F i j ≤ 1 := by
  by_cases hij : i = j
  · subst hij; rw [routingWeight_self]; exact zero_le_one
  · rw [routingWeight_of_ne F hij]
    by_cases hsum : ∑ l ∈ Finset.univ.erase j, F l j = 0
    · rw [hsum, div_zero]; exact zero_le_one
    · exact (div_le_one (lt_of_le_of_ne (Finset.sum_nonneg fun l _ ↦ hF l j)
        (Ne.symm hsum))).mpr (Finset.single_le_sum (fun l _ ↦ hF l j)
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩))

/-- Quantitative `ℓ^∞` bound on `susceptiblePerturbation` along any simplex trajectory in terms
of the current infected coordinates `(z k).x j`. -/
theorem norm_susceptiblePerturbation_le_of_pos [Nonempty (Fin n)] {h : ℝ} {N : Fin n → ℝ}
    {β : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z : ℕ → PopulationProportions n} (hh : 0 < h) (hN : ∀ i, 0 < N i)
    (hF : ∀ k i j, 0 ≤ F k i j) (hpx : ∀ k i, px k i ∈ Set.Icc 0 1)
    (hβ : ∀ k i, 0 ≤ β k i) (hhβ : ∀ k i, h * β k i ≤ 1)
    (hγ_le : ∀ k i, h * outflowRate N (F k) i ≤ 1) (hz : ∀ k, IsSimplexState (z k)) (k : ℕ) :
    ‖susceptiblePerturbation h N β F px z k‖ ≤
      (h + 2) * ∑ j : Fin n,
        (1 + N j / Finset.univ.inf' Finset.univ_nonempty N) * (z k).x j := by
  set Nmin := Finset.univ.inf' Finset.univ_nonempty N
  have hNmin : 0 < Nmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hN i
  have hzk := (isSimplexState_iff _).mp (hz k)
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (Finset.sum_nonneg fun j _ ↦ mul_nonneg
    (add_nonneg zero_le_one (div_nonneg (hN j).le hNmin.le)) (hzk j).2.2.1.1))]
  intro i
  have hmid_bd : ∀ m, h * |(outflowRate N (F k) m -
      nonInfectedTravelProb N (F k) (px k) (z k) m) * (z k).s m| ≤ (h + 1) * (z k).x m := fun m ↦ by
    have h1 := mul_le_mul_of_nonneg_left (abs_outflow_sub_travel_mul_s_le m (hz k) (hpx k m).1
      (outflowRate_nonneg (hN m).le fun l _ ↦ hF k l m)) hh.le
    have hpxm : h * px k m ≤ h := (mul_le_mul_of_nonneg_left (hpx k m).2 hh.le).trans_eq (mul_one _)
    have h3 : (h * px k m + h * outflowRate N (F k) m) * (z k).x m ≤ (h + 1) * (z k).x m :=
      mul_le_mul_of_nonneg_right (by linarith [hγ_le k m]) (hzk m).2.2.1.1
    linarith
  have ht1 : |-h * β k i * (z k).x i * (z k).s i| ≤ (z k).x i := by
    have hhβ_nn : 0 ≤ h * β k i := mul_nonneg hh.le (hβ k i)
    rw [show -h * β k i * (z k).x i * (z k).s i =
        -((h * β k i) * (z k).x i * (z k).s i) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg hhβ_nn (hzk i).2.2.1.1) (hzk i).1.1)]
    exact (mul_le_of_le_one_right (mul_nonneg hhβ_nn (hzk i).2.2.1.1) (hzk i).1.2).trans
      (by simpa using mul_le_mul_of_nonneg_right (hhβ k i) (hzk i).2.2.1.1)
  have ht2 : |h * (outflowRate N (F k) i -
      nonInfectedTravelProb N (F k) (px k) (z k) i) * (z k).s i| ≤ (h + 1) * (z k).x i := by
    rw [mul_assoc, abs_mul, abs_of_pos hh]; exact hmid_bd i
  have ht3 : |h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
      (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) * (z k).s j| ≤
      (h + 1) * ∑ j : Fin n, (N j / Nmin) * (z k).x j := by
    rw [abs_mul, abs_of_pos hh]
    have hsum_abs : |∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
        (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) * (z k).s j| ≤
        ∑ j ∈ Finset.univ.erase i, (N j / Nmin) *
          |(outflowRate N (F k) j - nonInfectedTravelProb N (F k) (px k) (z k) j) * (z k).s j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        have hw_nn : 0 ≤ routingWeight (F k) i j := routingWeight_nonneg fun l _ ↦ hF k l j
        have hrew : (N j / N i) * routingWeight (F k) i j *
            (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) * (z k).s j =
            (N j / N i) * routingWeight (F k) i j * -((outflowRate N (F k) j -
              nonInfectedTravelProb N (F k) (px k) (z k) j) * (z k).s j) := by ring
        rw [hrew, abs_mul, abs_mul, abs_of_nonneg (div_nonneg (hN j).le (hN i).le),
          abs_of_nonneg hw_nn, abs_neg]
        have hcoeff : (N j / N i) * routingWeight (F k) i j ≤ N j / Nmin :=
          (mul_le_mul (div_le_div_of_nonneg_left (hN j).le hNmin
            (Finset.inf'_le N (Finset.mem_univ i))) (routingWeight_le_one_of_nonneg (hF k) i j)
            hw_nn (div_nonneg (hN j).le hNmin.le)).trans_eq (mul_one _)
        exact mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _))
    have hmul_le : h * ∑ j ∈ Finset.univ.erase i, (N j / Nmin) *
        |(outflowRate N (F k) j - nonInfectedTravelProb N (F k) (px k) (z k) j) * (z k).s j| ≤
        ∑ j ∈ Finset.univ.erase i, (h + 1) * ((N j / Nmin) * (z k).x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hrew : h * ((N j / Nmin) *
          |(outflowRate N (F k) j - nonInfectedTravelProb N (F k) (px k) (z k) j) * (z k).s j|) =
          (N j / Nmin) * (h * |(outflowRate N (F k) j -
            nonInfectedTravelProb N (F k) (px k) (z k) j) * (z k).s j|) := by ring
      rw [hrew]
      have h1 := mul_le_mul_of_nonneg_left (hmid_bd j) (div_nonneg (hN j).le hNmin.le)
      linarith
    have hsub_le : ∑ j ∈ Finset.univ.erase i, (h + 1) * ((N j / Nmin) * (z k).x j) ≤
        (h + 1) * ∑ j : Fin n, (N j / Nmin) * (z k).x j := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
        fun j _ _ ↦ mul_nonneg (by linarith) (mul_nonneg (div_nonneg (hN j).le hNmin.le)
          (hzk j).2.2.1.1)
    linarith [mul_le_mul_of_nonneg_left hsum_abs hh.le]
  have habs_add : |susceptiblePerturbation h N β F px z k i| ≤
      |-h * β k i * (z k).x i * (z k).s i| +
      |h * (outflowRate N (F k) i - nonInfectedTravelProb N (F k) (px k) (z k) i) * (z k).s i| +
      |h * ∑ j ∈ Finset.univ.erase i, (N j / N i) * routingWeight (F k) i j *
        (nonInfectedTravelProb N (F k) (px k) (z k) j - outflowRate N (F k) j) *
          (z k).s j| := by
    rw [susceptiblePerturbation_apply]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have h12 : (z k).x i + (h + 1) * (z k).x i = (h + 2) * (z k).x i := by ring
  have hsum1_le : (h + 2) * (z k).x i ≤ (h + 2) * ∑ j : Fin n, (z k).x j :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ (hzk j).2.2.1.1)
      (Finset.mem_univ i)) (by linarith)
  have hsum2_le : (h + 1) * ∑ j : Fin n, (N j / Nmin) * (z k).x j ≤
      (h + 2) * ∑ j : Fin n, (N j / Nmin) * (z k).x j :=
    mul_le_mul_of_nonneg_right (by linarith) (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (hN j).le hNmin.le) (hzk j).2.2.1.1)
  have hsum_split : (h + 2) * ∑ j : Fin n, (1 + N j / Nmin) * (z k).x j =
      (h + 2) * (∑ j : Fin n, (z k).x j) + (h + 2) * ∑ j : Fin n, (N j / Nmin) * (z k).x j := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ext j; ring
  change |susceptiblePerturbation h N β F px z k i| ≤ _; linarith

/-- Vanishing of `susceptiblePerturbation` along any well-posed simplex trajectory under
uniformly positive disease progression/recovery rates and row-stochastic diagonal bounds. -/
theorem tendsto_susceptiblePerturbation_zero {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n} (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀)
    (hμ : ∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i)
    (hγ_le : ∀ k i, h * outflowRate N (F k) i ≤ 1) :
    Filter.Tendsto (susceptiblePerturbation h N β F px (seirFlowTraj h N β σ δ F px z₀))
      Filter.atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact tendsto_pi_nhds.mpr fun i ↦ i.elim0
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have ⟨hh, hN, hF, _, hpx, hpaper, _⟩ := hwp
    have hx_lim := tendsto_exposed_and_infected_zero hbal hwp hz₀ hμ
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦
      norm_susceptiblePerturbation_le_of_pos hh hN hF hpx (fun k i ↦ (hpaper k i).1.le)
        (fun k i ↦ (hpaper k i).2.2.2.1.2) hγ_le (isSimplexState_seirFlowTraj hbal hwp hz₀) k) ?_
    set Nmin := Finset.univ.inf' Finset.univ_nonempty N
    have hsum_tend : ∀ s : Finset (Fin n), Filter.Tendsto
        (fun k ↦ ∑ j ∈ s, (1 + N j / Nmin) * (seirFlowTraj h N β σ δ F px z₀ k).x j)
        Filter.atTop (nhds 0) := fun s ↦ Finset.induction_on s (by simp) fun j s hj ih ↦ by
      simpa [hj] using ((hx_lim j).2.const_mul (1 + N j / Nmin)).add ih
    simpa using (hsum_tend Finset.univ).const_mul (h + 2)

/-- Verification that `k ↦ susceptibleFlowMatrix h N (F k)` satisfies row-stochasticity,
uniform positive entry lower bounds `y`, and `K`-window strong connectivity. -/
theorem susceptibleFlowMatrix_chain_assumptions {h y : ℝ} {N : Fin n → ℝ}
    {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {K : ℕ} (hy_pos : 0 < y) (hh : 0 < h)
    (hN : ∀ i, 0 < N i) (hF : ∀ k i j, 0 ≤ F k i j) (hbal : IsFlowBalanced F)
    (hy_diag : ∀ k i, y ≤ 1 - h * outflowRate N (F k) i)
    (hy_off : ∀ k i j, 0 < F k i j → y ≤ h * (F k i j / N i))
    (hconn : IsKStronglyConnectedNetwork N F K) :
    let Q := fun k ↦ susceptibleFlowMatrix h N (F k)
    (∀ k, Q k ∈ Matrix.rowStochastic ℝ (Fin n)) ∧ (∀ k i, y ≤ Q k i i) ∧
      (∀ k i j, 0 < Q k i j → y ≤ Q k i j) ∧ PaperLib.Matrix.IsWindowStronglyConnected Q K := by
  have hγ_le : ∀ k i, h * outflowRate N (F k) i ≤ 1 := fun k i ↦ by linarith [hy_diag k i]
  have hQ_diag : ∀ k i, y ≤ susceptibleFlowMatrix h N (F k) i i := fun k i ↦ by
    rw [susceptibleFlowMatrix_diag]; exact hy_diag k i
  refine ⟨fun k ↦ susceptibleFlowMatrix_mem_rowStochastic hh.le hN (hF k)
      ((isFlowBalanced_iff F).mp hbal k) (hγ_le k), hQ_diag, fun k i j hij ↦ ?_,
    isWindowStronglyConnected_susceptibleFlowMatrix hh hN hF hconn⟩
  by_cases heq : i = j
  · subst heq; exact hQ_diag k i
  · dsimp only at hij ⊢
    rw [susceptibleFlowMatrix_of_ne h N (F k) heq] at hij ⊢
    exact hy_off k i j
      ((div_pos_iff_of_pos_right (hN i)).mp ((mul_pos_iff_of_pos_left hh).mp hij))

/-- Under balanced flows, well-posed parameters, simplex initial state, uniform positive disease
progression/recovery lower bounds `μ ≤ h * σ k i, h * δ k i`, uniform positive diagonal and
nonzero-coupling entry bounds `y > 0`, and `K`-strong connectivity of `F`, every trajectory
converges to a homogeneous healthy equilibrium `(α 1, 0, 0, (1 - α) 1)` with `α ∈ [0, 1]`. -/
theorem theorem1_equilibrium_convergence {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n} {K : ℕ} (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀)
    (hμ : ∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i)
    (hy : ∃ y : ℝ, 0 < y ∧ (∀ k i, y ≤ 1 - h * outflowRate N (F k) i) ∧
      (∀ k i j, 0 < F k i j → y ≤ h * (F k i j / N i)))
    (hconn : IsKStronglyConnectedNetwork N F K) :
    ∃ α : ℝ, α ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ i : Fin n,
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).s i) Filter.atTop (nhds α) ∧
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).e i) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).x i) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).r i) Filter.atTop
        (nhds (1 - α)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun i ↦ i.elim0⟩
  · have hne : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have ⟨hh, hN, hF, hdiag, _, _, _⟩ := hwp
    obtain ⟨y, hy_pos, hy_diag, hy_off⟩ := hy
    have hγ_le : ∀ k i, h * outflowRate N (F k) i ≤ 1 := fun k i ↦ by linarith [hy_diag k i]
    let Q : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ susceptibleFlowMatrix h N (F k)
    obtain ⟨hQ, hQ_diag, hQ_pos, hconnQ⟩ :=
      susceptibleFlowMatrix_chain_assumptions hy_pos hh hN hF hbal hy_diag hy_off hconn
    have hs_eq : ∀ k, (seirFlowTraj h N β σ δ F px z₀ (k + 1)).s =
        Q k *ᵥ (seirFlowTraj h N β σ δ F px z₀ k).s +
          susceptiblePerturbation h N β F px (seirFlowTraj h N β σ δ F px z₀) k :=
      fun k ↦ seirFlowTraj_s_succ_eq_mulVec_add h N β σ δ F px z₀
        (fun i ↦ (hN i).ne') hF hdiag k
    have hu_lim := tendsto_susceptiblePerturbation_zero hbal hwp hz₀ hμ hγ_le
    obtain ⟨S, hS_mem, hS_lim⟩ := exists_tendsto_weightedSusceptible hbal hwp hz₀
    have hW_pos : 0 < ∑ j : Fin n, N j := Finset.sum_pos (fun j _ ↦ hN j) Finset.univ_nonempty
    refine ⟨S / ∑ j : Fin n, N j,
      ⟨div_nonneg hS_mem.1 hW_pos.le, (div_le_one hW_pos).mpr hS_mem.2⟩, fun i ↦ ?_⟩
    have hs_lim : Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).s i)
        Filter.atTop (nhds (S / ∑ j : Fin n, N j)) :=
      PaperLib.Matrix.tendsto_coord_of_mulVec_add_of_weighted_sum hQ hy_pos hQ_diag hQ_pos hconnQ
        hs_eq hu_lim hN (by simpa [weightedSusceptible_apply] using hS_lim) i
    have hex_lim := tendsto_exposed_and_infected_zero hbal hwp hz₀ hμ i
    have hr_eq : (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).r i) =
        fun k ↦ 1 - (seirFlowTraj h N β σ δ F px z₀ k).s i -
          (seirFlowTraj h N β σ δ F px z₀ k).e i - (seirFlowTraj h N β σ δ F px z₀ k).x i := by
      ext k
      have hmass :=
        ((isSimplexState_iff _).mp (isSimplexState_seirFlowTraj hbal hwp hz₀ k) i).2.2.2.2
      rw [nodeMass_apply] at hmass; linarith
    have hr_lim : Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).r i)
        Filter.atTop (nhds (1 - S / ∑ j : Fin n, N j)) := by
      rw [hr_eq]; simpa using ((tendsto_const_nhds.sub hs_lim).sub hex_lim.1).sub hex_lim.2
    exact ⟨hs_lim, hex_lim.1, hex_lim.2, hr_lim⟩

/-- Corollary of `theorem1_equilibrium_convergence` including the paper's active-seed hypothesis
`∃ i, z₀.x i ∈ Set.Ioc 0 1 ∨ z₀.e i ∈ Set.Ioc 0 1`, yielding `α ∈ Set.Ico (0 : ℝ) 1`. -/
theorem theorem1_equilibrium_convergence_with_active_seed {h : ℝ} {N : Fin n → ℝ}
    {β σ δ : ℕ → Fin n → ℝ} {F : ℕ → Matrix (Fin n) (Fin n) ℝ} {px : ℕ → Fin n → ℝ}
    {z₀ : PopulationProportions n} {K : ℕ} (hbal : IsFlowBalanced F)
    (hwp : IsWellPosedParams h N β σ δ F px z₀) (hz₀ : IsSimplexState z₀)
    (hseed : ∃ i : Fin n, z₀.x i ∈ Set.Ioc 0 1 ∨ z₀.e i ∈ Set.Ioc 0 1)
    (hμ : ∃ μ : ℝ, 0 < μ ∧ ∀ k i, μ ≤ h * σ k i ∧ μ ≤ h * δ k i)
    (hy : ∃ y : ℝ, 0 < y ∧ (∀ k i, y ≤ 1 - h * outflowRate N (F k) i) ∧
      (∀ k i j, 0 < F k i j → y ≤ h * (F k i j / N i)))
    (hconn : IsKStronglyConnectedNetwork N F K) :
    ∃ α : ℝ, α ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ i : Fin n,
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).s i) Filter.atTop (nhds α) ∧
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).e i) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).x i) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun k ↦ (seirFlowTraj h N β σ δ F px z₀ k).r i) Filter.atTop
        (nhds (1 - α)) := by
  obtain ⟨α, hα, hlim⟩ := theorem1_equilibrium_convergence hbal hwp hz₀ hμ hy hconn
  obtain ⟨i₀, hi₀⟩ := hseed
  have hN := hwp.2.1
  have hz₀_spec := (isSimplexState_iff _).mp hz₀
  have hsi₀_lt : z₀.s i₀ < 1 := by
    have hm := (hz₀_spec i₀).2.2.2.2; rw [nodeMass_apply] at hm
    rcases hi₀ with hx | he
    · linarith [hx.1, (hz₀_spec i₀).2.1.1, (hz₀_spec i₀).2.2.2.1.1]
    · linarith [he.1, (hz₀_spec i₀).2.2.1.1, (hz₀_spec i₀).2.2.2.1.1]
  have hSw_lt : weightedSusceptible N z₀ < ∑ j : Fin n, N j := by
    rw [weightedSusceptible_apply]
    refine Finset.sum_lt_sum (fun j _ ↦ mul_le_of_le_one_right (hN j).le (hz₀_spec j).1.2)
      ⟨i₀, Finset.mem_univ i₀, mul_lt_of_lt_one_right (hN i₀) hsi₀_lt⟩
  have hW_pos : 0 < ∑ j : Fin n, N j :=
    Finset.sum_pos (fun j _ ↦ hN j) ⟨i₀, Finset.mem_univ i₀⟩
  have hsum_lim : Filter.Tendsto
      (fun k ↦ weightedSusceptible N (seirFlowTraj h N β σ δ F px z₀ k))
      Filter.atTop (nhds ((∑ j : Fin n, N j) * α)) := by
    simp_rw [weightedSusceptible_apply, Finset.sum_mul]
    have hfin : ∀ s : Finset (Fin n), Filter.Tendsto
        (fun k ↦ ∑ j ∈ s, N j * (seirFlowTraj h N β σ δ F px z₀ k).s j)
        Filter.atTop (nhds (∑ j ∈ s, N j * α)) := fun s ↦
      Finset.induction_on s (by simp) fun j s hj ih ↦ by
        simpa [hj] using ((hlim j).1.const_mul (N j)).add ih
    exact hfin Finset.univ
  have hle_Sw : (∑ j : Fin n, N j) * α ≤ weightedSusceptible N z₀ :=
    le_of_tendsto hsum_lim (Filter.Eventually.of_forall fun k ↦ by
      simpa [seirFlowTraj_zero] using weightedSusceptible_antitone hbal hwp hz₀ (Nat.zero_le k))
  have hα_lt : α < 1 := by
    by_contra hge; push Not at hge
    linarith [le_mul_of_one_le_right hW_pos.le hge]
  exact ⟨α, ⟨hα.1, hα_lt⟩, hlim⟩

end GlobalEquilibriumConvergence

end Papers.arxiv_2104_07600
