module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlo Alfano, Patrick Rebeschini,
   "Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement Learning",
   arXiv:2109.11692 (v1), https://arxiv.org/abs/2109.11692. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_11692.ValueDecay

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Nonlocal-Policy Spatial Decay Extension and Proposition 6 Counterexamples

Extension of Proposition 6 to general nonlocal policies under single-site
Dobrushin policy row-sum sensitivity, together with genuine multi-agent MDP counterexamples
witnessing the three statement and proof discrepancies in Proposition 6 of Carlo Alfano and Patrick
Rebeschini, *"Dimension-Free Rates for Natural Policy Gradient in Multi-Agent Reinforcement
Learning"* (`arXiv:2109.11692v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2109_11692.qExpDecay_of_dobrushin_policyRow`,
  `Papers.arxiv_2109_11692.vExpDecay_of_dobrushin_policyRow`: general nonlocal-policy exponential
  decay for $Q^\pi_k$ and $V^\pi_k$ under single-site policy sensitivity row-sum decay
  $\sum_{j \in \mathcal{K}} e^{\beta d(i, j)} D_{ij} \le \xi_{\mathrm{row}}$ and coupled
  contraction $\gamma \rho (1 + \xi_{\mathrm{row}}) < 1$.
- `Papers.arxiv_2109_11692.prop6_unrepaired_formula_counterexample`,
  `Papers.arxiv_2109_11692.prop6_zero_rho_and_nonlocal_counterexamples`: genuine multi-agent MDP
  counterexamples witnessing the unrepaired denominator $1 - \gamma(\rho + \xi) < 0$, the $t = 0$
  reward variation at $\rho = 0$, and nonlocal-policy failure of the uncoupled $\gamma \rho$ rate.

## Source correspondence

Corresponds to `MARL_NPG.tex` (`arXiv:2109.11692v1`):
- Section 2.2 and Appendix B.2 (proof of Proposition 6).

## Formalization Notes

Formalizes the genuine-carrier counterexamples and nonlocal-policy extension documented in
`README.md#formalization-notes` for Proposition 6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory SimpleGraph
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2109_11692

/-! ### General Nonlocal Policy Exponential Decay under Dobrushin Policy Sensitivity -/

section NonlocalPolicyRowDecay

variable {K : Type*} [Fintype K] [DecidableEq K]
variable {S : K → Type*} [∀ k, Fintype (S k)]
variable {A : K → Type*} [∀ k, Fintype (A k)]

private lemma siteOsc_randPolicyBellmanOp_iterate_succ_le_policyRow
    {G : SimpleGraph K}
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C D : K → K → ℝ} {β ρ : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hD_nn : ∀ i j, 0 ≤ D i j)
    (hD : ∀ (i j : K) (s : GlobalState S) (s'_j : S j),
      ProbabilityTheory.probTvDist
        (π i s).toMeasure
        (π i (ProbabilityTheory.updateCoord s j s'_j)).toMeasure ≤ D i j)
    (k : K) (T : ℕ) (j : K) :
    let v_T := (ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0
    let B_T : K → ℝ := fun i ↦ (if i = k then (1 : ℝ) else 0) +
      γ * ∑ m : K, C m i * ProbabilityTheory.siteOsc v_T m
    ProbabilityTheory.siteOsc
        ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
          (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T + 1] 0) j ≤
      B_T j + ∑ i : K, D i j * B_T i := by
  rw [dobrushinDynamicsAssm_def] at hdyn
  obtain ⟨hC_nn, _, _, _, hC, _⟩ := hdyn
  let v_T := (ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
    (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0
  let B_T : K → ℝ := fun i ↦ (if i = k then (1 : ℝ) else 0) +
    γ * ∑ m : K, C m i * ProbabilityTheory.siteOsc v_T m
  let bVal := ProbabilityTheory.bellmanActionVal (globalTrans P)
    (fun s' a' ↦ r_rew k (s' k) (a' k)) γ v_T
  have hB_nn : ∀ i : K, 0 ≤ B_T i := fun i ↦
    add_nonneg (by split_ifs <;> norm_num) (mul_nonneg hγ₀
      (Finset.sum_nonneg fun m _ ↦ mul_nonneg (hC_nn m i) (ProbabilityTheory.siteOsc_nonneg _ m)))
  have hrhs_nn : 0 ≤ B_T j + ∑ i : K, D i j * B_T i :=
    add_nonneg (hB_nn j) (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD_nn i j) (hB_nn i))
  refine ProbabilityTheory.siteOsc_le_of_forall hrhs_nn fun x x' hxx' ↦ ?_
  have hv_rng := randPolicyBellmanOp_iterate_zero_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k T
  have hbVal_rng : ∀ a : GlobalAction A, 0 ≤ bVal x a ∧ bVal x a ≤ 1 / (1 - γ) :=
    bellmanActionVal_nonneg_and_le P r_rew hγ₀ hγ₁ hr hv_rng k x
  have hbVal_state : ∀ a : GlobalAction A, |bVal x a - bVal x' a| ≤ B_T j := fun a ↦
    abs_bellmanActionVal_sub_le_of_eq_outside P r_rew hγ₀ hC hr hv_rng k j hxx' (fun _ _ ↦ rfl)
  have hbVal_act_osc : ∀ i : K, ProbabilityTheory.siteOsc (fun a ↦ bVal x a) i ≤ B_T i :=
    fun i ↦ ProbabilityTheory.siteOsc_le_of_forall (hB_nn i) fun a a' haa' ↦
      abs_bellmanActionVal_sub_le_of_eq_outside P r_rew hγ₀ hC hr hv_rng k i (fun _ _ ↦ rfl) haa'
  change |((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T + 1] 0) x -
    ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
      (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T + 1] 0) x'| ≤
      B_T j + ∑ i : K, D i j * B_T i
  rw [Function.iterate_succ_apply', randPolicyBellmanOp_apply, randPolicyBellmanOp_apply]
  change |∑ a : GlobalAction A, (globalPolicy π x a).toReal * bVal x a -
      ∑ a : GlobalAction A, (globalPolicy π x' a).toReal * bVal x' a| ≤ _
  have hsplit :
      ∑ a : GlobalAction A, (globalPolicy π x a).toReal * bVal x a -
        ∑ a : GlobalAction A, (globalPolicy π x' a).toReal * bVal x' a =
      ∑ a : GlobalAction A, (globalPolicy π x' a).toReal * (bVal x a - bVal x' a) +
        (∑ a : GlobalAction A, (globalPolicy π x a).toReal * bVal x a -
          ∑ a : GlobalAction A, (globalPolicy π x' a).toReal * bVal x a) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  rw [hsplit]
  have hterm_state :
      |∑ a : GlobalAction A, (globalPolicy π x' a).toReal * (bVal x a - bVal x' a)| ≤ B_T j := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ a : GlobalAction A, |(globalPolicy π x' a).toReal * (bVal x a - bVal x' a)|
          ≤ ∑ a : GlobalAction A, (globalPolicy π x' a).toReal * B_T j := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
            exact mul_le_mul_of_nonneg_left (hbVal_state a) ENNReal.toReal_nonneg
      _ = B_T j := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
  have hterm_pol :
      |∑ a : GlobalAction A, (globalPolicy π x a).toReal * bVal x a -
        ∑ a : GlobalAction A, (globalPolicy π x' a).toReal * bVal x a| ≤
        ∑ i : K, D i j * B_T i := by
    rw [globalPolicy_def, globalPolicy_def]
    refine (abs_expectation_prodPMF_sub_le (fun i ↦ π i x) (fun i ↦ π i x') hbVal_rng).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hx' : x' = ProbabilityTheory.updateCoord x j (x' j) :=
      ProbabilityTheory.eq_updateCoord_of_eq_outside fun m hm ↦ (hxx' m hm).symm
    have htv_i : ProbabilityTheory.probTvDist (π i x).toMeasure (π i x').toMeasure ≤ D i j := by
      rw [hx']; exact hD i j x (x' j)
    exact mul_le_mul htv_i (hbVal_act_osc i) (ProbabilityTheory.siteOsc_nonneg _ i) (hD_nn i j)
  exact (abs_add_le _ _).trans (add_le_add hterm_state hterm_pol)

private lemma sum_exp_mul_siteOsc_localValue_le_policyRow
    {G : SimpleGraph K} (hconn : G.Connected)
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C D : K → K → ℝ} {β ρ ξ_row : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hD_nn : ∀ i j, 0 ≤ D i j) (hξ_row : 0 ≤ ξ_row)
    (hD : ∀ (i j : K) (s : GlobalState S) (s'_j : S j),
      ProbabilityTheory.probTvDist
        (π i s).toMeasure
        (π i (ProbabilityTheory.updateCoord s j s'_j)).toMeasure ≤ D i j)
    (hD_row : ∀ i : K, ∑ j : K, Real.exp (β * (G.dist i j : ℝ)) * D i j ≤ ξ_row)
    (hcontr : γ * ρ * (1 + ξ_row) < 1)
    (k : K) :
    ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
      ProbabilityTheory.siteOsc (localValue P r_rew hγ₀ hγ₁ π k) j ≤
      (1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row)) := by
  have hdyn' := hdyn
  rw [dobrushinDynamicsAssm_def] at hdyn'
  obtain ⟨hC_nn, hβ, hρ, _, _, hrow⟩ := hdyn'
  have h1m : 0 < 1 - γ * ρ * (1 + ξ_row) := sub_pos.mpr hcontr
  have hv_T_weighted : ∀ T : ℕ,
      ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
        ProbabilityTheory.siteOsc
          ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
            (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0) j ≤
        (1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row)) := by
    intro T
    induction T with
    | zero =>
      have hzero : ∀ j : K,
          ProbabilityTheory.siteOsc
            ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
              (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[0] 0) j = 0 := fun j ↦
        le_antisymm (ProbabilityTheory.siteOsc_le_of_forall le_rfl fun _ _ _ ↦ by simp)
          (ProbabilityTheory.siteOsc_nonneg _ j)
      simp only [hzero, mul_zero, Finset.sum_const_zero]
      exact div_nonneg (by linarith) h1m.le
    | succ T ihT =>
      let v_T := (ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
        (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T] 0
      let B_T : K → ℝ := fun i ↦ (if i = k then (1 : ℝ) else 0) +
        γ * ∑ m : K, C m i * ProbabilityTheory.siteOsc v_T m
      have hB_nn : ∀ i : K, 0 ≤ B_T i := fun i ↦
        add_nonneg (by split_ifs <;> norm_num) (mul_nonneg hγ₀
          (Finset.sum_nonneg fun m _ ↦
            mul_nonneg (hC_nn m i) (ProbabilityTheory.siteOsc_nonneg _ m)))
      have hWB : ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * B_T j ≤
          1 + γ * ρ * ∑ m : K, Real.exp (β * (G.dist k m : ℝ)) *
            ProbabilityTheory.siteOsc v_T m := by
        calc
          ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * B_T j
              = 1 + γ * ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
                  ∑ m : K, C m j * ProbabilityTheory.siteOsc v_T m := by
                dsimp only [B_T]
                simp_rw [mul_add, Finset.sum_add_distrib]
                congr 1
                · rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk])
                    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
                  simp [SimpleGraph.dist_self]
                · rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 1 + γ * ((∑ m : K, Real.exp (β * (G.dist k m : ℝ)) *
                ProbabilityTheory.siteOsc v_T m) * ρ) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left
                (weighted_dobrushin_step hconn hβ hC_nn hrow (ProbabilityTheory.siteOsc v_T)
                  (fun m ↦ ProbabilityTheory.siteOsc_nonneg v_T m) k) hγ₀)
          _ = 1 + γ * ρ * ∑ m : K, Real.exp (β * (G.dist k m : ℝ)) *
                ProbabilityTheory.siteOsc v_T m := by ring
      calc
        ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
            ProbabilityTheory.siteOsc
              ((ProbabilityTheory.randPolicyBellmanOp (globalTrans P)
                (fun s' a' ↦ r_rew k (s' k) (a' k)) γ (globalPolicy π))^[T + 1] 0) j
            ≤ ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) *
                (B_T j + ∑ i : K, D i j * B_T i) :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                (siteOsc_randPolicyBellmanOp_iterate_succ_le_policyRow P r_rew hγ₀ hγ₁ hdyn hr
                  π hD_nn hD k T j)
                (Real.exp_nonneg _)
        _ = (∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * B_T j) +
              ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * ∑ i : K, D i j * B_T i := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ (∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * B_T j) +
              (∑ i : K, Real.exp (β * (G.dist k i : ℝ)) * B_T i) * ξ_row :=
            add_le_add le_rfl
              (weighted_dobrushin_step hconn hβ hD_nn hD_row B_T hB_nn k)
        _ = (1 + ξ_row) * ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * B_T j := by ring
        _ ≤ (1 + ξ_row) * (1 + γ * ρ *
              ∑ m : K, Real.exp (β * (G.dist k m : ℝ)) * ProbabilityTheory.siteOsc v_T m) :=
            mul_le_mul_of_nonneg_left hWB (by linarith)
        _ ≤ (1 + ξ_row) * (1 + γ * ρ * ((1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row)))) :=
            mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left ihT (mul_nonneg hγ₀ hρ)))
              (by linarith)
        _ = (1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row)) := by
            rw [eq_div_iff h1m.ne']
            calc
              (1 + ξ_row) * (1 + γ * ρ * ((1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row)))) *
                  (1 - γ * ρ * (1 + ξ_row))
                  = (1 + ξ_row) * ((1 - γ * ρ * (1 + ξ_row)) +
                      γ * ρ * (((1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row))) *
                        (1 - γ * ρ * (1 + ξ_row)))) := by ring
              _ = (1 + ξ_row) * ((1 - γ * ρ * (1 + ξ_row)) + γ * ρ * (1 + ξ_row)) := by
                  rw [div_mul_cancel₀ _ h1m.ne']
              _ = 1 + ξ_row := by ring
  exact sum_mul_siteOsc_le_of_tendsto
    (tendsto_randPolicyBellmanOp_iterate_zero P r_rew hγ₀ hγ₁ π k)
    (fun T ↦ ⟨1 / (1 - γ), fun y ↦ by
      have hb := randPolicyBellmanOp_iterate_zero_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k T y
      rw [abs_of_nonneg hb.1]; exact hb.2⟩)
    (fun _ ↦ Real.exp_nonneg _) hv_T_weighted

/-- **General Nonlocal-Policy Q-Function Exponential Decay** — Without local-state policy
restrictions, if single-site policy perturbations satisfy
$d_{\mathrm{TV}}(\pi_i(\cdot \mid s), \pi_i(\cdot \mid s^{j \leftarrow s'_j})) \le D_{ij}$ with
weighted row-sum bound $\sum_{j \in \mathcal{K}} e^{\beta d(i, j)} D_{ij} \le \xi_{\mathrm{row}}$
and coupled contraction $\gamma \rho (1 + \xi_{\mathrm{row}}) < 1$, then $Q^\pi_k$ satisfies the
$(c, \psi)$-exponential decay property with
$$c = \frac{\gamma \rho (1 + \xi_{\mathrm{row}}) e^\beta}{1 - \gamma \rho (1 + \xi_{\mathrm{row}})},
\qquad \psi = e^{-\beta}.$$ -/
theorem qExpDecay_of_dobrushin_policyRow
    {G : SimpleGraph K} (hconn : G.Connected)
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C D : K → K → ℝ} {β ρ ξ_row : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hD_nn : ∀ i j, 0 ≤ D i j) (hξ_row : 0 ≤ ξ_row)
    (hD : ∀ (i j : K) (s : GlobalState S) (s'_j : S j),
      ProbabilityTheory.probTvDist
        (π i s).toMeasure
        (π i (ProbabilityTheory.updateCoord s j s'_j)).toMeasure ≤ D i j)
    (hD_row : ∀ i : K, ∑ j : K, Real.exp (β * (G.dist i j : ℝ)) * D i j ≤ ξ_row)
    (hcontr : γ * ρ * (1 + ξ_row) < 1) :
    QExpDecayProp G P r_rew hγ₀ hγ₁ π
      (γ * ρ * (1 + ξ_row) * Real.exp β / (1 - γ * ρ * (1 + ξ_row))) (Real.exp (-β)) := by
  have hdyn' := hdyn
  rw [dobrushinDynamicsAssm_def] at hdyn'
  obtain ⟨_, hβ, hρ, _, _, _⟩ := hdyn'
  have h1m : 0 < 1 - γ * ρ * (1 + ξ_row) := sub_pos.mpr hcontr
  rw [qExpDecayProp_def]
  intro k rad s s' a a' hs ha
  have hsk : s k = s' k := hs k (self_mem_ball G k rad)
  have hak : a k = a' k := ha k (self_mem_ball G k rad)
  rw [localQ_eq_add_sum, localQ_eq_add_sum, hsk, hak, add_sub_add_left_eq_sub, ← mul_sub,
    abs_mul, abs_of_nonneg hγ₀]
  rcases (ballCompl G k rad).eq_empty_or_nonempty with hemp | hJ
  · have hs_eq : s = s' := funext fun j ↦ hs j <| notMem_ballCompl_iff.mp <| by simp [hemp]
    have ha_eq : a = a' := funext fun j ↦ ha j <| notMem_ballCompl_iff.mp <| by simp [hemp]
    rw [hs_eq, ha_eq, sub_self, abs_zero, mul_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hγ₀ hρ) (by linarith))
      (Real.exp_nonneg _)) h1m.le) (pow_nonneg (Real.exp_nonneg _) _)
  · have hsp_s : ProbabilityTheory.spliceConfig (ballCompl G k rad) s' s = s' :=
      ProbabilityTheory.spliceConfig_eq_left_of_eq_outside fun j hj ↦
        (hs j (notMem_ballCompl_iff.mp hj)).symm
    have hsp_a : ProbabilityTheory.spliceConfig (ballCompl G k rad) a' a = a' :=
      ProbabilityTheory.spliceConfig_eq_left_of_eq_outside fun j hj ↦
        (ha j (notMem_ballCompl_iff.mp hj)).symm
    let V := localValue P r_rew hγ₀ hγ₁ π k
    have hV_osc := sum_exp_mul_siteOsc_localValue_le_policyRow hconn P r_rew hγ₀ hγ₁ hdyn hr
      π hD_nn hξ_row hD hD_row hcontr k
    have htv_i : ∀ i : K,
        ProbabilityTheory.probTvDist (P i s a).toMeasure (P i s' a').toMeasure ≤
          ρ * Real.exp (-β * (setDist G (ballCompl G k rad) hJ i : ℝ)) := fun i ↦ by
      rw [ProbabilityTheory.probTvDist_comm, ← hsp_s, ← hsp_a]
      exact probTvDist_mdpTrans_splice_le_exp G P hdyn (ballCompl G k rad) hJ i s' s a' a
    have hdist_ineq : ∀ i : K,
        (rad : ℝ) - (G.dist k i : ℝ) ≤
          (setDist G (ballCompl G k rad) hJ i : ℝ) := fun i ↦ by
      have hsub : rad - G.dist k i ≤ setDist G (ballCompl G k rad) hJ i := by
        rw [le_setDist_iff]; intro j hj
        have h1 : rad < G.dist k j := mem_ballCompl_iff.mp hj
        have h2 : G.dist k j ≤ G.dist k i + G.dist i j := hconn.dist_triangle
        have h3 : G.dist i j = G.dist j i := G.dist_comm
        omega
      have hnat : rad ≤ G.dist k i + setDist G (ballCompl G k rad) hJ i := by omega
      have hreal : (rad : ℝ) ≤
          (G.dist k i : ℝ) + (setDist G (ballCompl G k rad) hJ i : ℝ) := by exact_mod_cast hnat
      linarith
    have htrans_diff :
        |∑ u : GlobalState S, (globalTrans P s a u).toReal * V u -
          ∑ u : GlobalState S, (globalTrans P s' a' u).toReal * V u| ≤
          (ρ * Real.exp (-β * (rad : ℝ))) * ((1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row))) := by
      rw [globalTrans_def, globalTrans_def]
      refine (abs_expectation_prodPMF_sub_le (fun i ↦ P i s a) (fun i ↦ P i s' a')
        (localValue_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k)).trans ?_
      calc
        ∑ i : K, ProbabilityTheory.probTvDist (P i s a).toMeasure (P i s' a').toMeasure *
            ProbabilityTheory.siteOsc V i
            ≤ ∑ i : K, (ρ * Real.exp (-β * (setDist G (ballCompl G k rad) hJ i : ℝ))) *
                ProbabilityTheory.siteOsc V i :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (htv_i i)
                (ProbabilityTheory.siteOsc_nonneg V i)
        _ ≤ ∑ i : K, (ρ * Real.exp (-β * (rad : ℝ))) *
              (Real.exp (β * (G.dist k i : ℝ)) * ProbabilityTheory.siteOsc V i) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hexp : Real.exp (-β * (setDist G (ballCompl G k rad) hJ i : ℝ)) ≤
                Real.exp (-β * (rad : ℝ)) * Real.exp (β * (G.dist k i : ℝ)) := by
              rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; have := hdist_ineq i; nlinarith
            exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hρ)
              (ProbabilityTheory.siteOsc_nonneg V i)).trans_eq (by ring)
        _ = (ρ * Real.exp (-β * (rad : ℝ))) *
              ∑ i : K, Real.exp (β * (G.dist k i : ℝ)) * ProbabilityTheory.siteOsc V i :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (ρ * Real.exp (-β * (rad : ℝ))) * ((1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row))) :=
            mul_le_mul_of_nonneg_left hV_osc (mul_nonneg hρ (Real.exp_nonneg _))
    have hexp_shift : Real.exp (-β * (rad : ℝ)) = Real.exp β * Real.exp (-β) ^ (rad + 1) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    exact (mul_le_mul_of_nonneg_left htrans_diff hγ₀).trans_eq (by rw [hexp_shift]; ring)

/-- **General Nonlocal-Policy Value-Function Exponential Decay** — Under single-site policy
sensitivity row-sum decay
$\sum_{j \in \mathcal{K}} e^{\beta d(i, j)} D_{ij} \le \xi_{\mathrm{row}}$ and coupled contraction
$\gamma \rho (1 + \xi_{\mathrm{row}}) < 1$, the value functions $V^\pi_k$ satisfy the
$(c', \phi)$-exponential decay property with
$$c' = \frac{1 + \xi_{\mathrm{row}}}{1 - \gamma \rho (1 + \xi_{\mathrm{row}})},
\qquad \phi = e^{-\beta}.$$ -/
theorem vExpDecay_of_dobrushin_policyRow
    {G : SimpleGraph K} (hconn : G.Connected)
    [∀ k, MeasurableSpace (S k)] [∀ k, MeasurableSingletonClass (S k)]
    [∀ k, MeasurableSpace (A k)] [∀ k, MeasurableSingletonClass (A k)]
    (P : ∀ k, GlobalState S → GlobalAction A → PMF (S k))
    (r_rew : ∀ k, S k → A k → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {C D : K → K → ℝ} {β ρ ξ_row : ℝ}
    (hdyn : DobrushinDynamicsAssm G P γ C β ρ)
    (hr : ∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1)
    (π : ∀ k, GlobalState S → PMF (A k))
    (hD_nn : ∀ i j, 0 ≤ D i j) (hξ_row : 0 ≤ ξ_row)
    (hD : ∀ (i j : K) (s : GlobalState S) (s'_j : S j),
      ProbabilityTheory.probTvDist
        (π i s).toMeasure
        (π i (ProbabilityTheory.updateCoord s j s'_j)).toMeasure ≤ D i j)
    (hD_row : ∀ i : K, ∑ j : K, Real.exp (β * (G.dist i j : ℝ)) * D i j ≤ ξ_row)
    (hcontr : γ * ρ * (1 + ξ_row) < 1) :
    VExpDecayProp G P r_rew hγ₀ hγ₁ π
      ((1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row))) (Real.exp (-β)) := by
  have hdyn' := hdyn
  rw [dobrushinDynamicsAssm_def] at hdyn'
  obtain ⟨_, hβ, _, _, _, _⟩ := hdyn'
  rw [vExpDecayProp_def]
  intro k rad s s' hs
  let V := localValue P r_rew hγ₀ hγ₁ π k
  have hV_bdd : ∃ M : ℝ, ∀ x : GlobalState S, |V x| ≤ M :=
    ⟨1 / (1 - γ), fun x ↦ by
      have hb := localValue_nonneg_and_le P r_rew hγ₀ hγ₁ hr π k x
      rw [abs_of_nonneg hb.1]; exact hb.2⟩
  have hout : ∀ j : K, j ∉ ballCompl G k rad → s j = s' j := fun j hj ↦
    hs j (notMem_ballCompl_iff.mp hj)
  have htele := ProbabilityTheory.abs_sub_le_sum_siteOsc_of_eq_outside (g := V) hV_bdd hout
  have hweighted :
      Real.exp (β * ((rad + 1 : ℕ) : ℝ)) *
        ∑ j ∈ ballCompl G k rad, ProbabilityTheory.siteOsc V j ≤
        (1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row)) := by
    rw [Finset.mul_sum]
    calc
      ∑ j ∈ ballCompl G k rad,
          Real.exp (β * ((rad + 1 : ℕ) : ℝ)) * ProbabilityTheory.siteOsc V j
          ≤ ∑ j ∈ ballCompl G k rad,
              Real.exp (β * (G.dist k j : ℝ)) * ProbabilityTheory.siteOsc V j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hlt : rad < G.dist k j := mem_ballCompl_iff.mp hj
            have hle : ((rad + 1 : ℕ) : ℝ) ≤ (G.dist k j : ℝ) := by exact_mod_cast hlt
            exact mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle hβ))
              (ProbabilityTheory.siteOsc_nonneg V j)
      _ ≤ ∑ j : K, Real.exp (β * (G.dist k j : ℝ)) * ProbabilityTheory.siteOsc V j :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦
            mul_nonneg (Real.exp_nonneg _) (ProbabilityTheory.siteOsc_nonneg V j)
      _ ≤ (1 + ξ_row) / (1 - γ * ρ * (1 + ξ_row)) :=
          sum_exp_mul_siteOsc_localValue_le_policyRow hconn P r_rew hγ₀ hγ₁ hdyn hr
            π hD_nn hξ_row hD hD_row hcontr k
  have hfactor :
      ∑ j ∈ ballCompl G k rad, ProbabilityTheory.siteOsc V j =
        (Real.exp (β * ((rad + 1 : ℕ) : ℝ)) *
          ∑ j ∈ ballCompl G k rad, ProbabilityTheory.siteOsc V j) *
          Real.exp (-β) ^ (rad + 1) := by
    rw [← Real.exp_nat_mul, mul_comm (Real.exp (β * _)), mul_assoc, ← Real.exp_add]
    have hzero : β * ((rad + 1 : ℕ) : ℝ) + ((rad + 1 : ℕ) : ℝ) * -β = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one]
  exact htele.trans <| hfactor.trans_le <|
    mul_le_mul_of_nonneg_right hweighted (pow_nonneg (Real.exp_nonneg _) _)

end NonlocalPolicyRowDecay

/-! ### Proposition 6 Errata Counterexamples -/

section Prop6ErrataCounterexamples

/-- **Proposition 6 erratum counterexample (unrepaired denominator)**:
on a connected 2-agent MDP (`Fin 2`) with $\gamma = 1/2$, $\rho = 1$, $\xi = 2$, and $\beta = 0$,
`DobrushinDynamicsAssm`, `DobrushinPolicyAssm`, bounded rewards $r_k \in [0, 1]$, and local-state
policy dependence all hold jointly, while the paper's un-repaired constant
$c' = \frac{\gamma (\rho + \xi) e^\beta}{1 - \gamma (\rho + \xi)} = -3 < 0$ is strictly negative
and violates `VExpDecayProp`. -/
theorem prop6_unrepaired_formula_counterexample :
    ∃ (G : SimpleGraph (Fin 2))
      (P : ∀ _ : Fin 2,
        GlobalState (fun _ : Fin 2 ↦ Fin 2) →
          GlobalAction (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2))
      (r_rew : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℝ) (C : Fin 2 → Fin 2 → ℝ)
      (π : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2)),
      G.Connected ∧
      DobrushinDynamicsAssm G P (1 / 2) C 0 1 ∧
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      DobrushinPolicyAssm G π 0 2 ∧
      (∀ (k : Fin 2) (s s' : GlobalState (fun _ : Fin 2 ↦ Fin 2)),
        s k = s' k → π k s = π k s') ∧
      (1 / 2 : ℝ) * (1 + 2) * Real.exp 0 / (1 - (1 / 2 : ℝ) * (1 + 2)) < 0 ∧
      ¬ VExpDecayProp G P r_rew
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π
          ((1 / 2 : ℝ) * (1 + 2) * Real.exp 0 / (1 - (1 / 2 : ℝ) * (1 + 2)))
          (Real.exp (-0)) := by
  let G₂ : SimpleGraph (Fin 2) := ⊤
  let P₂ : ∀ _ : Fin 2,
      GlobalState (fun _ : Fin 2 ↦ Fin 2) →
        GlobalAction (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2) :=
    fun k s _ ↦ PMF.pure (s k)
  let r₂ : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 0
  let C₂ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 1 else 0
  let π₂ : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2) :=
    fun k s ↦ PMF.pure (s k)
  have hdyn₂ : DobrushinDynamicsAssm G₂ P₂ (1 / 2) C₂ 0 1 := by
    rw [dobrushinDynamicsAssm_def]
    refine ⟨fun i j ↦ by dsimp only [C₂]; split_ifs <;> norm_num,
      le_rfl, zero_le_one, by norm_num, ?_, ?_⟩
    · intro i j s a s'_j a'_j
      by_cases hij : i = j
      · subst hij
        simpa [C₂] using ProbabilityTheory.probTvDist_le_one
          (P₂ i s a).toMeasure
          (P₂ i (ProbabilityTheory.updateCoord s i s'_j)
            (ProbabilityTheory.updateCoord a i a'_j)).toMeasure
      · simp [P₂, C₂, hij, ProbabilityTheory.updateCoord_of_ne hij]
    · intro k; fin_cases k <;> simp [C₂]
  have hpol₂ : DobrushinPolicyAssm G₂ π₂ 0 2 := by
    rw [dobrushinPolicyAssm_def]
    refine ⟨by norm_num, le_rfl, fun k r s s' _ ↦ ?_⟩
    have h1 := ProbabilityTheory.probTvDist_le_one (π₂ k s).toMeasure (π₂ k s').toMeasure
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one]
    linarith
  refine ⟨G₂, P₂, r₂, C₂, π₂, SimpleGraph.connected_top, hdyn₂,
    fun _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, hpol₂,
    fun k s s' hsk ↦ by simp [π₂, hsk], by norm_num, ?_⟩
  rw [vExpDecayProp_def]
  intro hv
  have h0 := hv 0 0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ rfl)
  rw [sub_self, abs_zero] at h0
  norm_num at h0

private lemma sum_pi2_fin2 (g : (Fin 2 → Fin 2) → ℝ) :
    (∑ x : Fin 2 → Fin 2, g x) =
      g ![0, 0] + g ![0, 1] + g ![1, 0] + g ![1, 1] := by
  have huniv : (Finset.univ : Finset (Fin 2 → Fin 2)) =
      {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma sum_pi3_fin2 (g : (Fin 3 → Fin 2) → ℝ) :
    (∑ x : Fin 3 → Fin 2, g x) =
      g ![0, 0, 0] + g ![0, 0, 1] + g ![0, 1, 0] + g ![0, 1, 1] +
      g ![1, 0, 0] + g ![1, 0, 1] + g ![1, 1, 0] + g ![1, 1, 1] := by
  have huniv : (Finset.univ : Finset (Fin 3 → Fin 2)) =
      {![0, 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1],
       ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

/-- **Proposition 6 erratum counterexamples (zero-$\rho$ reward term and
nonlocal-policy factorization)**:
1. On a 2-agent connected graph (`Fin 2`) with $\rho = 0$, $\xi = 1$, $\gamma = 1/2$, and
   $\beta = 0$, both `DobrushinDynamicsAssm` and `DobrushinPolicyAssm` hold while
   $|V^\pi_0(s) - V^\pi_0(s')| = 1 > 0 =
   \frac{\gamma \rho (1 + \max(1, \xi)) e^\beta}{1 - \gamma \rho}$
   at $r = 0$, showing that the $t = 0$ reward variation cannot be absorbed into $\gamma \rho$.
2. On a 3-agent path graph $0 - 1 - 2$ (`Fin 3`) with $\beta = \ln 2$, $\rho = 1/4$,
   $\gamma = 1/2$, and $\xi = 2$, both `DobrushinDynamicsAssm` and `DobrushinPolicyAssm` hold for a
   nonlocal policy $\pi_0(a_0 = s_2 \mid s) = 1$, while
   $|Q^\pi_0(s, a) - Q^\pi_0(s', a')| = \frac{1}{7} > \frac{1}{14} =
   \frac{\gamma \rho e^\beta}{1 - \gamma \rho} (e^{-\beta})^{1 + 1}$ at $r = 1$, confirming that
   the uncoupled rate $\gamma \rho$ requires local-state policy dependence. -/
theorem prop6_zero_rho_and_nonlocal_counterexamples :
    (∃ (G : SimpleGraph (Fin 2)) (P : ∀ _ : Fin 2,
        GlobalState (fun _ : Fin 2 ↦ Fin 2) →
          GlobalAction (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2))
      (r_rew : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℝ) (C : Fin 2 → Fin 2 → ℝ)
      (π : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2))
      (s s' : GlobalState (fun _ : Fin 2 ↦ Fin 2)),
      G.Connected ∧
      DobrushinDynamicsAssm G P (1 / 2) C 0 0 ∧
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      DobrushinPolicyAssm G π 0 1 ∧
      (∀ j ∈ ball G 0 0, s j = s' j) ∧
      ((1 / 2 : ℝ) * 0 * (1 + max 1 1) * Real.exp 0 / (1 - (1 / 2 : ℝ) * 0)) *
        Real.exp (-0) ^ (0 + 1) <
      |localValue P r_rew
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π 0 s -
        localValue P r_rew
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π 0 s'|) ∧
    (∃ (G : SimpleGraph (Fin 3)) (P : ∀ _ : Fin 3,
        GlobalState (fun _ : Fin 3 ↦ Fin 2) →
          GlobalAction (fun _ : Fin 3 ↦ Fin 2) → PMF (Fin 2))
      (r_rew : ∀ _ : Fin 3, Fin 2 → Fin 2 → ℝ) (C : Fin 3 → Fin 3 → ℝ)
      (π : ∀ _ : Fin 3, GlobalState (fun _ : Fin 3 ↦ Fin 2) → PMF (Fin 2))
      (s s' : GlobalState (fun _ : Fin 3 ↦ Fin 2))
      (a a' : GlobalAction (fun _ : Fin 3 ↦ Fin 2)),
      G.Connected ∧
      DobrushinDynamicsAssm G P (1 / 2) C (Real.log 2) (1 / 4) ∧
      (∀ k s_k a_k, 0 ≤ r_rew k s_k a_k ∧ r_rew k s_k a_k ≤ 1) ∧
      DobrushinPolicyAssm G π (Real.log 2) 2 ∧
      (∀ j ∈ ball G 0 1, s j = s' j) ∧
      (∀ j ∈ ball G 0 1, a j = a' j) ∧
      ((1 / 2 : ℝ) * (1 / 4) * Real.exp (Real.log 2) / (1 - (1 / 2 : ℝ) * (1 / 4))) *
        Real.exp (-Real.log 2) ^ (1 + 1) <
      |localQ P r_rew
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π 0 s a -
        localQ P r_rew
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) π 0 s' a'|) := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Fin 2 counterexample with ρ = 0
    let G₂ : SimpleGraph (Fin 2) := ⊤
    let P₂ : ∀ _ : Fin 2,
        GlobalState (fun _ : Fin 2 ↦ Fin 2) →
          GlobalAction (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2) :=
      fun _ _ _ ↦ PMF.pure 0
    let r₂ : ∀ _ : Fin 2, Fin 2 → Fin 2 → ℝ := fun k _ a_k ↦ if k = 0 ∧ a_k = 1 then 1 else 0
    let C₂ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 0
    let π₂ : ∀ _ : Fin 2, GlobalState (fun _ : Fin 2 ↦ Fin 2) → PMF (Fin 2) :=
      fun k s ↦ if k = 0 then PMF.pure (s 1) else PMF.pure 0
    let s₀ : GlobalState (fun _ : Fin 2 ↦ Fin 2) := fun _ ↦ 0
    let s₁ : GlobalState (fun _ : Fin 2 ↦ Fin 2) := fun j ↦ if j = 1 then 1 else 0
    have hconn₂ : G₂.Connected := SimpleGraph.connected_top
    have hdyn₂ : DobrushinDynamicsAssm G₂ P₂ (1 / 2) C₂ 0 0 := by
      rw [dobrushinDynamicsAssm_def]
      exact ⟨fun _ _ ↦ le_rfl, le_rfl, le_rfl, by norm_num, fun _ _ _ _ _ _ ↦ by simp [P₂, C₂],
        fun _ ↦ by simp [C₂]⟩
    have hr₂ : ∀ k s_k a_k, 0 ≤ r₂ k s_k a_k ∧ r₂ k s_k a_k ≤ 1 := fun k _ a_k ↦ by
      dsimp only [r₂]; split_ifs <;> norm_num
    have hpol₂ : DobrushinPolicyAssm G₂ π₂ 0 1 := by
      rw [dobrushinPolicyAssm_def]
      exact ⟨zero_le_one, le_rfl, fun k _ s s' _ ↦ by
        simpa using ProbabilityTheory.probTvDist_le_one (π₂ k s).toMeasure (π₂ k s').toMeasure⟩
    have hball₂ : ∀ j ∈ ball G₂ 0 0, s₀ j = s₁ j := fun j hj ↦ by
      fin_cases j
      · rfl
      · exfalso
        change (1 : Fin 2) ∈ ball G₂ 0 0 at hj
        rw [mem_ball_iff] at hj
        have hd1 : G₂.dist 0 1 = 1 :=
          SimpleGraph.dist_eq_one_iff_adj.mpr (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
        omega
    let v₂ : GlobalState (fun _ : Fin 2 ↦ Fin 2) → ℝ := fun x ↦ if x 1 = 1 then 1 else 0
    have hfp₂ :
        ProbabilityTheory.randPolicyBellmanOp (globalTrans P₂)
          (fun s' a' ↦ r₂ 0 (s' 0) (a' 0)) (1 / 2) (globalPolicy π₂) v₂ = v₂ := by
      ext x
      have hx1 : x 1 = 0 ∨ x 1 = 1 := by generalize x 1 = y; fin_cases y <;> simp
      rcases hx1 with h1 | h1 <;>
        simp [randPolicyBellmanOp_apply, bellmanActionVal_def, P₂, π₂, r₂, v₂, PMF.pure_apply,
          sum_pi2_fin2, Fin.prod_univ_two, h1]
    have hval₂ : localValue P₂ r₂ (γ := 1 / 2) (by norm_num) (by norm_num) π₂ 0 = v₂ := by
      rw [localValue_def]
      exact (ProbabilityTheory.randPolicyValue_unique _ _ _ _ _ hfp₂).symm
    refine ⟨G₂, P₂, r₂, C₂, π₂, s₀, s₁, hconn₂, hdyn₂, hr₂, hpol₂, hball₂, ?_⟩
    rw [hval₂]; norm_num [v₂, s₀, s₁]
  · -- Part 2: Fin 3 path counterexample with nonlocal policy
    let G₃ : SimpleGraph (Fin 3) :=
      { Adj := fun i j ↦
          (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1)
        symm := ⟨fun _ _ h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> simp [*]⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> omega⟩ }
    have hconn₃ : G₃.Connected := ⟨fun i j ↦ by
      have h01 : G₃.Adj 0 1 := by simp [G₃]
      have h12 : G₃.Adj 1 2 := by simp [G₃]
      fin_cases i <;> fin_cases j
      · exact Reachable.refl _
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h01.symm.reachable
      · exact Reachable.refl _
      · exact h12.reachable
      · exact h12.symm.reachable.trans h01.symm.reachable
      · exact h12.symm.reachable
      · exact Reachable.refl _⟩
    have hd01 : G₃.dist 0 1 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [G₃])
    have hd12 : G₃.dist 1 2 = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr (by simp [G₃])
    have hd02 : G₃.dist 0 2 = 2 := by
      have htri : G₃.dist 0 2 ≤ G₃.dist 0 1 + G₃.dist 1 2 := hconn₃.dist_triangle
      have hgt : 1 < G₃.dist 0 2 :=
        hconn₃.one_lt_dist_of_ne_of_not_adj (by decide) (by simp [G₃])
      omega
    let p_high : PMF (Fin 2) :=
      PMF.ofFintype
        (fun b : Fin 2 ↦
          if b = 1 then ENNReal.ofReal (3 / 4) else ENNReal.ofReal (1 / 4))
        (by
          rw [Fin.sum_univ_two]
          simp only [Fin.isValue, zero_ne_one, ↓reduceIte,
            ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4)
              (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          norm_num)
    let p_low : PMF (Fin 2) :=
      PMF.ofFintype (fun _ : Fin 2 ↦ ENNReal.ofReal (1 / 2)) (by
        rw [Fin.sum_univ_two]
        simp only [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        norm_num)
    have hph0 : (p_high 0).toReal = 1 / 4 := by simp [p_high]
    have hph1 : (p_high 1).toReal = 3 / 4 := by
      simp [p_high, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hpl : ∀ b : Fin 2, (p_low b).toReal = 1 / 2 := fun b ↦ by simp [p_low]
    let P₃ : ∀ _ : Fin 3,
        GlobalState (fun _ : Fin 3 ↦ Fin 2) →
          GlobalAction (fun _ : Fin 3 ↦ Fin 2) → PMF (Fin 2) :=
      fun k s _ ↦ if k = 2 then (if s 2 = 1 then p_high else p_low) else PMF.pure 0
    let C₃ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 2 ∧ j = 2 then 1 / 4 else 0
    let π₃ : ∀ _ : Fin 3, GlobalState (fun _ : Fin 3 ↦ Fin 2) → PMF (Fin 2) :=
      fun k s ↦ if k = 0 then PMF.pure (s 2) else PMF.pure 0
    let r₃ : ∀ _ : Fin 3, Fin 2 → Fin 2 → ℝ := fun k _ a_k ↦ if k = 0 ∧ a_k = 1 then 1 else 0
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp_log2 : Real.exp (Real.log 2) = 2 := Real.exp_log (by norm_num)
    have htv_phigh_plow :
        ProbabilityTheory.probTvDist p_high.toMeasure p_low.toMeasure ≤ 1 / 4 := by
      rw [InformationTheory.probTvDist_eq_half_sum_abs, Fin.sum_univ_two]
      simp only [Fin.isValue, pmf_toMeasure_real_singleton, hph0, hph1, hpl]
      norm_num
    have hdyn₃ : DobrushinDynamicsAssm G₃ P₃ (1 / 2) C₃ (Real.log 2) (1 / 4) := by
      rw [dobrushinDynamicsAssm_def]
      refine ⟨fun i j ↦ by dsimp only [C₃]; split_ifs <;> norm_num,
        hlog2_pos.le, by norm_num, by norm_num, ?_, ?_⟩
      · intro i j s a s'_j a'_j
        fin_cases i
        · simp [P₃, C₃]
        · simp [P₃, C₃]
        · fin_cases j
          · simp [P₃, C₃, ProbabilityTheory.updateCoord_of_ne (by decide : (2 : Fin 3) ≠ 0)]
          · simp [P₃, C₃, ProbabilityTheory.updateCoord_of_ne (by decide : (2 : Fin 3) ≠ 1)]
          · change ProbabilityTheory.probTvDist
                (P₃ 2 s a).toMeasure
                (P₃ 2 (ProbabilityTheory.updateCoord s 2 s'_j)
                  (ProbabilityTheory.updateCoord a 2 a'_j)).toMeasure ≤ C₃ 2 2
            dsimp only [P₃, C₃, and_self, ↓reduceIte]
            rw [ProbabilityTheory.updateCoord_same]
            have hs2 : s 2 = 0 ∨ s 2 = 1 := by generalize s 2 = y; fin_cases y <;> simp
            have hs'2 : s'_j = 0 ∨ s'_j = 1 := by generalize s'_j = y; fin_cases y <;> simp
            rcases hs2 with hs2 | hs2 <;> rcases hs'2 with hs'2 | hs'2
            · rw [hs2, hs'2]; simp
            · rw [hs2, hs'2, ProbabilityTheory.probTvDist_comm]
              exact htv_phigh_plow
            · rw [hs2, hs'2]
              exact htv_phigh_plow
            · rw [hs2, hs'2]; simp
      · intro k; fin_cases k <;> simp [C₃, SimpleGraph.dist_self]
    have hr₃ : ∀ k s_k a_k, 0 ≤ r₃ k s_k a_k ∧ r₃ k s_k a_k ≤ 1 := fun k _ a_k ↦ by
      dsimp only [r₃]; split_ifs <;> norm_num
    have hpol₃ : DobrushinPolicyAssm G₃ π₃ (Real.log 2) 2 := by
      rw [dobrushinPolicyAssm_def]
      refine ⟨by norm_num, hlog2_pos.le, fun k r s s' hs ↦ ?_⟩
      fin_cases k
      · change ProbabilityTheory.probTvDist (π₃ 0 s).toMeasure (π₃ 0 s').toMeasure ≤
          2 * Real.exp (-Real.log 2 * (r : ℝ))
        rcases r with _ | _ | r
        · have h1 := ProbabilityTheory.probTvDist_le_one (π₃ 0 s).toMeasure (π₃ 0 s').toMeasure
          simp only [Nat.cast_zero, mul_zero, Real.exp_zero, mul_one]; linarith
        · have h1 := ProbabilityTheory.probTvDist_le_one (π₃ 0 s).toMeasure (π₃ 0 s').toMeasure
          have hexp1 : Real.exp (-Real.log 2 * ((1 : ℕ) : ℝ)) = 1 / 2 := by
            rw [Nat.cast_one, mul_one, Real.exp_neg, hexp_log2]; norm_num
          rw [hexp1]; linarith
        · have h2mem : (2 : Fin 3) ∈ ball G₃ 0 (r + 2) := by rw [mem_ball_iff, hd02]; omega
          have hs2 : s 2 = s' 2 := hs 2 h2mem
          simp [π₃, hs2, Real.exp_nonneg]
      · simp [π₃, Real.exp_nonneg]
      · simp [π₃, Real.exp_nonneg]
    let s₀ : GlobalState (fun _ : Fin 3 ↦ Fin 2) := fun _ ↦ 0
    let s₁ : GlobalState (fun _ : Fin 3 ↦ Fin 2) := fun j ↦ if j = 2 then 1 else 0
    let a₀ : GlobalAction (fun _ : Fin 3 ↦ Fin 2) := fun _ ↦ 0
    have hball_s : ∀ j ∈ ball G₃ 0 1, s₀ j = s₁ j := fun j hj ↦ by
      fin_cases j
      · rfl
      · rfl
      · exfalso
        change (2 : Fin 3) ∈ ball G₃ 0 1 at hj
        rw [mem_ball_iff, hd02] at hj
        omega
    let v₃ : GlobalState (fun _ : Fin 3 ↦ Fin 2) → ℝ := fun x ↦ if x 2 = 1 then 12 / 7 else 4 / 7
    have hfp₃ :
        ProbabilityTheory.randPolicyBellmanOp (globalTrans P₃)
          (fun s' a' ↦ r₃ 0 (s' 0) (a' 0)) (1 / 2) (globalPolicy π₃) v₃ = v₃ := by
      ext x
      have hx2 : x 2 = 0 ∨ x 2 = 1 := by generalize x 2 = y; fin_cases y <;> simp
      rcases hx2 with h2 | h2
      all_goals
        simp [randPolicyBellmanOp_apply, bellmanActionVal_def, P₃, π₃, r₃, v₃, PMF.pure_apply,
          hph0, hph1, hpl, sum_pi3_fin2, Fin.prod_univ_three, h2]
        norm_num
    have hval₃ : localValue P₃ r₃ (γ := 1 / 2) (by norm_num) (by norm_num) π₃ 0 = v₃ := by
      rw [localValue_def]
      exact (ProbabilityTheory.randPolicyValue_unique _ _ _ _ _ hfp₃).symm
    refine ⟨G₃, P₃, r₃, C₃, π₃, s₀, s₁, a₀, a₀, hconn₃, hdyn₃, hr₃, hpol₃, hball_s,
      fun _ _ ↦ rfl, ?_⟩
    have hq₀ : localQ P₃ r₃ (γ := 1 / 2) (by norm_num) (by norm_num) π₃ 0 s₀ a₀ = 4 / 7 := by
      rw [localQ_eq_add_sum, hval₃]
      simp [P₃, r₃, v₃, PMF.pure_apply, hpl, sum_pi3_fin2, Fin.prod_univ_three, s₀, a₀]
      norm_num
    have hq₁ : localQ P₃ r₃ (γ := 1 / 2) (by norm_num) (by norm_num) π₃ 0 s₁ a₀ = 5 / 7 := by
      rw [localQ_eq_add_sum, hval₃]
      simp [P₃, r₃, v₃, PMF.pure_apply, hph0, hph1, sum_pi3_fin2, Fin.prod_univ_three, s₁, a₀]
      norm_num
    rw [hq₀, hq₁, Real.exp_neg, hexp_log2]; norm_num

end Prop6ErrataCounterexamples

end Papers.arxiv_2109_11692
