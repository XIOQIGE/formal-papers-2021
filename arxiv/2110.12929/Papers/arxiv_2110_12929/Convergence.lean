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

public import Papers.arxiv_2110_12929.ConsensusError
public import Papers.arxiv_2110_12929.PolicyEval

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# RMAPD Convergence Analysis: Value Decrement and Lyapunov Martingale

Formalization of the value-consensus first-moment bound, value decrement, initial Lyapunov bound,
and one-step Lyapunov supermartingale descent for Algorithm 1 (RMAPD) from Koppel, Bedi, Ganguly,
and Aggarwal (`arXiv:2110.12929`):

1. **First-moment `L²` value consensus error** (`condExp_norm_euclidean_rmapdPrimalGrad_le`,
   `integral_norm_vIncVec_le_no_eta`, `integral_mean_l2_rmapdValue_sub_le`): direct first-moment
   conditional expectation bound `E[‖d_i^{t+1}‖₂ | F_t] ≤ √2 * |α|` canceling `μ̃_i^t(s, a)`
   without Jensen's `1 / η` penalty, yielding
   `E[n⁻¹ ∑ i, ‖v_i^t - v̄^t‖₂] ≤ √2 * √n * |α| * Z_t(Γ, ρ)`.
2. **Repaired value decrement (`Lemma 7`)** (`condExp_rmapdPrimalGrad`, `value_decrement`):
   one-step conditional expectation recursion for `n⁻¹ ∑ i, ‖v_i^t - v*‖₂²`.
3. **Repaired Lyapunov descent (`Lemma 1`)** (`rmapdInitBound`, `lyapunovFn`, `dualityGapFn`,
   `lyapunovFn_zero_le`, `kl_divergence_martingale`): one-step conditional expectation inequality
   for the repaired Lyapunov process `ℰ_t` with sign-repaired duality gap `𝒟_t`.

## Source correspondence

* `conv_analysis.tex` (``, ``):
  `lyapunovFn`, `dualityGapFn`, `kl_divergence_martingale`.
* `appendix.tex` (``, ``,
  ``): `value_decrement`,
  `integral_mean_l2_rmapdValue_sub_le`, `kl_divergence_martingale`.

## Formalization Notes

* `conv_analysis.tex` (``) and `appendix.tex` line 263 print `+ r_a`
  instead of `- r_a` in `𝒟_t` (whereas `appendix.tex` line 1019 has `(v* - P_a v*) - r_a`);
  formalized with `- r_a`.
* `appendix.tex` (``) writes `‖v̄^{t+1} - v*‖²` with `‖v̄^t - v*‖²`
  on the right-hand side and `μ̃_i^t` instead of `μ_i^t`; `value_decrement` uses
  `n⁻¹ ∑ i, ‖v_i^t - v*‖²` and `μ_i^t` (matching `appendix.tex` line 302).
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory
open scoped BigOperators ENNReal Matrix

namespace Papers.arxiv_2110_12929

section ValueConsensusFirstMoment

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

private lemma norm_piLp_le_sum {κ E : Type*} [Fintype κ] [NormedAddCommGroup E]
    (x : PiLp 2 fun _ : κ ↦ E) : ‖x‖ ≤ ∑ i : κ, ‖x i‖ := by
  have hsq : ‖x‖ ^ 2 ≤ (∑ i : κ, ‖x i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)

/-- Direct first-moment conditional expectation bound `E[‖d_i^{t+1}‖₂ | F_t] ≤ √2 * |α|`,
canceling `μ̃_i^t(s, a)` before integrating and avoiding any `1 / η` factor. -/
theorem condExp_norm_euclidean_rmapdPrimalGrad_le [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (i : ι) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖ |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] ≤ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun _ ↦ Real.sqrt 2 * |α| := by
  let g : ((_ : Iic t) → AgentStep ι S A) → S × JointAction A × S → ℝ := fun h u ↦
    let st := rmapdPrefixState rStep W τ tMix α β t h
    ‖WithLp.toLp 2 (primalGrad α st.1 (consensusVec (W t) st.1) (fun _ ↦ u) i)‖
  have heq :
      (fun ω ↦ ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖) =
        fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1) i) := by
    ext ω; dsimp only [g]
    rw [rmapdPrimalGrad_def, rmapdConsensusOccupancy_def, rmapdOccupancy_def]
    congr 1
  rw [heq]
  filter_upwards [condExp_rmapd_agent_step P hP rStep hW hτ tMix α β t i g] with ω hω
  rw [hω]
  let μ := rmapdOccupancy rStep W τ tMix α β t ω
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω
  have hμ_mem (j : ι) : μ j ∈ occupancySet τ := rmapdOccupancy_mem_occupancySet hW hτ tMix α β t ω j
  have hμtilde_pos (sa : S × JointAction A) : 0 < μtilde i sa :=
    rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa
  have hpt (s₀ : S) (a₀ : JointAction A) (s₁ : S) :
      μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) ≤
        μ i (s₀, a₀) * P s₀ a₀ s₁ * (Real.sqrt 2 * |α|) := by
    have hsq :
        ‖WithLp.toLp 2 (primalGrad α μ μtilde (fun _ ↦ (s₀, a₀, s₁)) i)‖ ^ 2 ≤
          (Real.sqrt 2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) * |α|) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      refine (sum_sq_primalGrad_le α μ μtilde (fun _ ↦ (s₀, a₀, s₁)) i).trans_eq ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
    have hnorm :
        g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) ≤
          Real.sqrt 2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) * |α| :=
      le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2)
        (div_nonneg ((hμ_mem i).1 _) (hμtilde_pos _).le)) (abs_nonneg α))
    have hcancel : μtilde i (s₀, a₀) *
          (Real.sqrt 2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) * |α|) =
        μ i (s₀, a₀) * (Real.sqrt 2 * |α|) := by
      field_simp [(hμtilde_pos (s₀, a₀)).ne']
    calc μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁)
        ≤ μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
            (Real.sqrt 2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) * |α|) :=
          mul_le_mul_of_nonneg_left hnorm (mul_nonneg (hμtilde_pos _).le (hP.nonneg s₀ a₀ s₁))
      _ = P s₀ a₀ s₁ * (μtilde i (s₀, a₀) *
            (Real.sqrt 2 * (μ i (s₀, a₀) / μtilde i (s₀, a₀)) * |α|)) := by ring
      _ = μ i (s₀, a₀) * P s₀ a₀ s₁ * (Real.sqrt 2 * |α|) := by rw [hcancel]; ring
  calc ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
        μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁)
      ≤ ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
          μ i (s₀, a₀) * P s₀ a₀ s₁ * (Real.sqrt 2 * |α|) :=
        Finset.sum_le_sum fun s₀ _ ↦ Finset.sum_le_sum fun a₀ _ ↦ Finset.sum_le_sum fun s₁ _ ↦
          hpt s₀ a₀ s₁
    _ = (∑ s₀ : S, ∑ a₀ : JointAction A, μ i (s₀, a₀) * ∑ s₁ : S, P s₀ a₀ s₁) *
          (Real.sqrt 2 * |α|) := by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = Real.sqrt 2 * |α| := by
        simp_rw [hP.sum_eq_one, mul_one, ← Fintype.sum_prod_type, (hμ_mem i).2.1, one_mul]

/-- First-moment bound on the stacked value consensus increment:
`E[‖q^t‖] ≤ √2 * n * |α|`. -/
theorem integral_norm_vIncVec_le_no_eta [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    ∫ ω, ‖vIncVec rStep W τ tMix α β t ω‖ ∂(rmapdLaw P hP rStep hW hτ tMix α β) ≤
      Real.sqrt 2 * (Fintype.card ι : ℝ) * |α| := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  have hpt (ω : ℕ → AgentStep ι S A) :
      ‖vIncVec rStep W τ tMix α β t ω‖ ≤
        ∑ i : ι, ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖ := by
    refine (norm_piLp_le_sum (vIncVec rStep W τ tMix α β t ω)).trans
      (Finset.sum_le_sum fun i _ ↦ ?_)
    have hsq : ‖WithLp.toLp 2 (rmapdValueIncrement rStep W τ tMix α β t ω i)‖ ^ 2 ≤
        ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simpa only [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs] using
        sum_sq_rmapdValueIncrement_le rStep hW hτ tMix α β t ω i
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hint_pg (i : ι) :
      Integrable (fun ω ↦ ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖) law := by
    let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
      let st := rmapdPrefixState rStep W τ tMix α β t h
      ‖WithLp.toLp 2 (primalGrad α st.1 (consensusVec (W t) st.1) z i)‖
    exact integrable_piLE_step t gs
  have hi_int (i : ι) :
      ∫ ω, ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖ ∂law ≤
        Real.sqrt 2 * |α| := by
    rw [← integral_condExp (Filtration.piLE.le t)]
    calc ∫ ω, law[fun ω' ↦ ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω' i)‖ |
            Filtration.piLE t] ω ∂law
        ≤ ∫ _ω, Real.sqrt 2 * |α| ∂law :=
          integral_mono_ae integrable_condExp (integrable_const _)
            (condExp_norm_euclidean_rmapdPrimalGrad_le P hP rStep hW hτ tMix α β t i)
      _ = Real.sqrt 2 * |α| := by simp
  calc ∫ ω, ‖vIncVec rStep W τ tMix α β t ω‖ ∂law
      ≤ ∫ ω, ∑ i : ι, ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖ ∂law :=
        integral_mono (integrable_norm_vIncVec P hP rStep hW hτ tMix α β t)
          (integrable_finsetSum _ fun i _ ↦ hint_pg i) hpt
    _ = ∑ i : ι, ∫ ω, ‖WithLp.toLp 2 (rmapdPrimalGrad rStep W τ tMix α β t ω i)‖ ∂law :=
        integral_finsetSum _ fun i _ ↦ hint_pg i
    _ ≤ ∑ _i : ι, Real.sqrt 2 * |α| := Finset.sum_le_sum fun i _ ↦ hi_int i
    _ = Real.sqrt 2 * (Fintype.card ι : ℝ) * |α| := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- First-moment `L²` expected value consensus error bound without `1 / η` or `√|S|`:
`E[n⁻¹ ∑ i, ‖v_i^t - v̄^t‖₂] ≤ √2 * √n * |α| * Z_t(Γ, ρ)`. -/
theorem integral_mean_l2_rmapdValue_sub_le [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) :
    ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
          rmapdMeanValue rStep W τ tMix α β t ω s)‖
        ∂(rmapdLaw P hP rStep hW hτ tMix α β) ≤
      Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * |α| * partialNetworkConst ι B η t := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrtN : Real.sqrt (Fintype.card ι : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have herr_le :
      ∫ ω, ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂law ≤
        Real.sqrt 2 * (Fintype.card ι : ℝ) * |α| * partialNetworkConst ι B η t := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · simp_rw [norm_vConsensusErr_zero, integral_zero]
      have hZ := zero_lt_partialNetworkConst (ι := ι) hW.one_le hW.eta_pos hW.eta_lt_one 0
      positivity
    · have hgam_nn : 0 ≤ gammaConst ι η := le_trans zero_le_one
        (one_le_gammaConst hW.eta_pos hW.eta_lt_one)
      have hrho_nn : 0 ≤ rhoConst ι B η := (zero_lt_rhoConst hW.eta_pos hW.eta_lt_one).le
      have hpt (ω : ℕ → AgentStep ι S A) :
          ‖vConsensusErr rStep W τ tMix α β t ω‖ ≤
            ‖vIncVec rStep W τ tMix α β (t - 1) ω‖ +
              ∑ r ∈ Finset.range (t - 1),
                gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                  ‖vIncVec rStep W τ tMix α β r ω‖ := by
        have h0 : Matrix.kronIdMap (1 - Matrix.completeConsensus ι)
            (vStateVec rStep W τ tMix α β 0 ω) = 0 := by
          ext i s; change vConsensusErr rStep W τ tMix α β 0 ω i s = 0
          rw [vConsensusErr_apply, rmapdValue_zero, rmapdMeanValue_apply, agentMean_apply]
          simp [rmapdValue_zero]
        exact (norm_consensusDiff_le_sum_partial hW
          (fun k ↦ vStateVec rStep W τ tMix α β k ω)
          (fun k ↦ vIncVec rStep W τ tMix α β k ω)
          (fun k ↦ vStateVec_succ rStep W τ tMix α β k ω) h0).2 ht
      have hint_rhs :
          Integrable (fun ω ↦ ‖vIncVec rStep W τ tMix α β (t - 1) ω‖ +
            ∑ r ∈ Finset.range (t - 1),
              gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                ‖vIncVec rStep W τ tMix α β r ω‖) law :=
        (integrable_norm_vIncVec P hP rStep hW hτ tMix α β (t - 1)).add
          (integrable_finsetSum _ fun r _ ↦
            (integrable_norm_vIncVec P hP rStep hW hτ tMix α β r).const_mul _)
      calc ∫ ω, ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂law
          ≤ ∫ ω, (‖vIncVec rStep W τ tMix α β (t - 1) ω‖ +
              ∑ r ∈ Finset.range (t - 1),
                gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                  ‖vIncVec rStep W τ tMix α β r ω‖) ∂law :=
            integral_mono (integrable_norm_vConsensusErr P hP rStep hW hτ tMix α β t) hint_rhs hpt
        _ = ∫ ω, ‖vIncVec rStep W τ tMix α β (t - 1) ω‖ ∂law +
              ∑ r ∈ Finset.range (t - 1),
                gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                  ∫ ω, ‖vIncVec rStep W τ tMix α β r ω‖ ∂law := by
            rw [integral_add (integrable_norm_vIncVec P hP rStep hW hτ tMix α β (t - 1))
                (integrable_finsetSum _ fun r _ ↦
                  (integrable_norm_vIncVec P hP rStep hW hτ tMix α β r).const_mul _),
              integral_finsetSum _ fun r _ ↦
                (integrable_norm_vIncVec P hP rStep hW hτ tMix α β r).const_mul _]
            congr 1; refine Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
        _ ≤ Real.sqrt 2 * (Fintype.card ι : ℝ) * |α| +
              ∑ r ∈ Finset.range (t - 1),
                gammaConst ι η * rhoConst ι B η ^ (t - 2 - r) *
                  (Real.sqrt 2 * (Fintype.card ι : ℝ) * |α|) :=
            add_le_add (integral_norm_vIncVec_le_no_eta P hP rStep hW hτ tMix α β (t - 1))
              (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left
                (integral_norm_vIncVec_le_no_eta P hP rStep hW hτ tMix α β r)
                (mul_nonneg hgam_nn (pow_nonneg hrho_nn _)))
        _ = (Real.sqrt 2 * (Fintype.card ι : ℝ) * |α|) *
              (1 + ∑ r ∈ Finset.range (t - 1), gammaConst ι η * rhoConst ι B η ^ (t - 2 - r)) := by
            rw [← Finset.sum_mul]; ring
        _ = Real.sqrt 2 * (Fintype.card ι : ℝ) * |α| * partialNetworkConst ι B η t := by
            rw [one_add_sum_gamma_mul_rho_eq hW.one_le hW.eta_pos hW.eta_lt_one ht]
  have hpt (ω : ℕ → AgentStep ι S A) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖ ≤
        (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ‖vConsensusErr rStep W τ tMix α β t ω‖ := by
    have heq_sum :
        ∑ i : ι, ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖ =
          ∑ i : ι, ‖vConsensusErr rStep W τ tMix α β t ω i‖ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1; ext s; simp [vConsensusErr_apply]
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
            rmapdMeanValue rStep W τ tMix α β t ω s)‖
        = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖vConsensusErr rStep W τ tMix α β t ω i‖ := by
          rw [heq_sum]
      _ ≤ (Fintype.card ι : ℝ)⁻¹ *
            (Real.sqrt (Fintype.card ι : ℝ) * ‖vConsensusErr rStep W τ tMix α β t ω‖) :=
          mul_le_mul_of_nonneg_left (sum_norm_piLp_le_sqrt_card_mul_norm _) (by positivity)
      _ = (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ‖vConsensusErr rStep W τ tMix α β t ω‖ := by
          have hinv : (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card ι : ℝ) =
              (Real.sqrt (Fintype.card ι : ℝ))⁻¹ := by
            calc (Fintype.card ι : ℝ)⁻¹ * Real.sqrt (Fintype.card ι : ℝ)
                = (Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
                    Real.sqrt (Fintype.card ι : ℝ) := by
                  rw [Real.mul_self_sqrt hN_pos.le]
              _ = (Real.sqrt (Fintype.card ι : ℝ))⁻¹ := by field_simp [hsqrtN]
          rw [← mul_assoc, hinv]
  have hint_l2 :
      Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
          rmapdMeanValue rStep W τ tMix α β t ω s)‖) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      have heq := rmapdValue_depends_frestrictLe rStep W τ tMix α β t h
      simp only [rmapdMeanValue_apply, agentMean_apply, heq]
  have hinv_card : (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * (Fintype.card ι : ℝ) =
      Real.sqrt (Fintype.card ι : ℝ) := by
    calc (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * (Fintype.card ι : ℝ)
        = (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
            (Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (Fintype.card ι : ℝ)) := by
          rw [Real.mul_self_sqrt hN_pos.le]
      _ = Real.sqrt (Fintype.card ι : ℝ) := by field_simp [hsqrtN]
  calc ∫ ω, (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        ‖WithLp.toLp 2 (fun s ↦ rmapdValue rStep W τ tMix α β t ω i s -
          rmapdMeanValue rStep W τ tMix α β t ω s)‖ ∂law
      ≤ ∫ ω, (Real.sqrt (Fintype.card ι : ℝ))⁻¹ * ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂law :=
        integral_mono hint_l2
          ((integrable_norm_vConsensusErr P hP rStep hW hτ tMix α β t).const_mul _) hpt
    _ = (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
          ∫ ω, ‖vConsensusErr rStep W τ tMix α β t ω‖ ∂law := integral_const_mul _ _
    _ ≤ (Real.sqrt (Fintype.card ι : ℝ))⁻¹ *
          (Real.sqrt 2 * (Fintype.card ι : ℝ) * |α| * partialNetworkConst ι B η t) :=
        mul_le_mul_of_nonneg_left herr_le (by positivity)
    _ = Real.sqrt 2 * ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ * (Fintype.card ι : ℝ)) *
          |α| * partialNetworkConst ι B η t := by ring
    _ = Real.sqrt 2 * Real.sqrt (Fintype.card ι : ℝ) * |α| * partialNetworkConst ι B η t := by
        rw [hinv_card]

end ValueConsensusFirstMoment

section ValueDecrement

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

private lemma frestrictLe_eq_of_succ' {α : Type*} {t : ℕ} {ω₁ ω₂ : ℕ → α}
    (h : frestrictLe (π := fun _ : ℕ ↦ α) (t + 1) ω₁ =
      frestrictLe (π := fun _ : ℕ ↦ α) (t + 1) ω₂) :
    frestrictLe (π := fun _ : ℕ ↦ α) t ω₁ = frestrictLe (π := fun _ : ℕ ↦ α) t ω₂ :=
  funext fun ⟨k, hk⟩ ↦ congrFun h ⟨k, mem_Iic.2 ((mem_Iic.1 hk).trans t.le_succ)⟩

/-- Conditional expectation of `rmapdPrimalGrad`:
`E[d_i^{t+1}(s) | F_t] = α * (∑ a, μ_i^t(s, a) - ∑ s₀ a₀, P s₀ a₀ s * μ_i^t(s₀, a₀))`. -/
theorem condExp_rmapdPrimalGrad [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) (i : ι) (s : S) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ rmapdPrimalGrad rStep W τ tMix α β t ω i s |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] =ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun ω ↦ α * (∑ a : JointAction A, rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
        ∑ s₀ : S, ∑ a₀ : JointAction A,
          P s₀ a₀ s * rmapdOccupancy rStep W τ tMix α β t ω i (s₀, a₀)) := by
  let g : ((_ : Iic t) → AgentStep ι S A) → S × JointAction A × S → ℝ := fun h u ↦
    let st := rmapdPrefixState rStep W τ tMix α β t h
    primalGrad α st.1 (consensusVec (W t) st.1) (fun _ ↦ u) i s
  have heq : (fun ω ↦ rmapdPrimalGrad rStep W τ tMix α β t ω i s) =
      fun ω ↦ g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (ω (t + 1) i) := by
    ext ω; rfl
  rw [heq]
  filter_upwards [condExp_rmapd_agent_step P hP rStep hW hτ tMix α β t i g] with ω hω
  rw [hω]
  let μ := rmapdOccupancy rStep W τ tMix α β t ω
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω
  have hμtilde_pos (sa : S × JointAction A) : 0 < μtilde i sa :=
    rmapdConsensusOccupancy_pos hW hτ tMix α β t ω i sa
  have hpt (s₀ : S) (a₀ : JointAction A) (s₁ : S) :
      μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
          g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) =
        α * (if s = s₀ then μ i (s₀, a₀) * P s₀ a₀ s₁ else 0) -
          α * (if s = s₁ then P s₀ a₀ s₁ * μ i (s₀, a₀) else 0) := by
    dsimp only [g]
    change μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
        ((μ i (s₀, a₀) / μtilde i (s₀, a₀)) * α *
          ((if s = s₀ then (1 : ℝ) else 0) - if s = s₁ then 1 else 0)) = _
    have hne : μtilde i (s₀, a₀) ≠ 0 := (hμtilde_pos (s₀, a₀)).ne'
    split_ifs <;> field_simp [hne] <;> ring
  have hsum_pt :
      ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
          μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
            g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) =
        ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
          (α * (if s = s₀ then μ i (s₀, a₀) * P s₀ a₀ s₁ else 0) -
            α * (if s = s₁ then P s₀ a₀ s₁ * μ i (s₀, a₀) else 0)) :=
    Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun a₀ _ ↦
      Finset.sum_congr rfl fun s₁ _ ↦ hpt s₀ a₀ s₁
  change ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
      μtilde i (s₀, a₀) * P s₀ a₀ s₁ *
        g (frestrictLe (π := fun _ : ℕ ↦ AgentStep ι S A) t ω) (s₀, a₀, s₁) = _
  rw [hsum_pt]
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 :
      ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
          (if s = s₀ then μ i (s₀, a₀) * P s₀ a₀ s₁ else 0) =
        ∑ a : JointAction A, μ i (s, a) := by
    have hinner (s₀ : S) :
        ∑ a₀ : JointAction A, ∑ s₁ : S,
            (if s = s₀ then μ i (s₀, a₀) * P s₀ a₀ s₁ else 0) =
          if s₀ = s then ∑ a₀ : JointAction A, μ i (s₀, a₀) else 0 := by
      by_cases hs : s₀ = s
      · subst hs; simp_rw [ite_true, ← Finset.mul_sum, hP.sum_eq_one, mul_one]
      · simp [hs, Ne.symm hs]
    simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have h2 :
      ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s₁ : S,
          (if s = s₁ then P s₀ a₀ s₁ * μ i (s₀, a₀) else 0) =
        ∑ s₀ : S, ∑ a₀ : JointAction A, P s₀ a₀ s * μ i (s₀, a₀) := by
    refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun a₀ _ ↦ ?_
    have hpt2 (s₁ : S) :
        (if s = s₁ then P s₀ a₀ s₁ * μ i (s₀, a₀) else 0) =
          if s₁ = s then P s₀ a₀ s₁ * μ i (s₀, a₀) else 0 := by
      by_cases h : s₁ = s
      · subst h; simp
      · simp [h, Ne.symm h]
    simp only [hpt2, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h1, h2, ← mul_sub]

/-- **Repaired Lemma 7 (`lemma:value_decrement`)**: one-step conditional expectation bound on
the agent-averaged squared value error `n⁻¹ ∑ i, ‖v_i^t - v*‖₂²`. -/
theorem value_decrement [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] (P : S → JointAction A → S → ℝ)
    (hP : IsMDPTransitionKernel P) (rStep : ι → S → JointAction A → S → ℝ)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ)
    (tMix : ℕ) (α β : ℝ) (t : ℕ) {vstar : S → ℝ} (hvstar : vstar ∈ valueBoundSet tMix)
    {μstar : S × JointAction A → ℝ}
    (hflow : ∀ s : S, ∑ a : JointAction A, μstar (s, a) =
      ∑ s₀ : S, ∑ a₀ : JointAction A, P s₀ a₀ s * μstar (s₀, a₀)) :
    (rmapdLaw P hP rStep hW hτ tMix α β)[
        fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2 |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] ≤ᵐ[
        rmapdLaw P hP rStep hW hτ tMix α β]
      fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdValue rStep W τ tMix α β t ω i s - vstar s) ^ 2 +
        2 * α * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
            ((rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) -
              ∑ s' : S, P s a s' *
                (rmapdConsensusValue rStep W τ tMix α β t ω i s' - vstar s')) +
        (2 / η) * α ^ 2 := by
  let law := rmapdLaw P hP rStep hW hτ tMix α β
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hpt (ω : ℕ → AgentStep ι S A) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2 ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
            (rmapdValue rStep W τ tMix α β t ω i s - vstar s) ^ 2 +
          2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
            (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
              rmapdPrimalGrad rStep W τ tMix α β t ω i s +
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
            (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 := by
    let v := rmapdValue rStep W τ tMix α β t ω
    let vtilde := rmapdConsensusValue rStep W τ tMix α β t ω
    let d := rmapdPrimalGrad rStep W τ tMix α β t ω
    have hproj (i : ι) :
        ∑ s : S, (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2 ≤
          ∑ s : S, (vtilde i s - vstar s) ^ 2 +
            2 * ∑ s : S, (vtilde i s - vstar s) * d i s + ∑ s : S, (d i s) ^ 2 := by
      have h1 := sum_sq_projValueSet_sub_le tMix (fun u ↦ vtilde i u + d i u) hvstar
      have hL (s : S) : projValueSet tMix (fun u ↦ vtilde i u + d i u) s =
          rmapdValue rStep W τ tMix α β (t + 1) ω i s := (rmapdValue_succ _ _ _ _ _ _ _ _ _ _).symm
      have hR (s : S) : (vtilde i s + d i s - vstar s) ^ 2 =
          (vtilde i s - vstar s) ^ 2 + 2 * ((vtilde i s - vstar s) * d i s) + (d i s) ^ 2 := by
        ring
      simp_rw [hL] at h1
      refine h1.trans_eq ?_
      simp_rw [hR, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hds (s : S) :
        ∑ i : ι, (vtilde i s - vstar s) ^ 2 ≤ ∑ j : ι, (v j s - vstar s) ^ 2 := by
      have hi (i : ι) :
          (vtilde i s - vstar s) ^ 2 ≤ ∑ j : ι, W t i j * (v j s - vstar s) ^ 2 := by
        have hdiff : vtilde i s - vstar s = ∑ j : ι, W t i j * (v j s - vstar s) := by
          calc vtilde i s - vstar s
              = (∑ j : ι, W t i j * v j s) -
                  (∑ j : ι, W t i j) * vstar s := by
                dsimp only [vtilde, v]
                rw [rmapdConsensusValue_apply, consensusVec_apply,
                  sum_row_of_mem_doublyStochastic (hW.doublyStochastic t) i, one_mul]
            _ = ∑ j : ι, W t i j * (v j s - vstar s) := by
                rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hdiff]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
          (fun j ↦ Real.sqrt (W t i j)) (fun j ↦ Real.sqrt (W t i j) * (v j s - vstar s))
        have hw1 (j : ι) : Real.sqrt (W t i j) * (Real.sqrt (W t i j) * (v j s - vstar s)) =
            W t i j * (v j s - vstar s) := by
          rw [← mul_assoc, Real.mul_self_sqrt (nonneg_of_mem_doublyStochastic
            (hW.doublyStochastic t))]
        have hw2 (j : ι) : (Real.sqrt (W t i j)) ^ 2 = W t i j :=
          Real.sq_sqrt (nonneg_of_mem_doublyStochastic (hW.doublyStochastic t))
        have hw3 (j : ι) : (Real.sqrt (W t i j) * (v j s - vstar s)) ^ 2 =
            W t i j * (v j s - vstar s) ^ 2 := by
          rw [mul_pow, hw2]
        simp_rw [hw1, hw2, hw3, sum_row_of_mem_doublyStochastic (hW.doublyStochastic t) i,
          one_mul] at hcs
        exact hcs
      calc ∑ i : ι, (vtilde i s - vstar s) ^ 2
          ≤ ∑ i : ι, ∑ j : ι, W t i j * (v j s - vstar s) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hi i
        _ = ∑ j : ι, (∑ i : ι, W t i j) * (v j s - vstar s) ^ 2 := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
        _ = ∑ j : ι, (v j s - vstar s) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [sum_col_of_mem_doublyStochastic (hW.doublyStochastic t) j, one_mul]
    have hsum_v : ∑ i : ι, ∑ s : S, (vtilde i s - vstar s) ^ 2 ≤
        ∑ i : ι, ∑ s : S, (v i s - vstar s) ^ 2 := by
      rw [Finset.sum_comm]
      calc ∑ s : S, ∑ i : ι, (vtilde i s - vstar s) ^ 2
          ≤ ∑ s : S, ∑ j : ι, (v j s - vstar s) ^ 2 := Finset.sum_le_sum fun s _ ↦ hds s
        _ = ∑ i : ι, ∑ s : S, (v i s - vstar s) ^ 2 := Finset.sum_comm
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (∑ s : S, (vtilde i s - vstar s) ^ 2 +
            2 * ∑ s : S, (vtilde i s - vstar s) * d i s + ∑ s : S, (d i s) ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hproj i) (by positivity)
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, ∑ s : S, (v i s - vstar s) ^ 2 +
            2 * ∑ i : ι, ∑ s : S, (vtilde i s - vstar s) * d i s +
            ∑ i : ι, ∑ s : S, (d i s) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          gcongr
      _ = _ := by ring
  have hint_lhs :
      Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2) law :=
    integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
      simp only [rmapdValue_depends_frestrictLe rStep W τ tMix α β (t + 1) h]
  have hint_v :
      Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        (rmapdValue rStep W τ tMix α β t ω i s - vstar s) ^ 2) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      simp only [rmapdValue_depends_frestrictLe rStep W τ tMix α β t h]
  have hint_cross :
      Integrable (fun ω ↦ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
          rmapdPrimalGrad rStep W τ tMix α β t ω i s) law :=
    integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
      have h0 := frestrictLe_eq_of_succ' h
      have hstep : ω₁ (t + 1) = ω₂ (t + 1) := congrFun h ⟨t + 1, mem_Iic.2 le_rfl⟩
      simp only [rmapdConsensusValue_def, rmapdConsensusOccupancy_def, rmapdPrimalGrad_def,
        rmapdValue_depends_frestrictLe rStep W τ tMix α β t h0,
        rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h0, hstep]
  have hint_pg (i : ι) :
      Integrable (fun ω ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2) law := by
    let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
      let st := rmapdPrefixState rStep W τ tMix α β t h
      ∑ s : S, (primalGrad α st.1 (consensusVec (W t) st.1) z i s) ^ 2
    exact integrable_piLE_step t gs
  have hint_sq :
      Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2) law :=
    (integrable_finsetSum _ fun i _ ↦ hint_pg i).const_mul _
  have hmono := condExp_mono
    (m := Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t)
    hint_lhs ((hint_v.add hint_cross).add hint_sq) (ae_of_all _ hpt)
  have hadd1 := condExp_add (hint_v.add hint_cross) hint_sq (Filtration.piLE t) (μ := law)
  have hadd2 := condExp_add hint_v hint_cross (Filtration.piLE t) (μ := law)
  have hv_meas :
      StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t]
        (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdValue rStep W τ tMix α β t ω i s - vstar s) ^ 2) :=
    stronglyMeasurable_piLE_comp t fun h ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        ((rmapdPrefixState rStep W τ tMix α β t h).2 i s - vstar s) ^ 2
  have hv_ce := condExp_of_stronglyMeasurable (Filtration.piLE.le t) hv_meas hint_v
  have hcross_term (i : ι) (s : S) :
      law[fun ω ↦ (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
          rmapdPrimalGrad rStep W τ tMix α β t ω i s |
          Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] =ᵐ[law]
        fun ω ↦ (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
          (α * (∑ a : JointAction A, rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
            ∑ s₀ : S, ∑ a₀ : JointAction A,
              P s₀ a₀ s * rmapdOccupancy rStep W τ tMix α β t ω i (s₀, a₀))) := by
    let f : (ℕ → AgentStep ι S A) → ℝ :=
      fun ω ↦ rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s
    let g : (ℕ → AgentStep ι S A) → ℝ := fun ω ↦ rmapdPrimalGrad rStep W τ tMix α β t ω i s
    have hf_meas : StronglyMeasurable[Filtration.piLE t] f :=
      stronglyMeasurable_piLE_comp t fun h ↦
        consensusVec (W t) (rmapdPrefixState rStep W τ tMix α β t h).2 i s - vstar s
    have hg_int : Integrable g law := by
      let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
        let st := rmapdPrefixState rStep W τ tMix α β t h
        primalGrad α st.1 (consensusVec (W t) st.1) z i s
      exact integrable_piLE_step t gs
    have hfg_int : Integrable (fun ω ↦ f ω * g ω) law := by
      let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
        let st := rmapdPrefixState rStep W τ tMix α β t h
        (consensusVec (W t) st.2 i s - vstar s) *
          primalGrad α st.1 (consensusVec (W t) st.1) z i s
      exact integrable_piLE_step t gs
    have hpull := condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int hg_int
    filter_upwards [hpull, condExp_rmapdPrimalGrad P hP rStep hW hτ tMix α β t i s] with ω h1 h2
    change law[fun x ↦ f x * g x | Filtration.piLE t] ω =
        (f * law[g | Filtration.piLE t]) ω at h1
    rw [h1, Pi.mul_apply, h2]
  have hcross_ce :
      law[fun ω ↦ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s | Filtration.piLE t] =ᵐ[law]
        fun ω ↦ 2 * α * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
            ((rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) -
              ∑ s' : S, P s a s' *
                (rmapdConsensusValue rStep W τ tMix α β t ω i s' - vstar s')) := by
    have hfn : (fun ω ↦ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s) =
        (2 * (Fintype.card ι : ℝ)⁻¹) • fun ω ↦ ∑ i : ι, ∑ s : S,
          (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s := rfl
    have hsmul := condExp_smul (2 * (Fintype.card ι : ℝ)⁻¹)
      (fun ω ↦ ∑ i : ι, ∑ s : S,
        (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
          rmapdPrimalGrad rStep W τ tMix α β t ω i s) (Filtration.piLE t) (μ := law)
    have hint_i (i : ι) :
        Integrable (fun ω ↦ ∑ s : S,
          (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s) law := by
      let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
        let st := rmapdPrefixState rStep W τ tMix α β t h
        ∑ s : S, (consensusVec (W t) st.2 i s - vstar s) *
          primalGrad α st.1 (consensusVec (W t) st.1) z i s
      exact integrable_piLE_step t gs
    have hint_is (i : ι) (s : S) :
        Integrable (fun ω ↦ (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
          rmapdPrimalGrad rStep W τ tMix α β t ω i s) law := by
      let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
        let st := rmapdPrefixState rStep W τ tMix α β t h
        (consensusVec (W t) st.2 i s - vstar s) *
          primalGrad α st.1 (consensusVec (W t) st.1) z i s
      exact integrable_piLE_step t gs
    have hsum1 :
        law[fun ω ↦ ∑ i : ι, ∑ s : S,
            (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
              rmapdPrimalGrad rStep W τ tMix α β t ω i s | Filtration.piLE t] =ᵐ[law]
          ∑ i : ι, law[fun ω ↦ ∑ s : S,
            (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
              rmapdPrimalGrad rStep W τ tMix α β t ω i s | Filtration.piLE t] := by
      have h_eq : (fun ω ↦ ∑ i : ι, ∑ s : S,
            (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
              rmapdPrimalGrad rStep W τ tMix α β t ω i s) =
          ∑ i : ι, fun ω ↦ ∑ s : S,
            (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
              rmapdPrimalGrad rStep W τ tMix α β t ω i s := by
        ext ω; simp only [Finset.sum_apply]
      rw [h_eq]; exact condExp_finsetSum (fun i _ ↦ hint_i i) _
    have hsum2 : ∀ᵐ ω ∂law, ∀ i : ι,
        law[fun ω ↦ ∑ s : S, (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s | Filtration.piLE t] ω =
          ∑ s : S, law[fun ω ↦ (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s | Filtration.piLE t] ω := by
      refine ae_all_iff.2 fun i ↦ ?_
      have h_eq : (fun ω ↦ ∑ s : S, (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s) =
          ∑ s : S, fun ω ↦ (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t ω i s := by
        ext ω; simp only [Finset.sum_apply]
      filter_upwards [h_eq ▸ condExp_finsetSum (s := Finset.univ) (fun s _ ↦ hint_is i s)
        (Filtration.piLE t) (μ := law)] with ω hω
      simpa only [Finset.sum_apply] using hω
    have h_all : ∀ᵐ ω ∂law, ∀ i s,
        law[fun x ↦ (rmapdConsensusValue rStep W τ tMix α β t x i s - vstar s) *
            rmapdPrimalGrad rStep W τ tMix α β t x i s | Filtration.piLE t] ω =
          (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            (α * (∑ a : JointAction A, rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
              ∑ s₀ : S, ∑ a₀ : JointAction A,
                P s₀ a₀ s * rmapdOccupancy rStep W τ tMix α β t ω i (s₀, a₀))) :=
      ae_all_iff.2 fun i ↦ ae_all_iff.2 fun s ↦ hcross_term i s
    filter_upwards [hsmul, hsum1, hsum2, h_all] with ω hsm hs1 hs2 hall
    rw [hfn, hsm, Pi.smul_apply, smul_eq_mul, hs1]
    simp only [Finset.sum_apply, hs2, hall]
    have hrearrange (i : ι) :
        ∑ s : S, (rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) *
            (α * (∑ a : JointAction A, rmapdOccupancy rStep W τ tMix α β t ω i (s, a) -
              ∑ s₀ : S, ∑ a₀ : JointAction A,
                P s₀ a₀ s * rmapdOccupancy rStep W τ tMix α β t ω i (s₀, a₀))) =
          α * ∑ s : S, ∑ a : JointAction A,
            (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
              ((rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) -
                ∑ s' : S, P s a s' *
                  (rmapdConsensusValue rStep W τ tMix α β t ω i s' - vstar s')) := by
      let y := fun s : S ↦ rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s
      let μ := rmapdOccupancy rStep W τ tMix α β t ω i
      have h0 (s : S) : ∑ a : JointAction A, μstar (s, a) -
          ∑ s₀ : S, ∑ a₀ : JointAction A, P s₀ a₀ s * μstar (s₀, a₀) = 0 :=
        sub_eq_zero.mpr (hflow s)
      calc ∑ s : S, y s * (α * (∑ a, μ (s, a) - ∑ s₀, ∑ a₀, P s₀ a₀ s * μ (s₀, a₀)))
          = α * (∑ s : S, y s * (∑ a, (μ (s, a) - μstar (s, a))) -
              ∑ s : S, y s * ∑ s₀ : S, ∑ a₀ : JointAction A,
                P s₀ a₀ s * (μ (s₀, a₀) - μstar (s₀, a₀))) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hs_eq : ∑ a, (μ (s, a) - μstar (s, a)) -
                ∑ s₀, ∑ a₀, P s₀ a₀ s * (μ (s₀, a₀) - μstar (s₀, a₀)) =
                ∑ a, μ (s, a) - ∑ s₀, ∑ a₀, P s₀ a₀ s * μ (s₀, a₀) := by
              simp_rw [Finset.sum_sub_distrib, mul_sub, Finset.sum_sub_distrib]
              linarith [h0 s]
            rw [← mul_sub, hs_eq]; ring
        _ = α * (∑ s : S, ∑ a : JointAction A, (μ (s, a) - μstar (s, a)) * y s -
              ∑ s₀ : S, ∑ a₀ : JointAction A,
                (μ (s₀, a₀) - μstar (s₀, a₀)) * ∑ s' : S, P s₀ a₀ s' * y s') := by
            congr 1; congr 1
            · refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
            · calc ∑ s : S, y s * ∑ s₀ : S, ∑ a₀ : JointAction A,
                      P s₀ a₀ s * (μ (s₀, a₀) - μstar (s₀, a₀))
                  = ∑ s : S, ∑ s₀ : S, ∑ a₀ : JointAction A,
                      y s * (P s₀ a₀ s * (μ (s₀, a₀) - μstar (s₀, a₀))) := by
                    simp_rw [Finset.mul_sum]
                _ = ∑ s₀ : S, ∑ s : S, ∑ a₀ : JointAction A,
                      y s * (P s₀ a₀ s * (μ (s₀, a₀) - μstar (s₀, a₀))) := Finset.sum_comm
                _ = ∑ s₀ : S, ∑ a₀ : JointAction A, ∑ s' : S,
                      (μ (s₀, a₀) - μstar (s₀, a₀)) * (P s₀ a₀ s' * y s') := by
                    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
                    rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl fun a₀ _ ↦ ?_
                    exact Finset.sum_congr rfl fun s' _ ↦ by ring
                _ = ∑ s₀ : S, ∑ a₀ : JointAction A,
                      (μ (s₀, a₀) - μstar (s₀, a₀)) * ∑ s' : S, P s₀ a₀ s' * y s' := by
                    refine Finset.sum_congr rfl fun s₀ _ ↦
                      Finset.sum_congr rfl fun a₀ _ ↦ (Finset.mul_sum _ _ _).symm
        _ = α * ∑ s : S, ∑ a : JointAction A,
              (μ (s, a) - μstar (s, a)) * (y s - ∑ s' : S, P s a s' * y s') := by
            rw [← Finset.sum_sub_distrib]; congr 1
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
    simp_rw [hrearrange, ← Finset.mul_sum]; ring
  have hsq_ce :
      law[fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 | Filtration.piLE t] ≤ᵐ[law]
        fun _ ↦ (2 / η) * α ^ 2 := by
    have hfn : (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2) =
        (Fintype.card ι : ℝ)⁻¹ • fun ω ↦ ∑ i : ι, ∑ s : S,
          (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 := rfl
    have hsmul := condExp_smul ((Fintype.card ι : ℝ)⁻¹)
      (fun ω ↦ ∑ i : ι, ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2)
      (Filtration.piLE t) (μ := law)
    have hsum_fn : (fun ω ↦ ∑ i : ι, ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2) =
        ∑ i : ι, fun ω ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t ω i s) ^ 2 := by
      ext ω; simp only [Finset.sum_apply]
    have hsum_ce := hsum_fn ▸ condExp_finsetSum (s := Finset.univ)
      (fun i _ ↦ hint_pg i) (Filtration.piLE t) (μ := law)
    have h_all : ∀ᵐ ω ∂law, ∀ i : ι,
        law[fun x ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t x i s) ^ 2 |
          Filtration.piLE t] ω ≤ (2 / η) * α ^ 2 :=
      ae_all_iff.2 fun i ↦ condExp_sum_sq_rmapdPrimalGrad_le P hP rStep hW hτ tMix α β t i
    filter_upwards [hsmul, hsum_ce, h_all] with ω hsm hs hle
    rw [hfn, hsm, Pi.smul_apply, smul_eq_mul, hs]
    simp only [Finset.sum_apply]
    calc (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          law[fun x ↦ ∑ s : S, (rmapdPrimalGrad rStep W τ tMix α β t x i s) ^ 2 |
            Filtration.piLE t] ω
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (2 / η) * α ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
      _ = (2 / η) * α ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hN_pos.ne', one_mul]
  filter_upwards [hmono, hadd1, hadd2, EventuallyEq.of_eq hv_ce, hcross_ce, hsq_ce] with
    ω hm ha1 ha2 hv hc hsq
  calc law[fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
          (rmapdValue rStep W τ tMix α β (t + 1) ω' i s - vstar s) ^ 2 |
          Filtration.piLE t] ω
      ≤ (law[(fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
            (rmapdValue rStep W τ tMix α β t ω' i s - vstar s) ^ 2) +
          fun ω' ↦ 2 * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
            (rmapdConsensusValue rStep W τ tMix α β t ω' i s - vstar s) *
              rmapdPrimalGrad rStep W τ tMix α β t ω' i s | Filtration.piLE t] +
          law[fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
            (rmapdPrimalGrad rStep W τ tMix α β t ω' i s) ^ 2 | Filtration.piLE t]) ω :=
        hm.trans_eq ha1
    _ = _ := by rw [Pi.add_apply, ha2, Pi.add_apply, hv, hc]
    _ ≤ _ := by linarith [hsq]

end ValueDecrement

section InitBound

/-- Upper bound `ℰ₀ = log(|S| * |A|) + 2` on the initial Lyapunov value `ℰ_0`. -/
noncomputable def rmapdInitBound {ι : Type*} (S : Type*) (A : ι → Type*) [Fintype ι]
    [DecidableEq ι] [Fintype S] [∀ i, Fintype (A i)] : ℝ :=
  Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) + 2

lemma rmapdInitBound_def {ι : Type*} (S : Type*) (A : ι → Type*) [Fintype ι] [DecidableEq ι]
    [Fintype S] [∀ i, Fintype (A i)] :
    rmapdInitBound S A =
      Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) + 2 := rfl

theorem two_le_rmapdInitBound {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] [Nonempty S] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] :
    2 ≤ rmapdInitBound S A := by
  have h1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast Fintype.card_pos
  have h2 : (1 : ℝ) ≤ (Fintype.card (JointAction A) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog : 0 ≤ Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 h2)
  rw [rmapdInitBound_def]; linarith

end InitBound

section LyapunovAndMartingale

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S]
  [Nonempty S] [∀ i, Fintype (A i)] [DecidableEq (JointAction A)] [∀ i, Nonempty (A i)]

omit [Nonempty S] in
/-- Repaired Lyapunov function `ℰ_t` combining agent-averaged KL divergence
`n⁻¹ ∑ i, D_KL(μ* ‖ μ_i^t)` and agent-averaged normalized value error
`(2 |S| tMix²)⁻¹ n⁻¹ ∑ i, ‖v_i^t - v*‖₂²`. -/
noncomputable def lyapunovFn (P : S → JointAction A → S → ℝ) (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv (optOccupancy hU rStep)
      (rmapdOccupancy rStep W τ tMix α β t ω i) +
    (2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, ∑ s : S, (rmapdValue rStep W τ tMix α β t ω i s - optBias hU rStep s) ^ 2

omit [Nonempty S] in
lemma lyapunovFn_def (P : S → JointAction A → S → ℝ) (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    lyapunovFn P hU rStep W τ tMix α β t ω =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv (optOccupancy hU rStep)
          (rmapdOccupancy rStep W τ tMix α β t ω i) +
        (2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
          ∑ i : ι, ∑ s : S,
            (rmapdValue rStep W τ tMix α β t ω i s - optBias hU rStep s) ^ 2 := rfl

lemma lyapunovFn_nonneg [Nonempty ι] {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α β : ℝ) (t : ℕ)
    (ω : ℕ → AgentStep ι S A) :
    0 ≤ lyapunovFn P hU rStep W τ tMix α β t ω := by
  have hflow := optOccupancy_flow_conservation hU rStep
  have hμstar_prob : IsProbDist (optOccupancy hU rStep) := isProbDist_iff.mpr ⟨hflow.1, hflow.2.2⟩
  have hocc_prob (i : ι) : IsProbDist (rmapdOccupancy rStep W τ tMix α β t ω i) :=
    isProbDist_of_mem_occupancySet (rmapdOccupancy_mem_occupancySet hW hτ tMix α β t ω i)
  have hkl (i : ι) :
      0 ≤ InformationTheory.discreteKLDiv (optOccupancy hU rStep)
        (rmapdOccupancy rStep W τ tMix α β t ω i) :=
    InformationTheory.discreteKLDiv_nonneg hμstar_prob.nonneg (hocc_prob i).nonneg
      hμstar_prob.sum_eq_one (hocc_prob i).sum_eq_one
      fun sa h0 ↦ absurd h0 (rmapdOccupancy_pos hW hτ tMix α β t ω i sa).ne'
  rw [lyapunovFn_def]
  exact add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ hkl i))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
      Finset.sum_nonneg fun s _ ↦ sq_nonneg _))

omit [Nonempty S] in
/-- Repaired duality gap quantifier
`𝒟_t = λ* + ∑ s a, μ̄^t(s, a) * ((I - P_a) v*(s) - r(s, a))`. -/
noncomputable def dualityGapFn (P : S → JointAction A → S → ℝ) (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) : ℝ :=
  optAvgReward hU rStep + ∑ s : S, ∑ a : JointAction A,
    rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
      (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' - teamReward P rStep s a)

omit [Nonempty S] in
lemma dualityGapFn_def (P : S → JointAction A → S → ℝ) (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (tMix : ℕ)
    (α β : ℝ) (t : ℕ) (ω : ℕ → AgentStep ι S A) :
    dualityGapFn P hU rStep W τ tMix α β t ω =
      optAvgReward hU rStep + ∑ s : S, ∑ a : JointAction A,
        rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
          (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
            teamReward P rStep s a) := rfl

theorem dualityGapFn_nonneg [Nonempty ι] {P : S → JointAction A → S → ℝ} (hU : IsUnichainMDP P)
    (rStep : ι → S → JointAction A → S → ℝ) {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ}
    (hW : IsPeriodicNetwork W B η) (hτ : 1 < τ) (tMix : ℕ) (α β : ℝ) (t : ℕ)
    (ω : ℕ → AgentStep ι S A) :
    0 ≤ dualityGapFn P hU rStep W τ tMix α β t ω := by
  have hmem := rmapdMeanOccupancy_mem_occupancySet (rStep := rStep) hW hτ tMix α β t ω
  have hsum : ∑ s : S, ∑ a : JointAction A,
      rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) * optAvgReward hU rStep =
      optAvgReward hU rStep := by
    simp_rw [← Finset.sum_mul, ← Fintype.sum_prod_type, hmem.2.1, one_mul]
  rw [dualityGapFn_def, ← hsum, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun s _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  have hdual := optBias_dual_ineq hU rStep s a
  have hcomb :
      rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) * optAvgReward hU rStep +
          rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
            (optBias hU rStep s - ∑ s' : S, P s a s' * optBias hU rStep s' -
              teamReward P rStep s a) =
        rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a) *
          (optAvgReward hU rStep + optBias hU rStep s -
            ∑ s' : S, P s a s' * optBias hU rStep s' - teamReward P rStep s a) := by ring
  rw [hcomb]
  exact mul_nonneg (hmem.1 (s, a)) hdual

theorem lyapunovFn_zero_le [Nonempty ι] {P : S → JointAction A → S → ℝ}
    (rStep : ι → S → JointAction A → S → ℝ) {rMix : ℕ} (hr : IsLocalStepRewards rStep)
    (hFM : IsFastMixingMDP P rMix) (W : ℕ → Matrix ι ι ℝ) (τ : ℝ) (α β : ℝ)
    (ω : ℕ → AgentStep ι S A) :
    lyapunovFn P hFM.isUnichain rStep W τ rMix α β 0 ω ≤ rmapdInitBound S A := by
  let hU := hFM.isUnichain
  have hN_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htMix_pos : (0 : ℝ) < (rMix : ℝ) := Nat.cast_pos.mpr hFM.one_le_tMix
  have hflow := optOccupancy_flow_conservation hU rStep
  have hkl0 : InformationTheory.discreteKLDiv (optOccupancy hU rStep)
        (uniformOccupancy : S × JointAction A → ℝ) ≤
      Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) := by
    rw [InformationTheory.discreteKLDiv_def]
    have hpt (sa : S × JointAction A) :
        (if optOccupancy hU rStep sa = 0 then 0 else optOccupancy hU rStep sa *
            Real.log (optOccupancy hU rStep sa / (uniformOccupancy sa))) ≤
          optOccupancy hU rStep sa *
            Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) := by
      by_cases h0 : optOccupancy hU rStep sa = 0
      · simp only [h0, ↓reduceIte, zero_mul, le_refl]
      · have hpos : 0 < optOccupancy hU rStep sa := lt_of_le_of_ne (hflow.1 sa) (Ne.symm h0)
        have hle1 : optOccupancy hU rStep sa ≤ 1 := by
          rw [← hflow.2.2]
          exact Finset.single_le_sum (fun x _ ↦ hflow.1 x) (Finset.mem_univ sa)
        have hlog_le : Real.log (optOccupancy hU rStep sa) ≤ 0 :=
          Real.log_nonpos hpos.le hle1
        have hcard_pos : (0 : ℝ) < (Fintype.card (S × JointAction A) : ℝ) := by
          rw [Fintype.card_prod, Nat.cast_mul]; positivity
        have hdiv : optOccupancy hU rStep sa / uniformOccupancy sa =
            optOccupancy hU rStep sa *
              ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) := by
          rw [uniformOccupancy_apply, Fintype.card_prod, Nat.cast_mul, div_inv_eq_mul]
        simp only [h0, ↓reduceIte, hdiv,
          Real.log_mul hpos.ne' (by positivity :
            (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) ≠ 0)]
        nlinarith
    calc ∑ sa : S × JointAction A,
          (if optOccupancy hU rStep sa = 0 then 0 else optOccupancy hU rStep sa *
            Real.log (optOccupancy hU rStep sa / uniformOccupancy sa))
        ≤ ∑ sa : S × JointAction A, optOccupancy hU rStep sa *
            Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) :=
          Finset.sum_le_sum fun sa _ ↦ hpt sa
      _ = Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) := by
          rw [← Finset.sum_mul, hflow.2.2, one_mul]
  have hval0 : ∑ s : S, (0 - optBias hU rStep s) ^ 2 ≤
      4 * (Fintype.card S : ℝ) * (rMix : ℝ) ^ 2 := by
    have hpt (s : S) : (0 - optBias hU rStep s) ^ 2 ≤ 4 * (rMix : ℝ) ^ 2 := by
      have hb := norm_optBias_le_two_mul_tMix hr hFM s
      have hsq : |optBias hU rStep s| ^ 2 ≤ (2 * (rMix : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hb 2
      rw [sq_abs] at hsq
      linarith
    calc ∑ s : S, (0 - optBias hU rStep s) ^ 2
        ≤ ∑ _s : S, 4 * (rMix : ℝ) ^ 2 := Finset.sum_le_sum fun s _ ↦ hpt s
      _ = 4 * (Fintype.card S : ℝ) * (rMix : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  rw [lyapunovFn_def, rmapdOccupancy_zero, rmapdValue_zero]
  have hpart1 : (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, InformationTheory.discreteKLDiv
        (optOccupancy hU rStep) (uniformOccupancy : S × JointAction A → ℝ) ≤
      Real.log ((Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ)) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hN_pos.ne', one_mul]
    exact hkl0
  have hpart2 : (2 * (Fintype.card S : ℝ) * (rMix : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
      ∑ _i : ι, ∑ s : S, ((0 : ℝ) - optBias hU rStep s) ^ 2 ≤ 2 := by
    have hinner : ∑ _i : ι, ∑ s : S, ((0 : ℝ) - optBias hU rStep s) ^ 2 ≤
        (Fintype.card ι : ℝ) * (4 * (Fintype.card S : ℝ) * (rMix : ℝ) ^ 2) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left hval0 hN_pos.le
    calc (2 * (Fintype.card S : ℝ) * (rMix : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
          ∑ _i : ι, ∑ s : S, ((0 : ℝ) - optBias hU rStep s) ^ 2
        ≤ (2 * (Fintype.card S : ℝ) * (rMix : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
            ((Fintype.card ι : ℝ) * (4 * (Fintype.card S : ℝ) * (rMix : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = 2 := by field_simp [hN_pos.ne', hS_pos.ne', htMix_pos.ne']; ring
  rw [rmapdInitBound_def]
  exact add_le_add hpart1 hpart2

/-- **Repaired Lemma 1 (`lemma:KL_divergence_martingale`)**: one-step conditional expectation
descent for `lyapunovFn` with step balance `α = |S| * tMix² * β`. -/
theorem kl_divergence_martingale [Nonempty ι] [MeasurableSpace (AgentStep ι S A)]
    [MeasurableSingletonClass (AgentStep ι S A)] {P : S → JointAction A → S → ℝ}
    {rStep : ι → S → JointAction A → S → ℝ} (hr : IsLocalStepRewards rStep)
    {W : ℕ → Matrix ι ι ℝ} {B : ℕ} {η τ : ℝ} (hW : IsPeriodicNetwork W B η)
    (hE : IsErgodicMDP P τ) {tMix : ℕ} (hFM : IsFastMixingMDP P tMix) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℕ) :
    let α := (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β
    let hU := hE.isUnichain
    let law := rmapdLaw P hU.isMDPTransitionKernel rStep hW hE.one_lt_tau tMix α β
    law[lyapunovFn P hU rStep W τ tMix α β (t + 1) |
        Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t] ≤ᵐ[law]
      fun ω ↦ lyapunovFn P hU rStep W τ tMix α β t ω -
        β * dualityGapFn P hU rStep W τ tMix α β t ω +
        (2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) +
          (1 / η) * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2) * β ^ 2 +
        β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - optOccupancy hU rStep (s, a)) *
            ((rmapdConsensusValue rStep W τ tMix α β t ω i s -
                rmapdMeanValue rStep W τ tMix α β t ω s) -
              ∑ s' : S, P s a s' * (rmapdConsensusValue rStep W τ tMix α β t ω i s' -
                rmapdMeanValue rStep W τ tMix α β t ω s')) +
        β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - optOccupancy hU rStep (s, a)) *
            (∑ s' : S, P s a s' * (rmapdValue rStep W τ tMix α β t ω i s' -
                rmapdMeanValue rStep W τ tMix α β t ω s') -
              (rmapdValue rStep W τ tMix α β t ω i s -
                rmapdMeanValue rStep W τ tMix α β t ω s)) +
        β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) -
            rmapdMeanOccupancy rStep W τ tMix α β t ω (s, a)) *
              (∑ s' : S, P s a s' * optBias hU rStep s' - optBias hU rStep s +
                localReward P rStep i s a) := by
  intro α hU law
  let hP := hU.isMDPTransitionKernel
  let hτ := hE.one_lt_tau
  let μstar := optOccupancy hU rStep
  let vstar := optBias hU rStep
  have hμstar_mem : μstar ∈ occupancySet τ := optOccupancy_mem_occupancySet hE rStep
  have hvstar_mem : vstar ∈ valueBoundSet tMix := by
    simpa only [vstar, Subsingleton.elim hU hFM.isUnichain] using optBias_mem_valueBoundSet hr hFM
  have hflow := optOccupancy_flow_conservation hU rStep
  have hS_pos : (0 : ℝ) < (Fintype.card S : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have htMix_pos : (0 : ℝ) < (tMix : ℝ) := Nat.cast_pos.mpr hFM.one_le_tMix
  have hc_pos : (0 : ℝ) < (2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ := by positivity
  have hkl_det (ω : ℕ → AgentStep ι S A) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv μstar
          (rmapdOccupancy rStep W τ tMix α β (t + 1) ω i) ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv μstar
            (rmapdOccupancy rStep W τ tMix α β t ω i) +
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
              rmapdDualGrad rStep W τ tMix α β t ω i sa +
          (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
            rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa *
              (rmapdDualGrad rStep W τ tMix α β t ω i sa) ^ 2 := by
    linarith [kl_decrement_deterministic hW hτ hr tMix α hβ t ω hμstar_mem]
  have hint_kl1 : Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      InformationTheory.discreteKLDiv μstar
        (rmapdOccupancy rStep W τ tMix α β (t + 1) ω i)) law :=
    integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
      simp only [rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β (t + 1) h]
  have hint_kl0 : Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      InformationTheory.discreteKLDiv μstar (rmapdOccupancy rStep W τ tMix α β t ω i)) law :=
    integrable_of_dependsOn_frestrictLe t _ fun ω₁ ω₂ h ↦ by
      simp only [rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h]
  have hint_occ : Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
      ∑ sa : S × JointAction A, (rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa - μstar sa) *
        rmapdDualGrad rStep W τ tMix α β t ω i sa) law :=
    integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
      have h0 := frestrictLe_eq_of_succ' h
      have hstep : ω₁ (t + 1) = ω₂ (t + 1) := congrFun h ⟨t + 1, mem_Iic.2 le_rfl⟩
      simp only [rmapdConsensusOccupancy_def, rmapdDualGrad_def,
        rmapdOccupancy_depends_frestrictLe rStep W τ tMix α β t h0,
        rmapdValue_depends_frestrictLe rStep W τ tMix α β t h0, hstep]
  have hint_ms_i (i : ι) : Integrable (fun ω ↦ ∑ s : S, ∑ a : JointAction A,
      rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
        (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2) law := by
    let gs : ((_ : Iic t) → AgentStep ι S A) → AgentStep ι S A → ℝ := fun h z ↦
      let st := rmapdPrefixState rStep W τ tMix α β t h
      let μtilde := consensusVec (W t) st.1
      ∑ s : S, ∑ a : JointAction A,
        μtilde i (s, a) * (dualGrad rStep tMix β μtilde st.2 z i (s, a)) ^ 2
    exact integrable_piLE_step t gs
  have hint_ms : Integrable (fun ω ↦ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι,
      ∑ sa : S × JointAction A, rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa *
        (rmapdDualGrad rStep W τ tMix α β t ω i sa) ^ 2) law := by
    simp_rw [Fintype.sum_prod_type]
    exact (integrable_finsetSum _ fun i _ ↦ hint_ms_i i).const_mul _
  have hint_val1 : Integrable (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
      (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2) law :=
    integrable_of_dependsOn_frestrictLe (t + 1) _ fun ω₁ ω₂ h ↦ by
      simp only [rmapdValue_depends_frestrictLe rStep W τ tMix α β (t + 1) h]
  have hkl_mono := condExp_mono
    (m := Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t)
    hint_kl1 ((hint_kl0.add hint_occ).add hint_ms) (ae_of_all _ hkl_det)
  have hkl_add1 := condExp_add (hint_kl0.add hint_occ) hint_ms (Filtration.piLE t) (μ := law)
  have hkl_add2 := condExp_add hint_kl0 hint_occ (Filtration.piLE t) (μ := law)
  have hkl0_meas : StronglyMeasurable[Filtration.piLE (X := fun _ : ℕ ↦ AgentStep ι S A) t]
      (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        InformationTheory.discreteKLDiv μstar (rmapdOccupancy rStep W τ tMix α β t ω i)) :=
    stronglyMeasurable_piLE_comp t fun h ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
        InformationTheory.discreteKLDiv μstar ((rmapdPrefixState rStep W τ tMix α β t h).1 i)
  have hkl0_ce := condExp_of_stronglyMeasurable (Filtration.piLE.le t) hkl0_meas hint_kl0
  have hms_ce :
      law[fun ω ↦ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa *
            (rmapdDualGrad rStep W τ tMix α β t ω i sa) ^ 2 | Filtration.piLE t] ≤ᵐ[law]
        fun _ ↦ 2 * (shiftParam tMix) ^ 2 * β ^ 2 *
          (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) := by
    have hfn : (fun ω ↦ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i sa *
            (rmapdDualGrad rStep W τ tMix α β t ω i sa) ^ 2) =
        (2 * (Fintype.card ι : ℝ))⁻¹ • fun ω ↦ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 := by
      ext ω; simp_rw [Fintype.sum_prod_type]; rfl
    have hsmul := condExp_smul ((2 * (Fintype.card ι : ℝ))⁻¹)
      (fun ω ↦ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
        rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
          (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2) (Filtration.piLE t) (μ := law)
    have hsum_fn : (fun ω ↦ ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2) =
        ∑ i : ι, fun ω ↦ ∑ s : S, ∑ a : JointAction A,
          rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) *
            (rmapdDualGrad rStep W τ tMix α β t ω i (s, a)) ^ 2 := by
      ext ω; simp only [Finset.sum_apply]
    have hsum_ce := hsum_fn ▸ condExp_finsetSum (s := Finset.univ)
      (fun i _ ↦ hint_ms_i i) (Filtration.piLE t) (μ := law)
    have h_all : ∀ᵐ ω ∂law, ∀ i : ι,
        law[fun x ↦ ∑ s : S, ∑ a : JointAction A,
            rmapdConsensusOccupancy rStep W τ tMix α β t x i (s, a) *
              (rmapdDualGrad rStep W τ tMix α β t x i (s, a)) ^ 2 |
            Filtration.piLE t] ω ≤
          4 * (shiftParam tMix) ^ 2 * β ^ 2 *
            (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) :=
      ae_all_iff.2 fun i ↦ mean_square_dual P hP hr hW hτ tMix α hβ t i
    have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    filter_upwards [hsmul, hsum_ce, h_all] with ω hsm hs hle
    rw [hfn, hsm, Pi.smul_apply, smul_eq_mul, hs]; simp only [Finset.sum_apply]
    calc (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι,
          law[fun x ↦ ∑ s : S, ∑ a : JointAction A,
              rmapdConsensusOccupancy rStep W τ tMix α β t x i (s, a) *
                (rmapdDualGrad rStep W τ tMix α β t x i (s, a)) ^ 2 |
              Filtration.piLE t] ω
        ≤ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ _i : ι,
            4 * (shiftParam tMix) ^ 2 * β ^ 2 *
              (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)
      _ = 2 * (shiftParam tMix) ^ 2 * β ^ 2 *
            (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hN_ne]; ring
  have hlyap_add :
      law[lyapunovFn P hU rStep W τ tMix α β (t + 1) | Filtration.piLE t] =ᵐ[law]
        law[fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv
            μstar (rmapdOccupancy rStep W τ tMix α β (t + 1) ω i) | Filtration.piLE t] +
          ((2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ •
            law[fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
              (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2 |
              Filtration.piLE t]) := by
    have hsplit : lyapunovFn P hU rStep W τ tMix α β (t + 1) =
        (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
            InformationTheory.discreteKLDiv μstar
              (rmapdOccupancy rStep W τ tMix α β (t + 1) ω i)) +
          ((2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ •
            fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
              (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2) := by
      ext ω; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lyapunovFn_def]
      dsimp only [μstar, vstar]; ring
    have hadd := condExp_add hint_kl1
      (hint_val1.smul ((2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹))
      (Filtration.piLE t) (μ := law)
    have hsm := condExp_smul ((2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹)
      (fun ω ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
        (rmapdValue rStep W τ tMix α β (t + 1) ω i s - vstar s) ^ 2)
      (Filtration.piLE t) (μ := law)
    filter_upwards [hadd, hsm] with ω ha hs
    rw [hsplit, ha, Pi.add_apply, Pi.add_apply, hs]
  have hocc := occupancy_decrement P hP rStep hW hτ tMix α β t hμstar_mem
  have hval := value_decrement P hP rStep hW hτ tMix α β t hvstar_mem hflow.2.1
  filter_upwards [hlyap_add, hkl_mono, hkl_add1, hkl_add2, EventuallyEq.of_eq hkl0_ce,
    hocc, hms_ce, hval] with ω hly hm ha1 ha2 h0 ho hms hv
  have hkl_tot :
      law[fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
          InformationTheory.discreteKLDiv μstar
            (rmapdOccupancy rStep W τ tMix α β (t + 1) ω' i) |
          Filtration.piLE t] ω ≤
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
            InformationTheory.discreteKLDiv μstar (rmapdOccupancy rStep W τ tMix α β t ω i) +
          β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
              (∑ s' : S, P s a s' * rmapdValue rStep W τ tMix α β t ω i s' -
                rmapdValue rStep W τ tMix α β t ω i s + localReward P rStep i s a) +
          2 * (shiftParam tMix) ^ 2 * β ^ 2 *
            (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) := by
    calc law[fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
            InformationTheory.discreteKLDiv μstar
              (rmapdOccupancy rStep W τ tMix α β (t + 1) ω' i) |
            Filtration.piLE t] ω
        ≤ (law[(fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
              InformationTheory.discreteKLDiv μstar
                (rmapdOccupancy rStep W τ tMix α β t ω' i)) +
            fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
              (rmapdConsensusOccupancy rStep W τ tMix α β t ω' i sa - μstar sa) *
                rmapdDualGrad rStep W τ tMix α β t ω' i sa | Filtration.piLE t] +
            law[fun ω' ↦ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
              rmapdConsensusOccupancy rStep W τ tMix α β t ω' i sa *
                (rmapdDualGrad rStep W τ tMix α β t ω' i sa) ^ 2 |
              Filtration.piLE t]) ω := hm.trans_eq ha1
      _ = ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι,
              InformationTheory.discreteKLDiv μstar
                (rmapdOccupancy rStep W τ tMix α β t ω i) +
            β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
              (rmapdConsensusOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
                (∑ s' : S, P s a s' * rmapdValue rStep W τ tMix α β t ω i s' -
                  rmapdValue rStep W τ tMix α β t ω i s + localReward P rStep i s a)) +
          law[fun ω' ↦ (2 * (Fintype.card ι : ℝ))⁻¹ * ∑ i : ι, ∑ sa : S × JointAction A,
            rmapdConsensusOccupancy rStep W τ tMix α β t ω' i sa *
              (rmapdDualGrad rStep W τ tMix α β t ω' i sa) ^ 2 |
            Filtration.piLE t] ω := by
          rw [Pi.add_apply, ha2, Pi.add_apply, h0, ho]
      _ ≤ _ := add_le_add le_rfl hms
  have hval_tot :
      (2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ *
          law[fun ω' ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S,
            (rmapdValue rStep W τ tMix α β (t + 1) ω' i s - vstar s) ^ 2 |
            Filtration.piLE t] ω ≤
        (2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, ∑ s : S, (rmapdValue rStep W τ tMix α β t ω i s - vstar s) ^ 2 +
          β * (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (rmapdOccupancy rStep W τ tMix α β t ω i (s, a) - μstar (s, a)) *
              ((rmapdConsensusValue rStep W τ tMix α β t ω i s - vstar s) -
                ∑ s' : S, P s a s' *
                  (rmapdConsensusValue rStep W τ tMix α β t ω i s' - vstar s')) +
          (1 / η) * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2 * β ^ 2 := by
    refine (mul_le_mul_of_nonneg_left hv hc_pos.le).trans_eq ?_
    dsimp only [α]
    field_simp [hS_pos.ne', htMix_pos.ne']
    ring
  let μ := rmapdOccupancy rStep W τ tMix α β t ω
  let μtilde := rmapdConsensusOccupancy rStep W τ tMix α β t ω
  let μbar := rmapdMeanOccupancy rStep W τ tMix α β t ω
  let v := rmapdValue rStep W τ tMix α β t ω
  let vtilde := rmapdConsensusValue rStep W τ tMix α β t ω
  let vbar := rmapdMeanValue rStep W τ tMix α β t ω
  have hcancel_bar :
      (∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μ i (s, a) - μstar (s, a)) *
            ((vbar s - vstar s) - ∑ s' : S, P s a s' * (vbar s' - vstar s'))) +
        ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μtilde i (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * (vbar s' - vstar s') - (vbar s - vstar s)) = 0 := by
    have hμ_sum (s : S) (a : JointAction A) : ∑ i : ι, μtilde i (s, a) = ∑ i : ι, μ i (s, a) :=
      sum_consensusVec_eq (hW.doublyStochastic t) μ (s, a)
    rw [Finset.sum_comm]
    have hs1 : ∑ s : S, ∑ i : ι, ∑ a : JointAction A, (μ i (s, a) - μstar (s, a)) *
          ((vbar s - vstar s) - ∑ s' : S, P s a s' * (vbar s' - vstar s')) =
        ∑ s : S, ∑ a : JointAction A, (∑ i : ι, (μ i (s, a) - μstar (s, a))) *
          ((vbar s - vstar s) - ∑ s' : S, P s a s' * (vbar s' - vstar s')) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    have hs2 : ∑ i : ι, ∑ s : S, ∑ a : JointAction A, (μtilde i (s, a) - μstar (s, a)) *
          (∑ s' : S, P s a s' * (vbar s' - vstar s') - (vbar s - vstar s)) =
        ∑ s : S, ∑ a : JointAction A, (∑ i : ι, (μtilde i (s, a) - μstar (s, a))) *
          (∑ s' : S, P s a s' * (vbar s' - vstar s') - (vbar s - vstar s)) := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    simp only [Finset.sum_sub_distrib, hμ_sum s a]; ring
  have hcomp_slack :
      ∑ s : S, ∑ a : JointAction A,
          μstar (s, a) * (∑ s' : S, P s a s' * vstar s' - vstar s + teamReward P rStep s a) =
        optAvgReward hU rStep := by
    have hsum_eq : ∑ s : S, ∑ a : JointAction A,
        μstar (s, a) * (∑ s' : S, P s a s' * vstar s' - vstar s + teamReward P rStep s a) -
        ∑ s : S, ∑ a : JointAction A, μstar (s, a) * optAvgReward hU rStep = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun s _ ↦ ?_; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← mul_sub]
      simpa only [vstar, μstar, add_sub_assoc] using
        optOccupancy_complementary_slackness hU rStep s a
    have hlam : ∑ s : S, ∑ a : JointAction A, μstar (s, a) * optAvgReward hU rStep =
        optAvgReward hU rStep := by
      simp_rw [← Finset.sum_mul]
      rw [← Fintype.sum_prod_type', hflow.2.2, one_mul]
    linarith
  have hmean_μtilde (s : S) (a : JointAction A) :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, μtilde i (s, a) = μbar (s, a) := by
    change (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, consensusVec (W t) μ i (s, a) = agentMean μ (s, a)
    rw [sum_consensusVec_eq (hW.doublyStochastic t) μ (s, a)]; rfl
  have hgap_id :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μbar (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) =
        -dualityGapFn P hU rStep W τ tMix α β t ω := by
    have h1 : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μbar (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) =
        ∑ s : S, ∑ a : JointAction A, (μbar (s, a) - μstar (s, a)) *
          (∑ s' : S, P s a s' * vstar s' - vstar s + teamReward P rStep s a) := by
      rw [Finset.sum_comm]
      have hmid : ∑ s : S, ∑ i : ι, ∑ a : JointAction A, (μbar (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) =
          ∑ s : S, ∑ a : JointAction A, ∑ i : ι, (μbar (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      rw [hmid, Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, ← card_mul_teamReward P rStep s a]
      have hN_ne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hN_ne]
    rw [h1]
    calc ∑ s : S, ∑ a : JointAction A, (μbar (s, a) - μstar (s, a)) *
          (∑ s' : S, P s a s' * vstar s' - vstar s + teamReward P rStep s a)
        = (∑ s : S, ∑ a : JointAction A, μbar (s, a) *
              (∑ s' : S, P s a s' * vstar s' - vstar s + teamReward P rStep s a)) -
            optAvgReward hU rStep := by
          rw [← hcomp_slack, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = -(optAvgReward hU rStep + ∑ s : S, ∑ a : JointAction A, μbar (s, a) *
            (vstar s - ∑ s' : S, P s a s' * vstar s' - teamReward P rStep s a)) := by
          have hneg : ∑ s : S, ∑ a : JointAction A, μbar (s, a) *
                (vstar s - ∑ s' : S, P s a s' * vstar s' - teamReward P rStep s a) =
              - ∑ s : S, ∑ a : JointAction A, μbar (s, a) *
                (∑ s' : S, P s a s' * vstar s' - vstar s + teamReward P rStep s a) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          rw [hneg]; ring
      _ = -dualityGapFn P hU rStep W τ tMix α β t ω := rfl
  have hcross_decomp :
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μ i (s, a) - μstar (s, a)) *
            ((vtilde i s - vstar s) - ∑ s' : S, P s a s' * (vtilde i s' - vstar s')) +
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μtilde i (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * v i s' - v i s + localReward P rStep i s a) =
        -dualityGapFn P hU rStep W τ tMix α β t ω +
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (μ i (s, a) - μstar (s, a)) *
              ((vtilde i s - vbar s) - ∑ s' : S, P s a s' * (vtilde i s' - vbar s')) +
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (μtilde i (s, a) - μstar (s, a)) *
              (∑ s' : S, P s a s' * (v i s' - vbar s') - (v i s - vbar s)) +
          (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
            (μtilde i (s, a) - μbar (s, a)) *
              (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) := by
    have hs1 (i : ι) (s : S) (a : JointAction A) :
        (μ i (s, a) - μstar (s, a)) *
            ((vtilde i s - vstar s) - ∑ s' : S, P s a s' * (vtilde i s' - vstar s')) =
          (μ i (s, a) - μstar (s, a)) *
              ((vtilde i s - vbar s) - ∑ s' : S, P s a s' * (vtilde i s' - vbar s')) +
            (μ i (s, a) - μstar (s, a)) *
              ((vbar s - vstar s) - ∑ s' : S, P s a s' * (vbar s' - vstar s')) := by
      have hps : ∑ s' : S, P s a s' * (vtilde i s' - vstar s') =
          ∑ s' : S, P s a s' * (vtilde i s' - vbar s') +
            ∑ s' : S, P s a s' * (vbar s' - vstar s') := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hps]; ring
    have hs2 (i : ι) (s : S) (a : JointAction A) :
        (μtilde i (s, a) - μstar (s, a)) *
            (∑ s' : S, P s a s' * v i s' - v i s + localReward P rStep i s a) =
          (μtilde i (s, a) - μstar (s, a)) *
              (∑ s' : S, P s a s' * (v i s' - vbar s') - (v i s - vbar s)) +
            (μtilde i (s, a) - μstar (s, a)) *
              (∑ s' : S, P s a s' * (vbar s' - vstar s') - (vbar s - vstar s)) +
            (μtilde i (s, a) - μbar (s, a)) *
              (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) +
            (μbar (s, a) - μstar (s, a)) *
              (∑ s' : S, P s a s' * vstar s' - vstar s + localReward P rStep i s a) := by
      have hps : ∑ s' : S, P s a s' * v i s' =
          ∑ s' : S, P s a s' * (v i s' - vbar s') +
            ∑ s' : S, P s a s' * (vbar s' - vstar s') +
            ∑ s' : S, P s a s' * vstar s' := by
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s' _ ↦ by ring
      rw [hps]; ring
    simp_rw [hs1, hs2, Finset.sum_add_distrib]
    rw [mul_add (Fintype.card ι : ℝ)⁻¹, mul_add (Fintype.card ι : ℝ)⁻¹,
      mul_add (Fintype.card ι : ℝ)⁻¹, mul_add (Fintype.card ι : ℝ)⁻¹, ← hgap_id]
    have h0 : (Fintype.card ι : ℝ)⁻¹ * (∑ i : ι, ∑ s : S, ∑ a : JointAction A,
          (μ i (s, a) - μstar (s, a)) *
            ((vbar s - vstar s) - ∑ s' : S, P s a s' * (vbar s' - vstar s')) +
        ∑ i : ι, ∑ s : S, ∑ a : JointAction A, (μtilde i (s, a) - μstar (s, a)) *
          (∑ s' : S, P s a s' * (vbar s' - vstar s') - (vbar s - vstar s))) = 0 := by
      rw [hcancel_bar, mul_zero]
    linarith
  have hcomb :
      law[lyapunovFn P hU rStep W τ tMix α β (t + 1) | Filtration.piLE t] ω ≤
        lyapunovFn P hU rStep W τ tMix α β t ω +
          β * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
              (μ i (s, a) - μstar (s, a)) *
                ((vtilde i s - vstar s) - ∑ s' : S, P s a s' * (vtilde i s' - vstar s')) +
            (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ∑ s : S, ∑ a : JointAction A,
              (μtilde i (s, a) - μstar (s, a)) *
                (∑ s' : S, P s a s' * v i s' - v i s + localReward P rStep i s a)) +
          (2 * (shiftParam tMix) ^ 2 * (Fintype.card S : ℝ) * (Fintype.card (JointAction A) : ℝ) +
            (1 / η) * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2) * β ^ 2 := by
    rw [hly, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hsum := add_le_add hkl_tot hval_tot
    have hly_t : lyapunovFn P hU rStep W τ tMix α β t ω =
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, InformationTheory.discreteKLDiv μstar (μ i) +
          (2 * (Fintype.card S : ℝ) * (tMix : ℝ) ^ 2)⁻¹ * (Fintype.card ι : ℝ)⁻¹ *
            ∑ i : ι, ∑ s : S, (v i s - vstar s) ^ 2 := rfl
    linarith
  calc law[lyapunovFn P hU rStep W τ tMix α β (t + 1) | Filtration.piLE t] ω
      ≤ _ := hcomb
    _ = _ := by rw [hcross_decomp]; ring

end LyapunovAndMartingale

end Papers.arxiv_2110_12929
