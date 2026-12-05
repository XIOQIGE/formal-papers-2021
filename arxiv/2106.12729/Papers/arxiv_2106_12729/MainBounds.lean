module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "Finite-Sample Analysis of Off-Policy TD-Learning via
   Generalized Bellman Operators", arXiv:2106.12729 (v1), https://arxiv.org/abs/2106.12729.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12729.BellmanContraction
public import Papers.arxiv_2106_12729.MarkovianSA
public import Papers.arxiv_2106_12729.WindowChain

/-!
# Main Finite-Sample Bounds and Sample Complexity of Off-Policy TD-Learning

Finite-sample convergence guarantees for Algorithm 1 (`offPolicyTDAlg`) from `arXiv:2106.12729v1`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
* `Papers.arxiv_2106_12729.offPolicyTDAlg_weightedLp_sq_bound`: Theorem 3
  (`\label{thm:more_general}`, `appendix.tex:154-161, 265-270`), weighted-$\ell_p$ ($p \ge 2$) MSE.
* `Papers.arxiv_2106_12729.offPolicyTDAlg_unweightedLp_sq_bound`: Corollary (`\label{co:l_p}`,
  `appendix.tex:166-171`), unweighted $\ell_p$ MSE.
* `offPolicyTDAlg_linfty_sq_bound`, `offPolicyTDAlg_linfty_sq_bound_exists_stepsize`: Theorem 2
  (`\label{thm:main}`, `main.tex:182-189`) with $c_1 = 1/32832$, $c_2 = 2$, $c_3 = 912 e$ for all
  nonempty finite $(S, A)$, plus stepsize existence.
* `behaviorMixingRate`, `behaviorMixingRate_def`, `behaviorMixingRate_pos`,
  `stateMixingTime_le_behaviorMixingRate`: logarithmic mixing-rate constant $L > 0$.
* `offPolicyTDAlg_sample_complexity_of_mixingRate`, `offPolicyTDAlg_sample_complexity`:
  Corollary 1 (`\label{co:sc}`, `main.tex:191-196`), $T_1 T_2 T_3 \tilde{\mathcal{O}}(n)$ sample
  complexity.

Errata (`README.md#formalization-notes`): none in this module; the $\ell_p$ bounds carry the
`2 ≤ p` hypothesis from the $(p-1)$-smoothness Lyapunov argument, while Theorem 2 and Corollary 1
tune $p$ internally with no nontriviality assumption on `S × A`.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Weighted and unweighted norm comparison and integrability helpers -/

section Helpers

private lemma weightedLpNorm_le_pi_norm {d : Type*} [Fintype d] {μ : d → ℝ}
    (hμ : IsProbDist μ) {p : ℝ} (hp : 1 ≤ p) (x : d → ℝ) :
    weightedLpNorm μ x (ENNReal.ofReal p) ≤ ‖x‖ :=
  (weightedLpNorm_mono_exponent hμ x (ENNReal.one_le_ofReal.mpr hp) le_top).trans
    ((weightedLpNorm_top_le_iff (norm_nonneg x)).mpr fun i _ ↦
      (Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x i))

private lemma mul_weightedLpNorm_one_le_weightedLpNorm {d : Type*} [Fintype d] {μ : d → ℝ}
    {μmin : ℝ} (hμmin_pos : 0 < μmin) (hμmin_le : ∀ i, μmin ≤ μ i) {p : ℝ} (hp : 1 ≤ p)
    (x : d → ℝ) : μmin ^ (1 / p) * weightedLpNorm (fun _ ↦ (1 : ℝ)) x (ENNReal.ofReal p) ≤
      weightedLpNorm μ x (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := by linarith
  have hp0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  rw [weightedLpNorm_of_ne_zero_ne_top _ _ hp0 ENNReal.ofReal_ne_top,
    weightedLpNorm_of_ne_zero_ne_top _ _ hp0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  have hS1_nn : 0 ≤ ∑ i : d, (1 : ℝ) * |x i| ^ p := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsum_le : μmin * ∑ i : d, (1 : ℝ) * |x i| ^ p ≤ ∑ i : d, μ i * |x i| ^ p := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hμmin_le i) (by positivity)
  rw [← Real.mul_rpow hμmin_pos.le hS1_nn]
  exact Real.rpow_le_rpow (mul_nonneg hμmin_pos.le hS1_nn) hsum_le (by positivity)

private lemma pi_norm_le_weightedLpNorm_one {d : Type*} [Fintype d] {p : ℝ} (hp : 1 ≤ p)
    (x : d → ℝ) : ‖x‖ ≤ weightedLpNorm (fun _ ↦ (1 : ℝ)) x (ENNReal.ofReal p) := by
  have hp_pos : 0 < p := by linarith
  rw [pi_norm_le_iff_of_nonneg (weightedLpNorm_nonneg (fun _ ↦ zero_le_one) x _)]
  intro i; rw [Real.norm_eq_abs, weightedLpNorm_of_ne_zero_ne_top _ _
    (ENNReal.ofReal_ne_zero_iff.mpr hp_pos) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp_pos.le]
  simp only [one_mul]
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (x i)) p)
    (Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) p) (Finset.mem_univ i))
    (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hr

private lemma mu_inf_le_inv_card {d : Type*} [Fintype d] [Nonempty d] {μ : d → ℝ}
    (hμ : IsProbDist μ) : Finset.univ.inf' Finset.univ_nonempty μ ≤ (Fintype.card d : ℝ)⁻¹ := by
  let m := Finset.univ.inf' Finset.univ_nonempty μ
  have hsum : (Fintype.card d : ℝ) * m ≤ 1 := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.inf'_le μ (Finset.mem_univ i)).trans_eq hμ.sum_eq_one
  rw [← one_div]; exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (by linarith)

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 :=
  (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp
    (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  rw [show Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  nlinarith [exp_half_le_two, Real.exp_pos (1 / 2 : ℝ)]

private lemma one_le_fSum {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) : 1 ≤ fSum n x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [fSum_def, Finset.sum_range_succ', pow_zero]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ ↦ pow_nonneg hx (i + 1))

private lemma offPolicyTDAlg_const_eq_saIter_window {S A Ω : Type*}
    (R c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) (Q₀ : S × A → ℝ) (SA : ℕ → Ω → S × A)
    (k : ℕ) (ξ : Ω) :
    offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k =
      saIter (saUpdateOp R c ρ γ n) α Q₀ (fun j ↦ windowProcess SA n j ξ) k := by
  rw [offPolicyTDAlg_const_eq_saIter, show (fun j (i : Fin (n + 1)) ↦ SA (j + i.1) ξ) =
    fun j ↦ windowProcess SA n j ξ from
    funext fun j ↦ funext fun i ↦ (windowProcess_apply SA n j ξ i).symm]

private lemma integral_norm_le_sqrt_integral_norm_sq {Ω d : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype d] {Prob : Measure Ω} [IsProbabilityMeasure Prob] {f : Ω → d → ℝ}
    (hf1 : Integrable (fun ξ ↦ ‖f ξ‖) Prob) (hf2 : Integrable (fun ξ ↦ ‖f ξ‖ ^ 2) Prob) :
    ∫ ξ, ‖f ξ‖ ∂Prob ≤ Real.sqrt (∫ ξ, ‖f ξ‖ ^ 2 ∂Prob) := by
  set t : ℝ := ∫ ξ, ‖f ξ‖ ∂Prob
  have hnn : 0 ≤ ∫ ξ, (‖f ξ‖ - t) ^ 2 ∂Prob := integral_nonneg fun _ ↦ sq_nonneg _
  have hadd : ∫ ξ, (‖f ξ‖ ^ 2 - 2 * t * ‖f ξ‖) + t ^ 2 ∂Prob =
      (∫ ξ, ‖f ξ‖ ^ 2 - 2 * t * ‖f ξ‖ ∂Prob) + ∫ _ : Ω, t ^ 2 ∂Prob :=
    integral_add (hf2.sub (hf1.const_mul (2 * t))) (integrable_const _)
  rw [integral_congr_ae (Filter.Eventually.of_forall fun _ ↦
      show (‖f _‖ - t) ^ 2 = (‖f _‖ ^ 2 - 2 * t * ‖f _‖) + t ^ 2 by ring), hadd,
    integral_sub hf2 (hf1.const_mul (2 * t)), integral_const_mul, integral_const,
    probReal_univ, smul_eq_mul, one_mul] at hnn
  have hsq : t ^ 2 ≤ ∫ ξ, ‖f ξ‖ ^ 2 ∂Prob := by linarith
  exact (Real.sqrt_sq (integral_nonneg fun _ ↦ norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma integrable_norm_offPolicyTDAlg_sub {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) {SA : ℕ → Ω → S × A}
    (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) (Q₀ xStar : S × A → ℝ) (k : ℕ) :
    Integrable (fun ξ ↦ ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k -
        xStar‖) Prob ∧ Integrable (fun ξ ↦
        ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k - xStar‖ ^ 2) Prob := by
  have hMC := isMarkovChain_windowProcess hP hπb hSA n
  simp_rw [offPolicyTDAlg_const_eq_saIter_window R c ρ γ n α Q₀ SA k]
  have hsm : StronglyMeasurable (fun ξ ↦ ‖saIter (saUpdateOp R c ρ γ n) α Q₀
      (fun j ↦ windowProcess SA n j ξ) k - xStar‖) :=
    (((stronglyMeasurable_saIter hMC.adapted (saUpdateOp R c ρ γ n) α Q₀ k).mono
      ((windowFiltration ℱ n).le k)).sub stronglyMeasurable_const).norm
  have h2 : Integrable (fun ξ ↦ ‖saIter (saUpdateOp R c ρ γ n) α Q₀
      (fun j ↦ windowProcess SA n j ξ) k - xStar‖ ^ 2) Prob :=
    Integrable.mono' (integrable_sq_weightedLpNorm_saIter_sub (Prob := Prob) hMC.adapted
      (saUpdateOp R c ρ γ n) α Q₀ xStar (fun _ : S × A ↦ (1 : ℝ)) 2 k)
      (hsm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (pi_norm_le_weightedLpNorm_one (by norm_num) _) 2)
  refine ⟨Integrable.mono' (h2.add (integrable_const 1)) hsm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ ↦ ?_), h2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Pi.add_apply]
  nlinarith [sq_nonneg (‖saIter (saUpdateOp R c ρ γ n) α Q₀
    (fun j ↦ windowProcess SA n j ξ) k - xStar‖ - 1)]

end Helpers

/-! ### 2. Theorem 3 (`thm:more_general`) and Corollary (`co:l_p`) -/

section TheoremThreeAndLp

private lemma td_sa_real_helpers {ω F Rρ θ μmin p Qnorm α τ_r : ℝ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ 1) (hF1 : 1 ≤ F) (hR1 : 1 ≤ Rρ)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hμmin_pos : 0 < μmin) (hμmin_le1 : μmin ≤ 1)
    (hp : 2 ≤ p) (hQ : 0 ≤ Qnorm) (hα_pos : 0 < α) (hτ1 : 1 ≤ τ_r)
    (hα_step : α * τ_r ≤ θ * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2 * Rρ ^ 2)) :
    let a₁ := (2 / μmin ^ (1 / p)) * F * Rρ
    (1 - θ * ω) ∈ Set.Ico (0 : ℝ) 1 ∧ 0 ≤ a₁ ∧ F / (a₁ + 1) ≤ 1 ∧ 0 ≤ 1 - θ * ω * α ∧
      ((a₁ + 1) * Qnorm + F) ^ 2 ≤ (F ^ 2 * Rρ ^ 2 / μmin ^ (2 / p)) * (3 * Qnorm + 1) ^ 2 ∧
      (θ * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2 * Rρ ^ 2) ≤
        (1 - (1 - θ * ω)) / (228 * p * (a₁ + 1) ^ 2)) := by
  intro a₁; have hp_pos : 0 < p := by linarith
  have hinv_one : 1 ≤ 1 / μmin ^ (1 / p) := (one_le_div (Real.rpow_pos_of_pos hμmin_pos _)).mpr
    ((Real.rpow_le_rpow hμmin_pos.le hμmin_le1 (by positivity)).trans_eq (Real.one_rpow _))
  have ha₁_plus : a₁ + 1 ≤ (3 / μmin ^ (1 / p)) * F * Rρ := (add_le_add_right
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hinv_one hF1) hR1) a₁).trans_eq
    (by dsimp only [a₁]; ring)
  have hFR : F ≤ (1 / μmin ^ (1 / p)) * F * Rρ := ((one_mul F).symm.trans_le
    (mul_le_mul_of_nonneg_right hinv_one (by linarith))).trans
    (le_mul_of_one_le_right (by positivity) hR1)
  have hF_le_a₁ : F ≤ a₁ := by
    linarith [show a₁ = 2 * ((1 / μmin ^ (1 / p)) * F * Rρ) by dsimp only [a₁]; ring, hF1]
  have hμp_sq : (μmin ^ (1 / p)) ^ 2 = μmin ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμmin_pos.le]; congr 1; push_cast; ring
  have hres_sq : ((a₁ + 1) * Qnorm + F) ^ 2 ≤
      (F ^ 2 * Rρ ^ 2 / μmin ^ (2 / p)) * (3 * Qnorm + 1) ^ 2 := by
    have hlin : (a₁ + 1) * Qnorm + F ≤ ((1 / μmin ^ (1 / p)) * F * Rρ) * (3 * Qnorm + 1) := by
      have := mul_le_mul_of_nonneg_right ha₁_plus hQ
      linarith [show 3 / μmin ^ (1 / p) * F * Rρ * Qnorm + 1 / μmin ^ (1 / p) * F * Rρ =
        1 / μmin ^ (1 / p) * F * Rρ * (3 * Qnorm + 1) by ring]
    exact (pow_le_pow_left₀ (by positivity) hlin 2).trans_eq
      (by rw [mul_pow, mul_pow, mul_pow, div_pow, one_pow, hμp_sq]; ring)
  have hstep_le : θ * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2 * Rρ ^ 2) ≤
      (1 - (1 - θ * ω)) / (228 * p * (a₁ + 1) ^ 2) := by
    rw [show 1 - (1 - θ * ω) = θ * ω by ring]
    have ha₁_sq : (a₁ + 1) ^ 2 ≤ 9 * F ^ 2 * Rρ ^ 2 / μmin ^ (2 / p) :=
      (pow_le_pow_left₀ (by positivity) ha₁_plus 2).trans_eq
        (by rw [mul_pow, mul_pow, div_pow, hμp_sq]; ring)
    have hden_le : 228 * p * (a₁ + 1) ^ 2 ≤ 2052 * p * F ^ 2 * Rρ ^ 2 / μmin ^ (2 / p) :=
      (mul_le_mul_of_nonneg_left ha₁_sq (by positivity)).trans_eq (by ring)
    exact (le_of_eq (by rw [div_div_eq_mul_div]; ring)).trans (div_le_div_of_nonneg_left
      (mul_nonneg hθ.1.le hω_pos.le) (by positivity) hden_le)
  have hq0 : 0 ≤ 1 - θ * ω * α := by
    have hμ1 : μmin ^ (2 / p) ≤ 1 :=
      (Real.rpow_le_rpow hμmin_pos.le hμmin_le1 (by positivity)).trans_eq (Real.one_rpow _)
    have hFR1 : 1 ≤ F ^ 2 * Rρ ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hF1 hR1]
    have hden : 1 ≤ 2052 * p * F ^ 2 * Rρ ^ 2 := by nlinarith
    have hα1 : α ≤ 1 := (le_mul_of_one_le_right hα_pos.le hτ1).trans (hα_step.trans
      ((div_le_one (by positivity)).mpr ((mul_le_mul (mul_le_mul hθ.2.le hμ1
        (Real.rpow_nonneg hμmin_pos.le _) zero_le_one) hω_le hω_pos.le (by positivity)).trans
        (by nlinarith))))
    have hθω1 : θ * ω ≤ 1 := by nlinarith [hθ.1, hθ.2, hω_pos, hω_le]
    nlinarith [hθω1, hα_pos, hα1]
  exact ⟨⟨by nlinarith [hθ.2], by nlinarith [hθ.1]⟩, by positivity,
    (div_le_one (by positivity)).mpr (by linarith), hq0, hres_sq, hstep_le⟩

private lemma mul5_div_le {a C K V d θ α τ : ℝ} (hC : a / θ ≤ C) (hθ : 0 < θ) (hK : 0 ≤ K)
    (hV : 0 ≤ V) (hd : 0 < d) (hα : 0 ≤ α) (hτ : 0 ≤ τ) :
    a * K * (V / (d * θ)) * α * τ ≤ C * K * (V / d) * α * τ := by
  have h := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ K * (V / d) * α * τ)
  refine (h.trans_eq' ?_).trans_eq (by ring); field_simp [hθ.ne', hd.ne']

private lemma td_sa_sharp_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb) {SA : ℕ → Ω → S × A}
    (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧ (let μmin := Finset.univ.inf' Finset.univ_nonempty μ
      omegaModulus P πb c ρ γ n * (1 - θ) /
        ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μmin ∧
      ∀ (p α : ℝ), 2 ≤ p → 0 < α → α * (tauMix P πb α n : ℝ) ≤
        θ * μmin ^ (2 / p) * omegaModulus P πb c ρ γ n /
          (2052 * p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2) →
        ∀ (Q₀ : S × A → ℝ) {k : ℕ}, tauMix P πb α n ≤ k →
          ∫ ξ, (weightedLpNorm μ (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k -
            bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
            (weightedLpNorm μ (Q₀ - bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p) +
              weightedLpNorm μ Q₀ (ENNReal.ofReal p) + 1) ^ 2 *
                (1 - θ * omegaModulus P πb c ρ γ n * α) ^ (k - tauMix P πb α n) +
              18 * (3 * weightedLpNorm μ (bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p) +
                1) ^ 2 * (p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2 /
                (μmin ^ (2 / p) * θ * omegaModulus P πb c ρ γ n)) * α *
                (tauMix P πb α n : ℝ)) := by
  obtain ⟨μ, hμ_prob, hμ_lb, hcontr⟩ :=
    asyncGenBellmanOp_uniform_contraction hP R hπb hErg hcr hcρ hγ₀ hD hn hθ
  let μmin := Finset.univ.inf' Finset.univ_nonempty μ
  let QStar := bellmanTargetFixedPoint P R πb ρ γ
  have hμmin_lb : omegaModulus P πb c ρ γ n * (1 - θ) /
      ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μmin :=
    Finset.le_inf' Finset.univ_nonempty μ fun sa _ ↦ hμ_lb sa
  have hμmin_pos : 0 < μmin := lt_of_lt_of_le
    (omegaModulus_contractionWeight_lower_pos hP hπb hErg hcr hcρ hγ₀ hD hn hθ) hμmin_lb
  have hμmin_le : ∀ sa : S × A, μmin ≤ μ sa := fun sa ↦ Finset.inf'_le μ (Finset.mem_univ sa)
  have hFix : expectedSAOp (windowStationary P πb n) (saUpdateOp R c ρ γ n) QStar = QStar := by
    rw [expectedSAOp_def, sum_windowStationary_smul_saUpdateOp hP R hπb hErg c ρ γ n QStar]
    exact asyncGenBellmanOp_bellmanTargetFixedPoint hP R hπb c hcr.rho_nonneg hγ₀ hD n
  refine ⟨μ, hμ_prob, hμmin_lb, fun p α hp hα_pos hα_step Q₀ k hk ↦ ?_⟩
  let ω := omegaModulus P πb c ρ γ n; let F := fSum n (γ * ratioMax c)
  let Rρ := γ * ratioMax ρ + 1; let a₁ := (2 / μmin ^ (1 / p)) * F * Rρ
  have hω_pos := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le := omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  have hF1 := one_le_fSum hn (mul_nonneg hγ₀ (ratioMax_nonneg hcr.c_nonneg))
  have hR1 : 1 ≤ Rρ := le_add_of_nonneg_left (mul_nonneg hγ₀ (ratioMax_nonneg hcr.rho_nonneg))
  obtain ⟨hγc, ha₁_nn, hF_div, hq0, hres_sq, hstep_le⟩ := td_sa_real_helpers hω_pos hω_le hF1 hR1
    hθ hμmin_pos ((hμmin_le (Classical.arbitrary _)).trans (hμ_prob.le_one _)) hp
    (weightedLpNorm_nonneg hμ_prob.nonneg QStar (ENNReal.ofReal p)) hα_pos
    (by exact_mod_cast one_le_tauMix P πb α n) hα_step
  have hContr : ∀ Q₁ Q₂, weightedLpNorm μ (expectedSAOp (windowStationary P πb n)
        (saUpdateOp R c ρ γ n) Q₁ - expectedSAOp (windowStationary P πb n)
        (saUpdateOp R c ρ γ n) Q₂) (ENNReal.ofReal p) ≤ (1 - θ * ω) * weightedLpNorm μ
        (Q₁ - Q₂) (ENNReal.ofReal p) := fun Q₁ Q₂ ↦ by
    simp_rw [expectedSAOp_def, sum_windowStationary_smul_saUpdateOp hP R hπb hErg c ρ γ n]
    exact hcontr p (by linarith) Q₁ Q₂
  have hsharp := saIter_weightedLp_sq_bound_with_lag_sharp (isStochasticMatrix_windowChainMatrix
    hP hπb n) (isMarkovChain_windowProcess hP hπb hSA n) (isProbDist_windowStationary hP hπb hErg n)
    (fun sa ↦ lt_of_lt_of_le hμmin_pos (hμmin_le sa)) hp (one_le_tauMix P πb α n) hγc ha₁_nn
    (by linarith : 0 ≤ F) (saUpdateOp_weightedLp_lipschitz_ratioMax R hcr hγ₀ hn hμ_prob hμmin_pos
      hμmin_le (by linarith)) (saUpdateOp_zero_weightedLp_le_ratioMax hR ρ hγ₀ n hμ_prob
      (by linarith) hcr.c_nonneg) hFix hContr (windowChainMatrix_maxTvDist_tauMix_le hP hπb hErg
      hα_pos n) hα_pos (hα_step.trans hstep_le) Q₀ hk
  simp_rw [offPolicyTDAlg_const_eq_saIter_window R c ρ γ n α Q₀ SA k]
  let B₀ := weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
    weightedLpNorm μ Q₀ (ENNReal.ofReal p)
  have hfirst := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (add_nonneg
    (weightedLpNorm_nonneg hμ_prob.nonneg _ _) (weightedLpNorm_nonneg hμ_prob.nonneg _ _))
    (div_nonneg (by linarith) (by linarith))) (by linarith : B₀ + F / (a₁ + 1) ≤ B₀ + 1) 2)
    (pow_nonneg hq0 (k - tauMix P πb α n))
  rw [show 1 - (1 - (1 - θ * ω)) * α = 1 - θ * ω * α by ring,
    show 1 - (1 - θ * ω) = θ * ω by ring] at hsharp
  dsimp only [B₀] at hfirst
  exact hsharp.trans (add_le_add hfirst ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hres_sq (by linarith : 0 ≤ 18 * p))
      (mul_pos hθ.1 hω_pos).le) hα_pos.le) (Nat.cast_nonneg _)).trans_eq (by ring)))

private lemma contraction_rpow_le_one_sub_half {ω θ p : ℝ} (hω_pos : 0 < ω) (hω_le : ω ≤ 1)
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hp : 2 ≤ p) :
    (1 - ω) ^ (1 - 1 / p) * (1 - θ * ω) ^ (1 / p) ≤ 1 - (1 / 2 : ℝ) * ω := by
  have h1ω_nn : 0 ≤ 1 - ω := sub_nonneg.mpr hω_le
  have h1ω_le1 : 1 - ω ≤ 1 := by linarith
  have h1θω_nn : 0 ≤ 1 - θ * ω := by nlinarith [hω_pos, hω_le, hθ.1, hθ.2]
  have h1θω_le1 : 1 - θ * ω ≤ 1 := by nlinarith [hω_pos, hθ.1]
  have hp_pos : 0 < p := by linarith
  have h2_le : (1 - θ * ω) ^ (1 / p) ≤ 1 :=
    Real.rpow_le_one h1θω_nn h1θω_le1 (by positivity)
  have hsqrt : (1 - ω) ^ (1 / 2 : ℝ) ≤ 1 - (1 / 2 : ℝ) * ω := by
    have hsq : ((1 - ω) ^ (1 / 2 : ℝ)) ^ 2 = 1 - ω := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1ω_nn]; norm_num
    exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ω, hsq]) (by linarith)).2
  have h1_le : (1 - ω) ^ (1 - 1 / p) ≤ (1 - ω) ^ (1 / 2 : ℝ) := by
    have hexp : (1 / 2 : ℝ) ≤ 1 - 1 / p := by
      have : 1 / p ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one zero_lt_two hp
      linarith
    rcases eq_or_lt_of_le h1ω_nn with hzero | hpos
    · rw [← hzero, Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge hpos h1ω_le1 hexp
  exact (mul_le_mul h1_le h2_le (Real.rpow_nonneg h1θω_nn _)
    (Real.rpow_nonneg h1ω_nn _)).trans (by simpa only [mul_one] using hsqrt)

private lemma td_sa_small_theta_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb) {SA : ℕ → Ω → S × A}
    (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) (hθ_lt : θ < 1 / 2) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧ (let μmin := Finset.univ.inf' Finset.univ_nonempty μ
      omegaModulus P πb c ρ γ n * (1 - θ) /
        ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μmin ∧
      ∀ (p α : ℝ), 2 ≤ p → 0 < α → α * (tauMix P πb α n : ℝ) ≤
        θ * μmin ^ (2 / p) * omegaModulus P πb c ρ γ n /
          (2052 * p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2) →
        ∀ (Q₀ : S × A → ℝ) {k : ℕ}, tauMix P πb α n ≤ k →
          ∫ ξ, (weightedLpNorm μ (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k -
            bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
            (weightedLpNorm μ (Q₀ - bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p) +
              weightedLpNorm μ Q₀ (ENNReal.ofReal p) + 1) ^ 2 *
                (1 - θ * omegaModulus P πb c ρ γ n * α) ^ (k - tauMix P πb α n) +
              228 * (3 * weightedLpNorm μ (bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p) +
                1) ^ 2 * (p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2 /
                (μmin ^ (2 / p) * omegaModulus P πb c ρ γ n)) * α * (tauMix P πb α n : ℝ)) := by
  obtain ⟨μ, hμ_prob, hμ_lb, hcontr⟩ :=
    asyncGenBellmanOp_weightedLp_contraction hP R hπb hErg hcr hcρ hγ₀ hD hn hθ
  let μmin := Finset.univ.inf' Finset.univ_nonempty μ
  let QStar := bellmanTargetFixedPoint P R πb ρ γ
  have hμmin_lb : omegaModulus P πb c ρ γ n * (1 - θ) /
      ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μmin :=
    Finset.le_inf' Finset.univ_nonempty μ fun sa _ ↦ hμ_lb sa
  have hμmin_pos : 0 < μmin := lt_of_lt_of_le
    (omegaModulus_contractionWeight_lower_pos hP hπb hErg hcr hcρ hγ₀ hD hn hθ) hμmin_lb
  have hμmin_le : ∀ sa : S × A, μmin ≤ μ sa := fun sa ↦ Finset.inf'_le μ (Finset.mem_univ sa)
  have hFix : expectedSAOp (windowStationary P πb n) (saUpdateOp R c ρ γ n) QStar = QStar := by
    rw [expectedSAOp_def, sum_windowStationary_smul_saUpdateOp hP R hπb hErg c ρ γ n QStar]
    exact asyncGenBellmanOp_bellmanTargetFixedPoint hP R hπb c hcr.rho_nonneg hγ₀ hD n
  refine ⟨μ, hμ_prob, hμmin_lb, fun p α hp hα_pos hα_step Q₀ k hk ↦ ?_⟩
  let ω := omegaModulus P πb c ρ γ n; let F := fSum n (γ * ratioMax c)
  let Rρ := γ * ratioMax ρ + 1; let a₁ := (2 / μmin ^ (1 / p)) * F * Rρ
  have hω_pos := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le := omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  have hF1 := one_le_fSum hn (mul_nonneg hγ₀ (ratioMax_nonneg hcr.c_nonneg))
  have hR1 : 1 ≤ Rρ := le_add_of_nonneg_left (mul_nonneg hγ₀ (ratioMax_nonneg hcr.rho_nonneg))
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hα_half : α * (tauMix P πb α n : ℝ) ≤
      (1 / 2 : ℝ) * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2 * Rρ ^ 2) := by
    refine hα_step.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hω_pos.le)
      (by positivity))
    exact mul_le_mul_of_nonneg_right hθ_lt.le (Real.rpow_nonneg hμmin_pos.le _)
  obtain ⟨hγc, ha₁_nn, hF_div, hq0_half, hres_sq, hstep_le⟩ := td_sa_real_helpers hω_pos hω_le hF1
    hR1 hhalf hμmin_pos ((hμmin_le (Classical.arbitrary _)).trans (hμ_prob.le_one _)) hp
    (weightedLpNorm_nonneg hμ_prob.nonneg QStar (ENNReal.ofReal p)) hα_pos
    (by exact_mod_cast one_le_tauMix P πb α n) hα_half
  have hContr : ∀ Q₁ Q₂, weightedLpNorm μ (expectedSAOp (windowStationary P πb n)
        (saUpdateOp R c ρ γ n) Q₁ - expectedSAOp (windowStationary P πb n)
        (saUpdateOp R c ρ γ n) Q₂) (ENNReal.ofReal p) ≤ (1 - (1 / 2 : ℝ) * ω) * weightedLpNorm μ
        (Q₁ - Q₂) (ENNReal.ofReal p) := fun Q₁ Q₂ ↦ by
    simp_rw [expectedSAOp_def, sum_windowStationary_smul_saUpdateOp hP R hπb hErg c ρ γ n]
    exact (hcontr p (by linarith) Q₁ Q₂).trans (mul_le_mul_of_nonneg_right
      (contraction_rpow_le_one_sub_half hω_pos hω_le hθ hp)
      (weightedLpNorm_nonneg hμ_prob.nonneg _ _))
  have hsharp := saIter_weightedLp_sq_bound_with_lag_sharp (isStochasticMatrix_windowChainMatrix
    hP hπb n) (isMarkovChain_windowProcess hP hπb hSA n) (isProbDist_windowStationary hP hπb hErg n)
    (fun sa ↦ lt_of_lt_of_le hμmin_pos (hμmin_le sa)) hp (one_le_tauMix P πb α n) hγc ha₁_nn
    (by linarith : 0 ≤ F) (saUpdateOp_weightedLp_lipschitz_ratioMax R hcr hγ₀ hn hμ_prob hμmin_pos
      hμmin_le (by linarith)) (saUpdateOp_zero_weightedLp_le_ratioMax hR ρ hγ₀ n hμ_prob
      (by linarith) hcr.c_nonneg) hFix hContr (windowChainMatrix_maxTvDist_tauMix_le hP hπb hErg
      hα_pos n) hα_pos (hα_half.trans hstep_le) Q₀ hk
  simp_rw [offPolicyTDAlg_const_eq_saIter_window R c ρ γ n α Q₀ SA k]
  let B₀ := weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
    weightedLpNorm μ Q₀ (ENNReal.ofReal p)
  have hfirst_base : 1 - (1 / 2 : ℝ) * ω * α ≤ 1 - θ * ω * α := by
    nlinarith [mul_pos hω_pos hα_pos]
  have hfirst := mul_le_mul (pow_le_pow_left₀ (add_nonneg (add_nonneg
    (weightedLpNorm_nonneg hμ_prob.nonneg _ _) (weightedLpNorm_nonneg hμ_prob.nonneg _ _))
    (div_nonneg (by linarith) (by linarith))) (by linarith : B₀ + F / (a₁ + 1) ≤ B₀ + 1) 2)
    (pow_le_pow_left₀ hq0_half hfirst_base (k - tauMix P πb α n))
    (pow_nonneg hq0_half (k - tauMix P πb α n)) (sq_nonneg _)
  rw [show 1 - (1 - (1 - (1 / 2 : ℝ) * ω)) * α = 1 - (1 / 2 : ℝ) * ω * α by ring,
    show 1 - (1 - (1 / 2 : ℝ) * ω) = (1 / 2 : ℝ) * ω by ring] at hsharp
  have hμp := Real.rpow_pos_of_pos hμmin_pos (2 / p)
  have hvar : 18 * (3 * weightedLpNorm μ QStar (ENNReal.ofReal p) + 1) ^ 2 *
        (p * F ^ 2 * Rρ ^ 2 / (μmin ^ (2 / p) * ω * (1 / 2 : ℝ))) * α *
        (tauMix P πb α n : ℝ) ≤
      228 * (3 * weightedLpNorm μ QStar (ENNReal.ofReal p) + 1) ^ 2 *
        (p * F ^ 2 * Rρ ^ 2 / (μmin ^ (2 / p) * ω)) * α * (tauMix P πb α n : ℝ) :=
    mul5_div_le (by norm_num : (18 : ℝ) / (1 / 2 : ℝ) ≤ 228) (by norm_num) (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) (mul_pos hμp hω_pos)
      hα_pos.le (Nat.cast_nonneg (tauMix P πb α n))
  have hvar_res : 18 * p * ((a₁ + 1) * weightedLpNorm μ QStar (ENNReal.ofReal p) + F) ^ 2 /
      ((1 / 2 : ℝ) * ω) * α * (tauMix P πb α n : ℝ) ≤
      18 * (3 * weightedLpNorm μ QStar (ENNReal.ofReal p) + 1) ^ 2 *
        (p * F ^ 2 * Rρ ^ 2 / (μmin ^ (2 / p) * ω * (1 / 2 : ℝ))) * α *
        (tauMix P πb α n : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hres_sq
      (by linarith : 0 ≤ 18 * p)) (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hω_pos).le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hα_pos.le)
      (Nat.cast_nonneg _)).trans_eq ?_
    ring
  dsimp only [B₀] at hfirst
  exact hsharp.trans (add_le_add hfirst (hvar_res.trans hvar))

/-- **Theorem 3** (`\label{thm:more_general}`, `appendix.tex:154-161, 265-270`): weighted $\ell_p$
($p \ge 2$) finite-sample MSE bound for Algorithm 1 holding unconditionally for all
$\theta \in (0, 1)$ with variance denominator $\mu_{\min}^{2/p} \omega$. -/
theorem offPolicyTDAlg_weightedLp_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧ (let μmin := Finset.univ.inf' Finset.univ_nonempty μ
      omegaModulus P πb c ρ γ n * (1 - θ) /
        ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μmin ∧
      ∀ (p α : ℝ), 2 ≤ p → 0 < α → α * (tauMix P πb α n : ℝ) ≤
        θ * μmin ^ (2 / p) * omegaModulus P πb c ρ γ n /
          (2052 * p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2) →
        ∀ (Q₀ : S × A → ℝ) {k : ℕ}, tauMix P πb α n ≤ k →
          ∫ ξ, (weightedLpNorm μ (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k -
            bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
            (weightedLpNorm μ (Q₀ - bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p) +
              weightedLpNorm μ Q₀ (ENNReal.ofReal p) + 1) ^ 2 *
                (1 - θ * omegaModulus P πb c ρ γ n * α) ^ (k - tauMix P πb α n) +
              228 * (3 * weightedLpNorm μ (bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p) +
                1) ^ 2 * (p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2 /
                (μmin ^ (2 / p) * omegaModulus P πb c ρ γ n)) * α * (tauMix P πb α n : ℝ)) := by
  by_cases hθ_lb : 9 / 114 ≤ θ
  · obtain ⟨μ, hμ_prob, hμ_lb, hmain⟩ := td_sa_sharp_bound hP hR hπb hErg hSA hcr hcρ hγ₀ hD hn hθ
    refine ⟨μ, hμ_prob, hμ_lb, fun p α hp hα_pos hα_step Q₀ k hk ↦
      (hmain p α hp hα_pos hα_step Q₀ hk).trans (add_le_add le_rfl ?_)⟩
    have hμp := Real.rpow_pos_of_pos (lt_of_lt_of_le
      (omegaModulus_contractionWeight_lower_pos hP hπb hErg hcr hcρ hγ₀ hD hn hθ) hμ_lb) (2 / p)
    rw [mul_right_comm ((Finset.univ.inf' Finset.univ_nonempty μ) ^ (2 / p)) θ]
    exact mul5_div_le ((div_le_iff₀ hθ.1).mpr (by linarith) : 18 / θ ≤ 228) hθ.1 (sq_nonneg _)
      (mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)) (mul_pos hμp
      (omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn)) hα_pos.le (Nat.cast_nonneg _)
  · exact td_sa_small_theta_bound hP hR hπb hErg hSA hcr hcρ hγ₀ hD hn hθ (by linarith)

private lemma unweighted_sq_div_le {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) {μ : S × A → ℝ} {μmin : ℝ} (hμmin_pos : 0 < μmin)
    (hμmin_le : ∀ sa, μmin ≤ μ sa) {p : ℝ} (hp : 2 ≤ p) (Q₀ xStar : S × A → ℝ) (k : ℕ) :
    ∫ ξ, (weightedLpNorm (fun _ ↦ (1 : ℝ)) (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - xStar) (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
      (∫ ξ, (weightedLpNorm μ (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k - xStar)
        (ENNReal.ofReal p)) ^ 2 ∂Prob) / μmin ^ (2 / p) := by
  have hMC := isMarkovChain_windowProcess hP hπb hSA n
  simp_rw [offPolicyTDAlg_const_eq_saIter_window R c ρ γ n α Q₀ SA k]
  refine (integral_mono (integrable_sq_weightedLpNorm_saIter_sub (Prob := Prob) hMC.adapted
    (saUpdateOp R c ρ γ n) α Q₀ xStar (fun _ ↦ (1 : ℝ)) p k)
    ((integrable_sq_weightedLpNorm_saIter_sub (Prob := Prob) hMC.adapted (saUpdateOp R c ρ γ n) α
      Q₀ xStar μ p k).div_const _) fun ξ ↦ ?_).trans_eq (integral_div _ _)
  set y := saIter (saUpdateOp R c ρ γ n) α Q₀ (fun j ↦ windowProcess SA n j ξ) k - xStar
  have hsq := (pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hμmin_pos.le _)
    (weightedLpNorm_nonneg (fun _ ↦ zero_le_one) y _)) (mul_weightedLpNorm_one_le_weightedLpNorm
      hμmin_pos hμmin_le (by linarith : 1 ≤ p) y) 2).trans_eq' (by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hμmin_pos.le,
      show (1 / p) * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring])
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hμmin_pos (2 / p))).mpr (by rw [mul_comm]; exact hsq)

/-- **Corollary** (`\label{co:l_p}`, `appendix.tex:166-171`): unweighted $\ell_p$ ($p \ge 2$)
finite-sample MSE bound for Algorithm 1 holding unconditionally for all $\theta \in (0, 1)$. -/
theorem offPolicyTDAlg_unweightedLp_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ μ : S × A → ℝ, IsProbDist μ ∧ (let μmin := Finset.univ.inf' Finset.univ_nonempty μ
      omegaModulus P πb c ρ γ n * (1 - θ) /
        ((1 - θ * omegaModulus P πb c ρ γ n) * (Fintype.card (S × A) : ℝ)) ≤ μmin ∧
      ∀ (p α : ℝ), 2 ≤ p → 0 < α → α * (tauMix P πb α n : ℝ) ≤
        θ * μmin ^ (2 / p) * omegaModulus P πb c ρ γ n /
          (2052 * p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2) →
        ∀ (Q₀ : S × A → ℝ) {k : ℕ}, tauMix P πb α n ≤ k →
          ∫ ξ, (weightedLpNorm (fun _ ↦ (1 : ℝ)) (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀
              (fun j ↦ SA j ξ) k - bellmanTargetFixedPoint P R πb ρ γ) (ENNReal.ofReal p)) ^ 2
              ∂Prob ≤ ((weightedLpNorm μ (Q₀ - bellmanTargetFixedPoint P R πb ρ γ)
              (ENNReal.ofReal p) + weightedLpNorm μ Q₀ (ENNReal.ofReal p) + 1) ^ 2 /
              μmin ^ (2 / p)) * (1 - θ * omegaModulus P πb c ρ γ n * α) ^ (k - tauMix P πb α n) +
            (228 * (3 * weightedLpNorm μ (bellmanTargetFixedPoint P R πb ρ γ)
                (ENNReal.ofReal p) + 1) ^ 2 / μmin ^ (2 / p)) *
              (p * (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2 /
                (μmin ^ (2 / p) * omegaModulus P πb c ρ γ n)) * α *
              (tauMix P πb α n : ℝ)) := by
  obtain ⟨μ, hμ_prob, hμ_lb, hmain⟩ :=
    offPolicyTDAlg_weightedLp_sq_bound hP hR hπb hErg hSA hcr hcρ hγ₀ hD hn hθ
  have hμmin_pos := lt_of_lt_of_le
    (omegaModulus_contractionWeight_lower_pos hP hπb hErg hcr hcρ hγ₀ hD hn hθ) hμ_lb
  refine ⟨μ, hμ_prob, hμ_lb, fun p α hp hα_pos hα_step Q₀ k hk ↦ (unweighted_sq_div_le hP R hπb hSA
    c ρ γ n α hμmin_pos (fun sa ↦ Finset.inf'_le μ (Finset.mem_univ sa)) hp Q₀ _ k).trans
    ((div_le_div_of_nonneg_right (hmain p α hp hα_pos hα_step Q₀ hk)
      (Real.rpow_pos_of_pos hμmin_pos (2 / p)).le).trans_eq (by ring))⟩

end TheoremThreeAndLp

/-! ### 3. Theorem 2 (`thm:main`) and Stepsize Existence -/

section TheoremTwo

private lemma stepsize_of_L_tauMix_le {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A]
    {P : S → A → S → ℝ} {πb : Matrix S A ℝ} {L : ℝ} (hL_pos : 0 < L)
    (hmix : ∀ δ > 0, (stateMixingTime P πb δ : ℝ) ≤ L * (max 0 (Real.log (1 / δ)) + 1))
    {n : ℕ} (hn : 1 ≤ n) {B : ℝ} (hB : 0 < B) :
    let B₀ := min (1 / 2) B / ((L + 2) * (n : ℝ))
    let α := B₀ / (2 * Real.log (1 / B₀) + 2)
    0 < α ∧ α ≤ 1 ∧ α * (tauMix P πb α n : ℝ) ≤ B ∧
      (tauMix P πb α n : ℝ) ≤ (L + 2) * (n : ℝ) * (2 * Real.log (1 / B₀) + 2) := by
  intro B₀ α
  set B' := min (1 / 2) B; let M := (L + 2) * (n : ℝ)
  have hB'_pos : 0 < B' := lt_min (by norm_num) hB; have hB'_le : B' ≤ 1 / 2 := min_le_left _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hM_gt2 : 2 < M := by dsimp only [M]; nlinarith
  have hB₀_pos : 0 < B₀ := div_pos hB'_pos (by linarith)
  have hB₀_lt1 : B₀ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hy_pos : 0 < Real.log (1 / B₀) := Real.log_pos ((one_lt_div hB₀_pos).mpr hB₀_lt1)
  have hα_pos : 0 < α := div_pos hB₀_pos (by linarith)
  have hα_le1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hlog_inv_α : Real.log (1 / α) + 1 ≤ 2 * Real.log (1 / B₀) + 2 := by
    have hinv : 1 / α = (1 / B₀) * (2 * Real.log (1 / B₀) + 2) := by
      dsimp only [α]; field_simp [hB₀_pos.ne', show 2 * Real.log (1 / B₀) + 2 ≠ 0 by linarith]
    have hlog_b : Real.log (2 * Real.log (1 / B₀) + 2) ≤ Real.log (1 / B₀) + 1 :=
      (Real.log_le_log (by linarith) ((by ring : 2 * Real.log (1 / B₀) + 2 =
        2 * (Real.log (1 / B₀) + 1)).symm ▸ ((mul_le_mul two_lt_exp_one.le
        (Real.add_one_le_exp _) (by linarith) (by positivity)).trans_eq
        (by rw [Real.exp_add]; ring)))).trans_eq (Real.log_exp _)
    rw [hinv, Real.log_mul (one_div_ne_zero hB₀_pos.ne') (by linarith)]; linarith
  have hτ_le : (tauMix P πb α n : ℝ) ≤ M * (Real.log (1 / α) + 1) := by
    rw [tauMix_def]; push_cast
    have hlogα_nn := Real.log_nonneg ((one_le_div hα_pos).mpr hα_le1)
    have hm := hmix α hα_pos; rw [max_eq_right hlogα_nn] at hm
    have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hL_pos.le hn1)
      (by linarith : 0 ≤ Real.log (1 / α) + 1)
    nlinarith [show M * (Real.log (1 / α) + 1) = L * (n : ℝ) * (Real.log (1 / α) + 1) +
      2 * (n : ℝ) * (Real.log (1 / α) + 1) by dsimp only [M]; ring]
  have hτ_bound := hτ_le.trans (mul_le_mul_of_nonneg_left hlog_inv_α (by linarith))
  have hmul : α * (M * (2 * Real.log (1 / B₀) + 2)) = B' := by
    dsimp only [α]; field_simp [show 2 * Real.log (1 / B₀) + 2 ≠ 0 by linarith]
    dsimp only [B₀, M]; exact div_mul_cancel₀ _ (by linarith [hM_gt2])
  exact ⟨hα_pos, hα_le1, (mul_le_mul_of_nonneg_left hτ_bound hα_pos.le).trans
    (hmul.trans_le (min_le_right _ _)), hτ_bound⟩

private lemma linfty_sq_bound_of_tuning {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) (R : S → A → ℝ) {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    (c ρ : S → A → ℝ) (γ : ℝ) (n : ℕ) (α : ℝ) (hα_pos : 0 < α) {μ : S × A → ℝ}
    (hμ_prob : IsProbDist μ) {μmin : ℝ} (hμmin_pos : 0 < μmin) {ω F Rρ p : ℝ} (hω_pos : 0 < ω)
    (hp : 2 ≤ p) (hlog_nn : 0 ≤ Real.log (2 * (Fintype.card (S × A) : ℝ) / ω))
    (hq0 : 0 ≤ 1 - ω * α / 2) (Q₀ QStar : S × A → ℝ) (k : ℕ)
    (hlp : ∫ ξ, (weightedLpNorm (fun _ ↦ (1 : ℝ)) (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - QStar) (ENNReal.ofReal p)) ^ 2 ∂Prob ≤
      ((weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
        weightedLpNorm μ Q₀ (ENNReal.ofReal p) + 1) ^ 2 / μmin ^ (2 / p)) *
          (1 - (1 / 2 : ℝ) * ω * α) ^ (k - tauMix P πb α n) +
        (228 * (3 * weightedLpNorm μ QStar (ENNReal.ofReal p) + 1) ^ 2 / μmin ^ (2 / p)) *
          (p * F ^ 2 * Rρ ^ 2 / (μmin ^ (2 / p) * ω)) * α * (tauMix P πb α n : ℝ))
    (h_inv_2p : 1 / μmin ^ (2 / p) ≤ 2) (h_var_p : 228 * p / μmin ^ (4 / p) ≤
      912 * Real.exp 1 * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω)) :
    ∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k - QStar‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - QStar‖ + ‖Q₀‖ + 1) ^ 2 * (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖QStar‖ + 1) ^ 2 *
          (F ^ 2 * Rρ ^ 2 * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
          α * (tauMix P πb α n : ℝ) := by
  have hp1 : 1 ≤ p := by linarith
  have hMC := isMarkovChain_windowProcess hP hπb hSA n
  have hL2_le : ∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k - QStar‖ ^ 2
      ∂Prob ≤ ∫ ξ, (weightedLpNorm (fun _ ↦ (1 : ℝ)) (offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀
      (fun j ↦ SA j ξ) k - QStar) (ENNReal.ofReal p)) ^ 2 ∂Prob := by
    have hint2 := (integrable_norm_offPolicyTDAlg_sub hP R hπb hSA c ρ γ n α Q₀ QStar k).2
    simp_rw [offPolicyTDAlg_const_eq_saIter_window R c ρ γ n α Q₀ SA k] at hint2 ⊢
    exact integral_mono hint2 (integrable_sq_weightedLpNorm_saIter_sub (Prob := Prob) hMC.adapted
      (saUpdateOp R c ρ γ n) α Q₀ QStar (fun _ ↦ (1 : ℝ)) p k) fun _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (pi_norm_le_weightedLpNorm_one hp1 _) 2
  have h1_le : (weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
      weightedLpNorm μ Q₀ (ENNReal.ofReal p) + 1) ^ 2 / μmin ^ (2 / p) ≤
      2 * (‖Q₀ - QStar‖ + ‖Q₀‖ + 1) ^ 2 := by
    have hnorm : weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
        weightedLpNorm μ Q₀ (ENNReal.ofReal p) + 1 ≤ ‖Q₀ - QStar‖ + ‖Q₀‖ + 1 := by
      linarith [weightedLpNorm_le_pi_norm hμ_prob hp1 (Q₀ - QStar),
        weightedLpNorm_le_pi_norm hμ_prob hp1 Q₀]
    exact (mul_le_mul h_inv_2p (pow_le_pow_left₀ (add_nonneg (add_nonneg (weightedLpNorm_nonneg
      hμ_prob.nonneg _ _) (weightedLpNorm_nonneg hμ_prob.nonneg _ _)) zero_le_one) hnorm 2)
      (sq_nonneg _) zero_le_two).trans_eq' (by ring)
  have h2_le : (228 * (3 * weightedLpNorm μ QStar (ENNReal.ofReal p) + 1) ^ 2 / μmin ^ (2 / p)) *
        (p * F ^ 2 * Rρ ^ 2 / (μmin ^ (2 / p) * ω)) * α * (tauMix P πb α n : ℝ) ≤
      912 * Real.exp 1 * (3 * ‖QStar‖ + 1) ^ 2 *
        (F ^ 2 * Rρ ^ 2 * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
        α * (tauMix P πb α n : ℝ) := by
    have hQStar_nn := weightedLpNorm_nonneg hμ_prob.nonneg QStar (ENNReal.ofReal p)
    have hQ_le : 3 * weightedLpNorm μ QStar (ENNReal.ofReal p) + 1 ≤ 3 * ‖QStar‖ + 1 := by
      linarith [weightedLpNorm_le_pi_norm hμ_prob hp1 QStar]
    have hμ_add : μmin ^ (2 / p) * μmin ^ (2 / p) = μmin ^ (4 / p) := by
      rw [← Real.rpow_add hμmin_pos, show 2 / p + 2 / p = 4 / p by ring]
    exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h_var_p (pow_le_pow_left₀ (by linarith) hQ_le 2) (sq_nonneg _) (by positivity))
      (div_nonneg (mul_nonneg (sq_nonneg F) (sq_nonneg Rρ)) hω_pos.le)) hα_pos.le)
      (Nat.cast_nonneg _)).trans_eq' (by rw [← hμ_add]; ring)).trans_eq (by ring)
  rw [show (1 / 2 : ℝ) * ω * α = ω * α / 2 by ring] at hlp
  exact hL2_le.trans (hlp.trans (add_le_add (mul_le_mul_of_nonneg_right h1_le
    (pow_nonneg hq0 (k - tauMix P πb α n))) h2_le))

private lemma linfty_tuning_real_case2 {d ω μmin F Rρ α τ_r : ℝ}
    (hω_pos : 0 < ω) (hd2 : 2 ≤ d) (hμmin_pos : 0 < μmin) (hμmin_ub : μmin ≤ d⁻¹)
    (hinv_μmin : 1 / μmin ≤ 2 * d / ω) (hFR_pos : 0 < F ^ 2 * Rρ ^ 2)
    (hα_step : α * τ_r ≤ (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2)) :
    let p := 4 * Real.log (1 / μmin)
    2 ≤ p ∧ 1 / μmin ^ (2 / p) ≤ 2 ∧
      α * τ_r ≤ (1 / 2 : ℝ) * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2 * Rρ ^ 2) ∧
      228 * p / μmin ^ (4 / p) ≤ 912 * Real.exp 1 * Real.log (2 * d / ω) := by
  intro p
  have hμmin_half : μmin ≤ 1 / 2 :=
    hμmin_ub.trans ((inv_le_comm₀ (by positivity) (by norm_num)).mpr (by linarith))
  have hlog_μ_ge : (1 / 2 : ℝ) ≤ Real.log (1 / μmin) := log_two_ge_half.trans
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hμmin_pos).mpr (by linarith)))
  have hp2 : 2 ≤ p := by dsimp only [p]; linarith
  have hlog_ne : Real.log (1 / μmin) ≠ 0 := by linarith
  have hlog_neg : Real.log μmin = -Real.log (1 / μmin) := by rw [one_div, Real.log_inv, neg_neg]
  have hμ_rpow_2 : μmin ^ (2 / p) = Real.exp (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_def_of_pos hμmin_pos, hlog_neg]; congr 1; dsimp only [p]; field_simp; norm_num
  have hμ_rpow_4 : μmin ^ (4 / p) = Real.exp (-1) := by
    rw [Real.rpow_def_of_pos hμmin_pos, hlog_neg]; congr 1; dsimp only [p]; field_simp
  have hinv_2p : 1 / μmin ^ (2 / p) ≤ 2 := by
    rw [hμ_rpow_2, one_div, Real.exp_neg, inv_inv]; exact exp_half_le_two
  have hlog_le_log : Real.log (1 / μmin) ≤ Real.log (2 * d / ω) :=
    Real.log_le_log (by positivity) hinv_μmin
  have hstep_p : α * τ_r ≤ (1 / 2 : ℝ) * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2 * Rρ ^ 2) := by
    have hden_pos : 0 < 2052 * p * F ^ 2 * Rρ ^ 2 := by
      rw [mul_assoc (2052 * p)]; exact mul_pos (mul_pos (by norm_num) (by linarith)) hFR_pos
    have hlog_d_pos : 0 < Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2 := by
      rw [mul_assoc]; exact mul_pos (by linarith) hFR_pos
    have h1 : (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2) ≤
        (1 / 4 : ℝ) * ω / (2052 * p * F ^ 2 * Rρ ^ 2) := by
      rw [div_le_div_iff₀ hlog_d_pos hden_pos]
      have hp_le : p ≤ 4 * Real.log (2 * d / ω) := by dsimp only [p]; linarith
      nlinarith [mul_le_mul_of_nonneg_right hp_le (mul_nonneg hω_pos.le hFR_pos.le)]
    exact hα_step.trans (h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [(div_le_iff₀ (Real.rpow_pos_of_pos hμmin_pos (2 / p))).mp hinv_2p] :
        (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * μmin ^ (2 / p)) hω_pos.le) hden_pos.le))
  have hvar_p : 228 * p / μmin ^ (4 / p) ≤ 912 * Real.exp 1 * Real.log (2 * d / ω) := by
    rw [hμ_rpow_4, Real.exp_neg, div_inv_eq_mul]
    exact (by dsimp only [p]; ring : 228 * p * Real.exp 1 = 912 * Real.exp 1 * Real.log (1 / μmin))
      ▸ mul_le_mul_of_nonneg_left hlog_le_log (by positivity)
  exact ⟨hp2, hinv_2p, hstep_p, hvar_p⟩

/-- **Theorem 2**: $\ell_\infty$ finite-sample MSE bound for Algorithm 1
with exact numerical constants $c_1 = 1/32832$, $c_2 = 2$, $c_3 = 912 e$, holding for all
nonempty finite state and action spaces. -/
theorem offPolicyTDAlg_linfty_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) * omegaModulus P πb c ρ γ n /
      (Real.log (2 * (Fintype.card (S × A) : ℝ) / omegaModulus P πb c ρ γ n) *
        (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    ∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) k -
        bellmanTargetFixedPoint P R πb ρ γ‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - bellmanTargetFixedPoint P R πb ρ γ‖ + ‖Q₀‖ + 1) ^ 2 *
          (1 - omegaModulus P πb c ρ γ n * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖bellmanTargetFixedPoint P R πb ρ γ‖ + 1) ^ 2 *
          ((fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2 *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / omegaModulus P πb c ρ γ n) /
            omegaModulus P πb c ρ γ n) * α * (tauMix P πb α n : ℝ) := by
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨μ, hμ_prob, hμ_lb, hmain⟩ :=
    offPolicyTDAlg_unweightedLp_sq_bound hP hR hπb hErg hSA hcr hcρ hγ₀ hD hn hθ
  let μmin := Finset.univ.inf' Finset.univ_nonempty μ; let ω := omegaModulus P πb c ρ γ n
  let d : ℝ := (Fintype.card (S × A) : ℝ); let F := fSum n (γ * ratioMax c)
  let Rρ := γ * ratioMax ρ + 1; let QStar := bellmanTargetFixedPoint P R πb ρ γ
  have hω_pos := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le := omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  have hμmin_pos : 0 < μmin := lt_of_lt_of_le
    (omegaModulus_contractionWeight_lower_pos hP hπb hErg hcr hcρ hγ₀ hD hn hθ) hμ_lb
  have hcard_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hμmin_ub : μmin ≤ d⁻¹ := mu_inf_le_inv_card hμ_prob
  have h1ω_half_pos : 0 < 1 - (1 / 2 : ℝ) * ω := by nlinarith
  have hμmin_lower : ω / (2 * d) ≤ μmin := (div_le_div_of_nonneg_left hω_pos.le
    (mul_pos (by norm_num) (mul_pos h1ω_half_pos hcard_pos)) (by nlinarith)).trans
    ((by field_simp [h1ω_half_pos.ne', hcard_pos.ne']; ring :
      ω / (2 * ((1 - (1 / 2 : ℝ) * ω) * d)) = ω * (1 - 1 / 2) / ((1 - 1 / 2 * ω) * d)).symm ▸
      hμ_lb)
  have hinv_μmin : 1 / μmin ≤ 2 * d / ω := by
    rw [div_le_div_iff₀ hμmin_pos hω_pos]
    have h1 := (div_le_iff₀ (by positivity : 0 < 2 * d)).mp hμmin_lower; nlinarith
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have hF_one := one_le_fSum hn (mul_nonneg hγ₀ (ratioMax_nonneg hcr.c_nonneg))
  have hRρ_one : 1 ≤ Rρ := le_add_of_nonneg_left (mul_nonneg hγ₀ (ratioMax_nonneg hcr.rho_nonneg))
  have hFR1 : 1 ≤ F ^ 2 * Rρ ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hF_one hRρ_one]
  have hFR_pos : 0 < F ^ 2 * Rρ ^ 2 := by positivity
  have hq0 : 0 ≤ 1 - ω * α / 2 := by
    have hτ1 : (1 : ℝ) ≤ tauMix P πb α n := by exact_mod_cast one_le_tauMix P πb α n
    have hden_ge : 1 ≤ 32832 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2 := by nlinarith
    have hα1 : α ≤ 1 := (le_mul_of_one_le_right hα_pos.le hτ1).trans (hα_step.trans
      ((div_le_one (by positivity)).mpr (by linarith)))
    nlinarith [hω_le, hα_pos, hα1]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card (S × A)) with
      hcard1 | hcard_gt1
  · have : Subsingleton (S × A) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hμmin_eq1 : μmin = 1 := by
      have hd1 : d = 1 := by simp [d, ← hcard1]
      rw [hd1, inv_one] at hμmin_ub; have sa0 := Classical.arbitrary (S × A)
      exact le_antisymm hμmin_ub (Finset.le_inf' Finset.univ_nonempty μ fun sa _ ↦
        Subsingleton.elim sa sa0 ▸ ((Fintype.sum_subsingleton μ sa0).symm.trans
          hμ_prob.sum_eq_one).ge)
    have hstep_2 : α * (tauMix P πb α n : ℝ) ≤
        (1 / 2 : ℝ) * μmin ^ (2 / (2 : ℝ)) * ω / (2052 * 2 * F ^ 2 * Rρ ^ 2) := by
      rw [hμmin_eq1, Real.one_rpow, mul_one]; refine hα_step.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right (by linarith [hlog_ge] :
        (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) * Real.log (2 * d / ω)) (mul_nonneg hω_pos.le hFR_pos.le)]
    have hinv_2 : 1 / μmin ^ (2 / (2 : ℝ)) ≤ 2 := by rw [hμmin_eq1, Real.one_rpow]; norm_num
    have hvar_2 : 228 * (2 : ℝ) / μmin ^ (4 / (2 : ℝ)) ≤
        912 * Real.exp 1 * Real.log (2 * d / ω) := by
      rw [hμmin_eq1, Real.one_rpow, div_one]; nlinarith only [two_lt_exp_one, hlog_ge]
    exact linfty_sq_bound_of_tuning hP R hπb hSA c ρ γ n α hα_pos hμ_prob hμmin_pos hω_pos
      le_rfl (by linarith) hq0 Q₀ QStar k (hmain 2 α le_rfl hα_pos hstep_2 Q₀ hk) hinv_2 hvar_2
  · obtain ⟨hp2, hinv_2p, hstep_p, hvar_p⟩ := linfty_tuning_real_case2 hω_pos
      (by dsimp only [d]; exact_mod_cast (by omega : 2 ≤ Fintype.card (S × A)))
      hμmin_pos hμmin_ub hinv_μmin hFR_pos hα_step
    exact linfty_sq_bound_of_tuning hP R hπb hSA c ρ γ n α hα_pos hμ_prob hμmin_pos hω_pos
      hp2 (by linarith) hq0 Q₀ QStar k (hmain _ α hp2 hα_pos hstep_p Q₀ hk) hinv_2p hvar_p

/-- Existence of a positive constant stepsize $\alpha > 0$ satisfying the stepsize condition of
Theorem 2 (`offPolicyTDAlg_linfty_sq_bound`). -/
theorem offPolicyTDAlg_linfty_sq_bound_exists_stepsize {S A : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [Fintype A] [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ∃ α > 0, α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) * omegaModulus P πb c ρ γ n /
      (Real.log (2 * (Fintype.card (S × A) : ℝ) / omegaModulus P πb c ρ γ n) *
        (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2) := by
  let ω := omegaModulus P πb c ρ γ n; let d : ℝ := (Fintype.card (S × A) : ℝ)
  let F := fSum n (γ * ratioMax c); let Rρ := γ * ratioMax ρ + 1
  have hω_pos := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le := omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have hF1 := one_le_fSum hn (mul_nonneg hγ₀ (ratioMax_nonneg hcr.c_nonneg))
  have hR1 : 1 ≤ Rρ := le_add_of_nonneg_left (mul_nonneg hγ₀ (ratioMax_nonneg hcr.rho_nonneg))
  obtain ⟨L, hL_pos, hmix⟩ := stateMixingTime_le_log_of_pos hP hπb hErg
  obtain ⟨hα_pos, _, hατ, _⟩ := stepsize_of_L_tauMix_le hL_pos hmix hn
    (by positivity : 0 < (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2))
  exact ⟨_, hα_pos, hατ⟩

end TheoremTwo

/-! ### 4. Corollary 1 (`co:sc`): Explicit Sample Complexity -/

section SampleComplexity

/-- Logarithmic mixing-rate constant $L > 0$ of the ergodic behavior Markov chain $(P, \pi_b)$,
satisfying $t_\delta(\mathcal{MC}_S) \le L(\max(0, \log(1 / \delta)) + 1)$ for all
$\delta > 0$. -/
noncomputable def behaviorMixingRate {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty S] (P : S → A → S → ℝ) (πb : Matrix S A ℝ) : ℝ :=
  @dite ℝ (IsMDPTransitionKernel P ∧ IsStochasticMatrix πb ∧ IsBehaviorErgodic P πb)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose (stateMixingTime_le_log_of_pos h.1 h.2.1 h.2.2)) (fun _ ↦ 1)

/-- Definitional unfolding of `behaviorMixingRate` in terms of `stateMixingTime_le_log_of_pos`. -/
lemma behaviorMixingRate_def {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) : behaviorMixingRate P πb =
      @dite ℝ (IsMDPTransitionKernel P ∧ IsStochasticMatrix πb ∧ IsBehaviorErgodic P πb)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose (stateMixingTime_le_log_of_pos h.1 h.2.1 h.2.2))
        (fun _ ↦ 1) := by rfl

/-- Strict positivity of `behaviorMixingRate P πb`. -/
lemma behaviorMixingRate_pos {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    (P : S → A → S → ℝ) (πb : Matrix S A ℝ) : 0 < behaviorMixingRate P πb := by
  rw [behaviorMixingRate_def]; split_ifs with h
  exacts [(Classical.choose_spec (stateMixingTime_le_log_of_pos h.1 h.2.1 h.2.2)).1, zero_lt_one]

/-- Global logarithmic mixing-time bound in terms of `behaviorMixingRate P πb`. -/
lemma stateMixingTime_le_behaviorMixingRate {S A : Type*} [Fintype S] [DecidableEq S]
    [Fintype A] [Nonempty S] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {δ : ℝ} (hδ : 0 < δ) : (stateMixingTime P πb δ : ℝ) ≤
      behaviorMixingRate P πb * (max 0 (Real.log (1 / δ)) + 1) := by
  rw [behaviorMixingRate_def]; split_ifs with h
  exacts [(Classical.choose_spec (stateMixingTime_le_log_of_pos hP hπb hErg)).2 δ hδ,
    absurd ⟨hP, hπb, hErg⟩ h]

private lemma sample_complexity_B_props {ω d F Rρ D₁ ε : ℝ} (hω_pos : 0 < ω) (hω_le : ω ≤ 1)
    (hd1 : 1 ≤ d) (hF1 : 1 ≤ F) (hR1 : 1 ≤ Rρ) (hD1 : 1 ≤ D₁) (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) :
    let B := ε ^ 2 * ω / (32832 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2)
    (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) ∧ 0 < B ∧ B ≤ 1 / 2 ∧
      B ≤ (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2) := by
  intro B
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) :=
    log_two_ge_half.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have hFR1 : 1 ≤ F ^ 2 * Rρ ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hF1 hR1]
  have hD1_sq : 1 ≤ D₁ ^ 2 := by nlinarith
  have hε_sq : ε ^ 2 ≤ 1 := by nlinarith
  have h1 : 1 ≤ Real.exp 1 * Real.log (2 * d / ω) := by nlinarith only [two_lt_exp_one, hlog_ge]
  have hden_ge : 32832 ≤ 32832 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2 := by
    nlinarith [one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le hD1_sq hFR1)]
  have hB_step : B ≤ (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2) :=
    ((by dsimp only [B]; ring : B = (ε ^ 2 * ω) / ((Real.exp 1 * D₁ ^ 2) *
      (32832 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2))).trans_le (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hε_sq.trans (one_le_mul_of_one_le_of_one_le
        (by linarith [two_lt_exp_one]) hD1_sq)) hω_pos.le) (by positivity))).trans_eq
      (by rw [mul_div_mul_left _ _ (by positivity : Real.exp 1 * D₁ ^ 2 ≠ 0)]; ring)
  exact ⟨hlog_ge, by positivity,
    div_le_div₀ zero_le_one (by nlinarith) (by norm_num) (by linarith only [hden_ge]), hB_step⟩

private lemma sample_complexity_mse_real {ω d F Rρ D₁ ε Q₀Norm QDiffNorm QStarNorm α τ_r : ℝ}
    {m : ℕ} (hω_pos : 0 < ω) (hω_le : ω ≤ 1) (hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω))
    (hF1 : 1 ≤ F) (hR1 : 1 ≤ Rρ) (hD1 : 1 ≤ D₁) (hε_pos : 0 < ε) (hQ₀ : 0 ≤ Q₀Norm)
    (hQDiff : 0 ≤ QDiffNorm) (hQStar : 0 ≤ QStarNorm) (hQStar_le : QStarNorm ≤ D₁)
    (hα_pos : 0 < α) (hα_le1 : α ≤ 1) (hτ_nn : 0 ≤ τ_r) (hατ : α * τ_r ≤
      ε ^ 2 * ω / (32832 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2))
    (hm_ge : (2 / (ω * α)) * Real.log (2 * (2 * (QDiffNorm + Q₀Norm + 1) ^ 2) / ε ^ 2) ≤ m) :
    2 * (QDiffNorm + Q₀Norm + 1) ^ 2 * (1 - ω * α / 2) ^ m + 912 * Real.exp 1 *
      (3 * QStarNorm + 1) ^ 2 * (F ^ 2 * Rρ ^ 2 * Real.log (2 * d / ω) / ω) * α * τ_r ≤ ε ^ 2 := by
  let ζ₁ : ℝ := 2 * (QDiffNorm + Q₀Norm + 1) ^ 2
  let ζ₂ : ℝ := 912 * Real.exp 1 * (3 * QStarNorm + 1) ^ 2
  have hζ₁_ge2 : 2 ≤ ζ₁ := by dsimp only [ζ₁]; nlinarith
  have hζ₂_ub : ζ₂ ≤ 14592 * Real.exp 1 * D₁ ^ 2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 3 * QStarNorm + 1 ≤ 4 * D₁) 2)
    (by positivity)).trans_eq (by ring)
  have hbias_exp : (1 - ω * α / 2) ^ m ≤ ε ^ 2 / (2 * ζ₁) := by
    have hexp1 : 1 - ω * α / 2 ≤ Real.exp (-(ω * α / 2)) := by
      linarith [Real.add_one_le_exp (-(ω * α / 2))]
    have hpow := (pow_le_pow_left₀ (by nlinarith : 0 ≤ 1 - ω * α / 2) hexp1 m).trans_eq
      (by rw [← Real.exp_nat_mul])
    have hm_mul : Real.log (2 * ζ₁ / ε ^ 2) ≤ (m : ℝ) * (ω * α / 2) := (le_of_eq (by
      dsimp only [ζ₁]; field_simp [(mul_pos hω_pos hα_pos).ne'])).trans
      (mul_le_mul_of_nonneg_right hm_ge (by positivity))
    have hexp_le := Real.exp_le_exp.mpr
      (by linarith : (m : ℝ) * -(ω * α / 2) ≤ -Real.log (2 * ζ₁ / ε ^ 2))
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp_le; exact hpow.trans hexp_le
  have hbias : ζ₁ * (1 - ω * α / 2) ^ m ≤ ε ^ 2 / 2 := (mul_le_mul_of_nonneg_left hbias_exp
    (by linarith : 0 ≤ ζ₁)).trans_eq (by field_simp [show ζ₁ ≠ 0 by linarith])
  have hvar : ζ₂ * (F ^ 2 * Rρ ^ 2 * Real.log (2 * d / ω) / ω) * α * τ_r ≤ ε ^ 2 / 2 := by
    have hpos1 : 0 < Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2 := by positivity
    calc ζ₂ * (F ^ 2 * Rρ ^ 2 * Real.log (2 * d / ω) / ω) * α * τ_r
        = (ζ₂ * (F ^ 2 * Rρ ^ 2 * Real.log (2 * d / ω) / ω)) * (α * τ_r) := by ring
      _ ≤ (14592 * Real.exp 1 * D₁ ^ 2 * (F ^ 2 * Rρ ^ 2 * Real.log (2 * d / ω) / ω)) *
            (ε ^ 2 * ω / (32832 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hζ₂_ub (by positivity)) hατ (by positivity)
            (by positivity)
      _ = (14592 / 32832 : ℝ) * ε ^ 2 := by field_simp [hω_pos.ne', hpos1.ne']
      _ ≤ ε ^ 2 / 2 := by nlinarith only [sq_nonneg ε]
  linarith only [hbias, hvar]

private lemma sample_complexity_count_real {ω d F Rρ D₁ L n_r ε Q₀Norm ζ₁ α τ_r B : ℝ} {m : ℕ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ 1) (hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω))
    (hF1 : 1 ≤ F) (hR1 : 1 ≤ Rρ) (hD1 : 1 ≤ D₁) (hL_pos : 0 < L) (hn1 : 1 ≤ n_r)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hQ₀ : 0 ≤ Q₀Norm) (hζ₁_ge2 : 2 ≤ ζ₁)
    (hζ₁_ub : ζ₁ ≤ 8 * (Q₀Norm + 1) ^ 2 * D₁ ^ 2)
    (hB_eq : B = ε ^ 2 * ω / (32832 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2))
    (hB_le_half : B ≤ 1 / 2)
    (hα_eq : α = (B / ((L + 2) * n_r)) / (2 * Real.log (1 / (B / ((L + 2) * n_r))) + 2))
    (hτ_bound : τ_r ≤ (L + 2) * n_r * (2 * Real.log (1 / (B / ((L + 2) * n_r))) + 2))
    (hm_lt : (m : ℝ) < (2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2) + 1) :
    τ_r + (m : ℝ) + n_r ≤ 525320 * (L + 2) * Real.log (2 * d / ω) *
      (Real.log (131328 * (L + 2) * n_r * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2 / ω) + 2) *
      (Real.log (16 * (Q₀Norm + 1) ^ 2 * D₁ ^ 2) + 2) * ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) *
      D₁ ^ 2 * (F ^ 2 * Rρ ^ 2 / ω ^ 2) * n_r := by
  let B₀ := B / ((L + 2) * n_r); let V := 16 * (Q₀Norm + 1) ^ 2 * D₁ ^ 2
  let U := 32832 * Real.exp 1 * (L + 2) * n_r * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2 / ω
  let U_clean := 131328 * (L + 2) * n_r * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2 / ω
  have hlog_dω_pos : 0 < Real.log (2 * d / ω) := by linarith only [hlog_ge]
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hLn_ge2 : 2 ≤ (L + 2) * n_r :=
    (by linarith only [hL_pos] : 2 ≤ L + 2).trans (le_mul_of_one_le_right (by positivity) hn1)
  have hB₀_pos : 0 < B₀ := div_pos hB_pos (by positivity)
  have hB₀_lt1 : B₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hB_le_half, hLn_ge2])
  have hFR1 : 1 ≤ F ^ 2 * Rρ ^ 2 :=
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hF1 hR1) (n := 2)).trans_eq (by ring)
  have hD1_sq : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD1
  have hε_sq : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
  have hlog_ζ_pos : 0 < Real.log (2 * ζ₁ / ε ^ 2) :=
    Real.log_pos ((one_lt_div (sq_pos_of_pos hε_pos)).mpr (by linarith only [hζ₁_ge2, hε_sq]))
  have hU_ge : Real.exp 1 ≤ U := (mul_one (Real.exp 1)).symm.trans_le
    ((mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [hLn_ge2] : 1 ≤ (L + 2) * n_r)
        (by linarith only [hlog_ge] : 1 ≤ 32832 * Real.log (2 * d / ω)))
      (one_le_mul_of_one_le_of_one_le hD1_sq hFR1)) ((one_le_div hω_pos).mpr hω_le))
      (Real.exp_pos 1).le).trans_eq (by dsimp only [U]; ring))
  have hU_le_clean : U ≤ U_clean := by
    dsimp only [U, U_clean]; gcongr; nlinarith only [exp_one_le_four]
  have hlog_U_ge1 : 1 ≤ Real.log U := (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hU_ge
  have hlog_U_le : Real.log U ≤ Real.log U_clean := Real.log_le_log (by positivity) hU_le_clean
  have hlogU_pos : 0 < Real.log U_clean + 2 := by linarith only [hlog_U_ge1, hlog_U_le]
  have hlog_ε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε_le1)
  have hinv_B₀ : 1 / B₀ = U / ε ^ 2 := by
    dsimp only [B₀]; rw [hB_eq]; dsimp only [U]
    field_simp [hω_pos.ne', hε_pos.ne', hlog_dω_pos.ne', hLn_ge2]
  have hy_bound :
      2 * Real.log (1 / B₀) + 2 ≤ 2 * (Real.log U_clean + 2) * (Real.log (1 / ε) + 1) := by
    have hy_eq : Real.log (1 / B₀) = Real.log U + 2 * Real.log (1 / ε) := by
      rw [hinv_B₀, Real.log_div (by positivity) (pow_ne_zero 2 hε_pos.ne'), Real.log_pow,
        one_div, Real.log_inv]; ring
    exact (by rw [hy_eq]; nlinarith only [hlog_U_ge1, hlog_ε_nn] :
      2 * Real.log (1 / B₀) + 2 ≤ 2 * (Real.log U + 2) * (Real.log (1 / ε) + 1)).trans
      (by gcongr)
  have hV_ge16 : 16 ≤ V := by
    dsimp only [V]
    nlinarith [one_le_pow₀ (n := 2) (by linarith only [hQ₀] : 1 ≤ Q₀Norm + 1), hD1_sq]
  have hlog_V_nn : 0 ≤ Real.log V := Real.log_nonneg (by linarith only [hV_ge16])
  have hlog_ζ_bound : Real.log (2 * ζ₁ / ε ^ 2) ≤ (Real.log V + 2) * (Real.log (1 / ε) + 1) := by
    have hlog_le := Real.log_le_log (div_pos (by linarith only [hζ₁_ge2]) (sq_pos_of_pos hε_pos))
      (div_le_div_of_nonneg_right (by dsimp only [V]; linarith only [hζ₁_ub] : 2 * ζ₁ ≤ V)
        (sq_nonneg ε))
    rw [Real.log_div (by positivity : V ≠ 0) (pow_ne_zero 2 hε_pos.ne'), Real.log_pow,
      Nat.cast_ofNat] at hlog_le
    rw [one_div, Real.log_inv]
    nlinarith only [hlog_le, hlog_V_nn, hlog_ε_nn.trans_eq (by rw [one_div, Real.log_inv])]
  let T₁ := (Real.log (1 / ε) + 1) ^ 2 / ε ^ 2; let T₂ := D₁ ^ 2; let T₃ := F ^ 2 * Rρ ^ 2 / ω ^ 2
  have hT₃_ge1 : 1 ≤ T₃ :=
    (one_le_div (sq_pos_of_pos hω_pos)).mpr ((pow_le_one₀ hω_pos.le hω_le).trans hFR1)
  have hmain_term : (2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2) ≤
      525312 * (L + 2) * Real.log (2 * d / ω) * (Real.log U_clean + 2) * (Real.log V + 2) *
        T₁ * T₂ * T₃ * n_r := by
    have h2ωα : 2 / (ω * α) ≤ 131328 * Real.exp 1 * (L + 2) * Real.log (2 * d / ω) *
        (Real.log U_clean + 2) * ((Real.log (1 / ε) + 1) / ε ^ 2) * T₂ * T₃ * n_r := by
      rw [hα_eq, show 2 / (ω * (B₀ / (2 * Real.log (1 / B₀) + 2))) = (2 * Real.log (1 / B₀) + 2) *
        (2 * (U / ε ^ 2) / ω) by rw [← hinv_B₀]; field_simp [hω_pos.ne', hB₀_pos.ne']]
      exact (mul_le_mul_of_nonneg_right hy_bound (by positivity)).trans_eq
        (by dsimp only [U, T₂, T₃]; ring)
    have hprod : (2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2) ≤ (131328 * Real.exp 1) *
        ((L + 2) * Real.log (2 * d / ω) * (Real.log U_clean + 2) * (Real.log V + 2) * T₁ * T₂ *
          T₃ * n_r) :=
      (mul_le_mul h2ωα hlog_ζ_bound hlog_ζ_pos.le (by positivity)).trans_eq
        (by dsimp only [T₁]; ring)
    exact hprod.trans ((mul_le_mul_of_nonneg_right (by nlinarith only [exp_one_le_four] :
      131328 * Real.exp 1 ≤ 525312) (by positivity)).trans_eq (by ring))
  have hτn_term : τ_r + n_r + 1 ≤ 8 * (L + 2) * Real.log (2 * d / ω) * (Real.log U_clean + 2) *
      (Real.log V + 2) * T₁ * T₂ * T₃ * n_r := by
    have hnr1 : n_r + 1 ≤ (L + 2) * n_r * (2 * Real.log (1 / B₀) + 2) :=
      (by nlinarith only [hn1, hL_pos] : n_r + 1 ≤ (L + 2) * n_r).trans (le_mul_of_one_le_right
        (by positivity) (by linarith only [Real.log_pos ((one_lt_div hB₀_pos).mpr hB₀_lt1)]))
    have h1 : τ_r + n_r + 1 ≤ 4 * (L + 2) * (Real.log U_clean + 2) *
        (Real.log (1 / ε) + 1) * n_r := (by dsimp only [B₀] at hnr1 ⊢; linarith only [hτ_bound,
      hnr1] : τ_r + n_r + 1 ≤ 2 * ((L + 2) * n_r * (2 * Real.log (1 / B₀) + 2))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_bound (by positivity))
        zero_le_two).trans_eq (by ring))
    exact (mul_one _).symm.trans_le ((mul_le_mul h1 (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by linarith only [hlog_ge]) (by linarith only [hlog_V_nn]))
        ((one_le_div (sq_pos_of_pos hε_pos)).mpr (hε_sq.trans (by linarith only [hlog_ε_nn]))))
        hD1_sq) hT₃_ge1 : 1 ≤ 2 * Real.log (2 * d / ω) * (Real.log V + 2) *
        ((Real.log (1 / ε) + 1) / ε ^ 2) * T₂ * T₃) zero_le_one (by positivity)).trans_eq
      (by dsimp only [T₁]; ring))
  linarith only [hm_lt, hmain_term, hτn_term]

/-- **Corollary 1** (`\label{co:sc}`, explicit mixing-rate parameter $L$): explicit
polynomial-logarithmic sample complexity bound $T_1 T_2 T_3 \tilde{\mathcal{O}}(n)$ for
Algorithm 1 to achieve both $\sqrt{\mathbb{E}[\|Q_K - Q^{\pi,\rho}\|_\infty^2]} \le \varepsilon$
and $\mathbb{E}[\|Q_K - Q^{\pi,\rho}\|_\infty] \le \varepsilon$. -/
theorem offPolicyTDAlg_sample_complexity_of_mixingRate {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {L : ℝ} (hL_pos : 0 < L)
    (hmix : ∀ δ > 0, (stateMixingTime P πb δ : ℝ) ≤ L * (max 0 (Real.log (1 / δ)) + 1))
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) (Q₀ : S × A → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) K -
        bellmanTargetFixedPoint P R πb ρ γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) K -
        bellmanTargetFixedPoint P R πb ρ γ‖ ∂Prob ≤ ε ∧
      ((K + n : ℕ) : ℝ) ≤ 525320 * (L + 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) /
          omegaModulus P πb c ρ γ n) * (Real.log (131328 * (L + 2) * (n : ℝ) *
          (1 / (1 - γ * dMax πb ρ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) /
          omegaModulus P πb c ρ γ n) * (fSum n (γ * ratioMax c)) ^ 2 *
          (γ * ratioMax ρ + 1) ^ 2 / omegaModulus P πb c ρ γ n) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ * dMax πb ρ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ * dMax πb ρ) ^ 2) *
        ((fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2 / (kSAMin P πb ^ 2 *
          (fSum n (γ * dMin πb c)) ^ 2 * (1 - γ * dMax πb ρ) ^ 2)) * (n : ℝ) := by
  let ω := omegaModulus P πb c ρ γ n; let d : ℝ := (Fintype.card (S × A) : ℝ)
  let F := fSum n (γ * ratioMax c); let Rρ := γ * ratioMax ρ + 1
  let D₁ := 1 / (1 - γ * dMax πb ρ); let QStar := bellmanTargetFixedPoint P R πb ρ γ
  have hω_pos := omegaModulus_pos hP hπb hErg hcr hγ₀ hD hn
  have hω_le := omegaModulus_le_one hP hπb hErg hcr hcρ hγ₀ hD n
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hF1 := one_le_fSum hn (mul_nonneg hγ₀ (ratioMax_nonneg hcr.c_nonneg))
  have hR1 : 1 ≤ Rρ := le_add_of_nonneg_left (mul_nonneg hγ₀ (ratioMax_nonneg hcr.rho_nonneg))
  have hD₁_ge1 : 1 ≤ D₁ := (one_le_div (sub_pos.mpr hD)).mpr
    (sub_le_self 1 (mul_nonneg hγ₀ (dMax_nonneg hπb.nonneg hcr.rho_nonneg)))
  have hQStar_le : ‖QStar‖ ≤ D₁ := bellmanTargetFixedPoint_norm_le hP hR hπb hcr.rho_nonneg hγ₀ hD
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hlog_ge, hB_pos, hB_le_half, hB_step⟩ :=
    sample_complexity_B_props hω_pos hω_le hd1 hF1 hR1 hD₁_ge1 hε.1 hε.2
  obtain ⟨hα_pos, hα_le1, hατ, hτ_bound⟩ := stepsize_of_L_tauMix_le hL_pos hmix hn hB_pos
  let B := ε ^ 2 * ω / (32832 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 * Rρ ^ 2)
  let B₀ := min (1 / 2) B / ((L + 2) * (n : ℝ)); let α := B₀ / (2 * Real.log (1 / B₀) + 2)
  let τ := tauMix P πb α n; let ζ₁ : ℝ := 2 * (‖Q₀ - QStar‖ + ‖Q₀‖ + 1) ^ 2
  have hζ₁_ge2 : 2 ≤ ζ₁ := by dsimp only [ζ₁]; nlinarith [norm_nonneg (Q₀ - QStar), norm_nonneg Q₀]
  have hlin : ‖Q₀ - QStar‖ + ‖Q₀‖ + 1 ≤ 2 * (‖Q₀‖ + 1) * D₁ := by
    linarith [norm_sub_le Q₀ QStar, le_mul_of_one_le_right (norm_nonneg Q₀) hD₁_ge1]
  have hζ₁_ub : ζ₁ ≤ 8 * (‖Q₀‖ + 1) ^ 2 * D₁ ^ 2 := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hlin 2) zero_le_two).trans_eq (by ring)
  have hlog_ζ_pos : 0 < Real.log (2 * ζ₁ / ε ^ 2) :=
    Real.log_pos ((one_lt_div (sq_pos_of_pos hε.1)).mpr (by nlinarith [hε.1, hε.2]))
  let m : ℕ := Nat.ceil ((2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2)); let K : ℕ := τ + m
  have hmse_thm2 := (offPolicyTDAlg_linfty_sq_bound hP hR hπb hErg hSA hcr hcρ hγ₀ hD hn
    hα_pos (hατ.trans hB_step) Q₀ (Nat.le_add_right τ m)).trans_eq
    (by rw [Nat.add_sub_cancel_left])
  have hmse_le := hmse_thm2.trans (sample_complexity_mse_real hω_pos hω_le hlog_ge hF1 hR1 hD₁_ge1
    hε.1 (norm_nonneg Q₀) (norm_nonneg (Q₀ - QStar)) (norm_nonneg QStar) hQStar_le hα_pos hα_le1
    (Nat.cast_nonneg τ) hατ (Nat.le_ceil _))
  have hsqrt_le : Real.sqrt (∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) K -
      QStar‖ ^ 2 ∂Prob) ≤ ε := (Real.sqrt_le_sqrt hmse_le).trans_eq (Real.sqrt_sq hε.1.le)
  have hint := integrable_norm_offPolicyTDAlg_sub hP R hπb hSA c ρ γ n α Q₀ QStar K
  have hcnt := sample_complexity_count_real (α := α) hω_pos hω_le hlog_ge hF1 hR1 hD₁_ge1 hL_pos hn1
    hε.1 hε.2 (norm_nonneg Q₀) hζ₁_ge2 hζ₁_ub rfl hB_le_half
    (by dsimp only [α, B₀]; rw [min_eq_right hB_le_half])
    (hτ_bound.trans_eq (by rw [min_eq_right hB_le_half]))
    (Nat.ceil_lt_add_one (mul_pos (div_pos zero_lt_two (mul_pos hω_pos hα_pos)) hlog_ζ_pos).le)
  have hD₁_sq : D₁ ^ 2 = 1 / (1 - γ * dMax πb ρ) ^ 2 := by simp only [D₁, div_pow, one_pow]
  have hω_sq : ω ^ 2 = kSAMin P πb ^ 2 * (fSum n (γ * dMin πb c)) ^ 2 *
      (1 - γ * dMax πb ρ) ^ 2 := by dsimp only [ω]; rw [omegaModulus_def]; ring
  refine ⟨α, hα_pos, K, hsqrt_le,
    (integral_norm_le_sqrt_integral_norm_sq hint.1 hint.2).trans hsqrt_le, ?_⟩
  rw [show ((K + n : ℕ) : ℝ) = (τ : ℝ) + (m : ℝ) + (n : ℝ) by dsimp only [K]; push_cast; ring]
  exact hcnt.trans_eq (by rw [show 16 * (‖Q₀‖ + 1) ^ 2 * D₁ ^ 2 =
    16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ * dMax πb ρ) ^ 2 by rw [hD₁_sq, mul_one_div], hD₁_sq, hω_sq])

/-- **Corollary 1**: explicit polynomial-logarithmic sample complexity bound
for Algorithm 1 using the intrinsic mixing-rate constant `behaviorMixingRate P πb`. -/
theorem offPolicyTDAlg_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c ρ : S → A → ℝ} (hcr : IsImportanceRatios c ρ) (hcρ : ∀ s a, c s a ≤ ρ s a)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hD : γ * dMax πb ρ < 1) {n : ℕ} (hn : 1 ≤ n) (Q₀ : S × A → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) K -
        bellmanTargetFixedPoint P R πb ρ γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R c ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) K -
        bellmanTargetFixedPoint P R πb ρ γ‖ ∂Prob ≤ ε ∧
      ((K + n : ℕ) : ℝ) ≤ 525320 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / omegaModulus P πb c ρ γ n) * (Real.log (131328 *
          (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ * dMax πb ρ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / omegaModulus P πb c ρ γ n) *
          (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax ρ + 1) ^ 2 /
          omegaModulus P πb c ρ γ n) + 2) * (Real.log (16 * (‖Q₀‖ + 1) ^ 2 /
          (1 - γ * dMax πb ρ) ^ 2) + 2) * ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) *
        (1 / (1 - γ * dMax πb ρ) ^ 2) * ((fSum n (γ * ratioMax c)) ^ 2 *
          (γ * ratioMax ρ + 1) ^ 2 / (kSAMin P πb ^ 2 * (fSum n (γ * dMin πb c)) ^ 2 *
          (1 - γ * dMax πb ρ) ^ 2)) * (n : ℝ) :=
  offPolicyTDAlg_sample_complexity_of_mixingRate hP hR hπb hErg (behaviorMixingRate_pos P πb)
    (fun _ hδ ↦ stateMixingTime_le_behaviorMixingRate hP hπb hErg hδ) hSA hcr hcρ hγ₀ hD hn Q₀ hε

end SampleComplexity

end Papers.arxiv_2106_12729

end
