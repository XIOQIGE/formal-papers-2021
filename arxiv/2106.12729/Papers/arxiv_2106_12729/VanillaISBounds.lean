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

public import Papers.arxiv_2106_12729.VanillaISResidual

/-!
# Finite-Sample MSE and Sample Complexity for Vanilla IS (`co:VanillaIS`)

Section 3.1 (`\label{co:VanillaIS}`, `main.tex:205-215`) and Appendix C.1–C.2
(`appendix.tex:376-412`) of `arXiv:2106.12729v1` (*Finite-Sample Analysis of Off-Policy
TD-Learning via Generalized Bellman Operators*), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* `vanillaIS_linfty_sq_bound_of_ge_two`: exact `thm:main` constant specialization (`2`, `912 e`)
  holding when `2 ≤ γ * ratioMax (vanillaISC π πb)`.
* `vanillaIS_linfty_sq_bound`: full-range $\ell_\infty$ MSE bound for all
  `γ ∈ (0, 1)` (including `γ * rmax < 2` and on-policy `π = πb`) with overloaded constants
  `ζ₁, ζ₂` depending on `(1 - γ)⁻¹`.
* `vanillaIS_sample_complexity`: explicit $\tilde{\mathcal{O}}$ sample complexity matching
  `main.tex:213`.
* `vanillaIS_onPolicy_sample_complexity`: on-policy specialization `π = πb` (`main.tex:215`,
  `appendix.tex:407-410`), where `ratioMax = 1` and `((γ * 1)^n + 1)^2 ≤ 4`.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

/-! ### 1. Private Tuning, Setup, and Variance Helpers -/

section SetupHelpers

private lemma log_two_ge_half_b : (1 / 2 : ℝ) ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]

private lemma exp_half_le_two_b : Real.exp (1 / 2 : ℝ) ≤ 2 :=
  (inv_le_inv₀ zero_lt_two (Real.exp_pos _)).mp
    (by rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))])

private lemma exp_one_le_four_b : Real.exp 1 ≤ 4 := by
  rw [show Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
  nlinarith [exp_half_le_two_b, Real.exp_pos (1 / 2 : ℝ)]

private lemma fSum_le_pow_add_one_of_ge_two (n : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    fSum n x ≤ x ^ n + 1 := by
  have hx1 : x ≠ 1 := by linarith
  rw [fSum_eq_div n hx1, show (1 - x ^ n) / (1 - x) = (x ^ n - 1) / (x - 1) by
    field_simp [sub_ne_zero.mpr hx1, sub_ne_zero.mpr hx1.symm]; ring]
  exact (div_le_self (sub_nonneg.mpr (one_le_pow₀ (by linarith))) (by linarith)).trans (by linarith)

private lemma vanillaIS_setup {S A : Type*} [Fintype S] [DecidableEq S] [Nonempty S] [Fintype A]
    [Nonempty A] {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (R : S → A → ℝ)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα_pos : 0 < α) (hα_step : α * (tauMix P πb α n : ℝ) ≤
      (1 / 32832 : ℝ) * (kSAMin P πb * (1 - γ ^ n)) / (Real.log (2 * (Fintype.card (S × A) : ℝ) /
        (kSAMin P πb * (1 - γ ^ n))) * ((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2)) :
    let ρ := vanillaISC π πb; let ω := kSAMin P πb * (1 - γ ^ n)
    let F := (γ * ratioMax ρ) ^ n + 1
    ∃ μ : S × A → ℝ, IsProbDist μ ∧ ∃ μmin > 0, (∀ sa, μmin ≤ μ sa) ∧ ∃ p ≥ 2,
      1 / μmin ^ (2 / p) ≤ 2 ∧
      228 * p / μmin ^ (4 / p) ≤ 912 * Real.exp 1 * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) ∧
      α * (tauMix P πb α n : ℝ) ≤ (1 / 2 : ℝ) * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2) ∧
      (let a₁ := F / μmin ^ (1 / p)
       0 ≤ a₁ ∧ α * (tauMix P πb α n : ℝ) ≤ (ω / 2) / (228 * p * (a₁ + 1) ^ 2) ∧
       (1 + α * a₁) ^ tauMix P πb α n ≤ 2 ∧ α * (tauMix P πb α n : ℝ) * a₁ ≤ 1 / 8 ∧
       1 - ω / 2 ∈ Set.Ico (0 : ℝ) 1 ∧ 0 ≤ 1 - ω * α / 2 ∧
       expectedSAOp (windowStationary P πb n) (saUpdateOp R ρ ρ γ n) (valueFunction P R π γ) =
         valueFunction P R π γ ∧
       ∀ Q₁ Q₂, weightedLpNorm μ (expectedSAOp (windowStationary P πb n)
         (saUpdateOp R ρ ρ γ n) Q₁ - expectedSAOp (windowStationary P πb n)
         (saUpdateOp R ρ ρ γ n) Q₂) (ENNReal.ofReal p) ≤
           (1 - ω / 2) * weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p)) := by
  classical
  let ρ := vanillaISC π πb; let ω := kSAMin P πb * (1 - γ ^ n)
  let F := (γ * ratioMax ρ) ^ n + 1; let d : ℝ := (Fintype.card (S × A) : ℝ)
  have hcr := isImportanceRatios_vanillaISC hπ.nonneg hπb.nonneg
  have hω_all := vanillaIS_omegaModulus_eq P R hπ hErg.pi_pos hγ n
  have hD : γ * dMax πb ρ < 1 := by rw [hω_all.2.1, mul_one]; exact hγ.2
  have hω_eq : omegaModulus P πb ρ ρ γ n = ω := hω_all.2.2.2.1
  have hω_pos : 0 < ω := by rw [← hω_eq]; exact omegaModulus_pos hP hπb hErg hcr hγ.1.le hD hn
  have hω_le : ω ≤ 1 := by
    rw [← hω_eq]; exact omegaModulus_le_one hP hπb hErg hcr (fun _ _ ↦ le_rfl) hγ.1.le hD n
  have hθ : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨μ, hμ_prob, hμ_lb, hcontr⟩ :=
    asyncGenBellmanOp_uniform_contraction hP R hπb hErg hcr (fun _ _ ↦ le_rfl) hγ.1.le hD hn hθ
  let μmin := Finset.univ.inf' Finset.univ_nonempty μ
  have hμmin_pos : 0 < μmin := lt_of_lt_of_le
    (omegaModulus_contractionWeight_lower_pos hP hπb hErg hcr (fun _ _ ↦ le_rfl) hγ.1.le hD hn hθ)
    (Finset.le_inf' Finset.univ_nonempty μ fun sa _ ↦ hμ_lb sa)
  have hμmin_le : ∀ sa, μmin ≤ μ sa := fun sa ↦ Finset.inf'_le μ (mem_univ sa)
  have hcard_pos : (0 : ℝ) < d := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ge1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hμmin_ub : μmin ≤ d⁻¹ := vanillaIS_mu_inf_le_inv_card hμ_prob
  have h1ω_half_pos : 0 < 1 - (1 / 2 : ℝ) * ω := by nlinarith only [hω_pos, hω_le]
  have hμmin_lb : ω / (2 * d) ≤ μmin := (div_le_div_of_nonneg_left hω_pos.le
    (mul_pos (by norm_num) (mul_pos h1ω_half_pos hcard_pos)) (by nlinarith)).trans
    ((by field_simp [h1ω_half_pos.ne', hcard_pos.ne']; ring :
      ω / (2 * ((1 - (1 / 2 : ℝ) * ω) * d)) = ω * (1 - 1 / 2) / ((1 - 1 / 2 * ω) * d)).symm ▸
      Finset.le_inf' Finset.univ_nonempty μ fun sa _ ↦ hω_eq ▸ hμ_lb sa)
  have hF1 : 1 ≤ F := le_add_of_nonneg_left (pow_nonneg (mul_nonneg hγ.1.le
    (ratioMax_nonneg hcr.c_nonneg)) n)
  have hcase : μmin = 1 ∨ 2 ≤ d := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card (S × A)) with
        hc1 | hc2
    · left; have : Subsingleton (S × A) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      have sa0 := Classical.arbitrary (S × A)
      exact le_antisymm ((by simp [d, ← hc1] : d⁻¹ = 1) ▸ hμmin_ub)
        (Finset.le_inf' Finset.univ_nonempty μ fun sa _ ↦ Subsingleton.elim sa sa0 ▸
          ((Fintype.sum_subsingleton μ sa0).symm.trans hμ_prob.sum_eq_one).ge)
    · right; dsimp only [d]; exact_mod_cast hc2
  obtain ⟨p, hp2, hinv_2p, hstep_p, hvar_p⟩ :=
    vanillaIS_linfty_tune_p hω_pos hω_le hcard_ge1 hμmin_pos hμmin_ub hμmin_lb hF1 hcase
  have hp_pos : 0 < p := by linarith
  have hατ_p : α * (tauMix P πb α n : ℝ) ≤
      (1 / 2 : ℝ) * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2) := hα_step.trans hstep_p
  let a₁ := F / μmin ^ (1 / p)
  have hμ1_pos : 0 < μmin ^ (1 / p) := Real.rpow_pos_of_pos hμmin_pos _
  have hμ1_le1 : μmin ^ (1 / p) ≤ 1 := (Real.rpow_le_rpow hμmin_pos.le
    ((hμmin_le (Classical.arbitrary _)).trans (hμ_prob.le_one _)) (by positivity)).trans_eq
    (Real.one_rpow _)
  have ha₁_ge1 : 1 ≤ a₁ := (one_le_div hμ1_pos).mpr (hμ1_le1.trans hF1)
  have hμ_sq : (μmin ^ (1 / p)) ^ 2 = μmin ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμmin_pos.le]; congr 1; push_cast; ring
  have ha₁_step : α * (tauMix P πb α n : ℝ) ≤ (ω / 2) / (228 * p * (a₁ + 1) ^ 2) := by
    have hden : 228 * p * (a₁ + 1) ^ 2 ≤ 2052 * p * F ^ 2 / μmin ^ (2 / p) := by
      have ha₁2 : (a₁ + 1) ^ 2 ≤ 4 * F ^ 2 / μmin ^ (2 / p) :=
        (pow_le_pow_left₀ (by positivity) (by linarith : a₁ + 1 ≤ 2 * a₁) 2).trans_eq
          (by dsimp only [a₁]; rw [mul_pow, div_pow, hμ_sq]; ring)
      exact (mul_le_mul_of_nonneg_left ha₁2 (by positivity)).trans (by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg F])
          (Real.rpow_nonneg hμmin_pos.le _))
    exact hατ_p.trans ((le_of_eq (by rw [div_div_eq_mul_div]; ring)).trans
      (div_le_div_of_nonneg_left (by linarith) (by positivity) hden))
  have hατa₁ : α * (tauMix P πb α n : ℝ) * a₁ ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_right hατ_p (by positivity : 0 ≤ a₁)
    have h2 : (1 / 2 : ℝ) * μmin ^ (2 / p) * ω / (2052 * p * F ^ 2) * a₁ =
        μmin ^ (1 / p) * ω / (4104 * p * F) := by
      dsimp only [a₁]; rw [← hμ_sq]; field_simp [hμ1_pos.ne', show F ≠ 0 by linarith, hp_pos.ne']
      ring
    rw [h2] at h1
    exact h1.trans (div_le_div₀ (by positivity) ((mul_le_of_le_one_left hω_pos.le hμ1_le1).trans
      hω_le) (by norm_num) (by nlinarith [mul_le_mul_of_nonneg_left hF1 (by linarith :
        0 ≤ 4104 * p)]))
  have hpow2 : (1 + α * a₁) ^ tauMix P πb α n ≤ 2 :=
    (pow_le_pow_left₀ (by positivity) (add_comm 1 (α * a₁) ▸ Real.add_one_le_exp (α * a₁))
      _).trans ((by rw [← Real.exp_nat_mul] : (Real.exp (α * a₁)) ^ tauMix P πb α n =
        Real.exp ((tauMix P πb α n : ℝ) * (α * a₁))).trans_le
        ((Real.exp_le_exp.mpr (by linarith [show (tauMix P πb α n : ℝ) * (α * a₁) =
          α * (tauMix P πb α n : ℝ) * a₁ by ring])).trans exp_half_le_two_b))
  have hq0 : 0 ≤ 1 - ω * α / 2 := by
    have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) :=
      log_two_ge_half_b.trans (Real.log_le_log (by norm_num)
        ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
    have hτ1 : (1 : ℝ) ≤ tauMix P πb α n := by exact_mod_cast one_le_tauMix P πb α n
    have hden1 : 1 ≤ 32832 * Real.log (2 * d / ω) * F ^ 2 := by
      nlinarith only [hlog_ge, one_le_pow₀ (n := 2) hF1]
    have hα1 : α ≤ 1 := (le_mul_of_one_le_right hα_pos.le hτ1).trans (hα_step.trans
      ((div_le_one (by positivity)).mpr (by nlinarith only [hω_pos, hω_le, hden1])))
    nlinarith only [hα_pos, hα1, hω_pos, hω_le]
  have hFix : expectedSAOp (windowStationary P πb n) (saUpdateOp R ρ ρ γ n)
      (valueFunction P R π γ) = valueFunction P R π γ := by
    rw [expectedSAOp_def, sum_windowStationary_smul_saUpdateOp hP R hπb hErg ρ ρ γ n,
      ← hω_all.2.2.2.2]
    exact asyncGenBellmanOp_bellmanTargetFixedPoint hP R hπb ρ hcr.rho_nonneg hγ.1.le hD n
  refine ⟨μ, hμ_prob, μmin, hμmin_pos, hμmin_le, p, hp2, hinv_2p, hvar_p, hατ_p,
    by positivity, ha₁_step, hpow2, hατa₁, ⟨by nlinarith only [hω_pos, hω_le],
    by nlinarith only [hω_pos]⟩, hq0, hFix, fun Q₁ Q₂ ↦ ?_⟩
  rw [expectedSAOp_def, expectedSAOp_def,
    sum_windowStationary_smul_saUpdateOp hP R hπb hErg ρ ρ γ n,
    sum_windowStationary_smul_saUpdateOp hP R hπb hErg ρ ρ γ n]
  have hC := hcontr p (by linarith) Q₁ Q₂
  change weightedLpNorm μ (asyncGenBellmanOp P R πb ρ ρ γ n Q₁ -
      asyncGenBellmanOp P R πb ρ ρ γ n Q₂) (ENNReal.ofReal p) ≤
    (1 - 1 / 2 * omegaModulus P πb ρ ρ γ n) * weightedLpNorm μ (Q₁ - Q₂) (ENNReal.ofReal p) at hC
  rw [hω_eq] at hC; exact hC.trans_eq (by dsimp only [ω]; ring)

private lemma vanillaIS_var_bd {K C₀ C d ω F R μmin p α τ : ℝ} (hK₀ : 0 ≤ K)
    (hKM : 2 * K ≤ C₀ * 228) (hω : 0 < ω) (hμmin : 0 < μmin) (hp : 0 < p)
    (hvar : 228 * p / μmin ^ (4 / p) ≤ 912 * Real.exp 1 * Real.log (2 * d / ω))
    (hα : 0 ≤ α) (hτ : 0 ≤ τ) (hR : C ^ 2 ≤ (F ^ 2 / μmin ^ (2 / p)) * R ^ 2) :
    (1 / μmin ^ (2 / p)) * (K * p * C ^ 2 / (1 - (1 - ω / 2))) * α * τ ≤
      (C₀ * 912) * Real.exp 1 * R ^ 2 * (F ^ 2 * Real.log (2 * d / ω) / ω) * α * τ := by
  have hμ_add : μmin ^ (2 / p) * μmin ^ (2 / p) = μmin ^ (4 / p) := by
    rw [← Real.rpow_add hμmin, show 2 / p + 2 / p = 4 / p by ring]
  have hlog_nn : 0 ≤ Real.log (2 * d / ω) := nonneg_of_mul_nonneg_right
    (hvar.trans' (div_nonneg (mul_nonneg (by norm_num) hp.le) (Real.rpow_nonneg hμmin.le _)))
    (by positivity)
  have hC0 : 0 ≤ C₀ := by linarith only [hK₀, hKM]
  have hK' : 2 * K * p / μmin ^ (4 / p) ≤ C₀ * (912 * Real.exp 1 * Real.log (2 * d / ω)) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hKM hp.le)
      (Real.rpow_nonneg hμmin.le _)).trans ((by ring : C₀ * 228 * p / μmin ^ (4 / p) =
      C₀ * (228 * p / μmin ^ (4 / p))).symm ▸ mul_le_mul_of_nonneg_left hvar hC0)
  calc (1 / μmin ^ (2 / p)) * (K * p * C ^ 2 / (1 - (1 - ω / 2))) * α * τ
      ≤ (1 / μmin ^ (2 / p)) * (K * p * ((F ^ 2 / μmin ^ (2 / p)) * R ^ 2) /
          (1 - (1 - ω / 2))) * α * τ := by gcongr; linarith only [hω]
    _ = (2 * K * p / μmin ^ (4 / p)) * (R ^ 2 * (F ^ 2 / ω)) * α * τ := by
        rw [show 1 - (1 - ω / 2) = ω / 2 by ring, ← hμ_add]
        field_simp [hω.ne', (Real.rpow_pos_of_pos hμmin (2 / p)).ne']
    _ ≤ (C₀ * (912 * Real.exp 1 * Real.log (2 * d / ω))) *
          (R ^ 2 * (F ^ 2 / ω)) * α * τ := by gcongr
    _ = _ := by ring

end SetupHelpers

/-! ### 2. Finite-Sample $\ell_\infty$ MSE Bounds for Vanilla IS (`co:VanillaIS`) -/

section MSEBounds

/-- Exact `thm:main` constant specialization of `co:VanillaIS` when `2 ≤ γ * rmax`
(`appendix.tex:391-399`, `main.tex:207-212`). -/
theorem vanillaIS_linfty_sq_bound_of_ge_two {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {SA : ℕ → Ω → S × A}
    (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    (hge2 : 2 ≤ γ * ratioMax (vanillaISC π πb)) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤
      (1 / 32832 : ℝ) * (kSAMin P πb * (1 - γ ^ n)) /
        (Real.log (2 * (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ ^ n))) *
          ((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    let ω := kSAMin P πb * (1 - γ ^ n)
    ∫ ξ, ‖offPolicyTDAlg R (vanillaISC π πb) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - valueFunction P R π γ‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - valueFunction P R π γ‖ + ‖Q₀‖ + 1) ^ 2 *
          (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖valueFunction P R π γ‖ + 1) ^ 2 *
          (((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2 *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
          α * (tauMix P πb α n : ℝ) := by
  let ρ := vanillaISC π πb; let ω := kSAMin P πb * (1 - γ ^ n)
  let F := (γ * ratioMax ρ) ^ n + 1; let QStar := valueFunction P R π γ
  obtain ⟨μ, hμ_prob, μmin, hμmin_pos, hμmin_le, p, hp2, hinv_2p, hvar_p, _,
    ha₁_nn, ha₁_step, _, _, hIco, hq0, hFix, hContr⟩ :=
    vanillaIS_setup hP R hπ hπb hErg hγ hn hα_pos hα_step
  have hω_all := vanillaIS_omegaModulus_eq P R hπ hErg.pi_pos hγ n
  have hω_pos : 0 < ω := by
    dsimp only [ω]; rw [← hω_all.2.2.2.1]
    exact omegaModulus_pos hP hπb hErg (isImportanceRatios_vanillaISC hπ.nonneg hπb.nonneg)
      hγ.1.le (by rw [hω_all.2.1, mul_one]; exact hγ.2) hn
  have hρ_nn : ∀ s a, 0 ≤ ρ s a := fun s a ↦ by
    dsimp only [ρ]; rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a)
  have hb₁ : fSum n (γ * ratioMax ρ) ≤ F := fSum_le_pow_add_one_of_ge_two n hge2
  have hF_nn : 0 ≤ F := add_nonneg (pow_nonneg (mul_nonneg hγ.1.le (ratioMax_nonneg hρ_nn)) n)
    zero_le_one
  have hinv_p : 1 ≤ 1 / μmin ^ (1 / p) := (one_le_div (Real.rpow_pos_of_pos hμmin_pos (1 / p))).mpr
    ((Real.rpow_le_rpow hμmin_pos.le ((hμmin_le (Classical.arbitrary _)).trans (hμ_prob.le_one _))
      (by positivity : 0 ≤ 1 / p)).trans_eq (Real.one_rpow (1 / p)))
  have ha₁_geF : F ≤ F / μmin ^ (1 / p) := (mul_one F).symm.trans_le
    ((mul_le_mul_of_nonneg_left hinv_p hF_nn).trans_eq (mul_one_div F _))
  have hb₁_nn : 0 ≤ fSum n (γ * ratioMax ρ) :=
    fSum_nonneg n (mul_nonneg hγ.1.le (ratioMax_nonneg hρ_nn))
  have hsharp := saIter_weightedLp_sq_bound_with_lag_sharp (isStochasticMatrix_windowChainMatrix
    hP hπb n) (isMarkovChain_windowProcess hP hπb hSA n) (isProbDist_windowStationary hP hπb hErg n)
    (fun sa ↦ lt_of_lt_of_le hμmin_pos (hμmin_le sa)) hp2 (one_le_tauMix P πb α n)
    hIco ha₁_nn hb₁_nn (saUpdateOp_vanillaIS_weightedLp_lipschitz_ratioMax R
      hπ hπb.nonneg hγ.1.le n hμ_prob hμmin_pos hμmin_le (by linarith))
    (saUpdateOp_zero_weightedLp_le_ratioMax hR ρ hγ.1.le n hμ_prob (by linarith) hρ_nn)
    hFix hContr (windowChainMatrix_maxTvDist_tauMix_le hP hπb hErg hα_pos n) hα_pos
    (by rw [show 1 - (1 - ω / 2) = ω / 2 by ring]; exact ha₁_step) Q₀ hk
  have hL2 := (vanillaIS_integral_sq_norm_le_div_weightedLpNorm hP R hπb hSA ρ ρ γ n α hμ_prob
    hμmin_pos hμmin_le hp2 Q₀ QStar k).trans (mul_le_mul_of_nonneg_left hsharp (by positivity))
  have hb₁_div : fSum n (γ * ratioMax ρ) / (F / μmin ^ (1 / p) + 1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hb₁.trans (ha₁_geF.trans (by linarith only [])))
  have h1 : (1 / μmin ^ (2 / p)) * (weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
      weightedLpNorm μ Q₀ (ENNReal.ofReal p) + fSum n (γ * ratioMax ρ) / (F / μmin ^ (1 / p) + 1))
      ^ 2 ≤ 2 * (‖Q₀ - QStar‖ + ‖Q₀‖ + 1) ^ 2 := by
    have hnorm : weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
        weightedLpNorm μ Q₀ (ENNReal.ofReal p) + fSum n (γ * ratioMax ρ) / (F / μmin ^ (1 / p) + 1)
        ≤ ‖Q₀ - QStar‖ + ‖Q₀‖ + 1 := by
      have hp1 : (1 : ℝ) ≤ p := by linarith only [hp2]
      linarith [vanillaIS_weightedLpNorm_le_pi_norm hμ_prob hp1 (Q₀ - QStar),
        vanillaIS_weightedLpNorm_le_pi_norm hμ_prob hp1 Q₀]
    exact mul_le_mul hinv_2p (pow_le_pow_left₀ (add_nonneg (add_nonneg
      (weightedLpNorm_nonneg hμ_prob.nonneg _ _) (weightedLpNorm_nonneg hμ_prob.nonneg _ _))
      (div_nonneg hb₁_nn (by positivity))) hnorm 2) (sq_nonneg _) zero_le_two
  have hres_nn : 0 ≤ (F / μmin ^ (1 / p) + 1) * weightedLpNorm μ QStar (ENNReal.ofReal p) +
      fSum n (γ * ratioMax ρ) := add_nonneg (mul_nonneg (by positivity)
    (weightedLpNorm_nonneg hμ_prob.nonneg _ _)) hb₁_nn
  have hres_sq : ((F / μmin ^ (1 / p) + 1) * weightedLpNorm μ QStar (ENNReal.ofReal p) +
      fSum n (γ * ratioMax ρ)) ^ 2 ≤ (F ^ 2 / μmin ^ (2 / p)) * (3 * ‖QStar‖ + 1) ^ 2 := by
    have hQ := vanillaIS_weightedLpNorm_le_pi_norm hμ_prob (by linarith only [hp2] : (1 : ℝ) ≤ p)
      QStar
    have h1a : 1 ≤ F / μmin ^ (1 / p) := (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (pow_nonneg (mul_nonneg hγ.1.le (ratioMax_nonneg hρ_nn)) n))
      hinv_p).trans_eq (mul_one_div F _)
    have hm := mul_le_mul (by linarith only [h1a] : F / μmin ^ (1 / p) + 1 ≤
      2 * (F / μmin ^ (1 / p))) hQ (weightedLpNorm_nonneg hμ_prob.nonneg _ _) (by positivity)
    have hnon : 0 ≤ (F / μmin ^ (1 / p)) * ‖QStar‖ := mul_nonneg (by positivity) (norm_nonneg _)
    have hres : (F / μmin ^ (1 / p) + 1) * weightedLpNorm μ QStar (ENNReal.ofReal p) +
        fSum n (γ * ratioMax ρ) ≤ (F / μmin ^ (1 / p)) * (3 * ‖QStar‖ + 1) := by
      linarith only [hm, hb₁, ha₁_geF, hnon]
    have hμ_sq : (μmin ^ (1 / p)) ^ 2 = μmin ^ (2 / p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμmin_pos.le]; congr 1; push_cast; ring
    exact (pow_le_pow_left₀ hres_nn hres 2).trans_eq (by rw [mul_pow, div_pow, hμ_sq])
  have h2 := vanillaIS_var_bd (C₀ := 1) (τ := (tauMix P πb α n : ℝ)) (by norm_num : (0 : ℝ) ≤ 18)
    (by norm_num) hω_pos hμmin_pos (by linarith) hvar_p hα_pos.le (Nat.cast_nonneg _) hres_sq
  rw [show 1 - (1 - (1 - ω / 2)) * α = 1 - ω * α / 2 by ring, mul_add] at hL2
  simp only [← mul_assoc] at hL2; dsimp only [ρ, ω, F, QStar] at hL2 h1 h2 ⊢
  exact hL2.trans (add_le_add (mul_le_mul_of_nonneg_right h1
    (pow_nonneg hq0 (k - tauMix P πb α n))) (h2.trans_eq (by ring)))

/-- **Theorem**: finite-sample $\ell_\infty$ MSE bound for Vanilla IS
holding for ALL $\gamma \in (0, 1)$ (including $\gamma r_{\max} < 2$ and on-policy $\pi = \pi_b$)
with overloaded $\zeta_1, \zeta_2$ depending on $(1 - \gamma)^{-1}$ (`main.tex:202, 207-212`). -/
theorem vanillaIS_linfty_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {SA : ℕ → Ω → S × A}
    (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤
      (1 / 32832 : ℝ) * (kSAMin P πb * (1 - γ ^ n)) /
        (Real.log (2 * (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ ^ n))) *
          ((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    let ω := kSAMin P πb * (1 - γ ^ n)
    ∫ ξ, ‖offPolicyTDAlg R (vanillaISC π πb) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - valueFunction P R π γ‖ ^ 2 ∂Prob ≤
      2 * (2 * ‖Q₀ - valueFunction P R π γ‖ + ‖valueFunction P R π γ‖ + (1 - γ)⁻¹ + 1) ^ 2 *
          (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        1824 * Real.exp 1 * (2 * ‖valueFunction P R π γ‖ + 4 * (1 - γ)⁻¹) ^ 2 *
          (((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2 *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
          α * (tauMix P πb α n : ℝ) := by
  let ρ := vanillaISC π πb; let ω := kSAMin P πb * (1 - γ ^ n)
  let F := (γ * ratioMax ρ) ^ n + 1; let QStar := valueFunction P R π γ
  obtain ⟨μ, hμ_prob, μmin, hμmin_pos, hμmin_le, p, hp2, hinv_2p, hvar_p, _,
    ha₁_nn, ha₁_step, hpow2, hατa₁, hIco, hq0, hFix, hContr⟩ :=
    vanillaIS_setup hP R hπ hπb hErg hγ hn hα_pos hα_step
  have hω_all := vanillaIS_omegaModulus_eq P R hπ hErg.pi_pos hγ n
  have hω_pos : 0 < ω := by
    dsimp only [ω]; rw [← hω_all.2.2.2.1]
    exact omegaModulus_pos hP hπb hErg (isImportanceRatios_vanillaISC hπ.nonneg hπb.nonneg)
      hγ.1.le (by rw [hω_all.2.1, mul_one]; exact hγ.2) hn
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  let a₁ := F / μmin ^ (1 / p); let rBound := a₁ * (2 * ‖QStar‖ + 4 / (1 - γ))
  have hrBound_nn : 0 ≤ rBound := mul_nonneg ha₁_nn (by positivity)
  have hgen := saIter_weightedLp_sq_bound_general_full
    (isStochasticMatrix_windowChainMatrix hP hπb n) (isMarkovChain_windowProcess hP hπb hSA n)
    (isProbDist_windowStationary hP hπb hErg n) (fun sa ↦ lt_of_lt_of_le hμmin_pos (hμmin_le sa))
    hp2 (one_le_tauMix P πb α n) hIco ha₁_nn hrBound_nn (by linarith) le_rfl
    (saUpdateOp_vanillaIS_weightedLp_lipschitz_ratioMax R hπ hπb.nonneg hγ.1.le n hμ_prob
      hμmin_pos hμmin_le (by linarith))
    (fun j ↦ vanillaIS_resL2 hP hR hπ hπb hErg.pi_pos hSA hγ n hμ_prob hμmin_pos hμmin_le
      (by linarith) QStar j)
    hFix hContr (fun y₀ x ↦ vanillaIS_hMix hP hR hπ hπb hErg.pi_pos hErg hγ n hμ_prob
      hμmin_pos hμmin_le (by linarith) hα_pos QStar y₀ x)
    hα_pos (by rw [show 1 - (1 - ω / 2) = ω / 2 by ring]; exact ha₁_step) Q₀ hk
  have hL2 := (vanillaIS_integral_sq_norm_le_div_weightedLpNorm hP R hπb hSA ρ ρ γ n α hμ_prob
    hμmin_pos hμmin_le hp2 Q₀ QStar k).trans (mul_le_mul_of_nonneg_left hgen (by positivity))
  have h1 : (1 / μmin ^ (2 / p)) * ((1 + α * a₁) ^ tauMix P πb α n *
      weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
      2 * α * (tauMix P πb α n : ℝ) * rBound) ^ 2 ≤
      2 * (2 * ‖Q₀ - QStar‖ + ‖QStar‖ + (1 - γ)⁻¹ + 1) ^ 2 := by
    have h2rB : 2 * α * (tauMix P πb α n : ℝ) * rBound ≤ ‖QStar‖ + (1 - γ)⁻¹ + 1 := by
      have h1 := mul_le_mul_of_nonneg_left hατa₁
        (by positivity : 0 ≤ 2 * (2 * ‖QStar‖ + 4 / (1 - γ)))
      have hlin : 2 * (2 * ‖QStar‖ + 4 / (1 - γ)) * (1 / 8) =
          (1 / 2 : ℝ) * ‖QStar‖ + (1 - γ)⁻¹ := by rw [← one_div]; ring
      have hr : 2 * α * (tauMix P πb α n : ℝ) * rBound =
          2 * (2 * ‖QStar‖ + 4 / (1 - γ)) * (α * (tauMix P πb α n : ℝ) * a₁) := by
        dsimp only [rBound]; ring
      linarith only [h1, hlin, norm_nonneg QStar, hr]
    have hpow_n := mul_le_mul hpow2 (vanillaIS_weightedLpNorm_le_pi_norm hμ_prob (by linarith)
      (Q₀ - QStar)) (weightedLpNorm_nonneg hμ_prob.nonneg (Q₀ - QStar) (ENNReal.ofReal p))
      zero_le_two
    have hlin : (1 + α * a₁) ^ tauMix P πb α n * weightedLpNorm μ (Q₀ - QStar) (ENNReal.ofReal p) +
        2 * α * (tauMix P πb α n : ℝ) * rBound ≤ 2 * ‖Q₀ - QStar‖ + ‖QStar‖ + (1 - γ)⁻¹ + 1 := by
      linarith only [hpow_n, h2rB]
    exact mul_le_mul hinv_2p (pow_le_pow_left₀ (add_nonneg (mul_nonneg
      (pow_nonneg (by positivity) _) (weightedLpNorm_nonneg hμ_prob.nonneg _ _))
      (by positivity)) hlin 2) (sq_nonneg _) zero_le_two
  have hμ_sq : (μmin ^ (1 / p)) ^ 2 = μmin ^ (2 / p) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hμmin_pos.le]; congr 1; push_cast; ring
  have hrB_sq : rBound ^ 2 ≤ (F ^ 2 / μmin ^ (2 / p)) * (2 * ‖QStar‖ + 4 * (1 - γ)⁻¹) ^ 2 := by
    dsimp only [rBound, a₁]
    rw [mul_pow, div_pow, hμ_sq, show 4 / (1 - γ) = 4 * (1 - γ)⁻¹ from div_eq_mul_inv _ _]
  have h2 := vanillaIS_var_bd (C₀ := 2) (τ := (tauMix P πb α n : ℝ)) (by norm_num : (0 : ℝ) ≤ 228)
    (by norm_num) hω_pos hμmin_pos (by linarith) hvar_p hα_pos.le (Nat.cast_nonneg _) hrB_sq
  rw [show 1 - (1 - (1 - ω / 2)) * α = 1 - ω * α / 2 by ring, mul_add] at hL2
  simp only [← mul_assoc] at hL2; dsimp only [ρ, ω, F, QStar] at hL2 h1 h2 ⊢
  exact hL2.trans (add_le_add (mul_le_mul_of_nonneg_right h1
    (pow_nonneg hq0 (k - tauMix P πb α n))) (h2.trans_eq (by ring)))

end MSEBounds

/-! ### 3. Vanilla IS Sample Complexity (`co:VanillaIS`) and On-Policy Specialization -/

section SampleComplexityBounds

private lemma vanillaIS_sc_B_mse {ω d F D₁ ε QDiffNorm QStarNorm α τ_r : ℝ} {m : ℕ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ 1) (hd1 : 1 ≤ d) (hF1 : 1 ≤ F) (hD1 : 1 ≤ D₁)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (_ : 0 ≤ QDiffNorm) (hQStar : 0 ≤ QStarNorm)
    (hQStar_le : QStarNorm ≤ D₁) (hα_pos : 0 < α) (hτ1 : 1 ≤ τ_r)
    (hατ : α * τ_r ≤ ε ^ 2 * ω / (131328 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2))
    (hm_ge : (2 / (ω * α)) *
      Real.log (2 * (2 * (2 * QDiffNorm + QStarNorm + D₁ + 1) ^ 2) / ε ^ 2) ≤ m) :
    let B := ε ^ 2 * ω / (131328 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2)
    (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) ∧ 0 < B ∧ B ≤ 1 / 2 ∧
      B ≤ (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2) ∧
      2 * (2 * QDiffNorm + QStarNorm + D₁ + 1) ^ 2 * (1 - ω * α / 2) ^ m +
        1824 * Real.exp 1 * (2 * QStarNorm + 4 * D₁) ^ 2 * (F ^ 2 * Real.log (2 * d / ω) / ω) *
          α * τ_r ≤ ε ^ 2 := by
  intro B
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) := log_two_ge_half_b.trans
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have hlog_dω : 0 < Real.log (2 * d / ω) := by linarith only [hlog_ge]
  have hF_sq : 1 ≤ F ^ 2 := one_le_pow₀ hF1; have hD_sq : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD1
  have hε_sq : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have hB_half : B ≤ 1 / 2 := by
    have h1 : 1 ≤ Real.exp 1 * Real.log (2 * d / ω) := by
      nlinarith only [Real.add_one_lt_exp (one_ne_zero (α := ℝ)), hlog_ge]
    have hden : 131328 ≤ 131328 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 := by
      nlinarith [one_le_mul_of_one_le_of_one_le h1 (one_le_mul_of_one_le_of_one_le hD_sq hF_sq)]
    exact div_le_div₀ zero_le_one (by nlinarith) (by norm_num) (by linarith only [hden])
  have hB_step : B ≤ (1 / 32832 : ℝ) * ω / (Real.log (2 * d / ω) * F ^ 2) := by
    have hε4 : ε ^ 2 ≤ 4 * Real.exp 1 * D₁ ^ 2 := by
      nlinarith only [hε_sq, hD_sq, Real.add_one_lt_exp (one_ne_zero (α := ℝ))]
    refine (show B = (ε ^ 2 * ω) / ((4 * Real.exp 1 * D₁ ^ 2) *
      (32832 * Real.log (2 * d / ω) * F ^ 2)) by dsimp only [B]; ring) ▸
      ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hε4 hω_pos.le)
        (by positivity)).trans_eq ?_)
    rw [mul_div_mul_left _ _ (by positivity : 4 * Real.exp 1 * D₁ ^ 2 ≠ 0)]; ring
  let ζ₁ := 2 * (2 * QDiffNorm + QStarNorm + D₁ + 1) ^ 2
  let ζ₂ := 1824 * Real.exp 1 * (2 * QStarNorm + 4 * D₁) ^ 2
  have hζ₁_ge2 : 2 ≤ ζ₁ := by dsimp only [ζ₁]; nlinarith
  have hα_half : α ≤ 1 / 2 := (le_mul_of_one_le_right hα_pos.le hτ1).trans (hατ.trans hB_half)
  have hq0 : 0 ≤ 1 - ω * α / 2 := by nlinarith only [hω_pos, hω_le, hα_pos, hα_half]
  have hbias : ζ₁ * (1 - ω * α / 2) ^ m ≤ ε ^ 2 / 2 := by
    have hpow := (pow_le_pow_left₀ hq0 (by linarith [Real.add_one_le_exp (-(ω * α / 2))] :
      1 - ω * α / 2 ≤ Real.exp (-(ω * α / 2))) m).trans_eq (by rw [← Real.exp_nat_mul])
    have hm_mul : Real.log (2 * ζ₁ / ε ^ 2) ≤ (m : ℝ) * (ω * α / 2) :=
      (le_of_eq (by dsimp only [ζ₁]; field_simp [(mul_pos hω_pos hα_pos).ne'])).trans
        (mul_le_mul_of_nonneg_right hm_ge (by positivity))
    have hexp := Real.exp_le_exp.mpr (by linarith : (m : ℝ) * -(ω * α / 2) ≤
      -Real.log (2 * ζ₁ / ε ^ 2))
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at hexp
    exact (mul_le_mul_of_nonneg_left (hpow.trans hexp) (by positivity)).trans_eq
      (by field_simp [show ζ₁ ≠ 0 by linarith])
  have hvar : ζ₂ * (F ^ 2 * Real.log (2 * d / ω) / ω) * α * τ_r ≤ ε ^ 2 / 2 := by
    have hζ₂ : ζ₂ ≤ 65664 * Real.exp 1 * D₁ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (by linarith : 2 * QStarNorm + 4 * D₁ ≤ 6 * D₁) 2) (by positivity)).trans_eq (by ring)
    have hpos : 0 < Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 := by positivity
    calc ζ₂ * (F ^ 2 * Real.log (2 * d / ω) / ω) * α * τ_r
        = (ζ₂ * (F ^ 2 * Real.log (2 * d / ω) / ω)) * (α * τ_r) := by ring
      _ ≤ (65664 * Real.exp 1 * D₁ ^ 2 * (F ^ 2 * Real.log (2 * d / ω) / ω)) * B :=
          mul_le_mul (mul_le_mul_of_nonneg_right hζ₂ (by positivity)) hατ
            (mul_nonneg hα_pos.le (by linarith)) (by positivity)
      _ = ε ^ 2 / 2 := by dsimp only [B]; field_simp [hω_pos.ne', hpos.ne']; ring
  exact ⟨hlog_ge, hB_pos, hB_half, hB_step, by linarith only [hbias, hvar]⟩

private lemma vanillaIS_sc_count {ω d F D₁ L n_r ε Q₀Norm ζ₁ α τ_r B : ℝ} {m : ℕ}
    (hω_pos : 0 < ω) (hω_le : ω ≤ 1) (hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω))
    (hF1 : 1 ≤ F) (hD1 : 1 ≤ D₁) (hL_pos : 0 < L) (hn1 : 1 ≤ n_r)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hQ₀ : 0 ≤ Q₀Norm) (hζ₁_ge2 : 2 ≤ ζ₁)
    (hζ₁_ub : 2 * ζ₁ ≤ 100 * (Q₀Norm + 1) ^ 2 * D₁ ^ 2)
    (hB_eq : B = ε ^ 2 * ω / (131328 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2))
    (hB_half : B ≤ 1 / 2)
    (hα_eq : α = (B / ((L + 2) * n_r)) / (2 * Real.log (1 / (B / ((L + 2) * n_r))) + 2))
    (hτ_bound : τ_r ≤ (L + 2) * n_r * (2 * Real.log (1 / (B / ((L + 2) * n_r))) + 2))
    (hm_lt : (m : ℝ) < (2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2) + 1) :
    τ_r + (m : ℝ) + n_r ≤ 2101256 * (L + 2) * Real.log (2 * d / ω) *
      (Real.log (525312 * (L + 2) * n_r * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 / ω) + 2) *
      (Real.log (100 * (Q₀Norm + 1) ^ 2 * D₁ ^ 2) + 2) * ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) *
      (D₁ ^ 2 * F ^ 2 / ω ^ 2) * n_r := by
  let B₀ := B / ((L + 2) * n_r); let V := 100 * (Q₀Norm + 1) ^ 2 * D₁ ^ 2
  let U := 131328 * Real.exp 1 * (L + 2) * n_r * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 / ω
  let U_c := 525312 * (L + 2) * n_r * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2 / ω
  let T := ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (D₁ ^ 2 * F ^ 2 / ω ^ 2)
  let X := (L + 2) * Real.log (2 * d / ω) * (Real.log U_c + 2) * (Real.log V + 2) * T * n_r
  have hlog_dω : 0 < Real.log (2 * d / ω) := by linarith only [hlog_ge]
  have hF_sq : 1 ≤ F ^ 2 := one_le_pow₀ hF1; have hD_sq : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD1
  have hε_sq : ε ^ 2 ≤ 1 := pow_le_one₀ hε_pos.le hε_le1
  have hB_pos : 0 < B := by rw [hB_eq]; positivity
  have hLn_ge2 : 2 ≤ (L + 2) * n_r := (by linarith : 2 ≤ L + 2).trans
    (le_mul_of_one_le_right (by positivity) hn1)
  have hB₀_pos : 0 < B₀ := div_pos hB_pos (by positivity)
  have hB₀_lt1 : B₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hB_half, hLn_ge2])
  have hU_ge : Real.exp 1 ≤ U := (mul_one (Real.exp 1)).symm.trans_le
    ((mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith only [hLn_ge2] : 1 ≤ (L + 2) * n_r)
        (by linarith only [hlog_ge] : 1 ≤ 131328 * Real.log (2 * d / ω)))
      (one_le_mul_of_one_le_of_one_le hD_sq hF_sq)) ((one_le_div hω_pos).mpr hω_le))
      (Real.exp_pos 1).le).trans_eq (by dsimp only [U]; ring))
  have hlogU_ge1 : 1 ≤ Real.log U := (Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hU_ge
  have hlogU_le : Real.log U ≤ Real.log U_c := Real.log_le_log (by positivity)
    (by dsimp only [U, U_c]; gcongr; nlinarith only [exp_one_le_four_b])
  have hlogUc2 : 0 ≤ Real.log U_c + 2 := by linarith only [hlogU_ge1, hlogU_le]
  have hlog_ε_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε_pos).mpr hε_le1)
  have hinv_B₀ : 1 / B₀ = U / ε ^ 2 := by
    dsimp only [B₀]; rw [hB_eq]; dsimp only [U]
    field_simp [hω_pos.ne', hε_pos.ne', hlog_dω.ne', hLn_ge2]
  have hy_bd : 2 * Real.log (1 / B₀) + 2 ≤ 2 * (Real.log U_c + 2) * (Real.log (1 / ε) + 1) := by
    have hy : Real.log (1 / B₀) = Real.log U + 2 * Real.log (1 / ε) := by
      rw [hinv_B₀, Real.log_div (by positivity) (pow_ne_zero 2 hε_pos.ne'), Real.log_pow,
        one_div, Real.log_inv]; ring
    exact (by rw [hy]; nlinarith only [hlogU_ge1, hlog_ε_nn] :
      2 * Real.log (1 / B₀) + 2 ≤ 2 * (Real.log U + 2) * (Real.log (1 / ε) + 1)).trans (by gcongr)
  have hV_ge : 100 ≤ V := by
    dsimp only [V]
    nlinarith [one_le_pow₀ (n := 2) (by linarith only [hQ₀] : 1 ≤ Q₀Norm + 1), hD_sq]
  have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (by linarith only [hV_ge])
  have hlogζ_pos : 0 < Real.log (2 * ζ₁ / ε ^ 2) :=
    Real.log_pos ((one_lt_div (sq_pos_of_pos hε_pos)).mpr (by nlinarith only [hζ₁_ge2, hε_sq]))
  have hlogζ_bd : Real.log (2 * ζ₁ / ε ^ 2) ≤ (Real.log V + 2) * (Real.log (1 / ε) + 1) := by
    have hle := Real.log_le_log (div_pos (by linarith) (sq_pos_of_pos hε_pos))
      (div_le_div_of_nonneg_right (by dsimp only [V]; linarith only [hζ₁_ub] : 2 * ζ₁ ≤ V)
        (sq_nonneg ε))
    rw [Real.log_div (by positivity : V ≠ 0) (pow_ne_zero 2 hε_pos.ne'), Real.log_pow,
      Nat.cast_ofNat] at hle
    rw [one_div, Real.log_inv]
    nlinarith only [hle, hlogV_nn, hlog_ε_nn.trans_eq (by rw [one_div, Real.log_inv])]
  have hmain : (2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2) ≤ 2101248 * X := by
    have h2ωα : 2 / (ω * α) ≤ 525312 * Real.exp 1 * (L + 2) * Real.log (2 * d / ω) *
        (Real.log U_c + 2) * ((Real.log (1 / ε) + 1) / ε ^ 2) * (D₁ ^ 2 * F ^ 2 / ω ^ 2) *
        n_r := by
      rw [hα_eq, show 2 / (ω * (B₀ / (2 * Real.log (1 / B₀) + 2))) =
        (2 * Real.log (1 / B₀) + 2) * (2 * (U / ε ^ 2) / ω) by
        rw [← hinv_B₀]; field_simp [hω_pos.ne', hB₀_pos.ne']]
      exact (mul_le_mul_of_nonneg_right hy_bd (by dsimp only [U]; positivity)).trans_eq
        (by dsimp only [U]; ring)
    have hprod : (2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2) ≤
        (525312 * Real.exp 1) * X := (mul_le_mul h2ωα hlogζ_bd hlogζ_pos.le
      (by dsimp only [U_c]; positivity)).trans_eq (by dsimp only [X, T]; ring)
    exact hprod.trans (mul_le_mul_of_nonneg_right (by nlinarith only [exp_one_le_four_b])
      (by dsimp only [X, T]; positivity))
  have hτn : τ_r + n_r + 1 ≤ 8 * X := by
    change τ_r ≤ (L + 2) * n_r * (2 * Real.log (1 / B₀) + 2) at hτ_bound
    have hnr1 : n_r + 1 ≤ (L + 2) * n_r * (2 * Real.log (1 / B₀) + 2) :=
      (by nlinarith only [hn1, hL_pos] : n_r + 1 ≤ (L + 2) * n_r).trans (le_mul_of_one_le_right
        (by positivity) (by linarith only [Real.log_pos ((one_lt_div hB₀_pos).mpr hB₀_lt1)]))
    have h1 : τ_r + n_r + 1 ≤ 4 * (L + 2) * (Real.log U_c + 2) * (Real.log (1 / ε) + 1) * n_r :=
      (by linarith only [hτ_bound, hnr1] :
        τ_r + n_r + 1 ≤ 2 * ((L + 2) * n_r * (2 * Real.log (1 / B₀) + 2))).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_bd (by positivity))
          zero_le_two).trans_eq (by ring))
    have hDFω1 : 1 ≤ D₁ ^ 2 * F ^ 2 / ω ^ 2 := (one_le_div (sq_pos_of_pos hω_pos)).mpr
      ((pow_le_one₀ hω_pos.le hω_le).trans (one_le_mul_of_one_le_of_one_le hD_sq hF_sq))
    have h2 : 1 ≤ 2 * Real.log (2 * d / ω) * (Real.log V + 2) *
        ((Real.log (1 / ε) + 1) / ε ^ 2) * (D₁ ^ 2 * F ^ 2 / ω ^ 2) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith only [hlog_ge]) (by linarith only [hlogV_nn]))
        ((one_le_div (sq_pos_of_pos hε_pos)).mpr (hε_sq.trans (by linarith only [hlog_ε_nn]))))
        hDFω1
    exact (mul_one _).symm.trans_le ((mul_le_mul h1 h2 zero_le_one (by positivity)).trans_eq
      (by dsimp only [X, T]; ring))
  calc τ_r + (m : ℝ) + n_r ≤ (2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2) + (τ_r + n_r + 1) := by
        linarith only [hm_lt]
    _ ≤ 2101248 * X + 8 * X := add_le_add hmain hτn
    _ = _ := by dsimp only [X, U_c, V, T]; ring

/-- Sample complexity bound for Vanilla IS (`\label{co:VanillaIS}`, `main.tex:213`). -/
theorem vanillaIS_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {SA : ℕ → Ω → S × A}
    (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) (Q₀ : S × A → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R (vanillaISC π πb) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R (vanillaISC π πb) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ∂Prob ≤ ε ∧
      ((K + n : ℕ) : ℝ) ≤ 2101256 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ ^ n))) *
        (Real.log (525312 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ ^ n))) *
          ((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2 / (kSAMin P πb * (1 - γ ^ n))) + 2) *
        (Real.log (100 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) *
        (((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2 /
          (kSAMin P πb ^ 2 * (1 - γ ^ n) ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
  let ρ := vanillaISC π πb; let ω := kSAMin P πb * (1 - γ ^ n)
  let F := (γ * ratioMax ρ) ^ n + 1; let D₁ := (1 - γ)⁻¹
  let d : ℝ := (Fintype.card (S × A) : ℝ); let QStar := valueFunction P R π γ
  let L := behaviorMixingRate P πb
  have hcr := isImportanceRatios_vanillaISC hπ.nonneg hπb.nonneg
  have hω_all := vanillaIS_omegaModulus_eq P R hπ hErg.pi_pos hγ n
  have hD : γ * dMax πb ρ < 1 := by rw [hω_all.2.1, mul_one]; exact hγ.2
  have hω_pos : 0 < ω := by
    dsimp only [ω]; rw [← hω_all.2.2.2.1]; exact omegaModulus_pos hP hπb hErg hcr hγ.1.le hD hn
  have hω_le : ω ≤ 1 := by
    dsimp only [ω]; rw [← hω_all.2.2.2.1]
    exact omegaModulus_le_one hP hπb hErg hcr (fun _ _ ↦ le_rfl) hγ.1.le hD n
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hF1 : 1 ≤ F := le_add_of_nonneg_left (pow_nonneg (mul_nonneg hγ.1.le
    (ratioMax_nonneg hcr.c_nonneg)) n)
  have hD₁ : 1 ≤ D₁ := by
    dsimp only [D₁]; rw [← one_div]
    exact (one_le_div (sub_pos.mpr hγ.2)).mpr (by linarith only [hγ.1])
  have hQStar_le : ‖QStar‖ ≤ D₁ :=
    (valueFunction_norm_le hP hR hπ hγ.1.le hγ.2).trans_eq (one_div (1 - γ))
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) := log_two_ge_half_b.trans
    (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have hlog_pos : 0 < Real.log (2 * d / ω) := by linarith only [hlog_ge]
  have hε_pos : 0 < ε := hε.1
  let B := ε ^ 2 * ω / (131328 * Real.exp 1 * D₁ ^ 2 * Real.log (2 * d / ω) * F ^ 2)
  have hB_pos : 0 < B := by
    dsimp only [B]; exact div_pos (mul_pos (sq_pos_of_pos hε_pos) hω_pos) (by positivity)
  obtain ⟨hα_pos, _, hατ, hτ_bound⟩ := vanillaIS_stepsize_of_L_tauMix_le
    (behaviorMixingRate_pos P πb) (fun _ hδ ↦ stateMixingTime_le_behaviorMixingRate hP hπb hErg hδ)
    hn hB_pos
  let B₀ := min (1 / 2) B / ((L + 2) * (n : ℝ)); let α := B₀ / (2 * Real.log (1 / B₀) + 2)
  let τ := tauMix P πb α n; let ζ₁ := 2 * (2 * ‖Q₀ - QStar‖ + ‖QStar‖ + D₁ + 1) ^ 2
  have hζ₁_ge2 : 2 ≤ ζ₁ := by
    dsimp only [ζ₁]; nlinarith [norm_nonneg (Q₀ - QStar), norm_nonneg QStar]
  have hlog_ζ : 0 < Real.log (2 * ζ₁ / ε ^ 2) :=
    Real.log_pos ((one_lt_div (sq_pos_of_pos hε_pos)).mpr
      (by nlinarith only [hζ₁_ge2, pow_le_one₀ (n := 2) hε_pos.le hε.2]))
  let m : ℕ := Nat.ceil ((2 / (ω * α)) * Real.log (2 * ζ₁ / ε ^ 2)); let K : ℕ := τ + m
  have hτ1 : (1 : ℝ) ≤ τ := by exact_mod_cast one_le_tauMix P πb α n
  obtain ⟨_, _, hB_half, hB_step, hmse_r⟩ := vanillaIS_sc_B_mse hω_pos hω_le hd1 hF1 hD₁
    hε_pos hε.2 (norm_nonneg (Q₀ - QStar)) (norm_nonneg QStar) hQStar_le hα_pos hτ1 hατ
    (Nat.le_ceil _)
  have hlin1 : 2 * ‖Q₀ - QStar‖ + ‖QStar‖ + D₁ + 1 ≤ 2 * ‖Q₀‖ + 5 * D₁ := by
    linarith only [hQStar_le, hD₁, norm_sub_le Q₀ QStar]
  have hlin : 2 * ‖Q₀ - QStar‖ + ‖QStar‖ + D₁ + 1 ≤ 5 * (‖Q₀‖ + 1) * D₁ := by
    have hQD := le_mul_of_one_le_right (norm_nonneg Q₀) hD₁
    nlinarith only [hlin1, hD₁, hQD, norm_nonneg Q₀]
  have hζ₁_ub : 2 * ζ₁ ≤ 100 * (‖Q₀‖ + 1) ^ 2 * D₁ ^ 2 :=
    calc 2 * ζ₁ = 4 * (2 * ‖Q₀ - QStar‖ + ‖QStar‖ + D₁ + 1) ^ 2 := by dsimp only [ζ₁]; ring
      _ ≤ 4 * (5 * (‖Q₀‖ + 1) * D₁) ^ 2 := by gcongr
      _ = 100 * (‖Q₀‖ + 1) ^ 2 * D₁ ^ 2 := by ring
  have hcnt := vanillaIS_sc_count hω_pos hω_le hlog_ge hF1 hD₁ (behaviorMixingRate_pos P πb)
    (Nat.one_le_cast.mpr hn) hε_pos hε.2 (norm_nonneg Q₀) hζ₁_ge2 hζ₁_ub rfl hB_half
    (by rw [min_eq_right hB_half])
    (hτ_bound.trans_eq (by rw [min_eq_right hB_half]))
    (Nat.ceil_lt_add_one (mul_pos (div_pos zero_lt_two (mul_pos hω_pos hα_pos)) hlog_ζ).le)
  have hmse := (vanillaIS_linfty_sq_bound hP hR hπ hπb hErg hSA hγ hn hα_pos
    (hατ.trans hB_step) Q₀ (Nat.le_add_right τ m)).trans_eq (by rw [Nat.add_sub_cancel_left])
  have hsqrt : Real.sqrt (∫ ξ, ‖offPolicyTDAlg R ρ ρ γ n (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) K -
      QStar‖ ^ 2 ∂Prob) ≤ ε :=
    (Real.sqrt_le_sqrt (hmse.trans hmse_r)).trans_eq (Real.sqrt_sq hε_pos.le)
  have hint := vanillaIS_integrable_norm_offPolicyTDAlg_sub hP R hπb hSA ρ ρ γ n α Q₀ QStar K
  refine ⟨α, hα_pos, K, hsqrt, (vanillaIS_integral_le_sqrt_integral_sq hint.1 hint.2).trans hsqrt,
    ?_⟩
  rw [show ((K + n : ℕ) : ℝ) = (τ : ℝ) + (m : ℝ) + (n : ℝ) by dsimp only [K]; push_cast; ring]
  refine hcnt.trans_eq ?_
  have hD_sq : D₁ ^ 2 = 1 / (1 - γ) ^ 2 := by dsimp only [D₁]; rw [inv_pow, one_div]
  have hω_sq : ω ^ 2 = kSAMin P πb ^ 2 * (1 - γ ^ n) ^ 2 := by dsimp only [ω]; ring
  dsimp only [ρ, ω, F, D₁, d, QStar, L] at hD_sq hω_sq ⊢
  simp_rw [hD_sq, mul_one_div, hω_sq]
  rw [show 1 / (1 - γ) ^ 2 * ((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2 /
      (kSAMin P πb ^ 2 * (1 - γ ^ n) ^ 2) = ((γ * ratioMax (vanillaISC π πb)) ^ n + 1) ^ 2 /
      (kSAMin P πb ^ 2 * (1 - γ ^ n) ^ 2 * (1 - γ) ^ 2) by field_simp]

/-- On-policy specialization ($\pi = \pi_b$) of `vanillaIS_sample_complexity` (`main.tex:215`,
`appendix.tex:407-410`), where `ratioMax = 1` and `((γ * 1)^n + 1)^2 ≤ 4`. -/
theorem vanillaIS_onPolicy_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) (Q₀ : S × A → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R (vanillaISC πb πb) (vanillaISC πb πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R πb γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R (vanillaISC πb πb) (vanillaISC πb πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R πb γ‖ ∂Prob ≤ ε ∧
      ((K + n : ℕ) : ℝ) ≤ 8405024 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ ^ n))) *
        (Real.log (2101248 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ ^ n))) /
          (kSAMin P πb * (1 - γ ^ n))) + 2) *
        (Real.log (100 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) *
        (1 / (kSAMin P πb ^ 2 * (1 - γ ^ n) ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
  obtain ⟨α, hα, K, hs, hm, hc⟩ :=
    vanillaIS_sample_complexity hP hR hπb hπb hErg hSA hγ hn Q₀ hε
  let ω := kSAMin P πb * (1 - γ ^ n); let F2 := ((γ * ratioMax (vanillaISC πb πb)) ^ n + 1) ^ 2
  have hrm : ratioMax (vanillaISC πb πb) = 1 :=
    le_antisymm (ratioMax_le_iff.mpr fun s a ↦ by
      rw [vanillaISC_apply, div_self (hErg.pi_pos s a).ne'])
      (one_le_ratioMax_vanillaISC hπb hπb hErg.pi_pos)
  have hF : F2 ≤ 4 := by
    dsimp only [F2]; rw [hrm, mul_one]
    nlinarith only [pow_le_one₀ (n := n) hγ.1.le hγ.2.le, pow_nonneg hγ.1.le n]
  have hF1 : 1 ≤ F2 := by dsimp only [F2]; rw [hrm, mul_one]; nlinarith [pow_nonneg hγ.1.le n]
  have hω_pos : 0 < ω := mul_pos (kSAMin_pos hP hπb hErg)
    (sub_pos.mpr (pow_lt_one₀ hγ.1.le hγ.2 (by omega)))
  have hω_le : ω ≤ 1 := by
    have hω_all := vanillaIS_omegaModulus_eq P R hπb hErg.pi_pos hγ n
    dsimp only [ω]; rw [← hω_all.2.2.2.1]
    exact omegaModulus_le_one hP hπb hErg (isImportanceRatios_vanillaISC hπb.nonneg hπb.nonneg)
      (fun _ _ ↦ le_rfl) hγ.1.le (by rw [hω_all.2.1, mul_one]; exact hγ.2) n
  have hd1 : (1 : ℝ) ≤ Fintype.card (S × A) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog1 : (1 / 2 : ℝ) ≤ Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) :=
    log_two_ge_half_b.trans
      (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hL_pos := behaviorMixingRate_pos P πb; have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hD : 1 ≤ 1 / (1 - γ) ^ 2 := (one_le_div (sq_pos_of_pos h1γ_pos)).mpr
    (pow_le_one₀ h1γ_pos.le (by linarith [hγ.1]))
  have hnum : 1 ≤ 525312 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
      Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) := by
    have h1 : 1 ≤ 525312 * (behaviorMixingRate P πb + 2) *
        Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) := by nlinarith only [hL_pos, hlog1]
    exact (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hn1) hD).trans_eq
      (by ring)
  have hlog2 : 0 ≤ Real.log (525312 * (behaviorMixingRate P πb + 2) * (n : ℝ) *
      (1 / (1 - γ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * F2 / ω) + 2 :=
    add_nonneg (Real.log_nonneg ((le_div_iff₀ hω_pos).mpr
      ((one_mul ω).symm ▸ hω_le.trans (one_le_mul_of_one_le_of_one_le hnum hF1)))) zero_le_two
  have hlog3 : 0 ≤ Real.log (100 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2 :=
    add_nonneg (Real.log_nonneg ((one_le_div (sq_pos_of_pos h1γ_pos)).mpr (by
      have : 1 ≤ (‖Q₀‖ + 1) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg Q₀])
      nlinarith [pow_le_one₀ (n := 2) h1γ_pos.le (by linarith [hγ.1] : 1 - γ ≤ 1)]))) zero_le_two
  have hlog_cmp : Real.log (525312 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
      Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * F2 / ω) ≤
      Real.log (2101248 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
        Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) := by
    refine Real.log_le_log (by positivity) ?_
    rw [show 2101248 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
      Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω = (525312 * (behaviorMixingRate P πb + 2) *
      (n : ℝ) * (1 / (1 - γ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * 4) / ω by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF (by positivity)) hω_pos.le
  have hlog2_ub : 0 ≤ Real.log (2101248 * (behaviorMixingRate P πb + 2) * (n : ℝ) *
      (1 / (1 - γ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) + 2 := by
    linarith only [hlog2, hlog_cmp]
  refine ⟨α, hα, K, hs, hm, ?_⟩
  calc ((K + n : ℕ) : ℝ)
      ≤ 2101256 * (behaviorMixingRate P πb + 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
          (Real.log (525312 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * F2 / ω) + 2) *
          (Real.log (100 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
          ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (F2 / (ω ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
        dsimp only [ω, F2] at *; exact hc.trans_eq (by ring)
    _ ≤ 2101256 * (behaviorMixingRate P πb + 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
          (Real.log (2101248 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) + 2) *
          (Real.log (100 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
          ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (4 / (ω ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
        gcongr
    _ = _ := by dsimp only [ω]; ring

end SampleComplexityBounds

end Papers.arxiv_2106_12729

end
