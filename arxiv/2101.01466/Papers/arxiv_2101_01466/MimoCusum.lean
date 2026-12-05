module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arunava Naha, André Teixeira,
   Anders Ahlén, Subhrakanti Dey, "Quickest Detection of Deception Attacks in Networked
   Control Systems with Physical Watermarking", arXiv:2101.01466 (v1),
   https://arxiv.org/abs/2101.01466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import Papers.arxiv_2101_01466.DetectionDelay
public import Papers.arxiv_2101_01466.MimoDefs
public import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Optimal and Sub-Optimal MIMO Physical-Watermarking CUSUM Tests

Lean 4 formalization of **Theorem 1** (`\label{th:opt_cusum}` and Appendix A
`\label{apdx:opt_cusum}`) and **Corollary 1.1** (`\label{cor:subopt_cusum}` and Appendix B
`\label{apdx:subopt_cusum}`) of `arXiv:2101.01466v1`, proved under standard Lean axioms.

## Main declarations

- **Dependent Innovation Mean & Appendix A Multi-Step Expansion**:
  - `optCusumCondMean_eq_receivedObs_of_lt`, `optCusumCondMean_eq_receivedObs_of_ge`,
    `optCusumCondMean_eq_receivedObs`: unification of the piecewise dependent innovation mean
    `optCusumCondMean` via the received observation trajectory `obs = receivedObs y z ν`.
  - `kalmanInnovSeq_receivedObs_eq_add_optCusumCondMean`: exact post-attack decomposition
    $\widetilde{\gamma}_{k+1} = w_{a,k} + \mu_{\widetilde{\gamma}_{k+1} \mid \text{past}}$ for
    `ν ≤ k + 1` (`\label{eqn:gamma_attack_apndx}`).
  - `kalmanInnovSeq_receivedObs_attackObsSeq_succ_eq_sum`: exact Appendix A multi-step innovation
    expansion in terms of past innovations $\bar{\gamma}$, past watermarks $e$, and initial filter
    state $\hat{x}_0$ (`\label{eqn:gamma_attack_apndx_2}`).
  - `tendsto_pow_mulVec_zero_of_isSchurStable`,
    `tendsto_kalmanInnovSeq_initialState_term_zero`: asymptotic vanishing of the initial-state
    contribution $(A + B L)^d \hat{x}_0 \to 0$ when $A + B L$ is Schur stable
    (`\label{eqn:gamma_attack_apndx_3}`).
- **Theorem 1 — Optimal CUSUM Test (`\label{th:opt_cusum}`)**:
  - `multivariateGaussianPDFReal_normalJointCov`: block-diagonal Gaussian density factorization
    $f_{\gamma, e}(\gamma, e) = f_\gamma(\gamma) f_e(e)$ under `normalJointCov Sγ Se`.
  - `chainRule_multivariateGaussianPDFReal_div`: chain-rule cancellation of the watermark density
    factor $f_e(e) > 0$ when `Se.PosDef` (`\label{apdx:opt_cusum}`).
  - `multivariateGaussian_map_add_const`, `hasLaw_add_const_multivariateGaussian`,
    `hasLaw_attackInnov_cond`: conditional Gaussian law
    $\mathcal{N}(\mu_{\widetilde{\gamma}_k \mid \text{past}}, Q_a)$ of the attacked innovation
    (`\label{eqn:f_mean_attack_dept}`–`\label{eqn:f_gamma_attack_dept}`).
  - `optCusumLLR`, `log_div_multivariateGaussianPDFReal`, `optCusumLLR_eq_quadratic`,
    `llr_multivariateGaussian_ae_eq_log_div`, `integral_exp_optCusumLLR_multivariateGaussian`:
    per-step conditional log-likelihood ratio, quadratic evaluation, Lebesgue-a.e. agreement with
    `MeasureTheory.llr`, and unit exponential integral under $\mathcal{N}(0, \Sigma_\gamma)$.
  - `optCusumProcess`, `optCusumStoppingTime`, `optCusumProcess_zero`, `optCusumProcess_succ`,
    `arl_optCusumStoppingTime_ge`, `le_avgRunLength_optCusumStoppingTime`: optimal Page CUSUM
    recursion (`\label{eqn:th_cusum_opt}`) and pre-change average run length guarantee.
- **Corollary 1.1 — Sub-Optimal Joint CUSUM Test (`\label{cor:subopt_cusum}`)**:
  - `vecCrossCov_attackInnov_watermark`: cross-covariance
    $\mathrm{Cov}(\widetilde{\gamma}_k, e_{k-1}) = -C B \Sigma_e$
    (`\label{eqn:cov_gamma_attack_ek_cor11}`).
  - `vecCov_sum_normalInnov_watermark_eq_normalJointCov`,
    `vecCov_sum_attackInnov_watermark`: pre-attack and post-attack stacked $(\bar{\gamma}_k,
    e_{k-1})$ covariance matrices `normalJointCov` (`\label{eqn:sgima_sq_gamma_e}`) and
    `attackJointCov` (`\label{eqn:sgima_sq_gamma_e_attack}`).
  - `suboptCusumLLR`, `suboptCusumLLR_eq_quadratic`, `suboptCusumLLR_ae_eq_llr`,
    `integral_exp_suboptCusumLLR_multivariateGaussian`, `suboptCusumProcess`,
    `suboptCusumStoppingTime`, `suboptCusumProcess_zero`, `suboptCusumProcess_succ`,
    `arl_suboptCusumStoppingTime_ge`, `le_avgRunLength_suboptCusumStoppingTime`: sub-optimal Page
    CUSUM recursion (`\label{eqn:corr_cusum_subopt}`) and pre-change ARL guarantee.

## Source correspondence

Compiled source `physical_watermarking_vector_case.tex`:
- `\label{th:opt_cusum}`, `\label{eqn:th_cusum_opt}`, `\label{eqn:f_mean_attack_dept}`,
  `\label{eqn:f_gamma_attack_dept}`, `\label{eqn:f_gamma_normal}`, `\label{apdx:opt_cusum}`,
  `\label{eqn:gamma_attack_apndx}`–`\label{eqn:gamma_attack_apndx_3}`: Section 1 and Section 2.
- `\label{cor:subopt_cusum}`, `\label{eqn:corr_cusum_subopt}`, `\label{eqn:sgima_sq_gamma_e}`,
  `\label{eqn:sgima_sq_gamma_e_attack}`, `\label{apdx:subopt_cusum}`,
  `\label{eqn:cov_gamma_attack_ek_cor11}`: Section 3.

## Formalization notes

None in Theorem 1 or Corollary 1.1.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology Matrix ENNReal RealInnerProductSpace

namespace Papers.arxiv_2101_01466

/-! ### Section 1: Dependent Innovation Mean & Appendix A Multi-Step Expansion -/

section AppendixAExpansion
variable {nx np nm : Type*} [Fintype nx] [Fintype np] [Fintype nm]

section TrajectoryExpansion
variable (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
  (K : Matrix nx nm ℝ) (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ)

/-- Before the attack (`k + 1 < ν`), `optCusumCondMean` coincides with the single formula driven
by `receivedObs y z ν` and `kalmanFiltSeq`. -/
theorem optCusumCondMean_eq_receivedObs_of_lt
    (xhat₀ : nx → ℝ) (e : ℕ → np → ℝ) (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : k + 1 < ν) :
    optCusumCondMean A B C L Aa y z (kalmanFiltSeq A B C K L xhat₀ e y)
        (kalmanFiltSeq A B C K L xhat₀ e (receivedObs y z ν)) e ν k =
      Aa *ᵥ receivedObs y z ν k -
        (C * (A + B * L)) *ᵥ kalmanFiltSeq A B C K L xhat₀ e (receivedObs y z ν) k -
        (C * B) *ᵥ e k := by
  have hk_lt : k < ν := by omega
  rw [optCusumCondMean_of_lt A B C L Aa y z _ _ e hk, receivedObs_of_lt y z hk_lt,
    kalmanFiltSeq_receivedObs_of_lt A B C K L xhat₀ e y z hk_lt]

/-- Once `ν ≤ k`, `optCusumCondMean` coincides with the single formula driven by
`receivedObs y z ν` and `kalmanFiltSeq`. -/
theorem optCusumCondMean_eq_receivedObs_of_ge
    (xhat₀ : nx → ℝ) (e : ℕ → np → ℝ) (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : ν ≤ k) :
    optCusumCondMean A B C L Aa y z (kalmanFiltSeq A B C K L xhat₀ e y)
        (kalmanFiltSeq A B C K L xhat₀ e (receivedObs y z ν)) e ν k =
      Aa *ᵥ receivedObs y z ν k -
        (C * (A + B * L)) *ᵥ kalmanFiltSeq A B C K L xhat₀ e (receivedObs y z ν) k -
        (C * B) *ᵥ e k := by
  rw [optCusumCondMean_of_le A B C L Aa y z _ _ e (by omega), receivedObs_of_ge y z hk]

/-- Unified received-observation formula for `optCusumCondMean` at every step `k + 1 ≠ ν` (both
strictly before the attack `k + 1 < ν` and from `ν ≤ k` onward). -/
theorem optCusumCondMean_eq_receivedObs
    (xhat₀ : nx → ℝ) (e : ℕ → np → ℝ) (y z : ℕ → nm → ℝ) {ν k : ℕ} (hk : k + 1 ≠ ν) :
    let obs := receivedObs y z ν
    optCusumCondMean A B C L Aa y z (kalmanFiltSeq A B C K L xhat₀ e y)
        (kalmanFiltSeq A B C K L xhat₀ e obs) e ν k =
      Aa *ᵥ obs k - (C * (A + B * L)) *ᵥ kalmanFiltSeq A B C K L xhat₀ e obs k -
        (C * B) *ᵥ e k := by
  rcases lt_or_ge (k + 1) ν with hlt | hge
  · exact optCusumCondMean_eq_receivedObs_of_lt A B C K L Aa xhat₀ e y z hlt
  · exact optCusumCondMean_eq_receivedObs_of_ge A B C K L Aa xhat₀ e y z (by omega)

/-- Exact post-attack innovation decomposition (`\label{eqn:gamma_attack_apndx}`): for all
`ν ≤ k + 1`, the received innovation equals the fresh attack noise `wa k` plus
`optCusumCondMean`. -/
theorem kalmanInnovSeq_receivedObs_eq_add_optCusumCondMean
    (xhat₀ : nx → ℝ) (e : ℕ → np → ℝ) (y : ℕ → nm → ℝ) (z₀ : nm → ℝ)
    (wa : ℕ → nm → ℝ) {ν k : ℕ} (hk : ν ≤ k + 1) :
    let z := attackObsSeq Aa z₀ wa
    let obs := receivedObs y z ν
    kalmanInnovSeq A B C K L xhat₀ e obs k =
      wa k + optCusumCondMean A B C L Aa y z (kalmanFiltSeq A B C K L xhat₀ e y)
        (kalmanFiltSeq A B C K L xhat₀ e obs) e ν k := by
  dsimp only
  rw [kalmanInnovSeq_receivedObs_attackObsSeq_of_le A B C K L xhat₀ e y Aa z₀ wa hk,
    optCusumCondMean_of_le A B C L Aa y (attackObsSeq Aa z₀ wa) _ _ e hk]
  abel

/-- **Appendix A multi-step innovation identity (`\label{eqn:gamma_attack_apndx_2}`)**: when
`ν ≤ k + 1`, the attacked innovation at index `k + 1` decomposes into `wa (k + 1)`, the propagated
initial filter estimate `xhat₀`, the history of past watermarks `e j`, and the history of received
innovations `γbar j` (`j ≤ k`). -/
theorem kalmanInnovSeq_receivedObs_attackObsSeq_succ_eq_sum [DecidableEq nx]
    (xhat₀ : nx → ℝ) (e : ℕ → np → ℝ) (y : ℕ → nm → ℝ) (z₀ : nm → ℝ)
    (wa : ℕ → nm → ℝ) {ν k : ℕ} (hk : ν ≤ k + 1) :
    let z := attackObsSeq Aa z₀ wa
    let obs := receivedObs y z ν
    let γbar := kalmanInnovSeq A B C K L xhat₀ e obs
    let F := A + B * L
    γbar (k + 1) =
      wa (k + 1) +
        (Aa * C - C * F) *ᵥ
          (((F ^ (k + 1)) *ᵥ xhat₀ +
            ∑ j ∈ Finset.range (k + 1), (F ^ (k - j)) *ᵥ (B *ᵥ e j)) +
            ∑ j ∈ Finset.range k, (F ^ (k - j)) *ᵥ (K *ᵥ γbar j)) -
        (C * B) *ᵥ e (k + 1) + (Aa - C * F * K) *ᵥ γbar k := by
  dsimp only
  set z := attackObsSeq Aa z₀ wa
  set obs := receivedObs y z ν
  set xhatF := kalmanFiltSeq A B C K L xhat₀ e obs
  set γbar := kalmanInnovSeq A B C K L xhat₀ e obs
  set F := A + B * L
  have hk_succ : ν ≤ k + 2 := by omega
  have hz_eq_obs : z (k + 1) = obs (k + 1) := (receivedObs_of_ge y z hk).symm
  have hobs_decomp : obs (k + 1) = γbar k + (C * F) *ᵥ xhatF k + (C * B) *ᵥ e k := by
    have hsub := kalmanInnovSeq_eq_sub A B C K L xhat₀ e obs k
    change γbar k = obs (k + 1) - (C * F) *ᵥ xhatF k - (C * B) *ᵥ e k at hsub
    rw [hsub]; abel
  have hxhatF_succ : xhatF (k + 1) = F *ᵥ xhatF k + B *ᵥ e k + K *ᵥ γbar k :=
    kalmanFiltSeq_succ_eq_add_mulVec_innov A B C K L xhat₀ e obs k
  have hdiff : Aa *ᵥ z (k + 1) - (C * F) *ᵥ xhatF (k + 1) =
      (Aa * C - C * F) *ᵥ (F *ᵥ xhatF k + B *ᵥ e k) + (Aa - C * F * K) *ᵥ γbar k := by
    rw [hz_eq_obs, hobs_decomp, hxhatF_succ]
    simp only [Matrix.mulVec_add, Matrix.sub_mulVec, Matrix.sub_mul, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
    abel
  have hunroll : F *ᵥ xhatF k + B *ᵥ e k =
      ((F ^ (k + 1)) *ᵥ xhat₀ + ∑ j ∈ Finset.range (k + 1), (F ^ (k - j)) *ᵥ (B *ᵥ e j)) +
        ∑ j ∈ Finset.range k, (F ^ (k - j)) *ᵥ (K *ᵥ γbar j) := by
    have h0 := kalmanFiltSeq_add_mulVec_innov A B C K L xhat₀ e obs 0 k
    simp only [zero_add, kalmanFiltSeq_zero] at h0
    change xhatF k = (F ^ k) *ᵥ xhat₀ +
      ∑ j ∈ Finset.range k, (F ^ (k - 1 - j)) *ᵥ (B *ᵥ e j + K *ᵥ γbar j) at h0
    rw [h0, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← pow_succ', Matrix.mulVec_sum,
      Finset.sum_range_succ, Nat.sub_self, pow_zero, Matrix.one_mulVec]
    have hsum_split :
        (∑ j ∈ Finset.range k, F *ᵥ ((F ^ (k - 1 - j)) *ᵥ (B *ᵥ e j + K *ᵥ γbar j))) =
          (∑ j ∈ Finset.range k, (F ^ (k - j)) *ᵥ (B *ᵥ e j)) +
            ∑ j ∈ Finset.range k, (F ^ (k - j)) *ᵥ (K *ᵥ γbar j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < k := Finset.mem_range.mp hj
      rw [Matrix.mulVec_mulVec, ← pow_succ', show k - 1 - j + 1 = k - j by omega,
        Matrix.mulVec_add]
    rw [hsum_split]; abel
  have hmain :=
    kalmanInnovSeq_receivedObs_attackObsSeq_of_le A B C K L xhat₀ e y Aa z₀ wa hk_succ
  change γbar (k + 1) =
    wa (k + 1) + Aa *ᵥ z (k + 1) - (C * F) *ᵥ xhatF (k + 1) - (C * B) *ᵥ e (k + 1) at hmain
  have hrewrite : wa (k + 1) + Aa *ᵥ z (k + 1) - (C * F) *ᵥ xhatF (k + 1) -
      (C * B) *ᵥ e (k + 1) =
      wa (k + 1) + (Aa *ᵥ z (k + 1) - (C * F) *ᵥ xhatF (k + 1)) - (C * B) *ᵥ e (k + 1) := by
    abel
  rw [hmain, hrewrite, hdiff, hunroll]; abel

end TrajectoryExpansion

/-- When a matrix `F` is Schur stable, `(F ^ d) *ᵥ x₀ → 0` as `d → ∞`. -/
theorem tendsto_pow_mulVec_zero_of_isSchurStable [DecidableEq nx]
    {F : Matrix nx nx ℝ} (hF : F.IsSchurStable) (x₀ : nx → ℝ) :
    Tendsto (fun d : ℕ ↦ (F ^ d) *ᵥ x₀) atTop (𝓝 0) := by
  have hcont : Continuous (fun M : Matrix nx nx ℝ ↦ M *ᵥ x₀) := by fun_prop
  have h0 : (0 : Matrix nx nx ℝ) *ᵥ x₀ = 0 := Matrix.zero_mulVec x₀
  exact h0 ▸ (hcont.tendsto 0).comp (Matrix.isSchurStable_iff.mp hF)

/-- **Asymptotic vanishing of the initial-state term (`\label{eqn:gamma_attack_apndx_3}`)**: when
`A + B * L` is Schur stable, the initial-estimate contribution
`(Aa * C - C * (A + B * L)) *ᵥ (((A + B * L) ^ (k + 1)) *ᵥ xhat₀)` converges to `0` as `k → ∞`. -/
theorem tendsto_kalmanInnovSeq_initialState_term_zero [DecidableEq nx]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (L : Matrix np nx ℝ) (Aa : Matrix nm nm ℝ)
    (hF : (A + B * L).IsSchurStable) (xhat₀ : nx → ℝ) :
    Tendsto (fun k : ℕ ↦ (Aa * C - C * (A + B * L)) *ᵥ (((A + B * L) ^ (k + 1)) *ᵥ xhat₀))
      atTop (𝓝 0) := by
  have hpow := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_mulVec_zero_of_isSchurStable hF xhat₀)
  have hcont : Continuous (fun v : nx → ℝ ↦ (Aa * C - C * (A + B * L)) *ᵥ v) := by fun_prop
  have h0 : (Aa * C - C * (A + B * L)) *ᵥ (0 : nx → ℝ) = 0 := Matrix.mulVec_zero _
  exact h0 ▸ (hcont.tendsto 0).comp hpow

end AppendixAExpansion

/-! ### Section 2: Theorem 1 — Conditional Gaussian Law, Chain-Rule LLR, and Optimal CUSUM -/

section OptimalCusum
variable {Ω nx np nm : Type*} [Fintype nm] [DecidableEq nm]

private lemma fromBlocks_diag_inv [Fintype np] [DecidableEq np]
    {Sγ : Matrix nm nm ℝ} {Se : Matrix np np ℝ} (hSγ : Sγ.PosDef) (hSe : Se.PosDef) :
    (Matrix.fromBlocks Sγ 0 0 Se)⁻¹ = Matrix.fromBlocks Sγ⁻¹ 0 0 Se⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv Sγ (isUnit_iff_ne_zero.mpr hSγ.det_pos.ne'),
    Matrix.mul_nonsing_inv Se (isUnit_iff_ne_zero.mpr hSe.det_pos.ne')]

/-- Block-diagonal Gaussian density factorization for `normalJointCov Sγ Se`: under positive
definite `Sγ` and `Se`, the joint zero-mean Gaussian density on `EuclideanSpace ℝ (nm ⊕ np)`
factors as the product of the marginal densities of `γ` and `e`. -/
theorem multivariateGaussianPDFReal_normalJointCov [Fintype np] [DecidableEq np]
    {Sγ : Matrix nm nm ℝ} {Se : Matrix np np ℝ} (hSγ : Sγ.PosDef) (hSe : Se.PosDef)
    (γ : nm → ℝ) (e : np → ℝ) :
    multivariateGaussianPDFReal 0 (normalJointCov Sγ Se) (WithLp.toLp 2 (Sum.elim γ e)) =
      multivariateGaussianPDFReal 0 Sγ (WithLp.toLp 2 γ) *
        multivariateGaussianPDFReal 0 Se (WithLp.toLp 2 e) := by
  have hdetγ : 0 < Sγ.det := hSγ.det_pos
  have hdete : 0 < Se.det := hSe.det_pos
  have hdet_blk : (normalJointCov Sγ Se).det = Sγ.det * Se.det := by
    rw [normalJointCov_def, Matrix.det_fromBlocks_zero₂₁]
  have hinv_blk : (normalJointCov Sγ Se)⁻¹ = Matrix.fromBlocks Sγ⁻¹ 0 0 Se⁻¹ := by
    rw [normalJointCov_def]; exact fromBlocks_diag_inv hSγ hSe
  have hquad :
      ⟪WithLp.toLp 2 (Sum.elim γ e) - 0,
        (normalJointCov Sγ Se)⁻¹.toEuclideanLin (WithLp.toLp 2 (Sum.elim γ e) - 0)⟫ =
      ⟪WithLp.toLp 2 γ - 0, Sγ⁻¹.toEuclideanLin (WithLp.toLp 2 γ - 0)⟫ +
        ⟪WithLp.toLp 2 e - 0, Se⁻¹.toEuclideanLin (WithLp.toLp 2 e - 0)⟫ := by
    rw [hinv_blk]
    simp only [sub_zero, PiLp.inner_apply, Fintype.sum_sum_type, Matrix.ofLp_toLpLin,
      Matrix.toLin'_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
      Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hcard : -(Fintype.card (nm ⊕ np) : ℝ) / 2 =
      -(Fintype.card nm : ℝ) / 2 + -(Fintype.card np : ℝ) / 2 := by
    rw [Fintype.card_sum, Nat.cast_add]; ring
  have hexp :
      -⟪WithLp.toLp 2 (Sum.elim γ e) - 0,
        (normalJointCov Sγ Se)⁻¹.toEuclideanLin (WithLp.toLp 2 (Sum.elim γ e) - 0)⟫ / 2 =
      -⟪WithLp.toLp 2 γ - 0, Sγ⁻¹.toEuclideanLin (WithLp.toLp 2 γ - 0)⟫ / 2 +
        -⟪WithLp.toLp 2 e - 0, Se⁻¹.toEuclideanLin (WithLp.toLp 2 e - 0)⟫ / 2 := by
    rw [hquad]; ring
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]
  dsimp only
  rw [hcard, Real.rpow_add (by positivity), hdet_blk, Real.mul_rpow hdetγ.le hdete.le,
    hexp, Real.exp_add]
  ring

/-- **Chain-rule density ratio cancellation (`\label{apdx:opt_cusum}`)**: when `Se.PosDef`, the
strictly positive watermark Gaussian density `multivariateGaussianPDFReal 0 Se e > 0` cancels
identically from the numerator and denominator of the joint conditional likelihood ratio. -/
theorem chainRule_multivariateGaussianPDFReal_div [Fintype np] [DecidableEq np]
    (Qa Sγ : Matrix nm nm ℝ) {Se : Matrix np np ℝ} (hSe : Se.PosDef)
    (μ_k γ : EuclideanSpace ℝ nm) (e : EuclideanSpace ℝ np) :
    (multivariateGaussianPDFReal μ_k Qa γ * multivariateGaussianPDFReal 0 Se e) /
        (multivariateGaussianPDFReal 0 Sγ γ * multivariateGaussianPDFReal 0 Se e) =
      multivariateGaussianPDFReal μ_k Qa γ / multivariateGaussianPDFReal 0 Sγ γ :=
  mul_div_mul_right _ _ (multivariateGaussianPDFReal_pos hSe.det_pos 0 e).ne'

/-- Pushing forward a centered `multivariateGaussian 0 S` along vector translation `(· + c)` yields
`multivariateGaussian c S`. -/
theorem multivariateGaussian_map_add_const
    (c : EuclideanSpace ℝ nm) (S : Matrix nm nm ℝ) :
    (multivariateGaussian 0 S).map (fun x ↦ x + c) = multivariateGaussian c S := by
  rw [multivariateGaussian, Measure.map_map (by fun_prop) (by fun_prop), multivariateGaussian]
  congr 1; ext x; simp [add_comm]

/-- If `X` has centered Gaussian law `multivariateGaussian 0 S`, then `X + c` has shifted Gaussian
law `multivariateGaussian c S`. -/
theorem hasLaw_add_const_multivariateGaussian [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ nm}
    {S : Matrix nm nm ℝ} (hX : HasLaw X (multivariateGaussian 0 S) P)
    (c : EuclideanSpace ℝ nm) :
    HasLaw (fun ω ↦ X ω + c) (multivariateGaussian c S) P := by
  have hshift : HasLaw (fun x : EuclideanSpace ℝ nm ↦ x + c)
      (multivariateGaussian c S) (multivariateGaussian 0 S) :=
    { aemeasurable := (by fun_prop : Measurable fun x : EuclideanSpace ℝ nm ↦ x + c).aemeasurable
      map_eq := multivariateGaussian_map_add_const c S }
  exact hshift.fun_comp hX

/-- **Conditional Gaussian innovation law under attack
(`\label{eqn:f_mean_attack_dept}`–`\label{eqn:f_gamma_attack_dept}`)**: if `wa` has centered
multivariate Gaussian law `multivariateGaussian 0 Qa` under `P`, then for fixed
`(z_prev, xhat_prev, e_prev)`, the attacked innovation has law
`multivariateGaussian (toLp 2 (Aa *ᵥ z_prev - ...)) Qa`. -/
theorem hasLaw_attackInnov_cond [MeasurableSpace Ω] [Fintype nx] [Fintype np] {P : Measure Ω}
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ)
    (L : Matrix np nx ℝ) (Aa Qa : Matrix nm nm ℝ) {wa : Ω → nm → ℝ}
    (hwa : HasLaw (fun ω ↦ WithLp.toLp 2 (wa ω)) (multivariateGaussian 0 Qa) P)
    (z_prev : nm → ℝ) (xhat_prev : nx → ℝ) (e_prev : np → ℝ) :
    let μ_cond := Aa *ᵥ z_prev - (C * (A + B * L)) *ᵥ xhat_prev - (C * B) *ᵥ e_prev
    HasLaw (fun ω ↦ WithLp.toLp 2 (wa ω + μ_cond))
      (multivariateGaussian (WithLp.toLp 2 μ_cond) Qa) P := by
  intro μ_cond
  simpa only [WithLp.toLp_add] using
    hasLaw_add_const_multivariateGaussian hwa (WithLp.toLp 2 μ_cond)

/-- Exact quadratic log-density ratio formula between `multivariateGaussian μ_k Qa` and
`multivariateGaussian 0 Sγ` when `Qa.PosDef` and `Sγ.PosDef`. -/
theorem log_div_multivariateGaussianPDFReal
    {Qa Sγ : Matrix nm nm ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef)
    (μ_k γ : EuclideanSpace ℝ nm) :
    Real.log (multivariateGaussianPDFReal μ_k Qa γ / multivariateGaussianPDFReal 0 Sγ γ) =
      2⁻¹ * (Real.log (Sγ.det / Qa.det) -
        ⟪γ - μ_k, Qa⁻¹.toEuclideanLin (γ - μ_k)⟫ + ⟪γ, Sγ⁻¹.toEuclideanLin γ⟫) := by
  have hp₁ : 0 < multivariateGaussianPDFReal μ_k Qa γ :=
    multivariateGaussianPDFReal_pos hQa.det_pos μ_k γ
  have hp₂ : 0 < multivariateGaussianPDFReal 0 Sγ γ :=
    multivariateGaussianPDFReal_pos hSγ.det_pos 0 γ
  have hdet₁ : 0 < Qa.det := hQa.det_pos
  have hdet₂ : 0 < Sγ.det := hSγ.det_pos
  rw [Real.log_div hp₁.ne' hp₂.ne', multivariateGaussianPDFReal_def,
    multivariateGaussianPDFReal_def]
  dsimp only
  rw [sub_zero, Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₁ _).ne',
    Real.log_mul (by positivity) (Real.rpow_pos_of_pos hdet₂ _).ne',
    Real.log_exp, Real.log_exp, Real.log_rpow hdet₁, Real.log_rpow hdet₂,
    Real.log_div hdet₂.ne' hdet₁.ne']
  ring

/-- Lebesgue-almost-everywhere agreement between `MeasureTheory.llr` and the log-density ratio. -/
theorem llr_multivariateGaussian_ae_eq_log_div
    {Qa Sγ : Matrix nm nm ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef)
    (μ_k : EuclideanSpace ℝ nm) :
    llr (multivariateGaussian μ_k Qa) (multivariateGaussian 0 Sγ) =ᵐ[volume]
      fun γ ↦ Real.log
        (multivariateGaussianPDFReal μ_k Qa γ / multivariateGaussianPDFReal 0 Sγ γ) := by
  filter_upwards [InformationTheory.llr_multivariateGaussian_ae_volume μ_k 0 hQa hSγ] with γ hγ
  rw [hγ, sub_zero, log_div_multivariateGaussianPDFReal hQa hSγ μ_k γ]

/-- Per-step conditional log-likelihood ratio increment driving the optimal MIMO CUSUM test. -/
noncomputable def optCusumLLR
    (μ_k : nm → ℝ) (Qa Sγ : Matrix nm nm ℝ) (γ : nm → ℝ) : ℝ :=
  Real.log (multivariateGaussianPDFReal (WithLp.toLp 2 μ_k) Qa (WithLp.toLp 2 γ) /
    multivariateGaussianPDFReal 0 Sγ (WithLp.toLp 2 γ))

/-- Definitional unfolding of `optCusumLLR`. -/
theorem optCusumLLR_def (μ_k : nm → ℝ) (Qa Sγ : Matrix nm nm ℝ) (γ : nm → ℝ) :
    optCusumLLR μ_k Qa Sγ γ =
      Real.log (multivariateGaussianPDFReal (WithLp.toLp 2 μ_k) Qa (WithLp.toLp 2 γ) /
        multivariateGaussianPDFReal 0 Sγ (WithLp.toLp 2 γ)) := by rfl

/-- Explicit quadratic evaluation of `optCusumLLR` for positive definite `Qa` and `Sγ`. -/
theorem optCusumLLR_eq_quadratic
    {Qa Sγ : Matrix nm nm ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (μ_k γ : nm → ℝ) :
    optCusumLLR μ_k Qa Sγ γ =
      2⁻¹ * (Real.log (Sγ.det / Qa.det) -
        ⟪WithLp.toLp 2 γ - WithLp.toLp 2 μ_k,
          Qa⁻¹.toEuclideanLin (WithLp.toLp 2 γ - WithLp.toLp 2 μ_k)⟫ +
        ⟪WithLp.toLp 2 γ, Sγ⁻¹.toEuclideanLin (WithLp.toLp 2 γ)⟫) := by
  rw [optCusumLLR_def, log_div_multivariateGaussianPDFReal hQa hSγ]

/-- Under the pre-attack innovation law `multivariateGaussian 0 Sγ`, the likelihood ratio
`exp (optCusumLLR μ_k Qa Sγ γ)` integrates to `1` for every conditional mean vector `μ_k`. -/
theorem integral_exp_optCusumLLR_multivariateGaussian
    {Qa Sγ : Matrix nm nm ℝ} (hQa : Qa.PosDef) (hSγ : Sγ.PosDef) (μ_k : nm → ℝ) :
    ∫ γ : EuclideanSpace ℝ nm,
        Real.exp (optCusumLLR μ_k Qa Sγ (WithLp.ofLp γ)) ∂(multivariateGaussian 0 Sγ) = 1 := by
  have hSγ_wd := multivariateGaussian_eq_withDensity (m := (0 : EuclideanSpace ℝ nm)) hSγ
  have hQa_wd := multivariateGaussian_eq_withDensity (m := WithLp.toLp 2 μ_k) hQa
  rw [hSγ_wd, multivariateGaussianPDF_def,
    integral_withDensity_ofReal (measurable_multivariateGaussianPDFReal 0 Sγ).aemeasurable
      (.of_forall (multivariateGaussianPDFReal_nonneg 0 Sγ))]
  have hpt : (fun γ : EuclideanSpace ℝ nm ↦
      multivariateGaussianPDFReal 0 Sγ γ •
        Real.exp (optCusumLLR μ_k Qa Sγ (WithLp.ofLp γ))) =
      fun γ ↦ multivariateGaussianPDFReal (WithLp.toLp 2 μ_k) Qa γ := by
    ext γ
    have hp₁ : 0 < multivariateGaussianPDFReal (WithLp.toLp 2 μ_k) Qa γ :=
      multivariateGaussianPDFReal_pos hQa.det_pos _ γ
    have hp₂ : 0 < multivariateGaussianPDFReal 0 Sγ γ :=
      multivariateGaussianPDFReal_pos hSγ.det_pos 0 γ
    rw [optCusumLLR_def, WithLp.toLp_ofLp, Real.exp_log (div_pos hp₁ hp₂), smul_eq_mul,
      mul_div_cancel₀ _ hp₂.ne']
  rw [hpt]
  have hprob : ∫ γ : EuclideanSpace ℝ nm, (1 : ℝ) ∂multivariateGaussian (WithLp.toLp 2 μ_k) Qa =
      1 := by simp
  rw [hQa_wd, multivariateGaussianPDF_def,
    integral_withDensity_ofReal
      (measurable_multivariateGaussianPDFReal (WithLp.toLp 2 μ_k) Qa).aemeasurable
      (.of_forall (multivariateGaussianPDFReal_nonneg (WithLp.toLp 2 μ_k) Qa))] at hprob
  simpa using hprob

/-- **Optimal MIMO CUSUM statistic $gd_n$**: Page's additive CUSUM process driven by
`optCusumLLR (μ_seq k ω) Qa Sγ (γbar k ω)`. -/
noncomputable def optCusumProcess
    (μ_seq : ℕ → Ω → nm → ℝ) (Qa Sγ : Matrix nm nm ℝ)
    (γbar : ℕ → Ω → nm → ℝ) : ℕ → Ω → ℝ :=
  cusumProcess (fun k ω ↦ optCusumLLR (μ_seq k ω) Qa Sγ (γbar k ω))

/-- Definitional unfolding of `optCusumProcess`. -/
theorem optCusumProcess_def
    (μ_seq : ℕ → Ω → nm → ℝ) (Qa Sγ : Matrix nm nm ℝ) (γbar : ℕ → Ω → nm → ℝ) :
    optCusumProcess μ_seq Qa Sγ γbar =
      cusumProcess (fun k ω ↦ optCusumLLR (μ_seq k ω) Qa Sγ (γbar k ω)) := by rfl

/-- Initial value $gd_0 = 0$ of `optCusumProcess`. -/
@[simp, grind =]
lemma optCusumProcess_zero
    (μ_seq : ℕ → Ω → nm → ℝ) (Qa Sγ : Matrix nm nm ℝ) (γbar : ℕ → Ω → nm → ℝ) (ω : Ω) :
    optCusumProcess μ_seq Qa Sγ γbar 0 ω = 0 := by rfl

/-- **Optimal CUSUM recursion**: $gd_{k+1} = \max(gd_k + \mathrm{optCusumLLR}_k, 0)$. -/
@[simp, grind =]
lemma optCusumProcess_succ
    (μ_seq : ℕ → Ω → nm → ℝ) (Qa Sγ : Matrix nm nm ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (k : ℕ) (ω : Ω) :
    optCusumProcess μ_seq Qa Sγ γbar (k + 1) ω =
      max (optCusumProcess μ_seq Qa Sγ γbar k ω +
        optCusumLLR (μ_seq k ω) Qa Sγ (γbar k ω)) 0 := by rfl

/-- **Optimal MIMO CUSUM stopping time $T_{H_1}$**: first hitting time of `optCusumProcess` at
threshold $\log(\mathrm{ARL}_h)$. -/
noncomputable def optCusumStoppingTime
    (μ_seq : ℕ → Ω → nm → ℝ) (Qa Sγ : Matrix nm nm ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (arl_h : ℝ) (ω : Ω) : WithTop ℕ :=
  cusumStoppingTime (fun k ω' ↦ optCusumLLR (μ_seq k ω') Qa Sγ (γbar k ω')) (Real.log arl_h) ω

/-- Definitional unfolding of `optCusumStoppingTime`. -/
theorem optCusumStoppingTime_def
    (μ_seq : ℕ → Ω → nm → ℝ) (Qa Sγ : Matrix nm nm ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (arl_h : ℝ) (ω : Ω) :
    optCusumStoppingTime μ_seq Qa Sγ γbar arl_h ω =
      cusumStoppingTime (fun k ω' ↦ optCusumLLR (μ_seq k ω') Qa Sγ (γbar k ω'))
        (Real.log arl_h) ω := by rfl

/-- Extended-real pre-change ARL guarantee `ARL ≥ ARL_h` for `optCusumStoppingTime`. -/
theorem arl_optCusumStoppingTime_ge {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {μ_seq : ℕ → Ω → nm → ℝ} {Qa Sγ : Matrix nm nm ℝ} {γbar : ℕ → Ω → nm → ℝ}
    {arl_h : ℝ} (harl : 1 < arl_h)
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ optCusumLLR (μ_seq n ω) Qa Sγ (γbar n ω)))
    (hZ_int : ∀ n, Integrable
      (fun ω ↦ Real.exp (optCusumLLR (μ_seq n ω) Qa Sγ (γbar n ω))) Pinf)
    (hZ_cond : ∀ n,
      Pinf[fun ω ↦ Real.exp (optCusumLLR (μ_seq n ω) Qa Sγ (γbar n ω)) | ℱ n] ≤ᵐ[Pinf] 1) :
    ENNReal.ofReal arl_h ≤
      avgRunLengthENNReal Pinf (optCusumStoppingTime μ_seq Qa Sγ γbar arl_h) :=
  arl_cusumStoppingTime_log_ge harl hZ_meas hZ_int hZ_cond

/-- Real-valued pre-change ARL guarantee `arl_h ≤ avgRunLength Pinf (optCusumStoppingTime ...)`
when `avgRunLengthENNReal` is finite. -/
theorem le_avgRunLength_optCusumStoppingTime {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0}
    {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {μ_seq : ℕ → Ω → nm → ℝ} {Qa Sγ : Matrix nm nm ℝ} {γbar : ℕ → Ω → nm → ℝ}
    {arl_h : ℝ} (harl : 1 < arl_h)
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ optCusumLLR (μ_seq n ω) Qa Sγ (γbar n ω)))
    (hZ_int : ∀ n, Integrable
      (fun ω ↦ Real.exp (optCusumLLR (μ_seq n ω) Qa Sγ (γbar n ω))) Pinf)
    (hZ_cond : ∀ n,
      Pinf[fun ω ↦ Real.exp (optCusumLLR (μ_seq n ω) Qa Sγ (γbar n ω)) | ℱ n] ≤ᵐ[Pinf] 1)
    (hfin : avgRunLengthENNReal Pinf (optCusumStoppingTime μ_seq Qa Sγ γbar arl_h) ≠ ⊤) :
    arl_h ≤ avgRunLength Pinf (optCusumStoppingTime μ_seq Qa Sγ γbar arl_h) :=
  le_avgRunLength_cusumStoppingTime_log harl hZ_meas hZ_int hZ_cond hfin

end OptimalCusum

/-! ### Section 3: Sub-Optimal Joint MIMO CUSUM Test -/

section SuboptimalCusum
variable {Ω nx np nm : Type*}

private lemma vecCrossCov_sub_left {ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hA : ∀ i, MemLp (fun ω ↦ A ω i) 2 μ) (hB : ∀ i, MemLp (fun ω ↦ B ω i) 2 μ)
    (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecCrossCov μ (fun ω ↦ A ω - B ω) Y = vecCrossCov μ A Y - vecCrossCov μ B Y := by
  ext i j
  change cov[fun ω ↦ A ω i - B ω i, fun ω ↦ Y ω j; μ] =
    vecCrossCov μ A Y i j - vecCrossCov μ B Y i j
  rw [covariance_fun_sub_left (hA i) (hB i) (hY j), vecCrossCov_apply, vecCrossCov_apply]

private lemma vecCrossCov_mulVec_left_aux {ι ι' κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} [IsFiniteMeasure μ] (M : Matrix ι' ι ℝ) {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ}
    (hX : ∀ i, MemLp (fun ω ↦ X ω i) 2 μ) (hY : ∀ j, MemLp (fun ω ↦ Y ω j) 2 μ) :
    vecCrossCov μ (fun ω ↦ M *ᵥ X ω) Y = M * vecCrossCov μ X Y := by
  ext i' j
  change cov[fun ω ↦ ∑ i, M i' i * X ω i, fun ω ↦ Y ω j; μ] = (M * vecCrossCov μ X Y) i' j
  rw [covariance_fun_sum_left (fun i ↦ (hX i).const_mul (M i' i)) (hY j), Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [covariance_const_mul_left, vecCrossCov_apply]

/-- **Post-attack innovation-watermark cross-covariance identity**: for square-integrable random
vectors `z_next`, `xhat_prev`, and `e_prev` with `e_prev` uncorrelated with `z_next` and
`xhat_prev` and `vecCov μ e_prev = Se`, the cross-covariance between
$\widetilde{\gamma} = z_{\text{next}} - C(A + B L)\hat{x}_{\text{prev}} - C B e_{\text{prev}}$ and
$e_{\text{prev}}$ equals $-C B \Sigma_e$. -/
theorem vecCrossCov_attackInnov_watermark [MeasurableSpace Ω] [Fintype nx] [Fintype np]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ)
    {Se : Matrix np np ℝ} {z_next : Ω → nm → ℝ} {xhat_prev : Ω → nx → ℝ} {e_prev : Ω → np → ℝ}
    (hz : ∀ i, MemLp (fun ω ↦ z_next ω i) 2 μ)
    (hxhat : ∀ i, MemLp (fun ω ↦ xhat_prev ω i) 2 μ)
    (he : ∀ i, MemLp (fun ω ↦ e_prev ω i) 2 μ)
    (hz_e : IsVecUncorrelated μ z_next e_prev)
    (hxhat_e : IsVecUncorrelated μ xhat_prev e_prev)
    (he_cov : vecCov μ e_prev = Se) :
    vecCrossCov μ
        (fun ω ↦ z_next ω - (C * (A + B * L)) *ᵥ xhat_prev ω - (C * B) *ᵥ e_prev ω) e_prev =
      -(C * B * Se) := by
  have hF_lp := memLp_mulVec (C * (A + B * L)) hxhat
  have hCB_lp := memLp_mulVec (C * B) he
  have hsub1_lp : ∀ i, MemLp (fun ω ↦ (z_next ω - (C * (A + B * L)) *ᵥ xhat_prev ω) i) 2 μ :=
    fun i ↦ (hz i).sub (hF_lp i)
  have hF_e : IsVecUncorrelated μ (fun ω ↦ (C * (A + B * L)) *ᵥ xhat_prev ω) e_prev :=
    isVecUncorrelated_mulVec_left hxhat he hxhat_e (C * (A + B * L))
  rw [vecCrossCov_sub_left hsub1_lp hCB_lp he, vecCrossCov_sub_left hz hF_lp he,
    vecCrossCov_eq_zero_of_isVecUncorrelated hz_e,
    vecCrossCov_eq_zero_of_isVecUncorrelated hF_e,
    vecCrossCov_mulVec_left_aux (C * B) he he, vecCrossCov_self, he_cov, sub_zero, zero_sub,
    Matrix.mul_assoc]

/-- Pre-attack stacked innovation-watermark covariance expressed directly in terms of
`normalJointCov (kalmanInnovCov C R P) Se`. -/
theorem vecCov_sum_normalInnov_watermark_eq_normalJointCov [MeasurableSpace Ω] [Fintype nx]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (C : Matrix nm nx ℝ) {P : Matrix nx nx ℝ} {R : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    {err : Ω → nx → ℝ} {v : Ω → nm → ℝ} {e : Ω → np → ℝ}
    (herr : ∀ i, MemLp (fun ω ↦ err ω i) 2 μ) (hv : ∀ i, MemLp (fun ω ↦ v ω i) 2 μ)
    (he : ∀ i, MemLp (fun ω ↦ e ω i) 2 μ)
    (herr_cov : vecCov μ err = P) (hv_cov : vecCov μ v = R) (he_cov : vecCov μ e = Se)
    (herr_v : IsVecUncorrelated μ err v) (herr_e : IsVecUncorrelated μ err e)
    (hv_e : IsVecUncorrelated μ v e) :
    vecCov μ (fun ω ↦ Sum.elim (C *ᵥ err ω + v ω) (e ω)) =
      normalJointCov (kalmanInnovCov C R P) Se := by
  rw [vecCov_sum_normalInnov_watermark C herr hv he herr_cov hv_cov he_cov herr_v herr_e hv_e,
    normalJointCov_def]

/-- **Post-attack stacked covariance**: the joint covariance matrix of
$(\widetilde{\gamma}, e_{\text{prev}})$ equals `attackJointCov C B (vecCov μ γ_tilde) Se`. -/
theorem vecCov_sum_attackInnov_watermark [MeasurableSpace Ω] [Fintype nx] [Fintype np]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    (A : Matrix nx nx ℝ) (B : Matrix nx np ℝ) (C : Matrix nm nx ℝ) (L : Matrix np nx ℝ)
    {Se : Matrix np np ℝ} {z_next : Ω → nm → ℝ} {xhat_prev : Ω → nx → ℝ} {e_prev : Ω → np → ℝ}
    (hz : ∀ i, MemLp (fun ω ↦ z_next ω i) 2 μ)
    (hxhat : ∀ i, MemLp (fun ω ↦ xhat_prev ω i) 2 μ)
    (he : ∀ i, MemLp (fun ω ↦ e_prev ω i) 2 μ)
    (hz_e : IsVecUncorrelated μ z_next e_prev)
    (hxhat_e : IsVecUncorrelated μ xhat_prev e_prev)
    (he_cov : vecCov μ e_prev = Se) :
    let γ_tilde := fun ω ↦ z_next ω - (C * (A + B * L)) *ᵥ xhat_prev ω - (C * B) *ᵥ e_prev ω
    vecCov μ (fun ω ↦ Sum.elim (γ_tilde ω) (e_prev ω)) =
      attackJointCov C B (vecCov μ γ_tilde) Se := by
  intro γ_tilde
  have hSe_symm : Se.IsSymm := he_cov ▸ isSymm_vecCov μ e_prev
  have hcross := vecCrossCov_attackInnov_watermark A B C L hz hxhat he hz_e hxhat_e he_cov
  have hcross_tr : vecCrossCov μ e_prev γ_tilde = -(Se * Bᵀ * Cᵀ) := by
    rw [← vecCrossCov_transpose, hcross, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_mul, hSe_symm.eq, Matrix.mul_assoc]
  rw [vecCov_sum_eq_fromBlocks, hcross, hcross_tr, he_cov, attackJointCov_def]

section SuboptCusumStatistic
variable [Fintype nx] [Fintype np] [Fintype nm] [DecidableEq np] [DecidableEq nm]

/-- Per-step unconditional joint log-likelihood ratio increment driving the sub-optimal MIMO CUSUM
test. -/
noncomputable def suboptCusumLLR
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) (γ : nm → ℝ) (e : np → ℝ) : ℝ :=
  Real.log
    (multivariateGaussianPDFReal 0 (attackJointCov C B Sγ_tilde Se)
        (WithLp.toLp 2 (Sum.elim γ e)) /
      multivariateGaussianPDFReal 0 (normalJointCov Sγ Se)
        (WithLp.toLp 2 (Sum.elim γ e)))

/-- Definitional unfolding of `suboptCusumLLR`. -/
theorem suboptCusumLLR_def
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ) (γ : nm → ℝ) (e : np → ℝ) :
    suboptCusumLLR C B Sγ Sγ_tilde Se γ e =
      Real.log
        (multivariateGaussianPDFReal 0 (attackJointCov C B Sγ_tilde Se)
            (WithLp.toLp 2 (Sum.elim γ e)) /
          multivariateGaussianPDFReal 0 (normalJointCov Sγ Se)
            (WithLp.toLp 2 (Sum.elim γ e))) := by rfl

/-- Explicit quadratic evaluation of `suboptCusumLLR` when both joint covariances are positive
definite. -/
theorem suboptCusumLLR_eq_quadratic
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ}
    {Sγ Sγ_tilde : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hAtk : (attackJointCov C B Sγ_tilde Se).PosDef)
    (hNorm : (normalJointCov Sγ Se).PosDef) (γ : nm → ℝ) (e : np → ℝ) :
    let w := WithLp.toLp 2 (Sum.elim γ e)
    suboptCusumLLR C B Sγ Sγ_tilde Se γ e =
      2⁻¹ * (Real.log ((normalJointCov Sγ Se).det / (attackJointCov C B Sγ_tilde Se).det) -
        ⟪w, (attackJointCov C B Sγ_tilde Se)⁻¹.toEuclideanLin w⟫ +
        ⟪w, (normalJointCov Sγ Se)⁻¹.toEuclideanLin w⟫) := by
  intro w; rw [suboptCusumLLR_def]
  simpa only [sub_zero] using log_div_multivariateGaussianPDFReal hAtk hNorm 0 w

/-- Lebesgue-a.e. agreement between `MeasureTheory.llr` on `EuclideanSpace ℝ (nm ⊕ np)` and
`suboptCusumLLR`. -/
theorem suboptCusumLLR_ae_eq_llr
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ}
    {Sγ Sγ_tilde : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hAtk : (attackJointCov C B Sγ_tilde Se).PosDef)
    (hNorm : (normalJointCov Sγ Se).PosDef) :
    llr (multivariateGaussian 0 (attackJointCov C B Sγ_tilde Se))
        (multivariateGaussian 0 (normalJointCov Sγ Se)) =ᵐ[volume]
      fun w : EuclideanSpace ℝ (nm ⊕ np) ↦
        suboptCusumLLR C B Sγ Sγ_tilde Se
          (fun i ↦ WithLp.ofLp w (Sum.inl i)) (fun j ↦ WithLp.ofLp w (Sum.inr j)) := by
  filter_upwards [llr_multivariateGaussian_ae_eq_log_div hAtk hNorm 0] with w hw
  have hsum : WithLp.toLp 2 (Sum.elim (fun i ↦ WithLp.ofLp w (Sum.inl i))
      (fun j ↦ WithLp.ofLp w (Sum.inr j))) = w := by ext (i | j) <;> rfl
  rw [suboptCusumLLR_def, hsum, hw]

/-- Under the pre-attack joint Gaussian law `multivariateGaussian 0 (normalJointCov Sγ Se)`, the
exponential of `suboptCusumLLR` integrates to `1`. -/
theorem integral_exp_suboptCusumLLR_multivariateGaussian
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ}
    {Sγ Sγ_tilde : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    (hAtk : (attackJointCov C B Sγ_tilde Se).PosDef)
    (hNorm : (normalJointCov Sγ Se).PosDef) :
    ∫ w : EuclideanSpace ℝ (nm ⊕ np),
        Real.exp (suboptCusumLLR C B Sγ Sγ_tilde Se
          (fun i ↦ WithLp.ofLp w (Sum.inl i)) (fun j ↦ WithLp.ofLp w (Sum.inr j)))
        ∂(multivariateGaussian 0 (normalJointCov Sγ Se)) = 1 := by
  have hcongr : (fun w : EuclideanSpace ℝ (nm ⊕ np) ↦
      Real.exp (suboptCusumLLR C B Sγ Sγ_tilde Se
        (fun i ↦ WithLp.ofLp w (Sum.inl i)) (fun j ↦ WithLp.ofLp w (Sum.inr j)))) =
      fun w ↦ Real.exp (optCusumLLR (0 : nm ⊕ np → ℝ)
        (attackJointCov C B Sγ_tilde Se) (normalJointCov Sγ Se) (WithLp.ofLp w)) := by
    ext w
    have hsum : WithLp.toLp 2 (Sum.elim (fun i ↦ WithLp.ofLp w (Sum.inl i))
        (fun j ↦ WithLp.ofLp w (Sum.inr j))) = w := by ext (i | j) <;> rfl
    rw [suboptCusumLLR_def, optCusumLLR_def, hsum, WithLp.toLp_zero, WithLp.toLp_ofLp]
  rw [hcongr]
  exact integral_exp_optCusumLLR_multivariateGaussian hAtk hNorm 0

/-- **Sub-optimal MIMO CUSUM statistic $g_n$**: Page's additive CUSUM process driven by
`suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω) (e k ω)`. -/
noncomputable def suboptCusumProcess
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (e : ℕ → Ω → np → ℝ) : ℕ → Ω → ℝ :=
  cusumProcess (fun k ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω) (e k ω))

/-- Definitional unfolding of `suboptCusumProcess`. -/
theorem suboptCusumProcess_def
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (e : ℕ → Ω → np → ℝ) :
    suboptCusumProcess C B Sγ Sγ_tilde Se γbar e =
      cusumProcess (fun k ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω) (e k ω)) := by rfl

/-- Initial value $g_0 = 0$ of `suboptCusumProcess`. -/
@[simp, grind =]
lemma suboptCusumProcess_zero
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (e : ℕ → Ω → np → ℝ) (ω : Ω) :
    suboptCusumProcess C B Sγ Sγ_tilde Se γbar e 0 ω = 0 := by rfl

/-- **Sub-optimal CUSUM recursion**: $g_{k+1} = \max(g_k + \mathrm{suboptCusumLLR}_k, 0)$. -/
@[simp, grind =]
lemma suboptCusumProcess_succ
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (e : ℕ → Ω → np → ℝ) (k : ℕ) (ω : Ω) :
    suboptCusumProcess C B Sγ Sγ_tilde Se γbar e (k + 1) ω =
      max (suboptCusumProcess C B Sγ Sγ_tilde Se γbar e k ω +
        suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω) (e k ω)) 0 := by rfl

/-- **Sub-optimal MIMO CUSUM stopping time**: first hitting time of `suboptCusumProcess` at
threshold $\log(\mathrm{ARL}_h)$. -/
noncomputable def suboptCusumStoppingTime
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (e : ℕ → Ω → np → ℝ) (arl_h : ℝ) (ω : Ω) : WithTop ℕ :=
  cusumStoppingTime
    (fun k ω' ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω') (e k ω')) (Real.log arl_h) ω

/-- Definitional unfolding of `suboptCusumStoppingTime`. -/
theorem suboptCusumStoppingTime_def
    (C : Matrix nm nx ℝ) (B : Matrix nx np ℝ)
    (Sγ Sγ_tilde : Matrix nm nm ℝ) (Se : Matrix np np ℝ)
    (γbar : ℕ → Ω → nm → ℝ) (e : ℕ → Ω → np → ℝ) (arl_h : ℝ) (ω : Ω) :
    suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h ω =
      cusumStoppingTime
        (fun k ω' ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar k ω') (e k ω'))
        (Real.log arl_h) ω := by rfl

/-- Extended-real pre-change ARL guarantee `ARL ≥ ARL_h` for `suboptCusumStoppingTime`. -/
theorem arl_suboptCusumStoppingTime_ge {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ}
    {Sγ Sγ_tilde : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    {γbar : ℕ → Ω → nm → ℝ} {e : ℕ → Ω → np → ℝ} {arl_h : ℝ} (harl : 1 < arl_h)
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar n ω) (e n ω)))
    (hZ_int : ∀ n, Integrable
      (fun ω ↦ Real.exp (suboptCusumLLR C B Sγ Sγ_tilde Se (γbar n ω) (e n ω))) Pinf)
    (hZ_cond : ∀ n,
      Pinf[fun ω ↦ Real.exp (suboptCusumLLR C B Sγ Sγ_tilde Se (γbar n ω) (e n ω)) | ℱ n] ≤ᵐ[Pinf]
        1) :
    ENNReal.ofReal arl_h ≤
      avgRunLengthENNReal Pinf
        (suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h) :=
  arl_cusumStoppingTime_log_ge harl hZ_meas hZ_int hZ_cond

/-- Real-valued pre-change ARL guarantee `arl_h ≤ avgRunLength Pinf (suboptCusumStoppingTime ...)`
when `avgRunLengthENNReal` is finite. -/
theorem le_avgRunLength_suboptCusumStoppingTime {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {Pinf : Measure Ω} [IsProbabilityMeasure Pinf]
    {C : Matrix nm nx ℝ} {B : Matrix nx np ℝ}
    {Sγ Sγ_tilde : Matrix nm nm ℝ} {Se : Matrix np np ℝ}
    {γbar : ℕ → Ω → nm → ℝ} {e : ℕ → Ω → np → ℝ} {arl_h : ℝ} (harl : 1 < arl_h)
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)]
      (fun ω ↦ suboptCusumLLR C B Sγ Sγ_tilde Se (γbar n ω) (e n ω)))
    (hZ_int : ∀ n, Integrable
      (fun ω ↦ Real.exp (suboptCusumLLR C B Sγ Sγ_tilde Se (γbar n ω) (e n ω))) Pinf)
    (hZ_cond : ∀ n,
      Pinf[fun ω ↦ Real.exp (suboptCusumLLR C B Sγ Sγ_tilde Se (γbar n ω) (e n ω)) | ℱ n] ≤ᵐ[Pinf]
        1)
    (hfin : avgRunLengthENNReal Pinf
      (suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h) ≠ ⊤) :
    arl_h ≤ avgRunLength Pinf (suboptCusumStoppingTime C B Sγ Sγ_tilde Se γbar e arl_h) :=
  le_avgRunLength_cusumStoppingTime_log harl hZ_meas hZ_int hZ_cond hfin

end SuboptCusumStatistic
end SuboptimalCusum

end Papers.arxiv_2101_01466
