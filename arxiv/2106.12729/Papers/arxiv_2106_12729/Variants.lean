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

public import Papers.arxiv_2106_12729.VanillaISBounds

/-!
# Off-Policy TD Variants: $Q^\pi(\lambda)$, TB$(\lambda)$, Retrace$(\lambda)$, and $Q$-Trace

Section 3.1.1–3.1.4 and Appendix C.3–C.4 of `arXiv:2106.12729v1` (*Finite-Sample Analysis of
Off-Policy TD-Learning via Generalized Bellman Operators*), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
* **$Q^\pi(\lambda)$** (`\label{co:Qpi}`, `main.tex:219-229`): ratio/modulus identities,
  finite-sample $\ell_\infty$ MSE bound `qPi_linfty_sq_bound`, and sample complexity
  `qPi_sample_complexity` with exact cancellation of $f(\gamma\lambda)^2$ to `(1 - γ)^4`.
* **$\mathrm{TB}(\lambda)$** (`\label{co:TB}`, `main.tex:231-244`): ratio/modulus identities,
  `tb_linfty_sq_bound`, and `tb_sample_complexity`.
* **$\mathrm{Retrace}(\lambda)$** (`\label{co:Retrace}`, `main.tex:246-256`): exact identity
  `ratioMax (retraceLambdaC lam π πb) = lam`, `retrace_linfty_sq_bound`,
  `retrace_sample_complexity`, and $\omega_{\mathrm{TB}} \le \omega_{\mathrm{Retrace}} \le
  \omega_{\mathrm{VanillaIS}}$.
* **$Q$-trace** (`\label{co:Qtrace}`, `main.tex:259-275`, `appendix.tex:417-427`): exact
  `ratioMax (qTraceC w π πb) = min w rmax`, automatic contraction `dMax ≤ 1`,
  `qTrace_linfty_sq_bound`, `qTrace_sample_complexity`, truncation bias bound
  `qTrace_bias_norm_le`, comparison $\omega_{\mathrm{Retrace}} \le \omega_{Q\text{-trace}}$, and the
  $|\mathcal{S}||\mathcal{A}|$ improvement over `[chen2021finite]`.

## Formalization Notes

See `README.md#formalization-notes` and `ErrataCounterexamples.lean`:
* In Algorithm 1 (`main.tex:56`), $c, \rho \ge 0$ holds by definition, so `co:Qpi`, `co:TB`,
  `co:Retrace`, and `co:Qtrace` carry the nonnegativity guards `0 ≤ lam` / `0 ≤ cbar`.
* In `main.tex:260` ($Q$-trace), $c_{\max} = \min(\bar{c}, r_{\max}) \le \bar{c}$ and
  $\rho_{\max} = \min(\bar{\rho}, r_{\max}) \le \bar{\rho}$ hold identically, with strict
  inequality when $\bar{c} > r_{\max}$ or $\bar{\rho} > r_{\max}$; `co:Qtrace` remains valid for
  all `0 ≤ cbar ≤ rbar`.
* In `main.tex:215`, $\omega_{\mathrm{VanillaIS}} = \mathcal{K}_{SA,\min}(1 - \gamma^n)$ is maximal
  among unbiased variants ($Q^\pi(\lambda)$, $\mathrm{TB}(\lambda)$, $\mathrm{Retrace}(\lambda)$,
  and $Q$-trace with $\bar{\rho} \ge r_{\max}$), though biased $Q$-trace with $D_{\rho,\max} < 1$
  can attain strictly larger $\omega$.
-/

public section

namespace Papers.arxiv_2106_12729

open scoped BigOperators Matrix ENNReal
open Finset Matrix MeasureTheory ProbabilityTheory TauCeti.Probability

section VariantHelpers

private lemma vanillaIS_variant_linfty_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c : S → A → ℝ} (hcr : IsImportanceRatios c (vanillaISC π πb))
    (hcρ : ∀ s a, c s a ≤ vanillaISC π πb s a) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) *
        omegaModulus P πb c (vanillaISC π πb) γ n /
        (Real.log (2 * (Fintype.card (S × A) : ℝ) /
          omegaModulus P πb c (vanillaISC π πb) γ n) *
          (fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    let ω := omegaModulus P πb c (vanillaISC π πb) γ n
    ∫ ξ, ‖offPolicyTDAlg R c (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - valueFunction P R π γ‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - valueFunction P R π γ‖ + ‖Q₀‖ + 1) ^ 2 * (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖valueFunction P R π γ‖ + 1) ^ 2 *
          ((fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
          α * (tauMix P πb α n : ℝ) := by
  have hD : γ * dMax πb (vanillaISC π πb) < 1 := by
    rw [dMax_vanillaISC hπ hErg.pi_pos, mul_one]; exact hγ.2
  have hfix := bellmanTargetFixedPoint_eq_valueFunction_of_vanillaISC P R π πb γ
    fun s a ↦ (hErg.pi_pos s a).ne'
  have hbd := offPolicyTDAlg_linfty_sq_bound hP hR hπb hErg hSA hcr hcρ hγ.1.le hD hn hα_pos
    hα_step Q₀ hk
  rwa [hfix] at hbd

private lemma vanillaIS_variant_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S]
    [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {c : S → A → ℝ} (hcr : IsImportanceRatios c (vanillaISC π πb))
    (hcρ : ∀ s a, c s a ≤ vanillaISC π πb s a) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} (hn : 1 ≤ n) (Q₀ : S × A → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R c (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R c (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ∂Prob ≤ ε ∧
      let ω := omegaModulus P πb c (vanillaISC π πb) γ n
      ((K + n : ℕ) : ℝ) ≤ 525320 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / ω) *
        (Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * (fSum n (γ * ratioMax c)) ^ 2 *
          (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
        ((fSum n (γ * ratioMax c)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 /
          (kSAMin P πb ^ 2 * (fSum n (γ * dMin πb c)) ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
  have hD : γ * dMax πb (vanillaISC π πb) < 1 := by
    rw [dMax_vanillaISC hπ hErg.pi_pos, mul_one]; exact hγ.2
  obtain ⟨α, hα, K, hs, hm, hc⟩ :=
    offPolicyTDAlg_sample_complexity hP hR hπb hErg hSA hcr hcρ hγ.1.le hD hn Q₀ hε
  rw [bellmanTargetFixedPoint_eq_valueFunction_of_vanillaISC P R π πb γ
    fun s a ↦ (hErg.pi_pos s a).ne'] at hs hm
  rw [dMax_vanillaISC hπ hErg.pi_pos, mul_one] at hc
  exact ⟨α, hα, K, hs, hm, hc⟩

end VariantHelpers

/-! ### 1. Finite-Sample Analysis of $Q^\pi(\lambda)$ (`co:Qpi`, `main.tex:219-229`) -/

section QPiLambda

variable {S A : Type*}

/-- Maximal trace ratio `ratioMax (qPiLambdaC lam) = lam` (`main.tex:220`). -/
lemma ratioMax_qPiLambdaC [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] (lam : ℝ) :
    ratioMax (S := S) (A := A) (qPiLambdaC lam) = lam := by
  refine le_antisymm (ratioMax_le_iff.mpr fun _ _ ↦ by rw [qPiLambdaC_apply]) ?_
  have hm := le_ratioMax (qPiLambdaC lam) (Classical.arbitrary S) (Classical.arbitrary A)
  rwa [qPiLambdaC_apply] at hm

/-- Statewise expected ratio `dVec πb (qPiLambdaC lam) s = lam` (`main.tex:220`). -/
lemma dVec_qPiLambdaC [Fintype A] {πb : Matrix S A ℝ} (hπb : IsStochasticMatrix πb) (lam : ℝ)
    (s : S) : dVec πb (qPiLambdaC lam) s = lam := by
  rw [dVec_apply]; simp_rw [qPiLambdaC_apply, ← Finset.sum_mul, hπb.row_sum s, one_mul]

/-- Diagonal matrix `dMat πb (qPiLambdaC lam) = lam • 1` (`main.tex:220`). -/
lemma dMat_qPiLambdaC [Fintype A] [DecidableEq S] [DecidableEq A] {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (lam : ℝ) : dMat πb (qPiLambdaC lam) = lam • 1 := by
  ext u v; rw [dMat_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with huv <;> [rw [dVec_qPiLambdaC hπb, mul_one]; rw [mul_zero]]

/-- Minimal expected ratio `dMin πb (qPiLambdaC lam) = lam` (`main.tex:220`). -/
lemma dMin_qPiLambdaC [Fintype S] [Fintype A] [Nonempty S] {πb : Matrix S A ℝ}
    (hπb : IsStochasticMatrix πb) (lam : ℝ) : dMin πb (qPiLambdaC lam) = lam :=
  le_antisymm ((dMin_le_dVec _ _ (Classical.arbitrary S)).trans (dVec_qPiLambdaC hπb lam _).le)
    (le_dMin_iff.mpr fun s ↦ (dVec_qPiLambdaC hπb lam s).ge)

/-- Exact modulus identity `ω = kSAMin P πb * fSum n (γ * lam) * (1 - γ)` for $Q^\pi(\lambda)$
(`main.tex:227`). -/
lemma qPi_omegaModulus_eq [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hπb : IsStochasticMatrix πb) (hπb_pos : ∀ s a, 0 < πb s a) (lam γ : ℝ) (n : ℕ) :
    omegaModulus P πb (qPiLambdaC lam) (vanillaISC π πb) γ n =
      kSAMin P πb * fSum n (γ * lam) * (1 - γ) := by
  rw [omegaModulus_def, dMin_qPiLambdaC hπb, dMax_vanillaISC hπ hπb_pos, mul_one]

/-- Importance-ratio admissibility and dominance `qPiLambdaC lam ≤ vanillaISC π πb` when
`0 ≤ lam ≤ rmin`. -/
lemma qPi_isImportanceRatios_and_le [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam : lam ≤ ratioMin (vanillaISC π πb)) :
    IsImportanceRatios (qPiLambdaC lam) (vanillaISC π πb) ∧
      ∀ s a, qPiLambdaC lam s a ≤ vanillaISC π πb s a :=
  ⟨isImportanceRatios_iff.mpr ⟨fun _ _ ↦ by rw [qPiLambdaC_apply]; exact hlam₀, fun s a ↦ by
      rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a)⟩,
   fun s a ↦ by rw [qPiLambdaC_apply]; exact hlam.trans (ratioMin_le _ s a)⟩

/-- Variance-control bound `fSum n (γ * lam) ^ 2 ≤ (1 - γ * lam)⁻¹ ^ 2` for $Q^\pi(\lambda)$
under `0 ≤ γ < 1` and `0 ≤ lam ≤ rmin` (`main.tex:229`). -/
theorem qPi_fSum_sq_le [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ}
    (hlam₀ : 0 ≤ lam) (hlam : lam ≤ ratioMin (vanillaISC π πb)) (n : ℕ) :
    fSum n (γ * lam) ^ 2 ≤ (1 - γ * lam)⁻¹ ^ 2 := by
  have hlam1 : lam ≤ 1 := hlam.trans (ratioMin_vanillaISC_le_one hπ hπb hπb_pos)
  have hγl_nn : 0 ≤ γ * lam := mul_nonneg hγ.1.le hlam₀
  have hγl_lt1 : γ * lam < 1 := (mul_le_of_le_one_right hγ.1.le hlam1).trans_lt hγ.2
  have h1γl_pos : 0 < 1 - γ * lam := sub_pos.mpr hγl_lt1
  have hf : fSum n (γ * lam) ≤ (1 - γ * lam)⁻¹ := by
    rw [fSum_eq_div n hγl_lt1.ne, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr h1γl_pos.le) (sub_le_self 1 (pow_nonneg hγl_nn n))
  exact pow_le_pow_left₀ (fSum_nonneg n hγl_nn) hf 2

/-- Contraction modulus comparison `ω_{Q^π(λ)} ≤ ω_{VanillaIS}` (`main.tex:215, 229`). -/
theorem qPi_omegaModulus_le_vanillaIS [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    [Nonempty A] (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ ratioMin (vanillaISC π πb)) (n : ℕ) :
    omegaModulus P πb (qPiLambdaC lam) (vanillaISC π πb) γ n ≤
      omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n := by
  have hvan : omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n =
      kSAMin P πb * fSum n γ * (1 - γ) := by
    rw [omegaModulus_def, dMin_vanillaISC hπ hErg.pi_pos, dMax_vanillaISC hπ hErg.pi_pos, mul_one]
  rw [qPi_omegaModulus_eq P hπ hπb hErg.pi_pos, hvan, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fSum_mono n
    (mul_nonneg hγ.1.le hlam₀) (mul_le_of_le_one_right hγ.1.le
      (hlam.trans (ratioMin_vanillaISC_le_one hπ hπb hErg.pi_pos))))
    (sub_pos.mpr hγ.2).le) (kSAMin_pos hP hπb hErg).le

/-- **Theorem**: finite-sample $\ell_\infty$ MSE bound for $Q^\pi(\lambda)$
(`main.tex:221-227`). -/
theorem qPi_linfty_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ℱ : Filtration ℕ mΩ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ ratioMin (vanillaISC π πb)) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) *
        (kSAMin P πb * fSum n (γ * lam) * (1 - γ)) / (Real.log (2 *
          (Fintype.card (S × A) : ℝ) / (kSAMin P πb * fSum n (γ * lam) * (1 - γ))) *
          (fSum n (γ * lam)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    let ω := kSAMin P πb * fSum n (γ * lam) * (1 - γ)
    ∫ ξ, ‖offPolicyTDAlg R (qPiLambdaC lam) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - valueFunction P R π γ‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - valueFunction P R π γ‖ + ‖Q₀‖ + 1) ^ 2 * (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖valueFunction P R π γ‖ + 1) ^ 2 *
          ((fSum n (γ * lam)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
          α * (tauMix P πb α n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := qPi_isImportanceRatios_and_le hπ hπb hlam₀ hlam
  have hω := qPi_omegaModulus_eq P hπ hπb hErg.pi_pos lam γ n
  have hrc := ratioMax_qPiLambdaC (S := S) (A := A) lam
  have hbd := vanillaIS_variant_linfty_sq_bound hP hR hπ hπb hErg hSA hcr hcρ hγ hn hα_pos
    (by rwa [hω, hrc]) Q₀ hk
  rwa [hω, hrc] at hbd

/-- Sample complexity bound for $Q^\pi(\lambda)$ (`\label{co:Qpi}`, `main.tex:227`), eliminating
$\lambda$ via the exact cancellation of $f(\gamma\lambda)^2$ and the upper bound
$f(\gamma\lambda) \le (1 - \gamma)^{-1}$. -/
theorem qPi_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ℱ : Filtration ℕ mΩ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ ratioMin (vanillaISC π πb)) (Q₀ : S × A → ℝ)
    {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R (qPiLambdaC lam) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R (qPiLambdaC lam) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ∂Prob ≤ ε ∧
      ((K + n : ℕ) : ℝ) ≤ 525320 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ))) *
        (Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 4) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / (kSAMin P πb * (1 - γ))) *
          (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / (kSAMin P πb * (1 - γ))) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
        ((γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / (kSAMin P πb ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := qPi_isImportanceRatios_and_le hπ hπb hlam₀ hlam
  obtain ⟨α, hα, K, hs, hm, hc⟩ :=
    vanillaIS_variant_sample_complexity hP hR hπ hπb hErg hSA hcr hcρ hγ hn Q₀ hε
  refine ⟨α, hα, K, hs, hm, ?_⟩
  let ω := kSAMin P πb * fSum n (γ * lam) * (1 - γ)
  let ω₀ := kSAMin P πb * (1 - γ); let d : ℝ := (Fintype.card (S × A) : ℝ)
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hk_pos : 0 < kSAMin P πb := kSAMin_pos hP hπb hErg
  have hd_ge1 : 1 ≤ d := Nat.one_le_cast.mpr Fintype.card_pos
  have hf1 : 1 ≤ fSum n (γ * lam) := vanillaIS_one_le_fSum hn (mul_nonneg hγ.1.le hlam₀)
  have hω_eq : omegaModulus P πb (qPiLambdaC lam) (vanillaISC π πb) γ n = ω :=
    qPi_omegaModulus_eq P hπ hπb hErg.pi_pos lam γ n
  have hω_pos : 0 < ω := by positivity
  have hω₀_pos : 0 < ω₀ := by positivity
  have hω₀_le_ω : ω₀ ≤ ω := by dsimp only [ω₀, ω]; nlinarith [mul_pos hk_pos h1γ_pos]
  have hω_le1 : ω ≤ 1 := hω_eq ▸ omegaModulus_le_one hP hπb hErg hcr hcρ hγ.1.le
    (by rw [dMax_vanillaISC hπ hErg.pi_pos, mul_one]; exact hγ.2) n
  have hf_le_inv : fSum n (γ * lam) ≤ (1 - γ)⁻¹ := by
    have h1 := fSum_mono n (mul_nonneg hγ.1.le hlam₀)
      (mul_le_of_le_one_right hγ.1.le (hlam.trans (ratioMin_vanillaISC_le_one hπ hπb hErg.pi_pos)))
    have h2 : fSum n γ ≤ (1 - γ)⁻¹ := by
      rw [fSum_eq_div n hγ.2.ne, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr h1γ_pos.le) (sub_le_self 1 (pow_nonneg hγ.1.le n))
    exact h1.trans h2
  have hf_sq_le : fSum n (γ * lam) ^ 2 ≤ 1 / (1 - γ) ^ 2 := by
    rw [one_div, ← inv_pow]; exact pow_le_pow_left₀ (by positivity) hf_le_inv 2
  have hlog1_le : Real.log (2 * d / ω) ≤ Real.log (2 * d / ω₀) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hω₀_pos hω₀_le_ω)
  have hlog1_pos : 0 ≤ Real.log (2 * d / ω) := Real.log_nonneg ((one_le_div hω_pos).mpr
    (hω_le1.trans (by linarith [hd_ge1])))
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log (2 * d / ω) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
    exact hlog2.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have hU_ge1 : 1 ≤ 131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
      Real.log (2 * d / ω) * fSum n (γ * lam) ^ 2 *
      (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL := behaviorMixingRate_pos P πb
    have hD1 : 1 ≤ 1 / (1 - γ) ^ 2 := (one_le_div (sq_pos_of_pos h1γ_pos)).mpr
      (pow_le_one₀ h1γ_pos.le (by linarith [hγ.1]))
    have hR1 : 1 ≤ (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 := one_le_pow₀ (n := 2)
      (le_add_of_nonneg_left (mul_nonneg hγ.1.le (ratioMax_nonneg fun s a ↦ by
        rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a))))
    have h1 : 1 ≤ 131328 * (behaviorMixingRate P πb + 2) * Real.log (2 * d / ω) := by
      nlinarith only [hL, hlog_ge_half]
    have hnum : 1 ≤ 131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
        Real.log (2 * d / ω) * fSum n (γ * lam) ^ 2 *
        (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 := by
      have h2 := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hn1) hD1)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hf1) hR1)
      nlinarith only [h2]
    exact (one_le_div hω_pos).mpr (hω_le1.trans hnum)
  have hlog2_nn : 0 ≤ Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) *
      (1 / (1 - γ) ^ 2) * Real.log (2 * d / ω) * fSum n (γ * lam) ^ 2 *
      (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω) + 2 :=
    add_nonneg (Real.log_nonneg hU_ge1) zero_le_two
  have hL := behaviorMixingRate_pos P πb
  have hlog1_0 : 0 ≤ Real.log (2 * d / ω₀) := hlog1_pos.trans hlog1_le
  have hlog2_le : Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
      Real.log (2 * d / ω) * fSum n (γ * lam) ^ 2 *
      (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω) ≤
      Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 4) *
      Real.log (2 * d / ω₀) * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω₀) := by
    have hnum_pos : 0 < 131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
        Real.log (2 * d / ω) * fSum n (γ * lam) ^ 2 *
        (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω := by
      have h1 : 0 < Real.log (2 * d / ω) := lt_of_lt_of_le (by norm_num) hlog_ge_half
      have h2 : 0 < fSum n (γ * lam) := fSum_pos hn (mul_nonneg hγ.1.le hlam₀)
      have h3 : 0 < γ * ratioMax (vanillaISC π πb) + 1 := by
        linarith [mul_nonneg hγ.1.le (ratioMax_nonneg (w := vanillaISC π πb) fun s a ↦ by
          rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a))]
      positivity
    refine Real.log_le_log hnum_pos ?_
    have hD4 : (1 / (1 - γ) ^ 2) * (1 / (1 - γ) ^ 2) = 1 / (1 - γ) ^ 4 := by
      field_simp [h1γ_pos.ne']
    have hpref_nn : 0 ≤ 131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) := by
      positivity
    have hnum_le : 131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * d / ω) * fSum n (γ * lam) ^ 2 *
          (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 ≤
        131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 4) *
          Real.log (2 * d / ω₀) * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hlog1_le hpref_nn) hf_sq_le (by positivity)
        (mul_nonneg hpref_nn hlog1_0)
      exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by rw [← hD4]; ring)
    exact div_le_div₀ (by positivity) hnum_le hω₀_pos hω₀_le_ω
  have hlog3_nn : 0 ≤ Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2 :=
    add_nonneg (Real.log_nonneg ((one_le_div (sq_pos_of_pos h1γ_pos)).mpr (by
      have : 1 ≤ (‖Q₀‖ + 1) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg Q₀])
      nlinarith [pow_le_one₀ (n := 2) h1γ_pos.le (by linarith [hγ.1] : 1 - γ ≤ 1)]))) zero_le_two
  have hcancel : (fSum n (γ * lam)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 /
      (kSAMin P πb ^ 2 * (fSum n (γ * lam)) ^ 2 * (1 - γ) ^ 2) =
      (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / (kSAMin P πb ^ 2 * (1 - γ) ^ 2) := by
    have hf_ne : fSum n (γ * lam) ≠ 0 := by linarith only [hf1]
    field_simp [hf_ne, hk_pos.ne', h1γ_pos.ne']
  rw [hω_eq, ratioMax_qPiLambdaC, dMin_qPiLambdaC hπb, hcancel] at hc
  have hP0_nn : 0 ≤ 525320 * (behaviorMixingRate P πb + 2) := by positivity
  have hP1 : 525320 * (behaviorMixingRate P πb + 2) * Real.log (2 * d / ω) ≤
      525320 * (behaviorMixingRate P πb + 2) * Real.log (2 * d / ω₀) :=
    mul_le_mul_of_nonneg_left hlog1_le hP0_nn
  have hP2_le : Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
        Real.log (2 * d / ω) * fSum n (γ * lam) ^ 2 *
        (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω) + 2 ≤
      Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 4) *
        Real.log (2 * d / ω₀) * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω₀) + 2 := by
    linarith [hlog2_le]
  have hP12 := mul_le_mul hP1 hP2_le hlog2_nn (mul_nonneg hP0_nn hlog1_0)
  have hP123 := mul_le_mul_of_nonneg_right hP12 hlog3_nn
  have htail_nn : 0 ≤ ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
      ((γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / (kSAMin P πb ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
    positivity
  have hfin := mul_le_mul_of_nonneg_right hP123 htail_nn
  dsimp only [ω, ω₀, d] at hc hfin ⊢
  simp only [mul_assoc] at hc hfin ⊢
  exact hc.trans hfin

end QPiLambda

/-! ### 2. Finite-Sample Analysis of $\mathrm{TB}(\lambda)$ (`co:TB`, `main.tex:231-244`) -/

section TBLambda

variable {S A : Type*}

/-- Maximal trace ratio `ratioMax (tbLambdaC lam π) = lam * ratioMax π` for `0 ≤ lam`
(`main.tex:232`). -/
lemma ratioMax_tbLambdaC [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (π : Matrix S A ℝ) {lam : ℝ} (hlam₀ : 0 ≤ lam) :
    ratioMax (tbLambdaC lam π) = lam * ratioMax π := by
  refine le_antisymm (ratioMax_le_iff.mpr fun s a ↦ ?_) ?_
  · rw [tbLambdaC_apply]; exact mul_le_mul_of_nonneg_left (le_ratioMax π s a) hlam₀
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (S × A)).Nonempty)
      (fun p : S × A ↦ π p.1 p.2)
    have hrm : ratioMax (S := S) (A := A) π = π p.1 p.2 :=
      (ratioMax_def (S := S) (A := A) (fun s a ↦ π s a)).trans hp
    have hm := le_ratioMax (tbLambdaC lam π) p.1 p.2
    rw [tbLambdaC_apply, ← hrm] at hm
    exact hm

/-- Statewise expected ratio `dVec πb (tbLambdaC lam π) s = lam * ∑ a, πb s a * π s a`
(`main.tex:232`). -/
lemma dVec_tbLambdaC [Fintype A] (π πb : Matrix S A ℝ) (lam : ℝ) (s : S) :
    dVec πb (tbLambdaC lam π) s = lam * ∑ a : A, πb s a * π s a := by
  rw [dVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [tbLambdaC_apply]; ring

/-- Importance-ratio admissibility and dominance `tbLambdaC lam π ≤ vanillaISC π πb` when
`0 ≤ lam ≤ (ratioMax πb)⁻¹`. -/
lemma tb_isImportanceRatios_and_le [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ (ratioMax πb)⁻¹) :
    IsImportanceRatios (tbLambdaC lam π) (vanillaISC π πb) ∧
      ∀ s a, tbLambdaC lam π s a ≤ vanillaISC π πb s a := by
  refine ⟨isImportanceRatios_iff.mpr ⟨
      fun s a ↦ by rw [tbLambdaC_apply]; exact mul_nonneg hlam₀ (hπ.nonneg s a),
      fun s a ↦ by rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a)⟩,
    fun s a ↦ ?_⟩
  rw [tbLambdaC_apply, vanillaISC_apply, div_eq_mul_inv, mul_comm (π s a)]
  exact mul_le_mul_of_nonneg_right
    (hlam.trans ((inv_le_inv₀ (lt_of_lt_of_le (hπb_pos s a) (le_ratioMax πb s a))
      (hπb_pos s a)).mpr (le_ratioMax πb s a))) (hπ.nonneg s a)

/-- Upper bound `dMin πb (tbLambdaC lam π) ≤ 1` when `0 ≤ lam ≤ (ratioMax πb)⁻¹`
(`main.tex:244`). -/
lemma tb_dMin_le_one [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hπb_pos : ∀ s a, 0 < πb s a) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ (ratioMax πb)⁻¹) : dMin πb (tbLambdaC lam π) ≤ 1 := by
  let s₀ := Classical.arbitrary S
  have hrm_pos : 0 < ratioMax πb := lt_of_lt_of_le (hπb_pos s₀ (Classical.arbitrary A))
    (le_ratioMax πb s₀ (Classical.arbitrary A))
  refine (dMin_le_dVec _ _ s₀).trans ?_
  rw [dVec_tbLambdaC]
  calc lam * ∑ a : A, πb s₀ a * π s₀ a
      ≤ lam * ∑ a : A, ratioMax πb * π s₀ a := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_right
          (le_ratioMax πb s₀ a) (hπ.nonneg s₀ a)) hlam₀
    _ = lam * ratioMax πb := by rw [← Finset.mul_sum, hπ.row_sum s₀, mul_one]
    _ ≤ (ratioMax πb)⁻¹ * ratioMax πb := mul_le_mul_of_nonneg_right hlam hrm_pos.le
    _ = 1 := inv_mul_cancel₀ hrm_pos.ne'

/-- Exact modulus identity `ω = kSAMin P πb * fSum n (γ * dMin πb (tbLambdaC lam π)) * (1 - γ)`
for $\mathrm{TB}(\lambda)$ (`main.tex:239`). -/
lemma tb_omegaModulus_eq [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hπb_pos : ∀ s a, 0 < πb s a) (lam γ : ℝ) (n : ℕ) :
    omegaModulus P πb (tbLambdaC lam π) (vanillaISC π πb) γ n =
      kSAMin P πb * fSum n (γ * dMin πb (tbLambdaC lam π)) * (1 - γ) := by
  rw [omegaModulus_def, dMax_vanillaISC hπ hπb_pos, mul_one]

/-- Variance-control bound `fSum n (γ * (lam * ratioMax π)) ≤ 1 / (1 - γ * lam * ratioMax π)`
when `γ * lam * ratioMax π < 1` (`main.tex:244`). -/
theorem tb_fSum_le_inv [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] (π : Matrix S A ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hπ_nn : ∀ s a, 0 ≤ π s a)
    (hgl : γ * lam * ratioMax π < 1) (n : ℕ) :
    fSum n (γ * (lam * ratioMax π)) ≤ 1 / (1 - γ * lam * ratioMax π) := by
  have hx_nn : 0 ≤ γ * lam * ratioMax π :=
    mul_nonneg (mul_nonneg hγ₀ hlam₀) (ratioMax_nonneg hπ_nn)
  have hx_lt1 : γ * (lam * ratioMax π) < 1 := by linarith [hgl]
  rw [fSum_eq_div n hx_lt1.ne, show γ * (lam * ratioMax π) = γ * lam * ratioMax π by ring]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hx_nn n)) (sub_pos.mpr hgl).le

/-- Contraction modulus comparison `ω_{TB(λ)} ≤ ω_{VanillaIS}` (`main.tex:215, 244`). -/
theorem tb_omegaModulus_le_vanillaIS [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    [Nonempty A] (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ (ratioMax πb)⁻¹) (n : ℕ) :
    omegaModulus P πb (tbLambdaC lam π) (vanillaISC π πb) γ n ≤
      omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n := by
  have hvan : omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n =
      kSAMin P πb * fSum n γ * (1 - γ) := by
    rw [omegaModulus_def, dMin_vanillaISC hπ hErg.pi_pos, dMax_vanillaISC hπ hErg.pi_pos, mul_one]
  rw [tb_omegaModulus_eq P hπ hErg.pi_pos, hvan, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fSum_mono n
    (mul_nonneg hγ.1.le (dMin_nonneg hπb.nonneg fun s a ↦ by
      rw [tbLambdaC_apply]; exact mul_nonneg hlam₀ (hπ.nonneg s a)))
    (mul_le_of_le_one_right hγ.1.le (tb_dMin_le_one hπ hErg.pi_pos hlam₀ hlam)))
    (sub_pos.mpr hγ.2).le) (kSAMin_pos hP hπb hErg).le

/-- **Theorem**: finite-sample $\ell_\infty$ MSE bound for $\mathrm{TB}(\lambda)$
(`main.tex:233-239`). -/
theorem tb_linfty_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ℱ : Filtration ℕ mΩ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ (ratioMax πb)⁻¹) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) *
        (kSAMin P πb * fSum n (γ * dMin πb (tbLambdaC lam π)) * (1 - γ)) /
        (Real.log (2 * (Fintype.card (S × A) : ℝ) /
          (kSAMin P πb * fSum n (γ * dMin πb (tbLambdaC lam π)) * (1 - γ))) *
          (fSum n (γ * (lam * ratioMax π))) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    let ω := kSAMin P πb * fSum n (γ * dMin πb (tbLambdaC lam π)) * (1 - γ)
    ∫ ξ, ‖offPolicyTDAlg R (tbLambdaC lam π) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - valueFunction P R π γ‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - valueFunction P R π γ‖ + ‖Q₀‖ + 1) ^ 2 * (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖valueFunction P R π γ‖ + 1) ^ 2 *
          ((fSum n (γ * (lam * ratioMax π))) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
          α * (tauMix P πb α n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := tb_isImportanceRatios_and_le hπ hπb hErg.pi_pos hlam₀ hlam
  have hω := tb_omegaModulus_eq P hπ hErg.pi_pos lam γ n
  have hrc := ratioMax_tbLambdaC π hlam₀
  have hbd := vanillaIS_variant_linfty_sq_bound hP hR hπ hπb hErg hSA hcr hcρ hγ hn hα_pos
    (by rwa [hω, hrc]) Q₀ hk
  rwa [hω, hrc] at hbd

/-- Sample complexity bound for $\mathrm{TB}(\lambda)$ (`\label{co:TB}`, `main.tex:240-242`). -/
theorem tb_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ℱ : Filtration ℕ mΩ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam : lam ≤ (ratioMax πb)⁻¹) (Q₀ : S × A → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R (tbLambdaC lam π) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R (tbLambdaC lam π) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ∂Prob ≤ ε ∧
      let ω := kSAMin P πb * fSum n (γ * dMin πb (tbLambdaC lam π)) * (1 - γ)
      ((K + n : ℕ) : ℝ) ≤ 525320 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / ω) *
        (Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * (fSum n (γ * (lam * ratioMax π))) ^ 2 *
          (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
        ((fSum n (γ * (lam * ratioMax π))) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 /
          (kSAMin P πb ^ 2 * (fSum n (γ * dMin πb (tbLambdaC lam π))) ^ 2 * (1 - γ) ^ 2)) *
        (n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := tb_isImportanceRatios_and_le hπ hπb hErg.pi_pos hlam₀ hlam
  obtain ⟨α, hα, K, hs, hm, hc⟩ :=
    vanillaIS_variant_sample_complexity hP hR hπ hπb hErg hSA hcr hcρ hγ hn Q₀ hε
  rw [tb_omegaModulus_eq P hπ hErg.pi_pos, ratioMax_tbLambdaC π hlam₀] at hc
  exact ⟨α, hα, K, hs, hm, hc⟩

end TBLambda

/-! ### 3. Finite-Sample Analysis of $\mathrm{Retrace}(\lambda)$ (`co:Retrace`) -/

section RetraceLambda

variable {S A : Type*}

/-- Every stochastic state has some action where `πb s a ≤ π s a`, so `retraceLambdaC` attains
maximum value `lam` when `0 ≤ lam` (`main.tex:247`). -/
lemma ratioMax_retraceLambdaC [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) {lam : ℝ} (hlam₀ : 0 ≤ lam) :
    ratioMax (retraceLambdaC lam π πb) = lam := by
  refine le_antisymm (ratioMax_le_iff.mpr fun s a ↦ ?_) ?_
  · rw [retraceLambdaC_apply]; exact mul_le_of_le_one_right hlam₀ (min_le_left 1 _)
  · let s₀ := Classical.arbitrary S
    have hex : ∃ a₀ : A, πb s₀ a₀ ≤ π s₀ a₀ := by
      by_contra h
      push Not at h
      have hlt : ∑ a : A, π s₀ a < ∑ a : A, πb s₀ a := Finset.sum_lt_sum_of_nonempty
        Finset.univ_nonempty fun a _ ↦ h a
      rw [hπ.row_sum s₀, hπb.row_sum s₀] at hlt; linarith
    obtain ⟨a₀, ha₀⟩ := hex
    have h1 : 1 ≤ π s₀ a₀ / πb s₀ a₀ := (one_le_div (hπb_pos s₀ a₀)).mpr ha₀
    have heq : retraceLambdaC lam π πb s₀ a₀ = lam := by
      rw [retraceLambdaC_apply, min_eq_left h1, mul_one]
    have hm := le_ratioMax (retraceLambdaC lam π πb) s₀ a₀
    rwa [heq] at hm

/-- Statewise expected ratio `dVec πb (retraceLambdaC lam π πb) s = lam * ∑ a, min (πb s a) (π s a)`
(`main.tex:247`). -/
lemma dVec_retraceLambdaC [Fintype A] (π : Matrix S A ℝ) {πb : Matrix S A ℝ}
    (hπb_pos : ∀ s a, 0 < πb s a) (lam : ℝ) (s : S) :
    dVec πb (retraceLambdaC lam π πb) s = lam * ∑ a : A, min (πb s a) (π s a) := by
  rw [dVec_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [retraceLambdaC_apply, show πb s a * (lam * min 1 (π s a / πb s a)) =
    lam * (πb s a * min 1 (π s a / πb s a)) by ring,
    mul_min_of_nonneg _ _ (hπb_pos s a).le, mul_one, mul_div_cancel₀ _ (hπb_pos s a).ne']

/-- Importance-ratio admissibility and dominance `retraceLambdaC lam π πb ≤ vanillaISC π πb` when
`0 ≤ lam ≤ 1`. -/
lemma retrace_isImportanceRatios_and_le [Fintype A] {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) :
    IsImportanceRatios (retraceLambdaC lam π πb) (vanillaISC π πb) ∧
      ∀ s a, retraceLambdaC lam π πb s a ≤ vanillaISC π πb s a := by
  have hρ_nn : ∀ s a, 0 ≤ vanillaISC π πb s a := fun s a ↦ by
    rw [vanillaISC_apply]; exact div_nonneg (hπ.nonneg s a) (hπb.nonneg s a)
  exact ⟨isImportanceRatios_iff.mpr ⟨
      fun s a ↦ by
        rw [retraceLambdaC_apply, ← vanillaISC_apply]
        exact mul_nonneg hlam₀ (le_min zero_le_one (hρ_nn s a)),
      hρ_nn⟩,
    fun s a ↦ by
      rw [retraceLambdaC_apply, ← vanillaISC_apply]
      exact (mul_le_of_le_one_left (le_min zero_le_one (hρ_nn s a)) hlam₁).trans
        (min_le_right _ _)⟩

/-- Exact modulus identity `ω = kSAMin P πb * fSum n (γ * dMin πb (retraceLambdaC lam π πb)) *
(1 - γ)` for $\mathrm{Retrace}(\lambda)$ (`main.tex:254`). -/
lemma retrace_omegaModulus_eq [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S] [Nonempty A]
    (P : S → A → S → ℝ) {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π)
    (hπb_pos : ∀ s a, 0 < πb s a) (lam γ : ℝ) (n : ℕ) :
    omegaModulus P πb (retraceLambdaC lam π πb) (vanillaISC π πb) γ n =
      kSAMin P πb * fSum n (γ * dMin πb (retraceLambdaC lam π πb)) * (1 - γ) := by
  rw [omegaModulus_def, dMax_vanillaISC hπ hπb_pos, mul_one]

/-- Variance-control bound `fSum n (γ * lam) ≤ (1 - γ * lam)⁻¹` for $\mathrm{Retrace}(\lambda)$
when `0 ≤ γ < 1` and `0 ≤ lam ≤ 1` (`main.tex:256`). -/
theorem retrace_fSum_le_inv {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) (n : ℕ) : fSum n (γ * lam) ≤ (1 - γ * lam)⁻¹ := by
  have hgl_lt1 : γ * lam < 1 := (mul_le_of_le_one_right hγ.1.le hlam₁).trans_lt hγ.2
  rw [fSum_eq_div n hgl_lt1.ne, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (sub_pos.mpr hgl_lt1).le)
    (sub_le_self 1 (pow_nonneg (mul_nonneg hγ.1.le hlam₀) n))

/-- Monotonicity between $\mathrm{TB}(\lambda)$ and $\mathrm{Retrace}(\lambda)$: for `0 ≤ lam`,
`tbLambdaC lam π ≤ retraceLambdaC lam π πb`, so `D_{c,min}` and `ω` are at least as large in
$\mathrm{Retrace}(\lambda)$ as in $\mathrm{TB}(\lambda)$ (`main.tex:256`). -/
theorem tb_omegaModulus_le_retrace [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    [Nonempty A] (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam₀ : 0 ≤ lam) (n : ℕ) :
    dMin πb (tbLambdaC lam π) ≤ dMin πb (retraceLambdaC lam π πb) ∧
      omegaModulus P πb (tbLambdaC lam π) (vanillaISC π πb) γ n ≤
        omegaModulus P πb (retraceLambdaC lam π πb) (vanillaISC π πb) γ n := by
  have hπ_le1 : ∀ s a, π s a ≤ 1 := fun s a ↦
    (Finset.single_le_sum (fun b _ ↦ hπ.nonneg s b) (Finset.mem_univ a)).trans_eq (hπ.row_sum s)
  have hπb_le1 : ∀ s a, πb s a ≤ 1 := fun s a ↦
    (Finset.single_le_sum (fun b _ ↦ hπb.nonneg s b) (Finset.mem_univ a)).trans_eq (hπb.row_sum s)
  have hle : ∀ s a, tbLambdaC lam π s a ≤ retraceLambdaC lam π πb s a := fun s a ↦ by
    rw [tbLambdaC_apply, retraceLambdaC_apply]
    refine mul_le_mul_of_nonneg_left (le_min (hπ_le1 s a) ?_) hlam₀
    exact (le_div_iff₀ (hErg.pi_pos s a)).mpr (mul_le_of_le_one_right (hπ.nonneg s a)
      (hπb_le1 s a))
  have hdMin : dMin πb (tbLambdaC lam π) ≤ dMin πb (retraceLambdaC lam π πb) :=
    dMin_mono hπb.nonneg hle
  refine ⟨hdMin, ?_⟩
  rw [tb_omegaModulus_eq P hπ hErg.pi_pos, retrace_omegaModulus_eq P hπ hErg.pi_pos]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fSum_mono n
    (mul_nonneg hγ.1.le (dMin_nonneg hπb.nonneg fun s a ↦ by
      rw [tbLambdaC_apply]; exact mul_nonneg hlam₀ (hπ.nonneg s a)))
    (mul_le_mul_of_nonneg_left hdMin hγ.1.le)) (kSAMin_pos hP hπb hErg).le)
    (sub_pos.mpr hγ.2).le

/-- Contraction modulus comparison `ω_{Retrace(λ)} ≤ ω_{VanillaIS}` (`main.tex:215`). -/
theorem retrace_omegaModulus_le_vanillaIS [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    [Nonempty A] (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {lam : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (n : ℕ) :
    omegaModulus P πb (retraceLambdaC lam π πb) (vanillaISC π πb) γ n ≤
      omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n := by
  obtain ⟨hcr, hcρ⟩ := retrace_isImportanceRatios_and_le hπ hπb hlam₀ hlam₁
  have hdMin : dMin πb (retraceLambdaC lam π πb) ≤ 1 :=
    (dMin_mono hπb.nonneg hcρ).trans (dMin_vanillaISC hπ hErg.pi_pos).le
  have hvan : omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n =
      kSAMin P πb * fSum n γ * (1 - γ) := by
    rw [omegaModulus_def, dMin_vanillaISC hπ hErg.pi_pos, dMax_vanillaISC hπ hErg.pi_pos, mul_one]
  rw [retrace_omegaModulus_eq P hπ hErg.pi_pos, hvan, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (fSum_mono n
    (mul_nonneg hγ.1.le (dMin_nonneg hπb.nonneg hcr.c_nonneg))
    (mul_le_of_le_one_right hγ.1.le hdMin)) (sub_pos.mpr hγ.2).le) (kSAMin_pos hP hπb hErg).le

/-- **Theorem**: finite-sample $\ell_\infty$ MSE bound for
$\mathrm{Retrace}(\lambda)$ (`main.tex:248-253`). -/
theorem retrace_linfty_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ℱ : Filtration ℕ mΩ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) *
        (kSAMin P πb * fSum n (γ * dMin πb (retraceLambdaC lam π πb)) * (1 - γ)) /
        (Real.log (2 * (Fintype.card (S × A) : ℝ) /
          (kSAMin P πb * fSum n (γ * dMin πb (retraceLambdaC lam π πb)) * (1 - γ))) *
          (fSum n (γ * lam)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    let ω := kSAMin P πb * fSum n (γ * dMin πb (retraceLambdaC lam π πb)) * (1 - γ)
    ∫ ξ, ‖offPolicyTDAlg R (retraceLambdaC lam π πb) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - valueFunction P R π γ‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - valueFunction P R π γ‖ + ‖Q₀‖ + 1) ^ 2 * (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖valueFunction P R π γ‖ + 1) ^ 2 *
          ((fSum n (γ * lam)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 *
            Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) *
          α * (tauMix P πb α n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := retrace_isImportanceRatios_and_le hπ hπb hlam₀ hlam₁
  have hω := retrace_omegaModulus_eq P hπ hErg.pi_pos lam γ n
  have hrc := ratioMax_retraceLambdaC hπ hπb hErg.pi_pos hlam₀
  have hbd := vanillaIS_variant_linfty_sq_bound hP hR hπ hπb hErg hSA hcr hcρ hγ hn hα_pos
    (by rwa [hω, hrc]) Q₀ hk
  rwa [hω, hrc] at hbd

/-- Sample complexity bound for $\mathrm{Retrace}(\lambda)$ (`\label{co:Retrace}`,
`main.tex:254`). -/
theorem retrace_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam₀ : 0 ≤ lam)
    (hlam₁ : lam ≤ 1) (Q₀ : S × A → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R (retraceLambdaC lam π πb) (vanillaISC π πb) γ n
          (fun _ ↦ α) Q₀ (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ^ 2 ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R (retraceLambdaC lam π πb) (vanillaISC π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - valueFunction P R π γ‖ ∂Prob ≤ ε ∧
      let ω := kSAMin P πb * fSum n (γ * dMin πb (retraceLambdaC lam π πb)) * (1 - γ)
      ((K + n : ℕ) : ℝ) ≤ 525320 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / ω) *
        (Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * (fSum n (γ * lam)) ^ 2 *
          (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / ω) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
        ((fSum n (γ * lam)) ^ 2 * (γ * ratioMax (vanillaISC π πb) + 1) ^ 2 / (kSAMin P πb ^ 2 *
          (fSum n (γ * dMin πb (retraceLambdaC lam π πb))) ^ 2 * (1 - γ) ^ 2)) * (n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := retrace_isImportanceRatios_and_le hπ hπb hlam₀ hlam₁
  obtain ⟨α, hα, K, hs, hm, hc⟩ :=
    vanillaIS_variant_sample_complexity hP hR hπ hπb hErg hSA hcr hcρ hγ hn Q₀ hε
  rw [retrace_omegaModulus_eq P hπ hErg.pi_pos, ratioMax_retraceLambdaC hπ hπb hErg.pi_pos hlam₀]
    at hc
  exact ⟨α, hα, K, hs, hm, hc⟩

end RetraceLambda

/-! ### 4. Finite-Sample Analysis of $Q$-Trace (`co:Qtrace`, `main.tex:259-275`, Appendix C.4) -/

section QTrace

variable {S A : Type*}

/-- Exact maximum formula `ratioMax (qTraceC w π πb) = min w (ratioMax (vanillaISC π πb))`
(cf. `main.tex:260` and `README.md#formalization-notes`). -/
lemma ratioMax_qTraceC [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (w : ℝ) (π πb : Matrix S A ℝ) :
    ratioMax (qTraceC w π πb) = min w (ratioMax (vanillaISC π πb)) := by
  refine le_antisymm (ratioMax_le_iff.mpr fun s a ↦ ?_) ?_
  · rw [qTraceC_apply, ← vanillaISC_apply]; exact min_le_min le_rfl (le_ratioMax _ s a)
  · obtain ⟨p, _, hp⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (S × A)).Nonempty)
      (fun p : S × A ↦ vanillaISC π πb p.1 p.2)
    have hrm : ratioMax (vanillaISC π πb) = vanillaISC π πb p.1 p.2 := by
      rw [ratioMax_def]; exact hp
    have hm := le_ratioMax (qTraceC w π πb) p.1 p.2
    rw [qTraceC_apply, ← vanillaISC_apply, ← hrm] at hm
    exact hm

/-- Upper bound `ratioMax (qTraceC w π πb) ≤ w` holding for every truncation level `w : ℝ`. -/
lemma ratioMax_qTraceC_le [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (w : ℝ) (π πb : Matrix S A ℝ) : ratioMax (qTraceC w π πb) ≤ w :=
  (ratioMax_qTraceC w π πb).symm ▸ min_le_left _ _

/-- Statewise expected ratio `dVec πb (qTraceC w π πb) s = ∑ a, min (w * πb s a) (π s a)`
(`main.tex:260`). -/
lemma dVec_qTraceC [Fintype A] (w : ℝ) (π : Matrix S A ℝ) {πb : Matrix S A ℝ}
    (hπb_pos : ∀ s a, 0 < πb s a) (s : S) :
    dVec πb (qTraceC w π πb) s = ∑ a : A, min (w * πb s a) (π s a) := by
  rw [dVec_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [qTraceC_apply, mul_min_of_nonneg _ _ (hπb_pos s a).le, mul_comm (πb s a) w,
    mul_div_cancel₀ _ (hπb_pos s a).ne']

/-- Universal upper bound `dMax πb (qTraceC w π πb) ≤ 1` (`main.tex:260-262`). -/
lemma dMax_qTraceC_le_one [Fintype S] [Fintype A] [Nonempty S] (w : ℝ) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb_pos : ∀ s a, 0 < πb s a) :
    dMax πb (qTraceC w π πb) ≤ 1 := dMax_le_iff.mpr fun s ↦ by
  rw [dVec_qTraceC w π hπb_pos s]
  exact (Finset.sum_le_sum fun a _ ↦ min_le_right _ _).trans_eq (hπ.row_sum s)

/-- Automatic contraction condition `γ * dMax πb (qTraceC rbar π πb) < 1` for all `γ ∈ [0, 1)`
and any `rbar : ℝ`. -/
lemma qTrace_mul_dMax_lt_one [Fintype S] [Fintype A] [Nonempty S] (rbar : ℝ) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb_pos : ∀ s a, 0 < πb s a) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) : γ * dMax πb (qTraceC rbar π πb) < 1 :=
  (mul_le_of_le_one_right hγ₀ (dMax_qTraceC_le_one rbar hπ hπb_pos)).trans_lt hγ₁

/-- Importance-ratio admissibility and dominance `qTraceC cbar π πb ≤ qTraceC rbar π πb` when
`0 ≤ cbar ≤ rbar`. -/
lemma qTrace_isImportanceRatios_and_le [Fintype A] {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) {cbar rbar : ℝ} (hc0 : 0 ≤ cbar)
    (hcr : cbar ≤ rbar) :
    IsImportanceRatios (qTraceC cbar π πb) (qTraceC rbar π πb) ∧
      ∀ s a, qTraceC cbar π πb s a ≤ qTraceC rbar π πb s a := by
  have hρ_nn : ∀ s a, 0 ≤ π s a / πb s a := fun s a ↦
    div_nonneg (hπ.nonneg s a) (hπb.nonneg s a)
  exact ⟨isImportanceRatios_iff.mpr ⟨
      fun s a ↦ by rw [qTraceC_apply]; exact le_min hc0 (hρ_nn s a),
      fun s a ↦ by rw [qTraceC_apply]; exact le_min (hc0.trans hcr) (hρ_nn s a)⟩,
    fun s a ↦ by rw [qTraceC_apply, qTraceC_apply]; exact min_le_min hcr le_rfl⟩

/-- **Theorem**: finite-sample $\ell_\infty$ MSE bound for $Q$-trace
(`main.tex:261-266`) toward the possibly biased fixed point $Q^{\pi,\rho}$. -/
theorem qTrace_linfty_sq_bound {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A] [DecidableEq A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {ℱ : Filtration ℕ mΩ}
    {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {cbar rbar : ℝ} (hc0 : 0 ≤ cbar)
    (hcr_le : cbar ≤ rbar) {α : ℝ} (hα_pos : 0 < α)
    (hα_step : α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) *
        omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n /
        (Real.log (2 * (Fintype.card (S × A) : ℝ) /
          omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) *
          (fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2))
    (Q₀ : S × A → ℝ) {k : ℕ} (hk : tauMix P πb α n ≤ k) :
    let ω := omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n
    let QStar := bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ
    ∫ ξ, ‖offPolicyTDAlg R (qTraceC cbar π πb) (qTraceC rbar π πb) γ n (fun _ ↦ α) Q₀
        (fun j ↦ SA j ξ) k - QStar‖ ^ 2 ∂Prob ≤
      2 * (‖Q₀ - QStar‖ + ‖Q₀‖ + 1) ^ 2 * (1 - ω * α / 2) ^ (k - tauMix P πb α n) +
        912 * Real.exp 1 * (3 * ‖QStar‖ + 1) ^ 2 * ((fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) / ω) * α * (tauMix P πb α n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := qTrace_isImportanceRatios_and_le hπ hπb hc0 hcr_le
  have hD := qTrace_mul_dMax_lt_one rbar hπ hErg.pi_pos hγ.1.le hγ.2
  have hω_pos := omegaModulus_pos hP hπb hErg hcr hγ.1.le hD hn
  have hω_le := omegaModulus_le_one hP hπb hErg hcr hcρ hγ.1.le hD n
  have hd_ge1 : (1 : ℝ) ≤ Fintype.card (S × A) := Nat.one_le_cast.mpr Fintype.card_pos
  have hlog_pos : 0 < Real.log (2 * (Fintype.card (S × A) : ℝ) /
      omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
    exact lt_of_lt_of_le (by norm_num) (hlog2.trans (Real.log_le_log (by norm_num)
      ((le_div_iff₀ hω_pos).mpr (by nlinarith))))
  have hc_le : fSum n (γ * ratioMax (qTraceC cbar π πb)) ≤ fSum n (γ * cbar) :=
    fSum_mono n (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.c_nonneg))
      (mul_le_mul_of_nonneg_left (ratioMax_qTraceC_le cbar π πb) hγ.1.le)
  have hρ_le : γ * ratioMax (qTraceC rbar π πb) + 1 ≤ γ * rbar + 1 := by
    linarith [mul_le_mul_of_nonneg_left (ratioMax_qTraceC_le rbar π πb) hγ.1.le]
  have hF_sq : (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 ≤ (fSum n (γ * cbar)) ^ 2 :=
    pow_le_pow_left₀ (fSum_nonneg n (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.c_nonneg))) hc_le 2
  have hR_sq : (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 ≤ (γ * rbar + 1) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.rho_nonneg)) zero_le_one)
      hρ_le 2
  have hF_pos : 0 < fSum n (γ * ratioMax (qTraceC cbar π πb)) :=
    fSum_pos hn (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.c_nonneg))
  have hR_pos : 0 < γ * ratioMax (qTraceC rbar π πb) + 1 := by
    linarith [mul_nonneg hγ.1.le (ratioMax_nonneg hcr.rho_nonneg)]
  have hden_pos : 0 < Real.log (2 * (Fintype.card (S × A) : ℝ) /
      omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) *
      (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
      (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 :=
    mul_pos (mul_pos hlog_pos (sq_pos_of_pos hF_pos)) (sq_pos_of_pos hR_pos)
  have hstep : α * (tauMix P πb α n : ℝ) ≤ (1 / 32832 : ℝ) *
      omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n /
      (Real.log (2 * (Fintype.card (S × A) : ℝ) /
        omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) *
        (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
        (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2) :=
    hα_step.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hω_pos.le) hden_pos
      (mul_le_mul (mul_le_mul_of_nonneg_left hF_sq hlog_pos.le) hR_sq (by positivity)
        (by positivity)))
  have hbd := offPolicyTDAlg_linfty_sq_bound hP hR hπb hErg hSA hcr hcρ hγ.1.le hD hn hα_pos
    hstep Q₀ hk
  have hvar_bd :
      912 * Real.exp 1 * (3 * ‖bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ‖ + 1) ^ 2 *
        ((fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
          (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 *
          Real.log (2 * (Fintype.card (S × A) : ℝ) /
            omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) /
          omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) *
        α * (tauMix P πb α n : ℝ) ≤
      912 * Real.exp 1 * (3 * ‖bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ‖ + 1) ^ 2 *
        ((fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 *
          Real.log (2 * (Fintype.card (S × A) : ℝ) /
            omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) /
          omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n) *
        α * (tauMix P πb α n : ℝ) := by
    have h0 : 0 ≤ 912 * Real.exp 1 *
        (3 * ‖bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ‖ + 1) ^ 2 := by positivity
    have h1 : (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
        (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 ≤
        (fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 :=
      mul_le_mul hF_sq hR_sq (by positivity) (by positivity)
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hlog_pos.le) hω_pos.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 h0) hα_pos.le) (Nat.cast_nonneg _)
  exact hbd.trans (add_le_add le_rfl hvar_bd)

/-- Sample complexity bound for $Q$-trace (`\label{co:Qtrace}`, `main.tex:267-270`). -/
theorem qTrace_sample_complexity {Ω S A : Type*} {mΩ : MeasurableSpace Ω} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] [Nonempty S] [Fintype A]
    [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ℱ : Filtration ℕ mΩ} {Prob : Measure Ω} [IsProbabilityMeasure Prob] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {SA : ℕ → Ω → S × A} (hSA : IsMarkovChain ℱ SA (stochasticMatrixKernel (stateActionMatrix P πb)
      (isStochasticMatrix_stateActionMatrix hP hπb).nonneg
      (isStochasticMatrix_stateActionMatrix hP hπb).row_sum) Prob)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {cbar rbar : ℝ} (hc0 : 0 ≤ cbar)
    (hcr_le : cbar ≤ rbar) (Q₀ : S × A → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ α > 0, ∃ K : ℕ,
      Real.sqrt (∫ ξ, ‖offPolicyTDAlg R (qTraceC cbar π πb) (qTraceC rbar π πb) γ n (fun _ ↦ α)
          Q₀ (fun j ↦ SA j ξ) K - bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ‖ ^ 2
          ∂Prob) ≤ ε ∧
      ∫ ξ, ‖offPolicyTDAlg R (qTraceC cbar π πb) (qTraceC rbar π πb) γ n (fun _ ↦ α) Q₀
          (fun j ↦ SA j ξ) K - bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ‖ ∂Prob ≤ ε ∧
      let ω := omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n
      let Dρ := dMax πb (qTraceC rbar π πb); let Dc := dMin πb (qTraceC cbar π πb)
      ((K + n : ℕ) : ℝ) ≤ 525320 * (behaviorMixingRate P πb + 2) * Real.log (2 *
          (Fintype.card (S × A) : ℝ) / ω) *
        (Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * (fSum n (γ * cbar)) ^ 2 *
          (γ * rbar + 1) ^ 2 / ω) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) *
        ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) *
        ((fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
          (kSAMin P πb ^ 2 * (fSum n (γ * Dc)) ^ 2 * (1 - γ * Dρ) ^ 2)) * (n : ℝ) := by
  obtain ⟨hcr, hcρ⟩ := qTrace_isImportanceRatios_and_le hπ hπb hc0 hcr_le
  have hD := qTrace_mul_dMax_lt_one rbar hπ hErg.pi_pos hγ.1.le hγ.2
  obtain ⟨α, hα, K, hs, hm, hc⟩ :=
    offPolicyTDAlg_sample_complexity hP hR hπb hErg hSA hcr hcρ hγ.1.le hD hn Q₀ hε
  refine ⟨α, hα, K, hs, hm, ?_⟩
  let ω := omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n
  let Dρ := dMax πb (qTraceC rbar π πb); let Dc := dMin πb (qTraceC cbar π πb)
  have hω_pos : 0 < ω := omegaModulus_pos hP hπb hErg hcr hγ.1.le hD hn
  have hω_le : ω ≤ 1 := omegaModulus_le_one hP hπb hErg hcr hcρ hγ.1.le hD n
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have h1D_pos : 0 < 1 - γ * Dρ := sub_pos.mpr hD
  have h1γ_le_1D : 1 - γ ≤ 1 - γ * Dρ := sub_le_sub_left
    (mul_le_of_le_one_right hγ.1.le (dMax_qTraceC_le_one rbar hπ hErg.pi_pos)) 1
  have h1D_inv : 1 / (1 - γ * Dρ) ^ 2 ≤ 1 / (1 - γ) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos h1γ_pos)
      (pow_le_pow_left₀ h1γ_pos.le h1γ_le_1D 2)
  have hc_le : fSum n (γ * ratioMax (qTraceC cbar π πb)) ≤ fSum n (γ * cbar) :=
    fSum_mono n (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.c_nonneg))
      (mul_le_mul_of_nonneg_left (ratioMax_qTraceC_le cbar π πb) hγ.1.le)
  have hρ_le : γ * ratioMax (qTraceC rbar π πb) + 1 ≤ γ * rbar + 1 := by
    linarith [mul_le_mul_of_nonneg_left (ratioMax_qTraceC_le rbar π πb) hγ.1.le]
  have hF_sq : (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 ≤ (fSum n (γ * cbar)) ^ 2 :=
    pow_le_pow_left₀ (fSum_nonneg n (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.c_nonneg))) hc_le 2
  have hR_sq : (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 ≤ (γ * rbar + 1) ^ 2 :=
    pow_le_pow_left₀ (add_nonneg (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.rho_nonneg)) zero_le_one)
      hρ_le 2
  have hF1 : 1 ≤ fSum n (γ * ratioMax (qTraceC cbar π πb)) :=
    vanillaIS_one_le_fSum hn (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.c_nonneg))
  have hR1 : 1 ≤ γ * ratioMax (qTraceC rbar π πb) + 1 :=
    le_add_of_nonneg_left (mul_nonneg hγ.1.le (ratioMax_nonneg hcr.rho_nonneg))
  have hD1_pos : 1 ≤ 1 / (1 - γ * Dρ) ^ 2 := (one_le_div (sq_pos_of_pos h1D_pos)).mpr
    (pow_le_one₀ h1D_pos.le (sub_le_self 1 (mul_nonneg hγ.1.le (dMax_nonneg hπb.nonneg
      hcr.rho_nonneg))))
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) := by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos zero_lt_two]
    have hd1 : (1 : ℝ) ≤ Fintype.card (S × A) := Nat.one_le_cast.mpr Fintype.card_pos
    exact hlog2.trans (Real.log_le_log (by norm_num) ((le_div_iff₀ hω_pos).mpr (by nlinarith)))
  have hlog1_nn : 0 ≤ Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) := by linarith only [hlog_ge]
  have hL := behaviorMixingRate_pos P πb
  have hU_ge1 : 1 ≤ 131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ * Dρ) ^ 2) *
      Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
      (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
      (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 / ω := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 ≤ 131328 * (behaviorMixingRate P πb + 2) *
        Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) := by nlinarith only [hL, hlog_ge]
    have hnum : 1 ≤ 131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ * Dρ) ^ 2) *
        Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
        (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
        (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 := by
      have h2 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hn1) hD1_pos
      have h3 := one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (n := 2) hF1) (one_le_pow₀ (n := 2) hR1)
      nlinarith only [one_le_mul_of_one_le_of_one_le h2 h3]
    exact (one_le_div hω_pos).mpr (hω_le.trans hnum)
  have hlog2_nn : 0 ≤ Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) *
      (1 / (1 - γ * Dρ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
      (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
      (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 / ω) + 2 :=
    add_nonneg (Real.log_nonneg hU_ge1) zero_le_two
  have hlog2_le : Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) *
      (1 / (1 - γ * Dρ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
      (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
      (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 / ω) ≤
      Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
      Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * (fSum n (γ * cbar)) ^ 2 *
      (γ * rbar + 1) ^ 2 / ω) := by
    refine Real.log_le_log ?_ (div_le_div_of_nonneg_right (by gcongr) hω_pos.le)
    have hlog_pos : 0 < Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) :=
      lt_of_lt_of_le (by norm_num) hlog_ge
    have hF_pos : 0 < fSum n (γ * ratioMax (qTraceC cbar π πb)) := by linarith only [hF1]
    have hR_pos : 0 < γ * ratioMax (qTraceC rbar π πb) + 1 := by linarith only [hR1]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    positivity
  have hlog3_nn : 0 ≤ Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ * Dρ) ^ 2) + 2 :=
    add_nonneg (Real.log_nonneg ((one_le_div (sq_pos_of_pos h1D_pos)).mpr (by
      have : 1 ≤ (‖Q₀‖ + 1) ^ 2 := one_le_pow₀ (by linarith [norm_nonneg Q₀])
      nlinarith [pow_le_one₀ (n := 2) h1D_pos.le (sub_le_self 1 (mul_nonneg hγ.1.le
        (dMax_nonneg hπb.nonneg hcr.rho_nonneg)))]))) zero_le_two
  have hlog3_le : Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ * Dρ) ^ 2) ≤
      Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity)
      (sq_pos_of_pos h1γ_pos) (pow_le_pow_left₀ h1γ_pos.le h1γ_le_1D 2))
  have hlog1_bd_nn : 0 ≤ 525320 * (behaviorMixingRate P πb + 2) *
      Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) := by positivity
  have hlog2_bd_le : Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) *
        (1 / (1 - γ * Dρ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
        (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
        (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 / ω) + 2 ≤
      Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
        Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * (fSum n (γ * cbar)) ^ 2 *
        (γ * rbar + 1) ^ 2 / ω) + 2 := by linarith [hlog2_le]
  have hlog3_bd_le : Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ * Dρ) ^ 2) + 2 ≤
      Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2 := by linarith [hlog3_le]
  have hP123 : 525320 * (behaviorMixingRate P πb + 2) *
        Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
        (Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) *
          (1 / (1 - γ * Dρ) ^ 2) * Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
          (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
          (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 / ω) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ * Dρ) ^ 2) + 2) ≤
      525320 * (behaviorMixingRate P πb + 2) *
        Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) *
        (Real.log (131328 * (behaviorMixingRate P πb + 2) * (n : ℝ) * (1 / (1 - γ) ^ 2) *
          Real.log (2 * (Fintype.card (S × A) : ℝ) / ω) * (fSum n (γ * cbar)) ^ 2 *
          (γ * rbar + 1) ^ 2 / ω) + 2) *
        (Real.log (16 * (‖Q₀‖ + 1) ^ 2 / (1 - γ) ^ 2) + 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hlog2_bd_le hlog1_bd_nn) hlog3_bd_le hlog3_nn
      (mul_nonneg hlog1_bd_nn (hlog2_nn.trans hlog2_bd_le))
  have hP1234 : _ * ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ * Dρ) ^ 2) ≤
      _ * ((Real.log (1 / ε) + 1) ^ 2 / ε ^ 2) * (1 / (1 - γ) ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hP123 (by positivity)) h1D_inv (by positivity)
      (mul_nonneg (mul_nonneg (mul_nonneg hlog1_bd_nn (hlog2_nn.trans hlog2_bd_le))
        (hlog3_nn.trans hlog3_bd_le)) (by positivity))
  have hfrac_le : (fSum n (γ * ratioMax (qTraceC cbar π πb))) ^ 2 *
        (γ * ratioMax (qTraceC rbar π πb) + 1) ^ 2 /
        (kSAMin P πb ^ 2 * (fSum n (γ * Dc)) ^ 2 * (1 - γ * Dρ) ^ 2) ≤
      (fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
        (kSAMin P πb ^ 2 * (fSum n (γ * Dc)) ^ 2 * (1 - γ * Dρ) ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul hF_sq hR_sq (by positivity) (by positivity))
      (by positivity)
  have hfin := mul_le_mul_of_nonneg_right (mul_le_mul hP1234 hfrac_le (by positivity)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlog1_bd_nn (hlog2_nn.trans hlog2_bd_le))
      (hlog3_nn.trans hlog3_bd_le)) (by positivity)) (by positivity))) (Nat.cast_nonneg n)
  exact hc.trans hfin

/-- Truncation bias bound for $Q$-trace (`main.tex:272`, citing `prop:H_rho` (1)):
$\|Q^\pi - Q^{\pi,\rho}\|_\infty \le \frac{\gamma \max_s \sum_a \max(0, \pi(a\mid s) -
\bar{\rho}\pi_b(a\mid s))}{(1 - \gamma)(1 - \gamma D_{\rho,\max})}$. -/
theorem qTrace_bias_norm_le [Fintype S] [Fintype A] [Nonempty S] {P : S → A → S → ℝ}
    (hP : IsMDPTransitionKernel P) {R : S → A → ℝ} (hR : IsRewardFunction R)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hπb_pos : ∀ s a, 0 < πb s a) {rbar : ℝ} (hr0 : 0 ≤ rbar) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ‖valueFunction P R π γ - bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ‖ ≤
      (γ * Finset.univ.sup' Finset.univ_nonempty
        (fun s : S ↦ ∑ a : A, max 0 (π s a - rbar * πb s a))) /
        ((1 - γ) * (1 - γ * dMax πb (qTraceC rbar π πb))) := by
  have hρ : ∀ s a, 0 ≤ qTraceC rbar π πb s a := fun s a ↦ by
    rw [qTraceC_apply]; exact le_min hr0 (div_nonneg (hπ.nonneg s a) (hπb.nonneg s a))
  have hD := qTrace_mul_dMax_lt_one rbar hπ hπb_pos hγ.1.le hγ.2
  have hbd := valueFunction_sub_bellmanTargetFixedPoint_norm_le hP hR hπ hπb hρ hγ.1.le hγ.2 hD
  have heq : (fun s : S ↦ ∑ a : A, |π s a - πb s a * qTraceC rbar π πb s a|) =
      fun s : S ↦ ∑ a : A, max 0 (π s a - rbar * πb s a) := by
    ext s; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [qTraceC_apply, mul_min_of_nonneg _ _ (hπb_pos s a).le, mul_comm (πb s a) rbar,
      mul_div_cancel₀ _ (hπb_pos s a).ne', abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    rcases le_total (rbar * πb s a) (π s a) with h | h
    · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    · rw [min_eq_right h, sub_self, max_eq_left (sub_nonpos.mpr h)]
  rwa [heq] at hbd

/-- Zero bias in $Q$-trace whenever `ratioMax (vanillaISC π πb) ≤ rbar` (`main.tex:272`). -/
theorem qTrace_bellmanTargetFixedPoint_eq_valueFunction_of_ratioMax_le [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (P : S → A → S → ℝ) (R : S → A → ℝ) {π πb : Matrix S A ℝ}
    (hπb_pos : ∀ s a, 0 < πb s a) {rbar : ℝ} (hr : ratioMax (vanillaISC π πb) ≤ rbar) (γ : ℝ) :
    bellmanTargetFixedPoint P R πb (qTraceC rbar π πb) γ = valueFunction P R π γ := by
  refine bellmanTargetFixedPoint_eq_valueFunction P R π πb (qTraceC rbar π πb) γ fun s a ↦ ?_
  rw [qTraceC_apply, ← vanillaISC_apply,
    min_eq_right ((le_ratioMax (vanillaISC π πb) s a).trans hr),
    vanillaISC_apply, mul_div_cancel₀ _ (hπb_pos s a).ne']

/-- Monotonicity $\omega_{\mathrm{Retrace}(\lambda)} \le \omega_{Q\text{-trace}}$ for
`lam ∈ [0, 1]` and `1 ≤ cbar ≤ rbar` (covering `cbar = 1 ≤ rbar`, `main.tex:272`). -/
theorem retrace_omegaModulus_le_qTrace [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    [Nonempty A] (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {lam cbar rbar : ℝ} (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ 1)
    (hc1 : 1 ≤ cbar) (hcr : cbar ≤ rbar) (n : ℕ) :
    omegaModulus P πb (retraceLambdaC lam π πb) (vanillaISC π πb) γ n ≤
      omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n := by
  have hcr_ret := (retrace_isImportanceRatios_and_le hπ hπb hlam₀ hlam₁).1
  have hcr_qt := (qTrace_isImportanceRatios_and_le hπ hπb (zero_le_one.trans hc1) hcr).1
  have hc_le : ∀ s a, retraceLambdaC lam π πb s a ≤ qTraceC cbar π πb s a := fun s a ↦ by
    rw [retraceLambdaC_apply, qTraceC_apply]
    exact (mul_le_of_le_one_left (le_min zero_le_one (div_nonneg (hπ.nonneg s a)
      (hπb.nonneg s a))) hlam₁).trans (min_le_min hc1 le_rfl)
  have hdMin_le : dMin πb (retraceLambdaC lam π πb) ≤ dMin πb (qTraceC cbar π πb) :=
    dMin_mono hπb.nonneg hc_le
  have hρ_le : ∀ s a, qTraceC rbar π πb s a ≤ vanillaISC π πb s a := fun s a ↦ by
    rw [qTraceC_apply, vanillaISC_apply]; exact min_le_right _ _
  have hdMax_le : dMax πb (qTraceC rbar π πb) ≤ dMax πb (vanillaISC π πb) :=
    dMax_le_iff.mpr fun s ↦ (dVec_mono hπb.nonneg hρ_le s).trans (dVec_le_dMax _ _ s)
  have hD_qt : γ * dMax πb (qTraceC rbar π πb) < 1 :=
    qTrace_mul_dMax_lt_one rbar hπ hErg.pi_pos hγ.1.le hγ.2
  have hD_ret : γ * dMax πb (vanillaISC π πb) < 1 := by
    rw [dMax_vanillaISC hπ hErg.pi_pos, mul_one]; exact hγ.2
  rw [omegaModulus_def, omegaModulus_def, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul
    (fSum_mono n (mul_nonneg hγ.1.le (dMin_nonneg hπb.nonneg hcr_ret.c_nonneg))
      (mul_le_mul_of_nonneg_left hdMin_le hγ.1.le))
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hdMax_le hγ.1.le) 1)
    (sub_pos.mpr hD_ret).le (fSum_nonneg n (mul_nonneg hγ.1.le
      (dMin_nonneg hπb.nonneg hcr_qt.c_nonneg)))) (kSAMin_pos hP hπb hErg).le

/-- Unbiased $Q$-trace contraction modulus comparison
$\omega_{Q\text{-trace}} \le \omega_{\mathrm{VanillaIS}}$ whenever `ratioMax (vanillaISC π πb) ≤
rbar` (`main.tex:215`). -/
theorem qTrace_omegaModulus_le_vanillaIS_of_ratioMax_le [Fintype S] [DecidableEq S] [Fintype A]
    [Nonempty S] [Nonempty A] (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P)
    {π πb : Matrix S A ℝ} (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb)
    (hErg : IsBehaviorErgodic P πb) {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {cbar rbar : ℝ}
    (hc0 : 0 ≤ cbar) (hcr : cbar ≤ rbar) (hr : ratioMax (vanillaISC π πb) ≤ rbar) (n : ℕ) :
    omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n ≤
      omegaModulus P πb (vanillaISC π πb) (vanillaISC π πb) γ n := by
  have hcr_qt := (qTrace_isImportanceRatios_and_le hπ hπb hc0 hcr).1
  have hr_eq : qTraceC rbar π πb = vanillaISC π πb := funext fun s ↦ funext fun a ↦ by
    rw [qTraceC_apply, ← vanillaISC_apply,
      min_eq_right ((le_ratioMax (vanillaISC π πb) s a).trans hr)]
  have hc_le : ∀ s a, qTraceC cbar π πb s a ≤ vanillaISC π πb s a := fun s a ↦ by
    rw [qTraceC_apply, ← vanillaISC_apply]; exact min_le_right _ _
  have hdMin_le : dMin πb (qTraceC cbar π πb) ≤ dMin πb (vanillaISC π πb) :=
    dMin_mono hπb.nonneg hc_le
  rw [omegaModulus_def, omegaModulus_def, hr_eq, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (fSum_mono n (mul_nonneg hγ.1.le (dMin_nonneg hπb.nonneg hcr_qt.c_nonneg))
      (mul_le_mul_of_nonneg_left hdMin_le hγ.1.le))
    (by rw [dMax_vanillaISC hπ hErg.pi_pos, mul_one]; exact (sub_pos.mpr hγ.2).le))
    (kSAMin_pos hP hπb hErg).le

/-- Quantitative $|\mathcal{S}||\mathcal{A}|$ sample-complexity improvement of `co:Qtrace` over
`[chen2021finite]` (`main.tex:274`, `appendix.tex:417-427`): the missing `ω⁻¹` factor in
`[chen2021finite]` satisfies `|S||A| ≤ kSAMin⁻¹ ≤ ω⁻¹`, so the `[chen2021finite]` complexity bound
with `kSAMin^3 * fSum^3 * (1 - γ D_{ρ,max})^3` exceeds the `co:Qtrace` bound by at least a factor
of `|S||A|`. -/
theorem qTrace_chen2021_improvement [Fintype S] [DecidableEq S] [Fintype A] [Nonempty S]
    [Nonempty A] (P : S → A → S → ℝ) (hP : IsMDPTransitionKernel P) {π πb : Matrix S A ℝ}
    (hπ : IsStochasticMatrix π) (hπb : IsStochasticMatrix πb) (hErg : IsBehaviorErgodic P πb)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {cbar rbar : ℝ} (hc0 : 0 ≤ cbar)
    (hcr_le : cbar ≤ rbar) :
    let ω := omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n
    let Dc := dMin πb (qTraceC cbar π πb); let Dρ := dMax πb (qTraceC rbar π πb)
    ((Fintype.card (S × A) : ℝ) ≤ (kSAMin P πb)⁻¹ ∧ (kSAMin P πb)⁻¹ ≤ ω⁻¹) ∧
      (Fintype.card (S × A) : ℝ) * ((fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
          (kSAMin P πb ^ 2 * (fSum n (γ * Dc)) ^ 2 * (1 - γ * Dρ) ^ 2 * (1 - γ) ^ 2)) ≤
        (fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
          (kSAMin P πb ^ 3 * (fSum n (γ * Dc)) ^ 3 * (1 - γ * Dρ) ^ 3 * (1 - γ) ^ 2) := by
  obtain ⟨hcr, hcρ⟩ := qTrace_isImportanceRatios_and_le hπ hπb hc0 hcr_le
  have hD := qTrace_mul_dMax_lt_one rbar hπ hErg.pi_pos hγ.1.le hγ.2
  have hk_pos : 0 < kSAMin P πb := kSAMin_pos hP hπb hErg
  have hω_pos : 0 < omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n :=
    omegaModulus_pos hP hπb hErg hcr hγ.1.le hD hn
  have hcard_pos : (0 : ℝ) < Fintype.card (S × A) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 : (Fintype.card (S × A) : ℝ) ≤ (kSAMin P πb)⁻¹ := by
    rw [← inv_inv (Fintype.card (S × A) : ℝ)]
    exact inv_anti₀ hk_pos (kSAMin_le_inv_card hP hπb hErg)
  have hω_le_k : omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n ≤ kSAMin P πb := by
    have hf1 : fSum n (γ * dMin πb (qTraceC cbar π πb)) * (1 - γ * dMax πb (qTraceC rbar π πb)) ≤
        1 := by
      have hc_le_ρ : dMin πb (qTraceC cbar π πb) ≤ dMax πb (qTraceC rbar π πb) :=
        (dMin_le_dMax _ _).trans (dMax_le_iff.mpr fun s ↦
          (dVec_mono hπb.nonneg hcρ s).trans (dVec_le_dMax _ _ s))
      have h1D : 0 < 1 - γ * dMax πb (qTraceC rbar π πb) := sub_pos.mpr hD
      calc _ ≤ fSum n (γ * dMax πb (qTraceC rbar π πb)) *
              (1 - γ * dMax πb (qTraceC rbar π πb)) :=
            mul_le_mul_of_nonneg_right (fSum_mono n (mul_nonneg hγ.1.le
              (dMin_nonneg hπb.nonneg hcr.c_nonneg)) (mul_le_mul_of_nonneg_left hc_le_ρ hγ.1.le))
              h1D.le
        _ = 1 - (γ * dMax πb (qTraceC rbar π πb)) ^ n := by
            rw [fSum_eq_div n hD.ne, div_mul_cancel₀ _ h1D.ne']
        _ ≤ 1 := sub_le_self 1 (pow_nonneg (mul_nonneg hγ.1.le
            (dMax_nonneg hπb.nonneg hcr.rho_nonneg)) n)
    rw [omegaModulus_def, mul_assoc]
    exact mul_le_of_le_one_right hk_pos.le hf1
  have h2 : (kSAMin P πb)⁻¹ ≤ (omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n)⁻¹ :=
    inv_anti₀ hω_pos hω_le_k
  refine ⟨⟨h1, h2⟩, ?_⟩
  let Dc := dMin πb (qTraceC cbar π πb); let Dρ := dMax πb (qTraceC rbar π πb)
  have hf_pos : 0 < fSum n (γ * Dc) := fSum_pos hn (mul_nonneg hγ.1.le
    (dMin_nonneg hπb.nonneg hcr.c_nonneg))
  have h1D_pos : 0 < 1 - γ * Dρ := sub_pos.mpr hD
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ.2
  have hnum_nn : 0 ≤ (fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 := by positivity
  have hmul_eq :
      (omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n)⁻¹ *
        ((fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
          (kSAMin P πb ^ 2 * (fSum n (γ * Dc)) ^ 2 * (1 - γ * Dρ) ^ 2 * (1 - γ) ^ 2)) =
      (fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
        (kSAMin P πb ^ 3 * (fSum n (γ * Dc)) ^ 3 * (1 - γ * Dρ) ^ 3 * (1 - γ) ^ 2) := by
    dsimp only [Dc, Dρ] at *
    rw [omegaModulus_def]
    field_simp [hk_pos.ne', hf_pos.ne', h1D_pos.ne', h1γ_pos.ne']
  calc (Fintype.card (S × A) : ℝ) * ((fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
          (kSAMin P πb ^ 2 * (fSum n (γ * Dc)) ^ 2 * (1 - γ * Dρ) ^ 2 * (1 - γ) ^ 2))
      ≤ (omegaModulus P πb (qTraceC cbar π πb) (qTraceC rbar π πb) γ n)⁻¹ *
          ((fSum n (γ * cbar)) ^ 2 * (γ * rbar + 1) ^ 2 /
            (kSAMin P πb ^ 2 * (fSum n (γ * Dc)) ^ 2 * (1 - γ * Dρ) ^ 2 * (1 - γ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    _ = _ := hmul_eq

end QTrace

end Papers.arxiv_2106_12729

end
