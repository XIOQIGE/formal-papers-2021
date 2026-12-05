module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, "On the prescribed-time
   attractivity and frozen-time eigenvalues of linear time-varying systems", arXiv:2112.12120
   (v1), https://arxiv.org/abs/2112.12120, DOI:
   https://doi.org/10.1016/j.automatica.2022.110173. Original paper copyright (c) 2021 Amir
   Shakouri, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2112_12120.Defs

/-!
# Logarithmic-Norm Trajectory Bounds and Singularity Necessity

This module formalizes Section 3 Part 1 (Lemma 1 through Remark 3) of Amir
Shakouri, *"On the prescribed-time attractivity and frozen-time eigenvalues of linear time-varying
systems"* (`arXiv:2112.12120v1`):

1. **Lemma 1** (`\eqref{eq:lem:1-1}`): two-sided Coppel–Lozinskii logarithmic-norm
   trajectory bounds (`ltv_norm_le_and_ge_exp_integral_lpLogNorm`), together with the scalar witness
   `exists_lem1_counterexample_of_minus_sign_logNorm` showing that Lemma 1 requires the standard
   `+hM` logarithmic norm convention rather than the `-hM` sign printed in `\eqref{eq:note-1}`.
2. **Theorem 1** (`\eqref{eq:th:1-1}`–`\eqref{eq:th:1-3}`): sufficient integral
   condition `isPTAAt_of_tendsto_integral_lpLogNorm_atBot`, unconditional integral necessity
   `tendsto_integral_lpLogNorm_neg_atTop_of_isPTAAt`, and pointwise necessary divergence
   conditions (`exists_diag_tendsto_atBot_of_isPTAAt`, `tendsto_lpLogNorm_neg_atTop_of_isPTAAt`,
   `tendsto_norm_toLpCLM_atTop_of_isPTAAt`).
3. **Corollary 1**: singularity necessity (`isSingularAt_of_isPTAAt`,
   `not_isPTAAt_of_isNonsingularAt`, `not_isPTAAt_of_bounded_entries`) and controller/observer gain
   divergence and unboundedness (`tendsto_feedbackGain_norm_atTop_of_isPTAAt`,
   `tendsto_observerGain_norm_atTop_of_isPTAAt`, `not_isPTAAt_feedback_of_bounded_entries`,
   `not_isPTAAt_observer_of_bounded_entries`).
4. **Remarks 1–3** (`root.tex:175-187`, , ): the oscillatory scalar
   PTA counterexample (`remark1OscillatoryCoeff`, `remark1Matrix`, with sequences diverging to
   both `+∞` and `-∞`), the Hurwitz non-PTA diagonal counterexample (`remark2Matrix`), and the
   symmetric and eventually symmetric spectral PTA criteria
   (`isPTAAt_of_isSymm_of_tendsto_integral_spectralAbscissa_atBot`,
   `isPTAAt_of_eventually_isSymm_of_tendsto_integral_spectralAbscissa_atBot`).

## Main declarations

* `Papers.arxiv_2112_12120.ltv_norm_le_and_ge_exp_integral_lpLogNorm`,
  `Papers.arxiv_2112_12120.exists_lem1_counterexample_of_minus_sign_logNorm`.
* `Papers.arxiv_2112_12120.isPTAAt_of_tendsto_integral_lpLogNorm_atBot`,
  `Papers.arxiv_2112_12120.tendsto_integral_lpLogNorm_neg_atTop_of_isPTAAt`,
  `Papers.arxiv_2112_12120.exists_diag_tendsto_atBot_of_isPTAAt`,
  `Papers.arxiv_2112_12120.tendsto_lpLogNorm_neg_atTop_of_isPTAAt`,
  `Papers.arxiv_2112_12120.tendsto_norm_toLpCLM_atTop_of_isPTAAt`.
* `Papers.arxiv_2112_12120.isSingularAt_of_isPTAAt`,
  `Papers.arxiv_2112_12120.not_isPTAAt_of_isNonsingularAt`,
  `Papers.arxiv_2112_12120.not_isPTAAt_of_bounded_entries`,
  `Papers.arxiv_2112_12120.tendsto_feedbackGain_norm_atTop_of_isPTAAt`,
  `Papers.arxiv_2112_12120.tendsto_observerGain_norm_atTop_of_isPTAAt`,
  `Papers.arxiv_2112_12120.not_isPTAAt_feedback_of_bounded_entries`,
  `Papers.arxiv_2112_12120.not_isPTAAt_observer_of_bounded_entries`.
* `Papers.arxiv_2112_12120.remark1OscillatoryCoeff`, `Papers.arxiv_2112_12120.remark1Matrix`,
  `Papers.arxiv_2112_12120.isPTAAt_remark1Matrix`,
  `Papers.arxiv_2112_12120.not_hasEntryAbsLimitsAt_remark1Matrix`,
  `Papers.arxiv_2112_12120.not_tendsto_lpLogNorm_neg_remark1Matrix_atTop`,
  `Papers.arxiv_2112_12120.not_tendsto_norm_toLpCLM_remark1Matrix_atTop`,
  `Papers.arxiv_2112_12120.exists_seq_remark1_tendsto_atTop`,
  `Papers.arxiv_2112_12120.exists_seq_remark1_tendsto_atBot`.
* `Papers.arxiv_2112_12120.remark2Matrix`,
  `Papers.arxiv_2112_12120.isHurwitzStable_remark2Matrix`,
  `Papers.arxiv_2112_12120.spectralAbscissa_remark2Matrix_eq_neg_one`,
  `Papers.arxiv_2112_12120.tendsto_norm_toLpCLM_remark2Matrix_atTop`,
  `Papers.arxiv_2112_12120.not_isPTAAt_remark2Matrix`.
* `Papers.arxiv_2112_12120.isPTAAt_of_isSymm_of_tendsto_integral_spectralAbscissa_atBot`,
  and
`Papers.arxiv_2112_12120.isPTAAt_of_eventually_isSymm_of_tendsto_integral_spectralAbscissa_atBot`
  (eventually symmetric criterion).

## Source correspondence

* Source paper: `arXiv:2112.12120v1`, `root.tex`.
*  (`\eqref{eq:lem:1-1}`): `ltv_norm_le_and_ge_exp_integral_lpLogNorm`,
  `exists_lem1_counterexample_of_minus_sign_logNorm`.
*  (`\eqref{eq:th:1-1}`–`\eqref{eq:th:1-3}`):
  `isPTAAt_of_tendsto_integral_lpLogNorm_atBot`,
  `tendsto_integral_lpLogNorm_neg_atTop_of_isPTAAt`, `exists_diag_tendsto_atBot_of_isPTAAt`,
  `tendsto_lpLogNorm_neg_atTop_of_isPTAAt`, `tendsto_norm_toLpCLM_atTop_of_isPTAAt`.
* : `isSingularAt_of_isPTAAt`, `not_isPTAAt_of_isNonsingularAt`,
  `not_isPTAAt_of_bounded_entries`, `tendsto_feedbackGain_norm_atTop_of_isPTAAt`,
  `tendsto_observerGain_norm_atTop_of_isPTAAt`, `not_isPTAAt_feedback_of_bounded_entries`,
  `not_isPTAAt_observer_of_bounded_entries`.
* Remark 1, , and : `remark1Matrix`, `remark2Matrix`,
  `isPTAAt_of_isSymm_of_tendsto_integral_spectralAbscissa_atBot`,
  `isPTAAt_of_eventually_isSymm_of_tendsto_integral_spectralAbscissa_atBot`.
-/

public section

namespace Papers.arxiv_2112_12120

open Filter Function MeasureTheory Set
open scoped ENNReal Matrix NNReal Topology

/-! ### Lemma 1 and Theorem 1: Coppel–Lozinskii Bounds and Singularity Necessity -/

section Lemma1AndTheorem1

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]

private lemma hasDerivWithinAt_pi_iff {κ : Type*} [Finite κ] {φ : ℝ → κ → ℝ} {φ' : κ → ℝ}
    {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt φ φ' s t ↔ ∀ i, HasDerivWithinAt (fun r ↦ φ r i) (φ' i) s t := by
  cases nonempty_fintype κ
  rw [hasDerivWithinAt_iff_tendsto_slope, tendsto_pi_nhds]
  refine forall_congr' fun i ↦ ?_
  rw [hasDerivWithinAt_iff_tendsto_slope]
  rfl

/-- **Lemma 1** (`\eqref{eq:lem:1-1}`): two-sided Coppel–Lozinskii
logarithmic-norm trajectory bounds for a classical solution `x` of `x'(t) = A(t, τ) *ᵥ x(t)` on
`[0, τ)`. -/
theorem ltv_norm_le_and_ge_exp_integral_lpLogNorm {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) {x : ℝ → ι → ℝ}
    (hx : IsLTVSolutionOn A τ x) {t : ℝ} (ht : t ∈ Ico 0 τ) :
    ‖WithLp.toLp p (x 0)‖ * Real.exp (-∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (-A s τ)) ≤
        ‖WithLp.toLp p (x t)‖ ∧
      ‖WithLp.toLp p (x t)‖ ≤
        ‖WithLp.toLp p (x 0)‖ * Real.exp (∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (A s τ)) := by
  rw [isLTVSolutionOn_iff] at hx
  let E := WithLp p (ι → ℝ)
  let e := (PiLp.continuousLinearEquiv p ℝ (fun _ : ι ↦ ℝ)).symm
  let z : ℝ → E := fun s ↦ WithLp.toLp p (x s)
  let M : ℝ → E →L[ℝ] E := fun s ↦ Matrix.toLpCLM p (A s τ)
  have hsub : Icc 0 t ⊆ Ico 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hM_cont : ContinuousOn M (Icc 0 t) :=
    (Matrix.continuous_toLpCLM p).comp_continuousOn (hA.mono hsub)
  have hM_meas : AEStronglyMeasurable M (volume.restrict (Icc 0 t)) :=
    hM_cont.aestronglyMeasurable measurableSet_Icc
  have hM_int : IntegrableOn (fun s ↦ ‖M s‖) (Icc 0 t) :=
    (continuous_norm.comp_continuousOn hM_cont).integrableOn_Icc
  have hx_cont : ContinuousOn x (Ico 0 τ) := fun s hs ↦ (hx s hs).continuousWithinAt
  have hz_cont : ContinuousOn z (Icc 0 t) :=
    e.continuous.comp_continuousOn (hx_cont.mono hsub)
  have hz_deriv_Ioo : ∀ s ∈ Ioo 0 t, HasDerivAt z (M s (z s)) s := fun s hs ↦ by
    have hs_mem : s ∈ Ico 0 τ := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hnhds : Ico 0 τ ∈ 𝓝 s := Ico_mem_nhds hs.1 (hs.2.trans ht.2)
    have hdx : HasDerivAt x (A s τ *ᵥ x s) s := (hx s hs_mem).hasDerivAt hnhds
    have hd := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hdx
    exact hd.congr_deriv (Matrix.toLpCLM_apply p (A s τ) (z s)).symm
  have hMz_cont : ContinuousOn (fun s ↦ M s (z s)) (Icc 0 t) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn (hM_cont.prodMk hz_cont)
  have hz_int_eq : ∀ r ∈ Icc 0 t, z r = z 0 + ∫ s in (0 : ℝ)..r, M s (z s) := fun r hr ↦ by
    have hsub_r : Icc 0 r ⊆ Icc 0 t := Icc_subset_Icc_right hr.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hz_cont.mono hsub_r)
      (fun s hs ↦ hz_deriv_Ioo s ⟨hs.1, hs.2.trans_le hr.2⟩)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hMz_cont.mono hsub_r).integrableOn_Icc)
    rw [hftc, add_sub_cancel]
  obtain ⟨hz_ac, hz_ae⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      ht.1 hMz_cont.integrableOn_Icc).mpr hz_int_eq
  have hbounds := ODE.norm_le_and_ge_exp_integral_logNorm ht.1 hM_meas hM_int hz_ac hz_ae t
    ⟨ht.1, le_rfl⟩
  have hneg : ∀ s, (-M s).logNorm = Matrix.lpLogNorm p (-A s τ) := fun s ↦ by
    rw [Matrix.lpLogNorm_def, Matrix.toLpCLM_neg]
  simpa only [z, M, Matrix.lpLogNorm_def, hneg] using hbounds

/-- Explicit scalar counterexample (`A = 1`, `x(t) = e^t`) showing that replacing `μ_2(A)` in the
Coppel–Lozinskii upper bound by the negated logarithmic norm `μ_2(-A)` from `\eqref{eq:note-1}`
violates the upper inequality of Lemma 1 (`\eqref{eq:lem:1-1}`). -/
theorem exists_lem1_counterexample_of_minus_sign_logNorm :
    ∃ (A : ℝ → ℝ → Matrix (Fin 1) (Fin 1) ℝ) (x : ℝ → Fin 1 → ℝ),
      IsLTVSolutionOn A 2 x ∧
        ‖WithLp.toLp 2 (x 0)‖ *
          Real.exp (∫ s in (0 : ℝ)..1, Matrix.lpLogNorm 2 (-A s 2)) <
          ‖WithLp.toLp 2 (x 1)‖ := by
  refine ⟨fun _ _ ↦ 1, fun t _ ↦ Real.exp t, ?_, ?_⟩
  · rw [isLTVSolutionOn_iff]
    intro t _
    rw [hasDerivWithinAt_pi_iff]
    intro i
    have hmul : ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ fun _ : Fin 1 ↦ Real.exp t) i = Real.exp t := by
      simp
    rw [hmul]
    exact (Real.hasDerivAt_exp t).hasDerivWithinAt
  · have hneg1 : -(1 : Matrix (Fin 1) (Fin 1) ℝ) = Matrix.diagonal (fun _ : Fin 1 ↦ (-1 : ℝ)) := by
      ext i j
      fin_cases i
      fin_cases j
      simp
    have hlog : Matrix.lpLogNorm 2 (-(1 : Matrix (Fin 1) (Fin 1) ℝ)) = -1 := by
      rw [hneg1, Matrix.lpLogNorm_diagonal]
      simp
    have hnorm : ∀ t : ℝ, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ Real.exp t)‖ = Real.exp t := fun t ↦ by
      rw [PiLp.norm_eq_of_L2]
      simp [Real.sqrt_sq (Real.exp_pos t).le]
    rw [hnorm 0, hnorm 1, Real.exp_zero, one_mul]
    simp only [hlog, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    exact Real.exp_lt_exp.mpr (by norm_num)

/-- **Theorem 1 (sufficiency)** (`\eqref{eq:th:1-1}`): if `A(·, τ)` is continuous on
`[0, τ)` and `∫_0^t μ_p(A(s, τ)) ds → -∞` as `t → τ⁻`, then the system `x' = A(t, τ) x` is
prescribed-time attractive at `τ`. -/
theorem isPTAAt_of_tendsto_integral_lpLogNorm_atBot {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hτ : 0 < τ) (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ))
    (hint : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (A s τ)) (𝓝[<] τ) atBot) :
    IsPTAAt A τ := by
  rw [isPTAAt_iff_tendsto_lp_norm p]
  refine ⟨hτ, fun x hx ↦ ?_⟩
  have hexp :
      Tendsto (fun t ↦ ‖WithLp.toLp p (x 0)‖ *
        Real.exp (∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (A s τ))) (𝓝[<] τ) (𝓝 0) := by
    have h1 := (Real.tendsto_exp_atBot.comp hint).const_mul ‖WithLp.toLp p (x 0)‖
    rwa [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp
  filter_upwards [Ico_mem_nhdsLT hτ] with t ht
  exact (ltv_norm_le_and_ge_exp_integral_lpLogNorm p hA hx ht).2

private lemma exists_lower_bound_on_Ico_of_not_tendsto_atBot {f : ℝ → ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hf_cont : ContinuousOn f (Ico 0 τ))
    (hlim : (∃ L : ℝ, Tendsto (fun t ↦ |f t|) (𝓝[<] τ) (𝓝 L)) ∨
      Tendsto (fun t ↦ |f t|) (𝓝[<] τ) atTop)
    (hnot_bot : ¬ Tendsto f (𝓝[<] τ) atBot) :
    ∃ C : ℝ, ∀ t ∈ Ico 0 τ, C ≤ f t := by
  have hev_lb : ∃ B : ℝ, ∀ᶠ t in 𝓝[<] τ, B ≤ f t := by
    rcases hlim with ⟨L, hL⟩ | hatTop
    · refine ⟨-(L + 1), ?_⟩
      filter_upwards [hL.eventually (gt_mem_nhds (lt_add_one L))] with t ht
      linarith [neg_abs_le (f t)]
    · refine ⟨0, ?_⟩
      have hev1 : ∀ᶠ t in 𝓝[<] τ, 1 ≤ |f t| := hatTop.eventually_ge_atTop 1
      obtain ⟨ε, hε_pos, hε⟩ :=
        Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev1)
      let a := max 0 (τ - ε / 2)
      have ha_ge0 : 0 ≤ a := le_max_left 0 _
      have ha_lt : a < τ := max_lt hτ (by linarith)
      have hne0 : ∀ t ∈ Ico a τ, 1 ≤ |f t| := fun t ht ↦ by
        have ht_ge : τ - ε / 2 ≤ t := (le_max_right 0 _).trans ht.1
        have hdist : dist t τ < ε := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
          linarith
        exact hε hdist ht.2
      by_cases hpos : ∃ t₁ ∈ Ico a τ, 0 ≤ f t₁
      · obtain ⟨t₁, ht₁, hft₁⟩ := hpos
        filter_upwards [Ioo_mem_nhdsLT ha_lt] with t ht
        by_contra hlt
        push Not at hlt
        have hsub_u : uIcc t t₁ ⊆ Ico 0 τ :=
          ordConnected_Ico.uIcc_subset ⟨ha_ge0.trans ht.1.le, ht.2⟩ ⟨ha_ge0.trans ht₁.1, ht₁.2⟩
        have hsub_a : uIcc t t₁ ⊆ Ico a τ :=
          ordConnected_Ico.uIcc_subset ⟨ht.1.le, ht.2⟩ ht₁
        have h0_mem : (0 : ℝ) ∈ Icc (f t) (f t₁) := ⟨hlt.le, hft₁⟩
        obtain ⟨c, hc_mem, hfc⟩ := intermediate_value_uIcc (hf_cont.mono hsub_u)
          (by rw [uIcc_of_le (hlt.le.trans hft₁)]; exact h0_mem)
        have hc1 := hne0 c (hsub_a hc_mem)
        rw [hfc, abs_zero] at hc1
        linarith
      · push Not at hpos
        exfalso
        apply hnot_bot
        have hev_eq : f =ᶠ[𝓝[<] τ] fun t ↦ -|f t| := by
          filter_upwards [Ioo_mem_nhdsLT ha_lt] with t ht
          rw [abs_of_neg (hpos t ⟨ht.1.le, ht.2⟩), neg_neg]
        exact (tendsto_neg_atTop_atBot.comp hatTop).congr' hev_eq.symm
  obtain ⟨B, hB⟩ := hev_lb
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hB)
  let a := max 0 (τ - ε / 2)
  have haτ : a < τ := max_lt hτ (by linarith)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt haτ⟩)
  refine ⟨min B (-M), fun t ht ↦ ?_⟩
  rcases le_or_gt t a with hta | hat
  · have h1 := hM t ⟨ht.1, hta⟩
    rw [Real.norm_eq_abs] at h1
    exact (min_le_right B (-M)).trans (neg_le_of_abs_le h1)
  · have ht_ge : τ - ε / 2 < t := lt_of_le_of_lt (le_max_right 0 _) hat
    have hdist : dist t τ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht.2)]
      linarith
    exact (min_le_left B (-M)).trans (hε hdist ht.2)

omit [DecidableEq ι] in
/-- **Diagonal divergence necessity for prescribed-time attractivity**: if `[Nonempty ι]`,
`A(·, τ)` is continuous on `[0, τ)`, the LTV system `x' = A(t, τ) x` is prescribed-time attractive
at `τ`, and every entry `|A(t, τ)_{i, j}|` has a finite or infinite left limit at `τ`, then at
least one diagonal entry satisfies `A(t, τ)_{i, i} → -∞` as `t → τ⁻`. -/
theorem exists_diag_tendsto_atBot_of_isPTAAt [Nonempty ι] {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) (hPTA : IsPTAAt A τ)
    (hlim : HasEntryAbsLimitsAt A τ) :
    ∃ i : ι, Tendsto (fun t ↦ A t τ i i) (𝓝[<] τ) atBot := by
  classical
  obtain ⟨hτ, hPTA'⟩ := isPTAAt_iff.mp hPTA
  rw [hasEntryAbsLimitsAt_iff] at hlim
  obtain ⟨Φ, _, hΦ0, _, _, hΦ_cols, hΦ_deriv, _⟩ := fundamental_and_inverse_on_Ico hA
  have hΦ_tendsto : Tendsto Φ (𝓝[<] τ) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hcol : Tendsto (fun t ↦ ‖WithLp.toLp 2 (fun k ↦ Φ t k j)‖) (𝓝[<] τ) (𝓝 0) :=
      hPTA' (fun t k ↦ Φ t k j) (hΦ_cols j)
    refine squeeze_zero_norm (fun t ↦ ?_) hcol
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (fun k ↦ Φ t k j)) i
  have hdet_zero : Tendsto (fun t ↦ (Φ t).det) (𝓝[<] τ) (𝓝 0) := by
    have h0 : (0 : Matrix ι ι ℝ).det = 0 := Matrix.det_zero
    rw [← h0]
    exact (continuous_id.matrix_det.tendsto 0).comp hΦ_tendsto
  have hdet_eq : ∀ t ∈ Ico 0 τ, (Φ t).det = Real.exp (∫ s in (0 : ℝ)..t, (A s τ).trace) := by
    intro t ht
    have h := Matrix.det_eq_exp_integral_trace_mul ordConnected_Ico hA hΦ_deriv
      (left_mem_Ico.mpr hτ) ht
    rwa [hΦ0, Matrix.det_one, mul_one] at h
  have hexp_zero :
      Tendsto (fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, (A s τ).trace)) (𝓝[<] τ) (𝓝 0) := by
    refine hdet_zero.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hτ] with t ht
    exact hdet_eq t ht
  by_contra hno
  push Not at hno
  have hdiag_lb : ∀ i : ι, ∃ C : ℝ, ∀ t ∈ Ico 0 τ, C ≤ A t τ i i := fun i ↦ by
    have hrow_cont : ContinuousOn (fun t ↦ A t τ i) (Ico 0 τ) :=
      (continuous_apply i).comp_continuousOn hA
    have hfi_cont : ContinuousOn (fun t ↦ A t τ i i) (Ico 0 τ) :=
      (continuous_apply i).comp_continuousOn hrow_cont
    exact exists_lower_bound_on_Ico_of_not_tendsto_atBot hτ hfi_cont (hlim i i) (hno i)
  choose C hC using hdiag_lb
  let B : ℝ := ∑ i : ι, C i
  have htr_cont : ContinuousOn (fun s ↦ (A s τ).trace) (Ico 0 τ) :=
    continuous_id.matrix_trace.comp_continuousOn hA
  have hint_lb : ∀ t ∈ Ico 0 τ, -|B| * τ ≤ ∫ s in (0 : ℝ)..t, (A s τ).trace := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hmono : (∫ _ in (0 : ℝ)..t, B) ≤ ∫ s in (0 : ℝ)..t, (A s τ).trace :=
      intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (htr_cont.mono hsub).integrableOn_Icc)
        fun s hs ↦ Finset.sum_le_sum fun i _ ↦ hC i s (hsub hs)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hBt : -|B| * τ ≤ t * B := by
      calc
        -|B| * τ ≤ -|B| * t := mul_le_mul_of_nonpos_left ht.2.le (neg_nonpos.mpr (abs_nonneg B))
        _ = t * (-|B|) := by ring
        _ ≤ t * B := mul_le_mul_of_nonneg_left (neg_abs_le B) ht.1
    exact hBt.trans hmono
  have hexp_pos : 0 < Real.exp (-|B| * τ) := Real.exp_pos _
  have hev_lt : ∀ᶠ t in 𝓝[<] τ,
      Real.exp (∫ s in (0 : ℝ)..t, (A s τ).trace) < Real.exp (-|B| * τ) :=
    hexp_zero.eventually (gt_mem_nhds hexp_pos)
  have hev_Ico : ∀ᶠ t in 𝓝[<] τ, t ∈ Ico 0 τ := Ico_mem_nhdsLT hτ
  have hev_both := hev_Ico.and hev_lt
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot τ
  obtain ⟨t, ht_Ico, ht_lt⟩ := hev_both.exists
  exact not_le_of_gt ht_lt (Real.exp_le_exp.mpr (hint_lb t ht_Ico))

/-- **Theorem 1 (necessity, `\eqref{eq:th:1-2}`)**: under the hypotheses of
`exists_diag_tendsto_atBot_of_isPTAAt`, `μ_p(-A(t, τ)) → +∞` as `t → τ⁻`. -/
theorem tendsto_lpLogNorm_neg_atTop_of_isPTAAt [Nonempty ι] {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) (hPTA : IsPTAAt A τ)
    (hlim : HasEntryAbsLimitsAt A τ) :
    Tendsto (fun t ↦ Matrix.lpLogNorm p (-A t τ)) (𝓝[<] τ) atTop := by
  obtain ⟨i, hi⟩ := exists_diag_tendsto_atBot_of_isPTAAt hA hPTA hlim
  exact tendsto_atTop_mono (fun t ↦ neg_apply_le_lpLogNorm_neg p (A t τ) i)
    (tendsto_neg_atBot_atTop.comp hi)

/-- **Theorem 1 (necessity, `\eqref{eq:th:1-3}`)**: under the hypotheses of
`exists_diag_tendsto_atBot_of_isPTAAt`, `‖A(t, τ)‖_p → +∞` as `t → τ⁻`. -/
theorem tendsto_norm_toLpCLM_atTop_of_isPTAAt [Nonempty ι] {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) (hPTA : IsPTAAt A τ)
    (hlim : HasEntryAbsLimitsAt A τ) :
    Tendsto (fun t ↦ ‖Matrix.toLpCLM p (A t τ)‖) (𝓝[<] τ) atTop := by
  have hlog := tendsto_lpLogNorm_neg_atTop_of_isPTAAt p hA hPTA hlim
  refine tendsto_atTop_mono (fun t ↦ ?_) hlog
  calc
    Matrix.lpLogNorm p (-A t τ) ≤ |Matrix.lpLogNorm p (-A t τ)| := le_abs_self _
    _ ≤ ‖Matrix.toLpCLM p (-A t τ)‖ := Matrix.abs_lpLogNorm_le_norm p (-A t τ)
    _ = ‖Matrix.toLpCLM p (A t τ)‖ := by rw [Matrix.toLpCLM_neg, norm_neg]

/-- **Theorem 1 (unconditional integral necessity)**: even without `HasEntryAbsLimitsAt`, if
`[Nonempty ι]`, `A(·, τ)` is continuous on `[0, τ)`, and `x' = A(t, τ) x` is prescribed-time
attractive at `τ`, then `∫_0^t μ_p(-A(s, τ)) ds → +∞` as `t → τ⁻`. -/
theorem tendsto_integral_lpLogNorm_neg_atTop_of_isPTAAt [Nonempty ι]
    {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) (hPTA : IsPTAAt A τ) :
    Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (-A s τ)) (𝓝[<] τ) atTop := by
  obtain ⟨hτ, hPTA'⟩ := (isPTAAt_iff_tendsto_lp_norm p A τ).mp hPTA
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨Φ, _, hΦ0, _, _, hΦ_cols, _, _⟩ := fundamental_and_inverse_on_Ico hA
  let x : ℝ → ι → ℝ := fun t k ↦ Φ t k i₀
  have hx : IsLTVSolutionOn A τ x := hΦ_cols i₀
  have hx0 : WithLp.toLp p (x 0) = PiLp.single p i₀ (1 : ℝ) := by
    ext k
    simp [x, hΦ0, Matrix.one_apply, PiLp.single_apply]
  have hx0_norm : ‖WithLp.toLp p (x 0)‖ = 1 := by
    rw [hx0]
    simp
  have hexp_zero :
      Tendsto (fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (-A s τ)))
        (𝓝[<] τ) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦ (Real.exp_pos _).le) ?_ (hPTA' x hx)
    filter_upwards [Ico_mem_nhdsLT hτ] with t ht
    have hlb := (ltv_norm_le_and_ge_exp_integral_lpLogNorm p hA hx ht).1
    rwa [hx0_norm, one_mul] at hlb
  have hexp_gt :
      Tendsto (fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (-A s τ)))
        (𝓝[<] τ) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hexp_zero, Eventually.of_forall fun t ↦ Real.exp_pos _⟩
  have hneg_bot :
      Tendsto (fun t ↦ -∫ s in (0 : ℝ)..t, Matrix.lpLogNorm p (-A s τ)) (𝓝[<] τ) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp hexp_gt).congr fun t ↦ Real.log_exp _
  exact (tendsto_neg_atBot_atTop.comp hneg_bot).congr fun t ↦ neg_neg _

end Lemma1AndTheorem1

/-! ### Corollary 1: Singularity Necessity and Feedback / Observer Gain Divergence -/

section Corollary1

variable {ι m κ : Type*} [Fintype ι] [Nonempty ι]
variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **Corollary 1 (item 1)**: under the hypotheses of Theorem 1, `A` is singular
at `τ` (`IsSingularAt A τ`). -/
theorem isSingularAt_of_isPTAAt {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) (hPTA : IsPTAAt A τ)
    (hlim : HasEntryAbsLimitsAt A τ) :
    IsSingularAt A τ := by
  rw [isSingularAt_iff]
  obtain ⟨i, hi⟩ := exists_diag_tendsto_atBot_of_isPTAAt hA hPTA hlim
  exact ⟨i, i, tendsto_atTop_mono (fun t ↦ neg_le_abs (A t τ i i))
    (tendsto_neg_atBot_atTop.comp hi)⟩

/-- A nonsingular LTV system with continuous matrix on `[0, τ)` satisfying
`HasEntryAbsLimitsAt A τ` cannot be prescribed-time attractive at `τ`. -/
theorem not_isPTAAt_of_isNonsingularAt {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ)) (hlim : HasEntryAbsLimitsAt A τ)
    (hns : IsNonsingularAt A τ) :
    ¬ IsPTAAt A τ := fun hPTA ↦
  (isNonsingularAt_iff.mp hns) (isSingularAt_of_isPTAAt hA hPTA hlim)

/-- Unconditional impossibility of uniform entrywise boundedness: even without
`HasEntryAbsLimitsAt`, a continuous LTV system on `[0, τ)` whose entries are uniformly bounded on
`[0, τ)` cannot be prescribed-time attractive at `τ`. -/
theorem not_isPTAAt_of_bounded_entries {A : ℝ → ℝ → Matrix ι ι ℝ} {τ M : ℝ}
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ))
    (hbdd : ∀ t ∈ Ico 0 τ, ∀ i j : ι, |A t τ i j| ≤ M) :
    ¬ IsPTAAt A τ := by
  classical
  intro hPTA
  obtain ⟨hτ, hPTA'⟩ := isPTAAt_iff.mp hPTA
  obtain ⟨Φ, _, hΦ0, _, _, hΦ_cols, hΦ_deriv, _⟩ := fundamental_and_inverse_on_Ico hA
  have hΦ_tendsto : Tendsto Φ (𝓝[<] τ) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    refine squeeze_zero_norm (fun t ↦ ?_) (hPTA' (fun t k ↦ Φ t k j) (hΦ_cols j))
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (fun k ↦ Φ t k j)) i
  have hdet_zero : Tendsto (fun t ↦ (Φ t).det) (𝓝[<] τ) (𝓝 0) := by
    have h0 : (0 : Matrix ι ι ℝ).det = 0 := Matrix.det_zero
    rw [← h0]
    exact (continuous_id.matrix_det.tendsto 0).comp hΦ_tendsto
  have hexp_zero :
      Tendsto (fun t ↦ Real.exp (∫ s in (0 : ℝ)..t, (A s τ).trace)) (𝓝[<] τ) (𝓝 0) := by
    refine hdet_zero.congr' ?_
    filter_upwards [Ico_mem_nhdsLT hτ] with t ht
    have h := Matrix.det_eq_exp_integral_trace_mul ordConnected_Ico hA hΦ_deriv
      (left_mem_Ico.mpr hτ) ht
    rwa [hΦ0, Matrix.det_one, mul_one] at h
  let B : ℝ := (Fintype.card ι : ℝ) * |M|
  have htr_cont : ContinuousOn (fun s ↦ (A s τ).trace) (Ico 0 τ) :=
    continuous_id.matrix_trace.comp_continuousOn hA
  have hint_lb : ∀ t ∈ Ico 0 τ, -B * τ ≤ ∫ s in (0 : ℝ)..t, (A s τ).trace := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hmono : (∫ _ in (0 : ℝ)..t, (-B)) ≤ ∫ s in (0 : ℝ)..t, (A s τ).trace :=
      intervalIntegral.integral_mono_on ht.1 intervalIntegrable_const
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (htr_cont.mono hsub).integrableOn_Icc)
        fun s hs ↦ by
          have hsum : ∑ _i : ι, (-|M|) ≤ ∑ i : ι, A s τ i i :=
            Finset.sum_le_sum fun i _ ↦ by
              have h1 := hbdd s (hsub hs) i i
              linarith [neg_abs_le (A s τ i i), le_abs_self M]
          simpa [B, Matrix.trace, Matrix.diag, Finset.sum_const, nsmul_eq_mul, mul_neg] using hsum
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hB_nn : 0 ≤ B := by positivity
    have hBt : -B * τ ≤ t * (-B) := by nlinarith [ht.2]
    exact hBt.trans hmono
  have hev_Ico : ∀ᶠ t in 𝓝[<] τ, t ∈ Ico 0 τ := Ico_mem_nhdsLT hτ
  have hev_both := hev_Ico.and (hexp_zero.eventually (gt_mem_nhds (Real.exp_pos (-B * τ))))
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot τ
  obtain ⟨t, ht_Ico, ht_lt⟩ := hev_both.exists
  exact not_le_of_gt ht_lt (Real.exp_le_exp.mpr (hint_lb t ht_Ico))

private lemma div_norm_le_right_of_eq_add_comp {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A A₀ : E →L[ℝ] E) (G : F →L[ℝ] E) (K : E →L[ℝ] F)
    (h : A = A₀ + G ∘L K) :
    (‖A‖ - ‖A₀‖) / (‖G‖ + 1) ≤ ‖K‖ := by
  have hc_pos : 0 < ‖G‖ + 1 := by positivity
  have h1 : ‖A‖ ≤ ‖A₀‖ + ‖G ∘L K‖ := by rw [h]; exact norm_add_le _ _
  have h2 : ‖G ∘L K‖ ≤ ‖G‖ * ‖K‖ := G.opNorm_comp_le K
  rw [div_le_iff₀ hc_pos]
  nlinarith [norm_nonneg K]

private lemma div_norm_le_left_of_eq_sub_comp {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (A A₀ : E →L[ℝ] E) (L : F →L[ℝ] E) (C : E →L[ℝ] F)
    (h : A = A₀ - L ∘L C) :
    (‖A‖ - ‖A₀‖) / (‖C‖ + 1) ≤ ‖L‖ := by
  have hc_pos : 0 < ‖C‖ + 1 := by positivity
  have h1 : ‖A‖ ≤ ‖A₀‖ + ‖L ∘L C‖ := by rw [h]; exact norm_sub_le _ _
  have h2 : ‖L ∘L C‖ ≤ ‖L‖ * ‖C‖ := L.opNorm_comp_le C
  rw [div_le_iff₀ hc_pos]
  nlinarith [norm_nonneg L]

omit [Nonempty ι] in
private lemma toLpCLM_mul_eq_comp [DecidableEq ι] [Fintype m] [DecidableEq m]
    (G : Matrix ι m ℝ) (K : Matrix m ι ℝ) :
    Matrix.toLpCLM p (G * K) =
      (Matrix.toLpLin p p G).toContinuousLinearMap ∘L
        (Matrix.toLpLin p p K).toContinuousLinearMap := by
  ext x i
  simp [Matrix.toLpCLM_apply, Matrix.mulVec_mulVec]

/-- **Corollary 1 (item 2, state-feedback gain divergence)**: if the closed-loop
system `A(t, τ) = F + G * K(t, τ)` is continuous on `[0, τ)`, prescribed-time attractive at `τ`,
and satisfies `HasEntryAbsLimitsAt A τ`, then `‖K(t, τ)‖_p → +∞` as `t → τ⁻`. -/
theorem tendsto_feedbackGain_norm_atTop_of_isPTAAt [DecidableEq ι] [Fintype m]
    {F : Matrix ι ι ℝ} {G : Matrix ι m ℝ} {K : ℝ → ℝ → Matrix m ι ℝ} {τ : ℝ}
    (hA_cont : ContinuousOn (fun t ↦ F + G * K t τ) (Ico 0 τ))
    (hPTA : IsPTAAt (fun t τ' ↦ F + G * K t τ') τ)
    (hlim : HasEntryAbsLimitsAt (fun t τ' ↦ F + G * K t τ') τ) :
    Tendsto (fun t ↦ ‖(Matrix.toLpLin p p (K t τ)).toContinuousLinearMap‖) (𝓝[<] τ) atTop := by
  classical
  have hAnorm := tendsto_norm_toLpCLM_atTop_of_isPTAAt p hA_cont hPTA hlim
  have hc_pos : 0 < ‖(Matrix.toLpLin p p G).toContinuousLinearMap‖ + 1 := by positivity
  refine tendsto_atTop_mono (fun t ↦ div_norm_le_right_of_eq_add_comp
    (Matrix.toLpCLM p (F + G * K t τ)) (Matrix.toLpCLM p F)
    (Matrix.toLpLin p p G).toContinuousLinearMap
    (Matrix.toLpLin p p (K t τ)).toContinuousLinearMap
    (by rw [Matrix.toLpCLM_add, toLpCLM_mul_eq_comp])) ?_
  exact (hAnorm.atTop_add tendsto_const_nhds).atTop_div_const hc_pos

/-- **Corollary 1 (item 2, observer gain divergence)**: if the observer error
matrix `A(t, τ) = F - L(t, τ) * C` is continuous on `[0, τ)`, prescribed-time attractive at `τ`,
and satisfies `HasEntryAbsLimitsAt A τ`, then `‖L(t, τ)‖_p → +∞` as `t → τ⁻`. -/
theorem tendsto_observerGain_norm_atTop_of_isPTAAt [Fintype κ] [DecidableEq κ]
    {F : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {L : ℝ → ℝ → Matrix ι κ ℝ} {τ : ℝ}
    (hA_cont : ContinuousOn (fun t ↦ F - L t τ * C) (Ico 0 τ))
    (hPTA : IsPTAAt (fun t τ' ↦ F - L t τ' * C) τ)
    (hlim : HasEntryAbsLimitsAt (fun t τ' ↦ F - L t τ' * C) τ) :
    Tendsto (fun t ↦ ‖(Matrix.toLpLin p p (L t τ)).toContinuousLinearMap‖) (𝓝[<] τ) atTop := by
  classical
  have hAnorm := tendsto_norm_toLpCLM_atTop_of_isPTAAt p hA_cont hPTA hlim
  have hc_pos : 0 < ‖(Matrix.toLpLin p p C).toContinuousLinearMap‖ + 1 := by positivity
  refine tendsto_atTop_mono (fun t ↦ div_norm_le_left_of_eq_sub_comp
    (Matrix.toLpCLM p (F - L t τ * C)) (Matrix.toLpCLM p F)
    (Matrix.toLpLin p p (L t τ)).toContinuousLinearMap
    (Matrix.toLpLin p p C).toContinuousLinearMap
    (by rw [Matrix.toLpCLM_sub, toLpCLM_mul_eq_comp])) ?_
  exact (hAnorm.atTop_add tendsto_const_nhds).atTop_div_const hc_pos

/-- Unconditional impossibility of bounded state-feedback gain: even without
`HasEntryAbsLimitsAt`, if `F + G * K(·, τ)` is continuous on `[0, τ)` and every entry of
`K(t, τ)` is uniformly bounded on `[0, τ)`, then `x' = (F + G * K(t, τ)) x` cannot be
prescribed-time attractive at `τ`. -/
theorem not_isPTAAt_feedback_of_bounded_entries [Fintype m]
    {F : Matrix ι ι ℝ} {G : Matrix ι m ℝ} {K : ℝ → ℝ → Matrix m ι ℝ} {τ M : ℝ}
    (hA_cont : ContinuousOn (fun t ↦ F + G * K t τ) (Ico 0 τ))
    (hbdd : ∀ t ∈ Ico 0 τ, ∀ (i : m) (j : ι), |K t τ i j| ≤ M) :
    ¬ IsPTAAt (fun t τ' ↦ F + G * K t τ') τ := by
  let M_F : ℝ := ∑ i : ι, ∑ j : ι, |F i j|
  let M_G : ℝ := ∑ i : ι, ∑ k : m, |G i k|
  refine not_isPTAAt_of_bounded_entries (M := M_F + M_G * max M 0) hA_cont fun t ht i j ↦ ?_
  have hF : |F i j| ≤ M_F :=
    (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (F i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (F i' j')) (Finset.mem_univ i))
  have hGK : |(G * K t τ) i j| ≤ M_G * max M 0 := by
    rw [Matrix.mul_apply]
    calc
      |∑ k : m, G i k * K t τ k j|
        ≤ ∑ k : m, |G i k * K t τ k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : m, |G i k| * |K t τ k j| := Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : m, |G i k| * max M 0 := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left ((hbdd t ht k j).trans (le_max_left M 0)) (abs_nonneg _)
      _ = (∑ k : m, |G i k|) * max M 0 := (Finset.sum_mul _ _ _).symm
      _ ≤ M_G * max M 0 := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum
            (fun i' _ ↦ Finset.sum_nonneg fun k _ ↦ abs_nonneg (G i' k)) (Finset.mem_univ i))
          (le_max_right M 0)
  calc
    |(F + G * K t τ) i j| = |F i j + (G * K t τ) i j| := rfl
    _ ≤ |F i j| + |(G * K t τ) i j| := abs_add_le _ _
    _ ≤ M_F + M_G * max M 0 := add_le_add hF hGK

/-- Unconditional impossibility of bounded observer gain: even without
`HasEntryAbsLimitsAt`, if `F - L(·, τ) * C` is continuous on `[0, τ)` and every entry of
`L(t, τ)` is uniformly bounded on `[0, τ)`, then `x' = (F - L(t, τ) * C) x` cannot be
prescribed-time attractive at `τ`. -/
theorem not_isPTAAt_observer_of_bounded_entries [Fintype κ]
    {F : Matrix ι ι ℝ} {C : Matrix κ ι ℝ} {L : ℝ → ℝ → Matrix ι κ ℝ} {τ M : ℝ}
    (hA_cont : ContinuousOn (fun t ↦ F - L t τ * C) (Ico 0 τ))
    (hbdd : ∀ t ∈ Ico 0 τ, ∀ (i : ι) (j : κ), |L t τ i j| ≤ M) :
    ¬ IsPTAAt (fun t τ' ↦ F - L t τ' * C) τ := by
  let M_F : ℝ := ∑ i : ι, ∑ j : ι, |F i j|
  let M_C : ℝ := ∑ k : κ, ∑ j : ι, |C k j|
  refine not_isPTAAt_of_bounded_entries (M := M_F + max M 0 * M_C) hA_cont fun t ht i j ↦ ?_
  have hF : |F i j| ≤ M_F :=
    (Finset.single_le_sum (fun j' _ ↦ abs_nonneg (F i j')) (Finset.mem_univ j)).trans
      (Finset.single_le_sum
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ abs_nonneg (F i' j')) (Finset.mem_univ i))
  have hLC : |(L t τ * C) i j| ≤ max M 0 * M_C := by
    rw [Matrix.mul_apply]
    calc
      |∑ k : κ, L t τ i k * C k j|
        ≤ ∑ k : κ, |L t τ i k * C k j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : κ, |L t τ i k| * |C k j| := Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
      _ ≤ ∑ k : κ, max M 0 * |C k j| := Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right ((hbdd t ht i k).trans (le_max_left M 0)) (abs_nonneg _)
      _ = max M 0 * ∑ k : κ, |C k j| := (Finset.mul_sum _ _ _).symm
      _ ≤ max M 0 * M_C := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun k _ ↦
            Finset.single_le_sum (fun j' _ ↦ abs_nonneg (C k j')) (Finset.mem_univ j))
          (le_max_right M 0)
  calc
    |(F - L t τ * C) i j| = |F i j - (L t τ * C) i j| := rfl
    _ ≤ |F i j| + |(L t τ * C) i j| := abs_sub _ _
    _ ≤ M_F + max M 0 * M_C := add_le_add hF hLC

end Corollary1

/-! ### Remark 1: Oscillatory Scalar PTA System Violating Entry Limit Hypotheses -/

section Remark1

/-- The oscillatory scalar coefficient `a(t, τ) = -(1 / 2 - sin(1 / (τ - t))) / (τ - t)^3`. -/
noncomputable def remark1OscillatoryCoeff (t τ : ℝ) : ℝ :=
  -(1 / 2 - Real.sin (1 / (τ - t))) / (τ - t) ^ 3

/-- Definitional unfolding of `remark1OscillatoryCoeff`. -/
theorem remark1OscillatoryCoeff_def (t τ : ℝ) :
    remark1OscillatoryCoeff t τ = -(1 / 2 - Real.sin (1 / (τ - t))) / (τ - t) ^ 3 := by rfl

/-- The `1 × 1` matrix system `A(t, τ)` with single entry `remark1OscillatoryCoeff t τ`. -/
noncomputable def remark1Matrix (t τ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ remark1OscillatoryCoeff t τ

/-- Definitional unfolding of `remark1Matrix`. -/
theorem remark1Matrix_def (t τ : ℝ) :
    remark1Matrix t τ = Matrix.of fun _ _ : Fin 1 ↦ remark1OscillatoryCoeff t τ := by rfl

/-- Entrywise evaluation of `remark1Matrix`. -/
@[simp, grind =]
theorem remark1Matrix_apply (t τ : ℝ) (i j : Fin 1) :
    remark1Matrix t τ i j = remark1OscillatoryCoeff t τ := by rfl

private lemma remark1Matrix_eq_diagonal (t τ : ℝ) :
    remark1Matrix t τ = Matrix.diagonal (fun _ : Fin 1 ↦ remark1OscillatoryCoeff t τ) := by
  ext i j; fin_cases i; fin_cases j; rfl

private lemma lpLogNorm_remark1Matrix (p : ℝ≥0∞) [Fact (1 ≤ p)] (t τ : ℝ) :
    Matrix.lpLogNorm p (remark1Matrix t τ) = remark1OscillatoryCoeff t τ := by
  rw [remark1Matrix_eq_diagonal, Matrix.lpLogNorm_diagonal]; simp

private lemma lpLogNorm_neg_remark1Matrix (p : ℝ≥0∞) [Fact (1 ≤ p)] (t τ : ℝ) :
    Matrix.lpLogNorm p (-remark1Matrix t τ) = -remark1OscillatoryCoeff t τ := by
  rw [remark1Matrix_eq_diagonal, Matrix.lpLogNorm_neg_diagonal]; simp

private lemma norm_toLpCLM_remark1Matrix (p : ℝ≥0∞) [Fact (1 ≤ p)] (t τ : ℝ) :
    ‖Matrix.toLpCLM p (remark1Matrix t τ)‖ = |remark1OscillatoryCoeff t τ| := by
  rw [remark1Matrix_eq_diagonal, Matrix.norm_toLpCLM_diagonal]; simp

private lemma continuousOn_remark1OscillatoryCoeff (τ : ℝ) :
    ContinuousOn (fun t ↦ remark1OscillatoryCoeff t τ) (Ico 0 τ) := by
  intro t ht
  have hsub : ContinuousAt (fun s ↦ τ - s) t := continuousAt_const.sub continuousAt_id
  have hne : τ - t ≠ 0 := (sub_pos.mpr ht.2).ne'
  have hne3 : (τ - t) ^ 3 ≠ 0 := pow_ne_zero 3 hne
  exact (((continuousAt_const.sub (Real.continuous_sin.continuousAt.comp
    (continuousAt_const.div hsub hne))).neg).div (hsub.pow 3) hne3).continuousWithinAt

/-- For every `τ > 0`, the oscillatory `1 × 1` system `remark1Matrix` is prescribed-time
attractive at `τ`. -/
theorem isPTAAt_remark1Matrix {τ : ℝ} (hτ : 0 < τ) :
    IsPTAAt remark1Matrix τ := by
  have hA_cont : ContinuousOn (fun t ↦ remark1Matrix t τ) (Ico 0 τ) := by
    refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
    simpa only [remark1Matrix_apply] using continuousOn_remark1OscillatoryCoeff τ
  refine isPTAAt_of_tendsto_integral_lpLogNorm_atBot 2 hτ hA_cont ?_
  simp only [lpLogNorm_remark1Matrix]
  let G : ℝ → ℝ := fun s ↦
    -(1 / 4 : ℝ) * (τ - s)⁻¹ ^ 2 + (1 - Real.cos ((τ - s)⁻¹)) * (τ - s)⁻¹
  let g : ℝ → ℝ := fun s ↦
    remark1OscillatoryCoeff s τ + (1 - Real.cos ((τ - s)⁻¹)) * (τ - s)⁻¹ ^ 2
  have hG_deriv : ∀ s < τ, HasDerivAt G (g s) s := fun s hs ↦ by
    have hne : τ - s ≠ 0 := (sub_pos.mpr hs).ne'
    have hu : HasDerivAt (fun r ↦ (τ - r)⁻¹) ((τ - s)⁻¹ ^ 2) s := by
      have hsub : HasDerivAt (fun r ↦ τ - r) (-1) s := by
        simpa using (hasDerivAt_id' s).const_sub τ
      refine (hsub.inv hne).congr_deriv ?_
      rw [inv_pow]; ring
    have h1 : HasDerivAt (fun r ↦ -(1 / 4 : ℝ) * (τ - r)⁻¹ ^ 2)
        (-(1 / 2 : ℝ) * (τ - s)⁻¹ * (τ - s)⁻¹ ^ 2) s :=
      ((hu.pow 2).const_mul (-(1 / 4 : ℝ))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r ↦ (1 - Real.cos ((τ - r)⁻¹)) * (τ - r)⁻¹)
        (Real.sin ((τ - s)⁻¹) * (τ - s)⁻¹ ^ 2 * (τ - s)⁻¹ +
          (1 - Real.cos ((τ - s)⁻¹)) * (τ - s)⁻¹ ^ 2) s := by
      have hcos : HasDerivAt (fun r ↦ 1 - Real.cos ((τ - r)⁻¹))
          (Real.sin ((τ - s)⁻¹) * (τ - s)⁻¹ ^ 2) s := by
        simpa using (hu.cos).const_sub (1 : ℝ)
      exact hcos.mul hu
    refine (h1.add h2).congr_deriv ?_
    simp only [g, remark1OscillatoryCoeff_def, one_div]; field_simp [hne]; ring
  have hg_cont : ContinuousOn g (Ico 0 τ) := by
    intro s hs
    have hne : τ - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hu : ContinuousAt (fun r ↦ (τ - r)⁻¹) s :=
      (continuousAt_const.sub continuousAt_id).inv₀ hne
    exact ((continuousOn_remark1OscillatoryCoeff τ s hs).add
      (((continuousAt_const.sub (Real.continuous_cos.continuousAt.comp hu)).mul
        (hu.pow 2)).continuousWithinAt))
  have hint_le : ∀ t ∈ Ico 0 τ,
      ∫ s in (0 : ℝ)..t, remark1OscillatoryCoeff s τ ≤
        (-(1 / 4 : ℝ) * (τ - t)⁻¹ ^ 2 + 2 * (τ - t)⁻¹) - G 0 := fun t ht ↦ by
    have hsub : Icc 0 t ⊆ Ico 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hmono : (∫ s in (0 : ℝ)..t, remark1OscillatoryCoeff s τ) ≤ ∫ s in (0 : ℝ)..t, g s :=
      intervalIntegral.integral_mono_on ht.1
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((continuousOn_remark1OscillatoryCoeff τ).mono hsub).integrableOn_Icc)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hg_cont.mono hsub).integrableOn_Icc)
        fun s hs ↦ by
          have hcos : 0 ≤ 1 - Real.cos ((τ - s)⁻¹) := sub_nonneg.mpr (Real.cos_le_one _)
          have hnn : 0 ≤ (1 - Real.cos ((τ - s)⁻¹)) * (τ - s)⁻¹ ^ 2 :=
            mul_nonneg hcos (sq_nonneg _)
          dsimp only [g]; linarith
    have hftc : ∫ s in (0 : ℝ)..t, g s = G t - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hG_deriv s ((uIcc_of_le ht.1 ▸ hs).2.trans_lt ht.2))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hg_cont.mono hsub).integrableOn_Icc)
    have hGt : G t ≤ -(1 / 4 : ℝ) * (τ - t)⁻¹ ^ 2 + 2 * (τ - t)⁻¹ := by
      have hpos : 0 < (τ - t)⁻¹ := inv_pos.mpr (sub_pos.mpr ht.2)
      have hcos : 1 - Real.cos ((τ - t)⁻¹) ≤ 2 := by linarith [Real.neg_one_le_cos ((τ - t)⁻¹)]
      dsimp only [G]; nlinarith
    rw [hftc] at hmono; linarith
  have hu_top : Tendsto (fun t ↦ (τ - t)⁻¹) (𝓝[<] τ) atTop := by
    have h0 : Tendsto (fun t ↦ τ - t) (𝓝 τ) (𝓝 (τ - τ)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h0
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < τ) ↦ sub_pos.mpr ht⟩)
  have hquad_bot :
      Tendsto (fun u : ℝ ↦ (-(1 / 4 : ℝ) * u ^ 2 + 2 * u) - G 0) atTop atBot := by
    have hfac : (fun u : ℝ ↦ -(1 / 4 : ℝ) * u ^ 2 + 2 * u - G 0) =
        fun u : ℝ ↦ u * (-(1 / 4 : ℝ) * u + 2) - G 0 := by ext u; ring
    rw [hfac]
    have hlin : Tendsto (fun u : ℝ ↦ -(1 / 4 : ℝ) * u + 2) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by norm_num)).atBot_add tendsto_const_nhds
    exact (tendsto_id.atTop_mul_atBot₀ hlin).atBot_add tendsto_const_nhds
  refine tendsto_atBot_mono' (𝓝[<] τ) ?_ (hquad_bot.comp hu_top)
  filter_upwards [Ico_mem_nhdsLT hτ] with t ht
  exact hint_le t ht

private lemma tendsto_zero_seq_remark1 (τ : ℝ) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[<] τ) ∧
      ∀ k : ℕ, remark1OscillatoryCoeff (u k) τ = 0 := by
  let θ : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) + Real.pi / 6
  have hθ_pos : ∀ k : ℕ, 0 < θ k := fun k ↦ by dsimp [θ]; positivity [Real.pi_pos]
  have hθ_top : Tendsto θ atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity [Real.pi_pos])).atTop_add
      tendsto_const_nhds
  let u : ℕ → ℝ := fun k ↦ τ - (θ k)⁻¹
  refine ⟨u, ?_, fun k ↦ ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hθ_top)
    · rw [mem_Iio]; dsimp [u]; linarith [inv_pos.mpr (hθ_pos k)]
  · have hsub : τ - u k = (θ k)⁻¹ := by dsimp [u]; ring
    have hinv : 1 / (τ - u k) = θ k := by rw [hsub, one_div, inv_inv]
    have hsin : Real.sin (θ k) = 1 / 2 := by
      have hθ_eq : θ k = Real.pi / 6 + (k : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
      rw [hθ_eq, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_six]
    rw [remark1OscillatoryCoeff_def, hinv, hsin, sub_self, neg_zero, zero_div]

/-- The scalar eigenvalue of `remark1Matrix` diverges to `-∞` along a sequence `v k → τ⁻`. -/
theorem exists_seq_remark1_tendsto_atBot (τ : ℝ) :
    ∃ v : ℕ → ℝ, Tendsto v atTop (𝓝[<] τ) ∧
      Tendsto (fun k ↦ remark1OscillatoryCoeff (v k) τ) atTop atBot := by
  let θ : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 2
  have hθ_pos : ∀ k : ℕ, 0 < θ k := fun k ↦ by dsimp [θ]; positivity [Real.pi_pos]
  have hθ_top : Tendsto θ atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity [Real.pi_pos])).atTop_add
      tendsto_const_nhds
  let v : ℕ → ℝ := fun k ↦ τ - (θ k)⁻¹
  refine ⟨v, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hθ_top)
    · rw [mem_Iio]; dsimp [v]; linarith [inv_pos.mpr (hθ_pos k)]
  · have hval : ∀ k : ℕ, remark1OscillatoryCoeff (v k) τ = -(3 / 2 : ℝ) * (θ k) ^ 3 := fun k ↦ by
      have hsub : τ - v k = (θ k)⁻¹ := by dsimp [v]; ring
      have hinv : 1 / (τ - v k) = θ k := by rw [hsub, one_div, inv_inv]
      have hsin : Real.sin (θ k) = -1 := by
        have hsplit : θ k = Real.pi / 2 + Real.pi + (k : ℝ) * (2 * Real.pi) := by
          dsimp [θ]; ring
        rw [hsplit, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
      rw [remark1OscillatoryCoeff_def, hinv, hsin, hsub, inv_pow, div_inv_eq_mul]
      ring
    simp only [hval]
    exact ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hθ_top).const_mul_atTop_of_neg
      (by norm_num)

/-- The scalar eigenvalue of `remark1Matrix` diverges to `+∞` along a sequence `w k → τ⁻`. -/
theorem exists_seq_remark1_tendsto_atTop (τ : ℝ) :
    ∃ w : ℕ → ℝ, Tendsto w atTop (𝓝[<] τ) ∧
      Tendsto (fun k ↦ remark1OscillatoryCoeff (w k) τ) atTop atTop := by
  let θ : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) + Real.pi / 2
  have hθ_pos : ∀ k : ℕ, 0 < θ k := fun k ↦ by dsimp [θ]; positivity [Real.pi_pos]
  have hθ_top : Tendsto θ atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity [Real.pi_pos])).atTop_add
      tendsto_const_nhds
  let w : ℕ → ℝ := fun k ↦ τ - (θ k)⁻¹
  refine ⟨w, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun k ↦ ?_⟩
    · simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hθ_top)
    · rw [mem_Iio]; dsimp [w]; linarith [inv_pos.mpr (hθ_pos k)]
  · have hval : ∀ k : ℕ, remark1OscillatoryCoeff (w k) τ = (1 / 2 : ℝ) * (θ k) ^ 3 := fun k ↦ by
      have hsub : τ - w k = (θ k)⁻¹ := by dsimp [w]; ring
      have hinv : 1 / (τ - w k) = θ k := by rw [hsub, one_div, inv_inv]
      have hsin : Real.sin (θ k) = 1 := by
        have hsplit : θ k = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by dsimp [θ]; ring
        rw [hsplit, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
      rw [remark1OscillatoryCoeff_def, hinv, hsin, hsub, inv_pow, div_inv_eq_mul]
      ring
    simp only [hval]
    exact ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hθ_top).const_mul_atTop (by norm_num)

/-- The oscillatory `1 × 1` system `remark1Matrix` violates `HasEntryAbsLimitsAt` at every
`τ : ℝ`. -/
theorem not_hasEntryAbsLimitsAt_remark1Matrix (τ : ℝ) :
    ¬ HasEntryAbsLimitsAt remark1Matrix τ := by
  intro hlim
  rw [hasEntryAbsLimitsAt_iff] at hlim
  obtain ⟨u, hu_lim, hu_zero⟩ := tendsto_zero_seq_remark1 τ
  obtain ⟨w, hw_lim, hw_top⟩ := exists_seq_remark1_tendsto_atTop τ
  have hw_abs : Tendsto (fun k ↦ |remark1OscillatoryCoeff (w k) τ|) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_abs_self _) hw_top
  rcases hlim 0 0 with ⟨L, hL⟩ | hatTop
  · exact not_tendsto_atTop_of_tendsto_nhds (hL.comp hw_lim) hw_abs
  · have hzero_u : Tendsto (fun k ↦ |remark1OscillatoryCoeff (u k) τ|) atTop (𝓝 0) := by
      simpa only [hu_zero, abs_zero] using (tendsto_const_nhds (x := (0 : ℝ)))
    exact not_tendsto_atTop_of_tendsto_nhds hzero_u (hatTop.comp hu_lim)

/-- For `remark1Matrix`, `μ_2(-A(t, τ))` does not diverge to `+∞` as `t → τ⁻`. -/
theorem not_tendsto_lpLogNorm_neg_remark1Matrix_atTop (τ : ℝ) :
    ¬ Tendsto (fun t ↦ Matrix.lpLogNorm 2 (-remark1Matrix t τ)) (𝓝[<] τ) atTop := by
  intro htop
  obtain ⟨u, hu_lim, hu_zero⟩ := tendsto_zero_seq_remark1 τ
  have hzero_u : Tendsto (fun k ↦ Matrix.lpLogNorm 2 (-remark1Matrix (u k) τ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, lpLogNorm_neg_remark1Matrix, hu_zero, neg_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)))
  exact not_tendsto_atTop_of_tendsto_nhds hzero_u (htop.comp hu_lim)

/-- For `remark1Matrix`, `‖A(t, τ)‖₂` does not diverge to `+∞` as `t → τ⁻`. -/
theorem not_tendsto_norm_toLpCLM_remark1Matrix_atTop (τ : ℝ) :
    ¬ Tendsto (fun t ↦ ‖Matrix.toLpCLM 2 (remark1Matrix t τ)‖) (𝓝[<] τ) atTop := by
  intro htop
  obtain ⟨u, hu_lim, hu_zero⟩ := tendsto_zero_seq_remark1 τ
  have hzero_u : Tendsto (fun k ↦ ‖Matrix.toLpCLM 2 (remark1Matrix (u k) τ)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, norm_toLpCLM_remark1Matrix, hu_zero, abs_zero] using
      (tendsto_const_nhds (x := (0 : ℝ)))
  exact not_tendsto_atTop_of_tendsto_nhds hzero_u (htop.comp hu_lim)

end Remark1

/-! ### Remark 2: Non-PTA Diagonal System with Hurwitz Eigenvalues and Diverging Norm -/

section Remark2

/-- The `2 × 2` diagonal system matrix `A(t, τ) = diag(-1, -1 / (τ - t))`. -/
noncomputable def remark2Matrix (t τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![-1, -1 / (τ - t)]

/-- Definitional unfolding of `remark2Matrix`. -/
theorem remark2Matrix_def (t τ : ℝ) :
    remark2Matrix t τ = Matrix.diagonal ![-1, -1 / (τ - t)] := by rfl

/-- Entrywise evaluation of `remark2Matrix`. -/
@[simp, grind =]
theorem remark2Matrix_apply (t τ : ℝ) (i j : Fin 2) :
    remark2Matrix t τ i j = Matrix.diagonal ![-1, -1 / (τ - t)] i j := by rfl

/-- For every `t < τ`, the frozen-time matrix `remark2Matrix t τ` is Hurwitz stable. -/
theorem isHurwitzStable_remark2Matrix {t τ : ℝ} (ht : t < τ) :
    (remark2Matrix t τ).IsHurwitzStable := by
  rw [remark2Matrix_def, Matrix.isHurwitzStable_diagonal_iff, Fin.forall_fin_two]
  refine ⟨by norm_num, ?_⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, neg_div]
  exact neg_neg_of_pos (one_div_pos.mpr (sub_pos.mpr ht))

/-- On `Ico (τ - 1) τ`, the spectral abscissa of `remark2Matrix t τ` equals `-1`. -/
theorem spectralAbscissa_remark2Matrix_eq_neg_one {t τ : ℝ} (ht : t ∈ Ico (τ - 1) τ) :
    (remark2Matrix t τ).spectralAbscissa = -1 := by
  have hsymm : (remark2Matrix t τ).IsSymm := Matrix.isSymm_diagonal _
  rw [← lpLogNorm_two_eq_spectralAbscissa_of_isSymm hsymm, remark2Matrix_def,
    Matrix.lpLogNorm_diagonal]
  have hle : -1 / (τ - t) ≤ -1 := by
    have hpos : 0 < τ - t := sub_pos.mpr ht.2
    have hle1 : τ - t ≤ 1 := by linarith [ht.1]
    rw [div_le_iff₀ hpos]; linarith
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
  · fin_cases i <;> simp [hle]
  · exact Finset.le_sup' (![-1, -1 / (τ - t)]) (Finset.mem_univ (0 : Fin 2))

/-- For every `1 ≤ p ≤ ∞`, `‖remark2Matrix t τ‖_p → +∞` as `t → τ⁻`. -/
theorem tendsto_norm_toLpCLM_remark2Matrix_atTop (p : ℝ≥0∞) [Fact (1 ≤ p)] (τ : ℝ) :
    Tendsto (fun t ↦ ‖Matrix.toLpCLM p (remark2Matrix t τ)‖) (𝓝[<] τ) atTop := by
  have hu_top : Tendsto (fun t ↦ (τ - t)⁻¹) (𝓝[<] τ) atTop := by
    have h0 : Tendsto (fun t ↦ τ - t) (𝓝 τ) (𝓝 (τ - τ)) := tendsto_const_nhds.sub tendsto_id
    rw [sub_self] at h0
    exact tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h0.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t (ht : t < τ) ↦ sub_pos.mpr ht⟩)
  refine tendsto_atTop_mono' (𝓝[<] τ) ?_ hu_top
  filter_upwards [self_mem_nhdsWithin] with t (ht : t < τ)
  have hpos : 0 < (τ - t)⁻¹ := inv_pos.mpr (sub_pos.mpr ht)
  have hentry := abs_apply_le_norm_toLpCLM p (remark2Matrix t τ) 1 1
  simpa [remark2Matrix_def, neg_div, one_div, abs_of_pos hpos] using hentry

/-- The `2 × 2` diagonal system `remark2Matrix` is not prescribed-time attractive at any `τ : ℝ`. -/
theorem not_isPTAAt_remark2Matrix (τ : ℝ) :
    ¬ IsPTAAt remark2Matrix τ := by
  intro hPTA
  obtain ⟨_, hPTA'⟩ := isPTAAt_iff.mp hPTA
  let x : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.exp (-t), 0]
  have hx : IsLTVSolutionOn remark2Matrix τ x := by
    rw [isLTVSolutionOn_iff]
    intro t _
    rw [hasDerivWithinAt_pi_iff, Fin.forall_fin_two]
    refine ⟨?_, ?_⟩
    · have h0 : (remark2Matrix t τ *ᵥ x t) 0 = -Real.exp (-t) := by
        simp [remark2Matrix_def, x, Matrix.mulVec_diagonal]
      rw [h0]
      have hneg : HasDerivAt (fun r ↦ -r) (-1) t := (hasDerivAt_id' t).neg
      have hd : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-t)) t :=
        hneg.exp.congr_deriv (by ring)
      exact hd.hasDerivWithinAt
    · have h1 : (remark2Matrix t τ *ᵥ x t) 1 = 0 := by
        simp [remark2Matrix_def, x, Matrix.mulVec_diagonal]
      rw [h1]
      exact hasDerivWithinAt_const t (Ico 0 τ) (0 : ℝ)
  have hlim := hPTA' x hx
  have h0_zero : Tendsto (fun t ↦ Real.exp (-t)) (𝓝[<] τ) (𝓝 0) :=
    squeeze_zero (fun t ↦ (Real.exp_pos (-t)).le)
      (fun t ↦ by
        simpa [x, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-t))] using
          PiLp.norm_apply_le (WithLp.toLp 2 (x t)) 0)
      hlim
  have h0_exp : Tendsto (fun t ↦ Real.exp (-t)) (𝓝[<] τ) (𝓝 (Real.exp (-τ))) :=
    ((Real.continuous_exp.comp continuous_neg).tendsto τ).mono_left nhdsWithin_le_nhds
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot τ
  exact (Real.exp_ne_zero (-τ)) (tendsto_nhds_unique h0_exp h0_zero)

end Remark2

/-! ### Remark 3: Symmetric Prescribed-Time Attractivity Spectral Criterion -/

section Remark3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Remark 3**: if `A(·, τ)` is continuous and symmetric on `[0, τ)` and
`∫_0^t (A s τ).spectralAbscissa ds → -∞` as `t → τ⁻`, then `x' = A(t, τ) x` is prescribed-time
attractive at `τ`. -/
theorem isPTAAt_of_isSymm_of_tendsto_integral_spectralAbscissa_atBot
    {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ))
    (hsymm : ∀ t ∈ Ico 0 τ, (A t τ).IsSymm)
    (hint : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, (A s τ).spectralAbscissa) (𝓝[<] τ) atBot) :
    IsPTAAt A τ := by
  refine isPTAAt_of_tendsto_integral_lpLogNorm_atBot 2 hτ hA ?_
  refine hint.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hτ] with t ht
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht.1] at hs
  exact (lpLogNorm_two_eq_spectralAbscissa_of_isSymm (hsymm s ⟨hs.1, hs.2.trans_lt ht.2⟩)).symm

/-- **Remark 3 (eventually symmetric case)** (`root.tex:185`): if `A(·, τ)` is
continuous on `[0, τ)`, symmetric on a left neighborhood of `τ`
(`∀ᶠ t in 𝓝[<] τ, (A t τ).IsSymm`), and `∫_0^t (A s τ).spectralAbscissa ds → -∞` as `t → τ⁻`,
then `x' = A(t, τ) x` is prescribed-time attractive at `τ`. -/
theorem isPTAAt_of_eventually_isSymm_of_tendsto_integral_spectralAbscissa_atBot
    {A : ℝ → ℝ → Matrix ι ι ℝ} {τ : ℝ} (hτ : 0 < τ)
    (hA : ContinuousOn (fun t ↦ A t τ) (Ico 0 τ))
    (hsymm : ∀ᶠ t in 𝓝[<] τ, (A t τ).IsSymm)
    (hint : Tendsto (fun t ↦ ∫ s in (0 : ℝ)..t, (A s τ).spectralAbscissa) (𝓝[<] τ) atBot) :
    IsPTAAt A τ := by
  refine isPTAAt_of_tendsto_integral_lpLogNorm_atBot 2 hτ hA ?_
  obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hsymm)
  let t₀ : ℝ := max 0 (τ - ε / 2)
  have ht₀_ge : 0 ≤ t₀ := le_max_left 0 _
  have ht₀_lt : t₀ < τ := max_lt hτ (by linarith)
  have hsymm_Ico : ∀ s ∈ Ico t₀ τ, (A s τ).IsSymm := fun s hs ↦ by
    have hs_ge : τ - ε / 2 ≤ s := (le_max_right 0 _).trans hs.1
    have hdist : dist s τ < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
      linarith
    exact hε hdist hs.2
  have hev_neg : ∀ᶠ t in 𝓝[<] τ, ∫ s in (0 : ℝ)..t, (A s τ).spectralAbscissa < 0 :=
    hint.eventually (eventually_lt_atBot 0)
  have hev_both := Eventually.and (Ico_mem_nhdsLT ht₀_lt) hev_neg
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot τ
  obtain ⟨t₁, ht₁_mem, ht₁_neg⟩ := hev_both.exists
  have ht₁_ge0 : 0 ≤ t₁ := ht₀_ge.trans ht₁_mem.1
  have hf_int1 : IntervalIntegrable (fun s ↦ (A s τ).spectralAbscissa) volume 0 t₁ := by
    by_contra hnot
    have hzero := intervalIntegral.integral_undef hnot
    linarith
  let g : ℝ → ℝ := fun s ↦ Matrix.lpLogNorm 2 (A s τ)
  have hg_cont : ContinuousOn g (Ico 0 τ) :=
    (Matrix.continuous_lpLogNorm 2).comp_continuousOn hA
  have hsub_0_t1 : Icc 0 t₁ ⊆ Ico 0 τ := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁_mem.2⟩
  have hg_int1 : IntervalIntegrable g volume 0 t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_ge0).mpr
      (hg_cont.mono hsub_0_t1).integrableOn_Icc
  let C : ℝ := (∫ s in (0 : ℝ)..t₁, g s) - (∫ s in (0 : ℝ)..t₁, (A s τ).spectralAbscissa)
  refine (hint.atBot_add (tendsto_const_nhds (x := C))).congr' ?_
  filter_upwards [Ico_mem_nhdsLT ht₁_mem.2] with t ht
  have hsub_t1_t : Icc t₁ t ⊆ Ico 0 τ :=
    fun s hs ↦ ⟨ht₁_ge0.trans hs.1, hs.2.trans_lt ht.2⟩
  have hg_cont2 : ContinuousOn g (Icc t₁ t) := hg_cont.mono hsub_t1_t
  have hg_int2 : IntervalIntegrable g volume t₁ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hg_cont2.integrableOn_Icc
  have hcongr : ∀ s ∈ uIcc t₁ t, g s = (A s τ).spectralAbscissa := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    exact lpLogNorm_two_eq_spectralAbscissa_of_isSymm
      (hsymm_Ico s ⟨ht₁_mem.1.trans hs.1, hs.2.trans_lt ht.2⟩)
  have hf_cont2 : ContinuousOn (fun s ↦ (A s τ).spectralAbscissa) (Icc t₁ t) :=
    hg_cont2.congr fun s hs ↦ (hcongr s (uIcc_of_le ht.1 ▸ hs)).symm
  have hf_int2 : IntervalIntegrable (fun s ↦ (A s τ).spectralAbscissa) volume t₁ t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hf_cont2.integrableOn_Icc
  have hsplit_g := intervalIntegral.integral_add_adjacent_intervals hg_int1 hg_int2
  have hsplit_f := intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2
  have heq_2 : ∫ s in t₁..t, g s = ∫ s in t₁..t, (A s τ).spectralAbscissa :=
    intervalIntegral.integral_congr hcongr
  dsimp only [C]
  linarith

end Remark3

end Papers.arxiv_2112_12120
