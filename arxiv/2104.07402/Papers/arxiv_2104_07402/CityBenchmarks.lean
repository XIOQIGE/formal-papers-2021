module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Cristiane M. Batistela, Diego P. F. Correa,
Átila M Bueno, and José R. C. Piqueira, "SIRSi-Vaccine dynamical model for Covid-19 pandemic",
arXiv:2104.07402 (v1), https://arxiv.org/abs/2104.07402. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_07402.SIRSiEquilibria
public import Papers.arxiv_2104_07402.SIRSiVaccineEquilibria
public import Papers.arxiv_2104_07402.SIRSiVaccineStability
public import Papers.arxiv_2104_07402.CityParameters

/-!
# Municipal Dynamical Regimes, Benchmarks, and Counterexamples (`arXiv:2104.07402v1`)

This module formalizes the constant-control vaccination-free and vaccination dynamical regimes,
low-isolation vaccination trade-offs, cross-city contrast at $\omega = 0.01$, and concrete
municipal counterexamples for Santos, Campinas, and São Paulo from Sections 5–6 of
Cristiane M. Batistela, Diego P. F. Correa, Átila M Bueno, and José R. C. Piqueira,
*SIRSi-Vaccine dynamical model for Covid-19 pandemic* (`arXiv:2104.07402v1`).

## Formalization notes

1. **Section 3.2 (`arXiv:2104.07402v1` lines 736 and 746) on Santos (``)**:
   at $\omega = 1/10$, condition `` holds and $P_{df2}$ is locally
   asymptotically stable, whereas the literal symbol $P_{e2}$ written on line 746 lies outside
   `Papers.arxiv_2104_07402.sirsiReducedSimplex` and is neither Lyapunov stable nor locally
   asymptotically stable; at $\omega = 0$, condition `` fails while
   $\lambda_3 < 0$ still holds (`Papers.arxiv_2104_07402.santos_line746_counterexample`).
2. **Equality boundary $\omega = (R_0 - 1)(\mu + \gamma)$ in
   `` (lines 748–755, 1160–1161) on Santos
   (``)**: at the unmodified Table 1 Santos parameters with
   $\omega = \omega_{\mathrm{crit}} > 0$, the weak threshold inequality holds with equality,
   $P_{e2}$ coalesces with $P_{df2}$ ($i^\ast = 0$, $\lambda_2 = 0$), and $P_{df2}$ is Lyapunov
   stable relative to `Papers.arxiv_2104_07402.sirsiReducedSimplex` (likewise at
   $(\theta_{\mathrm{crit}}, 0)$;
   `Papers.arxiv_2104_07402.santos_boundary_coalescence_counterexample`).
3. **Section 5.3 (``, `arXiv:2104.07402v1` lines 1120–1122)**: for
   São Paulo (``) at $\omega = 0$, the exact critical threshold is
   $\theta_{\mathrm{crit}} = 102905 / 202914 \approx 0.50714 > 0.5$; at $\theta = 505 / 1000 \in
   (0.5, \theta_{\mathrm{crit}})$, condition `` fails and
   `Papers.arxiv_2104_07402.sirsiDiseaseFree` is Lyapunov unstable
   (`Papers.arxiv_2104_07402.saoPaulo_line1120_counterexample`).
-/

public section

namespace Papers.arxiv_2104_07402

open ODE Set

/-! ## 3. Vaccination-Free and Vaccination Dynamical Scenarios Across All Three Cities -/

section DynamicalScenarios

private lemma r0_lt_one_iff_thetaCrit_lt {μ α β₁ β₂ : ℝ} (hα : 0 < α) (hβ : 0 < β₁ + β₂ + μ)
    (θ : ℝ) :
    sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1 ↔ 1 - (β₁ + β₂ + μ) / α < θ := by
  rw [sirsiBasicReproductionNumber_def, div_lt_one hβ, ← lt_div_iff₀' hα]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma one_lt_r0_iff_lt_thetaCrit {μ α β₁ β₂ : ℝ} (hα : 0 < α) (hβ : 0 < β₁ + β₂ + μ)
    (θ : ℝ) :
    1 < sirsiBasicReproductionNumber μ α θ β₁ β₂ ↔ θ < 1 - (β₁ + β₂ + μ) / α := by
  rw [sirsiBasicReproductionNumber_def, one_lt_div hβ, ← div_lt_iff₀' hα]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma sirsiVaccineThreshold_antitone_theta {μ γ α β₁ β₂ θ₁ θ₂ : ℝ}
    (hμγ : 0 < μ + γ) (hα : 0 < α) (hβ : 0 < β₁ + β₂ + μ) (hθ : θ₁ ≤ θ₂) :
    sirsiVaccineThreshold μ γ α θ₂ β₁ β₂ ≤ sirsiVaccineThreshold μ γ α θ₁ β₁ β₂ := by
  rw [sirsiVaccineThreshold_eq, sirsiVaccineThreshold_eq]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_left hθ 1) hα.le) hβ.le) 1) hμγ.le

private lemma sirsi_diseaseFree_regime_of_gt {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hθ : 1 - (β₁ + β₂ + μ) / α < θ) (hθ1 : θ < 1) :
    IsLocallyAsymptoticallyStable (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiDiseaseFree ∧
      IsExpStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex sirsiDiseaseFree ∧
      sirsiEndemic μ γ α θ β₁ β₂ β₃ ∉ sirsiReducedSimplex := by
  have hβ : 0 < β₁ + β₂ + μ := add_pos (add_pos hβ₁ hβ₂) hμ
  have hR₀ : sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1 :=
    (r0_lt_one_iff_thetaCrit_lt hα hβ θ).mpr hθ
  obtain ⟨hlas, hexp, -⟩ :=
    isLocallyAsymptoticallyStable_sirsiDiseaseFree (add_pos hμ hγ) (add_pos hβ₃ hμ) hβ hR₀
  refine ⟨hlas, hexp, fun hmem ↦ not_le_of_gt hR₀ ?_⟩
  exact (sirsiEndemic_mem_sirsiReducedSimplex_iff hμ hγ hα hθ1 hβ₁ hβ₂ hβ₃).mp hmem

private lemma sirsi_endemic_regime_of_lt {μ γ α θ β₁ β₂ β₃ : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hθ : θ < 1 - (β₁ + β₂ + μ) / α) :
    ¬ IsLyapunovStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃)
        sirsiReducedSimplex sirsiDiseaseFree ∧
      ¬ IsLyapunovStable (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiDiseaseFree ∧
      sirsiEndemic μ γ α θ β₁ β₂ β₃ ∈ sirsiReducedSimplex ∧
      0 < sirsiEndemic μ γ α θ β₁ β₂ β₃ 1 ∧
      IsLocallyAsymptoticallyStable (sirsiReducedField μ γ α θ β₁ β₂ β₃)
        (sirsiEndemic μ γ α θ β₁ β₂ β₃) ∧
      IsExpStableOn (sirsiReducedField μ γ α θ β₁ β₂ β₃) sirsiReducedSimplex
        (sirsiEndemic μ γ α θ β₁ β₂ β₃) := by
  have hβ : 0 < β₁ + β₂ + μ := add_pos (add_pos hβ₁ hβ₂) hμ
  have hθ1 : θ < 1 := hθ.trans (sub_lt_self 1 (div_pos hβ hα))
  have hR₀ : 1 < sirsiBasicReproductionNumber μ α θ β₁ β₂ :=
    (one_lt_r0_iff_lt_thetaCrit hα hβ θ).mpr hθ
  obtain ⟨hnlyapOn, hnlyap⟩ := not_isLyapunovStable_sirsiDiseaseFree_of_one_lt_R0
    hμ.le hγ.le hβ₁.le hβ₂.le hβ₃.le hβ hR₀
  obtain ⟨hmem, hpos⟩ :=
    (sirsiEndemic_mem_sirsiReducedSimplex_and_pos_iff hμ hγ hα hθ1 hβ₁ hβ₂ hβ₃).mpr hR₀
  obtain ⟨hlas, hexp, -⟩ :=
    isLocallyAsymptoticallyStable_sirsiEndemic hμ hγ hα hθ1 hβ₁ hβ₂ hβ₃ hR₀
  exact ⟨hnlyapOn, hnlyap, hmem, hpos, hlas, hexp⟩

private lemma vaccine_diseaseFree_regime_of_gt {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hω_nn : 0 ≤ ω)
    (hgt : sirsiVaccineThreshold μ γ α θ β₁ β₂ < ω) :
    IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∉ sirsiReducedSimplex ∧
      ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) := by
  have hγμω : 0 < γ + μ + ω := add_pos_of_pos_of_nonneg (add_pos hγ hμ) hω_nn
  obtain ⟨hlas, hexp, -⟩ := isLocallyAsymptoticallyStable_sirsiVaccineDiseaseFree
    hγμω (add_pos hβ₃ hμ) (add_pos (add_pos hβ₁ hβ₂) hμ) hgt
  obtain ⟨hnmem, -, -, hnlyap⟩ :=
    not_isLyapunovStable_sirsiVaccineEndemic_of_gt hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hgt
  exact ⟨hlas, hexp, hnmem, hnlyap⟩

private lemma vaccine_diseaseFree_regime_of_thetaCrit_lt {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃)
    (hθ : 1 - (β₁ + β₂ + μ) / α < θ) (hθ1 : θ < 1) (hω : 0 ≤ ω) :
    IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∉ sirsiReducedSimplex := by
  have hβ : 0 < β₁ + β₂ + μ := add_pos (add_pos hβ₁ hβ₂) hμ
  have hR₀ : sirsiBasicReproductionNumber μ α θ β₁ β₂ < 1 :=
    (r0_lt_one_iff_thetaCrit_lt hα hβ θ).mpr hθ
  have hthresh_neg : sirsiVaccineThreshold μ γ α θ β₁ β₂ < 0 := by
    rw [sirsiVaccineThreshold_def]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hR₀) (add_pos hμ hγ)
  obtain ⟨hlas, hexp, hnmem, -⟩ :=
    vaccine_diseaseFree_regime_of_gt hμ hγ hα hθ1 hβ₁ hβ₂ hβ₃ hω (hthresh_neg.trans_le hω)
  exact ⟨hlas, hexp, hnmem⟩

private lemma vaccine_endemic_regime_of_lt {μ γ α θ β₁ β₂ β₃ ω : ℝ}
    (hμ : 0 < μ) (hγ : 0 < γ) (hα : 0 < α) (hθ : θ < 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hω : 0 ≤ ω)
    (hlt : ω < sirsiVaccineThreshold μ γ α θ β₁ β₂) :
    ¬ IsLyapunovStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree μ γ ω) ∧
      ¬ IsLyapunovStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineDiseaseFree μ γ ω) ∧
      sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω ∈ sirsiReducedSimplex ∧
      0 < sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω 1 ∧
      IsLocallyAsymptoticallyStable (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω)
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) ∧
      IsExpStableOn (sirsiVaccineReducedField μ γ α θ β₁ β₂ β₃ ω) sirsiReducedSimplex
        (sirsiVaccineEndemic μ γ α θ β₁ β₂ β₃ ω) := by
  obtain ⟨hnlyapOn, hnlyap⟩ := not_isLyapunovStable_sirsiVaccineDiseaseFree_of_lt
    hμ.le hγ.le (add_pos hμ hγ) hβ₁.le hβ₂.le hβ₃.le (add_pos (add_pos hβ₁ hβ₂) hμ) hω hlt
  obtain ⟨hmem, hpos⟩ :=
    (sirsiVaccineEndemic_mem_sirsiReducedSimplex_and_pos_iff
      hμ hγ.le hα hθ hβ₁.le hβ₂.le hβ₃.le hω).mpr hlt
  obtain ⟨hlas, hexp, -⟩ :=
    isLocallyAsymptoticallyStable_sirsiVaccineEndemic hμ hγ hβ₁ hβ₂ hβ₃ hω hlt
  exact ⟨hnlyapOn, hnlyap, hmem, hpos, hlas, hexp⟩

/-! ### Vaccination-Free (`ω = 0`) Social-Distancing Regimes -/

/-- **Santos subcritical social-distancing regime ($\omega = 0$,
$\theta_{\mathrm{crit}} < \theta < 1$)**: `Papers.arxiv_2104_07402.sirsiDiseaseFree` is locally
asymptotically and simplex-exponentially stable, and `Papers.arxiv_2104_07402.sirsiEndemic` lies
outside `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem santos_sirsi_diseaseFree_of_thetaCrit_lt {θ : ℝ} (hθ : santosThetaCrit < θ)
    (hθ1 : θ < 1) :
    IsLocallyAsymptoticallyStable
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      sirsiDiseaseFree ∧
    IsExpStableOn
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      sirsiReducedSimplex sirsiDiseaseFree ∧
    sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 ∉
      sirsiReducedSimplex := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  exact sirsi_diseaseFree_regime_of_gt hμ hγ hα hβ₁ hβ₂ hβ₃ (santosThetaCrit_def ▸ hθ) hθ1

/-- **Santos $\theta \ge 1 / 2$ disease-free stability ($\omega = 0$)**: holds for all
$1 / 2 \le \theta < 1$. -/
theorem santos_sirsi_diseaseFree_of_one_half_le {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    IsLocallyAsymptoticallyStable
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      sirsiDiseaseFree ∧
    IsExpStableOn
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      sirsiReducedSimplex sirsiDiseaseFree ∧
    sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 ∉
      sirsiReducedSimplex :=
  santos_sirsi_diseaseFree_of_thetaCrit_lt (by linarith [santosThetaCrit_bounds.2]) hθ1

/-- Concrete Santos vaccination-free disease-free benchmarks at $\theta \in \{1 / 2, 7 / 10\}$. -/
theorem santos_sirsi_diseaseFree_benchmarks :
    ∀ θ ∈ ({(1 / 2 : ℝ), 7 / 10} : Set ℝ),
      IsLocallyAsymptoticallyStable
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        sirsiDiseaseFree ∧
      IsExpStableOn
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        sirsiReducedSimplex sirsiDiseaseFree ∧
      sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 ∉
        sirsiReducedSimplex := by
  rintro θ (rfl | rfl)
  · exact santos_sirsi_diseaseFree_of_one_half_le le_rfl (by norm_num)
  · exact santos_sirsi_diseaseFree_of_one_half_le (by norm_num) (by norm_num)

/-- **Santos supercritical endemic regime ($\omega = 0$, $\theta < \theta_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiDiseaseFree` is Lyapunov unstable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and in $\mathbb{R}^3$, while
`Papers.arxiv_2104_07402.sirsiEndemic` is feasible, positive, and locally asymptotically and
exponentially stable. -/
theorem santos_sirsi_endemic_of_lt_thetaCrit {θ : ℝ} (hθ : θ < santosThetaCrit) :
    ¬ IsLyapunovStableOn
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      sirsiReducedSimplex sirsiDiseaseFree ∧
    ¬ IsLyapunovStable
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      sirsiDiseaseFree ∧
    sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 ∈
      sirsiReducedSimplex ∧
    0 < sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      (sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3) ∧
    IsExpStableOn
      (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
      sirsiReducedSimplex
      (sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3) := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  exact sirsi_endemic_regime_of_lt hμ hγ hα hβ₁ hβ₂ hβ₃ (santosThetaCrit_def ▸ hθ)

/-- Concrete Santos vaccination-free endemic benchmarks at $\theta \in \{0, 3 / 10,$
`Papers.arxiv_2104_07402.santosTheta`$\}$. -/
theorem santos_sirsi_endemic_benchmarks :
    ∀ θ ∈ ({(0 : ℝ), 3 / 10, santosTheta} : Set ℝ),
      ¬ IsLyapunovStableOn
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        sirsiReducedSimplex sirsiDiseaseFree ∧
      ¬ IsLyapunovStable
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        sirsiDiseaseFree ∧
      sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 ∈
        sirsiReducedSimplex ∧
      0 < sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 1 ∧
      IsLocallyAsymptoticallyStable
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        (sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3) ∧
      IsExpStableOn
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        sirsiReducedSimplex
        (sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3) := by
  rintro θ (rfl | rfl | rfl)
  · exact santos_sirsi_endemic_of_lt_thetaCrit (by linarith [santosThetaCrit_bounds.1])
  · exact santos_sirsi_endemic_of_lt_thetaCrit (by linarith [santosThetaCrit_bounds.1])
  · exact santos_sirsi_endemic_of_lt_thetaCrit
      (by rw [santosTheta_def]; linarith [santosThetaCrit_bounds.1])

/-- **Campinas subcritical social-distancing regime ($\omega = 0$,
$\theta_{\mathrm{crit}} < \theta < 1$)**: `Papers.arxiv_2104_07402.sirsiDiseaseFree` is locally
asymptotically and simplex-exponentially stable, and `Papers.arxiv_2104_07402.sirsiEndemic` lies
outside `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem campinas_sirsi_diseaseFree_of_thetaCrit_lt {θ : ℝ} (hθ : campinasThetaCrit < θ)
    (hθ1 : θ < 1) :
    IsLocallyAsymptoticallyStable
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) sirsiDiseaseFree ∧
    IsExpStableOn
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
    sirsiEndemic campinasMu campinasGamma campinasAlpha θ
      campinasBeta1 campinasBeta2 campinasBeta3 ∉ sirsiReducedSimplex := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := campinas_rates_pos
  exact sirsi_diseaseFree_regime_of_gt hμ hγ hα hβ₁ hβ₂ hβ₃ (campinasThetaCrit_def ▸ hθ) hθ1

/-- **Campinas $\theta \ge 1 / 2$ disease-free stability ($\omega = 0$)**: holds for all
$1 / 2 \le \theta < 1$. -/
theorem campinas_sirsi_diseaseFree_of_one_half_le {θ : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1) :
    IsLocallyAsymptoticallyStable
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) sirsiDiseaseFree ∧
    IsExpStableOn
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
    sirsiEndemic campinasMu campinasGamma campinasAlpha θ
      campinasBeta1 campinasBeta2 campinasBeta3 ∉ sirsiReducedSimplex :=
  campinas_sirsi_diseaseFree_of_thetaCrit_lt (by linarith [campinasThetaCrit_bounds.2]) hθ1

/-- Concrete Campinas vaccination-free disease-free benchmarks at $\theta \in \{1 / 2, 7 / 10\}$. -/
theorem campinas_sirsi_diseaseFree_benchmarks :
    ∀ θ ∈ ({(1 / 2 : ℝ), 7 / 10} : Set ℝ),
      IsLocallyAsymptoticallyStable
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) sirsiDiseaseFree ∧
      IsExpStableOn
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
      sirsiEndemic campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3 ∉ sirsiReducedSimplex := by
  rintro θ (rfl | rfl)
  · exact campinas_sirsi_diseaseFree_of_one_half_le le_rfl (by norm_num)
  · exact campinas_sirsi_diseaseFree_of_one_half_le (by norm_num) (by norm_num)

/-- **Campinas supercritical endemic regime ($\omega = 0$, $\theta < \theta_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiDiseaseFree` is Lyapunov unstable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and in $\mathbb{R}^3$, while
`Papers.arxiv_2104_07402.sirsiEndemic` is feasible, positive, and locally asymptotically and
exponentially stable. -/
theorem campinas_sirsi_endemic_of_lt_thetaCrit {θ : ℝ} (hθ : θ < campinasThetaCrit) :
    ¬ IsLyapunovStableOn
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
    ¬ IsLyapunovStable
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) sirsiDiseaseFree ∧
    sirsiEndemic campinasMu campinasGamma campinasAlpha θ
      campinasBeta1 campinasBeta2 campinasBeta3 ∈ sirsiReducedSimplex ∧
    0 < sirsiEndemic campinasMu campinasGamma campinasAlpha θ
      campinasBeta1 campinasBeta2 campinasBeta3 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3)
      (sirsiEndemic campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) ∧
    IsExpStableOn
      (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex
      (sirsiEndemic campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3) := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := campinas_rates_pos
  exact sirsi_endemic_regime_of_lt hμ hγ hα hβ₁ hβ₂ hβ₃ (campinasThetaCrit_def ▸ hθ)

/-- Concrete Campinas vaccination-free endemic benchmarks at $\theta \in \{0, 3 / 10,$
`Papers.arxiv_2104_07402.campinasTheta`$\}$. -/
theorem campinas_sirsi_endemic_benchmarks :
    ∀ θ ∈ ({(0 : ℝ), 3 / 10, campinasTheta} : Set ℝ),
      ¬ IsLyapunovStableOn
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
      ¬ IsLyapunovStable
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) sirsiDiseaseFree ∧
      sirsiEndemic campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3 ∈ sirsiReducedSimplex ∧
      0 < sirsiEndemic campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3 1 ∧
      IsLocallyAsymptoticallyStable
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3)
        (sirsiEndemic campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) ∧
      IsExpStableOn
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex
        (sirsiEndemic campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) := by
  rintro θ (rfl | rfl | rfl)
  · exact campinas_sirsi_endemic_of_lt_thetaCrit (by linarith [campinasThetaCrit_bounds.1])
  · exact campinas_sirsi_endemic_of_lt_thetaCrit (by linarith [campinasThetaCrit_bounds.1])
  · exact campinas_sirsi_endemic_of_lt_thetaCrit
      (by rw [campinasTheta_def]; linarith [campinasThetaCrit_bounds.1])

/-- **São Paulo subcritical social-distancing regime ($\omega = 0$,
$\theta_{\mathrm{crit}} < \theta < 1$)**: `Papers.arxiv_2104_07402.sirsiDiseaseFree` is locally
asymptotically and simplex-exponentially stable, and `Papers.arxiv_2104_07402.sirsiEndemic` lies
outside `Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem saoPaulo_sirsi_diseaseFree_of_thetaCrit_lt {θ : ℝ} (hθ : saoPauloThetaCrit < θ)
    (hθ1 : θ < 1) :
    IsLocallyAsymptoticallyStable
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiDiseaseFree ∧
    IsExpStableOn
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
    sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ∉ sirsiReducedSimplex := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := saoPaulo_rates_pos
  exact sirsi_diseaseFree_regime_of_gt hμ hγ hα hβ₁ hβ₂ hβ₃ (saoPauloThetaCrit_def ▸ hθ) hθ1

/-- Concrete São Paulo vaccination-free disease-free benchmark at $\theta = 7 / 10$. -/
theorem saoPaulo_sirsi_diseaseFree_seven_tenths :
    IsLocallyAsymptoticallyStable
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha (7 / 10)
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiDiseaseFree ∧
    IsExpStableOn
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha (7 / 10)
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
    sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha (7 / 10)
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ∉ sirsiReducedSimplex :=
  saoPaulo_sirsi_diseaseFree_of_thetaCrit_lt (by linarith [saoPauloThetaCrit_bounds.2])
    (by norm_num)

/-- **São Paulo supercritical endemic regime ($\omega = 0$, $\theta < \theta_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiDiseaseFree` is Lyapunov unstable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and in $\mathbb{R}^3$, while
`Papers.arxiv_2104_07402.sirsiEndemic` is feasible, positive, and locally asymptotically and
exponentially stable. -/
theorem saoPaulo_sirsi_endemic_of_lt_thetaCrit {θ : ℝ} (hθ : θ < saoPauloThetaCrit) :
    ¬ IsLyapunovStableOn
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
    ¬ IsLyapunovStable
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiDiseaseFree ∧
    sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ∈ sirsiReducedSimplex ∧
    0 < sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3)
      (sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) ∧
    IsExpStableOn
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex
      (sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := saoPaulo_rates_pos
  exact sirsi_endemic_regime_of_lt hμ hγ hα hβ₁ hβ₂ hβ₃ (saoPauloThetaCrit_def ▸ hθ)

/-- Concrete São Paulo vaccination-free endemic benchmarks at $\theta \in \{0, 3 / 10,$
`Papers.arxiv_2104_07402.saoPauloTheta`$, 1 / 2\}$. -/
theorem saoPaulo_sirsi_endemic_benchmarks :
    ∀ θ ∈ ({(0 : ℝ), 3 / 10, saoPauloTheta, 1 / 2} : Set ℝ),
      ¬ IsLyapunovStableOn
        (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
      ¬ IsLyapunovStable
        (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiDiseaseFree ∧
      sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ∈ sirsiReducedSimplex ∧
      0 < sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 1 ∧
      IsLocallyAsymptoticallyStable
        (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3)
        (sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) ∧
      IsExpStableOn
        (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex
        (sirsiEndemic saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) := by
  rintro θ (rfl | rfl | rfl | rfl)
  · exact saoPaulo_sirsi_endemic_of_lt_thetaCrit (by linarith [saoPauloThetaCrit_bounds.1])
  · exact saoPaulo_sirsi_endemic_of_lt_thetaCrit (by linarith [saoPauloThetaCrit_bounds.1])
  · exact saoPaulo_sirsi_endemic_of_lt_thetaCrit
      (by rw [saoPauloTheta_def]; linarith [saoPauloThetaCrit_bounds.1])
  · exact saoPaulo_sirsi_endemic_of_lt_thetaCrit one_half_lt_saoPauloThetaCrit

/-! ### Vaccination (`ω ≥ 0`) Regimes at Baseline Social Distancing -/

/-- **Santos supercritical vaccination regime ($\omega > \omega_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is locally asymptotically and
simplex-exponentially stable, while `Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and is not Lyapunov stable. -/
theorem santos_vaccine_diseaseFree_of_omegaCrit_lt {ω : ℝ} (hω : santosOmegaCrit < ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
      santosBeta1 santosBeta2 santosBeta3 ω ∉ sirsiReducedSimplex ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω)
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, hθ, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  exact vaccine_diseaseFree_regime_of_gt hμ hγ hα hθ hβ₁ hβ₂ hβ₃
    (santosOmegaCrit_pos.trans hω).le (santosOmegaCrit_def ▸ hω)

/-- For Santos at baseline `Papers.arxiv_2104_07402.santosTheta`, every $\omega \ge 1 / 10$
stabilizes `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` and excludes
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` from
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem santos_vaccine_diseaseFree_of_one_tenth_le {ω : ℝ} (hω : 1 / 10 ≤ ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
      santosBeta1 santosBeta2 santosBeta3 ω ∉ sirsiReducedSimplex := by
  obtain ⟨hlas, hexp, hnmem, -⟩ :=
    santos_vaccine_diseaseFree_of_omegaCrit_lt (by linarith [santosOmegaCrit_bounds.2])
  exact ⟨hlas, hexp, hnmem⟩

/-- **Santos subcritical vaccination regime ($0 \le \omega < \omega_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is Lyapunov unstable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and in $\mathbb{R}^3$, while
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is feasible, positive, and locally asymptotically
and exponentially stable. -/
theorem santos_vaccine_endemic_of_lt_omegaCrit {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ω < santosOmegaCrit) :
    ¬ IsLyapunovStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
      santosBeta1 santosBeta2 santosBeta3 ω ∈ sirsiReducedSimplex ∧
    0 < sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
      santosBeta1 santosBeta2 santosBeta3 ω 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω)
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω) sirsiReducedSimplex
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, hθ, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  exact vaccine_endemic_regime_of_lt hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hω0 (santosOmegaCrit_def ▸ hω)

/-- Concrete Santos subcritical vaccination benchmarks at $\omega \in \{0, 4 / 1000, 1 / 100\}$. -/
theorem santos_vaccine_endemic_benchmarks :
    ∀ ω ∈ ({(0 : ℝ), 4 / 1000, 1 / 100} : Set ℝ),
      ¬ IsLyapunovStableOn
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
          santosBeta1 santosBeta2 santosBeta3 ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
      ¬ IsLyapunovStable
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
          santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
      sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω ∈ sirsiReducedSimplex ∧
      0 < sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 ω 1 ∧
      IsLocallyAsymptoticallyStable
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
          santosBeta1 santosBeta2 santosBeta3 ω)
        (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
          santosBeta1 santosBeta2 santosBeta3 ω) ∧
      IsExpStableOn
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
          santosBeta1 santosBeta2 santosBeta3 ω) sirsiReducedSimplex
        (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
          santosBeta1 santosBeta2 santosBeta3 ω) := by
  rintro ω (rfl | rfl | rfl)
  · exact santos_vaccine_endemic_of_lt_omegaCrit le_rfl santosOmegaCrit_pos
  · exact santos_vaccine_endemic_of_lt_omegaCrit (by norm_num)
      (by linarith [santosOmegaCrit_bounds.1])
  · exact santos_vaccine_endemic_of_lt_omegaCrit (by norm_num)
      (by linarith [santosOmegaCrit_bounds.1])

/-- **Campinas supercritical vaccination regime ($\omega > \omega_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is locally asymptotically and
simplex-exponentially stable, while `Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and is not Lyapunov stable. -/
theorem campinas_vaccine_diseaseFree_of_omegaCrit_lt {ω : ℝ} (hω : campinasOmegaCrit < ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
      campinasBeta1 campinasBeta2 campinasBeta3 ω ∉ sirsiReducedSimplex ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      (sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, hθ, hβ₁, hβ₂, hβ₃⟩ := campinas_rates_pos
  exact vaccine_diseaseFree_regime_of_gt hμ hγ hα hθ hβ₁ hβ₂ hβ₃
    (campinasOmegaCrit_pos.trans hω).le (campinasOmegaCrit_def ▸ hω)

/-- For Campinas at baseline `Papers.arxiv_2104_07402.campinasTheta`, every $\omega \ge 1 / 10$
stabilizes `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` and excludes
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` from
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem campinas_vaccine_diseaseFree_of_one_tenth_le {ω : ℝ} (hω : 1 / 10 ≤ ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
      campinasBeta1 campinasBeta2 campinasBeta3 ω ∉ sirsiReducedSimplex := by
  obtain ⟨hlas, hexp, hnmem, -⟩ :=
    campinas_vaccine_diseaseFree_of_omegaCrit_lt (by linarith [campinasOmegaCrit_bounds.2])
  exact ⟨hlas, hexp, hnmem⟩

/-- **Campinas subcritical vaccination regime ($0 \le \omega < \omega_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is Lyapunov unstable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and in $\mathbb{R}^3$, while
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is feasible, positive, and locally asymptotically
and exponentially stable. -/
theorem campinas_vaccine_endemic_of_lt_omegaCrit {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ω < campinasOmegaCrit) :
    ¬ IsLyapunovStableOn
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
      campinasBeta1 campinasBeta2 campinasBeta3 ω ∈ sirsiReducedSimplex ∧
    0 < sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
      campinasBeta1 campinasBeta2 campinasBeta3 ω 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      (sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω) sirsiReducedSimplex
      (sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, hθ, hβ₁, hβ₂, hβ₃⟩ := campinas_rates_pos
  exact vaccine_endemic_regime_of_lt hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hω0 (campinasOmegaCrit_def ▸ hω)

/-- Concrete Campinas subcritical vaccination benchmarks at $\omega \in \{0, 4 / 1000\}$. -/
theorem campinas_vaccine_endemic_benchmarks :
    ∀ ω ∈ ({(0 : ℝ), 4 / 1000} : Set ℝ),
      ¬ IsLyapunovStableOn
        (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
          campinasBeta1 campinasBeta2 campinasBeta3 ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
      ¬ IsLyapunovStable
        (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
          campinasBeta1 campinasBeta2 campinasBeta3 ω)
        (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
      sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω ∈ sirsiReducedSimplex ∧
      0 < sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 ω 1 ∧
      IsLocallyAsymptoticallyStable
        (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
          campinasBeta1 campinasBeta2 campinasBeta3 ω)
        (sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
          campinasBeta1 campinasBeta2 campinasBeta3 ω) ∧
      IsExpStableOn
        (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
          campinasBeta1 campinasBeta2 campinasBeta3 ω) sirsiReducedSimplex
        (sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha campinasTheta
          campinasBeta1 campinasBeta2 campinasBeta3 ω) := by
  rintro ω (rfl | rfl)
  · exact campinas_vaccine_endemic_of_lt_omegaCrit le_rfl campinasOmegaCrit_pos
  · exact campinas_vaccine_endemic_of_lt_omegaCrit (by norm_num)
      (by linarith [campinasOmegaCrit_bounds.1])

/-- **São Paulo supercritical vaccination regime ($\omega > \omega_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is locally asymptotically and
simplex-exponentially stable, while `Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and is not Lyapunov stable. -/
theorem saoPaulo_vaccine_diseaseFree_of_omegaCrit_lt {ω : ℝ} (hω : saoPauloOmegaCrit < ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
    sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω ∉ sirsiReducedSimplex ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      (sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, hθ, hβ₁, hβ₂, hβ₃⟩ := saoPaulo_rates_pos
  exact vaccine_diseaseFree_regime_of_gt hμ hγ hα hθ hβ₁ hβ₂ hβ₃
    (saoPauloOmegaCrit_pos.trans hω).le (saoPauloOmegaCrit_def ▸ hω)

/-- For São Paulo at baseline `Papers.arxiv_2104_07402.saoPauloTheta`, every $\omega \ge 1 / 10$
stabilizes `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` and excludes
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` from
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem saoPaulo_vaccine_diseaseFree_of_one_tenth_le {ω : ℝ} (hω : 1 / 10 ≤ ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
    sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω ∉ sirsiReducedSimplex := by
  obtain ⟨hlas, hexp, hnmem, -⟩ :=
    saoPaulo_vaccine_diseaseFree_of_omegaCrit_lt (by linarith [saoPauloOmegaCrit_bounds.2])
  exact ⟨hlas, hexp, hnmem⟩

/-- **São Paulo subcritical vaccination regime ($0 \le \omega < \omega_{\mathrm{crit}}$)**:
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is Lyapunov unstable on
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and in $\mathbb{R}^3$, while
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is feasible, positive, and locally asymptotically
and exponentially stable. -/
theorem saoPaulo_vaccine_endemic_of_lt_omegaCrit {ω : ℝ} (hω0 : 0 ≤ ω)
    (hω : ω < saoPauloOmegaCrit) :
    ¬ IsLyapunovStableOn
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
    sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω ∈ sirsiReducedSimplex ∧
    0 < sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
      saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
      (sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) sirsiReducedSimplex
      (sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, hθ, hβ₁, hβ₂, hβ₃⟩ := saoPaulo_rates_pos
  exact vaccine_endemic_regime_of_lt hμ hγ hα hθ hβ₁ hβ₂ hβ₃ hω0 (saoPauloOmegaCrit_def ▸ hω)

/-- Concrete São Paulo subcritical vaccination benchmarks at $\omega \in \{0, 4 / 1000\}$. -/
theorem saoPaulo_vaccine_endemic_benchmarks :
    ∀ ω ∈ ({(0 : ℝ), 4 / 1000} : Set ℝ),
      ¬ IsLyapunovStableOn
        (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
      ¬ IsLyapunovStable
        (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
        (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma ω) ∧
      sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω ∈ sirsiReducedSimplex ∧
      0 < sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω 1 ∧
      IsLocallyAsymptoticallyStable
        (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω)
        (sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) ∧
      IsExpStableOn
        (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) sirsiReducedSimplex
        (sirsiVaccineEndemic saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 ω) := by
  rintro ω (rfl | rfl)
  · exact saoPaulo_vaccine_endemic_of_lt_omegaCrit le_rfl saoPauloOmegaCrit_pos
  · exact saoPaulo_vaccine_endemic_of_lt_omegaCrit (by norm_num)
      (by linarith [saoPauloOmegaCrit_bounds.1])

/-- **Cross-city regime contrast at $\omega = 1 / 100$**: $\omega = 0.01$ stabilizes
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` in Campinas and São Paulo, while Santos
remains in the stable endemic regime. -/
theorem vaccine_one_hundredth_city_contrast :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha campinasTheta
        campinasBeta1 campinasBeta2 campinasBeta3 (1 / 100))
      (sirsiVaccineDiseaseFree campinasMu campinasGamma (1 / 100)) ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField saoPauloMu saoPauloGamma saoPauloAlpha saoPauloTheta
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3 (1 / 100))
      (sirsiVaccineDiseaseFree saoPauloMu saoPauloGamma (1 / 100)) ∧
    ¬ IsLyapunovStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 100))
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma (1 / 100)) ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 100))
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 100)) :=
  ⟨(campinas_vaccine_diseaseFree_of_omegaCrit_lt (by linarith [campinasOmegaCrit_bounds.2])).1,
    (saoPaulo_vaccine_diseaseFree_of_omegaCrit_lt (by linarith [saoPauloOmegaCrit_bounds.2])).1,
    (santos_vaccine_endemic_of_lt_omegaCrit (by norm_num)
      (by linarith [santosOmegaCrit_bounds.1])).1,
    (santos_vaccine_endemic_of_lt_omegaCrit (by norm_num)
      (by linarith [santosOmegaCrit_bounds.1])).2.2.2.2.1⟩

/-! ### Combined Social-Distancing and Vaccination Regimes -/

/-- **Santos $\theta \ge 1 / 2$ disease-free stability for all $\omega \ge 0$**: for every
$1 / 2 \le \theta < 1$ and $0 \le \omega$, `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is
locally asymptotically and simplex-exponentially stable and
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem santos_vaccine_diseaseFree_of_one_half_le {θ ω : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hω : 0 ≤ ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha θ
      santosBeta1 santosBeta2 santosBeta3 ω ∉ sirsiReducedSimplex := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  have hgt : santosThetaCrit < θ := by linarith [santosThetaCrit_bounds.2]
  exact vaccine_diseaseFree_regime_of_thetaCrit_lt hμ hγ hα hβ₁ hβ₂ hβ₃
    (santosThetaCrit_def ▸ hgt) hθ1 hω

/-- **Campinas $\theta \ge 1 / 2$ disease-free stability for all $\omega \ge 0$**: for every
$1 / 2 \le \theta < 1$ and $0 \le \omega$, `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is
locally asymptotically and simplex-exponentially stable and
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem campinas_vaccine_diseaseFree_of_one_half_le {θ ω : ℝ} (hθ : 1 / 2 ≤ θ) (hθ1 : θ < 1)
    (hω : 0 ≤ ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
    sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha θ
      campinasBeta1 campinasBeta2 campinasBeta3 ω ∉ sirsiReducedSimplex := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := campinas_rates_pos
  have hgt : campinasThetaCrit < θ := by linarith [campinasThetaCrit_bounds.2]
  exact vaccine_diseaseFree_regime_of_thetaCrit_lt hμ hγ hα hβ₁ hβ₂ hβ₃
    (campinasThetaCrit_def ▸ hgt) hθ1 hω

/-- **Below-half social-distancing window contrasting Santos and Campinas with São Paulo**:
for every $\theta$ with `Papers.arxiv_2104_07402.campinasThetaCrit` $< \theta < 1 / 2$, both
Santos and Campinas are in the locally asymptotically and simplex-exponentially stable disease-free
regime at $\omega = 0$ and for every $0 \le \omega$, while
$1 / 2 <$ `Papers.arxiv_2104_07402.saoPauloThetaCrit` and São Paulo remains Lyapunov unstable at
`Papers.arxiv_2104_07402.sirsiDiseaseFree`. -/
theorem santos_campinas_below_one_half_diseaseFree {θ : ℝ} (hθ : campinasThetaCrit < θ)
    (hθ_half : θ < 1 / 2) :
    (IsLocallyAsymptoticallyStable
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        sirsiDiseaseFree ∧
      IsExpStableOn
        (sirsiReducedField santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3)
        sirsiReducedSimplex sirsiDiseaseFree ∧
      sirsiEndemic santosMu santosGamma santosAlpha θ santosBeta1 santosBeta2 santosBeta3 ∉
        sirsiReducedSimplex) ∧
    (IsLocallyAsymptoticallyStable
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) sirsiDiseaseFree ∧
      IsExpStableOn
        (sirsiReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
      sirsiEndemic campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3 ∉ sirsiReducedSimplex) ∧
    (∀ ω : ℝ, 0 ≤ ω →
      IsLocallyAsymptoticallyStable
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
          santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
      IsExpStableOn
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
          santosBeta1 santosBeta2 santosBeta3 ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
      sirsiVaccineEndemic santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω ∉ sirsiReducedSimplex) ∧
    (∀ ω : ℝ, 0 ≤ ω →
      IsLocallyAsymptoticallyStable
        (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3 ω)
        (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
      IsExpStableOn
        (sirsiVaccineReducedField campinasMu campinasGamma campinasAlpha θ
          campinasBeta1 campinasBeta2 campinasBeta3 ω)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree campinasMu campinasGamma ω) ∧
      sirsiVaccineEndemic campinasMu campinasGamma campinasAlpha θ
        campinasBeta1 campinasBeta2 campinasBeta3 ω ∉ sirsiReducedSimplex) ∧
    (1 / 2 < saoPauloThetaCrit ∧
      ¬ IsLyapunovStableOn
        (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha θ
          saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex sirsiDiseaseFree) := by
  have hθ1 : θ < 1 := by linarith
  have hθ_santos : santosThetaCrit < θ := by
    linarith [santosThetaCrit_bounds.2, campinasThetaCrit_bounds.1]
  obtain ⟨hsμ, hsγ, hsα, -, hsβ₁, hsβ₂, hsβ₃⟩ := santos_rates_pos
  obtain ⟨hcμ, hcγ, hcα, -, hcβ₁, hcβ₂, hcβ₃⟩ := campinas_rates_pos
  refine ⟨santos_sirsi_diseaseFree_of_thetaCrit_lt hθ_santos hθ1,
    campinas_sirsi_diseaseFree_of_thetaCrit_lt hθ hθ1,
    fun ω hω ↦ vaccine_diseaseFree_regime_of_thetaCrit_lt hsμ hsγ hsα hsβ₁ hsβ₂ hsβ₃
      (santosThetaCrit_def ▸ hθ_santos) hθ1 hω,
    fun ω hω ↦ vaccine_diseaseFree_regime_of_thetaCrit_lt hcμ hcγ hcα hcβ₁ hcβ₂ hcβ₃
      (campinasThetaCrit_def ▸ hθ) hθ1 hω,
    one_half_lt_saoPauloThetaCrit,
    (saoPaulo_sirsi_endemic_of_lt_thetaCrit (hθ_half.trans one_half_lt_saoPauloThetaCrit)).1⟩

/-! ### Santos Low-Isolation ($\theta \le 3 / 10$) Vaccination Trade-Off -/

/-- At low social distancing $\theta = 3 / 10$ in Santos, $3 / 100 < \omega_{\mathrm{crit}}(3 / 10)
< 4 / 100$. -/
theorem santos_low_isolation_threshold_bounds :
    3 / 100 <
        sirsiVaccineThreshold santosMu santosGamma santosAlpha (3 / 10) santosBeta1 santosBeta2 ∧
      sirsiVaccineThreshold santosMu santosGamma santosAlpha (3 / 10) santosBeta1 santosBeta2 <
        4 / 100 := by
  rw [sirsiVaccineThreshold_eq, santosMu_def, santosGamma_def, santosAlpha_def, santosBeta1_def,
    santosBeta2_def]; norm_num

/-- **Santos low-isolation ($\theta = 3 / 10$) high-vaccination eradication ($\omega \ge 4 / 10$)**:
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is locally asymptotically and
simplex-exponentially stable and `Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem santos_low_isolation_diseaseFree_of_ge {ω : ℝ} (hω : 4 / 10 ≤ ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha (3 / 10)
      santosBeta1 santosBeta2 santosBeta3 ω ∉ sirsiReducedSimplex := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  obtain ⟨hlas, hexp, hnmem, -⟩ := vaccine_diseaseFree_regime_of_gt (ω := ω)
    hμ hγ hα (by norm_num : (3 / 10 : ℝ) < 1) hβ₁ hβ₂ hβ₃ (by linarith)
    (by linarith [santos_low_isolation_threshold_bounds.2])
  exact ⟨hlas, hexp, hnmem⟩

/-- **Santos low-isolation ($0 \le \theta \le 3 / 10$) high-vaccination eradication
($\omega \ge 4 / 10$)**: for every $0 \le \theta \le 3 / 10$ and $4 / 10 \le \omega$,
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is locally asymptotically and
simplex-exponentially stable and `Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex`. -/
theorem santos_low_isolation_diseaseFree_for_all_le {θ ω : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 3 / 10)
    (hω : 4 / 10 ≤ ω) :
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha θ
      santosBeta1 santosBeta2 santosBeta3 ω ∉ sirsiReducedSimplex := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  have hzero : sirsiVaccineThreshold santosMu santosGamma santosAlpha 0
      santosBeta1 santosBeta2 < 1 / 10 := by
    rw [sirsiVaccineThreshold_eq, santosMu_def, santosGamma_def, santosAlpha_def, santosBeta1_def,
      santosBeta2_def]; norm_num
  have hle := sirsiVaccineThreshold_antitone_theta (add_pos hμ hγ) hα
    (add_pos (add_pos hβ₁ hβ₂) hμ) hθ0
  obtain ⟨hlas, hexp, hnmem, -⟩ := vaccine_diseaseFree_regime_of_gt (θ := θ) (ω := ω)
    hμ hγ hα (by linarith : θ < 1) hβ₁ hβ₂ hβ₃ (by linarith) (by linarith)
  exact ⟨hlas, hexp, hnmem⟩

/-- **Santos low-isolation ($\theta = 3 / 10$) insufficient-vaccination persistence
($0 \le \omega \le 3 / 100$)**: `Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is Lyapunov
unstable and `Papers.arxiv_2104_07402.sirsiVaccineEndemic` is feasible, positive, and locally
asymptotically and exponentially stable. -/
theorem santos_low_isolation_endemic_of_le {ω : ℝ} (hω0 : 0 ≤ ω) (hω : ω ≤ 3 / 100) :
    ¬ IsLyapunovStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha (3 / 10)
      santosBeta1 santosBeta2 santosBeta3 ω ∈ sirsiReducedSimplex ∧
    0 < sirsiVaccineEndemic santosMu santosGamma santosAlpha (3 / 10)
      santosBeta1 santosBeta2 santosBeta3 ω 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω)
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω) sirsiReducedSimplex
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha (3 / 10)
        santosBeta1 santosBeta2 santosBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  exact vaccine_endemic_regime_of_lt hμ hγ hα (by norm_num : (3 / 10 : ℝ) < 1) hβ₁ hβ₂ hβ₃ hω0
    (hω.trans_lt santos_low_isolation_threshold_bounds.1)

/-- **Santos low-isolation ($\theta \le 3 / 10$) insufficient-vaccination persistence
($0 \le \omega \le 3 / 100$)**: for every $\theta \le 3 / 10$ and $0 \le \omega \le 3 / 100$,
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is Lyapunov unstable and
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` is feasible, positive, and locally asymptotically
and exponentially stable. -/
theorem santos_low_isolation_endemic_for_all_le {θ ω : ℝ} (hθ : θ ≤ 3 / 10)
    (hω0 : 0 ≤ ω) (hω : ω ≤ 3 / 100) :
    ¬ IsLyapunovStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω)
      sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω) (sirsiVaccineDiseaseFree santosMu santosGamma ω) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha θ
      santosBeta1 santosBeta2 santosBeta3 ω ∈ sirsiReducedSimplex ∧
    0 < sirsiVaccineEndemic santosMu santosGamma santosAlpha θ
      santosBeta1 santosBeta2 santosBeta3 ω 1 ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω)
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω) ∧
    IsExpStableOn
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω) sirsiReducedSimplex
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha θ
        santosBeta1 santosBeta2 santosBeta3 ω) := by
  obtain ⟨hμ, hγ, hα, -, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  have hle := sirsiVaccineThreshold_antitone_theta (add_pos hμ hγ) hα
    (add_pos (add_pos hβ₁ hβ₂) hμ) hθ
  exact vaccine_endemic_regime_of_lt hμ hγ hα (by linarith) hβ₁ hβ₂ hβ₃ hω0
    ((hω.trans_lt santos_low_isolation_threshold_bounds.1).trans_le hle)

end DynamicalScenarios

/-! ## 4. Municipal Counterexamples for Statement Discrepancies -/

section Counterexamples

/-- **Municipal counterexample on Santos fitted parameters at $\omega = 1 / 10$ and
$\omega = 0$**: at $\omega = 1 / 10$, `Papers.arxiv_2104_07402.santosOmegaCrit` $< 1 / 10$ and
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is locally asymptotically stable while
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` lies outside
`Papers.arxiv_2104_07402.sirsiReducedSimplex` and is not Lyapunov stable; at $\omega = 0$,
`¬ santosOmegaCrit < 0` while `Papers.arxiv_2104_07402.sirsiVaccineEig3` $< 0$. -/
theorem santos_line746_counterexample :
    santosOmegaCrit < 1 / 10 ∧
    IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 10))
      (sirsiVaccineDiseaseFree santosMu santosGamma (1 / 10)) ∧
    sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
      santosBeta1 santosBeta2 santosBeta3 (1 / 10) ∉ sirsiReducedSimplex ∧
    ¬ IsLyapunovStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 10))
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 10)) ∧
    ¬ IsLocallyAsymptoticallyStable
      (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 10))
      (sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 (1 / 10)) ∧
    ¬ santosOmegaCrit < 0 ∧
    sirsiVaccineEig3 santosMu santosBeta3 < 0 := by
  obtain ⟨hμ, -, -, -, -, -, hβ₃⟩ := santos_rates_pos
  have hgt : santosOmegaCrit < 1 / 10 := by linarith [santosOmegaCrit_bounds.2]
  obtain ⟨hlas_df, -, hnmem, hnlyap⟩ := santos_vaccine_diseaseFree_of_omegaCrit_lt hgt
  exact ⟨hgt, hlas_df, hnmem, hnlyap, fun h ↦ hnlyap h.isLyapunovStable,
    not_lt.mpr santosOmegaCrit_pos.le, sirsiVaccineEig3_neg (add_pos hβ₃ hμ)⟩

/-- **Municipal boundary-coalescence counterexample on Santos fitted parameters**: at the
unmodified fitted Santos parameters with $\omega =$ `Papers.arxiv_2104_07402.santosOmegaCrit`
$> 0$, the weak threshold inequality holds with equality,
`Papers.arxiv_2104_07402.sirsiVaccineEndemic` coalesces with
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` ($i^\ast = 0$,
`Papers.arxiv_2104_07402.sirsiVaccineEig2` $= 0$), and
`Papers.arxiv_2104_07402.sirsiVaccineDiseaseFree` is Lyapunov stable relative to
`Papers.arxiv_2104_07402.sirsiReducedSimplex` (and likewise at $\theta =$
`Papers.arxiv_2104_07402.santosThetaCrit` $\in (0, 1)$, $\omega = 0$). -/
theorem santos_boundary_coalescence_counterexample :
    (0 < santosOmegaCrit ∧
      santosOmegaCrit ≤ sirsiVaccineThreshold santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 ∧
      sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 santosOmegaCrit =
        sirsiVaccineDiseaseFree santosMu santosGamma santosOmegaCrit ∧
      sirsiVaccineEndemic santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosBeta3 santosOmegaCrit 1 = 0 ∧
      sirsiVaccineEig2 santosMu santosGamma santosAlpha santosTheta
        santosBeta1 santosBeta2 santosOmegaCrit = 0 ∧
      IsLyapunovStableOn
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosTheta
          santosBeta1 santosBeta2 santosBeta3 santosOmegaCrit)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma santosOmegaCrit)) ∧
    ((0 < santosThetaCrit ∧ santosThetaCrit < 1) ∧
      sirsiVaccineThreshold santosMu santosGamma santosAlpha santosThetaCrit
        santosBeta1 santosBeta2 = 0 ∧
      0 ≤ sirsiVaccineThreshold santosMu santosGamma santosAlpha santosThetaCrit
        santosBeta1 santosBeta2 ∧
      sirsiVaccineEndemic santosMu santosGamma santosAlpha santosThetaCrit
        santosBeta1 santosBeta2 santosBeta3 0 =
        sirsiVaccineDiseaseFree santosMu santosGamma 0 ∧
      IsLyapunovStableOn
        (sirsiVaccineReducedField santosMu santosGamma santosAlpha santosThetaCrit
          santosBeta1 santosBeta2 santosBeta3 0)
        sirsiReducedSimplex (sirsiVaccineDiseaseFree santosMu santosGamma 0)) := by
  obtain ⟨hμ, hγ, hα, hθ, hβ₁, hβ₂, hβ₃⟩ := santos_rates_pos
  have hβ : 0 < santosBeta1 + santosBeta2 + santosMu := add_pos (add_pos hβ₁ hβ₂) hμ
  have hμγω : 0 < santosMu + santosGamma + santosOmegaCrit := by linarith [santosOmegaCrit_pos]
  have hcoal1 := (sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff santosBeta3
    hμγω.ne' (mul_pos hα (sub_pos.mpr hθ)).ne' hβ.ne').mpr santosOmegaCrit_def
  have heig2 : sirsiVaccineEig2 santosMu santosGamma santosAlpha santosTheta
      santosBeta1 santosBeta2 santosOmegaCrit = 0 := by
    rw [eq_iff_le_not_lt, ← not_lt, sirsiVaccineEig2_pos_iff santosAlpha santosTheta hμγω hβ,
      sirsiVaccineEig2_neg_iff santosAlpha santosTheta hμγω hβ, ← santosOmegaCrit_def]
    exact ⟨lt_irrefl _, lt_irrefl _⟩
  have hθc : 0 < santosThetaCrit ∧ santosThetaCrit < 1 :=
    ⟨by linarith [santosThetaCrit_bounds.1], by linarith [santosThetaCrit_bounds.2]⟩
  have hthresh0 : sirsiVaccineThreshold santosMu santosGamma santosAlpha santosThetaCrit
      santosBeta1 santosBeta2 = 0 := by
    rw [sirsiVaccineThreshold_def, (santos_R0_eq_one_iff _).mpr rfl, sub_self, zero_mul]
  have hcoal2 := (sirsiVaccineEndemic_eq_sirsiVaccineDiseaseFree_iff santosBeta3 (by linarith)
    (mul_pos hα (sub_pos.mpr hθc.2)).ne' hβ.ne').mpr hthresh0.symm
  exact ⟨⟨santosOmegaCrit_pos, santosOmegaCrit_def.le, hcoal1,
      by rw [hcoal1, sirsiVaccineDiseaseFree_apply_one], heig2,
      isLyapunovStableOn_sirsiVaccineDiseaseFree_of_eq_threshold
        hμ hγ.le hβ₁.le hβ₂.le hβ₃.le santosOmegaCrit_pos.le santosOmegaCrit_def⟩,
    ⟨hθc, hthresh0, hthresh0.ge, hcoal2,
      isLyapunovStableOn_sirsiVaccineDiseaseFree_of_eq_threshold
        hμ hγ.le hβ₁.le hβ₂.le hβ₃.le le_rfl hthresh0.symm⟩⟩

/-- **Municipal counterexample on São Paulo fitted parameters at $\omega = 0$ and
$\theta = 505 / 1000$**: although $1 / 2 < 505 / 1000 < 1$,
`Papers.arxiv_2104_07402.saoPauloThetaCrit` exceeds $505 / 1000$, so
$\neg\,\omega_{\mathrm{crit}}(505 / 1000) < 0$ and `Papers.arxiv_2104_07402.sirsiDiseaseFree` is
Lyapunov unstable both relative to `Papers.arxiv_2104_07402.sirsiReducedSimplex` and on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem saoPaulo_line1120_counterexample :
    (1 / 2 < (505 / 1000 : ℝ) ∧ (505 / 1000 : ℝ) < 1) ∧
    ¬ sirsiVaccineThreshold saoPauloMu saoPauloGamma saoPauloAlpha (505 / 1000)
        saoPauloBeta1 saoPauloBeta2 < 0 ∧
    ¬ IsLyapunovStableOn
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha (505 / 1000)
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiReducedSimplex sirsiDiseaseFree ∧
    ¬ IsLyapunovStable
      (sirsiReducedField saoPauloMu saoPauloGamma saoPauloAlpha (505 / 1000)
        saoPauloBeta1 saoPauloBeta2 saoPauloBeta3) sirsiDiseaseFree := by
  obtain ⟨hμ, hγ, -, -, -, -, -⟩ := saoPaulo_rates_pos
  have hlt : (505 / 1000 : ℝ) < saoPauloThetaCrit := by linarith [saoPauloThetaCrit_bounds.1]
  have hR₀ := (saoPaulo_one_lt_R0_iff (505 / 1000)).mpr hlt
  obtain ⟨hnlyapOn, hnlyap, -⟩ := saoPaulo_sirsi_endemic_of_lt_thetaCrit hlt
  have hthresh_pos : 0 < sirsiVaccineThreshold saoPauloMu saoPauloGamma saoPauloAlpha (505 / 1000)
      saoPauloBeta1 saoPauloBeta2 := by
    rw [sirsiVaccineThreshold_def]; exact mul_pos (sub_pos.mpr hR₀) (add_pos hμ hγ)
  exact ⟨⟨by norm_num, by norm_num⟩, not_lt.mpr hthresh_pos.le, hnlyapOn, hnlyap⟩

end Counterexamples

end Papers.arxiv_2104_07402

end
