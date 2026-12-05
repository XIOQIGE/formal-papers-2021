module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muah Kim, Onur Günlü, Rafael F. Schaefer,
   "Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and
   Communication", arXiv:2102.04737 (v1), https://arxiv.org/abs/2102.04737. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Renyi.Gaussian
public import PaperLib.InformationTheory.Renyi.Monotonicity
public import Papers.arxiv_2102_04737.SystemModel

/-!
# Privacy Accounting, Improved RDP-to-DP Conversion, and Composition Comparisons

This module formalizes Rényi differential privacy (RDP) accounting, the improved
Balle–Barthe–Gaboardi / Asoodeh et al. RDP-to-$(\varepsilon, \delta)$-DP conversion, non-asymptotic
and asymptotic Asoodeh et al. Theorem 5 noise variance bounds (Section 3.1, equations (8)–(10), and
Appendix A, equation (23)), and the privacy composition method comparisons of Section 3.2
(`\label{subsec_sim}`, Table 1, equation (13), and Figure 1) of Kim, Günlü, and Schaefer,
*Federated Learning with Local Differential Privacy: Trade-offs between Privacy, Utility, and
Communication* (`arXiv:2102.04737v1`), under standard Lean axioms:

1. **Measure-theoretic Gaussian RDP, $T$-fold composition, and improved RDP-to-DP conversion**:
   `renyiDiv_gaussianLDPMechanism`, `renyiDiv_gaussianLDPMechanism_clipGradient_le`,
   `renyiDiv_pi_le_of_forall_le`, `hellingerIntegral_le_of_renyiDiv_le`,
   `measureReal_le_exp_mul_add_of_renyiDiv_le_improved`,
   `isApproxIndistinguishable_of_renyiDiv_le_improved`,
   `measureReal_le_exp_mul_add_of_renyiDiv_le`, `isApproxIndistinguishable_of_renyiDiv_le`,
   `isApproxIndistinguishable_pi_gaussianLDPMechanism_improved`, and
   `isApproxIndistinguishable_pi_gaussianLDPMechanism`.
2. **Exact non-asymptotic and asymptotic Asoodeh et al. Theorem 5 bounds**: `baseRdpCost`,
   `asoodehOptOrder`, `asoodehSlack`, `asoodehExactNoiseBound`, `asoodehBaseNoiseBound`,
   `proposedNoiseBound`, `proposedExactNoiseBound`,
   `isApproxIndistinguishable_pi_of_gaussian_rdp_asoodehExact`,
   `asoodehExactNoiseBound_sub_asoodehBaseNoiseBound_isBigO`,
   `proposedExactNoiseBound_sub_proposedNoiseBound_isBigO`, and
   `exists_bigO_remainder_isApproxIndistinguishable_pi_of_proposedNoiseBound`.
3. **Section 3.1/3.2 parameter regime and composition comparisons**: `ValidPrivacyRegime`,
   `subsampling_lt_inv_sixteen_mul_iff_sq_lt`, `inv_sixteen_mul_one_e_neg_three_sq`,
   `asoodehBaseNoiseBound_le_iff_proposedNoiseBound_le`, `maNoiseBound`, `ac1ComposedEpsilon`,
   `ac1ComposedDelta`, `ac1NoiseBound`, `ac2NoiseBound`, `maNoiseBound_sub_proposedNoiseBound`,
   `proposedNoiseBound_lt_maNoiseBound`, `maNoiseBound_lt_ac2NoiseBound_iff`,
   `maNoiseBound_lt_ac2NoiseBound`, `proposedNoiseBound_lt_ac2NoiseBound`,
   `proposedNoiseBound_strictMono_T`, `maNoiseBound_strictMono_T`, `ac2NoiseBound_strictMono_T`,
   `exists_validPrivacyRegime_benchmark`, `eventually_proposedNoiseBound_gt_subsampling_ceiling`,
   and `exists_asoodeh_proposedNoiseBound_joint_witness`.

## Source correspondence

- `FL_LDP_ICASSP_latest_v11_LongerWebsiteversion.tex`:
  - Section 3.1 (`\label{sec:pagestyle}`, lines 136–148): `ValidPrivacyRegime` (eqs. (8)–(9)),
    `proposedNoiseBound` (eq. (10), `\label{eq_noise}`).
  - Section 3.2 (`\label{subsec_sim}`, lines 170–245): Table 1 (`proposedNoiseBound`,
    `maNoiseBound`, `ac1ComposedEpsilon`, `ac1ComposedDelta`, `ac1NoiseBound`, `ac2NoiseBound`),
    eq. (13), Figure 1 (`subsampling_lt_inv_sixteen_mul_iff_sq_lt`,
    `inv_sixteen_mul_one_e_neg_three_sq`), and strict monotonicity / dominance comparisons.
  - Appendix A (`\label{app:Theorem1proof}`, lines 261–266, 313–320): Gaussian RDP, $T$-fold
    composition, improved RDP-to-$(\varepsilon, \delta)$ conversion, and Asoodeh et al. Theorem 5
    non-asymptotic and $O((\log\log \delta^{-1})^2 / \log \delta^{-1})$ asymptotic bounds
    (eq. (23)).

## Formalization Notes

In Theorem 1 (equations (8)–(10)) and Appendix A (lines 303–318, equations (20)–(23)), dropping
higher-order terms gives the asymptotic `proposedNoiseBound` under an effective-Gaussian-RDP
hypothesis (`exists_bigO_remainder_isApproxIndistinguishable_pi_of_proposedNoiseBound`), while
equations (9) and (10) become eventually incompatible as $\delta \to 0^+$ for fixed
$q, \varepsilon, T$ (`eventually_proposedNoiseBound_gt_subsampling_ceiling`).
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace Papers.arxiv_2102_04737

/-! ### Measure-Theoretic Gaussian RDP, $T$-Fold Composition, and Improved RDP-to-DP Conversion -/

section MeasureTheoreticRDP

variable {d : ℕ}

/-- **Exact Rényi divergence of the isotropic Gaussian LDP mechanism**: for $C \ne 0$,
$\sigma_k \ne 0$, and $\alpha > 0$,
$D_\alpha(\mathcal{M}_k(\bar{\mathbf{g}}_1) \Vert \mathcal{M}_k(\bar{\mathbf{g}}_2)) =
\frac{\alpha \|\bar{\mathbf{g}}_1 - \bar{\mathbf{g}}_2\|^2}{2 C^2 \sigma_k^2}$. -/
theorem renyiDiv_gaussianLDPMechanism {C σ α : ℝ} (hC : C ≠ 0) (hσ : σ ≠ 0) (hα : 0 < α)
    (gBar₁ gBar₂ : EuclideanSpace ℝ (Fin d)) : InformationTheory.renyiDiv (ENNReal.ofReal α)
        (gaussianLDPMechanism C σ gBar₁) (gaussianLDPMechanism C σ gBar₂) =
      ENNReal.ofReal (α * ‖gBar₁ - gBar₂‖ ^ 2 / (2 * C ^ 2 * σ ^ 2)) := by
  have hmul : C ^ 2 * σ ^ 2 = (C * σ) ^ 2 := by ring
  rw [gaussianLDPMechanism_def, gaussianLDPMechanism_def, hmul,
    InformationTheory.renyiDiv_multivariateGaussian_smul_one gBar₁ gBar₂ (mul_ne_zero hC hσ) hα]
  congr 1; ring

/-- **Single-round clipped Gaussian RDP bound**: for $C > 0$, $\sigma_k \ne 0$, $\alpha > 0$, and
raw gradients $\mathbf{g}_1, \mathbf{g}_2 \in \mathbb{R}^d$, the $2C$ sensitivity of `clipGradient`
gives $D_\alpha(\mathcal{M}_k(\bar{\mathbf{g}}_1) \Vert \mathcal{M}_k(\bar{\mathbf{g}}_2)) \le
\frac{2\alpha}{\sigma_k^2}$. -/
theorem renyiDiv_gaussianLDPMechanism_clipGradient_le {C σ α : ℝ}
    (hC : 0 < C) (hσ : σ ≠ 0) (hα : 0 < α) (g₁ g₂ : EuclideanSpace ℝ (Fin d)) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (gaussianLDPMechanism C σ (clipGradient C g₁))
        (gaussianLDPMechanism C σ (clipGradient C g₂)) ≤ ENNReal.ofReal (2 * α / σ ^ 2) := by
  rw [renyiDiv_gaussianLDPMechanism hC.ne' hσ hα]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : ‖clipGradient C g₁ - clipGradient C g₂‖ ^ 2 ≤ (2 * C) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_clipGradient_sub_clipGradient_le hC g₁ g₂) 2
  have hC2 : 0 < C ^ 2 := sq_pos_of_pos hC
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  calc
    α * ‖clipGradient C g₁ - clipGradient C g₂‖ ^ 2 / (2 * C ^ 2 * σ ^ 2)
      ≤ α * (2 * C) ^ 2 / (2 * C ^ 2 * σ ^ 2) := by gcongr
    _ = 2 * α / σ ^ 2 := by field_simp [hC2.ne', hσ2.ne']

/-- **$T$-fold product composition of Rényi differential privacy**: if each round $t \in
\mathrm{Fin}\,T$ has order-$\alpha$ ($\alpha > 0$) Rényi divergence bounded by $\gamma \ge 0$, then
the $T$-round product measure has Rényi divergence bounded by $T \gamma$. -/
theorem renyiDiv_pi_le_of_forall_le {T : ℕ} {X : Fin T → Type*}
    [∀ t, MeasurableSpace (X t)] (μ ν : ∀ t, Measure (X t))
    [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 ≤ γ)
    (h : ∀ t : Fin T, InformationTheory.renyiDiv (ENNReal.ofReal α) (μ t) (ν t) ≤
      ENNReal.ofReal γ) :
    InformationTheory.renyiDiv (ENNReal.ofReal α) (Measure.pi μ) (Measure.pi ν) ≤
      ENNReal.ofReal ((T : ℝ) * γ) := by
  rw [InformationTheory.renyiDiv_pi μ ν (ENNReal.ofReal_pos.mpr hα).ne']
  calc
    ∑ t : Fin T, InformationTheory.renyiDiv (ENNReal.ofReal α) (μ t) (ν t)
      ≤ ∑ _t : Fin T, ENNReal.ofReal γ := Finset.sum_le_sum fun t _ ↦ h t
    _ = ENNReal.ofReal ((T : ℝ) * γ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul' hγ, ENNReal.ofReal_natCast]

/-- **Absolute continuity and Hellinger-integral bound from finite Rényi divergence**: for
probability measures $\mu, \nu$, $\alpha > 1$, and $\gamma \ge 0$, $D_\alpha(\mu \Vert \nu) \le
\gamma$ implies $\mu \ll \nu$ and $H_\alpha(\mu, \nu) \le \exp((\alpha - 1)\gamma)$. -/
theorem hellingerIntegral_le_of_renyiDiv_le {Θ : Type*} [MeasurableSpace Θ]
    {μ ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α γ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ)
    (hdiv : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal γ) :
    μ ≪ ν ∧ InformationTheory.hellingerIntegral α μ ν ≤
      ENNReal.ofReal (Real.exp ((α - 1) * γ)) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  have hα_ne1 : ENNReal.ofReal α ≠ 1 := fun h1 ↦ by
    have := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal hα₀.le, ENNReal.toReal_one] at this; exact hα.ne' this
  have hμν : μ ≪ ν := by
    by_contra hnot
    have hH := InformationTheory.hellingerIntegral_of_one_lt_of_not_ac hα hnot
    have htop : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν = ∞ := by
      rw [InformationTheory.renyiDiv_ofReal hα₀ hα.ne', hH, ENNReal.log_top,
        EReal.coe_mul_top_of_pos (inv_pos.mpr (sub_pos.mpr hα)), EReal.toENNReal_top]
    exact ENNReal.ofReal_ne_top (top_le_iff.mp (htop ▸ hdiv))
  refine ⟨hμν, ?_⟩
  have hexp := InformationTheory.exp_mul_renyiDiv (μ := μ) (ν := ν) hα_ne0 hα_ne1
    ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hα₀.le] at hexp; rw [← hexp]
  have hmul : (((α - 1 : ℝ) : EReal) *
      (InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν : EReal)) ≤
      ((((α - 1) * γ : ℝ) : EReal)) := by
    rw [EReal.coe_mul]
    refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.mpr (sub_pos.mpr hα).le)
    have hcoe : ((ENNReal.ofReal γ : ℝ≥0∞) : EReal) = (γ : EReal) := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hγ]
    exact hcoe ▸ EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdiv
  exact (EReal.exp_monotone hmul).trans_eq (EReal.exp_coe ((α - 1) * γ))

/-- **Improved one-sided Balle–Barthe–Gaboardi / Asoodeh et al. RDP-to-$(\varepsilon, \delta)$
conversion**: for probability measures $\mu, \nu$, $\alpha > 1$, $\gamma \ge 0$, and $\delta > 0$,
if $D_\alpha(\mu \Vert \nu) \le \gamma$ and
$\gamma + \frac{\log(\delta^{-1}) - \log\alpha}{\alpha - 1} + \log\bigl(1 - \frac{1}{\alpha}\bigr)
\le \varepsilon$, then every measurable event $S$ satisfies
$\mu(S) \le e^\varepsilon \nu(S) + \delta$. -/
theorem measureReal_le_exp_mul_add_of_renyiDiv_le_improved {Θ : Type*} [MeasurableSpace Θ]
    {μ ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α γ ε δ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hdiv : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal γ)
    (hε : γ + (Real.log (δ⁻¹) - Real.log α) / (α - 1) + Real.log (1 - 1 / α) ≤ ε)
    {S : Set Θ} (hS : MeasurableSet S) :
    μ.real S ≤ Real.exp ε * ν.real S + δ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : 0 < α - 1 := sub_pos.mpr hα
  obtain ⟨hμν, hH⟩ := hellingerIntegral_le_of_renyiDiv_le hα hγ hdiv
  have hconc :=
    (InformationTheory.measure_rpow_le_measure_rpow_mul_hellingerIntegral hα hμν hS).trans
      (mul_le_mul_of_nonneg_left hH zero_le)
  have hreal_pow : (μ.real S) ^ α ≤ (ν.real S * Real.exp γ) ^ (α - 1) := by
    have hlhs : ENNReal.ofReal ((μ.real S) ^ α) = μ S ^ α := by
      rw [← ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hα₀.le, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ S)]
    have hrhs : ν S ^ (α - 1) * ENNReal.ofReal (Real.exp ((α - 1) * γ)) =
        ENNReal.ofReal ((ν.real S * Real.exp γ) ^ (α - 1)) := by
      have hνS : ν S = ENNReal.ofReal (ν.real S) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top ν S)]
      rw [hνS, ENNReal.ofReal_rpow_of_nonneg measureReal_nonneg hα₁.le,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg measureReal_nonneg _),
        Real.mul_rpow measureReal_nonneg (Real.exp_pos γ).le, ← Real.exp_mul, mul_comm γ (α - 1)]
    rw [← hlhs, hrhs] at hconc
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg
      (mul_nonneg measureReal_nonneg (Real.exp_pos γ).le) _)).mp hconc
  have hμ_le : μ.real S ≤ (ν.real S * Real.exp γ) ^ ((α - 1) / α) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg measureReal_nonneg α) hreal_pow
      (inv_pos.mpr hα₀).le
    rwa [← Real.rpow_mul measureReal_nonneg, mul_inv_cancel₀ hα₀.ne', Real.rpow_one,
      ← Real.rpow_mul (mul_nonneg measureReal_nonneg (Real.exp_pos γ).le),
      ← div_eq_mul_inv] at h1
  set w₁ : ℝ := (α - 1) / α
  set w₂ : ℝ := 1 / α
  set t : ℝ := (α / (α - 1)) * Real.exp ε
  set a : ℝ := t * ν.real S
  set b : ℝ := t ^ (-(α - 1)) * Real.exp ((α - 1) * γ)
  have hw : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hα₀.ne']; ring
  have ht : 0 < t := by positivity
  have ha : 0 ≤ a := mul_nonneg ht.le measureReal_nonneg
  have hb : 0 < b := mul_pos (Real.rpow_pos_of_pos ht _) (Real.exp_pos _)
  have hamgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
    (by positivity : 0 ≤ w₂) ha hb.le hw
  have hgeom : a ^ w₁ * b ^ w₂ = (ν.real S * Real.exp γ) ^ ((α - 1) / α) := by
    dsimp only [a, b, w₁, w₂]
    rw [Real.mul_rpow ht.le measureReal_nonneg,
      Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (Real.exp_pos _).le,
      ← Real.rpow_mul ht.le, ← Real.exp_mul,
      Real.mul_rpow measureReal_nonneg (Real.exp_pos γ).le, ← Real.exp_mul,
      show (α - 1) * γ * (1 / α) = γ * ((α - 1) / α) by ring]
    have hcancel : t ^ ((α - 1) / α) * t ^ (-(α - 1) * (1 / α)) = 1 := by
      rw [← Real.rpow_add ht, show (α - 1) / α + -(α - 1) * (1 / α) = 0 by ring, Real.rpow_zero]
    calc
      t ^ ((α - 1) / α) * ν.real S ^ ((α - 1) / α) *
          (t ^ (-(α - 1) * (1 / α)) * Real.exp (γ * ((α - 1) / α)))
        = (t ^ ((α - 1) / α) * t ^ (-(α - 1) * (1 / α))) *
            (ν.real S ^ ((α - 1) / α) * Real.exp (γ * ((α - 1) / α))) := by ring
      _ = ν.real S ^ ((α - 1) / α) * Real.exp (γ * ((α - 1) / α)) := by rw [hcancel, one_mul]
  have hterm₁ : w₁ * a = Real.exp ε * ν.real S := by
    dsimp only [w₁, a, t]; field_simp [hα₀.ne', hα₁.ne']
  have hterm₂ : w₂ * b ≤ δ := by
    have hwb_pos : 0 < w₂ * b := mul_pos (div_pos one_pos hα₀) hb
    have h1sub_eq : (α / (α - 1))⁻¹ = 1 - 1 / α := by field_simp [hα₀.ne', hα₁.ne']
    have hlog_div : Real.log (α / (α - 1)) = -Real.log (1 - 1 / α) := by
      rw [← h1sub_eq, Real.log_inv, neg_neg]
    have hlog_wb : Real.log (w₂ * b) ≤ Real.log δ := by
      dsimp only [w₂, b, t]
      rw [Real.log_mul (div_pos one_pos hα₀).ne' hb.ne',
        Real.log_mul (Real.rpow_pos_of_pos ht _).ne' (Real.exp_pos _).ne',
        Real.log_rpow ht, Real.log_mul (div_pos hα₀ hα₁).ne' (Real.exp_pos ε).ne',
        Real.log_exp, Real.log_exp, one_div, Real.log_inv, hlog_div]
      have hε' := mul_le_mul_of_nonneg_left hε hα₁.le
      rw [mul_add, mul_add, mul_div_cancel₀ _ hα₁.ne', Real.log_inv] at hε'
      linarith
    rw [← Real.exp_log hwb_pos, ← Real.exp_log hδ]
    exact Real.exp_le_exp.mpr hlog_wb
  calc
    μ.real S ≤ a ^ w₁ * b ^ w₂ := hgeom ▸ hμ_le
    _ ≤ w₁ * a + w₂ * b := hamgm
    _ ≤ Real.exp ε * ν.real S + δ := by linarith

/-- **Improved symmetric RDP-to-$(\varepsilon, \delta)$ approximate indistinguishability**: if
probability measures $\mu, \nu$ satisfy $D_\alpha(\mu \Vert \nu) \le \gamma$ and
$D_\alpha(\nu \Vert \mu) \le \gamma$ for $\alpha > 1$, $\gamma \ge 0$, then for $\delta > 0$ and
$\varepsilon \ge \gamma + \frac{\log(\delta^{-1}) - \log\alpha}{\alpha - 1} +
\log\bigl(1 - \frac{1}{\alpha}\bigr)$, $\mu$ and $\nu$ are $(\varepsilon, \delta)$-approximately
indistinguishable. -/
theorem isApproxIndistinguishable_of_renyiDiv_le_improved {Θ : Type*} [MeasurableSpace Θ]
    {μ ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α γ ε δ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hμν : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal γ)
    (hνμ : InformationTheory.renyiDiv (ENNReal.ofReal α) ν μ ≤ ENNReal.ofReal γ)
    (hε : γ + (Real.log (δ⁻¹) - Real.log α) / (α - 1) + Real.log (1 - 1 / α) ≤ ε) :
    InformationTheory.IsApproxIndistinguishable ε δ μ ν := by
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  exact fun S hS ↦ ⟨measureReal_le_exp_mul_add_of_renyiDiv_le_improved hα hγ hδ hμν hε hS,
    measureReal_le_exp_mul_add_of_renyiDiv_le_improved hα hγ hδ hνμ hε hS⟩

/-- **Standard one-sided RDP-to-$(\varepsilon, \delta)$ conversion**: corollary of
`measureReal_le_exp_mul_add_of_renyiDiv_le_improved` under
$\gamma + \frac{\log(\delta^{-1})}{\alpha - 1} \le \varepsilon$. -/
theorem measureReal_le_exp_mul_add_of_renyiDiv_le {Θ : Type*} [MeasurableSpace Θ]
    {μ ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α γ ε δ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hdiv : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal γ)
    (hε : γ + Real.log (δ⁻¹) / (α - 1) ≤ ε) {S : Set Θ} (hS : MeasurableSet S) :
    μ.real S ≤ Real.exp ε * ν.real S + δ := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα₁ : 0 < α - 1 := sub_pos.mpr hα
  have hlog1 : Real.log (1 - 1 / α) ≤ 0 :=
    Real.log_nonpos (by rw [sub_nonneg, div_le_one hα₀]; exact hα.le)
      (by linarith [div_pos one_pos hα₀])
  have hsub : (Real.log (δ⁻¹) - Real.log α) / (α - 1) ≤ Real.log (δ⁻¹) / (α - 1) := by
    rw [sub_div]; linarith [div_pos (Real.log_pos hα) hα₁]
  exact measureReal_le_exp_mul_add_of_renyiDiv_le_improved hα hγ hδ hdiv (by linarith) hS

/-- **Symmetric standard RDP-to-$(\varepsilon, \delta)$ approximate indistinguishability**: under
$D_\alpha(\mu \Vert \nu), D_\alpha(\nu \Vert \mu) \le \gamma$ and
$\gamma + \frac{\log(\delta^{-1})}{\alpha - 1} \le \varepsilon$, $\mu$ and $\nu$ are
$(\varepsilon, \delta)$-approximately indistinguishable. -/
theorem isApproxIndistinguishable_of_renyiDiv_le {Θ : Type*} [MeasurableSpace Θ]
    {μ ν : Measure Θ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {α γ ε δ : ℝ} (hα : 1 < α) (hγ : 0 ≤ γ) (hδ : 0 < δ)
    (hμν : InformationTheory.renyiDiv (ENNReal.ofReal α) μ ν ≤ ENNReal.ofReal γ)
    (hνμ : InformationTheory.renyiDiv (ENNReal.ofReal α) ν μ ≤ ENNReal.ofReal γ)
    (hε : γ + Real.log (δ⁻¹) / (α - 1) ≤ ε) :
    InformationTheory.IsApproxIndistinguishable ε δ μ ν := by
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  exact fun S hS ↦ ⟨measureReal_le_exp_mul_add_of_renyiDiv_le hα hγ hδ hμν hε hS,
    measureReal_le_exp_mul_add_of_renyiDiv_le hα hγ hδ hνμ hε hS⟩

/-- **Improved $T$-round product privacy of the clipped Gaussian LDP mechanism** under the
Balle–Barthe–Gaboardi / Asoodeh et al. conversion. -/
theorem isApproxIndistinguishable_pi_gaussianLDPMechanism_improved {T : ℕ} {C σ α ε δ : ℝ}
    (hC : 0 < C) (hσ : σ ≠ 0) (hα : 1 < α) (hδ : 0 < δ)
    (hε : (T : ℝ) * (2 * α / σ ^ 2) + (Real.log (δ⁻¹) - Real.log α) / (α - 1) +
      Real.log (1 - 1 / α) ≤ ε)
    (g₁ g₂ : Fin T → EuclideanSpace ℝ (Fin d)) : InformationTheory.IsApproxIndistinguishable ε δ
      (Measure.pi fun t ↦ gaussianLDPMechanism C σ (clipGradient C (g₁ t)))
      (Measure.pi fun t ↦ gaussianLDPMechanism C σ (clipGradient C (g₂ t))) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hγ₀ : 0 ≤ 2 * α / σ ^ 2 := div_nonneg (by positivity) (sq_nonneg σ)
  refine isApproxIndistinguishable_of_renyiDiv_le_improved hα (mul_nonneg (Nat.cast_nonneg T) hγ₀)
    hδ (renyiDiv_pi_le_of_forall_le _ _ hα₀ hγ₀ fun t ↦
      renyiDiv_gaussianLDPMechanism_clipGradient_le hC hσ hα₀ (g₁ t) (g₂ t))
    (renyiDiv_pi_le_of_forall_le _ _ hα₀ hγ₀ fun t ↦
      renyiDiv_gaussianLDPMechanism_clipGradient_le hC hσ hα₀ (g₂ t) (g₁ t)) hε

/-- **$T$-round product privacy of the clipped Gaussian LDP mechanism** under standard RDP-to-DP
conversion. -/
theorem isApproxIndistinguishable_pi_gaussianLDPMechanism {T : ℕ} {C σ α ε δ : ℝ}
    (hC : 0 < C) (hσ : σ ≠ 0) (hα : 1 < α) (hδ : 0 < δ)
    (hε : (T : ℝ) * (2 * α / σ ^ 2) + Real.log (δ⁻¹) / (α - 1) ≤ ε)
    (g₁ g₂ : Fin T → EuclideanSpace ℝ (Fin d)) : InformationTheory.IsApproxIndistinguishable ε δ
      (Measure.pi fun t ↦ gaussianLDPMechanism C σ (clipGradient C (g₁ t)))
      (Measure.pi fun t ↦ gaussianLDPMechanism C σ (clipGradient C (g₂ t))) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hγ₀ : 0 ≤ 2 * α / σ ^ 2 := div_nonneg (by positivity) (sq_nonneg σ)
  refine isApproxIndistinguishable_of_renyiDiv_le hα (mul_nonneg (Nat.cast_nonneg T) hγ₀) hδ
    (renyiDiv_pi_le_of_forall_le _ _ hα₀ hγ₀ fun t ↦
      renyiDiv_gaussianLDPMechanism_clipGradient_le hC hσ hα₀ (g₁ t) (g₂ t))
    (renyiDiv_pi_le_of_forall_le _ _ hα₀ hγ₀ fun t ↦
      renyiDiv_gaussianLDPMechanism_clipGradient_le hC hσ hα₀ (g₂ t) (g₁ t)) hε

end MeasureTheoreticRDP

/-! ### Exact Non-Asymptotic and Asymptotic Asoodeh et al. Theorem 5 Bounds -/

section AsoodehExactAndAsymptotic

/-- Base Gaussian RDP cost $\gamma_0(\alpha) = \frac{\alpha}{2 \sigma^2}$ for unit query
sensitivity without subsampling. -/
def baseRdpCost (α σSq : ℝ) : ℝ := α / (2 * σSq)
/-- Unfolding lemma for `baseRdpCost`. -/
lemma baseRdpCost_def (α σSq : ℝ) : baseRdpCost α σSq = α / (2 * σSq) := by rfl
/-- Evaluation lemma for `baseRdpCost`. -/
@[simp, grind =] lemma baseRdpCost_apply (α σSq : ℝ) : baseRdpCost α σSq = α / (2 * σSq) := by rfl

/-- Optimal Rényi order $\alpha_k = \frac{2 \log(\delta_k^{-1})}{\varepsilon_k}$ for the
Asoodeh et al. RDP-to-$(\varepsilon_k, \delta_k)$-DP optimization. -/
def asoodehOptOrder (ε δ : ℝ) : ℝ := 2 * Real.log (δ⁻¹) / ε
/-- Unfolding lemma for `asoodehOptOrder`. -/
lemma asoodehOptOrder_def (ε δ : ℝ) : asoodehOptOrder ε δ = 2 * Real.log (δ⁻¹) / ε := by rfl

/-- Improved RDP-to-$(\varepsilon, \delta)$ conversion slack at $\alpha =
\mathrm{asoodehOptOrder}(\varepsilon, \delta)$:
$\varepsilon - \frac{\log(\delta^{-1}) - \log\alpha}{\alpha - 1} -
\log\bigl(1 - \frac{1}{\alpha}\bigr)$. -/
def asoodehSlack (ε δ : ℝ) : ℝ :=
  let α := asoodehOptOrder ε δ
  ε - (Real.log (δ⁻¹) - Real.log α) / (α - 1) - Real.log (1 - 1 / α)
/-- Unfolding lemma for `asoodehSlack`. -/
lemma asoodehSlack_def (ε δ : ℝ) : asoodehSlack ε δ =
      ε - (Real.log (δ⁻¹) - Real.log (asoodehOptOrder ε δ)) / (asoodehOptOrder ε δ - 1) -
        Real.log (1 - 1 / asoodehOptOrder ε δ) := by rfl

/-- Exact non-asymptotic unit-sensitivity noise variance lower bound from the improved conversion
at order $\alpha = \mathrm{asoodehOptOrder}(\varepsilon, \delta)$:
$\frac{T \alpha}{2 \cdot \mathrm{asoodehSlack}(\varepsilon, \delta)}$. -/
def asoodehExactNoiseBound (T : ℕ) (ε δ : ℝ) : ℝ :=
  (T : ℝ) * asoodehOptOrder ε δ / (2 * asoodehSlack ε δ)
/-- Unfolding lemma for `asoodehExactNoiseBound`. -/
lemma asoodehExactNoiseBound_def (T : ℕ) (ε δ : ℝ) :
    asoodehExactNoiseBound T ε δ = (T : ℝ) * asoodehOptOrder ε δ / (2 * asoodehSlack ε δ) := by rfl

/-- Base unit-sensitivity noise variance lower bound from Asoodeh et al.:
$\frac{2T}{\varepsilon_k^2}\log\frac{1}{\delta_k} + \frac{T}{\varepsilon_k} -
\frac{2T}{\varepsilon_k^2}\bigl(\log(2\log\delta_k^{-1}) + 1 - \log\varepsilon_k\bigr)$. -/
def asoodehBaseNoiseBound (T : ℕ) (ε δ : ℝ) : ℝ :=
  (2 * (T : ℝ) / ε ^ 2) * Real.log (1 / δ) + (T : ℝ) / ε -
    (2 * (T : ℝ) / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε)
/-- Unfolding lemma for `asoodehBaseNoiseBound`. -/
lemma asoodehBaseNoiseBound_def (T : ℕ) (ε δ : ℝ) : asoodehBaseNoiseBound T ε δ =
      (2 * (T : ℝ) / ε ^ 2) * Real.log (1 / δ) + (T : ℝ) / ε -
        (2 * (T : ℝ) / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε) := by rfl

/-- Proposed leading-order noise variance lower bound for user $k$ after $T$ rounds:
$\frac{4 q_k^2 T}{1 - q_k}\Bigl[\frac{2}{\varepsilon_k^2}\log\frac{1}{\delta_k} +
\frac{1}{\varepsilon_k} - \frac{2}{\varepsilon_k^2}\bigl(\log(2\log\delta_k^{-1}) + 1 -
\log\varepsilon_k\bigr)\Bigr]$. -/
def proposedNoiseBound (q : ℝ) (T : ℕ) (ε δ : ℝ) : ℝ :=
  (4 * q ^ 2 * (T : ℝ) / (1 - q)) *
    ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
      (2 / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε))
/-- Unfolding lemma for `proposedNoiseBound`. -/
lemma proposedNoiseBound_def (q : ℝ) (T : ℕ) (ε δ : ℝ) : proposedNoiseBound q T ε δ =
      (4 * q ^ 2 * (T : ℝ) / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
          (2 / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε)) := by rfl

/-- Exact non-asymptotic proposed noise variance lower bound obtained by scaling
`asoodehExactNoiseBound` by $\frac{4 q_k^2}{1 - q_k}$. -/
def proposedExactNoiseBound (q : ℝ) (T : ℕ) (ε δ : ℝ) : ℝ :=
  (4 * q ^ 2 / (1 - q)) * asoodehExactNoiseBound T ε δ
/-- Unfolding lemma for `proposedExactNoiseBound`. -/
lemma proposedExactNoiseBound_def (q : ℝ) (T : ℕ) (ε δ : ℝ) :
    proposedExactNoiseBound q T ε δ = (4 * q ^ 2 / (1 - q)) * asoodehExactNoiseBound T ε δ := by rfl

/-- Algebraic factoring connecting `proposedNoiseBound` and `asoodehBaseNoiseBound`. -/
lemma proposedNoiseBound_eq_mul_asoodehBaseNoiseBound (q : ℝ) (T : ℕ) (ε δ : ℝ) :
    proposedNoiseBound q T ε δ = (4 * q ^ 2 / (1 - q)) * asoodehBaseNoiseBound T ε δ := by
  rw [proposedNoiseBound_def, asoodehBaseNoiseBound_def]; ring

/-- **Effective variance rescaling equivalence for `asoodehExactNoiseBound`**: for $0 < q_k < 1$,
$\mathrm{asoodehExactNoiseBound}(T, \varepsilon_k, \delta_k) \le \frac{1 - q_k}{4 q_k^2}
\sigma_k^2$ holds if and only if
$\mathrm{proposedExactNoiseBound}(q_k, T, \varepsilon_k, \delta_k) \le \sigma_k^2$. -/
theorem asoodehExactNoiseBound_le_iff_proposedExactNoiseBound_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (T : ℕ) (ε δ σ : ℝ) : asoodehExactNoiseBound T ε δ ≤ ((1 - q) / (4 * q ^ 2)) * σ ^ 2 ↔
      proposedExactNoiseBound q T ε δ ≤ σ ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have h4q : 0 < 4 * q ^ 2 := by positivity
  rw [proposedExactNoiseBound_def, div_mul_eq_mul_div,
    le_div_iff₀ h4q, ← div_le_iff₀' h1q]; ring_nf

/-- **Non-asymptotic $T$-round product privacy from `asoodehExactNoiseBound`**: if $\delta > 0$,
$\alpha = \mathrm{asoodehOptOrder}(\varepsilon, \delta) > 1$, $\mathrm{asoodehSlack}(\varepsilon,
\delta) > 0$, $\mathrm{asoodehExactNoiseBound}(T, \varepsilon, \delta) \le \sigma_{\mathrm{eff}}^2$,
and each round satisfies symmetric RDP bounds $\le \mathrm{baseRdpCost}(\alpha,
\sigma_{\mathrm{eff}}^2)$, then the $T$-round product measures are $(\varepsilon, \delta)$-approx.
indistinguishable. -/
theorem isApproxIndistinguishable_pi_of_gaussian_rdp_asoodehExact {T : ℕ} {Θ : Type*}
    [MeasurableSpace Θ] {ε δ σEffSq : ℝ} (hδ : 0 < δ)
    (hα : 1 < asoodehOptOrder ε δ) (hslack : 0 < asoodehSlack ε δ)
    (hbound : asoodehExactNoiseBound T ε δ ≤ σEffSq)
    (μ ν : Fin T → Measure Θ)
    [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)]
    (hμν : ∀ t : Fin T,
      InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder ε δ)) (μ t) (ν t) ≤
        ENNReal.ofReal (baseRdpCost (asoodehOptOrder ε δ) σEffSq))
    (hνμ : ∀ t : Fin T,
      InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder ε δ)) (ν t) (μ t) ≤
        ENNReal.ofReal (baseRdpCost (asoodehOptOrder ε δ) σEffSq)) :
    InformationTheory.IsApproxIndistinguishable ε δ (Measure.pi μ) (Measure.pi ν) := by
  set α := asoodehOptOrder ε δ
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hσ_nn : 0 ≤ σEffSq := le_trans (by rw [asoodehExactNoiseBound_def]; positivity) hbound
  have hγ₀ : 0 ≤ baseRdpCost α σEffSq := by
    rw [baseRdpCost_apply]; exact div_nonneg hα₀.le (by positivity)
  have hT_le : (T : ℝ) * baseRdpCost α σEffSq ≤ asoodehSlack ε δ := by
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · simpa using hslack.le
    · have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hTpos
      have hσ_pos : 0 < σEffSq :=
        lt_of_lt_of_le (by rw [asoodehExactNoiseBound_def]; positivity) hbound
      rw [asoodehExactNoiseBound_def, div_le_iff₀ (by positivity)] at hbound
      rw [baseRdpCost_apply, mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  have hε_le : (T : ℝ) * baseRdpCost α σEffSq +
      (Real.log (δ⁻¹) - Real.log α) / (α - 1) + Real.log (1 - 1 / α) ≤ ε := by
    rw [asoodehSlack_def] at hT_le; linarith
  exact isApproxIndistinguishable_of_renyiDiv_le_improved hα
    (mul_nonneg (Nat.cast_nonneg T) hγ₀) hδ
    (renyiDiv_pi_le_of_forall_le μ ν hα₀ hγ₀ hμν)
    (renyiDiv_pi_le_of_forall_le ν μ hα₀ hγ₀ hνμ) hε_le

private lemma neg_log_one_sub_sub_le {x : ℝ} (hx₁ : x < 1) :
    0 ≤ -Real.log (1 - x) - x ∧ -Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx₁
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1x], ?_⟩
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at h
  have hcalc : (1 - x)⁻¹ - 1 - x = x ^ 2 / (1 - x) := by field_simp [h1x.ne']; ring
  linarith

private lemma log_div_le_two_div_sqrt {L : ℝ} (hL : 0 < L) :
    Real.log L / L ≤ 2 / Real.sqrt L := by
  have hs : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L - 1 := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hL.le] at h1
  have hlog : Real.log L ≤ 2 * Real.sqrt L := by linarith
  rw [div_le_div_iff₀ hL hs]
  calc
    Real.log L * Real.sqrt L ≤ (2 * Real.sqrt L) * Real.sqrt L := by gcongr
    _ = 2 * (Real.sqrt L * Real.sqrt L) := by ring
    _ = 2 * L := by rw [Real.mul_self_sqrt hL.le]

private lemma eventually_log_inv_gt (M : ℝ) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < δ ∧ M < Real.log (δ⁻¹) := by
  have h1 : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), δ < Real.exp (-M) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos (-M)))
  filter_upwards [self_mem_nhdsWithin, h1] with δ hδ₀ hδM
  refine ⟨hδ₀, ?_⟩
  have hlt : Real.exp M < δ⁻¹ := by
    have hinv : (Real.exp (-M))⁻¹ < δ⁻¹ := (inv_lt_inv₀ (Real.exp_pos (-M)) hδ₀).mpr hδM
    rwa [Real.exp_neg, inv_inv] at hinv
  have := Real.log_lt_log (Real.exp_pos M) hlt
  rwa [Real.log_exp] at this

private lemma asoodehSlack_bounds {ε δ : ℝ} (hε : 0 < ε)
    (hLe : Real.exp 1 < Real.log (δ⁻¹)) (hLε : ε < Real.log (δ⁻¹)) :
    let L := Real.log (δ⁻¹)
    let K := |Real.log 2 - Real.log ε| + |1 - ε / 2| + ε / 2 + 2
    let u := (Real.log (asoodehOptOrder ε δ) + 1 - ε / 2) / L
    let r := (2 / ε) * (asoodehSlack ε δ - (ε / 2) * (1 + u))
    1 < asoodehOptOrder ε δ ∧
      asoodehSlack ε δ = (ε / 2) * (1 + u + r) ∧
      |u| ≤ (1 + K) * (Real.log L / L) ∧
      |r| ≤ (ε * (1 + K)) * (Real.log L / L ^ 2) := by
  dsimp only
  set L : ℝ := Real.log (δ⁻¹)
  set K : ℝ := |Real.log 2 - Real.log ε| + |1 - ε / 2| + ε / 2 + 2
  set α : ℝ := asoodehOptOrder ε δ
  have hL_gt1 : 1 < L := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlogL_gt1 : 1 < Real.log L := by
    have := Real.log_lt_log (Real.exp_pos 1) hLe; rwa [Real.log_exp] at this
  have hlogL_pos : 0 < Real.log L := zero_lt_one.trans hlogL_gt1
  have hα_eq : α = 2 * L / ε := asoodehOptOrder_def ε δ
  have hα_gt2 : 2 < α := by rw [hα_eq, lt_div_iff₀ hε]; linarith
  have hα_gt1 : 1 < α := by linarith
  have hα_pos : 0 < α := by linarith
  have hα1_pos : 0 < α - 1 := sub_pos.mpr hα_gt1
  have hlogα : Real.log α = Real.log L + (Real.log 2 - Real.log ε) := by
    rw [hα_eq, div_eq_mul_inv, Real.log_mul (by positivity) (inv_ne_zero hε.ne'),
      Real.log_mul two_ne_zero hL_pos.ne', Real.log_inv]; ring
  set u : ℝ := (Real.log α + 1 - ε / 2) / L
  set r : ℝ := (2 / ε) * (asoodehSlack ε δ - (ε / 2) * (1 + u))
  have hslack_eq : asoodehSlack ε δ = (ε / 2) * (1 + u + r) := by
    dsimp only [r]; field_simp [hε.ne']; ring
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hK_mul : K ≤ K * Real.log L := by nlinarith
  have hu_le : |u| ≤ (1 + K) * (Real.log L / L) := by
    have hnum : |Real.log α + 1 - ε / 2| ≤ (1 + K) * Real.log L := by
      have h1 : Real.log α + 1 - ε / 2 = Real.log L + (Real.log 2 - Real.log ε) + (1 - ε / 2) := by
        rw [hlogα]; ring
      have ht1 := abs_add_le (Real.log L + (Real.log 2 - Real.log ε)) (1 - ε / 2)
      have ht2 := abs_add_le (Real.log L) (Real.log 2 - Real.log ε)
      rw [h1]; rw [abs_of_pos hlogL_pos] at ht2
      have hK1 : |Real.log 2 - Real.log ε| + |1 - ε / 2| ≤ K := by dsimp only [K]; linarith
      linarith
    calc
      |u| = |Real.log α + 1 - ε / 2| / L := by rw [abs_div, abs_of_pos hL_pos]
      _ ≤ ((1 + K) * Real.log L) / L := div_le_div_of_nonneg_right hnum hL_pos.le
      _ = (1 + K) * (Real.log L / L) := by ring
  have hdiff_slack : asoodehSlack ε δ - (ε / 2) * (1 + u) =
      (Real.log α - ε / 2) / (α * (α - 1)) + (-Real.log (1 - 1 / α) - 1 / α) := by
    rw [asoodehSlack_def]
    have hL_sub : L = ε * α / 2 := by rw [hα_eq]; field_simp [hε.ne']
    dsimp only [u]
    change ε - (L - Real.log α) / (α - 1) - Real.log (1 - 1 / α) -
        ε / 2 * (1 + (Real.log α + 1 - ε / 2) / L) =
      (Real.log α - ε / 2) / (α * (α - 1)) + (-Real.log (1 - 1 / α) - 1 / α)
    rw [hL_sub]; field_simp [hε.ne', hα_pos.ne', hα1_pos.ne']; ring
  have hr_le : |r| ≤ (ε * (1 + K)) * (Real.log L / L ^ 2) := by
    have hlog_err := neg_log_one_sub_sub_le (x := 1 / α) (by rw [div_lt_one hα_pos]; exact hα_gt1)
    have hlog_err_abs : |-Real.log (1 - 1 / α) - 1 / α| ≤ 1 / (α * (α - 1)) := by
      rw [abs_of_nonneg hlog_err.1]
      exact hlog_err.2.trans_eq (by field_simp [hα_pos.ne', hα1_pos.ne'])
    have hnum2 : |Real.log α - ε / 2| + 1 ≤ (1 + K) * Real.log L := by
      have h1 : Real.log α - ε / 2 =
          Real.log L + (Real.log 2 - Real.log ε) + -(ε / 2) := by rw [hlogα]; ring
      have ht1 := abs_add_le (Real.log L + (Real.log 2 - Real.log ε)) (-(ε / 2))
      have ht2 := abs_add_le (Real.log L) (Real.log 2 - Real.log ε)
      rw [h1]; rw [abs_of_pos hlogL_pos] at ht2
      rw [abs_neg, abs_of_pos (by positivity : 0 < ε / 2)] at ht1
      have hK2 : |Real.log 2 - Real.log ε| + ε / 2 + 1 ≤ K := by
        dsimp only [K]; linarith [abs_nonneg (1 - ε / 2)]
      linarith
    have hα_quad : 2 * L ^ 2 / ε ^ 2 ≤ α * (α - 1) := by
      have hhalf : α ^ 2 / 2 ≤ α * (α - 1) := by nlinarith
      have hsq : α ^ 2 / 2 = 2 * L ^ 2 / ε ^ 2 := by rw [hα_eq]; field_simp [hε.ne']
      linarith
    have hdiff_abs : |asoodehSlack ε δ - (ε / 2) * (1 + u)| ≤
        ((1 + K) * Real.log L) / (2 * L ^ 2 / ε ^ 2) := by
      rw [hdiff_slack]
      calc
        |(Real.log α - ε / 2) / (α * (α - 1)) + (-Real.log (1 - 1 / α) - 1 / α)|
          ≤ |(Real.log α - ε / 2) / (α * (α - 1))| + |-Real.log (1 - 1 / α) - 1 / α| :=
            abs_add_le _ _
        _ ≤ |Real.log α - ε / 2| / (α * (α - 1)) + 1 / (α * (α - 1)) := by
            rw [abs_div, abs_of_pos (mul_pos hα_pos hα1_pos)]; gcongr
        _ = (|Real.log α - ε / 2| + 1) / (α * (α - 1)) := by rw [add_div]
        _ ≤ ((1 + K) * Real.log L) / (α * (α - 1)) := by gcongr
        _ ≤ ((1 + K) * Real.log L) / (2 * L ^ 2 / ε ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hα_quad
    calc
      |r| = (2 / ε) * |asoodehSlack ε δ - (ε / 2) * (1 + u)| := by
        dsimp only [r]; rw [abs_mul, abs_of_pos (by positivity)]
      _ ≤ (2 / ε) * (((1 + K) * Real.log L) / (2 * L ^ 2 / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiff_abs (by positivity)
      _ = (ε * (1 + K)) * (Real.log L / L ^ 2) := by field_simp [hε.ne', hL_pos.ne']
  exact ⟨hα_gt1, hslack_eq, hu_le, hr_le⟩

private lemma asoodeh_asymptotic_core {ε : ℝ} (hε : 0 < ε) :
    ∃ (C M : ℝ), 0 ≤ C ∧
      ∀ {δ : ℝ}, 0 < δ → M < Real.log (δ⁻¹) →
        1 < asoodehOptOrder ε δ ∧ 0 < asoodehSlack ε δ ∧
        ∀ T : ℕ, |asoodehExactNoiseBound T ε δ - asoodehBaseNoiseBound T ε δ| ≤
          ((T : ℝ) * C) * ((Real.log (Real.log (δ⁻¹))) ^ 2 / Real.log (δ⁻¹)) := by
  set C₁ : ℝ := 1 + (|Real.log 2 - Real.log ε| + |1 - ε / 2| + ε / 2 + 2)
  set C₂ : ℝ := ε * C₁
  have hC₁_pos : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂_pos : 0 < C₂ := mul_pos hε hC₁_pos
  set C : ℝ := (4 / ε ^ 2) * (C₁ ^ 2 + C₁ * C₂ + C₂)
  set M : ℝ := max (max (Real.exp 1) ε) ((8 * (C₁ + C₂)) ^ 2)
  refine ⟨C, M, by positivity, fun {δ} _ hML ↦ ?_⟩
  set L : ℝ := Real.log (δ⁻¹)
  have hLe : Real.exp 1 < L := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hML
  have hLε : ε < L := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hML
  have hL8 : (8 * (C₁ + C₂)) ^ 2 < L := lt_of_le_of_lt (le_max_right _ _) hML
  have hL_gt1 : 1 < L := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hLe
  have hL_pos : 0 < L := zero_lt_one.trans hL_gt1
  have hlogL_gt1 : 1 < Real.log L := by
    have := Real.log_lt_log (Real.exp_pos 1) hLe; rwa [Real.log_exp] at this
  have hlogL_pos : 0 < Real.log L := zero_lt_one.trans hlogL_gt1
  obtain ⟨hα_gt1, hslack_eq, hu_le, hr_le⟩ := asoodehSlack_bounds hε hLe hLε
  set u : ℝ := (Real.log (asoodehOptOrder ε δ) + 1 - ε / 2) / L
  set r : ℝ := (2 / ε) * (asoodehSlack ε δ - (ε / 2) * (1 + u))
  have hlogL_div_le : Real.log L / L ≤ 1 / (4 * (C₁ + C₂)) := by
    have hsqrt : 8 * (C₁ + C₂) ≤ Real.sqrt L := by
      have h := Real.sqrt_le_sqrt hL8.le; rwa [Real.sqrt_sq (by positivity)] at h
    calc
      Real.log L / L ≤ 2 / Real.sqrt L := log_div_le_two_div_sqrt hL_pos
      _ ≤ 2 / (8 * (C₁ + C₂)) := div_le_div_of_nonneg_left zero_le_two (by positivity) hsqrt
      _ = 1 / (4 * (C₁ + C₂)) := by field_simp [(add_pos hC₁_pos hC₂_pos).ne']; ring
  have hu_small : |u| ≤ 1 / 4 := by
    calc
      |u| ≤ C₁ * (Real.log L / L) := hu_le
      _ ≤ (C₁ + C₂) * (1 / (4 * (C₁ + C₂))) :=
        mul_le_mul (by linarith) hlogL_div_le (by positivity) (by positivity)
      _ = 1 / 4 := by field_simp [(add_pos hC₁_pos hC₂_pos).ne']
  have hr_small : |r| ≤ 1 / 4 := by
    have hL2 : Real.log L / L ^ 2 ≤ Real.log L / L := by
      rw [sq]; exact div_le_div_of_nonneg_left hlogL_pos.le hL_pos (by nlinarith)
    calc
      |r| ≤ C₂ * (Real.log L / L ^ 2) := hr_le
      _ ≤ C₂ * (Real.log L / L) := mul_le_mul_of_nonneg_left hL2 hC₂_pos.le
      _ ≤ (C₁ + C₂) * (1 / (4 * (C₁ + C₂))) :=
        mul_le_mul (by linarith) hlogL_div_le (by positivity) (by positivity)
      _ = 1 / 4 := by field_simp [(add_pos hC₁_pos hC₂_pos).ne']
  have hdenom_ge : (1 : ℝ) / 2 ≤ 1 + u + r := by
    linarith [(abs_le.mp hu_small).1, (abs_le.mp hr_small).1]
  have hdenom_pos : 0 < 1 + u + r := by linarith
  refine ⟨hα_gt1, by rw [hslack_eq]; positivity, fun T ↦ ?_⟩
  have hexact : asoodehExactNoiseBound T ε δ = (2 * (T : ℝ) * L / ε ^ 2) * (1 / (1 + u + r)) := by
    rw [asoodehExactNoiseBound_def, asoodehOptOrder_def, hslack_eq]
    change (T : ℝ) * (2 * L / ε) / (2 * (ε / 2 * (1 + u + r))) = _
    field_simp [hε.ne', hdenom_pos.ne']
  have hbase : asoodehBaseNoiseBound T ε δ = (2 * (T : ℝ) * L / ε ^ 2) * (1 - u) := by
    rw [asoodehBaseNoiseBound_def, show (1 : ℝ) / δ = δ⁻¹ by rw [one_div]]
    have hlog2L : Real.log (2 * L) - Real.log ε = Real.log (asoodehOptOrder ε δ) := by
      rw [asoodehOptOrder_def, Real.log_div (by positivity) hε.ne']
    dsimp only [u]; rw [← hlog2L]
    change (2 * (T : ℝ) / ε ^ 2) * L + (T : ℝ) / ε -
        (2 * (T : ℝ) / ε ^ 2) * (Real.log (2 * L) + 1 - Real.log ε) = _
    field_simp [hε.ne', hL_pos.ne']; ring
  have hdiff : asoodehExactNoiseBound T ε δ - asoodehBaseNoiseBound T ε δ =
      (2 * (T : ℝ) * L / ε ^ 2) * ((u ^ 2 + u * r - r) / (1 + u + r)) := by
    rw [hexact, hbase]; field_simp [hdenom_pos.ne']; ring
  have hnum_bound : |u ^ 2 + u * r - r| ≤
      (C₁ ^ 2 + C₁ * C₂ + C₂) * ((Real.log L) ^ 2 / L ^ 2) := by
    have htri : |u ^ 2 + u * r - r| ≤ |u| ^ 2 + |u| * |r| + |r| := by
      have ht1 := abs_add_le (u ^ 2 + u * r) (-r)
      have ht2 := abs_add_le (u ^ 2) (u * r)
      rw [abs_neg] at ht1; rw [abs_pow, abs_mul] at ht2
      rw [show u ^ 2 + u * r - r = u ^ 2 + u * r + -r by ring]; linarith
    have hu2 : |u| ^ 2 ≤ C₁ ^ 2 * ((Real.log L) ^ 2 / L ^ 2) := by
      have h := pow_le_pow_left₀ (abs_nonneg u) hu_le 2; rwa [mul_pow, div_pow] at h
    have hL2_le_L3 : L ^ 2 ≤ L ^ 3 := by
      have h := mul_le_mul_of_nonneg_left hL_gt1.le (sq_nonneg L)
      linarith [show L ^ 2 * L = L ^ 3 by ring]
    have hur : |u| * |r| ≤ C₁ * C₂ * ((Real.log L) ^ 2 / L ^ 2) := by
      have hm := mul_le_mul hu_le hr_le (abs_nonneg r) (by positivity)
      have heq : (C₁ * (Real.log L / L)) * (C₂ * (Real.log L / L ^ 2)) =
          C₁ * C₂ * ((Real.log L) ^ 2 / L ^ 3) := by ring
      have h2' : (Real.log L) ^ 2 / L ^ 3 ≤ (Real.log L) ^ 2 / L ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hL_pos 2) hL2_le_L3
      exact (hm.trans_eq heq).trans (mul_le_mul_of_nonneg_left h2' (by positivity))
    have hr' : |r| ≤ C₂ * ((Real.log L) ^ 2 / L ^ 2) := by
      have hlog_sq : Real.log L ≤ (Real.log L) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hlogL_gt1.le hlogL_pos.le
        linarith [sq (Real.log L)]
      exact hr_le.trans (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hlog_sq (sq_nonneg L)) hC₂_pos.le)
    have hsum : C₁ ^ 2 * ((Real.log L) ^ 2 / L ^ 2) + C₁ * C₂ * ((Real.log L) ^ 2 / L ^ 2) +
        C₂ * ((Real.log L) ^ 2 / L ^ 2) =
        (C₁ ^ 2 + C₁ * C₂ + C₂) * ((Real.log L) ^ 2 / L ^ 2) := by ring
    exact htri.trans ((add_le_add (add_le_add hu2 hur) hr').trans_eq hsum)
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (T : ℝ) * L / ε ^ 2), abs_div,
    abs_of_pos hdenom_pos]
  have hstep1 : |u ^ 2 + u * r - r| / (1 + u + r) ≤
      ((C₁ ^ 2 + C₁ * C₂ + C₂) * ((Real.log L) ^ 2 / L ^ 2)) / (1 / 2) :=
    div_le_div₀ (by positivity) hnum_bound (by norm_num) hdenom_ge
  have hstep2 : (2 * (T : ℝ) * L / ε ^ 2) *
      (((C₁ ^ 2 + C₁ * C₂ + C₂) * ((Real.log L) ^ 2 / L ^ 2)) / (1 / 2)) =
      ((T : ℝ) * C) * ((Real.log L) ^ 2 / L) := by
    dsimp only [C]; field_simp [hε.ne', hL_pos.ne']; ring
  exact (mul_le_mul_of_nonneg_left hstep1 (by positivity)).trans_eq hstep2

/-- **Asymptotic accuracy of Asoodeh et al. Theorem 5**: for any $T \in \mathbb{N}$ and
$\varepsilon > 0$, `asoodehExactNoiseBound T ε δ - asoodehBaseNoiseBound T ε δ` is
$O\bigl((\log\log(\delta^{-1}))^2 / \log(\delta^{-1})\bigr)$ as $\delta \to 0^+$. -/
theorem asoodehExactNoiseBound_sub_asoodehBaseNoiseBound_isBigO (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (fun δ : ℝ ↦ asoodehExactNoiseBound T ε δ - asoodehBaseNoiseBound T ε δ)
      =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ (Real.log (Real.log (δ⁻¹))) ^ 2 / Real.log (δ⁻¹)) := by
  obtain ⟨C, M, _, hcore⟩ := asoodeh_asymptotic_core hε
  rw [Asymptotics.isBigO_iff]
  refine ⟨(T : ℝ) * C, ?_⟩
  filter_upwards [eventually_log_inv_gt (max M 1)] with δ ⟨hδ, hM⟩
  have hL : 0 < Real.log (δ⁻¹) := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_right M 1) hM)
  have hbound := (hcore hδ (lt_of_le_of_lt (le_max_left M 1) hM)).2.2 T
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hL.le)]
  exact hbound

/-- **Asymptotic accuracy of the proposed noise variance bound**: for any $q \in \mathbb{R}$,
$T \in \mathbb{N}$, and $\varepsilon > 0$,
`proposedExactNoiseBound q T ε δ - proposedNoiseBound q T ε δ` is
$O\bigl((\log\log(\delta^{-1}))^2 / \log(\delta^{-1})\bigr)$ as $\delta \to 0^+$. -/
theorem proposedExactNoiseBound_sub_proposedNoiseBound_isBigO (q : ℝ) (T : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    (fun δ : ℝ ↦ proposedExactNoiseBound q T ε δ - proposedNoiseBound q T ε δ)
      =O[nhdsWithin 0 (Set.Ioi 0)]
      (fun δ : ℝ ↦ (Real.log (Real.log (δ⁻¹))) ^ 2 / Real.log (δ⁻¹)) := by
  have hfun : (fun δ : ℝ ↦ proposedExactNoiseBound q T ε δ - proposedNoiseBound q T ε δ) =
      fun δ ↦ (4 * q ^ 2 / (1 - q)) *
        (asoodehExactNoiseBound T ε δ - asoodehBaseNoiseBound T ε δ) := by
    ext δ; rw [proposedExactNoiseBound_def, proposedNoiseBound_eq_mul_asoodehBaseNoiseBound]; ring
  rw [hfun]
  exact (asoodehExactNoiseBound_sub_asoodehBaseNoiseBound_isBigO T hε).const_mul_left _

/-- **Combined asymptotic privacy guarantee for `proposedNoiseBound`**: for $0 < q < 1$,
$\varepsilon > 0$, and $T \in \mathbb{N}$, there exists $R(\delta) =
O\bigl((\log\log(\delta^{-1}))^2 / \log(\delta^{-1})\bigr)$ as $\delta \to 0^+$ such that
eventually as $\delta \to 0^+$, whenever $\sigma > 0$ satisfies
$\mathrm{proposedNoiseBound}(q, T, \varepsilon, \delta) + R(\delta) \le \sigma^2$, any $T$-round
product mechanism with symmetric per-round Rényi divergence at order
$\mathrm{asoodehOptOrder}(\varepsilon, \delta)$ bounded by `baseRdpCost` at effective variance
$\frac{1 - q}{4 q^2} \sigma^2$ is $(\varepsilon, \delta)$-approximately indistinguishable. -/
theorem exists_bigO_remainder_isApproxIndistinguishable_pi_of_proposedNoiseBound
    {Θ : Type*} [MeasurableSpace Θ] {q ε : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hε : 0 < ε) (T : ℕ) :
    ∃ R : ℝ → ℝ,
      R =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ : ℝ ↦ (Real.log (Real.log (δ⁻¹))) ^ 2 / Real.log (δ⁻¹)) ∧
      ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∀ {σ : ℝ}, 0 < σ → proposedNoiseBound q T ε δ + R δ ≤ σ ^ 2 →
        ∀ (μ ν : Fin T → Measure Θ)
          [∀ t, IsProbabilityMeasure (μ t)] [∀ t, IsProbabilityMeasure (ν t)],
          (∀ t : Fin T,
            InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder ε δ)) (μ t) (ν t) ≤
              ENNReal.ofReal (baseRdpCost (asoodehOptOrder ε δ)
                (((1 - q) / (4 * q ^ 2)) * σ ^ 2))) →
          (∀ t : Fin T,
            InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder ε δ)) (ν t) (μ t) ≤
              ENNReal.ofReal (baseRdpCost (asoodehOptOrder ε δ)
                (((1 - q) / (4 * q ^ 2)) * σ ^ 2))) →
          InformationTheory.IsApproxIndistinguishable ε δ (Measure.pi μ) (Measure.pi ν) := by
  refine ⟨fun δ ↦ proposedExactNoiseBound q T ε δ - proposedNoiseBound q T ε δ,
    proposedExactNoiseBound_sub_proposedNoiseBound_isBigO q T hε, ?_⟩
  obtain ⟨_, M, _, hcore⟩ := asoodeh_asymptotic_core hε
  filter_upwards [eventually_log_inv_gt M] with δ ⟨hδ, hM⟩
  obtain ⟨hα, hslack, _⟩ := hcore hδ hM
  intro σ _ hσ μ ν _ _ hμν hνμ
  have hbound : asoodehExactNoiseBound T ε δ ≤ ((1 - q) / (4 * q ^ 2)) * σ ^ 2 :=
    (asoodehExactNoiseBound_le_iff_proposedExactNoiseBound_le hq₀ hq₁ T ε δ σ).mpr (by linarith)
  exact isApproxIndistinguishable_pi_of_gaussian_rdp_asoodehExact hδ hα hslack hbound μ ν hμν hνμ

end AsoodehExactAndAsymptotic

/-! ### Sections 3.1 & 3.2: Parameter Regime and Composition Method Comparisons -/

section NoiseBoundsAndComparisons

/-- Parameter validity regime for the subsampled RDP noise variance bound:
$\varepsilon_k > 2 \log(\delta_k^{-1}) \max\bigl(\delta_k, \frac{1}{\sigma_k^2 \log(1 / (q_k
\sigma_k))}\bigr)$, $q_k < \frac{1}{16 \sigma_k}$, and $\sigma_k \ge 1$. -/
def ValidPrivacyRegime (ε δ q σ : ℝ) : Prop :=
  2 * Real.log (δ⁻¹) * max δ (1 / (σ ^ 2 * Real.log (1 / (q * σ)))) < ε ∧
    q < 1 / (16 * σ) ∧ 1 ≤ σ
/-- Unfolding lemma for `ValidPrivacyRegime`. -/
lemma validPrivacyRegime_def (ε δ q σ : ℝ) : ValidPrivacyRegime ε δ q σ =
      (2 * Real.log (δ⁻¹) * max δ (1 / (σ ^ 2 * Real.log (1 / (q * σ)))) < ε ∧
        q < 1 / (16 * σ) ∧ 1 ≤ σ) := by rfl
/-- Characterization lemma for `ValidPrivacyRegime`. -/
lemma validPrivacyRegime_iff (ε δ q σ : ℝ) : ValidPrivacyRegime ε δ q σ ↔
      2 * Real.log (δ⁻¹) * max δ (1 / (σ ^ 2 * Real.log (1 / (q * σ)))) < ε ∧
        q < 1 / (16 * σ) ∧ 1 ≤ σ := Iff.rfl

/-- Equivalence between $q_k < \frac{1}{16 \sigma_k}$ and $\sigma_k^2 < \frac{1}{(16 q_k)^2}$. -/
theorem subsampling_lt_inv_sixteen_mul_iff_sq_lt {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) :
    q < 1 / (16 * σ) ↔ σ ^ 2 < 1 / (16 * q) ^ 2 := by
  have h16σ : 0 < 16 * σ := by positivity
  have h16q : 0 < 16 * q := by positivity
  have hcomm : q * (16 * σ) = σ * (16 * q) := by ring
  rw [lt_div_iff₀ h16σ, hcomm, ← lt_div_iff₀ h16q]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := pow_lt_pow_left₀ h hσ.le two_ne_zero; rwa [div_pow, one_pow] at hsq
  · have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg σ) h
    rwa [Real.sqrt_sq hσ.le, one_div, Real.sqrt_inv, Real.sqrt_sq h16q.le, ← one_div] at hsqrt

/-- Numerical benchmark: for $q_k = 10^{-3}$, the variance ceiling is
$\frac{1}{(16 q_k)^2} = 3906.25$. -/
theorem inv_sixteen_mul_one_e_neg_three_sq :
    (1 : ℝ) / (16 * (1e-3 : ℝ)) ^ 2 = 3906.25 := by norm_num

/-- **Effective variance rescaling equivalence for `proposedNoiseBound`**: for $0 < q_k < 1$,
$\mathrm{asoodehBaseNoiseBound}(T, \varepsilon_k, \delta_k) \le \frac{1 - q_k}{4 q_k^2}
\sigma_k^2$ holds if and only if $\mathrm{proposedNoiseBound}(q_k, T, \varepsilon_k, \delta_k) \le
\sigma_k^2$. -/
theorem asoodehBaseNoiseBound_le_iff_proposedNoiseBound_le {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (T : ℕ) (ε δ σ : ℝ) : asoodehBaseNoiseBound T ε δ ≤ ((1 - q) / (4 * q ^ 2)) * σ ^ 2 ↔
      proposedNoiseBound q T ε δ ≤ σ ^ 2 := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have h4q : 0 < 4 * q ^ 2 := by positivity
  rw [proposedNoiseBound_eq_mul_asoodehBaseNoiseBound, div_mul_eq_mul_div,
    le_div_iff₀ h4q, ← div_le_iff₀' h1q]; ring_nf

/-- Moments accountant (MA) leading-order noise variance lower bound: $\frac{4 q_k^2 T}{1 -
q_k}\bigl(\frac{2}{\varepsilon_k^2}\log\frac{1}{\delta_k} + \frac{1}{\varepsilon_k}\bigr)$. -/
def maNoiseBound (q : ℝ) (T : ℕ) (ε δ : ℝ) : ℝ :=
  (4 * q ^ 2 * (T : ℝ) / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε)
/-- Unfolding lemma for `maNoiseBound`. -/
lemma maNoiseBound_def (q : ℝ) (T : ℕ) (ε δ : ℝ) : maNoiseBound q T ε δ =
      (4 * q ^ 2 * (T : ℝ) / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε) := by rfl

/-- First advanced composition (AC1) composed privacy parameter $\varepsilon_k = \sqrt{2
T \ln(\tilde{\delta}^{-1})}\,\varepsilon_0 + T \varepsilon_0 (e^{\varepsilon_0} - 1)$. -/
def ac1ComposedEpsilon (T : ℕ) (δTilde ε₀ : ℝ) : ℝ :=
  Real.sqrt (2 * (T : ℝ) * Real.log (δTilde⁻¹)) * ε₀ + (T : ℝ) * ε₀ * (Real.exp ε₀ - 1)
/-- Unfolding lemma for `ac1ComposedEpsilon`. -/
lemma ac1ComposedEpsilon_def (T : ℕ) (δTilde ε₀ : ℝ) : ac1ComposedEpsilon T δTilde ε₀ =
      Real.sqrt (2 * (T : ℝ) * Real.log (δTilde⁻¹)) * ε₀ +
        (T : ℝ) * ε₀ * (Real.exp ε₀ - 1) := by rfl

/-- First advanced composition (AC1) composed failure parameter
$\delta_k = T \delta_0 + \tilde{\delta}$. -/
def ac1ComposedDelta (T : ℕ) (δTilde δ₀ : ℝ) : ℝ := (T : ℝ) * δ₀ + δTilde
/-- Unfolding lemma for `ac1ComposedDelta`. -/
lemma ac1ComposedDelta_def (T : ℕ) (δTilde δ₀ : ℝ) :
    ac1ComposedDelta T δTilde δ₀ = (T : ℝ) * δ₀ + δTilde := by rfl

/-- First advanced composition (AC1) noise variance lower bound:
$\frac{4 q_k^2}{1 - q_k} \frac{2}{\varepsilon_0} \log\bigl(\frac{4}{5 \delta_0}\bigr)$. -/
def ac1NoiseBound (q ε₀ δ₀ : ℝ) : ℝ :=
  (4 * q ^ 2 / (1 - q)) * (2 / ε₀) * Real.log (4 / (5 * δ₀))
/-- Unfolding lemma for `ac1NoiseBound`. -/
lemma ac1NoiseBound_def (q ε₀ δ₀ : ℝ) :
    ac1NoiseBound q ε₀ δ₀ = (4 * q ^ 2 / (1 - q)) * (2 / ε₀) * Real.log (4 / (5 * δ₀)) := by rfl

/-- Second advanced composition (AC2, Kairouz–Oh–Viswanath) noise variance lower bound:
$\frac{4 q_k^2}{1 - q_k} \frac{8 T \log(e + \varepsilon_k / \delta_k)}{\varepsilon_k^2}$. -/
def ac2NoiseBound (q : ℝ) (T : ℕ) (ε δ : ℝ) : ℝ :=
  (4 * q ^ 2 / (1 - q)) * (8 * (T : ℝ) * Real.log (Real.exp 1 + ε / δ) / ε ^ 2)
/-- Unfolding lemma for `ac2NoiseBound`. -/
lemma ac2NoiseBound_def (q : ℝ) (T : ℕ) (ε δ : ℝ) : ac2NoiseBound q T ε δ =
      (4 * q ^ 2 / (1 - q)) * (8 * (T : ℝ) * Real.log (Real.exp 1 + ε / δ) / ε ^ 2) := by rfl

/-- Exact difference $\mathrm{maNoiseBound} - \mathrm{proposedNoiseBound} =
\frac{8 q_k^2 T}{(1 - q_k)\varepsilon_k^2} \bigl(\log(2\log\delta_k^{-1}) + 1 -
\log\varepsilon_k\bigr)$. -/
theorem maNoiseBound_sub_proposedNoiseBound (q : ℝ) (T : ℕ) (ε δ : ℝ) :
    maNoiseBound q T ε δ - proposedNoiseBound q T ε δ = (8 * q ^ 2 * (T : ℝ) / ((1 - q) * ε ^ 2)) *
        (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε) := by
  rw [maNoiseBound_def, proposedNoiseBound_def, ← div_div]; ring

/-- **Strict improvement of `proposedNoiseBound` over `maNoiseBound`** for $0 < q_k < 1$, $T > 0$,
$0 < \delta_k < 1$, and $0 < \varepsilon_k < 2 e \log(\delta_k^{-1})$. -/
theorem proposedNoiseBound_lt_maNoiseBound {q : ℝ} {T : ℕ} {ε δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (hε₀ : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε : ε < 2 * Real.exp 1 * Real.log (δ⁻¹)) :
    proposedNoiseBound q T ε δ < maNoiseBound q T ε δ := by
  rw [← sub_pos, maNoiseBound_sub_proposedNoiseBound]
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hlogδ : 0 < Real.log (δ⁻¹) := Real.log_pos (one_lt_inv₀ hδ₀ |>.mpr hδ₁)
  have hlog_lt : Real.log ε < Real.log (2 * Real.log (δ⁻¹)) + 1 := by
    have hlt := Real.log_lt_log hε₀ hε
    rwa [show 2 * Real.exp 1 * Real.log (δ⁻¹) = (2 * Real.log (δ⁻¹)) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp] at hlt
  exact mul_pos (by positivity) (sub_pos.mpr hlog_lt)

/-- Exact characterization of `maNoiseBound < ac2NoiseBound` for $0 < q_k < 1$, $T > 0$, and
$\varepsilon_k \ne 0$. -/
theorem maNoiseBound_lt_ac2NoiseBound_iff {q : ℝ} {T : ℕ} {ε δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (hε : ε ≠ 0) :
    maNoiseBound q T ε δ < ac2NoiseBound q T ε δ ↔
      2 * Real.log (1 / δ) + ε < 8 * Real.log (Real.exp 1 + ε / δ) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hε2 : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  have hc : 0 < 4 * q ^ 2 * (T : ℝ) / ((1 - q) * ε ^ 2) := by positivity
  have hma : maNoiseBound q T ε δ =
      (4 * q ^ 2 * (T : ℝ) / ((1 - q) * ε ^ 2)) * (2 * Real.log (1 / δ) + ε) := by
    rw [maNoiseBound_def]; field_simp [h1q.ne', hε]
  have hac2 : ac2NoiseBound q T ε δ =
      (4 * q ^ 2 * (T : ℝ) / ((1 - q) * ε ^ 2)) * (8 * Real.log (Real.exp 1 + ε / δ)) := by
    rw [ac2NoiseBound_def]; field_simp [h1q.ne', hε]
  rw [hma, hac2, mul_lt_mul_iff_right₀ hc]

/-- **Strict improvement of `maNoiseBound` over `ac2NoiseBound`** for $0 < q_k < 1$, $T > 0$,
$\varepsilon_k > 0$, $\delta_k > 0$, and $\varepsilon_k \le 6 \log(1 / \delta_k) + 8
\log\varepsilon_k$. -/
theorem maNoiseBound_lt_ac2NoiseBound {q : ℝ} {T : ℕ} {ε δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (hε₀ : 0 < ε) (hδ₀ : 0 < δ)
    (hε : ε ≤ 6 * Real.log (1 / δ) + 8 * Real.log ε) :
    maNoiseBound q T ε δ < ac2NoiseBound q T ε δ := by
  rw [maNoiseBound_lt_ac2NoiseBound_iff hq₀ hq₁ hT hε₀.ne']
  have hlog_div : Real.log (ε / δ) = Real.log ε + Real.log (1 / δ) := by
    rw [div_eq_mul_one_div, Real.log_mul hε₀.ne' (one_div_pos.mpr hδ₀).ne']
  have hlog_lt : Real.log (ε / δ) < Real.log (Real.exp 1 + ε / δ) :=
    Real.log_lt_log (div_pos hε₀ hδ₀) (lt_add_of_pos_left (ε / δ) (Real.exp_pos 1))
  linarith

/-- **Strict improvement of `proposedNoiseBound` over `ac2NoiseBound`**. -/
theorem proposedNoiseBound_lt_ac2NoiseBound {q : ℝ} {T : ℕ} {ε δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (hε₀ : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε_ma : ε < 2 * Real.exp 1 * Real.log (δ⁻¹))
    (hε_ac2 : ε ≤ 6 * Real.log (1 / δ) + 8 * Real.log ε) :
    proposedNoiseBound q T ε δ < ac2NoiseBound q T ε δ :=
  (proposedNoiseBound_lt_maNoiseBound hq₀ hq₁ hT hε₀ hδ₀ hδ₁ hε_ma).trans
    (maNoiseBound_lt_ac2NoiseBound hq₀ hq₁ hT hε₀ hδ₀ hε_ac2)

/-- Strict monotonicity of `proposedNoiseBound` in $T$ when the per-round privacy cost coefficient
is positive. -/
theorem proposedNoiseBound_strictMono_T {q ε δ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hcost : 0 < (2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
      (2 / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε)) :
    StrictMono (fun T : ℕ ↦ proposedNoiseBound q T ε δ) := by
  intro T₁ T₂ hT; dsimp only
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hT_sub : 0 < (T₂ : ℝ) - (T₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hT)
  rw [← sub_pos, proposedNoiseBound_def, proposedNoiseBound_def,
    show (4 * q ^ 2 * (T₂ : ℝ) / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
          (2 / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε)) -
      (4 * q ^ 2 * (T₁ : ℝ) / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
          (2 / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε)) =
      ((T₂ : ℝ) - (T₁ : ℝ)) * (4 * q ^ 2 / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
          (2 / ε ^ 2) * (Real.log (2 * Real.log (δ⁻¹)) + 1 - Real.log ε)) by ring]
  positivity

/-- Strict monotonicity of `maNoiseBound` in $T$ for $0 < q_k < 1$, $\varepsilon_k > 0$, and
$0 < \delta_k \le 1$. -/
theorem maNoiseBound_strictMono_T {q ε δ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hε : 0 < ε) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1) : StrictMono (fun T : ℕ ↦ maNoiseBound q T ε δ) := by
  intro T₁ T₂ hT; dsimp only
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ₀).mpr hδ₁)
  have hT_sub : 0 < (T₂ : ℝ) - (T₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hT)
  rw [← sub_pos, maNoiseBound_def, maNoiseBound_def,
    show (4 * q ^ 2 * (T₂ : ℝ) / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε) -
      (4 * q ^ 2 * (T₁ : ℝ) / (1 - q)) * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε) =
      ((T₂ : ℝ) - (T₁ : ℝ)) * (4 * q ^ 2 / (1 - q)) *
        ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε) by ring]
  positivity

/-- Strict monotonicity of `ac2NoiseBound` in $T$ for $0 < q_k < 1$, $\varepsilon_k > 0$, and
$\delta_k > 0$. -/
theorem ac2NoiseBound_strictMono_T {q ε δ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hε : 0 < ε) (hδ : 0 < δ) : StrictMono (fun T : ℕ ↦ ac2NoiseBound q T ε δ) := by
  intro T₁ T₂ hT; dsimp only
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hlog : 0 < Real.log (Real.exp 1 + ε / δ) :=
    Real.log_pos ((Real.one_lt_exp_iff.mpr zero_lt_one).trans
      (lt_add_of_pos_right _ (div_pos hε hδ)))
  have hT_sub : 0 < (T₂ : ℝ) - (T₁ : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hT)
  rw [← sub_pos, ac2NoiseBound_def, ac2NoiseBound_def,
    show (4 * q ^ 2 / (1 - q)) * (8 * (T₂ : ℝ) * Real.log (Real.exp 1 + ε / δ) / ε ^ 2) -
      (4 * q ^ 2 / (1 - q)) * (8 * (T₁ : ℝ) * Real.log (Real.exp 1 + ε / δ) / ε ^ 2) =
      ((T₂ : ℝ) - (T₁ : ℝ)) * (4 * q ^ 2 / (1 - q)) *
        (8 * Real.log (Real.exp 1 + ε / δ) / ε ^ 2) by ring]
  positivity

/-- **Inhabitation of `ValidPrivacyRegime` at the benchmark parameters**
($\delta_k = 10^{-4}$, $q_k = 10^{-3}$, $\sigma_k = 1$). -/
theorem exists_validPrivacyRegime_benchmark :
    ∃ ε : ℝ, 0 < ε ∧ ValidPrivacyRegime ε (1e-4 : ℝ) (1e-3 : ℝ) 1 := by
  let b : ℝ :=
    2 * Real.log ((1e-4 : ℝ)⁻¹) * max (1e-4 : ℝ) (1 / ((1 : ℝ) ^ 2 * Real.log (1 / (1e-3 * 1))))
  have hlog : 0 < Real.log ((1e-4 : ℝ)⁻¹) := Real.log_pos (by norm_num)
  have hmax : 0 < max (1e-4 : ℝ) (1 / ((1 : ℝ) ^ 2 * Real.log (1 / (1e-3 * 1)))) :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1e-4) (le_max_left _ _)
  have hb : 0 < b := mul_pos (mul_pos zero_lt_two hlog) hmax
  refine ⟨b + 1, by linarith, ?_⟩
  rw [validPrivacyRegime_iff]
  refine ⟨by dsimp [b]; linarith, by norm_num, le_rfl⟩

/-- **Eventual incompatibility of `proposedNoiseBound` with the subsampling ceiling**: for fixed
$0 < q < 1$, $T > 0$, and $\varepsilon > 0$, as $\delta \to 0^+$ the lower bound
`proposedNoiseBound q T ε δ` eventually exceeds $\frac{1}{(16 q)^2}$. -/
theorem eventually_proposedNoiseBound_gt_subsampling_ceiling {q ε : ℝ} {T : ℕ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hT : 0 < T) (hε : 0 < ε) :
    ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), 1 / (16 * q) ^ 2 < proposedNoiseBound q T ε δ := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  set c : ℝ := 4 * q ^ 2 * (T : ℝ) / (1 - q)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  set M : ℝ := max 1 (ε ^ 2 * ((1 / (16 * q) ^ 2) / c) + 2 * (Real.log 4 - Real.log ε))
  filter_upwards [eventually_log_inv_gt M] with δ ⟨_, hML⟩
  set L : ℝ := Real.log (δ⁻¹)
  have hL_pos : 0 < L := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hML)
  have hL_gt : ε ^ 2 * ((1 / (16 * q) ^ 2) / c) + 2 * (Real.log 4 - Real.log ε) < L :=
    lt_of_le_of_lt (le_max_right _ _) hML
  have hlog2L : Real.log (2 * L) ≤ L / 2 - 1 + Real.log 4 := by
    have hmul : 2 * L = (L / 2) * 4 := by ring
    rw [hmul, Real.log_mul (half_pos hL_pos).ne' (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (half_pos hL_pos)]
  have hbrack : (1 / (16 * q) ^ 2) / c < (2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
      (2 / ε ^ 2) * (Real.log (2 * L) + 1 - Real.log ε) := by
    rw [show (1 : ℝ) / δ = δ⁻¹ by rw [one_div]]
    have h1 : (1 / (16 * q) ^ 2) / c < (L - 2 * (Real.log 4 - Real.log ε)) / ε ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hε)]; linarith
    have h2 : (L - 2 * (Real.log 4 - Real.log ε)) / ε ^ 2 =
        (2 / ε ^ 2) * (L / 2 - Real.log 4 + Real.log ε) := by ring
    have h3 : (2 / ε ^ 2) * (L / 2 - Real.log 4 + Real.log ε) ≤
        (2 / ε ^ 2) * (L - (Real.log (2 * L) + 1 - Real.log ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (2 / ε ^ 2) * (L - (Real.log (2 * L) + 1 - Real.log ε)) + 1 / ε =
        (2 / ε ^ 2) * L + 1 / ε - (2 / ε ^ 2) * (Real.log (2 * L) + 1 - Real.log ε) := by ring
    have hεinv : 0 < 1 / ε := one_div_pos.mpr hε
    linarith
  rw [proposedNoiseBound_def]
  have hmul := (div_lt_iff₀ hc_pos).mp hbrack
  linarith [show c * ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
      (2 / ε ^ 2) * (Real.log (2 * L) + 1 - Real.log ε)) =
    ((2 / ε ^ 2) * Real.log (1 / δ) + 1 / ε -
      (2 / ε ^ 2) * (Real.log (2 * L) + 1 - Real.log ε)) * c by ring]

/-- **Joint witness for the asymptotic `proposedNoiseBound` privacy guarantee**: for $0 < q < 1$,
$\varepsilon > 0$, and $T \in \mathbb{N}$, there exists an
$O\bigl((\log\log(\delta^{-1}))^2 / \log(\delta^{-1})\bigr)$ remainder $R$ such that eventually
as $\delta \to 0^+$, there is a concrete positive noise scale $\sigma$ satisfying
`proposedNoiseBound q T ε δ + R δ ≤ σ ^ 2` together with explicit $T$-round isotropic Gaussian
product measures at effective variance $\frac{1 - q}{4 q^2}\sigma^2$ that are
$(\varepsilon, \delta)$-approximately indistinguishable. -/
theorem exists_asoodeh_proposedNoiseBound_joint_witness {q ε : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hε : 0 < ε) (T : ℕ) :
    ∃ R : ℝ → ℝ,
      R =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun δ : ℝ ↦ (Real.log (Real.log (δ⁻¹))) ^ 2 / Real.log (δ⁻¹)) ∧
      ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ∃ σ : ℝ, 0 < σ ∧ proposedNoiseBound q T ε δ + R δ ≤ σ ^ 2 ∧
          let σEffSq := ((1 - q) / (4 * q ^ 2)) * σ ^ 2
          let μ : Fin T → Measure (EuclideanSpace ℝ (Fin 1)) :=
            fun _ ↦ gaussianLDPMechanism 1 (Real.sqrt σEffSq) (EuclideanSpace.single 0 1)
          let ν : Fin T → Measure (EuclideanSpace ℝ (Fin 1)) :=
            fun _ ↦ gaussianLDPMechanism 1 (Real.sqrt σEffSq) 0
          InformationTheory.IsApproxIndistinguishable ε δ (Measure.pi μ) (Measure.pi ν) := by
  obtain ⟨R, hR_bigO, hR_ev⟩ :=
    exists_bigO_remainder_isApproxIndistinguishable_pi_of_proposedNoiseBound
      (Θ := EuclideanSpace ℝ (Fin 1)) hq₀ hq₁ hε T
  refine ⟨R, hR_bigO, ?_⟩
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  filter_upwards [hR_ev, eventually_log_inv_gt 1] with δ hδ_priv ⟨_, hlog_gt1⟩
  have hlog_pos : 0 < Real.log (δ⁻¹) := zero_lt_one.trans hlog_gt1
  have hα_pos : 0 < asoodehOptOrder ε δ := by rw [asoodehOptOrder_def]; positivity
  set m : ℝ := max 1 (proposedNoiseBound q T ε δ + R δ)
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set σ : ℝ := Real.sqrt m
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hm_pos
  have hσ_sq : σ ^ 2 = m := Real.sq_sqrt hm_pos.le
  have hσ_ge : proposedNoiseBound q T ε δ + R δ ≤ σ ^ 2 := hσ_sq ▸ le_max_right _ _
  refine ⟨σ, hσ_pos, hσ_ge, ?_⟩
  dsimp only
  set σEffSq : ℝ := ((1 - q) / (4 * q ^ 2)) * σ ^ 2
  have hσEffSq_pos : 0 < σEffSq := by dsimp only [σEffSq]; positivity
  have hsqrt_pos : 0 < Real.sqrt σEffSq := Real.sqrt_pos.mpr hσEffSq_pos
  have hnorm_single : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [PiLp.norm_single, norm_one, one_pow]
  have hμν : ∀ _t : Fin T,
      InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder ε δ))
        (gaussianLDPMechanism 1 (Real.sqrt σEffSq) (EuclideanSpace.single 0 1))
        (gaussianLDPMechanism 1 (Real.sqrt σEffSq) 0) ≤
      ENNReal.ofReal (baseRdpCost (asoodehOptOrder ε δ) σEffSq) := fun _ ↦ by
    rw [renyiDiv_gaussianLDPMechanism one_ne_zero hsqrt_pos.ne' hα_pos,
      sub_zero, hnorm_single, mul_one, one_pow, mul_one, Real.sq_sqrt hσEffSq_pos.le,
      baseRdpCost_apply]
  have hνμ : ∀ _t : Fin T,
      InformationTheory.renyiDiv (ENNReal.ofReal (asoodehOptOrder ε δ))
        (gaussianLDPMechanism 1 (Real.sqrt σEffSq) 0)
        (gaussianLDPMechanism 1 (Real.sqrt σEffSq) (EuclideanSpace.single 0 1)) ≤
      ENNReal.ofReal (baseRdpCost (asoodehOptOrder ε δ) σEffSq) := fun _ ↦ by
    rw [renyiDiv_gaussianLDPMechanism one_ne_zero hsqrt_pos.ne' hα_pos,
      zero_sub, norm_neg, hnorm_single, mul_one, one_pow, mul_one, Real.sq_sqrt hσEffSq_pos.le,
      baseRdpCost_apply]
  exact hδ_priv hσ_pos hσ_ge _ _ hμν hνμ

end NoiseBoundsAndComparisons

end Papers.arxiv_2102_04737
