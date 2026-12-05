module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Gutjahr, Sina Hale, Karsten Keller,
   Philipp Blum, Steffen Winter, "Quantification of fracture roughness by change probabilities
   and Hurst exponents", arXiv:2111.08661 (v1), https://arxiv.org/abs/2111.08661, DOI:
   https://doi.org/10.1007/s11004-021-09985-3. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08661.ChangeProbability

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Papers.arxiv_2111_08661.PowerSumAsymptotics

/-!
# Classical, Lower, and Upper Hurst Exponents and Asymptotics of Scale-Dependent Hurst Exponents

Formalization in Lean under standard Lean axioms of the classical Hurst exponent, lower and upper
Hurst exponents, autocorrelation power-law asymptotics, variance growth bounds, and the asymptotic
sandwich relating delay-dependent Hurst exponents `hurstDelay` to the classical Hurst exponent for
Gaussian processes with covariance-stationary unit increments from Gutjahr, Hale, Keller, Blum, and
Winter (`arXiv:2111.08661v1`).

## Main declarations

- **Classical, lower, and upper Hurst exponents**:
  `HasHurstExponent`, `hasHurstExponent_def`, `hasHurstExponent_iff`, `HasHurstExponent.unique`,
  `not_hasHurstExponent_of_eventually_eq_zero`, `lowerHurstExp`, `lowerHurstExp_def`,
  `lowerHurstExp_apply`, `upperHurstExp`, `upperHurstExp_def`, `upperHurstExp_apply`,
  `lowerHurstExp_le_upperHurstExp`, `upperHurstExp_le_one`,
  `lowerHurstExp_eq_bot_of_eventually_eq_zero`, `upperHurstExp_eq_bot_of_eventually_eq_zero`.
- **Autocorrelation power-law asymptotics and positivity**:
  `nonneg_limsup_incrAutocorr_div_rpow`, `tendsto_incrAutocorr_div_rpow_zero_of_gt`,
  `tendsto_incrAutocorr_div_rpow_atTop_of_lt`, `tendsto_incrAutocorr_div_rpow_atBot_of_lt`,
  `tendsto_incrAutocorr_div_rpow_atTop_or_atBot_of_lt`, `ereal_tendsto_incrAutocorr_div_rpow_of_lt`,
  `lowerHurstExp_eq_of_tendsto_incrAutocorr_div_rpow`,
  `upperHurstExp_eq_of_tendsto_incrAutocorr_div_rpow`,
  `hasHurstExponent_of_tendsto_incrAutocorr_div_rpow`,
  `pos_of_tendsto_incrAutocorr_div_rpow`, `le_one_of_tendsto_incrAutocorr_div_rpow`.
- **Variance growth bounds and asymptotic scaling**:
  `ereal_limsup_log_variance_div_log_le`, `limsup_log_variance_div_log_le`,
  `hasHurstExponent_and_tendsto_log_variance_div_log`,
  `tendsto_log_variance_div_log_of_tendsto_incrAutocorr_div_rpow`.
- **Asymptotic bounds and convergence of delay-dependent Hurst exponents**:
  `tendsto_cesaro_dyadic_hurstDelay`, `dyadic_hurstDelay_bounds_and_limit`,
  `hurstExponent_and_hurstDelay_bounds`, `le_limsup_hurstDelay`, `liminf_hurstDelay_le`.

## Source correspondence

- `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`):
  - Section 2.3 (`\label{eq:HurstExp}`, `\label{a4}`, `\label{a5}`, lines 351–384) and Appendix
    (`\label{eq:HurstExp2}`, lines 798–800): `HasHurstExponent`, `lowerHurstExp`, `upperHurstExp`,
    `lowerHurstExp_le_upperHurstExp`, `upperHurstExp_le_one`.
  - Appendix Lemma 2 (`\label{lem:2}`, lines 857–875): `nonneg_limsup_incrAutocorr_div_rpow`.
  - Appendix Lemma 3 (`\label{lem:3}`, lines 878–892) and Section 2.3 (line 382):
    `tendsto_incrAutocorr_div_rpow_zero_of_gt`,
    `tendsto_incrAutocorr_div_rpow_atTop_or_atBot_of_lt`,
    `ereal_tendsto_incrAutocorr_div_rpow_of_lt`,
    `lowerHurstExp_eq_of_tendsto_incrAutocorr_div_rpow`,
    `upperHurstExp_eq_of_tendsto_incrAutocorr_div_rpow`,
    `hasHurstExponent_of_tendsto_incrAutocorr_div_rpow`,
    `pos_of_tendsto_incrAutocorr_div_rpow`, `le_one_of_tendsto_incrAutocorr_div_rpow`.
  - Appendix Proposition 2 (`\label{prop:1}`, lines 896–974):
    `ereal_limsup_log_variance_div_log_le`, `limsup_log_variance_div_log_le`.
  - Appendix Proposition 3 (`\label{prop:2}`, lines 976–1043):
    `hasHurstExponent_and_tendsto_log_variance_div_log`.
  - Section 2.3 Theorem 1 (`\label{thm:1}`, `\label{eq:limm}`, lines 386–406) and Appendix proof
    and dyadic remark (lines 1048–1088): `tendsto_cesaro_dyadic_hurstDelay`,
    `dyadic_hurstDelay_bounds_and_limit`, `hurstExponent_and_hurstDelay_bounds`,
    `le_limsup_hurstDelay`, `liminf_hurstDelay_le`.

## Formalization Notes

- **Classical Hurst exponent (`\label{eq:HurstExp}`, line 370)**: In Lean, `Real.log 0 = 0`, so an
  unguarded limit of `1 + (1 / 2) * (Real.log |c(τ)| / Real.log τ)` would assign Hurst exponent `1`
  to any process whose increment autocorrelation vanishes eventually (such as standard Brownian
  motion, where `c(τ) = 0` for `τ ≥ 1`). `HasHurstExponent` includes the eventual nonvanishing
  requirement `∀ᶠ τ in atTop, incrAutocorr X P τ ≠ 0`
  (`not_hasHurstExponent_of_eventually_eq_zero`).
- **Appendix Lemma 3 (`\label{lem:3}`, lines 878–883)**: The statement assumes `c(τ) / τ^(2H - 2) →
  C ≠ 0` for an arbitrary `H ∈ ℝ` and concludes at the end that `C > 0`, whereas Section 2.3
  (line 382) and the paragraph preceding Lemma 3 (line 877) note that nonnegativity of `C` via
  Lemma 2 requires `H ≥ 1 / 2` (for fractional Brownian motion with `0 < H < 1 / 2`, line 364 gives
  `C = H(2H - 1) < 0`). Here the power-law scaling, lower/upper Hurst exponent, and classical Hurst
  exponent assertions of Lemma 3 are proved unconditionally for all `H ∈ ℝ` and `C ≠ 0`, while
  `0 < C` (`pos_of_tendsto_incrAutocorr_div_rpow`) is proved under `1 / 2 ≤ H`.
- **Lower and upper Hurst exponents (`\label{eq:HurstExp2}`, lines 798–800) and Proposition 2
  (`\label{prop:1}`, lines 896–901)**: The infima defining `\underline{H}` and `\overline{H}` range
  over `EReal` (for instance `\underline{H} = \overline{H} = ⊥` when `c(τ) = 0` eventually,
  `upperHurstExp_eq_bot_of_eventually_eq_zero`). Both the unconditional `EReal` bound
  `ereal_limsup_log_variance_div_log_le` and the finite specialization
  `limsup_log_variance_div_log_le` (when `upperHurstExp X P = (H : EReal)`) are formalized.
- **Theorem 1 (`\label{thm:1}`, lines 386–406)**: The hypothesis `H < 1` in Theorem 1 is unused in
  the proof (lines 1055–1070), and `H ≤ 1` already follows from `|c(τ)| ≤ 1` under `(A1)`, `(A3)`,
  and `(A5)` (`le_one_of_tendsto_incrAutocorr_div_rpow`). `hurstExponent_and_hurstDelay_bounds`
  therefore omits `H < 1` and applies to all `1 / 2 ≤ H`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2111_08661

/-! ### Classical, lower, and upper Hurst exponents -/

section HurstExponents

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Classical **Hurst exponent** predicate for a stochastic process `X : ℝ≥0 → Ω → ℝ` under `P`:
the unit-increment autocorrelation `incrAutocorr X P τ` is eventually nonzero and
`1 + (1 / 2) * (Real.log |incrAutocorr X P τ| / Real.log τ)` converges to `H` as `τ → ∞`. -/
def HasHurstExponent (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (H : ℝ) : Prop :=
  (∀ᶠ τ : ℝ≥0 in atTop, incrAutocorr X P τ ≠ 0) ∧
    Tendsto
      (fun τ : ℝ≥0 ↦ 1 + (1 / 2 : ℝ) * (Real.log |incrAutocorr X P τ| / Real.log (τ : ℝ)))
      atTop (𝓝 H)

/-- Definitional expansion of `HasHurstExponent`. -/
theorem hasHurstExponent_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (H : ℝ) :
    HasHurstExponent X P H =
      ((∀ᶠ τ : ℝ≥0 in atTop, incrAutocorr X P τ ≠ 0) ∧
        Tendsto
          (fun τ : ℝ≥0 ↦ 1 + (1 / 2 : ℝ) * (Real.log |incrAutocorr X P τ| / Real.log (τ : ℝ)))
          atTop (𝓝 H)) :=
  rfl

@[simp, grind =]
theorem hasHurstExponent_iff (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (H : ℝ) :
    HasHurstExponent X P H ↔
      (∀ᶠ τ : ℝ≥0 in atTop, incrAutocorr X P τ ≠ 0) ∧
        Tendsto
          (fun τ : ℝ≥0 ↦ 1 + (1 / 2 : ℝ) * (Real.log |incrAutocorr X P τ| / Real.log (τ : ℝ)))
          atTop (𝓝 H) :=
  Iff.rfl

/-- Uniqueness of the classical Hurst exponent when it exists. -/
theorem HasHurstExponent.unique
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H₁ H₂ : ℝ}
    (h₁ : HasHurstExponent X P H₁) (h₂ : HasHurstExponent X P H₂) :
    H₁ = H₂ :=
  tendsto_nhds_unique h₁.2 h₂.2

/-- If `incrAutocorr X P τ = 0` for all sufficiently large `τ`, then `X` does not admit a classical
Hurst exponent `H` for any `H : ℝ`. -/
theorem not_hasHurstExponent_of_eventually_eq_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hz : ∀ᶠ τ : ℝ≥0 in atTop, incrAutocorr X P τ = 0) (H : ℝ) :
    ¬ HasHurstExponent X P H := by
  intro h
  obtain ⟨τ, hne, heq⟩ := (h.1.and hz).exists
  exact hne heq

/-- The **lower Hurst exponent** of `X : ℝ≥0 → Ω → ℝ` under `P`, defined in `EReal` as the infimum
of all `s : ℝ` for which `liminf_{τ → ∞} |incrAutocorr X P τ| / τ ^ (2 * s - 2) = 0`. -/
noncomputable def lowerHurstExp (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : EReal :=
  sInf ((fun s : ℝ ↦ (s : EReal)) '' {s : ℝ |
    Filter.liminf
      (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
      atTop = 0})

/-- Definitional expansion of `lowerHurstExp`. -/
theorem lowerHurstExp_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    lowerHurstExp X P =
      sInf ((fun s : ℝ ↦ (s : EReal)) '' {s : ℝ |
        Filter.liminf
          (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
          atTop = 0}) :=
  rfl

@[grind =]
theorem lowerHurstExp_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    lowerHurstExp X P =
      sInf ((fun s : ℝ ↦ (s : EReal)) '' {s : ℝ |
        Filter.liminf
          (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
          atTop = 0}) :=
  rfl

/-- The **upper Hurst exponent** of `X : ℝ≥0 → Ω → ℝ` under `P`, defined in `EReal` as the infimum
of all `s : ℝ` for which `limsup_{τ → ∞} |incrAutocorr X P τ| / τ ^ (2 * s - 2) = 0`. -/
noncomputable def upperHurstExp (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : EReal :=
  sInf ((fun s : ℝ ↦ (s : EReal)) '' {s : ℝ |
    Filter.limsup
      (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
      atTop = 0})

/-- Definitional expansion of `upperHurstExp`. -/
theorem upperHurstExp_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    upperHurstExp X P =
      sInf ((fun s : ℝ ↦ (s : EReal)) '' {s : ℝ |
        Filter.limsup
          (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
          atTop = 0}) :=
  rfl

@[grind =]
theorem upperHurstExp_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    upperHurstExp X P =
      sInf ((fun s : ℝ ↦ (s : EReal)) '' {s : ℝ |
        Filter.limsup
          (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
          atTop = 0}) :=
  rfl

private lemma nonneg_ereal_liminf_abs_incrAutocorr_div_rpow
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (s : ℝ) :
    (0 : EReal) ≤
      Filter.liminf
        (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
        atTop := by
  refine Filter.le_liminf_of_le (h := .of_forall fun τ ↦ ?_)
  exact EReal.coe_nonneg.mpr
    (div_nonneg (abs_nonneg _) (Real.rpow_nonneg (NNReal.coe_nonneg τ) _))

/-- The lower Hurst exponent never exceeds the upper Hurst exponent. -/
theorem lowerHurstExp_le_upperHurstExp (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    lowerHurstExp X P ≤ upperHurstExp X P := by
  rw [lowerHurstExp_def, upperHurstExp_def]
  refine sInf_le_sInf (Set.image_mono fun s hs ↦ ?_)
  rw [Set.mem_ofPred_eq] at hs ⊢
  refine le_antisymm ?_ (nonneg_ereal_liminf_abs_incrAutocorr_div_rpow X P s)
  exact le_of_le_of_eq Filter.liminf_le_limsup hs

private lemma tendsto_coe_nnreal_atTop : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ)) atTop atTop :=
  NNReal.tendsto_coe_atTop.mpr tendsto_id

/-- For a Gaussian process `X` with `X 0 =ᵐ[P] 0` and covariance-stationary unit increments,
`upperHurstExp X P ≤ 1`. -/
theorem upperHurstExp_le_one
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P]) :
    upperHurstExp X P ≤ 1 := by
  have hmem : ∀ ε : ℝ, 0 < ε →
      upperHurstExp X P ≤ ((1 + ε : ℝ) : EReal) := fun ε hε ↦ by
    rw [upperHurstExp_def]
    refine sInf_le (Set.mem_image_of_mem _ ?_)
    rw [Set.mem_ofPred_eq]
    have hexp : 2 * (1 + ε) - 2 = 2 * ε := by ring
    have hlim_real : Tendsto
        (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| / (τ : ℝ) ^ (2 * (1 + ε) - 2))
        atTop (𝓝 0) := by
      have hup : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ) ^ (-(2 * ε))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * ε)).comp tendsto_coe_nnreal_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · exact .of_forall fun τ ↦
          div_nonneg (abs_nonneg _) (Real.rpow_nonneg (NNReal.coe_nonneg τ) _)
      · filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
        have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hτ)
        rw [hexp, Real.rpow_neg hτ_pos.le, ← one_div]
        exact div_le_div_of_nonneg_right (abs_incrAutocorr_le_one hgp hX0 hstat τ)
          (Real.rpow_nonneg hτ_pos.le _)
    have hlim_ereal : Tendsto
        (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * (1 + ε) - 2) : ℝ) : EReal))
        atTop (𝓝 (0 : EReal)) :=
      (continuous_coe_real_ereal.tendsto 0).comp hlim_real
    exact hlim_ereal.limsup_eq
  by_contra! hgt
  generalize hu : upperHurstExp X P = u at hgt
  induction u using EReal.rec with
  | bot => exact not_lt_bot hgt
  | coe r =>
    have hr : 1 < r := by exact_mod_cast hgt
    have hle := hmem ((r - 1) / 2) (by linarith)
    rw [hu] at hle
    have hr_le : r ≤ 1 + (r - 1) / 2 := EReal.coe_le_coe_iff.mp hle
    linarith
  | top =>
    have hle := hmem 1 zero_lt_one
    rw [hu] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))

/-- If `incrAutocorr X P τ = 0` eventually, then `upperHurstExp X P = ⊥`. -/
theorem upperHurstExp_eq_bot_of_eventually_eq_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hz : ∀ᶠ τ : ℝ≥0 in atTop, incrAutocorr X P τ = 0) :
    upperHurstExp X P = ⊥ := by
  have hmem_all : ∀ s : ℝ, s ∈ {s : ℝ | Filter.limsup
      (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
      atTop = 0} := fun s ↦ by
    have hev : (fun τ : ℝ≥0 ↦
        ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal)) =ᶠ[atTop]
        fun _ ↦ (0 : EReal) := by
      filter_upwards [hz] with τ hτ
      simp [hτ]
    rw [Set.mem_ofPred_eq, Filter.limsup_congr hev, Filter.limsup_const]
  rw [eq_bot_iff, upperHurstExp_def]
  refine le_of_forall_gt fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact (lt_irrefl ⊥ hb).elim
  | coe r =>
    have hle : sInf ((fun s : ℝ ↦ (s : EReal)) '' _) ≤ ((r - 1 : ℝ) : EReal) :=
      sInf_le (Set.mem_image_of_mem _ (hmem_all (r - 1)))
    exact hle.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  | top =>
    have hle : sInf ((fun s : ℝ ↦ (s : EReal)) '' _) ≤ ((0 : ℝ) : EReal) :=
      sInf_le (Set.mem_image_of_mem _ (hmem_all 0))
    exact hle.trans_lt (EReal.coe_lt_top 0)

/-- If `incrAutocorr X P τ = 0` eventually, then `lowerHurstExp X P = ⊥`. -/
theorem lowerHurstExp_eq_bot_of_eventually_eq_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hz : ∀ᶠ τ : ℝ≥0 in atTop, incrAutocorr X P τ = 0) :
    lowerHurstExp X P = ⊥ :=
  eq_bot_iff.mpr ((lowerHurstExp_le_upperHurstExp X P).trans_eq
    (upperHurstExp_eq_bot_of_eventually_eq_zero hz))

end HurstExponents

/-! ### Autocorrelation power-law asymptotics and positivity -/

section AutocorrAsymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma exists_nat_cutoff_of_eventually_nnreal {Q : ℝ≥0 → Prop}
    (hQ : ∀ᶠ τ : ℝ≥0 in atTop, Q τ) :
    ∃ τ₀ : ℕ, 1 ≤ τ₀ ∧ ∀ k : ℕ, τ₀ ≤ k → Q (k : ℝ≥0) := by
  obtain ⟨T, hT⟩ := hQ.exists_forall_of_atTop
  refine ⟨max (Nat.ceil (T : ℝ) + 1) 1, le_max_right _ _, fun k hk ↦ hT (k : ℝ≥0) ?_⟩
  rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
  have hceil : (T : ℝ) ≤ Nat.ceil (T : ℝ) := Nat.le_ceil (T : ℝ)
  have hnat : Nat.ceil (T : ℝ) + 1 ≤ k := (le_max_left _ _).trans hk
  have hcast : (Nat.ceil (T : ℝ) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hnat
  linarith

private lemma prefix_autocorr_slope_pos (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ₀ : ℕ) :
    0 < 1 + 2 * ∑ k ∈ Finset.Ico 1 τ₀, |incrAutocorr X P (k : ℝ≥0)| := by
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 τ₀, |incrAutocorr X P (k : ℝ≥0)| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  linarith

private lemma prefix_weighted_autocorr_le_linear
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {τ₀ n : ℕ} (hn : τ₀ ≤ n) :
    (n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤
      (1 + 2 * ∑ k ∈ Finset.Ico 1 τ₀, |incrAutocorr X P (k : ℝ≥0)|) * (n : ℝ) := by
  have hsum_le :
      ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤
        ∑ k ∈ Finset.Ico 1 τ₀, (n : ℝ) * |incrAutocorr X P (k : ℝ≥0)| := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le_n : k ≤ n := (Finset.mem_Ico.mp hk).2.le.trans hn
    have hnk_nonneg : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk_le_n)
    have hnk_le : (n : ℝ) - k ≤ n := sub_le_self _ (Nat.cast_nonneg k)
    calc
      ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0)
          ≤ ((n : ℝ) - k) * |incrAutocorr X P (k : ℝ≥0)| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hnk_nonneg
      _ ≤ (n : ℝ) * |incrAutocorr X P (k : ℝ≥0)| :=
            mul_le_mul_of_nonneg_right hnk_le (abs_nonneg _)
  rw [← Finset.mul_sum] at hsum_le
  linarith

private lemma neg_linear_le_prefix_weighted_autocorr
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) {τ₀ n : ℕ} (hn : τ₀ ≤ n) :
    -(1 + 2 * ∑ k ∈ Finset.Ico 1 τ₀, |incrAutocorr X P (k : ℝ≥0)|) * (n : ℝ) ≤
      (n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) := by
  have hsum_ge :
      -(∑ k ∈ Finset.Ico 1 τ₀, (n : ℝ) * |incrAutocorr X P (k : ℝ≥0)|) ≤
        ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_le_n : k ≤ n := (Finset.mem_Ico.mp hk).2.le.trans hn
    have hnk_nonneg : 0 ≤ (n : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk_le_n)
    have hnk_le : (n : ℝ) - k ≤ n := sub_le_self _ (Nat.cast_nonneg k)
    calc
      -((n : ℝ) * |incrAutocorr X P (k : ℝ≥0)|)
          ≤ -(((n : ℝ) - k) * |incrAutocorr X P (k : ℝ≥0)|) :=
            neg_le_neg (mul_le_mul_of_nonneg_right hnk_le (abs_nonneg _))
      _ = ((n : ℝ) - k) * (-|incrAutocorr X P (k : ℝ≥0)|) := by ring
      _ ≤ ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) :=
            mul_le_mul_of_nonneg_left (neg_abs_le _) hnk_nonneg
  rw [← Finset.mul_sum] at hsum_ge
  linarith

/-- For a Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, and
strictly positive variance at positive times, `limsup_{τ → ∞} incrAutocorr X P τ / τ ^ (2 * s - 2)`
is nonnegative in `EReal` for every `s ≥ 1 / 2`. -/
theorem nonneg_limsup_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {s : ℝ} (hs : 1 / 2 ≤ s) :
    (0 : EReal) ≤
      Filter.limsup
        (fun τ : ℝ≥0 ↦ ((incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
        atTop := by
  by_contra! hlt
  have hexC : ∃ C : ℝ, 0 < C ∧
      Filter.limsup
          (fun τ : ℝ≥0 ↦ ((incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
          atTop < ((-C : ℝ) : EReal) := by
    generalize hL :
        Filter.limsup
          (fun τ : ℝ≥0 ↦ ((incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
          atTop = L at hlt
    induction L using EReal.rec with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
    | coe r =>
      have hr : r < 0 := by exact_mod_cast hlt
      exact ⟨-r / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
    | top => exact (not_top_lt hlt).elim
  obtain ⟨C, hC_pos, hL_lt⟩ := hexC
  have hev : ∀ᶠ τ : ℝ≥0 in atTop, incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2) < -C := by
    filter_upwards [eventually_lt_of_limsup_lt hL_lt] with τ hτ
    exact EReal.coe_lt_coe_iff.mp hτ
  obtain ⟨τ₀, hτ₀_one, hτ₀_bound⟩ := exists_nat_cutoff_of_eventually_nnreal hev
  let E : ℝ := 1 + 2 * ∑ k ∈ Finset.Ico 1 τ₀, |incrAutocorr X P (k : ℝ≥0)|
  have hE_pos : 0 < E := prefix_autocorr_slope_pos X P τ₀
  obtain ⟨τ₁, hτ₁_gt, hτ₁⟩ :=
    exists_linear_lt_weighted_rpow_sum (by linarith : -1 ≤ 2 * s - 2) τ₀
      (div_pos hE_pos (by positivity : 0 < 2 * C))
  have hn_τ₀ : τ₀ ≤ τ₁ := hτ₁_gt.le
  have hvar1_pos : 0 < Var[X 1; P] := hvar 1 zero_lt_one
  have hvarn_nonneg : 0 ≤ Var[X (τ₁ : ℝ≥0); P] := variance_nonneg _ P
  rw [variance_natCast_eq_mul_sum_incrAutocorr hgp hX0 hstat τ₁] at hvarn_nonneg
  have hquad_nonneg :
      0 ≤ (τ₁ : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 τ₁,
        ((τ₁ : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) :=
    nonneg_of_mul_nonneg_right hvarn_nonneg hvar1_pos
  rw [← Finset.sum_Ico_consecutive _ hτ₀_one hn_τ₀, mul_add (2 : ℝ), ← add_assoc] at hquad_nonneg
  have hpref : (τ₁ : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 τ₀,
        ((τ₁ : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤ E * (τ₁ : ℝ) :=
    prefix_weighted_autocorr_le_linear X P hn_τ₀
  have htail :
      ∑ k ∈ Finset.Ico τ₀ τ₁, ((τ₁ : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤
        -C * ∑ k ∈ Finset.Ico τ₀ τ₁, ((τ₁ : ℝ) - k) * (k : ℝ) ^ (2 * s - 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : τ₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_lt : k < τ₁ := (Finset.mem_Ico.mp hk).2
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (hτ₀_one.trans hk_ge)
    have hrpow_pos : 0 < (k : ℝ) ^ (2 * s - 2) := Real.rpow_pos_of_pos hk_pos _
    have hc_le : incrAutocorr X P (k : ℝ≥0) ≤ -C * (k : ℝ) ^ (2 * s - 2) := by
      have hdiv := (hτ₀_bound k hk_ge).le
      simpa only [NNReal.coe_natCast] using (div_le_iff₀ hrpow_pos).mp hdiv
    have hsub_nonneg : 0 ≤ (τ₁ : ℝ) - k := sub_nonneg.mpr (Nat.cast_le.mpr hk_lt.le)
    calc
      ((τ₁ : ℝ) - k) * incrAutocorr X P (k : ℝ≥0)
          ≤ ((τ₁ : ℝ) - k) * (-C * (k : ℝ) ^ (2 * s - 2)) :=
            mul_le_mul_of_nonneg_left hc_le hsub_nonneg
      _ = -C * (((τ₁ : ℝ) - k) * (k : ℝ) ^ (2 * s - 2)) := by ring
  have hdom : E * (τ₁ : ℝ) <
      2 * C * ∑ k ∈ Finset.Ico τ₀ τ₁, ((τ₁ : ℝ) - k) * (k : ℝ) ^ (2 * s - 2) := by
    have hmul := mul_lt_mul_of_pos_left (hτ₁ τ₁ le_rfl) (by positivity : 0 < 2 * C)
    rwa [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2 * C : ℝ) ≠ 0)] at hmul
  linarith

private lemma eventually_incrAutocorr_div_rpow_factor
    (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (H s : ℝ) :
    (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2)) =ᶠ[atTop]
      fun τ : ℝ≥0 ↦
        (incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) * (τ : ℝ) ^ (2 * (H - s)) := by
  filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
  have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hτ)
  have hr1 : (τ : ℝ) ^ (2 * s - 2) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
  have hr2 : (τ : ℝ) ^ (2 * (H - s)) ≠ 0 := (Real.rpow_pos_of_pos hτ_pos _).ne'
  have hpow : (τ : ℝ) ^ (2 * H - 2) = (τ : ℝ) ^ (2 * s - 2) * (τ : ℝ) ^ (2 * (H - s)) := by
    rw [← Real.rpow_add hτ_pos]
    congr 1
    ring
  rw [hpow]
  field_simp [hr1, hr2]

/-- If `incrAutocorr X P τ / τ ^ (2 * H - 2)` converges to `C` as `τ → ∞`, then for every `s > H`
one has `incrAutocorr X P τ / τ ^ (2 * s - 2) → 0`. -/
theorem tendsto_incrAutocorr_div_rpow_zero_of_gt
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C s : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hs : H < s) :
    Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2)) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ) ^ (2 * (H - s))) atTop (𝓝 0) := by
    have hneg : 2 * (H - s) = -(2 * (s - H)) := by ring
    rw [hneg]
    exact (tendsto_rpow_neg_atTop (by linarith : 0 < 2 * (s - H))).comp tendsto_coe_nnreal_atTop
  have hmul : Tendsto
      (fun τ : ℝ≥0 ↦ (incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) * (τ : ℝ) ^ (2 * (H - s)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hc.mul hrpow
  exact hmul.congr' (eventually_incrAutocorr_div_rpow_factor X P H s).symm

/-- If `incrAutocorr X P τ / τ ^ (2 * H - 2) → C` with `0 < C`, then for every `s < H` the ratio
`incrAutocorr X P τ / τ ^ (2 * s - 2)` diverges to `+∞` (`atTop`). -/
theorem tendsto_incrAutocorr_div_rpow_atTop_of_lt
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C s : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : 0 < C) (hs : s < H) :
    Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2)) atTop atTop := by
  have hrpow : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ) ^ (2 * (H - s))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 * (H - s))).comp tendsto_coe_nnreal_atTop
  exact (hc.pos_mul_atTop hC hrpow).congr'
    (eventually_incrAutocorr_div_rpow_factor X P H s).symm

/-- If `incrAutocorr X P τ / τ ^ (2 * H - 2) → C` with `C < 0`, then for every `s < H` the ratio
`incrAutocorr X P τ / τ ^ (2 * s - 2)` diverges to `-∞` (`atBot`). -/
theorem tendsto_incrAutocorr_div_rpow_atBot_of_lt
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C s : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : C < 0) (hs : s < H) :
    Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2)) atTop atBot := by
  have hrpow : Tendsto (fun τ : ℝ≥0 ↦ (τ : ℝ) ^ (2 * (H - s))) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < 2 * (H - s))).comp tendsto_coe_nnreal_atTop
  exact (hc.neg_mul_atTop hC hrpow).congr'
    (eventually_incrAutocorr_div_rpow_factor X P H s).symm

/-- Unified filter divergence of `incrAutocorr X P τ / τ ^ (2 * s - 2)` for `s < H` when
`incrAutocorr X P τ / τ ^ (2 * H - 2) → C ≠ 0`: tends to `atTop` if `0 < C` and to `atBot` if
`C < 0`. -/
theorem tendsto_incrAutocorr_div_rpow_atTop_or_atBot_of_lt
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C s : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : C ≠ 0) (hs : s < H) :
    Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2))
      atTop (if 0 < C then atTop else atBot) := by
  split_ifs with hpos
  · exact tendsto_incrAutocorr_div_rpow_atTop_of_lt hc hpos hs
  · exact tendsto_incrAutocorr_div_rpow_atBot_of_lt hc
      (lt_of_le_of_ne (not_lt.mp hpos) hC) hs

/-- Unified `EReal` divergence of `incrAutocorr X P τ / τ ^ (2 * s - 2)` for `s < H` when
`incrAutocorr X P τ / τ ^ (2 * H - 2) → C ≠ 0`: converges in `EReal` to `⊤` if `0 < C` and to `⊥`
if `C < 0`. -/
theorem ereal_tendsto_incrAutocorr_div_rpow_of_lt
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C s : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : C ≠ 0) (hs : s < H) :
    Tendsto
      (fun τ : ℝ≥0 ↦ ((incrAutocorr X P τ / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
      atTop (𝓝 (if 0 < C then ⊤ else ⊥)) := by
  split_ifs with hpos
  · exact EReal.tendsto_coe_atTop.comp (tendsto_incrAutocorr_div_rpow_atTop_of_lt hc hpos hs)
  · exact EReal.tendsto_coe_atBot.comp
      (tendsto_incrAutocorr_div_rpow_atBot_of_lt hc (lt_of_le_of_ne (not_lt.mp hpos) hC) hs)

private lemma tendsto_abs_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    Tendsto (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 |C|) := by
  refine hc.abs.congr' ?_
  filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
  have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hτ)
  rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hτ_pos _)]

private lemma le_lowerHurstExp_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : C ≠ 0) :
    (H : EReal) ≤ lowerHurstExp X P := by
  rw [lowerHurstExp_def]
  refine le_sInf fun x hx ↦ ?_
  obtain ⟨s, hs, rfl⟩ := (Set.mem_image _ _ _).mp hx
  rw [EReal.coe_le_coe_iff]
  by_contra! hsH
  have hc_abs := tendsto_abs_incrAutocorr_div_rpow hc
  have hC_pos : 0 < |C| / 2 := half_pos (abs_pos.mpr hC)
  have hev_low : ∀ᶠ τ : ℝ≥0 in atTop,
      ((|C| / 2 : ℝ) : EReal) ≤
        ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal) := by
    filter_upwards [Ici_mem_atTop (1 : ℝ≥0),
        hc_abs.eventually (Ici_mem_nhds (half_lt_self (abs_pos.mpr hC)))] with τ hτ hge
    rw [EReal.coe_le_coe_iff]
    have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
    have hτ_pos : 0 < (τ : ℝ) := zero_lt_one.trans_le hτ1
    have hrpow_le : (τ : ℝ) ^ (2 * s - 2) ≤ (τ : ℝ) ^ (2 * H - 2) :=
      Real.rpow_le_rpow_of_exponent_le hτ1 (by linarith)
    exact hge.trans (div_le_div_of_nonneg_left (abs_nonneg _)
      (Real.rpow_pos_of_pos hτ_pos _) hrpow_le)
  have hle : ((|C| / 2 : ℝ) : EReal) ≤
      Filter.liminf
        (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
        atTop :=
    Filter.le_liminf_of_le (h := hev_low)
  rw [Set.mem_ofPred_eq] at hs
  rw [hs] at hle
  have : |C| / 2 ≤ 0 := EReal.coe_le_coe_iff.mp hle
  linarith

private lemma upperHurstExp_le_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    upperHurstExp X P ≤ (H : EReal) := by
  have hmem : ∀ ε : ℝ, 0 < ε → upperHurstExp X P ≤ ((H + ε : ℝ) : EReal) := fun ε hε ↦ by
    rw [upperHurstExp_def]
    refine sInf_le (Set.mem_image_of_mem _ ?_)
    rw [Set.mem_ofPred_eq]
    have h0 := tendsto_abs_incrAutocorr_div_rpow
      (tendsto_incrAutocorr_div_rpow_zero_of_gt hc (by linarith : H < H + ε))
    rw [abs_zero] at h0
    exact ((continuous_coe_real_ereal.tendsto 0).comp h0).limsup_eq
  by_contra! hgt
  generalize hu : upperHurstExp X P = u at hgt
  induction u using EReal.rec with
  | bot => exact not_lt_bot hgt
  | coe r =>
    have hr : H < r := EReal.coe_lt_coe_iff.mp hgt
    have hle := hmem ((r - H) / 2) (by linarith)
    rw [hu] at hle
    have hr_le : r ≤ H + (r - H) / 2 := EReal.coe_le_coe_iff.mp hle
    linarith
  | top =>
    have hle := hmem 1 zero_lt_one
    rw [hu] at hle
    exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))

/-- If `incrAutocorr X P τ / τ ^ (2 * H - 2) → C` with `C ≠ 0`, then `lowerHurstExp X P = H`. -/
theorem lowerHurstExp_eq_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : C ≠ 0) :
    lowerHurstExp X P = (H : EReal) :=
  le_antisymm
    ((lowerHurstExp_le_upperHurstExp X P).trans
      (upperHurstExp_le_of_tendsto_incrAutocorr_div_rpow hc))
    (le_lowerHurstExp_of_tendsto_incrAutocorr_div_rpow hc hC)

/-- If `incrAutocorr X P τ / τ ^ (2 * H - 2) → C` with `C ≠ 0`, then `upperHurstExp X P = H`. -/
theorem upperHurstExp_eq_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : C ≠ 0) :
    upperHurstExp X P = (H : EReal) :=
  le_antisymm
    (upperHurstExp_le_of_tendsto_incrAutocorr_div_rpow hc)
    ((le_lowerHurstExp_of_tendsto_incrAutocorr_div_rpow hc hC).trans
      (lowerHurstExp_le_upperHurstExp X P))

/-- If `incrAutocorr X P τ / τ ^ (2 * H - 2) → C` with `C ≠ 0`, then `X` has classical Hurst
exponent `H` (`HasHurstExponent X P H`). -/
theorem hasHurstExponent_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H C : ℝ}
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hC : C ≠ 0) :
    HasHurstExponent X P H := by
  have hc_abs := tendsto_abs_incrAutocorr_div_rpow hc
  have hC_pos : 0 < |C| := abs_pos.mpr hC
  have hev_bounds : ∀ᶠ τ : ℝ≥0 in atTop,
      (|C| / 2) * (τ : ℝ) ^ (2 * H - 2) ≤ |incrAutocorr X P τ| ∧
        |incrAutocorr X P τ| ≤ (2 * |C|) * (τ : ℝ) ^ (2 * H - 2) := by
    filter_upwards [Ici_mem_atTop (2 : ℝ≥0),
        hc_abs.eventually (Ioo_mem_nhds (half_lt_self hC_pos) (lt_two_mul_self hC_pos))]
      with τ hτ ⟨hlow, hupp⟩
    have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hτ)
    have hrpow_pos : 0 < (τ : ℝ) ^ (2 * H - 2) := Real.rpow_pos_of_pos hτ_pos _
    exact ⟨(le_div_iff₀ hrpow_pos).mp hlow.le, (div_le_iff₀ hrpow_pos).mp hupp.le⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [Ici_mem_atTop (2 : ℝ≥0), hev_bounds] with τ hτ ⟨hlow, _⟩ h0
    have hτ_pos : 0 < (τ : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hτ)
    have hpos : 0 < (|C| / 2) * (τ : ℝ) ^ (2 * H - 2) :=
      mul_pos (half_pos hC_pos) (Real.rpow_pos_of_pos hτ_pos _)
    rw [h0, abs_zero] at hlow
    linarith
  · have hlog_atTop : Tendsto (fun τ : ℝ≥0 ↦ Real.log (τ : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_coe_nnreal_atTop
    have hconst_div : ∀ a : ℝ, Tendsto (fun τ : ℝ≥0 ↦ a / Real.log (τ : ℝ)) atTop (𝓝 0) :=
      fun a ↦ by
        simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hlog_atTop)
    have hlim_ratio :
        Tendsto (fun τ : ℝ≥0 ↦ Real.log |incrAutocorr X P τ| / Real.log (τ : ℝ))
          atTop (𝓝 (2 * H - 2)) := by
      have hlow_lim :
          Tendsto (fun τ : ℝ≥0 ↦ (2 * H - 2) + Real.log (|C| / 2) / Real.log (τ : ℝ))
            atTop (𝓝 (2 * H - 2)) := by
        simpa only [add_zero] using tendsto_const_nhds.add (hconst_div _)
      have hupp_lim :
          Tendsto (fun τ : ℝ≥0 ↦ (2 * H - 2) + Real.log (2 * |C|) / Real.log (τ : ℝ))
            atTop (𝓝 (2 * H - 2)) := by
        simpa only [add_zero] using tendsto_const_nhds.add (hconst_div _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
      · filter_upwards [Ici_mem_atTop (2 : ℝ≥0), hev_bounds] with τ hτ ⟨hlow, _⟩
        have hτ_gt_one : 1 < (τ : ℝ) := by exact_mod_cast (one_lt_two.trans_le hτ)
        have hτ_pos : 0 < (τ : ℝ) := zero_lt_one.trans hτ_gt_one
        have hln_pos : 0 < Real.log (τ : ℝ) := Real.log_pos hτ_gt_one
        have hrpow_pos : 0 < (τ : ℝ) ^ (2 * H - 2) := Real.rpow_pos_of_pos hτ_pos _
        have hlog_le : Real.log (|C| / 2) + (2 * H - 2) * Real.log (τ : ℝ) ≤
            Real.log |incrAutocorr X P τ| := by
          rw [← Real.log_rpow hτ_pos, ← Real.log_mul (half_pos hC_pos).ne' hrpow_pos.ne']
          exact Real.log_le_log (mul_pos (half_pos hC_pos) hrpow_pos) hlow
        calc
          (2 * H - 2) + Real.log (|C| / 2) / Real.log (τ : ℝ)
              = (Real.log (|C| / 2) + (2 * H - 2) * Real.log (τ : ℝ)) / Real.log (τ : ℝ) := by
                rw [add_div, mul_div_cancel_right₀ _ hln_pos.ne', add_comm]
          _ ≤ Real.log |incrAutocorr X P τ| / Real.log (τ : ℝ) :=
                div_le_div_of_nonneg_right hlog_le hln_pos.le
      · filter_upwards [Ici_mem_atTop (2 : ℝ≥0), hev_bounds] with τ hτ ⟨hlow, hupp⟩
        have hτ_gt_one : 1 < (τ : ℝ) := by exact_mod_cast (one_lt_two.trans_le hτ)
        have hτ_pos : 0 < (τ : ℝ) := zero_lt_one.trans hτ_gt_one
        have hln_pos : 0 < Real.log (τ : ℝ) := Real.log_pos hτ_gt_one
        have hrpow_pos : 0 < (τ : ℝ) ^ (2 * H - 2) := Real.rpow_pos_of_pos hτ_pos _
        have hc_pos : 0 < |incrAutocorr X P τ| :=
          (mul_pos (half_pos hC_pos) hrpow_pos).trans_le hlow
        have hlog_le : Real.log |incrAutocorr X P τ| ≤
            Real.log (2 * |C|) + (2 * H - 2) * Real.log (τ : ℝ) := by
          rw [← Real.log_rpow hτ_pos,
            ← Real.log_mul (mul_pos two_pos hC_pos).ne' hrpow_pos.ne']
          exact Real.log_le_log hc_pos hupp
        calc
          Real.log |incrAutocorr X P τ| / Real.log (τ : ℝ)
              ≤ (Real.log (2 * |C|) + (2 * H - 2) * Real.log (τ : ℝ)) / Real.log (τ : ℝ) :=
                div_le_div_of_nonneg_right hlog_le hln_pos.le
          _ = (2 * H - 2) + Real.log (2 * |C|) / Real.log (τ : ℝ) := by
                rw [add_div, mul_div_cancel_right₀ _ hln_pos.ne', add_comm]
    have hH_eq : H = 1 + (1 / 2 : ℝ) * (2 * H - 2) := by ring
    rw [hH_eq]
    exact tendsto_const_nhds.add (tendsto_const_nhds.mul hlim_ratio)

/-- For a Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, and
strictly positive variance at positive times, if `1 / 2 ≤ H`, `C ≠ 0`, and
`incrAutocorr X P τ / τ ^ (2 * H - 2) → C`, then `0 < C`. -/
theorem pos_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H C : ℝ} (hH : 1 / 2 ≤ H) (hC : C ≠ 0)
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    0 < C := by
  have hnonneg := nonneg_limsup_incrAutocorr_div_rpow hgp hX0 hstat hvar hH
  have hlim_ereal :
      Tendsto
        (fun τ : ℝ≥0 ↦ ((incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2) : ℝ) : EReal))
        atTop (𝓝 (C : EReal)) :=
    (continuous_coe_real_ereal.tendsto C).comp hc
  rw [hlim_ereal.limsup_eq] at hnonneg
  have hC_nonneg : 0 ≤ C := by exact_mod_cast hnonneg
  exact lt_of_le_of_ne hC_nonneg (Ne.symm hC)

/-- For a Gaussian process `X` with `X 0 =ᵐ[P] 0` and covariance-stationary unit increments, if
`incrAutocorr X P τ / τ ^ (2 * H - 2)` converges to a nonzero constant `C`, then `H ≤ 1`. -/
theorem le_one_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    {H : ℝ}
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    H ≤ 1 := by
  obtain ⟨C, hC, hc⟩ := ha5
  have hle := upperHurstExp_le_one hgp hX0 hstat
  rw [upperHurstExp_eq_of_tendsto_incrAutocorr_div_rpow hc hC] at hle
  exact_mod_cast hle

end AutocorrAsymptotics

/-! ### Variance growth bounds and exact asymptotic variance scaling -/

section VarianceAsymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma tendsto_const_div_log_natCast (a : ℝ) :
    Tendsto (fun n : ℕ ↦ a / Real.log (n : ℝ)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
    tendsto_const_nhds.mul
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))

private lemma ereal_max_one_two_mul_coe (H : ℝ) :
    max (1 : EReal) (2 * (H : EReal)) = ((max 1 (2 * H) : ℝ) : EReal) := by
  have h2coe : (2 : EReal) * (H : EReal) = ((2 * H : ℝ) : EReal) := by
    change (((2 : ℝ) : EReal) * (H : EReal)) = ((2 * H : ℝ) : EReal)
    exact (EReal.coe_mul 2 H).symm
  rw [h2coe]
  rcases le_total (1 : ℝ) (2 * H) with hle | hge
  · rw [max_eq_right hle, max_eq_right (by exact_mod_cast hle)]
  · rw [max_eq_left hge, max_eq_left (by exact_mod_cast hge)]
    rfl

private lemma ereal_limsup_log_variance_div_log_le_of_limsup_eq_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {s : ℝ}
    (hs : Filter.limsup
      (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal))
      atTop = 0) :
    Filter.limsup
        (fun n : ℕ ↦ ((Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ) : ℝ) : EReal))
        atTop ≤
      ((max 1 (2 * s) : ℝ) : EReal) := by
  let s' : ℝ := max s (1 / 2)
  let β : ℝ := 2 * s' - 2
  have hβ : -1 ≤ β := by
    have : 1 / 2 ≤ s' := le_max_right _ _
    dsimp [β]
    linarith
  have hβ_add : β + 2 = max 1 (2 * s) := by
    dsimp [β, s']
    rcases le_total s (1 / 2) with hle | hge
    · rw [max_eq_right hle, max_eq_left (by linarith : 2 * s ≤ 1)]
      ring
    · rw [max_eq_left hge, max_eq_right (by linarith : 1 ≤ 2 * s)]
      ring
  have hs_le_s' : s ≤ s' := le_max_left _ _
  have hlimsup_le :
      Filter.limsup
          (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ β : ℝ) : EReal))
          atTop < (1 : EReal) := by
    have hev_le : ∀ᶠ τ : ℝ≥0 in atTop,
        ((|incrAutocorr X P τ| / (τ : ℝ) ^ β : ℝ) : EReal) ≤
          ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal) := by
      filter_upwards [Ici_mem_atTop (1 : ℝ≥0)] with τ hτ
      rw [EReal.coe_le_coe_iff]
      have hτ1 : (1 : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hτ
      have hτ_pos : 0 < (τ : ℝ) := zero_lt_one.trans_le hτ1
      have hrpow_le : (τ : ℝ) ^ (2 * s - 2) ≤ (τ : ℝ) ^ β :=
        Real.rpow_le_rpow_of_exponent_le hτ1 (by dsimp [β]; linarith)
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        (Real.rpow_pos_of_pos hτ_pos _) hrpow_le
    have h01 : (0 : EReal) < (1 : EReal) := EReal.coe_lt_coe_iff.mpr zero_lt_one
    exact (Filter.limsup_le_limsup hev_le).trans_lt (hs.trans_lt h01)
  have hev_lt : ∀ᶠ τ : ℝ≥0 in atTop, |incrAutocorr X P τ| / (τ : ℝ) ^ β < 1 := by
    filter_upwards [eventually_lt_of_limsup_lt hlimsup_le] with τ hτ
    exact EReal.coe_lt_coe_iff.mp hτ
  obtain ⟨τ₀, hτ₀_one, hτ₀_bound⟩ := exists_nat_cutoff_of_eventually_nnreal hev_lt
  let E : ℝ := 1 + 2 * ∑ k ∈ Finset.Ico 1 τ₀, |incrAutocorr X P (k : ℝ≥0)|
  have hE_pos : 0 < E := prefix_autocorr_slope_pos X P τ₀
  obtain ⟨τ₁, hτ₁_gt, hτ₁⟩ := exists_linear_lt_weighted_rpow_sum hβ τ₀ hE_pos
  have hvar1_pos : 0 < Var[X 1; P] := hvar 1 zero_lt_one
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β
  have hupp_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.log (3 * Var[X 1; P]) / Real.log (n : ℝ) + Real.log (S n) / Real.log (n : ℝ))
        atTop (𝓝 (max 1 (2 * s))) := by
    rw [← hβ_add, ← zero_add (β + 2)]
    exact (tendsto_const_div_log_natCast _).add (tendsto_log_weighted_rpow_sum_div_log hβ τ₀)
  have hupp_ereal :
      Tendsto
        (fun n : ℕ ↦
          ((Real.log (3 * Var[X 1; P]) / Real.log (n : ℝ) +
            Real.log (S n) / Real.log (n : ℝ) : ℝ) : EReal))
        atTop (𝓝 ((max 1 (2 * s) : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp hupp_lim
  rw [← hupp_ereal.limsup_eq]
  refine Filter.limsup_le_limsup ?_
  filter_upwards [Ici_mem_atTop (max τ₁ 3)] with n hn
  rw [Set.mem_Ici] at hn
  rw [EReal.coe_le_coe_iff]
  have hn_τ₁ : τ₁ ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  have hn_τ₀ : τ₀ ≤ n := hτ₁_gt.le.trans hn_τ₁
  have hn_gt_one : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt_one
  have hn_pos_nn : (0 : ℝ≥0) < (n : ℝ≥0) := by exact_mod_cast (by omega : 0 < n)
  have hvarn_pos : 0 < Var[X (n : ℝ≥0); P] := hvar (n : ℝ≥0) hn_pos_nn
  have hEn_lt_S : E * (n : ℝ) < S n := hτ₁ n hn_τ₁
  have hS_pos : 0 < S n := (mul_pos hE_pos (by positivity : 0 < (n : ℝ))).trans hEn_lt_S
  have htail_le :
      ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤ S n := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk_ge : τ₀ ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (hτ₀_one.trans hk_ge)
    have hrpow_pos : 0 < (k : ℝ) ^ β := Real.rpow_pos_of_pos hk_pos _
    have hc_le : incrAutocorr X P (k : ℝ≥0) ≤ (k : ℝ) ^ β := by
      have habs : |incrAutocorr X P (k : ℝ≥0)| ≤ (k : ℝ) ^ β := by
        have hdiv := (hτ₀_bound k hk_ge).le
        simpa only [NNReal.coe_natCast, one_mul] using (div_le_iff₀ hrpow_pos).mp hdiv
      exact (le_abs_self _).trans habs
    exact mul_le_mul_of_nonneg_left hc_le (sub_nonneg.mpr (Nat.cast_le.mpr hk_lt.le))
  have hvar_le : Var[X (n : ℝ≥0); P] ≤ (3 * Var[X 1; P]) * S n := by
    rw [variance_natCast_eq_mul_sum_incrAutocorr hgp hX0 hstat n,
      ← Finset.sum_Ico_consecutive _ hτ₀_one hn_τ₀, mul_add (2 : ℝ), ← add_assoc]
    have hpref := prefix_weighted_autocorr_le_linear X P hn_τ₀
    have hquad_le :
        (n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) +
            2 * ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤
          3 * S n := by
      linarith
    calc
      Var[X 1; P] * ((n : ℝ) +
          2 * ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) +
          2 * ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0))
          ≤ Var[X 1; P] * (3 * S n) := mul_le_mul_of_nonneg_left hquad_le hvar1_pos.le
      _ = (3 * Var[X 1; P]) * S n := by ring
  have hlog_le : Real.log (Var[X (n : ℝ≥0); P]) ≤
      Real.log (3 * Var[X 1; P]) + Real.log (S n) := by
    rw [← Real.log_mul (by positivity : (3 * Var[X 1; P]) ≠ 0) hS_pos.ne']
    exact Real.log_le_log hvarn_pos hvar_le
  calc
    Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ)
        ≤ (Real.log (3 * Var[X 1; P]) + Real.log (S n)) / Real.log (n : ℝ) :=
          div_le_div_of_nonneg_right hlog_le hln_pos.le
    _ = Real.log (3 * Var[X 1; P]) / Real.log (n : ℝ) +
          Real.log (S n) / Real.log (n : ℝ) := add_div _ _ _

/-- **Variance logarithmic growth bound in `EReal`**: for a Gaussian process `X` with `X 0 =ᵐ[P] 0`,
covariance-stationary unit increments, and strictly positive variance at positive times,
`limsup_{n → ∞} log(Var[X n; P]) / log n ≤ max 1 (2 * upperHurstExp X P)` in `EReal`. -/
theorem ereal_limsup_log_variance_div_log_le
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P]) :
    Filter.limsup
        (fun n : ℕ ↦ ((Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ) : ℝ) : EReal))
        atTop ≤
      max (1 : EReal) (2 * upperHurstExp X P) := by
  let A : Set ℝ := {s : ℝ | Filter.limsup
    (fun τ : ℝ≥0 ↦ ((|incrAutocorr X P τ| / (τ : ℝ) ^ (2 * s - 2) : ℝ) : EReal)) atTop = 0}
  have hA_bound : ∀ s ∈ A,
      Filter.limsup
          (fun n : ℕ ↦ ((Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ) : ℝ) : EReal))
          atTop ≤
        ((max 1 (2 * s) : ℝ) : EReal) :=
    fun s hs ↦ ereal_limsup_log_variance_div_log_le_of_limsup_eq_zero hgp hX0 hstat hvar hs
  generalize hu : upperHurstExp X P = u
  induction u using EReal.rec with
  | bot =>
    have hnot_nonneg : ¬ ∀ s ∈ A, (0 : ℝ) ≤ s := by
      intro hall
      have h0_le : (0 : EReal) ≤ upperHurstExp X P := by
        rw [upperHurstExp_def]
        refine le_sInf fun x hx ↦ ?_
        obtain ⟨s, hs, rfl⟩ := (Set.mem_image _ _ _).mp hx
        exact EReal.coe_nonneg.mpr (hall s hs)
      rw [hu] at h0_le
      exact not_le_of_gt (EReal.bot_lt_coe 0) h0_le
    push Not at hnot_nonneg
    obtain ⟨s, hs, hs_neg⟩ := hnot_nonneg
    have hmax_one : max (1 : ℝ) (2 * s) = 1 := max_eq_left (by linarith)
    have h2bot : (2 : EReal) * ⊥ = ⊥ := EReal.mul_bot_of_pos (by norm_num)
    rw [h2bot, max_eq_left bot_le]
    exact (hA_bound s hs).trans_eq (by rw [hmax_one, EReal.coe_one])
  | coe H =>
    rw [ereal_max_one_two_mul_coe H]
    have hfor_eps : ∀ ε : ℝ, 0 < ε →
        Filter.limsup
            (fun n : ℕ ↦ ((Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ) : ℝ) : EReal))
            atTop ≤
          ((max 1 (2 * (H + ε)) : ℝ) : EReal) := fun ε hε ↦ by
      have hlt : sInf ((fun s : ℝ ↦ (s : EReal)) '' A) < ((H + ε : ℝ) : EReal) := by
        rw [← upperHurstExp_def, hu]
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      obtain ⟨x, hx, hx_lt⟩ := sInf_lt_iff.mp hlt
      obtain ⟨s, hs, rfl⟩ := (Set.mem_image _ _ _).mp hx
      have hs_real : s < H + ε := EReal.coe_lt_coe_iff.mp hx_lt
      exact (hA_bound s hs).trans
        (EReal.coe_le_coe_iff.mpr (max_le_max_left 1 (by linarith)))
    by_contra! hgt
    generalize hL :
        Filter.limsup
          (fun n : ℕ ↦ ((Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ) : ℝ) : EReal))
          atTop = L at hgt
    induction L using EReal.rec with
    | bot => exact not_lt_bot hgt
    | coe r =>
      have hr : max 1 (2 * H) < r := EReal.coe_lt_coe_iff.mp hgt
      have hε_pos : 0 < (r - max 1 (2 * H)) / 4 := by linarith
      have hle := hfor_eps ((r - max 1 (2 * H)) / 4) hε_pos
      rw [hL] at hle
      have hr_le : r ≤ max 1 (2 * (H + (r - max 1 (2 * H)) / 4)) :=
        EReal.coe_le_coe_iff.mp hle
      have h1 : 1 < r := (le_max_left 1 (2 * H)).trans_lt hr
      have hmax_lt : max 1 (2 * (H + (r - max 1 (2 * H)) / 4)) < r :=
        max_lt h1 (by linarith [le_max_right (1 : ℝ) (2 * H)])
      linarith
    | top =>
      have hle := hfor_eps 1 zero_lt_one
      rw [hL] at hle
      exact absurd hle (not_le_of_gt (EReal.coe_lt_top _))
  | top =>
    have h2top : (2 : EReal) * ⊤ = ⊤ := EReal.mul_top_of_pos (by norm_num)
    rw [h2top, max_eq_right le_top]
    exact le_top

/-- **Real-valued variance logarithmic growth bound**: when `upperHurstExp X P = H` for a finite
`H : ℝ`, `limsup_{n → ∞} log(Var[X n; P]) / log n ≤ max 1 (2 * H)` in `ℝ`. -/
theorem limsup_log_variance_div_log_le
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : upperHurstExp X P = (H : EReal)) :
    Filter.limsup
        (fun n : ℕ ↦ Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ))
        atTop ≤
      max 1 (2 * H) := by
  let f : ℕ → ℝ := fun n ↦ Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ)
  have hereal := ereal_limsup_log_variance_div_log_le hgp hX0 hstat hvar
  rw [hH, ereal_max_one_two_mul_coe H] at hereal
  have hev_mem : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, f n ≤ max 1 (2 * H) + ε := fun ε hε ↦ by
    have hlt : Filter.limsup (fun n : ℕ ↦ (f n : EReal)) atTop <
        ((max 1 (2 * H) + ε : ℝ) : EReal) :=
      hereal.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
    filter_upwards [eventually_lt_of_limsup_lt hlt] with n hn
    exact (EReal.coe_lt_coe_iff.mp hn).le
  by_cases hbdd : BddBelow {a : ℝ | ∀ᶠ n : ℕ in atTop, f n ≤ a}
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    exact Filter.limsup_le_of_le hbdd (hev_mem ε hε)
  · have hzero : Filter.limsup f atTop = 0 := by
      change sInf {a : ℝ | ∀ᶠ x in Filter.map f atTop, x ≤ a} = 0
      exact Real.sInf_of_not_bddBelow hbdd
    change Filter.limsup f atTop ≤ max 1 (2 * H)
    rw [hzero]
    exact zero_le_one.trans (le_max_left 1 (2 * H))

private lemma tendsto_log_variance_div_log_of_pos_tendsto
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H C : ℝ} (hH : 1 / 2 ≤ H) (hC : 0 < C)
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ))
      atTop (𝓝 (2 * H)) := by
  let β : ℝ := 2 * H - 2
  have hβ : -1 ≤ β := by dsimp [β]; linarith
  have hev_c : ∀ᶠ τ : ℝ≥0 in atTop,
      C / 2 ≤ incrAutocorr X P τ / (τ : ℝ) ^ β ∧
        incrAutocorr X P τ / (τ : ℝ) ^ β ≤ 2 * C := by
    filter_upwards [hc.eventually (Ioo_mem_nhds (half_lt_self hC) (lt_two_mul_self hC))]
      with τ ⟨h1, h2⟩
    exact ⟨h1.le, h2.le⟩
  obtain ⟨τ₀, hτ₀_one, hτ₀_bound⟩ := exists_nat_cutoff_of_eventually_nnreal hev_c
  let E : ℝ := 1 + 2 * ∑ k ∈ Finset.Ico 1 τ₀, |incrAutocorr X P (k : ℝ≥0)|
  have hE_pos : 0 < E := prefix_autocorr_slope_pos X P τ₀
  obtain ⟨τ₁, hτ₁_gt, hτ₁⟩ :=
    exists_linear_lt_weighted_rpow_sum hβ τ₀ (div_pos (mul_pos two_pos hE_pos) hC)
  have hvar1_pos : 0 < Var[X 1; P] := hvar 1 zero_lt_one
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * (k : ℝ) ^ β
  have hEn_lt : ∀ {n : ℕ}, τ₁ ≤ n → E * (n : ℝ) < (C / 2) * S n := fun {n} hn_τ₁ ↦ by
    have hmul := mul_lt_mul_of_pos_left (hτ₁ n hn_τ₁) (half_pos hC)
    have hsimp : (C / 2) * (2 * E / C * (n : ℝ)) = E * (n : ℝ) := by field_simp [hC.ne']
    rwa [hsimp] at hmul
  have hS_lim : Tendsto (fun n : ℕ ↦ Real.log (S n) / Real.log (n : ℝ)) atTop (𝓝 (2 * H)) := by
    simpa only [show β + 2 = 2 * H by dsimp [β]; ring] using
      tendsto_log_weighted_rpow_sum_div_log hβ τ₀
  have hlow_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.log (Var[X 1; P] * (C / 2)) / Real.log (n : ℝ) +
            Real.log (S n) / Real.log (n : ℝ))
        atTop (𝓝 (2 * H)) := by
    simpa only [zero_add] using (tendsto_const_div_log_natCast _).add hS_lim
  have hupp_lim :
      Tendsto
        (fun n : ℕ ↦
          Real.log (Var[X 1; P] * (9 * C / 2)) / Real.log (n : ℝ) +
            Real.log (S n) / Real.log (n : ℝ))
        atTop (𝓝 (2 * H)) := by
    simpa only [zero_add] using (tendsto_const_div_log_natCast _).add hS_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · filter_upwards [Ici_mem_atTop (max τ₁ 3)] with n hn
    rw [Set.mem_Ici] at hn
    have hn_τ₁ : τ₁ ≤ n := (le_max_left _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
    have hn_τ₀ : τ₀ ≤ n := hτ₁_gt.le.trans hn_τ₁
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hEn := hEn_lt hn_τ₁
    have hS_pos : 0 < S n :=
      pos_of_mul_pos_right ((mul_pos hE_pos (by positivity : 0 < (n : ℝ))).trans hEn)
        (half_pos hC).le
    have htail_ge :
        (C / 2) * S n ≤
          ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ge : τ₀ ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
      have hrpow_pos : 0 < (k : ℝ) ^ β :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hτ₀_one.trans hk_ge)) _
      have hc_ge : (C / 2) * (k : ℝ) ^ β ≤ incrAutocorr X P (k : ℝ≥0) := by
        simpa only [NNReal.coe_natCast] using (le_div_iff₀ hrpow_pos).mp (hτ₀_bound k hk_ge).1
      calc
        (C / 2) * (((n : ℝ) - k) * (k : ℝ) ^ β)
            = ((n : ℝ) - k) * ((C / 2) * (k : ℝ) ^ β) := by ring
        _ ≤ ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) :=
              mul_le_mul_of_nonneg_left hc_ge (sub_nonneg.mpr (Nat.cast_le.mpr hk_lt.le))
    have hvar_ge : (Var[X 1; P] * (C / 2)) * S n ≤ Var[X (n : ℝ≥0); P] := by
      rw [variance_natCast_eq_mul_sum_incrAutocorr hgp hX0 hstat n,
        ← Finset.sum_Ico_consecutive _ hτ₀_one hn_τ₀, mul_add (2 : ℝ), ← add_assoc]
      have hpref := neg_linear_le_prefix_weighted_autocorr X P hn_τ₀
      have hquad_ge :
          (C / 2) * S n ≤
            (n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) +
              2 * ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) := by
        linarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hquad_ge hvar1_pos.le
    have hcoef_pos : 0 < Var[X 1; P] * (C / 2) := mul_pos hvar1_pos (half_pos hC)
    have hlog_ge :
        Real.log (Var[X 1; P] * (C / 2)) + Real.log (S n) ≤ Real.log (Var[X (n : ℝ≥0); P]) := by
      rw [← Real.log_mul hcoef_pos.ne' hS_pos.ne']
      exact Real.log_le_log (mul_pos hcoef_pos hS_pos) hvar_ge
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_ge hln_pos.le
  · filter_upwards [Ici_mem_atTop (max τ₁ 3)] with n hn
    rw [Set.mem_Ici] at hn
    have hn_τ₁ : τ₁ ≤ n := (le_max_left _ _).trans hn
    have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
    have hn_τ₀ : τ₀ ≤ n := hτ₁_gt.le.trans hn_τ₁
    have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hvarn_pos : 0 < Var[X (n : ℝ≥0); P] :=
      hvar (n : ℝ≥0) (by exact_mod_cast (by omega : 0 < n))
    have hEn := hEn_lt hn_τ₁
    have hS_pos : 0 < S n :=
      pos_of_mul_pos_right ((mul_pos hE_pos (by positivity : 0 < (n : ℝ))).trans hEn)
        (half_pos hC).le
    have htail_le :
        ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤ (2 * C) * S n := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_ge : τ₀ ≤ k := (Finset.mem_Ico.mp hk).1
      have hk_lt : k < n := (Finset.mem_Ico.mp hk).2
      have hrpow_pos : 0 < (k : ℝ) ^ β :=
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hτ₀_one.trans hk_ge)) _
      have hc_le : incrAutocorr X P (k : ℝ≥0) ≤ (2 * C) * (k : ℝ) ^ β := by
        simpa only [NNReal.coe_natCast] using (div_le_iff₀ hrpow_pos).mp (hτ₀_bound k hk_ge).2
      calc
        ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0)
            ≤ ((n : ℝ) - k) * ((2 * C) * (k : ℝ) ^ β) :=
              mul_le_mul_of_nonneg_left hc_le (sub_nonneg.mpr (Nat.cast_le.mpr hk_lt.le))
        _ = (2 * C) * (((n : ℝ) - k) * (k : ℝ) ^ β) := by ring
    have hvar_le : Var[X (n : ℝ≥0); P] ≤ (Var[X 1; P] * (9 * C / 2)) * S n := by
      rw [variance_natCast_eq_mul_sum_incrAutocorr hgp hX0 hstat n,
        ← Finset.sum_Ico_consecutive _ hτ₀_one hn_τ₀, mul_add (2 : ℝ), ← add_assoc]
      have hpref := prefix_weighted_autocorr_le_linear X P hn_τ₀
      have hquad_le :
          (n : ℝ) + 2 * ∑ k ∈ Finset.Ico 1 τ₀, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) +
              2 * ∑ k ∈ Finset.Ico τ₀ n, ((n : ℝ) - k) * incrAutocorr X P (k : ℝ≥0) ≤
            (9 * C / 2) * S n := by
        linarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hquad_le hvar1_pos.le
    have hcoef_pos : 0 < Var[X 1; P] * (9 * C / 2) := by positivity
    have hlog_le :
        Real.log (Var[X (n : ℝ≥0); P]) ≤ Real.log (Var[X 1; P] * (9 * C / 2)) + Real.log (S n) := by
      rw [← Real.log_mul hcoef_pos.ne' hS_pos.ne']
      exact Real.log_le_log hvarn_pos hvar_le
    rw [← add_div]
    exact div_le_div_of_nonneg_right hlog_le hln_pos.le

/-- **Exact logarithmic variance scaling and classical Hurst exponent**: for a Gaussian process `X`
with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, and strictly positive variance at
positive times, if `1 / 2 ≤ H`, `0 < C`, and `incrAutocorr X P τ / τ ^ (2 * H - 2) → C`, then `X`
has classical Hurst exponent `H` and `log(Var[X n; P]) / log n → 2 * H` as `n → ∞`. -/
theorem hasHurstExponent_and_tendsto_log_variance_div_log
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H C : ℝ} (hH : 1 / 2 ≤ H) (hC : 0 < C)
    (hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    HasHurstExponent X P H ∧
      Tendsto (fun n : ℕ ↦ Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ))
        atTop (𝓝 (2 * H)) :=
  ⟨hasHurstExponent_of_tendsto_incrAutocorr_div_rpow hc hC.ne',
    tendsto_log_variance_div_log_of_pos_tendsto hgp hX0 hstat hvar hH hC hc⟩

/-- For a Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, strictly
positive variance at positive times, `1 / 2 ≤ H`, and nonzero power-law autocorrelation scaling
`∃ C ≠ 0, incrAutocorr X P τ / τ ^ (2 * H - 2) → C`, one has
`log(Var[X n; P]) / log n → 2 * H` as `n → ∞`. -/
theorem tendsto_log_variance_div_log_of_tendsto_incrAutocorr_div_rpow
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : 1 / 2 ≤ H)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ ↦ Real.log (Var[X (n : ℝ≥0); P]) / Real.log (n : ℝ))
      atTop (𝓝 (2 * H)) := by
  obtain ⟨C, hC, hc⟩ := ha5
  exact (hasHurstExponent_and_tendsto_log_variance_div_log hgp hX0 hstat hvar hH
    (pos_of_tendsto_incrAutocorr_div_rpow hgp hX0 hstat hvar hH hC hc) hc).2

end VarianceAsymptotics

/-! ### Asymptotic bounds and convergence of delay-dependent Hurst exponents -/

section HurstDelayAsymptotics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Cesàro convergence of dyadic delay-dependent Hurst exponents: under the centered Gaussian
stationary-increment hypotheses, `1 / 2 ≤ H`, and nonzero power-law autocorrelation scaling,
`(1 / n) * ∑ i ∈ Finset.range n, hurstDelay X P (2 ^ i) → H` as `n → ∞`. -/
theorem tendsto_cesaro_dyadic_hurstDelay
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : 1 / 2 ≤ H)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    Tendsto
      (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, hurstDelay X P (2 ^ i))
      atTop (𝓝 H) := by
  have hvar_lim :=
    tendsto_log_variance_div_log_of_tendsto_incrAutocorr_div_rpow hgp hX0 hstat hvar hH ha5
  have hpow_atTop : Tendsto (fun n : ℕ ↦ (2 ^ n : ℕ)) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < (2 : ℕ))
  have hdyad_log :
      Tendsto
        (fun n : ℕ ↦ Real.log (Var[X (2 ^ n : ℝ≥0); P]) / Real.log ((2 ^ n : ℕ) : ℝ))
        atTop (𝓝 (2 * H)) := by
    refine (hvar_lim.comp hpow_atTop).congr fun n ↦ ?_
    simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
  have hdyad_logb :
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb 2 (Var[X (2 ^ n : ℝ≥0); P]))
        atTop (𝓝 (2 * H)) := by
    refine hdyad_log.congr' ?_
    filter_upwards [Ici_mem_atTop 1] with n hn
    rw [Set.mem_Ici] at hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hln2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.logb]
    field_simp [hn_ne, hln2_ne]
  have hsub_var1 :
      Tendsto
        (fun n : ℕ ↦
          (1 / 2 : ℝ) *
            ((1 / (n : ℝ)) *
              (Real.logb 2 (Var[X (2 ^ n : ℝ≥0); P]) - Real.logb 2 (Var[X 1; P]))))
        atTop (𝓝 H) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * Real.logb 2 (Var[X 1; P])) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div, zero_mul] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul tendsto_const_nhds
    have hdiff_raw := hdyad_logb.sub h0
    rw [sub_zero] at hdiff_raw
    have hdiff :
        Tendsto
          (fun n : ℕ ↦
            (1 / (n : ℝ)) * (Real.logb 2 (Var[X (2 ^ n : ℝ≥0); P]) - Real.logb 2 (Var[X 1; P])))
          atTop (𝓝 (2 * H)) :=
      hdiff_raw.congr fun n ↦ by ring
    have hmul := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hdiff
    rwa [show (1 / 2 : ℝ) * (2 * H) = H by ring] at hmul
  refine hsub_var1.congr fun n ↦ ?_
  have hterm : ∀ i : ℕ,
      hurstDelay X P (2 ^ i) =
        (1 / 2 : ℝ) *
          (Real.logb 2 (Var[X (2 ^ (i + 1) : ℝ≥0); P]) -
            Real.logb 2 (Var[X (2 ^ i : ℝ≥0); P])) := fun i ↦ by
    have hτ_pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ i := pow_pos two_pos i
    have hcast : ((2 ^ i : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ i := by simp
    have heq_var : Var[X (2 ^ i : ℝ≥0); P] = Var[X (2 * (2 ^ i : ℝ≥0)) - X (2 ^ i : ℝ≥0); P] := by
      rw [← hcast]
      exact variance_natCast_eq_variance_two_mul_sub hgp hX0 hstat (2 ^ i)
    rw [hurstDelay_eq_half_logb_variance_ratio_of_pos_variance hgp hX0 hmean hvar hτ_pos heq_var,
      show (2 : ℝ≥0) * (2 : ℝ≥0) ^ i = (2 : ℝ≥0) ^ (i + 1) by rw [pow_succ'],
      Real.logb_div (hvar _ (pow_pos two_pos (i + 1))).ne' (hvar _ hτ_pos).ne']
  have htel :
      ∑ i ∈ Finset.range n, hurstDelay X P (2 ^ i) =
        (1 / 2 : ℝ) *
          (Real.logb 2 (Var[X (2 ^ n : ℝ≥0); P]) - Real.logb 2 (Var[X 1; P])) := by
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_range_sub (fun i : ℕ ↦ Real.logb 2 (Var[X (2 ^ i : ℝ≥0); P])) n, pow_zero]
  rw [htel]
  ring

/-- **Dyadic delay-dependent Hurst exponent bounds and limit**: under the centered Gaussian
stationary-increment hypotheses, `1 / 2 ≤ H`, and nonzero power-law autocorrelation scaling,
`liminf_{n → ∞} hurstDelay X P (2 ^ n) ≤ H ≤ limsup_{n → ∞} hurstDelay X P (2 ^ n)` in `EReal`,
and if `hurstDelay X P (2 ^ n)` converges to `L`, then `L = H`. -/
theorem dyadic_hurstDelay_bounds_and_limit
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : 1 / 2 ≤ H)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    Filter.liminf (fun n : ℕ ↦ (hurstDelay X P (2 ^ n) : EReal)) atTop ≤ (H : EReal) ∧
      (H : EReal) ≤ Filter.limsup (fun n : ℕ ↦ (hurstDelay X P (2 ^ n) : EReal)) atTop ∧
      ∀ L : ℝ, Tendsto (fun n : ℕ ↦ hurstDelay X P (2 ^ n)) atTop (𝓝 L) → L = H := by
  have hces := tendsto_cesaro_dyadic_hurstDelay hgp hX0 hmean hstat hvar hH ha5
  obtain ⟨hliminf, hlimsup⟩ := ereal_liminf_le_and_le_limsup_of_tendsto_cesaro hces
  exact ⟨hliminf, hlimsup, fun L hL ↦ eq_of_tendsto_and_tendsto_cesaro hL hces⟩

/-- **Asymptotic relation between scale-dependent Hurst exponents and the classical Hurst
exponent**: for a zero-mean Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit
increments, strictly positive variance at positive times, `1 / 2 ≤ H`, and nonzero power-law
autocorrelation scaling `∃ C ≠ 0, incrAutocorr X P τ / τ ^ (2 * H - 2) → C`, `X` has classical
Hurst exponent `H`, `liminf_{τ → ∞} hurstDelay X P τ ≤ H ≤ limsup_{τ → ∞} hurstDelay X P τ` in
`EReal`, and any limit of `hurstDelay X P τ` as `τ → ∞` equals `H`. -/
theorem hurstExponent_and_hurstDelay_bounds
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : 1 / 2 ≤ H)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    HasHurstExponent X P H ∧
      Filter.liminf (fun τ : ℝ≥0 ↦ (hurstDelay X P τ : EReal)) atTop ≤ (H : EReal) ∧
      (H : EReal) ≤ Filter.limsup (fun τ : ℝ≥0 ↦ (hurstDelay X P τ : EReal)) atTop ∧
      ∀ L : ℝ, Tendsto (hurstDelay X P) atTop (𝓝 L) → L = H := by
  obtain ⟨C, hC, hc⟩ := ha5
  have hHurst := hasHurstExponent_of_tendsto_incrAutocorr_div_rpow hc hC
  obtain ⟨hd_inf, hd_sup, hd_lim⟩ :=
    dyadic_hurstDelay_bounds_and_limit hgp hX0 hmean hstat hvar hH ⟨C, hC, hc⟩
  refine ⟨hHurst, ?_, ?_, ?_⟩
  · exact (ereal_liminf_nnreal_le_dyadic (hurstDelay X P)).trans hd_inf
  · exact hd_sup.trans (ereal_limsup_dyadic_le_nnreal (hurstDelay X P))
  · intro L hL
    have hpow : Tendsto (fun n : ℕ ↦ (2 : ℝ≥0) ^ n) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    exact hd_lim L (hL.comp hpow)

/-- Real-valued upper limit bound `H ≤ Filter.limsup (hurstDelay X P) atTop` under the centered
Gaussian stationary-increment hypotheses, `1 / 2 ≤ H`, and nonzero power-law autocorrelation
scaling. -/
theorem le_limsup_hurstDelay
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : 1 / 2 ≤ H)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    H ≤ Filter.limsup (hurstDelay X P) atTop := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hsup := (hurstExponent_and_hurstDelay_bounds hgp hX0 hmean hstat hvar hH ha5).2.2.1
  refine le_limsup_of_le_ereal_limsup hsup ⟨1, .of_forall fun τ ↦ ?_⟩
  exact hurstDelay_le_one X P (hgp.aemeasurable 0) (hgp.aemeasurable τ) (hgp.aemeasurable (2 * τ))

/-- Real-valued lower limit bound `Filter.liminf (hurstDelay X P) atTop ≤ H` when `hurstDelay X P`
is eventually bounded below by a real constant. -/
theorem liminf_hurstDelay_le
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : 1 / 2 ≤ H)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hbdd : ∃ m : ℝ, ∀ᶠ τ : ℝ≥0 in atTop, m ≤ hurstDelay X P τ) :
    Filter.liminf (hurstDelay X P) atTop ≤ H :=
  liminf_le_of_ereal_liminf_le
    (hurstExponent_and_hurstDelay_bounds hgp hX0 hmean hstat hvar hH ha5).2.1 hbdd

end HurstDelayAsymptotics

end Papers.arxiv_2111_08661
