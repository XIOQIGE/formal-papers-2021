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

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_08661.HurstAsymptotics
public import Papers.arxiv_2111_08661.RoughnessEstimation

import PaperLib.Probability.CentralLimitTheorem.GaussianChaosArcones
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Moments.Covariance

/-!
# Asymptotic Normality and Dyadic Estimation of Change-Probability and Hurst Estimators

Formalization in Lean of the unconditional asymptotic normality results and Theorem 1 dyadic
estimation statements from Section 2.4 of Gutjahr, Hale, Keller, Blum, and Winter
(`arXiv:2111.08661v1`, lines 421–433):

1. **Integer-delay nondegeneracy and interior change probability** (under standard Lean axioms):
   under `(A1)` (`X 0 =ᵐ[P] 0`), `(A2)` (zero-mean Gaussian process), `(A3)` (shift-invariant unit
   increment covariances), `0 < Var[X 1; P]`, and `incrAutocorr X P m → 0`, every positive integer
   delay `k ≥ 1` automatically satisfies `0 < Var[X k; P]` and `changeProb X P k ∈ Set.Ioo 0 1`.
   Consequently, strong consistency of `\widehat{H}^{(N)}(k)` holds without an extra interiority
   assumption, and in the setting of Theorem 1 `\widehat{H}^{(N)}(2^n)` estimates `H` at large
   dyadic scales `2^n` and sample horizons `N`.
2. **Asymptotic normality of `\widehat{p}^{(N)}(k)` and `\widehat{H}^{(N)}(k)`**: applying the
   multivariate Gaussian chaos central limit theorem of Arcones (1994, *Ann. Probab.* 22(4),
   Theorem 4; `ProbabilityTheory.arcones_gaussian_even_vector_clt`) to the `2`-dimensional
   stationary Gaussian increment sequence `(X_{n + k} - X_n, X_{n + 2k} - X_{n + k})` (following
   Sinn and Keller 2011) together with Slutsky's theorem (`PolyaSlutsky`) and the stochastic delta
   method (`MultivariateDelta`), both `√N * (changeProbEst X N k - changeProb X P k)` and
   `√N * (hurstDelayEst X N k - hurstDelay X P k)` converge in distribution to centered Gaussian
   laws whenever `incrAutocorr` is square-summable — in particular under the repaired polynomial
   decay condition `∃ β > 1 / 2, |c(τ)| * τ ^ β → 0` (`\label{eq:betacond}`) and for fractional
   Brownian motion with `0 < H < 3 / 4`.

## Main declarations

- **Asymptotic variance definitions**:
  `changeProbAsympVar`, `changeProbAsympVar_def`, `changeProbAsympVar_apply`,
  `hurstDelayAsympVar`, `hurstDelayAsympVar_def`, `hurstDelayAsympVar_apply`.
- **Integer-delay nondegeneracy, interiority, and dyadic estimation** (standard Lean axioms):
  `variance_natCast_pos_of_tendsto_incrAutocorr_zero`,
  `changeProb_natCast_mem_Ioo_of_tendsto_incrAutocorr_zero`,
  `ae_tendsto_hurstDelayEst_of_pos_variance_one`,
  `ae_tendsto_cesaro_hurstDelayEst_dyadic`,
  `eventually_ae_eventually_abs_hurstDelayEst_dyadic_sub_lt`,
  `exists_gaussianProcess_lem3_neg_limit_counterexample`.
- **Unconditional `√N`-asymptotic normality**:
  `summable_abs_cov_changeIndicatorAt_and_nonneg_changeProbAsympVar`,
  `hurstDelayAsympVar_nonneg_of_summable_sq_incrAutocorr`,
  `tendstoInDistribution_changeProbEst_of_summable_sq_incrAutocorr`,
  `tendstoInDistribution_changeProbEst`,
  `tendstoInDistribution_hurstDelayEst_of_summable_sq_incrAutocorr`,
  `tendstoInDistribution_hurstDelayEst`,
  `tendstoInDistribution_changeProbEst_of_isFractionalBrownianMotion`,
  `tendstoInDistribution_hurstDelayEst_of_isFractionalBrownianMotion`.

## Source correspondence

- `arxiv_2021-10-29.tex` (`arXiv:2111.08661v1`), Section 2.4
  (`Estimating roughness`, lines 421–433):
  - Non-degenerate stationary Gaussian increments & consistency of `\widehat{H}^{(N)}(k)` (lines
    421–424, 430): `variance_natCast_pos_of_tendsto_incrAutocorr_zero`,
    `changeProb_natCast_mem_Ioo_of_tendsto_incrAutocorr_zero`,
    `ae_tendsto_hurstDelayEst_of_pos_variance_one`.
  - Asymptotic normality of `\widehat{p}^{(N)}(\tau)` under `\label{eq:betacond}` and `(A5)` /
    fBm for `0 < H < 3 / 4` (lines 424–429, citing Sinn & Keller 2011 and Arcones 1994):
    `tendstoInDistribution_changeProbEst`,
    `tendstoInDistribution_changeProbEst_of_summable_sq_incrAutocorr`,
    `tendstoInDistribution_changeProbEst_of_isFractionalBrownianMotion`.
  - Asymptotic normality of `\widehat{H}^{(N)}(\tau)` via the delta method (lines 430–431):
    `tendstoInDistribution_hurstDelayEst`,
    `tendstoInDistribution_hurstDelayEst_of_summable_sq_incrAutocorr`,
    `tendstoInDistribution_hurstDelayEst_of_isFractionalBrownianMotion`.
  - Dyadic estimation `\widehat{H}^{(N)}(2^n)` in the situation of Theorem 1 (line 432):
    `ae_tendsto_cesaro_hurstDelayEst_dyadic`,
    `eventually_ae_eventually_abs_hurstDelayEst_dyadic_sub_lt`.

## Formalization Notes

- **Decay exponent condition (`\label{eq:betacond}`, lines 424–429 of `arXiv:2111.08661v1`)**:
  As documented in `RoughnessEstimation.lean` and `README.md#formalization-notes`, the condition
  printed as
  `β < 0.5` is formalized with the repaired inequality `β > 1 / 2`, which ensures square-summable
  autocorrelations for Arcones's central limit theorem and matches `0 < H < 3 / 4`.
- **Appendix Lemma 3 (`\label{lem:3}`, lines 878–883 of `arXiv:2111.08661v1`)**:
  `exists_gaussianProcess_lem3_neg_limit_counterexample` exhibits a continuous fractional Brownian
  motion at `H = 1 / 4` satisfying `(A1)`–`(A5)` and `HasHurstExponent X P (1 / 4)` whose limit
  constant in `(A5)` is `C = -1 / 8 < 0`, showing `1 / 2 ≤ H` is required for `0 < C`.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2111_08661

/-! ### Asymptotic variance definitions -/

section AsympVarDefs

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Long-run asymptotic variance `σ_p(τ)²` of `√N * (\widehat{p}^{(N)}(τ) - p(τ))`:
`Var(I_0(τ)) + 2 * ∑_{m=0}^∞ Cov(I_{m+1}(τ), I_0(τ))`, where `I_t(τ) = changeIndicatorAt X t τ`. -/
noncomputable def changeProbAsympVar (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) : ℝ :=
  Var[changeIndicatorAt X 0 τ; P] +
    2 * ∑' m : ℕ, cov[changeIndicatorAt X ((m + 1 : ℕ) : ℝ≥0) τ, changeIndicatorAt X 0 τ; P]

/-- Definitional expansion of `changeProbAsympVar`. -/
theorem changeProbAsympVar_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    changeProbAsympVar X P = fun τ : ℝ≥0 ↦
      Var[changeIndicatorAt X 0 τ; P] +
        2 * ∑' m : ℕ, cov[changeIndicatorAt X ((m + 1 : ℕ) : ℝ≥0) τ, changeIndicatorAt X 0 τ; P] :=
  rfl

/-- Pointwise evaluation formula for `changeProbAsympVar`. -/
@[grind =]
theorem changeProbAsympVar_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    changeProbAsympVar X P τ =
      Var[changeIndicatorAt X 0 τ; P] +
        2 * ∑' m : ℕ, cov[changeIndicatorAt X ((m + 1 : ℕ) : ℝ≥0) τ, changeIndicatorAt X 0 τ; P] :=
  rfl

/-- Delta-method asymptotic variance `σ_H(τ)² = (h'(p(τ)))² * σ_p(τ)²` of
`√N * (\widehat{H}^{(N)}(τ) - H(τ))`. -/
noncomputable def hurstDelayAsympVar (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) : ℝ :=
  deriv hurstTransform (changeProb X P τ) ^ 2 * changeProbAsympVar X P τ

/-- Definitional expansion of `hurstDelayAsympVar`. -/
theorem hurstDelayAsympVar_def (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) :
    hurstDelayAsympVar X P = fun τ : ℝ≥0 ↦
      deriv hurstTransform (changeProb X P τ) ^ 2 * changeProbAsympVar X P τ :=
  rfl

/-- Pointwise evaluation formula for `hurstDelayAsympVar`. -/
@[grind =]
theorem hurstDelayAsympVar_apply (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    hurstDelayAsympVar X P τ =
      deriv hurstTransform (changeProb X P τ) ^ 2 * changeProbAsympVar X P τ :=
  rfl

end AsympVarDefs

/-! ### Integer-delay variance positivity, interiority, and dyadic consistency -/

section NondegeneracyAndDyadic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma summable_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Summable (f i)) :
    Summable (fun n ↦ ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    simp_rw [Finset.sum_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ae_forall_finset {ι : Type*} (P : Measure Ω) (s : Finset ι) {p : Ω → ι → Prop}
    (hp : ∀ i ∈ s, ∀ᵐ ω ∂P, p ω i) : ∀ᵐ ω ∂P, ∀ i ∈ s, p ω i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    filter_upwards [hp a (Finset.mem_insert_self a t),
      ih fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)] with ω ha ht i hi
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact ha
    · exact ht i hit

private lemma unit_increment_cov_shift'
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (s a b : ℝ≥0) :
    cov[X (s + a + 1) - X (s + a), X (s + b + 1) - X (s + b); P] =
      cov[X (a + 1) - X a, X (b + 1) - X b; P] := by
  rcases le_total b a with hba | hab
  · have ha : b + (a - b) = a := add_tsub_cancel_of_le hba
    have hsa : (s + b) + (a - b) = s + a := by rw [add_assoc, ha]
    have h := hstat (a - b) (s + b) b
    rwa [hsa, ha] at h
  · have hb : a + (b - a) = b := add_tsub_cancel_of_le hab
    have hsb : (s + a) + (b - a) = s + b := by rw [add_assoc, hb]
    rw [covariance_comm, covariance_comm (X (a + 1) - X a)]
    have h := hstat (b - a) (s + a) a
    rwa [hsb, hb] at h

private lemma natCast_increment_eq_sum_unit'
    (X : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (n : ℕ) :
    X (s + (n : ℝ≥0)) - X s =
      ∑ i ∈ Finset.range n, (X (s + (i : ℝ≥0) + 1) - X (s + (i : ℝ≥0))) := by
  ext ω
  rw [Finset.sum_apply]
  have htel := Finset.sum_range_sub (fun i : ℕ ↦ X (s + (i : ℝ≥0)) ω) n
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, ← add_assoc] at htel
  exact htel.symm

private lemma cov_natCast_increments_shift'
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (s a b : ℝ≥0) (m n : ℕ) :
    cov[X (s + a + (m : ℝ≥0)) - X (s + a), X (s + b + (n : ℝ≥0)) - X (s + b); P] =
      cov[X (a + (m : ℝ≥0)) - X a, X (b + (n : ℝ≥0)) - X b; P] := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hmem : ∀ u : ℝ≥0, MemLp (X (u + 1) - X u) 2 P :=
    fun u ↦ hgp.hasGaussianLaw_sub.memLp_two
  rw [natCast_increment_eq_sum_unit' X (s + a) m,
    natCast_increment_eq_sum_unit' X (s + b) n,
    natCast_increment_eq_sum_unit' X a m,
    natCast_increment_eq_sum_unit' X b n,
    covariance_sum_sum' (fun i _ ↦ hmem _) (fun j _ ↦ hmem _),
    covariance_sum_sum' (fun i _ ↦ hmem _) (fun j _ ↦ hmem _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simpa only [add_assoc] using unit_increment_cov_shift' hstat s (a + i) (b + j)

private lemma var_sub_X0_eq_var
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0) (τ : ℝ≥0) :
    Var[X τ - X 0; P] = Var[X τ; P] := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  refine variance_congr ?_
  filter_upwards [hX0] with ω hω
  simp [hω]

private lemma cov_unitIncrement_eq_var_mul_ac
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P) (hX0 : X 0 =ᵐ[P] 0) (m : ℕ) :
    cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P] =
      Var[X 1; P] * incrAutocorr X P (m : ℝ≥0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hsub1 : X 1 - X 0 =ᵐ[P] X 1 := by
    filter_upwards [hX0] with ω hω; simp [hω]
  rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hsub1, incrAutocorr_apply]
  rcases (variance_nonneg (X 1) P).eq_or_lt with hv0 | hv_pos
  · have hae := ae_eq_integral_of_variance_eq_zero (hgp.hasGaussianLaw_eval 1).memLp_two hv0.symm
    rw [TauCeti.covariance_congr_ae EventuallyEq.rfl hae, covariance_const_right, ← hv0, zero_mul]
  · field_simp [hv_pos.ne']

private lemma tendsto_cov_natCast_increments_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P) (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0))
    (k : ℕ) :
    Tendsto
      (fun r : ℕ ↦ cov[X ((r : ℝ≥0) + (k : ℝ≥0)) - X (r : ℝ≥0), X (k : ℝ≥0) - X 0; P])
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have hmem : ∀ u : ℝ≥0, MemLp (X (u + 1) - X u) 2 P :=
    fun u ↦ hgp.hasGaussianLaw_sub.memLp_two
  have hcov0 : Tendsto (fun m : ℕ ↦ cov[X ((m : ℝ≥0) + 1) - X (m : ℝ≥0), X 1 - X 0; P])
      atTop (𝓝 0) := by
    simpa only [cov_unitIncrement_eq_var_mul_ac hgp hX0, mul_zero] using
      hzero.const_mul Var[X 1; P]
  have hterm : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
      Tendsto (fun r : ℕ ↦
        cov[X ((r : ℝ≥0) + (i : ℝ≥0) + 1) - X ((r : ℝ≥0) + (i : ℝ≥0)),
          X ((j : ℝ≥0) + 1) - X (j : ℝ≥0); P]) atTop (𝓝 0) := by
    intro i _ j hj
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hshift : Tendsto (fun r : ℕ ↦
        cov[X (((r + i - j : ℕ) : ℝ≥0) + 1) - X ((r + i - j : ℕ) : ℝ≥0), X 1 - X 0; P])
        atTop (𝓝 0) := by
      refine hcov0.comp (tendsto_atTop_atTop.mpr fun M ↦ ⟨M + k, fun r hr ↦ ?_⟩)
      omega
    refine hshift.congr' ?_
    filter_upwards [Ici_mem_atTop k] with r hr
    rw [Set.mem_Ici] at hr
    have hle : j ≤ r + i := by omega
    have hstat_eq := hstat ((r + i - j : ℕ) : ℝ≥0) (j : ℝ≥0) 0
    have hcast : (j : ℝ≥0) + ((r + i - j : ℕ) : ℝ≥0) = (r : ℝ≥0) + (i : ℝ≥0) := by
      exact_mod_cast Nat.add_sub_of_le hle
    simpa only [hcast, zero_add] using hstat_eq.symm
  have hsum := tendsto_finset_sum_real (Finset.range k) fun i hi ↦ by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_sum_real (Finset.range k) fun j hj ↦ hterm i hi j hj
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun r ↦ ?_
  have h0k : X (k : ℝ≥0) - X 0 = X (0 + (k : ℝ≥0)) - X 0 := by rw [zero_add]
  conv_rhs =>
    rw [h0k, natCast_increment_eq_sum_unit' X (r : ℝ≥0) k,
      natCast_increment_eq_sum_unit' X 0 k,
      covariance_sum_sum' (fun i _ ↦ hmem _) (fun j _ ↦ hmem _)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [zero_add]

/-- **Positive variance at every positive integer delay**: for a centered Gaussian process `X`
with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, `0 < Var[X 1; P]`, and
`incrAutocorr X P m → 0`, every integer delay `k ≥ 1` satisfies `0 < Var[X k; P]`. -/
theorem variance_natCast_pos_of_tendsto_incrAutocorr_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0))
    {k : ℕ} (hk : 1 ≤ k) :
    0 < Var[X (k : ℝ≥0); P] := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  rcases (variance_nonneg (X (k : ℝ≥0)) P).eq_or_lt with hvk0 | hvk_pos
  · exfalso
    have hvar_sub0 : Var[X (k : ℝ≥0) - X 0; P] = 0 := by
      rw [var_sub_X0_eq_var hgp hX0, ← hvk0]
    have hvar_shift : ∀ n : ℕ, Var[X ((n : ℝ≥0) + (k : ℝ≥0)) - X (n : ℝ≥0); P] = 0 := fun n ↦ by
      rw [← covariance_self hgp.hasGaussianLaw_sub.aemeasurable]
      have h := cov_natCast_increments_shift' hgp hstat (n : ℝ≥0) 0 0 k k
      simp only [add_zero, zero_add] at h
      rw [h, covariance_self hgp.hasGaussianLaw_sub.aemeasurable, hvar_sub0]
    have hae_step : ∀ n : ℕ, X ((n : ℝ≥0) + (k : ℝ≥0)) =ᵐ[P] X (n : ℝ≥0) := fun n ↦ by
      have hm0 : ∫ ω, (X ((n : ℝ≥0) + (k : ℝ≥0)) - X (n : ℝ≥0)) ω ∂P = 0 := by
        change ∫ ω, (X ((n : ℝ≥0) + (k : ℝ≥0)) ω - X (n : ℝ≥0) ω) ∂P = 0
        rw [integral_sub (hgp.hasGaussianLaw_eval _).integrable
          (hgp.hasGaussianLaw_eval _).integrable, hmean _, hmean _, sub_zero]
      have hae := ae_eq_integral_of_variance_eq_zero hgp.hasGaussianLaw_sub.memLp_two (hvar_shift n)
      filter_upwards [hae] with ω hω
      rw [hm0] at hω
      exact sub_eq_zero.mp hω
    let Y : ℕ → Ω → ℝ := fun m ↦ X ((m : ℝ≥0) + 1) - X (m : ℝ≥0)
    have hY_per : ∀ n : ℕ, Y (n + k) =ᵐ[P] Y n := fun n ↦ by
      filter_upwards [hae_step (n + 1), hae_step n] with ω h1 h0
      change X (((n + k : ℕ) : ℝ≥0) + 1) ω - X ((n + k : ℕ) : ℝ≥0) ω =
        X ((n : ℝ≥0) + 1) ω - X (n : ℝ≥0) ω
      have hcast1 : ((n + k : ℕ) : ℝ≥0) + 1 = ((n + 1 : ℕ) : ℝ≥0) + (k : ℝ≥0) := by push_cast; ring
      have hcast0 : ((n + k : ℕ) : ℝ≥0) = (n : ℝ≥0) + (k : ℝ≥0) := by push_cast; rfl
      rw [hcast1, hcast0, h1, h0]
      push_cast
      rfl
    have hY_mul : ∀ q : ℕ, Y (q * k) =ᵐ[P] Y 0 := fun q ↦ by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.succ_mul]
        exact (hY_per (q * k)).trans ih
    have hac_one : ∀ q : ℕ, incrAutocorr X P ((q * k : ℕ) : ℝ≥0) = 1 := fun q ↦ by
      have hcov_eq : cov[Y (q * k), Y 0; P] = Var[X 1; P] := by
        rw [TauCeti.covariance_congr_ae (hY_mul q) EventuallyEq.rfl]
        change cov[X ((0 : ℕ) + 1) - X (0 : ℕ), X ((0 : ℕ) + 1) - X (0 : ℕ); P] = Var[X 1; P]
        rw [Nat.cast_zero, zero_add, covariance_self hgp.hasGaussianLaw_sub.aemeasurable,
          var_sub_X0_eq_var hgp hX0]
      have hrel := cov_unitIncrement_eq_var_mul_ac hgp hX0 (q * k)
      have hcov_eq' : cov[X (((q * k : ℕ) : ℝ≥0) + 1) - X ((q * k : ℕ) : ℝ≥0), X 1 - X 0; P] =
          Var[X 1; P] := by
        simpa only [Y, Nat.cast_zero, zero_add] using hcov_eq
      rw [hcov_eq'] at hrel
      exact mul_left_cancel₀ hvar1.ne' (by linarith)
    have hqk_top : Tendsto (fun q : ℕ ↦ q * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun q hq ↦ le_trans hq (Nat.le_mul_of_pos_right q hk)⟩
    have hlim0 : Tendsto (fun q : ℕ ↦ incrAutocorr X P ((q * k : ℕ) : ℝ≥0)) atTop (𝓝 0) :=
      hzero.comp hqk_top
    have hlim1 : Tendsto (fun q : ℕ ↦ incrAutocorr X P ((q * k : ℕ) : ℝ≥0)) atTop (𝓝 1) := by
      simpa only [hac_one] using (tendsto_const_nhds (x := (1 : ℝ)))
    exact one_ne_zero (tendsto_nhds_unique hlim1 hlim0)
  · exact hvk_pos

/-- **Interior change probability `changeProb X P k ∈ Set.Ioo 0 1` at positive integer delays**:
for a centered Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments,
`0 < Var[X 1; P]`, and `incrAutocorr X P m → 0`, every integer delay `k ≥ 1` satisfies
`changeProb X P (k : ℝ≥0) ∈ Set.Ioo 0 1`. -/
theorem changeProb_natCast_mem_Ioo_of_tendsto_incrAutocorr_zero
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0))
    {k : ℕ} (hk : 1 ≤ k) :
    changeProb X P (k : ℝ≥0) ∈ Set.Ioo 0 1 := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let U : Ω → ℝ := X (k : ℝ≥0) - X 0
  let V : Ω → ℝ := X (2 * (k : ℝ≥0)) - X (k : ℝ≥0)
  have hU_mem : MemLp U 2 P := hgp.hasGaussianLaw_sub.memLp_two
  have hV_mem : MemLp V 2 P := hgp.hasGaussianLaw_sub.memLp_two
  have hvk : 0 < Var[X (k : ℝ≥0); P] :=
    variance_natCast_pos_of_tendsto_incrAutocorr_zero hgp hX0 hmean hstat hvar1 hzero hk
  have hv2k : 0 < Var[X ((2 * k : ℕ) : ℝ≥0); P] :=
    variance_natCast_pos_of_tendsto_incrAutocorr_zero hgp hX0 hmean hstat hvar1 hzero (by omega)
  have hvarU : Var[U; P] = Var[X (k : ℝ≥0); P] := var_sub_X0_eq_var hgp hX0 (k : ℝ≥0)
  have hvarV : Var[V; P] = Var[X (k : ℝ≥0); P] :=
    (variance_natCast_eq_variance_two_mul_sub hgp hX0 hstat k).symm
  have hvU_pos : 0 < Var[U; P] := hvarU ▸ hvk
  have hvV_pos : 0 < Var[V; P] := hvarV ▸ hvk
  rw [changeProb_eq_arcsin_of_isGaussianProcess hgp hmean hvU_pos hvV_pos]
  change (1 - (2 / Real.pi) *
    Real.arcsin √(cov[U, V; P] / (2 * √(Var[U; P] * Var[V; P])) + 1 / 2)) ∈ Set.Ioo 0 1
  rw [hvarU, hvarV, Real.sqrt_mul_self hvk.le]
  set q : ℝ := cov[U, V; P] / (2 * Var[X (k : ℝ≥0); P]) + 1 / 2
  have hsum_pos : 0 < Var[U + V; P] := by
    have hUV : U + V = X (((2 * k : ℕ) : ℝ≥0)) - X 0 := by
      ext ω; dsimp [U, V]; push_cast; ring
    rw [hUV, var_sub_X0_eq_var hgp hX0]
    exact hv2k
  have hq_pos : 0 < q := by
    rw [variance_add hU_mem hV_mem, hvarU, hvarV] at hsum_pos
    dsimp [q]
    have h2v : (0 : ℝ) < 2 * Var[X (k : ℝ≥0); P] := by positivity
    rw [div_add_div _ _ h2v.ne' two_ne_zero]
    exact div_pos (by linarith) (by positivity)
  have hdiff_pos : 0 < Var[V - U; P] := by
    rcases (variance_nonneg (V - U) P).eq_or_lt with h0 | hpos
    · exfalso
      let Z : ℕ → Ω → ℝ := fun m ↦ X ((m : ℝ≥0) + (k : ℝ≥0)) - X (m : ℝ≥0)
      have hVU_eq : V - U = Z k - Z 0 := by
        ext ω; dsimp [U, V, Z]; rw [Nat.cast_zero, zero_add, two_mul]
      have hZ_var_shift : ∀ m : ℕ, Var[Z (m + k) - Z m; P] = Var[Z k - Z 0; P] := fun m ↦ by
        have hmemZ : ∀ r : ℕ, MemLp (Z r) 2 P := fun _ ↦ hgp.hasGaussianLaw_sub.memLp_two
        rw [variance_sub (hmemZ _) (hmemZ _), variance_sub (hmemZ _) (hmemZ _),
          ← covariance_self (hmemZ (m + k)).aemeasurable, ← covariance_self (hmemZ m).aemeasurable,
          ← covariance_self (hmemZ k).aemeasurable, ← covariance_self (hmemZ 0).aemeasurable]
        dsimp [Z]
        have hc1 := cov_natCast_increments_shift' hgp hstat (m : ℝ≥0) k k k k
        have hc2 := cov_natCast_increments_shift' hgp hstat (m : ℝ≥0) 0 0 k k
        have hc3 := cov_natCast_increments_shift' hgp hstat (m : ℝ≥0) k 0 k k
        push_cast
        simp only [add_zero, zero_add] at hc1 hc2 hc3 ⊢
        rw [hc1, hc2, hc3]
      have hZ_per : ∀ m : ℕ, Z (m + k) =ᵐ[P] Z m := fun m ↦ by
        have hmZ : ∀ r : ℕ, ∫ ω, Z r ω ∂P = 0 := fun r ↦ by
          change ∫ ω, (X ((r : ℝ≥0) + (k : ℝ≥0)) ω - X (r : ℝ≥0) ω) ∂P = 0
          rw [integral_sub (hgp.hasGaussianLaw_eval _).integrable
            (hgp.hasGaussianLaw_eval _).integrable, hmean _, hmean _, sub_zero]
        have hm0 : ∫ ω, (Z (m + k) - Z m) ω ∂P = 0 := by
          change ∫ ω, (Z (m + k) ω - Z m ω) ∂P = 0
          rw [integral_sub hgp.hasGaussianLaw_sub.integrable hgp.hasGaussianLaw_sub.integrable,
            hmZ _, hmZ _, sub_zero]
        have hv0 : Var[Z (m + k) - Z m; P] = 0 := by rw [hZ_var_shift, ← hVU_eq, ← h0]
        have hmem_diff : MemLp (Z (m + k) - Z m) 2 P :=
          hgp.hasGaussianLaw_sub.memLp_two.sub hgp.hasGaussianLaw_sub.memLp_two
        filter_upwards [ae_eq_integral_of_variance_eq_zero hmem_diff hv0] with ω hω
        rw [hm0] at hω
        exact sub_eq_zero.mp hω
      have hZ_mul : ∀ r : ℕ, Z (r * k) =ᵐ[P] Z 0 := fun r ↦ by
        induction r with
        | zero => simp
        | succ r ih => rw [Nat.succ_mul]; exact (hZ_per (r * k)).trans ih
      have hcov_const : ∀ r : ℕ,
          cov[X (((r * k : ℕ) : ℝ≥0) + (k : ℝ≥0)) - X ((r * k : ℕ) : ℝ≥0),
            X (k : ℝ≥0) - X 0; P] = Var[X (k : ℝ≥0); P] := fun r ↦ by
        change cov[Z (r * k), U; P] = Var[X (k : ℝ≥0); P]
        rw [TauCeti.covariance_congr_ae (hZ_mul r) EventuallyEq.rfl]
        have hZ0 : Z 0 = U := by dsimp [Z, U]; rw [Nat.cast_zero, zero_add]
        rw [hZ0, covariance_self hU_mem.aemeasurable, hvarU]
      have hrk_top : Tendsto (fun r : ℕ ↦ r * k) atTop atTop :=
        tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun r hr ↦ le_trans hr (Nat.le_mul_of_pos_right r hk)⟩
      have hlim0 :=
        (tendsto_cov_natCast_increments_zero hgp hX0 hstat hzero k).comp hrk_top
      have hlimv : Tendsto (fun r : ℕ ↦
          cov[X (((r * k : ℕ) : ℝ≥0) + (k : ℝ≥0)) - X ((r * k : ℕ) : ℝ≥0),
            X (k : ℝ≥0) - X 0; P]) atTop (𝓝 (Var[X (k : ℝ≥0); P])) := by
        simpa only [Function.comp_def, hcov_const] using
          (tendsto_const_nhds (x := Var[X (k : ℝ≥0); P]))
      exact hvk.ne (tendsto_nhds_unique hlim0 hlimv)
    · exact hpos
  have hq_lt_one : q < 1 := by
    rw [variance_sub hV_mem hU_mem, hvarV, hvarU, covariance_comm V U] at hdiff_pos
    dsimp [q]
    have h2v : (0 : ℝ) < 2 * Var[X (k : ℝ≥0); P] := by positivity
    rw [div_add_div _ _ h2v.ne' two_ne_zero, div_lt_one (by positivity)]
    linarith
  have hsqrt_pos : 0 < √q := Real.sqrt_pos.mpr hq_pos
  have hsqrt_lt : √q < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hq_pos.le hq_lt_one
  have harcsin_pos : 0 < Real.arcsin √q := Real.arcsin_pos.mpr hsqrt_pos
  have harcsin_lt : Real.arcsin √q < Real.pi / 2 := by
    rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin (by linarith) hsqrt_lt le_rfl
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  constructor
  · have hmul : (2 / Real.pi) * Real.arcsin √q < (2 / Real.pi) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left harcsin_lt (by positivity)
    have h1 : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [hpi_pos.ne']
    linarith
  · have hmul : 0 < (2 / Real.pi) * Real.arcsin √q := mul_pos (by positivity) harcsin_pos
    linarith

/-- **Strong consistency of `\widehat{H}^{(N)}(k)` under `0 < Var[X 1; P]` and `c(m) → 0`**:
for a centered Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments,
`0 < Var[X 1; P]`, and `incrAutocorr X P m → 0`, `hurstDelayEst X N k` converges `P`-almost surely
to `hurstDelay X P k` for every `k ≥ 1` (discharging `changeProb X P k ∈ Set.Ioo 0 1`
automatically). -/
theorem ae_tendsto_hurstDelayEst_of_pos_variance_one
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0))
    {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P,
      Tendsto (fun N : ℕ ↦ hurstDelayEst X N (k : ℝ≥0) ω) atTop (𝓝 (hurstDelay X P (k : ℝ≥0))) :=
  ae_tendsto_hurstDelayEst_of_tendsto_incrAutocorr_zero hgp hX0 hmean hstat hzero
    (changeProb_natCast_mem_Ioo_of_tendsto_incrAutocorr_zero hgp hX0 hmean hstat hvar1 hzero hk)

private lemma tendsto_incrAutocorr_zero_of_ha5
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H : ℝ} (hH1 : H < 1)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := ha5
  have hdiv := hc.comp (tendsto_natCast_atTop_atTop (R := ℝ≥0))
  have hneg : 0 < -(2 * H - 2) := by linarith
  have hrpow : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (2 * H - 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop hneg).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hprod : Tendsto
      (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0) / (m : ℝ) ^ (2 * H - 2)) * (m : ℝ) ^ (2 * H - 2))
      atTop (𝓝 (C * 0)) := hdiv.mul hrpow
  rw [mul_zero] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ici_mem_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hr_ne : (m : ℝ) ^ (2 * H - 2) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
  change (incrAutocorr X P (m : ℝ≥0) / ((m : ℝ≥0) : ℝ) ^ (2 * H - 2)) * (m : ℝ) ^ (2 * H - 2) =
    incrAutocorr X P (m : ℝ≥0)
  rw [NNReal.coe_natCast, div_mul_cancel₀ _ hr_ne]

/-- **Dyadic Cesàro estimation of `H` under power-law autocorrelation scaling**: for a centered
Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, positive marginal
variances at positive times, `1 / 2 ≤ H < 1`, and `incrAutocorr X P τ / τ ^ (2 * H - 2) → C ≠ 0`,
for every `ε > 0` and all sufficiently large dyadic horizons `n`, `P`-almost surely
`(1 / n) * ∑_{i=0}^{n-1} hurstDelayEst X N (2 ^ i) ω` is eventually within `ε` of `H` as `N → ∞`. -/
theorem ae_tendsto_cesaro_hurstDelayEst_dyadic
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H : ℝ} (hH : 1 / 2 ≤ H) (hH1 : H < 1)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      |(1 / (n : ℝ)) * (∑ i ∈ Finset.range n, hurstDelayEst X N (2 ^ i) ω) - H| < ε := by
  have hzero := tendsto_incrAutocorr_zero_of_ha5 hH1 ha5
  have hces := tendsto_cesaro_dyadic_hurstDelay hgp hX0 hmean hstat hvar hH ha5
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hces (ε / 2) hε2)] with n hn_lim
  have hae_all : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range n,
      Tendsto (fun N : ℕ ↦ hurstDelayEst X N (2 ^ i) ω) atTop
        (𝓝 (hurstDelay X P (2 ^ i))) := by
    refine ae_forall_finset P (Finset.range n) fun i _ ↦ ?_
    have hcast : ((2 ^ i : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ i := by simp
    rw [← hcast]
    exact ae_tendsto_hurstDelayEst_of_pos_variance_one hgp hX0 hmean hstat
      (hvar 1 one_pos) hzero (Nat.one_le_pow i 2 two_pos)
  filter_upwards [hae_all] with ω hω
  have hsum_tendsto : Tendsto
      (fun N : ℕ ↦ (1 / (n : ℝ)) * ∑ i ∈ Finset.range n, hurstDelayEst X N (2 ^ i) ω) atTop
      (𝓝 ((1 / (n : ℝ)) * ∑ i ∈ Finset.range n, hurstDelay X P (2 ^ i))) :=
    (tendsto_finset_sum_real (Finset.range n) hω).const_mul (1 / (n : ℝ))
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hsum_tendsto (ε / 2) hε2)] with N hN
  rw [Real.dist_eq] at hN hn_lim
  have hsplit : (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, hurstDelayEst X N (2 ^ i) ω) - H =
      ((1 / (n : ℝ)) * (∑ i ∈ Finset.range n, hurstDelayEst X N (2 ^ i) ω) -
        (1 / (n : ℝ)) * (∑ i ∈ Finset.range n, hurstDelay X P (2 ^ i))) +
      ((1 / (n : ℝ)) * (∑ i ∈ Finset.range n, hurstDelay X P (2 ^ i)) - H) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Pointwise dyadic estimation `\widehat{H}^{(N)}(2^n) → H` when `H(2^n)` stabilizes**: for a
centered Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments, positive
marginal variances at positive times, `1 / 2 ≤ H < 1`, and
`incrAutocorr X P τ / τ ^ (2 * H - 2) → C ≠ 0`, if `hurstDelay X P (2 ^ n)` converges to `L` as
`n → ∞`, then `L = H` and for every `ε > 0` and all sufficiently large `n`, `P`-almost surely
`|hurstDelayEst X N (2 ^ n) ω - H| < ε` for all sufficiently large `N`. -/
theorem eventually_ae_eventually_abs_hurstDelayEst_dyadic_sub_lt
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar : ∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P])
    {H L : ℝ} (hH : 1 / 2 ≤ H) (hH1 : H < 1)
    (ha5 : ∃ C ≠ 0,
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * H - 2)) atTop (𝓝 C))
    (hstab : Tendsto (fun n : ℕ ↦ hurstDelay X P (2 ^ n)) atTop (𝓝 L)) :
    L = H ∧ ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ᵐ ω ∂P, ∀ᶠ N : ℕ in atTop,
      |hurstDelayEst X N (2 ^ n) ω - H| < ε := by
  have hLH : L = H :=
    (dyadic_hurstDelay_bounds_and_limit hgp hX0 hmean hstat hvar hH ha5).2.2 L hstab
  refine ⟨hLH, fun ε hε ↦ ?_⟩
  have hstabH : Tendsto (fun n : ℕ ↦ hurstDelay X P (2 ^ n)) atTop (𝓝 H) := hLH ▸ hstab
  have hzero := tendsto_incrAutocorr_zero_of_ha5 hH1 ha5
  have hε2 : 0 < ε / 2 := half_pos hε
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hstabH (ε / 2) hε2)] with n hn
  have hcast : ((2 ^ n : ℕ) : ℝ≥0) = (2 : ℝ≥0) ^ n := by simp
  have hae := ae_tendsto_hurstDelayEst_of_pos_variance_one hgp hX0 hmean hstat
    (hvar 1 one_pos) hzero (Nat.one_le_pow n 2 two_pos)
  rw [hcast] at hae
  filter_upwards [hae] with ω hω
  filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hω (ε / 2) hε2)] with N hN
  rw [Real.dist_eq] at hN hn
  have hsplit : hurstDelayEst X N (2 ^ n) ω - H =
      (hurstDelayEst X N (2 ^ n) ω - hurstDelay X P (2 ^ n)) +
      (hurstDelay X P (2 ^ n) - H) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- **Sharpness counterexample for positivity of the autocorrelation scaling limit when
`H < 1 / 2`**: there exists an everywhere-continuous centered Gaussian process `X` on
`(ℝ≥0 → ℝ, P)` (fractional Brownian motion at `H = 1 / 4`) with `X 0 =ᵐ[P] 0`,
covariance-stationary unit increments, positive marginal variances at positive times, and
`HasHurstExponent X P (1 / 4)` for which `incrAutocorr X P τ / τ ^ (2 * (1 / 4) - 2)` converges to
`C = -1 / 8 < 0`. -/
theorem exists_gaussianProcess_lem3_neg_limit_counterexample :
    ∃ (P : Measure (ℝ≥0 → ℝ)) (_ : IsProbabilityMeasure P) (X : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ),
      IsGaussianProcess X P ∧
      (X 0 =ᵐ[P] 0) ∧
      (∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0) ∧
      (∀ τ t₁ t₂ : ℝ≥0,
        cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
          cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P]) ∧
      (∀ t : ℝ≥0, 0 < t → 0 < Var[X t; P]) ∧
      HasHurstExponent X P (1 / 4 : ℝ) ∧
      Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * (1 / 4 : ℝ) - 2))
        atTop (𝓝 (-1 / 8 : ℝ)) ∧
      (-1 / 8 : ℝ) < 0 := by
  have hH0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hH1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  obtain ⟨P, hP, X, hfbm, _⟩ := exists_continuous_isFractionalBrownianMotion hH0 hH1
  have hc : Tendsto (fun τ : ℝ≥0 ↦ incrAutocorr X P τ / (τ : ℝ) ^ (2 * (1 / 4 : ℝ) - 2))
      atTop (𝓝 (-1 / 8 : ℝ)) := by
    simpa only [show (1 / 4 : ℝ) * (2 * (1 / 4 : ℝ) - 1) = -1 / 8 by norm_num] using
      tendsto_incrAutocorr_div_rpow_of_isFractionalBrownianMotion hfbm hH0
  exact ⟨P, hP, X, hfbm.isGaussianProcess, hfbm.eval_zero_ae_eq_zero hH0, hfbm.integral_eval,
    covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hfbm,
    fun _ ht ↦ variance_pos_of_isFractionalBrownianMotion hfbm hH0 ht,
    hasHurstExponent_of_tendsto_incrAutocorr_div_rpow hc (by norm_num), hc, by norm_num⟩

end NondegeneracyAndDyadic

/-! ### Unconditional asymptotic normality via Arcones's Gaussian chaos CLT -/

section AsymptoticNormality

variable {Ω : Type*} [MeasurableSpace Ω]

private noncomputable def changeVecFunctional (x : Fin 2 → ℝ) : ℝ :=
  ({y : Fin 2 → ℝ | 0 < y 0 ∧ y 1 ≤ 0}).indicator (fun _ ↦ (1 : ℝ)) x +
    ({y : Fin 2 → ℝ | y 0 ≤ 0 ∧ 0 < y 1}).indicator (fun _ ↦ (1 : ℝ)) x

private lemma measurable_changeVecFunctional : Measurable changeVecFunctional := by
  have h0 : Measurable (fun y : Fin 2 → ℝ ↦ y 0) := measurable_pi_apply 0
  have h1 : Measurable (fun y : Fin 2 → ℝ ↦ y 1) := measurable_pi_apply 1
  exact ((measurable_const.indicator ((measurableSet_lt measurable_const h0).inter
    (measurableSet_le h1 measurable_const)))).add
    (measurable_const.indicator ((measurableSet_le h0 measurable_const).inter
      (measurableSet_lt measurable_const h1)))

private lemma changeVecFunctional_neg_eq_of_ne_zero {x : Fin 2 → ℝ}
    (hx0 : x 0 ≠ 0) (hx1 : x 1 ≠ 0) :
    changeVecFunctional (-x) = changeVecFunctional x := by
  dsimp [changeVecFunctional]
  have he1 : (0 < (-x) 0 ∧ (-x) 1 ≤ 0) ↔ (x 0 ≤ 0 ∧ 0 < x 1) := by
    simp only [Pi.neg_apply, Left.neg_pos_iff, Left.neg_nonpos_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0.le, lt_of_le_of_ne h1 hx1.symm⟩,
      fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 hx0, h1.le⟩⟩
  have he2 : ((-x) 0 ≤ 0 ∧ 0 < (-x) 1) ↔ (0 < x 0 ∧ x 1 ≤ 0) := by
    simp only [Pi.neg_apply, Left.neg_pos_iff, Left.neg_nonpos_iff]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨lt_of_le_of_ne h0 hx0.symm, h1.le⟩,
      fun ⟨h0, h1⟩ ↦ ⟨h0.le, lt_of_le_of_ne h1 hx1⟩⟩
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, he1, he2]
  exact add_comm _ _

private noncomputable def consecIncrVec (X : ℝ≥0 → Ω → ℝ) (k n : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  fun i ↦
    if i = 0 then X ((n : ℝ≥0) + (k : ℝ≥0)) ω - X (n : ℝ≥0) ω
    else X ((n : ℝ≥0) + 2 * (k : ℝ≥0)) ω - X ((n : ℝ≥0) + (k : ℝ≥0)) ω

omit [MeasurableSpace Ω] in
@[simp]
private lemma consecIncrVec_zero (X : ℝ≥0 → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    consecIncrVec X k n ω 0 = X ((n : ℝ≥0) + (k : ℝ≥0)) ω - X (n : ℝ≥0) ω :=
  rfl

omit [MeasurableSpace Ω] in
@[simp]
private lemma consecIncrVec_one (X : ℝ≥0 → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    consecIncrVec X k n ω 1 =
      X ((n : ℝ≥0) + 2 * (k : ℝ≥0)) ω - X ((n : ℝ≥0) + (k : ℝ≥0)) ω :=
  rfl

omit [MeasurableSpace Ω] in
private lemma changeVecFunctional_consecIncrVec (X : ℝ≥0 → Ω → ℝ) (k n : ℕ) (ω : Ω) :
    changeVecFunctional (consecIncrVec X k n ω) = changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω := by
  rw [changeIndicatorAt_eq_increment_indicator]
  dsimp [changeVecFunctional]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, consecIncrVec_zero, consecIncrVec_one]
  rfl

private lemma isGaussianProcess_stepIncr
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) (τ : ℝ≥0) :
    IsGaussianProcess (fun t ω ↦ X (t + τ) ω - X t ω) P where
  hasGaussianLaw I := by
    classical
    let J : Finset ℝ≥0 := I ∪ I.image (· + τ)
    have hmem0 : ∀ i : I, i.1 ∈ J := fun i ↦ Finset.mem_union_left _ i.2
    have hmem1 : ∀ i : I, i.1 + τ ∈ J :=
      fun i ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ i.2)
    let L : (J → ℝ) →L[ℝ] (I → ℝ) :=
      ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) (⟨i.1 + τ, hmem1 i⟩ : J) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J ↦ ℝ) (⟨i.1, hmem0 i⟩ : J)
    exact ((hgp.hasGaussianLaw J).map_fun L).congr (.of_forall fun _ ↦ rfl)

private lemma isGaussianProcess_consecIncrVec
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hgp : IsGaussianProcess X P) (k : ℕ) :
    IsGaussianProcess (fun (p : ℕ × Fin 2) ω ↦ consecIncrVec X k p.1 ω p.2) P := by
  let idx : ℕ × Fin 2 → ℝ≥0 := fun p ↦
    if p.2 = 0 then (p.1 : ℝ≥0) else (p.1 : ℝ≥0) + (k : ℝ≥0)
  have hcomp := (isGaussianProcess_stepIncr hgp (k : ℝ≥0)).comp_right idx
  have hfun : (fun (p : ℕ × Fin 2) ω ↦ consecIncrVec X k p.1 ω p.2) =
      fun (p : ℕ × Fin 2) ω ↦ X (idx p + (k : ℝ≥0)) ω - X (idx p) ω := by
    ext ⟨n, i⟩ ω
    fin_cases i
    · simp [idx]
    · simp [idx, two_mul, add_assoc]
  rwa [hfun]

private lemma summable_sq_cov_consecIncrVec
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P) (hX0 : X 0 =ᵐ[P] 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hsum_ac : Summable (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0)) ^ 2))
    (k : ℕ) (i j : Fin 2) :
    Summable (fun r : ℕ ↦
      (cov[fun ω ↦ consecIncrVec X k r ω i, fun ω ↦ consecIncrVec X k 0 ω j; P]) ^ 2) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  let a : ℕ := if i = 0 then 0 else k
  let b : ℕ := if j = 0 then 0 else k
  have hcongr_ij : ∀ r : ℕ,
      cov[fun ω ↦ consecIncrVec X k r ω i, fun ω ↦ consecIncrVec X k 0 ω j; P] =
        cov[X (((r + a : ℕ) : ℝ≥0) + (k : ℝ≥0)) - X ((r + a : ℕ) : ℝ≥0),
          X ((b : ℝ≥0) + (k : ℝ≥0)) - X (b : ℝ≥0); P] := fun r ↦ by
    have hi : (fun ω ↦ consecIncrVec X k r ω i) =
        X (((r + a : ℕ) : ℝ≥0) + (k : ℝ≥0)) - X ((r + a : ℕ) : ℝ≥0) := by
      ext ω; fin_cases i <;> simp [a, two_mul, add_assoc]
    have hj : (fun ω ↦ consecIncrVec X k 0 ω j) =
        X ((b : ℝ≥0) + (k : ℝ≥0)) - X (b : ℝ≥0) := by
      ext ω; fin_cases j <;> simp [b, two_mul]
    rw [hi, hj]
  rw [show (fun r : ℕ ↦
      (cov[fun ω ↦ consecIncrVec X k r ω i, fun ω ↦ consecIncrVec X k 0 ω j; P]) ^ 2) =
      fun r : ℕ ↦
        (cov[X (((r + a : ℕ) : ℝ≥0) + (k : ℝ≥0)) - X ((r + a : ℕ) : ℝ≥0),
          X ((b : ℝ≥0) + (k : ℝ≥0)) - X (b : ℝ≥0); P]) ^ 2 by
      funext r; rw [hcongr_ij r]]
  rw [← summable_nat_add_iff (b + k)]
  have hmem : ∀ u : ℝ≥0, MemLp (X (u + 1) - X u) 2 P :=
    fun u ↦ hgp.hasGaussianLaw_sub.memLp_two
  let S : Finset (ℕ × ℕ) := Finset.range k ×ˢ Finset.range k
  let g : ℕ × ℕ → ℕ → ℝ := fun uv r ↦
    Var[X 1; P] * incrAutocorr X P (((r + b + k + a + uv.1 - (b + uv.2) : ℕ) : ℝ≥0))
  have hterm_sum : ∀ uv ∈ S, Summable (fun r : ℕ ↦ (g uv r) ^ 2) := by
    intro ⟨u, v⟩ huv
    have hv_lt : v < k := (Finset.mem_product.mp huv).2 |> Finset.mem_range.mp
    let shift : ℕ := b + k + a + u - (b + v)
    have hshift_eq : ∀ r : ℕ, r + b + k + a + u - (b + v) = r + shift := fun r ↦ by omega
    have h1 : Summable (fun r : ℕ ↦ (incrAutocorr X P (((r + shift : ℕ) : ℝ≥0))) ^ 2) :=
      (summable_nat_add_iff shift).mpr hsum_ac
    have h2 : Summable (fun r : ℕ ↦
        Var[X 1; P] ^ 2 * (incrAutocorr X P (((r + shift : ℕ) : ℝ≥0))) ^ 2) :=
      h1.mul_left (Var[X 1; P] ^ 2)
    refine h2.congr fun r ↦ ?_
    dsimp [g]
    rw [hshift_eq r, mul_pow]
  have hdom : Summable (fun r : ℕ ↦ (#S : ℝ) * ∑ uv ∈ S, (g uv r) ^ 2) :=
    (summable_finset_sum_real S hterm_sum).mul_left (#S : ℝ)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun r ↦ ?_) hdom
  have hcov_eq :
      cov[X (((r + (b + k) + a : ℕ) : ℝ≥0) + (k : ℝ≥0)) - X ((r + (b + k) + a : ℕ) : ℝ≥0),
        X ((b : ℝ≥0) + (k : ℝ≥0)) - X (b : ℝ≥0); P] = ∑ uv ∈ S, g uv r := by
    rw [natCast_increment_eq_sum_unit' X ((r + (b + k) + a : ℕ) : ℝ≥0) k,
      natCast_increment_eq_sum_unit' X (b : ℝ≥0) k,
      covariance_sum_sum' (fun u _ ↦ hmem _) (fun v _ ↦ hmem _),
      ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ⟨u, v⟩ huv ↦ ?_
    have hv_lt : v < k := (Finset.mem_product.mp huv).2 |> Finset.mem_range.mp
    have hle : b + v ≤ r + b + k + a + u := by omega
    have hstat_eq := hstat (((r + b + k + a + u - (b + v) : ℕ) : ℝ≥0))
      ((b : ℝ≥0) + (v : ℝ≥0)) 0
    have hcast : ((b : ℝ≥0) + (v : ℝ≥0)) +
        (((r + b + k + a + u - (b + v) : ℕ) : ℝ≥0)) =
        ((r + (b + k) + a : ℕ) : ℝ≥0) + (u : ℝ≥0) := by
      exact_mod_cast (by omega : (b + v) + (r + b + k + a + u - (b + v)) = r + (b + k) + a + u)
    rw [hcast, zero_add, zero_add] at hstat_eq
    rw [hstat_eq, cov_unitIncrement_eq_var_mul_ac hgp hX0]
  rw [hcov_eq]
  exact sq_sum_le_card_mul_sum_sq

private lemma arcones_changeIndicatorAt_core
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hsum_ac : Summable (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0)) ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ ↦
      |cov[changeIndicatorAt X ((m + 1 : ℕ) : ℝ≥0) (k : ℝ≥0),
        changeIndicatorAt X 0 (k : ℝ≥0); P]|) ∧
    0 ≤ changeProbAsympVar X P (k : ℝ≥0) ∧
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        ((N : ℝ))⁻¹.sqrt *
          ∑ n ∈ Finset.range N,
            (changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (changeProbAsympVar X P (k : ℝ≥0)).toNNReal) := by
  have hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0) := by
    have hsq0 := hsum_ac.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
    rw [Real.sqrt_zero] at hsqrt
    have habs : Tendsto (fun m : ℕ ↦ |incrAutocorr X P (m : ℝ≥0)|) atTop (𝓝 0) :=
      hsqrt.congr fun m ↦ Real.sqrt_sq_eq_abs _
    exact tendsto_zero_iff_norm_tendsto_zero.mpr habs
  have hvk : 0 < Var[X (k : ℝ≥0); P] :=
    variance_natCast_pos_of_tendsto_incrAutocorr_zero hgp hX0 hmean hstat hvar1 hzero hk
  let W : ℕ → Ω → Fin 2 → ℝ := consecIncrVec X k
  have hgpW : IsGaussianProcess (fun (p : ℕ × Fin 2) ω ↦ W p.1 ω p.2) P :=
    isGaussianProcess_consecIncrVec hgp k
  have hmeanW : ∀ (n : ℕ) (i : Fin 2), ∫ ω, W n ω i ∂P = 0 := fun n i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, W, consecIncrVec_zero]
      rw [integral_sub (hgp.hasGaussianLaw_eval _).integrable
        (hgp.hasGaussianLaw_eval _).integrable, hmean _, hmean _, sub_zero]
    · simp only [Fin.mk_one, W, consecIncrVec_one]
      rw [integral_sub (hgp.hasGaussianLaw_eval _).integrable
        (hgp.hasGaussianLaw_eval _).integrable, hmean _, hmean _, sub_zero]
  have hW0_fn : ∀ n : ℕ, (fun ω ↦ W n ω 0) = X ((n : ℝ≥0) + (k : ℝ≥0)) - X (n : ℝ≥0) :=
    fun _ ↦ rfl
  have hW1_fn : ∀ n : ℕ,
      (fun ω ↦ W n ω 1) = X ((n : ℝ≥0) + 2 * (k : ℝ≥0)) - X ((n : ℝ≥0) + (k : ℝ≥0)) :=
    fun _ ↦ rfl
  have hstatW : ∀ (r n : ℕ) (i j : Fin 2),
      cov[fun ω ↦ W (n + r) ω i, fun ω ↦ W n ω j; P] =
        cov[fun ω ↦ W r ω i, fun ω ↦ W 0 ω j; P] := fun r n i j ↦ by
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, hW0_fn]
      have h := cov_natCast_increments_shift' hgp hstat (n : ℝ≥0) (r : ℝ≥0) 0 k k
      simpa only [Nat.cast_add, Nat.cast_zero, add_zero, zero_add] using h
    · simp only [Fin.zero_eta, Fin.mk_one, hW0_fn, hW1_fn]
      have h := cov_natCast_increments_shift' hgp hstat (n : ℝ≥0) (r : ℝ≥0) (k : ℝ≥0) k k
      simpa only [Nat.cast_add, Nat.cast_zero, zero_add, two_mul, add_assoc] using h
    · simp only [Fin.mk_one, Fin.zero_eta, hW1_fn, hW0_fn]
      have h := cov_natCast_increments_shift' hgp hstat (n : ℝ≥0)
        ((r : ℝ≥0) + (k : ℝ≥0)) 0 k k
      simpa only [Nat.cast_add, Nat.cast_zero, add_zero, zero_add, two_mul, add_assoc] using h
    · simp only [Fin.mk_one, hW1_fn]
      have h := cov_natCast_increments_shift' hgp hstat (n : ℝ≥0)
        ((r : ℝ≥0) + (k : ℝ≥0)) (k : ℝ≥0) k k
      simpa only [Nat.cast_add, Nat.cast_zero, zero_add, two_mul, add_assoc] using h
  have hfW : ∀ n : ℕ, (fun ω ↦ changeVecFunctional (W n ω)) =
      changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) :=
    fun n ↦ funext (changeVecFunctional_consecIncrVec X k n)
  have hfW0 : (fun ω ↦ changeVecFunctional (W 0 ω)) = changeIndicatorAt X 0 (k : ℝ≥0) := by
    simpa only [Nat.cast_zero] using hfW 0
  have hf_mem : MemLp (fun ω ↦ changeVecFunctional (W 0 ω)) 2 P := by
    rw [hfW0]
    refine MemLp.of_bound
      (aemeasurable_changeIndicatorAt (hgp.aemeasurable _) (hgp.aemeasurable _)
        (hgp.aemeasurable _)).aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (changeIndicatorAt_nonneg X 0 (k : ℝ≥0) ω)]
    exact changeIndicatorAt_le_one X 0 (k : ℝ≥0) ω
  have hnull_zero : ∀ {Y : Ω → ℝ}, HasGaussianLaw Y P → 0 < Var[Y; P] → P {ω | Y ω = 0} = 0 := by
    intro Y hY hv
    have hv_ne : Var[Y; P].toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
    have hns : NullSingletonClass (gaussianReal P[Y] Var[Y; P].toNNReal) :=
      nullSingletonClass_gaussianReal hv_ne
    have hmap : P {ω | Y ω = 0} = (P.map Y) {0} :=
      (Measure.map_apply_of_aemeasurable hY.aemeasurable (measurableSet_singleton 0)).symm
    rw [hmap, hY.map_eq_gaussianReal]
    exact @measure_singleton _ _ _ hns 0
  have heven : ∀ᵐ ω ∂P, changeVecFunctional (-W 0 ω) = changeVecFunctional (W 0 ω) := by
    have hz0 : P {ω | (X (k : ℝ≥0) - X 0) ω = 0} = 0 :=
      hnull_zero hgp.hasGaussianLaw_sub ((var_sub_X0_eq_var hgp hX0 (k : ℝ≥0)).symm ▸ hvk)
    have hz1 : P {ω | (X (2 * (k : ℝ≥0)) - X (k : ℝ≥0)) ω = 0} = 0 :=
      hnull_zero hgp.hasGaussianLaw_sub
        ((variance_natCast_eq_variance_two_mul_sub hgp hX0 hstat k) ▸ hvk)
    have hae0 : ∀ᵐ ω ∂P, (X (k : ℝ≥0) - X 0) ω ≠ 0 := compl_mem_ae_iff.mpr hz0
    have hae1 : ∀ᵐ ω ∂P, (X (2 * (k : ℝ≥0)) - X (k : ℝ≥0)) ω ≠ 0 := compl_mem_ae_iff.mpr hz1
    filter_upwards [hae0, hae1] with ω h0 h1
    refine changeVecFunctional_neg_eq_of_ne_zero ?_ ?_
    · simpa [W] using h0
    · simpa [W] using h1
  obtain ⟨hsum_cov, hvar_nn, hdist⟩ := ProbabilityTheory.arcones_gaussian_even_vector_clt
    hgpW hmeanW hstatW measurable_changeVecFunctional hf_mem heven
    (summable_sq_cov_consecIncrVec hgp hX0 hstat hsum_ac k)
  have hint0 : ∫ ω', changeVecFunctional (W 0 ω') ∂P = changeProb X P (k : ℝ≥0) := by
    rw [hfW0, integral_changeIndicatorAt (hgp.aemeasurable _) (hgp.aemeasurable _)
      (hgp.aemeasurable _), changeProbAt_zero_left]
  have hcov_congr : ∀ m : ℕ,
      cov[fun ω ↦ changeVecFunctional (W (m + 1) ω), fun ω ↦ changeVecFunctional (W 0 ω); P] =
        cov[changeIndicatorAt X ((m + 1 : ℕ) : ℝ≥0) (k : ℝ≥0),
          changeIndicatorAt X 0 (k : ℝ≥0); P] := by
    intro m; rw [hfW (m + 1), hfW0]
  have hvar_eq :
      Var[fun ω ↦ changeVecFunctional (W 0 ω); P] +
        2 * ∑' m : ℕ, cov[fun ω ↦ changeVecFunctional (W (m + 1) ω),
          fun ω ↦ changeVecFunctional (W 0 ω); P] =
        changeProbAsympVar X P (k : ℝ≥0) := by
    rw [hfW0, changeProbAsympVar_apply]
    congr 2
    exact tsum_congr fun m ↦ by rw [hfW (m + 1)]
  refine ⟨?_, ?_, ?_⟩
  · refine hsum_cov.congr fun m ↦ ?_
    rw [hcov_congr m]
  · rwa [← hvar_eq]
  · rw [hvar_eq] at hdist
    have hpt : (fun (N : ℕ) (ω : Ω) ↦
        ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N,
          (changeVecFunctional (W n ω) - ∫ ω', changeVecFunctional (W 0 ω') ∂P)) =
        fun (N : ℕ) (ω : Ω) ↦
        ((N : ℝ))⁻¹.sqrt * ∑ n ∈ Finset.range N,
          (changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)) := by
      ext N ω
      rw [hint0]
      congr 1
      exact Finset.sum_congr rfl fun n _ ↦ by rw [changeVecFunctional_consecIncrVec]
    rwa [hpt] at hdist

/-- **Summability of indicator lag covariances and nonnegativity of `changeProbAsympVar`**:
for a centered Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments,
`0 < Var[X 1; P]`, and square-summable integer autocorrelations, the indicator lag covariances
`|cov[changeIndicatorAt X (m + 1) k, changeIndicatorAt X 0 k; P]|` are summable and
`0 ≤ changeProbAsympVar X P k` for every `k ≥ 1`. -/
theorem summable_abs_cov_changeIndicatorAt_and_nonneg_changeProbAsympVar
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hsum_ac : Summable (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0)) ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    Summable (fun m : ℕ ↦
      |cov[changeIndicatorAt X ((m + 1 : ℕ) : ℝ≥0) (k : ℝ≥0),
        changeIndicatorAt X 0 (k : ℝ≥0); P]|) ∧
    0 ≤ changeProbAsympVar X P (k : ℝ≥0) := by
  have : IsProbabilityMeasure P := hgp.isProbabilityMeasure
  have h := arcones_changeIndicatorAt_core hgp hX0 hmean hstat hvar1 hsum_ac hk
  exact ⟨h.1, h.2.1⟩

/-- **Nonnegativity of `hurstDelayAsympVar`** under square-summable integer autocorrelations. -/
theorem hurstDelayAsympVar_nonneg_of_summable_sq_incrAutocorr
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hsum_ac : Summable (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0)) ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ hurstDelayAsympVar X P (k : ℝ≥0) :=
  mul_nonneg (sq_nonneg _)
    (summable_abs_cov_changeIndicatorAt_and_nonneg_changeProbAsympVar
      hgp hX0 hmean hstat hvar1 hsum_ac hk).2

/-- **Asymptotic normality of `\widehat{p}^{(N)}(k)` under square-summable autocorrelations**:
for a zero-mean Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments,
`0 < Var[X 1; P]`, and `Summable (fun m : ℕ ↦ (incrAutocorr X P m) ^ 2)`, for every `k ≥ 1` the
normalized estimator `√N * (changeProbEst X N k ω - changeProb X P k)` converges in distribution as
`N → ∞` to `gaussianReal 0 (changeProbAsympVar X P k).toNNReal`. -/
theorem tendstoInDistribution_changeProbEst_of_summable_sq_incrAutocorr
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hsum_ac : Summable (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0)) ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        √(N : ℝ) * (changeProbEst X N (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (changeProbAsympVar X P (k : ℝ≥0)).toNNReal) := by
  let p : ℝ := changeProb X P (k : ℝ≥0)
  let v : ℝ≥0 := (changeProbAsympVar X P (k : ℝ≥0)).toNNReal
  have hbase := (arcones_changeIndicatorAt_core hgp hX0 hmean hstat hvar1 hsum_ac hk).2.2
  have hshift : MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        (((N + 1 : ℕ) : ℝ))⁻¹.sqrt *
          ∑ n ∈ Finset.range (N + 1),
            (changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω - p))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) :=
    hbase.comp_tendsto (tendsto_add_atTop_nat 1)
  let s : ℕ → Ω → ℝ := fun N _ ↦ √((N : ℝ) / ((N : ℝ) + 1))
  have hs_tendsto : Tendsto (fun N : ℕ ↦ √((N : ℝ) / ((N : ℝ) + 1))) atTop (𝓝 1) := by
    have hrat : Tendsto (fun N : ℕ ↦ (1 + (N : ℝ)⁻¹)⁻¹) atTop (𝓝 ((1 + (0 : ℝ))⁻¹)) :=
      ((tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))).inv₀
        (by norm_num)
    rw [add_zero, inv_one] at hrat
    have hrat' : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1)) atTop (𝓝 1) := by
      refine hrat.congr' ?_
      filter_upwards [Ici_mem_atTop 1] with N hN
      rw [Set.mem_Ici] at hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hN0, hN1]
    simpa only [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp hrat'
  have hdiv := hshift.div_of_tendsto_measure_abs_sub_ge one_ne_zero
    (fun _ ↦ aemeasurable_const) fun ε hε ↦ by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hs_tendsto ε hε)] with N hN
      rw [Real.dist_eq] at hN
      have hemp : {ω : Ω | ε ≤ |s N ω - 1|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun ω hω ↦ not_lt_of_ge hω hN
      rw [hemp, measureReal_empty]
  have hdiv_id : MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt *
          ∑ n ∈ Finset.range (N + 1),
            (changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω - p)) / s N ω)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v) :=
    hdiv.congr' hdiv.forall_aemeasurable (.of_forall fun _ ↦ EventuallyEq.rfl)
      (.of_forall fun x ↦ div_one x)
  have hb_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ √(N : ℝ) * (changeProbEst X N (k : ℝ≥0) ω - p)) P :=
    fun N ↦ aemeasurable_const.mul ((aemeasurable_changeProbEst hgp.aemeasurable N _).sub
      aemeasurable_const)
  have hbias_zero : Tendsto (fun N : ℕ ↦ |p| / √(N : ℝ)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero.comp hsq).const_mul |p|
  refine MeasureTheory.tendstoInDistribution_of_tendsto_measure_dist_ge hdiv_id hb_meas
    fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ici_mem_atTop 1,
    eventually_atTop.mpr (Metric.tendsto_atTop.mp hbias_zero ε hε)] with N hN hbias
  rw [Set.mem_Ici] at hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (abs_nonneg p) (Real.sqrt_nonneg _))]
    at hbias
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hsqN_ne : √(N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
  have hsqN1_ne : √((N : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hN1_pos).ne'
  have hpt : ∀ ω : Ω,
      dist (√(N : ℝ) * (changeProbEst X N (k : ℝ≥0) ω - p))
        ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt *
          (∑ n ∈ Finset.range (N + 1),
            (changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω - p)) / s N ω) = |p| / √(N : ℝ) := fun ω ↦ by
    rw [Real.dist_eq]
    dsimp [s]
    rw [Nat.cast_add, Nat.cast_one, Real.sqrt_inv, Real.sqrt_div hN_pos.le,
      changeProbEst_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    set S := ∑ x ∈ Finset.range (N + 1), changeIndicatorAt X (x : ℝ≥0) (k : ℝ≥0) ω
    have halg : √(N : ℝ) * (1 / (N : ℝ) * S - p) -
        (√((N : ℝ) + 1))⁻¹ * (S - ((N : ℝ) + 1) * p) / (√(N : ℝ) / √((N : ℝ) + 1)) =
        p / √(N : ℝ) := by
      field_simp [hN_pos.ne', hsqN_ne, hsqN1_ne]
      rw [Real.sq_sqrt hN_pos.le]
      ring
    rw [halg, abs_div, abs_of_pos (Real.sqrt_pos.mpr hN_pos)]
  have hemp : {ω : Ω | ε ≤ dist (√(N : ℝ) * (changeProbEst X N (k : ℝ≥0) ω - p))
        ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt *
          (∑ n ∈ Finset.range (N + 1),
            (changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω - p)) / s N ω)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      change ε ≤ _ at hω
      rw [hpt ω] at hω
      exact not_lt_of_ge hω hbias
  change 0 = P.real {ω : Ω | ε ≤ dist (√(N : ℝ) * (changeProbEst X N (k : ℝ≥0) ω - p))
      ((((N + 1 : ℕ) : ℝ))⁻¹.sqrt *
        (∑ n ∈ Finset.range (N + 1),
          (changeIndicatorAt X (n : ℝ≥0) (k : ℝ≥0) ω - p)) / s N ω)}
  rw [hemp, measureReal_empty]

/-- **Asymptotic normality of `\widehat{p}^{(N)}(k)` under polynomial autocorrelation decay**: for a
centered Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments,
`0 < Var[X 1; P]`, and `∃ β > 1 / 2, |incrAutocorr X P τ| * τ ^ β → 0`, for every `k ≥ 1`,
`√N * (changeProbEst X N k ω - changeProb X P k)` converges in distribution to
`gaussianReal 0 (changeProbAsympVar X P k).toNNReal`. -/
theorem tendstoInDistribution_changeProbEst
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hdecay : ∃ β > (1 / 2 : ℝ),
      Tendsto (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| * (τ : ℝ) ^ β) atTop (𝓝 0))
    {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        √(N : ℝ) * (changeProbEst X N (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (changeProbAsympVar X P (k : ℝ≥0)).toNNReal) :=
  tendstoInDistribution_changeProbEst_of_summable_sq_incrAutocorr hgp hX0 hmean hstat hvar1
    (summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero hdecay) hk

private lemma tendstoInDistribution_congr_target_law
    {J E Ω₁ Ω₂ : Type*} {Ω : J → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    [MeasurableSpace Ω₂] {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : J) → Ω i → E} {Z₁ : Ω₁ → E} {Z₂ : Ω₂ → E} {l : Filter J}
    (hZ₁ : AEMeasurable Z₁ P₁) (hZ₂ : AEMeasurable Z₂ P₂) (hmap : P₁.map Z₁ = P₂.map Z₂) :
    TendstoInDistribution X l Z₁ P P₁ ↔ TendstoInDistribution X l Z₂ P P₂ := by
  have hpm : (⟨P₁.map Z₁, inferInstance⟩ : ProbabilityMeasure E) = ⟨P₂.map Z₂, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨fun h ↦ ⟨h.forall_aemeasurable, hZ₂, hpm ▸ h.tendsto⟩,
    fun h ↦ ⟨h.forall_aemeasurable, hZ₁, hpm.symm ▸ h.tendsto⟩⟩

private lemma delta_hurstDelayEst
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {τ : ℝ≥0} {v : ℝ≥0}
    (hX : ∀ t : ℝ≥0, AEMeasurable (X t) P)
    (hp : changeProb X P τ ∈ Set.Ioo 0 1)
    (hdist : MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ √(N : ℝ) * (changeProbEst X N τ ω - changeProb X P τ))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 v)) :
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ √(N : ℝ) * (hurstDelayEst X N τ ω - hurstDelay X P τ))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 ((deriv hurstTransform (changeProb X P τ) ^ 2 * (v : ℝ)).toNNReal)) := by
  let p : ℝ := changeProb X P τ
  let d : ℝ := deriv hurstTransform p
  have hr : Tendsto (fun N : ℕ ↦ √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hgY : ∀ N : ℕ, AEMeasurable (fun ω ↦ hurstTransform (changeProbEst X N τ ω)) P :=
    fun N ↦ measurable_hurstTransform.comp_aemeasurable (aemeasurable_changeProbEst hX N τ)
  have hfderiv : HasFDerivAt hurstTransform (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) d) p :=
    ((hasDerivAt_hurstTransform hp).congr_deriv (deriv_hurstTransform_eq hp).symm).hasFDerivAt
  have hdelta :
      MeasureTheory.TendstoInDistribution
        (fun N : ℕ ↦ fun ω ↦ √(N : ℝ) * (hurstDelayEst X N τ ω - hurstDelay X P τ))
        atTop (fun ω' : ℝ ↦ d * ω') (fun _ ↦ P) (gaussianReal 0 v) := by
    simpa only [hurstDelayEst_apply, hurstDelay_apply, smul_eq_mul,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, mul_comm d, id_eq] using
      hdist.smul_sub_of_hasFDerivAt hr hgY hfderiv
  have hmul_law :
      HasLaw (fun ω' : ℝ ↦ d * ω') (gaussianReal 0 ((d ^ 2 * (v : ℝ)).toNNReal))
        (gaussianReal 0 v) := by
    have h1 := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 v)) d
    rw [mul_zero] at h1
    have hv_eq : NNReal.mk (d ^ 2) (sq_nonneg d) * v = (d ^ 2 * (v : ℝ)).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk,
        Real.coe_toNNReal _ (mul_nonneg (sq_nonneg d) v.coe_nonneg)]
    rwa [hv_eq] at h1
  have hid_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 ((d ^ 2 * (v : ℝ)).toNNReal))
      (gaussianReal 0 ((d ^ 2 * (v : ℝ)).toNNReal)) := HasLaw.id
  exact (tendstoInDistribution_congr_target_law hmul_law.aemeasurable hid_law.aemeasurable
    (hmul_law.map_eq.trans hid_law.map_eq.symm)).mp hdelta

/-- **Asymptotic normality of `\widehat{H}^{(N)}(k)` under square-summable autocorrelations**:
for a centered Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments,
`0 < Var[X 1; P]`, and `Summable (fun m : ℕ ↦ (incrAutocorr X P m) ^ 2)`, for every `k ≥ 1`,
`√N * (hurstDelayEst X N k ω - hurstDelay X P k)` converges in distribution to
`gaussianReal 0 (hurstDelayAsympVar X P k).toNNReal`. -/
theorem tendstoInDistribution_hurstDelayEst_of_summable_sq_incrAutocorr
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hsum_ac : Summable (fun m : ℕ ↦ (incrAutocorr X P (m : ℝ≥0)) ^ 2))
    {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        √(N : ℝ) * (hurstDelayEst X N (k : ℝ≥0) ω - hurstDelay X P (k : ℝ≥0)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (hurstDelayAsympVar X P (k : ℝ≥0)).toNNReal) := by
  have hzero : Tendsto (fun m : ℕ ↦ incrAutocorr X P (m : ℝ≥0)) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum_ac.tendsto_atTop_zero
    rw [Real.sqrt_zero] at hsqrt
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (hsqrt.congr fun m ↦ Real.sqrt_sq_eq_abs _)
  have hp : changeProb X P (k : ℝ≥0) ∈ Set.Ioo 0 1 :=
    changeProb_natCast_mem_Ioo_of_tendsto_incrAutocorr_zero hgp hX0 hmean hstat hvar1 hzero hk
  have hv_nonneg : 0 ≤ changeProbAsympVar X P (k : ℝ≥0) :=
    (summable_abs_cov_changeIndicatorAt_and_nonneg_changeProbAsympVar
      hgp hX0 hmean hstat hvar1 hsum_ac hk).2
  have hclt_p := tendstoInDistribution_changeProbEst_of_summable_sq_incrAutocorr
    hgp hX0 hmean hstat hvar1 hsum_ac hk
  have htr := delta_hurstDelayEst hgp.aemeasurable hp hclt_p
  have hv_eq : (deriv hurstTransform (changeProb X P (k : ℝ≥0)) ^ 2 *
      ((changeProbAsympVar X P (k : ℝ≥0)).toNNReal : ℝ)).toNNReal =
      (hurstDelayAsympVar X P (k : ℝ≥0)).toNNReal := by
    rw [Real.coe_toNNReal _ hv_nonneg, hurstDelayAsympVar_apply]
  rwa [hv_eq] at htr

/-- **Asymptotic normality of `\widehat{H}^{(N)}(k)` under polynomial autocorrelation decay**: for a
centered Gaussian process `X` with `X 0 =ᵐ[P] 0`, covariance-stationary unit increments,
`0 < Var[X 1; P]`, and `∃ β > 1 / 2, |incrAutocorr X P τ| * τ ^ β → 0`, for every `k ≥ 1`,
`√N * (hurstDelayEst X N k ω - hurstDelay X P k)` converges in distribution to
`gaussianReal 0 (hurstDelayAsympVar X P k).toNNReal`. -/
theorem tendstoInDistribution_hurstDelayEst
    {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hgp : IsGaussianProcess X P)
    (hX0 : X 0 =ᵐ[P] 0)
    (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hstat : ∀ τ t₁ t₂ : ℝ≥0,
      cov[X (t₁ + τ + 1) - X (t₁ + τ), X (t₁ + 1) - X t₁; P] =
        cov[X (t₂ + τ + 1) - X (t₂ + τ), X (t₂ + 1) - X t₂; P])
    (hvar1 : 0 < Var[X 1; P])
    (hdecay : ∃ β > (1 / 2 : ℝ),
      Tendsto (fun τ : ℝ≥0 ↦ |incrAutocorr X P τ| * (τ : ℝ) ^ β) atTop (𝓝 0))
    {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        √(N : ℝ) * (hurstDelayEst X N (k : ℝ≥0) ω - hurstDelay X P (k : ℝ≥0)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (hurstDelayAsympVar X P (k : ℝ≥0)).toNNReal) :=
  tendstoInDistribution_hurstDelayEst_of_summable_sq_incrAutocorr hgp hX0 hmean hstat hvar1
    (summable_sq_incrAutocorr_of_exists_gt_half_tendsto_zero hdecay) hk

/-- **Asymptotic normality of `\widehat{p}^{(N)}(k)` for fractional Brownian motion**
(`0 < H < 3 / 4`, `k ≥ 1`). -/
theorem tendstoInDistribution_changeProbEst_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH34 : H < 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦
        √(N : ℝ) * (changeProbEst X N (k : ℝ≥0) ω - changeProb X P (k : ℝ≥0)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (changeProbAsympVar X P (k : ℝ≥0)).toNNReal) :=
  tendstoInDistribution_changeProbEst_of_summable_sq_incrAutocorr
    hfbm.isGaussianProcess (hfbm.eval_zero_ae_eq_zero hH0) hfbm.integral_eval
    (covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hfbm)
    (variance_pos_of_isFractionalBrownianMotion hfbm hH0 one_pos)
    (summable_sq_incrAutocorr_of_isFractionalBrownianMotion hfbm hH0 hH34) hk

/-- **Asymptotic normality of `\widehat{H}^{(N)}(k)` for fractional Brownian motion**
(`0 < H < 3 / 4`, `k ≥ 1`): `√N * (hurstDelayEst X N k ω - H)` converges in distribution to
`gaussianReal 0 (hurstDelayAsympVar X P k).toNNReal`. -/
theorem tendstoInDistribution_hurstDelayEst_of_isFractionalBrownianMotion
    {H : ℝ} {X : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hfbm : IsFractionalBrownianMotion H X P) (hH0 : 0 < H) (hH34 : H < 3 / 4)
    {k : ℕ} (hk : 1 ≤ k) :
    MeasureTheory.TendstoInDistribution
      (fun N : ℕ ↦ fun ω ↦ √(N : ℝ) * (hurstDelayEst X N (k : ℝ≥0) ω - H))
      atTop (id : ℝ → ℝ) (fun _ ↦ P)
      (gaussianReal 0 (hurstDelayAsympVar X P (k : ℝ≥0)).toNNReal) := by
  have hk_pos : (0 : ℝ≥0) < (k : ℝ≥0) := Nat.cast_pos.mpr hk
  have hhd_eq : hurstDelay X P (k : ℝ≥0) = H :=
    hurstDelay_eq_of_isFractionalBrownianMotion hfbm hH0 hk_pos
  simpa only [hhd_eq] using
    tendstoInDistribution_hurstDelayEst_of_summable_sq_incrAutocorr
      hfbm.isGaussianProcess (hfbm.eval_zero_ae_eq_zero hH0) hfbm.integral_eval
      (covariance_unit_increment_shift_eq_of_isFractionalBrownianMotion hfbm)
      (variance_pos_of_isFractionalBrownianMotion hfbm hH0 one_pos)
      (summable_sq_incrAutocorr_of_isFractionalBrownianMotion hfbm hH0 hH34) hk

end AsymptoticNormality

end Papers.arxiv_2111_08661
