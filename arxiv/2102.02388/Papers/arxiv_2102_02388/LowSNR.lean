module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Michèle Wigger, "First- and
   Second-Moment Constrained Gaussian Channels", arXiv:2102.02388 (v1),
   https://arxiv.org/abs/2102.02388. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02388.ChannelModel

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Asymptotic Low-SNR Capacity and Active-Constraint Geometry

This module formalizes the asymptotic low-SNR capacity characterization and active-constraint
regime geometry for the peak-, first-moment-, and second-moment-constrained additive white
Gaussian noise channel in `arXiv:2102.02388v1`.

## Main declarations

* `Papers.arxiv_2102_02388.IsNormalizedConstrainedInput`,
  `Papers.arxiv_2102_02388.variance_le_of_isNormalizedConstrainedInput`: normalized input laws
  on $[0, 1]$ with $\mathbb{E}[T] \le \alpha_1$ and $\mathbb{E}[T^2] \le \alpha_2$, and the sharp
  variance bound $\mathrm{Var}(T) \le p^*(1 - p^*)$ with $p^* = \min\{\alpha_1, \alpha_2, 1/2\}$.
* `Papers.arxiv_2102_02388.binaryNormalizedMeasure`,
  `Papers.arxiv_2102_02388.lemma_low_binary`,
  `Papers.arxiv_2102_02388.sSup_variance_isNormalizedConstrainedInput_eq`: binary Bernoulli
  reduction on $\{0, 1\}$ and exact closed-form variance supremum.
* `Papers.arxiv_2102_02388.channelCapacity_div_sq_le_variance`,
  `Papers.arxiv_2102_02388.channelCapacity_div_sq_le_opt`: non-asymptotic Gaussian
  maximum-entropy converse bounds for all $A > 0$ and $\sigma > 0$.
* `Papers.arxiv_2102_02388.binaryScaledMeasure`,
  `Papers.arxiv_2102_02388.channelMutualInfo_binaryScaledMeasure_ge`: scaled on-off keying input
  law on $\{0, A\}$ and explicit non-asymptotic Donsker–Varadhan mutual information lower bound
  with $O(A^4 / \sigma^4)$ remainder.
* `Papers.arxiv_2102_02388.proposition_1_low_snr`,
  `Papers.arxiv_2102_02388.theorem_2_low_snr`: exact low-SNR limit
  $\lim_{A \downarrow 0} \mathsf{C}(\alpha_1, \alpha_2, A) / A^2 = p^*(1 - p^*) / (2\sigma^2)$.
* `Papers.arxiv_2102_02388.lowSNR_inactive_of_half_le`,
  `Papers.arxiv_2102_02388.lowSNR_firstMoment_active_only`,
  `Papers.arxiv_2102_02388.lowSNR_secondMoment_active_only`,
  `Papers.arxiv_2102_02388.lowSNR_both_active_on_diag`,
  `Papers.arxiv_2102_02388.strictMonoOn_mul_one_sub_div`,
  `Papers.arxiv_2102_02388.lowSNR_firstMoment_strictMono`,
  `Papers.arxiv_2102_02388.lowSNR_secondMoment_strictMono`,
  `Papers.arxiv_2102_02388.lowSNR_both_active_strictMono_diag`: low-SNR active-constraint
  classification and strict monotonicity in the active constraint(s).
* `Papers.arxiv_2102_02388.div_zeta_zero_left_two_lt_one`,
  `Papers.arxiv_2102_02388.sq_div_zeta_zero_left_one_lt_two`,
  `Papers.arxiv_2102_02388.sq_div_zeta_zero_right_one_lt_two`,
  `Papers.arxiv_2102_02388.div_zeta_zero_right_two_lt_one`,
  `Papers.arxiv_2102_02388.div_zeta_zero_left_one_lt_half`,
  `Papers.arxiv_2102_02388.lowSNR_secondMoment_active_on_highSNR_secondMoment_boundary`: strict
  geometric separation of the high-SNR boundary curves from the diagonal $\alpha_2 = \alpha_1$ and
  parabola $\alpha_2 = \alpha_1^2$.

## Source correspondence

* Section IV (`\label{prop:low}`, and Theorem 2 in
  `long_draft_v9_michele.tex`).
* Section VI and Figure 1 (`\label{fig:alpha12_plot}` in `long_draft_v9_michele.tex`).

## Formalization Notes

* In Section IV, the variational formula is written with the constraint
  $\frac{1}{2}\mathbb{E}[T^2] \le \alpha_2$ instead of $\mathbb{E}[T^2] \le \alpha_2$ and omits
  the noise factor $\frac{1}{2\sigma^2}$ on the right-hand side (which is also omitted in
  Theorem 2 and in `\label{lem:low}` where $\{0, A\}$ is written in place of $\{0, 1\}$). Both
  `proposition_1_low_snr` and `theorem_2_low_snr` formalize the repaired statements with
  $\mathbb{E}[T^2] \le \alpha_2$ and division by $2\sigma^2$.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_02388

/-! ### Normalized constrained inputs and binary Bernoulli reduction -/

section NormalizedInputs

/-- A Borel probability measure `ν` on `ℝ` is a normalized constrained input for `(α₁, α₂)` if
it is concentrated on `[0, 1]` and satisfies `E[T] ≤ α₁` and `E[T²] ≤ α₂`. -/
def IsNormalizedConstrainedInput (ν : Measure ℝ) (α₁ α₂ : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, t ∈ Set.Icc 0 1) ∧
    (∫ t, t ∂ν ≤ α₁) ∧ (∫ t, t ^ 2 ∂ν ≤ α₂)

/-- Definitional equivalence for `IsNormalizedConstrainedInput`. -/
@[simp, grind =]
theorem isNormalizedConstrainedInput_iff (ν : Measure ℝ) (α₁ α₂ : ℝ) :
    IsNormalizedConstrainedInput ν α₁ α₂ ↔
      IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, t ∈ Set.Icc 0 1) ∧
        (∫ t, t ∂ν ≤ α₁) ∧ (∫ t, t ^ 2 ∂ν ≤ α₂) :=
  Iff.rfl

theorem IsNormalizedConstrainedInput.isProbabilityMeasure {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : IsProbabilityMeasure ν :=
  h.1

theorem IsNormalizedConstrainedInput.ae_mem_Icc {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 1 :=
  h.2.1

theorem IsNormalizedConstrainedInput.integral_id_le {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : ∫ t, t ∂ν ≤ α₁ :=
  h.2.2.1

theorem IsNormalizedConstrainedInput.integral_sq_le {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : ∫ t, t ^ 2 ∂ν ≤ α₂ :=
  h.2.2.2

theorem IsNormalizedConstrainedInput.memLp_two {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : MemLp id 2 ν := by
  let _ := h.isProbabilityMeasure
  refine MemLp.of_bound aestronglyMeasurable_id 1 (h.ae_mem_Icc.mono fun t ht ↦ ?_)
  rw [id_eq, Real.norm_of_nonneg ht.1]
  exact ht.2

theorem IsNormalizedConstrainedInput.integrable_id {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : Integrable (fun t : ℝ ↦ t) ν := by
  let _ := h.isProbabilityMeasure
  exact h.memLp_two.integrable one_le_two

theorem IsNormalizedConstrainedInput.integrable_sq {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : Integrable (fun t : ℝ ↦ t ^ 2) ν := by
  let _ := h.isProbabilityMeasure
  exact h.memLp_two.integrable_sq

theorem IsNormalizedConstrainedInput.integral_id_nonneg {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) : 0 ≤ ∫ t, t ∂ν :=
  integral_nonneg_of_ae (h.ae_mem_Icc.mono fun _ ht ↦ ht.1)

theorem IsNormalizedConstrainedInput.integral_sq_le_integral_id {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) :
    ∫ t, t ^ 2 ∂ν ≤ ∫ t, t ∂ν := by
  refine integral_mono_ae h.integrable_sq h.integrable_id (h.ae_mem_Icc.mono fun t ht ↦ ?_)
  nlinarith [ht.1, ht.2]

private lemma variance_id_eq_integral_sq_sub {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (h2 : MemLp id 2 ν) :
    Var[id; ν] = ∫ t, t ^ 2 ∂ν - (∫ t, t ∂ν) ^ 2 := by
  have hsub := integral_sub_sq_eq_variance_add_sq h2 0
  simp only [sub_zero] at hsub
  linarith

private lemma mul_one_sub_le_mul_one_sub {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    x * (1 - x) ≤ y * (1 - y) := by
  have hdiff : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
  nlinarith

private lemma mul_one_sub_le_quarter (x : ℝ) : x * (1 - x) ≤ 1 / 4 := by
  nlinarith [sq_nonneg (x - 1 / 2)]

/-- Sharp variance upper bound for any normalized constrained input `ν` on `[0, 1]`:
`Var[id; ν] ≤ p * (1 - p)` where `p = min α₁ (min α₂ (1 / 2))`. -/
theorem variance_le_of_isNormalizedConstrainedInput {ν : Measure ℝ} {α₁ α₂ : ℝ}
    (h : IsNormalizedConstrainedInput ν α₁ α₂) :
    let p := min α₁ (min α₂ (1 / 2))
    Var[id; ν] ≤ p * (1 - p) := by
  let _ := h.isProbabilityMeasure
  set m : ℝ := ∫ t, t ∂ν
  set s : ℝ := ∫ t, t ^ 2 ∂ν
  have hvar : Var[id; ν] = s - m ^ 2 := variance_id_eq_integral_sq_sub h.memLp_two
  have hs_nn : 0 ≤ s := integral_nonneg fun _ ↦ sq_nonneg _
  have hsm : s ≤ m := h.integral_sq_le_integral_id
  have hm_le : m ≤ α₁ := h.integral_id_le
  have hs_le : s ≤ α₂ := h.integral_sq_le
  have hvar_m : Var[id; ν] ≤ m * (1 - m) := by nlinarith
  have hvar_s : Var[id; ν] ≤ s * (1 - s) := by
    have hsq : s ^ 2 ≤ m ^ 2 := sq_le_sq' (by linarith) hsm
    nlinarith
  dsimp only
  rcases le_total (1 / 2) α₁ with h1 | h1 <;> rcases le_total (1 / 2) α₂ with h2 | h2
  · rw [min_eq_right h2, min_eq_right h1]
    calc Var[id; ν] ≤ m * (1 - m) := hvar_m
      _ ≤ 1 / 4 := mul_one_sub_le_quarter m
      _ = (1 / 2 : ℝ) * (1 - 1 / 2) := by norm_num
  · rw [min_eq_left h2, min_eq_right (h2.trans h1)]
    exact hvar_s.trans (mul_one_sub_le_mul_one_sub hs_le h2)
  · rw [min_eq_right h2, min_eq_left h1]
    exact hvar_m.trans (mul_one_sub_le_mul_one_sub hm_le h1)
  · rw [min_eq_left h2]
    rcases le_total α₁ α₂ with h12 | h21
    · rw [min_eq_left h12]
      exact hvar_m.trans (mul_one_sub_le_mul_one_sub hm_le h1)
    · rw [min_eq_right h21]
      exact hvar_s.trans (mul_one_sub_le_mul_one_sub hs_le h2)

private lemma isProbabilityMeasure_twoDirac {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (x₀ x₁ : ℝ) :
    IsProbabilityMeasure ((ENNReal.ofReal a) • Measure.dirac x₀ +
      (ENNReal.ofReal b) • Measure.dirac x₁) := by
  refine ⟨?_⟩
  rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

private lemma integral_twoDirac (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (x₀ x₁ : ℝ)
    (g : ℝ → ℝ) :
    ∫ x, g x ∂(a • Measure.dirac x₀ + b • Measure.dirac x₁) =
      a.toReal * g x₀ + b.toReal * g x₁ := by
  rw [integral_add_measure ((integrable_dirac ENNReal.coe_lt_top).smul_measure ha)
      ((integrable_dirac ENNReal.coe_lt_top).smul_measure hb),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]

private lemma ae_mem_pair_twoDirac (a b : ℝ≥0∞) (x₀ x₁ : ℝ) :
    ∀ᵐ x ∂(a • Measure.dirac x₀ + b • Measure.dirac x₁), x ∈ ({x₀, x₁} : Set ℝ) := by
  rw [ae_iff]
  have hs : MeasurableSet ({x₀, x₁} : Set ℝ) := (measurableSet_singleton x₁).insert x₀
  change (a • Measure.dirac x₀ + b • Measure.dirac x₁) ({x₀, x₁} : Set ℝ)ᶜ = 0
  rw [add_apply, smul_apply, smul_apply,
    Measure.dirac_apply' _ hs.compl, Measure.dirac_apply' _ hs.compl]
  simp

/-- Binary Bernoulli probability measure on `{0, 1}` assigning mass `1 - p` to `0` and mass `p`
to `1`. -/
noncomputable def binaryNormalizedMeasure (p : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 - p)) • Measure.dirac 0 + (ENNReal.ofReal p) • Measure.dirac 1

/-- Definitional unfolding of `binaryNormalizedMeasure`. -/
theorem binaryNormalizedMeasure_def (p : ℝ) :
    binaryNormalizedMeasure p =
      (ENNReal.ofReal (1 - p)) • Measure.dirac 0 + (ENNReal.ofReal p) • Measure.dirac 1 :=
  rfl

/-- `binaryNormalizedMeasure p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_binaryNormalizedMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (binaryNormalizedMeasure p) :=
  isProbabilityMeasure_twoDirac (sub_nonneg.mpr hp1) hp0 (by ring) 0 1

/-- `binaryNormalizedMeasure p` is concentrated on `{0, 1}` for every `p : ℝ`. -/
theorem ae_mem_pair_binaryNormalizedMeasure (p : ℝ) :
    ∀ᵐ t ∂binaryNormalizedMeasure p, t ∈ ({0, 1} : Set ℝ) :=
  ae_mem_pair_twoDirac (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) 0 1

/-- `binaryNormalizedMeasure p` is concentrated on `[0, 1]` for every `p : ℝ`. -/
theorem ae_mem_Icc_binaryNormalizedMeasure (p : ℝ) :
    ∀ᵐ t ∂binaryNormalizedMeasure p, t ∈ Set.Icc 0 1 := by
  filter_upwards [ae_mem_pair_binaryNormalizedMeasure p] with t ht
  rcases ht with rfl | rfl <;> simp

/-- Expectation of `id` under `binaryNormalizedMeasure p` is `p` when `0 ≤ p ≤ 1`. -/
@[simp, grind =]
theorem integral_id_binaryNormalizedMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ t, t ∂binaryNormalizedMeasure p = p := by
  rw [binaryNormalizedMeasure_def,
    integral_twoDirac _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top 0 1 (fun t ↦ t),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]
  ring

/-- Second moment of `id` under `binaryNormalizedMeasure p` is `p` when `0 ≤ p ≤ 1`. -/
@[simp, grind =]
theorem integral_sq_binaryNormalizedMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∫ t, t ^ 2 ∂binaryNormalizedMeasure p = p := by
  rw [binaryNormalizedMeasure_def,
    integral_twoDirac _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top 0 1 (fun t ↦ t ^ 2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]
  ring

/-- Variance of `id` under `binaryNormalizedMeasure p` is `p * (1 - p)` when `0 ≤ p ≤ 1`. -/
@[simp, grind =]
theorem variance_binaryNormalizedMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Var[id; binaryNormalizedMeasure p] = p * (1 - p) := by
  let _ := isProbabilityMeasure_binaryNormalizedMeasure hp0 hp1
  have h2 : MemLp id 2 (binaryNormalizedMeasure p) :=
    MemLp.of_bound aestronglyMeasurable_id 1
      ((ae_mem_Icc_binaryNormalizedMeasure p).mono fun t ht ↦ by
        rw [id_eq, Real.norm_of_nonneg ht.1]; exact ht.2)
  rw [variance_id_eq_integral_sq_sub h2, integral_sq_binaryNormalizedMeasure hp0 hp1,
    integral_id_binaryNormalizedMeasure hp0 hp1]
  ring

/-- `binaryNormalizedMeasure p` is a normalized constrained input for `(α₁, α₂)` whenever
`0 ≤ p ≤ 1`, `p ≤ α₁`, and `p ≤ α₂`. -/
theorem isNormalizedConstrainedInput_binaryNormalizedMeasure {p α₁ α₂ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpα₁ : p ≤ α₁) (hpα₂ : p ≤ α₂) :
    IsNormalizedConstrainedInput (binaryNormalizedMeasure p) α₁ α₂ :=
  ⟨isProbabilityMeasure_binaryNormalizedMeasure hp0 hp1,
    ae_mem_Icc_binaryNormalizedMeasure p,
    (integral_id_binaryNormalizedMeasure hp0 hp1).trans_le hpα₁,
    (integral_sq_binaryNormalizedMeasure hp0 hp1).trans_le hpα₂⟩

private lemma normalizedVarianceSet_nonempty {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
      (∀ᵐ t ∂ν, t ∈ ({0, 1} : Set ℝ)) ∧ v = Var[id; ν] }.Nonempty :=
  ⟨0, binaryNormalizedMeasure 0,
    isNormalizedConstrainedInput_binaryNormalizedMeasure le_rfl zero_le_one hα₁ hα₂,
    ae_mem_pair_binaryNormalizedMeasure 0,
    by rw [variance_binaryNormalizedMeasure le_rfl zero_le_one]; ring⟩

private lemma normalizedVarianceSet_bddAbove (α₁ α₂ : ℝ) :
    BddAbove { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
      v = Var[id; ν] } :=
  ⟨1 / 4, fun _ ⟨_, hν, hv⟩ ↦
    hv ▸ (variance_le_of_isNormalizedConstrainedInput hν).trans (mul_one_sub_le_quarter _)⟩

/-- Binary reduction for normalized constrained inputs: the variance supremum over `[0, 1]`
equals the variance supremum over binary laws supported on `{0, 1}`. -/
theorem lemma_low_binary {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧ v = Var[id; ν] } =
      sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
        (∀ᵐ t ∂ν, t ∈ ({0, 1} : Set ℝ)) ∧ v = Var[id; ν] } := by
  obtain ⟨v₀, ν₀, hν₀, hpair₀, hv₀⟩ := normalizedVarianceSet_nonempty hα₁ hα₂
  have hne_lhs : { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
      v = Var[id; ν] }.Nonempty := ⟨v₀, ν₀, hν₀, hv₀⟩
  have hne_rhs : { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
      (∀ᵐ t ∂ν, t ∈ ({0, 1} : Set ℝ)) ∧ v = Var[id; ν] }.Nonempty :=
    ⟨v₀, ν₀, hν₀, hpair₀, hv₀⟩
  have hbdd_rhs : BddAbove { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
      (∀ᵐ t ∂ν, t ∈ ({0, 1} : Set ℝ)) ∧ v = Var[id; ν] } :=
    ⟨1 / 4, fun _ ⟨_, hν, _, hv⟩ ↦
      hv ▸ (variance_le_of_isNormalizedConstrainedInput hν).trans (mul_one_sub_le_quarter _)⟩
  refine le_antisymm ?_ (csSup_le_csSup (normalizedVarianceSet_bddAbove α₁ α₂) hne_rhs
    fun _ ⟨ν, hν, _, hv⟩ ↦ ⟨ν, hν, hv⟩)
  refine csSup_le hne_lhs fun v ⟨ν, hν, hv⟩ ↦ ?_
  let _ := hν.isProbabilityMeasure
  set p : ℝ := ∫ t, t ^ 2 ∂ν
  have hp0 : 0 ≤ p := integral_nonneg fun _ ↦ sq_nonneg _
  have hp_id : p ≤ ∫ t, t ∂ν := hν.integral_sq_le_integral_id
  have hp1 : p ≤ 1 := by
    calc p ≤ ∫ t, t ∂ν := hp_id
      _ ≤ ∫ _, (1 : ℝ) ∂ν :=
          integral_mono_ae hν.integrable_id (integrable_const 1)
            (hν.ae_mem_Icc.mono fun _ ht ↦ ht.2)
      _ = 1 := by simp
  have hbin : IsNormalizedConstrainedInput (binaryNormalizedMeasure p) α₁ α₂ :=
    isNormalizedConstrainedInput_binaryNormalizedMeasure hp0 hp1 (hp_id.trans hν.integral_id_le)
      hν.integral_sq_le
  have hvar_le : v ≤ Var[id; binaryNormalizedMeasure p] := by
    rw [hv, variance_id_eq_integral_sq_sub hν.memLp_two,
      variance_binaryNormalizedMeasure hp0 hp1]
    have hsq : p ^ 2 ≤ (∫ t, t ∂ν) ^ 2 := sq_le_sq' (by linarith) hp_id
    change p - (∫ t, t ∂ν) ^ 2 ≤ p * (1 - p)
    nlinarith
  exact hvar_le.trans (le_csSup hbdd_rhs
    ⟨binaryNormalizedMeasure p, hbin, ae_mem_pair_binaryNormalizedMeasure p, rfl⟩)

/-- Closed-form variance supremum over normalized constrained inputs for `0 ≤ α₁, 0 ≤ α₂`. -/
theorem sSup_variance_isNormalizedConstrainedInput_eq_of_nonneg {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    let p := min α₁ (min α₂ (1 / 2))
    sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
      v = Var[id; ν] } = p * (1 - p) := by
  set p : ℝ := min α₁ (min α₂ (1 / 2))
  have hp0 : 0 ≤ p := le_min hα₁ (le_min hα₂ (by norm_num))
  have hp1 : p ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hpα₁ : p ≤ α₁ := min_le_left _ _
  have hpα₂ : p ≤ α₂ := (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨v₀, ν₀, hν₀, _, hv₀⟩ := normalizedVarianceSet_nonempty hα₁ hα₂
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨v₀, ν₀, hν₀, hv₀⟩ fun _ ⟨ν, hν, hv⟩ ↦ ?_
    exact hv ▸ variance_le_of_isNormalizedConstrainedInput hν
  · refine le_csSup (normalizedVarianceSet_bddAbove α₁ α₂)
      ⟨binaryNormalizedMeasure p,
        isNormalizedConstrainedInput_binaryNormalizedMeasure hp0 hp1 hpα₁ hpα₂,
        (variance_binaryNormalizedMeasure hp0 hp1).symm⟩

/-- Closed-form variance supremum over normalized constrained inputs for `0 < α₁, 0 < α₂`. -/
theorem sSup_variance_isNormalizedConstrainedInput_eq {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    let p := min α₁ (min α₂ (1 / 2))
    sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
      v = Var[id; ν] } = p * (1 - p) :=
  sSup_variance_isNormalizedConstrainedInput_eq_of_nonneg hα₁.le hα₂.le

end NormalizedInputs

/-! ### Non-asymptotic Gaussian maximum-entropy converse -/

section LowSNRConverse

private lemma memLp_id_two_conv_gaussian' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (σ : ℝ) :
    MemLp id 2 (μ ∗ gaussianReal 0 (gaussianVar σ)) := by
  have hfst : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (μ.prod (gaussianReal 0 (gaussianVar σ))) :=
    h2.comp_measurePreserving measurePreserving_fst
  have hsnd : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (μ.prod (gaussianReal 0 (gaussianVar σ))) :=
    (memLp_id_gaussianReal (μ := 0) (v := gaussianVar σ) 2).comp_measurePreserving
      measurePreserving_snd
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact hfst.add hsnd

private lemma variance_conv_gaussian (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (σ : ℝ) :
    Var[id; μ ∗ gaussianReal 0 (gaussianVar σ)] = Var[id; μ] + σ ^ 2 := by
  have h2_conv : MemLp id 2 (μ ∗ gaussianReal 0 (gaussianVar σ)) :=
    memLp_id_two_conv_gaussian' μ h2 σ
  have hx1 : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := h2.integrable_sq
  have hz1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 (gaussianVar σ)) :=
    (memLp_id_gaussianReal (μ := 0) (v := gaussianVar σ) 2).integrable one_le_two
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 (gaussianVar σ)) :=
    (memLp_id_gaussianReal (μ := 0) (v := gaussianVar σ) 2).integrable_sq
  have hm_conv : ∫ y, y ∂(μ ∗ gaussianReal 0 (gaussianVar σ)) = ∫ x, x ∂μ := by
    have hm1 : Integrable (fun p : ℝ × ℝ ↦ p.1 * (1 : ℝ))
        (μ.prod (gaussianReal 0 (gaussianVar σ))) := by
      simpa using hx1.mul_prod (integrable_const (1 : ℝ))
    have hm2 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2)
        (μ.prod (gaussianReal 0 (gaussianVar σ))) := by
      simpa using (integrable_const (1 : ℝ)).mul_prod hz1
    rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
    simp_rw [show ∀ p : ℝ × ℝ, p.1 + p.2 = p.1 * 1 + 1 * p.2 from fun _ ↦ by ring]
    rw [integral_add hm1 hm2, integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z),
      integral_id_gaussianReal]
    simp
  have hsq_conv : ∫ y, y ^ 2 ∂(μ ∗ gaussianReal 0 (gaussianVar σ)) =
      (∫ x, x ^ 2 ∂μ) + σ ^ 2 := by
    have hfx2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * 1)
        (μ.prod (gaussianReal 0 (gaussianVar σ))) := by
      simpa using hx2.mul_prod (integrable_const (1 : ℝ))
    have hfz2 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2 ^ 2)
        (μ.prod (gaussianReal 0 (gaussianVar σ))) := by
      simpa using (integrable_const (1 : ℝ)).mul_prod hz2
    have hcross : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2))
        (μ.prod (gaussianReal 0 (gaussianVar σ))) :=
      (hx1.mul_prod hz1).const_mul 2
    rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
    simp_rw [show ∀ p : ℝ × ℝ, (p.1 + p.2) ^ 2 =
      (p.1 ^ 2 * 1 + 1 * p.2 ^ 2) + 2 * (p.1 * p.2) from fun _ ↦ by ring]
    rw [integral_add (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 * 1 + 1 * p.2 ^ 2)
        (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (hfx2.add hfz2) hcross,
      integral_add (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 * 1) (g := fun p : ℝ × ℝ ↦ 1 * p.2 ^ 2)
        hfx2 hfz2,
      integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
      integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z ^ 2),
      integral_const_mul, integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun z : ℝ ↦ z),
      integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal, coe_gaussianVar]
    simp
  rw [variance_id_eq_integral_sq_sub h2_conv, variance_id_eq_integral_sq_sub h2,
    hm_conv, hsq_conv]
  ring

/-- Non-asymptotic Gaussian maximum-entropy upper bound on `channelCapacity σ α₁ α₂ A / A ^ 2`
in terms of the normalized variance supremum for all `A > 0` and `σ > 0`. -/
theorem channelCapacity_div_sq_le_variance {σ α₁ α₂ A : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    channelCapacity σ α₁ α₂ A / A ^ 2 ≤
      (sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
        v = Var[id; ν] }) / (2 * σ ^ 2) := by
  set S : ℝ := sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
    v = Var[id; ν] }
  have hS_nn : 0 ≤ S := by
    have h0 : (0 : ℝ) ∈ { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
        v = Var[id; ν] } :=
      ⟨binaryNormalizedMeasure 0,
        isNormalizedConstrainedInput_binaryNormalizedMeasure le_rfl zero_le_one hα₁ hα₂,
        by rw [variance_binaryNormalizedMeasure le_rfl zero_le_one]; ring⟩
    exact le_csSup (normalizedVarianceSet_bddAbove α₁ α₂) h0
  rw [div_le_iff₀ (sq_pos_of_pos hA)]
  refine channelCapacity_le hA.le hα₁ hα₂ fun μ hμ ↦ ?_
  let _ := hμ.isProbabilityMeasure
  set ν : Measure ℝ := μ.map (fun x : ℝ ↦ x / A)
  have hν_prob : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_icc : ∀ᵐ t ∂ν, t ∈ Set.Icc 0 1 := by
    simp only [mem_Icc]
    rw [ae_map_iff (by fun_prop : Measurable (fun x : ℝ ↦ x / A)).aemeasurable measurableSet_Icc]
    exact hμ.ae_mem_Icc.mono fun x hx ↦ ⟨div_nonneg hx.1 hA.le, div_le_one_of_le₀ hx.2 hA.le⟩
  have hν_id : ∫ t, t ∂ν = (∫ x, x ∂μ) / A := by
    rw [integral_map (by fun_prop : Measurable (fun x : ℝ ↦ x / A)).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t) _), integral_div]
  have hν_sq : ∫ t, t ^ 2 ∂ν = (∫ x, x ^ 2 ∂μ) / A ^ 2 := by
    rw [integral_map (by fun_prop : Measurable (fun x : ℝ ↦ x / A)).aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun t : ℝ ↦ t ^ 2) _)]
    simp_rw [div_pow]
    rw [integral_div]
  have hν : IsNormalizedConstrainedInput ν α₁ α₂ :=
    ⟨hν_prob, hν_icc,
      hν_id ▸ div_le_of_le_mul₀ hA.le hα₁ hμ.integral_id_le,
      hν_sq ▸ div_le_of_le_mul₀ (sq_nonneg A) hα₂ hμ.integral_sq_le⟩
  have hvar_eq : Var[id; μ] = A ^ 2 * Var[id; ν] := by
    rw [variance_id_eq_integral_sq_sub (hμ.memLp_two hA.le),
      variance_id_eq_integral_sq_sub hν.memLp_two, hν_id, hν_sq]
    field_simp [hA.ne']
  have hvar_ν_le : Var[id; ν] ≤ S :=
    le_csSup (normalizedVarianceSet_bddAbove α₁ α₂) ⟨ν, hν, rfl⟩
  have hvar_μ_le : Var[id; μ] ≤ A ^ 2 * S := by
    rw [hvar_eq]
    exact mul_le_mul_of_nonneg_left hvar_ν_le (sq_nonneg A)
  obtain ⟨_, hdiff_top, hdiff_bot, hmi_eq⟩ :=
    toReal_channelMutualInfo_gaussianChannelKernel_eq_diffEntropy μ (hμ.memLp_two hA.le) hσ
  set Y_law : Measure ℝ := μ ∗ gaussianReal 0 (gaussianVar σ)
  have hvar_Y : Var[id; Y_law] ≤ A ^ 2 * S + σ ^ 2 := by
    rw [variance_conv_gaussian μ (hμ.memLp_two hA.le) σ]
    linarith
  set v₀_val : ℝ := A ^ 2 * S + σ ^ 2
  have hv₀_pos : 0 < v₀_val := by positivity
  have hdiff_le_ereal := diffEntropy_le_of_variance_le
    (memLp_id_two_conv_gaussian' μ (hμ.memLp_two hA.le) σ) hv₀_pos hvar_Y
  have hdiff_le :
      (diffEntropy Y_law).toReal ≤ 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * v₀_val) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hdiff_top hdiff_bot]
    exact hdiff_le_ereal
  have hv₀_eq : 2 * Real.pi * Real.exp 1 * v₀_val =
      (2 * Real.pi * Real.exp 1 * σ ^ 2) * (1 + A ^ 2 * S / σ ^ 2) := by
    dsimp only [v₀_val]
    field_simp [hσ.ne']
    ring
  rw [hv₀_eq, Real.log_mul (by positivity) (by positivity)] at hdiff_le
  have hlog1 : Real.log (1 + A ^ 2 * S / σ ^ 2) ≤ A ^ 2 * S / σ ^ 2 :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by ring)
  rw [hmi_eq]
  have halg : 2⁻¹ * (A ^ 2 * S / σ ^ 2) = S / (2 * σ ^ 2) * A ^ 2 := by ring
  linarith

/-- Closed-form non-asymptotic Gaussian maximum-entropy upper bound on
`channelCapacity σ α₁ α₂ A / A ^ 2` for all `A > 0` and `σ > 0`. -/
theorem channelCapacity_div_sq_le_opt {σ α₁ α₂ A : ℝ}
    (hA : 0 < A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    channelCapacity σ α₁ α₂ A / A ^ 2 ≤
      (min α₁ (min α₂ (1 / 2)) * (1 - min α₁ (min α₂ (1 / 2)))) / (2 * σ ^ 2) := by
  have h := channelCapacity_div_sq_le_variance hA hσ hα₁ hα₂
  rwa [sSup_variance_isNormalizedConstrainedInput_eq_of_nonneg hα₁ hα₂] at h

end LowSNRConverse

/-! ### Scaled on-off keying achievability via Donsker–Varadhan -/

section LowSNRAchievability

/-- Scaled binary on-off keying input law assigning mass `1 - p` to `0` and mass `p` to `A`. -/
noncomputable def binaryScaledMeasure (p A : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (1 - p)) • Measure.dirac 0 + (ENNReal.ofReal p) • Measure.dirac A

/-- Definitional unfolding of `binaryScaledMeasure`. -/
theorem binaryScaledMeasure_def (p A : ℝ) :
    binaryScaledMeasure p A =
      (ENNReal.ofReal (1 - p)) • Measure.dirac 0 + (ENNReal.ofReal p) • Measure.dirac A :=
  rfl

/-- `binaryScaledMeasure p A` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_binaryScaledMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : ℝ) :
    IsProbabilityMeasure (binaryScaledMeasure p A) :=
  isProbabilityMeasure_twoDirac (sub_nonneg.mpr hp1) hp0 (by ring) 0 A

/-- `binaryScaledMeasure p A` is concentrated on `{0, A}`. -/
theorem ae_mem_pair_binaryScaledMeasure (p A : ℝ) :
    ∀ᵐ x ∂binaryScaledMeasure p A, x ∈ ({0, A} : Set ℝ) :=
  ae_mem_pair_twoDirac (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) 0 A

/-- `binaryScaledMeasure p A` is concentrated on `[0, A]` when `0 ≤ A`. -/
theorem ae_mem_Icc_binaryScaledMeasure (p : ℝ) {A : ℝ} (hA : 0 ≤ A) :
    ∀ᵐ x ∂binaryScaledMeasure p A, x ∈ Set.Icc 0 A := by
  filter_upwards [ae_mem_pair_binaryScaledMeasure p A] with x hx
  rcases hx with rfl | rfl
  · exact ⟨le_rfl, hA⟩
  · exact ⟨hA, le_rfl⟩

/-- First moment of `binaryScaledMeasure p A` is `p * A` when `0 ≤ p ≤ 1`. -/
@[simp, grind =]
theorem integral_id_binaryScaledMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : ℝ) :
    ∫ x, x ∂binaryScaledMeasure p A = p * A := by
  rw [binaryScaledMeasure_def,
    integral_twoDirac _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top 0 A (fun x ↦ x),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]
  ring

/-- Second moment of `binaryScaledMeasure p A` is `p * A ^ 2` when `0 ≤ p ≤ 1`. -/
@[simp, grind =]
theorem integral_sq_binaryScaledMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : ℝ) :
    ∫ x, x ^ 2 ∂binaryScaledMeasure p A = p * A ^ 2 := by
  rw [binaryScaledMeasure_def,
    integral_twoDirac _ _ ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top 0 A (fun x ↦ x ^ 2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]
  ring

/-- `binaryScaledMeasure p A` satisfies `IsMomentConstrainedInput (binaryScaledMeasure p A) α₁ α₂ A`
when `0 < A`, `0 ≤ p ≤ 1`, `p ≤ α₁`, and `p ≤ α₂`. -/
theorem isMomentConstrainedInput_binaryScaledMeasure {p α₁ α₂ A : ℝ}
    (hA : 0 < A) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hpα₁ : p ≤ α₁) (hpα₂ : p ≤ α₂) :
    IsMomentConstrainedInput (binaryScaledMeasure p A) α₁ α₂ A :=
  ⟨isProbabilityMeasure_binaryScaledMeasure hp0 hp1 A,
    ae_mem_Icc_binaryScaledMeasure p hA.le,
    (integral_id_binaryScaledMeasure hp0 hp1 A).trans_le
      (mul_le_mul_of_nonneg_right hpα₁ hA.le),
    (integral_sq_binaryScaledMeasure hp0 hp1 A).trans_le
      (mul_le_mul_of_nonneg_right hpα₂ (sq_nonneg A))⟩

private lemma integrable_and_integral_exp_mul_gaussianReal (m : ℝ) {σ : ℝ} (hσ : 0 < σ) (c : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (c * y)) (gaussianReal m (gaussianVar σ)) ∧
      ∫ y, Real.exp (c * y) ∂gaussianReal m (gaussianVar σ) =
        Real.exp (c * m + c ^ 2 * σ ^ 2 / 2) := by
  set v : ℝ≥0 := gaussianVar σ
  have hv : v ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  have hint_pdf (μ₀ : ℝ) : Integrable (gaussianPDFReal μ₀ v) volume := by
    simpa using (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := μ₀) (v := v) hv).mp (integrable_const (1 : ℝ))
  have hpdf_eq : ∀ y : ℝ,
      gaussianPDFReal m v y * Real.exp (c * y) =
        Real.exp (c * m + c ^ 2 * σ ^ 2 / 2) * gaussianPDFReal (m + c * σ ^ 2) v y := by
    intro y
    simp only [gaussianPDFReal_def]
    have hv_eq : (v : ℝ) = σ ^ 2 := rfl
    rw [hv_eq, mul_comm (Real.exp (c * m + c ^ 2 * σ ^ 2 / 2)), mul_assoc,
      mul_assoc (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [hσ.ne']
    ring
  have hint_prod : Integrable (fun y : ℝ ↦ gaussianPDFReal m v y • Real.exp (c * y)) volume := by
    simp_rw [smul_eq_mul, hpdf_eq]
    exact (hint_pdf (m + c * σ ^ 2)).const_mul _
  have hint : Integrable (fun y : ℝ ↦ Real.exp (c * y)) (gaussianReal m v) :=
    (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := m) (v := v) hv).mpr hint_prod
  refine ⟨hint, ?_⟩
  rw [integral_gaussianReal_eq_integral_smul hv]
  simp_rw [smul_eq_mul, hpdf_eq, integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]

private lemma exp_sub_one_sub_le_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u - 1 - u ≤ u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 2, u ^ m / (m.factorial : ℝ)) = 1 + u := by
    simp [Finset.sum_range_succ]
  rw [hsum] at hb
  have hle : Real.exp u - (1 + u) ≤ u ^ 2 * (3 / (2 * 2)) :=
    (le_abs_self _).trans (by simpa using hb)
  nlinarith [sq_nonneg u]

private lemma compProd_twoDirac (a b : ℝ≥0∞) (x₀ x₁ : ℝ) (κ : Kernel ℝ ℝ) [IsMarkovKernel κ] :
    (a • Measure.dirac x₀ + b • Measure.dirac x₁) ⊗ₘ κ =
      a • ((κ x₀).map (Prod.mk x₀)) + b • ((κ x₁).map (Prod.mk x₁)) := by
  ext s hs
  have hm : Measurable fun x : ℝ ↦ κ x (Prod.mk x ⁻¹' s) :=
    Kernel.measurable_kernel_prodMk_left' (η := κ.prodMkLeft Unit) hs ()
  rw [Measure.compProd_apply hs, add_apply, smul_apply, smul_apply,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hm, lintegral_dirac' _ hm,
    Measure.map_apply measurable_prodMk_left hs, Measure.map_apply measurable_prodMk_left hs]

private lemma prod_twoDirac_left (a b : ℝ≥0∞) (x₀ x₁ : ℝ) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    (a • Measure.dirac x₀ + b • Measure.dirac x₁).prod ν =
      a • (ν.map (Prod.mk x₀)) + b • (ν.map (Prod.mk x₁)) := by
  ext s hs
  rw [Measure.prod_apply hs, add_apply, smul_apply, smul_apply,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    lintegral_dirac' _ (measurable_measure_prodMk_left hs),
    Measure.map_apply measurable_prodMk_left hs, Measure.map_apply measurable_prodMk_left hs]

private lemma comp_gaussianChannelKernel_binaryScaledMeasure (p A σ : ℝ) :
    gaussianChannelKernel σ ∘ₘ binaryScaledMeasure p A =
      (ENNReal.ofReal (1 - p)) • gaussianReal 0 (gaussianVar σ) +
        (ENNReal.ofReal p) • gaussianReal A (gaussianVar σ) := by
  ext s hs
  rw [Measure.bind_apply hs (gaussianChannelKernel σ).aemeasurable, binaryScaledMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ (Kernel.measurable_coe _ hs),
    lintegral_dirac' _ (Kernel.measurable_coe _ hs)]
  simp [gaussianChannelKernel_apply]

private lemma binary_dv_algebra (p t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 4) :
    p * (1 - p) * t / 2 - 4 * t ^ 2 ≤
      p * (1 - p) * t -
        ((1 - p) ^ 2 * (Real.exp ((p ^ 2 / 2) * t) - 1) +
          (1 - p) * p * (Real.exp ((p ^ 2 / 2 - p) * t) - 1) +
          p * (1 - p) * (Real.exp (((1 - p) ^ 2 / 2) * t) - 1) +
          p ^ 2 * (Real.exp (((1 - p) + (1 - p) ^ 2 / 2) * t) - 1)) := by
  have hp_sq : p ^ 2 ≤ 1 := by nlinarith
  have hq_sq : (1 - p) ^ 2 ≤ 1 := by nlinarith
  have hc00_nn : 0 ≤ p ^ 2 / 2 := by positivity
  have hc00_le : p ^ 2 / 2 ≤ 1 := by linarith
  have hc01_abs : |p ^ 2 / 2 - p| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hc01_sq : (p ^ 2 / 2 - p) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) hc01_abs
  have hc10_nn : 0 ≤ (1 - p) ^ 2 / 2 := by positivity
  have hc10_le : (1 - p) ^ 2 / 2 ≤ 1 := by linarith
  have hc11_nn : 0 ≤ (1 - p) + (1 - p) ^ 2 / 2 := by positivity
  have hc11_le : (1 - p) + (1 - p) ^ 2 / 2 ≤ 2 := by linarith
  have hu00_abs : |(p ^ 2 / 2) * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hc00_nn ht0)]
    nlinarith
  have hu01_abs : |(p ^ 2 / 2 - p) * t| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ht0]
    nlinarith
  have hu10_abs : |((1 - p) ^ 2 / 2) * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hc10_nn ht0)]
    nlinarith
  have hu11_abs : |((1 - p) + (1 - p) ^ 2 / 2) * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg hc11_nn ht0)]
    nlinarith
  have hb00 := exp_sub_one_sub_le_sq hu00_abs
  have hb01 := exp_sub_one_sub_le_sq hu01_abs
  have hb10 := exp_sub_one_sub_le_sq hu10_abs
  have hb11 := exp_sub_one_sub_le_sq hu11_abs
  have ht_sq_nn : 0 ≤ t ^ 2 := sq_nonneg t
  have hu00_sq : ((p ^ 2 / 2) * t) ^ 2 ≤ 4 * t ^ 2 := by
    have h1 : (p ^ 2 / 2) ^ 2 ≤ 4 := by nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h1 ht_sq_nn
  have hu01_sq : ((p ^ 2 / 2 - p) * t) ^ 2 ≤ 4 * t ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (hc01_sq.trans (by norm_num)) ht_sq_nn
  have hu10_sq : (((1 - p) ^ 2 / 2) * t) ^ 2 ≤ 4 * t ^ 2 := by
    have h1 : ((1 - p) ^ 2 / 2) ^ 2 ≤ 4 := by nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h1 ht_sq_nn
  have hu11_sq : (((1 - p) + (1 - p) ^ 2 / 2) * t) ^ 2 ≤ 4 * t ^ 2 := by
    have h1 : ((1 - p) + (1 - p) ^ 2 / 2) ^ 2 ≤ 4 := by nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h1 ht_sq_nn
  have hw1 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
  have hw2 : 0 ≤ (1 - p) * p := mul_nonneg (sub_nonneg.mpr hp1) hp0
  have hw3 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (sub_nonneg.mpr hp1)
  have hw4 : 0 ≤ p ^ 2 := sq_nonneg _
  have h1 : (1 - p) ^ 2 * (Real.exp ((p ^ 2 / 2) * t) - 1) ≤
      (1 - p) ^ 2 * ((p ^ 2 / 2) * t + 4 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hw1
  have h2 : (1 - p) * p * (Real.exp ((p ^ 2 / 2 - p) * t) - 1) ≤
      (1 - p) * p * ((p ^ 2 / 2 - p) * t + 4 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hw2
  have h3 : p * (1 - p) * (Real.exp (((1 - p) ^ 2 / 2) * t) - 1) ≤
      p * (1 - p) * (((1 - p) ^ 2 / 2) * t + 4 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hw3
  have h4 : p ^ 2 * (Real.exp (((1 - p) + (1 - p) ^ 2 / 2) * t) - 1) ≤
      p ^ 2 * (((1 - p) + (1 - p) ^ 2 / 2) * t + 4 * t ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hw4
  have hsum_id : (1 - p) ^ 2 * ((p ^ 2 / 2) * t + 4 * t ^ 2) +
      (1 - p) * p * ((p ^ 2 / 2 - p) * t + 4 * t ^ 2) +
      p * (1 - p) * (((1 - p) ^ 2 / 2) * t + 4 * t ^ 2) +
      p ^ 2 * (((1 - p) + (1 - p) ^ 2 / 2) * t + 4 * t ^ 2) =
      p * (1 - p) * t / 2 + 4 * t ^ 2 := by
    ring
  linarith

/-- Non-asymptotic Donsker–Varadhan mutual information lower bound for `binaryScaledMeasure p A`
across `gaussianChannelKernel σ` when `0 < A ≤ σ / 2`. -/
theorem channelMutualInfo_binaryScaledMeasure_ge {p A σ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hσ : 0 < σ) (hA0 : 0 < A) (hA1 : A ≤ σ / 2) :
    p * (1 - p) / (2 * σ ^ 2) - 4 / σ ^ 4 * A ^ 2 ≤
      (channelMutualInfo (binaryScaledMeasure p A) (gaussianChannelKernel σ)).toReal / A ^ 2 := by
  set μ : Measure ℝ := binaryScaledMeasure p A
  set κ : Kernel ℝ ℝ := gaussianChannelKernel σ
  have hμ_prob : IsProbabilityMeasure μ := isProbabilityMeasure_binaryScaledMeasure hp0 hp1 A
  have hμ_memLp : MemLp id 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id A
      ((ae_mem_Icc_binaryScaledMeasure p hA0.le).mono fun x hx ↦ ?_)
    rw [id_eq, Real.norm_of_nonneg hx.1]
    exact hx.2
  have hmi_ne_top : channelMutualInfo μ κ ≠ ⊤ :=
    (toReal_channelMutualInfo_gaussianChannelKernel_eq_diffEntropy μ hμ_memLp hσ).1
  set P : Measure (ℝ × ℝ) := μ ⊗ₘ κ
  set ν_Y : Measure ℝ := κ ∘ₘ μ
  set Q : Measure (ℝ × ℝ) := μ.prod ν_Y
  have hν_Y_eq : ν_Y = (ENNReal.ofReal (1 - p)) • gaussianReal 0 (gaussianVar σ) +
      (ENNReal.ofReal p) • gaussianReal A (gaussianVar σ) :=
    comp_gaussianChannelKernel_binaryScaledMeasure p A σ
  have hν_Y_prob : IsProbabilityMeasure ν_Y := by
    rw [hν_Y_eq]
    refine ⟨?_⟩
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0,
      sub_add_cancel, ENNReal.ofReal_one]
  set f : ℝ × ℝ → ℝ := fun z ↦ (z.1 - p * A) * z.2 / σ ^ 2
  have hP_eq : P = (ENNReal.ofReal (1 - p)) • ((κ 0).map (Prod.mk 0)) +
      (ENNReal.ofReal p) • ((κ A).map (Prod.mk A)) :=
    compProd_twoDirac (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) 0 A κ
  have hQ_eq : Q = (ENNReal.ofReal (1 - p)) • (ν_Y.map (Prod.mk 0)) +
      (ENNReal.ofReal p) • (ν_Y.map (Prod.mk A)) :=
    prod_twoDirac_left (ENNReal.ofReal (1 - p)) (ENNReal.ofReal p) 0 A ν_Y
  have hf_int_slice : ∀ x : ℝ, Integrable (fun y : ℝ ↦ f (x, y)) (κ x) := fun x ↦ by
    have hy1 : Integrable (fun y : ℝ ↦ y) (gaussianReal x (gaussianVar σ)) :=
      (memLp_id_gaussianReal (μ := x) (v := gaussianVar σ) 2).integrable one_le_two
    have hfun : (fun y : ℝ ↦ f (x, y)) = fun y : ℝ ↦ ((x - p * A) / σ ^ 2) * y := by
      ext y; dsimp [f]; ring
    rw [hfun, gaussianChannelKernel_apply]
    exact hy1.const_mul ((x - p * A) / σ ^ 2)
  have hf_int_P : Integrable f P := by
    rw [hP_eq]
    have h0 : Integrable f ((κ 0).map (Prod.mk 0)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable f _)
        measurable_prodMk_left.aemeasurable).mpr (hf_int_slice 0)
    have hA : Integrable f ((κ A).map (Prod.mk A)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable f _)
        measurable_prodMk_left.aemeasurable).mpr (hf_int_slice A)
    exact (h0.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hA.smul_measure ENNReal.ofReal_ne_top)
  have hint_ν_Y : ∀ c : ℝ, Integrable (fun y : ℝ ↦ Real.exp (c * y)) ν_Y ∧
      ∫ y, Real.exp (c * y) ∂ν_Y =
        (1 - p) * Real.exp (c ^ 2 * σ ^ 2 / 2) +
          p * Real.exp (c * A + c ^ 2 * σ ^ 2 / 2) := by
    intro c
    obtain ⟨h0, i0⟩ := integrable_and_integral_exp_mul_gaussianReal 0 hσ c
    obtain ⟨hA, iA⟩ := integrable_and_integral_exp_mul_gaussianReal A hσ c
    rw [hν_Y_eq]
    refine ⟨(h0.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hA.smul_measure ENNReal.ofReal_ne_top), ?_⟩
    rw [integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
        (hA.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, i0, iA,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]
    simp only [smul_eq_mul, mul_zero, zero_add]
  have hexp_int_slice : ∀ x : ℝ,
      Integrable (fun y : ℝ ↦ Real.exp (f (x, y))) ν_Y := fun x ↦ by
    have hfun : (fun y : ℝ ↦ Real.exp (f (x, y))) =
        fun y : ℝ ↦ Real.exp (((x - p * A) / σ ^ 2) * y) := by
      ext y; dsimp [f]; congr 1; ring
    rw [hfun]
    exact (hint_ν_Y ((x - p * A) / σ ^ 2)).1
  have hexp_int_Q : Integrable (fun z : ℝ × ℝ ↦ Real.exp (f z)) Q := by
    rw [hQ_eq]
    have h0 : Integrable (fun z : ℝ × ℝ ↦ Real.exp (f z)) (ν_Y.map (Prod.mk 0)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable _ _)
        measurable_prodMk_left.aemeasurable).mpr (hexp_int_slice 0)
    have hA : Integrable (fun z : ℝ × ℝ ↦ Real.exp (f z)) (ν_Y.map (Prod.mk A)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable _ _)
        measurable_prodMk_left.aemeasurable).mpr (hexp_int_slice A)
    exact (h0.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hA.smul_measure ENNReal.ofReal_ne_top)
  have hdv : ENNReal.ofReal (∫ z, f z ∂P - ∫ z, (Real.exp (f z) - 1) ∂Q) ≤
      channelMutualInfo μ κ := by
    rw [channelMutualInfo_eq_klDiv_compProd_prod]
    exact TauCeti.ofReal_integral_sub_integral_exp_sub_one_le_klDiv hf_int_P hexp_int_Q
  have hint_P_slice : ∀ x : ℝ, ∫ y, f (x, y) ∂κ x = (x - p * A) * x / σ ^ 2 := by
    intro x
    have hfun : (fun y : ℝ ↦ f (x, y)) = fun y : ℝ ↦ ((x - p * A) / σ ^ 2) * y := by
      ext y; dsimp [f]; ring
    rw [hfun, gaussianChannelKernel_apply, integral_const_mul, integral_id_gaussianReal]
    ring
  have hint_P_eq : ∫ z, f z ∂P = p * (1 - p) * A ^ 2 / σ ^ 2 := by
    have h0 : Integrable f ((κ 0).map (Prod.mk 0)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable f _)
        measurable_prodMk_left.aemeasurable).mpr (hf_int_slice 0)
    have hA : Integrable f ((κ A).map (Prod.mk A)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable f _)
        measurable_prodMk_left.aemeasurable).mpr (hf_int_slice A)
    rw [hP_eq, integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
        (hA.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_map measurable_prodMk_left.aemeasurable (by fun_prop : AEStronglyMeasurable f _),
      integral_map measurable_prodMk_left.aemeasurable (by fun_prop : AEStronglyMeasurable f _),
      hint_P_slice 0, hint_P_slice A, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
      ENNReal.toReal_ofReal hp0]
    simp only [smul_eq_mul]
    ring
  set t : ℝ := A ^ 2 / σ ^ 2
  have hint_Q_eq : ∫ z, (Real.exp (f z) - 1) ∂Q =
      (1 - p) ^ 2 * (Real.exp ((p ^ 2 / 2) * t) - 1) +
        (1 - p) * p * (Real.exp ((p ^ 2 / 2 - p) * t) - 1) +
        p * (1 - p) * (Real.exp (((1 - p) ^ 2 / 2) * t) - 1) +
        p ^ 2 * (Real.exp (((1 - p) + (1 - p) ^ 2 / 2) * t) - 1) := by
    have h0 : Integrable (fun z : ℝ × ℝ ↦ Real.exp (f z)) (ν_Y.map (Prod.mk 0)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable _ _)
        measurable_prodMk_left.aemeasurable).mpr (hexp_int_slice 0)
    have hA : Integrable (fun z : ℝ × ℝ ↦ Real.exp (f z)) (ν_Y.map (Prod.mk A)) :=
      (integrable_map_measure (by fun_prop : AEStronglyMeasurable _ _)
        measurable_prodMk_left.aemeasurable).mpr (hexp_int_slice A)
    rw [integral_sub hexp_int_Q (integrable_const 1), integral_const, probReal_univ, smul_eq_mul,
      one_mul, hQ_eq, integral_add_measure (h0.smul_measure ENNReal.ofReal_ne_top)
        (hA.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      integral_map measurable_prodMk_left.aemeasurable (by fun_prop : AEStronglyMeasurable _ _),
      integral_map measurable_prodMk_left.aemeasurable (by fun_prop : AEStronglyMeasurable _ _)]
    have hs0 : ∫ y, Real.exp (f (0, y)) ∂ν_Y =
        (1 - p) * Real.exp ((p ^ 2 / 2) * t) + p * Real.exp ((p ^ 2 / 2 - p) * t) := by
      have hfun : (fun y : ℝ ↦ Real.exp (f (0, y))) =
          fun y : ℝ ↦ Real.exp (((0 - p * A) / σ ^ 2) * y) := by
        ext y; dsimp [f]; congr 1; ring
      rw [hfun, (hint_ν_Y ((0 - p * A) / σ ^ 2)).2]
      have e0 : ((0 - p * A) / σ ^ 2) ^ 2 * σ ^ 2 / 2 = (p ^ 2 / 2) * t := by
        dsimp only [t]; field_simp [hσ.ne']; ring
      have e1 : ((0 - p * A) / σ ^ 2) * A + (p ^ 2 / 2) * t = (p ^ 2 / 2 - p) * t := by
        dsimp only [t]; field_simp [hσ.ne']; ring
      rw [e0, e1]
    have hsA : ∫ y, Real.exp (f (A, y)) ∂ν_Y =
        (1 - p) * Real.exp (((1 - p) ^ 2 / 2) * t) +
          p * Real.exp (((1 - p) + (1 - p) ^ 2 / 2) * t) := by
      have hfun : (fun y : ℝ ↦ Real.exp (f (A, y))) =
          fun y : ℝ ↦ Real.exp (((A - p * A) / σ ^ 2) * y) := by
        ext y; dsimp [f]; congr 1; ring
      rw [hfun, (hint_ν_Y ((A - p * A) / σ ^ 2)).2]
      have e0 : ((A - p * A) / σ ^ 2) ^ 2 * σ ^ 2 / 2 = ((1 - p) ^ 2 / 2) * t := by
        dsimp only [t]; field_simp [hσ.ne']
      have e1 : ((A - p * A) / σ ^ 2) * A + ((1 - p) ^ 2 / 2) * t =
          ((1 - p) + (1 - p) ^ 2 / 2) * t := by
        dsimp only [t]; field_simp [hσ.ne']
      rw [e0, e1]
    rw [hs0, hsA, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), ENNReal.toReal_ofReal hp0]
    simp only [smul_eq_mul]
    ring
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 4 := by
    dsimp only [t]
    rw [div_le_iff₀ (sq_pos_of_pos hσ)]
    nlinarith
  have hdiff_ge : p * (1 - p) * A ^ 2 / (2 * σ ^ 2) - 4 * A ^ 4 / σ ^ 4 ≤
      ∫ z, f z ∂P - ∫ z, (Real.exp (f z) - 1) ∂Q := by
    rw [hint_P_eq, hint_Q_eq]
    have halg_p : p * (1 - p) * A ^ 2 / σ ^ 2 = p * (1 - p) * t := by
      dsimp only [t]; ring
    have halg_1 : p * (1 - p) * A ^ 2 / (2 * σ ^ 2) = p * (1 - p) * t / 2 := by
      dsimp only [t]; ring
    have halg_2 : 4 * A ^ 4 / σ ^ 4 = 4 * t ^ 2 := by
      dsimp only [t]; ring
    rw [halg_p, halg_1, halg_2]
    exact binary_dv_algebra p t hp0 hp1 ht0 ht1
  have hmi_ge : p * (1 - p) * A ^ 2 / (2 * σ ^ 2) - 4 * A ^ 4 / σ ^ 4 ≤
      (channelMutualInfo μ κ).toReal := by
    by_cases hnonneg : 0 ≤ p * (1 - p) * A ^ 2 / (2 * σ ^ 2) - 4 * A ^ 4 / σ ^ 4
    · have hto := ENNReal.toReal_mono hmi_ne_top (hdv.trans' (ENNReal.ofReal_le_ofReal hdiff_ge))
      rwa [ENNReal.toReal_ofReal hnonneg] at hto
    · exact (not_le.mp hnonneg).le.trans ENNReal.toReal_nonneg
  rw [le_div_iff₀ (sq_pos_of_pos hA0)]
  have halg : (p * (1 - p) / (2 * σ ^ 2) - 4 / σ ^ 4 * A ^ 2) * A ^ 2 =
      p * (1 - p) * A ^ 2 / (2 * σ ^ 2) - 4 * A ^ 4 / σ ^ 4 := by
    field_simp [hσ.ne']
  rw [halg]
  exact hmi_ge

end LowSNRAchievability

/-! ### Asymptotic low-SNR capacity -/

section LowSNRMain

/-- Closed-form asymptotic low-SNR capacity limit: `channelCapacity σ α₁ α₂ A / A ^ 2` converges to
`p * (1 - p) / (2 * σ ^ 2)` as `A → 0⁺`, where `p = min α₁ (min α₂ (1 / 2))`. -/
theorem theorem_2_low_snr {α₁ α₂ σ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hσ : 0 < σ) :
    let p := min α₁ (min α₂ (1 / 2))
    Filter.Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A / A ^ 2) (𝓝[>] 0)
      (𝓝 (p * (1 - p) / (2 * σ ^ 2))) := by
  set p : ℝ := min α₁ (min α₂ (1 / 2))
  have hp0 : 0 ≤ p := le_min hα₁.le (le_min hα₂.le (by norm_num))
  have hp1 : p ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hpα₁ : p ≤ α₁ := min_le_left _ _
  have hpα₂ : p ≤ α₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hmem : Set.Ioo (0 : ℝ) (σ / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by positivity)
  have hlow : ∀ᶠ A in 𝓝[>] (0 : ℝ),
      p * (1 - p) / (2 * σ ^ 2) - 4 / σ ^ 4 * A ^ 2 ≤ channelCapacity σ α₁ α₂ A / A ^ 2 := by
    filter_upwards [hmem] with A hA
    have hadm := isMomentConstrainedInput_binaryScaledMeasure hA.1 hp0 hp1 hpα₁ hpα₂
    have hcap := div_le_div_of_nonneg_right
      (toReal_channelMutualInfo_le_channelCapacity hA.1.le hσ hadm) (sq_nonneg A)
    exact (channelMutualInfo_binaryScaledMeasure_ge hp0 hp1 hσ hA.1 hA.2.le).trans hcap
  have hhigh : ∀ᶠ A in 𝓝[>] (0 : ℝ),
      channelCapacity σ α₁ α₂ A / A ^ 2 ≤ p * (1 - p) / (2 * σ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    exact channelCapacity_div_sq_le_opt hA hσ hα₁.le hα₂.le
  have ht_low : Filter.Tendsto (fun A : ℝ ↦ p * (1 - p) / (2 * σ ^ 2) - 4 / σ ^ 4 * A ^ 2)
      (𝓝[>] 0) (𝓝 (p * (1 - p) / (2 * σ ^ 2))) := by
    have hcont : Continuous (fun A : ℝ ↦ p * (1 - p) / (2 * σ ^ 2) - 4 / σ ^ 4 * A ^ 2) := by
      fun_prop
    have ht0 := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using ht0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht_low tendsto_const_nhds hlow hhigh

/-- Variational asymptotic low-SNR capacity characterization:
`Filter.Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A / A ^ 2) (𝓝[>] 0)`
converges to the normalized variance supremum divided by `2 * σ ^ 2`. -/
theorem proposition_1_low_snr {α₁ α₂ σ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hσ : 0 < σ) :
    Filter.Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A / A ^ 2) (𝓝[>] 0)
      (𝓝 ((sSup { v : ℝ | ∃ ν : Measure ℝ, IsNormalizedConstrainedInput ν α₁ α₂ ∧
        v = Var[id; ν] }) / (2 * σ ^ 2))) := by
  rw [sSup_variance_isNormalizedConstrainedInput_eq hα₁ hα₂]
  exact theorem_2_low_snr hα₁ hα₂ hσ

end LowSNRMain

/-! ### Section VI active-constraint classification and Figure 1 curve separation -/

section ActiveRegimesAndGeometry

/-- Low-SNR inactive-constraint regime: when `1 / 2 ≤ α₁` and `1 / 2 ≤ α₂`, neither moment
constraint is active asymptotically and `C(α₁, α₂, A) / A ^ 2 → 1 / (8 * σ ^ 2)`. -/
theorem lowSNR_inactive_of_half_le {α₁ α₂ σ : ℝ}
    (hα₁ : 1 / 2 ≤ α₁) (hα₂ : 1 / 2 ≤ α₂) (hσ : 0 < σ) :
    Filter.Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A / A ^ 2) (𝓝[>] 0)
      (𝓝 (1 / (8 * σ ^ 2))) := by
  have h := theorem_2_low_snr (by linarith : 0 < α₁) (by linarith : 0 < α₂) hσ
  dsimp only at h
  have hp : min α₁ (min α₂ (1 / 2)) = 1 / 2 := by
    rw [min_eq_right hα₂, min_eq_right hα₁]
  rw [hp] at h
  have hval : (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * σ ^ 2) = 1 / (8 * σ ^ 2) := by ring
  rwa [hval] at h

/-- Low-SNR first-moment-active regime: when `0 < α₁ < min α₂ (1 / 2)`, only the first-moment
constraint is active asymptotically and `C(α₁, α₂, A) / A ^ 2 → α₁ * (1 - α₁) / (2 * σ ^ 2)`. -/
theorem lowSNR_firstMoment_active_only {α₁ α₂ σ : ℝ}
    (hα₁ : 0 < α₁) (hlt : α₁ < min α₂ (1 / 2)) (hσ : 0 < σ) :
    Filter.Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A / A ^ 2) (𝓝[>] 0)
      (𝓝 (α₁ * (1 - α₁) / (2 * σ ^ 2))) := by
  have hα₂ : 0 < α₂ := hα₁.trans (hlt.trans_le (min_le_left _ _))
  have h := theorem_2_low_snr hα₁ hα₂ hσ
  dsimp only at h
  have hp : min α₁ (min α₂ (1 / 2)) = α₁ := min_eq_left hlt.le
  rwa [hp] at h

/-- Low-SNR second-moment-active regime: when `0 < α₂ < min α₁ (1 / 2)`, only the second-moment
constraint is active asymptotically and `C(α₁, α₂, A) / A ^ 2 → α₂ * (1 - α₂) / (2 * σ ^ 2)`. -/
theorem lowSNR_secondMoment_active_only {α₁ α₂ σ : ℝ}
    (hα₂ : 0 < α₂) (hlt : α₂ < min α₁ (1 / 2)) (hσ : 0 < σ) :
    Filter.Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A / A ^ 2) (𝓝[>] 0)
      (𝓝 (α₂ * (1 - α₂) / (2 * σ ^ 2))) := by
  have hα₁ : 0 < α₁ := hα₂.trans (hlt.trans_le (min_le_left _ _))
  have h := theorem_2_low_snr hα₁ hα₂ hσ
  dsimp only at h
  have hp : min α₁ (min α₂ (1 / 2)) = α₂ :=
    le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
      (le_min (hlt.trans_le (min_le_left _ _)).le
        (le_min le_rfl (hlt.trans_le (min_le_right _ _)).le))
  rwa [hp] at h

/-- Low-SNR diagonal regime: when `0 < α < 1 / 2` and `α₁ = α₂ = α`, both moment constraints are
active asymptotically and `C(α, α, A) / A ^ 2 → α * (1 - α) / (2 * σ ^ 2)`. -/
theorem lowSNR_both_active_on_diag {α σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (hσ : 0 < σ) :
    Filter.Tendsto (fun A ↦ channelCapacity σ α α A / A ^ 2) (𝓝[>] 0)
      (𝓝 (α * (1 - α) / (2 * σ ^ 2))) := by
  have h := theorem_2_low_snr hα0 hα0 hσ
  dsimp only at h
  have hp : min α (min α (1 / 2)) = α := by
    rw [min_eq_left hα1.le, min_self]
  rwa [hp] at h

/-- Strict monotonicity of the normalized low-SNR limit function `p ↦ p * (1 - p) / (2 * σ ^ 2)`
on `[0, 1 / 2]` for `σ > 0`. -/
theorem strictMonoOn_mul_one_sub_div {σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (fun p : ℝ ↦ p * (1 - p) / (2 * σ ^ 2)) (Set.Icc 0 (1 / 2)) := by
  intro x _ y hy hxy
  rw [div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * σ ^ 2)]
  have hdiff : y * (1 - y) - x * (1 - x) = (y - x) * (1 - x - y) := by ring
  have hpos : 0 < 1 - x - y := by linarith [hy.2]
  nlinarith

/-- Strict monotonicity of the normalized low-SNR limit in `α₁` in the first-moment-active
regime. -/
theorem lowSNR_firstMoment_strictMono {α₁ β₁ α₂ σ : ℝ}
    (hα₁ : 0 < α₁) (hlt : α₁ < β₁) (hβ₁ : β₁ ≤ min α₂ (1 / 2)) (hσ : 0 < σ) :
    α₁ * (1 - α₁) / (2 * σ ^ 2) < β₁ * (1 - β₁) / (2 * σ ^ 2) :=
  strictMonoOn_mul_one_sub_div hσ
    ⟨hα₁.le, hlt.le.trans (hβ₁.trans (min_le_right _ _))⟩
    ⟨(hα₁.trans hlt).le, hβ₁.trans (min_le_right _ _)⟩ hlt

/-- Strict monotonicity of the normalized low-SNR limit in `α₂` in the second-moment-active
regime. -/
theorem lowSNR_secondMoment_strictMono {α₁ α₂ β₂ σ : ℝ}
    (hα₂ : 0 < α₂) (hlt : α₂ < β₂) (hβ₂ : β₂ ≤ min α₁ (1 / 2)) (hσ : 0 < σ) :
    α₂ * (1 - α₂) / (2 * σ ^ 2) < β₂ * (1 - β₂) / (2 * σ ^ 2) :=
  strictMonoOn_mul_one_sub_div hσ
    ⟨hα₂.le, hlt.le.trans (hβ₂.trans (min_le_right _ _))⟩
    ⟨(hα₂.trans hlt).le, hβ₂.trans (min_le_right _ _)⟩ hlt

/-- Along the diagonal `0 < α < 1 / 2`, relaxing both constraints strictly increases the
normalized low-SNR limit. -/
theorem lowSNR_both_active_strictMono_diag {α β₁ β₂ σ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1 / 2) (h1 : α < β₁) (h2 : α < β₂) (hσ : 0 < σ) :
    let p := min β₁ (min β₂ (1 / 2))
    α * (1 - α) / (2 * σ ^ 2) < p * (1 - p) / (2 * σ ^ 2) := by
  set p : ℝ := min β₁ (min β₂ (1 / 2))
  have hp_gt : α < p := lt_min h1 (lt_min h2 hα1)
  have hp_le : p ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  exact strictMonoOn_mul_one_sub_div hσ ⟨hα0.le, hα1.le⟩ ⟨(hα0.trans hp_gt).le, hp_le⟩ hp_gt

/-- General strict ordering `zeta 2 l₁ l₂ / zeta 0 l₁ l₂ < zeta 1 l₁ l₂ / zeta 0 l₁ l₂`
for all `l₁, l₂ : ℝ`. -/
theorem div_zeta_two_lt_one (l₁ l₂ : ℝ) :
    zeta 2 l₁ l₂ / zeta 0 l₁ l₂ < zeta 1 l₁ l₂ / zeta 0 l₁ l₂ := by
  have hz0 : 0 < zeta 0 l₁ l₂ := zeta_pos 0 l₁ l₂
  rw [div_lt_div_iff_of_pos_right hz0]
  have hdiff : zeta 1 l₁ l₂ - zeta 2 l₁ l₂ =
      ∫ y in (0 : ℝ)..1, (y - y ^ 2) * Real.exp (-l₁ * y - l₂ * y ^ 2) := by
    rw [zeta_def, zeta_def, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  have hpos : 0 < zeta 1 l₁ l₂ - zeta 2 l₁ l₂ := by
    rw [hdiff]
    refine intervalIntegral.integral_pos zero_lt_one
      (by fun_prop : Continuous _).continuousOn (fun y hy ↦ ?_) ?_
    · exact mul_nonneg (by nlinarith [hy.1, hy.2]) (Real.exp_pos _).le
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      exact mul_pos (by norm_num) (Real.exp_pos _)
  linarith

/-- General strict Jensen inequality
`(zeta 1 l₁ l₂ / zeta 0 l₁ l₂) ^ 2 < zeta 2 l₁ l₂ / zeta 0 l₁ l₂` for all `l₁, l₂ : ℝ`. -/
theorem sq_div_zeta_one_lt_two (l₁ l₂ : ℝ) :
    (zeta 1 l₁ l₂ / zeta 0 l₁ l₂) ^ 2 < zeta 2 l₁ l₂ / zeta 0 l₁ l₂ := by
  set z₀ : ℝ := zeta 0 l₁ l₂
  have hz₀ : 0 < z₀ := zeta_pos 0 l₁ l₂
  set m : ℝ := zeta 1 l₁ l₂ / z₀
  have hm_mul : m * z₀ = zeta 1 l₁ l₂ := div_mul_cancel₀ _ hz₀.ne'
  have hi0 : IntervalIntegrable (fun y : ℝ ↦ y ^ 2 * Real.exp (-l₁ * y - l₂ * y ^ 2))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable (fun y : ℝ ↦ (2 * m) * (y ^ 1 * Real.exp (-l₁ * y - l₂ * y ^ 2)))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun y : ℝ ↦ m ^ 2 * (y ^ 0 * Real.exp (-l₁ * y - l₂ * y ^ 2)))
      volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hvar_eq : ∫ y in (0 : ℝ)..1, (y - m) ^ 2 * Real.exp (-l₁ * y - l₂ * y ^ 2) =
      zeta 2 l₁ l₂ - 2 * m * zeta 1 l₁ l₂ + m ^ 2 * z₀ := by
    have hfun : (fun y : ℝ ↦ (y - m) ^ 2 * Real.exp (-l₁ * y - l₂ * y ^ 2)) =
        fun y : ℝ ↦ (y ^ 2 * Real.exp (-l₁ * y - l₂ * y ^ 2) -
          (2 * m) * (y ^ 1 * Real.exp (-l₁ * y - l₂ * y ^ 2))) +
          m ^ 2 * (y ^ 0 * Real.exp (-l₁ * y - l₂ * y ^ 2)) := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_add (hi0.sub hi1) hi2,
      intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← zeta_def, ← zeta_def, ← zeta_def]
  have hvar_pos : 0 < ∫ y in (0 : ℝ)..1, (y - m) ^ 2 * Real.exp (-l₁ * y - l₂ * y ^ 2) := by
    refine intervalIntegral.integral_pos zero_lt_one
      (by fun_prop : Continuous _).continuousOn (fun y _ ↦ ?_) ?_
    · exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    · by_cases hm_half : m = 1 / 2
      · refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [hm_half]
        exact mul_pos (by norm_num) (Real.exp_pos _)
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hm_half))) (Real.exp_pos _)
  have hmul_pos : 0 < z₀ * (zeta 2 l₁ l₂ - 2 * m * zeta 1 l₁ l₂ + m ^ 2 * z₀) :=
    mul_pos hz₀ (hvar_eq ▸ hvar_pos)
  have halg : z₀ * (zeta 2 l₁ l₂ - 2 * m * zeta 1 l₁ l₂ + m ^ 2 * z₀) =
      z₀ * zeta 2 l₁ l₂ - (zeta 1 l₁ l₂) ^ 2 := by
    calc z₀ * (zeta 2 l₁ l₂ - 2 * m * zeta 1 l₁ l₂ + m ^ 2 * z₀)
        = z₀ * zeta 2 l₁ l₂ - 2 * (m * z₀) * zeta 1 l₁ l₂ + (m * z₀) ^ 2 := by ring
      _ = z₀ * zeta 2 l₁ l₂ - 2 * zeta 1 l₁ l₂ * zeta 1 l₁ l₂ + (zeta 1 l₁ l₂) ^ 2 := by
          rw [hm_mul]
      _ = z₀ * zeta 2 l₁ l₂ - (zeta 1 l₁ l₂) ^ 2 := by ring
  rw [halg, sub_pos] at hmul_pos
  rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos hz₀) hz₀]
  nlinarith

/-- Strict separation below the diagonal `α₂ = α₁` along the high-SNR second-moment boundary:
for every `0 < l₂`, `zeta 2 0 l₂ / zeta 0 0 l₂ < zeta 1 0 l₂ / zeta 0 0 l₂`. -/
theorem div_zeta_zero_left_two_lt_one {l₂ : ℝ} (hl₂ : 0 < l₂) :
    zeta 2 0 l₂ / zeta 0 0 l₂ < zeta 1 0 l₂ / zeta 0 0 l₂ := by
  by_contra hle
  rw [not_lt] at hle
  set q : ℝ := zeta 2 0 l₂ / zeta 0 0 l₂
  have h2 : 2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - q) *
      (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) :=
    (div_zeta_zero_left_two_eq_iff hl₂ q).mp rfl
  have h1 : 1 - Real.exp (-l₂) ≤
      2 * Real.sqrt (Real.pi * l₂) * q * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) :=
    (div_zeta_zero_left_one_le_iff hl₂ q).mp hle
  have hsum : 1 ≤ 2 * Real.sqrt (Real.pi * l₂) * (2 * l₂)⁻¹ *
      (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) := by linarith
  have hpref : 2 * Real.sqrt (Real.pi * l₂) * (2 * l₂)⁻¹ = Real.sqrt (Real.pi / l₂) := by
    have hs : Real.sqrt l₂ ≠ 0 := (Real.sqrt_pos.mpr hl₂).ne'
    rw [Real.sqrt_mul Real.pi_pos.le, Real.sqrt_div Real.pi_pos.le]
    field_simp [hs]
    rw [Real.sq_sqrt hl₂.le]
  rw [hpref, ← zeta_zero_left hl₂] at hsum
  have hz_lt : zeta 0 0 l₂ < 1 := by
    have hdiff : ∫ y in (0 : ℝ)..1, (1 - Real.exp (-l₂ * y ^ 2)) = 1 - zeta 0 0 l₂ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((by fun_prop : Continuous fun y : ℝ ↦
          Real.exp (-l₂ * y ^ 2)).intervalIntegrable 0 1),
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, zeta_def]
      congr 1
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      simp
    have hpos : 0 < 1 - zeta 0 0 l₂ := by
      rw [← hdiff]
      refine intervalIntegral.integral_pos zero_lt_one
        (by fun_prop : Continuous fun y : ℝ ↦
          1 - Real.exp (-l₂ * y ^ 2)).continuousOn (fun y _ ↦ ?_) ?_
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))
      · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        rw [sub_pos, Real.exp_lt_one_iff]
        nlinarith
    linarith
  linarith

/-- Strict separation above the parabola `α₂ = α₁^2` along the high-SNR second-moment boundary:
for every `l₂ : ℝ`, `(zeta 1 0 l₂ / zeta 0 0 l₂) ^ 2 < zeta 2 0 l₂ / zeta 0 0 l₂`. -/
theorem sq_div_zeta_zero_left_one_lt_two (l₂ : ℝ) :
    (zeta 1 0 l₂ / zeta 0 0 l₂) ^ 2 < zeta 2 0 l₂ / zeta 0 0 l₂ :=
  sq_div_zeta_one_lt_two 0 l₂

/-- Strict separation above the parabola `α₂ = α₁^2` along the high-SNR first-moment boundary:
for every `l₁ : ℝ`, `(zeta 1 l₁ 0 / zeta 0 l₁ 0) ^ 2 < zeta 2 l₁ 0 / zeta 0 l₁ 0`. -/
theorem sq_div_zeta_zero_right_one_lt_two (l₁ : ℝ) :
    (zeta 1 l₁ 0 / zeta 0 l₁ 0) ^ 2 < zeta 2 l₁ 0 / zeta 0 l₁ 0 :=
  sq_div_zeta_one_lt_two l₁ 0

/-- Strict separation below the diagonal `α₂ = α₁` along the high-SNR first-moment boundary:
for every `l₁ : ℝ`, `zeta 2 l₁ 0 / zeta 0 l₁ 0 < zeta 1 l₁ 0 / zeta 0 l₁ 0`. -/
theorem div_zeta_zero_right_two_lt_one (l₁ : ℝ) :
    zeta 2 l₁ 0 / zeta 0 l₁ 0 < zeta 1 l₁ 0 / zeta 0 l₁ 0 :=
  div_zeta_two_lt_one l₁ 0

/-- Along the high-SNR second-moment boundary `l₂ > 0`, the first-moment coordinate satisfies
`zeta 1 0 l₂ / zeta 0 0 l₂ < 1 / 2`. -/
theorem div_zeta_zero_left_one_lt_half {l₂ : ℝ} (hl₂ : 0 < l₂) :
    zeta 1 0 l₂ / zeta 0 0 l₂ < 1 / 2 := by
  have hz0 : 0 < zeta 0 0 l₂ := zeta_pos 0 0 l₂
  rw [div_lt_iff₀ hz0]
  have h0 : zeta 0 0 l₂ = ∫ y in (0 : ℝ)..1, Real.exp (-l₂ * y ^ 2) := by
    simp [zeta_def]
  have hsub_half : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hsplit2 : ∫ y in (1 / 2 : ℝ)..1, Real.exp (-l₂ * y ^ 2) =
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Real.exp (-l₂ * (1 - y) ^ 2) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ Real.exp (-l₂ * u ^ 2)) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    rw [sub_zero, hsub_half] at hcomp
    exact hcomp.symm
  have hfull : zeta 0 0 l₂ =
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
        (Real.exp (-l₂ * y ^ 2) + Real.exp (-l₂ * (1 - y) ^ 2)) := by
    rw [h0, ← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous _).intervalIntegrable (1 / 2) 1), hsplit2,
      ← intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))
        ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
  have h_one_eq : zeta 1 0 l₂ =
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
        (y * Real.exp (-l₂ * y ^ 2) + (1 - y) * Real.exp (-l₂ * (1 - y) ^ 2)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun u : ℝ ↦ u * Real.exp (-l₂ * u ^ 2)) (1 : ℝ) (a := (0 : ℝ)) (b := 1 / 2)
    rw [sub_zero, hsub_half] at hcomp
    have hz1 : zeta 1 0 l₂ = ∫ y in (0 : ℝ)..1, y * Real.exp (-l₂ * y ^ 2) := by
      simp [zeta_def]
    rw [hz1, ← intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous _).intervalIntegrable (1 / 2) 1), ← hcomp,
      ← intervalIntegral.integral_add
        ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))
        ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
  have hdiff : (1 / 2 : ℝ) * zeta 0 0 l₂ - zeta 1 0 l₂ =
      ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
        (1 / 2 - y) * (Real.exp (-l₂ * y ^ 2) - Real.exp (-l₂ * (1 - y) ^ 2)) := by
    rw [hfull, h_one_eq, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))
      ((by fun_prop : Continuous _).intervalIntegrable 0 (1 / 2))]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    ring
  have hpos : 0 < (1 / 2 : ℝ) * zeta 0 0 l₂ - zeta 1 0 l₂ := by
    rw [hdiff]
    refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1 / 2)
      (by fun_prop : Continuous _).continuousOn (fun y hy ↦ ?_) ?_
    · have hy1 : 0 ≤ 1 / 2 - y := by linarith [hy.2]
      have hy2 : y ^ 2 ≤ (1 - y) ^ 2 := by nlinarith [hy.1, hy.2]
      have hexp : Real.exp (-l₂ * (1 - y) ^ 2) ≤ Real.exp (-l₂ * y ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_nonneg hy1 (sub_nonneg.mpr hexp)
    · refine ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hexp : Real.exp (-l₂ * (1 - (1 / 4 : ℝ)) ^ 2) < Real.exp (-l₂ * (1 / 4 : ℝ) ^ 2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      exact mul_pos (by norm_num) (sub_pos.mpr hexp)
  linarith

/-- Every point `(α₁, α₂)` on the high-SNR second-moment boundary (`l₂ > 0`) lies strictly in the
low-SNR second-moment-active regime (`0 < α₂ < min α₁ (1 / 2)`). -/
theorem lowSNR_secondMoment_active_on_highSNR_secondMoment_boundary {l₂ σ : ℝ}
    (hl₂ : 0 < l₂) (hσ : 0 < σ) :
    let α₁ := zeta 1 0 l₂ / zeta 0 0 l₂
    let α₂ := zeta 2 0 l₂ / zeta 0 0 l₂
    Filter.Tendsto (fun A ↦ channelCapacity σ α₁ α₂ A / A ^ 2) (𝓝[>] 0)
      (𝓝 (α₂ * (1 - α₂) / (2 * σ ^ 2))) := by
  set α₁ : ℝ := zeta 1 0 l₂ / zeta 0 0 l₂
  set α₂ : ℝ := zeta 2 0 l₂ / zeta 0 0 l₂
  have hα₂_pos : 0 < α₂ := div_pos (zeta_pos 2 0 l₂) (zeta_pos 0 0 l₂)
  have hlt : α₂ < min α₁ (1 / 2) :=
    lt_min (div_zeta_zero_left_two_lt_one hl₂)
      ((div_zeta_zero_left_two_lt_one hl₂).trans (div_zeta_zero_left_one_lt_half hl₂))
  exact lowSNR_secondMoment_active_only hα₂_pos hlt hσ

end ActiveRegimesAndGeometry

end Papers.arxiv_2102_02388
