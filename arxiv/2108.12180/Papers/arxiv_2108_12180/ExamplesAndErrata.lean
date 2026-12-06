module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Imomov, A. Meyliyev, "On application of
   slowly varying functions with remainder in the theory of Markov branching processes with mean
   one and infinite variance", arXiv:2108.12180, https://arxiv.org/abs/2108.12180, DOI:
   https://doi.org/10.37863/umzh.v73i8.684. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.Existence
public import PaperLib.Probability.BranchingProcess.FractionalIntensity
public import Papers.arxiv_2108_12180.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Domain Witnesses and Source Discrepancy Counterexamples

This module provides non-vacuity domain witnesses on genuine critical continuous-time Markov
branching processes (`ProbabilityTheory.IsMarkovBranchingSemigroup`) satisfying the Basic
assumptions `[f_\nu]` and `[\Lambda_\delta]`, together with formal counterexamples for the two
statement discrepancies in Imomov and Meyliyev (`arXiv:2108.12180`):

1. **Pure fractional-binomial witness ($\delta \equiv 0$)**:
   `Papers.arxiv_2108_12180.hasSlowlyVaryingPGF_fractionalBinomialIntensity`,
   `Papers.arxiv_2108_12180.hasRemainderRepresentation_fractionalBinomialIntensity`, and
   `Papers.arxiv_2108_12180.exists_mbp_with_hasRemainderRepresentation_zero_drift` instantiate
   `HasSlowlyVaryingPGF` and `HasRemainderRepresentation` with constant $\mathcal{L}(x) = a_0$ and
   vanishing remainder $\delta(y) = 0$ on `ProbabilityTheory.fractionalBinomialIntensity`.
2. **Two-term fractional witness ($\delta(y) \sim (\nu c_2 / c_1^2)\Lambda(y)$)**:
   `Papers.arxiv_2108_12180.hasSlowlyVaryingPGF_twoTermFractionalIntensity`,
   `Papers.arxiv_2108_12180.hasRemainderRepresentation_twoTermFractionalIntensity`, and
   `Papers.arxiv_2108_12180.exists_mbp_with_hasRemainderRepresentation_nontrivial_drift`
   instantiate `[f_\nu]` and `[\Lambda_\delta]` with nontrivial slowly varying factor
   $\mathcal{L}(x) = c_1 + c_2 x^{-\nu}$ and remainder
   $\delta(y) = \nu c_2 y^\nu / (c_1 + c_2 y^\nu)$ on
   `ProbabilityTheory.twoTermFractionalIntensity`.
3. **Canonical `(1.12)` witness ($\delta = \Lambda$)**:
   `Papers.arxiv_2108_12180.deltaEqWitnessIntensity`,
   `Papers.arxiv_2108_12180.deltaEqWitnessSV`,
   `Papers.arxiv_2108_12180.deltaEqWitnessDelta`,
   `Papers.arxiv_2108_12180.hasRemainderRepresentation_deltaEqWitness`, and
   `Papers.arxiv_2108_12180.exists_mbp_with_hasRemainderRepresentation_delta_eq` instantiate a
   genuine critical Markov branching semigroup satisfying `[f_\nu]`, `[\Lambda_\delta]`, and
   `(1.12)` ($\delta = \Lambda$) jointly at $\nu = 1/2$, $a_0 = 1/40$.
4. **Erratum 1 (Theorems 1 and 2, `(1.13)` and `(1.15)` when $\delta \equiv 0$)**:
   `Papers.arxiv_2108_12180.mbpSurvivalProb_fractionalBinomialIntensity`,
   `Papers.arxiv_2108_12180.erratum_theorem1_survival_asymptotic_counterexample`, and
   `Papers.arxiv_2108_12180.erratum_theorem2_p11_asymptotic_counterexample` prove that for
   $f(s) = a_0 (1 - s)^{1 + \nu}$, $q(t) = (a_0 \nu t + 1)^{-1/\nu}$ and $\mho(t) = 0$, yet the
   second-order relative deviations of $q(t)$ and $P_{11}(t)$ have nonzero limits $-a_0^{-1}/\nu^2$
   and $-(1 + \nu) a_0^{-1}/\nu^2$ at scale $1/t$.
5. **Erratum 2 (Theorem 4, `(1.23)` sharp supremum prefactor)**:
   `Papers.arxiv_2108_12180.sSup_laplaceErrorPrefactor_eq` and
   `Papers.arxiv_2108_12180.erratum_theorem4_prefactor_strict_ineq` compute the exact supremum
   $\sup_{\theta > 0} \frac{\theta^\nu}{(1 + \theta^\nu)^{2 + 1/\nu}} \frac{1 + \nu}{\nu^3} =
   \frac{(1 + \nu)^{2 + 1/\nu}}{\nu^2 (1 + 2\nu)^{2 + 1/\nu}}$ and prove it is strictly smaller
   than $\frac{4}{27}\frac{1 + \nu}{\nu^3} < \frac{1 + \nu}{\nu^3}$.

## Source correspondence

- `main.tex`: Basic assumptions `[f_\nu]` and `[\Lambda_\delta]`,
  condition `(1.12)` (`\delta = \Lambda`), Theorem 1 (`\label{MyTh:1}`, `(1.13)`), Theorem 2
  (`\label{MyTh:2}`, `(1.15)`), and Theorem 4 (`\label{MyTh:4}`, `(1.23)` and `(3.13)`).

## Formalization Notes

- Discrepancy 1 (`(1.13)` and `(1.15)`): when $\delta \equiv 0$ so $\mho(t) \equiv 0$,
  $1/\Lambda(q(t)) = \nu t + a_0^{-1} + \mho(t)$ produces a nonzero $a_0^{-1}/(\nu^2 t)$ term not
  absorbed into $o(\mho(t)/t)$.
- Discrepancy 2 (`(1.23)`): maximizing $\theta^\nu (1 + \theta^\nu)^{-(2 + 1/\nu)}$ over
  $\theta \in (0, \infty)$ yields $(1 + \nu)^{2 + 1/\nu} / (\nu^2 (1 + 2\nu)^{2 + 1/\nu})$ rather
  than $(1 + \nu)/\nu^3$.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2108_12180

/-! ### 1. Pure fractional-binomial critical MBP witness ($\delta \equiv 0$) -/

section FractionalBinomialWitness

/-- Condition `(1.5)` (`HasSlowlyVaryingPGF`) holds for `fractionalBinomialIntensity ν a₀` with
constant slowly varying factor $\mathcal{L}(x) = a_0$. -/
theorem hasSlowlyVaryingPGF_fractionalBinomialIntensity {ν a₀ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    HasSlowlyVaryingPGF (fractionalBinomialIntensity ν a₀) ν (fun _ ↦ a₀) where
  nu_pos := hν0
  nu_lt_one := hν1
  isSlowlyVarying_L := ⟨Eventually.of_forall fun _ ↦ ha₀,
    fun c _ ↦ by simp [div_self ha₀.ne']⟩
  continuousOn_L := continuousOn_const
  L_pos := fun _ _ ↦ ha₀
  infinitesimalPGF_eq := fun s hs ↦ by
    rw [infinitesimalPGF_fractionalBinomialIntensity hν0 hν1 ha₀ (Ico_subset_Icc_self hs),
      mul_comm]

/-- Basic assumptions `[f_\nu]` and `[\Lambda_\delta]` (`HasRemainderRepresentation`) hold for
`fractionalBinomialIntensity ν a₀` with $\mathcal{L}(x) = a_0$ and $\delta(y) = 0$. -/
theorem hasRemainderRepresentation_fractionalBinomialIntensity {ν a₀ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    HasRemainderRepresentation (fractionalBinomialIntensity ν a₀) ν (fun _ ↦ a₀) (fun _ ↦ 0) where
  toHasSlowlyVaryingPGF := hasSlowlyVaryingPGF_fractionalBinomialIntensity hν0 hν1 ha₀
  hasDerivAt_lambdaFn := fun y hy ↦ by
    have hy0 : 0 < y := hy.1
    have hfun : lambdaFn ν (fun _ : ℝ ↦ a₀) = fun z : ℝ ↦ z ^ ν * a₀ := by
      ext z; simp [lambdaFn_apply]
    rw [hfun]
    refine ((Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).mul_const a₀).congr_deriv ?_
    dsimp only
    rw [Real.rpow_sub_one hy0.ne' ν]
    field_simp [hy0.ne']
    ring
  continuousOn_delta := continuousOn_const
  tendsto_delta_nhdsGT_zero := tendsto_const_nhds

/-- Joint inhabitation of a critical continuous-time Markov branching semigroup with
`HasRemainderRepresentation` and zero drift $\delta \equiv 0$. -/
theorem exists_mbp_with_hasRemainderRepresentation_zero_drift {ν a₀ : ℝ}
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    ∃ (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ) (L : ℝ → ℝ),
      IsMarkovBranchingSemigroup P a ∧ IsCriticalBranchingIntensity a ∧
      HasRemainderRepresentation a ν L (fun _ ↦ 0) := by
  obtain ⟨P, hP⟩ := exists_isMarkovBranchingSemigroup_fractionalBinomialIntensity hν0 hν1 ha₀
  exact ⟨P, fractionalBinomialIntensity ν a₀, fun _ ↦ a₀, hP,
    isCriticalBranchingIntensity_fractionalBinomialIntensity hν0 hν1 ha₀,
    hasRemainderRepresentation_fractionalBinomialIntensity hν0 hν1 ha₀⟩

end FractionalBinomialWitness

/-! ### 2. Two-term fractional critical MBP witness with nontrivial remainder -/

section TwoTermWitness

/-- Slowly varying factor $\mathcal{L}(x) = c_1 + c_2 x^{-\nu}$ associated with
`twoTermFractionalIntensity ν c₁ c₂`. -/
@[expose] def twoTermSlowlyVarying (ν c₁ c₂ x : ℝ) : ℝ :=
  c₁ + c₂ * x ^ (-ν)

/-- Definitional unfolding of `twoTermSlowlyVarying`. -/
theorem twoTermSlowlyVarying_def (ν c₁ c₂ x : ℝ) :
    twoTermSlowlyVarying ν c₁ c₂ x = c₁ + c₂ * x ^ (-ν) := rfl

/-- Pointwise evaluation of `twoTermSlowlyVarying`. -/
@[simp, grind =]
theorem twoTermSlowlyVarying_apply (ν c₁ c₂ x : ℝ) :
    twoTermSlowlyVarying ν c₁ c₂ x = c₁ + c₂ * x ^ (-ν) := rfl

/-- Remainder function $\delta(y) = \nu c_2 y^\nu / (c_1 + c_2 y^\nu)$ associated with
`twoTermFractionalIntensity ν c₁ c₂`. -/
@[expose] def twoTermRemainder (ν c₁ c₂ y : ℝ) : ℝ :=
  ν * c₂ * y ^ ν / (c₁ + c₂ * y ^ ν)

/-- Definitional unfolding of `twoTermRemainder`. -/
theorem twoTermRemainder_def (ν c₁ c₂ y : ℝ) :
    twoTermRemainder ν c₁ c₂ y = ν * c₂ * y ^ ν / (c₁ + c₂ * y ^ ν) := rfl

/-- Pointwise evaluation of `twoTermRemainder`. -/
@[simp, grind =]
theorem twoTermRemainder_apply (ν c₁ c₂ y : ℝ) :
    twoTermRemainder ν c₁ c₂ y = ν * c₂ * y ^ ν / (c₁ + c₂ * y ^ ν) := rfl

private lemma lambdaFn_twoTermSlowlyVarying_eq {ν c₁ c₂ y : ℝ} (hy : 0 < y) :
    lambdaFn ν (twoTermSlowlyVarying ν c₁ c₂) y = c₁ * y ^ ν + c₂ * y ^ (2 * ν) := by
  rw [lambdaFn_apply, twoTermSlowlyVarying_apply, one_div, Real.inv_rpow hy.le,
    Real.rpow_neg hy.le, inv_inv, mul_add,
    show y ^ ν * (c₂ * y ^ ν) = c₂ * (y ^ ν * y ^ ν) by ring, ← Real.rpow_add hy]
  ring_nf

/-- Condition `(1.5)` (`HasSlowlyVaryingPGF`) holds for `twoTermFractionalIntensity ν c₁ c₂`
($0 < \nu < 1/2$, $c_1, c_2 > 0$). -/
theorem hasSlowlyVaryingPGF_twoTermFractionalIntensity {ν c₁ c₂ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasSlowlyVaryingPGF (twoTermFractionalIntensity ν c₁ c₂) ν
      (twoTermSlowlyVarying ν c₁ c₂) where
  nu_pos := hν0
  nu_lt_one := by linarith
  isSlowlyVarying_L := by
    refine ⟨?_, fun c hc ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [twoTermSlowlyVarying_apply]
      have : 0 < x ^ (-ν) := Real.rpow_pos_of_pos hx _
      positivity
    · have hlim1 : Tendsto (twoTermSlowlyVarying ν c₁ c₂) atTop (𝓝 c₁) := by
        have h0 : Tendsto (fun x : ℝ ↦ c₁ + c₂ * x ^ (-ν)) atTop (𝓝 (c₁ + c₂ * 0)) :=
          tendsto_const_nhds.add ((tendsto_rpow_neg_atTop hν0).const_mul c₂)
        simp only [mul_zero, add_zero] at h0 ⊢
        exact h0
      have hlim2 : Tendsto (fun x : ℝ ↦ twoTermSlowlyVarying ν c₁ c₂ (c * x)) atTop (𝓝 c₁) :=
        hlim1.comp (tendsto_id.const_mul_atTop hc)
      rw [← div_self hc₁.ne']
      exact hlim2.div hlim1 hc₁.ne'
  continuousOn_L := by
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (zero_lt_one.trans_le (mem_Ici.mp hx)).ne'
  L_pos := fun x hx ↦ by
    rw [twoTermSlowlyVarying_apply]
    have : 0 < x ^ (-ν) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
    positivity
  infinitesimalPGF_eq := fun s hs ↦ by
    have h1s : 0 < 1 - s := sub_pos.mpr hs.2
    rw [infinitesimalPGF_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂ (Ico_subset_Icc_self hs),
      twoTermSlowlyVarying_apply, one_div, Real.inv_rpow h1s.le, Real.rpow_neg h1s.le, inv_inv,
      mul_add,
      show (1 - s) ^ (1 + ν) * (c₂ * (1 - s) ^ ν) = c₂ * ((1 - s) ^ (1 + ν) * (1 - s) ^ ν) by
        ring, ← Real.rpow_add h1s]
    ring_nf

/-- Basic assumptions `[f_\nu]` and `[\Lambda_\delta]` (`HasRemainderRepresentation`) hold for
`twoTermFractionalIntensity ν c₁ c₂` with nontrivial remainder `twoTermRemainder ν c₁ c₂`. -/
theorem hasRemainderRepresentation_twoTermFractionalIntensity {ν c₁ c₂ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    HasRemainderRepresentation (twoTermFractionalIntensity ν c₁ c₂) ν
      (twoTermSlowlyVarying ν c₁ c₂) (twoTermRemainder ν c₁ c₂) where
  toHasSlowlyVaryingPGF := hasSlowlyVaryingPGF_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂
  hasDerivAt_lambdaFn := fun y hy ↦ by
    have hy0 : 0 < y := hy.1
    have hev : (fun z : ℝ ↦ c₁ * z ^ ν + c₂ * z ^ (2 * ν)) =ᶠ[𝓝 y]
        lambdaFn ν (twoTermSlowlyVarying ν c₁ c₂) := by
      filter_upwards [eventually_gt_nhds hy0] with z hz
      exact (lambdaFn_twoTermSlowlyVarying_eq hz).symm
    have hd1 : HasDerivAt (fun z : ℝ ↦ c₁ * z ^ ν) (c₁ * (ν * y ^ (ν - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul c₁
    have hd2 : HasDerivAt (fun z : ℝ ↦ c₂ * z ^ (2 * ν))
        (c₂ * ((2 * ν) * y ^ (2 * ν - 1))) y :=
      (Real.hasDerivAt_rpow_const (Or.inl hy0.ne')).const_mul c₂
    have hd12 : HasDerivAt (fun z : ℝ ↦ c₁ * z ^ ν + c₂ * z ^ (2 * ν))
        (c₁ * (ν * y ^ (ν - 1)) + c₂ * ((2 * ν) * y ^ (2 * ν - 1))) y := hd1.add hd2
    refine (hd12.congr_of_eventuallyEq hev.symm).congr_deriv ?_
    rw [lambdaFn_twoTermSlowlyVarying_eq hy0, twoTermRemainder_apply,
      Real.rpow_sub_one hy0.ne' ν, Real.rpow_sub_one hy0.ne' (2 * ν)]
    have hyν : 0 < y ^ ν := Real.rpow_pos_of_pos hy0 ν
    have hy2ν : y ^ (2 * ν) = y ^ ν * y ^ ν := by
      rw [← Real.rpow_add hy0]; ring_nf
    have hden : c₁ + c₂ * y ^ ν ≠ 0 := by positivity
    rw [hy2ν]
    field_simp [hy0.ne', hden]
    ring
  continuousOn_delta := by
    refine ContinuousOn.div (continuousOn_const.mul ?_)
      (continuousOn_const.add (continuousOn_const.mul ?_)) fun y hy ↦ ?_
    · exact ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (mem_Ioc.mp hy).1.ne'
    · exact ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (mem_Ioc.mp hy).1.ne'
    · have : 0 < y ^ ν := Real.rpow_pos_of_pos (mem_Ioc.mp hy).1 ν
      positivity
  tendsto_delta_nhdsGT_zero := by
    have hrpow0 : Tendsto (fun y : ℝ ↦ y ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hcont : Tendsto (fun y : ℝ ↦ y ^ ν) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ ν)) :=
        (Real.continuous_rpow_const hν0.le).continuousAt.tendsto
      rw [Real.zero_rpow hν0.ne'] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun y : ℝ ↦ ν * c₂ * y ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hrpow0.const_mul (ν * c₂)
    have hden : Tendsto (fun y : ℝ ↦ c₁ + c₂ * y ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 c₁) := by
      simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hrpow0.const_mul c₂)
    have hdiv := hnum.div hden hc₁.ne'
    rw [zero_div] at hdiv
    exact hdiv.congr fun y ↦ (twoTermRemainder_apply ν c₁ c₂ y).symm

/-- Exact asymptotic proportionality $\delta(y) / \Lambda(y) \to \nu c_2 / c_1^2 > 0$ as
$y \downarrow 0$ for the two-term fractional critical intensity sequence. -/
theorem tendsto_twoTermRemainder_div_lambdaFn {ν c₁ c₂ : ℝ}
    (hν0 : 0 < ν) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Tendsto
      (fun y : ℝ ↦ twoTermRemainder ν c₁ c₂ y / lambdaFn ν (twoTermSlowlyVarying ν c₁ c₂) y)
      (𝓝[>] (0 : ℝ)) (𝓝 (ν * c₂ / c₁ ^ 2)) := by
  have hrpow0 : Tendsto (fun y : ℝ ↦ y ^ ν) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont : Tendsto (fun y : ℝ ↦ y ^ ν) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ ν)) :=
      (Real.continuous_rpow_const hν0.le).continuousAt.tendsto
    rw [Real.zero_rpow hν0.ne'] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun y : ℝ ↦ (c₁ + c₂ * y ^ ν) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (c₁ ^ 2)) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.add (hrpow0.const_mul c₂)).pow 2
  have hlim : Tendsto (fun y : ℝ ↦ ν * c₂ / (c₁ + c₂ * y ^ ν) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (ν * c₂ / c₁ ^ 2)) :=
    tendsto_const_nhds.div hden (pow_ne_zero 2 hc₁.ne')
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy0 : 0 < y)
  have hyν : 0 < y ^ ν := Real.rpow_pos_of_pos hy0 ν
  have hsum_pos : 0 < c₁ + c₂ * y ^ ν := by positivity
  rw [twoTermRemainder_apply, lambdaFn_twoTermSlowlyVarying_eq hy0]
  have hfac : c₁ * y ^ ν + c₂ * y ^ (2 * ν) = y ^ ν * (c₁ + c₂ * y ^ ν) := by
    have h2 : y ^ (2 * ν) = y ^ ν * y ^ ν := by rw [← Real.rpow_add hy0]; ring_nf
    rw [h2]; ring
  rw [hfac]
  field_simp [hyν.ne', hsum_pos.ne']

/-- Joint inhabitation of a critical continuous-time Markov branching semigroup with
`HasRemainderRepresentation` and nontrivial remainder $\delta(y) \sim (\nu c_2 / c_1^2) \Lambda(y)$.
-/
theorem exists_mbp_with_hasRemainderRepresentation_nontrivial_drift {ν c₁ c₂ : ℝ}
    (hν0 : 0 < ν) (hν2 : ν < 1 / 2) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ) (L δ : ℝ → ℝ),
      IsMarkovBranchingSemigroup P a ∧ IsCriticalBranchingIntensity a ∧
      HasRemainderRepresentation a ν L δ ∧
      Tendsto (fun y : ℝ ↦ δ y / lambdaFn ν L y) (𝓝[>] (0 : ℝ)) (𝓝 (ν * c₂ / c₁ ^ 2)) := by
  obtain ⟨P, hP⟩ := exists_isMarkovBranchingSemigroup_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂
  exact ⟨P, twoTermFractionalIntensity ν c₁ c₂, twoTermSlowlyVarying ν c₁ c₂,
    twoTermRemainder ν c₁ c₂, hP,
    isCriticalBranchingIntensity_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂,
    hasRemainderRepresentation_twoTermFractionalIntensity hν0 hν2 hc₁ hc₂,
    tendsto_twoTermRemainder_div_lambdaFn hν0 hc₁ hc₂⟩

end TwoTermWitness

/-! ### 3. Erratum 1 counterexamples (`\label{MyTh:1}` `(1.13)` & `\label{MyTh:2}` `(1.15)`) -/

section ErratumOne

/-- Exact closed-form survival probability $q(t) = (a_0 \nu t + 1)^{-1/\nu}$ for all $t \ge 0$
when $f(s) = a_0 (1 - s)^{1 + \nu}$. -/
theorem mbpSurvivalProb_fractionalBinomialIntensity {P : ℝ → ℕ → Measure ℕ} {ν a₀ : ℝ}
    (hP : IsMarkovBranchingSemigroup P (fractionalBinomialIntensity ν a₀))
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) {t : ℝ} (ht : 0 ≤ t) :
    mbpSurvivalProb P t = (a₀ * ν * t + 1) ^ (-(1 / ν)) := by
  have hcrit := isCriticalBranchingIntensity_fractionalBinomialIntensity hν0 hν1 ha₀
  let q : ℝ → ℝ := fun u ↦ (a₀ * ν * u + 1) ^ (-(1 / ν))
  let y₁ : ℝ → ℂ := fun u ↦ mbpCPGF P u 0
  let y₂ : ℝ → ℂ := fun u ↦ ((1 - q u : ℝ) : ℂ)
  have hq_mem : ∀ u ≥ (0 : ℝ), q u ∈ Icc (0 : ℝ) 1 := fun u hu ↦ by
    have hprod_nn : 0 ≤ a₀ * ν * u := by positivity
    have hbase1 : 1 ≤ a₀ * ν * u + 1 := by linarith
    have hbase0 : 0 < a₀ * ν * u + 1 := by linarith
    exact ⟨(Real.rpow_pos_of_pos hbase0 _).le,
      Real.rpow_le_one_of_one_le_of_nonpos hbase1 (neg_nonpos.mpr (by positivity))⟩
  have hy₂_mem : ∀ u ≥ (0 : ℝ), ‖y₂ u‖ ≤ 1 := fun u hu ↦ by
    rcases hq_mem u hu with ⟨hq0, hq1⟩
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hy₂_deriv : ∀ u ≥ (0 : ℝ),
      HasDerivWithinAt y₂ (infinitesimalCPGF (fractionalBinomialIntensity ν a₀) (y₂ u))
        (Ici 0) u := fun u hu ↦ by
    have hprod_nn : 0 ≤ a₀ * ν * u := by positivity
    have hbase0 : 0 < a₀ * ν * u + 1 := by linarith
    have hd_lin : HasDerivAt (fun v : ℝ ↦ a₀ * ν * v + 1) (a₀ * ν) u := by
      simpa using ((hasDerivAt_id u).const_mul (a₀ * ν)).add_const 1
    have hd_q : HasDerivAt q (-a₀ * q u ^ (1 + ν)) u := by
      have hd_raw := (Real.hasDerivAt_rpow_const (p := -(1 / ν)) (Or.inl hbase0.ne')).comp
        u hd_lin
      refine hd_raw.congr_deriv ?_
      dsimp only [q, Function.comp_apply]
      rw [← Real.rpow_mul hbase0.le]
      have hexp : -(1 / ν) - 1 = -(1 / ν) * (1 + ν) := by field_simp [hν0.ne']; ring
      rw [hexp]
      field_simp [hν0.ne']
    have hd_1q : HasDerivWithinAt (fun v : ℝ ↦ 1 - q v) (a₀ * q u ^ (1 + ν)) (Ici 0) u := by
      simpa using (hd_q.const_sub 1).hasDerivWithinAt (s := Ici 0)
    have h1q_mem : 1 - q u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [(hq_mem u hu).2],
      by linarith [(hq_mem u hu).1]⟩
    have hf_val : infinitesimalPGF (fractionalBinomialIntensity ν a₀) (1 - q u) =
        a₀ * q u ^ (1 + ν) := by
      rw [infinitesimalPGF_fractionalBinomialIntensity hν0 hν1 ha₀ h1q_mem, sub_sub_cancel]
    have h1q_abs : |1 - q u| ≤ 1 := abs_le.mpr ⟨by linarith [h1q_mem.1], h1q_mem.2⟩
    have hd_C := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivWithinAt u hd_1q
    refine hd_C.congr_deriv ?_
    simp only [Complex.ofRealCLM_apply, ← hf_val]
    exact (hP.infinitesimalCPGF_ofReal h1q_abs).symm
  have hy_eq := hP.eqOn_Ici_of_hasDerivWithinAt_infinitesimalCPGF hcrit (y₁ := y₁) (y₂ := y₂)
    (fun u hu ↦ hP.norm_mbpCPGF_le_one hu (by norm_num)) hy₂_mem
    (fun u hu ↦ hP.hasDerivWithinAt_mbpCPGF_Ici hu (by norm_num)) hy₂_deriv
    (by dsimp only [y₁, y₂, q]; simp [hP.mbpCPGF_zero_time])
  have h1 := hy_eq ht
  dsimp only [y₁, y₂] at h1
  rw [← Complex.ofReal_zero, hP.mbpCPGF_ofReal ht (s := 0) (by norm_num)] at h1
  have hreal : TauCeti.Probability.pgf id (P t 1) 0 = 1 - q t := Complex.ofReal_injective h1
  rw [mbpSurvivalProb_def, mbpSurvivalPGF_def, hreal]
  ring

/-- The Karamata slowly varying scaling function `karamataNormFn P ν (fun _ ↦ a₀) t` is the
constant $a_0^{-1/\nu}$. -/
theorem karamataNormFn_fractionalBinomialIntensity (P : ℝ → ℕ → Measure ℕ) {ν a₀ : ℝ}
    (t : ℝ) : karamataNormFn P ν (fun _ ↦ a₀) t = a₀ ^ (-(1 / ν)) := rfl

/-- When $\delta \equiv 0$, the second-order survival drift $\mho(t)$ vanishes identically. -/
theorem secondOrderSurvivalDrift_zero (P : ℝ → ℕ → Measure ℕ) (t : ℝ) :
    secondOrderSurvivalDrift P (fun _ ↦ 0) t = 0 := by
  rw [secondOrderSurvivalDrift_def, secondOrderDrift_def, intervalIntegral.integral_zero]

private lemma tendsto_mul_rpow_one_add_inv_sub_one {c p : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ t * ((1 + (c * t)⁻¹) ^ p - 1)) atTop (𝓝 (p * c⁻¹)) := by
  have hd0 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ p) p (0 : ℝ) := by
    have hg : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).const_add 1
    have h01 : (1 : ℝ) + (0 : ℝ) = 1 := add_zero 1
    have hf : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * (1 + (0 : ℝ)) ^ (p - 1)) (1 + (0 : ℝ)) := by
      rw [h01]
      exact Real.hasDerivAt_rpow_const (x := (1 : ℝ)) (p := p) (Or.inl one_ne_zero)
    refine (hf.comp (0 : ℝ) hg).congr_deriv ?_
    simp [Real.one_rpow]
  have hslope := hd0.tendsto_slope_zero
  simp only [zero_add, smul_eq_mul] at hslope
  rw [show (1 + (0 : ℝ)) ^ p = 1 by simp] at hslope
  have hinv : Tendsto (fun t : ℝ ↦ (c * t)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(tendsto_id.const_mul_atTop hc).inv_tendsto_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact inv_ne_zero (mul_pos hc ht).ne'
  have hlim := (hslope.comp hinv).const_mul c⁻¹
  rw [mul_comm c⁻¹ p] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hct : c * t ≠ 0 := (mul_pos hc ht).ne'
  dsimp only [Function.comp_apply]
  rw [inv_inv]
  field_simp [hc.ne', ht.ne']

/-- **Counterexample to literal Theorem 1 (`(1.13)`) when $\delta \equiv 0$**:
for $f(s) = a_0 (1 - s)^{1 + \nu}$, the Basic assumptions hold with $\delta \equiv 0$ and
$\mho(t) \equiv 0$, yet $t\bigl(q(t) / (\mathcal{N}(t)/(\nu t)^{1/\nu}) - 1\bigr) \to
-a_0^{-1}/\nu^2 \ne 0$. -/
theorem erratum_theorem1_survival_asymptotic_counterexample {P : ℝ → ℕ → Measure ℕ} {ν a₀ : ℝ}
    (hP : IsMarkovBranchingSemigroup P (fractionalBinomialIntensity ν a₀))
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    Tendsto
      (fun t : ℝ ↦
        t * (mbpSurvivalProb P t / (karamataNormFn P ν (fun _ ↦ a₀) t / (ν * t) ^ (1 / ν)) - 1))
      atTop (𝓝 (-(a₀⁻¹ / ν ^ 2))) ∧ -(a₀⁻¹ / ν ^ 2) ≠ 0 := by
  refine ⟨?_, ?_⟩
  · have hlim := tendsto_mul_rpow_one_add_inv_sub_one (p := -(1 / ν)) (mul_pos ha₀ hν0)
    have hval : -(1 / ν) * (a₀ * ν)⁻¹ = -(a₀⁻¹ / ν ^ 2) := by
      field_simp [ha₀.ne', hν0.ne']
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mbpSurvivalProb_fractionalBinomialIntensity hP hν0 hν1 ha₀ ht.le,
      karamataNormFn_fractionalBinomialIntensity]
    have hνt : 0 < ν * t := mul_pos hν0 ht
    have haνt : 0 < a₀ * ν * t := mul_pos (mul_pos ha₀ hν0) ht
    have hden : a₀ ^ (-(1 / ν)) / (ν * t) ^ (1 / ν) = (a₀ * ν * t) ^ (-(1 / ν)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hνt.le,
        ← Real.mul_rpow ha₀.le hνt.le, mul_assoc]
    rw [hden, ← Real.div_rpow (by positivity) haνt.le]
    have hquot : (a₀ * ν * t + 1) / (a₀ * ν * t) = 1 + ((a₀ * ν) * t)⁻¹ := by
      field_simp [ha₀.ne', hν0.ne', ht.ne']
    rw [hquot]
  · have : 0 < a₀⁻¹ / ν ^ 2 := by positivity
    linarith

/-- **Counterexample to literal Theorem 2 (`(1.15)`) when $\delta \equiv 0$**:
for $f(s) = a_0 (1 - s)^{1 + \nu}$, $\mho(t) \equiv 0$, yet
$t\bigl((\nu t)^{1 + 1/\nu} P_{11}(t) / (\mathcal{N}(t)/a_0) - 1\bigr) \to
-((1 + ν)/\nu^2) a_0^{-1} \ne 0$. -/
theorem erratum_theorem2_p11_asymptotic_counterexample {P : ℝ → ℕ → Measure ℕ} {ν a₀ : ℝ}
    (hP : IsMarkovBranchingSemigroup P (fractionalBinomialIntensity ν a₀))
    (hν0 : 0 < ν) (hν1 : ν < 1) (ha₀ : 0 < a₀) :
    Tendsto
      (fun t : ℝ ↦
        t * (((ν * t) ^ (1 + 1 / ν) * (P t 1).real {1}) /
          (karamataNormFn P ν (fun _ ↦ a₀) t / a₀) - 1))
      atTop (𝓝 (-((1 + ν) / ν ^ 2 * a₀⁻¹))) ∧ -((1 + ν) / ν ^ 2 * a₀⁻¹) ≠ 0 := by
  have hcrit := isCriticalBranchingIntensity_fractionalBinomialIntensity hν0 hν1 ha₀
  refine ⟨?_, ?_⟩
  · have hlim := tendsto_mul_rpow_one_add_inv_sub_one (p := -(1 + 1 / ν)) (mul_pos ha₀ hν0)
    have hval : -(1 + 1 / ν) * (a₀ * ν)⁻¹ = -((1 + ν) / ν ^ 2 * a₀⁻¹) := by
      field_simp [ha₀.ne', hν0.ne']
      ring
    rw [hval] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [hP.mbp_real_one_one_eq_div hcrit ht.le, fractionalBinomialIntensity_zero,
      karamataNormFn_fractionalBinomialIntensity]
    have hq_mem : 1 - mbpSurvivalProb P t ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [hP.mbpSurvivalProb_le_one t],
       by linarith [(hP.mbpSurvivalProb_pos ht.le).le]⟩
    rw [infinitesimalPGF_fractionalBinomialIntensity hν0 hν1 ha₀ hq_mem, sub_sub_cancel,
      mul_div_cancel_left₀ _ ha₀.ne',
      mbpSurvivalProb_fractionalBinomialIntensity hP hν0 hν1 ha₀ ht.le,
      ← Real.rpow_mul (by positivity)]
    have hexp : -(1 / ν) * (1 + ν) = -(1 + 1 / ν) := by field_simp [hν0.ne']; ring
    rw [hexp]
    have hνt : 0 < ν * t := mul_pos hν0 ht
    have haνt : 0 < a₀ * ν * t := mul_pos (mul_pos ha₀ hν0) ht
    have hden : a₀ ^ (-(1 / ν)) / a₀ = a₀ ^ (-(1 + 1 / ν)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ha₀]
      congr 1; ring
    rw [hden]
    calc t * ((1 + ((a₀ * ν) * t)⁻¹) ^ (-(1 + 1 / ν)) - 1)
        = t * (((a₀ * ν * t + 1) / (a₀ * ν * t)) ^ (-(1 + 1 / ν)) - 1) := by
          have hquot : 1 + ((a₀ * ν) * t)⁻¹ = (a₀ * ν * t + 1) / (a₀ * ν * t) := by
            field_simp [ha₀.ne', hν0.ne', ht.ne']
          rw [hquot]
      _ = t * (((ν * t) ^ (1 + 1 / ν) * (a₀ * ν * t + 1) ^ (-(1 + 1 / ν))) /
            a₀ ^ (-(1 + 1 / ν)) - 1) := by
          congr 2
          rw [Real.div_rpow (by positivity) haνt.le, Real.rpow_neg haνt.le,
            div_inv_eq_mul, mul_comm ((a₀ * ν * t + 1) ^ (-(1 + 1 / ν))),
            mul_assoc a₀ ν t, Real.mul_rpow ha₀.le hνt.le,
            Real.rpow_neg ha₀.le, div_inv_eq_mul]
          ring
  · have : 0 < (1 + ν) / ν ^ 2 * a₀⁻¹ := by positivity
    linarith

end ErratumOne

/-! ### 4. Erratum 2 counterexample (`\label{MyTh:4}` `(1.23)` sharp supremum prefactor) -/

section ErratumTwo

/-- Leading coefficient of $(\ln t)/t$ in $\Delta(t; \theta)$ from `(3.13)`:
$\frac{\theta^\nu}{(1 + \theta^\nu)^{2 + 1/\nu}} \frac{1 + \nu}{\nu^3}$. -/
@[expose] def laplaceErrorPrefactor (ν θ : ℝ) : ℝ :=
  (θ ^ ν / (1 + θ ^ ν) ^ (2 + 1 / ν)) * ((1 + ν) / ν ^ 3)

/-- Definitional unfolding of `laplaceErrorPrefactor`. -/
theorem laplaceErrorPrefactor_def (ν θ : ℝ) :
    laplaceErrorPrefactor ν θ = (θ ^ ν / (1 + θ ^ ν) ^ (2 + 1 / ν)) * ((1 + ν) / ν ^ 3) := rfl

/-- Pointwise evaluation of `laplaceErrorPrefactor`. -/
@[simp, grind =]
theorem laplaceErrorPrefactor_apply (ν θ : ℝ) :
    laplaceErrorPrefactor ν θ = (θ ^ ν / (1 + θ ^ ν) ^ (2 + 1 / ν)) * ((1 + ν) / ν ^ 3) := rfl

private lemma rpow_one_add_inv_le_optimal {ν x : ℝ} (hν0 : 0 < ν) (hx : 0 < x) :
    x / (1 + x) ^ (2 + 1 / ν) ≤
      (ν / (1 + ν)) / (1 + ν / (1 + ν)) ^ (2 + 1 / ν) := by
  let φ : ℝ → ℝ := fun z ↦ z / (1 + z) ^ (2 + 1 / ν)
  let x₀ : ℝ := ν / (1 + ν)
  have hx₀_pos : 0 < x₀ := by positivity
  have hd : ∀ u > (0 : ℝ),
      HasDerivAt φ ((1 + u) ^ (2 + 1 / ν - 1) * (1 - (1 + 1 / ν) * u) /
        ((1 + u) ^ (2 + 1 / ν)) ^ 2) u := fun u hu ↦ by
    have hu1 : 0 < 1 + u := by linarith
    have hd_den : HasDerivAt (fun z : ℝ ↦ (1 + z) ^ (2 + 1 / ν))
        ((2 + 1 / ν) * (1 + u) ^ (2 + 1 / ν - 1)) u := by
      have h1 := (Real.hasDerivAt_rpow_const (p := 2 + 1 / ν) (Or.inl hu1.ne')).comp u
        ((hasDerivAt_id u).const_add 1)
      simpa only [Function.comp_def, mul_one] using h1
    refine ((hasDerivAt_id u).div hd_den (Real.rpow_pos_of_pos hu1 _).ne').congr_deriv ?_
    dsimp only [id_eq]
    rw [Real.rpow_sub_one hu1.ne' (2 + 1 / ν)]
    have hpow_ne : (1 + u) ^ (2 + 1 / ν) ≠ 0 := (Real.rpow_pos_of_pos hu1 _).ne'
    field_simp [hu1.ne', hpow_ne]
    ring
  have hmono : MonotoneOn φ (Ioc (0 : ℝ) x₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 x₀)
      (fun u hu ↦ (hd u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (interior_subset hu).1).hasDerivWithinAt) fun u hu ↦ ?_
    rw [interior_Ioc] at hu
    rcases mem_Ioo.mp hu with ⟨hu_gt, hu_lt⟩
    have hu1 : 0 < 1 + u := by linarith
    have hsign : 0 ≤ 1 - (1 + 1 / ν) * u := by
      have h1 : (1 + 1 / ν) * u ≤ (1 + 1 / ν) * x₀ :=
        mul_le_mul_of_nonneg_left hu_lt.le (by positivity)
      have h2 : (1 + 1 / ν) * x₀ = 1 := by
        dsimp only [x₀]; field_simp [hν0.ne', (by positivity : 1 + ν ≠ 0)]; ring
      linarith
    exact div_nonneg (mul_nonneg (Real.rpow_pos_of_pos hu1 _).le hsign) (sq_nonneg _)
  have hanti : AntitoneOn φ (Ici x₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici x₀)
      (fun u hu ↦ (hd u (hx₀_pos.trans_le hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hd u (hx₀_pos.trans_le (interior_subset hu))).hasDerivWithinAt) fun u hu ↦ ?_
    rw [interior_Ici] at hu
    have hu_gt : x₀ < u := mem_Ioi.mp hu
    have hu1 : 0 < 1 + u := by linarith [hx₀_pos.trans hu_gt]
    have hsign : 1 - (1 + 1 / ν) * u ≤ 0 := by
      have h1 : (1 + 1 / ν) * x₀ ≤ (1 + 1 / ν) * u :=
        mul_le_mul_of_nonneg_left hu_gt.le (by positivity)
      have h2 : (1 + 1 / ν) * x₀ = 1 := by
        dsimp only [x₀]; field_simp [hν0.ne', (by positivity : 1 + ν ≠ 0)]; ring
      linarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Real.rpow_pos_of_pos hu1 _).le hsign) (sq_nonneg _)
  rcases le_total x x₀ with hle | hge
  · exact hmono ⟨hx, hle⟩ ⟨hx₀_pos, le_rfl⟩ hle
  · exact hanti le_rfl hge hge

private lemma laplaceErrorPrefactor_at_optimal {ν : ℝ} (hν0 : 0 < ν) :
    ((ν / (1 + ν)) / (1 + ν / (1 + ν)) ^ (2 + 1 / ν)) * ((1 + ν) / ν ^ 3) =
      (1 + ν) ^ (2 + 1 / ν) / (ν ^ 2 * (1 + 2 * ν) ^ (2 + 1 / ν)) := by
  have h1ν : 0 < 1 + ν := by positivity
  have h12ν : 0 < 1 + 2 * ν := by positivity
  have hsum : 1 + ν / (1 + ν) = (1 + 2 * ν) / (1 + ν) := by
    field_simp [h1ν.ne']; ring
  rw [hsum, Real.div_rpow h12ν.le h1ν.le]
  have hpow1 : (1 + ν) ^ (2 + 1 / ν) ≠ 0 := (Real.rpow_pos_of_pos h1ν _).ne'
  have hpow2 : (1 + 2 * ν) ^ (2 + 1 / ν) ≠ 0 := (Real.rpow_pos_of_pos h12ν _).ne'
  field_simp [hν0.ne', h1ν.ne', hpow1, hpow2]

/-- Exact supremum of the leading prefactor in `(3.13)` over $\theta \in (0, \infty)$:
$\sup_{\theta > 0} \frac{\theta^\nu}{(1 + \theta^\nu)^{2 + 1/\nu}} \frac{1 + \nu}{\nu^3} =
\frac{(1 + \nu)^{2 + 1/\nu}}{\nu^2 (1 + 2\nu)^{2 + 1/\nu}}$. -/
theorem sSup_laplaceErrorPrefactor_eq {ν : ℝ} (hν0 : 0 < ν) :
    sSup (laplaceErrorPrefactor ν '' Ioi (0 : ℝ)) =
      (1 + ν) ^ (2 + 1 / ν) / (ν ^ 2 * (1 + 2 * ν) ^ (2 + 1 / ν)) := by
  let M : ℝ := (1 + ν) ^ (2 + 1 / ν) / (ν ^ 2 * (1 + 2 * ν) ^ (2 + 1 / ν))
  have hub : ∀ y ∈ laplaceErrorPrefactor ν '' Ioi (0 : ℝ), y ≤ M := by
    rintro _ ⟨θ, hθ : 0 < θ, rfl⟩
    dsimp only [M]
    rw [laplaceErrorPrefactor_apply, ← laplaceErrorPrefactor_at_optimal hν0]
    exact mul_le_mul_of_nonneg_right
      (rpow_one_add_inv_le_optimal hν0 (Real.rpow_pos_of_pos hθ ν)) (by positivity)
  have hne : (laplaceErrorPrefactor ν '' Ioi (0 : ℝ)).Nonempty :=
    ⟨laplaceErrorPrefactor ν 1, 1, zero_lt_one, rfl⟩
  have hmem : M ∈ laplaceErrorPrefactor ν '' Ioi (0 : ℝ) := by
    refine ⟨(ν / (1 + ν)) ^ (1 / ν), Real.rpow_pos_of_pos (by positivity) _, ?_⟩
    rw [laplaceErrorPrefactor_apply, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hν0.ne', Real.rpow_one, laplaceErrorPrefactor_at_optimal hν0]
  exact le_antisymm (csSup_le hne hub) (le_csSup ⟨M, hub⟩ hmem)

/-- **Refutation of the `(1.23)` supremum constant in Theorem 4**:
for every $0 < \nu < 1$, the sharp supremum of the `(3.13)` prefactor over $\theta \in (0, \infty)$
is strictly less than $\frac{4}{27}\frac{1 + \nu}{\nu^3}$ and hence strictly less than
$\frac{1 + \nu}{\nu^3}$. -/
theorem erratum_theorem4_prefactor_strict_ineq {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1) :
    sSup (laplaceErrorPrefactor ν '' Ioi (0 : ℝ)) < (4 / 27) * ((1 + ν) / ν ^ 3) ∧
      sSup (laplaceErrorPrefactor ν '' Ioi (0 : ℝ)) < (1 + ν) / ν ^ 3 := by
  rw [sSup_laplaceErrorPrefactor_eq hν0, ← laplaceErrorPrefactor_at_optimal hν0]
  let x₀ : ℝ := ν / (1 + ν)
  have hx₀_pos : 0 < x₀ := by positivity
  have h1x₀ : 1 < 1 + x₀ := by linarith
  have h1ν_gt : 3 < 2 + 1 / ν := by
    have : 1 < 1 / ν := one_lt_one_div hν0 hν1
    linarith
  have hrpow_lt : (1 + x₀) ^ (3 : ℝ) < (1 + x₀) ^ (2 + 1 / ν) :=
    Real.rpow_lt_rpow_of_exponent_lt h1x₀ h1ν_gt
  have hcubic : 27 * x₀ ≤ 4 * (1 + x₀) ^ 3 := by
    nlinarith [sq_nonneg (2 * x₀ - 1)]
  have hstep1 : x₀ / (1 + x₀) ^ (2 + 1 / ν) < 4 / 27 := by
    have hpos3 : 0 < (1 + x₀) ^ (3 : ℝ) := Real.rpow_pos_of_pos (by linarith) 3
    have hlt1 : x₀ / (1 + x₀) ^ (2 + 1 / ν) < x₀ / (1 + x₀) ^ (3 : ℝ) :=
      div_lt_div_of_pos_left hx₀_pos hpos3 hrpow_lt
    have hle2 : x₀ / (1 + x₀) ^ (3 : ℝ) ≤ 4 / 27 := by
      have hr3 : (1 + x₀) ^ (3 : ℝ) = (1 + x₀) ^ (3 : ℕ) := Real.rpow_natCast (1 + x₀) 3
      rw [hr3, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hlt1.trans_le hle2
  have hcoeff_pos : 0 < (1 + ν) / ν ^ 3 := by positivity
  have h1 : x₀ / (1 + x₀) ^ (2 + 1 / ν) * ((1 + ν) / ν ^ 3) < (4 / 27) * ((1 + ν) / ν ^ 3) :=
    mul_lt_mul_of_pos_right hstep1 hcoeff_pos
  refine ⟨h1, h1.trans ?_⟩
  have h427 : (4 / 27 : ℝ) < 1 := by norm_num
  simpa only [one_mul] using mul_lt_mul_of_pos_right h427 hcoeff_pos

end ErratumTwo

/-! ### 5. Canonical `(1.12)` critical MBP witness ($\delta = \Lambda$) -/

section DeltaEqWitness

private def deltaEqPolyTerm (j : ℕ) : ℝ :=
  if j = 0 then 1 else if j = 1 then -2 else if j = 2 then 1 else 0

private def deltaEqPolyCoeff (j : ℕ) : ℝ :=
  (21 / 880 : ℝ) * fractionalBinomialIntensity (1 / 2 : ℝ) 1 j +
    (1 / 880 : ℝ) * deltaEqPolyTerm j

/-- Critical branching intensity sequence realizing condition `(1.12)` ($\delta = \Lambda$) with
$\nu = 1/2$ and $a_0 = 1/40$, obtained as the Cauchy product of
$\frac{21}{880}(1 - s)^{3/2} + \frac{1}{880}(1 - s)^2$ with $(1 + s/440)^{-1}$. -/
@[expose] def deltaEqWitnessIntensity (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((21 / 880 : ℝ) * fractionalBinomialIntensity (1 / 2 : ℝ) 1 j +
      (1 / 880 : ℝ) * (if j = 0 then 1 else if j = 1 then -2 else if j = 2 then 1 else 0)) *
      (-(1 / 440 : ℝ)) ^ (k - j)

/-- Definitional unfolding of `deltaEqWitnessIntensity`. -/
theorem deltaEqWitnessIntensity_def :
    deltaEqWitnessIntensity = fun k ↦ ∑ j ∈ Finset.range (k + 1),
      ((21 / 880 : ℝ) * fractionalBinomialIntensity (1 / 2 : ℝ) 1 j + (1 / 880 : ℝ) *
        (if j = 0 then 1 else if j = 1 then -2 else if j = 2 then 1 else 0)) *
        (-(1 / 440 : ℝ)) ^ (k - j) := rfl

/-- Pointwise evaluation of `deltaEqWitnessIntensity`. -/
theorem deltaEqWitnessIntensity_apply (k : ℕ) :
    deltaEqWitnessIntensity k = ∑ j ∈ Finset.range (k + 1),
      ((21 / 880 : ℝ) * fractionalBinomialIntensity (1 / 2 : ℝ) 1 j + (1 / 880 : ℝ) *
        (if j = 0 then 1 else if j = 1 then -2 else if j = 2 then 1 else 0)) *
        (-(1 / 440 : ℝ)) ^ (k - j) := rfl

/-- Slowly varying factor $\mathcal{L}(x) = \frac{\frac{1}{2} \cdot \frac{1}{40}}
{\frac{1}{2} + \frac{1}{40}(1 - x^{-1/2})}$ realizing `(1.12)` ($\delta = \Lambda$) at $\nu = 1/2$
and $a_0 = 1/40$. -/
@[expose] def deltaEqWitnessSV (x : ℝ) : ℝ :=
  ((1 / 2 : ℝ) * (1 / 40)) / (1 / 2 + (1 / 40 : ℝ) * (1 - x ^ (-(1 / 2 : ℝ))))

/-- Definitional unfolding of `deltaEqWitnessSV`. -/
theorem deltaEqWitnessSV_def : deltaEqWitnessSV = fun x ↦
    ((1 / 2 : ℝ) * (1 / 40)) / (1 / 2 + (1 / 40 : ℝ) * (1 - x ^ (-(1 / 2 : ℝ)))) := rfl

/-- Pointwise evaluation of `deltaEqWitnessSV`. -/
@[simp, grind =]
theorem deltaEqWitnessSV_apply (x : ℝ) : deltaEqWitnessSV x =
    ((1 / 2 : ℝ) * (1 / 40)) / (1 / 2 + (1 / 40 : ℝ) * (1 - x ^ (-(1 / 2 : ℝ)))) := rfl

/-- Remainder function $\delta(y) = \Lambda(y)$ for the canonical `(1.12)` witness. -/
@[expose] def deltaEqWitnessDelta (y : ℝ) : ℝ := lambdaFn (1 / 2) deltaEqWitnessSV y

/-- Definitional unfolding of `deltaEqWitnessDelta`. -/
theorem deltaEqWitnessDelta_def : deltaEqWitnessDelta = lambdaFn (1 / 2) deltaEqWitnessSV := rfl

/-- Pointwise evaluation of `deltaEqWitnessDelta`. -/
theorem deltaEqWitnessDelta_apply (y : ℝ) :
    deltaEqWitnessDelta y = lambdaFn (1 / 2) deltaEqWitnessSV y := rfl

private lemma deltaEqWitnessIntensity_eq_coeff_sum (k : ℕ) :
    deltaEqWitnessIntensity k =
      ∑ j ∈ Finset.range (k + 1), deltaEqPolyCoeff j * (-(1 / 440 : ℝ)) ^ (k - j) := rfl

private lemma deltaEqWitnessIntensity_succ (k : ℕ) :
    deltaEqWitnessIntensity (k + 1) =
      deltaEqPolyCoeff (k + 1) - (1 / 440 : ℝ) * deltaEqWitnessIntensity k := by
  simp_rw [deltaEqWitnessIntensity_eq_coeff_sum]
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum, add_comm,
    sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]; ring

private lemma deltaEqWitnessIntensity_add_two (k : ℕ) :
    deltaEqWitnessIntensity (k + 2) =
      (deltaEqPolyCoeff (k + 2) - (1 / 440 : ℝ) * deltaEqPolyCoeff (k + 1)) +
        (1 / 440 : ℝ) ^ 2 * deltaEqWitnessIntensity k := by
  rw [deltaEqWitnessIntensity_succ (k + 1), deltaEqWitnessIntensity_succ k]; ring

/-- Initial value `deltaEqWitnessIntensity 0 = 1 / 40`. -/
theorem deltaEqWitnessIntensity_zero : deltaEqWitnessIntensity 0 = 1 / 40 := by
  rw [deltaEqWitnessIntensity_eq_coeff_sum, Finset.sum_range_one, Nat.sub_zero, pow_zero,
    mul_one, deltaEqPolyCoeff, deltaEqPolyTerm]
  simp only [fractionalBinomialIntensity_zero, ↓reduceIte]; norm_num

/-- Diagonal value `deltaEqWitnessIntensity 1 = -(61 / 1600)`. -/
theorem deltaEqWitnessIntensity_one : deltaEqWitnessIntensity 1 = -(61 / 1600) := by
  rw [deltaEqWitnessIntensity_succ 0, deltaEqWitnessIntensity_zero, deltaEqPolyCoeff,
    deltaEqPolyTerm, fractionalBinomialIntensity_one]
  norm_num

private lemma fractionalBinomialIntensity_half_add_three (m : ℕ) :
    fractionalBinomialIntensity (1 / 2 : ℝ) 1 (m + 3) =
      fractionalBinomialIntensity (1 / 2 : ℝ) 1 (m + 2) *
        (((m : ℝ) + 1 / 2) / ((m : ℝ) + 3)) := by
  rw [show m + 3 = (m + 1) + 2 from rfl, fractionalBinomialIntensity_add_two,
    fractionalBinomialIntensity_add_two, Finset.prod_range_succ, Nat.factorial_succ]
  have hm3 : ((m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have hf : (((m + 2).factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 2).factorial_ne_zero
  push_cast; field_simp [hm3, hf]; ring

private lemma deltaEqPolyTerm_eq_zero_of_ge {j : ℕ} (hj : 3 ≤ j) : deltaEqPolyTerm j = 0 := by
  dsimp only [deltaEqPolyTerm]; split_ifs <;> first | omega | rfl

private lemma deltaEqPolyCoeff_diff_pos {m : ℕ} (hm : 1 ≤ m) :
    0 < deltaEqPolyCoeff (m + 3) - (1 / 440 : ℝ) * deltaEqPolyCoeff (m + 2) := by
  have hterm2 := deltaEqPolyTerm_eq_zero_of_ge (j := m + 2) (by omega)
  have hterm3 := deltaEqPolyTerm_eq_zero_of_ge (j := m + 3) (by omega)
  simp only [deltaEqPolyCoeff, hterm2, hterm3, mul_zero, add_zero]
  rw [fractionalBinomialIntensity_half_add_three m]
  have hb_pos : 0 < fractionalBinomialIntensity (1 / 2 : ℝ) 1 (m + 2) :=
    fractionalBinomialIntensity_pos_of_two_le (by norm_num) (by norm_num) one_pos (by omega)
  have hratio : (1 / 6 : ℝ) ≤ ((m : ℝ) + 1 / 2) / ((m : ℝ) + 3) := by
    rw [le_div_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hmul := mul_le_mul_of_nonneg_left hratio hb_pos.le
  nlinarith

private lemma deltaEqWitnessIntensity_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    0 < deltaEqWitnessIntensity k := by
  have hb2 : fractionalBinomialIntensity (1 / 2 : ℝ) 1 (0 + 2) = 3 / 8 := by
    rw [fractionalBinomialIntensity_add_two]; norm_num [Nat.factorial]
  have h2 : deltaEqWitnessIntensity 2 = 7161 / 704000 := by
    rw [deltaEqWitnessIntensity_succ 1, deltaEqWitnessIntensity_one, deltaEqPolyCoeff,
      deltaEqPolyTerm, show (2 : ℕ) = 0 + 2 from rfl, hb2]; norm_num
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | n
    · omega
    · omega
    · rw [h2]; norm_num
    · have hb3 : fractionalBinomialIntensity (1 / 2 : ℝ) 1 (1 + 2) = 1 / 16 := by
        rw [fractionalBinomialIntensity_add_two, Finset.prod_range_one]; norm_num [Nat.factorial]
      rw [deltaEqWitnessIntensity_succ 2, h2, deltaEqPolyCoeff, deltaEqPolyTerm,
        show (2 : ℕ) + 1 = 1 + 2 from rfl, hb3]; norm_num
    · rw [show n + 4 = (n + 2) + 2 from rfl, deltaEqWitnessIntensity_add_two]
      exact add_pos (deltaEqPolyCoeff_diff_pos (m := n + 1) (by omega))
        (mul_pos (by norm_num) (ih (n + 2) (by omega) (by omega)))

private lemma deltaEqWitnessIntensity_nonneg_of_ne_one (j : ℕ) (hj : j ≠ 1) :
    0 ≤ deltaEqWitnessIntensity j := by
  rcases j with _ | _ | n
  · rw [deltaEqWitnessIntensity_zero]; norm_num
  · exact absurd rfl hj
  · exact (deltaEqWitnessIntensity_pos_of_two_le (by omega)).le

private lemma summable_and_tsum_of_three_le_zero {f : ℕ → ℝ} (hf : ∀ j, 3 ≤ j → f j = 0) :
    Summable f ∧ ∑' j : ℕ, f j = f 0 + f 1 + f 2 := by
  have h0 : ∀ j ∉ Finset.range 3, f j = 0 := fun j hj ↦
    hf j (by rw [Finset.mem_range, not_lt] at hj; exact hj)
  refine ⟨summable_of_ne_finset_zero h0, ?_⟩
  rw [tsum_eq_sum h0]; simp [Finset.sum_range_succ, add_assoc]

private lemma summable_norm_of_nonneg_of_ne_one {f : ℕ → ℝ} (hf : Summable f)
    (hnn : ∀ j : ℕ, j ≠ 1 → 0 ≤ f j) : Summable (fun j : ℕ ↦ ‖f j‖) := by
  have h1 : Summable (fun j : ℕ ↦ if j = 1 then ‖f 1‖ - f 1 else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun j hj ↦ by simp_all
  refine (hf.add h1).congr fun j ↦ ?_
  by_cases hj : j = 1
  · subst hj; simp
  · simp [hj, Real.norm_eq_abs, abs_of_nonneg (hnn j hj)]

private lemma summable_norm_add_mul {f g : ℕ → ℝ} (c₁ c₂ : ℝ)
    (hf : Summable (fun j ↦ ‖f j‖)) (hg : Summable (fun j ↦ ‖g j‖)) :
    Summable (fun j ↦ ‖c₁ * f j + c₂ * g j‖) :=
  ((hf.mul_left |c₁|).add (hg.mul_left |c₂|)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦
    (norm_add_le _ _).trans <| by simp only [norm_mul, Real.norm_eq_abs]; rfl

private lemma summable_mul_pow_norm {f : ℕ → ℝ} (hf : Summable (fun j ↦ ‖f j‖)) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : Summable (fun j : ℕ ↦ ‖f j * s ^ j‖) :=
  hf.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩))

private lemma summable_norm_half_base :
    Summable (fun j : ℕ ↦ ‖fractionalBinomialIntensity (1 / 2 : ℝ) 1 j‖) :=
  summable_norm_of_nonneg_of_ne_one
    (summable_fractionalBinomialIntensity (by norm_num) (by norm_num) one_pos)
    (fractionalBinomialIntensity_nonneg_of_ne_one (by norm_num) (by norm_num) one_pos)

private lemma summable_norm_deltaEqPolyCoeff : Summable (fun j : ℕ ↦ ‖deltaEqPolyCoeff j‖) :=
  summable_norm_add_mul (21 / 880) (1 / 880) summable_norm_half_base
    (summable_and_tsum_of_three_le_zero fun j hj ↦ by simp [deltaEqPolyTerm_eq_zero_of_ge hj]).1

private lemma summable_norm_nat_mul_deltaEqPolyCoeff :
    Summable (fun j : ℕ ↦ ‖(j : ℝ) * deltaEqPolyCoeff j‖) := by
  have hb := summable_norm_of_nonneg_of_ne_one
    (isCriticalBranchingIntensity_fractionalBinomialIntensity (ν := (1 / 2 : ℝ)) (a₀ := 1)
      (by norm_num) (by norm_num) one_pos).summable_nat_mul
    fun j hj ↦ mul_nonneg (Nat.cast_nonneg _) (fractionalBinomialIntensity_nonneg_of_ne_one
      (ν := (1 / 2 : ℝ)) (a₀ := 1) (by norm_num) (by norm_num) one_pos j hj)
  have ht := (summable_and_tsum_of_three_le_zero (f := fun j : ℕ ↦ ‖(j : ℝ) * deltaEqPolyTerm j‖)
    fun j hj ↦ by simp [deltaEqPolyTerm_eq_zero_of_ge hj]).1
  refine (summable_norm_add_mul (21 / 880) (1 / 880) hb ht).congr fun j ↦ ?_
  dsimp only [deltaEqPolyCoeff]; congr 1; ring

private lemma tsum_deltaEqPolyCoeff : ∑' j : ℕ, deltaEqPolyCoeff j = 0 := by
  have hb := summable_fractionalBinomialIntensity (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) one_pos
  have ht := summable_and_tsum_of_three_le_zero (f := deltaEqPolyTerm)
    fun j hj ↦ deltaEqPolyTerm_eq_zero_of_ge hj
  have ht0 : ∑' j : ℕ, deltaEqPolyTerm j = 0 := by rw [ht.2]; simp [deltaEqPolyTerm]; norm_num
  rw [show deltaEqPolyCoeff = fun j : ℕ ↦ (21 / 880 : ℝ) * fractionalBinomialIntensity (1 / 2) 1 j +
      (1 / 880 : ℝ) * deltaEqPolyTerm j from rfl,
    Summable.tsum_add (hb.mul_left _) (ht.1.mul_left _), tsum_mul_left, tsum_mul_left,
    tsum_fractionalBinomialIntensity (by norm_num) (by norm_num) one_pos, ht0]; ring

private lemma tsum_nat_mul_deltaEqPolyCoeff : ∑' j : ℕ, (j : ℝ) * deltaEqPolyCoeff j = 0 := by
  have hbc := isCriticalBranchingIntensity_fractionalBinomialIntensity
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) one_pos
  have ht := summable_and_tsum_of_three_le_zero (f := fun j : ℕ ↦ (j : ℝ) * deltaEqPolyTerm j)
    fun j hj ↦ by rw [deltaEqPolyTerm_eq_zero_of_ge hj, mul_zero]
  have ht0 : ∑' j : ℕ, (j : ℝ) * deltaEqPolyTerm j = 0 := by rw [ht.2]; simp [deltaEqPolyTerm]
  rw [show (fun j : ℕ ↦ (j : ℝ) * deltaEqPolyCoeff j) = fun j : ℕ ↦
      (21 / 880 : ℝ) * ((j : ℝ) * fractionalBinomialIntensity (1 / 2) 1 j) +
        (1 / 880 : ℝ) * ((j : ℝ) * deltaEqPolyTerm j) from
      funext fun j ↦ by dsimp only [deltaEqPolyCoeff]; ring,
    Summable.tsum_add (hbc.summable_nat_mul.mul_left _) (ht.1.mul_left _),
    tsum_mul_left, tsum_mul_left, hbc.tsum_nat_mul, ht0]; ring

private lemma summable_norm_neg_inv440_pow : Summable (fun m : ℕ ↦ ‖(-(1 / 440 : ℝ)) ^ m‖) := by
  rw [show (fun m : ℕ ↦ ‖(-(1 / 440 : ℝ)) ^ m‖) = fun m : ℕ ↦ (1 / 440 : ℝ) ^ m from
    funext fun m ↦ by rw [Real.norm_eq_abs, abs_pow]; norm_num]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma summable_norm_nat_mul_neg_inv440_pow :
    Summable (fun m : ℕ ↦ ‖(m : ℝ) * (-(1 / 440 : ℝ)) ^ m‖) := by
  rw [show (fun m : ℕ ↦ ‖(m : ℝ) * (-(1 / 440 : ℝ)) ^ m‖) =
      fun m : ℕ ↦ (m : ℝ) ^ 1 * (1 / 440 : ℝ) ^ m from funext fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, pow_one]; norm_num]
  exact summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(1 / 440 : ℝ)‖ < 1)

private lemma hasSum_deltaEqWitnessIntensity : HasSum deltaEqWitnessIntensity 0 := by
  have h := hasSum_sum_range_mul_of_summable_norm summable_norm_deltaEqPolyCoeff
    summable_norm_neg_inv440_pow
  rw [tsum_deltaEqPolyCoeff, zero_mul] at h
  simpa only [← deltaEqWitnessIntensity_eq_coeff_sum] using h

/-- Summability of `deltaEqWitnessIntensity`. -/
theorem summable_deltaEqWitnessIntensity : Summable deltaEqWitnessIntensity :=
  hasSum_deltaEqWitnessIntensity.summable

/-- Zero-sum conservation $\sum_{k=0}^\infty a_k = 0$ for `deltaEqWitnessIntensity`. -/
theorem tsum_deltaEqWitnessIntensity : ∑' k : ℕ, deltaEqWitnessIntensity k = 0 :=
  hasSum_deltaEqWitnessIntensity.tsum_eq

/-- Criticality (`IsCriticalBranchingIntensity`, i.e. $\sum_{k=0}^\infty k a_k = 0$) of
`deltaEqWitnessIntensity`. -/
theorem isCriticalBranchingIntensity_deltaEqWitnessIntensity :
    IsCriticalBranchingIntensity deltaEqWitnessIntensity := by
  have h1 := hasSum_sum_range_mul_of_summable_norm summable_norm_nat_mul_deltaEqPolyCoeff
    summable_norm_neg_inv440_pow
  have h2 := hasSum_sum_range_mul_of_summable_norm summable_norm_deltaEqPolyCoeff
    summable_norm_nat_mul_neg_inv440_pow
  rw [tsum_nat_mul_deltaEqPolyCoeff, zero_mul] at h1
  rw [tsum_deltaEqPolyCoeff, zero_mul] at h2
  have hadd := h1.add h2; rw [add_zero] at hadd
  rw [show (fun k : ℕ ↦ (∑ j ∈ Finset.range (k + 1),
          ((j : ℝ) * deltaEqPolyCoeff j) * (-(1 / 440 : ℝ)) ^ (k - j)) +
        ∑ j ∈ Finset.range (k + 1),
          deltaEqPolyCoeff j * (((k - j : ℕ) : ℝ) * (-(1 / 440 : ℝ)) ^ (k - j))) =
      fun k : ℕ ↦ (k : ℝ) * deltaEqWitnessIntensity k from funext fun k ↦ by
    rw [deltaEqWitnessIntensity_eq_coeff_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : (j : ℝ) + ((k - j : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    rw [← hjk]; ring] at hadd
  exact ⟨hadd.summable, hadd.tsum_eq⟩

private lemma infinitesimalPGF_deltaEqWitnessIntensity {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    infinitesimalPGF deltaEqWitnessIntensity s =
      (1 - s) ^ (1 + (1 / 2 : ℝ)) * deltaEqWitnessSV (1 / (1 - s)) := by
  have hrs_lt : |-(1 / 440 : ℝ) * s| < 1 := by
    rw [abs_mul, abs_of_nonneg hs.1, show |-(1 / 440 : ℝ)| = 1 / 440 by norm_num]; linarith [hs.2]
  have hrs_norm : Summable (fun m : ℕ ↦ ‖(-(1 / 440 : ℝ) * s) ^ m‖) := by
    rw [show (fun m : ℕ ↦ ‖(-(1 / 440 : ℝ) * s) ^ m‖) = fun m : ℕ ↦ |-(1 / 440 : ℝ) * s| ^ m from
      funext fun m ↦ by rw [Real.norm_eq_abs, abs_pow]]
    exact summable_geometric_of_lt_one (abs_nonneg _) hrs_lt
  have hprod := hasSum_sum_range_mul_of_summable_norm
    (summable_mul_pow_norm summable_norm_deltaEqPolyCoeff hs) hrs_norm
  rw [show (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        (deltaEqPolyCoeff j * s ^ j) * (-(1 / 440 : ℝ) * s) ^ (k - j)) =
      fun k : ℕ ↦ deltaEqWitnessIntensity k * s ^ k from funext fun k ↦ by
    rw [deltaEqWitnessIntensity_eq_coeff_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [mul_pow, show (deltaEqPolyCoeff j * s ^ j) * ((-(1 / 440 : ℝ)) ^ (k - j) * s ^ (k - j)) =
        (deltaEqPolyCoeff j * (-(1 / 440 : ℝ)) ^ (k - j)) * (s ^ j * s ^ (k - j)) by ring,
      ← pow_add, Nat.add_sub_cancel' hjk]] at hprod
  have hb_s_tsum : ∑' j : ℕ, fractionalBinomialIntensity (1 / 2 : ℝ) 1 j * s ^ j =
      (1 - s) ^ (3 / 2 : ℝ) := by
    have h := infinitesimalPGF_fractionalBinomialIntensity (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) one_pos (Ico_subset_Icc_self hs)
    rw [infinitesimalPGF_def, one_mul] at h; norm_num at h ⊢; exact h
  have hq := summable_and_tsum_of_three_le_zero (f := fun j : ℕ ↦ deltaEqPolyTerm j * s ^ j)
    fun j hj ↦ by rw [deltaEqPolyTerm_eq_zero_of_ge hj, zero_mul]
  have hq_tsum : ∑' j : ℕ, deltaEqPolyTerm j * s ^ j = (1 - s) ^ 2 := by
    rw [hq.2]; simp [deltaEqPolyTerm]; ring
  have hp_s_tsum : ∑' j : ℕ, deltaEqPolyCoeff j * s ^ j =
      (21 / 880 : ℝ) * (1 - s) ^ (3 / 2 : ℝ) + (1 / 880 : ℝ) * (1 - s) ^ 2 := by
    rw [show (fun j : ℕ ↦ deltaEqPolyCoeff j * s ^ j) = fun j : ℕ ↦
        (21 / 880 : ℝ) * (fractionalBinomialIntensity (1 / 2) 1 j * s ^ j) +
          (1 / 880 : ℝ) * (deltaEqPolyTerm j * s ^ j) from
        funext fun j ↦ by dsimp only [deltaEqPolyCoeff]; ring,
      Summable.tsum_add ((summable_mul_pow_norm summable_norm_half_base hs).of_norm.mul_left _)
        (hq.1.mul_left _), tsum_mul_left, tsum_mul_left, hb_s_tsum, hq_tsum]
  have hrs_tsum : ∑' m : ℕ, (-(1 / 440 : ℝ) * s) ^ m = (1 + (1 / 440 : ℝ) * s)⁻¹ := by
    simpa [sub_neg_eq_add] using (hasSum_geometric_of_abs_lt_one hrs_lt).tsum_eq
  rw [infinitesimalPGF_def, hprod.tsum_eq, hp_s_tsum, hrs_tsum]
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let u : ℝ := (1 - s) ^ (1 / 2 : ℝ)
  have hu1 : u ≤ 1 := Real.rpow_le_one h1s.le (by linarith [hs.1]) (by norm_num)
  have hu2 : 1 - s = u ^ 2 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1s.le]; norm_num
  have hu3 : (1 - s) ^ (3 / 2 : ℝ) = u ^ 3 := by
    dsimp only [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul h1s.le]; norm_num
  have h1u : (1 - s) ^ (1 + (1 / 2 : ℝ)) = u ^ 3 := by norm_num [hu3]
  have hinv_u : (1 / (1 - s)) ^ (-(1 / 2 : ℝ)) = u := by
    dsimp only [u]; rw [one_div, Real.inv_rpow h1s.le, Real.rpow_neg h1s.le, inv_inv]
  have hs_u : s = 1 - u ^ 2 := by linarith [hu2]
  have hden_eq : 1 + (1 / 440 : ℝ) * (1 - u ^ 2) = (441 - u ^ 2) / 440 := by ring
  have hden_sv : 0 < 1 / 2 + (1 / 40 : ℝ) * (1 - u) := by linarith
  have h441 : 441 - u ^ 2 ≠ 0 := by have := Real.rpow_nonneg h1s.le (1 / 2 : ℝ); nlinarith
  rw [deltaEqWitnessSV_apply, hinv_u, h1u, hu3, hu2, hs_u, hden_eq, inv_div]
  field_simp [h441, hden_sv.ne']; ring

private lemma deltaEqWitnessSV_den_pos {x : ℝ} (hx : 1 ≤ x) :
    0 < 1 / 2 + (1 / 40 : ℝ) * (1 - x ^ (-(1 / 2 : ℝ))) := by
  have : x ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num); linarith

/-- Condition `(1.5)` (`HasSlowlyVaryingPGF`) holds for `deltaEqWitnessIntensity` with $\nu = 1/2$
and slowly varying factor `deltaEqWitnessSV`. -/
theorem hasSlowlyVaryingPGF_deltaEqWitness :
    HasSlowlyVaryingPGF deltaEqWitnessIntensity (1 / 2) deltaEqWitnessSV where
  nu_pos := by norm_num
  nu_lt_one := by norm_num
  isSlowlyVarying_L := by
    refine ⟨?_, fun c hc ↦ ?_⟩
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have := deltaEqWitnessSV_den_pos hx; rw [deltaEqWitnessSV_apply]; positivity
    · have hpow0 : Tendsto (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      have hden : Tendsto (fun x : ℝ ↦ 1 / 2 + (1 / 40 : ℝ) * (1 - x ^ (-(1 / 2 : ℝ))))
          atTop (𝓝 (21 / 40)) := by
        simpa only [sub_zero, mul_one, show (1 / 2 : ℝ) + 1 / 40 = 21 / 40 by norm_num] using
          ((hpow0.const_sub 1).const_mul (1 / 40 : ℝ)).const_add (1 / 2 : ℝ)
      have hlim1 : Tendsto deltaEqWitnessSV atTop (𝓝 (((1 / 2 : ℝ) * (1 / 40)) / (21 / 40))) :=
        ((tendsto_const_nhds (x := (1 / 2 : ℝ) * (1 / 40))).div hden (by norm_num)).congr
          fun _ ↦ rfl
      rw [← div_self (by norm_num : ((1 / 2 : ℝ) * (1 / 40)) / (21 / 40) ≠ 0)]
      exact (hlim1.comp (tendsto_id.const_mul_atTop hc)).div hlim1 (by norm_num)
  continuousOn_L := by
    have hcont_pow : ContinuousOn (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) (Ici (1 : ℝ)) :=
      ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (zero_lt_one.trans_le (mem_Ici.mp hx)).ne'
    rw [deltaEqWitnessSV_def]
    exact ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub hcont_pow)))
      fun x hx ↦ (deltaEqWitnessSV_den_pos (mem_Ici.mp hx)).ne'
  L_pos := fun x hx ↦ by
    have := deltaEqWitnessSV_den_pos hx; rw [deltaEqWitnessSV_apply]; positivity
  infinitesimalPGF_eq := fun _ hs ↦ infinitesimalPGF_deltaEqWitnessIntensity hs

private lemma deltaEqWitnessDelta_eq_of_pos {y : ℝ} (hy : 0 < y) :
    deltaEqWitnessDelta y =
      ((1 / 2 : ℝ) * (1 / 40) * y ^ (1 / 2 : ℝ)) /
        (1 / 2 + (1 / 40 : ℝ) * (1 - y ^ (1 / 2 : ℝ))) := by
  rw [deltaEqWitnessDelta_apply, lambdaFn_apply, deltaEqWitnessSV_apply, one_div y,
    Real.inv_rpow hy.le, Real.rpow_neg hy.le, inv_inv]; ring

/-- Basic assumptions `[f_\nu]` and `[\Lambda_\delta]` (`HasRemainderRepresentation`) hold for
`deltaEqWitnessIntensity` with $\nu = 1/2$, slowly varying factor `deltaEqWitnessSV`, and
remainder `deltaEqWitnessDelta = lambdaFn (1 / 2) deltaEqWitnessSV` (`(1.12)`). -/
theorem hasRemainderRepresentation_deltaEqWitness :
    HasRemainderRepresentation deltaEqWitnessIntensity (1 / 2)
      deltaEqWitnessSV deltaEqWitnessDelta where
  toHasSlowlyVaryingPGF := hasSlowlyVaryingPGF_deltaEqWitness
  hasDerivAt_lambdaFn := fun y hy ↦ by
    have hy0 : 0 < y := hy.1
    have hev : lambdaFn (1 / 2) deltaEqWitnessSV =ᶠ[𝓝 y] fun z : ℝ ↦
        ((1 / 2 : ℝ) * (1 / 40) * z ^ (1 / 2 : ℝ)) /
          (1 / 2 + (1 / 40 : ℝ) * (1 - z ^ (1 / 2 : ℝ))) := by
      filter_upwards [eventually_gt_nhds hy0] with z hz; exact deltaEqWitnessDelta_eq_of_pos hz
    have hd_pow : HasDerivAt (fun z : ℝ ↦ z ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * y ^ ((1 / 2 : ℝ) - 1)) y :=
      Real.hasDerivAt_rpow_const (Or.inl hy0.ne')
    have hd_num : HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * (1 / 40) * z ^ (1 / 2 : ℝ))
        ((1 / 2 : ℝ) * (1 / 40) * ((1 / 2 : ℝ) * y ^ ((1 / 2 : ℝ) - 1))) y := hd_pow.const_mul _
    have hd_den : HasDerivAt (fun z : ℝ ↦ 1 / 2 + (1 / 40 : ℝ) * (1 - z ^ (1 / 2 : ℝ)))
        ((1 / 40 : ℝ) * -((1 / 2 : ℝ) * y ^ ((1 / 2 : ℝ) - 1))) y := by
      simpa using ((hd_pow.const_sub 1).const_mul (1 / 40 : ℝ)).const_add (1 / 2 : ℝ)
    have hden_pos : 0 < 1 / 2 + (1 / 40 : ℝ) * (1 - y ^ (1 / 2 : ℝ)) := by
      have : y ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hy0.le hy.2 (by norm_num); linarith
    have h40 : 40 + 2 * (1 - y ^ (1 / 2 : ℝ)) ≠ 0 := by linarith
    refine ((hd_num.div hd_den hden_pos.ne').congr_of_eventuallyEq hev).congr_deriv ?_
    rw [← deltaEqWitnessDelta_apply, deltaEqWitnessDelta_eq_of_pos hy0,
      Real.rpow_sub_one hy0.ne' (1 / 2 : ℝ)]
    field_simp [hy0.ne', hden_pos.ne']; ring
  continuousOn_delta := by
    rw [deltaEqWitnessDelta_def]; exact hasSlowlyVaryingPGF_deltaEqWitness.continuousOn_lambdaFn
  tendsto_delta_nhdsGT_zero := by
    have hrpow0 : Tendsto (fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hct : ContinuousAt (fun y : ℝ ↦ y ^ (1 / 2 : ℝ)) 0 :=
        (Real.continuous_rpow_const (by norm_num)).continuousAt
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        hct.tendsto.mono_left nhdsWithin_le_nhds
    have hden : Tendsto (fun y : ℝ ↦ 1 / 2 + (1 / 40 : ℝ) * (1 - y ^ (1 / 2 : ℝ)))
        (𝓝[>] (0 : ℝ)) (𝓝 (21 / 40)) := by
      simpa only [sub_zero, mul_one, show (1 / 2 : ℝ) + 1 / 40 = 21 / 40 by norm_num] using
        ((hrpow0.const_sub 1).const_mul (1 / 40 : ℝ)).const_add (1 / 2 : ℝ)
    have hnum : Tendsto (fun y : ℝ ↦ (1 / 2 : ℝ) * (1 / 40) * y ^ (1 / 2 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using hrpow0.const_mul ((1 / 2 : ℝ) * (1 / 40))
    have hdiv := hnum.div hden (by norm_num)
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact (deltaEqWitnessDelta_eq_of_pos hy).symm

/-- **Joint non-vacuity witness for Basic assumptions and `(1.12)` ($\delta = \Lambda$)**:
there exists a genuine critical continuous-time Markov branching semigroup `P` with critical
intensity `a`, slowly varying factor `L`, and remainder `δ` satisfying
`HasRemainderRepresentation a (1 / 2) L δ` and `δ y = lambdaFn (1 / 2) L y` for `y ∈ (0, 1]`. -/
theorem exists_mbp_with_hasRemainderRepresentation_delta_eq :
    ∃ (P : ℝ → ℕ → Measure ℕ) (a : ℕ → ℝ) (L δ : ℝ → ℝ),
      IsMarkovBranchingSemigroup P a ∧ IsCriticalBranchingIntensity a ∧
      HasRemainderRepresentation a (1 / 2) L δ ∧
      (∀ y ∈ Ioc (0 : ℝ) 1, δ y = lambdaFn (1 / 2) L y) := by
  obtain ⟨P, hP⟩ := exists_isMarkovBranchingSemigroup_of_critical
    (by rw [deltaEqWitnessIntensity_zero]; norm_num) deltaEqWitnessIntensity_nonneg_of_ne_one
    (by rw [deltaEqWitnessIntensity_zero, deltaEqWitnessIntensity_one]; norm_num)
    summable_deltaEqWitnessIntensity tsum_deltaEqWitnessIntensity
    isCriticalBranchingIntensity_deltaEqWitnessIntensity
  exact ⟨P, deltaEqWitnessIntensity, deltaEqWitnessSV, deltaEqWitnessDelta, hP,
    isCriticalBranchingIntensity_deltaEqWitnessIntensity,
    hasRemainderRepresentation_deltaEqWitness, fun _ _ ↦ rfl⟩

end DeltaEqWitness

end Papers.arxiv_2108_12180
