module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
David Müller, Yurii Nesterov, and Vladimir Shikhman, "Dynamic pricing under nested logit demand",
arXiv:2101.04486 (arXiv:2101.04486v1), https://arxiv.org/abs/2101.04486.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Decision.DiscreteChoice.Surplus
public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2101_04486.SurplusAndSmoothness
public import TauCeti.Probability.Distributions.Gumbel.Moments
public import TauCeti.Probability.Distributions.Stable.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Probability.ProductMeasure
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral
import TauCeti.Probability.Distributions.Stable.Support

/-!
# Nested Logit Error Distribution, ARUM Surplus Law, and Nest Correlations

Formalization of the joint nested logit error distribution (Eq. (2.3)), its additive
random utility maximum (Eq. (2.1) / Eq. (2.4)),
the tie-free and Williams–Daly–Zachary choice-probability bridge (Eq. (2.2)), and
the correlation interpretation of the nest scale parameters $\mu_\ell \in (0, 1]$
(Proposition 2.1 and Appendix proof) in Müller–Nesterov–Shikhman (`arXiv:2101.04486v1`).

## Main declarations

* `Papers.«arxiv-2101.04486».NestedLogitModel.cdf`: joint cumulative distribution function
  $$F_\varepsilon(z) = \exp\left(-\sum_{\ell=1}^L \left(\sum_{i \in N_\ell}
  e^{-z^{(i)} / \mu_\ell}\right)^{\mu_\ell}\right)$$
  of the nested logit error vector on $\mathbb{R}^n$.
* `Papers.«arxiv-2101.04486».NestedLogitModel.errorMeasure`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.errorMeasure_Iic`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.eq_errorMeasure_of_forall_Iic`: canonical
  probability measure on `Fin n → ℝ` constructed via the Cardell positive-stable two-stage Gumbel
  decomposition, together with exact joint-CDF verification and uniqueness among all finite
  measures with joint CDF `M.cdf`.
* `Papers.«arxiv-2101.04486».HasNestedLogitLaw`: predicate asserting that a random error vector
  $\varepsilon : \Omega \to \mathrm{Fin}\ n \to \mathbb{R}$ on $(\Omega, P)$ is measurable and has
  joint cumulative distribution function `M.cdf` (`∀ z, P {ω | ∀ i, ε ω i ≤ z i} =
  ENNReal.ofReal (M.cdf z)`), equivalent on probability spaces to `HasLaw ε M.errorMeasure P`.
* `Papers.«arxiv-2101.04486».HasNestedLogitLaw.hasLaw_coord`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.hasLaw_max_add`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.integral_max_add`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.isTieFree`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.surplusFun_eq`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.surplusFun_sub_eulerMascheroni_eq`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.choiceProb_eq`: standard $\mathrm{Gumbel}(0, 1)$
  marginals, the additive random utility identity
  $\max_{1 \le i \le n} (v^{(i)} + \varepsilon^{(i)}) \sim \mathrm{Gumbel}(E(v), 1)$ (so
  $\mathbb{E}[\max_i (v^{(i)} + \varepsilon^{(i)})] = E(v) + \gamma$, matching $E(v)$ up to the
  location shift $-\gamma$ of zero-mean vs. zero-location Gumbel errors, and shifting
  $\varepsilon^{(i)}$ by $-\gamma$ recovers `M.surplus v` exactly via
  `HasNestedLogitLaw.surplusFun_sub_eulerMascheroni_eq`), tie-freeness
  (`ProbabilityTheory.IsTieFree`), and the Williams–Daly–Zachary choice-probability bridge
  `ProbabilityTheory.choiceProb (fun j ω ↦ ε ω j) P v i = M.choiceProb v i`.
* `Papers.«arxiv-2101.04486».HasNestedLogitLaw.covariance_same_nest`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.pearsonCorr_same_nest`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.covariance_diff_nest`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.pearsonCorr_diff_nest`: Proposition 2.1
  expressed via `ProbabilityTheory.pearsonCorr` and proved directly for any random vector `ε` with
  `HasNestedLogitLaw M ε P` (within-nest correlation $1 - \mu_\ell^2$ for $i \neq j$ in $N_\ell$,
  cross-nest correlation $0$ for $N_{\ell(i)} \neq N_{\ell(j)}$), plus the two-stage Appendix
  variance decomposition `variance_nestError_eq`.
* `Papers.«arxiv-2101.04486».nestParam_nonneg_corr_iff`: equivalence $0 \le 1 - \mu_\ell^2 \iff
  \mu_\ell \le 1$ for $\mu_\ell > 0$.
* `Papers.«arxiv-2101.04486».exists_canonicalTwoNest_error_witness`: concrete non-degenerate
  probability space realizing `HasNestedLogitLaw NestedLogitModel.canonicalTwoNest ε P`
  (3 alternatives, 2 nests with $\mu_0 = 1/2, \mu_1 = 1$), standard $\mathrm{Gumbel}(0, 1)$
  marginals, within-nest correlation $3/4$, and cross-nest correlation $0$.

## Source correspondence

From `main.tex` (`arXiv:2101.04486v1`), Section 2 and Appendix:

* Eq. (2.1), Eq. (2.2), Eq. (2.3), Eq. (2.4), and `main.tex` line 170 (tie-free property):
  `Papers.«arxiv-2101.04486».NestedLogitModel.cdf`,
  `Papers.«arxiv-2101.04486».NestedLogitModel.errorMeasure`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.hasLaw_max_add`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.integral_max_add`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.isTieFree`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.surplusFun_eq`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.surplusFun_sub_eulerMascheroni_eq`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.choiceProb_eq`.
* Proposition 2.1 (correlation formula and Appendix proof):
  `Papers.«arxiv-2101.04486».variance_nestError_eq`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.covariance_same_nest`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.pearsonCorr_same_nest`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.covariance_diff_nest`,
  `Papers.«arxiv-2101.04486».HasNestedLogitLaw.pearsonCorr_diff_nest`,
  `Papers.«arxiv-2101.04486».exists_canonicalTwoNest_error_witness`.
* Remark 2.2: `Papers.«arxiv-2101.04486».nestParam_nonneg_corr_iff`.

## Source notes

Eq. (2.3) (`main.tex` line 160) displays the joint cumulative distribution
function
$F_\varepsilon(z) = \exp(-\sum_\ell (\sum_{i \in N_\ell} e^{-z^{(i)}/\mu_\ell})^{\mu_\ell})$
while referring to it in prose as a "probability density function" (compare the generalized nested
logit remark on `main.tex` line 289, which includes the mixed partial derivative
$\partial^n / \partial z^{(1)} \cdots \partial z^{(n)}$ for the density). `NestedLogitModel.cdf`
and `HasNestedLogitLaw` formalize this expression as the joint cumulative distribution function.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2101_04486

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Nest correlation nonnegativity remark -/

section PearsonCorr

/-- For a positive nest parameter $\mu_\ell > 0$, nonnegative within-nest correlation
$1 - \mu_\ell^2 \ge 0$ is equivalent to $\mu_\ell \le 1$. -/
theorem nestParam_nonneg_corr_iff {μ : ℝ} (hμ : 0 < μ) :
    0 ≤ 1 - μ ^ 2 ↔ μ ≤ 1 := by
  constructor <;> intro h <;> nlinarith

end PearsonCorr

/-! ### Multivariate CDF extensionality and Cardell positive-stable nest error law -/

section CardellConstruction

/-- Two Borel measures on `Fin n → ℝ` (with the first finite) that agree on every lower orthant
`Set.Iic z` coincide. -/
private lemma ext_of_Iic_pi {n : ℕ} {μ ν : Measure (Fin n → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ z : Fin n → ℝ, μ (Iic z) = ν (Iic z)) : μ = ν := by
  let C : Fin n → Set (Set ℝ) := fun _ ↦ range (Iic : ℝ → Set ℝ)
  have hspan : ∀ i : Fin n, IsCountablySpanning (C i) := fun _ ↦
    ⟨fun k : ℕ ↦ Iic (k : ℝ), fun k ↦ mem_range_self _,
      eq_univ_of_forall fun x ↦ mem_iUnion.mpr ⟨⌈x⌉₊, mem_Iic.mpr (Nat.le_ceil x)⟩⟩
  have hgen : MeasurableSpace.generateFrom (pi univ '' pi univ C) =
      (inferInstance : MeasurableSpace (Fin n → ℝ)) :=
    generateFrom_eq_pi
      (fun _ ↦ (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)).symm) hspan
  have hpi : IsPiSystem (pi univ '' pi univ C) := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    rw [← pi_inter_distrib]
    refine ⟨fun i ↦ s₁ i ∩ s₂ i, fun i _ ↦ ?_, rfl⟩
    obtain ⟨a, ha⟩ := hs₁ i (mem_univ i)
    obtain ⟨b, hb⟩ := hs₂ i (mem_univ i)
    dsimp only [C]
    rw [← ha, ← hb]
    exact ⟨min a b, Iic_inter_Iic.symm⟩
  let T : ℕ → Set (Fin n → ℝ) := fun k ↦ Iic (fun _ : Fin n ↦ (k : ℝ))
  have hIic_eq (z : Fin n → ℝ) : Iic z = pi univ (fun i ↦ Iic (z i)) := by
    ext x; simp [Iic, Pi.le_def]
  refine Measure.ext_of_generateFrom_of_iUnion (pi univ '' pi univ C) T hgen.symm hpi ?_ ?_ ?_ ?_
  · exact eq_univ_of_forall fun x ↦ mem_iUnion.mpr
      ⟨Finset.univ.sup (fun i ↦ ⌈x i⌉₊), fun i ↦
        (Nat.le_ceil (x i)).trans (Nat.cast_le.mpr
          (Finset.le_sup (f := fun j : Fin n ↦ ⌈x j⌉₊) (Finset.mem_univ i)))⟩
  · intro k
    dsimp only [T]
    rw [hIic_eq]
    exact ⟨fun _ ↦ Iic (k : ℝ), fun _ _ ↦ mem_range_self _, rfl⟩
  · intro k
    exact measure_ne_top μ _
  · rintro _ ⟨s, hs, rfl⟩
    choose z hz using fun i ↦ hs i (mem_univ i)
    have hfun : s = fun i ↦ Iic (z i) := funext fun i ↦ (hz i).symm
    rw [hfun, ← hIic_eq]
    exact h z

private lemma memLp_of_hasLaw_gumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hX : HasLaw X (gumbelMeasure m s) P) : MemLp X 2 P := by
  have hmem : MemLp id 2 (gumbelMeasure m s) := memLp_id_gumbelMeasure m s 2
  rw [← hX.map_eq] at hmem
  exact (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mp hmem

private lemma variance_of_hasLaw_gumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s) (hX : HasLaw X (gumbelMeasure m s) P) :
    variance X P = π ^ 2 * s ^ 2 / 6 := by
  have hvar := variance_id_gumbelMeasure hs m
  rw [← hX.map_eq, variance_id_map hX.aemeasurable] at hvar
  exact hvar

/-- Positive $\mu$-stable subordinator measure on $(0, \infty)$ with Laplace transform
$\mathbb{E}[e^{-t S}] = e^{-t^\mu}$ ($t \ge 0$) for $0 < \mu < 1$, degenerating to
$\delta_1$ at $\mu = 1$. -/
def posStableMeasure (μ : ℝ) : Measure ℝ :=
  if h : 0 < μ ∧ μ < 1 then
    let c := Real.cos (π * μ / 2)
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩
    let s : ℝ≥0 := ⟨c ^ (1 / μ), Real.rpow_nonneg hc_pos.le _⟩
    stableMeasure μ 1 s ((s : ℝ) * Real.tan (π * μ / 2))
  else Measure.dirac 1

/-- Definitional unfolding of `posStableMeasure`. -/
theorem posStableMeasure_def (μ : ℝ) :
    posStableMeasure μ =
      if h : 0 < μ ∧ μ < 1 then
        let c := Real.cos (π * μ / 2)
        have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩
        let s : ℝ≥0 := ⟨c ^ (1 / μ), Real.rpow_nonneg hc_pos.le _⟩
        stableMeasure μ 1 s ((s : ℝ) * Real.tan (π * μ / 2))
      else Measure.dirac 1 := rfl

/-- `posStableMeasure μ` is a probability measure for every `μ : ℝ`. -/
instance isProbabilityMeasure_posStableMeasure (μ : ℝ) :
    IsProbabilityMeasure (posStableMeasure μ) := by
  dsimp [posStableMeasure]
  split_ifs with h
  · exact isProbabilityMeasure_stableMeasure ⟨h.1, by linarith [h.2]⟩ (by simp) _ _
  · infer_instance

private lemma ae_pos_posStableMeasure {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) :
    ∀ᵐ s ∂posStableMeasure μ, 0 < s := by
  by_cases hlt : μ < 1
  · have h : 0 < μ ∧ μ < 1 := ⟨h0, hlt⟩
    have hdef : posStableMeasure μ =
        let c := Real.cos (π * μ / 2)
        have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩
        let s : ℝ≥0 := ⟨c ^ (1 / μ), Real.rpow_nonneg hc_pos.le _⟩
        stableMeasure μ 1 s ((s : ℝ) * Real.tan (π * μ / 2)) := by
      simp [posStableMeasure, h]
    rw [hdef]
    set c := Real.cos (π * μ / 2)
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, h0], by nlinarith [pi_pos, hlt]⟩
    set s : ℝ≥0 := ⟨c ^ (1 / μ), Real.rpow_nonneg hc_pos.le _⟩
    have hs_pos : 0 < s := NNReal.coe_pos.mp (Real.rpow_pos_of_pos hc_pos _)
    set m : ℝ := (s : ℝ) * Real.tan (π * μ / 2)
    have hloc : stableS1Location μ 1 s m = 0 := by
      rw [stableS1Location_of_ne_one hlt.ne]; dsimp [m]; ring
    have hsupp : (stableMeasure μ 1 s m).support = Ici 0 := by
      rw [support_stableMeasure_one_of_lt_one ⟨h0, hlt⟩ hs_pos m, hloc]
    have hnull_neg : stableMeasure μ 1 s m (Iio 0) = 0 := by
      have hsub : Iio (0 : ℝ) ⊆ (stableMeasure μ 1 s m).supportᶜ := by
        rw [hsupp]; intro x hx; simp only [compl_Ici, mem_Iio] at hx ⊢; exact hx
      exact measure_mono_null hsub Measure.measure_compl_support
    have hnull_zero : stableMeasure μ 1 s m {0} = 0 := by
      rw [stableMeasure_eq_withDensity (α := μ) (β := 1) hs_pos m]
      exact withDensity_absolutelyContinuous volume _ (measure_singleton 0)
    have hcompl : (Ioi (0 : ℝ))ᶜ = Iio 0 ∪ {0} := by ext x; simp [le_iff_lt_or_eq]
    rw [ae_iff, show {a : ℝ | ¬ 0 < a} = (Ioi 0)ᶜ from rfl, hcompl]
    exact measure_union_null hnull_neg hnull_zero
  · have heq1 : μ = 1 := le_antisymm h1 (not_lt.mp hlt)
    subst heq1
    have hdir : posStableMeasure 1 = Measure.dirac 1 := by simp [posStableMeasure]
    rw [hdir, ae_dirac_iff]
    · exact zero_lt_one
    · exact measurableSet_Ioi

private lemma lintegral_exp_neg_mul_posStableMeasure {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ s, ENNReal.ofReal (Real.exp (-t * s)) ∂posStableMeasure μ =
      ENNReal.ofReal (Real.exp (-(t ^ μ))) := by
  have hint : Integrable (fun s ↦ Real.exp (-t * s)) (posStableMeasure μ) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) ?_
    filter_upwards [ae_pos_posStableMeasure h0 h1] with s hs
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    nlinarith
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
  congr 1
  by_cases hlt : μ < 1
  · have h : 0 < μ ∧ μ < 1 := ⟨h0, hlt⟩
    have hdef : posStableMeasure μ =
        let c := Real.cos (π * μ / 2)
        have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
          ⟨by nlinarith [pi_pos, h.1], by nlinarith [pi_pos, h.2]⟩
        let s : ℝ≥0 := ⟨c ^ (1 / μ), Real.rpow_nonneg hc_pos.le _⟩
        stableMeasure μ 1 s ((s : ℝ) * Real.tan (π * μ / 2)) := by
      simp [posStableMeasure, h]
    rw [hdef]
    set c := Real.cos (π * μ / 2) with hc_def
    have hc_pos : 0 < c := Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, h0], by nlinarith [pi_pos, hlt]⟩
    set s : ℝ≥0 := ⟨c ^ (1 / μ), Real.rpow_nonneg hc_pos.le _⟩
    set m : ℝ := (s : ℝ) * Real.tan (π * μ / 2)
    have hst : 1 * ((s : ℝ) * (-t)) ≤ 0 := by
      have hs0 : 0 ≤ (s : ℝ) := NNReal.coe_nonneg s
      nlinarith
    have hmgf := mgf_id_stableMeasure_eq_exp_integral (α := μ) (β := 1) (t := -t)
      ⟨h0, by linarith⟩ (by simp) s m (by linarith)
    have hint2 := integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one
      (α := μ) (β := 1) (t := (s : ℝ) * (-t))
      ⟨h0, by linarith⟩ hlt.ne (by simp) hst
    simp only [mgf, id_eq] at hmgf
    rw [hmgf, hint2, ← hc_def]
    congr 1
    have hs_pow : |(s : ℝ) * (-t)| ^ μ = c * t ^ μ := by
      rw [abs_mul, abs_neg, abs_of_nonneg (NNReal.coe_nonneg s), abs_of_nonneg ht,
        Real.mul_rpow (NNReal.coe_nonneg s) ht]
      have hsc : (s : ℝ) ^ μ = c := by
        change (c ^ (1 / μ)) ^ μ = c
        rw [← Real.rpow_mul hc_pos.le, one_div_mul_cancel h0.ne', Real.rpow_one]
      rw [hsc]
    rw [hs_pow]
    dsimp [m]; field_simp [hc_pos.ne']; ring
  · have heq1 : μ = 1 := le_antisymm h1 (not_lt.mp hlt)
    subst heq1
    have hdir : posStableMeasure 1 = Measure.dirac 1 := by simp [posStableMeasure]
    rw [hdir, integral_dirac, Real.rpow_one, mul_one]

/-- Cardell nest-error law `cardellNestMeasure μ` on `ℝ`, defined as the law of $\mu \ln S$ for
$S \sim \mathrm{posStableMeasure}(\mu)$, so that if $\varepsilon_{N_\ell}^{(i)} \sim
\mathrm{Gumbel}(0, \mu)$ is independent of $\varepsilon^{(N_\ell)} \sim
\mathrm{cardellNestMeasure}(\mu)$, then $\varepsilon_{N_\ell}^{(i)} + \varepsilon^{(N_\ell)} \sim
\mathrm{Gumbel}(0, 1)$. -/
def cardellNestMeasure (μ : ℝ) : Measure ℝ :=
  (posStableMeasure μ).map (fun s ↦ μ * Real.log s)

/-- Definitional unfolding of `cardellNestMeasure`. -/
theorem cardellNestMeasure_def (μ : ℝ) :
    cardellNestMeasure μ = (posStableMeasure μ).map (fun s ↦ μ * Real.log s) := rfl

/-- `cardellNestMeasure μ` is a probability measure for every `μ : ℝ`. -/
instance isProbabilityMeasure_cardellNestMeasure (μ : ℝ) :
    IsProbabilityMeasure (cardellNestMeasure μ) := by
  have hm : Measurable (fun s : ℝ ↦ μ * Real.log s) :=
    measurable_const.mul Real.measurable_log
  exact ⟨by rw [cardellNestMeasure, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- **Cardell's additive Gumbel convolution identity**: for $0 < \mu \le 1$, the sum of an
independent $\mathrm{Gumbel}(0, \mu)$ variable and a `cardellNestMeasure μ` variable has the
standard $\mathrm{Gumbel}(0, 1)$ distribution. -/
theorem map_add_cardellNestMeasure {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) :
    ((gumbelMeasure 0 μ).prod (cardellNestMeasure μ)).map (fun p : ℝ × ℝ ↦ p.1 + p.2) =
      gumbelMeasure 0 1 := by
  let _ := isProbabilityMeasure_gumbelMeasure h0 0
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  have hlog_meas : Measurable (fun s : ℝ ↦ μ * Real.log s) :=
    measurable_const.mul Real.measurable_log
  have hprod_eq : (gumbelMeasure 0 μ).prod (cardellNestMeasure μ) =
      ((gumbelMeasure 0 μ).prod (posStableMeasure μ)).map
        (Prod.map id (fun s ↦ μ * Real.log s)) := by
    have h := Measure.map_prod_map (gumbelMeasure 0 μ) (posStableMeasure μ)
      measurable_id hlog_meas
    rw [Measure.map_id] at h
    exact h
  have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hcomp_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + μ * Real.log p.2) :=
    measurable_fst.add (hlog_meas.comp measurable_snd)
  rw [hprod_eq, Measure.map_map hadd_meas (measurable_id.prodMap hlog_meas)]
  have hfn : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ Prod.map id (fun s ↦ μ * Real.log s)) =
      fun p : ℝ × ℝ ↦ p.1 + μ * Real.log p.2 := rfl
  rw [hfn]
  have _ : IsProbabilityMeasure
      (((gumbelMeasure 0 μ).prod (posStableMeasure μ)).map
        (fun p : ℝ × ℝ ↦ p.1 + μ * Real.log p.2)) :=
    ⟨by rw [Measure.map_apply hcomp_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_Iic
  intro z
  rw [Measure.map_apply hcomp_meas measurableSet_Iic,
    Measure.prod_apply_symm (hcomp_meas measurableSet_Iic), gumbelMeasure_Iic one_pos]
  have hslice : ∀ᵐ s ∂posStableMeasure μ,
      (gumbelMeasure 0 μ)
          ((fun x : ℝ ↦ (x, s)) ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + μ * Real.log p.2) ⁻¹' Iic z)) =
        ENNReal.ofReal (Real.exp (-Real.exp (-z / μ) * s)) := by
    filter_upwards [ae_pos_posStableMeasure h0 h1] with s hs
    have hpre : (fun x : ℝ ↦ (x, s)) ⁻¹'
          ((fun p : ℝ × ℝ ↦ p.1 + μ * Real.log p.2) ⁻¹' Iic z) =
        Iic (z - μ * Real.log s) := by
      ext x; simp only [mem_preimage, mem_Iic]; constructor <;> intro h <;> linarith
    rw [hpre, gumbelMeasure_Iic h0 0 (z - μ * Real.log s)]
    congr 1; congr 1
    have halg : -((z - μ * Real.log s - 0) / μ) = -z / μ + Real.log s := by
      field_simp [h0.ne']; ring
    rw [halg, Real.exp_add, Real.exp_log hs, neg_mul]
  rw [lintegral_congr_ae hslice,
    lintegral_exp_neg_mul_posStableMeasure h0 h1 (Real.exp_nonneg _)]
  congr 1; congr 1
  rw [← Real.exp_mul]
  congr 2
  field_simp [h0.ne']; ring

/-- Square-integrability of `cardellNestMeasure μ` for $0 < \mu \le 1$. -/
theorem memLp_id_cardellNestMeasure {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) :
    MemLp id 2 (cardellNestMeasure μ) := by
  let _ := isProbabilityMeasure_gumbelMeasure h0 0
  let _ := isProbabilityMeasure_gumbelMeasure one_pos 0
  let R := (gumbelMeasure 0 μ).prod (cardellNestMeasure μ)
  have hadd_meas : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hsum_Lp : MemLp (fun p : ℝ × ℝ ↦ p.1 + p.2) 2 R := by
    have hg : MemLp id 2 (gumbelMeasure 0 1) := memLp_id_gumbelMeasure 0 1 2
    rw [← map_add_cardellNestMeasure h0 h1] at hg
    exact (memLp_map_measure_iff aestronglyMeasurable_id hadd_meas.aemeasurable).mp hg
  have hfst_Lp : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 R :=
    (memLp_id_gumbelMeasure 0 μ 2).comp_fst (cardellNestMeasure μ)
  have hsnd_prod : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 R := by
    have hsub := hsum_Lp.sub hfst_Lp
    exact hsub.congr_norm measurable_snd.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by simp)
  have hmp := measurePreserving_snd (μ := gumbelMeasure 0 μ) (ν := cardellNestMeasure μ)
  rw [← hmp.map_eq]
  exact (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd_prod

private lemma iIndepFun_prod_pi {n L : ℕ} (P : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (P i)] (Q : Fin L → Measure ℝ) [∀ ℓ, IsProbabilityMeasure (Q ℓ)] :
    iIndepFun (Sum.elim (fun i (pq : (Fin n → ℝ) × (Fin L → ℝ)) ↦ pq.1 i)
                        (fun ℓ (pq : (Fin n → ℝ) × (Fin L → ℝ)) ↦ pq.2 ℓ))
      ((Measure.pi P).prod (Measure.pi Q)) := by
  let ν : Fin n ⊕ Fin L → Measure ℝ := Sum.elim P Q
  have _ : ∀ s, IsProbabilityMeasure (ν s) := by rintro (i | ℓ) <;> dsimp [ν] <;> infer_instance
  let f : Fin n ⊕ Fin L → (Fin n → ℝ) × (Fin L → ℝ) → ℝ :=
    Sum.elim (fun i pq ↦ pq.1 i) (fun ℓ pq ↦ pq.2 ℓ)
  have hf_meas : ∀ s, AEMeasurable (f s) ((Measure.pi P).prod (Measure.pi Q)) := by
    rintro (i | ℓ)
    · exact ((measurable_pi_apply i).comp measurable_fst).aemeasurable
    · exact ((measurable_pi_apply ℓ).comp measurable_snd).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hf_meas]
  have hmp := measurePreserving_sumPiEquivProdPi_symm (X := fun _ : Fin n ⊕ Fin L ↦ ℝ) ν
  have hmap_lhs : (fun pq s ↦ f s pq) =
      ⇑(MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin L ↦ ℝ)).symm := by
    funext pq s; cases s <;> rfl
  have hmap_rhs : (fun s ↦ Measure.map (f s) ((Measure.pi P).prod (Measure.pi Q))) = ν := by
    funext s
    cases s with
    | inl i =>
      change Measure.map ((fun x : Fin n → ℝ ↦ x i) ∘ Prod.fst) _ = P i
      rw [← Measure.map_map (measurable_pi_apply i) measurable_fst,
        (measurePreserving_fst (μ := Measure.pi P) (ν := Measure.pi Q)).map_eq,
        (measurePreserving_eval P i).map_eq]
    | inr ℓ =>
      change Measure.map ((fun y : Fin L → ℝ ↦ y ℓ) ∘ Prod.snd) _ = Q ℓ
      rw [← Measure.map_map (measurable_pi_apply ℓ) measurable_snd,
        (measurePreserving_snd (μ := Measure.pi P) (ν := Measure.pi Q)).map_eq,
        (measurePreserving_eval Q ℓ).map_eq]
  rw [hmap_lhs, hmap_rhs]
  exact hmp.map_eq

private lemma nestedLogit_Iic_abstract {n L : ℕ} (M : NestedLogitModel n L)
    (Q : Fin L → Measure ℝ) [∀ ℓ, IsProbabilityMeasure (Q ℓ)]
    (hQ_pos : ∀ ℓ, ∀ᵐ s ∂Q ℓ, 0 < s)
    (hQ_lap : ∀ (ℓ : Fin L) {t : ℝ}, 0 ≤ t →
      ∫⁻ s, ENNReal.ofReal (Real.exp (-t * s)) ∂Q ℓ = ENNReal.ofReal (Real.exp (-(t ^ M.mu ℓ))))
    (z : Fin n → ℝ) :
    (((Measure.pi fun i : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest i))).prod (Measure.pi Q)).map
      (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦
        fun i : Fin n ↦ pq.1 i + M.mu (M.nest i) * Real.log (pq.2 (M.nest i)))) (Iic z) =
      ENNReal.ofReal
        (Real.exp (-∑ ℓ : Fin L,
          (∑ i ∈ M.nestSet ℓ, Real.exp (-z i / M.mu ℓ)) ^ M.mu ℓ)) := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (gumbelMeasure 0 (M.mu (M.nest i))) :=
    fun i ↦ isProbabilityMeasure_gumbelMeasure (M.mu_pos (M.nest i)) 0
  let φ : (Fin n → ℝ) × (Fin L → ℝ) → (Fin n → ℝ) :=
    fun pq i ↦ pq.1 i + M.mu (M.nest i) * Real.log (pq.2 (M.nest i))
  have hφ_meas : Measurable φ := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    exact ((measurable_pi_apply i).comp measurable_fst).add
      (measurable_const.mul (Real.measurable_log.comp
        ((measurable_pi_apply (M.nest i)).comp measurable_snd)))
  rw [Measure.map_apply hφ_meas measurableSet_Iic,
    Measure.prod_apply_symm (hφ_meas measurableSet_Iic)]
  have hae_s : ∀ᵐ s : Fin L → ℝ ∂Measure.pi Q, ∀ ℓ : Fin L, 0 < s ℓ :=
    eventually_all.mpr fun ℓ ↦ (measurePreserving_eval Q ℓ).quasiMeasurePreserving.ae (hQ_pos ℓ)
  let f : Fin L → ℝ → ℝ≥0∞ := fun ℓ y ↦
    ENNReal.ofReal (Real.exp (-(∑ i ∈ M.nestSet ℓ, Real.exp (-z i / M.mu ℓ)) * y))
  have hslice : ∀ᵐ s : Fin L → ℝ ∂Measure.pi Q,
      (Measure.pi fun i : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest i)))
          ((fun x : Fin n → ℝ ↦ (x, s)) ⁻¹' (φ ⁻¹' Iic z)) =
        ∏ ℓ : Fin L, f ℓ (s ℓ) := by
    filter_upwards [hae_s] with s hs
    have hbox : (fun x : Fin n → ℝ ↦ (x, s)) ⁻¹' (φ ⁻¹' Iic z) =
        univ.pi fun i : Fin n ↦ Iic (z i - M.mu (M.nest i) * Real.log (s (M.nest i))) := by
      ext x
      simp only [mem_preimage, mem_Iic, Pi.le_def, mem_univ_pi, φ]
      exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hbox, Measure.pi_pi]
    have hterm (i : Fin n) :
        gumbelMeasure 0 (M.mu (M.nest i))
            (Iic (z i - M.mu (M.nest i) * Real.log (s (M.nest i)))) =
          ENNReal.ofReal (Real.exp (-Real.exp (-z i / M.mu (M.nest i)) * s (M.nest i))) := by
      rw [gumbelMeasure_Iic (M.mu_pos (M.nest i))]
      congr 1; congr 1
      have hmu_ne : M.mu (M.nest i) ≠ 0 := (M.mu_pos (M.nest i)).ne'
      have halg : -((z i - M.mu (M.nest i) * Real.log (s (M.nest i)) - 0) / M.mu (M.nest i)) =
          -z i / M.mu (M.nest i) + Real.log (s (M.nest i)) := by
        field_simp [hmu_ne]; ring
      rw [halg, Real.exp_add, Real.exp_log (hs (M.nest i)), neg_mul]
    simp_rw [hterm]
    rw [← Finset.prod_fiberwise Finset.univ M.nest]
    refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
    rw [← M.nestSet_def ℓ]
    have hcong : ∏ i ∈ M.nestSet ℓ,
          ENNReal.ofReal (Real.exp (-Real.exp (-z i / M.mu (M.nest i)) * s (M.nest i))) =
        ∏ i ∈ M.nestSet ℓ,
          ENNReal.ofReal (Real.exp (-Real.exp (-z i / M.mu ℓ) * s ℓ)) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [M.mem_nestSet_iff.mp hi]
    rw [hcong, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
    dsimp [f]
    congr 2
    simp_rw [neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [lintegral_congr_ae hslice,
    TauCeti.lintegral_fintype_prod_eq_prod Q (f := f) (fun ℓ ↦ by dsimp [f]; fun_prop)]
  have hlap (ℓ : Fin L) :
      (∫⁻ y, f ℓ y ∂Q ℓ) =
        ENNReal.ofReal
          (Real.exp (-((∑ i ∈ M.nestSet ℓ, Real.exp (-z i / M.mu ℓ)) ^ M.mu ℓ))) :=
    hQ_lap ℓ (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _)
  simp_rw [hlap]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_sum,
    Finset.sum_neg_distrib]

end CardellConstruction

/-! ### Nested logit joint CDF, canonical error measure, and ARUM surplus law -/

namespace NestedLogitModel

variable {n L : ℕ} (M : NestedLogitModel n L)

/-- Joint cumulative distribution function (Eq. (2.3)) of the nested logit random
utility error vector $\varepsilon = (\varepsilon^{(1)}, \ldots, \varepsilon^{(n)})$:
$$F_\varepsilon(z) = \exp\left(-\sum_{\ell=1}^L \left(\sum_{i \in N_\ell}
e^{-z^{(i)} / \mu_\ell}\right)^{\mu_\ell}\right).$$ -/
def cdf (z : Fin n → ℝ) : ℝ :=
  Real.exp (-∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (-z i / M.mu ℓ)) ^ M.mu ℓ)

/-- Definitional unfolding of `NestedLogitModel.cdf`. -/
theorem cdf_def (z : Fin n → ℝ) :
    M.cdf z =
      Real.exp (-∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (-z i / M.mu ℓ)) ^ M.mu ℓ) := rfl

/-- Strict positivity of `M.cdf z`. -/
theorem cdf_pos (z : Fin n → ℝ) : 0 < M.cdf z := Real.exp_pos _

/-- Upper bound `M.cdf z ≤ 1`. -/
theorem cdf_le_one (z : Fin n → ℝ) : M.cdf z ≤ 1 := by
  rw [cdf_def, Real.exp_le_one_iff]
  have hnn : 0 ≤ ∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (-z i / M.mu ℓ)) ^ M.mu ℓ :=
    Finset.sum_nonneg fun ℓ _ ↦
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _) _
  linarith

/-- Two-stage product probability space measure underlying `M.errorMeasure`, pairing independent
within-nest $\mathrm{Gumbel}(0, \mu_{\ell(i)})$ variables with independent
`cardellNestMeasure (M.mu ℓ)` nest variables. -/
def twoStageMeasure : Measure ((Fin n → ℝ) × (Fin L → ℝ)) :=
  (Measure.pi fun i : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest i))).prod
    (Measure.pi fun ℓ : Fin L ↦ cardellNestMeasure (M.mu ℓ))

/-- `M.twoStageMeasure` is a probability measure. -/
instance isProbabilityMeasure_twoStageMeasure :
    IsProbabilityMeasure M.twoStageMeasure := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (gumbelMeasure 0 (M.mu (M.nest i))) :=
    fun i ↦ isProbabilityMeasure_gumbelMeasure (M.mu_pos (M.nest i)) 0
  dsimp [twoStageMeasure]
  infer_instance

/-- Canonical probability measure on `Fin n → ℝ` with joint cumulative distribution function
`M.cdf`, realized as the law of $\varepsilon^{(i)} = \varepsilon_{N_\ell}^{(i)} +
\varepsilon^{(N_\ell)}$ under `M.twoStageMeasure`. -/
def errorMeasure : Measure (Fin n → ℝ) :=
  M.twoStageMeasure.map (fun pq i ↦ pq.1 i + pq.2 (M.nest i))

/-- Definitional unfolding of `NestedLogitModel.errorMeasure`. -/
theorem errorMeasure_def :
    M.errorMeasure = M.twoStageMeasure.map (fun pq i ↦ pq.1 i + pq.2 (M.nest i)) := rfl

/-- `M.errorMeasure` is a probability measure on `Fin n → ℝ`. -/
instance isProbabilityMeasure_errorMeasure :
    IsProbabilityMeasure M.errorMeasure := by
  have hm : Measurable (fun (pq : (Fin n → ℝ) × (Fin L → ℝ)) (i : Fin n) ↦
      pq.1 i + pq.2 (M.nest i)) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply (M.nest i)).comp measurable_snd)
  exact ⟨by rw [errorMeasure_def, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- **Exact joint CDF of `M.errorMeasure`**: for every threshold vector $z \in \mathbb{R}^n$,
`M.errorMeasure (Set.Iic z) = ENNReal.ofReal (M.cdf z)`. -/
@[simp, grind =]
theorem errorMeasure_Iic (z : Fin n → ℝ) :
    M.errorMeasure (Iic z) = ENNReal.ofReal (M.cdf z) := by
  let _ : ∀ i : Fin n, IsProbabilityMeasure (gumbelMeasure 0 (M.mu (M.nest i))) :=
    fun i ↦ isProbabilityMeasure_gumbelMeasure (M.mu_pos (M.nest i)) 0
  let logVec : (Fin L → ℝ) → (Fin L → ℝ) := fun s ℓ ↦ M.mu ℓ * Real.log (s ℓ)
  have hlogVec_meas : Measurable logVec :=
    measurable_pi_iff.mpr fun ℓ ↦
      measurable_const.mul (Real.measurable_log.comp (measurable_pi_apply ℓ))
  have hpi_eq : (Measure.pi fun ℓ : Fin L ↦ cardellNestMeasure (M.mu ℓ)) =
      (Measure.pi fun ℓ : Fin L ↦ posStableMeasure (M.mu ℓ)).map logVec := by
    symm
    have hindep : iIndepFun (fun ℓ (s : Fin L → ℝ) ↦ M.mu ℓ * Real.log (s ℓ))
        (Measure.pi fun ℓ : Fin L ↦ posStableMeasure (M.mu ℓ)) :=
      (iIndepFun_pi (μ := fun ℓ : Fin L ↦ posStableMeasure (M.mu ℓ))
        fun _ ↦ aemeasurable_id).comp
        (fun ℓ s ↦ M.mu ℓ * Real.log s) (fun ℓ ↦ measurable_const.mul Real.measurable_log)
    have hmeas : ∀ ℓ : Fin L, AEMeasurable (fun s : Fin L → ℝ ↦ M.mu ℓ * Real.log (s ℓ))
        (Measure.pi fun k : Fin L ↦ posStableMeasure (M.mu k)) :=
      fun ℓ ↦ (measurable_const.mul (Real.measurable_log.comp (measurable_pi_apply ℓ))).aemeasurable
    rw [(iIndepFun_iff_map_fun_eq_pi_map hmeas).mp hindep]
    congr 1; funext ℓ
    change Measure.map ((fun y : ℝ ↦ M.mu ℓ * Real.log y) ∘ fun s : Fin L → ℝ ↦ s ℓ) _ = _
    rw [← Measure.map_map (g := fun y : ℝ ↦ M.mu ℓ * Real.log y)
        (measurable_const.mul Real.measurable_log) (measurable_pi_apply ℓ),
      (measurePreserving_eval (fun k : Fin L ↦ posStableMeasure (M.mu k)) ℓ).map_eq]
    rfl
  have htwoStage_eq : M.twoStageMeasure =
      ((Measure.pi fun i : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest i))).prod
        (Measure.pi fun ℓ : Fin L ↦ posStableMeasure (M.mu ℓ))).map
        (Prod.map id logVec) := by
    dsimp [twoStageMeasure]
    rw [hpi_eq]
    have h := Measure.map_prod_map
      (Measure.pi fun i : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest i)))
      (Measure.pi fun ℓ : Fin L ↦ posStableMeasure (M.mu ℓ)) measurable_id hlogVec_meas
    rw [Measure.map_id] at h
    exact h
  have hadd_meas : Measurable (fun (pq : (Fin n → ℝ) × (Fin L → ℝ)) (i : Fin n) ↦
      pq.1 i + pq.2 (M.nest i)) :=
    measurable_pi_iff.mpr fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).add
        ((measurable_pi_apply (M.nest i)).comp measurable_snd)
  rw [errorMeasure_def, htwoStage_eq,
    Measure.map_map hadd_meas (measurable_id.prodMap hlogVec_meas)]
  exact nestedLogit_Iic_abstract M (fun ℓ ↦ posStableMeasure (M.mu ℓ))
    (fun ℓ ↦ ae_pos_posStableMeasure (M.mu_pos ℓ) (M.mu_le_one ℓ))
    (fun ℓ _ ht ↦ lintegral_exp_neg_mul_posStableMeasure (M.mu_pos ℓ) (M.mu_le_one ℓ) ht) z

/-- **Uniqueness of the nested logit law**: any Borel measure on `Fin n → ℝ` whose lower orthant
probabilities match `M.cdf` equals `M.errorMeasure`. -/
theorem eq_errorMeasure_of_forall_Iic {ν : Measure (Fin n → ℝ)}
    (h : ∀ z : Fin n → ℝ, ν (Iic z) = ENNReal.ofReal (M.cdf z)) :
    ν = M.errorMeasure :=
  (ext_of_Iic_pi (μ := M.errorMeasure) (ν := ν)
    fun z ↦ (M.errorMeasure_Iic z).trans (h z).symm).symm

end NestedLogitModel

/-! ### `HasNestedLogitLaw`, ARUM utility maximization, and nest correlations -/

section NestedLogitLawAndCorrelations

/-- Appendix variance lemma for any two-stage decomposition
$\varepsilon^{(i)} = \varepsilon_{N_\ell}^{(i)} + \varepsilon^{(N_\ell)}$ with independent
$\varepsilon_{N_\ell}^{(i)} \sim \mathrm{Gumbel}(0, \mu_{\ell(i)})$ and total variance
$\pi^2 / 6$: the nest-specific error $\varepsilon^{(N_\ell)}$ has variance
$\frac{\pi^2}{6}(1 - \mu_\ell^2)$. -/
theorem variance_nestError_eq {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nest : ι → κ} {μ : κ → ℝ} {εAlt : ι → Ω → ℝ} {εNest : κ → Ω → ℝ}
    (hμ_pos : ∀ ℓ, 0 < μ ℓ)
    (hindep : iIndepFun (Sum.elim εAlt εNest) P)
    (hAlt : ∀ i, HasLaw (εAlt i) (gumbelMeasure 0 (μ (nest i))) P)
    (hNest : ∀ ℓ, MemLp (εNest ℓ) 2 P)
    (hTotVar : ∀ i, variance (fun ω ↦ εAlt i ω + εNest (nest i) ω) P = π ^ 2 / 6)
    (i : ι) :
    variance (εNest (nest i)) P = π ^ 2 / 6 * (1 - μ (nest i) ^ 2) := by
  have hAltLp : MemLp (εAlt i) 2 P := memLp_of_hasLaw_gumbel (hAlt i)
  have hInd : IndepFun (εAlt i) (εNest (nest i)) P :=
    hindep.indepFun (show (Sum.inl i : ι ⊕ κ) ≠ Sum.inr (nest i) by simp)
  have hsum := hInd.variance_fun_add hAltLp (hNest (nest i))
  rw [hTotVar i, variance_of_hasLaw_gumbel (hμ_pos (nest i)) (hAlt i)] at hsum
  linarith

/-- A random utility error vector $\varepsilon : \Omega \to \mathrm{Fin}\ n \to \mathbb{R}$ on
$(\Omega, P)$ follows the *nested logit distribution* (Eq. (2.3)) for
`M : NestedLogitModel n L` if it is a.e.-measurable and has joint cumulative distribution function
`M.cdf`:
$$\mathbb{P}(\forall i,\ \varepsilon^{(i)} \le z^{(i)}) =
\exp\left(-\sum_{\ell=1}^L \left(\sum_{i \in N_\ell} e^{-z^{(i)} / \mu_\ell}\right)^{\mu_\ell}
\right).$$ -/
def HasNestedLogitLaw {n L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : NestedLogitModel n L) (ε : Ω → Fin n → ℝ) (P : Measure Ω) : Prop :=
  AEMeasurable ε P ∧ ∀ z : Fin n → ℝ, P (ε ⁻¹' Iic z) = ENNReal.ofReal (M.cdf z)

/-- Definitional unfolding of `HasNestedLogitLaw`. -/
theorem hasNestedLogitLaw_def {n L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (M : NestedLogitModel n L) (ε : Ω → Fin n → ℝ) (P : Measure Ω) :
    HasNestedLogitLaw M ε P =
      (AEMeasurable ε P ∧ ∀ z : Fin n → ℝ, P (ε ⁻¹' Iic z) = ENNReal.ofReal (M.cdf z)) := rfl

/-- Equivalence between `HasNestedLogitLaw M ε P` and `HasLaw ε M.errorMeasure P` (requiring no
finiteness assumption on `P`, since `M.errorMeasure` is already a probability measure). -/
@[simp, grind =]
theorem hasNestedLogitLaw_iff_hasLaw {n L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : NestedLogitModel n L} {ε : Ω → Fin n → ℝ} :
    HasNestedLogitLaw M ε P ↔ HasLaw ε M.errorMeasure P := by
  constructor
  · rintro ⟨hmeas, hcdf⟩
    refine ⟨hmeas, M.eq_errorMeasure_of_forall_Iic fun z ↦ ?_⟩
    rw [Measure.map_apply_of_aemeasurable hmeas measurableSet_Iic]
    exact hcdf z
  · intro hLaw
    refine ⟨hLaw.aemeasurable, fun z ↦ ?_⟩
    rw [← Measure.map_apply_of_aemeasurable hLaw.aemeasurable measurableSet_Iic,
      hLaw.map_eq, M.errorMeasure_Iic]

/-- The identity map on `(Fin n → ℝ, M.errorMeasure)` satisfies `HasNestedLogitLaw`. -/
theorem NestedLogitModel.hasNestedLogitLaw_id {n L : ℕ} (M : NestedLogitModel n L) :
    HasNestedLogitLaw M id M.errorMeasure :=
  hasNestedLogitLaw_iff_hasLaw.mpr ⟨aemeasurable_id, Measure.map_id⟩

private lemma isProbabilityMeasure_of_hasNestedLogitLaw {n L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : NestedLogitModel n L} {ε : Ω → Fin n → ℝ}
    (hε : HasNestedLogitLaw M ε P) :
    IsProbabilityMeasure P := by
  have hLaw : HasLaw ε M.errorMeasure P := hasNestedLogitLaw_iff_hasLaw.mp hε
  refine ⟨?_⟩
  rw [← preimage_univ (f := ε),
    ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable MeasurableSet.univ,
    hLaw.map_eq, measure_univ]

private lemma gumbelMeasure_singleton {m s : ℝ} (hs : 0 < s) (a : ℝ) :
    gumbelMeasure m s {a} = 0 := by
  have hmeas : Measurable (fun e : ℝ ↦ m - s * Real.log e) :=
    measurable_const.sub (measurable_const.mul Real.measurable_log)
  have hpre : (fun e : ℝ ↦ m - s * Real.log e) ⁻¹' {a} =ᵐ[expMeasure 1]
      ({Real.exp ((m - a) / s)} : Set ℝ) := by
    filter_upwards [ae_pos_expMeasure 1] with e he
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hlog : Real.log e = (m - a) / s := by
        field_simp [hs.ne']
        linarith
      rw [← hlog, Real.exp_log he]
    · rw [h, Real.log_exp]
      field_simp [hs.ne']
      ring
  have hsing : expMeasure 1 {Real.exp ((m - a) / s)} = 0 := by
    rw [expMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton _)
  rw [gumbelMeasure_of_pos hs, Measure.map_apply hmeas (measurableSet_singleton a),
    measure_congr hpre, hsing]

private lemma errorMeasure_sub_singleton {m L : ℕ} (M : NestedLogitModel (m + 1) L)
    {i j : Fin (m + 1)} (hij : i ≠ j) (c : ℝ) :
    M.errorMeasure {x : Fin (m + 1) → ℝ | x i - x j = c} = 0 := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let S : Set (Fin (m + 1) → ℝ) := {x | x i - x (i.succAbove k) = c}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton c).preimage
      ((measurable_pi_apply i).sub (measurable_pi_apply (i.succAbove k)))
  let φ : (Fin (m + 1) → ℝ) × (Fin L → ℝ) → (Fin (m + 1) → ℝ) :=
    fun pq r ↦ pq.1 r + pq.2 (M.nest r)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun r ↦
      ((measurable_pi_apply r).comp measurable_fst).add
        ((measurable_pi_apply (M.nest r)).comp measurable_snd)
  let μ_alt : Fin (m + 1) → Measure ℝ := fun r ↦ gumbelMeasure 0 (M.mu (M.nest r))
  let _ : ∀ r, IsProbabilityMeasure (μ_alt r) :=
    fun r ↦ isProbabilityMeasure_gumbelMeasure (M.mu_pos (M.nest r)) 0
  let P_alt : Measure (Fin (m + 1) → ℝ) := Measure.pi μ_alt
  let Q_nest : Measure (Fin L → ℝ) := Measure.pi fun ℓ : Fin L ↦ cardellNestMeasure (M.mu ℓ)
  have htwo : M.twoStageMeasure = P_alt.prod Q_nest := rfl
  rw [NestedLogitModel.errorMeasure_def, Measure.map_apply hφ_meas hS_meas, htwo,
    Measure.prod_apply_symm (hφ_meas hS_meas)]
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) i).symm
  have hmp : MeasurePreserving e
      ((μ_alt i).prod (Measure.pi fun r : Fin m ↦ μ_alt (i.succAbove r))) P_alt :=
    (measurePreserving_piFinSuccAbove μ_alt i).symm
  have hslice_y : ∀ y : Fin L → ℝ,
      P_alt ((fun x : Fin (m + 1) → ℝ ↦ (x, y)) ⁻¹' (φ ⁻¹' S)) = 0 := fun y ↦ by
    let A : Set (Fin (m + 1) → ℝ) := (fun x ↦ (x, y)) ⁻¹' (φ ⁻¹' S)
    have hA_meas : MeasurableSet A :=
      (hφ_meas hS_meas).preimage (measurable_id.prodMk measurable_const)
    rw [← hmp.measure_preimage hA_meas.nullMeasurableSet,
      Measure.prod_apply_symm (hA_meas.preimage e.measurable)]
    have hslice_x' : ∀ x' : Fin m → ℝ,
        μ_alt i ((fun r : ℝ ↦ (r, x')) ⁻¹' (e ⁻¹' A)) = 0 := fun x' ↦ by
      let target : ℝ := c + x' k + y (M.nest (i.succAbove k)) - y (M.nest i)
      have hset_eq : (fun r : ℝ ↦ (r, x')) ⁻¹' (e ⁻¹' A) = {target} := by
        ext r
        simp only [A, S, φ, e, mem_preimage, mem_ofPred_eq, mem_singleton_iff,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, target]
        constructor <;> intro h <;> linarith
      rw [hset_eq]
      exact gumbelMeasure_singleton (M.mu_pos (M.nest i)) target
    simp only [hslice_x', lintegral_zero]
  simp only [hslice_y, lintegral_zero]

private lemma isTieFree_succ {m L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : NestedLogitModel (m + 1) L} {ε : Ω → Fin (m + 1) → ℝ}
    (hε : HasNestedLogitLaw M ε P) :
    ProbabilityTheory.IsTieFree (fun i ω ↦ ε ω i) P := by
  intro i j hij c
  have hLaw : HasLaw ε M.errorMeasure P := hasNestedLogitLaw_iff_hasLaw.mp hε
  let S : Set (Fin (m + 1) → ℝ) := {x | x i - x j = c}
  have hS_meas : MeasurableSet S :=
    (measurableSet_singleton c).preimage ((measurable_pi_apply i).sub (measurable_pi_apply j))
  have hpre : {ω | ε ω i - ε ω j = c} = ε ⁻¹' S := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hLaw.aemeasurable hS_meas, hLaw.map_eq]
  exact errorMeasure_sub_singleton M hij c

namespace HasNestedLogitLaw

variable {n L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {M : NestedLogitModel n L} {ε : Ω → Fin n → ℝ}

/-- Every coordinate $\varepsilon^{(i)}$ of a nested logit error vector follows the standard
$\mathrm{Gumbel}(0, 1)$ distribution (`gumbelMeasure 0 1`). -/
theorem hasLaw_coord (hε : HasNestedLogitLaw M ε P) (i : Fin n) :
    HasLaw (fun ω ↦ ε ω i) (gumbelMeasure 0 1) P := by
  have hLaw : HasLaw ε M.errorMeasure P := hasNestedLogitLaw_iff_hasLaw.mp hε
  suffices hmarg : M.errorMeasure.map (fun x : Fin n → ℝ ↦ x i) = gumbelMeasure 0 1 by
    rw [← hmarg]
    exact (hasLaw_map (measurable_pi_apply i).aemeasurable).comp hLaw
  let _ : ∀ j : Fin n, IsProbabilityMeasure (gumbelMeasure 0 (M.mu (M.nest j))) :=
    fun j ↦ isProbabilityMeasure_gumbelMeasure (M.mu_pos (M.nest j)) 0
  let φ : (Fin n → ℝ) × (Fin L → ℝ) → (Fin n → ℝ) := fun pq j ↦ pq.1 j + pq.2 (M.nest j)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).add
        ((measurable_pi_apply (M.nest j)).comp measurable_snd)
  rw [NestedLogitModel.errorMeasure_def, Measure.map_map (measurable_pi_apply i) hφ_meas]
  let P_alt := Measure.pi fun j : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest j))
  let Q_nest := Measure.pi fun ℓ : Fin L ↦ cardellNestMeasure (M.mu ℓ)
  have hpair_mp : MeasurePreserving
      (Prod.map (fun x : Fin n → ℝ ↦ x i) (fun y : Fin L → ℝ ↦ y (M.nest i)))
      M.twoStageMeasure
      ((gumbelMeasure 0 (M.mu (M.nest i))).prod (cardellNestMeasure (M.mu (M.nest i)))) :=
    (measurePreserving_eval (fun j : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest j))) i).prod
      (measurePreserving_eval (fun ℓ : Fin L ↦ cardellNestMeasure (M.mu ℓ)) (M.nest i))
  have hcomp_eq : ((fun x : Fin n → ℝ ↦ x i) ∘ φ) =
      (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
        Prod.map (fun x : Fin n → ℝ ↦ x i) (fun y : Fin L → ℝ ↦ y (M.nest i)) := rfl
  rw [hcomp_eq, ← Measure.map_map (g := fun p : ℝ × ℝ ↦ p.1 + p.2)
      (measurable_fst.add measurable_snd) hpair_mp.measurable,
    hpair_mp.map_eq]
  exact map_add_cardellNestMeasure (M.mu_pos (M.nest i)) (M.mu_le_one (M.nest i))

/-- Every coordinate $\varepsilon^{(i)}$ has finite second moment (`MemLp 2`) and variance
$\pi^2 / 6$. -/
theorem variance_coord (hε : HasNestedLogitLaw M ε P) (i : Fin n) :
    variance (fun ω ↦ ε ω i) P = π ^ 2 / 6 := by
  simpa using variance_of_hasLaw_gumbel one_pos (hε.hasLaw_coord i)

/-- **Additive Random Utility Maximum Law (Eq. (2.1) & Eq. (2.4))**:
when `[NeZero L]`, for any deterministic utility vector
$v \in \mathbb{R}^n$, the maximum utility $\max_{1 \le i \le n} (v^{(i)} + \varepsilon^{(i)})$
follows $\mathrm{Gumbel}(E(v), 1)$. -/
theorem hasLaw_max_add [NeZero L] (hε : HasNestedLogitLaw M ε P)
    (v : EuclideanSpace ℝ (Fin n)) :
    have hn : Finset.univ.Nonempty := ⟨⟨0, M.n_pos_of_l_pos (NeZero.pos L)⟩, Finset.mem_univ _⟩
    HasLaw (fun ω ↦ Finset.univ.sup' hn (fun i : Fin n ↦ v i + ε ω i))
      (gumbelMeasure (M.surplus v) 1) P := by
  intro hn
  have hLaw : HasLaw ε M.errorMeasure P := hasNestedLogitLaw_iff_hasLaw.mp hε
  let g : (Fin n → ℝ) → ℝ := fun x ↦ Finset.univ.sup' hn (fun i ↦ v i + x i)
  have hg_meas : Measurable g := by
    have : Nonempty (Fin n) := ⟨⟨0, M.n_pos_of_l_pos (NeZero.pos L)⟩⟩
    have hsup : g = fun x ↦ ⨆ i : Fin n, (v i + x i) := by
      funext x; exact Finset.sup'_univ_eq_ciSup (fun i ↦ v i + x i)
    rw [hsup]
    exact Measurable.iSup fun i ↦ measurable_const.add (measurable_pi_apply i)
  suffices hmap : M.errorMeasure.map g = gumbelMeasure (M.surplus v) 1 by
    rw [← hmap]
    exact (hasLaw_map hg_meas.aemeasurable).comp hLaw
  let _ := isProbabilityMeasure_gumbelMeasure one_pos (M.surplus v)
  have _ : IsProbabilityMeasure (M.errorMeasure.map g) :=
    ⟨by rw [Measure.map_apply hg_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply hg_meas measurableSet_Iic, gumbelMeasure_Iic one_pos]
  have hpre : g ⁻¹' Iic y = Iic (fun i : Fin n ↦ y - v i) := by
    ext x
    simp only [mem_preimage, mem_Iic, g, Finset.sup'_le_iff, Pi.le_def]
    exact forall_congr' fun i ↦ ⟨fun h ↦ by linarith [h (Finset.mem_univ i)],
      fun h _ ↦ by linarith⟩
  rw [hpre, M.errorMeasure_Iic, NestedLogitModel.cdf_def]
  congr 1; congr 1
  have hsum_eq :
      ∑ ℓ : Fin L, (∑ i ∈ M.nestSet ℓ, Real.exp (-(y - v i) / M.mu ℓ)) ^ M.mu ℓ =
        Real.exp (-((y - M.surplus v) / 1)) := by
    have hterm (ℓ : Fin L) :
        (∑ i ∈ M.nestSet ℓ, Real.exp (-(y - v i) / M.mu ℓ)) ^ M.mu ℓ =
          Real.exp (-y) * (∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ)) ^ M.mu ℓ := by
      have hin : ∑ i ∈ M.nestSet ℓ, Real.exp (-(y - v i) / M.mu ℓ) =
          Real.exp (-y / M.mu ℓ) * ∑ i ∈ M.nestSet ℓ, Real.exp (v i / M.mu ℓ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Real.exp_add]
        congr 1; ring
      rw [hin, Real.mul_rpow (Real.exp_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _), ← Real.exp_mul]
      congr 2
      have hmu_ne : M.mu ℓ ≠ 0 := (M.mu_pos ℓ).ne'
      field_simp [hmu_ne]
    simp_rw [hterm, ← Finset.mul_sum, ← M.exp_surplus v, ← Real.exp_add]
    congr 1; ring
  rw [hsum_eq]

/-- **Expected Maximum Utility Identity**: under `HasNestedLogitLaw M ε P` (`[NeZero L]`),
$\mathbb{E}[\max_i (v^{(i)} + \varepsilon^{(i)})] = E(v) + \gamma$, where $\gamma$ is the
Euler–Mascheroni constant (so subtracting $\gamma$ from zero-location Gumbel errors yields exact
expected surplus $E(v)$). -/
theorem integral_max_add [NeZero L] (hε : HasNestedLogitLaw M ε P)
    (v : EuclideanSpace ℝ (Fin n)) :
    have hn : Finset.univ.Nonempty := ⟨⟨0, M.n_pos_of_l_pos (NeZero.pos L)⟩, Finset.mem_univ _⟩
    (∫ ω, Finset.univ.sup' hn (fun i : Fin n ↦ v i + ε ω i) ∂P) =
      M.surplus v + Real.eulerMascheroniConstant := by
  intro hn
  have hmax : HasLaw (fun ω ↦ Finset.univ.sup' hn (fun i : Fin n ↦ v i + ε ω i))
      (gumbelMeasure (M.surplus v) 1) P := hε.hasLaw_max_add v
  have hint := integral_id_gumbelMeasure one_pos (M.surplus v)
  rw [← hmax.map_eq, integral_map hmax.aemeasurable (f := fun x : ℝ ↦ x)
    aestronglyMeasurable_id] at hint
  simpa using hint

/-- **Tie-Free Property of Nested Logit Errors** (`main.tex` line 170): under
`HasNestedLogitLaw M ε P` (`[NeZero L]`), pairwise differences $\varepsilon^{(i)} -
\varepsilon^{(j)}$ ($i \neq j$) assign probability zero to every singleton. -/
theorem isTieFree [NeZero L] (hε : HasNestedLogitLaw M ε P) :
    ProbabilityTheory.IsTieFree (fun i ω ↦ ε ω i) P := by
  rcases n with _ | m
  · exact absurd (M.n_pos_of_l_pos (NeZero.pos L)) (Nat.lt_irrefl 0)
  · exact isTieFree_succ hε

/-- **ARUM Expected Surplus Identity**: under `HasNestedLogitLaw M ε P` (`[NeZero L]`), the
canonical random-utility expected surplus `ProbabilityTheory.surplusFun (fun i ω ↦ ε ω i) P v`
equals `M.surplus v + Real.eulerMascheroniConstant`. -/
theorem surplusFun_eq [NeZero L] (hε : HasNestedLogitLaw M ε P)
    (v : EuclideanSpace ℝ (Fin n)) :
    have _ : Nonempty (Fin n) := ⟨⟨0, M.n_pos_of_l_pos (NeZero.pos L)⟩⟩
    ProbabilityTheory.surplusFun (fun i ω ↦ ε ω i) P v =
      M.surplus v + Real.eulerMascheroniConstant := by
  intro _
  rw [ProbabilityTheory.surplusFun_def]
  exact hε.integral_max_add v

/-- **Zero-mean ARUM Expected Surplus Identity**: shifting $\varepsilon^{(i)}$ by $-\gamma$
(zero-mean Gumbel errors) recovers `M.surplus v` exactly. -/
theorem surplusFun_sub_eulerMascheroni_eq [NeZero L] (hε : HasNestedLogitLaw M ε P)
    (v : EuclideanSpace ℝ (Fin n)) :
    have _ : Nonempty (Fin n) := ⟨⟨0, M.n_pos_of_l_pos (NeZero.pos L)⟩⟩
    ProbabilityTheory.surplusFun
        (fun i ω ↦ ε ω i - Real.eulerMascheroniConstant) P v =
      M.surplus v := by
  intro _
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasNestedLogitLaw hε
  have hε_int : ∀ j : Fin n, Integrable (fun ω ↦ ε ω j) P :=
    fun j ↦ (memLp_of_hasLaw_gumbel (hε.hasLaw_coord j)).integrable one_le_two
  have hsub :
      (fun i ω ↦ ε ω i - Real.eulerMascheroniConstant) =
        fun i ω ↦ ε ω i + (fun _ : Fin n ↦ -Real.eulerMascheroniConstant) i := by
    ext i ω; ring
  have hadd :
      (⇑v + fun _ : Fin n ↦ -Real.eulerMascheroniConstant) =
        fun j ↦ v j + -Real.eulerMascheroniConstant := by
    ext j; simp only [Pi.add_apply]
  rw [hsub, ProbabilityTheory.surplusFun_add_shift, hadd,
    ProbabilityTheory.surplusFun_add_const hε_int ⇑v (-Real.eulerMascheroniConstant),
    hε.surplusFun_eq v]
  ring

/-- **ARUM Williams–Daly–Zachary Choice-Probability Theorem (Eq. (2.2))**: under
`HasNestedLogitLaw M ε P` (`[NeZero L]`), for any deterministic utility vector
$v \in \mathbb{R}^n$ and alternative $i$, the additive random-utility choice probability
`ProbabilityTheory.choiceProb (fun j ω ↦ ε ω j) P v i` equals `M.choiceProb v i`. -/
theorem choiceProb_eq [NeZero L] (hε : HasNestedLogitLaw M ε P)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    have _ : Nonempty (Fin n) := ⟨⟨0, M.n_pos_of_l_pos (NeZero.pos L)⟩⟩
    ProbabilityTheory.choiceProb (fun j ω ↦ ε ω j) P v i = M.choiceProb v i := by
  intro _
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_of_hasNestedLogitLaw hε
  have hε_int : ∀ j : Fin n, Integrable (fun ω ↦ ε ω j) P :=
    fun j ↦ (memLp_of_hasLaw_gumbel (hε.hasLaw_coord j)).integrable one_le_two
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ ProbabilityTheory.surplusFun (fun j ω ↦ ε ω j) P (⇑v + t • Pi.single i 1))
      (ProbabilityTheory.choiceProb (fun j ω ↦ ε ω j) P v i) 0 :=
    ProbabilityTheory.hasDerivAt_surplusFun_add_mul_single hε_int hε.isTieFree (⇑v) i
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ ProbabilityTheory.surplusFun (fun j ω ↦ ε ω j) P (⇑v + t • Pi.single i 1))
      (M.choiceProb v i) 0 := by
    have hfun :
        (fun t : ℝ ↦ ProbabilityTheory.surplusFun (fun j ω ↦ ε ω j) P (⇑v + t • Pi.single i 1)) =
        fun t : ℝ ↦
          M.surplus (v + t • EuclideanSpace.single i 1) + Real.eulerMascheroniConstant := by
      ext t
      have hcoe :
          (⇑v + t • Pi.single i (1 : ℝ)) = ⇑(v + t • EuclideanSpace.single i (1 : ℝ)) := by
        ext j
        change v j + (t • Pi.single i (1 : ℝ)) j = (v + t • EuclideanSpace.single i (1 : ℝ)) j
        simp only [Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
          PiLp.single_apply, smul_eq_mul]
        by_cases hji : j = i <;> simp [hji]
      rw [hcoe, hε.surplusFun_eq (v + t • EuclideanSpace.single i 1)]
    rw [hfun]
    exact (M.hasDerivAt_surplus_coord v i).add_const Real.eulerMascheroniConstant
  exact hd1.unique hd2

private lemma twoStage_factors (M : NestedLogitModel n L) :
    iIndepFun
      (Sum.elim (fun k (pq : (Fin n → ℝ) × (Fin L → ℝ)) ↦ pq.1 k)
                (fun ℓ (pq : (Fin n → ℝ) × (Fin L → ℝ)) ↦ pq.2 ℓ))
      M.twoStageMeasure ∧
    (∀ k : Fin n, HasLaw (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.1 k)
      (gumbelMeasure 0 (M.mu (M.nest k))) M.twoStageMeasure) ∧
    (∀ ℓ : Fin L, MemLp (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.2 ℓ) 2 M.twoStageMeasure) ∧
    (∀ k : Fin n, variance (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.1 k + pq.2 (M.nest k))
      M.twoStageMeasure = π ^ 2 / 6) := by
  let _ : ∀ k : Fin n, IsProbabilityMeasure (gumbelMeasure 0 (M.mu (M.nest k))) :=
    fun k ↦ isProbabilityMeasure_gumbelMeasure (M.mu_pos (M.nest k)) 0
  have hindep := iIndepFun_prod_pi
    (fun k : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest k)))
    (fun ℓ : Fin L ↦ cardellNestMeasure (M.mu ℓ))
  have hAlt : ∀ k : Fin n, HasLaw (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.1 k)
      (gumbelMeasure 0 (M.mu (M.nest k))) M.twoStageMeasure := fun k ↦ by
    refine ⟨((measurable_pi_apply k).comp measurable_fst).aemeasurable, ?_⟩
    dsimp [NestedLogitModel.twoStageMeasure]
    change Measure.map ((fun x : Fin n → ℝ ↦ x k) ∘ Prod.fst) _ = _
    rw [← Measure.map_map (measurable_pi_apply k) measurable_fst,
      (measurePreserving_fst
        (μ := Measure.pi fun m : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest m)))
        (ν := Measure.pi fun ℓ : Fin L ↦ cardellNestMeasure (M.mu ℓ))).map_eq,
      (measurePreserving_eval
        (fun m : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest m))) k).map_eq]
  have hNest : ∀ ℓ : Fin L,
      MemLp (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.2 ℓ) 2 M.twoStageMeasure := fun ℓ ↦ by
    have hlaw_ℓ : HasLaw (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.2 ℓ)
        (cardellNestMeasure (M.mu ℓ)) M.twoStageMeasure := by
      refine ⟨((measurable_pi_apply ℓ).comp measurable_snd).aemeasurable, ?_⟩
      dsimp [NestedLogitModel.twoStageMeasure]
      change Measure.map ((fun y : Fin L → ℝ ↦ y ℓ) ∘ Prod.snd) _ = _
      rw [← Measure.map_map (measurable_pi_apply ℓ) measurable_snd,
        (measurePreserving_snd
          (μ := Measure.pi fun m : Fin n ↦ gumbelMeasure 0 (M.mu (M.nest m)))
          (ν := Measure.pi fun r : Fin L ↦ cardellNestMeasure (M.mu r))).map_eq,
        (measurePreserving_eval (fun r : Fin L ↦ cardellNestMeasure (M.mu r)) ℓ).map_eq]
    have hmem := memLp_id_cardellNestMeasure (M.mu_pos ℓ) (M.mu_le_one ℓ)
    rw [← hlaw_ℓ.map_eq] at hmem
    exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw_ℓ.aemeasurable).mp hmem
  have hTotVar : ∀ k : Fin n,
      variance (fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.1 k + pq.2 (M.nest k))
        M.twoStageMeasure = π ^ 2 / 6 := fun k ↦ by
    let φ : (Fin n → ℝ) × (Fin L → ℝ) → (Fin n → ℝ) := fun pq j ↦ pq.1 j + pq.2 (M.nest j)
    have hφ_meas : Measurable φ :=
      measurable_pi_iff.mpr fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).add
          ((measurable_pi_apply (M.nest j)).comp measurable_snd)
    have hId := M.hasNestedLogitLaw_id.variance_coord k
    change variance (fun x : Fin n → ℝ ↦ x k) M.errorMeasure = π ^ 2 / 6 at hId
    rw [NestedLogitModel.errorMeasure_def] at hId
    have hv := variance_map (X := fun x : Fin n → ℝ ↦ x k) (Y := φ) (μ := M.twoStageMeasure)
      (measurable_pi_apply k).aemeasurable hφ_meas.aemeasurable
    exact hv.symm.trans hId
  exact ⟨hindep, hAlt, hNest, hTotVar⟩

private lemma covariance_twoStage_transfer (hε : HasNestedLogitLaw M ε P) (i j : Fin n) :
    cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; P] =
      cov[fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.1 i + pq.2 (M.nest i),
          fun pq : (Fin n → ℝ) × (Fin L → ℝ) ↦ pq.1 j + pq.2 (M.nest j);
          M.twoStageMeasure] := by
  have hLaw : HasLaw ε M.errorMeasure P := hasNestedLogitLaw_iff_hasLaw.mp hε
  have hcov_err : cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; P] =
      cov[fun x : Fin n → ℝ ↦ x i, fun x : Fin n → ℝ ↦ x j; M.errorMeasure] := by
    rw [← hLaw.map_eq, covariance_map
      (by rw [hLaw.map_eq]; exact (measurable_pi_apply i).aestronglyMeasurable)
      (by rw [hLaw.map_eq]; exact (measurable_pi_apply j).aestronglyMeasurable)
      hLaw.aemeasurable]
    rfl
  let φ : (Fin n → ℝ) × (Fin L → ℝ) → (Fin n → ℝ) := fun pq k ↦ pq.1 k + pq.2 (M.nest k)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun k ↦
      ((measurable_pi_apply k).comp measurable_fst).add
        ((measurable_pi_apply (M.nest k)).comp measurable_snd)
  rw [hcov_err, NestedLogitModel.errorMeasure_def, covariance_map
    (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable hφ_meas.aemeasurable]
  rfl

/-- **Within-nest covariance (Proposition 2.1)**: for any random error vector $\varepsilon$
following the nested logit distribution `HasNestedLogitLaw M ε P`, distinct alternatives $i \neq j$
belonging to the same nest ($M.\mathrm{nest}(i) = M.\mathrm{nest}(j)$) have covariance
$\frac{\pi^2}{6}(1 - \mu_{\ell(i)}^2)$. -/
theorem covariance_same_nest (hε : HasNestedLogitLaw M ε P) {i j : Fin n}
    (hij : i ≠ j) (hnest : M.nest i = M.nest j) :
    cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; P] = π ^ 2 / 6 * (1 - M.mu (M.nest i) ^ 2) := by
  rw [covariance_twoStage_transfer hε i j]
  obtain ⟨hindep, hAlt, hNest, hTotVar⟩ := twoStage_factors M
  let εAlt : Fin n → (Fin n → ℝ) × (Fin L → ℝ) → ℝ := fun k pq ↦ pq.1 k
  let εNest : Fin L → (Fin n → ℝ) × (Fin L → ℝ) → ℝ := fun ℓ pq ↦ pq.2 ℓ
  have hAi : MemLp (εAlt i) 2 M.twoStageMeasure := memLp_of_hasLaw_gumbel (hAlt i)
  have hAj : MemLp (εAlt j) 2 M.twoStageMeasure := memLp_of_hasLaw_gumbel (hAlt j)
  have hNi : MemLp (εNest (M.nest i)) 2 M.twoStageMeasure := hNest (M.nest i)
  have hNj : MemLp (εNest (M.nest j)) 2 M.twoStageMeasure := hNest (M.nest j)
  have hcov_AA : cov[εAlt i, εAlt j; M.twoStageMeasure] = 0 :=
    (hindep.indepFun (show (Sum.inl i : Fin n ⊕ Fin L) ≠ Sum.inl j by simpa)).covariance_eq_zero
      hAi hAj
  have hcov_AN : cov[εAlt i, εNest (M.nest j); M.twoStageMeasure] = 0 :=
    (hindep.indepFun (show (Sum.inl i : Fin n ⊕ Fin L) ≠ Sum.inr (M.nest j) by
      simp)).covariance_eq_zero hAi hNj
  have hcov_NA : cov[εNest (M.nest i), εAlt j; M.twoStageMeasure] = 0 :=
    (hindep.indepFun (show (Sum.inr (M.nest i) : Fin n ⊕ Fin L) ≠ Sum.inl j by
      simp)).covariance_eq_zero hNi hAj
  have hcov_NN : cov[εNest (M.nest i), εNest (M.nest j); M.twoStageMeasure] =
      variance (εNest (M.nest i)) M.twoStageMeasure := by
    rw [hnest, covariance_self hNj.aemeasurable]
  change cov[εAlt i + εNest (M.nest i), εAlt j + εNest (M.nest j); M.twoStageMeasure] = _
  rw [covariance_add_left hAi hNi (hAj.add hNj),
    covariance_add_right hAi hAj hNj, covariance_add_right hNi hAj hNj,
    hcov_AA, hcov_AN, hcov_NA, hcov_NN, zero_add, zero_add, zero_add]
  exact variance_nestError_eq M.mu_pos hindep hAlt hNest hTotVar i

/-- **Within-nest correlation (Proposition 2.1)**: for any random error vector $\varepsilon$
following the nested logit distribution `HasNestedLogitLaw M ε P`, distinct alternatives $i \neq j$
in the same nest $N_\ell$ have error correlation $1 - \mu_\ell^2$. -/
theorem pearsonCorr_same_nest (hε : HasNestedLogitLaw M ε P) {i j : Fin n}
    (hij : i ≠ j) (hnest : M.nest i = M.nest j) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P =
      1 - M.mu (M.nest i) ^ 2 := by
  rw [ProbabilityTheory.pearsonCorr_def, hε.covariance_same_nest hij hnest,
    hε.variance_coord i, hε.variance_coord j,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ π ^ 2 / 6)]
  have hpi : π ^ 2 / 6 ≠ 0 := by positivity
  field_simp [hpi]

/-- **Cross-nest covariance (Proposition 2.1)**: for any random error vector $\varepsilon$
following the nested logit distribution `HasNestedLogitLaw M ε P`, alternatives in different nests
($M.\mathrm{nest}(i) \neq M.\mathrm{nest}(j)$) have zero covariance. -/
theorem covariance_diff_nest (hε : HasNestedLogitLaw M ε P) {i j : Fin n}
    (hnest : M.nest i ≠ M.nest j) :
    cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; P] = 0 := by
  have hij : i ≠ j := fun h ↦ hnest (congrArg M.nest h)
  rw [covariance_twoStage_transfer hε i j]
  obtain ⟨hindep, hAlt, hNest, _⟩ := twoStage_factors M
  let εAlt : Fin n → (Fin n → ℝ) × (Fin L → ℝ) → ℝ := fun k pq ↦ pq.1 k
  let εNest : Fin L → (Fin n → ℝ) × (Fin L → ℝ) → ℝ := fun ℓ pq ↦ pq.2 ℓ
  have hAi : MemLp (εAlt i) 2 M.twoStageMeasure := memLp_of_hasLaw_gumbel (hAlt i)
  have hAj : MemLp (εAlt j) 2 M.twoStageMeasure := memLp_of_hasLaw_gumbel (hAlt j)
  have hNi : MemLp (εNest (M.nest i)) 2 M.twoStageMeasure := hNest (M.nest i)
  have hNj : MemLp (εNest (M.nest j)) 2 M.twoStageMeasure := hNest (M.nest j)
  have hcov_AA : cov[εAlt i, εAlt j; M.twoStageMeasure] = 0 :=
    (hindep.indepFun (show (Sum.inl i : Fin n ⊕ Fin L) ≠ Sum.inl j by simpa)).covariance_eq_zero
      hAi hAj
  have hcov_AN : cov[εAlt i, εNest (M.nest j); M.twoStageMeasure] = 0 :=
    (hindep.indepFun (show (Sum.inl i : Fin n ⊕ Fin L) ≠ Sum.inr (M.nest j) by
      simp)).covariance_eq_zero hAi hNj
  have hcov_NA : cov[εNest (M.nest i), εAlt j; M.twoStageMeasure] = 0 :=
    (hindep.indepFun (show (Sum.inr (M.nest i) : Fin n ⊕ Fin L) ≠ Sum.inl j by
      simp)).covariance_eq_zero hNi hAj
  have hcov_NN : cov[εNest (M.nest i), εNest (M.nest j); M.twoStageMeasure] = 0 :=
    (hindep.indepFun (show (Sum.inr (M.nest i) : Fin n ⊕ Fin L) ≠ Sum.inr (M.nest j) by
      simpa)).covariance_eq_zero hNi hNj
  change cov[εAlt i + εNest (M.nest i), εAlt j + εNest (M.nest j); M.twoStageMeasure] = 0
  rw [covariance_add_left hAi hNi (hAj.add hNj),
    covariance_add_right hAi hAj hNj, covariance_add_right hNi hAj hNj,
    hcov_AA, hcov_AN, hcov_NA, hcov_NN]
  ring

/-- **Cross-nest uncorrelation (Proposition 2.1)**: for any random error vector $\varepsilon$
following the nested logit distribution `HasNestedLogitLaw M ε P`, alternatives in distinct nests
have error correlation $0$. -/
theorem pearsonCorr_diff_nest (hε : HasNestedLogitLaw M ε P) {i j : Fin n}
    (hnest : M.nest i ≠ M.nest j) :
    ProbabilityTheory.pearsonCorr (fun ω ↦ ε ω i) (fun ω ↦ ε ω j) P = 0 := by
  rw [ProbabilityTheory.pearsonCorr_def, hε.covariance_diff_nest hnest, zero_div]

end HasNestedLogitLaw

end NestedLogitLawAndCorrelations

/-! ### Non-vacuity witness on `NestedLogitModel.canonicalTwoNest` -/

section Witness

/-- Concrete non-degenerate intended-domain witness for `HasNestedLogitLaw` on the 3-alternative,
2-nest model `NestedLogitModel.canonicalTwoNest` (`N_0 = {0, 1}` with $\mu_0 = 1/2$, `N_1 = {2}`
with $\mu_1 = 1$): constructs a probability space $(\Omega, P)$ and random error vector
$\varepsilon : \Omega \to \mathrm{Fin}\ 3 \to \mathbb{R}$ with exact nested logit joint CDF
`canonicalTwoNest.cdf`, standard $\mathrm{Gumbel}(0, 1)$ marginals, within-nest correlation $3/4$,
and cross-nest correlation $0$. -/
theorem exists_canonicalTwoNest_error_witness :
    let M := NestedLogitModel.canonicalTwoNest
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (ε : Ω → Fin 3 → ℝ),
      HasNestedLogitLaw M ε P ∧
      (∀ i : Fin 3, HasLaw (fun ω ↦ ε ω i) (gumbelMeasure 0 1) P) ∧
      ProbabilityTheory.pearsonCorr (fun ω ↦ ε ω 0) (fun ω ↦ ε ω 1) P = 3 / 4 ∧
      ProbabilityTheory.pearsonCorr (fun ω ↦ ε ω 0) (fun ω ↦ ε ω 2) P = 0 := by
  intro M
  refine ⟨Fin 3 → ℝ, inferInstance, M.errorMeasure, inferInstance, id,
    M.hasNestedLogitLaw_id, fun i ↦ M.hasNestedLogitLaw_id.hasLaw_coord i, ?_, ?_⟩
  · have hsame := M.hasNestedLogitLaw_id.pearsonCorr_same_nest
      (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide) (by decide)
    rw [hsame]
    have hmu0 : M.mu (M.nest 0) = 1 / 2 := rfl
    rw [hmu0]
    norm_num
  · exact M.hasNestedLogitLaw_id.pearsonCorr_diff_nest
      (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)

end Witness

end Papers.arxiv_2101_04486

end
