module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arvind K. Saibaba,
   "Approximating monomials using Chebyshev polynomials", arXiv:2101.06818 (v1),
   https://arxiv.org/abs/2101.06818. Original paper copyright (c) 2021 Arvind K. Saibaba,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2101_06818.ProbabilisticBounds
public import Mathlib.Probability.CentralLimitTheorem

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# De Moivre--Laplace Limit, Hoeffding Concentration Bounds, and Binomial Tail Estimates

This module formalizes the de Moivre--Laplace central limit theorem, the Hoeffding exponential
concentration inequalities for fair binomial sums, the resulting explicit upper bound and tolerance
degree guarantee for the monomial approximation error bound $p_{n,k}$, the benchmark verification at
$n = 75$, and the lower binomial partial-sum inequality from Section 1 and Section 4 of Arvind K.
Saibaba, *Approximating monomials using Chebyshev polynomials* (`arXiv:2101.06818v1`).

## Main declarations

- `Papers.arxiv_2101_06818.tendstoInDistribution_deMoivreLaplace` and
  `Papers.arxiv_2101_06818.tendstoInDistribution_deMoivreLaplace_fairCoin`: convergence in
  distribution of standardized sums of independent $\{1, 0\}$-valued Bernoulli trials with
  parameter $p \in (0, 1)$ (and in particular $p = 1/2$) to the standard normal distribution
  $\mathcal{N}(0, 1)$.
- `Papers.arxiv_2101_06818.prob_binomial_ge_half_add_le_exp` and
  `Papers.arxiv_2101_06818.prob_binomial_sub_mean_ge_half_le_exp`: Hoeffding's upper-tail
  inequality $\mathbb{P}(X \ge (n+k)/2) = \mathbb{P}(X - \mathbb{E}[X] \ge k/2) \le
  \exp(-k^2 / (2n))$ for $X \sim \mathrm{Bin}(n, 1/2)$.
- `Papers.arxiv_2101_06818.monomialApproxBound_le_two_mul_exp` and
  `Papers.arxiv_2101_06818.monomialApproxBound_le_of_sqrt_le`: the non-asymptotic exponential
  bound $p_{n,k} \le 2 \exp(-k^2 / (2n))$ and the degree criterion
  $k \ge \sqrt{2n \log(2/\varepsilon)} \implies p_{n,k} \le \varepsilon$.
- `Papers.arxiv_2101_06818.monomialApproxBound_seventyFive_witness`: benchmark positivity,
  strict decay across $k \in \{5, 15, 25\}$, and Hoeffding bound verification at $n = 75$.
- `Papers.arxiv_2101_06818.sum_choose_le_two_pow_mul_exp`,
  `Papers.arxiv_2101_06818.sum_choose_le_two_pow_mul_exp_of_le_half`, and
  `Papers.arxiv_2101_06818.lt_sum_choose_of_two_mul_gt_witness`: the lower binomial partial-sum
  bound $\sum_{j=0}^{k} \binom{n}{j} \le 2^n \exp(-(n-2k)^2 / (2n))$ for $0 \le k \le n/2$,
  together with a sharpness witness when $k > n/2$.

## Source correspondence

- `main.tex`, Section 1 (``, lines 48--50) and
  Section 4 (``, lines 117--121): de Moivre--Laplace limit, Hoeffding
  concentration bound, and $p_{n,k} \le 2 \exp(-k^2 / (2n))$
  (`Papers.arxiv_2101_06818.tendstoInDistribution_deMoivreLaplace`,
  `Papers.arxiv_2101_06818.tendstoInDistribution_deMoivreLaplace_fairCoin`,
  `Papers.arxiv_2101_06818.prob_binomial_ge_half_add_le_exp`,
  `Papers.arxiv_2101_06818.prob_binomial_sub_mean_ge_half_le_exp`,
  `Papers.arxiv_2101_06818.monomialApproxBound_le_two_mul_exp`,
  `Papers.arxiv_2101_06818.monomialApproxBound_le_of_sqrt_le`).
- `main.tex`, Section 1 (``, Figure 2, lines
  52--64): numerical behavior of $p_{n,k}$ for $n = 75$ and $k \in \{5, 15, 25\}$
  (`Papers.arxiv_2101_06818.monomialApproxBound_seventyFive_witness`).
- `main.tex`, Section 4 (``, lines 124--126): lower
  binomial partial-sum inequality for $0 \le k \le n/2$
  (`Papers.arxiv_2101_06818.sum_choose_le_two_pow_mul_exp`,
  `Papers.arxiv_2101_06818.sum_choose_le_two_pow_mul_exp_of_le_half`,
  `Papers.arxiv_2101_06818.lt_sum_choose_of_two_mul_gt_witness`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_06818

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### The de Moivre--Laplace Central Limit Theorem -/

section DeMoivreLaplace

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {P' : Measure Ω'}

/-- **De Moivre--Laplace Central Limit Theorem**: if $(X_i)_{i \in \mathbb{N}}$ are mutually
independent $\{1, 0\}$-valued Bernoulli random variables with common parameter $p \in (0, 1)$, and
$Y$ has the standard normal distribution $\mathcal{N}(0, 1)$, then the standardized partial sums
$\frac{\sum_{i=0}^{n-1} X_i - np}{\sqrt{np(1-p)}}$ converge in distribution to $Y$ as
$n \to \infty$. -/
theorem tendstoInDistribution_deMoivreLaplace [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {p : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) P)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * (p : ℝ)) /
          Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))))
      atTop Y (fun _ ↦ P) P' := by
  let sd : ℝ := Real.sqrt ((p : ℝ) * (1 - (p : ℝ)))
  have hvar_pos : 0 < (p : ℝ) * (1 - (p : ℝ)) := mul_pos hp0 (sub_pos.mpr hp1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  let Z : ℕ → Ω → ℝ := fun i ω ↦ (X i ω - (p : ℝ)) / sd
  have hX0_int : Integrable (X 0) P :=
    (hX 0).integrable (integrable_bernoulliMeasure 1 0 p id)
  have hX0_mean : P[X 0] = (p : ℝ) := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hX 0)
  have hX0_var : Var[X 0; P] = (p : ℝ) * (1 - (p : ℝ)) :=
    TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hX 0)
  have hZ0_mean : P[Z 0] = 0 := by
    change ∫ ω, (X 0 ω - (p : ℝ)) / sd ∂P = 0
    rw [integral_div, integral_sub hX0_int (integrable_const _), integral_const]
    simp [hX0_mean]
  have hZ0_sq : P[Z 0 ^ 2] = 1 := by
    simp only [Pi.pow_apply, Z, div_pow]
    rw [integral_div, ← hX0_mean, ← variance_eq_integral (hX 0).aemeasurable,
      Real.sq_sqrt hvar_pos.le, hX0_var, div_self hvar_pos.ne']
  have hZ_indep : iIndepFun Z P :=
    hindep.comp (fun _ x ↦ (x - (p : ℝ)) / sd) (by fun_prop)
  have hZ_ident : ∀ i, IdentDistrib (Z i) (Z 0) P P := fun i ↦ by
    simpa only [Function.comp_def, Z] using
      ((hX i).identDistrib (hX 0)).comp (u := fun x ↦ (x - (p : ℝ)) / sd) (by fun_prop)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum hY hZ0_mean hZ0_sq hZ_indep hZ_ident
  refine hclt.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  change (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (X i ω - (p : ℝ)) / sd =
    ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) * (p : ℝ)) /
      Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ)))
  rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsqrt_mul :
      Real.sqrt ((n : ℝ) * (p : ℝ) * (1 - (p : ℝ))) = Real.sqrt (n : ℝ) * sd := by
    rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
  rw [hsqrt_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- **Fair-coin de Moivre--Laplace theorem**: for mutually independent fair $\{1, 0\}$-valued
Bernoulli random variables $(X_i)_{i \in \mathbb{N}}$ with parameter $1/2$ and
$Y \sim \mathcal{N}(0, 1)$, the standardized sums
$\frac{\sum_{i=0}^{n-1} X_i - n/2}{\sqrt{n/4}}$ converge in distribution to $Y$ as
$n \to \infty$. -/
theorem tendstoInDistribution_deMoivreLaplace_fairCoin
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hX : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 fairCoinProb) P)
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦
        ((∑ i ∈ Finset.range n, X i ω) - (n : ℝ) / 2) / Real.sqrt ((n : ℝ) / 4))
      atTop Y (fun _ ↦ P) P' := by
  have h := tendstoInDistribution_deMoivreLaplace
    (p := fairCoinProb) (by norm_num) (by norm_num) hindep hX hY
  refine h.congr (fun n ↦ Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
  simp only [coe_fairCoinProb]
  congr 2 <;> ring

end DeMoivreLaplace

/-! ### Hoeffding Concentration Bounds for Fair Binomial Sums -/

section HoeffdingBounds

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma hasSubgaussianMGF_centered_fairBernoulli {Z : Ω → ℝ}
    (hZ : HasLaw Z (bernoulliMeasure 1 0 fairCoinProb) P) :
    HasSubgaussianMGF (fun ω ↦ Z ω - 1 / 2) (1 / 4 : ℝ≥0) P := by
  have _ : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hae_mem : ∀ᵐ ω ∂P, Z ω - 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    have hm : Measurable (fun x : ℝ ↦ x - 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
      measurableSet_Icc.mem.comp (measurable_id.sub_const _)
    rw [hZ.ae_iff hm, ae_iff]
    have hset : {x : ℝ | ¬(x - 1 / 2 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))} =
        (Set.Icc (0 : ℝ) 1)ᶜ := by
      ext x
      simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor <;> intro h <;> push Not at h ⊢ <;> intro h1 <;> linarith [h (by linarith)]
    rw [hset]
    exact bernoulliMeasure_apply_of_notMem_of_notMem fairCoinProb measurableSet_Icc.compl
      (by simp) (by simp)
  have hmean : P[fun ω ↦ Z ω - 1 / 2] = 0 := by
    have hint : Integrable Z P := hZ.integrable (integrable_bernoulliMeasure 1 0 fairCoinProb id)
    rw [integral_sub hint (integrable_const _), integral_const,
      TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure hZ, coe_fairCoinProb]
    simp
  have hsub := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (hZ.aemeasurable.sub_const (1 / 2)) hae_mem hmean
  have hparam : ((‖(1 / 2 : ℝ) - (-1 / 2)‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) := by
    ext
    push_cast
    rw [Real.norm_of_nonneg (by norm_num)]
    norm_num
  rwa [hparam] at hsub

/-- **Hoeffding's upper-tail inequality for fair binomial random variables**: if
$X \sim \mathrm{Bin}(n, 1/2)$ under $P$ with $n \ge 1$, then for every $k \in \mathbb{N}$,
$P(X \ge (n + k)/2) \le \exp(-k^2 / (2n))$. -/
theorem prob_binomial_ge_half_add_le_exp {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X (binomial n fairCoinProb) P) (hn : 1 ≤ n) (k : ℕ) :
    P.real {ω | ((n : ℝ) + (k : ℝ)) / 2 ≤ (X ω : ℝ)} ≤
      Real.exp (-((k : ℝ) ^ 2) / (2 * (n : ℝ))) := by
  let P₀ : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure 1 0 fairCoinProb
  let S : (ℕ → ℕ) → ℕ := fun ω ↦ ∑ i ∈ Finset.range n, ω i
  have hS_law : HasLaw S (binomial n fairCoinProb) P₀ :=
    hasLaw_sum_range_binomial_of_bernoulli (iIndepFun_eval_infinitePi_bernoulli 1 0 fairCoinProb)
      (fun i _ ↦ hasLaw_eval_infinitePi_bernoulli 1 0 fairCoinProb i)
  have hm_ev : MeasurableSet {x : ℕ | ((n : ℝ) + (k : ℝ)) / 2 ≤ (x : ℝ)} := .of_discrete
  rw [hX.measureReal_eq hm_ev, ← hS_law.measureReal_eq hm_ev]
  let Y : ℕ → (ℕ → ℕ) → ℝ := fun i ω ↦ (ω i : ℝ) - 1 / 2
  have hY_indep : iIndepFun Y P₀ :=
    (iIndepFun_eval_infinitePi_bernoulli 1 0 fairCoinProb).comp
      (fun _ (m : ℕ) ↦ (m : ℝ) - 1 / 2) (fun _ ↦ Measurable.of_discrete)
  have hY_subG : ∀ i < n, HasSubgaussianMGF (Y i) (1 / 4 : ℝ≥0) P₀ := by
    intro i _
    refine hasSubgaussianMGF_centered_fairBernoulli ?_
    simpa only [Function.comp_def] using
      (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure fairCoinProb).comp
        (hasLaw_eval_infinitePi_bernoulli 1 0 fairCoinProb i)
  have hev_eq :
      {ω : ℕ → ℕ | ((n : ℝ) + (k : ℝ)) / 2 ≤ (S ω : ℝ)} =
        {ω : ℕ → ℕ | (k : ℝ) / 2 ≤ ∑ i ∈ Finset.range n, Y i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, S, Y, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hev_eq]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) / 2 := by positivity
  have hhoeff := HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun
    hY_indep hY_subG hk_nonneg
  refine hhoeff.trans_eq ?_
  congr 1
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hn_ne]
  ring

/-- **Centered Hoeffding inequality for fair binomial random variables**: if
$X \sim \mathrm{Bin}(n, 1/2)$ under $P$ with $n \ge 1$, then for every $k \in \mathbb{N}$,
$P(X - \mathbb{E}[X] \ge k/2) \le \exp(-k^2 / (2n))$. -/
theorem prob_binomial_sub_mean_ge_half_le_exp {X : Ω → ℕ} {n : ℕ}
    (hX : HasLaw X (binomial n fairCoinProb) P) (hn : 1 ≤ n) (k : ℕ) :
    P.real {ω | (k : ℝ) / 2 ≤ (X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)]} ≤
      Real.exp (-((k : ℝ) ^ 2) / (2 * (n : ℝ))) := by
  have hcast : HasLaw (fun ω ↦ (X ω : ℝ)) ((binomial n fairCoinProb).map (Nat.cast : ℕ → ℝ)) P := by
    have hnat : HasLaw (Nat.cast : ℕ → ℝ)
        ((binomial n fairCoinProb).map (Nat.cast : ℕ → ℝ)) (binomial n fairCoinProb) :=
      ⟨Measurable.of_discrete.aemeasurable, rfl⟩
    exact hnat.fun_comp hX
  have hmean : P[fun ω' ↦ (X ω' : ℝ)] = (n : ℝ) / 2 := by
    rw [integral_of_hasLaw_binomial hcast, coe_fairCoinProb]
    ring
  have hev :
      {ω | (k : ℝ) / 2 ≤ (X ω : ℝ) - P[fun ω' ↦ (X ω' : ℝ)]} =
        {ω | ((n : ℝ) + (k : ℝ)) / 2 ≤ (X ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean]
    constructor <;> intro h <;> linarith
  rw [hev]
  exact prob_binomial_ge_half_add_le_exp hX hn k

end HoeffdingBounds

/-! ### Exponential Upper Bound, Tolerance Corollary, and Benchmark Checks -/

/-- **Hoeffding upper bound on $p_{n,k}$**: for every $n \ge 1$ and $k \in \mathbb{N}$,
$p_{n,k} \le 2 \exp(-k^2 / (2n))$. -/
theorem monomialApproxBound_le_two_mul_exp {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    monomialApproxBound n k ≤ 2 * Real.exp (-((k : ℝ) ^ 2) / (2 * (n : ℝ))) := by
  have hid : HasLaw (id : ℕ → ℕ) (binomial n fairCoinProb) (binomial n fairCoinProb) := HasLaw.id
  calc
    monomialApproxBound n k
      ≤ 2 * (binomial n fairCoinProb).real {x : ℕ | ((n : ℝ) + (k : ℝ)) / 2 ≤ (x : ℝ)} :=
        monomialApproxBound_le_two_mul_prob_ge hid k
    _ ≤ 2 * Real.exp (-((k : ℝ) ^ 2) / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (prob_binomial_ge_half_add_le_exp hid hn k) (by positivity)

/-- **Tolerance degree bound**: for any $n \ge 1$ and user-prescribed tolerance $\varepsilon > 0$,
if $k \ge \sqrt{2n \log(2/\varepsilon)}$, then $p_{n,k} \le \varepsilon$. -/
theorem monomialApproxBound_le_of_sqrt_le {n k : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : 0 < ε)
    (hk : Real.sqrt (2 * (n : ℝ) * Real.log (2 / ε)) ≤ (k : ℝ)) :
    monomialApproxBound n k ≤ ε := by
  by_cases hε2 : 2 < ε
  · exact (monomialApproxBound_le_one hn).trans (by linarith)
  push Not at hε2
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (2 / ε) :=
    Real.log_nonneg ((one_le_div hε).mpr hε2)
  have hrad_nonneg : 0 ≤ 2 * (n : ℝ) * Real.log (2 / ε) :=
    mul_nonneg hn_pos.le hlog_nonneg
  have hsq : 2 * (n : ℝ) * Real.log (2 / ε) ≤ (k : ℝ) ^ 2 := by
    have hmul := mul_self_le_mul_self (Real.sqrt_nonneg _) hk
    rwa [← sq, ← sq, Real.sq_sqrt hrad_nonneg] at hmul
  have hdiv : -((k : ℝ) ^ 2) / (2 * (n : ℝ)) ≤ -Real.log (2 / ε) := by
    rw [div_le_iff₀ hn_pos]
    linarith
  calc
    monomialApproxBound n k
      ≤ 2 * Real.exp (-((k : ℝ) ^ 2) / (2 * (n : ℝ))) :=
        monomialApproxBound_le_two_mul_exp hn k
    _ ≤ 2 * Real.exp (-Real.log (2 / ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv) (by positivity)
    _ = ε := by
        rw [Real.exp_neg, Real.exp_log (div_pos two_pos hε), inv_div]
        ring

private lemma monomialApproxBound_strict_lt_of_Icc {n k₁ k₂ : ℕ}
    (hsub : (n + k₂) / 2 + 1 ≤ (n + k₁) / 2 + 1)
    {j₀ : ℕ} (hj₀_lo : (n + k₂) / 2 + 1 ≤ j₀) (hj₀_hi : j₀ ≤ n)
    (hj₀_out : j₀ < (n + k₁) / 2 + 1) :
    monomialApproxBound n k₁ < monomialApproxBound n k₂ := by
  rw [monomialApproxBound_def, monomialApproxBound_def]
  refine mul_lt_mul_of_pos_left ?_ (by positivity)
  refine Finset.sum_lt_sum_of_subset (Finset.Icc_subset_Icc_left hsub)
    (Finset.mem_Icc.mpr ⟨hj₀_lo, hj₀_hi⟩) ?_ ?_ (fun _ _ _ ↦ by positivity)
  · simp only [Finset.mem_Icc]
    omega
  · exact Nat.cast_pos.mpr (Nat.choose_pos hj₀_hi)

/-- **Benchmark verification at $n = 75$, $k \in \{5, 15, 25\}$**: strict positivity, strict
decay across $k = 5, 15, 25$, and the Hoeffding exponential bound at $(n, k) = (75, 25)$. -/
theorem monomialApproxBound_seventyFive_witness :
    0 < monomialApproxBound 75 25 ∧
      monomialApproxBound 75 25 < monomialApproxBound 75 15 ∧
      monomialApproxBound 75 15 < monomialApproxBound 75 5 ∧
      monomialApproxBound 75 25 ≤ 2 * Real.exp (-(25 : ℝ) ^ 2 / (2 * 75)) := by
  refine ⟨monomialApproxBound_pos (by omega), ?_, ?_, ?_⟩
  · exact monomialApproxBound_strict_lt_of_Icc (j₀ := 50) (by omega) (by omega) (by omega)
      (by omega)
  · exact monomialApproxBound_strict_lt_of_Icc (j₀ := 45) (by omega) (by omega) (by omega)
      (by omega)
  · simpa using monomialApproxBound_le_two_mul_exp (n := 75) (by omega) 25

/-! ### Lower Binomial Partial-Sum Bound and Hypothesis Sharpness -/

/-- **Lower binomial partial-sum bound**: for all $n, k \in \mathbb{N}$ with $2k \le n$
(equivalently $0 \le k \le n/2$),
$\sum_{j=0}^{k} \binom{n}{j} \le 2^n \exp(-(n - 2k)^2 / (2n))$. -/
theorem sum_choose_le_two_pow_mul_exp {n k : ℕ} (hk : 2 * k ≤ n) :
    (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤
      (2 : ℝ) ^ n * Real.exp (-(((n : ℝ) - 2 * (k : ℝ)) ^ 2) / (2 * (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k = 0 := by omega
    subst hk0
    norm_num
  let μ := binomial n fairCoinProb
  have hid : HasLaw (id : ℕ → ℕ) μ μ := HasLaw.id
  have hprob := prob_binomial_ge_half_add_le_exp hid (Nat.succ_le_of_lt hn) (n - 2 * k)
  have hset :
      {x : ℕ | ((n : ℝ) + ((n - 2 * k : ℕ) : ℝ)) / 2 ≤ (x : ℝ)} =
        {x : ℕ | n - k ≤ x} := by
    ext x
    simp only [Set.mem_ofPred_eq, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · intro h
      have h2 : (n : ℝ) - (k : ℝ) ≤ (x : ℝ) := by linarith
      have h3 : ((n - k : ℕ) : ℝ) ≤ (x : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        exact h2
      exact Nat.cast_le.mp h3
    · intro h
      have h2 : ((n - k : ℕ) : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr h
      rw [Nat.cast_sub (by omega)] at h2
      linarith
  have hae : ∀ᵐ x ∂μ, x ≤ n := ae_le_of_hasLaw_binomial hid
  have hcongr : ({x : ℕ | n - k ≤ x} : Set ℕ) =ᵐ[μ] (Finset.Icc (n - k) n : Set ℕ) := by
    filter_upwards [hae] with x hx
    simp [hx]
  have hmeas_eq : μ.real {x : ℕ | ((n : ℝ) + ((n - 2 * k : ℕ) : ℝ)) / 2 ≤ (x : ℝ)} =
      ((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.Icc (n - k) n, (n.choose j : ℝ) := by
    rw [hset, measureReal_congr hcongr, ← sum_measureReal_singleton, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [binomial_real_singleton, coe_fairCoinProb]
    have h1 : (1 - (1 / 2 : ℝ)) = 1 / 2 := by ring
    rw [h1, mul_assoc, ← pow_add, Nat.add_sub_of_le hj.2, one_div, inv_pow, mul_comm]
  have hsymm :
      ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) =
        ∑ j ∈ Finset.Icc (n - k) n, (n.choose j : ℝ) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢
      omega
    · intro i hi j hj hij
      simp only [Finset.mem_range] at hi hj
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      refine ⟨n - j, ?_, by omega⟩
      simp only [Finset.mem_range]
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      rw [Nat.choose_symm (by omega)]
  change μ.real {x : ℕ | ((n : ℝ) + ((n - 2 * k : ℕ) : ℝ)) / 2 ≤ (x : ℝ)} ≤
    Real.exp (-(((n - 2 * k : ℕ) : ℝ) ^ 2) / (2 * (n : ℝ))) at hprob
  rw [hmeas_eq, ← hsymm, Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat] at hprob
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ))
      = (2 : ℝ) ^ n * (((2 : ℝ) ^ n)⁻¹ * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ h2pow_pos.ne', one_mul]
    _ ≤ (2 : ℝ) ^ n * Real.exp (-(((n : ℝ) - 2 * (k : ℝ)) ^ 2) / (2 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hprob h2pow_pos.le

/-- Real-inequality formulation of `Papers.arxiv_2101_06818.sum_choose_le_two_pow_mul_exp`
under the condition $k \le n / 2$ in $\mathbb{R}$. -/
theorem sum_choose_le_two_pow_mul_exp_of_le_half {n k : ℕ}
    (hk : (k : ℝ) ≤ (n : ℝ) / 2) :
    (∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) ≤
      (2 : ℝ) ^ n * Real.exp (-(((n : ℝ) - 2 * (k : ℝ)) ^ 2) / (2 * (n : ℝ))) := by
  have hk_nat : 2 * k ≤ n := by
    have h2 : (2 * (k : ℝ)) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  exact sum_choose_le_two_pow_mul_exp hk_nat

/-- **Sharpness witness for $k \le n / 2$**: at $(n, k) = (3, 2)$ where $k > n / 2$, the partial
sum $\sum_{j=0}^{2} \binom{3}{j} = 7$ strictly exceeds $2^3 \exp(-(3 - 4)^2 / 6) = 8 e^{-1/6}$. -/
theorem lt_sum_choose_of_two_mul_gt_witness :
    (2 : ℝ) ^ 3 * Real.exp (-(((3 : ℝ) - 2 * (2 : ℝ)) ^ 2) / (2 * (3 : ℝ))) <
      ∑ j ∈ Finset.range (2 + 1), (Nat.choose 3 j : ℝ) := by
  have hsum : (∑ j ∈ Finset.range (2 + 1), (Nat.choose 3 j : ℝ)) = 7 := by
    norm_num [Finset.sum_range_succ, Nat.choose]
  have hexp_arg : -(((3 : ℝ) - 2 * (2 : ℝ)) ^ 2) / (2 * (3 : ℝ)) = -(1 / 6 : ℝ) := by norm_num
  rw [hsum, hexp_arg]
  have h1 : (1 / 6 : ℝ) + 1 ≤ Real.exp (1 / 6 : ℝ) := Real.add_one_le_exp (1 / 6 : ℝ)
  have hpos : 0 < Real.exp (1 / 6 : ℝ) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]
  linarith

end Papers.arxiv_2101_06818

end
