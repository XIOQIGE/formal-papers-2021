module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Kozbur, "Dimension-Free
   Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to
   Multiple Testing", arXiv:2107.10766, https://arxiv.org/abs/2107.10766. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Gaussian.OrderStat.Anticoncentration
public import PaperLib.Probability.Gaussian.OrderStat.Defs
public import PaperLib.Statistics.MultipleTesting.RomanoWolf
public import PaperLib.Statistics.Resampling.Bootstrap
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Moments.CovarianceBilin
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Multiple Testing via Romano–Wolf Step-Down Bootstrap and Gaussian Order Statistics

Formalization of the multiple-testing application in Damian Kozbur, *Dimension-Free
Anticoncentration Bounds for Gaussian Order Statistics with Discussion of Applications to
Multiple Testing*, `arXiv:2107.10766`, `Anticoncentration_kmax.tex`,
lines 414–459 (Section *Discussion of applications of Theorem 1 to multiple testing problems*).

## Mathematical setting

Given an i.i.d. sample $U_1, \dots, U_n \in \mathbb{R}^\iota$ of jointly Gaussian random vectors
with unknown mean $\mu \in \mathbb{R}^\iota$ and unit marginal variances
$\mathrm{Var}(U_{0,j}) = 1$:
- One-sided null hypotheses $H_{0,j} : \mu_j \le 0$ (`meanNonposNull`).
- Sample studentized-by-known-variance test statistics $T_j = n^{-1/2} \sum_{i=1}^n U_{i,j}$
  (`sampleTestStat`), which form a jointly Gaussian family with unit marginal variances and the
  same covariance matrix as $U_0$, hence centered $\ell^\infty$ law equal to that of $U_0 - \mu$.
- Empirical bootstrap centered statistics
  $T_j^* = n^{-1/2} \sum_{i=1}^n (U_{i,j}^* - n^{-1} \sum_{q=1}^n U_{q,j})$ (`bootstrapTestStat`)
  and conditional $(1 - \alpha)$-quantile critical values $\hat c_K(1 - \alpha, k)$
  (`bootstrapCriticalValue`) over $K \subseteq \iota$.
- Romano–Wolf step-down rejection set (`rejectionSet`) and finite-sample `k-FWER` control bound
  (lines 430, 449, 453–454).

## Main declarations

- `Papers.arxiv_2107_10766.meanNonposNull`, `Papers.arxiv_2107_10766.sampleTestStat`,
  `Papers.arxiv_2107_10766.bootstrapTestStat`,
  `Papers.arxiv_2107_10766.bootstrapCriticalValue`, `Papers.arxiv_2107_10766.rejectionSet`,
  together with `_def` and measurability APIs.
- `Papers.arxiv_2107_10766.mem_trueNulls_meanNonposNull_iff`,
  `Papers.arxiv_2107_10766.bootstrapCriticalValue_mono`,
  `Papers.arxiv_2107_10766.sampleTestStat_hasGaussianLaw`,
  `Papers.arxiv_2107_10766.sampleTestStat_covariance_eq`,
  `Papers.arxiv_2107_10766.sampleTestStat_variance_eq_one`,
  `Papers.arxiv_2107_10766.integral_norm_sub_mean_sampleTestStat_eq`.
- `Papers.arxiv_2107_10766.kFWER_rejectionSet_le`,
  `Papers.arxiv_2107_10766.prob_descOrderStat_ge_bootstrapCriticalValue_le`,
  `Papers.arxiv_2107_10766.kFWER_rejectionSet_bound`.
- `Papers.arxiv_2107_10766.multipleTestingWitness_finTwo`: non-vacuity witness on `n = 2`,
  `ι = Fin 2`, `k = 1`, `α = 1 / 2`, `γ = 1 / 10`, `δ = 0` with non-diagonal covariance and
  mixed true/false nulls.

## Source correspondence

- Lines 430, 438–440: `meanNonposNull`, `sampleTestStat`, `bootstrapTestStat`,
  `bootstrapCriticalValue`, `rejectionSet`, `bootstrapCriticalValue_mono`, `kFWER_rejectionSet_le`.
- Lines 449, 453–454: `prob_descOrderStat_ge_bootstrapCriticalValue_le`, `kFWER_rejectionSet_bound`.

## Formalization Notes

Three discrepancies in the compiled multiple-testing section (lines 425, 449/453–454, and 459 of
`arXiv:2107.10766`) are counterexampled and repaired in `Papers.arxiv_2107_10766.Errata`
(`README.md#formalization-notes` items 3–5). This module uses the standard `Statistics.kFWER` ("at
least `k`") and
true-null subset order statistic `descOrderStat (fun j : I ↦ · j.1) k`; note in particular that
`prob_descOrderStat_ge_bootstrapCriticalValue_le` requires `k ≤ #I` because the `k`-th largest
statistic on fewer than `k` elements is out of range (whereas `k-FWER` itself vanishes when
`#I < k`).
-/

public section

open MeasureTheory ProbabilityTheory Statistics PaperLib.Statistics Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_10766

/-! ### 1. Null Hypotheses, Test Statistics, Bootstrap Critical Values, and Rejection Sets -/

section Definitions

variable {ι : Type*}

/-- One-sided nonpositive-mean null hypothesis on sample law `ν` over `Fin n → ι → ℝ`:
`ν` is a probability measure with integrable `0`-th observation `j`-th coordinate whose mean is
at most `0`. -/
noncomputable def meanNonposNull (n : ℕ) [NeZero n] (j : ι) :
    Set (Measure (Fin n → ι → ℝ)) :=
  {ν | IsProbabilityMeasure ν ∧ Integrable (fun u ↦ u 0 j) ν ∧ ∫ u, u 0 j ∂ν ≤ 0}

/-- Defining formula for `meanNonposNull`. -/
theorem meanNonposNull_def (n : ℕ) [NeZero n] (j : ι) :
    meanNonposNull n j =
      {ν | IsProbabilityMeasure ν ∧ Integrable (fun u ↦ u 0 j) ν ∧ ∫ u, u 0 j ∂ν ≤ 0} := by
  dsimp only [meanNonposNull]

/-- Membership characterization for `meanNonposNull`. -/
@[simp, grind =]
theorem mem_meanNonposNull_iff (n : ℕ) [NeZero n] (j : ι) (ν : Measure (Fin n → ι → ℝ)) :
    ν ∈ meanNonposNull n j ↔
      IsProbabilityMeasure ν ∧ Integrable (fun u ↦ u 0 j) ν ∧ ∫ u, u 0 j ∂ν ≤ 0 := by
  rw [meanNonposNull_def]
  rfl

/-- Sample test statistic `T_j = n ^ (-1 / 2) * ∑ i : Fin n, u i j`. -/
noncomputable def sampleTestStat (n : ℕ) (u : Fin n → ι → ℝ) (j : ι) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin n, u i j

/-- Defining formula for `sampleTestStat`. -/
theorem sampleTestStat_def (n : ℕ) (u : Fin n → ι → ℝ) (j : ι) :
    sampleTestStat n u j = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin n, u i j := by
  dsimp only [sampleTestStat]

/-- Measurability of `sampleTestStat n : (Fin n → ι → ℝ) → ι → ℝ`. -/
@[fun_prop]
theorem measurable_sampleTestStat (n : ℕ) :
    Measurable (sampleTestStat n : (Fin n → ι → ℝ) → ι → ℝ) := by
  refine Measurable.of_eval fun j ↦ ?_
  refine measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦ ?_)
  exact (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Centered empirical bootstrap test statistic
`T*_j = n ^ (-1 / 2) * ∑ i : Fin n, (uStar i j - n⁻¹ * ∑ q : Fin n, u q j)`. -/
noncomputable def bootstrapTestStat (n : ℕ) (u uStar : Fin n → ι → ℝ) (j : ι) : ℝ :=
  (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin n, (uStar i j - (n : ℝ)⁻¹ * ∑ q : Fin n, u q j)

/-- Defining formula for `bootstrapTestStat`. -/
theorem bootstrapTestStat_def (n : ℕ) (u uStar : Fin n → ι → ℝ) (j : ι) :
    bootstrapTestStat n u uStar j =
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ i : Fin n, (uStar i j - (n : ℝ)⁻¹ * ∑ q : Fin n, u q j) := by
  dsimp only [bootstrapTestStat]

/-- Joint measurability of `bootstrapTestStat n` in `(u, uStar)`. -/
@[fun_prop]
theorem measurable_bootstrapTestStat_prod (n : ℕ) :
    Measurable fun p : (Fin n → ι → ℝ) × (Fin n → ι → ℝ) ↦
      bootstrapTestStat n p.1 p.2 := by
  refine Measurable.of_eval fun j ↦ ?_
  have h2 : ∀ i : Fin n,
      Measurable fun p : (Fin n → ι → ℝ) × (Fin n → ι → ℝ) ↦ p.2 i j := fun i ↦ by fun_prop
  have h1 : ∀ q : Fin n,
      Measurable fun p : (Fin n → ι → ℝ) × (Fin n → ι → ℝ) ↦ p.1 q j := fun q ↦ by fun_prop
  exact measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦
    (h2 i).sub (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun q _ ↦ h1 q)))

/-- Measurability of `bootstrapTestStat n u` as a function of the bootstrap resample `uStar`. -/
@[fun_prop]
theorem measurable_bootstrapTestStat (n : ℕ) (u : Fin n → ι → ℝ) :
    Measurable (bootstrapTestStat n u) :=
  (measurable_bootstrapTestStat_prod n).comp (measurable_const.prodMk measurable_id)

/-- Conditional `(1 - α)`-quantile bootstrap critical value for the `k`-th largest statistic
over subset `K`. -/
noncomputable def bootstrapCriticalValue (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ)
    (u : Fin n → ι → ℝ) (K : Finset ι) : ℝ :=
  (bootstrapLaw (Fin n)
    (fun uStar ↦ descOrderStat (fun j : K ↦ bootstrapTestStat n u uStar j.1) k) u).quantile
    (1 - α)

/-- Defining formula for `bootstrapCriticalValue`. -/
theorem bootstrapCriticalValue_def (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ)
    (u : Fin n → ι → ℝ) (K : Finset ι) :
    bootstrapCriticalValue n α k u K =
      (bootstrapLaw (Fin n)
        (fun uStar ↦ descOrderStat (fun j : K ↦ bootstrapTestStat n u uStar j.1) k) u).quantile
        (1 - α) := by
  dsimp only [bootstrapCriticalValue]

private theorem bootstrapLaw_eq_map_uniformOn (n : ℕ) [NeZero n] (k : ℕ) (K : Finset ι)
    (u : Fin n → ι → ℝ) :
    bootstrapLaw (Fin n)
        (fun uStar ↦ descOrderStat (fun j : K ↦ bootstrapTestStat n u uStar j.1) k) u =
      (uniformOn (Set.univ : Set (Fin n → Fin n))).map
        (fun sel ↦ descOrderStat (fun j : K ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1)
          k) := by
  rw [bootstrapLaw_def, bootstrapSampleLaw_eq_map_uniformOn]
  have hsel : Measurable (fun (sel : Fin n → Fin n) (i : Fin n) ↦ u (sel i)) :=
    measurable_of_finite _
  have hstat : Measurable fun uStar ↦
      descOrderStat (fun j : K ↦ bootstrapTestStat n u uStar j.1) k :=
    (measurable_descOrderStat_subtype K k).comp (measurable_bootstrapTestStat n u)
  rw [Measure.map_map hstat hsel]
  rfl

/-- Measurability of `bootstrapCriticalValue n α k · K` in the observed sample `u`. -/
@[fun_prop]
theorem measurable_bootstrapCriticalValue (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ) (K : Finset ι) :
    Measurable fun u : Fin n → ι → ℝ ↦ bootstrapCriticalValue n α k u K := by
  let ν : Measure (Fin n → Fin n) := uniformOn (Set.univ : Set (Fin n → Fin n))
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : (Fin n → ι → ℝ) → (Fin n → Fin n) → ℝ := fun u sel ↦
    descOrderStat (fun j : K ↦ bootstrapTestStat n u (fun i ↦ u (sel i)) j.1) k
  have hf_u : ∀ sel : Fin n → Fin n, Measurable (fun u ↦ f u sel) := by
    intro sel
    refine (measurable_descOrderStat_subtype K k).comp ?_
    have hpair : Measurable (fun u : Fin n → ι → ℝ ↦ (u, fun i : Fin n ↦ u (sel i))) :=
      measurable_id.prodMk (Measurable.of_eval fun i ↦ measurable_pi_apply (sel i))
    exact (measurable_bootstrapTestStat_prod n).comp hpair
  have hboot : ∀ u, bootstrapCriticalValue n α k u K = (ν.map (f u)).quantile (1 - α) := by
    intro u
    rw [bootstrapCriticalValue_def, bootstrapLaw_eq_map_uniformOn]
  simp_rw [hboot]
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have h1 : 1 < 1 - α := by linarith
    simp_rw [Measure.quantile_of_one_lt _ h1]
    exact measurable_const
  · have hq1 : ∀ u, (ν.map (f u)).quantile (1 - 0) =
        Finset.univ.sup' Finset.univ_nonempty (fun sel ↦ f u sel) := by
      intro u
      rw [sub_zero, Measure.quantile_def]
      have hset : {x : ℝ | 1 ≤ cdf (ν.map (f u)) x} =
          Set.Ici (Finset.univ.sup' Finset.univ_nonempty (fun sel ↦ f u sel)) := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_Ici, TauCeti.Probability.cdf_map_uniformOn_univ]
        have hpos : (0 : ℝ) < Fintype.card (Fin n → Fin n) :=
          Nat.cast_pos.mpr Fintype.card_pos
        rw [le_div_iff₀ hpos, one_mul, Nat.cast_le]
        constructor
        · intro hcard
          rw [Finset.sup'_le_iff]
          intro sel _
          have huniv : Finset.univ.filter (fun s : Fin n → Fin n ↦ f u s ≤ x) = Finset.univ :=
            Finset.eq_univ_of_card _
              (le_antisymm (Finset.card_filter_le _ _) hcard)
          have hmem : sel ∈ Finset.univ.filter (fun s : Fin n → Fin n ↦ f u s ≤ x) := by
            rw [huniv]; exact Finset.mem_univ sel
          exact (Finset.mem_filter.mp hmem).2
        · intro hx
          have hsub : Finset.univ ⊆
              Finset.univ.filter (fun s : Fin n → Fin n ↦ f u s ≤ x) := by
            intro sel _
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ sel,
              (Finset.le_sup' (fun s ↦ f u s) (Finset.mem_univ sel)).trans hx⟩
          simpa using Finset.card_le_card hsub
      rw [hset, csInf_Ici]
    have hsup : (fun u ↦ (ν.map (f u)).quantile (1 - 0)) =
        Finset.univ.sup' Finset.univ_nonempty (fun sel u ↦ f u sel) := by
      ext u
      rw [hq1 u, Finset.sup'_apply]
    rw [hsup]
    exact Finset.measurable_sup' Finset.univ_nonempty fun sel _ ↦ hf_u sel
  · rcases lt_or_ge α 1 with hα_lt1 | hα_ge1
    · refine measurable_of_Iic fun t ↦ ?_
      have hset : (fun u ↦ (ν.map (f u)).quantile (1 - α)) ⁻¹' Set.Iic t =
          {u | 1 - α ≤
            (∑ sel : Fin n → Fin n, if f u sel ≤ t then (1 : ℝ) else 0) /
              (Fintype.card (Fin n → Fin n) : ℝ)} := by
        ext u
        rw [Set.mem_preimage, Set.mem_Iic,
          Measure.quantile_le_iff _ (sub_pos.mpr hα_lt1) (sub_lt_self 1 hα_pos),
          TauCeti.Probability.cdf_map_uniformOn_univ, Finset.card_filter, Nat.cast_sum]
        simp
      rw [hset]
      refine measurableSet_le measurable_const ((Finset.measurable_fun_sum Finset.univ fun sel _ ↦
        Measurable.ite (measurableSet_le (hf_u sel) measurable_const) measurable_const
          measurable_const).div_const _)
    · have h1 : 1 - α ≤ 0 := by linarith
      simp_rw [Measure.quantile_of_nonpos _ h1]
      exact measurable_const

/-- The Romano–Wolf step-down rejection set using `sampleTestStat` and `bootstrapCriticalValue`.
-/
noncomputable def rejectionSet [Fintype ι] [DecidableEq ι] (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ)
    (u : Fin n → ι → ℝ) : Finset ι :=
  romanoWolfRejectionSet k (sampleTestStat n u) (bootstrapCriticalValue n α k u)

/-- Defining formula for `rejectionSet`. -/
theorem rejectionSet_def [Fintype ι] [DecidableEq ι] (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ)
    (u : Fin n → ι → ℝ) :
    rejectionSet n α k u =
      romanoWolfRejectionSet k (sampleTestStat n u) (bootstrapCriticalValue n α k u) := by
  dsimp only [rejectionSet]

/-- Measurability of `rejectionSet n α k`. -/
@[fun_prop]
theorem measurable_rejectionSet [Fintype ι] [DecidableEq ι] (n : ℕ) [NeZero n] (α : ℝ) (k : ℕ) :
    Measurable (rejectionSet n α k : (Fin n → ι → ℝ) → Finset ι) :=
  measurable_romanoWolfRejectionSet k (measurable_sampleTestStat n)
    fun K ↦ measurable_bootstrapCriticalValue n α k K

end Definitions

/-! ### 2. Structural Lemmas for True Nulls, Monotonicity, Moments, and Centering -/

section Structural

/-- Characterization of true null hypotheses `trueNulls (meanNonposNull n) (P.map U)` as indices
with nonpositive coordinate mean `∫ ω, U ω 0 j ∂P ≤ 0`. -/
theorem mem_trueNulls_meanNonposNull_iff {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P) (j : ι) :
    j ∈ trueNulls (meanNonposNull n) (P.map U) ↔ ∫ ω, U ω 0 j ∂P ≤ 0 := by
  have := hgauss.isProbabilityMeasure
  have hU : AEMeasurable U P := aemeasurable_pi_iff.mpr fun i ↦
    if hi : i = 0 then hi ▸ hgauss.aemeasurable else (hident i).aemeasurable
  have heval : Measurable (fun u : Fin n → ι → ℝ ↦ u 0 j) :=
    (measurable_pi_apply j).comp (measurable_pi_apply 0)
  have hprob : IsProbabilityMeasure (P.map U) := inferInstance
  have hint : Integrable (fun u : Fin n → ι → ℝ ↦ u 0 j) (P.map U) :=
    (integrable_map_measure heval.aestronglyMeasurable hU).mpr
      (hgauss.eval (X := fun l ω ↦ U ω 0 l) j).integrable
  rw [mem_trueNulls_iff, mem_meanNonposNull_iff,
    integral_map hU heval.aestronglyMeasurable]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hprob, hint, h⟩⟩

/-- Subset monotonicity of the bootstrap quantile critical value `bootstrapCriticalValue`. -/
theorem bootstrapCriticalValue_mono {ι : Type*} {n : ℕ} [NeZero n] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) {k : ℕ} (hk₁ : 1 ≤ k) (u : Fin n → ι → ℝ)
    {K₁ K₂ : Finset ι} (hK : K₁ ⊆ K₂) (hkK₁ : k ≤ #K₁) :
    bootstrapCriticalValue n α k u K₁ ≤ bootstrapCriticalValue n α k u K₂ :=
  quantile_map_descOrderStat_subtype_mono (bootstrapSampleLaw (Fin n) u) hK hk₁ hkK₁
    (measurable_bootstrapTestStat n u) (sub_pos.mpr hα₁) (sub_lt_self 1 hα₀)

/-- For i.i.d. jointly Gaussian sample vectors `U ω 0, ..., U ω (n - 1)`, the normalized sum
`sampleTestStat n (U ω)` is jointly Gaussian. -/
theorem sampleTestStat_hasGaussianLaw {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P) :
    HasGaussianLaw (fun ω ↦ sampleTestStat n (U ω)) P := by
  let _ := Fintype.ofFinite ι
  have := hgauss.isGaussian_map
  have hG : ∀ i : Fin n, HasGaussianLaw (fun ω ↦ U ω i) P := fun i ↦ (hident i).hasGaussianLaw
  have hsum : HasGaussianLaw (fun ω ↦ ∑ i : Fin n, U ω i) P := hind.hasGaussianLaw_fun_sum hG
  have hsmul := hsum.fun_smul ((n : ℝ) ^ (-(1 / 2 : ℝ)))
  convert hsmul using 1
  ext ω j
  simp [sampleTestStat_def, Finset.sum_apply]

/-- For i.i.d. jointly Gaussian sample vectors `U`, the covariance between coordinates `j` and `l`
of `sampleTestStat n (U ω)` equals the single-observation covariance `cov[U · 0 j, U · 0 l; P]`.
-/
theorem sampleTestStat_covariance_eq {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P) (j l : ι) :
    cov[fun ω ↦ sampleTestStat n (U ω) j, fun ω ↦ sampleTestStat n (U ω) l; P] =
      cov[fun ω ↦ U ω 0 j, fun ω ↦ U ω 0 l; P] := by
  let _ := Fintype.ofFinite ι
  have := hgauss.isProbabilityMeasure
  have := hgauss.isGaussian_map
  have hG : ∀ i : Fin n, HasGaussianLaw (fun ω ↦ U ω i) P := fun i ↦ (hident i).hasGaussianLaw
  have hmem : ∀ (i : Fin n) (m : ι), MemLp (fun ω ↦ U ω i m) 2 P := fun i m ↦
    ((hG i).eval (X := fun m ω ↦ U ω i m) m).memLp_two
  simp_rw [sampleTestStat_def, covariance_const_mul_left, covariance_const_mul_right]
  rw [covariance_fun_sum_fun_sum (fun i ↦ hmem i j) (fun i' ↦ hmem i' l)]
  have hdiag : ∀ i : Fin n,
      ∑ i' : Fin n, cov[fun ω ↦ U ω i j, fun ω ↦ U ω i' l; P] =
        cov[fun ω ↦ U ω 0 j, fun ω ↦ U ω 0 l; P] := by
    intro i
    rw [Finset.sum_eq_single i]
    · have haes_j : AEStronglyMeasurable (fun x : ι → ℝ ↦ x j) (P.map (fun ω ↦ U ω i)) :=
        (measurable_pi_apply j).aestronglyMeasurable
      have haes_l : AEStronglyMeasurable (fun x : ι → ℝ ↦ x l) (P.map (fun ω ↦ U ω i)) :=
        (measurable_pi_apply l).aestronglyMeasurable
      have hcov_i := covariance_map haes_j haes_l (hident i).aemeasurable
      rw [(hident i).map_eq] at hcov_i
      have hcov_0 := covariance_map
        (measurable_pi_apply j).aestronglyMeasurable
        (measurable_pi_apply l).aestronglyMeasurable hgauss.aemeasurable
      exact hcov_i.symm.trans hcov_0
    · intro i' _ hii'
      have hind_ii' : (fun ω ↦ U ω i j) ⟂ᵢ[P] (fun ω ↦ U ω i' l) :=
        (hind.indepFun hii'.symm).comp (measurable_pi_apply j) (measurable_pi_apply l)
      exact hind_ii'.covariance_eq_zero (hmem i j) (hmem i' l)
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hdiag, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hscale :
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ)) = 1 := by
    calc (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ))
        = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))) * (n : ℝ) := by ring
      _ = (n : ℝ) ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) * (n : ℝ) := by
          rw [← Real.rpow_add hn]
      _ = (n : ℝ) ^ (-1 : ℝ) * (n : ℝ) := by norm_num
      _ = (n : ℝ)⁻¹ * (n : ℝ) := by rw [Real.rpow_neg_one]
      _ = 1 := inv_mul_cancel₀ hn.ne'
  calc (n : ℝ) ^ (-(1 / 2 : ℝ)) *
        ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) * cov[fun ω ↦ U ω 0 j, fun ω ↦ U ω 0 l; P]))
      = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ))) *
          cov[fun ω ↦ U ω 0 j, fun ω ↦ U ω 0 l; P] := by ring
    _ = cov[fun ω ↦ U ω 0 j, fun ω ↦ U ω 0 l; P] := by rw [hscale, one_mul]

/-- If each marginal variance of `U · 0` is `1`, then each marginal variance of
`sampleTestStat n (U ·)` is `1`. -/
theorem sampleTestStat_variance_eq_one {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P)
    (hvar : ∀ j : ι, Var[fun ω ↦ U ω 0 j; P] = 1) (j : ι) :
    Var[fun ω ↦ sampleTestStat n (U ω) j; P] = 1 := by
  let _ := Fintype.ofFinite ι
  have hT := sampleTestStat_hasGaussianLaw hind hident hgauss
  have hTj : AEMeasurable (fun ω ↦ sampleTestStat n (U ω) j) P :=
    (hT.eval (X := fun m ω ↦ sampleTestStat n (U ω) m) j).aemeasurable
  have hUj : AEMeasurable (fun ω ↦ U ω 0 j) P :=
    (hgauss.eval (X := fun m ω ↦ U ω 0 m) j).aemeasurable
  rw [← covariance_self hTj, sampleTestStat_covariance_eq hind hident hgauss j j,
    covariance_self hUj, hvar j]

/-- The centered law of `sampleTestStat n (U ·)` coincides with the centered law of `U · 0`. -/
theorem map_sampleTestStat_sub_mean_eq {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P) :
    P.map (fun ω j ↦ sampleTestStat n (U ω) j - ∫ ω', sampleTestStat n (U ω') j ∂P) =
      P.map (fun ω j ↦ U ω 0 j - ∫ ω', U ω' 0 j ∂P) := by
  let _ := Fintype.ofFinite ι
  have := hgauss.isProbabilityMeasure
  have hT := sampleTestStat_hasGaussianLaw hind hident hgauss
  set μT : ι → ℝ := fun j ↦ ∫ ω', sampleTestStat n (U ω') j ∂P
  set μU : ι → ℝ := fun j ↦ ∫ ω', U ω' 0 j ∂P
  set XT : Ω → ι → ℝ := fun ω j ↦ sampleTestStat n (U ω) j - μT j
  set XU : Ω → ι → ℝ := fun ω j ↦ U ω 0 j - μU j
  have hXT_aem : AEMeasurable XT P :=
    (continuous_id.sub continuous_const).measurable.comp_aemeasurable hT.aemeasurable
  have hXU_aem : AEMeasurable XU P :=
    (continuous_id.sub continuous_const).measurable.comp_aemeasurable hgauss.aemeasurable
  have hXT_gauss : HasGaussianLaw XT P := by
    have hmap : P.map XT = (P.map (fun ω ↦ sampleTestStat n (U ω))).map (fun x ↦ x - μT) :=
      (AEMeasurable.map_map_of_aemeasurable
        (continuous_id.sub continuous_const).measurable.aemeasurable hT.aemeasurable).symm
    refine ⟨hXT_aem, ?_⟩
    rw [hmap]
    have := hT.isGaussian_map
    infer_instance
  have hXU_gauss : HasGaussianLaw XU P := by
    have hmap : P.map XU = (P.map (fun ω ↦ U ω 0)).map (fun x ↦ x - μU) :=
      (AEMeasurable.map_map_of_aemeasurable
        (continuous_id.sub continuous_const).measurable.aemeasurable hgauss.aemeasurable).symm
    refine ⟨hXU_aem, ?_⟩
    rw [hmap]
    have := hgauss.isGaussian_map
    infer_instance
  apply (MeasurableEquiv.toLp 2 (ι → ℝ)).map_measurableEquiv_injective
  rw [MeasurableEquiv.coe_toLp, ← PiLp.coe_symm_continuousLinearEquiv 2 ℝ]
  have hLpT : (P.map XT).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm =
      P.map (fun ω ↦ WithLp.toLp 2 (XT ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hXT_aem]
    rfl
  have hLpU : (P.map XU).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm =
      P.map (fun ω ↦ WithLp.toLp 2 (XU ω)) := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hXU_aem]
    rfl
  have := hXT_gauss.isGaussian_map
  have := hXU_gauss.isGaussian_map
  change ((P.map XT).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm) =
    ((P.map XU).map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm)
  rw [hLpT, hLpU]
  have hG_LpT : IsGaussian (P.map fun ω ↦ WithLp.toLp 2 (XT ω)) := by
    rw [← hLpT]; infer_instance
  have hG_LpU : IsGaussian (P.map fun ω ↦ WithLp.toLp 2 (XU ω)) := by
    rw [← hLpU]; infer_instance
  apply IsGaussian.ext
  · have hmean_eq : ∀ {Y : Ω → ι → ℝ} (hY : HasGaussianLaw Y P),
        (P.map (fun ω ↦ WithLp.toLp 2 (fun j ↦ Y ω j - ∫ ω', Y ω' j ∂P)))[id] = 0 := by
      intro Y hY
      let μY : ι → ℝ := fun j ↦ ∫ ω', Y ω' j ∂P
      let Z : Ω → ι → ℝ := fun ω j ↦ Y ω j - μY j
      have hZ_aem : AEMeasurable Z P :=
        (continuous_id.sub continuous_const).measurable.comp_aemeasurable hY.aemeasurable
      have hZ_int : Integrable Z P := hY.integrable.sub (integrable_const μY)
      have hZ_zero : ∫ ω, Z ω ∂P = 0 := by
        ext j
        let πj : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
        change πj (∫ ω, Z ω ∂P) = 0
        rw [← πj.integral_comp_comm hZ_int]
        have hYj_int : Integrable (fun ω ↦ Y ω j) P :=
          (hY.eval (X := fun m ω ↦ Y ω m) j).integrable
        simp only [πj, ContinuousLinearMap.proj_apply, Z]
        rw [integral_sub hYj_int (integrable_const (μY j)), integral_const, probReal_univ,
          one_smul, sub_self]
      let e : (ι → ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.toContinuousLinearMap
      have hZ_Lp_aem : AEMeasurable (fun ω ↦ e (Z ω)) P :=
        e.continuous.measurable.comp_aemeasurable hZ_aem
      change ∫ x, x ∂(P.map fun ω ↦ e (Z ω)) = 0
      rw [← Function.id_def, integral_map hZ_Lp_aem aestronglyMeasurable_id]
      simp only [id_eq]
      rw [e.integral_comp_comm hZ_int, hZ_zero, map_zero]
    exact (hmean_eq hT).trans (hmean_eq hgauss).symm
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_of_isSymm isPosSemidef_covarianceBilin.isSymm
      isPosSemidef_covarianceBilin.isSymm fun z ↦ ?_
    simp only [ContinuousLinearMap.toBilinForm_apply]
    rw [covarianceBilin_apply_pi (fun j ↦ (hXT_gauss.eval (X := fun m ω ↦ XT ω m) j).memLp_two),
      covarianceBilin_apply_pi (fun j ↦ (hXU_gauss.eval (X := fun m ω ↦ XU ω m) j).memLp_two)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hTj_int : Integrable (fun ω ↦ sampleTestStat n (U ω) j) P :=
      (hT.eval (X := fun m ω ↦ sampleTestStat n (U ω) m) j).integrable
    have hTl_int : Integrable (fun ω ↦ sampleTestStat n (U ω) l) P :=
      (hT.eval (X := fun m ω ↦ sampleTestStat n (U ω) m) l).integrable
    have hUj_int : Integrable (fun ω ↦ U ω 0 j) P :=
      (hgauss.eval (X := fun m ω ↦ U ω 0 m) j).integrable
    have hUl_int : Integrable (fun ω ↦ U ω 0 l) P :=
      (hgauss.eval (X := fun m ω ↦ U ω 0 m) l).integrable
    have hcovT : cov[fun ω ↦ XT ω j, fun ω ↦ XT ω l; P] =
        cov[fun ω ↦ sampleTestStat n (U ω) j, fun ω ↦ sampleTestStat n (U ω) l; P] := by
      dsimp only [XT]
      rw [covariance_sub_const_left hTj_int, covariance_sub_const_right hTl_int]
    have hcovU : cov[fun ω ↦ XU ω j, fun ω ↦ XU ω l; P] =
        cov[fun ω ↦ U ω 0 j, fun ω ↦ U ω 0 l; P] := by
      dsimp only [XU]
      rw [covariance_sub_const_left hUj_int, covariance_sub_const_right hUl_int]
    rw [hcovT, hcovU, sampleTestStat_covariance_eq hind hident hgauss j l]

/-- Exact equality between the centered `ℓ^∞` norm expectation of `sampleTestStat n (U ·)` and
that of a single observation `U · 0` (holding for arbitrary mean `μ`). -/
theorem integral_norm_sub_mean_sampleTestStat_eq {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P) :
    ∫ ω, ‖fun j ↦ sampleTestStat n (U ω) j - ∫ ω', sampleTestStat n (U ω') j ∂P‖ ∂P =
      ∫ ω, ‖fun j ↦ U ω 0 j - ∫ ω', U ω' 0 j ∂P‖ ∂P := by
  have hT := sampleTestStat_hasGaussianLaw hind hident hgauss
  have hXT_aem : AEMeasurable
      (fun ω j ↦ sampleTestStat n (U ω) j - ∫ ω', sampleTestStat n (U ω') j ∂P) P :=
    (continuous_id.sub continuous_const).measurable.comp_aemeasurable hT.aemeasurable
  have hXU_aem : AEMeasurable (fun ω j ↦ U ω 0 j - ∫ ω', U ω' 0 j ∂P) P :=
    (continuous_id.sub continuous_const).measurable.comp_aemeasurable hgauss.aemeasurable
  calc ∫ ω, ‖fun j ↦ sampleTestStat n (U ω) j -
          ∫ ω', sampleTestStat n (U ω') j ∂P‖ ∂P
      = ∫ x : ι → ℝ, ‖x‖ ∂(P.map fun ω j ↦
          sampleTestStat n (U ω) j - ∫ ω', sampleTestStat n (U ω') j ∂P) :=
        (integral_map hXT_aem continuous_norm.measurable.aestronglyMeasurable).symm
    _ = ∫ x : ι → ℝ, ‖x‖ ∂(P.map fun ω j ↦ U ω 0 j - ∫ ω', U ω' 0 j ∂P) := by
        rw [map_sampleTestStat_sub_mean_eq hind hident hgauss]
    _ = ∫ ω, ‖fun j ↦ U ω 0 j - ∫ ω', U ω' 0 j ∂P‖ ∂P :=
        integral_map hXU_aem continuous_norm.measurable.aestronglyMeasurable

/-- Centering bound for `sampleTestStat n (U ·)` in terms of `∫ ω, ‖U ω 0‖ ∂P`. -/
theorem integral_norm_sub_mean_sampleTestStat_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P) :
    ∫ ω, ‖fun j ↦ sampleTestStat n (U ω) j - ∫ ω', sampleTestStat n (U ω') j ∂P‖ ∂P ≤
      ∫ ω, ‖U ω 0‖ ∂P := by
  rw [integral_norm_sub_mean_sampleTestStat_eq hind hident hgauss]
  exact integral_norm_sub_mean_le_integral_norm hgauss

end Structural

/-! ### 3. Main Multiple-Testing `k-FWER` Control Theorems -/

section MainTheorems

/-- Specialization of the Romano–Wolf step-down bound to `meanNonposNull`, `sampleTestStat`,
and `bootstrapCriticalValue`. -/
theorem kFWER_rejectionSet_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    {n : ℕ} [NeZero n] {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → Fin n → ι → ℝ}
    (hU : AEMeasurable U P) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {k : ℕ} (hk₁ : 1 ≤ k) :
    kFWER (meanNonposNull n) (P.map U) k (rejectionSet n α k) ≤
      P.real {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) <
        descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
          sampleTestStat n (U ω) j.1) k} := by
  by_cases hlt : #(trueNulls (meanNonposNull n) (P.map U)) < k
  · rw [kFWER_eq_zero_of_card_trueNulls_lt _ _ hlt]
    exact measureReal_nonneg
  · have hkI : k ≤ #(trueNulls (meanNonposNull n) (P.map U)) := Nat.le_of_not_lt hlt
    have hmono : ∀ (u : Fin n → ι → ℝ) (K : Finset ι),
        trueNulls (meanNonposNull n) (P.map U) ⊆ K → k ≤ #K →
          bootstrapCriticalValue n α k u (trueNulls (meanNonposNull n) (P.map U)) ≤
            bootstrapCriticalValue n α k u K :=
      fun u K hK _ ↦ bootstrapCriticalValue_mono hα₀ hα₁ hk₁ u hK hkI
    have hrw := kFWER_romanoWolfRejectionSet_le (meanNonposNull n) (P.map U) hk₁
      (sampleTestStat n) (bootstrapCriticalValue n α k) hmono
    have hm : MeasurableSet
        {u : Fin n → ι → ℝ |
          bootstrapCriticalValue n α k u (trueNulls (meanNonposNull n) (P.map U)) <
            descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
              sampleTestStat n u j.1) k} :=
      measurableSet_lt
        (measurable_bootstrapCriticalValue n α k (trueNulls (meanNonposNull n) (P.map U)))
        ((measurable_descOrderStat_subtype (trueNulls (meanNonposNull n) (P.map U)) k).comp
          (measurable_sampleTestStat n))
    change kFWER (meanNonposNull n) (P.map U) k (rejectionSet n α k) ≤ _
    rw [show rejectionSet n α k = fun u ↦
        romanoWolfRejectionSet k (sampleTestStat n u) (bootstrapCriticalValue n α k u) from
      funext (rejectionSet_def n α k)]
    refine hrw.trans_eq ?_
    exact map_measureReal_apply_of_aemeasurable hU hm

/-- Finite-sample upper bound on the probability that the true-null `k`-th largest statistic
equals or exceeds the bootstrap critical value when `k ≤ #I`. -/
theorem prob_descOrderStat_ge_bootstrapCriticalValue_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P)
    (hvar : ∀ j : ι, Var[fun ω ↦ U ω 0 j; P] = 1)
    {α γ δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {k : ℕ} (hk₁ : 1 ≤ k)
    (hkI : k ≤ #(trueNulls (meanNonposNull n) (P.map U)))
    (hdev : P.real {ω | γ ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : trueNulls (meanNonposNull n) (P.map U) ↦ sampleTestStat n (U ω') j.1) k).quantile
          (1 - α) -
        bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U))} ≤ δ) :
    P.real {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) ≤
        descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
          sampleTestStat n (U ω) j.1) k} ≤
      α + 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) + δ := by
  have := hgauss.isProbabilityMeasure
  let I : Finset ι := trueNulls (meanNonposNull n) (P.map U)
  let S : Ω → ℝ := fun ω ↦ descOrderStat (fun j : I ↦ sampleTestStat n (U ω) j.1) k
  let c : Ω → ℝ := fun ω ↦ bootstrapCriticalValue n α k (U ω) I
  let q : ℝ := (P.map S).quantile (1 - α)
  let β : Ω → ℝ := fun ω ↦ q - c ω
  have hU_aem : AEMeasurable U P := aemeasurable_pi_iff.mpr fun i ↦
    if hi : i = 0 then hi ▸ hgauss.aemeasurable else (hident i).aemeasurable
  have hS_aem : AEMeasurable S P :=
    ((measurable_descOrderStat_subtype I k).comp
      (measurable_sampleTestStat n)).comp_aemeasurable hU_aem
  have hq_tail : P.real {ω | q < S ω} ≤ α := by
    have hpre : {ω | q < S ω} = S ⁻¹' Set.Ioi q := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hS_aem measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
    have hle := Measure.le_cdf_quantile (P.map S) (sub_lt_self 1 hα₀)
    linarith
  have hneI : Nonempty I := Finset.Nonempty.to_subtype (Finset.card_pos.mp (hk₁.trans hkI))
  let T_I : Ω → I → ℝ := fun ω j ↦ sampleTestStat n (U ω) j.1
  have hT := sampleTestStat_hasGaussianLaw hind hident hgauss
  let L_I : (ι → ℝ) →L[ℝ] (I → ℝ) :=
    ContinuousLinearMap.pi fun j : I ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j.1
  have hT_I : HasGaussianLaw T_I P := hT.map L_I
  have hvar_I : ∀ j : I, Var[fun ω ↦ T_I ω j; P] = 1 := fun j ↦
    sampleTestStat_variance_eq_one hind hident hgauss hvar j.1
  have hanti : P.real {ω | S ω ∈ Set.Icc (q - γ) ((q - γ) + γ)} ≤
      (k : ℝ) * γ * (1 + ∫ ω, ‖fun j : I ↦ T_I ω j - ∫ ω', T_I ω' j ∂P‖ ∂P) :=
    measureReal_descOrderStat_mem_Icc_le_sub_mean hk₁ (by simpa using hkI) hT_I hvar_I (q - γ) hγ
  have hnorm_le :
      ∫ ω, ‖fun j : I ↦ T_I ω j - ∫ ω', T_I ω' j ∂P‖ ∂P ≤ ∫ ω, ‖U ω 0‖ ∂P := by
    have hmono :
        ∫ ω, ‖fun j : I ↦ T_I ω j - ∫ ω', T_I ω' j ∂P‖ ∂P ≤
          ∫ ω, ‖fun j : ι ↦
            sampleTestStat n (U ω) j - ∫ ω', sampleTestStat n (U ω') j ∂P‖ ∂P := by
      refine integral_mono (integrable_norm_sub hT_I _) (integrable_norm_sub hT _) fun ω ↦ ?_
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
      intro j
      rw [Real.norm_eq_abs]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm
        (fun l : ι ↦ sampleTestStat n (U ω) l - ∫ ω', sampleTestStat n (U ω') l ∂P) j.1
    exact hmono.trans (integral_norm_sub_mean_sampleTestStat_le hind hident hgauss)
  have hint_nn : 0 ≤ ∫ ω, ‖U ω 0‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg _
  have hterm_nn : 0 ≤ (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hγ) (by linarith)
  have hanti' : P.real {ω | S ω ∈ Set.Icc (q - γ) ((q - γ) + γ)} ≤
      2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) := by
    have h1 : (k : ℝ) * γ * (1 + ∫ ω, ‖fun j : I ↦ T_I ω j - ∫ ω', T_I ω' j ∂P‖ ∂P) ≤
        (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg k) hγ)
    linarith [hanti.trans h1]
  have hsub : {ω | c ω ≤ S ω} ⊆
      ({ω | S ω ∈ Set.Icc (q - γ) ((q - γ) + γ)} ∪ {ω | q < S ω}) ∪ {ω | γ ≤ β ω} := by
    intro ω hω
    by_cases hβ : γ ≤ β ω
    · exact Or.inr hβ
    · refine Or.inl ?_
      rcases lt_or_ge q (S ω) with hqS | hSq
      · exact Or.inr hqS
      · refine Or.inl ⟨?_, ?_⟩
        · have h1 : β ω < γ := lt_of_not_ge hβ
          have h2 : c ω ≤ S ω := hω
          dsimp only [β] at h1
          linarith
        · linarith
  have hprob : P.real {ω | c ω ≤ S ω} ≤
      (P.real {ω | S ω ∈ Set.Icc (q - γ) ((q - γ) + γ)} + P.real {ω | q < S ω}) +
        P.real {ω | γ ≤ β ω} := by
    calc P.real {ω | c ω ≤ S ω}
        ≤ P.real (({ω | S ω ∈ Set.Icc (q - γ) ((q - γ) + γ)} ∪ {ω | q < S ω}) ∪
            {ω | γ ≤ β ω}) := measureReal_mono hsub
      _ ≤ P.real ({ω | S ω ∈ Set.Icc (q - γ) ((q - γ) + γ)} ∪ {ω | q < S ω}) +
            P.real {ω | γ ≤ β ω} := measureReal_union_le _ _
      _ ≤ (P.real {ω | S ω ∈ Set.Icc (q - γ) ((q - γ) + γ)} + P.real {ω | q < S ω}) +
            P.real {ω | γ ≤ β ω} := add_le_add (measureReal_union_le _ _) le_rfl
  have hdev' : P.real {ω | γ ≤ β ω} ≤ δ := hdev
  have h0δ : 0 ≤ δ := hδ
  linarith

/-- Strict-inequality finite-sample upper bound on
`P.real {ω | c_I ω < descOrderStat (fun j : I ↦ T ω j.1) k}` holding unconditionally without
assuming `k ≤ #I`. -/
theorem prob_descOrderStat_gt_bootstrapCriticalValue_le {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P)
    (hvar : ∀ j : ι, Var[fun ω ↦ U ω 0 j; P] = 1)
    {α γ δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {k : ℕ} (hk₁ : 1 ≤ k)
    (hdev : P.real {ω | γ ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : trueNulls (meanNonposNull n) (P.map U) ↦ sampleTestStat n (U ω') j.1) k).quantile
          (1 - α) -
        bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U))} ≤ δ) :
    P.real {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) <
        descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
          sampleTestStat n (U ω) j.1) k} ≤
      α + 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) + δ := by
  by_cases hlt : #(trueNulls (meanNonposNull n) (P.map U)) < k
  · have hempty :
        {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) <
          descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
            sampleTestStat n (U ω) j.1) k} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      have hgt : Fintype.card (trueNulls (meanNonposNull n) (P.map U)) < k := by simpa using hlt
      have hS0 : descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
          sampleTestStat n (U ω) j.1) k = 0 := by
        rw [descOrderStat_of_gt_card _ hgt]
        rfl
      have hc0 : bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) =
          0 := by
        rw [bootstrapCriticalValue_def, bootstrapLaw_eq_map_uniformOn]
        have hf0 : (fun sel : Fin n → Fin n ↦
            descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
              bootstrapTestStat n (U ω) (fun i ↦ U ω (sel i)) j.1) k) = fun _ ↦ 0 := by
          ext sel
          rw [descOrderStat_of_gt_card _ hgt]
          rfl
        have hν : IsProbabilityMeasure (uniformOn (Set.univ : Set (Fin n → Fin n))) :=
          isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
        rw [hf0, Measure.map_const, measure_univ, one_smul]
        have hset : {x : ℝ | 1 - α ≤ cdf (Measure.dirac 0) x} = Set.Ici 0 := by
          ext x
          rw [Set.mem_ofPred_eq, Set.mem_Ici, cdf_eq_real, measureReal_def,
            Measure.dirac_apply' _ measurableSet_Iic]
          by_cases hx : 0 ≤ x
          · simp [hx, hα₀.le]
          · simp [hx]
            linarith
        rw [Measure.quantile_def, hset, csInf_Ici]
      rw [hS0, hc0]
    rw [hempty, measureReal_empty]
    have hint_nn : 0 ≤ ∫ ω, ‖U ω 0‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg _
    have hterm_nn : 0 ≤ 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hγ) (by linarith)
    linarith
  · have := hgauss.isProbabilityMeasure
    have hsub :
        {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) <
          descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
            sampleTestStat n (U ω) j.1) k} ⊆
        {ω | bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) ≤
          descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
            sampleTestStat n (U ω) j.1) k} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      exact le_of_lt hω
    calc P.real {ω |
          bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) <
            descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
              sampleTestStat n (U ω) j.1) k}
        ≤ P.real {ω |
            bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U)) ≤
              descOrderStat (fun j : trueNulls (meanNonposNull n) (P.map U) ↦
                sampleTestStat n (U ω) j.1) k} :=
          measureReal_mono hsub
      _ ≤ α + 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) + δ :=
          prob_descOrderStat_ge_bootstrapCriticalValue_le hind hident hgauss hvar
            hα₀ hα₁ hγ hδ hk₁ (Nat.le_of_not_lt hlt) hdev

/-- Finite-sample `k-FWER` upper bound for the Romano–Wolf step-down bootstrap procedure on i.i.d.
jointly Gaussian vectors with unit marginal variances and one-sided nonpositive-mean nulls. -/
theorem kFWER_rejectionSet_bound {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {n : ℕ} [NeZero n] {P : Measure Ω} {U : Ω → Fin n → ι → ℝ}
    (hind : iIndepFun (fun i ω ↦ U ω i) P)
    (hident : ∀ i : Fin n, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P)
    (hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P)
    (hvar : ∀ j : ι, Var[fun ω ↦ U ω 0 j; P] = 1)
    {α γ δ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    {k : ℕ} (hk₁ : 1 ≤ k)
    (hdev : P.real {ω | γ ≤
      (P.map fun ω' ↦ descOrderStat
        (fun j : trueNulls (meanNonposNull n) (P.map U) ↦ sampleTestStat n (U ω') j.1) k).quantile
          (1 - α) -
        bootstrapCriticalValue n α k (U ω) (trueNulls (meanNonposNull n) (P.map U))} ≤ δ) :
    kFWER (meanNonposNull n) (P.map U) k (rejectionSet n α k) ≤
      α + 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) + δ := by
  have := hgauss.isProbabilityMeasure
  have hU_aem : AEMeasurable U P := aemeasurable_pi_iff.mpr fun i ↦
    if hi : i = 0 then hi ▸ hgauss.aemeasurable else (hident i).aemeasurable
  by_cases hlt : #(trueNulls (meanNonposNull n) (P.map U)) < k
  · rw [kFWER_eq_zero_of_card_trueNulls_lt _ _ hlt]
    have hint_nn : 0 ≤ ∫ ω, ‖U ω 0‖ ∂P := integral_nonneg fun ω ↦ norm_nonneg _
    have hterm_nn : 0 ≤ 2 * (k : ℝ) * γ * (1 + ∫ ω, ‖U ω 0‖ ∂P) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg k)) hγ) (by linarith)
    linarith
  · exact (kFWER_rejectionSet_le hU_aem hα₀ hα₁ hk₁).trans
      (prob_descOrderStat_gt_bootstrapCriticalValue_le hind hident hgauss hvar
        hα₀ hα₁ hγ hδ hk₁ hdev)

end MainTheorems

/-! ### 4. Concrete Non-Vacuity Intended-Domain Witness -/

section Witness

private theorem descOrderStat_subtype_congr {ι : Type*} {K₁ K₂ : Finset ι} (h : K₁ = K₂)
    (k : ℕ) (T : ι → ℝ) :
    descOrderStat (fun j : K₁ ↦ T j.1) k = descOrderStat (fun j : K₂ ↦ T j.1) k := by
  cases h
  rfl

private theorem descOrderStat_singleton_one_finTwo (T : Fin 2 → ℝ) :
    descOrderStat (fun j : ({1} : Finset (Fin 2)) ↦ T j.1) 1 = T 1 := by
  have : Nonempty ({1} : Finset (Fin 2)) := ⟨⟨1, Finset.mem_singleton_self 1⟩⟩
  rw [descOrderStat_one]
  refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_)
    (Finset.le_sup' (fun j : ({1} : Finset (Fin 2)) ↦ T j.1)
      (Finset.mem_univ ⟨1, Finset.mem_singleton_self 1⟩))
  have hj : j.1 = 1 := Finset.mem_singleton.mp j.2
  rw [hj]

private theorem bootstrapCriticalValue_finTwo_singleton_one (u : Fin 2 → Fin 2 → ℝ) :
    bootstrapCriticalValue 2 (1 / 2) 1 u ({1} : Finset (Fin 2)) = 0 := by
  let ν : Measure (Fin 2 → Fin 2) := uniformOn (Set.univ : Set (Fin 2 → Fin 2))
  have hν : IsProbabilityMeasure ν :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let f : (Fin 2 → Fin 2) → ℝ := fun sel ↦
    descOrderStat (fun j : ({1} : Finset (Fin 2)) ↦
      bootstrapTestStat 2 u (fun i ↦ u (sel i)) j.1) 1
  have hboot : bootstrapCriticalValue 2 (1 / 2) 1 u ({1} : Finset (Fin 2)) =
      (ν.map f).quantile (1 - 1 / 2) := by
    rw [bootstrapCriticalValue_def, bootstrapLaw_eq_map_uniformOn]
  let d : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u 0 1 - u 1 1)
  have hf_val : ∀ sel : Fin 2 → Fin 2,
      f sel = (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (u (sel 0) 1 + u (sel 1) 1 - (u 0 1 + u 1 1)) := by
    intro sel
    dsimp only [f]
    rw [descOrderStat_singleton_one_finTwo, bootstrapTestStat_def]
    simp only [Fin.sum_univ_two, Nat.cast_ofNat]
    ring
  have h00 : f ![0, 0] = d := by
    rw [hf_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, d]
    ring
  have h11 : f ![1, 1] = -d := by
    rw [hf_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, d]
    ring
  have h01 : f ![0, 1] = 0 := by
    rw [hf_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have h10 : f ![1, 0] = 0 := by
    rw [hf_val]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hset : {x : ℝ | 1 - 1 / 2 ≤ cdf (ν.map f) x} = Set.Ici (0 : ℝ) := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_Ici, TauCeti.Probability.cdf_map_uniformOn_univ]
    have hcard_tot : (Fintype.card (Fin 2 → Fin 2) : ℝ) = 4 := by norm_num
    have hsum_ind :
        (#(Finset.univ.filter fun sel : Fin 2 → Fin 2 ↦ f sel ≤ x) : ℝ) =
          ∑ sel : Fin 2 → Fin 2, (if f sel ≤ x then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      simp
    have hsum4 :
        (∑ sel : Fin 2 → Fin 2, (if f sel ≤ x then (1 : ℝ) else 0)) =
          (if d ≤ x then (1 : ℝ) else 0) + (if (0 : ℝ) ≤ x then 1 else 0) +
            ((if (0 : ℝ) ≤ x then 1 else 0) + (if -d ≤ x then 1 else 0)) := by
      let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
        { toFun := fun sel ↦ (sel 0, sel 1)
          invFun := fun p ↦ ![p.1, p.2]
          left_inv := fun sel ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun p ↦ by ext <;> rfl }
      rw [Fintype.sum_equiv e _ (fun p : Fin 2 × Fin 2 ↦ if f ![p.1, p.2] ≤ x then (1 : ℝ) else 0)
        (fun sel ↦ by simp [e, show ![sel 0, sel 1] = sel by ext i; fin_cases i <;> rfl]),
        Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, h00, h01, h10, h11]
    rw [hcard_tot, hsum_ind, hsum4]
    constructor
    · intro hle
      by_contra hlt
      rw [not_le] at hlt
      have h0x : ¬ (0 : ℝ) ≤ x := not_le.mpr hlt
      have hnotboth : ¬ (d ≤ x ∧ -d ≤ x) := fun h ↦ by linarith
      have hsum_le1 :
          (if d ≤ x then (1 : ℝ) else 0) + (if (0 : ℝ) ≤ x then 1 else 0) +
            ((if (0 : ℝ) ≤ x then 1 else 0) + (if -d ≤ x then 1 else 0)) ≤ 1 := by
        by_cases hd1 : d ≤ x <;> by_cases hd2 : -d ≤ x
        · exact absurd ⟨hd1, hd2⟩ hnotboth
        · simp [h0x, hd1, hd2]
        · simp [h0x, hd1, hd2]
        · simp [h0x, hd1, hd2]
      linarith
    · intro hx
      have hd1_nn : (0 : ℝ) ≤ if d ≤ x then 1 else 0 := by split_ifs <;> norm_num
      have hd2_nn : (0 : ℝ) ≤ if -d ≤ x then 1 else 0 := by split_ifs <;> norm_num
      simp only [hx, ↓reduceIte]
      linarith
  rw [hboot, Measure.quantile_def, hset, csInf_Ici]

/-- Concrete intended-domain non-vacuity witness on `n = 2`, `ι = Fin 2`, `k = 1`, `α = 1 / 2`,
`γ = 1 / 10`, `δ = 0`, with non-diagonal covariance `S 0 1 = 1 / 2 ≠ 0`, unit marginal variances,
mean `μ = (2, 0)` (so `trueNulls = {1}`), verifying all hypotheses and the conclusion of
`kFWER_rejectionSet_bound`. -/
theorem multipleTestingWitness_finTwo :
    ∃ (P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)))
      (U : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      iIndepFun (fun i ω ↦ U ω i) P ∧
      (∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P) ∧
      HasGaussianLaw (fun ω ↦ U ω 0) P ∧
      (∀ j : Fin 2, Var[fun ω ↦ U ω 0 j; P] = 1) ∧
      cov[fun ω ↦ U ω 0 0, fun ω ↦ U ω 0 1; P] = 1 / 2 ∧
      (∫ ω, U ω 0 0 ∂P = 2) ∧ (∫ ω, U ω 0 1 ∂P = 0) ∧
      trueNulls (meanNonposNull 2) (P.map U) = {1} ∧
      (∀ ω, bootstrapCriticalValue 2 (1 / 2) 1 (U ω) {1} = 0) ∧
      (P.map fun ω' ↦ descOrderStat
        (fun j : ({1} : Finset (Fin 2)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 2) =
        0 ∧
      P.real {ω | (1 / 10 : ℝ) ≤
        (P.map fun ω' ↦ descOrderStat (fun j : trueNulls (meanNonposNull 2) (P.map U) ↦
          sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 2) -
        bootstrapCriticalValue 2 (1 / 2) 1 (U ω) (trueNulls (meanNonposNull 2) (P.map U))} ≤ 0 ∧
      kFWER (meanNonposNull 2) (P.map U) 1 (rejectionSet 2 (1 / 2) 1) ≤
        (1 / 2 : ℝ) + 2 * (1 : ℝ) * (1 / 10 : ℝ) * (1 + ∫ ω, ‖U ω 0‖ ∂P) + 0 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1 / 2, Real.sqrt 3 / 2]]
  let S : Matrix (Fin 2) (Fin 2) ℝ := B * B.transpose
  have hS : S.PosSemidef := by
    simpa [S, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose B
  have hS_entry : ∀ i j : Fin 2,
      S i j = B i 0 * B j 0 + B i 1 * B j 1 := fun i j ↦ by
    dsimp only [S]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [Matrix.transpose_apply]
  have hS00 : S 0 0 = 1 := by
    rw [hS_entry]
    simp [B]
  have hS11 : S 1 1 = 1 := by
    rw [hS_entry]
    simp only [B, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    linarith
  have hS01 : S 0 1 = 1 / 2 := by
    rw [hS_entry]
    simp [B]
  let μ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  let P : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
    Measure.pi fun _ : Fin 2 ↦ multivariateGaussian μ₀ S
  let U : (Fin 2 → EuclideanSpace ℝ (Fin 2)) → Fin 2 → Fin 2 → ℝ := fun ω i j ↦ (ω i).ofLp j
  have hP : IsProbabilityMeasure P := inferInstance
  have heval_mp : ∀ i : Fin 2,
      MeasurePreserving (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω i) P
        (multivariateGaussian μ₀ S) := fun i ↦
    measurePreserving_eval (fun _ : Fin 2 ↦ multivariateGaussian μ₀ S) i
  have hUi_meas : ∀ i : Fin 2, Measurable fun ω ↦ U ω i := fun i ↦
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous.measurable.comp
      (measurable_pi_apply i)
  have hind : iIndepFun (fun i ω ↦ U ω i) P := by
    have hX : ∀ i : Fin 2,
        AEMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp) (multivariateGaussian μ₀ S) :=
      fun _ ↦
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous.measurable.aemeasurable
    exact iIndepFun_pi hX
  have hmap_Ui : ∀ i : Fin 2,
      P.map (fun ω ↦ U ω i) = (multivariateGaussian μ₀ S).map WithLp.ofLp := by
    intro i
    have hof : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).continuous.measurable
    have hcomp :
        (fun ω ↦ U ω i) = WithLp.ofLp ∘ (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω i) :=
      rfl
    rw [hcomp, ← Measure.map_map hof (measurable_pi_apply i), (heval_mp i).map_eq]
  have hident : ∀ i : Fin 2, HasLaw (fun ω ↦ U ω i) (P.map (fun ω ↦ U ω 0)) P := fun i ↦
    { aemeasurable := (hUi_meas i).aemeasurable
      map_eq := (hmap_Ui i).trans (hmap_Ui 0).symm }
  have hgauss0 : HasGaussianLaw (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω 0) P :=
    (heval_mp 0).hasLaw.hasGaussianLaw
  have hgauss : HasGaussianLaw (fun ω ↦ U ω 0) P := by
    have hcomp : (fun ω ↦ U ω 0) =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)) ∘
          (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω 0) := rfl
    rw [hcomp]
    exact hgauss0.map (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have hvar : ∀ j : Fin 2, Var[fun ω ↦ U ω 0 j; P] = 1 := by
    intro j
    have hcomp : (fun ω ↦ U ω 0 j) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x j) ∘
          (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω 0) := rfl
    rw [hcomp, ← variance_map (by fun_prop) (heval_mp 0).measurable.aemeasurable,
      (heval_mp 0).map_eq, variance_eval_multivariateGaussian hS j]
    fin_cases j
    · exact hS00
    · exact hS11
  have hcov : cov[fun ω ↦ U ω 0 0, fun ω ↦ U ω 0 1; P] = 1 / 2 := by
    have hc0 : (fun ω ↦ U ω 0 0) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ∘
          (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω 0) := rfl
    have hc1 : (fun ω ↦ U ω 0 1) =
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ∘
          (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ ω 0) := rfl
    rw [hc0, hc1, ← covariance_map (by fun_prop) (by fun_prop)
        (heval_mp 0).measurable.aemeasurable,
      (heval_mp 0).map_eq, covariance_eval_multivariateGaussian hS 0 1, hS01]
  have hmean : ∀ j : Fin 2, ∫ ω, U ω 0 j ∂P = μ₀ j := by
    intro j
    let πj : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) j
    have heq : (fun ω : Fin 2 → EuclideanSpace ℝ (Fin 2) ↦ U ω 0 j) =
        fun ω ↦ πj (ω 0) := rfl
    rw [heq, ← integral_map (heval_mp 0).measurable.aemeasurable
        πj.continuous.aestronglyMeasurable,
      (heval_mp 0).map_eq,
      πj.integral_comp_id_comm
        (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian μ₀ S)).integrable,
      integral_id_multivariateGaussian]
    rfl
  have hmean0 : ∫ ω, U ω 0 0 ∂P = 2 := by rw [hmean 0]; rfl
  have hmean1 : ∫ ω, U ω 0 1 ∂P = 0 := by rw [hmean 1]; rfl
  have htrue : trueNulls (meanNonposNull 2) (P.map U) = {1} := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Finset.mem_singleton, Fin.reduceEq, iff_false]
      rw [mem_trueNulls_meanNonposNull_iff hident hgauss, hmean0]
      norm_num
    · simp only [Fin.mk_one, Finset.mem_singleton, iff_true]
      rw [mem_trueNulls_meanNonposNull_iff hident hgauss, hmean1]
  have hboot : ∀ ω, bootstrapCriticalValue 2 (1 / 2) 1 (U ω) {1} = 0 := fun ω ↦
    bootstrapCriticalValue_finTwo_singleton_one (U ω)
  have hq :
      (P.map fun ω' ↦ descOrderStat
        (fun j : ({1} : Finset (Fin 2)) ↦ sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 2) =
        0 := by
    have := hgauss.isGaussian_map
    have hT := sampleTestStat_hasGaussianLaw hind hident hgauss
    have hT1 : HasGaussianLaw (fun ω' ↦ sampleTestStat 2 (U ω') 1) P :=
      hT.eval (X := fun m ω' ↦ sampleTestStat 2 (U ω') m) 1
    have hmean_T1 : ∫ ω', sampleTestStat 2 (U ω') 1 ∂P = 0 := by
      have hUi_int : ∀ i : Fin 2, Integrable (fun ω' ↦ U ω' i 1) P := fun i ↦
        ((hident i).hasGaussianLaw.eval (X := fun m ω' ↦ U ω' i m) 1).integrable
      have hUi_mean : ∀ i : Fin 2, ∫ ω', U ω' i 1 ∂P = 0 := by
        intro i
        have hm := integral_map (hident i).aemeasurable
          (measurable_pi_apply (1 : Fin 2)).aestronglyMeasurable
        rw [(hident i).map_eq] at hm
        have hm0 := integral_map hgauss.aemeasurable
          (measurable_pi_apply (1 : Fin 2)).aestronglyMeasurable
        exact hm.symm.trans (hm0.trans hmean1)
      simp_rw [sampleTestStat_def, integral_const_mul,
        integral_finsetSum Finset.univ (fun i _ ↦ hUi_int i), hUi_mean, Finset.sum_const_zero,
        mul_zero]
    have hvar_T1 : Var[fun ω' ↦ sampleTestStat 2 (U ω') 1; P] = 1 :=
      sampleTestStat_variance_eq_one hind hident hgauss hvar 1
    have hlaw_T1 : P.map (fun ω' ↦ sampleTestStat 2 (U ω') 1) = gaussianReal 0 1 := by
      rw [hT1.map_eq_gaussianReal, hmean_T1, hvar_T1, Real.toNNReal_one]
    simp_rw [descOrderStat_singleton_one_finTwo]
    rw [hlaw_T1]
    norm_num
    exact Measure.quantile_eq_of_cdf_eq (gaussianReal 0 1)
      ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).strictMonoOn _)
      (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero)
      (by norm_num)
  have hdev : P.real {ω | (1 / 10 : ℝ) ≤
      (P.map fun ω' ↦ descOrderStat (fun j : trueNulls (meanNonposNull 2) (P.map U) ↦
        sampleTestStat 2 (U ω') j.1) 1).quantile (1 - 1 / 2) -
      bootstrapCriticalValue 2 (1 / 2) 1 (U ω) (trueNulls (meanNonposNull 2) (P.map U))} ≤ 0 := by
    simp_rw [descOrderStat_subtype_congr htrue, htrue, hq, hboot, sub_zero]
    have hempty : {ω : Fin 2 → EuclideanSpace ℝ (Fin 2) | (1 / 10 : ℝ) ≤ 0} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      norm_num
    rw [hempty, measureReal_empty]
  have hbound : kFWER (meanNonposNull 2) (P.map U) 1 (rejectionSet 2 (1 / 2) 1) ≤
      (1 / 2 : ℝ) + 2 * (1 : ℝ) * (1 / 10 : ℝ) * (1 + ∫ ω, ‖U ω 0‖ ∂P) + 0 := by
    simpa using kFWER_rejectionSet_bound hind hident hgauss hvar (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) le_rfl hdev
  exact ⟨P, U, hP, hind, hident, hgauss, hvar, hcov, hmean0, hmean1, htrue, hboot, hq, hdev,
    hbound⟩

end Witness

end Papers.arxiv_2107_10766
