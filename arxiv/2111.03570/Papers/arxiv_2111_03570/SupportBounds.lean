module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco De Angelis, Ander Gray, "Why the
   1-Wasserstein distance is the area between the two marginal CDFs", arXiv:2111.03570,
   https://arxiv.org/abs/2111.03570. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Copula.Measure
public import PaperLib.Statistics.Dependence.Copula.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2111_03570.CopulaTransport
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Support Endpoints and Non-Overlapping Ranges for the 1-Wasserstein Distance

This module formalizes finite-support endpoints and the non-overlapping ranges theorem for
one-dimensional probability distributions and their bivariate copula couplings, following Section 4
of Marco De Angelis and Ander Gray, *"Why the 1-Wasserstein distance is the area between the two
marginal CDFs"* (`arXiv:2111.03570v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_03570.lowerSupportEndpoint`,
  `Papers.arxiv_2111_03570.upperSupportEndpoint`,
  `Papers.arxiv_2111_03570.HasBoundedSupport`: finite lower and upper support endpoints
  $\underline{x} = \sup \{x \in \mathbb{R} : F_X(x) = 0\}$ and
  $\overline{x} = \inf \{x \in \mathbb{R} : F_X(x) = 1\}$, together with the bounded-support
  predicate and its almost-sure interval characterization `hasBoundedSupport_iff_exists_ae_mem_Icc`.
* `Papers.arxiv_2111_03570.integral_abs_sub_eq_of_upper_lt_lower`,
  `Papers.arxiv_2111_03570.integral_abs_sub_eq_of_upper_lt_lower_symm`: invariance of the
  expected absolute difference $\mathbb{E}_\pi |X - Y|$ across every coupling $\pi$ when the
  marginal support intervals $[\underline{x}, \overline{x}]$ and $[\underline{y}, \overline{y}]$
  are strictly separated.
* `Papers.arxiv_2111_03570.copulaExpectationSet`,
  `Papers.arxiv_2111_03570.copulaExpectationSet_eq_singleton_of_disjoint`,
  `Papers.arxiv_2111_03570.prop_no_overlap`: collapse of the set of copula-induced expectations
  $\{\mathbb{E}_C |X - Y| : C \in \mathcal{C}\}$ to the singleton $\{|\mathbb{E}X -
  \mathbb{E}[Y]|\}$
  and exact evaluation of the 1-Wasserstein distance $W_1(\mu, \nu)$.
* `Papers.arxiv_2111_03570.hasBoundedSupport_uniformMeasure`,
  `Papers.arxiv_2111_03570.not_hasBoundedSupport_gaussianReal`,
  `Papers.arxiv_2111_03570.not_hasBoundedSupport_paretoMeasure`,
  `Papers.arxiv_2111_03570.exists_distinct_copula_expectations_of_overlap`: concrete uniform
  instantiations, unbounded-support counterexamples, and strict separation of the Fréchet–Hoeffding
  bounds when supports overlap.

## Source correspondence

* Section 4, Definition 4.1 (*Finite support*): `lowerSupportEndpoint`, `upperSupportEndpoint`,
  `HasBoundedSupport`, and `hasBoundedSupport_iff_exists_ae_mem_Icc`.
* Section 4, Proposition 4.2 (*Non-overlapping ranges*, `\label{prop:no_overlap}`):
  `integral_abs_sub_eq_of_upper_lt_lower`, `wassersteinEDist_one_toReal_of_upper_lt_lower`,
  `integral_abs_sub_eq_of_upper_lt_lower_symm`,
  `wassersteinEDist_one_toReal_of_upper_lt_lower_symm`,
  `copulaExpectationSet_eq_singleton_of_disjoint`, and `prop_no_overlap`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2111_03570

/-! ### 1. Support Endpoints and Bounded Support -/

/-- The lower support endpoint $\underline{x} = \sup \{x \in \mathbb{R} : F_\mu(x) = 0\}$ of a
real measure $\mu$. -/
def lowerSupportEndpoint (μ : Measure ℝ) : ℝ := sSup {x : ℝ | cdf μ x = 0}

/-- Definitional unfolding of `lowerSupportEndpoint`. -/
theorem lowerSupportEndpoint_def (μ : Measure ℝ) :
    lowerSupportEndpoint μ = sSup {x : ℝ | cdf μ x = 0} := (rfl)

/-- The upper support endpoint $\overline{x} = \inf \{x \in \mathbb{R} : F_\mu(x) = 1\}$ of a
real measure $\mu$. -/
def upperSupportEndpoint (μ : Measure ℝ) : ℝ := sInf {x : ℝ | cdf μ x = 1}

/-- Definitional unfolding of `upperSupportEndpoint`. -/
theorem upperSupportEndpoint_def (μ : Measure ℝ) :
    upperSupportEndpoint μ = sInf {x : ℝ | cdf μ x = 1} := (rfl)

/-- A real measure has bounded (finite) support when its cumulative distribution function attains
both `0` and `1` at finite points on the real line. -/
def HasBoundedSupport (μ : Measure ℝ) : Prop :=
  {x : ℝ | cdf μ x = 0}.Nonempty ∧ {x : ℝ | cdf μ x = 1}.Nonempty

/-- Definitional unfolding of `HasBoundedSupport`. -/
theorem hasBoundedSupport_def (μ : Measure ℝ) :
    HasBoundedSupport μ ↔
      {x : ℝ | cdf μ x = 0}.Nonempty ∧ {x : ℝ | cdf μ x = 1}.Nonempty := Iff.rfl

/-- Characterization of `HasBoundedSupport` via nonemptiness of the zero and one level sets of
the cumulative distribution function. -/
@[simp, grind =]
theorem hasBoundedSupport_iff (μ : Measure ℝ) :
    HasBoundedSupport μ ↔
      {x : ℝ | cdf μ x = 0}.Nonempty ∧ {x : ℝ | cdf μ x = 1}.Nonempty := Iff.rfl

/-- The zero level set `{x : ℝ | cdf μ x = 0}` of a measure is bounded above. -/
theorem bddAbove_setOf_cdf_eq_zero (μ : Measure ℝ) :
    BddAbove {x : ℝ | cdf μ x = 0} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.1 (tendsto_cdf_atTop μ)).1 0 zero_lt_one)
  refine ⟨M, fun x hx ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hpos : 0 < cdf μ x := hM x hlt.le
  rw [hx] at hpos
  exact lt_irrefl 0 hpos

/-- The one level set `{x : ℝ | cdf μ x = 1}` of a measure is bounded below. -/
theorem bddBelow_setOf_cdf_eq_one (μ : Measure ℝ) :
    BddBelow {x : ℝ | cdf μ x = 1} := by
  obtain ⟨m, hm⟩ := eventually_atBot.mp ((tendsto_order.1 (tendsto_cdf_atBot μ)).2 1 zero_lt_one)
  refine ⟨m, fun x hx ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt1 : cdf μ x < 1 := hm x hlt.le
  rw [hx] at hlt1
  exact lt_irrefl 1 hlt1

/-- For a measure with bounded support, the lower support endpoint does not exceed the upper
support endpoint. -/
theorem lowerSupportEndpoint_le_upperSupportEndpoint (μ : Measure ℝ)
    (hμ : HasBoundedSupport μ) : lowerSupportEndpoint μ ≤ upperSupportEndpoint μ := by
  rw [lowerSupportEndpoint_def, upperSupportEndpoint_def]
  refine csSup_le hμ.1 fun x hx ↦ le_csInf hμ.2 fun y hy ↦ ?_
  by_contra hlt
  push Not at hlt
  have hmono : cdf μ y ≤ cdf μ x := monotone_cdf μ hlt.le
  rw [hx, hy] at hmono
  linarith

/-- By right-continuity of `cdf μ`, the cumulative distribution function of a bounded-support
measure equals `1` at its upper support endpoint. -/
theorem cdf_upperSupportEndpoint (μ : Measure ℝ)
    (hμ : HasBoundedSupport μ) : cdf μ (upperSupportEndpoint μ) = 1 := by
  refine le_antisymm (cdf_le_one μ _) ?_
  by_contra hlt
  push Not at hlt
  have hev : ∀ᶠ y in 𝓝[≥] (upperSupportEndpoint μ), cdf μ y < 1 :=
    (cdf μ).right_continuous (upperSupportEndpoint μ) (Iio_mem_nhds hlt)
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp hev
  obtain ⟨y, hy, hyb⟩ := exists_lt_of_csInf_lt hμ.2 hb
  have hle : upperSupportEndpoint μ ≤ y := csInf_le (bddBelow_setOf_cdf_eq_one μ) hy
  have hy1 : cdf μ y < 1 := hsub ⟨hle, hyb⟩
  rw [hy] at hy1
  exact lt_irrefl 1 hy1

/-- Strictly below the lower support endpoint, the cumulative distribution function vanishes. -/
theorem cdf_of_lt_lowerSupportEndpoint (μ : Measure ℝ)
    (hμ : HasBoundedSupport μ) {x : ℝ} (hx : x < lowerSupportEndpoint μ) : cdf μ x = 0 := by
  obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hμ.1 hx
  exact le_antisymm ((monotone_cdf μ hxy.le).trans_eq hy) (cdf_nonneg μ x)

/-- At and above the upper support endpoint, the cumulative distribution function equals `1`. -/
theorem cdf_of_upperSupportEndpoint_le (μ : Measure ℝ)
    (hμ : HasBoundedSupport μ) {x : ℝ} (hx : upperSupportEndpoint μ ≤ x) : cdf μ x = 1 :=
  le_antisymm (cdf_le_one μ x) ((cdf_upperSupportEndpoint μ hμ).symm.trans_le (monotone_cdf μ hx))

/-- Almost every point under a bounded-support probability measure lies in the closed interval
between its lower and upper support endpoints. -/
theorem ae_mem_Icc_supportEndpoints (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasBoundedSupport μ) :
    ∀ᵐ x ∂μ, x ∈ Set.Icc (lowerSupportEndpoint μ) (upperSupportEndpoint μ) := by
  have hio : μ (Set.Iio (lowerSupportEndpoint μ)) = 0 := by
    have hunion : Set.Iio (lowerSupportEndpoint μ) =
        ⋃ n : ℕ, Set.Iic (lowerSupportEndpoint μ - 1 / ((n : ℝ) + 1)) := by
      ext x
      simp only [mem_Iio, mem_iUnion, mem_Iic]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans_lt (sub_lt_self _ (by positivity))⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨n, by linarith⟩
    rw [hunion]
    refine measure_iUnion_null fun n ↦ ?_
    rw [← ofReal_cdf μ,
      cdf_of_lt_lowerSupportEndpoint μ hμ (sub_lt_self _ (by positivity)), ENNReal.ofReal_zero]
  have hoi : μ (Set.Ioi (upperSupportEndpoint μ)) = 0 := by
    rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf μ,
      cdf_upperSupportEndpoint μ hμ, ENNReal.ofReal_one, tsub_self]
  rw [ae_iff]
  have hcompl : {x : ℝ | ¬ (x ∈ Set.Icc (lowerSupportEndpoint μ) (upperSupportEndpoint μ))} =
      Set.Iio (lowerSupportEndpoint μ) ∪ Set.Ioi (upperSupportEndpoint μ) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_Icc, not_and_or, not_le, mem_union, mem_Iio, mem_Ioi]
  rw [hcompl]
  exact measure_union_null hio hoi

/-- A real probability measure has bounded support if and only if it is almost surely carried by
some compact interval `[a, b]`. -/
theorem hasBoundedSupport_iff_exists_ae_mem_Icc (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasBoundedSupport μ ↔ ∃ a b : ℝ, ∀ᵐ x ∂μ, x ∈ Set.Icc a b := by
  refine ⟨fun hμ ↦ ⟨lowerSupportEndpoint μ, upperSupportEndpoint μ,
    ae_mem_Icc_supportEndpoints μ hμ⟩, ?_⟩
  rintro ⟨a, b, hab⟩
  have hnull : μ (Set.Icc a b)ᶜ = 0 := ae_iff.mp hab
  refine ⟨⟨a - 1, ?_⟩, ⟨b, ?_⟩⟩
  · have hsub : Set.Iic (a - 1) ⊆ (Set.Icc a b)ᶜ := fun x hx hmem ↦ by
      rw [mem_Iic] at hx
      rw [mem_Icc] at hmem
      linarith
    have hzero : μ (Set.Iic (a - 1)) = 0 := measure_mono_null hsub hnull
    have hof : ENNReal.ofReal (cdf μ (a - 1)) = 0 := by rw [ofReal_cdf μ, hzero]
    exact le_antisymm (ENNReal.ofReal_eq_zero.mp hof) (cdf_nonneg μ _)
  · have hsub : (Set.Iic b)ᶜ ⊆ (Set.Icc a b)ᶜ := fun x hx hmem ↦ by
      rw [mem_compl_iff, mem_Iic, not_le] at hx
      rw [mem_Icc] at hmem
      linarith
    have hzero : μ (Set.Iic b)ᶜ = 0 := measure_mono_null hsub hnull
    have hone : μ (Set.Iic b) = 1 := by
      have hcompl : μ (Set.Iic b)ᶜ = 1 - μ (Set.Iic b) :=
        prob_compl_eq_one_sub measurableSet_Iic
      rw [hzero] at hcompl
      exact prob_le_one.antisymm (tsub_eq_zero_iff_le.mp hcompl.symm)
    have hof : ENNReal.ofReal (cdf μ b) = 1 := by rw [ofReal_cdf μ, hone]
    exact (ENNReal.ofReal_eq_one.mp hof)

/-- A probability measure with bounded support has a finite first moment (`Integrable id μ`). -/
theorem integrable_id_of_hasBoundedSupport (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : HasBoundedSupport μ) : Integrable id μ := by
  refine Integrable.of_bound aestronglyMeasurable_id
    (max |lowerSupportEndpoint μ| |upperSupportEndpoint μ|) ?_
  filter_upwards [ae_mem_Icc_supportEndpoints μ hμ] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_le]
  have hneg : -max |lowerSupportEndpoint μ| |upperSupportEndpoint μ| ≤ lowerSupportEndpoint μ := by
    linarith [neg_abs_le (lowerSupportEndpoint μ),
      le_max_left |lowerSupportEndpoint μ| |upperSupportEndpoint μ|]
  exact ⟨hneg.trans hx.1, hx.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-! ### 2. Non-Overlapping Ranges and Coupling Invariance -/

private lemma lintegral_edist_eq_of_isCoupling {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π = ENNReal.ofReal (∫ z : ℝ × ℝ, |z.1 - z.2| ∂π) := by
  have hint := integrable_abs_sub_of_isCoupling
    (integrable_id_of_hasBoundedSupport μ hμ) (integrable_id_of_hasBoundedSupport ν hν) hπ
  rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun z ↦ abs_nonneg _)]
  refine lintegral_congr fun z ↦ ?_
  rw [edist_dist, Real.dist_eq]

/-- When the support of `ν` lies strictly below the support of `μ`
($\overline{y} < \underline{x}$), every coupling $\pi$ of $\mu$ and $\nu$ has expected absolute
difference $\mathbb{E}X - \mathbb{E}Y$. -/
theorem integral_abs_sub_eq_of_upper_lt_lower {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (h : upperSupportEndpoint ν < lowerSupportEndpoint μ)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ∂π = ∫ x, x ∂μ - ∫ y, y ∂ν := by
  have h1 : ∀ᵐ z : ℝ × ℝ ∂π, z.1 ∈ Set.Icc (lowerSupportEndpoint μ) (upperSupportEndpoint μ) :=
    hπ.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_Icc_supportEndpoints μ hμ)
  have h2 : ∀ᵐ z : ℝ × ℝ ∂π, z.2 ∈ Set.Icc (lowerSupportEndpoint ν) (upperSupportEndpoint ν) :=
    hπ.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_Icc_supportEndpoints ν hν)
  have hae : (fun z : ℝ × ℝ ↦ |z.1 - z.2|) =ᵐ[π] (fun z : ℝ × ℝ ↦ z.1 - z.2) := by
    filter_upwards [h1, h2] with z hz1 hz2
    exact abs_of_nonneg (by linarith [hz1.1, hz2.2])
  have hint1 : Integrable (fun z : ℝ × ℝ ↦ z.1) π :=
    hπ.integrable_comp_fst (integrable_id_of_hasBoundedSupport μ hμ)
  have hint2 : Integrable (fun z : ℝ × ℝ ↦ z.2) π :=
    hπ.integrable_comp_snd (integrable_id_of_hasBoundedSupport ν hν)
  have hf1 : ∫ z : ℝ × ℝ, z.1 ∂π = ∫ x, x ∂μ :=
    hπ.integral_comp_fst (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  have hf2 : ∫ z : ℝ × ℝ, z.2 ∂π = ∫ y, y ∂ν :=
    hπ.integral_comp_snd (f := fun y : ℝ ↦ y) aestronglyMeasurable_id
  rw [integral_congr_ae hae, integral_sub hint1 hint2, hf1, hf2]

/-- When $\overline{y} < \underline{x}$, the extended 1-Wasserstein distance equals
`ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν)`. -/
theorem wassersteinEDist_one_of_upper_lt_lower (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (h : upperSupportEndpoint ν < lowerSupportEndpoint μ) :
    TauCeti.wassersteinEDist 1 μ ν = ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν) := by
  rw [TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist]
  have hcost : ∀ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ ν →
      ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ∂π = ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν) := by
    intro π hπ
    rw [lintegral_edist_eq_of_isCoupling hμ hν hπ,
      integral_abs_sub_eq_of_upper_lt_lower hμ hν h hπ]
  refine le_antisymm ?_ (TauCeti.le_transportCost fun π hπ ↦ (hcost π hπ).ge)
  exact (TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod μ ν) _).trans_eq
    (hcost _ (TauCeti.isCoupling_prod μ ν))

/-- When $\overline{y} < \underline{x}$, the real-valued 1-Wasserstein distance equals
$\mathbb{E}X - \mathbb{E}Y$. -/
theorem wassersteinEDist_one_toReal_of_upper_lt_lower (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (h : upperSupportEndpoint ν < lowerSupportEndpoint μ) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = ∫ x, x ∂μ - ∫ y, y ∂ν := by
  have hnonneg : 0 ≤ ∫ x, x ∂μ - ∫ y, y ∂ν := by
    rw [← integral_abs_sub_eq_of_upper_lt_lower hμ hν h (TauCeti.isCoupling_prod μ ν)]
    exact integral_nonneg fun z ↦ abs_nonneg _
  rw [wassersteinEDist_one_of_upper_lt_lower μ ν hμ hν h, ENNReal.toReal_ofReal hnonneg]

/-- When the support of `μ` lies strictly below the support of `ν`
($\overline{x} < \underline{y}$), every coupling $\pi$ of $\mu$ and $\nu$ has expected absolute
difference $\mathbb{E}Y - \mathbb{E}X$. -/
theorem integral_abs_sub_eq_of_upper_lt_lower_symm {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (h : upperSupportEndpoint μ < lowerSupportEndpoint ν)
    {π : Measure (ℝ × ℝ)} (hπ : TauCeti.IsCoupling π μ ν) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ∂π = ∫ y, y ∂ν - ∫ x, x ∂μ := by
  have hswap := integral_abs_sub_eq_of_upper_lt_lower hν hμ h hπ.swap
  have hcont : Continuous (fun z : ℝ × ℝ ↦ |z.1 - z.2|) :=
    continuous_abs.comp (continuous_fst.sub continuous_snd)
  rw [integral_map measurable_swap.aemeasurable hcont.aestronglyMeasurable] at hswap
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, abs_sub_comm] using hswap

/-- When $\overline{x} < \underline{y}$, the extended 1-Wasserstein distance equals
`ENNReal.ofReal (∫ y, y ∂ν - ∫ x, x ∂μ)`. -/
theorem wassersteinEDist_one_of_upper_lt_lower_symm (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (h : upperSupportEndpoint μ < lowerSupportEndpoint ν) :
    TauCeti.wassersteinEDist 1 μ ν = ENNReal.ofReal (∫ y, y ∂ν - ∫ x, x ∂μ) := by
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  exact wassersteinEDist_one_of_upper_lt_lower ν μ hν hμ h

/-- When $\overline{x} < \underline{y}$, the real-valued 1-Wasserstein distance equals
$\mathbb{E}Y - \mathbb{E}X$. -/
theorem wassersteinEDist_one_toReal_of_upper_lt_lower_symm (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (h : upperSupportEndpoint μ < lowerSupportEndpoint ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal = ∫ y, y ∂ν - ∫ x, x ∂μ := by
  rw [TauCeti.wassersteinEDist_comm measurable_edist]
  exact wassersteinEDist_one_toReal_of_upper_lt_lower ν μ hν hμ h

/-! ### 3. Copula Couplings and Non-Overlapping Expectation Singleton -/

/-- The set of expected `L¹` distances `𝔼_C |X - Y|` as `C` ranges over all bivariate copulas. -/
def copulaExpectationSet (μ ν : Measure ℝ) : Set ℝ :=
  {e : ℝ | ∃ C : ProbabilityTheory.Copula,
    e = ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling μ ν C)}

/-- Definitional unfolding of `copulaExpectationSet`. -/
theorem copulaExpectationSet_def (μ ν : Measure ℝ) :
    copulaExpectationSet μ ν =
      {e : ℝ | ∃ C : ProbabilityTheory.Copula,
        e = ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling μ ν C)} :=
  (rfl)

/-- For any copula `C`, when the bounded supports of `μ` and `ν` do not overlap, the expected
absolute difference under `copulaCoupling μ ν C` depends only on the marginal means. -/
theorem integral_abs_sub_copulaCoupling_of_disjoint (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (hdisj : upperSupportEndpoint ν < lowerSupportEndpoint μ ∨
      upperSupportEndpoint μ < lowerSupportEndpoint ν)
    (C : ProbabilityTheory.Copula) :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling μ ν C) =
      if upperSupportEndpoint ν < lowerSupportEndpoint μ then
        ∫ x, x ∂μ - ∫ y, y ∂ν
      else
        ∫ y, y ∂ν - ∫ x, x ∂μ := by
  have hπ := isCoupling_copulaCoupling μ ν C
  rcases hdisj with h1 | h2
  · rw [ite_eq_left h1]
    exact integral_abs_sub_eq_of_upper_lt_lower hμ hν h1 hπ
  · have hnot : ¬ (upperSupportEndpoint ν < lowerSupportEndpoint μ) := by
      have hμ_le := lowerSupportEndpoint_le_upperSupportEndpoint μ hμ
      have hν_le := lowerSupportEndpoint_le_upperSupportEndpoint ν hν
      linarith
    rw [ite_eq_right hnot]
    exact integral_abs_sub_eq_of_upper_lt_lower_symm hμ hν h2 hπ

/-- When the bounded supports of `μ` and `ν` do not overlap, the set of all copula-induced
expectations `copulaExpectationSet μ ν` equals a singleton. -/
theorem copulaExpectationSet_eq_singleton_of_disjoint (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (hdisj : upperSupportEndpoint ν < lowerSupportEndpoint μ ∨
      upperSupportEndpoint μ < lowerSupportEndpoint ν) :
    copulaExpectationSet μ ν =
      {if upperSupportEndpoint ν < lowerSupportEndpoint μ then
        ∫ x, x ∂μ - ∫ y, y ∂ν
      else
        ∫ y, y ∂ν - ∫ x, x ∂μ} := by
  rw [copulaExpectationSet_def]
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun ⟨C, hC⟩ ↦ hC.trans (integral_abs_sub_copulaCoupling_of_disjoint μ ν hμ hν hdisj C),
    fun he ↦ ⟨ProbabilityTheory.Copula.indep,
      he.trans (integral_abs_sub_copulaCoupling_of_disjoint μ ν hμ hν hdisj _).symm⟩⟩

/-- When the bounded supports of `μ` and `ν` do not overlap, `copulaExpectationSet μ ν` is a
subsingleton. -/
theorem copulaExpectationSet_subsingleton_of_disjoint (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (hdisj : upperSupportEndpoint ν < lowerSupportEndpoint μ ∨
      upperSupportEndpoint μ < lowerSupportEndpoint ν) :
    (copulaExpectationSet μ ν).Subsingleton := by
  rw [copulaExpectationSet_eq_singleton_of_disjoint μ ν hμ hν hdisj]
  exact Set.subsingleton_singleton

/-- Disjointness of bounded supports implies that the real-valued 1-Wasserstein distance equals
the absolute difference of the two marginal means. -/
theorem wassersteinEDist_one_toReal_of_disjoint (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (hdisj : upperSupportEndpoint ν < lowerSupportEndpoint μ ∨
      upperSupportEndpoint μ < lowerSupportEndpoint ν) :
    (TauCeti.wassersteinEDist 1 μ ν).toReal =
      if upperSupportEndpoint ν < lowerSupportEndpoint μ then
        ∫ x, x ∂μ - ∫ y, y ∂ν
      else
        ∫ y, y ∂ν - ∫ x, x ∂μ := by
  rcases hdisj with h1 | h2
  · rw [ite_eq_left h1]
    exact wassersteinEDist_one_toReal_of_upper_lt_lower μ ν hμ hν h1
  · have hnot : ¬ (upperSupportEndpoint ν < lowerSupportEndpoint μ) := by
      have hμ_le := lowerSupportEndpoint_le_upperSupportEndpoint μ hμ
      have hν_le := lowerSupportEndpoint_le_upperSupportEndpoint ν hν
      linarith
    rw [ite_eq_right hnot]
    exact wassersteinEDist_one_toReal_of_upper_lt_lower_symm μ ν hμ hν h2

/-- Disjointness of bounded supports implies that the extended 1-Wasserstein distance equals
`ENNReal.ofReal` of the difference of the two marginal means. -/
theorem wassersteinEDist_one_of_disjoint (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (hdisj : upperSupportEndpoint ν < lowerSupportEndpoint μ ∨
      upperSupportEndpoint μ < lowerSupportEndpoint ν) :
    TauCeti.wassersteinEDist 1 μ ν =
      ENNReal.ofReal
        (if upperSupportEndpoint ν < lowerSupportEndpoint μ then
          ∫ x, x ∂μ - ∫ y, y ∂ν
        else
          ∫ y, y ∂ν - ∫ x, x ∂μ) := by
  rcases hdisj with h1 | h2
  · rw [ite_eq_left h1]
    exact wassersteinEDist_one_of_upper_lt_lower μ ν hμ hν h1
  · have hnot : ¬ (upperSupportEndpoint ν < lowerSupportEndpoint μ) := by
      have hμ_le := lowerSupportEndpoint_le_upperSupportEndpoint μ hμ
      have hν_le := lowerSupportEndpoint_le_upperSupportEndpoint ν hν
      linarith
    rw [ite_eq_right hnot]
    exact wassersteinEDist_one_of_upper_lt_lower_symm μ ν hμ hν h2

/-- Combined non-overlapping ranges theorem: when `μ` and `ν` are bounded-support probability
measures with non-overlapping ranges, every copula coupling yields the same expected `L¹` distance,
the set of copula expectations is a singleton, and the 1-Wasserstein distance equals the
difference of the marginal means. -/
theorem prop_no_overlap (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (hdisj : upperSupportEndpoint ν < lowerSupportEndpoint μ ∨
      upperSupportEndpoint μ < lowerSupportEndpoint ν) :
    (∀ C : ProbabilityTheory.Copula,
      ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling μ ν C) =
        if upperSupportEndpoint ν < lowerSupportEndpoint μ then
          ∫ x, x ∂μ - ∫ y, y ∂ν
        else
          ∫ y, y ∂ν - ∫ x, x ∂μ) ∧
    (copulaExpectationSet μ ν =
      {if upperSupportEndpoint ν < lowerSupportEndpoint μ then
        ∫ x, x ∂μ - ∫ y, y ∂ν
      else
        ∫ y, y ∂ν - ∫ x, x ∂μ}) ∧
    (copulaExpectationSet μ ν).Subsingleton ∧
    ((TauCeti.wassersteinEDist 1 μ ν).toReal =
      if upperSupportEndpoint ν < lowerSupportEndpoint μ then
        ∫ x, x ∂μ - ∫ y, y ∂ν
      else
        ∫ y, y ∂ν - ∫ x, x ∂μ) ∧
    (TauCeti.wassersteinEDist 1 μ ν =
      ENNReal.ofReal
        (if upperSupportEndpoint ν < lowerSupportEndpoint μ then
          ∫ x, x ∂μ - ∫ y, y ∂ν
        else
          ∫ y, y ∂ν - ∫ x, x ∂μ)) :=
  ⟨integral_abs_sub_copulaCoupling_of_disjoint μ ν hμ hν hdisj,
    copulaExpectationSet_eq_singleton_of_disjoint μ ν hμ hν hdisj,
    copulaExpectationSet_subsingleton_of_disjoint μ ν hμ hν hdisj,
    wassersteinEDist_one_toReal_of_disjoint μ ν hμ hν hdisj,
    wassersteinEDist_one_of_disjoint μ ν hμ hν hdisj⟩

/-! ### 4. Concrete Instantiations and Negative Witnesses -/

/-- Every nondegenerate uniform distribution `uniformMeasure a b` (`a < b`) has bounded support. -/
theorem hasBoundedSupport_uniformMeasure {a b : ℝ} (hab : a < b) :
    HasBoundedSupport (TauCeti.Probability.uniformMeasure a b) := by
  refine ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩
  · change cdf (TauCeti.Probability.uniformMeasure a b) a = 0
    rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_left le_rfl]
  · change cdf (TauCeti.Probability.uniformMeasure a b) b = 1
    rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_right (not_le.mpr hab),
      ite_eq_left le_rfl]

/-- The lower support endpoint of `uniformMeasure a b` (`a < b`) is `a`. -/
theorem lowerSupportEndpoint_uniformMeasure {a b : ℝ} (hab : a < b) :
    lowerSupportEndpoint (TauCeti.Probability.uniformMeasure a b) = a := by
  rw [lowerSupportEndpoint_def]
  have ha : cdf (TauCeti.Probability.uniformMeasure a b) a = 0 := by
    rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_left le_rfl]
  have hle : ∀ x ∈ {x : ℝ | cdf (TauCeti.Probability.uniformMeasure a b) x = 0}, x ≤ a := by
    intro x hx
    rw [Set.mem_ofPred_eq, TauCeti.Probability.cdf_uniformMeasure hab] at hx
    by_contra hax
    rw [ite_eq_right hax] at hx
    split_ifs at hx with hbx
    · exact one_ne_zero hx
    · exact (div_pos (sub_pos.mpr (lt_of_not_ge hax)) (sub_pos.mpr hab)).ne' hx
  exact le_antisymm (csSup_le ⟨a, ha⟩ hle) (le_csSup ⟨a, hle⟩ ha)

/-- The upper support endpoint of `uniformMeasure a b` (`a < b`) is `b`. -/
theorem upperSupportEndpoint_uniformMeasure {a b : ℝ} (hab : a < b) :
    upperSupportEndpoint (TauCeti.Probability.uniformMeasure a b) = b := by
  rw [upperSupportEndpoint_def]
  have hb : cdf (TauCeti.Probability.uniformMeasure a b) b = 1 := by
    rw [TauCeti.Probability.cdf_uniformMeasure hab, ite_eq_right (not_le.mpr hab),
      ite_eq_left le_rfl]
  have hge : ∀ x ∈ {x : ℝ | cdf (TauCeti.Probability.uniformMeasure a b) x = 1}, b ≤ x := by
    intro x hx
    rw [Set.mem_ofPred_eq, TauCeti.Probability.cdf_uniformMeasure hab] at hx
    by_contra hxb
    rw [ite_eq_right (not_le.mpr (lt_of_not_ge hxb))] at hx
    split_ifs at hx with hxa
    · exact zero_ne_one hx
    · have hlt : (x - a) / (b - a) < 1 :=
        (div_lt_one (sub_pos.mpr hab)).mpr (sub_lt_sub_right (lt_of_not_ge hxb) a)
      exact hlt.ne hx
  exact le_antisymm (csInf_le ⟨b, hge⟩ hb) (le_csInf ⟨b, hb⟩ hge)

/-- Concrete non-overlapping uniform benchmark: `W₁(Uniform(0, 1), Uniform(2, 5)) = 3`. -/
theorem wassersteinEDist_one_toReal_uniform_zero_one_two_five :
    (TauCeti.wassersteinEDist 1
      (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 2 5)).toReal = 3 := by
  have hprob1 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (0 : ℝ)) (b := 1)
    (by norm_num)
  have hprob2 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (2 : ℝ)) (b := 5)
    (by norm_num)
  have hsupp1 := hasBoundedSupport_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hsupp2 := hasBoundedSupport_uniformMeasure (a := (2 : ℝ)) (b := 5) (by norm_num)
  have hord : upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 1) <
      lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 2 5) := by
    rw [upperSupportEndpoint_uniformMeasure (by norm_num),
      lowerSupportEndpoint_uniformMeasure (by norm_num)]
    norm_num
  rw [wassersteinEDist_one_toReal_of_upper_lt_lower_symm _ _ hsupp1 hsupp2 hord,
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num),
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- Concrete non-overlapping uniform benchmark: `W₁(Uniform(3, 5), Uniform(0, 1)) = 7 / 2`. -/
theorem wassersteinEDist_one_toReal_uniform_three_five_zero_one :
    (TauCeti.wassersteinEDist 1
      (TauCeti.Probability.uniformMeasure 3 5)
      (TauCeti.Probability.uniformMeasure 0 1)).toReal = 7 / 2 := by
  have hprob1 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (3 : ℝ)) (b := 5)
    (by norm_num)
  have hprob2 := TauCeti.Probability.isProbabilityMeasure_uniformMeasure (a := (0 : ℝ)) (b := 1)
    (by norm_num)
  have hsupp1 := hasBoundedSupport_uniformMeasure (a := (3 : ℝ)) (b := 5) (by norm_num)
  have hsupp2 := hasBoundedSupport_uniformMeasure (a := (0 : ℝ)) (b := 1) (by norm_num)
  have hord : upperSupportEndpoint (TauCeti.Probability.uniformMeasure 0 1) <
      lowerSupportEndpoint (TauCeti.Probability.uniformMeasure 3 5) := by
    rw [upperSupportEndpoint_uniformMeasure (by norm_num),
      lowerSupportEndpoint_uniformMeasure (by norm_num)]
    norm_num
  rw [wassersteinEDist_one_toReal_of_upper_lt_lower _ _ hsupp1 hsupp2 hord,
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num),
    TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]
  norm_num

/-- The standard Gaussian distribution `gaussianReal 0 1` does not have bounded support because
its cumulative distribution function is strictly positive everywhere. -/
theorem not_hasBoundedSupport_gaussianReal :
    ¬ HasBoundedSupport (ProbabilityTheory.gaussianReal 0 1) := by
  rintro ⟨⟨x, hx⟩, _⟩
  rw [Set.mem_ofPred_eq] at hx
  have hpos_int : 0 < ∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
      (ProbabilityTheory.integrable_gaussianPDFReal 0 1).restrict]
    have hsupp : Function.support (ProbabilityTheory.gaussianPDFReal 0 1) = Set.univ := by
      ext t
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ProbabilityTheory.gaussianPDFReal_pos 0 1 t one_ne_zero).ne'
    rw [hsupp, Measure.restrict_apply_univ, Real.volume_Iic]
    exact ENNReal.zero_lt_top
  have hof : ENNReal.ofReal (cdf (ProbabilityTheory.gaussianReal 0 1) x) =
      ENNReal.ofReal (∫ t in Set.Iic x, ProbabilityTheory.gaussianPDFReal 0 1 t) := by
    rw [ofReal_cdf, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Iic x)]
  rw [hx, ENNReal.ofReal_zero] at hof
  exact hpos_int.not_ge (ENNReal.ofReal_eq_zero.mp hof.symm)

/-- The Pareto distribution `paretoMeasure 1 1` does not have bounded support: although its lower
support endpoint is `1`, its cumulative distribution function never reaches `1`. -/
theorem not_hasBoundedSupport_paretoMeasure :
    ¬ HasBoundedSupport (ProbabilityTheory.paretoMeasure 1 1) := by
  rintro ⟨_, ⟨x, hx⟩⟩
  rw [Set.mem_ofPred_eq, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one zero_lt_one x] at hx
  split_ifs at hx with hx1
  · exact zero_ne_one hx
  · have hxle : 1 ≤ x := not_lt.mp hx1
    have hxpos : 0 < (1 / x) ^ (1 : ℝ) :=
      Real.rpow_pos_of_pos (div_pos zero_lt_one (lt_of_lt_of_le zero_lt_one hxle)) 1
    linarith

/-- When $\overline{y} < \underline{x}$, the area between the two marginal CDFs
`∫⁻ s, ‖cdf μ s - cdf ν s‖ₑ` equals `ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν)`. -/
theorem lintegral_enorm_cdf_sub_eq_of_upper_lt_lower (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : HasBoundedSupport μ) (hν : HasBoundedSupport ν)
    (h : upperSupportEndpoint ν < lowerSupportEndpoint μ) :
    ∫⁻ s : ℝ, ‖cdf μ s - cdf ν s‖ₑ = ENNReal.ofReal (∫ x, x ∂μ - ∫ y, y ∂ν) := by
  rw [← TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub μ ν]
  exact wassersteinEDist_one_of_upper_lt_lower μ ν hμ hν h

private lemma integral_affine (a b c d : ℝ) :
    ∫ u in a..b, (c * u + d) = c * ((b ^ 2 - a ^ 2) / 2) + d * (b - a) := by
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ c * u) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun _ : ℝ ↦ d) volume a b :=
    continuous_const.intervalIntegrable a b
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_abs_sub_copulaCoupling_frechetUpper_uniform :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling
      (TauCeti.Probability.uniformMeasure 0 2)
      (TauCeti.Probability.uniformMeasure 1 3)
      ProbabilityTheory.Copula.frechetUpper) = 1 := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ |z.1 - z.2|) :=
    continuous_abs.comp (continuous_fst.sub continuous_snd)
  have hq : Measurable (fun p : ℝ × ℝ ↦
      ((TauCeti.Probability.uniformMeasure 0 2).quantile p.1,
        (TauCeti.Probability.uniformMeasure 1 3).quantile p.2)) := by fun_prop
  rw [copulaCoupling_def, integral_map hq.aemeasurable hcont.aestronglyMeasurable]
  have hdiag : Measurable (fun u : ℝ ↦ (u, u)) := by fun_prop
  have hmeas_q : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      |(TauCeti.Probability.uniformMeasure 0 2).quantile p.1 -
        (TauCeti.Probability.uniformMeasure 1 3).quantile p.2|)
      (ProbabilityTheory.unitUniformMeasure.map fun u : ℝ ↦ (u, u)) := by fun_prop
  rw [ProbabilityTheory.Copula.measure_frechetUpper,
    integral_map hdiag.aemeasurable hmeas_q, ProbabilityTheory.unitUniformMeasure_eq_Ioo]
  have hae : (fun u : ℝ ↦
      |(TauCeti.Probability.uniformMeasure 0 2).quantile u -
        (TauCeti.Probability.uniformMeasure 1 3).quantile u|) =ᵐ[volume.restrict (Set.Ioo 0 1)]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [TauCeti.Probability.quantile_uniformMeasure (by norm_num) hu,
      TauCeti.Probability.quantile_uniformMeasure (by norm_num) hu]
    norm_num
  rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ,
    Real.volume_Ioo]
  norm_num

private lemma integral_abs_sub_copulaCoupling_frechetLower_uniform :
    ∫ z : ℝ × ℝ, |z.1 - z.2| ∂(copulaCoupling
      (TauCeti.Probability.uniformMeasure 0 2)
      (TauCeti.Probability.uniformMeasure 1 3)
      ProbabilityTheory.Copula.frechetLower) = 5 / 4 := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ |z.1 - z.2|) :=
    continuous_abs.comp (continuous_fst.sub continuous_snd)
  have hq : Measurable (fun p : ℝ × ℝ ↦
      ((TauCeti.Probability.uniformMeasure 0 2).quantile p.1,
        (TauCeti.Probability.uniformMeasure 1 3).quantile p.2)) := by fun_prop
  rw [copulaCoupling_def, integral_map hq.aemeasurable hcont.aestronglyMeasurable]
  have hanti : Measurable (fun u : ℝ ↦ (u, 1 - u)) := by fun_prop
  have hmeas_q : AEStronglyMeasurable (fun p : ℝ × ℝ ↦
      |(TauCeti.Probability.uniformMeasure 0 2).quantile p.1 -
        (TauCeti.Probability.uniformMeasure 1 3).quantile p.2|)
      (ProbabilityTheory.unitUniformMeasure.map fun u : ℝ ↦ (u, 1 - u)) := by fun_prop
  rw [ProbabilityTheory.Copula.measure_frechetLower,
    integral_map hanti.aemeasurable hmeas_q, ProbabilityTheory.unitUniformMeasure_eq_Ioo]
  have hae : (fun u : ℝ ↦
      |(TauCeti.Probability.uniformMeasure 0 2).quantile u -
        (TauCeti.Probability.uniformMeasure 1 3).quantile (1 - u)|)
      =ᵐ[volume.restrict (Set.Ioo 0 1)] fun u : ℝ ↦ |4 * u - 3| := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hu' : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [TauCeti.Probability.quantile_uniformMeasure (by norm_num) hu,
      TauCeti.Probability.quantile_uniformMeasure (by norm_num) hu']
    ring_nf
  rw [integral_congr_ae hae]
  have hint_eq : ∫ u : ℝ, |4 * u - 3| ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)) =
      ∫ u in (0 : ℝ)..1, |4 * u - 3| := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_set Ioo_ae_eq_Ioc
  rw [hint_eq]
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ |4 * u - 3|) volume 0 (3 / 4) :=
    (continuous_abs.comp ((continuous_const.mul continuous_id).sub
      continuous_const)).intervalIntegrable 0 (3 / 4)
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ |4 * u - 3|) volume (3 / 4) 1 :=
    (continuous_abs.comp ((continuous_const.mul continuous_id).sub
      continuous_const)).intervalIntegrable (3 / 4) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hleft : ∫ u in (0 : ℝ)..(3 / 4), |4 * u - 3| = 9 / 8 := by
    have hcongr : ∫ u in (0 : ℝ)..(3 / 4), |4 * u - 3| =
        ∫ u in (0 : ℝ)..(3 / 4), (-4 * u + 3) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonpos (by linarith [hu.1, hu.2])]
      ring
    rw [hcongr, integral_affine]
    norm_num
  have hright : ∫ u in (3 / 4 : ℝ)..1, |4 * u - 3| = 1 / 8 := by
    have hcongr : ∫ u in (3 / 4 : ℝ)..1, |4 * u - 3| =
        ∫ u in (3 / 4 : ℝ)..1, (4 * u + (-3)) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at hu
      rw [abs_of_nonneg (by linarith [hu.1, hu.2])]
      ring
    rw [hcongr, integral_affine]
    norm_num
  rw [hleft, hright]
  norm_num

/-- Negative witness for overlapping ranges: for `Uniform(0, 2)` and `Uniform(1, 3)`, the
Fréchet–Hoeffding upper and lower copulas produce strictly different values of
`𝔼_C |X - Y|`, showing that non-overlap is genuinely needed for the expectation set to be a
singleton. -/
theorem exists_distinct_copula_expectations_of_overlap :
    ∃ μ ν : Measure ℝ, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      HasBoundedSupport μ ∧ HasBoundedSupport ν ∧
      ∫ z : ℝ × ℝ, |z.1 - z.2|
          ∂(copulaCoupling μ ν ProbabilityTheory.Copula.frechetUpper) ≠
        ∫ z : ℝ × ℝ, |z.1 - z.2|
          ∂(copulaCoupling μ ν ProbabilityTheory.Copula.frechetLower) := by
  refine ⟨TauCeti.Probability.uniformMeasure 0 2, TauCeti.Probability.uniformMeasure 1 3,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num),
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num),
    hasBoundedSupport_uniformMeasure (by norm_num),
    hasBoundedSupport_uniformMeasure (by norm_num), ?_⟩
  rw [integral_abs_sub_copulaCoupling_frechetUpper_uniform,
    integral_abs_sub_copulaCoupling_frechetLower_uniform]
  norm_num

/-- For overlapping uniform distributions `Uniform(0, 2)` and `Uniform(1, 3)`, the set of
copula-induced expectations `copulaExpectationSet` is not a subsingleton. -/
theorem not_subsingleton_copulaExpectationSet_overlap :
    ¬ (copulaExpectationSet
      (TauCeti.Probability.uniformMeasure 0 2)
      (TauCeti.Probability.uniformMeasure 1 3)).Subsingleton := by
  intro hsub
  have h1 : (1 : ℝ) ∈ copulaExpectationSet
      (TauCeti.Probability.uniformMeasure 0 2)
      (TauCeti.Probability.uniformMeasure 1 3) :=
    ⟨ProbabilityTheory.Copula.frechetUpper,
      integral_abs_sub_copulaCoupling_frechetUpper_uniform.symm⟩
  have h2 : (5 / 4 : ℝ) ∈ copulaExpectationSet
      (TauCeti.Probability.uniformMeasure 0 2)
      (TauCeti.Probability.uniformMeasure 1 3) :=
    ⟨ProbabilityTheory.Copula.frechetLower,
      integral_abs_sub_copulaCoupling_frechetLower_uniform.symm⟩
  have heq : (1 : ℝ) = 5 / 4 := hsub h1 h2
  norm_num at heq

end Papers.arxiv_2111_03570

end

end
