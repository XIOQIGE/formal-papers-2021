module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamol Pender, Sergio Palomo, "Overlap Times
   in the Infinite Server Queue", arXiv:2104.14437v1, https://arxiv.org/abs/2104.14437v1. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_14437.Defs
public import Papers.arxiv_2104_14437.PointProcessBridge
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Hyperexponential.Basic
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic
public import TauCeti.Probability.Distributions.TruncatedNormal.Moments
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Tilted

/-!
# Overlap Count Distributions in the $M_t/G/\infty$ Queue

This module formalizes the customer-overlap count theory for infinite-server queues from
Sergio Palomo and Jamol Pender, *Overlap Times in the Infinite Server Queue* (`arXiv:2104.14437`),
Section 3 and Section 3.1.

## Main declarations

* `Papers.arxiv_2104_14437.queueLength_eq_sum_dirac`,
  `Papers.arxiv_2104_14437.arrivalsDuringService_eq_sum_dirac`,
  `Papers.arxiv_2104_14437.overlapCount_eq_sum_dirac`,
  `Papers.arxiv_2104_14437.exists_ordered_points_overlapCount_eq`: finite-point-configuration
  indicator representations of the queue length, arrivals during service, and overlap count.
* `Papers.arxiv_2104_14437.overlapRate`,
  `Papers.arxiv_2104_14437.hasLaw_overlapCount_mtGInf`,
  `Papers.arxiv_2104_14437.measureReal_overlapCount_eq_mtGInf_Ici`,
  `Papers.arxiv_2104_14437.measureReal_overlapCount_eq_mtGInf`: mixed-Poisson law and transient
  probability mass function for the $M_t/G/\infty$ overlap count.
* `Papers.arxiv_2104_14437.hasLaw_arrivalsDuringService_of_const`,
  `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_of_const`: constant-rate reduction
  for arrivals during a random service duration.
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_erlang`,
  `Papers.arxiv_2104_14437.hasLaw_arrivalsDuringService_erlang`: negative binomial distribution
  under Erlang service times.
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_uniform`: lower incomplete Gamma
  difference formula under Uniform service times.
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_truncatedNormal`,
  `Papers.arxiv_2104_14437.not_source_arrivalsDuringService_truncatedNormal`,
  `Papers.arxiv_2104_14437.exists_counterexample_source_arrivalsDuringService_truncatedNormal`:
  tilted truncated-normal moment formula and counterexample refuting the source's Uniform
  copy-paste formula for truncated-normal service times.
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_hyperexponential`: mixed-geometric
  probability mass function under hyperexponential service times.
* `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_general`,
  `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_general_exp_log`,
  `Papers.arxiv_2104_14437.measureReal_arrivalsDuringService_eq_iteratedDeriv_laplace`: general
  service-time expectation and $k$-th Laplace-transform derivative formulas.

## Source correspondence (`main.tex`, `arXiv:2104.14437`)

* Section 3 (Eqs. (21)–(26)): `queueLength_eq_sum_dirac`, `arrivalsDuringService_eq_sum_dirac`,
  `overlapCount_eq_sum_dirac`, `exists_ordered_points_overlapCount_eq`.
* Section 3 (Theorem 3.1): `overlapRate`, `hasLaw_overlapCount_mtGInf`,
  `measureReal_overlapCount_eq_mtGInf_Ici`, `measureReal_overlapCount_eq_mtGInf`.
* Section 3.1 (Proposition 3.2): `measureReal_arrivalsDuringService_erlang`,
  `hasLaw_arrivalsDuringService_erlang`.
* Section 3.1 (Proposition 3.3): `measureReal_arrivalsDuringService_uniform`.
* Section 3.1 (Proposition 3.4): `measureReal_arrivalsDuringService_truncatedNormal`,
  `not_source_arrivalsDuringService_truncatedNormal`,
  `exists_counterexample_source_arrivalsDuringService_truncatedNormal`.
* Section 3.1 (Proposition 3.5, `\label{mix_geo}`):
  `measureReal_arrivalsDuringService_hyperexponential`.
* Section 3.1 (Proposition 3.6, `\label{general_overlap_2}`):
  `measureReal_arrivalsDuringService_general`, `measureReal_arrivalsDuringService_general_exp_log`,
  `measureReal_arrivalsDuringService_eq_iteratedDeriv_laplace`.

## Formalization Notes

* Section 3.1 (Truncated Normal arrivals during service): the source prints the Uniform
  distribution formula $(\gamma(k+1, \lambda b) - \gamma(k+1, \lambda a)) / (\lambda(b-a)k!)$
  for a $\mathrm{TruncatedNormal}(a, b, \mu, \sigma^2)$ service time. At $(a, b, \mu, \sigma) =
  (0, 1, 0, 1)$, $\lambda = 1$, and $k = 0$, the Uniform formula gives $1 - e^{-1}$ whereas the
  true probability $\mathbb{E}[e^{-S}]$ strictly exceeds $1 - e^{-1}$
  (`not_source_arrivalsDuringService_truncatedNormal`);
  `measureReal_arrivalsDuringService_truncatedNormal` proves the exact tilted moment formula.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_14437

open Convexity Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

/-! ### Finite-Point-Configuration Representations -/

private lemma natFloor_sum_dirac_apply {ι : Type*} [Fintype ι] (x : ι → ℝ × ℝ)
    {B : Set (ℝ × ℝ)} [DecidablePred (· ∈ B)] (hB : MeasurableSet B) :
    ⌊((∑ j : ι, Measure.dirac (x j)) B).toNNReal⌋₊ = ∑ j : ι, if x j ∈ B then 1 else 0 := by
  have heval : (∑ j : ι, Measure.dirac (x j)) B = ∑ j : ι, if x j ∈ B then (1 : ℝ≥0∞) else 0 := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
        Measure.dirac_apply' _ hB]
      by_cases hxa : x a ∈ B <;> simp [hxa]
  have htoNNReal : ((∑ j : ι, Measure.dirac (x j)) B).toNNReal =
      ∑ j : ι, if x j ∈ B then (1 : ℝ≥0) else 0 := by
    rw [heval, ENNReal.toNNReal_sum (fun j _ ↦ by split_ifs <;> simp)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [htoNNReal]
  have hcast : (∑ j : ι, if x j ∈ B then (1 : ℝ≥0) else 0) =
      ((∑ j : ι, if x j ∈ B then 1 else 0 : ℕ) : ℝ≥0) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  rw [hcast, Nat.floor_natCast]

/-- On a finite Dirac configuration `(A_j, S_j)`, `queueLength` equals the number of customers
with `0 < A_j < t < A_j + S_j`. -/
theorem queueLength_eq_sum_dirac {ι : Type*} [Fintype ι] {μ : Measure (ℝ × ℝ)}
    {x : ι → ℝ × ℝ} (hμ : μ = ∑ j : ι, Measure.dirac (x j)) (t : ℝ) :
    queueLength μ t =
      ∑ j : ι, if 0 < (x j).1 ∧ (x j).1 < t ∧ t < (x j).1 + (x j).2 then 1 else 0 := by
  have hQ : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < t ∧ t < p.1 + p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
  rw [queueLength_def, hμ, natFloor_sum_dirac_apply x hQ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mem_ofPred_eq]

/-- On a finite Dirac configuration `(A_j, S_j)`, `arrivalsDuringService` equals the number of
customers arriving in `(t, t + S_tag⁺]`. -/
theorem arrivalsDuringService_eq_sum_dirac {ι : Type*} [Fintype ι] {μ : Measure (ℝ × ℝ)}
    {x : ι → ℝ × ℝ} (hμ : μ = ∑ j : ι, Measure.dirac (x j)) (t S_tag : ℝ) :
    arrivalsDuringService μ t S_tag =
      ∑ j : ι, if t < (x j).1 ∧ (x j).1 ≤ t + max S_tag 0 then 1 else 0 := by
  rw [arrivalsDuringService_def, hμ,
    natFloor_sum_dirac_apply x (measurableSet_Ioc.prod MeasurableSet.univ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [mem_prod, mem_Ioc, mem_univ, and_true]

/-- On a finite Dirac configuration `(A_j, S_j)`, `overlapCount` decomposes into arrivals during
`(t, t + S_tag⁺]` plus active customers present at time `t`. -/
theorem overlapCount_eq_sum_dirac {ι : Type*} [Fintype ι] {μ : Measure (ℝ × ℝ)}
    {x : ι → ℝ × ℝ} (hμ : μ = ∑ j : ι, Measure.dirac (x j)) (t S_tag : ℝ) :
    overlapCount μ t S_tag =
      (∑ j : ι, if t < (x j).1 ∧ (x j).1 ≤ t + max S_tag 0 then 1 else 0) +
        ∑ j : ι, if 0 < (x j).1 ∧ (x j).1 < t ∧ t < (x j).1 + (x j).2 then 1 else 0 := by
  rw [overlapCount_def, arrivalsDuringService_eq_sum_dirac hμ, queueLength_eq_sum_dirac hμ]

/-- Every finite integer-valued marked point measure admits a time-ordered finite Dirac
decomposition on which `queueLength`, `arrivalsDuringService`, and `overlapCount` are explicit
indicator counts. -/
theorem exists_ordered_points_overlapCount_eq (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (hint : μ.IsIntegerValued) (t S_tag : ℝ) :
    ∃ x : Fin ⌊(μ univ).toNNReal⌋₊ → ℝ × ℝ,
      Monotone (fun j ↦ (x j).1) ∧
      μ = ∑ j, Measure.dirac (x j) ∧
      queueLength μ t =
        (∑ j, if 0 < (x j).1 ∧ (x j).1 < t ∧ t < (x j).1 + (x j).2 then 1 else 0) ∧
      arrivalsDuringService μ t S_tag =
        (∑ j, if t < (x j).1 ∧ (x j).1 ≤ t + max S_tag 0 then 1 else 0) ∧
      overlapCount μ t S_tag =
        (∑ j, if t < (x j).1 ∧ (x j).1 ≤ t + max S_tag 0 then 1 else 0) +
          ∑ j, if 0 < (x j).1 ∧ (x j).1 < t ∧ t < (x j).1 + (x j).2 then 1 else 0 := by
  obtain ⟨x, hmono, hμ⟩ := exists_ordered_points_of_finite_integer μ hint
  exact ⟨x, hmono, hμ, queueLength_eq_sum_dirac hμ t, arrivalsDuringService_eq_sum_dirac hμ t S_tag,
    overlapCount_eq_sum_dirac hμ t S_tag⟩

/-! ### Theorem 3.1: Overlap Count Distribution in the $M_t/G/\infty$ Queue -/

/-- Conditional Poisson rate $\int_t^{t + s^+} \lambda(u)\,du + q^\infty(t)$ for the overlap
count $O(t)$ in an empty-start $M_t/G/\infty$ queue. -/
def overlapRate (lam : ℝ → ℝ) (G : Measure ℝ) (t s : ℝ) : ℝ≥0 :=
  Real.toNNReal ((∫ u in Ioc t (t + max s 0), lam u) + mtGInfMeanZero lam G t)

/-- Unfolding lemma for `overlapRate`. -/
theorem overlapRate_def (lam : ℝ → ℝ) (G : Measure ℝ) (t s : ℝ) :
    overlapRate lam G t s =
      Real.toNNReal ((∫ u in Ioc t (t + max s 0), lam u) + mtGInfMeanZero lam G t) := rfl

private lemma integrableOn_Ioc_of_locallyIntegrableOn_Ici {lam : ℝ → ℝ}
    (hlam_loc : LocallyIntegrableOn lam (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn lam (Ioc a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioc_eq_empty (not_lt.mpr hba)]
    exact integrableOn_empty
  · exact ((hlam_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha le_rfl))

/-- For a nonnegative arrival rate `lam` locally integrable on `[0, ∞)` and `0 ≤ t`,
`overlapRate lam G t` is Borel measurable in the service mark `s`. -/
theorem measurable_overlapRate {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_loc : LocallyIntegrableOn lam (Ici 0)) (G : Measure ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (overlapRate lam G t) := by
  have hmono : Monotone fun s : ℝ ↦ ∫ u in Ioc t (t + max s 0), lam u :=
    fun _ s₂ hs ↦ setIntegral_mono_set
      (integrableOn_Ioc_of_locallyIntegrableOn_Ici hlam_loc ht)
      (ae_of_all _ hlam_nn)
      (Eventually.of_forall fun _ hx ↦
        Ioc_subset_Ioc_right (add_le_add_right (max_le_max_right 0 hs) t) hx)
  exact (hmono.measurable.add measurable_const).real_toNNReal

/-- In an empty-start $M_t/G/\infty$ queue at time `t ≥ 0`, the total overlap count $O(t)$ has a
mixed Poisson law with mixing rate $\int_t^{t + \mathcal{S}^+} \lambda(u)\,du + q^\infty(t)$. -/
theorem hasLaw_overlapCount_mtGInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_meas : Measurable lam) (hlam_loc : LocallyIntegrableOn lam (Ici 0))
    {G : Measure ℝ} [IsProbabilityMeasure G]
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity lam G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P)
    {t : ℝ} (ht : 0 ≤ t) :
    HasLaw (fun ω ↦ overlapCount (N ω) t (S_tag ω))
      (mixedPoissonMeasure (G.map (overlapRate lam G t))) P := by
  let B : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < t ∧ t < p.1 + p.2}
  have hB : MeasurableSet B :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))
  have hΛ_fwd : ∀ n : ℕ, (arrivalIntensity lam G) (Ioc t (t + n) ×ˢ univ) < ∞ := by
    intro n
    rw [arrivalIntensity_def]
    exact prod_withDensity_Ioc_prod_lt_top
      (integrableOn_Ioc_of_locallyIntegrableOn_Ici hlam_loc ht) G univ
  have hlam_int_t : IntegrableOn lam (Ioc 0 t) :=
    integrableOn_Ioc_of_locallyIntegrableOn_Ici hlam_loc le_rfl
  have hΛ_B : (arrivalIntensity lam G) B < ∞ := by
    rw [arrivalIntensity_def]
    exact prod_withDensity_queue_set_lt_top hlam_int_t G
  have hdisj : ∀ s : ℝ, Disjoint (Ioc t (t + max s 0) ×ˢ univ) B := by
    intro s
    rw [Set.disjoint_left]
    rintro ⟨u, v⟩ ⟨⟨htu, _⟩, _⟩ ⟨_, hut, _⟩
    exact lt_asymm htu hut
  have hr_eq : ∀ᵐ s ∂G, (overlapRate lam G t s : ℝ≥0∞) =
      (arrivalIntensity lam G) (Ioc t (t + max s 0) ×ˢ univ) +
        if true then (arrivalIntensity lam G) B else 0 := by
    refine ae_of_all _ fun s ↦ ?_
    have hlam_int_s : IntegrableOn lam (Ioc t (t + max s 0)) :=
      integrableOn_Ioc_of_locallyIntegrableOn_Ici hlam_loc ht
    have h1 : (arrivalIntensity lam G) (Ioc t (t + max s 0) ×ˢ univ) =
        ENNReal.ofReal (∫ u in Ioc t (t + max s 0), lam u) := by
      rw [arrivalIntensity_def, prod_withDensity_Ioc_prod hlam_nn hlam_int_s G univ,
        measure_univ, mul_one]
    have h2 : (arrivalIntensity lam G) B = ENNReal.ofReal (mtGInfMeanZero lam G t) := by
      rw [← ENNReal.ofReal_toReal hΛ_B.ne, arrivalIntensity_def,
        prod_withDensity_queue_set hlam_meas hlam_nn hlam_int_t G, mtGInfMeanZero_def]
    have hnn1 : 0 ≤ ∫ u in Ioc t (t + max s 0), lam u :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hlam_nn u
    have hnn2 : 0 ≤ mtGInfMeanZero lam G t :=
      setIntegral_nonneg measurableSet_Ioc fun u _ ↦ mul_nonneg measureReal_nonneg (hlam_nn u)
    simp only [↓reduceIte]
    rw [h1, h2, ← ENNReal.ofReal_add hnn1 hnn2, overlapRate_def]
    rfl
  have hmain := hasLaw_sum_disjoint_count_with_tag hN hS hind t measurable_id MeasurableSet.univ
    hB measurable_const hΛ_fwd hΛ_B hdisj (measurable_overlapRate hlam_nn hlam_loc G ht) hr_eq
  dsimp only [B] at hmain
  simpa only [id_eq, ↓reduceIte, ← arrivalsDuringService_def, ← queueLength_def,
    ← overlapCount_def] using hmain

/-- Transient state probability mass function $\mathbb{P}(O(t) = k)$ of the $M_t/G/\infty$
overlap count integrated over $[0, \infty)$. -/
theorem measureReal_overlapCount_eq_mtGInf_Ici {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_meas : Measurable lam) (hlam_loc : LocallyIntegrableOn lam (Ici 0))
    {G : Measure ℝ} [IsProbabilityMeasure G] (hG0 : G (Iio 0) = 0)
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity lam G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    P.real {ω | overlapCount (N ω) t (S_tag ω) = k} =
      ∫ s in Ici (0 : ℝ),
        Real.exp (-((∫ u in Ioc t (t + s), lam u) + mtGInfMeanZero lam G t)) *
          ((∫ u in Ioc t (t + s), lam u) + mtGInfMeanZero lam G t) ^ k /
            (Nat.factorial k : ℝ) ∂G := by
  have hlaw := hasLaw_overlapCount_mtGInf hlam_nn hlam_meas hlam_loc hN hS hind ht
  have hr_meas := measurable_overlapRate hlam_nn hlam_loc G ht
  rw [hlaw.measureReal_eq (measurableSet_singleton k)]
  change (mixedPoissonMeasure (G.map (overlapRate lam G t))).real {k} = _
  rw [mixedPoissonMeasure_real_singleton,
    integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hae : ∀ᵐ s ∂G, s ∈ Ici (0 : ℝ) := by
    rw [ae_iff]; have hset : {s : ℝ | s ∉ Ici (0 : ℝ)} = Iio 0 := by ext s; simp
    rw [hset, hG0]
  have hind_eq : (fun s : ℝ ↦ Real.exp (-(overlapRate lam G t s : ℝ)) *
      (overlapRate lam G t s : ℝ) ^ k / (Nat.factorial k : ℝ)) =ᵐ[G]
      (Ici (0 : ℝ)).indicator fun s : ℝ ↦
        Real.exp (-((∫ u in Ioc t (t + s), lam u) + mtGInfMeanZero lam G t)) *
          ((∫ u in Ioc t (t + s), lam u) + mtGInfMeanZero lam G t) ^ k /
            (Nat.factorial k : ℝ) := by
    filter_upwards [hae] with s hs
    have hnn : 0 ≤ (∫ u in Ioc t (t + max s 0), lam u) + mtGInfMeanZero lam G t :=
      add_nonneg (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ hlam_nn u)
        (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ mul_nonneg measureReal_nonneg (hlam_nn u))
    rw [indicator_of_mem hs, overlapRate_def, Real.coe_toNNReal _ hnn, max_eq_left hs]
  rw [integral_congr_ae hind_eq, integral_indicator measurableSet_Ici]

/-- Transient state probability mass function $\mathbb{P}(O(t) = k)$ of the $M_t/G/\infty$
overlap count integrated over $(0, \infty)$ when $G((-\infty, 0]) = 0$. -/
theorem measureReal_overlapCount_eq_mtGInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_meas : Measurable lam) (hlam_loc : LocallyIntegrableOn lam (Ici 0))
    {G : Measure ℝ} [IsProbabilityMeasure G] (hG0 : G (Iic 0) = 0)
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity lam G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    P.real {ω | overlapCount (N ω) t (S_tag ω) = k} =
      ∫ s in Ioi (0 : ℝ),
        Real.exp (-((∫ u in Ioc t (t + s), lam u) + mtGInfMeanZero lam G t)) *
          ((∫ u in Ioc t (t + s), lam u) + mtGInfMeanZero lam G t) ^ k /
            (Nat.factorial k : ℝ) ∂G := by
  have hG_iio : G (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hG0
  rw [measureReal_overlapCount_eq_mtGInf_Ici hlam_nn hlam_meas hlam_loc hG_iio hN hS hind ht k]
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  have h1 : Ioi (0 : ℝ) \ Ici (0 : ℝ) = ∅ := by ext s; simp
  have h2 : Ici (0 : ℝ) \ Ioi (0 : ℝ) = {0} := by ext s; simp [le_antisymm_iff]
  rw [h1, h2, measure_empty]
  exact ⟨measure_mono_null (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl)) hG0, rfl⟩

/-! ### Constant-Arrival-Rate Bridge for Arrivals During Service -/

/-- Under a constant arrival rate `lam ≥ 0`, the number of arrivals during a random service time
`S_tag ~ G` has a mixed Poisson law with rate `lam * max S_tag 0`. -/
theorem hasLaw_arrivalsDuringService_of_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam) {G : Measure ℝ} [IsProbabilityMeasure G]
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ) :
    HasLaw (fun ω ↦ arrivalsDuringService (N ω) t (S_tag ω))
      (mixedPoissonMeasure (G.map fun s : ℝ ↦ Real.toNNReal (lam * max s 0))) P := by
  have hΛ_fwd : ∀ n : ℕ, (arrivalIntensity (fun _ ↦ lam) G) (Ioc t (t + n) ×ˢ univ) < ∞ := by
    intro n
    rw [arrivalIntensity_def]
    exact prod_withDensity_Ioc_prod_lt_top
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) G univ
  have hr_meas : Measurable fun s : ℝ ↦ Real.toNNReal (lam * max s 0) :=
    ((continuous_const.mul (continuous_id.max continuous_const)).measurable).real_toNNReal
  have hr_eq : ∀ᵐ s ∂G, ((Real.toNNReal (lam * max s 0) : ℝ≥0) : ℝ≥0∞) =
      (arrivalIntensity (fun _ ↦ lam) G) (Ioc t (t + max s 0) ×ˢ univ) := by
    refine ae_of_all _ fun s ↦ ?_
    have hnn : 0 ≤ max s 0 := le_max_right s 0
    rw [arrivalIntensity_def,
      prod_withDensity_Ioc_prod (fun _ ↦ hlam) (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        G univ,
      measure_univ, mul_one, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      add_sub_cancel_left, ENNReal.toReal_ofReal hnn, mul_comm]
    rfl
  simpa only [id_eq, ← arrivalsDuringService_def] using
    hasLaw_single_count_with_tag hN hS hind t measurable_id MeasurableSet.univ hΛ_fwd hr_meas hr_eq

/-- Under a constant arrival rate `lam ≥ 0` and nonnegative service law `G`, the probability of
`k` arrivals during service is $\mathbb{E}[e^{-\lambda S} (\lambda S)^k / k!]$. -/
theorem measureReal_arrivalsDuringService_of_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam)
    {G : Measure ℝ} [IsProbabilityMeasure G] (hG0 : G (Iio 0) = 0)
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ) (k : ℕ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      ∫ s, Real.exp (-(lam * s)) * (lam * s) ^ k / (Nat.factorial k : ℝ) ∂G := by
  have hlaw := hasLaw_arrivalsDuringService_of_const hlam hN hS hind t
  have hr_meas : Measurable fun s : ℝ ↦ Real.toNNReal (lam * max s 0) :=
    ((continuous_const.mul (continuous_id.max continuous_const)).measurable).real_toNNReal
  rw [hlaw.measureReal_eq (measurableSet_singleton k)]
  change (mixedPoissonMeasure (G.map fun s : ℝ ↦ Real.toNNReal (lam * max s 0))).real {k} = _
  rw [mixedPoissonMeasure_real_singleton,
    integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae ?_
  have hnn : ∀ᵐ s ∂G, 0 ≤ s := by
    rw [ae_iff]; have hset : {s : ℝ | ¬0 ≤ s} = Iio 0 := by ext s; simp
    rw [hset, hG0]
  filter_upwards [hnn] with s hs
  rw [max_eq_left hs, Real.coe_toNNReal _ (mul_nonneg hlam hs)]

/-! ### Proposition 3.2: Erlang Service Distribution -/

private lemma integral_poisson_pmf_gammaMeasure {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {α : ℕ} (hα : 1 ≤ α) (k : ℕ) :
    (∫ s, Real.exp (-(lam * s)) * (lam * s) ^ k / (Nat.factorial k : ℝ) ∂gammaMeasure (α : ℝ) μ) =
      (Nat.choose (k + α - 1) k : ℝ) *
        (1 - lam / (μ + lam)) ^ α * (lam / (μ + lam)) ^ k := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  have hαk_pos : (0 : ℝ) < ((α + k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hμlam : 0 < μ + lam := add_pos hμ hlam
  rw [integral_gammaMeasure_eq_integral_Ioi hα_pos hμ]
  simp only [smul_eq_mul]
  let C : ℝ := (μ ^ (α : ℝ) / Real.Gamma (α : ℝ)) * (lam ^ k / (Nat.factorial k : ℝ))
  have hcongr : (∫ s in Ioi (0 : ℝ),
      (μ ^ (α : ℝ) / Real.Gamma (α : ℝ) * s ^ ((α : ℝ) - 1) * Real.exp (-(μ * s))) *
        (Real.exp (-(lam * s)) * (lam * s) ^ k / (Nat.factorial k : ℝ))) =
      ∫ s in Ioi (0 : ℝ), C * (s ^ (((α + k : ℕ) : ℝ) - 1) * Real.exp (-((μ + lam) * s))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hpow : s ^ ((α : ℝ) - 1) * s ^ k = s ^ (((α + k : ℕ) : ℝ) - 1) := by
      rw [← Real.rpow_natCast s k, ← Real.rpow_add hs, Nat.cast_add]
      congr 1; ring
    have hexp : Real.exp (-(μ * s)) * Real.exp (-(lam * s)) = Real.exp (-((μ + lam) * s)) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp [C]
    calc (μ ^ (α : ℝ) / Real.Gamma (α : ℝ) * s ^ ((α : ℝ) - 1) * Real.exp (-(μ * s))) *
          (Real.exp (-(lam * s)) * (lam * s) ^ k / (Nat.factorial k : ℝ))
        = (μ ^ (α : ℝ) / Real.Gamma (α : ℝ)) * (lam ^ k / (Nat.factorial k : ℝ)) *
            ((s ^ ((α : ℝ) - 1) * s ^ k) * (Real.exp (-(μ * s)) * Real.exp (-(lam * s)))) := by
          rw [mul_pow]; ring
      _ = (μ ^ (α : ℝ) / Real.Gamma (α : ℝ)) * (lam ^ k / (Nat.factorial k : ℝ)) *
            (s ^ (((α + k : ℕ) : ℝ) - 1) * Real.exp (-((μ + lam) * s))) := by
          rw [hpow, hexp]
  rw [hcongr, integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hαk_pos hμlam]
  have hGα : Real.Gamma (α : ℝ) = ((α - 1).factorial : ℝ) := by
    have heq : (α : ℝ) = ((α - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hα, Nat.cast_one]; ring
    rw [heq, Real.Gamma_nat_eq_factorial]
  have hGαk : Real.Gamma ((α + k : ℕ) : ℝ) = ((k + α - 1).factorial : ℝ) := by
    have heq : ((α + k : ℕ) : ℝ) = ((k + α - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k + α), Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
    rw [heq, Real.Gamma_nat_eq_factorial]
  have hchoose : ((k + α - 1).factorial : ℝ) /
      ((k.factorial : ℝ) * ((α - 1).factorial : ℝ)) = (Nat.choose (k + α - 1) k : ℝ) := by
    have hsub : k + α - 1 - k = α - 1 := by omega
    rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ k + α - 1), hsub, ← Nat.cast_mul]
    exact (Nat.cast_div (K := ℝ)
      (hsub ▸ Nat.factorial_mul_factorial_dvd_factorial (by omega : k ≤ k + α - 1))
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _)))).symm
  have hsub1 : 1 - lam / (μ + lam) = μ / (μ + lam) := by
    field_simp [hμlam.ne']; ring
  dsimp [C]
  rw [hGα, hGαk, Real.rpow_natCast, Real.rpow_natCast, hsub1, div_pow, div_pow, ← hchoose]
  have hpow_add : (μ + lam) ^ (α + k) = (μ + lam) ^ α * (μ + lam) ^ k := pow_add _ _ _
  rw [one_pow, hpow_add]
  field_simp [hμlam.ne', (Nat.factorial_ne_zero k), (Nat.factorial_ne_zero (α - 1))]
  rw [div_pow]
  field_simp [hμlam.ne']

/-- Under constant arrival rate `lam > 0` and Erlang$(\alpha, \mu)$ service times (`1 ≤ α`), the
probability of `k` arrivals during service is $\binom{k+\alpha-1}{k}(1-\rho)^\alpha \rho^k$
with $\rho = \lambda / (\mu + \lambda)$. -/
theorem measureReal_arrivalsDuringService_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {α : ℕ} (hα : 1 ≤ α) {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (gammaMeasure (α : ℝ) μ)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (gammaMeasure (α : ℝ) μ) P)
    (hind : IndepFun N S_tag P) (t : ℝ) (k : ℕ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      (Nat.choose (k + α - 1) k : ℝ) *
        (1 - lam / (μ + lam)) ^ α * (lam / (μ + lam)) ^ k := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ := isProbabilityMeasure_gammaMeasure hα_pos hμ
  have hG0 : gammaMeasure (α : ℝ) μ (Iio 0) = 0 :=
    measure_mono_null (fun x (hx : x < 0) ↦ not_lt.mpr hx.le) (ae_iff.mp (ae_pos_gammaMeasure _ _))
  rw [measureReal_arrivalsDuringService_of_const hlam.le hG0 hN hS hind t k,
    integral_poisson_pmf_gammaMeasure hlam hμ hα k]

/-- Under constant arrival rate `lam > 0` and Erlang$(\alpha, \mu)$ service times (`1 ≤ α`), the
number of arrivals during service has a `negativeBinomialMeasure (α : ℝ) (μ / (lam + μ))` law. -/
theorem hasLaw_arrivalsDuringService_erlang {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ)
    {α : ℕ} (hα : 1 ≤ α) {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (gammaMeasure (α : ℝ) μ)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (gammaMeasure (α : ℝ) μ) P)
    (hind : IndepFun N S_tag P) (t : ℝ) :
    HasLaw (fun ω ↦ arrivalsDuringService (N ω) t (S_tag ω))
      (negativeBinomialMeasure (α : ℝ) (μ / (lam + μ))) P := by
  have hα_pos : (0 : ℝ) < (α : ℝ) := Nat.cast_pos.mpr (by omega)
  let _ := isProbabilityMeasure_gammaMeasure hα_pos hμ
  have hlamμ : 0 < lam + μ := add_pos hlam hμ
  have hp_pos : 0 < μ / (lam + μ) := div_pos hμ hlamμ
  have hp_le : μ / (lam + μ) ≤ 1 := (div_le_one hlamμ).mpr (by linarith)
  have hlaw0 := hasLaw_arrivalsDuringService_of_const hlam.le hN hS hind t
  let _ : IsProbabilityMeasure (P.map fun ω ↦ arrivalsDuringService (N ω) t (S_tag ω)) :=
    (Measure.isProbabilityMeasure_map_iff hlaw0.aemeasurable).mpr ‹_›
  let _ : IsProbabilityMeasure (negativeBinomialMeasure (α : ℝ) (μ / (lam + μ))) :=
    isProbabilityMeasure_negativeBinomialMeasure hα_pos.le hp_pos hp_le
  refine ⟨hlaw0.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hlaw0.aemeasurable
    (measurableSet_singleton k), ← measureReal_def]
  change P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} = _
  rw [measureReal_arrivalsDuringService_erlang hlam hμ hα hN hS hind t k,
    negativeBinomialMeasure_real_singleton hα_pos.le hp_pos hp_le k,
    negativeBinomialWeightReal_eq_gamma hα_pos.ne' k]
  change _ = (Real.Gamma ((k : ℝ) + (α : ℝ)) / ((k.factorial : ℝ) * Real.Gamma (α : ℝ))) *
    (μ / (lam + μ)) ^ (α : ℝ) * (1 - μ / (lam + μ)) ^ k
  rw [Real.rpow_natCast]
  have hGα : Real.Gamma (α : ℝ) = ((α - 1).factorial : ℝ) := by
    have heq : (α : ℝ) = ((α - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hα, Nat.cast_one]; ring
    rw [heq, Real.Gamma_nat_eq_factorial]
  have hGkα : Real.Gamma ((k : ℝ) + (α : ℝ)) = ((k + α - 1).factorial : ℝ) := by
    have heq : (k : ℝ) + (α : ℝ) = ((k + α - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k + α), Nat.cast_add, Nat.cast_one]; ring
    rw [heq, Real.Gamma_nat_eq_factorial]
  have hchoose : ((k + α - 1).factorial : ℝ) /
      ((k.factorial : ℝ) * ((α - 1).factorial : ℝ)) = (Nat.choose (k + α - 1) k : ℝ) := by
    have hsub : k + α - 1 - k = α - 1 := by omega
    rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ k + α - 1), hsub, ← Nat.cast_mul]
    exact (Nat.cast_div (K := ℝ)
      (hsub ▸ Nat.factorial_mul_factorial_dvd_factorial (by omega : k ≤ k + α - 1))
      (Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
        (Nat.factorial_ne_zero _)))).symm
  have hsub1 : 1 - lam / (μ + lam) = μ / (lam + μ) := by
    field_simp [hlamμ.ne']; ring
  have hsub2 : 1 - μ / (lam + μ) = lam / (μ + lam) := by
    field_simp [hlamμ.ne']; ring
  rw [hGα, hGkα, hchoose, hsub1, hsub2]

/-! ### Proposition 3.3: Uniform Service Distribution -/

/-- Under constant arrival rate `lam > 0` and $\mathrm{Uniform}(a, b)$ service times (`0 ≤ a < b`),
the probability of `k` arrivals during service is
$(\gamma(k + 1, \lambda b) - \gamma(k + 1, \lambda a)) / (\lambda (b - a) k!)$. -/
theorem measureReal_arrivalsDuringService_uniform {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam a b : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) (hab : a < b) {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (uniformMeasure a b)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (uniformMeasure a b) P)
    (hind : IndepFun N S_tag P) (t : ℝ) (k : ℕ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * b) -
        TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * a)) /
        (lam * (b - a) * (Nat.factorial k : ℝ)) := by
  let _ := isProbabilityMeasure_uniformMeasure hab
  have hG0 : uniformMeasure a b (Iio 0) = 0 := by
    rw [uniformMeasure_apply]
    have hemp : Iio (0 : ℝ) ∩ Ioc a b = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨hx0, hxa, _⟩; linarith
    rw [hemp, measure_empty, mul_zero]
  rw [measureReal_arrivalsDuringService_of_const hlam.le hG0 hN hS hind t k,
    integral_uniformMeasure hab.le, smul_eq_mul]
  have hcongr : (∫ s in a..b, Real.exp (-(lam * s)) * (lam * s) ^ k / (Nat.factorial k : ℝ)) =
      (lam ^ k / (Nat.factorial k : ℝ)) *
        ∫ s in a..b, s ^ (((k : ℝ) + 1) - 1) * Real.exp (-(lam * s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hpow : s ^ (((k : ℝ) + 1) - 1) = s ^ k := by
      simp [Real.rpow_natCast]
    rw [hpow, mul_pow]; ring
  have hint0b : IntervalIntegrable (fun s : ℝ ↦ s ^ (((k : ℝ) + 1) - 1) * Real.exp (-(lam * s)))
      volume 0 b := by
    refine Continuous.intervalIntegrable ?_ 0 b
    have heq : (fun s : ℝ ↦ s ^ (((k : ℝ) + 1) - 1) * Real.exp (-(lam * s))) =
        fun s : ℝ ↦ s ^ k * Real.exp (-(lam * s)) := by
      ext s; simp [Real.rpow_natCast]
    rw [heq]; fun_prop
  have hint0a : IntervalIntegrable (fun s : ℝ ↦ s ^ (((k : ℝ) + 1) - 1) * Real.exp (-(lam * s)))
      volume 0 a := by
    refine Continuous.intervalIntegrable ?_ 0 a
    have heq : (fun s : ℝ ↦ s ^ (((k : ℝ) + 1) - 1) * Real.exp (-(lam * s))) =
        fun s : ℝ ↦ s ^ k * Real.exp (-(lam * s)) := by
      ext s; simp [Real.rpow_natCast]
    rw [heq]; fun_prop
  rw [hcongr, ← intervalIntegral.integral_interval_sub_left hint0b hint0a,
    ← scaled_lowerIncompleteGamma_eq_integral hlam (ha.trans hab.le),
    ← scaled_lowerIncompleteGamma_eq_integral hlam ha]
  have hlam_pow : lam ^ k * lam ^ (-((k : ℝ) + 1)) = lam⁻¹ := by
    have heq : (lam ^ k : ℝ) = lam ^ (k : ℝ) := (Real.rpow_natCast lam k).symm
    rw [heq, ← Real.rpow_add hlam, show (k : ℝ) + -((k : ℝ) + 1) = (-1 : ℝ) by ring,
      Real.rpow_neg_one]
  calc (b - a)⁻¹ * ((lam ^ k / (Nat.factorial k : ℝ)) *
        (lam ^ (-((k : ℝ) + 1)) * TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * b) -
          lam ^ (-((k : ℝ) + 1)) * TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * a)))
      = (b - a)⁻¹ * ((lam ^ k * lam ^ (-((k : ℝ) + 1))) / (Nat.factorial k : ℝ) *
          (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * b) -
            TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * a))) := by ring
    _ = (TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * b) -
          TauCeti.lowerIncompleteGamma ((k : ℝ) + 1) (lam * a)) /
          (lam * (b - a) * (Nat.factorial k : ℝ)) := by
        rw [hlam_pow]
        field_simp [hlam.ne', (sub_pos.mpr hab).ne', (Nat.factorial_ne_zero k)]

/-! ### Proposition 3.4: Truncated Normal Service Distribution and Source Counterexample -/

private lemma truncatedNormalMeasure_Ioc_Iio_zero {a b : ℝ} (ha : 0 ≤ a)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    truncatedNormalMeasure m v (Ioc a b) (Iio 0) = 0 := by
  rw [truncatedNormalMeasure_eq_withDensity m hv measurableSet_Ioc,
    withDensity_apply _ measurableSet_Iio]
  have hzero : truncatedNormalPDF m v (Ioc a b) =ᵐ[volume.restrict (Iio 0)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x (hx : x < 0)
    have hnot : x ∉ Ioc a b := fun hmem ↦ by linarith [hx, hmem.1]
    rw [Pi.zero_apply, truncatedNormalPDF_eq_ofReal, truncatedNormalPDFReal_of_notMem hnot,
      ENNReal.ofReal_zero]
  rw [lintegral_congr_ae hzero]
  simp

/-- Under constant arrival rate `lam > 0` and $\mathrm{TruncatedNormal}(a, b, \mu, \sigma^2)$
service times (`0 ≤ a < b`, `0 < σ`), the probability of `k` arrivals during service is the
exponentially tilted truncated-normal $k$-th moment formula. -/
theorem measureReal_arrivalsDuringService_truncatedNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam a b μ σ : ℝ} (hlam : 0 < lam)
    (ha : 0 ≤ a) (hab : a < b) (hσ : 0 < σ)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      (arrivalIntensity (fun _ ↦ lam) (truncatedNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ (Ioc a b))))
    {S_tag : Ω → ℝ}
    (hS : HasLaw S_tag (truncatedNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩ (Ioc a b)) P)
    (hind : IndepFun N S_tag P) (t : ℝ) (k : ℕ) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      (lam ^ k * Real.exp (lam ^ 2 * σ ^ 2 / 2 - lam * μ) / (Nat.factorial k : ℝ)) *
        ((gaussianReal (μ - lam * σ ^ 2) v).real (Ioc a b) /
          (gaussianReal μ v).real (Ioc a b)) *
        ∫ x, x ^ k ∂truncatedNormalMeasure (μ - lam * σ ^ 2) v (Ioc a b) := by
  intro v
  change IsPoissonRandomMeasure P N
    (arrivalIntensity (fun _ ↦ lam) (truncatedNormalMeasure μ v (Ioc a b))) at hN
  change HasLaw S_tag (truncatedNormalMeasure μ v (Ioc a b)) P at hS
  have hv : v ≠ 0 := by
    intro h
    have : σ ^ 2 = 0 := congrArg NNReal.toReal h
    nlinarith
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hpre : Real.toEReal ⁻¹' Ioo (a : EReal) (b : EReal) ⊆ Ioc a b := by
    intro x hx
    simp only [mem_preimage, mem_Ioo, EReal.coe_lt_coe_iff] at hx
    exact ⟨hx.1, hx.2.le⟩
  let _ := isProbabilityMeasure_truncatedNormalMeasure_of_lt (m := μ) hv
    (EReal.coe_lt_coe_iff.mpr hab) hpre
  have hG0 : truncatedNormalMeasure μ v (Ioc a b) (Iio 0) = 0 :=
    truncatedNormalMeasure_Ioc_Iio_zero (b := b) ha μ hv
  rw [measureReal_arrivalsDuringService_of_const hlam.le hG0 hN hS hind t k]
  have htilt_param : μ + v * (-lam) = μ - lam * σ ^ 2 := by
    rw [hv_coe]; ring
  have hmgf_exp : μ * (-lam) + v * (-lam) ^ 2 / 2 = lam ^ 2 * σ ^ 2 / 2 - lam * μ := by
    rw [hv_coe]; ring
  have hZ : ∫ x, Real.exp ((-lam) * x) ∂gaussianReal μ v =
      Real.exp (lam ^ 2 * σ ^ 2 / 2 - lam * μ) := by
    have hmgf := congrFun (mgf_id_gaussianReal (μ := μ) (v := v)) (-lam)
    simp only [mgf, id_eq] at hmgf
    rw [hmgf, hmgf_exp]
  have hset_tilt : (∫ x in Ioc a b, Real.exp ((-lam) * x) * x ^ k ∂gaussianReal μ v) =
      Real.exp (lam ^ 2 * σ ^ 2 / 2 - lam * μ) *
        ∫ x in Ioc a b, x ^ k ∂gaussianReal (μ - lam * σ ^ 2) v := by
    have h := setIntegral_tilted (μ := gaussianReal μ v) ((-lam) * ·) (fun x : ℝ ↦ x ^ k) (Ioc a b)
    rw [gaussianReal_tilted_mul, htilt_param, hZ] at h
    have hexp_ne : Real.exp (lam ^ 2 * σ ^ 2 / 2 - lam * μ) ≠ 0 := Real.exp_ne_zero _
    simp_rw [smul_eq_mul, div_mul_eq_mul_div] at h
    rw [integral_div] at h
    exact ((div_eq_iff hexp_ne).mp h.symm).trans (mul_comm _ _)
  have hcond1 : (∫ x, Real.exp (-(lam * x)) * (lam * x) ^ k / (Nat.factorial k : ℝ)
      ∂truncatedNormalMeasure μ v (Ioc a b)) =
      ((gaussianReal μ v).real (Ioc a b))⁻¹ * (lam ^ k / (Nat.factorial k : ℝ)) *
        ∫ x in Ioc a b, Real.exp ((-lam) * x) * x ^ k ∂gaussianReal μ v := by
    rw [truncatedNormalMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, mul_assoc]
    congr 1
    have hcongr : (∫ x in Ioc a b, Real.exp (-(lam * x)) * (lam * x) ^ k / (Nat.factorial k : ℝ)
        ∂gaussianReal μ v) =
        ∫ x in Ioc a b, (lam ^ k / (Nat.factorial k : ℝ)) * (Real.exp ((-lam) * x) * x ^ k)
          ∂gaussianReal μ v := by
      refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [mul_pow, neg_mul]; ring
    rw [hcongr, integral_const_mul]
  have hcond2 : (∫ x, x ^ k ∂truncatedNormalMeasure (μ - lam * σ ^ 2) v (Ioc a b)) =
      ((gaussianReal (μ - lam * σ ^ 2) v).real (Ioc a b))⁻¹ *
        ∫ x in Ioc a b, x ^ k ∂gaussianReal (μ - lam * σ ^ 2) v := by
    rw [truncatedNormalMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul]
  have hmass_ne : (gaussianReal (μ - lam * σ ^ 2) v).real (Ioc a b) ≠ 0 := by
    refine (measureReal_gaussianReal_pos (μ - lam * σ ^ 2) hv
      (EReal.coe_lt_coe_iff.mpr hab) hpre).ne'
  rw [hcond1, hset_tilt, hcond2]
  field_simp [hmass_ne]

/-- Counterexample refuting Eq. (60) of `arXiv:2104.14437`: for
`S_tag ~ TruncatedNormal(0, 1, 0, 1)`, `lam = 1`, and `k = 0`, the probability of `0` arrivals
during service strictly exceeds the Uniform formula
$(\gamma(1, 1) - \gamma(1, 0)) / (1 \cdot (1 - 0) \cdot 0!) = 1 - e^{-1}$. -/
theorem not_source_arrivalsDuringService_truncatedNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      (arrivalIntensity (fun _ ↦ (1 : ℝ)) (truncatedNormalMeasure 0 1 (Ioc 0 1))))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (truncatedNormalMeasure 0 1 (Ioc 0 1)) P)
    (hind : IndepFun N S_tag P) (t : ℝ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = 0} ≠
      (TauCeti.lowerIncompleteGamma ((0 : ℝ) + 1) (1 * 1) -
        TauCeti.lowerIncompleteGamma ((0 : ℝ) + 1) (1 * 0)) /
        (1 * (1 - 0) * (Nat.factorial 0 : ℝ)) := by
  have hpre : Real.toEReal ⁻¹' Ioo ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) ⊆ Ioc 0 1 := by
    intro x hx
    simp only [mem_preimage, mem_Ioo, EReal.coe_lt_coe_iff] at hx
    exact ⟨hx.1, hx.2.le⟩
  let _ := isProbabilityMeasure_truncatedNormalMeasure_of_lt (m := 0) (v := 1) one_ne_zero
    (EReal.coe_lt_coe_iff.mpr zero_lt_one) hpre
  have hG0 : truncatedNormalMeasure 0 1 (Ioc 0 1) (Iio 0) = 0 :=
    truncatedNormalMeasure_Ioc_Iio_zero (b := 1) le_rfl 0 one_ne_zero
  have hlhs : P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = 0} =
      ∫ x, Real.exp (-x) ∂truncatedNormalMeasure 0 1 (Ioc 0 1) := by
    rw [measureReal_arrivalsDuringService_of_const zero_le_one hG0 hN hS hind t 0]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp
  have hrhs : (TauCeti.lowerIncompleteGamma ((0 : ℝ) + 1) (1 * 1) -
      TauCeti.lowerIncompleteGamma ((0 : ℝ) + 1) (1 * 0)) /
      (1 * (1 - 0) * (Nat.factorial 0 : ℝ)) = 1 - Real.exp (-1) := by
    simp only [zero_add, mul_one, mul_zero,
      TauCeti.lowerIncompleteGamma_eq_zero_of_nonpos_right _ le_rfl,
      sub_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have hreg := TauCeti.regularizedGamma_one (x := 1) zero_le_one
    rw [TauCeti.regularizedGamma_eq_div, Real.Gamma_one, div_one] at hreg
    exact hreg
  rw [hlhs, hrhs]
  have hc_pos : 0 < (gaussianReal 0 1).real (Ioc 0 1) :=
    measureReal_gaussianReal_pos 0 one_ne_zero (EReal.coe_lt_coe_iff.mpr zero_lt_one) hpre
  have hg_cont : Continuous (ProbabilityTheory.gaussianPDFReal 0 1) := by
    unfold ProbabilityTheory.gaussianPDFReal; fun_prop
  have hc_eq : (gaussianReal 0 1).real (Ioc 0 1) =
      ∫ x in Ioc (0 : ℝ) 1, ProbabilityTheory.gaussianPDFReal 0 1 x := by
    rw [measureReal_def, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      withDensity_apply _ measurableSet_Ioc]
    have hpdf : ∀ x : ℝ, gaussianPDF 0 1 x =
        ENNReal.ofReal (ProbabilityTheory.gaussianPDFReal 0 1 x) := fun _ ↦ rfl
    simp_rw [hpdf]
    rw [← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Ioc
        (ae_of_all _ fun x ↦ gaussianPDFReal_nonneg 0 1 x),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ ↦
        gaussianPDFReal_nonneg 0 1 x)]
  have htn_int : (∫ x, Real.exp (-x) ∂truncatedNormalMeasure 0 1 (Ioc 0 1)) =
      (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * ProbabilityTheory.gaussianPDFReal 0 1 x) /
        (gaussianReal 0 1).real (Ioc 0 1) := by
    rw [truncatedNormalMeasure_def, ProbabilityTheory.cond, integral_smul_measure,
      ENNReal.toReal_inv, ← measureReal_def, smul_eq_mul, inv_mul_eq_div,
      gaussianReal_of_var_ne_zero 0 one_ne_zero,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun x : ℝ ↦ Real.exp (-x)) measurableSet_Ioc]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [toReal_gaussianPDF, smul_eq_mul, mul_comm]
  have hunif_int : (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x)) = 1 - Real.exp (-1) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -Real.exp (-t)) (Real.exp (-x)) x := by
      intro x _
      simpa using (((hasDerivAt_id x).fun_neg.exp).fun_neg)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 1)]
    simp; ring
  let μ₀ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀]⟩
  let f : ℝ → ℝ := fun x ↦ Real.exp (-x)
  let g : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1
  let h : ℝ × ℝ → ℝ := fun p ↦ (f p.1 - f p.2) * (g p.1 - g p.2)
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have h_cont : Continuous h :=
    ((hf_cont.comp continuous_fst).sub (hf_cont.comp continuous_snd)).mul
      ((hg_cont.comp continuous_fst).sub (hg_cont.comp continuous_snd))
  have hf_int : Integrable f μ₀ := hf_cont.integrableOn_Ioc
  have hg_int : Integrable g μ₀ := hg_cont.integrableOn_Ioc
  have hfg_int : Integrable (fun x ↦ f x * g x) μ₀ := (hf_cont.mul hg_cont).integrableOn_Ioc
  have h_int : Integrable h (μ₀.prod μ₀) := by
    have hcompact : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
    have hint_on : IntegrableOn h (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (volume.prod volume) :=
      h_cont.continuousOn.integrableOn_compact hcompact
    rw [show μ₀.prod μ₀ = (volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) from
      Measure.prod_restrict (Ioc (0 : ℝ) 1) (Ioc (0 : ℝ) 1)]
    exact hint_on.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hc_norm_pos : 0 < (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by
    norm_num; positivity
  have h_nonneg_on : ∀ x ∈ Ioc (0 : ℝ) 1, ∀ y ∈ Ioc (0 : ℝ) 1, 0 ≤ h (x, y) := by
    intro x hx y hy
    dsimp [h, f, g]
    unfold ProbabilityTheory.gaussianPDFReal
    rcases le_total x y with hxy | hyx
    · have h1 : 0 ≤ Real.exp (-x) - Real.exp (-y) :=
        sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hxy))
      have h2 : 0 ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) -
          (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
        rw [← mul_sub]
        refine mul_nonneg hc_norm_pos.le (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_))
        have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith [hx.1, hy.1]
        norm_num; linarith
      exact mul_nonneg h1 h2
    · have h1 : Real.exp (-x) - Real.exp (-y) ≤ 0 :=
        sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hyx))
      have h2 : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (1 : ℝ≥0))) -
          (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(y - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 0 := by
        rw [← mul_sub]
        refine mul_nonpos_of_nonneg_of_nonpos hc_norm_pos.le
          (sub_nonpos.mpr (Real.exp_le_exp.mpr ?_))
        have hsq : y ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, hy.1]
        norm_num; linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1 h2
  have h_ae_nonneg : 0 ≤ᵐ[μ₀.prod μ₀] h := by
    have hs_meas : MeasurableSet {p : ℝ × ℝ | 0 ≤ h p} :=
      measurableSet_le measurable_const h_cont.measurable
    change ∀ᵐ p ∂(μ₀.prod μ₀), p ∈ {p : ℝ × ℝ | 0 ≤ h p}
    rw [Measure.ae_prod_mem_iff_ae_ae_mem hs_meas]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact h_nonneg_on x hx y hy
  have h_int_pos : 0 < ∫ p, h p ∂(μ₀.prod μ₀) := by
    rw [integral_pos_iff_support_of_nonneg_ae h_ae_nonneg h_int]
    let U : Set (ℝ × ℝ) := Function.support h ∩ (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)
    have hU_open : IsOpen U := h_cont.isOpen_support.inter (isOpen_Ioo.prod isOpen_Ioo)
    have hp0 : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∈ U := by
      refine ⟨?_, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      rw [Function.mem_support]
      dsimp [h, f, g]
      unfold ProbabilityTheory.gaussianPDFReal
      have h1 : Real.exp (-(3 / 4 : ℝ)) < Real.exp (-(1 / 4 : ℝ)) :=
        Real.exp_lt_exp.mpr (by norm_num)
      have h2 : (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
          Real.exp (-((3 / 4 : ℝ) - 0) ^ 2 / (2 * (1 : ℝ≥0))) <
          (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ *
            Real.exp (-((1 / 4 : ℝ) - 0) ^ 2 / (2 * (1 : ℝ≥0))) := by
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hc_norm_pos
        norm_num
      exact mul_ne_zero (sub_ne_zero.mpr h1.ne') (sub_ne_zero.mpr h2.ne')
    have hU_sub : U ⊆ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 :=
      inter_subset_right.trans (Set.prod_mono Ioo_subset_Ioc_self Ioo_subset_Ioc_self)
    have hvol_pos : 0 < (volume.prod volume) U := hU_open.measure_pos _ ⟨_, hp0⟩
    refine lt_of_lt_of_le hvol_pos ?_
    calc (volume.prod volume) U
        = ((volume.prod volume).restrict (Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1)) U := by
            rw [Measure.restrict_apply hU_open.measurableSet, inter_eq_left.mpr hU_sub]
      _ ≤ (μ₀.prod μ₀) (Function.support h) := by
            rw [Measure.prod_restrict]
            exact measure_mono inter_subset_left
  have h_fubini : (∫ p, h p ∂(μ₀.prod μ₀)) =
      2 * ((∫ x, f x * g x ∂μ₀) - (∫ x, f x ∂μ₀) * (∫ x, g x ∂μ₀)) := by
    rw [integral_prod h h_int]
    have hinner (x : ℝ) : (∫ y, h (x, y) ∂μ₀) =
        f x * g x - f x * (∫ y, g y ∂μ₀) - g x * (∫ y, f y ∂μ₀) + ∫ y, f y * g y ∂μ₀ := by
      have heq : (fun y ↦ h (x, y)) = fun y ↦
          (f x * g x - f x * g y) - (g x * f y - f y * g y) := by
        ext y; dsimp [h]; ring
      have hi1 : Integrable (fun y ↦ f x * g x - f x * g y) μ₀ :=
        (integrable_const _).sub (hg_int.const_mul _)
      have hi2 : Integrable (fun y ↦ g x * f y - f y * g y) μ₀ :=
        (hf_int.const_mul _).sub hfg_int
      rw [heq, integral_sub hi1 hi2,
        integral_sub (integrable_const _) (hg_int.const_mul _),
        integral_sub (hf_int.const_mul _) hfg_int,
        integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      ring
    simp_rw [hinner]
    have ho1 : Integrable (fun x ↦ f x * g x - f x * (∫ y, g y ∂μ₀) - g x * (∫ y, f y ∂μ₀)) μ₀ :=
      (hfg_int.sub (hf_int.mul_const _)).sub (hg_int.mul_const _)
    have ho2 : Integrable (fun x ↦ f x * g x - f x * (∫ y, g y ∂μ₀)) μ₀ :=
      hfg_int.sub (hf_int.mul_const _)
    rw [integral_add ho1 (integrable_const _),
      integral_sub ho2 (hg_int.mul_const _),
      integral_sub hfg_int (hf_int.mul_const _),
      integral_mul_const, integral_mul_const, integral_const, probReal_univ, one_smul]
    ring
  rw [h_fubini] at h_int_pos
  have hdiff_pos : 0 < (∫ x, f x * g x ∂μ₀) - (∫ x, f x ∂μ₀) * (∫ x, g x ∂μ₀) := by linarith
  have hlt : (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x)) <
      (∫ x in Ioc (0 : ℝ) 1, Real.exp (-x) * ProbabilityTheory.gaussianPDFReal 0 1 x) /
        (gaussianReal 0 1).real (Ioc 0 1) := by
    rw [lt_div_iff₀ hc_pos, hc_eq]
    exact sub_pos.mp hdiff_pos
  rw [← htn_int, hunif_int] at hlt
  exact hlt.ne'

/-- Existential witness confirming that the hypotheses of
`not_source_arrivalsDuringService_truncatedNormal` are jointly satisfiable on a genuine
marked Poisson arrival process with `TruncatedNormal(0, 1, 0, 1)` service times. -/
theorem exists_counterexample_source_arrivalsDuringService_truncatedNormal :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × ℝ)) (S_tag : Ω → ℝ),
      IsPoissonRandomMeasure P N
        (arrivalIntensity (fun _ ↦ (1 : ℝ)) (truncatedNormalMeasure 0 1 (Ioc 0 1))) ∧
      HasLaw S_tag (truncatedNormalMeasure 0 1 (Ioc 0 1)) P ∧
      IndepFun N S_tag P ∧
      P.real {ω | arrivalsDuringService (N ω) 0 (S_tag ω) = 0} ≠
        (TauCeti.lowerIncompleteGamma ((0 : ℝ) + 1) (1 * 1) -
          TauCeti.lowerIncompleteGamma ((0 : ℝ) + 1) (1 * 0)) /
          (1 * (1 - 0) * (Nat.factorial 0 : ℝ)) := by
  have hpre : Real.toEReal ⁻¹' Ioo ((0 : ℝ) : EReal) ((1 : ℝ) : EReal) ⊆ Ioc 0 1 := by
    intro x hx
    simp only [mem_preimage, mem_Ioo, EReal.coe_lt_coe_iff] at hx
    exact ⟨hx.1, hx.2.le⟩
  let _ := isProbabilityMeasure_truncatedNormalMeasure_of_lt (m := 0) (v := 1) one_ne_zero
    (EReal.coe_lt_coe_iff.mpr zero_lt_one) hpre
  obtain ⟨Ω, instΩ, P, instP, N, S_tag, hN, hS, hind⟩ :=
    exists_marked_poisson_process_with_tag (fun _ ↦ (1 : ℝ)) (truncatedNormalMeasure 0 1 (Ioc 0 1))
  exact ⟨Ω, instΩ, P, instP, N, S_tag, hN, hS, hind,
    not_source_arrivalsDuringService_truncatedNormal hN hS hind 0⟩

/-! ### Proposition 3.5: Hyperexponential Service Distribution -/

/-- Under constant arrival rate `lam > 0` and $\mathrm{Hyperexponential}(p, \mu)$ service times
(`∀ j, 0 < μ j`), the probability of `k` arrivals during service is the mixed-geometric
probability $\sum_j p_j (1 - \rho_j) \rho_j^k$ with $\rho_j = \lambda / (\mu_j + \lambda)$. -/
theorem measureReal_arrivalsDuringService_hyperexponential {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) {μ : ι → ℝ} (hμ : ∀ j, 0 < μ j)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (hyperexponentialMeasure p μ)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (hyperexponentialMeasure p μ) P)
    (hind : IndepFun N S_tag P) (t : ℝ) (k : ℕ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      ∑ j : ι, (p.weights j : ℝ) * (1 - lam / (μ j + lam)) * (lam / (μ j + lam)) ^ k := by
  let _ := @isProbabilityMeasure_hyperexponentialMeasure ι _ p μ (fun j _ ↦ hμ j)
  have hG0 : hyperexponentialMeasure p μ (Iio 0) = 0 :=
    measure_mono_null (fun x (hx : x < 0) ↦ not_lt.mpr hx.le)
      (ae_iff.mp (ae_pos_hyperexponentialMeasure p μ))
  rw [measureReal_arrivalsDuringService_of_const hlam.le hG0 hN hS hind t k]
  have hint_exp (j : ι) : Integrable
      (fun x : ℝ ↦ Real.exp (-(lam * x)) * (lam * x) ^ k / (Nat.factorial k : ℝ))
      (expMeasure (μ j)) := by
    rw [expMeasure, integrable_gammaMeasure_iff_integrableOn_Ioi zero_lt_one (hμ j)]
    simp only [smul_eq_mul, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
    have hcongr : (fun x : ℝ ↦ μ j ^ (1 : ℝ) * Real.exp (-(μ j * x)) *
        (Real.exp (-(lam * x)) * (lam * x) ^ k / (Nat.factorial k : ℝ))) =
        fun x : ℝ ↦ (μ j * lam ^ k / (Nat.factorial k : ℝ)) *
          (x ^ (((k + 1 : ℕ) : ℝ) - 1) * Real.exp (-((μ j + lam) * x))) := by
      ext x
      have hexp : Real.exp (-(μ j * x)) * Real.exp (-(lam * x)) =
          Real.exp (-((μ j + lam) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.rpow_one, mul_pow, show (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) by push_cast; ring,
        Real.rpow_natCast]
      calc μ j * Real.exp (-(μ j * x)) * (Real.exp (-(lam * x)) * (lam ^ k * x ^ k) / ↑k.factorial)
          = (μ j * lam ^ k / ↑k.factorial) *
              (x ^ k * (Real.exp (-(μ j * x)) * Real.exp (-(lam * x)))) := by ring
        _ = (μ j * lam ^ k / ↑k.factorial) * (x ^ k * Real.exp (-((μ j + lam) * x))) := by
              rw [hexp]
    rw [hcongr]
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (k : ℝ))
      (b := μ j + lam) (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one
      (add_pos (hμ j) hlam)).congr_fun
      (fun x _ ↦ by
        simp only [Real.rpow_natCast, neg_add_rev, Real.rpow_one, Nat.cast_add, Nat.cast_one,
          add_sub_cancel_right, mul_eq_mul_left_iff, Real.exp_eq_exp]
        left; ring)
      measurableSet_Ioi |>.const_mul _
  have hint : Integrable
      (fun x : ℝ ↦ Real.exp (-(lam * x)) * (lam * x) ^ k / (Nat.factorial k : ℝ))
      (hyperexponentialMeasure p μ) :=
    (integrable_hyperexponentialMeasure_iff (fun j _ ↦ hμ j)).mpr fun j _ ↦ hint_exp j
  rw [integral_hyperexponentialMeasure (fun j _ ↦ hμ j) hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, expMeasure]
  have h1 := integral_poisson_pmf_gammaMeasure hlam (hμ j) (α := 1) le_rfl k
  simp only [Nat.cast_one, add_tsub_cancel_right, Nat.choose_self, Nat.cast_one, one_mul,
    pow_one] at h1
  rw [h1]
  ring

/-! ### Proposition 3.6: General Nonnegative Service Law and Laplace Derivatives -/

/-- Under constant arrival rate `lam ≥ 0` and general nonnegative service law `G`, the probability
of `k` arrivals during service equals $(\lambda^k / k!) \mathbb{E}[S^k e^{-\lambda S}]$. -/
theorem measureReal_arrivalsDuringService_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam)
    {G : Measure ℝ} [IsProbabilityMeasure G] (hG0 : G (Iio 0) = 0)
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ) (k : ℕ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      lam ^ k / (Nat.factorial k : ℝ) * ∫ s, s ^ k * Real.exp (-(lam * s)) ∂G := by
  rw [measureReal_arrivalsDuringService_of_const hlam hG0 hN hS hind t k, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [mul_pow]; ring

/-- Log-exponent form $(\lambda^k / k!) \mathbb{E}[e^{-\lambda S + k \log S}]$ when `k = 0` or
`G {0} = 0`. -/
theorem measureReal_arrivalsDuringService_general_exp_log {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam)
    {G : Measure ℝ} [IsProbabilityMeasure G] (hG0 : G (Iio 0) = 0)
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P)
    (t : ℝ) {k : ℕ} (hk0 : k = 0 ∨ G {0} = 0) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      lam ^ k / (Nat.factorial k : ℝ) * ∫ s, Real.exp (-(lam * s) + (k : ℝ) * Real.log s) ∂G := by
  rw [measureReal_arrivalsDuringService_general hlam hG0 hN hS hind t k]
  congr 1
  rcases hk0 with rfl | hGzero
  · refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    simp
  · refine integral_congr_ae ?_
    have hpos : ∀ᵐ s ∂G, 0 < s := by
      rw [ae_iff]
      have hset : {s : ℝ | ¬0 < s} = Iio 0 ∪ {0} := by
        ext s; simp [not_lt, le_iff_lt_or_eq]
      rw [hset, measure_union_null hG0 hGzero]
    filter_upwards [hpos] with s hs
    rw [Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hs]; ring_nf

private lemma exp_neg_mul_rpow_le_const (n : ℕ) {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    s ^ n * Real.exp (-(c * s)) ≤ (Nat.factorial n : ℝ) / c ^ n := by
  have hu : 0 ≤ c * s := mul_nonneg hc.le hs
  have hfact_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow : (c * s) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp (c * s) := by
    have h1 := Real.pow_div_factorial_le_exp (c * s) hu n
    exact ((div_le_iff₀ hfact_pos).mp h1).trans_eq (mul_comm _ _)
  have hexp_inv : Real.exp (c * s) * Real.exp (-(c * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : c ^ n * (s ^ n * Real.exp (-(c * s))) ≤ (Nat.factorial n : ℝ) := by
    calc c ^ n * (s ^ n * Real.exp (-(c * s)))
        = (c * s) ^ n * Real.exp (-(c * s)) := by rw [mul_pow]; ring
      _ ≤ ((Nat.factorial n : ℝ) * Real.exp (c * s)) * Real.exp (-(c * s)) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = (Nat.factorial n : ℝ) := by rw [mul_assoc, hexp_inv, mul_one]
  exact (le_div_iff₀' (pow_pos hc n)).mpr hmul

private lemma iteratedDeriv_laplace_eq {G : Measure ℝ} [IsProbabilityMeasure G]
    (hG0 : G (Iio 0) = 0) (k : ℕ) {r : ℝ} (hr : 0 < r) :
    iteratedDeriv k (fun x : ℝ ↦ ∫ s, Real.exp (-(x * s)) ∂G) r =
      ∫ s, (-s) ^ k * Real.exp (-(r * s)) ∂G := by
  have hnn : ∀ᵐ s ∂G, 0 ≤ s := by
    rw [ae_iff]; have hset : {s : ℝ | ¬0 ≤ s} = Iio 0 := by ext s; simp
    rw [hset, hG0]
  have hopen : ∀ n : ℕ, ∀ x ∈ Ioi (0 : ℝ),
      iteratedDeriv n (fun z : ℝ ↦ ∫ s, Real.exp (-(z * s)) ∂G) x =
        ∫ s, (-s) ^ n * Real.exp (-(x * s)) ∂G := by
    intro n
    induction n with
    | zero =>
      intro x _
      simp
    | succ n ih =>
      intro x hx
      have hx0 : 0 < x := hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n (fun z : ℝ ↦ ∫ s, Real.exp (-(z * s)) ∂G) =ᶠ[𝓝 x]
          fun z : ℝ ↦ ∫ s, (-s) ^ n * Real.exp (-(z * s)) ∂G := by
        filter_upwards [Ioi_mem_nhds hx0] with z hz
        exact ih z hz
      rw [hev.deriv_eq]
      let ε : ℝ := x / 2
      have hε : 0 < ε := half_pos hx0
      let C : ℝ := (Nat.factorial (n + 1) : ℝ) / ε ^ (n + 1)
      have hF_meas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable
          (fun s : ℝ ↦ (-s) ^ n * Real.exp (-(z * s))) G :=
        Eventually.of_forall fun z ↦ Measurable.aestronglyMeasurable (by fun_prop)
      have hF_int : Integrable (fun s : ℝ ↦ (-s) ^ n * Real.exp (-(x * s))) G := by
        refine (integrable_const ((Nat.factorial n : ℝ) / x ^ n)).mono'
          (Measurable.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards [hnn] with s hs
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hs,
          abs_of_nonneg (Real.exp_nonneg _)]
        exact exp_neg_mul_rpow_le_const n hx0 hs
      have hF'_meas : AEStronglyMeasurable (fun s : ℝ ↦ (-s) ^ (n + 1) * Real.exp (-(x * s))) G :=
        Measurable.aestronglyMeasurable (by fun_prop)
      have hbound : ∀ᵐ s ∂G, ∀ z ∈ Metric.ball x ε,
          ‖(-s) ^ (n + 1) * Real.exp (-(z * s))‖ ≤ C := by
        filter_upwards [hnn] with s hs z hz
        rw [Metric.mem_ball, Real.dist_eq] at hz
        have hz_ge : ε ≤ z := by
          have := (abs_sub_lt_iff.mp hz).2
          dsimp [ε] at *; linarith
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_of_nonneg hs,
          abs_of_nonneg (Real.exp_nonneg _)]
        calc s ^ (n + 1) * Real.exp (-(z * s))
            ≤ s ^ (n + 1) * Real.exp (-(ε * s)) :=
              mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hz_ge hs)))
                (pow_nonneg hs _)
          _ ≤ C := exp_neg_mul_rpow_le_const (n + 1) hε hs
      have hderiv : ∀ᵐ s ∂G, ∀ z ∈ Metric.ball x ε,
          HasDerivAt (fun w : ℝ ↦ (-s) ^ n * Real.exp (-(w * s)))
            ((-s) ^ (n + 1) * Real.exp (-(z * s))) z := by
        refine ae_of_all _ fun s z _ ↦ ?_
        have h1 : HasDerivAt (fun w : ℝ ↦ -(w * s)) (-s) z := by
          have h0 : HasDerivAt (fun w : ℝ ↦ -w * s) (-s) z := by
            simpa using (hasDerivAt_id z).neg.mul_const s
          exact h0.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by ring)
        convert (h1.exp.const_mul ((-s) ^ n)) using 1
        rw [pow_succ]; ring
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x hε)
        hF_meas hF_int hF'_meas hbound (integrable_const C) hderiv).2.deriv
  exact hopen k r hr

/-- Laplace-transform derivative representation
$\mathbb{P}(N(t + \mathcal{S}) - N(t) = k) =
\frac{(-\lambda)^k}{k!} \frac{\partial^k}{\partial \lambda^k} \mathbb{E}[e^{-\lambda \mathcal{S}}]$
for `0 < lam`. -/
theorem measureReal_arrivalsDuringService_eq_iteratedDeriv_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 < lam)
    {G : Measure ℝ} [IsProbabilityMeasure G] (hG0 : G (Iio 0) = 0)
    {N : Ω → Measure (ℝ × ℝ)} (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) G))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag G P) (hind : IndepFun N S_tag P) (t : ℝ) (k : ℕ) :
    P.real {ω | arrivalsDuringService (N ω) t (S_tag ω) = k} =
      (-lam) ^ k / (Nat.factorial k : ℝ) *
        iteratedDeriv k (fun r : ℝ ↦ ∫ s, Real.exp (-(r * s)) ∂G) lam := by
  rw [measureReal_arrivalsDuringService_general hlam.le hG0 hN hS hind t k,
    iteratedDeriv_laplace_eq hG0 k hlam]
  have hcongr : (∫ s, (-s) ^ k * Real.exp (-(lam * s)) ∂G) =
      (-1 : ℝ) ^ k * ∫ s, s ^ k * Real.exp (-(lam * s)) ∂G := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    rw [neg_pow]; ring
  rw [hcongr]
  have hlam_neg : (-lam) ^ k * (-1 : ℝ) ^ k = lam ^ k := by
    rw [← mul_pow]; ring
  calc lam ^ k / (Nat.factorial k : ℝ) * ∫ s, s ^ k * Real.exp (-(lam * s)) ∂G
      = ((-lam) ^ k * (-1 : ℝ) ^ k) / (Nat.factorial k : ℝ) *
          ∫ s, s ^ k * Real.exp (-(lam * s)) ∂G := by rw [hlam_neg]
    _ = (-lam) ^ k / (Nat.factorial k : ℝ) *
          ((-1 : ℝ) ^ k * ∫ s, s ^ k * Real.exp (-(lam * s)) ∂G) := by ring

end Papers.arxiv_2104_14437

end
