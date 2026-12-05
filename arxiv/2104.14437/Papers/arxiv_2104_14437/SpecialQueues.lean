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
public import Papers.arxiv_2104_14437.OverlapCounts
public import Papers.arxiv_2104_14437.PairwiseOverlap
public import Papers.arxiv_2104_14437.PointProcessBridge
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Geometric.Basic
public import TauCeti.Probability.Distributions.Hyperexponential.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2104_14437.ResidualOverlap
import TauCeti.Probability.Distributions.Poisson.Mixed.Basic
import TauCeti.Probability.GeneratingFunction

/-!
# Specialized Infinite-Server Queue Overlap Distributions

Formalization of Section 3.1 specialized overlap count distributions (Proposition 3.7,
Corollary 3.8, Theorem 3.9, and Proposition 3.10) from Sergio Palomo and Jamol Pender,
*Overlap Times in the Infinite Server Queue* (`arXiv:2104.14437`), under standard Lean axioms,
together with source discrepancy counterexamples and intended-domain non-vacuity realizations.

## Main declarations

* `Papers.arxiv_2104_14437.hasLaw_overlapCount_mtDInf`: Poisson overlap count distribution
  $O(t) \sim \mathrm{Poisson}(\int_{(t-\Delta)^+}^{t+\Delta} \lambda(u)\,du)$ in the
  $M_t/D/\infty$ queue (Proposition 3.7, `\label{coro_d}`).
* `Papers.arxiv_2104_14437.hasLaw_overlapCount_mtDiscreteInf`,
  `Papers.arxiv_2104_14437.not_hasLaw_overlapCount_mtDiscreteInf_single_poisson`:
  finite Poisson mixture distribution of $O(t)$ in the $M_t/D(\ell)/\infty$ queue (Corollary 3.8)
  and counterexample refuting the single-Poisson formula printed in Eq. (79).
* `Papers.arxiv_2104_14437.measureReal_overlapCount_mmInf`,
  `Papers.arxiv_2104_14437.integral_overlapCount_mmInf`,
  `Papers.arxiv_2104_14437.variance_overlapCount_mmInf`,
  `Papers.arxiv_2104_14437.not_source_variance_overlapCount_mmInf`,
  `Papers.arxiv_2104_14437.law_overlapCount_mmInf_eq_map_add`: exact probability mass function,
  mean, variance, variance erratum counterexample, and Geometric + Poisson decomposition of
  $O(t)$ in the $M/M/\infty$ queue (Theorem 3.9).
* `Papers.arxiv_2104_14437.measureReal_overlapCount_mHyperExpInf`,
  `Papers.arxiv_2104_14437.integral_overlapCount_mHyperExpInf`,
  `Papers.arxiv_2104_14437.not_source_measureReal_overlapCount_mHyperExpInf`:
  exact probability mass function and mean of $O(t)$ in the $M/H_\ell/\infty$ queue
  (Proposition 3.10) and counterexample refuting Eq. (95).
* `Papers.arxiv_2104_14437.exists_mmInf_pairwise_overlap`,
  `Papers.arxiv_2104_14437.exists_mmInf_overlapCount`,
  `Papers.arxiv_2104_14437.exists_mmInf_residualOverlap`: intended-domain non-vacuity
  realization theorems on canonical probability spaces.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_14437

open Convexity Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

private lemma integrableOn_Ioc_of_locIci {lam : ℝ → ℝ}
    (hlam_loc : LocallyIntegrableOn lam (Ici 0)) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn lam (Ioc a b) := by
  rcases le_or_gt b a with hba | hab
  · rw [Ioc_eq_empty (not_lt.mpr hba)]; exact integrableOn_empty
  · exact ((hlam_loc.mono_set Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha le_rfl))

private lemma measurable_dirac_real_Ioi (t Δ : ℝ) :
    Measurable fun u : ℝ ↦ (Measure.dirac Δ).real (Ioi (t - u)) := by
  have heq : (fun u : ℝ ↦ (Measure.dirac Δ).real (Ioi (t - u))) =
      (Ioi (t - Δ)).indicator (fun _ ↦ (1 : ℝ)) := by
    ext u
    by_cases hu : t - Δ < u
    · have hmem : Δ ∈ Ioi (t - u) := by simp only [mem_Ioi]; linarith
      rw [indicator_of_mem hu, measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one]
    · have hnot : Δ ∉ Ioi (t - u) := by simp only [mem_Ioi]; linarith
      rw [indicator_of_notMem hu, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        indicator_of_notMem hnot, ENNReal.toReal_zero]
  rw [heq]; exact measurable_const.indicator measurableSet_Ioi

/-! ### Proposition 3.7 (`\label{coro_d}`): $M_t/D/\infty$ Overlap Distribution -/

private lemma mtGInfMeanZero_dirac {lam : ℝ → ℝ}
    (hlam_loc : LocallyIntegrableOn lam (Ici 0)) {t Δ : ℝ} (_ : 0 ≤ t) (hΔ : 0 ≤ Δ) :
    mtGInfMeanZero lam (Measure.dirac Δ) t = ∫ u in Ioc (max (t - Δ) 0) t, lam u := by
  rw [mtGInfMeanZero_def]
  rcases le_or_gt t Δ with htΔ | hΔt
  · rw [max_eq_right (sub_nonpos.mpr htΔ)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hmem : Δ ∈ Ioi (t - u) := by simp only [mem_Ioi]; linarith [hu.1]
    rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one, one_mul]
  · rw [max_eq_left (sub_nonneg.mpr hΔt.le)]
    have hsplit : Ioc 0 t = Ioc 0 (t - Δ) ∪ Ioc (t - Δ) t :=
      (Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr hΔt.le) (sub_le_self t hΔ)).symm
    have hint := integrableOn_Ioc_of_locIci hlam_loc le_rfl (b := t)
    have hint_prod : IntegrableOn (fun u ↦ (Measure.dirac Δ).real (Ioi (t - u)) * lam u)
        (Ioc 0 t) := by
      refine hint.norm.mono' ((measurable_dirac_real_Ioi t Δ).aestronglyMeasurable.mul
        hint.aestronglyMeasurable) ?_
      refine ae_of_all _ fun u ↦ ?_
      rw [norm_mul, Real.norm_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) measureReal_le_one
    have hdisj : Disjoint (Ioc 0 (t - Δ)) (Ioc (t - Δ) t) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.1 h1.2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
      (hint_prod.mono_set (hsplit ▸ subset_union_left))
      (hint_prod.mono_set (hsplit ▸ subset_union_right))]
    have hleft : (∫ u in Ioc 0 (t - Δ), (Measure.dirac Δ).real (Ioi (t - u)) * lam u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
      have hnot : Δ ∉ Ioi (t - u) := by simp only [mem_Ioi]; linarith [hu.2]
      rw [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi,
        indicator_of_notMem hnot, ENNReal.toReal_zero, zero_mul]
    have hright : (∫ u in Ioc (t - Δ) t, (Measure.dirac Δ).real (Ioi (t - u)) * lam u) =
        ∫ u in Ioc (t - Δ) t, lam u := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      have hmem : Δ ∈ Ioi (t - u) := by simp only [mem_Ioi]; linarith [hu.1]
      rw [measureReal_def, Measure.dirac_apply_of_mem hmem, ENNReal.toReal_one, one_mul]
    rw [hleft, zero_add, hright]

private lemma overlapRate_dirac {lam : ℝ → ℝ}
    (hlam_loc : LocallyIntegrableOn lam (Ici 0)) {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : 0 ≤ Δ) :
    overlapRate lam (Measure.dirac Δ) t Δ =
      Real.toNNReal (∫ u in Ioc (max (t - Δ) 0) (t + Δ), lam u) := by
  rw [overlapRate_def, max_eq_left hΔ, mtGInfMeanZero_dirac hlam_loc ht hΔ, add_comm]
  congr 1
  have hdisj : Disjoint (Ioc (max (t - Δ) 0) t) (Ioc t (t + Δ)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_le.mpr h2.1 h1.2
  rw [← setIntegral_union hdisj measurableSet_Ioc
      (integrableOn_Ioc_of_locIci hlam_loc (le_max_right _ _))
      (integrableOn_Ioc_of_locIci hlam_loc ht),
    Ioc_union_Ioc_eq_Ioc (max_le (sub_le_self t hΔ) ht) (le_add_of_nonneg_right hΔ)]

/-- **Proposition 3.7 (`\label{coro_d}`)**: in an empty-start $M_t/D/\infty$ queue with
deterministic service duration $\Delta \ge 0$, the overlap count $O(t)$ at time $t \ge 0$ has a
Poisson distribution with mean $\int_{(t-\Delta)^+}^{t+\Delta} \lambda(u)\,du$. -/
theorem hasLaw_overlapCount_mtDInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_meas : Measurable lam) (hlam_loc : LocallyIntegrableOn lam (Ici 0))
    {t Δ : ℝ} (ht : 0 ≤ t) (hΔ : 0 ≤ Δ)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity lam (Measure.dirac Δ)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (Measure.dirac Δ) P) (hind : IndepFun N S_tag P) :
    HasLaw (fun ω ↦ overlapCount (N ω) t (S_tag ω))
      (poissonMeasure (Real.toNNReal (∫ u in Ioc (max (t - Δ) 0) (t + Δ), lam u))) P := by
  have hlaw := hasLaw_overlapCount_mtGInf hlam_nn hlam_meas hlam_loc hN hS hind ht
  rw [Measure.map_dirac' (measurable_overlapRate hlam_nn hlam_loc (Measure.dirac Δ) ht),
    mixedPoissonMeasure_dirac, overlapRate_dirac hlam_loc ht hΔ] at hlaw
  exact hlaw

/-! ### Corollary 3.8: $M_t/D(\ell)/\infty$ Overlap Distribution and Source Erratum 4 -/

private lemma finset_sum_measure_apply {ι : Type*} {α : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (A : Set α) :
    (∑ j ∈ s, m j) A = ∑ j ∈ s, m j A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lintegral_finset_sum_measure_aux {ι : Type*} {α : Type*} [MeasurableSpace α]
    (s : Finset ι) (m : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ j ∈ s, m j)) = ∑ j ∈ s, ∫⁻ x, f x ∂(m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, lintegral_add_measure, ih]

private lemma setIntegral_finset_sum_Ioc {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntegrableOn (f i) (Ioc a b)) :
    (∫ u in Ioc a b, ∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in Ioc a b, f i u := by
  classical
  have hint_sum : ∀ t : Finset ι, (∀ i ∈ t, IntegrableOn (f i) (Ioc a b)) →
      IntegrableOn (fun u ↦ ∑ i ∈ t, f i u) (Ioc a b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert x t hx ih =>
      intro ht
      have heq : (fun u ↦ ∑ i ∈ insert x t, f i u) = fun u ↦ f x u + ∑ i ∈ t, f i u := by
        ext u; exact Finset.sum_insert hx
      rw [heq]
      exact (ht x (Finset.mem_insert_self x t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    have heq : (fun u ↦ ∑ i ∈ insert x t, f i u) = fun u ↦ f x u + ∑ i ∈ t, f i u := by
      ext u; exact Finset.sum_insert hx
    rw [heq, Finset.sum_insert hx,
      integral_add (hf x (Finset.mem_insert_self x t))
        (hint_sum t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma isProbabilityMeasure_sum_dirac {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) (Δ : ι → ℝ) :
    IsProbabilityMeasure (∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (Δ j)) := by
  refine ⟨?_⟩
  rw [finset_sum_measure_apply]
  simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
  exact_mod_cast p.total_of_fintype

private lemma mtGInfMeanZero_sum_dirac {lam : ℝ → ℝ}
    (hlam_loc : LocallyIntegrableOn lam (Ici 0)) {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) {Δ : ι → ℝ} (hΔ : ∀ j, 0 ≤ Δ j) {t : ℝ} (ht : 0 ≤ t) :
    mtGInfMeanZero lam (∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (Δ j)) t =
      ∑ i : ι, (p.weights i : ℝ) * ∫ u in Ioc (max (t - Δ i) 0) t, lam u := by
  let _ := isProbabilityMeasure_sum_dirac p Δ
  have hint_t : IntegrableOn lam (Ioc 0 t) := integrableOn_Ioc_of_locIci hlam_loc le_rfl
  have hterm_int (i : ι) : IntegrableOn
      (fun u ↦ (p.weights i : ℝ) * ((Measure.dirac (Δ i)).real (Ioi (t - u)) * lam u))
      (Ioc 0 t) := by
    refine (hint_t.norm.const_mul (p.weights i : ℝ)).mono'
      (aestronglyMeasurable_const.mul
        ((measurable_dirac_real_Ioi t (Δ i)).aestronglyMeasurable.mul hint_t.aestronglyMeasurable))
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) measureReal_le_one)
      (NNReal.coe_nonneg _)
  rw [mtGInfMeanZero_def]
  have hcongr : (∫ u in Ioc 0 t,
      (∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (Δ j)).real (Ioi (t - u)) * lam u) =
      ∫ u in Ioc 0 t, ∑ j : ι,
        (p.weights j : ℝ) * ((Measure.dirac (Δ j)).real (Ioi (t - u)) * lam u) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [measureReal_def, finset_sum_measure_apply,
      ENNReal.toReal_sum (fun j _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← measureReal_def, mul_assoc]
  rw [hcongr, setIntegral_finset_sum_Ioc _ _ _ _ (fun j _ ↦ hterm_int j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← mtGInfMeanZero_def, mtGInfMeanZero_dirac hlam_loc ht (hΔ j)]

/-- **Corollary 3.8 (corrected finite Poisson mixture)**: in an empty-start $M_t/D(\ell)/\infty$
queue where service durations take values $\Delta_j \ge 0$ with probabilities $p_j$, the overlap
count $O(t)$ at time $t \ge 0$ is a finite mixture of Poisson laws with component rates
$\int_t^{t+\Delta_j} \lambda(u)\,du + \sum_i p_i \int_{(t-\Delta_i)^+}^t \lambda(u)\,du$. -/
theorem hasLaw_overlapCount_mtDiscreteInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam : ℝ → ℝ} (hlam_nn : ∀ u, 0 ≤ lam u)
    (hlam_meas : Measurable lam) (hlam_loc : LocallyIntegrableOn lam (Ici 0))
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) {Δ : ι → ℝ} (hΔ : ∀ j, 0 ≤ Δ j)
    {t : ℝ} (ht : 0 ≤ t)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      (arrivalIntensity lam (∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (Δ j))))
    {S_tag : Ω → ℝ}
    (hS : HasLaw S_tag (∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (Δ j)) P)
    (hind : IndepFun N S_tag P) :
    HasLaw (fun ω ↦ overlapCount (N ω) t (S_tag ω))
      (∑ j : ι, (p.weights j : ℝ≥0∞) •
        poissonMeasure (Real.toNNReal
          ((∫ u in Ioc t (t + Δ j), lam u) +
            ∑ i : ι, (p.weights i : ℝ) * ∫ u in Ioc (max (t - Δ i) 0) t, lam u))) P := by
  let G : Measure ℝ := ∑ j : ι, (p.weights j : ℝ≥0∞) • Measure.dirac (Δ j)
  let _ : IsProbabilityMeasure G := isProbabilityMeasure_sum_dirac p Δ
  have hlaw := hasLaw_overlapCount_mtGInf hlam_nn hlam_meas hlam_loc hN hS hind ht
  have hr_meas := measurable_overlapRate hlam_nn hlam_loc G ht
  have hmix : mixedPoissonMeasure (G.map (overlapRate lam G t)) =
      ∑ j : ι, (p.weights j : ℝ≥0∞) •
        poissonMeasure (Real.toNNReal
          ((∫ u in Ioc t (t + Δ j), lam u) +
            ∑ i : ι, (p.weights i : ℝ) * ∫ u in Ioc (max (t - Δ i) 0) t, lam u)) := by
    apply Measure.ext_of_singleton
    intro k
    rw [mixedPoissonMeasure_singleton, lintegral_map (by fun_prop) hr_meas,
      finset_sum_measure_apply, lintegral_finset_sum_measure_aux]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_apply,
      poissonMeasure_singleton, smul_eq_mul, overlapRate_def, max_eq_left (hΔ j),
      mtGInfMeanZero_sum_dirac hlam_loc p hΔ ht, smul_eq_mul]
  rwa [hmix] at hlaw

/-- Symmetric two-point probability simplex `(1/2, 1/2)` on `Fin 2`. -/
def twoPointSimplex : StdSimplex ℝ≥0 (Fin 2) :=
  StdSimplex.duple (0 : Fin 2) (1 : Fin 2)
    (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num : (0 : ℝ≥0) ≤ 1 / 2) (by norm_num)

/-- Two-point deterministic service durations `![0, 1]`. -/
def twoPointDelta : Fin 2 → ℝ := ![0, 1]

private lemma twoPointSimplex_weights_apply (i : Fin 2) : twoPointSimplex.weights i = 1 / 2 := by
  fin_cases i <;> simp [twoPointSimplex, StdSimplex.duple]

/-- Source erratum counterexample refuting Eq. (79) of `arXiv:2104.14437`: for a symmetric
two-point service law on $\{0, 1\}$, $\lambda \equiv 1$, and $t = 1$, the true overlap count
distribution is $\frac{1}{2}\mathrm{Poisson}(1/2) + \frac{1}{2}\mathrm{Poisson}(3/2)$, which
differs at $k = 0$ from the single Poisson distribution $\mathrm{Poisson}(1)$ printed in
Corollary 3.8. -/
theorem not_hasLaw_overlapCount_mtDiscreteInf_single_poisson
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      (arrivalIntensity (fun _ ↦ (1 : ℝ))
        (∑ j : Fin 2, (twoPointSimplex.weights j : ℝ≥0∞) • Measure.dirac (twoPointDelta j))))
    {S_tag : Ω → ℝ}
    (hS : HasLaw S_tag
      (∑ j : Fin 2, (twoPointSimplex.weights j : ℝ≥0∞) • Measure.dirac (twoPointDelta j)) P)
    (hind : IndepFun N S_tag P) :
    P.map (fun ω ↦ overlapCount (N ω) 1 (S_tag ω)) ≠
      poissonMeasure (Real.toNNReal
        (∑ j : Fin 2, (twoPointSimplex.weights j : ℝ) *
          ∫ _ in Ioc (max (1 - twoPointDelta j) 0) (1 + twoPointDelta j), (1 : ℝ))) := by
  have hΔ : ∀ j : Fin 2, 0 ≤ twoPointDelta j := fun j ↦ by fin_cases j <;> simp [twoPointDelta]
  have hlaw := hasLaw_overlapCount_mtDiscreteInf (fun _ ↦ zero_le_one) measurable_const
    (locallyIntegrableOn_const (c := (1 : ℝ))) twoPointSimplex hΔ zero_le_one hN hS hind
  intro heq; rw [hlaw.map_eq] at heq
  have h0 := congrArg (fun μ : Measure ℕ ↦ μ.real {0}) heq
  have hlhs : (∑ j : Fin 2, (twoPointSimplex.weights j : ℝ≥0∞) •
      poissonMeasure (Real.toNNReal
        ((∫ _ in Ioc (1 : ℝ) (1 + twoPointDelta j), (1 : ℝ)) +
          ∑ i : Fin 2, (twoPointSimplex.weights i : ℝ) *
            ∫ _ in Ioc (max (1 - twoPointDelta i) 0) (1 : ℝ), (1 : ℝ)))).real {0} =
      (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) + (1 / 2 : ℝ) * Real.exp (-(3 / 2 : ℝ)) := by
    rw [measureReal_def, finset_sum_measure_apply, Fin.sum_univ_two]
    simp only [smul_apply, smul_eq_mul, poissonMeasure_singleton, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, twoPointSimplex_weights_apply, twoPointDelta,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      setIntegral_const, Real.volume_real_Ioc]
    rw [ENNReal.toReal_add
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
        (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.exp_nonneg _),
      ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    norm_num
  have hrhs : (poissonMeasure (Real.toNNReal
      (∑ j : Fin 2, (twoPointSimplex.weights j : ℝ) *
        ∫ _ in Ioc (max (1 - twoPointDelta j) 0) (1 + twoPointDelta j), (1 : ℝ)))).real {0} =
      Real.exp (-1) := by
    rw [Fin.sum_univ_two]
    simp only [twoPointSimplex_weights_apply, twoPointDelta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, setIntegral_const, Real.volume_real_Ioc,
      smul_eq_mul, mul_one]
    norm_num [poissonMeasure_real_singleton]
  rw [hlhs, hrhs] at h0
  have hexp_half : Real.exp (-(1 / 2 : ℝ)) = Real.exp (-(3 / 2 : ℝ)) * Real.exp 1 := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hexp_one : Real.exp (-1) = Real.exp (-(3 / 2 : ℝ)) * Real.exp (1 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  have hexp_sq : Real.exp 1 = Real.exp (1 / 2 : ℝ) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; norm_num
  have hsq_pos : 0 < Real.exp (-(3 / 2 : ℝ)) * (Real.exp (1 / 2 : ℝ) - 1) ^ 2 := by
    refine mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero fun h1 ↦ ?_)
    have harg : (1 / 2 : ℝ) = 0 :=
      Real.exp_injective ((sub_eq_zero.mp h1).trans Real.exp_zero.symm)
    norm_num at harg
  rw [hexp_half, hexp_one, hexp_sq] at h0; linarith

/-! ### Theorem 3.9: $M/M/\infty$ Overlap Distribution, Moments, Decomposition & Erratum 5 -/

private lemma overlapRate_exp_ae {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t) :
    (fun s : ℝ ↦ (overlapRate (fun _ ↦ lam) (expMeasure mu) t s : ℝ)) =ᵐ[expMeasure mu]
      fun s : ℝ ↦ lam * s + lam / mu * (1 - Real.exp (-(mu * t))) := by
  let _ := isProbabilityMeasure_expMeasure hmu
  filter_upwards [ae_pos_expMeasure mu] with s hs
  have hs0 : 0 ≤ s := le_of_lt hs
  have hq_nn : 0 ≤ lam / mu * (1 - Real.exp (-(mu * t))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  rw [overlapRate_def, max_eq_left hs0, mtGInfMeanZero_exp lam hmu ht,
    setIntegral_const, Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hs0),
    add_sub_cancel_left, smul_eq_mul, mul_comm s lam,
    Real.coe_toNNReal _ (add_nonneg (mul_nonneg hlam.le hs0) hq_nn)]

private lemma integral_expMeasure_poisson_pmf_linear {lam mu q : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hq : 0 ≤ q) (k : ℕ) :
    (∫ s, Real.exp (-(lam * s + q)) * (lam * s + q) ^ k / (Nat.factorial k : ℝ)
      ∂expMeasure mu) =
      (lam / (lam + mu)) ^ k * (1 - lam / (lam + mu)) * Real.exp (mu / lam * q) *
        (Real.upperIncompleteGamma ((k : ℝ) + 1) ((lam + mu) / lam * q) /
          Real.Gamma ((k : ℝ) + 1)) := by
  rw [integral_expMeasure_eq_integral_Ioi hmu]
  simp only [smul_eq_mul]
  let c : ℝ := (lam + mu) / lam
  have hc : 0 < c := div_pos (add_pos hlam hmu) hlam
  let C : ℝ := (mu / lam) * Real.exp (mu / lam * q) / (Nat.factorial k : ℝ)
  have hcongr : (∫ s in Ioi (0 : ℝ), (mu * Real.exp (-(mu * s))) *
      (Real.exp (-(lam * s + q)) * (lam * s + q) ^ k / (Nat.factorial k : ℝ))) =
      ∫ s in Ioi (0 : ℝ),
        lam * (C * ((lam * s + q) ^ (((k : ℝ) + 1) - 1) * Real.exp (-(c * (lam * s + q))))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hexp : Real.exp (-(mu * s)) * Real.exp (-(lam * s + q)) =
        Real.exp (mu / lam * q) * Real.exp (-(c * (lam * s + q))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [c]; field_simp [hlam.ne']; ring
    dsimp [C]
    have hpow : (lam * s + q) ^ (((k : ℝ) + 1) - 1) = (lam * s + q) ^ k := by
      rw [add_sub_cancel_right, Real.rpow_natCast]
    rw [hpow]
    calc (mu * Real.exp (-(mu * s))) *
          (Real.exp (-(lam * s + q)) * (lam * s + q) ^ k / (Nat.factorial k : ℝ))
        = (mu / (Nat.factorial k : ℝ)) * (lam * s + q) ^ k *
            (Real.exp (-(mu * s)) * Real.exp (-(lam * s + q))) := by ring
      _ = (mu / (Nat.factorial k : ℝ)) * (lam * s + q) ^ k *
            (Real.exp (mu / lam * q) * Real.exp (-(c * (lam * s + q)))) := by rw [hexp]
      _ = lam * (mu / lam * Real.exp (mu / lam * q) / (Nat.factorial k : ℝ) *
            ((lam * s + q) ^ k * Real.exp (-(c * (lam * s + q))))) := by field_simp [hlam.ne']
  have hscale := integral_comp_mul_left_Ioi
    (fun x : ℝ ↦ C * ((x + q) ^ (((k : ℝ) + 1) - 1) * Real.exp (-(c * (x + q))))) 0 hlam
  simp only [mul_zero, smul_eq_mul] at hscale
  have hshift : (∫ x in Ioi (0 : ℝ),
      C * ((x + q) ^ (((k : ℝ) + 1) - 1) * Real.exp (-(c * (x + q))))) =
      ∫ u in Ioi q, C * (u ^ (((k : ℝ) + 1) - 1) * Real.exp (-(c * u))) := by
    let g : ℝ → ℝ := fun u ↦ C * (u ^ (((k : ℝ) + 1) - 1) * Real.exp (-(c * u)))
    have hpre : (fun x : ℝ ↦ x + q) ⁻¹' Ioi q = Ioi (0 : ℝ) := by ext x; simp
    have hmp := (measurePreserving_add_right volume q).setIntegral_preimage_emb
      (MeasurableEquiv.addRight q).measurableEmbedding g (Ioi q)
    change (∫ x in (fun x : ℝ ↦ x + q) ⁻¹' Ioi q, g (x + q)) = ∫ u in Ioi q, g u at hmp
    rwa [hpre] at hmp
  rw [hcongr, integral_const_mul, hscale, hshift, integral_const_mul,
    ← scaled_upperIncompleteGamma_eq_integral hc hq]
  have hfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hlm_ne : (lam + mu) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (add_pos hlam hmu).ne'
  have hcpow : c ^ (-((k : ℝ) + 1)) = (lam / (lam + mu)) ^ (k + 1) := by
    rw [show -((k : ℝ) + 1) = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hc.le, Real.rpow_natCast, ← inv_pow, inv_div]
  dsimp [C, c]
  rw [Real.Gamma_nat_eq_factorial k, hcpow,
    show 1 - lam / (lam + mu) = mu / (lam + mu) by field_simp [(add_pos hlam hmu).ne']; ring,
    pow_succ, div_pow]
  field_simp [hlam.ne', hfac, hlm_ne]

/-- **Theorem 3.9 (PMF)**: in an empty-start $M/M/\infty$ queue with arrival rate $\lambda > 0$
and service rate $\mu > 0$, the probability mass function of the overlap count $O(t)$ at time
$t \ge 0$ is $\rho^k (1 - \rho) e^{\frac{\mu}{\lambda} q^\infty(t)}
\Gamma(k + 1, \frac{\lambda + \mu}{\lambda} q^\infty(t)) / \Gamma(k + 1)$ where
$\rho = \lambda / (\lambda + \mu)$ and $q^\infty(t) = \frac{\lambda}{\mu}(1 - e^{-\mu t})$. -/
theorem measureReal_overlapCount_mmInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (expMeasure mu)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P)
    (k : ℕ) :
    let ρ := lam / (lam + mu)
    let qInf := lam / mu * (1 - Real.exp (-(mu * t)))
    P.real {ω | overlapCount (N ω) t (S_tag ω) = k} =
      ρ ^ k * (1 - ρ) * Real.exp (mu / lam * qInf) *
        (Real.upperIncompleteGamma ((k : ℝ) + 1) ((lam + mu) / lam * qInf) /
          Real.Gamma ((k : ℝ) + 1)) := by
  dsimp only
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have hG0 : (expMeasure mu) (Iic 0) = 0 :=
    measure_mono_null (fun x (hx : x ≤ 0) ↦ not_lt.mpr hx) (ae_iff.mp (ae_pos_expMeasure mu))
  rw [measureReal_overlapCount_eq_mtGInf (fun _ ↦ hlam.le) measurable_const
    (locallyIntegrableOn_const (c := lam)) hG0 hN hS hind ht k]
  have hq_nn : 0 ≤ lam / mu * (1 - Real.exp (-(mu * t))) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  have hset : (∫ s in Ioi (0 : ℝ),
      Real.exp (-((∫ u in Ioc t (t + s), lam) + mtGInfMeanZero (fun _ ↦ lam) (expMeasure mu) t)) *
        ((∫ u in Ioc t (t + s), lam) + mtGInfMeanZero (fun _ ↦ lam) (expMeasure mu) t) ^ k /
          (Nat.factorial k : ℝ) ∂expMeasure mu) =
      ∫ s, Real.exp (-(lam * s + lam / mu * (1 - Real.exp (-(mu * t))))) *
        (lam * s + lam / mu * (1 - Real.exp (-(mu * t)))) ^ k /
          (Nat.factorial k : ℝ) ∂expMeasure mu := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_expMeasure mu] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [indicator_of_mem hs, mtGInfMeanZero_exp lam hmu ht, setIntegral_const,
      Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hs0),
      add_sub_cancel_left, smul_eq_mul, mul_comm s lam]
  rw [hset, integral_expMeasure_poisson_pmf_linear hlam hmu hq_nn k]

/-- **Theorem 3.9 (mean)**: in an empty-start $M/M/\infty$ queue with $\lambda, \mu > 0$ and
$t \ge 0$, $\mathbb{E}[O(t)] = \frac{\lambda}{\mu}(2 - e^{-\mu t})$. -/
theorem integral_overlapCount_mmInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (expMeasure mu)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) :
    ∫ ω, (overlapCount (N ω) t (S_tag ω) : ℝ) ∂P = lam / mu * (2 - Real.exp (-(mu * t))) := by
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have hlaw := hasLaw_overlapCount_mtGInf (fun _ ↦ hlam.le) measurable_const
    (locallyIntegrableOn_const (c := lam)) hN hS hind ht
  have hr_meas := measurable_overlapRate (fun _ ↦ hlam.le)
    (locallyIntegrableOn_const (c := lam)) (expMeasure mu) ht
  have hint_lin : Integrable (fun a : ℝ ↦ lam * a) (expMeasure mu) :=
    ((memLp_id_expMeasure hmu).integrable one_le_two).const_mul lam
  rw [← Function.comp_def (Nat.cast : ℕ → ℝ),
    hlaw.integral_comp (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_natCast_mixedPoissonMeasure,
    integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_congr_ae (overlapRate_exp_ae hlam hmu ht),
    integral_add hint_lin (integrable_const _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_id_expMeasure hmu]
  field_simp [hmu.ne']; ring

/-- **Theorem 3.9 (variance)**: in an empty-start $M/M/\infty$ queue with $\lambda, \mu > 0$ and
$t \ge 0$, $\mathrm{Var}[O(t)] = \frac{\lambda^2}{\mu^2} + \frac{\lambda}{\mu}(2 - e^{-\mu t})$. -/
theorem variance_overlapCount_mmInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (expMeasure mu)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) :
    variance (fun ω ↦ (overlapCount (N ω) t (S_tag ω) : ℝ)) P =
      lam ^ 2 / mu ^ 2 + lam / mu * (2 - Real.exp (-(mu * t))) := by
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  have hlaw := hasLaw_overlapCount_mtGInf (fun _ ↦ hlam.le) measurable_const
    (locallyIntegrableOn_const (c := lam)) hN hS hind ht
  have hr_meas := measurable_overlapRate (fun _ ↦ hlam.le)
    (locallyIntegrableOn_const (c := lam)) (expMeasure mu) ht
  have hr_ae := overlapRate_exp_ae hlam hmu ht
  have hr_mem : MemLp (fun s : ℝ ↦ (overlapRate (fun _ ↦ lam) (expMeasure mu) t s : ℝ)) 2
      (expMeasure mu) :=
    (((memLp_id_expMeasure hmu).const_mul lam).add (memLp_const _)).ae_eq hr_ae.symm
  have hprob_map : IsProbabilityMeasure
      ((expMeasure mu).map (overlapRate (fun _ ↦ lam) (expMeasure mu) t)) :=
    (Measure.isProbabilityMeasure_map_iff hr_meas.aemeasurable).mpr ‹_›
  have hmem_map : MemLp (fun x : ℝ≥0 ↦ (x : ℝ)) 2
      ((expMeasure mu).map (overlapRate (fun _ ↦ lam) (expMeasure mu) t)) :=
    (memLp_map_measure_iff (Measurable.aestronglyMeasurable (by fun_prop))
      hr_meas.aemeasurable).mpr hr_mem
  have hm_cast : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hcast : HasLaw (fun ω ↦ (overlapCount (N ω) t (S_tag ω) : ℝ))
      ((mixedPoissonMeasure ((expMeasure mu).map (overlapRate (fun _ ↦ lam) (expMeasure mu) t))).map
        (Nat.cast : ℕ → ℝ)) P := (hasLaw_map hm_cast.aemeasurable).comp hlaw
  rw [hcast.variance_eq, variance_map aemeasurable_id hm_cast.aemeasurable, Function.id_comp,
    variance_mixedPoissonMeasure _ hmem_map,
    integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop)),
    variance_map (Measurable.aestronglyMeasurable (by fun_prop)).aemeasurable hr_meas.aemeasurable]
  have hint_lin : Integrable (fun a : ℝ ↦ lam * a) (expMeasure mu) :=
    ((memLp_id_expMeasure hmu).integrable one_le_two).const_mul lam
  have hint_eq : (∫ s, (overlapRate (fun _ ↦ lam) (expMeasure mu) t s : ℝ) ∂expMeasure mu) =
      lam / mu * (2 - Real.exp (-(mu * t))) := by
    rw [integral_congr_ae hr_ae,
      integral_add hint_lin (integrable_const _),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      integral_id_expMeasure hmu]
    field_simp [hmu.ne']; ring
  have hvar_eq : variance (fun s : ℝ ↦ (overlapRate (fun _ ↦ lam) (expMeasure mu) t s : ℝ))
      (expMeasure mu) = lam ^ 2 / mu ^ 2 := by
    have hvar_lin : variance (fun s : ℝ ↦ lam * s + lam / mu * (1 - Real.exp (-(mu * t))))
        (expMeasure mu) = variance (fun s : ℝ ↦ lam * s) (expMeasure mu) :=
      variance_add_const ((memLp_id_expMeasure hmu).const_mul lam).aestronglyMeasurable _
    rw [variance_congr hr_ae, hvar_lin, variance_const_mul]
    change lam ^ 2 * variance id (expMeasure mu) = lam ^ 2 / mu ^ 2
    rw [variance_id_expMeasure hmu]
    field_simp [hmu.ne']
  change (∫ s, (overlapRate (fun _ ↦ lam) (expMeasure mu) t s : ℝ) ∂expMeasure mu) +
    variance (fun s : ℝ ↦ (overlapRate (fun _ ↦ lam) (expMeasure mu) t s : ℝ)) (expMeasure mu) = _
  rw [hint_eq, hvar_eq]; ring

/-- Source erratum counterexample refuting Eq. (82) of `arXiv:2104.14437`: at
$(\lambda, \mu, t) = (1, 1, 1)$, the true variance $\mathrm{Var}[O(1)] = 3 - e^{-1}$ differs by
$1$ from the expression $2 - e^{-1}$ printed in Eq. (82). -/
theorem not_source_variance_overlapCount_mmInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ (1 : ℝ)) (expMeasure 1)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (expMeasure 1) P) (hind : IndepFun N S_tag P) :
    variance (fun ω ↦ (overlapCount (N ω) 1 (S_tag ω) : ℝ)) P ≠
      (1 : ℝ) ^ 2 / 1 ^ 2 + 1 / 1 * (1 - Real.exp (-(1 * 1))) := by
  rw [variance_overlapCount_mmInf zero_lt_one zero_lt_one zero_le_one hN hS hind]
  intro h; linarith

/-- **Theorem 3.9 (Geometric + Poisson decomposition)**: in an empty-start $M/M/\infty$ queue with
$\lambda, \mu > 0$ and $t \ge 0$, the law of $O(t)$ equals the convolution of
$\mathrm{Geometric}(\mu / (\lambda + \mu))$ (failure parameter $\lambda / (\lambda + \mu)$) and
$\mathrm{Poisson}(q^\infty(t))$. -/
theorem law_overlapCount_mmInf_eq_map_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (expMeasure mu)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (expMeasure mu) P) (hind : IndepFun N S_tag P) :
    P.map (fun ω ↦ overlapCount (N ω) t (S_tag ω)) =
      ((geometricMeasure ⟨mu / (lam + mu), by positivity,
        (div_le_one (add_pos hlam hmu)).mpr (by linarith)⟩).prod
        (poissonMeasure (Real.toNNReal (lam / mu * (1 - Real.exp (-(mu * t))))))).map
        (fun p : ℕ × ℕ ↦ p.1 + p.2) := by
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  let p_geom : unitInterval := ⟨mu / (lam + mu), by positivity,
    (div_le_one (add_pos hlam hmu)).mpr (by linarith)⟩
  let qInf : ℝ := lam / mu * (1 - Real.exp (-(mu * t)))
  have hq_nn : 0 ≤ qInf :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
  let r_po : ℝ≥0 := Real.toNNReal qInf
  have hp_ne : p_geom ≠ 0 := fun h ↦ by
    have : mu / (lam + mu) = 0 := congrArg Subtype.val h
    have : 0 < mu / (lam + mu) := by positivity
    linarith
  have hlaw := hasLaw_overlapCount_mtGInf (fun _ ↦ hlam.le) measurable_const
    (locallyIntegrableOn_const (c := lam)) hN hS hind ht
  have hr_meas := measurable_overlapRate (fun _ ↦ hlam.le)
    (locallyIntegrableOn_const (c := lam)) (expMeasure mu) ht
  let ν₁ : Measure ℕ :=
    mixedPoissonMeasure ((expMeasure mu).map (overlapRate (fun _ ↦ lam) (expMeasure mu) t))
  let ν₂ : Measure ℕ :=
    ((geometricMeasure p_geom).prod (poissonMeasure r_po)).map (fun p : ℕ × ℕ ↦ p.1 + p.2)
  have h_open : Set.EqOn (pgf id ν₁) (pgf id ν₂) (Ioo 0 1) := by
    intro z hz
    have hz_abs : |z| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2.le⟩
    have hlhs : pgf id ν₁ z = Real.exp (qInf * (z - 1)) * (mu / (mu - lam * (z - 1))) := by
      rw [pgf_mixedPoissonMeasure _ hz.1.le, mgf,
        integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
      have hae : (fun s : ℝ ↦ Real.exp ((z - 1) *
          ((overlapRate (fun _ ↦ lam) (expMeasure mu) t s : ℝ≥0) : ℝ))) =ᵐ[expMeasure mu]
          fun s : ℝ ↦ Real.exp (qInf * (z - 1)) * Real.exp ((lam * (z - 1)) * s) := by
        filter_upwards [overlapRate_exp_ae hlam hmu ht] with s hs
        rw [hs, ← Real.exp_add]; congr 1; dsimp [qInf]; ring
      rw [integral_congr_ae hae, integral_const_mul,
        ← mgf_id_expMeasure hmu (by nlinarith [hz.2] : lam * (z - 1) < mu), mgf]
      simp only [id_eq]
    have hrhs : pgf id ν₂ z =
        (p_geom : ℝ) / (1 - (1 - (p_geom : ℝ)) * z) * Real.exp ((r_po : ℝ) * (z - 1)) := by
      dsimp [ν₂]
      rw [← Measure.conv, Measure.pgf_conv_of_abs_le_one _ _ hz_abs,
        pgf_poissonMeasure r_po z, pgf_geometricMeasure hp_ne]
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr p_geom.2.2)]
      have h1p : 1 - (p_geom : ℝ) < 1 := by
        linarith [unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp_ne)]
      calc (1 - (p_geom : ℝ)) * |z| ≤ (1 - (p_geom : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hz_abs (sub_nonneg.mpr p_geom.2.2)
        _ < 1 := by linarith
    rw [hlhs, hrhs, Real.coe_toNNReal qInf hq_nn]
    dsimp [p_geom]
    have hlm_ne : lam + mu ≠ 0 := (add_pos hlam hmu).ne'
    have hden1 : mu - lam * (z - 1) ≠ 0 := by nlinarith [hz.2]
    have hden2 : 1 - (1 - mu / (lam + mu)) * z ≠ 0 := by
      rw [show 1 - (1 - mu / (lam + mu)) * z = (mu - lam * (z - 1)) / (lam + mu) by
        field_simp [hlm_ne]; ring]
      exact div_ne_zero hden1 hlm_ne
    field_simp [hlm_ne, hden1, hden2]; ring
  rw [hlaw.map_eq]
  apply measure_eq_of_pgf_eqOn
  exact (analyticOnNhd_pgf ν₁).eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_pgf ν₂)
    (convex_Ioo (-1) 1).isPreconnected (show (1 / 2 : ℝ) ∈ Ioo (-1) 1 by norm_num)
    (Filter.eventually_of_mem
      (nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))) h_open).frequently

/-! ### Proposition 3.10: $M/H_\ell/\infty$ Overlap Distribution, Mean & Source Erratum 6 -/

private lemma mtGInfMeanZero_const_hyperexponential (lam : ℝ) {ι : Type*} [Fintype ι]
    (p : StdSimplex ℝ≥0 ι) {μ : ι → ℝ} (hμ : ∀ j, 0 < μ j) {t : ℝ} (ht : 0 ≤ t) :
    mtGInfMeanZero (fun _ ↦ lam) (hyperexponentialMeasure p μ) t =
      ∑ i : ι, (p.weights i : ℝ) * (lam / μ i * (1 - Real.exp (-(μ i * t)))) := by
  let _ := isProbabilityMeasure_hyperexponentialMeasure (p := p) (fun j _ ↦ hμ j)
  rw [mtGInfMeanZero_const lam _ ht]
  have hcongr : (∫ u in Ioc 0 t, (hyperexponentialMeasure p μ).real (Ioi u)) =
      ∫ u in Ioc 0 t, ∑ i : ι, (p.weights i : ℝ) * (expMeasure (μ i)).real (Ioi u) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [measureReal_def, hyperexponentialMeasure_of_pos (fun j _ ↦ hμ j),
      finset_sum_measure_apply,
      ENNReal.toReal_sum (fun j _ ↦ by
        let _ := isProbabilityMeasure_expMeasure (hμ j)
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ← measureReal_def]
  have hint_term (i : ι) : IntegrableOn
      (fun u : ℝ ↦ (p.weights i : ℝ) * (expMeasure (μ i)).real (Ioi u)) (Ioc 0 t) := by
    let _ := isProbabilityMeasure_expMeasure (hμ i)
    have hmono : Monotone fun u : ℝ ↦ 1 - (expMeasure (μ i)).real (Ioi u) := fun a b hab ↦ by
      linarith [measureReal_mono (μ := expMeasure (μ i)) (Ioi_subset_Ioi hab)]
    have hmeas : Measurable fun u : ℝ ↦ (expMeasure (μ i)).real (Ioi u) := by
      have heq : (fun u : ℝ ↦ (expMeasure (μ i)).real (Ioi u)) =
          fun u : ℝ ↦ 1 - (1 - (expMeasure (μ i)).real (Ioi u)) := by ext u; ring
      rw [heq]; exact measurable_const.sub hmono.measurable
    have hconst : IntegrableOn (fun _ : ℝ ↦ (p.weights i : ℝ)) (Ioc 0 t) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' (measurable_const.mul hmeas).aestronglyMeasurable.restrict
      (ae_of_all _ fun u ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (NNReal.coe_nonneg _), Real.norm_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (NNReal.coe_nonneg _) measureReal_le_one
  rw [hcongr, setIntegral_finset_sum_Ioc _ _ _ _ (fun i _ ↦ hint_term i), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_const_mul, ← mul_assoc, mul_comm lam (p.weights i : ℝ), mul_assoc,
    ← mtGInfMeanZero_const lam (expMeasure (μ i)) ht, mtGInfMeanZero_exp lam (hμ i) ht]

/-- **Proposition 3.10 (PMF)**: in an empty-start $M/H_\ell/\infty$ queue with arrival rate
$\lambda > 0$ and hyperexponential service law $(p, \mu)$ ($\mu_j > 0$), the probability mass
function of $O(t)$ at time $t \ge 0$ is
$\sum_j p_j \rho_j^k (1 - \rho_j) e^{\frac{\mu_j}{\lambda} q^\infty(t)}
\Gamma(k + 1, \frac{\lambda + \mu_j}{\lambda} q^\infty(t)) / \Gamma(k + 1)$ where
$\rho_j = \lambda / (\mu_j + \lambda)$ and
$q^\infty(t) = \sum_i p_i \frac{\lambda}{\mu_i}(1 - e^{-\mu_i t})$. -/
theorem measureReal_overlapCount_mHyperExpInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) {μ : ι → ℝ} (hμ : ∀ j, 0 < μ j)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      (arrivalIntensity (fun _ ↦ lam) (hyperexponentialMeasure p μ)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (hyperexponentialMeasure p μ) P)
    (hind : IndepFun N S_tag P) (k : ℕ) :
    let ρ : ι → ℝ := fun j ↦ lam / (μ j + lam)
    let qInf : ℝ := ∑ i : ι, (p.weights i : ℝ) * (lam / μ i * (1 - Real.exp (-(μ i * t))))
    P.real {ω | overlapCount (N ω) t (S_tag ω) = k} =
      ∑ j : ι, (p.weights j : ℝ) * (ρ j) ^ k * (1 - ρ j) *
        Real.exp (μ j / lam * qInf) *
        (Real.upperIncompleteGamma ((k : ℝ) + 1) ((lam + μ j) / lam * qInf) /
          Real.Gamma ((k : ℝ) + 1)) := by
  dsimp only
  let _ := isProbabilityMeasure_hyperexponentialMeasure (p := p) (fun j _ ↦ hμ j)
  have hG0 : hyperexponentialMeasure p μ (Iic 0) = 0 :=
    measure_mono_null (fun x (hx : x ≤ 0) ↦ not_lt.mpr hx)
      (ae_iff.mp (ae_pos_hyperexponentialMeasure p μ))
  rw [measureReal_overlapCount_eq_mtGInf (fun _ ↦ hlam.le) measurable_const
    (locallyIntegrableOn_const (c := lam)) hG0 hN hS hind ht k]
  let qInf : ℝ := ∑ i : ι, (p.weights i : ℝ) * (lam / μ i * (1 - Real.exp (-(μ i * t))))
  have hq_nn : 0 ≤ qInf := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (div_nonneg hlam.le (hμ i).le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hμ i]))))
  have hset : (∫ s in Ioi (0 : ℝ),
      Real.exp (-((∫ u in Ioc t (t + s), lam) +
          mtGInfMeanZero (fun _ ↦ lam) (hyperexponentialMeasure p μ) t)) *
        ((∫ u in Ioc t (t + s), lam) +
          mtGInfMeanZero (fun _ ↦ lam) (hyperexponentialMeasure p μ) t) ^ k /
          (Nat.factorial k : ℝ) ∂hyperexponentialMeasure p μ) =
      ∫ s, Real.exp (-(lam * s + qInf)) * (lam * s + qInf) ^ k / (Nat.factorial k : ℝ)
        ∂hyperexponentialMeasure p μ := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae ?_
    filter_upwards [ae_pos_hyperexponentialMeasure p μ] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [indicator_of_mem hs, mtGInfMeanZero_const_hyperexponential lam p hμ ht, setIntegral_const,
      Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hs0),
      add_sub_cancel_left, smul_eq_mul, mul_comm s lam]
  have hint : Integrable
      (fun s : ℝ ↦ Real.exp (-(lam * s + qInf)) * (lam * s + qInf) ^ k / (Nat.factorial k : ℝ))
      (hyperexponentialMeasure p μ) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_pos_hyperexponentialMeasure p μ] with s hs
    have hx : 0 ≤ lam * s + qInf := add_nonneg (mul_nonneg hlam.le hs.le) hq_nn
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-(lam * s + qInf)) * (lam * s + qInf) ^ k / (Nat.factorial k : ℝ)
        = Real.exp (-(lam * s + qInf)) * ((lam * s + qInf) ^ k / (Nat.factorial k : ℝ)) := by ring
      _ ≤ Real.exp (-(lam * s + qInf)) * Real.exp (lam * s + qInf) :=
          mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ hx k) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [hset, integral_hyperexponentialMeasure (fun j _ ↦ hμ j) hint]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, integral_expMeasure_poisson_pmf_linear hlam (hμ j) hq_nn k,
    show lam / (lam + μ j) = lam / (μ j + lam) by ring]
  ring

/-- **Proposition 3.10 (mean)**: in an empty-start $M/H_\ell/\infty$ queue with $\lambda > 0$,
hyperexponential service law $(p, \mu)$ ($\mu_j > 0$), and $t \ge 0$,
$\mathbb{E}[O(t)] = \sum_j p_j \frac{\lambda}{\mu_j}(2 - e^{-\mu_j t})$. -/
theorem integral_overlapCount_mHyperExpInf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t)
    {ι : Type*} [Fintype ι] (p : StdSimplex ℝ≥0 ι) {μ : ι → ℝ} (hμ : ∀ j, 0 < μ j)
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      (arrivalIntensity (fun _ ↦ lam) (hyperexponentialMeasure p μ)))
    {S_tag : Ω → ℝ} (hS : HasLaw S_tag (hyperexponentialMeasure p μ) P)
    (hind : IndepFun N S_tag P) :
    ∫ ω, (overlapCount (N ω) t (S_tag ω) : ℝ) ∂P =
      ∑ j : ι, (p.weights j : ℝ) * (lam / μ j * (2 - Real.exp (-(μ j * t)))) := by
  let _ := isProbabilityMeasure_hyperexponentialMeasure (p := p) (fun j _ ↦ hμ j)
  let qInf : ℝ := ∑ i : ι, (p.weights i : ℝ) * (lam / μ i * (1 - Real.exp (-(μ i * t))))
  have hq_nn : 0 ≤ qInf := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (div_nonneg hlam.le (hμ i).le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hμ i]))))
  have hlaw := hasLaw_overlapCount_mtGInf (fun _ ↦ hlam.le) measurable_const
    (locallyIntegrableOn_const (c := lam)) hN hS hind ht
  have hr_meas := measurable_overlapRate (fun _ ↦ hlam.le)
    (locallyIntegrableOn_const (c := lam)) (hyperexponentialMeasure p μ) ht
  rw [← Function.comp_def (Nat.cast : ℕ → ℝ),
    hlaw.integral_comp (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_natCast_mixedPoissonMeasure,
    integral_map hr_meas.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have hae : (fun s : ℝ ↦ (overlapRate (fun _ ↦ lam) (hyperexponentialMeasure p μ) t s : ℝ))
      =ᵐ[hyperexponentialMeasure p μ] fun s : ℝ ↦ lam * s + qInf := by
    filter_upwards [ae_pos_hyperexponentialMeasure p μ] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [overlapRate_def, max_eq_left hs0, mtGInfMeanZero_const_hyperexponential lam p hμ ht,
      setIntegral_const, Real.volume_real_Ioc_of_le (le_add_of_nonneg_right hs0),
      add_sub_cancel_left, smul_eq_mul, mul_comm s lam,
      Real.coe_toNNReal _ (add_nonneg (mul_nonneg hlam.le hs0) hq_nn)]
  have hint_id : Integrable (fun s : ℝ ↦ s) (hyperexponentialMeasure p μ) :=
    (integrable_hyperexponentialMeasure_iff (fun j _ ↦ hμ j)).mpr fun j _ ↦ by
      let _ := isProbabilityMeasure_expMeasure (hμ j)
      exact (memLp_id_expMeasure (hμ j)).integrable one_le_two
  rw [integral_congr_ae hae, integral_add (hint_id.const_mul lam) (integrable_const qInf),
    integral_const_mul, integral_hyperexponentialMeasure (fun j _ ↦ hμ j) hint_id,
    integral_const, probReal_univ, one_smul]
  dsimp [qInf]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let _ := isProbabilityMeasure_expMeasure (hμ j)
  rw [integral_id_expMeasure (hμ j)]
  field_simp [(hμ j).ne']; ring

/-- Two-phase exponential service rates `![1, 2]`. -/
def twoPhaseHyperExpRates : Fin 2 → ℝ := ![1, 2]

/-- Source erratum counterexample refuting Eq. (95) of `arXiv:2104.14437`: for a symmetric
two-phase hyperexponential service law with rates $(1, 2)$, $\lambda = 1$, and $t = 1$, the true
probability $\mathbb{P}(O(1) = 0) = \frac{7}{12} e^{-q^\infty(1)}$ strictly differs from the
unweighted phase-mean expression printed in Eq. (95). -/
theorem not_source_measureReal_overlapCount_mHyperExpInf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Measure (ℝ × ℝ)}
    (hN : IsPoissonRandomMeasure P N
      (arrivalIntensity (fun _ ↦ (1 : ℝ))
        (hyperexponentialMeasure twoPointSimplex twoPhaseHyperExpRates)))
    {S_tag : Ω → ℝ}
    (hS : HasLaw S_tag (hyperexponentialMeasure twoPointSimplex twoPhaseHyperExpRates) P)
    (hind : IndepFun N S_tag P) :
    let ρ : Fin 2 → ℝ := fun j ↦ 1 / (twoPhaseHyperExpRates j + 1)
    let qPhase : Fin 2 → ℝ := fun j ↦
      1 / twoPhaseHyperExpRates j * (1 - Real.exp (-(twoPhaseHyperExpRates j * 1)))
    P.real {ω | overlapCount (N ω) 1 (S_tag ω) = 0} ≠
      ∑ j : Fin 2, (ρ j) ^ (0 : ℕ) * (1 - ρ j) *
        Real.exp (twoPhaseHyperExpRates j / 1 * qPhase j) *
        (Real.upperIncompleteGamma ((0 : ℝ) + 1)
          ((1 + twoPhaseHyperExpRates j) / 1 * qPhase j) /
          Real.Gamma ((0 : ℝ) + 1)) := by
  dsimp only
  have hμ : ∀ j : Fin 2, 0 < twoPhaseHyperExpRates j := fun j ↦ by
    fin_cases j <;> simp [twoPhaseHyperExpRates]
  rw [measureReal_overlapCount_mHyperExpInf zero_lt_one zero_le_one twoPointSimplex hμ hN hS hind 0]
  dsimp only
  let qInf : ℝ := ∑ i : Fin 2, (twoPointSimplex.weights i : ℝ) *
    (1 / twoPhaseHyperExpRates i * (1 - Real.exp (-(twoPhaseHyperExpRates i * 1))))
  have hq_nn : 0 ≤ qInf := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (NNReal.coe_nonneg _) (mul_nonneg (div_nonneg zero_le_one (hμ i).le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hμ i]))))
  have hlhs_simp : (∑ j : Fin 2, (twoPointSimplex.weights j : ℝ) *
      (1 / (twoPhaseHyperExpRates j + 1)) ^ (0 : ℕ) *
      (1 - 1 / (twoPhaseHyperExpRates j + 1)) *
      Real.exp (twoPhaseHyperExpRates j / 1 * qInf) *
      (Real.upperIncompleteGamma ((0 : ℝ) + 1) ((1 + twoPhaseHyperExpRates j) / 1 * qInf) /
        Real.Gamma ((0 : ℝ) + 1))) =
      (7 / 12 : ℝ) * Real.exp (-qInf) := by
    rw [Fin.sum_univ_two]
    simp only [zero_add, pow_zero, mul_one, div_one, Real.Gamma_one,
      twoPointSimplex_weights_apply, twoPhaseHyperExpRates,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Real.upperIncompleteGamma_one_left (by linarith),
      Real.upperIncompleteGamma_one_left (by linarith)]
    have he1 : Real.exp qInf * Real.exp (-(2 * qInf)) = Real.exp (-qInf) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * qInf) * Real.exp (-(3 * qInf)) = Real.exp (-qInf) := by
      rw [← Real.exp_add]; congr 1; ring
    norm_num
    linear_combination (1 / 4 : ℝ) * he1 + (1 / 3 : ℝ) * he2
  have hrhs_simp : (∑ j : Fin 2, (1 / (twoPhaseHyperExpRates j + 1)) ^ (0 : ℕ) *
      (1 - 1 / (twoPhaseHyperExpRates j + 1)) *
      Real.exp (twoPhaseHyperExpRates j / 1 *
        (1 / twoPhaseHyperExpRates j * (1 - Real.exp (-(twoPhaseHyperExpRates j * 1))))) *
      (Real.upperIncompleteGamma ((0 : ℝ) + 1)
        ((1 + twoPhaseHyperExpRates j) / 1 *
          (1 / twoPhaseHyperExpRates j * (1 - Real.exp (-(twoPhaseHyperExpRates j * 1))))) /
        Real.Gamma ((0 : ℝ) + 1))) =
      (1 / 2 : ℝ) * Real.exp (-(1 - Real.exp (-1))) +
        (2 / 3 : ℝ) * Real.exp (-((1 / 2 : ℝ) * (1 - Real.exp (-2)))) := by
    rw [Fin.sum_univ_two]
    simp only [zero_add, pow_zero, mul_one, div_one, Real.Gamma_one,
      twoPhaseHyperExpRates, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hq0_nn : 0 ≤ 1 - Real.exp (-1) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)]
    have hq1_nn : 0 ≤ (1 / 2 : ℝ) * (1 - Real.exp (-2)) := by
      linarith [Real.exp_le_one_iff.mpr (by norm_num : (-2 : ℝ) ≤ 0)]
    rw [Real.upperIncompleteGamma_one_left (by linarith),
      Real.upperIncompleteGamma_one_left (by linarith)]
    have he1 : Real.exp (1 - Real.exp (-1)) * Real.exp (-(2 * (1 - Real.exp (-1)))) =
        Real.exp (-(1 - Real.exp (-1))) := by rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp (2 * ((1 / 2 : ℝ) * (1 - Real.exp (-2)))) *
        Real.exp (-(3 * ((1 / 2 : ℝ) * (1 - Real.exp (-2))))) =
        Real.exp (-((1 / 2 : ℝ) * (1 - Real.exp (-2)))) := by rw [← Real.exp_add]; congr 1; ring
    have he3 : Real.exp (Real.exp (-1) - 1) = Real.exp (-(1 - Real.exp (-1))) := by
      congr 1; ring
    norm_num; linarith [he1, he2, he3]
  simp only [Nat.cast_zero]
  rw [hlhs_simp, hrhs_simp]
  have hqInf_expand : qInf = (1 / 2 : ℝ) * (1 - Real.exp (-1)) +
      (1 / 4 : ℝ) * (1 - Real.exp (-2)) := by
    dsimp [qInf]; rw [Fin.sum_univ_two]
    simp only [twoPointSimplex_weights_apply, twoPhaseHyperExpRates,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num; ring
  have hexp1_gt : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_neg1_lt : Real.exp (-1) < 10 / 27 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
  have hexp_neg2_lt : Real.exp (-2) < 1 / 4 := by
    rw [show Real.exp (-2) = Real.exp (-1) ^ 2 by rw [sq, ← Real.exp_add]; congr 1; norm_num]
    have hnn : 0 ≤ Real.exp (-1) := (Real.exp_pos (-1)).le
    nlinarith
  have hq_gt : (1 / 2 : ℝ) < qInf := by linarith
  have hq1_lt : (1 / 2 : ℝ) * (1 - Real.exp (-2)) < 1 / 2 := by
    have : 0 < Real.exp (-2) := Real.exp_pos (-2); linarith
  have hexp_cmp : Real.exp (-qInf) < Real.exp (-((1 / 2 : ℝ) * (1 - Real.exp (-2)))) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hexp_q_pos : 0 < Real.exp (-qInf) := Real.exp_pos _
  have hterm0_pos : 0 < (1 / 2 : ℝ) * Real.exp (-(1 - Real.exp (-1))) :=
    mul_pos (by norm_num) (Real.exp_pos _)
  intro heq
  linarith

/-! ### Intended-Domain Non-Vacuity Realizations -/

/-- Canonical realization of the $M/M/\infty$ pairwise overlap process on an infinite product
probability space, jointly satisfying all hypotheses of `measureReal_overlapTime_gt_mmInf`. -/
theorem exists_mmInf_pairwise_overlap {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (T S : ℕ → Ω → ℝ),
      iIndepFun (Sum.elim T S) P ∧
      (∀ i, HasLaw (T i) (expMeasure lam) P) ∧
      (∀ i, HasLaw (S i) (expMeasure mu) P) ∧
      ∀ (n : ℕ) {k : ℕ} (_ : 1 ≤ k) {t : ℝ} (_ : 0 ≤ t),
        P.real {ω | t < overlapTime (arrivalTime T n ω) (S n ω)
          (arrivalTime T (n + k) ω) (S (n + k) ω)} =
          (lam / (lam + mu)) ^ k * Real.exp (-(2 * mu * t)) := by
  let _ : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  let μ_fam : ℕ ⊕ ℕ → Measure ℝ := Sum.elim (fun _ ↦ expMeasure lam) (fun _ ↦ expMeasure mu)
  have _ : ∀ x, IsProbabilityMeasure (μ_fam x) := fun x ↦ by
    cases x <;> dsimp [μ_fam] <;> infer_instance
  let P : Measure ((ℕ ⊕ ℕ) → ℝ) := Measure.infinitePi μ_fam
  let T : ℕ → ((ℕ ⊕ ℕ) → ℝ) → ℝ := fun n ω ↦ ω (Sum.inl n)
  let S : ℕ → ((ℕ ⊕ ℕ) → ℝ) → ℝ := fun n ω ↦ ω (Sum.inr n)
  have hind : iIndepFun (Sum.elim T S) P := by
    have hpi := iIndepFun_infinitePi (P := μ_fam)
      (X := fun _ : ℕ ⊕ ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
    have heq : (fun x (ω : (ℕ ⊕ ℕ) → ℝ) ↦ id (ω x)) = Sum.elim T S := by
      ext x ω; cases x <;> rfl
    rwa [heq] at hpi
  have hT : ∀ n, HasLaw (T n) (expMeasure lam) P := fun n ↦
    ⟨(measurable_pi_apply (Sum.inl n)).aemeasurable, Measure.infinitePi_map_eval μ_fam (Sum.inl n)⟩
  have hS : ∀ n, HasLaw (S n) (expMeasure mu) P := fun n ↦
    ⟨(measurable_pi_apply (Sum.inr n)).aemeasurable, Measure.infinitePi_map_eval μ_fam (Sum.inr n)⟩
  exact ⟨(ℕ ⊕ ℕ) → ℝ, inferInstance, P, inferInstance, T, S, hind, hT, hS,
    fun n {_} hk {_} ht ↦ measureReal_overlapTime_gt_mmInf hlam hmu hind hT hS n hk ht⟩

/-- Canonical realization of the empty-start $M/M/\infty$ marked Poisson arrival-service process,
jointly satisfying all hypotheses of `integral_overlapCount_mmInf` and
`variance_overlapCount_mmInf`. -/
theorem exists_mmInf_overlapCount {lam mu t : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 ≤ t) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × ℝ)) (S_tag : Ω → ℝ),
      IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (expMeasure mu)) ∧
      HasLaw S_tag (expMeasure mu) P ∧
      IndepFun N S_tag P ∧
      (∫ ω, (overlapCount (N ω) t (S_tag ω) : ℝ) ∂P =
        lam / mu * (2 - Real.exp (-(mu * t)))) ∧
      (variance (fun ω ↦ (overlapCount (N ω) t (S_tag ω) : ℝ)) P =
        lam ^ 2 / mu ^ 2 + lam / mu * (2 - Real.exp (-(mu * t)))) := by
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  obtain ⟨Ω, instΩ, P, instP, N, S_tag, hN, hS, hind⟩ :=
    exists_marked_poisson_process_with_tag (fun _ ↦ lam) (expMeasure mu)
  exact ⟨Ω, instΩ, P, instP, N, S_tag, hN, hS, hind,
    integral_overlapCount_mmInf hlam hmu ht hN hS hind,
    variance_overlapCount_mmInf hlam hmu ht hN hS hind⟩

/-- Canonical realization of the $M/M/\infty$ residual overlap process $O(t, \delta)$, jointly
satisfying all hypotheses of `integral_residualOverlapCount`. -/
theorem exists_mmInf_residualOverlap {lam mu t δ : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (hδ : 0 < δ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (N : Ω → Measure (ℝ × ℝ)) (S_tag : Ω → ℝ),
      IsPoissonRandomMeasure P N (arrivalIntensity (fun _ ↦ lam) (expMeasure mu)) ∧
      HasLaw S_tag (expMeasure mu) P ∧
      IndepFun N S_tag P ∧
      (∫ ω, (residualOverlapCount (N ω) t δ (S_tag ω) : ℝ) ∂P =
        lam * (∫ s, max (s - δ) 0 ∂expMeasure mu) * (expMeasure mu).real (Ici δ) +
          (expMeasure mu).real (Ici δ) *
            (lam * ∫ u in Ioc 0 t, (expMeasure mu).real (Ici (t + δ - u)))) := by
  let _ : IsProbabilityMeasure (expMeasure mu) := isProbabilityMeasure_expMeasure hmu
  obtain ⟨Ω, instΩ, P, instP, N, S_tag, hN, hS, hind⟩ :=
    exists_marked_poisson_process_with_tag (fun _ ↦ lam) (expMeasure mu)
  have hmem : MemLp (fun s : ℝ ↦ max (s - δ) 0) 2 (expMeasure mu) := by
    have h0 : MemLp (fun _ : ℝ ↦ (0 : ℝ)) 2 (expMeasure mu) := memLp_const 0
    have hid : MemLp (fun s : ℝ ↦ s - δ) 2 (expMeasure mu) :=
      (memLp_id_expMeasure hmu).sub (memLp_const δ)
    have hle : ∀ s : ℝ, ‖max (s - δ) 0‖ ≤ ‖s - δ‖ + ‖(0 : ℝ)‖ := fun s ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_zero, add_zero]
      rcases le_total 0 (s - δ) with hs | hs
      · rw [max_eq_left hs, abs_of_nonneg hs]
      · rw [max_eq_right hs, abs_zero]; exact abs_nonneg _
    exact (hid.norm.add h0.norm).mono'
      (((measurable_id.sub_const δ).max measurable_const).aestronglyMeasurable) (ae_of_all _ hle)
  exact ⟨Ω, instΩ, P, instP, N, S_tag, hN, hS, hind,
    integral_residualOverlapCount hlam.le hδ hmem hN hS hind⟩

end Papers.arxiv_2104_14437

end
