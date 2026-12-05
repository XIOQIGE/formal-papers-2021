module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eric Hallman, "A Refined Probabilistic Error Bound for Sums", arXiv:2104.06531 (2021-04-13),
https://arxiv.org/abs/2104.06531. Original paper copyright (c) 2021 Eric Hallman, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Papers.arxiv_2104_06531.Defs

import PaperLib.Probability.Martingale.MaximalAzuma
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import Papers.arxiv_2104_06531.FirstBound
import Papers.arxiv_2104_06531.SecondBound

/-!
# A Priori Probabilistic Error Bounds for Random Interval Data

This module formalizes Section 5 of Eric Hallman, *A Refined Probabilistic Error Bound for Sums*
(`arXiv:2104.06531v1`, dated 2021-04-13), deriving *a priori* all-orders probabilistic forward-error
bounds for recursive summation of independent random interval data without explicit dependence on
the realized partial sums $s_k$.

All declarations live in the `Papers.arxiv_2104_06531` namespace and connect directly to
`Papers.arxiv_2104_06531.exactPartialSum`, `Papers.arxiv_2104_06531.forwardError`,
`Papers.arxiv_2104_06531.partialSumVec`, `Papers.arxiv_2104_06531.failFactor`,
`Papers.arxiv_2104_06531.gammaTilde`, `Papers.arxiv_2104_06531.refinedFiltration`,
`Papers.arxiv_2104_06531.IsSimpleRoundoff`, `Papers.arxiv_2104_06531.IsIntervalData`, and
`Papers.arxiv_2104_06531.IsRefinedRoundoff` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_06531.measureReal_max_abs_partialSum_sub_mul_gt_le`,
  `Papers.arxiv_2104_06531.measureReal_max_abs_partialSum_gt_le`,
  `Papers.arxiv_2104_06531.measureReal_partialSumVec_norm_gt_le`,
  `Papers.arxiv_2104_06531.measureReal_partialSumVec_norm_gt_le_sbound`: maximal
  Azuma–Hoeffding deviation bounds on $|s_k - k \mu_x|$ and $|s_k|$, Euclidean partial-sum
  norm bound $\|\mathbf{s}_n\|_2 \le n^{3/2} |\mu_x| + n C_x \lambda(\eta)$, and its
  $\eta = \delta_0 / n$ specialization.
- `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainGeneral_geom`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_mainGeneral`,
  `Papers.arxiv_2104_06531.IsRefinedRoundoff.measureReal_abs_forwardError_gt_le_geom`,
  `Papers.arxiv_2104_06531.IsRefinedRoundoff.measureReal_abs_forwardError_gt_le`: *a priori*
  all-orders bound under mean-independent, `refinedFiltration`-predictably bounded roundoffs
  (geometric-sum and closed-form quotient $(1 - \kappa^{n-1})/(1 - \kappa)$, with
  `IsRefinedRoundoff` wrappers).
- `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simpleGeneral`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simpleGeneral_of_models`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simpleGeneral_of_sum_iIndepFun`,
  `Papers.arxiv_2104_06531.measureReal_abs_forwardError_gt_le_simpleGeneral_stochastic`:
  *a priori* exponential bound under independent roundoff errors and random data, with
  model-bundle, `Sum.elim` joint-independence, and stochastic-rounding ($u \leftarrow 2u$)
  specializations.
- `Papers.arxiv_2104_06531.exists_fin3_intended_domain_simple_witness`,
  `Papers.arxiv_2104_06531.exists_fin3_intended_domain_refined_witness`: non-degenerate
  intended-domain joint non-vacuity witnesses on `Fin 3 → Bool × Bool` ($\mu_x = 1 \ne 0$,
  $C_x = 1 / 2 > 0$, $u = 1 / 8$, data- and roundoff-dependent $[a_k, b_k]$, distinct
  sample-path forward errors).

## Source correspondence

- `main.tex`, Section 5, Eq. `` (lines 263–274):
  `measureReal_max_abs_partialSum_sub_mul_gt_le`, `measureReal_max_abs_partialSum_gt_le`,
  `measureReal_partialSumVec_norm_gt_le`, `measureReal_partialSumVec_norm_gt_le_sbound`.
- `main.tex`, Section 5, Thm. ``
  (lines 275–282): `measureReal_abs_forwardError_gt_le_mainGeneral_geom`,
  `measureReal_abs_forwardError_gt_le_mainGeneral`,
  `IsRefinedRoundoff.measureReal_abs_forwardError_gt_le_geom`,
  `IsRefinedRoundoff.measureReal_abs_forwardError_gt_le`.
- `main.tex`, Section 5, Thm. ``
  (lines 286–293): `measureReal_abs_forwardError_gt_le_simpleGeneral`,
  `measureReal_abs_forwardError_gt_le_simpleGeneral_of_models`,
  `measureReal_abs_forwardError_gt_le_simpleGeneral_of_sum_iIndepFun`,
  `measureReal_abs_forwardError_gt_le_simpleGeneral_stochastic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_06531

open MeasureTheory ProbabilityTheory

/-! ### Elementary real power and measurability helpers -/

section Helpers

/-- Real exponent identity `(n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n` for every
natural number `n`. -/
private lemma natCast_rpow_three_div_two (n : ℕ) :
    (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) * Real.sqrt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma condExp_eq_zero_of_indep {Ω : Type*} {m₁ m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hm₁ : m₁ ≤ mΩ) (hm : m ≤ mΩ) (hX_m₁ : Measurable[m₁] X)
    (hX_int : Integrable X P) (hX_mean : ∫ ω, X ω ∂P = 0) (hindep : Indep m₁ m P) :
    P[X | m] =ᵐ[P] 0 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq (m := m) (m₀ := mΩ) (μ := P) hm hX_int
    (fun _ _ _ ↦ integrableOn_zero) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  have hs0 : MeasurableSet s := hm s hs
  have hind_ind : IndepFun (s.indicator (fun _ : Ω ↦ (1 : ℝ))) X P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le hindep.symm
      (stronglyMeasurable_const.indicator hs).measurable.comap_le hX_m₁.comap_le
  have hmul : ∫ ω in s, X ω ∂P = ∫ ω, s.indicator (fun _ : Ω ↦ (1 : ℝ)) ω * X ω ∂P := by
    rw [← integral_indicator hs0]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by by_cases hω : ω ∈ s <;> simp [hω])
  rw [integral_zero, eq_comm, hmul, hind_ind.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator hs0).aestronglyMeasurable
    (hX_m₁.mono hm₁ le_rfl).aestronglyMeasurable, hX_mean, mul_zero]

private lemma integrable_of_ae_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {X : Ω → ℝ} {μ C : ℝ} (hX : Measurable X)
    (hbound : ∀ᵐ ω ∂P, |X ω - μ| ≤ C) :
    Integrable X P := by
  refine Integrable.of_mem_Icc (μ - C) (μ + C) hX.aemeasurable ?_
  filter_upwards [hbound] with ω hω
  obtain ⟨h1, h2⟩ := abs_le.mp hω
  exact ⟨by linarith, by linarith⟩

private lemma nonneg_of_ae_abs_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {μ C : ℝ} (hbound : ∀ᵐ ω ∂P, |X ω - μ| ≤ C) :
    0 ≤ C := by
  obtain ⟨ω, hω⟩ := hbound.exists
  exact (abs_nonneg _).trans hω

private lemma measurableSet_partialSumVec_norm_le {n : ℕ} {Ω : Type*} {m : MeasurableSpace Ω}
    {x : Fin n → Ω → ℝ} (hx_sm : ∀ i : Fin n, StronglyMeasurable[m] (x i)) (B : ℝ) :
    MeasurableSet[m] {ω | ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B} := by
  by_cases hB : 0 ≤ B
  · have heq : {ω | ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B} =
        {ω | ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2 ≤ B ^ 2} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
        fun h ↦ by simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hB] using Real.sqrt_le_sqrt h⟩
    rw [heq]
    have hsm_sq : StronglyMeasurable[m] (fun ω ↦ ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2) := by
      rw [show (fun ω ↦ ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2) =
          fun ω ↦ ∑ j : Fin (n - 1), exactPartialSum (fun i ↦ x i ω) (j.1 + 2) ^ 2 from
        funext fun ω ↦ norm_partialSumVec_sq _]
      refine Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ StronglyMeasurable.pow ?_ 2
      rw [show (fun ω ↦ exactPartialSum (fun i ↦ x i ω) (j.1 + 2)) =
          ∑ i : Fin n, fun ω ↦ if (i : ℕ) < j.1 + 2 then x i ω else 0 from
        funext fun ω ↦ by rw [exactPartialSum_def, Finset.sum_apply]]
      refine Finset.stronglyMeasurable_sum _ fun i _ ↦ ?_
      by_cases hik : (i : ℕ) < j.1 + 2
      · simp only [hik, ite_true]; exact hx_sm i
      · simp only [hik, ite_false]; exact stronglyMeasurable_zero
    let _ : MeasurableSpace Ω := m
    exact measurableSet_le hsm_sq.measurable measurable_const
  · rw [show {ω | ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B} = ∅ from Set.eq_empty_of_forall_notMem
      fun ω h ↦ not_le_of_gt (lt_of_lt_of_le (lt_of_not_ge hB) (norm_nonneg _)) h]
    exact MeasurableSet.empty

end Helpers

/-! ### Partial-sum deviation and Euclidean norm bound -/

section PartialSumBounds

/-- **Partial-sum deviation bound**: for mutually independent measurable summands
$x_0, \ldots, x_{n-1}$ with common mean $\mu_x$ and $|x_i - \mu_x| \le C_x$ almost surely, and
any $\eta \in (0, 1)$,
$$\mathbb{P}\left[\max_{1 \le k \le n} |s_k - k \mu_x| >
\sqrt{n} C_x \lambda(\eta)\right] \le \eta.$$ -/
theorem measureReal_max_abs_partialSum_sub_mul_gt_le
    {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → Ω → ℝ) {μ_x C_x η : ℝ} (hη : η ∈ Set.Ioo 0 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 n,
      Real.sqrt n * C_x * failFactor η <
        |exactPartialSum (fun i ↦ x i ω) k - (k : ℝ) * μ_x|} ≤ η := by
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.notMem_empty, false_and,
      exists_false, Set.ofPred_false, measureReal_empty]
    exact hη.1.le
  have hCx : 0 ≤ C_x := nonneg_of_ae_abs_sub_le (hx_bound ⟨0, Nat.pos_of_ne_zero hn0⟩)
  let u_seq : ℕ → Ω → ℝ := fun k ω ↦ match k with | 0 => 0 | i + 1 => seqExtend x i ω
  have hu_sm : ∀ k, StronglyMeasurable (u_seq k) := fun k ↦ by
    cases k with
    | zero => exact stronglyMeasurable_const
    | succ i => exact stronglyMeasurable_seqExtend hx_meas i
  let ℱ := Filtration.natural u_seq hu_sm
  let Z : ℕ → Ω → ℝ := fun m ω ↦
    ∑ i ∈ Finset.range m, if hi : i < n then x ⟨i, hi⟩ ω - μ_x else 0
  have hZ_eq : ∀ {k : ℕ}, k ≤ n → ∀ ω,
      Z k ω = exactPartialSum (fun i ↦ x i ω) k - (k : ℝ) * μ_x := fun {k} hk ω ↦ by
    rw [exactPartialSum_eq_sum_fin _ hk]
    have hfin : ∑ i : Fin k, x (Fin.castLE hk i) ω =
        ∑ i ∈ Finset.range k, if hi : i < n then x ⟨i, hi⟩ ω else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ if hi : i < n then x ⟨i, hi⟩ ω else 0) k]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [lt_of_lt_of_le i.isLt hk, Fin.castLE]
    have hcongr : Z k ω = ∑ i ∈ Finset.range k, ((if hi : i < n then x ⟨i, hi⟩ ω else 0) - μ_x) :=
      Finset.sum_congr rfl fun i hi ↦ by simp [lt_of_lt_of_le (Finset.mem_range.mp hi) hk]
    rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hfin]
  have hZ_adp : StronglyAdapted ℱ Z := fun m ↦ Finset.stronglyMeasurable_fun_sum _ fun i hi ↦ by
    by_cases hin : i < n
    · simp only [hin, ↓reduceDIte]
      rw [show (fun ω ↦ x ⟨i, hin⟩ ω - μ_x) = fun ω ↦ u_seq (i + 1) ω - μ_x from
        funext fun ω ↦ by simp [u_seq, seqExtend_lt x hin ω]]
      exact ((Filtration.stronglyAdapted_natural hu_sm).stronglyMeasurable_le
        (Finset.mem_range.mp hi)).sub stronglyMeasurable_const
    · simp only [hin, ↓reduceDIte]; exact stronglyMeasurable_zero
  have hZ_int : ∀ m, Integrable (Z m) P := fun m ↦ by
    rw [show Z m = ∑ i ∈ Finset.range m, fun ω ↦ if hi : i < n then x ⟨i, hi⟩ ω - μ_x else 0 from
      funext fun ω ↦ by simp [Z]]
    refine integrable_finsetSum' _ fun i _ ↦ ?_
    by_cases hi : i < n
    · simp only [hi, ↓reduceDIte]
      exact (integrable_of_ae_abs_sub_le (hx_meas ⟨i, hi⟩) (hx_bound ⟨i, hi⟩)).sub
        (integrable_const μ_x)
    · simp only [hi, ↓reduceDIte]; exact integrable_zero _ _ _
  have hZ_mg : Martingale Z ℱ P := by
    refine martingale_of_condExp_sub_eq_zero_nat hZ_adp hZ_int fun m ↦ ?_
    rw [show Z (m + 1) - Z m = fun ω ↦ if hm : m < n then x ⟨m, hm⟩ ω - μ_x else 0 from
      funext fun ω ↦ by simp [Z, Finset.sum_range_succ]]
    by_cases hm : m < n
    · rw [show (fun ω ↦ if hm' : m < n then x ⟨m, hm'⟩ ω - μ_x else 0) =
          fun ω ↦ x ⟨m, hm⟩ ω - μ_x from funext fun ω ↦ by simp [hm]]
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < m
      have hind_S : Indep (MeasurableSpace.comap (x ⟨m, hm⟩) inferInstance)
          (⨆ i ∈ S, MeasurableSpace.comap (x i) inferInstance) P := by
        simpa [iSup_singleton] using indep_iSup_of_disjoint (fun i ↦ (hx_meas i).comap_le)
          hx_indep.iIndep (S := ({⟨m, hm⟩} : Set (Fin n))) (T := (S : Set (Fin n)))
          (Set.disjoint_singleton_left.mpr (by simp [S]))
      have hℱ_le : ℱ m ≤ ⨆ i ∈ S, MeasurableSpace.comap (x i) inferInstance := by
        refine iSup₂_le fun k hk ↦ ?_
        cases k with
        | zero =>
          rw [show u_seq 0 = fun _ ↦ (0 : ℝ) from rfl, MeasurableSpace.comap_const]; exact bot_le
        | succ r =>
          have hr_lt : r < n := by omega
          have hreq : u_seq (r + 1) = x ⟨r, hr_lt⟩ := seqExtend_eq_of_lt x hr_lt
          rw [hreq]
          exact le_biSup (fun i : Fin n ↦ MeasurableSpace.comap (x i) inferInstance)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
      have hx_sub_int : Integrable (fun ω ↦ x ⟨m, hm⟩ ω - μ_x) P :=
        (integrable_of_ae_abs_sub_le (hx_meas ⟨m, hm⟩) (hx_bound ⟨m, hm⟩)).sub
          (integrable_const μ_x)
      have hx_sub_mean : ∫ ω, (x ⟨m, hm⟩ ω - μ_x) ∂P = 0 := by
        rw [integral_sub (integrable_of_ae_abs_sub_le (hx_meas ⟨m, hm⟩) (hx_bound ⟨m, hm⟩))
          (integrable_const μ_x), hx_mean ⟨m, hm⟩]; simp
      exact condExp_eq_zero_of_indep (hx_meas ⟨m, hm⟩).comap_le (ℱ.le m)
        ((comap_measurable (x ⟨m, hm⟩)).sub measurable_const) hx_sub_int hx_sub_mean
        (indep_of_indep_of_le_right hind_S hℱ_le)
    · rw [show (fun ω ↦ if hm' : m < n then x ⟨m, hm'⟩ ω - μ_x else 0) = 0 from
        funext fun ω ↦ by simp [hm], condExp_zero]
  have hazuma := hZ_mg.measureReal_exists_le_abs_sub_gt_lambda_le_of_predictable_Icc n (fun _ ↦ C_x)
    hη.1 hη.2 (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun k hk ↦ (hx_bound ⟨k, hk⟩).mono fun ω hω ↦ by
      rw [show Z (k + 1) ω - Z k ω = x ⟨k, hk⟩ ω - μ_x by simp [Z, Finset.sum_range_succ, hk]]
      exact abs_le.mp hω)
    (fun _ _ ↦ ae_of_all _ fun _ ↦ by linarith)
  rw [show Real.sqrt (2 * Real.log (2 / η)) * Real.sqrt (∑ _k ∈ Finset.range n, C_x ^ 2) =
      Real.sqrt n * C_x * failFactor η by
    rw [← failFactor_def, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hCx]; ring] at hazuma
  refine (measureReal_mono ?_).trans hazuma
  rintro ω ⟨k, hk, hgt⟩
  refine ⟨k, (Finset.mem_Icc.mp hk).2, ?_⟩
  rw [show Z 0 ω = 0 by simp [Z], sub_zero, hZ_eq (Finset.mem_Icc.mp hk).2 ω]; exact hgt

/-- **Absolute partial-sum bound**: under the hypotheses of
`measureReal_max_abs_partialSum_sub_mul_gt_le`,
$$\mathbb{P}\left[\exists k \in [1, n],\; |s_k| > k |\mu_x| + \sqrt{n} C_x \lambda(\eta)\right]
\le \eta.$$ -/
theorem measureReal_max_abs_partialSum_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → Ω → ℝ) {μ_x C_x η : ℝ} (hη : η ∈ Set.Ioo 0 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x) :
    P.real {ω | ∃ k ∈ Finset.Icc 1 n,
      (k : ℝ) * |μ_x| + Real.sqrt n * C_x * failFactor η <
        |exactPartialSum (fun i ↦ x i ω) k|} ≤ η := by
  refine (measureReal_mono ?_).trans
    (measureReal_max_abs_partialSum_sub_mul_gt_le x hη hx_indep hx_meas hx_mean hx_bound)
  rintro ω ⟨k, hk, hgt⟩
  refine ⟨k, hk, ?_⟩
  have htri : |exactPartialSum (fun i ↦ x i ω) k| ≤
      |exactPartialSum (fun i ↦ x i ω) k - (k : ℝ) * μ_x| + (k : ℝ) * |μ_x| := by
    calc
      |exactPartialSum (fun i ↦ x i ω) k|
          = |(exactPartialSum (fun i ↦ x i ω) k - (k : ℝ) * μ_x) + (k : ℝ) * μ_x| := by ring_nf
      _ ≤ |exactPartialSum (fun i ↦ x i ω) k - (k : ℝ) * μ_x| + |(k : ℝ) * μ_x| :=
            abs_add_le _ _
      _ = |exactPartialSum (fun i ↦ x i ω) k - (k : ℝ) * μ_x| + (k : ℝ) * |μ_x| := by
            have habsk : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
            rw [abs_mul (k : ℝ) μ_x, habsk]
  linarith

/-- **Euclidean norm bound on the partial-sum vector**: for mutually independent measurable
summands $x_0, \ldots, x_{n-1}$ of common mean $\mu_x$ with $|x_i - \mu_x| \le C_x$ almost surely,
and any $\eta \in (0, 1)$,
$$\mathbb{P}\left[\|\mathbf{s}_n\|_2 > n^{3/2} |\mu_x| + n C_x \lambda(\eta)\right] \le \eta.$$ -/
theorem measureReal_partialSumVec_norm_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x : Fin n → Ω → ℝ) {μ_x C_x η : ℝ} (hη : η ∈ Set.Ioo 0 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x) :
    P.real {ω | (n : ℝ) ^ ((3 : ℝ) / 2) * |μ_x| + (n : ℝ) * C_x * failFactor η <
      ‖partialSumVec (fun i ↦ x i ω)‖} ≤ η := by
  by_cases hn : n ≤ 1
  · have hnorm0 : ∀ ω, ‖partialSumVec (fun i ↦ x i ω)‖ = 0 := fun ω ↦
      sq_eq_zero_iff.mp (by rw [norm_partialSumVec_sq, show n - 1 = 0 by omega]; simp)
    have hrhs_nn : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 2) * |μ_x| + (n : ℝ) * C_x * failFactor η := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
      · simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)]
      · have hCx : 0 ≤ C_x := nonneg_of_ae_abs_sub_le (hx_bound ⟨0, zero_lt_one⟩)
        have hlam : 0 ≤ failFactor η := failFactor_nonneg η
        positivity
    have hempty : {ω | (n : ℝ) ^ ((3 : ℝ) / 2) * |μ_x| + (n : ℝ) * C_x * failFactor η <
        ‖partialSumVec (fun i ↦ x i ω)‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, hnorm0 ω, Set.mem_empty_iff_false, iff_false, not_lt]
      exact hrhs_nn
    rw [hempty, measureReal_empty]
    exact hη.1.le
  have hCx : 0 ≤ C_x := nonneg_of_ae_abs_sub_le (hx_bound ⟨0, by omega⟩)
  have hlam : 0 ≤ failFactor η := failFactor_nonneg η
  refine (measureReal_mono ?_).trans
    (measureReal_max_abs_partialSum_gt_le x hη hx_indep hx_meas hx_mean hx_bound)
  intro ω hω
  rw [Set.mem_ofPred_eq]
  by_contra hnot
  push Not at hnot
  let M : ℝ := (n : ℝ) * |μ_x| + Real.sqrt n * C_x * failFactor η
  have hM_nn : 0 ≤ M := by positivity
  have hterm_le : ∀ k ∈ Finset.Icc 2 n, exactPartialSum (fun i ↦ x i ω) k ^ 2 ≤ M ^ 2 := by
    intro k hk; rw [Finset.mem_Icc] at hk
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk.2
    rw [← sq_abs (exactPartialSum (fun i ↦ x i ω) k)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((hnot k (Finset.mem_Icc.mpr ⟨by omega, hk.2⟩)).trans (by dsimp only [M]; gcongr)) 2
  have hsq_le : ‖partialSumVec (fun i ↦ x i ω)‖ ^ 2 ≤ (Real.sqrt n * M) ^ 2 := by
    rw [norm_partialSumVec_sq_eq_sum_Icc]
    have hcard : ((Finset.Icc 2 n).card : ℝ) ≤ (n : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (show n + 1 - 2 ≤ n by omega)
    calc ∑ k ∈ Finset.Icc 2 n, exactPartialSum (fun i ↦ x i ω) k ^ 2
        ≤ ∑ _k ∈ Finset.Icc 2 n, M ^ 2 := Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc 2 n).card : ℝ) * M ^ 2 := by simp
      _ ≤ (n : ℝ) * M ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg M)
      _ = (Real.sqrt n * M) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnorm_le : ‖partialSumVec (fun i ↦ x i ω)‖ ≤ Real.sqrt n * M := by
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg n) hM_nn)]
      using Real.sqrt_le_sqrt hsq_le
  have hrhs_eq : Real.sqrt n * M =
      (n : ℝ) ^ ((3 : ℝ) / 2) * |μ_x| + (n : ℝ) * C_x * failFactor η := by
    dsimp only [M]; rw [natCast_rpow_three_div_two]
    have hsq_n : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    calc Real.sqrt n * ((n : ℝ) * |μ_x| + Real.sqrt n * C_x * failFactor η)
        = (n : ℝ) * Real.sqrt n * |μ_x| +
            (Real.sqrt n * Real.sqrt n) * C_x * failFactor η := by ring
      _ = (n : ℝ) * Real.sqrt n * |μ_x| + (n : ℝ) * C_x * failFactor η := by rw [hsq_n]
  exact not_lt_of_ge (hnorm_le.trans_eq hrhs_eq) hω

/-- Specialization of `measureReal_partialSumVec_norm_gt_le` at failure probability
$\eta = \delta_0 / n$ for $1 \le n$ and $\delta_0 \in (0, 1)$:
$$\mathbb{P}\left[\|\mathbf{s}_n\|_2 > n^{3/2} |\mu_x| +
n C_x \lambda(\delta_0 / n)\right] \le \delta_0 / n.$$ -/
theorem measureReal_partialSumVec_norm_gt_le_sbound
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hn : 1 ≤ n) (x : Fin n → Ω → ℝ) {μ_x C_x δ₀ : ℝ} (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x) :
    P.real {ω | (n : ℝ) ^ ((3 : ℝ) / 2) * |μ_x| +
        (n : ℝ) * C_x * failFactor (δ₀ / (n : ℝ)) <
      ‖partialSumVec (fun i ↦ x i ω)‖} ≤ δ₀ / (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact measureReal_partialSumVec_norm_gt_le x
    ⟨div_pos hδ₀.1 (by linarith), (div_le_self hδ₀.1.le hn1).trans_lt hδ₀.2⟩
    hx_indep hx_meas hx_mean hx_bound

end PartialSumBounds

/-! ### Refined a priori bound for mean-independent roundoff errors -/

section MainGeneral

/-- **A priori all-orders probabilistic error bound (geometric-sum form)** for independent random
interval data `x` and roundoff errors `δ` that are mean-independent and predictably bounded in
`[a_k, b_k]` with respect to `refinedFiltration x δ`:
for `2 ≤ n` and `δ₀ ∈ (0, 1)`, with $\lambda = \lambda(\delta_0 / n)$ and
$\kappa = \lambda \sqrt{n} u$,
$$\mathbb{P}\left[|E_n| > \left(\sum_{j=0}^{n-2} \kappa^j\right)
\left(\lambda |\mu_x| n^{3/2} + \lambda^2 C_x n\right) u\right] \le \delta_0.$$ -/
theorem measureReal_abs_forwardError_gt_le_mainGeneral_geom
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x δ a b : Fin n → Ω → ℝ) {μ_x C_x u δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x)
    (hδ_meas : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩))
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      let ℱ := refinedFiltration x δ hx_meas hδ_meas
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)) :
    let lam := failFactor (δ₀ / (n : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | (∑ j ∈ Finset.range (n - 1), kappa ^ j) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  intro lam kappa
  let ℱ := refinedFiltration x δ hx_meas hδ_meas
  have hCx : 0 ≤ C_x := nonneg_of_ae_abs_sub_le (hx_bound ⟨0, by omega⟩)
  have hu : 0 ≤ u := by
    obtain ⟨_, _, _, _, hmem, hwidth⟩ := hround 1 le_rfl (by omega)
    obtain ⟨ω, hωm, hωw⟩ := (hmem.and hwidth).exists
    linarith [hωm.1.trans hωm.2]
  let B : ℝ := (n : ℝ) ^ ((3 : ℝ) / 2) * |μ_x| + (n : ℝ) * C_x * lam
  have hB : 0 ≤ B := by have hlam : 0 ≤ lam := failFactor_nonneg _; positivity
  let E_data : Set Ω := {ω | ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B}
  have hx_sm : ∀ i : Fin n, StronglyMeasurable[ℱ 0] (x i) :=
    fun i ↦ stronglyMeasurable_data_refinedFiltration hx_meas hδ_meas i 0
  have hE_fail : P.real E_dataᶜ ≤ δ₀ / (n : ℝ) := by
    rw [show E_dataᶜ = {ω | B < ‖partialSumVec (fun i ↦ x i ω)‖} by ext ω; simp [E_data]]
    exact measureReal_partialSumVec_norm_gt_le_sbound (by omega) x hδ₀
      hx_indep hx_meas hx_mean hx_bound
  let δ₁ : ℝ := (n - 1 : ℝ) * δ₀ / (n : ℝ)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < (n - 1 : ℝ) := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hδ₁ : δ₁ ∈ Set.Ioo 0 1 := ⟨div_pos (mul_pos hn1_pos hδ₀.1) hn_pos,
    (div_lt_one hn_pos).mpr (by linarith [mul_lt_mul_of_pos_left hδ₀.2 hn1_pos])⟩
  have hbound := measureReal_abs_forwardError_gt_le_mainStructural_of_norm_bound
    (ℱ := ℱ) (x := x) (δ := δ) (a := a) (b := b) (u := u) (δ₀ := δ₁) (B := B)
    (η := δ₀ / (n : ℝ)) (E_data := E_data) hn hδ₁ hu hB
    (measurableSet_partialSumVec_norm_le hx_sm B) (fun _ h ↦ h) hE_fail hx_sm
    (fun i ↦ integrable_of_ae_abs_sub_le (hx_meas i) (hx_bound i)) fun k hk1 hkn ↦ by
      obtain ⟨hδ_int, ha_sm, hb_sm, hcond, hmem, hwidth⟩ := hround k hk1 hkn
      exact ⟨stronglyMeasurable_roundoff_refinedFiltration hx_meas hδ_meas hk1 le_rfl hkn,
        hδ_int, ha_sm, hb_sm, hcond, hmem, hwidth⟩
  rw [show δ₁ / (n - 1 : ℝ) = δ₀ / (n : ℝ) by dsimp only [δ₁]; field_simp [hn_pos.ne', hn1_pos.ne'],
    show δ₁ + δ₀ / (n : ℝ) = δ₀ by dsimp only [δ₁]; field_simp [hn_pos.ne']; ring] at hbound
  simpa only [show (∑ j ∈ Finset.range (n - 1), (failFactor (δ₀ / (n : ℝ)) * Real.sqrt n * u) ^ j) *
      failFactor (δ₀ / (n : ℝ)) * B * u = (∑ j ∈ Finset.range (n - 1), kappa ^ j) *
      (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u by
    dsimp only [B, lam, kappa]; ring] using hbound

/-- **A priori all-orders probabilistic error bound (closed-form quotient)** for independent
random interval data `x` and roundoff errors `δ` that are mean-independent and predictably bounded
with respect to `refinedFiltration x δ`: when `kappa ≠ 1`,
$$\mathbb{P}\left[|E_n| > \left(\frac{1 - \kappa^{n-1}}{1 - \kappa}\right)
\left(\lambda |\mu_x| n^{3/2} + \lambda^2 C_x n\right) u\right] \le \delta_0.$$ -/
theorem measureReal_abs_forwardError_gt_le_mainGeneral
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x δ a b : Fin n → Ω → ℝ) {μ_x C_x u δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hκ : failFactor (δ₀ / (n : ℝ)) * Real.sqrt n * u ≠ 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x)
    (hδ_meas : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) → Measurable (δ ⟨k, hkn⟩))
    (hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < n) →
      let ℱ := refinedFiltration x δ hx_meas hδ_meas
      Integrable (δ ⟨k, hkn⟩) P ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
      StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
      (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * u)) :
    let lam := failFactor (δ₀ / (n : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | ((1 - kappa ^ (n - 1)) / (1 - kappa)) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  have hgeom := measureReal_abs_forwardError_gt_le_mainGeneral_geom x δ a b hn hδ₀
    hx_indep hx_meas hx_mean hx_bound hδ_meas hround
  have hsum_eq :
      (1 - (failFactor (δ₀ / (n : ℝ)) * Real.sqrt n * u) ^ (n - 1)) /
          (1 - failFactor (δ₀ / (n : ℝ)) * Real.sqrt n * u) =
        ∑ j ∈ Finset.range (n - 1),
          (failFactor (δ₀ / (n : ℝ)) * Real.sqrt n * u) ^ j := by
    rw [← neg_div_neg_eq (1 - _), neg_sub, neg_sub, ← geom_sum_eq hκ]
  simpa only [hsum_eq] using hgeom

/-- Dot-notation specialization of `measureReal_abs_forwardError_gt_le_mainGeneral_geom` to an
`IsRefinedRoundoff` hypothesis bundle. -/
theorem IsRefinedRoundoff.measureReal_abs_forwardError_gt_le_geom
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ}
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) {δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1) :
    let lam := failFactor (δ₀ / (n : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | (∑ j ∈ Finset.range (n - 1), kappa ^ j) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  refine measureReal_abs_forwardError_gt_le_mainGeneral_geom x δ a b hn hδ₀
    h.isIntervalData.iIndepFun h.isIntervalData.measurable h.isIntervalData.integral_eq
    h.isIntervalData.ae_abs_sub_le h.measurable_roundoff fun k hk1 hkn ↦ ?_
  obtain ⟨ha, hb, hcond, hmem, hwidth⟩ := h.step hk1 hkn
  exact ⟨h.integrable_roundoff hk1 hkn, ha, hb, hcond, hmem, hwidth⟩

/-- Dot-notation specialization of `measureReal_abs_forwardError_gt_le_mainGeneral` to an
`IsRefinedRoundoff` hypothesis bundle when `kappa ≠ 1`. -/
theorem IsRefinedRoundoff.measureReal_abs_forwardError_gt_le
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x δ a b : Fin n → Ω → ℝ} {μ_x C_x u : ℝ}
    (h : IsRefinedRoundoff x δ a b μ_x C_x u P) {δ₀ : ℝ}
    (hn : 2 ≤ n) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hκ : failFactor (δ₀ / (n : ℝ)) * Real.sqrt n * u ≠ 1) :
    let lam := failFactor (δ₀ / (n : ℝ))
    let kappa := lam * Real.sqrt n * u
    P.real {ω | ((1 - kappa ^ (n - 1)) / (1 - kappa)) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  refine measureReal_abs_forwardError_gt_le_mainGeneral x δ a b hn hδ₀ hκ
    h.isIntervalData.iIndepFun h.isIntervalData.measurable h.isIntervalData.integral_eq
    h.isIntervalData.ae_abs_sub_le h.measurable_roundoff fun k hk1 hkn ↦ ?_
  obtain ⟨ha, hb, hcond, hmem, hwidth⟩ := h.step hk1 hkn
  exact ⟨h.integrable_roundoff hk1 hkn, ha, hb, hcond, hmem, hwidth⟩

end MainGeneral

/-! ### Simple a priori bound for independent roundoff errors and random data -/

section SimpleGeneral

/-- **A priori exponential probabilistic error bound** for independent random interval data `x`
and mutually independent mean-zero roundoff errors `δ` satisfying `|δ k| ≤ u < 1` almost surely and
independent of `x`: for any `δ₀ ∈ (0, 1)`, with $\lambda = \lambda(\delta_0 / 3)$,
$$\mathbb{P}\left[|E_n| > \left(1 + \tilde{\gamma}_n(u, \delta_0 / 3)\right)
\left(\lambda |\mu_x| n^{3/2} + \lambda^2 C_x n\right) u\right] \le \delta_0.$$ -/
theorem measureReal_abs_forwardError_gt_le_simpleGeneral
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x δ : Fin n → Ω → ℝ) {μ_x C_x u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x)
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k : Fin n, Measurable (δ k))
    (hδ_mean : ∀ k : Fin n, ∫ ω, δ k ω ∂P = 0)
    (hδ_bound : ∀ k : Fin n, ∀ᵐ ω ∂P, |δ k ω| ≤ u)
    (hxδ_indep : IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P) :
    let lam := failFactor (δ₀ / 3)
    P.real {ω | (1 + gammaTilde n u (δ₀ / 3)) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  intro lam
  by_cases hn0 : n = 0
  · subst hn0
    rw [show {ω | (1 + gammaTilde 0 u (δ₀ / 3)) *
        (lam * |μ_x| * ((0 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * ((0 : ℕ) : ℝ)) * u <
        |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) 0|} = ∅ by
      ext ω; simp [Real.zero_rpow (by norm_num : (3 : ℝ) / 2 ≠ 0)], measureReal_empty]
    exact hδ₀.1.le
  have hCx : 0 ≤ C_x := nonneg_of_ae_abs_sub_le (hx_bound ⟨0, Nat.pos_of_ne_zero hn0⟩)
  let B : ℝ := (n : ℝ) ^ ((3 : ℝ) / 2) * |μ_x| + (n : ℝ) * C_x * lam
  have hB : 0 ≤ B := by have hlam : 0 ≤ lam := failFactor_nonneg _; positivity
  let E_data : Set Ω := {ω | ‖partialSumVec (fun i ↦ x i ω)‖ ≤ B}
  have hE_m : MeasurableSet[⨆ i : Fin n, MeasurableSpace.comap (x i) inferInstance] E_data :=
    measurableSet_partialSumVec_norm_le (fun i ↦ ((Measurable.of_comap_le le_rfl).mono
      (le_iSup (fun j : Fin n ↦ MeasurableSpace.comap (x j) inferInstance) i)
      le_rfl).stronglyMeasurable) B
  have hE_prob : P.real E_dataᶜ ≤ δ₀ / 3 := by
    rw [show E_dataᶜ = {ω | B < ‖partialSumVec (fun i ↦ x i ω)‖} by ext ω; simp [E_data]]
    exact measureReal_partialSumVec_norm_gt_le x
      ⟨by linarith [hδ₀.1], by linarith [hδ₀.2]⟩ hx_indep hx_meas hx_mean hx_bound
  have hbound := measureReal_abs_forwardError_gt_le_of_indep_data
    x δ (u := u) (δ₀ := 2 * δ₀ / 3) (B := B) (η := δ₀ / 3)
    hu0 hu1 (by linarith [hδ₀.1]) (by linarith [hδ₀.2]) hB
    hx_meas hδ_indep hδ_meas hδ_mean hδ_bound hxδ_indep hE_m (fun _ h ↦ h) hE_prob
  have hthresh :
      u * B * failFactor (δ₀ / 3) * (1 + gammaTilde n u (δ₀ / 3)) =
        (1 + gammaTilde n u (δ₀ / 3)) *
          (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u := by
    dsimp only [B, lam]; ring
  rw [show (2 * δ₀ / 3) / 2 = δ₀ / 3 by ring, show 2 * δ₀ / 3 + δ₀ / 3 = δ₀ by ring,
    hthresh] at hbound
  exact hbound

/-- Model-bundle wrapper for `measureReal_abs_forwardError_gt_le_simpleGeneral` taking
`IsIntervalData`, `IsSimpleRoundoff`, and independence between `x` and `δ`. -/
theorem measureReal_abs_forwardError_gt_le_simpleGeneral_of_models
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {x δ : Fin n → Ω → ℝ} {μ_x C_x u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hx : IsIntervalData x μ_x C_x P) (hδ : IsSimpleRoundoff δ u P)
    (hxδ_indep : IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P) :
    let lam := failFactor (δ₀ / 3)
    P.real {ω | (1 + gammaTilde n u (δ₀ / 3)) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ :=
  measureReal_abs_forwardError_gt_le_simpleGeneral x δ hu0 hu1 hδ₀
    hx.iIndepFun hx.measurable hx.integral_eq hx.ae_abs_sub_le
    hδ.iIndepFun hδ.measurable hδ.integral_eq_zero hδ.ae_abs_le hxδ_indep

/-- Joint-independence corollary of `measureReal_abs_forwardError_gt_le_simpleGeneral` assuming
mutual independence of the combined family `Sum.elim x δ : Fin n ⊕ Fin n → Ω → ℝ`. -/
theorem measureReal_abs_forwardError_gt_le_simpleGeneral_of_sum_iIndepFun
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x δ : Fin n → Ω → ℝ) {μ_x C_x u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u < 1) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hsum_indep : iIndepFun (Sum.elim x δ) P)
    (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x)
    (hδ_meas : ∀ k : Fin n, Measurable (δ k))
    (hδ_mean : ∀ k : Fin n, ∫ ω, δ k ω ∂P = 0)
    (hδ_bound : ∀ k : Fin n, ∀ᵐ ω ∂P, |δ k ω| ≤ u) :
    let lam := failFactor (δ₀ / 3)
    P.real {ω | (1 + gammaTilde n u (δ₀ / 3)) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * u <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ := by
  have hxδ_indep : IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P := by
    let S : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inl
    let T : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inr
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun s hs ht ↦ by
      rw [Finset.mem_image] at hs ht
      rcases hs with ⟨i, _, rfl⟩; rcases ht with ⟨j, _, heq⟩; cases heq
    have hsum_meas : ∀ s : Fin n ⊕ Fin n, Measurable (Sum.elim x δ s) := by
      rintro (i | j)
      · exact hx_meas i
      · exact hδ_meas j
    have hST := hsum_indep.indepFun_finset S T hdisj hsum_meas
    let projL : (S → ℝ) → (Fin n → ℝ) := fun f i ↦
      f ⟨Sum.inl i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    let projR : (T → ℝ) → (Fin n → ℝ) := fun g j ↦
      g ⟨Sum.inr j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    have hprojL : Measurable projL := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    have hprojR : Measurable projR := Measurable.of_eval fun _ ↦ measurable_pi_apply _
    exact hST.comp hprojL hprojR
  exact measureReal_abs_forwardError_gt_le_simpleGeneral x δ hu0 hu1 hδ₀
    (iIndepFun.precomp (f := Sum.elim x δ) Sum.inl_injective hsum_indep) hx_meas hx_mean hx_bound
    (iIndepFun.precomp (f := Sum.elim x δ) Sum.inr_injective hsum_indep) hδ_meas hδ_mean hδ_bound
    hxδ_indep

/-- Stochastic-rounding specialization (`u ← 2 * u`) of
`measureReal_abs_forwardError_gt_le_simpleGeneral` for perturbations bounded almost surely by
`|δ k| ≤ 2 * u` with `2 * u < 1`. -/
theorem measureReal_abs_forwardError_gt_le_simpleGeneral_stochastic
    {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x δ : Fin n → Ω → ℝ) {μ_x C_x u δ₀ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : 2 * u < 1) (hδ₀ : δ₀ ∈ Set.Ioo 0 1)
    (hx_indep : iIndepFun x P) (hx_meas : ∀ i : Fin n, Measurable (x i))
    (hx_mean : ∀ i : Fin n, ∫ ω, x i ω ∂P = μ_x)
    (hx_bound : ∀ i : Fin n, ∀ᵐ ω ∂P, |x i ω - μ_x| ≤ C_x)
    (hδ_indep : iIndepFun δ P) (hδ_meas : ∀ k : Fin n, Measurable (δ k))
    (hδ_mean : ∀ k : Fin n, ∫ ω, δ k ω ∂P = 0)
    (hδ_bound : ∀ k : Fin n, ∀ᵐ ω ∂P, |δ k ω| ≤ 2 * u)
    (hxδ_indep : IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P) :
    let lam := failFactor (δ₀ / 3)
    P.real {ω | (1 + gammaTilde n (2 * u) (δ₀ / 3)) *
        (lam * |μ_x| * (n : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * C_x * (n : ℝ)) * (2 * u) <
      |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) n|} ≤ δ₀ :=
  measureReal_abs_forwardError_gt_le_simpleGeneral x δ (by linarith) hu1 hδ₀
    hx_indep hx_meas hx_mean hx_bound hδ_indep hδ_meas hδ_mean hδ_bound hxδ_indep

end SimpleGeneral

/-! ### Non-degenerate intended-domain joint non-vacuity witnesses (`n = 3`) -/

section BenchmarkWitnesses

private noncomputable def fairBitMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def witnessMeasure : Measure (Fin 3 → Bool × Bool) :=
  Measure.pi (fun _ : Fin 3 ↦ fairBitMeasure.prod fairBitMeasure)

private instance isProbabilityMeasure_fairBitMeasure : IsProbabilityMeasure fairBitMeasure := by
  dsimp only [fairBitMeasure]; infer_instance

private instance isProbabilityMeasure_witnessMeasure : IsProbabilityMeasure witnessMeasure := by
  dsimp only [witnessMeasure]; infer_instance

private def witnessBits : Fin 3 ⊕ Fin 3 → (Fin 3 → Bool × Bool) → Bool
  | Sum.inl i, ω => (ω i).1
  | Sum.inr j, ω => (ω j).2

private lemma measurable_witnessBits (s : Fin 3 ⊕ Fin 3) : Measurable (witnessBits s) := by
  cases s with
  | inl i => exact measurable_fst.comp (measurable_pi_apply i)
  | inr j => exact measurable_snd.comp (measurable_pi_apply j)

private lemma map_witnessBits_eq (s : Fin 3 ⊕ Fin 3) :
    witnessMeasure.map (witnessBits s) = fairBitMeasure := by
  cases s with
  | inl i =>
    exact (measurePreserving_fst.comp
      (measurePreserving_eval (fun _ : Fin 3 ↦ fairBitMeasure.prod fairBitMeasure) i)).map_eq
  | inr j =>
    exact (measurePreserving_snd.comp
      (measurePreserving_eval (fun _ : Fin 3 ↦ fairBitMeasure.prod fairBitMeasure) j)).map_eq

private lemma iIndepFun_witnessBits : iIndepFun witnessBits witnessMeasure := by
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun s ↦ (measurable_witnessBits s).aemeasurable)]
  simp_rw [map_witnessBits_eq]
  refine (Measure.pi_eq fun T _ ↦ ?_).symm
  rw [Measure.map_apply (Measurable.of_eval measurable_witnessBits)
    (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.of_discrete)]
  have hpre : (fun ω s ↦ witnessBits s ω) ⁻¹' Set.univ.pi T =
      Set.univ.pi (fun i : Fin 3 ↦ T (Sum.inl i) ×ˢ T (Sum.inr i)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Sum.forall,
      witnessBits, Set.mem_prod, forall_and]
  rw [hpre]
  dsimp only [witnessMeasure]
  rw [Measure.pi_pi]
  simp_rw [Measure.prod_prod]
  rw [Finset.prod_mul_distrib, Fintype.prod_sum_type]

private lemma integral_comp_witnessBits (f : Bool → ℝ) (s : Fin 3 ⊕ Fin 3) :
    ∫ ω, f (witnessBits s ω) ∂witnessMeasure = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  rw [← integral_map (measurable_witnessBits s).aemeasurable
      (Measurable.of_discrete (f := f)).aestronglyMeasurable,
    map_witnessBits_eq s, fairBitMeasure, ProbabilityTheory.integral_bernoulliMeasure]
  simp only [smul_eq_mul]; ring

private lemma failFactor_mul_sqrt3_mul_one_eighth_lt_one {t : ℝ} (ht : 1 / 12 ≤ t) :
    failFactor t * Real.sqrt 3 * (1 / 8 : ℝ) < 1 := by
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have hsum := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    have hval : (∑ i ∈ Finset.range 3, (1 : ℝ) ^ i / (i.factorial : ℝ)) = 5 / 2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hexp4 : (24 : ℝ) < Real.exp 4 := by
    calc (24 : ℝ) < (5 / 2 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) hexp1 4
      _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
  have hlam12 : failFactor (1 / 12 : ℝ) < Real.sqrt 8 := by
    rw [failFactor_def, show (2 : ℝ) / (1 / 12 : ℝ) = 24 by norm_num]
    exact Real.sqrt_lt_sqrt (mul_nonneg zero_le_two (Real.log_nonneg (by norm_num)))
      (by linarith [(Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp4])
  have hlam : failFactor t < 3 := (failFactor_antitoneOn
    (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1 / 12))
    (Set.mem_Ioi.mpr (by linarith : (0 : ℝ) < t)) ht).trans_lt
      (hlam12.trans (by rw [Real.sqrt_lt' (by norm_num)]; norm_num))
  have hsqrt3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hmul : failFactor t * Real.sqrt 3 < 3 * 2 :=
    mul_lt_mul'' hlam hsqrt3 (failFactor_nonneg _) (Real.sqrt_nonneg _)
  linarith

private lemma forwardError_fin3_const_three_halves (d : Fin 3 → ℝ) :
    forwardError (fun _ : Fin 3 ↦ (3 / 2 : ℝ)) d 3 = (3 * d 1) * (1 + d 2) + (9 / 2) * d 2 := by
  rw [forwardError_succ _ _ (by norm_num) (by norm_num),
    forwardError_succ _ _ (by norm_num) (by norm_num),
    forwardError_one, exactPartialSum_const _ (by norm_num),
    exactPartialSum_const _ (by norm_num)]
  norm_num

private noncomputable def witnessData (i : Fin 3) (ω : Fin 3 → Bool × Bool) : ℝ :=
  if witnessBits (Sum.inl i) ω then (3 / 2 : ℝ) else (1 / 2 : ℝ)

private noncomputable def witnessSign (k : Fin 3) (ω : Fin 3 → Bool × Bool) : ℝ :=
  if witnessBits (Sum.inr k) ω then (1 : ℝ) else (-1 : ℝ)

private lemma measurable_witnessData (i : Fin 3) : Measurable (witnessData i) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b then (3 / 2 : ℝ) else (1 / 2 : ℝ))).comp
    (measurable_witnessBits (Sum.inl i))

private lemma measurable_witnessSign (k : Fin 3) : Measurable (witnessSign k) :=
  (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ))).comp
    (measurable_witnessBits (Sum.inr k))

private lemma isIntervalData_witnessData : IsIntervalData witnessData 1 (1 / 2) witnessMeasure := by
  rw [isIntervalData_iff]
  let fx : Bool → ℝ := fun b ↦ if b then (3 / 2 : ℝ) else (1 / 2 : ℝ)
  refine ⟨(iIndepFun_witnessBits.precomp (f := witnessBits) Sum.inl_injective).comp (fun _ ↦ fx)
      (fun _ ↦ Measurable.of_discrete), measurable_witnessData, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [show (fun ω ↦ witnessData i ω) = fun ω ↦ fx (witnessBits (Sum.inl i) ω) from rfl,
      integral_comp_witnessBits]
    norm_num [fx]
  · refine ae_of_all _ fun ω ↦ ?_
    change |fx (ω i).1 - 1| ≤ 1 / 2
    cases (ω i).1 <;> norm_num [fx]

private abbrev bitSigma (S : Finset (Fin 3 ⊕ Fin 3)) : MeasurableSpace (Fin 3 → Bool × Bool) :=
  ⨆ s ∈ S, MeasurableSpace.comap (witnessBits s) (inferInstance : MeasurableSpace Bool)

private lemma measurable_witnessBits_bitSigma {S : Finset (Fin 3 ⊕ Fin 3)} {s : Fin 3 ⊕ Fin 3}
    (hs : s ∈ S) : Measurable[bitSigma S] (witnessBits s) :=
  (Measurable.of_comap_le le_rfl).mono (le_biSup (fun t ↦
    MeasurableSpace.comap (witnessBits t) (inferInstance : MeasurableSpace Bool)) hs) le_rfl

private lemma condExp_mul_witnessSign_eq_zero {m : MeasurableSpace (Fin 3 → Bool × Bool)}
    (hm : m ≤ MeasurableSpace.pi) {k : Fin 3} {S : Finset (Fin 3 ⊕ Fin 3)} (hnot : Sum.inr k ∉ S)
    (hm_le : m ≤ bitSigma S) {scale : (Fin 3 → Bool × Bool) → ℝ}
    (hscale_sm : StronglyMeasurable[m] scale)
    (hmul_int : Integrable (fun ω ↦ scale ω * witnessSign k ω) witnessMeasure) :
    witnessMeasure[fun ω ↦ scale ω * witnessSign k ω | m] =ᵐ[witnessMeasure] 0 := by
  let fsign : Bool → ℝ := fun b ↦ if b then (1 : ℝ) else (-1 : ℝ)
  have hind := indep_iSup_of_disjoint
    (fun s ↦ (measurable_witnessBits s).comap_le) iIndepFun_witnessBits.iIndep
    (S := ({Sum.inr k} : Set (Fin 3 ⊕ Fin 3))) (T := (S : Set (Fin 3 ⊕ Fin 3)))
    (Set.disjoint_singleton_left.mpr hnot)
  simp only [iSup_singleton] at hind
  have hleft : MeasurableSpace.comap (witnessSign k) Real.measurableSpace ≤
      MeasurableSpace.comap (witnessBits (Sum.inr k)) (inferInstance : MeasurableSpace Bool) := by
    rw [show witnessSign k = fsign ∘ witnessBits (Sum.inr k) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.of_discrete (f := fsign)).comap_le
  have hsign_int : Integrable (witnessSign k) witnessMeasure :=
    Integrable.of_mem_Icc (-1) 1 (measurable_witnessSign k).aemeasurable
      (ae_of_all _ fun ω ↦ by
        change fsign (ω k).2 ∈ Set.Icc (-1) 1; cases (ω k).2 <;> norm_num [fsign])
  have hsign_mean : ∫ ω, witnessSign k ω ∂witnessMeasure = 0 := by
    rw [show (fun ω ↦ witnessSign k ω) = fun ω ↦ fsign (witnessBits (Sum.inr k) ω) from rfl,
      integral_comp_witnessBits]
    norm_num [fsign]
  have hce0 : witnessMeasure[witnessSign k | m] =ᵐ[witnessMeasure] 0 :=
    condExp_eq_zero_of_indep (mΩ := MeasurableSpace.pi) (measurable_witnessSign k).comap_le hm
      (comap_measurable (witnessSign k)) hsign_int hsign_mean
      (indep_of_indep_of_le hind hleft hm_le)
  have hpull := condExp_mul_of_stronglyMeasurable_left hscale_sm hmul_int hsign_int
  filter_upwards [hpull, hce0] with ω hp h0
  change witnessMeasure[scale * witnessSign k | m] ω = 0
  simpa only [Pi.mul_apply, Pi.zero_apply, h0, mul_zero] using hp

private lemma refined_step1_bounds (b₁ b₂ : Bool) :
    let x₁ : ℝ := if b₁ then 3 / 2 else 1 / 2
    let d₁ : ℝ := (if 1 < x₁ then (1 / 8 : ℝ) else 1 / 16) * (if b₂ then 1 else -1)
    let a₁ : ℝ := if 1 < x₁ then -(1 / 8) else -(1 / 16)
    let c₁ : ℝ := if 1 < x₁ then 1 / 8 else 3 / 16
    d₁ ∈ Set.Icc (-(1 / 8)) (1 / 8) ∧ d₁ ∈ Set.Icc a₁ c₁ ∧ c₁ - a₁ ≤ 2 * (1 / 8) := by
  cases b₁ <;> cases b₂ <;> norm_num

private lemma refined_step2_bounds (b₀ b₁ b₂ b₃ : Bool) :
    let x₀ : ℝ := if b₀ then 3 / 2 else 1 / 2
    let x₁ : ℝ := if b₁ then 3 / 2 else 1 / 2
    let d₁ : ℝ := (if 1 < x₁ then (1 / 8 : ℝ) else 1 / 16) * (if b₂ then 1 else -1)
    let d₂ : ℝ := (if 1 < x₀ ∧ 0 < d₁ then (1 / 8 : ℝ) else 1 / 16) * (if b₃ then 1 else -1)
    let a₂ : ℝ := if 1 < x₀ ∧ 0 < d₁ then -(1 / 8) else -(1 / 16)
    let c₂ : ℝ := if 1 < x₀ ∧ 0 < d₁ then 1 / 8 else 3 / 16
    d₂ ∈ Set.Icc (-(1 / 8)) (1 / 8) ∧ d₂ ∈ Set.Icc a₂ c₂ ∧ c₂ - a₂ ≤ 2 * (1 / 8) := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

/-- **Non-degenerate intended-domain joint witness (simple independent model, `n = 3`)**:
constructs a concrete product probability measure on `Fin 3 → Bool × Bool` with independent random
summands $x_i \in \{1/2, 3/2\}$ ($\mu_x = 1 \ne 0$, $C_x = 1/2 > 0$) and independent symmetric
roundoffs $\delta_k \in \{-1/8, 1/8\}$ ($u = 1/8 \in (0, 1)$), jointly satisfying all hypotheses
and conclusions of both the first structural bound and the simple *a priori* random-data bound,
with non-constant data, non-constant roundoffs, and distinct forward errors across sample paths. -/
theorem exists_fin3_intended_domain_simple_witness :
    ∃ (P : Measure (Fin 3 → Bool × Bool)) (x δ : Fin 3 → (Fin 3 → Bool × Bool) → ℝ),
      IsProbabilityMeasure P ∧
      IsIntervalData x 1 (1 / 2) P ∧
      IsSimpleRoundoff δ (1 / 8) P ∧
      IndepFun (fun ω i ↦ x i ω) (fun ω j ↦ δ j ω) P ∧
      (∃ ω₁ ω₂ : Fin 3 → Bool × Bool, x 0 ω₁ ≠ x 0 ω₂) ∧
      (∃ ω₁ ω₂ : Fin 3 → Bool × Bool, δ 1 ω₁ ≠ δ 1 ω₂) ∧
      (let δ₀ : ℝ := 1 / 4
       let lam := failFactor (δ₀ / 3)
       (∀ xDet : Fin 3 → ℝ,
         P.real {ω | (1 / 8 : ℝ) * ‖partialSumVec xDet‖ * failFactor (δ₀ / 2) *
             (1 + gammaTilde 3 (1 / 8) (δ₀ / 2)) <
           |forwardError xDet (fun k ↦ δ k ω) 3|} ≤ δ₀) ∧
       P.real {ω | (1 + gammaTilde 3 (1 / 8) (δ₀ / 3)) *
           (lam * |(1 : ℝ)| * (3 : ℝ) ^ ((3 : ℝ) / 2) + lam ^ 2 * (1 / 2 : ℝ) * (3 : ℝ)) *
           (1 / 8 : ℝ) <
         |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) 3|} ≤ δ₀) ∧
      ∃ ω₁ ω₂ : Fin 3 → Bool × Bool,
        forwardError (fun i ↦ x i ω₁) (fun k ↦ δ k ω₁) 3 ≠
          forwardError (fun i ↦ x i ω₂) (fun k ↦ δ k ω₂) 3 := by
  let δ : Fin 3 → (Fin 3 → Bool × Bool) → ℝ := fun k ω ↦ (1 / 8 : ℝ) * witnessSign k ω
  let fδ : Bool → ℝ := fun b ↦ (1 / 8 : ℝ) * (if b then (1 : ℝ) else (-1 : ℝ))
  have hδ_indep : iIndepFun δ witnessMeasure :=
    (iIndepFun_witnessBits.precomp (f := witnessBits) Sum.inr_injective).comp (fun _ ↦ fδ)
      fun _ ↦ Measurable.of_discrete
  have hδ_meas : ∀ k : Fin 3, Measurable (δ k) :=
    fun k ↦ measurable_const.mul (measurable_witnessSign k)
  have hδ_mean : ∀ k : Fin 3, ∫ ω, δ k ω ∂witnessMeasure = 0 := fun k ↦ by
    rw [show (fun ω ↦ δ k ω) = fun ω ↦ fδ (witnessBits (Sum.inr k) ω) from rfl,
      integral_comp_witnessBits]
    norm_num [fδ]
  have hδ_bound : ∀ k : Fin 3, ∀ᵐ ω ∂witnessMeasure, |δ k ω| ≤ 1 / 8 := fun k ↦
    ae_of_all _ fun ω ↦ by change |fδ (ω k).2| ≤ 1 / 8; cases (ω k).2 <;> norm_num [fδ]
  have hδ_model : IsSimpleRoundoff δ (1 / 8) witnessMeasure :=
    (isSimpleRoundoff_iff _ _ _).mpr ⟨hδ_indep, hδ_meas, hδ_mean, hδ_bound⟩
  have hxδ_indep : IndepFun (fun ω i ↦ witnessData i ω) (fun ω j ↦ δ j ω) witnessMeasure := by
    let S : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inl
    let T : Finset (Fin 3 ⊕ Fin 3) := Finset.univ.image Sum.inr
    have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun s hs ht ↦ by
      rw [Finset.mem_image] at hs ht
      rcases hs with ⟨i, _, rfl⟩; rcases ht with ⟨j, _, heq⟩; cases heq
    let projL : (S → Bool) → (Fin 3 → ℝ) := fun f i ↦
      if f ⟨Sum.inl i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩ then 3 / 2 else 1 / 2
    let projR : (T → Bool) → (Fin 3 → ℝ) := fun g j ↦
      fδ (g ⟨Sum.inr j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩)
    exact (iIndepFun_witnessBits.indepFun_finset S T hdisj measurable_witnessBits).comp
      (Measurable.of_discrete (f := projL)) (Measurable.of_discrete (f := projR))
  refine ⟨witnessMeasure, witnessData, δ, isProbabilityMeasure_witnessMeasure,
    isIntervalData_witnessData, hδ_model, hxδ_indep,
    ⟨fun _ ↦ (true, true), fun _ ↦ (false, true), by norm_num [witnessData, witnessBits]⟩,
    ⟨fun _ ↦ (true, true), fun _ ↦ (true, false), by norm_num [δ, witnessSign, witnessBits]⟩,
    ⟨fun xDet ↦ measureReal_abs_forwardError_gt_le_simple xDet δ (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hδ_indep hδ_meas hδ_mean hδ_bound,
      measureReal_abs_forwardError_gt_le_simpleGeneral_of_models (by norm_num) (by norm_num)
        ⟨by norm_num, by norm_num⟩ isIntervalData_witnessData hδ_model hxδ_indep⟩,
    fun _ ↦ (true, true), fun _ ↦ (true, false), ?_⟩
  rw [show (fun i ↦ witnessData i (fun _ ↦ (true, true))) = fun _ ↦ (3 / 2 : ℝ) from
      funext fun i ↦ by simp [witnessData, witnessBits],
    show (fun i ↦ witnessData i (fun _ ↦ (true, false))) = fun _ ↦ (3 / 2 : ℝ) from
      funext fun i ↦ by simp [witnessData, witnessBits],
    forwardError_fin3_const_three_halves, forwardError_fin3_const_three_halves]
  norm_num [δ, witnessSign, witnessBits]

/-- **Non-degenerate intended-domain joint witness (refined state-dependent model, `n = 3`)**:
constructs a concrete product probability measure on `Fin 3 → Bool × Bool` with independent random
summands $x_i \in \{1/2, 3/2\}$ ($\mu_x = 1 \ne 0$, $C_x = 1/2 > 0$) and roundoff perturbations
$\delta_k$ whose predictable interval bounds $[a_k, b_k]$ of width $2 u = 1 / 4$ genuinely depend
on both the realized data `x` and prior roundoff errors `δ` via `refinedFiltration`, jointly
satisfying all hypotheses and conclusions of both the second structural bound and the refined
*a priori* random-data bound with $\kappa \ne 1$ and distinct forward errors across sample paths. -/
theorem exists_fin3_intended_domain_refined_witness :
    ∃ (P : Measure (Fin 3 → Bool × Bool)) (x δ a b : Fin 3 → (Fin 3 → Bool × Bool) → ℝ),
      IsProbabilityMeasure P ∧
      IsRefinedRoundoff x δ a b 1 (1 / 2) (1 / 8) P ∧
      (∃ ω₁ ω₂ : Fin 3 → Bool × Bool, x 0 ω₁ ≠ x 0 ω₂) ∧
      (∃ ω₁ ω₂ : Fin 3 → Bool × Bool, δ 1 ω₁ ≠ δ 1 ω₂ ∧ δ 2 ω₁ ≠ δ 2 ω₂) ∧
      (∃ ω₁ ω₂ : Fin 3 → Bool × Bool, a 1 ω₁ ≠ a 1 ω₂ ∧ b 1 ω₁ ≠ b 1 ω₂) ∧
      (∃ ω₁ ω₂ : Fin 3 → Bool × Bool,
        δ 1 ω₁ = δ 1 ω₂ ∧ x 0 ω₁ ≠ x 0 ω₂ ∧ a 2 ω₁ ≠ a 2 ω₂ ∧ b 2 ω₁ ≠ b 2 ω₂) ∧
      (∃ ω₁ ω₂ : Fin 3 → Bool × Bool,
        (∀ i : Fin 3, x i ω₁ = x i ω₂) ∧ δ 1 ω₁ ≠ δ 1 ω₂ ∧ a 2 ω₁ ≠ a 2 ω₂ ∧ b 2 ω₁ ≠ b 2 ω₂) ∧
      (∃ (hx : ∀ i : Fin 3, Measurable (x i))
         (hδ : ∀ (k : ℕ), 1 ≤ k → (hkn : k < 3) → Measurable (δ ⟨k, hkn⟩)),
         let ℱ := refinedFiltration x δ hx hδ
         let δ₀ : ℝ := 1 / 4
         let lamS := failFactor (δ₀ / (3 - 1 : ℝ))
         let kappaS := lamS * Real.sqrt 3 * (1 / 8 : ℝ)
         let lamG := failFactor (δ₀ / (3 : ℝ))
         let kappaG := lamG * Real.sqrt 3 * (1 / 8 : ℝ)
         kappaS ≠ 1 ∧
         kappaG ≠ 1 ∧
         (∀ (k : ℕ), 1 ≤ k → (hkn : k < 3) →
           StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧
           Integrable (δ ⟨k, hkn⟩) P ∧
           StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧
           StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
           P[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[P] 0 ∧
           (∀ᵐ ω ∂P, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
           (∀ᵐ ω ∂P, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * (1 / 8 : ℝ))) ∧
         (∀ xDet : Fin 3 → ℝ,
           P.real {ω | ((1 - kappaS ^ (3 - 1)) / (1 - kappaS)) * lamS *
               ‖partialSumVec xDet‖ * (1 / 8 : ℝ) <
             |forwardError xDet (fun k ↦ δ k ω) 3|} ≤ δ₀) ∧
         P.real {ω | ((1 - kappaG ^ (3 - 1)) / (1 - kappaG)) *
             (lamG * |(1 : ℝ)| * (3 : ℝ) ^ ((3 : ℝ) / 2) + lamG ^ 2 * (1 / 2 : ℝ) * (3 : ℝ)) *
             (1 / 8 : ℝ) <
           |forwardError (fun i ↦ x i ω) (fun k ↦ δ k ω) 3|} ≤ δ₀) ∧
      ∃ ω₁ ω₂ : Fin 3 → Bool × Bool,
        forwardError (fun i ↦ x i ω₁) (fun k ↦ δ k ω₁) 3 ≠
          forwardError (fun i ↦ x i ω₂) (fun k ↦ δ k ω₂) 3 := by
  let s₁ : (Fin 3 → Bool × Bool) → ℝ := fun ω ↦
    if 1 < witnessData 1 ω then (1 / 8 : ℝ) else (1 / 16 : ℝ)
  let δ₁ : (Fin 3 → Bool × Bool) → ℝ := fun ω ↦ s₁ ω * witnessSign 1 ω
  let s₂ : (Fin 3 → Bool × Bool) → ℝ := fun ω ↦
    if 1 < witnessData 0 ω ∧ 0 < δ₁ ω then (1 / 8 : ℝ) else (1 / 16 : ℝ)
  let δ : Fin 3 → (Fin 3 → Bool × Bool) → ℝ := fun k ω ↦
    match k.1 with | 1 => δ₁ ω | 2 => s₂ ω * witnessSign 2 ω | _ => 0
  let a : Fin 3 → (Fin 3 → Bool × Bool) → ℝ := fun k ω ↦ match k.1 with
    | 1 => if 1 < witnessData 1 ω then -(1 / 8 : ℝ) else -(1 / 16 : ℝ)
    | 2 => if 1 < witnessData 0 ω ∧ 0 < δ₁ ω then -(1 / 8 : ℝ) else -(1 / 16 : ℝ) | _ => 0
  let b : Fin 3 → (Fin 3 → Bool × Bool) → ℝ := fun k ω ↦ match k.1 with
    | 1 => if 1 < witnessData 1 ω then (1 / 8 : ℝ) else (3 / 16 : ℝ)
    | 2 => if 1 < witnessData 0 ω ∧ 0 < δ₁ ω then (1 / 8 : ℝ) else (3 / 16 : ℝ) | _ => 0
  have hx_meas : ∀ i : Fin 3, Measurable (witnessData i) := isIntervalData_witnessData.measurable
  have hδ₁_m : Measurable δ₁ :=
    (Measurable.ite (measurableSet_lt measurable_const (hx_meas 1))
      measurable_const measurable_const).mul (measurable_witnessSign 1)
  have hδ_meas : ∀ (k : ℕ), 1 ≤ k → (hkn : k < 3) → Measurable (δ ⟨k, hkn⟩) := fun k _ hkn ↦ by
    interval_cases k
    · exact hδ₁_m
    · exact (Measurable.ite ((measurableSet_lt measurable_const (hx_meas 0)).inter
        (measurableSet_lt measurable_const hδ₁_m)) measurable_const measurable_const).mul
        (measurable_witnessSign 2)
  let ℱ := refinedFiltration witnessData δ hx_meas hδ_meas
  have hδ₁_eq : δ ⟨1, by omega⟩ = δ₁ := rfl
  have hδ₂_eq : δ ⟨2, by omega⟩ = fun ω ↦ s₂ ω * witnessSign 2 ω := rfl
  have hδ1_sm : StronglyMeasurable[ℱ 1] δ₁ := by
    rw [← hδ₁_eq]
    exact stronglyMeasurable_roundoff_refinedFiltration hx_meas hδ_meas le_rfl le_rfl (by omega)
  have hE1_m : MeasurableSet[ℱ 0] {ω | 1 < witnessData 1 ω} :=
    (stronglyMeasurable_data_refinedFiltration hx_meas hδ_meas 1 0).measurable measurableSet_Ioi
  have hE2_m : MeasurableSet[ℱ 1] {ω | 1 < witnessData 0 ω ∧ 0 < δ₁ ω} :=
    ((stronglyMeasurable_data_refinedFiltration hx_meas hδ_meas 0 1).measurable
      measurableSet_Ioi).inter (hδ1_sm.measurable measurableSet_Ioi)
  have hs₁_sm : StronglyMeasurable[ℱ 0] s₁ :=
    stronglyMeasurable_const.piecewise hE1_m stronglyMeasurable_const
  have hs₂_sm : StronglyMeasurable[ℱ 1] s₂ :=
    stronglyMeasurable_const.piecewise hE2_m stronglyMeasurable_const
  have hδ_int : ∀ (k : ℕ), 1 ≤ k → (hkn : k < 3) → Integrable (δ ⟨k, hkn⟩) witnessMeasure :=
    fun k hk1 hkn ↦ Integrable.of_mem_Icc (-(1 / 8)) (1 / 8) (hδ_meas k hk1 hkn).aemeasurable
      (ae_of_all _ fun ω ↦ by
        interval_cases k
        · exact (refined_step1_bounds (ω 1).1 (ω 1).2).1
        · exact (refined_step2_bounds (ω 0).1 (ω 1).1 (ω 1).2 (ω 2).2).1)
  have hF0_le : ℱ 0 ≤ bitSigma (Finset.univ.image Sum.inl) := by
    rw [show ℱ = refinedFiltration witnessData δ hx_meas hδ_meas from rfl, refinedFiltration_def,
      Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply]
    refine sup_le (iSup_le fun i ↦ ((Measurable.of_discrete
      (f := fun b : Bool ↦ if b then (3 / 2 : ℝ) else (1 / 2 : ℝ))).comp
        (measurable_witnessBits_bitSigma
          (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).comap_le) ?_
    rw [Filtration.natural_eq_comap]
    have hm₀ : Measurable[bitSigma (Finset.univ.image Sum.inl)]
        (fun ω (j : Set.Iic 0) ↦ seqExtendTail δ j.1 ω) := by
      rw [show (fun ω (j : Set.Iic 0) ↦ seqExtendTail δ j.1 ω) = fun _ _ ↦ (0 : ℝ) from
        funext fun ω ↦ funext fun j ↦ by rw [Nat.le_zero.mp j.2, seqExtendTail_zero]]
      exact @measurable_const (Set.Iic 0 → ℝ) (Fin 3 → Bool × Bool) _
        (bitSigma (Finset.univ.image Sum.inl)) 0
    exact hm₀.comap_le
  have hF1_le : ℱ 1 ≤ bitSigma (insert (Sum.inr 1) (Finset.univ.image Sum.inl)) := by
    rw [show ℱ = refinedFiltration witnessData δ hx_meas hδ_meas from rfl, refinedFiltration_def,
      Filtration.coeFn_sup, Pi.sup_apply, Filtration.const_apply]
    let S₁ : Finset (Fin 3 ⊕ Fin 3) := insert (Sum.inr 1) (Finset.univ.image Sum.inl)
    have hx_m₁ : ∀ i : Fin 3, Measurable[bitSigma S₁] (witnessData i) := fun i ↦
      (Measurable.of_discrete (f := fun b : Bool ↦ if b then (3 / 2 : ℝ) else (1 / 2 : ℝ))).comp
        (measurable_witnessBits_bitSigma
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))
    have hδ1_m₁ : Measurable[bitSigma S₁] δ₁ :=
      (stronglyMeasurable_const.piecewise ((hx_m₁ 1) measurableSet_Ioi)
        stronglyMeasurable_const).measurable.mul
        ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else (-1 : ℝ))).comp
          (measurable_witnessBits_bitSigma (Finset.mem_insert_self _ _)))
    refine sup_le (iSup_le fun i ↦ (hx_m₁ i).comap_le) ?_
    rw [Filtration.natural_eq_comap]
    have hnat_m₁ : Measurable[bitSigma S₁] (fun ω (j : Set.Iic 1) ↦ seqExtendTail δ j.1 ω) := by
      refine @Measurable.of_eval (Fin 3 → Bool × Bool) (Set.Iic 1) (fun _ ↦ ℝ)
        (bitSigma S₁) _ _ fun j ↦ ?_
      have hj1 : j.1 ≤ 1 := j.2
      interval_cases hval : j.1
      · rw [show (fun ω ↦ seqExtendTail δ 0 ω) = fun _ ↦ (0 : ℝ) from
          funext fun ω ↦ seqExtendTail_zero δ ω]
        exact @measurable_const ℝ (Fin 3 → Bool × Bool) _ (bitSigma S₁) 0
      · have heq : (fun ω ↦ seqExtendTail δ 1 ω) = δ₁ := by
          ext ω; exact seqExtendTail_of_lt δ le_rfl (by omega) ω
        rw [heq]; exact hδ1_m₁
    exact hnat_m₁.comap_le
  have hround : ∀ (k : ℕ), 1 ≤ k → (hkn : k < 3) →
      StronglyMeasurable[ℱ k] (δ ⟨k, hkn⟩) ∧ Integrable (δ ⟨k, hkn⟩) witnessMeasure ∧
      StronglyMeasurable[ℱ (k - 1)] (a ⟨k, hkn⟩) ∧ StronglyMeasurable[ℱ (k - 1)] (b ⟨k, hkn⟩) ∧
      witnessMeasure[δ ⟨k, hkn⟩ | ℱ (k - 1)] =ᵐ[witnessMeasure] 0 ∧
      (∀ᵐ ω ∂witnessMeasure, δ ⟨k, hkn⟩ ω ∈ Set.Icc (a ⟨k, hkn⟩ ω) (b ⟨k, hkn⟩ ω)) ∧
      (∀ᵐ ω ∂witnessMeasure, b ⟨k, hkn⟩ ω - a ⟨k, hkn⟩ ω ≤ 2 * (1 / 8 : ℝ)) := by
    intro k hk1 hkn
    refine ⟨stronglyMeasurable_roundoff_refinedFiltration hx_meas hδ_meas hk1 le_rfl hkn,
      hδ_int k hk1 hkn, ?_, ?_, ?_, ?_, ?_⟩
    · interval_cases k
      · exact stronglyMeasurable_const.piecewise hE1_m stronglyMeasurable_const
      · exact stronglyMeasurable_const.piecewise hE2_m stronglyMeasurable_const
    · interval_cases k
      · exact stronglyMeasurable_const.piecewise hE1_m stronglyMeasurable_const
      · exact stronglyMeasurable_const.piecewise hE2_m stronglyMeasurable_const
    · interval_cases k
      · rw [hδ₁_eq]
        exact condExp_mul_witnessSign_eq_zero (ℱ.le 0) (by simp) hF0_le hs₁_sm
          (by change Integrable δ₁ witnessMeasure; rw [← hδ₁_eq]; exact hδ_int 1 le_rfl (by omega))
      · rw [hδ₂_eq]
        exact condExp_mul_witnessSign_eq_zero (ℱ.le 1) (by simp) hF1_le hs₂_sm
          (by rw [← hδ₂_eq]; exact hδ_int 2 (by omega) (by omega))
    · refine ae_of_all _ fun ω ↦ ?_; interval_cases k
      · exact (refined_step1_bounds (ω 1).1 (ω 1).2).2.1
      · exact (refined_step2_bounds (ω 0).1 (ω 1).1 (ω 1).2 (ω 2).2).2.1
    · refine ae_of_all _ fun ω ↦ ?_; interval_cases k
      · exact (refined_step1_bounds (ω 1).1 (ω 1).2).2.2
      · exact (refined_step2_bounds (ω 0).1 (ω 1).1 (ω 1).2 (ω 2).2).2.2
  have hrefined : IsRefinedRoundoff witnessData δ a b 1 (1 / 2) (1 / 8) witnessMeasure := by
    rw [isRefinedRoundoff_iff]
    refine ⟨isIntervalData_witnessData, hδ_meas, hδ_int, fun k hk1 hkn ↦ by
        rw [← integral_condExp (ℱ.le (k - 1)), integral_congr_ae (hround k hk1 hkn).2.2.2.2.1]
        simp,
      fun k hk1 hkn ↦ by
        obtain ⟨_, _, ha_sm, hb_sm, hcond, hmem, hwidth⟩ := hround k hk1 hkn
        exact ⟨ha_sm, hb_sm, hcond, hmem, hwidth⟩⟩
  have hkappaS_lt : failFactor ((1 / 4 : ℝ) / (3 - 1 : ℝ)) * Real.sqrt 3 * (1 / 8 : ℝ) < 1 :=
    failFactor_mul_sqrt3_mul_one_eighth_lt_one (by norm_num)
  have hkappaG_lt : failFactor ((1 / 4 : ℝ) / (3 : ℝ)) * Real.sqrt 3 * (1 / 8 : ℝ) < 1 :=
    failFactor_mul_sqrt3_mul_one_eighth_lt_one (by norm_num)
  refine ⟨witnessMeasure, witnessData, δ, a, b, isProbabilityMeasure_witnessMeasure, hrefined,
    ⟨fun _ ↦ (true, true), fun _ ↦ (false, true), by norm_num [witnessData, witnessBits]⟩,
    ⟨fun _ ↦ (true, true), fun _ ↦ (true, false), by
      constructor <;> norm_num [δ, s₂, δ₁, s₁, witnessSign, witnessData, witnessBits]⟩,
    ⟨fun _ ↦ (true, true), fun _ ↦ (false, true), by
      constructor <;> norm_num [a, b, witnessData, witnessBits]⟩,
    ⟨fun _ ↦ (true, true), fun i ↦ if i = 0 then (false, true) else (true, true), by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        norm_num [δ, δ₁, s₁, witnessSign, a, b, witnessData, witnessBits]⟩,
    ⟨fun _ ↦ (true, true), fun _ ↦ (true, false), fun i ↦ by simp [witnessData, witnessBits], by
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [δ, δ₁, s₁, witnessSign, a, b, witnessData, witnessBits]⟩,
    ⟨hx_meas, hδ_meas, hkappaS_lt.ne, hkappaG_lt.ne, hround,
      fun xDet ↦ measureReal_abs_forwardError_gt_le_mainStructural xDet (by norm_num)
        ⟨by norm_num, by norm_num⟩ hkappaS_lt.ne hround,
      measureReal_abs_forwardError_gt_le_mainGeneral witnessData δ a b (by norm_num)
        ⟨by norm_num, by norm_num⟩ hkappaG_lt.ne isIntervalData_witnessData.iIndepFun hx_meas
        isIntervalData_witnessData.integral_eq isIntervalData_witnessData.ae_abs_sub_le hδ_meas
        fun k hk1 hkn ↦ by
          obtain ⟨_, hδi, ha_sm, hb_sm, hcond, hmem, hwidth⟩ := hround k hk1 hkn
          exact ⟨hδi, ha_sm, hb_sm, hcond, hmem, hwidth⟩⟩,
    fun _ ↦ (true, true), fun _ ↦ (true, false), ?_⟩
  rw [show (fun i ↦ witnessData i (fun _ ↦ (true, true))) = fun _ ↦ (3 / 2 : ℝ) from
      funext fun i ↦ by simp [witnessData, witnessBits],
    show (fun i ↦ witnessData i (fun _ ↦ (true, false))) = fun _ ↦ (3 / 2 : ℝ) from
      funext fun i ↦ by simp [witnessData, witnessBits],
    forwardError_fin3_const_three_halves, forwardError_fin3_const_three_halves]
  norm_num [δ, s₂, δ₁, s₁, witnessSign, witnessData, witnessBits]

end BenchmarkWitnesses

end Papers.arxiv_2104_06531
