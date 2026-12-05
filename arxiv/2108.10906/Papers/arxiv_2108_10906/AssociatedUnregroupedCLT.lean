module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akim Adekpedjou, Aladji Babacar Niang,
   Chérif Mamadou Moctar Traoré, Gane samb Lo, "Central limit theorems for associated possibly
   moving partial sums and application to the non-stationary invariance principle",
   arXiv:2108.10906 (v1), https://arxiv.org/abs/2108.10906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10906.AssociatedCLT
public import Papers.arxiv_2108_10906.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Full-Data vs Regrouped-Data Bounds and Unregrouped Moving CLTs

Formalization of Section 4 comparison inequalities and Section 3.3 Theorem 6 unregrouped central
limit theorems for positively associated moving partial sums in `arXiv:2108.10906v1`, proved under
standard Lean axioms:

1. **Bounded Variance Hypothesis (`BVH`) and Chebyshev `UAN` bound**: sum of variances of normalized
   regrouped blocks (`≤ 1` under `regroupedTotalStdDev`, uniformly bounded under `movingStdDev` and
   `CondHa`), plus Chebyshev domination `regroupedUANProb ≤ regroupedVarBound`.
2. **Comparison bounds `(A1)`, `(A2)`, `(A3)`**: variance-bound domination
   `regroupedVarBound ≤ (s'_n / τ'_n)^2 * simpleVarBound`, convex `rpow` Lyapunov domination
   `regroupedLyapunovRatio ≤ (s'_n^(2+δ) / τ'_n^(2+δ)) * simpleAssocLyapunovRatio`, and pointwise
   block-supremum Lindeberg domination
   `regroupedLindebergRatio ≤ (s'_n / τ'_n)^2 * simpleAssocLindebergRatio (ε / (2 l_n))`.
3. **Unregrouped moving CLTs (Theorem 6)**: unregrouped Lyapunov CLT, unregrouped Lindeberg
   sufficiency, and the two-sided Feller–Lévy–Lindeberg equivalence under `simpleVarBound → 0`
   (with the converse counterexample to unregrouped Lindeberg necessity proved in
   `Papers/arxiv_2108_10906/Counterexamples.lean`).

## Main declarations

* `Papers.arxiv_2108_10906.sum_variance_regroupedBlock_div_regroupedTotalStdDev_le_one`,
  `Papers.arxiv_2108_10906.exists_pos_sum_variance_regroupedBlock_div_movingStdDev_le`,
  `Papers.arxiv_2108_10906.regroupedUANProb_le_regroupedVarBound`.
* `Papers.arxiv_2108_10906.regroupedVarBound_le_mul_simpleVarBound`,
  `Papers.arxiv_2108_10906.regroupedLyapunovRatio_le_mul_simpleAssocLyapunovRatio`,
  `Papers.arxiv_2108_10906.eventually_regroupedLindebergRatio_le_mul_simpleAssocLindebergRatio`.
* `Papers.arxiv_2108_10906.tendsto_maxRegroupedStdRatio_of_simpleVarBound`,
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_of_simpleAssocLyapunovRatio`,
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_iff_isRegroupedLindeberg`,
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_of_simpleAssocLindebergRatio`.

## Source correspondence

* `main.tex` (`arXiv:2108.10906v1`):
  * ``, ``, ``, ``, ``:
    `sum_variance_regroupedBlock_div_regroupedTotalStdDev_le_one`,
    `exists_pos_sum_variance_regroupedBlock_div_movingStdDev_le`,
    `regroupedUANProb_le_regroupedVarBound`, `regroupedVarBound_le_mul_simpleVarBound`,
    `regroupedLyapunovRatio_le_mul_simpleAssocLyapunovRatio`,
    `eventually_regroupedLindebergRatio_le_mul_simpleAssocLindebergRatio`.
  * ``, ``:
    `tendstoInDistribution_movingSum_of_simpleAssocLyapunovRatio`,
    `tendstoInDistribution_movingSum_iff_isRegroupedLindeberg`,
    `tendstoInDistribution_movingSum_of_simpleAssocLindebergRatio`.

## Formalization Notes

* In Section 3.3 (``, Part (2)), the unregrouped Lindeberg condition
  `L'_n(ε / (2 l(n))) → 0` is stated with `"if and only if"`, whereas Section 4
  (``) derives only sufficiency
  (`tendstoInDistribution_movingSum_of_simpleAssocLindebergRatio`), while the exact equivalence
  under `B'_n → 0` uses `IsRegroupedLindeberg`
  (`tendstoInDistribution_movingSum_iff_isRegroupedLindeberg`).
  A formal counterexample to the converse of Part (2) is proved in
  `Papers/arxiv_2108_10906/Counterexamples.lean`
  (`exists_counterexample_simpleAssocLindeberg_converse`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_10906

section PrivateComparisonHelpers

private lemma one_le_of_mem_block_Ioc' {q l j k : ℕ}
    (hk : k ∈ Finset.Ioc (q + (j - 1) * l) (q + j * l)) : 1 ≤ k := by
  have hmem := Finset.mem_Ioc.mp hk; omega

private lemma regroupedBlock_eq_sum_block_Ioc' {Ω₀ : Type*} (X : ℕ → Ω₀ → ℝ) (q l : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (ω : Ω₀) :
    regroupedBlock X q l j ω = ∑ k ∈ Finset.Ioc (q + (j - 1) * l) (q + j * l), X k ω := by
  have heq : q + (j - 1) * l + l = q + j * l := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    congr 2; omega
  rw [regroupedBlock_def, shiftedSum_def, heq]

private lemma card_block_Ioc' (q l : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (Finset.Ioc (q + (j - 1) * l) (q + j * l)).card = l := by
  rw [Nat.card_Ioc]
  have hsub : (q + j * l) - (q + (j - 1) * l) = j * l - (j - 1) * l := by omega
  rw [hsub, ← Nat.sub_mul, Nat.sub_sub_self hj, one_mul]

private lemma memLp_regroupedBlock' {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {X : ℕ → Ω₀ → ℝ} (hL2 : IsL2Seq X μ) (q l j : ℕ) :
    MemLp (regroupedBlock X q l j) 2 μ := by
  have hfn : regroupedBlock X q l j = shiftedSum X (q + (j - 1) * l) l :=
    funext (regroupedBlock_def X q l j)
  rw [hfn]; exact hL2.memLp_shiftedSum _ _

private lemma sum_Icc_sum_block_Ioc' {α : Type*} [AddCommMonoid α] (q l m : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Ioc (q + (j - 1) * l) (q + j * l), f k) =
      ∑ k ∈ Finset.Ioc q (q + m * l), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    have hunion : Finset.Ioc q (q + (m + 1) * l) =
        Finset.Ioc q (q + m * l) ∪ Finset.Ioc (q + m * l) (q + (m + 1) * l) := by
      refine (Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right q (m * l)) ?_).symm
      rw [Nat.succ_mul]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ih, Nat.add_sub_cancel, add_comm,
      hunion, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

private lemma abs_sum_rpow_le_card_rpow_mul_sum' {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    (f : ι → ℝ) :
    |∑ i ∈ s, f i| ^ q ≤ (s.card : ℝ) ^ (q - 1) * ∑ i ∈ s, |f i| ^ q := by
  rcases eq_or_ne s ∅ with rfl | hs_ne
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hs_ne))
    have hjensen := (convexOn_rpow hq).map_sum_le (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹)
      (p := fun i ↦ |f i|) (fun _ _ ↦ inv_nonneg.mpr hc_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne'])
      (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul] at hjensen
    have havg : ∑ i ∈ s, |f i| = (s.card : ℝ) * ∑ i ∈ s, (s.card : ℝ)⁻¹ * |f i| := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    calc |∑ i ∈ s, f i| ^ q
      _ ≤ (∑ i ∈ s, |f i|) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ = (s.card : ℝ) ^ q * (∑ i ∈ s, (s.card : ℝ)⁻¹ * |f i|) ^ q := by
        rw [havg, Real.mul_rpow hc_pos.le
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (abs_nonneg _))]
      _ ≤ (s.card : ℝ) ^ q * ∑ i ∈ s, (s.card : ℝ)⁻¹ * |f i| ^ q :=
        mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hc_pos.le _)
      _ = ((s.card : ℝ) ^ q * (s.card : ℝ)⁻¹) * ∑ i ∈ s, |f i| ^ q := by
        rw [← Finset.mul_sum, mul_assoc]
      _ = (s.card : ℝ) ^ (q - 1) * ∑ i ∈ s, |f i| ^ q := by
        congr 1
        rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one hc_pos.ne',
          mul_inv_cancel_right₀ hc_pos.ne']
        norm_num

private lemma integrable_abs_rpow_of_memLp' {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {Y : Ω₀ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hY : MemLp Y (ENNReal.ofReal (2 + δ)) μ) :
    Integrable (fun ω ↦ |Y ω| ^ (2 + δ)) μ := by
  have hp0 : ENNReal.ofReal (2 + δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hint := hY.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 + δ)] at hint

end PrivateComparisonHelpers

/-! ### 1. Full-data versus regrouped-data comparisons (`BVH`, `UAN`, `(A1)`, `(A2)`, `(A3)`) -/

section FullDataComparisons

/-- **Bounded Variance Hypothesis (`BVH`) normalized by `regroupedTotalStdDev`**: for every `n`,
the sum of variances of
`regroupedBlock X (p n) (l n) j / regroupedTotalStdDev X P (p n) (l n) (m n)` over `1 ≤ j ≤ m n`
is bounded above by `1`. -/
theorem sum_variance_regroupedBlock_div_regroupedTotalStdDev_le_one
    {Ω : Type*} [MeasurableSpace Ω] (X : ℕ → Ω → ℝ) (P : Measure Ω)
    (p l m : ℕ → ℕ) (n : ℕ) :
    ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance
      (fun ω ↦ regroupedBlock X (p n) (l n) j ω /
        regroupedTotalStdDev X P (p n) (l n) (m n)) P ≤ 1 := by
  have hterm : ∀ j ∈ Finset.Icc 1 (m n),
      ProbabilityTheory.variance
        (fun ω ↦ regroupedBlock X (p n) (l n) j ω /
          regroupedTotalStdDev X P (p n) (l n) (m n)) P =
      (regroupedTotalVar X P (p n) (l n) (m n))⁻¹ *
        regroupedBlockVar X P (p n) (l n) j := fun j _ ↦ by
    have hfn : (fun ω ↦ regroupedBlock X (p n) (l n) j ω /
          regroupedTotalStdDev X P (p n) (l n) (m n)) =
        fun ω ↦ (regroupedTotalStdDev X P (p n) (l n) (m n))⁻¹ *
          regroupedBlock X (p n) (l n) j ω := by ext ω; rw [div_eq_inv_mul]
    rw [hfn, ProbabilityTheory.variance_const_mul, inv_pow, sq_regroupedTotalStdDev,
      ← regroupedBlockVar_def]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← regroupedTotalVar_def]
  by_cases h0 : regroupedTotalVar X P (p n) (l n) (m n) = 0
  · simp [h0]
  · rw [inv_mul_cancel₀ h0]

/-- **Bounded Variance Hypothesis (`BVH`) normalized by `movingStdDev`**: under
`CondHa X P p id l m` and eventual positivity of `l`, there exists `c > 0` uniformly bounding the
sum of variances of `regroupedBlock X (p n) (l n) j / movingStdDev X P p n` across all `n : ℕ`. -/
theorem exists_pos_sum_variance_regroupedBlock_div_movingStdDev_le
    {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {p l m : ℕ → ℕ} (hHa : CondHa X P p id l m) (hl : ∀ᶠ n in atTop, 0 < l n) :
    ∃ c > 0, ∀ n, ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance
      (fun ω ↦ regroupedBlock X (p n) (l n) j ω / movingStdDev X P p n) P ≤ c := by
  let a : ℕ → ℝ := fun n ↦
    ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance
      (fun ω ↦ regroupedBlock X (p n) (l n) j ω / movingStdDev X P p n) P
  have ha_eq : ∀ n, a n = regroupedTotalVar X P (p n) (l n) (m n) / movingVar X P p n :=
    fun n ↦ by
      have hterm : ∀ j ∈ Finset.Icc 1 (m n),
          ProbabilityTheory.variance
            (fun ω ↦ regroupedBlock X (p n) (l n) j ω / movingStdDev X P p n) P =
          (movingVar X P p n)⁻¹ * regroupedBlockVar X P (p n) (l n) j := fun j _ ↦ by
        have hfn : (fun ω ↦ regroupedBlock X (p n) (l n) j ω / movingStdDev X P p n) =
            fun ω ↦ (movingStdDev X P p n)⁻¹ * regroupedBlock X (p n) (l n) j ω := by
          ext ω; rw [div_eq_inv_mul]
        rw [hfn, ProbabilityTheory.variance_const_mul, inv_pow, sq_movingStdDev,
          ← regroupedBlockVar_def]
      dsimp only [a]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← regroupedTotalVar_def, inv_mul_eq_div]
  have htend : Tendsto a atTop (𝓝 1) := by
    have hdiv := (condHa_iff_tendsto_regroupedTotalVar_div hl).mp hHa
    exact hdiv.congr fun n ↦ (ha_eq n).symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 2 one_lt_two)
  let c : ℝ := max 2 ((Finset.range N).fold max (0 : ℝ) a)
  refine ⟨c, lt_of_lt_of_le zero_lt_two (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).le.trans (le_max_left _ _)
  · push Not at hn
    exact (le_fold_max_zero (Finset.mem_range.mpr hn) : a n ≤ _).trans (le_max_right _ _)

/-- **Chebyshev domination of regrouped uniform asymptotic negligibility (`UAN`)**: for `0 < ε` and
`0 < regroupedTotalVar X P (p n) (l n) (m n)` under `IsCenteredSeq` and `IsL2Seq`,
`regroupedUANProb X P p l m ε n ≤ regroupedVarBound X P p l m ε n`. -/
theorem regroupedUANProb_le_regroupedVarBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (p l m : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hτ : 0 < regroupedTotalVar X P (p n) (l n) (m n)) :
    regroupedUANProb X P p l m ε n ≤ regroupedVarBound X P p l m ε n := by
  rw [regroupedUANProb_def, regroupedVarBound_def]
  have hdenom_pos : 0 < ε ^ 2 * regroupedTotalVar X P (p n) (l n) (m n) :=
    mul_pos (sq_pos_of_pos hε) hτ
  have hrhs_nn : 0 ≤ (ε ^ 2 * regroupedTotalVar X P (p n) (l n) (m n))⁻¹ *
      (Finset.Icc 1 (m n)).fold max 0 fun j ↦ regroupedBlockVar X P (p n) (l n) j :=
    mul_nonneg (inv_nonneg.mpr hdenom_pos.le) (fold_max_zero_nonneg _ _)
  refine fold_max_zero_le _ hrhs_nn fun j hj ↦ ?_
  let Y : Ω → ℝ := regroupedBlock X (p n) (l n) j
  let c : ℝ := ε * regroupedTotalStdDev X P (p n) (l n) (m n)
  have hY_mem : MemLp Y 2 P := memLp_regroupedBlock' hL2 (p n) (l n) j
  have hs : NullMeasurableSet {ω | c ≤ |Y ω|} P :=
    (continuous_abs.measurable.comp_aemeasurable hY_mem.aemeasurable).nullMeasurable
      measurableSet_Ici
  have hc_sq : c ^ 2 = ε ^ 2 * regroupedTotalVar X P (p n) (l n) (m n) := by
    dsimp only [c]; rw [mul_pow, sq_regroupedTotalStdDev]
  have hcheb : c ^ 2 * P.real {ω | c ≤ |Y ω|} ≤ regroupedBlockVar X P (p n) (l n) j := by
    calc c ^ 2 * P.real {ω | c ≤ |Y ω|}
      _ = ∫ _ in {ω | c ≤ |Y ω|}, c ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in {ω | c ≤ |Y ω|}, Y ω ^ 2 ∂P := by
        refine integral_mono_ae integrableOn_const hY_mem.integrable_sq.integrableOn ?_
        filter_upwards [ae_restrict_mem₀ hs] with ω (hω : c ≤ |Y ω|)
        have hc_nn : 0 ≤ c := mul_nonneg hε.le (regroupedTotalStdDev_nonneg _ _ _ _ _)
        rw [← sq_abs (Y ω)]; exact pow_le_pow_left₀ hc_nn hω 2
      _ ≤ ∫ ω, Y ω ^ 2 ∂P :=
        setIntegral_le_integral hY_mem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)
      _ = regroupedBlockVar X P (p n) (l n) j := by
        rw [regroupedBlockVar_eq_shiftedVar, shiftedVar_eq_integral_sq hcent hL2]; rfl
  rw [← hc_sq] at hdenom_pos ⊢
  refine (le_inv_mul_iff₀ hdenom_pos).mpr (hcheb.trans ?_)
  exact le_fold_max_zero hj

/-- **(A1) Regrouped versus simple variance-negligibility bound**: for `1 ≤ n` under
`IsBlockDecomp l m r`, `IsL2Seq X P`, `0 < ε`, `0 < movingVar X P p n`, and
`0 < regroupedTotalVar X P (p n) (l n) (m n)`,
`regroupedVarBound X P p l m ε n ≤ (movingStdDev / regroupedTotalStdDev)^2 * simpleVarBound`. -/
theorem regroupedVarBound_le_mul_simpleVarBound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hL2 : IsL2Seq X P) {p l m r : ℕ → ℕ} (hdecomp : IsBlockDecomp l m r)
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 1 ≤ n)
    (hs : 0 < movingVar X P p n) (hτ : 0 < regroupedTotalVar X P (p n) (l n) (m n)) :
    regroupedVarBound X P p l m ε n ≤
      (movingStdDev X P p n / regroupedTotalStdDev X P (p n) (l n) (m n)) ^ 2 *
        simpleVarBound X P p l ε n := by
  obtain ⟨hdecomp_eq, hrl⟩ := (isBlockDecomp_iff.mp hdecomp).1 n hn
  have hml_le : m n * l n ≤ n := by omega
  let M : ℝ := (Finset.Ioc (p n) (p n + n)).fold max 0 fun k ↦ termSecondMoment X P k
  have hM_nn : 0 ≤ M := fold_max_zero_nonneg _ _
  have hblock_le : (Finset.Icc 1 (m n)).fold max 0 (fun j ↦ regroupedBlockVar X P (p n) (l n) j) ≤
      (l n : ℝ) ^ 2 * M := by
    refine fold_max_zero_le _ (mul_nonneg (sq_nonneg _) hM_nn) fun j hj ↦ ?_
    have hj_bounds := Finset.mem_Icc.mp hj
    let B : Finset ℕ := Finset.Ioc (p n + (j - 1) * l n) (p n + j * l n)
    have hB_card : B.card = l n := card_block_Ioc' (p n) (l n) hj_bounds.1
    have hB_sub : B ⊆ Finset.Ioc (p n) (p n + n) := fun k hk ↦ by
      have hk_mem := Finset.mem_Ioc.mp hk
      have hjl : j * l n ≤ m n * l n := Nat.mul_le_mul_right (l n) hj_bounds.2
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hvar_le_sq : regroupedBlockVar X P (p n) (l n) j ≤
        ∫ ω, (regroupedBlock X (p n) (l n) j ω) ^ 2 ∂P := by
      have hmem := memLp_regroupedBlock' hL2 (p n) (l n) j
      rw [regroupedBlockVar_def, ProbabilityTheory.variance_eq_sub hmem]
      simp only [Pi.pow_apply]
      linarith [sq_nonneg (P[regroupedBlock X (p n) (l n) j])]
    have hcs_pt : ∀ ω : Ω, (regroupedBlock X (p n) (l n) j ω) ^ 2 ≤
        (l n : ℝ) * ∑ k ∈ B, (X k ω) ^ 2 := fun ω ↦ by
      rw [regroupedBlock_eq_sum_block_Ioc' X (p n) (l n) hj_bounds.1 ω]
      have hq := abs_sum_rpow_le_card_rpow_mul_sum' B (by norm_num : (1 : ℝ) ≤ 2) (fun k ↦ X k ω)
      rw [hB_card] at hq
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_two, Real.rpow_one, sq_abs] using hq
    have hint_rhs : Integrable (fun ω ↦ (l n : ℝ) * ∑ k ∈ B, (X k ω) ^ 2) P :=
      (integrable_finsetSum B fun k hk ↦
        (hL2.memLp (one_le_of_mem_block_Ioc' hk)).integrable_sq).const_mul _
    have hint_lhs : Integrable (fun ω ↦ (regroupedBlock X (p n) (l n) j ω) ^ 2) P :=
      (memLp_regroupedBlock' hL2 (p n) (l n) j).integrable_sq
    calc regroupedBlockVar X P (p n) (l n) j
      _ ≤ ∫ ω, (regroupedBlock X (p n) (l n) j ω) ^ 2 ∂P := hvar_le_sq
      _ ≤ ∫ ω, (l n : ℝ) * ∑ k ∈ B, (X k ω) ^ 2 ∂P := integral_mono hint_lhs hint_rhs hcs_pt
      _ = (l n : ℝ) * ∑ k ∈ B, termSecondMoment X P k := by
        rw [integral_const_mul, integral_finsetSum B fun k hk ↦
          (hL2.memLp (one_le_of_mem_block_Ioc' hk)).integrable_sq]
        rfl
      _ ≤ (l n : ℝ) * ∑ _ ∈ B, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ le_fold_max_zero (hB_sub hk))
          (Nat.cast_nonneg (l n))
      _ = (l n : ℝ) ^ 2 * M := by
        rw [Finset.sum_const, hB_card, nsmul_eq_mul, sq, mul_assoc]
  rw [regroupedVarBound_def, simpleVarBound_def, div_pow, sq_movingStdDev,
    sq_regroupedTotalStdDev]
  refine (mul_le_mul_of_nonneg_left hblock_le
    (inv_nonneg.mpr (mul_pos (sq_pos_of_pos hε) hτ).le)).trans_eq ?_
  dsimp only [M]
  field_simp [hε.ne', hs.ne', hτ.ne']

/-- **(A2) Regrouped versus simple associated Lyapunov bound**: for `0 < δ` and `1 ≤ n` under
`IsBlockDecomp l m r`, finite `(2 + δ)`-moments, `0 < movingStdDev X P p n`, and
`0 < regroupedTotalStdDev X P (p n) (l n) (m n)`,
`regroupedLyapunovRatio ≤ (s'_n^(2+δ) / τ'_n^(2+δ)) * simpleAssocLyapunovRatio`. -/
theorem regroupedLyapunovRatio_le_mul_simpleAssocLyapunovRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {p l m r : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hdecomp : IsBlockDecomp l m r) {n : ℕ} (hn : 1 ≤ n)
    (hs : 0 < movingStdDev X P p n)
    (hτ : 0 < regroupedTotalStdDev X P (p n) (l n) (m n)) :
    regroupedLyapunovRatio X P p l m δ n ≤
      (movingStdDev X P p n ^ (2 + δ) /
          regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ)) *
        simpleAssocLyapunovRatio X P p l δ n := by
  obtain ⟨hdecomp_eq, hrl⟩ := (isBlockDecomp_iff.mp hdecomp).1 n hn
  have hl_pos : 0 < l n := Nat.zero_lt_of_lt hrl
  have hl_real_pos : (0 : ℝ) < l n := Nat.cast_pos.mpr hl_pos
  have hml_le : m n * l n ≤ n := by omega
  have hsum_le : (∑ j ∈ Finset.Icc 1 (m n),
        ∫ ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ∂P) ≤
      (l n : ℝ) ^ (1 + δ) *
        ∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, |X k ω| ^ (2 + δ) ∂P := by
    have hblock_le : ∀ j ∈ Finset.Icc 1 (m n),
        (∫ ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ∂P) ≤
          (l n : ℝ) ^ (1 + δ) * ∑ k ∈ Finset.Ioc (p n + (j - 1) * l n) (p n + j * l n),
            ∫ ω, |X k ω| ^ (2 + δ) ∂P := fun j hj ↦ by
      have hj_bounds := Finset.mem_Icc.mp hj
      let B : Finset ℕ := Finset.Ioc (p n + (j - 1) * l n) (p n + j * l n)
      have hB_card : B.card = l n := card_block_Ioc' (p n) (l n) hj_bounds.1
      have hpt : ∀ ω : Ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ≤
          (l n : ℝ) ^ (1 + δ) * ∑ k ∈ B, |X k ω| ^ (2 + δ) := fun ω ↦ by
        rw [regroupedBlock_eq_sum_block_Ioc' X (p n) (l n) hj_bounds.1 ω]
        have hq := abs_sum_rpow_le_card_rpow_mul_sum' B (by linarith : 1 ≤ 2 + δ) (fun k ↦ X k ω)
        simpa only [hB_card, show (2 + δ) - 1 = 1 + δ by ring] using hq
      have hblock_mem : MemLp (regroupedBlock X (p n) (l n) j) (ENNReal.ofReal (2 + δ)) P := by
        have hfn : regroupedBlock X (p n) (l n) j = fun ω ↦ ∑ k ∈ B, X k ω :=
          funext (regroupedBlock_eq_sum_block_Ioc' X (p n) (l n) hj_bounds.1)
        rw [hfn]
        exact memLp_finsetSum B fun k hk ↦ hLp k (one_le_of_mem_block_Ioc' hk)
      have hint_lhs := integrable_abs_rpow_of_memLp' hδ hblock_mem
      have hint_rhs : Integrable (fun ω ↦ (l n : ℝ) ^ (1 + δ) * ∑ k ∈ B, |X k ω| ^ (2 + δ)) P :=
        (integrable_finsetSum B fun k hk ↦
          integrable_abs_rpow_of_memLp' hδ (hLp k (one_le_of_mem_block_Ioc' hk))).const_mul _
      refine (integral_mono hint_lhs hint_rhs hpt).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum B fun k hk ↦
        integrable_abs_rpow_of_memLp' hδ (hLp k (one_le_of_mem_block_Ioc' hk))]
    calc (∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ∂P)
      _ ≤ ∑ j ∈ Finset.Icc 1 (m n), (l n : ℝ) ^ (1 + δ) *
            ∑ k ∈ Finset.Ioc (p n + (j - 1) * l n) (p n + j * l n),
              ∫ ω, |X k ω| ^ (2 + δ) ∂P := Finset.sum_le_sum hblock_le
      _ = (l n : ℝ) ^ (1 + δ) *
            ∑ k ∈ Finset.Ioc (p n) (p n + m n * l n), ∫ ω, |X k ω| ^ (2 + δ) ∂P := by
        rw [← Finset.mul_sum, sum_Icc_sum_block_Ioc']
      _ ≤ (l n : ℝ) ^ (1 + δ) *
            ∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, |X k ω| ^ (2 + δ) ∂P := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Real.rpow_nonneg hl_real_pos.le _)
        intro k hk; have hk' := Finset.mem_Ioc.mp hk
        exact Finset.mem_Ioc.mpr ⟨hk'.1, by omega⟩
  rw [regroupedLyapunovRatio_def, simpleAssocLyapunovRatio_def]
  have hs_rpow : 0 < movingStdDev X P p n ^ (2 + δ) := Real.rpow_pos_of_pos hs _
  have hτ_rpow : 0 < regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ) :=
    Real.rpow_pos_of_pos hτ _
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hτ_rpow.le)).trans_eq ?_
  field_simp [hs_rpow.ne', hτ_rpow.ne']

/-- **(A3) Eventual regrouped versus simple associated Lindeberg domination**: under `IsL2Seq`,
`IsBlockDecomp l m r`, `CondHa X P p id l m`, and `0 < ε`, eventually
`regroupedLindebergRatio X P p l m ε n ≤ (s'_n / τ'_n)^2 * simpleAssocLindebergRatio (ε / (2 l_n))`.
-/
theorem eventually_regroupedLindebergRatio_le_mul_simpleAssocLindebergRatio
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hL2 : IsL2Seq X P) {p l m r : ℕ → ℕ}
    (hdecomp : IsBlockDecomp l m r) (hHa : CondHa X P p id l m) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      regroupedLindebergRatio X P p l m ε n ≤
        (movingStdDev X P p n / regroupedTotalStdDev X P (p n) (l n) (m n)) ^ 2 *
          simpleAssocLindebergRatio X P p l (ε / (2 * (l n : ℝ))) n := by
  have hdiv := (condHa_iff_tendsto_regroupedTotalVar_div
    hdecomp.isWindowBlockDecomp.eventually_l_pos).mp hHa
  filter_upwards [eventually_ge_atTop 1, hHa.eventually_shiftedVar_pos,
    (tendsto_order.mp hdiv).1 (1 / 4) (by norm_num)] with n hn hs_var hquarter
  obtain ⟨hdecomp_eq, hrl⟩ := (isBlockDecomp_iff.mp hdecomp).1 n hn
  have hl_pos : 0 < l n := Nat.zero_lt_of_lt hrl
  have hl_real_pos : (0 : ℝ) < l n := Nat.cast_pos.mpr hl_pos
  have hml_le : m n * l n ≤ n := by omega
  have hs_var_pos : 0 < movingVar X P p n := hs_var
  have hτ_var_pos : 0 < regroupedTotalVar X P (p n) (l n) (m n) := by
    have h1 := (lt_div_iff₀ hs_var_pos).mp hquarter; linarith
  have hhalf_lt : (1 / 2 : ℝ) * movingStdDev X P p n <
      regroupedTotalStdDev X P (p n) (l n) (m n) := by
    by_contra hle; push Not at hle
    have hsq := pow_le_pow_left₀ (regroupedTotalStdDev_nonneg X P (p n) (l n) (m n)) hle 2
    rw [mul_pow, sq_regroupedTotalStdDev, sq_movingStdDev] at hsq
    have h1 := (lt_div_iff₀ hs_var_pos).mp hquarter
    linarith
  have hblock_le : ∀ j ∈ Finset.Icc 1 (m n),
      (∫ ω in {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
          |regroupedBlock X (p n) (l n) j ω|},
          |regroupedBlock X (p n) (l n) j ω| ^ 2 ∂P) ≤
        (l n : ℝ) ^ 2 * ∑ k ∈ Finset.Ioc (p n + (j - 1) * l n) (p n + j * l n),
          ∫ ω in {ω | ε / (2 * (l n : ℝ)) * movingStdDev X P p n < |X k ω|},
            (X k ω) ^ 2 ∂P := fun j hj ↦ by
    have hj_bounds := Finset.mem_Icc.mp hj
    let B : Finset ℕ := Finset.Ioc (p n + (j - 1) * l n) (p n + j * l n)
    have hB_card : B.card = l n := card_block_Ioc' (p n) (l n) hj_bounds.1
    have hB_ne : B.Nonempty := Finset.card_pos.mp (hB_card ▸ hl_pos)
    let SL : Set Ω := {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
      |regroupedBlock X (p n) (l n) j ω|}
    let SR : ℕ → Set Ω := fun k ↦
      {ω | ε / (2 * (l n : ℝ)) * movingStdDev X P p n < |X k ω|}
    have hT_mem : MemLp (regroupedBlock X (p n) (l n) j) 2 P :=
      memLp_regroupedBlock' hL2 (p n) (l n) j
    have hSL_meas : NullMeasurableSet SL P :=
      (continuous_abs.measurable.comp_aemeasurable hT_mem.aemeasurable).nullMeasurable
        measurableSet_Ici
    have hSR_meas : ∀ k ∈ B, NullMeasurableSet (SR k) P := fun k hk ↦
      (continuous_abs.measurable.comp_aemeasurable
        (hL2.aemeasurable (one_le_of_mem_block_Ioc' hk))).nullMeasurable measurableSet_Ioi
    have hpt : ∀ ω : Ω,
        SL.indicator (fun ω' ↦ |regroupedBlock X (p n) (l n) j ω'| ^ 2) ω ≤
          (l n : ℝ) ^ 2 * ∑ k ∈ B, (SR k).indicator (fun ω' ↦ (X k ω') ^ 2) ω := fun ω ↦ by
      by_cases hω : ω ∈ SL
      · rw [Set.indicator_of_mem hω]
        obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := B.exists_mem_eq_sup' hB_ne fun k ↦ |X k ω|
        have hT_le : |regroupedBlock X (p n) (l n) j ω| ≤ (l n : ℝ) * |X k₀ ω| := by
          rw [regroupedBlock_eq_sum_block_Ioc' X (p n) (l n) hj_bounds.1 ω]
          calc |∑ k ∈ B, X k ω|
            _ ≤ ∑ k ∈ B, |X k ω| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ ∈ B, B.sup' hB_ne (fun r ↦ |X r ω|) :=
              Finset.sum_le_sum fun r hr ↦ Finset.le_sup' (fun s ↦ |X s ω|) hr
            _ = (l n : ℝ) * |X k₀ ω| := by rw [Finset.sum_const, hB_card, nsmul_eq_mul, hk₀_eq]
        have hk₀_SR : ω ∈ SR k₀ := by
          dsimp only [SR]; rw [Set.mem_ofPred_eq]
          have h1 : ε * ((1 / 2 : ℝ) * movingStdDev X P p n) <
              ε * regroupedTotalStdDev X P (p n) (l n) (m n) :=
            mul_lt_mul_of_pos_left hhalf_lt hε
          have h2 : ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤ (l n : ℝ) * |X k₀ ω| :=
            hω.trans hT_le
          have h3 : (ε * ((1 / 2 : ℝ) * movingStdDev X P p n)) / (l n : ℝ) < |X k₀ ω| :=
            (div_lt_iff₀' hl_real_pos).mpr (h1.trans_le h2)
          exact h3.trans_eq' (by ring)
        have hsingle : (X k₀ ω) ^ 2 ≤ ∑ k ∈ B, (SR k).indicator (fun ω' ↦ (X k ω') ^ 2) ω := by
          have hind_eq : (SR k₀).indicator (fun ω' ↦ (X k₀ ω') ^ 2) ω = (X k₀ ω) ^ 2 :=
            Set.indicator_of_mem hk₀_SR _
          rw [← hind_eq]
          exact Finset.single_le_sum
            (fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω) hk₀_mem
        calc |regroupedBlock X (p n) (l n) j ω| ^ 2
          _ ≤ ((l n : ℝ) * |X k₀ ω|) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hT_le 2
          _ = (l n : ℝ) ^ 2 * (X k₀ ω) ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ (l n : ℝ) ^ 2 * ∑ k ∈ B, (SR k).indicator (fun ω' ↦ (X k ω') ^ 2) ω :=
            mul_le_mul_of_nonneg_left hsingle (sq_nonneg _)
      · rw [Set.indicator_of_notMem hω]
        exact mul_nonneg (sq_nonneg _)
          (Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
    have hint_lhs : Integrable
        (SL.indicator fun ω ↦ |regroupedBlock X (p n) (l n) j ω| ^ 2) P := by
      have hsq_eq : (fun ω ↦ |regroupedBlock X (p n) (l n) j ω| ^ 2) =
          fun ω ↦ (regroupedBlock X (p n) (l n) j ω) ^ 2 := funext fun _ ↦ sq_abs _
      rw [hsq_eq]
      exact hT_mem.integrable_sq.integrableOn.integrable_indicator₀ hSL_meas
    have hint_SR : ∀ k ∈ B, Integrable ((SR k).indicator fun ω ↦ (X k ω) ^ 2) P := fun k hk ↦
      (hL2.memLp (one_le_of_mem_block_Ioc' hk)).integrable_sq.integrableOn.integrable_indicator₀
        (hSR_meas k hk)
    rw [← integral_indicator₀ hSL_meas]
    refine (integral_mono hint_lhs ((integrable_finsetSum B hint_SR).const_mul _) hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum B hint_SR]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ integral_indicator₀ (hSR_meas k hk)
  have hsum_le : (∑ j ∈ Finset.Icc 1 (m n),
        ∫ ω in {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
          |regroupedBlock X (p n) (l n) j ω|},
          |regroupedBlock X (p n) (l n) j ω| ^ 2 ∂P) ≤
      (l n : ℝ) ^ 2 * ∑ k ∈ Finset.Ioc (p n) (p n + n),
        ∫ ω in {ω | ε / (2 * (l n : ℝ)) * movingStdDev X P p n < |X k ω|},
          (X k ω) ^ 2 ∂P := by
    calc (∑ j ∈ Finset.Icc 1 (m n),
          ∫ ω in {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
            |regroupedBlock X (p n) (l n) j ω|},
            |regroupedBlock X (p n) (l n) j ω| ^ 2 ∂P)
      _ ≤ ∑ j ∈ Finset.Icc 1 (m n), (l n : ℝ) ^ 2 *
            ∑ k ∈ Finset.Ioc (p n + (j - 1) * l n) (p n + j * l n),
              ∫ ω in {ω | ε / (2 * (l n : ℝ)) * movingStdDev X P p n < |X k ω|},
                (X k ω) ^ 2 ∂P := Finset.sum_le_sum hblock_le
      _ = (l n : ℝ) ^ 2 * ∑ k ∈ Finset.Ioc (p n) (p n + m n * l n),
            ∫ ω in {ω | ε / (2 * (l n : ℝ)) * movingStdDev X P p n < |X k ω|},
              (X k ω) ^ 2 ∂P := by
        rw [← Finset.mul_sum, sum_Icc_sum_block_Ioc']
      _ ≤ (l n : ℝ) ^ 2 * ∑ k ∈ Finset.Ioc (p n) (p n + n),
            ∫ ω in {ω | ε / (2 * (l n : ℝ)) * movingStdDev X P p n < |X k ω|},
              (X k ω) ^ 2 ∂P := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
        intro k hk; have hk' := Finset.mem_Ioc.mp hk
        exact Finset.mem_Ioc.mpr ⟨hk'.1, by omega⟩
  rw [regroupedLindebergRatio_def, simpleAssocLindebergRatio_def, div_pow, sq_movingStdDev,
    sq_regroupedTotalStdDev]
  refine (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hτ_var_pos.le)).trans_eq ?_
  field_simp [hs_var_pos.ne', hτ_var_pos.ne']

end FullDataComparisons

/-! ### 2. Unregrouped moving central limit theorems -/

section UnregroupedCLT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Unregrouped associated Lyapunov moving central limit theorem**: under `0 < δ`, finite
`(2 + δ)`-moments, `IsCenteredSeq`, `IsAssociatedSeq`, `IsBlockDecomp l m r`, `CondHa`, `CondHab`,
and `simpleAssocLyapunovRatio X P p l δ n → 0`, the normalized moving sum
`movingSum X p n / movingStdDev X P p n` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_movingSum_of_simpleAssocLyapunovRatio
    {X : ℕ → Ω → ℝ} {p l m r : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hcent : IsCenteredSeq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsBlockDecomp l m r)
    (hHa : CondHa X P p id l m) (hHab : CondHab X P p id l m)
    (hLyap : Tendsto (simpleAssocLyapunovRatio X P p l δ) atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
      atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) := by
  refine tendstoInDistribution_movingSum_of_assoc_lyapunov hδ hLp hcent hassoc hdecomp hHa hHab ?_
  rw [condHc_iff]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLyap
    (.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr
      (Real.rpow_nonneg (shiftedStdDev_nonneg X P (p n) n) _))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) ?_
  filter_upwards [eventually_ge_atTop 1, hHa.eventually_shiftedVar_pos,
    hHa.eventually_regroupedTotalVar_pos hdecomp.isWindowBlockDecomp.eventually_l_pos]
    with n hn hs_pos hτ_pos
  have hs_std : 0 < movingStdDev X P p n := by
    rw [movingStdDev_def]; exact Real.sqrt_pos.mpr hs_pos
  have hτ_std : 0 < regroupedTotalStdDev X P (p n) (l n) (m n) := by
    rw [regroupedTotalStdDev_def]; exact Real.sqrt_pos.mpr hτ_pos
  have ha2 := regroupedLyapunovRatio_le_mul_simpleAssocLyapunovRatio hδ hLp hdecomp hn hs_std
    hτ_std
  rw [regroupedLyapunovRatio_def] at ha2
  have hτ_rpow : 0 < regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ) :=
    Real.rpow_pos_of_pos hτ_std _
  have hs_rpow : 0 < movingStdDev X P p n ^ (2 + δ) := Real.rpow_pos_of_pos hs_std _
  have hmul := mul_le_mul_of_nonneg_left ha2 (div_nonneg hτ_rpow.le hs_rpow.le)
  have hleft : (regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ) /
        movingStdDev X P p n ^ (2 + δ)) *
      ((regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ))⁻¹ *
        ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ∂P) =
      (shiftedStdDev X P (p n) n ^ (2 + δ))⁻¹ *
        ∑ j ∈ Finset.Icc 1 (m n), ∫ ω, |regroupedBlock X (p n) (l n) j ω| ^ (2 + δ) ∂P := by
    rw [← movingStdDev_eq_shiftedStdDev]; field_simp [hτ_rpow.ne', hs_rpow.ne']
  have hright : (regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ) /
        movingStdDev X P p n ^ (2 + δ)) *
      ((movingStdDev X P p n ^ (2 + δ) /
          regroupedTotalStdDev X P (p n) (l n) (m n) ^ (2 + δ)) *
        simpleAssocLyapunovRatio X P p l δ n) = simpleAssocLyapunovRatio X P p l δ n := by
    field_simp [hτ_rpow.ne', hs_rpow.ne']
  simpa only [id_eq, hleft, hright] using hmul

/-- Vanishing of `simpleVarBound X P p l ε` at any `ε > 0` under `IsL2Seq`, `IsBlockDecomp`, and
`CondHa` implies `maxRegroupedStdRatio → 0`. -/
theorem tendsto_maxRegroupedStdRatio_of_simpleVarBound
    {X : ℕ → Ω → ℝ} (hL2 : IsL2Seq X P) {p l m r : ℕ → ℕ}
    (hdecomp : IsBlockDecomp l m r) (hHa : CondHa X P p id l m)
    {ε : ℝ} (hε : 0 < ε) (hB : Tendsto (simpleVarBound X P p l ε) atTop (𝓝 0)) :
    Tendsto (fun n ↦ maxRegroupedStdRatio X P (p n) (l n) (m n)) atTop (𝓝 0) := by
  have hdiv := (condHa_iff_tendsto_regroupedTotalVar_div
    hdecomp.isWindowBlockDecomp.eventually_l_pos).mp hHa
  have hinv : Tendsto (fun n ↦ movingVar X P p n / regroupedTotalVar X P (p n) (l n) (m n))
      atTop (𝓝 1) := by
    have h1 := hdiv.inv₀ one_ne_zero
    rw [inv_one] at h1
    simpa only [inv_div, ← movingVar_eq_shiftedVar, id_eq] using h1
  have hreg : Tendsto (regroupedVarBound X P p l m ε) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun n ↦
        (movingVar X P p n / regroupedTotalVar X P (p n) (l n) (m n)) *
          simpleVarBound X P p l ε n) atTop (𝓝 0) := by simpa using hinv.mul hB
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (.of_forall fun n ↦ by
        rw [regroupedVarBound_def]
        exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (sq_nonneg _)
          (regroupedTotalVar_nonneg _ _ _ _ _))) (fold_max_zero_nonneg _ _)) ?_
    filter_upwards [eventually_ge_atTop 1, hHa.eventually_shiftedVar_pos,
      hHa.eventually_regroupedTotalVar_pos hdecomp.isWindowBlockDecomp.eventually_l_pos]
      with n hn hs hτ
    refine (regroupedVarBound_le_mul_simpleVarBound hL2 hdecomp hε hn hs hτ).trans_eq ?_
    rw [div_pow, sq_movingStdDev, sq_regroupedTotalStdDev]
  have hsq : Tendsto (fun n ↦ maxRegroupedStdRatio X P (p n) (l n) (m n) ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun n ↦ ε ^ 2 * regroupedVarBound X P p l m ε n) atTop (𝓝 0) := by
      simpa using hreg.const_mul (ε ^ 2)
    refine hmul.congr' ?_
    filter_upwards [hHa.eventually_regroupedTotalVar_pos
      hdecomp.isWindowBlockDecomp.eventually_l_pos] with n hτ
    rw [maxRegroupedStdRatio_def, ← fold_max_zero_sq _ fun j _ ↦
      div_nonneg (Real.sqrt_nonneg _) (regroupedTotalStdDev_nonneg _ _ _ _ _),
      regroupedVarBound_def, ← mul_assoc, mul_inv_rev, mul_comm (regroupedTotalVar _ _ _ _ _)⁻¹,
      ← mul_assoc, mul_inv_cancel₀ (sq_pos_of_pos hε).ne', one_mul]
    have hpull : ((Finset.Icc 1 (m n)).fold max 0 fun j ↦
          (√(regroupedBlockVar X P (p n) (l n) j) /
            regroupedTotalStdDev X P (p n) (l n) (m n)) ^ 2) =
        (regroupedTotalVar X P (p n) (l n) (m n))⁻¹ *
          (Finset.Icc 1 (m n)).fold max 0 fun j ↦ regroupedBlockVar X P (p n) (l n) j := by
      have hterm : ∀ j : ℕ,
          (√(regroupedBlockVar X P (p n) (l n) j) /
            regroupedTotalStdDev X P (p n) (l n) (m n)) ^ 2 =
          (regroupedTotalVar X P (p n) (l n) (m n))⁻¹ *
            regroupedBlockVar X P (p n) (l n) j := fun j ↦ by
        rw [div_pow, Real.sq_sqrt (regroupedBlockVar_nonneg X P (p n) (l n) j),
          sq_regroupedTotalStdDev, div_eq_inv_mul]
      rw [Finset.fold_congr fun j _ ↦ hterm j,
        ← mul_fold_max_zero (Finset.Icc 1 (m n)) (inv_nonneg.mpr hτ.le)]
    exact hpull.symm
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at hsqrt
  refine hsqrt.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  exact Real.sqrt_sq (by rw [maxRegroupedStdRatio_def]; exact fold_max_zero_nonneg _ _)

/-- **Two-sided Feller–Lévy–Lindeberg equivalence under unregrouped variance negligibility**:
when `simpleVarBound X P p l ε n → 0` for all `ε > 0`,
`movingSum / movingStdDev →ᵈ gaussianReal 0 1` holds if and only if
`IsRegroupedLindeberg X P p id l m` holds. -/
theorem tendstoInDistribution_movingSum_iff_isRegroupedLindeberg
    {X : ℕ → Ω → ℝ} {p l m r : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsBlockDecomp l m r)
    (hHa : CondHa X P p id l m) (hHab : CondHab X P p id l m)
    (hB : ∀ ε > 0, Tendsto (simpleVarBound X P p l ε) atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
        (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
        atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) ↔
      IsRegroupedLindeberg X P p id l m := by
  have hiff := tendstoInDistribution_movingSum_and_maxRegroupedStdRatio_iff hcent hL2 hassoc
    hdecomp hHa hHab
  have hmax : Tendsto (fun n ↦ maxRegroupedStdRatio X P (p n) (l n) (m n)) atTop (𝓝 0) :=
    tendsto_maxRegroupedStdRatio_of_simpleVarBound hL2 hdecomp hHa one_pos (hB 1 one_pos)
  exact ⟨fun hdist ↦ hiff.mp ⟨hdist, hmax⟩, fun hlind ↦ (hiff.mpr hlind).1⟩

/-- **Unregrouped associated Lindeberg sufficiency**: under `IsCenteredSeq`, `IsL2Seq`,
`IsAssociatedSeq`, `IsBlockDecomp l m r`, `CondHa`, `CondHab`, and
`∀ ε > 0, simpleAssocLindebergRatio X P p l (ε / (2 * l n)) n → 0`, the normalized moving sum
`movingSum X p n / movingStdDev X P p n` converges in distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_movingSum_of_simpleAssocLindebergRatio
    {X : ℕ → Ω → ℝ} {p l m r : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsBlockDecomp l m r)
    (hHa : CondHa X P p id l m) (hHab : CondHab X P p id l m)
    (hLind : ∀ ε > 0, Tendsto
      (fun n ↦ simpleAssocLindebergRatio X P p l (ε / (2 * (l n : ℝ))) n) atTop (𝓝 0)) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
      atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) := by
  suffices hreg : IsRegroupedLindeberg X P p id l m from
    ((tendstoInDistribution_movingSum_and_maxRegroupedStdRatio_iff hcent hL2 hassoc hdecomp
      hHa hHab).mpr hreg).1
  rw [isRegroupedLindeberg_iff]
  intro ε hε
  have ha3 := eventually_regroupedLindebergRatio_le_mul_simpleAssocLindebergRatio hL2 hdecomp hHa
    hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hLind ε hε)
    (.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (shiftedVar_nonneg X P (p n) n))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)) ?_
  filter_upwards [ha3, hHa.eventually_shiftedVar_pos,
    hHa.eventually_regroupedTotalVar_pos hdecomp.isWindowBlockDecomp.eventually_l_pos]
    with n ha3_n hs_pos hτ_pos
  rw [regroupedLindebergRatio_def, div_pow, sq_movingStdDev, sq_regroupedTotalStdDev] at ha3_n
  have hmul := mul_le_mul_of_nonneg_left ha3_n (div_nonneg hτ_pos.le hs_pos.le)
  have hleft : (regroupedTotalVar X P (p n) (l n) (m n) / shiftedVar X P (p n) (id n)) *
      ((regroupedTotalVar X P (p n) (l n) (m n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
        ∫ ω in {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
          |regroupedBlock X (p n) (l n) j ω|},
          |regroupedBlock X (p n) (l n) j ω| ^ 2 ∂P) =
      (shiftedVar X P (p n) (id n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
        ∫ ω in {ω | ε * regroupedTotalStdDev X P (p n) (l n) (m n) ≤
          |regroupedBlock X (p n) (l n) j ω|},
          |regroupedBlock X (p n) (l n) j ω| ^ 2 ∂P := by
    rw [id_eq] at hs_pos ⊢; field_simp [hτ_pos.ne', hs_pos.ne']
  have hright : (regroupedTotalVar X P (p n) (l n) (m n) / shiftedVar X P (p n) (id n)) *
      (movingVar X P p n / regroupedTotalVar X P (p n) (l n) (m n) *
        simpleAssocLindebergRatio X P p l (ε / (2 * (l n : ℝ))) n) =
      simpleAssocLindebergRatio X P p l (ε / (2 * (l n : ℝ))) n := by
    rw [id_eq, ← movingVar_eq_shiftedVar] at hs_pos ⊢; field_simp [hτ_pos.ne', hs_pos.ne']
  rw [hleft, hright] at hmul
  exact hmul

end UnregroupedCLT

end Papers.arxiv_2108_10906
