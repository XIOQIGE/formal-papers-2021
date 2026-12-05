module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09989.AppendixA
public import Papers.arxiv_2111_09989.LowerBound
public import Papers.arxiv_2111_09989.StoppingRules

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Upper Bounds and Theorem 5.2 (Sufficient Criterion for Asymptotic Optimality)

Formalizes the tail-sum expected stopping time upper-bound machinery, the general asymptotic upper
bounds for `paperStoppingRule` under arbitrary target sampling frequencies, the sharp unified
asymptotic upper bound, and Theorem 5.2 for Aristomenis Tsopelakos and
Georgios Fellouris, *Sequential anomaly detection with sampling constraints* (`arXiv:2111.09989`),
under standard Lean axioms.

## Main declarations

* **Non-asymptotic tail-sum expected stopping time bounds**: `lintegral_stoppingRule_eq_tsum`,
  `lintegral_stoppingRule_le_floor_add_tsum`, `lintegral_stoppingRule_le_of_tail_bound`,
  `lintegral_stoppingRule_lt_top_of_tail_bound`, `toReal_lintegral_stoppingRule_le_of_tail_bound`.
* **General asymptotic upper bounds for `paperStoppingRule`**: `asympUpperBound_eq`,
  `asympUpperBound_interior`, `asympUpperBound_card_eq_zero`, `asympUpperBound_card_eq_l`,
  `asympUpperBound_card_eq_M`, `asympUpperBound_card_eq_u`.
* **Unified sharp upper bound and finiteness**: `asympDenomSharp_pos`,
  `paperStoppingRule_finite_of_summable_sharp`, `paperStoppingRule_asympLe_sharp`.
* **Theorem 5.2 and exact optimal asymptotics**:
  `optimalExpectedTimeENNReal_finite_of_summable`, `optimalExpectedTime_asympEq_of_summable`,
  `theorem_5_2_sharp`, `theorem_5_2_paper`.

## Source correspondence

* `arxiv.tex`: Theorem 5.2 (`\label{theo:AO}`, equation `(40)`
  `\label{c_star}`, lines 621–640) and Appendix D (`\label{app:upper_bound}`, equations `(69)`–
  `(77)`, lines 1851–1985).

## Formalization Notes

* Matching the repaired sharp parameters `(xOptSharp, yOptSharp, cStarSharp)` from
  `OptimizationSharp.lean`, Theorem 5.2 holds unconditionally for `cStarSharp` (`theorem_5_2_sharp`)
  and specializes to the paper's `cStar` under the boundary slope conditions (`theorem_5_2_paper`).
-/

public section

namespace Papers.arxiv_2111_09989

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### Non-asymptotic tail-sum bounds on expected stopping time -/

section TailSumBounds

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma set_lt_eq_compl_le (T : Ω → WithTop ℕ) (n : ℕ) :
    {ω | (n : WithTop ℕ) < T ω} = {ω | T ω ≤ (n : WithTop ℕ)}ᶜ := by
  ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]

private lemma measurableSet_stoppingRule_lt (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) (n : ℕ) :
    MeasurableSet {ω | (n : WithTop ℕ) < T ω} := by
  rw [set_lt_eq_compl_le]
  exact ((samplingFiltration prob S R hR).le n _ (hT.1 n)).compl

/-- Tail-sum identity for the expected value of any valid stopping rule:
`∫⁻ ω, ENat.toENNReal (T ω) ∂μ = ∑' n : ℕ, μ {ω | (n : WithTop ℕ) < T ω}`. -/
theorem lintegral_stoppingRule_eq_tsum (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    (μ : Measure Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂μ = ∑' n : ℕ, μ {ω | (n : WithTop ℕ) < T ω} := by
  have hm := measurableSet_stoppingRule_lt prob S hR hT
  have hpt : ∀ ω, ENat.toENNReal (T ω) =
      ∑' n : ℕ, {ω' | (n : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ≥0∞) ω := fun ω ↦ by
    by_cases h : T ω = ⊤
    · have hind : ∀ n : ℕ, {ω' | (n : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ≥0∞) ω = 1 :=
        fun n ↦ by rw [Set.indicator_of_mem (by simp [h]), Pi.one_apply]
      rw [(congrArg ENat.toENNReal h).trans ENat.toENNReal_top]
      simp_rw [hind]; exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
    · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp h
      have heq : ∑' n : ℕ, {ω' | (n : WithTop ℕ) < T ω'}.indicator (1 : Ω → ℝ≥0∞) ω =
          ∑ n ∈ Finset.range k, (1 : ℝ≥0∞) := by
        rw [tsum_eq_sum (s := Finset.range k)]
        · refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hlt : (n : WithTop ℕ) < T ω := by
            rw [← hk]; exact WithTop.coe_lt_coe.mpr (Finset.mem_range.mp hn)
          rw [Set.indicator_of_mem hlt, Pi.one_apply]
        · intro n hn
          have hnot : ¬ ((n : WithTop ℕ) < T ω) := by
            rw [← hk]; exact mt WithTop.coe_lt_coe.mp (Finset.mem_range.not.mp hn)
          rw [Set.indicator_of_notMem hnot]
      rw [heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
        (congrArg ENat.toENNReal hk.symm).trans (ENat.toENNReal_coe k)]
  simp_rw [funext hpt]
  rw [lintegral_tsum fun n ↦ (measurable_one.indicator (hm n)).aemeasurable]
  congr 1 with n; exact lintegral_indicator_one (hm n)

/-- Split-sum bound (`(70)`, `(74)`, `(77)`): for any stopping rule `T`, probability measure `μ`,
and real cutoff `L ≥ 0`,
`E[T] ≤ ⌊L⌋₊ + 1 + ∑' n, μ {n + ⌊L⌋₊ + 1 < T}`. -/
theorem lintegral_stoppingRule_le_floor_add_tsum (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) {L : ℝ} (_hL : 0 ≤ L) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂μ ≤
      ENNReal.ofReal ((⌊L⌋₊ : ℝ) + 1) +
        ∑' n : ℕ, μ {ω | ((n + ⌊L⌋₊ + 1 : ℕ) : WithTop ℕ) < T ω} := by
  let N : ℕ := ⌊L⌋₊ + 1
  rw [lintegral_stoppingRule_eq_tsum prob S μ hR hT,
    ← Summable.sum_add_tsum_nat_add' (f := fun n : ℕ ↦ μ {ω | (n : WithTop ℕ) < T ω}) (k := N)
      CompleteLattice.summable]
  have hhead : ∑ k ∈ Finset.range N, μ {ω | (k : WithTop ℕ) < T ω} ≤
      ENNReal.ofReal ((⌊L⌋₊ : ℝ) + 1) := by
    calc ∑ k ∈ Finset.range N, μ {ω | (k : WithTop ℕ) < T ω}
        ≤ ∑ _k ∈ Finset.range N, (1 : ℝ≥0∞) :=
          Finset.sum_le_sum fun k _ ↦ prob_le_one
      _ = (N : ℝ≥0∞) := by simp
      _ = ENNReal.ofReal ((⌊L⌋₊ : ℝ) + 1) := by
          simp only [N, Nat.cast_add, Nat.cast_one]
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one]
  have htail : ∑' n : ℕ, μ {ω | ((n + N : ℕ) : WithTop ℕ) < T ω} =
      ∑' n : ℕ, μ {ω | ((n + ⌊L⌋₊ + 1 : ℕ) : WithTop ℕ) < T ω} := rfl
  rw [htail]; exact add_le_add hhead le_rfl

/-- Non-asymptotic `ℝ≥0∞` expected stopping time bound from a summable tail bound above `L ≥ 0`. -/
theorem lintegral_stoppingRule_le_of_tail_bound (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) {L : ℝ} (hL : 0 ≤ L)
    {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_sum : Summable g)
    (htail : ∀ n : ℕ, 1 ≤ n → L < (n : ℝ) → μ.real {ω | (n : WithTop ℕ) < T ω} ≤ g n) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂μ ≤ ENNReal.ofReal (L + 1 + ∑' n : ℕ, g n) := by
  have hsplit := lintegral_stoppingRule_le_floor_add_tsum prob S μ hR hT hL
  have hhead : ENNReal.ofReal ((⌊L⌋₊ : ℝ) + 1) ≤ ENNReal.ofReal (L + 1) :=
    ENNReal.ofReal_le_ofReal (by linarith [Nat.floor_le hL])
  have hterm : ∀ n : ℕ,
      μ {ω | ((n + ⌊L⌋₊ + 1 : ℕ) : WithTop ℕ) < T ω} ≤ ENNReal.ofReal (g (n + ⌊L⌋₊ + 1)) := by
    intro n
    have h1 : 1 ≤ n + ⌊L⌋₊ + 1 := Nat.le_add_left 1 _
    have hgt : L < ((n + ⌊L⌋₊ + 1 : ℕ) : ℝ) := by
      have hfl := Nat.lt_floor_add_one L
      push_cast; linarith
    calc μ {ω | ((n + ⌊L⌋₊ + 1 : ℕ) : WithTop ℕ) < T ω}
        = ENNReal.ofReal (μ.real {ω | ((n + ⌊L⌋₊ + 1 : ℕ) : WithTop ℕ) < T ω}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ENNReal.ofReal (g (n + ⌊L⌋₊ + 1)) := ENNReal.ofReal_le_ofReal (htail _ h1 hgt)
  have hshift : ∑' n : ℕ, ENNReal.ofReal (g (n + ⌊L⌋₊ + 1)) ≤
      ∑' n : ℕ, ENNReal.ofReal (g n) := by
    have heq := Summable.sum_add_tsum_nat_add' (f := fun k : ℕ ↦ ENNReal.ofReal (g k))
      (k := ⌊L⌋₊ + 1) CompleteLattice.summable
    have hre : (∑' n : ℕ, ENNReal.ofReal (g (n + ⌊L⌋₊ + 1))) =
        ∑' n : ℕ, ENNReal.ofReal (g (n + (⌊L⌋₊ + 1))) := rfl
    rw [hre, ← heq]; exact le_add_self
  calc ∫⁻ ω, ENat.toENNReal (T ω) ∂μ
      ≤ ENNReal.ofReal ((⌊L⌋₊ : ℝ) + 1) +
          ∑' n : ℕ, μ {ω | ((n + ⌊L⌋₊ + 1 : ℕ) : WithTop ℕ) < T ω} := hsplit
    _ ≤ ENNReal.ofReal (L + 1) + ∑' n : ℕ, ENNReal.ofReal (g (n + ⌊L⌋₊ + 1)) :=
        add_le_add hhead (tsum_le_tsum hterm)
    _ ≤ ENNReal.ofReal (L + 1) + ∑' n : ℕ, ENNReal.ofReal (g n) := add_le_add le_rfl hshift
    _ = ENNReal.ofReal (L + 1) + ENNReal.ofReal (∑' n : ℕ, g n) := by
        rw [ENNReal.ofReal_tsum_of_nonneg hg_nn hg_sum]
    _ = ENNReal.ofReal (L + 1 + ∑' n : ℕ, g n) :=
        (ENNReal.ofReal_add (by linarith) (tsum_nonneg hg_nn)).symm

/-- Finiteness of expected stopping time from a summable tail bound above `L ≥ 0`. -/
theorem lintegral_stoppingRule_lt_top_of_tail_bound (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) {L : ℝ} (hL : 0 ≤ L)
    {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_sum : Summable g)
    (htail : ∀ n : ℕ, 1 ≤ n → L < (n : ℝ) → μ.real {ω | (n : WithTop ℕ) < T ω} ≤ g n) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂μ < ⊤ :=
  (lintegral_stoppingRule_le_of_tail_bound prob S μ hR hT hL hg_nn hg_sum htail).trans_lt
    ENNReal.ofReal_lt_top

/-- Non-asymptotic real-valued expected stopping time bound from a summable tail bound above
`L ≥ 0`. -/
theorem toReal_lintegral_stoppingRule_le_of_tail_bound (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {T : Ω → WithTop ℕ} (hT : IsStoppingRule prob S R hR T) {L : ℝ} (hL : 0 ≤ L)
    {g : ℕ → ℝ} (hg_nn : ∀ n, 0 ≤ g n) (hg_sum : Summable g)
    (htail : ∀ n : ℕ, 1 ≤ n → L < (n : ℝ) → μ.real {ω | (n : WithTop ℕ) < T ω} ≤ g n) :
    (∫⁻ ω, ENat.toENNReal (T ω) ∂μ).toReal ≤ L + 1 + ∑' n : ℕ, g n := by
  have hle := lintegral_stoppingRule_le_of_tail_bound prob S μ hR hT hL hg_nn hg_sum htail
  have hts : 0 ≤ ∑' n : ℕ, g n := tsum_nonneg hg_nn
  have hnn : 0 ≤ L + 1 + ∑' n : ℕ, g n := by linarith
  simpa [ENNReal.toReal_ofReal hnn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end TailSumBounds

/-! ### Asymptotic upper-bound helpers and tail series -/

section UpperBoundHelpers

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma eventually_Ioo_pairs :
    ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.1 ∈ Set.Ioo (0 : ℝ) 1 ∧ p.2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have h1 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.1 ∈ Set.Ioo (0 : ℝ) 1 :=
    tendsto_fst (Ioo_mem_nhdsGT zero_lt_one)
  have h2 : ∀ᶠ p : ℝ × ℝ in arbitraryAsympFilter, p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
    tendsto_snd (Ioo_mem_nhdsGT zero_lt_one)
  exact h1.and h2

private lemma tendsto_abs_log_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ |Real.log x|) (𝓝[>] (0 : ℝ)) atTop := by
  refine (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  exact (abs_of_neg (Real.log_neg hx.1 hx.2)).symm

private lemma tendsto_abs_log_fst_atTop :
    Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.1|) arbitraryAsympFilter atTop :=
  tendsto_abs_log_nhdsGT_zero.comp tendsto_fst

private lemma tendsto_abs_log_snd_atTop :
    Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.2|) arbitraryAsympFilter atTop :=
  tendsto_abs_log_nhdsGT_zero.comp tendsto_snd

private lemma tendsto_abs_log_min_atTop :
    Tendsto (fun p : ℝ × ℝ ↦ |Real.log (min p.1 p.2)|) arbitraryAsympFilter atTop := by
  refine tendsto_atTop_mono' arbitraryAsympFilter ?_ tendsto_abs_log_fst_atTop
  filter_upwards [eventually_Ioo_pairs] with p ⟨hp1, hp2⟩
  have hm0 : 0 < min p.1 p.2 := lt_min hp1.1 hp2.1
  have hm1 : min p.1 p.2 < 1 := (min_le_left _ _).trans_lt hp1.2
  rw [abs_of_neg (Real.log_neg hp1.1 hp1.2), abs_of_neg (Real.log_neg hm0 hm1)]
  exact neg_le_neg (Real.log_le_log hm0 (min_le_left _ _))

private lemma asympLe_of_forall_Ioo_le_div_add_const {E B : ℝ × ℝ → ℝ} {F : Filter (ℝ × ℝ)}
    (hB : Tendsto B F atTop)
    (h : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ᶠ p in F, E p ≤ B p / (1 - δ) + C) :
    AsympLe E B F := by
  intro ε hε
  let δ : ℝ := ε / (2 + ε)
  have hδ : δ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  obtain ⟨C, hC⟩ := h δ hδ
  have hdiv : ∀ x : ℝ, x / (1 - δ) = (1 + ε / 2) * x := fun x ↦ by
    have hne : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ.2.ne'
    have h2ε : (2 + ε) ≠ 0 := by linarith
    dsimp only [δ]; field_simp [hne, h2ε]; ring
  filter_upwards [hC, hB.eventually_ge_atTop (2 * C / ε)] with p hp hBp
  have hCB : C ≤ (ε / 2) * B p := by
    have := mul_le_mul_of_nonneg_left hBp (by positivity : 0 ≤ ε / 2)
    have hsimp : ε / 2 * (2 * C / ε) = C := by field_simp [hε.ne']
    linarith
  calc E p ≤ B p / (1 - δ) + C := hp
    _ = (1 + ε / 2) * B p + C := by rw [hdiv]
    _ ≤ (1 + ε / 2) * B p + (ε / 2) * B p := add_le_add le_rfl hCB
    _ = (1 + ε) * B p := by ring

private lemma measureReal_biUnion_finset_le_sum {ι : Type*} {μ : Measure Ω} [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → Set Ω) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)

private lemma summable_sampleFreq_lt_mul (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} {A : Finset (Fin prob.M)} {i : Fin prob.M}
    {c α : ℝ} (hc : 0 ≤ c) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : 0 < c → ∀ ρ ∈ Set.Ioo (0 : ℝ) c,
      Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < α * c}) := by
  rcases hc.eq_or_lt with rfl | hcpos
  · have hemp : ∀ n, {ω | sampleFreq R i n ω < α * 0} = ∅ := fun n ↦ by
      ext ω; simp only [mul_zero, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact sampleFreq_nonneg R i n ω
    simp_rw [hemp, measureReal_empty]
    exact summable_zero
  · exact hsum hcpos (α * c) ⟨mul_pos hα.1 hcpos, mul_lt_of_lt_one_left hcpos hα.2⟩

private lemma exists_anom_tail_bound (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hAne : A.Nonempty)
    {x y δ : ℝ} (hx : 0 < x) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ Summable g ∧
      ∀ b : ℝ, ∀ n : ℕ, 1 ≤ n →
        b / ((1 - δ) * (x * minAnomKL prob.anomKL A)) < (n : ℝ) →
        (S.meas A).real {ω | ∃ i ∈ A, localLLR prob S R i n ω < b} ≤ g n := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hα : 1 - δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  let D : ℝ := x * minAnomKL prob.anomKL A
  have hD : 0 < D := mul_pos hx hIa
  refine ⟨fun n ↦ ∑ i ∈ A, (S.meas A).real
      {ω | localLLR prob S R i n ω / (n : ℝ) < (1 - δ) * D},
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg, ?_, ?_⟩
  · refine summable_sum fun i hi ↦ ?_
    let ci := liftSampling prob.anomKL prob.nullKL A x y i
    have hci_nn : 0 ≤ ci := by
      dsimp only [ci]; rw [liftSampling_of_mem _ _ hi]
      exact div_nonneg (mul_nonneg hx.le hIa.le) (prob.anomKL_pos i).le
    have hci_mul : ci * prob.anomKL i = D := by
      dsimp only [ci, D]; rw [liftSampling_of_mem _ _ hi, div_mul_cancel₀ _ (prob.anomKL_pos i).ne']
    have hs_i := summable_sampleFreq_lt_mul prob S (i := i) hci_nn hα (hsum i)
    have hA2 := lemma_A2_i prob S hR hA hi ((1 - δ / 2) * ci)
      (mul_pos (half_pos hδ.1) hD) hs_i
    have heq : (1 - δ / 2) * ci * prob.anomKL i - (δ / 2) * D = (1 - δ) * D := by
      rw [mul_assoc, hci_mul]; ring
    simpa only [heq] using hA2
  · intro b n hn hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hb_lt : b < (n : ℝ) * ((1 - δ) * D) := by
      have := (div_lt_iff₀ (mul_pos h1δ hD)).mp hgt
      linarith
    have hsub : {ω | ∃ i ∈ A, localLLR prob S R i n ω < b} ⊆
        ⋃ i ∈ A, {ω | localLLR prob S R i n ω / (n : ℝ) < (1 - δ) * D} := by
      rintro ω ⟨i, hi, hlt⟩
      refine Set.mem_biUnion hi ?_
      rw [Set.mem_ofPred_eq, div_lt_iff₀ hn_pos]
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le_sum A _)

private lemma exists_null_tail_bound (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hAc : Aᶜ.Nonempty)
    {x y δ : ℝ} (hy : 0 < y) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ Summable g ∧
      ∀ a : ℝ, ∀ n : ℕ, 1 ≤ n →
        a / ((1 - δ) * (y * minNullKL prob.nullKL A)) < (n : ℝ) →
        (S.meas A).real {ω | ∃ j ∉ A, -a < localLLR prob S R j n ω} ≤ g n := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hα : 1 - δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  let D : ℝ := y * minNullKL prob.nullKL A
  have hD : 0 < D := mul_pos hy hJa
  refine ⟨fun n ↦ ∑ j ∈ Aᶜ, (S.meas A).real
      {ω | -((1 - δ) * D) < localLLR prob S R j n ω / (n : ℝ)},
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg, ?_, ?_⟩
  · refine summable_sum fun j hj ↦ ?_
    have hj' : j ∉ A := Finset.mem_compl.mp hj
    let cj := liftSampling prob.anomKL prob.nullKL A x y j
    have hcj_nn : 0 ≤ cj := by
      dsimp only [cj]; rw [liftSampling_of_notMem _ _ hj']
      exact div_nonneg (mul_nonneg hy.le hJa.le) (prob.nullKL_pos j).le
    have hcj_mul : cj * prob.nullKL j = D := by
      dsimp only [cj, D]
      rw [liftSampling_of_notMem _ _ hj', div_mul_cancel₀ _ (prob.nullKL_pos j).ne']
    have hs_j := summable_sampleFreq_lt_mul prob S (i := j) hcj_nn hα (hsum j)
    have hA2 := lemma_A2_ii prob S hR hA hj' ((1 - δ / 2) * cj)
      (mul_pos (half_pos hδ.1) hD) hs_j
    have heq : -((1 - δ / 2) * cj * prob.nullKL j) + (δ / 2) * D = -((1 - δ) * D) := by
      rw [mul_assoc, hcj_mul]; ring
    simpa only [heq] using hA2
  · intro a n hn hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have ha_lt : a < (n : ℝ) * ((1 - δ) * D) := by
      have := (div_lt_iff₀ (mul_pos h1δ hD)).mp hgt
      linarith
    have hsub : {ω | ∃ j ∉ A, -a < localLLR prob S R j n ω} ⊆
        ⋃ j ∈ Aᶜ, {ω | -((1 - δ) * D) < localLLR prob S R j n ω / (n : ℝ)} := by
      rintro ω ⟨j, hj, hlt⟩
      refine Set.mem_biUnion (Finset.mem_compl.mpr hj) ?_
      rw [Set.mem_ofPred_eq, lt_div_iff₀ hn_pos]
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      (measureReal_biUnion_finset_le_sum Aᶜ _)

private lemma exists_pair_tail_bound (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) (hAne : A.Nonempty)
    (hAc : Aᶜ.Nonempty) {x y δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x ∨ 0 < y)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ Summable g ∧
      ∀ c : ℝ, ∀ n : ℕ, 1 ≤ n →
        c / ((1 - δ) * (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A)) < (n : ℝ) →
        (S.meas A).real {ω | ∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < c} ≤ g n := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
  have hα : 1 - δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  let D : ℝ := x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A
  have hD : 0 < D := by
    rcases hxy with hx0 | hy0
    · exact add_pos_of_pos_of_nonneg (mul_pos hx0 hIa) (mul_nonneg hy hJa.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx hIa.le) (mul_pos hy0 hJa)
  refine ⟨fun n ↦ ∑ i ∈ A, ∑ j ∈ Aᶜ, (S.meas A).real
      {ω | pairLLR prob S R i j n ω / (n : ℝ) < (1 - δ) * D},
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg, ?_, ?_⟩
  · refine summable_sum fun i hi ↦ summable_sum fun j hj ↦ ?_
    have hj' : j ∉ A := Finset.mem_compl.mp hj
    let ci := liftSampling prob.anomKL prob.nullKL A x y i
    let cj := liftSampling prob.anomKL prob.nullKL A x y j
    have hci_nn : 0 ≤ ci := by
      dsimp only [ci]; rw [liftSampling_of_mem _ _ hi]
      exact div_nonneg (mul_nonneg hx hIa.le) (prob.anomKL_pos i).le
    have hcj_nn : 0 ≤ cj := by
      dsimp only [cj]; rw [liftSampling_of_notMem _ _ hj']
      exact div_nonneg (mul_nonneg hy hJa.le) (prob.nullKL_pos j).le
    have hci_mul : ci * prob.anomKL i = x * minAnomKL prob.anomKL A := by
      dsimp only [ci]; rw [liftSampling_of_mem _ _ hi, div_mul_cancel₀ _ (prob.anomKL_pos i).ne']
    have hcj_mul : cj * prob.nullKL j = y * minNullKL prob.nullKL A := by
      dsimp only [cj]
      rw [liftSampling_of_notMem _ _ hj', div_mul_cancel₀ _ (prob.nullKL_pos j).ne']
    have hs_i := summable_sampleFreq_lt_mul prob S (i := i) hci_nn hα (hsum i)
    have hs_j := summable_sampleFreq_lt_mul prob S (i := j) hcj_nn hα (hsum j)
    have hA2 := lemma_A2_iii prob S hR hA hi hj' ((1 - δ / 2) * ci) ((1 - δ / 2) * cj)
      (mul_pos (half_pos hδ.1) hD) hs_i hs_j
    have heq : (1 - δ / 2) * ci * prob.anomKL i + (1 - δ / 2) * cj * prob.nullKL j -
        (δ / 2) * D = (1 - δ) * D := by
      rw [mul_assoc, hci_mul, mul_assoc, hcj_mul]; dsimp only [D]; ring
    simpa only [heq] using hA2
  · intro c n hn hgt
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hc_lt : c < (n : ℝ) * ((1 - δ) * D) := by
      have := (div_lt_iff₀ (mul_pos h1δ hD)).mp hgt
      linarith
    have hsub : {ω | ∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < c} ⊆
        ⋃ i ∈ A, ⋃ j ∈ Aᶜ, {ω | pairLLR prob S R i j n ω / (n : ℝ) < (1 - δ) * D} := by
      rintro ω ⟨i, hi, j, hj, hlt⟩
      refine Set.mem_biUnion hi (Set.mem_biUnion (Finset.mem_compl.mpr hj) ?_)
      rw [Set.mem_ofPred_eq, div_lt_iff₀ hn_pos]
      linarith
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le_sum A _).trans
        (Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le_sum Aᶜ _))

private lemma finite_and_asympLe_of_single_tail (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {T : ℝ × ℝ → Ω → WithTop ℕ} (hT : ∀ p, IsStoppingRule prob S R hR (T p))
    {num : ℝ × ℝ → ℝ} (hnum : Tendsto num arbitraryAsympFilter atTop)
    {Kconst D : ℝ} (hD : 0 < D)
    (hτ_nn : ∀ᶠ p in arbitraryAsympFilter, 0 ≤ num p + Kconst)
    (hbound : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ Summable g ∧
      ∀ᶠ p in arbitraryAsympFilter, ∀ n : ℕ, 1 ≤ n →
        (num p + Kconst) / ((1 - δ) * D) < (n : ℝ) →
        (S.meas A).real {ω | (n : WithTop ℕ) < T p ω} ≤ g n) :
    (∀ᶠ p in arbitraryAsympFilter, ∫⁻ ω, ENat.toENNReal (T p ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (T p ω) ∂(S.meas A)).toReal)
        (fun p ↦ num p / D) arbitraryAsympFilter := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  refine ⟨?_, asympLe_of_forall_Ioo_le_div_add_const (hnum.atTop_div_const hD) ?_⟩
  · obtain ⟨g, hg_nn, hg_sum, htail⟩ := hbound (1 / 2) ⟨by norm_num, by norm_num⟩
    filter_upwards [hτ_nn, htail] with p hp_nn hp_tail
    exact lintegral_stoppingRule_lt_top_of_tail_bound prob S (S.meas A) hR (hT p)
      (div_nonneg hp_nn (mul_pos (by norm_num) hD).le) hg_nn hg_sum hp_tail
  · intro δ hδ
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
    obtain ⟨g, hg_nn, hg_sum, htail⟩ := hbound δ hδ
    refine ⟨Kconst / ((1 - δ) * D) + 1 + ∑' n : ℕ, g n, ?_⟩
    filter_upwards [hτ_nn, htail] with p hp_nn hp_tail
    have hle := toReal_lintegral_stoppingRule_le_of_tail_bound prob S (S.meas A) hR (hT p)
      (div_nonneg hp_nn (mul_pos h1δ hD).le) hg_nn hg_sum hp_tail
    have halg : (num p + Kconst) / ((1 - δ) * D) =
        (num p / D) / (1 - δ) + Kconst / ((1 - δ) * D) := by
      field_simp [h1δ.ne', hD.ne']
    linarith

private lemma finite_and_asympLe_of_two_tails (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    {T : ℝ × ℝ → Ω → WithTop ℕ} (hT : ∀ p, IsStoppingRule prob S R hR (T p))
    {num₁ num₂ : ℝ × ℝ → ℝ} (hnum₁ : Tendsto num₁ arbitraryAsympFilter atTop)
    {K₁ K₂ D₁ D₂ : ℝ} (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hτ₁_nn : ∀ᶠ p in arbitraryAsympFilter, 0 ≤ num₁ p + K₁)
    (hbound : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, ∃ g : ℕ → ℝ, (∀ n, 0 ≤ g n) ∧ Summable g ∧
      ∀ᶠ p in arbitraryAsympFilter, ∀ n : ℕ, 1 ≤ n →
        max ((num₁ p + K₁) / ((1 - δ) * D₁)) ((num₂ p + K₂) / ((1 - δ) * D₂)) < (n : ℝ) →
        (S.meas A).real {ω | (n : WithTop ℕ) < T p ω} ≤ g n) :
    (∀ᶠ p in arbitraryAsympFilter, ∫⁻ ω, ENat.toENNReal (T p ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (T p ω) ∂(S.meas A)).toReal)
        (fun p ↦ max (num₁ p / D₁) (num₂ p / D₂)) arbitraryAsympFilter := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hB : Tendsto (fun p ↦ max (num₁ p / D₁) (num₂ p / D₂)) arbitraryAsympFilter atTop :=
    tendsto_atTop_mono (fun p ↦ le_max_left _ _) (hnum₁.atTop_div_const hD₁)
  refine ⟨?_, asympLe_of_forall_Ioo_le_div_add_const hB ?_⟩
  · obtain ⟨g, hg_nn, hg_sum, htail⟩ := hbound (1 / 2) ⟨by norm_num, by norm_num⟩
    filter_upwards [hτ₁_nn, htail] with p hp_nn hp_tail
    exact lintegral_stoppingRule_lt_top_of_tail_bound prob S (S.meas A) hR (hT p)
      (le_trans (div_nonneg hp_nn (mul_pos (by norm_num) hD₁).le) (le_max_left _ _))
      hg_nn hg_sum hp_tail
  · intro δ hδ
    have h1δ : 0 < 1 - δ := sub_pos.mpr hδ.2
    obtain ⟨g, hg_nn, hg_sum, htail⟩ := hbound δ hδ
    let Ck : ℝ := max (K₁ / ((1 - δ) * D₁)) (K₂ / ((1 - δ) * D₂))
    refine ⟨Ck + 1 + ∑' n : ℕ, g n, ?_⟩
    filter_upwards [hτ₁_nn, htail] with p hp_nn hp_tail
    have hle := toReal_lintegral_stoppingRule_le_of_tail_bound prob S (S.meas A) hR (hT p)
      (le_trans (div_nonneg hp_nn (mul_pos h1δ hD₁).le) (le_max_left _ _)) hg_nn hg_sum hp_tail
    have h1 : (num₁ p + K₁) / ((1 - δ) * D₁) ≤
        max (num₁ p / D₁) (num₂ p / D₂) / (1 - δ) + Ck := by
      have ha : (num₁ p + K₁) / ((1 - δ) * D₁) =
          (num₁ p / D₁) / (1 - δ) + K₁ / ((1 - δ) * D₁) := by field_simp [h1δ.ne', hD₁.ne']
      rw [ha]
      exact add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) h1δ.le) (le_max_left _ _)
    have h2 : (num₂ p + K₂) / ((1 - δ) * D₂) ≤
        max (num₁ p / D₁) (num₂ p / D₂) / (1 - δ) + Ck := by
      have ha : (num₂ p + K₂) / ((1 - δ) * D₂) =
          (num₂ p / D₂) / (1 - δ) + K₂ / ((1 - δ) * D₂) := by field_simp [h1δ.ne', hD₂.ne']
      rw [ha]
      exact add_le_add (div_le_div_of_nonneg_right (le_max_right _ _) h1δ.le) (le_max_right _ _)
    linarith [max_le h1 h2]

end UpperBoundHelpers

/-! ### General asymptotic upper bounds for `paperStoppingRule` (Appendix D) -/

section GeneralUpperBounds

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

private lemma card_compl_add_eq' {M : ℕ} (A : Finset (Fin M)) : A.card + Aᶜ.card = M := by
  rw [Finset.card_compl, Fintype.card_fin,
    Nat.add_sub_cancel' (by simpa using Finset.card_le_univ A)]

/-- **Appendix D (`l = u`, equation `(68)`)**: for arbitrary target frequencies `(x, y)` with
`x, y ≥ 0` and `0 < x ∨ 0 < y`, if empirical sampling-frequency deficits below `liftSampling x y`
are summable, then `E_A[T^R]` is eventually finite and satisfies
`E_A[T^R] ≲ |log(min α β)| / (x I_A^* + y J_A^*)` along `arbitraryAsympFilter`. -/
theorem asympUpperBound_eq (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R) (hlu : prob.l = prob.u)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x ∨ 0 < y)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    (∀ᶠ p in arbitraryAsympFilter,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
          ∂(S.meas A)).toReal)
        (fun p ↦ |Real.log (min p.1 p.2)| /
          (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A))
        arbitraryAsympFilter := by
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  obtain ⟨hl0, hlM⟩ := prob.hl_eq hlu
  have hc := card_compl_add_eq' A
  have hAne : A.Nonempty := Finset.card_pos.mp (by have := hA.1; omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := hA.2; omega)
  have hIa := minAnomKL_pos hAne prob.anomKL_pos
  have hJa := minNullKL_pos hAc prob.nullKL_pos
  have hD : 0 < x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A := by
    rcases hxy with hx0 | hy0
    · exact add_pos_of_pos_of_nonneg (mul_pos hx0 hIa) (mul_nonneg hy hJa.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx hIa.le) (mul_pos hy0 hJa)
  refine finite_and_asympLe_of_single_tail prob S hR hA
    (fun p ↦ isStoppingRule_paperStoppingRule prob S hR p.1 p.2) tendsto_abs_log_min_atTop
    (Kconst := Real.log ((prob.l : ℝ) * (prob.M - prob.l : ℝ))) hD ?_ ?_
  · filter_upwards [eventually_Ioo_pairs] with p ⟨hp1, hp2⟩
    simpa [gapThreshold_def] using
      (gapThreshold_pos hl0 hlM hp1.1 hp2.1 ((min_le_left _ _).trans_lt hp1.2)).le
  · intro δ hδ
    obtain ⟨g, hg_nn, hg_sum, htail⟩ := exists_pair_tail_bound prob S hR hA hAne hAc hx hy hxy
      hδ hsum
    refine ⟨g, hg_nn, hg_sum, Eventually.of_forall fun p n hn hgt ↦ ?_⟩
    have hsub : {ω | (n : WithTop ℕ) < paperStoppingRule prob S R p.1 p.2 ω} ⊆
        {ω | ∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < gapThreshold prob.M prob.l p.1 p.2} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, paperStoppingRule_of_eq prob S R hlu] at hω
      exact gapStoppingRule_gt_imp_exists_pairLLR_lt prob S R hn hω hlu hA
    exact (measureReal_mono hsub).trans (htail _ n hn (by simpa [gapThreshold_def] using hgt))

/-- **Appendix D (`l < |A| < u`)**: for `x > 0, y > 0`, if empirical sampling-frequency deficits
below `liftSampling x y` are summable, then `E_A[T^R]` is eventually finite and satisfies
`E_A[T^R] ≲ max (|log β| / (y J_A^*)) (|log α| / (x I_A^*))` along `arbitraryAsympFilter`. -/
theorem asympUpperBound_interior (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hlA : prob.l < A.card) (hAu : A.card < prob.u)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    (∀ᶠ p in arbitraryAsympFilter,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
          ∂(S.meas A)).toReal)
        (fun p ↦ max (|Real.log p.2| / (y * minNullKL prob.nullKL A))
          (|Real.log p.1| / (x * minAnomKL prob.anomKL A)))
        arbitraryAsympFilter := by
  have hlu : prob.l < prob.u := hlA.trans hAu
  have hA : A ∈ prob.admissibleSets := ⟨hlA.le, hAu.le⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hc := card_compl_add_eq' A
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
  have hD₁ : 0 < y * minNullKL prob.nullKL A := mul_pos hy (minNullKL_pos hAc prob.nullKL_pos)
  have hD₂ : 0 < x * minAnomKL prob.anomKL A := mul_pos hx (minAnomKL_pos hAne prob.anomKL_pos)
  refine finite_and_asympLe_of_two_tails prob S hR hA
    (fun p ↦ isStoppingRule_paperStoppingRule prob S hR p.1 p.2) tendsto_abs_log_snd_atTop
    (K₁ := Real.log (prob.M : ℝ)) (K₂ := Real.log (prob.M : ℝ)) hD₁ hD₂ ?_ ?_
  · filter_upwards [eventually_Ioo_pairs] with p ⟨_, hp2⟩
    simpa [giThresholdA_def] using (giThresholdA_pos prob.pos_M hp2.1 hp2.2).le
  · intro δ hδ
    obtain ⟨g₁, hg₁_nn, hg₁_sum, htail₁⟩ := exists_null_tail_bound prob S hR hA hAc hy hδ hsum
    obtain ⟨g₂, hg₂_nn, hg₂_sum, htail₂⟩ := exists_anom_tail_bound prob S hR hA hAne hx hδ hsum
    refine ⟨fun n ↦ g₂ n + g₁ n, fun n ↦ add_nonneg (hg₂_nn n) (hg₁_nn n), hg₂_sum.add hg₁_sum, ?_⟩
    filter_upwards [eventually_Ioo_pairs] with p ⟨hp1, hp2⟩ n hn hgt
    have ha := giThresholdA_pos prob.pos_M hp2.1 hp2.2
    have hb := giThresholdB_pos prob.pos_M hp1.1 hp1.2
    have hsub : {ω | (n : WithTop ℕ) < paperStoppingRule prob S R p.1 p.2 ω} ⊆
        {ω | ∃ i ∈ A, localLLR prob S R i n ω < giThresholdB prob.M p.1} ∪
        {ω | ∃ j ∉ A, -giThresholdA prob.M p.2 < localLLR prob S R j n ω} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, paperStoppingRule_of_lt prob S R hlu] at hω
      exact giStoppingRule_gt_imp_of_lt_lt prob S R ha hb hn hω hlA hAu
    have h1 : giThresholdA prob.M p.2 / ((1 - δ) * (y * minNullKL prob.nullKL A)) < (n : ℝ) := by
      rw [giThresholdA_def]; exact lt_of_le_of_lt (le_max_left _ _) hgt
    have h2 : giThresholdB prob.M p.1 / ((1 - δ) * (x * minAnomKL prob.anomKL A)) < (n : ℝ) := by
      rw [giThresholdB_def]; exact lt_of_le_of_lt (le_max_right _ _) hgt
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add (htail₂ _ n hn h2) (htail₁ _ n hn h1))

/-- **Appendix D (`|A| = l = 0 < u`)**: for `y > 0`, if empirical sampling-frequency deficits below
`liftSampling x y` are summable, then `E_A[T^R]` is eventually finite and satisfies
`E_A[T^R] ≲ |log β| / (y J_A^*)` along `arbitraryAsympFilter`. -/
theorem asympUpperBound_card_eq_zero (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (hlu : prob.l < prob.u) (hl0 : prob.l = 0) {A : Finset (Fin prob.M)} (hcard : A.card = 0)
    {x y : ℝ} (hy : 0 < y)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    (∀ᶠ p in arbitraryAsympFilter,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
          ∂(S.meas A)).toReal)
        (fun p ↦ |Real.log p.2| / (y * minNullKL prob.nullKL A))
        arbitraryAsympFilter := by
  have hA : A ∈ prob.admissibleSets := ⟨by omega, by omega⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hc := card_compl_add_eq' A
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.pos_M; omega)
  have hD : 0 < y * minNullKL prob.nullKL A := mul_pos hy (minNullKL_pos hAc prob.nullKL_pos)
  refine finite_and_asympLe_of_single_tail prob S hR hA
    (fun p ↦ isStoppingRule_paperStoppingRule prob S hR p.1 p.2) tendsto_abs_log_snd_atTop
    (Kconst := Real.log (prob.M : ℝ)) hD ?_ ?_
  · filter_upwards [eventually_Ioo_pairs] with p ⟨_, hp2⟩
    simpa [giThresholdA_def] using (giThresholdA_pos prob.pos_M hp2.1 hp2.2).le
  · intro δ hδ
    obtain ⟨g, hg_nn, hg_sum, htail⟩ := exists_null_tail_bound prob S hR hA hAc hy hδ hsum
    refine ⟨g, hg_nn, hg_sum, Eventually.of_forall fun p n hn hgt ↦ ?_⟩
    have hsub : {ω | (n : WithTop ℕ) < paperStoppingRule prob S R p.1 p.2 ω} ⊆
        {ω | ∃ j ∉ A, -giThresholdA prob.M p.2 < localLLR prob S R j n ω} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, paperStoppingRule_of_lt prob S R hlu] at hω
      exact giStoppingRule_gt_imp_of_card_eq_zero prob S R hn hω hl0 hcard
    exact (measureReal_mono hsub).trans (htail _ n hn (by simpa [giThresholdA_def] using hgt))

/-- **Appendix D (`0 < |A| = l < u`, equation `(73)`)**: for `x ≥ 0, y > 0`, if empirical
sampling-frequency deficits below `liftSampling x y` are summable, then `E_A[T^R]` is eventually
finite and satisfies `E_A[T^R] ≲ max (|log β| / (y J_A^*)) (|log α| / (x I_A^* + y J_A^*))`
along `arbitraryAsympFilter`. -/
theorem asympUpperBound_card_eq_l (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (hlu : prob.l < prob.u) (hl0 : 0 < prob.l) {A : Finset (Fin prob.M)} (hAl : A.card = prob.l)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    (∀ᶠ p in arbitraryAsympFilter,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
          ∂(S.meas A)).toReal)
        (fun p ↦ max (|Real.log p.2| / (y * minNullKL prob.nullKL A))
          (|Real.log p.1| / (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A)))
        arbitraryAsympFilter := by
  have hA : A ∈ prob.admissibleSets := ⟨hAl.ge, hAl ▸ hlu.le⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hc := card_compl_add_eq' A
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
  have hD₁ : 0 < y * minNullKL prob.nullKL A := mul_pos hy (minNullKL_pos hAc prob.nullKL_pos)
  have hD₂ : 0 < x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A :=
    add_pos_of_nonneg_of_pos (mul_nonneg hx (minAnomKL_pos hAne prob.anomKL_pos).le) hD₁
  refine finite_and_asympLe_of_two_tails prob S hR hA
    (fun p ↦ isStoppingRule_paperStoppingRule prob S hR p.1 p.2) tendsto_abs_log_snd_atTop
    (K₁ := Real.log (prob.M : ℝ))
    (K₂ := Real.log (((prob.M - prob.l : ℕ) : ℝ) * (prob.M : ℝ))) hD₁ hD₂ ?_ ?_
  · filter_upwards [eventually_Ioo_pairs] with p ⟨_, hp2⟩
    simpa [giThresholdA_def] using (giThresholdA_pos prob.pos_M hp2.1 hp2.2).le
  · intro δ hδ
    obtain ⟨g₁, hg₁_nn, hg₁_sum, htail₁⟩ := exists_null_tail_bound prob S hR hA hAc hy hδ hsum
    obtain ⟨g₂, hg₂_nn, hg₂_sum, htail₂⟩ := exists_pair_tail_bound prob S hR hA hAne hAc hx hy.le
      (Or.inr hy) hδ hsum
    refine ⟨fun n ↦ g₁ n + g₂ n, fun n ↦ add_nonneg (hg₁_nn n) (hg₂_nn n), hg₁_sum.add hg₂_sum,
      Eventually.of_forall fun p n hn hgt ↦ ?_⟩
    have hsub : {ω | (n : WithTop ℕ) < paperStoppingRule prob S R p.1 p.2 ω} ⊆
        {ω | ∃ j ∉ A, -giThresholdA prob.M p.2 < localLLR prob S R j n ω} ∪
        {ω | ∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < giThresholdC prob.M prob.l p.1} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, paperStoppingRule_of_lt prob S R hlu] at hω
      exact giStoppingRule_gt_imp_of_card_eq_l prob S R hn hω hAl
    have h1 : giThresholdA prob.M p.2 / ((1 - δ) * (y * minNullKL prob.nullKL A)) < (n : ℝ) := by
      rw [giThresholdA_def]; exact lt_of_le_of_lt (le_max_left _ _) hgt
    have h2 : giThresholdC prob.M prob.l p.1 /
        ((1 - δ) * (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A)) < (n : ℝ) := by
      rw [giThresholdC_def]; exact lt_of_le_of_lt (le_max_right _ _) hgt
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add (htail₁ _ n hn h1) (htail₂ _ n hn h2))

/-- **Appendix D (`|A| = u = M`, `l < u`)**: symmetric counterpart of `asympUpperBound_card_eq_zero`
yielding finiteness and `E_A[T^R] ≲ |log α| / (x I_A^*)` along `arbitraryAsympFilter`. -/
theorem asympUpperBound_card_eq_M (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (hlu : prob.l < prob.u) (huM : prob.u = prob.M)
    {A : Finset (Fin prob.M)} (hcard : A.card = prob.M)
    {x y : ℝ} (hx : 0 < x)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    (∀ᶠ p in arbitraryAsympFilter,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
          ∂(S.meas A)).toReal)
        (fun p ↦ |Real.log p.1| / (x * minAnomKL prob.anomKL A))
        arbitraryAsympFilter := by
  have hA : A ∈ prob.admissibleSets := ⟨by omega, by omega⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hAne : A.Nonempty := Finset.card_pos.mp (by have := prob.pos_M; omega)
  have hD : 0 < x * minAnomKL prob.anomKL A := mul_pos hx (minAnomKL_pos hAne prob.anomKL_pos)
  refine finite_and_asympLe_of_single_tail prob S hR hA
    (fun p ↦ isStoppingRule_paperStoppingRule prob S hR p.1 p.2) tendsto_abs_log_fst_atTop
    (Kconst := Real.log (prob.M : ℝ)) hD ?_ ?_
  · filter_upwards [eventually_Ioo_pairs] with p ⟨hp1, _⟩
    simpa [giThresholdB_def] using (giThresholdB_pos prob.pos_M hp1.1 hp1.2).le
  · intro δ hδ
    obtain ⟨g, hg_nn, hg_sum, htail⟩ := exists_anom_tail_bound prob S hR hA hAne hx hδ hsum
    refine ⟨g, hg_nn, hg_sum, Eventually.of_forall fun p n hn hgt ↦ ?_⟩
    have hsub : {ω | (n : WithTop ℕ) < paperStoppingRule prob S R p.1 p.2 ω} ⊆
        {ω | ∃ i ∈ A, localLLR prob S R i n ω < giThresholdB prob.M p.1} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, paperStoppingRule_of_lt prob S R hlu] at hω
      exact giStoppingRule_gt_imp_of_card_eq_M prob S R hn hω huM hcard
    exact (measureReal_mono hsub).trans (htail _ n hn (by simpa [giThresholdB_def] using hgt))

/-- **Appendix D (`l < |A| = u < M`)**: symmetric counterpart of `asympUpperBound_card_eq_l`
yielding finiteness and `E_A[T^R] ≲ max (|log α| / (x I_A^*)) (|log β| / (x I_A^* + y J_A^*))`
along `arbitraryAsympFilter`. -/
theorem asympUpperBound_card_eq_u (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    (hlu : prob.l < prob.u) (huM : prob.u < prob.M)
    {A : Finset (Fin prob.M)} (hAu : A.card = prob.u)
    {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hsum : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A x y i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A x y i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    (∀ᶠ p in arbitraryAsympFilter,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
          ∂(S.meas A)).toReal)
        (fun p ↦ max (|Real.log p.1| / (x * minAnomKL prob.anomKL A))
          (|Real.log p.2| / (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A)))
        arbitraryAsympFilter := by
  have hA : A ∈ prob.admissibleSets := ⟨hAu ▸ hlu.le, hAu.le⟩
  have : IsProbabilityMeasure (S.meas A) := S.isProb A hA
  have hc := card_compl_add_eq' A
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hD₁ : 0 < x * minAnomKL prob.anomKL A := mul_pos hx (minAnomKL_pos hAne prob.anomKL_pos)
  have hD₂ : 0 < x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A :=
    add_pos_of_pos_of_nonneg hD₁ (mul_nonneg hy (minNullKL_pos hAc prob.nullKL_pos).le)
  refine finite_and_asympLe_of_two_tails prob S hR hA
    (fun p ↦ isStoppingRule_paperStoppingRule prob S hR p.1 p.2) tendsto_abs_log_fst_atTop
    (K₁ := Real.log (prob.M : ℝ)) (K₂ := Real.log ((prob.u : ℝ) * (prob.M : ℝ))) hD₁ hD₂ ?_ ?_
  · filter_upwards [eventually_Ioo_pairs] with p ⟨hp1, _⟩
    simpa [giThresholdB_def] using (giThresholdB_pos prob.pos_M hp1.1 hp1.2).le
  · intro δ hδ
    obtain ⟨g₁, hg₁_nn, hg₁_sum, htail₁⟩ := exists_anom_tail_bound prob S hR hA hAne hx hδ hsum
    obtain ⟨g₂, hg₂_nn, hg₂_sum, htail₂⟩ := exists_pair_tail_bound prob S hR hA hAne hAc hx.le hy
      (Or.inl hx) hδ hsum
    refine ⟨fun n ↦ g₁ n + g₂ n, fun n ↦ add_nonneg (hg₁_nn n) (hg₂_nn n), hg₁_sum.add hg₂_sum,
      Eventually.of_forall fun p n hn hgt ↦ ?_⟩
    have hsub : {ω | (n : WithTop ℕ) < paperStoppingRule prob S R p.1 p.2 ω} ⊆
        {ω | ∃ i ∈ A, localLLR prob S R i n ω < giThresholdB prob.M p.1} ∪
        {ω | ∃ i ∈ A, ∃ j ∉ A, pairLLR prob S R i j n ω < giThresholdD prob.M prob.u p.2} := by
      intro ω hω
      rw [Set.mem_ofPred_eq, paperStoppingRule_of_lt prob S R hlu] at hω
      exact giStoppingRule_gt_imp_of_card_eq_u prob S R hn hω hAu
    have h1 : giThresholdB prob.M p.1 / ((1 - δ) * (x * minAnomKL prob.anomKL A)) < (n : ℝ) := by
      rw [giThresholdB_def]; exact lt_of_le_of_lt (le_max_left _ _) hgt
    have h2 : giThresholdD prob.M prob.u p.2 /
        ((1 - δ) * (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A)) < (n : ℝ) := by
      rw [giThresholdD_def]; exact lt_of_le_of_lt (le_max_right _ _) hgt
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (add_le_add (htail₁ _ n hn h1) (htail₂ _ n hn h2))

end GeneralUpperBounds

/-! ### Unified sharp asymptotic upper bound and Theorem 5.2 -/

section Theorem52

variable {𝕊 Ω : Type*} [MeasurableSpace 𝕊] [MeasurableSpace Ω]

/-- Strict positivity of `asympDenomSharp` for every admissible `A`, `r > 0`, and `K > 0`. -/
theorem asympDenomSharp_pos (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    0 < asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K := by
  have hI := prob.anomKL_pos
  have hJ := prob.nullKL_pos
  have hc := card_compl_add_eq' A
  have hx0 := (xOptSharp_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hA hI hJ hr hK.le).1
  have hy0 := (yOptSharp_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hA hI hJ hr hK.le).1
  rcases eq_or_lt_of_le prob.hl_le with hlu | hlu
  · obtain ⟨hl0, hlM⟩ := prob.hl_eq hlu
    have hAne : A.Nonempty := Finset.card_pos.mp (by have := hA.1; omega)
    have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := hA.2; omega)
    have hIa := minAnomKL_pos hAne hI
    have hJa := minNullKL_pos hAc hJ
    rw [asympDenomSharp_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h]
    rcases xOptSharp_pos_or_yOptSharp_pos prob.hl_le prob.hu_le prob.hl_eq hA hI hJ hr hK with
      hxp | hyp
    · exact add_pos_of_pos_of_nonneg (mul_pos hxp hIa) (mul_nonneg hy0 hJa.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hx0 hIa.le) (mul_pos hyp hJa)
  · by_cases hmid : prob.l < A.card ∧ A.card < prob.u
    · have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
      rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
        ite_eq_left_iff.mpr fun h ↦ absurd hmid h]
      exact mul_pos (yOptSharp_pos_of_card_lt_u prob.hu_le hA hI hJ hr hK hmid.2)
        (minNullKL_pos hAc hJ)
    · rcases (by have := hA.1; have := hA.2; omega : A.card = prob.l ∨ A.card = prob.u) with
        hAl | hAu
      · have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := prob.hu_le; omega)
        have hJa := minNullKL_pos hAc hJ
        have hyp := yOptSharp_pos_of_card_lt_u prob.hu_le hA hI hJ hr hK (by omega)
        rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmid, ite_eq_left_iff.mpr fun h ↦ absurd hAl h]
        split_ifs
        · exact mul_pos hyp hJa
        · exact div_pos (add_pos_of_nonneg_of_pos
            (mul_nonneg hx0 (minAnomKL_nonneg fun k ↦ (hI k).le)) (mul_pos hyp hJa)) hr
      · have hnot2 : A.card ≠ prob.l := by omega
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        have hIa := minAnomKL_pos hAne hI
        have hxp := xOptSharp_pos_of_l_lt_card prob.hu_le hA hI hJ hr hK (by omega)
        rw [asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot2, ite_eq_left_iff.mpr fun h ↦ absurd hAu h]
        split_ifs
        · exact div_pos (mul_pos hxp hIa) hr
        · exact add_pos_of_pos_of_nonneg (mul_pos hxp hIa)
            (mul_nonneg hy0 (minNullKL_nonneg fun k ↦ (hJ k).le))

private lemma asympLe_abs_log_fst_div {r d d₂ : ℝ} (hr : 0 < r) (hd : 0 < d) (hd₂ : r * d ≤ d₂) :
    AsympLe (fun p : ℝ × ℝ ↦ |Real.log p.1| / d₂) (fun p : ℝ × ℝ ↦ |Real.log p.2| / d)
      (asympFilter r) := by
  intro ε hε
  have hrat : Tendsto (fun p : ℝ × ℝ ↦ |Real.log p.1| / |Real.log p.2|) (asympFilter r) (𝓝 r) :=
    tendsto_comap.mono_left inf_le_right
  have hlt : r < (1 + ε) * r := by nlinarith
  filter_upwards [eventually_Ioo_pairs.filter_mono (asympFilter_le_arbitraryAsympFilter r),
    hrat (Iio_mem_nhds hlt)] with p ⟨_, hp2⟩ hpr
  have hlog2_pos : 0 < |Real.log p.2| := abs_pos.mpr (Real.log_neg hp2.1 hp2.2).ne
  have hlog1_le : |Real.log p.1| ≤ (1 + ε) * r * |Real.log p.2| :=
    (div_le_iff₀ hlog2_pos).mp hpr.le
  calc |Real.log p.1| / d₂ ≤ |Real.log p.1| / (r * d) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hr hd) hd₂
    _ ≤ ((1 + ε) * r * |Real.log p.2|) / (r * d) :=
        div_le_div_of_nonneg_right hlog1_le (mul_pos hr hd).le
    _ = (1 + ε) * (|Real.log p.2| / d) := by field_simp [hr.ne', hd.ne']

private lemma asympLe_of_max_bounds {f : ℝ × ℝ → ℝ} {r d d₁ d₂ : ℝ}
    (hr : 0 < r) (hd : 0 < d) (hd₁ : d ≤ d₁) (hd₂ : r * d ≤ d₂)
    (hf : AsympLe f (fun p ↦ max (|Real.log p.2| / d₁) (|Real.log p.1| / d₂))
      arbitraryAsympFilter) :
    AsympLe f (fun p ↦ |Real.log p.2| / d) (asympFilter r) := by
  have hmax : AsympLe (fun p : ℝ × ℝ ↦ max (|Real.log p.2| / d₁) (|Real.log p.1| / d₂))
      (fun p ↦ |Real.log p.2| / d) (asympFilter r) := by
    intro ε hε
    filter_upwards [asympLe_abs_log_fst_div hr hd hd₂ ε hε] with p hp2
    refine max_le ?_ hp2
    calc |Real.log p.2| / d₁ ≤ |Real.log p.2| / d :=
          div_le_div_of_nonneg_left (abs_nonneg _) hd hd₁
      _ ≤ (1 + ε) * (|Real.log p.2| / d) :=
          le_mul_of_one_le_left (div_nonneg (abs_nonneg _) hd.le) (by linarith)
  exact (hf.mono_filter (asympFilter_le_arbitraryAsympFilter r)).trans hmax
    (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd.le)

private lemma paperStoppingRule_finite_and_asympLe_sharp (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hsum : ∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    (∀ᶠ p in asympRateFilter prob.l prob.u r,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤) ∧
      AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
          ∂(S.meas A)).toReal)
        (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
          asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
        (asympRateFilter prob.l prob.u r) := by
  have hI := prob.anomKL_pos
  have hJ := prob.nullKL_pos
  have hsum' : ∀ i : Fin prob.M, 0 < liftSampling prob.anomKL prob.nullKL A
        (xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
        (yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K) i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (liftSampling prob.anomKL prob.nullKL A
          (xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
          (yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K) i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ}) := by
    simpa only [cStarSharp_def] using hsum
  have hx_nn := (xOptSharp_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hA hI hJ hr hK.le).1
  have hy_nn := (yOptSharp_mem_Icc prob.hl_le prob.hu_le prob.hl_eq hA hI hJ hr hK.le).1
  have hd_pos := asympDenomSharp_pos prob hA hr hK
  set x := xOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K
  set y := yOptSharp prob.l prob.u prob.anomKL prob.nullKL A r K
  set d := asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K
  rcases eq_or_lt_of_le prob.hl_le with hlu | hlu
  · rw [asympRateFilter_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h]
    have hnum : ∀ p : ℝ × ℝ, asympNumer prob.l prob.u p.1 p.2 = |Real.log (min p.1 p.2)| :=
      fun p ↦ by rw [asympNumer_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h]
    have hden : d = x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A := by
      simp only [d, x, y, asympDenomSharp_def, ite_eq_left_iff.mpr fun h ↦ absurd hlu h]
    simp_rw [hnum, hden]
    exact asympUpperBound_eq prob S hR hlu hA hx_nn hy_nn
      (xOptSharp_pos_or_yOptSharp_pos prob.hl_le prob.hu_le prob.hl_eq hA hI hJ hr hK) hsum'
  · rw [asympRateFilter_of_ne hlu.ne]
    have hnum : ∀ p : ℝ × ℝ, asympNumer prob.l prob.u p.1 p.2 = |Real.log p.2| := fun p ↦ by
      rw [asympNumer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne]
    simp_rw [hnum]
    by_cases hmid : prob.l < A.card ∧ A.card < prob.u
    · have hxp := xOptSharp_pos_of_l_lt_card prob.hu_le hA hI hJ hr hK hmid.1
      have hyp := yOptSharp_pos_of_card_lt_u prob.hu_le hA hI hJ hr hK hmid.2
      obtain ⟨hfin, hle⟩ := asympUpperBound_interior prob S hR hmid.1 hmid.2 hxp hyp hsum'
      have hc := card_compl_add_eq' A
      have hAne : A.Nonempty := Finset.card_pos.mp (by have := hmid.1; omega)
      have hAc : Aᶜ.Nonempty := Finset.card_pos.mp (by have := hmid.2; have := prob.hu_le; omega)
      have hIa := minAnomKL_pos hAne hI
      have hJa := minNullKL_pos hAc hJ
      have hden : d = y * minNullKL prob.nullKL A := by
        simp only [d, y, asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
          ite_eq_left_iff.mpr fun h ↦ absurd hmid h]
      have hrat : r * d ≤ x * minAnomKL prob.anomKL A := by
        have hxy : (x, y) = intMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
            (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K := by
          ext
          · simp only [x, xOptSharp_eq_xOpt_of_lt_lt hlu hmid.1 hmid.2,
              xOpt_eq_of_lt_lt hlu hmid.1 hmid.2, intMaxPair_def, ← klRatio_def, inv_div]
          · simp only [y, yOptSharp_eq_yOpt_of_lt_lt hlu hmid.1 hmid.2,
              yOpt_eq_of_lt_lt hlu hmid.1 hmid.2, intMaxPair_def, ← klRatio_def, inv_div]
        have hratio := intMaxPair_ratio_eq (Ka := anomBudget prob.anomKL A)
          (Kc := nullBudget prob.nullKL A) hIa hJa hr (K := K)
        rw [← hxy] at hratio
        dsimp only at hratio
        rw [hden, ← hratio]
      exact ⟨hfin.filter_mono (asympFilter_le_arbitraryAsympFilter r),
        asympLe_of_max_bounds hr hd_pos hden.le hrat hle⟩
    · rcases (by have := hA.1; have := hA.2; omega : A.card = prob.l ∨ A.card = prob.u) with
        hAl | hAu
      · have hyp := yOptSharp_pos_of_card_lt_u prob.hu_le hA hI hJ hr hK (by omega)
        by_cases hl0 : prob.l = 0
        · obtain ⟨hfin, hle⟩ := asympUpperBound_card_eq_zero prob S hR hlu hl0 (hAl.trans hl0) hyp
            hsum'
          have hden : d = y * minNullKL prob.nullKL A := by
            simp only [d, y, asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hmid, ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
              ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hl0) h]
          exact ⟨hfin.filter_mono (asympFilter_le_arbitraryAsympFilter r),
            hden ▸ hle.mono_filter (asympFilter_le_arbitraryAsympFilter r)⟩
        · have hlpos : 0 < prob.l := Nat.pos_of_ne_zero hl0
          obtain ⟨hfin, hle⟩ := asympUpperBound_card_eq_l prob S hR hlu hlpos hAl hx_nn hyp hsum'
          refine ⟨hfin.filter_mono (asympFilter_le_arbitraryAsympFilter r), ?_⟩
          by_cases hr1 : r ≤ 1
          · have hden : d = y * minNullKL prob.nullKL A := by
              simp only [d, y, asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
                ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
                ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
                ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hr1) h]
            have hrd : r * d ≤ x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A := by
              have h1 : r * d ≤ d := mul_le_of_le_one_left hd_pos.le hr1
              have h2 : 0 ≤ x * minAnomKL prob.anomKL A :=
                mul_nonneg hx_nn (minAnomKL_nonneg fun k ↦ (hI k).le)
              linarith [hden]
            exact asympLe_of_max_bounds hr hd_pos hden.le hrd hle
          · have hrgt : 1 < r := lt_of_not_ge hr1
            have hnot0r : ¬ (prob.l = 0 ∨ r ≤ 1) := not_or.mpr ⟨hl0, hr1⟩
            have hsharp := lowerMax_attained_sharp hlu prob.hu_le hAl hlpos hrgt hI hJ hK.le
            have hval : lowerObj (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r (x, y) =
                r * d := by
              have hxy : (x, y) = lowerMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
                  (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K := by
                ext
                · simp only [x, xOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
                    ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hnot0r]
                · simp only [y, yOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
                    ite_eq_left_iff.mpr fun h ↦ absurd hAl h,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hnot0r]
              rw [hxy, ← lowerOptVal_def]; exact hsharp.2.2
            have hd1 : d ≤ y * minNullKL prob.nullKL A := by
              have h1 : r * d ≤ r * (y * minNullKL prob.nullKL A) := by
                rw [← hval, lowerObj_def]; exact min_le_left _ _
              exact le_of_mul_le_mul_left h1 hr
            have hd2 : r * d ≤ x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A := by
              rw [← hval, lowerObj_def]; exact min_le_right _ _
            exact asympLe_of_max_bounds hr hd_pos hd1 hd2 hle
      · have hnot2 : A.card ≠ prob.l := by omega
        have hxp := xOptSharp_pos_of_l_lt_card prob.hu_le hA hI hJ hr hK (by omega)
        by_cases huM : prob.u = prob.M
        · obtain ⟨hfin, hle⟩ := asympUpperBound_card_eq_M prob S hR hlu huM (hAu.trans huM) hxp
            hsum'
          have hden : d = (x * minAnomKL prob.anomKL A) / r := by
            simp only [d, x, asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
              ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
              ite_eq_right_iff.mpr fun h ↦ absurd h hnot2, ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
              ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl huM) h]
          have hrd : r * d ≤ x * minAnomKL prob.anomKL A := by
            rw [hden, mul_div_cancel₀ _ hr.ne']
          exact ⟨hfin.filter_mono (asympFilter_le_arbitraryAsympFilter r),
            (hle.mono_filter (asympFilter_le_arbitraryAsympFilter r)).trans
              (asympLe_abs_log_fst_div hr hd_pos hrd)
              (Eventually.of_forall fun p ↦ div_nonneg (abs_nonneg _) hd_pos.le)⟩
        · have huM_lt : prob.u < prob.M := lt_of_le_of_ne prob.hu_le huM
          obtain ⟨hfin, hle⟩ := asympUpperBound_card_eq_u prob S hR hlu huM_lt hAu hxp hy_nn hsum'
          have hle_comm : AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal
                (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A)).toReal)
              (fun p ↦ max (|Real.log p.2| /
                  (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A))
                (|Real.log p.1| / (x * minAnomKL prob.anomKL A))) arbitraryAsympFilter := by
            simpa only [max_comm] using hle
          refine ⟨hfin.filter_mono (asympFilter_le_arbitraryAsympFilter r), ?_⟩
          by_cases hr1 : 1 ≤ r
          · have hden : d = (x * minAnomKL prob.anomKL A) / r := by
              simp only [d, x, asympDenomSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
                ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
                ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
                ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
                ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hr1) h]
            have hrd : r * d ≤ x * minAnomKL prob.anomKL A := by
              rw [hden, mul_div_cancel₀ _ hr.ne']
            have hd1 : d ≤ x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A := by
              have h1 : d ≤ r * d := le_mul_of_one_le_left hd_pos.le hr1
              have h2 : 0 ≤ y * minNullKL prob.nullKL A :=
                mul_nonneg hy_nn (minNullKL_nonneg fun k ↦ (hJ k).le)
              linarith
            exact asympLe_of_max_bounds hr hd_pos hd1 hrd hle_comm
          · have hrlt : r < 1 := lt_of_not_ge hr1
            have hnotu : ¬ (prob.u = prob.M ∨ 1 ≤ r) := not_or.mpr ⟨huM, hr1⟩
            have hsharp := upperMax_attained_sharp hlu hAu huM_lt hr hrlt hI hJ hK.le
            have hval : upperObj (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r (x, y) =
                r * d := by
              have hxy : (x, y) = upperMaxPair (anomBudget prob.anomKL A) (nullBudget prob.nullKL A)
                  (minAnomKL prob.anomKL A) (minNullKL prob.nullKL A) r K := by
                ext
                · simp only [x, xOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
                    ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hnotu]
                · simp only [y, yOptSharp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hlu.ne,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hmid,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hnot2,
                    ite_eq_left_iff.mpr fun h ↦ absurd hAu h,
                    ite_eq_right_iff.mpr fun h ↦ absurd h hnotu]
              rw [hxy, ← upperOptVal_def]; exact hsharp.2.2
            have hd2 : r * d ≤ x * minAnomKL prob.anomKL A := by
              rw [← hval, upperObj_def]; exact min_le_left _ _
            have hd1 : d ≤ x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A := by
              have h1 : r * d ≤ r * (x * minAnomKL prob.anomKL A + y * minNullKL prob.nullKL A) :=
                by rw [← hval, upperObj_def]; exact min_le_right _ _
              exact le_of_mul_le_mul_left h1 hr
            exact asympLe_of_max_bounds hr hd_pos hd1 hd2 hle_comm

/-- Eventual finiteness of `E_A[T^R]` along `asympRateFilter prob.l prob.u r` under the sharp
summability criterion for `cStarSharp`. -/
theorem paperStoppingRule_finite_of_summable_sharp (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hsum : ∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    ∀ᶠ p in asympRateFilter prob.l prob.u r,
      ∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A) < ⊤ :=
  (paperStoppingRule_finite_and_asympLe_sharp prob S hR hA hr hK hsum).1

/-- Unified sharp asymptotic upper bound matching Theorem 5.1:
`E_A[T^R] ≲ asympNumer / asympDenomSharp` along `asympRateFilter prob.l prob.u r`. -/
theorem paperStoppingRule_asympLe_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hsum : ∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    AsympLe (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω)
        ∂(S.meas A)).toReal)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) :=
  (paperStoppingRule_finite_and_asympLe_sharp prob S hR hA hr hK hsum).2

private lemma asympRateFilter_le_arbitrary (l u : ℕ) (r : ℝ) :
    asympRateFilter l u r ≤ arbitraryAsympFilter := by
  rw [asympRateFilter_def]; split_ifs
  · exact le_rfl
  · exact asympFilter_le_arbitraryAsympFilter r

private lemma eventually_asympNumer_div_pos (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)}
    (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∀ᶠ p : ℝ × ℝ in asympRateFilter prob.l prob.u r,
      0 < asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K := by
  have hd := asympDenomSharp_pos prob hA hr hK
  filter_upwards [eventually_Ioo_pairs.filter_mono (asympRateFilter_le_arbitrary prob.l prob.u r)]
    with p ⟨hp1, hp2⟩
  refine div_pos ?_ hd
  rw [asympNumer_def]; split_ifs
  · exact abs_pos.mpr (Real.log_neg (lt_min hp1.1 hp2.1) ((min_le_left _ _).trans_lt hp1.2)).ne
  · exact abs_pos.mpr (Real.log_neg hp2.1 hp2.2).ne

private lemma eventually_optimal_le_paperStoppingRule (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u r,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K)
    (hsum : ∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    ∀ᶠ p in asympRateFilter prob.l prob.u r,
      optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤ ∧
        optimalExpectedTime prob S A p.1 p.2 K ≤
          (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A)).toReal := by
  have hfin := paperStoppingRule_finite_of_summable_sharp prob S hR hA hr hK hsum
  filter_upwards [eventually_Ioo_pairs.filter_mono (asympRateFilter_le_arbitrary prob.l prob.u r),
    hsamp, hfin] with p ⟨hp1, hp2⟩ hp_samp hp_fin
  have herr := satisfiesErrorConstraints_paperStoppingRule prob S hR hp1.1 hp1.2 hp2.1 hp2.2
  have hle := optimalExpectedTimeENNReal_le prob S A hR
    (isStoppingRule_paperStoppingRule prob S hR p.1 p.2) (isDecisionRule_paperDecisionRule prob S R)
    herr hp_samp
  refine ⟨hle.trans_lt hp_fin, ?_⟩
  rw [optimalExpectedTime_def]
  exact ENNReal.toReal_mono hp_fin.ne hle

/-- Eventual finiteness of `optimalExpectedTimeENNReal` whenever there exists a feasible sampling
rule satisfying the sharp summability criterion for `cStarSharp`. -/
theorem optimalExpectedTimeENNReal_finite_of_summable (prob : AnomalyProblem 𝕊)
    (S : AnomalySpace prob Ω) {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u r,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K)
    (hsum : ∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    ∀ᶠ p in asympRateFilter prob.l prob.u r,
      optimalExpectedTimeENNReal prob S A p.1 p.2 K < ⊤ :=
  (eventually_optimal_le_paperStoppingRule prob S hR hA hr hK hsamp hsum).mono fun _ h ↦ h.1

/-- First-order asymptotic equivalence `𝒥_A(α, β, K) ~ asympNumer / asympDenomSharp` whenever a
feasible sampling rule satisfies the sharp summability criterion for `cStarSharp`. -/
theorem optimalExpectedTime_asympEq_of_summable (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u r,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K)
    (hsum : ∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    AsympEq (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) := by
  have hopt := eventually_optimal_le_paperStoppingRule prob S hR hA hr hK hsamp hsum
  have hlb := theorem_5_1_sharp prob S hA hr hK (hopt.mono fun _ h ↦ h.1)
  have hub := paperStoppingRule_asympLe_sharp prob S hR hA hr hK hsum
  have hJ_le : AsympLe (fun p ↦ optimalExpectedTime prob S A p.1 p.2 K)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) := fun ε hε ↦ by
    filter_upwards [hopt, hub ε hε] with p hp hup using hp.2.trans hup
  exact asympEq_of_asympLe_of_asympGe hJ_le hlb (eventually_asympNumer_div_pos prob hA hr hK)

/-- **Theorem 5.2 (sharp repaired version)**: if `R` satisfies the sampling
constraint for `T^R = paperStoppingRule prob S R` and for every `i` with `0 < cStarSharp ... i`
and every `ρ ∈ (0, cStarSharp ... i)` the deficit probabilities `P_A(π_i^R(n) < ρ)` are summable,
then `T^R` is first-order asymptotically optimal under `P_A`. -/
theorem theorem_5_2_sharp (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u r,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K)
    (hsum : ∀ i : Fin prob.M, 0 < cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    IsAsymptoticallyOptimalUnder prob S (paperStoppingRule prob S R) K r A := by
  have hopt := eventually_optimal_le_paperStoppingRule prob S hR hA hr hK hsamp hsum
  have hJ_eq := optimalExpectedTime_asympEq_of_summable prob S hR hA hr hK hsamp hsum
  have hub := paperStoppingRule_asympLe_sharp prob S hR hA hr hK hsum
  have hlb := theorem_5_1_sharp prob S hA hr hK (hopt.mono fun _ h ↦ h.1)
  have hT_ge : AsympGe
      (fun p ↦ (∫⁻ ω, ENat.toENNReal (paperStoppingRule prob S R p.1 p.2 ω) ∂(S.meas A)).toReal)
      (fun p ↦ asympNumer prob.l prob.u p.1 p.2 /
        asympDenomSharp prob.l prob.u prob.anomKL prob.nullKL A r K)
      (asympRateFilter prob.l prob.u r) := fun ε hε ↦ by
    filter_upwards [hopt, hlb ε hε] with p hp hlo using hlo.trans hp.2
  have hT_eq := asympEq_of_asympLe_of_asympGe hub hT_ge
    (eventually_asympNumer_div_pos prob hA hr hK)
  rw [isAsymptoticallyOptimalUnder_def]
  exact hT_eq.trans hJ_eq.symm

/-- **Theorem 5.2 (paper statement with `cStar` under the boundary slope conditions)**: under the
slope conditions ensuring `cStarSharp = cStar`, summability of `P_A(π_i^R(n) < ρ)` for every
`ρ ∈ (0, c_i^*(A))` implies first-order asymptotic optimality of `T^R` under `P_A`. -/
theorem theorem_5_2_paper (prob : AnomalyProblem 𝕊) (S : AnomalySpace prob Ω)
    {R : ℕ → Ω → Finset (Fin prob.M)} (hR : IsSamplingRule prob S R)
    {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets) {r K : ℝ} (hr : 0 < r) (hK : 0 < K)
    (hlow : A.card = prob.l → 0 < prob.l → 1 < r →
      anomBudget prob.anomKL A ≤ klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A)
    (hup : A.card = prob.u → prob.u < prob.M → r < 1 →
      klRatio prob.anomKL prob.nullKL A * nullBudget prob.nullKL A ≤ anomBudget prob.anomKL A)
    (hsamp : ∀ᶠ p in asympRateFilter prob.l prob.u r,
      SatisfiesSamplingConstraint prob S R (paperStoppingRule prob S R p.1 p.2) K)
    (hsum : ∀ i : Fin prob.M, 0 < cStar prob.l prob.u prob.anomKL prob.nullKL A r K i →
      ∀ ρ ∈ Set.Ioo (0 : ℝ) (cStar prob.l prob.u prob.anomKL prob.nullKL A r K i),
        Summable (fun n ↦ (S.meas A).real {ω | sampleFreq R i n ω < ρ})) :
    IsAsymptoticallyOptimalUnder prob S (paperStoppingRule prob S R) K r A := by
  have hx := xOptSharp_eq_xOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := K)
  have hy := yOptSharp_eq_yOpt_of_slope prob.hl_le prob.hu_le prob.anomKL_pos prob.nullKL_pos hr
    hlow hup (K := K)
  have hc : ∀ i, cStarSharp prob.l prob.u prob.anomKL prob.nullKL A r K i =
      cStar prob.l prob.u prob.anomKL prob.nullKL A r K i := fun i ↦ by
    rw [cStarSharp_def, hx, hy, liftSampling_xyOpt_eq_cStar]
  refine theorem_5_2_sharp prob S hR hA hr hK hsamp fun i hi ρ hρ ↦ ?_
  rw [hc i] at hi hρ
  exact hsum i hi ρ hρ

end Theorem52

end Papers.arxiv_2111_09989
