module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Emad-Eldin A. A. Aly and Nadjib Bouzar, "Stationary underdispersed INAR(1) models based on the
   backward approach", arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2103_10471.Cumulants

import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Tail Probability Generating Function and Affine PGF Bounds (Section 2)

Formalization of the tail probability generating function identities (`\label{tail_gf}`,
`\label{finite_mean}`) and affine generating-function bounds from Section 2 (`main.tex` lines
228–260) of Emad-Eldin A. A. Aly and Nadjib Bouzar, *Stationary underdispersed INAR(1) models
based on the backward approach* (`arXiv:2103.10471v1`):

1. **Tail probabilities (`\label{tail_gf}`)**: `tailProb μ k = μ.real (Set.Ioi k)` and series
   expansion `tailProb μ k = ∑' i : ℕ, μ.real {k + 1 + i}`.
2. **Feller's identities (`\label{finite_mean}`, `\label{tail_gf}`)**:
   `∑' k : ℕ, tailProb μ k = ∫ k : ℕ, (k : ℝ) ∂μ` and
   `1 - pgf id μ z = (1 - z) * ∑' k : ℕ, tailProb μ k * z ^ k` for `z ∈ [0, 1]`.
3. **Affine PGF bounds**: quantitative bounds on `1 - pgf id μ (1 - α ^ i + α ^ i * z)` on `[0, 1]`
   and `[-1, 1]`, plus telescoping product estimates `abs_finset_prod_sub_le`.

## Main declarations

- `Papers.«arxiv-2103.10471».tailProb`, `Papers.«arxiv-2103.10471».tailProb_eq_tsum`.
- `Papers.«arxiv-2103.10471».summable_and_tsum_tailProb_eq_integral`,
  `Papers.«arxiv-2103.10471».tsum_tailProb_eq_integral`.
- `Papers.«arxiv-2103.10471».one_sub_pgf_eq_one_sub_mul_tsum_tailProb`.
- `Papers.«arxiv-2103.10471».one_sub_pgf_affine_le`,
  `Papers.«arxiv-2103.10471».abs_one_sub_pgf_affine_le`,
  `Papers.«arxiv-2103.10471».abs_finset_prod_sub_le`.

## Source correspondence

- `main.tex` (`arXiv:2103.10471v1`, Section 2, lines 228–260):
  - `\label{tail_gf}` (lines 230–239): `tailProb`, `tailProb_eq_tsum`,
    `one_sub_pgf_eq_one_sub_mul_tsum_tailProb`.
  - `\label{finite_mean}` (lines 240–244): `summable_and_tsum_tailProb_eq_integral`,
    `tsum_tailProb_eq_integral`.
  - Infinite-product convergence estimates (lines 250–260): `one_sub_pgf_affine_le`,
    `abs_one_sub_pgf_affine_le`, `abs_finset_prod_sub_le`.
-/

public section

namespace Papers.arxiv_2103_10471

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Tail probabilities and Feller's generating function identity -/

section TailGeneratingFunction

/-- Tail probability `q_k = P(X > k) = μ.real (Set.Ioi k)` of a count measure `μ` on `ℕ`
(`main.tex` line 230). -/
noncomputable def tailProb (μ : Measure ℕ) (k : ℕ) : ℝ :=
  μ.real (Set.Ioi k)

theorem tailProb_def (μ : Measure ℕ) (k : ℕ) :
    tailProb μ k = μ.real (Set.Ioi k) := by
  unfold tailProb
  rfl

theorem tailProb_nonneg (μ : Measure ℕ) (k : ℕ) : 0 ≤ tailProb μ k :=
  measureReal_nonneg

theorem tailProb_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ] (k : ℕ) :
    tailProb μ k ≤ 1 :=
  measureReal_le_one

/-- Series expansion `q_k = ∑' i : ℕ, μ.real {k + 1 + i}` (`main.tex` line 230). -/
theorem tailProb_eq_tsum (μ : Measure ℕ) [IsFiniteMeasure μ] (k : ℕ) :
    tailProb μ k = ∑' i : ℕ, μ.real {k + 1 + i} := by
  rw [tailProb_def, measureReal_def]
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ℕ ↦ ({k + 1 + i} : Set ℕ)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_singleton]
    omega
  have hunion : (Set.Ioi k : Set ℕ) = ⋃ i : ℕ, ({k + 1 + i} : Set ℕ) := by
    ext n
    simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hn ↦ ⟨n - (k + 1), by omega⟩, fun ⟨i, hi⟩ ↦ by omega⟩
  rw [hunion, measure_iUnion hdisj (fun _ ↦ measurableSet_singleton _),
    ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top μ _)]
  rfl

private lemma finset_sum_indicator_Ioi (N n : ℕ) :
    (∑ k ∈ Finset.range N, (Set.Ioi k).indicator (1 : ℕ → ℝ) n) = (min N n : ℝ) := by
  have hfilter : (∑ k ∈ Finset.range N, (Set.Ioi k).indicator (1 : ℕ → ℝ) n) =
      ((Finset.range N).filter (fun k ↦ k < n)).card := by
    rw [Finset.sum_indicator_eq_sum_filter]
    simp [Set.mem_Ioi]
  have hset : (Finset.range N).filter (fun k ↦ k < n) = Finset.range (min N n) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
  rw [hfilter, hset]
  exact_mod_cast (Finset.card_range (min N n))

private lemma integral_finset_sum_real {μ : Measure ℕ} (s : Finset ℕ)
    {f : ℕ → ℕ → ℝ} (hf : ∀ k ∈ s, Integrable (f k) μ) :
    Integrable (fun n : ℕ ↦ ∑ k ∈ s, f k n) μ ∧
      ∫ n : ℕ, (∑ k ∈ s, f k n) ∂μ = ∑ k ∈ s, ∫ n : ℕ, f k n ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    simp only [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

/-- Feller's identity (`\label{finite_mean}`): `∑' k : ℕ, q_k = ∫ k, (k : ℝ) ∂μ`
when `μ` has finite first moment. -/
theorem summable_and_tsum_tailProb_eq_integral {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Summable (tailProb μ) ∧ ∑' k : ℕ, tailProb μ k = ∫ k : ℕ, (k : ℝ) ∂μ := by
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N, tailProb μ k =
      ∫ n : ℕ, (min N n : ℝ) ∂μ := by
    intro N
    have hint_k : ∀ k ∈ Finset.range N,
        Integrable ((Set.Ioi k).indicator (1 : ℕ → ℝ)) μ := fun k _ ↦
      (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator
        measurableSet_Ioi
    have hval : ∀ k : ℕ, tailProb μ k = ∫ n : ℕ, (Set.Ioi k).indicator (1 : ℕ → ℝ) n ∂μ := by
      intro k
      rw [tailProb_def, integral_indicator measurableSet_Ioi]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [hval]
    rw [← (integral_finset_sum_real _ hint_k).2]
    refine integral_congr_ae (ae_of_all μ fun n ↦ ?_)
    exact finset_sum_indicator_Ioi N n
  have hlim : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, tailProb μ k)
      atTop (𝓝 (∫ n : ℕ, (n : ℝ) ∂μ)) := by
    simp_rw [hpart]
    refine tendsto_integral_of_dominated_convergence (fun n : ℕ ↦ (n : ℝ))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hμ
      (fun N ↦ ae_of_all μ fun n ↦ ?_) (ae_of_all μ fun n ↦ ?_)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact_mod_cast min_le_right N n
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      exact_mod_cast (min_eq_right hN).symm
  have hhas : HasSum (tailProb μ) (∫ n : ℕ, (n : ℝ) ∂μ) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ tailProb_nonneg μ k) _).mpr hlim
  exact ⟨hhas.summable, hhas.tsum_eq⟩

theorem summable_tailProb {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) : Summable (tailProb μ) :=
  (summable_and_tsum_tailProb_eq_integral hμ).1

theorem tsum_tailProb_eq_integral {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    ∑' k : ℕ, tailProb μ k = ∫ k : ℕ, (k : ℝ) ∂μ :=
  (summable_and_tsum_tailProb_eq_integral hμ).2

/-- Tail generating function identity (`\label{tail_gf}`): for `z ∈ [0, 1]` and
`[IsProbabilityMeasure μ]` with finite first moment,
`1 - pgf id μ z = (1 - z) * ∑' k : ℕ, tailProb μ k * z ^ k`. -/
theorem one_sub_pgf_eq_one_sub_mul_tsum_tailProb {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    1 - pgf id μ z = (1 - z) * ∑' k : ℕ, tailProb μ k * z ^ k := by
  have hpart : ∀ N : ℕ, (1 - z) * ∑ k ∈ Finset.range N, tailProb μ k * z ^ k =
      ∫ n : ℕ, (1 - z ^ (min N n)) ∂μ := by
    intro N
    have hint_k : ∀ k ∈ Finset.range N,
        Integrable (fun n : ℕ ↦ (Set.Ioi k).indicator (1 : ℕ → ℝ) n * z ^ k) μ := fun k _ ↦
      ((integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator
        measurableSet_Ioi).mul_const _
    have hval : ∀ k : ℕ, tailProb μ k * z ^ k =
        ∫ n : ℕ, (Set.Ioi k).indicator (1 : ℕ → ℝ) n * z ^ k ∂μ := by
      intro k
      rw [tailProb_def, integral_mul_const, integral_indicator measurableSet_Ioi]
      simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one]
    simp_rw [hval]
    rw [← (integral_finset_sum_real _ hint_k).2, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all μ fun n ↦ ?_)
    dsimp only
    have hfilter : (∑ k ∈ Finset.range N, (Set.Ioi k).indicator (1 : ℕ → ℝ) n * z ^ k) =
        ∑ k ∈ Finset.range (min N n), z ^ k := by
      have hsub : Finset.range (min N n) ⊆ Finset.range N := Finset.range_mono (min_le_left N n)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := (lt_min_iff.mp (Finset.mem_range.mp hk)).2
        simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hkn)]
      · intro k hkN hk_not
        rw [Finset.mem_range] at hkN
        rw [Finset.mem_range, lt_min_iff, not_and_or, not_lt, not_lt] at hk_not
        have hnot_mem : n ∉ Set.Ioi k := by
          rcases hk_not with h1 | h2
          · omega
          · exact not_lt.mpr h2
        simp [Set.indicator_of_notMem hnot_mem]
    rw [hfilter, mul_comm, geom_sum_mul_neg]
  have hsum_z : Summable (fun k : ℕ ↦ tailProb μ k * z ^ k) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (tailProb_nonneg μ k) (pow_nonneg hz.1 k))
      (fun k ↦ ?_) (summable_tailProb hμ)
    calc tailProb μ k * z ^ k ≤ tailProb μ k * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hz.1 hz.2) (tailProb_nonneg μ k)
      _ = tailProb μ k := mul_one _
  have hlim_lhs : Tendsto (fun N : ℕ ↦ ∫ n : ℕ, (1 - z ^ (min N n)) ∂μ)
      atTop (𝓝 ((1 - z) * ∑' k : ℕ, tailProb μ k * z ^ k)) := by
    simp_rw [← hpart]
    exact (hsum_z.hasSum.tendsto_sum_nat).const_mul (1 - z)
  have hlim_rhs : Tendsto (fun N : ℕ ↦ ∫ n : ℕ, (1 - z ^ (min N n)) ∂μ)
      atTop (𝓝 (1 - pgf id μ z)) := by
    have hint_pow : Integrable (fun n : ℕ ↦ z ^ n) μ := by
      simpa using integrable_pow_of_abs_le_one (μ := μ) aemeasurable_id
        (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
    have h1 : 1 - pgf id μ z = ∫ n : ℕ, (1 - z ^ n) ∂μ := by
      rw [integral_sub (integrable_const 1) hint_pow,
        integral_const, probReal_univ, one_smul, pgf_def]
      dsimp only [id_eq]
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ : ℕ ↦ (2 : ℝ))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const 2)
      (fun N ↦ ae_of_all μ fun n ↦ ?_) (ae_of_all μ fun n ↦ ?_)
    · have hpow_nn : 0 ≤ z ^ min N n := pow_nonneg hz.1 _
      have hpow_le : z ^ min N n ≤ 1 := pow_le_one₀ hz.1 hz.2
      rw [Real.norm_of_nonneg (sub_nonneg.mpr hpow_le)]
      linarith
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      simp [min_eq_right hN]
  exact tendsto_nhds_unique hlim_rhs hlim_lhs

/-- Bound on `1 - pgf id μ (1 - α ^ i + α ^ i * z)` for `z ∈ [0, 1]` (`main.tex` line 254). -/
theorem one_sub_pgf_affine_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ 1 - pgf id μ (1 - α ^ i + α ^ i * z) ∧
      1 - pgf id μ (1 - α ^ i + α ^ i * z) ≤ α ^ i * ∫ k : ℕ, (k : ℝ) ∂μ := by
  have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα.1 i, pow_le_one₀ hα.1 hα.2⟩
  let w : ℝ := 1 - α ^ i + α ^ i * z
  have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hαi.1, hαi.2, hz.1],
    by nlinarith [hαi.1, hαi.2, hz.2]⟩
  rw [one_sub_pgf_eq_one_sub_mul_tsum_tailProb hμ hw]
  have hsum_z : Summable (fun k : ℕ ↦ tailProb μ k * w ^ k) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (tailProb_nonneg μ k) (pow_nonneg hw.1 k))
      (fun k ↦ ?_) (summable_tailProb hμ)
    calc tailProb μ k * w ^ k ≤ tailProb μ k * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hw.1 hw.2) (tailProb_nonneg μ k)
      _ = tailProb μ k := mul_one _
  have hsum_nn : 0 ≤ ∑' k : ℕ, tailProb μ k * w ^ k :=
    tsum_nonneg fun k ↦ mul_nonneg (tailProb_nonneg μ k) (pow_nonneg hw.1 k)
  have hsum_le : ∑' k : ℕ, tailProb μ k * w ^ k ≤ ∫ k : ℕ, (k : ℝ) ∂μ := by
    rw [← tsum_tailProb_eq_integral hμ]
    refine hsum_z.tsum_le_tsum (fun k ↦ ?_) (summable_tailProb hμ)
    calc tailProb μ k * w ^ k ≤ tailProb μ k * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hw.1 hw.2) (tailProb_nonneg μ k)
      _ = tailProb μ k := mul_one _
  have h1w : 1 - w = α ^ i * (1 - z) := by
    dsimp [w]
    ring
  have h1w_nn : 0 ≤ 1 - w := sub_nonneg.mpr hw.2
  have h1w_le : 1 - w ≤ α ^ i := by
    rw [h1w]
    nlinarith [hαi.1, hz.1]
  refine ⟨mul_nonneg h1w_nn hsum_nn, ?_⟩
  calc (1 - w) * ∑' k : ℕ, tailProb μ k * w ^ k ≤ α ^ i * ∑' k : ℕ, tailProb μ k * w ^ k :=
        mul_le_mul_of_nonneg_right h1w_le hsum_nn
    _ ≤ α ^ i * ∫ k : ℕ, (k : ℝ) ∂μ :=
        mul_le_mul_of_nonneg_left hsum_le hαi.1

private lemma abs_one_sub_pow_le {w : ℝ} (hw : |w| ≤ 1) (n : ℕ) :
    |1 - w ^ n| ≤ (n : ℝ) * |1 - w| := by
  have hgeom : 1 - w ^ n = (1 - w) * ∑ j ∈ Finset.range n, w ^ j :=
    (geom_sum_mul_neg w n).symm.trans (mul_comm _ _)
  rw [hgeom, abs_mul]
  have hsum_le : |∑ j ∈ Finset.range n, w ^ j| ≤ (n : ℝ) := by
    calc |∑ j ∈ Finset.range n, w ^ j| ≤ ∑ j ∈ Finset.range n, |w ^ j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_pow]
          exact pow_le_one₀ (abs_nonneg w) hw
      _ = (n : ℝ) := by simp
  calc |1 - w| * |∑ j ∈ Finset.range n, w ^ j| ≤ |1 - w| * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    _ = (n : ℝ) * |1 - w| := mul_comm _ _

/-- Uniform bound on `|1 - pgf id μ (1 - α ^ i + α ^ i * z)|` for `|z| ≤ 1`
(`main.tex` line 255). -/
theorem abs_one_sub_pgf_affine_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (i : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    |1 - pgf id μ (1 - α ^ i + α ^ i * z)| ≤ 2 * (∫ k : ℕ, (k : ℝ) ∂μ) * α ^ i := by
  have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα.1 i, pow_le_one₀ hα.1 hα.2⟩
  let w : ℝ := 1 - α ^ i + α ^ i * z
  have hw : |w| ≤ 1 := by
    rcases abs_le.mp hz with ⟨hz1, hz2⟩
    exact abs_le.mpr ⟨by dsimp [w]; nlinarith [hαi.1, hαi.2],
      by dsimp [w]; nlinarith [hαi.1, hαi.2]⟩
  have hsum_k : Summable (fun k : ℕ ↦ μ.real {k} * (k : ℝ)) := by
    have hs := summable_measureReal_mul_norm_of_integrable hμ
    refine hs.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  have h1 : 1 - pgf id μ w = ∑' k : ℕ, μ.real {k} * (1 - w ^ k) := by
    have h1_sum : HasSum (fun k : ℕ ↦ μ.real {k}) 1 := by
      have hs := hasSum_pgf μ (t := 1) (by norm_num)
      simpa [pgf_one] using hs
    have hw_sum := hasSum_pgf μ hw
    have h1_eq : (1 : ℝ) = ∑' k : ℕ, μ.real {k} := h1_sum.tsum_eq.symm
    conv_lhs => rw [h1_eq, pgf_eq_tsum μ hw, ← h1_sum.summable.tsum_sub hw_sum.summable]
    refine tsum_congr fun k ↦ ?_
    ring
  have hdom : Summable (fun k : ℕ ↦ (2 * α ^ i) * (μ.real {k} * (k : ℝ))) :=
    hsum_k.mul_left (2 * α ^ i)
  have habs_sum : Summable (fun k : ℕ ↦ |μ.real {k} * (1 - w ^ k)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hdom
    rw [abs_mul, abs_of_nonneg measureReal_nonneg]
    have h1w : |1 - w| ≤ 2 * α ^ i := by
      have h1w_eq : 1 - w = α ^ i * (1 - z) := by dsimp [w]; ring
      rw [h1w_eq, abs_mul, abs_of_nonneg hαi.1]
      rcases abs_le.mp hz with ⟨hz1, hz2⟩
      have h1z : |1 - z| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith [hαi.1]
    calc μ.real {k} * |1 - w ^ k| ≤ μ.real {k} * ((k : ℝ) * |1 - w|) :=
          mul_le_mul_of_nonneg_left (abs_one_sub_pow_le hw k) measureReal_nonneg
      _ ≤ μ.real {k} * ((k : ℝ) * (2 * α ^ i)) := by
          gcongr
      _ = (2 * α ^ i) * (μ.real {k} * (k : ℝ)) := by ring
  rw [h1]
  calc |∑' k : ℕ, μ.real {k} * (1 - w ^ k)|
      ≤ ∑' k : ℕ, |μ.real {k} * (1 - w ^ k)| :=
        norm_tsum_le_tsum_norm (f := fun k : ℕ ↦ μ.real {k} * (1 - w ^ k)) habs_sum
    _ ≤ ∑' k : ℕ, (2 * α ^ i) * (μ.real {k} * (k : ℝ)) := by
        refine habs_sum.tsum_le_tsum (fun k ↦ ?_) hdom
        rw [abs_mul, abs_of_nonneg measureReal_nonneg]
        have h1w : |1 - w| ≤ 2 * α ^ i := by
          have h1w_eq : 1 - w = α ^ i * (1 - z) := by dsimp [w]; ring
          rw [h1w_eq, abs_mul, abs_of_nonneg hαi.1]
          rcases abs_le.mp hz with ⟨hz1, hz2⟩
          have h1z : |1 - z| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
          nlinarith [hαi.1]
        calc μ.real {k} * |1 - w ^ k| ≤ μ.real {k} * ((k : ℝ) * |1 - w|) :=
              mul_le_mul_of_nonneg_left (abs_one_sub_pow_le hw k) measureReal_nonneg
          _ ≤ μ.real {k} * ((k : ℝ) * (2 * α ^ i)) := by gcongr
          _ = (2 * α ^ i) * (μ.real {k} * (k : ℝ)) := by ring
    _ = 2 * (∫ k : ℕ, (k : ℝ) ∂μ) * α ^ i := by
        rw [tsum_mul_left, integral_countable hμ]
        have h_int_eq :
            (∑' k : ℕ, μ.real {k} * (k : ℝ)) = ∑' k : ℕ, μ.real {k} • (k : ℝ) := rfl
        rw [h_int_eq]
        ring

/-- Telescoping bound on the difference of partial products of contractions
(`main.tex` line 255). -/
theorem abs_finset_prod_sub_le (a : ℕ → ℝ) (ha : ∀ i : ℕ, |a i| ≤ 1) {n m : ℕ}
    (hnm : n ≤ m) :
    |∏ i ∈ Finset.range m, a i - ∏ i ∈ Finset.range n, a i| ≤
      ∑ i ∈ Finset.Ico n m, |1 - a i| := by
  induction hnm with
  | refl => simp
  | @step m hm ih =>
    have hprod_le : |∏ i ∈ Finset.range m, a i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ ha i)
    have hdecomp : ∏ i ∈ Finset.range (m + 1), a i - ∏ i ∈ Finset.range n, a i =
        (∏ i ∈ Finset.range m, a i) * (a m - 1) +
          (∏ i ∈ Finset.range m, a i - ∏ i ∈ Finset.range n, a i) := by
      rw [Finset.prod_range_succ]
      ring
    rw [hdecomp, Finset.sum_Ico_succ_top hm]
    calc |(∏ i ∈ Finset.range m, a i) * (a m - 1) +
            (∏ i ∈ Finset.range m, a i - ∏ i ∈ Finset.range n, a i)|
        ≤ |(∏ i ∈ Finset.range m, a i) * (a m - 1)| +
            |∏ i ∈ Finset.range m, a i - ∏ i ∈ Finset.range n, a i| := abs_add_le _ _
      _ ≤ 1 * |1 - a m| + ∑ i ∈ Finset.Ico n m, |1 - a i| := by
          rw [abs_mul, abs_sub_comm (a m) 1]
          exact add_le_add (mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _)) ih
      _ = ∑ i ∈ Finset.Ico n m, |1 - a i| + |1 - a m| := by ring

end TailGeneratingFunction

end Papers.arxiv_2103_10471
