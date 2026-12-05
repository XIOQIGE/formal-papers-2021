module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Emad-Eldin A. A. Aly and Nadjib Bouzar, "Stationary underdispersed INAR(1) models based on the
   backward approach", arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Probability.Distributions.CountConvergence
public import Papers.arxiv_2103_10471.BinomialThinning
public import Papers.arxiv_2103_10471.TailGeneratingFunction

import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# Foundational Theorems of the Backward Approach (Section 2)

Formalization of Theorems 1–3 and Remarks 2–3 from Section 2 (`main.tex` lines 212–459) of
Emad-Eldin A. A. Aly and Nadjib Bouzar, *Stationary underdispersed INAR(1) models based on the
backward approach* (`arXiv:2103.10471v1`):

1. **Backward stationary law and Theorem 1 (`\label{partial_prod}`, `\label{varphi_thm1}`,
   `\label{self_dec}`)**:
   Construction of `backwardStationaryLaw α μ` as the singleton/weak limit of
   `kStepInnovationLaw α μ k`, uniform convergence on `[-1, 1]` of the partial products
   `∏ i ∈ Finset.range k, pgf id μ (1 - α ^ i + α ^ i * z)` to the infinite product
   `pgf id (backwardStationaryLaw α μ) z`, the self-decomposability functional equation
   `pgf id (backwardStationaryLaw α μ) z =
     pgf id (backwardStationaryLaw α μ) (1 - α + α * z) * pgf id μ z`,
   and uniqueness of the stationary marginal law.
2. **Theorem 2 (`\label{pmf_fri}`, `\label{pmf_varphi}`, `\label{factmom_gen}`,
   `\label{cumfaccum_2}`)**:
   Convergence `(kStepInnovationLaw α μ k).real {r} → (backwardStationaryLaw α μ).real {r}`,
   finiteness of all polynomial moments, and the exact factorial and ordinary cumulant formulas
   `factorialCumulant (backwardStationaryLaw α μ) r = factorialCumulant μ r / (1 - α ^ r)` and
   `countCumulant (backwardStationaryLaw α μ) r =
     ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * (factorialCumulant μ j / (1 - α ^ j))`.
3. **Theorem 3 and Remarks 2–3 (`\label{varphi_thm3}`, `\label{alt_cumfaccum}`,
   `\label{mean_var}`)**:
   Existence of a stationary INAR(1) process with innovation law `μ_ε` and marginal
   `backwardStationaryLaw α μ_ε` whenever `∫ k, (k : ℝ) ∂μ_ε < ∞`, series decompositions of
   cumulants into thinned-innovation cumulants, exact mean and variance formulas, and equivalence
   of underdispersion between `backwardStationaryLaw α μ` and `μ`.

## Main declarations

- `Papers.«arxiv-2103.10471».backwardStationaryLaw`,
  `Papers.«arxiv-2103.10471».tendsto_kStepInnovationLaw_real_singleton`,
  `Papers.«arxiv-2103.10471».isProbabilityMeasure_backwardStationaryLaw`,
  `Papers.«arxiv-2103.10471».theorem_1_backwardStationaryLaw`,
  `Papers.«arxiv-2103.10471».eq_backwardStationaryLaw_of_pgf_eq`.
- `Papers.«arxiv-2103.10471».integrable_pow_backwardStationaryLaw`,
  `Papers.«arxiv-2103.10471».theorem_2_factorialCumulant_and_countCumulant`,
  `Papers.«arxiv-2103.10471».theorem_3_stationary_inar1_backward`.
- `Papers.«arxiv-2103.10471».remark_2_hasSum_cumulants`,
  `Papers.«arxiv-2103.10471».remark_3_mean_variance_underdispersed`.

## Source correspondence

- `main.tex` (`arXiv:2103.10471v1`, Section 2, lines 212–459):
  - Theorem 1, `\label{partial_prod}`, `\label{varphi_thm1}`, `\label{self_dec}` (lines 216–298):
    `backwardStationaryLaw`, `theorem_1_backwardStationaryLaw`,
    `eq_backwardStationaryLaw_of_pgf_eq`.
  - Theorem 2, `\label{pmf_fri}`, `\label{pmf_varphi}`, `\label{factmom_gen}`,
    `\label{cumfaccum_2}` (lines 309–384): `tendsto_kStepInnovationLaw_real_singleton`,
    `integrable_pow_backwardStationaryLaw`, `theorem_2_factorialCumulant_and_countCumulant`.
  - Theorem 3, `\label{varphi_thm3}` (lines 389–396): `theorem_3_stationary_inar1_backward`.
  - Remarks 2–3, `\label{alt_cumfaccum}`, `\label{mean_var}` (lines 405–427):
    `remark_2_hasSum_cumulants`, `remark_3_mean_variance_underdispersed`.
-/

public section

namespace Papers.arxiv_2103_10471

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Backward stationary law and Theorems 1–3 -/

section BackwardApproach

/-- Stationary marginal law `backwardStationaryLaw α μ` of the backward INAR(1) model with
thinning parameter `α` and innovation distribution `μ`, defined as the singleton-limit measure
of `kStepInnovationLaw α μ k`. -/
noncomputable def backwardStationaryLaw (α : ℝ) (μ : Measure ℕ) : Measure ℕ :=
  Measure.sum fun r : ℕ ↦
    ENNReal.ofReal (limUnder atTop fun k : ℕ ↦ (kStepInnovationLaw α μ k).real {r}) •
      Measure.dirac r

theorem backwardStationaryLaw_apply_singleton (α : ℝ) (μ : Measure ℕ) (r : ℕ) :
    backwardStationaryLaw α μ {r} =
      ENNReal.ofReal (limUnder atTop fun k : ℕ ↦ (kStepInnovationLaw α μ k).real {r}) := by
  rw [backwardStationaryLaw, Measure.sum_apply _ (measurableSet_singleton r),
    tsum_eq_single r]
  · simp
  · intro b hb
    simp [hb]

private lemma abs_pgf_le_one_of_abs_le_one (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {w : ℝ} (hw : |w| ≤ 1) : |pgf id μ w| ≤ 1 := by
  have h1_sum := (hasSum_pgf μ (t := 1) (by norm_num)).summable
  have hsum_abs : Summable (fun k : ℕ ↦ |μ.real {k} * w ^ k|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) h1_sum
    rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow, one_pow, mul_one]
    exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg w) hw)
  rw [pgf_eq_tsum μ hw]
  calc |∑' k : ℕ, μ.real {k} * w ^ k| ≤ ∑' k : ℕ, |μ.real {k} * w ^ k| :=
        norm_tsum_le_tsum_norm (f := fun k : ℕ ↦ μ.real {k} * w ^ k) hsum_abs
    _ ≤ ∑' k : ℕ, μ.real {k} * (1 : ℝ) ^ k := by
        refine hsum_abs.tsum_le_tsum (fun k ↦ ?_) h1_sum
        rw [abs_mul, abs_of_nonneg measureReal_nonneg, abs_pow, one_pow, mul_one]
        exact mul_le_of_le_one_right measureReal_nonneg (pow_le_one₀ (abs_nonneg w) hw)
    _ = 1 := by
        rw [← pgf_eq_tsum μ (by norm_num), pgf_one, probReal_univ]

/-- Uniform Cauchyness of `k ↦ pgf id (kStepInnovationLaw α μ k) z` on `[-1, 1]`
(`\label{partial_prod}`). -/
theorem uniformCauchySeqOn_pgf_kStepInnovationLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    UniformCauchySeqOn (fun k : ℕ ↦ pgf id (kStepInnovationLaw α μ k)) atTop
      (Set.Icc (-1 : ℝ) 1) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  let M : ℝ := ∫ k : ℕ, (k : ℝ) ∂μ
  have hM : 0 ≤ M := integral_nonneg fun k ↦ Nat.cast_nonneg k
  have hgeom_cauchy : CauchySeq (fun k : ℕ ↦ ∑ i ∈ Finset.range k, α ^ i) :=
    (summable_geometric_of_lt_one hα0.le hα1).hasSum.tendsto_sum_nat.cauchySeq
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hgeom_cauchy (ε / (2 * M + 1))
    (div_pos hε (by linarith))
  refine ⟨N, fun n hn m hm z hz ↦ ?_⟩
  have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1, hz.2⟩
  wlog hnm : n ≤ m generalizing n m
  · rw [dist_comm]
    exact this m hm n hn (le_of_not_ge hnm)
  rw [Real.dist_eq, abs_sub_comm, pgf_kStepInnovationLaw hα μ m hz1,
    pgf_kStepInnovationLaw hα μ n hz1]
  have ha : ∀ i : ℕ, |pgf id μ (1 - α ^ i + α ^ i * z)| ≤ 1 := by
    intro i
    have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le i, pow_le_one₀ hα0.le hα1.le⟩
    have hw : |1 - α ^ i + α ^ i * z| ≤ 1 := by
      rcases abs_le.mp hz1 with ⟨hz1', hz2'⟩
      exact abs_le.mpr ⟨by nlinarith [hαi.1, hαi.2], by nlinarith [hαi.1, hαi.2]⟩
    exact abs_pgf_le_one_of_abs_le_one μ hw
  have hbound :
      |∏ i ∈ Finset.range m, pgf id μ (1 - α ^ i + α ^ i * z) -
        ∏ i ∈ Finset.range n, pgf id μ (1 - α ^ i + α ^ i * z)| ≤
      (2 * M) * ∑ i ∈ Finset.Ico n m, α ^ i := by
    calc |∏ i ∈ Finset.range m, pgf id μ (1 - α ^ i + α ^ i * z) -
          ∏ i ∈ Finset.range n, pgf id μ (1 - α ^ i + α ^ i * z)|
        ≤ ∑ i ∈ Finset.Ico n m, |1 - pgf id μ (1 - α ^ i + α ^ i * z)| :=
          abs_finset_prod_sub_le _ ha hnm
      _ ≤ ∑ i ∈ Finset.Ico n m, (2 * M * α ^ i) :=
          Finset.sum_le_sum fun i _ ↦ abs_one_sub_pgf_affine_le hμ hα i hz1
      _ = (2 * M) * ∑ i ∈ Finset.Ico n m, α ^ i := by
          rw [Finset.mul_sum]
  have hsum_ico : ∑ i ∈ Finset.Ico n m, α ^ i < ε / (2 * M + 1) := by
    have hsub : (∑ i ∈ Finset.range m, α ^ i) - (∑ i ∈ Finset.range n, α ^ i) =
        ∑ i ∈ Finset.Ico n m, α ^ i := by
      rw [← Finset.sum_range_add_sum_Ico (fun i ↦ α ^ i) hnm, add_sub_cancel_left]
    have hnn : 0 ≤ ∑ i ∈ Finset.Ico n m, α ^ i := Finset.sum_nonneg fun i _ ↦ pow_nonneg hα0.le i
    have hd := hN m hm n hn
    rw [Real.dist_eq, hsub, abs_of_nonneg hnn] at hd
    exact hd
  calc |∏ i ∈ Finset.range m, pgf id μ (1 - α ^ i + α ^ i * z) -
        ∏ i ∈ Finset.range n, pgf id μ (1 - α ^ i + α ^ i * z)|
      ≤ (2 * M) * ∑ i ∈ Finset.Ico n m, α ^ i := hbound
    _ < (2 * M + 1) * (ε / (2 * M + 1)) := by
        nlinarith [div_pos hε (by linarith : 0 < 2 * M + 1)]
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- First-moment integrability and exact partial-sum formula for `kStepInnovationLaw α μ k`. -/
theorem integrable_and_integral_kStepInnovationLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (k : ℕ) :
    Integrable (fun x : ℕ ↦ (x : ℝ)) (kStepInnovationLaw α μ k) ∧
      ∫ x : ℕ, (x : ℝ) ∂(kStepInnovationLaw α μ k) =
        (∑ i ∈ Finset.range k, α ^ i) * ∫ x : ℕ, (x : ℝ) ∂μ := by
  induction k with
  | zero =>
    rw [kStepInnovationLaw_zero]
    refine ⟨integrable_dirac (by norm_num), ?_⟩
    simp
  | succ k ih =>
    have hαk : α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩
    obtain ⟨hint_thin, hval_thin⟩ :=
      integrable_and_integral_natCast_comp_binomialThinKernel hαk hμ
    have hint_conv : Integrable (fun x : ℕ ↦ (x : ℝ))
        ((kStepInnovationLaw α μ k) ∗ ((binomialThinKernel (α ^ k)) ∘ₘ μ)) := by
      simpa only [pow_one] using
        integrable_pow_natCast_conv (r := 1) (by simpa only [pow_one] using ih.1)
          (by simpa only [pow_one] using hint_thin)
    rw [kStepInnovationLaw_succ]
    refine ⟨hint_conv, ?_⟩
    have h1_conv := countCumulant_conv (r := 1)
      (by simpa only [pow_one] using ih.1) (by simpa only [pow_one] using hint_thin)
    rw [countCumulant_one hint_conv, countCumulant_one ih.1, countCumulant_one hint_thin] at h1_conv
    rw [h1_conv, ih.2, hval_thin, Finset.sum_range_succ]
    ring

/-- **Theorem 2(2)** (`\label{pmf_varphi}`): for every `r : ℕ`, the $k$-step innovation PMF
`(kStepInnovationLaw α μ k).real {r}` converges as `k → ∞` to
`(backwardStationaryLaw α μ).real {r}`. -/
theorem tendsto_kStepInnovationLaw_real_singleton {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) (r : ℕ) :
    Tendsto (fun k : ℕ ↦ (kStepInnovationLaw α μ k).real {r}) atTop
      (𝓝 ((backwardStationaryLaw α μ).real {r})) := by
  have hcauchy := uniformCauchySeqOn_pgf_kStepInnovationLaw hα0 hα1 μ hμ
  have hcauchy_all : ∀ m : ℕ, CauchySeq (fun k : ℕ ↦ (kStepInnovationLaw α μ k).real {m}) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let t : ℝ := min (1 / 2 : ℝ) (ε / 4)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt1⟩
      have ht_le_eps4 : t ≤ ε / 4 := min_le_right _ _
      let Q : ℕ → ℝ := fun k ↦
        (pgf id (kStepInnovationLaw α μ k) t -
          ∑ j ∈ Finset.range m, (kStepInnovationLaw α μ k).real {j} * t ^ j) / t ^ m
      have hQ_cauchy : CauchySeq Q := by
        have hpgf_c : CauchySeq (fun k : ℕ ↦ pgf id (kStepInnovationLaw α μ k) t) :=
          hcauchy.cauchySeq ⟨by linarith, ht_lt1.le⟩
        have hsum_c : CauchySeq (fun k : ℕ ↦
            ∑ j ∈ Finset.range m, (kStepInnovationLaw α μ k).real {j} * t ^ j) := by
          have hgen : ∀ n ≤ m, CauchySeq (fun k : ℕ ↦
              ∑ j ∈ Finset.range n, (kStepInnovationLaw α μ k).real {j} * t ^ j) := by
            intro n
            induction n with
            | zero =>
              intro _
              simp [cauchySeq_const]
            | succ n ih_s =>
              intro hnm
              have hterm_c : CauchySeq
                  (fun k : ℕ ↦ (kStepInnovationLaw α μ k).real {n} * t ^ n) := by
                rw [Metric.cauchySeq_iff]
                intro δ hδ
                obtain ⟨M₀, hM₀⟩ := Metric.cauchySeq_iff.mp (ih n hnm) (δ / (t ^ n + 1))
                  (div_pos hδ (by positivity))
                refine ⟨M₀, fun a ha b hb ↦ ?_⟩
                have hab := hM₀ a ha b hb
                rw [Real.dist_eq] at hab ⊢
                rw [← sub_mul, abs_mul, abs_of_pos (pow_pos ht_pos n)]
                calc |(kStepInnovationLaw α μ a).real {n} -
                        (kStepInnovationLaw α μ b).real {n}| * t ^ n
                    < (δ / (t ^ n + 1)) * (t ^ n + 1) := by
                      nlinarith [abs_nonneg ((kStepInnovationLaw α μ a).real {n} -
                        (kStepInnovationLaw α μ b).real {n}),
                        div_pos hδ (by positivity : 0 < t ^ n + 1), pow_pos ht_pos n]
                  _ = δ := div_mul_cancel₀ _ (by positivity)
              rw [Metric.cauchySeq_iff]
              intro δ hδ
              obtain ⟨M₁, hM₁⟩ := Metric.cauchySeq_iff.mp (ih_s (Nat.le_of_succ_le hnm))
                (δ / 2) (half_pos hδ)
              obtain ⟨M₂, hM₂⟩ := Metric.cauchySeq_iff.mp hterm_c (δ / 2) (half_pos hδ)
              refine ⟨max M₁ M₂, fun a ha b hb ↦ ?_⟩
              have hd1 := hM₁ a (le_of_max_le_left ha) b (le_of_max_le_left hb)
              have hd2 := hM₂ a (le_of_max_le_right ha) b (le_of_max_le_right hb)
              rw [Real.dist_eq] at hd1 hd2 ⊢
              simp only [Finset.sum_range_succ]
              have hsplit :
                  (∑ j ∈ Finset.range n, (kStepInnovationLaw α μ a).real {j} * t ^ j +
                      (kStepInnovationLaw α μ a).real {n} * t ^ n) -
                    (∑ j ∈ Finset.range n, (kStepInnovationLaw α μ b).real {j} * t ^ j +
                      (kStepInnovationLaw α μ b).real {n} * t ^ n) =
                  (∑ j ∈ Finset.range n, (kStepInnovationLaw α μ a).real {j} * t ^ j -
                      ∑ j ∈ Finset.range n, (kStepInnovationLaw α μ b).real {j} * t ^ j) +
                    ((kStepInnovationLaw α μ a).real {n} * t ^ n -
                      (kStepInnovationLaw α μ b).real {n} * t ^ n) := by ring
              rw [hsplit]
              exact (abs_add_le _ _).trans_lt (by linarith)
          exact hgen m le_rfl
        rw [Metric.cauchySeq_iff]
        intro δ hδ
        have htm_pos : 0 < t ^ m := pow_pos ht_pos m
        obtain ⟨M₁, hM₁⟩ := Metric.cauchySeq_iff.mp hpgf_c (δ * t ^ m / 2) (by positivity)
        obtain ⟨M₂, hM₂⟩ := Metric.cauchySeq_iff.mp hsum_c (δ * t ^ m / 2) (by positivity)
        refine ⟨max M₁ M₂, fun a ha b hb ↦ ?_⟩
        have hd1 := hM₁ a (le_of_max_le_left ha) b (le_of_max_le_left hb)
        have hd2 := hM₂ a (le_of_max_le_right ha) b (le_of_max_le_right hb)
        rw [Real.dist_eq] at hd1 hd2 ⊢
        dsimp only [Q]
        rw [← sub_div, abs_div, abs_of_pos htm_pos, div_lt_iff₀ htm_pos]
        have hsplit :
            (pgf id (kStepInnovationLaw α μ a) t -
                ∑ j ∈ Finset.range m, (kStepInnovationLaw α μ a).real {j} * t ^ j) -
              (pgf id (kStepInnovationLaw α μ b) t -
                ∑ j ∈ Finset.range m, (kStepInnovationLaw α μ b).real {j} * t ^ j) =
            (pgf id (kStepInnovationLaw α μ a) t - pgf id (kStepInnovationLaw α μ b) t) -
              (∑ j ∈ Finset.range m, (kStepInnovationLaw α μ a).real {j} * t ^ j -
                ∑ j ∈ Finset.range m, (kStepInnovationLaw α μ b).real {j} * t ^ j) := by ring
        rw [hsplit]
        exact (abs_sub _ _).trans_lt (by linarith)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hQ_cauchy (ε / 2) (half_pos hε)
      refine ⟨N, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
      have hrem1 :=
        pgf_sub_sum_range_div_pow_sub_real_singleton (kStepInnovationLaw α μ k₁) m ht_Ioo
      have hrem2 :=
        pgf_sub_sum_range_div_pow_sub_real_singleton (kStepInnovationLaw α μ k₂) m ht_Ioo
      rw [probReal_univ, mul_one] at hrem1 hrem2
      have hQ_dist : |Q k₁ - Q k₂| < ε / 2 := by
        simpa [Real.dist_eq] using hN k₁ hk₁ k₂ hk₂
      rw [Real.dist_eq]
      have htri : (kStepInnovationLaw α μ k₁).real {m} - (kStepInnovationLaw α μ k₂).real {m} =
          ((kStepInnovationLaw α μ k₁).real {m} - Q k₁) + (Q k₁ - Q k₂) +
            (Q k₂ - (kStepInnovationLaw α μ k₂).real {m}) := by ring
      have hdiff1 : |(kStepInnovationLaw α μ k₁).real {m} - Q k₁| ≤ t := by
        rw [abs_sub_comm, abs_of_nonneg hrem1.1]
        exact hrem1.2
      have hdiff2 : |Q k₂ - (kStepInnovationLaw α μ k₂).real {m}| ≤ t := by
        rw [abs_of_nonneg hrem2.1]
        exact hrem2.2
      calc |(kStepInnovationLaw α μ k₁).real {m} - (kStepInnovationLaw α μ k₂).real {m}|
          ≤ |(kStepInnovationLaw α μ k₁).real {m} - Q k₁| + |Q k₁ - Q k₂| +
              |Q k₂ - (kStepInnovationLaw α μ k₂).real {m}| := by
            rw [htri]
            exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
        _ < t + ε / 2 + t := by linarith
        _ ≤ ε := by linarith
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hcauchy_all r)
  have hp_nonneg : 0 ≤ p := ge_of_tendsto' hp fun _ ↦ measureReal_nonneg
  have hp_lim : limUnder atTop (fun k : ℕ ↦ (kStepInnovationLaw α μ k).real {r}) = p :=
    hp.limUnder_eq
  have hreal_eq : (backwardStationaryLaw α μ).real {r} = p := by
    rw [measureReal_def, backwardStationaryLaw_apply_singleton, hp_lim,
      ENNReal.toReal_ofReal hp_nonneg]
  rwa [hreal_eq]

private lemma isFiniteMeasure_backwardStationaryLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    IsFiniteMeasure (backwardStationaryLaw α μ) := by
  have hpart_le : ∀ N : ℕ, ∑ r ∈ Finset.range N, (backwardStationaryLaw α μ).real {r} ≤ 1 := by
    intro N
    have hlim : Tendsto
        (fun k : ℕ ↦ ∑ r ∈ Finset.range N, (kStepInnovationLaw α μ k).real {r})
        atTop (𝓝 (∑ r ∈ Finset.range N, (backwardStationaryLaw α μ).real {r})) :=
      tendsto_finsetSum (Finset.range N) fun r _ ↦
        tendsto_kStepInnovationLaw_real_singleton hα0 hα1 μ hμ r
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    rw [sum_measureReal_singleton]
    exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hsum : Summable (fun r : ℕ ↦ (backwardStationaryLaw α μ).real {r}) :=
    summable_of_sum_range_le (c := 1) (fun _ ↦ measureReal_nonneg) hpart_le
  have htsum_le : ∑' r : ℕ, (backwardStationaryLaw α μ).real {r} ≤ 1 :=
    hsum.tsum_le_of_sum_range_le hpart_le
  refine ⟨?_⟩
  rw [← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.univ]
  simp only [Set.indicator_univ]
  have hofReal : ∀ r : ℕ, (backwardStationaryLaw α μ) {r} =
      ENNReal.ofReal ((backwardStationaryLaw α μ).real {r}) := fun r ↦ by
    rw [backwardStationaryLaw_apply_singleton, measureReal_def,
      backwardStationaryLaw_apply_singleton, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  simp_rw [hofReal, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum]
  exact ENNReal.ofReal_lt_top

/-- `backwardStationaryLaw α μ` is a probability measure on `ℕ` whenever `α ∈ (0, 1)` and `μ` is a
probability measure with finite first moment. -/
theorem isProbabilityMeasure_backwardStationaryLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    IsProbabilityMeasure (backwardStationaryLaw α μ) := by
  let M : ℝ := ∫ k : ℕ, (k : ℝ) ∂μ
  have hM : 0 ≤ M := integral_nonneg fun k ↦ Nat.cast_nonneg k
  have h1_α : 0 < 1 - α := sub_pos.mpr hα1
  have _ : IsFiniteMeasure (backwardStationaryLaw α μ) :=
    isFiniteMeasure_backwardStationaryLaw hα0 hα1 μ hμ
  refine ProbabilityTheory.isProbabilityMeasure_of_tendsto_real_singleton_of_integral_le
    (fun k ↦ (integrable_and_integral_kStepInnovationLaw hα0 hα1 μ hμ k).1)
    (C := (1 - α)⁻¹ * M)
    (Eventually.of_forall fun k ↦ ?_)
    (fun r ↦ tendsto_kStepInnovationLaw_real_singleton hα0 hα1 μ hμ r)
  rw [(integrable_and_integral_kStepInnovationLaw hα0 hα1 μ hμ k).2]
  have hgeom_le : ∑ i ∈ Finset.range k, α ^ i ≤ (1 - α)⁻¹ := by
    calc ∑ i ∈ Finset.range k, α ^ i ≤ ∑' i : ℕ, α ^ i :=
          (summable_geometric_of_lt_one hα0.le hα1).sum_le_tsum _ fun i _ ↦ pow_nonneg hα0.le i
      _ = (1 - α)⁻¹ := tsum_geometric_of_lt_one hα0.le hα1
  exact mul_le_mul_of_nonneg_right hgeom_le hM

/-- **Theorem 1** (`\label{partial_prod}`, `\label{varphi_thm1}`, `\label{self_dec}`):
Let `α ∈ (0, 1)` and let `μ` be a probability measure on `ℕ` with finite first moment.
1. `backwardStationaryLaw α μ` is a probability measure on `ℕ`.
2. The partial products `pgf id (kStepInnovationLaw α μ k) z =
   ∏ i ∈ Finset.range k, pgf id μ (1 - α ^ i + α ^ i * z)` converge uniformly on `[-1, 1]`
   (and hence on `[0, 1]`) to `pgf id (backwardStationaryLaw α μ) z`.
3. `HasProd (fun i : ℕ ↦ pgf id μ (1 - α ^ i + α ^ i * z)) (pgf id (backwardStationaryLaw α μ) z)`
   for every `z ∈ [-1, 1]`.
4. `pgf id (backwardStationaryLaw α μ) z =
   pgf id (backwardStationaryLaw α μ) (1 - α + α * z) * pgf id μ z` for every `z ∈ [-1, 1]`. -/
theorem theorem_1_backwardStationaryLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    IsProbabilityMeasure (backwardStationaryLaw α μ) ∧
    TendstoUniformlyOn (fun k : ℕ ↦ pgf id (kStepInnovationLaw α μ k))
      (pgf id (backwardStationaryLaw α μ)) atTop (Set.Icc (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Icc (-1 : ℝ) 1,
      HasProd (fun i : ℕ ↦ pgf id μ (1 - α ^ i + α ^ i * z))
        (pgf id (backwardStationaryLaw α μ) z)) ∧
    (∀ z ∈ Set.Icc (-1 : ℝ) 1,
      pgf id (backwardStationaryLaw α μ) z =
        pgf id (backwardStationaryLaw α μ) (1 - α + α * z) * pgf id μ z) := by
  have hprob : IsProbabilityMeasure (backwardStationaryLaw α μ) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ hμ
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have htv : Tendsto (fun k : ℕ ↦ tvDist (kStepInnovationLaw α μ k) (backwardStationaryLaw α μ))
      atTop (𝓝 0) :=
    ProbabilityTheory.tendsto_tvDist_zero_of_forall_tendsto_singleton
      (fun r ↦ tendsto_kStepInnovationLaw_real_singleton hα0 hα1 μ hμ r)
  have hunif : TendstoUniformlyOn (fun k : ℕ ↦ pgf id (kStepInnovationLaw α μ k))
      (pgf id (backwardStationaryLaw α μ)) atTop (Set.Icc (-1 : ℝ) 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp htv ε hε] with k hk z hz
    have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1, hz.2⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg] at hk
    rw [Real.dist_eq, abs_sub_comm]
    exact (ProbabilityTheory.abs_pgf_sub_pgf_le_tvDist _ _ hz1).trans_lt hk
  have hprod : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      HasProd (fun i : ℕ ↦ pgf id μ (1 - α ^ i + α ^ i * z))
        (pgf id (backwardStationaryLaw α μ) z) := by
    intro z hz
    have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1, hz.2⟩
    have hsum_norm : Summable fun i : ℕ ↦ ‖pgf id μ (1 - α ^ i + α ^ i * z) - 1‖ := by
      have hdom : Summable fun i : ℕ ↦ 2 * (∫ k : ℕ, (k : ℝ) ∂μ) * α ^ i :=
        (summable_geometric_of_lt_one hα0.le hα1).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hdom
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact abs_one_sub_pgf_affine_le hμ hα i hz1
    have hmult : Multipliable fun i : ℕ ↦ pgf id μ (1 - α ^ i + α ^ i * z) := by
      have hm := multipliable_one_add_of_summable hsum_norm
      refine hm.congr fun i ↦ ?_
      ring
    have ht := hunif.tendsto_at hz
    simp_rw [pgf_kStepInnovationLaw hα μ _ hz1] at ht
    exact (hmult.hasProd_iff_tendsto_nat).mpr ht
  have hself : ∀ z ∈ Set.Icc (-1 : ℝ) 1,
      pgf id (backwardStationaryLaw α μ) z =
        pgf id (backwardStationaryLaw α μ) (1 - α + α * z) * pgf id μ z := by
    intro z hz
    let w : ℝ := 1 - α + α * z
    have hw : w ∈ Set.Icc (-1 : ℝ) 1 := ⟨by dsimp [w]; nlinarith [hz.1, hz.2],
      by dsimp [w]; nlinarith [hz.1, hz.2]⟩
    have hpz := hprod z hz
    have hpw := hprod w hw
    have hshift : HasProd (fun i : ℕ ↦ pgf id μ (1 - α ^ (i + 1) + α ^ (i + 1) * z))
        (pgf id (backwardStationaryLaw α μ) w) := by
      refine hpw.congr_fun fun i ↦ ?_
      congr 1
      dsimp [w]
      rw [pow_succ']
      ring
    have hmul : HasProd (fun i : ℕ ↦ pgf id μ (1 - α ^ i + α ^ i * z))
        (pgf id μ (1 - α ^ 0 + α ^ 0 * z) * pgf id (backwardStationaryLaw α μ) w) :=
      HasProd.zero_mul (f := fun i : ℕ ↦ pgf id μ (1 - α ^ i + α ^ i * z)) hshift
    have h0_arg : 1 - α ^ 0 + α ^ 0 * z = z := by ring
    rw [h0_arg, mul_comm] at hmul
    exact hpz.unique hmul
  exact ⟨hprob, hunif, hprod, hself⟩

/-- Uniqueness of the backward stationary law: if `α ∈ (0, 1)` and `ν, μ` are probability measures
on `ℕ` satisfying `pgf id ν z = pgf id ν (1 - α + α * z) * pgf id μ z` on `[0, 1]`, then
`ν = backwardStationaryLaw α μ` (provided `μ` has finite first moment). -/
theorem eq_backwardStationaryLaw_of_pgf_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ν μ : Measure ℕ) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    (hfunc : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      pgf id ν z = pgf id ν (1 - α + α * z) * pgf id μ z) :
    ν = backwardStationaryLaw α μ := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have hiter : ∀ k : ℕ, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      pgf id ν z = pgf id ν (1 - α ^ k + α ^ k * z) * pgf id (kStepInnovationLaw α μ k) z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      simp [pgf_def]
    | succ k ih =>
      intro z hz
      have hαk : α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩
      have hz1 : |z| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1], hz.2⟩
      let w : ℝ := 1 - α ^ k + α ^ k * z
      have hw : w ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [w]; nlinarith [hαk.1, hαk.2, hz.1],
        by dsimp [w]; nlinarith [hαk.1, hαk.2, hz.2]⟩
      rw [ih z hz, hfunc w hw, kStepInnovationLaw_succ,
        Measure.pgf_conv_of_abs_le_one _ _ hz1, pgf_comp_binomialThinKernel hαk μ hz1]
      have hlin : 1 - α + α * w = 1 - α ^ (k + 1) + α ^ (k + 1) * z := by
        dsimp [w]
        rw [pow_succ']
        ring
      rw [hlin]
      ring
  obtain ⟨hprob, hunif, _, _⟩ := theorem_1_backwardStationaryLaw hα0 hα1 μ hμ
  have hpgf_Ioo : ∀ z ∈ Set.Ioo (0 : ℝ) 1,
      pgf id ν z = pgf id (backwardStationaryLaw α μ) z := by
    intro z hz
    have hz01 : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz.1.le, hz.2.le⟩
    have hz_abs : z ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hz.1], hz.2.le⟩
    have hlim_arg : Tendsto (fun k : ℕ ↦ 1 - α ^ k + α ^ k * z) atTop (𝓝 1) := by
      have hpow : Tendsto (fun k : ℕ ↦ α ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1
      simpa using (tendsto_const_nhds.sub hpow).add (hpow.mul_const z)
    have hmem_Icc : ∀ k : ℕ, 1 - α ^ k + α ^ k * z ∈ Set.Icc (-1 : ℝ) 1 := by
      intro k
      have hαk : α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩
      exact ⟨by nlinarith [hαk.1, hαk.2, hz.1], by nlinarith [hαk.1, hαk.2, hz.2]⟩
    have hlim_ν : Tendsto (fun k : ℕ ↦ pgf id ν (1 - α ^ k + α ^ k * z)) atTop (𝓝 1) := by
      have hcont1 : ContinuousWithinAt (pgf id ν) (Set.Icc (-1 : ℝ) 1) 1 :=
        (ProbabilityTheory.continuousOn_pgf_Icc ν).continuousWithinAt
          (show (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 by norm_num)
      have ht1 := hcont1.tendsto
      rw [pgf_one, probReal_univ] at ht1
      exact ht1.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim_arg
          (Eventually.of_forall hmem_Icc))
    have hlim_k : Tendsto (fun k : ℕ ↦ pgf id (kStepInnovationLaw α μ k) z) atTop
        (𝓝 (pgf id (backwardStationaryLaw α μ) z)) :=
      hunif.tendsto_at hz_abs
    have hlim_prod : Tendsto (fun k : ℕ ↦ pgf id ν z) atTop
        (𝓝 (1 * pgf id (backwardStationaryLaw α μ) z)) := by
      have hmul := hlim_ν.mul hlim_k
      refine hmul.congr fun k ↦ (hiter k z hz01).symm
    rw [one_mul] at hlim_prod
    exact tendsto_nhds_unique tendsto_const_nhds hlim_prod
  refine ext_iff_measureReal_singleton.mpr fun m ↦ ?_
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hdiff_lt : ∀ ε > 0, |ν.real {m} - (backwardStationaryLaw α μ).real {m}| < ε := by
      intro ε hε
      let t : ℝ := min (1 / 2 : ℝ) (ε / 4)
      have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
      have ht_lt1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht_pos, ht_lt1⟩
      have ht_le_eps4 : t ≤ ε / 4 := min_le_right _ _
      have hrem1 := pgf_sub_sum_range_div_pow_sub_real_singleton ν m ht_Ioo
      have hrem2 :=
        pgf_sub_sum_range_div_pow_sub_real_singleton (backwardStationaryLaw α μ) m ht_Ioo
      rw [probReal_univ, mul_one] at hrem1 hrem2
      have hQ_eq :
          (pgf id ν t - ∑ j ∈ Finset.range m, ν.real {j} * t ^ j) / t ^ m =
          (pgf id (backwardStationaryLaw α μ) t -
            ∑ j ∈ Finset.range m, (backwardStationaryLaw α μ).real {j} * t ^ j) / t ^ m := by
        rw [hpgf_Ioo t ht_Ioo]
        congr 2
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [ih j (Finset.mem_range.mp hj)]
      have h1 : |ν.real {m} -
          (pgf id ν t - ∑ j ∈ Finset.range m, ν.real {j} * t ^ j) / t ^ m| ≤ t := by
        rw [abs_sub_comm, abs_of_nonneg hrem1.1]
        exact hrem1.2
      have h2 : |(pgf id (backwardStationaryLaw α μ) t -
            ∑ j ∈ Finset.range m, (backwardStationaryLaw α μ).real {j} * t ^ j) / t ^ m -
          (backwardStationaryLaw α μ).real {m}| ≤ t := by
        rw [abs_of_nonneg hrem2.1]
        exact hrem2.2
      have htri : ν.real {m} - (backwardStationaryLaw α μ).real {m} =
          (ν.real {m} - (pgf id ν t - ∑ j ∈ Finset.range m, ν.real {j} * t ^ j) / t ^ m) +
          ((pgf id (backwardStationaryLaw α μ) t -
            ∑ j ∈ Finset.range m, (backwardStationaryLaw α μ).real {j} * t ^ j) / t ^ m -
            (backwardStationaryLaw α μ).real {m}) := by
        rw [← hQ_eq]
        ring
      calc |ν.real {m} - (backwardStationaryLaw α μ).real {m}|
          ≤ |ν.real {m} - (pgf id ν t - ∑ j ∈ Finset.range m, ν.real {j} * t ^ j) / t ^ m| +
            |(pgf id (backwardStationaryLaw α μ) t -
              ∑ j ∈ Finset.range m, (backwardStationaryLaw α μ).real {j} * t ^ j) / t ^ m -
              (backwardStationaryLaw α μ).real {m}| := by
            rw [htri]
            exact abs_add_le _ _
        _ ≤ t + t := add_le_add h1 h2
        _ < ε := by linarith
    have hzero : |ν.real {m} - (backwardStationaryLaw α μ).real {m}| = 0 := by
      refine le_antisymm ?_ (abs_nonneg _)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      linarith [hdiff_lt ε hε]
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

private lemma factorialCumulant_kStepInnovationLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {r : ℕ}
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) (hr : 1 ≤ r) (k : ℕ) :
    Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (kStepInnovationLaw α μ k) ∧
      factorialCumulant (kStepInnovationLaw α μ k) r =
        (∑ i ∈ Finset.range k, (α ^ r) ^ i) * factorialCumulant μ r := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  induction k with
  | zero =>
    rw [kStepInnovationLaw_zero]
    refine ⟨integrable_dirac (by norm_num), ?_⟩
    simp
  | succ k ih =>
    have hαk : α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩
    have hthin := factorialCumulant_of_pgf_comp_affine hμ hαk hr fun z hz ↦
      pgf_comp_binomialThinKernel hαk μ (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
    have hint_conv : Integrable (fun x : ℕ ↦ (x : ℝ) ^ r)
        ((kStepInnovationLaw α μ k) ∗ ((binomialThinKernel (α ^ k)) ∘ₘ μ)) :=
      integrable_pow_natCast_conv ih.1 hthin.1
    rw [kStepInnovationLaw_succ]
    refine ⟨hint_conv, ?_⟩
    rw [factorialCumulant_conv ih.1 hthin.1, ih.2, hthin.2, Finset.sum_range_succ,
      ← pow_mul, mul_comm k r, pow_mul]
    ring

private lemma countCumulant_kStepInnovationLaw_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {s : ℕ}
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ s) μ) (hs : 1 ≤ s) (k : ℕ) :
    countCumulant (kStepInnovationLaw α μ k) s ≤
      ∑ l ∈ Finset.Icc 1 s,
        (Nat.stirlingSecond s l : ℝ) * (|factorialCumulant μ l| / (1 - α ^ l)) := by
  have hk_int := (factorialCumulant_kStepInnovationLaw hα0 hα1 μ hμ hs k).1
  rw [countCumulant_eq_sum_stirlingSecond_factorialCumulant hk_int]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hls : l ≤ s := (Finset.mem_Icc.mp hl).2
  have hμl : Integrable (fun x : ℕ ↦ (x : ℝ) ^ l) μ :=
    integrable_pow_natCast_of_le hls hμ
  rw [(factorialCumulant_kStepInnovationLaw hα0 hα1 μ hμl hl1 k).2]
  have hαl_lt1 : α ^ l < 1 := pow_lt_one₀ hα0.le hα1 (Nat.pos_iff_ne_zero.mp hl1)
  have hgeom : ∑ j ∈ Finset.range k, (α ^ l) ^ j ≤ (1 - α ^ l)⁻¹ := by
    calc ∑ j ∈ Finset.range k, (α ^ l) ^ j ≤ ∑' j : ℕ, (α ^ l) ^ j :=
          (summable_geometric_of_lt_one (pow_nonneg hα0.le l) hαl_lt1).sum_le_tsum _
            fun _ _ ↦ pow_nonneg (pow_nonneg hα0.le l) _
      _ = (1 - α ^ l)⁻¹ := tsum_geometric_of_lt_one (pow_nonneg hα0.le l) hαl_lt1
  have hfac_le : (∑ j ∈ Finset.range k, (α ^ l) ^ j) * factorialCumulant μ l ≤
      |factorialCumulant μ l| / (1 - α ^ l) := by
    rw [div_eq_mul_inv, mul_comm]
    exact mul_le_mul (le_abs_self _) hgeom
      (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (pow_nonneg hα0.le l) _) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_left hfac_le (Nat.cast_nonneg _)

/-- Polynomial moment inheritance for `backwardStationaryLaw α μ`: if `μ` has finite $m$-th
moment (`1 ≤ m`), then `backwardStationaryLaw α μ` also has finite $m$-th moment. -/
theorem integrable_pow_backwardStationaryLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {m : ℕ} (hm1 : 1 ≤ m)
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ m) μ) :
    Integrable (fun x : ℕ ↦ (x : ℝ) ^ m) (backwardStationaryLaw α μ) := by
  have hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa only [pow_one] using integrable_pow_natCast_of_le (j := 1) hm1 hμ
  have _ : IsProbabilityMeasure (backwardStationaryLaw α μ) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ hμ1
  let K_order : ℕ → ℝ := fun s ↦ max
    (∑ l ∈ Finset.Icc 1 s,
      (Nat.stirlingSecond s l : ℝ) * (|factorialCumulant μ l| / (1 - α ^ l))) 0
  have hunif_mom : ∀ j ≤ m, ∃ C : ℝ, ∀ k : ℕ,
      ∫ x : ℕ, (x : ℝ) ^ j ∂(kStepInnovationLaw α μ k) ≤ C := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjm
      rcases eq_or_ne j 0 with rfl | hj0
      · refine ⟨1, fun k ↦ ?_⟩
        simp
      have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have hμj : Integrable (fun x : ℕ ↦ (x : ℝ) ^ j) μ :=
        integrable_pow_natCast_of_le hjm hμ
      choose C_prev hC_prev using fun (i : {i : ℕ // i < j}) ↦
        ih i.1 i.2 (i.2.le.trans hjm)
      refine ⟨∑ i ∈ (Finset.range j).attach,
        ((j - 1).choose i.1 : ℝ) * K_order (j - i.1) *
          max (C_prev ⟨i.1, Finset.mem_range.mp i.2⟩) 0,
        fun k ↦ ?_⟩
      have hk_int := (factorialCumulant_kStepInnovationLaw hα0 hα1 μ hμj hj1 k).1
      have hmom_eq : ∫ x : ℕ, (x : ℝ) ^ j ∂(kStepInnovationLaw α μ k) =
          moment (fun x : ℕ ↦ (x : ℝ)) j (kStepInnovationLaw α μ k) := by
        rw [moment_def]
        rfl
      rw [hmom_eq, moment_natCast_eq_sum_choose_countCumulant hj1 hk_int]
      have h_attach :
          (∑ i ∈ Finset.range j,
            ((j - 1).choose i : ℝ) * countCumulant (kStepInnovationLaw α μ k) (j - i) *
              moment (fun x : ℕ ↦ (x : ℝ)) i (kStepInnovationLaw α μ k)) =
          ∑ i ∈ (Finset.range j).attach,
            ((j - 1).choose i.1 : ℝ) * countCumulant (kStepInnovationLaw α μ k) (j - i.1) *
              moment (fun x : ℕ ↦ (x : ℝ)) i.1 (kStepInnovationLaw α μ k) :=
        (Finset.sum_attach (Finset.range j) _).symm
      rw [h_attach]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi_lt : i.1 < j := Finset.mem_range.mp i.2
      have hji1 : 1 ≤ j - i.1 := by omega
      have hμ_ji : Integrable (fun x : ℕ ↦ (x : ℝ) ^ (j - i.1)) μ :=
        integrable_pow_natCast_of_le (by omega) hμ
      have hK_le : countCumulant (kStepInnovationLaw α μ k) (j - i.1) ≤ K_order (j - i.1) :=
        (countCumulant_kStepInnovationLaw_le hα0 hα1 μ hμ_ji hji1 k).trans (le_max_left _ _)
      have hM_nn : 0 ≤ moment (fun x : ℕ ↦ (x : ℝ)) i.1 (kStepInnovationLaw α μ k) := by
        rw [moment_def]
        exact integral_nonneg fun x ↦ pow_nonneg (Nat.cast_nonneg x) _
      have hM_le : moment (fun x : ℕ ↦ (x : ℝ)) i.1 (kStepInnovationLaw α μ k) ≤
          max (C_prev ⟨i.1, hi_lt⟩) 0 := by
        rw [moment_def]
        exact (hC_prev ⟨i.1, hi_lt⟩ k).trans (le_max_left _ _)
      have hprod_le : countCumulant (kStepInnovationLaw α μ k) (j - i.1) *
          moment (fun x : ℕ ↦ (x : ℝ)) i.1 (kStepInnovationLaw α μ k) ≤
          K_order (j - i.1) * max (C_prev ⟨i.1, hi_lt⟩) 0 :=
        mul_le_mul hK_le hM_le hM_nn (le_max_right _ _)
      calc ((j - 1).choose i.1 : ℝ) * countCumulant (kStepInnovationLaw α μ k) (j - i.1) *
            moment (fun x : ℕ ↦ (x : ℝ)) i.1 (kStepInnovationLaw α μ k)
          = ((j - 1).choose i.1 : ℝ) * (countCumulant (kStepInnovationLaw α μ k) (j - i.1) *
              moment (fun x : ℕ ↦ (x : ℝ)) i.1 (kStepInnovationLaw α μ k)) := by ring
        _ ≤ ((j - 1).choose i.1 : ℝ) *
              (K_order (j - i.1) * max (C_prev ⟨i.1, hi_lt⟩) 0) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
        _ = ((j - 1).choose i.1 : ℝ) * K_order (j - i.1) * max (C_prev ⟨i.1, hi_lt⟩) 0 := by
            ring
  obtain ⟨C, hC⟩ := hunif_mom m le_rfl
  have hs_mul : Summable (fun x : ℕ ↦ (backwardStationaryLaw α μ).real {x} * (x : ℝ) ^ m) := by
    refine summable_of_sum_range_le (c := max C 0)
      (fun x ↦ mul_nonneg measureReal_nonneg (pow_nonneg (Nat.cast_nonneg x) m)) fun N ↦ ?_
    have hlim : Tendsto
        (fun k : ℕ ↦ ∑ x ∈ Finset.range N, (kStepInnovationLaw α μ k).real {x} * (x : ℝ) ^ m)
        atTop
        (𝓝 (∑ x ∈ Finset.range N, (backwardStationaryLaw α μ).real {x} * (x : ℝ) ^ m)) :=
      tendsto_finsetSum (Finset.range N) fun x _ ↦
        (tendsto_kStepInnovationLaw_real_singleton hα0 hα1 μ hμ1 x).mul_const _
    refine le_of_tendsto hlim (Eventually.of_forall fun k ↦ ?_)
    have hk_int := (factorialCumulant_kStepInnovationLaw hα0 hα1 μ hμ hm1 k).1
    have hsum_k : Summable (fun x : ℕ ↦ (kStepInnovationLaw α μ k).real {x} * (x : ℝ) ^ m) := by
      have hs := summable_measureReal_mul_norm_of_integrable hk_int
      refine hs.congr fun x ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg x) m)]
    calc ∑ x ∈ Finset.range N, (kStepInnovationLaw α μ k).real {x} * (x : ℝ) ^ m
        ≤ ∑' x : ℕ, (kStepInnovationLaw α μ k).real {x} * (x : ℝ) ^ m :=
          hsum_k.sum_le_tsum (Finset.range N) fun x _ ↦
            mul_nonneg measureReal_nonneg (pow_nonneg (Nat.cast_nonneg x) m)
      _ = ∫ x : ℕ, (x : ℝ) ^ m ∂(kStepInnovationLaw α μ k) := by
          rw [integral_countable hk_int]
          rfl
      _ ≤ C := hC k
      _ ≤ max C 0 := le_max_left _ _
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_countable']
  have hterm : ∀ x : ℕ, ‖(x : ℝ) ^ m‖ₑ * backwardStationaryLaw α μ {x} =
      ENNReal.ofReal ((backwardStationaryLaw α μ).real {x} * (x : ℝ) ^ m) := by
    intro x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg x) m),
      ← ofReal_measureReal, ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg x) m), mul_comm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun x ↦ mul_nonneg measureReal_nonneg (pow_nonneg (Nat.cast_nonneg x) m)) hs_mul]
  exact ENNReal.ofReal_lt_top

/-- **Theorem 2(3)** (`\label{factmom_gen}`, `\label{cumfaccum_2}`):
For `α ∈ (0, 1)`, `r ≥ 1`, and a probability measure `μ` with finite $r$-th moment,
`backwardStationaryLaw α μ` has finite $r$-th moment and satisfies:
- `factorialCumulant (backwardStationaryLaw α μ) r = factorialCumulant μ r / (1 - α ^ r)`
- `countCumulant (backwardStationaryLaw α μ) r =
   ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) * (factorialCumulant μ j / (1 - α ^ j))`. -/
theorem theorem_2_factorialCumulant_and_countCumulant {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (backwardStationaryLaw α μ) ∧
    factorialCumulant (backwardStationaryLaw α μ) r = factorialCumulant μ r / (1 - α ^ r) ∧
    countCumulant (backwardStationaryLaw α μ) r =
      ∑ j ∈ Finset.Icc 1 r,
        (Nat.stirlingSecond r j : ℝ) * (factorialCumulant μ j / (1 - α ^ j)) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa only [pow_one] using integrable_pow_natCast_of_le (j := 1) hr hμ
  obtain ⟨hprob, _, _, hself⟩ := theorem_1_backwardStationaryLaw hα0 hα1 μ hμ1
  have hν_int : Integrable (fun x : ℕ ↦ (x : ℝ) ^ r) (backwardStationaryLaw α μ) :=
    integrable_pow_backwardStationaryLaw hα0 hα1 μ hr hμ
  have hconv_eq : ((binomialThinKernel α) ∘ₘ (backwardStationaryLaw α μ)) ∗ μ =
      backwardStationaryLaw α μ := by
    refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
    have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
    rw [Measure.pgf_conv_of_abs_le_one _ _ hz1, pgf_comp_binomialThinKernel hα _ hz1,
      ← hself z ⟨hz.1.le, hz.2.le⟩]
  have hthin := factorialCumulant_of_pgf_comp_affine hν_int hα hr fun z hz ↦
    pgf_comp_binomialThinKernel hα (backwardStationaryLaw α μ)
      (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
  have hfac_add : factorialCumulant (backwardStationaryLaw α μ) r =
      α ^ r * factorialCumulant (backwardStationaryLaw α μ) r + factorialCumulant μ r := by
    calc factorialCumulant (backwardStationaryLaw α μ) r
        = factorialCumulant (((binomialThinKernel α) ∘ₘ (backwardStationaryLaw α μ)) ∗ μ) r := by
            rw [hconv_eq]
      _ = factorialCumulant ((binomialThinKernel α) ∘ₘ (backwardStationaryLaw α μ)) r +
            factorialCumulant μ r := factorialCumulant_conv hthin.1 hμ
      _ = α ^ r * factorialCumulant (backwardStationaryLaw α μ) r + factorialCumulant μ r := by
            rw [hthin.2]
  have h1αr : 1 - α ^ r ≠ 0 :=
    (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.pos_iff_ne_zero.mp hr))).ne'
  have hfac_eq : factorialCumulant (backwardStationaryLaw α μ) r =
      factorialCumulant μ r / (1 - α ^ r) := by
    rw [eq_div_iff h1αr]
    linarith
  have hcnt_eq : countCumulant (backwardStationaryLaw α μ) r =
      ∑ j ∈ Finset.Icc 1 r,
        (Nat.stirlingSecond r j : ℝ) * (factorialCumulant μ j / (1 - α ^ j)) := by
    rw [countCumulant_eq_sum_stirlingSecond_factorialCumulant hν_int]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
    have hμj : Integrable (fun k : ℕ ↦ (k : ℝ) ^ j) μ :=
      integrable_pow_natCast_of_le hjr hμ
    have hthin_j := factorialCumulant_of_pgf_comp_affine
      (integrable_pow_backwardStationaryLaw hα0 hα1 μ hj1 hμj) hα hj1 fun z hz ↦
        pgf_comp_binomialThinKernel hα (backwardStationaryLaw α μ)
          (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
    have hfac_add_j : factorialCumulant (backwardStationaryLaw α μ) j =
        α ^ j * factorialCumulant (backwardStationaryLaw α μ) j + factorialCumulant μ j := by
      calc factorialCumulant (backwardStationaryLaw α μ) j
          = factorialCumulant (((binomialThinKernel α) ∘ₘ (backwardStationaryLaw α μ)) ∗ μ) j := by
              rw [hconv_eq]
        _ = factorialCumulant ((binomialThinKernel α) ∘ₘ (backwardStationaryLaw α μ)) j +
              factorialCumulant μ j := factorialCumulant_conv hthin_j.1 hμj
        _ = α ^ j * factorialCumulant (backwardStationaryLaw α μ) j + factorialCumulant μ j := by
              rw [hthin_j.2]
    have h1αj : 1 - α ^ j ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (Nat.pos_iff_ne_zero.mp hj1))).ne'
    have hfac_j : factorialCumulant (backwardStationaryLaw α μ) j =
        factorialCumulant μ j / (1 - α ^ j) := by
      rw [eq_div_iff h1αj]
      linarith
    rw [hfac_j]
  exact ⟨hν_int, hfac_eq, hcnt_eq⟩

/-- **Theorem 3** (`\label{varphi_thm3}`): Every innovation probability measure `μ_ε` on `ℕ`
with finite first moment (`∫ k, (k : ℝ) ∂μ_ε < ∞`) gives rise to a stationary INAR(1) process
`{X_t}` with stationary marginal law `backwardStationaryLaw α μ_ε` and marginal PGF
`∏' i : ℕ, pgf id μ_ε (1 - α ^ i + α ^ i * z)` on `[-1, 1]`. -/
theorem theorem_3_stationary_inar1_backward {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ_ε : Measure ℕ) [IsProbabilityMeasure μ_ε] (hε : Integrable (fun k : ℕ ↦ (k : ℝ)) μ_ε) :
    IsProbabilityMeasure (backwardStationaryLaw α μ_ε) ∧
    MeasurePreserving (shift ℕ)
      (markovChainLaw (backwardStationaryLaw α μ_ε) (inar1Kernel α μ_ε))
      (markovChainLaw (backwardStationaryLaw α μ_ε) (inar1Kernel α μ_ε)) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℕ),
      IsProbabilityMeasure P ∧ IsINAR1Process α μ_ε X P ∧
      (∀ t : ℕ, HasLaw (X t) (backwardStationaryLaw α μ_ε) P) ∧
      (∀ t : ℕ, ∀ z ∈ Set.Icc (-1 : ℝ) 1,
        HasProd (fun i : ℕ ↦ pgf id μ_ε (1 - α ^ i + α ^ i * z)) (pgf (X t) P z)) := by
  obtain ⟨hprob, _, hprod, hself⟩ := theorem_1_backwardStationaryLaw hα0 hα1 μ_ε hε
  obtain ⟨hmp, _, Ω, mΩ, P, X, hP, hinar, hlaw⟩ :=
    proposition_1_stationary_inar1 hα0 hα1 (backwardStationaryLaw α μ_ε) μ_ε
      (fun z hz ↦ hself z ⟨by linarith [hz.1], hz.2⟩)
  refine ⟨hprob, hmp, Ω, mΩ, P, X, hP, hinar, hlaw, fun t z hz ↦ ?_⟩
  have hp_eq : pgf (X t) P z = pgf id (backwardStationaryLaw α μ_ε) z := by
    rw [← pgf_map (hlaw t).aemeasurable, (hlaw t).map_eq]
  rw [hp_eq]
  exact hprod z hz

/-- **Remark 2** (`\label{alt_cumfaccum}`): Series decomposition of the factorial and ordinary
cumulants of `backwardStationaryLaw α μ` into the cumulants of the thinned innovation laws
`(binomialThinKernel (α ^ i)) ∘ₘ μ`. -/
theorem remark_2_hasSum_cumulants {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] {r : ℕ} (hr : 1 ≤ r)
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) μ) :
    HasSum (fun i : ℕ ↦ factorialCumulant ((binomialThinKernel (α ^ i)) ∘ₘ μ) r)
      (factorialCumulant (backwardStationaryLaw α μ) r) ∧
    HasSum (fun i : ℕ ↦ countCumulant ((binomialThinKernel (α ^ i)) ∘ₘ μ) r)
      (countCumulant (backwardStationaryLaw α μ) r) := by
  obtain ⟨_, hfac_eq, hcnt_eq⟩ := theorem_2_factorialCumulant_and_countCumulant hα0 hα1 μ hr hμ
  have hfac_term : ∀ i : ℕ,
      factorialCumulant ((binomialThinKernel (α ^ i)) ∘ₘ μ) r =
        factorialCumulant μ r * (α ^ r) ^ i := by
    intro i
    have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le i, pow_le_one₀ hα0.le hα1.le⟩
    have hthin := factorialCumulant_of_pgf_comp_affine hμ hαi hr fun z hz ↦
      pgf_comp_binomialThinKernel hαi μ (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
    rw [hthin.2, ← pow_mul, mul_comm i r, pow_mul, mul_comm]
  have hαr_lt1 : α ^ r < 1 := pow_lt_one₀ hα0.le hα1 (Nat.pos_iff_ne_zero.mp hr)
  have hhas_fac : HasSum (fun i : ℕ ↦ factorialCumulant ((binomialThinKernel (α ^ i)) ∘ₘ μ) r)
      (factorialCumulant (backwardStationaryLaw α μ) r) := by
    simp_rw [hfac_term]
    rw [hfac_eq, div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (pow_nonneg hα0.le r) hαr_lt1).mul_left _
  have hcnt_term : ∀ i : ℕ,
      countCumulant ((binomialThinKernel (α ^ i)) ∘ₘ μ) r =
        ∑ j ∈ Finset.Icc 1 r,
          (Nat.stirlingSecond r j : ℝ) * (factorialCumulant μ j * (α ^ j) ^ i) := by
    intro i
    have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le i, pow_le_one₀ hα0.le hα1.le⟩
    have hthin := factorialCumulant_of_pgf_comp_affine hμ hαi hr fun z hz ↦
      pgf_comp_binomialThinKernel hαi μ (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
    rw [countCumulant_eq_sum_stirlingSecond_factorialCumulant hthin.1]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjr : j ≤ r := (Finset.mem_Icc.mp hj).2
    have hμj : Integrable (fun k : ℕ ↦ (k : ℝ) ^ j) μ :=
      integrable_pow_natCast_of_le hjr hμ
    have hthin_j := factorialCumulant_of_pgf_comp_affine hμj hαi hj1 fun z hz ↦
      pgf_comp_binomialThinKernel hαi μ (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
    rw [hthin_j.2, ← pow_mul, mul_comm i j, pow_mul]
    ring
  have hhas_cnt : HasSum (fun i : ℕ ↦ countCumulant ((binomialThinKernel (α ^ i)) ∘ₘ μ) r)
      (countCumulant (backwardStationaryLaw α μ) r) := by
    simp_rw [hcnt_term]
    rw [hcnt_eq]
    refine hasSum_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hαj_lt1 : α ^ j < 1 := pow_lt_one₀ hα0.le hα1 (Nat.pos_iff_ne_zero.mp hj1)
    have h1 := ((hasSum_geometric_of_lt_one (pow_nonneg hα0.le j) hαj_lt1).mul_left
      (factorialCumulant μ j)).mul_left (Nat.stirlingSecond r j : ℝ)
    have hval : (Nat.stirlingSecond r j : ℝ) * (factorialCumulant μ j * (1 - α ^ j)⁻¹) =
        (Nat.stirlingSecond r j : ℝ) * (factorialCumulant μ j / (1 - α ^ j)) := by
      rw [div_eq_mul_inv]
    rw [← hval]
    exact h1
  exact ⟨hhas_fac, hhas_cnt⟩

/-- **Remark 3** (`\label{mean_var}`): Mean, variance, and underdispersion equivalence for
`backwardStationaryLaw α μ` when `α ∈ (0, 1)` and `μ` has finite second moment:
- `countMean (backwardStationaryLaw α μ) = countMean μ / (1 - α)`
- `countVariance (backwardStationaryLaw α μ) = (countVariance μ + α * countMean μ) / (1 - α ^ 2)`
- `IsUnderdispersed (backwardStationaryLaw α μ) ↔ IsUnderdispersed μ`. -/
theorem remark_3_mean_variance_underdispersed {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (hμ2 : Integrable (fun k : ℕ ↦ (k : ℝ) ^ 2) μ) :
    countMean (backwardStationaryLaw α μ) = countMean μ / (1 - α) ∧
    countVariance (backwardStationaryLaw α μ) =
      (countVariance μ + α * countMean μ) / (1 - α ^ 2) ∧
    (IsUnderdispersed (backwardStationaryLaw α μ) ↔ IsUnderdispersed μ) := by
  have hμ1 : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    simpa only [pow_one] using integrable_pow_natCast_of_le (j := 1) (by decide) hμ2
  have hprob : IsProbabilityMeasure (backwardStationaryLaw α μ) :=
    isProbabilityMeasure_backwardStationaryLaw hα0 hα1 μ hμ1
  obtain ⟨_, hfac1, _⟩ := theorem_2_factorialCumulant_and_countCumulant hα0 hα1 μ le_rfl
    (by simpa only [pow_one] using hμ1)
  obtain ⟨hν2, hfac2, _⟩ := theorem_2_factorialCumulant_and_countCumulant hα0 hα1 μ (by decide) hμ2
  have hν1 : Integrable (fun x : ℕ ↦ (x : ℝ)) (backwardStationaryLaw α μ) := by
    simpa only [pow_one] using integrable_pow_natCast_of_le (j := 1) (by decide) hν2
  rw [pow_one] at hfac1
  rw [factorialCumulant_one hν1, factorialCumulant_one hμ1] at hfac1
  rw [factorialCumulant_two hν2, factorialCumulant_two hμ2] at hfac2
  have hmean : countMean (backwardStationaryLaw α μ) = countMean μ / (1 - α) := by
    simpa only [countMean_def] using hfac1
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have h1α2_pos : 0 < 1 - α ^ 2 := sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))
  have h1α2 : 1 - α ^ 2 ≠ 0 := h1α2_pos.ne'
  have hvar : countVariance (backwardStationaryLaw α μ) =
      (countVariance μ + α * countMean μ) / (1 - α ^ 2) := by
    have hmean_mul : countMean (backwardStationaryLaw α μ) * (1 - α) = countMean μ :=
      (eq_div_iff h1α).mp hmean
    rw [countMean_def, countMean_def] at hmean_mul
    rw [countVariance_def, countVariance_def, countMean_def]
    rw [eq_div_iff h1α2] at hfac2 ⊢
    nlinarith
  have hund : IsUnderdispersed (backwardStationaryLaw α μ) ↔ IsUnderdispersed μ := by
    rw [isUnderdispersed_iff_factorialCumulant_two_neg hν2,
      isUnderdispersed_iff_factorialCumulant_two_neg hμ2,
      factorialCumulant_two hν2, factorialCumulant_two hμ2, hfac2,
      div_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · linarith
      · exact hneg
    · intro hneg
      exact Or.inr ⟨hneg, h1α2_pos⟩
  exact ⟨hmean, hvar, hund⟩

end BackwardApproach

end Papers.arxiv_2103_10471
