module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Emad-Eldin A. A. Aly and Nadjib Bouzar, "Stationary underdispersed INAR(1) models based on the
   backward approach", arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2103_10471.Foundations
public import Papers.arxiv_2103_10471.InnovationLaws

import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Stationary INAR(1) Models with Logarithmic Innovations (Section 3)

Formalization of Section 3 (`main.tex` lines 460–656) of Emad-Eldin A. A. Aly and Nadjib Bouzar,
*Stationary underdispersed INAR(1) models based on the backward approach* (`arXiv:2103.10471v1`),
under standard Lean axioms:

1. **Lemma 1 (`\label{pmf_fri_log}`, `\label{pmf_finite_mix_log}`, `\label{mix_prob_log}`)**:
   Thinned parameters `logThinnedParam`, zero weights `logThinnedZeroWeight`, two-component
   mixture law of `(binomialThinKernel (α ^ i)) ∘ₘ logarithmicSeriesMeasure p`, and finite-mixture
   decomposition of `kStepInnovationLaw α (logarithmicSeriesMeasure p) k`.
2. **Theorem 4 (`\label{pgf_inar1_log}`)**:
   Stationary INAR(1) process with `logarithmicSeriesMeasure p` innovations, finite-mixture PMF
   limit to `backwardStationaryLaw α (logarithmicSeriesMeasure p)`, and infinite-product PGF.
3. **Section 3 properties (`main.tex` lines 594–656)**:
   1-step transitions, $k$-step conditional PGF and mixture law, marginal mean/variance, sharp
   underdispersion `p < 1 - Real.exp (-1)`, and the cumulant–moment pipeline.

## Main declarations

- Parameters/convolutions: `logThinnedParam`, `logThinnedZeroWeight`, `finsetConv`, `logMixWeight`.
- Lemma 1: `lemma_1_comp_binomialThinKernel_logarithmicSeriesMeasure`,
  `lemma_1_comp_binomialThinKernel_log_real_singleton`,
  `lemma_1_kStepInnovationLaw_eq_sum_powerset`, `lemma_1_kStepInnovationLaw_eq_finite_mixture`,
  `lemma_1_kStepInnovationLaw_real_singleton`.
- Theorem 4: `theorem_4_marginal_pmf_limit`, `theorem_4_hasProd_pgf`,
  `theorem_4_stationary_inar1_logarithmic`, `theorem_4_of_stationary_isINAR1Process`.
- Properties: `inar1Kernel_logarithmicSeriesMeasure_real_zero`,
  `inar1Kernel_logarithmicSeriesMeasure_real_pos`,
  `pgf_inar1Kernel_pow_logarithmicSeriesMeasure_apply`,
  `inar1Kernel_pow_logarithmicSeriesMeasure_apply`,
  `inar1Kernel_pow_logarithmicSeriesMeasure_apply_eq_mixture`,
  `countMean_backwardStationaryLaw_logarithmicSeriesMeasure`,
  `countVariance_backwardStationaryLaw_logarithmicSeriesMeasure`,
  `isUnderdispersed_backwardStationaryLaw_logarithmic_iff`,
  `countCumulant_logarithmicSeriesMeasure_eq_moment_sub_sum`,
  `factorialCumulant_logarithmic_eq_sum_signedStirlingFirst`,
  `backwardStationaryLaw_logarithmic_cumulant_moment_pipeline` (in `Papers.arxiv_2103_10471`).

## Source correspondence & errata

- `main.tex` (`arXiv:2103.10471v1`, Section 3, lines 500–656). Line
  599 writes $\min(l, k - 1)$, which is $-1$ at $k = 0$ and gives `0`; this file splits `k = 0`
  and `1 ≤ k`.
-/

public section

namespace Papers.arxiv_2103_10471

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

/-! ### Thinned logarithmic parameters and finite convolutions -/

section ParametersAndFinsetConv

/-- Thinned logarithmic parameter `q_i = p * α^i / (1 - p * (1 - α^i))` (Lemma 1). -/
noncomputable def logThinnedParam (α p : ℝ) (i : ℕ) : ℝ := p * α ^ i / (1 - p * (1 - α ^ i))

theorem logThinnedParam_def (α p : ℝ) (i : ℕ) :
    logThinnedParam α p i = p * α ^ i / (1 - p * (1 - α ^ i)) := by unfold logThinnedParam; rfl

@[simp, grind =]
theorem logThinnedParam_zero (α p : ℝ) : logThinnedParam α p 0 = p := by simp [logThinnedParam_def]

private lemma one_sub_mul_one_sub_pow_pos {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p) (hp1 : p < 1)
    (i : ℕ) : 0 < 1 - p * (1 - α ^ i) := by nlinarith [pow_nonneg hα0.le i]

/-- For `α, p ∈ (0, 1)`, `0 < logThinnedParam α p i`. -/
theorem logThinnedParam_pos {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    0 < logThinnedParam α p i := by
  rw [logThinnedParam_def]
  exact div_pos (mul_pos hp0 (pow_pos hα0 i)) (one_sub_mul_one_sub_pow_pos hα0 hp0 hp1 i)

/-- For `0 < α` and `p ∈ (0, 1)`, `logThinnedParam α p i < 1`. -/
theorem logThinnedParam_lt_one {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    logThinnedParam α p i < 1 := by
  rw [logThinnedParam_def, div_lt_one (one_sub_mul_one_sub_pow_pos hα0 hp0 hp1 i)]; linarith

/-- Closed form `1 - q_i = (1 - p) / (1 - p * (1 - α^i))`. -/
theorem one_sub_logThinnedParam {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    1 - logThinnedParam α p i = (1 - p) / (1 - p * (1 - α ^ i)) := by
  have hden := (one_sub_mul_one_sub_pow_pos hα0 hp0 hp1 i).ne'
  rw [logThinnedParam_def]; field_simp; ring

/-- Zero-atom weight `b_i = 1 - log (1 - q_i) / log (1 - p)` (Lemma 1). -/
noncomputable def logThinnedZeroWeight (α p : ℝ) (i : ℕ) : ℝ :=
  1 - Real.log (1 - logThinnedParam α p i) / Real.log (1 - p)

theorem logThinnedZeroWeight_def (α p : ℝ) (i : ℕ) :
    logThinnedZeroWeight α p i = 1 - Real.log (1 - logThinnedParam α p i) / Real.log (1 - p) := by
  unfold logThinnedZeroWeight; rfl

/-- At `i = 0`, `logThinnedZeroWeight α p 0 = 0` for `p ∈ (0, 1)`. -/
theorem logThinnedZeroWeight_zero {α p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    logThinnedZeroWeight α p 0 = 0 := by
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  rw [logThinnedZeroWeight_def, logThinnedParam_zero, div_self hlog, sub_self]

/-- Ratio form `b_i = log (1 - p * (1 - α^i)) / log (1 - p)`. -/
theorem logThinnedZeroWeight_eq_div {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    logThinnedZeroWeight α p i = Real.log (1 - p * (1 - α ^ i)) / Real.log (1 - p) := by
  have hden := (one_sub_mul_one_sub_pow_pos hα0 hp0 hp1 i).ne'
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg h1p (by linarith)).ne
  rw [logThinnedZeroWeight_def, one_sub_logThinnedParam hα0 hp0 hp1 i, Real.log_div h1p.ne' hden]
  field_simp; ring

/-- Complement weight `1 - b_i = log (1 - q_i) / log (1 - p)`. -/
theorem one_sub_logThinnedZeroWeight_eq (α p : ℝ) (i : ℕ) :
    1 - logThinnedZeroWeight α p i = Real.log (1 - logThinnedParam α p i) / Real.log (1 - p) := by
  rw [logThinnedZeroWeight_def]; ring

/-- Nonnegativity `0 ≤ logThinnedZeroWeight α p i` for `α, p ∈ (0, 1)`. -/
theorem logThinnedZeroWeight_nonneg {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (i : ℕ) : 0 ≤ logThinnedZeroWeight α p i := by
  rw [logThinnedZeroWeight_eq_div hα0 hp0 hp1 i]
  refine div_nonneg_of_nonpos (Real.log_nonpos (one_sub_mul_one_sub_pow_pos hα0 hp0 hp1 i).le ?_)
    (Real.log_neg (sub_pos.mpr hp1) (by linarith)).le
  nlinarith [pow_nonneg hα0.le i, pow_le_one₀ (n := i) hα0.le hα1.le]

/-- Strict upper bound `logThinnedZeroWeight α p i < 1` for `α, p ∈ (0, 1)`. -/
theorem logThinnedZeroWeight_lt_one {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    logThinnedZeroWeight α p i < 1 := by
  rw [logThinnedZeroWeight_eq_div hα0 hp0 hp1 i,
    div_lt_one_of_neg (Real.log_neg (sub_pos.mpr hp1) (by linarith))]
  exact Real.log_lt_log (sub_pos.mpr hp1) (by nlinarith [pow_pos hα0 i])

/-- Finite additive convolution of a `Finset ℕ`-indexed family of measures on `ℕ` in ascending
index order, with empty convolution `Measure.dirac 0`. -/
noncomputable def finsetConv (S : Finset ℕ) (μ : ℕ → Measure ℕ) : Measure ℕ :=
  (S.sort (· ≤ ·)).foldr (fun j acc ↦ μ j ∗ acc) (Measure.dirac 0)

theorem finsetConv_def (S : Finset ℕ) (μ : ℕ → Measure ℕ) :
    finsetConv S μ = (S.sort (· ≤ ·)).foldr (fun j acc ↦ μ j ∗ acc) (Measure.dirac 0) := by
  unfold finsetConv; rfl

@[simp, grind =]
theorem finsetConv_empty (μ : ℕ → Measure ℕ) : finsetConv ∅ μ = Measure.dirac 0 := by
  simp [finsetConv_def]

private lemma isProb_foldr_conv (μ : ℕ → Measure ℕ) : ∀ l : List ℕ,
    (∀ j ∈ l, IsProbabilityMeasure (μ j)) →
    IsProbabilityMeasure (l.foldr (fun j acc ↦ μ j ∗ acc) (Measure.dirac 0))
  | [], _ => by simp only [List.foldr_nil]; infer_instance
  | j :: l, hl => by
    have hm := hl j (by simp); have hl' := isProb_foldr_conv μ l fun i hi ↦ hl i (by simp [hi])
    simp only [List.foldr_cons]; infer_instance

private lemma isFin_foldr_conv (μ : ℕ → Measure ℕ) : ∀ l : List ℕ,
    (∀ j ∈ l, IsFiniteMeasure (μ j)) →
    IsFiniteMeasure (l.foldr (fun j acc ↦ μ j ∗ acc) (Measure.dirac 0))
  | [], _ => by simp only [List.foldr_nil]; infer_instance
  | j :: l, hl => by
    have hm := hl j (by simp); have hl' := isFin_foldr_conv μ l fun i hi ↦ hl i (by simp [hi])
    simp only [List.foldr_cons]; infer_instance

private lemma sfinite_foldr_conv (μ : ℕ → Measure ℕ) : ∀ l : List ℕ,
    (∀ j ∈ l, SFinite (μ j)) → SFinite (l.foldr (fun j acc ↦ μ j ∗ acc) (Measure.dirac 0))
  | [], _ => by simp only [List.foldr_nil]; infer_instance
  | j :: l, hl => by
    have hm := hl j (by simp); have hl' := sfinite_foldr_conv μ l fun i hi ↦ hl i (by simp [hi])
    simp only [List.foldr_cons]; infer_instance

private lemma foldr_conv_perm (μ : ℕ → Measure ℕ) {l₁ l₂ : List ℕ} (hp : l₁.Perm l₂)
    (hμ : ∀ j ∈ l₁, SFinite (μ j)) : l₁.foldr (fun j acc ↦ μ j ∗ acc) (Measure.dirac 0) =
      l₂.foldr (fun j acc ↦ μ j ∗ acc) (Measure.dirac 0) := by
  induction hp with
  | nil => rfl
  | @cons x l₁ l₂ hp ih => simp only [List.foldr_cons]; rw [ih fun j hj ↦ hμ j (by simp [hj])]
  | @swap x y l =>
    have hx := hμ x (by simp); have hy := hμ y (by simp)
    have hl := sfinite_foldr_conv μ l fun j hj ↦ hμ j (by simp [hj])
    simp only [List.foldr_cons]
    rw [← Measure.conv_assoc, Measure.conv_comm (μ y), Measure.conv_assoc]
  | @trans l₁ l₂ l₃ hp₁ _ ih₁ ih₂ => exact (ih₁ hμ).trans (ih₂ fun j hj ↦ hμ j (hp₁.symm.subset hj))

/-- `finsetConv S μ` is a probability measure whenever each `μ j` (`j ∈ S`) is one. -/
theorem isProbabilityMeasure_finsetConv (S : Finset ℕ) (μ : ℕ → Measure ℕ)
    (hμ : ∀ j ∈ S, IsProbabilityMeasure (μ j)) : IsProbabilityMeasure (finsetConv S μ) := by
  rw [finsetConv_def]
  exact isProb_foldr_conv μ (S.sort (· ≤ ·)) fun j hj ↦ hμ j ((Finset.mem_sort (· ≤ ·)).mp hj)

/-- Insertion law for `finsetConv` on `SFinite` measures. -/
theorem finsetConv_insert {S : Finset ℕ} {j : ℕ} (hj : j ∉ S) (μ : ℕ → Measure ℕ)
    (hμ : ∀ i ∈ insert j S, SFinite (μ i)) : finsetConv (insert j S) μ = μ j ∗ finsetConv S μ := by
  have hperm : ((insert j S).sort (· ≤ ·)).Perm (j :: S.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup ((insert j S).sort_nodup (· ≤ ·))
      (List.nodup_cons.mpr ⟨by simp [Finset.mem_sort, hj], S.sort_nodup (· ≤ ·)⟩)).mpr
      fun x ↦ by simp [Finset.mem_sort]
  rw [finsetConv_def, foldr_conv_perm μ hperm fun i hi ↦ hμ i ((Finset.mem_sort (· ≤ ·)).mp hi)]
  simp [finsetConv_def]

/-- Probability generating function of `finsetConv S μ` on `[-1, 1]`. -/
theorem pgf_finsetConv (S : Finset ℕ) (μ : ℕ → Measure ℕ)
    (hμ : ∀ j ∈ S, IsFiniteMeasure (μ j)) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (finsetConv S μ) z = ∏ j ∈ S, pgf id (μ j) z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pgf_def]
  | @insert j S hj ih =>
    have hmj := hμ j (Finset.mem_insert_self j S)
    have hS : ∀ i ∈ S, IsFiniteMeasure (μ i) := fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)
    have hSc : IsFiniteMeasure (finsetConv S μ) := by
      rw [finsetConv_def]
      exact isFin_foldr_conv μ (S.sort (· ≤ ·)) fun i hi ↦ hS i ((Finset.mem_sort (· ≤ ·)).mp hi)
    rw [finsetConv_insert hj μ (fun i hi ↦ by have hf := hμ i hi; infer_instance),
      Measure.pgf_conv_of_abs_le_one _ _ hz, ih hS, Finset.prod_insert hj]

/-- Subset mixing weight `C_S` of Lemma 1 (`\label{mix_prob_log}`). -/
noncomputable def logMixWeight (α p : ℝ) (I S : Finset ℕ) : ℝ :=
  (∏ j ∈ I \ S, logThinnedZeroWeight α p j) * (∏ j ∈ S, (1 - logThinnedZeroWeight α p j))

theorem logMixWeight_def (α p : ℝ) (I S : Finset ℕ) : logMixWeight α p I S =
    (∏ j ∈ I \ S, logThinnedZeroWeight α p j) * (∏ j ∈ S, (1 - logThinnedZeroWeight α p j)) := by
  unfold logMixWeight; rfl

/-- Nonnegativity of `logMixWeight α p I S` for `α, p ∈ (0, 1)`. -/
theorem logMixWeight_nonneg {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (I S : Finset ℕ) : 0 ≤ logMixWeight α p I S := by
  rw [logMixWeight_def]
  exact mul_nonneg (Finset.prod_nonneg fun j _ ↦ logThinnedZeroWeight_nonneg hα0 hα1 hp0 hp1 j)
    (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (logThinnedZeroWeight_lt_one hα0 hp0 hp1 j).le)

/-- The mixing weights `logMixWeight α p I S` over `S ∈ I.powerset` sum to `1`. -/
theorem sum_logMixWeight_eq_one (α p : ℝ) (I : Finset ℕ) :
    ∑ S ∈ I.powerset, logMixWeight α p I S = 1 := by
  classical
  have hprod : ∏ j ∈ I, ((1 - logThinnedZeroWeight α p j) + logThinnedZeroWeight α p j) =
      ∑ S ∈ I.powerset, logMixWeight α p I S := by
    rw [Finset.prod_add]; exact Finset.sum_congr rfl fun S _ ↦ by rw [logMixWeight_def, mul_comm]
  rw [← hprod]; exact Finset.prod_eq_one fun j _ ↦ by ring

end ParametersAndFinsetConv

/-! ### Lemma 1: Thinned logarithmic distribution and finite convolution mixture -/

section Lemma1

private lemma isFiniteMeasure_ofReal_smul {μ : Measure ℕ} [IsFiniteMeasure μ] (c : ℝ) :
    IsFiniteMeasure (ENNReal.ofReal c • μ) :=
  ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)⟩

private lemma isFiniteMeasure_finsetSum {ι : Type*} (s : Finset ι) (μ : ι → Measure ℕ)
    (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) : IsFiniteMeasure (∑ i ∈ s, μ i) := by
  classical
  exact Finset.sum_induction _ (fun ν ↦ IsFiniteMeasure ν)
    (fun _ _ ha hb ↦ by have h1 := ha; have h2 := hb; infer_instance) inferInstance hμ

private lemma finsetSum_conv {ι : Type*} (s : Finset ι) (μ : ι → Measure ℕ) (ν : Measure ℕ)
    (hμ : ∀ i ∈ s, IsFiniteMeasure (μ i)) :
    (∑ i ∈ s, μ i) ∗ ν = ∑ i ∈ s, (μ i ∗ ν) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hma := hμ a (Finset.mem_insert_self a s)
    have hms := isFiniteMeasure_finsetSum s μ fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Measure.add_conv, ih fun i hi ↦ hμ i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

private lemma finsetSum_apply_singleton {ι : Type*} (s : Finset ι) (μ : ι → Measure ℕ) (r : ℕ) :
    (∑ i ∈ s, μ i) {r} = ∑ i ∈ s, μ i {r} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma finsetSum_smul_real_singleton {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (ν : ι → Measure ℕ) (hw : ∀ i ∈ s, 0 ≤ w i) (hν : ∀ i ∈ s, IsFiniteMeasure (ν i)) (r : ℕ) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • ν i).real {r} = ∑ i ∈ s, w i * (ν i).real {r} := by
  rw [measureReal_def, finsetSum_apply_singleton]
  have hterm : ∀ i ∈ s, (ENNReal.ofReal (w i) • ν i) {r} =
      ENNReal.ofReal (w i * (ν i).real {r}) := fun i hi ↦ by
    have hfin := hν i hi
    rw [smul_apply, smul_eq_mul, ← ofReal_measureReal, ENNReal.ofReal_mul (hw i hi)]
  have hnn : ∀ i ∈ s, 0 ≤ w i * (ν i).real {r} := fun i hi ↦ mul_nonneg (hw i hi) measureReal_nonneg
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg hnn,
    ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

private lemma pgf_ofReal_smul_add_smul {μ₁ μ₂ : Measure ℕ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (ENNReal.ofReal b₁ • μ₁ + ENNReal.ofReal b₂ • μ₂) z =
      b₁ * pgf id μ₁ z + b₂ * pgf id μ₂ z := by
  have hf1 := isFiniteMeasure_ofReal_smul (μ := μ₁) b₁
  have hf2 := isFiniteMeasure_ofReal_smul (μ := μ₂) b₂
  have hi1 : Integrable (fun k : ℕ ↦ z ^ k) (ENNReal.ofReal b₁ • μ₁) :=
    integrable_pow_of_abs_le_one aemeasurable_id hz
  have hi2 : Integrable (fun k : ℕ ↦ z ^ k) (ENNReal.ofReal b₂ • μ₂) :=
    integrable_pow_of_abs_le_one aemeasurable_id hz
  rw [pgf_def]; dsimp only [id_eq]
  rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure, smul_eq_mul,
    smul_eq_mul, ENNReal.toReal_ofReal hb₁, ENNReal.toReal_ofReal hb₂, ← pgf_def, ← pgf_def]; rfl

private lemma isProb_log_conv_finsetConv {α p : ℝ} (hα0 : 0 < α) (hp0 : 0 < p) (hp1 : p < 1)
    (S : Finset ℕ) : IsProbabilityMeasure ((logarithmicSeriesMeasure p) ∗
      finsetConv S (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have hfc := isProbabilityMeasure_finsetConv S _ fun j _ ↦
    isProbabilityMeasure_logarithmicSeriesMeasure
      (logThinnedParam_pos hα0 hp0 hp1 j) (logThinnedParam_lt_one hα0 hp0 hp1 j)
  infer_instance

/-- Exact PGF formula for `(binomialThinKernel (α ^ i)) ∘ₘ logarithmicSeriesMeasure p` on
`[-1, 1]`. -/
theorem pgf_comp_binomialThinKernel_logarithmicSeriesMeasure {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id ((binomialThinKernel (α ^ i)) ∘ₘ (logarithmicSeriesMeasure p)) z =
      1 - (1 / Real.log (1 - p)) *
        Real.log ((1 - logThinnedParam α p i) / (1 - logThinnedParam α p i * z)) := by
  have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le i, pow_le_one₀ hα0.le hα1.le⟩
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have hw1 : |1 - α ^ i + α ^ i * z| ≤ 1 :=
    abs_le.mpr ⟨by nlinarith [hz.1, hz.2, hαi.1, hαi.2], by nlinarith [hz.1, hz.2, hαi.1, hαi.2]⟩
  have hden := one_sub_mul_one_sub_pow_pos hα0 hp0 hp1 i
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have h1pw : 0 < 1 - p * (1 - α ^ i + α ^ i * z) := by
    have habs : |p * (1 - α ^ i + α ^ i * z)| ≤ p := by
      rw [abs_mul, abs_of_pos hp0]; exact mul_le_of_le_one_right hp0.le hw1
    linarith [(abs_le.mp habs).2]
  have hquot : (1 - logThinnedParam α p i) / (1 - logThinnedParam α p i * z) =
      (1 - p) / (1 - p * (1 - α ^ i + α ^ i * z)) := by
    have h1qz : 1 - logThinnedParam α p i * z =
        (1 - p * (1 - α ^ i + α ^ i * z)) / (1 - p * (1 - α ^ i)) := by
      have hd := hden.ne'; rw [logThinnedParam_def]; field_simp; ring
    rw [one_sub_logThinnedParam hα0 hp0 hp1 i, h1qz, div_div_div_cancel_right₀ hden.ne']
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg h1p (by linarith)).ne
  rw [pgf_comp_binomialThinKernel hαi (logarithmicSeriesMeasure p) (abs_le.mpr hz),
    pgf_logarithmicSeriesMeasure_of_mem_Icc hp0 hp1 (abs_le.mp hw1),
    hquot, Real.log_div h1p.ne' h1pw.ne']; field_simp; ring

/-- **Lemma 1 (Part 1, `\label{pmf_fri_log}`)**:
`(binomialThinKernel (α ^ i)) ∘ₘ (logarithmicSeriesMeasure p)` is the two-component mixture
`b_i • δ_0 + (1 - b_i) • logarithmic(q_i)`. -/
theorem lemma_1_comp_binomialThinKernel_logarithmicSeriesMeasure {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    (binomialThinKernel (α ^ i)) ∘ₘ (logarithmicSeriesMeasure p) =
      ENNReal.ofReal (logThinnedZeroWeight α p i) • Measure.dirac 0 +
        ENNReal.ofReal (1 - logThinnedZeroWeight α p i) •
          logarithmicSeriesMeasure (logThinnedParam α p i) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have hqi_pos := logThinnedParam_pos hα0 hp0 hp1 i
  have hqi_lt1 := logThinnedParam_lt_one hα0 hp0 hp1 i
  have hq_prob := isProbabilityMeasure_logarithmicSeriesMeasure hqi_pos hqi_lt1
  have hbi_nn := logThinnedZeroWeight_nonneg hα0 hα1 hp0 hp1 i
  have h1bi_nn : 0 ≤ 1 - logThinnedZeroWeight α p i :=
    sub_nonneg.mpr (logThinnedZeroWeight_lt_one hα0 hp0 hp1 i).le
  have hfin1 := isFiniteMeasure_ofReal_smul (μ := Measure.dirac 0) (logThinnedZeroWeight α p i)
  have hfin2 := isFiniteMeasure_ofReal_smul
    (μ := logarithmicSeriesMeasure (logThinnedParam α p i)) (1 - logThinnedZeroWeight α p i)
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  have h1q : 0 < 1 - logThinnedParam α p i := sub_pos.mpr hqi_lt1
  have h1qz : 0 < 1 - logThinnedParam α p i * z := by
    have habs : |logThinnedParam α p i * z| ≤ logThinnedParam α p i := by
      rw [abs_mul, abs_of_pos hqi_pos]; exact mul_le_of_le_one_right hqi_pos.le hz1
    linarith [(abs_le.mp habs).2]
  have hlog_q : Real.log (1 - logThinnedParam α p i) ≠ 0 := (Real.log_neg h1q (by linarith)).ne
  rw [pgf_comp_binomialThinKernel_logarithmicSeriesMeasure hα0 hα1 hp0 hp1 i ⟨hz.1.le, hz.2.le⟩,
    pgf_ofReal_smul_add_smul hbi_nn h1bi_nn hz1,
    show pgf id (Measure.dirac 0) z = 1 by simp [pgf_def],
    pgf_logarithmicSeriesMeasure_of_mem_Icc hqi_pos hqi_lt1 ⟨hz.1.le, hz.2.le⟩,
    logThinnedZeroWeight_def, Real.log_div h1q.ne' h1qz.ne']; field_simp; ring

/-- Singleton PMF form of Lemma 1 Part 1 (`\label{pmf_fri_log}`) for all `r : ℕ`. -/
theorem lemma_1_comp_binomialThinKernel_log_real_singleton {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (i r : ℕ) :
    ((binomialThinKernel (α ^ i)) ∘ₘ (logarithmicSeriesMeasure p)).real {r} =
      logThinnedZeroWeight α p i * (Measure.dirac 0).real {r} +
        (1 - logThinnedZeroWeight α p i) *
          (logarithmicSeriesMeasure (logThinnedParam α p i)).real {r} := by
  have hq_prob := isProbabilityMeasure_logarithmicSeriesMeasure
    (logThinnedParam_pos hα0 hp0 hp1 i) (logThinnedParam_lt_one hα0 hp0 hp1 i)
  have hbi_nn := logThinnedZeroWeight_nonneg hα0 hα1 hp0 hp1 i
  have h1bi_nn : 0 ≤ 1 - logThinnedZeroWeight α p i :=
    sub_nonneg.mpr (logThinnedZeroWeight_lt_one hα0 hp0 hp1 i).le
  rw [lemma_1_comp_binomialThinKernel_logarithmicSeriesMeasure hα0 hα1 hp0 hp1 i, measureReal_def,
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← ofReal_measureReal,
    ← ofReal_measureReal, ← ENNReal.ofReal_mul hbi_nn, ← ENNReal.ofReal_mul h1bi_nn,
    ← ENNReal.ofReal_add (mul_nonneg hbi_nn measureReal_nonneg)
      (mul_nonneg h1bi_nn measureReal_nonneg),
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hbi_nn measureReal_nonneg)
      (mul_nonneg h1bi_nn measureReal_nonneg))]

/-- Zero-state mass `f_0^{(i)} = b_i` from `\label{pmf_fri_log}`. -/
theorem lemma_1_comp_binomialThinKernel_log_real_zero {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) :
    ((binomialThinKernel (α ^ i)) ∘ₘ (logarithmicSeriesMeasure p)).real {0} =
      logThinnedZeroWeight α p i := by
  rw [lemma_1_comp_binomialThinKernel_log_real_singleton hα0 hα1 hp0 hp1 i 0]
  simp [measureReal_def, logarithmicSeriesMeasure_singleton_zero]

/-- Positive-state mass `f_r^{(i)} = (1 - b_i) * q_i^r / (-r * log (1 - q_i))` for `1 ≤ r`
(`\label{pmf_fri_log}`). -/
theorem lemma_1_comp_binomialThinKernel_log_real_pos {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (i : ℕ) {r : ℕ} (hr : 1 ≤ r) :
    ((binomialThinKernel (α ^ i)) ∘ₘ (logarithmicSeriesMeasure p)).real {r} =
      (1 - logThinnedZeroWeight α p i) *
        ((logThinnedParam α p i) ^ r / (-(r : ℝ) * Real.log (1 - logThinnedParam α p i))) := by
  have hqi_pos := logThinnedParam_pos hα0 hp0 hp1 i
  have hqi_lt1 := logThinnedParam_lt_one hα0 hp0 hp1 i
  rw [lemma_1_comp_binomialThinKernel_log_real_singleton hα0 hα1 hp0 hp1 i r, measureReal_def,
    Measure.dirac_apply' _ (measurableSet_singleton r),
    Set.indicator_of_notMem (by simpa [eq_comm] using Nat.one_le_iff_ne_zero.mp hr),
    ENNReal.toReal_zero, mul_zero, zero_add,
    logarithmicSeriesMeasure_real_singleton hqi_pos hqi_lt1 r, logarithmicSeriesWeightReal_eq_div]
  congr 1; ring

/-- **Lemma 1 (Part 2, powerset mixture form)**: for `1 ≤ k`,
`kStepInnovationLaw α (logarithmicSeriesMeasure p) k` equals the finite mixture over subsets
`S ∈ (Finset.Icc 1 (k - 1)).powerset` with weights `logMixWeight α p (Finset.Icc 1 (k - 1)) S`. -/
theorem lemma_1_kStepInnovationLaw_eq_sum_powerset {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) :
    kStepInnovationLaw α (logarithmicSeriesMeasure p) k =
      ∑ S ∈ (Finset.Icc 1 (k - 1)).powerset,
        ENNReal.ofReal (logMixWeight α p (Finset.Icc 1 (k - 1)) S) •
          ((logarithmicSeriesMeasure p) ∗
            finsetConv S (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))) := by
  classical
  let qMeas : ℕ → Measure ℕ := fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j)
  have hq_prob : ∀ j : ℕ, IsProbabilityMeasure (qMeas j) := fun j ↦
    isProbabilityMeasure_logarithmicSeriesMeasure
      (logThinnedParam_pos hα0 hp0 hp1 j) (logThinnedParam_lt_one hα0 hp0 hp1 j)
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  let M : Finset ℕ → Measure ℕ := fun S ↦ (logarithmicSeriesMeasure p) ∗ finsetConv S qMeas
  have hM_prob : ∀ S : Finset ℕ, IsProbabilityMeasure (M S) :=
    fun S ↦ isProb_log_conv_finsetConv hα0 hp0 hp1 S
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction m with
  | zero =>
    rw [zero_add, kStepInnovationLaw_succ, kStepInnovationLaw_zero, Measure.dirac_zero_conv,
      pow_zero, ← pow_zero α,
      lemma_1_comp_binomialThinKernel_logarithmicSeriesMeasure hα0 hα1 hp0 hp1 0,
      logThinnedZeroWeight_zero hp0 hp1, logThinnedParam_zero]; simp [logMixWeight_def]
  | succ m ih =>
    set k' : ℕ := m + 1; set I : Finset ℕ := Finset.Icc 1 (k' - 1)
    set I' : Finset ℕ := Finset.Icc 1 k'
    have hk_not_mem : k' ∉ I := by simp only [I, Finset.mem_Icc]; omega
    have hI' : I' = insert k' I := by
      ext j; simp only [I', I, Finset.mem_Icc, Finset.mem_insert]; omega
    have hfin_sum : ∀ S ∈ I.powerset,
        IsFiniteMeasure (ENNReal.ofReal (logMixWeight α p I S) • M S) := fun S _ ↦ by
      have hm := hM_prob S; exact isFiniteMeasure_ofReal_smul _
    have hfin1 := isFiniteMeasure_ofReal_smul (μ := Measure.dirac 0) (logThinnedZeroWeight α p k')
    have hfin2 := isFiniteMeasure_ofReal_smul (μ := qMeas k') (1 - logThinnedZeroWeight α p k')
    rw [kStepInnovationLaw_succ, ih (Nat.succ_pos m),
      lemma_1_comp_binomialThinKernel_logarithmicSeriesMeasure hα0 hα1 hp0 hp1 k',
      finsetSum_conv I.powerset _ _ hfin_sum]
    have hterm : ∀ S ∈ I.powerset,
        (ENNReal.ofReal (logMixWeight α p I S) • M S) ∗
          (ENNReal.ofReal (logThinnedZeroWeight α p k') • Measure.dirac 0 +
            ENNReal.ofReal (1 - logThinnedZeroWeight α p k') • qMeas k') =
        ENNReal.ofReal (logMixWeight α p I' S) • M S +
          ENNReal.ofReal (logMixWeight α p I' (insert k' S)) • M (insert k' S) := by
      intro S hS
      have hkS : k' ∉ S := fun h ↦ hk_not_mem (Finset.mem_powerset.mp hS h)
      have hm_p := hM_prob S; have hw_nn := logMixWeight_nonneg hα0 hα1 hp0 hp1 I S
      have hfc := isProbabilityMeasure_finsetConv S qMeas fun j _ ↦ hq_prob j
      have hM_ins : M S ∗ qMeas k' = M (insert k' S) := by
        dsimp only [M]; rw [Measure.conv_assoc, Measure.conv_comm (finsetConv S qMeas) (qMeas k'),
          ← finsetConv_insert hkS qMeas fun i _ ↦ inferInstance]
      have hw1 : logMixWeight α p I S * logThinnedZeroWeight α p k' = logMixWeight α p I' S := by
        rw [logMixWeight_def, logMixWeight_def, hI', Finset.insert_sdiff_of_notMem _ hkS,
          Finset.prod_insert (fun h ↦ hk_not_mem (Finset.sdiff_subset h))]; ring
      have hsdiff : insert k' I \ insert k' S = I \ S := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ h2 (Or.inl h)), fun h ↦ h2 (Or.inr h)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, fun h ↦ h.elim (fun heq ↦ hk_not_mem (heq ▸ h1)) h2⟩⟩
      have hw2 : logMixWeight α p I S * (1 - logThinnedZeroWeight α p k') =
          logMixWeight α p I' (insert k' S) := by
        rw [logMixWeight_def, logMixWeight_def, hI', hsdiff, Finset.prod_insert hkS]; ring
      rw [Measure.conv_smul_left, Measure.conv_add, Measure.conv_smul_right,
        Measure.conv_smul_right, Measure.conv_dirac_zero, hM_ins, smul_add, smul_smul, smul_smul,
        ← ENNReal.ofReal_mul hw_nn, ← ENNReal.ofReal_mul hw_nn, hw1, hw2]
    have hI'_pow : (Finset.Icc 1 (k' + 1 - 1)).powerset = (insert k' I).powerset := by
      rw [Nat.add_sub_cancel, ← hI']
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, hI'_pow, Finset.powerset_insert,
      Finset.sum_union]
    · simp only [Nat.add_sub_cancel]; congr 1; symm
      refine Finset.sum_image fun S₁ hS₁ S₂ hS₂ heq ↦ ?_
      have h1 : k' ∉ S₁ := fun h ↦ hk_not_mem (Finset.mem_powerset.mp hS₁ h)
      have h2 : k' ∉ S₂ := fun h ↦ hk_not_mem (Finset.mem_powerset.mp hS₂ h)
      rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, heq]
    · rw [Finset.disjoint_left]; intro S hS₁ hS₂
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS₂
      exact hk_not_mem (Finset.mem_powerset.mp hS₁ (Finset.mem_insert_self k' T))

/-- **Lemma 1 (Part 2, grouped mixture form, `\label{pmf_finite_mix_log}`,
`\label{mix_prob_log}`)**: for `1 ≤ k` (and in particular `2 ≤ k`). -/
theorem lemma_1_kStepInnovationLaw_eq_finite_mixture {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) :
    kStepInnovationLaw α (logarithmicSeriesMeasure p) k =
      ENNReal.ofReal (∏ j ∈ Finset.Icc 1 (k - 1), logThinnedZeroWeight α p j) •
          logarithmicSeriesMeasure p +
        ∑ l ∈ Finset.Icc 1 (k - 1),
          ∑ S ∈ (Finset.Icc 1 (k - 1)).powersetCard l,
            ENNReal.ofReal (logMixWeight α p (Finset.Icc 1 (k - 1)) S) •
              ((logarithmicSeriesMeasure p) ∗
                finsetConv S (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))) := by
  classical
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  set I : Finset ℕ := Finset.Icc 1 (k - 1)
  rw [lemma_1_kStepInnovationLaw_eq_sum_powerset hα0 hα1 hp0 hp1 hk, Finset.powerset_card_biUnion,
    show I.card = k - 1 by simp [I], Finset.sum_biUnion, Finset.sum_range_succ']
  · simp only [Finset.powersetCard_zero, Finset.sum_singleton, logMixWeight_def, Finset.sdiff_empty,
      Finset.prod_empty, mul_one, finsetConv_empty, Measure.conv_dirac_zero]
    rw [add_comm]; congr 1
    refine Finset.sum_bij (fun x _ ↦ x + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro x hx; rw [Finset.mem_range] at hx; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro l hl; rw [Finset.mem_Icc] at hl
      exact ⟨l - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · exact (I.pairwise_disjoint_powersetCard).set_pairwise _

/-- Singleton PMF form of Lemma 1 Part 2 (`\label{pmf_finite_mix_log}`, `\label{mix_prob_log}`),
valid for `1 ≤ k` (in particular `2 ≤ k`) and all `r : ℕ`. -/
theorem lemma_1_kStepInnovationLaw_real_singleton {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    (kStepInnovationLaw α (logarithmicSeriesMeasure p) k).real {r} =
      (∏ j ∈ Finset.Icc 1 (k - 1), logThinnedZeroWeight α p j) *
          (logarithmicSeriesMeasure p).real {r} +
        ∑ l ∈ Finset.Icc 1 (k - 1),
          ∑ S ∈ (Finset.Icc 1 (k - 1)).powersetCard l,
            logMixWeight α p (Finset.Icc 1 (k - 1)) S *
              ((logarithmicSeriesMeasure p) ∗ finsetConv S
                (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))).real {r} := by
  let M : Finset ℕ → Measure ℕ := fun S ↦ (logarithmicSeriesMeasure p) ∗
    finsetConv S (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))
  have hM_fin : ∀ S : Finset ℕ, IsFiniteMeasure (M S) := fun S ↦ by
    have hm := isProb_log_conv_finsetConv hα0 hp0 hp1 S; infer_instance
  set I : Finset ℕ := Finset.Icc 1 (k - 1)
  have hsum_fin : ∀ l : ℕ, IsFiniteMeasure
      (∑ S ∈ I.powersetCard l, ENNReal.ofReal (logMixWeight α p I S) • M S) := fun l ↦
    isFiniteMeasure_finsetSum (I.powersetCard l) _
      fun S _ ↦ by have hm := hM_fin S; exact isFiniteMeasure_ofReal_smul _
  have hc0_nn : 0 ≤ ∏ j ∈ I, logThinnedZeroWeight α p j :=
    Finset.prod_nonneg fun j _ ↦ logThinnedZeroWeight_nonneg hα0 hα1 hp0 hp1 j
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have h0_fin := isFiniteMeasure_ofReal_smul (μ := logarithmicSeriesMeasure p)
    (∏ j ∈ I, logThinnedZeroWeight α p j)
  have hall_fin := isFiniteMeasure_finsetSum I _ fun l _ ↦ hsum_fin l
  rw [lemma_1_kStepInnovationLaw_eq_finite_mixture hα0 hα1 hp0 hp1 hk, measureReal_def, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  congr 1
  · rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0_nn, measureReal_def]
  · rw [finsetSum_apply_singleton, ENNReal.toReal_sum fun l _ ↦ measure_ne_top _ _]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← measureReal_def]
    exact finsetSum_smul_real_singleton (I.powersetCard l) (fun S ↦ logMixWeight α p I S) M
      (fun S _ ↦ logMixWeight_nonneg hα0 hα1 hp0 hp1 I S) (fun S _ ↦ hM_fin S) r

end Lemma1

/-! ### Theorem 4: Stationary INAR(1) model with logarithmic innovations -/

section Theorem4

/-- Every polynomial moment of `logarithmicSeriesMeasure p` is finite for `p ∈ (0, 1)`. -/
theorem integrable_pow_logarithmicSeriesMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r) (logarithmicSeriesMeasure p) :=
  (MeasurableEmbedding.natCast (α := ℝ)).integrable_map_iff.mp
    (integrable_pow_of_zero_mem_interior_integrableExpSet
      (zero_mem_interior_integrableExpSet_logarithmicSeriesMeasure hp0 hp1) r)

/-- `backwardStationaryLaw α (logarithmicSeriesMeasure p)` is a probability measure. -/
theorem isProbabilityMeasure_backwardStationaryLaw_logarithmicSeriesMeasure {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    IsProbabilityMeasure (backwardStationaryLaw α (logarithmicSeriesMeasure p)) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  exact isProbabilityMeasure_backwardStationaryLaw hα0 hα1 (logarithmicSeriesMeasure p)
    (by simpa only [pow_one] using integrable_pow_logarithmicSeriesMeasure hp0 hp1 1)

/-- Every polynomial moment of `backwardStationaryLaw α (logarithmicSeriesMeasure p)` is
finite. -/
theorem integrable_pow_backwardStationaryLaw_logarithmicSeriesMeasure {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) (r : ℕ) :
    Integrable (fun k : ℕ ↦ (k : ℝ) ^ r)
      (backwardStationaryLaw α (logarithmicSeriesMeasure p)) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  rcases eq_or_ne r 0 with rfl | hr0
  · have hν := isProbabilityMeasure_backwardStationaryLaw_logarithmicSeriesMeasure hα0 hα1 hp0 hp1
    simp
  · exact integrable_pow_backwardStationaryLaw hα0 hα1 (logarithmicSeriesMeasure p)
      (Nat.one_le_iff_ne_zero.mpr hr0) (integrable_pow_logarithmicSeriesMeasure hp0 hp1 r)

/-- Finite-product PGF of `kStepInnovationLaw α (logarithmicSeriesMeasure p) k` on `[-1, 1]`. -/
theorem pgf_kStepInnovationLaw_logarithmicSeriesMeasure {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (kStepInnovationLaw α (logarithmicSeriesMeasure p) k) z =
      ∏ i ∈ Finset.range k, (1 - (1 / Real.log (1 - p)) *
        Real.log ((1 - logThinnedParam α p i) / (1 - logThinnedParam α p i * z))) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  rw [pgf_kStepInnovationLaw ⟨hα0.le, hα1.le⟩ (logarithmicSeriesMeasure p) k (abs_le.mpr hz)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le i, pow_le_one₀ hα0.le hα1.le⟩
  rw [← pgf_comp_binomialThinKernel hαi (logarithmicSeriesMeasure p) (abs_le.mpr hz),
    pgf_comp_binomialThinKernel_logarithmicSeriesMeasure hα0 hα1 hp0 hp1 i hz]

/-- **Theorem 4(i)**: The marginal PMF of `backwardStationaryLaw α (logarithmicSeriesMeasure p)`
is the limit as `k → ∞` of the finite-mixture PMFs from Lemma 1. -/
theorem theorem_4_marginal_pmf_limit {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p)
    (hp1 : p < 1) (r : ℕ) :
    Tendsto (fun k : ℕ ↦
      (∏ j ∈ Finset.Icc 1 (k - 1), logThinnedZeroWeight α p j) *
          (logarithmicSeriesMeasure p).real {r} +
        ∑ l ∈ Finset.Icc 1 (k - 1), ∑ S ∈ (Finset.Icc 1 (k - 1)).powersetCard l,
          logMixWeight α p (Finset.Icc 1 (k - 1)) S * ((logarithmicSeriesMeasure p) ∗
            finsetConv S (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))).real {r})
      atTop (𝓝 ((backwardStationaryLaw α (logarithmicSeriesMeasure p)).real {r})) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) := by
    simpa only [pow_one] using integrable_pow_logarithmicSeriesMeasure hp0 hp1 1
  refine (tendsto_kStepInnovationLaw_real_singleton hα0 hα1
    (logarithmicSeriesMeasure p) h1 r).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact lemma_1_kStepInnovationLaw_real_singleton hα0 hα1 hp0 hp1 hk r

/-- **Theorem 4(ii)** (`\label{pgf_inar1_log}`): Infinite-product representation of the marginal
PGF of `backwardStationaryLaw α (logarithmicSeriesMeasure p)` on `[-1, 1]`. -/
theorem theorem_4_hasProd_pgf {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1)
    {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    HasProd (fun i : ℕ ↦ 1 - (1 / Real.log (1 - p)) *
      Real.log ((1 - logThinnedParam α p i) / (1 - logThinnedParam α p i * z)))
      (pgf id (backwardStationaryLaw α (logarithmicSeriesMeasure p)) z) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) := by
    simpa only [pow_one] using integrable_pow_logarithmicSeriesMeasure hp0 hp1 1
  obtain ⟨_, _, hprod, _⟩ := theorem_1_backwardStationaryLaw hα0 hα1 (logarithmicSeriesMeasure p) h1
  refine (hprod z hz).congr_fun fun i ↦ ?_
  have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le i, pow_le_one₀ hα0.le hα1.le⟩
  rw [← pgf_comp_binomialThinKernel hαi (logarithmicSeriesMeasure p) (abs_le.mpr hz),
    pgf_comp_binomialThinKernel_logarithmicSeriesMeasure hα0 hα1 hp0 hp1 i hz]

/-- **Theorem 4** (`\label{pgf_inar1_log}`): Existence of a stationary INAR(1) process `{X_t}` with
`logarithmicSeriesMeasure p` innovations satisfying (i) and (ii). -/
theorem theorem_4_stationary_inar1_logarithmic {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℕ),
      IsProbabilityMeasure P ∧ IsINAR1Process α (logarithmicSeriesMeasure p) X P ∧
      (∀ t : ℕ, HasLaw (X t) (backwardStationaryLaw α (logarithmicSeriesMeasure p)) P) ∧
      (∀ t r : ℕ, Tendsto (fun k : ℕ ↦
        (∏ j ∈ Finset.Icc 1 (k - 1), logThinnedZeroWeight α p j) *
            (logarithmicSeriesMeasure p).real {r} +
          ∑ l ∈ Finset.Icc 1 (k - 1), ∑ S ∈ (Finset.Icc 1 (k - 1)).powersetCard l,
            logMixWeight α p (Finset.Icc 1 (k - 1)) S * ((logarithmicSeriesMeasure p) ∗
              finsetConv S (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))).real {r})
        atTop (𝓝 ((P.map (X t)).real {r}))) ∧
      (∀ t : ℕ, ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasProd (fun i : ℕ ↦ 1 - (1 / Real.log (1 - p)) *
        Real.log ((1 - logThinnedParam α p i) / (1 - logThinnedParam α p i * z)))
          (pgf (X t) P z)) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) := by
    simpa only [pow_one] using integrable_pow_logarithmicSeriesMeasure hp0 hp1 1
  obtain ⟨_, _, Ω, mΩ, P, X, hP, hinar, hlaw, _⟩ :=
    theorem_3_stationary_inar1_backward hα0 hα1 (logarithmicSeriesMeasure p) h1
  refine ⟨Ω, mΩ, P, X, hP, hinar, hlaw, fun t r ↦ ?_, fun t z hz ↦ ?_⟩
  · rw [(hlaw t).map_eq]; exact theorem_4_marginal_pmf_limit hα0 hα1 hp0 hp1 r
  · rw [← pgf_map (hlaw t).aemeasurable, (hlaw t).map_eq]
    exact theorem_4_hasProd_pgf hα0 hα1 hp0 hp1 hz

/-- Uniqueness / characterization form of **Theorem 4**: any stationary INAR(1) process `{X_t}`
driven by `logarithmicSeriesMeasure p` has marginal `backwardStationaryLaw α
(logarithmicSeriesMeasure p)` and satisfies Theorem 4(i)–(ii). -/
theorem theorem_4_of_stationary_isINAR1Process {Ω : Type*} [MeasurableSpace Ω] {α p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1)
    {X : ℕ → Ω → ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : IsINAR1Process α (logarithmicSeriesMeasure p) X P)
    (hstat : ∀ t : ℕ, P.map (X t) = P.map (X 0)) :
    (∀ t : ℕ, HasLaw (X t) (backwardStationaryLaw α (logarithmicSeriesMeasure p)) P) ∧
      (∀ t r : ℕ, Tendsto (fun k : ℕ ↦
        (∏ j ∈ Finset.Icc 1 (k - 1), logThinnedZeroWeight α p j) *
            (logarithmicSeriesMeasure p).real {r} +
          ∑ l ∈ Finset.Icc 1 (k - 1), ∑ S ∈ (Finset.Icc 1 (k - 1)).powersetCard l,
            logMixWeight α p (Finset.Icc 1 (k - 1)) S * ((logarithmicSeriesMeasure p) ∗
              finsetConv S (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j))).real {r})
        atTop (𝓝 ((P.map (X t)).real {r}))) ∧
      (∀ t : ℕ, ∀ z ∈ Set.Icc (-1 : ℝ) 1, HasProd (fun i : ℕ ↦ 1 - (1 / Real.log (1 - p)) *
        Real.log ((1 - logThinnedParam α p i) / (1 - logThinnedParam α p i * z)))
          (pgf (X t) P z)) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have h1 : Integrable (fun k : ℕ ↦ (k : ℝ)) (logarithmicSeriesMeasure p) := by
    simpa only [pow_one] using integrable_pow_logarithmicSeriesMeasure hp0 hp1 1
  have hpath := hX.hasLaw_markovChainLaw
  have hl0 := hpath.eval_markovChainLaw (P.map (X 0)) (inar1Kernel α (logarithmicSeriesMeasure p)) 0
  have hl1 := hpath.eval_markovChainLaw (P.map (X 0)) (inar1Kernel α (logarithmicSeriesMeasure p)) 1
  have hm_prob : IsProbabilityMeasure (P.map (X 0)) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hl0.aemeasurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hmap_eq : P.map (X 0) = backwardStationaryLaw α (logarithmicSeriesMeasure p) := by
    refine eq_backwardStationaryLaw_of_pgf_eq hα0 hα1 (P.map (X 0))
      (logarithmicSeriesMeasure p) h1 fun z hz ↦ ?_
    have hsucc := hX.pgf_succ 0 (abs_le.mpr ⟨by linarith [hz.1], hz.2⟩)
    rw [← pgf_map hl1.aemeasurable, hstat 1, ← pgf_map hl0.aemeasurable] at hsucc; exact hsucc
  have hlaw : ∀ t : ℕ, HasLaw (X t) (backwardStationaryLaw α (logarithmicSeriesMeasure p)) P :=
    fun t ↦ ⟨(hpath.eval_markovChainLaw (P.map (X 0))
      (inar1Kernel α (logarithmicSeriesMeasure p)) t).aemeasurable, (hstat t).trans hmap_eq⟩
  refine ⟨hlaw, fun t r ↦ ?_, fun t z hz ↦ ?_⟩
  · rw [(hlaw t).map_eq]; exact theorem_4_marginal_pmf_limit hα0 hα1 hp0 hp1 r
  · rw [← pgf_map (hlaw t).aemeasurable, (hlaw t).map_eq]
    exact theorem_4_hasProd_pgf hα0 hα1 hp0 hp1 hz

end Theorem4

/-! ### Transition probabilities, conditional laws, dispersion, and cumulant pipeline -/

section AdditionalProperties

/-- 1-step transition probability at state `0` (`main.tex` line 599). -/
theorem inar1Kernel_logarithmicSeriesMeasure_real_zero {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1) (l : ℕ) :
    (inar1Kernel α (logarithmicSeriesMeasure p) l).real {0} = 0 := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  rw [inar1Kernel_real_singleton hα (logarithmicSeriesMeasure p) l 0]
  simp [measureReal_def, logarithmicSeriesMeasure_singleton_zero]

/-- 1-step transition probability for `1 ≤ k` (`main.tex` lines 597–601). -/
theorem inar1Kernel_logarithmicSeriesMeasure_real_pos {α p : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hp0 : 0 < p) (hp1 : p < 1) (l : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (inar1Kernel α (logarithmicSeriesMeasure p) l).real {k} =
      -(p ^ k / Real.log (1 - p)) * ∑ j ∈ Finset.Iic (min l (k - 1)),
        (l.choose j : ℝ) * ((α / p) ^ j * (1 - α) ^ (l - j) / ((k : ℝ) - (j : ℝ))) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  rw [inar1Kernel_real_singleton hα (logarithmicSeriesMeasure p) l k,
    ← Finset.sum_subset (Finset.Iic_subset_Iic.mpr (min_le_min_left l (Nat.sub_le k 1)))]
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := lt_of_le_of_lt ((Finset.mem_Iic.mp hj).trans (min_le_right l (k - 1)))
      (Nat.sub_lt hk one_pos)
    have hk_j_pos : (0 : ℝ) < (k : ℝ) - (j : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hj_lt)
    have hlog_ne : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
    have hp_ne : p ^ j ≠ 0 := pow_ne_zero j hp0.ne'
    rw [logarithmicSeriesMeasure_real_singleton hp0 hp1 (k - j), logarithmicSeriesWeightReal_eq_div,
      Nat.cast_sub hj_lt.le, pow_sub₀ p hp0.ne' hj_lt.le, div_pow]; field_simp
  · intro j hj1 hj2; rw [Finset.mem_Iic] at hj1 hj2
    rw [show k - j = 0 by omega, measureReal_def, logarithmicSeriesMeasure_singleton_zero,
      ENNReal.toReal_zero, mul_zero]

/-- $k$-step conditional PGF given `X_t = n` (`main.tex` lines 604–610). -/
theorem pgf_inar1Kernel_pow_logarithmicSeriesMeasure_apply {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (k n : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    pgf id (((inar1Kernel α (logarithmicSeriesMeasure p)) ^ k) n) z =
      (1 - α ^ k + α ^ k * z) ^ n * ∏ i ∈ Finset.range k, (1 - (1 / Real.log (1 - p)) *
        Real.log ((1 - logThinnedParam α p i) / (1 - logThinnedParam α p i * z))) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  rw [pgf_inar1Kernel_pow_apply ⟨hα0.le, hα1.le⟩ (logarithmicSeriesMeasure p) k n (abs_le.mpr hz)]
  congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hαi : α ^ i ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα0.le i, pow_le_one₀ hα0.le hα1.le⟩
  rw [← pgf_comp_binomialThinKernel hαi (logarithmicSeriesMeasure p) (abs_le.mpr hz),
    pgf_comp_binomialThinKernel_logarithmicSeriesMeasure hα0 hα1 hp0 hp1 i hz]

/-- $k$-step conditional law given `X_t = n` (`main.tex` lines 611–614). -/
theorem inar1Kernel_pow_logarithmicSeriesMeasure_apply {α p : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hp0 : 0 < p) (hp1 : p < 1) (k n : ℕ) :
    ((inar1Kernel α (logarithmicSeriesMeasure p)) ^ k) n =
      (binomialThinKernel (α ^ k) n) ∗ kStepInnovationLaw α (logarithmicSeriesMeasure p) k := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  exact inar1Kernel_pow_apply ⟨hα0.le, hα1.le⟩ (logarithmicSeriesMeasure p) k n

/-- Expanded $k$-step conditional law for `1 ≤ k` (`main.tex` lines 611–614) using Lemma 1. -/
theorem inar1Kernel_pow_logarithmicSeriesMeasure_apply_eq_mixture {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ((inar1Kernel α (logarithmicSeriesMeasure p)) ^ k) n =
      ProbabilityTheory.binomial n ⟨α ^ k, ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩⟩ ∗
        (ENNReal.ofReal (∏ j ∈ Finset.Icc 1 (k - 1), logThinnedZeroWeight α p j) •
            logarithmicSeriesMeasure p +
          ∑ l ∈ Finset.Icc 1 (k - 1), ∑ S ∈ (Finset.Icc 1 (k - 1)).powersetCard l,
            ENNReal.ofReal (logMixWeight α p (Finset.Icc 1 (k - 1)) S) •
              ((logarithmicSeriesMeasure p) ∗ finsetConv S
                (fun j ↦ logarithmicSeriesMeasure (logThinnedParam α p j)))) := by
  rw [inar1Kernel_pow_logarithmicSeriesMeasure_apply hα0 hα1 hp0 hp1 k n,
    binomialThinKernel_apply ⟨pow_nonneg hα0.le k, pow_le_one₀ hα0.le hα1.le⟩,
    lemma_1_kStepInnovationLaw_eq_finite_mixture hα0 hα1 hp0 hp1 hk]

/-- Marginal mean of `backwardStationaryLaw α (logarithmicSeriesMeasure p)` (`main.tex` 619). -/
theorem countMean_backwardStationaryLaw_logarithmicSeriesMeasure {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    countMean (backwardStationaryLaw α (logarithmicSeriesMeasure p)) =
      -p / ((1 - p) * (1 - α) * Real.log (1 - p)) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  obtain ⟨hmean, _, _⟩ := remark_3_mean_variance_underdispersed hα0 hα1
    (logarithmicSeriesMeasure p) (integrable_pow_logarithmicSeriesMeasure hp0 hp1 2)
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'; have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  rw [hmean, countMean_def, integral_natCast_logarithmicSeriesMeasure hp0 hp1]; field_simp

/-- Marginal variance of `backwardStationaryLaw α (logarithmicSeriesMeasure p)` (`620–622`). -/
theorem countVariance_backwardStationaryLaw_logarithmicSeriesMeasure {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    countVariance (backwardStationaryLaw α (logarithmicSeriesMeasure p)) =
      -(p / ((1 - p) * (1 - α ^ 2) * Real.log (1 - p))) *
        (α + (p + Real.log (1 - p)) / ((1 - p) * Real.log (1 - p))) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  obtain ⟨_, hvar, _⟩ := remark_3_mean_variance_underdispersed hα0 hα1
    (logarithmicSeriesMeasure p) (integrable_pow_logarithmicSeriesMeasure hp0 hp1 2)
  have h1p : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have h1α2 : 1 - α ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hα0.le hα1 (by decide))).ne'
  have hlog : Real.log (1 - p) ≠ 0 := (Real.log_neg (sub_pos.mpr hp1) (by linarith)).ne
  rw [hvar, countVariance_def, countMean_def, variance_natCast_logarithmicSeriesMeasure hp0 hp1,
    integral_natCast_logarithmicSeriesMeasure hp0 hp1]; field_simp; ring

/-- Sharp underdispersion condition (`main.tex` line 624):
`IsUnderdispersed (backwardStationaryLaw α (logarithmicSeriesMeasure p)) ↔ p < 1 - exp (-1)`. -/
theorem isUnderdispersed_backwardStationaryLaw_logarithmic_iff {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) :
    IsUnderdispersed (backwardStationaryLaw α (logarithmicSeriesMeasure p)) ↔
      p < 1 - Real.exp (-1) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  obtain ⟨_, _, hund⟩ := remark_3_mean_variance_underdispersed hα0 hα1
    (logarithmicSeriesMeasure p) (integrable_pow_logarithmicSeriesMeasure hp0 hp1 2)
  rw [hund, isUnderdispersed_iff, countVariance_def, countMean_def]
  exact variance_lt_integral_logarithmicSeriesMeasure_iff hp0 hp1

/-- Cumulant-from-moment recursion for `logarithmicSeriesMeasure p` (`\label{cum_from_mom}`,
`\label{mom_log}`, `main.tex` lines 630–637). -/
theorem countCumulant_logarithmicSeriesMeasure_eq_moment_sub_sum {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    countCumulant (logarithmicSeriesMeasure p) r =
      -(1 / Real.log (1 - p)) * ∑ j ∈ Finset.Icc 1 r,
          (Nat.stirlingSecond r j : ℝ) * (p ^ j * ((j - 1).factorial : ℝ) / (1 - p) ^ j) -
        ∑ i ∈ Finset.Icc 1 (r - 1), ((r - 1).choose i : ℝ) *
          countCumulant (logarithmicSeriesMeasure p) (r - i) *
            moment (fun k : ℕ ↦ (k : ℝ)) i (logarithmicSeriesMeasure p) := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  rw [countCumulant_eq_moment_sub_sum hr (integrable_pow_logarithmicSeriesMeasure hp0 hp1 r),
    moment_natCast_logarithmicSeriesMeasure hp0 hp1 hr]

/-- Factorial-cumulant from ordinary-cumulant conversion (`\label{factcum_cum}`, `639–651`). -/
theorem factorialCumulant_logarithmic_eq_sum_signedStirlingFirst {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) (r : ℕ) :
    factorialCumulant (logarithmicSeriesMeasure p) r =
      ∑ j ∈ Finset.range (r + 1),
        (Nat.signedStirlingFirst r j : ℝ) * countCumulant (logarithmicSeriesMeasure p) j := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  exact factorialCumulant_eq_sum_signedStirlingFirst_countCumulant
    (integrable_pow_logarithmicSeriesMeasure hp0 hp1 r)

/-- Full cumulant and moment computation pipeline for `ν := backwardStationaryLaw α
(logarithmicSeriesMeasure p)` (`main.tex` lines 653–655). -/
theorem backwardStationaryLaw_logarithmic_cumulant_moment_pipeline {α p : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hp0 : 0 < p) (hp1 : p < 1) {r : ℕ} (hr : 1 ≤ r) :
    let ν := backwardStationaryLaw α (logarithmicSeriesMeasure p)
    factorialCumulant ν r = factorialCumulant (logarithmicSeriesMeasure p) r / (1 - α ^ r) ∧
    countCumulant ν r = ∑ j ∈ Finset.Icc 1 r, (Nat.stirlingSecond r j : ℝ) *
      (factorialCumulant (logarithmicSeriesMeasure p) j / (1 - α ^ j)) ∧
    moment (fun k : ℕ ↦ (k : ℝ)) r ν = ∑ j ∈ Finset.range r,
      ((r - 1).choose j : ℝ) * countCumulant ν (r - j) *
        moment (fun k : ℕ ↦ (k : ℝ)) j ν ∧
    factorialMoment (fun k : ℕ ↦ (k : ℝ)) r ν = ∑ j ∈ Finset.range (r + 1),
      (Nat.signedStirlingFirst r j : ℝ) * moment (fun k : ℕ ↦ (k : ℝ)) j ν := by
  have hp_prob := isProbabilityMeasure_logarithmicSeriesMeasure hp0 hp1
  have hν_prob := isProbabilityMeasure_backwardStationaryLaw_logarithmicSeriesMeasure
    hα0 hα1 hp0 hp1
  obtain ⟨hν_int, hfac, hcnt⟩ :=
    theorem_2_factorialCumulant_and_countCumulant hα0 hα1 (logarithmicSeriesMeasure p) hr
      (integrable_pow_logarithmicSeriesMeasure hp0 hp1 r)
  exact ⟨hfac, hcnt, moment_natCast_eq_sum_choose_countCumulant hr hν_int,
    factorialMoment_natCast_eq_sum_signedStirlingFirst_moment hν_int⟩

end AdditionalProperties

end Papers.arxiv_2103_10471
