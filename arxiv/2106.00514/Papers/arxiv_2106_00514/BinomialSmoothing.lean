module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lampros Gavalakis, Ioannis Kontoyiannis,
   "Entropy and the discrete central limit theorem", arXiv:2106.00514,
   https://arxiv.org/abs/2106.00514, DOI: https://doi.org/10.1016/j.spa.2023.104294. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.Entropy.GaussianChannel
public import PaperLib.InformationTheory.Entropy.LatticeDither
public import Mathlib.Probability.Distributions.Binomial

import PaperLib.InformationTheory.FisherInformation.StamInequality
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Binomial Entropy and Bernoulli Smoothing

Formalization of Section 3 ("Binomial sums and Bernoulli smoothing") of Gavalakis–Kontoyiannis,
"Entropy and the discrete central limit theorem" (`arXiv:2106.00514`).

## Main declarations
- `Papers.arxiv_2106_00514.symmBernoulliMeasure`,
  `Papers.arxiv_2106_00514.symmBinomialMeasure` and their probability, lattice-span, convolution,
  and moment identities (mean, variance, exact 4th central moment, 3rd absolute central moment).
- `Papers.arxiv_2106_00514.feller_symmBinomial_bound`,
  `Papers.arxiv_2106_00514.demoivreentropy`,
  `Papers.arxiv_2106_00514.demoivreentropy_rv`,
  `Papers.arxiv_2106_00514.gaussianKLDiv_symmBinomial_dither_le`,
  `Papers.arxiv_2106_00514.tendsto_gaussianKLDiv_symmBinomial_dither`.
- `Papers.arxiv_2106_00514.hasMaximalLatticeSpan_conv_symmBernoulliMeasure`,
  `Papers.arxiv_2106_00514.bernsmooth_of_hasLatticeSpan`,
  `Papers.arxiv_2106_00514.bernsmooth`,
  `Papers.arxiv_2106_00514.bernsmooth_measure`,
  `Papers.arxiv_2106_00514.bernsmooth_of_law_conv_symmBernoulli`.

## Source correspondence
In `main.tex` (``):
- ``: `feller_symmBinomial_bound`.
- ``, ``, ``,
  ``: `demoivreentropy`, `demoivreentropy_rv`,
  `gaussianKLDiv_symmBinomial_dither_le`, `tendsto_gaussianKLDiv_symmBinomial_dither`.
- ``, ``, ``:
  `bernsmooth_of_hasLatticeSpan`, `bernsmooth`, `bernsmooth_measure`,
  `bernsmooth_of_law_conv_symmBernoulli`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2106_00514

open Filter InformationTheory MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Section 1: Symmetric Bernoulli and Binomial Laws on `ℝ` -/

section BernoulliAndBinomial

private lemma isProb_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

private lemma variance_id_map_const_mul (μ : Measure ℝ) (c : ℝ) :
    Var[id; μ.map (fun x ↦ c * x)] = c ^ 2 * Var[id; μ] :=
  (variance_id_map (measurable_const_mul c).aemeasurable).trans (variance_const_mul c id μ)

private lemma map_add_eq_conv_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) : P.map (fun ω ↦ X ω + Y ω) = P.map X ∗ P.map Y := by
  rw [Measure.conv, ← hind.map_prod_eq_prod_map_map hX hY,
    AEMeasurable.map_map_of_aemeasurable measurable_add.aemeasurable (hX.prodMk hY)]; rfl

/-- The symmetric Bernoulli probability law `2⁻¹ • δ_0 + 2⁻¹ • δ_1` on `ℝ`. -/
noncomputable def symmBernoulliMeasure : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

/-- Definitional unfolding of `symmBernoulliMeasure`. -/
theorem symmBernoulliMeasure_def : symmBernoulliMeasure =
    (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
  rw [symmBernoulliMeasure]

/-- `symmBernoulliMeasure` is a probability measure on `ℝ`. -/
instance isProbabilityMeasure_symmBernoulliMeasure :
    IsProbabilityMeasure symmBernoulliMeasure :=
  ⟨by rw [symmBernoulliMeasure_def]; simp [ENNReal.inv_two_add_inv_two]⟩

/-- `symmBernoulliMeasure` has maximal lattice span `1`. -/
theorem hasMaximalLatticeSpan_symmBernoulliMeasure :
    HasMaximalLatticeSpan symmBernoulliMeasure 1 := by
  rw [symmBernoulliMeasure_def]; exact hasMaximalLatticeSpan_twoPoint_zero_one

/-- `symmBernoulliMeasure` has lattice span `1`. -/
theorem hasLatticeSpan_symmBernoulliMeasure : HasLatticeSpan symmBernoulliMeasure 1 :=
  hasMaximalLatticeSpan_symmBernoulliMeasure.hasLatticeSpan

/-- Integration against `symmBernoulliMeasure` averages the values at `0` and `1`. -/
theorem integral_symmBernoulliMeasure (f : ℝ → ℝ) :
    ∫ x, f x ∂symmBernoulliMeasure = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  rw [symmBernoulliMeasure_def, integral_add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))
    ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

/-- `symmBernoulliMeasure` is square-integrable (`MemLp id 2`). -/
theorem memLp_id_two_symmBernoulliMeasure : MemLp id 2 symmBernoulliMeasure :=
  MemLp.of_bound aestronglyMeasurable_id 1 (by rw [ae_iff, symmBernoulliMeasure_def]; simp)

/-- `symmBernoulliMeasure` has mean `2⁻¹`. -/
@[simp] theorem integral_id_symmBernoulliMeasure : ∫ x, x ∂symmBernoulliMeasure = 2⁻¹ := by
  rw [integral_symmBernoulliMeasure]; norm_num

/-- `symmBernoulliMeasure` has variance `4⁻¹`. -/
@[simp] theorem variance_id_symmBernoulliMeasure : Var[id; symmBernoulliMeasure] = 4⁻¹ := by
  rw [variance_eq_integral memLp_id_two_symmBernoulliMeasure.aemeasurable]
  simp only [id_eq, integral_id_symmBernoulliMeasure]; rw [integral_symmBernoulliMeasure]; norm_num

private lemma aemeasurable_of_map_eq_symmBernoulli {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ}
    (hf : P.map f = symmBernoulliMeasure) : AEMeasurable f P := by
  by_contra hnot
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hnot (IsProbabilityMeasure.ne_zero P)] at hf
  exact hasMaximalLatticeSpan_symmBernoulliMeasure.ne_dirac _ hf.symm

/-- The symmetric binomial probability law `Bin(n, 1 / 2)` on `ℝ`. -/
noncomputable def symmBinomialMeasure (n : ℕ) : Measure ℝ :=
  (ProbabilityTheory.binomial n ⟨2⁻¹, by constructor <;> norm_num⟩).map (Nat.cast : ℕ → ℝ)

/-- Definitional unfolding of `symmBinomialMeasure`. -/
theorem symmBinomialMeasure_def (n : ℕ) : symmBinomialMeasure n =
    (ProbabilityTheory.binomial n ⟨2⁻¹, by constructor <;> norm_num⟩).map
      (Nat.cast : ℕ → ℝ) := by
  rw [symmBinomialMeasure]

/-- `symmBinomialMeasure n` is a probability measure on `ℝ` for every `n : ℕ`. -/
instance isProbabilityMeasure_symmBinomialMeasure (n : ℕ) :
    IsProbabilityMeasure (symmBinomialMeasure n) := by
  rw [symmBinomialMeasure_def]; exact isProb_map (by fun_prop)

/-- `symmBinomialMeasure 0` is the Dirac mass at `0`. -/
@[simp] theorem symmBinomialMeasure_zero : symmBinomialMeasure 0 = Measure.dirac 0 := by
  simp [symmBinomialMeasure_def]

private lemma choose_mul_half_pow_eq (n k : ℕ) (h : (2 : ℝ)⁻¹ ∈ Set.Icc (0 : ℝ) 1) :
    (Nat.choose n k : ℝ) * ((⟨2⁻¹, h⟩ : unitInterval) : ℝ) ^ k *
      (1 - ((⟨2⁻¹, h⟩ : unitInterval) : ℝ)) ^ (n - k) =
      (Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  by_cases hkn : k ≤ n
  · change (Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ k * (1 - (2 : ℝ)⁻¹) ^ (n - k) = _
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, mul_assoc, ← pow_add, Nat.add_sub_of_le hkn]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]; simp

/-- Real singleton mass of `symmBinomialMeasure n` at `k : ℕ`. -/
theorem symmBinomialMeasure_real_singleton_nat (n k : ℕ) :
    (symmBinomialMeasure n).real {(k : ℝ)} = (Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n := by
  rw [symmBinomialMeasure_def, map_cast_binomial_real_singleton]
  exact choose_mul_half_pow_eq n k _

/-- Singleton mass of `symmBinomialMeasure n` at `k : ℕ` in `ℝ≥0∞`. -/
theorem symmBinomialMeasure_singleton_nat (n k : ℕ) :
    symmBinomialMeasure n {(k : ℝ)} = ENNReal.ofReal ((Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
  rw [symmBinomialMeasure_def, map_cast_binomial_singleton]
  exact congrArg ENNReal.ofReal (choose_mul_half_pow_eq n k _)

/-- Finite Dirac-sum decomposition of `symmBinomialMeasure n`. -/
theorem symmBinomialMeasure_eq_sum_dirac (n : ℕ) : symmBinomialMeasure n =
    ∑ k ∈ Finset.range (n + 1),
      ENNReal.ofReal ((Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n) • Measure.dirac (k : ℝ) := by
  rw [symmBinomialMeasure_def, map_cast_binomial_eq_sum_dirac, ← Nat.range_succ_eq_Iic]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [choose_mul_half_pow_eq]

/-- Integration against `symmBinomialMeasure n` as a finite binomial average. -/
theorem integral_symmBinomialMeasure (n : ℕ) (f : ℝ → ℝ) :
    ∫ x, f x ∂symmBinomialMeasure n =
      ∑ k ∈ Finset.range (n + 1), ((Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n) * f (k : ℝ) := by
  rw [symmBinomialMeasure_def, integral_map_cast_binomial, ← Nat.range_succ_eq_Iic]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_mul, choose_mul_half_pow_eq]

private lemma integrable_symmBinomialMeasure (n : ℕ) (f : ℝ → ℝ) :
    Integrable f (symmBinomialMeasure n) := by
  rw [symmBinomialMeasure_def]; exact integrable_map_cast_binomial f

private lemma lintegral_conv_symmBernoulli (ν : Measure ℝ) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂(ν ∗ symmBernoulliMeasure) =
      (2⁻¹ : ℝ≥0∞) * (∫⁻ x, φ x ∂ν) + (2⁻¹ : ℝ≥0∞) * (∫⁻ x, φ (x + 1) ∂ν) := by
  rw [Measure.lintegral_conv hφ]
  simp_rw [symmBernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, smul_eq_mul, add_zero]
  rw [lintegral_add_left (hφ.const_mul _), lintegral_const_mul _ hφ,
    lintegral_const_mul (2⁻¹ : ℝ≥0∞) (f := fun x ↦ φ (x + 1)) (hφ.comp (measurable_add_const 1))]

/-- **Convolution recursion for symmetric binomial laws**:
`Bin(n + 1, 1 / 2) = Bin(n, 1 / 2) ∗ Bern(1 / 2)`. -/
theorem symmBinomialMeasure_succ (n : ℕ) :
    symmBinomialMeasure (n + 1) = symmBinomialMeasure n ∗ symmBernoulliMeasure := by
  refine Measure.ext_of_lintegral _ fun φ hφ ↦ ?_
  have hsum_lint (m : ℕ) (ψ : ℝ → ℝ≥0∞) : ∫⁻ x, ψ x ∂symmBinomialMeasure m =
      ∑ k ∈ Finset.range (m + 1),
        ENNReal.ofReal ((Nat.choose m k : ℝ) * (2 : ℝ)⁻¹ ^ m) * ψ (k : ℝ) := by
    rw [symmBinomialMeasure_eq_sum_dirac, lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [lintegral_smul_measure, lintegral_dirac]; rfl
  rw [lintegral_conv_symmBernoulli _ hφ, hsum_lint (n + 1), hsum_lint n, hsum_lint n,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n,
    Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n]
  have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.cast_zero,
    Nat.cast_add]
  have hend (c : ℝ) : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) * φ c =
      (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n) * φ c) := by
    rw [← mul_assoc, hhalf, ← ENNReal.ofReal_mul (by positivity), pow_succ']
  have hmid : ∑ k ∈ Finset.range n,
        ENNReal.ofReal (((n + 1).choose (k + 1) : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1)) * φ ((k : ℝ) + 1) =
      ∑ k ∈ Finset.range n, ((2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal ((n.choose (k + 1) : ℝ) *
          (2 : ℝ)⁻¹ ^ n) * φ ((k : ℝ) + 1)) +
        (2⁻¹ : ℝ≥0∞) * (ENNReal.ofReal ((n.choose k : ℝ) * (2 : ℝ)⁻¹ ^ n) * φ ((k : ℝ) + 1))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc, ← mul_assoc, ← add_mul, hhalf, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 2; rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ']; ring
  rw [hend 0, hend ((n : ℝ) + 1), hmid, Finset.sum_add_distrib]; ac_rfl

/-- Law of a partial sum of `n` i.i.d. symmetric Bernoulli random variables is
`symmBinomialMeasure n`. -/
theorem symmBinomialMeasure_eq_map_sum_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ → Ω → ℝ} (hindep : iIndepFun B P)
    (hB : ∀ i, P.map (B i) = symmBernoulliMeasure) (n : ℕ) :
    P.map (fun ω ↦ ∑ i ∈ Finset.range n, B i ω) = symmBinomialMeasure n := by
  have hBaem : ∀ i, AEMeasurable (B i) P := fun i ↦ aemeasurable_of_map_eq_symmBernoulli (hB i)
  induction n with
  | zero => simp [Measure.map_const]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [map_add_eq_conv_of_indepFun (Finset.aemeasurable_fun_sum _ fun i _ ↦ hBaem i) (hBaem n)
      (by convert hindep.indepFun_sum_range_succ₀ hBaem n using 1; ext ω; simp),
      ih, hB n, symmBinomialMeasure_succ]

/-- `symmBinomialMeasure n` has lattice span `1` for every `n : ℕ`. -/
theorem hasLatticeSpan_symmBinomialMeasure (n : ℕ) : HasLatticeSpan (symmBinomialMeasure n) 1 := by
  induction n with
  | zero => rw [symmBinomialMeasure_zero]; exact ⟨zero_lt_one, 0, by simp [ae_dirac_eq]⟩
  | succ n ih => rw [symmBinomialMeasure_succ]; exact ih.conv hasLatticeSpan_symmBernoulliMeasure

/-- Convolving any lattice probability law of span `1` with `symmBernoulliMeasure` yields maximal
lattice span `1`. -/
theorem hasMaximalLatticeSpan_conv_symmBernoulliMeasure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : HasLatticeSpan μ 1) : HasMaximalLatticeSpan (μ ∗ symmBernoulliMeasure) 1 := by
  refine ⟨hμ.conv hasLatticeSpan_symmBernoulliMeasure, fun h' ⟨hh'_pos, b, hb_ae⟩ ↦ ?_⟩
  obtain ⟨_, a, ha_ae⟩ := hμ
  obtain ⟨k₀, hk₀⟩ : ∃ k : ℤ, μ {a + (k : ℝ) * 1} ≠ 0 := by
    by_contra! hall
    have h0 : (∑' k : ℤ, μ.real {a + (k : ℝ) * 1}) = 0 :=
      (tsum_congr fun k ↦ by rw [Measure.real, hall k, ENNReal.toReal_zero]).trans tsum_zero
    linarith [tsum_measureReal_lattice_eq_one (μ := μ) one_ne_zero ha_ae]
  set x₀ : ℝ := a + (k₀ : ℝ) * 1
  have hconv_apply (s : Set ℝ) (hs : MeasurableSet s) : (μ ∗ symmBernoulliMeasure) s =
      (2⁻¹ : ℝ≥0∞) * μ s + (2⁻¹ : ℝ≥0∞) * μ ((fun x ↦ x + 1) ⁻¹' s) := by
    rw [← lintegral_indicator_one hs, lintegral_conv_symmBernoulli μ (measurable_one.indicator hs),
      lintegral_indicator_one hs,
      show (fun x ↦ s.indicator (1 : ℝ → ℝ≥0∞) (x + 1)) = ((fun x ↦ x + 1) ⁻¹' s).indicator 1 from
        funext fun x ↦ by by_cases hx : x + 1 ∈ s <;> simp [hx],
      lintegral_indicator_one ((measurable_add_const 1) hs)]
  have hhalf_ne : (2⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
  have hmem (z : ℝ) (hz : (μ ∗ symmBernoulliMeasure) {z} ≠ 0) :
      z ∈ Set.range (fun k : ℤ ↦ b + (k : ℝ) * h') := by
    by_contra hnot; exact hz (measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hb_ae))
  obtain ⟨j₀, hj₀⟩ := hmem x₀ (by
    rw [hconv_apply {x₀} (measurableSet_singleton x₀)]
    exact fun h0 ↦ mul_ne_zero hhalf_ne hk₀ (add_eq_zero.1 h0).1)
  obtain ⟨j₁, hj₁⟩ := hmem (x₀ + 1) (by
    rw [hconv_apply {x₀ + 1} (measurableSet_singleton (x₀ + 1)),
      show (fun x : ℝ ↦ x + 1) ⁻¹' {x₀ + 1} = {x₀} by ext x; simp]
    exact fun h0 ↦ mul_ne_zero hhalf_ne hk₀ (add_eq_zero.1 h0).2)
  have hdiff : ((j₁ - j₀ : ℤ) : ℝ) * h' = 1 := by push_cast; linarith
  have hj_pos : (0 : ℤ) < j₁ - j₀ := by
    exact_mod_cast pos_of_mul_pos_left (hdiff ▸ zero_lt_one) hh'_pos.le
  have hj_ge : (1 : ℝ) ≤ ((j₁ - j₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ j₁ - j₀)
  nlinarith

/-- For `n ≥ 1`, `symmBinomialMeasure n` has maximal lattice span `1`. -/
theorem hasMaximalLatticeSpan_symmBinomialMeasure {n : ℕ} (hn : 1 ≤ n) :
    HasMaximalLatticeSpan (symmBinomialMeasure n) 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [symmBinomialMeasure_succ]
  exact hasMaximalLatticeSpan_conv_symmBernoulliMeasure (hasLatticeSpan_symmBinomialMeasure m)

/-- `symmBinomialMeasure n` is square-integrable (`MemLp id 2`) for every `n : ℕ`. -/
theorem memLp_id_two_symmBinomialMeasure : ∀ n : ℕ, MemLp id 2 (symmBinomialMeasure n)
  | 0 => by
    rw [symmBinomialMeasure_zero]
    exact MemLp.of_bound aestronglyMeasurable_id 0 (by rw [ae_dirac_eq]; simp)
  | n + 1 => by
    rw [symmBinomialMeasure_succ]
    exact memLp_id_two_conv (memLp_id_two_symmBinomialMeasure n) memLp_id_two_symmBernoulliMeasure

/-- `symmBinomialMeasure n` has mean `n / 2`. -/
@[simp] theorem integral_id_symmBinomialMeasure :
    ∀ n : ℕ, ∫ x, x ∂symmBinomialMeasure n = (n : ℝ) / 2
  | 0 => by simp
  | n + 1 => by
    rw [symmBinomialMeasure_succ,
      integral_id_conv ((memLp_id_two_symmBinomialMeasure n).integrable one_le_two)
        (memLp_id_two_symmBernoulliMeasure.integrable one_le_two),
      integral_id_symmBinomialMeasure n, integral_id_symmBernoulliMeasure]; push_cast; ring

/-- `symmBinomialMeasure n` has variance `n / 4`. -/
@[simp] theorem variance_id_symmBinomialMeasure :
    ∀ n : ℕ, Var[id; symmBinomialMeasure n] = (n : ℝ) / 4
  | 0 => by simp
  | n + 1 => by
    rw [symmBinomialMeasure_succ,
      variance_id_conv (memLp_id_two_symmBinomialMeasure n) memLp_id_two_symmBernoulliMeasure,
      variance_id_symmBinomialMeasure n, variance_id_symmBernoulliMeasure]; push_cast; ring

private lemma integral_sub_sq_symmBinomialMeasure (n : ℕ) :
    ∫ x, (x - (n : ℝ) / 2) ^ 2 ∂symmBinomialMeasure n = (n : ℝ) / 4 := by
  have h := (variance_eq_integral (memLp_id_two_symmBinomialMeasure n).aemeasurable).symm
  simp only [id_eq, integral_id_symmBinomialMeasure] at h; rw [h, variance_id_symmBinomialMeasure]

/-- Exact 4th central moment of `symmBinomialMeasure n`: `(3 n^2 - 2 n) / 16`. -/
theorem integral_sub_pow_four_symmBinomialMeasure :
    ∀ n : ℕ, ∫ x, (x - (n : ℝ) / 2) ^ 4 ∂symmBinomialMeasure n =
      (3 * (n : ℝ) ^ 2 - 2 * (n : ℝ)) / 16
  | 0 => by simp
  | n + 1 => by
    rw [symmBinomialMeasure_succ,
      integral_conv (f := fun z : ℝ ↦ (z - ((n + 1 : ℕ) : ℝ) / 2) ^ 4)
        (by rw [← symmBinomialMeasure_succ]; exact integrable_symmBinomialMeasure (n + 1) _)]
    simp_rw [show ∀ x : ℝ, ∫ y, (x + y - ((n + 1 : ℕ) : ℝ) / 2) ^ 4 ∂symmBernoulliMeasure =
      (x - (n : ℝ) / 2) ^ 4 + (3 / 2 : ℝ) * (x - (n : ℝ) / 2) ^ 2 + 16⁻¹ from fun x ↦ by
        rw [integral_symmBernoulliMeasure]; push_cast; ring]
    rw [integral_add (integrable_symmBinomialMeasure n
        (fun x ↦ (x - (n : ℝ) / 2) ^ 4 + (3 / 2 : ℝ) * (x - (n : ℝ) / 2) ^ 2)) (integrable_const _),
      integral_add (integrable_symmBinomialMeasure n (fun x ↦ (x - (n : ℝ) / 2) ^ 4))
        (integrable_symmBinomialMeasure n (fun x ↦ (3 / 2 : ℝ) * (x - (n : ℝ) / 2) ^ 2)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_sub_pow_four_symmBinomialMeasure n, integral_sub_sq_symmBinomialMeasure]
    push_cast; ring

/-- Upper bound `3 / 16 * n^2` on the 4th central moment of `symmBinomialMeasure n`. -/
theorem integral_sub_pow_four_symmBinomialMeasure_le (n : ℕ) :
    ∫ x, (x - (n : ℝ) / 2) ^ 4 ∂symmBinomialMeasure n ≤ 3 / 16 * (n : ℝ) ^ 2 := by
  rw [integral_sub_pow_four_symmBinomialMeasure]; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Upper bound `n * √n / 4` on the 3rd absolute central moment of `symmBinomialMeasure n`. -/
theorem integral_abs_sub_pow_three_symmBinomialMeasure_le (n : ℕ) :
    ∫ x, |x - (n : ℝ) / 2| ^ 3 ∂symmBinomialMeasure n ≤ (n : ℝ) * Real.sqrt n / 4 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set s : ℝ := Real.sqrt n; have hs_sq : s ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hpt (x : ℝ) : 2 * s * |x - (n : ℝ) / 2| ^ 3 ≤
      (n : ℝ) * (x - (n : ℝ) / 2) ^ 2 + (x - (n : ℝ) / 2) ^ 4 := by
    set u : ℝ := x - (n : ℝ) / 2
    have hsq : 0 ≤ (s * |u| - u ^ 2) ^ 2 := sq_nonneg _
    rw [sub_sq, mul_pow, hs_sq, sq_abs,
      show 2 * (s * |u|) * u ^ 2 = 2 * s * (|u| * u ^ 2) by ring,
      show |u| * u ^ 2 = |u| ^ 3 by rw [← sq_abs u]; ring] at hsq
    linarith
  have hint := integral_mono (integrable_symmBinomialMeasure n _)
    (integrable_symmBinomialMeasure n
      (fun x ↦ (n : ℝ) * (x - (n : ℝ) / 2) ^ 2 + (x - (n : ℝ) / 2) ^ 4)) hpt
  rw [integral_const_mul,
    integral_add (integrable_symmBinomialMeasure n (fun x ↦ (n : ℝ) * (x - (n : ℝ) / 2) ^ 2))
      (integrable_symmBinomialMeasure n (fun x ↦ (x - (n : ℝ) / 2) ^ 4)),
    integral_const_mul, integral_sub_sq_symmBinomialMeasure] at hint
  have h4 := integral_sub_pow_four_symmBinomialMeasure_le n
  have hns : 2 * s * ((n : ℝ) * s / 4) = (n : ℝ) ^ 2 / 2 := by
    rw [show 2 * s * ((n : ℝ) * s / 4) = (n : ℝ) * s ^ 2 / 2 by ring, hs_sq]; ring
  exact le_of_mul_le_mul_left (a := 2 * s) (by nlinarith [sq_nonneg (n : ℝ)])
    (mul_pos two_pos (Real.sqrt_pos.2 hn_pos))

end BernoulliAndBinomial

/-! ### Section 2: Non-Asymptotic Binomial Entropy (`demoivreentropy`) -/

section BinomialEntropy

private lemma log_stirlingSeq_sub_log_sqrt_pi_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log √Real.pi ≤ 1 / (12 * (n : ℝ)) := by
  have hstep (k : ℕ) : Real.log (Stirling.stirlingSeq (n + k)) -
      Real.log (Stirling.stirlingSeq (n + (k + 1))) ≤
        1 / (12 * ((n + k : ℕ) : ℝ)) - 1 / (12 * ((n + (k + 1) : ℕ) : ℝ)) := by
    refine (Stirling.log_stirlingSeq_sdiff_le (n + k)).trans_eq ?_
    have hk1 : (0 : ℝ) < (n + k : ℕ) := Nat.cast_pos.2 (by omega)
    have hk2 : (0 : ℝ) < (n + (k + 1) : ℕ) := Nat.cast_pos.2 (by omega)
    push_cast; field_simp [hk1.ne', hk2.ne']; ring
  have hbound (N : ℕ) : Real.log (Stirling.stirlingSeq n) -
      Real.log (Stirling.stirlingSeq (n + N)) ≤ 1 / (12 * (n : ℝ)) := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) ↦ hstep k
    rw [Finset.sum_range_sub' (fun k ↦ Real.log (Stirling.stirlingSeq (n + k))) N,
      Finset.sum_range_sub' (fun k ↦ 1 / (12 * ((n + k : ℕ) : ℝ))) N] at hsum
    simp only [add_zero] at hsum
    linarith [show (0 : ℝ) ≤ 1 / (12 * ((n + N : ℕ) : ℝ)) by positivity]
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (Stirling.stirlingSeq (n + N))) atTop
      (𝓝 (Real.log √Real.pi)) :=
    ((Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
      (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n))).congr
        fun _ ↦ by simp [add_comm]
  exact le_of_tendsto (tendsto_const_nhds.sub hlog) (Eventually.of_forall hbound)

private lemma sqrt_nat_le {k : ℕ} (hk : 1 ≤ k) : Real.sqrt k ≤ (k : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ k by positivity), Real.sqrt_nonneg k]

private lemma central_binomial_le_robbins {m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) ≤
      (Real.sqrt (Real.pi * m))⁻¹ * Real.exp (1 / (24 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hchoose : (Nat.choose (2 * m) m : ℝ) * (Nat.factorial m : ℝ) ^ 2 =
      (Nat.factorial (2 * m) : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    rw [show 2 * m - m = m by omega, mul_assoc, ← sq] at h; exact_mod_cast h
  have hratio : Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 =
      (Nat.choose (2 * m) m : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) * Real.sqrt m := by
    rw [Stirling.stirlingSeq, Stirling.stirlingSeq, ← hchoose,
      show Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = 2 * Real.sqrt m by
        rw [Nat.cast_mul, Nat.cast_ofNat, show (2 : ℝ) * (2 * m) = 2 ^ 2 * m by ring,
          Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two],
      show (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
        (2 : ℝ) ^ (2 * m) * ((m : ℝ) / Real.exp 1) ^ (2 * m) by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow],
      div_pow (Nat.factorial m : ℝ), mul_pow, Real.sq_sqrt (by positivity),
      show (((m : ℝ) / Real.exp 1) ^ m) ^ 2 = ((m : ℝ) / Real.exp 1) ^ (2 * m) by
        rw [← pow_mul, mul_comm], inv_pow]
    have hmf : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
    have hsm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.2 hm_pos).ne'
    have hpe : ((m : ℝ) / Real.exp 1) ^ (2 * m) ≠ 0 := by positivity
    field_simp [hmf, hsm, hpe, hm_pos.ne']; nlinarith [Real.sq_sqrt hm_pos.le]
  have hnum : Stirling.stirlingSeq (2 * m) ≤ √Real.pi * Real.exp (1 / (24 * (m : ℝ))) := by
    have hlog := log_stirlingSeq_sub_log_sqrt_pi_le (show 1 ≤ 2 * m by omega)
    rw [show 12 * ((2 * m : ℕ) : ℝ) = 24 * (m : ℝ) by push_cast; ring] at hlog
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 2 * m ≠ 0 by omega)
    have hexp := Real.exp_le_exp.2 (show Real.log (Stirling.stirlingSeq (2 * m)) ≤
        Real.log √Real.pi + 1 / (24 * (m : ℝ)) by linarith)
    rwa [Real.exp_log (hk ▸ Stirling.stirlingSeq'_pos k), Real.exp_add,
      Real.exp_log (Real.sqrt_pos.2 Real.pi_pos)] at hexp
  have hdiv : Stirling.stirlingSeq (2 * m) / (Stirling.stirlingSeq m) ^ 2 ≤
      (√Real.pi)⁻¹ * Real.exp (1 / (24 * (m : ℝ))) := by
    refine (div_le_div₀ (by positivity) hnum Real.pi_pos (by
      have := Stirling.sqrt_pi_le_stirlingSeq (show m ≠ 0 by omega)
      nlinarith [Real.sq_sqrt Real.pi_pos.le, Real.sqrt_nonneg Real.pi])).trans_eq ?_
    have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hsp, Real.pi_pos.ne']; nlinarith [Real.sq_sqrt Real.pi_pos.le]
  rw [hratio] at hdiv
  refine ((le_div_iff₀ (Real.sqrt_pos.2 hm_pos)).2 hdiv).trans_eq ?_
  rw [Real.sqrt_mul Real.pi_pos.le, mul_inv]; ring

private lemma exp_sub_half_sq_le_one_add {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (x - x ^ 2 / 2) ≤ 1 + x := by
  let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt φ (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht1 : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ici.1 ht]
    refine ((((hasDerivAt_id' t).const_add (1 : ℝ)).log ht1.ne').sub
      ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv ?_
    field_simp [ht1.ne']; ring
  have hle : 0 ≤ φ x := by
    simpa [φ] using monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t (interior_subset ht)).deriv]
        exact div_nonneg (sq_nonneg t) (by linarith [Set.mem_Ici.1 (interior_subset ht)]))
      (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  exact (Real.exp_le_exp.2 (show x - x ^ 2 / 2 ≤ Real.log (1 + x) by dsimp [φ] at hle; linarith)
    ).trans_eq (Real.exp_log (by linarith))

private lemma sum_range_odd_real : ∀ k : ℕ, ∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1) = (k : ℝ) ^ 2
  | 0 => by simp
  | k + 1 => by rw [Finset.sum_range_succ, sum_range_odd_real k]; push_cast; ring

private lemma sum_range_succ_sq_le_cube :
    ∀ k : ℕ, ∑ j ∈ Finset.range k, ((j : ℝ) + 1) ^ 2 ≤ (k : ℝ) ^ 3
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ]; push_cast
    nlinarith [sum_range_succ_sq_le_cube k, Nat.cast_nonneg (α := ℝ) k]

private lemma feller_symmBinomial_nat_bound {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ 2 * m) :
    (Nat.choose (2 * m) i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) ≤
      (Real.sqrt (Real.pi * m))⁻¹ *
        Real.exp (-((i : ℝ) - m) ^ 2 / m + |(i : ℝ) - m| ^ 3 / (2 * (m : ℝ) ^ 2) +
          1 / (24 * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hcombine (k : ℕ) (hk : k ≤ m) :
      (Nat.choose (2 * m) (m + k) : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m) ≤
        (Real.sqrt (Real.pi * m))⁻¹ *
          Real.exp (-(k : ℝ) ^ 2 / m + (k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2) + 1 / (24 * (m : ℝ))) := by
    have hprod_ch : ∀ r ≤ m, (Nat.choose (2 * m) (m + r) : ℝ) =
        (Nat.choose (2 * m) m : ℝ) *
          ∏ j ∈ Finset.range r, (((m : ℝ) - j) / ((m : ℝ) + j + 1)) := fun r hr ↦ by
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Finset.prod_range_succ, ← mul_assoc, ← ihr (by omega)]
        have hch := Nat.choose_succ_right_eq (2 * m) (m + r)
        rw [show 2 * m - (m + r) = m - r by omega] at hch
        have hchR : ((2 * m).choose (m + r + 1) : ℝ) * ((m + r + 1 : ℕ) : ℝ) =
            ((2 * m).choose (m + r) : ℝ) * ((m - r : ℕ) : ℝ) := by exact_mod_cast hch
        rw [Nat.cast_sub (by omega : r ≤ m)] at hchR; push_cast at hchR
        rw [← mul_div_assoc, eq_div_iff (by positivity : (m : ℝ) + (r : ℝ) + 1 ≠ 0), ← add_assoc]
        linarith
    have hprod_le : ∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((m : ℝ) + j + 1)) ≤
        ∏ j ∈ Finset.range k,
          Real.exp (-(2 * (j : ℝ) + 1) / m + ((j : ℝ) + 1) ^ 2 / (2 * (m : ℝ) ^ 2)) :=
      Finset.prod_le_prod₀ (fun j hj ↦ div_nonneg (sub_nonneg.2
        (by exact_mod_cast (show j ≤ m by have := Finset.mem_range.1 hj; omega))) (by positivity))
        fun j _ ↦ by
          have hnum : 1 - (j : ℝ) / m ≤ Real.exp (-(j : ℝ) / m) := by
            rw [show 1 - (j : ℝ) / m = -(j : ℝ) / m + 1 by ring]; exact Real.add_one_le_exp _
          rw [show ((m : ℝ) - j) / ((m : ℝ) + j + 1) = (1 - (j : ℝ) / m) / (1 + ((j : ℝ) + 1) / m)
            by field_simp [hm_pos.ne']; ring]
          refine (div_le_div₀ (Real.exp_pos _).le hnum (Real.exp_pos _)
            (exp_sub_half_sq_le_one_add (by positivity))).trans_eq ?_
          rw [← Real.exp_sub]; congr 1; field_simp [hm_pos.ne']; ring
    have hprod_exp : ∏ j ∈ Finset.range k, (((m : ℝ) - j) / ((m : ℝ) + j + 1)) ≤
        Real.exp (-(k : ℝ) ^ 2 / m + (k : ℝ) ^ 3 / (2 * (m : ℝ) ^ 2)) := by
      refine hprod_le.trans ?_
      rw [← Real.exp_sum, Finset.sum_add_distrib,
        show ∑ j ∈ Finset.range k, -(2 * (j : ℝ) + 1) / m =
          -(∑ j ∈ Finset.range k, (2 * (j : ℝ) + 1)) / m by
          simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div],
        sum_range_odd_real, ← Finset.sum_div]
      gcongr; exact sum_range_succ_sq_le_cube k
    rw [hprod_ch k hk, mul_right_comm]
    refine ((mul_le_mul_of_nonneg_left hprod_exp (by positivity)).trans
      (mul_le_mul_of_nonneg_right (central_binomial_le_robbins hm) (Real.exp_pos _).le)).trans_eq ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rcases le_or_gt m i with hmi | him
  · set k : ℕ := i - m
    rw [show (i : ℝ) - m = (k : ℝ) by rw [show i = m + k by omega]; push_cast; ring,
      show i = m + k by omega, abs_of_nonneg (Nat.cast_nonneg k)]
    exact hcombine k (by omega)
  · set k : ℕ := m - i
    rw [show (2 * m).choose i = (2 * m).choose (m + k) by
        rw [← Nat.choose_symm hi, show 2 * m - i = m + k by omega],
      show (i : ℝ) - m = -(k : ℝ) by
        linarith [show (i : ℝ) + k = m by exact_mod_cast (show i + k = m by omega)],
      neg_sq, abs_neg, abs_of_nonneg (Nat.cast_nonneg k)]
    exact hcombine k (by omega)

/-- **Feller's finite-`n` upper bound** (`eq:feller`) on symmetric binomial probabilities
for even `n = 2 * m` (`m ≥ 1`) and all `-m ≤ k ≤ m`. -/
theorem feller_symmBinomial_bound {m : ℕ} (hm : 1 ≤ m) {k : ℤ}
    (hk_lo : -(m : ℤ) ≤ k) (hk_hi : k ≤ m) :
    (symmBinomialMeasure (2 * m)).real {(((m : ℤ) + k : ℤ) : ℝ)} ≤
      (Real.sqrt (Real.pi * (2 * m : ℕ) / 2))⁻¹ *
        Real.exp (-2 * (k : ℝ) ^ 2 / (2 * m : ℕ) +
          3 * |(k : ℝ)| ^ 3 / ((2 * m : ℕ) : ℝ) ^ 2 + 1 / (12 * (2 * m : ℕ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set i : ℕ := ((m : ℤ) + k).toNat
  have hi_eq : (i : ℤ) = (m : ℤ) + k := Int.toNat_of_nonneg (by omega)
  rw [show (((m : ℤ) + k : ℤ) : ℝ) = (i : ℝ) by exact_mod_cast hi_eq.symm,
    symmBinomialMeasure_real_singleton_nat]
  refine (feller_symmBinomial_nat_bound hm (by omega : i ≤ 2 * m)).trans ?_
  rw [show (i : ℝ) - m = (k : ℝ) by linarith [show (i : ℝ) = m + k by exact_mod_cast hi_eq],
    show Real.pi * ((2 * m : ℕ) : ℝ) / 2 = Real.pi * m by push_cast; ring]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have h2 : |(k : ℝ)| ^ 3 / (2 * (m : ℝ) ^ 2) ≤ 3 * |(k : ℝ)| ^ 3 / ((2 * m : ℕ) : ℝ) ^ 2 := by
    rw [show |(k : ℝ)| ^ 3 / (2 * (m : ℝ) ^ 2) = 2 * |(k : ℝ)| ^ 3 / ((2 * m : ℕ) : ℝ) ^ 2 by
      push_cast; field_simp [hm_pos.ne']]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg (abs_nonneg (k : ℝ)) 3])
      (by positivity)
  linarith [show -(k : ℝ) ^ 2 / m = -2 * (k : ℝ) ^ 2 / ((2 * m : ℕ) : ℝ) by
      push_cast; field_simp [hm_pos.ne'],
    show 1 / (24 * (m : ℝ)) = 1 / (12 * ((2 * m : ℕ) : ℝ)) by
      push_cast; field_simp [hm_pos.ne']; ring]

private lemma toReal_shannonEntropy_symmBinomialMeasure (n : ℕ) :
    (shannonEntropy (symmBinomialMeasure n)).toReal =
      ∑ k ∈ Finset.range (n + 1), Real.negMulLog ((Nat.choose n k : ℝ) * (2 : ℝ)⁻¹ ^ n) := by
  rw [shannonEntropy_def, tsum_eq_sum (s := (Finset.range (n + 1)).image (Nat.cast : ℕ → ℝ))
      (fun x hx ↦ by
        have h0 : symmBinomialMeasure n {x} = 0 := by
          rw [symmBinomialMeasure_eq_sum_dirac, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hne : (k : ℝ) ≠ x := fun h ↦ hx (Finset.mem_image.2 ⟨k, hk, h⟩)
          simp [Measure.dirac_apply' _ (measurableSet_singleton x), hne]
        simp [Measure.real, h0]),
    Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [symmBinomialMeasure_real_singleton_nat, ENNReal.toReal_ofReal]
  exact Real.negMulLog_nonneg (by positivity)
    (by rw [← symmBinomialMeasure_real_singleton_nat]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)

private lemma demoivreentropy_even_lower {m : ℕ} (hm : 1 ≤ m) :
    2⁻¹ * Real.log (2⁻¹ * Real.pi * Real.exp 1) -
      1 / (2 * Real.sqrt (2 * m : ℕ)) - 1 / (24 * (m : ℝ)) ≤
      (shannonEntropy (symmBinomialMeasure (2 * m))).toReal -
        Real.log (Real.sqrt (2 * m : ℕ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.2 (by omega)
  set p : ℕ → ℝ := fun i ↦ (Nat.choose (2 * m) i : ℝ) * (2 : ℝ)⁻¹ ^ (2 * m)
  have hsum : ∑ i ∈ Finset.range (2 * m + 1),
      p i * (2⁻¹ * Real.log (Real.pi * m) + ((i : ℝ) - m) ^ 2 / m -
        |(i : ℝ) - m| ^ 3 / (2 * (m : ℝ) ^ 2) - 1 / (24 * (m : ℝ))) ≤
      (shannonEntropy (symmBinomialMeasure (2 * m))).toReal := by
    rw [toReal_shannonEntropy_symmBinomialMeasure]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ 2 * m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hpi_pos : 0 < p i := mul_pos (Nat.cast_pos.2 (Nat.choose_pos hi_le)) (by positivity)
    have hlog := Real.log_le_log hpi_pos (feller_symmBinomial_nat_bound hm hi_le)
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp, div_eq_inv_mul, neg_div] at hlog
    dsimp only [p] at hlog hpi_pos ⊢; rw [Real.negMulLog]
    linarith [mul_le_mul_of_nonneg_left hlog hpi_pos.le]
  have h1 : ∑ i ∈ Finset.range (2 * m + 1), p i = 1 := by
    have h := integral_symmBinomialMeasure (2 * m) (fun _ ↦ (1 : ℝ))
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h; exact h.symm
  have h2 : ∑ i ∈ Finset.range (2 * m + 1), p i * ((i : ℝ) - m) ^ 2 = (m : ℝ) / 2 := by
    have h := integral_symmBinomialMeasure (2 * m) (fun x ↦ (x - ((2 * m : ℕ) : ℝ) / 2) ^ 2)
    rw [integral_sub_sq_symmBinomialMeasure, show ((2 * m : ℕ) : ℝ) / 2 = m by push_cast; ring,
      show ((2 * m : ℕ) : ℝ) / 4 = m / 2 by push_cast; ring] at h; exact h.symm
  have h3 : ∑ i ∈ Finset.range (2 * m + 1), p i * |(i : ℝ) - m| ^ 3 ≤
      ((2 * m : ℕ) : ℝ) * Real.sqrt (2 * m : ℕ) / 4 := by
    have h := integral_symmBinomialMeasure (2 * m) (fun x ↦ |x - ((2 * m : ℕ) : ℝ) / 2| ^ 3)
    have h3le := integral_abs_sub_pow_three_symmBinomialMeasure_le (2 * m)
    rw [show ((2 * m : ℕ) : ℝ) / 2 = m by push_cast; ring] at h h3le; exact h.symm.trans_le h3le
  have hexpand : ∑ i ∈ Finset.range (2 * m + 1),
      p i * (2⁻¹ * Real.log (Real.pi * m) + ((i : ℝ) - m) ^ 2 / m -
        |(i : ℝ) - m| ^ 3 / (2 * (m : ℝ) ^ 2) - 1 / (24 * (m : ℝ))) =
      (2⁻¹ * Real.log (Real.pi * m) - 1 / (24 * (m : ℝ))) *
          (∑ i ∈ Finset.range (2 * m + 1), p i) +
        (∑ i ∈ Finset.range (2 * m + 1), p i * ((i : ℝ) - m) ^ 2) / m -
        (∑ i ∈ Finset.range (2 * m + 1), p i * |(i : ℝ) - m| ^ 3) / (2 * (m : ℝ) ^ 2) := by
    simp_rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexpand, h1, mul_one, h2, div_div, mul_comm (2 : ℝ) m,
    show (m : ℝ) / ((m : ℝ) * 2) = 2⁻¹ by field_simp [hm_pos.ne']] at hsum
  have h3_div : (∑ i ∈ Finset.range (2 * m + 1), p i * |(i : ℝ) - m| ^ 3) / (2 * (m : ℝ) ^ 2) ≤
      1 / (2 * Real.sqrt (2 * m : ℕ)) := by
    refine (div_le_div_of_nonneg_right h3 (by positivity)).trans_eq ?_
    field_simp [hm_pos.ne', (Real.sqrt_pos.2 h2m_pos).ne']
    nlinarith [Real.sq_sqrt h2m_pos.le, show ((2 * m : ℕ) : ℝ) = 2 * m by push_cast; ring]
  have hlog_id : Real.log (Real.sqrt (2 * m : ℕ)) +
      2⁻¹ * Real.log (2⁻¹ * Real.pi * Real.exp 1) = 2⁻¹ * Real.log (Real.pi * m) + 2⁻¹ := by
    rw [Real.log_sqrt h2m_pos.le,
      Real.log_mul (by positivity : (2⁻¹ * Real.pi : ℝ) ≠ 0) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [show Real.log ((2 * m : ℕ) : ℝ) + Real.log (2⁻¹ * Real.pi) =
      Real.log (Real.pi * m) by
      rw [← Real.log_mul h2m_pos.ne' (by positivity)]; congr 1; push_cast; ring]
  linarith

private lemma demoivreentropy_upper {n : ℕ} (hn : 1 ≤ n) :
    (shannonEntropy (symmBinomialMeasure n)).toReal - Real.log (Real.sqrt n) ≤
      2⁻¹ * Real.log (2⁻¹ * Real.pi * Real.exp 1) + 1 / (6 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm := toReal_shannonEntropy_add_log_le
    (hasLatticeSpan_symmBinomialMeasure n) (memLp_id_two_symmBinomialMeasure n)
  rw [Real.log_one, add_zero, variance_id_symmBinomialMeasure, one_pow,
    show 2 * Real.pi * Real.exp 1 * ((n : ℝ) / 4 + 1 / 12) =
      ((n : ℝ) * (2⁻¹ * Real.pi * Real.exp 1)) * (1 + 1 / (3 * (n : ℝ))) by
      field_simp [hn_pos.ne']; ring,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hn_pos.ne' (by positivity)] at hm
  have hlog_le := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (n : ℝ)) by positivity)
  rw [Real.log_sqrt hn_pos.le]
  linarith [show 2⁻¹ * (1 / (3 * (n : ℝ))) = 1 / (6 * (n : ℝ)) by ring]

/-- **Proposition `demoivreentropy` (Binomial entropy, `arXiv:2106.00514` Section 3)**:
for all `n ≥ 2`, `|H(Bin(n, 1 / 2)) - log √n - 2⁻¹ * log (2⁻¹ * π * e)| ≤ 4 / √n`. -/
theorem demoivreentropy {n : ℕ} (hn : 2 ≤ n) :
    |((shannonEntropy (symmBinomialMeasure n)).toReal - Real.log (Real.sqrt n)) -
      2⁻¹ * Real.log (2⁻¹ * Real.pi * Real.exp 1)| ≤ 4 / Real.sqrt n := by
  have hn1 : 1 ≤ n := by omega
  have hsr_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn1)
  rw [abs_le]; constructor
  · rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul] at hn ⊢
      have hm : 1 ≤ m := by omega
      have hsr : 0 < Real.sqrt (2 * m : ℕ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (by omega))
      have h1 : 1 / (24 * (m : ℝ)) ≤ 1 / Real.sqrt (2 * m : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) hsr]
        have hle := sqrt_nat_le (show 1 ≤ 2 * m by omega); push_cast at hle ⊢; linarith
      have h2 : 1 / (2 * Real.sqrt (2 * m : ℕ)) ≤ 1 / Real.sqrt (2 * m : ℕ) :=
        div_le_div_of_nonneg_left zero_le_one hsr (by linarith)
      linarith [demoivreentropy_even_lower hm,
        show (1 / Real.sqrt (2 * m : ℕ) : ℝ) + 1 / Real.sqrt (2 * m : ℕ) ≤
          4 / Real.sqrt (2 * m : ℕ) by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hsr.le]
    · have hm : 1 ≤ m := by omega
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have h2m_pos : (0 : ℝ) < (2 * m : ℕ) := Nat.cast_pos.2 (by omega)
      have h2m1_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := Nat.cast_pos.2 (by omega)
      have hsr : 0 < Real.sqrt (2 * m + 1 : ℕ) := Real.sqrt_pos.2 h2m1_pos
      have hent_le : (shannonEntropy (symmBinomialMeasure (2 * m))).toReal ≤
          (shannonEntropy (symmBinomialMeasure (2 * m + 1))).toReal :=
        ENNReal.toReal_mono (shannonEntropy_ne_top_of_hasLatticeSpan_of_memLp_two
          (hasLatticeSpan_symmBinomialMeasure _) (memLp_id_two_symmBinomialMeasure _))
          (by
            rw [symmBinomialMeasure_succ]
            exact shannonEntropy_le_shannonEntropy_conv_of_isRealLatticeLaw
              hasLatticeSpan_symmBernoulliMeasure.isRealLatticeLaw)
      have hlog_gap : Real.log (Real.sqrt (2 * m + 1 : ℕ)) - Real.log (Real.sqrt (2 * m : ℕ)) ≤
          1 / (4 * (m : ℝ)) := by
        rw [Real.log_sqrt h2m1_pos.le, Real.log_sqrt h2m_pos.le, ← sub_div,
          ← Real.log_div h2m1_pos.ne' h2m_pos.ne',
          show ((2 * m + 1 : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) = 1 + 1 / (2 * (m : ℝ)) by
            push_cast; field_simp [hm_pos.ne']]
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (2 * (m : ℝ)) by positivity),
          show (1 / (2 * (m : ℝ))) / 2 = 1 / (4 * (m : ℝ)) by ring]
      have hpart1 : 1 / (2 * Real.sqrt (2 * m : ℕ)) ≤ 1 / Real.sqrt (2 * m + 1 : ℕ) := by
        rw [div_le_div_iff₀ (by positivity) hsr, one_mul, one_mul]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt h2m_pos.le]; push_cast; linarith
      have hpart2 : 1 / (24 * (m : ℝ)) + 1 / (4 * (m : ℝ)) ≤ 1 / Real.sqrt (2 * m + 1 : ℕ) := by
        rw [show 1 / (24 * (m : ℝ)) + 1 / (4 * (m : ℝ)) = 7 / (24 * (m : ℝ)) by
            field_simp [hm_pos.ne']; ring, div_le_div_iff₀ (by positivity) hsr, one_mul]
        have h1 := sqrt_nat_le (show 1 ≤ 2 * m + 1 by omega)
        have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
        linarith
      linarith [demoivreentropy_even_lower hm,
        show (1 / Real.sqrt (2 * m + 1 : ℕ) : ℝ) + 1 / Real.sqrt (2 * m + 1 : ℕ) ≤
          4 / Real.sqrt (2 * m + 1 : ℕ) by
          rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) hsr.le]
  · have h1 : 1 / (6 * (n : ℝ)) ≤ 4 / Real.sqrt n := by
      rw [div_le_div_iff₀ (by positivity) hsr_pos]; linarith [sqrt_nat_le hn1]
    linarith [demoivreentropy_upper hn1]

/-- Random-variable form of `demoivreentropy` for any `S ~ Bin(n, 1 / 2)` (`n ≥ 2`). -/
theorem demoivreentropy_rv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S : Ω → ℝ} {n : ℕ} (hn : 2 ≤ n) (hS : P.map S = symmBinomialMeasure n) :
    |((shannonEntropyRV S P).toReal - Real.log (Real.sqrt n)) -
      2⁻¹ * Real.log (2⁻¹ * Real.pi * Real.exp 1)| ≤ 4 / Real.sqrt n := by
  rw [shannonEntropyRV_def, hS]; exact demoivreentropy hn

private lemma dither_binom_moments {n : ℕ} (hn : 1 ≤ n) :
    let μB : Measure ℝ := (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x)
    let P' : Measure ℝ := μB ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹
    IsProbabilityMeasure μB ∧ HasLatticeSpan μB (Real.sqrt n)⁻¹ ∧ MemLp id 2 μB ∧
      MemLp id 2 P' ∧ Var[id; μB] = 4⁻¹ ∧ Var[id; P'] = 4⁻¹ + (12 * (n : ℝ))⁻¹ ∧
      ∫ z, z ∂P' = ∫ x, x ∂μB ∧ gaussianKLDiv P' ≠ ⊤ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hn_pos)
  set μB : Measure ℝ := (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x)
  have hprob : IsProbabilityMeasure μB := isProb_map (by fun_prop)
  have hspan : HasLatticeSpan μB (Real.sqrt n)⁻¹ := by
    simpa [μB, abs_of_pos hinv_pos] using (hasLatticeSpan_map_affine_iff
      (μ := symmBinomialMeasure n) (h := 1) hinv_pos.ne' 0).2 (hasLatticeSpan_symmBinomialMeasure n)
  have h2 : MemLp id 2 μB := (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2
    ((memLp_id_two_symmBinomialMeasure n).const_mul _)
  have hvarB : Var[id; μB] = 4⁻¹ := by
    rw [variance_id_map_const_mul, variance_id_symmBinomialMeasure,
      inv_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hvarP' : Var[id; μB ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹] =
      4⁻¹ + (12 * (n : ℝ))⁻¹ := by
    rw [variance_id_conv h2 (memLp_id_two_uniformCenteredMeasure _), hvarB,
      variance_id_uniformCenteredMeasure hinv_pos, inv_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hmean : ∫ z, z ∂(μB ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹) = ∫ x, x ∂μB := by
    rw [integral_id_conv (h2.integrable one_le_two)
      ((memLp_id_two_uniformCenteredMeasure _).integrable one_le_two),
      integral_id_uniformCenteredMeasure, add_zero]
  have hkl : gaussianKLDiv (μB ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹) ≠ ⊤ := by
    rw [gaussianKLDiv_def, hmean, variance_id_conv h2 (memLp_id_two_uniformCenteredMeasure _),
      variance_id_uniformCenteredMeasure hinv_pos]
    exact klDiv_conv_uniformCenteredMeasure_gaussianReal_ne_top hspan h2
  exact ⟨hprob, hspan, h2, memLp_id_two_conv h2 (memLp_id_two_uniformCenteredMeasure _),
    hvarB, hvarP', hmean, hkl⟩

/-- Non-asymptotic relative-entropy bound `D(n^{-1/2} (S_n + U)) ≤ 8 / √n` for `n ≥ 2`. -/
theorem gaussianKLDiv_symmBinomial_dither_le {n : ℕ} (hn : 2 ≤ n) :
    (gaussianKLDiv ((symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x) ∗
      uniformCenteredMeasure (Real.sqrt n)⁻¹)).toReal ≤ 8 / Real.sqrt n := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn1
  have hsr_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 hsr_pos
  obtain ⟨_, hspan, h2, _, _, hvarP', hmean, _⟩ := dither_binom_moments hn1
  set μn : Measure ℝ := (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x)
  have hkl_eq := toReal_shannonEntropy_add_log_eq_gaussian_sub_klDiv hspan h2
  rw [← hmean, ← show Var[id; μn ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹] =
        Var[id; μn] + ((Real.sqrt n)⁻¹) ^ 2 / 12 by
        rw [variance_id_conv h2 (memLp_id_two_uniformCenteredMeasure _),
          variance_id_uniformCenteredMeasure hinv_pos],
    ← gaussianKLDiv_def, hvarP',
    show shannonEntropy μn = shannonEntropy (symmBinomialMeasure n) by
      simpa [μn] using shannonEntropy_map_affine (symmBinomialMeasure n) hinv_pos.ne' 0,
    Real.log_inv,
    show 2 * Real.pi * Real.exp 1 * (4⁻¹ + (12 * (n : ℝ))⁻¹) =
      (2⁻¹ * Real.pi * Real.exp 1) * (1 + 1 / (3 * (n : ℝ))) by field_simp [hn_pos.ne']; ring,
    Real.log_mul (by positivity) (by positivity), mul_add] at hkl_eq
  have hlog_le := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (n : ℝ)) by positivity)
  have h6 : 1 / (6 * (n : ℝ)) ≤ 4 / Real.sqrt n := by
    rw [div_le_div_iff₀ (by positivity) hsr_pos]; linarith [sqrt_nat_le hn1]
  linarith [(abs_le.1 (demoivreentropy hn)).1,
    show 2⁻¹ * (1 / (3 * (n : ℝ))) = 1 / (6 * (n : ℝ)) by ring,
    show 4 / Real.sqrt n + 4 / Real.sqrt n = 8 / Real.sqrt n by ring]

/-- Non-Gaussianness KL divergence of the uniformly dithered normalized symmetric binomial law
vanishes as `n → ∞`. -/
theorem tendsto_gaussianKLDiv_symmBinomial_dither :
    Tendsto (fun n : ℕ ↦ (gaussianKLDiv ((symmBinomialMeasure n).map
      (fun x ↦ (Real.sqrt n)⁻¹ * x) ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹)).toReal)
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun n : ℕ ↦ 8 / Real.sqrt n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul (8 : ℝ)
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
    (eventually_ge_atTop 2 |>.mono fun _ hn ↦ gaussianKLDiv_symmBinomial_dither_le hn) hzero

end BinomialEntropy

/-! ### Section 3: Bernoulli Smoothing (`bernsmooth`) -/

section BernoulliSmoothing

private lemma conv_map_const_mul (μ ν : Measure ℝ) [SFinite ν] (c : ℝ) :
    (μ ∗ ν).map (fun z ↦ c * z) = (μ.map (fun x ↦ c * x)) ∗ (ν.map (fun y ↦ c * y)) := by
  rw [Measure.conv, Measure.conv, Measure.map_prod_map μ ν (measurable_const_mul c)
      (measurable_const_mul c), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact congrArg (Measure.map · (μ.prod ν)) (funext fun p ↦ mul_add c p.1 p.2)

private lemma gaussianReal_map_const_mul_toNNReal (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal 0 v.toNNReal).map (fun x ↦ c * x) = gaussianReal 0 (c ^ 2 * v).toNNReal := by
  rw [gaussianReal_map_const_mul, mul_zero]; congr 1; rw [← NNReal.coe_inj]
  simp [Real.coe_toNNReal _ hv, Real.coe_toNNReal _ (mul_nonneg (sq_nonneg c) hv)]

private lemma conv_scale_gauss_split (μ ν : Measure ℝ)
    [IsProbabilityMeasure ν] (c : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((μ ∗ ν).map (fun x ↦ c * x)) ∗ gaussianReal 0 (a + b).toNNReal =
      ((μ.map (fun x ↦ c * x)) ∗ gaussianReal 0 a.toNNReal) ∗
        ((ν.map (fun x ↦ c * x)) ∗ gaussianReal 0 b.toNNReal) := by
  rw [conv_map_const_mul, Real.toNNReal_add ha hb,
    show gaussianReal 0 (a.toNNReal + b.toNNReal) =
      gaussianReal 0 a.toNNReal ∗ gaussianReal 0 b.toNNReal by
      rw [gaussianReal_conv_gaussianReal, add_zero], Measure.conv_assoc, Measure.conv_assoc]
  congr 1; rw [← Measure.conv_assoc, Measure.conv_comm (ν.map _), Measure.conv_assoc]

private lemma memLp_id_two_map_mul_conv_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (c : ℝ) (v : ℝ≥0) :
    MemLp id 2 ((μ.map (fun x ↦ c * x)) ∗ gaussianReal 0 v) := by
  have _ : IsProbabilityMeasure (μ.map (fun x ↦ c * x)) := isProb_map (by fun_prop)
  exact memLp_id_two_conv
    ((memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 (hμ2.const_mul c))
    (memLp_id_gaussianReal 2)

private lemma variance_id_map_mul_conv_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    Var[id; (μ.map (fun x ↦ c * x)) ∗ gaussianReal 0 v.toNNReal] = c ^ 2 * Var[id; μ] + v := by
  have _ : IsProbabilityMeasure (μ.map (fun x ↦ c * x)) := isProb_map (by fun_prop)
  have h2 : MemLp id 2 (μ.map (fun x ↦ c * x)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 (hμ2.const_mul c)
  rw [variance_id_conv h2 (memLp_id_gaussianReal 2), variance_id_map_const_mul,
    variance_id_gaussianReal, Real.coe_toNNReal _ hv]

private lemma memLp_fun_finsetSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ℕ → Ω → ℝ} (hY : ∀ i, MemLp (Y i) 2 P) (n : ℕ) :
    MemLp (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) 2 P :=
  (memLp_finsetSum' (Finset.range n) fun i _ ↦ hY i).congr_norm
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hY i).aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun _ ↦ by simp)

private lemma dither_moments_of_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ} (hindep : iIndepFun Y P)
    (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P) (h2 : MemLp (Y 0) 2 P) {n : ℕ} (hn : 1 ≤ n) :
    let μY : Measure ℝ := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)
    let Pn : Measure ℝ := μY ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹
    IsProbabilityMeasure μY ∧ MemLp id 2 μY ∧ MemLp id 2 Pn ∧
      Var[id; μY] = Var[Y 0; P] ∧ Var[id; Pn] = Var[Y 0; P] + (12 * (n : ℝ))⁻¹ := by
  have hYi : ∀ i, MemLp (Y i) 2 P := fun i ↦ (hident i).memLp_iff.2 h2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hn_pos)
  have hsum2 := (memLp_fun_finsetSum hYi n).const_mul (Real.sqrt n)⁻¹
  have hprob := isProb_map hsum2.aemeasurable
  have hμY2 : MemLp id 2 (P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hsum2.aemeasurable).2 hsum2
  have hvar_μY : Var[id; P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)] =
      Var[Y 0; P] := by
    rw [variance_id_map hsum2.aemeasurable, variance_const_mul,
      show (fun ω ↦ ∑ i ∈ Finset.range n, Y i ω) = ∑ i ∈ Finset.range n, Y i from
        funext fun ω ↦ (Finset.sum_apply ω (Finset.range n) Y).symm,
      IndepFun.variance_sum (fun i _ ↦ hYi i) (fun i _ j _ hij ↦ hindep.indepFun hij),
      Finset.sum_congr rfl fun i _ ↦ (hident i).variance_eq, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
  have hvar_Pn : Var[id; (P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)) ∗
      uniformCenteredMeasure (Real.sqrt n)⁻¹] = Var[Y 0; P] + (12 * (n : ℝ))⁻¹ := by
    rw [variance_id_conv hμY2 (memLp_id_two_uniformCenteredMeasure _), hvar_μY,
      variance_id_uniformCenteredMeasure hinv_pos, inv_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  exact ⟨hprob, hμY2, memLp_id_two_conv hμY2 (memLp_id_two_uniformCenteredMeasure _),
    hvar_μY, hvar_Pn⟩

private lemma tendsto_inv_twelve_nat : Tendsto (fun n : ℕ ↦ (12 * (n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 12))

private lemma tendsto_gaussianKLDiv_barron_half_dither {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h2 : MemLp (Y 0) 2 P) (hvar : 0 < Var[Y 0; P]) :
    Tendsto (fun n : ℕ ↦
      let Pn := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) ∗
        uniformCenteredMeasure (Real.sqrt n)⁻¹
      (gaussianKLDiv ((Pn.map (fun x ↦ (Real.sqrt 2)⁻¹ * x)) ∗
        gaussianReal 0 (Var[id; Pn] / 2).toNNReal)).toReal) atTop (𝓝 0) := by
  set σ2 := Var[Y 0; P]
  have hinv := tendsto_inv_twelve_nat.div_const σ2; rw [zero_div] at hinv
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hinv; rw [add_zero] at h1
  have hlog := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).const_mul (2⁻¹ : ℝ)
  rw [Real.log_one, mul_zero] at hlog
  have hrhs := (tendsto_gaussianKLDiv_iid_sum_conv_gaussianReal
    hindep hident h2 hvar (fun _ ↦ 0)).add hlog
  rw [add_zero] at hrhs
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hrhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hn_pos)
  obtain ⟨_, hμY2, _, hvar_μY, hvar_Pn⟩ := dither_moments_of_iid hindep hident h2 hn
  set μY : Measure ℝ := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)
  set U : Measure ℝ := uniformCenteredMeasure (Real.sqrt n)⁻¹
  set A : Measure ℝ := (μY.map (fun x ↦ (Real.sqrt 2)⁻¹ * x)) ∗ gaussianReal 0 (σ2 / 2).toNNReal
  set B : Measure ℝ := (U.map (fun x ↦ (Real.sqrt 2)⁻¹ * x)) ∗
    gaussianReal 0 (24 * (n : ℝ))⁻¹.toNNReal
  have _ : IsProbabilityMeasure (μY.map (fun x ↦ (Real.sqrt 2)⁻¹ * x)) := isProb_map (by fun_prop)
  have _ : IsProbabilityMeasure (U.map (fun x ↦ (Real.sqrt 2)⁻¹ * x)) := isProb_map (by fun_prop)
  have hsplit : ((μY ∗ U).map (fun x ↦ (Real.sqrt 2)⁻¹ * x)) ∗
      gaussianReal 0 (Var[id; μY ∗ U] / 2).toNNReal = A ∗ B := by
    rw [hvar_Pn, show (σ2 + (12 * (n : ℝ))⁻¹) / 2 = σ2 / 2 + (24 * (n : ℝ))⁻¹ by ring]
    exact conv_scale_gauss_split μY U _ (by positivity) (by positivity)
  have hvarA : Var[id; A] = σ2 := by
    rw [variance_id_map_mul_conv_gaussianReal hμY2 _ (by positivity), hvar_μY, inv_pow,
      Real.sq_sqrt zero_le_two]; ring
  have hvarB : Var[id; B] = (12 * (n : ℝ))⁻¹ := by
    rw [variance_id_map_mul_conv_gaussianReal (memLp_id_two_uniformCenteredMeasure _) _
        (by positivity),
      variance_id_uniformCenteredMeasure hinv_pos, inv_pow, Real.sq_sqrt zero_le_two,
      inv_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']; ring
  have hA_fin : gaussianKLDiv A ≠ ⊤ :=
    gaussianKLDiv_conv_gaussianReal_ne_top
      ((memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 (hμY2.const_mul _))
      (by positivity)
  have hA_scale : gaussianKLDiv A = gaussianKLDiv (μY ∗ gaussianReal 0 σ2.toNNReal) := by
    rw [← gaussianKLDiv_map_const_mul (μ := A) (Real.sqrt_pos.2 two_pos).ne']
    congr 1; dsimp only [A]
    rw [conv_map_const_mul, Measure.map_map (by fun_prop) (by fun_prop),
      show ((fun x ↦ Real.sqrt 2 * x) ∘ fun x ↦ (Real.sqrt 2)⁻¹ * x) = id from
        funext fun x ↦ by dsimp; field_simp [(Real.sqrt_pos.2 two_pos).ne'],
      Measure.map_id, gaussianReal_map_const_mul_toNNReal _ (by positivity),
      Real.sq_sqrt zero_le_two, show (2 : ℝ) * (σ2 / 2) = σ2 by ring]
  dsimp only [Function.comp_apply]; rw [hsplit]
  have hle := toReal_gaussianKLDiv_conv_le
    (memLp_id_two_map_mul_conv_gaussianReal hμY2 (Real.sqrt 2)⁻¹ (σ2 / 2).toNNReal)
    (memLp_id_two_map_mul_conv_gaussianReal (memLp_id_two_uniformCenteredMeasure (Real.sqrt n)⁻¹)
      (Real.sqrt 2)⁻¹ (24 * (n : ℝ))⁻¹.toNNReal) (by rw [hvarA]; exact hvar) hA_fin
  rwa [hvarA, hvarB, hA_scale] at hle

private lemma tendsto_standardizedFisherInfo_barron_dither {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hindep : iIndepFun Y P) (hident : ∀ i, IdentDistrib (Y i) (Y 0) P P)
    (h2 : MemLp (Y 0) 2 P) (hvar : 0 < Var[Y 0; P]) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦
      let Pn := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω) ∗
        uniformCenteredMeasure (Real.sqrt n)⁻¹
      (standardizedFisherInfo ((Pn.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
        gaussianReal 0 (t * Var[id; Pn]).toNNReal)).toReal) atTop (𝓝 0) := by
  set σ2 := Var[Y 0; P]; have ht_pos : 0 < t := ht.1; have h1t : 0 < 1 - t := sub_pos.2 ht.2
  have herr := tendsto_inv_twelve_nat.div_const σ2; rw [zero_div] at herr
  have hrhs := (((tendsto_const_nhds (x := (1 : ℝ))).add herr).mul
    (tendsto_standardizedFisherInfo_iid_sum_conv_gaussianReal
      hindep hident h2 hvar ht (fun _ ↦ 0))).add herr
  rw [add_zero, mul_zero] at hrhs
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hrhs
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hn_pos)
  obtain ⟨_, hμY2, _, hvar_μY, hvar_Pn⟩ := dither_moments_of_iid hindep hident h2 hn
  set μY : Measure ℝ := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, Y i ω)
  set U : Measure ℝ := uniformCenteredMeasure (Real.sqrt n)⁻¹
  set Rt : Measure ℝ := (μY.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
    gaussianReal 0 (t * σ2).toNNReal
  set Ct : Measure ℝ := (U.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
    gaussianReal 0 (t * (12 * (n : ℝ))⁻¹).toNNReal
  have _ : IsProbabilityMeasure (μY.map (fun x ↦ Real.sqrt (1 - t) * x)) := isProb_map (by fun_prop)
  have _ : IsProbabilityMeasure (U.map (fun x ↦ Real.sqrt (1 - t) * x)) := isProb_map (by fun_prop)
  have hsplit : ((μY ∗ U).map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
      gaussianReal 0 (t * Var[id; μY ∗ U]).toNNReal = Rt ∗ Ct := by
    rw [hvar_Pn, mul_add]
    exact conv_scale_gauss_split μY U _ (by positivity) (by positivity)
  have hvarRt : Var[id; Rt] = σ2 := by
    rw [variance_id_map_mul_conv_gaussianReal hμY2 _ (by positivity), hvar_μY,
      Real.sq_sqrt h1t.le]; ring
  have hvarCt : Var[id; Ct] = (12 * (n : ℝ))⁻¹ := by
    rw [variance_id_map_mul_conv_gaussianReal (memLp_id_two_uniformCenteredMeasure _) _
        (by positivity),
      variance_id_uniformCenteredMeasure hinv_pos, Real.sq_sqrt h1t.le,
      inv_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']; ring
  have hRt_eq : Rt = P.map (fun ω ↦ Real.sqrt ((1 - t) / n) * ∑ i ∈ Finset.range n, Y i ω) ∗
      gaussianReal 0 (t * σ2).toNNReal := by
    dsimp only [Rt, μY]; congr 1
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      ((memLp_fun_finsetSum (fun i ↦ (hident i).memLp_iff.2 h2) n).const_mul _).aemeasurable]
    exact Measure.map_congr (ae_of_all _ fun _ ↦ by
      dsimp only [Function.comp_apply]; rw [Real.sqrt_div h1t.le, div_eq_mul_inv, mul_assoc])
  dsimp only; rw [hsplit]
  have hle := toReal_standardizedFisherInfo_conv_le
    (hasLocationScore_gaussianSmoothedScore (μY.map (fun x ↦ Real.sqrt (1 - t) * x))
      (Real.toNNReal_pos.2 (mul_pos ht_pos hvar)).ne')
    (memLp_id_two_map_mul_conv_gaussianReal hμY2 (Real.sqrt (1 - t)) (t * σ2).toNNReal)
    (memLp_id_two_map_mul_conv_gaussianReal (memLp_id_two_uniformCenteredMeasure (Real.sqrt n)⁻¹)
      (Real.sqrt (1 - t)) (t * (12 * (n : ℝ))⁻¹).toNNReal)
  rw [hvarRt, hvarCt] at hle; rw [← hRt_eq]; exact hle

private lemma measurable_prodArrow :
    Measurable (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) :=
  measurable_pi_iff.2 fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd)

private lemma infinitePi_prod_map_prodArrow (μ ν : ℕ → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) =
      Measure.infinitePi (fun i ↦ (μ i).prod (ν i)) := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpi_meas : MeasurableSet (Set.pi (↑s) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  rw [Measure.map_apply measurable_prodArrow hpi_meas,
    Measure.prod_apply (measurable_prodArrow hpi_meas)]
  have hsec (x : ℕ → ℝ) :
      Measure.infinitePi ν (Prod.mk x ⁻¹'
        ((fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' Set.pi (↑s) t)) =
      ∏ i ∈ s, ν i (Prod.mk (x i) ⁻¹' t i) := by
    rw [show Prod.mk x ⁻¹'
        ((fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ⁻¹' Set.pi (↑s) t) =
        Set.pi (↑s) (fun i ↦ Prod.mk (x i) ⁻¹' t i) by ext y; simp,
      Measure.infinitePi_pi _ fun i _ ↦ measurable_prodMk_left (ht i)]
  simp_rw [hsec]
  have hg_meas (i : ℕ) : Measurable (fun u : ℝ ↦ ν i (Prod.mk u ⁻¹' t i)) :=
    measurable_measure_prodMk_left (ht i)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := Measure.infinitePi μ) s
    (fun i (x : ℕ → ℝ) ↦ ν i (Prod.mk (x i) ⁻¹' t i))
    (iIndepFun_infinitePi hg_meas) (fun i ↦ (hg_meas i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← lintegral_map (hg_meas i) (measurable_pi_apply i), Measure.infinitePi_map_eval,
    ← Measure.prod_apply (ht i)]

private lemma iIndepFun_add_of_indepFun_seq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V B : ℕ → Ω → ℝ}
    (hVaem : ∀ i, AEMeasurable (V i) P) (hBaem : ∀ i, AEMeasurable (B i) P)
    (hindepV : iIndepFun V P) (hindepB : iIndepFun B P)
    (hindepVB : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ B i ω) P) :
    iIndepFun (fun i ω ↦ V i ω + B i ω) P := by
  have _ : ∀ i, IsProbabilityMeasure (P.map (V i)) := fun i ↦ isProb_map (hVaem i)
  have _ : ∀ i, IsProbabilityMeasure (P.map (B i)) := fun i ↦ isProb_map (hBaem i)
  have hvb_aem : AEMeasurable (fun ω ↦ (fun i ↦ V i ω, fun i ↦ B i ω)) P :=
    (aemeasurable_pi_iff.2 hVaem).prodMk (aemeasurable_pi_iff.2 hBaem)
  have hpair_aem : AEMeasurable (fun ω i ↦ (V i ω, B i ω)) P :=
    measurable_prodArrow.aemeasurable.comp_aemeasurable hvb_aem
  have hVB_prod : P.map (fun ω ↦ (fun i ↦ V i ω, fun i ↦ B i ω)) =
      (Measure.infinitePi (fun i ↦ P.map (V i))).prod
        (Measure.infinitePi (fun i ↦ P.map (B i))) := by
    rw [hindepVB.map_prod_eq_prod_map_map (aemeasurable_pi_iff.2 hVaem)
        (aemeasurable_pi_iff.2 hBaem),
      hindepV.map_fun_eq_infinitePi_map₀' hVaem, hindepB.map_fun_eq_infinitePi_map₀' hBaem]
  have hsum_meas : Measurable (fun q : ℕ → ℝ × ℝ ↦ fun i ↦ (q i).1 + (q i).2) :=
    measurable_pi_iff.2 fun i ↦ measurable_add.comp (measurable_pi_apply i)
  have hstep1 : P.map (fun ω i ↦ (V i ω, B i ω)) =
      Measure.infinitePi (fun i ↦ (P.map (V i)).prod (P.map (B i))) := by
    rw [show (fun ω i ↦ (V i ω, B i ω)) =
        (fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) ∘
          (fun ω ↦ (fun i ↦ V i ω, fun i ↦ B i ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable measurable_prodArrow.aemeasurable hvb_aem,
      hVB_prod, infinitePi_prod_map_prodArrow]
  have hadd_pi : P.map (fun ω i ↦ V i ω + B i ω) =
      Measure.infinitePi (fun i ↦ P.map (V i) ∗ P.map (B i)) := by
    rw [show (fun ω i ↦ V i ω + B i ω) =
        (fun q : ℕ → ℝ × ℝ ↦ fun i ↦ (q i).1 + (q i).2) ∘ (fun ω i ↦ (V i ω, B i ω)) from rfl,
      ← AEMeasurable.map_map_of_aemeasurable hsum_meas.aemeasurable hpair_aem,
      hstep1, Measure.infinitePi_map_pi _ fun _ ↦ measurable_add]; rfl
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' (X := fun i ω ↦ V i ω + B i ω)
      fun i ↦ (hVaem i).add (hBaem i), hadd_pi]
  congr 1; funext i
  exact (map_add_eq_conv_of_indepFun (hVaem i) (hBaem i)
    (hindepVB.comp (measurable_pi_apply i) (measurable_pi_apply i))).symm

private lemma barron_dom_bernsmooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V B : ℕ → Ω → ℝ}
    (hindepV : iIndepFun V P) (hidentV : ∀ i, IdentDistrib (V i) (V 0) P P)
    (hV2 : MemLp (V 0) 2 P) (hindepB : iIndepFun B P)
    (hB : ∀ i, P.map (B i) = symmBernoulliMeasure)
    (hindepVB : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ B i ω) P)
    (hX_indep : iIndepFun (fun i ω ↦ V i ω + B i ω) P)
    (hX_ident : ∀ i, IdentDistrib (fun ω ↦ V i ω + B i ω) (fun ω ↦ V 0 ω + B 0 ω) P P)
    (hX2 : MemLp (fun ω ↦ V 0 ω + B 0 ω) 2 P)
    (hX_var : Var[fun ω ↦ V 0 ω + B 0 ω; P] = Var[V 0; P] + 4⁻¹)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let Pn := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (V i ω + B i ω)) ∗
      uniformCenteredMeasure (Real.sqrt n)⁻¹
    let P'n := (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x) ∗
      uniformCenteredMeasure (Real.sqrt n)⁻¹
    |(standardizedFisherInfo ((Pn.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
        gaussianReal 0 (t * Var[id; Pn]).toNNReal)).toReal / (2 * (1 - t))| ≤
      (1 + 4 * Var[V 0; P]) * ((standardizedFisherInfo ((P'n.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
        gaussianReal 0 (t * Var[id; P'n]).toNNReal)).toReal / (2 * (1 - t))) +
        4 * Var[V 0; P] / (2 * (1 - t)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ht_pos : 0 < t := ht.1; have h1t : 0 < 1 - t := by linarith [ht.2]
  have hBaem : ∀ i, AEMeasurable (B i) P := fun i ↦ aemeasurable_of_map_eq_symmBernoulli (hB i)
  set σV2 := Var[V 0; P]; have hσV2_nn : 0 ≤ σV2 := variance_nonneg _ _
  set μX : Measure ℝ := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (V i ω + B i ω))
  set Pn : Measure ℝ := μX ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹
  set μB : Measure ℝ := (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x)
  set P'n : Measure ℝ := μB ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹
  set μV : Measure ℝ := P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V i ω)
  obtain ⟨_, _, _, _, hvar_Pn⟩ := dither_moments_of_iid hX_indep hX_ident hX2 hn
  obtain ⟨_, _, _, hP'n2, _, hvar_P'n, _, _⟩ := dither_binom_moments hn
  obtain ⟨_, hμV2, _, hvar_μV, _⟩ := dither_moments_of_iid hindepV hidentV hV2 hn
  have hVsum2 : MemLp (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V i ω) 2 P :=
    (memLp_fun_finsetSum (fun i ↦ (hidentV i).memLp_iff.2 hV2) n).const_mul _
  have hind_sum : IndepFun (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, V i ω)
      (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, B i ω) P :=
    hindepVB.comp
      ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_mul _)
      ((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i).const_mul _)
  have hμX_split : μX = μB ∗ μV := by
    have hBsum_aem : AEMeasurable (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, B i ω) P :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ hBaem i).const_mul _
    have hmapB : P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, B i ω) = μB := by
      dsimp only [μB]
      rw [← symmBinomialMeasure_eq_map_sum_iid hindepB hB n,
        AEMeasurable.map_map_of_aemeasurable (by fun_prop)
          (Finset.aemeasurable_fun_sum _ fun i _ ↦ hBaem i)]; rfl
    rw [Measure.conv_comm, ← hmapB,
      ← map_add_eq_conv_of_indepFun hVsum2.aemeasurable hBsum_aem hind_sum]
    exact Measure.map_congr (ae_of_all _ fun _ ↦ by dsimp; rw [Finset.sum_add_distrib, mul_add])
  have hPn_split : Pn = P'n ∗ μV := by
    dsimp only [Pn, P'n]
    rw [hμX_split, Measure.conv_assoc, Measure.conv_comm μV, ← Measure.conv_assoc]
  set R' : Measure ℝ := (P'n.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
    gaussianReal 0 (t * Var[id; P'n]).toNNReal
  set D : Measure ℝ := (μV.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
    gaussianReal 0 (t * σV2).toNNReal
  have _ : IsProbabilityMeasure (P'n.map (fun x ↦ Real.sqrt (1 - t) * x)) :=
    isProb_map (by fun_prop)
  have _ : IsProbabilityMeasure (μV.map (fun x ↦ Real.sqrt (1 - t) * x)) :=
    isProb_map (by fun_prop)
  have hR_split : (Pn.map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
      gaussianReal 0 (t * Var[id; Pn]).toNNReal = R' ∗ D := by
    rw [hvar_Pn, hX_var, hPn_split,
      show t * (σV2 + 4⁻¹ + (12 * (n : ℝ))⁻¹) = t * Var[id; P'n] + t * σV2 by rw [hvar_P'n]; ring]
    exact conv_scale_gauss_split P'n μV _ (mul_nonneg ht_pos.le (variance_nonneg _ _))
      (mul_nonneg ht_pos.le hσV2_nn)
  have hP'var_pos : 0 < Var[id; P'n] := by rw [hvar_P'n]; positivity
  have hfish_le : (standardizedFisherInfo (R' ∗ D)).toReal ≤
      (1 + σV2 / Var[id; P'n]) * (standardizedFisherInfo R').toReal + σV2 / Var[id; P'n] := by
    have h := toReal_standardizedFisherInfo_conv_le
      (hasLocationScore_gaussianSmoothedScore (P'n.map (fun x ↦ Real.sqrt (1 - t) * x))
        (Real.toNNReal_pos.2 (mul_pos ht_pos hP'var_pos)).ne')
      (memLp_id_two_map_mul_conv_gaussianReal hP'n2 (Real.sqrt (1 - t)) (t * Var[id; P'n]).toNNReal)
      (memLp_id_two_map_mul_conv_gaussianReal hμV2 (Real.sqrt (1 - t)) (t * σV2).toNNReal)
    rw [show Var[id; R'] = Var[id; P'n] by
        rw [variance_id_map_mul_conv_gaussianReal hP'n2 _ (mul_pos ht_pos hP'var_pos).le,
          Real.sq_sqrt h1t.le]; ring,
      show Var[id; D] = σV2 by
        rw [variance_id_map_mul_conv_gaussianReal hμV2 _ (mul_nonneg ht_pos.le hσV2_nn),
          hvar_μV, Real.sq_sqrt h1t.le]; ring] at h
    exact h
  have hratio_le : σV2 / Var[id; P'n] ≤ 4 * σV2 :=
    (div_le_div_of_nonneg_left hσV2_nn (by norm_num : (0 : ℝ) < 4⁻¹)
      (by rw [hvar_P'n]; linarith [show (0 : ℝ) ≤ (12 * (n : ℝ))⁻¹ by positivity])).trans_eq
        (by ring)
  have hfish_bound : (standardizedFisherInfo (R' ∗ D)).toReal ≤
      (1 + 4 * σV2) * (standardizedFisherInfo R').toReal + 4 * σV2 := by
    nlinarith [ENNReal.toReal_nonneg (a := standardizedFisherInfo R')]
  dsimp only; rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg (by positivity)), hR_split]
  have hdiv := div_le_div_of_nonneg_right hfish_bound (by positivity : 0 ≤ 2 * (1 - t))
  linarith [show ((1 + 4 * σV2) * (standardizedFisherInfo R').toReal + 4 * σV2) / (2 * (1 - t)) =
    (1 + 4 * σV2) * ((standardizedFisherInfo R').toReal / (2 * (1 - t))) +
      4 * σV2 / (2 * (1 - t)) by ring]

private lemma bernsmooth_kl_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V B : ℕ → Ω → ℝ}
    (hindepV : iIndepFun V P) (hidentV : ∀ i, IdentDistrib (V i) (V 0) P P)
    (hV2 : MemLp (V 0) 2 P) (hindepB : iIndepFun B P)
    (hB : ∀ i, P.map (B i) = symmBernoulliMeasure)
    (hindepVB : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ B i ω) P)
    (hX_indep : iIndepFun (fun i ω ↦ V i ω + B i ω) P)
    (hX_ident : ∀ i, IdentDistrib (fun ω ↦ V i ω + B i ω) (fun ω ↦ V 0 ω + B 0 ω) P P)
    (hX2 : MemLp (fun ω ↦ V 0 ω + B 0 ω) 2 P)
    (hX_var : Var[fun ω ↦ V 0 ω + B 0 ω; P] = Var[V 0; P] + 4⁻¹)
    (hPn_kl_fin : ∀ n : ℕ, 1 ≤ n →
      gaussianKLDiv (P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (V i ω + B i ω)) ∗
        uniformCenteredMeasure (Real.sqrt n)⁻¹) ≠ ⊤) :
    Tendsto (fun n : ℕ ↦
      (gaussianKLDiv (P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (V i ω + B i ω)) ∗
        uniformCenteredMeasure (Real.sqrt n)⁻¹)).toReal) atTop (𝓝 0) := by
  have hBaem : ∀ i, AEMeasurable (B i) P := fun i ↦ aemeasurable_of_map_eq_symmBernoulli (hB i)
  have hBident : ∀ i, IdentDistrib (B i) (B 0) P P := fun i ↦
    ⟨hBaem i, hBaem 0, (hB i).trans (hB 0).symm⟩
  have hB2 : MemLp (B 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hBaem 0)).1
      (hB 0 ▸ memLp_id_two_symmBernoulliMeasure)
  have hB_var_pos : 0 < Var[B 0; P] := by
    rw [← variance_id_map (hBaem 0), hB 0, variance_id_symmBernoulliMeasure]; norm_num
  set σV2 := Var[V 0; P]
  have hX_var_pos : 0 < Var[fun ω ↦ V 0 ω + B 0 ω; P] := by
    rw [hX_var]; linarith [variance_nonneg (V 0) P]
  let Pn : ℕ → Measure ℝ := fun n ↦
    P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, (V i ω + B i ω)) ∗
      uniformCenteredMeasure (Real.sqrt n)⁻¹
  let P'n : ℕ → Measure ℝ := fun n ↦
    (symmBinomialMeasure n).map (fun x ↦ (Real.sqrt n)⁻¹ * x) ∗
      uniformCenteredMeasure (Real.sqrt n)⁻¹
  have hP'n_eq_B (n : ℕ) :
      P'n n = P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, B i ω) ∗
        uniformCenteredMeasure (Real.sqrt n)⁻¹ := by
    dsimp only [P'n]; congr 1
    rw [← symmBinomialMeasure_eq_map_sum_iid hindepB hB n,
      AEMeasurable.map_map_of_aemeasurable (by fun_prop)
        (Finset.aemeasurable_fun_sum _ fun i _ ↦ hBaem i)]; rfl
  let f : ℕ → ℝ → ℝ := fun n t ↦
    (standardizedFisherInfo (((Pn n).map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
      gaussianReal 0 (t * Var[id; Pn n]).toNNReal)).toReal / (2 * (1 - t))
  let f' : ℕ → ℝ → ℝ := fun n t ↦
    (standardizedFisherInfo (((P'n n).map (fun x ↦ Real.sqrt (1 - t) * x)) ∗
      gaussianReal 0 (t * Var[id; P'n n]).toNNReal)).toReal / (2 * (1 - t))
  let g₀ : ℝ → ℝ := fun t ↦ (4 * σV2) / (2 * (1 - t))
  let g : ℕ → ℝ → ℝ := fun n t ↦ (1 + 4 * σV2) * f' n t + g₀ t
  have hg₀_int : IntegrableOn g₀ (Set.Ioo (0 : ℝ) (1 / 2)) volume :=
    ((ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun t ht ↦ by dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]; linarith [ht.2]
      ).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hf'_int_zero : Tendsto (fun k : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) (1 / 2), f' (k + 1) t)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ setIntegral_nonneg measurableSet_Ioo fun t ht ↦
      div_nonneg ENNReal.toReal_nonneg (by linarith [ht.2])) (fun k ↦ ?_)
      (tendsto_gaussianKLDiv_symmBinomial_dither.comp (tendsto_add_atTop_nat 1))
    obtain ⟨_, _, _, hP'2, _, hvarP', _, hklP'⟩ := dither_binom_moments (by omega : 1 ≤ k + 1)
    have hbar := toReal_gaussianKLDiv_eq_add_setIntegral_standardizedFisherInfo
      hP'2 (by rw [hvarP']; positivity) hklP'
    dsimp only [f', Function.comp_apply]
    linarith [ENNReal.toReal_nonneg (a := gaussianKLDiv (((P'n (k + 1)).map
      (fun x ↦ (Real.sqrt 2)⁻¹ * x)) ∗ gaussianReal 0 (Var[id; P'n (k + 1)] / 2).toNNReal))]
  have hf_int_zero : Tendsto (fun k : ℕ ↦ ∫ t in Set.Ioo (0 : ℝ) (1 / 2), f (k + 1) t)
      atTop (𝓝 0) := by
    simpa using tendsto_integral_of_abs_le_of_tendsto_integral
      (μ := volume.restrict (Set.Ioo (0 : ℝ) (1 / 2)))
      (f := fun k ↦ f (k + 1)) (g := fun k ↦ g (k + 1)) (f₀ := fun _ ↦ (0 : ℝ)) (g₀ := g₀)
      (fun k ↦ by
        obtain ⟨_, _, hP2, _, hvarP⟩ := dither_moments_of_iid hX_indep hX_ident hX2
          (by omega : 1 ≤ k + 1)
        exact (integrableOn_standardizedFisherInfo_barron hP2
          (by rw [hvarP]; exact add_pos_of_pos_of_nonneg hX_var_pos (by positivity))
          (hPn_kl_fin (k + 1) (by omega))).aestronglyMeasurable)
      (fun k ↦ by
        obtain ⟨_, _, _, hP'2, _, hvarP', _, hklP'⟩ := dither_binom_moments (by omega : 1 ≤ k + 1)
        exact ((integrableOn_standardizedFisherInfo_barron hP'2
          (by rw [hvarP']; positivity) hklP').const_mul (1 + 4 * σV2)).add hg₀_int)
      hg₀_int
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        barron_dom_bernsmooth hindepV hidentV hV2 hindepB hB hindepVB
          hX_indep hX_ident hX2 hX_var (by omega : 1 ≤ k + 1) ht)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        have h := ((tendsto_standardizedFisherInfo_barron_dither
          hX_indep hX_ident hX2 hX_var_pos ⟨ht.1, ht.2.trans (by norm_num)⟩).comp
            (tendsto_add_atTop_nat 1)).div_const (2 * (1 - t))
        rw [zero_div] at h; exact h)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        have hB_bar := ((tendsto_standardizedFisherInfo_barron_dither hindepB hBident hB2
          hB_var_pos ⟨ht.1, ht.2.trans (by norm_num)⟩).comp
            (tendsto_add_atTop_nat 1)).div_const (2 * (1 - t))
        rw [zero_div] at hB_bar
        have hf'_pt : Tendsto (fun k : ℕ ↦ f' (k + 1) t) atTop (𝓝 0) :=
          hB_bar.congr fun k ↦ by dsimp only [f', Function.comp_apply]; rw [hP'n_eq_B (k + 1)]
        have hlim := (hf'_pt.const_mul (1 + 4 * σV2)).add_const (g₀ t)
        rw [mul_zero, zero_add] at hlim; exact hlim)
      (by
        have heq (k : ℕ) : ∫ t in Set.Ioo (0 : ℝ) (1 / 2), g (k + 1) t =
            (1 + 4 * σV2) * (∫ t in Set.Ioo (0 : ℝ) (1 / 2), f' (k + 1) t) +
              ∫ t in Set.Ioo (0 : ℝ) (1 / 2), g₀ t := by
          obtain ⟨_, _, _, hP'2, _, hvarP', _, hklP'⟩ := dither_binom_moments (by omega : 1 ≤ k + 1)
          rw [integral_add ((integrableOn_standardizedFisherInfo_barron hP'2
            (by rw [hvarP']; positivity) hklP').const_mul _) hg₀_int, integral_const_mul]
        simp_rw [heq]
        have hlim := (hf'_int_zero.const_mul (1 + 4 * σV2)).add_const
          (∫ t in Set.Ioo (0 : ℝ) (1 / 2), g₀ t)
        rw [mul_zero, zero_add] at hlim; exact hlim)
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsum_zero := ((tendsto_gaussianKLDiv_barron_half_dither
    hX_indep hX_ident hX2 hX_var_pos).comp (tendsto_add_atTop_nat 1)).add hf_int_zero
  rw [add_zero] at hsum_zero
  refine hsum_zero.congr fun k ↦ ?_
  obtain ⟨_, _, hP2, _, hvarP⟩ := dither_moments_of_iid hX_indep hX_ident hX2 (by omega : 1 ≤ k + 1)
  exact (toReal_gaussianKLDiv_eq_add_setIntegral_standardizedFisherInfo hP2
    (by rw [hvarP]; exact add_pos_of_pos_of_nonneg hX_var_pos (by positivity))
    (hPn_kl_fin (k + 1) (by omega))).symm

/-- **Bernoulli smoothing entropic CLT under unit lattice span** (generalization of
`bernsmooth` not requiring maximal span on `V_0`): if `V` is i.i.d. square-integrable with
lattice span `1` and `B` is an independent i.i.d. `Bern(1 / 2)` sequence, then
`H(∑_{i < n} (V_i + B_i)) - log √n → 2⁻¹ * log (2 * π * e * (Var[V_0] + 1 / 4))`. -/
theorem bernsmooth_of_hasLatticeSpan {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V B : ℕ → Ω → ℝ}
    (hindepV : iIndepFun V P) (hidentV : ∀ i, IdentDistrib (V i) (V 0) P P)
    (hV2 : MemLp (V 0) 2 P) (hVspan : HasLatticeSpan (P.map (V 0)) 1)
    (hindepB : iIndepFun B P) (hB : ∀ i, P.map (B i) = symmBernoulliMeasure)
    (hindepVB : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ B i ω) P) :
    Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, (V i ω + B i ω)) P).toReal -
        Real.log (Real.sqrt n))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[V 0; P] + 4⁻¹)))) := by
  have hVaem : ∀ i, AEMeasurable (V i) P := fun i ↦ (hidentV i).aemeasurable_fst
  have hBaem : ∀ i, AEMeasurable (B i) P := fun i ↦ aemeasurable_of_map_eq_symmBernoulli (hB i)
  have hB2 : MemLp (B 0) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hBaem 0)).1
      (hB 0 ▸ memLp_id_two_symmBernoulliMeasure)
  let X : ℕ → Ω → ℝ := fun i ω ↦ V i ω + B i ω
  have hXaem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hVaem i).add (hBaem i)
  have hX_indep : iIndepFun X P :=
    iIndepFun_add_of_indepFun_seq hVaem hBaem hindepV hindepB hindepVB
  have hVB_indep (i : ℕ) : IndepFun (V i) (B i) P :=
    hindepVB.comp (measurable_pi_apply i) (measurable_pi_apply i)
  have hX_map (i : ℕ) : P.map (X i) = P.map (V 0) ∗ symmBernoulliMeasure := by
    rw [map_add_eq_conv_of_indepFun (hVaem i) (hBaem i) (hVB_indep i), (hidentV i).map_eq, hB i]
  have hX_ident : ∀ i, IdentDistrib (X i) (X 0) P P := fun i ↦
    ⟨hXaem i, hXaem 0, (hX_map i).trans (hX_map 0).symm⟩
  have hX2 : MemLp (X 0) 2 P := hV2.add hB2
  have hX_var : Var[X 0; P] = Var[V 0; P] + 4⁻¹ := by
    rw [(hVB_indep 0).variance_fun_add hV2 hB2, ← variance_id_map (hBaem 0), hB 0,
      variance_id_symmBernoulliMeasure]
  set σX2 := Var[V 0; P] + 4⁻¹
  have hσX2_pos : 0 < σX2 := by dsimp [σX2]; linarith [variance_nonneg (V 0) P]
  have _ : IsProbabilityMeasure (P.map (V 0)) := isProb_map (hVaem 0)
  have hX_maxspan : HasMaximalLatticeSpan (P.map (X 0)) 1 := by
    rw [hX_map 0]; exact hasMaximalLatticeSpan_conv_symmBernoulliMeasure hVspan
  let μX : ℕ → Measure ℝ := fun n ↦
    P.map (fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)
  let Pn : ℕ → Measure ℝ := fun n ↦ μX n ∗ uniformCenteredMeasure (Real.sqrt n)⁻¹
  have hμX_map (n : ℕ) : (P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)).map
      (fun x ↦ (Real.sqrt n)⁻¹ * x + 0) = μX n := by
    rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ hXaem i)]
    exact Measure.map_congr (ae_of_all _ fun _ ↦ by simp)
  have hμX_span (n : ℕ) (hn : 1 ≤ n) : HasLatticeSpan (μX n) (Real.sqrt n)⁻¹ := by
    have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    have h := (hasLatticeSpan_map_affine_iff (h := 1) hinv_pos.ne' 0).2
      (hX_maxspan.map_sum_range_iid hX_indep hX_ident hn).hasLatticeSpan
    rwa [hμX_map n, abs_of_pos hinv_pos, mul_one] at h
  have hPn_kl_fin (n : ℕ) (hn : 1 ≤ n) : gaussianKLDiv (Pn n) ≠ ⊤ := by
    have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    obtain ⟨_, hμX2, _, _, _⟩ := dither_moments_of_iid hX_indep hX_ident hX2 hn
    rw [gaussianKLDiv_def, integral_id_conv (hμX2.integrable one_le_two)
        ((memLp_id_two_uniformCenteredMeasure _).integrable one_le_two),
      integral_id_uniformCenteredMeasure, add_zero,
      variance_id_conv hμX2 (memLp_id_two_uniformCenteredMeasure _),
      variance_id_uniformCenteredMeasure hinv_pos]
    exact klDiv_conv_uniformCenteredMeasure_gaussianReal_ne_top (hμX_span n hn) hμX2
  have harg := ((tendsto_const_nhds (x := σX2)).add tendsto_inv_twelve_nat).const_mul
    (2 * Real.pi * Real.exp 1)
  rw [add_zero] at harg
  have hdiff_lim := (((Real.continuousAt_log (mul_pos (by positivity) hσX2_pos).ne').tendsto.comp
    harg).const_mul 2⁻¹).sub (bernsmooth_kl_tendsto_zero hindepV hidentV hV2 hindepB hB hindepVB
      hX_indep hX_ident hX2 hX_var hPn_kl_fin)
  rw [sub_zero] at hdiff_lim
  refine hdiff_lim.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  obtain ⟨_, hμX2, _, _, hvar_Pn⟩ := dither_moments_of_iid hX_indep hX_ident hX2 hn
  have hbridge := toReal_shannonEntropy_add_log_eq_gaussian_sub_klDiv (hμX_span n hn) hμX2
  rw [← show ∫ z, z ∂Pn n = ∫ x, x ∂μX n by
        rw [integral_id_conv (hμX2.integrable one_le_two)
          ((memLp_id_two_uniformCenteredMeasure _).integrable one_le_two),
          integral_id_uniformCenteredMeasure, add_zero],
    ← show Var[id; Pn n] = Var[id; μX n] + ((Real.sqrt n)⁻¹) ^ 2 / 12 by
        rw [variance_id_conv hμX2 (memLp_id_two_uniformCenteredMeasure _),
          variance_id_uniformCenteredMeasure hinv_pos],
    ← gaussianKLDiv_def, hvar_Pn, hX_var, Real.log_inv,
    show shannonEntropy (μX n) = shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P by
      rw [shannonEntropyRV_def, ← hμX_map n, shannonEntropy_map_affine _ hinv_pos.ne' 0]] at hbridge
  dsimp only [X, Function.comp_apply] at hbridge ⊢; linarith

/-- **Theorem `bernsmooth` (Bernoulli smoothing, `arXiv:2106.00514` Section 3)**:
for i.i.d. lattice random variables `V` with finite variance and maximal span `1` and an
independent i.i.d. `Bern(1 / 2)` sequence `B`,
`H(∑_{i < n} (V_i + B_i)) - log √n → 2⁻¹ * log (2 * π * e * (Var[V_0] + 1 / 4))`. -/
theorem bernsmooth {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V B : ℕ → Ω → ℝ}
    (hindepV : iIndepFun V P) (hidentV : ∀ i, IdentDistrib (V i) (V 0) P P)
    (hV2 : MemLp (V 0) 2 P) (hVmax : HasMaximalLatticeSpan (P.map (V 0)) 1)
    (hindepB : iIndepFun B P) (hB : ∀ i, P.map (B i) = symmBernoulliMeasure)
    (hindepVB : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ B i ω) P) :
    Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, (V i ω + B i ω)) P).toReal -
        Real.log (Real.sqrt n))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[V 0; P] + 4⁻¹)))) :=
  bernsmooth_of_hasLatticeSpan hindepV hidentV hV2 hVmax.hasLatticeSpan hindepB hB hindepVB

/-- Canonical product-space law-level corollary of `bernsmooth_of_hasLatticeSpan` for any
square-integrable probability measure `μ` on `ℝ` with lattice span `1`. -/
theorem bernsmooth_measure {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hμspan : HasLatticeSpan μ 1) :
    Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω : ℕ → ℝ × ℝ ↦ ∑ i ∈ Finset.range n, ((ω i).1 + (ω i).2))
        (Measure.infinitePi (fun _ : ℕ ↦ μ.prod symmBernoulliMeasure))).toReal -
          Real.log (Real.sqrt n))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + 4⁻¹)))) := by
  set P₀ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ.prod symmBernoulliMeasure)
  let V : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1
  let B : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).2
  have hVm : ∀ i, Measurable (V i) := fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hBm : ∀ i, Measurable (B i) := fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hV_map (i : ℕ) : P₀.map (V i) = μ := by
    rw [show V i = Prod.fst ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω i) from rfl,
      ← Measure.map_map measurable_fst (measurable_pi_apply i), Measure.infinitePi_map_eval,
      ← Measure.fst, Measure.fst_prod]
  have hB_map (i : ℕ) : P₀.map (B i) = symmBernoulliMeasure := by
    rw [show B i = Prod.snd ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω i) from rfl,
      ← Measure.map_map measurable_snd (measurable_pi_apply i), Measure.infinitePi_map_eval,
      ← Measure.snd, Measure.snd_prod]
  have hindepV : iIndepFun V P₀ := iIndepFun_infinitePi fun _ ↦ measurable_fst
  have hindepB : iIndepFun B P₀ := iIndepFun_infinitePi fun _ ↦ measurable_snd
  have hindepVB : IndepFun (fun ω i ↦ V i ω) (fun ω i ↦ B i ω) P₀ := by
    have hVseq := measurable_pi_iff.2 hVm; have hBseq := measurable_pi_iff.2 hBm
    rw [indepFun_iff_map_prod_eq_prod_map_map hVseq.aemeasurable hBseq.aemeasurable,
      hindepV.map_fun_eq_infinitePi_map hVm, hindepB.map_fun_eq_infinitePi_map hBm]
    simp_rw [hV_map, hB_map]
    have hcomp := congrArg (Measure.map (fun ω : ℕ → ℝ × ℝ ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)))
      (infinitePi_prod_map_prodArrow (fun _ : ℕ ↦ μ) (fun _ : ℕ ↦ symmBernoulliMeasure)).symm
    rw [Measure.map_map (hVseq.prodMk hBseq) measurable_prodArrow,
      show ((fun ω : ℕ → ℝ × ℝ ↦ (fun i ↦ (ω i).1, fun i ↦ (ω i).2)) ∘
        fun p : (ℕ → ℝ) × (ℕ → ℝ) ↦ fun i ↦ (p.1 i, p.2 i)) = id from funext fun _ ↦ rfl,
      Measure.map_id] at hcomp
    exact hcomp
  have hVvar : Var[V 0; P₀] = Var[id; μ] := by rw [← variance_id_map (hVm 0).aemeasurable, hV_map 0]
  simpa [V, B, hVvar] using bernsmooth_of_hasLatticeSpan hindepV
    (fun i ↦ ⟨(hVm i).aemeasurable, (hVm 0).aemeasurable, (hV_map i).trans (hV_map 0).symm⟩)
    ((memLp_map_measure_iff aestronglyMeasurable_id (hVm 0).aemeasurable).1 (hV_map 0 ▸ hμ2))
    (hV_map 0 ▸ hμspan) hindepB hB_map hindepVB

/-- Bernoulli smoothing entropic CLT for any i.i.d. sequence `X` whose marginal law factors as
`μ ∗ symmBernoulliMeasure` with `μ` square-integrable of lattice span `1`. -/
theorem bernsmooth_of_law_conv_symmBernoulli {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ2 : MemLp id 2 μ) (hμspan : HasLatticeSpan μ 1)
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlaw : P.map (X 0) = μ ∗ symmBernoulliMeasure) :
    Tendsto (fun n : ℕ ↦
      (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n))
      atTop (𝓝 (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[id; μ] + 4⁻¹)))) := by
  set P₀ : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μ.prod symmBernoulliMeasure)
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ (ω i).1 + (ω i).2
  have hZ_indep : iIndepFun Z P₀ := iIndepFun_infinitePi fun _ ↦ measurable_add
  have hZ_map (i : ℕ) : P₀.map (Z i) = μ ∗ symmBernoulliMeasure := by
    rw [show Z i = (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω i) from rfl,
      ← Measure.map_map measurable_add (measurable_pi_apply i), Measure.infinitePi_map_eval]; rfl
  have hmap_eq (n : ℕ) :
      P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) =
        P₀.map (fun ω ↦ ∑ i ∈ Finset.range n, Z i ω) := by
    induction n with
    | zero => simp [Measure.map_const]
    | succ n ih =>
      have hXaem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
      have hZaem : ∀ i, AEMeasurable (Z i) P₀ := fun i ↦
        (measurable_add.comp (measurable_pi_apply i)).aemeasurable
      simp_rw [Finset.sum_range_succ]
      rw [map_add_eq_conv_of_indepFun (Finset.aemeasurable_fun_sum _ fun i _ ↦ hXaem i) (hXaem n)
          (by convert hindep.indepFun_sum_range_succ₀ hXaem n using 1; ext ω; simp),
        map_add_eq_conv_of_indepFun (Finset.aemeasurable_fun_sum _ fun i _ ↦ hZaem i) (hZaem n)
          (by convert hZ_indep.indepFun_sum_range_succ₀ hZaem n using 1; ext ω; simp),
        ih, (hident n).map_eq, hlaw, hZ_map n]
  refine (bernsmooth_measure hμ2 hμspan).congr fun n ↦ ?_
  rw [shannonEntropyRV_def, shannonEntropyRV_def, hmap_eq n]

end BernoulliSmoothing

end Papers.arxiv_2106_00514
