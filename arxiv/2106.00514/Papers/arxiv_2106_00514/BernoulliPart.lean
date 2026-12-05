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

public import PaperLib.InformationTheory.Entropy.LatticeDither
public import Mathlib.Probability.ConditionalProbability
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Bernoulli Part Decomposition and Asymptotic Bernoulli Step in Lattice Sums

Formalization of Section 4 (``) of Lampros Gavalakis and Ioannis Kontoyiannis,
"Entropy and the discrete central limit theorem" (`arXiv:2106.00514`): the single-step Bernoulli
part decomposition for real-line unit-span lattice laws, a counterexample and block-grouped repair
for the positivity claim in equation `(qpositive)`, and Lemma `Sndecomp` (``).

## Main declarations
- `bernoulliPartParam`, `bernoulliPartWeight`, `bernoulliPartJoint`: single-step Bernoulli part
  parameter `q`, joint mass weights `p_{V,W}`, and joint law on `ℝ × Bool`.
- `bernoulliPartParam_lt_one`, `bernoulliPartParam_pos_iff`,
  `isProbabilityMeasure_bernoulliPartJoint`, `bernoulliPartJoint_map_add_bern`,
  `memLp_two_fst_bernoulliPartJoint`.
- `unifZeroTwoFive`, `hasMaximalLatticeSpan_unifZeroTwoFive`,
  `bernoulliPartParam_unifZeroTwoFive_eq_zero`: counterexample showing maximal span `1` alone does
  not imply `q > 0`.
- `exists_block_bernoulliPartParam_pos`: repaired positivity on a finite i.i.d. block sum.
- `lemma_sndecomp`: full formalization of Lemma `Sndecomp` (``), together with
  conditioning corollaries `cond_prod_snd_true_map_add_bern`,
  `variance_cond_prod_snd_true_eq_add_quarter`, and `hasLatticeSpan_cond_snd_true_map_fst`.

## Source correspondence
In `main.tex` (`arXiv:2106.00514`, ``):
- Single-step Bernoulli part decomposition (`L2098`–`L2122`): `bernoulliPartParam`,
  `bernoulliPartWeight`, `bernoulliPartJoint`, `bernoulliPartParam_lt_one`,
  `isProbabilityMeasure_bernoulliPartJoint`, `bernoulliPartJoint_snd_true`,
  `bernoulliPartJoint_snd_false`, `bernoulliPartJoint_map_add_bern`.
- Equation `` (`L2123`–`L2128`): `unifZeroTwoFive`,
  `hasMaximalLatticeSpan_unifZeroTwoFive`, `bernoulliPartParam_unifZeroTwoFive_eq_zero`,
  `exists_block_bernoulliPartParam_pos`.
- Lemma `` (`L2136`–`L2216`), equations `` and
  ``: `lemma_sndecomp`, `cond_prod_snd_true_map_add_bern`,
  `variance_cond_prod_snd_true_eq_add_quarter`, `hasLatticeSpan_cond_snd_true_map_fst`.

## Formalization Notes
- Equation `` in `arXiv:2106.00514` states that maximal lattice span `1` implies
  `q = ∑_{k ∈ ℤ} min(p(k), p(k + 1)) > 0`. For `unifZeroTwoFive = Unif{0, 2, 5}` (maximal span `1`
  since `gcd(2, 5) = 1`), no two consecutive integers have positive mass, so `q = 0`
  (`hasMaximalLatticeSpan_unifZeroTwoFive`, `bernoulliPartParam_unifZeroTwoFive_eq_zero`).
  Passing to a finite i.i.d. block sum `S_m` (`m ≥ 1`) restores `q_m > 0`
  (`exists_block_bernoulliPartParam_pos`), and grouping `n = r * m + s` proves Lemma `Sndecomp`
  unconditionally for all maximal-span-`1` i.i.d. sequences.
-/

public section

namespace Papers.arxiv_2106_00514

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Private Measure, Convolution, and Conditioning Helpers -/

private noncomputable def bernHalf : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1

private lemma isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]; simp⟩

private instance instIsProbabilityMeasureBernHalf : IsProbabilityMeasure bernHalf := ⟨by
  simp only [bernHalf, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private lemma memLp_id_two_bernHalf : MemLp id 2 bernHalf := by
  refine memLp_of_bounded (a := 0) (b := 1) ?_ aestronglyMeasurable_id 2
  rw [ae_iff]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  change bernHalf (Set.Icc (0 : ℝ) 1)ᶜ = 0
  simp [bernHalf, h0, h1]

private lemma ae_mem_int_bernHalf :
    ∀ᵐ x ∂bernHalf, x ∈ Set.range (fun k : ℤ ↦ (k : ℝ)) := by
  rw [ae_iff]
  have h0 : (0 : ℝ) ∈ Set.range (fun k : ℤ ↦ (k : ℝ)) := ⟨0, by simp⟩
  have h1 : (1 : ℝ) ∈ Set.range (fun k : ℤ ↦ (k : ℝ)) := ⟨1, by simp⟩
  change bernHalf (Set.range (fun k : ℤ ↦ (k : ℝ)))ᶜ = 0
  simp [bernHalf, h0, h1]

private lemma integral_bernHalf {f : ℝ → ℝ} :
    ∫ x, f x ∂bernHalf = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  have hi0 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hi1 : Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [bernHalf, integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private lemma variance_id_bernHalf : Var[id; bernHalf] = 4⁻¹ := by
  rw [variance_eq_sub memLp_id_two_bernHalf]
  change (∫ x, x ^ 2 ∂bernHalf) - (∫ x, x ∂bernHalf) ^ 2 = 4⁻¹
  rw [integral_bernHalf, integral_bernHalf]
  norm_num

private lemma lintegral_bernHalf {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂bernHalf = 2⁻¹ * f 0 + 2⁻¹ * f 1 := by
  rw [bernHalf, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, lintegral_dirac' _ hf]
  simp only [smul_eq_mul]

private lemma measurable_addBern :
    Measurable (fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0) :=
  (measurable_fst.comp measurable_fst).add
    (Measurable.ite (measurable_snd.comp measurable_fst (measurableSet_singleton true))
      measurable_snd measurable_const)

private lemma lintegral_map_addBern {ν : Measure (ℝ × Bool)}
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂((ν.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0)) =
      ∫⁻ x, ∫⁻ b, f (x.1 + if x.2 then b else 0) ∂bernHalf ∂ν := by
  rw [lintegral_map hf measurable_addBern,
    lintegral_prod (fun p : (ℝ × Bool) × ℝ ↦ f (p.1.1 + if p.1.2 then p.2 else 0))
      (hf.comp measurable_addBern).aemeasurable]

private lemma measurableSet_snd_eq (b : Bool) : MeasurableSet {p : ℝ × Bool | p.2 = b} :=
  measurable_snd (measurableSet_singleton b)

private lemma measurableSet_fst_snd_eq (b : Bool) :
    MeasurableSet {p : (ℝ × Bool) × ℝ | p.1.2 = b} :=
  (measurable_snd.comp measurable_fst) (measurableSet_singleton b)

private lemma summable_measureReal_lattice {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℝ) :
    Summable (fun k : ℤ ↦ μ.real {a + (k : ℝ)}) := by
  have hdisj : Pairwise fun k₁ k₂ : ℤ ↦ Disjoint ({a + (k₁ : ℝ)} : Set ℝ) {a + (k₂ : ℝ)} :=
    fun _ _ hne ↦ Set.disjoint_singleton.2 fun heq ↦ hne (Int.cast_injective (add_left_cancel heq))
  have htsum : (∑' k : ℤ, μ {a + (k : ℝ)}) ≠ ⊤ := by
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _]
    exact measure_ne_top μ _
  simpa [Measure.real] using (ENNReal.hasSum_toReal htsum).summable

private lemma memLp_cond {α : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set α}
    {f : α → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) : MemLp f p (μ[|s]) := by
  by_cases hs0 : μ s = 0
  · rw [cond_eq_zero_of_meas_eq_zero hs0]
    exact hf.mono_measure (Measure.zero_le μ)
  · rw [ProbabilityTheory.cond]
    exact (hf.restrict s).smul_measure (ENNReal.inv_ne_top.2 hs0)

private lemma cond_prod_univ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {s : Set α} :
    (μ.prod ν)[|s ×ˢ Set.univ] = (μ[|s]).prod ν := by
  by_cases hs0 : μ s = 0
  · have hprod0 : (μ.prod ν) (s ×ˢ Set.univ) = 0 := by rw [Measure.prod_prod, hs0, zero_mul]
    rw [cond_eq_zero_of_meas_eq_zero hprod0, cond_eq_zero_of_meas_eq_zero hs0, Measure.zero_prod]
  · rw [ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_prod, measure_univ, mul_one,
      ← Measure.prod_restrict s Set.univ, Measure.restrict_univ, Measure.prod_smul_left]

private lemma integral_eq_add_cond {α : Type*} [MeasurableSpace α] {ξ : Measure α}
    [IsFiniteMeasure ξ] {E : Set α} (hE : MeasurableSet E) {f : α → ℝ} (hf : Integrable f ξ) :
    ∫ x, f x ∂ξ = ξ.real Eᶜ * (∫ x, f x ∂(ξ[|Eᶜ])) + ξ.real E * (∫ x, f x ∂(ξ[|E])) := by
  have hpart (A : Set α) : ξ.real A * ∫ x, f x ∂(ξ[|A]) = ∫ x in A, f x ∂ξ := by
    by_cases hA : ξ A = 0
    · simp [Measure.real, hA, Measure.restrict_eq_zero.2 hA]
    · have hAr : ξ.real A ≠ 0 := ENNReal.toReal_ne_zero.2 ⟨hA, measure_ne_top ξ A⟩
      rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      exact mul_inv_cancel_left₀ hAr _
  rw [hpart Eᶜ, hpart E, add_comm, integral_add_compl hE hf]

private lemma memLp_id_two_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    MemLp id 2 (μ ∗ ν) := by
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact (hμ.comp_fst ν).add (hν.comp_snd μ)

private lemma integral_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ x, x ∂(μ ∗ ν) = (∫ x, x ∂μ) + (∫ y, y ∂ν) := by
  have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod ν) := (hμ.comp_fst ν).integrable one_le_two
  have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod ν) := (hν.comp_snd μ).integrable one_le_two
  have hmap : ∫ x, x ∂(μ ∗ ν) = ∫ p : ℝ × ℝ, (p.1 + p.2) ∂(μ.prod ν) :=
    integral_map measurable_add.aemeasurable aestronglyMeasurable_id
  rw [hmap, integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp [integral_const]

private lemma variance_id_conv {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    Var[id; μ ∗ ν] = Var[id; μ] + Var[id; ν] := by
  rw [Measure.conv, variance_id_map measurable_add.aemeasurable]
  exact variance_add_prod (X := id) (Y := id) hμ hν

private noncomputable def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n + 1 => convPow μ n ∗ μ

private instance instIsProbabilityMeasureConvPow (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ n : ℕ, IsProbabilityMeasure (convPow μ n)
  | 0 => by simp only [convPow]; infer_instance
  | n + 1 => by
      have hprob := instIsProbabilityMeasureConvPow μ n
      simp only [convPow]; infer_instance

private lemma convPow_add (μ : Measure ℝ) [IsProbabilityMeasure μ] (a : ℕ) :
    ∀ b : ℕ, convPow μ (a + b) = convPow μ a ∗ convPow μ b
  | 0 => by simp [convPow]
  | b + 1 => by rw [← Nat.add_assoc, convPow, convPow_add μ a b, convPow, Measure.conv_assoc]

private lemma convPow_mul (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    ∀ r : ℕ, convPow μ (r * m) = convPow (convPow μ m) r
  | 0 => by simp [convPow]
  | r + 1 => by rw [Nat.succ_mul, convPow_add μ (r * m) m, convPow_mul μ m r, convPow]

private lemma memLp_id_two_convPow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : ∀ n : ℕ, MemLp id 2 (convPow μ n)
  | 0 => by
      simp only [convPow]
      exact memLp_of_bounded (a := 0) (b := 0) (by simp) aestronglyMeasurable_id 2
  | n + 1 => memLp_id_two_conv (memLp_id_two_convPow h2 n) h2

private lemma integral_id_convPow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : ∀ n : ℕ, ∫ x, x ∂(convPow μ n) = (n : ℝ) * ∫ x, x ∂μ
  | 0 => by simp [convPow]
  | n + 1 => by
      rw [convPow, integral_id_conv (memLp_id_two_convPow h2 n) h2, integral_id_convPow h2 n]
      push_cast; ring

private lemma variance_id_convPow {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) : ∀ n : ℕ, Var[id; convPow μ n] = (n : ℝ) * Var[id; μ]
  | 0 => by simp [convPow]
  | n + 1 => by
      rw [convPow, variance_id_conv (memLp_id_two_convPow h2 n) h2, variance_id_convPow h2 n]
      push_cast; ring

private lemma map_sum_range_eq_convPow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ n : ℕ, P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = convPow (P.map (X 0)) n
  | 0 => by simp [convPow, Measure.map_const]
  | n + 1 => by
      have hXaem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
      have hSn_aem : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P :=
        Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ hXaem i
      have hfun : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i := by
        ext ω; simp [Finset.sum_apply]
      have hind : IndepFun (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (X n) P :=
        hfun ▸ hindep.indepFun_sum_range_succ₀ hXaem n
      have hsum_eq : (fun ω ↦ ∑ i ∈ Finset.range (n + 1), X i ω) =
          (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘
            (fun ω ↦ (∑ i ∈ Finset.range n, X i ω, X n ω)) := by
        ext ω; exact Finset.sum_range_succ (fun i ↦ X i ω) n
      rw [hsum_eq, ← AEMeasurable.map_map_of_aemeasurable
          measurable_add.aemeasurable (hSn_aem.prodMk (hXaem n)),
        (indepFun_iff_map_prod_eq_prod_map_map hSn_aem (hXaem n)).1 hind,
        ← Measure.conv, map_sum_range_eq_convPow hindep hident n, (hident n).map_eq, convPow]

private lemma ae_mem_lattice_conv {μ ν : Measure ℝ} [IsProbabilityMeasure ν] {a b : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)))
    (hν : ∀ᵐ y ∂ν, y ∈ Set.range (fun k : ℤ ↦ b + (k : ℝ))) :
    ∀ᵐ z ∂(μ ∗ ν), z ∈ Set.range (fun k : ℤ ↦ (a + b) + (k : ℝ)) := by
  set L := Set.range (fun k : ℤ ↦ (a + b) + (k : ℝ))
  have hL_meas : MeasurableSet Lᶜ := (Set.countable_range _).measurableSet.compl
  rw [ae_iff]
  change (μ ∗ ν) Lᶜ = 0
  rw [← lintegral_indicator_one hL_meas,
    Measure.lintegral_conv (f := Lᶜ.indicator 1) (measurable_one.indicator hL_meas)]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hμ] with x ⟨k₁, hk₁⟩
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [hν] with y ⟨k₂, hk₂⟩
  have hxy : x + y ∈ L := ⟨k₁ + k₂, by rw [← hk₁, ← hk₂]; push_cast; ring⟩
  simp [hxy]

private lemma ae_mem_lattice_convPow {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    ∀ n : ℕ, ∀ᵐ x ∂(convPow μ n), x ∈ Set.range (fun k : ℤ ↦ (n : ℝ) * a + (k : ℝ))
  | 0 => by
      simp only [convPow, Nat.cast_zero, zero_mul, zero_add]
      rw [ae_dirac_eq]; exact ⟨0, by simp⟩
  | n + 1 => by
      filter_upwards [ae_mem_lattice_conv (ae_mem_lattice_convPow hμ n) hμ] with x ⟨k, hk⟩
      exact ⟨k, by rw [← hk]; push_cast; ring⟩

/-! ### Section 1: Single-Step Bernoulli Part Decomposition -/

section SingleStep

/-- The Bernoulli part parameter `q = ∑_{k ∈ ℤ} min(p(k), p(k + 1))` of a real-line measure `μ`
on the unit-span lattice `a + ℤ`. -/
noncomputable def bernoulliPartParam (μ : Measure ℝ) (a : ℝ) : ℝ :=
  ∑' k : ℤ, min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)})

lemma bernoulliPartParam_def (μ : Measure ℝ) (a : ℝ) :
    bernoulliPartParam μ a =
      ∑' k : ℤ, min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)}) := by
  rfl

/-- The Bernoulli part parameter is always nonnegative. -/
theorem bernoulliPartParam_nonneg (μ : Measure ℝ) (a : ℝ) :
    0 ≤ bernoulliPartParam μ a :=
  tsum_nonneg fun _ ↦ le_min measureReal_nonneg measureReal_nonneg

private lemma summable_min_measureReal {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℝ) :
    Summable (fun k : ℤ ↦ min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)})) :=
  Summable.of_nonneg_of_le (fun _ ↦ le_min measureReal_nonneg measureReal_nonneg)
    (fun _ ↦ min_le_left _ _) (summable_measureReal_lattice a)

/-- For a probability measure concentrated on `a + ℤ`, its Bernoulli part parameter is strictly
less than `1`. -/
theorem bernoulliPartParam_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    bernoulliPartParam μ a < 1 := by
  set p : ℤ → ℝ := fun k ↦ μ.real {a + (k : ℝ)}
  set g : ℤ → ℝ := fun k ↦ min (p k) (p (k + 1))
  have hae1 : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * 1) := by simpa using hae
  have hp1 : HasSum p 1 := by
    simpa only [mul_one] using hasSum_measureReal_lattice_eq_one one_ne_zero hae1
  have hg_sum : Summable g := summable_min_measureReal a
  have hle : bernoulliPartParam μ a ≤ 1 := by
    rw [bernoulliPartParam_def, ← hp1.tsum_eq]
    exact hg_sum.tsum_le_tsum (fun _ ↦ min_le_left _ _) hp1.summable
  refine hle.lt_of_ne fun heq ↦ ?_
  have hdiff_sum : Summable (fun k : ℤ ↦ p k - g k) := hp1.summable.sub hg_sum
  have hdiff_nn : ∀ k : ℤ, 0 ≤ p k - g k := fun k ↦ sub_nonneg.2 (min_le_left _ _)
  have hdiff_zero : (∑' k : ℤ, (p k - g k)) = 0 := by
    rw [hp1.summable.tsum_sub hg_sum, hp1.tsum_eq, ← bernoulliPartParam_def, heq, sub_self]
  have hmono_step : ∀ k : ℤ, p k ≤ p (k + 1) := fun k ↦ by
    have hk0 : p k - g k = 0 := by
      by_contra hne
      have hpos : 0 < p k - g k := lt_of_le_of_ne (hdiff_nn k) (Ne.symm hne)
      exact hpos.ne' (le_antisymm ((hdiff_sum.le_tsum k fun j _ ↦ hdiff_nn j).trans_eq hdiff_zero)
        (hdiff_nn k))
    exact min_eq_left_iff.1 (by linarith)
  have hmono : ∀ (k₀ : ℤ) (n : ℕ), p k₀ ≤ p (k₀ + (n : ℤ)) := fun k₀ n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show k₀ + ((n + 1 : ℕ) : ℤ) = k₀ + (n : ℤ) + 1 by push_cast; ring]
        exact ih.trans (hmono_step (k₀ + (n : ℤ)))
  have hex : ∃ k₀ : ℤ, 0 < p k₀ := by
    by_contra! hle0
    have hp0 : ∀ k : ℤ, p k = 0 := fun k ↦ le_antisymm (hle0 k) measureReal_nonneg
    linarith [hp1.tsum_eq, (show (∑' k : ℤ, p k) = 0 by simp [hp0])]
  obtain ⟨k₀, hk₀⟩ := hex
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / p k₀)
  let emb : ℕ ↪ ℤ := ⟨fun n ↦ k₀ + (n : ℤ), fun _ _ h ↦ Int.ofNat.inj (add_left_cancel h)⟩
  have hsum_le : ∑ n ∈ Finset.range N, p (k₀ + (n : ℤ)) ≤ 1 := by
    rw [show ∑ n ∈ Finset.range N, p (k₀ + (n : ℤ)) = ∑ k ∈ (Finset.range N).map emb, p k from
      (Finset.sum_map (Finset.range N) emb p).symm]
    exact sum_le_hasSum _ (fun _ _ ↦ measureReal_nonneg) hp1
  have hlower : (N : ℝ) * p k₀ ≤ ∑ n ∈ Finset.range N, p (k₀ + (n : ℤ)) :=
    (by simp : (N : ℝ) * p k₀ = ∑ _n ∈ Finset.range N, p k₀).trans_le
      (Finset.sum_le_sum fun n _ ↦ hmono k₀ n)
  rw [div_lt_iff₀ hk₀] at hN
  linarith

/-- Positivity characterization of `bernoulliPartParam`: `q > 0` holds if and only if two adjacent
lattice sites `a + k` and `a + k + 1` both have positive mass. -/
theorem bernoulliPartParam_pos_iff {μ : Measure ℝ} [IsFiniteMeasure μ] {a : ℝ} :
    0 < bernoulliPartParam μ a ↔
      ∃ k : ℤ, 0 < μ.real {a + (k : ℝ)} ∧ 0 < μ.real {a + ((k + 1 : ℤ) : ℝ)} := by
  have hg_sum := summable_min_measureReal (μ := μ) a
  have hg_nn : ∀ k : ℤ, 0 ≤ min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)}) :=
    fun _ ↦ le_min measureReal_nonneg measureReal_nonneg
  constructor
  · intro hpos
    by_contra! hall
    have hzero : ∀ k : ℤ,
        min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)}) = 0 := fun k ↦ by
      rcases (measureReal_nonneg (μ := μ) (s := {a + (k : ℝ)})).eq_or_lt with h0 | hpos1
      · rw [← h0, min_eq_left measureReal_nonneg]
      · rw [le_antisymm (hall k hpos1) measureReal_nonneg, min_eq_right measureReal_nonneg]
    rw [bernoulliPartParam_def, tsum_congr hzero, tsum_zero] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨k, hk₁, hk₂⟩
    rw [bernoulliPartParam_def]
    exact lt_of_lt_of_le (lt_min hk₁ hk₂) (hg_sum.le_tsum k fun j _ ↦ hg_nn j)

/-- Joint probability mass weights `p_{V,W}(k, w)` of the single-step Bernoulli part decomposition
on the unit-span lattice `a + ℤ`. -/
noncomputable def bernoulliPartWeight (μ : Measure ℝ) (a : ℝ) (k : ℤ) (w : Bool) : ℝ :=
  if w then min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)})
  else μ.real {a + (k : ℝ)} -
    2⁻¹ * (min (μ.real {a + ((k - 1 : ℤ) : ℝ)}) (μ.real {a + (k : ℝ)}) +
      min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)}))

lemma bernoulliPartWeight_def (μ : Measure ℝ) (a : ℝ) (k : ℤ) (w : Bool) :
    bernoulliPartWeight μ a k w =
      if w then min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)})
      else μ.real {a + (k : ℝ)} -
        2⁻¹ * (min (μ.real {a + ((k - 1 : ℤ) : ℝ)}) (μ.real {a + (k : ℝ)}) +
          min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)})) := by
  rfl

@[simp]
lemma bernoulliPartWeight_true (μ : Measure ℝ) (a : ℝ) (k : ℤ) :
    bernoulliPartWeight μ a k true =
      min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)}) := by
  rfl

@[simp]
lemma bernoulliPartWeight_false (μ : Measure ℝ) (a : ℝ) (k : ℤ) :
    bernoulliPartWeight μ a k false =
      μ.real {a + (k : ℝ)} -
        2⁻¹ * (min (μ.real {a + ((k - 1 : ℤ) : ℝ)}) (μ.real {a + (k : ℝ)}) +
          min (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)})) := by
  rfl

/-- Every Bernoulli part joint weight is nonnegative. -/
theorem bernoulliPartWeight_nonneg (μ : Measure ℝ) (a : ℝ) (k : ℤ) (w : Bool) :
    0 ≤ bernoulliPartWeight μ a k w := by
  cases w
  · simp only [bernoulliPartWeight_false]
    linarith [min_le_right (μ.real {a + ((k - 1 : ℤ) : ℝ)}) (μ.real {a + (k : ℝ)}),
      min_le_left (μ.real {a + (k : ℝ)}) (μ.real {a + ((k + 1 : ℤ) : ℝ)})]
  · simp only [bernoulliPartWeight_true]
    exact le_min measureReal_nonneg measureReal_nonneg

/-- Each Bernoulli part joint weight at `(k, w)` is bounded above by `μ.real {a + k}`. -/
theorem bernoulliPartWeight_le_measureReal (μ : Measure ℝ) (a : ℝ) (k : ℤ) (w : Bool) :
    bernoulliPartWeight μ a k w ≤ μ.real {a + (k : ℝ)} := by
  cases w
  · simp only [bernoulliPartWeight_false]
    linarith [le_min (measureReal_nonneg (μ := μ) (s := {a + ((k - 1 : ℤ) : ℝ)}))
        (measureReal_nonneg (μ := μ) (s := {a + (k : ℝ)})),
      le_min (measureReal_nonneg (μ := μ) (s := {a + (k : ℝ)}))
        (measureReal_nonneg (μ := μ) (s := {a + ((k + 1 : ℤ) : ℝ)}))]
  · simp only [bernoulliPartWeight_true]; exact min_le_left _ _

private lemma bernoulliPartWeight_marginal (μ : Measure ℝ) (a : ℝ) (k : ℤ) :
    bernoulliPartWeight μ a k false +
      2⁻¹ * bernoulliPartWeight μ a k true +
      2⁻¹ * bernoulliPartWeight μ a (k - 1) true = μ.real {a + (k : ℝ)} := by
  simp only [bernoulliPartWeight_false, bernoulliPartWeight_true, sub_add_cancel]; ring

private lemma hasSum_bernoulliPartWeight_true {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℝ) :
    HasSum (fun k : ℤ ↦ bernoulliPartWeight μ a k true) (bernoulliPartParam μ a) :=
  (summable_min_measureReal a).hasSum

private lemma hasSum_bernoulliPartWeight_false {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    HasSum (fun k : ℤ ↦ bernoulliPartWeight μ a k false) (1 - bernoulliPartParam μ a) := by
  have hae1 : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * 1) := by simpa using hae
  have hp1 : HasSum (fun k : ℤ ↦ μ.real {a + (k : ℝ)}) 1 := by
    simpa only [mul_one] using hasSum_measureReal_lattice_eq_one one_ne_zero hae1
  have htrue := hasSum_bernoulliPartWeight_true (μ := μ) a
  have hshift : HasSum (fun k : ℤ ↦ bernoulliPartWeight μ a (k - 1) true)
      (bernoulliPartParam μ a) := (Equiv.subRight (1 : ℤ)).hasSum_iff.2 htrue
  have hcomb := hp1.sub ((hshift.add htrue).mul_left (2⁻¹ : ℝ))
  rw [show 1 - 2⁻¹ * (bernoulliPartParam μ a + bernoulliPartParam μ a) =
      1 - bernoulliPartParam μ a by ring] at hcomb
  exact hcomb.congr_fun fun k ↦ by
    simp only [bernoulliPartWeight_false, bernoulliPartWeight_true, sub_add_cancel]

/-- The joint probability distribution of `(V, W)` on `ℝ × Bool` in the single-step Bernoulli part
decomposition of `μ` on `a + ℤ`. -/
noncomputable def bernoulliPartJoint (μ : Measure ℝ) (a : ℝ) : Measure (ℝ × Bool) :=
  Measure.sum fun p : ℤ × Bool ↦
    ENNReal.ofReal (bernoulliPartWeight μ a p.1 p.2) • Measure.dirac (a + (p.1 : ℝ), p.2)

lemma bernoulliPartJoint_def (μ : Measure ℝ) (a : ℝ) :
    bernoulliPartJoint μ a =
      Measure.sum fun p : ℤ × Bool ↦
        ENNReal.ofReal (bernoulliPartWeight μ a p.1 p.2) • Measure.dirac (a + (p.1 : ℝ), p.2) := by
  rfl

private lemma bernoulliPartJoint_apply_snd (μ : Measure ℝ) (a : ℝ) (b : Bool) :
    (bernoulliPartJoint μ a) {p | p.2 = b} =
      ∑' k : ℤ, ENNReal.ofReal (bernoulliPartWeight μ a k b) := by
  rw [bernoulliPartJoint_def, Measure.sum_apply _ (measurableSet_snd_eq b), tsum_prod']
  refine tsum_congr fun k ↦ ?_
  rw [tsum_bool]
  cases b <;> simp [Measure.dirac_apply' _ (measurableSet_snd_eq _)]

/-- The single-step Bernoulli part joint law `(V, W)` is a probability measure whenever `μ` is a
probability measure concentrated on `a + ℤ`. -/
theorem isProbabilityMeasure_bernoulliPartJoint {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    IsProbabilityMeasure (bernoulliPartJoint μ a) := by
  refine ⟨?_⟩
  have hsplit : (Set.univ : Set (ℝ × Bool)) = {p | p.2 = false} ∪ {p | p.2 = true} := by
    ext ⟨_, w⟩; cases w <;> simp
  have hdisj : Disjoint {p : ℝ × Bool | p.2 = false} {p : ℝ × Bool | p.2 = true} :=
    Set.disjoint_left.2 fun _ h₁ h₂ ↦ by simp_all
  rw [hsplit, measure_union hdisj (measurableSet_snd_eq true),
    bernoulliPartJoint_apply_snd, bernoulliPartJoint_apply_snd]
  have hf := hasSum_bernoulliPartWeight_false hae
  have ht := hasSum_bernoulliPartWeight_true (μ := μ) a
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ bernoulliPartWeight_nonneg μ a k false) hf.summable,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ bernoulliPartWeight_nonneg μ a k true) ht.summable,
    hf.tsum_eq, ht.tsum_eq, ← ENNReal.ofReal_add (by linarith [bernoulliPartParam_lt_one hae])
      (bernoulliPartParam_nonneg μ a)]
  simp

/-- The first coordinate `V` of `bernoulliPartJoint μ a` is concentrated almost everywhere on
`a + ℤ`. -/
theorem bernoulliPartJoint_ae_fst_mem_lattice (μ : Measure ℝ) (a : ℝ) :
    ∀ᵐ p ∂(bernoulliPartJoint μ a), p.1 ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)) := by
  set S : Set (ℝ × Bool) := Prod.fst ⁻¹' Set.range (fun k : ℤ ↦ a + (k : ℝ))
  have hS : MeasurableSet Sᶜ := (measurable_fst (Set.countable_range _).measurableSet).compl
  rw [ae_iff]
  change (bernoulliPartJoint μ a) Sᶜ = 0
  rw [bernoulliPartJoint_def, Measure.sum_apply _ hS, tsum_eq_zero_iff]
  intro p
  have hmem : (a + (p.1 : ℝ), p.2) ∈ S := ⟨p.1, rfl⟩
  simp [Measure.dirac_apply' _ hS, hmem]

/-- The event `{W = true}` under `bernoulliPartJoint μ a` has probability `bernoulliPartParam μ a`.
-/
theorem bernoulliPartJoint_snd_true {μ : Measure ℝ} [IsFiniteMeasure μ] (a : ℝ) :
    (bernoulliPartJoint μ a).real {p | p.2 = true} = bernoulliPartParam μ a := by
  have ht := hasSum_bernoulliPartWeight_true (μ := μ) a
  rw [Measure.real, bernoulliPartJoint_apply_snd,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ bernoulliPartWeight_nonneg μ a k true) ht.summable,
    ht.tsum_eq, ENNReal.toReal_ofReal (bernoulliPartParam_nonneg μ a)]

/-- The event `{W = false}` under `bernoulliPartJoint μ a` has probability
`1 - bernoulliPartParam μ a`. -/
theorem bernoulliPartJoint_snd_false {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    (bernoulliPartJoint μ a).real {p | p.2 = false} = 1 - bernoulliPartParam μ a := by
  have hf := hasSum_bernoulliPartWeight_false hae
  rw [Measure.real, bernoulliPartJoint_apply_snd,
    ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ bernoulliPartWeight_nonneg μ a k false) hf.summable,
    hf.tsum_eq, ENNReal.toReal_ofReal (by linarith [bernoulliPartParam_lt_one hae])]

/-- **Single-step Bernoulli part identity**: for `(V, W) ~ bernoulliPartJoint μ a` and independent
`B ~ Bern(1/2)`, the law of `V + W * B` equals `μ`. -/
theorem bernoulliPartJoint_map_add_bern {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    ((bernoulliPartJoint μ a).prod
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1)).map
      (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = μ := by
  have hjoint_prob : IsProbabilityMeasure (bernoulliPartJoint μ a) :=
    isProbabilityMeasure_bernoulliPartJoint hae
  change ((bernoulliPartJoint μ a).prod bernHalf).map
    (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = μ
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  rw [lintegral_map_addBern hf]
  have hinner (x : ℝ × Bool) :
      ∫⁻ b, f (x.1 + if x.2 then b else 0) ∂bernHalf =
        2⁻¹ * f (x.1 + if x.2 then 0 else 0) + 2⁻¹ * f (x.1 + if x.2 then 1 else 0) :=
    lintegral_bernHalf (hf.comp (measurable_const.add (by cases x.2 <;> fun_prop)))
  simp_rw [hinner]
  have hmeas_g : Measurable (fun x : ℝ × Bool ↦
      2⁻¹ * f (x.1 + if x.2 then 0 else 0) + 2⁻¹ * f (x.1 + if x.2 then 1 else 0)) := by
    have hm0 : Measurable (fun x : ℝ × Bool ↦ x.1 + if x.2 then (0 : ℝ) else 0) :=
      measurable_fst.add (Measurable.ite (measurableSet_snd_eq true)
        measurable_const measurable_const)
    have hm1 : Measurable (fun x : ℝ × Bool ↦ x.1 + if x.2 then (1 : ℝ) else 0) :=
      measurable_fst.add (Measurable.ite (measurableSet_snd_eq true)
        measurable_const measurable_const)
    exact (measurable_const.mul (hf.comp hm0)).add (measurable_const.mul (hf.comp hm1))
  rw [bernoulliPartJoint_def, lintegral_sum_measure]
  have hterm (p : ℤ × Bool) :
      ∫⁻ x, (2⁻¹ * f (x.1 + if x.2 then 0 else 0) + 2⁻¹ * f (x.1 + if x.2 then 1 else 0)) ∂
        (ENNReal.ofReal (bernoulliPartWeight μ a p.1 p.2) • Measure.dirac (a + (p.1 : ℝ), p.2)) =
      ENNReal.ofReal (bernoulliPartWeight μ a p.1 p.2) *
        (2⁻¹ * f (a + (p.1 : ℝ) + if p.2 then 0 else 0) +
         2⁻¹ * f (a + (p.1 : ℝ) + if p.2 then 1 else 0)) := by
    rw [lintegral_smul_measure, lintegral_dirac' _ hmeas_g, smul_eq_mul]
  simp_rw [hterm]
  rw [tsum_prod']
  have h2half : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
    rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hhalf_of : ENNReal.ofReal (2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hbool (k : ℤ) :
      (∑' w : Bool, ENNReal.ofReal (bernoulliPartWeight μ a k w) *
        (2⁻¹ * f (a + (k : ℝ) + if w then 0 else 0) +
         2⁻¹ * f (a + (k : ℝ) + if w then 1 else 0))) =
      (ENNReal.ofReal (bernoulliPartWeight μ a k false) * f (a + (k : ℝ)) +
       ENNReal.ofReal (2⁻¹ * bernoulliPartWeight μ a k true) * f (a + (k : ℝ))) +
      ENNReal.ofReal (2⁻¹ * bernoulliPartWeight μ a k true) * f (a + ((k + 1 : ℤ) : ℝ)) := by
    rw [tsum_bool]
    have hadd_f : 2⁻¹ * f (a + (k : ℝ)) + 2⁻¹ * f (a + (k : ℝ)) = f (a + (k : ℝ)) := by
      rw [← add_mul, h2half, one_mul]
    have hcast : a + (k : ℝ) + 1 = a + ((k + 1 : ℤ) : ℝ) := by push_cast; ring
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hadd_f, hcast,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹), hhalf_of]
    ring
  simp_rw [hbool]
  rw [tsum_add, tsum_add]
  have hshift :
      (∑' k : ℤ, ENNReal.ofReal (2⁻¹ * bernoulliPartWeight μ a k true) *
        f (a + ((k + 1 : ℤ) : ℝ))) =
      ∑' k : ℤ, ENNReal.ofReal (2⁻¹ * bernoulliPartWeight μ a (k - 1) true) * f (a + (k : ℝ)) := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq]
    exact tsum_congr fun k ↦ by simp [sub_add_cancel]
  rw [hshift, ← tsum_add, ← tsum_add]
  have hcombine (k : ℤ) :
      ENNReal.ofReal (bernoulliPartWeight μ a k false) * f (a + (k : ℝ)) +
      ENNReal.ofReal (2⁻¹ * bernoulliPartWeight μ a k true) * f (a + (k : ℝ)) +
      ENNReal.ofReal (2⁻¹ * bernoulliPartWeight μ a (k - 1) true) * f (a + (k : ℝ)) =
      μ {a + (k : ℝ)} * f (a + (k : ℝ)) := by
    rw [← add_mul, ← add_mul,
      ← ENNReal.ofReal_add (bernoulliPartWeight_nonneg μ a k false)
        (mul_nonneg (by norm_num) (bernoulliPartWeight_nonneg μ a k true)),
      ← ENNReal.ofReal_add
        (add_nonneg (bernoulliPartWeight_nonneg μ a k false)
          (mul_nonneg (by norm_num) (bernoulliPartWeight_nonneg μ a k true)))
        (mul_nonneg (by norm_num) (bernoulliPartWeight_nonneg μ a (k - 1) true)),
      bernoulliPartWeight_marginal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  simp_rw [hcombine]
  have hae1 : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * 1) := by simpa using hae
  conv_rhs => rw [measure_eq_sum_dirac_of_ae_mem_range_lattice one_ne_zero hae1]
  rw [lintegral_sum_measure]
  exact tsum_congr fun k ↦ by
    rw [lintegral_smul_measure, lintegral_dirac' _ hf, mul_one, smul_eq_mul]

private lemma map_fst_bernoulliPartJoint_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    (bernoulliPartJoint μ a).map Prod.fst ≤ (2 : ℝ≥0∞) • μ := by
  refine Measure.le_iff.2 fun E hE ↦ ?_
  rw [Measure.map_apply measurable_fst hE, bernoulliPartJoint_def,
    Measure.sum_apply _ (measurable_fst hE), tsum_prod']
  have hae1 : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * 1) := by simpa using hae
  conv_rhs => rw [measure_eq_sum_dirac_of_ae_mem_range_lattice one_ne_zero hae1]
  rw [smul_apply, smul_eq_mul, Measure.sum_apply _ hE, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun k ↦ ?_
  rw [tsum_bool]
  simp only [smul_apply, smul_eq_mul, mul_one,
    Measure.dirac_apply' _ (measurable_fst hE), Measure.dirac_apply' _ hE]
  by_cases hk : a + (k : ℝ) ∈ E
  · simp only [Set.mem_preimage, hk, Set.indicator_of_mem, Pi.one_apply, mul_one]
    have hwf : ENNReal.ofReal (bernoulliPartWeight μ a k false) ≤ μ {a + (k : ℝ)} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {a + (k : ℝ)})]
      exact ENNReal.ofReal_le_ofReal (bernoulliPartWeight_le_measureReal μ a k false)
    have hwt : ENNReal.ofReal (bernoulliPartWeight μ a k true) ≤ μ {a + (k : ℝ)} := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ {a + (k : ℝ)})]
      exact ENNReal.ofReal_le_ofReal (bernoulliPartWeight_le_measureReal μ a k true)
    calc ENNReal.ofReal (bernoulliPartWeight μ a k false) +
            ENNReal.ofReal (bernoulliPartWeight μ a k true)
        ≤ μ {a + (k : ℝ)} + μ {a + (k : ℝ)} := add_le_add hwf hwt
      _ = 2 * μ {a + (k : ℝ)} := (two_mul _).symm
  · simp [Set.mem_preimage, hk]

/-- Square-integrability of `V` under `bernoulliPartJoint μ a` inherited from `MemLp id 2 μ`. -/
theorem memLp_two_fst_bernoulliPartJoint {μ : Measure ℝ} [IsProbabilityMeasure μ] {a : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) (h2 : MemLp id 2 μ) :
    MemLp Prod.fst 2 (bernoulliPartJoint μ a) :=
  (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).1
    ((h2.smul_measure ENNReal.ofNat_ne_top).mono_measure (map_fst_bernoulliPartJoint_le hae))

/-- Square-integrability of `V` conditioned on `{W = false}`. -/
theorem memLp_two_fst_bernoulliPartJoint_cond_false {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) (h2 : MemLp id 2 μ) :
    MemLp Prod.fst 2 ((bernoulliPartJoint μ a)[|{p | p.2 = false}]) :=
  memLp_cond (memLp_two_fst_bernoulliPartJoint hae h2)

/-- Square-integrability of `V` conditioned on `{W = true}`. -/
theorem memLp_two_fst_bernoulliPartJoint_cond_true {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a : ℝ} (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) (h2 : MemLp id 2 μ) :
    MemLp Prod.fst 2 ((bernoulliPartJoint μ a)[|{p | p.2 = true}]) :=
  memLp_cond (memLp_two_fst_bernoulliPartJoint hae h2)

end SingleStep

/-! ### Section 2: Counterexample to `(qpositive)` and Block-Sum Repair -/

section CounterexampleAndBlockPositivity

/-- Uniform probability distribution on `{0, 2, 5} ⊂ ℤ`: maximal lattice span `1`, yet no two
consecutive integers carry positive mass. -/
noncomputable def unifZeroTwoFive : Measure ℝ :=
  (3⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (3⁻¹ : ℝ≥0∞) • Measure.dirac 2 +
    (3⁻¹ : ℝ≥0∞) • Measure.dirac 5

lemma unifZeroTwoFive_def :
    unifZeroTwoFive =
      (3⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (3⁻¹ : ℝ≥0∞) • Measure.dirac 2 +
        (3⁻¹ : ℝ≥0∞) • Measure.dirac 5 := by
  rfl

/-- `unifZeroTwoFive` is a probability measure. -/
theorem isProbabilityMeasure_unifZeroTwoFive : IsProbabilityMeasure unifZeroTwoFive := ⟨by
  simp only [unifZeroTwoFive, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  have h3 : (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3 * 3⁻¹ := by ring
  rw [h3, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top]⟩

/-- `unifZeroTwoFive` has finite second moment. -/
theorem memLp_id_two_unifZeroTwoFive : MemLp id 2 unifZeroTwoFive := by
  have hprob : IsProbabilityMeasure unifZeroTwoFive := isProbabilityMeasure_unifZeroTwoFive
  refine memLp_of_bounded (a := 0) (b := 5) ?_ aestronglyMeasurable_id 2
  rw [ae_iff]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := by norm_num
  have h2 : (2 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := by norm_num
  have h5 : (5 : ℝ) ∈ Set.Icc (0 : ℝ) 5 := by norm_num
  change unifZeroTwoFive (Set.Icc (0 : ℝ) 5)ᶜ = 0
  simp [unifZeroTwoFive, h0, h2, h5]

/-- `unifZeroTwoFive` is supported on `0 + ℤ`. -/
theorem ae_mem_int_unifZeroTwoFive :
    ∀ᵐ x ∂unifZeroTwoFive, x ∈ Set.range (fun k : ℤ ↦ (0 : ℝ) + (k : ℝ)) := by
  set S : Set ℝ := Set.range (fun k : ℤ ↦ (0 : ℝ) + (k : ℝ))
  have hS : MeasurableSet Sᶜ := (Set.countable_range _).measurableSet.compl
  have h0 : (0 : ℝ) ∉ Sᶜ := Set.notMem_compl_iff.2 ⟨0, by norm_num⟩
  have h2 : (2 : ℝ) ∉ Sᶜ := Set.notMem_compl_iff.2 ⟨2, by norm_num⟩
  have h5 : (5 : ℝ) ∉ Sᶜ := Set.notMem_compl_iff.2 ⟨5, by norm_num⟩
  rw [ae_iff]
  change unifZeroTwoFive Sᶜ = 0
  simp only [unifZeroTwoFive, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS,
    Set.indicator_of_notMem h0, Set.indicator_of_notMem h2, Set.indicator_of_notMem h5,
    mul_zero, add_zero]

/-- `unifZeroTwoFive` has maximal lattice span `1` (since `gcd(2 - 0, 5 - 0) = 1`). -/
theorem hasMaximalLatticeSpan_unifZeroTwoFive : HasMaximalLatticeSpan unifZeroTwoFive 1 := by
  rw [hasMaximalLatticeSpan_iff]
  refine ⟨hasLatticeSpan_iff.2 ⟨zero_lt_one, 0, by simpa using ae_mem_int_unifZeroTwoFive⟩,
    fun h' hh' ↦ ?_⟩
  obtain ⟨hh'_pos, a, hae⟩ := hasLatticeSpan_iff.1 hh'
  have hmem_of_ne {x : ℝ} (hx : unifZeroTwoFive {x} ≠ 0) :
      x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h') := by
    by_contra hnot
    exact hx (measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hae))
  have h3ne : (3⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
  obtain ⟨k₀, hk₀⟩ := hmem_of_ne (x := 0) (by simp [unifZeroTwoFive, h3ne])
  obtain ⟨k₂, hk₂⟩ := hmem_of_ne (x := 2) (by simp [unifZeroTwoFive, h3ne])
  obtain ⟨k₅, hk₅⟩ := hmem_of_ne (x := 5) (by simp [unifZeroTwoFive, h3ne])
  set m : ℤ := (k₅ - k₀) - 2 * (k₂ - k₀)
  have hm_eq : (m : ℝ) * h' = 1 := by simp only [m]; push_cast; linarith
  have hm_pos : (0 : ℤ) < m := by
    exact_mod_cast pos_of_mul_pos_left (hm_eq ▸ zero_lt_one) hh'_pos.le
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
  nlinarith

/-- Counterexample to `(qpositive)`: `bernoulliPartParam unifZeroTwoFive 0 = 0` despite maximal
lattice span `1`. -/
theorem bernoulliPartParam_unifZeroTwoFive_eq_zero :
    bernoulliPartParam unifZeroTwoFive 0 = 0 := by
  rw [bernoulliPartParam_def]
  have hzero_atom (j : ℤ) (hj0 : j ≠ 0) (hj2 : j ≠ 2) (hj5 : j ≠ 5) :
      unifZeroTwoFive.real {(0 : ℝ) + (j : ℝ)} = 0 := by
    have h0 : (0 : ℝ) ≠ (j : ℝ) := by exact_mod_cast hj0.symm
    have h2 : (2 : ℝ) ≠ (j : ℝ) := by exact_mod_cast hj2.symm
    have h5 : (5 : ℝ) ≠ (j : ℝ) := by exact_mod_cast hj5.symm
    simp [Measure.real, unifZeroTwoFive, h0, h2, h5]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases hk : k = 0 ∨ k = 2 ∨ k = 5
  · rw [hzero_atom (k + 1) (by omega) (by omega) (by omega), min_eq_right measureReal_nonneg]
  · push Not at hk
    rw [hzero_atom k hk.1 hk.2.1 hk.2.2, min_eq_left measureReal_nonneg]

/-- **Repaired block positivity**: for an i.i.d. sequence on `a + ℤ` with maximal span `1`, some
finite partial sum `∑_{i < m} X_i` (`m ≥ 1`) has strictly positive Bernoulli part parameter. -/
theorem exists_block_bernoulliPartParam_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {a : ℝ} (hsupp : ∀ᵐ ω ∂P, X 0 ω ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)))
    (hm : HasMaximalLatticeSpan (P.map (X 0)) 1) :
    ∃ m ≥ 1, 0 < bernoulliPartParam (P.map (fun ω ↦ ∑ i ∈ Finset.range m, X i ω))
      ((m : ℝ) * a) := by
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hae_map : ∀ᵐ x ∂(P.map (X 0)), x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)) :=
    (ae_map_iff hX0_aem (Set.countable_range _).measurableSet).2 hsupp
  obtain ⟨m, hm_ge, K, hK1, hK2⟩ :=
    exists_iid_sum_adjacent_pos_of_hasMaximalLatticeSpan_one hae_map hm hindep hident rfl
  have hSm_aem : AEMeasurable (fun ω ↦ ∑ i ∈ Finset.range m, X i ω) P :=
    Finset.aemeasurable_fun_sum (Finset.range m) fun i _ ↦ (hident i).aemeasurable_fst
  have hSm_prob : IsProbabilityMeasure (P.map (fun ω ↦ ∑ i ∈ Finset.range m, X i ω)) :=
    isProb_map hSm_aem
  refine ⟨m, hm_ge, bernoulliPartParam_pos_iff.2 ⟨K, ?_, ?_⟩⟩
  · rwa [Measure.real, Measure.map_apply_of_aemeasurable hSm_aem (measurableSet_singleton _)]
  · rw [show (m : ℝ) * a + ((K + 1 : ℤ) : ℝ) = (m : ℝ) * a + ((K : ℝ) + 1) by push_cast; ring,
      Measure.real, Measure.map_apply_of_aemeasurable hSm_aem (measurableSet_singleton _)]
    exact hK2

end CounterexampleAndBlockPositivity

/-! ### Section 3: Block-Grouped Composition, Lemma `Sndecomp`, and Conditioning API -/

section BlockDecompositionAndSndecomp

private def compFn (p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ) : ℝ × Bool :=
  (p.1.1.1 + p.1.2.1 + if p.1.1.2 && p.1.2.2 then p.2 else 0, p.1.1.2 || p.1.2.2)

private lemma measurable_compFn_and :
    Measurable (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ p.1.1.2 && p.1.2.2) := by
  have hpair : Measurable (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ (p.1.1.2, p.1.2.2)) :=
    (measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact (measurable_of_countable (f := fun q : Bool × Bool ↦ q.1 && q.2)).comp hpair

private lemma measurable_compFn : Measurable compFn := by
  have hfst : Measurable (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ p.1.1.1 + p.1.2.1) :=
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).add
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hpair : Measurable (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ (p.1.1.2, p.1.2.2)) :=
    (measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hor : Measurable (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ p.1.1.2 || p.1.2.2) :=
    (measurable_of_countable (f := fun q : Bool × Bool ↦ q.1 || q.2)).comp hpair
  have hite : Measurable
      (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ if p.1.1.2 && p.1.2.2 then p.2 else 0) :=
    Measurable.ite (measurable_compFn_and (measurableSet_singleton true))
      measurable_snd measurable_const
  exact (hfst.add hite).prodMk hor

private noncomputable def bernoulliPartComp (ν₁ ν₂ : Measure (ℝ × Bool)) : Measure (ℝ × Bool) :=
  ((ν₁.prod ν₂).prod bernHalf).map compFn

private noncomputable def bernoulliPartTrivial (μ : Measure ℝ) : Measure (ℝ × Bool) :=
  μ.map fun x ↦ (x, false)

private noncomputable def bernoulliPartPow (ν : Measure (ℝ × Bool)) : ℕ → Measure (ℝ × Bool)
  | 0 => bernoulliPartTrivial (Measure.dirac 0)
  | r + 1 => bernoulliPartComp (bernoulliPartPow ν r) ν

private instance instIsProbabilityMeasureBernoulliPartTrivial (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (bernoulliPartTrivial μ) :=
  isProb_map (by fun_prop)

private instance instIsProbabilityMeasureBernoulliPartComp (ν₁ ν₂ : Measure (ℝ × Bool))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    IsProbabilityMeasure (bernoulliPartComp ν₁ ν₂) :=
  isProb_map measurable_compFn.aemeasurable

private instance instIsProbabilityMeasureBernoulliPartPow (ν : Measure (ℝ × Bool))
    [IsProbabilityMeasure ν] : ∀ r : ℕ, IsProbabilityMeasure (bernoulliPartPow ν r)
  | 0 => instIsProbabilityMeasureBernoulliPartTrivial (Measure.dirac 0)
  | r + 1 => by
      have hprob := instIsProbabilityMeasureBernoulliPartPow ν r
      exact instIsProbabilityMeasureBernoulliPartComp _ _

private lemma bernoulliPartTrivial_ae_fst_mem_lattice {μ : Measure ℝ} {a : ℝ}
    (hμ : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    ∀ᵐ p ∂(bernoulliPartTrivial μ), p.1 ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)) := by
  rw [bernoulliPartTrivial, ae_map_iff (by fun_prop)
    (measurable_fst (Set.countable_range _).measurableSet)]
  exact hμ

private lemma bernoulliPartComp_ae_fst_mem_lattice {ν₁ ν₂ : Measure (ℝ × Bool)} {a₁ a₂ : ℝ}
    (h₁ : ∀ᵐ p ∂ν₁, p.1 ∈ Set.range (fun k : ℤ ↦ a₁ + (k : ℝ)))
    (h₂ : ∀ᵐ p ∂ν₂, p.1 ∈ Set.range (fun k : ℤ ↦ a₂ + (k : ℝ))) :
    ∀ᵐ p ∂(bernoulliPartComp ν₁ ν₂), p.1 ∈ Set.range (fun k : ℤ ↦ (a₁ + a₂) + (k : ℝ)) := by
  rw [bernoulliPartComp, ae_map_iff measurable_compFn.aemeasurable
    (measurable_fst (Set.countable_range _).measurableSet)]
  have h1' : ∀ᵐ p ∂((ν₁.prod ν₂).prod bernHalf),
      p.1.1.1 ∈ Set.range (fun k : ℤ ↦ a₁ + (k : ℝ)) :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.comp
      Measure.quasiMeasurePreserving_fst) h₁
  have h2' : ∀ᵐ p ∂((ν₁.prod ν₂).prod bernHalf),
      p.1.2.1 ∈ Set.range (fun k : ℤ ↦ a₂ + (k : ℝ)) :=
    QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.comp
      Measure.quasiMeasurePreserving_fst) h₂
  have hb' : ∀ᵐ p ∂((ν₁.prod ν₂).prod bernHalf),
      p.2 ∈ Set.range (fun k : ℤ ↦ (k : ℝ)) :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd ae_mem_int_bernHalf
  filter_upwards [h1', h2', hb'] with p ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ⟨kb, hkb⟩
  by_cases hcond : p.1.1.2 && p.1.2.2
  · exact ⟨k₁ + k₂ + kb, by simp [compFn, hcond, ← hk₁, ← hk₂, ← hkb]; ring⟩
  · exact ⟨k₁ + k₂, by simp [compFn, hcond, ← hk₁, ← hk₂]; ring⟩

private lemma bernoulliPartPow_ae_fst_mem_lattice {ν : Measure (ℝ × Bool)} {a : ℝ}
    (hν : ∀ᵐ p ∂ν, p.1 ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ))) :
    ∀ r : ℕ, ∀ᵐ p ∂(bernoulliPartPow ν r),
      p.1 ∈ Set.range (fun k : ℤ ↦ (r : ℝ) * a + (k : ℝ))
  | 0 => by
      rw [bernoulliPartPow, Nat.cast_zero, zero_mul]
      refine bernoulliPartTrivial_ae_fst_mem_lattice ?_
      rw [ae_dirac_eq]; exact ⟨0, by simp⟩
  | r + 1 => by
      filter_upwards [bernoulliPartComp_ae_fst_mem_lattice
        (bernoulliPartPow_ae_fst_mem_lattice hν r) hν] with p ⟨k, hk⟩
      exact ⟨k, by rw [← hk]; push_cast; ring⟩

private lemma bernoulliPartTrivial_snd_false (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (bernoulliPartTrivial μ) {p | p.2 = false} = 1 := by
  rw [bernoulliPartTrivial, Measure.map_apply (by fun_prop) (measurableSet_snd_eq false)]; simp

private lemma bernoulliPartComp_snd_false (ν₁ ν₂ : Measure (ℝ × Bool)) [IsProbabilityMeasure ν₂] :
    (bernoulliPartComp ν₁ ν₂) {p | p.2 = false} =
      ν₁ {p | p.2 = false} * ν₂ {p | p.2 = false} := by
  rw [bernoulliPartComp, Measure.map_apply measurable_compFn (measurableSet_snd_eq false)]
  have hpre : compFn ⁻¹' {p : ℝ × Bool | p.2 = false} =
      ({p : ℝ × Bool | p.2 = false} ×ˢ {p : ℝ × Bool | p.2 = false}) ×ˢ Set.univ := by
    ext ⟨⟨⟨_, w₁⟩, ⟨_, w₂⟩⟩, _⟩; cases w₁ <;> cases w₂ <;> simp [compFn]
  rw [hpre, Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]

private lemma bernoulliPartPow_snd_false (ν : Measure (ℝ × Bool)) [IsProbabilityMeasure ν] :
    ∀ r : ℕ, (bernoulliPartPow ν r) {p | p.2 = false} = (ν {p | p.2 = false}) ^ r
  | 0 => by simp only [bernoulliPartPow, pow_zero]; exact bernoulliPartTrivial_snd_false _
  | r + 1 => by
      rw [bernoulliPartPow, bernoulliPartComp_snd_false, bernoulliPartPow_snd_false ν r, pow_succ]

private lemma bernoulliPartTrivial_map_add_bern (μ : Measure ℝ) :
    ((bernoulliPartTrivial μ).prod bernHalf).map
      (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = μ := by
  rw [bernoulliPartTrivial, ← Measure.map_id (μ := bernHalf),
    Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_map measurable_addBern (by fun_prop)]
  have hcomp : ((fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0) ∘
      Prod.map (fun x : ℝ ↦ (x, false)) id) = Prod.fst := by ext ⟨x, b⟩; simp
  rw [hcomp, Measure.map_fst_prod, measure_univ, one_smul]

private lemma bernoulliPartComp_map_add_bern (ν₁ ν₂ : Measure (ℝ × Bool))
    [IsProbabilityMeasure ν₂] :
    ((bernoulliPartComp ν₁ ν₂).prod bernHalf).map
      (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) =
    ((ν₁.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0)) ∗
      ((ν₂.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0)) := by
  refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
  have hlhs : ∫⁻ z, f z ∂(((bernoulliPartComp ν₁ ν₂).prod bernHalf).map
      (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0)) =
      ∫⁻ x₁, ∫⁻ x₂, ∫⁻ b, ∫⁻ b',
        f (x₁.1 + x₂.1 + (if x₁.2 && x₂.2 then b else 0) +
          if x₁.2 || x₂.2 then b' else 0) ∂bernHalf ∂bernHalf ∂ν₂ ∂ν₁ := by
    rw [lintegral_map_addBern hf]
    have hm1 : Measurable (fun u : ℝ × Bool ↦
        ∫⁻ b', f (u.1 + if u.2 then b' else 0) ∂bernHalf) :=
      Measurable.lintegral_prod_right' (hf.comp measurable_addBern)
    rw [bernoulliPartComp, lintegral_map hm1 measurable_compFn,
      lintegral_prod (fun q : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦
        ∫⁻ b', f ((compFn q).1 + if (compFn q).2 then b' else 0) ∂bernHalf)
        (hm1.comp measurable_compFn).aemeasurable,
      lintegral_prod (fun r : (ℝ × Bool) × (ℝ × Bool) ↦
        ∫⁻ b, ∫⁻ b', f ((compFn (r, b)).1 + if (compFn (r, b)).2 then b' else 0) ∂bernHalf
          ∂bernHalf)
        (Measurable.lintegral_prod_right' (hm1.comp measurable_compFn)).aemeasurable]
    rfl
  have hrhs : ∫⁻ z, f z ∂(((ν₁.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0)) ∗
      ((ν₂.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0))) =
      ∫⁻ x₁, ∫⁻ x₂, ∫⁻ b₁, ∫⁻ b₂,
        f ((x₁.1 + if x₁.2 then b₁ else 0) + (x₂.1 + if x₂.2 then b₂ else 0))
          ∂bernHalf ∂bernHalf ∂ν₂ ∂ν₁ := by
    rw [Measure.lintegral_conv hf]
    have hinner (x : ℝ) :
        ∫⁻ y, f (x + y) ∂((ν₂.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0)) =
        ∫⁻ x₂, ∫⁻ b₂, f (x + (x₂.1 + if x₂.2 then b₂ else 0)) ∂bernHalf ∂ν₂ :=
      lintegral_map_addBern (hf.comp (measurable_const.add measurable_id))
    simp_rw [hinner]
    have hm_inner : Measurable (fun p : ℝ × (ℝ × Bool) ↦
        ∫⁻ b₂, f (p.1 + (p.2.1 + if p.2.2 then b₂ else 0)) ∂bernHalf) :=
      Measurable.lintegral_prod_right' (f := fun p : (ℝ × (ℝ × Bool)) × ℝ ↦
        f (p.1.1 + (p.1.2.1 + if p.1.2.2 then p.2 else 0)))
        (hf.comp ((measurable_fst.comp measurable_fst).add
          (measurable_addBern.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))))
    have houter_meas : Measurable (fun x : ℝ ↦
        ∫⁻ x₂, ∫⁻ b₂, f (x + (x₂.1 + if x₂.2 then b₂ else 0)) ∂bernHalf ∂ν₂) :=
      Measurable.lintegral_prod_right' hm_inner
    rw [lintegral_map_addBern (ν := ν₁) houter_meas]
    refine lintegral_congr fun x₁ ↦ ?_
    have hm_swap : Measurable (Function.uncurry fun (b : ℝ) (x₂ : ℝ × Bool) ↦
        ∫⁻ b₂, f ((x₁.1 + if x₁.2 then b else 0) + (x₂.1 + if x₂.2 then b₂ else 0)) ∂bernHalf) := by
      refine Measurable.lintegral_prod_right' (f := fun p : (ℝ × (ℝ × Bool)) × ℝ ↦
        f ((x₁.1 + if x₁.2 then p.1.1 else 0) + (p.1.2.1 + if p.1.2.2 then p.2 else 0))) ?_
      exact hf.comp ((measurable_addBern.comp
        (measurable_const.prodMk (measurable_fst.comp measurable_fst))).add
        (measurable_addBern.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    exact lintegral_lintegral_swap hm_swap.aemeasurable
  rw [hlhs, hrhs]
  refine lintegral_congr fun ⟨v₁, w₁⟩ ↦ lintegral_congr fun ⟨v₂, w₂⟩ ↦ ?_
  cases w₁ <;> cases w₂
  · simp [add_zero]
  · simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, add_zero,
      lintegral_const, measure_univ, mul_one, add_assoc]
  · simp only [Bool.and_false, Bool.true_or, Bool.false_eq_true, ↓reduceIte, add_zero,
      lintegral_const, measure_univ, mul_one]
    exact lintegral_congr fun b ↦ congrArg f (by ring)
  · simp only [Bool.and_self, Bool.or_self, ↓reduceIte]
    exact lintegral_congr fun b₁ ↦ lintegral_congr fun b₂ ↦ congrArg f (by ring)

private lemma bernoulliPartPow_map_add_bern {ν : Measure (ℝ × Bool)} [IsProbabilityMeasure ν]
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hstep : (ν.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = μ) :
    ∀ r : ℕ, ((bernoulliPartPow ν r).prod bernHalf).map
      (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = convPow μ r
  | 0 => by simp only [bernoulliPartPow, convPow]; exact bernoulliPartTrivial_map_add_bern _
  | r + 1 => by
      rw [bernoulliPartPow, bernoulliPartComp_map_add_bern,
        bernoulliPartPow_map_add_bern hstep r, hstep, convPow]

private lemma memLp_two_fst_bernoulliPartTrivial {μ : Measure ℝ} (h2 : MemLp id 2 μ) :
    MemLp Prod.fst 2 (bernoulliPartTrivial μ) :=
  (memLp_map_measure_iff measurable_fst.aestronglyMeasurable (by fun_prop)).2 h2

private lemma memLp_two_fst_bernoulliPartComp {ν₁ ν₂ : Measure (ℝ × Bool)}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : MemLp Prod.fst 2 ν₁) (h₂ : MemLp Prod.fst 2 ν₂) :
    MemLp Prod.fst 2 (bernoulliPartComp ν₁ ν₂) := by
  rw [bernoulliPartComp, memLp_map_measure_iff measurable_fst.aestronglyMeasurable
    measurable_compFn.aemeasurable]
  have h1' : MemLp (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ p.1.1.1) 2
      ((ν₁.prod ν₂).prod bernHalf) := (h₁.comp_fst ν₂).comp_fst bernHalf
  have h2' : MemLp (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦ p.1.2.1) 2
      ((ν₁.prod ν₂).prod bernHalf) := (h₂.comp_snd ν₁).comp_fst bernHalf
  have hb' : MemLp (fun p : ((ℝ × Bool) × (ℝ × Bool)) × ℝ ↦
      if p.1.1.2 && p.1.2.2 then p.2 else 0) 2 ((ν₁.prod ν₂).prod bernHalf) := by
    refine (memLp_id_two_bernHalf.comp_snd (ν₁.prod ν₂)).mono
      (Measurable.ite (measurable_compFn_and (measurableSet_singleton true))
        measurable_snd measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hc : p.1.1.2 && p.1.2.2 <;> simp [hc]
  exact (h1'.add h2').add hb'

private lemma memLp_two_fst_bernoulliPartPow {ν : Measure (ℝ × Bool)} [IsProbabilityMeasure ν]
    (h2 : MemLp Prod.fst 2 ν) : ∀ r : ℕ, MemLp Prod.fst 2 (bernoulliPartPow ν r)
  | 0 => memLp_two_fst_bernoulliPartTrivial
      (memLp_of_bounded (a := 0) (b := 0) (by simp) aestronglyMeasurable_id 2)
  | r + 1 => memLp_two_fst_bernoulliPartComp (memLp_two_fst_bernoulliPartPow h2 r) h2

private lemma cond_false_map_fst_bernoulliPartTrivial (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ((bernoulliPartTrivial μ)[|{p | p.2 = false}]).map Prod.fst = μ := by
  have hcond : (bernoulliPartTrivial μ)[|{p | p.2 = false}] = bernoulliPartTrivial μ := by
    rw [ProbabilityTheory.cond, bernoulliPartTrivial_snd_false, inv_one, one_smul]
    refine Measure.restrict_eq_self_of_ae_mem ?_
    rw [bernoulliPartTrivial, ae_map_iff (p := (· ∈ {p : ℝ × Bool | p.2 = false}))
      (by fun_prop) (measurableSet_snd_eq false)]
    exact Filter.Eventually.of_forall fun _ ↦ rfl
  rw [hcond, bernoulliPartTrivial, Measure.map_map measurable_fst (by fun_prop)]
  simp [Function.comp_def]

private lemma cond_false_map_fst_bernoulliPartComp (ν₁ ν₂ : Measure (ℝ × Bool))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((bernoulliPartComp ν₁ ν₂)[|{p | p.2 = false}]).map Prod.fst =
      ((ν₁[|{p | p.2 = false}]).map Prod.fst) ∗ ((ν₂[|{p | p.2 = false}]).map Prod.fst) := by
  set Ef : Set (ℝ × Bool) := {p | p.2 = false}
  have hEf : MeasurableSet Ef := measurableSet_snd_eq false
  by_cases h1 : ν₁ Ef = 0
  · rw [cond_eq_zero_of_meas_eq_zero (by rw [bernoulliPartComp_snd_false, h1, zero_mul]),
      cond_eq_zero_of_meas_eq_zero h1]; simp
  by_cases h2 : ν₂ Ef = 0
  · rw [cond_eq_zero_of_meas_eq_zero (by rw [bernoulliPartComp_snd_false, h2, mul_zero]),
      cond_eq_zero_of_meas_eq_zero h2]; simp
  have h1_prob : IsProbabilityMeasure (ν₁[|Ef]) := cond_isProbabilityMeasure h1
  have h2_prob : IsProbabilityMeasure (ν₂[|Ef]) := cond_isProbabilityMeasure h2
  refine Measure.ext fun S hS ↦ ?_
  rw [Measure.map_apply measurable_fst hS, cond_apply hEf, bernoulliPartComp_snd_false,
    bernoulliPartComp, Measure.map_apply measurable_compFn (hEf.inter (measurable_fst hS))]
  have hpre : compFn ⁻¹' (Ef ∩ Prod.fst ⁻¹' S) =
      ((Ef ×ˢ Ef) ∩ {q : (ℝ × Bool) × (ℝ × Bool) | q.1.1 + q.2.1 ∈ S}) ×ˢ Set.univ := by
    ext ⟨⟨⟨v₁, w₁⟩, ⟨v₂, w₂⟩⟩, b⟩; cases w₁ <;> cases w₂ <;> simp [compFn, Ef]
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]
  have hrestr : (ν₁.prod ν₂)
      ((Ef ×ˢ Ef) ∩ {q : (ℝ × Bool) × (ℝ × Bool) | q.1.1 + q.2.1 ∈ S}) =
      ((ν₁.restrict Ef).prod (ν₂.restrict Ef))
        {q : (ℝ × Bool) × (ℝ × Bool) | q.1.1 + q.2.1 ∈ S} := by
    rw [Measure.prod_restrict, Measure.restrict_apply' (hEf.prod hEf), Set.inter_comm]
  rw [hrestr, ENNReal.mul_inv (Or.inl h1) (Or.inl (measure_ne_top ν₁ Ef))]
  have hrhs_eq :
      (((ν₁[|Ef]).map Prod.fst) ∗ ((ν₂[|Ef]).map Prod.fst)) S =
      ((ν₁[|Ef]).prod (ν₂[|Ef])) {q : (ℝ × Bool) × (ℝ × Bool) | q.1.1 + q.2.1 ∈ S} := by
    have hpm : Measurable (Prod.map (Prod.fst : ℝ × Bool → ℝ) (Prod.fst : ℝ × Bool → ℝ)) :=
      measurable_fst.prodMap measurable_fst
    rw [Measure.conv, Measure.map_prod_map _ _ measurable_fst measurable_fst,
      Measure.map_map measurable_add hpm, Measure.map_apply (measurable_add.comp hpm) hS]
    rfl
  rw [hrhs_eq, ProbabilityTheory.cond, ProbabilityTheory.cond, Measure.prod_smul_left,
    Measure.prod_smul_right, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]

private lemma cond_false_map_fst_bernoulliPartPow (ν : Measure (ℝ × Bool))
    [IsProbabilityMeasure ν] :
    ∀ r : ℕ, ((bernoulliPartPow ν r)[|{p | p.2 = false}]).map Prod.fst =
      convPow ((ν[|{p | p.2 = false}]).map Prod.fst) r
  | 0 => by simp only [bernoulliPartPow, convPow]; exact cond_false_map_fst_bernoulliPartTrivial _
  | r + 1 => by
      rw [bernoulliPartPow, cond_false_map_fst_bernoulliPartComp,
        cond_false_map_fst_bernoulliPartPow ν r, convPow]

/-- Conditioning `ν.prod Bern(1/2)` on `{W = true}` and pushing forward by `V + W * B` yields the
convolution of the conditioned law of `V` with `Bern(1/2)`. -/
theorem cond_prod_snd_true_map_add_bern {ν : Measure (ℝ × Bool)} [IsProbabilityMeasure ν] :
    ((ν.prod ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1))[|{p | p.1.2 = true}]).map
      (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) =
    ((ν[|{p | p.2 = true}]).map Prod.fst) ∗
      ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1) := by
  change ((ν.prod bernHalf)[|{p | p.1.2 = true}]).map
      (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) =
    ((ν[|{p | p.2 = true}]).map Prod.fst) ∗ bernHalf
  have hset : {p : (ℝ × Bool) × ℝ | p.1.2 = true} = {p : ℝ × Bool | p.2 = true} ×ˢ Set.univ := by
    ext ⟨⟨_, w⟩, _⟩; simp
  rw [hset, cond_prod_univ]
  have hae : (fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0) =ᵐ[
      (ν[|{p | p.2 = true}]).prod bernHalf] (fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + p.2) := by
    filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (ae_cond_mem (measurableSet_snd_eq true))] with p hp
    simp [hp]
  rw [Measure.map_congr hae]
  conv_rhs =>
    rw [Measure.conv, ← Measure.map_id (μ := bernHalf),
      Measure.map_prod_map _ _ measurable_fst measurable_id,
      Measure.map_map measurable_add (measurable_fst.prodMap measurable_id)]
  rfl

/-- Variance splitting on `{W = true}`: `Var[V + W * B | W = true] = Var[V | W = true] + 1/4`. -/
theorem variance_cond_prod_snd_true_eq_add_quarter {ν : Measure (ℝ × Bool)}
    [IsProbabilityMeasure ν] (h2 : MemLp Prod.fst 2 ν)
    (hq : 0 < ν.real {p | p.2 = true}) :
    Var[fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0;
      (ν.prod ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac 1))[|{p | p.1.2 = true}]] =
    Var[id; (ν[|{p | p.2 = true}]).map Prod.fst] + 4⁻¹ := by
  have hne : ν {p | p.2 = true} ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hq
  have hcond_prob : IsProbabilityMeasure (ν[|{p | p.2 = true}]) := cond_isProbabilityMeasure hne
  have hmap_prob : IsProbabilityMeasure ((ν[|{p | p.2 = true}]).map Prod.fst) :=
    isProb_map measurable_fst.aemeasurable
  have h2_cond : MemLp id 2 ((ν[|{p | p.2 = true}]).map Prod.fst) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).2 (memLp_cond h2)
  rw [← variance_id_map measurable_addBern.aemeasurable, cond_prod_snd_true_map_add_bern]
  change Var[id; ((ν[|{p | p.2 = true}]).map Prod.fst) ∗ bernHalf] = _
  rw [variance_id_conv h2_cond memLp_id_two_bernHalf, variance_id_bernHalf]

/-- If `V` takes values in `b + ℤ` a.e. under `ν`, then the conditioned law of `V` given
`{W = true}` has lattice span `1`. -/
theorem hasLatticeSpan_cond_snd_true_map_fst {ν : Measure (ℝ × Bool)} {b : ℝ}
    (hsupp : ∀ᵐ p ∂ν, p.1 ∈ Set.range (fun k : ℤ ↦ b + (k : ℝ))) :
    HasLatticeSpan ((ν[|{p | p.2 = true}]).map Prod.fst) 1 := by
  refine hasLatticeSpan_iff.2 ⟨zero_lt_one, b, ?_⟩
  rw [ae_map_iff (p := (· ∈ Set.range fun k : ℤ ↦ b + (k : ℝ) * 1))
    measurable_fst.aemeasurable (Set.countable_range _).measurableSet]
  filter_upwards [cond_absolutelyContinuous.ae_le hsupp] with p ⟨k, hk⟩
  exact ⟨k, by simpa [mul_one] using hk⟩

private lemma tendsto_sndecomp_var_ratio {m : ℕ} (hm_pos : 0 < m)
    {c c₁ v₁ σ2 : ℝ} (hc_pos : 0 < c) (hc_lt1 : c < 1) (hσ_pos : 0 < σ2) :
    Tendsto (fun n : ℕ ↦
      (1 - c ^ (n / m) *
        (((n / m : ℕ) : ℝ) * v₁ + ((n % m : ℕ) : ℝ) * σ2 +
          (((n / m : ℕ) : ℝ) * c₁) ^ 2) / ((n : ℝ) * σ2)) / (1 - c ^ (n / m)) -
      (-(c ^ (n / m) * (((n / m : ℕ) : ℝ) * c₁)) / (1 - c ^ (n / m))) ^ 2 /
        ((n : ℝ) * σ2)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm_pos).2 hn⟩
  have hpow : Tendsto (fun n : ℕ ↦ c ^ (n / m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt1).comp hdiv
  have hq : Tendsto (fun n : ℕ ↦ 1 - c ^ (n / m)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hpow
  have hrc : Tendsto (fun n : ℕ ↦ c ^ (n / m) * ((n / m : ℕ) : ℝ)) atTop (𝓝 0) :=
    ((tendsto_self_mul_const_pow_of_lt_one hc_pos.le hc_lt1).comp hdiv).congr fun _ ↦ mul_comm _ _
  have hr2c : Tendsto (fun n : ℕ ↦ c ^ (n / m) * ((n / m : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hc_pos.le hc_lt1).comp hdiv).congr
      fun _ ↦ mul_comm _ _
  have hmodc : Tendsto (fun n : ℕ ↦ c ^ (n / m) * ((n % m : ℕ) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (g := fun n : ℕ ↦ c ^ (n / m) * (m : ℝ))
      (fun n ↦ mul_nonneg (pow_nonneg hc_pos.le _) (Nat.cast_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Nat.mod_lt n hm_pos).le) (pow_nonneg hc_pos.le _))
      (by simpa using hpow.mul_const (m : ℝ))
  have hnum : Tendsto (fun n : ℕ ↦ c ^ (n / m) *
      (((n / m : ℕ) : ℝ) * v₁ + ((n % m : ℕ) : ℝ) * σ2 +
        (((n / m : ℕ) : ℝ) * c₁) ^ 2)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n : ℕ ↦ c ^ (n / m) * ((n / m : ℕ) : ℝ) * v₁) atTop (𝓝 0) := by
      simpa using hrc.mul_const v₁
    have t2 : Tendsto (fun n : ℕ ↦ c ^ (n / m) * ((n % m : ℕ) : ℝ) * σ2) atTop (𝓝 0) := by
      simpa using hmodc.mul_const σ2
    have t3 : Tendsto (fun n : ℕ ↦ c ^ (n / m) * ((n / m : ℕ) : ℝ) ^ 2 * c₁ ^ 2) atTop (𝓝 0) := by
      simpa using hr2c.mul_const (c₁ ^ 2)
    have hsum : Tendsto (fun n : ℕ ↦
        c ^ (n / m) * ((n / m : ℕ) : ℝ) * v₁ + c ^ (n / m) * ((n % m : ℕ) : ℝ) * σ2 +
          c ^ (n / m) * ((n / m : ℕ) : ℝ) ^ 2 * c₁ ^ 2) atTop (𝓝 0) := by
      simpa using (t1.add t2).add t3
    exact hsum.congr fun _ ↦ by ring
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) * σ2)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const hσ_pos).inv_tendsto_atTop
  have hM1 : Tendsto (fun n : ℕ ↦
      -(c ^ (n / m) * (((n / m : ℕ) : ℝ) * c₁)) / (1 - c ^ (n / m))) atTop (𝓝 0) := by
    have hn : Tendsto (fun n : ℕ ↦ -(c ^ (n / m) * (((n / m : ℕ) : ℝ) * c₁))) atTop (𝓝 0) :=
      (by simpa using (hrc.mul_const c₁).neg :
        Tendsto (fun n : ℕ ↦ -(c ^ (n / m) * ((n / m : ℕ) : ℝ) * c₁)) atTop (𝓝 0)).congr
        fun _ ↦ by ring
    have hd := hn.div hq one_ne_zero
    rw [zero_div] at hd
    exact hd.congr fun _ ↦ rfl
  have hfrac1 : Tendsto (fun n : ℕ ↦
      c ^ (n / m) * (((n / m : ℕ) : ℝ) * v₁ + ((n % m : ℕ) : ℝ) * σ2 +
        (((n / m : ℕ) : ℝ) * c₁) ^ 2) / ((n : ℝ) * σ2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hnum.mul hinv
  have hpart1 : Tendsto (fun n : ℕ ↦
      (1 - c ^ (n / m) * (((n / m : ℕ) : ℝ) * v₁ + ((n % m : ℕ) : ℝ) * σ2 +
        (((n / m : ℕ) : ℝ) * c₁) ^ 2) / ((n : ℝ) * σ2)) / (1 - c ^ (n / m))) atTop (𝓝 1) := by
    have hd := (tendsto_const_nhds (x := (1 : ℝ)).sub hfrac1).div hq one_ne_zero
    rw [sub_zero, div_one] at hd
    exact hd.congr fun _ ↦ rfl
  have hpart2 : Tendsto (fun n : ℕ ↦
      (-(c ^ (n / m) * (((n / m : ℕ) : ℝ) * c₁)) / (1 - c ^ (n / m))) ^ 2 /
        ((n : ℝ) * σ2)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, zero_pow two_ne_zero, zero_mul] using (hM1.pow 2).mul hinv
  simpa using hpart1.sub hpart2

private lemma sndecomp_cond_var_formula {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {ν_m : Measure (ℝ × Bool)} [IsProbabilityMeasure ν_m] {m n : ℕ}
    (hμ_2 : MemLp id 2 μ) (hμ_mean : ∫ x, x ∂μ = 0) (hσ_pos : 0 < Var[id; μ])
    (hνm_2 : MemLp Prod.fst 2 ν_m)
    (hνm_map : (ν_m.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = convPow μ m)
    (hc_pos : 0 < ν_m.real {p | p.2 = false}) (hc_lt1 : ν_m.real {p | p.2 = false} < 1)
    (hm_pos : 0 < m) (hn : m ≤ n) :
    let νn := bernoulliPartComp (bernoulliPartPow ν_m (n / m))
      (bernoulliPartTrivial (convPow μ (n % m)))
    let c := ν_m.real {p | p.2 = false}
    let ρ_m := (ν_m[|{p | p.2 = false}]).map Prod.fst
    Var[fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0;
        (νn.prod bernHalf)[|{p | p.1.2 = true}]] / ((n : ℝ) * Var[id; μ]) =
      (1 - c ^ (n / m) *
        (((n / m : ℕ) : ℝ) * Var[id; ρ_m] + ((n % m : ℕ) : ℝ) * Var[id; μ] +
          (((n / m : ℕ) : ℝ) * ∫ x, x ∂ρ_m) ^ 2) / ((n : ℝ) * Var[id; μ])) / (1 - c ^ (n / m)) -
      (-(c ^ (n / m) * (((n / m : ℕ) : ℝ) * ∫ x, x ∂ρ_m)) / (1 - c ^ (n / m))) ^ 2 /
        ((n : ℝ) * Var[id; μ]) := by
  intro νn c ρ_m
  have hνm_f_ne : ν_m {p | p.2 = false} ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hc_pos
  have hcond_prob : IsProbabilityMeasure (ν_m[|{p | p.2 = false}]) :=
    cond_isProbabilityMeasure hνm_f_ne
  have hρm_prob : IsProbabilityMeasure ρ_m := isProb_map measurable_fst.aemeasurable
  have hρm_2 : MemLp id 2 ρ_m :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).2 (memLp_cond hνm_2)
  set g : (ℝ × Bool) × ℝ → ℝ := fun p ↦ p.1.1 + if p.1.2 then p.2 else 0
  set Et : Set ((ℝ × Bool) × ℝ) := {p | p.1.2 = true}
  have hEt : MeasurableSet Et := measurableSet_fst_snd_eq true
  have hEt_prod : Et = {p : ℝ × Bool | p.2 = true} ×ˢ Set.univ := by ext ⟨⟨_, w⟩, _⟩; simp [Et]
  have hEf_prod : Etᶜ = {p : ℝ × Bool | p.2 = false} ×ˢ Set.univ := by
    ext ⟨⟨_, w⟩, _⟩; cases w <;> simp [Et]
  have hdiv_ge1 : 1 ≤ n / m := (Nat.le_div_iff_mul_le hm_pos).2 (by simpa using hn)
  have hqn_pos : 0 < 1 - c ^ (n / m) := by
    linarith [pow_lt_one₀ hc_pos.le hc_lt1 (by omega : n / m ≠ 0)]
  have hEf_real : (νn.prod bernHalf).real Etᶜ = c ^ (n / m) := by
    rw [hEf_prod, Measure.real, Measure.prod_prod, measure_univ, mul_one,
      bernoulliPartComp_snd_false, bernoulliPartPow_snd_false, bernoulliPartTrivial_snd_false,
      mul_one, ENNReal.toReal_pow]
    rfl
  have hEt_real : (νn.prod bernHalf).real Et = 1 - c ^ (n / m) := by
    rw [← compl_compl Et, probReal_compl_eq_one_sub hEt.compl, hEf_real]
  have hEt_prob : IsProbabilityMeasure ((νn.prod bernHalf)[|Et]) :=
    cond_isProbabilityMeasure fun h0 ↦ by
      have : 1 - c ^ (n / m) = 0 := by rw [← hEt_real, Measure.real, h0]; simp
      linarith
  have hνn_2 : MemLp Prod.fst 2 νn :=
    memLp_two_fst_bernoulliPartComp (memLp_two_fst_bernoulliPartPow hνm_2 (n / m))
      (memLp_two_fst_bernoulliPartTrivial (memLp_id_two_convPow hμ_2 (n % m)))
  have hmem_g : MemLp g 2 (νn.prod bernHalf) := by
    refine (hνn_2.comp_fst bernHalf).add ((memLp_id_two_bernHalf.comp_snd νn).mono
      (Measurable.ite hEt measurable_snd measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_))
    by_cases hp : p.1.2 <;> simp [hp]
  have hmap_n : (νn.prod bernHalf).map g = convPow μ n := by
    rw [bernoulliPartComp_map_add_bern, bernoulliPartPow_map_add_bern hνm_map (n / m),
      bernoulliPartTrivial_map_add_bern, ← convPow_mul μ m (n / m), ← convPow_add μ,
      show (n / m) * m + n % m = n by rw [mul_comm]; exact Nat.div_add_mod n m]
  have hmap_f : ((νn.prod bernHalf)[|Etᶜ]).map g = convPow ρ_m (n / m) ∗ convPow μ (n % m) := by
    rw [hEf_prod, cond_prod_univ]
    have hae_f : g =ᵐ[(νn[|{p | p.2 = false}]).prod bernHalf]
        (fun p : (ℝ × Bool) × ℝ ↦ p.1.1) := by
      filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
        (ae_cond_mem (measurableSet_snd_eq false))] with p hp
      simp [g, hp]
    rw [Measure.map_congr hae_f,
      show (fun p : (ℝ × Bool) × ℝ ↦ p.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ, one_smul,
      cond_false_map_fst_bernoulliPartComp, cond_false_map_fst_bernoulliPartPow,
      cond_false_map_fst_bernoulliPartTrivial]
  have hmean_all : ∫ p, g p ∂(νn.prod bernHalf) = 0 := by
    have hm1 : ∫ p, g p ∂(νn.prod bernHalf) = ∫ x, x ∂((νn.prod bernHalf).map g) :=
      (integral_map (φ := g) (f := id) measurable_addBern.aemeasurable
        aestronglyMeasurable_id).symm
    rw [hm1, hmap_n, integral_id_convPow hμ_2, hμ_mean, mul_zero]
  have hsq_all : ∫ p, (g p) ^ 2 ∂(νn.prod bernHalf) = (n : ℝ) * Var[id; μ] := by
    have hm2 : ∫ p, (g p) ^ 2 ∂(νn.prod bernHalf) = ∫ x, x ^ 2 ∂((νn.prod bernHalf).map g) :=
      (integral_map (φ := g) (f := fun x : ℝ ↦ x ^ 2) measurable_addBern.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    have hv := variance_eq_sub (memLp_id_two_convPow hμ_2 n)
    change Var[id; convPow μ n] =
      (∫ x, x ^ 2 ∂(convPow μ n)) - (∫ x, x ∂(convPow μ n)) ^ 2 at hv
    rw [variance_id_convPow hμ_2, integral_id_convPow hμ_2, hμ_mean, mul_zero] at hv
    rw [hm2, hmap_n]; linarith
  have hmean_f : ∫ p, g p ∂((νn.prod bernHalf)[|Etᶜ]) = ((n / m : ℕ) : ℝ) * ∫ x, x ∂ρ_m := by
    have hm1 : ∫ p, g p ∂((νn.prod bernHalf)[|Etᶜ]) = ∫ x, x ∂(((νn.prod bernHalf)[|Etᶜ]).map g) :=
      (integral_map (φ := g) (f := id) measurable_addBern.aemeasurable
        aestronglyMeasurable_id).symm
    rw [hm1, hmap_f, integral_id_conv (memLp_id_two_convPow hρm_2 (n / m))
        (memLp_id_two_convPow hμ_2 (n % m)),
      integral_id_convPow hρm_2, integral_id_convPow hμ_2, hμ_mean, mul_zero, add_zero]
  have hsq_f : ∫ p, (g p) ^ 2 ∂((νn.prod bernHalf)[|Etᶜ]) =
      ((n / m : ℕ) : ℝ) * Var[id; ρ_m] + ((n % m : ℕ) : ℝ) * Var[id; μ] +
        (((n / m : ℕ) : ℝ) * ∫ x, x ∂ρ_m) ^ 2 := by
    have hm2 : ∫ p, (g p) ^ 2 ∂((νn.prod bernHalf)[|Etᶜ]) =
        ∫ x, x ^ 2 ∂(((νn.prod bernHalf)[|Etᶜ]).map g) :=
      (integral_map (φ := g) (f := fun x : ℝ ↦ x ^ 2) measurable_addBern.aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable).symm
    have hv := variance_eq_sub (memLp_id_two_conv (memLp_id_two_convPow hρm_2 (n / m))
      (memLp_id_two_convPow hμ_2 (n % m)))
    change Var[id; convPow ρ_m (n / m) ∗ convPow μ (n % m)] =
      (∫ x, x ^ 2 ∂(convPow ρ_m (n / m) ∗ convPow μ (n % m))) -
        (∫ x, x ∂(convPow ρ_m (n / m) ∗ convPow μ (n % m))) ^ 2 at hv
    rw [variance_id_conv (memLp_id_two_convPow hρm_2 (n / m))
        (memLp_id_two_convPow hμ_2 (n % m)),
      variance_id_convPow hρm_2, variance_id_convPow hμ_2,
      integral_id_conv (memLp_id_two_convPow hρm_2 (n / m))
        (memLp_id_two_convPow hμ_2 (n % m)),
      integral_id_convPow hρm_2, integral_id_convPow hμ_2, hμ_mean, mul_zero, add_zero] at hv
    rw [hm2, hmap_f]; linarith
  have htot1 := integral_eq_add_cond hEt (hmem_g.integrable one_le_two)
  have htot2 := integral_eq_add_cond hEt hmem_g.integrable_sq
  rw [hmean_all, hEf_real, hEt_real, hmean_f] at htot1
  rw [hsq_all, hEf_real, hEt_real, hsq_f] at htot2
  have hM1 : ∫ p, g p ∂((νn.prod bernHalf)[|Et]) =
      -(c ^ (n / m) * (((n / m : ℕ) : ℝ) * ∫ x, x ∂ρ_m)) / (1 - c ^ (n / m)) :=
    (eq_div_iff hqn_pos.ne').2 (by linarith)
  have hM2 : ∫ p, (g p) ^ 2 ∂((νn.prod bernHalf)[|Et]) =
      ((n : ℝ) * Var[id; μ] - c ^ (n / m) *
        (((n / m : ℕ) : ℝ) * Var[id; ρ_m] + ((n % m : ℕ) : ℝ) * Var[id; μ] +
          (((n / m : ℕ) : ℝ) * ∫ x, x ∂ρ_m) ^ 2)) / (1 - c ^ (n / m)) :=
    (eq_div_iff hqn_pos.ne').2 (by linarith)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hvar_sub := variance_eq_sub (memLp_cond (s := Et) hmem_g)
  change Var[g; (νn.prod bernHalf)[|Et]] =
    (∫ p, (g p) ^ 2 ∂((νn.prod bernHalf)[|Et])) -
      (∫ p, g p ∂((νn.prod bernHalf)[|Et])) ^ 2 at hvar_sub
  rw [hvar_sub, hM1, hM2, sub_div]
  congr 1
  field_simp [hn_ne, hσ_pos.ne', hqn_pos.ne']

/-- **Lemma `Sndecomp`** (``, equations `` and
``): for zero-mean, finite-variance i.i.d. random variables on `a + ℤ` with
maximal lattice span `1`, the partial sums `S_n` admit Bernoulli part decompositions
`S_n =_d V^{(n)} + W^{(n)} B` with `P(W^{(n)} = 1) → 1` and
`Var(S_n | W^{(n)} = 1) / (n * Var(X_0)) → 1` as `n → ∞`. -/
theorem lemma_sndecomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hmean : ∫ ω, X 0 ω ∂P = 0)
    {a : ℝ} (hsupp : ∀ᵐ ω ∂P, X 0 ω ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)))
    (hm : HasMaximalLatticeSpan (P.map (X 0)) 1) :
    ∃ (ν : ℕ → Measure (ℝ × Bool)) (q : ℕ → ℝ),
      (∀ n : ℕ, 1 ≤ n → IsProbabilityMeasure (ν n)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ᵐ p ∂(ν n), p.1 ∈ Set.range (fun k : ℤ ↦ (n : ℝ) * a + (k : ℝ))) ∧
      (∀ n : ℕ, 1 ≤ n → (ν n).real {p | p.2 = true} = q n) ∧
      (∀ n : ℕ, 1 ≤ n →
        ((ν n).prod ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac 1)).map
          (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) =
        P.map (fun ω ↦ ∑ i ∈ Finset.range n, X i ω)) ∧
      (∀ n : ℕ, 1 ≤ n → MemLp Prod.fst 2 (ν n)) ∧
      Tendsto q atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ ↦
        Var[fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0;
          ((ν n).prod ((2⁻¹ : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
            (2⁻¹ : ℝ≥0∞) • Measure.dirac 1))[|{p | p.1.2 = true}]] /
          ((n : ℝ) * Var[X 0; P])) atTop (𝓝 1) := by
  set μ : Measure ℝ := P.map (X 0)
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hμ_prob : IsProbabilityMeasure μ := isProb_map hX0_aem
  have hμ_supp : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ)) :=
    (ae_map_iff hX0_aem (Set.countable_range _).measurableSet).2 hsupp
  have hμ_2 : MemLp id 2 μ := (memLp_map_measure_iff aestronglyMeasurable_id hX0_aem).2 h2
  have hμ_mean : ∫ x, x ∂μ = 0 := by
    change ∫ x, id x ∂(P.map (X 0)) = 0
    rw [integral_map hX0_aem aestronglyMeasurable_id]; exact hmean
  have hσ_eq : Var[id; μ] = Var[X 0; P] := variance_id_map hX0_aem
  have hσ_pos : 0 < Var[id; μ] := hm.variance_pos hμ_2
  obtain ⟨m, hm_ge, hqm_pos⟩ := exists_block_bernoulliPartParam_pos hindep hident hsupp hm
  have hm_pos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm_ge
  set μ_m : Measure ℝ := convPow μ m
  rw [map_sum_range_eq_convPow hindep hident m] at hqm_pos
  have hμm_supp : ∀ᵐ x ∂μ_m, x ∈ Set.range (fun k : ℤ ↦ (m : ℝ) * a + (k : ℝ)) :=
    ae_mem_lattice_convPow hμ_supp m
  have hμm_2 : MemLp id 2 μ_m := memLp_id_two_convPow hμ_2 m
  set ν_m : Measure (ℝ × Bool) := bernoulliPartJoint μ_m ((m : ℝ) * a)
  have hνm_prob : IsProbabilityMeasure ν_m := isProbabilityMeasure_bernoulliPartJoint hμm_supp
  have hνm_supp : ∀ᵐ p ∂ν_m, p.1 ∈ Set.range (fun k : ℤ ↦ (m : ℝ) * a + (k : ℝ)) :=
    bernoulliPartJoint_ae_fst_mem_lattice μ_m ((m : ℝ) * a)
  have hνm_2 : MemLp Prod.fst 2 ν_m := memLp_two_fst_bernoulliPartJoint hμm_supp hμm_2
  have hνm_map : (ν_m.prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = μ_m :=
    bernoulliPartJoint_map_add_bern hμm_supp
  have hνm_false_real : ν_m.real {p | p.2 = false} = 1 - bernoulliPartParam μ_m ((m : ℝ) * a) :=
    bernoulliPartJoint_snd_false hμm_supp
  have hc_pos : 0 < ν_m.real {p | p.2 = false} := by
    rw [hνm_false_real]; linarith [bernoulliPartParam_lt_one hμm_supp]
  have hc_lt1 : ν_m.real {p | p.2 = false} < 1 := by rw [hνm_false_real]; linarith
  let ν : ℕ → Measure (ℝ × Bool) := fun n ↦
    bernoulliPartComp (bernoulliPartPow ν_m (n / m)) (bernoulliPartTrivial (convPow μ (n % m)))
  let q : ℕ → ℝ := fun n ↦ 1 - (ν_m.real {p | p.2 = false}) ^ (n / m)
  have hdiv_top : Tendsto (fun n : ℕ ↦ n / m) atTop atTop :=
    Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨b * m, fun n hn ↦ (Nat.le_div_iff_mul_le hm_pos).2 hn⟩
  have hq_tendsto : Tendsto q atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt1).comp hdiv_top)
  refine ⟨ν, q, fun n _ ↦ inferInstance, fun n _ ↦ ?_, fun n _ ↦ ?_, fun n _ ↦ ?_, fun n _ ↦ ?_,
    hq_tendsto, ?_⟩
  · filter_upwards [bernoulliPartComp_ae_fst_mem_lattice
      (bernoulliPartPow_ae_fst_mem_lattice hνm_supp (n / m))
      (bernoulliPartTrivial_ae_fst_mem_lattice (ae_mem_lattice_convPow hμ_supp (n % m)))]
      with p ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hcast : (((n / m) * m + n % m : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod n m : (n / m) * m + n % m = n)
    push_cast at hcast
    dsimp only at hk ⊢
    rw [← hk, ← hcast]; ring
  · have hcompl : {p : ℝ × Bool | p.2 = true} = {p : ℝ × Bool | p.2 = false}ᶜ := by
      ext ⟨_, w⟩; cases w <;> simp
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_snd_eq false), Measure.real,
      bernoulliPartComp_snd_false, bernoulliPartPow_snd_false, bernoulliPartTrivial_snd_false,
      mul_one, ENNReal.toReal_pow]
    rfl
  · change ((ν n).prod bernHalf).map (fun p ↦ p.1.1 + if p.1.2 then p.2 else 0) = _
    rw [bernoulliPartComp_map_add_bern, bernoulliPartPow_map_add_bern hνm_map (n / m),
      bernoulliPartTrivial_map_add_bern, ← convPow_mul μ m (n / m), ← convPow_add μ,
      show (n / m) * m + n % m = n by rw [mul_comm]; exact Nat.div_add_mod n m,
      ← map_sum_range_eq_convPow hindep hident n]
  · exact memLp_two_fst_bernoulliPartComp (memLp_two_fst_bernoulliPartPow hνm_2 (n / m))
      (memLp_two_fst_bernoulliPartTrivial (memLp_id_two_convPow hμ_2 (n % m)))
  · simp_rw [← hσ_eq]
    have hev : (fun n : ℕ ↦
        Var[fun p : (ℝ × Bool) × ℝ ↦ p.1.1 + if p.1.2 then p.2 else 0;
          ((ν n).prod bernHalf)[|{p | p.1.2 = true}]] / ((n : ℝ) * Var[id; μ])) =ᶠ[atTop]
      (fun n : ℕ ↦
        (1 - (ν_m.real {p | p.2 = false}) ^ (n / m) *
          (((n / m : ℕ) : ℝ) * Var[id; (ν_m[|{p | p.2 = false}]).map Prod.fst] +
            ((n % m : ℕ) : ℝ) * Var[id; μ] +
            (((n / m : ℕ) : ℝ) * ∫ x, x ∂((ν_m[|{p | p.2 = false}]).map Prod.fst)) ^ 2) /
            ((n : ℝ) * Var[id; μ])) / (1 - (ν_m.real {p | p.2 = false}) ^ (n / m)) -
        (-((ν_m.real {p | p.2 = false}) ^ (n / m) *
            (((n / m : ℕ) : ℝ) * ∫ x, x ∂((ν_m[|{p | p.2 = false}]).map Prod.fst))) /
          (1 - (ν_m.real {p | p.2 = false}) ^ (n / m))) ^ 2 / ((n : ℝ) * Var[id; μ])) := by
      filter_upwards [Filter.eventually_ge_atTop m] with n hn
      exact sndecomp_cond_var_formula hμ_2 hμ_mean hσ_pos hνm_2 hνm_map hc_pos hc_lt1 hm_pos hn
    exact (tendsto_sndecomp_var_ratio hm_pos hc_pos hc_lt1 hσ_pos).congr' hev.symm

end BlockDecompositionAndSndecomp

end Papers.arxiv_2106_00514

end
