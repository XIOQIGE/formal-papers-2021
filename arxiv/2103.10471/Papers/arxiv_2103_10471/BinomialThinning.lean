module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Emad-Eldin A. A. Aly and Nadjib Bouzar, "Stationary underdispersed INAR(1) models based on the
   backward approach", arXiv:2103.10471 (v1), https://arxiv.org/abs/2103.10471. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.MarkovChain.Stationary

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower

/-!
# Binomial Thinning Semigroup and INAR(1) Markov Chains

Formalization of Section 1 and Section 2 (Remark 5) of Emad-Eldin A. A. Aly and Nadjib Bouzar,
*Stationary underdispersed INAR(1) models based on the backward approach* (`arXiv:2103.10471v1`):

1. **Binomial thinning (`\label{bin_thin}`)**: Markov kernel `binomialThinKernel α` sending
   `l ↦ Bin(l, α)` for `α ∈ [0, 1]`, random-variable realization
   `binomialThinRV X Y ω = ∑ i ∈ Finset.range (X ω), Y i ω`, probability generating function
   `pgf id ((binomialThinKernel α) ∘ₘ μ) z = pgf id μ (1 - α + α * z)`, and explicit thinned
   probability mass formula (`\label{pmf_fri}`).
2. **Semigroup property (`\label{semi gr}`)**: kernel composition law
   `(binomialThinKernel α) ∘ₖ (binomialThinKernel β) = binomialThinKernel (α * β)`,
   commutativity, and equality in distribution for iterated binomial thinning of random variables.
3. **INAR(1) stochastic recurrence (`\label{inar1_eq}`) and Proposition 1**: transition kernel
   `inar1Kernel α μ_ε` mapping `l ↦ Bin(l, α) ∗ μ_ε`, equivalence of the explicit Bernoulli-array
   recurrence `IsINAR1Process` with `TauCeti.Probability.markovChainLaw`, PGF evolution equation
   (`\label{func_eq}`), and existence of a stationary INAR(1) process from any pair of PGFs
   satisfying `\label{func_eq}` (Proposition 1).
4. **Transition probabilities and $k$-step conditional laws (Section 2, Remark 5)**:
   1-step transition probabilities (`\label{MarCh}`), $k$-step transition kernel representation
   (`\label{inar1_eq2}`), and $k$-step conditional PGF (`\label{k_step_pgf}`).

## Main declarations

- `Papers.arxiv_2103_10471.binomialThinKernel`,
  `Papers.arxiv_2103_10471.binomialThinRV`,
  `Papers.arxiv_2103_10471.hasLaw_binomialThinRV`,
  `Papers.arxiv_2103_10471.pgf_comp_binomialThinKernel`,
  `Papers.arxiv_2103_10471.pgf_binomialThinRV`,
  `Papers.arxiv_2103_10471.integrable_and_integral_natCast_comp_binomialThinKernel`,
  `Papers.arxiv_2103_10471.comp_binomialThinKernel_real_singleton`,
  `Papers.arxiv_2103_10471.comp_binomialThinKernel_real_zero`,
  `Papers.arxiv_2103_10471.binomialThinKernel_comp_binomialThinKernel`,
  `Papers.arxiv_2103_10471.binomialThinKernel_comp_comm`,
  `Papers.arxiv_2103_10471.identDistrib_binomialThinRV_comp`,
  `Papers.arxiv_2103_10471.inar1Kernel`,
  `Papers.arxiv_2103_10471.inar1Kernel_real_singleton`,
  `Papers.arxiv_2103_10471.pgf_comp_inar1Kernel`,
  `Papers.arxiv_2103_10471.IsINAR1Process`,
  `Papers.arxiv_2103_10471.IsINAR1Process.hasLaw_markovChainLaw`,
  `Papers.arxiv_2103_10471.IsINAR1Process.pgf_succ`,
  `Papers.arxiv_2103_10471.inar1Kernel_invariant_of_pgf_eq`,
  `Papers.arxiv_2103_10471.proposition_1_stationary_inar1`,
  `Papers.arxiv_2103_10471.kStepInnovationLaw`,
  `Papers.arxiv_2103_10471.inar1Kernel_pow_apply`,
  `Papers.arxiv_2103_10471.pgf_inar1Kernel_pow_apply`.

## Source correspondence

- `main.tex` (`arXiv:2103.10471v1`):
  - `\label{bin_thin}` (lines 107–116): `binomialThinKernel`, `binomialThinRV`,
    `hasLaw_binomialThinRV`, `pgf_comp_binomialThinKernel`, `pgf_binomialThinRV`.
  - `\label{semi gr}` (lines 118–122): `binomialThinKernel_comp_binomialThinKernel`,
    `binomialThinKernel_comp_comm`, `identDistrib_binomialThinRV_comp`.
  - `\label{inar1_eq}`, `\label{func_eq}`, Proposition 1 (lines 125–161): `inar1Kernel`,
    `IsINAR1Process`, `IsINAR1Process.hasLaw_markovChainLaw`, `IsINAR1Process.pgf_succ`,
    `inar1Kernel_invariant_of_pgf_eq`, `proposition_1_stationary_inar1`.
  - Section 2, `\label{pmf_fri}` (lines 317–326) and Remark 5, `\label{MarCh}`,
    `\label{inar1_eq2}`, `\label{k_step_pgf}` (lines 437–456):
    `comp_binomialThinKernel_real_singleton`, `comp_binomialThinKernel_real_zero`,
    `inar1Kernel_real_singleton`, `kStepInnovationLaw`, `inar1Kernel_pow_apply`,
    `pgf_inar1Kernel_pow_apply`.

## Formalization notes

- None in the statements formalized in this module. (Equation `\label{semi gr}` on lines
  120–121 writes equality `=` for equality in distribution `IdentDistrib` of random-variable
  thinnings, which is formalized both as exact kernel equality `∘ₖ` and as `IdentDistrib`.)
-/

@[expose] public section

namespace Papers.arxiv_2103_10471

open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology unitInterval

/-! ### Binomial thinning operator and semigroup law -/

section BinomialThinning

/-- Markov kernel on `ℕ` implementing binomial thinning `l ↦ Bin(l, α)` for `α ∈ [0, 1]`,
totalized to `dirac 0` outside `[0, 1]`. -/
noncomputable def binomialThinKernel (α : ℝ) : Kernel ℕ ℕ :=
  if h : α ∈ Set.Icc (0 : ℝ) 1 then
    Kernel.ofFunOfCountable fun l : ℕ ↦ ProbabilityTheory.binomial l ⟨α, h⟩
  else
    Kernel.const ℕ (Measure.dirac 0)

theorem binomialThinKernel_def (α : ℝ) :
    binomialThinKernel α =
      if h : α ∈ Set.Icc (0 : ℝ) 1 then
        Kernel.ofFunOfCountable fun l : ℕ ↦ ProbabilityTheory.binomial l ⟨α, h⟩
      else
        Kernel.const ℕ (Measure.dirac 0) :=
  rfl

/-- `binomialThinKernel α` is a Markov kernel for every `α : ℝ`. -/
instance instIsMarkovKernelBinomialThinKernel (α : ℝ) :
    IsMarkovKernel (binomialThinKernel α) := by
  rw [binomialThinKernel_def]
  split_ifs with h
  · constructor
    intro l
    change IsProbabilityMeasure (ProbabilityTheory.binomial l ⟨α, h⟩)
    infer_instance
  · infer_instance

/-- Evaluation of `binomialThinKernel α` on a state `l : ℕ` for `α ∈ [0, 1]`. -/
@[simp, grind =]
theorem binomialThinKernel_apply {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) :
    binomialThinKernel α l = ProbabilityTheory.binomial l ⟨α, hα⟩ := by
  rw [binomialThinKernel_def]
  split_ifs
  rfl

/-- At `l = 0`, `binomialThinKernel α 0` is `Measure.dirac 0` for all `α : ℝ`. -/
@[simp, grind =]
theorem binomialThinKernel_zero (α : ℝ) :
    binomialThinKernel α 0 = Measure.dirac 0 := by
  by_cases hα : α ∈ Set.Icc (0 : ℝ) 1
  · simp [binomialThinKernel_apply hα, binomial_zero]
  · rw [binomialThinKernel_def]
    split_ifs
    rw [Kernel.const_apply]

/-- At `α = 0`, `binomialThinKernel 0 l` is `Measure.dirac 0`. -/
@[grind =]
theorem binomialThinKernel_zero_param (l : ℕ) :
    binomialThinKernel 0 l = Measure.dirac 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [binomialThinKernel_apply h0]
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [binomial_real_singleton]
  rcases k with _ | k
  · simp
  · simp

/-- At `α = 1`, `binomialThinKernel 1 l` is `Measure.dirac l`. -/
@[grind =]
theorem binomialThinKernel_one_param (l : ℕ) :
    binomialThinKernel 1 l = Measure.dirac l := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [binomialThinKernel_apply h1]
  refine Measure.ext_of_measureReal_singleton fun k ↦ ?_
  rw [binomial_real_singleton]
  rcases eq_or_ne l k with rfl | hlk
  · simp
  · by_cases hkl : k ≤ l
    · have hpos : 0 < l - k := by omega
      simp [zero_pow hpos.ne', hlk]
    · simp [Nat.choose_eq_zero_of_lt (Nat.not_le.mp hkl), hlk]

/-- Random-variable realization of binomial thinning (`\label{bin_thin}`):
`(α ⊙ X)(ω) = ∑ i ∈ Finset.range (X ω), Y i ω`. -/
def binomialThinRV {Ω : Type*} (X : Ω → ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range (X ω), Y i ω

theorem binomialThinRV_def {Ω : Type*} (X : Ω → ℕ) (Y : ℕ → Ω → ℕ) (ω : Ω) :
    binomialThinRV X Y ω = ∑ i ∈ Finset.range (X ω), Y i ω :=
  rfl

private lemma measurable_binomialThinRV {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℕ} (hX : Measurable X) {Y : ℕ → Ω → ℕ} (hY_meas : ∀ i, Measurable (Y i)) :
    Measurable (binomialThinRV X Y) := by
  refine measurable_to_countable' fun k ↦ ?_
  have hpart : (binomialThinRV X Y) ⁻¹' {k} =
      ⋃ l : ℕ, (X ⁻¹' {l} ∩ (fun ω ↦ ∑ i ∈ Finset.range l, Y i ω) ⁻¹' {k}) := by
    ext ω
    simp [binomialThinRV_def]
  rw [hpart]
  exact MeasurableSet.iUnion fun l ↦
    (hX (measurableSet_singleton l)).inter
      ((Finset.measurable_sum _ fun i _ ↦ hY_meas i) (measurableSet_singleton k))

/-- If `X : Ω → ℕ` is measurable and `Y : ℕ → Ω → ℕ` is an i.i.d. sequence of
`Bernoulli(α)` random variables independent of `X`, then `binomialThinRV X Y` has law
`(binomialThinKernel α) ∘ₘ (P.map X)`. -/
theorem hasLaw_binomialThinRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {X : Ω → ℕ} (hX : Measurable X) {Y : ℕ → Ω → ℕ}
    (hY_meas : ∀ i, Measurable (Y i))
    (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (bernoulliMeasure (1 : ℕ) 0 ⟨α, hα⟩) P)
    (hXY : IndepFun X (fun ω i ↦ Y i ω) P) :
    HasLaw (binomialThinRV X Y) ((binomialThinKernel α) ∘ₘ (P.map X)) P := by
  have hmeas_thin : Measurable (binomialThinRV X Y) := measurable_binomialThinRV hX hY_meas
  refine ⟨hmeas_thin.aemeasurable, ?_⟩
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [Measure.map_apply hmeas_thin (measurableSet_singleton k),
    Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton k)]
  have hpart : (binomialThinRV X Y) ⁻¹' {k} =
      ⋃ l : ℕ, (X ⁻¹' {l} ∩ (fun ω ↦ ∑ i ∈ Finset.range l, Y i ω) ⁻¹' {k}) := by
    ext ω
    simp [binomialThinRV_def]
  rw [hpart, measure_iUnion]
  · refine tsum_congr fun l ↦ ?_
    have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range l, Y i ω) :=
      Finset.measurable_sum _ fun i _ ↦ hY_meas i
    have hind_l : IndepFun X (fun ω ↦ ∑ i ∈ Finset.range l, Y i ω) P :=
      hXY.comp measurable_id
        (Finset.measurable_sum (Finset.range l) fun i _ ↦ measurable_pi_apply i)
    rw [hind_l.measure_inter_preimage_eq_mul {l} {k}
        (measurableSet_singleton l) (measurableSet_singleton k),
      Measure.map_apply hX (measurableSet_singleton l), smul_apply, smul_eq_mul,
      binomialThinKernel_apply hα]
    have hsum_law : HasLaw (fun ω ↦ ∑ i ∈ Finset.range l, Y i ω)
        (ProbabilityTheory.binomial l ⟨α, hα⟩) P := by
      have hsub_indep : iIndepFun (fun i : Finset.range l ↦ Y i.1) P :=
        hY_indep.precomp Subtype.val_injective
      have hbin := iIndepFun.hasLaw_sum_bernoulli hsub_indep (fun i ↦ hY_law i.1)
      have hsum_eq : (fun ω ↦ ∑ i : Finset.range l, Y i.1 ω) =
          (fun ω ↦ ∑ i ∈ Finset.range l, Y i ω) :=
        funext fun ω ↦ Finset.sum_coe_sort (Finset.range l) (fun i ↦ Y i ω)
      rw [← hsum_eq]
      simpa [Fintype.card_coe, Finset.card_range] using hbin
    rw [← Measure.map_apply hsum_meas (measurableSet_singleton k), hsum_law.map_eq]
  · intro l₁ l₂ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.1.symm.trans h2.1)
  · intro l
    exact (hX (measurableSet_singleton l)).inter
      ((Finset.measurable_sum _ fun i _ ↦ hY_meas i) (measurableSet_singleton k))

/-- Probability generating function of a thinned law `(binomialThinKernel α) ∘ₘ μ` on `[-1, 1]`:
`pgf id ((binomialThinKernel α) ∘ₘ μ) z = pgf id μ (1 - α + α * z)`. -/
theorem pgf_comp_binomialThinKernel {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ : Measure ℕ) [IsFiniteMeasure μ] {z : ℝ} (hz : |z| ≤ 1) :
    pgf id ((binomialThinKernel α) ∘ₘ μ) z = pgf id μ (1 - α + α * z) := by
  have h1z : |1 - α + α * z| ≤ 1 := by
    rcases abs_le.mp hz with ⟨hz1, hz2⟩
    exact abs_le.mpr ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩
  have hconv : (binomialThinKernel α) ∘ₘ μ =
      Measure.sum (fun l : ℕ ↦ μ {l} • binomialThinKernel α l) :=
    Measure.comp_eq_sum_of_countable
  have hint := integrable_pow_of_abs_le_one (μ := (binomialThinKernel α) ∘ₘ μ) aemeasurable_id hz
  simp only [id_eq] at hint
  rw [pgf_def]
  dsimp only [id_eq]
  rw [hconv] at hint ⊢
  rw [integral_sum_measure hint]
  simp only [integral_smul_measure, smul_eq_mul]
  have hterm : ∀ l : ℕ, (μ {l}).toReal * ∫ k : ℕ, z ^ k ∂binomialThinKernel α l =
      (μ {l}).toReal * (1 - α + α * z) ^ l := by
    intro l
    have hbin : ∫ k : ℕ, z ^ k ∂Bin(l, ⟨α, hα⟩) = (1 - α + α * z) ^ l := by
      simpa [pgf_def] using pgf_binomial l ⟨α, hα⟩ z
    rw [binomialThinKernel_apply hα, hbin]
  simp_rw [hterm]
  exact (hasSum_pgf μ h1z).tsum_eq

/-- Probability generating function of a binomial-thinned random variable `binomialThinRV X Y`
on `[-1, 1]`. -/
theorem pgf_binomialThinRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    {X : Ω → ℕ} (hX : Measurable X) {Y : ℕ → Ω → ℕ}
    (hY_meas : ∀ i, Measurable (Y i)) (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i, HasLaw (Y i) (bernoulliMeasure (1 : ℕ) 0 ⟨α, hα⟩) P)
    (hXY : IndepFun X (fun ω i ↦ Y i ω) P) {z : ℝ} (hz : |z| ≤ 1) :
    pgf (binomialThinRV X Y) P z = pgf X P (1 - α + α * z) := by
  have hmeas_thin := measurable_binomialThinRV hX hY_meas
  rw [← pgf_map hmeas_thin.aemeasurable,
    (hasLaw_binomialThinRV hα hX hY_meas hY_indep hY_law hXY).map_eq,
    pgf_comp_binomialThinKernel hα _ hz, pgf_map hX.aemeasurable]

/-- First moment of `(binomialThinKernel α) ∘ₘ μ` under finite first moment of `μ`:
integrability and `∫ k, (k : ℝ) ∂((binomialThinKernel α) ∘ₘ μ) = α * ∫ k, (k : ℝ) ∂μ`. -/
theorem integrable_and_integral_natCast_comp_binomialThinKernel {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hμ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) :
    Integrable (fun k : ℕ ↦ (k : ℝ)) ((binomialThinKernel α) ∘ₘ μ) ∧
      ∫ k : ℕ, (k : ℝ) ∂((binomialThinKernel α) ∘ₘ μ) = α * ∫ k : ℕ, (k : ℝ) ∂μ := by
  have hconv : (binomialThinKernel α) ∘ₘ μ =
      Measure.sum (fun l : ℕ ↦ μ {l} • binomialThinKernel α l) :=
    Measure.comp_eq_sum_of_countable
  have hint_l : ∀ l : ℕ, Integrable (fun k : ℕ ↦ (k : ℝ)) (binomialThinKernel α l) := by
    intro l
    rw [binomialThinKernel_apply hα]
    have hint_cast : Integrable id (Bin(ℝ, l, ⟨α, hα⟩)) := integrable_map_cast_binomial _
    exact (integrable_map_measure (μ := Bin(l, ⟨α, hα⟩)) hint_cast.aestronglyMeasurable
      Measurable.of_discrete.aemeasurable).mp hint_cast
  have hint_sum : Integrable (fun k : ℕ ↦ (k : ℝ))
      (Measure.sum fun l : ℕ ↦ μ {l} • binomialThinKernel α l) := by
    refine integrable_sum_measure
      (fun l ↦ (hint_l l).smul_measure (measure_ne_top μ _)) ?_
    have hnorm_l : ∀ l : ℕ, ∫ k : ℕ, ‖(k : ℝ)‖ ∂(μ {l} • binomialThinKernel α l) =
        (α * (l : ℝ)) * μ.real {l} := by
      intro l
      rw [integral_smul_measure, smul_eq_mul, binomialThinKernel_apply hα]
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
      have hmean := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, l, ⟨α, hα⟩)))
      rw [integral_map Measurable.of_discrete.aemeasurable
        continuous_id.aestronglyMeasurable] at hmean
      dsimp only [id_eq] at hmean
      rw [hmean, measureReal_def]
      ring
    simp_rw [hnorm_l]
    have hs := summable_measureReal_mul_norm_of_integrable (hμ.const_mul α)
    refine hs.congr fun l ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hα.1 (Nat.cast_nonneg l))]
    ring
  have hint_all : Integrable (fun k : ℕ ↦ (k : ℝ)) ((binomialThinKernel α) ∘ₘ μ) :=
    hconv.symm ▸ hint_sum
  refine ⟨hint_all, ?_⟩
  rw [hconv, integral_sum_measure hint_sum]
  simp only [integral_smul_measure, smul_eq_mul]
  have hterm : ∀ l : ℕ, (μ {l}).toReal * ∫ k : ℕ, (k : ℝ) ∂binomialThinKernel α l =
      α * ((l : ℝ) * (μ {l}).toReal) := by
    intro l
    rw [binomialThinKernel_apply hα]
    have hmean := integral_of_hasLaw_binomial (HasLaw.id (μ := Bin(ℝ, l, ⟨α, hα⟩)))
    rw [integral_map Measurable.of_discrete.aemeasurable
      continuous_id.aestronglyMeasurable] at hmean
    dsimp only [id_eq] at hmean
    rw [hmean]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, integral_countable hμ]
  refine congrArg (α * ·) (tsum_congr fun l ↦ ?_)
  simp only [smul_eq_mul, measureReal_def, mul_comm]

/-- Explicit probability mass function of a thinned law `(binomialThinKernel α) ∘ₘ μ`
(`\label{pmf_fri}`):
`((binomialThinKernel α) ∘ₘ μ).real {r} =
  α ^ r * ∑' n : ℕ, (n.choose r : ℝ) * (1 - α) ^ (n - r) * μ.real {n}`. -/
theorem comp_binomialThinKernel_real_singleton {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] (r : ℕ) :
    ((binomialThinKernel α) ∘ₘ μ).real {r} =
      α ^ r * ∑' n : ℕ, (n.choose r : ℝ) * (1 - α) ^ (n - r) * μ.real {n} := by
  have hconv : (binomialThinKernel α) ∘ₘ μ =
      Measure.sum (fun n : ℕ ↦ μ {n} • binomialThinKernel α n) :=
    Measure.comp_eq_sum_of_countable
  rw [measureReal_def, hconv, Measure.sum_apply _ (measurableSet_singleton r)]
  have hterm : ∀ n : ℕ, (μ {n} • binomialThinKernel α n) {r} =
      ENNReal.ofReal (α ^ r * ((n.choose r : ℝ) * (1 - α) ^ (n - r) * μ.real {n})) := by
    intro n
    rw [smul_apply, smul_eq_mul, binomialThinKernel_apply hα, binomial_singleton,
      ← ENNReal.ofReal_toReal (measure_ne_top μ {n}), ← measureReal_def,
      ← ENNReal.ofReal_mul measureReal_nonneg]
    congr 1
    ring
  simp_rw [hterm]
  have hnn : ∀ n : ℕ, 0 ≤ α ^ r * ((n.choose r : ℝ) * (1 - α) ^ (n - r) * μ.real {n}) := fun n ↦
    mul_nonneg (pow_nonneg hα.1 r)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hα.2) _))
        measureReal_nonneg)
  have hs_real : Summable fun n : ℕ ↦ μ.real {n} := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := μ) (1 : ℝ))
  have hs : Summable fun n : ℕ ↦
      α ^ r * ((n.choose r : ℝ) * (1 - α) ^ (n - r) * μ.real {n}) := by
    refine hs_real.of_nonneg_of_le hnn fun n ↦ ?_
    have hbin_le : (n.choose r : ℝ) * α ^ r * (1 - α) ^ (n - r) ≤ 1 := by
      rw [← binomial_real_singleton n r ⟨α, hα⟩]
      exact measureReal_le_one
    calc α ^ r * ((n.choose r : ℝ) * (1 - α) ^ (n - r) * μ.real {n})
        = ((n.choose r : ℝ) * α ^ r * (1 - α) ^ (n - r)) * μ.real {n} := by ring
      _ ≤ 1 * μ.real {n} := mul_le_mul_of_nonneg_right hbin_le measureReal_nonneg
      _ = μ.real {n} := one_mul _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs,
    ENNReal.toReal_ofReal (tsum_nonneg hnn), tsum_mul_left]

/-- Specialization of `comp_binomialThinKernel_real_singleton` at `r = 0` (`\label{pmf_fri}`):
`((binomialThinKernel α) ∘ₘ μ).real {0} =
  μ.real {0} + ∑' n : ℕ, (1 - α) ^ (n + 1) * μ.real {n + 1}`. -/
theorem comp_binomialThinKernel_real_zero {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    ((binomialThinKernel α) ∘ₘ μ).real {0} =
      μ.real {0} + ∑' n : ℕ, (1 - α) ^ (n + 1) * μ.real {n + 1} := by
  rw [comp_binomialThinKernel_real_singleton hα μ 0]
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul]
  have hs_real : Summable fun n : ℕ ↦ μ.real {n} := by
    simpa using summable_measureReal_mul_norm_of_integrable (integrable_const (μ := μ) (1 : ℝ))
  have hs : Summable fun n : ℕ ↦ (1 - α) ^ n * μ.real {n} := by
    refine hs_real.of_nonneg_of_le
      (fun n ↦ mul_nonneg (pow_nonneg (sub_nonneg.mpr hα.2) n) measureReal_nonneg) fun n ↦ ?_
    exact mul_le_of_le_one_left measureReal_nonneg
      (pow_le_one₀ (sub_nonneg.mpr hα.2) (sub_le_self 1 hα.1))
  rw [hs.tsum_eq_zero_add]
  simp

/-- Semigroup composition law for binomial thinning kernels (`\label{semi gr}`):
for `α, β ∈ [0, 1]`,
`(binomialThinKernel α) ∘ₖ (binomialThinKernel β) = binomialThinKernel (α * β)`. -/
theorem binomialThinKernel_comp_binomialThinKernel {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (binomialThinKernel α) ∘ₖ (binomialThinKernel β) = binomialThinKernel (α * β) := by
  have hαβ : α * β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hα.1 hβ.1, by nlinarith [hα.1, hα.2, hβ.1, hβ.2]⟩
  ext l : 1
  rw [Kernel.comp_apply]
  refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
  have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
  rw [pgf_comp_binomialThinKernel hα _ hz1, binomialThinKernel_apply hβ,
    binomialThinKernel_apply hαβ, pgf_binomial, pgf_binomial]
  dsimp only
  congr 1
  ring

/-- Commutativity of binomial thinning kernel composition (`\label{semi gr}`):
`(binomialThinKernel α) ∘ₖ (binomialThinKernel β) =
  (binomialThinKernel β) ∘ₖ (binomialThinKernel α)`. -/
theorem binomialThinKernel_comp_comm {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    (binomialThinKernel α) ∘ₖ (binomialThinKernel β) =
      (binomialThinKernel β) ∘ₖ (binomialThinKernel α) := by
  rw [binomialThinKernel_comp_binomialThinKernel hα hβ,
    binomialThinKernel_comp_binomialThinKernel hβ hα, mul_comm]

/-- Distributional semigroup law for random-variable binomial thinning (`\label{semi gr}`):
`α ⊙ (β ⊙ X) =^d (α * β) ⊙ X`. -/
theorem identDistrib_binomialThinRV_comp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α β : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hβ : β ∈ Set.Icc (0 : ℝ) 1)
    {X : Ω → ℕ} (hX : Measurable X)
    {Y₁ Y₂ Y₃ : ℕ → Ω → ℕ}
    (hY₁_meas : ∀ i, Measurable (Y₁ i)) (hY₁_indep : iIndepFun Y₁ P)
    (hY₁_law : ∀ i, HasLaw (Y₁ i) (bernoulliMeasure (1 : ℕ) 0 ⟨β, hβ⟩) P)
    (hXY₁ : IndepFun X (fun ω i ↦ Y₁ i ω) P)
    (hY₂_meas : ∀ i, Measurable (Y₂ i)) (hY₂_indep : iIndepFun Y₂ P)
    (hY₂_law : ∀ i, HasLaw (Y₂ i) (bernoulliMeasure (1 : ℕ) 0 ⟨α, hα⟩) P)
    (hXY₂ : IndepFun (binomialThinRV X Y₁) (fun ω i ↦ Y₂ i ω) P)
    (hY₃_meas : ∀ i, Measurable (Y₃ i)) (hY₃_indep : iIndepFun Y₃ P)
    (hY₃_law : ∀ i, HasLaw (Y₃ i)
      (bernoulliMeasure (1 : ℕ) 0 ⟨α * β, ⟨mul_nonneg hα.1 hβ.1,
        by nlinarith [hα.1, hα.2, hβ.1, hβ.2]⟩⟩) P)
    (hXY₃ : IndepFun X (fun ω i ↦ Y₃ i ω) P) :
    IdentDistrib (binomialThinRV (binomialThinRV X Y₁) Y₂) (binomialThinRV X Y₃) P P := by
  have hm1 : Measurable (binomialThinRV X Y₁) := measurable_binomialThinRV hX hY₁_meas
  have h1 := hasLaw_binomialThinRV hβ hX hY₁_meas hY₁_indep hY₁_law hXY₁
  have h2 := hasLaw_binomialThinRV hα hm1 hY₂_meas hY₂_indep hY₂_law hXY₂
  have h3 := hasLaw_binomialThinRV ⟨mul_nonneg hα.1 hβ.1, by nlinarith [hα.1, hα.2, hβ.1, hβ.2]⟩
    hX hY₃_meas hY₃_indep hY₃_law hXY₃
  refine ⟨h2.aemeasurable, h3.aemeasurable, ?_⟩
  rw [h2.map_eq, h3.map_eq, h1.map_eq, Measure.comp_assoc,
    binomialThinKernel_comp_binomialThinKernel hα hβ]

end BinomialThinning

/-! ### INAR(1) Markov kernel, stochastic recurrence, Proposition 1, and $k$-step transitions -/

section INAR1Process

/-- One-step transition Markov kernel `l ↦ (binomialThinKernel α l) ∗ μ_ε` of an INAR(1) process
with thinning parameter `α` and innovation law `μ_ε`. -/
noncomputable def inar1Kernel (α : ℝ) (μ_ε : Measure ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable fun l : ℕ ↦ (binomialThinKernel α l) ∗ μ_ε

theorem inar1Kernel_def (α : ℝ) (μ_ε : Measure ℕ) :
    inar1Kernel α μ_ε = Kernel.ofFunOfCountable fun l : ℕ ↦ (binomialThinKernel α l) ∗ μ_ε :=
  rfl

@[simp, grind =]
theorem inar1Kernel_apply (α : ℝ) (μ_ε : Measure ℕ) (l : ℕ) :
    inar1Kernel α μ_ε l = (binomialThinKernel α l) ∗ μ_ε :=
  rfl

instance instIsMarkovKernelInar1Kernel (α : ℝ) (μ_ε : Measure ℕ) [IsProbabilityMeasure μ_ε] :
    IsMarkovKernel (inar1Kernel α μ_ε) := by
  constructor
  intro l
  rw [inar1Kernel_apply]
  infer_instance

/-- Evaluation of an additive convolution of measures on `ℕ` at a singleton `{k}`. -/
theorem conv_apply_singleton (μ ν : Measure ℕ) [SFinite ν] (k : ℕ) :
    (μ ∗ ν) {k} = ∑' j : ℕ, ν ((fun b ↦ j + b) ⁻¹' {k}) * μ {j} := by
  rw [← lintegral_indicator_one (measurableSet_singleton k),
    Measure.lintegral_conv (by measurability),
    lintegral_countable' (fun a : ℕ ↦ ∫⁻ y, ({k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (a + y) ∂ν)]
  refine tsum_congr fun j ↦ ?_
  have hind : ∫⁻ y, ({k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (j + y) ∂ν =
      ν ((fun b ↦ j + b) ⁻¹' {k}) := by
    have heq : (fun y ↦ ({k} : Set ℕ).indicator (1 : ℕ → ℝ≥0∞) (j + y)) =
        ((fun b ↦ j + b) ⁻¹' {k}).indicator (1 : ℕ → ℝ≥0∞) := by
      ext y
      simp [Set.indicator]
    rw [heq, lintegral_indicator_one (by measurability)]
  rw [hind]

/-- One-step transition probabilities of an INAR(1) Markov chain (`\label{MarCh}`):
`P(X_t = k | X_{t-1} = l) =
  ∑_{j=0}^{\min(l, k)} \binom{l}{j} α^j (1 - α)^{l - j} μ_ε.real {k - j}`. -/
theorem inar1Kernel_real_singleton {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ_ε : Measure ℕ) [IsProbabilityMeasure μ_ε] (l k : ℕ) :
    (inar1Kernel α μ_ε l).real {k} =
      ∑ j ∈ Finset.Iic (min l k),
        (l.choose j : ℝ) * α ^ j * (1 - α) ^ (l - j) * μ_ε.real {k - j} := by
  rw [inar1Kernel_apply, binomialThinKernel_apply hα, measureReal_def,
    conv_apply_singleton]
  have hterm : ∀ j : ℕ, μ_ε ((fun b ↦ j + b) ⁻¹' {k}) * Bin(l, ⟨α, hα⟩) {j} =
      if j ∈ Finset.Iic (min l k) then
        ENNReal.ofReal ((l.choose j : ℝ) * α ^ j * (1 - α) ^ (l - j) * μ_ε.real {k - j})
      else 0 := by
    intro j
    by_cases hj : j ∈ Finset.Iic (min l k)
    · simp only [hj, ↓reduceIte]
      have hjl : j ≤ l := (Finset.mem_Iic.mp hj).trans (min_le_left l k)
      have hjk : j ≤ k := (Finset.mem_Iic.mp hj).trans (min_le_right l k)
      have hpre : (fun b ↦ j + b) ⁻¹' {k} = ({k - j} : Set ℕ) := by
        ext b
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        omega
      rw [hpre, binomial_singleton, ← ENNReal.ofReal_toReal (measure_ne_top μ_ε {k - j}),
        ← measureReal_def, ← ENNReal.ofReal_mul measureReal_nonneg]
      congr 1
      ring
    · simp only [hj, ↓reduceIte]
      rw [Finset.mem_Iic, le_min_iff, not_and_or, not_le, not_le] at hj
      rcases hj with hlt | hgt
      · simp [binomial_singleton, Nat.choose_eq_zero_of_lt hlt]
      · have hpre : (fun b ↦ j + b) ⁻¹' {k} = (∅ : Set ℕ) := by
          ext b
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          omega
        simp [hpre]
  simp_rw [hterm]
  rw [tsum_eq_sum (s := Finset.Iic (min l k)) (fun j hj ↦ by simp [hj])]
  have hsum_eq :
      (∑ j ∈ Finset.Iic (min l k),
        if j ∈ Finset.Iic (min l k) then
          ENNReal.ofReal ((l.choose j : ℝ) * α ^ j * (1 - α) ^ (l - j) * μ_ε.real {k - j})
        else 0) =
      ∑ j ∈ Finset.Iic (min l k),
        ENNReal.ofReal ((l.choose j : ℝ) * α ^ j * (1 - α) ^ (l - j) * μ_ε.real {k - j}) :=
    Finset.sum_congr rfl fun j hj ↦ by simp [hj]
  rw [hsum_eq]
  have hnn : ∀ j ∈ Finset.Iic (min l k),
      0 ≤ (l.choose j : ℝ) * α ^ j * (1 - α) ^ (l - j) * μ_ε.real {k - j} := fun j _ ↦
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hα.1 j))
      (pow_nonneg (sub_nonneg.mpr hα.2) _)) measureReal_nonneg
  rw [← ENNReal.ofReal_sum_of_nonneg hnn, ENNReal.toReal_ofReal (Finset.sum_nonneg hnn)]

/-- Action of `inar1Kernel α μ_ε` on the PGF of a finite measure `ν` on `[-1, 1]`
(`\label{func_eq}`):
`pgf id ((inar1Kernel α μ_ε) ∘ₘ ν) z = pgf id ν (1 - α + α * z) * pgf id μ_ε z`. -/
theorem pgf_comp_inar1Kernel {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (ν μ_ε : Measure ℕ) [IsFiniteMeasure ν] [IsFiniteMeasure μ_ε]
    {z : ℝ} (hz : |z| ≤ 1) :
    pgf id ((inar1Kernel α μ_ε) ∘ₘ ν) z = pgf id ν (1 - α + α * z) * pgf id μ_ε z := by
  have hconv : (inar1Kernel α μ_ε) ∘ₘ ν = ((binomialThinKernel α) ∘ₘ ν) ∗ μ_ε := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    conv_lhs =>
      rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton k)]
    conv_rhs =>
      rw [conv_apply_singleton, Measure.comp_eq_sum_of_countable]
    simp_rw [Measure.sum_apply _ (measurableSet_singleton _)]
    simp only [smul_apply, smul_eq_mul, inar1Kernel_apply, conv_apply_singleton]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun i ↦ tsum_congr fun j ↦ ?_
    ring
  rw [hconv, Measure.pgf_conv_of_abs_le_one _ _ hz, pgf_comp_binomialThinKernel hα ν hz]

/-- Explicit stochastic recurrence predicate (`\label{inar1_eq}`) for an INAR(1) process
`X : ℕ → Ω → ℕ` with parameter `α ∈ [0, 1]` and innovation law `μ_ε` on `(Ω, P)`:
there exist an array `Y : ℕ → ℕ → Ω → ℕ` of i.i.d. `Bernoulli(α)` variables and an i.i.d. sequence
`ε : ℕ → Ω → ℕ` with common law `μ_ε` such that `(X 0, Y, ε)` are jointly independent and
`X (t + 1) ω = binomialThinRV (X t) (Y t) ω + ε (t + 1) ω` for all `t, ω`. -/
structure IsINAR1Process {Ω : Type*} [MeasurableSpace Ω] (α : ℝ) (μ_ε : Measure ℕ)
    (X : ℕ → Ω → ℕ) (P : Measure Ω) : Prop where
  alpha_mem : α ∈ Set.Icc (0 : ℝ) 1
  isProbabilityMeasure_innov : IsProbabilityMeasure μ_ε
  measurable_init : Measurable (X 0)
  exists_driving_noise :
    ∃ (Y : ℕ → ℕ → Ω → ℕ) (ε : ℕ → Ω → ℕ),
      (∀ t i, Measurable (Y t i)) ∧
      (∀ t, Measurable (ε t)) ∧
      iIndepFun (fun p : ℕ × ℕ ↦ Y p.1 p.2) P ∧
      (∀ t i, HasLaw (Y t i) (bernoulliMeasure (1 : ℕ) 0 ⟨α, alpha_mem⟩) P) ∧
      iIndepFun ε P ∧
      (∀ t, HasLaw (ε t) μ_ε P) ∧
      IndepFun (X 0) (fun ω ↦ (fun p : ℕ × ℕ ↦ Y p.1 p.2 ω, fun t ↦ ε t ω)) P ∧
      IndepFun (fun ω (p : ℕ × ℕ) ↦ Y p.1 p.2 ω) (fun ω (t : ℕ) ↦ ε t ω) P ∧
      ∀ t ω, X (t + 1) ω = binomialThinRV (X t) (Y t) ω + ε (t + 1) ω

private lemma iIndepFun_triple_family {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₀ : Ω → ℕ}
    {Y : ℕ → ℕ → Ω → ℕ} (hYm : ∀ t i, Measurable (Y t i))
    (hYi : iIndepFun (fun p : ℕ × ℕ ↦ Y p.1 p.2) P)
    {ε : ℕ → Ω → ℕ} (hεm : ∀ t, Measurable (ε t)) (hεi : iIndepFun ε P)
    (h0_noise : IndepFun X₀ (fun ω ↦ (fun p : ℕ × ℕ ↦ Y p.1 p.2 ω, fun t ↦ ε t ω)) P)
    (hYε : IndepFun (fun ω (p : ℕ × ℕ) ↦ Y p.1 p.2 ω) (fun ω (t : ℕ) ↦ ε t ω) P) :
    iIndepFun (fun k : Unit ⊕ (ℕ × ℕ) ⊕ ℕ ↦
      fun ω ↦ match k with
        | Sum.inl () => X₀ ω
        | Sum.inr (Sum.inl p) => Y p.1 p.2 ω
        | Sum.inr (Sum.inr t) => ε t ω) P := by
  let Z : Unit ⊕ (ℕ × ℕ) ⊕ ℕ → Ω → ℕ := fun k ω ↦
    match k with
    | Sum.inl () => X₀ ω
    | Sum.inr (Sum.inl p) => Y p.1 p.2 ω
    | Sum.inr (Sum.inr t) => ε t ω
  change iIndepFun Z P
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E hE
  classical
  let injY : ℕ × ℕ → Unit ⊕ (ℕ × ℕ) ⊕ ℕ := fun p ↦ Sum.inr (Sum.inl p)
  let injε : ℕ → Unit ⊕ (ℕ × ℕ) ⊕ ℕ := fun t ↦ Sum.inr (Sum.inr t)
  have hinjY : Function.Injective injY := fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)
  have hinjε : Function.Injective injε := fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)
  let SY : Finset (ℕ × ℕ) := S.preimage injY hinjY.injOn
  let Sε : Finset ℕ := S.preimage injε hinjε.injOn
  have hY_meas : Measurable (fun ω (p : ℕ × ℕ) ↦ Y p.1 p.2 ω) :=
    Measurable.of_eval fun p ↦ hYm p.1 p.2
  have hε_meas : Measurable (fun ω (t : ℕ) ↦ ε t ω) := Measurable.of_eval hεm
  let A_Y : Set ((ℕ × ℕ) → ℕ) := ⋂ p ∈ SY, (fun f : (ℕ × ℕ) → ℕ ↦ f p) ⁻¹' E (injY p)
  let A_ε : Set (ℕ → ℕ) := ⋂ t ∈ Sε, (fun g : ℕ → ℕ ↦ g t) ⁻¹' E (injε t)
  have hAY_meas : MeasurableSet A_Y :=
    Finset.measurableSet_biInter SY fun p hp ↦
      (measurable_pi_apply p) (hE _ (Finset.mem_preimage.mp hp))
  have hAε_meas : MeasurableSet A_ε :=
    Finset.measurableSet_biInter Sε fun t ht ↦
      (measurable_pi_apply t) (hE _ (Finset.mem_preimage.mp ht))
  have h_split_noise :
      (⋂ k ∈ S.filter (fun k ↦ k ≠ Sum.inl ()), Z k ⁻¹' E k) =
        (fun ω ↦ (fun p ↦ Y p.1 p.2 ω, fun t ↦ ε t ω)) ⁻¹' (A_Y ×ˢ A_ε) := by
    ext ω
    simp only [Finset.mem_filter, Set.mem_iInter, Set.mem_preimage, Set.mem_prod, A_Y, A_ε,
      SY, Sε, Finset.mem_preimage, injY, injε]
    constructor
    · intro h
      exact ⟨fun p hp ↦ h (Sum.inr (Sum.inl p)) ⟨hp, by simp⟩,
        fun t ht ↦ h (Sum.inr (Sum.inr t)) ⟨ht, by simp⟩⟩
    · rintro ⟨h1, h2⟩ k ⟨hkS, hk0⟩
      rcases k with ⟨⟩ | (p | t)
      · exact (hk0 rfl).elim
      · exact h1 p hkS
      · exact h2 t hkS
  have h_noise_prob :
      P ((fun ω ↦ (fun p ↦ Y p.1 p.2 ω, fun t ↦ ε t ω)) ⁻¹' (A_Y ×ˢ A_ε)) =
        (∏ p ∈ SY, P (Y p.1 p.2 ⁻¹' E (Sum.inr (Sum.inl p)))) *
          (∏ t ∈ Sε, P (ε t ⁻¹' E (Sum.inr (Sum.inr t)))) := by
    have hpre_pair : (fun ω ↦ (fun p ↦ Y p.1 p.2 ω, fun t ↦ ε t ω)) ⁻¹' (A_Y ×ˢ A_ε) =
        ((fun ω p ↦ Y p.1 p.2 ω) ⁻¹' A_Y) ∩ ((fun ω t ↦ ε t ω) ⁻¹' A_ε) := rfl
    rw [hpre_pair, hYε.measure_inter_preimage_eq_mul A_Y A_ε hAY_meas hAε_meas]
    have hpreY : (fun ω p ↦ Y p.1 p.2 ω) ⁻¹' A_Y =
        ⋂ p ∈ SY, (fun ω ↦ Y p.1 p.2 ω) ⁻¹' E (Sum.inr (Sum.inl p)) := by ext ω; simp [A_Y, injY]
    have hpreε : (fun ω t ↦ ε t ω) ⁻¹' A_ε =
        ⋂ t ∈ Sε, ε t ⁻¹' E (Sum.inr (Sum.inr t)) := by ext ω; simp [A_ε, injε]
    rw [hpreY, hpreε,
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hYi) SY
        (fun p hp ↦ hE _ (Finset.mem_preimage.mp hp)),
      (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hεi) Sε
        (fun t ht ↦ hE _ (Finset.mem_preimage.mp ht))]
  have h_prod_S :
      (∏ k ∈ S.filter (fun k ↦ k ≠ Sum.inl ()), P (Z k ⁻¹' E k)) =
        (∏ p ∈ SY, P (Y p.1 p.2 ⁻¹' E (Sum.inr (Sum.inl p)))) *
          (∏ t ∈ Sε, P (ε t ⁻¹' E (Sum.inr (Sum.inr t)))) := by
    have hdisj : Disjoint (SY.image injY) (Sε.image injε) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨_, _, h⟩
      cases h
    have hunion : S.filter (fun k ↦ k ≠ Sum.inl ()) = (SY.image injY) ∪ (Sε.image injε) := by
      ext k
      rcases k with ⟨⟩ | (p | t) <;> simp [SY, Sε, injY, injε]
    rw [hunion, Finset.prod_union hdisj,
      Finset.prod_image hinjY.injOn, Finset.prod_image hinjε.injOn]
  by_cases h0S : Sum.inl () ∈ S
  · have hS_split : (⋂ k ∈ S, Z k ⁻¹' E k) =
        (X₀ ⁻¹' E (Sum.inl ())) ∩ (⋂ k ∈ S.filter (fun k ↦ k ≠ Sum.inl ()), Z k ⁻¹' E k) := by
      ext ω
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h _ h0S, fun k hk ↦ h k hk.1⟩,
        fun ⟨h1, h2⟩ k hk ↦ if hkeq : k = Sum.inl () then hkeq ▸ h1 else h2 k ⟨hk, hkeq⟩⟩
    have hprod_split : (∏ k ∈ S, P (Z k ⁻¹' E k)) =
        P (X₀ ⁻¹' E (Sum.inl ())) * ∏ k ∈ S.filter (fun k ↦ k ≠ Sum.inl ()), P (Z k ⁻¹' E k) := by
      rw [← Finset.mul_prod_erase S _ h0S]
      congr 2
      ext k
      simp [Finset.mem_erase, and_comm]
    rw [hS_split, h_split_noise,
      h0_noise.measure_inter_preimage_eq_mul (E (Sum.inl ())) (A_Y ×ˢ A_ε)
        (hE _ h0S) (hAY_meas.prod hAε_meas),
      h_noise_prob, hprod_split, h_prod_S]
  · have hfilt_eq : S.filter (fun k ↦ k ≠ Sum.inl ()) = S :=
      Finset.filter_true_of_mem fun k hk hkeq ↦ h0S (hkeq ▸ hk)
    rw [← hfilt_eq, h_split_noise, h_noise_prob, h_prod_S]

/-- Any `IsINAR1Process` is a homogeneous Markov chain with initial law `P.map (X 0)` and
transition kernel `inar1Kernel α μ_ε`. -/
theorem IsINAR1Process.hasLaw_markovChainLaw {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {μ_ε : Measure ℕ} [IsProbabilityMeasure μ_ε] {X : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsINAR1Process α μ_ε X P) :
    HasLaw (fun ω t ↦ X t ω) (markovChainLaw (P.map (X 0)) (inar1Kernel α μ_ε)) P := by
  obtain ⟨Y, ε, hYm, hεm, hYi, hYl, hεi, hεl, h0_noise, hYε, hrec⟩ := hX.exists_driving_noise
  have hXm : ∀ t, Measurable (X t) := by
    intro t
    induction t with
    | zero => exact hX.measurable_init
    | succ t ih =>
      have hrec_eq : X (t + 1) = fun ω ↦ binomialThinRV (X t) (Y t) ω + ε (t + 1) ω :=
        funext (hrec t)
      rw [hrec_eq]
      exact (measurable_binomialThinRV ih (hYm t)).add (hεm (t + 1))
  let Z : Unit ⊕ (ℕ × ℕ) ⊕ ℕ → Ω → ℕ := fun k ω ↦
    match k with
    | Sum.inl () => X 0 ω
    | Sum.inr (Sum.inl p) => Y p.1 p.2 ω
    | Sum.inr (Sum.inr t) => ε t ω
  have hZm : ∀ k, Measurable (Z k) := by
    rintro (⟨⟩ | (p | t))
    · exact hX.measurable_init
    · exact hYm p.1 p.2
    · exact hεm t
  have hZi : iIndepFun Z P :=
    iIndepFun_triple_family hYm hYi hεm hεi h0_noise hYε
  rw [hasLaw_markovChainLaw_iff_prefixLaw_singleton (P.map (X 0)) (inar1Kernel α μ_ε)
    (fun t ↦ (hXm t).aemeasurable)]
  intro n
  induction n with
  | zero =>
    intro w
    rw [prefixLaw_singleton_eq_measure (fun t ↦ (hXm t).aemeasurable),
      Measure.map_apply hX.measurable_init (measurableSet_singleton (w 0)),
      Fintype.prod_empty, mul_one]
    congr 1
    ext ω
    simp [Fin.forall_fin_one]
  | succ n ih =>
    intro w
    let w' : Fin (n + 1) → ℕ := fun i ↦ w i.castSucc
    let l : ℕ := w (Fin.last n).castSucc
    let k : ℕ := w (Fin.last (n + 1))
    -- Express `(X 0, ..., X n)` as a measurable function of `Z` on indices with time `< n`:
    let M : ℕ := 1 + Finset.univ.sup (fun i : Fin (n + 1) ↦ w i.castSucc)
    let S₁ : Finset (Unit ⊕ (ℕ × ℕ) ⊕ ℕ) :=
      {Sum.inl ()} ∪ ((Finset.range n ×ˢ Finset.range M).image (Sum.inr ∘ Sum.inl)) ∪
        ((Finset.range n).image (fun t ↦ Sum.inr (Sum.inr (t + 1))))
    let S₂ : Finset (Unit ⊕ (ℕ × ℕ) ⊕ ℕ) :=
      ((Finset.range l).image (fun i ↦ Sum.inr (Sum.inl (n, i)))) ∪ {Sum.inr (Sum.inr (n + 1))}
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_product, Finset.mem_range, Function.comp_apply] at hu1 hu2
      rcases hu2 with ⟨i, _, rfl⟩ | rfl
      · rcases hu1 with (h | ⟨⟨t, j⟩, ⟨ht, _⟩, h⟩) | ⟨t, _, h⟩
        · cases h
        · have ht_eq : t = n := (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).1
          omega
        · cases h
      · rcases hu1 with (h | ⟨_, _, h⟩) | ⟨t, ht, h⟩
        · cases h
        · cases h
        · have ht_eq : t + 1 = n + 1 := Sum.inr.inj (Sum.inr.inj h)
          omega
    -- Build finite-data simulator `sim : (m : ℕ) → (S₁ → ℕ) → ℕ` matching `X m` for `m ≤ n`:
    let getX0 : (S₁ → ℕ) → ℕ := fun f ↦ f ⟨Sum.inl (), by simp [S₁]⟩
    let getY : (t i : ℕ) → (S₁ → ℕ) → ℕ := fun t i f ↦
      if h : Sum.inr (Sum.inl (t, i)) ∈ S₁ then f ⟨Sum.inr (Sum.inl (t, i)), h⟩ else 0
    let getε : (t : ℕ) → (S₁ → ℕ) → ℕ := fun t f ↦
      if h : Sum.inr (Sum.inr t) ∈ S₁ then f ⟨Sum.inr (Sum.inr t), h⟩ else 0
    let sim : ℕ → (S₁ → ℕ) → ℕ :=
      Nat.rec getX0 (fun m prev f ↦ (∑ i ∈ Finset.range (prev f), getY m i f) + getε (m + 1) f)
    let res₁ : Ω → (S₁ → ℕ) := fun ω i ↦ Z i.1 ω
    let res₂ : Ω → (S₂ → ℕ) := fun ω i ↦ Z i.1 ω
    have hsim_eq : ∀ m (hm : m ≤ n) ω,
        (∀ j : Fin (m + 1), X j.1 ω = w ⟨j.1, by omega⟩) →
          sim m (res₁ ω) = X m ω := by
      intro m
      induction m with
      | zero => intro _ _ _; rfl
      | succ m ihm =>
        intro hm ω hagree
        have hprev : sim m (res₁ ω) = X m ω :=
          ihm (by omega) ω (fun j ↦ hagree j.castSucc)
        have hXm_lt : X m ω < M := by
          have hw_le : w (Fin.castSucc ⟨m, by omega⟩) ≤
              Finset.univ.sup (fun i : Fin (n + 1) ↦ w i.castSucc) :=
            Finset.le_sup (f := fun i : Fin (n + 1) ↦ w i.castSucc)
              (Finset.mem_univ (⟨m, by omega⟩ : Fin (n + 1)))
          have hXm_eq : X m ω = w (Fin.castSucc (⟨m, by omega⟩ : Fin (n + 1))) := by
            simpa using hagree (Fin.last m).castSucc
          omega
        change (∑ i ∈ Finset.range (sim m (res₁ ω)), getY m i (res₁ ω)) +
          getε (m + 1) (res₁ ω) = X (m + 1) ω
        rw [hprev, hrec m ω, binomialThinRV_def]
        congr 1
        · refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiM : i < M := (Finset.mem_range.mp hi).trans hXm_lt
          have hmem : Sum.inr (Sum.inl (m, i)) ∈ S₁ := by
            simp only [S₁, Finset.mem_union, Finset.mem_image, Finset.mem_product,
              Finset.mem_range, Function.comp_apply]
            exact Or.inl (Or.inr ⟨(m, i), ⟨by omega, hiM⟩, rfl⟩)
          simp [getY, hmem, res₁, Z]
        · have hmem : Sum.inr (Sum.inr (m + 1)) ∈ S₁ := by
            simp only [S₁, Finset.mem_union, Finset.mem_image, Finset.mem_range]
            exact Or.inr ⟨m, by omega, rfl⟩
          simp [getε, hmem, res₁, Z]
    let g₁ : (S₁ → ℕ) → (Fin (n + 1) → ℕ) := fun f j ↦ sim j.1 f
    let g₂ : (S₂ → ℕ) → ℕ := fun f ↦
      (∑ i ∈ (Finset.range l).attach,
        f ⟨Sum.inr (Sum.inl (n, i.1)), by
          simp only [S₂, Finset.mem_union, Finset.mem_image, Finset.mem_range]
          exact Or.inl ⟨i.1, Finset.mem_range.mp i.2, rfl⟩⟩) +
      f ⟨Sum.inr (Sum.inr (n + 1)), by simp [S₂]⟩
    have hg₁m : Measurable g₁ := Measurable.of_discrete
    have hg₂m : Measurable g₂ := Measurable.of_discrete
    have hind_g : IndepFun (g₁ ∘ res₁) (g₂ ∘ res₂) P :=
      (hZi.indepFun_finset S₁ S₂ hdisj hZm).comp hg₁m hg₂m
    have hg1_iff : ∀ ω, g₁ (res₁ ω) = w' ↔ ∀ j : Fin (n + 1), X j.1 ω = w' j := by
      intro ω
      constructor
      · intro hw'
        have hnat : ∀ t (ht : t < n + 1), X t ω = w' ⟨t, ht⟩ := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t iht =>
            intro ht
            rcases t with _ | t
            · have h0 := congrFun hw' 0
              simpa [g₁, sim, getX0, res₁, Z] using h0
            · have hstep := congrFun hw' ⟨t + 1, ht⟩
              have hprev_agree : ∀ j : Fin (t + 1), X j.1 ω = w ⟨j.1, by omega⟩ := fun j ↦
                iht j.1 (by omega) (by omega)
              have hsim_t := hsim_eq t (by omega) ω hprev_agree
              have hXt_lt : X t ω < M := by
                have hw_le : w (Fin.castSucc ⟨t, by omega⟩) ≤
                    Finset.univ.sup (fun i : Fin (n + 1) ↦ w i.castSucc) :=
                  Finset.le_sup (f := fun i : Fin (n + 1) ↦ w i.castSucc)
                    (Finset.mem_univ (⟨t, by omega⟩ : Fin (n + 1)))
                have hXt_eq : X t ω = w' (⟨t, by omega⟩ : Fin (n + 1)) :=
                  iht t (by omega) (by omega)
                dsimp only [w'] at hXt_eq
                omega
              have hsim_val : sim (t + 1) (res₁ ω) = X (t + 1) ω := by
                change (∑ i ∈ Finset.range (sim t (res₁ ω)), getY t i (res₁ ω)) +
                  getε (t + 1) (res₁ ω) = X (t + 1) ω
                rw [hsim_t, hrec t ω, binomialThinRV_def]
                congr 1
                · refine Finset.sum_congr rfl fun i hi ↦ ?_
                  have hiM : i < M := (Finset.mem_range.mp hi).trans hXt_lt
                  have hmem : Sum.inr (Sum.inl (t, i)) ∈ S₁ := by
                    simp only [S₁, Finset.mem_union, Finset.mem_image, Finset.mem_product,
                      Finset.mem_range, Function.comp_apply]
                    exact Or.inl (Or.inr ⟨(t, i), ⟨by omega, hiM⟩, rfl⟩)
                  simp [getY, hmem, res₁, Z]
                · have hmem : Sum.inr (Sum.inr (t + 1)) ∈ S₁ := by
                    simp only [S₁, Finset.mem_union, Finset.mem_image, Finset.mem_range]
                    exact Or.inr ⟨t, by omega, rfl⟩
                  simp [getε, hmem, res₁, Z]
              rw [← hsim_val]
              exact hstep
        exact fun j ↦ hnat j.1 j.2
      · intro hall
        ext j
        exact (hsim_eq j.1 (Nat.lt_succ_iff.mp j.2) ω fun m ↦ hall ⟨m.1, by omega⟩).trans
          (hall j)
    have hev_eq :
        {ω : Ω | ∀ i : Fin (n + 1 + 1), X i.1 ω = w i} =
          ((g₁ ∘ res₁) ⁻¹' {w'}) ∩ ((g₂ ∘ res₂) ⁻¹' {k}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Function.comp_apply]
      constructor
      · intro hall
        have hw' : g₁ (res₁ ω) = w' :=
          (hg1_iff ω).mpr fun j ↦ hall j.castSucc
        have hlast : X (n + 1) ω = k := hall (Fin.last (n + 1))
        have hprev_l : X n ω = l := hall (Fin.last n).castSucc
        have hg2 : g₂ (res₂ ω) = k := by
          dsimp only [g₂, res₂, Z]
          rw [Finset.sum_attach (Finset.range l) (fun i ↦ Y n i ω),
            ← hprev_l, ← binomialThinRV_def, ← hrec n ω, hlast]
        exact ⟨hw', hg2⟩
      · rintro ⟨hw', hk⟩
        have hall_le : ∀ j : Fin (n + 1), X j.1 ω = w j.castSucc :=
          (hg1_iff ω).mp hw'
        intro i
        refine Fin.lastCases ?_ hall_le i
        have hprev_l : X n ω = l := hall_le (Fin.last n)
        change X (n + 1) ω = k
        rw [hrec n ω, binomialThinRV_def, hprev_l]
        dsimp only [g₂, res₂, Z] at hk
        rw [Finset.sum_attach (Finset.range l) (fun i ↦ Y n i ω)] at hk
        exact hk
    have hev1 :
        (g₁ ∘ res₁) ⁻¹' {w'} = {ω : Ω | ∀ i : Fin (n + 1), X i.1 ω = w' i} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply, Set.mem_ofPred_eq]
      exact hg1_iff ω
    -- Compute the law of `g₂ ∘ res₂`:
    have hg2_law : HasLaw (g₂ ∘ res₂) (inar1Kernel α μ_ε l) P := by
      have hg2_fun : (g₂ ∘ res₂) =
          (fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω) + ε (n + 1) := by
        ext ω
        dsimp only [Function.comp_apply, Pi.add_apply, g₂, res₂, Z]
        rw [Finset.sum_attach (Finset.range l) (fun i ↦ Y n i ω)]
      rw [hg2_fun, inar1Kernel_apply, binomialThinKernel_apply hX.alpha_mem]
      have hY_row_n : iIndepFun (Y n) P :=
        hYi.precomp (g := fun i : ℕ ↦ (n, i)) (fun _ _ h ↦ (Prod.mk.inj h).2)
      have hY_n_indep : iIndepFun (fun i : Finset.range l ↦ Y n i.1) P :=
        hY_row_n.precomp (g := Subtype.val) Subtype.val_injective
      have hbin_law : HasLaw (fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω)
          (ProbabilityTheory.binomial l ⟨α, hX.alpha_mem⟩) P := by
        have hbin := iIndepFun.hasLaw_sum_bernoulli hY_n_indep (fun i ↦ hYl n i.1)
        have hsum_eq : (fun ω ↦ ∑ i : Finset.range l, Y n i.1 ω) =
            (fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω) :=
          funext fun ω ↦ Finset.sum_coe_sort (Finset.range l) (fun i ↦ Y n i ω)
        rw [← hsum_eq]
        simpa [Fintype.card_coe, Finset.card_range] using hbin
      have hmeas_sum_pi : Measurable (fun g : (ℕ × ℕ) → ℕ ↦ ∑ i ∈ Finset.range l, g (n, i)) :=
        Finset.measurable_sum (Finset.range l) (f := fun i (g : (ℕ × ℕ) → ℕ) ↦ g (n, i))
          fun i _ ↦ measurable_pi_apply (n, i)
      have hind_sum : IndepFun (fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω) (ε (n + 1)) P :=
        hYε.comp hmeas_sum_pi (measurable_pi_apply (n + 1))
      have hsum_meas : Measurable (fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω) :=
        Finset.measurable_sum _ fun i _ ↦ hYm n i
      refine ⟨(hsum_meas.add (hεm (n + 1))).aemeasurable, Measure.ext_of_singleton fun r ↦ ?_⟩
      rw [Measure.map_apply (hsum_meas.add (hεm (n + 1))) (measurableSet_singleton r),
        conv_apply_singleton]
      have hpart : ((fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω) + ε (n + 1)) ⁻¹' {r} =
          ⋃ j ∈ Finset.Iic r,
            ((fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω) ⁻¹' {j}) ∩ (ε (n + 1) ⁻¹' {r - j}) := by
        ext ω
        simp only [Pi.add_apply, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
          Finset.mem_Iic, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨_, by omega, rfl, by omega⟩, fun ⟨j, hj, h1, h2⟩ ↦ by omega⟩
      rw [hpart, measure_biUnion_finset]
      · have hsum_r : (∑' j : ℕ, μ_ε ((fun b ↦ j + b) ⁻¹' {r}) * Bin(l, ⟨α, hX.alpha_mem⟩) {j}) =
            ∑ j ∈ Finset.Iic r,
              P (((fun ω ↦ ∑ i ∈ Finset.range l, Y n i ω) ⁻¹' {j}) ∩ (ε (n + 1) ⁻¹' {r - j})) := by
          rw [tsum_eq_sum (s := Finset.Iic r)]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjr : j ≤ r := Finset.mem_Iic.mp hj
            have hpre : (fun b ↦ j + b) ⁻¹' {r} = ({r - j} : Set ℕ) := by
              ext b
              simp only [Set.mem_preimage, Set.mem_singleton_iff]
              omega
            rw [hind_sum.measure_inter_preimage_eq_mul {j} {r - j}
                (measurableSet_singleton j) (measurableSet_singleton (r - j)),
              ← Measure.map_apply hsum_meas (measurableSet_singleton j), hbin_law.map_eq,
              ← Measure.map_apply (hεm (n + 1)) (measurableSet_singleton (r - j)),
              (hεl (n + 1)).map_eq, hpre, mul_comm]
          · intro j hj
            rw [Finset.mem_Iic, not_le] at hj
            have hpre : (fun b ↦ j + b) ⁻¹' {r} = (∅ : Set ℕ) := by
              ext b
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
                iff_false]
              omega
            simp [hpre]
        exact hsum_r.symm
      · intro j₁ _ j₂ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro ω h1 h2
        exact hne (h1.1.symm.trans h2.1)
      · intro j _
        exact (hsum_meas (measurableSet_singleton j)).inter
          ((hεm (n + 1)) (measurableSet_singleton (r - j)))
    rw [prefixLaw_singleton_eq_measure (fun t ↦ (hXm t).aemeasurable), hev_eq,
      hind_g.measure_inter_preimage_eq_mul {w'} {k}
        (measurableSet_singleton w') (measurableSet_singleton k),
      hev1, ← prefixLaw_singleton_eq_measure (fun t ↦ (hXm t).aemeasurable), ih w']
    have hmap_g2 : P.map (g₂ ∘ res₂) = inar1Kernel α μ_ε l := hg2_law.map_eq
    have hmeas_res2 : Measurable res₂ := Measurable.of_eval fun i : S₂ ↦ hZm i.1
    rw [← Measure.map_apply (Measurable.of_discrete.comp hmeas_res2)
      (measurableSet_singleton k), hmap_g2, Fin.prod_univ_castSucc, mul_assoc]
    rfl

/-- One-step PGF evolution for an INAR(1) process (`\label{func_eq}` pre-stationary):
`pgf (X (t + 1)) P z = pgf (X t) P (1 - α + α * z) * pgf id μ_ε z` for `|z| ≤ 1`. -/
theorem IsINAR1Process.pgf_succ {Ω : Type*} [MeasurableSpace Ω] {α : ℝ}
    {μ_ε : Measure ℕ} [IsProbabilityMeasure μ_ε] {X : ℕ → Ω → ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : IsINAR1Process α μ_ε X P) (t : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    pgf (X (t + 1)) P z = pgf (X t) P (1 - α + α * z) * pgf id μ_ε z := by
  have hpath := hX.hasLaw_markovChainLaw
  have ht := hpath.eval_markovChainLaw (P.map (X 0)) (inar1Kernel α μ_ε) t
  have hts := hpath.eval_markovChainLaw (P.map (X 0)) (inar1Kernel α μ_ε) (t + 1)
  rw [← pgf_map hts.aemeasurable, hts.map_eq, pow_succ']
  change pgf id (((inar1Kernel α μ_ε) ∘ₖ (inar1Kernel α μ_ε ^ t)) ∘ₘ Measure.map (X 0) P) z = _
  rw [← Measure.comp_assoc, ← ht.map_eq, pgf_comp_inar1Kernel hX.alpha_mem _ μ_ε hz,
    pgf_map ht.aemeasurable]

/-- If the PGFs of two probability measures `μ_X, μ_ε` satisfy the functional equation
`pgf id μ_X z = pgf id μ_X (1 - α + α * z) * pgf id μ_ε z` on `[0, 1]` (`\label{func_eq}`),
then `μ_X` is an invariant measure for `inar1Kernel α μ_ε`. -/
theorem inar1Kernel_invariant_of_pgf_eq {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ_X μ_ε : Measure ℕ) [IsProbabilityMeasure μ_X] [IsProbabilityMeasure μ_ε]
    (hfunc : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      pgf id μ_X z = pgf id μ_X (1 - α + α * z) * pgf id μ_ε z) :
    (inar1Kernel α μ_ε).Invariant μ_X := by
  rw [Kernel.Invariant]
  refine measure_eq_of_pgf_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)]
    with z hz
  by_cases hz0 : 0 ≤ z
  · have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
    rw [pgf_comp_inar1Kernel hα μ_X μ_ε hz1, hfunc z ⟨hz0, hz.2.le⟩]
  · -- Analyticity on `(-1, 1)` extends equality from `[0, 1)` to `(-1, 1)`:
    have hEq_Ioo :
        Set.EqOn (pgf id ((inar1Kernel α μ_ε) ∘ₘ μ_X)) (pgf id μ_X) (Set.Ioo (-1) 1) := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq
        (analyticOnNhd_pgf _) (analyticOnNhd_pgf μ_X) isPreconnected_Ioo
        (z₀ := 0) (Set.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩) ?_
      rw [Filter.frequently_iff]
      intro U hU
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
      let w : ℝ := min (1 / 2) (δ / 2)
      have hw_pos : 0 < w := lt_min (by norm_num) (half_pos hδ)
      have hw_lt : w < 1 := (min_le_left _ _).trans_lt (by norm_num)
      refine ⟨w, hball ⟨?_, hw_pos.ne'⟩, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg hw_pos.le]
        exact (min_le_right _ _).trans_lt (half_lt_self hδ)
      · have hw1 : |w| ≤ 1 := abs_le.mpr ⟨by linarith, hw_lt.le⟩
        rw [pgf_comp_inar1Kernel hα μ_X μ_ε hw1, hfunc w ⟨hw_pos.le, hw_lt.le⟩]
    exact hEq_Ioo hz

private lemma iIndepFun_eval_infinitePi {ι : Type*} (μ : ι → Measure ℕ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    iIndepFun (fun (i : ι) (x : ι → ℕ) ↦ x i) (Measure.infinitePi μ) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S E hE
  have hpi : (⋂ i ∈ S, (fun x : ι → ℕ ↦ x i) ⁻¹' E i) = (S : Set ι).pi E := by
    ext x
    simp
  rw [hpi, Measure.infinitePi_pi μ (fun i hi ↦ hE i hi)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply (measurable_pi_apply i) (hE i hi), Measure.infinitePi_map_eval]

/-- **Proposition 1** (`main.tex` lines 157–161): Let `α ∈ (0, 1)` and let `μ_X, μ_ε` be
probability measures on `ℕ` whose PGFs satisfy
`pgf id μ_X z = pgf id μ_X (1 - α + α * z) * pgf id μ_ε z`
for `z ∈ [0, 1]` (`\label{func_eq}`). Then:
1. The canonical Markov chain law `markovChainLaw μ_X (inar1Kernel α μ_ε)` on `ℕ → ℕ` is
   strictly stationary (`MeasurePreserving (shift ℕ)`) with marginal `μ_X` at every time `t`.
2. There exists a probability space `(Ω, P)` and a process `X : ℕ → Ω → ℕ` satisfying the
   explicit INAR(1) stochastic recurrence `IsINAR1Process α μ_ε X P` with stationary marginal law
   `HasLaw (X t) μ_X P` for every `t : ℕ`. -/
theorem proposition_1_stationary_inar1 {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ_X μ_ε : Measure ℕ) [IsProbabilityMeasure μ_X] [IsProbabilityMeasure μ_ε]
    (hfunc : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      pgf id μ_X z = pgf id μ_X (1 - α + α * z) * pgf id μ_ε z) :
    MeasurePreserving (shift ℕ) (markovChainLaw μ_X (inar1Kernel α μ_ε))
      (markovChainLaw μ_X (inar1Kernel α μ_ε)) ∧
    (∀ t : ℕ, (markovChainLaw μ_X (inar1Kernel α μ_ε)).map (fun x : ℕ → ℕ ↦ x t) = μ_X) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℕ → Ω → ℕ),
      IsProbabilityMeasure P ∧ IsINAR1Process α μ_ε X P ∧ ∀ t : ℕ, HasLaw (X t) μ_X P := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have hinv := inar1Kernel_invariant_of_pgf_eq hα μ_X μ_ε hfunc
  have hmp := hinv.measurePreserving_shift_markovChainLaw
  have hmarg : ∀ t : ℕ,
      (markovChainLaw μ_X (inar1Kernel α μ_ε)).map (fun x : ℕ → ℕ ↦ x t) = μ_X := by
    intro t
    induction t with
    | zero => exact markovChainLaw_map_eval_zero μ_X (inar1Kernel α μ_ε)
    | succ t ih =>
      rw [markovChainLaw_map_eval_succ, ih, hinv.def]
  -- Construct an explicit probability space carrying `(X 0, Y, ε)`:
  let Ω := ℕ × ((ℕ × ℕ) → ℕ) × (ℕ → ℕ)
  let PY : Measure ((ℕ × ℕ) → ℕ) :=
    Measure.infinitePi fun _ : ℕ × ℕ ↦ bernoulliMeasure (1 : ℕ) 0 ⟨α, hα⟩
  let Pε : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ μ_ε
  let P : Measure Ω := μ_X.prod (PY.prod Pε)
  have _ : IsProbabilityMeasure PY := inferInstance
  have _ : IsProbabilityMeasure Pε := inferInstance
  have _ : IsProbabilityMeasure (PY.prod Pε) := inferInstance
  have _ : IsProbabilityMeasure P := inferInstance
  let Y : ℕ → ℕ → Ω → ℕ := fun t i ω ↦ ω.2.1 (t, i)
  let ε : ℕ → Ω → ℕ := fun t ω ↦ ω.2.2 t
  let X : ℕ → Ω → ℕ :=
    Nat.rec (fun ω ↦ ω.1) (fun t X_t ω ↦ binomialThinRV X_t (Y t) ω + ε (t + 1) ω)
  have hX0_meas : Measurable (X 0) := measurable_fst
  have hYm : ∀ t i, Measurable (Y t i) := fun t i ↦
    (measurable_pi_apply (t, i)).comp (measurable_fst.comp measurable_snd)
  have hεm : ∀ t, Measurable (ε t) := fun t ↦
    (measurable_pi_apply t).comp (measurable_snd.comp measurable_snd)
  have hYl : ∀ t i, HasLaw (Y t i) (bernoulliMeasure (1 : ℕ) 0 ⟨α, hα⟩) P := by
    intro t i
    refine ⟨(hYm t i).aemeasurable, ?_⟩
    have hfn : Y t i = (fun u : (ℕ × ℕ) → ℕ ↦ u (t, i)) ∘ Prod.fst ∘ Prod.snd := rfl
    rw [hfn, ← Measure.map_map (measurable_pi_apply (t, i))
        (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd]
    dsimp only [P]
    rw [Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hεl : ∀ t, HasLaw (ε t) μ_ε P := by
    intro t
    refine ⟨(hεm t).aemeasurable, ?_⟩
    have hfn : ε t = (fun v : ℕ → ℕ ↦ v t) ∘ Prod.snd ∘ Prod.snd := rfl
    rw [hfn, ← Measure.map_map (measurable_pi_apply t)
        (measurable_snd.comp measurable_snd),
      ← Measure.map_map measurable_snd measurable_snd]
    dsimp only [P]
    rw [Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hYi : iIndepFun (fun p : ℕ × ℕ ↦ Y p.1 p.2) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S E hE
    have hpre : (⋂ p ∈ S, Y p.1 p.2 ⁻¹' E p) =
        (Prod.fst ∘ Prod.snd) ⁻¹' ((S : Set (ℕ × ℕ)).pi E) := by
      ext ω
      simp [Y]
    rw [hpre, ← Measure.map_apply (measurable_fst.comp measurable_snd)
        (MeasurableSet.pi S.countable_toSet hE),
      ← Measure.map_map measurable_fst measurable_snd]
    dsimp only [P]
    rw [Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_fst_prod, measure_univ, one_smul,
      Measure.infinitePi_pi _ (fun p hp ↦ hE p hp)]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [← Measure.map_apply (hYm p.1 p.2) (hE p hp), (hYl p.1 p.2).map_eq]
  have hεi : iIndepFun ε P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S E hE
    have hpre : (⋂ t ∈ S, ε t ⁻¹' E t) =
        (Prod.snd ∘ Prod.snd) ⁻¹' ((S : Set ℕ).pi E) := by
      ext ω
      simp [ε]
    rw [hpre, ← Measure.map_apply (measurable_snd.comp measurable_snd)
        (MeasurableSet.pi S.countable_toSet hE),
      ← Measure.map_map measurable_snd measurable_snd]
    dsimp only [P]
    rw [Measure.map_snd_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul,
      Measure.infinitePi_pi _ (fun t ht ↦ hE t ht)]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    rw [← Measure.map_apply (hεm t) (hE t ht), (hεl t).map_eq]
  have h0_noise : IndepFun (X 0) (fun ω ↦ (fun p : ℕ × ℕ ↦ Y p.1 p.2 ω, fun t ↦ ε t ω)) P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hYε : IndepFun (fun ω (p : ℕ × ℕ) ↦ Y p.1 p.2 ω) (fun ω (t : ℕ) ↦ ε t ω) P := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    have hpre : ((fun ω (p : ℕ × ℕ) ↦ Y p.1 p.2 ω) ⁻¹' A) ∩
        ((fun ω (t : ℕ) ↦ ε t ω) ⁻¹' B) = Prod.snd ⁻¹' (A ×ˢ B) := by
      ext ω
      simp [Y, ε]
    have hpreA : (fun ω (p : ℕ × ℕ) ↦ Y p.1 p.2 ω) ⁻¹' A =
        Prod.snd ⁻¹' (Prod.fst ⁻¹' A) := rfl
    have hpreB : (fun ω (t : ℕ) ↦ ε t ω) ⁻¹' B =
        Prod.snd ⁻¹' (Prod.snd ⁻¹' B) := rfl
    rw [hpre, hpreA, hpreB,
      ← Measure.map_apply measurable_snd (hA.prod hB),
      ← Measure.map_apply measurable_snd (measurable_fst hA),
      ← Measure.map_apply measurable_snd (measurable_snd hB)]
    dsimp only [P]
    rw [Measure.map_snd_prod, measure_univ, one_smul, Measure.prod_prod,
      ← Measure.map_apply measurable_fst hA, ← Measure.map_apply measurable_snd hB,
      Measure.map_fst_prod, measure_univ, one_smul,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hinar : IsINAR1Process α μ_ε X P :=
    ⟨hα, inferInstance, hX0_meas,
      ⟨Y, ε, hYm, hεm, hYi, hYl, hεi, hεl, h0_noise, hYε, fun _ _ ↦ rfl⟩⟩
  refine ⟨hmp, hmarg, Ω, inferInstance, P, X, inferInstance, hinar, fun t ↦ ?_⟩
  have hpath := hinar.hasLaw_markovChainLaw
  have hX0_map : P.map (X 0) = μ_X := by
    change Measure.map Prod.fst (μ_X.prod (PY.prod Pε)) = μ_X
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have ht_law := hpath.eval_markovChainLaw (P.map (X 0)) (inar1Kernel α μ_ε) t
  rw [hX0_map, ← Measure.markovChainLaw_map_eval] at ht_law
  simpa [hmarg t] using ht_law

/-- Accumulated $k$-step innovation law (`\label{inar1_eq2}`):
`μ_ε^{(0)} ∗ μ_ε^{(1)} ∗ ⋯ ∗ μ_ε^{(k - 1)}` where
`μ_ε^{(i)} = (binomialThinKernel (α ^ i)) ∘ₘ μ_ε`. -/
noncomputable def kStepInnovationLaw (α : ℝ) (μ_ε : Measure ℕ) : ℕ → Measure ℕ
  | 0 => Measure.dirac 0
  | k + 1 => (kStepInnovationLaw α μ_ε k) ∗ ((binomialThinKernel (α ^ k)) ∘ₘ μ_ε)

@[simp, grind =]
theorem kStepInnovationLaw_zero (α : ℝ) (μ_ε : Measure ℕ) :
    kStepInnovationLaw α μ_ε 0 = Measure.dirac 0 :=
  rfl

@[simp, grind =]
theorem kStepInnovationLaw_succ (α : ℝ) (μ_ε : Measure ℕ) (k : ℕ) :
    kStepInnovationLaw α μ_ε (k + 1) =
      (kStepInnovationLaw α μ_ε k) ∗ ((binomialThinKernel (α ^ k)) ∘ₘ μ_ε) :=
  rfl

instance instIsProbabilityMeasureKStepInnovationLaw (α : ℝ) (μ_ε : Measure ℕ)
    [IsProbabilityMeasure μ_ε] (k : ℕ) :
    IsProbabilityMeasure (kStepInnovationLaw α μ_ε k) := by
  induction k with
  | zero =>
    rw [kStepInnovationLaw_zero]
    infer_instance
  | succ k ih =>
    rw [kStepInnovationLaw_succ]
    infer_instance

/-- Probability generating function of `kStepInnovationLaw α μ_ε k` on `[-1, 1]`:
`pgf id (kStepInnovationLaw α μ_ε k) z =
  ∏ i ∈ Finset.range k, pgf id μ_ε (1 - α ^ i + α ^ i * z)`. -/
theorem pgf_kStepInnovationLaw {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ_ε : Measure ℕ) [IsProbabilityMeasure μ_ε] (k : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (kStepInnovationLaw α μ_ε k) z =
      ∏ i ∈ Finset.range k, pgf id μ_ε (1 - α ^ i + α ^ i * z) := by
  induction k with
  | zero => simp [pgf_def]
  | succ k ih =>
    have hαk : α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα.1 k, pow_le_one₀ hα.1 hα.2⟩
    rw [kStepInnovationLaw_succ, Measure.pgf_conv_of_abs_le_one _ _ hz, ih,
      pgf_comp_binomialThinKernel hαk μ_ε hz, Finset.prod_range_succ]

private instance instIsMarkovKernelPow (κ : Kernel ℕ ℕ) [IsMarkovKernel κ] (k : ℕ) :
    IsMarkovKernel (κ ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    change IsMarkovKernel Kernel.id
    infer_instance
  | succ k ih =>
    rw [Kernel.pow_add, pow_one]
    infer_instance

/-- $k$-step transition kernel representation of an INAR(1) process (`\label{inar1_eq2}`):
`((inar1Kernel α μ_ε) ^ k) n = (binomialThinKernel (α ^ k) n) ∗ kStepInnovationLaw α μ_ε k`. -/
theorem inar1Kernel_pow_apply {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ_ε : Measure ℕ) [IsProbabilityMeasure μ_ε] (k n : ℕ) :
    ((inar1Kernel α μ_ε) ^ k) n =
      (binomialThinKernel (α ^ k) n) ∗ kStepInnovationLaw α μ_ε k := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero]
    have h1n : (1 : Kernel ℕ ℕ) n = Measure.dirac n := Kernel.id_apply n
    rw [h1n, pow_zero, binomialThinKernel_one_param,
      kStepInnovationLaw_zero, Measure.conv_dirac_zero]
  | succ k ih =>
    have hαk : α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα.1 k, pow_le_one₀ hα.1 hα.2⟩
    have hαsk : α ^ (k + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨pow_nonneg hα.1 (k + 1), pow_le_one₀ hα.1 hα.2⟩
    rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
    refine measure_eq_of_pgf_eqOn fun z hz ↦ ?_
    have hz1 : |z| ≤ 1 := abs_le.mpr ⟨hz.1.le, hz.2.le⟩
    have h1zk : |1 - α ^ k + α ^ k * z| ≤ 1 := by
      rcases abs_le.mp hz1 with ⟨hz1', hz2'⟩
      exact abs_le.mpr ⟨by nlinarith [hαk.1, hαk.2], by nlinarith [hαk.1, hαk.2]⟩
    let κk : Kernel ℕ ℕ := (inar1Kernel α μ_ε) ^ k
    have hlhs : pgf id ((inar1Kernel α μ_ε n).bind κk) z =
        pgf id (inar1Kernel α μ_ε n) (1 - α ^ k + α ^ k * z) *
          pgf id (kStepInnovationLaw α μ_ε k) z := by
      have hsum_meas : κk ∘ₘ (inar1Kernel α μ_ε n) =
          Measure.sum (fun m : ℕ ↦ (inar1Kernel α μ_ε n) {m} • κk m) :=
        Measure.comp_eq_sum_of_countable
      have hint := integrable_pow_of_abs_le_one (μ := κk ∘ₘ (inar1Kernel α μ_ε n))
        aemeasurable_id hz1
      simp only [id_eq] at hint
      rw [pgf_def]
      dsimp only [id_eq]
      rw [hsum_meas] at hint ⊢
      rw [integral_sum_measure hint]
      simp only [integral_smul_measure, smul_eq_mul]
      have hterm : ∀ m : ℕ,
          ((inar1Kernel α μ_ε n) {m}).toReal * ∫ r : ℕ, z ^ r ∂(κk m) =
            (((inar1Kernel α μ_ε n) {m}).toReal * (1 - α ^ k + α ^ k * z) ^ m) *
              pgf id (kStepInnovationLaw α μ_ε k) z := by
        intro m
        have ihm : κk m = (binomialThinKernel (α ^ k) m) ∗ kStepInnovationLaw α μ_ε k := ih m
        have hpgf_conv :
            ∫ r : ℕ, z ^ r ∂((binomialThinKernel (α ^ k) m) ∗ kStepInnovationLaw α μ_ε k) =
              (1 - α ^ k + α ^ k * z) ^ m * pgf id (kStepInnovationLaw α μ_ε k) z := by
          have h1 := Measure.pgf_conv_of_abs_le_one
            (binomialThinKernel (α ^ k) m) (kStepInnovationLaw α μ_ε k) hz1
          rw [pgf_def, pgf_def, pgf_def] at h1
          dsimp only [id_eq] at h1
          rw [h1, binomialThinKernel_apply hαk]
          have hbin : ∫ ω : ℕ, z ^ ω ∂Bin(m, ⟨α ^ k, hαk⟩) = (1 - α ^ k + α ^ k * z) ^ m := by
            simpa [pgf_def] using pgf_binomial m ⟨α ^ k, hαk⟩ z
          rw [hbin, pgf_def]
          dsimp only [id_eq]
        rw [ihm, hpgf_conv]
        ring
      simp_rw [hterm]
      rw [tsum_mul_right]
      simp_rw [← measureReal_def]
      rw [(hasSum_pgf (inar1Kernel α μ_ε n) h1zk).tsum_eq]
    rw [hlhs, inar1Kernel_apply, Measure.pgf_conv_of_abs_le_one _ _ h1zk,
      binomialThinKernel_apply hα, pgf_binomial,
      Measure.pgf_conv_of_abs_le_one _ _ hz1, binomialThinKernel_apply hαsk, pgf_binomial,
      kStepInnovationLaw_succ, Measure.pgf_conv_of_abs_le_one _ _ hz1,
      pgf_comp_binomialThinKernel hαk μ_ε hz1]
    dsimp only
    have hlin : 1 - α + α * (1 - α ^ k + α ^ k * z) =
        1 - α ^ (k + 1) + α ^ (k + 1) * z := by
      rw [pow_succ']
      ring
    rw [hlin]
    ring

/-- Conditional $k$-step probability generating function given `X_t = n` (`\label{k_step_pgf}`):
`pgf id (((inar1Kernel α μ_ε) ^ k) n) z =
  (1 - α ^ k + α ^ k * z) ^ n * ∏ i ∈ Finset.range k, pgf id μ_ε (1 - α ^ i + α ^ i * z)`. -/
theorem pgf_inar1Kernel_pow_apply {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (μ_ε : Measure ℕ) [IsProbabilityMeasure μ_ε] (k n : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    pgf id (((inar1Kernel α μ_ε) ^ k) n) z =
      (1 - α ^ k + α ^ k * z) ^ n *
        ∏ i ∈ Finset.range k, pgf id μ_ε (1 - α ^ i + α ^ i * z) := by
  have hαk : α ^ k ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hα.1 k, pow_le_one₀ hα.1 hα.2⟩
  rw [inar1Kernel_pow_apply hα μ_ε k n, Measure.pgf_conv_of_abs_le_one _ _ hz,
    binomialThinKernel_apply hαk, pgf_binomial, pgf_kStepInnovationLaw hα μ_ε k hz]

end INAR1Process

end Papers.arxiv_2103_10471
