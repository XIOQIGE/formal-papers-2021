module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.ParisiPrinciple
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Independence.InfinitePi

/-!
# Counterexamples Refuting Two Source Claims (`README.md#formalization-notes`)

Public, standard-Lean-axioms disproofs of two false claims in
`main.tex` (`arXiv:2106.07279v1`):

1. **Normalization mismatch at `\phi = 0`** (`main.tex` lines 242-259, 650-655, 705; eqs. (2.11),
   (2.14), (2.15), (4.9)):
   `P^T(m)` omits the `- log 2` normalization offset required by `2^{-N}` in `Z_N` (`(2.6)`) and
   `Z_N^T` (`(2.10)`). Consequently `chainGibbsValue n μ T 0 = 0` and `gibbsValue n μ 0 = 0`,
   whereas `inf_{m ∈ Δ} P^T(m) = log 2 ≠ 0` and `inf_T inf_{m ∈ Δ} P^T(m) = log 2 ≠ 0`.
2. **Broken implication in Case 2** (`main.tex` lines 789-807):
   Positive derivative `\partial_k P^T(m*) > 0` at a minimizing chain `T` and minimizer `m*` only
   forces constancy back to the left endpoint `l` of the flat block containing `k`, not all the way
   to `l = 0` (`m*_0 = ... = m*_k`). For `n = 3`, `T = canonicalChain 3`, symmetric `{0, 1}`
   Bernoulli disorder, and an explicit bounded continuous `φ` tilting only `{0}` and `{0, 1, 2}`,
   `T` minimizes `chainGibbsValue`, `m* = (1/2, 3/4, 3/4)` minimizes `parisiFunctional`,
   `\partial_2 P^T(m*) > 0`, yet `m*_0 = 1/2 ≠ 3/4 = m*_1`.

## Main declarations

- `parisiFunctional_zero_eq`, `chainGibbsValue_zero_eq`, `gibbsValue_zero_eq`: exact evaluation
  at `φ = 0`.
- `parisiFunctional_zero_ne_chainGibbsValue`, `parisiFunctional_zero_ne_gibbsValue`: disproofs of
  the unnormalized Parisi formulas (`(2.15)`, `(4.2)`, `(2.16)`, `(4.3)`, `(4.9)`).
- `exists_minChain_minimizer_pos_deriv_not_all_eq`: disproof of `\label{second_case}` /
  `\label{impli_basta}` under all minimizing-chain and minimizer hypotheses.
- `exists_isDisorderLaw`, `exists_isChainDisorderLaw`: canonical infinite-product witnesses
  showing `IsDisorderLaw` and `IsChainDisorderLaw` are inhabited for every `(n, S, μ, T)`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ProbabilityTheory ENNReal NNReal BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Erratum 1: Unnormalized `parisiFunctional` at `\phi = 0` -/

section ZeroNormalizationErratum

private theorem parisiPhi_zero_fun {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    ∀ (r : ℕ) (l : Fin (n + 1)), n - l.1 = r → ∀ x : PSet n → S,
      parisiPhi μ T m (0 : (PSet n → S) →ᵇ ℝ) l x = 0
  | 0, l, hl, x => by
    have hle : l = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega); subst hle
    simp [parisiPhi_last]
  | r + 1, l, hl, x => by
    have hln : l.1 < n := by omega
    let k : Fin n := ⟨l.1, hln⟩
    have hk : k.castSucc = l := Fin.ext rfl
    have ih : ∀ y : levelSet T k → S,
        parisiPhi μ T m (0 : (PSet n → S) →ᵇ ℝ) k.succ (patchCoord (levelSet T k) x y) = 0 :=
      fun y ↦ parisiPhi_zero_fun μ T hm r k.succ (by simp [k]; omega) _
    rw [← hk, parisiPhi_castSucc]
    simp_rw [ih, mul_zero, Real.exp_zero]
    rw [integral_const, probReal_univ, one_smul, Real.log_one, mul_zero]

/-- Explicit formula for `parisiFunctional` at `\phi = 0`. -/
theorem parisiFunctional_zero_eq {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : PSet n → ProbabilityMeasure S) (T : Chain n)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) :
    parisiFunctional n μ T m (0 : (PSet n → S) →ᵇ ℝ) =
      (Real.log 2 / (n : ℝ)) * (∑ k : Fin n, (m k)⁻¹) := by
  obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure (productPSet μ : Measure (PSet n → S))
  rw [parisiFunctional_def, parisiPhiZero_eq_parisiPhi μ T m 0 x,
    parisiPhi_zero_fun μ T hm n 0 (by simp) x, add_zero]

private theorem parisiFunctional_zero_ge_log_two {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) {m : Fin n → ℝ} (hm : m ∈ parisiSimplex n) :
    Real.log 2 ≤ parisiFunctional n μ T m (0 : (PSet n → S) →ᵇ ℝ) := by
  obtain ⟨hm_pos, _, hm_le1⟩ := mem_parisiSimplex.1 hm
  rw [parisiFunctional_zero_eq μ T hm_pos]
  have hsum : (n : ℝ) ≤ ∑ k : Fin n, (m k)⁻¹ := by
    have h := Finset.sum_le_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin n))) ↦
      (one_le_inv₀ (hm_pos k)).2 (hm_le1 k)
    simpa using h
  have hlog : 0 ≤ Real.log 2 / (n : ℝ) :=
    div_nonneg (Real.log_nonneg one_le_two) (Nat.cast_nonneg n)
  have hmul := mul_le_mul_of_nonneg_left hsum hlog
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rwa [div_mul_cancel₀ _ hn0] at hmul

private theorem parisiFunctional_zero_ones {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    parisiFunctional n μ T (fun _ ↦ 1) (0 : (PSet n → S) →ᵇ ℝ) = Real.log 2 := by
  rw [parisiFunctional_zero_eq μ T (fun _ ↦ one_pos)]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [hn0]

/-- Infimum of the unnormalized Parisi functional at `\phi = 0` equals `\log 2`. -/
theorem sInf_parisiFunctional_zero {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (hn : 0 < n) (μ : PSet n → ProbabilityMeasure S)
    (T : Chain n) :
    sInf ((fun m ↦ parisiFunctional n μ T m (0 : (PSet n → S) →ᵇ ℝ)) '' parisiSimplex n) =
      Real.log 2 := by
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨Real.log 2, ?_⟩ ⟨_, ones_mem_parisiSimplex n,
      parisiFunctional_zero_ones hn μ T⟩
    rintro _ ⟨m, hm, rfl⟩
    exact parisiFunctional_zero_ge_log_two hn μ T hm
  · refine le_csInf ⟨_, ⟨_, ones_mem_parisiSimplex n, parisiFunctional_zero_ones hn μ T⟩⟩ ?_
    rintro _ ⟨m, hm, rfl⟩
    exact parisiFunctional_zero_ge_log_two hn μ T hm

/-- At `\phi = 0`, `chainGibbsValue n μ T 0 = 0` for every chain `T`. -/
theorem chainGibbsValue_zero_eq {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (hn : 0 < n) (μ : PSet n → ProbabilityMeasure S)
    (T : Chain n) :
    chainGibbsValue n μ T (0 : (PSet n → S) →ᵇ ℝ) = 0 := by
  rw [chainGibbsValue_eq_sInf_normalizedParisiFunctional μ T hn 0]
  refine le_antisymm ?_ ?_
  · refine csInf_le ⟨0, ?_⟩ ⟨fun _ ↦ 1, ones_mem_parisiSimplex n, ?_⟩
    · rintro _ ⟨m, hm, rfl⟩
      dsimp only
      rw [normalizedParisiFunctional_def]
      linarith [parisiFunctional_zero_ge_log_two hn μ T hm]
    · dsimp only
      rw [normalizedParisiFunctional_def, parisiFunctional_zero_ones hn μ T, sub_self]
  · refine le_csInf ⟨0, ⟨fun _ ↦ 1, ones_mem_parisiSimplex n, ?_⟩⟩ ?_
    · dsimp only
      rw [normalizedParisiFunctional_def, parisiFunctional_zero_ones hn μ T, sub_self]
    · rintro _ ⟨m, hm, rfl⟩
      dsimp only
      rw [normalizedParisiFunctional_def]
      linarith [parisiFunctional_zero_ge_log_two hn μ T hm]

/-- At `\phi = 0`, `gibbsValue n μ 0 = 0`. -/
theorem gibbsValue_zero_eq {n : ℕ} {S : Type*} [TopologicalSpace S] [PolishSpace S]
    [MeasurableSpace S] [BorelSpace S] (hn : 0 < n) (μ : PSet n → ProbabilityMeasure S) :
    gibbsValue n μ (0 : (PSet n → S) →ᵇ ℝ) = 0 := by
  rw [gibbsValue_eq_iInf_chainGibbsValue hn μ 0]
  simp [chainGibbsValue_zero_eq hn μ]

/-- Disproof of `main.tex` eqs. (2.15), (4.2) at `\phi = 0` (`README.md#formalization-notes` Erratum
1):
the unnormalized Parisi infimum equals `\log 2`, whereas `chainGibbsValue n μ T 0 = 0`. -/
theorem parisiFunctional_zero_ne_chainGibbsValue {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    chainGibbsValue n μ T (0 : (PSet n → S) →ᵇ ℝ) ≠
      sInf ((fun m ↦ parisiFunctional n μ T m (0 : (PSet n → S) →ᵇ ℝ)) '' parisiSimplex n) := by
  rw [chainGibbsValue_zero_eq hn μ T, sInf_parisiFunctional_zero hn μ T]
  exact (Real.log_pos one_lt_two).ne

/-- Disproof of `main.tex` eqs. (2.16), (4.3), (4.9) at `\phi = 0` (`README.md#formalization-notes`
Erratum 1):
the unnormalized double infimum equals `\log 2`, whereas `gibbsValue n μ 0 = 0`. -/
theorem parisiFunctional_zero_ne_gibbsValue {n : ℕ} {S : Type*} [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) :
    gibbsValue n μ (0 : (PSet n → S) →ᵇ ℝ) ≠
      ⨅ T : Chain n,
        sInf ((fun m ↦ parisiFunctional n μ T m (0 : (PSet n → S) →ᵇ ℝ)) '' parisiSimplex n) := by
  rw [gibbsValue_zero_eq hn μ]
  simp_rw [sInf_parisiFunctional_zero hn μ, ciInf_const]
  exact (Real.log_pos one_lt_two).ne

end ZeroNormalizationErratum

/-! ### 2. Erratum 2: Counterexample to `\label{second_case}` (`main.tex` lines 789-807) -/

section SecondCaseErratum

private def diracProb (a : ℝ) : ProbabilityMeasure ℝ :=
  ⟨Measure.dirac a, Measure.dirac.isProbabilityMeasure⟩

private def bernHalf : ProbabilityMeasure ℝ :=
  mixProbMeasure (1 / 2) (by norm_num) (by norm_num) (diracProb 0) (diracProb 1)

private theorem integral_bernHalf (f : ℝ → ℝ) :
    ∫ t, f t ∂(bernHalf : Measure ℝ) = (1 / 2) * f 0 + (1 / 2) * f 1 := by
  have hc1 : NNReal.mk (1 - (1 / 2 : ℝ)) (by norm_num) = (1 / 2 : ℝ≥0) := by
    apply NNReal.eq; norm_num
  have hc2 : NNReal.mk (1 / 2 : ℝ) (by norm_num) = (1 / 2 : ℝ≥0) := by
    apply NNReal.eq; norm_num
  have hmeas : (bernHalf : Measure ℝ) =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ) +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : ℝ) := by
    rw [bernHalf, toMeasure_mixProbMeasure, hc1, hc2, ← Measure.coe_nnreal_smul,
      ← Measure.coe_nnreal_smul]
    rfl
  have hi0 : Integrable f (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (0 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  have hi1 : Integrable f (((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
  rw [hmeas, integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat]
  ring

private def clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)

private theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private theorem clamp01_zero : clamp01 0 = 0 := by norm_num [clamp01]

private theorem clamp01_one : clamp01 1 = 1 := by norm_num [clamp01]

private theorem clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left 0 _

private theorem clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 t)

private def bernKL (u : ℝ) : ℝ :=
  u * (Real.exp u / (1 + Real.exp u)) - Real.log ((1 + Real.exp u) / 2)

private theorem continuous_bernKL : Continuous bernKL :=
  (continuous_id.mul (Real.continuous_exp.div (continuous_const.add Real.continuous_exp)
    fun x ↦ (add_pos one_pos (Real.exp_pos x)).ne')).sub
    ((Real.continuous_exp.const_add 1 |>.div_const 2).log fun x ↦
      (div_pos (add_pos one_pos (Real.exp_pos x)) two_pos).ne')

private theorem bernKL_zero : bernKL 0 = 0 := by simp [bernKL]

private theorem bernKL_five_gt : (2 / 3 : ℝ) * Real.log 2 < bernKL 5 := by
  have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg zero_le_one 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_pow,
      Nat.factorial] at h
    linarith
  have hexp5 : (3125 / 32 : ℝ) ≤ Real.exp 5 := by
    have h1 : (5 / 2 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) hexp1 5
    have h2 : (Real.exp 1) ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith
  have hexp_neg5 : Real.exp (-5) ≤ 32 / 3125 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 5) (by norm_num)]
    linarith
  have hlog_neg5 : Real.log (1 + Real.exp (-5)) ≤ Real.exp (-5) := by
    have h := Real.log_le_sub_one_of_pos (add_pos one_pos (Real.exp_pos (-5)))
    linarith
  have hlog_eq : Real.log ((1 + Real.exp 5) / 2) =
      5 + Real.log (1 + Real.exp (-5)) - Real.log 2 := by
    have hid : (1 + Real.exp 5) / 2 = Real.exp 5 * ((1 + Real.exp (-5)) / 2) := by
      have hmul : Real.exp 5 * Real.exp (-5) = 1 := by rw [← Real.exp_add]; simp
      linarith [mul_add (Real.exp 5) 1 (Real.exp (-5))]
    rw [hid, Real.log_mul (Real.exp_pos 5).ne'
        (div_pos (add_pos one_pos (Real.exp_pos (-5))) two_pos).ne',
      Real.log_div (add_pos one_pos (Real.exp_pos (-5))).ne' two_pos.ne', Real.log_exp]
    ring
  have hfrac_eq : 5 * (Real.exp 5 / (1 + Real.exp 5)) = 5 - 5 / (1 + Real.exp 5) := by
    have hne : 1 + Real.exp 5 ≠ 0 := (add_pos one_pos (Real.exp_pos 5)).ne'
    field_simp; ring
  have hfrac_le : 5 / (1 + Real.exp 5) ≤ 160 / 3157 := by
    rw [div_le_div_iff₀ (add_pos one_pos (Real.exp_pos 5)) (by norm_num)]
    linarith
  have hbern_eq : bernKL 5 =
      Real.log 2 - Real.log (1 + Real.exp (-5)) - 5 / (1 + Real.exp 5) := by
    rw [bernKL, hfrac_eq, hlog_eq]; ring
  linarith [Real.log_two_gt_d9]

private theorem exists_bernKL_eq {c : ℝ} (hc0 : 0 < c) (hc1 : c < (2 / 3 : ℝ) * Real.log 2) :
    ∃ u : ℝ, 0 < u ∧ bernKL u = c := by
  have him := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 5) continuous_bernKL.continuousOn
  have hmem : c ∈ Set.Icc (bernKL 0) (bernKL 5) :=
    ⟨by rw [bernKL_zero]; exact hc0.le, hc1.le.trans bernKL_five_gt.le⟩
  obtain ⟨u, hu, hbu⟩ := him hmem
  have hu0 : u ≠ 0 := fun h ↦ by rw [h, bernKL_zero] at hbu; linarith
  exact ⟨u, lt_of_le_of_ne hu.1 hu0.symm, hbu⟩

private def tilJ0 : PSet 3 := ⟨{0}, by simp⟩

private def tilJ2 : PSet 3 := ⟨Finset.univ, Finset.univ_nonempty⟩

private theorem tilJ0_ne_tilJ2 : tilJ0 ≠ tilJ2 := by
  intro h
  have : (1 : Fin 3) ∈ tilJ0.1 := h ▸ Finset.mem_univ (1 : Fin 3)
  simp [tilJ0] at this

private theorem tilJ0_mem_levelSet0 : tilJ0 ∈ levelSet (canonicalChain 3) 0 := by
  rw [mem_levelSet, canonicalChain_level, canonicalChain_level]
  simp only [tilJ0, Finset.subset_iff, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and, forall_eq]
  decide

private theorem tilJ0_not_mem_levelSet1 : tilJ0 ∉ levelSet (canonicalChain 3) 1 := by
  rw [mem_levelSet, canonicalChain_level, canonicalChain_level]
  simp only [tilJ0, Finset.subset_iff, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and, forall_eq]
  decide

private theorem tilJ0_not_mem_levelSet2 : tilJ0 ∉ levelSet (canonicalChain 3) 2 := by
  rw [mem_levelSet, canonicalChain_level, canonicalChain_level]
  simp only [tilJ0, Finset.subset_iff, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
    true_and, forall_eq]
  decide

private theorem tilJ2_mem_levelSet2 : tilJ2 ∈ levelSet (canonicalChain 3) 2 := by
  rw [mem_levelSet, canonicalChain_level, canonicalChain_level]
  simp only [tilJ2, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  decide

private theorem tilJ2_not_mem_levelSet0 : tilJ2 ∉ levelSet (canonicalChain 3) 0 := by
  rw [mem_levelSet, canonicalChain_level, canonicalChain_level]
  simp only [tilJ2, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  decide

private theorem tilJ2_not_mem_levelSet1 : tilJ2 ∉ levelSet (canonicalChain 3) 1 := by
  rw [mem_levelSet, canonicalChain_level, canonicalChain_level]
  simp only [tilJ2, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, forall_const]
  decide

private theorem integral_marginal_single {n : ℕ} (μ : PSet n → ProbabilityMeasure ℝ)
    {B : Finset (PSet n)} {J : PSet n} (hJ : J ∈ B) (g : ℝ → ℝ)
    (hg : AEStronglyMeasurable g (μ J : Measure ℝ)) :
    ∫ y : B → ℝ, g (y ⟨J, hJ⟩) ∂(marginal (productPSet μ) B : Measure (B → ℝ)) =
      ∫ t : ℝ, g t ∂(μ J : Measure ℝ) := by
  rw [toMeasure_marginal_productPSet]
  exact integral_comp_eval (μ := fun i : B ↦ (μ i.1 : Measure ℝ)) (i := ⟨J, hJ⟩) hg

private theorem bernHalf_exp_tilt_integral (u : ℝ) :
    ∫ t : ℝ, Real.exp (u * clamp01 t - Real.log ((1 + Real.exp u) / 2))
      ∂(bernHalf : Measure ℝ) = 1 := by
  rw [integral_bernHalf, clamp01_zero, clamp01_one, mul_zero, zero_sub, mul_one,
    Real.exp_neg, Real.exp_sub, Real.exp_log (div_pos (add_pos one_pos (Real.exp_pos u)) two_pos)]
  have hne : 1 + Real.exp u ≠ 0 := (add_pos one_pos (Real.exp_pos u)).ne'
  field_simp

private theorem bernHalf_tilt_kl_integral (u : ℝ) :
    ∫ t : ℝ, (u * clamp01 t - Real.log ((1 + Real.exp u) / 2)) *
        Real.exp (u * clamp01 t - Real.log ((1 + Real.exp u) / 2)) ∂(bernHalf : Measure ℝ) =
      bernKL u := by
  rw [integral_bernHalf, clamp01_zero, clamp01_one, mul_zero, zero_sub, mul_one,
    Real.exp_neg, Real.exp_sub, Real.exp_log (div_pos (add_pos one_pos (Real.exp_pos u)) two_pos),
    bernKL]
  have hne : 1 + Real.exp u ≠ 0 := (add_pos one_pos (Real.exp_pos u)).ne'
  field_simp; ring

/-- Disproof of `main.tex` lines 789-807 (`\label{second_case}`, `README.md#formalization-notes`
Erratum 2): for `n = 3` and
`T = canonicalChain 3`, there exist
i.i.d. disorder `μ` on `ℝ`, bounded continuous `φ`, and `m* ∈ parisiSimplex 3` such that `T`
minimizes `chainGibbsValue 3 μ · φ` over all chains, `m*` minimizes `parisiFunctional 3 μ T · φ`
on `parisiSimplex 3`, the right-hand partial derivative `\partial_2 P^T(m*) > 0` at `k = 2`, yet
`m* 0 ≠ m* 1`. -/
theorem exists_minChain_minimizer_pos_deriv_not_all_eq :
    ∃ (μ : PSet 3 → ProbabilityMeasure ℝ) (φ : (PSet 3 → ℝ) →ᵇ ℝ) (m : Fin 3 → ℝ),
      m ∈ parisiSimplex 3 ∧
      (∀ R : Chain 3, chainGibbsValue 3 μ (canonicalChain 3) φ ≤ chainGibbsValue 3 μ R φ) ∧
      IsMinOn (fun m' ↦ parisiFunctional 3 μ (canonicalChain 3) m' φ) (parisiSimplex 3) m ∧
      0 < deriv (fun t ↦ parisiFunctional 3 μ (canonicalChain 3)
        (Function.update m ⟨2, by decide⟩ t) φ) (m ⟨2, by decide⟩) ∧
      m ⟨0, by decide⟩ ≠ m ⟨1, by decide⟩ := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨u0, hu0_pos, hu0_kl⟩ := exists_bernKL_eq (by positivity : (0 : ℝ) < 1 / 3 * Real.log 2)
    (by linarith)
  have hu2_kl_range : (2 / 3 : ℝ) * Real.log 2 ∈ Set.Icc (bernKL 0) (bernKL 5) :=
    ⟨by rw [bernKL_zero]; positivity, bernKL_five_gt.le⟩
  obtain ⟨u2, hu2_mem, hu2_kl⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 5)
    continuous_bernKL.continuousOn hu2_kl_range
  have hu2_pos : 0 < u2 := lt_of_le_of_ne hu2_mem.1 fun h ↦ by
    rw [← h, bernKL_zero] at hu2_kl; linarith
  let μ : PSet 3 → ProbabilityMeasure ℝ := fun _ ↦ bernHalf
  let T : Chain 3 := canonicalChain 3
  let m : Fin 3 → ℝ := ![1 / 2, 3 / 4, 3 / 4]
  have hm0 : m 0 = 1 / 2 := rfl
  have hm1 : m 1 = 3 / 4 := rfl
  have hm2 : m 2 = 3 / 4 := rfl
  have hm_mem : m ∈ parisiSimplex 3 := by
    refine mem_parisiSimplex.2 ⟨fun i ↦ ?_, fun a b hab ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [m]
    · fin_cases a <;> fin_cases b <;> simp [m] at hab ⊢ <;> norm_num
    · fin_cases i <;> norm_num [m]
  have hm_pos : ∀ i : Fin 3, 0 < m i := (mem_parisiSimplex.1 hm_mem).1
  let a : ℝ := 2 * u0
  let b : ℝ := (4 / 3) * u2
  have ha_pos : 0 < a := by positivity
  have hb_pos : 0 < b := by positivity
  have hma : m 0 * a = u0 := by rw [hm0]; dsimp [a]; ring
  have hmb : m 2 * b = u2 := by rw [hm2]; dsimp [b]; ring
  let φ : (PSet 3 → ℝ) →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ a * clamp01 (x tilJ0) + b * clamp01 (x tilJ2),
      (continuous_const.mul (continuous_clamp01.comp (continuous_apply tilJ0))).add
        (continuous_const.mul (continuous_clamp01.comp (continuous_apply tilJ2)))⟩
    (a + b) fun x y ↦ by
      have hx0 : 0 ≤ a * clamp01 (x tilJ0) + b * clamp01 (x tilJ2) :=
        add_nonneg (mul_nonneg ha_pos.le (clamp01_nonneg _))
          (mul_nonneg hb_pos.le (clamp01_nonneg _))
      have hx1 : a * clamp01 (x tilJ0) + b * clamp01 (x tilJ2) ≤ a + b :=
        add_le_add (mul_le_of_le_one_right ha_pos.le (clamp01_le_one _))
          (mul_le_of_le_one_right hb_pos.le (clamp01_le_one _))
      have hy0 : 0 ≤ a * clamp01 (y tilJ0) + b * clamp01 (y tilJ2) :=
        add_nonneg (mul_nonneg ha_pos.le (clamp01_nonneg _))
          (mul_nonneg hb_pos.le (clamp01_nonneg _))
      have hy1 : a * clamp01 (y tilJ0) + b * clamp01 (y tilJ2) ≤ a + b :=
        add_le_add (mul_le_of_le_one_right ha_pos.le (clamp01_le_one _))
          (mul_le_of_le_one_right hb_pos.le (clamp01_le_one _))
      rw [Real.dist_eq, abs_le]
      dsimp
      constructor <;> linarith
  have hφ_apply (x : PSet 3 → ℝ) : φ x = a * clamp01 (x tilJ0) + b * clamp01 (x tilJ2) := rfl
  have hphi3 (x : PSet 3 → ℝ) :
      parisiPhi μ T m φ (Fin.last 3) x = a * clamp01 (x tilJ0) + b * clamp01 (x tilJ2) := by
    rw [parisiPhi_last, hφ_apply]
  let c2 : ℝ := (m 2)⁻¹ * Real.log ((1 + Real.exp u2) / 2)
  let c0 : ℝ := (m 0)⁻¹ * Real.log ((1 + Real.exp u0) / 2)
  have hphi2 (x : PSet 3 → ℝ) : parisiPhi μ T m φ 2 x = a * clamp01 (x tilJ0) + c2 := by
    have h2 : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
    rw [h2, parisiPhi_castSucc]
    have hint_fn : (fun y : levelSet T 2 → ℝ ↦
        Real.exp (m 2 * parisiPhi μ T m φ (2 : Fin 3).succ (patchCoord (levelSet T 2) x y))) =
        fun y ↦ Real.exp (m 2 * (a * clamp01 (x tilJ0))) *
          Real.exp (u2 * clamp01 (y ⟨tilJ2, tilJ2_mem_levelSet2⟩)) := by
      ext y
      have hsucc : (2 : Fin 3).succ = Fin.last 3 := rfl
      rw [hsucc, hphi3, patchCoord_apply_not_mem x y tilJ0_not_mem_levelSet2,
        patchCoord_apply_mem x y tilJ2_mem_levelSet2, mul_add, Real.exp_add,
        ← mul_assoc (m 2) b, hmb]
    have hg_meas : Continuous (fun t : ℝ ↦ Real.exp (u2 * clamp01 t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_clamp01)
    have hint_eq : (∫ y : levelSet T 2 → ℝ, Real.exp (m 2 * (a * clamp01 (x tilJ0))) *
        Real.exp (u2 * clamp01 (y ⟨tilJ2, tilJ2_mem_levelSet2⟩))
        ∂(marginal (productPSet μ) (levelSet T 2) : Measure (levelSet T 2 → ℝ))) =
        Real.exp (m 2 * (a * clamp01 (x tilJ0))) * ((1 + Real.exp u2) / 2) := by
      rw [integral_const_mul, integral_marginal_single μ tilJ2_mem_levelSet2 _
        hg_meas.aestronglyMeasurable, integral_bernHalf, clamp01_zero, clamp01_one]
      simp only [mul_zero, Real.exp_zero, mul_one]; ring_nf
    rw [hint_fn, hint_eq, Real.log_mul (Real.exp_pos _).ne'
        (div_pos (add_pos one_pos (Real.exp_pos u2)) two_pos).ne',
      Real.log_exp, mul_add, ← mul_assoc, inv_mul_cancel₀ (hm_pos 2).ne', one_mul]
  have hphi1 (x : PSet 3 → ℝ) : parisiPhi μ T m φ 1 x = a * clamp01 (x tilJ0) + c2 := by
    have h1 : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
    rw [h1, parisiPhi_castSucc]
    have hsucc : (1 : Fin 3).succ = (2 : Fin 4) := rfl
    have hint_fn : (fun y : levelSet T 1 → ℝ ↦
        Real.exp (m 1 * parisiPhi μ T m φ (1 : Fin 3).succ (patchCoord (levelSet T 1) x y))) =
        fun _ ↦ Real.exp (m 1 * (a * clamp01 (x tilJ0) + c2)) := by
      ext y; rw [hsucc, hphi2, patchCoord_apply_not_mem x y tilJ0_not_mem_levelSet1]
    rw [hint_fn, integral_const, probReal_univ, one_smul, Real.log_exp, ← mul_assoc,
      inv_mul_cancel₀ (hm_pos 1).ne', one_mul]
  have hphi0 (x : PSet 3 → ℝ) : parisiPhi μ T m φ 0 x = c0 + c2 := by
    have h0 : (0 : Fin 4) = (0 : Fin 3).castSucc := rfl
    rw [h0, parisiPhi_castSucc]
    have hsucc : (0 : Fin 3).succ = (1 : Fin 4) := rfl
    have hint_fn : (fun y : levelSet T 0 → ℝ ↦
        Real.exp (m 0 * parisiPhi μ T m φ (0 : Fin 3).succ (patchCoord (levelSet T 0) x y))) =
        fun y ↦ Real.exp (m 0 * c2) *
          Real.exp (u0 * clamp01 (y ⟨tilJ0, tilJ0_mem_levelSet0⟩)) := by
      ext y
      rw [hsucc, hphi1, patchCoord_apply_mem x y tilJ0_mem_levelSet0, mul_add, ← mul_assoc, hma,
        add_comm (u0 * clamp01 _), Real.exp_add]
    have hg_meas : Continuous (fun t : ℝ ↦ Real.exp (u0 * clamp01 t)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_clamp01)
    have hint_eq : (∫ y : levelSet T 0 → ℝ, Real.exp (m 0 * c2) *
        Real.exp (u0 * clamp01 (y ⟨tilJ0, tilJ0_mem_levelSet0⟩))
        ∂(marginal (productPSet μ) (levelSet T 0) : Measure (levelSet T 0 → ℝ))) =
        Real.exp (m 0 * c2) * ((1 + Real.exp u0) / 2) := by
      rw [integral_const_mul, integral_marginal_single μ tilJ0_mem_levelSet0 _
        hg_meas.aestronglyMeasurable, integral_bernHalf, clamp01_zero, clamp01_one]
      simp only [mul_zero, Real.exp_zero, mul_one]; ring_nf
    rw [hint_fn, hint_eq, Real.log_mul (Real.exp_pos _).ne'
        (div_pos (add_pos one_pos (Real.exp_pos u0)) two_pos).ne',
      Real.log_exp, mul_add, ← mul_assoc, inv_mul_cancel₀ (hm_pos 0).ne', one_mul, add_comm]
  let f0 (t : ℝ) : ℝ := u0 * clamp01 t - Real.log ((1 + Real.exp u0) / 2)
  let f2 (t : ℝ) : ℝ := u2 * clamp01 t - Real.log ((1 + Real.exp u2) / 2)
  have hf0_cont : Continuous f0 :=
    (continuous_const.mul continuous_clamp01).sub continuous_const
  have hf2_cont : Continuous f2 :=
    (continuous_const.mul continuous_clamp01).sub continuous_const
  have hd0 (x : PSet 3 → ℝ) :
      m 0 * (parisiPhi μ T m φ (0 : Fin 3).succ x - parisiPhi μ T m φ (0 : Fin 3).castSucc x) =
        f0 (x tilJ0) := by
    change m 0 * (parisiPhi μ T m φ 1 x - parisiPhi μ T m φ 0 x) = _
    rw [hphi1, hphi0, show a * clamp01 (x tilJ0) + c2 - (c0 + c2) =
      a * clamp01 (x tilJ0) - c0 by ring, mul_sub, ← mul_assoc, hma]
    dsimp [c0, f0]; rw [← mul_assoc, mul_inv_cancel₀ (hm_pos 0).ne', one_mul]
  have hd1 (x : PSet 3 → ℝ) :
      m 1 * (parisiPhi μ T m φ (1 : Fin 3).succ x - parisiPhi μ T m φ (1 : Fin 3).castSucc x) =
        0 := by
    change m 1 * (parisiPhi μ T m φ 2 x - parisiPhi μ T m φ 1 x) = 0
    rw [hphi2, hphi1, sub_self, mul_zero]
  have hd2 (x : PSet 3 → ℝ) :
      m 2 * (parisiPhi μ T m φ (2 : Fin 3).succ x - parisiPhi μ T m φ (2 : Fin 3).castSucc x) =
        f2 (x tilJ2) := by
    change m 2 * (parisiPhi μ T m φ (Fin.last 3) x - parisiPhi μ T m φ 2 x) = _
    rw [hphi3, hphi2, show a * clamp01 (x tilJ0) + b * clamp01 (x tilJ2) -
      (a * clamp01 (x tilJ0) + c2) = b * clamp01 (x tilJ2) - c2 by ring, mul_sub, ← mul_assoc,
      hmb]
    dsimp [c2, f2]; rw [← mul_assoc, mul_inv_cancel₀ (hm_pos 2).ne', one_mul]
  let G := gibbsMeasure μ T m hm_pos φ
  have hG_dens (x : PSet 3 → ℝ) :
      gibbsDensity μ T m φ x =
        ENNReal.ofReal (Real.exp (f0 (x tilJ0)) * Real.exp (f2 (x tilJ2))) := by
    rw [gibbsDensity_def, Fin.sum_univ_three, hd0, hd1, hd2, add_zero, Real.exp_add]
  have hpair_int (h0 h2 : ℝ → ℝ) (hh0 : Continuous h0) (hh2 : Continuous h2) :
      ∫ x : PSet 3 → ℝ, h0 (x tilJ0) * h2 (x tilJ2) ∂(G : Measure (PSet 3 → ℝ)) =
        (∫ t : ℝ, h0 t * Real.exp (f0 t) ∂(bernHalf : Measure ℝ)) *
          ∫ s : ℝ, h2 s * Real.exp (f2 s) ∂(bernHalf : Measure ℝ) := by
    have hmp : MeasurePreserving (fun x : PSet 3 → ℝ ↦ (x tilJ0, x tilJ2))
        (productPSet μ : Measure (PSet 3 → ℝ))
        ((bernHalf : Measure ℝ).prod (bernHalf : Measure ℝ)) := by
      rw [toMeasure_productPSet μ]
      exact TauCeti.measurePreserving_eval_pair (fun i : PSet 3 ↦ (μ i : Measure ℝ))
        tilJ0_ne_tilJ2
    let g (p : ℝ × ℝ) : ℝ := (h0 p.1 * Real.exp (f0 p.1)) * (h2 p.2 * Real.exp (f2 p.2))
    have hg_cont : Continuous g :=
      ((hh0.comp continuous_fst).mul (Real.continuous_exp.comp (hf0_cont.comp continuous_fst))).mul
        ((hh2.comp continuous_snd).mul (Real.continuous_exp.comp (hf2_cont.comp continuous_snd)))
    rw [toMeasure_gibbsMeasure, gibbsRawMeasure_def,
      integral_withDensity_eq_integral_toReal_smul
        (by rw [show gibbsDensity μ T m φ = gibbsPrefixDensity μ T m φ (Fin.last 3) from
              funext fun x ↦ (gibbsPrefixDensity_last μ T m φ x).symm]
            exact measurable_gibbsPrefixDensity μ T hm_pos φ _)
        (Filter.Eventually.of_forall fun x ↦ by rw [hG_dens]; exact ENNReal.ofReal_lt_top)]
    have hcongr : (fun x : PSet 3 → ℝ ↦
        (gibbsDensity μ T m φ x).toReal • (h0 (x tilJ0) * h2 (x tilJ2))) =
        fun x ↦ g (x tilJ0, x tilJ2) := by
      ext x; rw [hG_dens, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]; dsimp [g]; ring
    have hf_meas : Measurable (fun x : PSet 3 → ℝ ↦ (x tilJ0, x tilJ2)) :=
      (measurable_pi_apply tilJ0).prodMk (measurable_pi_apply tilJ2)
    rw [hcongr, ← integral_map hf_meas.aemeasurable hg_cont.aestronglyMeasurable, hmp.map_eq]
    exact integral_prod_mul (fun t ↦ h0 t * Real.exp (f0 t)) (fun s ↦ h2 s * Real.exp (f2 s))
  have hstep0 : (stepKL μ T m hm_pos φ 0).toReal = (1 / 3 : ℝ) * Real.log 2 := by
    rw [toReal_stepKL]
    have hfun : (fun x : PSet 3 → ℝ ↦
        m 0 * (parisiPhi μ T m φ (0 : Fin 3).succ x - parisiPhi μ T m φ (0 : Fin 3).castSucc x)) =
        fun x ↦ f0 (x tilJ0) * 1 := by
      ext x; rw [hd0, mul_one]
    rw [← integral_const_mul, hfun,
      hpair_int f0 (fun _ ↦ 1) hf0_cont continuous_const, bernHalf_tilt_kl_integral u0,
      show (∫ s : ℝ, (1 : ℝ) * Real.exp (f2 s) ∂(bernHalf : Measure ℝ)) = 1 from by
        simp_rw [one_mul]; exact bernHalf_exp_tilt_integral u2,
      mul_one, hu0_kl]
  have hstep1 : (stepKL μ T m hm_pos φ 1).toReal = 0 := by
    rw [toReal_stepKL]
    have hfun : (fun x : PSet 3 → ℝ ↦
        parisiPhi μ T m φ (1 : Fin 3).succ x - parisiPhi μ T m φ (1 : Fin 3).castSucc x) =
        fun _ ↦ 0 := by
      ext x
      have := hd1 x
      exact (mul_eq_zero.1 this).resolve_left (hm_pos 1).ne'
    rw [hfun, integral_zero, mul_zero]
  have hstep2 : (stepKL μ T m hm_pos φ 2).toReal = (2 / 3 : ℝ) * Real.log 2 := by
    rw [toReal_stepKL]
    have hfun : (fun x : PSet 3 → ℝ ↦
        m 2 * (parisiPhi μ T m φ (2 : Fin 3).succ x - parisiPhi μ T m φ (2 : Fin 3).castSucc x)) =
        fun x ↦ 1 * f2 (x tilJ2) := by
      ext x; rw [hd2, one_mul]
    rw [← integral_const_mul, hfun,
      hpair_int (fun _ ↦ 1) f2 continuous_const hf2_cont,
      show (∫ t : ℝ, (1 : ℝ) * Real.exp (f0 t) ∂(bernHalf : Measure ℝ)) = 1 from by
        simp_rw [one_mul]; exact bernHalf_exp_tilt_integral u0,
      bernHalf_tilt_kl_integral u2, one_mul, hu2_kl]
  have hG_obj : gibbsObjective μ φ G = normalizedParisiFunctional 3 μ T m φ := by
    have heq := gibbsObjective_add_tilt_eq μ T (by norm_num : 0 < 3)
      (klDiv_gibbs_ne_top μ T hm_pos φ) hm_pos φ
    have htilt : ∑ k : Fin 3, (m k)⁻¹ *
        (klDiv (marginal G (prefixPSet T k.succ) : Measure (prefixPSet T k.succ → ℝ))
          (stepTilt μ T G m φ k)).toReal = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [stepTilt_gibbsMeasure_eq μ T m hm_pos φ k, ← gibbsPrefixMarginal_def,
          klDiv_self, ENNReal.toReal_zero, mul_zero]
    have hkl_0 : (klDiv (marginal G (prefixPSet T (0 : Fin 3).succ) :
          Measure (prefixPSet T (0 : Fin 3).succ → ℝ))
        (marginal (productPSet μ) (prefixPSet T (0 : Fin 3).succ) :
          Measure (prefixPSet T (0 : Fin 3).succ → ℝ))).toReal = (1 / 3 : ℝ) * Real.log 2 := by
      rw [← gibbsPrefixMarginal_def, toReal_klDiv_gibbsPrefixMarginal_eq_sum_stepKL]
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ i ≤ 0) = {0} := by ext i; simp
      rw [hfilt, Finset.sum_singleton, hstep0]
    have hkl_all : (klDiv (G : Measure (PSet 3 → ℝ))
        (productPSet μ : Measure (PSet 3 → ℝ))).toReal = Real.log 2 := by
      rw [toReal_klDiv_gibbs_eq_sum, Fin.sum_univ_three, hstep0, hstep1, hstep2]; ring
    rw [htilt, add_zero, Fin.sum_univ_three] at heq
    have hmid0 : (0 : Fin 3).1 + 1 < 3 := by decide
    have hmid1 : (1 : Fin 3).1 + 1 < 3 := by decide
    have hmid2 : ¬ ((2 : Fin 3).1 + 1 < 3) := by decide
    have hidx0 : (⟨(0 : Fin 3).1 + 1, hmid0⟩ : Fin 3) = 1 := rfl
    have hidx1 : (⟨(1 : Fin 3).1 + 1, hmid1⟩ : Fin 3) = 2 := rfl
    have hidx2 : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
    simp only [hmid0, hmid1, hmid2, ↓reduceDIte] at heq
    rw [show gibbsMeasure μ T m hm_pos φ = G from rfl, hidx0, hidx1, hidx2, hm0, hm1, hm2,
      hkl_0, hkl_all] at heq
    rw [heq, normalizedParisiFunctional_def, parisiFunctional_def, Fin.sum_univ_three,
      hm0, hm1, hm2]
    ring
  have hG_feas : G ∈ feasibleSet 3 μ := by
    rw [mem_feasibleSet]
    intro J
    rw [mem_constraintSet]
    by_cases hJ_univ : J.1 = Finset.univ
    · have hsub_le := klDiv_marginal_le_klDiv G (productPSet μ) (subPSet J.1)
      have hkl_tot : klDiv (G : Measure (PSet 3 → ℝ)) (productPSet μ : Measure (PSet 3 → ℝ)) =
          ENNReal.ofReal (Real.log 2) := by
        have htot_real : (klDiv (G : Measure (PSet 3 → ℝ))
            (productPSet μ : Measure (PSet 3 → ℝ))).toReal = Real.log 2 := by
          rw [toReal_klDiv_gibbs_eq_sum, Fin.sum_univ_three, hstep0, hstep1, hstep2]; ring
        rw [← ENNReal.ofReal_toReal (klDiv_gibbs_ne_top μ T hm_pos φ), htot_real]
      rw [psetMarginal_def, psetMarginal_def]
      refine hsub_le.trans ?_
      rw [hkl_tot, hJ_univ, Finset.card_univ, Fintype.card_fin]
      norm_num
    · have hJ2_not : tilJ2 ∉ subPSet J.1 := by
        rw [mem_subPSet]
        intro hsub
        apply hJ_univ
        exact Finset.eq_univ_iff_forall.2 fun i ↦ hsub (Finset.mem_univ i)
      let E : Finset (PSet 3) := (Finset.univ : Finset (PSet 3)).erase tilJ2
      have hJ_sub_E : subPSet J.1 ⊆ E := Finset.subset_erase.2 ⟨Finset.subset_univ _, hJ2_not⟩
      have hJ0_E : tilJ0 ∈ E := Finset.mem_erase.2 ⟨tilJ0_ne_tilJ2, Finset.mem_univ _⟩
      have hJ2_Ec : tilJ2 ∈ Eᶜ := Finset.mem_compl.2 (Finset.notMem_erase _ _)
      have hmarg_wd : (marginal G E : Measure (E → ℝ)) =
          (marginal (productPSet μ) E : Measure (E → ℝ)).withDensity
            fun w ↦ ENNReal.ofReal (Real.exp (f0 (w ⟨tilJ0, hJ0_E⟩))) := by
        refine Measure.ext fun s hs ↦ ?_
        have hmp := (measurePreserving_coordSplitMeasurableEquiv_pi μ E).symm
        let e := coordSplitMeasurableEquiv (S := ℝ) E
        rw [toMeasure_marginal, Measure.map_apply (measurable_coordProj E) hs,
          toMeasure_gibbsMeasure, gibbsRawMeasure_def, withDensity_apply _
            ((measurable_coordProj E) hs), ← lintegral_indicator ((measurable_coordProj E) hs),
          withDensity_apply _ hs, ← lintegral_indicator hs]
        have hind : (fun x : PSet 3 → ℝ ↦ (coordProj E ⁻¹' s).indicator
            (gibbsDensity μ T m φ) x) = fun x ↦ s.indicator (1 : (E → ℝ) → ℝ≥0∞) (coordProj E x) *
            (ENNReal.ofReal (Real.exp (f0 (x tilJ0))) *
              ENNReal.ofReal (Real.exp (f2 (x tilJ2)))) := by
          ext x
          by_cases hx : coordProj E x ∈ s <;>
            simp [hx, hG_dens, ENNReal.ofReal_mul (Real.exp_pos _).le]
        rw [hind, toMeasure_productPSet μ, ← hmp.lintegral_comp]
        · have hind2 : (fun p : (E → ℝ) × (↥Eᶜ → ℝ) ↦
              s.indicator (1 : (E → ℝ) → ℝ≥0∞) (coordProj E (e.symm p)) *
                (ENNReal.ofReal (Real.exp (f0 ((e.symm p) tilJ0))) *
                  ENNReal.ofReal (Real.exp (f2 ((e.symm p) tilJ2))))) =
              fun p ↦ (s.indicator 1 p.1 * ENNReal.ofReal (Real.exp (f0 (p.1 ⟨tilJ0, hJ0_E⟩)))) *
                ENNReal.ofReal (Real.exp (f2 (p.2 ⟨tilJ2, hJ2_Ec⟩))) := by
            ext ⟨w, v⟩
            have hcE : coordProj E (e.symm (w, v)) = w := by
              ext i; dsimp [e]
              rw [coordProj_apply, coordSplitMeasurableEquiv_symm_apply,
                coordSplitEquiv_symm_apply_mem E _ i.2]
            have h0v : (e.symm (w, v)) tilJ0 = w ⟨tilJ0, hJ0_E⟩ := by
              dsimp [e]
              rw [coordSplitMeasurableEquiv_symm_apply, coordSplitEquiv_symm_apply_mem E _ hJ0_E]
            have h2v : (e.symm (w, v)) tilJ2 = v ⟨tilJ2, hJ2_Ec⟩ := by
              dsimp [e]
              rw [coordSplitMeasurableEquiv_symm_apply,
                coordSplitEquiv_symm_apply_not_mem E _ (Finset.notMem_erase _ _)]
            rw [hcE, h0v, h2v, mul_assoc]
          have hmeas_l : Measurable fun w : E → ℝ ↦
              s.indicator (1 : (E → ℝ) → ℝ≥0∞) w *
                ENNReal.ofReal (Real.exp (f0 (w ⟨tilJ0, hJ0_E⟩))) :=
            (measurable_one.indicator hs).mul
              (Real.continuous_exp.comp
                (hf0_cont.comp
                  (continuous_apply (⟨tilJ0, hJ0_E⟩ : E)))).measurable.ennreal_ofReal
          have hmeas_r : Measurable fun v : ↥Eᶜ → ℝ ↦
              ENNReal.ofReal (Real.exp (f2 (v ⟨tilJ2, hJ2_Ec⟩))) :=
            (Real.continuous_exp.comp
              (hf2_cont.comp
                (continuous_apply (⟨tilJ2, hJ2_Ec⟩ : ↥Eᶜ)))).measurable.ennreal_ofReal
          have hlint_r : (∫⁻ v : ↥Eᶜ → ℝ, ENNReal.ofReal (Real.exp (f2 (v ⟨tilJ2, hJ2_Ec⟩)))
              ∂(marginal (ProbabilityMeasure.pi μ) Eᶜ : Measure (↥Eᶜ → ℝ))) = 1 := by
            rw [toMeasure_marginal_pi]
            have hmp2 := measurePreserving_eval (fun i : ↥Eᶜ ↦ (μ i.1 : Measure ℝ)) ⟨tilJ2, hJ2_Ec⟩
            have hmeas_f2 : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (f2 t))) :=
              (Real.continuous_exp.comp hf2_cont).measurable.ennreal_ofReal
            have hlint_eval := lintegral_map
              (μ := Measure.pi fun i : ↥Eᶜ ↦ (μ i.1 : Measure ℝ))
              hmeas_f2 (measurable_pi_apply (⟨tilJ2, hJ2_Ec⟩ : ↥Eᶜ))
            rw [hmp2.map_eq] at hlint_eval
            rw [← hlint_eval]
            have hint_f2 : Integrable (fun t : ℝ ↦ Real.exp (f2 t)) (bernHalf : Measure ℝ) :=
              Integrable.of_bound (Real.continuous_exp.comp hf2_cont).aestronglyMeasurable
                (Real.exp u2 / ((1 + Real.exp u2) / 2)) (Filter.Eventually.of_forall fun t ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  dsimp [f2]
                  rw [Real.exp_sub,
                    Real.exp_log (div_pos (add_pos one_pos (Real.exp_pos u2)) two_pos)]
                  exact div_le_div_of_nonneg_right (Real.exp_le_exp.2
                    (mul_le_of_le_one_right hu2_pos.le (clamp01_le_one t))) (by positivity))
            rw [← ofReal_integral_eq_lintegral_ofReal hint_f2
              (Filter.Eventually.of_forall fun t ↦ (Real.exp_pos _).le),
              bernHalf_exp_tilt_integral u2, ENNReal.ofReal_one]
          rw [hind2, lintegral_prod_mul hmeas_l.aemeasurable hmeas_r.aemeasurable, hlint_r, mul_one,
            ← productPSet_def]
          refine lintegral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
          by_cases hw : w ∈ s <;> simp [hw]
        · exact ((measurable_one.indicator hs).comp (measurable_coordProj E)).mul
            ((Real.continuous_exp.comp
                (hf0_cont.comp (continuous_apply tilJ0))).measurable.ennreal_ofReal.mul
              (Real.continuous_exp.comp
                (hf2_cont.comp (continuous_apply tilJ2))).measurable.ennreal_ofReal)
      have hkl_E : klDiv (marginal G E : Measure (E → ℝ))
          (marginal (productPSet μ) E : Measure (E → ℝ)) =
          ENNReal.ofReal ((1 / 3 : ℝ) * Real.log 2) := by
        let μE : Measure (E → ℝ) := (marginal (productPSet μ) E : Measure _)
        let νE : Measure (E → ℝ) := (marginal G E : Measure _)
        have hac : νE ≪ μE := by
          rw [show νE = _ from hmarg_wd]; exact withDensity_absolutelyContinuous _ _
        have hf0w_m : Measurable (fun w : E → ℝ ↦ f0 (w ⟨tilJ0, hJ0_E⟩)) :=
          (hf0_cont.comp (continuous_apply (⟨tilJ0, hJ0_E⟩ : E))).measurable
        have hllr : llr νE μE =ᵐ[νE] fun w ↦ f0 (w ⟨tilJ0, hJ0_E⟩) := by
          rw [show νE = μE.withDensity fun w ↦
              ENNReal.ofReal (Real.exp (f0 (w ⟨tilJ0, hJ0_E⟩))) from hmarg_wd]
          exact (withDensity_absolutelyContinuous _ _).ae_le
            (TauCeti.llr_withDensity_exp hf0w_m.aemeasurable)
        have hf0w_int : Integrable (fun w : E → ℝ ↦ f0 (w ⟨tilJ0, hJ0_E⟩)) νE := by
          refine Integrable.of_bound hf0w_m.aestronglyMeasurable
            (u0 + |Real.log ((1 + Real.exp u0) / 2)|) (Filter.Eventually.of_forall fun w ↦ by
              rw [Real.norm_eq_abs]; dsimp [f0]
              refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
              rw [abs_mul, abs_of_pos hu0_pos, abs_of_nonneg (clamp01_nonneg _)]
              exact mul_le_of_le_one_right hu0_pos.le (clamp01_le_one _))
        have hνu : νE.real Set.univ = 1 := by simp [νE, MeasureTheory.measureReal_def]
        have hμu : μE.real Set.univ = 1 := by simp [μE, MeasureTheory.measureReal_def]
        rw [klDiv_of_ac_of_integrable hac ((integrable_congr hllr).2 hf0w_int),
          hμu, hνu, add_sub_cancel_right, integral_congr_ae hllr]
        have hint_val : ∫ w : E → ℝ, f0 (w ⟨tilJ0, hJ0_E⟩) ∂νE = (1 / 3 : ℝ) * Real.log 2 := by
          have hmeas_w : Measurable (fun w : E → ℝ ↦
              ENNReal.ofReal (Real.exp (f0 (w ⟨tilJ0, hJ0_E⟩)))) :=
            (Real.continuous_exp.measurable.comp hf0w_m).ennreal_ofReal
          rw [show νE = μE.withDensity fun w ↦
                ENNReal.ofReal (Real.exp (f0 (w ⟨tilJ0, hJ0_E⟩))) from hmarg_wd,
            integral_withDensity_eq_integral_toReal_smul hmeas_w
              (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
          have hcongr : (fun w : E → ℝ ↦
              (ENNReal.ofReal (Real.exp (f0 (w ⟨tilJ0, hJ0_E⟩)))).toReal • f0 (w ⟨tilJ0, hJ0_E⟩)) =
              fun w ↦ f0 (w ⟨tilJ0, hJ0_E⟩) * Real.exp (f0 (w ⟨tilJ0, hJ0_E⟩)) := by
            ext w; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
          rw [hcongr, integral_marginal_single μ hJ0_E
              (fun t ↦ f0 t * Real.exp (f0 t))
              (hf0_cont.mul (Real.continuous_exp.comp hf0_cont)).aestronglyMeasurable,
            show μ tilJ0 = bernHalf from rfl, bernHalf_tilt_kl_integral u0, hu0_kl]
        rw [hint_val]
      rw [psetMarginal_def, psetMarginal_def]
      refine (klDiv_marginal_mono G (productPSet μ) hJ_sub_E).trans (hkl_E.trans_le ?_)
      refine ENNReal.ofReal_le_ofReal ?_
      have hcard : (1 : ℝ) ≤ (J.1.card : ℝ) := by exact_mod_cast Finset.card_pos.2 J.2
      nlinarith
  have hm_min : IsMinOn (fun m' ↦ parisiFunctional 3 μ T m' φ) (parisiSimplex 3) m := by
    intro m' hm'
    have hnorm := gibbsObjective_le_normalizedParisiFunctional μ T (by norm_num : 0 < 3) hm'
      (feasibleSet_subset_chainFeasibleSet 3 μ T hG_feas) φ
    rw [hG_obj, normalizedParisiFunctional_def, normalizedParisiFunctional_def] at hnorm
    change parisiFunctional 3 μ T m φ ≤ parisiFunctional 3 μ T m' φ
    linarith
  have hT_min : ∀ R : Chain 3, chainGibbsValue 3 μ T φ ≤ chainGibbsValue 3 μ R φ := by
    intro R
    have hmN : IsMinOn (fun m' ↦ normalizedParisiFunctional 3 μ T m' φ) (parisiSimplex 3) m := by
      intro m' hm'
      have hmin' := hm_min hm'
      change parisiFunctional 3 μ T m φ ≤ parisiFunctional 3 μ T m' φ at hmin'
      change normalizedParisiFunctional 3 μ T m φ ≤ normalizedParisiFunctional 3 μ T m' φ
      simp only [normalizedParisiFunctional_def]
      linarith
    rw [chainGibbsValue_eq_normalizedParisiFunctional_of_isMinOn μ T (by norm_num) hm_mem φ hmN,
      ← hG_obj]
    refine le_trans ?_ (gibbsValue_le_chainGibbsValue μ R φ)
    rw [gibbsValue_def]
    exact le_csSup (gibbsObjective_bddAbove_on_feasibleSet μ φ) ⟨G, hG_feas, rfl⟩
  have hderiv_pos : 0 < deriv (fun t ↦ parisiFunctional 3 μ T
      (Function.update m ⟨2, by decide⟩ t) φ) (m ⟨2, by decide⟩) := by
    have hd := (hasDerivAt_parisiFunctional_update μ T hm_pos ⟨2, by decide⟩ φ).deriv
    have hk2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    rw [hd, hk2, hstep2]
    have hpos_m : 0 < ((m 2) ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos (hm_pos 2))
    have hdiff : 0 < (2 / 3 : ℝ) * Real.log 2 - Real.log 2 / (3 : ℝ) := by linarith
    exact mul_pos hpos_m hdiff
  have hm_ne : m ⟨0, by decide⟩ ≠ m ⟨1, by decide⟩ := by norm_num [m]
  exact ⟨μ, φ, m, hm_mem, hT_min, hm_min, hderiv_pos, hm_ne⟩

end SecondCaseErratum

/-! ### 3. Joint non-vacuity of disorder laws -/

section NonVacuity

/-- Non-vacuity witness for `IsDisorderLaw`: for every `n`, measurable space `S`, and marginal
family `μ`, the canonical infinite product space carries an i.i.d. nonhierarchical disorder family
satisfying `IsDisorderLaw`. -/
theorem exists_isDisorderLaw.{u} (n : ℕ) {S : Type u} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S),
      IsDisorderLaw P μ X := by
  let ι := Σ J : PSet n, ((j : J.1) → ℕ) × ℕ
  let ν : ι → Measure S := fun p ↦ (μ p.1 : Measure S)
  have : ∀ p : ι, IsProbabilityMeasure (ν p) := fun p ↦ (μ p.1).prop
  refine ⟨ι → S, inferInstance, Measure.infinitePi ν,
    fun J a i ω ↦ ω ⟨J, a, i⟩, (isDisorderLaw_iff _ _ _).2 ⟨?_, ?_⟩⟩
  · exact TauCeti.Probability.iIndepFun_eval_infinitePi ν
  · intro J a i
    exact ⟨(measurable_pi_apply (⟨J, a, i⟩ : ι)).aemeasurable,
      Measure.infinitePi_map_eval (μ := ν) (⟨J, a, i⟩ : ι)⟩

/-- Non-vacuity witness for `IsChainDisorderLaw`: for every `n`, measurable space `S`, marginal
family `μ`, and inclusion chain `T`, the canonical infinite product space carries an i.i.d.
coarse-grained disorder family satisfying `IsChainDisorderLaw`. -/
theorem exists_isChainDisorderLaw.{u} (n : ℕ) {S : Type u} [MeasurableSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S),
      IsChainDisorderLaw P μ T Y := by
  let ι := Σ J : PSet n, ((k : T.level (levelIndex T J).succ) → ℕ) × ℕ
  let ν : ι → Measure S := fun p ↦ (μ p.1 : Measure S)
  have : ∀ p : ι, IsProbabilityMeasure (ν p) := fun p ↦ (μ p.1).prop
  refine ⟨ι → S, inferInstance, Measure.infinitePi ν,
    fun J a i ω ↦ ω ⟨J, a, i⟩, (isChainDisorderLaw_iff _ _ _ _).2 ⟨?_, ?_⟩⟩
  · exact TauCeti.Probability.iIndepFun_eval_infinitePi ν
  · intro J a i
    exact ⟨(measurable_pi_apply (⟨J, a, i⟩ : ι)).aemeasurable,
      Measure.infinitePi_map_eval (μ := ν) (⟨J, a, i⟩ : ι)⟩

end NonVacuity

end Papers.arxiv_2106_07279
