module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, Yuhua Zhu, "Operator
   Shifting for Model-based Policy Evaluation", arXiv:2110.12658 (v3),
   https://arxiv.org/abs/2110.12658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12658.Defs
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Multinomial Third-Moment and Cubic Resolvent Remainder Bounds (`arXiv:2110.12658v3`)

Explicit $O(n^{-3/2})$ third-moment bounds for multinomial transition estimates and uniform
entrywise cubic-and-higher resolvent remainder bounds used to prove Lemma 2.2
(`lemma: structure of objective function`) in Xun Tang, Lexing Ying, and Yuhua Zhu, *"Operator
Shifting for Model-based Policy Evaluation"* (`arXiv:2110.12658v3`, Section 2 and Section 4.3).

## Main declarations

* Multinomial third-moment bounds: `integral_abs_Phat_sub_cube_le`,
  `integral_abs_Zhat_cube_le`.
* Exact cubic-and-higher truncation identities: `inv_one_sub_eq_quadratic_add_rem`,
  `inv_transpose_mul_inv_sub_secondOrder`.
* Uniform entrywise expectation bounds: `integral_abs_Yhat_triple_le`,
  `integral_abs_Yhat_cube_mul_one_sub_inv_le`, `secondOrderRemEntryConst`,
  `integral_abs_numRem_entry_le`, `integral_abs_denRem_entry_le`.

## Source correspondence

* `doc_cms.tex` (`arXiv:2110.12658v3`):
  * Eq. `(eq: neumann series)` and `(eq: inv(I-Y)'*inv(I-Y))`:
    `inv_one_sub_eq_quadratic_add_rem`, `inv_transpose_mul_inv_sub_secondOrder`.
  * Section 4.3 (Marcinkiewicz–Zygmund $O(n^{-3/2})$ higher-order moment bound):
    `integral_abs_Phat_sub_cube_le`, `integral_abs_Zhat_cube_le`, `integral_abs_Yhat_triple_le`,
    `integral_abs_numRem_entry_le`, `integral_abs_denRem_entry_le`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2110_12658

private lemma integrable_of_bounded_measurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma integral_sum2 {ι₁ ι₂ Ω' : Type*} [Fintype ι₁] [Fintype ι₂]
    [MeasurableSpace Ω'] {μ : Measure Ω'} {f : ι₁ → ι₂ → Ω' → ℝ}
    (hf : ∀ i₁ i₂, Integrable (f i₁ i₂) μ) :
    ∫ ω, ∑ i₁ : ι₁, ∑ i₂ : ι₂, f i₁ i₂ ω ∂μ =
      ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∫ ω, f i₁ i₂ ω ∂μ := by
  rw [integral_finsetSum Finset.univ fun i₁ _ ↦
    integrable_finsetSum Finset.univ fun i₂ _ ↦ hf i₁ i₂]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  exact integral_finsetSum Finset.univ fun i₂ _ ↦ hf i₁ i₂

private lemma integral_sum3 {ι₁ ι₂ ι₃ Ω' : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [MeasurableSpace Ω'] {μ : Measure Ω'} {f : ι₁ → ι₂ → ι₃ → Ω' → ℝ}
    (hf : ∀ i₁ i₂ i₃, Integrable (f i₁ i₂ i₃) μ) :
    ∫ ω, ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, f i₁ i₂ i₃ ω ∂μ =
      ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, ∫ ω, f i₁ i₂ i₃ ω ∂μ := by
  rw [integral_finsetSum Finset.univ fun i₁ _ ↦ integrable_finsetSum Finset.univ fun i₂ _ ↦
    integrable_finsetSum Finset.univ fun i₃ _ ↦ hf i₁ i₂ i₃]
  refine Finset.sum_congr rfl fun i₁ _ ↦ integral_sum2 (hf i₁)

private lemma integral_sum4 {ι₁ ι₂ ι₃ ι₄ Ω' : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] [MeasurableSpace Ω'] {μ : Measure Ω'} {f : ι₁ → ι₂ → ι₃ → ι₄ → Ω' → ℝ}
    (hf : ∀ i₁ i₂ i₃ i₄, Integrable (f i₁ i₂ i₃ i₄) μ) :
    ∫ ω, ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, ∑ i₄ : ι₄, f i₁ i₂ i₃ i₄ ω ∂μ =
      ∑ i₁ : ι₁, ∑ i₂ : ι₂, ∑ i₃ : ι₃, ∑ i₄ : ι₄, ∫ ω, f i₁ i₂ i₃ i₄ ω ∂μ := by
  rw [integral_finsetSum Finset.univ fun i₁ _ ↦ integrable_finsetSum Finset.univ fun i₂ _ ↦
    integrable_finsetSum Finset.univ fun i₃ _ ↦ integrable_finsetSum Finset.univ fun i₄ _ ↦
      hf i₁ i₂ i₃ i₄]
  refine Finset.sum_congr rfl fun i₁ _ ↦ integral_sum3 (hf i₁)

private lemma integral_add5 {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {f₁ f₂ f₃ f₄ f₅ : Ω' → ℝ} (h₁ : Integrable f₁ ν) (h₂ : Integrable f₂ ν)
    (h₃ : Integrable f₃ ν) (h₄ : Integrable f₄ ν) (h₅ : Integrable f₅ ν) :
    ∫ ω, f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω ∂ν =
      (∫ ω, f₁ ω ∂ν) + (∫ ω, f₂ ω ∂ν) + (∫ ω, f₃ ω ∂ν) +
        (∫ ω, f₄ ω ∂ν) + ∫ ω, f₅ ω ∂ν := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) ν := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) ν := h12.add h₃
  have h1234 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) ν := h123.add h₄
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-! ### 1. Multinomial Third-Moment Bound -/

section MultinomialMoments

private lemma integral_indicator_categorical {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (p : Convexity.StdSimplex NNReal S) (j : S) :
    ∫ x : S, (if x = j then (1 : ℝ) else 0) ∂(categoricalMeasure p) = (p.weights j : ℝ) := by
  rw [integral_categoricalMeasure]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

private lemma abs_sum_le_card {ι Ω' : Type*} {Z : ι → Ω' → ℝ}
    (hZ_bd : ∀ m ω, |Z m ω| ≤ 1) (s : Finset ι) (ω : Ω') :
    |∑ m ∈ s, Z m ω| ≤ (s.card : ℝ) := by
  calc
    |∑ m ∈ s, Z m ω| ≤ ∑ m ∈ s, |Z m ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ s, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hZ_bd m ω
    _ = (s.card : ℝ) := by simp

private lemma integrable_sum_pow {ι Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsFiniteMeasure ν] {Z : ι → Ω' → ℝ} (hZ_meas : ∀ m, Measurable (Z m))
    (hZ_bd : ∀ m ω, |Z m ω| ≤ 1) (s : Finset ι) (k : ℕ) :
    Integrable (fun ω ↦ (∑ m ∈ s, Z m ω) ^ k) ν := by
  refine integrable_of_bounded_measurable ν
    ((Finset.measurable_sum s fun m _ ↦ hZ_meas m).pow_const k) ((s.card : ℝ) ^ k) fun ω ↦ ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_card hZ_bd s ω) k

private lemma integrable_sum_pow_mul_pow {ι Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsFiniteMeasure ν] {Z : ι → Ω' → ℝ} (hZ_meas : ∀ m, Measurable (Z m))
    (hZ_bd : ∀ m ω, |Z m ω| ≤ 1) (s : Finset ι) (i : ι) (a b : ℕ) :
    Integrable (fun ω ↦ (∑ m ∈ s, Z m ω) ^ a * Z i ω ^ b) ν := by
  refine integrable_of_bounded_measurable ν
    (((Finset.measurable_sum s fun m _ ↦ hZ_meas m).pow_const a).mul
      ((hZ_meas i).pow_const b))
    ((s.card : ℝ) ^ a) fun ω ↦ ?_
  rw [abs_mul, abs_pow, abs_pow]
  have h1 : |∑ m ∈ s, Z m ω| ^ a ≤ (s.card : ℝ) ^ a :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_card hZ_bd s ω) a
  have h2 : |Z i ω| ^ b ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (hZ_bd i ω) b
  simpa only [mul_one] using mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma integral_sum_pow_mul_pow {ι Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} {Z : ι → Ω' → ℝ} (hZ_indep : iIndepFun Z ν)
    (hZ_meas : ∀ m, Measurable (Z m)) {s : Finset ι} {i : ι} (hi : i ∉ s) (a b : ℕ) :
    ∫ ω, (∑ m ∈ s, Z m ω) ^ a * Z i ω ^ b ∂ν =
      (∫ ω, (∑ m ∈ s, Z m ω) ^ a ∂ν) * ∫ ω, Z i ω ^ b ∂ν := by
  have hind0 : IndepFun (∑ j ∈ s, Z j) (Z i) ν :=
    hZ_indep.indepFun_finsetSum_of_notMem hZ_meas hi
  have hfn : (∑ j ∈ s, Z j) = fun ω ↦ ∑ m ∈ s, Z m ω :=
    funext fun ω ↦ Finset.sum_apply ω s Z
  rw [hfn] at hind0
  have hind_pow : IndepFun (fun ω ↦ (∑ m ∈ s, Z m ω) ^ a) (fun ω ↦ Z i ω ^ b) ν :=
    IndepFun.comp hind0 (measurable_id.pow_const a) (measurable_id.pow_const b)
  exact IndepFun.integral_fun_mul_eq_mul_integral hind_pow
    ((Finset.measurable_sum s fun m _ ↦ hZ_meas m).pow_const a).aestronglyMeasurable
    ((hZ_meas i).pow_const b).aestronglyMeasurable

private lemma integral_sq_le_one {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {f : Ω' → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ ω, |f ω| ≤ 1) :
    ∫ ω, f ω ^ 2 ∂ν ≤ 1 := by
  have hfi : Integrable (fun ω ↦ f ω ^ 2) ν :=
    integrable_of_bounded_measurable ν (hf_meas.pow_const 2) 1 fun ω ↦ by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hf_bd ω) 2
  calc
    ∫ ω, f ω ^ 2 ∂ν ≤ ∫ _ω : Ω', (1 : ℝ) ∂ν :=
      integral_mono hfi (integrable_const 1) fun ω ↦ by
        have h1 : |f ω| ^ 2 ≤ (1 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf_bd ω) 2
        simpa [sq_abs] using h1
    _ = 1 := by simp

private lemma integral_pow_four_le_one {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    [IsProbabilityMeasure ν] {f : Ω' → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∀ ω, |f ω| ≤ 1) :
    ∫ ω, f ω ^ 4 ∂ν ≤ 1 := by
  have hfi : Integrable (fun ω ↦ f ω ^ 4) ν :=
    integrable_of_bounded_measurable ν (hf_meas.pow_const 4) 1 fun ω ↦ by
      rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hf_bd ω) 4
  calc
    ∫ ω, f ω ^ 4 ∂ν ≤ ∫ _ω : Ω', (1 : ℝ) ∂ν :=
      integral_mono hfi (integrable_const 1) fun ω ↦ by
        have h1 : |f ω| ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hf_bd ω) 4
        have hsq : f ω ^ 4 = |f ω| ^ 4 := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        linarith
    _ = 1 := by simp

private lemma integral_sum_eq_zero {ι Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsFiniteMeasure ν] {Z : ι → Ω' → ℝ}
    (hZ_meas : ∀ m, Measurable (Z m)) (hZ_bd : ∀ m ω, |Z m ω| ≤ 1)
    (hZ_mean : ∀ m, ∫ ω, Z m ω ∂ν = 0) (s : Finset ι) :
    ∫ ω, ∑ m ∈ s, Z m ω ∂ν = 0 := by
  rw [integral_finsetSum s fun m _ ↦ integrable_of_bounded_measurable ν (hZ_meas m) 1 (hZ_bd m)]
  simp [hZ_mean]

private lemma integral_sum_sq_le {ι Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : ι → Ω' → ℝ} (hZ_indep : iIndepFun Z ν)
    (hZ_meas : ∀ m, Measurable (Z m)) (hZ_bd : ∀ m ω, |Z m ω| ≤ 1)
    (hZ_mean : ∀ m, ∫ ω, Z m ω ∂ν = 0) (s : Finset ι) :
    ∫ ω, (∑ m ∈ s, Z m ω) ^ 2 ∂ν ≤ (s.card : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hS2 : Integrable (fun ω ↦ (∑ m ∈ s, Z m ω) ^ 2) ν :=
      integrable_sum_pow hZ_meas hZ_bd s 2
    have hSZ : Integrable (fun ω ↦ 2 * ((∑ m ∈ s, Z m ω) ^ 1 * Z i ω ^ 1)) ν :=
      (integrable_sum_pow_mul_pow hZ_meas hZ_bd s i 1 1).const_mul 2
    have hS2SZ : Integrable
        (fun ω ↦ (∑ m ∈ s, Z m ω) ^ 2 + 2 * ((∑ m ∈ s, Z m ω) ^ 1 * Z i ω ^ 1)) ν :=
      hS2.add hSZ
    have hZ2 : Integrable (fun ω ↦ Z i ω ^ 2) ν :=
      integrable_of_bounded_measurable ν ((hZ_meas i).pow_const 2) 1 fun ω ↦ by
        rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hZ_bd i ω) 2
    have hexp : (fun ω ↦ (∑ m ∈ insert i s, Z m ω) ^ 2) =
        fun ω ↦ (∑ m ∈ s, Z m ω) ^ 2 + 2 * ((∑ m ∈ s, Z m ω) ^ 1 * Z i ω ^ 1) + Z i ω ^ 2 := by
      funext ω; rw [Finset.sum_insert hi]; ring
    rw [hexp, integral_add hS2SZ hZ2, integral_add hS2 hSZ, integral_const_mul]
    have hcross : ∫ ω, (∑ m ∈ s, Z m ω) ^ 1 * Z i ω ^ 1 ∂ν = 0 := by
      rw [integral_sum_pow_mul_pow hZ_indep hZ_meas hi 1 1]; simp [hZ_mean i]
    rw [hcross, mul_zero, add_zero, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    exact add_le_add ih (integral_sq_le_one (hZ_meas i) (hZ_bd i))

private lemma integral_sum_pow_four_le {ι Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : ι → Ω' → ℝ} (hZ_indep : iIndepFun Z ν)
    (hZ_meas : ∀ m, Measurable (Z m)) (hZ_bd : ∀ m ω, |Z m ω| ≤ 1)
    (hZ_mean : ∀ m, ∫ ω, Z m ω ∂ν = 0) (s : Finset ι) :
    ∫ ω, (∑ m ∈ s, Z m ω) ^ 4 ∂ν ≤ 3 * (s.card : ℝ) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hS4 : Integrable (fun ω ↦ (∑ m ∈ s, Z m ω) ^ 4) ν :=
      integrable_sum_pow hZ_meas hZ_bd s 4
    have h31 : Integrable (fun ω ↦ 4 * ((∑ m ∈ s, Z m ω) ^ 3 * Z i ω ^ 1)) ν :=
      (integrable_sum_pow_mul_pow hZ_meas hZ_bd s i 3 1).const_mul 4
    have h22 : Integrable (fun ω ↦ 6 * ((∑ m ∈ s, Z m ω) ^ 2 * Z i ω ^ 2)) ν :=
      (integrable_sum_pow_mul_pow hZ_meas hZ_bd s i 2 2).const_mul 6
    have h13 : Integrable (fun ω ↦ 4 * ((∑ m ∈ s, Z m ω) ^ 1 * Z i ω ^ 3)) ν :=
      (integrable_sum_pow_mul_pow hZ_meas hZ_bd s i 1 3).const_mul 4
    have hZ4 : Integrable (fun ω ↦ Z i ω ^ 4) ν :=
      integrable_of_bounded_measurable ν ((hZ_meas i).pow_const 4) 1 fun ω ↦ by
        rw [abs_pow]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hZ_bd i ω) 4
    have hexp : (fun ω ↦ (∑ m ∈ insert i s, Z m ω) ^ 4) =
        fun ω ↦ (∑ m ∈ s, Z m ω) ^ 4 + 4 * ((∑ m ∈ s, Z m ω) ^ 3 * Z i ω ^ 1) +
          6 * ((∑ m ∈ s, Z m ω) ^ 2 * Z i ω ^ 2) +
          4 * ((∑ m ∈ s, Z m ω) ^ 1 * Z i ω ^ 3) + Z i ω ^ 4 := by
      funext ω; rw [Finset.sum_insert hi]; ring
    rw [hexp, integral_add5 hS4 h31 h22 h13 hZ4, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have hc31 : ∫ ω, (∑ m ∈ s, Z m ω) ^ 3 * Z i ω ^ 1 ∂ν = 0 := by
      rw [integral_sum_pow_mul_pow hZ_indep hZ_meas hi 3 1]; simp [hZ_mean i]
    have hc13 : ∫ ω, (∑ m ∈ s, Z m ω) ^ 1 * Z i ω ^ 3 ∂ν = 0 := by
      rw [integral_sum_pow_mul_pow hZ_indep hZ_meas hi 1 3]
      simp [integral_sum_eq_zero hZ_meas hZ_bd hZ_mean s]
    have hc22 : ∫ ω, (∑ m ∈ s, Z m ω) ^ 2 * Z i ω ^ 2 ∂ν ≤ (s.card : ℝ) := by
      rw [integral_sum_pow_mul_pow hZ_indep hZ_meas hi 2 2]
      calc
        (∫ ω, (∑ m ∈ s, Z m ω) ^ 2 ∂ν) * ∫ ω, Z i ω ^ 2 ∂ν
            ≤ (s.card : ℝ) * 1 := mul_le_mul
              (integral_sum_sq_le hZ_indep hZ_meas hZ_bd hZ_mean s)
              (integral_sq_le_one (hZ_meas i) (hZ_bd i))
              (integral_nonneg fun _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
        _ = (s.card : ℝ) := mul_one _
    have hZ4_le := integral_pow_four_le_one (ν := ν) (hZ_meas i) (hZ_bd i)
    rw [hc31, hc13, mul_zero, add_zero,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    have hsq : 3 * ((s.card : ℝ) + 1) ^ 2 = 3 * (s.card : ℝ) ^ 2 + 6 * (s.card : ℝ) + 3 := by
      ring
    linarith

private lemma sq_integral_abs_cube_le {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'}
    {S : Ω' → ℝ} (hS2 : Integrable (fun ω ↦ S ω ^ 2) ν)
    (hS3 : Integrable (fun ω ↦ |S ω| ^ (3 : ℕ)) ν) (hS4 : Integrable (fun ω ↦ S ω ^ 4) ν) :
    (∫ ω, |S ω| ^ (3 : ℕ) ∂ν) ^ 2 ≤ (∫ ω, S ω ^ 2 ∂ν) * ∫ ω, S ω ^ 4 ∂ν := by
  let a : ℝ := ∫ ω, S ω ^ 2 ∂ν
  let b : ℝ := ∫ ω, |S ω| ^ (3 : ℕ) ∂ν
  let c : ℝ := ∫ ω, S ω ^ 4 ∂ν
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * a - 2 * t * b + c := by
    have ht2 : Integrable (fun ω ↦ t ^ 2 * S ω ^ 2) ν := hS2.const_mul (t ^ 2)
    have ht1 : Integrable (fun ω ↦ (2 * t) * |S ω| ^ (3 : ℕ)) ν := hS3.const_mul (2 * t)
    have ht21 : Integrable (fun ω ↦ t ^ 2 * S ω ^ 2 - (2 * t) * |S ω| ^ (3 : ℕ)) ν := ht2.sub ht1
    have heq : (fun ω ↦ (t * |S ω| - S ω ^ 2) ^ 2) =
        fun ω ↦ (t ^ 2 * S ω ^ 2 - (2 * t) * |S ω| ^ (3 : ℕ)) + S ω ^ 4 := by
      funext ω
      have h4 : S ω ^ 4 = |S ω| ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
      rw [h4, ← sq_abs (S ω)]; ring
    have hnn : 0 ≤ ∫ ω, (t * |S ω| - S ω ^ 2) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
    rw [heq, integral_add ht21 hS4, integral_sub ht2 ht1, integral_const_mul,
      integral_const_mul] at hnn
    change 0 ≤ t ^ 2 * a - 2 * t * b + c
    linarith
  have ha_nn : 0 ≤ a := integral_nonneg fun _ ↦ sq_nonneg _
  have hb_nn : 0 ≤ b := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
  · rcases eq_or_lt_of_le hb_nn with hb0 | hb_pos
    · change b ^ 2 ≤ a * c; rw [← hb0, ← ha0]; norm_num
    · have hq := hquad ((c + 1) / (2 * b))
      rw [← ha0] at hq
      have hmul : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp
      linarith
  · have hq := hquad (b / a)
    have hmul : (b / a) ^ 2 * a - 2 * (b / a) * b + c = (a * c - b ^ 2) / a := by
      field_simp; ring
    rw [hmul] at hq
    have hmul2 := mul_le_mul_of_nonneg_left hq ha_pos.le
    rw [mul_zero, mul_div_cancel₀ _ ha_pos.ne'] at hmul2
    change b ^ 2 ≤ a * c
    linarith

private lemma integral_abs_sum_cube_le {n : ℕ} {Ω' : Type*} [MeasurableSpace Ω']
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Fin n → Ω' → ℝ} (hZ_indep : iIndepFun Z ν)
    (hZ_meas : ∀ m, Measurable (Z m)) (hZ_bd : ∀ m ω, |Z m ω| ≤ 1)
    (hZ_mean : ∀ m, ∫ ω, Z m ω ∂ν = 0) :
    ∫ ω, |∑ m : Fin n, Z m ω| ^ (3 : ℕ) ∂ν ≤ 2 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  let S : Ω' → ℝ := fun ω ↦ ∑ m : Fin n, Z m ω
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun m _ ↦ hZ_meas m
  have hS2_int : Integrable (fun ω ↦ S ω ^ 2) ν :=
    integrable_sum_pow hZ_meas hZ_bd Finset.univ 2
  have hS4_int : Integrable (fun ω ↦ S ω ^ 4) ν :=
    integrable_sum_pow hZ_meas hZ_bd Finset.univ 4
  have hS3_int : Integrable (fun ω ↦ |S ω| ^ (3 : ℕ)) ν :=
    integrable_of_bounded_measurable ν ((continuous_abs.measurable.comp hS_meas).pow_const 3)
      ((n : ℝ) ^ 3) fun ω ↦ by
        rw [abs_pow, abs_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Fintype.card_fin] using abs_sum_le_card hZ_bd Finset.univ ω) 3
  have hb_sq := sq_integral_abs_cube_le hS2_int hS3_int hS4_int
  have ha_le : ∫ ω, S ω ^ 2 ∂ν ≤ (n : ℝ) := by
    simpa [S, Fintype.card_fin] using
      integral_sum_sq_le hZ_indep hZ_meas hZ_bd hZ_mean (Finset.univ : Finset (Fin n))
  have hc_le : ∫ ω, S ω ^ 4 ∂ν ≤ 3 * (n : ℝ) ^ 2 := by
    simpa [S, Fintype.card_fin] using
      integral_sum_pow_four_le hZ_indep hZ_meas hZ_bd hZ_mean (Finset.univ : Finset (Fin n))
  have hc_nn : 0 ≤ ∫ ω, S ω ^ 4 ∂ν := integral_nonneg fun ω ↦ by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; exact sq_nonneg _
  have h4n : (∫ ω, |S ω| ^ (3 : ℕ) ∂ν) ^ 2 ≤ (2 * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 := by
    have h1 := mul_le_mul ha_le hc_le hc_nn (Nat.cast_nonneg n)
    have h2 : (n : ℝ) * (3 * (n : ℝ) ^ 2) ≤ 4 * (n : ℝ) ^ 3 := by
      have hnn : 0 ≤ (n : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg n) 3
      linarith [show (n : ℝ) * (3 * (n : ℝ) ^ 2) = 3 * (n : ℝ) ^ 3 by ring]
    have h3 : (2 * (n : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 4 * (n : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (3 / 2 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    linarith
  have hsq := sq_le_sq.mp h4n
  have hb_nn : 0 ≤ ∫ ω, |S ω| ^ (3 : ℕ) ∂ν :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  rwa [abs_of_nonneg hb_nn, abs_of_nonneg (by positivity)] at hsq

/-- Explicit $O(n^{-3/2})$ third-moment bound for normalized multinomial entries via a fourth-moment
and Cauchy–Schwarz bound on independent centered bounded indicators. -/
theorem integral_abs_Phat_sub_cube_le {S Ω : Type*} [Fintype S]
    [MeasurableSpace Ω] {μ : Measure Ω} {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) {n : ℕ} (hn : 0 < n) (i : S) {X : Ω → S → ℕ}
    (hX : HasLaw X (multinomialMeasure n (rowSimplex P hP i)) μ)
    {Phat : Ω → Matrix S S ℝ} (hPhat : ∀ ω k, Phat ω i k = (X ω k : ℝ) / (n : ℝ)) (j : S) :
    ∫ ω, |Phat ω i j - P i j| ^ (3 : ℕ) ∂μ ≤
      2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let ν : Measure (Fin n → S) := Measure.pi fun _ : Fin n ↦ categoricalMeasure (rowSimplex P hP i)
  let Z : Fin n → (Fin n → S) → ℝ := fun m x ↦ (if x m = j then (1 : ℝ) else 0) - P i j
  let φ : (S → ℕ) → ℝ := fun c ↦ |(c j : ℝ) / (n : ℝ) - P i j| ^ (3 : ℕ)
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have hPhat_eq : (fun ω ↦ |Phat ω i j - P i j| ^ (3 : ℕ)) = fun ω ↦ φ (X ω) := by
    funext ω; simp [φ, hPhat ω j]
  have hint_law : ∫ ω, |Phat ω i j - P i j| ^ (3 : ℕ) ∂μ =
      ∫ c : S → ℕ, φ c ∂multinomialMeasure n (rowSimplex P hP i) := by
    rw [hPhat_eq]
    exact hX.integral_comp hφ_meas.aestronglyMeasurable
  let count : (Fin n → S) → S → ℕ := fun x k ↦ (Finset.univ.filter fun m : Fin n ↦ x m = k).card
  have hcount_law : HasLaw count (multinomialMeasure n (rowSimplex P hP i)) ν := by
    refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
    simpa [ν, count, Fintype.card_fin] using
      map_card_filter_pi_categoricalMeasure (J := Fin n) (rowSimplex P hP i)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hint_pi : ∫ c : S → ℕ, φ c ∂multinomialMeasure n (rowSimplex P hP i) =
      (n : ℝ)⁻¹ ^ 3 * ∫ x : Fin n → S, |∑ m : Fin n, Z m x| ^ (3 : ℕ) ∂ν := by
    rw [← hcount_law.integral_comp hφ_meas.aestronglyMeasurable, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all ν fun x ↦ ?_)
    have hsum : ∑ m : Fin n, (if x m = j then (1 : ℝ) else 0) = (count x j : ℝ) := by
      simp only [count, Finset.sum_boole]
    have hZ_sum : ∑ m : Fin n, Z m x = (count x j : ℝ) - (n : ℝ) * P i j := by
      simp only [Z, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hdiff : (count x j : ℝ) / (n : ℝ) - P i j = (n : ℝ)⁻¹ * ∑ m : Fin n, Z m x := by
      rw [hZ_sum, mul_sub, div_eq_inv_mul, ← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
    change |(count x j : ℝ) / (n : ℝ) - P i j| ^ (3 : ℕ) =
      (n : ℝ)⁻¹ ^ 3 * |∑ m : Fin n, Z m x| ^ (3 : ℕ)
    rw [hdiff, abs_mul, abs_of_nonneg (by positivity), mul_pow]
  have hindep : iIndepFun (fun (m : Fin n) (x : Fin n → S) ↦ x m) ν :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hZ_indep : iIndepFun Z ν :=
    hindep.comp (fun _ s ↦ (if s = j then (1 : ℝ) else 0) - P i j) fun _ ↦ Measurable.of_discrete
  have hZ_meas : ∀ m : Fin n, Measurable (Z m) := fun m ↦
    (Measurable.of_discrete (f := fun s : S ↦ (if s = j then (1 : ℝ) else 0) - P i j)).comp
      (measurable_pi_apply m)
  have hZ_bd : ∀ m x, |Z m x| ≤ 1 := fun m x ↦ by
    dsimp only [Z]
    have h0 : 0 ≤ P i j := hP.nonneg i j
    have h1 : P i j ≤ 1 :=
      (Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)).trans_eq (hP.row_sum i)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hZ_mean : ∀ m : Fin n, ∫ x, Z m x ∂ν = 0 := fun m ↦ by
    have hmp : MeasurePreserving (fun x : Fin n → S ↦ x m) ν
        (categoricalMeasure (rowSimplex P hP i)) :=
      measurePreserving_eval (fun _ : Fin n ↦ categoricalMeasure (rowSimplex P hP i)) m
    have hi_meas : Measurable (fun s : S ↦ if s = j then (1 : ℝ) else 0) :=
      Measurable.of_discrete
    have hi_ind : Integrable (fun x : Fin n → S ↦ if x m = j then (1 : ℝ) else 0) ν :=
      integrable_of_bounded_measurable ν (hi_meas.comp (measurable_pi_apply m)) 1
        fun x ↦ by split_ifs <;> norm_num
    have hlaw : HasLaw (fun x : Fin n → S ↦ x m) (categoricalMeasure (rowSimplex P hP i)) ν :=
      ⟨hmp.measurable.aemeasurable, hmp.map_eq⟩
    have hcomp : ∫ x : Fin n → S, (if x m = j then (1 : ℝ) else 0) ∂ν =
        ∫ s : S, (if s = j then (1 : ℝ) else 0) ∂categoricalMeasure (rowSimplex P hP i) :=
      hlaw.integral_comp hi_meas.aestronglyMeasurable
    dsimp only [Z]
    rw [integral_sub hi_ind (integrable_const _), hcomp, integral_indicator_categorical,
      coe_rowSimplex_weights]
    simp
  have h3 := integral_abs_sum_cube_le hZ_indep hZ_meas hZ_bd hZ_mean
  calc
    ∫ ω, |Phat ω i j - P i j| ^ (3 : ℕ) ∂μ
        = (n : ℝ)⁻¹ ^ 3 * ∫ x : Fin n → S, |∑ m : Fin n, Z m x| ^ (3 : ℕ) ∂ν := by
          rw [hint_law, hint_pi]
    _ ≤ (n : ℝ)⁻¹ ^ 3 * (2 * (n : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = 2 * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
        have hpow : (n : ℝ)⁻¹ ^ 3 = (n : ℝ) ^ (-3 : ℝ) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
          norm_num
        rw [hpow, mul_left_comm, ← Real.rpow_add hn_pos]
        norm_num

/-- Explicit finite-$n$ bound on `∫ ω, |Zhat P (Phat ω) γ i j| ^ 3 ∂μ` under a multinomial model. -/
theorem integral_abs_Zhat_cube_le {S Ω : Type*} [Fintype S]
    [MeasurableSpace Ω] {μ : Measure Ω} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {b : S → ℝ} {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (i j : S) :
    ∫ ω, |Zhat P (Phat ω) γ i j| ^ (3 : ℕ) ∂μ ≤
      γ ^ 3 * 2 * (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, hn, _, _, _, _, _, _, hmult⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  obtain ⟨X, hX_law, hX_eq⟩ := hmult i
  have hrew : (fun ω ↦ |Zhat P (Phat ω) γ i j| ^ (3 : ℕ)) =
      fun ω ↦ γ ^ 3 * |Phat ω i j - P i j| ^ (3 : ℕ) := by
    funext ω
    rw [Zhat_apply, abs_mul, abs_of_nonneg hγ₀, mul_pow]
  rw [hrew, integral_const_mul]
  have h1 := integral_abs_Phat_sub_cube_le hP (hn i) i hX_law hX_eq j
  exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hγ₀ 3)).trans_eq (by ring)

end MultinomialMoments

/-! ### 2. Exact Truncation Identities & Measurability Helpers -/

section TruncationIdentities

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Exact Neumann truncation identity `(1 - Y)⁻¹ - (1 + Y + Y ^ 2) = Y ^ 3 * (1 - Y)⁻¹`. -/
theorem inv_one_sub_eq_quadratic_add_rem {Y : Matrix S S ℝ} (hY : IsUnit ((1 : Matrix S S ℝ) - Y)) :
    ((1 : Matrix S S ℝ) - Y)⁻¹ = 1 + Y + Y ^ 2 + Y ^ 3 * ((1 : Matrix S S ℝ) - Y)⁻¹ := by
  have hdet : IsUnit ((1 : Matrix S S ℝ) - Y).det := (Matrix.isUnit_iff_isUnit_det _).mp hY
  have hmul : (1 - Y) * ((1 - Y)⁻¹) = 1 := Matrix.mul_nonsing_inv _ hdet
  have hid : (1 + Y + Y ^ 2) * (1 - Y) + Y ^ 3 = (1 : Matrix S S ℝ) := by
    simp only [pow_two, pow_three, Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc]
    abel
  calc
    ((1 : Matrix S S ℝ) - Y)⁻¹
        = 1 * ((1 - Y)⁻¹) := (Matrix.one_mul _).symm
    _ = ((1 + Y + Y ^ 2) * (1 - Y) + Y ^ 3) * ((1 - Y)⁻¹) := by rw [hid]
    _ = (1 + Y + Y ^ 2) * ((1 - Y) * (1 - Y)⁻¹) + Y ^ 3 * (1 - Y)⁻¹ := by
        rw [Matrix.add_mul, Matrix.mul_assoc]
    _ = 1 + Y + Y ^ 2 + Y ^ 3 * (1 - Y)⁻¹ := by rw [hmul, Matrix.mul_one]

/-- Exact quadratic remainder decomposition of `(1 - Y)⁻ᵀ * M * (1 - Y)⁻¹`. -/
theorem inv_transpose_mul_inv_sub_secondOrder {M Y : Matrix S S ℝ}
    (hY : IsUnit ((1 : Matrix S S ℝ) - Y)) :
    let R₁ : Matrix S S ℝ := 1 + Y + Y ^ 2
    let R₃ : Matrix S S ℝ := Y ^ 3 * ((1 : Matrix S S ℝ) - Y)⁻¹
    (((1 : Matrix S S ℝ) - Y)⁻¹)ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹ -
        (M + M * Y + M * Y ^ 2 + Yᵀ * M + (Yᵀ) ^ 2 * M + Yᵀ * M * Y) =
      Yᵀ * M * Y ^ 2 + (Yᵀ) ^ 2 * M * Y + (Yᵀ) ^ 2 * M * Y ^ 2 +
        R₁ᵀ * M * R₃ + R₃ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹ := by
  intro R₁ R₃
  have hR : ((1 : Matrix S S ℝ) - Y)⁻¹ = R₁ + R₃ := inv_one_sub_eq_quadratic_add_rem hY
  have hRt : (((1 : Matrix S S ℝ) - Y)⁻¹)ᵀ = R₁ᵀ + R₃ᵀ := by
    rw [hR, Matrix.transpose_add]
  have hR₁t : R₁ᵀ = 1 + Yᵀ + (Yᵀ) ^ 2 := by
    simp only [R₁, Matrix.transpose_add, Matrix.transpose_one, sq, Matrix.transpose_mul]
  have hmain : R₁ᵀ * M * R₁ =
      (M + M * Y + M * Y ^ 2 + Yᵀ * M + (Yᵀ) ^ 2 * M + Yᵀ * M * Y) +
        (Yᵀ * M * Y ^ 2 + (Yᵀ) ^ 2 * M * Y + (Yᵀ) ^ 2 * M * Y ^ 2) := by
    rw [hR₁t]
    simp only [R₁, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    abel
  calc
    (((1 : Matrix S S ℝ) - Y)⁻¹)ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹ -
        (M + M * Y + M * Y ^ 2 + Yᵀ * M + (Yᵀ) ^ 2 * M + Yᵀ * M * Y)
        = (R₁ᵀ + R₃ᵀ) * M * (R₁ + R₃) -
            (M + M * Y + M * Y ^ 2 + Yᵀ * M + (Yᵀ) ^ 2 * M + Yᵀ * M * Y) := by rw [hRt, hR]
    _ = (R₁ᵀ * M * R₁ + R₁ᵀ * M * R₃ + R₃ᵀ * M * (R₁ + R₃)) -
          (M + M * Y + M * Y ^ 2 + Yᵀ * M + (Yᵀ) ^ 2 * M + Yᵀ * M * Y) := by
          rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add (R₁ᵀ * M) R₁ R₃]
    _ = Yᵀ * M * Y ^ 2 + (Yᵀ) ^ 2 * M * Y + (Yᵀ) ^ 2 * M * Y ^ 2 +
          R₁ᵀ * M * R₃ + R₃ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹ := by
          rw [hmain, ← hR]; abel

end TruncationIdentities

section TripleAndRemainderBounds

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma abs_Yhat_entry_le_bound {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (j k : S) :
    |Yhat P Phat γ j k| ≤ 2 * γ / (1 - γ) := by
  let _ : Nonempty S := ⟨j⟩
  exact (abs_entry_le_matrixLinftyNorm (Yhat P Phat γ) j k).trans
    (matrixLinftyNorm_Yhat_le_two hP hPhat hγ₀ hγ₁)

private lemma abs_one_sub_Yhat_inv_entry_le_bound {P Phat : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (j k : S) :
    |((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ j k| ≤ (1 + γ) / (1 - γ) := by
  let _ : Nonempty S := ⟨j⟩
  exact (abs_entry_le_matrixLinftyNorm _ j k).trans
    (matrixLinftyNorm_one_sub_Yhat_inv_le hP hPhat hγ₀ hγ₁)

private lemma measurable_Yhat_entry_rem {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ)
    (γ : ℝ) {Phat : Ω → Matrix S S ℝ} (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i))
    (a d : S) :
    Measurable (fun ω ↦ Yhat P (Phat ω) γ a d) := by
  have heq : (fun ω ↦ Yhat P (Phat ω) γ a d) =
      fun ω ↦ ∑ k : S, γ * (Phat ω a k - P a k) * (bellmanOp P γ)⁻¹ k d := by
    funext ω; simp [Yhat_apply, Zhat_apply]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (measurable_const.mul
      (((measurable_pi_apply k).comp (hPhat_meas a)).sub measurable_const)).mul measurable_const

private lemma measurable_mat_det {Ω : Type*} [MeasurableSpace Ω] {A : Ω → Matrix S S ℝ}
    (hA : ∀ r s, Measurable (fun ω ↦ A ω r s)) : Measurable (fun ω ↦ (A ω).det) := by
  have heq : (fun ω ↦ (A ω).det) = fun ω ↦
      ∑ σ : Equiv.Perm S, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : S, A ω (σ i) i := by
    funext ω; simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i)

private lemma measurable_one_sub_Yhat_inv_entry_rem {Ω : Type*} [MeasurableSpace Ω]
    (P : Matrix S S ℝ) (γ : ℝ) {Phat : Ω → Matrix S S ℝ}
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) (a d : S) :
    Measurable (fun ω ↦ ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ a d) := by
  let A (ω : Ω) : Matrix S S ℝ := (1 : Matrix S S ℝ) - Yhat P (Phat ω) γ
  have hA : ∀ r s, Measurable (fun ω ↦ A ω r s) := fun r s ↦
    measurable_const.sub (measurable_Yhat_entry_rem P γ hPhat_meas r s)
  have hadj : Measurable (fun ω ↦ (A ω).adjugate a d) := by
    simp_rw [Matrix.adjugate_apply]
    refine measurable_mat_det fun r s ↦ ?_
    by_cases hr : r = d <;> simp only [Matrix.updateRow_apply, hr, ↓reduceIte]
    · exact measurable_const
    · exact hA r s
  have hring : (Ring.inverse : ℝ → ℝ) = Inv.inv :=
    funext fun x ↦ by by_cases hx : x = 0 <;> simp [hx, Ring.inverse]
  have heq : (fun ω ↦ (A ω)⁻¹ a d) = fun ω ↦ ((A ω).det)⁻¹ * (A ω).adjugate a d := by
    funext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, hring]
  rw [heq]
  exact (measurable_mat_det hA).inv.mul hadj

private lemma measurable_abs_fun {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) :
    Measurable (fun ω ↦ |f ω|) :=
  continuous_abs.measurable.comp hf

omit [DecidableEq S] in
private lemma sum_cube_le_card_sq_mul_sum_cube {f : S → ℝ} (hf : ∀ k, 0 ≤ f k) :
    (∑ k : S, f k) ^ 3 ≤ (Fintype.card S : ℝ) ^ 2 * ∑ k : S, f k ^ 3 := by
  have h1 : 2 * ((Fintype.card S : ℝ) * ∑ k : S, f k ^ 2 - (∑ k : S, f k) ^ 2) =
      ∑ k : S, ∑ l : S, (f k - f l) ^ 2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hsq : (∑ k : S, f k) ^ 2 ≤ (Fintype.card S : ℝ) * ∑ k : S, f k ^ 2 := by
    have hnn : 0 ≤ ∑ k : S, ∑ l : S, (f k - f l) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have h2 : 2 * ((Fintype.card S : ℝ) * ∑ k : S, f k ^ 3 -
      (∑ k : S, f k ^ 2) * ∑ k : S, f k) =
      ∑ k : S, ∑ l : S, (f k - f l) ^ 2 * (f k + f l) := by
    have hpt : ∀ k l : S, (f k - f l) ^ 2 * (f k + f l) =
        f k ^ 3 - f k ^ 2 * f l - f k * f l ^ 2 + f l ^ 3 := fun k l ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hcheb : (∑ k : S, f k ^ 2) * ∑ k : S, f k ≤ (Fintype.card S : ℝ) * ∑ k : S, f k ^ 3 := by
    have hnn : 0 ≤ ∑ k : S, ∑ l : S, (f k - f l) ^ 2 * (f k + f l) :=
      Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (sq_nonneg _) (add_nonneg (hf k) (hf l))
    linarith
  have hsum_nn : 0 ≤ ∑ k : S, f k := Finset.sum_nonneg fun k _ ↦ hf k
  calc
    (∑ k : S, f k) ^ 3 = (∑ k : S, f k) ^ 2 * ∑ k : S, f k := by ring
    _ ≤ ((Fintype.card S : ℝ) * ∑ k : S, f k ^ 2) * ∑ k : S, f k :=
        mul_le_mul_of_nonneg_right hsq hsum_nn
    _ = (Fintype.card S : ℝ) * ((∑ k : S, f k ^ 2) * ∑ k : S, f k) := by ring
    _ ≤ (Fintype.card S : ℝ) * ((Fintype.card S : ℝ) * ∑ k : S, f k ^ 3) :=
        mul_le_mul_of_nonneg_left hcheb (Nat.cast_nonneg _)
    _ = (Fintype.card S : ℝ) ^ 2 * ∑ k : S, f k ^ 3 := by ring

private lemma abs_Yhat_cube_le_sum_Zhat_cube {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i j : S) :
    |Yhat P Phat γ i j| ^ (3 : ℕ) ≤
      ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 2) * ∑ k : S, |Zhat P Phat γ i k| ^ (3 : ℕ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hsum_abs : |Yhat P Phat γ i j| ≤ (1 - γ)⁻¹ * ∑ k : S, |Zhat P Phat γ i k| := by
    rw [Yhat_apply]
    calc
      |∑ k : S, Zhat P Phat γ i k * (bellmanOp P γ)⁻¹ k j|
          ≤ ∑ k : S, |Zhat P Phat γ i k * (bellmanOp P γ)⁻¹ k j| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : S, |Zhat P Phat γ i k| * |(bellmanOp P γ)⁻¹ k j| := by simp_rw [abs_mul]
      _ ≤ ∑ k : S, |Zhat P Phat γ i k| * (1 - γ)⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          rw [abs_of_nonneg (bellmanOp_inv_nonneg hP hγ₀ hγ₁ k j)]
          exact bellmanOp_inv_le_inv hP hγ₀ hγ₁ k j
      _ = (1 - γ)⁻¹ * ∑ k : S, |Zhat P Phat γ i k| := by rw [← Finset.sum_mul, mul_comm]
  have hpow3 : |Yhat P Phat γ i j| ^ (3 : ℕ) ≤
      ((1 - γ)⁻¹ * ∑ k : S, |Zhat P Phat γ i k|) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (abs_nonneg _) hsum_abs 3
  have hjensen : (∑ k : S, |Zhat P Phat γ i k|) ^ (3 : ℕ) ≤
      (Fintype.card S : ℝ) ^ 2 * ∑ k : S, |Zhat P Phat γ i k| ^ (3 : ℕ) :=
    sum_cube_le_card_sq_mul_sum_cube fun _ ↦ abs_nonneg _
  calc
    |Yhat P Phat γ i j| ^ (3 : ℕ)
        ≤ ((1 - γ)⁻¹ * ∑ k : S, |Zhat P Phat γ i k|) ^ (3 : ℕ) := hpow3
    _ = (1 - γ)⁻¹ ^ 3 * (∑ k : S, |Zhat P Phat γ i k|) ^ (3 : ℕ) := mul_pow _ _ 3
    _ ≤ (1 - γ)⁻¹ ^ 3 * ((Fintype.card S : ℝ) ^ 2 * ∑ k : S, |Zhat P Phat γ i k| ^ (3 : ℕ)) :=
        mul_le_mul_of_nonneg_left hjensen (by positivity)
    _ = ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 2) * ∑ k : S, |Zhat P Phat γ i k| ^ (3 : ℕ) := by
        ring

private lemma abs_mul_three_le_sum_cube {a b c : ℝ} :
    |a * b * c| ≤ (|a| ^ 3 + |b| ^ 3 + |c| ^ 3) / 3 := by
  have h4 : 0 ≤ (|a| + |b| + |c|) * ((|a| - |b|) ^ 2 + (|b| - |c|) ^ 2 + (|c| - |a|) ^ 2) := by
    positivity
  have hident : 2 * (|a| ^ 3 + |b| ^ 3 + |c| ^ 3 - 3 * (|a| * |b| * |c|)) =
      (|a| + |b| + |c|) * ((|a| - |b|) ^ 2 + (|b| - |c|) ^ 2 + (|c| - |a|) ^ 2) := by ring
  rw [abs_mul, abs_mul]
  linarith

private lemma integrable_abs_Yhat_triple {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) (i₁ j₁ i₂ j₂ i₃ j₃ : S) :
    Integrable (fun ω ↦
      |Yhat P (Phat ω) γ i₁ j₁ * Yhat P (Phat ω) γ i₂ j₂ * Yhat P (Phat ω) γ i₃ j₃|) μ := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hB : 0 ≤ 2 * γ / (1 - γ) := by positivity
  refine integrable_of_bounded_measurable μ
    (measurable_abs_fun (((measurable_Yhat_entry_rem P γ hPhat_meas i₁ j₁).mul
      (measurable_Yhat_entry_rem P γ hPhat_meas i₂ j₂)).mul
      (measurable_Yhat_entry_rem P γ hPhat_meas i₃ j₃)))
    ((2 * γ / (1 - γ)) ^ 3) fun ω ↦ ?_
  rw [abs_abs, abs_mul, abs_mul]
  exact (mul_le_mul (mul_le_mul (abs_Yhat_entry_le_bound hP (hPhat ω) hγ₀ hγ₁ i₁ j₁)
    (abs_Yhat_entry_le_bound hP (hPhat ω) hγ₀ hγ₁ i₂ j₂) (abs_nonneg _) hB)
    (abs_Yhat_entry_le_bound hP (hPhat ω) hγ₀ hγ₁ i₃ j₃) (abs_nonneg _) (by positivity)).trans_eq
    (by ring)

private lemma integrable_abs_Yhat_cube {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) (a d : S) :
    Integrable (fun ω ↦ |Yhat P (Phat ω) γ a d| ^ (3 : ℕ)) μ :=
  integrable_of_bounded_measurable μ
    ((measurable_abs_fun (measurable_Yhat_entry_rem P γ hPhat_meas a d)).pow_const 3)
    ((2 * γ / (1 - γ)) ^ 3) fun ω ↦ by
      rw [abs_pow, abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_Yhat_entry_le_bound hP (hPhat ω) hγ₀ hγ₁ a d) 3

private lemma integral_abs_Yhat_cube_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a d : S) :
    ∫ ω, |Yhat P (Phat ω) γ a d| ^ (3 : ℕ) ∂μ ≤
      ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hZ_int (k : S) : Integrable (fun ω ↦ |Zhat P (Phat ω) γ a k| ^ (3 : ℕ)) μ := by
    have hm : Measurable (fun ω ↦ Zhat P (Phat ω) γ a k) := by
      simp only [Zhat_apply]
      exact measurable_const.mul
        (((measurable_pi_apply k).comp (hPhat_meas a)).sub measurable_const)
    refine integrable_of_bounded_measurable μ ((measurable_abs_fun hm).pow_const 3)
      ((2 * γ) ^ 3) fun ω ↦ ?_
    rw [abs_pow, abs_abs, Zhat_apply, abs_mul, abs_of_nonneg hγ₀]
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have hdiff : |Phat ω a k - P a k| ≤ 2 := by
      have := abs_sub (Phat ω a k) (P a k)
      rw [abs_of_nonneg ((hPhat ω).nonneg a k), abs_of_nonneg (hP.nonneg a k)] at this
      have hPhat_le : Phat ω a k ≤ 1 :=
        (Finset.single_le_sum (fun l _ ↦ (hPhat ω).nonneg a l) (Finset.mem_univ k)).trans_eq
          ((hPhat ω).row_sum a)
      have hP_le : P a k ≤ 1 :=
        (Finset.single_le_sum (fun l _ ↦ hP.nonneg a l) (Finset.mem_univ k)).trans_eq
          (hP.row_sum a)
      linarith
    exact (mul_le_mul_of_nonneg_left hdiff hγ₀).trans_eq (by ring)
  have hsum_int : Integrable (fun ω ↦
      ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 2) *
        ∑ k : S, |Zhat P (Phat ω) γ a k| ^ (3 : ℕ)) μ :=
    (integrable_finsetSum Finset.univ fun k _ ↦ hZ_int k).const_mul _
  calc
    ∫ ω, |Yhat P (Phat ω) γ a d| ^ (3 : ℕ) ∂μ
        ≤ ∫ ω, ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 2) *
            ∑ k : S, |Zhat P (Phat ω) γ a k| ^ (3 : ℕ) ∂μ :=
          integral_mono (integrable_abs_Yhat_cube hP hγ₀ hγ₁ hPhat hPhat_meas a d) hsum_int fun ω ↦
            abs_Yhat_cube_le_sum_Zhat_cube hP hγ₀ hγ₁ a d
    _ = ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 2) *
          ∑ k : S, ∫ ω, |Zhat P (Phat ω) γ a k| ^ (3 : ℕ) ∂μ := by
        rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hZ_int k]
    _ ≤ ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 2) *
          ∑ _k : S, (γ ^ 3 * 2 * (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          integral_abs_Zhat_cube_le hP hmodel hγ₀ a k) (by positivity)
    _ = ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Uniform multinomial expectation bound on `𝔼[|Yhat i₁ j₁ * Yhat i₂ j₂ * Yhat i₃ j₃|]`. -/
theorem integral_abs_Yhat_triple_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (i₁ j₁ i₂ j₂ i₃ j₃ : S) :
    ∫ ω, |Yhat P (Phat ω) γ i₁ j₁ * Yhat P (Phat ω) γ i₂ j₂ * Yhat P (Phat ω) γ i₃ j₃| ∂μ ≤
      ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hcube_int (a d : S) := integrable_abs_Yhat_cube (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas a d
  have h12 : Integrable (fun ω ↦
      |Yhat P (Phat ω) γ i₁ j₁| ^ (3 : ℕ) + |Yhat P (Phat ω) γ i₂ j₂| ^ (3 : ℕ)) μ :=
    (hcube_int i₁ j₁).add (hcube_int i₂ j₂)
  have htrip_int : Integrable (fun ω ↦
      (|Yhat P (Phat ω) γ i₁ j₁| ^ (3 : ℕ) + |Yhat P (Phat ω) γ i₂ j₂| ^ (3 : ℕ) +
        |Yhat P (Phat ω) γ i₃ j₃| ^ (3 : ℕ)) / 3) μ :=
    (h12.add (hcube_int i₃ j₃)).div_const 3
  have hprod_int :=
    integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas i₁ j₁ i₂ j₂ i₃ j₃
  calc
    ∫ ω, |Yhat P (Phat ω) γ i₁ j₁ * Yhat P (Phat ω) γ i₂ j₂ * Yhat P (Phat ω) γ i₃ j₃| ∂μ
        ≤ ∫ ω, (|Yhat P (Phat ω) γ i₁ j₁| ^ (3 : ℕ) + |Yhat P (Phat ω) γ i₂ j₂| ^ (3 : ℕ) +
            |Yhat P (Phat ω) γ i₃ j₃| ^ (3 : ℕ)) / 3 ∂μ :=
          integral_mono hprod_int htrip_int fun ω ↦ abs_mul_three_le_sum_cube
    _ = ((∫ ω, |Yhat P (Phat ω) γ i₁ j₁| ^ (3 : ℕ) ∂μ) +
          (∫ ω, |Yhat P (Phat ω) γ i₂ j₂| ^ (3 : ℕ) ∂μ) +
          (∫ ω, |Yhat P (Phat ω) γ i₃ j₃| ^ (3 : ℕ) ∂μ)) / 3 := by
        rw [integral_div, integral_add h12 (hcube_int i₃ j₃),
          integral_add (hcube_int i₁ j₁) (hcube_int i₂ j₂)]
    _ ≤ (((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
            (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) +
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
            (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) +
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
            (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) / 3 := by
        refine div_le_div_of_nonneg_right (add_le_add (add_le_add
          (integral_abs_Yhat_cube_le hP hmodel hγ₀ hγ₁ i₁ j₁)
          (integral_abs_Yhat_cube_le hP hmodel hγ₀ hγ₁ i₂ j₂))
          (integral_abs_Yhat_cube_le hP hmodel hγ₀ hγ₁ i₃ j₃)) (by norm_num)
    _ = ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by ring

private lemma r3_entry_eq {Y : Matrix S S ℝ} (a d : S) :
    (Y ^ 3 * ((1 : Matrix S S ℝ) - Y)⁻¹) a d =
      ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
        (Y a i₁ * Y i₁ i₂ * Y i₂ i₃) * ((1 : Matrix S S ℝ) - Y)⁻¹ i₃ d := by
  simp only [pow_three, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦ by ring

private lemma measurable_r3_entry {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (γ : ℝ)
    {Phat : Ω → Matrix S S ℝ} (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) (a d : S) :
    Measurable (fun ω ↦
      (Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) a d) := by
  have heq : (fun ω ↦
      (Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) a d) =
      fun ω ↦ ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
        (Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃) *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ i₃ d :=
    funext fun ω ↦ r3_entry_eq a d
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i₁ _ ↦
    Finset.measurable_sum Finset.univ fun i₂ _ ↦ Finset.measurable_sum Finset.univ fun i₃ _ ↦
      (((measurable_Yhat_entry_rem P γ hPhat_meas a i₁).mul
        (measurable_Yhat_entry_rem P γ hPhat_meas i₁ i₂)).mul
        (measurable_Yhat_entry_rem P γ hPhat_meas i₂ i₃)).mul
        (measurable_one_sub_Yhat_inv_entry_rem P γ hPhat_meas i₃ d)

private lemma abs_r3_entry_le {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a d : S) :
    |(Yhat P Phat γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹) a d| ≤
      (Fintype.card S : ℝ) ^ 3 * ((2 * γ / (1 - γ)) ^ 3 * ((1 + γ) / (1 - γ))) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let B := 2 * γ / (1 - γ)
  let R := (1 + γ) / (1 - γ)
  have hB : 0 ≤ B := by positivity
  rw [r3_entry_eq]
  calc
    |∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
        (Yhat P Phat γ a i₁ * Yhat P Phat γ i₁ i₂ * Yhat P Phat γ i₂ i₃) *
          ((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ i₃ d|
        ≤ ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
            |(Yhat P Phat γ a i₁ * Yhat P Phat γ i₁ i₂ * Yhat P Phat γ i₂ i₃) *
              ((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ i₃ d| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _i₁ : S, ∑ _i₂ : S, ∑ _i₃ : S, (B ^ 3 * R) := by
        refine Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
          Finset.sum_le_sum fun i₃ _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul (mul_le_mul
          (abs_Yhat_entry_le_bound hP hPhat hγ₀ hγ₁ a i₁)
          (abs_Yhat_entry_le_bound hP hPhat hγ₀ hγ₁ i₁ i₂) (abs_nonneg _) hB)
          (abs_Yhat_entry_le_bound hP hPhat hγ₀ hγ₁ i₂ i₃) (abs_nonneg _) (by positivity))
          (abs_one_sub_Yhat_inv_entry_le_bound hP hPhat hγ₀ hγ₁ i₃ d) (abs_nonneg _)
          (by positivity)).trans_eq (by ring)
    _ = (Fintype.card S : ℝ) ^ 3 * (B ^ 3 * R) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma integrable_abs_r3_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) (a d : S) :
    Integrable (fun ω ↦
      |(Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) a d|) μ :=
  integrable_of_bounded_measurable μ
    (measurable_abs_fun (measurable_r3_entry P γ hPhat_meas a d))
    ((Fintype.card S : ℝ) ^ 3 * ((2 * γ / (1 - γ)) ^ 3 * ((1 + γ) / (1 - γ)))) fun ω ↦ by
      rw [abs_abs]
      exact abs_r3_entry_le hP (hPhat ω) hγ₀ hγ₁ a d

/-- Uniform expectation bound on `|(Yhat ^ 3 * (1 - Yhat)⁻¹) a d|`. -/
theorem integral_abs_Yhat_cube_mul_one_sub_inv_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (a d : S) :
    ∫ ω, |((Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) a d)| ∂μ ≤
      ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
        ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let R := (1 + γ) / (1 - γ)
  have hR : 0 ≤ R := by positivity
  have hpt_le (ω : Ω) :
      |(Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) a d| ≤
        R * ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
          |Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃| := by
    rw [r3_entry_eq, Finset.mul_sum]
    calc
      |∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
          (Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃) *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ i₃ d|
          ≤ ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
              |(Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃) *
                ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ i₃ d| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ i₁ : S, R * ∑ i₂ : S, ∑ i₃ : S,
            |Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃| := by
          refine Finset.sum_le_sum fun i₁ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i₂ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i₃ _ ↦ ?_
          rw [abs_mul, mul_comm R]
          exact mul_le_mul_of_nonneg_left
            (abs_one_sub_Yhat_inv_entry_le_bound hP (hPhat ω) hγ₀ hγ₁ i₃ d) (abs_nonneg _)
  have htrip_int (i₁ i₂ i₃ : S) :=
    integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas a i₁ i₁ i₂ i₂ i₃
  have hrhs_int : Integrable (fun ω ↦ R * ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
      |Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃|) μ :=
    (integrable_finsetSum Finset.univ fun i₁ _ ↦ integrable_finsetSum Finset.univ fun i₂ _ ↦
      integrable_finsetSum Finset.univ fun i₃ _ ↦ htrip_int i₁ i₂ i₃).const_mul R
  have hlhs_int := integrable_abs_r3_entry (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas a d
  calc
    ∫ ω, |((Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) a d)| ∂μ
        ≤ ∫ ω, R * ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
            |Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃| ∂μ :=
          integral_mono hlhs_int hrhs_int hpt_le
    _ = R * ∑ i₁ : S, ∑ i₂ : S, ∑ i₃ : S,
          ∫ ω, |Yhat P (Phat ω) γ a i₁ * Yhat P (Phat ω) γ i₁ i₂ * Yhat P (Phat ω) γ i₂ i₃| ∂μ := by
        rw [integral_const_mul, integral_sum3 htrip_int]
    _ ≤ R * ∑ _i₁ : S, ∑ _i₂ : S, ∑ _i₃ : S,
          (((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
            (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i₁ _ ↦
          Finset.sum_le_sum fun i₂ _ ↦ Finset.sum_le_sum fun i₃ _ ↦
            integral_abs_Yhat_triple_le hP hmodel hγ₀ hγ₁ a i₁ i₁ i₂ i₂ i₃) hR
    _ = ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        simp [R, Finset.sum_const, nsmul_eq_mul]; ring

/-- Explicit uniform remainder prefactor `C_den` for each matrix entry of the second-order
denominator expansion. -/
def secondOrderRemEntryConst (N : ℕ) (γ M_l1 : ℝ) : ℝ :=
  let B := 2 * γ / (1 - γ)
  let R := (1 + γ) / (1 - γ)
  let c_trip := (1 - γ)⁻¹ ^ 3 * (N : ℝ) ^ 3 * γ ^ 3 * 2
  M_l1 * ((2 * (N : ℝ) + (N : ℝ) ^ 2 * B) +
    (1 + B + (N : ℝ) * B ^ 2 + R) * (N : ℝ) ^ 3 * R) * c_trip

/-- Definitional formula for `secondOrderRemEntryConst`. -/
lemma secondOrderRemEntryConst_def (N : ℕ) (γ M_l1 : ℝ) :
    secondOrderRemEntryConst N γ M_l1 =
      let B := 2 * γ / (1 - γ)
      let R := (1 + γ) / (1 - γ)
      let c_trip := (1 - γ)⁻¹ ^ 3 * (N : ℝ) ^ 3 * γ ^ 3 * 2
      M_l1 * ((2 * (N : ℝ) + (N : ℝ) ^ 2 * B) +
        (1 + B + (N : ℝ) * B ^ 2 + R) * (N : ℝ) ^ 3 * R) * c_trip := (rfl)

/-- Nonnegativity of `secondOrderRemEntryConst`. -/
theorem secondOrderRemEntryConst_nonneg (N : ℕ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {M_l1 : ℝ} (hM : 0 ≤ M_l1) :
    0 ≤ secondOrderRemEntryConst N γ M_l1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [secondOrderRemEntryConst_def]
  positivity

/-- Uniform $O(n^{-3/2})$ entrywise remainder bound for `M * (Yhat ^ 3 * (1 - Yhat)⁻¹)`. -/
theorem integral_abs_numRem_entry_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (a d : S) :
    ∫ ω, |((M * (Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)) a d)|
        ∂μ ≤
      (∑ k : S, |M a k|) * ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
        ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let R3 (ω : Ω) := Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹
  have hr3_int (k : S) : Integrable (fun ω ↦ |M a k| * |R3 ω k d|) μ :=
    (integrable_abs_r3_entry (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas k d).const_mul _
  have hm_lhs : Measurable (fun ω ↦ |(M * R3 ω) a d|) :=
    measurable_abs_fun (Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_r3_entry P γ hPhat_meas k d))
  have hlhs_int : Integrable (fun ω ↦ |(M * R3 ω) a d|) μ := by
    let B := 2 * γ / (1 - γ)
    let R := (1 + γ) / (1 - γ)
    refine integrable_of_bounded_measurable μ hm_lhs
      ((∑ k : S, |M a k|) * ((Fintype.card S : ℝ) ^ 3 * (B ^ 3 * R))) fun ω ↦ ?_
    rw [abs_abs, Matrix.mul_apply]
    calc
      |∑ k : S, M a k * R3 ω k d| ≤ ∑ k : S, |M a k| * |R3 ω k d| := by
        simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun k ↦ M a k * R3 ω k d) Finset.univ
      _ ≤ ∑ k : S, |M a k| * ((Fintype.card S : ℝ) ^ 3 * (B ^ 3 * R)) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (abs_r3_entry_le hP (hPhat ω) hγ₀ hγ₁ k d) (abs_nonneg _)
      _ = (∑ k : S, |M a k|) * ((Fintype.card S : ℝ) ^ 3 * (B ^ 3 * R)) := by
          rw [← Finset.sum_mul]
  calc
    ∫ ω, |(M * R3 ω) a d| ∂μ
        ≤ ∫ ω, ∑ k : S, |M a k| * |R3 ω k d| ∂μ :=
          integral_mono hlhs_int (integrable_finsetSum Finset.univ fun k _ ↦ hr3_int k) fun ω ↦ by
            rw [Matrix.mul_apply]
            simpa [abs_mul] using Finset.abs_sum_le_sum_abs (fun k ↦ M a k * R3 ω k d) Finset.univ
    _ = ∑ k : S, |M a k| * ∫ ω, |R3 ω k d| ∂μ := by
        rw [integral_finsetSum Finset.univ fun k _ ↦ hr3_int k]
        exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
    _ ≤ ∑ k : S, |M a k| * ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
            (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (integral_abs_Yhat_cube_mul_one_sub_inv_le hP hmodel hγ₀ hγ₁ k d) (abs_nonneg _)
    _ = (∑ k : S, |M a k|) * ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [← Finset.sum_mul]; ring

omit [DecidableEq S] in
private lemma measurable_mat_mul_entry {Ω : Type*} [MeasurableSpace Ω] {A B : Ω → Matrix S S ℝ}
    (hA : ∀ r s, Measurable (fun ω ↦ A ω r s)) (hB : ∀ r s, Measurable (fun ω ↦ B ω r s))
    (r s : S) : Measurable (fun ω ↦ (A ω * B ω) r s) := by
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦ (hA r k).mul (hB k s)

private lemma measurable_denRem_entry {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ)
    (γ : ℝ) {Phat : Ω → Matrix S S ℝ} (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i))
    (M : Matrix S S ℝ) (a d : S) :
    Measurable (fun ω ↦ |((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ -
        (M + M * Yhat P (Phat ω) γ + M * Yhat P (Phat ω) γ ^ 2 +
          (Yhat P (Phat ω) γ)ᵀ * M + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M +
          (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ)) a d|) := by
  have hm_Y := measurable_Yhat_entry_rem P γ hPhat_meas
  have hm_inv := measurable_one_sub_Yhat_inv_entry_rem P γ hPhat_meas
  have hm_Yt : ∀ r s, Measurable (fun ω ↦ (Yhat P (Phat ω) γ)ᵀ r s) := fun r s ↦ hm_Y s r
  have hm_invt : ∀ r s, Measurable (fun ω ↦ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ r s) :=
    fun r s ↦ hm_inv s r
  have hm_M : ∀ r s, Measurable (fun _ : Ω ↦ M r s) := fun _ _ ↦ measurable_const
  have hm_Y2 : ∀ r s, Measurable (fun ω ↦ (Yhat P (Phat ω) γ ^ 2) r s) := fun r s ↦ by
    simpa only [sq] using measurable_mat_mul_entry hm_Y hm_Y r s
  have hm_Yt2 : ∀ r s, Measurable (fun ω ↦ (((Yhat P (Phat ω) γ)ᵀ) ^ 2) r s) := fun r s ↦ by
    simpa only [sq] using measurable_mat_mul_entry hm_Yt hm_Yt r s
  have hm_lhs : Measurable (fun ω ↦
      ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) a d) :=
    measurable_mat_mul_entry (measurable_mat_mul_entry hm_invt hm_M) hm_inv a d
  have hm_quad : Measurable (fun ω ↦
      (M + M * Yhat P (Phat ω) γ + M * Yhat P (Phat ω) γ ^ 2 +
        (Yhat P (Phat ω) γ)ᵀ * M + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M +
        (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ) a d) := by
    simp only [Matrix.add_apply]
    exact ((((((hm_M a d).add (measurable_mat_mul_entry hm_M hm_Y a d)).add
      (measurable_mat_mul_entry hm_M hm_Y2 a d)).add
      (measurable_mat_mul_entry hm_Yt hm_M a d)).add
      (measurable_mat_mul_entry hm_Yt2 hm_M a d)).add
      (measurable_mat_mul_entry (measurable_mat_mul_entry hm_Yt hm_M) hm_Y a d))
  exact measurable_abs_fun (hm_lhs.sub hm_quad)

private lemma denRem_hb1 (Y M : Matrix S S ℝ) (a d : S) :
    |(Yᵀ * M * Y ^ 2) a d| ≤
      ∑ i : S, ∑ j : S, ∑ k : S, |M i j| * |Y i a * Y j k * Y k d| := by
  have heq : (Yᵀ * M * Y ^ 2) a d = ∑ i : S, ∑ j : S, ∑ k : S,
      M i j * (Y i a * Y j k * Y k d) := by
    simp only [sq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    have h1 : ∀ j : S, (∑ i : S, ∑ k : S, Y i a * M i j * (Y j k * Y k d)) =
        ∑ i : S, ∑ k : S, M i j * (Y i a * Y j k * Y k d) :=
      fun j ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    conv_lhs => enter [2, x]; rw [Finset.sum_comm]; rw [h1 x]
    rw [Finset.sum_comm]
  rw [heq]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      Finset.abs_sum_le_sum_abs _ _))).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ abs_mul _ _

private lemma denRem_hb2 (Y M : Matrix S S ℝ) (a d : S) :
    |((Yᵀ) ^ 2 * M * Y) a d| ≤
      ∑ i : S, ∑ j : S, ∑ k : S, |M j k| * |Y i a * Y j i * Y k d| := by
  have heq : ((Yᵀ) ^ 2 * M * Y) a d = ∑ i : S, ∑ j : S, ∑ k : S,
      M j k * (Y i a * Y j i * Y k d) := by
    simp only [sq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    conv_lhs => enter [2, k]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
      Finset.abs_sum_le_sum_abs _ _))).trans_eq ?_
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ abs_mul _ _

private lemma denRem_hb3 {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : Matrix S S ℝ) (a d : S) :
    let Y := Yhat P Phat γ
    |((Yᵀ) ^ 2 * M * Y ^ 2) a d| ≤
      (2 * γ / (1 - γ)) * ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S,
        |M j k| * |Y i a * Y j i * Y k l| := by
  intro Y
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let B := 2 * γ / (1 - γ)
  have heq : ((Yᵀ) ^ 2 * M * Y ^ 2) a d = ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S,
      M j k * (Y i a * Y j i * Y k l) * Y l d := by
    calc
      ((Yᵀ) ^ 2 * M * Y ^ 2) a d
          = ∑ k : S, ∑ j : S, ((Yᵀ) ^ 2) a j * M j k * (Y ^ 2) k d := by
            simp only [Matrix.mul_apply, Finset.sum_mul]
      _ = ∑ k : S, ∑ j : S, ∑ i : S, ∑ l : S,
            (Y i a * Y j i) * M j k * (Y k l * Y l d) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            simp only [sq, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S,
            M j k * (Y i a * Y j i * Y k l) * Y l d := by
            rw [Finset.sum_comm]
            conv_lhs => enter [2, j]; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heq, Finset.mul_sum]
  calc
    |∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S, M j k * (Y i a * Y j i * Y k l) * Y l d|
        ≤ ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S,
            |M j k * (Y i a * Y j i * Y k l) * Y l d| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
                Finset.abs_sum_le_sum_abs _ _)))
    _ ≤ ∑ i : S, B * ∑ j : S, ∑ k : S, ∑ l : S, |M j k| * |Y i a * Y j i * Y k l| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [abs_mul, abs_mul, mul_comm B]
        exact mul_le_mul_of_nonneg_left
          (abs_Yhat_entry_le_bound hP hPhat hγ₀ hγ₁ l d) (by positivity)

private lemma denRem_hb4 {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : Matrix S S ℝ) (a d : S) :
    let Y := Yhat P Phat γ
    let B := 2 * γ / (1 - γ)
    let R₁ : Matrix S S ℝ := 1 + Y + Y ^ 2
    let R₃ : Matrix S S ℝ := Y ^ 3 * ((1 : Matrix S S ℝ) - Y)⁻¹
    |(R₁ᵀ * M * R₃) a d| ≤
      (1 + B + (Fintype.card S : ℝ) * B ^ 2) * ∑ i : S, ∑ j : S, |M i j| * |R₃ j d| := by
  intro Y B R₁ R₃
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hB : 0 ≤ B := by positivity
  have hR₁_bd (r s : S) : |R₁ r s| ≤ 1 + B + (Fintype.card S : ℝ) * B ^ 2 := by
    have hR₁_eq : R₁ r s = (if r = s then (1 : ℝ) else 0) + Y r s + ∑ k : S, Y r k * Y k s := by
      simp only [R₁, Matrix.add_apply, Matrix.one_apply, sq, Matrix.mul_apply]
    rw [hR₁_eq]
    have h1 : |(if r = s then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> norm_num
    have h2 : |Y r s| ≤ B := abs_Yhat_entry_le_bound hP hPhat hγ₀ hγ₁ r s
    have h3 : |∑ k : S, Y r k * Y k s| ≤ (Fintype.card S : ℝ) * B ^ 2 := by
      calc
        |∑ k : S, Y r k * Y k s| ≤ ∑ k : S, |Y r k * Y k s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : S, B ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            rw [abs_mul, sq]; exact mul_le_mul
              (abs_Yhat_entry_le_bound hP hPhat hγ₀ hγ₁ r k)
              (abs_Yhat_entry_le_bound hP hPhat hγ₀ hγ₁ k s) (abs_nonneg _) hB
        _ = (Fintype.card S : ℝ) * B ^ 2 := by simp [nsmul_eq_mul]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
  have heq : (R₁ᵀ * M * R₃) a d = ∑ i : S, ∑ j : S, R₁ i a * M i j * R₃ j d := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [heq, Finset.mul_sum]
  calc
    |∑ i : S, ∑ j : S, R₁ i a * M i j * R₃ j d|
        ≤ ∑ i : S, ∑ j : S, |R₁ i a * M i j * R₃ j d| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : S, (1 + B + (Fintype.card S : ℝ) * B ^ 2) * ∑ j : S, |M i j| * |R₃ j d| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hR₁_bd i a) (abs_nonneg _))
          (abs_nonneg _)).trans_eq (mul_assoc _ _ _)

private lemma denRem_hb5 {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : Matrix S S ℝ) (a d : S) :
    let Y := Yhat P Phat γ
    let R := (1 + γ) / (1 - γ)
    let R₃ : Matrix S S ℝ := Y ^ 3 * ((1 : Matrix S S ℝ) - Y)⁻¹
    |(R₃ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹) a d| ≤
      R * ∑ i : S, ∑ j : S, |M i j| * |R₃ i a| := by
  intro Y R R₃
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have heq : (R₃ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹) a d =
      ∑ i : S, ∑ j : S, R₃ i a * M i j * ((1 : Matrix S S ℝ) - Y)⁻¹ j d := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [heq, Finset.mul_sum]
  calc
    |∑ i : S, ∑ j : S, R₃ i a * M i j * ((1 : Matrix S S ℝ) - Y)⁻¹ j d|
        ≤ ∑ i : S, ∑ j : S, |R₃ i a * M i j * ((1 : Matrix S S ℝ) - Y)⁻¹ j d| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
            Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : S, R * ∑ j : S, |M i j| * |R₃ i a| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul, mul_comm R, mul_comm |R₃ i a|]
        exact mul_le_mul_of_nonneg_left
          (abs_one_sub_Yhat_inv_entry_le_bound hP hPhat hγ₀ hγ₁ j d) (by positivity)

private lemma denRem_pt_le {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : Matrix S S ℝ) (a d : S) :
    let Y := Yhat P Phat γ
    let N := (Fintype.card S : ℝ)
    let B := 2 * γ / (1 - γ)
    let R := (1 + γ) / (1 - γ)
    let R₃ := Y ^ 3 * ((1 : Matrix S S ℝ) - Y)⁻¹
    |((((1 : Matrix S S ℝ) - Y)⁻¹)ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹ -
        (M + M * Y + M * Y ^ 2 + Yᵀ * M + (Yᵀ) ^ 2 * M + Yᵀ * M * Y)) a d| ≤
      (∑ i : S, ∑ j : S, ∑ k : S, |M i j| * |Y i a * Y j k * Y k d|) +
      (∑ i : S, ∑ j : S, ∑ k : S, |M j k| * |Y i a * Y j i * Y k d|) +
      B * (∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S, |M j k| * |Y i a * Y j i * Y k l|) +
      (1 + B + N * B ^ 2) * (∑ i : S, ∑ j : S, |M i j| * |R₃ j d|) +
      R * (∑ i : S, ∑ j : S, |M i j| * |R₃ i a|) := by
  intro Y N B R R₃
  let R₁ : Matrix S S ℝ := 1 + Y + Y ^ 2
  have hdec := congr_fun (congr_fun (inv_transpose_mul_inv_sub_secondOrder (M := M)
    (isUnit_one_sub_Yhat hP hPhat hγ₀ hγ₁)) a) d
  rw [hdec]
  simp only [Matrix.add_apply]
  have htri :
      |(Yᵀ * M * Y ^ 2) a d + ((Yᵀ) ^ 2 * M * Y) a d + ((Yᵀ) ^ 2 * M * Y ^ 2) a d +
          (R₁ᵀ * M * R₃) a d + (R₃ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹) a d| ≤
        |(Yᵀ * M * Y ^ 2) a d| + |((Yᵀ) ^ 2 * M * Y) a d| +
          |((Yᵀ) ^ 2 * M * Y ^ 2) a d| + |(R₁ᵀ * M * R₃) a d| +
          |(R₃ᵀ * M * ((1 : Matrix S S ℝ) - Y)⁻¹) a d| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact abs_add_le _ _
  exact htri.trans (add_le_add (add_le_add (add_le_add (add_le_add
    (denRem_hb1 Y M a d) (denRem_hb2 Y M a d)) (denRem_hb3 hP hPhat hγ₀ hγ₁ M a d))
    (denRem_hb4 hP hPhat hγ₀ hγ₁ M a d)) (denRem_hb5 hP hPhat hγ₀ hγ₁ M a d))

private lemma denRem_t1_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (a d : S) :
    ∫ ω, (∑ i : S, ∑ j : S, ∑ k : S, |M i j| *
        |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j k * Yhat P (Phat ω) γ k d|) ∂μ ≤
      (Fintype.card S : ℝ) * (∑ i : S, ∑ j : S, |M i j|) *
        ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hf (i j k : S) : Integrable (fun ω ↦
      |M i j| * |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j k * Yhat P (Phat ω) γ k d|) μ :=
    (integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas i a j k k d).const_mul _
  rw [integral_sum3 hf]
  simp_rw [integral_const_mul]
  calc
    ∑ i : S, ∑ j : S, ∑ k : S, |M i j| *
        ∫ ω, |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j k * Yhat P (Phat ω) γ k d| ∂μ
        ≤ ∑ i : S, ∑ j : S, ∑ _k : S, |M i j| *
            (((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
              (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left
              (integral_abs_Yhat_triple_le hP hmodel hγ₀ hγ₁ i a j k k d) (abs_nonneg _)
    _ = (Fintype.card S : ℝ) * (∑ i : S, ∑ j : S, |M i j|) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring

private lemma denRem_t2_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (a d : S) :
    ∫ ω, (∑ i : S, ∑ j : S, ∑ k : S, |M j k| *
        |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k d|) ∂μ ≤
      (Fintype.card S : ℝ) * (∑ i : S, ∑ j : S, |M i j|) *
        ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hf (i j k : S) : Integrable (fun ω ↦
      |M j k| * |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k d|) μ :=
    (integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas i a j i k d).const_mul _
  rw [integral_sum3 hf]
  simp_rw [integral_const_mul]
  calc
    ∑ i : S, ∑ j : S, ∑ k : S, |M j k| *
        ∫ ω, |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k d| ∂μ
        ≤ ∑ _i : S, ∑ j : S, ∑ k : S, |M j k| *
            (((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
              (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left
              (integral_abs_Yhat_triple_le hP hmodel hγ₀ hγ₁ i a j i k d) (abs_nonneg _)
    _ = (Fintype.card S : ℝ) * (∑ i : S, ∑ j : S, |M i j|) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
        ring

private lemma denRem_t3_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (a : S) :
    ∫ ω, (2 * γ / (1 - γ)) * ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S, |M j k| *
        |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k l| ∂μ ≤
      (Fintype.card S : ℝ) ^ 2 * (∑ i : S, ∑ j : S, |M i j|) * (2 * γ / (1 - γ)) *
        ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hf (i j k l : S) : Integrable (fun ω ↦
      |M j k| * |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k l|) μ :=
    (integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas i a j i k l).const_mul _
  rw [integral_const_mul, integral_sum4 hf]
  simp_rw [integral_const_mul]
  calc
    (2 * γ / (1 - γ)) * ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S, |M j k| *
        ∫ ω, |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k l| ∂μ
        ≤ (2 * γ / (1 - γ)) * ∑ _i : S, ∑ j : S, ∑ k : S, ∑ _l : S, |M j k| *
            (((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
              (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
              (integral_abs_Yhat_triple_le hP hmodel hγ₀ hγ₁ i a j i k l) (abs_nonneg _))
            (by positivity)
    _ = (Fintype.card S : ℝ) ^ 2 * (∑ i : S, ∑ j : S, |M i j|) * (2 * γ / (1 - γ)) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]
        ring

private lemma denRem_t45_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {c : ℝ} (hc : 0 ≤ c)
    (M : Matrix S S ℝ) (row col : S → S → S) :
    ∫ ω, c * ∑ i : S, ∑ j : S, |M i j| *
        |((Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)
          (row i j) (col i j))| ∂μ ≤
      c * (∑ i : S, ∑ j : S, |M i j|) * ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
        ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  have hf (i j : S) : Integrable (fun ω ↦ |M i j| *
      |((Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)
        (row i j) (col i j))|) μ :=
    (integrable_abs_r3_entry (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas (row i j)
      (col i j)).const_mul _
  rw [integral_const_mul, integral_sum2 hf]
  simp_rw [integral_const_mul]
  calc
    c * ∑ i : S, ∑ j : S, |M i j| * ∫ ω,
        |((Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)
          (row i j) (col i j))| ∂μ
        ≤ c * ∑ i : S, ∑ j : S, |M i j| *
            (((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
              ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)) *
              (n₀ : ℝ) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (integral_abs_Yhat_cube_mul_one_sub_inv_le hP hmodel
              hγ₀ hγ₁ (row i j) (col i j)) (abs_nonneg _)) hc
    _ = c * (∑ i : S, ∑ j : S, |M i j|) * ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        simp only [← Finset.sum_mul]; ring

/-- Uniform $O(n^{-3/2})$ entrywise bound on the remainder of `(1 - Yhat)⁻ᵀ * M * (1 - Yhat)⁻¹`
beyond order two. -/
theorem integral_abs_denRem_entry_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {n₀ : ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (a d : S) :
    ∫ ω, |((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ -
        (M + M * Yhat P (Phat ω) γ + M * Yhat P (Phat ω) γ ^ 2 +
          (Yhat P (Phat ω) γ)ᵀ * M + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M +
          (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ)) a d| ∂μ ≤
      secondOrderRemEntryConst (Fintype.card S) γ (∑ i : S, ∑ j : S, |M i j|) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  let N := (Fintype.card S : ℝ)
  let B := 2 * γ / (1 - γ)
  let R := (1 + γ) / (1 - γ)
  let E (ω : Ω) : Matrix S S ℝ :=
    (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ -
      (M + M * Yhat P (Phat ω) γ + M * Yhat P (Phat ω) γ ^ 2 +
        (Yhat P (Phat ω) γ)ᵀ * M + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M +
        (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ)
  let t1 (ω : Ω) : ℝ := ∑ i : S, ∑ j : S, ∑ k : S,
    |M i j| * |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j k * Yhat P (Phat ω) γ k d|
  let t2 (ω : Ω) : ℝ := ∑ i : S, ∑ j : S, ∑ k : S,
    |M j k| * |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k d|
  let t3 (ω : Ω) : ℝ := B * ∑ i : S, ∑ j : S, ∑ k : S, ∑ l : S,
    |M j k| * |Yhat P (Phat ω) γ i a * Yhat P (Phat ω) γ j i * Yhat P (Phat ω) γ k l|
  let t4 (ω : Ω) : ℝ := (1 + B + N * B ^ 2) * ∑ i : S, ∑ j : S,
    |M i j| * |((Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) j d)|
  let t5 (ω : Ω) : ℝ := R * ∑ i : S, ∑ j : S,
    |M i j| * |((Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) i a)|
  have ht1_int : Integrable t1 μ := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas i a j k k d).const_mul _
  have ht2_int : Integrable t2 μ := integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas i a j i k d).const_mul _
  have ht3_int : Integrable t3 μ := (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      integrable_finsetSum Finset.univ fun l _ ↦
        (integrable_abs_Yhat_triple (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
          i a j i k l).const_mul _).const_mul _
  have ht4_int : Integrable t4 μ := (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_abs_r3_entry (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas j d).const_mul _).const_mul _
  have ht5_int : Integrable t5 μ := (integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_abs_r3_entry (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas i a).const_mul _).const_mul _
  have hpt (ω : Ω) : |E ω a d| ≤ t1 ω + t2 ω + t3 ω + t4 ω + t5 ω :=
    denRem_pt_le hP (hPhat ω) hγ₀ hγ₁ M a d
  have hsum_int : Integrable (fun ω ↦ t1 ω + t2 ω + t3 ω + t4 ω + t5 ω) μ :=
    (((ht1_int.add ht2_int).add ht3_int).add ht4_int).add ht5_int
  have hE_int : Integrable (fun ω ↦ |E ω a d|) μ :=
    hsum_int.mono (measurable_denRem_entry P γ hPhat_meas M a d).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        have hnn : 0 ≤ t1 ω + t2 ω + t3 ω + t4 ω + t5 ω := (abs_nonneg _).trans (hpt ω)
        rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg hnn]
        exact hpt ω)
  have hadd := add_le_add (add_le_add (add_le_add (add_le_add
    (denRem_t1_le hP hmodel hγ₀ hγ₁ M a d) (denRem_t2_le hP hmodel hγ₀ hγ₁ M a d))
    (denRem_t3_le hP hmodel hγ₀ hγ₁ M a))
    (denRem_t45_le hP hmodel hγ₀ hγ₁ (c := 1 + B + N * B ^ 2) (by positivity) M
      (fun _ j ↦ j) (fun _ _ ↦ d)))
    (denRem_t45_le hP hmodel hγ₀ hγ₁ (c := R) (by positivity) M
      (fun i _ ↦ i) (fun _ _ ↦ a))
  calc
    ∫ ω, |E ω a d| ∂μ ≤ ∫ ω, t1 ω + t2 ω + t3 ω + t4 ω + t5 ω ∂μ :=
      integral_mono hE_int hsum_int hpt
    _ = ∫ ω, t1 ω ∂μ + ∫ ω, t2 ω ∂μ + ∫ ω, t3 ω ∂μ + ∫ ω, t4 ω ∂μ + ∫ ω, t5 ω ∂μ :=
        integral_add5 ht1_int ht2_int ht3_int ht4_int ht5_int
    _ ≤ secondOrderRemEntryConst (Fintype.card S) γ (∑ i : S, ∑ j : S, |M i j|) *
          (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine hadd.trans_eq ?_
        simp only [secondOrderRemEntryConst_def]
        ring

end TripleAndRemainderBounds

end Papers.arxiv_2110_12658
