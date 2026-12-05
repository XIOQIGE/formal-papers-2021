module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mingxi Yin, Bingli Jiao, Dongsheng Zheng, and Yuli Yang, "A Practical Consideration on Convex
Mutual Information", arXiv:2105.11272 (v1), https://arxiv.org/abs/2105.11272. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_11272.MutualInformation

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Moments.Variance

/-!
# $n$-Fold Memoryless Product Channel and Block Log-Likelihood Concentration

This module constructs the $n$-fold memoryless product channel for the low-level equivalent QPSK
AWGN channel `Papers.arxiv_2105_11272.qpskLowChannel` and proves Chebyshev concentration of the
block log-likelihood ratio sum around $n \, I(V^L; Y) \ln 2$:
1. Building on the uniform-input planar output mixture density `qpskLowMixPDFReal` from
   `LowLevelChannel`, the $n$-fold product conditional density `qpskLowProdPDFReal`, the $n$-fold
   product output mixture density `qpskLowProdMixPDFReal`, and the Markov kernel
   `qpskLowBlockChannel` together with its product-measure evaluation and uniform mixture output
   law.
2. Second-moment integrability (`MemLp _ 2`), expectation $I(V^L; Y) \ln 2$, and the Chebyshev
   lower-tail concentration bound `blockLLR_tail_bound` for sums of `singleLetterLLR`.

## Main declarations

- `Papers.arxiv_2105_11272.qpskLowProdPDFReal`,
  `Papers.arxiv_2105_11272.qpskLowProdPDFReal_def`,
  `Papers.arxiv_2105_11272.qpskLowProdPDFReal_pos`,
  `Papers.arxiv_2105_11272.qpskLowProdPDFReal_nonneg`,
  `Papers.arxiv_2105_11272.measurable_qpskLowProdPDFReal`: $n$-fold product conditional density
  $P_{Y^n \mid V^{L,n}}(y \mid x)$.
- `Papers.arxiv_2105_11272.qpskLowProdMixPDFReal`,
  `Papers.arxiv_2105_11272.qpskLowProdMixPDFReal_def`,
  `Papers.arxiv_2105_11272.qpskLowProdMixPDFReal_pos`,
  `Papers.arxiv_2105_11272.qpskLowProdMixPDFReal_nonneg`,
  `Papers.arxiv_2105_11272.measurable_qpskLowProdMixPDFReal`: $n$-fold product output density
  $P_{Y^n}(y)$.
- `Papers.arxiv_2105_11272.qpskLowBlockChannel`,
  `Papers.arxiv_2105_11272.qpskLowBlockChannel_def`,
  `Papers.arxiv_2105_11272.qpskLowBlockChannel_apply`,
  `Papers.arxiv_2105_11272.isMarkovKernel_qpskLowBlockChannel`,
  `Papers.arxiv_2105_11272.qpskLowBlockChannel_comp_uniform`: $n$-fold memoryless product channel
  Markov kernel `(Fin n → Bool) ↝ (Fin n → ℂ)`, product-measure evaluation, and uniform output
  law.
- `Papers.arxiv_2105_11272.singleLetterLLR`, `Papers.arxiv_2105_11272.singleLetterLLR_def`,
  `Papers.arxiv_2105_11272.measurable_singleLetterLLR`,
  `Papers.arxiv_2105_11272.blockLLR_tail_bound`: single-letter LLR and Chebyshev lower-tail
  concentration bound for the $n$-letter block log-likelihood ratio.

## Source correspondence

Formalizes the $n$-fold memoryless product channel and log-likelihood concentration foundation for
the operational Shannon coding invocation in Section II-A (`convex-09.tex`, lines 142 and
189–201, Eq. `` and Theorem 1 ``) of `arXiv:2105.11272v1`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2105_11272

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

/-! ### $n$-Fold Memoryless Product Channel for Low-Level QPSK -/

section ProductChannel

private lemma uniformBool_singleton (b : Bool) :
    (PMF.uniformFintype Bool).toMeasure {b} = ENNReal.ofReal (1 / 2 : ℝ) := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b),
    PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat, one_div,
    ENNReal.ofReal_inv_of_pos zero_lt_two]
  norm_num

private lemma measurable_qpskLowCondPDFReal_uncurry (A σ : ℝ) :
    Measurable (fun p : Bool × ℂ ↦ qpskLowCondPDFReal A σ p.1 p.2) := by
  have heq : (fun p : Bool × ℂ ↦ qpskLowCondPDFReal A σ p.1 p.2) =
      fun p : Bool × ℂ ↦
        if p.1 then qpskLowCondPDFReal A σ true p.2 else qpskLowCondPDFReal A σ false p.2 := by
    ext ⟨b, y⟩
    cases b <;> rfl
  rw [heq]
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    ((measurable_qpskLowCondPDFReal A σ true).comp measurable_snd)
    ((measurable_qpskLowCondPDFReal A σ false).comp measurable_snd)

/-- $n$-fold memoryless product conditional planar density
$P_{Y^n \mid V^{L,n}}(y \mid x) = \prod_{i=1}^n P_{Y \mid V^L}(y_i \mid x_i)$. -/
@[expose] def qpskLowProdPDFReal (A σ : ℝ) (n : ℕ) (x : Fin n → Bool) (y : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, qpskLowCondPDFReal A σ (x i) (y i)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowProdPDFReal`. -/
theorem qpskLowProdPDFReal_def (A σ : ℝ) (n : ℕ) (x : Fin n → Bool) (y : Fin n → ℂ) :
    qpskLowProdPDFReal A σ n x y = ∏ i : Fin n, qpskLowCondPDFReal A σ (x i) (y i) := rfl

/-- Strict positivity of `qpskLowProdPDFReal A σ n x y` for $\sigma \ne 0$. -/
theorem qpskLowProdPDFReal_pos (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ)
    (x : Fin n → Bool) (y : Fin n → ℂ) :
    0 < qpskLowProdPDFReal A σ n x y :=
  Finset.prod_pos fun i _ ↦ qpskLowCondPDFReal_pos A hσ (x i) (y i)

/-- Nonnegativity of `qpskLowProdPDFReal A σ n x y`. -/
theorem qpskLowProdPDFReal_nonneg (A σ : ℝ) (n : ℕ) (x : Fin n → Bool) (y : Fin n → ℂ) :
    0 ≤ qpskLowProdPDFReal A σ n x y :=
  Finset.prod_nonneg fun i _ ↦ qpskLowCondPDFReal_nonneg A σ (x i) (y i)

/-- Joint measurability of `Function.uncurry (qpskLowProdPDFReal A σ n)`. -/
@[fun_prop]
theorem measurable_qpskLowProdPDFReal (A σ : ℝ) (n : ℕ) :
    Measurable (Function.uncurry (qpskLowProdPDFReal A σ n)) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_qpskLowCondPDFReal_uncurry A σ).comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))

/-- $n$-fold uniform-input product output density
$P_{Y^n}(y) = \prod_{i=1}^n P_Y(y_i)$. -/
@[expose] def qpskLowProdMixPDFReal (A σ : ℝ) (n : ℕ) (y : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, qpskLowMixPDFReal A σ (y i)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowProdMixPDFReal`. -/
theorem qpskLowProdMixPDFReal_def (A σ : ℝ) (n : ℕ) (y : Fin n → ℂ) :
    qpskLowProdMixPDFReal A σ n y = ∏ i : Fin n, qpskLowMixPDFReal A σ (y i) := rfl

/-- Strict positivity of `qpskLowProdMixPDFReal A σ n y` for $\sigma \ne 0$. -/
theorem qpskLowProdMixPDFReal_pos (A : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (n : ℕ) (y : Fin n → ℂ) :
    0 < qpskLowProdMixPDFReal A σ n y :=
  Finset.prod_pos fun i _ ↦ qpskLowMixPDFReal_pos A hσ (y i)

/-- Nonnegativity of `qpskLowProdMixPDFReal A σ n y`. -/
theorem qpskLowProdMixPDFReal_nonneg (A σ : ℝ) (n : ℕ) (y : Fin n → ℂ) :
    0 ≤ qpskLowProdMixPDFReal A σ n y :=
  Finset.prod_nonneg fun i _ ↦ qpskLowMixPDFReal_nonneg A σ (y i)

/-- Measurability of `qpskLowProdMixPDFReal A σ n`. -/
@[fun_prop]
theorem measurable_qpskLowProdMixPDFReal (A σ : ℝ) (n : ℕ) :
    Measurable (qpskLowProdMixPDFReal A σ n) :=
  Finset.measurable_prod Finset.univ fun i _ ↦
    (measurable_qpskLowMixPDFReal A σ).comp (measurable_pi_apply i)

/-- $n$-fold memoryless product channel kernel `(Fin n → Bool) ↝ (Fin n → ℂ)` for the low-level
equivalent QPSK AWGN channel. -/
@[expose] def qpskLowBlockChannel (A σ : ℝ) (_hσ : 0 < σ) (n : ℕ) :
    ProbabilityTheory.Kernel (Fin n → Bool) (Fin n → ℂ) :=
  Kernel.withDensity (Kernel.const (Fin n → Bool) (Measure.pi fun _ : Fin n ↦ volume))
    (fun x y ↦ ENNReal.ofReal (qpskLowProdPDFReal A σ n x y))

/-- Definitional unfolding of `Papers.arxiv_2105_11272.qpskLowBlockChannel`. -/
theorem qpskLowBlockChannel_def (A σ : ℝ) (hσ : 0 < σ) (n : ℕ) :
    qpskLowBlockChannel A σ hσ n =
      Kernel.withDensity (Kernel.const (Fin n → Bool) (Measure.pi fun _ : Fin n ↦ volume))
        (fun x y ↦ ENNReal.ofReal (qpskLowProdPDFReal A σ n x y)) := rfl

private lemma lintegral_pi_const_succ_prod {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {n : ℕ}
    (g₀ : α → ℝ≥0∞) (g_tail : Fin n → α → ℝ≥0∞)
    (hg₀ : Measurable g₀) (hg_tail : ∀ j : Fin n, Measurable (g_tail j)) :
    ∫⁻ y : Fin (n + 1) → α, g₀ (y 0) * ∏ j : Fin n, g_tail j (y j.succ)
        ∂(Measure.pi fun _ : Fin (n + 1) ↦ ν) =
      (∫⁻ y₀ : α, g₀ y₀ ∂ν) *
        ∫⁻ y' : Fin n → α, ∏ j : Fin n, g_tail j (y' j) ∂(Measure.pi fun _ : Fin n ↦ ν) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0).symm
  have hmp : MeasurePreserving e (ν.prod (Measure.pi fun _ : Fin n ↦ ν))
      (Measure.pi fun _ : Fin (n + 1) ↦ ν) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ν) 0).symm
  have hm_prod : Measurable (fun y : Fin (n + 1) → α ↦
      g₀ (y 0) * ∏ j : Fin n, g_tail j (y j.succ)) :=
    (hg₀.comp (measurable_pi_apply 0)).mul
      (Finset.measurable_prod Finset.univ fun j _ ↦ (hg_tail j).comp (measurable_pi_apply j.succ))
  rw [← hmp.map_eq, lintegral_map hm_prod e.measurable]
  have hfun : (fun p : α × (Fin n → α) ↦
      g₀ (e p 0) * ∏ j : Fin n, g_tail j (e p j.succ)) =
      fun p : α × (Fin n → α) ↦ g₀ p.1 * ∏ j : Fin n, g_tail j (p.2 j) := by
    ext ⟨y₀, y'⟩
    simp [e]
  rw [hfun]
  exact lintegral_prod_mul hg₀.aemeasurable
    (Finset.measurable_prod Finset.univ fun j _ ↦
      (hg_tail j).comp (measurable_pi_apply j)).aemeasurable

private lemma lintegral_pi_const_prod {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {n : ℕ}
    (g : Fin n → α → ℝ≥0∞) (hg : ∀ i : Fin n, Measurable (g i)) :
    ∫⁻ y : Fin n → α, ∏ i : Fin n, g i (y i) ∂(Measure.pi fun _ : Fin n ↦ ν) =
      ∏ i : Fin n, ∫⁻ z : α, g i z ∂ν := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ]
    simp_rw [fun y : Fin (k + 1) → α ↦ Fin.prod_univ_succ (fun i ↦ g i (y i))]
    rw [lintegral_pi_const_succ_prod ν (g 0) (fun j ↦ g j.succ) (hg 0) (fun j ↦ hg j.succ),
      ih (fun j ↦ g j.succ) (fun j ↦ hg j.succ)]

private lemma measure_pi_const_withDensity_eq {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [SigmaFinite ν] {n : ℕ} (f : Fin n → α → ℝ)
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i x, 0 ≤ f i x) :
    (Measure.pi fun _ : Fin n ↦ ν).withDensity
        (fun y : Fin n → α ↦ ENNReal.ofReal (∏ i : Fin n, f i (y i))) =
      Measure.pi fun i : Fin n ↦ ν.withDensity (fun x : α ↦ ENNReal.ofReal (f i x)) := by
  let μ_i : Fin n → Measure α := fun i ↦ ν.withDensity (fun x : α ↦ ENNReal.ofReal (f i x))
  have hsigma : ∀ i, SigmaFinite (μ_i i) := fun i ↦
    SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  refine (Measure.pi_eq (μ := μ_i) fun s hs ↦ ?_).symm
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : ∀ y : Fin n → α,
      (Set.univ.pi s).indicator (fun y : Fin n → α ↦ ENNReal.ofReal (∏ i : Fin n, f i (y i))) y =
        ∏ i : Fin n, (s i).indicator (fun z : α ↦ ENNReal.ofReal (f i z)) (y i) := by
    intro y
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy]
      have hyi : ∀ i, y i ∈ s i := fun i ↦ hy i (Set.mem_univ i)
      simp_rw [Set.indicator_of_mem (hyi _)]
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hf_nn i (y i)
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hy
      obtain ⟨i₀, hi₀⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  have hrhs : ∀ i : Fin n, μ_i i (s i) =
      ∫⁻ z : α, (s i).indicator (fun z : α ↦ ENNReal.ofReal (f i z)) z ∂ν := fun i ↦ by
    rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]
  simp_rw [hrhs]
  exact lintegral_pi_const_prod ν
    (fun i z ↦ (s i).indicator (fun z : α ↦ ENNReal.ofReal (f i z)) z)
    (fun i ↦ (hf_meas i).ennreal_ofReal.indicator (hs i))

/-- Pointwise evaluation of `qpskLowBlockChannel A σ hσ n x` as the $n$-fold product measure
`Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (x i)`. -/
theorem qpskLowBlockChannel_apply (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ)
    (x : Fin n → Bool) :
    qpskLowBlockChannel A σ hσ n x =
      Measure.pi fun i : Fin n ↦ qpskLowChannel A σ hσ (x i) := by
  rw [qpskLowBlockChannel_def,
    Kernel.withDensity_apply _ (measurable_qpskLowProdPDFReal A σ n).ennreal_ofReal,
    Kernel.const_apply]
  exact measure_pi_const_withDensity_eq (volume : Measure ℂ)
    (fun i ↦ qpskLowCondPDFReal A σ (x i))
    (fun i ↦ measurable_qpskLowCondPDFReal A σ (x i))
    (fun i ↦ qpskLowCondPDFReal_nonneg A σ (x i))

/-- Markov kernel instance for `Papers.arxiv_2105_11272.qpskLowBlockChannel`. -/
instance isMarkovKernel_qpskLowBlockChannel (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    IsMarkovKernel (qpskLowBlockChannel A σ hσ n) := by
  refine ⟨fun x ↦ ?_⟩
  rw [qpskLowBlockChannel_apply A hσ n x]
  infer_instance

/-- Pushing the uniform input product measure `(Measure.pi fun _ : Fin n ↦ uniformBool)` through
`qpskLowBlockChannel A σ hσ n` yields `(Measure.pi fun _ : Fin n ↦ volume)` weighted by
`qpskLowProdMixPDFReal A σ n`. -/
theorem qpskLowBlockChannel_comp_uniform (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (qpskLowBlockChannel A σ hσ n) ∘ₘ
        (Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure) =
      (Measure.pi fun _ : Fin n ↦ volume).withDensity
        (fun y : Fin n → ℂ ↦ ENNReal.ofReal (qpskLowProdMixPDFReal A σ n y)) := by
  let Pn : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure
  have hPn_singleton : ∀ x : Fin n → Bool, Pn {x} = ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := fun x ↦ by
    rw [Measure.pi_singleton]
    simp_rw [uniformBool_singleton]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow (by norm_num)]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), lintegral_fintype]
  have hterm : ∀ x : Fin n → Bool,
      (qpskLowBlockChannel A σ hσ n x s) * Pn {x} =
        ∫⁻ y in s, ENNReal.ofReal ((1 / 2 : ℝ) ^ n * qpskLowProdPDFReal A σ n x y)
          ∂(Measure.pi fun _ : Fin n ↦ volume) := fun x ↦ by
    rw [qpskLowBlockChannel_def,
      Kernel.withDensity_apply _ (measurable_qpskLowProdPDFReal A σ n).ennreal_ofReal,
      Kernel.const_apply, withDensity_apply _ hs, hPn_singleton x]
    have hm_x : Measurable (fun y : Fin n → ℂ ↦ ENNReal.ofReal (qpskLowProdPDFReal A σ n x y)) :=
      ((measurable_qpskLowProdPDFReal A σ n).comp measurable_prodMk_left).ennreal_ofReal
    rw [← lintegral_mul_const _ hm_x]
    refine setLIntegral_congr_fun hs fun y _ ↦ ?_
    rw [mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  change ∑ x : Fin n → Bool, qpskLowBlockChannel A σ hσ n x s * Pn {x} = _
  simp_rw [hterm]
  rw [← lintegral_finsetSum Finset.univ
      (f := fun x (y : Fin n → ℂ) ↦
        ENNReal.ofReal ((1 / 2 : ℝ) ^ n * qpskLowProdPDFReal A σ n x y))
      fun x _ ↦ (((measurable_qpskLowProdPDFReal A σ n).comp
        measurable_prodMk_left).const_mul _).ennreal_ofReal,
    withDensity_apply _ hs]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      mul_nonneg (by positivity) (qpskLowProdPDFReal_nonneg A σ n x y)]
  congr 1
  rw [← Finset.mul_sum]
  simp_rw [qpskLowProdPDFReal_def]
  have hprod_sum :
      ∑ x : Fin n → Bool, ∏ i : Fin n, qpskLowCondPDFReal A σ (x i) (y i) =
        ∏ i : Fin n, (qpskLowCondPDFReal A σ false (y i) + qpskLowCondPDFReal A σ true (y i)) := by
    have h := (Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ qpskLowCondPDFReal A σ b (y i))).symm
    simpa [Fintype.sum_bool, add_comm] using h
  rw [hprod_sum, qpskLowProdMixPDFReal_def]
  simp_rw [qpskLowMixPDFReal_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ProductChannel

/-! ### Moment Bounds and Chebyshev Concentration for Block Log-Likelihood Ratios -/

section Concentration

private lemma norm_sq_sub_qpskPoint_le (A : ℝ) (k : Fin 4) (y : ℂ) :
    ‖y - qpskPoint A k‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * A ^ 2 := by
  have h1 : ‖y - qpskPoint A k‖ ≤ ‖y‖ + |A| := by
    simpa [norm_qpskPoint] using norm_sub_le y (qpskPoint A k)
  calc ‖y - qpskPoint A k‖ ^ 2
      ≤ (‖y‖ + |A|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ 2 * ‖y‖ ^ 2 + 2 * A ^ 2 := by rw [← sq_abs A]; nlinarith [sq_nonneg (‖y‖ - |A|)]

private lemma qpskLowCondPDFReal_le_inv_pi_sigma_sq (A : ℝ) {σ : ℝ} (hσ : 0 < σ)
    (d : Bool) (y : ℂ) :
    qpskLowCondPDFReal A σ d y ≤ 1 / (Real.pi * σ ^ 2) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_nn : 0 ≤ (1 / (Real.pi * σ ^ 2) : ℝ) := by positivity
  have hexp : ∀ b : Bool, Real.exp (-‖y - qpskMap A d b‖ ^ 2 / σ ^ 2) ≤ 1 := fun _ ↦
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (sq_nonneg _))
  rw [qpskLowCondPDFReal_def, complexGaussian1DPDFReal_def, complexGaussian1DPDFReal_def]
  have hm1 := mul_le_of_le_one_right hc_nn (hexp false)
  have hm2 := mul_le_of_le_one_right hc_nn (hexp true)
  linarith

private lemma log_qpskLowCondPDFReal_ge (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) (y : ℂ) :
    Real.log (1 / (Real.pi * σ ^ 2)) - Real.log 2 - (2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2 ≤
      Real.log (qpskLowCondPDFReal A σ d y) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc_pos : 0 < (1 / (Real.pi * σ ^ 2) : ℝ) := by positivity
  have hc2_pos : 0 < (1 / (2 * Real.pi * σ ^ 2) : ℝ) := by positivity
  have hnorm : ‖y - qpskMap A d false‖ ^ 2 ≤ 2 * ‖y‖ ^ 2 + 2 * A ^ 2 := by
    cases d <;> [exact norm_sq_sub_qpskPoint_le A 0 y; exact norm_sq_sub_qpskPoint_le A 1 y]
  have hexp_le : Real.exp (-(2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2) ≤
      Real.exp (-‖y - qpskMap A d false‖ ^ 2 / σ ^ 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hnorm) (sq_nonneg σ))
  have h_lb : (1 / (2 * Real.pi * σ ^ 2)) * Real.exp (-(2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2) ≤
      qpskLowCondPDFReal A σ d y := by
    rw [qpskLowCondPDFReal_def, complexGaussian1DPDFReal_def, complexGaussian1DPDFReal_def]
    have hmul := mul_le_mul_of_nonneg_left hexp_le hc_pos.le
    have hmul2 : 0 < (1 / (Real.pi * σ ^ 2)) * Real.exp (-‖y - qpskMap A d true‖ ^ 2 / σ ^ 2) :=
      mul_pos hc_pos (Real.exp_pos _)
    have hcoeff : (1 / (2 * Real.pi * σ ^ 2) : ℝ) *
        Real.exp (-(2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2) =
        (1 / 2 : ℝ) * ((1 / (Real.pi * σ ^ 2)) *
          Real.exp (-(2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2)) := by ring
    linarith
  have h1 := Real.log_le_log (by positivity) h_lb
  rw [Real.log_mul hc2_pos.ne' (Real.exp_ne_zero _),
    show (1 / (2 * Real.pi * σ ^ 2) : ℝ) = (1 / (Real.pi * σ ^ 2)) / 2 by ring,
    Real.log_div hc_pos.ne' two_ne_zero, Real.log_exp, neg_div] at h1
  linarith

private lemma abs_log_cond_div_mix_le (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) (y : ℂ) :
    |Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y)| ≤
      (Real.log 2 + (2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2) := by
  have hpd := qpskLowCondPDFReal_pos A hσ.ne' d y
  have hpm := qpskLowMixPDFReal_pos A hσ.ne' y
  have h_le_two : qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y ≤ 2 := by
    rw [div_le_iff₀ hpm, qpskLowMixPDFReal_def]
    cases d <;> linarith [qpskLowCondPDFReal_nonneg A σ false y,
      qpskLowCondPDFReal_nonneg A σ true y]
  have h_ub := Real.log_le_log (div_pos hpd hpm) h_le_two
  have hmix_le : Real.log (qpskLowMixPDFReal A σ y) ≤ Real.log (1 / (Real.pi * σ ^ 2)) := by
    refine Real.log_le_log hpm ?_
    rw [qpskLowMixPDFReal_def]
    linarith [qpskLowCondPDFReal_le_inv_pi_sigma_sq A hσ false y,
      qpskLowCondPDFReal_le_inv_pi_sigma_sq A hσ true y]
  have h_lb : -(Real.log 2 + (2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2) ≤
      Real.log (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y) := by
    rw [Real.log_div hpd.ne' hpm.ne']
    linarith [log_qpskLowCondPDFReal_ge A hσ d y, hmix_le]
  rw [abs_le]
  have hnn : 0 ≤ (2 * ‖y‖ ^ 2 + 2 * A ^ 2) / σ ^ 2 := by positivity
  exact ⟨h_lb, by linarith⟩

private lemma integrable_qpskLowCondPDFReal_mul_norm_pow_four
    (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (vL : Bool) :
    Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ vL y * ‖y‖ ^ 4) := by
  have hcg : ∀ q : ℂ, Integrable (fun y : ℂ ↦ complexGaussian1DPDFReal q σ y * ‖y‖ ^ 4) := by
    intro q
    have h4 := memLp_id_complexGaussian1D q (σ ^ 2) 4 (by simp)
    have hnorm : MemLp (fun y : ℂ ↦ ‖y‖ ^ 2) 2 (complexGaussian1D q (σ ^ 2)) := by
      rw [memLp_iff]
      have hrpow := eLpNorm_norm_rpow (μ := complexGaussian1D q (σ ^ 2)) (p := (2 : ℝ≥0∞))
        (fun y : ℂ ↦ y) aestronglyMeasurable_id (by norm_num : (0 : ℝ) < 2)
      simp only [Real.rpow_two, ENNReal.ofReal_ofNat,
        show (2 : ℝ≥0∞) * 2 = 4 from by norm_num] at hrpow
      rw [hrpow]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h4.eLpNorm_lt_top.ne
    have hi : Integrable (fun y : ℂ ↦ ‖y‖ ^ 4) (complexGaussian1D q (σ ^ 2)) :=
      hnorm.integrable_sq.congr (ae_of_all _ fun y ↦ by dsimp only; ring)
    rw [complexGaussian1D_sq_eq_withDensity q hσ,
      integrable_withDensity_iff (measurable_complexGaussian1DPDF q σ)
        (ae_of_all _ fun _ ↦ by rw [complexGaussian1DPDF_def]; exact ENNReal.ofReal_lt_top)] at hi
    refine hi.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [complexGaussian1DPDF_def, ENNReal.toReal_ofReal (complexGaussian1DPDFReal_nonneg q σ y),
      mul_comm]
  rw [show (fun y : ℂ ↦ qpskLowCondPDFReal A σ vL y * ‖y‖ ^ 4) =
      fun y : ℂ ↦
        (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A vL false) σ y * ‖y‖ ^ 4) +
        (1 / 2 : ℝ) * (complexGaussian1DPDFReal (qpskMap A vL true) σ y * ‖y‖ ^ 4) by
    ext y; rw [qpskLowCondPDFReal_def]; ring]
  exact ((hcg _).const_mul _).add ((hcg _).const_mul _)

/-- Single-letter log-likelihood ratio $\ln (P_{Y \mid V^L}(p.2 \mid p.1) / P_Y(p.2))$ on
`Bool × ℂ` for the low-level equivalent QPSK AWGN channel. -/
@[expose] def singleLetterLLR (A σ : ℝ) (p : Bool × ℂ) : ℝ :=
  Real.log (qpskLowCondPDFReal A σ p.1 p.2 / qpskLowMixPDFReal A σ p.2)

/-- Definitional unfolding of `Papers.arxiv_2105_11272.singleLetterLLR`. -/
theorem singleLetterLLR_def (A σ : ℝ) (p : Bool × ℂ) :
    singleLetterLLR A σ p =
      Real.log (qpskLowCondPDFReal A σ p.1 p.2 / qpskLowMixPDFReal A σ p.2) := rfl

/-- Measurability of `Papers.arxiv_2105_11272.singleLetterLLR A σ`. -/
@[fun_prop]
theorem measurable_singleLetterLLR (A σ : ℝ) : Measurable (singleLetterLLR A σ) :=
  ((measurable_qpskLowCondPDFReal_uncurry A σ).div
    ((measurable_qpskLowMixPDFReal A σ).comp measurable_snd)).log

private lemma integrable_sq_singleLetterLLR_slice (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) :
    Integrable (fun y : ℂ ↦ (singleLetterLLR A σ (d, y)) ^ 2) (qpskLowChannel A σ hσ d) := by
  rw [qpskLowChannel_apply A σ hσ d, qpskLowCondMeasure_def,
    integrable_withDensity_iff (measurable_qpskLowCondPDF A σ d)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  let C₀ : ℝ := Real.log 2 + 2 * A ^ 2 / σ ^ 2
  let C₂ : ℝ := 2 / σ ^ 2
  have hdom : Integrable (fun y : ℂ ↦
      (2 * C₀ ^ 2) * qpskLowCondPDFReal A σ d y +
      (2 * C₂ ^ 2) * (qpskLowCondPDFReal A σ d y * ‖y‖ ^ 4)) :=
    ((integrable_qpskLowCondPDFReal A hσ d).const_mul _).add
      ((integrable_qpskLowCondPDFReal_mul_norm_pow_four A hσ d).const_mul _)
  refine hdom.mono' (((measurable_singleLetterLLR A σ).comp measurable_prodMk_left).pow_const 2
    |>.mul (measurable_qpskLowCondPDF A σ d).ennreal_toReal).aestronglyMeasurable
    (ae_of_all _ fun y ↦ ?_)
  rw [toReal_qpskLowCondPDF, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _)
    (qpskLowCondPDFReal_nonneg A σ d y))]
  have hsq : (singleLetterLLR A σ (d, y)) ^ 2 ≤ (C₀ + C₂ * ‖y‖ ^ 2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_log_cond_div_mix_le A hσ d y).trans_eq
      (by dsimp [C₀, C₂]; ring)) 2
  have hquad : (C₀ + C₂ * ‖y‖ ^ 2) ^ 2 ≤ 2 * C₀ ^ 2 + 2 * C₂ ^ 2 * ‖y‖ ^ 4 := by
    have h1 : (C₀ + C₂ * ‖y‖ ^ 2) ^ 2 ≤ 2 * C₀ ^ 2 + 2 * (C₂ * ‖y‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (C₀ - C₂ * ‖y‖ ^ 2)]
    linarith [show (C₂ * ‖y‖ ^ 2) ^ 2 = C₂ ^ 2 * ‖y‖ ^ 4 by ring]
  have hmul_le := mul_le_mul_of_nonneg_right (hsq.trans hquad)
    (qpskLowCondPDFReal_nonneg A σ d y)
  linarith [show (2 * C₀ ^ 2 + 2 * C₂ ^ 2 * ‖y‖ ^ 4) * qpskLowCondPDFReal A σ d y =
    2 * C₀ ^ 2 * qpskLowCondPDFReal A σ d y +
    2 * C₂ ^ 2 * (qpskLowCondPDFReal A σ d y * ‖y‖ ^ 4) by ring]

private lemma memLp_singleLetterLLR (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    MemLp (singleLetterLLR A σ) 2
      ((PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ) := by
  rw [memLp_two_iff_integrable_sq (measurable_singleLetterLLR A σ).aestronglyMeasurable,
    Measure.integrable_compProd_iff
      ((measurable_singleLetterLLR A σ).pow_const 2).aestronglyMeasurable]
  exact ⟨ae_of_all _ (integrable_sq_singleLetterLLR_slice A hσ), Integrable.of_finite⟩

private lemma mul_log_cond_div_mix_eq (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (d : Bool) (y : ℂ) :
    qpskLowCondPDFReal A σ d y *
      Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
        qpskLowCondPDFReal A σ d y) =
      qpskLowCondPDFReal A σ d y * Real.log 2 -
        qpskLowCondPDFReal A σ d y * singleLetterLLR A σ (d, y) := by
  have hpd := qpskLowCondPDFReal_pos A hσ.ne' d y
  have hpm := qpskLowMixPDFReal_pos A hσ.ne' y
  have hsum_ne := (add_pos (qpskLowCondPDFReal_pos A hσ.ne' false y)
    (qpskLowCondPDFReal_pos A hσ.ne' true y)).ne'
  rw [singleLetterLLR_def, show (qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
        qpskLowCondPDFReal A σ d y =
      2 * (qpskLowCondPDFReal A σ d y / qpskLowMixPDFReal A σ y)⁻¹
      by rw [qpskLowMixPDFReal_def]; field_simp [hpd.ne', hsum_ne],
    Real.log_mul (by norm_num) (inv_ne_zero (div_pos hpd hpm).ne'), Real.log_inv]
  ring

private lemma integral_singleLetterLLR (A : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ p, singleLetterLLR A σ p ∂((PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ) =
      qpskLowChannelMutualInfo A σ * Real.log 2 := by
  let P₁ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let W₁ : Kernel Bool ℂ := qpskLowChannel A σ hσ
  have hint : Integrable (singleLetterLLR A σ) (P₁ ⊗ₘ W₁) :=
    (memLp_singleLetterLLR A hσ).integrable one_le_two
  rw [Measure.integral_compProd hint]
  have hslice_int : ∀ d : Bool,
      Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y * singleLetterLLR A σ (d, y)) := by
    intro d
    have hm_d : Measurable (fun y : ℂ ↦ singleLetterLLR A σ (d, y)) :=
      (measurable_singleLetterLLR A σ).comp measurable_prodMk_left
    have hd : Integrable (fun y : ℂ ↦ singleLetterLLR A σ (d, y)) (W₁ d) :=
      ((memLp_two_iff_integrable_sq hm_d.aestronglyMeasurable).mpr
        (integrable_sq_singleLetterLLR_slice A hσ d)).integrable one_le_two
    rw [show W₁ d = qpskLowCondMeasure A σ d from qpskLowChannel_apply A σ hσ d,
      qpskLowCondMeasure_def, integrable_withDensity_iff (measurable_qpskLowCondPDF A σ d)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hd
    refine hd.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [toReal_qpskLowCondPDF, mul_comm]
  have hint_log2 : ∀ d : Bool, Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y *
      Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
        qpskLowCondPDFReal A σ d y)) := fun d ↦ by
    rw [show (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y *
          Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
            qpskLowCondPDFReal A σ d y)) =
        fun y : ℂ ↦ qpskLowCondPDFReal A σ d y * Real.log 2 -
          qpskLowCondPDFReal A σ d y * singleLetterLLR A σ (d, y)
        from funext (mul_log_cond_div_mix_eq A hσ d)]
    exact ((integrable_qpskLowCondPDFReal A hσ d).mul_const _).sub (hslice_int d)
  have hslice_eq : ∀ d : Bool,
      ∫ y : ℂ, singleLetterLLR A σ (d, y) ∂(W₁ d) =
        Real.log 2 - ∫ y : ℂ, qpskLowCondPDFReal A σ d y *
          Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
            qpskLowCondPDFReal A σ d y) := fun d ↦ by
    rw [show W₁ d = qpskLowCondMeasure A σ d from qpskLowChannel_apply A σ hσ d,
      qpskLowCondMeasure_def,
      integral_withDensity_eq_integral_toReal_smul (measurable_qpskLowCondPDF A σ d)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (∫ y : ℂ, (qpskLowCondPDF A σ d y).toReal • singleLetterLLR A σ (d, y)) =
        ∫ y : ℂ, qpskLowCondPDFReal A σ d y * singleLetterLLR A σ (d, y) :=
      integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [toReal_qpskLowCondPDF, smul_eq_mul])
    have hsub : (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y * singleLetterLLR A σ (d, y)) =
        fun y : ℂ ↦ qpskLowCondPDFReal A σ d y * Real.log 2 -
          qpskLowCondPDFReal A σ d y *
            Real.log ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
              qpskLowCondPDFReal A σ d y) := by
      ext y; linarith [mul_log_cond_div_mix_eq A hσ d y]
    rw [hcongr, hsub,
      integral_sub ((integrable_qpskLowCondPDFReal A hσ d).mul_const _) (hint_log2 d),
      integral_mul_const, integral_qpskLowCondPDFReal_eq_one A hσ d, one_mul]
  simp_rw [hslice_eq]
  rw [integral_fintype (Integrable.of_finite), Fintype.sum_bool]
  have hP1_real : ∀ b : Bool, P₁.real {b} = 1 / 2 := fun b ↦ by
    rw [measureReal_def, uniformBool_singleton, ENNReal.toReal_ofReal (by norm_num)]
  simp_rw [hP1_real, smul_eq_mul]
  rw [qpskLowChannelMutualInfo_def]
  have hint_bool : ∀ d : Bool, Integrable (fun y : ℂ ↦ qpskLowCondPDFReal A σ d y *
      Real.logb 2 ((qpskLowCondPDFReal A σ false y + qpskLowCondPDFReal A σ true y) /
        qpskLowCondPDFReal A σ d y)) := fun d ↦ by
    simpa only [Real.logb, mul_div_assoc'] using (hint_log2 d).div_const (Real.log 2)
  simp_rw [Fintype.sum_bool]
  rw [integral_add (hint_bool true) (hint_bool false)]
  simp_rw [Real.logb, mul_div_assoc', integral_div]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]
  ring

private lemma map_pi_compProd_eq_blockCompProd (A : ℝ) {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦
        ((PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ)).map
        (fun z : Fin n → Bool × ℂ ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)) =
      (Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure) ⊗ₘ
        qpskLowBlockChannel A σ hσ n := by
  let P₁ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let W₁ : Kernel Bool ℂ := qpskLowChannel A σ hσ
  let Pn : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ P₁
  let Wn : Kernel (Fin n → Bool) (Fin n → ℂ) := qpskLowBlockChannel A σ hσ n
  let Φ : (Fin n → Bool × ℂ) → (Fin n → Bool) × (Fin n → ℂ) :=
    fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
  have hρ₁_eq : P₁ ⊗ₘ W₁ =
      (P₁.prod (volume : Measure ℂ)).withDensity
        (fun p : Bool × ℂ ↦ ENNReal.ofReal (qpskLowCondPDFReal A σ p.1 p.2)) := by
    ext s hs
    rw [Measure.compProd_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs,
      lintegral_prod _ ((measurable_qpskLowCondPDFReal_uncurry A σ).ennreal_ofReal.indicator
        hs).aemeasurable]
    refine lintegral_congr fun b ↦ ?_
    rw [show W₁ b = qpskLowCondMeasure A σ b from qpskLowChannel_apply A σ hσ b,
      qpskLowCondMeasure_def, withDensity_apply _ (measurable_prodMk_left hs),
      ← lintegral_indicator (measurable_prodMk_left hs)]
    rfl
  have hPnWn_eq : Pn ⊗ₘ Wn =
      (Pn.prod (Measure.pi fun _ : Fin n ↦ volume)).withDensity
        (fun q : (Fin n → Bool) × (Fin n → ℂ) ↦
          ENNReal.ofReal (qpskLowProdPDFReal A σ n q.1 q.2)) := by
    have hmk : IsMarkovKernel
        ((Kernel.const (Fin n → Bool) (Measure.pi fun _ : Fin n ↦ volume)).withDensity
          (fun x y ↦ ENNReal.ofReal (qpskLowProdPDFReal A σ n x y))) :=
      isMarkovKernel_qpskLowBlockChannel A hσ n
    rw [show Wn = (Kernel.const (Fin n → Bool) (Measure.pi fun _ : Fin n ↦ volume)).withDensity
          (fun x y ↦ ENNReal.ofReal (qpskLowProdPDFReal A σ n x y))
        from qpskLowBlockChannel_def A σ hσ n,
      Measure.compProd_withDensity (measurable_qpskLowProdPDFReal A σ n).ennreal_ofReal,
      Measure.compProd_const]
  rw [hPnWn_eq]
  let e : (Fin n → Bool × ℂ) ≃ᵐ (Fin n → Bool) × (Fin n → ℂ) :=
    MeasurableEquiv.arrowProdEquivProdArrow Bool ℂ (Fin n)
  have he_coe : (e : (Fin n → Bool × ℂ) → (Fin n → Bool) × (Fin n → ℂ)) = Φ := by
    ext z <;> rfl
  have hmp : MeasurePreserving e
      (Measure.pi fun _ : Fin n ↦ P₁.prod (volume : Measure ℂ))
      (Pn.prod (Measure.pi fun _ : Fin n ↦ volume)) :=
    measurePreserving_arrowProdEquivProdArrow Bool ℂ (Fin n)
      (fun _ ↦ P₁) (fun _ ↦ volume)
  have hpi_dens :
      (Measure.pi fun _ : Fin n ↦ P₁ ⊗ₘ W₁) =
        (Measure.pi fun _ : Fin n ↦ P₁.prod (volume : Measure ℂ)).withDensity
          (fun z : Fin n → Bool × ℂ ↦
            ENNReal.ofReal (∏ i : Fin n, qpskLowCondPDFReal A σ (z i).1 (z i).2)) := by
    have h := measure_pi_const_withDensity_eq (P₁.prod (volume : Measure ℂ)) (n := n)
      (fun _ p ↦ qpskLowCondPDFReal A σ p.1 p.2)
      (fun _ ↦ measurable_qpskLowCondPDFReal_uncurry A σ)
      (fun _ p ↦ qpskLowCondPDFReal_nonneg A σ p.1 p.2)
    simpa only [← hρ₁_eq] using h.symm
  change (Measure.pi fun _ : Fin n ↦ P₁ ⊗ₘ W₁).map Φ = _
  rw [hpi_dens, ← he_coe, e.map_withDensity, hmp.map_eq]
  refine withDensity_congr_ae (ae_of_all _ fun q ↦ ?_)
  rfl

/-- Chebyshev lower-tail concentration bound for the $n$-fold block log-likelihood ratio sum of
`Papers.arxiv_2105_11272.qpskLowBlockChannel` under uniform binary i.i.d. inputs: for $n \ge 1$
and $\delta > 0$, the joint probability that $\ln (P_{Y^n \mid V^{L,n}}(y \mid x) / P_{Y^n}(y))$
falls at or below $n (I(V^L; Y) \ln 2 - \delta)$ is bounded by
$\mathrm{Var}(\text{singleLetterLLR}) / (n \delta^2)$. -/
theorem blockLLR_tail_bound (A : ℝ) {σ : ℝ} (hσ : 0 < σ) {δ : ℝ} (hδ : 0 < δ)
    {n : ℕ} (hn : 1 ≤ n) :
    ((Measure.pi fun _ : Fin n ↦ (PMF.uniformFintype Bool).toMeasure) ⊗ₘ
        qpskLowBlockChannel A σ hσ n).real
        {p | Real.log (qpskLowProdPDFReal A σ n p.1 p.2 /
          qpskLowProdMixPDFReal A σ n p.2) ≤
          (n : ℝ) * (qpskLowChannelMutualInfo A σ * Real.log 2 - δ)} ≤
      variance (singleLetterLLR A σ)
        ((PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ) /
        ((n : ℝ) * δ ^ 2) := by
  let ρ₁ : Measure (Bool × ℂ) := (PMF.uniformFintype Bool).toMeasure ⊗ₘ qpskLowChannel A σ hσ
  let ρn : Measure (Fin n → Bool × ℂ) := Measure.pi fun _ : Fin n ↦ ρ₁
  let Φ : (Fin n → Bool × ℂ) → (Fin n → Bool) × (Fin n → ℂ) :=
    fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
  have hΦ_meas : Measurable Φ :=
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  let I_nat : ℝ := qpskLowChannelMutualInfo A σ * Real.log 2
  let S : (Fin n → Bool × ℂ) → ℝ := fun z ↦ ∑ i : Fin n, singleLetterLLR A σ (z i)
  have hmem₁ : MemLp (singleLetterLLR A σ) 2 ρ₁ := memLp_singleLetterLLR A hσ
  have hint₁ : Integrable (singleLetterLLR A σ) ρ₁ := hmem₁.integrable one_le_two
  have hmem_coord : ∀ i : Fin n,
      MemLp (fun z : Fin n → Bool × ℂ ↦ singleLetterLLR A σ (z i)) 2 ρn :=
    fun i ↦ hmem₁.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ ρ₁) i)
  have hmem_S : MemLp S 2 ρn := memLp_finsetSum Finset.univ fun i _ ↦ hmem_coord i
  have hindep : Pairwise (fun i j : Fin n ↦
      IndepFun (fun z : Fin n → Bool × ℂ ↦ singleLetterLLR A σ (z i))
        (fun z : Fin n → Bool × ℂ ↦ singleLetterLLR A σ (z j)) ρn) :=
    fun _ _ hij ↦ (iIndepFun_pi (X := fun _ : Fin n ↦ singleLetterLLR A σ)
      (fun _ ↦ (measurable_singleLetterLLR A σ).aemeasurable)).indepFun hij
  have hvar_S : variance S ρn = (n : ℝ) * variance (singleLetterLLR A σ) ρ₁ := by
    have hsum_var := IndepFun.variance_sum (s := Finset.univ)
      (X := fun i (z : Fin n → Bool × ℂ) ↦ singleLetterLLR A σ (z i))
      (fun i _ ↦ hmem_coord i) (fun i _ j _ hij ↦ hindep hij)
    rw [show (∑ i : Fin n, fun z : Fin n → Bool × ℂ ↦ singleLetterLLR A σ (z i)) = S
        from funext fun _ ↦ by simp [S]] at hsum_var
    rw [Finset.sum_congr rfl fun i _ ↦
        (measurePreserving_eval (fun _ : Fin n ↦ ρ₁) i).variance_fun_comp
          (measurable_singleLetterLLR A σ).aemeasurable,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_var
    exact hsum_var
  have hint_S : ∫ z, S z ∂ρn = (n : ℝ) * I_nat := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hmem_coord i).integrable one_le_two,
      Finset.sum_congr rfl fun i _ ↦
        (integral_comp_eval (μ := fun _ : Fin n ↦ ρ₁) (i := i)
          hint₁.aestronglyMeasurable).trans (integral_singleLetterLLR A hσ),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcheb_real : ρn.real {z | (n : ℝ) * δ ≤ |S z - ∫ x, S x ∂ρn|} ≤
      variance (singleLetterLLR A σ) ρ₁ / ((n : ℝ) * δ ^ 2) := by
    rw [measureReal_def]
    refine (ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg S ρn) (sq_nonneg _))
      (meas_ge_le_variance_div_sq hmem_S (mul_pos hn_pos hδ))).trans_eq ?_
    rw [hvar_S]
    field_simp [hn_pos.ne', hδ.ne']
  have hlog_prod : ∀ z : Fin n → Bool × ℂ,
      Real.log (qpskLowProdPDFReal A σ n (Φ z).1 (Φ z).2 /
        qpskLowProdMixPDFReal A σ n (Φ z).2) = S z := fun z ↦ by
    simp only [Φ, qpskLowProdPDFReal_def, qpskLowProdMixPDFReal_def, S, singleLetterLLR]
    rw [← Finset.prod_div_distrib, Real.log_prod fun i _ ↦
      (div_pos (qpskLowCondPDFReal_pos A hσ.ne' (z i).1 (z i).2)
        (qpskLowMixPDFReal_pos A hσ.ne' (z i).2)).ne']
  let E : Set ((Fin n → Bool) × (Fin n → ℂ)) :=
    {p | Real.log (qpskLowProdPDFReal A σ n p.1 p.2 / qpskLowProdMixPDFReal A σ n p.2) ≤
      (n : ℝ) * (I_nat - δ)}
  have hset_meas : MeasurableSet E := measurableSet_le
    ((measurable_qpskLowProdPDFReal A σ n).div
      ((measurable_qpskLowProdMixPDFReal A σ n).comp measurable_snd)).log measurable_const
  rw [← map_pi_compProd_eq_blockCompProd A hσ n, map_measureReal_apply hΦ_meas hset_meas]
  have hsub : Φ ⁻¹' E ⊆ {z : Fin n → Bool × ℂ | (n : ℝ) * δ ≤ |S z - ∫ x, S x ∂ρn|} := by
    intro z hz
    simp only [E, Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
    rw [hlog_prod z] at hz
    rw [hint_S, abs_sub_comm]
    exact (by linarith : (n : ℝ) * δ ≤ (n : ℝ) * I_nat - S z).trans (le_abs_self _)
  exact (measureReal_mono hsub).trans hcheb_real

end Concentration

end Papers.arxiv_2105_11272
