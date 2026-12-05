module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianxin Dai, Feng Zhu, Cunhua Pan, Hong
   Ren, Kezhi Wang, "Statistical CSI-Based Transmission Design for Reconfigurable Intelligent
   Surface-aided Massive MIMO Systems with Hardware Impairments", arXiv:2110.06439 (v1),
   https://arxiv.org/abs/2110.06439. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_06439.Defs
public import Papers.arxiv_2110_06439.Moments
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Complex Gaussian Product-Measure & `MemLp` Integration Helpers

Provides Fubini, product-measure coordinate projection, `MemLp` Hölder-exponent, and first-
through fourth-order scalar and linear-form complex Gaussian integration identities used across
the channel and rate derivations for Dai et al., `arXiv:2110.06439v1`.
-/

open scoped ENNReal NNReal BigOperators Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2110_06439

public section

/-! ### 1. Product-Measure Projection, `MemLp` & Integrability Helpers -/

/-- Integrability of a finite sum of integrable functions. -/
lemma integrable_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x : α ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Linearity of Bochner integration over a finite sum of integrable functions. -/
lemma integral_finset_sum_integrable {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x : α, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x : α, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hfs : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hfs,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Change of variables along a measurable `MeasurePreserving` map. -/
lemma integral_measurePreserving {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) (hgm : Measurable g) (f : β → E)
    (hf : AEStronglyMeasurable f ν) :
    (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  have hmap := hg.map_eq
  have hf' : AEStronglyMeasurable f (Measure.map g μ) := by rwa [hmap]
  rw [← hmap, integral_map hgm.aemeasurable hf']

/-- Marginalizes an integral depending on a single coordinate of a product probability measure. -/
lemma integral_eval_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) (f : X i → E) (hf : AEStronglyMeasurable f (μ i)) :
    (∫ x : Π j, X j, f (x i) ∂Measure.pi μ) = ∫ y, f y ∂μ i :=
  integral_comp_eval (i := i) (f := f) hf

/-- Marginalizes an integral depending on two distinct coordinates of a product measure. -/
lemma integral_eval_pair_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {a b : ι} (hab : a ≠ b) (f : X a × X b → E)
    (hf : AEStronglyMeasurable f ((μ a).prod (μ b))) :
    (∫ x : Π j, X j, f (x a, x b) ∂Measure.pi μ) = ∫ p, f p ∂(μ a).prod (μ b) :=
  integral_measurePreserving (TauCeti.measurePreserving_eval_pair μ hab) (by fun_prop) f hf

/-- Integrability of a single-coordinate function on a product probability measure. -/
lemma integrable_eval_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {E : Type*} [NormedAddCommGroup E]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {f : X i → E} (hf : Integrable f (μ i)) :
    Integrable (fun x : Π j, X j ↦ f (x i)) (Measure.pi μ) :=
  (measurePreserving_eval μ i).integrable_comp_of_integrable hf

/-- Pullback of `MemLp` membership along a `MeasurePreserving` map. -/
lemma memLp_comp_measurePreserving {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {g : α → β}
    (hg : MeasurePreserving g μ ν) {f : β → E} {p : ℝ≥0∞}
    (hf : MemLp f p ν) : MemLp (fun x ↦ f (g x)) p μ :=
  hf.comp_measurePreserving hg

/-- `MemLp` membership for a single-coordinate function on a product probability measure. -/
lemma memLp_eval_pi {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {E : Type*} [NormedAddCommGroup E]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) {f : X i → E} {p : ℝ≥0∞} (hf : MemLp f p (μ i)) :
    MemLp (fun x : Π j, X j ↦ f (x i)) p (Measure.pi μ) :=
  memLp_comp_measurePreserving (measurePreserving_eval μ i) hf

/-- `MemLp` membership for a finite sum of `MemLp` functions. -/
lemma memLp_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] {p : ℝ≥0∞}
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x : α ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Hölder exponent triple `(8, 8, 4)` for `L^8 × L^8 → L^4`. -/
lemma holderTriple_eight_eight_four : ENNReal.HolderTriple 8 8 4 := by
  refine ⟨?_⟩
  have h8 : (8 : ℝ≥0∞) = ((8 : ℝ≥0) : ℝ≥0∞) := rfl
  have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h8, h4, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num)]
  norm_num

/-- Hölder exponent triple `(4, 4, 2)` for `L^4 × L^4 → L^2`. -/
lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := by
  refine ⟨?_⟩
  have h4 : (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) := rfl
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h4, h2, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num)]
  norm_num

/-- Hölder exponent triple `(2, 2, 1)` for `L^2 × L^2 → L^1`. -/
lemma holderTriple_two_two_one : ENNReal.HolderTriple 2 2 1 := by
  refine ⟨?_⟩
  have h2 : (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) := rfl
  have h1 : (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) := rfl
  rw [h2, h1, ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add, ← ENNReal.coe_inv (by norm_num)]
  norm_num

private lemma memLp_star {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞}
    (hf : MemLp f p μ) : MemLp (fun x ↦ star (f x)) p μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

/-- Squared norm of an `L^4` function belongs to `L^2`. -/
lemma memLp_norm_sq_two_of_four {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 4 μ) :
    MemLp (fun x ↦ ‖f x‖ ^ 2) 2 μ := by
  let _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hn := MemLp.norm hf
  have heq : (fun x ↦ ‖f x‖ ^ 2) = (fun x ↦ ‖f x‖) * (fun x ↦ ‖f x‖) := by funext x; simp [sq]
  exact heq ▸ hn.mul hn

/-- Squared norm of an `L^2` function is integrable on a finite measure space. -/
lemma integrable_norm_sq_of_memLp_two {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  have hn := MemLp.norm hf
  have heq : (fun x ↦ ‖f x‖ ^ 2) = (fun x ↦ ‖f x‖) * (fun x ↦ ‖f x‖) := by funext x; simp [sq]
  exact (heq ▸ hn.mul hn).integrable le_rfl

/-- Squared norm of an `L^4` function is integrable on a finite measure space. -/
lemma integrable_norm_sq_of_four {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} [IsFiniteMeasure μ] {f : α → E} (hf : MemLp f 4 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  integrable_norm_sq_of_memLp_two (hf.mono_exponent (by norm_num))

/-- Product of squared norms of two `L^4` functions is integrable. -/
lemma integrable_norm_sq_mul_of_four {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f g : α → E} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2 * ‖g x‖ ^ 2) μ := by
  let _ : ENNReal.HolderTriple 2 2 1 := holderTriple_two_two_one
  exact (memLp_norm_sq_two_of_four hf).integrable_mul (memLp_norm_sq_two_of_four hg)

/-! ### 2. Complex Gaussian Scalar and Linear-Form Expectations -/

/-- Second moment of `c + b` when `b ∈ L^2` has mean zero: `E[‖c + b‖^2] = ‖c‖^2 + E[‖b‖^2]`. -/
lemma integral_norm_sq_const_add_of_integral_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] (c : ℂ) {b : α → ℂ}
    (hb : MemLp b 2 μ) (hb0 : ∫ x, b x ∂μ = 0) :
    (∫ x, ‖c + b x‖ ^ 2 ∂μ) = ‖c‖ ^ 2 + ∫ x, ‖b x‖ ^ 2 ∂μ := by
  have hint_b : Integrable b μ := hb.integrable (by norm_num)
  have hint_bsq : Integrable (fun x ↦ ‖b x‖ ^ 2) μ := integrable_norm_sq_of_memLp_two hb
  have hint_re : Integrable (fun x ↦ 2 * (c * star (b x)).re) μ :=
    (Complex.reCLM.integrable_comp
      ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_b).const_mul c)).const_mul 2
  have hexp : ∀ x, ‖c + b x‖ ^ 2 = ‖c‖ ^ 2 + ‖b x‖ ^ 2 + 2 * (c * star (b x)).re := by
    intro x
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z ↦ by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    simp only [hns, star_add, add_mul, mul_add, Complex.add_re, Complex.mul_re, Complex.star_def,
      Complex.conj_re, Complex.conj_im]
    ring
  simp_rw [hexp]
  have hi1 : Integrable (fun x ↦ ‖c‖ ^ 2 + ‖b x‖ ^ 2) μ :=
    (integrable_const (‖c‖ ^ 2)).add hint_bsq
  rw [integral_add hi1 hint_re, integral_add (integrable_const (‖c‖ ^ 2)) hint_bsq,
    integral_const, probReal_univ, one_smul, integral_const_mul]
  have hre0 : (∫ x, (c * star (b x)).re ∂μ) = 0 := by
    have h1 := integral_re (μ := μ)
      ((Complex.conjCLE.toContinuousLinearMap.integrable_comp hint_b).const_mul c)
    have h2 : (∫ x, c * star (b x) ∂μ) = 0 := by
      rw [integral_const_mul]; simp only [Complex.star_def]; rw [integral_conj, hb0]; simp
    simp only [RCLike.re_to_complex] at h1
    change (∫ x, (c * star (b x)).re ∂μ) = (∫ x, c * star (b x) ∂μ).re at h1
    rw [h1, h2, Complex.zero_re]
  rw [hre0, mul_zero, add_zero]

/-- Identity function is integrable under `complexGaussian1D 0 v`. -/
lemma integrable_id_complexGaussian1D_zero (v : ℝ) :
    Integrable (fun z : ℂ ↦ z) (complexGaussian1D 0 v) :=
  (memLp_id_complexGaussian1D 0 v 1 (by simp)).integrable le_rfl

/-- Complex conjugate is integrable under `complexGaussian1D 0 v`. -/
lemma integrable_star_complexGaussian1D_zero (v : ℝ) :
    Integrable (fun z : ℂ ↦ star z) (complexGaussian1D 0 v) :=
  Complex.conjCLE.toContinuousLinearMap.integrable_comp (integrable_id_complexGaussian1D_zero v)

/-- Mean of `star z` under `complexGaussian1D 0 v` vanishes. -/
lemma integral_star_complexGaussian1D_zero (v : ℝ) :
    ∫ z : ℂ, star z ∂complexGaussian1D 0 v = 0 := by
  simp only [Complex.star_def]; rw [integral_conj, integral_id_complexGaussian1D]; simp

/-- Second moment `E[‖a + b Z‖^2] = ‖a‖^2 + v ‖b‖^2` for `Z ∼ CN(0, v)` (`0 ≤ v`). -/
lemma integral_norm_sq_const_add_mul_complexGaussian1D (a b : ℂ) {v : ℝ} (hv : 0 ≤ v) :
    (∫ z : ℂ, ‖a + b * z‖ ^ 2 ∂complexGaussian1D 0 v) = ‖a‖ ^ 2 + v * ‖b‖ ^ 2 := by
  have hmem : MemLp (fun z : ℂ ↦ b * z) 2 (complexGaussian1D 0 v) :=
    (memLp_id_complexGaussian1D 0 v 2 (by simp)).const_mul b
  have h0 : (∫ z : ℂ, b * z ∂complexGaussian1D 0 v) = 0 := by
    rw [integral_const_mul, integral_id_complexGaussian1D, mul_zero]
  rw [integral_norm_sq_const_add_of_integral_zero a hmem h0]
  simp_rw [norm_mul, mul_pow]
  rw [integral_const_mul, integral_norm_sq_complexGaussian1D hv, mul_comm]

/-- Shifted fourth-order modulus moment `E[‖v + s Z‖^4]` for `Z ∼ CN(0, 1)`. -/
lemma integral_norm_pow_four_const_add_ofReal_mul_complexGaussian1D (v : ℂ) (s : ℝ) :
    (∫ z : ℂ, ‖v + (s : ℂ) * z‖ ^ 4 ∂complexGaussian1D 0 1) =
      2 * s ^ 4 + ‖v‖ ^ 4 + 2 * s ^ 2 * ‖v‖ ^ 2 + 4 * s ^ 2 * ((1 / 2 : ℝ) * ‖v‖ ^ 2) := by
  have hpoly : ∀ z : ℂ, ‖v + (s : ℂ) * z‖ ^ 4 =
      ‖v‖ ^ 4 + s ^ 4 * ‖z‖ ^ 4 + 2 * ‖v‖ ^ 2 * s ^ 2 * ‖z‖ ^ 2 +
      4 * s ^ 2 * ((v * star z).re) ^ 2 + 4 * ‖v‖ ^ 2 * s * (v * star z).re +
      4 * s ^ 3 * (v * star ((‖z‖ ^ 2 : ℂ) * z)).re := by
    intro z
    have hsq : ‖v + (s : ℂ) * z‖ ^ 2 = ‖v‖ ^ 2 + s ^ 2 * ‖z‖ ^ 2 + 2 * s * (v * star z).re := by
      have hns : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w ↦ by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp only [hns, star_add, star_mul, Complex.star_def, Complex.conj_ofReal, add_mul,
        mul_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Complex.mul_im]
      ring
    have hcube : (v * star ((‖z‖ ^ 2 : ℂ) * z)).re = ‖z‖ ^ 2 * (v * star z).re := by
      have : v * star ((‖z‖ ^ 2 : ℂ) * z) = ((‖z‖ ^ 2 : ℝ) : ℂ) * (v * star z) := by
        simp only [star_mul, Complex.star_def, map_pow, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      rw [this, Complex.re_ofReal_mul]
    calc ‖v + (s : ℂ) * z‖ ^ 4 = (‖v + (s : ℂ) * z‖ ^ 2) ^ 2 := by ring
      _ = (‖v‖ ^ 2 + s ^ 2 * ‖z‖ ^ 2 + 2 * s * (v * star z).re) ^ 2 := by rw [hsq]
      _ = ‖v‖ ^ 4 + s ^ 4 * ‖z‖ ^ 4 + 2 * ‖v‖ ^ 2 * s ^ 2 * ‖z‖ ^ 2 +
          4 * s ^ 2 * ((v * star z).re) ^ 2 + 4 * ‖v‖ ^ 2 * s * (v * star z).re +
          4 * s ^ 3 * (v * star ((‖z‖ ^ 2 : ℂ) * z)).re := by rw [hcube]; ring
  simp_rw [hpoly]
  have h1 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 4) (complexGaussian1D 0 1) := by
    simpa using (memLp_id_complexGaussian1D 0 1 4 (by simp)).integrable_norm_rpow
      (by norm_num) (by simp)
  have h2 : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) (complexGaussian1D 0 1) :=
    integrable_norm_sq_complexGaussian1D 0 1
  have h3 : Integrable (fun z : ℂ ↦ ((v * star z).re) ^ 2) (complexGaussian1D 0 1) := by
    refine Integrable.mono' (h2.const_mul (‖v‖ ^ 2)) (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_sq]
    have habs : |(v * star z).re| ≤ ‖v * star z‖ := Complex.abs_re_le_norm _
    have hsq : (v * star z).re ^ 2 ≤ ‖v * star z‖ ^ 2 := by
      nlinarith [abs_nonneg (v * star z).re, norm_nonneg (v * star z),
        abs_mul_abs_self (v * star z).re]
    calc (v * star z).re ^ 2 ≤ ‖v * star z‖ ^ 2 := hsq
      _ = ‖v‖ ^ 2 * ‖z‖ ^ 2 := by rw [norm_mul, norm_star, mul_pow]
  have h4 : Integrable (fun z : ℂ ↦ (v * star z).re) (complexGaussian1D 0 1) :=
    Complex.reCLM.integrable_comp ((integrable_star_complexGaussian1D_zero 1).const_mul v)
  have hz3 : Integrable (fun z : ℂ ↦ (‖z‖ ^ 2 : ℂ) * z) (complexGaussian1D 0 1) := by
    have h3n : Integrable (fun z : ℂ ↦ ‖z‖ ^ 3) (complexGaussian1D 0 1) := by
      simpa using (memLp_id_complexGaussian1D 0 1 3 (by simp)).integrable_norm_rpow
        (by norm_num) (by simp)
    refine Integrable.mono' h3n (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [norm_mul, norm_pow, Complex.norm_real, norm_norm]
    exact le_of_eq (by ring)
  have h5c : Integrable (fun z : ℂ ↦ v * star ((‖z‖ ^ 2 : ℂ) * z)) (complexGaussian1D 0 1) :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hz3).const_mul v
  have h5 : Integrable (fun z : ℂ ↦ (v * star ((‖z‖ ^ 2 : ℂ) * z)).re)
      (complexGaussian1D 0 1) :=
    Complex.reCLM.integrable_comp h5c
  have h4_0 : (∫ z : ℂ, (v * star z).re ∂complexGaussian1D 0 1) = 0 := by
    have h := integral_re (μ := complexGaussian1D 0 1)
      ((integrable_star_complexGaussian1D_zero 1).const_mul v)
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_const_mul, integral_star_complexGaussian1D_zero, mul_zero, Complex.zero_re]
  have h5_0 : (∫ z : ℂ, (v * star ((‖z‖ ^ 2 : ℂ) * z)).re ∂complexGaussian1D 0 1) = 0 := by
    have h := integral_re (μ := complexGaussian1D 0 1) h5c
    simp only [RCLike.re_to_complex] at h
    rw [h, integral_const_mul]
    simp only [Complex.star_def]
    rw [integral_conj, integral_norm_sq_mul_complexGaussian1D_zero zero_le_one]
    simp
  have hi01 : Integrable (fun z : ℂ ↦ ‖v‖ ^ 4 + s ^ 4 * ‖z‖ ^ 4) (complexGaussian1D 0 1) :=
    (integrable_const _).add (h1.const_mul _)
  have hi02 : Integrable (fun z : ℂ ↦ ‖v‖ ^ 4 + s ^ 4 * ‖z‖ ^ 4 + 2 * ‖v‖ ^ 2 * s ^ 2 * ‖z‖ ^ 2)
      (complexGaussian1D 0 1) := hi01.add (h2.const_mul _)
  have hi03 : Integrable (fun z : ℂ ↦ ‖v‖ ^ 4 + s ^ 4 * ‖z‖ ^ 4 + 2 * ‖v‖ ^ 2 * s ^ 2 * ‖z‖ ^ 2 +
      4 * s ^ 2 * ((v * star z).re) ^ 2) (complexGaussian1D 0 1) := hi02.add (h3.const_mul _)
  have hi04 : Integrable (fun z : ℂ ↦ ‖v‖ ^ 4 + s ^ 4 * ‖z‖ ^ 4 + 2 * ‖v‖ ^ 2 * s ^ 2 * ‖z‖ ^ 2 +
      4 * s ^ 2 * ((v * star z).re) ^ 2 + 4 * ‖v‖ ^ 2 * s * (v * star z).re)
      (complexGaussian1D 0 1) := hi03.add (h4.const_mul _)
  rw [integral_add hi04 (h5.const_mul _), integral_add hi03 (h4.const_mul _),
    integral_add hi02 (h3.const_mul _), integral_add hi01 (h2.const_mul _),
    integral_add (integrable_const _) (h1.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_norm_pow_four_complexGaussian1D_zero zero_le_one,
    integral_norm_sq_complexGaussian1D zero_le_one,
    integral_re_mul_star_sq_complexGaussian1D_zero v zero_le_one, h4_0, h5_0]
  ring

/-- First moment of a linear form over independent complex Gaussians vanishes. -/
lemma integral_sum_mul_complexGaussianPi_zero {ι : Type*} [Fintype ι]
    (v : ι → ℝ) (c : ι → ℂ) :
    (∫ z : ι → ℂ, ∑ j : ι, c j * z j ∂Measure.pi fun j ↦ complexGaussian1D 0 (v j)) = 0 := by
  set μ := fun i : ι ↦ complexGaussian1D 0 (v i)
  rw [integral_finset_sum_integrable Finset.univ _ fun j _ ↦
    (integrable_eval_pi μ j (integrable_id_complexGaussian1D_zero (v j))).const_mul _]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [integral_const_mul, integral_eval_pi μ j (fun w : ℂ ↦ w) (by fun_prop),
    integral_id_complexGaussian1D, mul_zero]

/-- Second moment `E[‖∑ c_j Z_j‖^2] = ∑ v_j ‖c_j‖^2` for independent `Z_j ∼ CN(0, v_j)`. -/
lemma integral_norm_sq_sum_mul_complexGaussianPi {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j) (c : ι → ℂ) :
    (∫ z : ι → ℂ, ‖∑ j : ι, c j * z j‖ ^ 2 ∂Measure.pi fun j ↦ complexGaussian1D 0 (v j)) =
      ∑ j : ι, v j * ‖c j‖ ^ 2 := by
  set μ := fun i : ι ↦ complexGaussian1D 0 (v i)
  have hexp : ∀ z : ι → ℂ,
      ‖∑ j : ι, c j * z j‖ ^ 2 =
        ∑ j : ι, ∑ j' : ι, (c j * star (c j') * (z j * star (z j'))).re := by
    intro z
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      ← Complex.mul_conj, ← Complex.star_def, star_sum, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    simp only [star_mul]; ring_nf
  have hint_pair : ∀ j j' : ι,
      Integrable (fun z : ι → ℂ ↦ (c j * star (c j') * (z j * star (z j'))).re)
        (Measure.pi μ) := by
    intro j j'
    refine Complex.reCLM.integrable_comp (Integrable.const_mul ?_ _)
    by_cases hjj' : j = j'
    · subst hjj'
      have hsq : (fun z : ι → ℂ ↦ z j * star (z j)) =
          fun z : ι → ℂ ↦ ((‖z j‖ ^ 2 : ℝ) : ℂ) := by
        funext z
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hsq]
      exact Complex.ofRealCLM.integrable_comp
        (integrable_eval_pi μ j (integrable_norm_sq_complexGaussian1D 0 (v j)))
    · exact (TauCeti.measurePreserving_eval_pair μ hjj').integrable_comp_of_integrable
        ((integrable_id_complexGaussian1D_zero (v j)).mul_prod
          (integrable_star_complexGaussian1D_zero (v j')))
  simp_rw [hexp]
  rw [integral_finset_sum_integrable Finset.univ _ fun j _ ↦
    integrable_finset_sum_aux Finset.univ _ fun j' _ ↦ hint_pair j j']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finset_sum_integrable Finset.univ _ fun j' _ ↦ hint_pair j j',
    Finset.sum_eq_single j]
  · have hdiag : (fun z : ι → ℂ ↦ (c j * star (c j) * (z j * star (z j))).re) =
        fun z : ι → ℂ ↦ ‖c j‖ ^ 2 * ‖z j‖ ^ 2 := by
      funext z
      rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      norm_cast
    rw [hdiag, integral_const_mul,
      integral_eval_pi μ j (fun w : ℂ ↦ ‖w‖ ^ 2) (by fun_prop),
      integral_norm_sq_complexGaussian1D (hv j), mul_comm]
  · intro j' _ hne
    have hjj' : j ≠ j' := hne.symm
    have hre : (∫ z : ι → ℂ, (c j * star (c j') * (z j * star (z j'))).re ∂Measure.pi μ) =
        (∫ z : ι → ℂ, c j * star (c j') * (z j * star (z j')) ∂Measure.pi μ).re := by
      have hp : Integrable (fun p : ℂ × ℂ ↦ c j * star (c j') * (p.1 * star p.2))
          ((μ j).prod (μ j')) :=
        ((integrable_id_complexGaussian1D_zero (v j)).mul_prod
          (integrable_star_complexGaussian1D_zero (v j'))).const_mul _
      have h1 := integral_re (μ := Measure.pi μ)
        ((TauCeti.measurePreserving_eval_pair μ hjj').integrable_comp_of_integrable hp)
      simpa [RCLike.re_to_complex] using h1
    rw [hre, integral_const_mul,
      integral_eval_pair_pi μ hjj' (fun p : ℂ × ℂ ↦ p.1 * star p.2) (by fun_prop),
      integral_prod_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ star z),
      integral_id_complexGaussian1D, zero_mul, mul_zero, Complex.zero_re]
  · intro h; exact False.elim (h (Finset.mem_univ j))

/-- Shifted linear-form second moment `E[‖a + ∑ c_j Z_j‖^2] = ‖a‖^2 + ∑ v_j ‖c_j‖^2`. -/
lemma integral_norm_sq_add_sum_mul_complexGaussianPi {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : ∀ j, 0 ≤ v j) (a : ℂ) (c : ι → ℂ) :
    (∫ z : ι → ℂ, ‖a + ∑ j : ι, c j * z j‖ ^ 2 ∂Measure.pi fun j ↦ complexGaussian1D 0 (v j)) =
      ‖a‖ ^ 2 + ∑ j : ι, v j * ‖c j‖ ^ 2 := by
  set μ := fun i : ι ↦ complexGaussian1D 0 (v i)
  have hmem : MemLp (fun z : ι → ℂ ↦ ∑ j : ι, c j * z j) 2 (Measure.pi μ) :=
    memLp_finset_sum_aux Finset.univ _ fun j _ ↦
      (memLp_eval_pi μ j (memLp_id_complexGaussian1D 0 (v j) 2 (by simp))).const_mul _
  rw [integral_norm_sq_const_add_of_integral_zero a hmem
      (integral_sum_mul_complexGaussianPi_zero v c),
    integral_norm_sq_sum_mul_complexGaussianPi hv c]

end

end Papers.arxiv_2110_06439
