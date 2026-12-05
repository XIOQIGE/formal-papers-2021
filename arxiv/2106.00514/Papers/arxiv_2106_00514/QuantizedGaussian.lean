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
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# Quantized Gaussian Relative Entropy, Solidarity, Uniform Dithering, and Pinsker Bounds

Formalization of the quantized Gaussian relative entropy `D(Y)` (Introduction, Eq. `eq:quantise`),
its Section 2 solidarity with discrete Shannon entropy (Theorem `discreteDH`, Eq.
`entropyupperbound`), the uniform-dithering identities and Gaussian-relative-entropy comparison
(Eq. `eq:uniform`, Proposition `entropyupperboundbyuni`, Lemma `discretecontinuousD`), Pinsker
total-variation bounds, the total-variation singularity disproof for the Introduction remark
(lines 1277–1282), and the existence of a maximal lattice span for non-degenerate lattice laws,
from Gavalakis and Kontoyiannis, *"Entropy and the discrete central limit theorem"*
(`arXiv:2106.00514`).

## Main declarations

- Lattice floor quantization and quantized Gaussian laws: `latticeFloor`,
  `quantizedGaussianMeasure`, `quantizedGaussianMeasure_singleton_eq_intervalIntegral`,
  `quantizedGaussianMeasure_singleton_pos`, `quantizedGaussianMeasure_shift_anchor`,
  `quantizedGaussianMeasure_map_add_const`, `quantizedGaussianMeasure_map_const_mul`,
  `hasLatticeSpan_quantizedGaussianMeasure`.
- Canonical discrete Gaussian relative entropy: `discreteGaussianKLDiv`,
  `discreteGaussianKLDiv_eq_klDiv`, `discreteGaussianKLDiv_map_add_const`,
  `discreteGaussianKLDiv_map_const_mul`, `discreteGaussianKLDiv_ne_top`.
- Solidarity and discrete maximum-entropy upper bounds:
  `abs_toReal_discreteGaussianKLDiv_sub_entropy_deficit_le`, `discreteDH_bound`,
  `discreteDH_isBigO`, `entropyupperbound`.
- Uniform dithering and continuous comparison: `shannonEntropyRV_sum_sub_log_eq_diffEntropy_dither`,
  `entropyupperboundbyuni`, `discretecontinuousD_bound`, `discretecontinuousD_isBigO`.
- Pinsker bounds and TV singularity disproof: `etvDist_sq_le_two_mul_discreteGaussianKLDiv`,
  `probTvDist_quantizedGaussian_le`, `etvDist_of_isRealLatticeLaw_gaussianReal`,
  `probTvDist_of_isRealLatticeLaw_gaussianReal`,
  `probTvDist_quantizedGaussian_gaussianReal_eq_one`, `probTvDist_dithered_gaussianReal_le`.
- Maximal lattice span existence:
  `exists_hasMaximalLatticeSpan_of_isRealLatticeLaw_of_ne_dirac`,
  `exists_hasMaximalLatticeSpan_of_isRealLatticeLaw_of_variance_pos`.
-/

public section

namespace Papers.arxiv_2106_00514

open Asymptotics Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

private lemma isProb_map {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (P.map X) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; simp⟩

/-! ### Section 1: Lattice floor quantization and quantized Gaussian measures -/

section LatticeQuantization

/-- Lattice floor quantization onto `a + ℤ · h`: sends `x` to `a + ⌊(x - a) / h⌋ · h`. -/
noncomputable def latticeFloor (a h x : ℝ) : ℝ :=
  a + (⌊(x - a) / h⌋ : ℤ) * h

/-- Definitional unfolding of `latticeFloor`. -/
theorem latticeFloor_def (a h x : ℝ) :
    latticeFloor a h x = a + (⌊(x - a) / h⌋ : ℤ) * h := by rfl

/-- Lattice floor quantization `latticeFloor a h` is Borel measurable. -/
theorem measurable_latticeFloor (a h : ℝ) : Measurable (latticeFloor a h) := by
  have hfl : Measurable (fun x : ℝ ↦ (⌊(x - a) / h⌋ : ℤ)) :=
    Int.measurable_floor.comp ((measurable_id.sub_const a).div_const h)
  have hcast : Measurable (fun x : ℝ ↦ ((⌊(x - a) / h⌋ : ℤ) : ℝ)) :=
    (measurable_of_countable _).comp hfl
  rw [show latticeFloor a h = fun x ↦ a + ((⌊(x - a) / h⌋ : ℤ) : ℝ) * h from
    funext (latticeFloor_def a h)]
  exact measurable_const.add (hcast.mul_const h)

/-- Every value of `latticeFloor a h` lies on the lattice `a + ℤ · h`. -/
theorem latticeFloor_mem_range (a h x : ℝ) :
    latticeFloor a h x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h) :=
  ⟨⌊(x - a) / h⌋, (latticeFloor_def a h x).symm⟩

/-- Cell characterization of `latticeFloor`: for `0 < h`, `latticeFloor a h x = a + k * h` iff
`x ∈ [a + k * h, a + (k + 1) * h)`. -/
theorem latticeFloor_eq_iff {a h x : ℝ} (hh : 0 < h) (k : ℤ) :
    latticeFloor a h x = a + (k : ℝ) * h ↔
      a + (k : ℝ) * h ≤ x ∧ x < a + ((k : ℝ) + 1) * h := by
  rw [latticeFloor_def]
  have h1 : a + (⌊(x - a) / h⌋ : ℝ) * h = a + (k : ℝ) * h ↔ ⌊(x - a) / h⌋ = k :=
    ⟨fun heq ↦ Int.cast_injective (mul_right_cancel₀ hh.ne' (add_left_cancel heq)),
      fun heq ↦ by rw [heq]⟩
  rw [h1, Int.floor_eq_iff, le_div_iff₀ hh, div_lt_iff₀ hh]
  exact ⟨fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨hlo, hhi⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Every lattice point `a + k * h` is fixed by `latticeFloor a h` when `h ≠ 0`. -/
@[simp] theorem latticeFloor_lattice_point (a : ℝ) {h : ℝ} (hh : h ≠ 0) (k : ℤ) :
    latticeFloor a h (a + (k : ℝ) * h) = a + (k : ℝ) * h := by
  rw [latticeFloor_def, add_sub_cancel_left, mul_div_cancel_right₀ _ hh, Int.floor_intCast]

/-- Translation equivariance of `latticeFloor`. -/
@[simp] theorem latticeFloor_add_const (a h x c : ℝ) :
    latticeFloor (a + c) h (x + c) = latticeFloor a h x + c := by
  rw [latticeFloor_def, latticeFloor_def, show x + c - (a + c) = x - a by ring]; ring

/-- Positive scaling equivariance of `latticeFloor`. -/
theorem latticeFloor_const_mul (a h x : ℝ) {c : ℝ} (hc : 0 < c) :
    latticeFloor (c * a) (c * h) (c * x) = c * latticeFloor a h x := by
  rw [latticeFloor_def, latticeFloor_def,
    show (c * x - c * a) / (c * h) = (x - a) / h by
      rw [← mul_sub, mul_div_mul_left _ _ hc.ne']]
  ring

/-- Anchor shift invariance of `latticeFloor` along integer multiples of the span (`h ≠ 0`). -/
theorem latticeFloor_shift_int (a : ℝ) {h : ℝ} (hh : h ≠ 0) (m : ℤ) (x : ℝ) :
    latticeFloor (a + (m : ℤ) * h) h x = latticeFloor a h x := by
  rw [latticeFloor_def, latticeFloor_def,
    show (x - (a + (m : ℝ) * h)) / h = (x - a) / h - (m : ℝ) by
      rw [sub_add_eq_sub_sub, sub_div, mul_div_cancel_right₀ _ hh],
    Int.floor_sub_intCast]
  push_cast; ring

/-- The Gaussian law `N(m, v)` quantized onto the lattice `a + ℤ · h` via `latticeFloor a h`
(Eq. `eq:quantise`). -/
noncomputable def quantizedGaussianMeasure (a h m : ℝ) (v : ℝ≥0) : Measure ℝ :=
  (gaussianReal m v).map (latticeFloor a h)

/-- Definitional unfolding of `quantizedGaussianMeasure`. -/
theorem quantizedGaussianMeasure_def (a h m : ℝ) (v : ℝ≥0) :
    quantizedGaussianMeasure a h m v = (gaussianReal m v).map (latticeFloor a h) := by rfl

/-- Every quantized Gaussian measure is a probability measure. -/
scoped instance isProbabilityMeasure_quantizedGaussianMeasure (a h m : ℝ) (v : ℝ≥0) :
    IsProbabilityMeasure (quantizedGaussianMeasure a h m v) := by
  rw [quantizedGaussianMeasure_def]
  exact isProb_map (measurable_latticeFloor a h).aemeasurable

/-- Cell mass formula (Eq. `eq:quantise`): for `0 < h` and `v ≠ 0`, the atom mass of
`quantizedGaussianMeasure a h m v` at `a + k * h` is the integral of `gaussianPDFReal m v`
over `[a + k * h, a + (k + 1) * h]`. -/
theorem quantizedGaussianMeasure_singleton_eq_intervalIntegral (a : ℝ) {h : ℝ} (hh : 0 < h)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℤ) :
    quantizedGaussianMeasure a h m v {a + (k : ℝ) * h} =
      ENNReal.ofReal (∫ x in (a + (k : ℝ) * h)..(a + ((k : ℝ) + 1) * h),
        gaussianPDFReal m v x) := by
  have hpre : latticeFloor a h ⁻¹' {a + (k : ℝ) * h} =
      Set.Ico (a + (k : ℝ) * h) (a + ((k : ℝ) + 1) * h) := by ext x; exact latticeFloor_eq_iff hh k
  rw [quantizedGaussianMeasure_def,
    Measure.map_apply (measurable_latticeFloor a h) (measurableSet_singleton _), hpre,
    gaussianReal_apply_eq_integral m hv, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : a + (k : ℝ) * h ≤ a + ((k : ℝ) + 1) * h)]

private lemma continuous_gaussianPDFReal_aux (m : ℝ) (v : ℝ≥0) :
    Continuous (gaussianPDFReal m v) := by
  rw [gaussianPDFReal_def]; fun_prop

/-- Every lattice point `a + k * h` receives strictly positive mass under
`quantizedGaussianMeasure a h m v` when `0 < h` and `v ≠ 0`. -/
theorem quantizedGaussianMeasure_singleton_pos (a : ℝ) {h : ℝ} (hh : 0 < h) (m : ℝ)
    {v : ℝ≥0} (hv : v ≠ 0) (k : ℤ) :
    0 < quantizedGaussianMeasure a h m v {a + (k : ℝ) * h} := by
  rw [quantizedGaussianMeasure_singleton_eq_intervalIntegral a hh m hv k, ENNReal.ofReal_pos]
  exact intervalIntegral.integral_pos (by linarith)
    (continuous_gaussianPDFReal_aux m v).continuousOn
    (fun x _ ↦ gaussianPDFReal_nonneg m v x)
    ⟨a + (k : ℝ) * h, Set.left_mem_Icc.2 (by linarith), gaussianPDFReal_pos m v _ hv⟩

/-- Shifting the lattice anchor by an integer multiple of `h` leaves `quantizedGaussianMeasure`
unchanged (`h ≠ 0`). -/
theorem quantizedGaussianMeasure_shift_anchor (a : ℝ) {h : ℝ} (hh : h ≠ 0) (j : ℤ)
    (m : ℝ) (v : ℝ≥0) :
    quantizedGaussianMeasure (a + (j : ℤ) * h) h m v = quantizedGaussianMeasure a h m v := by
  rw [quantizedGaussianMeasure_def, quantizedGaussianMeasure_def]
  congr 1; ext x; exact latticeFloor_shift_int a hh j x

/-- Translation equivariance of `quantizedGaussianMeasure`. -/
theorem quantizedGaussianMeasure_map_add_const (a h m : ℝ) (v : ℝ≥0) (c : ℝ) :
    (quantizedGaussianMeasure a h m v).map (fun x ↦ x + c) =
      quantizedGaussianMeasure (a + c) h (m + c) v := by
  rw [quantizedGaussianMeasure_def, quantizedGaussianMeasure_def,
    Measure.map_map (by fun_prop) (measurable_latticeFloor a h),
    show ((fun x ↦ x + c) ∘ latticeFloor a h) = latticeFloor (a + c) h ∘ (fun x ↦ x + c) from
      funext fun x ↦ (latticeFloor_add_const a h x c).symm,
    ← Measure.map_map (measurable_latticeFloor (a + c) h) (by fun_prop),
    gaussianReal_map_add_const]

/-- Positive scaling equivariance of `quantizedGaussianMeasure`. -/
theorem quantizedGaussianMeasure_map_const_mul (a h m : ℝ) (v : ℝ≥0) {c : ℝ} (hc : 0 < c) :
    (quantizedGaussianMeasure a h m v).map (fun x ↦ c * x) =
      quantizedGaussianMeasure (c * a) (c * h) (c * m) (⟨c ^ 2, sq_nonneg c⟩ * v) := by
  rw [quantizedGaussianMeasure_def, quantizedGaussianMeasure_def,
    Measure.map_map (by fun_prop) (measurable_latticeFloor a h),
    show ((fun x ↦ c * x) ∘ latticeFloor a h) =
      latticeFloor (c * a) (c * h) ∘ (fun x ↦ c * x) from
      funext fun x ↦ (latticeFloor_const_mul a h x hc).symm,
    ← Measure.map_map (measurable_latticeFloor (c * a) (c * h)) (by fun_prop),
    gaussianReal_map_const_mul]
  congr 2

/-- For `0 < h`, `quantizedGaussianMeasure a h m v` has lattice span `h`. -/
theorem hasLatticeSpan_quantizedGaussianMeasure (a : ℝ) {h : ℝ} (hh : 0 < h)
    (m : ℝ) (v : ℝ≥0) :
    HasLatticeSpan (quantizedGaussianMeasure a h m v) h := by
  set L : Set ℝ := Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)
  refine ⟨hh, a, ?_⟩
  rw [quantizedGaussianMeasure_def,
    ae_map_iff (p := (· ∈ L)) (measurable_latticeFloor a h).aemeasurable
      (Set.countable_range _).measurableSet]
  exact ae_of_all _ fun x ↦ latticeFloor_mem_range a h x

end LatticeQuantization

/-! ### Section 2: Canonical discrete Gaussian relative entropy `D(Y)` -/

section DiscreteGaussianKL

private lemma klDiv_map_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) (by
    simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
      klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable)

private lemma exists_atom_of_ae_mem_countable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {S : Set ℝ} (hS : S.Countable) (hae : ∀ᵐ x ∂μ, x ∈ S) : ∃ x₀ ∈ S, μ {x₀} ≠ 0 := by
  by_contra! hall
  have hS0 : μ S = 0 := by
    rw [show S = ⋃ x ∈ S, ({x} : Set ℝ) by ext y; simp, measure_biUnion_null_iff hS]; exact hall
  exact one_ne_zero (measure_univ.symm.trans <| by
    rw [← Set.union_compl_self S]; exact measure_union_null hS0 (ae_iff.1 hae))

private lemma mem_range_of_ae_mem_of_singleton_ne_zero {μ : Measure ℝ} {S : Set ℝ} {x₀ : ℝ}
    (hae : ∀ᵐ x ∂μ, x ∈ S) (hx₀ : μ {x₀} ≠ 0) : x₀ ∈ S := by
  by_contra hnot
  exact hx₀ (measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hae))

/-- Canonical discrete Gaussian relative entropy `D(μ)` between a lattice law `μ` with maximal
span `h` and the moment-matched Gaussian quantized onto the lattice coset supporting `μ`
(Section 1, Eq. `eq:quantise`); equals `⊤` when `μ` has no maximal lattice span or no atoms. -/
noncomputable def discreteGaussianKLDiv (μ : Measure ℝ) : ℝ≥0∞ :=
  @dite _ ((∃ h, HasMaximalLatticeSpan μ h) ∧ (∃ x₀, μ {x₀} ≠ 0))
    (Classical.propDecidable _)
    (fun h_ex ↦ klDiv μ (quantizedGaussianMeasure h_ex.2.choose h_ex.1.choose
      (∫ x, x ∂μ) (Var[id; μ]).toNNReal))
    (fun _ ↦ ⊤)

/-- Definitional unfolding of `discreteGaussianKLDiv`. -/
theorem discreteGaussianKLDiv_def (μ : Measure ℝ) :
    discreteGaussianKLDiv μ =
      @dite _ ((∃ h, HasMaximalLatticeSpan μ h) ∧ (∃ x₀, μ {x₀} ≠ 0))
        (Classical.propDecidable _)
        (fun h_ex ↦ klDiv μ (quantizedGaussianMeasure h_ex.2.choose h_ex.1.choose
          (∫ x, x ∂μ) (Var[id; μ]).toNNReal))
        (fun _ ↦ ⊤) := by rfl

/-- When `μ` admits no maximal lattice span, `discreteGaussianKLDiv μ = ⊤`. -/
theorem discreteGaussianKLDiv_of_not_hasMaximalLatticeSpan {μ : Measure ℝ}
    (hnot : ¬ ∃ h, HasMaximalLatticeSpan μ h) :
    discreteGaussianKLDiv μ = ⊤ := by
  rw [discreteGaussianKLDiv_def, dite_eq_right (fun h ↦ hnot h.1)]

/-- Anchor- and span-independent evaluation of `discreteGaussianKLDiv`: for any lattice anchor `a`
with `μ`-a.e. support in `a + ℤ · h` where `h` is the maximal lattice span,
`discreteGaussianKLDiv μ` equals `klDiv μ (quantizedGaussianMeasure a h m v)`. -/
theorem discreteGaussianKLDiv_eq_klDiv {μ : Measure ℝ} [IsProbabilityMeasure μ] {a h : ℝ}
    (hm : HasMaximalLatticeSpan μ h)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    discreteGaussianKLDiv μ =
      klDiv μ (quantizedGaussianMeasure a h (∫ x, x ∂μ) (Var[id; μ]).toNNReal) := by
  obtain ⟨x₁, -, hx₁⟩ := exists_atom_of_ae_mem_countable (Set.countable_range _) hae
  have h_ex : (∃ h', HasMaximalLatticeSpan μ h') ∧ (∃ x₀, μ {x₀} ≠ 0) := ⟨⟨h, hm⟩, ⟨x₁, hx₁⟩⟩
  rw [discreteGaussianKLDiv_def, dite_eq_left h_ex]
  have hh_eq : h_ex.1.choose = h := HasMaximalLatticeSpan.unique h_ex.1.choose_spec hm
  obtain ⟨j, hj⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hae h_ex.2.choose_spec
  rw [hh_eq, ← hj, quantizedGaussianMeasure_shift_anchor a hm.pos.ne' j]

private lemma integral_id_map_affine {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h1 : Integrable id μ) (c d : ℝ) :
    ∫ y, y ∂(μ.map fun x ↦ c * x + d) = c * (∫ x, x ∂μ) + d := by
  rw [integral_map (by fun_prop) (f := fun y : ℝ ↦ y) aestronglyMeasurable_id,
    integral_add ((show Integrable (fun x : ℝ ↦ x) μ from h1).const_mul c) (integrable_const d),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma variance_id_map_affine (μ : Measure ℝ) [IsProbabilityMeasure μ] (c d : ℝ) :
    Var[id; μ.map fun x ↦ c * x + d] = c ^ 2 * Var[id; μ] :=
  (variance_id_map (by fun_prop)).trans
    ((variance_add_const (μ := μ) (X := fun x : ℝ ↦ c * x)
      (aestronglyMeasurable_id.const_mul c) d).trans (variance_const_mul c id μ))

/-- Translation invariance of discrete Gaussian relative entropy: `D(Y + c) = D(Y)` (L1243). -/
theorem discreteGaussianKLDiv_map_add_const {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
    (hm : HasMaximalLatticeSpan μ h) (h2 : MemLp id 2 μ) (c : ℝ) :
    discreteGaussianKLDiv (μ.map fun x ↦ x + c) = discreteGaussianKLDiv μ := by
  obtain ⟨-, a, hae⟩ := hm.hasLatticeSpan
  have hm_shift : HasMaximalLatticeSpan (μ.map fun x ↦ x + c) h := by
    simpa only [one_mul, abs_one] using
      (hasMaximalLatticeSpan_map_affine_iff (μ := μ) (h := h) one_ne_zero c).2 hm
  set Lc : Set ℝ := Set.range (fun k : ℤ ↦ (a + c) + (k : ℝ) * h)
  have hae_shift : ∀ᵐ y ∂(μ.map fun x ↦ x + c), y ∈ Lc := by
    rw [ae_map_iff (p := (· ∈ Lc)) (by fun_prop) (Set.countable_range _).measurableSet]
    filter_upwards [hae] with x ⟨k, hk⟩; exact ⟨k, by rw [← hk]; ring⟩
  have hmean : ∫ y, y ∂(μ.map fun x ↦ x + c) = (∫ x, x ∂μ) + c := by
    simpa using integral_id_map_affine (h2.integrable one_le_two) 1 c
  have hvar : Var[id; μ.map fun x ↦ x + c] = Var[id; μ] := by
    simpa using variance_id_map_affine μ 1 c
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight c
  rw [discreteGaussianKLDiv_eq_klDiv hm_shift hae_shift, discreteGaussianKLDiv_eq_klDiv hm hae,
    hmean, hvar, ← quantizedGaussianMeasure_map_add_const]
  exact klDiv_map_equiv e

/-- Positive scaling invariance of discrete Gaussian relative entropy:
`D(c Y) = D(Y)` for `c > 0`. -/
theorem discreteGaussianKLDiv_map_const_mul {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
    (hm : HasMaximalLatticeSpan μ h) (h2 : MemLp id 2 μ) {c : ℝ} (hc : 0 < c) :
    discreteGaussianKLDiv (μ.map fun x ↦ c * x) = discreteGaussianKLDiv μ := by
  obtain ⟨-, a, hae⟩ := hm.hasLatticeSpan
  have hm_scale : HasMaximalLatticeSpan (μ.map fun x ↦ c * x) (c * h) := by
    simpa only [add_zero, abs_of_pos hc] using
      (hasMaximalLatticeSpan_map_affine_iff (μ := μ) (h := h) hc.ne' 0).2 hm
  set Lc : Set ℝ := Set.range (fun k : ℤ ↦ (c * a) + (k : ℝ) * (c * h))
  have hae_scale : ∀ᵐ y ∂(μ.map fun x ↦ c * x), y ∈ Lc := by
    rw [ae_map_iff (p := (· ∈ Lc)) (by fun_prop) (Set.countable_range _).measurableSet]
    filter_upwards [hae] with x ⟨k, hk⟩; exact ⟨k, by rw [← hk]; ring⟩
  have hmean : ∫ y, y ∂(μ.map fun x ↦ c * x) = c * (∫ x, x ∂μ) := by
    simpa using integral_id_map_affine (h2.integrable one_le_two) c 0
  have hvar : Var[id; μ.map fun x ↦ c * x] = c ^ 2 * Var[id; μ] := by
    simpa using variance_id_map_affine μ c 0
  have hv_nn : (c ^ 2 * Var[id; μ]).toNNReal = ⟨c ^ 2, sq_nonneg c⟩ * (Var[id; μ]).toNNReal := by
    rw [Real.toNNReal_mul (sq_nonneg c)]
    congr 1
    ext
    exact Real.coe_toNNReal (c ^ 2) (sq_nonneg c)
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.mulLeft₀ c hc.ne'
  rw [discreteGaussianKLDiv_eq_klDiv hm_scale hae_scale, discreteGaussianKLDiv_eq_klDiv hm hae,
    hmean, hvar, hv_nn, ← quantizedGaussianMeasure_map_const_mul _ _ _ _ hc]
  exact klDiv_map_equiv e

end DiscreteGaussianKL

/-! ### Section 3: Single-measure solidarity, Theorem `discreteDH`, and Eq. `entropyupperbound` -/

section Solidarity

private lemma measurable_of_support_subset_countable {S : Set ℝ} (hS : S.Countable)
    {f : ℝ → ℝ} (hf : ∀ x ∉ S, f x = 0) : Measurable f := by
  intro E _
  by_cases h0 : (0 : ℝ) ∈ E
  · have heq : f ⁻¹' E = Sᶜ ∪ (f ⁻¹' E ∩ S) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx, hf, h0]
    rw [heq]; exact hS.measurableSet.compl.union (hS.mono Set.inter_subset_right).measurableSet
  · exact (hS.mono fun x hx ↦ by_contra fun hnot ↦ h0 (hf x hnot ▸ hx)).measurableSet

private lemma exists_intervalIntegral_eq_mul_of_continuous {f : ℝ → ℝ} (hf : Continuous f)
    {u w : ℝ} (huw : u < w) :
    ∃ y ∈ Set.Ioo u w, (∫ t in u..w, f t) = (w - u) * f y := by
  let F : ℝ → ℝ := fun t ↦ ∫ x in u..t, f x
  have hderiv : ∀ t, HasDerivAt F (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable u t)
      (hf.stronglyMeasurableAtFilter volume (𝓝 t)) hf.continuousAt
  obtain ⟨y, hy, hy_eq⟩ := exists_hasDerivAt_eq_slope F f huw
    (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt) fun t _ ↦ hderiv t
  refine ⟨y, hy, ?_⟩
  have hFu : F u = 0 := intervalIntegral.integral_same
  rw [hFu, sub_zero, eq_div_iff (sub_pos.2 huw).ne'] at hy_eq
  linarith

private lemma integral_abs_le_sqrt_integral_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) :
    ∫ z, |z| ∂μ ≤ Real.sqrt (∫ z, z ^ 2 ∂μ) := by
  set I₁ : ℝ := ∫ z, |z| ∂μ
  set I₂ : ℝ := ∫ z, z ^ 2 ∂μ
  have h1_int : Integrable (fun z : ℝ ↦ |z|) μ := (h2.integrable one_le_two).abs
  have h2_int : Integrable (fun z : ℝ ↦ z ^ 2) μ := h2.integrable_sq
  have h1_c : Integrable (fun z : ℝ ↦ (2 * I₁) * |z|) μ := h1_int.const_mul (2 * I₁)
  have hsub : Integrable (fun z : ℝ ↦ z ^ 2 - (2 * I₁) * |z|) μ := h2_int.sub h1_c
  have hnn : 0 ≤ ∫ z, (|z| - I₁) ^ 2 ∂μ := integral_nonneg fun z ↦ sq_nonneg _
  have hexpand : (fun z : ℝ ↦ (|z| - I₁) ^ 2) =
      fun z : ℝ ↦ z ^ 2 - (2 * I₁) * |z| + I₁ ^ 2 := funext fun z ↦ by rw [sub_sq, sq_abs]; ring
  rw [hexpand, integral_add hsub (integrable_const _), integral_sub h2_int h1_c,
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn
  have hsq : I₁ ^ 2 ≤ I₂ := by linarith
  calc I₁ = Real.sqrt (I₁ ^ 2) := (Real.sqrt_sq (integral_nonneg fun _ ↦ abs_nonneg _)).symm
    _ ≤ Real.sqrt I₂ := Real.sqrt_le_sqrt hsq

private lemma mean_zero_solidarity_aux {μ : Measure ℝ} [IsProbabilityMeasure μ] {δ : ℝ}
    (hm : HasMaximalLatticeSpan μ δ) (h2 : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) :
    discreteGaussianKLDiv μ ≠ ⊤ ∧
      |(discreteGaussianKLDiv μ).toReal -
          (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) -
            ((shannonEntropy μ).toReal + Real.log δ))| ≤
        (δ / Real.sqrt Var[id; μ]) * (1 + δ / (2 * Real.sqrt Var[id; μ])) := by
  classical
  obtain ⟨hδ, a, hae⟩ := hm.hasLatticeSpan
  have hσ2_pos : 0 < Var[id; μ] := hm.variance_pos h2
  set σ2 : ℝ := Var[id; μ]
  set σ : ℝ := Real.sqrt σ2
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hσ2_pos
  have hσ_sq : σ ^ 2 = σ2 := Real.sq_sqrt hσ2_pos.le
  set v : ℝ≥0 := σ2.toNNReal
  have hv_ne : v ≠ 0 := (Real.toNNReal_pos.2 hσ2_pos).ne'
  have hv_coe : (v : ℝ) = σ2 := Real.coe_toNNReal σ2 hσ2_pos.le
  set x : ℤ → ℝ := fun k ↦ a + (k : ℝ) * δ
  have hx_inj : Function.Injective x := fun _ _ heq ↦
    Int.cast_injective (mul_right_cancel₀ hδ.ne' (add_left_cancel heq))
  set q : Measure ℝ := quantizedGaussianMeasure a δ 0 v
  have hD_eq : discreteGaussianKLDiv μ = klDiv μ q := by
    rw [discreteGaussianKLDiv_eq_klDiv hm hae, hmean]
  have hq_pos (k : ℤ) : 0 < q {x k} := quantizedGaussianMeasure_singleton_pos a hδ 0 hv_ne k
  have hac : μ ≪ q := Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ by
    have hsub : s ⊆ (Set.range x)ᶜ := by
      rintro z hzs ⟨k, rfl⟩
      exact (hq_pos k).ne' (measure_mono_null (Set.singleton_subset_iff.2 hzs) hqs)
    exact measure_mono_null hsub (ae_iff.1 hae)
  have hdecomp : μ = Measure.sum (fun k : ℤ ↦ μ {x k} • Measure.dirac (x k)) :=
    measure_eq_sum_dirac_of_ae_mem_range_lattice hδ.ne' hae
  have hmvt (k : ℤ) : ∃ y ∈ Set.Ioo (x k) (a + ((k : ℝ) + 1) * δ),
      (∫ t in (x k)..(a + ((k : ℝ) + 1) * δ), gaussianPDFReal 0 v t) =
        δ * gaussianPDFReal 0 v y := by
    obtain ⟨y, hy, hy_eq⟩ := exists_intervalIntegral_eq_mul_of_continuous
      (continuous_gaussianPDFReal_aux 0 v) (by dsimp [x]; linarith : x k < a + ((k : ℝ) + 1) * δ)
    exact ⟨y, hy, by rw [hy_eq, show a + ((k : ℝ) + 1) * δ - x k = δ by dsimp [x]; ring]⟩
  choose y hy_mem hy_eq using hmvt
  have hq_real (k : ℤ) : q.real {x k} = δ * gaussianPDFReal 0 v (y k) := by
    rw [measureReal_def, quantizedGaussianMeasure_singleton_eq_intervalIntegral a hδ 0 hv_ne k,
      hy_eq k, ENNReal.toReal_ofReal (mul_nonneg hδ.le (gaussianPDFReal_nonneg 0 v (y k)))]
  have hlog_q (k : ℤ) : Real.log (q.real {x k}) =
      Real.log δ - 2⁻¹ * Real.log (2 * Real.pi * σ2) - (y k) ^ 2 / (2 * σ2) := by
    rw [hq_real k, gaussianPDFReal_def]; dsimp only
    rw [sub_zero, hv_coe, Real.log_mul hδ.ne' (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv,
      Real.log_sqrt (by positivity), Real.log_exp]; ring
  let g : ℝ → ℝ := fun z ↦ if z ∈ Set.range x ∧ μ {z} ≠ 0 then -Real.log (μ.real {z}) else 0
  have hg_meas : Measurable g :=
    measurable_of_support_subset_countable (Set.countable_range x) fun z hz ↦ by
      simp only [g, hz, false_and, ↓reduceIte]
  have hg_nn (z : ℝ) : 0 ≤ g z := by
    dsimp only [g]; split_ifs with hcond
    · rw [neg_nonneg]
      exact Real.log_nonpos (ENNReal.toReal_pos hcond.2 (measure_ne_top μ _)).le (by simp)
    · exact le_rfl
  have hg_lint : ∫⁻ z, ENNReal.ofReal (g z) ∂μ = shannonEntropy μ := by
    conv_lhs => rw [hdecomp]
    rw [lintegral_sum_measure]
    have hterm (k : ℤ) :
        (∫⁻ z, ENNReal.ofReal (g z) ∂(μ {x k} • Measure.dirac (x k))) =
          ENNReal.ofReal (Real.negMulLog (μ.real {x k})) := by
      rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
      by_cases hk0 : μ {x k} = 0
      · simp [hk0, measureReal_def]
      · have hpos : 0 < μ.real {x k} := ENNReal.toReal_pos hk0 (measure_ne_top μ _)
        have hgxk : g (x k) = -Real.log (μ.real {x k}) := by simp [g, hk0]
        rw [hgxk, ← ENNReal.ofReal_toReal (measure_ne_top μ {x k}), ← measureReal_def,
          ← ENNReal.ofReal_mul hpos.le, Real.negMulLog_def]
        congr 1; ring
    simp_rw [hterm, shannonEntropy_def]
    have hsupp : Function.support (fun z : ℝ ↦ ENNReal.ofReal (Real.negMulLog (μ.real {z}))) ⊆
        Set.range x := fun z hz ↦ by
      by_contra hnot
      have hz0 : μ {z} = 0 := measure_mono_null (Set.singleton_subset_iff.2 hnot) (ae_iff.1 hae)
      exact hz (by simp [measureReal_def, hz0])
    exact hx_inj.tsum_eq hsupp
  have hg_int : Integrable g μ :=
    (lintegral_ofReal_ne_top_iff_integrable hg_meas.aestronglyMeasurable
      (ae_of_all _ hg_nn)).1
      (hg_lint ▸ shannonEntropy_ne_top_of_hasLatticeSpan_of_memLp_two hm.hasLatticeSpan h2)
  have hg_integral : ∫ z, g z ∂μ = (shannonEntropy μ).toReal := by
    rw [← ENNReal.toReal_ofReal (integral_nonneg hg_nn),
      ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hg_lint]
  let Y : ℝ → ℝ := fun z ↦ if h : ∃ k : ℤ, x k = z then y h.choose else 0
  have hY_meas : Measurable Y :=
    measurable_of_support_subset_countable (Set.countable_range x) fun z hz ↦ by
      have hnot : ¬ ∃ k : ℤ, x k = z := hz
      simp only [Y, dite_eq_right hnot]
  have hY_at (k : ℤ) : Y (x k) = y k := by
    have hex : ∃ j : ℤ, x j = x k := ⟨k, rfl⟩
    simp only [Y, dite_eq_left hex]; rw [hx_inj hex.choose_spec]
  have hae_atom : ∀ᵐ z ∂μ, z ∈ Set.range x ∧ μ {z} ≠ 0 := by
    have hnull_zero : μ {z ∈ Set.range x | μ {z} = 0} = 0 := by
      have hcnt : ({z ∈ Set.range x | μ {z} = 0} : Set ℝ).Countable :=
        (Set.countable_range x).mono fun _ hz ↦ hz.1
      rw [show {z ∈ Set.range x | μ {z} = 0} = ⋃ z ∈ {z ∈ Set.range x | μ {z} = 0}, ({z} : Set ℝ)
        by ext z; simp, measure_biUnion_null_iff hcnt]
      exact fun _ hz ↦ hz.2
    filter_upwards [hae, ae_iff.2 (by simpa using hnull_zero :
      μ {z | ¬ (z ∈ Set.range x → μ {z} ≠ 0)} = 0)] with z hz hnz
    exact ⟨hz, hnz hz⟩
  let err : ℝ → ℝ := fun z ↦ ((Y z) ^ 2 - z ^ 2) / (2 * σ2)
  have herr_meas : Measurable err :=
    ((hY_meas.pow_const 2).sub (measurable_id.pow_const 2)).div_const _
  have herr_bound : ∀ᵐ z ∂μ, |err z| ≤ (2 * δ * |z| + δ ^ 2) / (2 * σ2) := by
    filter_upwards [hae] with z ⟨k, hk⟩
    subst hk; dsimp only [err]
    rw [hY_at k, abs_div, abs_of_pos (by positivity : 0 < 2 * σ2)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    set d : ℝ := y k - x k
    have hd0 : 0 ≤ d := sub_nonneg.2 (hy_mem k).1.le
    have hdδ : d ≤ δ := by have hhi := (hy_mem k).2.le; dsimp only [d, x] at hhi ⊢; linarith
    calc |y k ^ 2 - x k ^ 2|
        = |2 * d * x k + d ^ 2| := by congr 1; dsimp [d]; ring
      _ ≤ |2 * d * x k| + |d ^ 2| := abs_add_le _ _
      _ = 2 * d * |x k| + d ^ 2 := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * d), abs_of_nonneg (sq_nonneg d)]
      _ ≤ 2 * δ * |x k| + δ ^ 2 := by nlinarith [abs_nonneg (x k)]
  have habs_int : Integrable (fun z : ℝ ↦ 2 * δ * |z|) μ :=
    (show Integrable (fun z : ℝ ↦ |z|) μ from (h2.integrable one_le_two).abs).const_mul (2 * δ)
  have hdom_int : Integrable (fun z : ℝ ↦ (2 * δ * |z| + δ ^ 2) / (2 * σ2)) μ :=
    (habs_int.add (integrable_const (δ ^ 2))).div_const (2 * σ2)
  have herr_int : Integrable err μ :=
    hdom_int.mono' herr_meas.aestronglyMeasurable
      (herr_bound.mono fun z hz ↦ by simpa only [Real.norm_eq_abs] using hz)
  set c₀ : ℝ := -Real.log δ + 2⁻¹ * Real.log (2 * Real.pi * σ2)
  have hllr_ae : llr μ q =ᵐ[μ] fun z ↦ -g z + c₀ + z ^ 2 / (2 * σ2) + err z := by
    filter_upwards [hae_atom] with z ⟨⟨k, hk⟩, hk_ne⟩
    subst hk
    rw [Measure.llr_eq_log_real_div_real_singleton μ q (x k) (hq_pos k).ne' (measure_ne_top q _)]
    have hp_pos : 0 < μ.real {x k} := ENNReal.toReal_pos hk_ne (measure_ne_top μ _)
    have hq_rpos : 0 < q.real {x k} := ENNReal.toReal_pos (hq_pos k).ne' (measure_ne_top q _)
    have hgxk : g (x k) = -Real.log (μ.real {x k}) := by simp [g, hk_ne]
    rw [Real.log_div hp_pos.ne' hq_rpos.ne', hlog_q k, hgxk]
    dsimp only [c₀, err]; rw [hY_at k]; ring
  have hsq_int : Integrable (fun z : ℝ ↦ z ^ 2 / (2 * σ2)) μ := h2.integrable_sq.div_const (2 * σ2)
  have hg_neg : Integrable (fun z : ℝ ↦ -g z) μ := hg_int.neg
  have h1_int : Integrable (fun z : ℝ ↦ -g z + c₀) μ := hg_neg.add (integrable_const c₀)
  have h12_int : Integrable (fun z : ℝ ↦ -g z + c₀ + z ^ 2 / (2 * σ2)) μ := h1_int.add hsq_int
  have hllr_int : Integrable (llr μ q) μ := (h12_int.add herr_int).congr hllr_ae.symm
  refine ⟨hD_eq ▸ klDiv_ne_top hac hllr_int, ?_⟩
  have hsq_integral : ∫ z, z ^ 2 ∂μ = σ2 := by
    simpa only [id_eq, hmean, sub_zero] using (variance_eq_integral h2.aemeasurable).symm
  have hD_toReal : (discreteGaussianKLDiv μ).toReal =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ2) - ((shannonEntropy μ).toReal + Real.log δ) +
        ∫ z, err z ∂μ := by
    rw [hD_eq, toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr_ae,
      integral_add h12_int herr_int, integral_add h1_int hsq_int,
      integral_add hg_neg (integrable_const c₀), integral_neg, hg_integral,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_div, hsq_integral,
      show σ2 / (2 * σ2) = 2⁻¹ by field_simp [hσ2_pos.ne']]
    have hlog_e : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ2) =
        2⁻¹ * Real.log (2 * Real.pi * σ2) + 2⁻¹ := by
      rw [show 2 * Real.pi * Real.exp 1 * σ2 = (2 * Real.pi * σ2) * Real.exp 1 by ring,
        Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
    dsimp only [c₀]; linarith
  have hdiff : (discreteGaussianKLDiv μ).toReal -
      (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ2) -
        ((shannonEntropy μ).toReal + Real.log δ)) = ∫ z, err z ∂μ := by linarith
  rw [hdiff]
  have hcs : ∫ z, |z| ∂μ ≤ σ := by
    simpa only [σ, hsq_integral] using integral_abs_le_sqrt_integral_sq h2
  calc |∫ z, err z ∂μ|
      ≤ ∫ z, |err z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (2 * δ * |z| + δ ^ 2) / (2 * σ2) ∂μ :=
        integral_mono_ae herr_int.abs hdom_int herr_bound
    _ = (2 * δ * (∫ z, |z| ∂μ) + δ ^ 2) / (2 * σ2) := by
        rw [integral_div, integral_add habs_int (integrable_const _), integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, one_mul]
    _ ≤ (2 * δ * σ + δ ^ 2) / (2 * σ2) :=
        div_le_div_of_nonneg_right (by nlinarith [hδ]) (by positivity)
    _ = (δ / σ) * (1 + δ / (2 * σ)) := by rw [← hσ_sq]; field_simp [hσ_pos.ne']

/-- Finiteness of `discreteGaussianKLDiv μ` for any square-integrable probability law with a
maximal lattice span. -/
theorem discreteGaussianKLDiv_ne_top {μ : Measure ℝ} [IsProbabilityMeasure μ] {h : ℝ}
    (hm : HasMaximalLatticeSpan μ h) (h2 : MemLp id 2 μ) :
    discreteGaussianKLDiv μ ≠ ⊤ := by
  set m : ℝ := ∫ x, x ∂μ
  set μ₀ : Measure ℝ := μ.map fun x ↦ x + (-m)
  have hm₀ : HasMaximalLatticeSpan μ₀ h := by
    simpa only [one_mul, abs_one] using
      (hasMaximalLatticeSpan_map_affine_iff (μ := μ) (h := h) one_ne_zero (-m)).2 hm
  have h2₀ : MemLp id 2 μ₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 (h2.add (memLp_const (-m)))
  have hmean₀ : ∫ x, x ∂μ₀ = 0 := by
    simpa [m] using integral_id_map_affine (h2.integrable one_le_two) 1 (-m)
  rw [← discreteGaussianKLDiv_map_add_const hm h2 (-m)]
  exact (mean_zero_solidarity_aux hm₀ h2₀ hmean₀).1

/-- **Single-measure solidarity bound**: for any square-integrable probability law `μ` with maximal
lattice span `δ`, the quantized-Gaussian relative entropy `D(μ)` matches the entropy deficit
`2⁻¹ log(2πe Var(μ)) - (H(μ) + log δ)` up to `(δ / σ) (1 + δ / (2σ))`. -/
theorem abs_toReal_discreteGaussianKLDiv_sub_entropy_deficit_le {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {δ : ℝ} (hm : HasMaximalLatticeSpan μ δ) (h2 : MemLp id 2 μ) :
    |(discreteGaussianKLDiv μ).toReal -
        (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[id; μ]) -
          ((shannonEntropy μ).toReal + Real.log δ))| ≤
      (δ / Real.sqrt Var[id; μ]) * (1 + δ / (2 * Real.sqrt Var[id; μ])) := by
  set m : ℝ := ∫ x, x ∂μ
  set μ₀ : Measure ℝ := μ.map fun x ↦ x + (-m)
  have hm₀ : HasMaximalLatticeSpan μ₀ δ := by
    simpa only [one_mul, abs_one] using
      (hasMaximalLatticeSpan_map_affine_iff (μ := μ) (h := δ) one_ne_zero (-m)).2 hm
  have h2₀ : MemLp id 2 μ₀ :=
    (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).2 (h2.add (memLp_const (-m)))
  have hmean₀ : ∫ x, x ∂μ₀ = 0 := by
    simpa [m] using integral_id_map_affine (h2.integrable one_le_two) 1 (-m)
  have hvar₀ : Var[id; μ₀] = Var[id; μ] := by simpa using variance_id_map_affine μ 1 (-m)
  have hH₀ : shannonEntropy μ₀ = shannonEntropy μ := by
    simpa using shannonEntropy_map_affine μ one_ne_zero (-m)
  have hD₀ : discreteGaussianKLDiv μ₀ = discreteGaussianKLDiv μ :=
    discreteGaussianKLDiv_map_add_const hm h2 (-m)
  simpa only [hvar₀, hH₀, hD₀] using (mean_zero_solidarity_aux hm₀ h2₀ hmean₀).2

private lemma iid_standardized_sum_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    let S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, X i ω
    let Shat : Ω → ℝ := fun ω ↦ (Real.sqrt n)⁻¹ * S ω
    IsProbabilityMeasure (P.map Shat) ∧
      MemLp id 2 (P.map Shat) ∧
      HasMaximalLatticeSpan (P.map Shat) (h / Real.sqrt n) ∧
      ∫ x, x ∂(P.map Shat) = Real.sqrt n * ∫ ω, X 0 ω ∂P ∧
      Var[id; P.map Shat] = Var[X 0; P] ∧
      shannonEntropy (P.map Shat) = shannonEntropyRV S P ∧
      0 < Var[X 0; P] := by
  intro S Shat
  have hX_aem : ∀ i, AEMeasurable (X i) P := fun i ↦ (hident i).aemeasurable_fst
  have h2_map0 : MemLp id 2 (P.map (X 0)) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hX_aem 0)).2 h2
  have hX_memLp : ∀ i, MemLp (X i) 2 P := fun i ↦
    (memLp_map_measure_iff aestronglyMeasurable_id (hX_aem i)).1
      ((hident i).map_eq.symm ▸ h2_map0)
  have hS_aem : AEMeasurable S P := Finset.aemeasurable_fun_sum _ fun i _ ↦ hX_aem i
  have hS_memLp_all : ∀ m : ℕ, MemLp (∑ i ∈ Finset.range m, X i) 2 P := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; exact ih.add (hX_memLp k)
  have hS_eq : S = ∑ i ∈ Finset.range n, X i := funext fun ω ↦ (Finset.sum_apply ω _ X).symm
  have hS_memLp : MemLp S 2 P := hS_eq ▸ hS_memLp_all n
  have hShat_aem : AEMeasurable Shat P := hS_aem.const_mul _
  have hShat_memLp : MemLp Shat 2 P := hS_memLp.const_mul _
  have hprob_Shat : IsProbabilityMeasure (P.map Shat) := isProb_map hShat_aem
  have hmap_Shat : P.map Shat = (P.map S).map (fun x ↦ (Real.sqrt n)⁻¹ * x) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul _).aemeasurable hS_aem).symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hinv_pos : 0 < (Real.sqrt n)⁻¹ := inv_pos.2 hsqrt_pos
  have hm_S : HasMaximalLatticeSpan (P.map S) h := hm.map_sum_range_iid hindep hident hn
  have hm_Shat : HasMaximalLatticeSpan (P.map Shat) (h / Real.sqrt n) := by
    rw [hmap_Shat, div_eq_inv_mul]
    simpa only [add_zero, abs_of_pos hinv_pos] using
      (hasMaximalLatticeSpan_map_affine_iff (μ := P.map S) (h := h) hinv_pos.ne' 0).2 hm_S
  have hS_var : Var[S; P] = (n : ℝ) * Var[X 0; P] := by
    rw [hS_eq, IndepFun.variance_sum (fun i _ ↦ hX_memLp i)
      (fun i _ j _ hij ↦ hindep.indepFun hij),
      Finset.sum_congr rfl fun i _ ↦ (hident i).variance_eq, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hvar_Shat : Var[id; P.map Shat] = Var[X 0; P] := by
    rw [variance_id_map hShat_aem, variance_const_mul, hS_var, inv_pow,
      Real.sq_sqrt hn_pos.le, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hS_int : ∫ ω, S ω ∂P = (n : ℝ) * ∫ ω, X 0 ω ∂P := by
    suffices ∀ m : ℕ, ∫ ω, (∑ i ∈ Finset.range m, X i) ω ∂P = (m : ℝ) * ∫ ω, X 0 ω ∂P by
      simpa only [hS_eq] using this n
    intro m; induction m with
    | zero => simp
    | succ k ih =>
      have hadd : (fun ω ↦ (∑ i ∈ Finset.range (k + 1), X i) ω) =
          fun ω ↦ (∑ i ∈ Finset.range k, X i) ω + X k ω :=
        funext fun ω ↦ by simp [Finset.sum_range_succ]
      rw [hadd, integral_add ((hS_memLp_all k).integrable one_le_two)
        ((hX_memLp k).integrable one_le_two), ih, (hident k).integral_eq]
      push_cast; ring
  have hmean_Shat : ∫ x, x ∂(P.map Shat) = Real.sqrt n * ∫ ω, X 0 ω ∂P := by
    rw [integral_map hShat_aem (f := fun x : ℝ ↦ x) aestronglyMeasurable_id]
    dsimp only [Shat]
    rw [integral_const_mul, hS_int, ← mul_assoc, show (Real.sqrt n)⁻¹ * (n : ℝ) = Real.sqrt n by
      rw [inv_mul_eq_iff_eq_mul₀ hsqrt_pos.ne', Real.mul_self_sqrt hn_pos.le]]
  have hH_Shat : shannonEntropy (P.map Shat) = shannonEntropyRV S P := by
    rw [hmap_Shat, shannonEntropyRV_def]
    simpa only [add_zero] using shannonEntropy_map_affine (P.map S) hinv_pos.ne' 0
  have hvar0_pos : 0 < Var[X 0; P] := by
    have _ : IsProbabilityMeasure (P.map (X 0)) := isProb_map (hX_aem 0)
    have hvp := hm.variance_pos h2_map0
    rwa [variance_id_map (hX_aem 0)] at hvp
  exact ⟨hprob_Shat, (memLp_map_measure_iff aestronglyMeasurable_id hShat_aem).2 hShat_memLp,
    hm_Shat, hmean_Shat, hvar_Shat, hH_Shat, hvar0_pos⟩

/-- **Theorem `discreteDH` (finite-`n` solidarity bound)** (L1498–1515): for i.i.d.
square-integrable lattice random variables `X` with maximal span `h` and all `n ≥ 1`, the
difference between `D(\hat{S}_n)` and the entropy deficit
`2⁻¹ log(2πe σ²) - (H(S_n) - log(√n / h))` is at most `(h / (σ √n)) (1 + h / (2 σ √n))`. -/
theorem discreteDH_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    |(discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal -
        (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]) -
          ((shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
            Real.log (Real.sqrt n / h)))| ≤
      (h / (Real.sqrt Var[X 0; P] * Real.sqrt n)) *
        (1 + h / (2 * Real.sqrt Var[X 0; P] * Real.sqrt n)) := by
  obtain ⟨hprob, h2_Shat, hm_Shat, -, hvar_Shat, hH_Shat, hvar0_pos⟩ :=
    iid_standardized_sum_props hindep hident h2 hm hn
  have hbound := abs_toReal_discreteGaussianKLDiv_sub_entropy_deficit_le hm_Shat h2_Shat
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hσ_pos : 0 < Real.sqrt Var[X 0; P] := Real.sqrt_pos.2 hvar0_pos
  have hlog : Real.log (h / Real.sqrt n) = -Real.log (Real.sqrt n / h) := by
    rw [Real.log_div hm.pos.ne' hsqrt_pos.ne', Real.log_div hsqrt_pos.ne' hm.pos.ne']; ring
  rw [hvar_Shat, hH_Shat, hlog, ← sub_eq_add_neg] at hbound
  refine hbound.trans_eq ?_
  field_simp [hσ_pos.ne', hsqrt_pos.ne']

/-- **Theorem `discreteDH` (asymptotic `O(1/√n)` form)** (L1498–1511): for i.i.d.
square-integrable lattice random variables `X` with maximal span `h`,
`D(\hat{S}_n) - (2⁻¹ log(2πe σ²) - (H(S_n) - log(√n / h))) = O(1 / √n)`. -/
theorem discreteDH_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h) :
    (fun n : ℕ ↦
      (discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal -
      (2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]) -
        ((shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
          Real.log (Real.sqrt n / h)))) =O[atTop] fun n : ℕ ↦ (Real.sqrt n)⁻¹ := by
  have hvar0_pos : 0 < Var[X 0; P] :=
    (iid_standardized_sum_props hindep hident h2 hm le_rfl).2.2.2.2.2.2
  set σ : ℝ := Real.sqrt Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hvar0_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨(h / σ) * (1 + h / (2 * σ)), eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have h1_le : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one h1_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hsqrt_pos.le)]
  refine (discreteDH_bound hindep hident h2 hm hn).trans ?_
  have hdiv_le : h / (2 * σ * Real.sqrt n) ≤ h / (2 * σ) :=
    div_le_div_of_nonneg_left hm.pos.le (by positivity) (by nlinarith)
  have hhs_nn : 0 ≤ h / σ := div_nonneg hm.pos.le hσ_pos.le
  calc (h / (σ * Real.sqrt n)) * (1 + h / (2 * σ * Real.sqrt n))
      = ((h / σ) * (1 + h / (2 * σ * Real.sqrt n))) * (Real.sqrt n)⁻¹ := by
        field_simp [hσ_pos.ne', hsqrt_pos.ne']
    _ ≤ ((h / σ) * (1 + h / (2 * σ))) * (Real.sqrt n)⁻¹ := by gcongr

/-- **Equation `entropyupperbound`** (L1583–1589): discrete Gaussian maximum-entropy upper bound
deduced from `discreteDH_bound` and nonnegativity of relative entropy. -/
theorem entropyupperbound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n / h) ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]) +
        (h / (Real.sqrt Var[X 0; P] * Real.sqrt n)) *
          (1 + h / (2 * Real.sqrt Var[X 0; P] * Real.sqrt n)) := by
  have hbd := (abs_le.1 (discreteDH_bound hindep hident h2 hm hn)).2
  have hnn : 0 ≤ (discreteGaussianKLDiv
      (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal :=
    ENNReal.toReal_nonneg
  linarith

end Solidarity

/-! ### Section 4: Uniform dithering (`eq:uniform`, `entropyupperboundbyuni`, etc.) -/

section UniformDither

/-- **Equation `eq:uniform`** (L1597–1601): the rescaled discrete entropy `H(S_n) - log(√n / h)`
equals the differential entropy of `\hat{S}_n` convolved with `Uniform(-h/(2√n), h/(2√n))`. -/
theorem shannonEntropyRV_sum_sub_log_eq_diffEntropy_dither {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n / h) =
      (diffEntropy ((P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
        uniformCenteredMeasure (h / Real.sqrt n))).toReal := by
  obtain ⟨hprob, h2_Shat, hm_Shat, -, -, hH_Shat, -⟩ :=
    iid_standardized_sum_props hindep hident h2 hm hn
  have hsqrt_pos : 0 < Real.sqrt n :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega)))
  rw [toReal_diffEntropy_conv_uniformCenteredMeasure hm_Shat.hasLatticeSpan h2_Shat, hH_Shat,
    Real.log_div hm.pos.ne' hsqrt_pos.ne', Real.log_div hsqrt_pos.ne' hm.pos.ne']
  ring

/-- **Proposition `entropyupperboundbyuni`** (L1607–1616): sharper Massey–Bobkov–Rioul upper bound
`H(S_n) - log(√n / h) ≤ 2⁻¹ log(2πe (σ² + h² / (12n)))` via uniform dithering. -/
theorem entropyupperboundbyuni {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    (shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
        Real.log (Real.sqrt n / h) ≤
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)))) := by
  obtain ⟨hprob, h2_Shat, hm_Shat, -, hvar_Shat, hH_Shat, -⟩ :=
    iid_standardized_sum_props hindep hident h2 hm hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have hle := toReal_shannonEntropy_add_log_le hm_Shat.hasLatticeSpan h2_Shat
  rw [hH_Shat, hvar_Shat, Real.log_div hm.pos.ne' hsqrt_pos.ne',
    div_pow, Real.sq_sqrt hn_pos.le, div_div, mul_comm (n : ℝ) 12] at hle
  rw [Real.log_div hsqrt_pos.ne' hm.pos.ne']
  linarith

private lemma dithered_gaussianKLDiv_props {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    let Shat : Ω → ℝ := fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω
    let ν : Measure ℝ := (P.map Shat) ∗ uniformCenteredMeasure (h / Real.sqrt n)
    IsProbabilityMeasure ν ∧
      MemLp id 2 ν ∧
      ∫ z, z ∂ν = Real.sqrt n * ∫ ω, X 0 ω ∂P ∧
      Var[id; ν] = Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)) ∧
      gaussianKLDiv ν ≠ ⊤ := by
  intro Shat ν
  obtain ⟨hprob, h2_Shat, hm_Shat, hmean_Shat, hvar_Shat, -, -⟩ :=
    iid_standardized_sum_props hindep hident h2 hm hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  have hδ_pos : 0 < h / Real.sqrt n := div_pos hm.pos (Real.sqrt_pos.2 hn_pos)
  have hν_prob : IsProbabilityMeasure ν := inferInstance
  have hν_memLp : MemLp id 2 ν :=
    memLp_id_two_conv h2_Shat (memLp_id_two_uniformCenteredMeasure _)
  have hν_mean : ∫ z, z ∂ν = Real.sqrt n * ∫ ω, X 0 ω ∂P := by
    rw [integral_id_conv (h2_Shat.integrable one_le_two)
        ((memLp_id_two_uniformCenteredMeasure _).integrable one_le_two),
      integral_id_uniformCenteredMeasure, add_zero, hmean_Shat]
  have hν_var : Var[id; ν] = Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)) := by
    rw [variance_id_conv h2_Shat (memLp_id_two_uniformCenteredMeasure _),
      variance_id_uniformCenteredMeasure hδ_pos, hvar_Shat, div_pow, Real.sq_sqrt hn_pos.le,
      div_div, mul_comm (n : ℝ) 12]
  have hν_fin : gaussianKLDiv ν ≠ ⊤ := by
    rw [gaussianKLDiv_def, hν_mean, hν_var, ← hmean_Shat,
      show Var[X 0; P] + h ^ 2 / (12 * (n : ℝ)) =
        Var[id; P.map Shat] + (h / Real.sqrt n) ^ 2 / 12 by
        rw [hvar_Shat, div_pow, Real.sq_sqrt hn_pos.le, div_div, mul_comm (n : ℝ) 12]]
    exact klDiv_conv_uniformCenteredMeasure_gaussianReal_ne_top hm_Shat.hasLatticeSpan h2_Shat
  exact ⟨hν_prob, hν_memLp, hν_mean, hν_var, hν_fin⟩

/-- **Lemma `discretecontinuousD` (finite-`n` bound)** (L1635–1651): for all `n ≥ 1`, the discrete
relative entropy `D(\hat{S}_n)` and the continuous relative entropy
`D(\hat{S}_n + (h / √n) U)` differ by at most `(h / (σ √n)) (1 + 13 h / (24 σ √n))`. -/
theorem discretecontinuousD_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    |(discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal -
      (gaussianKLDiv ((P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
        uniformCenteredMeasure (h / Real.sqrt n))).toReal| ≤
      (h / (Real.sqrt Var[X 0; P] * Real.sqrt n)) *
        (1 + 13 * h / (24 * Real.sqrt Var[X 0; P] * Real.sqrt n)) := by
  obtain ⟨hν_prob, hν_memLp, -, hν_var, hν_fin⟩ :=
    dithered_gaussianKLDiv_props hindep hident h2 hm hn
  have hvar0_pos : 0 < Var[X 0; P] :=
    (iid_standardized_sum_props hindep hident h2 hm hn).2.2.2.2.2.2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  set s : ℝ := Real.sqrt n
  set σ : ℝ := Real.sqrt Var[X 0; P]
  have hs_pos : 0 < s := Real.sqrt_pos.2 hn_pos
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hvar0_pos
  set ν := (P.map fun ω ↦ s⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗ uniformCenteredMeasure (h / s)
  have hν_var_pos : 0 < Var[id; ν] := by rw [hν_var]; positivity
  have hcont_eq : (gaussianKLDiv ν).toReal =
      2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]) -
        ((shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal -
          Real.log (s / h)) +
        2⁻¹ * Real.log (1 + h ^ 2 / (12 * (n : ℝ) * Var[X 0; P])) := by
    rw [toReal_gaussianKLDiv_eq hν_memLp hν_var_pos hν_fin, hν_var,
      ← shannonEntropyRV_sum_sub_log_eq_diffEntropy_dither hindep hident h2 hm hn]
    have hsplit : 2 * Real.pi * Real.exp 1 * (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))) =
        (2 * Real.pi * Real.exp 1 * Var[X 0; P]) *
          (1 + h ^ 2 / (12 * (n : ℝ) * Var[X 0; P])) := by
      field_simp [hvar0_pos.ne', hn_pos.ne']
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]; ring
  set E : ℝ := 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * Var[X 0; P]) -
    ((shannonEntropyRV (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) P).toReal - Real.log (s / h))
  set r : ℝ := h ^ 2 / (12 * (n : ℝ) * Var[X 0; P])
  have hr_nn : 0 ≤ r := by positivity
  have hlog_le : 2⁻¹ * Real.log (1 + r) ≤ 2⁻¹ * r :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r)])
      (by positivity)
  have hlog_nn : 0 ≤ 2⁻¹ * Real.log (1 + r) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  have htri : |(discreteGaussianKLDiv (P.map fun ω ↦ s⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal -
      (gaussianKLDiv ν).toReal| ≤
      |(discreteGaussianKLDiv (P.map fun ω ↦ s⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal - E| +
      2⁻¹ * Real.log (1 + r) := by
    rw [hcont_eq, show (discreteGaussianKLDiv
        (P.map fun ω ↦ s⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal - (E + 2⁻¹ * Real.log (1 + r)) =
        ((discreteGaussianKLDiv (P.map fun ω ↦ s⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal - E) -
          2⁻¹ * Real.log (1 + r) by ring]
    exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hlog_nn])
  have hstep := htri.trans (add_le_add (discreteDH_bound hindep hident h2 hm hn) hlog_le)
  have halg : (h / (σ * s)) * (1 + h / (2 * σ * s)) + 2⁻¹ * (h ^ 2 / (12 * (n : ℝ) * Var[X 0; P]))
      = (h / (σ * s)) * (1 + 13 * h / (24 * σ * s)) := by
    have hv_eq : Var[X 0; P] = σ ^ 2 := (Real.sq_sqrt hvar0_pos.le).symm
    have hn_eq : (n : ℝ) = s ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    rw [hv_eq, hn_eq]; field_simp [hσ_pos.ne', hs_pos.ne']; ring
  exact hstep.trans_eq halg

/-- **Lemma `discretecontinuousD` (asymptotic `O(1/√n)` form)** (L1635–1645):
`D(\hat{S}_n) - D(\hat{S}_n + (h / √n) U) = O(1 / √n)`. -/
theorem discretecontinuousD_isBigO {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h) :
    (fun n : ℕ ↦
      (discreteGaussianKLDiv
        (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω)).toReal -
      (gaussianKLDiv ((P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
        uniformCenteredMeasure (h / Real.sqrt n))).toReal) =O[atTop]
      fun n : ℕ ↦ (Real.sqrt n)⁻¹ := by
  have hvar0_pos : 0 < Var[X 0; P] :=
    (iid_standardized_sum_props hindep hident h2 hm le_rfl).2.2.2.2.2.2
  set σ : ℝ := Real.sqrt Var[X 0; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 hvar0_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨(h / σ) * (1 + 13 * h / (24 * σ)), eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
  have h1_le : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hsqrt_pos : 0 < Real.sqrt n := lt_of_lt_of_le zero_lt_one h1_le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 hsqrt_pos.le)]
  refine (discretecontinuousD_bound hindep hident h2 hm hn).trans ?_
  have hdiv_le : 13 * h / (24 * σ * Real.sqrt n) ≤ 13 * h / (24 * σ) :=
    div_le_div_of_nonneg_left (by linarith [hm.pos]) (by positivity) (by nlinarith)
  have hhs_nn : 0 ≤ h / σ := div_nonneg hm.pos.le hσ_pos.le
  calc (h / (σ * Real.sqrt n)) * (1 + 13 * h / (24 * σ * Real.sqrt n))
      = ((h / σ) * (1 + 13 * h / (24 * σ * Real.sqrt n))) * (Real.sqrt n)⁻¹ := by
        field_simp [hσ_pos.ne', hsqrt_pos.ne']
    _ ≤ ((h / σ) * (1 + 13 * h / (24 * σ))) * (Real.sqrt n)⁻¹ := by gcongr

end UniformDither

/-! ### Section 5: Pinsker TV bounds and Introduction TV singularity disproof -/

section PinskerAndTVSingularity

/-- Extended-real Pinsker inequality between a maximal-span lattice law `μ` and its quantized
Gaussian reference measure (L1283–1286). -/
theorem etvDist_sq_le_two_mul_discreteGaussianKLDiv {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hm : HasMaximalLatticeSpan μ h)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    etvDist μ (quantizedGaussianMeasure a h (∫ x, x ∂μ) (Var[id; μ]).toNNReal) ^ 2 ≤
      2 * discreteGaussianKLDiv μ := by
  rw [discreteGaussianKLDiv_eq_klDiv hm hae]
  exact TauCeti.etvDist_sq_le_two_mul_klDiv

/-- Normalized Pinsker bound between a square-integrable maximal-span lattice law `μ` and its
quantized Gaussian reference: `probTvDist μ q ≤ √(2⁻¹ * (discreteGaussianKLDiv μ).toReal)`. -/
theorem probTvDist_quantizedGaussian_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {a h : ℝ} (hm : HasMaximalLatticeSpan μ h)
    (hae : ∀ᵐ x ∂μ, x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) (h2 : MemLp id 2 μ) :
    probTvDist μ (quantizedGaussianMeasure a h (∫ x, x ∂μ) (Var[id; μ]).toNNReal) ≤
      Real.sqrt (2⁻¹ * (discreteGaussianKLDiv μ).toReal) := by
  have hfin : klDiv μ (quantizedGaussianMeasure a h (∫ x, x ∂μ) (Var[id; μ]).toNNReal) ≠ ⊤ := by
    rw [← discreteGaussianKLDiv_eq_klDiv hm hae]
    exact discreteGaussianKLDiv_ne_top hm h2
  have hpinsker := probTvDist_le_sqrt_half_klDiv hfin
  rwa [← discreteGaussianKLDiv_eq_klDiv hm hae, div_eq_inv_mul] at hpinsker

private lemma mutuallySingular_of_isRealLatticeLaw_gaussianReal {μ : Measure ℝ}
    (hlat : IsRealLatticeLaw μ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    μ ⟂ₘ gaussianReal m v := by
  obtain ⟨h, -, a, hae⟩ := hlat
  have _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
  refine ⟨(Set.range fun k : ℤ ↦ a + (k : ℝ) * h)ᶜ,
    (Set.countable_range _).measurableSet.compl, ae_iff.1 hae, ?_⟩
  rw [compl_compl]
  exact (Set.countable_range _).measure_zero (gaussianReal m v)

/-- Every real lattice probability law `μ` is mutually singular with any non-degenerate Gaussian
`N(m, v)` (`v ≠ 0`), so `etvDist μ (gaussianReal m v) = 2`. -/
theorem etvDist_of_isRealLatticeLaw_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlat : IsRealLatticeLaw μ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    etvDist μ (gaussianReal m v) = 2 := by
  rw [etvDist_of_mutuallySingular (mutuallySingular_of_isRealLatticeLaw_gaussianReal hlat m hv),
    measure_univ, measure_univ]
  norm_num

/-- Every real lattice probability law `μ` has normalized total-variation distance `1` from any
non-degenerate Gaussian `N(m, v)` (`v ≠ 0`). -/
theorem probTvDist_of_isRealLatticeLaw_gaussianReal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hlat : IsRealLatticeLaw μ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist μ (gaussianReal m v) = 1 := by
  rw [probTvDist_def,
    tvDist_of_mutuallySingular (mutuallySingular_of_isRealLatticeLaw_gaussianReal hlat m hv),
    probReal_univ, probReal_univ]
  norm_num

/-- Counterexample to the total-variation convergence remark in the Introduction (L1277–1282):
for every span `h > 0` and variance `v ≠ 0`, the quantized Gaussian `Z_n` satisfies
`probTvDist (quantizedGaussianMeasure a h m v) (gaussianReal m v) = 1`, never converging to `0`. -/
theorem probTvDist_quantizedGaussian_gaussianReal_eq_one (a : ℝ) {h : ℝ} (hh : 0 < h)
    (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    probTvDist (quantizedGaussianMeasure a h m v) (gaussianReal m v) = 1 :=
  probTvDist_of_isRealLatticeLaw_gaussianReal
    (hasLatticeSpan_quantizedGaussianMeasure a hh m v).isRealLatticeLaw m hv

/-- Sharp repaired total-variation Pinsker bound for the uniformly dithered standardized sum
`\hat{S}_n + (h / √n) U` against its variance-matched continuous Gaussian law. -/
theorem probTvDist_dithered_gaussianReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} {h : ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h2 : MemLp (X 0) 2 P) (hm : HasMaximalLatticeSpan (P.map (X 0)) h)
    {n : ℕ} (hn : 1 ≤ n) :
    probTvDist
      ((P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
        uniformCenteredMeasure (h / Real.sqrt n))
      (gaussianReal (Real.sqrt n * ∫ ω, X 0 ω ∂P)
        (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))).toNNReal) ≤
      Real.sqrt (2⁻¹ *
        (gaussianKLDiv ((P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
          uniformCenteredMeasure (h / Real.sqrt n))).toReal) := by
  obtain ⟨hν_prob, -, hν_mean, hν_var, hν_fin⟩ :=
    dithered_gaussianKLDiv_props hindep hident h2 hm hn
  set ν := (P.map fun ω ↦ (Real.sqrt n)⁻¹ * ∑ i ∈ Finset.range n, X i ω) ∗
    uniformCenteredMeasure (h / Real.sqrt n)
  have hkl_eq : gaussianKLDiv ν =
      klDiv ν (gaussianReal (Real.sqrt n * ∫ ω, X 0 ω ∂P)
        (Var[X 0; P] + h ^ 2 / (12 * (n : ℝ))).toNNReal) := by
    rw [gaussianKLDiv_def, hν_mean, hν_var]
  have hpinsker := probTvDist_le_sqrt_half_klDiv (hkl_eq ▸ hν_fin)
  rw [← hkl_eq, show (gaussianKLDiv ν).toReal / 2 = 2⁻¹ * (gaussianKLDiv ν).toReal by ring]
    at hpinsker
  exact hpinsker

end PinskerAndTVSingularity

/-! ### Section 6: Existence of a maximal lattice span -/

section MaximalLatticeSpanExistence

private lemma hasLatticeSpan_of_forall_atom {μ : Measure ℝ} (hlat : IsRealLatticeLaw μ)
    {h : ℝ} (hh : 0 < h) (a : ℝ)
    (hatom : ∀ x : ℝ, μ {x} ≠ 0 → x ∈ Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)) :
    HasLatticeSpan μ h := by
  obtain ⟨h₀, -, a₀, hae₀⟩ := hlat
  set S : Set ℝ := Set.range (fun k : ℤ ↦ a₀ + (k : ℝ) * h₀)
  have hS : S.Countable := Set.countable_range _
  set L : Set ℝ := Set.range (fun k : ℤ ↦ a + (k : ℝ) * h)
  refine ⟨hh, a, ?_⟩
  have hdiff_null : μ (S \ L) = 0 := by
    rw [show S \ L = ⋃ x ∈ S \ L, ({x} : Set ℝ) by ext y; simp,
      measure_biUnion_null_iff (hS.mono Set.sdiff_subset)]
    exact fun x hx ↦ by_contra fun hx0 ↦ hx.2 (hatom x hx0)
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null (ae_iff.1 hae₀) hdiff_null)
  by_cases hxS : x ∈ S
  · exact Or.inr ⟨hxS, hx⟩
  · exact Or.inl hxS

/-- Every non-Dirac real lattice probability law admits a maximal lattice span. -/
theorem exists_hasMaximalLatticeSpan_of_isRealLatticeLaw_of_ne_dirac {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hlat : IsRealLatticeLaw μ) (hne : ∀ c : ℝ, μ ≠ Measure.dirac c) :
    ∃ h, HasMaximalLatticeSpan μ h := by
  obtain ⟨h₀, hh₀, a, hae⟩ := hlat
  obtain ⟨x₀, ⟨k₀, rfl⟩, hx₀⟩ := exists_atom_of_ae_mem_countable (Set.countable_range _) hae
  set G : AddSubgroup ℤ := AddSubgroup.closure
    {d : ℤ | ∃ k : ℤ, μ {a + (k : ℝ) * h₀} ≠ 0 ∧ d = k - k₀}
  obtain ⟨i, hi₀⟩ := AddSubgroup.exists_zmultiples_eq_of_zmultiples_eq_top Int.zmultiples_one G
  rw [zsmul_one] at hi₀
  set g : ℕ := i.natAbs
  have hi : AddSubgroup.zmultiples (g : ℤ) = G := (Int.zmultiples_natAbs i).trans hi₀
  have hg_ne_zero : g ≠ 0 := fun hg0 ↦ by
    have hG_bot : G = ⊥ := by simpa [hg0] using hi.symm
    have h0_ne : ∀ k : ℤ, k ≠ k₀ → μ {a + (k : ℝ) * h₀} = 0 := fun k hk ↦ by
      by_contra hkne
      have hd : k - k₀ ∈ G := AddSubgroup.subset_closure ⟨k, hkne, rfl⟩
      rw [hG_bot, AddSubgroup.mem_bot, sub_eq_zero] at hd; exact hk hd
    have hdecomp := measure_eq_sum_dirac_of_ae_mem_range_lattice hh₀.ne' hae
    have hμk₀ : μ {a + (k₀ : ℝ) * h₀} = 1 := by
      have hu := congrArg (fun ν : Measure ℝ ↦ ν Set.univ) hdecomp
      simp only [measure_univ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
        Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] at hu
      rwa [tsum_eq_single k₀ fun k hk ↦ h0_ne k hk, eq_comm] at hu
    refine hne (a + (k₀ : ℝ) * h₀) (Measure.ext fun E hE ↦ ?_)
    rw [hdecomp, Measure.sum_apply _ hE, tsum_eq_single k₀ fun k hk ↦ by simp [h0_ne k hk],
      smul_apply, hμk₀, one_smul]
  have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hg_ne_zero)
  refine ⟨(g : ℝ) * h₀, ?_, ?_⟩
  · refine hasLatticeSpan_of_forall_atom ⟨h₀, hh₀, a, hae⟩ (mul_pos hg_pos hh₀)
      (a + (k₀ : ℝ) * h₀) fun x hx ↦ ?_
    obtain ⟨k, rfl⟩ := mem_range_of_ae_mem_of_singleton_ne_zero hae hx
    have hd : k - k₀ ∈ AddSubgroup.zmultiples (g : ℤ) := by
      rw [hi]; exact AddSubgroup.subset_closure ⟨k, hx, rfl⟩
    obtain ⟨m, hm_eq⟩ := Int.mem_zmultiples_iff.1 hd
    exact ⟨m, by rw [show k = k₀ + m * (g : ℤ) by linarith]; push_cast; ring⟩
  · rintro h' ⟨hh', b, hb_ae⟩
    have hb_eq := range_lattice_eq_of_measure_singleton_ne_zero hb_ae hx₀
    let φ : ℤ →+ ℝ :=
      { toFun := fun d ↦ (d : ℝ) * h₀
        map_zero' := by simp
        map_add' := fun x y ↦ by push_cast; ring }
    have hle_comap : G ≤ AddSubgroup.comap φ (AddSubgroup.zmultiples h') := by
      rw [AddSubgroup.closure_le]
      rintro d ⟨k, hk_ne, rfl⟩
      obtain ⟨m, hm_eq⟩ : a + (k : ℝ) * h₀ ∈
          Set.range (fun m : ℤ ↦ (a + (k₀ : ℝ) * h₀) + (m : ℝ) * h') :=
        hb_eq ▸ mem_range_of_ae_mem_of_singleton_ne_zero hb_ae hk_ne
      refine ⟨m, ?_⟩
      change m • h' = φ (k - k₀)
      simp only [zsmul_eq_mul, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      push_cast; linarith
    obtain ⟨m, hm_eq⟩ := hle_comap (hi ▸ AddSubgroup.mem_zmultiples (g : ℤ))
    have hmul_eq : (m : ℝ) * h' = (g : ℝ) * h₀ := by
      simpa only [zsmul_eq_mul, φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Int.cast_natCast]
        using hm_eq
    have hm_pos : (0 : ℤ) < m := by
      exact_mod_cast pos_of_mul_pos_left (hmul_eq.symm ▸ mul_pos hg_pos hh₀) hh'.le
    have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ m)
    nlinarith

/-- Every real lattice probability law with strictly positive variance admits a maximal lattice
span. -/
theorem exists_hasMaximalLatticeSpan_of_isRealLatticeLaw_of_variance_pos {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hlat : IsRealLatticeLaw μ) (hvar : 0 < Var[id; μ]) :
    ∃ h, HasMaximalLatticeSpan μ h :=
  exists_hasMaximalLatticeSpan_of_isRealLatticeLaw_of_ne_dirac hlat fun c hμ ↦ by
    have h0 : Var[id; Measure.dirac c] = 0 := by
      simp
    rw [hμ, h0] at hvar
    exact lt_irrefl 0 hvar

end MaximalLatticeSpanExistence

end Papers.arxiv_2106_00514
