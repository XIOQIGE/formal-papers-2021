/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin P. Niculescu, "A new look at the
   Hardy-Littlewood-Pólya inequality of majorization", arXiv:2104.11605 (arXiv:2104.11605v1),
   https://arxiv.org/abs/2104.11605, DOI: https://doi.org/10.1016/j.jmaa.2021.125211. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.Gateaux
public import PaperLib.Analysis.Convex.Majorization
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Cone.Dual

/-!
# Ordered Banach Space Majorization and Perturbed Convexity

This module develops foundational definitions, discrete probability-measure formulations,
perturbed convexity classes, positive-dual characterizations, and Gâteaux differential
monotonicity criteria for majorization theory in ordered normed spaces:

1. **Ordered module instances**: coordinatewise `IsOrderedModule` on `EuclideanSpace ℝ ι` and
   almost-everywhere `IsOrderedModule` on `MeasureTheory.Lp ℝ p μ`.
2. **Classical scalar majorization and discrete Dirac probability measures**: the forward and
   converse Hardy–Littlewood–Pólya characterization of `TauCeti.MajorizedBy`, the Tomić–Weyl
   inequality for `TauCeti.WeaklySubmajorizedBy`, Choquet's reformulation via
   `empiricalDiracMeasure`, positive probability weights `IsProbWeight`, and vector-supported
   discrete measures `weightedDiracMeasure` with Bochner integral evaluation.
3. **Vector majorization preorders (`WeakLDownMajorized`, `LDownMajorized`,
   `WeakRUpMajorized`, `RUpMajorized`)**: descending-left and ascending-right weighted
   majorization in ordered `ℝ`-modules, negation duality, extremal endpoint bounds, a three-point
   witness showing `LDownMajorized` does not force the right-hand tuple to be antitone, and
   `(N + 1)`-point augmentation from weak to strong majorization.
4. **Cone-ordered continuous linear maps, vector-valued `ω`-convexity, and Gâteaux calculus**:
   `OperatorConeLe`, `IsPositiveCLM`, `OmegaConvexOn`, `UniformlyConvexModulusOn`, Hahn–Banach
   positive-functional characterizations (`le_iff_forall_isPositiveCLM`,
   `omegaConvexOn_iff_forall_isPositiveCLM`), Gâteaux differentiability via canonical
   `PaperLib.Analysis.Calculus.Gateaux` (`HasGateauxDerivAt`, `GateauxDifferentiableAt`,
   `gateauxDeriv`), `GateauxDifferentiableOn`, `IsIsotoneDerivOn`, `IsAntitoneDerivOn`,
   the perturbed subgradient inequality `OmegaConvexOn.gateauxDeriv_add_omega_le_sub`, Amann's
   interior monotonicity criterion `monotoneOn_iff_forall_interior_isPositiveCLM`, and
   finite-dimensional relative-interior refinements
   (`monotoneOn_iff_forall_intrinsicInterior_lineDerivWithin_nonneg`,
   `monotoneOn_iff_forall_intrinsicInterior_gateauxDeriv_nonneg`).

## Main declarations

* `instIsOrderedModuleEuclideanSpace`, `instIsOrderedModuleLp`
* `majorizedBy_of_forall_continuousOn_convexOn_sum_le`,
  `majorizedBy_iff_forall_continuousOn_convexOn_sum_le`,
  `sum_le_of_weaklySubmajorizedBy`
* `empiricalDiracMeasure`, `setIntegral_empiricalDiracMeasure`,
  `majorizedBy_iff_setIntegral_empiricalDiracMeasure_le`,
  `IsProbWeight`, `weightedDiracMeasure`,
  `IsProbWeight.integral_weightedDiracMeasure`
* `WeakLDownMajorized`, `LDownMajorized`,
  `WeakRUpMajorized`, `RUpMajorized`,
  `LDownMajorized.endpoint_le`, `RUpMajorized.endpoint_le`,
  `ldownMajorized_fin3_not_antitone_right`,
  `rupMajorized_fin3_not_monotone_left`,
  `exists_lower_upper_bound_of_generating_cone`,
  `WeakLDownMajorized.exists_augmented_ldownMajorized`,
  `WeakLDownMajorized.exists_augmented_ldownMajorized_of_generating_cone`,
  `WeakRUpMajorized.exists_augmented_rupMajorized_of_generating_cone`,
  `WeakRUpMajorized.exists_augmented_rupMajorized`
* `OperatorConeLe`, `IsPositiveCLM`,
  `OmegaConvexOn`, `OmegaConcaveOn`,
  `UniformlyConvexModulusOn`, `UniformlyConcaveModulusOn`,
  `uniformlyConvexModulusOn_sq_real`, `uniformlyConcaveModulusOn_neg_sq_real`,
  `le_iff_forall_isPositiveCLM`, `omegaConvexOn_iff_forall_isPositiveCLM`
* `GateauxDifferentiableOn`, `IsIsotoneDerivOn`, `IsAntitoneDerivOn`,
  `OmegaConvexOn.gateauxDeriv_add_omega_le_sub`,
  `monotoneOn_iff_forall_interior_isPositiveCLM`,
  `monotoneOn_iff_forall_intrinsicInterior_lineDerivWithin_nonneg`,
  `monotoneOn_iff_forall_intrinsicInterior_gateauxDeriv_nonneg`

## Source correspondence

Read against `main.tex` (`arXiv:2104.11605v1`, Sections 1 and 2):

* `\label{thmHLP}` (`main.tex:90–102`):
  `majorizedBy_of_forall_continuousOn_convexOn_sum_le`,
  `majorizedBy_iff_forall_continuousOn_convexOn_sum_le`.
* Tomić–Weyl remark (`main.tex:104–107`): `sum_le_of_weaklySubmajorizedBy`.
* Choquet Dirac probability measure reformulation (`main.tex:122–140`):
  `empiricalDiracMeasure`, `setIntegral_empiricalDiracMeasure`,
  `majorizedBy_iff_setIntegral_empiricalDiracMeasure_le`, `IsProbWeight`,
  `weightedDiracMeasure`, `IsProbWeight.integral_weightedDiracMeasure`.
* `\label{def1}` (`main.tex:148–178`), endpoint bounds, and $N = 3$ witness (`main.tex:184–197`):
  `WeakLDownMajorized`, `LDownMajorized`, `LDownMajorized.endpoint_le`,
  `RUpMajorized.endpoint_le`, `ldownMajorized_fin3_not_antitone_right`,
  `rupMajorized_fin3_not_monotone_left`.
* `\label{def2}` (`main.tex:203–219`) and augmentation (`main.tex:221–223`):
  `WeakRUpMajorized`, `RUpMajorized`,
  `exists_lower_upper_bound_of_generating_cone`,
  `WeakLDownMajorized.exists_augmented_ldownMajorized`,
  `WeakLDownMajorized.exists_augmented_ldownMajorized_of_generating_cone`,
  `WeakRUpMajorized.exists_augmented_rupMajorized_of_generating_cone`,
  `WeakRUpMajorized.exists_augmented_rupMajorized`.
* Perturbed $\omega$-convexity and `\label{rem1}` (`main.tex:265–301`):
  `OmegaConvexOn`, `OmegaConcaveOn`, `UniformlyConvexModulusOn`,
  `UniformlyConcaveModulusOn`, `OmegaConvexOn.of_zero_of_nonneg`,
  `omegaConvexOn_zero_iff_convexOn`, `UniformlyConvexModulusOn.strict_ineq`,
  `uniformlyConvexModulusOn_sq_real`, `uniformlyConcaveModulusOn_neg_sq_real`,
  `le_iff_forall_isPositiveCLM`, `omegaConvexOn_iff_forall_isPositiveCLM`.
* `\label{lem2}` (`main.tex:336–346`), `\label{lemAmann_conv}` (`main.tex:435–442`), and
  `\label{rem3}` (`main.tex:461–466`): `OmegaConvexOn.gateauxDeriv_add_omega_le_sub`,
  `monotoneOn_iff_forall_interior_isPositiveCLM`,
  `monotoneOn_iff_forall_intrinsicInterior_lineDerivWithin_nonneg`,
  `monotoneOn_iff_forall_intrinsicInterior_gateauxDeriv_nonneg`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_11605

open Filter Finset Function MeasureTheory
open scoped Topology ENNReal

/-- Coordinatewise scalar-multiplication monotonicity making `EuclideanSpace ℝ ι` an ordered
module over `ℝ`. -/
scoped instance instIsOrderedModuleEuclideanSpace {ι : Type*} :
    IsOrderedModule ℝ (EuclideanSpace ℝ ι) where
  smul_le_smul_of_nonneg_left _ hc _ _ hxy i := mul_le_mul_of_nonneg_left (hxy i) hc
  smul_le_smul_of_nonneg_right _ hx _ _ hab i := mul_le_mul_of_nonneg_right hab (hx i)

/-- Almost-everywhere scalar-multiplication monotonicity making `MeasureTheory.Lp ℝ p μ` an
ordered module over `ℝ`. -/
scoped instance instIsOrderedModuleLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} :
    IsOrderedModule ℝ (Lp ℝ p μ) where
  smul_le_smul_of_nonneg_left c hc f₁ f₂ hf := by
    rw [← Lp.coeFn_le] at hf ⊢
    filter_upwards [Lp.coeFn_smul c f₁, Lp.coeFn_smul c f₂, hf] with x h1 h2 hx
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hx hc
  smul_le_smul_of_nonneg_right f hf c₁ c₂ hc := by
    rw [← Lp.coeFn_nonneg] at hf; rw [← Lp.coeFn_le]
    filter_upwards [Lp.coeFn_smul c₁ f, Lp.coeFn_smul c₂ f, hf] with x h1 h2 hx
    rw [h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right hc hx

/-! ### 1. Classical Hardy–Littlewood–Pólya theorem and Tomić–Weyl inequality -/

section ClassicalHLP

/-- Converse direction of the Hardy–Littlewood–Pólya theorem: if `∑ k, f (x k) ≤ ∑ k, f (y k)`
holds for every real-valued function `f` that is continuous and convex on an order-connected
set `I ⊆ ℝ`, then `x` is majorized by `y`. -/
theorem majorizedBy_of_forall_continuousOn_convexOn_sum_le {N : ℕ} {I : Set ℝ}
    (hI : I.OrdConnected) {x y : Fin N → ℝ}
    (h : ∀ f : ℝ → ℝ, ContinuousOn f I → ConvexOn ℝ I f → ∑ k, f (x k) ≤ ∑ k, f (y k)) :
    TauCeti.MajorizedBy x y := by
  have hIconv : Convex ℝ I := hI.convex
  have hsum_le : ∑ k, x k ≤ ∑ k, y k := h id continuousOn_id (convexOn_id hIconv)
  have hsum_ge : ∑ k, y k ≤ ∑ k, x k := by
    simpa only [sum_neg_distrib, neg_le_neg_iff] using
      h (fun t ↦ -t) continuous_neg.continuousOn (concaveOn_id hIconv).neg
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin]
  refine ⟨fun m ↦ ?_, le_antisymm hsum_le hsum_ge⟩
  set c : ℝ := TauCeti.decSort y m
  have hconv_hinge : ConvexOn ℝ I (fun t ↦ max (t - c) 0) :=
    ⟨hIconv, fun u _ v _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      refine max_le ?_ (by positivity)
      calc a * u + b * v - c = a * (u - c) + b * (v - c) := by linear_combination c * hab
        _ ≤ a * max (u - c) 0 + b * max (v - c) 0 :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)⟩
  have hhinge := h (fun t ↦ max (t - c) 0)
    ((continuous_id.sub continuous_const).max continuous_const).continuousOn hconv_hinge
  have hx_sort : ∑ k, max (x k - c) 0 = ∑ i, max (TauCeti.decSort x i - c) 0 := by
    simpa only [TauCeti.decSort_eq_comp_sortDesc, comp_apply] using
      (Equiv.sum_comp (Tuple.sortDesc x) fun k ↦ max (x k - c) 0).symm
  have hy_sort : ∑ k, max (y k - c) 0 = ∑ i, max (TauCeti.decSort y i - c) 0 := by
    simpa only [TauCeti.decSort_eq_comp_sortDesc, comp_apply] using
      (Equiv.sum_comp (Tuple.sortDesc y) fun k ↦ max (y k - c) 0).symm
  have hx_low : ∑ i ∈ Iic m, (TauCeti.decSort x i - c) ≤
      ∑ i, max (TauCeti.decSort x i - c) 0 :=
    (sum_le_sum fun _ _ ↦ le_max_left _ _).trans
      (sum_le_univ_sum_of_nonneg fun _ ↦ le_max_right _ _)
  have hy_eq : ∑ i, max (TauCeti.decSort y i - c) 0 =
      ∑ i ∈ Iic m, (TauCeti.decSort y i - c) := by
    rw [← sum_subset (subset_univ (Iic m)) fun i _ hi ↦ by
      rw [mem_Iic, not_le] at hi
      exact max_eq_right (sub_nonpos.mpr (TauCeti.decSort_antitone y hi.le))]
    exact sum_congr rfl fun i hi ↦
      max_eq_left (sub_nonneg.mpr (TauCeti.decSort_antitone y (mem_Iic.mp hi)))
  have hsub : ∑ i ∈ Iic m, (TauCeti.decSort x i - c) ≤
      ∑ i ∈ Iic m, (TauCeti.decSort y i - c) := by
    linarith [hx_sort, hy_sort, hx_low, hy_eq, hhinge]
  simpa only [sum_sub_distrib, sub_le_sub_iff_right] using hsub

/-- **Hardy–Littlewood–Pólya theorem**: for an order-connected interval `I ⊆ ℝ` containing all
coordinates of `y`, `x` is majorized by `y` if and only if `∑ k, f (x k) ≤ ∑ k, f (y k)` holds
for every function `f : ℝ → ℝ` that is continuous and convex on `I`. -/
theorem majorizedBy_iff_forall_continuousOn_convexOn_sum_le {N : ℕ} {I : Set ℝ}
    (hI : I.OrdConnected) {x y : Fin N → ℝ} (hy : ∀ k, y k ∈ I) :
    TauCeti.MajorizedBy x y ↔
      ∀ f : ℝ → ℝ, ContinuousOn f I → ConvexOn ℝ I f → ∑ k, f (x k) ≤ ∑ k, f (y k) :=
  ⟨fun hxy _ _ hf ↦ hxy.sum_comp_le_of_convexOn hf hy,
    majorizedBy_of_forall_continuousOn_convexOn_sum_le hI⟩

/-- **Tomić–Weyl inequality**: if `x` is weakly submajorized by `y`, all coordinates of `x`
and `y` belong to `I`, and `f : ℝ → ℝ` is nondecreasing and convex on `I`, then
`∑ k, f (x k) ≤ ∑ k, f (y k)`. -/
theorem sum_le_of_weaklySubmajorizedBy {N : ℕ} {I : Set ℝ} {x y : Fin N → ℝ}
    (hxy : TauCeti.WeaklySubmajorizedBy x y) (hx : ∀ k, x k ∈ I) (hy : ∀ k, y k ∈ I)
    {f : ℝ → ℝ} (hmono : MonotoneOn f I) (hf : ConvexOn ℝ I f) :
    ∑ k, f (x k) ≤ ∑ k, f (y k) :=
  (hxy.comp_convexOn_mono hf hmono hx hy).sum_le

end ClassicalHLP

/-! ### 2. Discrete Dirac probability measures and Choquet integral majorization -/

section DiscreteDiracMeasures

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i) t = ∑ i ∈ s, μ i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, add_apply, ih]

private lemma measure_restrict_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (t : Set α) :
    (∑ i ∈ s, μ i).restrict t = ∑ i ∈ s, (μ i).restrict t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, Measure.restrict_add, ih]

/-- The uniform empirical discrete measure `(N : ℝ≥0∞)⁻¹ • ∑ k, δ_{x k}` on `ℝ` associated
with a tuple `x : Fin N → ℝ`. -/
noncomputable def empiricalDiracMeasure {N : ℕ} (x : Fin N → ℝ) : Measure ℝ :=
  (N : ℝ≥0∞)⁻¹ • ∑ k : Fin N, Measure.dirac (x k)

theorem empiricalDiracMeasure_def {N : ℕ} (x : Fin N → ℝ) :
    empiricalDiracMeasure x = (N : ℝ≥0∞)⁻¹ • ∑ k : Fin N, Measure.dirac (x k) := by
  rw [empiricalDiracMeasure]

/-- When `N ≠ 0`, `empiricalDiracMeasure x` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureEmpiricalDiracMeasure {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    IsProbabilityMeasure (empiricalDiracMeasure x) where
  measure_univ := by
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [empiricalDiracMeasure_def, smul_apply, measure_finset_sum_apply]
    simp [ENNReal.inv_mul_cancel hN0 hNtop]

/-- Full-space Bochner integral against `empiricalDiracMeasure x`. -/
@[simp, grind =]
theorem integral_empiricalDiracMeasure {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(empiricalDiracMeasure x) = (N : ℝ)⁻¹ * ∑ k, f (x k) := by
  rw [empiricalDiracMeasure_def, integral_smul_measure,
    integral_finsetSum_measure fun k _ ↦ integrable_dirac (by simp)]
  simp [ENNReal.toReal_inv]

/-- Set integral of `f` over any set `I ⊆ ℝ` containing all coordinates of `x` with respect to
`empiricalDiracMeasure x`. -/
theorem setIntegral_empiricalDiracMeasure {N : ℕ} {I : Set ℝ} {x : Fin N → ℝ}
    (hx : ∀ k, x k ∈ I) (f : ℝ → ℝ) :
    ∫ t in I, f t ∂(empiricalDiracMeasure x) = (N : ℝ)⁻¹ * ∑ k, f (x k) := by
  have hrestrict : (empiricalDiracMeasure x).restrict I = empiricalDiracMeasure x := by
    classical
    rw [empiricalDiracMeasure_def, Measure.restrict_smul, measure_restrict_finset_sum]
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [restrict_dirac, hx k, ↓reduceIte]
  rw [hrestrict, integral_empiricalDiracMeasure]

/-- Choquet's measure-theoretic reformulation of the Hardy–Littlewood–Pólya theorem: for
`N ≠ 0` and an order-connected interval `I ⊆ ℝ` containing the supports of `x` and `y`,
`x` is majorized by `y` if and only if `∫ t in I, f t ∂μ_x ≤ ∫ t in I, f t ∂μ_y` for every
continuous convex function `f` on `I`. -/
theorem majorizedBy_iff_setIntegral_empiricalDiracMeasure_le {N : ℕ} [NeZero N] {I : Set ℝ}
    (hI : I.OrdConnected) {x y : Fin N → ℝ} (hx : ∀ k, x k ∈ I) (hy : ∀ k, y k ∈ I) :
    TauCeti.MajorizedBy x y ↔
      ∀ f : ℝ → ℝ, ContinuousOn f I → ConvexOn ℝ I f →
        ∫ t in I, f t ∂(empiricalDiracMeasure x) ≤ ∫ t in I, f t ∂(empiricalDiracMeasure y) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [majorizedBy_iff_forall_continuousOn_convexOn_sum_le hI hy]
  refine ⟨fun h f hcont hf ↦ ?_, fun h f hcont hf ↦ ?_⟩
  · rw [setIntegral_empiricalDiracMeasure hx f, setIntegral_empiricalDiracMeasure hy f]
    exact mul_le_mul_of_nonneg_left (h f hcont hf) (inv_nonneg.mpr hNpos.le)
  · have hle := h f hcont hf
    rw [setIntegral_empiricalDiracMeasure hx f, setIntegral_empiricalDiracMeasure hy f] at hle
    exact le_of_mul_le_mul_left hle (inv_pos.mpr hNpos)

/-- Strictly positive probability weights `w : Fin N → ℝ` summing to `1`. -/
def IsProbWeight {N : ℕ} (w : Fin N → ℝ) : Prop := (∀ k, 0 < w k) ∧ ∑ k, w k = 1

theorem isProbWeight_def {N : ℕ} (w : Fin N → ℝ) :
    IsProbWeight w ↔ (∀ k, 0 < w k) ∧ ∑ k, w k = 1 := by rw [IsProbWeight]

@[simp, grind =]
theorem isProbWeight_iff {N : ℕ} {w : Fin N → ℝ} :
    IsProbWeight w ↔ (∀ k, 0 < w k) ∧ ∑ k, w k = 1 := isProbWeight_def w

namespace IsProbWeight

variable {N : ℕ} {w : Fin N → ℝ}

theorem pos (hw : IsProbWeight w) (k : Fin N) : 0 < w k := (isProbWeight_def w |>.mp hw).1 k
theorem nonneg (hw : IsProbWeight w) (k : Fin N) : 0 ≤ w k := (hw.pos k).le
theorem sum_eq_one (hw : IsProbWeight w) : ∑ k, w k = 1 := (isProbWeight_def w |>.mp hw).2
theorem le_one (hw : IsProbWeight w) (k : Fin N) : w k ≤ 1 :=
  hw.sum_eq_one ▸ single_le_sum (fun i _ ↦ hw.nonneg i) (mem_univ k)

theorem pos_len (hw : IsProbWeight w) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsum := hw.sum_eq_one; simp at hsum
  · exact hN

theorem neZero (hw : IsProbWeight w) : NeZero N := ⟨hw.pos_len.ne'⟩

end IsProbWeight

/-- The discrete measure `∑ k, ENNReal.ofReal (w k) • δ_{x k}` on a measurable space `E`. -/
noncomputable def weightedDiracMeasure {E : Type*} [MeasurableSpace E] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → E) : Measure E :=
  ∑ k : Fin N, ENNReal.ofReal (w k) • Measure.dirac (x k)

theorem weightedDiracMeasure_def {E : Type*} [MeasurableSpace E] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → E) :
    weightedDiracMeasure w x = ∑ k : Fin N, ENNReal.ofReal (w k) • Measure.dirac (x k) := by
  rw [weightedDiracMeasure]

@[simp, grind =]
theorem weightedDiracMeasure_apply {E : Type*} [MeasurableSpace E] {N : ℕ}
    (w : Fin N → ℝ) (x : Fin N → E) {s : Set E} (hs : MeasurableSet s) :
    weightedDiracMeasure w x s = ∑ k : Fin N, ENNReal.ofReal (w k) * s.indicator 1 (x k) := by
  rw [weightedDiracMeasure_def, measure_finset_sum_apply]; simp [Measure.dirac_apply' _ hs]

/-- When `w` is a probability weight, `weightedDiracMeasure w x` is a probability measure. -/
theorem IsProbWeight.isProbabilityMeasure_weightedDiracMeasure {E : Type*} [MeasurableSpace E]
    {N : ℕ} {w : Fin N → ℝ} (hw : IsProbWeight w) (x : Fin N → E) :
    IsProbabilityMeasure (weightedDiracMeasure w x) where
  measure_univ := by
    rw [weightedDiracMeasure_apply w x MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw.nonneg k, hw.sum_eq_one, ENNReal.ofReal_one]

/-- Bochner integral of a strongly measurable vector-valued map against
`weightedDiracMeasure w x`. -/
theorem IsProbWeight.integral_weightedDiracMeasure_of_stronglyMeasurable
    {E : Type*} [MeasurableSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {N : ℕ} {w : Fin N → ℝ} (hw : IsProbWeight w) (x : Fin N → E) {Φ : E → F}
    (hΦ : StronglyMeasurable Φ) :
    ∫ z, Φ z ∂(weightedDiracMeasure w x) = ∑ k, w k • Φ (x k) := by
  rw [weightedDiracMeasure_def, integral_finsetSum_measure fun k _ ↦
    (integrable_dirac' hΦ (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac' Φ (x k) hΦ, ENNReal.toReal_ofReal (hw.nonneg k)]

/-- Bochner integral of any vector-valued map against `weightedDiracMeasure w x` on a
measurable space with measurable singletons (such as any Borel normed space). -/
@[grind =]
theorem IsProbWeight.integral_weightedDiracMeasure
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {N : ℕ} {w : Fin N → ℝ} (hw : IsProbWeight w) (x : Fin N → E) (Φ : E → F) :
    ∫ z, Φ z ∂(weightedDiracMeasure w x) = ∑ k, w k • Φ (x k) := by
  rw [weightedDiracMeasure_def, integral_finsetSum_measure fun k _ ↦
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac Φ (x k), ENNReal.toReal_ofReal (hw.nonneg k)]

end DiscreteDiracMeasures

/-! ### 3. Vector majorization relations (`wL↓`, `L↓`, `wR↑`, `R↑`), bounds, and augmentation -/

section VectorMajorizationDefs

variable {E : Type*} [AddCommMonoid E] [PartialOrder E] [Module ℝ E] {N : ℕ}

/-- **Weak `L↓`-majorization** (`∑ λ_k δ_{x_k} ≺_{wL↓} ∑ λ_k δ_{y_k}`): `w` is a positive
probability weight, `x` is antitone (`x_0 ≥ ⋯ ≥ x_{N-1}`), and every weighted prefix sum of `x`
is dominated by the corresponding weighted prefix sum of `y`. -/
def WeakLDownMajorized (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  IsProbWeight w ∧ Antitone x ∧ ∀ n : Fin N, ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k

theorem weakLDownMajorized_def (w : Fin N → ℝ) (x y : Fin N → E) :
    WeakLDownMajorized w x y ↔ IsProbWeight w ∧ Antitone x ∧
      ∀ n : Fin N, ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k := by rw [WeakLDownMajorized]

@[simp, grind =]
theorem weakLDownMajorized_iff {w : Fin N → ℝ} {x y : Fin N → E} :
    WeakLDownMajorized w x y ↔ IsProbWeight w ∧ Antitone x ∧
      ∀ n : Fin N, ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k :=
  weakLDownMajorized_def w x y

/-- **`L↓`-majorization** (`∑ λ_k δ_{x_k} ≺_{L↓} ∑ λ_k δ_{y_k}`): weak `L↓`-majorization
together with equality of total weighted sums `∑ k, w k • x k = ∑ k, w k • y k`. -/
def LDownMajorized (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  WeakLDownMajorized w x y ∧ ∑ k, w k • x k = ∑ k, w k • y k

theorem ldownMajorized_def (w : Fin N → ℝ) (x y : Fin N → E) :
    LDownMajorized w x y ↔ WeakLDownMajorized w x y ∧ ∑ k, w k • x k = ∑ k, w k • y k := by
  rw [LDownMajorized]

@[simp, grind =]
theorem ldownMajorized_iff {w : Fin N → ℝ} {x y : Fin N → E} :
    LDownMajorized w x y ↔ WeakLDownMajorized w x y ∧ ∑ k, w k • x k = ∑ k, w k • y k :=
  ldownMajorized_def w x y

/-- **Weak `R↑`-majorization** (`∑ λ_k δ_{x_k} ≺_{wR↑} ∑ λ_k δ_{y_k}`): `w` is a positive
probability weight, `y` is monotone (`y_0 ≤ ⋯ ≤ y_{N-1}`), and every weighted prefix sum of `x`
is dominated by the corresponding weighted prefix sum of `y`. -/
def WeakRUpMajorized (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  IsProbWeight w ∧ Monotone y ∧ ∀ n : Fin N, ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k

theorem weakRUpMajorized_def (w : Fin N → ℝ) (x y : Fin N → E) :
    WeakRUpMajorized w x y ↔ IsProbWeight w ∧ Monotone y ∧
      ∀ n : Fin N, ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k := by rw [WeakRUpMajorized]

@[simp, grind =]
theorem weakRUpMajorized_iff {w : Fin N → ℝ} {x y : Fin N → E} :
    WeakRUpMajorized w x y ↔ IsProbWeight w ∧ Monotone y ∧
      ∀ n : Fin N, ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k :=
  weakRUpMajorized_def w x y

/-- **`R↑`-majorization** (`∑ λ_k δ_{x_k} ≺_{R↑} ∑ λ_k δ_{y_k}`): weak `R↑`-majorization
together with equality of total weighted sums `∑ k, w k • x k = ∑ k, w k • y k`. -/
def RUpMajorized (w : Fin N → ℝ) (x y : Fin N → E) : Prop :=
  WeakRUpMajorized w x y ∧ ∑ k, w k • x k = ∑ k, w k • y k

theorem rupMajorized_def (w : Fin N → ℝ) (x y : Fin N → E) :
    RUpMajorized w x y ↔ WeakRUpMajorized w x y ∧ ∑ k, w k • x k = ∑ k, w k • y k := by
  rw [RUpMajorized]

@[simp, grind =]
theorem rupMajorized_iff {w : Fin N → ℝ} {x y : Fin N → E} :
    RUpMajorized w x y ↔ WeakRUpMajorized w x y ∧ ∑ k, w k • x k = ∑ k, w k • y k :=
  rupMajorized_def w x y

namespace WeakLDownMajorized
variable {w : Fin N → ℝ} {x y : Fin N → E}
theorem isProbWeight (h : WeakLDownMajorized w x y) : IsProbWeight w :=
  (weakLDownMajorized_def w x y |>.mp h).1
theorem antitone_left (h : WeakLDownMajorized w x y) : Antitone x :=
  (weakLDownMajorized_def w x y |>.mp h).2.1
theorem prefix_sum_le (h : WeakLDownMajorized w x y) (n : Fin N) :
    ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k :=
  (weakLDownMajorized_def w x y |>.mp h).2.2 n
theorem total_sum_le (h : WeakLDownMajorized w x y) : ∑ k, w k • x k ≤ ∑ k, w k • y k := by
  have hN : 0 < N := h.isProbWeight.pos_len
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hIic : Iic last = univ := by
    ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
  simpa only [hIic] using h.prefix_sum_le last
end WeakLDownMajorized

namespace LDownMajorized
variable {w : Fin N → ℝ} {x y : Fin N → E}
theorem weakLDownMajorized (h : LDownMajorized w x y) : WeakLDownMajorized w x y :=
  (ldownMajorized_def w x y |>.mp h).1
theorem isProbWeight (h : LDownMajorized w x y) : IsProbWeight w :=
  h.weakLDownMajorized.isProbWeight
theorem antitone_left (h : LDownMajorized w x y) : Antitone x :=
  h.weakLDownMajorized.antitone_left
theorem prefix_sum_le (h : LDownMajorized w x y) (n : Fin N) :
    ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k := h.weakLDownMajorized.prefix_sum_le n
theorem sum_eq (h : LDownMajorized w x y) : ∑ k, w k • x k = ∑ k, w k • y k :=
  (ldownMajorized_def w x y |>.mp h).2
end LDownMajorized

namespace WeakRUpMajorized
variable {w : Fin N → ℝ} {x y : Fin N → E}
theorem isProbWeight (h : WeakRUpMajorized w x y) : IsProbWeight w :=
  (weakRUpMajorized_def w x y |>.mp h).1
theorem monotone_right (h : WeakRUpMajorized w x y) : Monotone y :=
  (weakRUpMajorized_def w x y |>.mp h).2.1
theorem prefix_sum_le (h : WeakRUpMajorized w x y) (n : Fin N) :
    ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k :=
  (weakRUpMajorized_def w x y |>.mp h).2.2 n
theorem total_sum_le (h : WeakRUpMajorized w x y) : ∑ k, w k • x k ≤ ∑ k, w k • y k := by
  have hN : 0 < N := h.isProbWeight.pos_len
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hIic : Iic last = univ := by
    ext k; have hk := k.isLt; simp only [mem_Iic, mem_univ, iff_true, Fin.le_def, last]; omega
  simpa only [hIic] using h.prefix_sum_le last
end WeakRUpMajorized

namespace RUpMajorized
variable {w : Fin N → ℝ} {x y : Fin N → E}
theorem weakRUpMajorized (h : RUpMajorized w x y) : WeakRUpMajorized w x y :=
  (rupMajorized_def w x y |>.mp h).1
theorem isProbWeight (h : RUpMajorized w x y) : IsProbWeight w := h.weakRUpMajorized.isProbWeight
theorem monotone_right (h : RUpMajorized w x y) : Monotone y := h.weakRUpMajorized.monotone_right
theorem prefix_sum_le (h : RUpMajorized w x y) (n : Fin N) :
    ∑ k ∈ Iic n, w k • x k ≤ ∑ k ∈ Iic n, w k • y k := h.weakRUpMajorized.prefix_sum_le n
theorem sum_eq (h : RUpMajorized w x y) : ∑ k, w k • x k = ∑ k, w k • y k :=
  (rupMajorized_def w x y |>.mp h).2
end RUpMajorized

end VectorMajorizationDefs

section GeneratingConeBounds

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]

/-- In an ordered group whose positive cone is generating (`∀ u, ∃ p q ≥ 0, u = p - q`), every
finite family admits a common lower bound and a common upper bound. -/
theorem exists_lower_upper_bound_of_generating_cone {ι : Type*} [Finite ι]
    (hgen : ∀ u : E, ∃ p q : E, 0 ≤ p ∧ 0 ≤ q ∧ u = p - q) (z : ι → E) :
    ∃ l u : E, ∀ i : ι, l ≤ z i ∧ z i ≤ u := by
  cases nonempty_fintype ι
  choose p q hp hq heq using fun i ↦ hgen (z i)
  refine ⟨-∑ j, q j, ∑ j, p j, fun i ↦ ?_⟩
  have hqi : q i ≤ ∑ j, q j := single_le_sum (fun j _ ↦ hq j) (mem_univ i)
  have hpi : p i ≤ ∑ j, p j := single_le_sum (fun j _ ↦ hp j) (mem_univ i)
  rw [heq i]
  exact ⟨(neg_le_neg hqi).trans (by simpa [sub_eq_add_neg] using add_le_add_left (hp i) (-q i)),
    (sub_le_self (p i) (hq i)).trans hpi⟩

end GeneratingConeBounds

section VectorMajorizationGroup

variable {E : Type*} [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [Module ℝ E] {N : ℕ}

/-- Negation duality between `WeakRUpMajorized` and `WeakLDownMajorized`:
`x ≺_{wR↑} y` with weight `w` if and only if `-y ≺_{wL↓} -x` with weight `w`. -/
theorem weakRUpMajorized_iff_neg {w : Fin N → ℝ} {x y : Fin N → E} :
    WeakRUpMajorized w x y ↔ WeakLDownMajorized w (-y) (-x) := by
  rw [weakRUpMajorized_def, weakLDownMajorized_def]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hmono, hpref⟩ ↦ ⟨hmono.neg, fun n ↦ ?_⟩,
    fun ⟨hanti, hpref⟩ ↦ ⟨fun _ _ hij ↦ neg_le_neg_iff.mp (hanti hij), fun n ↦ ?_⟩⟩
  · simpa only [Pi.neg_apply, smul_neg, sum_neg_distrib, neg_le_neg_iff] using hpref n
  · simpa only [Pi.neg_apply, smul_neg, sum_neg_distrib, neg_le_neg_iff] using hpref n

/-- Negation duality between `RUpMajorized` and `LDownMajorized`:
`x ≺_{R↑} y` with weight `w` if and only if `-y ≺_{L↓} -x` with weight `w`. -/
theorem rupMajorized_iff_neg {w : Fin N → ℝ} {x y : Fin N → E} :
    RUpMajorized w x y ↔ LDownMajorized w (-y) (-x) := by
  rw [rupMajorized_def, ldownMajorized_def, weakRUpMajorized_iff_neg]
  exact and_congr_right fun _ ↦ by
    simp only [Pi.neg_apply, smul_neg, sum_neg_distrib, neg_inj, eq_comm]

variable [IsOrderedModule ℝ E]

/-- Extremal endpoint inequalities under `L↓`-majorization: `y_{N-1} ≤ x_{N-1} ≤ x_0 ≤ y_0`. -/
theorem LDownMajorized.endpoint_le {w : Fin N → ℝ} {x y : Fin N → E} (h : LDownMajorized w x y) :
    y ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ ≤
        x ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ ∧
      x ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ ≤
        x ⟨0, h.isProbWeight.pos_len⟩ ∧
      x ⟨0, h.isProbWeight.pos_len⟩ ≤ y ⟨0, h.isProbWeight.pos_len⟩ := by
  set hN : 0 < N := h.isProbWeight.pos_len
  set first : Fin N := ⟨0, hN⟩
  set last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hx_mid : x last ≤ x first := h.antitone_left (Fin.le_def.mpr (Nat.zero_le _))
  have hx_first : x first ≤ y first := by
    have hIic0 : Iic first = {first} := by
      ext k; simp only [mem_Iic, mem_singleton, Fin.ext_iff, Fin.le_def, first]; omega
    have h0 := h.prefix_sum_le first
    rw [hIic0, sum_singleton, sum_singleton] at h0
    have hw0 : 0 < w first := h.isProbWeight.pos first
    have hscale := smul_le_smul_of_nonneg_left h0 (inv_nonneg.mpr hw0.le)
    rwa [← mul_smul, ← mul_smul, inv_mul_cancel₀ hw0.ne', one_smul, one_smul] at hscale
  have hy_last : y last ≤ x last := by
    have hw_last : 0 < w last := h.isProbWeight.pos last
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | hN2
    · have hfl : last = first := by ext; simp only [last, first]; omega
      have huniv : (univ : Finset (Fin N)) = {first} := by
        ext k; have hk := k.isLt
        simp only [mem_univ, mem_singleton, true_iff, Fin.ext_iff, first]; omega
      have htot := h.sum_eq
      rw [huniv, sum_singleton, sum_singleton] at htot
      have heq : x first = y first := by
        have h1 := congrArg ((w first)⁻¹ • ·) htot
        rwa [← mul_smul, ← mul_smul, inv_mul_cancel₀ (h.isProbWeight.pos first).ne',
          one_smul, one_smul] at h1
      rw [hfl, heq]
    · let penult : Fin N := ⟨N - 2, by omega⟩
      have hsplit : (univ : Finset (Fin N)) = insert last (Iic penult) := by
        ext k; have hk := k.isLt
        simp only [mem_univ, mem_insert, mem_Iic, true_iff, Fin.ext_iff, Fin.le_def, last, penult]
        omega
      have hnotmem : last ∉ Iic penult := by
        simp only [mem_Iic, Fin.le_def, last, penult]; omega
      have htot := h.sum_eq
      rw [hsplit, sum_insert hnotmem, sum_insert hnotmem] at htot
      have hlast_smul : w last • y last ≤ w last • x last := calc
        w last • y last
            ≤ w last • y last + (∑ k ∈ Iic penult, w k • y k - ∑ k ∈ Iic penult, w k • x k) :=
              le_add_of_nonneg_right (sub_nonneg.mpr (h.prefix_sum_le penult))
        _ = w last • y last + ∑ k ∈ Iic penult, w k • y k - ∑ k ∈ Iic penult, w k • x k :=
              (add_sub_assoc _ _ _).symm
        _ = w last • x last + ∑ k ∈ Iic penult, w k • x k - ∑ k ∈ Iic penult, w k • x k := by
              rw [← htot]
        _ = w last • x last := add_sub_cancel_right _ _
      have hscale := smul_le_smul_of_nonneg_left hlast_smul (inv_nonneg.mpr hw_last.le)
      rwa [← mul_smul, ← mul_smul, inv_mul_cancel₀ hw_last.ne', one_smul, one_smul] at hscale
  exact ⟨hy_last, hx_mid, hx_first⟩

/-- Dual extremal endpoint inequalities under `R↑`-majorization: `x_0 ≤ y_0 ≤ y_{N-1} ≤ x_{N-1}`. -/
theorem RUpMajorized.endpoint_le {w : Fin N → ℝ} {x y : Fin N → E} (h : RUpMajorized w x y) :
    x ⟨0, h.isProbWeight.pos_len⟩ ≤ y ⟨0, h.isProbWeight.pos_len⟩ ∧
      y ⟨0, h.isProbWeight.pos_len⟩ ≤
        y ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ ∧
      y ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ ≤
        x ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ := by
  obtain ⟨h1, h2, h3⟩ := (rupMajorized_iff_neg.mp h).endpoint_le
  simp only [Pi.neg_apply, neg_le_neg_iff] at h1 h2 h3
  exact ⟨h3, h2, h1⟩

/-- Three-point witness showing that `LDownMajorized w x y` does not force the right-hand tuple
`y` to be antitone: for `w = (1/3, 1/3, 1/3)`, `x = (x₀, x₀, x₀)`, and
`y = (x₀, x₀ + z, x₀ - z)` with `0 < z`, `LDownMajorized w x y` holds while `y` is not
antitone. -/
theorem ldownMajorized_fin3_not_antitone_right {x₀ z : E} (hz : 0 < z) :
    LDownMajorized (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ![x₀, x₀, x₀] ![x₀, x₀ + z, x₀ - z] ∧
      ¬ Antitone (![x₀, x₀ + z, x₀ - z] : Fin 3 → E) := by
  have hw : IsProbWeight (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) :=
    isProbWeight_def _ |>.mpr ⟨fun _ ↦ by norm_num, by rw [Fin.sum_univ_three]; norm_num⟩
  have hanti_x : Antitone (![x₀, x₀, x₀] : Fin 3 → E) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hsum_eq : ∑ k : Fin 3, (1 / 3 : ℝ) • (![x₀, x₀, x₀] : Fin 3 → E) k =
      ∑ k : Fin 3, (1 / 3 : ℝ) • (![x₀, x₀ + z, x₀ - z] : Fin 3 → E) k := by
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [smul_add, smul_sub]; abel
  refine ⟨ldownMajorized_def _ _ _ |>.mpr
    ⟨weakLDownMajorized_def _ _ _ |>.mpr ⟨hw, hanti_x, fun n ↦ ?_⟩, hsum_eq⟩, fun hanti_y ↦ ?_⟩
  · fin_cases n <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · rw [show Iic (0 : Fin 3) = {0} by decide, sum_singleton, sum_singleton]
      simp
    · rw [show Iic (1 : Fin 3) = {0, 1} by decide, sum_pair (by decide), sum_pair (by decide)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_add, ← add_assoc]
      exact le_add_of_nonneg_right (smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) hz.le)
    · rw [show Iic (2 : Fin 3) = univ by decide, hsum_eq]
  · have h01 : (![x₀, x₀ + z, x₀ - z] : Fin 3 → E) 1 ≤
        (![x₀, x₀ + z, x₀ - z] : Fin 3 → E) 0 := hanti_y (by decide)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    exact (not_le_of_gt hz) (by simpa using add_le_add_right h01 (-x₀))

/-- Dual three-point witness showing that `RUpMajorized w x y` does not force the left-hand tuple
`x` to be monotone: for `w = (1/3, 1/3, 1/3)`, `x = (x₀, x₀ - z, x₀ + z)`, and
`y = (x₀, x₀, x₀)` with `0 < z`, `RUpMajorized w x y` holds while `x` is not monotone. -/
theorem rupMajorized_fin3_not_monotone_left {x₀ z : E} (hz : 0 < z) :
    RUpMajorized (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ![x₀, x₀ - z, x₀ + z] ![x₀, x₀, x₀] ∧
      ¬ Monotone (![x₀, x₀ - z, x₀ + z] : Fin 3 → E) := by
  obtain ⟨hmaj, hnotanti⟩ := ldownMajorized_fin3_not_antitone_right (x₀ := -x₀) hz
  have hnegx : -(![x₀, x₀ - z, x₀ + z] : Fin 3 → E) = ![-x₀, -x₀ + z, -x₀ - z] := by
    ext i; fin_cases i <;> simp [sub_eq_add_neg]; all_goals abel
  have hnegy : -(![x₀, x₀, x₀] : Fin 3 → E) = ![-x₀, -x₀, -x₀] := by
    ext i; fin_cases i <;> simp
  refine ⟨rupMajorized_iff_neg.mpr ?_, fun hmono ↦ hnotanti ?_⟩
  · simpa only [hnegx, hnegy] using hmaj
  · rw [← hnegx]
    exact hmono.neg

omit [IsOrderedAddMonoid E] in
private lemma exists_augmented_ldownMajorized_at {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) {c : E}
    (hc : c ≤ x ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩) :
    let w' : Fin (N + 1) → ℝ := Fin.snoc ((1 / 2 : ℝ) • w) (1 / 2)
    let x' : Fin (N + 1) → E := Fin.snoc x c
    let y' : Fin (N + 1) → E := Fin.snoc y (c - (∑ k, w k • y k - ∑ k, w k • x k))
    (∀ k : Fin N, x' k.castSucc = x k ∧ y' k.castSucc = y k ∧ w' k.castSucc = (1 / 2) * w k) ∧
      LDownMajorized w' x' y' := by
  intro w' x' y'
  set hN : 0 < N := h.isProbWeight.pos_len
  set last : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hw' : IsProbWeight w' := isProbWeight_def w' |>.mpr ⟨fun i ↦ by
    induction i using Fin.lastCases with
    | last => simp [w']
    | cast k =>
      simp only [w', Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
      exact mul_pos (by norm_num) (h.isProbWeight.pos k), by
    rw [Fin.sum_univ_castSucc]
    simp only [w', Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul, ← mul_sum,
      h.isProbWeight.sum_eq_one]
    norm_num⟩
  have hx'_anti : Antitone x' := fun i j hij ↦ by
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact le_rfl
      | cast k =>
        have hlt := k.isLt
        simp only [Fin.le_def, Fin.val_last, Fin.val_castSucc] at hij; omega
    | cast k₁ =>
      induction j using Fin.lastCases with
      | last =>
        have hk₁ := k₁.isLt
        simp only [x', Fin.snoc_castSucc, Fin.snoc_last]
        exact hc.trans (h.antitone_left (Fin.le_def.mpr (by simp only [last]; omega)))
      | cast k₂ =>
        simp only [x', Fin.snoc_castSucc]
        exact h.antitone_left (Fin.castSucc_le_castSucc_iff.mp hij)
  have htot : ∑ i : Fin (N + 1), w' i • x' i = ∑ i : Fin (N + 1), w' i • y' i := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [w', x', y', Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_smul, ← smul_sum, smul_sub]; abel
  refine ⟨fun k ↦ by simp [w', x', y'], ldownMajorized_def _ _ _ |>.mpr
    ⟨weakLDownMajorized_def _ _ _ |>.mpr ⟨hw', hx'_anti, fun m ↦ ?_⟩, htot⟩⟩
  induction m using Fin.lastCases with
  | last =>
    have hIic : Iic (Fin.last N) = univ := by ext i; simp [Fin.le_last]
    rw [hIic, htot]
  | cast n =>
    have hIic : Iic n.castSucc = (Iic n).map Fin.castSuccEmb := by
      ext i
      rw [mem_Iic, Finset.mem_map]
      refine ⟨fun hi ↦ ⟨⟨i.val, lt_of_le_of_lt (Fin.le_def.mp hi) n.isLt⟩,
        mem_Iic.mpr (Fin.le_def.mpr (Fin.le_def.mp hi)), rfl⟩, ?_⟩
      rintro ⟨k, hk, rfl⟩
      exact Fin.castSucc_le_castSucc_iff.mpr (mem_Iic.mp hk)
    rw [hIic, sum_map, sum_map]
    simp only [Fin.castSuccEmb_apply, w', x', y', Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]
    simp_rw [mul_smul, ← smul_sum]
    exact smul_le_smul_of_nonneg_left (h.prefix_sum_le n) (by norm_num)

omit [IsOrderedAddMonoid E] in
/-- Augmentation from `WeakLDownMajorized` on `Fin N` to `LDownMajorized` on `Fin (N + 1)`,
preserving the initial `N` points and halving the initial weights. -/
theorem WeakLDownMajorized.exists_augmented_ldownMajorized {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, x' k.castSucc = x k ∧ y' k.castSucc = y k ∧ w' k.castSucc = (1 / 2) * w k) ∧
      LDownMajorized w' x' y' := by
  obtain ⟨hext, hmaj⟩ := exists_augmented_ldownMajorized_at h le_rfl
  exact ⟨_, _, _, hext, hmaj⟩

/-- Generating-cone refinement of `WeakLDownMajorized` augmentation: when `E` is spanned by its
positive cone, the appended right-hand point `y' (Fin.last N)` can simultaneously be chosen
below `y_{N-1}` (so that `Antitone y` upgrades to `Antitone y'`). -/
theorem WeakLDownMajorized.exists_augmented_ldownMajorized_of_generating_cone
    (hgen : ∀ u : E, ∃ p q : E, 0 ≤ p ∧ 0 ≤ q ∧ u = p - q) {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakLDownMajorized w x y) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, x' k.castSucc = x k ∧ y' k.castSucc = y k ∧ w' k.castSucc = (1 / 2) * w k) ∧
      y' (Fin.last N) ≤ y ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ ∧
      LDownMajorized w' x' y' := by
  set last : Fin N := ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩
  obtain ⟨c, _, hcb⟩ := exists_lower_upper_bound_of_generating_cone hgen ![x last, y last]
  obtain ⟨hext, hmaj⟩ := exists_augmented_ldownMajorized_at h (hcb 0).1
  refine ⟨_, _, _, hext, ?_, hmaj⟩
  simp only [Fin.snoc_last]
  exact (sub_le_self c (sub_nonneg.mpr h.total_sum_le)).trans (hcb 1).1

/-- Generating-cone refinement of `WeakRUpMajorized` augmentation: when `E` is spanned by its
positive cone, the appended left-hand point `x' (Fin.last N)` can simultaneously be chosen
above `x_{N-1}` (so that `Monotone x` upgrades to `Monotone x'`). -/
theorem WeakRUpMajorized.exists_augmented_rupMajorized_of_generating_cone
    (hgen : ∀ u : E, ∃ p q : E, 0 ≤ p ∧ 0 ≤ q ∧ u = p - q) {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, x' k.castSucc = x k ∧ y' k.castSucc = y k ∧ w' k.castSucc = (1 / 2) * w k) ∧
      x ⟨N - 1, Nat.sub_lt h.isProbWeight.pos_len Nat.one_pos⟩ ≤ x' (Fin.last N) ∧
      RUpMajorized w' x' y' := by
  obtain ⟨w', u', v', hext, hlast, hmaj⟩ :=
    (weakRUpMajorized_iff_neg.mp h).exists_augmented_ldownMajorized_of_generating_cone hgen
  refine ⟨w', -v', -u', fun k ↦ ?_, ?_, ?_⟩
  · obtain ⟨hu, hv, hw⟩ := hext k
    exact ⟨by simp [hv], by simp [hu], hw⟩
  · simp only [Pi.neg_apply] at hlast ⊢
    exact le_neg.mp hlast
  · rw [rupMajorized_iff_neg]
    simpa only [neg_neg] using hmaj

/-- Augmentation from `WeakRUpMajorized` on `Fin N` to `RUpMajorized` on `Fin (N + 1)`,
preserving the initial `N` points and halving the initial weights. -/
theorem WeakRUpMajorized.exists_augmented_rupMajorized {w : Fin N → ℝ} {x y : Fin N → E}
    (h : WeakRUpMajorized w x y) :
    ∃ (w' : Fin (N + 1) → ℝ) (x' y' : Fin (N + 1) → E),
      (∀ k : Fin N, x' k.castSucc = x k ∧ y' k.castSucc = y k ∧ w' k.castSucc = (1 / 2) * w k) ∧
      RUpMajorized w' x' y' := by
  obtain ⟨w', u', v', hext, hmaj⟩ := (weakRUpMajorized_iff_neg.mp h).exists_augmented_ldownMajorized
  refine ⟨w', -v', -u', fun k ↦ ?_, ?_⟩
  · obtain ⟨hu, hv, hw⟩ := hext k
    exact ⟨by simp [hv], by simp [hu], hw⟩
  · rw [rupMajorized_iff_neg]
    simpa only [neg_neg] using hmaj

end VectorMajorizationGroup

/-! ### 4. Cone-ordered continuous linear operators -/

section OperatorConeOrder

section Monoid

variable {E F : Type*} [TopologicalSpace E] [AddCommMonoid E] [PartialOrder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommMonoid F] [PartialOrder F] [Module ℝ F]

/-- Positive-cone order on continuous linear maps: `L₁ ≤_+ L₂` when `L₁ v ≤ L₂ v` for every
nonnegative vector `0 ≤ v`. -/
def OperatorConeLe (L₁ L₂ : E →L[ℝ] F) : Prop := ∀ ⦃v : E⦄, 0 ≤ v → L₁ v ≤ L₂ v

theorem operatorConeLe_def (L₁ L₂ : E →L[ℝ] F) :
    OperatorConeLe L₁ L₂ ↔ ∀ ⦃v : E⦄, 0 ≤ v → L₁ v ≤ L₂ v := by rw [OperatorConeLe]

@[simp, grind =]
theorem operatorConeLe_iff {L₁ L₂ : E →L[ℝ] F} :
    OperatorConeLe L₁ L₂ ↔ ∀ ⦃v : E⦄, 0 ≤ v → L₁ v ≤ L₂ v := operatorConeLe_def L₁ L₂

namespace OperatorConeLe
theorem refl (L : E →L[ℝ] F) : OperatorConeLe L L :=
  operatorConeLe_def L L |>.mpr fun _ _ ↦ le_rfl
@[trans]
theorem trans {L₁ L₂ L₃ : E →L[ℝ] F} (h₁₂ : OperatorConeLe L₁ L₂) (h₂₃ : OperatorConeLe L₂ L₃) :
    OperatorConeLe L₁ L₃ :=
  operatorConeLe_def L₁ L₃ |>.mpr fun _ hv ↦
    (operatorConeLe_def L₁ L₂ |>.mp h₁₂ hv).trans (operatorConeLe_def L₂ L₃ |>.mp h₂₃ hv)
theorem smul [ContinuousConstSMul ℝ F] [IsOrderedModule ℝ F] {L₁ L₂ : E →L[ℝ] F}
    (h : OperatorConeLe L₁ L₂) {c : ℝ} (hc : 0 ≤ c) : OperatorConeLe (c • L₁) (c • L₂) :=
  operatorConeLe_def _ _ |>.mpr fun _ hv ↦
    smul_le_smul_of_nonneg_left (operatorConeLe_def L₁ L₂ |>.mp h hv) hc
end OperatorConeLe

/-- Positivity of a continuous linear map (`L ≥ 0` on the positive cone): `0 ≤ L v` whenever
`0 ≤ v`. -/
def IsPositiveCLM (L : E →L[ℝ] F) : Prop := ∀ ⦃v : E⦄, 0 ≤ v → 0 ≤ L v

theorem isPositiveCLM_def (L : E →L[ℝ] F) :
    IsPositiveCLM L ↔ ∀ ⦃v : E⦄, 0 ≤ v → 0 ≤ L v := by rw [IsPositiveCLM]

@[simp, grind =]
theorem isPositiveCLM_iff {L : E →L[ℝ] F} :
    IsPositiveCLM L ↔ ∀ ⦃v : E⦄, 0 ≤ v → 0 ≤ L v := isPositiveCLM_def L

@[grind =]
theorem operatorConeLe_zero_iff {L : E →L[ℝ] F} : OperatorConeLe 0 L ↔ IsPositiveCLM L := by
  simp only [operatorConeLe_iff, isPositiveCLM_iff, zero_apply]

theorem isPositiveCLM_zero : IsPositiveCLM (0 : E →L[ℝ] F) :=
  isPositiveCLM_def 0 |>.mpr fun _ _ ↦ le_rfl

theorem IsPositiveCLM.add [ContinuousAdd F] [IsOrderedAddMonoid F] {L₁ L₂ : E →L[ℝ] F}
    (h₁ : IsPositiveCLM L₁) (h₂ : IsPositiveCLM L₂) : IsPositiveCLM (L₁ + L₂) :=
  isPositiveCLM_def _ |>.mpr fun _ hv ↦
    add_nonneg (isPositiveCLM_def L₁ |>.mp h₁ hv) (isPositiveCLM_def L₂ |>.mp h₂ hv)

theorem IsPositiveCLM.smul [ContinuousConstSMul ℝ F] [IsOrderedModule ℝ F] {L : E →L[ℝ] F}
    (h : IsPositiveCLM L) {c : ℝ} (hc : 0 ≤ c) : IsPositiveCLM (c • L) :=
  isPositiveCLM_def _ |>.mpr fun _ hv ↦ smul_nonneg hc (isPositiveCLM_def L |>.mp h hv)

end Monoid

section Group

variable {E F : Type*} [TopologicalSpace E] [AddCommGroup E] [PartialOrder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [IsTopologicalAddGroup F] [PartialOrder F]
  [IsOrderedAddMonoid F] [Module ℝ F]

/-- `L₁` is dominated by `L₂` on the positive cone if and only if `L₂ - L₁` is a positive
continuous linear map. -/
theorem operatorConeLe_iff_sub_nonneg {L₁ L₂ : E →L[ℝ] F} :
    OperatorConeLe L₁ L₂ ↔ IsPositiveCLM (L₂ - L₁) := by
  simp only [operatorConeLe_iff, isPositiveCLM_iff, sub_apply, sub_nonneg]

end Group

end OperatorConeOrder

/-! ### 5. Vector-valued `ω`-convexity and positive-functional characterization -/

section OmegaConvexity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommGroup F] [PartialOrder F] [Module ℝ F]

/-- **Vector-valued `ω`-convexity**: `C ⊆ E` is convex and
`Φ ((1 - t) • x + t • y) ≤ (1 - t) • Φ x + t • Φ y - (t * (1 - t)) • ω ‖x - y‖`
holds for all `x, y ∈ C` and `t ∈ (0, 1)`. -/
def OmegaConvexOn (C : Set E) (ω : ℝ → F) (Φ : E → F) : Prop :=
  Convex ℝ C ∧ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
    Φ ((1 - t) • x + t • y) ≤ (1 - t) • Φ x + t • Φ y - (t * (1 - t)) • ω ‖x - y‖

theorem omegaConvexOn_def (C : Set E) (ω : ℝ → F) (Φ : E → F) :
    OmegaConvexOn C ω Φ ↔ Convex ℝ C ∧
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        Φ ((1 - t) • x + t • y) ≤ (1 - t) • Φ x + t • Φ y - (t * (1 - t)) • ω ‖x - y‖ := by
  rw [OmegaConvexOn]

@[simp, grind =]
theorem omegaConvexOn_iff {C : Set E} {ω : ℝ → F} {Φ : E → F} :
    OmegaConvexOn C ω Φ ↔ Convex ℝ C ∧
      ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t < 1 →
        Φ ((1 - t) • x + t • y) ≤ (1 - t) • Φ x + t • Φ y - (t * (1 - t)) • ω ‖x - y‖ :=
  omegaConvexOn_def C ω Φ

/-- **Vector-valued `ω`-concavity**: `-Φ` is `ω`-convex on `C`. -/
def OmegaConcaveOn (C : Set E) (ω : ℝ → F) (Φ : E → F) : Prop := OmegaConvexOn C ω (-Φ)

theorem omegaConcaveOn_def (C : Set E) (ω : ℝ → F) (Φ : E → F) :
    OmegaConcaveOn C ω Φ ↔ OmegaConvexOn C ω (-Φ) := by rw [OmegaConcaveOn]

@[simp, grind =]
theorem omegaConcaveOn_iff {C : Set E} {ω : ℝ → F} {Φ : E → F} :
    OmegaConcaveOn C ω Φ ↔ OmegaConvexOn C ω (-Φ) := omegaConcaveOn_def C ω Φ

/-- **Uniform convexity with modulus `ω`**: `Φ` is `ω`-convex on `C`, `ω 0 = 0`, and
`0 < ω r` for every `r > 0`. -/
def UniformlyConvexModulusOn (C : Set E) (ω : ℝ → F) (Φ : E → F) : Prop :=
  OmegaConvexOn C ω Φ ∧ ω 0 = 0 ∧ ∀ ⦃r : ℝ⦄, 0 < r → 0 < ω r

theorem uniformlyConvexModulusOn_def (C : Set E) (ω : ℝ → F) (Φ : E → F) :
    UniformlyConvexModulusOn C ω Φ ↔
      OmegaConvexOn C ω Φ ∧ ω 0 = 0 ∧ ∀ ⦃r : ℝ⦄, 0 < r → 0 < ω r := by
  rw [UniformlyConvexModulusOn]

@[simp, grind =]
theorem uniformlyConvexModulusOn_iff {C : Set E} {ω : ℝ → F} {Φ : E → F} :
    UniformlyConvexModulusOn C ω Φ ↔
      OmegaConvexOn C ω Φ ∧ ω 0 = 0 ∧ ∀ ⦃r : ℝ⦄, 0 < r → 0 < ω r :=
  uniformlyConvexModulusOn_def C ω Φ

/-- **Uniform concavity with modulus `ω`**: `-Φ` is uniformly convex on `C` with modulus `ω`. -/
def UniformlyConcaveModulusOn (C : Set E) (ω : ℝ → F) (Φ : E → F) : Prop :=
  UniformlyConvexModulusOn C ω (-Φ)

theorem uniformlyConcaveModulusOn_def (C : Set E) (ω : ℝ → F) (Φ : E → F) :
    UniformlyConcaveModulusOn C ω Φ ↔ UniformlyConvexModulusOn C ω (-Φ) := by
  rw [UniformlyConcaveModulusOn]

@[simp, grind =]
theorem uniformlyConcaveModulusOn_iff {C : Set E} {ω : ℝ → F} {Φ : E → F} :
    UniformlyConcaveModulusOn C ω Φ ↔ UniformlyConvexModulusOn C ω (-Φ) :=
  uniformlyConcaveModulusOn_def C ω Φ

namespace OmegaConvexOn

theorem convex {C : Set E} {ω : ℝ → F} {Φ : E → F} (h : OmegaConvexOn C ω Φ) : Convex ℝ C :=
  (omegaConvexOn_def C ω Φ |>.mp h).1

theorem ineq {C : Set E} {ω : ℝ → F} {Φ : E → F} (h : OmegaConvexOn C ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Φ ((1 - t) • x + t • y) ≤ (1 - t) • Φ x + t • Φ y - (t * (1 - t)) • ω ‖x - y‖ :=
  (omegaConvexOn_def C ω Φ |>.mp h).2 hx hy ht0 ht1

theorem subset {C D : Set E} {ω : ℝ → F} {Φ : E → F} (h : OmegaConvexOn C ω Φ)
    (hDC : D ⊆ C) (hD : Convex ℝ D) : OmegaConvexOn D ω Φ :=
  omegaConvexOn_def D ω Φ |>.mpr ⟨hD, fun _ hx _ hy _ ht0 ht1 ↦ h.ineq (hDC hx) (hDC hy) ht0 ht1⟩

/-- On a nonempty convex set `C`, any `ω`-convexity modulus satisfies `ω 0 ≤ 0`. -/
theorem omega_zero_nonpos [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]
    {C : Set E} {ω : ℝ → F} {Φ : E → F} (h : OmegaConvexOn C ω Φ) (hC : C.Nonempty) :
    ω 0 ≤ 0 := by
  obtain ⟨x, hx⟩ := hC
  have hineq := h.ineq hx hx (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hcomb : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • x = x := by rw [← add_smul]; norm_num
  have hcombΦ : (1 - (1 / 2 : ℝ)) • Φ x + (1 / 2 : ℝ) • Φ x = Φ x := by rw [← add_smul]; norm_num
  rw [hcomb, hcombΦ, sub_self, norm_zero] at hineq
  have hquarter : ((1 / 2 : ℝ) * (1 - 1 / 2)) • ω 0 ≤ 0 := by
    simpa [sub_eq_add_neg, add_assoc] using add_le_add_left hineq (-Φ x)
  have hscale := smul_le_smul_of_nonneg_left hquarter (by norm_num : (0 : ℝ) ≤ 4)
  rw [← mul_smul] at hscale; norm_num at hscale; exact hscale

/-- Monotonicity in the modulus: if `Φ` is `ω₁`-convex on `C` and `ω₂ r ≤ ω₁ r` for all `r ≥ 0`,
then `Φ` is `ω₂`-convex on `C`. -/
theorem mono_omega [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]
    {C : Set E} {ω₁ ω₂ : ℝ → F} {Φ : E → F} (h : OmegaConvexOn C ω₁ Φ)
    (hω : ∀ r : ℝ, 0 ≤ r → ω₂ r ≤ ω₁ r) : OmegaConvexOn C ω₂ Φ :=
  omegaConvexOn_def C ω₂ Φ |>.mpr ⟨h.convex, fun x hx y hy _ ht0 ht1 ↦
    (h.ineq hx hy ht0 ht1).trans <| sub_le_sub_left
      (smul_le_smul_of_nonneg_left (hω ‖x - y‖ (norm_nonneg _))
        (mul_nonneg ht0.le (sub_nonneg.mpr ht1.le))) _⟩

/-- Every `ω`-convex function with a nonnegative modulus `ω ≥ 0` on `[0, ∞)` is `0`-convex. -/
theorem of_zero_of_nonneg [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]
    {C : Set E} {ω : ℝ → F} {Φ : E → F} (h : OmegaConvexOn C ω Φ)
    (hω : ∀ r : ℝ, 0 ≤ r → 0 ≤ ω r) : OmegaConvexOn C 0 Φ :=
  h.mono_omega hω

end OmegaConvexOn

/-- Equivalence between `OmegaConvexOn C 0 Φ` (zero modulus) and Mathlib's `ConvexOn ℝ C Φ`. -/
theorem omegaConvexOn_zero_iff_convexOn {C : Set E} {Φ : E → F} :
    OmegaConvexOn C 0 Φ ↔ ConvexOn ℝ C Φ := by
  rw [omegaConvexOn_def]
  refine ⟨fun ⟨hC, h⟩ ↦ ⟨hC, fun _ hx _ hy a b ha hb hab ↦ ?_⟩,
    fun ⟨hC, h⟩ ↦ ⟨hC, fun _ hx _ hy t ht0 ht1 ↦ ?_⟩⟩
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · obtain rfl : a = 1 := by linarith
      simp
    · rcases eq_or_lt_of_le ha with rfl | ha_pos
      · obtain rfl : b = 1 := by linarith
        simp
      · have ha_eq : a = 1 - b := by linarith
        subst ha_eq; simpa using h hx hy hb_pos (by linarith)
  · simpa using h hx hy (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)

namespace UniformlyConvexModulusOn

theorem omegaConvexOn {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (h : UniformlyConvexModulusOn C ω Φ) : OmegaConvexOn C ω Φ :=
  (uniformlyConvexModulusOn_def C ω Φ |>.mp h).1

theorem omega_zero {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (h : UniformlyConvexModulusOn C ω Φ) : ω 0 = 0 :=
  (uniformlyConvexModulusOn_def C ω Φ |>.mp h).2.1

theorem omega_pos {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (h : UniformlyConvexModulusOn C ω Φ) {r : ℝ} (hr : 0 < r) : 0 < ω r :=
  (uniformlyConvexModulusOn_def C ω Φ |>.mp h).2.2 hr

/-- Every uniformly convex function satisfies the strict Jensen chord inequality for distinct
points `x ≠ y` in `C` and `t ∈ (0, 1)`. -/
theorem strict_ineq [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]
    {C : Set E} {ω : ℝ → F} {Φ : E → F} (h : UniformlyConvexModulusOn C ω Φ)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    Φ ((1 - t) • x + t • y) < (1 - t) • Φ x + t • Φ y := by
  have hpos_term : 0 < (t * (1 - t)) • ω ‖x - y‖ := by
    have := PosSMulMono.toPosSMulStrictMono (α := ℝ) (β := F)
    exact smul_pos (mul_pos ht0 (sub_pos.mpr ht1)) (h.omega_pos (norm_sub_pos_iff.mpr hxy))
  exact (h.omegaConvexOn.ineq hx hy ht0 ht1).trans_lt (sub_lt_self _ hpos_term)

/-- Every uniformly convex function on `C` is strictly convex (`StrictConvexOn ℝ C Φ`). -/
theorem strictConvexOn [IsOrderedAddMonoid F] [IsOrderedModule ℝ F]
    {C : Set E} {ω : ℝ → F} {Φ : E → F} (h : UniformlyConvexModulusOn C ω Φ) :
    StrictConvexOn ℝ C Φ :=
  ⟨h.omegaConvexOn.convex, fun _ hx _ hy hxy a b ha hb hab ↦ by
    have ha_eq : a = 1 - b := by linarith
    subst ha_eq; exact h.strict_ineq hx hy hxy hb (by linarith [ha, hab])⟩

end UniformlyConvexModulusOn

/-- Non-vacuity witness for `UniformlyConvexModulusOn`: the quadratic function `x ↦ x ^ 2` is
uniformly convex on `Set.univ` with modulus `r ↦ r ^ 2`. -/
theorem uniformlyConvexModulusOn_sq_real :
    UniformlyConvexModulusOn Set.univ (fun r : ℝ ↦ r ^ 2) (fun x : ℝ ↦ x ^ 2) := by
  refine uniformlyConvexModulusOn_def _ _ _ |>.mpr
    ⟨omegaConvexOn_def _ _ _ |>.mpr ⟨convex_univ, fun x _ y _ t _ _ ↦ ?_⟩,
      by norm_num, fun _ hr ↦ sq_pos_of_pos hr⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

/-- Non-vacuity witness for `UniformlyConcaveModulusOn`: `x ↦ -(x ^ 2)` is uniformly concave on
`Set.univ` with modulus `r ↦ r ^ 2`. -/
theorem uniformlyConcaveModulusOn_neg_sq_real :
    UniformlyConcaveModulusOn Set.univ (fun r : ℝ ↦ r ^ 2) (fun x : ℝ ↦ -(x ^ 2)) := by
  rw [uniformlyConcaveModulusOn_def]
  have hneg : -(fun x : ℝ ↦ -(x ^ 2)) = (fun x : ℝ ↦ x ^ 2) := by ext x; simp
  rw [hneg]
  exact uniformlyConvexModulusOn_sq_real

end OmegaConvexity

section HahnBanachPositiveDual

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

/-- **Positive-dual characterization of order in an ordered normed space**: in a real normed
space `F` whose positive cone `{z | 0 ≤ z}` is closed (`OrderClosedTopology F`), `u ≤ v` holds
if and only if `w u ≤ w v` holds for every positive continuous linear functional
`w : F →L[ℝ] ℝ`. -/
theorem le_iff_forall_isPositiveCLM {u v : F} :
    u ≤ v ↔ ∀ w : F →L[ℝ] ℝ, IsPositiveCLM w → w u ≤ w v := by
  refine ⟨fun huv w hw ↦ ?_, fun h ↦ ?_⟩
  · have hsub : 0 ≤ w (v - u) := isPositiveCLM_def w |>.mp hw (sub_nonneg.mpr huv)
    rwa [map_sub, sub_nonneg] at hsub
  · by_contra huv
    let K : ProperCone ℝ F :=
      { carrier := Set.Ici (0 : F)
        add_mem' := fun ha hb ↦ add_nonneg ha hb
        zero_mem' := le_rfl
        smul_mem' := fun c _ hz ↦ smul_nonneg c.2 hz
        isClosed' := isClosed_Ici }
    have hnotmem : v - u ∉ (K : Set F) := fun hmem ↦ huv (sub_nonneg.mp hmem)
    obtain ⟨w, hwK, hw_neg⟩ := K.hyperplane_separation_point hnotmem
    have hw_pos : IsPositiveCLM w := isPositiveCLM_def w |>.mpr fun z hz ↦ hwK z hz
    have hw_le : w u ≤ w v := h w hw_pos
    rw [map_sub, sub_lt_zero] at hw_neg
    exact (not_le_of_gt hw_neg) hw_le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Scalarization of vector-valued `ω`-convexity**: `Φ : E → F` is `ω`-convex on `C` if and
only if `w ∘ Φ : E → ℝ` is `(w ∘ ω)`-convex on `C` for every positive continuous linear
functional `w : F →L[ℝ] ℝ`. -/
theorem omegaConvexOn_iff_forall_isPositiveCLM {C : Set E} {ω : ℝ → F} {Φ : E → F} :
    OmegaConvexOn C ω Φ ↔
      ∀ w : F →L[ℝ] ℝ, IsPositiveCLM w → OmegaConvexOn C (w ∘ ω) (w ∘ Φ) := by
  refine ⟨fun hΦ w hw ↦ omegaConvexOn_def _ _ _ |>.mpr ⟨hΦ.convex, fun x hx y hy t ht0 ht1 ↦ ?_⟩,
    fun h ↦ omegaConvexOn_def _ _ _ |>.mpr ⟨(h 0 isPositiveCLM_zero).convex,
      fun x hx y hy t ht0 ht1 ↦ ?_⟩⟩
  · have hle := le_iff_forall_isPositiveCLM.mp (hΦ.ineq hx hy ht0 ht1) w hw
    simpa only [comp_apply, map_sub, map_add, map_smul] using hle
  · refine le_iff_forall_isPositiveCLM.mpr fun w hw ↦ ?_
    simpa only [comp_apply, map_sub, map_add, map_smul] using (h w hw).ineq hx hy ht0 ht1

end HahnBanachPositiveDual

/-! ### 6. Gâteaux differentiability, subgradient inequality, and monotonicity criteria -/

section GateauxCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Φ : E → F` is **Gâteaux differentiable on `C`** over `ℝ` when it is Gâteaux differentiable
(via canonical `_root_.GateauxDifferentiableAt ℝ`) at every point `a ∈ C`. -/
def GateauxDifferentiableOn (Φ : E → F) (C : Set E) : Prop :=
  ∀ a ∈ C, _root_.GateauxDifferentiableAt ℝ Φ a

theorem gateauxDifferentiableOn_def (Φ : E → F) (C : Set E) :
    GateauxDifferentiableOn Φ C ↔ ∀ a ∈ C, _root_.GateauxDifferentiableAt ℝ Φ a := by
  rw [GateauxDifferentiableOn]

@[simp, grind =]
theorem gateauxDifferentiableOn_iff {Φ : E → F} {C : Set E} :
    GateauxDifferentiableOn Φ C ↔ ∀ a ∈ C, _root_.GateauxDifferentiableAt ℝ Φ a :=
  gateauxDifferentiableOn_def Φ C

/-- Fréchet differentiability on an open set `C` implies Gâteaux differentiability on `C`. -/
theorem gateauxDifferentiableOn_of_differentiableOn {Φ : E → F} {C : Set E}
    (h : DifferentiableOn ℝ Φ C) (hC : IsOpen C) : GateauxDifferentiableOn Φ C :=
  gateauxDifferentiableOn_def Φ C |>.mpr fun _ ha ↦
    (h.differentiableAt (hC.mem_nhds ha)).gateauxDifferentiableAt

theorem GateauxDifferentiableOn.mono {Φ : E → F} {C D : Set E}
    (h : GateauxDifferentiableOn Φ C) (hDC : D ⊆ C) : GateauxDifferentiableOn Φ D :=
  gateauxDifferentiableOn_def Φ D |>.mpr fun a ha ↦
    gateauxDifferentiableOn_def Φ C |>.mp h a (hDC ha)

@[grind =]
theorem gateauxDifferentiableAt_neg_iff {Φ : E → F} {a : E} :
    _root_.GateauxDifferentiableAt ℝ (-Φ) a ↔ _root_.GateauxDifferentiableAt ℝ Φ a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hneg := _root_.GateauxDifferentiableAt.neg (f := -Φ) h
    have heq : (fun y ↦ -((-Φ) y)) = Φ := by ext y; simp
    rwa [heq] at hneg
  · exact _root_.GateauxDifferentiableAt.neg h

@[grind =]
theorem gateauxDifferentiableOn_neg_iff {Φ : E → F} {C : Set E} :
    GateauxDifferentiableOn (-Φ) C ↔ GateauxDifferentiableOn Φ C := by
  simp only [gateauxDifferentiableOn_iff, gateauxDifferentiableAt_neg_iff]

end GateauxCalculus

section IsotoneGateauxDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [PartialOrder E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]

/-- **Isotone Gâteaux differential on `C`**: for all `x, y ∈ C` with `x ≤ y`,
`_root_.gateauxDeriv ℝ Φ x ≤_+ _root_.gateauxDeriv ℝ Φ y` in the positive operator cone. -/
def IsIsotoneDerivOn (Φ : E → F) (C : Set E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → x ≤ y →
    OperatorConeLe (_root_.gateauxDeriv ℝ Φ x) (_root_.gateauxDeriv ℝ Φ y)

theorem isIsotoneDerivOn_def (Φ : E → F) (C : Set E) :
    IsIsotoneDerivOn Φ C ↔ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → x ≤ y →
      OperatorConeLe (_root_.gateauxDeriv ℝ Φ x) (_root_.gateauxDeriv ℝ Φ y) := by
  rw [IsIsotoneDerivOn]

@[simp, grind =]
theorem isIsotoneDerivOn_iff {Φ : E → F} {C : Set E} :
    IsIsotoneDerivOn Φ C ↔ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → x ≤ y →
      OperatorConeLe (_root_.gateauxDeriv ℝ Φ x) (_root_.gateauxDeriv ℝ Φ y) :=
  isIsotoneDerivOn_def Φ C

/-- **Antitone Gâteaux differential on `C`**: for all `x, y ∈ C` with `x ≤ y`,
`_root_.gateauxDeriv ℝ Φ y ≤_+ _root_.gateauxDeriv ℝ Φ x` in the positive operator cone. -/
def IsAntitoneDerivOn (Φ : E → F) (C : Set E) : Prop :=
  ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → x ≤ y →
    OperatorConeLe (_root_.gateauxDeriv ℝ Φ y) (_root_.gateauxDeriv ℝ Φ x)

theorem isAntitoneDerivOn_def (Φ : E → F) (C : Set E) :
    IsAntitoneDerivOn Φ C ↔ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → x ≤ y →
      OperatorConeLe (_root_.gateauxDeriv ℝ Φ y) (_root_.gateauxDeriv ℝ Φ x) := by
  rw [IsAntitoneDerivOn]

@[simp, grind =]
theorem isAntitoneDerivOn_iff {Φ : E → F} {C : Set E} :
    IsAntitoneDerivOn Φ C ↔ ∀ ⦃x : E⦄, x ∈ C → ∀ ⦃y : E⦄, y ∈ C → x ≤ y →
      OperatorConeLe (_root_.gateauxDeriv ℝ Φ y) (_root_.gateauxDeriv ℝ Φ x) :=
  isAntitoneDerivOn_def Φ C

theorem IsIsotoneDerivOn.mono {Φ : E → F} {C D : Set E}
    (h : IsIsotoneDerivOn Φ C) (hDC : D ⊆ C) : IsIsotoneDerivOn Φ D :=
  isIsotoneDerivOn_def Φ D |>.mpr fun _ hx _ hy hxy ↦
    isIsotoneDerivOn_def Φ C |>.mp h (hDC hx) (hDC hy) hxy

theorem IsAntitoneDerivOn.mono {Φ : E → F} {C D : Set E}
    (h : IsAntitoneDerivOn Φ C) (hDC : D ⊆ C) : IsAntitoneDerivOn Φ D :=
  isAntitoneDerivOn_def Φ D |>.mpr fun _ hx _ hy hxy ↦
    isAntitoneDerivOn_def Φ C |>.mp h (hDC hx) (hDC hy) hxy

@[grind =]
theorem isIsotoneDerivOn_neg_iff [IsOrderedAddMonoid F] {Φ : E → F} {C : Set E} :
    IsIsotoneDerivOn (-Φ) C ↔ IsAntitoneDerivOn Φ C := by
  simp only [isIsotoneDerivOn_iff, isAntitoneDerivOn_iff, show ∀ a : E,
      _root_.gateauxDeriv ℝ (-Φ) a = -_root_.gateauxDeriv ℝ Φ a from fun a ↦
    _root_.gateauxDeriv_neg (𝕜 := ℝ) Φ a, operatorConeLe_iff, neg_apply, neg_le_neg_iff]

@[grind =]
theorem isAntitoneDerivOn_neg_iff [IsOrderedAddMonoid F] {Φ : E → F} {C : Set E} :
    IsAntitoneDerivOn (-Φ) C ↔ IsIsotoneDerivOn Φ C := by
  rw [← isIsotoneDerivOn_neg_iff, neg_neg]

end IsotoneGateauxDeriv

section SubgradientAndMonotonicity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
  [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] [OrderClosedTopology F]

private lemma eventually_add_smul_mem_intrinsicInterior {C : Set E} {a v : E}
    (ha : a ∈ intrinsicInterior ℝ C) (hv : v ∈ (affineSpan ℝ C).direction) :
    ∀ᶠ t : ℝ in 𝓝 0, a + t • v ∈ intrinsicInterior ℝ C := by
  obtain ⟨aA, haA_int, rfl⟩ := mem_intrinsicInterior.mp ha
  let γ : ℝ → affineSpan ℝ C := fun t ↦
    ⟨(aA : E) + t • v, by
      rw [add_comm]
      exact AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hv) aA.2⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk (by fun_prop) _
  have hγ0 : γ 0 ∈ interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) := by simpa [γ] using haA_int
  filter_upwards [hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hγ0)] with t ht
  exact mem_intrinsicInterior.mpr ⟨γ t, ht, rfl⟩

private lemma hasLineDerivAt_add_omega_le_sub {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (hΦ : OmegaConvexOn C ω Φ) {a x : E} (ha : a ∈ C) (hx : x ∈ C) {f' : F}
    (hderiv : HasLineDerivAt ℝ Φ f' a (x - a)) :
    f' + ω ‖x - a‖ ≤ Φ x - Φ a := by
  have hcont_rhs : Continuous (fun t : ℝ ↦ Φ x - Φ a - (1 - t) • ω ‖x - a‖) := by fun_prop
  have hlim_rhs : Tendsto (fun t : ℝ ↦ Φ x - Φ a - (1 - t) • ω ‖x - a‖)
      (𝓝[>] 0) (𝓝 (Φ x - Φ a - ω ‖x - a‖)) := by
    have h0 := hcont_rhs.tendsto 0
    rw [sub_zero, one_smul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (Φ (a + t • (x - a)) - Φ a) ≤ Φ x - Φ a - (1 - t) • ω ‖x - a‖ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
    have hseg : a + t • (x - a) = (1 - t) • a + t • x := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hineq := hΦ.ineq ha hx ht0 ht1
    rw [← hseg, norm_sub_rev] at hineq
    have hdiff_ineq : Φ (a + t • (x - a)) - Φ a ≤
        t • (Φ x - Φ a - (1 - t) • ω ‖x - a‖) := by
      refine (sub_le_sub_right hineq (Φ a)).trans_eq ?_
      rw [sub_smul, one_smul, mul_smul, smul_sub, smul_sub]; abel
    have hscale := smul_le_smul_of_nonneg_left hdiff_ineq (inv_nonneg.mpr ht0.le)
    rwa [← mul_smul, inv_mul_cancel₀ ht0.ne', one_smul] at hscale
  have hle : f' ≤ Φ x - Φ a - ω ‖x - a‖ :=
    le_of_tendsto_of_tendsto hderiv.tendsto_slope_zero_right hlim_rhs hev
  calc f' + ω ‖x - a‖ ≤ (Φ x - Φ a - ω ‖x - a‖) + ω ‖x - a‖ := by gcongr
    _ = Φ x - Φ a := sub_add_cancel _ _

/-- Perturbed gradient inequality for `ω`-convex Gâteaux-differentiable maps: if `Φ` is
`ω`-convex and Gâteaux differentiable on `C`, then for all `a, x ∈ C`,
`_root_.gateauxDeriv ℝ Φ a (x - a) + ω ‖x - a‖ ≤ Φ x - Φ a`. -/
theorem OmegaConvexOn.gateauxDeriv_add_omega_le_sub {C : Set E} {ω : ℝ → F} {Φ : E → F}
    (hΦ : OmegaConvexOn C ω Φ) (hdiff : GateauxDifferentiableOn Φ C)
    {a x : E} (ha : a ∈ C) (hx : x ∈ C) :
    _root_.gateauxDeriv ℝ Φ a (x - a) + ω ‖x - a‖ ≤ Φ x - Φ a := by
  have hda := gateauxDifferentiableOn_def Φ C |>.mp hdiff a ha
  exact hasLineDerivAt_add_omega_le_sub hΦ ha hx (hda.hasGateauxDerivAt (x - a))

/-- Gradient inequality for `0`-convex (`ConvexOn ℝ C Φ`) Gâteaux-differentiable maps:
`_root_.gateauxDeriv ℝ Φ a (x - a) ≤ Φ x - Φ a` for all `a, x ∈ C`. -/
theorem gateauxDeriv_le_sub_of_convexOn {C : Set E} {Φ : E → F}
    (hΦ : ConvexOn ℝ C Φ) (hdiff : GateauxDifferentiableOn Φ C)
    {a x : E} (ha : a ∈ C) (hx : x ∈ C) :
    _root_.gateauxDeriv ℝ Φ a (x - a) ≤ Φ x - Φ a := by
  simpa using (omegaConvexOn_zero_iff_convexOn.mpr hΦ).gateauxDeriv_add_omega_le_sub hdiff ha hx

variable [PartialOrder E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E]

private lemma nonneg_of_hasLineDerivAt_of_monotoneOn {C : Set E} {Φ : E → F}
    (hmono : MonotoneOn Φ C) {a v : E} (ha : a ∈ C) (hv : 0 ≤ v)
    (hmem : ∀ᶠ t : ℝ in 𝓝 0, a + t • v ∈ C) {f' : F} (hderiv : HasLineDerivAt ℝ Φ f' a v) :
    0 ≤ f' := by
  refine ge_of_tendsto hderiv.tendsto_slope_zero_right ?_
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t htC ht_pos
  have ht0 : (0 : ℝ) < t := ht_pos
  exact smul_nonneg (inv_nonneg.mpr ht0.le)
    (sub_nonneg.mpr (hmono ha htC (le_add_of_nonneg_right (smul_nonneg ht0.le hv))))

omit [NormedSpace ℝ F] [IsOrderedAddMonoid F] [IsOrderedModule ℝ F] in
private lemma le_of_monotoneOn_segment_limit {C S : Set E} {Φ : E → F}
    (hSC : S ⊆ C) (hcont : ContinuousOn Φ C) (hmonoS : MonotoneOn Φ S)
    {x₀ x y : E} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≤ y)
    (hxS : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • x₀ + t • x ∈ S)
    (hyS : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) • x₀ + t • y ∈ S) :
    Φ x ≤ Φ y := by
  let u : ℝ → E := fun t ↦ (1 - t) • x₀ + t • x
  let w : ℝ → E := fun t ↦ (1 - t) • x₀ + t • y
  have hu_cont : Continuous u := by fun_prop
  have hw_cont : Continuous w := by fun_prop
  have hu_lim : Tendsto (Φ ∘ u) (𝓝[<] 1) (𝓝 (Φ x)) :=
    (hcont x hx).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [u] using (hu_cont.tendsto 1).mono_left nhdsWithin_le_nhds,
       eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ hSC (hxS t ht)⟩
  have hw_lim : Tendsto (Φ ∘ w) (𝓝[<] 1) (𝓝 (Φ y)) :=
    (hcont y hy).tendsto.comp <| tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [w] using (hw_cont.tendsto 1).mono_left nhdsWithin_le_nhds,
       eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦ hSC (hyS t ht)⟩
  have hev_le : ∀ᶠ t : ℝ in 𝓝[<] 1, (Φ ∘ u) t ≤ (Φ ∘ w) t :=
    eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht ↦
      hmonoS (hxS t ht) (hyS t ht) (add_le_add_right (smul_le_smul_of_nonneg_left hxy ht.1.le) _)
  exact le_of_tendsto_of_tendsto hu_lim hw_lim hev_le

/-- **Amann's interior monotonicity criterion for convex maps**: if `C ⊆ E` is convex with
nonempty topological interior `interior C`, `Φ : E → F` is `0`-convex and continuous on `C`,
and Gâteaux differentiable on `interior C`, then `Φ` is monotone on `C` if and only if
`_root_.gateauxDeriv ℝ Φ a` is positive at every `a ∈ interior C`. -/
theorem monotoneOn_iff_forall_interior_isPositiveCLM {C : Set E} {Φ : E → F}
    (hint : (interior C).Nonempty) (hconv : OmegaConvexOn C 0 Φ)
    (hcont : ContinuousOn Φ C) (hdiff : GateauxDifferentiableOn Φ (interior C)) :
    MonotoneOn Φ C ↔ ∀ a ∈ interior C, IsPositiveCLM (_root_.gateauxDeriv ℝ Φ a) := by
  refine ⟨fun hmono a ha ↦ isPositiveCLM_def _ |>.mpr fun v hv ↦ ?_, fun hpos x hx y hy hxy ↦ ?_⟩
  · have hda := gateauxDifferentiableOn_def Φ (interior C) |>.mp hdiff a ha
    have hcont_ray : Continuous (fun t : ℝ ↦ a + t • v) := by fun_prop
    have hmem_int : (fun t : ℝ ↦ a + t • v) ⁻¹' interior C ∈ 𝓝 (0 : ℝ) :=
      hcont_ray.continuousAt.preimage_mem_nhds (by simpa using isOpen_interior.mem_nhds ha)
    exact nonneg_of_hasLineDerivAt_of_monotoneOn hmono (interior_subset ha) hv
      (eventually_of_mem hmem_int fun _ ht ↦ interior_subset ht)
      (hda.hasGateauxDerivAt v)
  · have hconv_int : OmegaConvexOn (interior C) 0 Φ :=
      hconv.subset interior_subset hconv.convex.interior
    have hmono_int : MonotoneOn Φ (interior C) := fun u hu w hw huw ↦ by
      have hgrad := hconv_int.gateauxDeriv_add_omega_le_sub hdiff hu hw
      simp only [Pi.zero_apply, add_zero] at hgrad
      have h0 : 0 ≤ _root_.gateauxDeriv ℝ Φ u (w - u) :=
        isPositiveCLM_def _ |>.mp (hpos u hu) (sub_nonneg.mpr huw)
      exact sub_nonneg.mp (h0.trans hgrad)
    obtain ⟨x₀, hx₀⟩ := hint
    exact le_of_monotoneOn_segment_limit interior_subset hcont hmono_int hx hy hxy
      (fun t ⟨ht0, ht1⟩ ↦ hconv.convex.combo_interior_self_mem_interior hx₀ hx
        (sub_pos.mpr ht1) ht0.le (sub_add_cancel 1 t))
      (fun t ⟨ht0, ht1⟩ ↦ hconv.convex.combo_interior_self_mem_interior hx₀ hy
        (sub_pos.mpr ht1) ht0.le (sub_add_cancel 1 t))

/-- **Finite-dimensional relative-interior monotonicity criterion (within-set line derivatives)**:
in a finite-dimensional ordered normed space `E`, if `Φ : E → F` is `0`-convex and continuous on
`C`, and line-differentiable within `C` at every `a ∈ intrinsicInterior ℝ C` along every tangent
direction `v ∈ (affineSpan ℝ C).direction`, then `Φ` is monotone on `C` if and only if
`0 ≤ lineDerivWithin ℝ Φ C a v` for all `a ∈ intrinsicInterior ℝ C` and nonnegative
`v ∈ (affineSpan ℝ C).direction`. -/
theorem monotoneOn_iff_forall_intrinsicInterior_lineDerivWithin_nonneg [FiniteDimensional ℝ E]
    {C : Set E} {Φ : E → F} (hconv : OmegaConvexOn C 0 Φ) (hcont : ContinuousOn Φ C)
    (hdiff : ∀ a ∈ intrinsicInterior ℝ C, ∀ v ∈ (affineSpan ℝ C).direction,
      LineDifferentiableWithinAt ℝ Φ C a v) :
    MonotoneOn Φ C ↔
      ∀ a ∈ intrinsicInterior ℝ C, ∀ v ∈ (affineSpan ℝ C).direction, 0 ≤ v →
        0 ≤ lineDerivWithin ℝ Φ C a v := by
  refine ⟨fun hmono a ha v hv hv0 ↦ ?_, fun hpos x hx y hy hxy ↦ ?_⟩
  · have hmem_C : ∀ᶠ t : ℝ in 𝓝 0, a + t • v ∈ C :=
      (eventually_add_smul_mem_intrinsicInterior ha hv).mono fun _ ht ↦ intrinsicInterior_subset ht
    exact nonneg_of_hasLineDerivAt_of_monotoneOn hmono (intrinsicInterior_subset ha) hv0 hmem_C
      (((hdiff a ha v hv).hasLineDerivWithinAt).hasLineDerivAt' hmem_C)
  · have hmono_ri : MonotoneOn Φ (intrinsicInterior ℝ C) := fun u hu w hw huw ↦ by
      have huC : u ∈ C := intrinsicInterior_subset hu
      have hwC : w ∈ C := intrinsicInterior_subset hw
      have hdir : w - u ∈ (affineSpan ℝ C).direction :=
        AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hwC) (subset_affineSpan ℝ C huC)
      have hmem_C : ∀ᶠ t : ℝ in 𝓝 0, u + t • (w - u) ∈ C :=
        (eventually_add_smul_mem_intrinsicInterior hu hdir).mono fun _ ht ↦
          intrinsicInterior_subset ht
      have hline : HasLineDerivAt ℝ Φ (lineDerivWithin ℝ Φ C u (w - u)) u (w - u) :=
        ((hdiff u hu (w - u) hdir).hasLineDerivWithinAt).hasLineDerivAt' hmem_C
      have hgrad := hasLineDerivAt_add_omega_le_sub hconv huC hwC hline
      simp only [Pi.zero_apply, add_zero] at hgrad
      exact sub_nonneg.mp ((hpos u hu (w - u) hdir (sub_nonneg.mpr huw)).trans hgrad)
    obtain ⟨x₀, hx₀⟩ := Set.Nonempty.intrinsicInterior hconv.convex ⟨x, hx⟩
    have hseg_ri : ∀ z ∈ C, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) • x₀ + t • z ∈ intrinsicInterior ℝ C := fun z hz t ⟨ht0, ht1⟩ ↦
      hconv.convex.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx₀ (subset_intrinsicClosure hz)
        ⟨1 - t, t, sub_pos.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
    exact le_of_monotoneOn_segment_limit intrinsicInterior_subset hcont hmono_ri hx hy hxy
      (hseg_ri x hx) (hseg_ri y hy)

/-- **Finite-dimensional relative-interior monotonicity criterion (Gâteaux derivatives)**:
in a finite-dimensional ordered normed space `E`, if `Φ : E → F` is `0`-convex and continuous on
`C` and Gâteaux differentiable on `intrinsicInterior ℝ C`, then `Φ` is monotone on `C` if and
only if `0 ≤ _root_.gateauxDeriv ℝ Φ a v` for all `a ∈ intrinsicInterior ℝ C` and nonnegative
`v ∈ (affineSpan ℝ C).direction`. -/
theorem monotoneOn_iff_forall_intrinsicInterior_gateauxDeriv_nonneg [FiniteDimensional ℝ E]
    {C : Set E} {Φ : E → F} (hconv : OmegaConvexOn C 0 Φ) (hcont : ContinuousOn Φ C)
    (hdiff : GateauxDifferentiableOn Φ (intrinsicInterior ℝ C)) :
    MonotoneOn Φ C ↔
      ∀ a ∈ intrinsicInterior ℝ C, ∀ v ∈ (affineSpan ℝ C).direction, 0 ≤ v →
        0 ≤ _root_.gateauxDeriv ℝ Φ a v := by
  have hline_diff : ∀ a ∈ intrinsicInterior ℝ C, ∀ v ∈ (affineSpan ℝ C).direction,
      LineDifferentiableWithinAt ℝ Φ C a v := fun a ha v _ ↦ by
    have hda := gateauxDifferentiableOn_def Φ (intrinsicInterior ℝ C) |>.mp hdiff a ha
    exact ((hda.hasGateauxDerivAt v).hasLineDerivWithinAt C).lineDifferentiableWithinAt
  rw [monotoneOn_iff_forall_intrinsicInterior_lineDerivWithin_nonneg hconv hcont hline_diff]
  refine forall₄_congr fun a ha v hv ↦ imp_congr_right fun _ ↦ ?_
  have hmem_C : ∀ᶠ t : ℝ in 𝓝 0, a + t • v ∈ C :=
    (eventually_add_smul_mem_intrinsicInterior ha hv).mono fun _ ht ↦ intrinsicInterior_subset ht
  have h1 : HasLineDerivAt ℝ Φ (lineDerivWithin ℝ Φ C a v) a v :=
    ((hline_diff a ha v hv).hasLineDerivWithinAt).hasLineDerivAt' hmem_C
  have hda := gateauxDifferentiableOn_def Φ (intrinsicInterior ℝ C) |>.mp hdiff a ha
  have h2 : HasLineDerivAt ℝ Φ (_root_.gateauxDeriv ℝ Φ a v) a v := hda.hasGateauxDerivAt v
  rw [h1.unique h2]

end SubgradientAndMonotonicity

end Papers.arxiv_2104_11605

end
