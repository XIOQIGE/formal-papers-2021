module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoyu Dai, Yang Liu, Yifei Pan, "$L^2$
   estimate for polynomials of the Laplace operator with Gaussian measure", arXiv:2106.03938,
   https://arxiv.org/abs/2106.03938. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ParabolicCapacity.Defs
public import PaperLib.Analysis.SeveralComplexVariablesDbar.WeylRegularity
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.SeveralComplexVariablesDbar.FriedrichsApproximation.WeightedSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Exponentially Weighted $L^2$ Spaces, Formal Adjoints, and Functional-Analytic Solvability

This module formalizes the exponentially weighted Hilbert space $L^2(\mathbb{R}^n, e^{-\varphi})$
built on `Complex.expWeightMeasure` and local square-integrability `MeasureTheory.MemLpLoc`,
distributional solutions of the Laplace and shifted Laplace equations $\Delta u = f$ and
$(\Delta + \xi)u = f$, the formal adjoints $\Delta_\varphi^*$ and $(\Delta + \xi)_\varphi^*$ on
$C_0^\infty(\mathbb{R}^n)$, the dual-norm characterization of global weighted $L^2$ solvability via
Riesz representation, and the commutator norm identity for $(\Delta + \xi)_\varphi^*$ under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.03938».memLpLoc_const_mul`,
  `Papers.«arxiv-2106.03938».memLpLoc_of_memLp_expWeightMeasure`,
  `Papers.«arxiv-2106.03938».memLp_two_expWeightMeasure_iff_memLpLoc`: local $L^2$ bridges
  between `MeasureTheory.MemLpLoc u 2 Set.univ volume` and
  `MemLp u 2 (Complex.expWeightMeasure volume φ)`.
* `Papers.«arxiv-2106.03938».weightedInner`, `Papers.«arxiv-2106.03938».weightedNorm`: weighted
  inner product $\langle f, g \rangle_\varphi = \int_{\mathbb{R}^n} \overline{f} g e^{-\varphi}\,dx$
  and norm $\|f\|_\varphi = \sqrt{\int_{\mathbb{R}^n} |f|^2 e^{-\varphi}\,dx}$, linked to
  `Lp ℂ 2 (Complex.expWeightMeasure volume φ)` (`inner_toLp_eq_weightedInner`,
  `norm_toLp_eq_weightedNorm`) and Cauchy--Schwarz (`norm_weightedInner_sq_le`).
* `Papers.«arxiv-2106.03938».HasWeakLaplacian`,
  `Papers.«arxiv-2106.03938».HasWeakShiftedLaplacian`: distributional equations $\Delta u = f$ and
  $\Delta u + \xi u = f$ for $u, f \in L^2_{\mathrm{loc}}(\mathbb{R}^n)$, classical $C^2$
  consistency (`hasWeakLaplacian_of_contDiff`, `hasWeakShiftedLaplacian_of_contDiff`),
  almost-everywhere uniqueness (`HasWeakLaplacian.ae_eq`, `HasWeakShiftedLaplacian.ae_eq`), and
  nontrivial solvability witness (`exists_nonzero_hasWeakShiftedLaplacian`).
* `Papers.«arxiv-2106.03938».weightedLaplacianAdj`,
  `Papers.«arxiv-2106.03938».weightedShiftedLaplacianAdj`: formal adjoints
  $\Delta_\varphi^* \phi = \overline{e^\varphi \Delta(\overline{\phi} e^{-\varphi})}$ and
  $(\Delta + \xi)_\varphi^* \phi = \Delta_\varphi^* \phi + \overline{\xi}\phi$, preserving smooth
  compact support and satisfying the weak and classical integration-by-parts identities.
* `Papers.«arxiv-2106.03938».exists_weakShiftedLaplacian_le_iff`,
  `Papers.«arxiv-2106.03938».exists_weakShiftedLaplacian_le_iff_of_nonneg`: necessary and
  sufficient dual-norm estimate
  $|\langle f, \phi \rangle_\varphi|^2 \le c \|(\Delta + \xi)_\varphi^* \phi\|_\varphi^2$ for
  existence of a weak solution $u \in L^2(\mathbb{R}^n, e^{-\varphi})$ to $\Delta u + \xi u = f$
  with $\|u\|_\varphi^2 \le c$.
* `Papers.«arxiv-2106.03938».shiftedCommutator_eq`,
  `Papers.«arxiv-2106.03938».weightedNorm_sq_weightedShiftedLaplacianAdj_complex`,
  `Papers.«arxiv-2106.03938».weightedNorm_sq_weightedShiftedLaplacianAdj`: commutator identity for
  $[(\Delta + \xi), (\Delta + \xi)_\varphi^*]$ and exact norm-square decomposition of
  $(\Delta + \xi)_\varphi^* \phi$.

## Source correspondence

* Section 2 Preliminaries (`main.tex`, lines 138--162):
  - $L^2_{\mathrm{loc}}(\mathbb{R}^n)$ and $L^2(\mathbb{R}^n, e^{-\varphi})$:
    `MeasureTheory.MemLpLoc`, `Complex.expWeightMeasure`,
    `memLp_two_expWeightMeasure_iff_memLpLoc`, `weightedInner`, `weightedNorm`,
    `inner_toLp_eq_weightedInner`, `norm_toLp_eq_weightedNorm`,
    `weightedInner_self_eq_weightedNorm_sq`, `norm_weightedInner_sq_le`.
  - Weak Laplacian $\Delta u = f$ and shifted Laplacian $(\Delta + \xi)u = f$:
    `HasWeakLaplacian`, `HasWeakShiftedLaplacian`, `hasWeakLaplacian_iff_testFunction`,
    `hasWeakShiftedLaplacian_iff_testFunction`, `hasWeakShiftedLaplacian_iff_hasWeakLaplacian`,
    `hasWeakLaplacian_of_contDiff`, `exists_nonzero_hasWeakShiftedLaplacian`.
  - Formal adjoints $\Delta_\varphi^*$ and
    $(\Delta + \xi)_\varphi^* = \Delta_\varphi^* + \overline{\xi}$:
    `weightedLaplacianAdj`, `weightedShiftedLaplacianAdj`, `weightedInner_hasWeakLaplacian_left`,
    `weightedInner_hasWeakShiftedLaplacian_right`.
* Lemma 2.2 (`\label{lemmaifif}`, lines 166--221, equations `(\ref{29})`--`(\ref{30})`):
  `exists_weakShiftedLaplacian_le_iff` (for $n \ge 1$ and arbitrary $c \in \mathbb{R}$) and
  `exists_weakShiftedLaplacian_le_iff_of_nonneg` (for all $n \in \mathbb{N}$ and $c \ge 0$).
* Lemma 2.3 (`\label{lemmaH}`, lines 223--264, equations `(\ref{31})`--`(\ref{32})`):
  `shiftedCommutator_eq`, `weightedNorm_sq_weightedShiftedLaplacianAdj_complex`, and
  `weightedNorm_sq_weightedShiftedLaplacianAdj`.

## Formalization notes

None.
-/

@[expose] public section

open ComplexConjugate Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace Papers.arxiv_2106_03938

/-! ### Local $L^2$ and exponentially weighted $L^2$ bridges -/

section WeightedL2

/-- Pointwise multiplication by a complex constant preserves `MemLpLoc · 2 Set.univ volume`. -/
theorem memLpLoc_const_mul {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : MemLpLoc u 2 univ volume) (c : ℂ) :
    MemLpLoc (fun x ↦ c * u x) 2 univ volume :=
  fun K hKU hKc ↦ (hu K hKU hKc).const_smul c

/-- Every function in `MemLp f 2 (Complex.expWeightMeasure volume φ)` for continuous `φ`
belongs to `MemLpLoc f 2 Set.univ volume`. -/
theorem memLpLoc_of_memLp_expWeightMeasure {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Continuous φ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ)) :
    MemLpLoc f 2 univ volume := by
  obtain ⟨hf_meas, hf_int⟩ := (Complex.memLp_two_expWeightMeasure_iff hφ.measurable).1 hf
  intro K _ hK
  rw [memLp_two_iff_integrable_sq_norm hf_meas.restrict]
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · obtain ⟨x₀, -, hx₀⟩ := hK.exists_isMaxOn hKne hφ.continuousOn
    have hdom : IntegrableOn (fun x ↦ Real.exp (φ x₀) * (‖f x‖ ^ 2 * Real.exp (-φ x))) K volume :=
      (hf_int.const_mul (Real.exp (φ x₀))).integrableOn
    refine hdom.mono' (hf_meas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hxK
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hexp : 1 ≤ Real.exp (φ x₀) * Real.exp (-φ x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [show φ x ≤ φ x₀ from hx₀ hxK])
    nlinarith [sq_nonneg ‖f x‖]

/-- Equivalence between `MemLp f 2 (Complex.expWeightMeasure volume φ)` and the weighted space
$\{f \in L^2_{\mathrm{loc}}(\mathbb{R}^n) : \int_{\mathbb{R}^n} |f|^2 e^{-\varphi}\,dx < \infty\}$
for continuous $\varphi$. -/
theorem memLp_two_expWeightMeasure_iff_memLpLoc {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Continuous φ) {f : EuclideanSpace ℝ (Fin n) → ℂ} :
    MemLp f 2 (Complex.expWeightMeasure volume φ) ↔
      MemLpLoc f 2 univ volume ∧
        Integrable (fun x ↦ ‖f x‖ ^ 2 * Real.exp (-φ x)) volume := by
  refine ⟨fun hf ↦ ⟨memLpLoc_of_memLp_expWeightMeasure hφ hf,
    ((Complex.memLp_two_expWeightMeasure_iff hφ.measurable).1 hf).2⟩, fun ⟨hf_loc, hf_int⟩ ↦ ?_⟩
  have hf_meas : AEStronglyMeasurable f volume := by
    rw [← Measure.restrict_univ (μ := volume), ← iUnion_compactCovering (EuclideanSpace ℝ (Fin n)),
      aestronglyMeasurable_iUnion_iff]
    exact fun i ↦ (hf_loc (compactCovering (EuclideanSpace ℝ (Fin n)) i) (subset_univ _)
      (isCompact_compactCovering (EuclideanSpace ℝ (Fin n)) i)).aestronglyMeasurable
  exact (Complex.memLp_two_expWeightMeasure_iff hφ.measurable).2 ⟨hf_meas, hf_int⟩

/-- Weighted inner product
$\langle f, g \rangle_\varphi = \int_{\mathbb{R}^n} \overline{f(x)} g(x) e^{-\varphi(x)}\,dx$. -/
noncomputable def weightedInner {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) : ℂ :=
  ∫ x, conj (f x) * g x * (Real.exp (-φ x) : ℂ) ∂volume

/-- Defining formula for `weightedInner`. -/
theorem weightedInner_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedInner φ f g = ∫ x, conj (f x) * g x * (Real.exp (-φ x) : ℂ) ∂volume := rfl

/-- Weighted norm $\|f\|_\varphi = \sqrt{\int_{\mathbb{R}^n} |f(x)|^2 e^{-\varphi(x)}\,dx}$. -/
noncomputable def weightedNorm {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ :=
  √(∫ x, ‖f x‖ ^ 2 * Real.exp (-φ x) ∂volume)

/-- Defining formula for `weightedNorm`. -/
theorem weightedNorm_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedNorm φ f = √(∫ x, ‖f x‖ ^ 2 * Real.exp (-φ x) ∂volume) := rfl

/-- `weightedInner` with zero in the left slot vanishes. -/
@[simp, grind =]
theorem weightedInner_zero_left {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) : weightedInner φ 0 g = 0 := by
  simp [weightedInner]

/-- `weightedInner` with zero in the right slot vanishes. -/
@[simp, grind =]
theorem weightedInner_zero_right {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : weightedInner φ f 0 = 0 := by
  simp [weightedInner]

/-- `weightedNorm` of the zero function is zero. -/
@[simp, grind =]
theorem weightedNorm_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedNorm φ 0 = 0 := by
  simp [weightedNorm]

/-- `weightedNorm` is always nonnegative. -/
theorem weightedNorm_nonneg {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : 0 ≤ weightedNorm φ f :=
  Real.sqrt_nonneg _

/-- Squared `weightedNorm` equals the weighted square integral. -/
theorem weightedNorm_sq_eq_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedNorm φ f ^ 2 = ∫ x, ‖f x‖ ^ 2 * Real.exp (-φ x) ∂volume :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))

/-- Self-pairing identity $\langle f, f \rangle_\varphi = \|f\|_\varphi^2$. -/
theorem weightedInner_self_eq_weightedNorm_sq {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedInner φ f f = ((weightedNorm φ f ^ 2 : ℝ) : ℂ) := by
  rw [weightedInner_def, weightedNorm_sq_eq_integral]
  have hr : ((∫ x, ‖f x‖ ^ 2 * Real.exp (-φ x) ∂volume : ℝ) : ℂ) =
      ∫ x, ((‖f x‖ ^ 2 * Real.exp (-φ x) : ℝ) : ℂ) ∂volume :=
    (integral_ofReal (f := fun x ↦ ‖f x‖ ^ 2 * Real.exp (-φ x))).symm
  rw [hr]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only
    rw [Complex.ofReal_mul, mul_comm (conj (f x)) (f x), Complex.mul_conj,
      Complex.normSq_eq_norm_sq])

/-- Conjugate symmetry $\overline{\langle f, g \rangle_\varphi} = \langle g, f \rangle_\varphi$. -/
theorem weightedInner_conj_symm {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    conj (weightedInner φ f g) = weightedInner φ g f := by
  rw [weightedInner_def, weightedInner_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

/-- Complex homogeneity in the second argument of `weightedInner`. -/
theorem weightedInner_const_mul_right {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℂ) (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedInner φ f (fun x ↦ c * g x) = c * weightedInner φ f g := by
  rw [weightedInner_def, weightedInner_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Conjugate homogeneity in the first argument of `weightedInner`. -/
theorem weightedInner_const_mul_left {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (c : ℂ) (f g : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedInner φ (fun x ↦ c * f x) g = conj c * weightedInner φ f g := by
  rw [weightedInner_def, weightedInner_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp only [map_mul]; ring)

/-- Identification of the `Lp ℂ 2 (Complex.expWeightMeasure volume φ)` inner product with
`weightedInner`. -/
theorem inner_toLp_eq_weightedInner {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ))
    (hg : MemLp g 2 (Complex.expWeightMeasure volume φ)) :
    ⟪hf.toLp f, hg.toLp g⟫_ℂ = weightedInner φ f g :=
  Complex.inner_toLp_expWeightMeasure hφ hf hg

/-- Identification of the squared `Lp ℂ 2 (Complex.expWeightMeasure volume φ)` norm with
`weightedNorm φ f ^ 2`. -/
theorem norm_toLp_sq_eq_weightedNorm_sq {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ)) :
    ‖hf.toLp f‖ ^ 2 = weightedNorm φ f ^ 2 := by
  rw [Complex.norm_toLp_expWeightMeasure_sq hφ hf, weightedNorm_sq_eq_integral]

/-- Identification of the `Lp ℂ 2 (Complex.expWeightMeasure volume φ)` norm with
`weightedNorm φ f`. -/
theorem norm_toLp_eq_weightedNorm {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ)) :
    ‖hf.toLp f‖ = weightedNorm φ f := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), norm_toLp_sq_eq_weightedNorm_sq hφ hf,
    Real.sqrt_sq (weightedNorm_nonneg φ f)]

/-- Additivity of `weightedInner` in the second argument for `MemLp` functions. -/
theorem weightedInner_add_right {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ))
    (hg₁ : MemLp g₁ 2 (Complex.expWeightMeasure volume φ))
    (hg₂ : MemLp g₂ 2 (Complex.expWeightMeasure volume φ)) :
    weightedInner φ f (g₁ + g₂) = weightedInner φ f g₁ + weightedInner φ f g₂ := by
  rw [← inner_toLp_eq_weightedInner hφ hf (hg₁.add hg₂),
    ← inner_toLp_eq_weightedInner hφ hf hg₁, ← inner_toLp_eq_weightedInner hφ hf hg₂,
    ← inner_add_right]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [(hg₁.add hg₂).coeFn_toLp, Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂),
    hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h12 hadd h1 h2
  rw [h12, hadd, Pi.add_apply, Pi.add_apply, h1, h2]

/-- Subtraction in the second argument of `weightedInner` for `MemLp` functions. -/
theorem weightedInner_sub_right {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ))
    (hg₁ : MemLp g₁ 2 (Complex.expWeightMeasure volume φ))
    (hg₂ : MemLp g₂ 2 (Complex.expWeightMeasure volume φ)) :
    weightedInner φ f (g₁ - g₂) = weightedInner φ f g₁ - weightedInner φ f g₂ := by
  rw [← inner_toLp_eq_weightedInner hφ hf (hg₁.sub hg₂),
    ← inner_toLp_eq_weightedInner hφ hf hg₁, ← inner_toLp_eq_weightedInner hφ hf hg₂,
    ← inner_sub_right]
  refine congrArg _ (Lp.ext ?_)
  filter_upwards [(hg₁.sub hg₂).coeFn_toLp, Lp.coeFn_sub (hg₁.toLp g₁) (hg₂.toLp g₂),
    hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h12 hsub h1 h2
  rw [h12, hsub, Pi.sub_apply, Pi.sub_apply, h1, h2]

/-- Additivity of `weightedInner` in the first argument for `MemLp` functions. -/
theorem weightedInner_add_left {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f₁ f₂ g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf₁ : MemLp f₁ 2 (Complex.expWeightMeasure volume φ))
    (hf₂ : MemLp f₂ 2 (Complex.expWeightMeasure volume φ))
    (hg : MemLp g 2 (Complex.expWeightMeasure volume φ)) :
    weightedInner φ (f₁ + f₂) g = weightedInner φ f₁ g + weightedInner φ f₂ g := by
  apply (starRingEnd ℂ).injective
  rw [weightedInner_conj_symm, map_add, weightedInner_conj_symm, weightedInner_conj_symm]
  exact weightedInner_add_right hφ hg hf₁ hf₂

/-- Cauchy--Schwarz inequality $|\langle f, g \rangle_\varphi| \le \|f\|_\varphi \|g\|_\varphi$. -/
theorem norm_weightedInner_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ))
    (hg : MemLp g 2 (Complex.expWeightMeasure volume φ)) :
    ‖weightedInner φ f g‖ ≤ weightedNorm φ f * weightedNorm φ g := by
  rw [← inner_toLp_eq_weightedInner hφ hf hg, ← norm_toLp_eq_weightedNorm hφ hf,
    ← norm_toLp_eq_weightedNorm hφ hg]
  exact norm_inner_le_norm (hf.toLp f) (hg.toLp g)

/-- Squared Cauchy--Schwarz inequality
$|\langle f, g \rangle_\varphi|^2 \le \|f\|_\varphi^2 \|g\|_\varphi^2$. -/
theorem norm_weightedInner_sq_le {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : Measurable φ) {f g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ))
    (hg : MemLp g 2 (Complex.expWeightMeasure volume φ)) :
    ‖weightedInner φ f g‖ ^ 2 ≤ weightedNorm φ f ^ 2 * weightedNorm φ g ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_weightedInner_le hφ hf hg) 2
  rwa [mul_pow] at h

end WeightedL2

/-! ### Weak Laplacian and weak shifted Laplacian -/

section WeakLaplacian

private lemma locallyIntegrable_of_memLpLoc {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : MemLpLoc u 2 univ volume) : LocallyIntegrable u volume :=
  locallyIntegrableOn_univ.1 (hu.locallyIntegrableOn (by norm_num) isOpen_univ.isLocallyClosed)

private lemma integrable_mul_of_locallyIntegrable_of_hasCompactSupport {n : ℕ}
    {g η : EuclideanSpace ℝ (Fin n) → ℂ} (hg : LocallyIntegrable g volume)
    (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (fun x ↦ g x * η x) volume := by
  simpa only [smul_eq_mul, mul_comm (g _)] using
    hg.integrable_smul_right_of_hasCompactSupport hη hηc

/-- Distributional Laplace equation $\Delta u = f$ on $\mathbb{R}^n$:
$u, f \in L^2_{\mathrm{loc}}(\mathbb{R}^n)$ and
$\int_{\mathbb{R}^n} u \Delta \phi\,dx = \int_{\mathbb{R}^n} f \phi\,dx$ for all smooth compactly
supported $\phi : \mathbb{R}^n \to \mathbb{C}$. -/
def HasWeakLaplacian {n : ℕ} (u f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
    ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
      ∫ x, u x * Δ ϕ x = ∫ x, f x * ϕ x

/-- Defining formula for `HasWeakLaplacian`. -/
theorem hasWeakLaplacian_def {n : ℕ} (u f : EuclideanSpace ℝ (Fin n) → ℂ) :
    HasWeakLaplacian u f =
      (MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
          ∫ x, u x * Δ ϕ x = ∫ x, f x * ϕ x) := rfl

/-- Characterization of `HasWeakLaplacian`. -/
@[simp, grind =]
theorem hasWeakLaplacian_iff {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakLaplacian u f ↔
      MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
          ∫ x, u x * Δ ϕ x = ∫ x, f x * ϕ x := Iff.rfl

/-- Characterization of `HasWeakLaplacian` via bundled `TestFunction` elements in
`𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)`. -/
theorem hasWeakLaplacian_iff_testFunction {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakLaplacian u f ↔
      MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ),
          ∫ x, u x * Δ (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) x =
            ∫ x, f x * (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) x :=
  ⟨fun ⟨hu, hf, h⟩ ↦ ⟨hu, hf, fun ϕ ↦ h ϕ ϕ.contDiff ϕ.hasCompactSupport⟩,
    fun ⟨hu, hf, h⟩ ↦ ⟨hu, hf, fun ϕ hϕ hϕc ↦ h ⟨ϕ, hϕ, hϕc, subset_univ _⟩⟩⟩

/-- Every $C^2$ function $u : \mathbb{R}^n \to \mathbb{C}$ satisfies `HasWeakLaplacian u (Δ u)`. -/
theorem hasWeakLaplacian_of_contDiff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 2 u) : HasWeakLaplacian u (Δ u) := by
  refine ⟨hu.continuous.continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts,
    hu.continuous_laplacian.continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts,
    fun ϕ hϕ hϕc ↦ ?_⟩
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ⊤
  let ϕ_re : 𝓓(Ω, ℝ) :=
    ⟨fun x ↦ (ϕ x).re, Complex.reCLM.contDiff.comp hϕ, hϕc.comp_left Complex.zero_re,
      subset_univ _⟩
  let ϕ_im : 𝓓(Ω, ℝ) :=
    ⟨fun x ↦ (ϕ x).im, Complex.imCLM.contDiff.comp hϕ, hϕc.comp_left Complex.zero_im,
      subset_univ _⟩
  have hre := hu.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ϕ_re
  have him := hu.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) ϕ_im
  have hΔϕ (x : EuclideanSpace ℝ (Fin n)) :
      Δ ϕ x = (Δ (ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) +
        Complex.I * (Δ (ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) := by
    have hx : ContDiffAt ℝ 2 ϕ x := (hϕ.of_le (by simp)).contDiffAt
    have h1 : (Δ ϕ x).re = Δ (ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x :=
      (hx.laplacian_CLM_comp_left (l := Complex.reCLM)).symm
    have h2 : (Δ ϕ x).im = Δ (ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x :=
      (hx.laplacian_CLM_comp_left (l := Complex.imCLM)).symm
    apply Complex.ext <;> simp [h1, h2]
  have hϕ_split (x : EuclideanSpace ℝ (Fin n)) :
      ϕ x = ((ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) +
        Complex.I * ((ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x : ℂ) := by
    have hre_x : (ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x = (ϕ x).re := rfl
    have him_x : (ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x = (ϕ x).im := rfl
    rw [hre_x, him_x]
    exact Complex.ext (by simp) (by simp)
  have hu_loc : LocallyIntegrable u volume :=
    locallyIntegrable_of_memLpLoc hu.continuous.continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts
  have hint_lhs_re :
      Integrable (fun x ↦ Δ (ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x • u x) volume := by
    simpa [Complex.real_smul, mul_comm] using
      integrable_mul_of_locallyIntegrable_of_hasCompactSupport hu_loc
        (Complex.continuous_ofReal.comp
          ((ϕ_re.contDiff.laplacian (m := ∞) (by simp)).continuous))
        (ϕ_re.hasCompactSupport.laplacian.comp_left Complex.ofReal_zero)
  have hint_lhs_im :
      Integrable (fun x ↦ Δ (ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x • u x) volume := by
    simpa [Complex.real_smul, mul_comm] using
      integrable_mul_of_locallyIntegrable_of_hasCompactSupport hu_loc
        (Complex.continuous_ofReal.comp
          ((ϕ_im.contDiff.laplacian (m := ∞) (by simp)).continuous))
        (ϕ_im.hasCompactSupport.laplacian.comp_left Complex.ofReal_zero)
  have hint_rhs_re :
      Integrable (fun x ↦ (ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x • Δ u x) volume :=
    ϕ_re.integrable_smul (hu.continuous_laplacian.continuousOn.locallyIntegrableOn
      MeasurableSet.univ)
  have hint_rhs_im :
      Integrable (fun x ↦ (ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x • Δ u x) volume :=
    ϕ_im.integrable_smul (hu.continuous_laplacian.continuousOn.locallyIntegrableOn
      MeasurableSet.univ)
  have hlhs : (fun x ↦ u x * Δ ϕ x) =
      fun x ↦ Δ (ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x • u x +
        Complex.I * (Δ (ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x • u x) := by
    ext x; rw [hΔϕ x, Complex.real_smul, Complex.real_smul]; ring
  have hrhs : (fun x ↦ Δ u x * ϕ x) =
      fun x ↦ (ϕ_re : EuclideanSpace ℝ (Fin n) → ℝ) x • Δ u x +
        Complex.I * ((ϕ_im : EuclideanSpace ℝ (Fin n) → ℝ) x • Δ u x) := by
    ext x; rw [hϕ_split x, Complex.real_smul, Complex.real_smul]; ring
  rw [hlhs, hrhs, integral_add hint_lhs_re (hint_lhs_im.const_mul Complex.I),
    integral_add hint_rhs_re (hint_rhs_im.const_mul Complex.I),
    integral_const_mul, integral_const_mul, hre, him]

/-- Almost-everywhere uniqueness of the weak Laplacian. -/
theorem HasWeakLaplacian.ae_eq {n : ℕ} {u f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakLaplacian u f₁) (h₂ : HasWeakLaplacian u f₂) :
    f₁ =ᵐ[volume] f₂ := by
  have hloc : LocallyIntegrableOn (f₁ - f₂) univ volume :=
    (h₁.2.1.sub h₂.2.1).locallyIntegrableOn (by norm_num) isOpen_univ.isLocallyClosed
  have hzero := IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero isOpen_univ hloc
    fun g hg hgc _ ↦ by
      let ϕ : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (g x : ℂ)
      have hϕ : ContDiff ℝ ∞ ϕ := Complex.ofRealCLM.contDiff.comp hg
      have hϕc : HasCompactSupport ϕ := hgc.comp_left Complex.ofReal_zero
      have eq12 : ∫ x, f₁ x * ϕ x = ∫ x, f₂ x * ϕ x :=
        (h₁.2.2 ϕ hϕ hϕc).symm.trans (h₂.2.2 ϕ hϕ hϕc)
      have hi1 := integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₁.2.1) hϕ.continuous hϕc
      have hi2 := integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₂.2.1) hϕ.continuous hϕc
      have hsub : ∫ x, g x • (f₁ - f₂) x =
          (∫ x, f₁ x * ϕ x) - ∫ x, f₂ x * ϕ x := by
        rw [← integral_sub hi1 hi2]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [Pi.sub_apply, ϕ]
        rw [Complex.real_smul]; ring
      exact hsub.trans (sub_eq_zero.2 eq12)
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.1 (hx (mem_univ x))

/-- Almost-everywhere congruence in both arguments preserves `HasWeakLaplacian`. -/
theorem HasWeakLaplacian.congr_ae {n : ℕ} {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakLaplacian u₁ f₁) (hu : u₁ =ᵐ[volume] u₂) (hf : f₁ =ᵐ[volume] f₂) :
    HasWeakLaplacian u₂ f₂ := by
  refine ⟨h.1.congr_ae (by simpa using hu), h.2.1.congr_ae (by simpa using hf),
    fun ϕ hϕ hϕc ↦ ?_⟩
  have hl : ∫ x, u₂ x * Δ ϕ x = ∫ x, u₁ x * Δ ϕ x :=
    integral_congr_ae (hu.symm.mono fun x hx ↦ by dsimp; rw [hx])
  have hr : ∫ x, f₁ x * ϕ x = ∫ x, f₂ x * ϕ x :=
    integral_congr_ae (hf.mono fun x hx ↦ by dsimp; rw [hx])
  exact hl.trans ((h.2.2 ϕ hϕ hϕc).trans hr)

/-- Addition of weak Laplace equations. -/
theorem HasWeakLaplacian.add {n : ℕ} {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakLaplacian u₁ f₁) (h₂ : HasWeakLaplacian u₂ f₂) :
    HasWeakLaplacian (u₁ + u₂) (f₁ + f₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun ϕ hϕ hϕc ↦ ?_⟩
  have hΔϕ_cont : Continuous (Δ ϕ) := (hϕ.laplacian (m := ∞) (by simp)).continuous
  have hΔϕc : HasCompactSupport (Δ ϕ) := hϕc.laplacian
  simp only [Pi.add_apply, add_mul]
  rw [integral_add
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₁.1) hΔϕ_cont hΔϕc)
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₂.1) hΔϕ_cont hΔϕc),
    integral_add
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₁.2.1) hϕ.continuous hϕc)
      (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
        (locallyIntegrable_of_memLpLoc h₂.2.1) hϕ.continuous hϕc),
    h₁.2.2 ϕ hϕ hϕc, h₂.2.2 ϕ hϕ hϕc]

/-- Complex scalar multiplication of a weak Laplace equation. -/
theorem HasWeakLaplacian.const_smul {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakLaplacian u f) (c : ℂ) : HasWeakLaplacian (c • u) (c • f) := by
  refine ⟨memLpLoc_const_mul h.1 c, memLpLoc_const_mul h.2.1 c, fun ϕ hϕ hϕc ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, h.2.2 ϕ hϕ hϕc]

/-- Negation of a weak Laplace equation. -/
theorem HasWeakLaplacian.neg {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakLaplacian u f) : HasWeakLaplacian (-u) (-f) := by
  simpa using h.const_smul (-1 : ℂ)

/-- Subtraction of weak Laplace equations. -/
theorem HasWeakLaplacian.sub {n : ℕ} {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakLaplacian u₁ f₁) (h₂ : HasWeakLaplacian u₂ f₂) :
    HasWeakLaplacian (u₁ - u₂) (f₁ - f₂) := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg

/-- Distributional shifted Laplace equation $\Delta u + \xi u = f$ on $\mathbb{R}^n$:
$u, f \in L^2_{\mathrm{loc}}(\mathbb{R}^n)$ and
$\int_{\mathbb{R}^n} u (\Delta \phi + \xi \phi)\,dx = \int_{\mathbb{R}^n} f \phi\,dx$ for all
smooth compactly supported $\phi : \mathbb{R}^n \to \mathbb{C}$. -/
def HasWeakShiftedLaplacian {n : ℕ} (ξ : ℂ) (u f : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
    ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
      ∫ x, u x * (Δ ϕ x + ξ * ϕ x) = ∫ x, f x * ϕ x

/-- Defining formula for `HasWeakShiftedLaplacian`. -/
theorem hasWeakShiftedLaplacian_def {n : ℕ} (ξ : ℂ) (u f : EuclideanSpace ℝ (Fin n) → ℂ) :
    HasWeakShiftedLaplacian ξ u f =
      (MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
          ∫ x, u x * (Δ ϕ x + ξ * ϕ x) = ∫ x, f x * ϕ x) := rfl

/-- Characterization of `HasWeakShiftedLaplacian`. -/
@[grind =]
theorem hasWeakShiftedLaplacian_iff {n : ℕ} {ξ : ℂ} {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakShiftedLaplacian ξ u f ↔
      MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
          ∫ x, u x * (Δ ϕ x + ξ * ϕ x) = ∫ x, f x * ϕ x := Iff.rfl

/-- Characterization of `HasWeakShiftedLaplacian` via bundled `TestFunction` elements in
`𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ)`. -/
theorem hasWeakShiftedLaplacian_iff_testFunction {n : ℕ} {ξ : ℂ}
    {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakShiftedLaplacian ξ u f ↔
      MemLpLoc u 2 univ volume ∧ MemLpLoc f 2 univ volume ∧
        ∀ ϕ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℂ),
          ∫ x, u x * (Δ (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) x +
            ξ * (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) x) =
            ∫ x, f x * (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) x :=
  ⟨fun ⟨hu, hf, h⟩ ↦ ⟨hu, hf, fun ϕ ↦ h ϕ ϕ.contDiff ϕ.hasCompactSupport⟩,
    fun ⟨hu, hf, h⟩ ↦ ⟨hu, hf, fun ϕ hϕ hϕc ↦ h ⟨ϕ, hϕ, hϕc, subset_univ _⟩⟩⟩

/-- At shift $\xi = 0$, `HasWeakShiftedLaplacian 0 u f` reduces to `HasWeakLaplacian u f`. -/
@[simp, grind =]
theorem hasWeakShiftedLaplacian_zero {n : ℕ} {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakShiftedLaplacian 0 u f ↔ HasWeakLaplacian u f := by
  simp [HasWeakShiftedLaplacian, HasWeakLaplacian]

/-- Equivalence between `HasWeakShiftedLaplacian ξ u f` and
`HasWeakLaplacian u (fun x ↦ f x - ξ * u x)`. -/
theorem hasWeakShiftedLaplacian_iff_hasWeakLaplacian {n : ℕ} {ξ : ℂ}
    {u f : EuclideanSpace ℝ (Fin n) → ℂ} :
    HasWeakShiftedLaplacian ξ u f ↔ HasWeakLaplacian u (fun x ↦ f x - ξ * u x) := by
  constructor
  · rintro ⟨hu, hf, h⟩
    have hu_loc := locallyIntegrable_of_memLpLoc hu
    have hf_loc := locallyIntegrable_of_memLpLoc hf
    refine ⟨hu, hf.sub (memLpLoc_const_mul hu ξ), fun ϕ hϕ hϕc ↦ ?_⟩
    have hi_uΔ := integrable_mul_of_locallyIntegrable_of_hasCompactSupport hu_loc
      ((hϕ.laplacian (m := ∞) (by simp)).continuous) hϕc.laplacian
    have hi_uϕ0 := integrable_mul_of_locallyIntegrable_of_hasCompactSupport hu_loc
      hϕ.continuous hϕc
    have hi_uϕ : Integrable (fun x ↦ u x * (ξ * ϕ x)) volume :=
      (hi_uϕ0.const_mul ξ).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
    have hi_ξuϕ : Integrable (fun x ↦ ξ * u x * ϕ x) volume :=
      (hi_uϕ0.const_mul ξ).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
    have hi_fϕ := integrable_mul_of_locallyIntegrable_of_hasCompactSupport hf_loc
      hϕ.continuous hϕc
    have hlhs := h ϕ hϕ hϕc
    simp_rw [mul_add] at hlhs; rw [integral_add hi_uΔ hi_uϕ] at hlhs
    simp_rw [sub_mul]; rw [integral_sub hi_fϕ hi_ξuϕ]
    have heq : ∫ x, u x * (ξ * ϕ x) = ∫ x, ξ * u x * ϕ x :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)
    linear_combination hlhs - heq
  · rintro ⟨hu, hfu, h⟩
    have hf : MemLpLoc f 2 univ volume :=
      (hfu.add (memLpLoc_const_mul hu ξ)).congr_ae (ae_of_all _ fun x ↦ by simp [Pi.add_apply])
    have hu_loc := locallyIntegrable_of_memLpLoc hu
    have hf_loc := locallyIntegrable_of_memLpLoc hf
    refine ⟨hu, hf, fun ϕ hϕ hϕc ↦ ?_⟩
    have hi_uΔ := integrable_mul_of_locallyIntegrable_of_hasCompactSupport hu_loc
      ((hϕ.laplacian (m := ∞) (by simp)).continuous) hϕc.laplacian
    have hi_uϕ0 := integrable_mul_of_locallyIntegrable_of_hasCompactSupport hu_loc
      hϕ.continuous hϕc
    have hi_uϕ : Integrable (fun x ↦ u x * (ξ * ϕ x)) volume :=
      (hi_uϕ0.const_mul ξ).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
    have hi_ξuϕ : Integrable (fun x ↦ ξ * u x * ϕ x) volume :=
      (hi_uϕ0.const_mul ξ).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
    have hi_fϕ := integrable_mul_of_locallyIntegrable_of_hasCompactSupport hf_loc
      hϕ.continuous hϕc
    have hrhs := h ϕ hϕ hϕc
    simp_rw [sub_mul] at hrhs; rw [integral_sub hi_fϕ hi_ξuϕ] at hrhs
    simp_rw [mul_add]; rw [integral_add hi_uΔ hi_uϕ]
    have heq : ∫ x, u x * (ξ * ϕ x) = ∫ x, ξ * u x * ϕ x :=
      integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)
    linear_combination hrhs + heq

/-- Every $C^2$ function $u$ satisfies `HasWeakShiftedLaplacian ξ u (fun x ↦ Δ u x + ξ * u x)`. -/
theorem hasWeakShiftedLaplacian_of_contDiff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : ContDiff ℝ 2 u) (ξ : ℂ) :
    HasWeakShiftedLaplacian ξ u (fun x ↦ Δ u x + ξ * u x) := by
  rw [hasWeakShiftedLaplacian_iff_hasWeakLaplacian]
  simpa only [add_sub_cancel_right] using hasWeakLaplacian_of_contDiff hu

/-- Almost-everywhere uniqueness of `HasWeakShiftedLaplacian`. -/
theorem HasWeakShiftedLaplacian.ae_eq {n : ℕ} {ξ : ℂ} {u f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakShiftedLaplacian ξ u f₁) (h₂ : HasWeakShiftedLaplacian ξ u f₂) :
    f₁ =ᵐ[volume] f₂ := by
  have heq := (hasWeakShiftedLaplacian_iff_hasWeakLaplacian.1 h₁).ae_eq
    (hasWeakShiftedLaplacian_iff_hasWeakLaplacian.1 h₂)
  filter_upwards [heq] with x hx
  exact sub_left_inj.1 hx

/-- Almost-everywhere congruence in both arguments preserves `HasWeakShiftedLaplacian`. -/
theorem HasWeakShiftedLaplacian.congr_ae {n : ℕ} {ξ : ℂ}
    {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakShiftedLaplacian ξ u₁ f₁) (hu : u₁ =ᵐ[volume] u₂) (hf : f₁ =ᵐ[volume] f₂) :
    HasWeakShiftedLaplacian ξ u₂ f₂ := by
  rw [hasWeakShiftedLaplacian_iff_hasWeakLaplacian] at h ⊢
  exact h.congr_ae hu (hf.sub (hu.mono fun _ hx ↦ by dsimp; rw [hx]))

/-- Addition of weak shifted Laplace equations. -/
theorem HasWeakShiftedLaplacian.add {n : ℕ} {ξ : ℂ}
    {u₁ u₂ f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasWeakShiftedLaplacian ξ u₁ f₁) (h₂ : HasWeakShiftedLaplacian ξ u₂ f₂) :
    HasWeakShiftedLaplacian ξ (u₁ + u₂) (f₁ + f₂) := by
  rw [hasWeakShiftedLaplacian_iff_hasWeakLaplacian] at h₁ h₂ ⊢
  refine (h₁.add h₂).congr_ae Filter.EventuallyEq.rfl (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.add_apply]; ring

/-- Complex scalar multiplication of a weak shifted Laplace equation. -/
theorem HasWeakShiftedLaplacian.const_smul {n : ℕ} {ξ : ℂ}
    {u f : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : HasWeakShiftedLaplacian ξ u f) (c : ℂ) :
    HasWeakShiftedLaplacian ξ (c • u) (c • f) := by
  rw [hasWeakShiftedLaplacian_iff_hasWeakLaplacian] at h ⊢
  refine (h.const_smul c).congr_ae Filter.EventuallyEq.rfl (ae_of_all _ fun x ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Non-vacuity witness for `HasWeakShiftedLaplacian` in weighted $L^2(\mathbb{R}^n, e^{-\varphi})$
for any $n \ge 1$, smooth weight $\varphi \in C^\infty(\mathbb{R}^n)$,
  and shift $\xi \in \mathbb{C}$. -/
theorem exists_nonzero_hasWeakShiftedLaplacian {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ) :
    ∃ u f : EuclideanSpace ℝ (Fin n) → ℂ,
      u ≠ 0 ∧
      MemLp u 2 (Complex.expWeightMeasure volume φ) ∧
      MemLp f 2 (Complex.expWeightMeasure volume φ) ∧
      HasWeakShiftedLaplacian ξ u f := by
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  let η : ContDiffBump x₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let u : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (η x : ℂ)
  have hu_smooth : ContDiff ℝ ∞ u := Complex.ofRealCLM.contDiff.comp η.contDiff
  have hu_cpt : HasCompactSupport u := η.hasCompactSupport.comp_left Complex.ofReal_zero
  let f : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ Δ u x + ξ * u x
  have hf_smooth : ContDiff ℝ ∞ f :=
    (hu_smooth.laplacian (m := ∞) (by simp)).add (contDiff_const.mul hu_smooth)
  have hf_cpt : HasCompactSupport f := hu_cpt.laplacian.add hu_cpt.mul_left
  refine ⟨u, f, ?_,
    Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      hφ.continuous hu_smooth.continuous hu_cpt,
    Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      hφ.continuous hf_smooth.continuous hf_cpt,
    hasWeakShiftedLaplacian_of_contDiff (hu_smooth.of_le (by simp)) ξ⟩
  intro hu0
  have h0 : u x₀ = 0 := congrFun hu0 x₀
  rw [show u x₀ = (η x₀ : ℂ) from rfl,
    η.one_of_mem_closedBall (mem_closedBall_self zero_le_one), Complex.ofReal_one] at h0
  exact one_ne_zero h0

end WeakLaplacian

/-! ### Formal adjoints $\Delta_\varphi^*$ and $(\Delta + \xi)_\varphi^*$ -/

section FormalAdjoint

/-- Formal adjoint of $\Delta$ with respect to $\langle \cdot, \cdot \rangle_\varphi$:
$\Delta_\varphi^* \phi(x) = \overline{e^{\varphi(x)} \Delta(\overline{\phi} e^{-\varphi})(x)}$. -/
noncomputable def weightedLaplacianAdj {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  conj ((Real.exp (φ x) : ℂ) * Δ (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) x)

/-- Defining formula for `weightedLaplacianAdj`. -/
theorem weightedLaplacianAdj_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedLaplacianAdj φ ϕ x =
      conj ((Real.exp (φ x) : ℂ) * Δ (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) x) := rfl

/-- Formal adjoint of $\Delta + \xi$ with respect to $\langle \cdot, \cdot \rangle_\varphi$:
$(\Delta + \xi)_\varphi^* \phi(x) = \Delta_\varphi^* \phi(x) + \overline{\xi} \phi(x)$. -/
noncomputable def weightedShiftedLaplacianAdj {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  weightedLaplacianAdj φ ϕ x + conj ξ * ϕ x

/-- Defining formula for `weightedShiftedLaplacianAdj`. -/
theorem weightedShiftedLaplacianAdj_def {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : ℂ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    weightedShiftedLaplacianAdj φ ξ ϕ x = weightedLaplacianAdj φ ϕ x + conj ξ * ϕ x := rfl

/-- `weightedLaplacianAdj` maps `0` to `0`. -/
@[simp, grind =]
theorem weightedLaplacianAdj_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedLaplacianAdj φ 0 = 0 := by ext x; simp [weightedLaplacianAdj]

/-- `weightedShiftedLaplacianAdj` maps `0` to `0`. -/
@[simp, grind =]
theorem weightedShiftedLaplacianAdj_zero {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : ℂ) :
    weightedShiftedLaplacianAdj φ ξ 0 = 0 := by ext x; simp [weightedShiftedLaplacianAdj]

/-- At shift $\xi = 0$, `weightedShiftedLaplacianAdj` reduces to `weightedLaplacianAdj`. -/
@[simp, grind =]
theorem weightedShiftedLaplacianAdj_zero_shift {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ϕ : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedShiftedLaplacianAdj φ 0 ϕ = weightedLaplacianAdj φ ϕ := by
  ext x; simp [weightedShiftedLaplacianAdj]

/-- `weightedLaplacianAdj` preserves smoothness ($C^\infty$). -/
theorem contDiff_weightedLaplacianAdj {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) :
    ContDiff ℝ ∞ (weightedLaplacianAdj φ ϕ) := by
  have hinner : ContDiff ℝ ∞ (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) :=
    (Complex.conjCLE.contDiff.comp hϕ).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg))
  have hprod : ContDiff ℝ ∞
      (fun x ↦ (Real.exp (φ x) : ℂ) * Δ (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) x) :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ)).mul
      (hinner.laplacian (m := ∞) (by simp))
  exact Complex.conjCLE.contDiff.comp hprod

/-- `weightedShiftedLaplacianAdj` preserves smoothness ($C^\infty$). -/
theorem contDiff_weightedShiftedLaplacianAdj {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) :
    ContDiff ℝ ∞ (weightedShiftedLaplacianAdj φ ξ ϕ) :=
  (contDiff_weightedLaplacianAdj hφ hϕ).add (contDiff_const.mul hϕ)

/-- `weightedLaplacianAdj` preserves compact support (for any weight `φ`). -/
theorem hasCompactSupport_weightedLaplacianAdj {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕc : HasCompactSupport ϕ) :
    HasCompactSupport (weightedLaplacianAdj φ ϕ) := by
  have hinner : HasCompactSupport (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) :=
    (hϕc.comp_left (map_zero (starRingEnd ℂ))).mul_right
  exact (hinner.laplacian.mul_left).comp_left (map_zero (starRingEnd ℂ))

/-- `weightedShiftedLaplacianAdj` preserves compact support. -/
theorem hasCompactSupport_weightedShiftedLaplacianAdj {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (ξ : ℂ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕc : HasCompactSupport ϕ) :
    HasCompactSupport (weightedShiftedLaplacianAdj φ ξ ϕ) :=
  (hasCompactSupport_weightedLaplacianAdj φ hϕc).add hϕc.mul_left

/-- Smooth compactly supported test functions map into
`MemLp · 2 (Complex.expWeightMeasure volume φ)` under `weightedLaplacianAdj`. -/
theorem memLp_weightedLaplacianAdj {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕc : HasCompactSupport ϕ) :
    MemLp (weightedLaplacianAdj φ ϕ) 2 (Complex.expWeightMeasure volume φ) :=
  Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
    (contDiff_weightedLaplacianAdj hφ hϕ).continuous
    (hasCompactSupport_weightedLaplacianAdj φ hϕc)

/-- Smooth compactly supported test functions map into
`MemLp · 2 (Complex.expWeightMeasure volume φ)` under `weightedShiftedLaplacianAdj`. -/
theorem memLp_weightedShiftedLaplacianAdj {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ)
    (hϕc : HasCompactSupport ϕ) :
    MemLp (weightedShiftedLaplacianAdj φ ξ ϕ) 2 (Complex.expWeightMeasure volume φ) :=
  Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
    (contDiff_weightedShiftedLaplacianAdj hφ ξ hϕ).continuous
    (hasCompactSupport_weightedShiftedLaplacianAdj φ ξ hϕc)

/-- Pointwise additivity of `weightedLaplacianAdj` for $C^2$ functions. -/
theorem weightedLaplacianAdj_add {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (h₁ : ContDiffAt ℝ 2 ϕ₁ x) (h₂ : ContDiffAt ℝ 2 ϕ₂ x) :
    weightedLaplacianAdj φ (ϕ₁ + ϕ₂) x =
      weightedLaplacianAdj φ ϕ₁ x + weightedLaplacianAdj φ ϕ₂ x := by
  have hexp : ContDiffAt ℝ 2 (fun y ↦ (Real.exp (-φ y) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiff_exp.contDiffAt.comp x hφ.neg)
  have hc₁ : ContDiffAt ℝ 2 (fun y ↦ conj (ϕ₁ y) * (Real.exp (-φ y) : ℂ)) x :=
    (Complex.conjCLE.contDiff.contDiffAt.comp x h₁).mul hexp
  have hc₂ : ContDiffAt ℝ 2 (fun y ↦ conj (ϕ₂ y) * (Real.exp (-φ y) : ℂ)) x :=
    (Complex.conjCLE.contDiff.contDiffAt.comp x h₂).mul hexp
  have hfn : (fun y ↦ conj ((ϕ₁ + ϕ₂) y) * (Real.exp (-φ y) : ℂ)) =
      (fun y ↦ conj (ϕ₁ y) * (Real.exp (-φ y) : ℂ)) +
        fun y ↦ conj (ϕ₂ y) * (Real.exp (-φ y) : ℂ) := by
    ext y; simp [Pi.add_apply, add_mul]
  rw [weightedLaplacianAdj_def, hfn, hc₁.laplacian_add hc₂, mul_add, map_add]; rfl

/-- Pointwise complex homogeneity of `weightedLaplacianAdj` for a $C^2$ function. -/
theorem weightedLaplacianAdj_const_mul {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : ℂ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (hϕ : ContDiffAt ℝ 2 ϕ x) :
    weightedLaplacianAdj φ (fun y ↦ c * ϕ y) x = c * weightedLaplacianAdj φ ϕ x := by
  have hexp : ContDiffAt ℝ 2 (fun y ↦ (Real.exp (-φ y) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiff_exp.contDiffAt.comp x hφ.neg)
  have hc : ContDiffAt ℝ 2 (fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)) x :=
    (Complex.conjCLE.contDiff.contDiffAt.comp x hϕ).mul hexp
  have hfn : (fun y ↦ conj (c * ϕ y) * (Real.exp (-φ y) : ℂ)) =
      conj c • fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ) := by
    ext y; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [weightedLaplacianAdj_def, hfn, InnerProductSpace.laplacian_smul (conj c) hc, smul_eq_mul,
    weightedLaplacianAdj_def]
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]; ring

/-- Pointwise complex scalar-multiplication linearity of `weightedLaplacianAdj`. -/
theorem weightedLaplacianAdj_const_smul {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : ℂ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (hϕ : ContDiffAt ℝ 2 ϕ x) :
    weightedLaplacianAdj φ (c • ϕ) x = c * weightedLaplacianAdj φ ϕ x :=
  weightedLaplacianAdj_const_mul c hφ hϕ

/-- Pointwise additivity of `weightedShiftedLaplacianAdj` for $C^2$ functions. -/
theorem weightedShiftedLaplacianAdj_add {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (ξ : ℂ)
    {ϕ₁ ϕ₂ : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (h₁ : ContDiffAt ℝ 2 ϕ₁ x) (h₂ : ContDiffAt ℝ 2 ϕ₂ x) :
    weightedShiftedLaplacianAdj φ ξ (ϕ₁ + ϕ₂) x =
      weightedShiftedLaplacianAdj φ ξ ϕ₁ x + weightedShiftedLaplacianAdj φ ξ ϕ₂ x := by
  simp only [weightedShiftedLaplacianAdj_def, Pi.add_apply, weightedLaplacianAdj_add hφ h₁ h₂]
  ring

/-- Pointwise complex scalar-multiplication linearity of `weightedShiftedLaplacianAdj`. -/
theorem weightedShiftedLaplacianAdj_const_smul {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (ξ c : ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : ContDiffAt ℝ 2 φ x) (hϕ : ContDiffAt ℝ 2 ϕ x) :
    weightedShiftedLaplacianAdj φ ξ (c • ϕ) x = c * weightedShiftedLaplacianAdj φ ξ ϕ x := by
  rw [weightedShiftedLaplacianAdj_def, weightedShiftedLaplacianAdj_def, Pi.smul_apply, smul_eq_mul,
    weightedLaplacianAdj_const_smul c hφ hϕ]
  ring

/-- Formal adjoint identity
$\langle \phi, \Delta u \rangle_\varphi = \langle \Delta_\varphi^* \phi, u \rangle_\varphi$
for weak solutions `HasWeakLaplacian u g`. -/
theorem weightedInner_hasWeakLaplacian_left {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {u g : EuclideanSpace ℝ (Fin n) → ℂ} (hu : HasWeakLaplacian u g)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    weightedInner φ ϕ g = weightedInner φ (weightedLaplacianAdj φ ϕ) u := by
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ conj (ϕ y) * (Real.exp (-φ y) : ℂ)
  have hψ : ContDiff ℝ ∞ ψ :=
    (Complex.conjCLE.contDiff.comp hϕ).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ.neg))
  have hψc : HasCompactSupport ψ := (hϕc.comp_left (map_zero _)).mul_right
  have hlhs : weightedInner φ ϕ g = ∫ x, g x * ψ x := by
    rw [weightedInner_def]; exact integral_congr_ae (ae_of_all _ fun x ↦ by dsimp [ψ]; ring)
  have hrhs : weightedInner φ (weightedLaplacianAdj φ ϕ) u = ∫ x, u x * Δ ψ x := by
    rw [weightedInner_def]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [weightedLaplacianAdj_def, Complex.conj_conj]
    have hexp : (Real.exp (φ x) : ℂ) * (Real.exp (-φ x) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    change (Real.exp (φ x) : ℂ) * Δ ψ x * u x * (Real.exp (-φ x) : ℂ) = u x * Δ ψ x
    linear_combination u x * Δ ψ x * hexp
  rw [hlhs, hrhs, hu.2.2 ψ hψ hψc]

/-- Dual orientation
$\langle \Delta u, \phi \rangle_\varphi = \langle u, \Delta_\varphi^* \phi \rangle_\varphi$
for weak solutions `HasWeakLaplacian u g`. -/
theorem weightedInner_hasWeakLaplacian_right {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {u g : EuclideanSpace ℝ (Fin n) → ℂ} (hu : HasWeakLaplacian u g)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    weightedInner φ g ϕ = weightedInner φ u (weightedLaplacianAdj φ ϕ) := by
  apply (starRingEnd ℂ).injective
  rw [weightedInner_conj_symm, weightedInner_conj_symm]
  exact weightedInner_hasWeakLaplacian_left hφ hu hϕ hϕc

/-- Formal adjoint identity
$\langle \phi, (\Delta + \xi)u \rangle_\varphi =
\langle (\Delta + \xi)_\varphi^* \phi, u \rangle_\varphi$
for weak solutions `HasWeakShiftedLaplacian ξ u f`. -/
theorem weightedInner_hasWeakShiftedLaplacian_left {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {ξ : ℂ} {u f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : HasWeakShiftedLaplacian ξ u f) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    weightedInner φ ϕ f = weightedInner φ (weightedShiftedLaplacianAdj φ ξ ϕ) u := by
  have hlap := weightedInner_hasWeakLaplacian_left hφ
    (hasWeakShiftedLaplacian_iff_hasWeakLaplacian.1 hu) hϕ hϕc
  have hi_ϕf : Integrable (fun x ↦ conj (ϕ x) * f x * (Real.exp (-φ x) : ℂ)) volume := by
    have hcont : Continuous (fun x ↦ conj (ϕ x) * (Real.exp (-φ x) : ℂ)) :=
      (Complex.continuous_conj.comp hϕ.continuous).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg))
    exact (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
      (locallyIntegrable_of_memLpLoc hu.2.1) hcont
      ((hϕc.comp_left (map_zero _)).mul_right)).congr (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hi_ϕu : Integrable (fun x ↦ conj (ϕ x) * (ξ * u x) * (Real.exp (-φ x) : ℂ)) volume := by
    have hcont : Continuous (fun x ↦ conj (ϕ x) * ξ * (Real.exp (-φ x) : ℂ)) :=
      ((Complex.continuous_conj.comp hϕ.continuous).mul continuous_const).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg))
    exact (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
      (locallyIntegrable_of_memLpLoc hu.1) hcont
      (((hϕc.comp_left (map_zero _)).mul_right).mul_right)).congr
        (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hi_adj : Integrable
      (fun x ↦ conj (weightedLaplacianAdj φ ϕ x) * u x * (Real.exp (-φ x) : ℂ)) volume := by
    have hcont : Continuous (fun x ↦ conj (weightedLaplacianAdj φ ϕ x) * (Real.exp (-φ x) : ℂ)) :=
      (Complex.continuous_conj.comp (contDiff_weightedLaplacianAdj hφ hϕ).continuous).mul
        (Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.continuous.neg))
    exact (integrable_mul_of_locallyIntegrable_of_hasCompactSupport
      (locallyIntegrable_of_memLpLoc hu.1) hcont
      (((hasCompactSupport_weightedLaplacianAdj φ hϕc).comp_left (map_zero _)).mul_right)).congr
        (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hlhs : weightedInner φ ϕ (fun x ↦ f x - ξ * u x) =
      weightedInner φ ϕ f - ∫ x, conj (ϕ x) * (ξ * u x) * (Real.exp (-φ x) : ℂ) := by
    rw [weightedInner_def, weightedInner_def, ← integral_sub hi_ϕf hi_ϕu]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp; ring)
  have hrhs : weightedInner φ (weightedShiftedLaplacianAdj φ ξ ϕ) u =
      weightedInner φ (weightedLaplacianAdj φ ϕ) u +
        ∫ x, conj (ϕ x) * (ξ * u x) * (Real.exp (-φ x) : ℂ) := by
    rw [weightedInner_def, weightedInner_def, ← integral_add hi_adj hi_ϕu]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [weightedShiftedLaplacianAdj_def]
    simp only [map_add, map_mul, Complex.conj_conj]; ring
  linear_combination hrhs.symm + hlap - hlhs

/-- Dual orientation
$\langle (\Delta + \xi)u, \phi \rangle_\varphi =
\langle u, (\Delta + \xi)_\varphi^* \phi \rangle_\varphi$
for weak solutions `HasWeakShiftedLaplacian ξ u f`. -/
theorem weightedInner_hasWeakShiftedLaplacian_right {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {ξ : ℂ} {u f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : HasWeakShiftedLaplacian ξ u f) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    weightedInner φ f ϕ = weightedInner φ u (weightedShiftedLaplacianAdj φ ξ ϕ) := by
  apply (starRingEnd ℂ).injective
  rw [weightedInner_conj_symm, weightedInner_conj_symm]
  exact weightedInner_hasWeakShiftedLaplacian_left hφ hu hϕ hϕc

/-- Classical formal adjoint identity
$\langle \phi, \Delta \psi \rangle_\varphi = \langle \Delta_\varphi^* \phi, \psi \rangle_\varphi$
for $C^2$ functions $\psi$. -/
theorem weightedInner_laplacian_eq_weightedLaplacianAdj {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {ϕ ψ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ)
    (hψ : ContDiff ℝ 2 ψ) :
    weightedInner φ ϕ (Δ ψ) = weightedInner φ (weightedLaplacianAdj φ ϕ) ψ :=
  weightedInner_hasWeakLaplacian_left hφ (hasWeakLaplacian_of_contDiff hψ) hϕ hϕc

/-- Classical formal adjoint identity
$\langle \phi, (\Delta + \xi)\psi \rangle_\varphi =
\langle (\Delta + \xi)_\varphi^* \phi, \psi \rangle_\varphi$
for $C^2$ functions $\psi$. -/
theorem weightedInner_shiftedLaplacian_eq_weightedShiftedLaplacianAdj {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ)
    {ϕ ψ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ)
    (hψ : ContDiff ℝ 2 ψ) :
    weightedInner φ ϕ (fun x ↦ Δ ψ x + ξ * ψ x) =
      weightedInner φ (weightedShiftedLaplacianAdj φ ξ ϕ) ψ :=
  weightedInner_hasWeakShiftedLaplacian_left hφ (hasWeakShiftedLaplacian_of_contDiff hψ ξ) hϕ hϕc

end FormalAdjoint

/-! ### Dual-norm solvability criterion via Hahn--Banach and Riesz representation -/

section DualSolvability

private def smoothCompactSubmodule (n : ℕ) : Submodule ℂ (EuclideanSpace ℝ (Fin n) → ℂ) where
  carrier := {ϕ | ContDiff ℝ ∞ ϕ ∧ HasCompactSupport ϕ}
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero⟩
  add_mem' h₁ h₂ := ⟨h₁.1.add h₂.1, h₁.2.add h₂.2⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, h.2.smul_left⟩

private noncomputable def shiftedAdjToLpLinearMap {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ) :
    smoothCompactSubmodule n →ₗ[ℂ] Lp ℂ 2 (Complex.expWeightMeasure volume φ) where
  toFun ϕ := (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2).toLp _
  map_add' ϕ₁ ϕ₂ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_weightedShiftedLaplacianAdj hφ ξ (ϕ₁ + ϕ₂).2.1
      (ϕ₁ + ϕ₂).2.2).coeFn_toLp,
      Lp.coeFn_add ((memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₁.2.1 ϕ₁.2.2).toLp _)
        ((memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₂.2.1 ϕ₂.2.2).toLp _),
      (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₁.2.1 ϕ₁.2.2).coeFn_toLp,
      (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ₂.2.1 ϕ₂.2.2).coeFn_toLp] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
    exact weightedShiftedLaplacianAdj_add ξ (hφ.of_le (by simp)).contDiffAt
      (ϕ₁.2.1.of_le (by simp)).contDiffAt (ϕ₂.2.1.of_le (by simp)).contDiffAt
  map_smul' c ϕ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_weightedShiftedLaplacianAdj hφ ξ (c • ϕ).2.1 (c • ϕ).2.2).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2).toLp _),
      (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2).coeFn_toLp] with x hc hsm h1
    rw [hc, RingHom.id_apply, hsm, Pi.smul_apply, smul_eq_mul, h1]
    exact weightedShiftedLaplacianAdj_const_smul ξ c (hφ.of_le (by simp)).contDiffAt
      (ϕ.2.1.of_le (by simp)).contDiffAt

private noncomputable def testPairingLinearMap {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : MemLp f 2 (Complex.expWeightMeasure volume φ)) :
    smoothCompactSubmodule n →ₗ[ℂ] ℂ where
  toFun ϕ := ⟪hf.toLp f,
    (Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
      ϕ.2.1.continuous ϕ.2.2).toLp ϕ.1⟫_ℂ
  map_add' ϕ₁ ϕ₂ := by
    rw [← inner_add_right]
    refine congrArg _ (Lp.ext ?_)
    have hm1 := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hφ.continuous ϕ₁.2.1.continuous ϕ₁.2.2
    have hm2 := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hφ.continuous ϕ₂.2.1.continuous ϕ₂.2.2
    have hm12 := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hφ.continuous (ϕ₁ + ϕ₂).2.1.continuous (ϕ₁ + ϕ₂).2.2
    filter_upwards [hm12.coeFn_toLp, Lp.coeFn_add (hm1.toLp ϕ₁.1) (hm2.toLp ϕ₂.1),
      hm1.coeFn_toLp, hm2.coeFn_toLp] with x h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]; rfl
  map_smul' c ϕ := by
    rw [RingHom.id_apply, smul_eq_mul, ← inner_smul_right]
    refine congrArg _ (Lp.ext ?_)
    have hm := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hφ.continuous ϕ.2.1.continuous ϕ.2.2
    have hmc := Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      (μ := volume) hφ.continuous (c • ϕ).2.1.continuous (c • ϕ).2.2
    filter_upwards [hmc.coeFn_toLp, Lp.coeFn_smul c (hm.toLp ϕ.1), hm.coeFn_toLp] with x hc hsm h1
    rw [hc, hsm, Pi.smul_apply, h1]; rfl

private lemma weightedShiftedLaplacianAdj_conj_mul_exp {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {ξ : ℂ} {ψ : EuclideanSpace ℝ (Fin n) → ℂ}
    (x : EuclideanSpace ℝ (Fin n)) :
    weightedShiftedLaplacianAdj φ ξ (fun y ↦ conj (ψ y) * (Real.exp (φ y) : ℂ)) x =
      (Real.exp (φ x) : ℂ) * conj (Δ ψ x + ξ * ψ x) := by
  have hinner : (fun y ↦ conj (conj (ψ y) * (Real.exp (φ y) : ℂ)) * (Real.exp (-φ y) : ℂ)) = ψ :=
    by
    ext y
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    have hexp : (Real.exp (φ y) : ℂ) * (Real.exp (-φ y) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
    linear_combination ψ y * hexp
  rw [weightedShiftedLaplacianAdj_def, weightedLaplacianAdj_def, hinner]
  simp only [map_add, map_mul, Complex.conj_ofReal]
  ring

/-- Existence of a smooth compactly supported test function on $\mathbb{R}^n$ ($n \ge 1$) whose
image under $(\Delta + \xi)_\varphi^*$ has strictly positive weighted norm. -/
theorem exists_testFunction_weightedNorm_weightedShiftedLaplacianAdj_pos {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ) :
    ∃ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ ∧ HasCompactSupport ϕ ∧
      0 < weightedNorm φ (weightedShiftedLaplacianAdj φ ξ ϕ) := by
  let η : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖x‖ ^ 2 * η x
  have hχ : ContDiff ℝ ∞ χ := (contDiff_norm_sq ℝ).mul η.contDiff
  have hχc : HasCompactSupport χ := η.hasCompactSupport.mul_left
  let ψ : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (χ x : ℂ)
  have hψ : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hχ
  have hψc : HasCompactSupport ψ := hχc.comp_left Complex.ofReal_zero
  let ϕ : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ conj (ψ x) * (Real.exp (φ x) : ℂ)
  have hϕ : ContDiff ℝ ∞ ϕ :=
    (Complex.conjCLE.contDiff.comp hψ).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ))
  have hϕc : HasCompactSupport ϕ := (hψc.comp_left (map_zero _)).mul_right
  refine ⟨ϕ, hϕ, hϕc, ?_⟩
  let g := weightedShiftedLaplacianAdj φ ξ ϕ
  have hg : ContDiff ℝ ∞ g := contDiff_weightedShiftedLaplacianAdj hφ ξ hϕ
  have hgc : HasCompactSupport g := hasCompactSupport_weightedShiftedLaplacianAdj φ ξ hϕc
  have hχ_nhds : χ =ᶠ[𝓝 0] fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) zero_lt_one] with x hx
    simp [χ, η.one_of_mem_closedBall hx]
  have hΔχ0 : Δ χ 0 = 2 * (n : ℝ) := by
    rw [(InnerProductSpace.laplacian_congr_nhds hχ_nhds).eq_of_nhds, TauCeti.laplacian_norm_sq,
      finrank_euclideanSpace_fin]
  have hΔψ0 : Δ ψ 0 = (2 * (n : ℝ) : ℂ) := by
    have hc2 : ContDiffAt ℝ 2 χ 0 := (hχ.of_le (by simp)).contDiffAt
    change Δ (Complex.ofRealCLM ∘ χ) 0 = _
    rw [hc2.laplacian_CLM_comp_left]
    simp [hΔχ0]
  have hψ0 : ψ 0 = 0 := by simp [ψ, χ]
  have hg0 : g 0 ≠ 0 := by
    dsimp [g, ϕ]
    rw [weightedShiftedLaplacianAdj_conj_mul_exp, hΔψ0, hψ0, mul_zero, add_zero]
    have hexp0 : (Real.exp (φ 0) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
    have hn0 : conj (2 * (n : ℂ)) ≠ 0 := by
      simp only [map_mul, map_ofNat, Complex.conj_natCast]
      exact mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    exact mul_ne_zero hexp0 hn0
  let w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ‖g x‖ ^ 2 * Real.exp (-φ x)
  have hw_cont : Continuous w :=
    (hg.continuous.norm.pow 2).mul (Real.continuous_exp.comp hφ.continuous.neg)
  have hw_cpt : HasCompactSupport w :=
    ((hgc.comp_left norm_zero).comp_left (zero_pow two_ne_zero)).mul_right
  have hw0 : w 0 ≠ 0 :=
    (mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hg0)) (Real.exp_pos _)).ne'
  have hpos : 0 < ∫ x, w x ∂volume :=
    hw_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hw_cpt
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hw0
  exact Real.sqrt_pos.mpr hpos

/-- Necessary and sufficient dual-norm condition (for arbitrary dimension $n \in \mathbb{N}$ and
nonnegative bound $c \ge 0$) for the existence of a global weak solution
$u \in L^2(\mathbb{R}^n, e^{-\varphi})$ to $\Delta u + \xi u = f$ satisfying
$\|u\|_\varphi^2 \le c$. -/
theorem exists_weakShiftedLaplacian_le_iff_of_nonneg {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemLp f 2 (Complex.expWeightMeasure volume φ))
    {c : ℝ} (hc : 0 ≤ c) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume φ) ∧
      HasWeakShiftedLaplacian ξ u f ∧
      weightedNorm φ u ^ 2 ≤ c) ↔
    ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
      ‖weightedInner φ f ϕ‖ ^ 2 ≤
        c * weightedNorm φ (weightedShiftedLaplacianAdj φ ξ ϕ) ^ 2 := by
  have hφ_meas : Measurable φ := hφ.continuous.measurable
  constructor
  · rintro ⟨u, hu_mem, hu_weak, hu_norm⟩ ϕ hϕ hϕc
    rw [weightedInner_hasWeakShiftedLaplacian_right hφ hu_weak hϕ hϕc]
    exact (norm_weightedInner_sq_le hφ_meas hu_mem
      (memLp_weightedShiftedLaplacianAdj hφ ξ hϕ hϕc)).trans
        (mul_le_mul_of_nonneg_right hu_norm (sq_nonneg _))
  · intro hbound
    let T := shiftedAdjToLpLinearMap hφ ξ
    let V := LinearMap.range T
    let Vbar := V.topologicalClosure
    let e : smoothCompactSubmodule n →ₗ[ℂ] Vbar :=
      T.codRestrict Vbar fun ϕ ↦ V.le_topologicalClosure (LinearMap.mem_range_self T ϕ)
    have he_dense : DenseRange e := fun y ↦ mem_closure_iff_nhds.2 fun U hU ↦ by
      rw [nhds_induced] at hU
      obtain ⟨W, hW_nhds, hWU⟩ := hU
      obtain ⟨_, hw_W, ϕ, rfl⟩ := mem_closure_iff_nhds.1 y.2 W hW_nhds
      exact ⟨e ϕ, hWU hw_W, ⟨ϕ, rfl⟩⟩
    let L := testPairingLinearMap hφ hf
    have hL_bound (ϕ : smoothCompactSubmodule n) : ‖L ϕ‖ ≤ √c * ‖e ϕ‖ := by
      have hL_eq : L ϕ = weightedInner φ f ϕ.1 :=
        inner_toLp_eq_weightedInner hφ_meas hf
          (Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
            ϕ.2.1.continuous ϕ.2.2)
      have he_eq : ‖e ϕ‖ = weightedNorm φ (weightedShiftedLaplacianAdj φ ξ ϕ.1) :=
        norm_toLp_eq_weightedNorm hφ_meas (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2)
      rw [hL_eq, he_eq, ← Real.sqrt_sq (norm_nonneg (weightedInner φ f ϕ.1)),
        ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg c) (weightedNorm_nonneg _ _))]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt hc]
      exact hbound ϕ.1 ϕ.2.1 ϕ.2.2
    let ℓ : StrongDual ℂ Vbar := L.extendOfNorm e
    have hℓ_norm : ‖ℓ‖ ≤ √c :=
      LinearMap.opNorm_extendOfNorm_le he_dense (Real.sqrt_nonneg c) hL_bound
    let u_sub : Vbar := (InnerProductSpace.toDual ℂ Vbar).symm ℓ
    let u_lp : Lp ℂ 2 (Complex.expWeightMeasure volume φ) := u_sub.1
    let u : EuclideanSpace ℝ (Fin n) → ℂ := u_lp
    have hu_mem : MemLp u 2 (Complex.expWeightMeasure volume φ) := Lp.memLp u_lp
    have hu_toLp : u_lp = hu_mem.toLp u := Lp.ext hu_mem.coeFn_toLp.symm
    have hu_norm : weightedNorm φ u ^ 2 ≤ c := by
      rw [← norm_toLp_sq_eq_weightedNorm_sq hφ_meas hu_mem, ← hu_toLp]
      have hle : ‖u_lp‖ ≤ √c :=
        (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℂ Vbar).symm ℓ).trans_le hℓ_norm
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hc)
    have hpair (ϕ : smoothCompactSubmodule n) :
        weightedInner φ u (weightedShiftedLaplacianAdj φ ξ ϕ.1) = weightedInner φ f ϕ.1 := by
      have h1 : ⟪u_sub, e ϕ⟫_ℂ = L ϕ :=
        InnerProductSpace.toDual_symm_apply.trans
          (LinearMap.extendOfNorm_eq he_dense ⟨√c, hL_bound⟩ ϕ)
      have hlhs : ⟪u_sub, e ϕ⟫_ℂ = weightedInner φ u (weightedShiftedLaplacianAdj φ ξ ϕ.1) := by
        change ⟪u_lp, (memLp_weightedShiftedLaplacianAdj hφ ξ ϕ.2.1 ϕ.2.2).toLp _⟫_ℂ = _
        rw [hu_toLp, inner_toLp_eq_weightedInner hφ_meas]
      have hrhs : L ϕ = weightedInner φ f ϕ.1 :=
        inner_toLp_eq_weightedInner hφ_meas hf
          (Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
            ϕ.2.1.continuous ϕ.2.2)
      exact hlhs.symm.trans (h1.trans hrhs)
    refine ⟨u, hu_mem, ⟨memLpLoc_of_memLp_expWeightMeasure hφ.continuous hu_mem,
      memLpLoc_of_memLp_expWeightMeasure hφ.continuous hf, fun ψ hψ hψc ↦ ?_⟩, hu_norm⟩
    let ϕ_fn : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ conj (ψ x) * (Real.exp (φ x) : ℂ)
    have hϕ_mem : ϕ_fn ∈ smoothCompactSubmodule n :=
      ⟨(Complex.conjCLE.contDiff.comp hψ).mul
        (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp hφ)),
        (hψc.comp_left (map_zero _)).mul_right⟩
    have hid := congrArg conj (hpair ⟨ϕ_fn, hϕ_mem⟩)
    have hlhs : conj (weightedInner φ u (weightedShiftedLaplacianAdj φ ξ ϕ_fn)) =
        ∫ x, u x * (Δ ψ x + ξ * ψ x) := by
      rw [weightedInner_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [ϕ_fn]
      rw [weightedShiftedLaplacianAdj_conj_mul_exp]
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      have hexp : (Real.exp (φ x) : ℂ) * (Real.exp (-φ x) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      linear_combination u x * (Δ ψ x + ξ * ψ x) * hexp
    have hrhs : conj (weightedInner φ f ϕ_fn) = ∫ x, f x * ψ x := by
      rw [weightedInner_def, ← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp [ϕ_fn]
      simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
      have hexp : (Real.exp (φ x) : ℂ) * (Real.exp (-φ x) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      linear_combination f x * ψ x * hexp
    exact hlhs.symm.trans (hid.trans hrhs)

/-- Necessary and sufficient dual-norm condition on $\mathbb{R}^n$ ($n \ge 1$, for an arbitrary
real constant $c \in \mathbb{R}$) for the existence of a global weak solution
$u \in L^2(\mathbb{R}^n, e^{-\varphi})$ to $\Delta u + \xi u = f$ satisfying
$\|u\|_\varphi^2 \le c$. -/
theorem exists_weakShiftedLaplacian_le_iff {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : MemLp f 2 (Complex.expWeightMeasure volume φ))
    (c : ℝ) :
    (∃ u : EuclideanSpace ℝ (Fin n) → ℂ,
      MemLp u 2 (Complex.expWeightMeasure volume φ) ∧
      HasWeakShiftedLaplacian ξ u f ∧
      weightedNorm φ u ^ 2 ≤ c) ↔
    ∀ ϕ : EuclideanSpace ℝ (Fin n) → ℂ, ContDiff ℝ ∞ ϕ → HasCompactSupport ϕ →
      ‖weightedInner φ f ϕ‖ ^ 2 ≤
        c * weightedNorm φ (weightedShiftedLaplacianAdj φ ξ ϕ) ^ 2 := by
  by_cases hc : 0 ≤ c
  · exact exists_weakShiftedLaplacian_le_iff_of_nonneg hφ ξ hf hc
  · push Not at hc
    constructor
    · rintro ⟨u, -, -, hu_norm⟩
      linarith [sq_nonneg (weightedNorm φ u)]
    · intro hbound
      obtain ⟨ϕ, hϕ, hϕc, hpos⟩ :=
        exists_testFunction_weightedNorm_weightedShiftedLaplacianAdj_pos hn hφ ξ
      have hle := hbound ϕ hϕ hϕc
      have hneg : c * weightedNorm φ (weightedShiftedLaplacianAdj φ ξ ϕ) ^ 2 < 0 :=
        mul_neg_of_neg_of_pos hc (sq_pos_of_pos hpos)
      linarith [sq_nonneg ‖weightedInner φ f ϕ‖]

end DualSolvability

/-! ### Commutator identity and norm decomposition of $(\Delta + \xi)_\varphi^*$ -/

section ShiftedAdjointNormIdentity

/-- Pointwise commutator cancellation
$(\Delta + \xi)(\Delta + \xi)_\varphi^* \phi - (\Delta + \xi)_\varphi^*(\Delta + \xi)\phi =
\Delta(\Delta_\varphi^* \phi) - \Delta_\varphi^*(\Delta \phi)$ for smooth $\varphi$ and $\phi$. -/
theorem shiftedCommutator_eq {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (ξ : ℂ) {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Δ (weightedShiftedLaplacianAdj φ ξ ϕ) x + ξ * weightedShiftedLaplacianAdj φ ξ ϕ x) -
        weightedShiftedLaplacianAdj φ ξ (fun y ↦ Δ ϕ y + ξ * ϕ y) x =
      Δ (weightedLaplacianAdj φ ϕ) x - weightedLaplacianAdj φ (Δ ϕ) x := by
  have hφ2 : ContDiffAt ℝ 2 φ x := (hφ.of_le (by simp)).contDiffAt
  have hϕ2 : ContDiffAt ℝ 2 ϕ x := (hϕ.of_le (by simp)).contDiffAt
  have hadj2 : ContDiffAt ℝ 2 (weightedLaplacianAdj φ ϕ) x :=
    ((contDiff_weightedLaplacianAdj hφ hϕ).of_le (by simp)).contDiffAt
  have hΔϕ2 : ContDiffAt ℝ 2 (Δ ϕ) x :=
    ((hϕ.laplacian (m := ∞) (by simp)).of_le (by simp)).contDiffAt
  have hξϕ2 : ContDiffAt ℝ 2 (conj ξ • ϕ) x := hϕ2.const_smul (conj ξ)
  have hξϕ2' : ContDiffAt ℝ 2 (ξ • ϕ) x := hϕ2.const_smul ξ
  have h1 : Δ (weightedShiftedLaplacianAdj φ ξ ϕ) x =
      Δ (weightedLaplacianAdj φ ϕ) x + conj ξ * Δ ϕ x := by
    have hfn : weightedShiftedLaplacianAdj φ ξ ϕ = weightedLaplacianAdj φ ϕ + conj ξ • ϕ := by
      ext y; simp [weightedShiftedLaplacianAdj_def]
    rw [hfn, hadj2.laplacian_add hξϕ2, InnerProductSpace.laplacian_smul (conj ξ) hϕ2, smul_eq_mul]
  have h2 : weightedShiftedLaplacianAdj φ ξ (fun y ↦ Δ ϕ y + ξ * ϕ y) x =
      weightedLaplacianAdj φ (Δ ϕ) x + ξ * weightedLaplacianAdj φ ϕ x +
        conj ξ * (Δ ϕ x + ξ * ϕ x) := by
    have hfn : (fun y ↦ Δ ϕ y + ξ * ϕ y) = Δ ϕ + ξ • ϕ := by ext y; simp
    rw [hfn, weightedShiftedLaplacianAdj_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      weightedLaplacianAdj_add hφ2 hΔϕ2 hξϕ2', weightedLaplacianAdj_const_smul ξ hφ2 hϕ2]
  rw [h1, h2, weightedShiftedLaplacianAdj_def]
  ring

/-- Complex-valued norm-square decomposition
$\|(\Delta + \xi)_\varphi^* \phi\|_\varphi^2 = \|(\Delta + \xi)\phi\|_\varphi^2 +
\langle \phi, \Delta(\Delta_\varphi^* \phi) - \Delta_\varphi^*(\Delta \phi) \rangle_\varphi$
for smooth $\varphi$ and compactly supported smooth $\phi$. -/
theorem weightedNorm_sq_weightedShiftedLaplacianAdj_complex {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    ((weightedNorm φ (weightedShiftedLaplacianAdj φ ξ ϕ) ^ 2 : ℝ) : ℂ) =
      ((weightedNorm φ (fun x ↦ Δ ϕ x + ξ * ϕ x) ^ 2 : ℝ) : ℂ) +
        weightedInner φ ϕ
          (fun x ↦ Δ (weightedLaplacianAdj φ ϕ) x - weightedLaplacianAdj φ (Δ ϕ) x) := by
  let H : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun w x ↦ Δ w x + ξ * w x
  let Hadj : (EuclideanSpace ℝ (Fin n) → ℂ) → EuclideanSpace ℝ (Fin n) → ℂ :=
    weightedShiftedLaplacianAdj φ ξ
  have hHϕ_smooth : ContDiff ℝ ∞ (H ϕ) :=
    (hϕ.laplacian (m := ∞) (by simp)).add (contDiff_const.mul hϕ)
  have hHϕ_cpt : HasCompactSupport (H ϕ) := hϕc.laplacian.add hϕc.mul_left
  have hHadjϕ_smooth : ContDiff ℝ ∞ (Hadj ϕ) := contDiff_weightedShiftedLaplacianAdj hφ ξ hϕ
  have hHHadj_smooth : ContDiff ℝ ∞ (H (Hadj ϕ)) :=
    (hHadjϕ_smooth.laplacian (m := ∞) (by simp)).add (contDiff_const.mul hHadjϕ_smooth)
  have hHHadj_cpt : HasCompactSupport (H (Hadj ϕ)) :=
    (hasCompactSupport_weightedShiftedLaplacianAdj φ ξ hϕc).laplacian.add
      (hasCompactSupport_weightedShiftedLaplacianAdj φ ξ hϕc).mul_left
  have hHadjH_smooth : ContDiff ℝ ∞ (Hadj (H ϕ)) :=
    contDiff_weightedShiftedLaplacianAdj hφ ξ hHϕ_smooth
  have hHadjH_cpt : HasCompactSupport (Hadj (H ϕ)) :=
    hasCompactSupport_weightedShiftedLaplacianAdj φ ξ hHϕ_cpt
  have hm_ϕ : MemLp ϕ 2 (Complex.expWeightMeasure volume φ) :=
    Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport
      hφ.continuous hϕ.continuous hϕc
  have hm_HHadj : MemLp (H (Hadj ϕ)) 2 (Complex.expWeightMeasure volume φ) :=
    Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
      hHHadj_smooth.continuous hHHadj_cpt
  have hm_HadjH : MemLp (Hadj (H ϕ)) 2 (Complex.expWeightMeasure volume φ) :=
    Complex.memLp_two_expWeightMeasure_of_continuous_hasCompactSupport hφ.continuous
      hHadjH_smooth.continuous hHadjH_cpt
  have step1 : ((weightedNorm φ (Hadj ϕ) ^ 2 : ℝ) : ℂ) = weightedInner φ ϕ (H (Hadj ϕ)) := by
    rw [← weightedInner_self_eq_weightedNorm_sq,
      ← weightedInner_shiftedLaplacian_eq_weightedShiftedLaplacianAdj hφ ξ hϕ hϕc
        (hHadjϕ_smooth.of_le (by simp))]
  have step2 : weightedInner φ ϕ (Hadj (H ϕ)) = ((weightedNorm φ (H ϕ) ^ 2 : ℝ) : ℂ) := by
    have h := weightedInner_hasWeakShiftedLaplacian_right hφ
      (hasWeakShiftedLaplacian_of_contDiff (hϕ.of_le (by simp)) ξ) hHϕ_smooth hHϕ_cpt
    rw [← weightedInner_self_eq_weightedNorm_sq]
    exact h.symm
  have step3 : weightedInner φ ϕ (H (Hadj ϕ)) =
      weightedInner φ ϕ (Hadj (H ϕ)) + weightedInner φ ϕ (H (Hadj ϕ) - Hadj (H ϕ)) := by
    rw [weightedInner_sub_right hφ.continuous.measurable hm_ϕ hm_HHadj hm_HadjH]
    ring
  have hcomm : H (Hadj ϕ) - Hadj (H ϕ) =
      fun x ↦ Δ (weightedLaplacianAdj φ ϕ) x - weightedLaplacianAdj φ (Δ ϕ) x :=
    funext (shiftedCommutator_eq hφ ξ hϕ)
  rw [step1, step3, step2, hcomm]

/-- Real-valued norm-square decomposition
$\|(\Delta + \xi)_\varphi^* \phi\|_\varphi^2 = \|(\Delta + \xi)\phi\|_\varphi^2 +
\mathrm{Re}\,\langle \phi, \Delta(\Delta_\varphi^* \phi) -
\Delta_\varphi^*(\Delta \phi) \rangle_\varphi$
for smooth $\varphi$ and compactly supported smooth $\phi$. -/
theorem weightedNorm_sq_weightedShiftedLaplacianAdj {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContDiff ℝ ∞ φ) (ξ : ℂ)
    {ϕ : EuclideanSpace ℝ (Fin n) → ℂ} (hϕ : ContDiff ℝ ∞ ϕ) (hϕc : HasCompactSupport ϕ) :
    weightedNorm φ (weightedShiftedLaplacianAdj φ ξ ϕ) ^ 2 =
      weightedNorm φ (fun x ↦ Δ ϕ x + ξ * ϕ x) ^ 2 +
        (weightedInner φ ϕ
          (fun x ↦ Δ (weightedLaplacianAdj φ ϕ) x - weightedLaplacianAdj φ (Δ ϕ) x)).re := by
  have h := congrArg Complex.re (weightedNorm_sq_weightedShiftedLaplacianAdj_complex hφ ξ hϕ hϕc)
  simpa only [Complex.add_re, Complex.ofReal_re] using h

end ShiftedAdjointNormIdentity

end Papers.arxiv_2106_03938
