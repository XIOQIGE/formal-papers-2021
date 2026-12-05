module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Estrada, Kevin Kellinsky-Gonzalez,
   "Distributional Point Values and Delta Sequences", arXiv:2102.13641 (v1),
   https://arxiv.org/abs/2102.13641. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Distribution.Homogeneous.Polar
public import PaperLib.Analysis.Distribution.Radial.Projection
public import TauCeti.Analysis.Distribution.TestFunction.Translation

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.Convergence

/-!
# Core Definitions and Structural Preliminaries for Distributional Point Values

This module defines the distributional translation-dilation pairings `f(x₀ + ε x)`,
Łojasiewicz's distributional point values `(2.1)`, one-sided distributional limits and
thick distributional point values `(2.4)`–`(2.7)`, symmetric point values `(7.8)`–`(7.11)`,
radial distributional point values `(7.20)`, delta sequences `(5.1)`, rescaled and standard
delta sequences `(5.3)`, point values with respect to families of delta sequences
`(5.5)`–`(5.6)`, and establishes the Section 2 structural results (`(2.2)`–`(2.7)`).

## Main declarations

* `Papers.«arxiv-2102.13641».translateTest`, `Papers.«arxiv-2102.13641».translateTestCLM`,
  `Papers.«arxiv-2102.13641».translateDist`, `Papers.«arxiv-2102.13641».translateDilateTest`,
  `Papers.«arxiv-2102.13641».translateDilateDist`: distributional pullback `f(x₀ + ε x)`.
* `Papers.«arxiv-2102.13641».HasDistributionalPointValue`,
  `Papers.«arxiv-2102.13641».HasOneSidedDistributionalLimit`,
  `Papers.«arxiv-2102.13641».HasThickPointValue`,
  `Papers.«arxiv-2102.13641».HasThickRadialLim`,
  `Papers.«arxiv-2102.13641».HasSymmetricPointValue`,
  `Papers.«arxiv-2102.13641».HasRadialPointValue`: distributional point value notions.
* `Papers.«arxiv-2102.13641».IsPosNormalizedTest`, `Papers.«arxiv-2102.13641».IsDeltaSeq`,
  `Papers.«arxiv-2102.13641».IsTestDeltaSeq`, `Papers.«arxiv-2102.13641».rescaledTest`,
  `Papers.«arxiv-2102.13641».standardDeltaSeq`,
  `Papers.«arxiv-2102.13641».HasDeltaPointValue`,
  `Papers.«arxiv-2102.13641».stdPosNormFamily`,
  `Papers.«arxiv-2102.13641».stdEvenPosNormFamily`,
  `Papers.«arxiv-2102.13641».stdRadialPosNormFamily`,
  `Papers.«arxiv-2102.13641».allPosNormFamily`: delta sequences and test-function families.
* `Papers.«arxiv-2102.13641».oneSidedDistributionalLimit_isPosHomogeneous_zero`,
  `Papers.«arxiv-2102.13641».oneSidedDistributionalLimit_jump_real`,
  `Papers.«arxiv-2102.13641».distributionalPointValue_of_tendsto_translateDilate`,
  `Papers.«arxiv-2102.13641».exists_sphereDistribution_of_isPosHomogeneous_zero`,
  `Papers.«arxiv-2102.13641».thickPointValue_iff_exists_oneSidedDistributionalLimit`,
  `Papers.«arxiv-2102.13641».thickRadialLim_of_thickPointValue`: Section 2 preliminaries.

## Source correspondence

* `main.tex` (`arXiv:2102.13641v1`, Sections 2, 5, and 7):
  * `(1.1)`–`(1.2)`, `(2.1)`: `HasDistributionalPointValue`.
  * `(2.2)`–`(2.3)`:
    `oneSidedDistributionalLimit_jump_real`, `distributionalPointValue_of_tendsto_translateDilate`.
  * `(2.4)`–`(2.7)`:
    `oneSidedDistributionalLimit_isPosHomogeneous_zero`,
    `exists_sphereDistribution_of_isPosHomogeneous_zero`,
    `thickPointValue_iff_exists_oneSidedDistributionalLimit`, `thickRadialLim_of_thickPointValue`.
  * `(5.1)`, `(5.3)`, `(5.5)`–`(5.6)`: `IsDeltaSeq`, `IsTestDeltaSeq`, `rescaledTest`,
    `standardDeltaSeq`, `HasDeltaPointValue`, `stdPosNormFamily`, `stdEvenPosNormFamily`,
    `stdRadialPosNormFamily`, `allPosNormFamily`.
  * `(7.8)`: `HasSymmetricPointValue`.
  * `(7.20)`: `HasRadialPointValue`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13641

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Interval NNReal RealInnerProductSpace Topology

/-! ### Translation and dilation pullback on test functions and distributions -/

section TranslationDilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Translate a test function `φ : 𝓓((⊤ : Opens E), ℝ)` by `x₀`, sending `y ↦ φ (y - x₀)`. -/
def translateTest (x₀ : E) (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  TauCeti.translateTestFunction (mapsTo_univ (· + x₀) ((⊤ : Opens E) : Set E)) φ

/-- Definitional unfolding of `translateTest`. -/
theorem translateTest_def (x₀ : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    translateTest x₀ φ =
      TauCeti.translateTestFunction (mapsTo_univ (· + x₀) ((⊤ : Opens E) : Set E)) φ := by
  unfold translateTest; rfl

/-- Pointwise evaluation of `translateTest`. -/
@[simp, grind =]
theorem translateTest_apply (x₀ : E) (φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    translateTest x₀ φ y = φ (y - x₀) := by
  rw [translateTest_def, TauCeti.translateTestFunction_apply]

/-- Continuous linear translation operator `φ ↦ (y ↦ φ (y - x₀))` on `𝓓((⊤ : Opens E), ℝ)`. -/
def translateTestCLM (x₀ : E) : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
  TestFunction.mkCLM ℝ
    (translateTest x₀)
    (fun φ ψ ↦ by ext y; simp)
    (fun c φ ↦ by ext y; simp)
    (fun K _ ↦ by
      let K' : Compacts E :=
        ⟨(· + x₀) '' (K : Set E), K.isCompact.image (continuous_id.add continuous_const)⟩
      let L : 𝓓_{K}(E, ℝ) →ₗ[ℝ] 𝓓_{K'}(E, ℝ) :=
        { toFun := fun g ↦ ⟨fun y ↦ g (y - x₀),
            g.contDiff.comp (contDiff_id.sub contDiff_const),
            fun y hy ↦ g.zero_on_compl fun hm ↦ hy ⟨y - x₀, hm, sub_add_cancel y x₀⟩⟩
          map_add' := fun _ _ ↦ by ext y; rfl
          map_smul' := fun _ _ ↦ by ext y; rfl }
      let Lcont : 𝓓_{K}(E, ℝ) →L[ℝ] 𝓓_{K'}(E, ℝ) :=
        { toLinearMap := L
          cont := by
            refine WithSeminorms.continuous_of_isBounded
              (ContDiffMapSupportedIn.withSeminorms ..)
              (ContDiffMapSupportedIn.withSeminorms ..) L (.of_real fun i ↦ ⟨{i}, 1, fun g ↦ ?_⟩)
            rw [Finset.sup_singleton, one_mul]
            refine (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (apply_nonneg _ _) i (L g)).2
              fun y _ ↦ ?_
            have hcomp : (L g : E → ℝ) = fun z : E ↦ g (z + (-x₀)) := by
              ext z; change g (z - x₀) = g (z + (-x₀)); rw [sub_eq_add_neg]
            change ‖iteratedFDeriv ℝ i (fun z : E ↦ L g z) y‖ ≤ _
            rw [show (fun z : E ↦ L g z) = (L g : E → ℝ) from rfl, hcomp,
              iteratedFDeriv_comp_add_right]
            simpa [sub_eq_add_neg] using
              (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ (f := g)
                (i := i) (x := y - x₀)) }
      exact ((TestFunction.continuous_ofSupportedIn (K := K') (subset_univ _)).comp
        Lcont.continuous).congr fun g ↦ by
          ext y
          rw [Function.comp_apply, Function.comp_apply, TestFunction.coe_ofSupportedIn,
            translateTest_apply, TestFunction.coe_ofSupportedIn]
          rfl)

/-- Pointwise evaluation of `translateTestCLM`. -/
@[simp, grind =]
theorem translateTestCLM_apply (x₀ : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    translateTestCLM x₀ φ = translateTest x₀ φ := by
  unfold translateTestCLM; rfl

/-- Shifted distribution `x ↦ f(x₀ + x)` in `𝓓'((⊤ : Opens E), ℝ)`, defined via
`⟨f(x₀ + x), φ(x)⟩ = ⟨f(y), φ(y - x₀)⟩`. -/
def translateDist (x₀ : E) (f : 𝓓'((⊤ : Opens E), ℝ)) : 𝓓'((⊤ : Opens E), ℝ) :=
  f.comp (translateTestCLM x₀)

/-- Definitional unfolding of `translateDist`. -/
theorem translateDist_def (x₀ : E) (f : 𝓓'((⊤ : Opens E), ℝ)) :
    translateDist x₀ f = f.comp (translateTestCLM x₀) := by
  unfold translateDist; rfl

/-- Pairing evaluation of `translateDist x₀ f` on a test function `φ`. -/
@[simp, grind =]
theorem translateDist_apply (x₀ : E) (f : 𝓓'((⊤ : Opens E), ℝ)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    translateDist x₀ f φ = f (translateTest x₀ φ) := by
  unfold translateDist; rfl

/-- Dual test function `y ↦ |ε|^(-d) φ(ε⁻¹ • (y - x₀))` representing `f(x₀ + ε x)` paired
against `φ(x)` for nonzero `ε`. -/
def translateDilateTest (x₀ : E) {ε : ℝ} (hε : ε ≠ 0) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    𝓓((⊤ : Opens E), ℝ) :=
  (|ε| ^ (-(Module.finrank ℝ E : ℝ))) •
    translateTest x₀ (TestFunction.dilateCLM hε (mapsTo_univ _ _) φ)

/-- Definitional unfolding of `translateDilateTest`. -/
theorem translateDilateTest_def (x₀ : E) {ε : ℝ} (hε : ε ≠ 0) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    translateDilateTest x₀ hε φ =
      (|ε| ^ (-(Module.finrank ℝ E : ℝ))) •
        translateTest x₀ (TestFunction.dilateCLM hε (mapsTo_univ _ _) φ) := by
  unfold translateDilateTest; rfl

/-- Pointwise evaluation of `translateDilateTest`. -/
@[simp, grind =]
theorem translateDilateTest_apply (x₀ : E) {ε : ℝ} (hε : ε ≠ 0)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    translateDilateTest x₀ hε φ y =
      |ε| ^ (-(Module.finrank ℝ E : ℝ)) * φ (ε⁻¹ • (y - x₀)) := by
  unfold translateDilateTest
  simp [smul_eq_mul]

/-- Rescaled and shifted distribution `x ↦ f(x₀ + ε • x)` for `ε ≠ 0`, defined by
`⟨f(x₀ + ε • x), φ(x)⟩ = |ε|^(-d) ⟨f(y), φ(ε⁻¹ • (y - x₀))⟩`. -/
def translateDilateDist (x₀ : E) {ε : ℝ} (hε : ε ≠ 0) (f : 𝓓'((⊤ : Opens E), ℝ)) :
    𝓓'((⊤ : Opens E), ℝ) :=
  (|ε| ^ (-(Module.finrank ℝ E : ℝ))) •
    (translateDist x₀ f).comp (TestFunction.dilateCLM hε (mapsTo_univ _ _))

/-- Definitional unfolding of `translateDilateDist`. -/
theorem translateDilateDist_def (x₀ : E) {ε : ℝ} (hε : ε ≠ 0) (f : 𝓓'((⊤ : Opens E), ℝ)) :
    translateDilateDist x₀ hε f =
      (|ε| ^ (-(Module.finrank ℝ E : ℝ))) •
        (translateDist x₀ f).comp (TestFunction.dilateCLM hε (mapsTo_univ _ _)) := by
  unfold translateDilateDist; rfl

/-- Pairing evaluation of `translateDilateDist x₀ hε f` on a test function `φ`. -/
@[simp, grind =]
theorem translateDilateDist_apply (x₀ : E) {ε : ℝ} (hε : ε ≠ 0)
    (f : 𝓓'((⊤ : Opens E), ℝ)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    translateDilateDist x₀ hε f φ = f (translateDilateTest x₀ hε φ) := by
  rw [translateDilateDist_def, translateDilateTest_def]
  change (|ε| ^ (-(Module.finrank ℝ E : ℝ))) •
      translateDist x₀ f (TestFunction.dilateCLM hε (mapsTo_univ _ _) φ) =
    f ((|ε| ^ (-(Module.finrank ℝ E : ℝ))) •
      translateTest x₀ (TestFunction.dilateCLM hε (mapsTo_univ _ _) φ))
  rw [translateDist_apply, map_smul]

/-- Translation to `0` is the identity on test functions. -/
@[simp]
theorem translateTest_zero (φ : 𝓓((⊤ : Opens E), ℝ)) : translateTest 0 φ = φ := by
  ext y; simp

/-- Translation to `0` is the identity on distributions. -/
@[simp]
theorem translateDist_zero (f : 𝓓'((⊤ : Opens E), ℝ)) : translateDist 0 f = f := by
  ext φ; simp

/-- Composition of translations on test functions. -/
theorem translateTest_translateTest (x₀ y₀ : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    translateTest x₀ (translateTest y₀ φ) = translateTest (x₀ + y₀) φ := by
  ext z; simp [sub_sub]

/-- `translateDilateDist` at `x₀` equals `translateDilateDist` at `0` of `translateDist x₀ f`. -/
theorem translateDilateDist_eq_translateDist (x₀ : E) {ε : ℝ} (hε : ε ≠ 0)
    (f : 𝓓'((⊤ : Opens E), ℝ)) :
    translateDilateDist x₀ hε f = translateDilateDist 0 hε (translateDist x₀ f) := by
  ext φ
  simp only [translateDilateDist_apply, translateDist_apply]
  congr 1
  ext y
  simp [sub_zero]

/-- Dilation composition identity for `translateDilateTest`: for `r > 0` and `ε ≠ 0`,
`translateDilateTest x₀ (mul_ne_zero hε hr.ne') φ` scales by `r^(-d)` against dilated `φ`. -/
theorem translateDilateTest_mul_pos (x₀ : E) {ε r : ℝ} (hε : ε ≠ 0) (hr : 0 < r)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    translateDilateTest x₀ (mul_ne_zero hε hr.ne') φ =
      (r ^ (-(Module.finrank ℝ E : ℝ))) •
        translateDilateTest x₀ hε (TestFunction.dilateCLM hr.ne' (mapsTo_univ _ _) φ) := by
  ext y
  simp only [translateDilateTest_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    TestFunction.dilateCLM_apply]
  rw [abs_mul, abs_of_pos hr,
    Real.mul_rpow (abs_nonneg ε) hr.le, mul_inv, mul_comm ε⁻¹ r⁻¹, mul_smul]
  ring

end TranslationDilation

/-! ### Distributional point values, one-sided limits, thick, symmetric, and radial point values -/

section PointValues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Łojasiewicz distributional point value** `(Pre 2)`: `f ∈ 𝓓'((⊤ : Opens E), ℝ)` has
distributional point value `γ` at `x₀` if `lim_{ε → 0} ⟨f(x₀ + ε x), φ(x)⟩ = γ ∫ φ(x) dx` for
every test function `φ ∈ 𝓓((⊤ : Opens E), ℝ)`. -/
def HasDistributionalPointValue (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens E), ℝ),
    Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else translateDilateDist x₀ hε f φ)
      (𝓝[≠] 0) (𝓝 (γ * ∫ x : E, φ x))

/-- Unfolding characterization of `HasDistributionalPointValue`. -/
theorem hasDistributionalPointValue_iff (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ) :
    HasDistributionalPointValue f x₀ γ ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else translateDilateDist x₀ hε f φ)
          (𝓝[≠] 0) (𝓝 (γ * ∫ x : E, φ x)) :=
  Iff.rfl

/-- **One-sided distributional radial limit** `(Pre 3)` / `(Pre 5)`: `lim_{ε → 0⁺} f(x₀ + ε x) = g`
weakly in `𝓓'((⊤ : Opens E), ℝ)`. -/
def HasOneSidedDistributionalLimit (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E)
    (g : 𝓓'((⊤ : Opens E), ℝ)) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens E), ℝ),
    Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else translateDilateDist x₀ hε f φ)
      (𝓝[>] 0) (𝓝 (g φ))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding characterization of `HasOneSidedDistributionalLimit`. -/
theorem hasOneSidedDistributionalLimit_iff (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E)
    (g : 𝓓'((⊤ : Opens E), ℝ)) :
    HasOneSidedDistributionalLimit f x₀ g ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else translateDilateDist x₀ hε f φ)
          (𝓝[>] 0) (𝓝 (g φ)) :=
  Iff.rfl

/-- **Thick distributional point value** `(Pre 6)`–`(Pre 7)`: `f` has thick distributional point
value `α : SphereDistribution E` at `x₀` if
`lim_{ε → 0⁺} ⟨f(x₀ + ε x), φ(x)⟩ = Re ⟨α, sphereRadialAverage φ⟩` for all `φ ∈ 𝓓(E, ℝ)`. -/
def HasThickPointValue (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (α : SphereDistribution E) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens E), ℝ),
    Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else translateDilateDist x₀ hε f φ)
      (𝓝[>] 0) (𝓝 (α (TestFunction.sphereRadialAverage φ)).re)

omit [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding characterization of `HasThickPointValue`. -/
theorem hasThickPointValue_iff (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E)
    (α : SphereDistribution E) :
    HasThickPointValue f x₀ α ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else translateDilateDist x₀ hε f φ)
          (𝓝[>] 0) (𝓝 (α (TestFunction.sphereRadialAverage φ)).re) :=
  Iff.rfl

private lemma exists_radius_notMem_tsupport_Ioi
    (ρ : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ Metric.ball (0 : ℝ) r₀ ⊆ (tsupport (ρ : ℝ → ℝ))ᶜ := by
  have h0_not_mem : (0 : ℝ) ∉ tsupport (ρ : ℝ → ℝ) := fun h0 ↦
    (lt_irrefl (0 : ℝ)) (ρ.tsupport_subset h0)
  exact Metric.isOpen_iff.mp (isClosed_tsupport _).isOpen_compl 0 h0_not_mem

private lemma contDiff_rpow_neg_mul_Ioi {d : ℕ}
    (ρ : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) :
    ContDiff ℝ ∞ (fun r : ℝ ↦ r ^ (-((d - 1 : ℕ) : ℝ)) * ρ r) := by
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := exists_radius_notMem_tsupport_Ioi ρ
  refine contDiff_of_contDiffOn_union_of_isOpen (s := Metric.ball (0 : ℝ) r₀)
    (t := Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) ?_ ?_ ?_ Metric.isOpen_ball (isOpen_Ioi.union isOpen_Iio)
  · exact (contDiffOn_const (c := (0 : ℝ))).congr fun r hr ↦ by
      simp [image_eq_zero_of_notMem_tsupport (hr₀_sub hr)]
  · refine ContDiffOn.union_of_isOpen ?_ ?_ isOpen_Ioi isOpen_Iio
    · exact (contDiffOn_id.rpow_const_of_ne fun _ hr ↦ ne_of_gt hr).mul ρ.contDiff.contDiffOn
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun r hr ↦ by
        have hnot : r ∉ tsupport (ρ : ℝ → ℝ) := fun hm ↦
          not_lt.mpr (le_of_lt hr) (ρ.tsupport_subset hm)
        simp [image_eq_zero_of_notMem_tsupport hnot]
  · ext r
    simp only [mem_union, Metric.mem_ball, Real.dist_eq, sub_zero, mem_Ioi, mem_Iio,
      mem_univ, iff_true]
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · exact Or.inr (Or.inr hlt)
    · exact Or.inl (by simpa using hr₀)
    · exact Or.inr (Or.inl hgt)

/-- Smooth compactly supported polar product test function `x ↦ ρ ‖x‖ * Re (τ (‖x‖⁻¹ • x))`
associated to `ρ ∈ 𝓓((0, ∞), ℝ)` and `τ : SphereTestFunction E`. -/
def polarProductTest (ρ : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ))
    (τ : SphereTestFunction E) : 𝓓((⊤ : Opens E), ℝ) :=
  let _ : DecidablePred (fun x : E ↦ x = 0) := Classical.decPred _
  let F : E → ℝ := fun x ↦
    if hx : x = 0 then 0 else ρ ‖x‖ * (τ ⟨‖x‖⁻¹ • x, radialProj_mem_sphere hx⟩).re
  have hF_smooth : ContDiff ℝ ∞ F := by
    rcases exists_radius_notMem_tsupport_Ioi ρ with ⟨r₀, hr₀, hr₀_sub⟩
    refine contDiff_of_contDiffOn_union_of_isOpen (s := Metric.ball (0 : E) r₀)
      (t := ({0}ᶜ : Set E)) ?_ ?_ ?_ Metric.isOpen_ball isOpen_compl_singleton
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ by
        by_cases hx0 : x = 0
        · simp [F, hx0]
        · have hnorm_mem : ‖x‖ ∈ Metric.ball (0 : ℝ) r₀ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_norm]
            simpa [Metric.mem_ball, dist_zero_right] using hx
          simp [F, hx0, image_eq_zero_of_notMem_tsupport (hr₀_sub hnorm_mem)]
    · have hnorm_cd : ContDiffOn ℝ ∞ (fun x : E ↦ ‖x‖) ({0}ᶜ : Set E) := fun x hx ↦
        (contDiffAt_norm ℝ hx).contDiffWithinAt
      have hρ_cd : ContDiffOn ℝ ∞ (fun x : E ↦ ρ ‖x‖) ({0}ᶜ : Set E) :=
        ρ.contDiff.comp_contDiffOn hnorm_cd
      have hτ_ext : ContDiff ℝ ∞ (fun x : E ↦ (SphereTestFunction.extendCLM τ x).re) :=
        Complex.reCLM.contDiff.comp ((SphereTestFunction.extendCLM τ).smooth ⊤)
      have hτ_ray : ContDiffOn ℝ ∞
          (fun x : E ↦ (SphereTestFunction.extendCLM τ (radialProj x)).re) ({0}ᶜ : Set E) :=
        hτ_ext.comp_contDiffOn contDiffOn_radialProj
      refine (hρ_cd.mul hτ_ray).congr fun x hx ↦ ?_
      have hx0 : x ≠ 0 := hx
      change (if h : x = 0 then 0 else ρ ‖x‖ * (τ ⟨‖x‖⁻¹ • x, radialProj_mem_sphere h⟩).re) = _
      rw [dite_eq_right_of_eq_false (eq_false hx0)]
      congr 1
      have hmem : radialProj x ∈ Metric.sphere (0 : E) 1 := radialProj_mem_sphere hx0
      have hrad0 : radialProj x ≠ 0 := by
        intro h0
        have h1 := norm_eq_of_mem_sphere ⟨radialProj x, hmem⟩
        simp [h0] at h1
      rw [SphereTestFunction.extendCLM_apply, sphereRadialExtend_of_ne (sphereCutoff E) τ hrad0,
        sphereCutoff_eq_one_of_mem_sphere hmem, Complex.ofReal_one, one_mul]
      have h1 : ‖radialProj x‖ = 1 := norm_eq_of_mem_sphere ⟨radialProj x, hmem⟩
      have hproj_eq : (⟨‖radialProj x‖⁻¹ • radialProj x,
          radialProj_mem_sphere hrad0⟩ : sphere (0 : E) 1) =
          ⟨‖x‖⁻¹ • x, radialProj_mem_sphere hx0⟩ := by
        ext
        change ‖radialProj x‖⁻¹ • radialProj x = radialProj x
        rw [h1, inv_one, one_smul]
      rw [hproj_eq]
    · ext x
      simp only [mem_union, Metric.mem_ball, dist_zero_right, mem_compl_iff, mem_singleton_iff,
        mem_univ, iff_true]
      by_cases hx0 : x = 0
      · left; simpa [hx0] using hr₀
      · right; exact hx0
  have hF_supp : HasCompactSupport F := by
    obtain ⟨R, hR⟩ := ρ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx ↦ ?_
    by_cases hx0 : x = 0
    · simp [F, hx0]
    · change (if h : x = 0 then 0 else ρ ‖x‖ * (τ ⟨‖x‖⁻¹ • x, radialProj_mem_sphere h⟩).re) = 0
      rw [dite_eq_right_of_eq_false (eq_false hx0)]
      have hρ0 : ρ ‖x‖ = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx <| by
        have hm' := mem_closedBall_zero_iff.mp (hR hm)
        rw [Real.norm_of_nonneg (norm_nonneg x)] at hm'
        exact mem_closedBall_zero_iff.mpr hm'
      rw [hρ0, zero_mul]
  ⟨F, hF_smooth, hF_supp, fun _ _ ↦ trivial⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise evaluation of `polarProductTest` away from the origin. -/
theorem polarProductTest_apply_of_ne_zero
    (ρ : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) (τ : SphereTestFunction E)
    {x : E} (hx : x ≠ 0) :
    polarProductTest ρ τ x =
      ρ ‖x‖ * (τ ⟨‖x‖⁻¹ • x, radialProj_mem_sphere hx⟩).re := by
  classical
  unfold polarProductTest
  change (if h : x = 0 then 0 else ρ ‖x‖ * (τ ⟨‖x‖⁻¹ • x, radialProj_mem_sphere h⟩).re) = _
  rw [dite_eq_right_of_eq_false (eq_false hx)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise evaluation of `polarProductTest` at the origin. -/
@[simp]
theorem polarProductTest_apply_zero
    (ρ : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) (τ : SphereTestFunction E) :
    polarProductTest ρ τ 0 = 0 := by
  classical
  unfold polarProductTest
  change (if h : (0 : E) = 0 then 0 else _) = 0
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

/-- **Thick limit pairing** `(Pre 8)` in `𝓓'((0, ∞), 𝓓'(S^{d-1}))`: for every radial test
function `ρ ∈ 𝓓((0, ∞), ℝ)` and real-valued spherical test function `τ ∈ SphereTestFunction E`,
pairing `f(x₀ + ε x)` against `r^(1 - d) ρ(r) τ(w)` (corresponding to `dr dσ(w)` without the polar
Jacobian `r^(d-1)`) tends as `ε → 0⁺` to `(∫_0^∞ ρ(r) dr) Re ⟨α, τ⟩`. -/
def HasThickRadialLim (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (α : SphereDistribution E) : Prop :=
  ∀ (ρ : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ)) (τ : SphereTestFunction E),
    (∀ w : Metric.sphere (0 : E) 1, (τ w).im = 0) →
    let ρ_weighted : 𝓓((⟨Ioi (0 : ℝ), isOpen_Ioi⟩ : Opens ℝ), ℝ) :=
      ⟨fun r ↦ r ^ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) * ρ r,
        contDiff_rpow_neg_mul_Ioi ρ,
        ρ.hasCompactSupport.mul_left,
        (tsupport_mul_subset_right
          (f := fun r : ℝ ↦ r ^ (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)))
          (g := (ρ : ℝ → ℝ))).trans ρ.tsupport_subset⟩
    Tendsto
      (fun ε : ℝ ↦
        if hε : ε = 0 then 0 else translateDilateDist x₀ hε f (polarProductTest ρ_weighted τ))
      (𝓝[>] 0)
      (𝓝 ((∫ r in Ioi (0 : ℝ), ρ r) * (α τ).re))

/-- **Symmetric distributional point value in 1D** `(Sy 1)`: `f ∈ 𝓓'((⊤ : Opens ℝ), ℝ)` has
symmetric distributional point value `γ` at `x₀` if
`lim_{ε → 0} ⟨(f(x₀ + ε x) + f(x₀ - ε x)) / 2, φ(x)⟩ = γ ∫ φ(x) dx` for all `φ ∈ 𝓓(ℝ, ℝ)`. -/
def HasSymmetricPointValue (f : 𝓓'((⊤ : Opens ℝ), ℝ)) (x₀ : ℝ) (γ : ℝ) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
    Tendsto
      (fun ε : ℝ ↦
        if hε : ε = 0 then 0
        else (2⁻¹ : ℝ) * (translateDilateDist x₀ hε f φ +
          translateDilateDist x₀ (neg_ne_zero.mpr hε) f φ))
      (𝓝[≠] 0) (𝓝 (γ * ∫ x : ℝ, φ x))

/-- Unfolding characterization of `HasSymmetricPointValue`. -/
theorem hasSymmetricPointValue_iff (f : 𝓓'((⊤ : Opens ℝ), ℝ)) (x₀ : ℝ) (γ : ℝ) :
    HasSymmetricPointValue f x₀ γ ↔
      ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        Tendsto
          (fun ε : ℝ ↦
            if hε : ε = 0 then 0
            else (2⁻¹ : ℝ) * (translateDilateDist x₀ hε f φ +
              translateDilateDist x₀ (neg_ne_zero.mpr hε) f φ))
          (𝓝[≠] 0) (𝓝 (γ * ∫ x : ℝ, φ x)) :=
  Iff.rfl

/-- **Radial distributional point value** `(2.5)`: `f ∈ 𝓓'((⊤ : Opens E), ℝ)` has radial
distributional point value `γ` at `x₀` if the radial component `g̃` of `g(x) = f(x₀ + x)` has
distributional point value `γ` at `0`. -/
def HasRadialPointValue [Nontrivial E] (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ) : Prop :=
  HasDistributionalPointValue (Distribution.radialPartCLM (translateDist x₀ f)) 0 γ

/-- Unfolding characterization of `HasRadialPointValue`. -/
theorem hasRadialPointValue_iff [Nontrivial E] (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ) :
    HasRadialPointValue f x₀ γ ↔
      HasDistributionalPointValue (Distribution.radialPartCLM (translateDist x₀ f)) 0 γ :=
  Iff.rfl

end PointValues

/-! ### Positive normalized test functions, delta sequences, and standard families -/

section DeltaSequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A real test function `φ : 𝓓(Ω, ℝ)` is positive (nonnegative) and normalized if
`∀ x, 0 ≤ φ x` and `∫ x : E, φ x = 1`. -/
def IsPosNormalizedTest {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) : Prop :=
  (∀ x : E, 0 ≤ φ x) ∧ ∫ x : E, φ x = 1

/-- Definitional characterization of `IsPosNormalizedTest`. -/
@[simp, grind =]
theorem isPosNormalizedTest_iff {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) :
    IsPosNormalizedTest φ ↔ (∀ x : E, 0 ≤ φ x) ∧ ∫ x : E, φ x = 1 :=
  Iff.rfl

/-- **Delta sequence of distributions** `(del 1)`: `u : ℕ → 𝓓'((⊤ : Opens E), ℝ)` converges weakly
to `δ₀`, i.e. `lim_{n → ∞} u n φ = φ 0` for every test function `φ ∈ 𝓓((⊤ : Opens E), ℝ)`. -/
def IsDeltaSeq (u : ℕ → 𝓓'((⊤ : Opens E), ℝ)) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens E), ℝ), Tendsto (fun n : ℕ ↦ u n φ) atTop (𝓝 (φ 0))

/-- **Delta sequence of smooth test functions** `(del 1)`: `ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)` is a
delta sequence if the induced regular distributions converge weakly to `δ₀`, i.e.
`lim_{n → ∞} ∫ x, ψ n x * φ x = φ 0` for all `φ`. -/
def IsTestDeltaSeq (ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)) : Prop :=
  IsDeltaSeq (fun n : ℕ ↦ Distribution.ofFun (⊤ : Opens E) (ψ n) volume ⊤)

/-- Characterization of `IsTestDeltaSeq` via Lebesgue integrals. -/
theorem isTestDeltaSeq_iff (ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)) :
    IsTestDeltaSeq ψ ↔
      ∀ φ : 𝓓((⊤ : Opens E), ℝ),
        Tendsto (fun n : ℕ ↦ ∫ x : E, ψ n x * φ x) atTop (𝓝 (φ 0)) := by
  refine forall_congr' fun φ ↦ ?_
  have hterm : ∀ n : ℕ,
      Distribution.ofFun (⊤ : Opens E) (ψ n) volume ⊤ φ = ∫ x : E, ψ n x * φ x := fun n ↦ by
    rw [Distribution.ofFun_apply
      ((ψ n).contDiff.continuous.locallyIntegrable.locallyIntegrableOn _)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  simp_rw [hterm]

/-- Rescaled test function `x ↦ r^d * φ(r • x)` for `r ≠ 0` (and `0` for `r = 0`). -/
def rescaledTest (r : ℝ) (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  if hr : r = 0 then 0
  else (|r| ^ (Module.finrank ℝ E : ℝ)) •
    TestFunction.dilateCLM (inv_ne_zero hr) (mapsTo_univ _ _) φ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Definitional unfolding of `rescaledTest`. -/
theorem rescaledTest_def (r : ℝ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    rescaledTest r φ =
      if hr : r = 0 then 0
      else (|r| ^ (Module.finrank ℝ E : ℝ)) •
        TestFunction.dilateCLM (inv_ne_zero hr) (mapsTo_univ _ _) φ := by
  unfold rescaledTest; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Evaluation of `rescaledTest` for `r ≠ 0`. -/
@[simp, grind =]
theorem rescaledTest_apply_of_ne_zero {r : ℝ} (hr : r ≠ 0) (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    rescaledTest r φ x = |r| ^ (Module.finrank ℝ E : ℝ) * φ (r • x) := by
  rw [rescaledTest_def, dite_eq_right_of_eq_false (eq_false hr)]
  simp [smul_eq_mul]

/-- **Standard delta sequence generated by `φ`** `(del 4)`: `φ_n(x) = (n + 1)^d * φ((n + 1) • x)`
for `n : ℕ` (corresponding to `1`-indexed `n ≥ 1` in the paper). -/
def standardDeltaSeq (φ : 𝓓((⊤ : Opens E), ℝ)) (n : ℕ) : 𝓓((⊤ : Opens E), ℝ) :=
  rescaledTest ((n : ℝ) + 1) φ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise evaluation of `standardDeltaSeq`. -/
@[simp, grind =]
theorem standardDeltaSeq_apply (φ : 𝓓((⊤ : Opens E), ℝ)) (n : ℕ) (x : E) :
    standardDeltaSeq φ n x =
      ((n : ℝ) + 1) ^ (Module.finrank ℝ E : ℝ) * φ (((n : ℝ) + 1) • x) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold standardDeltaSeq
  rw [rescaledTest_apply_of_ne_zero hn, abs_of_pos (by positivity)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Relation between `translateTest x₀ (standardDeltaSeq φ n)` and `translateDilateTest` at
`ε = ((n : ℝ) + 1)⁻¹`. -/
theorem translateTest_standardDeltaSeq_eq_translateDilateTest (x₀ : E)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (n : ℕ) :
    translateTest x₀ (standardDeltaSeq φ n) =
      translateDilateTest x₀ (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0)) φ := by
  ext y
  have hn_pos : 0 < (n : ℝ) + 1 := by positivity
  simp only [translateTest_apply, standardDeltaSeq_apply, translateDilateTest_apply,
    inv_inv, abs_of_pos (inv_pos.mpr hn_pos)]
  rw [Real.inv_rpow hn_pos.le, Real.rpow_neg hn_pos.le, inv_inv]

/-- **Distributional point value with respect to a family `𝔉` of delta sequences**
`(del 5)`–`(del 6)`: `f(x₀) = γ (𝔉)` means `lim_{n → ∞} ⟨f(x₀ + x), φ_n(x)⟩ = γ` for every
delta sequence `{φ_n} ∈ 𝔉`. -/
def HasDeltaPointValue (𝔉 : Set (ℕ → 𝓓((⊤ : Opens E), ℝ)))
    (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ) : Prop :=
  ∀ ψ ∈ 𝔉, Tendsto (fun n : ℕ ↦ f (translateTest x₀ (ψ n))) atTop (𝓝 γ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Unfolding characterization of `HasDeltaPointValue`. -/
theorem hasDeltaPointValue_iff (𝔉 : Set (ℕ → 𝓓((⊤ : Opens E), ℝ)))
    (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) (γ : ℝ) :
    HasDeltaPointValue 𝔉 f x₀ γ ↔
      ∀ ψ ∈ 𝔉, Tendsto (fun n : ℕ ↦ f (translateTest x₀ (ψ n))) atTop (𝓝 γ) :=
  Iff.rfl

end DeltaSequences

section Families

/-- Family `𝔉` of standard delta sequences generated by positive normalized test functions
in `𝓓((⊤ : Opens E), ℝ)` (Section 7.1). -/
def stdPosNormFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Set (ℕ → 𝓓((⊤ : Opens E), ℝ)) :=
  {ψ | ∃ φ : 𝓓((⊤ : Opens E), ℝ), IsPosNormalizedTest φ ∧ ψ = standardDeltaSeq φ}

/-- Membership characterization for `stdPosNormFamily`. -/
theorem mem_stdPosNormFamily_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)} :
    ψ ∈ stdPosNormFamily E ↔
      ∃ φ : 𝓓((⊤ : Opens E), ℝ), IsPosNormalizedTest φ ∧ ψ = standardDeltaSeq φ :=
  Iff.rfl

/-- Sasane's family `𝔉_sy` of standard delta sequences generated by positive, normalized, even
test functions in `𝓓((⊤ : Opens ℝ), ℝ)` (Sections 5 and 7.2). -/
def stdEvenPosNormFamily : Set (ℕ → 𝓓((⊤ : Opens ℝ), ℝ)) :=
  {ψ | ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
    IsPosNormalizedTest φ ∧ (∀ x : ℝ, φ (-x) = φ x) ∧ ψ = standardDeltaSeq φ}

/-- Membership characterization for `stdEvenPosNormFamily`. -/
theorem mem_stdEvenPosNormFamily_iff {ψ : ℕ → 𝓓((⊤ : Opens ℝ), ℝ)} :
    ψ ∈ stdEvenPosNormFamily ↔
      ∃ φ : 𝓓((⊤ : Opens ℝ), ℝ),
        IsPosNormalizedTest φ ∧ (∀ x : ℝ, φ (-x) = φ x) ∧ ψ = standardDeltaSeq φ :=
  Iff.rfl

/-- Family `𝔉_rad` of standard delta sequences generated by positive normalized radial test
functions in `𝓓((⊤ : Opens E), ℝ)` (Section 7.3). -/
def stdRadialPosNormFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Set (ℕ → 𝓓((⊤ : Opens E), ℝ)) :=
  {ψ | ∃ φ : 𝓓((⊤ : Opens E), ℝ),
    IsPosNormalizedTest φ ∧ TestFunction.IsRadial φ ∧ ψ = standardDeltaSeq φ}

/-- Membership characterization for `stdRadialPosNormFamily`. -/
theorem mem_stdRadialPosNormFamily_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)} :
    ψ ∈ stdRadialPosNormFamily E ↔
      ∃ φ : 𝓓((⊤ : Opens E), ℝ),
        IsPosNormalizedTest φ ∧ TestFunction.IsRadial φ ∧ ψ = standardDeltaSeq φ :=
  Iff.rfl

/-- Family `𝔉_all` of all delta sequences formed with positive normalized test functions in
`𝓓((⊤ : Opens E), ℝ)` (Section 7.4). -/
def allPosNormFamily (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Set (ℕ → 𝓓((⊤ : Opens E), ℝ)) :=
  {ψ | IsTestDeltaSeq ψ ∧ ∀ n : ℕ, IsPosNormalizedTest (ψ n)}

/-- Membership characterization for `allPosNormFamily`. -/
theorem mem_allPosNormFamily_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)} :
    ψ ∈ allPosNormFamily E ↔ IsTestDeltaSeq ψ ∧ ∀ n : ℕ, IsPosNormalizedTest (ψ n) :=
  Iff.rfl

end Families

/-! ### Section 2 structural results: homogeneity, 1D jump behavior, and thick values -/

section Preliminaries

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `(Pre 5)`: if `lim_{ε → 0⁺} f(x₀ + ε x) = g(x)` weakly in `𝓓'((⊤ : Opens E), ℝ)`, then `g`
is positively homogeneous of degree `0`. -/
theorem oneSidedDistributionalLimit_isPosHomogeneous_zero {f g : 𝓓'((⊤ : Opens E), ℝ)} {x₀ : E}
    (hg : HasOneSidedDistributionalLimit f x₀ g) :
    Distribution.IsPosHomogeneous Distribution.isOpenCone_top 0 g := by
  rw [Distribution.isPosHomogeneous_iff_apply]
  intro r hr φ
  rw [add_zero, smul_eq_mul]
  have h1 : Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else
      translateDilateDist x₀ hε f (TestFunction.dilateCLM hr.ne' (mapsTo_univ _ _) φ))
      (𝓝[>] 0) (𝓝 (g (TestFunction.dilateCLM hr.ne' (mapsTo_univ _ _) φ))) :=
    hg (TestFunction.dilateCLM hr.ne' (mapsTo_univ _ _) φ)
  have hscale : Tendsto (fun ε : ℝ ↦ ε * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by simpa using (continuous_mul_const r).tendsto (0 : ℝ) :
        Tendsto (fun ε : ℝ ↦ ε * r) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ mul_pos hε hr)
  have h2 : Tendsto (fun ε : ℝ ↦ (r ^ (Module.finrank ℝ E : ℝ)) *
      (if hε : ε * r = 0 then 0 else translateDilateDist x₀ hε f φ))
      (𝓝[>] 0) (𝓝 ((r ^ (Module.finrank ℝ E : ℝ)) * g φ)) :=
    ((hg φ).comp hscale).const_mul _
  have heq : (fun ε : ℝ ↦ if hε : ε = 0 then 0 else
      translateDilateDist x₀ hε f (TestFunction.dilateCLM hr.ne' (mapsTo_univ _ _) φ)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (r ^ (Module.finrank ℝ E : ℝ)) *
        (if hε : ε * r = 0 then 0 else translateDilateDist x₀ hε f φ) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hε0 : ε ≠ 0 := hε.ne'
    have hεr0 : ε * r ≠ 0 := mul_ne_zero hε0 hr.ne'
    rw [dite_eq_right_of_eq_false (eq_false hε0), dite_eq_right_of_eq_false (eq_false hεr0),
      translateDilateDist_apply, translateDilateDist_apply,
      translateDilateTest_mul_pos x₀ hε0 hr φ, map_smul, smul_eq_mul, ← mul_assoc,
      ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, one_mul]
  exact tendsto_nhds_unique (h1.congr' heq) h2

/-- `(Pre 3)`–`(Pre 4)`: in one variable, if `lim_{ε → 0⁺} f(x₀ + ε x) = g(x)` exists in
`𝓓'((⊤ : Opens ℝ), ℝ)`, then `g = γ₋ H(-x) + γ₊ H(x)` for unique constants `γ₋, γ₊ ∈ ℝ`. -/
theorem oneSidedDistributionalLimit_jump_real {f g : 𝓓'((⊤ : Opens ℝ), ℝ)} {x₀ : ℝ}
    (hg : HasOneSidedDistributionalLimit f x₀ g) :
    ∃! p : ℝ × ℝ,
      g = p.1 • Distribution.heavisideNegReal + p.2 • Distribution.heavisidePosReal :=
  Distribution.existsUnique_eq_jump_of_isPosHomogeneous_zero_real g
    (oneSidedDistributionalLimit_isPosHomogeneous_zero hg)

/-- Lines 185–187: in one variable, if the two-sided limit `lim_{ε → 0} f(x₀ + ε x) = g` exists in
`𝓓'((⊤ : Opens ℝ), ℝ)`, then `g` is a constant distribution `γ` and `f` has distributional point
value `γ` at `x₀`. -/
theorem distributionalPointValue_of_tendsto_translateDilate {f g : 𝓓'((⊤ : Opens ℝ), ℝ)} {x₀ : ℝ}
    (hg : ∀ φ : 𝓓((⊤ : Opens ℝ), ℝ),
      Tendsto (fun ε : ℝ ↦ if hε : ε = 0 then 0 else translateDilateDist x₀ hε f φ)
        (𝓝[≠] 0) (𝓝 (g φ))) :
    ∃ γ : ℝ, g = Distribution.ofFun (⊤ : Opens ℝ) (fun _ ↦ γ) volume ⊤ ∧
      HasDistributionalPointValue f x₀ γ := by
  have hg_pos : HasOneSidedDistributionalLimit f x₀ g := fun φ ↦
    (hg φ).mono_left (nhdsWithin_mono 0 fun _ h ↦ ne_of_gt h)
  have hhom := oneSidedDistributionalLimit_isPosHomogeneous_zero hg_pos
  have hsym : Set.MapsTo Neg.neg ((⊤ : Opens ℝ) : Set ℝ) (⊤ : Opens ℝ) := mapsTo_univ _ _
  have heven : Distribution.IsEven hsym g := by
    rw [Distribution.isEven_iff]
    ext φ
    rw [Distribution.reflectCLM_apply]
    have hneg_tendsto : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((by simpa using ((continuous_neg (G := ℝ)).tendsto 0) :
          Tendsto (fun ε : ℝ ↦ -ε) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun ε hε ↦ neg_ne_zero.mpr hε)
    have h1 : Tendsto (fun ε : ℝ ↦ if hε : -ε = 0 then 0 else translateDilateDist x₀ hε f φ)
        (𝓝[≠] 0) (𝓝 (g φ)) :=
      (hg φ).comp hneg_tendsto
    have h2 := hg (TestFunction.reflectCLM hsym φ)
    have heq : (fun ε : ℝ ↦ if hε : -ε = 0 then 0 else translateDilateDist x₀ hε f φ) =ᶠ[𝓝[≠] 0]
        fun ε : ℝ ↦ if hε : ε = 0 then 0 else
          translateDilateDist x₀ hε f (TestFunction.reflectCLM hsym φ) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : ε ≠ 0 := hε
      rw [dite_eq_right_of_eq_false (eq_false (neg_ne_zero.mpr hε')),
        dite_eq_right_of_eq_false (eq_false hε'),
        translateDilateDist_apply, translateDilateDist_apply]
      congr 1
      ext y
      simp [TestFunction.reflectCLM_apply, abs_neg, inv_neg]
    exact (tendsto_nhds_unique (h1.congr' heq) h2).symm
  obtain ⟨γ, hγ, -⟩ :=
    Distribution.existsUnique_eq_ofFun_const_of_isEven_of_isPosHomogeneous_zero_real g heven hhom
  refine ⟨γ, hγ, fun φ ↦ ?_⟩
  have hgφ : g φ = γ * ∫ x : ℝ, φ x := by
    rw [hγ, Distribution.ofFun_apply ((locallyIntegrable_const γ).locallyIntegrableOn _)]
    calc (∫ x : ℝ, φ x • γ) = ∫ x : ℝ, γ * φ x :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by simp [smul_eq_mul, mul_comm])
      _ = γ * ∫ x : ℝ, φ x := integral_const_mul γ _
  exact hgφ ▸ hg φ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma radialAntideriv_vanishes_at_infty (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ R : ℝ, 0 < R ∧ tsupport (φ : E → ℝ) ⊆ Metric.ball (0 : E) R := by
  obtain ⟨R₀, hR₀⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : E)
  exact ⟨max R₀ 1 + 1, by positivity, fun x hx ↦ mem_ball_zero_iff.mpr
    ((mem_closedBall_zero_iff.mp (hR₀ hx)).trans_lt
      (lt_add_of_le_of_pos (le_max_left _ _) one_pos))⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Key polar-homogeneity identity: if `g : 𝓓'((⊤ : Opens E), ℝ)` is positively homogeneous of
degree `0` and `φ ∈ 𝓓((⊤ : Opens E), ℝ)` vanishes in a neighborhood of `0` and has zero radial
moments `sphereRadialAverage φ = 0`, then `g φ = 0`. -/
private lemma apply_eq_zero_of_zero_outside_origin_of_sphereRadialAverage_eq_zero [Nontrivial E]
    (g : 𝓓'((⊤ : Opens E), ℝ))
    (hg : Distribution.IsPosHomogeneous Distribution.isOpenCone_top 0 g)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (h0 : (0 : E) ∉ tsupport (φ : E → ℝ))
    (havg : TestFunction.sphereRadialAverage φ = 0) :
    g φ = 0 := by
  let d : ℕ := Module.finrank ℝ E
  have hd_pos : 0 < d := Module.finrank_pos
  obtain ⟨r₀, hr₀, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp (isClosed_tsupport (φ : E → ℝ)).isOpen_compl 0 h0
  obtain ⟨R, hR, hR_sub⟩ := radialAntideriv_vanishes_at_infty φ
  let M : ℝ := 2 * R / r₀ + 2
  have hM_gt : 1 < M := by
    have : 0 < 2 * R / r₀ := div_pos (by positivity) hr₀
    linarith
  let ψ_raw : E → ℝ := fun x ↦ -∫ t in Ioi (1 : ℝ), t ^ (d - 1) * φ (t • x)
  have hψ_zero_ball : ∀ x ∈ Metric.ball (0 : E) r₀, ψ_raw x = 0 := fun x hx ↦ by
    have hx_lt : ‖x‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hx
    by_cases hx0 : x = 0
    · subst hx0
      have hφ0 : φ 0 = 0 := image_eq_zero_of_notMem_tsupport h0
      simp [ψ_raw, hφ0]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let w : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, radialProj_mem_sphere hx0⟩
      have hxw : ∀ t : ℝ, t • x = (t * ‖x‖) • (w : E) := fun t ↦ by
        simp only [w, smul_smul]
        congr 1
        field_simp [hnorm_pos.ne']
      have hint_eq : (∫ t in Ioi (1 : ℝ), t ^ (d - 1) * φ (t • x)) =
          ‖x‖ ^ (-(d : ℝ)) * ∫ u in Ioi ‖x‖, u ^ (d - 1) * φ (u • (w : E)) := by
        have hcomp := integral_comp_mul_right_Ioi
          (fun u : ℝ ↦ u ^ (d - 1) * φ (u • (w : E))) (1 : ℝ) hnorm_pos
        simp only [one_mul, smul_eq_mul] at hcomp
        have hlhs : (∫ t in Ioi (1 : ℝ), (t * ‖x‖) ^ (d - 1) * φ ((t * ‖x‖) • (w : E))) =
            ‖x‖ ^ (d - 1) * ∫ t in Ioi (1 : ℝ), t ^ (d - 1) * φ (t • x) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [hxw t, mul_pow]
          ring
        rw [hlhs] at hcomp
        have hmul := congrArg ((‖x‖ ^ (d - 1))⁻¹ * ·) hcomp
        simp only [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hnorm_pos.ne'), one_mul] at hmul
        rw [hmul]
        congr 1
        have hd1 : (d - 1 : ℕ) + 1 = d := Nat.sub_add_cancel hd_pos
        rw [Real.rpow_neg hnorm_pos.le, Real.rpow_natCast, ← hd1, pow_succ, mul_inv]
        simp [mul_comm]
      have hfull : (∫ u in Ioi ‖x‖, u ^ (d - 1) * φ (u • (w : E))) =
          ∫ u in Ioi (0 : ℝ), u ^ (d - 1) * φ (u • (w : E)) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hu_gt : ‖x‖ < u
        · have hu0 : 0 < u := hnorm_pos.trans hu_gt
          simp [hu_gt, hu0]
        · by_cases hu0 : 0 < u
          · have hu_le : u ≤ ‖x‖ := not_lt.mp hu_gt
            have huw_ball : u • (w : E) ∈ Metric.ball (0 : E) r₀ := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eq_of_mem_sphere w, mul_one,
                Real.norm_of_nonneg hu0.le]
              exact hu_le.trans_lt hx_lt
            simp [hu_gt, hu0, image_eq_zero_of_notMem_tsupport (hr₀_sub huw_ball)]
          · simp [hu_gt, hu0]
      have havg_w : ∫ u in Ioi (0 : ℝ), u ^ (d - 1) * φ (u • (w : E)) = 0 := by
        have hw0 := congrArg (fun τ : SphereTestFunction E ↦ (τ w).re) havg
        simpa [d, TestFunction.sphereRadialAverage_apply] using hw0
      simp [ψ_raw, hint_eq, hfull, havg_w]
  have hψ_eq_interval : ∀ x : E, r₀ / 2 < ‖x‖ →
      ψ_raw x = -∫ t in (1 : ℝ)..M, t ^ (d - 1) * φ (t • x) := fun x hx ↦ by
    simp only [ψ_raw, neg_inj]
    rw [intervalIntegral.integral_of_le hM_gt.le, ← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht1 : 1 < t
    · by_cases htM : t ≤ M
      · simp [ht1, htM]
      · have hgt : M < t := not_le.mp htM
        have htx_not : t • x ∉ Metric.ball (0 : E) R := by
          rw [Metric.mem_ball, dist_zero_right, norm_smul,
            Real.norm_of_nonneg (zero_le_one.trans ht1.le), not_lt]
          have hM_mul : R < M * (r₀ / 2) := by
            have h1 : (2 * R / r₀) * (r₀ / 2) = R := by field_simp [hr₀.ne']
            have h2 : 0 < r₀ / 2 := half_pos hr₀
            nlinarith
          nlinarith
        simp [ht1, htM, image_eq_zero_of_notMem_tsupport fun hm ↦ htx_not (hR_sub hm)]
    · simp [ht1]
  let ψ_fin : E → ℝ := fun x ↦ -∫ t in (1 : ℝ)..M, t ^ (d - 1) * φ (t • x)
  have hψ_fin_smooth : ContDiff ℝ ∞ ψ_fin := by
    let u : ℝ → E → ℝ := fun t x ↦ t ^ (d - 1) * φ (t • x)
    have hu_joint : ContDiff ℝ ∞ (Function.uncurry u) :=
      ((contDiff_fst.pow (d - 1)).mul (φ.contDiff.comp (contDiff_fst.smul contDiff_snd)))
    have hslice : ∀ k : ℕ, Continuous fun p : ℝ × E ↦ iteratedFDeriv ℝ k (u p.1) p.2 := fun k ↦ by
      let L : (ℝ × E [×k]→L[ℝ] ℝ) →L[ℝ] (E [×k]→L[ℝ] ℝ) :=
        LinearMap.mkContinuous
          { toFun := fun P ↦ P.compContinuousLinearMap (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E)
            map_add' := fun _ _ ↦ by ext v; simp
            map_smul' := fun _ _ ↦ by ext v; simp }
          (‖ContinuousLinearMap.inr ℝ ℝ E‖ ^ k) fun P ↦
            (P.norm_compContinuousLinearMap_le _).trans_eq
              (by rw [Finset.prod_const, Finset.card_fin, mul_comm])
      refine (L.continuous.comp (hu_joint.continuous_iteratedFDeriv (mod_cast le_top))).congr
        fun p ↦ ?_
      let g0 : ℝ × E → ℝ := fun z ↦ Function.uncurry u ((p.1, (0 : E)) + z)
      have hg0 : ContDiff ℝ k g0 :=
        (hu_joint.comp (contDiff_const.add contDiff_id)).of_le (mod_cast le_top)
      have hcomp : u p.1 = g0 ∘ ContinuousLinearMap.inr ℝ ℝ E := by ext y; simp [g0, u]
      rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right _ hg0 p.2 le_rfl]
      refine congrArg (fun Q : ℝ × E [×k]→L[ℝ] ℝ ↦
        Q.compContinuousLinearMap fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) ?_
      have hp_eq : p = (p.1, (0 : E)) + ((0 : ℝ), p.2) := by ext <;> simp
      conv_lhs => rw [hp_eq]
      exact (iteratedFDeriv_comp_add_left k (p.1, (0 : E)) ((0 : ℝ), p.2) (𝕜 := ℝ)
        (f := Function.uncurry u)).symm
    have hbd : ∀ k : ℕ, ∃ B : ℝ, ∀ t ∈ Set.Icc (1 : ℝ) M, ∀ x : E,
        ‖iteratedFDeriv ℝ k (u t) x‖ ≤ B := fun k ↦ by
      obtain ⟨B, hB⟩ :=
        (isCompact_Icc.prod (isCompact_closedBall (0 : E) (R + 1))).exists_bound_of_continuousOn
          (hslice k).norm.continuousOn
      refine ⟨max B 0, fun t ht x ↦ ?_⟩
      by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
      · have h1 := hB (t, x) ⟨ht, hx⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
        exact h1.trans (le_max_left _ _)
      · have hzero : u t =ᶠ[𝓝 x] 0 :=
          Filter.eventually_of_mem ((isOpen_compl_iff.mpr isClosed_closedBall).mem_nhds hx)
            fun y hy ↦ by
              rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
              have hty : t • y ∉ Metric.ball (0 : E) R := by
                rw [Metric.mem_ball, dist_zero_right, norm_smul,
                  Real.norm_of_nonneg (zero_le_one.trans ht.1), not_lt]
                nlinarith [ht.1, hR]
              simp [u, image_eq_zero_of_notMem_tsupport fun hm ↦ hty (hR_sub hm)]
        rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
        exact le_max_right _ _
    refine (contDiff_infty.mpr fun N ↦ ?_).neg
    choose B hB using hbd
    exact TauCeti.contDiff_intervalIntegral
      (Eventually.of_forall fun s ↦
        (hu_joint.comp (contDiff_const.prodMk contDiff_id)).of_le (mod_cast le_top))
      (fun k _ x ↦ ((hslice k).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
      (fun k _ ↦ intervalIntegrable_const (c := B k))
      (fun k _ ↦ by
        rw [ae_restrict_iff' measurableSet_uIoc]
        exact Eventually.of_forall fun t ht x ↦
          hB k t (by rw [Set.uIoc_of_le hM_gt.le] at ht; exact ⟨ht.1.le, ht.2⟩) x)
  have hψ_smooth : ContDiff ℝ ∞ ψ_raw := by
    refine contDiff_of_contDiffOn_union_of_isOpen (s := Metric.ball (0 : E) r₀)
      (t := {x : E | r₀ / 2 < ‖x‖}) ?_ ?_ ?_
      Metric.isOpen_ball (isOpen_lt continuous_const continuous_norm)
    · exact (contDiffOn_const (c := (0 : ℝ))).congr fun x hx ↦ hψ_zero_ball x hx
    · exact hψ_fin_smooth.contDiffOn.congr fun x hx ↦ hψ_eq_interval x hx
    · ext x
      simp only [mem_union, Metric.mem_ball, dist_zero_right, mem_ofPred_eq, mem_univ, iff_true]
      rcases lt_or_ge ‖x‖ r₀ with hlt | hge
      · exact Or.inl hlt
      · exact Or.inr (by linarith)
  have hψ_supp : HasCompactSupport ψ_raw := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) R) fun x hx ↦ ?_
    have hgt : R < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hx)
    simp only [ψ_raw, neg_eq_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have ht1 : 1 < t := ht
    have htx_not : t • x ∉ Metric.ball (0 : E) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (zero_le_one.trans ht1.le), not_lt]
      nlinarith [hR]
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ htx_not (hR_sub hm)]
  let ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ_raw, hψ_smooth, hψ_supp, fun _ _ ↦ trivial⟩
  have heuler_ψ : TestFunction.eulerCLM ψ + (d : ℝ) • ψ = φ := by
    ext x
    change fderiv ℝ ψ_raw x x + (d : ℝ) * ψ_raw x = φ x
    by_cases hx_ball : x ∈ Metric.ball (0 : E) r₀
    · have hzero : ψ_raw =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx_ball) hψ_zero_ball
      have hfd0 : fderiv ℝ ψ_raw x = 0 := by rw [hzero.fderiv_eq]; simp
      rw [hfd0, zero_apply, hψ_zero_ball x hx_ball, mul_zero, add_zero]
      exact (image_eq_zero_of_notMem_tsupport (hr₀_sub hx_ball)).symm
    · have hx_ge : r₀ ≤ ‖x‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hx_ball)
      have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hray_eq : ∀ s : ℝ, 1 / 2 < s → s < 2 →
          s ^ d * ψ_raw (s • x) = -∫ u in (s : ℝ)..(2 * M), u ^ (d - 1) * φ (u • x) := by
        intro s hs1 hs2
        have hs_pos : 0 < s := by linarith
        simp only [ψ_raw, mul_neg, neg_inj]
        have hcomp := integral_comp_mul_right_Ioi
          (fun u : ℝ ↦ u ^ (d - 1) * φ (u • x)) (1 : ℝ) hs_pos
        simp only [one_mul, smul_eq_mul] at hcomp
        have hlhs : (∫ t in Ioi (1 : ℝ), (t * s) ^ (d - 1) * φ ((t * s) • x)) =
            s ^ (d - 1) * ∫ t in Ioi (1 : ℝ), t ^ (d - 1) * φ (t • (s • x)) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [mul_pow, smul_smul]
          ring
        rw [hlhs] at hcomp
        have hmul := congrArg (s * ·) hcomp
        have hd1 : s * s ^ (d - 1) = s ^ d := by
          conv_rhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
        simp only [← mul_assoc, hd1, mul_inv_cancel₀ hs_pos.ne', one_mul] at hmul
        rw [hmul, intervalIntegral.integral_of_le (by linarith : s ≤ 2 * M),
          ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
        by_cases hus : s < u
        · by_cases huM : u ≤ 2 * M
          · simp [hus, huM]
          · have hgt : 2 * M < u := not_le.mp huM
            have hux_not : u • x ∉ Metric.ball (0 : E) R := by
              rw [Metric.mem_ball, dist_zero_right, norm_smul,
                Real.norm_of_nonneg (hs_pos.trans hus).le, not_lt]
              have hMr : R < M * r₀ := by
                have h1 : (2 * R / r₀) * r₀ = 2 * R := div_mul_cancel₀ _ hr₀.ne'
                nlinarith
              nlinarith
            simp [hus, huM, image_eq_zero_of_notMem_tsupport fun hm ↦ hux_not (hR_sub hm)]
        · simp [hus]
      have hd_lhs : HasDerivAt (fun s : ℝ ↦ s ^ d * ψ_raw (s • x))
          ((d : ℝ) * ψ_raw x + fderiv ℝ ψ_raw x x) 1 := by
        have hpow : HasDerivAt (fun s : ℝ ↦ s ^ d) (d : ℝ) 1 := by
          simpa using hasDerivAt_pow d (1 : ℝ)
        have hcomp_s : HasDerivAt (fun s : ℝ ↦ ψ_raw (s • x)) (fderiv ℝ ψ_raw x x) 1 := by
          have hsmul : HasDerivAt (fun s : ℝ ↦ s • x) x (1 : ℝ) := by
            simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
          have hψ_diff : HasFDerivAt ψ_raw (fderiv ℝ ψ_raw x) ((1 : ℝ) • x) := by
            rw [one_smul]
            exact (hψ_smooth.differentiable (by simp) x).hasFDerivAt
          exact hψ_diff.comp_hasDerivAt (1 : ℝ) hsmul
        have hprod := hpow.fun_mul hcomp_s
        simpa [one_pow, one_smul] using hprod
      have hd_rhs : HasDerivAt (fun s : ℝ ↦ -∫ u in (s : ℝ)..(2 * M), u ^ (d - 1) * φ (u • x))
          (φ x) 1 := by
        have hcont : Continuous (fun u : ℝ ↦ u ^ (d - 1) * φ (u • x)) :=
          (continuous_pow (d - 1)).mul
            (φ.contDiff.continuous.comp (continuous_id.smul continuous_const))
        have hftc : HasDerivAt (fun s : ℝ ↦ ∫ u in (2 * M)..s, u ^ (d - 1) * φ (u • x))
            ((1 : ℝ) ^ (d - 1) * φ ((1 : ℝ) • x)) 1 :=
          intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
            (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
        have heq_symm : (fun s : ℝ ↦ -∫ u in (s : ℝ)..(2 * M), u ^ (d - 1) * φ (u • x)) =
            fun s : ℝ ↦ ∫ u in (2 * M)..s, u ^ (d - 1) * φ (u • x) := by
          ext s; rw [intervalIntegral.integral_symm, neg_neg]
        rw [heq_symm]
        simpa [one_pow, one_smul] using hftc
      have hev : (fun s : ℝ ↦ s ^ d * ψ_raw (s • x)) =ᶠ[𝓝 (1 : ℝ)]
          fun s : ℝ ↦ -∫ u in (s : ℝ)..(2 * M), u ^ (d - 1) * φ (u • x) := by
        filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 2)] with s hs
        exact hray_eq s hs.1 hs.2
      have hderiv_eq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq hev)
      linarith
  have heuler0 : Distribution.eulerOp g = 0 := by
    simpa using
      (Distribution.isPosHomogeneous_iff_eulerOp_eq_smul Distribution.isOpenCone_top 0 g).mp hg
  have h0' := congrArg (fun S : 𝓓'((⊤ : Opens E), ℝ) ↦ S ψ) heuler0
  rw [Distribution.eulerOp_apply, show Module.finrank ℝ E = d from rfl, heuler_ψ] at h0'
  change -g φ = 0 at h0'
  linarith

omit [MeasurableSpace E] [BorelSpace E] in
/-- `(Pre 6)` (`[EK2002, Thm. 2.6.2]`): every degree-`0` positively homogeneous real distribution
`g : 𝓓'((⊤ : Opens E), ℝ)` on a nontrivial finite-dimensional inner product space `E` admits a
spherical distribution `α : SphereDistribution E` such that
`g φ = (α (TestFunction.sphereRadialAverage φ)).re` for all `φ ∈ 𝓓((⊤ : Opens E), ℝ)`. -/
theorem exists_sphereDistribution_of_isPosHomogeneous_zero [Nontrivial E]
    (g : 𝓓'((⊤ : Opens E), ℝ))
    (hg : Distribution.IsPosHomogeneous Distribution.isOpenCone_top 0 g) :
    ∃ α : SphereDistribution E, ∀ φ : 𝓓((⊤ : Opens E), ℝ),
      g φ = (α (TestFunction.sphereRadialAverage φ)).re := by
  let d : ℕ := Module.finrank ℝ E
  let c : ℝ := ∫ r in Ioi (0 : ℝ), sphereBump1D r * r ^ (d - 1)
  have hc_pos : 0 < c := SphereTestFunction.integral_sphereBump1D_mul_pow_pos (d - 1)
  let gC : 𝓓((⊤ : Opens E), ℂ) →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun ψ ↦
            ((g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ) : ℝ) : ℂ) +
              Complex.I * ((g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ) : ℝ) : ℂ)
          map_add' := fun ψ₁ ψ₂ ↦ by simp [map_add, Complex.ofReal_add]; ring
          map_smul' := fun z ψ ↦ by
            have hre : TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (z • ψ) =
                z.re • TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ -
                  z.im • TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ := by
              ext x; simp [Complex.mul_re, sub_eq_add_neg]
            have him : TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM (z • ψ) =
                z.re • TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ +
                  z.im • TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ := by
              ext x; simp [Complex.mul_im]
            rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
            simp only [smul_eq_mul, RingHom.id_apply]
            have hstep :
                ((z.re * g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ) -
                    z.im * g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ) : ℝ) : ℂ) +
                  Complex.I *
                    ((z.re * g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ) +
                      z.im * g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ) : ℝ) : ℂ)
                = ((z.re : ℂ) + Complex.I * (z.im : ℂ)) *
                    ((g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM ψ) : ℂ) +
                      Complex.I * (g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM ψ) : ℂ)) := by
              push_cast; ring_nf; rw [Complex.I_sq]; ring
            have hz : ((z.re : ℂ) + Complex.I * (z.im : ℂ)) = z := by
              rw [mul_comm Complex.I]; exact Complex.re_add_im z
            rw [hstep, hz] }
      cont :=
        (Complex.continuous_ofReal.comp
          (g.continuous.comp (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM).continuous)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp
            (g.continuous.comp (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM).continuous))) }
  let α : SphereDistribution E :=
    ((c⁻¹ : ℝ) : ℂ) • (gC.comp SphereTestFunction.extendToTestCLM)
  let g' : 𝓓'((⊤ : Opens E), ℝ) :=
    Complex.reCLM.comp ((α.restrictScalars ℝ).comp TestFunction.sphereRadialAverage)
  have hg'_hom : Distribution.IsPosHomogeneous Distribution.isOpenCone_top 0 g' := by
    rw [Distribution.isPosHomogeneous_iff_apply]
    intro r hr φ
    change (α (TestFunction.sphereRadialAverage
        (TestFunction.dilateCLM hr.ne' (mapsTo_univ _ _) φ))).re =
      (r ^ ((Module.finrank ℝ E : ℝ) + 0)) • (α (TestFunction.sphereRadialAverage φ)).re
    rw [TestFunction.sphereRadialAverage_dilateCLM hr (mapsTo_univ _ _) φ,
      add_zero, Real.rpow_natCast]
    change (α ((r ^ Module.finrank ℝ E : ℝ) • TestFunction.sphereRadialAverage φ)).re =
      r ^ Module.finrank ℝ E * (α (TestFunction.sphereRadialAverage φ)).re
    have hsmul : ((r ^ Module.finrank ℝ E : ℝ) • TestFunction.sphereRadialAverage φ) =
        (((r ^ Module.finrank ℝ E : ℝ) : ℂ) • TestFunction.sphereRadialAverage φ) := by
      ext θ; simp [Complex.real_smul]
    rw [hsmul, α.map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  let S : 𝓓'((⊤ : Opens E), ℝ) := g - g'
  have hS_vanish : Distribution.IsVanishingOn S ({0}ᶜ : Set E) := by
    intro φ hφ_supp
    have h0_not : (0 : E) ∉ tsupport (φ : E → ℝ) := fun hm ↦ hφ_supp hm rfl
    let τ : SphereTestFunction E := TestFunction.sphereRadialAverage φ
    let Ψ : 𝓓((⊤ : Opens E), ℝ) :=
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (SphereTestFunction.extendToTestCLM τ)
    have hg'_φ : g' φ = c⁻¹ * g Ψ := by
      change (((c⁻¹ : ℝ) : ℂ) * gC (SphereTestFunction.extendToTestCLM τ)).re = c⁻¹ * g Ψ
      rw [Complex.re_ofReal_mul]
      congr 1
      change ((g Ψ : ℝ) + Complex.I *
          (g (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM
            (SphereTestFunction.extendToTestCLM τ)) : ℝ)).re = g Ψ
      simp [Complex.add_re, Complex.ofReal_re, Complex.I_re]
    have hΨ_zero_ball : ∀ x : E, ‖x‖ ≤ 1 / 2 → Ψ x = 0 := fun x hx ↦ by
      change (SphereTestFunction.extendCLM τ x).re = 0
      rw [SphereTestFunction.extendCLM_apply]
      by_cases hx0 : x = 0
      · subst hx0; simp [sphereRadialExtend_zero]
      · rw [sphereRadialExtend_of_ne (sphereCutoff E) τ hx0, sphereCutoff_eq_zero_of_norm_le hx,
          Complex.ofReal_zero, zero_mul, Complex.zero_re]
    have h0_not_Ψ : (0 : E) ∉ tsupport (Ψ : E → ℝ) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [Metric.ball_mem_nhds (0 : E) (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
      have hx' : ‖x‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      exact hΨ_zero_ball x hx'.le
    have h0_not_diff : (0 : E) ∉ tsupport ((φ - c⁻¹ • Ψ : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) := by
      intro hm
      have hsub : tsupport ((φ - c⁻¹ • Ψ : 𝓓((⊤ : Opens E), ℝ)) : E → ℝ) ⊆
          tsupport (φ : E → ℝ) ∪ tsupport (Ψ : E → ℝ) := by
        refine (tsupport_sub (φ : E → ℝ) (c⁻¹ • (Ψ : E → ℝ))).trans ?_
        exact union_subset_union_right _ (tsupport_smul_subset_right (fun _ ↦ c⁻¹) (Ψ : E → ℝ))
      rcases hsub hm with h1 | h2
      · exact h0_not h1
      · exact h0_not_Ψ h2
    have havg_Ψ : TestFunction.sphereRadialAverage Ψ = c • τ := by
      ext θ
      rw [TestFunction.sphereRadialAverage_apply, FunLike.coe_smul, Pi.smul_apply,
        Complex.real_smul]
      have hτ_real : τ θ = ((∫ s in Ioi (0 : ℝ), s ^ (d - 1) * φ (s • (θ : E)) : ℝ) : ℂ) :=
        TestFunction.sphereRadialAverage_apply φ θ
      rw [hτ_real, ← Complex.ofReal_mul]
      congr 1
      have hpt : ∀ r ∈ Ioi (0 : ℝ),
          r ^ (d - 1) * Ψ (r • (θ : E)) =
            (sphereBump1D r * r ^ (d - 1)) *
              ∫ s in Ioi (0 : ℝ), s ^ (d - 1) * φ (s • (θ : E)) := fun r hr ↦ by
        have hr_pos : 0 < r := hr
        have hθ0 : (θ : E) ≠ 0 := by
          intro h0
          have h1 := norm_eq_of_mem_sphere θ
          simp [h0] at h1
        have hrθ0 : r • (θ : E) ≠ 0 := smul_ne_zero hr_pos.ne' hθ0
        have hΨ_pt : Ψ (r • (θ : E)) = sphereCutoff E (r • (θ : E)) * (τ θ).re := by
          change (SphereTestFunction.extendCLM τ (r • (θ : E))).re = _
          rw [SphereTestFunction.extendCLM_apply,
            sphereRadialExtend_of_ne (sphereCutoff E) τ hrθ0, Complex.re_ofReal_mul]
          have hrad_eq : (⟨‖r • (θ : E)‖⁻¹ • (r • (θ : E)),
              radialProj_mem_sphere hrθ0⟩ : sphere (0 : E) 1) = θ := by
            ext
            simp [norm_smul, norm_eq_of_mem_sphere θ, Real.norm_of_nonneg hr_pos.le,
              smul_smul, inv_mul_cancel₀ hr_pos.ne']
          rw [hrad_eq]
        have hcut : sphereCutoff E (r • (θ : E)) = sphereBump1D r := by
          rw [sphereCutoff_def, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
            Real.norm_of_nonneg hr_pos.le]
        rw [hΨ_pt, hcut, hτ_real, Complex.ofReal_re]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_mul_const]
    have havg_diff : TestFunction.sphereRadialAverage (φ - c⁻¹ • Ψ) = 0 := by
      rw [map_sub, map_smul, havg_Ψ, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
      exact sub_self τ
    have hg_diff := apply_eq_zero_of_zero_outside_origin_of_sphereRadialAverage_eq_zero g hg
      (φ - c⁻¹ • Ψ) h0_not_diff havg_diff
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hg_diff
    change g φ - g' φ = 0
    rw [hg_diff, hg'_φ, sub_self]
  have hS_supp : Distribution.dsupport S ⊆ {0} := by
    intro x hx
    rw [mem_singleton_iff]
    by_contra hx0
    exact Set.disjoint_left.mp (hS_vanish.disjoint_dsupport isOpen_compl_singleton) hx0 hx
  have hS0 : S = 0 := Distribution.eq_zero_of_dsupport_subset_zero_of_isPosHomogeneous_zero S
    hS_supp (hg.sub hg'_hom)
  refine ⟨α, fun φ ↦ ?_⟩
  have hφ := congrArg (fun U : 𝓓'((⊤ : Opens E), ℝ) ↦ U φ) (sub_eq_zero.mp hS0)
  exact hφ

omit [MeasurableSpace E] [BorelSpace E] in
/-- `(Pre 5)`–`(Pre 7)`: on a nontrivial finite-dimensional inner product space `E`, `f` has a
thick distributional point value at `x₀` if and only if the one-sided distributional limit
`lim_{ε → 0⁺} f(x₀ + ε x) = g` exists in `𝓓'((⊤ : Opens E), ℝ)`. -/
theorem thickPointValue_iff_exists_oneSidedDistributionalLimit [Nontrivial E]
    (f : 𝓓'((⊤ : Opens E), ℝ)) (x₀ : E) :
    (∃ α : SphereDistribution E, HasThickPointValue f x₀ α) ↔
      ∃ g : 𝓓'((⊤ : Opens E), ℝ), HasOneSidedDistributionalLimit f x₀ g := by
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨Complex.reCLM.comp ((α.restrictScalars ℝ).comp TestFunction.sphereRadialAverage), hα⟩
  · rintro ⟨g, hg⟩
    obtain ⟨α, hα⟩ := exists_sphereDistribution_of_isPosHomogeneous_zero g
      (oneSidedDistributionalLimit_isPosHomogeneous_zero hg)
    refine ⟨α, fun φ ↦ ?_⟩
    rw [← hα φ]
    exact hg φ

omit [MeasurableSpace E] [BorelSpace E] in
/-- Real-valued slice of a spherical test function `τ : SphereTestFunction E`, given by
`w ↦ ((τ w).re : ℂ)`. -/
def realSpherePart (τ : SphereTestFunction E) : SphereTestFunction E :=
  ⟨fun w ↦ ((τ w).re : ℂ), by
    let g : 𝓓((⊤ : Opens E), ℝ) :=
      TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM (SphereTestFunction.extendToTestCLM τ)
    have hcont : ContDiff ℝ ∞ (sphereRadialExtend (sphereCutoff E) fun w ↦ ((τ w).re : ℂ)) := by
      have heq : sphereRadialExtend (sphereCutoff E) (fun w ↦ ((τ w).re : ℂ)) =
          fun x ↦ ((g x : ℝ) : ℂ) := by
        ext x
        by_cases hx0 : x = 0
        · subst hx0; simp [g, sphereRadialExtend_zero, SphereTestFunction.extendCLM_apply]
        · simp only [g, TestFunction.postcompCLM_apply, Function.comp_apply,
            SphereTestFunction.extendToTestCLM_apply, SphereTestFunction.extendCLM_apply,
            sphereRadialExtend_of_ne _ _ hx0]
          simp [Complex.ofReal_mul]
      rw [heq]
      exact Complex.ofRealCLM.contDiff.comp g.contDiff
    exact hcont⟩

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise evaluation of `realSpherePart`. -/
@[simp, grind =]
theorem realSpherePart_apply (τ : SphereTestFunction E) (w : Metric.sphere (0 : E) 1) :
    realSpherePart τ w = ((τ w).re : ℂ) := by
  unfold realSpherePart
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
/-- `(Pre 8)`: if `f` has thick distributional point value `α` at `x₀`, then `f` satisfies the
radial-spherical thick limit formula `(Pre 8)` for every real-valued spherical test function
`τ`. -/
theorem thickRadialLim_of_thickPointValue
    {f : 𝓓'((⊤ : Opens E), ℝ)} {x₀ : E} {α : SphereDistribution E}
    (hα : HasThickPointValue f x₀ α) :
    HasThickRadialLim f x₀ α := by
  intro ρ τ hτ ρ_weighted
  let d : ℕ := Module.finrank ℝ E
  have havg : TestFunction.sphereRadialAverage (polarProductTest ρ_weighted τ) =
      ((∫ r in Ioi (0 : ℝ), ρ r : ℝ) : ℂ) • τ := by
    ext θ
    rw [TestFunction.sphereRadialAverage_apply]
    change ((∫ r in Ioi (0 : ℝ),
        r ^ (Module.finrank ℝ E - 1) * polarProductTest ρ_weighted τ (r • (θ : E)) : ℝ) : ℂ) =
      ((∫ r in Ioi (0 : ℝ), ρ r : ℝ) : ℂ) * τ θ
    have hτθ : τ θ = ((τ θ).re : ℂ) := by simp [Complex.ext_iff, hτ θ]
    rw [hτθ, ← Complex.ofReal_mul]
    congr 1
    have hpt : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (d - 1) * polarProductTest ρ_weighted τ (r • (θ : E)) = ρ r * (τ θ).re :=
      fun r hr ↦ by
        have hr_pos : 0 < r := hr
        have hθ0 : (θ : E) ≠ 0 := by
          intro h0
          have h1 := norm_eq_of_mem_sphere θ
          simp [h0] at h1
        have hrθ0 : r • (θ : E) ≠ 0 := smul_ne_zero hr_pos.ne' hθ0
        rw [polarProductTest_apply_of_ne_zero ρ_weighted τ hrθ0]
        have hnorm : ‖r • (θ : E)‖ = r := by
          rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr_pos.le]
        have hrad_eq : (⟨‖r • (θ : E)‖⁻¹ • (r • (θ : E)),
            radialProj_mem_sphere hrθ0⟩ : sphere (0 : E) 1) = θ := by
          ext; simp [hnorm, smul_smul, inv_mul_cancel₀ hr_pos.ne']
        have hρw : ρ_weighted r = r ^ (-((d - 1 : ℕ) : ℝ)) * ρ r := rfl
        rw [hrad_eq, hnorm, hρw, Real.rpow_neg hr_pos.le,
          Real.rpow_natCast, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero (d - 1) hr_pos.ne'), one_mul]
    rw [show Module.finrank ℝ E = d from rfl, setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_mul_const]
  have hlim := hα (polarProductTest ρ_weighted τ)
  rw [havg, α.map_smul, smul_eq_mul, Complex.re_ofReal_mul] at hlim
  exact hlim

end Preliminaries

end Papers.arxiv_2102_13641

end
