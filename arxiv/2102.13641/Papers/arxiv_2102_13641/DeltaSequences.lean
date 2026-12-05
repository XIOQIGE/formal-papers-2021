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

public import Papers.arxiv_2102_13641.Defs

import PaperLib.MeasureTheory.Function.Lp.Dual
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.Restriction
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Delta Sequences and Positive-Test-Function Characterizations

This module formalizes Sections 5 and 6 of Estrada and Kellinsky-Gonzalez (`arXiv:2102.13641v1`):
generation of delta sequences by rescaling (`(5.3)`), convergence of shrinking-support
normalized positive test functions (Lemma 5.1, `(5.4)`), decomposition of arbitrary (and
even 1D) test functions as differences of positive normalized test functions (Lemma 6.1,
`(6.2)`), and characterizations of `L^∞(U)` regularity, `L^∞(U)` norm, and `L¹(U)` essential
supremum and infimum via pairings against positive normalized test functions (Lemmas 6.2–6.4,
`(6.3)`–`(6.8)`).

## Main declarations

* `Papers.«arxiv-2102.13641».integral_rescaledTest`,
  `Papers.«arxiv-2102.13641».isPosNormalizedTest_rescaledTest`,
  `Papers.«arxiv-2102.13641».isPosNormalizedTest_standardDeltaSeq`:
  integral and positivity invariance of rescaled and standard delta sequences.
* `Papers.«arxiv-2102.13641».isTestDeltaSeq_smul_rescaledTest`,
  `Papers.«arxiv-2102.13641».isTestDeltaSeq_standardDeltaSeq_of_integral_ne_zero`,
  `Papers.«arxiv-2102.13641».isTestDeltaSeq_standardDeltaSeq`:
  standard delta sequence generation `(5.3)`.
* `Papers.«arxiv-2102.13641».isTestDeltaSeq_of_tsupport_subset_ball`:
  Lemma 5.1 (`(5.4)`), shrinking-support positive normalized test sequences are delta
  sequences.
* `Papers.«arxiv-2102.13641».exists_eq_sub_posNormalizedTest_of_nonempty`,
  `Papers.«arxiv-2102.13641».exists_eq_sub_posNormalizedTest`,
  `Papers.«arxiv-2102.13641».exists_eq_sub_even_posNormalizedTest`,
  `Papers.«arxiv-2102.13641».exists_eq_sub_posNormalizedTest_add_le`:
  Lemma 6.1 (`(6.2)`), decomposition into positive normalized test functions.
* `Papers.«arxiv-2102.13641».exists_memLp_top_iff_bdd_posNormalizedTest`:
  Lemma 6.2 (`(6.3)`, `(6.4)`), `L^∞(U)` regularity criterion.
* `Papers.«arxiv-2102.13641».eLpNorm_top_eq_sSup_posNormalizedTest`,
  `Papers.«arxiv-2102.13641».eLpNorm_top_eq_sInf_posNormalizedTest`:
  Lemma 6.3 (`(6.5)`, `(6.6)`), `L^∞(U)` norm formulas.
* `Papers.«arxiv-2102.13641».essSup_ereal_eq_sSup_posNormalizedTest`,
  `Papers.«arxiv-2102.13641».essInf_ereal_eq_sInf_posNormalizedTest`:
  Lemma 6.4 (`(6.7)`, `(6.8)`), essential supremum and infimum for `f ∈ L¹(U)`.

## Source correspondence

* `main.tex` (`arXiv:2102.13641v1`, Sections 5 and 6):
  * `(5.3)`: `isTestDeltaSeq_smul_rescaledTest`,
    `isTestDeltaSeq_standardDeltaSeq_of_integral_ne_zero`, `isTestDeltaSeq_standardDeltaSeq`.
  * Lemma 5.1 / `(5.4)`: `isTestDeltaSeq_of_tsupport_subset_ball`.
  * Lemma 6.1 / `(6.2)`:
    `exists_eq_sub_posNormalizedTest_of_nonempty`, `exists_eq_sub_posNormalizedTest`,
    `exists_eq_sub_even_posNormalizedTest`, `exists_eq_sub_posNormalizedTest_add_le`.
  * Lemma 6.2 / `(6.3)`, `(6.4)`:
    `exists_memLp_top_iff_bdd_posNormalizedTest`.
  * Lemma 6.3 / `(6.5)`, `(6.6)`:
    `eLpNorm_top_eq_sSup_posNormalizedTest`, `eLpNorm_top_eq_sInf_posNormalizedTest`.
  * Lemma 6.4 / `(6.7)`, `(6.8)`:
    `essSup_ereal_eq_sSup_posNormalizedTest`, `essInf_ereal_eq_sInf_posNormalizedTest`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_13641

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal InnerProductSpace NNReal
  Pointwise Topology

/-! ### Section 5: Delta sequences, rescaling, and shrinking support -/

section DeltaSequences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Rescaling `r^d φ(r • x)` preserves the Lebesgue integral on `E` for `r ≠ 0`. -/
theorem integral_rescaledTest {r : ℝ} (hr : r ≠ 0) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∫ x : E, rescaledTest r φ x = ∫ x : E, φ x := by
  simp_rw [rescaledTest_apply_of_ne_zero hr]
  have huniv : r • (univ : Set E) = univ :=
    ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨r⁻¹ • x, trivial, smul_inv_smul₀ hr x⟩⟩
  rw [integral_const_mul, ← setIntegral_univ,
    Measure.setIntegral_comp_smul volume (φ : E → ℝ) univ hr,
    huniv, setIntegral_univ, smul_eq_mul]
  have hpow : |r| ^ (Module.finrank ℝ E : ℝ) * |(r ^ Module.finrank ℝ E)⁻¹| = 1 := by
    rw [Real.rpow_natCast, ← abs_pow, abs_inv, mul_inv_cancel₀ (abs_ne_zero.mpr (pow_ne_zero _ hr))]
  rw [← mul_assoc, hpow, one_mul]

/-- Rescaling preserves `IsPosNormalizedTest` for nonzero scale factors. -/
theorem isPosNormalizedTest_rescaledTest {r : ℝ} (hr : r ≠ 0) {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : IsPosNormalizedTest φ) : IsPosNormalizedTest (rescaledTest r φ) := by
  rw [isPosNormalizedTest_iff] at hφ ⊢
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [rescaledTest_apply_of_ne_zero hr]
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg r) _) (hφ.1 _)
  · rw [integral_rescaledTest hr, hφ.2]

/-- Every term of `standardDeltaSeq φ` is a positive normalized test function whenever `φ` is. -/
theorem isPosNormalizedTest_standardDeltaSeq {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : IsPosNormalizedTest φ) (n : ℕ) : IsPosNormalizedTest (standardDeltaSeq φ n) := by
  have heq : standardDeltaSeq φ n = rescaledTest ((n : ℝ) + 1) φ := by
    ext x
    simp [rescaledTest_apply_of_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0),
      abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  rw [heq]
  exact isPosNormalizedTest_rescaledTest (by positivity) hφ

/-- **Standard delta sequence generation `(del 4)`**: if `φ : 𝓓(E, ℝ)` has nonzero integral and
`ξ : ℕ → ℝ` satisfies `ξ n > 0` with `ξ n → ∞`, then `g_n(x) = (ξ_n^d / ∫ φ) φ(ξ_n x)` is a
delta sequence. -/
theorem isTestDeltaSeq_smul_rescaledTest {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : ∫ x : E, φ x ≠ 0) {ξ : ℕ → ℝ} (hξ_pos : ∀ n : ℕ, 0 < ξ n)
    (hξ_top : Tendsto ξ atTop atTop) :
    IsTestDeltaSeq (fun n : ℕ ↦ (∫ x : E, φ x)⁻¹ • rescaledTest (ξ n) φ) := by
  rw [isTestDeltaSeq_iff]
  intro ψ
  set c : ℝ := ∫ x : E, φ x
  have hterm : ∀ n : ℕ,
      ∫ x : E, (c⁻¹ • rescaledTest (ξ n) φ) x * ψ x =
        c⁻¹ * ∫ y : E, φ y * ψ ((ξ n)⁻¹ • y) := fun n ↦ by
    have hξn : ξ n ≠ 0 := (hξ_pos n).ne'
    have huniv : ξ n • (univ : Set E) = univ :=
      ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨(ξ n)⁻¹ • x, trivial, smul_inv_smul₀ hξn x⟩⟩
    have heq : (fun x : E ↦ (c⁻¹ • rescaledTest (ξ n) φ) x * ψ x) =
        fun x : E ↦ (c⁻¹ * |ξ n| ^ (Module.finrank ℝ E : ℝ)) *
          (φ (ξ n • x) * ψ ((ξ n)⁻¹ • (ξ n • x))) := by
      ext x
      rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, rescaledTest_apply_of_ne_zero hξn,
        inv_smul_smul₀ hξn]
      ring
    rw [heq, integral_const_mul, ← setIntegral_univ,
      Measure.setIntegral_comp_smul volume (fun y : E ↦ φ y * ψ ((ξ n)⁻¹ • y)) univ hξn,
      huniv, setIntegral_univ, smul_eq_mul]
    have hpow : |ξ n| ^ (Module.finrank ℝ E : ℝ) * |(ξ n ^ Module.finrank ℝ E)⁻¹| = 1 := by
      rw [Real.rpow_natCast, ← abs_pow, abs_inv,
        mul_inv_cancel₀ (abs_ne_zero.mpr (pow_ne_zero _ hξn))]
    calc c⁻¹ * |ξ n| ^ (Module.finrank ℝ E : ℝ) *
            (|(ξ n ^ Module.finrank ℝ E)⁻¹| * ∫ y : E, φ y * ψ ((ξ n)⁻¹ • y))
        = c⁻¹ * (|ξ n| ^ (Module.finrank ℝ E : ℝ) * |(ξ n ^ Module.finrank ℝ E)⁻¹|) *
            ∫ y : E, φ y * ψ ((ξ n)⁻¹ • y) := by ring
      _ = c⁻¹ * ∫ y : E, φ y * ψ ((ξ n)⁻¹ • y) := by rw [hpow, mul_one]
  simp_rw [hterm]
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ y : E, φ y * ψ ((ξ n)⁻¹ • y)) atTop
      (𝓝 (∫ y : E, φ y * ψ 0)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : E ↦ ‖φ y‖ * ‖(ψ : E →ᵇ ℝ)‖)
      (fun n ↦ (φ.continuous.mul
        (ψ.continuous.comp (continuous_const.smul continuous_id))).aestronglyMeasurable)
      ((φ.continuous.norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm).mul_const _)
      (fun n ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        (BoundedContinuousFunction.norm_coe_le_norm (ψ : E →ᵇ ℝ) _) (norm_nonneg _)
    · have hinv : Tendsto (fun n : ℕ ↦ (ξ n)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hξ_top
      have hpt : Tendsto (fun n : ℕ ↦ (ξ n)⁻¹ • y) atTop (𝓝 ((0 : ℝ) • y)) :=
        hinv.smul_const y
      rw [zero_smul] at hpt
      exact Tendsto.mul tendsto_const_nhds (ψ.continuous.continuousAt.tendsto.comp hpt)
  have htarget : c⁻¹ * ∫ y : E, φ y * ψ 0 = ψ 0 := by
    rw [integral_mul_const, ← mul_assoc, inv_mul_cancel₀ hφ, one_mul]
  rw [← htarget]
  exact hlim_int.const_mul c⁻¹

/-- `(del 4)` for `ξ_n = n + 1`: normalizing `standardDeltaSeq φ` by `(∫ φ)⁻¹` yields a delta
sequence whenever `∫ φ ≠ 0`. -/
theorem isTestDeltaSeq_standardDeltaSeq_of_integral_ne_zero {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : ∫ x : E, φ x ≠ 0) :
    IsTestDeltaSeq (fun n : ℕ ↦ (∫ x : E, φ x)⁻¹ • standardDeltaSeq φ n) := by
  have hseq : (fun n : ℕ ↦ (∫ x : E, φ x)⁻¹ • standardDeltaSeq φ n) =
      fun n : ℕ ↦ (∫ x : E, φ x)⁻¹ • rescaledTest ((n : ℝ) + 1) φ := by
    ext n x
    simp [rescaledTest_apply_of_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0),
      abs_of_pos (by positivity : 0 < (n : ℝ) + 1)]
  rw [hseq]
  exact isTestDeltaSeq_smul_rescaledTest hφ (fun n ↦ by positivity)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- `(del 4)` for positive normalized test functions: `standardDeltaSeq φ` is a delta sequence. -/
theorem isTestDeltaSeq_standardDeltaSeq {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : IsPosNormalizedTest φ) : IsTestDeltaSeq (standardDeltaSeq φ) := by
  rw [isPosNormalizedTest_iff] at hφ
  have hseq : standardDeltaSeq φ =
      fun n : ℕ ↦ (∫ x : E, φ x)⁻¹ • standardDeltaSeq φ n := by
    ext n x
    simp [hφ.2]
  rw [hseq]
  exact isTestDeltaSeq_standardDeltaSeq_of_integral_ne_zero (hφ.2 ▸ one_ne_zero)

/-- **`Lemma DS 1` (`(DS 1)`)**: any sequence `ψ_n` of positive normalized test functions with
`tsupport ψ_n ⊆ B(0, r_n)` and `r_n → 0` is a delta sequence. -/
theorem isTestDeltaSeq_of_tsupport_subset_ball {ψ : ℕ → 𝓓((⊤ : Opens E), ℝ)}
    (hψ : ∀ n : ℕ, IsPosNormalizedTest (ψ n))
    (hr : ∃ r : ℕ → ℝ, (∀ n : ℕ, 0 < r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n : ℕ, tsupport (ψ n : E → ℝ) ⊆ Metric.ball (0 : E) (r n)) :
    IsTestDeltaSeq ψ := by
  simp_rw [isPosNormalizedTest_iff] at hψ
  rw [isTestDeltaSeq_iff]
  intro φ
  obtain ⟨r, hr_pos, hr_lim, hr_supp⟩ := hr
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hφ_cont⟩ := Metric.continuousAt_iff.mp φ.continuous.continuousAt (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_lim δ hδ
  refine ⟨N, fun n hn ↦ ?_⟩
  have hrn_lt : r n < δ := by
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hr_pos n)] at hdist
  have hint_ψ : Integrable (fun x : E ↦ ψ n x) volume :=
    (ψ n).continuous.integrable_of_hasCompactSupport (ψ n).hasCompactSupport
  have hint_prod : Integrable (fun x : E ↦ ψ n x * φ x) volume :=
    ((ψ n).continuous.mul φ.continuous).integrable_of_hasCompactSupport
      (ψ n).hasCompactSupport.mul_right
  have hint_const : Integrable (fun x : E ↦ ψ n x * φ 0) volume := hint_ψ.mul_const _
  have hdiff : (∫ x : E, ψ n x * φ x) - φ 0 = ∫ x : E, ψ n x * (φ x - φ 0) := by
    have h1 : φ 0 = ∫ x : E, ψ n x * φ 0 := by
      rw [integral_mul_const, (hψ n).2, one_mul]
    calc (∫ x : E, ψ n x * φ x) - φ 0
        = (∫ x : E, ψ n x * φ x) - ∫ x : E, ψ n x * φ 0 := by rw [← h1]
      _ = ∫ x : E, (ψ n x * φ x - ψ n x * φ 0) := (integral_sub hint_prod hint_const).symm
      _ = ∫ x : E, ψ n x * (φ x - φ 0) := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          ring
  rw [Real.dist_eq, hdiff]
  have hle : ‖∫ x : E, ψ n x * (φ x - φ 0)‖ ≤ ∫ x : E, ψ n x * (ε / 2) := by
    refine norm_integral_le_of_norm_le (hint_ψ.mul_const _) (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ tsupport (ψ n : E → ℝ)
    · have hx_ball : dist x 0 < δ := (Metric.mem_ball.mp (hr_supp n hx)).trans hrn_lt
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((hψ n).1 x), ← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left (hφ_cont hx_ball).le ((hψ n).1 x)
    · have h0 : ψ n x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hbound : ∫ x : E, ψ n x * (ε / 2) = ε / 2 := by
    rw [integral_mul_const, (hψ n).2, one_mul]
  exact hle.trans_lt (hbound.trans_lt (half_lt_self hε))

end DeltaSequences

/-! ### Section 6: Decompositions and `L^∞` / `L¹` characterizations -/

section SeveralLemmas

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma integral_pos_of_nonneg_of_pos {Ω : Opens E} (ζ : 𝓓(Ω, ℝ))
    (hζ_nonneg : ∀ x : E, 0 ≤ ζ x) {x₀ : E} (hx₀ : 0 < ζ x₀) :
    0 < ∫ x : E, ζ x := by
  rw [integral_pos_iff_support_of_nonneg hζ_nonneg
    (ζ.continuous.integrable_of_hasCompactSupport ζ.hasCompactSupport)]
  exact (ζ.continuous.isOpen_support).measure_pos volume ⟨x₀, hx₀.ne'⟩

private lemma isFiniteMeasureOnCompacts_comap_val (U : Opens E) :
    IsFiniteMeasureOnCompacts (volume.comap ((↑) : U → E)) :=
  ⟨fun K hK ↦ by
    have hemb : MeasurableEmbedding ((↑) : U → E) :=
      MeasurableEmbedding.subtype_coe (Opens.isOpen U).measurableSet
    rw [Measure.comap_apply ((↑) : U → E) Subtype.val_injective
      (fun s hs ↦ hemb.measurableSet_image.mpr hs) volume hK.isClosed.measurableSet]
    exact (hK.image continuous_subtype_val).measure_lt_top (μ := volume)⟩

private lemma integral_comap_opens {U : Opens E} (f : E → ℝ) :
    ∫ x : U, f x ∂(volume.comap ((↑) : U → E)) = ∫ x in (U : Set E), f x :=
  integral_subtype_comap (μ := volume) (Opens.isOpen U).measurableSet f

private lemma setIntegral_test_eq_integral {U : Opens E} (φ : 𝓓(U, ℝ)) (g : E → ℝ) :
    ∫ x in (U : Set E), g x * φ x = ∫ x : E, g x * φ x := by
  refine setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (U : Set E))
    (f := fun x : E ↦ g x * φ x) fun x hx ↦ ?_
  have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (φ.tsupport_subset hm)
  simp [hφ0]

private lemma integral_subtype_test {U : Opens E} (ψ : 𝓓(U, ℝ)) :
    ∫ x : U, |ψ x| ∂(volume.comap ((↑) : U → E)) = ∫ x : E, |ψ x| := by
  rw [integral_comap_opens (fun x : E ↦ |ψ x|),
    setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume) (s := (U : Set E))
      (f := fun x : E ↦ |ψ x|)]
  intro x hx
  have hψ0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (ψ.tsupport_subset hm)
  simp [hψ0]

private lemma norm_toLp_one_test {U : Opens E}
    [IsFiniteMeasureOnCompacts (volume.comap ((↑) : U → E))] (ψ : 𝓓(U, ℝ)) :
    ‖TestFunction.toLp 1 (volume.comap ((↑) : U → E)) ψ‖ = ∫ x : E, |ψ x| := by
  have hint : Integrable (fun x : U ↦ |ψ x|) (volume.comap ((↑) : U → E)) :=
    (memLp_one_iff_integrable.mp
      (TestFunction.memLp_subtype (p := 1) (μ := volume.comap ((↑) : U → E)) ψ)).norm
  rw [← toReal_eNorm, TestFunction.enorm_toLp_one]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _), integral_subtype_test]

private lemma norm_restrictCLM_le_of_memLp_top {sf : 𝓓'((⊤ : Opens E), ℝ)} {U : Opens E}
    {f : E → ℝ} (hf : MemLp f ∞ (volume.restrict (U : Set E)))
    (hsf : ∀ ψ : 𝓓(U, ℝ), Distribution.restrictCLM sf ψ = ∫ x in (U : Set E), f x * ψ x)
    {φ : 𝓓(U, ℝ)} (hφ : IsPosNormalizedTest φ) :
    |Distribution.restrictCLM sf φ| ≤ (eLpNorm f ∞ (volume.restrict (U : Set E))).toReal := by
  rw [isPosNormalizedTest_iff] at hφ
  let μR : Measure E := volume.restrict (U : Set E)
  set K : ℝ := (eLpNorm f ∞ μR).toReal
  have hae : ∀ᵐ x ∂μR, ‖f x‖ₑ ≤ eLpNorm f ∞ μR := by
    rw [eLpNorm_exponent_top]
    · exact eNorm_ae_le_eLpNormEssSup f μR
    · exact hf.aestronglyMeasurable
  have hpt : ∀ᵐ x ∂μR, ‖f x * φ x‖ ≤ K * φ x := by
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.1 x)]
    have hfx : |f x| ≤ K := by
      rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ← Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_toReal hf.eLpNorm_ne_top]
      exact hx
    exact mul_le_mul_of_nonneg_right hfx (hφ.1 x)
  have hint_φ : Integrable (fun x : E ↦ K * φ x) μR :=
    ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).integrableOn).const_mul K
  have hφ_int : ∫ x in (U : Set E), φ x = 1 := by
    have h1 : ∫ x in (U : Set E), (1 : ℝ) * φ x = ∫ x : E, (1 : ℝ) * φ x :=
      setIntegral_test_eq_integral φ 1
    simpa [hφ.2] using h1
  rw [hsf φ, ← Real.norm_eq_abs]
  calc ‖∫ x in (U : Set E), f x * φ x‖
      ≤ ∫ x in (U : Set E), K * φ x := norm_integral_le_of_norm_le hint_φ hpt
    _ = K * ∫ x in (U : Set E), φ x := integral_const_mul K _
    _ = K := by rw [hφ_int, mul_one]

/-- **`Lemma DD 1` on open subsets**: on any nonempty open set `U ⊆ E`, every real test function
`φ : 𝓓(U, ℝ)` is a difference `c₁ • ψ₁ - c₂ • ψ₂` with `c₁, c₂ > 0` and `ψ₁, ψ₂` positive
normalized test functions on `U`. -/
theorem exists_eq_sub_posNormalizedTest_of_nonempty {U : Opens E}
    (hU : (U : Set E).Nonempty) (φ : 𝓓(U, ℝ)) :
    ∃ (c₁ c₂ : ℝ) (ψ₁ ψ₂ : 𝓓(U, ℝ)),
      0 < c₁ ∧ 0 < c₂ ∧ IsPosNormalizedTest ψ₁ ∧ IsPosNormalizedTest ψ₂ ∧
        φ = c₁ • ψ₁ - c₂ • ψ₂ := by
  obtain ⟨x₀, hx₀⟩ := hU
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp (Opens.isOpen U) x₀ hx₀
  let K : Set E := tsupport (φ : E → ℝ) ∪ Metric.closedBall x₀ (r / 2)
  have hK : IsCompact K :=
    φ.hasCompactSupport.isCompact.union (isCompact_closedBall x₀ (r / 2))
  have hKU : K ⊆ (U : Set E) :=
    union_subset φ.tsupport_subset ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hrU)
  obtain ⟨χ, hχ01, hχ1, _⟩ :
      ∃ χ : 𝓓(U, ℝ), (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧
        tsupport (χ : E → ℝ) ⊆ (U : Set E) :=
    TestFunction.exists_cutoff_tsupport_subset hK (Opens.isOpen U) hKU Subset.rfl
  have hχK : ∀ x ∈ K, χ x = 1 := hχ1.self_of_nhdsSet
  let M : ℝ := ‖(φ : E →ᵇ ℝ)‖ + 1
  have hM_pos : 0 < M := by positivity
  let ζ₁ : 𝓓(U, ℝ) := M • χ
  let ζ₂ : 𝓓(U, ℝ) := ζ₁ - φ
  have hζ₁_nonneg : ∀ x : E, 0 ≤ ζ₁ x := fun x ↦ mul_nonneg hM_pos.le (hχ01 x).1
  have hζ₂_nonneg : ∀ x : E, 0 ≤ ζ₂ x := fun x ↦ by
    change M * χ x - φ x ≥ 0
    by_cases hx : x ∈ tsupport (φ : E → ℝ)
    · rw [hχK x (Or.inl hx), mul_one]
      have hφ_le : φ x ≤ ‖(φ : E →ᵇ ℝ)‖ :=
        (le_abs_self _).trans (BoundedContinuousFunction.norm_coe_le_norm (φ : E →ᵇ ℝ) x)
      linarith
    · rw [image_eq_zero_of_notMem_tsupport hx, sub_zero]
      exact mul_nonneg hM_pos.le (hχ01 x).1
  have hx₀K : x₀ ∈ K := Or.inr (Metric.mem_closedBall_self (by positivity))
  have hζ₁_x₀ : 0 < ζ₁ x₀ := by
    change 0 < M * χ x₀
    rw [hχK x₀ hx₀K, mul_one]
    exact hM_pos
  have hζ₂_x₀ : 0 < ζ₂ x₀ := by
    change 0 < M * χ x₀ - φ x₀
    rw [hχK x₀ hx₀K, mul_one]
    have hφ_le : φ x₀ ≤ ‖(φ : E →ᵇ ℝ)‖ :=
      (le_abs_self _).trans (BoundedContinuousFunction.norm_coe_le_norm (φ : E →ᵇ ℝ) x₀)
    linarith
  set c₁ : ℝ := ∫ x : E, ζ₁ x
  set c₂ : ℝ := ∫ x : E, ζ₂ x
  have hc₁ : 0 < c₁ := integral_pos_of_nonneg_of_pos ζ₁ hζ₁_nonneg hζ₁_x₀
  have hc₂ : 0 < c₂ := integral_pos_of_nonneg_of_pos ζ₂ hζ₂_nonneg hζ₂_x₀
  refine ⟨c₁, c₂, c₁⁻¹ • ζ₁, c₂⁻¹ • ζ₂, hc₁, hc₂, ?_, ?_, ?_⟩
  · rw [isPosNormalizedTest_iff]
    refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hc₁.le) (hζ₁_nonneg x), ?_⟩
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, inv_mul_cancel₀ hc₁.ne']
  · rw [isPosNormalizedTest_iff]
    refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hc₂.le) (hζ₂_nonneg x), ?_⟩
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, inv_mul_cancel₀ hc₂.ne']
  · rw [smul_smul, mul_inv_cancel₀ hc₁.ne', one_smul,
      smul_smul, mul_inv_cancel₀ hc₂.ne', one_smul]
    simp [ζ₂]

/-- **`Lemma DD 1` (`(DD 5)`)**: every real test function `φ : 𝓓((⊤ : Opens E), ℝ)` can be
written as `φ = c₁ • ψ₁ - c₂ • ψ₂` with `c₁, c₂ > 0` and `ψ₁, ψ₂` positive normalized test
functions. -/
theorem exists_eq_sub_posNormalizedTest (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ∃ (c₁ c₂ : ℝ) (ψ₁ ψ₂ : 𝓓((⊤ : Opens E), ℝ)),
      0 < c₁ ∧ 0 < c₂ ∧ IsPosNormalizedTest ψ₁ ∧ IsPosNormalizedTest ψ₂ ∧
        φ = c₁ • ψ₁ - c₂ • ψ₂ :=
  exists_eq_sub_posNormalizedTest_of_nonempty ⟨0, trivial⟩ φ

/-- **`Lemma DD 1` (even 1D case)**: every even real test function `φ : 𝓓(ℝ, ℝ)` can be written as
`φ = c₁ • ψ₁ - c₂ • ψ₂` with `c₁, c₂ > 0` and `ψ₁, ψ₂` even positive normalized test
functions. -/
theorem exists_eq_sub_even_posNormalizedTest (φ : 𝓓((⊤ : Opens ℝ), ℝ))
    (heven : ∀ x : ℝ, φ (-x) = φ x) :
    ∃ (c₁ c₂ : ℝ) (ψ₁ ψ₂ : 𝓓((⊤ : Opens ℝ), ℝ)),
      0 < c₁ ∧ 0 < c₂ ∧ IsPosNormalizedTest ψ₁ ∧ IsPosNormalizedTest ψ₂ ∧
        (∀ x : ℝ, ψ₁ (-x) = ψ₁ x) ∧ (∀ x : ℝ, ψ₂ (-x) = ψ₂ x) ∧
        φ = c₁ • ψ₁ - c₂ • ψ₂ := by
  obtain ⟨c₁', c₂', ψ₁', ψ₂', hc₁', hc₂', hψ₁', hψ₂', hφ_eq⟩ :=
    exists_eq_sub_posNormalizedTest φ
  rw [isPosNormalizedTest_iff] at hψ₁' hψ₂'
  let ζ₀ : 𝓓((⊤ : Opens ℝ), ℝ) := c₁' • ψ₁'
  have hζ₀_nonneg : ∀ x : ℝ, 0 ≤ ζ₀ x := fun x ↦ mul_nonneg hc₁'.le (hψ₁'.1 x)
  have hζ₀_ge : ∀ x : ℝ, φ x ≤ ζ₀ x := fun x ↦ by
    have h := congrFun (congrArg DFunLike.coe hφ_eq) x
    change φ x = c₁' * ψ₁' x - c₂' * ψ₂' x at h
    have h2 : 0 ≤ c₂' * ψ₂' x := mul_nonneg hc₂'.le (hψ₂'.1 x)
    change φ x ≤ c₁' * ψ₁' x
    linarith
  have hζ₀_eq_int : ∫ x : ℝ, ζ₀ x = c₁' := by
    simp_rw [ζ₀, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, hψ₁'.2, mul_one]
  let ζ₁ : 𝓓((⊤ : Opens ℝ), ℝ) :=
    ⟨fun x : ℝ ↦ (2⁻¹ : ℝ) * (ζ₀ x + ζ₀ (-x)),
      contDiff_const.mul (ζ₀.contDiff.add (ζ₀.contDiff.comp contDiff_neg)),
      (ζ₀.hasCompactSupport.add (ζ₀.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ))).mul_left,
      fun _ _ ↦ trivial⟩
  let ζ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := ζ₁ - φ
  have hζ₁_even : ∀ x : ℝ, ζ₁ (-x) = ζ₁ x := fun x ↦ by
    change (2⁻¹ : ℝ) * (ζ₀ (-x) + ζ₀ (- -x)) = (2⁻¹ : ℝ) * (ζ₀ x + ζ₀ (-x))
    rw [neg_neg, add_comm]
  have hζ₂_even : ∀ x : ℝ, ζ₂ (-x) = ζ₂ x := fun x ↦ by
    change ζ₁ (-x) - φ (-x) = ζ₁ x - φ x
    rw [hζ₁_even, heven]
  have hζ₁_nonneg : ∀ x : ℝ, 0 ≤ ζ₁ x := fun x ↦ by
    change 0 ≤ (2⁻¹ : ℝ) * (ζ₀ x + ζ₀ (-x))
    exact mul_nonneg (by positivity) (add_nonneg (hζ₀_nonneg x) (hζ₀_nonneg (-x)))
  have hζ₂_nonneg : ∀ x : ℝ, 0 ≤ ζ₂ x := fun x ↦ by
    change 0 ≤ (2⁻¹ : ℝ) * (ζ₀ x + ζ₀ (-x)) - φ x
    have h1 := hζ₀_ge x
    have h2 := heven x ▸ hζ₀_ge (-x)
    linarith
  have hint1_eq : ∫ x : ℝ, ζ₁ x = ∫ x : ℝ, ζ₀ x := by
    have hinta : Integrable (fun x : ℝ ↦ ζ₀ x) volume :=
      ζ₀.continuous.integrable_of_hasCompactSupport ζ₀.hasCompactSupport
    have hintb : Integrable (fun x : ℝ ↦ ζ₀ (-x)) volume :=
      (ζ₀.continuous.comp continuous_neg).integrable_of_hasCompactSupport
        (ζ₀.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ))
    change ∫ x : ℝ, (2⁻¹ : ℝ) * (ζ₀ x + ζ₀ (-x)) = ∫ x : ℝ, ζ₀ x
    rw [integral_const_mul, integral_add hinta hintb, integral_neg_eq_self]
    ring
  have hζ₁_int : 0 < ∫ x : ℝ, ζ₁ x := by linarith
  have hφ_eq_int : ∫ x : ℝ, φ x = c₁' - c₂' := by
    have h := congrArg (fun g : 𝓓((⊤ : Opens ℝ), ℝ) ↦ ∫ x : ℝ, g x) hφ_eq
    have hinta : Integrable (fun x : ℝ ↦ (c₁' • ψ₁') x) volume :=
      (c₁' • ψ₁').continuous.integrable_of_hasCompactSupport (c₁' • ψ₁').hasCompactSupport
    have hintb : Integrable (fun x : ℝ ↦ (c₂' • ψ₂') x) volume :=
      (c₂' • ψ₂').continuous.integrable_of_hasCompactSupport (c₂' • ψ₂').hasCompactSupport
    change ∫ x : ℝ, φ x = ∫ x : ℝ, ((c₁' • ψ₁') x - (c₂' • ψ₂') x) at h
    rw [h, integral_sub hinta hintb]
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, integral_const_mul, hψ₁'.2, hψ₂'.2, mul_one, mul_one]
  have hζ₂_int : 0 < ∫ x : ℝ, ζ₂ x := by
    have hint1 : Integrable (fun x : ℝ ↦ ζ₁ x) volume :=
      ζ₁.continuous.integrable_of_hasCompactSupport ζ₁.hasCompactSupport
    have hintφ : Integrable (fun x : ℝ ↦ φ x) volume :=
      φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    have hsub_int : ∫ x : ℝ, ζ₂ x = (∫ x : ℝ, ζ₁ x) - ∫ x : ℝ, φ x :=
      integral_sub hint1 hintφ
    linarith
  set c₁ : ℝ := ∫ x : ℝ, ζ₁ x
  set c₂ : ℝ := ∫ x : ℝ, ζ₂ x
  refine ⟨c₁, c₂, c₁⁻¹ • ζ₁, c₂⁻¹ • ζ₂, hζ₁_int, hζ₂_int, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isPosNormalizedTest_iff]
    refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hζ₁_int.le) (hζ₁_nonneg x), ?_⟩
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, inv_mul_cancel₀ hζ₁_int.ne']
  · rw [isPosNormalizedTest_iff]
    refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hζ₂_int.le) (hζ₂_nonneg x), ?_⟩
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, inv_mul_cancel₀ hζ₂_int.ne']
  · intro x; simp [hζ₁_even x]
  · intro x; simp [hζ₂_even x]
  · rw [smul_smul, mul_inv_cancel₀ hζ₁_int.ne', one_smul,
      smul_smul, mul_inv_cancel₀ hζ₂_int.ne', one_smul]
    simp [ζ₂]

/-- **Quantitative `L¹`-tight `Lemma DD 1` on open subsets**: on any nonempty open `U ⊆ E`, for
every `φ : 𝓓(U, ℝ)` and `δ > 0`, one can decompose `φ = c₁ • ψ₁ - c₂ • ψ₂` with `c₁, c₂ > 0`,
`IsPosNormalizedTest ψᵢ`, and `c₁ + c₂ ≤ (∫ x : E, |φ x|) + δ`. -/
theorem exists_eq_sub_posNormalizedTest_add_le {U : Opens E}
    (hU : (U : Set E).Nonempty) (φ : 𝓓(U, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (c₁ c₂ : ℝ) (ψ₁ ψ₂ : 𝓓(U, ℝ)),
      0 < c₁ ∧ 0 < c₂ ∧ IsPosNormalizedTest ψ₁ ∧ IsPosNormalizedTest ψ₂ ∧
        φ = c₁ • ψ₁ - c₂ • ψ₂ ∧ c₁ + c₂ ≤ (∫ x : E, |φ x|) + δ := by
  let g : E → ℝ := fun x ↦ max (φ x) 0
  have hg_cont : Continuous g := φ.continuous.max continuous_const
  have hg_supp : tsupport g ⊆ tsupport (φ : E → ℝ) := by
    refine closure_mono fun x hx ↦ ?_
    simp only [Function.mem_support, ne_eq, g] at hx ⊢
    intro h0
    simp [h0] at hx
  obtain ⟨r₀, hr₀, hr₀U⟩ :=
    φ.hasCompactSupport.isCompact.exists_cthickening_subset_open (Opens.isOpen U) φ.tsupport_subset
  let W : Set E := Metric.cthickening r₀ (tsupport (φ : E → ℝ))
  have hW_cpt : IsCompact W := φ.hasCompactSupport.isCompact.cthickening
  obtain ⟨x₀, hx₀⟩ := hU
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp (Opens.isOpen U) x₀ hx₀
  let W' : Set E := W ∪ Metric.closedBall x₀ (r₁ / 2)
  have hW'_cpt : IsCompact W' := hW_cpt.union (isCompact_closedBall x₀ (r₁ / 2))
  have hW'U : W' ⊆ (U : Set E) :=
    union_subset hr₀U ((Metric.closedBall_subset_ball (half_lt_self hr₁)).trans hr₁U)
  obtain ⟨χ, hχ01, hχ1, _⟩ :=
    TestFunction.exists_cutoff_tsupport_subset hW'_cpt (Opens.isOpen U) hW'U Subset.rfl
  have hχW' : ∀ x ∈ W', χ x = 1 := hχ1.self_of_nhdsSet
  let Vχ : ℝ := volume.real (tsupport (χ : E → ℝ)) + 1
  have hVχ_pos : 0 < Vχ := by positivity
  set η : ℝ := δ / (6 * Vχ)
  have hη_pos : 0 < η := div_pos hδ (by positivity)
  obtain ⟨u, huW, hu_dist⟩ :=
    hg_cont.exists_testFunction_dist_le φ.hasCompactSupport.isCompact hg_supp hr₀ hr₀U hη_pos
  let ζ₁ : 𝓓(U, ℝ) := u + (2 * η) • χ
  let ζ₂ : 𝓓(U, ℝ) := ζ₁ - φ
  have hζ₁_nonneg : ∀ x : E, 0 ≤ ζ₁ x := fun x ↦ by
    change 0 ≤ u x + 2 * η * χ x
    by_cases hx : x ∈ W
    · have hxW' : x ∈ W' := Or.inl hx
      have hd : |u x - g x| ≤ η := Real.dist_eq (u x) (g x) ▸ hu_dist x
      have hg_nonneg : 0 ≤ g x := le_max_right _ _
      rw [hχW' x hxW', mul_one]
      linarith [neg_abs_le (u x - g x)]
    · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (huW hm)
      rw [hu0, zero_add]
      exact mul_nonneg (by positivity) (hχ01 x).1
  have hζ₂_nonneg : ∀ x : E, 0 ≤ ζ₂ x := fun x ↦ by
    change 0 ≤ u x + 2 * η * χ x - φ x
    by_cases hx : x ∈ W
    · have hxW' : x ∈ W' := Or.inl hx
      have hd : |u x - g x| ≤ η := Real.dist_eq (u x) (g x) ▸ hu_dist x
      have hg_ge : φ x ≤ g x := le_max_left _ _
      rw [hχW' x hxW', mul_one]
      linarith [neg_abs_le (u x - g x)]
    · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (huW hm)
      have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (Metric.self_subset_cthickening (δ := _) (E := tsupport (φ : E → ℝ)) hm)
      rw [hu0, hφ0, zero_add, sub_zero]
      exact mul_nonneg (by positivity) (hχ01 x).1
  have hx₀W' : x₀ ∈ W' := Or.inr (Metric.mem_closedBall_self (by positivity))
  have hζ₁_x₀ : 0 < ζ₁ x₀ := by
    change 0 < u x₀ + 2 * η * χ x₀
    have hd : |u x₀ - g x₀| ≤ η := Real.dist_eq (u x₀) (g x₀) ▸ hu_dist x₀
    have hg_nonneg : 0 ≤ g x₀ := le_max_right _ _
    rw [hχW' x₀ hx₀W', mul_one]
    linarith [neg_abs_le (u x₀ - g x₀)]
  have hζ₂_x₀ : 0 < ζ₂ x₀ := by
    change 0 < u x₀ + 2 * η * χ x₀ - φ x₀
    have hd : |u x₀ - g x₀| ≤ η := Real.dist_eq (u x₀) (g x₀) ▸ hu_dist x₀
    have hg_ge : φ x₀ ≤ g x₀ := le_max_left _ _
    rw [hχW' x₀ hx₀W', mul_one]
    linarith [neg_abs_le (u x₀ - g x₀)]
  set c₁ : ℝ := ∫ x : E, ζ₁ x
  set c₂ : ℝ := ∫ x : E, ζ₂ x
  have hc₁ : 0 < c₁ := integral_pos_of_nonneg_of_pos ζ₁ hζ₁_nonneg hζ₁_x₀
  have hc₂ : 0 < c₂ := integral_pos_of_nonneg_of_pos ζ₂ hζ₂_nonneg hζ₂_x₀
  have hsum_pt : ∀ x : E, ζ₁ x + ζ₂ x ≤ |φ x| + 6 * η * χ x := fun x ↦ by
    change (u x + 2 * η * χ x) + (u x + 2 * η * χ x - φ x) ≤ |φ x| + 6 * η * χ x
    have habs_eq : 2 * g x - φ x = |φ x| := by
      rcases le_total 0 (φ x) with hφp | hφn
      · simp [g, max_eq_left hφp, abs_of_nonneg hφp]; ring
      · simp [g, max_eq_right hφn, abs_of_nonpos hφn]
    have hug : u x - g x ≤ η * χ x := by
      by_cases hx : x ∈ W
      · have hd : |u x - g x| ≤ η := Real.dist_eq (u x) (g x) ▸ hu_dist x
        rw [hχW' x (Or.inl hx), mul_one]
        exact (le_abs_self _).trans hd
      · have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (huW hm)
        have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hx (Metric.self_subset_cthickening (δ := _) (E := tsupport (φ : E → ℝ)) (hg_supp hm))
        rw [hu0, hg0, sub_self]
        exact mul_nonneg hη_pos.le (hχ01 x).1
    linarith
  have hint_ζ₁ : Integrable (fun x : E ↦ ζ₁ x) volume :=
    ζ₁.continuous.integrable_of_hasCompactSupport ζ₁.hasCompactSupport
  have hint_ζ₂ : Integrable (fun x : E ↦ ζ₂ x) volume :=
    ζ₂.continuous.integrable_of_hasCompactSupport ζ₂.hasCompactSupport
  have hint_abs : Integrable (fun x : E ↦ |φ x|) volume :=
    φ.continuous.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.abs
  have hint_χ : Integrable (fun x : E ↦ χ x) volume :=
    χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hχ_int_le : ∫ x : E, χ x ≤ Vχ := by
    have hpt : ∀ x : E, χ x ≤ (tsupport (χ : E → ℝ)).indicator (fun _ : E ↦ (1 : ℝ)) x :=
      fun x ↦ by
        by_cases hx : x ∈ tsupport (χ : E → ℝ)
        · rw [indicator_of_mem hx]
          exact (hχ01 x).2
        · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]
    have hint_ind : Integrable ((tsupport (χ : E → ℝ)).indicator (fun _ : E ↦ (1 : ℝ))) volume :=
      (integrableOn_const (hs := χ.hasCompactSupport.isCompact.measure_ne_top)).integrable_indicator
        (isClosed_tsupport _).measurableSet
    calc ∫ x : E, χ x ≤
          ∫ x : E, (tsupport (χ : E → ℝ)).indicator (fun _ : E ↦ (1 : ℝ)) x :=
          integral_mono hint_χ hint_ind hpt
      _ = volume.real (tsupport (χ : E → ℝ)) := by
          rw [integral_indicator_const (1 : ℝ) (isClosed_tsupport _).measurableSet,
            smul_eq_mul, mul_one]
      _ ≤ Vχ := le_add_of_nonneg_right zero_le_one
  have hc_sum : c₁ + c₂ ≤ (∫ x : E, |φ x|) + δ := by
    calc c₁ + c₂ = ∫ x : E, (ζ₁ x + ζ₂ x) := (integral_add hint_ζ₁ hint_ζ₂).symm
      _ ≤ ∫ x : E, (|φ x| + 6 * η * χ x) :=
          integral_mono (hint_ζ₁.add hint_ζ₂) (hint_abs.add (hint_χ.const_mul _)) hsum_pt
      _ = (∫ x : E, |φ x|) + 6 * η * ∫ x : E, χ x := by
          rw [integral_add hint_abs (hint_χ.const_mul _), integral_const_mul]
      _ ≤ (∫ x : E, |φ x|) + 6 * η * Vχ := by gcongr
      _ = (∫ x : E, |φ x|) + δ := by
          have hmul : 6 * η * Vχ = δ := by
            dsimp only [η]
            field_simp [hVχ_pos.ne']
          rw [hmul]
  refine ⟨c₁, c₂, c₁⁻¹ • ζ₁, c₂⁻¹ • ζ₂, hc₁, hc₂, ?_, ?_, ?_, hc_sum⟩
  · rw [isPosNormalizedTest_iff]
    refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hc₁.le) (hζ₁_nonneg x), ?_⟩
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, inv_mul_cancel₀ hc₁.ne']
  · rw [isPosNormalizedTest_iff]
    refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hc₂.le) (hζ₂_nonneg x), ?_⟩
    simp_rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, inv_mul_cancel₀ hc₂.ne']
  · rw [smul_smul, mul_inv_cancel₀ hc₁.ne', one_smul,
      smul_smul, mul_inv_cancel₀ hc₂.ne', one_smul]
    simp [ζ₂]

private def liftToTest {U : Opens E} {μU : Measure U}
    (T : 𝓓(U, ℝ) →L[ℝ] Lp ℝ 1 μU) (y : LinearMap.range T.toLinearMap) : 𝓓(U, ℝ) :=
  Classical.choose y.2

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma liftToTest_spec {U : Opens E} {μU : Measure U}
    (T : 𝓓(U, ℝ) →L[ℝ] Lp ℝ 1 μU) (y : LinearMap.range T.toLinearMap) :
    T (liftToTest T y) = y.1 :=
  Classical.choose_spec y.2

omit [MeasurableSpace E] [BorelSpace E] in
private lemma isSigmaCompact_opens (U : Opens E) : IsSigmaCompact (U : Set E) := by
  have heq : (U : Set E) =
      ⋃ n : ℕ, Metric.closedBall (0 : E) (n + 1) \
        Metric.thickening (1 / ((n : ℝ) + 1)) (U : Set E)ᶜ := by
    ext x
    simp only [mem_iUnion, Set.mem_sdiff]
    constructor
    · intro hxU
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp (Opens.isOpen U) x hxU
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖x‖
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt (1 / r)
      refine ⟨max n₁ n₂, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        have h2 : (n₁ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left n₁ n₂)
        linarith [hn₁]
      · rw [Metric.mem_thickening_iff]
        push Not
        intro y hy
        have hxy : r ≤ dist x y := by
          by_contra hlt
          push Not at hlt
          exact hy (hrU (Metric.mem_ball.mpr (dist_comm x y ▸ hlt)))
        have h1 : 1 / r < (n₂ : ℝ) := hn₂
        have h2 : (n₂ : ℝ) ≤ ((max n₁ n₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right n₁ n₂)
        have hlt1 : 1 / (((max n₁ n₂ : ℕ) : ℝ) + 1) < r := by
          rw [div_lt_iff₀ (by positivity)]
          have h1' : 1 < r * (n₂ : ℝ) := by
            linarith [(div_lt_iff₀ hr).mp h1, (by ring : (n₂ : ℝ) * r = r * (n₂ : ℝ))]
          nlinarith
        linarith
    · rintro ⟨n, _, hnot⟩
      by_contra hxU
      exact hnot (Metric.self_subset_thickening
        (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) (U : Set E)ᶜ hxU)
  rw [heq]
  refine isSigmaCompact_iUnion_of_isCompact _ fun n ↦
    (isCompact_closedBall (0 : E) (n + 1)).diff Metric.isOpen_thickening

/-- **`Lemma SL 1` (`(SLe 1)`, `(SLe 3)`)**: a distribution `sf ∈ 𝓓'(E, ℝ)` is represented on an
open set `U ⊆ E` by a function `f ∈ L^∞(U)` if and only if `|⟨sf, φ⟩|` is uniformly bounded over
all positive normalized test functions `φ ∈ 𝓓(U, ℝ)`. -/
theorem exists_memLp_top_iff_bdd_posNormalizedTest (sf : 𝓓'((⊤ : Opens E), ℝ)) (U : Opens E) :
    (∃ f : E → ℝ, MemLp f ∞ (volume.restrict (U : Set E)) ∧
      ∀ ψ : 𝓓(U, ℝ), Distribution.restrictCLM sf ψ = ∫ x in (U : Set E), f x * ψ x) ↔
    ∃ M : ℝ, 0 < M ∧
      ∀ φ : 𝓓(U, ℝ), IsPosNormalizedTest φ → |Distribution.restrictCLM sf φ| ≤ M := by
  constructor
  · rintro ⟨f, hf, hsf⟩
    refine ⟨(eLpNorm f ∞ (volume.restrict (U : Set E))).toReal + 1, by positivity, fun φ hφ ↦ ?_⟩
    exact (norm_restrictCLM_le_of_memLp_top hf hsf hφ).trans (le_add_of_nonneg_right zero_le_one)
  · rintro ⟨M, hM, hbdd⟩
    rcases (U : Set E).eq_empty_or_nonempty with hU_emp | hU_ne
    · refine ⟨0, MemLp.zero, fun ψ ↦ ?_⟩
      have hψ0 : ψ = 0 := by
        ext x
        have hx : x ∉ tsupport (ψ : E → ℝ) := fun hm ↦ by
          have hxU := ψ.tsupport_subset hm
          rw [hU_emp] at hxU
          exact hxU
        simp [image_eq_zero_of_notMem_tsupport hx]
      simp [hψ0, hU_emp]
    · have : IsFiniteMeasureOnCompacts (volume.comap ((↑) : U → E)) :=
        isFiniteMeasureOnCompacts_comap_val U
      have hμU_sf : SigmaFinite (volume.comap ((↑) : U → E)) :=
        IsSigmaCompact.sigmaFinite_comap (isSigmaCompact_opens U)
      have hL1_bound : ∀ ψ : 𝓓(U, ℝ),
          ‖Distribution.restrictCLM sf ψ‖ ≤
            ‖TestFunction.toLp 1 (volume.comap ((↑) : U → E)) ψ‖ * M := by
        intro ψ
        rw [norm_toLp_one_test, Real.norm_eq_abs, mul_comm]
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        obtain ⟨c₁, c₂, ψ₁, ψ₂, hc₁, hc₂, hψ₁, hψ₂, hψ_eq, hc_sum⟩ :=
          exists_eq_sub_posNormalizedTest_add_le hU_ne ψ (div_pos hδ hM)
        have hlin : Distribution.restrictCLM sf ψ =
            c₁ * Distribution.restrictCLM sf ψ₁ - c₂ * Distribution.restrictCLM sf ψ₂ := by
          rw [hψ_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc |Distribution.restrictCLM sf ψ|
            ≤ |c₁ * Distribution.restrictCLM sf ψ₁| + |c₂ * Distribution.restrictCLM sf ψ₂| := by
              rw [hlin]; exact abs_sub _ _
          _ = c₁ * |Distribution.restrictCLM sf ψ₁| + c₂ * |Distribution.restrictCLM sf ψ₂| := by
              rw [abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hc₂]
          _ ≤ c₁ * M + c₂ * M :=
              add_le_add (mul_le_mul_of_nonneg_left (hbdd ψ₁ hψ₁) hc₁.le)
                (mul_le_mul_of_nonneg_left (hbdd ψ₂ hψ₂) hc₂.le)
          _ = M * (c₁ + c₂) := by ring
          _ ≤ M * ((∫ x : E, |ψ x|) + δ / M) := mul_le_mul_of_nonneg_left hc_sum hM.le
          _ = M * (∫ x : E, |ψ x|) + δ := by
              rw [mul_add, mul_div_cancel₀ _ hM.ne']
      let μU : Measure U := volume.comap ((↑) : U → E)
      let T : 𝓓(U, ℝ) →L[ℝ] Lp ℝ 1 μU := TestFunction.toLp 1 μU
      let S : Submodule ℝ (Lp ℝ 1 μU) := LinearMap.range T.toLinearMap
      have hwell : ∀ {ψ₁ ψ₂ : 𝓓(U, ℝ)}, T ψ₁ = T ψ₂ →
          Distribution.restrictCLM sf ψ₁ = Distribution.restrictCLM sf ψ₂ := by
        intro ψ₁ ψ₂ hT
        have h0 : T (ψ₁ - ψ₂) = 0 := by rw [map_sub, hT, sub_self]
        have hn : ‖Distribution.restrictCLM sf (ψ₁ - ψ₂)‖ ≤ 0 := by
          have hb := hL1_bound (ψ₁ - ψ₂)
          change ‖Distribution.restrictCLM sf (ψ₁ - ψ₂)‖ ≤ ‖T (ψ₁ - ψ₂)‖ * M at hb
          rw [h0, norm_zero, zero_mul] at hb
          exact hb
        exact sub_eq_zero.mp
          (norm_le_zero_iff.mp (map_sub (Distribution.restrictCLM sf) ψ₁ ψ₂ ▸ hn))
      let L₀ : S →ₗ[ℝ] ℝ :=
        { toFun := fun y ↦ Distribution.restrictCLM sf (liftToTest T y)
          map_add' := fun y₁ y₂ ↦ by
            rw [← map_add (Distribution.restrictCLM sf)]
            refine hwell ?_
            rw [map_add, liftToTest_spec, liftToTest_spec, liftToTest_spec]
            rfl
          map_smul' := fun c y ↦ by
            rw [RingHom.id_apply, ← map_smul (Distribution.restrictCLM sf)]
            refine hwell ?_
            rw [map_smul, liftToTest_spec, liftToTest_spec]
            rfl }
      let L₀c : S →L[ℝ] ℝ := L₀.mkContinuous M fun y ↦ by
        have hy : T (liftToTest T y) = y.1 := liftToTest_spec T y
        have hb := hL1_bound (liftToTest T y)
        change ‖Distribution.restrictCLM sf (liftToTest T y)‖ ≤ ‖T (liftToTest T y)‖ * M at hb
        rw [hy, mul_comm] at hb
        exact hb
      obtain ⟨Φ, hΦ_ext, _⟩ := exists_extension_norm_eq S L₀c
      have hΦ_T : ∀ ψ : 𝓓(U, ℝ), Φ (T ψ) = Distribution.restrictCLM sf ψ := fun ψ ↦ by
        have hmem : T ψ ∈ S := ⟨ψ, rfl⟩
        calc Φ (T ψ) = L₀c ⟨T ψ, hmem⟩ := hΦ_ext ⟨T ψ, hmem⟩
          _ = Distribution.restrictCLM sf (liftToTest T ⟨T ψ, hmem⟩) := rfl
          _ = Distribution.restrictCLM sf ψ := hwell (liftToTest_spec T ⟨T ψ, hmem⟩)
      let g : Lp ℝ ∞ μU := (MeasureTheory.Lp.dualOneEquivSigmaFinite ℝ μU).symm Φ
      let f : E → ℝ := Function.extend ((↑) : U → E) (g : U → ℝ) 0
      refine ⟨f, ?_, ?_⟩
      · have hg_mem : MemLp (fun x : U ↦ f x) ∞ μU :=
          (Lp.memLp g).ae_eq (Eventually.of_forall fun x ↦ by simp [f])
        exact (memLp_restrict_iff_comap_subtypeVal (Opens.isOpen U).measurableSet).mpr hg_mem
      · intro ψ
        have hfg : ∀ x : U, f x * ψ x = (g : U → ℝ) x * ψ x := fun x ↦ by simp [f]
        have hae_lp : ∀ᵐ x ∂μU, (g : U → ℝ) x * ψ x = (g : U → ℝ) x * (T ψ : U → ℝ) x := by
          filter_upwards [TestFunction.coeFn_toLp (p := 1) (μ := μU) ψ] with x hx
          rw [hx]
        calc Distribution.restrictCLM sf ψ = Φ (T ψ) := (hΦ_T ψ).symm
          _ = ∫ x : U, (g : U → ℝ) x * (T ψ : U → ℝ) x ∂μU :=
              (MeasureTheory.Lp.integral_dualOneEquivSigmaFinite_symm_mul Φ (T ψ)).symm
          _ = ∫ x : U, (g : U → ℝ) x * ψ x ∂μU := (integral_congr_ae hae_lp).symm
          _ = ∫ x : U, f x * ψ x ∂μU := by simp_rw [hfg]
          _ = ∫ x in (U : Set E), f x * ψ x :=
              integral_comap_opens (fun x : E ↦ f x * ψ x)

/-- **`Lemma SL 2` (`(SLe 4)`)**: if `U ⊆ E` is nonempty open and `f ∈ L^∞(U)` represents
`sf ∈ 𝓓'(E, ℝ)` on `U`, then `‖f‖_{L^∞(U)}` equals the supremum of `|⟨sf, φ⟩|` over all
positive normalized test functions `φ ∈ 𝓓(U, ℝ)`. -/
theorem eLpNorm_top_eq_sSup_posNormalizedTest {sf : 𝓓'((⊤ : Opens E), ℝ)} {U : Opens E}
    (hU : (U : Set E).Nonempty) {f : E → ℝ}
    (hf : MemLp f ∞ (volume.restrict (U : Set E)))
    (hsf : ∀ ψ : 𝓓(U, ℝ), Distribution.restrictCLM sf ψ = ∫ x in (U : Set E), f x * ψ x) :
    (eLpNorm f ∞ (volume.restrict (U : Set E))).toReal =
      sSup {r : ℝ | ∃ φ : 𝓓(U, ℝ),
        IsPosNormalizedTest φ ∧ r = |Distribution.restrictCLM sf φ|} := by
  let S : Set ℝ :=
    {r : ℝ | ∃ φ : 𝓓(U, ℝ), IsPosNormalizedTest φ ∧ r = |Distribution.restrictCLM sf φ|}
  have hS_ne : S.Nonempty := by
    obtain ⟨φ₀, _, hφ₀_nn, hφ₀_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (μ := volume) (Opens.isOpen U) hU Subset.rfl
    exact ⟨|Distribution.restrictCLM sf φ₀|, φ₀,
      (isPosNormalizedTest_iff φ₀).mpr ⟨hφ₀_nn, hφ₀_int⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(eLpNorm f ∞ (volume.restrict (U : Set E))).toReal, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact norm_restrictCLM_le_of_memLp_top hf hsf hφ
  refine le_antisymm ?_
    (csSup_le hS_ne fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ norm_restrictCLM_le_of_memLp_top hf hsf hφ)
  set K : ℝ := sSup S
  have hK_nonneg : 0 ≤ K := by
    obtain ⟨_, φ₀, hφ₀, rfl⟩ := hS_ne
    exact (abs_nonneg _).trans (le_csSup hS_bdd ⟨φ₀, hφ₀, rfl⟩)
  have hL1_K : ∀ ψ : 𝓓(U, ℝ), |∫ x in (U : Set E), f x * ψ x| ≤ K * ∫ x : E, |ψ x| := by
    intro ψ
    rw [← hsf ψ]
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases eq_or_ne K 0 with hK0 | hK0
    · obtain ⟨c₁, c₂, ψ₁, ψ₂, _, _, hψ₁, hψ₂, hψ_eq⟩ :=
        exists_eq_sub_posNormalizedTest_of_nonempty hU ψ
      have hb₁ : |Distribution.restrictCLM sf ψ₁| ≤ 0 := hK0 ▸ le_csSup hS_bdd ⟨ψ₁, hψ₁, rfl⟩
      have hb₂ : |Distribution.restrictCLM sf ψ₂| ≤ 0 := hK0 ▸ le_csSup hS_bdd ⟨ψ₂, hψ₂, rfl⟩
      have h0 : Distribution.restrictCLM sf ψ = 0 := by
        rw [hψ_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          abs_nonpos_iff.mp hb₁, abs_nonpos_iff.mp hb₂]
        ring
      simp [hK0, h0, hδ.le]
    · have hKpos : 0 < K := lt_of_le_of_ne hK_nonneg (Ne.symm hK0)
      obtain ⟨c₁, c₂, ψ₁, ψ₂, hc₁, hc₂, hψ₁, hψ₂, hψ_eq, hc_sum⟩ :=
        exists_eq_sub_posNormalizedTest_add_le hU ψ (div_pos hδ hKpos)
      have hb₁ : |Distribution.restrictCLM sf ψ₁| ≤ K := le_csSup hS_bdd ⟨ψ₁, hψ₁, rfl⟩
      have hb₂ : |Distribution.restrictCLM sf ψ₂| ≤ K := le_csSup hS_bdd ⟨ψ₂, hψ₂, rfl⟩
      have hlin : Distribution.restrictCLM sf ψ =
          c₁ * Distribution.restrictCLM sf ψ₁ - c₂ * Distribution.restrictCLM sf ψ₂ := by
        rw [hψ_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc |Distribution.restrictCLM sf ψ|
          ≤ |c₁ * Distribution.restrictCLM sf ψ₁| + |c₂ * Distribution.restrictCLM sf ψ₂| := by
            rw [hlin]; exact abs_sub _ _
        _ = c₁ * |Distribution.restrictCLM sf ψ₁| + c₂ * |Distribution.restrictCLM sf ψ₂| := by
            rw [abs_mul, abs_mul, abs_of_pos hc₁, abs_of_pos hc₂]
        _ ≤ c₁ * K + c₂ * K :=
            add_le_add (mul_le_mul_of_nonneg_left hb₁ hc₁.le)
              (mul_le_mul_of_nonneg_left hb₂ hc₂.le)
        _ = K * (c₁ + c₂) := by ring
        _ ≤ K * ((∫ x : E, |ψ x|) + δ / K) := mul_le_mul_of_nonneg_left hc_sum hKpos.le
        _ = K * (∫ x : E, |ψ x|) + δ := by rw [mul_add, mul_div_cancel₀ _ hKpos.ne']
  have : IsFiniteMeasureOnCompacts (volume.comap ((↑) : U → E)) :=
    isFiniteMeasureOnCompacts_comap_val U
  have : LocallyCompactSpace U := IsOpen.locallyCompactSpace (Opens.isOpen U)
  have : IsLocallyFiniteMeasure (volume.comap ((↑) : U → E)) := inferInstance
  let μU : Measure U := volume.comap ((↑) : U → E)
  have hemb : MeasurableEmbedding ((↑) : U → E) :=
    MeasurableEmbedding.subtype_coe (Opens.isOpen U).measurableSet
  have hloc : LocallyIntegrable (fun x : U ↦ f x) μU := by
    have hf_U : MemLp (fun x : U ↦ f x) ∞ μU :=
      (memLp_restrict_iff_comap_subtypeVal (Opens.isOpen U).measurableSet).mp hf
    exact hf_U.locallyIntegrable le_top
  have hae_K : ∀ᵐ x : U ∂μU, ‖f x‖ₑ ≤ ENNReal.ofReal K := by
    refine TauCeti.ae_enorm_le_of_forall_enorm_integral_inner_le
      (k := fun _ : U ↦ ENNReal.ofReal K) hloc measurable_const
      (fun C hC ↦ by
        rw [lintegral_const, Measure.restrict_apply_univ (μ := μU)]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC.measure_ne_top)
      fun W hWU φ hφW hφ1 ↦ ?_
    let preW : Set U := ((↑) : U → E) ⁻¹' (W : Set E)
    have hint_eq : ∫ x : U, inner ℝ (φ x) (f x) ∂μU = ∫ x in (U : Set E), f x * φ x := by
      simp_rw [RCLike.inner_apply, conj_trivial]
      exact integral_comap_opens (fun x : E ↦ f x * φ x)
    have hlint_φ : ∫⁻ x : E, ‖φ x‖ₑ ≤ μU preW := by
      have hpt : ∀ x : E, ‖φ x‖ₑ ≤ (W : Set E).indicator 1 x := fun x ↦ by
        by_cases hx : x ∈ (W : Set E)
        · rw [indicator_of_mem hx, Pi.one_apply, Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_le_one]
          exact hφ1 x
        · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hφW hm)
          simp [hφ0]
      calc ∫⁻ x : E, ‖φ x‖ₑ ≤ ∫⁻ x : E, (W : Set E).indicator 1 x := lintegral_mono hpt
        _ = volume (W : Set E) := lintegral_indicator_one (Opens.isOpen W).measurableSet
        _ = μU preW := by
            rw [hemb.comap_apply (μ := volume) preW, Set.image_preimage_eq_inter_range,
              Subtype.range_coe, inter_eq_left.mpr hWU]
    have hint_abs_eq : ENNReal.ofReal (∫ x : E, |φ x|) = ∫⁻ x : E, ‖φ x‖ₑ := by
      simp_rw [Real.eNorm_eq_ofReal_abs]
      exact ofReal_integral_eq_lintegral_ofReal
        (φ.continuous.abs.integrable_of_hasCompactSupport φ.hasCompactSupport.abs)
        (Eventually.of_forall fun _ ↦ abs_nonneg _)
    calc ‖∫ x : U, inner ℝ (φ x) (f x) ∂μU‖ₑ
        = ENNReal.ofReal |∫ x in (U : Set E), f x * φ x| := by
          rw [hint_eq, Real.eNorm_eq_ofReal_abs]
      _ ≤ ENNReal.ofReal (K * ∫ x : E, |φ x|) := ENNReal.ofReal_le_ofReal (hL1_K φ)
      _ = ENNReal.ofReal K * ENNReal.ofReal (∫ x : E, |φ x|) :=
          ENNReal.ofReal_mul hK_nonneg
      _ = ENNReal.ofReal K * ∫⁻ x : E, ‖φ x‖ₑ := by rw [hint_abs_eq]
      _ ≤ ENNReal.ofReal K * μU preW := by gcongr
      _ = ∫⁻ _ in preW, ENNReal.ofReal K ∂μU := by
          rw [lintegral_const, Measure.restrict_apply_univ (μ := μU)]
  have hnorm_le : eLpNorm f ∞ (volume.restrict (U : Set E)) ≤ ENNReal.ofReal K := by
    rw [← eLpNorm_comp_subtypeVal (Opens.isOpen U).measurableSet, eLpNorm_exponent_top]
    · exact eLpNormEssSup_le_of_ae_eNorm_bound hae_K
    · exact ((memLp_restrict_iff_comap_subtypeVal
        (Opens.isOpen U).measurableSet).mp hf).aestronglyMeasurable
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm_le).trans_eq
    (ENNReal.toReal_ofReal hK_nonneg)

/-- **`Lemma SL 2` (`(SLe 2)`)**: if `U ⊆ E` is nonempty open and `f ∈ L^∞(U)` represents
`sf ∈ 𝓓'(E, ℝ)` on `U`, then `‖f‖_{L^∞(U)}` equals the infimum of all constants `M` bounding
`|⟨sf, φ⟩|` on positive normalized test functions `φ ∈ 𝓓(U, ℝ)`. -/
theorem eLpNorm_top_eq_sInf_posNormalizedTest {sf : 𝓓'((⊤ : Opens E), ℝ)} {U : Opens E}
    (hU : (U : Set E).Nonempty) {f : E → ℝ}
    (hf : MemLp f ∞ (volume.restrict (U : Set E)))
    (hsf : ∀ ψ : 𝓓(U, ℝ), Distribution.restrictCLM sf ψ = ∫ x in (U : Set E), f x * ψ x) :
    (eLpNorm f ∞ (volume.restrict (U : Set E))).toReal =
      sInf {M : ℝ | ∀ φ : 𝓓(U, ℝ), IsPosNormalizedTest φ →
        |Distribution.restrictCLM sf φ| ≤ M} := by
  rw [eLpNorm_top_eq_sSup_posNormalizedTest hU hf hsf]
  let S : Set ℝ :=
    {r : ℝ | ∃ φ : 𝓓(U, ℝ), IsPosNormalizedTest φ ∧ r = |Distribution.restrictCLM sf φ|}
  let B : Set ℝ :=
    {M : ℝ | ∀ φ : 𝓓(U, ℝ), IsPosNormalizedTest φ → |Distribution.restrictCLM sf φ| ≤ M}
  have hS_ne : S.Nonempty := by
    obtain ⟨φ₀, _, hφ₀_nn, hφ₀_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (μ := volume) (Opens.isOpen U) hU Subset.rfl
    exact ⟨|Distribution.restrictCLM sf φ₀|, φ₀,
      (isPosNormalizedTest_iff φ₀).mpr ⟨hφ₀_nn, hφ₀_int⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨(eLpNorm f ∞ (volume.restrict (U : Set E))).toReal, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    exact norm_restrictCLM_le_of_memLp_top hf hsf hφ
  have hB_bdd : BddBelow B := ⟨0, fun M hM ↦ by
    obtain ⟨_, φ₀, hφ₀, rfl⟩ := hS_ne
    exact (abs_nonneg _).trans (hM φ₀ hφ₀)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨(eLpNorm f ∞ (volume.restrict (U : Set E))).toReal,
      fun φ hφ ↦ norm_restrictCLM_le_of_memLp_top hf hsf hφ⟩ fun M hM ↦ ?_
    exact csSup_le hS_ne fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ hM φ hφ
  · exact csInf_le hB_bdd fun φ hφ ↦ le_csSup hS_bdd ⟨φ, hφ, rfl⟩

private lemma integrableOn_mul_test {U : Opens E} {f : E → ℝ}
    (hf : IntegrableOn f (U : Set E) volume) (φ : 𝓓(U, ℝ)) :
    IntegrableOn (fun x : E ↦ f x * φ x) (U : Set E) volume := by
  let K : Set E := tsupport (φ : E → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport.isCompact
  have hK_sub : K ⊆ (U : Set E) := φ.tsupport_subset
  have hint_K : IntegrableOn (fun x : E ↦ f x * φ x) K volume :=
    (hf.mono_set hK_sub).mul_continuousOn φ.continuous.continuousOn hK_cpt
  have h_eq : (fun x : E ↦ f x * φ x) = K.indicator (fun x : E ↦ f x * φ x) := by
    ext x
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [h_eq]
  unfold IntegrableOn
  rw [integrable_indicator_iff hK_cpt.isClosed.measurableSet]
  unfold IntegrableOn
  rw [Measure.restrict_restrict_of_subset (μ := volume) hK_sub]
  exact hint_K

private lemma ae_nonneg_of_forall_posNormalizedTest_integral_mul_nonneg {U : Opens E}
    {h : E → ℝ} (hh : LocallyIntegrableOn h (U : Set E) volume)
    (H : ∀ φ : 𝓓(U, ℝ), IsPosNormalizedTest φ → 0 ≤ ∫ x in (U : Set E), h x * φ x) :
    ∀ᵐ x : U ∂(volume.comap ((↑) : U → E)), 0 ≤ h x := by
  let μU : Measure U := volume.comap ((↑) : U → E)
  have hU_open : IsOpen (U : Set E) := Opens.isOpen U
  have : LocallyCompactSpace U := IsOpen.locallyCompactSpace hU_open
  have hh_loc : LocallyIntegrable (fun x : U ↦ h x) μU := by
    rw [locallyIntegrable_iff]
    intro C hC
    have hC_img : IsCompact (((↑) : U → E) '' C) := hC.image continuous_subtype_val
    have hC_sub : ((↑) : U → E) '' C ⊆ (U : Set E) := Subtype.coe_image_subset _ _
    have hint_img : IntegrableOn h (((↑) : U → E) '' C) volume :=
      (hh.mono_set hC_sub).integrableOn_isCompact hC_img
    have hint_ind_U : IntegrableOn ((((↑) : U → E) '' C).indicator h) (U : Set E) volume := by
      unfold IntegrableOn
      rw [integrable_indicator_iff hC_img.isClosed.measurableSet]
      unfold IntegrableOn
      rw [Measure.restrict_restrict_of_subset (μ := volume) hC_sub]
      exact hint_img
    have hint_U := (integrableOn_iff_comap_subtypeVal hU_open.measurableSet).mp hint_ind_U
    change Integrable (fun x : U ↦ (((↑) : U → E) '' C).indicator h x) μU at hint_U
    have heq : (fun x : U ↦ (((↑) : U → E) '' C).indicator h x) =
        C.indicator (fun x : U ↦ h x) := by
      ext x
      by_cases hx : x ∈ C
      · rw [indicator_of_mem hx, indicator_of_mem (⟨x, hx, rfl⟩ : (x : E) ∈ ((↑) : U → E) '' C)]
      · rw [indicator_of_notMem hx, indicator_of_notMem]
        rintro ⟨y, hy, hyx⟩
        exact hx (Subtype.val_injective hyx ▸ hy)
    rw [heq, integrable_indicator_iff hC.isClosed.measurableSet] at hint_U
    exact hint_U
  refine TauCeti.ae_nonneg_of_forall_integral_mul_nonneg hh_loc fun ψ hψ0 ↦ ?_
  set c : ℝ := ∫ x : E, ψ x
  have hc_nn : 0 ≤ c := integral_nonneg fun x ↦ hψ0 x
  rcases eq_or_lt_of_le hc_nn with hc0 | hc_pos
  · have hψ_zero : ψ = 0 := by
      ext x
      have hae0 : (ψ : E → ℝ) =ᵐ[volume] 0 :=
        (integral_eq_zero_iff_of_nonneg hψ0
          (ψ.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport)).mp hc0.symm
      exact congrFun ((ψ.continuous.ae_eq_iff_eq volume continuous_const).mp hae0) x
    simp [hψ_zero]
  · let φ : 𝓓(U, ℝ) := c⁻¹ • ψ
    have hφ : IsPosNormalizedTest φ := by
      rw [isPosNormalizedTest_iff]
      refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (hψ0 x), ?_⟩
      simp_rw [φ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, inv_mul_cancel₀ hc_pos.ne']
    have hpos : 0 ≤ ∫ x : U, h x * φ x ∂μU := by
      rw [integral_comap_opens (fun x : E ↦ h x * φ x)]
      exact H φ hφ
    have hscale : ∫ x : U, h x * φ x ∂μU = c⁻¹ * ∫ x : U, ψ x * h x ∂μU := by
      have heq : (fun x : U ↦ h x * φ x) = fun x : U ↦ c⁻¹ * (ψ x * h x) := by
        ext x
        simp only [φ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        ring
      rw [heq, integral_const_mul]
    rw [hscale] at hpos
    exact nonneg_of_mul_nonneg_right hpos (inv_pos.mpr hc_pos)

private lemma setIntegral_mul_le_of_ae_le {U : Opens E} {f : E → ℝ}
    (hf : IntegrableOn f (U : Set E) volume) {M : ℝ}
    (hae : ∀ᵐ x : U ∂(volume.comap ((↑) : U → E)), f x ≤ M)
    {φ : 𝓓(U, ℝ)} (hφ : IsPosNormalizedTest φ) :
    ∫ x in (U : Set E), f x * φ x ≤ M := by
  let μU : Measure U := volume.comap ((↑) : U → E)
  have hU_open : IsOpen (U : Set E) := Opens.isOpen U
  rw [isPosNormalizedTest_iff] at hφ
  have hint_fφ : Integrable (fun x : U ↦ f x * φ x) μU :=
    (integrableOn_iff_comap_subtypeVal hU_open.measurableSet).mp (integrableOn_mul_test hf φ)
  have hint_Mφ : Integrable (fun x : U ↦ M * φ x) μU :=
    (integrableOn_iff_comap_subtypeVal hU_open.measurableSet).mp
      (((φ.continuous.integrable_of_hasCompactSupport
        φ.hasCompactSupport).integrableOn).const_mul M)
  have hφ_int_U : ∫ x : U, (φ : E → ℝ) x ∂μU = 1 := by
    rw [integral_comap_opens (fun x : E ↦ (φ : E → ℝ) x)]
    have h1 : ∫ x in (U : Set E), (1 : ℝ) * φ x = ∫ x : E, (1 : ℝ) * φ x :=
      setIntegral_test_eq_integral φ 1
    simpa [hφ.2] using h1
  rw [← integral_comap_opens (fun x : E ↦ f x * φ x)]
  calc ∫ x : U, f x * φ x ∂μU ≤ ∫ x : U, M * φ x ∂μU :=
        integral_mono_ae hint_fφ hint_Mφ (hae.mono fun x hx ↦
          mul_le_mul_of_nonneg_right hx (hφ.1 x))
    _ = M * ∫ x : U, (φ : E → ℝ) x ∂μU := integral_const_mul M _
    _ = M := by rw [hφ_int_U, mul_one]

/-- **`Lemma SL 3` (`(SLe 5)`)**: if `U ⊆ E` is nonempty open and `f ∈ L¹(U)` represents
`sf ∈ 𝓓'(E, ℝ)` on `U`, then the essential supremum of `f` on `U` (in `EReal`) equals the
supremum of `⟨sf, φ⟩` over all positive normalized test functions `φ ∈ 𝓓(U, ℝ)`. -/
theorem essSup_ereal_eq_sSup_posNormalizedTest {sf : 𝓓'((⊤ : Opens E), ℝ)} {U : Opens E}
    (hU : (U : Set E).Nonempty) {f : E → ℝ}
    (hf : IntegrableOn f (U : Set E) volume)
    (hsf : ∀ ψ : 𝓓(U, ℝ), Distribution.restrictCLM sf ψ = ∫ x in (U : Set E), f x * ψ x) :
    essSup (fun x : U ↦ (f x : EReal)) (volume.comap Subtype.val) =
      sSup {(Distribution.restrictCLM sf φ : EReal) |
        (φ : 𝓓(U, ℝ)) (_ : IsPosNormalizedTest φ)} := by
  let μU : Measure U := volume.comap ((↑) : U → E)
  let S : Set EReal :=
    {(Distribution.restrictCLM sf φ : EReal) | (φ : 𝓓(U, ℝ)) (_ : IsPosNormalizedTest φ)}
  have hU_open : IsOpen (U : Set E) := Opens.isOpen U
  have hemb : MeasurableEmbedding ((↑) : U → E) :=
    MeasurableEmbedding.subtype_coe hU_open.measurableSet
  have hS_ne : S.Nonempty := by
    obtain ⟨φ₀, _, hφ₀_nn, hφ₀_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (μ := volume) hU_open hU Subset.rfl
    exact ⟨(Distribution.restrictCLM sf φ₀ : EReal), φ₀,
      (isPosNormalizedTest_iff φ₀).mpr ⟨hφ₀_nn, hφ₀_int⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · set K : EReal := sSup S
    rcases eq_or_ne K ⊤ with hK_top | hK_ne_top
    · rw [hK_top]; exact le_top
    have hK_ne_bot : K ≠ ⊥ := by
      obtain ⟨_, φ₀, hφ₀, rfl⟩ := hS_ne
      exact ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) (le_sSup ⟨φ₀, hφ₀, rfl⟩))
    set M : ℝ := K.toReal
    have hKM : (M : EReal) = K := EReal.coe_toReal hK_ne_top hK_ne_bot
    have hae_sub : ∀ᵐ x : U ∂μU, 0 ≤ M - f x := by
      refine ae_nonneg_of_forall_posNormalizedTest_integral_mul_nonneg
        ((locallyIntegrableOn_const M).sub hf.locallyIntegrableOn) fun φ hφ ↦ ?_
      have hle_M : Distribution.restrictCLM sf φ ≤ M :=
        EReal.coe_le_coe_iff.mp (hKM.symm ▸ le_sSup ⟨φ, hφ, rfl⟩)
      have hint_Mφ : IntegrableOn (fun x : E ↦ M * φ x) (U : Set E) volume :=
        ((φ.continuous.integrable_of_hasCompactSupport
          φ.hasCompactSupport).integrableOn).const_mul M
      have hint_fφ : IntegrableOn (fun x : E ↦ f x * φ x) (U : Set E) volume :=
        integrableOn_mul_test hf φ
      have hφ_int_U : ∫ x in (U : Set E), φ x = 1 := by
        have h1 : ∫ x in (U : Set E), (1 : ℝ) * φ x = ∫ x : E, (1 : ℝ) * φ x :=
          setIntegral_test_eq_integral φ 1
        simpa [(isPosNormalizedTest_iff φ).mp hφ |>.2] using h1
      have heq : (fun x : E ↦ (M - f x) * φ x) = fun x : E ↦ M * φ x - f x * φ x := by
        ext x; ring
      change 0 ≤ ∫ x in (U : Set E), (M - f x) * φ x
      rw [heq, integral_sub hint_Mφ hint_fφ, integral_const_mul, hφ_int_U, mul_one, ← hsf φ]
      linarith
    have hae_le : (fun x : U ↦ (f x : EReal)) ≤ᵐ[μU] fun _ ↦ (M : EReal) := by
      filter_upwards [hae_sub] with x hx
      exact EReal.coe_le_coe_iff.mpr (sub_nonneg.mp hx)
    exact (essSup_le_of_ae_le (M : EReal) hae_le).trans_eq hKM
  · refine sSup_le ?_
    rintro _ ⟨φ, hφ, rfl⟩
    set L : EReal := essSup (fun x : U ↦ (f x : EReal)) μU
    rcases eq_or_ne L ⊤ with hL_top | hL_ne_top
    · rw [hL_top]; exact le_top
    have hL_ne_bot : L ≠ ⊥ := by
      intro hL_bot
      have hae_bot : ∀ᵐ x : U ∂μU, (f x : EReal) ≤ ⊥ := hL_bot ▸ ae_le_essSup
      have huniv : {x : U | ¬((f x : EReal) ≤ ⊥)} = univ := by
        ext x
        simp
      have hμU_zero : μU univ = 0 := by
        rw [← huniv, ← ae_iff]
        exact hae_bot
      have hpos : 0 < μU univ := by
        rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]
        exact hU_open.measure_pos volume hU
      exact hpos.ne' hμU_zero
    set M : ℝ := L.toReal
    have hLM : (M : EReal) = L := EReal.coe_toReal hL_ne_top hL_ne_bot
    have hae_M : ∀ᵐ x : U ∂μU, f x ≤ M := by
      have hae_L : ∀ᵐ x : U ∂μU, (f x : EReal) ≤ (M : EReal) := hLM ▸ ae_le_essSup
      filter_upwards [hae_L] with x hx
      exact EReal.coe_le_coe_iff.mp hx
    rw [hsf φ]
    exact (EReal.coe_le_coe_iff.mpr (setIntegral_mul_le_of_ae_le hf hae_M hφ)).trans_eq hLM

/-- **`Lemma SL 3` (`(SLe 6)`)**: if `U ⊆ E` is nonempty open and `f ∈ L¹(U)` represents
`sf ∈ 𝓓'(E, ℝ)` on `U`, then the essential infimum of `f` on `U` (in `EReal`) equals the
infimum of `⟨sf, φ⟩` over all positive normalized test functions `φ ∈ 𝓓(U, ℝ)`. -/
theorem essInf_ereal_eq_sInf_posNormalizedTest {sf : 𝓓'((⊤ : Opens E), ℝ)} {U : Opens E}
    (hU : (U : Set E).Nonempty) {f : E → ℝ}
    (hf : IntegrableOn f (U : Set E) volume)
    (hsf : ∀ ψ : 𝓓(U, ℝ), Distribution.restrictCLM sf ψ = ∫ x in (U : Set E), f x * ψ x) :
    essInf (fun x : U ↦ (f x : EReal)) (volume.comap Subtype.val) =
      sInf {(Distribution.restrictCLM sf φ : EReal) |
        (φ : 𝓓(U, ℝ)) (_ : IsPosNormalizedTest φ)} := by
  let μU : Measure U := volume.comap ((↑) : U → E)
  let S : Set EReal :=
    {(Distribution.restrictCLM sf φ : EReal) | (φ : 𝓓(U, ℝ)) (_ : IsPosNormalizedTest φ)}
  have hU_open : IsOpen (U : Set E) := Opens.isOpen U
  have hemb : MeasurableEmbedding ((↑) : U → E) :=
    MeasurableEmbedding.subtype_coe hU_open.measurableSet
  have hS_ne : S.Nonempty := by
    obtain ⟨φ₀, _, hφ₀_nn, hφ₀_int⟩ :=
      TestFunction.exists_nonneg_integral_eq_one (μ := volume) hU_open hU Subset.rfl
    exact ⟨(Distribution.restrictCLM sf φ₀ : EReal), φ₀,
      (isPosNormalizedTest_iff φ₀).mpr ⟨hφ₀_nn, hφ₀_int⟩, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨φ, hφ, rfl⟩
    set L : EReal := essInf (fun x : U ↦ (f x : EReal)) μU
    rcases eq_or_ne L ⊥ with hL_bot | hL_ne_bot
    · rw [hL_bot]; exact bot_le
    have hL_ne_top : L ≠ ⊤ := by
      intro hL_top
      have hae_top : ∀ᵐ x : U ∂μU, ⊤ ≤ (f x : EReal) := hL_top ▸ ae_essInf_le
      have huniv : {x : U | ¬(⊤ ≤ (f x : EReal))} = univ := by
        ext x
        simp
      have hμU_zero : μU univ = 0 := by
        rw [← huniv, ← ae_iff]
        exact hae_top
      have hpos : 0 < μU univ := by
        rw [hemb.comap_apply, Set.image_univ, Subtype.range_coe]
        exact hU_open.measure_pos volume hU
      exact hpos.ne' hμU_zero
    set M : ℝ := L.toReal
    have hLM : (M : EReal) = L := EReal.coe_toReal hL_ne_top hL_ne_bot
    have hae_M : ∀ᵐ x : U ∂μU, -f x ≤ -M := by
      have hae_L : ∀ᵐ x : U ∂μU, (M : EReal) ≤ (f x : EReal) := hLM ▸ ae_essInf_le
      filter_upwards [hae_L] with x hx
      exact neg_le_neg (EReal.coe_le_coe_iff.mp hx)
    have hneg_le : ∫ x in (U : Set E), (-f x) * φ x ≤ -M :=
      setIntegral_mul_le_of_ae_le hf.neg hae_M hφ
    have hneg_eq : ∫ x in (U : Set E), (-f x) * φ x = -∫ x in (U : Set E), f x * φ x := by
      simp_rw [neg_mul]
      exact integral_neg _
    rw [hsf φ]
    have hge_M : M ≤ ∫ x in (U : Set E), f x * φ x := by linarith
    exact hLM.symm.trans_le (EReal.coe_le_coe_iff.mpr hge_M)
  · set K : EReal := sInf S
    rcases eq_or_ne K ⊥ with hK_bot | hK_ne_bot
    · rw [hK_bot]; exact bot_le
    have hK_ne_top : K ≠ ⊤ := by
      obtain ⟨_, φ₀, hφ₀, rfl⟩ := hS_ne
      exact ne_of_lt (lt_of_le_of_lt (sInf_le ⟨φ₀, hφ₀, rfl⟩) (EReal.coe_lt_top _))
    set M : ℝ := K.toReal
    have hKM : (M : EReal) = K := EReal.coe_toReal hK_ne_top hK_ne_bot
    have hae_sub : ∀ᵐ x : U ∂μU, 0 ≤ f x - M := by
      refine ae_nonneg_of_forall_posNormalizedTest_integral_mul_nonneg
        (hf.locallyIntegrableOn.sub (locallyIntegrableOn_const M)) fun φ hφ ↦ ?_
      have hge_M : M ≤ Distribution.restrictCLM sf φ :=
        EReal.coe_le_coe_iff.mp (hKM.symm ▸ sInf_le ⟨φ, hφ, rfl⟩)
      have hint_Mφ : IntegrableOn (fun x : E ↦ M * φ x) (U : Set E) volume :=
        ((φ.continuous.integrable_of_hasCompactSupport
          φ.hasCompactSupport).integrableOn).const_mul M
      have hint_fφ : IntegrableOn (fun x : E ↦ f x * φ x) (U : Set E) volume :=
        integrableOn_mul_test hf φ
      have hφ_int_U : ∫ x in (U : Set E), φ x = 1 := by
        have h1 : ∫ x in (U : Set E), (1 : ℝ) * φ x = ∫ x : E, (1 : ℝ) * φ x :=
          setIntegral_test_eq_integral φ 1
        simpa [(isPosNormalizedTest_iff φ).mp hφ |>.2] using h1
      have heq : (fun x : E ↦ (f x - M) * φ x) = fun x : E ↦ f x * φ x - M * φ x := by
        ext x; ring
      change 0 ≤ ∫ x in (U : Set E), (f x - M) * φ x
      rw [heq, integral_sub hint_fφ hint_Mφ, integral_const_mul, hφ_int_U, mul_one, ← hsf φ]
      linarith
    have hae_ge : (fun _ : U ↦ (M : EReal)) ≤ᵐ[μU] fun x : U ↦ (f x : EReal) := by
      filter_upwards [hae_sub] with x hx
      exact EReal.coe_le_coe_iff.mpr (sub_nonneg.mp hx)
    exact hKM.symm.trans_le (le_essInf_of_ae_le (M : EReal) hae_ge)

end SeveralLemmas

end Papers.arxiv_2102_13641
