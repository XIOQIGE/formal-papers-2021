module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamilu Hassan, Salim Messaoudi, Toufic
   Arwadi, Mohammad Hindi, "Theoretical and numerical study of the decay in a viscoelastic
   Bresse System", arXiv:2102.12590, https://arxiv.org/abs/2102.12590. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2102_12590.Solutions

import PaperLib.Analysis.Fourier.CosineSeries
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Orthonormal Sine and Cosine Bases and Sobolev Mode Lifts on `(0, L)`

This module constructs the orthonormal Dirichlet sine basis `sinHilbertBasis` on `L²(0, L)` and
the orthonormal mean-zero Neumann cosine basis `cosMeanZeroHilbertBasis` on `L²_*(0, L)` together
with their canonical lifts to `H¹_0(0, L)`, `H¹_*(0, L)`, `H²(0, L) ∩ H¹_0(0, L)`, and
`H²_*(0, L) ∩ H¹_*(0, L)`, spatial differentiation formulas, integration-by-parts Fourier
coefficient identities, and Parseval summability bounds for `H¹` and `H²` data.

## Main declarations

- `Papers.«arxiv-2102.12590».modeFreq`: modal frequency `λ_n = (n + 1) π / L`.
- `Papers.«arxiv-2102.12590».sinModeL2`, `Papers.«arxiv-2102.12590».cosModeL2`,
  `Papers.«arxiv-2102.12590».cosModeMeanZero`: normalized `L²` sine and cosine modes.
- `Papers.«arxiv-2102.12590».sinHilbertBasis`, `Papers.«arxiv-2102.12590».cosMeanZeroHilbertBasis`:
  complete orthonormal Hilbert bases of `SpaceL2 L` and `MeanZeroL2 L`.
- `Papers.«arxiv-2102.12590».sinModeH1`, `Papers.«arxiv-2102.12590».cosModeH1`,
  `Papers.«arxiv-2102.12590».sinModeH2`, `Papers.«arxiv-2102.12590».cosModeH2`: Sobolev `H¹` and
  `H²` mode lifts with boundary memberships and derivative identities.
-/

public section

namespace Papers.arxiv_2102_12590

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace ENNReal

/-! ### Modal Frequencies and Pointwise Profiles -/

/-- Modal spatial wavenumber `λ_n = (n + 1) π / L` for mode `n : ℕ` on `(0, L)`. -/
noncomputable def modeFreq (L : ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * Real.pi / L

lemma modeFreq_def (L : ℝ) (n : ℕ) :
    modeFreq L n = ((n + 1 : ℕ) : ℝ) * Real.pi / L := by rfl

/-- Strict positivity `modeFreq L n > 0` for `L > 0`. -/
theorem modeFreq_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < modeFreq L n := by
  rw [modeFreq_def]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) Real.pi_pos) hL

/-- Lower bound `π / L ≤ modeFreq L n` for `L > 0`. -/
theorem pi_div_le_modeFreq {L : ℝ} (hL : 0 < L) (n : ℕ) :
    Real.pi / L ≤ modeFreq L n := by
  rw [modeFreq_def]
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left Real.pi_pos.le h1) hL.le

private noncomputable def sinModeFun (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.sin (modeFreq L n * x)

private noncomputable def cosModeFun (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / L) * Real.cos (modeFreq L n * x)

private lemma contDiff_sinModeFun (L : ℝ) (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (sinModeFun L n) :=
  contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma contDiff_cosModeFun (L : ℝ) (n : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (cosModeFun L n) :=
  contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_sinModeFun (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (sinModeFun L n) (modeFreq L n * cosModeFun L n x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ modeFreq L n * y) (modeFreq L n) x := by
    simpa using (hasDerivAt_id x).const_mul (modeFreq L n)
  have h2 := (Real.hasDerivAt_sin (modeFreq L n * x)).comp x h1
  have h3 := h2.const_mul (Real.sqrt (2 / L))
  refine h3.congr_deriv ?_
  simp only [cosModeFun]
  ring

private lemma hasDerivAt_cosModeFun (L : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (cosModeFun L n) (-(modeFreq L n) * sinModeFun L n x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ modeFreq L n * y) (modeFreq L n) x := by
    simpa using (hasDerivAt_id x).const_mul (modeFreq L n)
  have h2 := (Real.hasDerivAt_cos (modeFreq L n * x)).comp x h1
  have h3 := h2.const_mul (Real.sqrt (2 / L))
  refine h3.congr_deriv ?_
  simp only [sinModeFun]
  ring

private lemma memLp_sinModeFun (L : ℝ) (n : ℕ) :
    MemLp (sinModeFun L n) 2 (volume.restrict (Ioo (0 : ℝ) L)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 L
  refine MemLp.of_bound (contDiff_sinModeFun L n (k := 1)).continuous.aestronglyMeasurable
    (Real.sqrt (2 / L)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, sinModeFun, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma memLp_cosModeFun (L : ℝ) (n : ℕ) :
    MemLp (cosModeFun L n) 2 (volume.restrict (Ioo (0 : ℝ) L)) := by
  let _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) L)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 L
  refine MemLp.of_bound (contDiff_cosModeFun L n (k := 1)).continuous.aestronglyMeasurable
    (Real.sqrt (2 / L)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, cosModeFun, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

/-! ### Normalized `L²` Sine and Cosine Modes and Hilbert Bases -/

/-- Normalized `L²(0, L)` Dirichlet sine mode `e_n(x) = √(2 / L) sin((n + 1) π x / L)`. -/
noncomputable def sinModeL2 {L : ℝ} (_hL : 0 < L) (n : ℕ) : SpaceL2 L :=
  (memLp_sinModeFun L n).toLp (sinModeFun L n)

/-- Normalized `L²(0, L)` Neumann cosine mode `c_n(x) = √(2 / L) cos((n + 1) π x / L)`. -/
noncomputable def cosModeL2 {L : ℝ} (_hL : 0 < L) (n : ℕ) : SpaceL2 L :=
  (memLp_cosModeFun L n).toLp (cosModeFun L n)

/-- Almost-everywhere evaluation of `sinModeL2`. -/
theorem coeFn_sinModeL2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    (sinModeL2 hL n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ Real.sqrt (2 / L) * Real.sin (modeFreq L n * x) :=
  (memLp_sinModeFun L n).coeFn_toLp

/-- Almost-everywhere evaluation of `cosModeL2`. -/
theorem coeFn_cosModeL2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    (cosModeL2 hL n : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)]
      fun x ↦ Real.sqrt (2 / L) * Real.cos (modeFreq L n * x) :=
  (memLp_cosModeFun L n).coeFn_toLp

/-- Every positive-frequency cosine mode `cosModeL2 hL n` has zero spatial mean. -/
theorem cosModeL2_mem_meanZeroL2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    cosModeL2 hL n ∈ MeanZeroL2 L := by
  rw [mem_meanZeroL2_iff]
  have hcongr : ∫ x in Ioo (0 : ℝ) L, (cosModeL2 hL n : ℝ → ℝ) x =
      ∫ x in Ioo (0 : ℝ) L, cosModeFun L n x :=
    integral_congr_ae (coeFn_cosModeL2 hL n)
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  simp only [cosModeFun, intervalIntegral.integral_const_mul]
  have hzero : ∫ x in (0 : ℝ)..L, Real.cos (modeFreq L n * x) = 0 := by
    have h := TauCeti.integral_cos_mul_cos_eq_zero (a := 0) (b := L) (Nat.succ_ne_zero n)
    simpa [modeFreq_def, mul_div_right_comm] using h
  rw [hzero, mul_zero]

/-- Normalized cosine mode viewed as an element of the Hilbert subspace `MeanZeroL2 L`. -/
noncomputable def cosModeMeanZero {L : ℝ} (hL : 0 < L) (n : ℕ) : MeanZeroL2 L :=
  ⟨cosModeL2 hL n, cosModeL2_mem_meanZeroL2 hL n⟩

@[simp]
lemma coe_cosModeMeanZero {L : ℝ} (hL : 0 < L) (n : ℕ) :
    (cosModeMeanZero hL n : SpaceL2 L) = cosModeL2 hL n := by rfl

/-- Orthonormality of `sinModeL2 hL` in `SpaceL2 L`. -/
theorem orthonormal_sinModeL2 {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (sinModeL2 hL) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hcongr : ∫ x in Ioo (0 : ℝ) L,
      inner ℝ ((sinModeL2 hL m : ℝ → ℝ) x) ((sinModeL2 hL n : ℝ → ℝ) x) =
      (2 / L) * ∫ x in Ioo (0 : ℝ) L,
        Real.sin (modeFreq L m * x) * Real.sin (modeFreq L n * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_sinModeL2 hL m, coeFn_sinModeL2 hL n] with x h1 h2
    rw [RCLike.inner_apply, RCLike.conj_to_real, h1, h2]
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (div_nonneg zero_le_two hL.le)
    linear_combination (Real.sin (modeFreq L m * x) * Real.sin (modeFreq L n * x)) * hsq
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  let g : ℝ → ℝ := fun θ ↦ Real.sin (((m : ℝ) + 1) * θ) * Real.sin (((n : ℝ) + 1) * θ)
  have hpiL : Real.pi / L ≠ 0 := div_ne_zero Real.pi_ne_zero hL.ne'
  have hscale : (fun x : ℝ ↦ Real.sin (modeFreq L m * x) * Real.sin (modeFreq L n * x)) =
      fun x ↦ g ((Real.pi / L) * x) := by
    ext x
    simp only [g, modeFreq_def, Nat.cast_succ]
    congr 2 <;> ring
  rw [hscale, intervalIntegral.integral_comp_mul_left g hpiL, mul_zero,
    div_mul_cancel₀ _ hL.ne', smul_eq_mul, inv_div,
    TauCeti.integral_sin_succ_mul_sin_succ m n]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte]
    field_simp [hL.ne', Real.pi_ne_zero]
  · simp [hmn]

/-- Orthonormality of `cosModeL2 hL` in `SpaceL2 L`. -/
theorem orthonormal_cosModeL2 {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (cosModeL2 hL) := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [L2.inner_def]
  have hcongr : ∫ x in Ioo (0 : ℝ) L,
      inner ℝ ((cosModeL2 hL m : ℝ → ℝ) x) ((cosModeL2 hL n : ℝ → ℝ) x) =
      (2 / L) * ∫ x in Ioo (0 : ℝ) L,
        Real.cos (modeFreq L m * x) * Real.cos (modeFreq L n * x) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_cosModeL2 hL m, coeFn_cosModeL2 hL n] with x h1 h2
    rw [RCLike.inner_apply, RCLike.conj_to_real, h1, h2]
    have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
      Real.mul_self_sqrt (div_nonneg zero_le_two hL.le)
    linear_combination (Real.cos (modeFreq L m * x) * Real.cos (modeFreq L n * x)) * hsq
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL.le]
  have hrew : (fun x : ℝ ↦ Real.cos (modeFreq L m * x) * Real.cos (modeFreq L n * x)) =
      fun x ↦ Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi * (x - 0) / (L - 0)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * Real.pi * (x - 0) / (L - 0)) := by
    ext x
    simp only [modeFreq_def, sub_zero]
    congr 2 <;> ring
  rw [hrew]
  by_cases hmn : m = n
  · subst hmn
    simp_rw [← sq]
    rw [TauCeti.integral_cos_sq_pos (Nat.succ_pos m)]
    simp only [↓reduceIte, sub_zero]
    field_simp [hL.ne']
  · have hne : m + 1 ≠ n + 1 := by omega
    rw [TauCeti.integral_cos_mul_cos_eq_zero hne]
    simp [hmn]

/-- Orthonormality of `cosModeMeanZero hL` in `MeanZeroL2 L`. -/
theorem orthonormal_cosModeMeanZero {L : ℝ} (hL : 0 < L) :
    Orthonormal ℝ (cosModeMeanZero hL) := by
  rw [orthonormal_iff_ite]
  intro m n
  change ⟪cosModeL2 hL m, cosModeL2 hL n⟫_ℝ = _
  exact orthonormal_iff_ite.mp (orthonormal_cosModeL2 hL) m n

private instance instCompleteSpaceMeanZeroL2 (L : ℝ) : CompleteSpace (MeanZeroL2 L) :=
  (isClosed_meanZeroL2 L).completeSpace_coe

/-- Complete orthonormal Dirichlet sine Hilbert basis of `SpaceL2 L`. -/
noncomputable def sinHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (SpaceL2 L) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sinModeL2 hL) (by
    rw [Submodule.eq_bot_iff]
    intro f hf
    let _ : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) :=
      Real.isFiniteMeasure_restrict_Ioc 0 L
    have hf_oc : MemLp f 2 (volume.restrict (Ioc (0 : ℝ) L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Lp.memLp f
    have h0 := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero (hf_oc.integrable one_le_two)
      fun k hk ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hin := (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span ⟨m, rfl⟩)
      rw [L2.inner_def] at hin
      have hmul0 : Real.sqrt (2 / L) *
          ∫ x in Ioo (0 : ℝ) L, (f : ℝ → ℝ) x * Real.sin (modeFreq L m * x) = 0 := by
        rw [← integral_const_mul]
        refine (integral_congr_ae ((coeFn_sinModeL2 hL m).mono fun x hx ↦ ?_)).trans hin
        rw [RCLike.inner_apply, RCLike.conj_to_real, hx]
        ring
      have hpos : Real.sqrt (2 / L) ≠ 0 := (Real.sqrt_pos.mpr (div_pos zero_lt_two hL)).ne'
      have hint0 := (mul_eq_zero.mp hmul0).resolve_left hpos
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hint0
      rw [sub_zero, sub_zero, modeFreq_def, Nat.cast_succ]
      congr 2
      ring
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at h0
    exact Lp.ext (h0.trans (Lp.coeFn_zero ℝ 2 _).symm))

@[simp]
lemma sinHilbertBasis_apply {L : ℝ} (hL : 0 < L) (n : ℕ) :
    sinHilbertBasis hL n = sinModeL2 hL n := by
  rw [sinHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- Complete orthonormal Neumann cosine Hilbert basis of `MeanZeroL2 L`. -/
noncomputable def cosMeanZeroHilbertBasis {L : ℝ} (hL : 0 < L) :
    HilbertBasis ℕ ℝ (MeanZeroL2 L) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_cosModeMeanZero hL) (by
    rw [Submodule.eq_bot_iff]
    intro w hw
    have hw_oc : MemLp (w.1 : ℝ → ℝ) 2 (volume.restrict (Ioc (0 : ℝ) L)) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact Lp.memLp w.1
    have horth : ∀ k : ℕ, 0 < k →
        ∫ x in (0 : ℝ)..L,
          (w.1 : ℝ → ℝ) x * Real.cos ((k : ℝ) * Real.pi * (x - 0) / (L - 0)) = 0 := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hin := (Submodule.mem_orthogonal _ _).mp hw _ (Submodule.subset_span ⟨m, rfl⟩)
      change ⟪cosModeL2 hL m, w.1⟫_ℝ = 0 at hin
      rw [L2.inner_def] at hin
      have hmul0 : Real.sqrt (2 / L) *
          ∫ x in Ioo (0 : ℝ) L, (w.1 : ℝ → ℝ) x * Real.cos (modeFreq L m * x) = 0 := by
        rw [← integral_const_mul]
        refine (integral_congr_ae ((coeFn_cosModeL2 hL m).mono fun x hx ↦ ?_)).trans hin
        rw [RCLike.inner_apply, RCLike.conj_to_real, hx]
        ring
      have hpos : Real.sqrt (2 / L) ≠ 0 := (Real.sqrt_pos.mpr (div_pos zero_lt_two hL)).ne'
      have hint0 := (mul_eq_zero.mp hmul0).resolve_left hpos
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      refine (integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)).trans hint0
      rw [sub_zero, sub_zero, modeFreq_def, Nat.cast_succ]
      congr 2
      ring
    have hc := TauCeti.ae_eq_const_of_forall_pos_integral_mul_cos_eq_zero hL hw_oc horth
    have hmean : ∫ x in (0 : ℝ)..L, (w.1 : ℝ → ℝ) x = 0 := by
      rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo]
      exact mem_meanZeroL2_iff.mp w.2
    rw [hmean, zero_div] at hc
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hc
    ext1
    exact Lp.ext (hc.trans (Lp.coeFn_zero ℝ 2 _).symm))

@[simp]
lemma cosMeanZeroHilbertBasis_apply {L : ℝ} (hL : 0 < L) (n : ℕ) :
    cosMeanZeroHilbertBasis hL n = cosModeMeanZero hL n := by
  rw [cosMeanZeroHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]

/-- If `w ∈ MeanZeroL2 L` is orthogonal to `cosModeL2 hL n` for every `n : ℕ`, then `w = 0`. -/
theorem eq_zero_of_mem_meanZeroL2_of_forall_inner_cosModeL2_eq_zero {L : ℝ} (hL : 0 < L)
    {w : SpaceL2 L} (hw : w ∈ MeanZeroL2 L) (horth : ∀ n : ℕ, ⟪w, cosModeL2 hL n⟫_ℝ = 0) :
    w = 0 := by
  let w' : MeanZeroL2 L := ⟨w, hw⟩
  have hrepr : (cosMeanZeroHilbertBasis hL).repr w' = 0 := by
    ext n
    rw [HilbertBasis.repr_apply_apply, cosMeanZeroHilbertBasis_apply]
    change ⟪cosModeL2 hL n, w⟫_ℝ = 0
    rw [real_inner_comm, horth n]
  have hw' : w' = 0 := (cosMeanZeroHilbertBasis hL).repr.injective (by simp [hrepr])
  exact congrArg Subtype.val hw'

/-- Parseval norm identity in `MeanZeroL2 L` with respect to `cosModeL2 hL`. -/
theorem hasSum_sq_inner_cosModeL2 {L : ℝ} (hL : 0 < L) {w : SpaceL2 L}
    (hw : w ∈ MeanZeroL2 L) :
    HasSum (fun n : ℕ ↦ ⟪w, cosModeL2 hL n⟫_ℝ ^ 2) (‖w‖ ^ 2) := by
  let w' : MeanZeroL2 L := ⟨w, hw⟩
  have h := (cosMeanZeroHilbertBasis hL).hasSum_inner_mul_inner w' w'
  rw [real_inner_self_eq_norm_sq, show ‖w'‖ = ‖w‖ from rfl] at h
  refine h.congr_fun fun n ↦ ?_
  rw [cosMeanZeroHilbertBasis_apply, Submodule.coe_inner, Submodule.coe_inner,
    coe_cosModeMeanZero, ← real_inner_comm w (cosModeL2 hL n)]
  ring

/-- Expansion of `w ∈ MeanZeroL2 L` in `SpaceL2 L` along `cosModeL2 hL`. -/
theorem hasSum_cosModeL2 {L : ℝ} (hL : 0 < L) {w : SpaceL2 L} (hw : w ∈ MeanZeroL2 L) :
    HasSum (fun n : ℕ ↦ ⟪w, cosModeL2 hL n⟫_ℝ • cosModeL2 hL n) w := by
  let w' : MeanZeroL2 L := ⟨w, hw⟩
  have h := ((cosMeanZeroHilbertBasis hL).hasSum_repr w').mapL (MeanZeroL2 L).subtypeL
  simpa only [HilbertBasis.repr_apply_apply, cosMeanZeroHilbertBasis_apply, Submodule.coe_inner,
    coe_cosModeMeanZero, real_inner_comm (cosModeL2 hL _) w, Submodule.subtypeL_apply, map_smul]
    using h

/-! ### Sobolev `H¹` and `H²` Mode Lifts -/

private lemma hasWeakFDerivOn_of_hasDerivAt_ae {L : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hcont' : Continuous f')
    {u g : SpaceL2 L}
    (hu : (u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] f)
    (hg : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] f') :
    TauCeti.HasWeakFDerivOn volume (intervalOpens L) u
      (fun x ↦ innerSL ℝ ((g : ℝ → ℝ) x)) := by
  have hdf : ∀ x, HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (f' x)) x :=
    fun x ↦ (hf x).hasFDerivAt
  have hfderiv : fderiv ℝ f = fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' x) :=
    funext fun x ↦ (hdf x).fderiv
  have hloc : LocallyIntegrableOn (fderiv ℝ f) (intervalOpens L) volume := by
    rw [hfderiv]
    have hc : Continuous (fun x : ℝ ↦ f' x • ContinuousLinearMap.id ℝ ℝ) :=
      hcont'.smul continuous_const
    refine (hc.continuousOn.congr fun x _ ↦ ?_).locallyIntegrableOn isOpen_Ioo.measurableSet
    exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  have hbase : TauCeti.HasWeakFDerivOn volume (intervalOpens L) f (fderiv ℝ f) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn hloc fun x _ ↦ (hf x).differentiableAt
  refine (hbase.congr_ae hu.symm).congr_ae_deriv ?_
  filter_upwards [hg] with x hx
  rw [hfderiv]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp [hx, innerSL_apply_apply]

/-- Lift of the `n`-th sine mode to `SpaceH1 L`. -/
noncomputable def sinModeH1 {L : ℝ} (hL : 0 < L) (n : ℕ) : SpaceH1 L :=
  TauCeti.W1p.mk (sinModeL2 hL n) (modeFreq L n • cosModeL2 hL n)
    (hasWeakFDerivOn_of_hasDerivAt_ae (hasDerivAt_sinModeFun L n)
      (continuous_const.mul (contDiff_cosModeFun L n (k := 0)).continuous)
      (coeFn_sinModeL2 hL n)
      ((Lp.coeFn_smul (modeFreq L n) (cosModeL2 hL n)).trans
        ((coeFn_cosModeL2 hL n).mono fun _ hx ↦ by simp [hx, cosModeFun])))

/-- Lift of the `n`-th cosine mode to `SpaceH1 L`. -/
noncomputable def cosModeH1 {L : ℝ} (hL : 0 < L) (n : ℕ) : SpaceH1 L :=
  TauCeti.W1p.mk (cosModeL2 hL n) (-(modeFreq L n) • sinModeL2 hL n)
    (hasWeakFDerivOn_of_hasDerivAt_ae (hasDerivAt_cosModeFun L n)
      (continuous_const.mul (contDiff_sinModeFun L n (k := 0)).continuous)
      (coeFn_cosModeL2 hL n)
      ((Lp.coeFn_smul (-(modeFreq L n)) (sinModeL2 hL n)).trans
        ((coeFn_sinModeL2 hL n).mono fun _ hx ↦ by simp [hx, sinModeFun])))

@[simp]
theorem h1ValL_sinModeH1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h1ValL L (sinModeH1 hL n) = sinModeL2 hL n := by
  rw [h1ValL_apply, sinModeH1, TauCeti.W1p.value_mk]

@[simp]
theorem h1DerivL_sinModeH1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h1DerivL L (sinModeH1 hL n) = modeFreq L n • cosModeL2 hL n := by
  rw [h1DerivL_apply, sinModeH1, TauCeti.W1p.gradient_mk]

@[simp]
theorem h1ValL_cosModeH1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h1ValL L (cosModeH1 hL n) = cosModeL2 hL n := by
  rw [h1ValL_apply, cosModeH1, TauCeti.W1p.value_mk]

@[simp]
theorem h1DerivL_cosModeH1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h1DerivL L (cosModeH1 hL n) = -(modeFreq L n) • sinModeL2 hL n := by
  rw [h1DerivL_apply, cosModeH1, TauCeti.W1p.gradient_mk]

/-- Every `sinModeH1 hL n` belongs to `DirichletH1 L`. -/
theorem sinModeH1_mem_dirichletH1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    sinModeH1 hL n ∈ DirichletH1 L := by
  rw [mem_dirichletH1_iff_trace hL]
  let w : C(Icc 0 L, ℝ) := ⟨fun t ↦ sinModeFun L n t.val,
    (contDiff_sinModeFun L n (k := 0)).continuous.comp continuous_subtype_val⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL hL (sinModeH1 hL n) = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    have hv : TauCeti.W1p.value (sinModeH1 hL n) = sinModeL2 hL n :=
      TauCeti.W1p.value_mk _ _ _
    rw [hv]
    filter_upwards [coeFn_sinModeL2 hL n, ae_restrict_mem measurableSet_Ioo] with x hx hmem
    rw [hx, ContinuousMap.coe_mk, projIcc_of_mem hL.le (Ioo_subset_Icc_self hmem)]
    rfl
  rw [TauCeti.W1p.intervalTraceL_apply, hrep]
  apply Prod.ext
  · simp [w, sinModeFun]
  · simp only [w, ContinuousMap.coe_mk, sinModeFun, modeFreq_def, div_mul_cancel₀ _ hL.ne',
      Real.sin_nat_mul_pi, mul_zero, Prod.snd_zero]

/-- Every `cosModeH1 hL n` belongs to `MeanZeroH1 L`. -/
theorem cosModeH1_mem_meanZeroH1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    cosModeH1 hL n ∈ MeanZeroH1 L := by
  rw [mem_meanZeroH1_iff, h1ValL_cosModeH1]
  exact cosModeL2_mem_meanZeroL2 hL n

private noncomputable def scalarToIterGrad1L (L : ℝ) :
    SpaceL2 L →L[ℝ]
      Lp (TauCeti.IteratedGradient ℝ 1) 2 (volume.restrict (intervalOpens L : Set ℝ)) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).compLpL 2
    (volume.restrict (intervalOpens L : Set ℝ))

private lemma coeFn_scalarToIterGrad1L (L : ℝ) (v : SpaceL2 L) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) L),
      scalarToIterGrad1L L v x =
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)) ((v : ℝ → ℝ) x) :=
  (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)).coeFn_compLpL v

private lemma hasWeakFDerivOn_iterGrad_of_hasDerivAt_ae {L : ℝ} {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hcont' : Continuous f')
    {u : TauCeti.Wkp volume (intervalOpens L) 2 1} {v : SpaceL2 L}
    (hu : (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] f)
    (hv : (v : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) L)] f') :
    TauCeti.HasWeakFDerivOn volume (intervalOpens L)
      (TauCeti.Wkp.iteratedGradient 0 u) (scalarToIterGrad1L L v) := by
  have hdf : ∀ x, HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (f' x)) x :=
    fun x ↦ (hf x).hasFDerivAt
  have hfderiv : fderiv ℝ f = fun x ↦ ContinuousLinearMap.toSpanSingleton ℝ (f' x) :=
    funext fun x ↦ (hdf x).fderiv
  have hloc : LocallyIntegrableOn (fderiv ℝ f) (intervalOpens L) volume := by
    rw [hfderiv]
    have hc : Continuous (fun x : ℝ ↦ f' x • ContinuousLinearMap.id ℝ ℝ) :=
      hcont'.smul continuous_const
    refine (hc.continuousOn.congr fun x _ ↦ ?_).locallyIntegrableOn isOpen_Ioo.measurableSet
    exact ContinuousLinearMap.ext fun v ↦ by simp [mul_comm]
  have hbase : TauCeti.HasWeakFDerivOn volume (intervalOpens L) f (fderiv ℝ f) :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn hloc fun x _ ↦ (hf x).differentiableAt
  rw [TauCeti.Wkp.iteratedGradient_zero]
  refine (hbase.congr_ae hu.symm).congr_ae_deriv ?_
  filter_upwards [hv, coeFn_scalarToIterGrad1L L v] with x hx hsc
  rw [hfderiv, hsc, hx]
  exact ContinuousLinearMap.ext fun h ↦ by simp

private noncomputable def sinModeWkp1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    TauCeti.Wkp volume (intervalOpens L) 2 1 := sinModeH1 hL n

private noncomputable def cosModeWkp1 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    TauCeti.Wkp volume (intervalOpens L) 2 1 := cosModeH1 hL n

/-- Lift of the `n`-th sine mode to `SpaceH2 L`. -/
noncomputable def sinModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) : SpaceH2 L :=
  TauCeti.Wkp.mk 0 (sinModeWkp1 hL n)
    (scalarToIterGrad1L L (-(modeFreq L n ^ 2) • sinModeL2 hL n))
    (hasWeakFDerivOn_iterGrad_of_hasDerivAt_ae
      (f := fun x ↦ modeFreq L n * cosModeFun L n x)
      (f' := fun x ↦ -(modeFreq L n ^ 2) * sinModeFun L n x)
      (fun x ↦ ((hasDerivAt_cosModeFun L n x).const_mul (modeFreq L n)).congr_deriv (by ring))
      (continuous_const.mul (contDiff_sinModeFun L n (k := 0)).continuous)
      (by
        change (TauCeti.W1p.gradient (sinModeH1 hL n) : ℝ → ℝ) =ᵐ[_] _
        rw [← h1DerivL_apply, h1DerivL_sinModeH1]
        exact (Lp.coeFn_smul (modeFreq L n) (cosModeL2 hL n)).trans
          ((coeFn_cosModeL2 hL n).mono fun _ hx ↦ by simp [hx, cosModeFun]))
      ((Lp.coeFn_smul (-(modeFreq L n ^ 2)) (sinModeL2 hL n)).trans
        ((coeFn_sinModeL2 hL n).mono fun _ hx ↦ by simp [hx, sinModeFun])))

/-- Lift of the `n`-th cosine mode to `SpaceH2 L`. -/
noncomputable def cosModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) : SpaceH2 L :=
  TauCeti.Wkp.mk 0 (cosModeWkp1 hL n)
    (scalarToIterGrad1L L (-(modeFreq L n ^ 2) • cosModeL2 hL n))
    (hasWeakFDerivOn_iterGrad_of_hasDerivAt_ae
      (f := fun x ↦ -(modeFreq L n) * sinModeFun L n x)
      (f' := fun x ↦ -(modeFreq L n ^ 2) * cosModeFun L n x)
      (fun x ↦ ((hasDerivAt_sinModeFun L n x).const_mul (-(modeFreq L n))).congr_deriv (by ring))
      (continuous_const.mul (contDiff_cosModeFun L n (k := 0)).continuous)
      (by
        change (TauCeti.W1p.gradient (cosModeH1 hL n) : ℝ → ℝ) =ᵐ[_] _
        rw [← h1DerivL_apply, h1DerivL_cosModeH1]
        exact (Lp.coeFn_smul (-(modeFreq L n)) (sinModeL2 hL n)).trans
          ((coeFn_sinModeL2 hL n).mono fun _ hx ↦ by simp [hx, sinModeFun]))
      ((Lp.coeFn_smul (-(modeFreq L n ^ 2)) (cosModeL2 hL n)).trans
        ((coeFn_cosModeL2 hL n).mono fun _ hx ↦ by simp [hx, cosModeFun])))

/-- Projection of `sinModeH2 hL n` to `SpaceH1 L`. -/
theorem h2ToH1L_sinModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2ToH1L L (sinModeH2 hL n) = sinModeH1 hL n := by
  rw [h2ToH1L_apply, TauCeti.Wkp.firstOrder_one, sinModeH2,
    TauCeti.Wkp.lowerOrder_mk 0 (sinModeWkp1 hL n)]
  rfl

/-- Projection of `cosModeH2 hL n` to `SpaceH1 L`. -/
theorem h2ToH1L_cosModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2ToH1L L (cosModeH2 hL n) = cosModeH1 hL n := by
  rw [h2ToH1L_apply, TauCeti.Wkp.firstOrder_one, cosModeH2,
    TauCeti.Wkp.lowerOrder_mk 0 (cosModeWkp1 hL n)]
  rfl

/-- `L²` value of `sinModeH2 hL n`. -/
theorem h2ValL_sinModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2ValL L (sinModeH2 hL n) = sinModeL2 hL n := by
  rw [h2ValL_apply, h2ToH1L_sinModeH2, h1ValL_sinModeH1]

/-- `L²` value of `cosModeH2 hL n`. -/
theorem h2ValL_cosModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2ValL L (cosModeH2 hL n) = cosModeL2 hL n := by
  rw [h2ValL_apply, h2ToH1L_cosModeH2, h1ValL_cosModeH1]

/-- First spatial derivative of `sinModeH2 hL n` in `SpaceH1 L`. -/
theorem h2DerivH1L_sinModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2DerivH1L L (sinModeH2 hL n) = modeFreq L n • cosModeH1 hL n := by
  apply TauCeti.W1p.ext_value
  rw [← h1ValL_apply, h1ValL_h2DerivH1L, h2ToH1L_sinModeH2, h1DerivL_sinModeH1,
    ← h1ValL_apply, map_smul, h1ValL_cosModeH1]

/-- First spatial derivative of `cosModeH2 hL n` in `SpaceH1 L`. -/
theorem h2DerivH1L_cosModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2DerivH1L L (cosModeH2 hL n) = -(modeFreq L n) • sinModeH1 hL n := by
  apply TauCeti.W1p.ext_value
  rw [← h1ValL_apply, h1ValL_h2DerivH1L, h2ToH1L_cosModeH2, h1DerivL_cosModeH1,
    ← h1ValL_apply, map_smul, h1ValL_sinModeH1]

/-- Second spatial derivative of `sinModeH2 hL n` in `SpaceL2 L`. -/
theorem h2Deriv2L_sinModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2Deriv2L L (sinModeH2 hL n) = -(modeFreq L n ^ 2) • sinModeL2 hL n := by
  rw [← h1DerivL_h2DerivH1L, h2DerivH1L_sinModeH2, map_smul, h1DerivL_cosModeH1, smul_smul]
  congr 1; ring

/-- Second spatial derivative of `cosModeH2 hL n` in `SpaceL2 L`. -/
theorem h2Deriv2L_cosModeH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    h2Deriv2L L (cosModeH2 hL n) = -(modeFreq L n ^ 2) • cosModeL2 hL n := by
  rw [← h1DerivL_h2DerivH1L, h2DerivH1L_cosModeH2, map_smul, h1DerivL_sinModeH1, smul_smul]
  congr 1; ring

/-- Every `sinModeH2 hL n` belongs to `DirichletH2 L`. -/
theorem sinModeH2_mem_dirichletH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    sinModeH2 hL n ∈ DirichletH2 L := by
  rw [mem_dirichletH2_iff, h2ToH1L_sinModeH2]
  exact sinModeH1_mem_dirichletH1 hL n

/-- Every `cosModeH2 hL n` belongs to `NeumannH2 L`. -/
theorem cosModeH2_mem_neumannH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    cosModeH2 hL n ∈ NeumannH2 L := by
  rw [mem_neumannH2_iff, h2DerivH1L_cosModeH2]
  exact Submodule.smul_mem _ _ (sinModeH1_mem_dirichletH1 hL n)

/-- Every `cosModeH2 hL n` belongs to `MeanZeroNeumannH2 L`. -/
theorem cosModeH2_mem_meanZeroNeumannH2 {L : ℝ} (hL : 0 < L) (n : ℕ) :
    cosModeH2 hL n ∈ MeanZeroNeumannH2 L := by
  rw [mem_meanZeroNeumannH2_iff, h2ToH1L_cosModeH2]
  exact ⟨cosModeH2_mem_neumannH2 hL n, cosModeH1_mem_meanZeroH1 hL n⟩

/-- Explicit norm squared of `sinModeH1 hL n` in `SpaceH1 L`. -/
theorem norm_sinModeH1_sq {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ‖sinModeH1 hL n‖ ^ 2 = 1 + modeFreq L n ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← h1ValL_apply, ← h1DerivL_apply, h1ValL_sinModeH1, h1DerivL_sinModeH1,
    (orthonormal_sinModeL2 hL).1 n, norm_smul, (orthonormal_cosModeL2 hL).1 n,
    Real.norm_eq_abs, mul_one, sq_abs, one_pow]

/-- Explicit norm squared of `cosModeH1 hL n` in `SpaceH1 L`. -/
theorem norm_cosModeH1_sq {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ‖cosModeH1 hL n‖ ^ 2 = 1 + modeFreq L n ^ 2 := by
  rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq,
    ← h1ValL_apply, ← h1DerivL_apply, h1ValL_cosModeH1, h1DerivL_cosModeH1,
    (orthonormal_cosModeL2 hL).1 n, norm_smul, (orthonormal_sinModeL2 hL).1 n,
    Real.norm_eq_abs, abs_neg, mul_one, sq_abs, one_pow]

private lemma norm_scalarToIterGrad1L_le (L : ℝ) (v : SpaceL2 L) :
    ‖scalarToIterGrad1L L v‖ ≤ ‖v‖ := by
  let S := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ContinuousLinearMap.id ℝ ℝ)
  have hS : ‖S‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg zero_le_one (norm_nonneg c))
        fun x ↦ ?_
      simp [S, mul_comm]
  have hcomp : ‖S.compLpL (2 : ℝ≥0∞) (volume.restrict (intervalOpens L : Set ℝ))‖ ≤ 1 :=
    S.norm_compLpL_le.trans hS
  exact ((scalarToIterGrad1L L).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg v) hcomp)

/-- Norm bound `‖sinModeH2 hL n‖² ≤ 1 + λ_n² + λ_n⁴` in `SpaceH2 L`. -/
theorem norm_sinModeH2_sq_le {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ‖sinModeH2 hL n‖ ^ 2 ≤ 1 + modeFreq L n ^ 2 + modeFreq L n ^ 4 := by
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1,
    sinModeH2, TauCeti.Wkp.lowerOrder_mk 0 (sinModeWkp1 hL n),
    TauCeti.Wkp.iteratedGradient_mk 0 (sinModeWkp1 hL n)]
  change ‖sinModeH1 hL n‖ ^ 2 + _ ≤ _
  rw [norm_sinModeH1_sq hL n]
  have hle := norm_scalarToIterGrad1L_le L (-(modeFreq L n ^ 2) • sinModeL2 hL n)
  have hnorm : ‖-(modeFreq L n ^ 2) • sinModeL2 hL n‖ = modeFreq L n ^ 2 := by
    rw [norm_smul, (orthonormal_sinModeL2 hL).1 n, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (sq_nonneg _)]
  have hsq : ‖scalarToIterGrad1L L (-(modeFreq L n ^ 2) • sinModeL2 hL n)‖ ^ 2 ≤
      (modeFreq L n ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle.trans_eq hnorm) 2
  linarith [show (modeFreq L n ^ 2) ^ 2 = modeFreq L n ^ 4 by ring]

/-- Norm bound `‖cosModeH2 hL n‖² ≤ 1 + λ_n² + λ_n⁴` in `SpaceH2 L`. -/
theorem norm_cosModeH2_sq_le {L : ℝ} (hL : 0 < L) (n : ℕ) :
    ‖cosModeH2 hL n‖ ^ 2 ≤ 1 + modeFreq L n ^ 2 + modeFreq L n ^ 4 := by
  rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1,
    cosModeH2, TauCeti.Wkp.lowerOrder_mk 0 (cosModeWkp1 hL n),
    TauCeti.Wkp.iteratedGradient_mk 0 (cosModeWkp1 hL n)]
  change ‖cosModeH1 hL n‖ ^ 2 + _ ≤ _
  rw [norm_cosModeH1_sq hL n]
  have hle := norm_scalarToIterGrad1L_le L (-(modeFreq L n ^ 2) • cosModeL2 hL n)
  have hnorm : ‖-(modeFreq L n ^ 2) • cosModeL2 hL n‖ = modeFreq L n ^ 2 := by
    rw [norm_smul, (orthonormal_cosModeL2 hL).1 n, mul_one, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (sq_nonneg _)]
  have hsq : ‖scalarToIterGrad1L L (-(modeFreq L n ^ 2) • cosModeL2 hL n)‖ ^ 2 ≤
      (modeFreq L n ^ 2) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hle.trans_eq hnorm) 2
  linarith [show (modeFreq L n ^ 2) ^ 2 = modeFreq L n ^ 4 by ring]

/-! ### Integration-by-Parts Fourier Mode Identities and Parseval Summability -/

/-- For `u ∈ DirichletH1 L`, `⟪u_x, cosModeL2 hL n⟫ = λ_n ⟪u, sinModeL2 hL n⟫`. -/
theorem inner_h1DerivL_cosModeL2 {L : ℝ} (hL : 0 < L) {u : SpaceH1 L}
    (hu : u ∈ DirichletH1 L) (n : ℕ) :
    ⟪h1DerivL L u, cosModeL2 hL n⟫_ℝ = modeFreq L n * ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ := by
  have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 hL (cosModeH1 hL n) hu
  rw [h1DerivL_cosModeH1, h1ValL_cosModeH1, inner_smul_left, RCLike.conj_to_real,
    (real_inner_comm (sinModeL2 hL n) (h1ValL L u)).symm,
    (real_inner_comm (cosModeL2 hL n) (h1DerivL L u)).symm] at h
  linarith

/-- For any `v : SpaceH1 L`, `⟪v_x, sinModeL2 hL n⟫ = -λ_n ⟪v, cosModeL2 hL n⟫`. -/
theorem inner_h1DerivL_sinModeL2 {L : ℝ} (hL : 0 < L) (v : SpaceH1 L) (n : ℕ) :
    ⟪h1DerivL L v, sinModeL2 hL n⟫_ℝ = -(modeFreq L n) * ⟪h1ValL L v, cosModeL2 hL n⟫_ℝ := by
  have h := inner_h1Deriv_eq_neg_inner_h1Val_of_mem_dirichletH1 hL v
    (sinModeH1_mem_dirichletH1 hL n)
  rw [h1ValL_sinModeH1, h1DerivL_sinModeH1, inner_smul_right] at h
  linarith

/-- For `u ∈ DirichletH1 L`, `h1DerivL L u` belongs to `MeanZeroL2 L`. -/
theorem h1DerivL_mem_meanZeroL2_of_mem_dirichletH1 {L : ℝ} (hL : 0 < L) {u : SpaceH1 L}
    (hu : u ∈ DirichletH1 L) :
    h1DerivL L u ∈ MeanZeroL2 L := by
  rw [mem_meanZeroL2_iff, h1DerivL_apply, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le]
  exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule hL.le
    (mem_dirichletH1_iff.mp hu)

/-- For `u ∈ DirichletH2 L`, `⟪u_xx, sinModeL2 hL n⟫ = -λ_n² ⟪u, sinModeL2 hL n⟫`. -/
theorem inner_h2Deriv2L_sinModeL2 {L : ℝ} (hL : 0 < L) {u : SpaceH2 L}
    (hu : u ∈ DirichletH2 L) (n : ℕ) :
    ⟪h2Deriv2L L u, sinModeL2 hL n⟫_ℝ =
      -(modeFreq L n ^ 2) * ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ := by
  rw [← h1DerivL_h2DerivH1L, inner_h1DerivL_sinModeL2 hL (h2DerivH1L L u) n,
    h1ValL_h2DerivH1L, inner_h1DerivL_cosModeL2 hL (mem_dirichletH2_iff.mp hu) n, h2ValL_apply]
  ring

/-- For `v ∈ NeumannH2 L`, `⟪v_xx, cosModeL2 hL n⟫ = -λ_n² ⟪v, cosModeL2 hL n⟫`. -/
theorem inner_h2Deriv2L_cosModeL2 {L : ℝ} (hL : 0 < L) {v : SpaceH2 L}
    (hv : v ∈ NeumannH2 L) (n : ℕ) :
    ⟪h2Deriv2L L v, cosModeL2 hL n⟫_ℝ =
      -(modeFreq L n ^ 2) * ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ := by
  rw [← h1DerivL_h2DerivH1L, inner_h1DerivL_cosModeL2 hL (mem_neumannH2_iff.mp hv) n,
    h1ValL_h2DerivH1L, inner_h1DerivL_sinModeL2 hL (h2ToH1L L v) n, h2ValL_apply]
  ring

/-- Parseval identity for `‖u_x‖²` when `u ∈ DirichletH1 L`. -/
theorem hasSum_h1DerivL_sq_of_mem_dirichletH1 {L : ℝ} (hL : 0 < L) {u : SpaceH1 L}
    (hu : u ∈ DirichletH1 L) :
    HasSum (fun n : ℕ ↦ modeFreq L n ^ 2 * ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ ^ 2)
      (‖h1DerivL L u‖ ^ 2) := by
  refine (hasSum_sq_inner_cosModeL2 hL (h1DerivL_mem_meanZeroL2_of_mem_dirichletH1 hL hu)).congr_fun
    fun n ↦ ?_
  rw [inner_h1DerivL_cosModeL2 hL hu n]; ring

/-- Parseval identity for `‖v_x‖²` when `v : SpaceH1 L`. -/
theorem hasSum_h1DerivL_sq_cos {L : ℝ} (hL : 0 < L) (v : SpaceH1 L) :
    HasSum (fun n : ℕ ↦ modeFreq L n ^ 2 * ⟪h1ValL L v, cosModeL2 hL n⟫_ℝ ^ 2)
      (‖h1DerivL L v‖ ^ 2) := by
  have h := (sinHilbertBasis hL).hasSum_inner_mul_inner (h1DerivL L v) (h1DerivL L v)
  rw [real_inner_self_eq_norm_sq] at h
  refine h.congr_fun fun n ↦ ?_
  rw [sinHilbertBasis_apply, (real_inner_comm (sinModeL2 hL n) (h1DerivL L v)).symm,
    inner_h1DerivL_sinModeL2 hL v n]
  ring

/-- Summability of `(1 + λ_n²) ⟪u, sinModeL2 hL n⟫²` for `u ∈ DirichletH1 L`. -/
theorem summable_one_add_modeFreq_sq_sin {L : ℝ} (hL : 0 < L) {u : SpaceH1 L}
    (hu : u ∈ DirichletH1 L) :
    Summable (fun n : ℕ ↦ (1 + modeFreq L n ^ 2) * ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ ^ 2) := by
  have h0 : Summable (fun n : ℕ ↦ ⟪h1ValL L u, sinModeL2 hL n⟫_ℝ ^ 2) := by
    have hs := (sinHilbertBasis hL).summable_inner_mul_inner (h1ValL L u) (h1ValL L u)
    refine hs.congr fun n ↦ ?_
    rw [sinHilbertBasis_apply, (real_inner_comm (sinModeL2 hL n) (h1ValL L u)).symm]; ring
  exact (h0.add (hasSum_h1DerivL_sq_of_mem_dirichletH1 hL hu).summable).congr fun n ↦ by ring

/-- Summability of `(1 + λ_n²) ⟪v, cosModeL2 hL n⟫²` for `v ∈ MeanZeroH1 L`. -/
theorem summable_one_add_modeFreq_sq_cos {L : ℝ} (hL : 0 < L) {v : SpaceH1 L}
    (hv : v ∈ MeanZeroH1 L) :
    Summable (fun n : ℕ ↦ (1 + modeFreq L n ^ 2) * ⟪h1ValL L v, cosModeL2 hL n⟫_ℝ ^ 2) := by
  have h0 := (hasSum_sq_inner_cosModeL2 hL (mem_meanZeroH1_iff.mp hv)).summable
  exact (h0.add (hasSum_h1DerivL_sq_cos hL v).summable).congr fun n ↦ by ring

/-- Summability of `(1 + λ_n⁴) ⟪u, sinModeL2 hL n⟫²` for `u ∈ DirichletH2 L`. -/
theorem summable_one_add_modeFreq_pow4_sin {L : ℝ} (hL : 0 < L) {u : SpaceH2 L}
    (hu : u ∈ DirichletH2 L) :
    Summable (fun n : ℕ ↦ (1 + modeFreq L n ^ 4) * ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ ^ 2) := by
  have h0 : Summable (fun n : ℕ ↦ ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ ^ 2) := by
    have hs := (sinHilbertBasis hL).summable_inner_mul_inner (h2ValL L u) (h2ValL L u)
    refine hs.congr fun n ↦ ?_
    rw [sinHilbertBasis_apply, (real_inner_comm (sinModeL2 hL n) (h2ValL L u)).symm]; ring
  have h4 : Summable (fun n : ℕ ↦ modeFreq L n ^ 4 * ⟪h2ValL L u, sinModeL2 hL n⟫_ℝ ^ 2) := by
    have hd := (sinHilbertBasis hL).summable_inner_mul_inner (h2Deriv2L L u) (h2Deriv2L L u)
    refine hd.congr fun n ↦ ?_
    rw [sinHilbertBasis_apply, (real_inner_comm (sinModeL2 hL n) (h2Deriv2L L u)).symm,
      inner_h2Deriv2L_sinModeL2 hL hu n]
    ring
  exact (h0.add h4).congr fun n ↦ by ring

/-- Summability of `(1 + λ_n⁴) ⟪v, cosModeL2 hL n⟫²` for `v ∈ MeanZeroNeumannH2 L`. -/
theorem summable_one_add_modeFreq_pow4_cos {L : ℝ} (hL : 0 < L) {v : SpaceH2 L}
    (hv : v ∈ MeanZeroNeumannH2 L) :
    Summable (fun n : ℕ ↦ (1 + modeFreq L n ^ 4) * ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ ^ 2) := by
  obtain ⟨hvn, hvm⟩ := mem_meanZeroNeumannH2_iff.mp hv
  have h0 : Summable (fun n : ℕ ↦ ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ ^ 2) :=
    (hasSum_sq_inner_cosModeL2 hL (mem_meanZeroH1_iff.mp hvm)).summable.congr fun _ ↦
      by rw [h2ValL_apply]
  have hd_mz : h2Deriv2L L v ∈ MeanZeroL2 L := by
    rw [← h1DerivL_h2DerivH1L]
    exact h1DerivL_mem_meanZeroL2_of_mem_dirichletH1 hL (mem_neumannH2_iff.mp hvn)
  have h4 : Summable (fun n : ℕ ↦ modeFreq L n ^ 4 * ⟪h2ValL L v, cosModeL2 hL n⟫_ℝ ^ 2) := by
    refine (hasSum_sq_inner_cosModeL2 hL hd_mz).summable.congr fun n ↦ ?_
    rw [inner_h2Deriv2L_cosModeL2 hL hvn n]; ring
  exact (h0.add h4).congr fun n ↦ by ring

end Papers.arxiv_2102_12590
end
