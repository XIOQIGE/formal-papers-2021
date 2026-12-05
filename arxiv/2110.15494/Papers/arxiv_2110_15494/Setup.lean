module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William W Symes, "Error bounds for extended
   source inversion applied to an acoustic transmission inverse problem", arXiv:2110.15494,
   https://arxiv.org/abs/2110.15494, DOI: https://doi.org/10.1088/1361-6420/ac8cac. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.MeasureTheory.Function.Lp.CastMeasure
public import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import TauCeti.MeasureTheory.Function.Lp.Indicator
public import TauCeti.MeasureTheory.Function.Lp.Translation
import Mathlib.MeasureTheory.Group.Integral

/-!
# Extended Source Inversion Setup (`arXiv:2110.15494`)

Formalization of the function spaces, support cutoffs, acoustic transmission forward modeling
operator, Hilbert-space adjoint, full-record coercivity condition, inverse problem formulation,
extended penalty objective, Variable Projection reduction, and ramp annihilator multiplier for
the 1D acoustic transmission inverse problem in William W. Symes, *Error Bounds for Extended
Source Inversion applied to an Acoustic Transmission Inverse Problem* (`arXiv:2110.15494`).

## Main declarations

- **Wavelet support subspace & cutoffs**: `waveletSuppSubmodule`, `intervalCutoffL`,
  `waveletCutoffL`, `dataIntervalCutoffL`, `isClosed_waveletSuppSubmodule`,
  `waveletSuppSubmodule_mono`, `norm_sq_eq_norm_waveletCutoffL_sq_add`.
- **Forward modeling operator & adjoint**: `forwardOp`, `restrictedForwardOp`,
  `opNorm_forwardOp_eq`, `forwardOp_intervalCutoffL`, `forwardAdjointOp`,
  `forwardAdjointOp_eq_adjoint`, `forwardAdjointOp_comp_forwardOp`,
  `inner_forwardOp_eq_zero_of_disjoint`.
- **Full-record condition & coercivity**: `FullRecordCondition`,
  `Icc_neg_lamMax_subset_shift_of_fullRecordCondition`,
  `norm_restrictedForwardOp_eq_of_fullRecordCondition`,
  `coercive_norm_restrictedForwardOp_of_fullRecordCondition`,
  `coercive_restrictedForwardOp_of_fullRecordCondition`,
  `injective_restrictedForwardOp_of_fullRecordCondition`.
- **Penalty operator, objectives & ramp annihilator**: `multOp`, `IsInverseProblemSolution`,
  `relError`, `extPenalty`, `extObj`, `vpmObj`, `isInverseProblemSolution_iff_relError_le`,
  `tauCutoff`, `rampFun`, `rampLInfty`, `Icc_shift_subset_neg_tauCutoff_tauCutoff`,
  `rampFun_eq_abs_of_abs_le`.

## Source correspondence

`paper.ltx`:
- `\label{eqn:mod}` (lines 194–197): `forwardOp`, `coeFn_forwardOp`.
- `\label{eqn:mapprop}` (lines 218–222): `opNorm_forwardOp_eq`.
- `\label{eqn:probstat0}` (lines 243–250): `IsInverseProblemSolution`.
- `\label{eqn:redms}`, `\label{eqn:probstat1}` (lines 252–262): `relError`,
  `isInverseProblemSolution_iff_relError_le`.
- `\label{thm:fullrec}`, `\label{eqn:fullrec}` (lines 295–305): `FullRecordCondition`,
  `norm_restrictedForwardOp_eq_of_fullRecordCondition`,
  `coercive_norm_restrictedForwardOp_of_fullRecordCondition`,
  `coercive_restrictedForwardOp_of_fullRecordCondition`,
  `injective_restrictedForwardOp_of_fullRecordCondition`.
- `\label{eqn:zeroinc}` (lines 307–313, corrected):
  `Icc_neg_lamMax_subset_shift_of_fullRecordCondition`.
- `\label{eqn:ortho}` (lines 344–347): `inner_forwardOp_eq_zero_of_disjoint`.
- `\label{eqn:annmult}` (lines 385–388): `multOp`, `coeFn_multOp`.
- `\label{eqn:edef}`, `\label{eqn:redexp}`
  (lines 393–409): `relError`, `extPenalty`, `extObj`, `vpmObj`.
- `\label{eqn:tran}`, `\label{eqn:unit}` (lines 422–441): `forwardAdjointOp`,
  `coeFn_forwardAdjointOp`, `forwardAdjointOp_eq_adjoint`, `forwardAdjointOp_comp_forwardOp`,
  `coeFn_forwardAdjointOp_comp_forwardOp`.
- `\label{eqn:ann}`, `\label{eqn:taudef}` (lines 699–709): `rampFun`, `rampLInfty`, `tauCutoff`,
  `Icc_shift_subset_neg_tauCutoff_tauCutoff`, `rampFun_eq_abs_of_abs_le`.
- Interval-cutoff commutation (lines 1147–1150): `forwardOp_intervalCutoffL`.

## Formalization Notes

- `paper.ltx`, line 310: printed as
  `[-\lambda_{\rm max}, -\lambda_{\rm max}] \subset [t_{\rm min} - mr, t_{\rm max} - mr]`,
  a typo for `[-\lambda_{\rm max}, \lambda_{\rm max}] \subset [t_{\rm min} - mr, t_{\rm max} - mr]`.
  Formalized in corrected form in `Icc_neg_lamMax_subset_shift_of_fullRecordCondition`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_15494

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. General `L∞` Multiplier and Indicator-Cutoff Helpers -/

private def lpMultOp (μ : Measure ℝ) (a : Lp ℝ ⊤ μ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 a

private theorem coeFn_lpMultOp (μ : Measure ℝ) (a : Lp ℝ ⊤ μ) (w : Lp ℝ 2 μ) :
    (lpMultOp μ a w : ℝ → ℝ) =ᵐ[μ] fun t ↦ a t * w t := by
  simpa only [lpMultOp, ContinuousLinearMap.holderL_apply_apply,
    ContinuousLinearMap.mul_apply'] using
    (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) a w

private theorem norm_lpMultOp_apply_le (μ : Measure ℝ) (a : Lp ℝ ⊤ μ) (w : Lp ℝ 2 μ) :
    ‖lpMultOp μ a w‖ ≤ ‖a‖ * ‖w‖ := by
  have h := (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 2) a w
  have hmul : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ (1 : ℝ) :=
    ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  calc
    ‖lpMultOp μ a w‖ ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ * ‖a‖ * ‖w‖ := h
    _ ≤ 1 * ‖a‖ * ‖w‖ := by gcongr
    _ = ‖a‖ * ‖w‖ := by ring

private theorem inner_lpMultOp_left_eq_right (μ : Measure ℝ) (a : Lp ℝ ⊤ μ)
    (u v : Lp ℝ 2 μ) :
    ⟪lpMultOp μ a u, v⟫_ℝ = ⟪u, lpMultOp μ a v⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_lpMultOp μ a u, coeFn_lpMultOp μ a v] with t hu hv
  simp only [RCLike.inner_apply, conj_trivial, hu, hv]
  ring

private theorem adjoint_lpMultOp (μ : Measure ℝ) (a : Lp ℝ ⊤ μ) :
    ContinuousLinearMap.adjoint (lpMultOp μ a) = lpMultOp μ a :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u v ↦
    inner_lpMultOp_left_eq_right μ a u v).symm

private def lpIndicatorCutoff (μ : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  lpMultOp μ (TauCeti.linftyIndicator μ s hs)

private theorem coeFn_lpIndicatorCutoff (μ : Measure ℝ) (s : Set ℝ) (hs : MeasurableSet s)
    (w : Lp ℝ 2 μ) :
    (lpIndicatorCutoff μ s hs w : ℝ → ℝ) =ᵐ[μ] s.indicator w := by
  dsimp only [lpIndicatorCutoff]
  filter_upwards [coeFn_lpMultOp μ (TauCeti.linftyIndicator μ s hs) w,
    TauCeti.coeFn_linftyIndicator (μ := μ) hs] with t ht hind
  rw [ht, hind]
  by_cases hts : t ∈ s <;> simp [hts]

private theorem norm_lpIndicatorCutoff_apply_le (μ : Measure ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (w : Lp ℝ 2 μ) :
    ‖lpIndicatorCutoff μ s hs w‖ ≤ ‖w‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_lpIndicatorCutoff μ s hs w] with t ht
  rw [ht, Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hts : t ∈ s <;> simp [hts]

private theorem lpIndicatorCutoff_idempotent (μ : Measure ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (w : Lp ℝ 2 μ) :
    lpIndicatorCutoff μ s hs (lpIndicatorCutoff μ s hs w) = lpIndicatorCutoff μ s hs w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_lpIndicatorCutoff μ s hs (lpIndicatorCutoff μ s hs w),
    coeFn_lpIndicatorCutoff μ s hs w] with t h₁ h₂
  rw [h₁]
  by_cases hts : t ∈ s <;> simp [hts, h₂]

private theorem norm_sq_eq_norm_lpIndicatorCutoff_sq_add (μ : Measure ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (w : Lp ℝ 2 μ) :
    ‖w‖ ^ 2 = ‖lpIndicatorCutoff μ s hs w‖ ^ 2 + ‖w - lpIndicatorCutoff μ s hs w‖ ^ 2 := by
  have horth : ⟪lpIndicatorCutoff μ s hs w, w - lpIndicatorCutoff μ s hs w⟫_ℝ = 0 := by
    rw [lpIndicatorCutoff, inner_lpMultOp_left_eq_right, ← lpIndicatorCutoff, map_sub,
      lpIndicatorCutoff_idempotent, sub_self, inner_zero_right]
  have hsum : lpIndicatorCutoff μ s hs w + (w - lpIndicatorCutoff μ s hs w) = w :=
    add_sub_cancel _ _
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  rw [hsum] at hpyth
  simpa only [sq] using hpyth

/-! ### 2. Wavelet Support Subspace (`W_λ`) and Cutoff Operators (`E_λ`, `1_[a,b]`) -/

/-- The closed subspace `W_λ ⊆ L²(ℝ)` of wavelets supported almost everywhere in `[-λ, λ]`. -/
def waveletSuppSubmodule (lam : ℝ) : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) where
  carrier := {w | ∀ᵐ t ∂volume, t ∉ Set.Icc (-lam) lam → w t = 0}
  zero_mem' := (Lp.coeFn_zero ℝ 2 volume).mono fun _ ht _ ↦ ht
  add_mem' {u v} hu hv := by
    change ∀ᵐ t ∂volume, t ∉ Set.Icc (-lam) lam → u t = 0 at hu
    change ∀ᵐ t ∂volume, t ∉ Set.Icc (-lam) lam → v t = 0 at hv
    change ∀ᵐ t ∂volume, t ∉ Set.Icc (-lam) lam → (u + v : Lp ℝ 2 (volume : Measure ℝ)) t = 0
    filter_upwards [Lp.coeFn_add u v, hu, hv] with t hadd htu htv ht
    rw [hadd, Pi.add_apply, htu ht, htv ht, add_zero]
  smul_mem' c {u} hu := by
    change ∀ᵐ t ∂volume, t ∉ Set.Icc (-lam) lam → u t = 0 at hu
    change ∀ᵐ t ∂volume, t ∉ Set.Icc (-lam) lam → (c • u : Lp ℝ 2 (volume : Measure ℝ)) t = 0
    filter_upwards [Lp.coeFn_smul c u, hu] with t hsmul htu ht
    rw [hsmul, Pi.smul_apply, smul_eq_mul, htu ht, mul_zero]

@[simp]
theorem mem_waveletSuppSubmodule_iff {lam : ℝ} {w : Lp ℝ 2 (volume : Measure ℝ)} :
    w ∈ waveletSuppSubmodule lam ↔ ∀ᵐ t ∂volume, t ∉ Set.Icc (-lam) lam → w t = 0 := by rfl

/-- A wavelet whose nonzero values lie almost everywhere in `[-λ, λ]` belongs to `W_λ`. -/
theorem mem_waveletSuppSubmodule_of_mem_Icc {lam : ℝ} {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : ∀ᵐ t ∂volume, w t ≠ 0 → t ∈ Set.Icc (-lam) lam) :
    w ∈ waveletSuppSubmodule lam :=
  mem_waveletSuppSubmodule_iff.2 <| hw.mono fun _ ht hnot ↦ not_not.1 fun hne ↦ hnot (ht hne)

/-- The `L²` class of a function supported in `[-λ, λ]` via `Set.indicator` lies in `W_λ`. -/
theorem mem_waveletSuppSubmodule_toLp_indicator {lam : ℝ} {f : ℝ → ℝ}
    (hf : MemLp ((Set.Icc (-lam) lam).indicator f) 2 (volume : Measure ℝ)) :
    hf.toLp ((Set.Icc (-lam) lam).indicator f) ∈ waveletSuppSubmodule lam := by
  rw [mem_waveletSuppSubmodule_iff]
  filter_upwards [hf.coeFn_toLp] with t ht hnot
  rw [ht, Set.indicator_of_notMem hnot]

/-- A constant indicator on a measurable subset `s ⊆ [-λ, λ]` of finite measure lies in `W_λ`. -/
theorem mem_waveletSuppSubmodule_indicatorConstLp {lam : ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hμs : (volume : Measure ℝ) s ≠ ∞) (hsl : s ⊆ Set.Icc (-lam) lam)
    (c : ℝ) :
    indicatorConstLp 2 hs hμs c ∈ waveletSuppSubmodule lam := by
  rw [mem_waveletSuppSubmodule_iff]
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := c)] with t ht hnot
  rw [ht, Set.indicator_of_notMem (fun hts ↦ hnot (hsl hts))]

/-- Monotonicity of `W_λ` in the support radius `λ`. -/
theorem waveletSuppSubmodule_mono {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    waveletSuppSubmodule lam₁ ≤ waveletSuppSubmodule lam₂ := by
  intro w hw
  rw [mem_waveletSuppSubmodule_iff] at hw ⊢
  exact hw.mono fun t ht hnot ↦
    ht fun ht₁ ↦ hnot (Set.Icc_subset_Icc (neg_le_neg h) h ht₁)

/-- Pointwise multiplication by `1_[a, b]` on the ambient wavelet space `L²(ℝ)`. -/
def intervalCutoffL (a b : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ 2 2
    (TauCeti.linftyIndicator (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc)

theorem intervalCutoffL_def (a b : ℝ) :
    intervalCutoffL a b = (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ 2 2
      (TauCeti.linftyIndicator (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc) := by rfl

theorem coeFn_intervalCutoffL (a b : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (intervalCutoffL a b w : ℝ → ℝ) =ᵐ[volume] (Set.Icc a b).indicator w :=
  coeFn_lpIndicatorCutoff (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc w

/-- `intervalCutoffL a b` is non-expansive on `L²(ℝ)`. -/
theorem norm_intervalCutoffL_apply_le (a b : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖intervalCutoffL a b w‖ ≤ ‖w‖ :=
  norm_lpIndicatorCutoff_apply_le (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc w

@[simp]
theorem intervalCutoffL_idempotent (a b : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    intervalCutoffL a b (intervalCutoffL a b w) = intervalCutoffL a b w :=
  lpIndicatorCutoff_idempotent (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc w

/-- `intervalCutoffL a b` is symmetric with respect to the `L²(ℝ)` inner product. -/
theorem inner_intervalCutoffL_left_eq_right (a b : ℝ) (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪intervalCutoffL a b u, v⟫_ℝ = ⟪u, intervalCutoffL a b v⟫_ℝ :=
  inner_lpMultOp_left_eq_right (volume : Measure ℝ)
    (TauCeti.linftyIndicator (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc) u v

@[simp]
theorem adjoint_intervalCutoffL (a b : ℝ) :
    ContinuousLinearMap.adjoint (intervalCutoffL a b) = intervalCutoffL a b :=
  adjoint_lpMultOp (volume : Measure ℝ)
    (TauCeti.linftyIndicator (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc)

/-- Orthogonal Pythagorean decomposition on `L²(ℝ)` for `intervalCutoffL a b`. -/
theorem norm_sq_eq_norm_intervalCutoffL_sq_add (a b : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖w‖ ^ 2 = ‖intervalCutoffL a b w‖ ^ 2 + ‖w - intervalCutoffL a b w‖ ^ 2 :=
  norm_sq_eq_norm_lpIndicatorCutoff_sq_add (volume : Measure ℝ) (Set.Icc a b) measurableSet_Icc w

/-- Orthogonal projection `E_λ = 1_{[-λ, λ]}` from `L²(ℝ)` onto `W_λ`. -/
def waveletCutoffL (lam : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  intervalCutoffL (-lam) lam

theorem waveletCutoffL_def (lam : ℝ) : waveletCutoffL lam = intervalCutoffL (-lam) lam := by rfl

theorem coeFn_waveletCutoffL (lam : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (waveletCutoffL lam w : ℝ → ℝ) =ᵐ[volume] (Set.Icc (-lam) lam).indicator w :=
  coeFn_intervalCutoffL (-lam) lam w

/-- The cutoff `E_λ w` always lies in `W_λ`. -/
theorem waveletCutoffL_mem_waveletSuppSubmodule (lam : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    waveletCutoffL lam w ∈ waveletSuppSubmodule lam := by
  rw [mem_waveletSuppSubmodule_iff]
  filter_upwards [coeFn_waveletCutoffL lam w] with t ht hnot
  rw [ht, Set.indicator_of_notMem hnot]

/-- Elements of `W_λ` are fixed by `E_λ`. -/
theorem waveletCutoffL_eq_self_of_mem {lam : ℝ} {w : Lp ℝ 2 (volume : Measure ℝ)}
    (hw : w ∈ waveletSuppSubmodule lam) :
    waveletCutoffL lam w = w := by
  refine Lp.ext ?_
  rw [mem_waveletSuppSubmodule_iff] at hw
  filter_upwards [coeFn_waveletCutoffL lam w, hw] with t ht hzero
  rw [ht]
  by_cases hmem : t ∈ Set.Icc (-lam) lam
  · exact Set.indicator_of_mem hmem _
  · rw [Set.indicator_of_notMem hmem, hzero hmem]

/-- `W_λ` is closed in `L²(ℝ)`. -/
theorem isClosed_waveletSuppSubmodule (lam : ℝ) :
    IsClosed (waveletSuppSubmodule lam : Set (Lp ℝ 2 (volume : Measure ℝ))) := by
  have heq : (waveletSuppSubmodule lam : Set (Lp ℝ 2 (volume : Measure ℝ))) =
      {w | waveletCutoffL lam w = w} := by
    ext w
    exact ⟨fun hw ↦ waveletCutoffL_eq_self_of_mem hw,
      fun hw ↦ hw ▸ waveletCutoffL_mem_waveletSuppSubmodule lam w⟩
  rw [heq]
  exact isClosed_eq (waveletCutoffL lam).continuous continuous_id

/-- `waveletCutoffL lam` is non-expansive on `L²(ℝ)`. -/
theorem norm_waveletCutoffL_apply_le (lam : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖waveletCutoffL lam w‖ ≤ ‖w‖ :=
  norm_intervalCutoffL_apply_le (-lam) lam w

@[simp]
theorem waveletCutoffL_idempotent (lam : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    waveletCutoffL lam (waveletCutoffL lam w) = waveletCutoffL lam w :=
  intervalCutoffL_idempotent (-lam) lam w

@[simp]
theorem adjoint_waveletCutoffL (lam : ℝ) :
    ContinuousLinearMap.adjoint (waveletCutoffL lam) = waveletCutoffL lam :=
  adjoint_intervalCutoffL (-lam) lam

/-- Orthogonal Pythagorean decomposition `‖w‖² = ‖E_λ w‖² + ‖w - E_λ w‖²`. -/
theorem norm_sq_eq_norm_waveletCutoffL_sq_add (lam : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖w‖ ^ 2 = ‖waveletCutoffL lam w‖ ^ 2 + ‖w - waveletCutoffL lam w‖ ^ 2 :=
  norm_sq_eq_norm_intervalCutoffL_sq_add (-lam) lam w

/-- Pointwise multiplication by `1_[a, b]` on the data space `D = L²([tMin, tMax])`. -/
def dataIntervalCutoffL (tMin tMax a b : ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))
    ⊤ 2 2 (TauCeti.linftyIndicator ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))
      (Set.Icc a b) measurableSet_Icc)

theorem dataIntervalCutoffL_def (tMin tMax a b : ℝ) :
    dataIntervalCutoffL tMin tMax a b =
      (ContinuousLinearMap.mul ℝ ℝ).holderL ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))
        ⊤ 2 2 (TauCeti.linftyIndicator ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))
          (Set.Icc a b) measurableSet_Icc) := by rfl

theorem coeFn_dataIntervalCutoffL (tMin tMax a b : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (dataIntervalCutoffL tMin tMax a b d : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
      (Set.Icc a b).indicator d :=
  coeFn_lpIndicatorCutoff ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))
    (Set.Icc a b) measurableSet_Icc d

/-- `dataIntervalCutoffL` is non-expansive on `L²([tMin, tMax])`. -/
theorem norm_dataIntervalCutoffL_apply_le (tMin tMax a b : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ‖dataIntervalCutoffL tMin tMax a b d‖ ≤ ‖d‖ :=
  norm_lpIndicatorCutoff_apply_le ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))
    (Set.Icc a b) measurableSet_Icc d

/-- Orthogonal Pythagorean decomposition on the data space `D` for `dataIntervalCutoffL`. -/
theorem norm_sq_data_eq_norm_cutoff_sq_add (tMin tMax a b : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ‖d‖ ^ 2 =
      ‖dataIntervalCutoffL tMin tMax a b d‖ ^ 2 +
        ‖d - dataIntervalCutoffL tMin tMax a b d‖ ^ 2 :=
  norm_sq_eq_norm_lpIndicatorCutoff_sq_add
    ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) (Set.Icc a b) measurableSet_Icc d

/-! ### 3. Forward Modeling Operator `F[m]`, Restricted Operator `F_λ[m]`, and Adjoint `F[m]^T` -/

/-- Forward acoustic transmission operator `F[m] : L²(ℝ) → L²([tMin, tMax])`, sending
`w ↦ (t ↦ (4πr)⁻¹ w(t - mr))`. -/
def forwardOp (tMin tMax r m : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) :=
  (4 * Real.pi * r)⁻¹ •
    (LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax)).comp
      (Measure.translateLp (volume : Measure ℝ) 2 (-(m * r))).toLinearIsometry.toContinuousLinearMap

theorem forwardOp_def (tMin tMax r m : ℝ) :
    forwardOp tMin tMax r m =
      (4 * Real.pi * r)⁻¹ •
        (LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax)).comp
          (Measure.translateLp (volume : Measure ℝ) 2
            (-(m * r))).toLinearIsometry.toContinuousLinearMap := by rfl

/-- Pointwise a.e. formula for `F[m]w` on `[tMin, tMax]`. -/
theorem coeFn_forwardOp (tMin tMax r m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (forwardOp tMin tMax r m w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
      fun t ↦ (4 * Real.pi * r)⁻¹ * w (t - m * r) := by
  let tr := Measure.translateLp (volume : Measure ℝ) 2 (-(m * r)) w
  let res := LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax) tr
  have hsmul : (forwardOp tMin tMax r m w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
      ((4 * Real.pi * r)⁻¹ • ⇑res) :=
    Lp.coeFn_smul (4 * Real.pi * r)⁻¹ res
  have hres : (res : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)] ⇑tr :=
    LpToLpRestrictCLM_coeFn ℝ (Set.Icc tMin tMax) tr
  have htr : (tr : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)] fun t ↦ w (t - m * r) := by
    refine (ae_restrict_of_ae (Measure.coeFn_translateLp (-(m * r)) w)).mono fun t ht ↦ ?_
    simpa only [Function.comp_apply, ← sub_eq_add_neg] using ht
  filter_upwards [hsmul, hres, htr] with t h1 h2 h3
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3]

/-- Upper bound `‖F[m]w‖ ≤ |(4πr)⁻¹| * ‖w‖` valid for all parameters. -/
theorem norm_forwardOp_apply_le (tMin tMax r m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖forwardOp tMin tMax r m w‖ ≤ |(4 * Real.pi * r)⁻¹| * ‖w‖ := by
  have htr : ‖Measure.translateLp (volume : Measure ℝ) 2 (-(m * r)) w‖ = ‖w‖ :=
    (Measure.translateLp (volume : Measure ℝ) 2 (-(m * r))).norm_map w
  have hres :
      ‖LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax)
          (Measure.translateLp (volume : Measure ℝ) 2 (-(m * r)) w)‖ ≤
        ‖Measure.translateLp (volume : Measure ℝ) 2 (-(m * r)) w‖ :=
    norm_Lp_toLp_restrict_le (Set.Icc tMin tMax) _
  calc
    ‖forwardOp tMin tMax r m w‖ =
        ‖(4 * Real.pi * r)⁻¹‖ *
          ‖LpToLpRestrictCLM ℝ ℝ ℝ (volume : Measure ℝ) 2 (Set.Icc tMin tMax)
            (Measure.translateLp (volume : Measure ℝ) 2 (-(m * r)) w)‖ := by
      simp only [forwardOp_def, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        norm_smul]
    _ ≤ |(4 * Real.pi * r)⁻¹| * ‖w‖ := by
      rw [Real.norm_eq_abs]
      gcongr
      exact hres.trans_eq htr

/-- Operator norm identity `‖F[m]‖ = (4πr)⁻¹` for positive distance `r` and nontrivial
recording window `tMin < tMax`. -/
theorem opNorm_forwardOp_eq {tMin tMax r : ℝ} (hr : 0 < r) (ht : tMin < tMax) (m : ℝ) :
    ‖forwardOp tMin tMax r m‖ = (4 * Real.pi * r)⁻¹ := by
  have hc_nonneg : 0 ≤ (4 * Real.pi * r)⁻¹ := by positivity
  refine ContinuousLinearMap.opNorm_eq_of_bounds hc_nonneg (fun w ↦ ?_) fun N hN hbound ↦ ?_
  · exact (norm_forwardOp_apply_le tMin tMax r m w).trans_eq (by rw [abs_of_nonneg hc_nonneg])
  · let s : Set ℝ := Set.Icc (tMin - m * r) (tMax - m * r)
    have hμs : (volume : Measure ℝ) s ≠ ∞ := by simp [s, Real.volume_Icc]
    let w : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 measurableSet_Icc hμs (1 : ℝ)
    have hμs_pos : 0 < (volume : Measure ℝ).real s := by
      rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      linarith
    have hw_pos : 0 < ‖w‖ := by
      rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul]
      exact Real.rpow_pos_of_pos hμs_pos _
    have hshift :
        (fun t ↦ w (t - m * r)) =ᵐ[volume.restrict (Set.Icc tMin tMax)] fun _ ↦ (1 : ℝ) := by
      have hae : (fun t ↦ w (t + -(m * r))) =ᵐ[volume]
          fun t ↦ s.indicator (fun _ ↦ (1 : ℝ)) (t + -(m * r)) :=
        (measurePreserving_add_right (volume : Measure ℝ)
          (-(m * r))).quasiMeasurePreserving.ae_eq_comp
          (indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
            (hs := measurableSet_Icc) (hμs := hμs) (c := (1 : ℝ)))
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_Icc] with t ht htm
      have hts : t + -(m * r) ∈ s := ⟨by linarith [htm.1], by linarith [htm.2]⟩
      rw [sub_eq_add_neg, ht, Set.indicator_of_mem hts]
    have hFw_ae :
        (forwardOp tMin tMax r m w : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc tMin tMax)]
          fun _ ↦ (4 * Real.pi * r)⁻¹ := by
      filter_upwards [coeFn_forwardOp tMin tMax r m w, hshift] with t hf hs
      rw [hf, hs, mul_one]
    have hFw_sq : ‖forwardOp tMin tMax r m w‖ ^ 2 = ((4 * Real.pi * r)⁻¹ * ‖w‖) ^ 2 := by
      have hnorm_ae : (fun t ↦ ‖(forwardOp tMin tMax r m w : ℝ → ℝ) t‖ ^ 2) =ᵐ[
            volume.restrict (Set.Icc tMin tMax)]
          fun _ ↦ (4 * Real.pi * r)⁻¹ ^ 2 :=
        hFw_ae.mono fun t hft ↦ by
          dsimp only
          rw [hft, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
      have hpow : ((tMax - m * r - (tMin - m * r)) ^ (2 : ℝ)⁻¹) ^ (2 : ℕ) = tMax - tMin := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [← Lp.integral_norm_sq_eq_norm_sq, integral_congr_ae hnorm_ae, integral_const,
        measureReal_restrict_apply_univ, smul_eq_mul,
        norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
        ENNReal.toReal_ofNat, one_div, measureReal_def, Real.volume_Icc,
        measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
        ENNReal.toReal_ofReal (by linarith), mul_pow, hpow]
      ring
    have hFw_eq : ‖forwardOp tMin tMax r m w‖ = (4 * Real.pi * r)⁻¹ * ‖w‖ :=
      le_antisymm ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc_nonneg hw_pos.le)).1 hFw_sq.le)
        ((sq_le_sq₀ (mul_nonneg hc_nonneg hw_pos.le) (norm_nonneg _)).1 hFw_sq.ge)
    exact le_of_mul_le_mul_right (hFw_eq.symm.trans_le (hbound w)) hw_pos

/-- Commutation of `F[m]` with interval support cutoffs:
`F[m](1_{[t₁, t₂]} w) = 1_{[t₁ + mr, t₂ + mr]} F[m] w`. -/
theorem forwardOp_intervalCutoffL (tMin tMax r m t₁ t₂ : ℝ)
    (w : Lp ℝ 2 (volume : Measure ℝ)) :
    forwardOp tMin tMax r m (intervalCutoffL t₁ t₂ w) =
      dataIntervalCutoffL tMin tMax (t₁ + m * r) (t₂ + m * r) (forwardOp tMin tMax r m w) := by
  refine Lp.ext ?_
  have hcut : (fun t ↦ (intervalCutoffL t₁ t₂ w : ℝ → ℝ) (t - m * r)) =ᵐ[
        volume.restrict (Set.Icc tMin tMax)]
      fun t ↦ (Set.Icc t₁ t₂).indicator w (t - m * r) := by
    have hae : (fun t ↦ (intervalCutoffL t₁ t₂ w : ℝ → ℝ) (t - m * r)) =ᵐ[volume]
        fun t ↦ (Set.Icc t₁ t₂).indicator w (t - m * r) := by
      simpa only [sub_eq_add_neg, Function.comp_def] using
        (measurePreserving_add_right (volume : Measure ℝ)
          (-(m * r))).quasiMeasurePreserving.ae_eq_comp (coeFn_intervalCutoffL t₁ t₂ w)
    exact ae_restrict_of_ae hae
  filter_upwards [coeFn_forwardOp tMin tMax r m (intervalCutoffL t₁ t₂ w), hcut,
    coeFn_dataIntervalCutoffL tMin tMax (t₁ + m * r) (t₂ + m * r) (forwardOp tMin tMax r m w),
    coeFn_forwardOp tMin tMax r m w] with t h1 h2 h3 h4
  rw [h1, h2, h3]
  by_cases htm : t ∈ Set.Icc (t₁ + m * r) (t₂ + m * r)
  · have ht' : t - m * r ∈ Set.Icc t₁ t₂ := ⟨by linarith [htm.1], by linarith [htm.2]⟩
    rw [Set.indicator_of_mem htm, Set.indicator_of_mem ht', h4]
  · have ht' : t - m * r ∉ Set.Icc t₁ t₂ := fun hs ↦ htm ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [Set.indicator_of_notMem htm, Set.indicator_of_notMem ht', mul_zero]

/-- Commutation of `F[m]` with `E_λ`: `F[m](E_λ w) = 1_{[-λ + mr, λ + mr]} F[m] w`. -/
theorem forwardOp_waveletCutoffL (tMin tMax r m lam : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    forwardOp tMin tMax r m (waveletCutoffL lam w) =
      dataIntervalCutoffL tMin tMax (-lam + m * r) (lam + m * r) (forwardOp tMin tMax r m w) :=
  forwardOp_intervalCutoffL tMin tMax r m (-lam) lam w

/-- Restricted forward operator `F_λ[m] : W_λ → L²([tMin, tMax])`. -/
def restrictedForwardOp (tMin tMax r lam m : ℝ) :
    waveletSuppSubmodule lam →L[ℝ]
      Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) :=
  (forwardOp tMin tMax r m).comp (waveletSuppSubmodule lam).subtypeL

theorem restrictedForwardOp_def (tMin tMax r lam m : ℝ) :
    restrictedForwardOp tMin tMax r lam m =
      (forwardOp tMin tMax r m).comp (waveletSuppSubmodule lam).subtypeL := by rfl

@[simp]
theorem restrictedForwardOp_apply (tMin tMax r lam m : ℝ) (w : waveletSuppSubmodule lam) :
    restrictedForwardOp tMin tMax r lam m w = forwardOp tMin tMax r m w := by rfl

/-- Hilbert-space adjoint candidate `F[m]^T : L²([tMin, tMax]) → L²(ℝ)`, extending by zero
outside `[tMin, tMax]`, shifting by `mr`, and scaling by `(4πr)⁻¹`. -/
def forwardAdjointOp (tMin tMax r m : ℝ) :
    Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)) →L[ℝ]
      Lp ℝ 2 (volume : Measure ℝ) :=
  let trCLM := (Measure.translateLp (volume : Measure ℝ) 2
    (m * r)).toLinearIsometry.toContinuousLinearMap
  let castCLM := (TauCeti.castLpₗᵢ
    (Measure.restrict_univ (μ := (volume : Measure ℝ)))).toLinearIsometry.toContinuousLinearMap
  let extCLM := (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ)
    measurableSet_Icc.nullMeasurableSet (Set.subset_univ _)).toContinuousLinearMap
  (4 * Real.pi * r)⁻¹ • (trCLM.comp (castCLM.comp extCLM))

theorem forwardAdjointOp_def (tMin tMax r m : ℝ) :
    forwardAdjointOp tMin tMax r m =
      (4 * Real.pi * r)⁻¹ •
        ((Measure.translateLp (volume : Measure ℝ) 2
            (m * r)).toLinearIsometry.toContinuousLinearMap.comp
          ((TauCeti.castLpₗᵢ (Measure.restrict_univ
              (μ := (volume : Measure ℝ)))).toLinearIsometry.toContinuousLinearMap.comp
            (TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) measurableSet_Icc.nullMeasurableSet
              (Set.subset_univ _)).toContinuousLinearMap)) := by rfl

/-- Pointwise a.e. formula for `F[m]^T g` on `ℝ`. -/
theorem coeFn_forwardAdjointOp (tMin tMax r m : ℝ)
    (g : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    (forwardAdjointOp tMin tMax r m g : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ if t ∈ Set.Icc (tMin - m * r) (tMax - m * r) then (4 * Real.pi * r)⁻¹ * g (t + m * r)
        else 0 := by
  let ext := TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) measurableSet_Icc.nullMeasurableSet
    (Set.subset_univ _) g
  let cst := TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ))) ext
  let tr := Measure.translateLp (volume : Measure ℝ) 2 (m * r) cst
  have hext : (ext : ℝ → ℝ) =ᵐ[volume] (Set.Icc tMin tMax).indicator g := by
    simpa only [Measure.restrict_univ] using
      TauCeti.coeFn_extendByZeroLpₗᵢ ℝ measurableSet_Icc.nullMeasurableSet (Set.subset_univ _) g
  have hcst : (cst : ℝ → ℝ) =ᵐ[volume] (Set.Icc tMin tMax).indicator g := by
    refine Filter.EventuallyEq.trans (Filter.EventuallyEq.of_eq (funext fun t ↦ ?_)) hext
    exact TauCeti.coeFn_castLpₗᵢ _ ext t
  have htr : (tr : ℝ → ℝ) =ᵐ[volume] fun t ↦ (Set.Icc tMin tMax).indicator g (t + m * r) :=
    (Measure.coeFn_translateLp (m * r) cst).trans
      ((measurePreserving_add_right (volume : Measure ℝ) (m * r)).quasiMeasurePreserving.ae_eq_comp
        hcst)
  have hsmul : (forwardAdjointOp tMin tMax r m g : ℝ → ℝ) =ᵐ[volume]
      ((4 * Real.pi * r)⁻¹ • ⇑tr) :=
    Lp.coeFn_smul (4 * Real.pi * r)⁻¹ tr
  filter_upwards [hsmul, htr] with t hs ht
  rw [hs, Pi.smul_apply, smul_eq_mul, ht]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · have hts : t + m * r ∈ Set.Icc tMin tMax := ⟨by linarith [htm.1], by linarith [htm.2]⟩
    simp [htm, hts]
  · have hts : t + m * r ∉ Set.Icc tMin tMax :=
      fun h ↦ htm ⟨by linarith [h.1], by linarith [h.2]⟩
    simp [htm, hts]

/-- Exact norm identity `‖F[m]^T g‖ = |(4πr)⁻¹| * ‖g‖`. -/
theorem norm_forwardAdjointOp_apply (tMin tMax r m : ℝ)
    (g : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ‖forwardAdjointOp tMin tMax r m g‖ = |(4 * Real.pi * r)⁻¹| * ‖g‖ := by
  let extg := TauCeti.extendByZeroLpₗᵢ ℝ (volume : Measure ℝ) measurableSet_Icc.nullMeasurableSet
    (Set.subset_univ _) g
  let cstg := TauCeti.castLpₗᵢ (𝕜 := ℝ) (Measure.restrict_univ (μ := (volume : Measure ℝ))) extg
  let trg := Measure.translateLp (volume : Measure ℝ) 2 (m * r) cstg
  have hnorm : ‖trg‖ = ‖g‖ := by
    dsimp only [trg, cstg, extg]
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
  calc
    ‖forwardAdjointOp tMin tMax r m g‖ = ‖(4 * Real.pi * r)⁻¹‖ * ‖trg‖ := by
      simp only [forwardAdjointOp_def, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, norm_smul, trg, cstg, extg]
    _ = |(4 * Real.pi * r)⁻¹| * ‖g‖ := by rw [Real.norm_eq_abs, hnorm]

/-- Inner product adjunction `⟨F[m]w, g⟩_D = ⟨w, F[m]^T g⟩_W`. -/
theorem inner_forwardOp_eq_inner_forwardAdjointOp (tMin tMax r m : ℝ)
    (w : Lp ℝ 2 (volume : Measure ℝ))
    (g : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    ⟪forwardOp tMin tMax r m w, g⟫_ℝ = ⟪w, forwardAdjointOp tMin tMax r m g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have hL :
      ∫ t in Set.Icc tMin tMax, ⟪(forwardOp tMin tMax r m w) t, g t⟫_ℝ ∂volume =
        ∫ t in Set.Icc tMin tMax, (4 * Real.pi * r)⁻¹ * w (t - m * r) * g t ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_forwardOp tMin tMax r m w] with t ht
    simp only [RCLike.inner_apply, conj_trivial, ht]
    ring
  have hR :
      ∫ t, ⟪w t, (forwardAdjointOp tMin tMax r m g) t⟫_ℝ ∂volume =
        ∫ t, (Set.Icc tMin tMax).indicator
          (fun u ↦ (4 * Real.pi * r)⁻¹ * w (u - m * r) * g u) (t + m * r) ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_forwardAdjointOp tMin tMax r m g] with t ht
    simp only [RCLike.inner_apply, conj_trivial, ht]
    by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
    · have hts : t + m * r ∈ Set.Icc tMin tMax := ⟨by linarith [htm.1], by linarith [htm.2]⟩
      simp only [htm, ↓reduceIte, Set.indicator_of_mem hts, add_sub_cancel_right]
      ring
    · have hts : t + m * r ∉ Set.Icc tMin tMax :=
        fun h ↦ htm ⟨by linarith [h.1], by linarith [h.2]⟩
      simp [htm, hts]
  rw [hL, hR, integral_add_right_eq_self _ (m * r), integral_indicator measurableSet_Icc]

/-- `forwardAdjointOp tMin tMax r m` is the Hilbert-space adjoint of `forwardOp tMin tMax r m`. -/
theorem forwardAdjointOp_eq_adjoint (tMin tMax r m : ℝ) :
    forwardAdjointOp tMin tMax r m = ContinuousLinearMap.adjoint (forwardOp tMin tMax r m) := by
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun g w ↦ ?_
  rw [real_inner_comm, ← inner_forwardOp_eq_inner_forwardAdjointOp, real_inner_comm]

/-- Normal operator identity `F[m]^T F[m] = (4πr)^{-2} 1_{[tMin - mr, tMax - mr]}`. -/
theorem forwardAdjointOp_comp_forwardOp {tMin tMax r : ℝ} (hr : 0 < r)
    (m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w) =
      ((4 * Real.pi * r)⁻¹ ^ 2) • intervalCutoffL (tMin - m * r) (tMax - m * r) w := by
  refine Lp.ext ?_
  have hshift :
      ∀ᵐ t ∂volume, t + m * r ∈ Set.Icc tMin tMax →
        (forwardOp tMin tMax r m w : ℝ → ℝ) (t + m * r) = (4 * Real.pi * r)⁻¹ * w t := by
    have h0 : ∀ᵐ u ∂volume, u ∈ Set.Icc tMin tMax →
        (forwardOp tMin tMax r m w : ℝ → ℝ) u = (4 * Real.pi * r)⁻¹ * w (u - m * r) :=
      (ae_restrict_iff' measurableSet_Icc).mp (coeFn_forwardOp tMin tMax r m w)
    have h1 := (measurePreserving_add_right (volume : Measure ℝ)
      (m * r)).quasiMeasurePreserving.tendsto_ae.eventually h0
    refine h1.mono fun t ht hmem ↦ ?_
    simpa only [add_sub_cancel_right] using ht hmem
  filter_upwards [coeFn_forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w), hshift,
    Lp.coeFn_smul ((4 * Real.pi * r)⁻¹ ^ 2) (intervalCutoffL (tMin - m * r) (tMax - m * r) w),
    coeFn_intervalCutoffL (tMin - m * r) (tMax - m * r) w] with t h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h4]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
  · have hts : t + m * r ∈ Set.Icc tMin tMax := ⟨by linarith [htm.1], by linarith [htm.2]⟩
    have hpi : 4 * Real.pi * r ≠ 0 := by positivity
    simp only [htm, ↓reduceIte, h2 hts, Set.indicator_of_mem htm]
    field_simp [hpi]
  · simp [htm]

/-- Pointwise a.e. formula for `F[m]^T (F[m] w)`. -/
theorem coeFn_forwardAdjointOp_comp_forwardOp {tMin tMax r : ℝ} (hr : 0 < r)
    (m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w) : ℝ → ℝ) =ᵐ[volume]
      fun t ↦ if t ∈ Set.Icc (tMin - m * r) (tMax - m * r) then (4 * Real.pi * r)⁻¹ ^ 2 * w t
        else 0 := by
  have h := congrArg (fun x : Lp ℝ 2 (volume : Measure ℝ) ↦ (x : ℝ → ℝ))
    (forwardAdjointOp_comp_forwardOp (tMin := tMin) (tMax := tMax) hr m w)
  filter_upwards [Filter.EventuallyEq.of_eq h,
    Lp.coeFn_smul ((4 * Real.pi * r)⁻¹ ^ 2) (intervalCutoffL (tMin - m * r) (tMax - m * r) w),
    coeFn_intervalCutoffL (tMin - m * r) (tMax - m * r) w] with t h1 h2 h3
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
  by_cases htm : t ∈ Set.Icc (tMin - m * r) (tMax - m * r) <;> simp [htm]

/-- Orthogonality of `F[m₁] w₁` and `F[m₂] w₂` when their supports are separated by
`|(m₁ - m₂) r| > λ₁ + λ₂`. -/
theorem inner_forwardOp_eq_zero_of_disjoint {tMin tMax r m₁ m₂ lam₁ lam₂ : ℝ}
    {w₁ w₂ : Lp ℝ 2 (volume : Measure ℝ)}
    (hw₁ : w₁ ∈ waveletSuppSubmodule lam₁) (hw₂ : w₂ ∈ waveletSuppSubmodule lam₂)
    (hsep : lam₁ + lam₂ < |(m₁ - m₂) * r|) :
    ⟪forwardOp tMin tMax r m₁ w₁, forwardOp tMin tMax r m₂ w₂⟫_ℝ = 0 := by
  rw [L2.inner_def]
  rw [mem_waveletSuppSubmodule_iff] at hw₁ hw₂
  have h1 : ∀ᵐ t ∂volume, t - m₁ * r ∉ Set.Icc (-lam₁) lam₁ → w₁ (t - m₁ * r) = 0 := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-(m₁ * r))).quasiMeasurePreserving.tendsto_ae.eventually hw₁
  have h2 : ∀ᵐ t ∂volume, t - m₂ * r ∉ Set.Icc (-lam₂) lam₂ → w₂ (t - m₂ * r) = 0 := by
    simpa only [sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ)
        (-(m₂ * r))).quasiMeasurePreserving.tendsto_ae.eventually hw₂
  refine integral_eq_zero_of_ae ?_
  filter_upwards [coeFn_forwardOp tMin tMax r m₁ w₁, coeFn_forwardOp tMin tMax r m₂ w₂,
    ae_restrict_of_ae h1, ae_restrict_of_ae h2] with t hf1 hf2 hw1t hw2t
  simp only [RCLike.inner_apply, conj_trivial, hf1, hf2, Pi.zero_apply]
  by_cases hm1 : t - m₁ * r ∈ Set.Icc (-lam₁) lam₁
  · have hm2 : t - m₂ * r ∉ Set.Icc (-lam₂) lam₂ := by
      intro hm2
      have ha1 : |t - m₁ * r| ≤ lam₁ := abs_le.2 hm1
      have ha2 : |t - m₂ * r| ≤ lam₂ := abs_le.2 hm2
      have htri : |(m₁ - m₂) * r| ≤ lam₁ + lam₂ := by
        calc
          |(m₁ - m₂) * r| = |(t - m₂ * r) - (t - m₁ * r)| := by ring_nf
          _ ≤ |t - m₂ * r| + |t - m₁ * r| := abs_sub _ _
          _ ≤ lam₂ + lam₁ := add_le_add ha2 ha1
          _ = lam₁ + lam₂ := add_comm _ _
      exact hsep.not_ge htri
    rw [hw2t hm2, mul_zero, zero_mul]
  · rw [hw1t hm1, mul_zero, mul_zero]

/-! ### 4. Full-Record Condition and Coercivity of `F_λ[m]` -/

/-- Full-record condition `[mMin * r - λ_max, mMax * r + λ_max] ⊆ [tMin, tMax]`. -/
def FullRecordCondition (tMin tMax r mMin mMax lamMax : ℝ) : Prop :=
  Set.Icc (mMin * r - lamMax) (mMax * r + lamMax) ⊆ Set.Icc tMin tMax

@[simp]
theorem fullRecordCondition_iff (tMin tMax r mMin mMax lamMax : ℝ) :
    FullRecordCondition tMin tMax r mMin mMax lamMax ↔
      Set.Icc (mMin * r - lamMax) (mMax * r + lamMax) ⊆ Set.Icc tMin tMax := by rfl

theorem fullRecordCondition_iff_le {tMin tMax r mMin mMax lamMax : ℝ}
    (h : mMin * r - lamMax ≤ mMax * r + lamMax) :
    FullRecordCondition tMin tMax r mMin mMax lamMax ↔
      tMin ≤ mMin * r - lamMax ∧ mMax * r + lamMax ≤ tMax :=
  Set.Icc_subset_Icc_iff h

/-- Corrected interval inclusion `\label{eqn:zeroinc}`: under the full-record condition with
`0 ≤ r` and `m ∈ [mMin, mMax]`, `[-λ_max, λ_max] ⊆ [tMin - mr, tMax - mr]`. -/
theorem Icc_neg_lamMax_subset_shift_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 ≤ r) (hm : m ∈ Set.Icc mMin mMax) :
    Set.Icc (-lamMax) lamMax ⊆ Set.Icc (tMin - m * r) (tMax - m * r) := by
  intro t ht
  have h1 : mMin * r ≤ m * r := mul_le_mul_of_nonneg_right hm.1 hr
  have h2 : m * r ≤ mMax * r := mul_le_mul_of_nonneg_right hm.2 hr
  have hne : mMin * r - lamMax ≤ mMax * r + lamMax := by linarith [ht.1, ht.2]
  have hle := (fullRecordCondition_iff_le hne).1 hrec
  exact ⟨by linarith [ht.1, hle.1], by linarith [ht.2, hle.2]⟩

/-- Sub-radius inclusion `[-λ, λ] ⊆ [tMin - mr, tMax - mr]` for `λ ∈ (0, λ_max]` and
`m ∈ (mMin, mMax)`. -/
theorem Icc_neg_lam_subset_shift_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax lam m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 ≤ r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax) :
    Set.Icc (-lam) lam ⊆ Set.Icc (tMin - m * r) (tMax - m * r) :=
  (Set.Icc_subset_Icc (neg_le_neg hlam.2) hlam.2).trans
    (Icc_neg_lamMax_subset_shift_of_fullRecordCondition hrec hr (Set.Ioo_subset_Icc_self hm))

/-- When `w ∈ W_λ`, `0 < r`, and `[-λ, λ] ⊆ [tMin - mr, tMax - mr]`, `F[m]` scales `‖w‖` by
`(4πr)⁻¹` exactly. -/
theorem norm_forwardOp_eq_of_supp_subset {tMin tMax r m lam : ℝ} (hr : 0 < r)
    {w : Lp ℝ 2 (volume : Measure ℝ)} (hw : w ∈ waveletSuppSubmodule lam)
    (hsub : Set.Icc (-lam) lam ⊆ Set.Icc (tMin - m * r) (tMax - m * r)) :
    ‖forwardOp tMin tMax r m w‖ = (4 * Real.pi * r)⁻¹ * ‖w‖ := by
  have hcut : intervalCutoffL (tMin - m * r) (tMax - m * r) w = w := by
    refine Lp.ext ?_
    rw [mem_waveletSuppSubmodule_iff] at hw
    filter_upwards [coeFn_intervalCutoffL (tMin - m * r) (tMax - m * r) w, hw] with t ht hzero
    rw [ht]
    by_cases hmem : t ∈ Set.Icc (tMin - m * r) (tMax - m * r)
    · exact Set.indicator_of_mem hmem _
    · rw [Set.indicator_of_notMem hmem, hzero (fun hlam ↦ hmem (hsub hlam))]
  have hsq : ‖forwardOp tMin tMax r m w‖ ^ 2 = ((4 * Real.pi * r)⁻¹ * ‖w‖) ^ 2 := by
    calc
      ‖forwardOp tMin tMax r m w‖ ^ 2 =
          ⟪forwardOp tMin tMax r m w, forwardOp tMin tMax r m w⟫_ℝ :=
        (real_inner_self_eq_norm_sq _).symm
      _ = ⟪w, forwardAdjointOp tMin tMax r m (forwardOp tMin tMax r m w)⟫_ℝ :=
        inner_forwardOp_eq_inner_forwardAdjointOp tMin tMax r m w _
      _ = ⟪w, ((4 * Real.pi * r)⁻¹ ^ 2) •
            intervalCutoffL (tMin - m * r) (tMax - m * r) w⟫_ℝ := by
        rw [forwardAdjointOp_comp_forwardOp hr]
      _ = ((4 * Real.pi * r)⁻¹ ^ 2) * ⟪w, w⟫_ℝ := by
        rw [hcut, inner_smul_right]
      _ = ((4 * Real.pi * r)⁻¹ * ‖w‖) ^ 2 := by
        rw [real_inner_self_eq_norm_sq, mul_pow]
  have h_rhs : 0 ≤ (4 * Real.pi * r)⁻¹ * ‖w‖ := by positivity
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) h_rhs).1 hsq.le)
    ((sq_le_sq₀ h_rhs (norm_nonneg _)).1 hsq.ge)

/-- Under the full-record condition, `4πr F_λ[m]` is an isometry. -/
theorem norm_restrictedForwardOp_eq_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax lam m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax)
    (w : waveletSuppSubmodule lam) :
    ‖restrictedForwardOp tMin tMax r lam m w‖ = (4 * Real.pi * r)⁻¹ * ‖w‖ := by
  have hsub := Icc_neg_lam_subset_shift_of_fullRecordCondition hrec hr.le hlam hm
  have heq := norm_forwardOp_eq_of_supp_subset hr w.2 hsub
  rw [restrictedForwardOp_apply, heq]
  rfl

/-- Explicit positive lower bound witnessing coercivity of `F_λ[m]`. -/
theorem coercive_norm_restrictedForwardOp_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax lam m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax) :
    ∃ c > 0, ∀ w : waveletSuppSubmodule lam,
      c * ‖w‖ ≤ ‖restrictedForwardOp tMin tMax r lam m w‖ :=
  ⟨(4 * Real.pi * r)⁻¹, by positivity, fun w ↦
    (norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hlam hm w).ge⟩

/-- Coercivity of the Gram bilinear form associated to `F_λ[m]`. -/
theorem coercive_restrictedForwardOp_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax lam m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax) :
    IsCoercive ((innerSL ℝ).bilinearComp
      (restrictedForwardOp tMin tMax r lam m) (restrictedForwardOp tMin tMax r lam m)) := by
  refine ⟨(4 * Real.pi * r)⁻¹ ^ 2, by positivity, fun w ↦ ?_⟩
  have hnorm := norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hlam hm w
  simp only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, hnorm]
  ring_nf
  exact le_rfl

/-- Injectivity of `F_λ[m]` under the full-record condition. -/
theorem injective_restrictedForwardOp_of_fullRecordCondition
    {tMin tMax r mMin mMax lamMax lam m : ℝ}
    (hrec : FullRecordCondition tMin tMax r mMin mMax lamMax)
    (hr : 0 < r) (hlam : lam ∈ Set.Ioc 0 lamMax) (hm : m ∈ Set.Ioo mMin mMax) :
    Function.Injective (restrictedForwardOp tMin tMax r lam m) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hnorm := norm_restrictedForwardOp_eq_of_fullRecordCondition hrec hr hlam hm w
  rw [hw, norm_zero] at hnorm
  have hpos : (4 * Real.pi * r)⁻¹ ≠ 0 := by positivity
  exact norm_eq_zero.1 ((mul_eq_zero.1 hnorm.symm).resolve_left hpos)

/-! ### 5. Penalty Operator `A`, Inverse Problem Statement, Objectives & Ramp Annihilator -/

/-- Scalar multiplication `w ↦ a * w` on `L²(ℝ)` for `a ∈ L∞(ℝ)`. -/
def multOp (a : Lp ℝ ⊤ (volume : Measure ℝ)) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ 2 2 a

theorem multOp_def (a : Lp ℝ ⊤ (volume : Measure ℝ)) :
    multOp a = (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) ⊤ 2 2 a := by rfl

theorem coeFn_multOp (a : Lp ℝ ⊤ (volume : Measure ℝ)) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (multOp a w : ℝ → ℝ) =ᵐ[volume] fun t ↦ a t * w t :=
  coeFn_lpMultOp (volume : Measure ℝ) a w

/-- Operator bound `‖multOp a w‖ ≤ ‖a‖ * ‖w‖`. -/
theorem norm_multOp_apply_le (a : Lp ℝ ⊤ (volume : Measure ℝ)) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖multOp a w‖ ≤ ‖a‖ * ‖w‖ :=
  norm_lpMultOp_apply_le (volume : Measure ℝ) a w

/-- Symmetry of `multOp a` with respect to the `L²(ℝ)` inner product. -/
theorem inner_multOp_eq (a : Lp ℝ ⊤ (volume : Measure ℝ)) (u v : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪multOp a u, v⟫_ℝ = ⟪u, multOp a v⟫_ℝ :=
  inner_lpMultOp_left_eq_right (volume : Measure ℝ) a u v

@[simp]
theorem adjoint_multOp (a : Lp ℝ ⊤ (volume : Measure ℝ)) :
    ContinuousLinearMap.adjoint (multOp a) = multOp a :=
  adjoint_lpMultOp (volume : Measure ℝ) a

/-- Inverse problem solution predicate: `(m, w) ∈ M × W_λ`
satisfies `‖F[m]w - d‖ ≤ ε‖d‖`. Callers supply `ε ∈ [0, 1)` and `λ ∈ (0, λ_max]`. -/
def IsInverseProblemSolution (tMin tMax r mMin mMax : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)))
    (eps lam m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) : Prop :=
  m ∈ Set.Ioo mMin mMax ∧ w ∈ waveletSuppSubmodule lam ∧
    ‖forwardOp tMin tMax r m w - d‖ ≤ eps * ‖d‖

@[simp]
theorem isInverseProblemSolution_iff (tMin tMax r mMin mMax : ℝ)
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax)))
    (eps lam m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m w ↔
      m ∈ Set.Ioo mMin mMax ∧ w ∈ waveletSuppSubmodule lam ∧
        ‖forwardOp tMin tMax r m w - d‖ ≤ eps * ‖d‖ := by rfl

/-- Relative mean-square error `e[m, w; d] = (1/2) ‖F[m]w - d‖² / ‖d‖²`. -/
def relError (tMin tMax r m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) : ℝ :=
  (1 / 2) * ‖forwardOp tMin tMax r m w - d‖ ^ 2 / ‖d‖ ^ 2

theorem relError_def (tMin tMax r m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    relError tMin tMax r m w d = (1 / 2) * ‖forwardOp tMin tMax r m w - d‖ ^ 2 / ‖d‖ ^ 2 := by
  rfl

/-- Extended penalty term `g[w; d] = (1/2) ‖Aw‖² / ‖d‖²`. -/
def extPenalty {tMin tMax : ℝ}
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) : ℝ :=
  (1 / 2) * ‖A w‖ ^ 2 / ‖d‖ ^ 2

theorem extPenalty_def {tMin tMax : ℝ}
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    extPenalty A w d = (1 / 2) * ‖A w‖ ^ 2 / ‖d‖ ^ 2 := by rfl

/-- Extended objective `J_α[m, w; d] = e[m, w; d] + α² g[w; d]`. -/
def extObj (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) : ℝ :=
  relError tMin tMax r m w d + alpha ^ 2 * extPenalty A w d

theorem extObj_def (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    extObj tMin tMax r A alpha m w d =
      relError tMin tMax r m w d + alpha ^ 2 * extPenalty A w d := by rfl

/-- Variable Projection reduced objective `\tilde{J}_α[m; d] = inf_w J_α[m, w; d]`. -/
def vpmObj (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) : ℝ :=
  sInf (Set.range fun w ↦ extObj tMin tMax r A alpha m w d)

theorem vpmObj_def (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    vpmObj tMin tMax r A alpha m d =
      sInf (Set.range fun w ↦ extObj tMin tMax r A alpha m w d) := by rfl

/-- Nonnegativity of `relError`. -/
theorem relError_nonneg (tMin tMax r m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    0 ≤ relError tMin tMax r m w d := by
  rw [relError_def]; positivity

/-- Nonnegativity of `extPenalty`. -/
theorem extPenalty_nonneg {tMin tMax : ℝ}
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    0 ≤ extPenalty A w d := by
  rw [extPenalty_def]; positivity

/-- Nonnegativity of `extObj`. -/
theorem extObj_nonneg (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    0 ≤ extObj tMin tMax r A alpha m w d := by
  rw [extObj_def]
  exact add_nonneg (relError_nonneg tMin tMax r m w d)
    (mul_nonneg (sq_nonneg alpha) (extPenalty_nonneg A w d))

/-- The range of `w ↦ extObj ... w d` is bounded below by `0`. -/
theorem bddBelow_range_extObj (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    BddBelow (Set.range fun w ↦ extObj tMin tMax r A alpha m w d) :=
  ⟨0, Set.forall_mem_range.2 fun w ↦ extObj_nonneg tMin tMax r A alpha m w d⟩

/-- Nonnegativity of the Variable Projection reduced objective `vpmObj`. -/
theorem vpmObj_nonneg (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    0 ≤ vpmObj tMin tMax r A alpha m d := by
  rw [vpmObj_def]
  exact Real.sInf_nonneg (Set.forall_mem_range.2 fun w ↦ extObj_nonneg tMin tMax r A alpha m w d)

/-- `vpmObj` is at most `extObj` evaluated at any wavelet `w`. -/
theorem vpmObj_le_extObj (tMin tMax r : ℝ)
    (A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (alpha m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ))
    (d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))) :
    vpmObj tMin tMax r A alpha m d ≤ extObj tMin tMax r A alpha m w d :=
  csInf_le (bddBelow_range_extObj tMin tMax r A alpha m d) (Set.mem_range_self w)

/-- Lower-bound principle for `vpmObj`. -/
theorem le_vpmObj {tMin tMax r : ℝ}
    {A : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)}
    {alpha m : ℝ} {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))} {c : ℝ}
    (hc : ∀ w, c ≤ extObj tMin tMax r A alpha m w d) :
    c ≤ vpmObj tMin tMax r A alpha m d :=
  le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 hc)

/-- Equivalence between the inverse-problem misfit inequality and `e[m, w; d] ≤ (1/2) ε²`,
guarded by `d ≠ 0` and `0 ≤ ε`. -/
theorem isInverseProblemSolution_iff_relError_le
    {tMin tMax r mMin mMax : ℝ}
    {d : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc tMin tMax))}
    (hd : d ≠ 0) {eps : ℝ} (hε : 0 ≤ eps) (lam m : ℝ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    IsInverseProblemSolution tMin tMax r mMin mMax d eps lam m w ↔
      m ∈ Set.Ioo mMin mMax ∧ w ∈ waveletSuppSubmodule lam ∧
        relError tMin tMax r m w d ≤ (1 / 2) * eps ^ 2 := by
  rw [isInverseProblemSolution_iff, relError_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos hd_pos
  have h1 : (1 / 2) * ‖forwardOp tMin tMax r m w - d‖ ^ 2 / ‖d‖ ^ 2 ≤ (1 / 2) * eps ^ 2 ↔
      ‖forwardOp tMin tMax r m w - d‖ ^ 2 ≤ (eps * ‖d‖) ^ 2 := by
    rw [div_le_iff₀ hd_sq_pos, mul_pow]
    constructor <;> intro h <;> linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε hd_pos.le)).symm.trans h1.symm

/-- Ramp cutoff parameter `τ` from `\label{eqn:taudef}`. -/
def tauCutoff (tMin tMax r mMin mMax : ℝ) : ℝ :=
  max (max |tMin - mMin * r| |tMin - mMax * r|) (max |tMax - mMin * r| |tMax - mMax * r|)

theorem tauCutoff_def (tMin tMax r mMin mMax : ℝ) :
    tauCutoff tMin tMax r mMin mMax =
      max (max |tMin - mMin * r| |tMin - mMax * r|)
        (max |tMax - mMin * r| |tMax - mMax * r|) := by rfl

/-- Nonnegativity of `tauCutoff`. -/
theorem tauCutoff_nonneg (tMin tMax r mMin mMax : ℝ) : 0 ≤ tauCutoff tMin tMax r mMin mMax :=
  le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _))

/-- Ramp annihilator function `a(t) = min(|t|, τ)`. -/
def rampFun (tau t : ℝ) : ℝ := min |t| tau

theorem rampFun_def (tau t : ℝ) : rampFun tau t = min |t| tau := by rfl

private theorem abs_rampFun_le (tau t : ℝ) : |min |t| tau| ≤ |tau| := by
  rcases le_or_gt 0 tau with htau | htau
  · exact abs_le.2 ⟨by linarith [le_min (abs_nonneg t) htau, abs_nonneg tau],
      (min_le_right _ _).trans (le_abs_self _)⟩
  · rw [min_eq_right (htau.le.trans (abs_nonneg t))]

/-- `rampFun tau` belongs to `L∞(ℝ)` for any `tau : ℝ`. -/
theorem memLp_rampFun (tau : ℝ) : MemLp (rampFun tau) ⊤ (volume : Measure ℝ) := by
  have hcont : Continuous (rampFun tau) := continuous_abs.min continuous_const
  refine memLp_top_of_bound hcont.aestronglyMeasurable |tau|
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [rampFun_def, Real.norm_eq_abs]
  exact abs_rampFun_le tau t

/-- The ramp annihilator `a(t) = min(|t|, τ)` as an element of `L∞(ℝ)`. -/
def rampLInfty (tau : ℝ) : Lp ℝ ⊤ (volume : Measure ℝ) :=
  (memLp_rampFun tau).toLp (rampFun tau)

theorem rampLInfty_def (tau : ℝ) :
    rampLInfty tau = (memLp_rampFun tau).toLp (rampFun tau) := by rfl

theorem coeFn_rampLInfty (tau : ℝ) : (rampLInfty tau : ℝ → ℝ) =ᵐ[volume] rampFun tau :=
  (memLp_rampFun tau).coeFn_toLp

/-- `L∞` norm bound `‖rampLInfty tau‖ ≤ |tau|`. -/
theorem norm_rampLInfty_le (tau : ℝ) : ‖rampLInfty tau‖ ≤ |tau| := by
  refine Lp.norm_top_le_of_ae_bound (abs_nonneg tau) ?_
  filter_upwards [coeFn_rampLInfty tau] with t ht
  rw [ht, rampFun_def, Real.norm_eq_abs]
  exact abs_rampFun_le tau t

/-- Every shifted recording interval `[tMin - mr, tMax - mr]` for `m ∈ [mMin, mMax]` lies inside
`[-τ, τ]`. -/
theorem Icc_shift_subset_neg_tauCutoff_tauCutoff {tMin tMax r mMin mMax m : ℝ}
    (hm : m ∈ Set.Icc mMin mMax) :
    Set.Icc (tMin - m * r) (tMax - m * r) ⊆
      Set.Icc (-tauCutoff tMin tMax r mMin mMax) (tauCutoff tMin tMax r mMin mMax) := by
  intro t ht
  have hmin_lo : -tauCutoff tMin tMax r mMin mMax ≤ min (tMin - mMin * r) (tMin - mMax * r) := by
    refine le_min ?_ ?_
    · exact neg_le_of_abs_le (le_trans (le_max_left _ _) (le_max_left _ _))
    · exact neg_le_of_abs_le (le_trans (le_max_right _ _) (le_max_left _ _))
  have hmax_hi : max (tMax - mMin * r) (tMax - mMax * r) ≤ tauCutoff tMin tMax r mMin mMax :=
    max_le ((le_abs_self _).trans (le_trans (le_max_left _ _) (le_max_right _ _)))
      ((le_abs_self _).trans (le_trans (le_max_right _ _) (le_max_right _ _)))
  rcases le_or_gt 0 r with hr | hr
  · have h1 : mMin * r ≤ m * r := mul_le_mul_of_nonneg_right hm.1 hr
    have h2 : m * r ≤ mMax * r := mul_le_mul_of_nonneg_right hm.2 hr
    exact ⟨by linarith [ht.1, hmin_lo, min_le_right (tMin - mMin * r) (tMin - mMax * r)],
      by linarith [ht.2, hmax_hi, le_max_left (tMax - mMin * r) (tMax - mMax * r)]⟩
  · have h1 : m * r ≤ mMin * r := mul_le_mul_of_nonpos_right hm.1 hr.le
    have h2 : mMax * r ≤ m * r := mul_le_mul_of_nonpos_right hm.2 hr.le
    exact ⟨by linarith [ht.1, hmin_lo, min_le_left (tMin - mMin * r) (tMin - mMax * r)],
      by linarith [ht.2, hmax_hi, le_max_right (tMax - mMin * r) (tMax - mMax * r)]⟩

/-- On `[-τ, τ]`, the ramp annihilator `rampFun τ t` reduces to `|t|`. -/
theorem rampFun_eq_abs_of_abs_le {tau t : ℝ} (ht : |t| ≤ tau) :
    rampFun tau t = |t| := by exact min_eq_left ht

end Papers.arxiv_2110_15494

end
