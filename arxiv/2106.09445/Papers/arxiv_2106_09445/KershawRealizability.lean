module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09445.InputConvexNet
public import Papers.arxiv_2106_09445.MinimalEntropy

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Normalized Moments and 1D Kershaw Realizability Bounds

This module formalizes under standard Lean axioms the normalized and reduced moment spaces and
1D Kershaw realizability bounds (`\label{subsec_Data}` and `\label{eq_kershaw}`, lines 500–524
and 561–564) of `main.tex` (`arXiv:2106.09445v1`), building on
`Papers.arxiv-2106.09445.MinimalEntropy` and `Papers.arxiv-2106.09445.InputConvexNet`. It is
re-exported by `Papers.arxiv-2106.09445.NormalizedRealizability`.

## Main declarations

* **Normalized & reduced moment sets**:
  `Papers.arxiv_2106_09445.normalizeMoment`,
  `Papers.arxiv_2106_09445.reduceMoment`,
  `Papers.arxiv_2106_09445.extendReducedMoment`,
  `Papers.arxiv_2106_09445.mbNormRealizableSet`,
  `Papers.arxiv_2106_09445.mbReducedRealizableSet`,
  `Papers.arxiv_2106_09445.convex_mbNormRealizableSet`,
  `Papers.arxiv_2106_09445.convex_mbReducedRealizableSet`,
  `Papers.arxiv_2106_09445.isBounded_mbNormRealizableSet`,
  `Papers.arxiv_2106_09445.isBounded_mbReducedRealizableSet`.
* **1D Kershaw realizability bounds & source erratum**:
  `Papers.arxiv_2106_09445.IsKershawValid1`,
  `Papers.arxiv_2106_09445.IsKershawValid2`,
  `Papers.arxiv_2106_09445.IsKershawValid3`,
  `Papers.arxiv_2106_09445.IsKershawValid4`,
  `Papers.arxiv_2106_09445.kershaw_strict_necessary_1`,
  `Papers.arxiv_2106_09445.kershaw_strict_necessary_2`,
  `Papers.arxiv_2106_09445.kershaw_strict_necessary_3`,
  `Papers.arxiv_2106_09445.kershaw_strict_necessary_4`,
  `Papers.arxiv_2106_09445.kershaw_nonneg_necessary_1`,
  `Papers.arxiv_2106_09445.kershaw_nonneg_necessary_2`,
  `Papers.arxiv_2106_09445.kershaw_nonneg_necessary_3`,
  `Papers.arxiv_2106_09445.kershaw_nonneg_necessary_4`,
  `Papers.arxiv_2106_09445.mem_mbReducedRealizableSet_m1_iff`,
  `Papers.arxiv_2106_09445.norm_le_one_of_mem_mbReducedRealizableSet_m1`,
  `Papers.arxiv_2106_09445.mem_mbReducedRealizableSet_m2_iff`,
  `Papers.arxiv_2106_09445.mem_mbReducedRealizableSet_m3_iff`,
  `Papers.arxiv_2106_09445.mem_mbReducedRealizableSet_m4_iff`,
  `Papers.arxiv_2106_09445.sourceKershawEqDCond`,
  `Papers.arxiv_2106_09445.kershaw_eq_d_counterexample`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`, lines 503–564):
* `\label{subsec_Data}` (lines 503–513): `normalizeMoment`, `reduceMoment`, `extendReducedMoment`,
  `mbNormRealizableSet`, `mbReducedRealizableSet`, convexity and boundedness.
* `\label{eq_kershaw}` (lines 514–524, 561–564): `IsKershawValid1`–`IsKershawValid4`,
  `kershaw_strict_necessary_1`–`4`, `kershaw_nonneg_necessary_1`–`4`,
  `mem_mbReducedRealizableSet_m1_iff`, `norm_le_one_of_mem_mbReducedRealizableSet_m1`,
  `mem_mbReducedRealizableSet_m2_iff`, `mem_mbReducedRealizableSet_m3_iff`,
  `mem_mbReducedRealizableSet_m4_iff`, `sourceKershawEqDCond`, `kershaw_eq_d_counterexample`.

## Formalization Notes

* `\label{eq_kershaw}`d (line 520 of `arXiv:2106.09445v1`): the source reverses both inequality
  directions and swaps signs in the $N = 4$ numerator (`u₂³ - u₃² + 2 u₁ u₂ u₃`), claiming
  `(u₂³ - u₃² + 2 u₁ u₂ u₃)/(u₂ - u₁²) ≥ u₄ ≥ u₂ - (u₁ - u₃)²/(1 - u₂)`. Formalized in
  `sourceKershawEqDCond` and refuted by the uniform density counterexample
  `kershaw_eq_d_counterexample` (`u₁ = u₃ = 0, u₂ = 1/3, u₄ = 1/5`), with the corrected
  inequalities proved in `IsKershawValid4` / `kershaw_strict_necessary_4`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2106_09445

/-! ### 1. Normalized and Reduced Moment Vectors and Realizable Sets -/

section NormalizedMoments

variable {V : Type*} {N : ℕ}

/-- Normalized moment vector $\overline{u} = u_0^{-1} u \in \mathbb{R}^{N+1}$. -/
def normalizeMoment (u : MomentSpace N) : MomentSpace N :=
  (u.ofLp 0)⁻¹ • u

/-- Definitional unfolding of `normalizeMoment`. -/
theorem normalizeMoment_def (u : MomentSpace N) :
    normalizeMoment u = (u.ofLp 0)⁻¹ • u :=
  rfl

/-- Pointwise evaluation equation for `normalizeMoment`. -/
@[simp, grind =]
theorem normalizeMoment_apply (u : MomentSpace N) :
    normalizeMoment u = (u.ofLp 0)⁻¹ • u :=
  rfl

/-- When `u.ofLp 0 ≠ 0`, the zeroth coordinate of `normalizeMoment u` equals `1`. -/
theorem normalizeMoment_ofLp_zero {u : MomentSpace N} (h0 : u.ofLp 0 ≠ 0) :
    (normalizeMoment u).ofLp 0 = 1 := by
  simp [inv_mul_cancel₀ h0]

/-- Tail coordinates of `normalizeMoment u` equal `u.ofLp i.succ / u.ofLp 0`. -/
theorem normalizeMoment_ofLp_succ (u : MomentSpace N) (i : Fin N) :
    (normalizeMoment u).ofLp i.succ = u.ofLp i.succ / u.ofLp 0 := by
  simp [div_eq_inv_mul]

/-- Dimension-reduced tail moment $u^r = (u_1, \dots, u_N) \in \mathbb{R}^N$. -/
def reduceMoment (u : MomentSpace N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i : Fin N ↦ u.ofLp i.succ)

/-- Definitional unfolding of `reduceMoment`. -/
theorem reduceMoment_def (u : MomentSpace N) :
    reduceMoment u = WithLp.toLp 2 (fun i : Fin N ↦ u.ofLp i.succ) :=
  rfl

/-- Coordinate access for `reduceMoment`. -/
@[simp, grind =]
theorem reduceMoment_ofLp (u : MomentSpace N) (i : Fin N) :
    (reduceMoment u).ofLp i = u.ofLp i.succ :=
  rfl

/-- Prepend scalar coordinate `c` to a reduced vector `r : EuclideanSpace ℝ (Fin N)`. -/
def extendReducedMoment (c : ℝ) (r : EuclideanSpace ℝ (Fin N)) : MomentSpace N :=
  WithLp.toLp 2 (Fin.cons c r.ofLp)

/-- Definitional unfolding of `extendReducedMoment`. -/
theorem extendReducedMoment_def (c : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    extendReducedMoment c r = WithLp.toLp 2 (Fin.cons c r.ofLp) :=
  rfl

/-- Zeroth coordinate of `extendReducedMoment c r` equals `c`. -/
@[simp, grind =]
theorem extendReducedMoment_ofLp_zero (c : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    (extendReducedMoment c r).ofLp 0 = c :=
  rfl

/-- Tail coordinates of `extendReducedMoment c r` equal `r.ofLp i`. -/
@[simp, grind =]
theorem extendReducedMoment_ofLp_succ (c : ℝ) (r : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (extendReducedMoment c r).ofLp i.succ = r.ofLp i :=
  rfl

/-- `reduceMoment` is a left inverse to `extendReducedMoment c`. -/
@[simp]
theorem reduceMoment_extendReducedMoment (c : ℝ) (r : EuclideanSpace ℝ (Fin N)) :
    reduceMoment (extendReducedMoment c r) = r := by
  ext i; rfl

/-- Reconstruction of `u : MomentSpace N` from `u.ofLp 0` and `reduceMoment u`. -/
@[simp]
theorem extendReducedMoment_reduceMoment (u : MomentSpace N) :
    extendReducedMoment (u.ofLp 0) (reduceMoment u) = u := by
  ext i
  induction i using Fin.cases with
  | zero => rfl
  | succ j => rfl

/-- `extendReducedMoment c` is injective for every `c : ℝ`. -/
theorem extendReducedMoment_injective (c : ℝ) :
    Function.Injective (extendReducedMoment (N := N) c) := fun r₁ r₂ h ↦ by
  have := congrArg reduceMoment h
  simpa using this

/-- Unit-first-coordinate affine compatibility of `extendReducedMoment 1`. -/
theorem extendReducedMoment_one_affine {a b : ℝ} (hab : a + b = 1)
    (r₁ r₂ : EuclideanSpace ℝ (Fin N)) :
    extendReducedMoment 1 (a • r₁ + b • r₂) =
      a • extendReducedMoment 1 r₁ + b • extendReducedMoment 1 r₂ := by
  ext i
  induction i using Fin.cases with
  | zero =>
    simp only [extendReducedMoment_ofLp_zero, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_one]
    exact hab.symm
  | succ j =>
    simp [extendReducedMoment_ofLp_succ]

variable [MeasurableSpace V]

/-- Normalized Maxwell–Boltzmann realizable moment set
$\overline{\mathcal{R}} = \{u \in \mathcal{R} : u_0 = 1\}$. -/
def mbNormRealizableSet (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    Set (MomentSpace N) :=
  {u ∈ mbRealizableSet μ M m | u.ofLp 0 = 1}

/-- Definitional unfolding of `mbNormRealizableSet`. -/
theorem mbNormRealizableSet_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    mbNormRealizableSet μ M m = {u ∈ mbRealizableSet μ M m | u.ofLp 0 = 1} :=
  rfl

/-- Membership characterization for `mbNormRealizableSet`. -/
@[grind =]
theorem mem_mbNormRealizableSet_iff (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (u : MomentSpace N) :
    u ∈ mbNormRealizableSet μ M m ↔ u ∈ mbRealizableSet μ M m ∧ u.ofLp 0 = 1 :=
  Iff.rfl

/-- Reduced normalized Maxwell–Boltzmann realizable moment set
$\overline{\mathcal{R}}^r = \{r \in \mathbb{R}^N : (1, r) \in \overline{\mathcal{R}}\}$. -/
def mbReducedRealizableSet (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    Set (EuclideanSpace ℝ (Fin N)) :=
  {r | extendReducedMoment 1 r ∈ mbNormRealizableSet μ M m}

/-- Definitional unfolding of `mbReducedRealizableSet`. -/
theorem mbReducedRealizableSet_def (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    mbReducedRealizableSet μ M m = {r | extendReducedMoment 1 r ∈ mbNormRealizableSet μ M m} :=
  rfl

/-- Membership characterization for `mbReducedRealizableSet`. -/
@[grind =]
theorem mem_mbReducedRealizableSet_iff (μ : Measure V) (M : Set V) (m : V → MomentSpace N)
    (r : EuclideanSpace ℝ (Fin N)) :
    r ∈ mbReducedRealizableSet μ M m ↔
      extendReducedMoment 1 r ∈ mbRealizableSet μ M m ∧
        (extendReducedMoment 1 r).ofLp 0 = 1 :=
  Iff.rfl

/-- Convexity of the normalized realizable moment set $\overline{\mathcal{R}}$. -/
theorem convex_mbNormRealizableSet (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    Convex ℝ (mbNormRealizableSet μ M m) := by
  rintro u₁ ⟨hu₁, h0₁⟩ u₂ ⟨hu₂, h0₂⟩ a b ha hb hab
  refine ⟨convex_mbRealizableSet μ M m hu₁ hu₂ ha hb hab, ?_⟩
  simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    h0₁, h0₂, mul_one]
  exact hab

/-- Convexity of the reduced normalized realizable moment set $\overline{\mathcal{R}}^r$. -/
theorem convex_mbReducedRealizableSet (μ : Measure V) (M : Set V) (m : V → MomentSpace N) :
    Convex ℝ (mbReducedRealizableSet μ M m) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  change extendReducedMoment 1 (a • r₁ + b • r₂) ∈ mbNormRealizableSet μ M m
  rw [extendReducedMoment_one_affine hab]
  exact convex_mbNormRealizableSet μ M m hr₁ hr₂ ha hb hab

/-- Boundedness of the normalized realizable set $\overline{\mathcal{R}}$ when `M` is compact
measurable, `m` is continuous on `M`, and $m_0(v) = 1$ on `M`. -/
theorem isBounded_mbNormRealizableSet [TopologicalSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hm₀ : ∀ v ∈ M, (m v).ofLp 0 = 1) :
    Bornology.IsBounded (mbNormRealizableSet μ M m) := by
  obtain ⟨R, hR⟩ := hM.exists_bound_of_continuousOn hm
  refine isBounded_iff_forall_norm_le.2 ⟨max R 0, fun u hu ↦ ?_⟩
  rcases hu with ⟨⟨g, _, hg_pos, hg_smul, hg_int, _, rfl⟩, hu0⟩
  have hg_mass : (∫ v in M, g v ∂μ) = 1 := by
    have h0 := momentVec_ofLp_eq hg_smul 0
    have hcongr : (∫ v in M, (m v).ofLp 0 * g v ∂μ) = ∫ v in M, g v ∂μ :=
      setIntegral_congr_fun hM_meas fun v hv ↦ by rw [hm₀ v hv, one_mul]
    rw [← hcongr, ← h0]
    exact hu0
  have hle_pt : ∀ v ∈ M, ‖g v • m v‖ ≤ g v * max R 0 := fun v hv ↦ by
    rw [norm_smul, Real.norm_of_nonneg (hg_pos v hv).le]
    exact mul_le_mul_of_nonneg_left ((hR v hv).trans (le_max_left R 0)) (hg_pos v hv).le
  have hnorm_le : ‖momentVec μ M m g‖ ≤ ∫ v in M, ‖g v • m v‖ ∂μ := by
    rw [momentVec_def]
    exact norm_integral_le_integral_norm _
  have hint_le : (∫ v in M, ‖g v • m v‖ ∂μ) ≤ ∫ v in M, g v * max R 0 ∂μ :=
    setIntegral_mono_on hg_smul.norm (hg_int.mul_const (max R 0)) hM_meas hle_pt
  rw [integral_mul_const, hg_mass, one_mul] at hint_le
  exact hnorm_le.trans hint_le

/-- Boundedness of the reduced normalized realizable set $\overline{\mathcal{R}}^r$. -/
theorem isBounded_mbReducedRealizableSet [TopologicalSpace V]
    {μ : Measure V} {M : Set V} (hM : IsCompact M) (hM_meas : MeasurableSet M)
    {m : V → MomentSpace N} (hm : ContinuousOn m M)
    (hm₀ : ∀ v ∈ M, (m v).ofLp 0 = 1) :
    Bornology.IsBounded (mbReducedRealizableSet μ M m) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (isBounded_mbNormRealizableSet (μ := μ) hM hM_meas hm hm₀)
  refine isBounded_iff_forall_norm_le.2 ⟨max C 0, fun r hr ↦ ?_⟩
  have hr_le : ‖r‖ ≤ ‖extendReducedMoment 1 r‖ := by
    have hsq : ‖r‖ ^ 2 ≤ ‖extendReducedMoment 1 r‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [extendReducedMoment_ofLp_zero, extendReducedMoment_ofLp_succ, Real.norm_eq_abs,
        sq_abs, one_pow]
      linarith [sq_nonneg (1 : ℝ)]
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  exact hr_le.trans ((hC _ hr).trans (le_max_left C 0))

end NormalizedMoments

/-! ### 2. 1D Kershaw Realizability Bounds and Source Erratum -/

section KershawRealizability

/-- Necessary strict 1D Kershaw realizability inequality for $N \ge 1$: `-1 < u₁ < 1`. -/
def IsKershawValid1 (u₁ : ℝ) : Prop :=
  -1 < u₁ ∧ u₁ < 1

/-- Equivalence unfolding `IsKershawValid1`. -/
@[grind =]
theorem isKershawValid1_iff (u₁ : ℝ) : IsKershawValid1 u₁ ↔ -1 < u₁ ∧ u₁ < 1 :=
  Iff.rfl

/-- Necessary strict 1D Kershaw realizability inequality for $N \ge 2$: `u₁² < u₂ < 1`. -/
def IsKershawValid2 (u₁ u₂ : ℝ) : Prop :=
  u₁ ^ 2 < u₂ ∧ u₂ < 1

/-- Equivalence unfolding `IsKershawValid2`. -/
@[grind =]
theorem isKershawValid2_iff (u₁ u₂ : ℝ) : IsKershawValid2 u₁ u₂ ↔ u₁ ^ 2 < u₂ ∧ u₂ < 1 :=
  Iff.rfl

/-- Necessary strict 1D Kershaw realizability inequality for $N \ge 3$, guarding denominator
positivity (`-1 < u₁ < 1`):
`-u₂ + (u₁ + u₂)² / (1 + u₁) < u₃ < u₂ - (u₁ - u₂)² / (1 - u₁)`. -/
def IsKershawValid3 (u₁ u₂ u₃ : ℝ) : Prop :=
  -1 < u₁ ∧ u₁ < 1 ∧
    -u₂ + (u₁ + u₂) ^ 2 / (1 + u₁) < u₃ ∧ u₃ < u₂ - (u₁ - u₂) ^ 2 / (1 - u₁)

/-- Equivalence unfolding `IsKershawValid3`. -/
@[grind =]
theorem isKershawValid3_iff (u₁ u₂ u₃ : ℝ) :
    IsKershawValid3 u₁ u₂ u₃ ↔
      -1 < u₁ ∧ u₁ < 1 ∧
        -u₂ + (u₁ + u₂) ^ 2 / (1 + u₁) < u₃ ∧ u₃ < u₂ - (u₁ - u₂) ^ 2 / (1 - u₁) :=
  Iff.rfl

/-- Repaired necessary strict 1D Kershaw realizability inequality for $N \ge 4$, guarding
denominator positivity (`u₁² < u₂ < 1`):
`(u₂³ + u₃² - 2 u₁ u₂ u₃) / (u₂ - u₁²) < u₄ < u₂ - (u₁ - u₃)² / (1 - u₂)`. -/
def IsKershawValid4 (u₁ u₂ u₃ u₄ : ℝ) : Prop :=
  u₁ ^ 2 < u₂ ∧ u₂ < 1 ∧
    (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃) / (u₂ - u₁ ^ 2) < u₄ ∧
      u₄ < u₂ - (u₁ - u₃) ^ 2 / (1 - u₂)

/-- Equivalence unfolding `IsKershawValid4`. -/
@[grind =]
theorem isKershawValid4_iff (u₁ u₂ u₃ u₄ : ℝ) :
    IsKershawValid4 u₁ u₂ u₃ u₄ ↔
      u₁ ^ 2 < u₂ ∧ u₂ < 1 ∧
        (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃) / (u₂ - u₁ ^ 2) < u₄ ∧
          u₄ < u₂ - (u₁ - u₃) ^ 2 / (1 - u₂) :=
  Iff.rfl

private lemma integrableOn_continuousOn_mul_Icc {φ g : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc (-1 : ℝ) 1))
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume) :
    IntegrableOn (fun v ↦ φ v * g v) (Set.Icc (-1 : ℝ) 1) volume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hmeas : AEStronglyMeasurable (fun v ↦ φ v * g v)
      ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
    (hφ.aestronglyMeasurable measurableSet_Icc).mul hg_int.aestronglyMeasurable
  refine (hg_int.norm.const_mul (max C 0)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC v hv).trans (le_max_left C 0)) (norm_nonneg _)

private lemma integral_weight_sq_poly_pos_Icc {W g : ℝ → ℝ} {P : Polynomial ℝ}
    (hW_cont : ContinuousOn W (Set.Icc (-1 : ℝ) 1))
    (hW_nn : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ W v)
    (hW_pos : ∀ v ∈ Set.Ioo (-1 : ℝ) 1, 0 < W v)
    (hP_ne : P ≠ 0) (hg_nn : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume)
    (hg_mass : ∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 1) :
    0 < ∫ v in Set.Icc (-1 : ℝ) 1, W v * (P.eval v) ^ 2 * g v ∂volume := by
  have hF_int : IntegrableOn (fun v ↦ W v * (P.eval v) ^ 2 * g v)
      (Set.Icc (-1 : ℝ) 1) volume :=
    integrableOn_continuousOn_mul_Icc
      (hW_cont.mul ((P.continuous.continuousOn).pow 2)) hg_int
  have hF_nn : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)]
      fun v ↦ W v * (P.eval v) ^ 2 * g v := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    exact mul_nonneg (mul_nonneg (hW_nn v hv) (sq_nonneg _)) (hg_nn v hv)
  refine lt_of_le_of_ne (setIntegral_nonneg measurableSet_Icc fun v hv ↦
      mul_nonneg (mul_nonneg (hW_nn v hv) (sq_nonneg _)) (hg_nn v hv)) fun h0 ↦ ?_
  have hF_ae : (fun v ↦ W v * (P.eval v) ^ 2 * g v) =ᵐ[(volume : Measure ℝ).restrict
      (Set.Icc (-1 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hF_nn hF_int).1 h0.symm
  let S : Set ℝ := ({-1, 1} : Set ℝ) ∪ (P.roots.toFinset : Set ℝ)
  have hS_null : (volume : Measure ℝ) S = 0 :=
    ((Set.toFinite ({-1, 1} : Set ℝ)).union (Finset.finite_toSet _)).countable.measure_zero _
  have hS_ae : ∀ᵐ v ∂((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)), v ∉ S := by
    simp only [ae_iff, not_not]
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hS_null) bot_le
  have hg_ae : g =ᵐ[(volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)] 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hF_ae, hS_ae] with v hv hFv hvS
    have hIoo : v ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hv.1 fun h ↦ hvS (Or.inl (Or.inl h.symm)),
      lt_of_le_of_ne hv.2 fun h ↦ hvS (Or.inl (Or.inr h))⟩
    have hP_eval : P.eval v ≠ 0 := fun hr ↦ hvS (Or.inr (Multiset.mem_toFinset.2
      ((Polynomial.mem_roots hP_ne).2 hr)))
    have hcoef : W v * (P.eval v) ^ 2 ≠ 0 :=
      mul_ne_zero (hW_pos v hIoo).ne' (pow_ne_zero 2 hP_eval)
    exact mul_eq_zero.1 hFv |>.resolve_left hcoef
  have hg_zero : ∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 0 := by
    rw [integral_congr_ae hg_ae]; simp
  linarith

private lemma integral_quartic_mul_Icc {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume) (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    ∫ v in Set.Icc (-1 : ℝ) 1,
        (c₀ + c₁ * v + c₂ * v ^ 2 + c₃ * v ^ 3 + c₄ * v ^ 4) * g v ∂volume =
      c₀ * (∫ v in Set.Icc (-1 : ℝ) 1, v ^ 0 * g v ∂volume) +
        c₁ * (∫ v in Set.Icc (-1 : ℝ) 1, v ^ 1 * g v ∂volume) +
        c₂ * (∫ v in Set.Icc (-1 : ℝ) 1, v ^ 2 * g v ∂volume) +
        c₃ * (∫ v in Set.Icc (-1 : ℝ) 1, v ^ 3 * g v ∂volume) +
        c₄ * (∫ v in Set.Icc (-1 : ℝ) 1, v ^ 4 * g v ∂volume) := by
  let h : ℕ → ℝ → ℝ := fun k v ↦ v ^ k * g v
  have hint : ∀ k : ℕ, IntegrableOn (h k) (Set.Icc (-1 : ℝ) 1) volume :=
    fun k ↦ integrableOn_continuousOn_mul_Icc (continuousOn_pow k) hg_int
  have h0 : IntegrableOn (fun v ↦ c₀ * h 0 v) (Set.Icc (-1 : ℝ) 1) volume := (hint 0).const_mul c₀
  have h1 : IntegrableOn (fun v ↦ c₁ * h 1 v) (Set.Icc (-1 : ℝ) 1) volume := (hint 1).const_mul c₁
  have h2 : IntegrableOn (fun v ↦ c₂ * h 2 v) (Set.Icc (-1 : ℝ) 1) volume := (hint 2).const_mul c₂
  have h3 : IntegrableOn (fun v ↦ c₃ * h 3 v) (Set.Icc (-1 : ℝ) 1) volume := (hint 3).const_mul c₃
  have h4 : IntegrableOn (fun v ↦ c₄ * h 4 v) (Set.Icc (-1 : ℝ) 1) volume := (hint 4).const_mul c₄
  have hsum : (fun v ↦ (c₀ + c₁ * v + c₂ * v ^ 2 + c₃ * v ^ 3 + c₄ * v ^ 4) * g v) =
      fun v ↦ (((c₀ * h 0 v + c₁ * h 1 v) + c₂ * h 2 v) + c₃ * h 3 v) + c₄ * h 4 v := by
    ext v; dsimp only [h]; ring
  rw [hsum,
    integral_add (f := fun v ↦ ((c₀ * h 0 v + c₁ * h 1 v) + c₂ * h 2 v) + c₃ * h 3 v)
      (g := fun v ↦ c₄ * h 4 v) (((h0.add h1).add h2).add h3) h4,
    integral_add (f := fun v ↦ (c₀ * h 0 v + c₁ * h 1 v) + c₂ * h 2 v)
      (g := fun v ↦ c₃ * h 3 v) ((h0.add h1).add h2) h3,
    integral_add (f := fun v ↦ c₀ * h 0 v + c₁ * h 1 v)
      (g := fun v ↦ c₂ * h 2 v) (h0.add h1) h2,
    integral_add (f := fun v ↦ c₀ * h 0 v) (g := fun v ↦ c₁ * h 1 v) h0 h1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul]

private lemma kershaw_strict_of_nonneg_integral_one {g : ℝ → ℝ}
    (hg_nn : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume)
    (hg_mass : ∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 1) :
    let u : ℕ → ℝ := fun k ↦ ∫ v in Set.Icc (-1 : ℝ) 1, v ^ k * g v ∂volume
    IsKershawValid1 (u 1) ∧ IsKershawValid2 (u 1) (u 2) ∧
      IsKershawValid3 (u 1) (u 2) (u 3) ∧ IsKershawValid4 (u 1) (u 2) (u 3) (u 4) := by
  intro u
  have hu0 : u 0 = 1 := by simpa [u] using hg_mass
  have hc_one : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) := continuousOn_const
  have hc_sub : ContinuousOn (fun v : ℝ ↦ 1 - v) (Set.Icc (-1 : ℝ) 1) :=
    hc_one.sub continuousOn_id
  have hc_add : ContinuousOn (fun v : ℝ ↦ 1 + v) (Set.Icc (-1 : ℝ) 1) :=
    hc_one.add continuousOn_id
  have hc_sq : ContinuousOn (fun v : ℝ ↦ 1 - v ^ 2) (Set.Icc (-1 : ℝ) 1) :=
    hc_one.sub (continuousOn_pow 2)
  have hw_one : IsKershawValid1 (u 1) := by
    have hp1 := integral_weight_sq_poly_pos_Icc hc_sub (fun v hv ↦ sub_nonneg.2 hv.2)
      (fun v hv ↦ sub_pos.2 hv.2) (one_ne_zero : (1 : Polynomial ℝ) ≠ 0) hg_nn hg_int hg_mass
    have hp2 := integral_weight_sq_poly_pos_Icc hc_add (fun v hv ↦ by linarith [hv.1])
      (fun v hv ↦ by linarith [hv.1]) (one_ne_zero : (1 : Polynomial ℝ) ≠ 0) hg_nn hg_int hg_mass
    have he1 : (fun v ↦ (1 - v) * ((1 : Polynomial ℝ).eval v) ^ 2 * g v) =
        fun v ↦ (1 + (-1) * v + 0 * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4) * g v := by
      ext v; simp only [Polynomial.eval_one]; ring
    have he2 : (fun v ↦ (1 + v) * ((1 : Polynomial ℝ).eval v) ^ 2 * g v) =
        fun v ↦ (1 + 1 * v + 0 * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4) * g v := by
      ext v; simp only [Polynomial.eval_one]; ring
    rw [he1, integral_quartic_mul_Icc hg_int] at hp1
    rw [he2, integral_quartic_mul_Icc hg_int] at hp2
    change 0 < 1 * u 0 + (-1) * u 1 + 0 * u 2 + 0 * u 3 + 0 * u 4 at hp1
    change 0 < 1 * u 0 + 1 * u 1 + 0 * u 2 + 0 * u 3 + 0 * u 4 at hp2
    rw [hu0] at hp1 hp2
    exact ⟨by linarith, by linarith⟩
  have hw_two : IsKershawValid2 (u 1) (u 2) := by
    have hp_upp := integral_weight_sq_poly_pos_Icc hc_sq (fun v hv ↦ by nlinarith [hv.1, hv.2])
      (fun v hv ↦ by nlinarith [hv.1, hv.2]) (one_ne_zero : (1 : Polynomial ℝ) ≠ 0)
      hg_nn hg_int hg_mass
    have he_upp : (fun v ↦ (1 - v ^ 2) * ((1 : Polynomial ℝ).eval v) ^ 2 * g v) =
        fun v ↦ (1 + 0 * v + (-1) * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4) * g v := by
      ext v; simp only [Polynomial.eval_one]; ring
    rw [he_upp, integral_quartic_mul_Icc hg_int] at hp_upp
    change 0 < 1 * u 0 + 0 * u 1 + (-1) * u 2 + 0 * u 3 + 0 * u 4 at hp_upp
    rw [hu0] at hp_upp
    let P2 : Polynomial ℝ := Polynomial.X - Polynomial.C (u 1)
    have hP2_ne : P2 ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0; simp [P2] at hc
    have hp_low := integral_weight_sq_poly_pos_Icc hc_one (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_lt_one) hP2_ne hg_nn hg_int hg_mass
    have he_low : (fun v ↦ 1 * (P2.eval v) ^ 2 * g v) =
        fun v ↦ (u 1 ^ 2 + (-2 * u 1) * v + 1 * v ^ 2 + 0 * v ^ 3 + 0 * v ^ 4) * g v := by
      ext v; simp only [P2, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; ring
    rw [he_low, integral_quartic_mul_Icc hg_int] at hp_low
    change 0 < u 1 ^ 2 * u 0 + (-2 * u 1) * u 1 + 1 * u 2 + 0 * u 3 + 0 * u 4 at hp_low
    rw [hu0] at hp_low
    exact ⟨by linarith, by linarith⟩
  have h1m : 0 < 1 - u 1 := sub_pos.2 hw_one.2
  have h1p : 0 < 1 + u 1 := by linarith [hw_one.1]
  have h2m : 0 < u 2 - u 1 ^ 2 := sub_pos.2 hw_two.1
  have h1m2 : 0 < 1 - u 2 := sub_pos.2 hw_two.2
  have hw_three : IsKershawValid3 (u 1) (u 2) (u 3) := by
    let P_hi : Polynomial ℝ := Polynomial.C (1 - u 1) * Polynomial.X - Polynomial.C (u 1 - u 2)
    have hP_hi : P_hi ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0; simp [P_hi] at hc; linarith
    have hp_hi := integral_weight_sq_poly_pos_Icc hc_sub (fun v hv ↦ sub_nonneg.2 hv.2)
      (fun v hv ↦ sub_pos.2 hv.2) hP_hi hg_nn hg_int hg_mass
    let c := (1 - u 1) ^ 2
    let b := 2 * (1 - u 1) * (u 1 - u 2)
    let a := (u 1 - u 2) ^ 2
    have he_hi : (fun v ↦ (1 - v) * (P_hi.eval v) ^ 2 * g v) =
        fun v ↦ (a + (-(a + b)) * v + (b + c) * v ^ 2 + (-c) * v ^ 3 + 0 * v ^ 4) * g v := by
      ext v
      simp only [P_hi, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, a, b, c]
      ring
    rw [he_hi, integral_quartic_mul_Icc hg_int] at hp_hi
    change 0 < a * u 0 + (-(a + b)) * u 1 + (b + c) * u 2 + (-c) * u 3 + 0 * u 4 at hp_hi
    have hid_hi : a * u 0 + (-(a + b)) * u 1 + (b + c) * u 2 + (-c) * u 3 + 0 * u 4 =
        (1 - u 1) * ((1 - u 1) * (u 2 - u 3) - (u 1 - u 2) ^ 2) := by
      rw [hu0]; dsimp only [a, b, c]; ring
    rw [hid_hi] at hp_hi
    have hhi_lt : u 3 < u 2 - (u 1 - u 2) ^ 2 / (1 - u 1) := by
      have hdiv : 0 < (1 - u 1) * (u 2 - u 3) - (u 1 - u 2) ^ 2 := by nlinarith
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀' h1m]; linarith
    let P_lo : Polynomial ℝ := Polynomial.C (1 + u 1) * Polynomial.X - Polynomial.C (u 1 + u 2)
    have hP_lo : P_lo ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0; simp [P_lo] at hc; linarith
    have hp_lo := integral_weight_sq_poly_pos_Icc hc_add (fun v hv ↦ by linarith [hv.1])
      (fun v hv ↦ by linarith [hv.1]) hP_lo hg_nn hg_int hg_mass
    let c' := (1 + u 1) ^ 2
    let b' := 2 * (1 + u 1) * (u 1 + u 2)
    let a' := (u 1 + u 2) ^ 2
    have he_lo : (fun v ↦ (1 + v) * (P_lo.eval v) ^ 2 * g v) =
        fun v ↦ (a' + (a' - b') * v + (c' - b') * v ^ 2 + c' * v ^ 3 + 0 * v ^ 4) * g v := by
      ext v
      simp only [P_lo, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, a', b', c']
      ring
    rw [he_lo, integral_quartic_mul_Icc hg_int] at hp_lo
    change 0 < a' * u 0 + (a' - b') * u 1 + (c' - b') * u 2 + c' * u 3 + 0 * u 4 at hp_lo
    have hid_lo : a' * u 0 + (a' - b') * u 1 + (c' - b') * u 2 + c' * u 3 + 0 * u 4 =
        (1 + u 1) * ((1 + u 1) * (u 2 + u 3) - (u 1 + u 2) ^ 2) := by
      rw [hu0]; dsimp only [a', b', c']; ring
    rw [hid_lo] at hp_lo
    have hlo_lt : -u 2 + (u 1 + u 2) ^ 2 / (1 + u 1) < u 3 := by
      have hdiv : 0 < (1 + u 1) * (u 2 + u 3) - (u 1 + u 2) ^ 2 := by nlinarith
      rw [neg_add_lt_iff_lt_add, div_lt_iff₀ h1p]; linarith
    exact ⟨hw_one.1, hw_one.2, hlo_lt, hhi_lt⟩
  have hw_four : IsKershawValid4 (u 1) (u 2) (u 3) (u 4) := by
    let P_hi : Polynomial ℝ := Polynomial.C (1 - u 2) * Polynomial.X - Polynomial.C (u 1 - u 3)
    have hP_hi : P_hi ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) h0; simp [P_hi] at hc; linarith
    have hp_hi := integral_weight_sq_poly_pos_Icc hc_sq (fun v hv ↦ by nlinarith [hv.1, hv.2])
      (fun v hv ↦ by nlinarith [hv.1, hv.2]) hP_hi hg_nn hg_int hg_mass
    let c := (1 - u 2) ^ 2
    let b := 2 * (1 - u 2) * (u 1 - u 3)
    let a := (u 1 - u 3) ^ 2
    have he_hi : (fun v ↦ (1 - v ^ 2) * (P_hi.eval v) ^ 2 * g v) =
        fun v ↦ (a + (-b) * v + (c - a) * v ^ 2 + b * v ^ 3 + (-c) * v ^ 4) * g v := by
      ext v
      simp only [P_hi, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, a, b, c]
      ring
    rw [he_hi, integral_quartic_mul_Icc hg_int] at hp_hi
    change 0 < a * u 0 + (-b) * u 1 + (c - a) * u 2 + b * u 3 + (-c) * u 4 at hp_hi
    have hid_hi : a * u 0 + (-b) * u 1 + (c - a) * u 2 + b * u 3 + (-c) * u 4 =
        (1 - u 2) * ((1 - u 2) * (u 2 - u 4) - (u 1 - u 3) ^ 2) := by
      rw [hu0]; dsimp only [a, b, c]; ring
    rw [hid_hi] at hp_hi
    have hhi_lt : u 4 < u 2 - (u 1 - u 3) ^ 2 / (1 - u 2) := by
      have hdiv : 0 < (1 - u 2) * (u 2 - u 4) - (u 1 - u 3) ^ 2 := by nlinarith
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀' h1m2]; linarith
    let Δ := u 2 - u 1 ^ 2
    let A := u 1 * u 2 - u 3
    let B := u 1 * u 3 - u 2 ^ 2
    let P_lo : Polynomial ℝ :=
      Polynomial.C Δ * Polynomial.X ^ 2 + Polynomial.C A * Polynomial.X + Polynomial.C B
    have hP_lo : P_lo ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) h0; simp [P_lo] at hc; linarith
    have hp_lo := integral_weight_sq_poly_pos_Icc hc_one (fun _ _ ↦ zero_le_one)
      (fun _ _ ↦ zero_lt_one) hP_lo hg_nn hg_int hg_mass
    have he_lo : (fun v ↦ 1 * (P_lo.eval v) ^ 2 * g v) = fun v ↦
        (B ^ 2 + (2 * A * B) * v + (A ^ 2 + 2 * Δ * B) * v ^ 2 + (2 * Δ * A) * v ^ 3 +
          Δ ^ 2 * v ^ 4) * g v := by
      ext v
      simp only [P_lo, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [he_lo, integral_quartic_mul_Icc hg_int] at hp_lo
    change 0 < B ^ 2 * u 0 + (2 * A * B) * u 1 + (A ^ 2 + 2 * Δ * B) * u 2 +
        (2 * Δ * A) * u 3 + Δ ^ 2 * u 4 at hp_lo
    have hid_lo : B ^ 2 * u 0 + (2 * A * B) * u 1 + (A ^ 2 + 2 * Δ * B) * u 2 +
        (2 * Δ * A) * u 3 + Δ ^ 2 * u 4 =
        Δ * (Δ * u 4 - (u 2 ^ 3 + u 3 ^ 2 - 2 * u 1 * u 2 * u 3)) := by
      rw [hu0]; dsimp only [Δ, A, B]; ring
    rw [hid_lo] at hp_lo
    have hlo_lt : (u 2 ^ 3 + u 3 ^ 2 - 2 * u 1 * u 2 * u 3) / (u 2 - u 1 ^ 2) < u 4 := by
      have hdiv : 0 < Δ * u 4 - (u 2 ^ 3 + u 3 ^ 2 - 2 * u 1 * u 2 * u 3) := by nlinarith
      rw [div_lt_iff₀ h2m]; linarith
    exact ⟨hw_two.1, hw_two.2, hlo_lt, hhi_lt⟩
  exact ⟨hw_one, hw_two, hw_three, hw_four⟩

/-- Non-strict 1D $M_1$ Kershaw necessity for nonnegative integrable densities on $[-1, 1]$ with
unit mass. -/
theorem kershaw_nonneg_necessary_1 {g : ℝ → ℝ}
    (hg_nn : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume)
    (hg_mass : ∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 1) :
    let u₁ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 1 * g v ∂volume;
    -1 ≤ u₁ ∧ u₁ ≤ 1 := by
  have h := (kershaw_strict_of_nonneg_integral_one hg_nn hg_int hg_mass).1
  exact ⟨h.1.le, h.2.le⟩

/-- Non-strict 1D $M_2$ Kershaw necessity for nonnegative integrable densities on $[-1, 1]$ with
unit mass. -/
theorem kershaw_nonneg_necessary_2 {g : ℝ → ℝ}
    (hg_nn : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume)
    (hg_mass : ∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 1) :
    let u₁ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 1 * g v ∂volume
    let u₂ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 2 * g v ∂volume;
    u₁ ^ 2 ≤ u₂ ∧ u₂ ≤ 1 := by
  have h := (kershaw_strict_of_nonneg_integral_one hg_nn hg_int hg_mass).2.1
  exact ⟨h.1.le, h.2.le⟩

/-- Non-strict 1D $M_3$ Kershaw necessity (with positive-denominator bounds `-1 < u₁ < 1`) for
nonnegative integrable densities on $[-1, 1]$ with unit mass. -/
theorem kershaw_nonneg_necessary_3 {g : ℝ → ℝ}
    (hg_nn : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume)
    (hg_mass : ∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 1) :
    let u₁ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 1 * g v ∂volume
    let u₂ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 2 * g v ∂volume
    let u₃ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 3 * g v ∂volume;
    -1 < u₁ ∧ u₁ < 1 ∧
      -u₂ + (u₁ + u₂) ^ 2 / (1 + u₁) ≤ u₃ ∧ u₃ ≤ u₂ - (u₁ - u₂) ^ 2 / (1 - u₁) := by
  have h := (kershaw_strict_of_nonneg_integral_one hg_nn hg_int hg_mass).2.2.1
  exact ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩

/-- Non-strict 1D $M_4$ Kershaw necessity (repaired bounds with positive-denominator guards
`u₁² < u₂ < 1`) for nonnegative integrable densities on $[-1, 1]$ with unit mass. -/
theorem kershaw_nonneg_necessary_4 {g : ℝ → ℝ}
    (hg_nn : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ g v)
    (hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume)
    (hg_mass : ∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 1) :
    let u₁ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 1 * g v ∂volume
    let u₂ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 2 * g v ∂volume
    let u₃ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 3 * g v ∂volume
    let u₄ := ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 4 * g v ∂volume;
    u₁ ^ 2 < u₂ ∧ u₂ < 1 ∧
      (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃) / (u₂ - u₁ ^ 2) ≤ u₄ ∧
        u₄ ≤ u₂ - (u₁ - u₃) ^ 2 / (1 - u₂) := by
  have h := (kershaw_strict_of_nonneg_integral_one hg_nn hg_int hg_mass).2.2.2
  exact ⟨h.1, h.2.1, h.2.2.1.le, h.2.2.2.le⟩

private lemma mbReducedRealizableSet_monomial_coords {N : ℕ}
    {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis N)) :
    ∃ g : ℝ → ℝ, (∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 < g v) ∧
      IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume ∧
      (∫ v in Set.Icc (-1 : ℝ) 1, g v ∂volume = 1) ∧
      ∀ k : Fin N, r.ofLp k = ∫ v in Set.Icc (-1 : ℝ) 1, v ^ (k.1 + 1) * g v ∂volume := by
  rcases hr with ⟨⟨g, _, hg_pos, hg_smul, hg_int, _, hmom⟩, _⟩
  refine ⟨g, hg_pos, hg_int, ?_, fun k ↦ ?_⟩
  · have h0 := momentVec_ofLp_eq hg_smul 0
    rw [hmom, extendReducedMoment_ofLp_zero] at h0
    simpa [monomialBasis_ofLp] using h0.symm
  · have hk := momentVec_ofLp_eq hg_smul k.succ
    rw [hmom, extendReducedMoment_ofLp_succ] at hk
    simpa [monomialBasis_ofLp, Fin.val_succ] using hk

/-- Strict 1D $M_1$ Kershaw necessity on `mbReducedRealizableSet` for $N \ge 1$. -/
theorem kershaw_strict_necessary_1 {N : ℕ} (hN : 1 ≤ N)
    {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis N)) :
    IsKershawValid1 (r.ofLp ⟨0, hN⟩) := by
  obtain ⟨g, hg_pos, hg_int, hg_mass, hg_coords⟩ := mbReducedRealizableSet_monomial_coords hr
  rw [hg_coords ⟨0, hN⟩]
  exact (kershaw_strict_of_nonneg_integral_one (fun v hv ↦ (hg_pos v hv).le) hg_int hg_mass).1

/-- Strict 1D $M_2$ Kershaw necessity on `mbReducedRealizableSet` for $N \ge 2$. -/
theorem kershaw_strict_necessary_2 {N : ℕ} (hN : 2 ≤ N)
    {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis N)) :
    IsKershawValid2 (r.ofLp ⟨0, by omega⟩) (r.ofLp ⟨1, hN⟩) := by
  obtain ⟨g, hg_pos, hg_int, hg_mass, hg_coords⟩ := mbReducedRealizableSet_monomial_coords hr
  rw [hg_coords ⟨0, by omega⟩, hg_coords ⟨1, hN⟩]
  exact (kershaw_strict_of_nonneg_integral_one (fun v hv ↦ (hg_pos v hv).le) hg_int hg_mass).2.1

/-- Strict 1D $M_3$ Kershaw necessity on `mbReducedRealizableSet` for $N \ge 3$. -/
theorem kershaw_strict_necessary_3 {N : ℕ} (hN : 3 ≤ N)
    {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis N)) :
    IsKershawValid3 (r.ofLp ⟨0, by omega⟩) (r.ofLp ⟨1, by omega⟩) (r.ofLp ⟨2, hN⟩) := by
  obtain ⟨g, hg_pos, hg_int, hg_mass, hg_coords⟩ := mbReducedRealizableSet_monomial_coords hr
  rw [hg_coords ⟨0, by omega⟩, hg_coords ⟨1, by omega⟩, hg_coords ⟨2, hN⟩]
  exact (kershaw_strict_of_nonneg_integral_one (fun v hv ↦ (hg_pos v hv).le) hg_int hg_mass).2.2.1

/-- Strict 1D $M_4$ Kershaw necessity (repaired bounds) on `mbReducedRealizableSet`
for $N \ge 4$. -/
theorem kershaw_strict_necessary_4 {N : ℕ} (hN : 4 ≤ N)
    {r : EuclideanSpace ℝ (Fin N)}
    (hr : r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis N)) :
    IsKershawValid4 (r.ofLp ⟨0, by omega⟩) (r.ofLp ⟨1, by omega⟩) (r.ofLp ⟨2, by omega⟩)
      (r.ofLp ⟨3, hN⟩) := by
  obtain ⟨g, hg_pos, hg_int, hg_mass, hg_coords⟩ := mbReducedRealizableSet_monomial_coords hr
  rw [hg_coords ⟨0, by omega⟩, hg_coords ⟨1, by omega⟩, hg_coords ⟨2, by omega⟩,
    hg_coords ⟨3, hN⟩]
  exact (kershaw_strict_of_nonneg_integral_one (fun v hv ↦ (hg_pos v hv).le) hg_int hg_mass).2.2.2

private lemma integrable_mbRealizable_of_bounded_pos {N : ℕ} {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_pos : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 < g v)
    (hg_bdd : ∃ C, ∀ v ∈ Set.Icc (-1 : ℝ) 1, |g v| ≤ C) :
    IntegrableOn (fun v ↦ g v • monomialBasis N v) (Set.Icc (-1 : ℝ) 1) volume ∧
    IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume ∧
    IntegrableOn (fun v ↦ mbEntropy (g v)) (Set.Icc (-1 : ℝ) 1) volume := by
  obtain ⟨C, hC⟩ := hg_bdd
  have hfin : (volume : Measure ℝ) (Set.Icc (-1 : ℝ) 1) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hg_int : IntegrableOn g (Set.Icc (-1 : ℝ) 1) volume := by
    refine (integrableOn_const hfin (C := max C 0)).mono' hg_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [Real.norm_eq_abs]
    exact (hC v hv).trans (le_max_left C 0)
  have hm_cont : Continuous (monomialBasis N) :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_pow (i : ℕ))
  obtain ⟨Rm, hRm⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hm_cont.continuousOn
  have hg_smul : IntegrableOn (fun v ↦ g v • monomialBasis N v) (Set.Icc (-1 : ℝ) 1) volume := by
    have hsm_meas : AEStronglyMeasurable (fun v ↦ g v • monomialBasis N v)
        ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
      hg_meas.aestronglyMeasurable.smul hm_cont.aestronglyMeasurable
    refine (integrableOn_const hfin (C := max C 0 * max Rm 0)).mono' hsm_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((hC v hv).trans (le_max_left C 0))
      ((hRm v hv).trans (le_max_left Rm 0)) (norm_nonneg _) (by positivity)
  have hg_ent : IntegrableOn (fun v ↦ mbEntropy (g v)) (Set.Icc (-1 : ℝ) 1) volume := by
    have hent_meas : AEStronglyMeasurable (fun v ↦ mbEntropy (g v))
        ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
      ((hg_meas.mul (Real.measurable_log.comp hg_meas)).sub hg_meas).aestronglyMeasurable
    have hcont_ent : Continuous (fun z : ℝ ↦ -Real.negMulLog z - z) :=
      Real.continuous_negMulLog.neg.sub continuous_id
    obtain ⟨Re, hRe⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max C 0)).exists_bound_of_continuousOn
      hcont_ent.continuousOn
    refine (integrableOn_const hfin (C := max Re 0)).mono' hent_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    have heq : mbEntropy (g v) = -Real.negMulLog (g v) - g v := by
      rw [mbEntropy_def, Real.negMulLog_def]; ring
    have hmem : g v ∈ Set.Icc (0 : ℝ) (max C 0) :=
      ⟨(hg_pos v hv).le, (le_abs_self _).trans ((hC v hv).trans (le_max_left C 0))⟩
    rw [heq]
    exact (hRe (g v) hmem).trans (le_max_left Re 0)
  exact ⟨hg_smul, hg_int, hg_ent⟩

private def unifDensity (a b v : ℝ) : ℝ :=
  if v ∈ Set.Icc a b then (b - a)⁻¹ else 0

private lemma measurable_unifDensity (a b : ℝ) : Measurable (unifDensity a b) :=
  Measurable.ite measurableSet_Icc measurable_const measurable_const

private lemma unifDensity_nonneg {a b : ℝ} (hab : a ≤ b) (v : ℝ) : 0 ≤ unifDensity a b v := by
  dsimp only [unifDensity]; split_ifs
  · exact inv_nonneg.2 (sub_nonneg.2 hab)
  · exact le_rfl

private lemma integral_mul_unifDensity_Icc {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (φ : ℝ → ℝ) :
    ∫ v in Set.Icc (-1 : ℝ) 1, φ v * unifDensity a b v ∂volume =
      (b - a)⁻¹ * ∫ v in a..b, φ v := by
  have hsub : Set.Icc a b ⊆ Set.Icc (-1 : ℝ) 1 := fun v hv ↦ ⟨ha.trans hv.1, hv.2.trans hb⟩
  have heq : (fun v ↦ φ v * unifDensity a b v) =
      Set.indicator (Set.Icc a b) (fun w ↦ (b - a)⁻¹ * φ w) := by
    ext v; by_cases hv : v ∈ Set.Icc a b <;> simp [unifDensity, hv, mul_comm]
  rw [heq, setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_const_mul]

private def smearedMoment (c h : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => c
  | 2 => c ^ 2 + h ^ 2 / 3
  | 3 => c ^ 3 + c * h ^ 2
  | 4 => c ^ 4 + 2 * c ^ 2 * h ^ 2 + h ^ 4 / 5
  | _ => 0

private lemma unifDensity_symm_moments4 {c h : ℝ} (hc1 : -1 ≤ c - h) (hh : 0 < h)
    (hc2 : c + h ≤ 1) {k : ℕ} (hk : k ≤ 4) :
    ∫ v in Set.Icc (-1 : ℝ) 1, v ^ k * unifDensity (c - h) (c + h) v ∂volume =
      smearedMoment c h k := by
  rw [integral_mul_unifDensity_Icc hc1 (by linarith) hc2, integral_pow]
  have h2h : c + h - (c - h) = 2 * h := by ring
  have hne : (2 * h : ℝ) ≠ 0 := by positivity
  rw [h2h]
  interval_cases k <;> simp [smearedMoment] <;> field_simp [hne] <;> ring

private def unifFullMoment : ℕ → ℝ
  | 0 => 1
  | 2 => 1 / 3
  | 4 => 1 / 5
  | _ => 0

private lemma unifFullMoment_eq {k : ℕ} (hk : k ≤ 4) :
    ∫ v in Set.Icc (-1 : ℝ) 1, v ^ k * (1 / 2 : ℝ) ∂volume = unifFullMoment k := by
  rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
  interval_cases k <;> norm_num [unifFullMoment]

private lemma realizable_of_discrete_points {N n : ℕ} (hN : N ≤ 4)
    {r : EuclideanSpace ℝ (Fin N)} {ε h : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hh0 : 0 < h) (hh1 : h < 1) (w c : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    (hw_sum : ∑ i, w i = 1) (hc_mem : ∀ i, c i ∈ Set.Icc (-1 : ℝ) 1)
    (hmom : ∀ k : Fin N, ε * unifFullMoment (k.1 + 1) +
      (1 - ε) * ∑ i, w i * smearedMoment ((1 - h) * c i) h (k.1 + 1) = r.ofLp k) :
    r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis N) := by
  let c' : Fin n → ℝ := fun i ↦ (1 - h) * c i
  have h1h : 0 < 1 - h := sub_pos.2 hh1
  have hc'_bd : ∀ i, -1 ≤ c' i - h ∧ c' i + h ≤ 1 := fun i ↦
    ⟨by nlinarith [(hc_mem i).1], by nlinarith [(hc_mem i).2]⟩
  let g : ℝ → ℝ :=
    fun v ↦ ε * (1 / 2) + (1 - ε) * ∑ i : Fin n, w i * unifDensity (c' i - h) (c' i + h) v
  have hg_meas : Measurable g :=
    measurable_const.add (measurable_const.mul
      (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (measurable_unifDensity _ _)))
  have hu_nn : ∀ i v, 0 ≤ unifDensity (c' i - h) (c' i + h) v :=
    fun i v ↦ unifDensity_nonneg (by linarith) v
  have hg_pos : ∀ v ∈ Set.Icc (-1 : ℝ) 1, 0 < g v := fun v _ ↦ by
    have hsum_nn : 0 ≤ ∑ i : Fin n, w i * unifDensity (c' i - h) (c' i + h) v :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nn i) (hu_nn i v)
    dsimp only [g]; nlinarith
  have hu_le : ∀ i v, unifDensity (c' i - h) (c' i + h) v ≤ (2 * h)⁻¹ := fun i v ↦ by
    dsimp only [unifDensity]; split_ifs
    · rw [show c' i + h - (c' i - h) = 2 * h by ring]
    · positivity
  have hg_bdd : ∃ C, ∀ v ∈ Set.Icc (-1 : ℝ) 1, |g v| ≤ C := by
    refine ⟨ε / 2 + (1 - ε) * (2 * h)⁻¹, fun v hv ↦ ?_⟩
    rw [abs_of_pos (hg_pos v hv)]
    have hsum_le : ∑ i : Fin n, w i * unifDensity (c' i - h) (c' i + h) v ≤ (2 * h)⁻¹ := by
      calc ∑ i : Fin n, w i * unifDensity (c' i - h) (c' i + h) v
          ≤ ∑ i : Fin n, w i * (2 * h)⁻¹ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu_le i v) (hw_nn i)
        _ = (2 * h)⁻¹ := by rw [← Finset.sum_mul, hw_sum, one_mul]
    dsimp only [g]; nlinarith
  obtain ⟨hg_smul, hg_int, hg_ent⟩ := integrable_mbRealizable_of_bounded_pos (N := N) (g := g)
    hg_meas hg_pos hg_bdd
  have hmom_int : ∀ k : ℕ, k ≤ 4 →
      ∫ v in Set.Icc (-1 : ℝ) 1, v ^ k * g v ∂volume =
        ε * unifFullMoment k + (1 - ε) * ∑ i : Fin n, w i * smearedMoment (c' i) h k := by
    intro k hk
    have hI0 : IntegrableOn (fun v : ℝ ↦ v ^ k * (ε * (1 / 2))) (Set.Icc (-1 : ℝ) 1) volume :=
      ((continuousOn_pow k).mul continuousOn_const).integrableOn_Icc
    have hIi : ∀ i : Fin n,
        IntegrableOn (fun v ↦ ((1 - ε) * w i) * (v ^ k * unifDensity (c' i - h) (c' i + h) v))
          (Set.Icc (-1 : ℝ) 1) volume := fun i ↦ by
      refine (integrableOn_continuousOn_mul_Icc (continuousOn_pow k) ?_).const_mul _
      refine (integrableOn_const isCompact_Icc.measure_lt_top.ne (C := (2 * h)⁻¹)).mono'
        (measurable_unifDensity _ _).aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_of_nonneg (hu_nn i v)]; exact hu_le i v
    have hsum_eq : (fun v ↦ v ^ k * g v) = fun v ↦ v ^ k * (ε * (1 / 2)) +
        ∑ i : Fin n, ((1 - ε) * w i) * (v ^ k * unifDensity (c' i - h) (c' i + h) v) := by
      ext v; dsimp only [g]
      rw [mul_add, ← mul_assoc (v ^ k) (1 - ε), Finset.mul_sum]
      refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    have hint0 : ∫ v in Set.Icc (-1 : ℝ) 1, v ^ k * (ε * (1 / 2)) ∂volume =
        ε * unifFullMoment k := by
      rw [show (fun v : ℝ ↦ v ^ k * (ε * (1 / 2))) = fun v ↦ ε * (v ^ k * (1 / 2)) from by
          ext v; ring, integral_const_mul, unifFullMoment_eq hk]
    rw [hsum_eq, integral_add hI0 (integrable_finsetSum _ fun i _ ↦ hIi i), hint0,
      integral_finsetSum _ fun i _ ↦ hIi i, Finset.mul_sum]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [integral_const_mul, unifDensity_symm_moments4 (hc'_bd i).1 hh0 (hc'_bd i).2 hk]
    ring
  refine ⟨⟨g, hg_meas, hg_pos, hg_smul, hg_int, hg_ent, ?_⟩, rfl⟩
  ext i; rw [momentVec_ofLp_eq hg_smul i]
  induction i using Fin.cases with
  | zero =>
    simpa [monomialBasis_ofLp, unifFullMoment, smearedMoment, hw_sum] using hmom_int 0 (by omega)
  | succ j =>
    have hj := hmom_int (j.1 + 1) (by omega)
    simp only [monomialBasis_ofLp, Fin.val_succ, extendReducedMoment_ofLp_succ] at hj ⊢
    exact hj.trans (hmom j)

private lemma tendsto_zero_div_one_sub {f : ℝ → ℝ} {L : ℝ}
    (hf : ContinuousAt f 0) (hf0 : f 0 = L) :
    Tendsto (fun t : ℝ ↦ f t / (1 - t)) (𝓝[>] 0) (𝓝 L) := by
  have hc : ContinuousAt (fun t : ℝ ↦ f t / (1 - t)) 0 :=
    hf.div (continuousAt_const.sub continuousAt_id) (by norm_num)
  simpa [hf0] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_zero_div_one_sub_pow {f : ℝ → ℝ} {L : ℝ}
    (hf : ContinuousAt f 0) (hf0 : f 0 = L) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ f t / (1 - t) ^ k) (𝓝[>] 0) (𝓝 L) := by
  have hc : ContinuousAt (fun t : ℝ ↦ f t / (1 - t) ^ k) 0 :=
    hf.div ((continuousAt_const.sub continuousAt_id).pow k) (by norm_num)
  simpa [hf0] using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma exists_small_pos_of_eventually {P : ℝ → Prop} (hP : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) :
    ∃ t : ℝ, 0 < t ∧ t < 1 / 2 ∧ P t := by
  have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt tendsto_const_nhds (by norm_num)
  exact ((eventually_mem_nhdsWithin.and hlt).and hP).exists.imp fun t ⟨⟨ht0, ht1⟩, hpt⟩ ↦
    ⟨ht0, ht1, hpt⟩

private lemma eventually_isKershaw1 {u₁ : ℝ} (h1 : IsKershawValid1 u₁)
    {p₁ : ℝ → ℝ} (hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsKershawValid1 (p₁ t) :=
  (tendsto_const_nhds.eventually_lt hp₁ h1.1).and (hp₁.eventually_lt tendsto_const_nhds h1.2)

private lemma eventually_isKershaw2 {u₁ u₂ : ℝ} (h2 : IsKershawValid2 u₁ u₂)
    {p₁ p₂ : ℝ → ℝ} (hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁))
    (hp₂ : Tendsto p₂ (𝓝[>] 0) (𝓝 u₂)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsKershawValid2 (p₁ t) (p₂ t) :=
  ((hp₁.pow 2).eventually_lt hp₂ h2.1).and (hp₂.eventually_lt tendsto_const_nhds h2.2)

private lemma eventually_isKershaw3 {u₁ u₂ u₃ : ℝ}
    (h1 : IsKershawValid1 u₁) (h2 : IsKershawValid2 u₁ u₂) (h3 : IsKershawValid3 u₁ u₂ u₃)
    {p₁ p₂ p₃ : ℝ → ℝ} (hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁))
    (hp₂ : Tendsto p₂ (𝓝[>] 0) (𝓝 u₂)) (hp₃ : Tendsto p₃ (𝓝[>] 0) (𝓝 u₃)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsKershawValid1 (p₁ t) ∧ IsKershawValid2 (p₁ t) (p₂ t) ∧
      IsKershawValid3 (p₁ t) (p₂ t) (p₃ t) := by
  have h1p : 1 + u₁ ≠ 0 := by linarith [h1.1]
  have h1m : 1 - u₁ ≠ 0 := by linarith [h1.2]
  have hlo := (hp₂.neg.add (((hp₁.add hp₂).pow 2).div (tendsto_const_nhds.add hp₁)
    h1p)).eventually_lt hp₃ h3.2.2.1
  have hhi := hp₃.eventually_lt (hp₂.sub (((hp₁.sub hp₂).pow 2).div
    (tendsto_const_nhds.sub hp₁) h1m)) h3.2.2.2
  filter_upwards [eventually_isKershaw1 h1 hp₁, eventually_isKershaw2 h2 hp₁ hp₂, hlo, hhi]
    with t ht1 ht2 htl hth
  exact ⟨ht1, ht2, ht1.1, ht1.2, htl, hth⟩

private lemma eventually_isKershaw4 {u₁ u₂ u₃ u₄ : ℝ}
    (h1 : IsKershawValid1 u₁) (h2 : IsKershawValid2 u₁ u₂) (h3 : IsKershawValid3 u₁ u₂ u₃)
    (h4 : IsKershawValid4 u₁ u₂ u₃ u₄) {p₁ p₂ p₃ p₄ : ℝ → ℝ}
    (hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁)) (hp₂ : Tendsto p₂ (𝓝[>] 0) (𝓝 u₂))
    (hp₃ : Tendsto p₃ (𝓝[>] 0) (𝓝 u₃)) (hp₄ : Tendsto p₄ (𝓝[>] 0) (𝓝 u₄)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsKershawValid1 (p₁ t) ∧ IsKershawValid2 (p₁ t) (p₂ t) ∧
      IsKershawValid3 (p₁ t) (p₂ t) (p₃ t) ∧ IsKershawValid4 (p₁ t) (p₂ t) (p₃ t) (p₄ t) := by
  have hD : u₂ - u₁ ^ 2 ≠ 0 := by linarith [h2.1]
  have h1m2 : 1 - u₂ ≠ 0 := by linarith [h2.2]
  have hlo := ((((hp₂.pow 3).add (hp₃.pow 2)).sub
      (((tendsto_const_nhds (x := (2 : ℝ)).mul hp₁).mul hp₂).mul hp₃)).div
    (hp₂.sub (hp₁.pow 2)) hD).eventually_lt hp₄ h4.2.2.1
  have hhi := hp₄.eventually_lt
    (hp₂.sub (((hp₁.sub hp₃).pow 2).div (tendsto_const_nhds.sub hp₂) h1m2)) h4.2.2.2
  filter_upwards [eventually_isKershaw3 h1 h2 h3 hp₁ hp₂ hp₃, hlo, hhi] with t
    ⟨ht1, ht2, ht3⟩ htl hth
  exact ⟨ht1, ht2, ht3, ht2.1, ht2.2, htl, hth⟩

private lemma discrete_two_point_of_kershaw3 {u₁ u₂ u₃ : ℝ}
    (h1 : IsKershawValid1 u₁) (h2 : IsKershawValid2 u₁ u₂) (h3 : IsKershawValid3 u₁ u₂ u₃) :
    ∃ w₁ w₂ a b : ℝ, 0 < w₁ ∧ 0 < w₂ ∧ w₁ + w₂ = 1 ∧ -1 < a ∧ a < b ∧ b < 1 ∧
      w₁ * a + w₂ * b = u₁ ∧ w₁ * a ^ 2 + w₂ * b ^ 2 = u₂ ∧ w₁ * a ^ 3 + w₂ * b ^ 3 = u₃ := by
  have hD : 0 < u₂ - u₁ ^ 2 := sub_pos.2 h2.1
  have h1p : 0 < 1 + u₁ := by linarith [h1.1]
  have h1m : 0 < 1 - u₁ := sub_pos.2 h1.2
  let D : ℝ := u₂ - u₁ ^ 2
  let s : ℝ := (u₃ - u₁ * u₂) / D
  let q : ℝ := s * u₁ - u₂
  have hq_eq : q = (u₁ * u₃ - u₂ ^ 2) / D := by dsimp only [q, s, D]; field_simp [hD.ne']; ring
  let Δ : ℝ := (s - 2 * u₁) ^ 2 + 4 * D
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hΔ_eq : Δ = s ^ 2 - 4 * q := by dsimp only [Δ, q, D]; ring
  let a : ℝ := (s - Real.sqrt Δ) / 2
  let b : ℝ := (s + Real.sqrt Δ) / 2
  have hsq_Δ : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  have hbd : -Real.sqrt Δ < s - 2 * u₁ ∧ s - 2 * u₁ < Real.sqrt Δ :=
    ⟨by nlinarith [hsq_Δ, Real.sqrt_nonneg Δ,
        show (s - 2 * u₁) ^ 2 < Δ by dsimp only [Δ]; linarith],
      by nlinarith [hsq_Δ, Real.sqrt_nonneg Δ,
        show (s - 2 * u₁) ^ 2 < Δ by dsimp only [Δ]; linarith]⟩
  have hau : a < u₁ := by dsimp only [a]; linarith
  have hub : u₁ < b := by dsimp only [b]; linarith
  have hab : a < b := hau.trans hub
  have hab_sum : a + b = s := by dsimp only [a, b]; ring
  have hab_mul : a * b = q := by dsimp only [a, b]; nlinarith [hsq_Δ, hΔ_eq]
  have hP1 : 0 < (1 - a) * (1 - b) := by
    have hdiv : (u₁ - u₂) ^ 2 / (1 - u₁) < u₂ - u₃ := by linarith [h3.2.2.2]
    have hnum : 0 < (1 - u₁) * (u₂ - u₃) - (u₁ - u₂) ^ 2 := by
      have := (div_lt_iff₀ h1m).1 hdiv; nlinarith
    rw [show (1 - a) * (1 - b) = 1 - s + q by rw [← hab_sum, ← hab_mul]; ring, hq_eq]
    rw [show 1 - s + (u₁ * u₃ - u₂ ^ 2) / D =
        ((1 - u₁) * (u₂ - u₃) - (u₁ - u₂) ^ 2) / D by dsimp only [s, D]; field_simp [hD.ne']; ring]
    exact div_pos hnum hD
  have hPn1 : 0 < (1 + a) * (1 + b) := by
    have hnum : 0 < (1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2 := by
      have := (div_lt_iff₀ h1p).1 (neg_add_lt_iff_lt_add.1 h3.2.2.1); nlinarith
    rw [show (1 + a) * (1 + b) = 1 + s + q by rw [← hab_sum, ← hab_mul]; ring, hq_eq]
    rw [show 1 + s + (u₁ * u₃ - u₂ ^ 2) / D =
        ((1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2) / D by dsimp only [s, D]; field_simp [hD.ne']; ring]
    exact div_pos hnum hD
  have ha1 : -1 < a := by nlinarith [show 0 < 1 + b by linarith]
  have hb1 : b < 1 := by nlinarith [show 0 < 1 - a by linarith]
  let w₁ : ℝ := (b - u₁) / (b - a)
  let w₂ : ℝ := (u₁ - a) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hsum_w : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; field_simp [hba.ne']; ring
  have hm1 : w₁ * a + w₂ * b = u₁ := by dsimp only [w₁, w₂]; field_simp [hba.ne']; ring
  have ha2 : a ^ 2 = s * a - q := by rw [← hab_sum, ← hab_mul]; ring
  have hb2 : b ^ 2 = s * b - q := by rw [← hab_sum, ← hab_mul]; ring
  have hm2 : w₁ * a ^ 2 + w₂ * b ^ 2 = u₂ := by
    calc w₁ * a ^ 2 + w₂ * b ^ 2 = s * (w₁ * a + w₂ * b) - q * (w₁ + w₂) := by rw [ha2, hb2]; ring
      _ = s * u₁ - q := by rw [hm1, hsum_w, mul_one]
      _ = u₂ := by dsimp only [q]; ring
  have hm3 : w₁ * a ^ 3 + w₂ * b ^ 3 = u₃ := by
    have ha3 : a ^ 3 = s * a ^ 2 - q * a := by rw [← hab_sum, ← hab_mul]; ring
    have hb3 : b ^ 3 = s * b ^ 2 - q * b := by rw [← hab_sum, ← hab_mul]; ring
    rw [ha3, hb3]
    have hlin : w₁ * (s * a ^ 2 - q * a) + w₂ * (s * b ^ 2 - q * b) = s * u₂ - q * u₁ := by
      linear_combination s * hm2 - q * hm1
    rw [hlin]; dsimp only [s, q, D]; field_simp [hD.ne']; ring
  exact ⟨w₁, w₂, a, b, div_pos (sub_pos.2 hub) hba, div_pos (sub_pos.2 hau) hba, hsum_w,
    ha1, hab, hb1, hm1, hm2, hm3⟩

private lemma discrete_three_point_of_kershaw4 {u₁ u₂ u₃ u₄ : ℝ}
    (h1 : IsKershawValid1 u₁) (h2 : IsKershawValid2 u₁ u₂) (h3 : IsKershawValid3 u₁ u₂ u₃)
    (h4 : IsKershawValid4 u₁ u₂ u₃ u₄) :
    ∃ w₀ w₁ w₂ a b : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧ -1 < a ∧ a < b ∧ b < 1 ∧
      w₀ * (-1) + w₁ * a + w₂ * b = u₁ ∧ w₀ * (-1) ^ 2 + w₁ * a ^ 2 + w₂ * b ^ 2 = u₂ ∧
      w₀ * (-1) ^ 3 + w₁ * a ^ 3 + w₂ * b ^ 3 = u₃ ∧
      w₀ * (-1) ^ 4 + w₁ * a ^ 4 + w₂ * b ^ 4 = u₄ := by
  have h1p : 0 < 1 + u₁ := by linarith [h1.1]
  have h1m : 0 < 1 - u₁ := sub_pos.2 h1.2
  have hD : 0 < u₂ - u₁ ^ 2 := sub_pos.2 h2.1
  have h1m2 : 0 < 1 - u₂ := sub_pos.2 h2.2
  let D : ℝ := u₂ - u₁ ^ 2
  let m₁ := (u₁ + u₂) / (1 + u₁)
  let m₂ := (u₂ + u₃) / (1 + u₁)
  let m₃ := (u₃ + u₄) / (1 + u₁)
  have hm_u3_lo : (u₁ + u₂) ^ 2 < (1 + u₁) * (u₂ + u₃) := by
    have := (div_lt_iff₀ h1p).1 (neg_add_lt_iff_lt_add.1 h3.2.2.1); nlinarith
  have hm_u3_hi : (u₁ - u₂) ^ 2 < (1 - u₁) * (u₂ - u₃) := by
    have hdiv : (u₁ - u₂) ^ 2 / (1 - u₁) < u₂ - u₃ := by linarith [h3.2.2.2]
    have := (div_lt_iff₀ h1m).1 hdiv; nlinarith
  have hm_u4_lo : u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃ < D * u₄ := by
    have hlt := (div_lt_iff₀ hD).1 h4.2.2.1; dsimp only [D]
    rw [mul_comm u₄ (u₂ - u₁ ^ 2)] at hlt; exact hlt
  have hm_u4_hi : (u₁ - u₃) ^ 2 < (1 - u₂) * (u₂ - u₄) := by
    have hdiv : (u₁ - u₃) ^ 2 / (1 - u₂) < u₂ - u₄ := by linarith [h4.2.2.2]
    have := (div_lt_iff₀ h1m2).1 hdiv; nlinarith
  have hD2_pos : 0 < (1 + 2 * u₁ + u₂) * (u₂ + 2 * u₃ + u₄) - (u₁ + 2 * u₂ + u₃) ^ 2 := by
    have hid : D * ((1 + 2 * u₁ + u₂) * (u₂ + 2 * u₃ + u₄) - (u₁ + 2 * u₂ + u₃) ^ 2) =
        (1 + 2 * u₁ + u₂) * (D * u₄ - (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃)) +
          ((1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2) ^ 2 := by dsimp only [D]; ring
    have h12 : 0 < 1 + 2 * u₁ + u₂ := by nlinarith
    have hrhs : 0 < (1 + 2 * u₁ + u₂) * (D * u₄ - (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃)) +
        ((1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2)]
    nlinarith
  have hm1 : IsKershawValid1 m₁ := by
    refine ⟨?_, ?_⟩
    · dsimp only [m₁]; rw [lt_div_iff₀ h1p]; nlinarith
    · dsimp only [m₁]; rw [div_lt_one h1p]; linarith [h2.2]
  have hm2 : IsKershawValid2 m₁ m₂ := by
    refine ⟨?_, ?_⟩
    · dsimp only [m₁, m₂]; rw [div_pow, div_lt_div_iff₀ (pow_pos h1p 2) h1p]; nlinarith
    · dsimp only [m₂]; rw [div_lt_one h1p]
      have : 0 < (1 - u₁) * (1 + u₁ - (u₂ + u₃)) := by nlinarith [sq_nonneg (1 - u₂)]
      nlinarith
  have hm3 : IsKershawValid3 m₁ m₂ m₃ := by
    refine ⟨hm1.1, hm1.2, ?_, ?_⟩
    · rw [neg_add_lt_iff_lt_add, div_lt_iff₀ (by linarith [hm1.1] : 0 < 1 + m₁)]
      have hdiff : (m₂ + m₃) * (1 + m₁) - (m₁ + m₂) ^ 2 =
          ((1 + 2 * u₁ + u₂) * (u₂ + 2 * u₃ + u₄) - (u₁ + 2 * u₂ + u₃) ^ 2) / (1 + u₁) ^ 2 := by
        dsimp only [m₁, m₂, m₃]; field_simp [h1p.ne']; ring
      have hpos : 0 < (m₂ + m₃) * (1 + m₁) - (m₁ + m₂) ^ 2 := by rw [hdiff]; positivity
      linarith
    · have hm1_lt : 0 < 1 - m₁ := sub_pos.2 hm1.2
      have hdiff : (m₂ - m₃) * (1 - m₁) - (m₁ - m₂) ^ 2 =
          ((1 - u₂) * (u₂ - u₄) - (u₁ - u₃) ^ 2) / (1 + u₁) ^ 2 := by
        dsimp only [m₁, m₂, m₃]; field_simp [h1p.ne']; ring
      have hpos : 0 < (m₂ - m₃) * (1 - m₁) - (m₁ - m₂) ^ 2 := by rw [hdiff]; positivity
      have hdiv : (m₁ - m₂) ^ 2 / (1 - m₁) < m₂ - m₃ := (div_lt_iff₀ hm1_lt).2 (by linarith)
      linarith
  obtain ⟨q₁, q₂, a, b, hq₁, hq₂, hqsum, ha1, hab, hb1, hqm1, hqm2, hqm3⟩ :=
    discrete_two_point_of_kershaw3 hm1 hm2 hm3
  let w₁ : ℝ := (1 + u₁) * q₁ / (1 + a)
  let w₂ : ℝ := (1 + u₁) * q₂ / (1 + b)
  let w₀ : ℝ := 1 - w₁ - w₂
  have ha1_pos : 0 < 1 + a := by linarith
  have hb1_pos : 0 < 1 + b := by linarith
  have hDm_pos : 0 < m₂ - m₁ ^ 2 := sub_pos.2 hm2.1
  have hab_s : a + b = (m₃ - m₁ * m₂) / (m₂ - m₁ ^ 2) := by
    rw [eq_div_iff hDm_pos.ne']
    rw [← hqm1, ← hqm2, ← hqm3, show q₂ = 1 - q₁ by linarith]
    ring
  have hab_p : a * b = (a + b) * m₁ - m₂ := by
    rw [← hqm1, ← hqm2, show q₂ = 1 - q₁ by linarith]; ring
  have hm_d1 : (1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2 ≠ 0 := by linarith [hm_u3_lo]
  have hDm_eq : m₂ - m₁ ^ 2 = ((1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2) / (1 + u₁) ^ 2 := by
    dsimp only [m₁, m₂]; field_simp [h1p.ne']
  have h1ab : (1 + a) * (1 + b) =
      ((1 + 2 * u₁ + u₂) * (u₂ + 2 * u₃ + u₄) - (u₁ + 2 * u₂ + u₃) ^ 2) /
        ((1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2) := by
    rw [show (1 + a) * (1 + b) = 1 + (a + b) + a * b by ring, hab_p, hab_s, hDm_eq]
    dsimp only [m₁, m₂, m₃]; field_simp [h1p.ne', hm_d1]; ring
  have hnum_id : (1 + a) * (1 + b) - (1 + u₁) * (1 + (a + b) - m₁) =
      (D * u₄ - (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃)) /
        ((1 + u₁) * (u₂ + u₃) - (u₁ + u₂) ^ 2) := by
    rw [h1ab, hab_s, hDm_eq]; dsimp only [m₁, m₂, m₃, D]; field_simp [h1p.ne', hm_d1]; ring
  have hw0_eq : w₀ = (D * u₄ - (u₂ ^ 3 + u₃ ^ 2 - 2 * u₁ * u₂ * u₃)) /
      ((1 + 2 * u₁ + u₂) * (u₂ + 2 * u₃ + u₄) - (u₁ + 2 * u₂ + u₃) ^ 2) := by
    dsimp only [w₀, w₁, w₂]
    have hq_id : q₁ * (1 + b) + q₂ * (1 + a) = 1 + (a + b) - m₁ := by
      linear_combination hqsum - hqm1 + (a + b) * hqsum
    have hdiv : 1 - (1 + u₁) * q₁ / (1 + a) - (1 + u₁) * q₂ / (1 + b) =
        ((1 + a) * (1 + b) - (1 + u₁) * (1 + (a + b) - m₁)) / ((1 + a) * (1 + b)) := by
      rw [← hq_id]; field_simp [ha1_pos.ne', hb1_pos.ne']; ring
    rw [hdiv, hnum_id, h1ab]
    field_simp [hm_d1, hD2_pos.ne']
  have hw0 : 0 < w₀ := by rw [hw0_eq]; exact div_pos (sub_pos.2 hm_u4_lo) hD2_pos
  have hwm0 : w₁ * (1 + a) + w₂ * (1 + b) = 1 + u₁ := by
    dsimp only [w₁, w₂]
    rw [div_mul_cancel₀ _ ha1_pos.ne', div_mul_cancel₀ _ hb1_pos.ne', ← mul_add, hqsum, mul_one]
  have hwm1 : w₁ * (1 + a) * a + w₂ * (1 + b) * b = u₁ + u₂ := by
    dsimp only [w₁, w₂]; field_simp [ha1_pos.ne', hb1_pos.ne']
    rw [hqm1]; dsimp only [m₁]; field_simp [h1p.ne']
  have hwm2 : w₁ * (1 + a) * a ^ 2 + w₂ * (1 + b) * b ^ 2 = u₂ + u₃ := by
    dsimp only [w₁, w₂]; field_simp [ha1_pos.ne', hb1_pos.ne']
    rw [hqm2]; dsimp only [m₂]; field_simp [h1p.ne']
  have hwm3 : w₁ * (1 + a) * a ^ 3 + w₂ * (1 + b) * b ^ 3 = u₃ + u₄ := by
    dsimp only [w₁, w₂]; field_simp [ha1_pos.ne', hb1_pos.ne']
    rw [hqm3]; dsimp only [m₃]; field_simp [h1p.ne']
  have hm1_eq : w₀ * (-1) + w₁ * a + w₂ * b = u₁ := by dsimp only [w₀]; linarith [hwm0]
  have hm2_eq : w₀ * (-1) ^ 2 + w₁ * a ^ 2 + w₂ * b ^ 2 = u₂ := by
    have : w₀ * (-1) ^ 2 + w₁ * a ^ 2 + w₂ * b ^ 2 + (w₀ * (-1) + w₁ * a + w₂ * b) =
        w₁ * (1 + a) * a + w₂ * (1 + b) * b := by ring
    linarith [hm1_eq, hwm1]
  have hm3_eq : w₀ * (-1) ^ 3 + w₁ * a ^ 3 + w₂ * b ^ 3 = u₃ := by
    have : w₀ * (-1) ^ 3 + w₁ * a ^ 3 + w₂ * b ^ 3 + (w₀ * (-1) ^ 2 + w₁ * a ^ 2 + w₂ * b ^ 2) =
        w₁ * (1 + a) * a ^ 2 + w₂ * (1 + b) * b ^ 2 := by ring
    linarith [hm2_eq, hwm2]
  have hm4_eq : w₀ * (-1) ^ 4 + w₁ * a ^ 4 + w₂ * b ^ 4 = u₄ := by
    have : w₀ * (-1) ^ 4 + w₁ * a ^ 4 + w₂ * b ^ 4 + (w₀ * (-1) ^ 3 + w₁ * a ^ 3 + w₂ * b ^ 3) =
        w₁ * (1 + a) * a ^ 3 + w₂ * (1 + b) * b ^ 3 := by ring
    linarith [hm3_eq, hwm3]
  exact ⟨w₀, w₁, w₂, a, b, hw0, div_pos (mul_pos h1p hq₁) ha1_pos,
    div_pos (mul_pos h1p hq₂) hb1_pos, by dsimp only [w₀]; ring, ha1, hab, hb1,
    hm1_eq, hm2_eq, hm3_eq, hm4_eq⟩

/-- Exact characterization of 1D $M_1$ reduced realizable moments:
`r ∈ mbReducedRealizableSet volume (Set.Icc (-1) 1) (monomialBasis 1) ↔ -1 < r 0 ∧ r 0 < 1`.
-/
theorem mem_mbReducedRealizableSet_m1_iff (r : EuclideanSpace ℝ (Fin 1)) :
    r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 1) ↔
      IsKershawValid1 (r.ofLp 0) := by
  refine ⟨fun hr ↦ kershaw_strict_necessary_1 le_rfl hr, fun hr ↦ ?_⟩
  let u₁ : ℝ := r.ofLp 0
  let p₁ : ℝ → ℝ := fun t ↦ u₁ / (1 - t)
  have hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  obtain ⟨ε, hε0, _, hv1⟩ := exists_small_pos_of_eventually (eventually_isKershaw1 hr hp₁)
  have h1ε : 0 < 1 - ε := by linarith
  let v₁ : ℝ := p₁ ε
  let q₁ : ℝ → ℝ := fun t ↦ v₁ / (1 - t)
  have hq₁ : Tendsto q₁ (𝓝[>] 0) (𝓝 v₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  obtain ⟨h, hh0, _, htv1⟩ := exists_small_pos_of_eventually (eventually_isKershaw1 hv1 hq₁)
  have h1h : 0 < 1 - h := by linarith
  let v₁' : ℝ := q₁ h
  refine realizable_of_discrete_points (N := 1) (n := 2) (by omega) hε0 (by linarith) hh0
    (by linarith) ![(1 - v₁') / 2, (1 + v₁') / 2] ![-1, 1]
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith [htv1.1, htv1.2])
    (by simp; ring)
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc] <;> constructor <;> norm_num)
    fun k ↦ ?_
  fin_cases k
  change _ = u₁
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, smearedMoment,
    unifFullMoment]
  dsimp only [v₁', q₁, v₁, p₁]; field_simp [h1ε.ne', h1h.ne']; ring

/-- Every 1D $M_1$ reduced realizable moment satisfies $\norm{\overline{u}^r} \le 1$
(in fact `< 1`). -/
theorem norm_le_one_of_mem_mbReducedRealizableSet_m1 {r : EuclideanSpace ℝ (Fin 1)}
    (hr : r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 1)) :
    ‖r‖ ≤ 1 := by
  have h1 := (mem_mbReducedRealizableSet_m1_iff r).1 hr
  have hsq : ‖r‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    nlinarith [h1.1, h1.2]
  exact le_of_sq_le_sq hsq zero_le_one

/-- Exact characterization of 1D $M_2$ reduced realizable moments:
`r ∈ mbReducedRealizableSet volume (Set.Icc (-1) 1) (monomialBasis 2) ↔ (r 0)^2 < r 1 ∧ r 1 < 1`.
-/
theorem mem_mbReducedRealizableSet_m2_iff (r : EuclideanSpace ℝ (Fin 2)) :
    r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 2) ↔
      IsKershawValid2 (r.ofLp 0) (r.ofLp 1) := by
  refine ⟨fun hr ↦ kershaw_strict_necessary_2 le_rfl hr, fun h2 ↦ ?_⟩
  let u₁ : ℝ := r.ofLp 0; let u₂ : ℝ := r.ofLp 1
  let p₁ : ℝ → ℝ := fun t ↦ u₁ / (1 - t)
  let p₂ : ℝ → ℝ := fun t ↦ (u₂ - t / 3) / (1 - t)
  have hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  have hp₂ : Tendsto p₂ (𝓝[>] 0) (𝓝 u₂) :=
    tendsto_zero_div_one_sub (continuousAt_const.sub (continuousAt_id.div_const 3)) (by simp)
  obtain ⟨ε, hε0, _, hv2⟩ := exists_small_pos_of_eventually (eventually_isKershaw2 h2 hp₁ hp₂)
  have h1ε : 0 < 1 - ε := by linarith
  let v₁ : ℝ := p₁ ε; let v₂ : ℝ := p₂ ε
  let q₁ : ℝ → ℝ := fun t ↦ v₁ / (1 - t)
  let q₂ : ℝ → ℝ := fun t ↦ (v₂ - t ^ 2 / 3) / (1 - t) ^ 2
  have hq₁ : Tendsto q₁ (𝓝[>] 0) (𝓝 v₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  have hq₂ : Tendsto q₂ (𝓝[>] 0) (𝓝 v₂) :=
    tendsto_zero_div_one_sub_pow (continuousAt_const.sub ((continuousAt_id.pow 2).div_const 3))
      (by simp [v₂, p₂]) 2
  obtain ⟨h, hh0, _, htv2⟩ := exists_small_pos_of_eventually (eventually_isKershaw2 hv2 hq₁ hq₂)
  have h1h : 0 < 1 - h := by linarith
  let v₁' : ℝ := q₁ h; let v₂' : ℝ := q₂ h
  have hv1'_abs : -1 < v₁' ∧ v₁' < 1 := by
    have hsq : v₁' ^ 2 < 1 := htv2.1.trans htv2.2
    exact ⟨by nlinarith, by nlinarith⟩
  have hden : 0 < 1 - v₁' ^ 2 := by nlinarith [htv2.1, htv2.2]
  let t : ℝ := (v₂' - v₁' ^ 2) / (1 - v₁' ^ 2)
  have ht0 : 0 < t := div_pos (sub_pos.2 htv2.1) hden
  have ht1 : t < 1 := by dsimp only [t]; rw [div_lt_one hden]; dsimp only [v₂']; linarith [htv2.2]
  refine realizable_of_discrete_points (N := 2) (n := 3) (by omega) hε0 (by linarith) hh0
    (by linarith) ![t * (1 - v₁') / 2, 1 - t, t * (1 + v₁') / 2] ![-1, v₁', 1]
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact div_nonneg (mul_nonneg ht0.le (by linarith [hv1'_abs.2])) (by norm_num)
      · linarith
      · exact div_nonneg (mul_nonneg ht0.le (by linarith [hv1'_abs.1])) (by norm_num))
    (by simp [Fin.sum_univ_three]; ring)
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_Icc] <;>
        exact ⟨by linarith, by linarith⟩)
    fun k ↦ ?_
  fin_cases k <;> simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smearedMoment, unifFullMoment]
  · change _ = u₁
    have ht_id : t * (1 - v₁') / 2 * ((1 - h) * (-1)) + (1 - t) * ((1 - h) * v₁') +
        t * (1 + v₁') / 2 * ((1 - h) * 1) = (1 - h) * v₁' := by ring
    calc ε * 0 + (1 - ε) * (t * (1 - v₁') / 2 * ((1 - h) * (-1)) + (1 - t) * ((1 - h) * v₁') +
            t * (1 + v₁') / 2 * ((1 - h) * 1))
        = (1 - ε) * ((1 - h) * v₁') := by rw [ht_id]; ring
      _ = u₁ := by dsimp only [v₁', q₁, v₁, p₁]; field_simp [h1ε.ne', h1h.ne']
  · change _ = u₂
    have ht_id : t * (1 - v₁') / 2 * ((1 - h) * (-1)) ^ 2 + (1 - t) * ((1 - h) * v₁') ^ 2 +
        t * (1 + v₁') / 2 * ((1 - h) * 1) ^ 2 = (1 - h) ^ 2 * v₂' := by
      dsimp only [t]; field_simp [hden.ne']; ring
    have hw_id : t * (1 - v₁') / 2 + (1 - t) + t * (1 + v₁') / 2 = 1 := by ring
    calc ε * (1 / 3) + (1 - ε) *
            (t * (1 - v₁') / 2 * (((1 - h) * (-1)) ^ 2 + h ^ 2 / 3) +
             (1 - t) * (((1 - h) * v₁') ^ 2 + h ^ 2 / 3) +
             t * (1 + v₁') / 2 * (((1 - h) * 1) ^ 2 + h ^ 2 / 3))
        = ε / 3 + (1 - ε) * ((t * (1 - v₁') / 2 * ((1 - h) * (-1)) ^ 2 +
              (1 - t) * ((1 - h) * v₁') ^ 2 + t * (1 + v₁') / 2 * ((1 - h) * 1) ^ 2) +
              (t * (1 - v₁') / 2 + (1 - t) + t * (1 + v₁') / 2) * h ^ 2 / 3) := by ring
      _ = ε / 3 + (1 - ε) * ((1 - h) ^ 2 * v₂' + h ^ 2 / 3) := by rw [ht_id, hw_id]; ring
      _ = u₂ := by dsimp only [v₂', q₂, v₂, p₂]; field_simp [h1ε.ne', h1h.ne']; ring

/-- Exact characterization of 1D $M_3$ reduced realizable moments on $[-1, 1]$:
`r ∈ mbReducedRealizableSet volume (Icc (-1) 1) (monomialBasis 3)` iff `r` satisfies the strict
1D Kershaw bounds `IsKershawValid1`, `IsKershawValid2`, and `IsKershawValid3`. -/
theorem mem_mbReducedRealizableSet_m3_iff (r : EuclideanSpace ℝ (Fin 3)) :
    r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 3) ↔
      IsKershawValid1 (r.ofLp 0) ∧ IsKershawValid2 (r.ofLp 0) (r.ofLp 1) ∧
        IsKershawValid3 (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) := by
  refine ⟨fun hr ↦ ⟨kershaw_strict_necessary_1 (by omega) hr,
      kershaw_strict_necessary_2 (by omega) hr, kershaw_strict_necessary_3 le_rfl hr⟩,
    fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  let u₁ := r.ofLp 0; let u₂ := r.ofLp 1; let u₃ := r.ofLp 2
  let p₁ : ℝ → ℝ := fun t ↦ u₁ / (1 - t)
  let p₂ : ℝ → ℝ := fun t ↦ (u₂ - t / 3) / (1 - t)
  let p₃ : ℝ → ℝ := fun t ↦ u₃ / (1 - t)
  have hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  have hp₂ : Tendsto p₂ (𝓝[>] 0) (𝓝 u₂) :=
    tendsto_zero_div_one_sub (continuousAt_const.sub (continuousAt_id.div_const 3)) (by simp)
  have hp₃ : Tendsto p₃ (𝓝[>] 0) (𝓝 u₃) := tendsto_zero_div_one_sub continuousAt_const rfl
  obtain ⟨ε, hε0, _, hv1, hv2, hv3⟩ := exists_small_pos_of_eventually
    (eventually_isKershaw3 h1 h2 h3 hp₁ hp₂ hp₃)
  have h1ε : 0 < 1 - ε := by linarith
  let v₁ := p₁ ε; let v₂ := p₂ ε; let v₃ := p₃ ε
  let q₁ : ℝ → ℝ := fun t ↦ v₁ / (1 - t)
  let q₂ : ℝ → ℝ := fun t ↦ (v₂ - t ^ 2 / 3) / (1 - t) ^ 2
  let q₃ : ℝ → ℝ := fun t ↦ (v₃ - v₁ * t ^ 2) / (1 - t) ^ 3
  have hq₁ : Tendsto q₁ (𝓝[>] 0) (𝓝 v₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  have hq₂ : Tendsto q₂ (𝓝[>] 0) (𝓝 v₂) :=
    tendsto_zero_div_one_sub_pow (continuousAt_const.sub ((continuousAt_id.pow 2).div_const 3))
      (by simp [v₂, p₂]) 2
  have hq₃ : Tendsto q₃ (𝓝[>] 0) (𝓝 v₃) :=
    tendsto_zero_div_one_sub_pow
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) (by simp [v₃, p₃]) 3
  obtain ⟨h, hh0, _, htv1, htv2, htv3⟩ := exists_small_pos_of_eventually
    (eventually_isKershaw3 hv1 hv2 hv3 hq₁ hq₂ hq₃)
  have h1h : 0 < 1 - h := by linarith
  obtain ⟨w₁, w₂, a, b, hw₁, hw₂, hwsum, ha1, hab, hb1, hm1, hm2, hm3⟩ :=
    discrete_two_point_of_kershaw3 htv1 htv2 htv3
  refine realizable_of_discrete_points (N := 3) (n := 2) (by omega) hε0 (by linarith) hh0
    (by linarith) ![w₁, w₂] ![a, b]
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> linarith)
    (by simp [hwsum])
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_Icc] <;>
        exact ⟨by linarith, by linarith⟩)
    fun k ↦ ?_
  fin_cases k <;> simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    smearedMoment, unifFullMoment]
  · calc ε * 0 + (1 - ε) * (w₁ * ((1 - h) * a) + w₂ * ((1 - h) * b))
        = (1 - ε) * ((1 - h) * (w₁ * a + w₂ * b)) := by ring
      _ = u₁ := by rw [hm1]; dsimp only [q₁, v₁, p₁]; field_simp [h1ε.ne', h1h.ne']
  · calc ε * (1 / 3) + (1 - ε) * (w₁ * (((1 - h) * a) ^ 2 + h ^ 2 / 3) +
          w₂ * (((1 - h) * b) ^ 2 + h ^ 2 / 3))
        = ε / 3 + (1 - ε) * ((1 - h) ^ 2 * (w₁ * a ^ 2 + w₂ * b ^ 2) +
            (w₁ + w₂) * h ^ 2 / 3) := by ring
      _ = u₂ := by rw [hm2, hwsum]; dsimp only [q₂, v₂, p₂]; field_simp [h1ε.ne', h1h.ne']; ring
  · calc ε * 0 + (1 - ε) * (w₁ * (((1 - h) * a) ^ 3 + (1 - h) * a * h ^ 2) +
          w₂ * (((1 - h) * b) ^ 3 + (1 - h) * b * h ^ 2))
        = (1 - ε) * ((1 - h) ^ 3 * (w₁ * a ^ 3 + w₂ * b ^ 3) +
            (1 - h) * h ^ 2 * (w₁ * a + w₂ * b)) := by ring
      _ = u₃ := by
          rw [hm3, hm1]; dsimp only [q₃, q₁, v₃, v₁, p₃, p₁]
          field_simp [h1ε.ne', h1h.ne']; ring

/-- Exact characterization of 1D $M_4$ reduced realizable moments on $[-1, 1]$:
`r ∈ mbReducedRealizableSet volume (Icc (-1) 1) (monomialBasis 4)` iff `r` satisfies the strict
1D Kershaw bounds `IsKershawValid1`, `IsKershawValid2`, `IsKershawValid3`, and the repaired
`IsKershawValid4`. -/
theorem mem_mbReducedRealizableSet_m4_iff (r : EuclideanSpace ℝ (Fin 4)) :
    r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 4) ↔
      IsKershawValid1 (r.ofLp 0) ∧ IsKershawValid2 (r.ofLp 0) (r.ofLp 1) ∧
        IsKershawValid3 (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) ∧
        IsKershawValid4 (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) (r.ofLp 3) := by
  refine ⟨fun hr ↦ ⟨kershaw_strict_necessary_1 (by omega) hr,
      kershaw_strict_necessary_2 (by omega) hr, kershaw_strict_necessary_3 (by omega) hr,
      kershaw_strict_necessary_4 le_rfl hr⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  let u₁ := r.ofLp 0; let u₂ := r.ofLp 1; let u₃ := r.ofLp 2; let u₄ := r.ofLp 3
  let p₁ : ℝ → ℝ := fun t ↦ u₁ / (1 - t)
  let p₂ : ℝ → ℝ := fun t ↦ (u₂ - t / 3) / (1 - t)
  let p₃ : ℝ → ℝ := fun t ↦ u₃ / (1 - t)
  let p₄ : ℝ → ℝ := fun t ↦ (u₄ - t / 5) / (1 - t)
  have hp₁ : Tendsto p₁ (𝓝[>] 0) (𝓝 u₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  have hp₂ : Tendsto p₂ (𝓝[>] 0) (𝓝 u₂) :=
    tendsto_zero_div_one_sub (continuousAt_const.sub (continuousAt_id.div_const 3)) (by simp)
  have hp₃ : Tendsto p₃ (𝓝[>] 0) (𝓝 u₃) := tendsto_zero_div_one_sub continuousAt_const rfl
  have hp₄ : Tendsto p₄ (𝓝[>] 0) (𝓝 u₄) :=
    tendsto_zero_div_one_sub (continuousAt_const.sub (continuousAt_id.div_const 5)) (by simp)
  obtain ⟨ε, hε0, _, hv1, hv2, hv3, hv4⟩ := exists_small_pos_of_eventually
    (eventually_isKershaw4 h1 h2 h3 h4 hp₁ hp₂ hp₃ hp₄)
  have h1ε : 0 < 1 - ε := by linarith
  let v₁ := p₁ ε; let v₂ := p₂ ε; let v₃ := p₃ ε; let v₄ := p₄ ε
  let M₂ : ℝ → ℝ := fun t ↦ v₂ - t ^ 2 / 3
  let q₁ : ℝ → ℝ := fun t ↦ v₁ / (1 - t)
  let q₂ : ℝ → ℝ := fun t ↦ M₂ t / (1 - t) ^ 2
  let q₃ : ℝ → ℝ := fun t ↦ (v₃ - v₁ * t ^ 2) / (1 - t) ^ 3
  let q₄ : ℝ → ℝ := fun t ↦ (v₄ - 2 * M₂ t * t ^ 2 - t ^ 4 / 5) / (1 - t) ^ 4
  have hM₂ : ContinuousAt M₂ 0 := continuousAt_const.sub ((continuousAt_id.pow 2).div_const 3)
  have hq₁ : Tendsto q₁ (𝓝[>] 0) (𝓝 v₁) := tendsto_zero_div_one_sub continuousAt_const rfl
  have hq₂ : Tendsto q₂ (𝓝[>] 0) (𝓝 v₂) :=
    tendsto_zero_div_one_sub_pow hM₂ (by simp [M₂]) 2
  have hq₃ : Tendsto q₃ (𝓝[>] 0) (𝓝 v₃) :=
    tendsto_zero_div_one_sub_pow
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_id.pow 2))) (by simp [v₃, p₃]) 3
  have hq₄ : Tendsto q₄ (𝓝[>] 0) (𝓝 v₄) :=
    tendsto_zero_div_one_sub_pow
      ((continuousAt_const.sub ((continuousAt_const.mul hM₂).mul (continuousAt_id.pow 2))).sub
        ((continuousAt_id.pow 4).div_const 5)) (by simp [M₂, v₄, p₄]) 4
  obtain ⟨h, hh0, _, htv1, htv2, htv3, htv4⟩ := exists_small_pos_of_eventually
    (eventually_isKershaw4 hv1 hv2 hv3 hv4 hq₁ hq₂ hq₃ hq₄)
  have h1h : 0 < 1 - h := by linarith
  obtain ⟨w₀, w₁, w₂, a, b, hw₀, hw₁, hw₂, hwsum, ha1, hab, hb1, hm1, hm2, hm3, hm4⟩ :=
    discrete_three_point_of_kershaw4 htv1 htv2 htv3 htv4
  refine realizable_of_discrete_points (N := 4) (n := 3) le_rfl hε0 (by linarith) hh0
    (by linarith) ![w₀, w₁, w₂] ![-1, a, b]
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> linarith)
    (by simp [Fin.sum_univ_three, hwsum])
    (fun i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_Icc] <;>
        exact ⟨by linarith, by linarith⟩)
    fun k ↦ ?_
  fin_cases k <;> simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, smearedMoment, unifFullMoment]
  · calc ε * 0 + (1 - ε) * (w₀ * ((1 - h) * (-1)) + w₁ * ((1 - h) * a) + w₂ * ((1 - h) * b))
        = (1 - ε) * ((1 - h) * (w₀ * (-1) + w₁ * a + w₂ * b)) := by ring
      _ = u₁ := by rw [hm1]; dsimp only [q₁, v₁, p₁]; field_simp [h1ε.ne', h1h.ne']
  · calc ε * (1 / 3) + (1 - ε) * (w₀ * (((1 - h) * (-1)) ^ 2 + h ^ 2 / 3) +
          w₁ * (((1 - h) * a) ^ 2 + h ^ 2 / 3) + w₂ * (((1 - h) * b) ^ 2 + h ^ 2 / 3))
        = ε / 3 + (1 - ε) * ((1 - h) ^ 2 * (w₀ * (-1) ^ 2 + w₁ * a ^ 2 + w₂ * b ^ 2) +
            (w₀ + w₁ + w₂) * h ^ 2 / 3) := by ring
      _ = u₂ := by
          rw [hm2, hwsum]; dsimp only [q₂, M₂, v₂, p₂]; field_simp [h1ε.ne', h1h.ne']; ring
  · calc ε * 0 + (1 - ε) * (w₀ * (((1 - h) * (-1)) ^ 3 + (1 - h) * (-1) * h ^ 2) +
          w₁ * (((1 - h) * a) ^ 3 + (1 - h) * a * h ^ 2) +
          w₂ * (((1 - h) * b) ^ 3 + (1 - h) * b * h ^ 2))
        = (1 - ε) * ((1 - h) ^ 3 * (w₀ * (-1) ^ 3 + w₁ * a ^ 3 + w₂ * b ^ 3) +
            (1 - h) * h ^ 2 * (w₀ * (-1) + w₁ * a + w₂ * b)) := by ring
      _ = u₃ := by
          rw [hm3, hm1]; dsimp only [q₃, q₁, v₃, v₁, p₃, p₁]
          field_simp [h1ε.ne', h1h.ne']; ring
  · calc ε * (1 / 5) + (1 - ε) *
          (w₀ * (((1 - h) * (-1)) ^ 4 + 2 * ((1 - h) * (-1)) ^ 2 * h ^ 2 + h ^ 4 / 5) +
           w₁ * (((1 - h) * a) ^ 4 + 2 * ((1 - h) * a) ^ 2 * h ^ 2 + h ^ 4 / 5) +
           w₂ * (((1 - h) * b) ^ 4 + 2 * ((1 - h) * b) ^ 2 * h ^ 2 + h ^ 4 / 5))
        = ε / 5 + (1 - ε) * ((1 - h) ^ 4 * (w₀ * (-1) ^ 4 + w₁ * a ^ 4 + w₂ * b ^ 4) +
            2 * (1 - h) ^ 2 * h ^ 2 * (w₀ * (-1) ^ 2 + w₁ * a ^ 2 + w₂ * b ^ 2) +
            (w₀ + w₁ + w₂) * h ^ 4 / 5) := by ring
      _ = u₄ := by
          rw [hm4, hm2, hwsum]; dsimp only [q₄, q₂, M₂, v₄, v₂, p₄, p₂]
          field_simp [h1ε.ne', h1h.ne']; ring

/-- Erratum predicate capturing the verbatim 1D $N = 4$ Kershaw inequality in line 520 of
`arXiv:2106.09445v1` (`\label{eq_kershaw}`d). -/
def sourceKershawEqDCond (u₁ u₂ u₃ u₄ : ℝ) : Prop :=
  (u₂ ^ 3 - u₃ ^ 2 + 2 * u₁ * u₂ * u₃) / (u₂ - u₁ ^ 2) ≥ u₄ ∧
    u₄ ≥ u₂ - (u₁ - u₃) ^ 2 / (1 - u₂)

/-- **Explicit source erratum counterexample (`\label{eq_kershaw}`d, line 520)**:
the uniform density $g \equiv \frac{1}{2}$ on $[-1, 1]$ generates reduced moments
`r = (0, 1/3, 0, 1/5)`, which satisfy the repaired `IsKershawValid4` bounds (`1/9 < 1/5 < 1/3`)
yet violate BOTH inequalities of `sourceKershawEqDCond` (`1/9 ≥ 1/5` and `1/5 ≥ 1/3`). -/
theorem kershaw_eq_d_counterexample :
    let r : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1 / 3, 0, 1 / 5]
    r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 4) ∧
    IsKershawValid4 (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) (r.ofLp 3) ∧
    ¬ ((r.ofLp 1 ^ 3 - r.ofLp 2 ^ 2 + 2 * r.ofLp 0 * r.ofLp 1 * r.ofLp 2) /
        (r.ofLp 1 - r.ofLp 0 ^ 2) ≥ r.ofLp 3) ∧
    ¬ (r.ofLp 3 ≥ r.ofLp 1 - (r.ofLp 0 - r.ofLp 2) ^ 2 / (1 - r.ofLp 1)) ∧
    ¬ sourceKershawEqDCond (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) (r.ofLp 3) := by
  let r : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1 / 3, 0, 1 / 5]
  let g : ℝ → ℝ := fun _ ↦ 1 / 2
  obtain ⟨hg_smul, hg_int, hg_ent⟩ := integrable_mbRealizable_of_bounded_pos (N := 4) (g := g)
    measurable_const (fun _ _ ↦ by norm_num) ⟨1 / 2, fun _ _ ↦ by norm_num⟩
  have hmom : momentVec volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 4) g =
      extendReducedMoment 1 r := by
    ext i
    rw [momentVec_ofLp_eq hg_smul i]
    have hpow : ∀ k : ℕ,
        ∫ v in Set.Icc (-1 : ℝ) 1, (v ^ k : ℝ) * (1 / 2 : ℝ) ∂volume =
          ((1 : ℝ) ^ (k + 1) - (-1 : ℝ) ^ (k + 1)) / (2 * (k + 1)) := fun k ↦ by
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num), integral_pow, pow_succ (-1 : ℝ) k]
      field_simp [hk1]
    simp only [monomialBasis_ofLp]
    fin_cases i
    · change ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 0 * (1 / 2 : ℝ) ∂volume = 1
      rw [hpow 0]; norm_num
    · change ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 1 * (1 / 2 : ℝ) ∂volume = r.ofLp 0
      rw [hpow 1]; simp [r]
    · change ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 2 * (1 / 2 : ℝ) ∂volume = r.ofLp 1
      rw [hpow 2]; simp [r]; norm_num
    · change ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 3 * (1 / 2 : ℝ) ∂volume = r.ofLp 2
      rw [hpow 3]; simp [r]; norm_num
    · change ∫ v in Set.Icc (-1 : ℝ) 1, v ^ 4 * (1 / 2 : ℝ) ∂volume = r.ofLp 3
      rw [hpow 4]; simp [r]; norm_num
  have hr_mem : r ∈ mbReducedRealizableSet volume (Set.Icc (-1 : ℝ) 1) (monomialBasis 4) :=
    ⟨⟨g, measurable_const, fun _ _ ↦ by norm_num, hg_smul, hg_int, hg_ent, hmom⟩, rfl⟩
  have hr_valid : IsKershawValid4 (r.ofLp 0) (r.ofLp 1) (r.ofLp 2) (r.ofLp 3) :=
    kershaw_strict_necessary_4 le_rfl hr_mem
  have hnot1 : ¬ ((r.ofLp 1 ^ 3 - r.ofLp 2 ^ 2 + 2 * r.ofLp 0 * r.ofLp 1 * r.ofLp 2) /
      (r.ofLp 1 - r.ofLp 0 ^ 2) ≥ r.ofLp 3) := by
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hnot2 : ¬ (r.ofLp 3 ≥ r.ofLp 1 - (r.ofLp 0 - r.ofLp 2) ^ 2 / (1 - r.ofLp 1)) := by
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  exact ⟨hr_mem, hr_valid, hnot1, hnot2, fun hc ↦ hnot1 hc.1⟩

end KershawRealizability

end Papers.arxiv_2106_09445

end
