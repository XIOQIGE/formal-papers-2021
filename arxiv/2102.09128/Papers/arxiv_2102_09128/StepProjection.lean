module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cheng, Jiantang Zhang, Min Zhong,
   "Extract the information from the big data with randomly distributed noise",
   arXiv:2102.09128 (v1), https://arxiv.org/abs/2102.09128v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09128.Setup

import PaperLib.Analysis.Sobolev.IntervalWirtinger
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Cell Averages, Tikhonov Functional, and Coarse-Grid Step-Projection Estimate

This module formalizes under standard Lean axioms the coarse-cell average operators, the
higher-order Tikhonov cost functional, the orthogonal step-function projection `Q_{h_M}`, its sharp
coarse-mesh Poincaré error bound, and a concrete counterexample to the literal fine-mesh constant.

## Main declarations

* `Papers.«arxiv-2102.09128».cellAvgLp`, `Papers.«arxiv-2102.09128».cellAvgWkp`: coarse-cell
  average operators on `L^2(0, 1)` and `H^k(0, 1)`.
* `Papers.«arxiv-2102.09128».tikhonovFunctional`: higher-order Tikhonov regularization functional
  with `k`-th derivative `L^2(0, 1)` penalty.
* `Papers.«arxiv-2102.09128».stepProjFun`, `Papers.«arxiv-2102.09128».stepProjL`,
  `Papers.«arxiv-2102.09128».norm_stepProjL_sq`,
  `Papers.«arxiv-2102.09128».norm_sq_eq_integral_mul_sub_stepProjL_add`,
  `Papers.«arxiv-2102.09128».norm_sub_stepProjL_sq`: `L^2(0, 1)` orthogonal projection onto
  piecewise constants over the coarse grid of size `M`.
* `Papers.«arxiv-2102.09128».norm_sub_stepProjL_le_coarseMesh`,
  `Papers.«arxiv-2102.09128».norm_sub_stepProjL_wkp_le_coarseMesh`: sharp `coarseMesh M`
  Poincaré error estimate for `stepProjL M`.
* `Papers.«arxiv-2102.09128».counterexample_stepProj_fineMesh_id`,
  `Papers.«arxiv-2102.09128».exists_counterexample_stepProj_fineMesh`: concrete `H^2(0, 1)`
  counterexample showing the literal `fineMesh (M * N)` constant fails under `1 < k < M < N`.

## Source correspondence

* `stochastic_submit.tex` (`arXiv:2102.09128v1`):
  * Section 2.1, cell means `M_i(f)` and `\eqref{functional}`: `cellAvgLp`, `cellAvgWkp`,
    `tikhonovFunctional`.
  * Section 3, `\eqref{Q_{h_M}}` and Lemma 3.3 (`\label{lem Q_{h_M}}`): `stepProjFun`,
    `stepProjL`, `norm_stepProjL_sq`, `norm_sq_eq_integral_mul_sub_stepProjL_add`,
    `norm_sub_stepProjL_le_coarseMesh`, `counterexample_stepProj_fineMesh_id`,
    `exists_counterexample_stepProj_fineMesh`.

## Formalization notes

* In `arXiv:2102.09128v1`, Lemma 3.3 (`\label{lem Q_{h_M}}`, lines 368–373) writes the fine mesh
  `h = 1 / L` (`L = M N`) in place of the coarse mesh `h_M = 1 / M` in the step-projection bound
  `‖g - Q_{h_M} g‖_{L^2(0, 1)} ≤ h ‖g'‖_{L^2(0, 1)}`. Because `Q_{h_M}` projects onto step
  functions over the coarse subdivision `Δ` of mesh size `h_M = 1 / M` independently of `N`, the
  correct constant is `h_M = coarseMesh M` (`norm_sub_stepProjL_le_coarseMesh`). At `k = 2`,
  `M = 3`, `N = 4` (satisfying `1 < k`, `k < M`, `k < N`), `g(x) = x` in `H^2(0, 1)` satisfies
  `‖g - Q_{h_3} g‖_{L^2(0, 1)} = 1 / √108 > 1 / 12 = h ‖g'‖_{L^2(0, 1)}`
  (`counterexample_stepProj_fineMesh_id`, `exists_counterexample_stepProj_fineMesh`).
-/

public section
noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval Topology

namespace Papers.arxiv_2102_09128

lemma l2_norm_sq_eq_setIntegral
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖f‖ ^ 2 = ∫ x in Set.Ioo (0 : ℝ) 1, (f x) ^ 2 := by
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, sq_abs]

private lemma integrableOn_sq_of_lp2
    (f : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ (f x) ^ 2) (Set.Ioo (0 : ℝ) 1) volume := by
  simpa only [IntegrableOn, Real.norm_eq_abs, sq_abs] using (Lp.memLp f).norm.integrable_sq

lemma integrableOn_Ioo_of_lp2
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn (g : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  exact (Lp.memLp g).integrable one_le_two

/-- Average value `(1 / coarseMesh M) * ∫_{x_i}^{x_{i+1}} g(x) dx` of `g ∈ L^2(0, 1)` on the `i`-th
coarse cell. -/
@[expose] def cellAvgLp (M : ℕ) (i : Fin M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) : ℝ :=
  (1 / coarseMesh M) * ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), g x
theorem cellAvgLp_def (M : ℕ) (i : Fin M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    cellAvgLp M i g =
      (1 / coarseMesh M) * ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), g x := rfl
theorem cellAvgLp_eq_mul (M : ℕ) (i : Fin M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    cellAvgLp M i g = (M : ℝ) * ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1), g x := by
  rw [cellAvgLp_def, coarseMesh_def, one_div_one_div]

theorem cellAvgLp_eq_setIntegral (M : ℕ) (i : Fin M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    cellAvgLp M i g =
      (1 / coarseMesh M) *
        ∫ x in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)), g x := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [cellAvgLp_def, intervalIntegral.integral_of_le (coarseGrid_lt_succ hM i.val).le,
    integral_Ioc_eq_integral_Ioo]

@[simp, grind =]
theorem cellAvgLp_add (M : ℕ) (i : Fin M)
    (g₁ g₂ : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    cellAvgLp M i (g₁ + g₂) = cellAvgLp M i g₁ + cellAvgLp M i g₂ := by
  have hsub := Ioo_coarseGrid_subset M i
  have hae : ((g₁ + g₂ : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
      fun x ↦ g₁ x + g₂ x :=
    ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add g₁ g₂)
  rw [cellAvgLp_eq_setIntegral, cellAvgLp_eq_setIntegral, cellAvgLp_eq_setIntegral,
    MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_add ((integrableOn_Ioo_of_lp2 g₁).mono_set hsub)
      ((integrableOn_Ioo_of_lp2 g₂).mono_set hsub), mul_add]

@[simp, grind =]
theorem cellAvgLp_smul (M : ℕ) (i : Fin M) (c : ℝ)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    cellAvgLp M i (c • g) = c * cellAvgLp M i g := by
  have hsub := Ioo_coarseGrid_subset M i
  have hae : ((c • g : Lp ℝ 2 _) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
      fun x ↦ c * g x :=
    ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul c g)
  rw [cellAvgLp_eq_setIntegral, cellAvgLp_eq_setIntegral, MeasureTheory.integral_congr_ae hae,
    MeasureTheory.integral_const_mul]
  ring

@[simp, grind =]
theorem cellAvgLp_zero (M : ℕ) (i : Fin M) : cellAvgLp M i 0 = 0 := by
  have hsub := Ioo_coarseGrid_subset M i
  have hae : ((0 : Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
      fun _ ↦ (0 : ℝ) :=
    ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_zero ℝ 2 _)
  rw [cellAvgLp_eq_setIntegral, MeasureTheory.integral_congr_ae hae]; simp

@[simp, grind =]
theorem cellAvgLp_sub (M : ℕ) (i : Fin M)
    (g₁ g₂ : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    cellAvgLp M i (g₁ - g₂) = cellAvgLp M i g₁ - cellAvgLp M i g₂ := by
  rw [sub_eq_add_neg, cellAvgLp_add, ← neg_one_smul ℝ g₂, cellAvgLp_smul]; ring

/-- Coarse-cell average of a Sobolev function `f ∈ H^k(0, 1)`. -/
@[expose] def cellAvgWkp (M k : ℕ) (i : Fin M) (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    ℝ :=
  cellAvgLp M i (TauCeti.Wkp.value k f)
theorem cellAvgWkp_def (M k : ℕ) (i : Fin M) (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    cellAvgWkp M k i f = cellAvgLp M i (TauCeti.Wkp.value k f) := rfl

@[simp, grind =]
theorem cellAvgWkp_add (M k : ℕ) (i : Fin M) (f₁ f₂ : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    cellAvgWkp M k i (f₁ + f₂) = cellAvgWkp M k i f₁ + cellAvgWkp M k i f₂ := by
  rw [cellAvgWkp_def, TauCeti.Wkp.value_add, cellAvgLp_add, ← cellAvgWkp_def, ← cellAvgWkp_def]

@[simp, grind =]
theorem cellAvgWkp_sub (M k : ℕ) (i : Fin M) (f₁ f₂ : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    cellAvgWkp M k i (f₁ - f₂) = cellAvgWkp M k i f₁ - cellAvgWkp M k i f₂ := by
  rw [cellAvgWkp_def, ← TauCeti.Wkp.valueL_apply, map_sub, cellAvgLp_sub,
    TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply, ← cellAvgWkp_def, ← cellAvgWkp_def]

@[simp, grind =]
theorem cellAvgWkp_smul (M k : ℕ) (i : Fin M) (c : ℝ)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    cellAvgWkp M k i (c • f) = c * cellAvgWkp M k i f := by
  rw [cellAvgWkp_def, TauCeti.Wkp.value_smul, cellAvgLp_smul, ← cellAvgWkp_def]

theorem cellAvgWkp_eq_integral_contRep1DL (M k : ℕ) (hk : 1 ≤ k) (i : Fin M)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    cellAvgWkp M k i f =
      (1 / coarseMesh M) *
        ∫ x in coarseGrid M i.val..coarseGrid M (i.val + 1),
          contRep1DL 0 k hk f (Set.projIcc (0 : ℝ) 1 zero_le_one x) := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hae := weakDerivLpL_ae_eq_contRep1DL 0 k hk f
  rw [weakDerivLpL_zero] at hae
  rw [cellAvgWkp_def, cellAvgLp_eq_setIntegral,
    intervalIntegral.integral_of_le (coarseGrid_lt_succ hM i.val).le, integral_Ioc_eq_integral_Ioo]
  exact congrArg _ (MeasureTheory.integral_congr_ae
    (ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i) hae))

/-- Higher-order Tikhonov regularization functional with coarse-cell average data-fitting term and
`k`-th derivative `L^2(0, 1)` penalty. -/
@[expose] def tikhonovFunctional (M k : ℕ) (α : ℝ) (yTilde : Fin M → ℝ)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) : ℝ :=
  (1 / (M : ℝ)) * (∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2) +
    α * ‖weakDerivLpL k k le_rfl f‖ ^ 2
theorem tikhonovFunctional_def (M k : ℕ) (α : ℝ) (yTilde : Fin M → ℝ)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    tikhonovFunctional M k α yTilde f =
      (1 / (M : ℝ)) * (∑ i : Fin M, (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)) ^ 2) +
        α * ‖weakDerivLpL k k le_rfl f‖ ^ 2 := rfl

theorem tikhonovFunctional_nonneg {M k : ℕ} {α : ℝ} (hα : 0 ≤ α) (yTilde : Fin M → ℝ)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    0 ≤ tikhonovFunctional M k α yTilde f :=
  add_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    (mul_nonneg hα (sq_nonneg _))

theorem mul_norm_weakDerivLpL_sq_le_tikhonovFunctional (M k : ℕ) (α : ℝ) (yTilde : Fin M → ℝ)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    α * ‖weakDerivLpL k k le_rfl f‖ ^ 2 ≤ tikhonovFunctional M k α yTilde f := by
  rw [tikhonovFunctional_def]
  linarith [mul_nonneg (show 0 ≤ 1 / (M : ℝ) by positivity)
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (yTilde i - cellAvgLp M i (TauCeti.Wkp.value k f)))]

lemma pairwiseDisjoint_Ioo_coarseGrid (M : ℕ) :
    ((Finset.univ : Finset (Fin M)) : Set (Fin M)).PairwiseDisjoint
      fun i : Fin M ↦ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)) := by
  intro i _ j _ hij
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      by linarith [hxi.2, hxj.1, coarseGrid_mono M (Nat.succ_le_of_lt hlt)]
  · exact Set.disjoint_left.mpr fun _ hxi hxj ↦
      by linarith [hxj.2, hxi.1, coarseGrid_mono M (Nat.succ_le_of_lt hgt)]

private lemma biUnion_Ioo_coarseGrid_ae_eq {M : ℕ} (hM : 1 ≤ M) :
    (⋃ i ∈ (Finset.univ : Finset (Fin M)),
      Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) =ᵐ[volume] Set.Ioo (0 : ℝ) 1 := by
  let U := ⋃ i ∈ (Finset.univ : Finset (Fin M)),
    Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))
  have hsub : U ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ by
    obtain ⟨i, _, hxi⟩ := Set.mem_iUnion₂.mp hx; exact Ioo_coarseGrid_subset M i hxi
  let G : Finset ℝ := Finset.univ.image (fun i : Fin M ↦ coarseGrid M i.val)
  have hdiff : Set.Ioo (0 : ℝ) 1 \ U ⊆ (G : Set ℝ) := fun x ⟨hxI, hxnot⟩ ↦ by
    have hMpos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
    have hxM_nn : 0 ≤ x * (M : ℝ) := mul_nonneg hxI.1.le hMpos.le
    have hk_lt : ⌊x * (M : ℝ)⌋₊ < M :=
      (Nat.floor_lt hxM_nn).mpr (by simpa only [one_mul] using mul_lt_mul_of_pos_right hxI.2 hMpos)
    let i : Fin M := ⟨⌊x * (M : ℝ)⌋₊, hk_lt⟩
    have hle : coarseGrid M i.val ≤ x := (div_le_iff₀ hMpos).mpr (Nat.floor_le hxM_nn)
    have hlt_up : x < coarseGrid M (i.val + 1) := by
      rw [coarseGrid_def, lt_div_iff₀ hMpos]
      simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (x * (M : ℝ))
    rcases eq_or_lt_of_le hle with heq | hlt_low
    · rw [← heq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · have hmemU : x ∈ U := Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, ⟨hlt_low, hlt_up⟩⟩
      exact absurd hmemU hxnot
  have hsub_empty : U \ Set.Ioo (0 : ℝ) 1 ⊆ (∅ : Set ℝ) := fun _ ⟨hxU, hxnot⟩ ↦ hxnot (hsub hxU)
  exact ae_eq_set.mpr ⟨measure_mono_null hsub_empty measure_empty,
    measure_mono_null hdiff (G.finite_toSet.measure_zero volume)⟩

lemma setIntegral_Ioo_eq_sum_coarseGrid {M : ℕ} (hM : 1 ≤ M) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Ioo (0 : ℝ) 1) volume) :
    ∫ x in Set.Ioo (0 : ℝ) 1, F x =
      ∑ i : Fin M, ∫ x in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)), F x := by
  rw [← setIntegral_congr_set (biUnion_Ioo_coarseGrid_ae_eq hM),
    integral_biUnion_finset Finset.univ (fun _ _ ↦ measurableSet_Ioo)
      (pairwiseDisjoint_Ioo_coarseGrid M) (fun i _ ↦ hF.mono_set (Ioo_coarseGrid_subset M i))]

/-- Step function representing the `L^2(0, 1)` projection onto piecewise constants over the `M`
coarse cells. -/
@[expose] def stepProjFun (M : ℕ)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) (x : ℝ) : ℝ :=
  ∑ i : Fin M,
    (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))).indicator
      (fun _ ↦ cellAvgLp M i g) x
theorem stepProjFun_def (M : ℕ) (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
    (x : ℝ) :
    stepProjFun M g x =
      ∑ i : Fin M,
        (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))).indicator
          (fun _ ↦ cellAvgLp M i g) x := rfl

theorem stepProjFun_eq_cellAvgLp (M : ℕ) (i : Fin M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) {x : ℝ}
    (hx : x ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))) :
    stepProjFun M g x = cellAvgLp M i g := by
  rw [stepProjFun_def, Finset.sum_eq_single i]
  · exact Set.indicator_of_mem hx _
  · intro j _ hji
    exact Set.indicator_of_notMem (fun hxj ↦ Set.disjoint_left.mp
      (pairwiseDisjoint_Ioo_coarseGrid M (Finset.mem_univ i) (Finset.mem_univ j) hji.symm) hx hxj) _
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma memLp_stepProjFun (M : ℕ)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    MemLp (stepProjFun M g) 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo 0 1
  have hmeas : Measurable (stepProjFun M g) :=
    Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ioo
  refine MemLp.of_bound hmeas.aestronglyMeasurable
    (∑ i : Fin M, |cellAvgLp M i g|) (ae_of_all _ fun x ↦ ?_)
  rw [stepProjFun_def, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  by_cases hx : x ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx]

private lemma cellAvgLp_sq_le (M : ℕ) (i : Fin M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    coarseMesh M * (cellAvgLp M i g) ^ 2 ≤
      ∫ x in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)), (g x) ^ 2 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hh : 0 < coarseMesh M := coarseMesh_pos hM
  let S := Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))
  let c := cellAvgLp M i g
  have hmeasS : volume.real S = coarseMesh M := by
    rw [Real.volume_real_Ioo_of_le (coarseGrid_lt_succ hM i.val).le, coarseGrid_succ_sub]
  have hint_g : IntegrableOn (g : ℝ → ℝ) S volume :=
    (integrableOn_Ioo_of_lp2 g).mono_set (Ioo_coarseGrid_subset M i)
  have hint_g2 : IntegrableOn (fun x ↦ (g x) ^ 2) S volume :=
    (integrableOn_sq_of_lp2 g).mono_set (Ioo_coarseGrid_subset M i)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c ^ 2) S volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hnonneg : 0 ≤ ∫ x in S, (g x - c) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have h1 : ∫ x in S, (g x - c) ^ 2 = ∫ x in S, ((g x ^ 2 - 2 * c * g x) + c ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hsub_int : ∫ x in S, ((fun t ↦ g t ^ 2) x - (fun t ↦ 2 * c * g t) x) =
      (∫ x in S, g x ^ 2) - 2 * c * ∫ x in S, g x := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_sub hint_g2 (hint_g.const_mul (2 * c))
  have h2 : ∫ x in S, ((g x ^ 2 - 2 * c * g x) + c ^ 2) =
      (∫ x in S, g x ^ 2) - 2 * c * (∫ x in S, g x) + coarseMesh M * c ^ 2 := by
    have hadd := MeasureTheory.integral_add (hint_g2.sub (hint_g.const_mul (2 * c))) hint_const
    change ∫ x in S, ((g x ^ 2 - 2 * c * g x) + c ^ 2) =
      (∫ x in S, ((fun t ↦ g t ^ 2) x - (fun t ↦ 2 * c * g t) x)) + ∫ _ in S, c ^ 2 at hadd
    rw [hadd, hsub_int, setIntegral_const, smul_eq_mul, hmeasS]
  have h_int_eq : ∫ x in S, g x = coarseMesh M * c := by
    dsimp only [S, c]; rw [cellAvgLp_eq_setIntegral]; field_simp [hh.ne']
  have h3 : 2 * c * (∫ x in S, g x) = 2 * coarseMesh M * c ^ 2 := by rw [h_int_eq]; ring
  linarith [hnonneg, h1, h2, h3]

/-- Continuous linear orthogonal projection `Q_{h_M} : L^2(0, 1) →L[ℝ] L^2(0, 1)` onto piecewise
constant step functions on the coarse grid of size `M`. -/
def stepProjL (M : ℕ) :
    MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (memLp_stepProjFun M g).toLp (stepProjFun M g)
      map_add' := fun g₁ g₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_stepProjFun M (g₁ + g₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_stepProjFun M g₁).toLp _) ((memLp_stepProjFun M g₂).toLp _),
          (memLp_stepProjFun M g₁).coeFn_toLp, (memLp_stepProjFun M g₂).coeFn_toLp]
          with x hx hadd hx1 hx2
        rw [hx, hadd, Pi.add_apply, hx1, hx2, stepProjFun_def, stepProjFun_def, stepProjFun_def,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi : x ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))
        · simp [Set.indicator_of_mem hxi, cellAvgLp_add]
        · simp [Set.indicator_of_notMem hxi]
      map_smul' := fun c g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_stepProjFun M (c • g)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_stepProjFun M g).toLp _),
          (memLp_stepProjFun M g).coeFn_toLp] with x hx hsmul hx1
        rw [hx, RingHom.id_apply, hsmul, Pi.smul_apply, smul_eq_mul, hx1, stepProjFun_def,
          stepProjFun_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hxi : x ∈ Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1))
        · simp [Set.indicator_of_mem hxi, cellAvgLp_smul]
        · simp [Set.indicator_of_notMem hxi] }
    1 fun g ↦ by
      rw [one_mul]
      have hsq : ‖(memLp_stepProjFun M g).toLp (stepProjFun M g)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
        rw [l2_norm_sq_eq_setIntegral, l2_norm_sq_eq_setIntegral,
          MeasureTheory.integral_congr_ae (((memLp_stepProjFun M g).coeFn_toLp).mono fun _ hx ↦
            congrArg (· ^ 2) hx)]
        rcases Nat.eq_zero_or_pos M with rfl | hM
        · have h0 : ∀ x, (stepProjFun 0 g x) ^ 2 = 0 := fun x ↦ by simp [stepProjFun_def]
          simp only [h0, integral_zero]
          exact integral_nonneg fun _ ↦ sq_nonneg _
        · have hint_step2 := (integrableOn_sq_of_lp2 ((memLp_stepProjFun M g).toLp _)).congr
            (((memLp_stepProjFun M g).coeFn_toLp).mono fun _ hx ↦ congrArg (· ^ 2) hx)
          rw [setIntegral_Ioo_eq_sum_coarseGrid hM hint_step2,
            setIntegral_Ioo_eq_sum_coarseGrid hM (integrableOn_sq_of_lp2 g)]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
              congrArg (· ^ 2) (stepProjFun_eq_cellAvgLp M i g hx),
            setIntegral_const, smul_eq_mul,
            Real.volume_real_Ioo_of_le (coarseGrid_lt_succ hM i.val).le, coarseGrid_succ_sub]
          exact cellAvgLp_sq_le M i g
      have hle := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at hle

theorem coeFn_stepProjL (M : ℕ)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (stepProjL M g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] stepProjFun M g := by
  unfold stepProjL; exact (memLp_stepProjFun M g).coeFn_toLp

theorem stepProjL_ae_eq_cellAvgLp_on_cell (M : ℕ) (i : Fin M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    (stepProjL M g : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)))]
      fun _ ↦ cellAvgLp M i g := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset M i)
    (coeFn_stepProjL M g), ae_restrict_mem measurableSet_Ioo] with x hx hxI
  rw [hx, stepProjFun_eq_cellAvgLp M i g hxI]

/-- For `1 ≤ M`, `‖stepProjL M g‖ ^ 2 = coarseMesh M * ∑ i : Fin M, (cellAvgLp M i g) ^ 2`. -/
theorem norm_stepProjL_sq {M : ℕ} (hM : 1 ≤ M)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖stepProjL M g‖ ^ 2 = coarseMesh M * ∑ i : Fin M, (cellAvgLp M i g) ^ 2 := by
  rw [l2_norm_sq_eq_setIntegral]
  have hint := (integrableOn_sq_of_lp2 (stepProjL M g)).congr
    ((coeFn_stepProjL M g).mono fun _ hx ↦ congrArg (· ^ 2) hx)
  rw [MeasureTheory.integral_congr_ae ((coeFn_stepProjL M g).mono fun _ hx ↦ congrArg (· ^ 2) hx),
    setIntegral_Ioo_eq_sum_coarseGrid hM hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      congrArg (· ^ 2) (stepProjFun_eq_cellAvgLp M i g hx),
    setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioo_of_le (coarseGrid_lt_succ hM i.val).le, coarseGrid_succ_sub]

lemma integrableOn_mul_of_lp2
    (f h : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    IntegrableOn (fun x ↦ f x * h x) (Set.Ioo (0 : ℝ) 1) volume :=
  ((integrableOn_sq_of_lp2 f).add (integrableOn_sq_of_lp2 h)).mono'
    ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable h))
    (ae_of_all _ fun x ↦ by
      rw [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|f x| - |h x|), sq_abs (f x), sq_abs (h x)])

private lemma integral_mul_stepProjL_eq_norm_sq (M : ℕ)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ∫ x in Set.Ioo (0 : ℝ) 1, g x * stepProjL M g x = ‖stepProjL M g‖ ^ 2 := by
  have hae : (fun x ↦ g x * stepProjL M g x) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ g x * stepProjFun M g x :=
    (coeFn_stepProjL M g).mono fun x hx ↦ congrArg (g x * ·) hx
  have hint_prod := (integrableOn_mul_of_lp2 g (stepProjL M g)).congr hae
  rw [MeasureTheory.integral_congr_ae hae]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · have h0 : stepProjL 0 g = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_stepProjL 0 g, Lp.coeFn_zero ℝ 2 _] with x hx1 hx2
      rw [hx1, hx2]; simp [stepProjFun_def]
    simp [h0, stepProjFun_def]
  · rw [setIntegral_Ioo_eq_sum_coarseGrid hM hint_prod, norm_stepProjL_sq hM g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
        congrArg (g x * ·) (stepProjFun_eq_cellAvgLp M i g hx),
      MeasureTheory.integral_mul_const]
    have hh : 0 < coarseMesh M := coarseMesh_pos hM
    have havg : ∫ x in Set.Ioo (coarseGrid M i.val) (coarseGrid M (i.val + 1)), g x =
        coarseMesh M * cellAvgLp M i g := by
      rw [cellAvgLp_eq_setIntegral]; field_simp [hh.ne']
    rw [havg]; ring

/-- Orthogonal decomposition `‖g‖ ^ 2 = ∫_{(0, 1)} g(x) (g(x) - Q_{h_M} g(x)) dx + ‖Q_{h_M} g‖ ^ 2`
for every `g ∈ L^2(0, 1)`. -/
theorem norm_sq_eq_integral_mul_sub_stepProjL_add (M : ℕ)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖g‖ ^ 2 =
      (∫ x in Set.Ioo (0 : ℝ) 1, g x * (g x - stepProjL M g x)) + ‖stepProjL M g‖ ^ 2 := by
  have hexp : ∫ x in Set.Ioo (0 : ℝ) 1, g x * (g x - stepProjL M g x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, ((g x) ^ 2 - g x * stepProjL M g x) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  rw [hexp, MeasureTheory.integral_sub (integrableOn_sq_of_lp2 g)
      (integrableOn_mul_of_lp2 g (stepProjL M g)),
    integral_mul_stepProjL_eq_norm_sq, l2_norm_sq_eq_setIntegral, sub_add_cancel]

/-- Pythagorean identity `‖g - stepProjL M g‖ ^ 2 = ‖g‖ ^ 2 - ‖stepProjL M g‖ ^ 2`. -/
theorem norm_sub_stepProjL_sq (M : ℕ)
    (g : MeasureTheory.Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ‖g - stepProjL M g‖ ^ 2 = ‖g‖ ^ 2 - ‖stepProjL M g‖ ^ 2 := by
  have hae_sub : (fun x ↦ ((g - stepProjL M g) x) ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ (g x - stepProjL M g x) ^ 2 :=
    (Lp.coeFn_sub g (stepProjL M g)).mono fun x hx ↦ congrArg (· ^ 2) hx
  rw [l2_norm_sq_eq_setIntegral (g - stepProjL M g), MeasureTheory.integral_congr_ae hae_sub]
  have hg2 := integrableOn_sq_of_lp2 g
  have hs2 := integrableOn_sq_of_lp2 (stepProjL M g)
  have hprod := integrableOn_mul_of_lp2 g (stepProjL M g)
  have hexp : ∫ x in Set.Ioo (0 : ℝ) 1, (g x - stepProjL M g x) ^ 2 =
      ∫ x in Set.Ioo (0 : ℝ) 1, ((g x ^ 2 - 2 * (g x * stepProjL M g x)) + stepProjL M g x ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
  have hsub_int : ∫ x in Set.Ioo (0 : ℝ) 1,
      ((fun t ↦ g t ^ 2) x - (fun t ↦ 2 * (g t * stepProjL M g t)) x) =
      (∫ x in Set.Ioo (0 : ℝ) 1, g x ^ 2) -
        2 * ∫ x in Set.Ioo (0 : ℝ) 1, g x * stepProjL M g x := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_sub hg2 (hprod.const_mul 2)
  have hsplit : ∫ x in Set.Ioo (0 : ℝ) 1,
      ((g x ^ 2 - 2 * (g x * stepProjL M g x)) + stepProjL M g x ^ 2) =
      (∫ x in Set.Ioo (0 : ℝ) 1, g x ^ 2) -
        2 * (∫ x in Set.Ioo (0 : ℝ) 1, g x * stepProjL M g x) +
        ∫ x in Set.Ioo (0 : ℝ) 1, stepProjL M g x ^ 2 := by
    have hadd := MeasureTheory.integral_add (hg2.sub (hprod.const_mul 2)) hs2
    change ∫ x in Set.Ioo (0 : ℝ) 1,
      ((g x ^ 2 - 2 * (g x * stepProjL M g x)) + stepProjL M g x ^ 2) =
      (∫ x in Set.Ioo (0 : ℝ) 1,
        ((fun t ↦ g t ^ 2) x - (fun t ↦ 2 * (g t * stepProjL M g t)) x)) +
        ∫ x in Set.Ioo (0 : ℝ) 1, stepProjL M g x ^ 2 at hadd
    rw [hadd, hsub_int]
  rw [hexp, hsplit, integral_mul_stepProjL_eq_norm_sq, ← l2_norm_sq_eq_setIntegral g,
    ← l2_norm_sq_eq_setIntegral (stepProjL M g)]
  ring

/-- Coarse-mesh Poincaré error bound for the step-function projection `stepProjL M`:
for `1 ≤ M` and every `g ∈ H^1(0, 1)`, `‖g - Q_{h_M} g‖_{L^2(0, 1)} ≤ h_M ‖g'‖_{L^2(0, 1)}`. -/
theorem norm_sub_stepProjL_le_coarseMesh {M : ℕ} (hM : 1 ≤ M)
    (g : TauCeti.W1p volume unitIntervalOpen 2) :
    ‖TauCeti.W1p.value g - stepProjL M (TauCeti.W1p.value g)‖ ≤
      coarseMesh M * ‖TauCeti.W1p.gradient g‖ := by
  let v := TauCeti.W1p.value g
  let g' := TauCeti.W1p.gradient g
  have hrhs_nn : 0 ≤ coarseMesh M * ‖g'‖ := mul_nonneg (coarseMesh_nonneg M) (norm_nonneg _)
  have hsq : ‖v - stepProjL M v‖ ^ 2 ≤ (coarseMesh M * ‖g'‖) ^ 2 := by
    rw [l2_norm_sq_eq_setIntegral (v - stepProjL M v), mul_pow, l2_norm_sq_eq_setIntegral g']
    have hae_diff : (fun x ↦ ((v - stepProjL M v) x) ^ 2) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
        fun x ↦ (v x - stepProjFun M v x) ^ 2 := by
      filter_upwards [Lp.coeFn_sub v (stepProjL M v), coeFn_stepProjL M v] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    have hdiff_int := (integrableOn_sq_of_lp2 (v - stepProjL M v)).congr hae_diff
    rw [MeasureTheory.integral_congr_ae hae_diff, setIntegral_Ioo_eq_sum_coarseGrid hM hdiff_int,
      setIntegral_Ioo_eq_sum_coarseGrid hM (integrableOn_sq_of_lp2 g'), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let a := coarseGrid M i.val
    let b := coarseGrid M (i.val + 1)
    have hab : a < b := coarseGrid_lt_succ hM i.val
    let Ui : Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
    have hUi : Ui ≤ unitIntervalOpen := Ioo_coarseGrid_subset M i
    let gi := TauCeti.W1p.restrictL hUi g
    have hval_ae := TauCeti.W1p.value_restrictL_ae hUi g
    have hgrad_ae := TauCeti.W1p.gradient_restrictL_ae hUi g
    have hpoinc := TauCeti.W1p.integral_sub_average_sq_le_length_sq hab gi
    have hmean_eq : average (volume.restrict (Ι a b)) (TauCeti.W1p.value gi : ℝ → ℝ) =
        cellAvgLp M i v := by
      rw [setAverage_eq, uIoc_of_le hab.le, Real.volume_real_Ioc_of_le hab.le,
        coarseGrid_succ_sub, cellAvgLp_eq_setIntegral, smul_eq_mul, one_div,
        integral_Ioc_eq_integral_Ioo]
      exact congrArg _ (MeasureTheory.integral_congr_ae hval_ae)
    rw [hmean_eq, coarseGrid_succ_sub,
      intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at hpoinc
    have hlhs_eq : ∫ x in Set.Ioo a b, (v x - stepProjFun M v x) ^ 2 =
        ∫ x in Set.Ioo a b, (TauCeti.W1p.value gi x - cellAvgLp M i v) ^ 2 := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hval_ae, ae_restrict_mem measurableSet_Ioo] with x hx hxI
      rw [hx, stepProjFun_eq_cellAvgLp M i v hxI]
    have hrhs_eq : ∫ x in Set.Ioo a b, (TauCeti.W1p.gradient gi x) ^ 2 =
        ∫ x in Set.Ioo a b, (g' x) ^ 2 :=
      MeasureTheory.integral_congr_ae (hgrad_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)
    rw [hlhs_eq, ← hrhs_eq]; exact hpoinc
  have hle := sq_le_sq.mp hsq
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hrhs_nn] at hle

/-- Coarse-mesh step-projection bound specialized to `f ∈ H^k(0, 1)` (`1 ≤ k`). -/
theorem norm_sub_stepProjL_wkp_le_coarseMesh {M k : ℕ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (f : TauCeti.Wkp volume unitIntervalOpen 2 k) :
    ‖TauCeti.Wkp.value k f - stepProjL M (TauCeti.Wkp.value k f)‖ ≤
      coarseMesh M * ‖weakDerivLpL 1 k hk f‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  rw [← TauCeti.Wkp.value_firstOrder m f, weakDerivLpL_one_succ m f hk]
  exact norm_sub_stepProjL_le_coarseMesh hM (TauCeti.Wkp.firstOrder m f)

/-- Concrete counterexample on `H^2(0, 1)` (`k = 2, M = 3, N = 4`, so `1 < k < M < N`): for
`g(x) = x`, the literal fine-mesh bound `fineMesh (3 * 4) * ‖g'‖_{L^2(0, 1)}` is strictly smaller
than `‖g - Q_{h_3} g‖_{L^2(0, 1)}`. -/
theorem counterexample_stepProj_fineMesh_id :
    let g : TauCeti.Wkp volume unitIntervalOpen 2 2 :=
      wkpOfContDiffOn 2 (fun x : ℝ ↦ x) contDiff_id.contDiffOn
    fineMesh (3 * 4) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 g)‖ <
      ‖TauCeti.Wkp.value 2 g - stepProjL 3 (TauCeti.Wkp.value 2 g)‖ := by
  intro g
  have hval_ae : (TauCeti.Wkp.value 2 g : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun x ↦ x :=
    value_wkpOfContDiffOn_ae (p := 2) 2 (fun x : ℝ ↦ x) contDiff_id.contDiffOn
  have hgrad_ae : (TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 g) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
    rw [← weakDerivLpL_one_succ 1 g]
    refine (weakDerivLpL_wkpOfContDiffOn_ae (p := 2) 1 2 (by norm_num) (fun x : ℝ ↦ x)
      contDiff_id.contDiffOn).trans ?_
    filter_upwards with _; simp [iteratedDeriv_one]
  have hgrad_sq : ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 g)‖ ^ 2 = 1 := by
    rw [l2_norm_sq_eq_setIntegral,
      MeasureTheory.integral_congr_ae (hgrad_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx)]
    simp [Real.volume_real_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  have hval_sq : ‖TauCeti.Wkp.value 2 g‖ ^ 2 = 1 / 3 := by
    rw [l2_norm_sq_eq_setIntegral,
      MeasureTheory.integral_congr_ae (hval_ae.mono fun _ hx ↦ congrArg (· ^ 2) hx),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 3 / 3) (f' := fun x : ℝ ↦ x ^ 2) (a := (0 : ℝ)) (b := 1)
      (fun x _ ↦ by convert ((hasDerivAt_pow 3 x).div_const 3) using 1; ring)
      ((continuous_pow 2).intervalIntegrable 0 1)
    rw [hftc]; norm_num
  have hcell : ∀ i : Fin 3,
      cellAvgLp 3 i (TauCeti.Wkp.value 2 g) = (2 * (i.val : ℝ) + 1) / 6 := fun i ↦ by
    have hab : coarseGrid 3 i.val ≤ coarseGrid 3 (i.val + 1) :=
      (coarseGrid_lt_succ (by norm_num) i.val).le
    have hsub_ae := ae_restrict_of_ae_restrict_of_subset (Ioo_coarseGrid_subset 3 i) hval_ae
    rw [cellAvgLp_eq_setIntegral, MeasureTheory.integral_congr_ae hsub_ae,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ x ^ 2 / 2) (f' := fun x : ℝ ↦ x)
      (a := coarseGrid 3 i.val) (b := coarseGrid 3 (i.val + 1))
      (fun x _ ↦ by convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring)
      (continuous_id.intervalIntegrable _ _)
    rw [hftc, coarseMesh_def, coarseGrid_def, coarseGrid_def]; push_cast; ring
  have hstep_sq : ‖stepProjL 3 (TauCeti.Wkp.value 2 g)‖ ^ 2 = 35 / 108 := by
    rw [norm_stepProjL_sq (by norm_num) (TauCeti.Wkp.value 2 g), coarseMesh_def,
      Fin.sum_univ_three, hcell 0, hcell 1, hcell 2]
    norm_num
  have hrhs_sq : ‖TauCeti.Wkp.value 2 g - stepProjL 3 (TauCeti.Wkp.value 2 g)‖ ^ 2 = 1 / 108 := by
    rw [norm_sub_stepProjL_sq, hval_sq, hstep_sq]; norm_num
  have hlhs_sq : (fineMesh (3 * 4) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 g)‖) ^ 2 =
      1 / 144 := by
    rw [mul_pow, hgrad_sq, fineMesh_def]; norm_num
  by_contra hnot
  have hsq_le : ‖TauCeti.Wkp.value 2 g - stepProjL 3 (TauCeti.Wkp.value 2 g)‖ ^ 2 ≤
      (fineMesh (3 * 4) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 g)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp hnot) 2
  linarith

/-- Existential witness that the literal `fineMesh (M * N)` constant in the step-projection bound
fails under the standing parameter conditions `1 < k`, `k < M`, `k < N` (`k = 2, M = 3, N = 4`). -/
theorem exists_counterexample_stepProj_fineMesh :
    ∃ (M N : ℕ) (g : TauCeti.Wkp volume unitIntervalOpen 2 2),
      1 < (2 : ℕ) ∧ 2 < M ∧ 2 < N ∧
      fineMesh (M * N) * ‖TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1 g)‖ <
        ‖TauCeti.Wkp.value 2 g - stepProjL M (TauCeti.Wkp.value 2 g)‖ :=
  ⟨3, 4, wkpOfContDiffOn 2 (fun x : ℝ ↦ x) contDiff_id.contDiffOn,
    by norm_num, by norm_num, by norm_num, counterexample_stepProj_fineMesh_id⟩

end Papers.arxiv_2102_09128

end
