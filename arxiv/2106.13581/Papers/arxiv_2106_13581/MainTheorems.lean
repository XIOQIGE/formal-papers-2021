module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenglin Ye, Qianqiao Guo,
   "Differentiability of the $n$-Variable Function Deduced by the Differentiability of the
   $n-1$-Variable Function", arXiv:2106.13581 (v1), https://arxiv.org/abs/2106.13581. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_13581.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# Main Differentiability Theorems (`arXiv:2106.13581v1`)

This module proves the main differentiability theorems for $n$-variable real-valued functions via
hyperplane slices and cascading partial derivatives under standard Lean axioms.

## Main declarations

* `theorem_1_2_slice_differentiableAt`: differentiability of the $(n - 1)$-variable hyperplane
  slice `sliceAt i₀ f a` at `dropCoord i₀ a` whenever `f` is differentiable at `a`.
* `HasUniformCoordDerivAt`, `hasUniformCoordDerivAt_def`,
  `hasUniformCoordDerivAt_of_continuous_partialDeriv`,
  `hasFDerivAt_of_hasUniformCoordDerivAt_of_hasFDerivAt_sliceAt`,
  `differentiableAt_iff_sliceAt_and_uniformCoordDerivAt`: exact characterization of Fréchet
  differentiability at `a` via slice differentiability and uniform coordinate differentiability.
* `hasFDerivAt_of_continuous_partialDeriv_of_hasFDerivAt_sliceAt`,
  `differentiableAt_of_continuous_partialDeriv_of_sliceAt`,
  `differentiableAt_of_continuousOn_partialDeriv_of_sliceAt`: sharp sufficient conditions for
  differentiability from slice differentiability and continuity of the distinguished partial
  derivative on an $n$-dimensional neighborhood of `a`.
* `differentiableAt_of_cascading_continuous_partialDeriv`,
  `differentiableAt_of_cascading_continuous_partialDeriv_ge_two`: cascading slice differentiability
  criterion for `1 ≤ n` and `2 ≤ n`.
* `vec3`, `vec3_zero`, `vec3_one`, `vec3_two`,
  `differentiableAt_three_of_cascading_continuous_partialDeriv`,
  `differentiableAt_three_of_coordinate_slices`: three-dimensional specialization.
* `differentiableAt_of_continuous_all_partialDeriv`,
  `differentiableAt_of_continuousOn_all_partialDeriv`,
  `hasFDerivAt_of_continuous_all_partialDeriv`: classical sufficient condition from continuity of
  all coordinate partial derivatives.

## Source correspondence

* `main.tex` (`arXiv:2106.13581v1`):
  * Proposition 1.1 (``, Zorich 2004):
    `differentiableAt_of_continuous_all_partialDeriv`,
    `differentiableAt_of_continuousOn_all_partialDeriv`,
    `hasFDerivAt_of_continuous_all_partialDeriv`.
  * Theorem 1.2 (``):
    `theorem_1_2_slice_differentiableAt`, `HasUniformCoordDerivAt`,
    `differentiableAt_iff_sliceAt_and_uniformCoordDerivAt`,
    `hasFDerivAt_of_continuous_partialDeriv_of_hasFDerivAt_sliceAt`,
    `differentiableAt_of_continuous_partialDeriv_of_sliceAt`,
    `differentiableAt_of_continuousOn_partialDeriv_of_sliceAt`.
  * Theorem 1.4 (``):
    `differentiableAt_of_cascading_continuous_partialDeriv`,
    `differentiableAt_of_cascading_continuous_partialDeriv_ge_two`.
  * Corollary 1.5 (``):
    `vec3`, `differentiableAt_three_of_cascading_continuous_partialDeriv`,
    `differentiableAt_three_of_coordinate_slices`.

## Formalization Notes

In `arXiv:2106.13581v1`, `Theorem 1.2`, `Theorem 1.4`, and `Corollary 1.5` require an
$n$-dimensional neighborhood and continuity for the distinguished partial derivative in the
sufficient direction and do not admit a converse as stated; see `README.md#formalization-notes`.
-/

public section

open Filter Metric
open scoped Topology

namespace Papers.arxiv_2106_13581

/-! ### 1. Slice Differentiability and Uniform Coordinate Differentiability -/

/-- If `f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ` is differentiable at `a`, then its `n`-variable
hyperplane slice `sliceAt i₀ f a` is differentiable at `dropCoord i₀ a`. -/
theorem theorem_1_2_slice_differentiableAt {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hf : DifferentiableAt ℝ f a) :
    DifferentiableAt ℝ (sliceAt i₀ f a) (dropCoord i₀ a) :=
  differentiableAt_sliceAt_of_differentiableAt i₀ hf

/-- `f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ` has a uniform `i₀`-th coordinate derivative at `a`
if `f` has `i₀`-th partial derivative at `a` and the coordinate difference
`f x - sliceAt i₀ f a (dropCoord i₀ x) - partialDeriv i₀ f a * (x i₀ - a i₀)` is `o(‖x - a‖)` as
`x → a`. -/
def HasUniformCoordDerivAt {n : ℕ} (i₀ : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  HasPartialDerivAt i₀ f a ∧
    (fun x ↦ f x - sliceAt i₀ f a (dropCoord i₀ x) -
      partialDeriv i₀ f a * (x i₀ - a i₀)) =o[𝓝 a] (fun x ↦ x - a)

/-- Definitional characterization of `HasUniformCoordDerivAt`. -/
theorem hasUniformCoordDerivAt_def {n : ℕ} (i₀ : Fin (n + 1))
    (f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ)
    (a : EuclideanSpace ℝ (Fin (n + 1))) :
    HasUniformCoordDerivAt i₀ f a ↔
      HasPartialDerivAt i₀ f a ∧
        (fun x ↦ f x - sliceAt i₀ f a (dropCoord i₀ x) -
          partialDeriv i₀ f a * (x i₀ - a i₀)) =o[𝓝 a] (fun x ↦ x - a) := by
  rw [HasUniformCoordDerivAt]

private theorem norm_insertCoord_sub_lt_of_mem_uIcc {n : ℕ} (i₀ : Fin (n + 1))
    {a x : EuclideanSpace ℝ (Fin (n + 1))} {δ t : ℝ}
    (hx : dist x a < δ) (ht : t ∈ Set.uIcc (a i₀) (x i₀)) :
    dist (insertCoord i₀ t (dropCoord i₀ x)) a < δ := by
  rw [dist_eq_norm] at hx ⊢
  have hnonneg : 0 ≤ ‖x - a‖ := norm_nonneg (x - a)
  have hsub : insertCoord i₀ t (dropCoord i₀ x) - a =
      insertCoord i₀ (t - a i₀) (dropCoord i₀ x - dropCoord i₀ a) := by
    conv_lhs =>
      arg 2
      rw [← insertCoord_dropCoord i₀ a]
    exact (insertCoord_sub i₀ t (a i₀) (dropCoord i₀ x) (dropCoord i₀ a)).symm
  have hsq : ‖insertCoord i₀ t (dropCoord i₀ x) - a‖ ^ 2 ≤ ‖x - a‖ ^ 2 := by
    rw [hsub, norm_sq_insertCoord, norm_sq_eq_coord_add_dropCoord i₀ (x - a), dropCoord_sub]
    simp only [PiLp.sub_apply]
    have habs : |t - a i₀| ≤ |x i₀ - a i₀| := by
      rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr (le_trans h1 h2))]
        exact sub_le_sub_right h2 (a i₀)
      · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr (le_trans h1 h2))]
        linarith
    have hsq_coord : (t - a i₀) ^ 2 ≤ (x i₀ - a i₀) ^ 2 := sq_le_sq.mpr habs
    linarith
  have hnorm : ‖insertCoord i₀ t (dropCoord i₀ x) - a‖ ≤ ‖x - a‖ :=
    (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq
  exact lt_of_le_of_lt hnorm hx

private theorem hasDerivAt_insertCoord {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (y : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hp : HasPartialDerivAt i₀ f (insertCoord i₀ t y)) :
    HasDerivAt (fun s : ℝ ↦ f (insertCoord i₀ s y))
      (partialDeriv i₀ f (insertCoord i₀ t y)) t := by
  have hd : HasDerivAt (fun h : ℝ ↦ f (insertCoord i₀ t y + h • EuclideanSpace.single i₀ 1))
      (partialDeriv i₀ f (insertCoord i₀ t y)) (t - t) := by
    rw [sub_self]
    exact hp.hasDerivAt
  have hshift : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hcomp : HasDerivAt
      ((fun h : ℝ ↦ f (insertCoord i₀ t y + h • EuclideanSpace.single i₀ 1)) ∘
        fun s : ℝ ↦ s - t)
      (partialDeriv i₀ f (insertCoord i₀ t y) * 1) t :=
    HasDerivAt.comp t hd hshift
  have hfun : ((fun h : ℝ ↦ f (insertCoord i₀ t y + h • EuclideanSpace.single i₀ 1)) ∘
      fun s : ℝ ↦ s - t) = fun s : ℝ ↦ f (insertCoord i₀ s y) := by
    ext s
    simp only [Function.comp_apply, ← insertCoord_add_single, add_sub_cancel]
  rwa [hfun, mul_one] at hcomp

/-- Existence of `partialDeriv i₀ f` in a neighborhood of `a` together with continuity of
`partialDeriv i₀ f` at `a` implies `HasUniformCoordDerivAt i₀ f a`. -/
theorem hasUniformCoordDerivAt_of_continuous_partialDeriv {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hpart : ∀ᶠ x in 𝓝 a, HasPartialDerivAt i₀ f x)
    (hcont : ContinuousAt (partialDeriv i₀ f) a) :
    HasUniformCoordDerivAt i₀ f a := by
  rw [hasUniformCoordDerivAt_def]
  refine ⟨hpart.self_of_nhds, Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_⟩
  rcases Metric.eventually_nhds_iff.1 hpart with ⟨δ₁, hδ₁, hpart_ball⟩
  rcases Metric.tendsto_nhds_nhds.1 hcont ε hε with ⟨δ₂, hδ₂, hcont_ball⟩
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x hx ↦ ?_⟩
  have hx₁ : dist x a < δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx₂ : dist x a < δ₂ := lt_of_lt_of_le hx (min_le_right _ _)
  let φ : ℝ → ℝ := fun t ↦ f (insertCoord i₀ t (dropCoord i₀ x)) - partialDeriv i₀ f a * t
  let φ' : ℝ → ℝ := fun t ↦
    partialDeriv i₀ f (insertCoord i₀ t (dropCoord i₀ x)) - partialDeriv i₀ f a
  have hderiv : ∀ t ∈ Set.uIcc (a i₀) (x i₀),
      HasFDerivWithinAt φ (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' t))
        (Set.uIcc (a i₀) (x i₀)) t := by
    intro t ht
    have hmem₁ : dist (insertCoord i₀ t (dropCoord i₀ x)) a < δ₁ :=
      norm_insertCoord_sub_lt_of_mem_uIcc i₀ hx₁ ht
    have hd : HasDerivAt (fun s : ℝ ↦ f (insertCoord i₀ s (dropCoord i₀ x)))
        (partialDeriv i₀ f (insertCoord i₀ t (dropCoord i₀ x))) t :=
      hasDerivAt_insertCoord i₀ (dropCoord i₀ x) t (hpart_ball hmem₁)
    have hlin : HasDerivAt (fun s : ℝ ↦ partialDeriv i₀ f a * s) (partialDeriv i₀ f a) t := by
      simpa using (hasDerivAt_id' t).const_mul (partialDeriv i₀ f a)
    exact (hd.sub hlin).hasDerivWithinAt.hasFDerivWithinAt
  have hbound : ∀ t ∈ Set.uIcc (a i₀) (x i₀),
      ‖ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (φ' t)‖ ≤ ε := by
    intro t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt hε) fun r ↦ ?_
    have hmem₂ : dist (insertCoord i₀ t (dropCoord i₀ x)) a < δ₂ :=
      norm_insertCoord_sub_lt_of_mem_uIcc i₀ hx₂ ht
    have hdist : ‖φ' t‖ ≤ ε := le_of_lt (hcont_ball hmem₂)
    rw [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, norm_smul, mul_comm ε ‖r‖]
    exact mul_le_mul_of_nonneg_left hdist (norm_nonneg r)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    hderiv hbound (convex_uIcc (a i₀) (x i₀)) Set.left_mem_uIcc Set.right_mem_uIcc
  have hφ_sub : φ (x i₀) - φ (a i₀) =
      f x - sliceAt i₀ f a (dropCoord i₀ x) - partialDeriv i₀ f a * (x i₀ - a i₀) := by
    simp only [φ, sliceAt_apply, insertCoord_dropCoord]
    ring
  rw [hφ_sub] at hmvt
  have hcoord_le : ‖x i₀ - a i₀‖ ≤ ‖x - a‖ := by
    rw [Real.norm_eq_abs, ← PiLp.sub_apply]
    exact abs_coord_le_norm i₀ (x - a)
  exact le_trans hmvt (mul_le_mul_of_nonneg_left hcoord_le (le_of_lt hε))

private noncomputable def dropCoordCLM {n : ℕ} (i₀ : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
    (coordSplitCLE i₀).symm.toContinuousLinearMap

private theorem dropCoordCLM_apply {n : ℕ} (i₀ : Fin (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    dropCoordCLM i₀ x = dropCoord i₀ x := by
  simp [dropCoordCLM]

/-- Combines `HasUniformCoordDerivAt i₀ f a` with a Fréchet derivative `g'` of the hyperplane slice
`sliceAt i₀ f a` at `dropCoord i₀ a` to produce the Fréchet derivative of `f` at `a`. -/
theorem hasFDerivAt_of_hasUniformCoordDerivAt_of_hasFDerivAt_sliceAt
    {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hunif : HasUniformCoordDerivAt i₀ f a)
    {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hslice : HasFDerivAt (sliceAt i₀ f a) g' (dropCoord i₀ a)) :
    HasFDerivAt f
      ((partialDeriv i₀ f a • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) +
        g'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
        (coordSplitCLE i₀).symm.toContinuousLinearMap) a := by
  let L₁ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    (partialDeriv i₀ f a • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).comp
      (coordSplitCLE i₀).symm.toContinuousLinearMap
  have hdiff1 : HasFDerivAt (fun x ↦ f x - sliceAt i₀ f a (dropCoord i₀ x)) L₁ a := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have ho := ((hasUniformCoordDerivAt_def i₀ f a).1 hunif).2
    have htend : Tendsto (fun h : EuclideanSpace ℝ (Fin (n + 1)) ↦ a + h) (𝓝 0) (𝓝 a) := by
      simpa using tendsto_const_nhds.add (tendsto_id (x := 𝓝 (0 : EuclideanSpace ℝ (Fin (n + 1)))))
    have ho0 := ho.comp_tendsto htend
    have hfun1 : ((fun x ↦ f x - sliceAt i₀ f a (dropCoord i₀ x) -
        partialDeriv i₀ f a * (x i₀ - a i₀)) ∘ fun h ↦ a + h) =
        fun h ↦ f (a + h) - sliceAt i₀ f a (dropCoord i₀ (a + h)) -
          (f a - sliceAt i₀ f a (dropCoord i₀ a)) - L₁ h := by
      ext h
      simp only [Function.comp_apply, PiLp.add_apply, add_sub_cancel_left, sliceAt_at_dropCoord,
        sub_self, sub_zero, L₁, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        coordSplitCLE_symm_apply, smul_apply, ContinuousLinearMap.coe_fst', smul_eq_mul]
    have hfun2 : ((fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x - a) ∘ fun h ↦ a + h) = id := by
      ext h
      simp
    rwa [hfun1, hfun2] at ho0
  have hdrop : HasFDerivAt (dropCoordCLM i₀) (dropCoordCLM i₀) a :=
    (dropCoordCLM i₀).hasFDerivAt
  have hslice' : HasFDerivAt (sliceAt i₀ f a) g' (dropCoordCLM i₀ a) := by
    rwa [dropCoordCLM_apply]
  have hcomp : HasFDerivAt (fun x ↦ sliceAt i₀ f a (dropCoord i₀ x))
      (g'.comp (dropCoordCLM i₀)) a := by
    simpa only [Function.comp_def, dropCoordCLM_apply] using hslice'.comp a hdrop
  have hsum := hdiff1.add hcomp
  convert hsum using 1
  · ext x
    simp only [Pi.add_apply, sub_add_cancel]
  · ext v
    simp [L₁, dropCoordCLM]

/-- Exact characterization of Fréchet differentiability of `f` at `a` in terms of differentiability
of the hyperplane slice `sliceAt i₀ f a` at `dropCoord i₀ a` and `HasUniformCoordDerivAt i₀ f a`. -/
theorem differentiableAt_iff_sliceAt_and_uniformCoordDerivAt
    {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a : EuclideanSpace ℝ (Fin (n + 1))} :
    DifferentiableAt ℝ f a ↔
      DifferentiableAt ℝ (sliceAt i₀ f a) (dropCoord i₀ a) ∧
        HasUniformCoordDerivAt i₀ f a := by
  refine ⟨fun hf ↦ ⟨theorem_1_2_slice_differentiableAt i₀ hf, ?_⟩, fun ⟨hslice, hunif⟩ ↦ ?_⟩
  · rw [hasUniformCoordDerivAt_def]
    refine ⟨DifferentiableAt.hasPartialDerivAt hf i₀, ?_⟩
    have hf' : HasFDerivAt f (fderiv ℝ f a) a := hf.hasFDerivAt
    have hslice' := hasFDerivAt_sliceAt_of_hasFDerivAt i₀ hf'
    have hdrop : HasFDerivAt (dropCoordCLM i₀) (dropCoordCLM i₀) a :=
      (dropCoordCLM i₀).hasFDerivAt
    have hslice'' : HasFDerivAt (sliceAt i₀ f a)
        ((fderiv ℝ f a).comp ((coordSplitCLE i₀ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))))
        (dropCoordCLM i₀ a) := by
      rwa [dropCoordCLM_apply]
    have hcomp : HasFDerivAt (fun x ↦ sliceAt i₀ f a (dropCoord i₀ x))
        (((fderiv ℝ f a).comp ((coordSplitCLE i₀ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1))).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))).comp (dropCoordCLM i₀))
        a := by
      simpa only [Function.comp_def, dropCoordCLM_apply] using hslice''.comp a hdrop
    have hdiff := hf'.sub hcomp
    have hlin : ∀ v : EuclideanSpace ℝ (Fin (n + 1)),
        (fderiv ℝ f a -
          ((fderiv ℝ f a).comp ((coordSplitCLE i₀ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
            EuclideanSpace ℝ (Fin (n + 1))).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))).comp
            (dropCoordCLM i₀)) v =
          partialDeriv i₀ f a * v i₀ := by
      intro v
      simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, dropCoordCLM_apply, ContinuousLinearMap.inr_apply,
        coordSplitCLE_apply]
      have hv : v - insertCoord i₀ 0 (dropCoord i₀ v) =
          v i₀ • EuclideanSpace.single i₀ (1 : ℝ) := by
        ext k
        refine Fin.succAboveCases i₀ ?_ ?_ k <;> simp
      rw [← map_sub, hv, map_smul, smul_eq_mul, ← DifferentiableAt.partialDeriv_eq hf i₀,
        mul_comm]
    have ho := hdiff.isLittleO
    have hfun : (fun x ↦ f x - sliceAt i₀ f a (dropCoord i₀ x) -
        partialDeriv i₀ f a * (x i₀ - a i₀)) =
        fun x ↦ (f - fun y ↦ sliceAt i₀ f a (dropCoord i₀ y)) x -
          (f - fun y ↦ sliceAt i₀ f a (dropCoord i₀ y)) a -
          (fderiv ℝ f a -
            ((fderiv ℝ f a).comp ((coordSplitCLE i₀ : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
              EuclideanSpace ℝ (Fin (n + 1))).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n))))).comp
              (dropCoordCLM i₀)) (x - a) := by
      ext x
      simp only [Pi.sub_apply, sliceAt_at_dropCoord, sub_self, sub_zero, hlin (x - a),
        PiLp.sub_apply]
    rwa [hfun]
  · exact (hasFDerivAt_of_hasUniformCoordDerivAt_of_hasFDerivAt_sliceAt i₀ hunif
      hslice.hasFDerivAt).differentiableAt

/-! ### 2. Sharp Repaired Theorem 1.2 -/

/-- If `f` has `i₀`-th partial derivative in a neighborhood of `a`, `partialDeriv i₀ f` is
continuous at `a`, and the hyperplane slice `sliceAt i₀ f a` has Fréchet derivative `g'` at
`dropCoord i₀ a`, then `f` has the assembled Fréchet derivative at `a`. -/
theorem hasFDerivAt_of_continuous_partialDeriv_of_hasFDerivAt_sliceAt
    {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hpart : ∀ᶠ x in 𝓝 a, HasPartialDerivAt i₀ f x)
    (hcont : ContinuousAt (partialDeriv i₀ f) a)
    {g' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (hslice : HasFDerivAt (sliceAt i₀ f a) g' (dropCoord i₀ a)) :
    HasFDerivAt f
      ((partialDeriv i₀ f a • ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n)) +
        g'.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin n)))).comp
        (coordSplitCLE i₀).symm.toContinuousLinearMap) a :=
  hasFDerivAt_of_hasUniformCoordDerivAt_of_hasFDerivAt_sliceAt i₀
    (hasUniformCoordDerivAt_of_continuous_partialDeriv i₀ hpart hcont) hslice

/-- If `f` has `i₀`-th partial derivative in a neighborhood of `a`, `partialDeriv i₀ f` is
continuous at `a`, and the hyperplane slice `sliceAt i₀ f a` is differentiable at `dropCoord i₀ a`,
then `f` is differentiable at `a`. -/
theorem differentiableAt_of_continuous_partialDeriv_of_sliceAt
    {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (hpart : ∀ᶠ x in 𝓝 a, HasPartialDerivAt i₀ f x)
    (hcont : ContinuousAt (partialDeriv i₀ f) a)
    (hslice : DifferentiableAt ℝ (sliceAt i₀ f a) (dropCoord i₀ a)) :
    DifferentiableAt ℝ f a :=
  (differentiableAt_iff_sliceAt_and_uniformCoordDerivAt i₀).2
    ⟨hslice, hasUniformCoordDerivAt_of_continuous_partialDeriv i₀ hpart hcont⟩

/-- Neighborhood-set variant of `differentiableAt_of_continuous_partialDeriv_of_sliceAt`: if `U` is
a neighborhood of `a` on which `f` has `i₀`-th partial derivative and `partialDeriv i₀ f` is
continuous on `U`, and `sliceAt i₀ f a` is differentiable at `dropCoord i₀ a`, then `f` is
differentiable at `a`. -/
theorem differentiableAt_of_continuousOn_partialDeriv_of_sliceAt
    {n : ℕ} (i₀ : Fin (n + 1))
    {f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {a : EuclideanSpace ℝ (Fin (n + 1))}
    (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) (hU : U ∈ 𝓝 a)
    (hpart : ∀ x ∈ U, HasPartialDerivAt i₀ f x)
    (hcont : ContinuousOn (partialDeriv i₀ f) U)
    (hslice : DifferentiableAt ℝ (sliceAt i₀ f a) (dropCoord i₀ a)) :
    DifferentiableAt ℝ f a :=
  differentiableAt_of_continuous_partialDeriv_of_sliceAt i₀
    (Filter.eventually_of_mem hU hpart) (hcont.continuousAt hU) hslice

/-! ### 3. Sharp Repaired Theorem 1.4 -/

private theorem tailSlice_differentiableAt_of_cascade {n : ℕ} (hn : 1 ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hcascade : ∀ (k : ℕ) (hk : k + 1 < n),
      (∀ᶠ y in 𝓝 (tailDrop (by omega : k ≤ n) a),
        HasPartialDerivAt ⟨0, by omega⟩ (tailSlice (by omega : k ≤ n) f a) y) ∧
      ContinuousAt (partialDeriv ⟨0, by omega⟩ (tailSlice (by omega : k ≤ n) f a))
        (tailDrop (by omega : k ≤ n) a))
    (hlast : HasPartialDerivAt ⟨n - 1, by omega⟩ f a) :
    ∀ (d : ℕ) (k : ℕ) (hk : k ≤ n), n - k = d → 1 ≤ d →
      DifferentiableAt ℝ (tailSlice hk f a) (tailDrop hk a) := by
  intro d
  induction d with
  | zero =>
    intro k _hk _hd _hd1
    omega
  | succ d ih =>
    intro k hk hd _hd1
    by_cases hd0 : d = 0
    · subst hd0
      exact tailSlice_fin_one_differentiableAt hk hd hlast
    · have hlt : k + 1 < n := by omega
      have hk1 : k + 1 ≤ n := by omega
      have hsub : DifferentiableAt ℝ (tailSlice hk1 f a) (tailDrop hk1 a) :=
        ih (k + 1) hk1 (by omega) (by omega)
      rw [tailSlice_succ_differentiableAt_transfer hk1 f a] at hsub
      let e : Fin ((n - (k + 1)) + 1) ≃ Fin (n - k) :=
        finCongr (by omega : (n - (k + 1)) + 1 = n - k)
      let g : EuclideanSpace ℝ (Fin ((n - (k + 1)) + 1)) → ℝ :=
        (tailSlice hk f a) ∘ reidxCLE e
      let b : EuclideanSpace ℝ (Fin ((n - (k + 1)) + 1)) :=
        (reidxCLE e).symm (tailDrop hk a)
      have he0 : e 0 = ⟨0, by omega⟩ := Fin.ext (by simp [e])
      have heb : reidxCLE e b = tailDrop hk a := (reidxCLE e).apply_symm_apply _
      have hcas := hcascade k hlt
      have hg_part : ∀ᶠ z in 𝓝 b, HasPartialDerivAt 0 g z := by
        have htend : Tendsto (reidxCLE e) (𝓝 b) (𝓝 (tailDrop hk a)) := by
          rw [← heb]
          exact (reidxCLE e).continuousAt.tendsto
        refine (htend.eventually hcas.1).mono fun z hz ↦ ?_
        rw [hasPartialDerivAt_comp_reidxCLE e 0 (tailSlice hk f a) z, he0]
        exact hz
      have hg_cont : ContinuousAt (partialDeriv 0 g) b := by
        rw [continuousAt_partialDeriv_comp_reidxCLE e 0 (tailSlice hk f a) b, he0, heb]
        exact hcas.2
      have hg_diff : DifferentiableAt ℝ g b :=
        differentiableAt_of_continuous_partialDeriv_of_sliceAt 0 hg_part hg_cont hsub
      have hfin := (differentiableAt_comp_reidxCLE e (tailSlice hk f a) b).1 hg_diff
      rwa [heb] at hfin

/-- Cascading slice differentiability criterion for `1 ≤ n`: if for each `k + 1 < n` the
`(n - k)`-variable slice `tailSlice _ f a` has `0`-th partial derivative in a neighborhood of
`tailDrop _ a` which is continuous at `tailDrop _ a`, and `f` has the last partial derivative at
`a`, then `f` is differentiable at `a`. -/
theorem differentiableAt_of_cascading_continuous_partialDeriv
    {n : ℕ} (hn : 1 ≤ n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)}
    (hcascade : ∀ (k : ℕ) (hk : k + 1 < n),
      (∀ᶠ y in 𝓝 (tailDrop (by omega : k ≤ n) a),
        HasPartialDerivAt ⟨0, by omega⟩ (tailSlice (by omega : k ≤ n) f a) y) ∧
      ContinuousAt (partialDeriv ⟨0, by omega⟩ (tailSlice (by omega : k ≤ n) f a))
        (tailDrop (by omega : k ≤ n) a))
    (hlast : HasPartialDerivAt ⟨n - 1, by omega⟩ f a) :
    DifferentiableAt ℝ f a := by
  have h0 := tailSlice_differentiableAt_of_cascade hn hcascade hlast n 0 (Nat.zero_le n)
    (Nat.sub_zero n) hn
  simpa using h0

/-- Cascading slice differentiability criterion for `2 ≤ n`. -/
theorem differentiableAt_of_cascading_continuous_partialDeriv_ge_two
    {n : ℕ} (hn : 2 ≤ n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {a : EuclideanSpace ℝ (Fin n)}
    (hcascade : ∀ (k : ℕ) (hk : k + 1 < n),
      (∀ᶠ y in 𝓝 (tailDrop (by omega : k ≤ n) a),
        HasPartialDerivAt ⟨0, by omega⟩ (tailSlice (by omega : k ≤ n) f a) y) ∧
      ContinuousAt (partialDeriv ⟨0, by omega⟩ (tailSlice (by omega : k ≤ n) f a))
        (tailDrop (by omega : k ≤ n) a))
    (hlast : HasPartialDerivAt ⟨n - 1, by omega⟩ f a) :
    DifferentiableAt ℝ f a :=
  differentiableAt_of_cascading_continuous_partialDeriv (by omega) hcascade hlast

/-! ### 4. Three-Dimensional Specialization (Corollary 1.5) -/

/-- Constructs a vector in `EuclideanSpace ℝ (Fin 3)` from three real coordinates. -/
def vec3 (x₁ x₂ x₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x₁, x₂, x₃]

/-- Definitional characterization of `vec3`. -/
theorem vec3_def (x₁ x₂ x₃ : ℝ) :
    vec3 x₁ x₂ x₃ = WithLp.toLp 2 ![x₁, x₂, x₃] := by
  rw [vec3]

/-- First coordinate of `vec3`. -/
@[simp]
theorem vec3_zero (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 0 = x₁ := by
  rw [vec3]
  rfl

/-- Second coordinate of `vec3`. -/
@[simp]
theorem vec3_one (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 1 = x₂ := by
  rw [vec3]
  rfl

/-- Third coordinate of `vec3`. -/
@[simp]
theorem vec3_two (x₁ x₂ x₃ : ℝ) : vec3 x₁ x₂ x₃ 2 = x₃ := by
  rw [vec3]
  rfl

private theorem dropCoord_zero_vec3 (a₁ a₂ a₃ : ℝ) :
    dropCoord 0 (vec3 a₁ a₂ a₃) = WithLp.toLp 2 ![a₂, a₃] := by
  ext j
  fin_cases j <;> simp

private theorem insertCoord_zero_vec2 (a₁ x₂ x₃ : ℝ) :
    insertCoord 0 a₁ (WithLp.toLp 2 ![x₂, x₃]) = vec3 a₁ x₂ x₃ := by
  ext i
  fin_cases i
  · simp
  · change insertCoord 0 a₁ (WithLp.toLp 2 ![x₂, x₃]) ((0 : Fin 3).succAbove 0) =
      vec3 a₁ x₂ x₃ 1
    rw [insertCoord_apply_succAbove]
    rfl
  · change insertCoord 0 a₁ (WithLp.toLp 2 ![x₂, x₃]) ((0 : Fin 3).succAbove 1) =
      vec3 a₁ x₂ x₃ 2
    rw [insertCoord_apply_succAbove]
    rfl

private theorem sliceAt_zero_add_single_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (a : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sliceAt 0 f a (y + t • EuclideanSpace.single 0 1) =
      f (insertCoord 0 (a 0) y + t • EuclideanSpace.single 1 1) := by
  have hpt : insertCoord 0 (a 0) (y + t • EuclideanSpace.single 0 1) =
      insertCoord 0 (a 0) y + t • EuclideanSpace.single 1 1 := by
    have h0 : a 0 = a 0 + 0 := (add_zero (a 0)).symm
    conv_lhs =>
      arg 2
      rw [h0]
    rw [insertCoord_add, insertCoord_single_succAbove]
    rfl
  rw [sliceAt_apply, hpt]

private theorem hasPartialDerivAt_sliceAt_zero_iff {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (a : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    HasPartialDerivAt 0 (sliceAt 0 f a) y ↔
      HasPartialDerivAt 1 f (insertCoord 0 (a 0) y) := by
  rw [hasPartialDerivAt_def, hasPartialDerivAt_def, LineDifferentiableAt, LineDifferentiableAt]
  have hfun : (fun t : ℝ ↦ sliceAt 0 f a (y + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ f (insertCoord 0 (a 0) y + t • EuclideanSpace.single 1 1) :=
    funext (sliceAt_zero_add_single_zero a y)
  rw [hfun]

private theorem partialDeriv_sliceAt_zero_eq {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (a : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (sliceAt 0 f a) y =
      partialDeriv 1 f (insertCoord 0 (a 0) y) := by
  rw [partialDeriv_def, partialDeriv_def, lineDeriv, lineDeriv]
  have hfun : (fun t : ℝ ↦ sliceAt 0 f a (y + t • EuclideanSpace.single 0 1)) =
      fun t : ℝ ↦ f (insertCoord 0 (a 0) y + t • EuclideanSpace.single 1 1) :=
    funext (sliceAt_zero_add_single_zero a y)
  rw [hfun]

/-- Three-dimensional cascading differentiability criterion on `EuclideanSpace ℝ (Fin 3)`. -/
theorem differentiableAt_three_of_cascading_continuous_partialDeriv
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} {a : EuclideanSpace ℝ (Fin 3)}
    (h0 : (∀ᶠ x in 𝓝 a, HasPartialDerivAt 0 f x) ∧
      ContinuousAt (partialDeriv 0 f) a)
    (h1 : (∀ᶠ y in 𝓝 (dropCoord 0 a), HasPartialDerivAt 0 (sliceAt 0 f a) y) ∧
      ContinuousAt (partialDeriv 0 (sliceAt 0 f a)) (dropCoord 0 a))
    (h2 : HasPartialDerivAt 2 f a) :
    DifferentiableAt ℝ f a := by
  refine differentiableAt_of_continuous_partialDeriv_of_sliceAt 0 h0.1 h0.2 ?_
  refine differentiableAt_of_continuous_partialDeriv_of_sliceAt 0 h1.1 h1.2 ?_
  rw [differentiableAt_fin_one_iff_hasPartialDerivAt]
  have hcurve : ∀ t : ℝ,
      sliceAt 0 (sliceAt 0 f a) (dropCoord 0 a)
          (dropCoord 0 (dropCoord 0 a) + t • EuclideanSpace.single 0 1) =
        f (a + t • EuclideanSpace.single 2 1) := by
    intro t
    simp only [sliceAt_apply]
    congr 1
    ext i
    fin_cases i
    · simp
    · change insertCoord 0 (a 0)
          (insertCoord 0 (dropCoord 0 a 0)
            (dropCoord 0 (dropCoord 0 a) + t • EuclideanSpace.single 0 1))
          ((0 : Fin 3).succAbove 0) =
        (a + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1
      rw [insertCoord_apply_succAbove, insertCoord_apply_same]
      simp
    · change insertCoord 0 (a 0)
          (insertCoord 0 (dropCoord 0 a 0)
            (dropCoord 0 (dropCoord 0 a) + t • EuclideanSpace.single 0 1))
          ((0 : Fin 3).succAbove 1) =
        (a + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2
      rw [insertCoord_apply_succAbove]
      change insertCoord 0 (dropCoord 0 a 0)
          (dropCoord 0 (dropCoord 0 a) + t • EuclideanSpace.single 0 1)
          ((0 : Fin 2).succAbove 0) =
        (a + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2
      rw [insertCoord_apply_succAbove]
      simp
  exact hasPartialDerivAt_of_hasDerivAt (by simpa only [hcurve] using h2.hasDerivAt)

/-- Three-dimensional cascading differentiability criterion stated directly in terms of
`vec3 a₁ a₂ a₃` and `WithLp.toLp 2 ![x₂, x₃]`. -/
theorem differentiableAt_three_of_coordinate_slices
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (a₁ a₂ a₃ : ℝ)
    (h1 : (∀ᶠ x in 𝓝 (vec3 a₁ a₂ a₃), HasPartialDerivAt 0 f x) ∧
      ContinuousAt (partialDeriv 0 f) (vec3 a₁ a₂ a₃))
    (h2 : (∃ U ∈ 𝓝 (WithLp.toLp 2 ![a₂, a₃]),
        ∀ x₂ x₃ : ℝ, WithLp.toLp 2 ![x₂, x₃] ∈ U →
          HasPartialDerivAt 1 f (vec3 a₁ x₂ x₃)) ∧
      ContinuousAt (fun y : EuclideanSpace ℝ (Fin 2) ↦
        partialDeriv 1 f (vec3 a₁ (y 0) (y 1)))
        (WithLp.toLp 2 ![a₂, a₃]))
    (h3 : HasPartialDerivAt 2 f (vec3 a₁ a₂ a₃)) :
    DifferentiableAt ℝ f (vec3 a₁ a₂ a₃) := by
  have hy_eta : ∀ y : EuclideanSpace ℝ (Fin 2), WithLp.toLp 2 ![y 0, y 1] = y := by
    intro y
    ext j
    fin_cases j <;> rfl
  have hslice_part : ∀ᶠ y in 𝓝 (dropCoord 0 (vec3 a₁ a₂ a₃)),
      HasPartialDerivAt 0 (sliceAt 0 f (vec3 a₁ a₂ a₃)) y := by
    rw [dropCoord_zero_vec3]
    rcases h2.1 with ⟨U, hU, hU_part⟩
    refine Filter.eventually_of_mem hU fun y hy ↦ ?_
    rw [hasPartialDerivAt_sliceAt_zero_iff, vec3_zero, ← hy_eta y,
      insertCoord_zero_vec2]
    exact hU_part (y 0) (y 1) (by simpa [hy_eta y] using hy)
  have hslice_cont : ContinuousAt
      (partialDeriv 0 (sliceAt 0 f (vec3 a₁ a₂ a₃)))
      (dropCoord 0 (vec3 a₁ a₂ a₃)) := by
    rw [dropCoord_zero_vec3]
    have hfun : partialDeriv 0 (sliceAt 0 f (vec3 a₁ a₂ a₃)) =
        fun y : EuclideanSpace ℝ (Fin 2) ↦ partialDeriv 1 f (vec3 a₁ (y 0) (y 1)) := by
      ext y
      have hy : insertCoord 0 (vec3 a₁ a₂ a₃ 0) y = vec3 a₁ (y 0) (y 1) := by
        rw [vec3_zero, ← insertCoord_zero_vec2, hy_eta]
      rw [partialDeriv_sliceAt_zero_eq, hy]
    rw [hfun]
    exact h2.2
  exact differentiableAt_three_of_cascading_continuous_partialDeriv h1
    ⟨hslice_part, hslice_cont⟩ h3

/-! ### 5. Classical Sufficient Condition (Proposition 1.1) -/

private theorem isometry_tailInsert {n k : ℕ} (hk : k ≤ n)
    (a : EuclideanSpace ℝ (Fin n)) :
    Isometry (tailInsert hk a) := by
  refine Isometry.of_dist_eq fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  let e : Fin k ⊕ Fin (n - k) ≃ Fin n :=
    { toFun := Sum.elim (fun i ↦ ⟨i.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩)
      invFun := fun i ↦ if h : i.1 < k then Sum.inl ⟨i.1, h⟩
        else Sum.inr ⟨i.1 - k, by omega⟩
      left_inv := by
        rintro (i | j)
        · simp [i.isLt]
        · have hj : ¬ (k + j.1 < k) := by omega
          simp [hj]
      right_inv := by
        intro i
        by_cases h : i.1 < k
        · simp [h]
        · simp only [h, ↓reduceDIte, Sum.elim_inr]
          ext
          dsimp
          omega }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : ∑ x : Fin k, (tailInsert hk a y₁ - tailInsert hk a y₂) (e (Sum.inl x)) ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    have hval : e (Sum.inl x) = ⟨x.1, by omega⟩ := rfl
    rw [PiLp.sub_apply, hval, tailInsert_apply_lt hk a y₁ x.isLt,
      tailInsert_apply_lt hk a y₂ x.isLt, sub_self, zero_pow (by decide)]
  have h2 : ∑ x : Fin (n - k),
      (tailInsert hk a y₁ - tailInsert hk a y₂) (e (Sum.inr x)) ^ 2 =
      ∑ j : Fin (n - k), (y₁ - y₂) j ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hval : e (Sum.inr j) = ⟨k + j.1, by omega⟩ := rfl
    have hj : k ≤ (⟨k + j.1, by omega⟩ : Fin n).1 := Nat.le_add_right k j.1
    rw [PiLp.sub_apply, hval, tailInsert_apply_ge hk a y₁ hj, tailInsert_apply_ge hk a y₂ hj]
    have hidx : (⟨k + j.1 - k, by omega⟩ : Fin (n - k)) = j := Fin.ext (by dsimp; omega)
    rw [hidx, PiLp.sub_apply]
  rw [h1, zero_add, h2]

/-- Classical sufficient condition for differentiability: if `f : EuclideanSpace ℝ (Fin n) → ℝ`
has all coordinate partial derivatives in a neighborhood of `a` and each partial derivative is
continuous at `a`, then `f` is differentiable at `a`. -/
theorem differentiableAt_of_continuous_all_partialDeriv
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hpart : ∀ k : Fin n, ∀ᶠ x in 𝓝 a, HasPartialDerivAt k f x)
    (hcont : ∀ k : Fin n, ContinuousAt (partialDeriv k f) a) :
    DifferentiableAt ℝ f a := by
  by_cases hn : n = 0
  · subst hn
    exact ((hasFDerivAt_const (f a) a).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by rw [Subsingleton.elim x a])).differentiableAt
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    refine differentiableAt_of_cascading_continuous_partialDeriv hn1 (fun k hk ↦ ?_)
      (hpart ⟨n - 1, by omega⟩).self_of_nhds
    have hk_le : k ≤ n := by omega
    have hcont_ins : ContinuousAt (tailInsert hk_le a) (tailDrop hk_le a) :=
      (isometry_tailInsert hk_le a).continuous.continuousAt
    have htend : Tendsto (tailInsert hk_le a) (𝓝 (tailDrop hk_le a)) (𝓝 a) := by
      have h := hcont_ins.tendsto
      rwa [tailInsert_tailDrop] at h
    refine ⟨?_, ?_⟩
    · refine (htend.eventually (hpart ⟨k, by omega⟩)).mono fun y hy ↦ ?_
      rw [hasPartialDerivAt_tailSlice]
      simpa [Nat.add_zero] using hy
    · have hcomp := (hcont ⟨k, by omega⟩).comp_of_eq hcont_ins (tailInsert_tailDrop hk_le a)
      have hfun : partialDeriv ⟨0, by omega⟩ (tailSlice hk_le f a) =
          partialDeriv ⟨k, by omega⟩ f ∘ tailInsert hk_le a := by
        ext y
        rw [Function.comp_apply, partialDeriv_tailSlice]
        simp
      rwa [hfun]

/-- Neighborhood-set variant of `differentiableAt_of_continuous_all_partialDeriv`. -/
theorem differentiableAt_of_continuousOn_all_partialDeriv
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : U ∈ 𝓝 a)
    (hpart : ∀ k : Fin n, ∀ x ∈ U, HasPartialDerivAt k f x)
    (hcont : ∀ k : Fin n, ContinuousOn (partialDeriv k f) U) :
    DifferentiableAt ℝ f a :=
  differentiableAt_of_continuous_all_partialDeriv
    (fun k ↦ Filter.eventually_of_mem hU (hpart k))
    (fun k ↦ (hcont k).continuousAt hU)

/-- Explicit Fréchet derivative formula under continuous coordinate partial derivatives in a
neighborhood of `a`. -/
theorem hasFDerivAt_of_continuous_all_partialDeriv
    {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {a : EuclideanSpace ℝ (Fin n)}
    (hpart : ∀ k : Fin n, ∀ᶠ x in 𝓝 a, HasPartialDerivAt k f x)
    (hcont : ∀ k : Fin n, ContinuousAt (partialDeriv k f) a) :
    HasFDerivAt f (∑ k : Fin n, partialDeriv k f a • EuclideanSpace.proj (𝕜 := ℝ) k) a := by
  have hf := differentiableAt_of_continuous_all_partialDeriv hpart hcont
  convert hf.hasFDerivAt using 1
  ext v
  have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [Pi.single_apply]
  have hL : (∑ k : Fin n, partialDeriv k f a • EuclideanSpace.proj (𝕜 := ℝ) k) v =
      ∑ k : Fin n, partialDeriv k f a * v k := by
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hR : fderiv ℝ f a v = ∑ k : Fin n, partialDeriv k f a * v k := by
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← DifferentiableAt.partialDeriv_eq hf k, mul_comm]
  rw [hL, hR]

end Papers.arxiv_2106_13581

end
