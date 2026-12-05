/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Grafke, Sebastian Scholtes, Alfred
   Wagner, Maria G. Westdickenberg, "Numerics and analysis of Cahn--Hilliard critical points",
   arXiv:2104.03689, https://arxiv.org/abs/2104.03689. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03689.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.HopfLemma

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Convex.Deriv

/-!
# Non-Degeneracy of the Origin and Local Strict Convexity Near the Maximum

Formalizes Remark 4.4 and Lemma 4.5 of Grafke, Scholtes,
Wagner, and Westdickenberg (`arXiv:2104.03689v2`), proving that for any Steiner-symmetric solution
`u` of the Cahn–Hilliard Euler–Lagrange equation `-φ Δ u + φ⁻¹ G'(u) + λ_φ + λ_ω χ'(u) = 0` on
`Q_p = (-p/2, p/2)^d`:

1. Reflection symmetry across the coordinate hyperplanes forces `∇ u(0) = 0` and implies that the
   Hessian `D^2 u(0)` is diagonal with nonpositive eigenvalues `λᵢ ≤ 0` (`hessian_diagonal_at_zero`,
   `hessian_diag_nonpos_at_zero`).
2. Each coordinate partial derivative `∂ᵢ u` solves the linearized elliptic equation
   `-φ Δ (∂ᵢ u) + (φ⁻¹ G''(u) + λ_ω χ''(u)) ∂ᵢ u = 0` on the half-cube `{0 < xᵢ < p/2}` and is
   strictly negative there; applying Hopf's boundary-point lemma on an interior ball touching the
   origin yields `λᵢ = ∂ᵢ² u(0) < 0` for all `i`, and hence `∂_e² u(0) < 0` for every unit ray `e`
   (`second_directional_deriv_neg_at_zero`, `nondegenerate_max_at_zero`).
3. Consequently, `u` is strictly concave near `0`, so the superlevel sets `{x ∈ Q_p | c < u x}`
   are convex for all levels `c` sufficiently close to `u(0)` (`local_strict_convexity_near_max`).

## Main declarations

* `reflectCoord`, `reflectCoordCLM`: reflection across the `i`-th coordinate hyperplane `{xᵢ = 0}`.
* `fderiv_zero_eq_zero`, `hessian_diagonal_at_zero`, `hessian_diag_nonpos_at_zero`: criticality
  of `0` and diagonality / negative semidefiniteness of `D^2 u(0)`.
* `fderiv_laplacian_eq_laplacian_fderiv`, `laplacian_fderiv_apply_eq`: commutation of directional
  differentiation with `Δ` and linearized elliptic PDE for `∂_v u`.
* `coord_second_deriv_neg_at_zero`, `second_directional_deriv_neg_at_zero`,
  `nondegenerate_max_at_zero`: strict negative definiteness of `D^2 u(0)` via Hopf's
  boundary-point lemma.
* `local_strict_convexity_near_max`: existence of `c^* < u(0)` such that `{x ∈ Q_p | c < u x}` is
  convex for all `c ∈ [c^*, u(0))`.

## Source correspondence

* `GSWW_arxiv_v2.tex` (`arXiv:2104.03689v2`):
  * `\label{nondeg}` (`GSWW_arxiv_v2.tex:709–719`): `fderiv_zero_eq_zero`,
    `hessian_diagonal_at_zero`, `hessian_diag_nonpos_at_zero`.
  * `\label{convex}` (`GSWW_arxiv_v2.tex:721–748`): `laplacian_fderiv_apply_eq`,
    `coord_second_deriv_neg_at_zero`, `second_directional_deriv_neg_at_zero`,
    `nondegenerate_max_at_zero`.
  * `GSWW_arxiv_v2.tex:751–754`: `local_strict_convexity_near_max`.

## Formalization notes

None in this module; see `Papers/arxiv_2104_03689/README.md` for Section 4.1 notes.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian Metric Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2104_03689

/-! ### Coordinate Reflections and Diagonality of the Hessian at the Origin -/

/-- Orthogonal reflection across the `i`-th coordinate hyperplane `{xᵢ = 0}` in `ℝ^d`. -/
def reflectCoord {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 (Function.update (WithLp.ofLp x) i (-(WithLp.ofLp x i)))
  map_add' x y := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp [add_comm]
    · simp [Function.update_of_ne hij]
  map_smul' c x := by
    ext j
    by_cases hij : j = i
    · subst hij
      simp
    · simp [Function.update_of_ne hij]

/-- Continuous linear map version of `reflectCoord i`. -/
def reflectCoordCLM {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (reflectCoord i).toContinuousLinearMap

/-- `reflectCoordCLM i` fixes `0`. -/
@[simp]
theorem reflectCoordCLM_zero {d : ℕ} (i : Fin d) : reflectCoordCLM i 0 = 0 := by
  ext j
  by_cases hij : j = i
  · subst hij
    simp [reflectCoordCLM, reflectCoord]
  · simp [reflectCoordCLM, reflectCoord]

/-- `reflectCoordCLM i` negates the `i`-th basis vector. -/
@[simp]
theorem reflectCoordCLM_single_self {d : ℕ} (i : Fin d) :
    reflectCoordCLM i (EuclideanSpace.single i 1) = -EuclideanSpace.single i 1 := by
  ext j
  by_cases hij : j = i
  · subst hij
    simp [reflectCoordCLM, reflectCoord]
  · simp [reflectCoordCLM, reflectCoord, hij]

/-- `reflectCoordCLM i` fixes the `j`-th basis vector when `j ≠ i`. -/
@[simp]
theorem reflectCoordCLM_single_of_ne {d : ℕ} {i j : Fin d} (hij : j ≠ i) :
    reflectCoordCLM i (EuclideanSpace.single j 1) = EuclideanSpace.single j 1 := by
  ext k
  by_cases hki : k = i
  · subst hki
    simp [reflectCoordCLM, reflectCoord, hij]
  · simp [reflectCoordCLM, reflectCoord, Function.update_of_ne hki, Pi.single_apply]

/-- Any Steiner-symmetric function `u` at the origin has vanishing gradient at `0`. -/
theorem fderiv_zero_eq_zero {d : ℕ} {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u) :
    fderiv ℝ u 0 = 0 := by
  have hcd : ContDiffAt ℝ ∞ u 0 :=
    hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds (zero_mem_fundamentalCube (d := d) hp))
  ext v
  rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v, map_sum, zero_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have heven : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), u (reflectCoordCLM i x) = u x := by
    filter_upwards [(isOpen_fundamentalCube d p).mem_nhds
      (zero_mem_fundamentalCube (d := d) hp)] with x hx
    exact hu.2.1 i x hx
  have hfd_eq : fderiv ℝ (fun x ↦ u (reflectCoordCLM i x)) 0 = fderiv ℝ u 0 :=
    Filter.EventuallyEq.fderiv_eq heven
  have hchain : HasFDerivAt (fun x ↦ u (reflectCoordCLM i x))
      ((fderiv ℝ u 0).comp (reflectCoordCLM i)) 0 := by
    have h0 : HasFDerivAt u (fderiv ℝ u (reflectCoordCLM i 0)) (reflectCoordCLM i 0) := by
      rw [reflectCoordCLM_zero]
      exact (hcd.differentiableAt (by simp)).hasFDerivAt
    have hc := HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin d)) h0 (reflectCoordCLM i).hasFDerivAt
    rw [reflectCoordCLM_zero] at hc
    exact hc
  have hval := congrFun (congrArg DFunLike.coe (hchain.fderiv.symm.trans hfd_eq))
    (EuclideanSpace.single i 1)
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply, reflectCoordCLM_single_self,
    map_neg] at hval
  have hzero : fderiv ℝ u 0 (EuclideanSpace.single i 1) = 0 := by linarith
  rw [EuclideanSpace.basisFun_apply, map_smul, smul_eq_mul, hzero, mul_zero]

/-- **Remark 4.4**: For a Steiner-symmetric function `u` at the origin, the
off-diagonal entries `(D^2 u(0))ᵢⱼ` (`i ≠ j`) of the Hessian at `0` vanish. -/
theorem hessian_diagonal_at_zero {d : ℕ} {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u) {i j : Fin d} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 0 := by
  have hopen := isOpen_fundamentalCube d p
  have h0mem := zero_mem_fundamentalCube (d := d) hp
  have hcd : ContDiffAt ℝ ∞ u 0 := hu.1.contDiffAt (hopen.mem_nhds h0mem)
  have heven : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)), u (reflectCoordCLM i x) = u x := by
    filter_upwards [hopen.mem_nhds h0mem] with x hx
    exact hu.2.1 i x hx
  have hfd1 : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      fderiv ℝ u (reflectCoordCLM i x) (EuclideanSpace.single j 1) =
        fderiv ℝ u x (EuclideanSpace.single j 1) := by
    filter_upwards [(hopen.preimage (reflectCoordCLM i).continuous).mem_nhds
      (by simpa using h0mem), hopen.mem_nhds h0mem,
      heven.eventually_nhds] with x hx1 hx2 hev_x
    have h1 : fderiv ℝ (fun y ↦ u (reflectCoordCLM i y)) x = fderiv ℝ u x :=
      Filter.EventuallyEq.fderiv_eq hev_x
    have hdiff : DifferentiableAt ℝ u (reflectCoordCLM i x) :=
      ((hu.1.contDiffAt (hopen.mem_nhds hx1)).differentiableAt (by simp))
    have hchain : HasFDerivAt (fun y ↦ u (reflectCoordCLM i y))
        ((fderiv ℝ u (reflectCoordCLM i x)).comp (reflectCoordCLM i)) x :=
      HasFDerivAt.comp x hdiff.hasFDerivAt (reflectCoordCLM i).hasFDerivAt
    have hval := congrFun (congrArg DFunLike.coe (hchain.fderiv.symm.trans h1))
      (EuclideanSpace.single j 1)
    rw [ContinuousLinearMap.coe_comp, Function.comp_apply,
      reflectCoordCLM_single_of_ne hij.symm] at hval
    exact hval
  have hfd2 := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hfd1
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ u) 0 := hcd.fderiv_right (m := 1) (by simp)
  have hdiff_fd : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) 0 :=
    (hcd1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
  have hchain2 : HasFDerivAt
      (fun x ↦ fderiv ℝ u (reflectCoordCLM i x) (EuclideanSpace.single j 1))
      ((fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) 0).comp (reflectCoordCLM i))
      0 := by
    have hdiff_fd0 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1))
        (reflectCoordCLM i 0) := by
      rw [reflectCoordCLM_zero]
      exact hdiff_fd
    have hc := HasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin d)) hdiff_fd0.hasFDerivAt
      (reflectCoordCLM i).hasFDerivAt
    rw [reflectCoordCLM_zero] at hc
    exact hc
  have hval2 := congrFun (congrArg DFunLike.coe (hchain2.fderiv.symm.trans hfd2))
    (EuclideanSpace.single i 1)
  rw [ContinuousLinearMap.coe_comp, Function.comp_apply, reflectCoordCLM_single_self,
    map_neg] at hval2
  have hswap : fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single j 1)) 0
      (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hclm := ((hcd1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (EuclideanSpace.single j 1) 0)).fderiv
    have h1 := congrFun (congrArg DFunLike.coe hclm) (EuclideanSpace.single i 1)
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h1
    exact h1
  rw [hswap] at hval2
  linarith

/-- The diagonal entries `λᵢ = (D^2 u(0))ᵢᵢ` are nonpositive since `0` is a local maximum. -/
theorem hessian_diag_nonpos_at_zero {d : ℕ} {p : ℝ} (hp : 0 < p) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u) (i : Fin d) :
    fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have hopen := isOpen_fundamentalCube d p
  have h0mem := zero_mem_fundamentalCube (d := d) hp
  set ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  set g : ℝ → ℝ := fun t ↦ u (t • ei)
  set g' : ℝ → ℝ := fun t ↦ fderiv ℝ u (t • ei) ei
  have hg'0 : g' 0 = 0 := by
    simp [g', fderiv_zero_eq_zero hp hu]
  have hg_d2 : HasDerivAt g' (fderiv ℝ (fderiv ℝ u) 0 ei ei) 0 := by
    have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ u) ((0 : ℝ) • ei) := by
      rw [zero_smul]
      exact (hu.1.contDiffAt (hopen.mem_nhds h0mem)).fderiv_right (m := 1) (by simp)
    have hline : HasDerivAt (fun s : ℝ ↦ s • ei) ei 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const ei
    have hc := ((hcd1.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hline).clm_apply
      (hasDerivAt_const (0 : ℝ) ei)
    rw [map_zero, add_zero, zero_smul] at hc
    exact hc
  have hslope := hg_d2.tendsto_slope_zero
  have hev_slope : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ * g' t := by
    have hev := hslope.eventually (Ioi_mem_nhds hpos)
    simp only [zero_add, hg'0, sub_zero, smul_eq_mul] at hev
    exact hev
  have hev_cube : ∀ᶠ t : ℝ in 𝓝 0, t • ei ∈ fundamentalCube d p :=
    (continuous_id.smul continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hopen.mem_nhds h0mem)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hev_cube
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_slope)
  set δ := min (δ₁ / 2) (δ₂ / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
  have hδ_lt₁ : δ < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
  have hδ_lt₂ : δ < δ₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂)
  have hg_diff : ∀ t ∈ Icc (0 : ℝ) δ, HasDerivAt g (g' t) t := by
    intro t ht
    have ht_dist : dist t 0 < δ₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt ht.2 hδ_lt₁
    have hdiff : DifferentiableAt ℝ u (t • ei) :=
      ((hu.1.contDiffAt (hopen.mem_nhds (hball₁ ht_dist))).differentiableAt (by simp))
    have hline : HasDerivAt (fun s : ℝ ↦ s • ei) ei t := by
      simpa using (hasDerivAt_id t).smul_const ei
    exact hdiff.hasFDerivAt.comp_hasDerivAt t hline
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g g' hδ
    (fun t ht ↦ (hg_diff t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_diff t (Ioo_subset_Icc_self ht))
  have hc_dist : dist c 0 < δ₂ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hc_mem.1.le]
    exact lt_trans hc_mem.2 hδ_lt₂
  have hc_slope := hball₂ hc_dist hc_mem.1.ne'
  have hg'c_pos : 0 < g' c := (mul_pos_iff_of_pos_left (inv_pos.mpr hc_mem.1)).mp hc_slope
  have hδ_cube : δ • ei ∈ fundamentalCube d p := hball₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
    exact hδ_lt₁)
  have hδ_ne : δ • ei ≠ 0 := smul_ne_zero hδ.ne' (by simp [ei])
  have hmax := hu.2.2.1 (δ • ei) hδ_cube hδ_ne
  dsimp only [g] at hc_eq
  rw [zero_smul, sub_zero] at hc_eq
  rw [hc_eq] at hg'c_pos
  have hnum_neg : (u (δ • ei) - u 0) / δ < 0 := div_neg_of_neg_of_pos (sub_neg.mpr hmax) hδ
  linarith

/-! ### Linearized PDE and Lemma 4.5 via Hopf's Boundary-Point Lemma -/

/-- For a `C³` function `u` at `x`, directional differentiation in direction `v` commutes with
the Laplacian: `∂_v (Δ u)(x) = Δ (∂_v u)(x)`. -/
theorem fderiv_laplacian_eq_laplacian_fderiv {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hucd : ContDiffAt ℝ 3 u x)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Δ u) x v = Δ (fun y ↦ fderiv ℝ u y v) x := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have h1 : Δ u = fun y ↦ ∑ j : Fin d, fderiv ℝ (fderiv ℝ u) y (b j) (b j) := by
    funext y
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis u b) y]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    rfl
  have h2 : Δ (fun z ↦ fderiv ℝ u z v) x =
      ∑ j : Fin d, fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z v)) x (b j) (b j) := by
    rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis (fun z ↦ fderiv ℝ u z v) b) x]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [h1, h2]
  have hcd2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ u)) x :=
    (hucd.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl
  have hsum_diff : ∀ j ∈ (Finset.univ : Finset (Fin d)),
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (b j) (b j)) x := fun j _ ↦
    ((hcd2.differentiableAt one_ne_zero).clm_apply (differentiableAt_const (b j))).clm_apply
      (differentiableAt_const (b j))
  rw [fderiv_fun_sum hsum_diff, sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlhs : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y (b j) (b j)) x v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v (b j) (b j) := by
    have ha := (((hcd2.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const (b j) x)).clm_apply (hasFDerivAt_const (b j) x)).fderiv
    have h0 := congrFun (congrArg DFunLike.coe ha) v
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h0
    exact h0
  have hucd_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 u y := hucd.eventually (by norm_num)
  have hswap1 : ∀ᶠ y in 𝓝 x,
      fderiv ℝ (fun z ↦ fderiv ℝ u z v) y = fderiv ℝ (fderiv ℝ u) y v := by
    filter_upwards [hucd_ev] with y hy
    ext w
    have hy1 : ContDiffAt ℝ 1 (fderiv ℝ u) y := hy.fderiv_right (m := 1) (by norm_num)
    have ha := ((hy1.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const v y)).fderiv
    have h0 := congrFun (congrArg DFunLike.coe ha) w
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at h0
    rw [h0]
    exact (hy.isSymmSndFDerivAt (by norm_num)) w v
  have hrhs1 : fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ u z v)) x (b j) (b j) =
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v) x (b j) (b j) := by
    have heq := congrFun (congrArg DFunLike.coe
      (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hswap1)) (b j)
    exact congrFun (congrArg DFunLike.coe heq) (b j)
  have hrhs2 : fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ u) y v) x (b j) (b j) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (b j) v (b j) := by
    have ha := ((hcd2.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const v x)).fderiv
    have heq := congrFun (congrArg DFunLike.coe ha) (b j)
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at heq
    exact congrFun (congrArg DFunLike.coe heq) (b j)
  have hsym3 : fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x v (b j) (b j) =
      fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x (b j) v (b j) :=
    congrFun (congrArg DFunLike.coe
      (((hucd.fderiv_right (m := 2) (by norm_num)).isSymmSndFDerivAt (by norm_num)) v (b j)))
      (b j)
  rw [hlhs, hrhs1, hrhs2, hsym3]

/-- Differentiating the Cahn–Hilliard Euler–Lagrange equation
`-φ Δ u + φ⁻¹ G'(u) + λ_φ + λ_ω χ'(u) = 0` in direction `v` yields the linear elliptic PDE
`Δ (∂_v u) = ((φ⁻¹ G''(u) + λ_ω χ''(u)) / φ) ∂_v u` on `Q_p`. -/
theorem laplacian_fderiv_apply_eq {d : ℕ} {p φ lamPhi lamOmega : ℝ}
    (hφ : φ ≠ 0) {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hcd : ContDiffOn ℝ ∞ u (fundamentalCube d p))
    (hel : SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u)
    (v : EuclideanSpace ℝ (Fin d)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ fundamentalCube d p) :
    Δ (fun y ↦ fderiv ℝ u y v) x =
      (((1 / φ) * deriv (deriv G) (u x) + lamOmega * deriv (deriv χ) (u x)) / φ) *
        fderiv ℝ u x v := by
  have hopen := isOpen_fundamentalCube d p
  have hucd : ContDiffAt ℝ ∞ u x := hcd.contDiffAt (hopen.mem_nhds hx)
  have hpde_ev : ∀ᶠ y in 𝓝 x,
      Δ u y = ((1 / φ) * deriv G (u y) + lamPhi + lamOmega * deriv χ (u y)) * φ⁻¹ := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    have h0 := hel y hy
    field_simp [hφ] at h0 ⊢
    linarith
  have hfd_eq := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hpde_ev
  have hudiff : DifferentiableAt ℝ u x := hucd.differentiableAt (by simp)
  have hG1 : DifferentiableAt ℝ (deriv G) (u x) :=
    (((hG.of_le (by simp : (1 + 1 + 1 : WithTop ℕ∞) ≤ ∞)).deriv').differentiable
      (by norm_num)) (u x)
  have hχ1 : DifferentiableAt ℝ (deriv χ) (u x) :=
    (((hχ.of_le (by simp : (1 + 1 + 1 : WithTop ℕ∞) ≤ ∞)).deriv').differentiable
      (by norm_num)) (u x)
  have hrhs_deriv : HasFDerivAt
      (fun y ↦ ((1 / φ) * deriv G (u y) + lamPhi + lamOmega * deriv χ (u y)) * φ⁻¹)
      ((((1 / φ) * deriv (deriv G) (u x) + lamOmega * deriv (deriv χ) (u x)) / φ) •
        fderiv ℝ u x) x := by
    have hGu : HasFDerivAt (fun y ↦ deriv G (u y))
        (deriv (deriv G) (u x) • fderiv ℝ u x) x :=
      hG1.hasDerivAt.comp_hasFDerivAt x hudiff.hasFDerivAt
    have hχu : HasFDerivAt (fun y ↦ deriv χ (u y))
        (deriv (deriv χ) (u x) • fderiv ℝ u x) x :=
      hχ1.hasDerivAt.comp_hasFDerivAt x hudiff.hasFDerivAt
    have hcomb := (((hGu.const_mul (1 / φ)).add_const lamPhi).add
      (hχu.const_mul lamOmega)).mul_const φ⁻¹
    refine hcomb.congr_fderiv ?_
    ext w
    simp only [add_apply, smul_apply, smul_eq_mul, div_eq_inv_mul]
    ring
  have hval := congrFun (congrArg DFunLike.coe (hfd_eq.trans hrhs_deriv.fderiv)) v
  rw [fderiv_laplacian_eq_laplacian_fderiv (hucd.of_le (by simp)) v] at hval
  rw [smul_apply, smul_eq_mul] at hval
  exact hval

/-- **Lemma 4.5 (`\label{convex}`, coordinate diagonal part)**: For each coordinate `i : Fin d`,
the second partial derivative `∂ᵢ² u(0)` is strictly negative. -/
theorem coord_second_deriv_neg_at_zero {d : ℕ} {p φ lamPhi lamOmega : ℝ}
    (hp : 0 < p) (hφ : 0 < φ) {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u)
    (hel : SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u) (i : Fin d) :
    fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) < 0 := by
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let wi : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ fderiv ℝ u x ei
  let R : ℝ := p / 8
  have hR : 0 < R := by positivity
  have hR_eq : R = p / 8 := rfl
  let y : EuclideanSpace ℝ (Fin d) := R • ei
  let e : EuclideanSpace ℝ (Fin d) := -ei
  have hei_norm : ‖ei‖ = 1 := by simp [ei]
  have he_norm : ‖e‖ = 1 := by simp [e, hei_norm]
  have hy_add : y + R • e = 0 := by
    simp [y, e, smul_neg]
  have hball_sub : closedBall y R ⊆ fundamentalCube d p := by
    intro x hx j
    rw [mem_closedBall, dist_eq_norm] at hx
    have hj_le : |x j - y j| ≤ R := (PiLp.norm_apply_le (x - y) j).trans hx
    by_cases hji : j = i
    · subst hji
      have hyj : y j = R := by
        change (R • ei).ofLp j = R
        simp [ei]
      rw [hyj] at hj_le
      rw [abs_le] at hj_le
      rw [abs_lt]
      constructor <;> linarith
    · have hyj : y j = 0 := by
        change (R • ei).ofLp j = 0
        simp [ei, hji]
      rw [hyj, sub_zero] at hj_le
      have habs := abs_le.mp hj_le
      rw [abs_lt]
      constructor <;> linarith
  have hball_pos : ∀ x ∈ ball y R, 0 < x i := by
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    have hi_lt : |x i - y i| < R := (PiLp.norm_apply_le (x - y) i).trans_lt hx
    have hyi : y i = R := by
      change (R • ei).ofLp i = R
      simp [ei]
    rw [hyi, abs_lt] at hi_lt
    linarith
  have hwi_zero : wi 0 = 0 := by
    simp [wi, fderiv_zero_eq_zero hp hu]
  have hopen := isOpen_fundamentalCube d p
  have hwi_cd : ∀ x ∈ fundamentalCube d p, ContDiffAt ℝ ∞ wi x := by
    intro x hx
    have hucd : ContDiffAt ℝ ∞ u x := hu.1.contDiffAt (hopen.mem_nhds hx)
    exact (hucd.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  let q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    ((1 / φ) * deriv (deriv G) (u x) + lamOmega * deriv (deriv χ) (u x)) / φ
  let c : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (q x) 0
  have hq_cont : ContinuousOn q (closedBall y R) := by
    have hu_cont : ContinuousOn u (closedBall y R) :=
      (hu.1.continuousOn).mono hball_sub
    have hG2 : Continuous (deriv (deriv G)) :=
      (((hG.of_le (by simp : (1 + 1 + 1 : WithTop ℕ∞) ≤ ∞)).deriv').deriv').continuous
    have hχ2 : Continuous (deriv (deriv χ)) :=
      (((hχ.of_le (by simp : (1 + 1 + 1 : WithTop ℕ∞) ≤ ∞)).deriv').deriv').continuous
    refine (((continuousOn_const.mul (hG2.comp_continuousOn hu_cont)).add
      (continuousOn_const.mul (hχ2.comp_continuousOn hu_cont))).div_const φ)
  have hc_cont : ContinuousOn c (closedBall y R) := ContinuousOn.sup hq_cont continuousOn_const
  obtain ⟨γ, hγ⟩ := (isCompact_closedBall y R).bddAbove_image hc_cont
  have h0_mem_ball : y + R • e ∈ closedBall y R := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he_norm, mul_one,
      Real.norm_of_nonneg hR.le]
  have hhopf := TauCeti.fderiv_pos_of_mul_le_laplacian_add_fderiv_of_lt_ball_of_le_sphere
    (u := wi) (c := c) (b := 0) (β := 0) (γ := max γ 0) hR he_norm
    (fun x hx ↦ (hwi_cd x (hball_sub hx)).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hwi_cd x (hball_sub (ball_subset_closedBall hx))).of_le (by simp))
    ((hwi_cd _ (hball_sub h0_mem_ball)).differentiableAt (by simp))
    (fun _ _ ↦ le_max_right _ _)
    (fun x hx ↦ (hγ ⟨x, ball_subset_closedBall hx, rfl⟩).trans (le_max_left _ _))
    (fun _ _ ↦ by simp)
    (fun x hx ↦ by
      have hx_cube : x ∈ fundamentalCube d p := hball_sub (ball_subset_closedBall hx)
      have hwi_neg : wi x < 0 := hu.2.2.2.2.2.1 i x hx_cube (hball_pos x hx)
      have hlap := laplacian_fderiv_apply_eq hφ.ne' hG hχ hu.1 hel ei hx_cube
      change c x * wi x ≤ Δ wi x + fderiv ℝ wi x 0
      rw [map_zero, add_zero, hlap]
      change c x * wi x ≤ q x * wi x
      rcases le_total 0 (q x) with hq0 | hq0
      · simp [c, max_eq_left hq0]
      · simp only [c, max_eq_right hq0, zero_mul]
        exact mul_nonneg_of_nonpos_of_nonpos hq0 hwi_neg.le)
    (by rw [hy_add, hwi_zero])
    (fun x hx ↦ by
      rw [hy_add, hwi_zero]
      exact hu.2.2.2.2.2.1 i x (hball_sub (ball_subset_closedBall hx)) (hball_pos x hx))
    (fun x hx ↦ by
      rw [hy_add, hwi_zero]
      have hx_cube : x ∈ fundamentalCube d p := hball_sub (sphere_subset_closedBall hx)
      have hxi_nn : 0 ≤ x i := by
        have hmem := mem_sphere.mp hx
        rw [dist_eq_norm] at hmem
        have hi_le : |x i - y i| ≤ R := (PiLp.norm_apply_le (x - y) i).trans hmem.le
        have hyi : y i = R := by
          change (R • ei).ofLp i = R
          simp [ei]
        rw [hyi, abs_le] at hi_le
        linarith
      rcases eq_or_lt_of_le hxi_nn with hxi0 | hxipos
      · have heven : ∀ᶠ z in 𝓝 x, u (reflectCoordCLM i z) = u z := by
          filter_upwards [hopen.mem_nhds hx_cube] with z hz
          exact hu.2.1 i z hz
        have hfix : reflectCoordCLM i x = x := by
          ext j
          by_cases hji : j = i
          · subst hji
            simp [reflectCoordCLM, reflectCoord, ← hxi0]
          · simp [reflectCoordCLM, reflectCoord, Function.update_of_ne hji]
        have hcd_x : ContDiffAt ℝ ∞ u x := hu.1.contDiffAt (hopen.mem_nhds hx_cube)
        have hdiff_x : DifferentiableAt ℝ u (reflectCoordCLM i x) := by
          rw [hfix]
          exact hcd_x.differentiableAt (by simp)
        have hchain : HasFDerivAt (fun z ↦ u (reflectCoordCLM i z))
            ((fderiv ℝ u (reflectCoordCLM i x)).comp (reflectCoordCLM i)) x :=
          HasFDerivAt.comp x hdiff_x.hasFDerivAt (reflectCoordCLM i).hasFDerivAt
        rw [hfix] at hchain
        have hval := congrFun (congrArg DFunLike.coe
          (hchain.fderiv.symm.trans (Filter.EventuallyEq.fderiv_eq heven))) ei
        rw [ContinuousLinearMap.coe_comp, Function.comp_apply] at hval
        simp only [ei, reflectCoordCLM_single_self, map_neg] at hval
        change fderiv ℝ u x ei ≤ 0
        linarith
      · exact (hu.2.2.2.2.2.1 i x hx_cube hxipos).le)
  rw [hy_add] at hhopf
  have hwi_fd : fderiv ℝ wi 0 e = -(fderiv ℝ (fderiv ℝ u) 0 ei ei) := by
    have hcd0 : ContDiffAt ℝ 1 (fderiv ℝ u) 0 :=
      (hu.1.contDiffAt (hopen.mem_nhds
        (zero_mem_fundamentalCube (d := d) hp))).fderiv_right (m := 1) (by simp)
    have ha := ((hcd0.differentiableAt one_ne_zero).hasFDerivAt.clm_apply
      (hasFDerivAt_const ei 0)).fderiv
    have hval := congrFun (congrArg DFunLike.coe ha) e
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply, e,
      map_neg] at hval
    have hwi_eq : (fun y ↦ fderiv ℝ u y ei) = wi := rfl
    rw [hwi_eq, ← map_neg] at hval
    exact hval
  rw [hwi_fd] at hhopf
  exact neg_pos.mp hhopf

/-- **Lemma 4.5**: For every unit direction `e ∈ S^{d-1}`, the second
directional derivative `∂_e^2 u(0)` is strictly negative, so the origin is a non-degenerate
maximum point of `u`. -/
theorem second_directional_deriv_neg_at_zero {d : ℕ} {p φ lamPhi lamOmega : ℝ}
    (hp : 0 < p) (hφ : 0 < φ) {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u)
    (hel : SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u)
    {e : EuclideanSpace ℝ (Fin d)} (he : ‖e‖ = 1) :
    fderiv ℝ (fderiv ℝ u) 0 e e < 0 := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hexp : e = ∑ i : Fin d, e i • EuclideanSpace.single i 1 := by
    simpa [b] using (b.sum_repr e).symm
  rw [hexp]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]
  have hdiag : ∀ i : Fin d,
      (∑ j : Fin d, e j *
        fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) =
      e i * fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    intro i
    rw [Finset.sum_eq_single i]
    · intro j _ hji
      rw [hessian_diagonal_at_zero hp hu hji, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hsum_eq :
      (∑ i : Fin d, e i * ∑ j : Fin d, e j *
        fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)) =
      ∑ i : Fin d, e i * (e i *
        fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [hdiag i]
  rw [hsum_eq]
  have hne : Nonempty (Fin d) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have he0 : e = 0 := PiLp.ext fun i ↦ isEmptyElim i
    rw [he0, norm_zero] at he
    norm_num at he
  have hsome : ∃ i : Fin d, e i ≠ 0 := by
    by_contra hall
    push Not at hall
    have he0 : e = 0 := PiLp.ext fun i ↦ hall i
    rw [he0, norm_zero] at he
    norm_num at he
  obtain ⟨i₀, hi₀⟩ := hsome
  have hsum_neg : ∑ i : Fin d,
      e i * (e i * fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1)) < 0 := by
    calc ∑ i : Fin d,
          e i * (e i * fderiv ℝ (fderiv ℝ u) 0 (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1))
        < ∑ _i : Fin d, (0 : ℝ) := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · have hlam := (coord_second_deriv_neg_at_zero hp hφ hG hχ hu hel i).le
            have hsq : 0 ≤ e i * e i := mul_self_nonneg (e i)
            rw [← mul_assoc]
            exact mul_nonpos_of_nonneg_of_nonpos hsq hlam
          · have hlam := coord_second_deriv_neg_at_zero hp hφ hG hχ hu hel i₀
            have hsq : 0 < e i₀ * e i₀ := mul_self_pos.mpr hi₀
            rw [← mul_assoc]
            exact mul_neg_of_pos_of_neg hsq hlam
      _ = 0 := by simp
  convert hsum_neg using 2

/-- Non-degeneracy of the Hessian bilinear form `D^2 u(0)` on all nonzero vectors `v ≠ 0`. -/
theorem nondegenerate_max_at_zero {d : ℕ} {p φ lamPhi lamOmega : ℝ}
    (hp : 0 < p) (hφ : 0 < φ) {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u)
    (hel : SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    fderiv ℝ (fderiv ℝ u) 0 v v < 0 := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    simp [e, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hv_eq : v = ‖v‖ • e := by
    simp [e, smul_smul, mul_inv_cancel₀ hnv.ne']
  conv_lhs => rw [hv_eq]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hneg := second_directional_deriv_neg_at_zero hp hφ hG hχ hu hel he
  have hsq : 0 < ‖v‖ * ‖v‖ := mul_pos hnv hnv
  nlinarith

/-! ### Local Strict Convexity of Superlevel Sets Near the Maximum -/

/-- **Lines 719–722**: Because `D^2 u(0)` is strictly negative definite and `0` is the unique
maximum of `u` in `Q_p`, there exists a threshold `c^* < u(0)` such that the superlevel set
`{x ∈ Q_p | c < u x}` is convex for every `c ∈ [c^*, u(0))`. -/
theorem local_strict_convexity_near_max {d : ℕ} {p φ lamPhi lamOmega : ℝ}
    (hp : 0 < p) (hφ : 0 < φ) {G χ : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hχ : ContDiff ℝ ∞ χ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : IsSteinerSymmetricAtOrigin p u)
    (hel : SatisfiesCahnHilliardEL p φ lamPhi lamOmega G χ u) :
    ∃ c_star < u 0, ∀ c ∈ Ico c_star (u 0),
      Convex ℝ {x ∈ fundamentalCube d p | c < u x} := by
  by_cases hempty : Nonempty (Fin d)
  · let _ := hempty
    have hsph_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
      NormedSpace.sphere_nonempty.mpr zero_le_one
    have hquad_cont : Continuous (fun e : EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (fderiv ℝ u) 0 e e) :=
      ((fderiv ℝ (fderiv ℝ u) 0).continuous₂).comp (continuous_id.prodMk continuous_id)
    obtain ⟨e_max, he_mem, he_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_isMaxOn hsph_ne
        hquad_cont.continuousOn
    rw [mem_sphere_zero_iff_norm] at he_mem
    set lamMax := -(fderiv ℝ (fderiv ℝ u) 0 e_max e_max) with hlamMax_def
    have hlamMax_pos : 0 < lamMax :=
      neg_pos.mpr (second_directional_deriv_neg_at_zero hp hφ hG hχ hu hel he_mem)
    have hquad_bound : ∀ v : EuclideanSpace ℝ (Fin d),
        fderiv ℝ (fderiv ℝ u) 0 v v ≤ -lamMax * ‖v‖ ^ 2 := by
      intro v
      by_cases hv : v = 0
      · simp [hv]
      · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
        let e := ‖v‖⁻¹ • v
        have he1 : e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
          rw [mem_sphere_zero_iff_norm]
          simp [e, norm_smul, inv_mul_cancel₀ hnv.ne']
        have hv_eq : v = ‖v‖ • e := by
          simp [e, smul_smul, mul_inv_cancel₀ hnv.ne']
        have hle : fderiv ℝ (fderiv ℝ u) 0 e e ≤ fderiv ℝ (fderiv ℝ u) 0 e_max e_max :=
          he_max he1
        conv_lhs => rw [hv_eq]
        simp only [map_smul, smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg ‖v‖]
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp (isOpen_fundamentalCube d p) 0
      (zero_mem_fundamentalCube (d := d) hp)
    have hcd3 : ContDiffAt ℝ 3 u 0 :=
      (hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds
        (zero_mem_fundamentalCube (d := d) hp))).of_le (by norm_num)
    have hd2_cont : ContinuousAt (fderiv ℝ (fderiv ℝ u)) 0 :=
      ((hcd3.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) le_rfl).continuousAt
    have hr₁_ev := Metric.tendsto_nhds.mp hd2_cont.tendsto (lamMax / 2) (half_pos hlamMax_pos)
    obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.eventually_nhds_iff.mp hr₁_ev
    set ρ := min (r₀ / 2) (r₁ / 2) with hρ_def
    have hρ : 0 < ρ := lt_min (half_pos hr₀) (half_pos hr₁)
    have hρ_le_r₀ : ρ ≤ r₀ / 2 := min_le_left _ _
    have hρ_le_r₁ : ρ ≤ r₁ / 2 := min_le_right _ _
    have hρ_cube : closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ ⊆ fundamentalCube d p := fun x hx ↦
      hr₀_sub (by
        rw [mem_closedBall, dist_zero_right] at hx
        rw [mem_ball, dist_zero_right]
        linarith)
    -- `u` is concave on `ball 0 ρ` because its second derivative is negative semidefinite there.
    have hconcave_ball : ConcaveOn ℝ (ball (0 : EuclideanSpace ℝ (Fin d)) ρ) u := by
      refine ⟨convex_ball 0 ρ, fun x hx y hy a b ha hb hab ↦ ?_⟩
      let seg : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
      let g : ℝ → ℝ := fun t ↦ u (seg t)
      have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, seg t ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        intro t ht
        have hcomb : seg t = (1 - t) • x + t • y := by
          simp only [seg]
          module
        rw [hcomb]
        exact (convex_ball (0 : EuclideanSpace ℝ (Fin d)) ρ) hx hy
          (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hseg_deriv : ∀ t : ℝ, HasDerivAt seg (y - x) t := fun t ↦ by
        have hd : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
          simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
        exact hd
      have hg_diff : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt g (fderiv ℝ u (seg t) (y - x)) t := by
        intro t ht
        have hudiff : DifferentiableAt ℝ u (seg t) :=
          ((hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds
            (hρ_cube (ball_subset_closedBall (hseg_mem t ht))))).differentiableAt (by simp))
        exact hudiff.hasFDerivAt.comp_hasDerivAt t (hseg_deriv t)
      have hg_deriv_eq : ∀ t ∈ Icc (0 : ℝ) 1, deriv g t = fderiv ℝ u (seg t) (y - x) :=
        fun t ht ↦ (hg_diff t ht).deriv
      have hg'_diff : ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun s ↦ fderiv ℝ u (seg s) (y - x))
            (fderiv ℝ (fderiv ℝ u) (seg t) (y - x) (y - x)) t := by
        intro t ht
        have hucd_t : ContDiffAt ℝ 2 u (seg t) :=
          (hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds
            (hρ_cube (ball_subset_closedBall (hseg_mem t (Ioo_subset_Icc_self ht)))))).of_le
            (by norm_num)
        have hfd1_t : DifferentiableAt ℝ (fderiv ℝ u) (seg t) :=
          (hucd_t.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
        have hc := (hfd1_t.hasFDerivAt.comp_hasDerivAt t (hseg_deriv t)).clm_apply
          (hasDerivAt_const t (y - x))
        simpa using hc
      have hg'_cont : ContinuousOn (fun s ↦ fderiv ℝ u (seg s) (y - x)) (Icc (0 : ℝ) 1) := by
        have hfd_cont : ContinuousOn (fderiv ℝ u) (ball (0 : EuclideanSpace ℝ (Fin d)) ρ) := by
          intro z hz
          have hucd_z : ContDiffAt ℝ 2 u z :=
            (hu.1.contDiffAt ((isOpen_fundamentalCube d p).mem_nhds
              (hρ_cube (ball_subset_closedBall hz)))).of_le (by norm_num)
          exact (hucd_z.fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
        have hseg_cont : Continuous seg :=
          continuous_const.add (continuous_id.smul continuous_const)
        exact ((hfd_cont.comp hseg_cont.continuousOn hseg_mem).clm_apply continuousOn_const)
      have hg'_anti : AntitoneOn (fun s ↦ fderiv ℝ u (seg s) (y - x)) (Ioo (0 : ℝ) 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1)
          (hg'_cont.mono Ioo_subset_Icc_self)
          (fun t ht ↦ by
            rw [interior_Ioo] at ht
            exact (hg'_diff t ht).differentiableAt.differentiableWithinAt)
          fun t ht ↦ ?_
        rw [interior_Ioo] at ht
        rw [(hg'_diff t ht).deriv]
        have hz_ball := hseg_mem t (Ioo_subset_Icc_self ht)
        have hz_r₁ : dist (seg t) 0 < r₁ := by
          rw [mem_ball] at hz_ball
          linarith
        have hnorm_diff : ‖fderiv ℝ (fderiv ℝ u) (seg t) - fderiv ℝ (fderiv ℝ u) 0‖ <
            lamMax / 2 := by
          simpa [dist_eq_norm] using hr₁_bound hz_r₁
        have hbilin :
            |fderiv ℝ (fderiv ℝ u) (seg t) (y - x) (y - x) -
              fderiv ℝ (fderiv ℝ u) 0 (y - x) (y - x)| ≤
            ‖fderiv ℝ (fderiv ℝ u) (seg t) - fderiv ℝ (fderiv ℝ u) 0‖ * ‖y - x‖ * ‖y - x‖ := by
          have hsub : fderiv ℝ (fderiv ℝ u) (seg t) (y - x) (y - x) -
              fderiv ℝ (fderiv ℝ u) 0 (y - x) (y - x) =
              (fderiv ℝ (fderiv ℝ u) (seg t) - fderiv ℝ (fderiv ℝ u) 0) (y - x) (y - x) := by
            simp
          rw [hsub, ← Real.norm_eq_abs]
          exact (fderiv ℝ (fderiv ℝ u) (seg t) - fderiv ℝ (fderiv ℝ u) 0).le_opNorm₂
            (y - x) (y - x)
        have h1 := (abs_le.mp hbilin).2
        have h2 := hquad_bound (y - x)
        nlinarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnorm_diff.le (norm_nonneg (y - x)))
          (norm_nonneg (y - x))]
      have hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) g := by
        refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1)
          (fun t ht ↦ (hg_diff t ht).differentiableAt.continuousAt.continuousWithinAt)
          (fun t ht ↦ (hg_diff t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
        rw [interior_Icc]
        exact hg'_anti.congr fun t ht ↦ (hg_deriv_eq t (Ioo_subset_Icc_self ht)).symm
      have hcomb_eval := hg_conc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
        ha hb hab
      have hg0 : g 0 = u x := by simp [g, seg]
      have hg1 : g 1 = u y := by simp [g, seg]
      have hgb : seg (a * 0 + b * 1) = a • x + b • y := by
        simp only [seg, mul_zero, mul_one, zero_add]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        module
      simp only [g, hg0, hg1, smul_eq_mul] at hcomb_eval
      rw [← hgb]
      exact hcomb_eval
    obtain ⟨x_sph, hx_sph_mem, hx_sph_max⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) ρ).exists_isMaxOn
        (NormedSpace.sphere_nonempty.mpr hρ.le)
        (hu.1.continuousOn.mono (sphere_subset_closedBall.trans hρ_cube))
    have hx_sph_ne : x_sph ≠ 0 := by
      intro h0
      rw [h0, mem_sphere, dist_self] at hx_sph_mem
      linarith
    set c_star := u x_sph with hc_star_def
    have hc_star_lt : c_star < u 0 :=
      hu.2.2.1 x_sph (hρ_cube (sphere_subset_closedBall hx_sph_mem)) hx_sph_ne
    refine ⟨c_star, hc_star_lt, fun c hc ↦ ?_⟩
    have hsub_ball : {x ∈ fundamentalCube d p | c < u x} ⊆
        ball (0 : EuclideanSpace ℝ (Fin d)) ρ := by
      intro x ⟨hx_cube, hx_gt⟩
      by_contra hx_not_ball
      rw [mem_ball, dist_zero_right, not_lt] at hx_not_ball
      have hnx_pos : 0 < ‖x‖ := hρ.trans_le hx_not_ball
      let e := ‖x‖⁻¹ • x
      have he1 : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hnx_pos.ne']
      have hx_eq : x = ‖x‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hnx_pos.ne']
      have hρe_sph : ρ • e ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) ρ := by
        rw [mem_sphere_zero_iff_norm]
        simp [norm_smul, he1, abs_of_pos hρ]
      have hle_sph : u x ≤ u (ρ • e) := by
        rcases eq_or_lt_of_le hx_not_ball with hρ_eq | hρ_lt
        · rw [hx_eq, hρ_eq]
        · rw [hx_eq]
          exact (hu.2.2.2.1 e he1 ρ ‖x‖ hρ.le hρ_lt (hx_eq ▸ hx_cube)).le
      have hle_cstar : u (ρ • e) ≤ c_star := hx_sph_max hρe_sph
      linarith [hc.1]
    have heq_set : {x ∈ fundamentalCube d p | c < u x} =
        {x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) ρ | c < u x} := by
      ext x
      refine ⟨fun hx ↦ ⟨hsub_ball hx, hx.2⟩,
        fun hx ↦ ⟨hρ_cube (ball_subset_closedBall hx.1), hx.2⟩⟩
    rw [heq_set]
    intro x hx y hy a b ha hb hab
    refine ⟨hconcave_ball.1 hx.1 hy.1 ha hb hab, ?_⟩
    have hconc_xy := hconcave_ball.2 hx.1 hy.1 ha hb hab
    simp only [smul_eq_mul] at hconc_xy
    have hlt_comb : c < a * u x + b * u y := by
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab
        subst hab
        simpa using hy.2
      · have h1 : a * c < a * u x := mul_lt_mul_of_pos_left hx.2 ha'
        have h2 : b * c ≤ b * u y := mul_le_mul_of_nonneg_left hy.2.le hb
        have hc_eq : a * c + b * c = c := by linear_combination c * hab
        linarith
    exact hlt_comb.trans_le hconc_xy
  · rw [not_nonempty_iff] at hempty
    refine ⟨u 0 - 1, by linarith, fun c hc ↦ ?_⟩
    have heq : {x ∈ fundamentalCube d p | c < u x} = {(0 : EuclideanSpace ℝ (Fin d))} := by
      ext x
      have hx0 : x = 0 := PiLp.ext fun i ↦ isEmptyElim i
      subst hx0
      simp [hc.2]
    rw [heq]
    exact convex_singleton 0

end Papers.arxiv_2104_03689
