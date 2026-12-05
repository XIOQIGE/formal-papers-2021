module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.BlowUpTheorem
public import Papers.arxiv_2104_01513.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Sobolev.W1p.Extension
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Non-Vacuity Witnesses and Remark 2.1 Independence Analysis

This module constructs explicit smooth compactly-supported initial data in `H¹₀(Ω; ℝ³)` on
the unit disk `Ω = B₁(0) ⊆ ℝ²` to establish:

1. **Joint non-vacuity of Theorem 2.1 (`theorem_main_nonvacuous`)**:
   On the unit disk `Ω = B₁(0) ⊆ ℝ²` with `H₀ = 1 ≠ 0`, a rescaled smooth Hopf-type bubble
   `u₀ ∈ H¹₀(B₁(0); ℝ³) \ {0}` satisfies the subcritical energy condition
   `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`).
2. **Remark 2.1 (`remark_2_1_huang_not_implies_initial` and corollaries)**:
   Comparison with the joint blow-up condition of Huang–Tan–Wang (2011),
   `E(u₀) < 4π / (3 H₀²)` and `|∫_Ω u₀ · (u₀_x ∧ u₀_y)| > 4π / |H₀|³` (with the volume condition
   dropped when `E(u₀) < 0`):
   * `remark_2_1_unitDisk_joint_separation` and `remark_2_1_huang_not_implies_initial`: a spatially
     concentrated zero-extended Hopf-type bubble on `B₁(0)` simultaneously satisfies
     `0 < E(u₀) < 4π / (3 H₀²)` and `|∫_Ω u₀ · (u₀_x ∧ u₀_y)| > 4π / |H₀|³` (hence the full
     joint condition of `\cite{Huang}`), while failing `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`.
   * `remark_2_1_huang_energy_not_implies_initial` and
     `remark_2_1_huang_volume_not_implies_initial`: individual subcritical-energy and
     supercritical-volume separation corollaries.
   (The converse direction `remark_2_1_initial_not_implies_huang` is proved in
   `Papers.«arxiv-2104.01513».MultiDiskExamples`.)

## Main declarations

* `Papers.«arxiv-2104.01513».unitDisk2D`: the open unit disk `B₁(0) ⊆ ℝ²`.
* `Papers.«arxiv-2104.01513».l2NormSq_smul`, `Papers.«arxiv-2104.01513».dirichletNormSq_smul`,
  `Papers.«arxiv-2104.01513».tripleVolumeIntegral_smul`: scaling identities on `H¹₀(Ω; ℝ³)`.
* `Papers.«arxiv-2104.01513».theorem_main_nonvacuous`: non-vacuity witness for Theorem 2.1.
* `Papers.«arxiv-2104.01513».remark_2_1_unitDisk_joint_separation`,
  `Papers.«arxiv-2104.01513».remark_2_1_huang_not_implies_initial`,
  `Papers.«arxiv-2104.01513».remark_2_1_huang_energy_not_implies_initial`,
  `Papers.«arxiv-2104.01513».remark_2_1_huang_volume_not_implies_initial`: Remark 2.1.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### 1. Unit Disk Domain and Scaling Identities on `H¹₀(Ω; ℝ³)` -/

/-- The open unit disk `B₁(0) ⊆ ℝ²`. -/
def unitDisk2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- `unitDisk2D` is bounded. -/
theorem unitDisk2D_isBounded :
    Bornology.IsBounded (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

/-- `unitDisk2D` is nonempty (`0 ∈ B₁(0)`). -/
theorem unitDisk2D_nonempty :
    (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Metric.mem_ball_self zero_lt_one⟩

/-- Quadratic scaling of `l2NormSq` under scalar multiplication. -/
theorem l2NormSq_smul {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (s : ℝ) (u : H10Vec3 Omega) :
    l2NormSq (s • u) = s ^ 2 * l2NormSq u := by
  rw [l2NormSq_def, l2NormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe : ((s • u) i : TauCeti.W1p volume Omega 2) =
      s • (u i : TauCeti.W1p volume Omega 2) := rfl
  have hval : TauCeti.W1p.value ((s • u) i : TauCeti.W1p volume Omega 2) =
      s • TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) := by
    rw [hcoe]
    simp only [← TauCeti.W1p.valueL_apply]
    exact map_smul TauCeti.W1p.valueL s (u i : TauCeti.W1p volume Omega 2)
  rw [hval, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Quadratic scaling of `dirichletNormSq` under scalar multiplication. -/
theorem dirichletNormSq_smul {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (s : ℝ) (u : H10Vec3 Omega) :
    dirichletNormSq (s • u) = s ^ 2 * dirichletNormSq u := by
  rw [dirichletNormSq_def, dirichletNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoe : ((s • u) i : TauCeti.W1p volume Omega 2) =
      s • (u i : TauCeti.W1p volume Omega 2) := rfl
  have hgrad : TauCeti.W1p.gradient ((s • u) i : TauCeti.W1p volume Omega 2) =
      s • TauCeti.W1p.gradient (u i : TauCeti.W1p volume Omega 2) := by
    rw [hcoe]
    simp only [← TauCeti.W1p.gradientL_apply]
    exact map_smul TauCeti.W1p.gradientL s (u i : TauCeti.W1p volume Omega 2)
  rw [hgrad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- Cubic scaling of `tripleVolumeIntegral` under scalar multiplication. -/
theorem tripleVolumeIntegral_smul {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (s : ℝ) (u : H10Vec3 Omega) :
    tripleVolumeIntegral (s • u) = s ^ 3 * tripleVolumeIntegral u := by
  rw [tripleVolumeIntegral_def, tripleVolumeIntegral_def, ← integral_const_mul]
  have hv : ∀ i : Fin 3,
      (TauCeti.W1p.value ((s • u) i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ s * TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) x := by
    intro i
    have hcoe : ((s • u) i : TauCeti.W1p volume Omega 2) =
        s • (u i : TauCeti.W1p volume Omega 2) := rfl
    have h1 : TauCeti.W1p.value ((s • u) i : TauCeti.W1p volume Omega 2) =
        s • TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) := by
      rw [hcoe]
      simp only [← TauCeti.W1p.valueL_apply]
      exact map_smul TauCeti.W1p.valueL s (u i : TauCeti.W1p volume Omega 2)
    rw [h1]
    filter_upwards [Lp.coeFn_smul s
      (TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2))] with x hx
    simpa [Pi.smul_apply, smul_eq_mul] using hx
  have hpd (j : Fin 2) (i : Fin 3) :
      (TauCeti.PDE.w1pPartialDerivL j ((s • u) i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega]
        fun x ↦ s * TauCeti.PDE.w1pPartialDerivL j (u i : TauCeti.W1p volume Omega 2) x := by
    have hcoe : ((s • u) i : TauCeti.W1p volume Omega 2) =
        s • (u i : TauCeti.W1p volume Omega 2) := rfl
    have h1 : TauCeti.PDE.w1pPartialDerivL j ((s • u) i : TauCeti.W1p volume Omega 2) =
        s • TauCeti.PDE.w1pPartialDerivL j (u i : TauCeti.W1p volume Omega 2) := by
      rw [hcoe]
      exact map_smul (TauCeti.PDE.w1pPartialDerivL j) s (u i : TauCeti.W1p volume Omega 2)
    rw [h1]
    filter_upwards [Lp.coeFn_smul s
      (TauCeti.PDE.w1pPartialDerivL j (u i : TauCeti.W1p volume Omega 2))] with x hx
    simpa [Pi.smul_apply, smul_eq_mul] using hx
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 hv, ae_all_iff.2 (hpd 0), ae_all_iff.2 (hpd 1)] with x h0 hx hy
  have hval : sobolevValVec (s • u) x = s • sobolevValVec u x := by
    ext i
    change TauCeti.W1p.value ((s • u) i : TauCeti.W1p volume Omega 2) x =
      s * TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) x
    exact h0 i
  have hpx : sobolevPartialXVec (s • u) x = s • sobolevPartialXVec u x := by
    ext i
    change TauCeti.PDE.w1pPartialDerivL 0 ((s • u) i : TauCeti.W1p volume Omega 2) x =
      s * TauCeti.PDE.w1pPartialDerivL 0 (u i : TauCeti.W1p volume Omega 2) x
    exact hx i
  have hpy : sobolevPartialYVec (s • u) x = s • sobolevPartialYVec u x := by
    ext i
    change TauCeti.PDE.w1pPartialDerivL 1 ((s • u) i : TauCeti.W1p volume Omega 2) x =
      s * TauCeti.PDE.w1pPartialDerivL 1 (u i : TauCeti.W1p volume Omega 2) x
    exact hy i
  rw [hval, hpx, hpy, vec3Cross_smul_left, vec3Cross_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_right]
  simp only [starRingEnd_apply, star_trivial]
  ring

/-! ### 2. Smooth Compactly-Vanishing Profiles on the Unit Disk -/

/-- Radial quadratic cutoff `1 - (x₀² + x₁²)` vanishing on the unit circle `∂B₁(0)`. -/
def bumpDisk (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - (x 0 ^ 2 + x 1 ^ 2)

private lemma norm_sq_eq_coord_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma bumpDisk_pos_of_mem_ball {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    0 < bumpDisk x := by
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hsq : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
  rw [norm_sq_eq_coord_sq] at hsq
  dsimp only [bumpDisk]
  linarith

private lemma bumpDisk_eq_zero_of_mem_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    bumpDisk x = 0 := by
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
    dist_zero_right] at hx
  have hsq : ‖x‖ ^ 2 = 1 := by rw [hx, one_pow]
  rw [norm_sq_eq_coord_sq] at hsq
  dsimp only [bumpDisk]
  linarith

private lemma contDiff_bumpDisk : ContDiff ℝ 2 bumpDisk := by
  have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hx1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact contDiff_const.sub ((hx0.pow 2).add (hx1.pow 2))

private lemma hasFDerivAt_bumpDisk (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt bumpDisk
      (-((2 * x 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (2 * x 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x := by
  have hx0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hx1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1)
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 ^ 2)
      ((2 * x 0) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    simpa [pow_one] using hx0.pow 2
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 ^ 2)
      ((2 * x 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    simpa [pow_one] using hx1.pow 2
  exact (h0.add h1).const_sub 1

private lemma partialX_bumpDisk (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ bumpDisk x (EuclideanSpace.single 0 1) = -2 * x 0 := by
  rw [(hasFDerivAt_bumpDisk x).fderiv]
  simp

private lemma partialY_bumpDisk (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ bumpDisk x (EuclideanSpace.single 1 1) = -2 * x 1 := by
  rw [(hasFDerivAt_bumpDisk x).fderiv]
  simp

/-- Smooth negatively-oriented Hopf-type bubble profile on the unit disk. -/
def bubbleNeg (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(bumpDisk x), x 0 * bumpDisk x, x 1 * bumpDisk x]

/-- `bubbleNeg` is `C²` on `ℝ²`. -/
lemma contDiff_bubbleNeg : ContDiff ℝ 2 bubbleNeg := by
  have hx0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hx1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hfn : bubbleNeg = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (-(bumpDisk x)) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) +
      ((x 0 * bumpDisk x) • (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) +
       (x 1 * bumpDisk x) • (EuclideanSpace.single 2 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))) := by
    ext x j
    fin_cases j <;> simp [bubbleNeg]
  rw [hfn]
  exact (contDiff_bumpDisk.neg.smul contDiff_const).add
    (((hx0.mul contDiff_bumpDisk).smul contDiff_const).add
      ((hx1.mul contDiff_bumpDisk).smul contDiff_const))

private lemma hasFDerivAt_coord_mul_bumpDisk (j : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j * bumpDisk y)
      (x j • fderiv ℝ bumpDisk x +
        bumpDisk x • (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
  have hxj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
  have hb : HasFDerivAt bumpDisk (fderiv ℝ bumpDisk x) x :=
    (contDiff_bumpDisk.differentiable (by decide) x).hasFDerivAt
  exact hxj.mul hb

private lemma partialX_bubbleNeg (x : EuclideanSpace ℝ (Fin 2)) :
    partialX bubbleNeg x =
      WithLp.toLp 2 ![2 * x 0, bumpDisk x - 2 * x 0 ^ 2, -2 * x 0 * x 1] := by
  have hd : DifferentiableAt ℝ bubbleNeg x :=
    (contDiff_bubbleNeg.differentiable (by decide)) x
  ext i
  rw [partialX_apply hd i]
  fin_cases i
  · change (fderiv ℝ (fun y ↦ bubbleNeg y 0) x) (EuclideanSpace.single 0 1) =
      (WithLp.toLp 2 ![2 * x 0, bumpDisk x - 2 * x 0 ^ 2, -2 * x 0 * x 1]) 0
    have hf : HasFDerivAt (fun y ↦ bubbleNeg y 0) (-(fderiv ℝ bumpDisk x)) x := by
      convert (contDiff_bumpDisk.differentiable (by decide) x).hasFDerivAt.neg using 1
      ext y; simp [bubbleNeg]
    rw [hf.fderiv, neg_apply, partialX_bumpDisk]
    simp
  · change (fderiv ℝ (fun y ↦ y 0 * bumpDisk y) x) (EuclideanSpace.single 0 1) =
      (WithLp.toLp 2 ![2 * x 0, bumpDisk x - 2 * x 0 ^ 2, -2 * x 0 * x 1]) 1
    rw [(hasFDerivAt_coord_mul_bumpDisk 0 x).fderiv]
    simp [partialX_bumpDisk]; ring
  · change (fderiv ℝ (fun y ↦ y 1 * bumpDisk y) x) (EuclideanSpace.single 0 1) =
      (WithLp.toLp 2 ![2 * x 0, bumpDisk x - 2 * x 0 ^ 2, -2 * x 0 * x 1]) 2
    rw [(hasFDerivAt_coord_mul_bumpDisk 1 x).fderiv]
    simp [partialX_bumpDisk]; ring

private lemma partialY_bubbleNeg (x : EuclideanSpace ℝ (Fin 2)) :
    partialY bubbleNeg x =
      WithLp.toLp 2 ![2 * x 1, -2 * x 0 * x 1, bumpDisk x - 2 * x 1 ^ 2] := by
  have hd : DifferentiableAt ℝ bubbleNeg x :=
    (contDiff_bubbleNeg.differentiable (by decide)) x
  ext i
  rw [partialY_apply hd i]
  fin_cases i
  · change (fderiv ℝ (fun y ↦ bubbleNeg y 0) x) (EuclideanSpace.single 1 1) =
      (WithLp.toLp 2 ![2 * x 1, -2 * x 0 * x 1, bumpDisk x - 2 * x 1 ^ 2]) 0
    have hf : HasFDerivAt (fun y ↦ bubbleNeg y 0) (-(fderiv ℝ bumpDisk x)) x := by
      convert (contDiff_bumpDisk.differentiable (by decide) x).hasFDerivAt.neg using 1
      ext y; simp [bubbleNeg]
    rw [hf.fderiv, neg_apply, partialY_bumpDisk]
    simp
  · change (fderiv ℝ (fun y ↦ y 0 * bumpDisk y) x) (EuclideanSpace.single 1 1) =
      (WithLp.toLp 2 ![2 * x 1, -2 * x 0 * x 1, bumpDisk x - 2 * x 1 ^ 2]) 1
    rw [(hasFDerivAt_coord_mul_bumpDisk 0 x).fderiv]
    simp [partialY_bumpDisk]; ring
  · change (fderiv ℝ (fun y ↦ y 1 * bumpDisk y) x) (EuclideanSpace.single 1 1) =
      (WithLp.toLp 2 ![2 * x 1, -2 * x 0 * x 1, bumpDisk x - 2 * x 1 ^ 2]) 2
    rw [(hasFDerivAt_coord_mul_bumpDisk 1 x).fderiv]
    simp [partialY_bumpDisk]; ring

private lemma triple_bubbleNeg (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪bubbleNeg x, vec3Cross (partialX bubbleNeg x) (partialY bubbleNeg x)⟫_ℝ =
      -(bumpDisk x) ^ 3 := by
  rw [partialX_bubbleNeg, partialY_bubbleNeg, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_three]
  simp only [bubbleNeg, vec3Cross_apply, crossProduct, LinearMap.mk₂_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, bumpDisk]
  ring

private lemma exists_lift_bounded
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hw_cd : ContDiff ℝ 2 w)
    (hw_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x = 0) :
    ∃ u : H10Vec3 Omega,
      ∀ i : Fin 3,
        (TauCeti.W1p.value (u i : TauCeti.W1p volume Omega 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ w x i := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hOm := Omega.isOpen.measurableSet
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
  have hcomp (i : Fin 3) : ∃ v : TauCeti.W1p0 volume Omega 2,
      (TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] fun x ↦ w x i := by
    let wi : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ w x i
    have hwi_cd : ContDiff ℝ 2 wi :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp hw_cd
    obtain ⟨Sw, hSw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn
      hwi_cd.continuous.continuousOn
    obtain ⟨Sdw, hSdw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn
      (hwi_cd.continuous_fderiv two_ne_zero).continuousOn
    have hv : MemLp wi 2 μ := by
      refine MemLp.of_bound (hwi_cd.continuous.aestronglyMeasurable.mono_measure
        Measure.restrict_le_self) (max Sw 0) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      exact (hSw x (subset_closure hx)).trans (le_max_left _ _)
    have hg : MemLp (∇ wi) 2 μ := by
      refine MemLp.of_bound (TauCeti.measurable_gradient wi).aestronglyMeasurable (max Sdw 0) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      have hgn : ‖∇ wi x‖ = ‖fderiv ℝ wi x‖ := by simp [gradient]
      rw [hgn]
      exact (hSdw x (subset_closure hx)).trans (le_max_left _ _)
    obtain ⟨U, hUv, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
      (hwi_cd.contDiffOn.of_le one_le_two) hv hg
    refine ⟨⟨U, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
      ENNReal.ofNat_ne_top hOmega_bdd hwi_cd.continuous.continuousOn
      (fun x hx ↦ by dsimp only [wi]; rw [hw_zero x hx]; simp) hUv⟩, hUv⟩
  choose v hv using hcomp
  exact ⟨WithLp.toLp 2 v, hv⟩

/-- Existence of an `H¹₀(B₁(0); ℝ³)` lift for any `C²` map vanishing on `∂B₁(0)`. -/
lemma exists_lift_unitDisk2D
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hw_cd : ContDiff ℝ 2 w)
    (hw_zero : ∀ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1), w x = 0) :
    ∃ u : H10Vec3 unitDisk2D,
      ∀ i : Fin 3,
        (TauCeti.W1p.value (u i : TauCeti.W1p volume unitDisk2D 2) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitDisk2D] fun x ↦ w x i :=
  exists_lift_bounded unitDisk2D_isBounded hw_cd hw_zero

/-- `H¹₀(B₁(0); ℝ³)` lift of `bubbleNeg`. -/
def bubbleNegSob : H10Vec3 unitDisk2D :=
  (exists_lift_unitDisk2D contDiff_bubbleNeg fun x hx ↦ by
    ext i
    fin_cases i <;> simp [bubbleNeg, bumpDisk_eq_zero_of_mem_frontier hx]).choose

/-- Almost-everywhere representative of `bubbleNegSob` on `B₁(0)`. -/
lemma bubbleNegSob_ae : ∀ i : Fin 3,
    (TauCeti.W1p.value (bubbleNegSob i : TauCeti.W1p volume unitDisk2D 2) :
      EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitDisk2D] fun x ↦ bubbleNeg x i :=
  (exists_lift_unitDisk2D contDiff_bubbleNeg fun x hx ↦ by
    ext i
    fin_cases i <;> simp [bubbleNeg, bumpDisk_eq_zero_of_mem_frontier hx]).choose_spec

private lemma integral_bumpDisk_pow_pos (k : ℕ) :
    0 < ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (bumpDisk x) ^ k := by
  let B2 := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
  have hsub : B2 ⊆ (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
    Metric.ball_subset_ball (by norm_num)
  have hmeas_pos : 0 < (volume B2).toReal := by
    have h1 : 0 < volume B2 := Metric.measure_ball_pos volume 0 (by norm_num)
    have h2 : volume B2 ≠ ⊤ := measure_ball_lt_top.ne
    exact ENNReal.toReal_pos h1.ne' h2
  have hconst_pos : 0 < ((3 / 4 : ℝ) ^ k) * (volume B2).toReal := by positivity
  have hint_B1 : IntegrableOn (fun x ↦ (bumpDisk x) ^ k)
      (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))) :=
    ((contDiff_bumpDisk.continuous.pow k).continuousOn.integrableOn_compact
      unitDisk2D_isBounded.isCompact_closure).mono_set subset_closure
  have hle_B2 : ((3 / 4 : ℝ) ^ k) * (volume B2).toReal ≤
      ∫ x in B2, (bumpDisk x) ^ k := by
    have hconst_eq : ∫ _ in B2, ((3 / 4 : ℝ) ^ k) = ((3 / 4 : ℝ) ^ k) * (volume B2).toReal := by
      simp [Measure.real, smul_eq_mul, mul_comm]
    rw [← hconst_eq]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
      (hint_B1.mono_set hsub) measurableSet_ball fun x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hsq : ‖x‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg x]
    rw [norm_sq_eq_coord_sq] at hsq
    have hb : (3 / 4 : ℝ) ≤ bumpDisk x := by dsimp only [bumpDisk]; linarith
    exact pow_le_pow_left₀ (by norm_num) hb k
  have hle_B1 : ∫ x in B2, (bumpDisk x) ^ k ≤
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (bumpDisk x) ^ k :=
    setIntegral_mono_set hint_B1
      (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦
        pow_nonneg (bumpDisk_pos_of_mem_ball hx).le k)
      (Filter.Eventually.of_forall fun _ hx ↦ hsub hx)
  linarith

/-- `bubbleNegSob` has strictly negative triple volume integral. -/
lemma tripleVolumeIntegral_bubbleNegSob_neg :
    tripleVolumeIntegral bubbleNegSob < 0 := by
  rw [tripleVolumeIntegral_eq_setIntegral_of_contDiffOn
    (contDiff_bubbleNeg.contDiffOn.of_le one_le_two) bubbleNegSob_ae]
  have hcongr : ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪bubbleNeg x, vec3Cross (partialX bubbleNeg x) (partialY bubbleNeg x)⟫_ℝ =
      -(∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (bumpDisk x) ^ 3) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_ball fun x _ ↦ triple_bubbleNeg x
  rw [hcongr]
  linarith [integral_bumpDisk_pow_pos 3]

/-- `bubbleNegSob` has strictly positive `L²` norm squared. -/
lemma l2NormSq_bubbleNegSob_pos : 0 < l2NormSq bubbleNegSob := by
  rw [l2NormSq_eq_setIntegral_of_ae_eq bubbleNegSob_ae]
  have hle : ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), (bumpDisk x) ^ 2 ≤
      ∫ x in (unitDisk2D : Set (EuclideanSpace ℝ (Fin 2))), ‖bubbleNeg x‖ ^ 2 := by
    refine setIntegral_mono_on
      (((contDiff_bumpDisk.continuous.pow 2).continuousOn.integrableOn_compact
        unitDisk2D_isBounded.isCompact_closure).mono_set subset_closure)
      (((contDiff_bubbleNeg.continuous.norm.pow 2).continuousOn.integrableOn_compact
        unitDisk2D_isBounded.isCompact_closure).mono_set subset_closure)
      measurableSet_ball fun x _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [bubbleNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x 0 * bumpDisk x), sq_nonneg (x 1 * bumpDisk x)]
  exact (integral_bumpDisk_pow_pos 2).trans_le hle

/-! ### 3. Joint Non-Vacuity of Theorem 2.1 -/

/-- **Non-vacuity of Theorem 2.1**: on the unit disk `Ω = B₁(0) ⊆ ℝ²` with `H₀ = 1 ≠ 0`, there
exists a non-zero initial datum `u₀ ∈ H¹₀(B₁(0); ℝ³)` satisfying `E(u₀) < (λ₁ / 6) ‖u₀‖₂²`. -/
theorem theorem_main_nonvacuous :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (_hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (_hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (H₀ : ℝ) (u₀ : H10Vec3 Omega),
      H₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀ := by
  have hV_neg := tripleVolumeIntegral_bubbleNegSob_neg
  have hD_nn := dirichletNormSq_nonneg bubbleNegSob
  have hL_pos := l2NormSq_bubbleNegSob_pos
  have hlam1 := firstDirichletEigenvalue2D_pos unitDisk2D_isBounded unitDisk2D_nonempty
  let s : ℝ := (dirichletNormSq bubbleNegSob + 1) / (-tripleVolumeIntegral bubbleNegSob)
  have hs_pos : 0 < s := by
    have hnum : 0 < dirichletNormSq bubbleNegSob + 1 := by linarith
    have hden : 0 < -tripleVolumeIntegral bubbleNegSob := by linarith
    exact div_pos hnum hden
  let u₀ : H10Vec3 unitDisk2D := s • bubbleNegSob
  have hE_neg : potentialEnergy 1 u₀ < 0 := by
    rw [potentialEnergy_def, dirichletNormSq_smul, tripleVolumeIntegral_smul]
    have hV_eq : s * tripleVolumeIntegral bubbleNegSob = -(dirichletNormSq bubbleNegSob + 1) := by
      dsimp only [s]
      field_simp [hV_neg.ne]
    have hcube : s ^ 3 * tripleVolumeIntegral bubbleNegSob =
        s ^ 2 * (s * tripleVolumeIntegral bubbleNegSob) := by ring
    rw [hcube, hV_eq]
    have hinner : (1 / 2 : ℝ) * dirichletNormSq bubbleNegSob +
        (2 * (1 : ℝ) / 3) * -(dirichletNormSq bubbleNegSob + 1) < 0 := by linarith
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs_pos
    nlinarith
  have hL_u₀ : 0 < l2NormSq u₀ := by
    rw [l2NormSq_smul]
    exact mul_pos (sq_pos_of_pos hs_pos) hL_pos
  have hrhs_pos : 0 < (firstDirichletEigenvalue2D unitDisk2D / 6) * l2NormSq u₀ := by
    positivity
  have hinit : potentialEnergy 1 u₀ < (firstDirichletEigenvalue2D unitDisk2D / 6) * l2NormSq u₀ :=
    hE_neg.trans hrhs_pos
  exact ⟨unitDisk2D, unitDisk2D_isBounded, unitDisk2D_nonempty, 1, u₀, one_ne_zero,
    (ne_zero_of_init unitDisk2D_isBounded hinit).2, hinit⟩

/-! ### 4. Remark 2.1: Concentrated Bubble and Joint Independence from Huang–Tan–Wang (2011) -/

private lemma volume_ball_two_toReal {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)).toReal = Real.pi * r ^ 2 := by
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

private def extendByZeroVec3 {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hsub : Omega₁ ≤ Omega₂) (v : H10Vec3 Omega₁) : H10Vec3 Omega₂ :=
  WithLp.toLp 2 fun i : Fin 3 ↦ TauCeti.W1p0.extendByZeroL hsub (v i)

private lemma l2NormSq_extendByZeroVec3 {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hsub : Omega₁ ≤ Omega₂) (v : H10Vec3 Omega₁) :
    l2NormSq (extendByZeroVec3 hsub v) = l2NormSq v := by
  rw [l2NormSq_def, l2NormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hsub (v i) :
    TauCeti.W1p volume Omega₂ 2)‖ ^ 2 = _
  rw [TauCeti.W1p0.norm_value_extendByZeroL]

private lemma dirichletNormSq_extendByZeroVec3 {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hsub : Omega₁ ≤ Omega₂) (v : H10Vec3 Omega₁) :
    dirichletNormSq (extendByZeroVec3 hsub v) = dirichletNormSq v := by
  rw [dirichletNormSq_def, dirichletNormSq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ‖TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub (v i) :
    TauCeti.W1p volume Omega₂ 2)‖ ^ 2 = _
  rw [TauCeti.W1p0.norm_gradient_extendByZeroL]

private lemma tripleVolumeIntegral_extendByZeroVec3
    {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin 2))}
    (hsub : Omega₁ ≤ Omega₂) (v : H10Vec3 Omega₁) :
    tripleVolumeIntegral (extendByZeroVec3 hsub v) = tripleVolumeIntegral v := by
  have hO₁ := Omega₁.isOpen.measurableSet
  have hval (i : Fin 3) :
      (TauCeti.W1p.value (extendByZeroVec3 hsub v i : TauCeti.W1p volume Omega₂ 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega₂]
        (Omega₁ : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.value (v i : TauCeti.W1p volume Omega₁ 2)) := by
    change TauCeti.W1p.value (TauCeti.W1p0.extendByZeroL hsub (v i) :
      TauCeti.W1p volume Omega₂ 2) =ᵐ[volume.restrict Omega₂] _
    rw [TauCeti.W1p0.value_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _
  have hgrad (i : Fin 3) :
      (TauCeti.W1p.gradient (extendByZeroVec3 hsub v i : TauCeti.W1p volume Omega₂ 2) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict Omega₂]
        (Omega₁ : Set (EuclideanSpace ℝ (Fin 2))).indicator
          (TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega₁ 2)) := by
    change TauCeti.W1p.gradient (TauCeti.W1p0.extendByZeroL hsub (v i) :
      TauCeti.W1p volume Omega₂ 2) =ᵐ[volume.restrict Omega₂] _
    rw [TauCeti.W1p0.gradient_extendByZeroL]
    exact TauCeti.coeFn_extendByZeroLpₗᵢ _ _ _ _
  have hpd₂ (j : Fin 2) (i : Fin 3) :=
    TauCeti.PDE.w1pPartialDerivL_apply_ae j
      (extendByZeroVec3 hsub v i : TauCeti.W1p volume Omega₂ 2)
  have hpd₁ (j : Fin 2) (i : Fin 3) :
      ∀ᵐ x ∂(volume.restrict Omega₂), x ∈ (Omega₁ : Set (EuclideanSpace ℝ (Fin 2))) →
        TauCeti.PDE.w1pPartialDerivL j (v i : TauCeti.W1p volume Omega₁ 2) x =
          ⟪TauCeti.W1p.gradient (v i : TauCeti.W1p volume Omega₁ 2) x,
            EuclideanSpace.single j 1⟫_ℝ :=
    ae_restrict_of_ae ((ae_restrict_iff' hO₁).1
      (TauCeti.PDE.w1pPartialDerivL_apply_ae j (v i : TauCeti.W1p volume Omega₁ 2)))
  let f₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪sobolevValVec v x, vec3Cross (sobolevPartialXVec v x) (sobolevPartialYVec v x)⟫_ℝ
  let f₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦
    ⟪sobolevValVec (extendByZeroVec3 hsub v) x,
      vec3Cross (sobolevPartialXVec (extendByZeroVec3 hsub v) x)
        (sobolevPartialYVec (extendByZeroVec3 hsub v) x)⟫_ℝ
  have hind : f₂ =ᵐ[volume.restrict Omega₂]
      (Omega₁ : Set (EuclideanSpace ℝ (Fin 2))).indicator f₁ := by
    filter_upwards [ae_all_iff.2 hval, ae_all_iff.2 hgrad, ae_all_iff.2 (hpd₂ 0),
      ae_all_iff.2 (hpd₂ 1), ae_all_iff.2 (hpd₁ 0), ae_all_iff.2 (hpd₁ 1)]
      with x hvx hgx hp2x hp2y hp1x hp1y
    by_cases hx : x ∈ (Omega₁ : Set (EuclideanSpace ℝ (Fin 2)))
    · rw [Set.indicator_of_mem hx]
      dsimp only [f₁, f₂]
      have hvv : sobolevValVec (extendByZeroVec3 hsub v) x = sobolevValVec v x :=
        PiLp.ext fun i ↦ (hvx i).trans (Set.indicator_of_mem hx _)
      have hvpx : sobolevPartialXVec (extendByZeroVec3 hsub v) x = sobolevPartialXVec v x :=
        PiLp.ext fun i ↦ (hp2x i).trans ((congrArg (⟪·, EuclideanSpace.single 0 1⟫_ℝ)
          ((hgx i).trans (Set.indicator_of_mem hx _))).trans (hp1x i hx).symm)
      have hvpy : sobolevPartialYVec (extendByZeroVec3 hsub v) x = sobolevPartialYVec v x :=
        PiLp.ext fun i ↦ (hp2y i).trans ((congrArg (⟪·, EuclideanSpace.single 1 1⟫_ℝ)
          ((hgx i).trans (Set.indicator_of_mem hx _))).trans (hp1y i hx).symm)
      rw [hvv, hvpx, hvpy]
    · rw [Set.indicator_of_notMem hx]
      dsimp only [f₂]
      have hvv : sobolevValVec (extendByZeroVec3 hsub v) x = 0 :=
        PiLp.ext fun i ↦ (hvx i).trans (Set.indicator_of_notMem hx _)
      rw [hvv, inner_zero_left]
  rw [tripleVolumeIntegral_def, integral_congr_ae hind, setIntegral_indicator hO₁,
    Set.inter_eq_right.2 hsub, ← tripleVolumeIntegral_def]

private def scaledDisk (δ : ℝ) : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 δ, Metric.isOpen_ball⟩

private lemma scaledDisk_le_unitDisk2D {δ : ℝ} (hδ : δ ≤ 1) :
    scaledDisk δ ≤ unitDisk2D :=
  Metric.ball_subset_ball hδ

private lemma scaledDisk_isBounded (δ : ℝ) :
    Bornology.IsBounded (scaledDisk δ : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball

private def scaleCLM (c : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))

private lemma scaleCLM_apply (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    scaleCLM c x = c • x := rfl

private def scaledBubble (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  bubbleNeg (scaleCLM δ⁻¹ x)

private lemma contDiff_scaledBubble (δ : ℝ) : ContDiff ℝ 2 (scaledBubble δ) :=
  contDiff_bubbleNeg.comp (scaleCLM δ⁻¹).contDiff

private lemma scaledBubble_eq_zero_of_mem_frontier {δ : ℝ} (hδ : 0 < δ)
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (scaledDisk δ : Set (EuclideanSpace ℝ (Fin 2)))) :
    scaledBubble δ x = 0 := by
  change x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ) at hx
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) hδ.ne', Metric.mem_sphere,
    dist_zero_right] at hx
  have hy : scaleCLM δ⁻¹ x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere,
      dist_zero_right, scaleCLM_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 hδ), hx, inv_mul_cancel₀ hδ.ne']
  ext i
  fin_cases i <;> simp [scaledBubble, bubbleNeg, bumpDisk_eq_zero_of_mem_frontier hy]

private lemma partialX_scaledBubble (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialX (scaledBubble δ) x = δ⁻¹ • partialX bubbleNeg (scaleCLM δ⁻¹ x) := by
  have hd : DifferentiableAt ℝ bubbleNeg (scaleCLM δ⁻¹ x) :=
    (contDiff_bubbleNeg.differentiable (by decide)) (scaleCLM δ⁻¹ x)
  have hfd : fderiv ℝ (scaledBubble δ) x =
      (fderiv ℝ bubbleNeg (scaleCLM δ⁻¹ x)).comp (scaleCLM δ⁻¹) := by
    change fderiv ℝ (bubbleNeg ∘ scaleCLM δ⁻¹) x = _
    rw [fderiv_comp x hd (scaleCLM δ⁻¹).differentiableAt, (scaleCLM δ⁻¹).fderiv]
  rw [partialX_def, partialX_def]
  dsimp only
  rw [hfd, ContinuousLinearMap.comp_apply, scaleCLM_apply, scaleCLM_apply,
    ContinuousLinearMap.map_smul]

private lemma partialY_scaledBubble (δ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    partialY (scaledBubble δ) x = δ⁻¹ • partialY bubbleNeg (scaleCLM δ⁻¹ x) := by
  have hd : DifferentiableAt ℝ bubbleNeg (scaleCLM δ⁻¹ x) :=
    (contDiff_bubbleNeg.differentiable (by decide)) (scaleCLM δ⁻¹ x)
  have hfd : fderiv ℝ (scaledBubble δ) x =
      (fderiv ℝ bubbleNeg (scaleCLM δ⁻¹ x)).comp (scaleCLM δ⁻¹) := by
    change fderiv ℝ (bubbleNeg ∘ scaleCLM δ⁻¹) x = _
    rw [fderiv_comp x hd (scaleCLM δ⁻¹).differentiableAt, (scaleCLM δ⁻¹).fderiv]
  rw [partialY_def, partialY_def]
  dsimp only
  rw [hfd, ContinuousLinearMap.comp_apply, scaleCLM_apply, scaleCLM_apply,
    ContinuousLinearMap.map_smul]

private lemma norm_bubbleNeg_sq_le_one {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    ‖bubbleNeg y‖ ^ 2 ≤ 1 := by
  have hu0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg ‖y‖
  have hu1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [bubbleNeg, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, bumpDisk]
  have hid : (-(1 - (y 0 ^ 2 + y 1 ^ 2))) ^ 2 + (y 0 * (1 - (y 0 ^ 2 + y 1 ^ 2))) ^ 2 +
      (y 1 * (1 - (y 0 ^ 2 + y 1 ^ 2))) ^ 2 =
      1 - (y 0 ^ 2 + y 1 ^ 2) * (1 - (y 0 ^ 2 + y 1 ^ 2) ^ 2) -
        (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by ring
  rw [hid, ← norm_sq_eq_coord_sq]
  have h1 : 0 ≤ 1 - (‖y‖ ^ 2) ^ 2 := by nlinarith
  nlinarith [mul_nonneg hu0 h1, sq_nonneg (‖y‖ ^ 2)]

private lemma partial_sq_sum_bubbleNeg (y : EuclideanSpace ℝ (Fin 2)) :
    ‖partialX bubbleNeg y‖ ^ 2 + ‖partialY bubbleNeg y‖ ^ 2 =
      2 - 4 * ‖y‖ ^ 2 + 10 * ‖y‖ ^ 4 := by
  rw [partialX_bubbleNeg, partialY_bubbleNeg, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, bumpDisk]
  have hsq := norm_sq_eq_coord_sq y
  have h4 : ‖y‖ ^ 4 = (y 0 ^ 2 + y 1 ^ 2) ^ 2 := by rw [← hsq]; ring
  rw [hsq, h4]
  ring

private lemma partial_sq_sum_bubbleNeg_ge (y : EuclideanSpace ℝ (Fin 2)) :
    (8 / 5 : ℝ) ≤ ‖partialX bubbleNeg y‖ ^ 2 + ‖partialY bubbleNeg y‖ ^ 2 := by
  rw [partial_sq_sum_bubbleNeg]
  have h4 : ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
  rw [h4]
  nlinarith [sq_nonneg (5 * ‖y‖ ^ 2 - 1)]

private lemma partial_sq_sum_bubbleNeg_le {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) :
    ‖partialX bubbleNeg y‖ ^ 2 + ‖partialY bubbleNeg y‖ ^ 2 ≤ 8 := by
  have hu0 : 0 ≤ ‖y‖ ^ 2 := sq_nonneg ‖y‖
  have hu1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  rw [partial_sq_sum_bubbleNeg]
  have h4 : ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
  rw [h4]
  nlinarith [mul_nonneg (sub_nonneg.2 hu1) (show (0 : ℝ) ≤ 3 + 5 * ‖y‖ ^ 2 by positivity)]

private def concBubbleSob (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : H10Vec3 unitDisk2D :=
  extendByZeroVec3 (scaledDisk_le_unitDisk2D hδ1)
    (exists_lift_bounded (scaledDisk_isBounded δ) (contDiff_scaledBubble δ)
      (fun _ hx ↦ scaledBubble_eq_zero_of_mem_frontier hδ0 hx)).choose

private lemma concBubbleSob_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < l2NormSq (concBubbleSob δ hδ0 hδ1) ∧
    l2NormSq (concBubbleSob δ hδ0 hδ1) ≤ Real.pi * δ ^ 2 ∧
    (8 / 5 : ℝ) * Real.pi ≤ dirichletNormSq (concBubbleSob δ hδ0 hδ1) ∧
    dirichletNormSq (concBubbleSob δ hδ0 hδ1) ≤ 8 * Real.pi ∧
    (36864 / 390625 : ℝ) * Real.pi ≤ -tripleVolumeIntegral (concBubbleSob δ hδ0 hδ1) ∧
    -tripleVolumeIntegral (concBubbleSob δ hδ0 hδ1) ≤ (206161 / 390625 : ℝ) * Real.pi := by
  let v := (exists_lift_bounded (scaledDisk_isBounded δ) (contDiff_scaledBubble δ)
    (fun _ hx ↦ scaledBubble_eq_zero_of_mem_frontier hδ0 hx)).choose
  have hv_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (v i : TauCeti.W1p volume (scaledDisk δ) 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict (scaledDisk δ)]
        fun x ↦ scaledBubble δ x i :=
    (exists_lift_bounded (scaledDisk_isBounded δ) (contDiff_scaledBubble δ)
      (fun _ hx ↦ scaledBubble_eq_zero_of_mem_frontier hδ0 hx)).choose_spec
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ
  let Bh := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (3 * δ / 5)
  have hBh_sub : Bh ⊆ B := Metric.ball_subset_ball (by linarith)
  have hvol_B : (volume B).toReal = Real.pi * δ ^ 2 := volume_ball_two_toReal hδ0.le
  have hvol_Bh : (volume Bh).toReal = Real.pi * (3 * δ / 5) ^ 2 :=
    volume_ball_two_toReal (by positivity)
  have hnorm_scale {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ B) :
      ‖scaleCLM δ⁻¹ x‖ < 1 := by
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ0)]
    exact (inv_mul_lt_iff₀ hδ0).2 (by linarith)
  have hL_eq : l2NormSq (concBubbleSob δ hδ0 hδ1) =
      ∫ x in B, ‖scaledBubble δ x‖ ^ 2 := by
    dsimp only [concBubbleSob]
    rw [l2NormSq_extendByZeroVec3, l2NormSq_eq_setIntegral_of_ae_eq hv_ae]
    rfl
  have hD_eq : dirichletNormSq (concBubbleSob δ hδ0 hδ1) =
      ∫ x in B, (‖partialX (scaledBubble δ) x‖ ^ 2 + ‖partialY (scaledBubble δ) x‖ ^ 2) := by
    dsimp only [concBubbleSob]
    rw [dirichletNormSq_extendByZeroVec3,
      dirichletNormSq_eq_setIntegral_of_contDiffOn
        ((contDiff_scaledBubble δ).contDiffOn.of_le one_le_two) hv_ae]
    rfl
  have hV_eq : -tripleVolumeIntegral (concBubbleSob δ hδ0 hδ1) =
      ∫ x in B, (δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3) := by
    dsimp only [concBubbleSob]
    rw [tripleVolumeIntegral_extendByZeroVec3,
      tripleVolumeIntegral_eq_setIntegral_of_contDiffOn
        ((contDiff_scaledBubble δ).contDiffOn.of_le one_le_two) hv_ae]
    have hcongr : ∫ x in B,
        ⟪scaledBubble δ x,
          vec3Cross (partialX (scaledBubble δ) x) (partialY (scaledBubble δ) x)⟫_ℝ =
        -(∫ x in B, (δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3)) := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      rw [scaledBubble, partialX_scaledBubble, partialY_scaledBubble,
        vec3Cross_smul_left, vec3Cross_smul_right, inner_smul_right, inner_smul_right,
        triple_bubbleNeg]
      ring
    change -(∫ x in B, _) = _
    rw [hcongr, neg_neg]
  have hint_L : IntegrableOn (fun x ↦ ‖scaledBubble δ x‖ ^ 2) B :=
    ((((contDiff_scaledBubble δ).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (scaledDisk_isBounded δ).isCompact_closure).mono_set subset_closure)
  have hint_D : IntegrableOn
      (fun x ↦ ‖partialX (scaledBubble δ) x‖ ^ 2 + ‖partialY (scaledBubble δ) x‖ ^ 2) B := by
    have hcX : Continuous (partialX (scaledBubble δ)) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single 0 1)).continuous.comp
          ((contDiff_scaledBubble δ).continuous_fderiv two_ne_zero))
    have hcY : Continuous (partialY (scaledBubble δ)) :=
      ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace.single 1 1)).continuous.comp
          ((contDiff_scaledBubble δ).continuous_fderiv two_ne_zero))
    exact ((((hcX.norm.pow 2).add (hcY.norm.pow 2)).continuousOn.integrableOn_compact
      (scaledDisk_isBounded δ).isCompact_closure).mono_set subset_closure)
  have hint_V : IntegrableOn (fun x ↦ δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3) B := by
    have hc : Continuous (fun x ↦ δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3) :=
      continuous_const.mul ((contDiff_bumpDisk.continuous.comp (scaleCLM δ⁻¹).continuous).pow 3)
    exact ((hc.continuousOn.integrableOn_compact
      (scaledDisk_isBounded δ).isCompact_closure).mono_set subset_closure)
  have hL_pos : 0 < l2NormSq (concBubbleSob δ hδ0 hδ1) := by
    rw [hL_eq]
    have hle_Bh : ∫ _ in Bh, ((256 / 625 : ℝ)) ≤ ∫ x in Bh, ‖scaledBubble δ x‖ ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hint_L.mono_set hBh_sub) measurableSet_ball fun x hx ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hy : ‖scaleCLM δ⁻¹ x‖ ≤ 3 / 5 := by
        rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ0)]
        have : δ⁻¹ * ‖x‖ < δ⁻¹ * (3 * δ / 5) := mul_lt_mul_of_pos_left hx (inv_pos.2 hδ0)
        have hd2 : δ⁻¹ * (3 * δ / 5) = 3 / 5 := by field_simp [hδ0.ne']
        linarith
      have hsq : ‖scaleCLM δ⁻¹ x‖ ^ 2 ≤ 9 / 25 := by nlinarith [norm_nonneg (scaleCLM δ⁻¹ x)]
      rw [norm_sq_eq_coord_sq] at hsq
      have hb : (16 / 25 : ℝ) ≤ bumpDisk (scaleCLM δ⁻¹ x) := by dsimp only [bumpDisk]; linarith
      rw [scaledBubble, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [bubbleNeg, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (scaleCLM δ⁻¹ x 0 * bumpDisk (scaleCLM δ⁻¹ x)),
        sq_nonneg (scaleCLM δ⁻¹ x 1 * bumpDisk (scaleCLM δ⁻¹ x))]
    have hle_B : ∫ x in Bh, ‖scaledBubble δ x‖ ^ 2 ≤ ∫ x in B, ‖scaledBubble δ x‖ ^ 2 :=
      setIntegral_mono_set hint_L (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ hBh_sub hx)
    have hpos_Bh : 0 < ∫ _ in Bh, ((256 / 625 : ℝ)) := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol_Bh, smul_eq_mul]
      positivity
    linarith
  have hL_le : l2NormSq (concBubbleSob δ hδ0 hδ1) ≤ Real.pi * δ ^ 2 := by
    rw [hL_eq]
    have hle : ∫ x in B, ‖scaledBubble δ x‖ ^ 2 ≤ ∫ _ in B, (1 : ℝ) := by
      refine setIntegral_mono_on hint_L (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun x hx ↦ ?_
      exact norm_bubbleNeg_sq_le_one (hnorm_scale hx).le
    have hc : ∫ _ in B, (1 : ℝ) = Real.pi * δ ^ 2 := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol_B, smul_eq_mul,
        mul_one]
    linarith
  have hD_pt (x : EuclideanSpace ℝ (Fin 2)) :
      ‖partialX (scaledBubble δ) x‖ ^ 2 + ‖partialY (scaledBubble δ) x‖ ^ 2 =
        δ⁻¹ ^ 2 * (‖partialX bubbleNeg (scaleCLM δ⁻¹ x)‖ ^ 2 +
          ‖partialY bubbleNeg (scaleCLM δ⁻¹ x)‖ ^ 2) := by
    rw [partialX_scaledBubble, partialY_scaledBubble, norm_smul, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ0)]
    ring
  have hD_ge : (8 / 5 : ℝ) * Real.pi ≤ dirichletNormSq (concBubbleSob δ hδ0 hδ1) := by
    rw [hD_eq]
    have hle : ∫ _ in B, ((8 / 5 : ℝ) * δ⁻¹ ^ 2) ≤
        ∫ x in B, (‖partialX (scaledBubble δ) x‖ ^ 2 + ‖partialY (scaledBubble δ) x‖ ^ 2) := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_D
        measurableSet_ball fun x _ ↦ ?_
      rw [hD_pt x]
      have hge := partial_sq_sum_bubbleNeg_ge (scaleCLM δ⁻¹ x)
      nlinarith [sq_nonneg δ⁻¹]
    have hc : ∫ _ in B, ((8 / 5 : ℝ) * δ⁻¹ ^ 2) = (8 / 5 : ℝ) * Real.pi := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol_B, smul_eq_mul]
      field_simp [hδ0.ne']
    linarith
  have hD_le : dirichletNormSq (concBubbleSob δ hδ0 hδ1) ≤ 8 * Real.pi := by
    rw [hD_eq]
    have hle : ∫ x in B,
        (‖partialX (scaledBubble δ) x‖ ^ 2 + ‖partialY (scaledBubble δ) x‖ ^ 2) ≤
        ∫ _ in B, (8 * δ⁻¹ ^ 2) := by
      refine setIntegral_mono_on hint_D (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball fun x hx ↦ ?_
      rw [hD_pt x]
      have hup := partial_sq_sum_bubbleNeg_le (hnorm_scale hx).le
      nlinarith [sq_nonneg δ⁻¹]
    have hc : ∫ _ in B, (8 * δ⁻¹ ^ 2) = 8 * Real.pi := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol_B, smul_eq_mul]
      field_simp [hδ0.ne']
    linarith
  have hV_ge : (36864 / 390625 : ℝ) * Real.pi ≤
      -tripleVolumeIntegral (concBubbleSob δ hδ0 hδ1) := by
    rw [hV_eq]
    have hle_Bh : ∫ _ in Bh, ((4096 / 15625 : ℝ) * δ⁻¹ ^ 2) ≤
        ∫ x in Bh, (δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3) := by
      refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne)
        (hint_V.mono_set hBh_sub) measurableSet_ball fun x hx ↦ ?_
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hy : ‖scaleCLM δ⁻¹ x‖ ≤ 3 / 5 := by
        rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ0)]
        have : δ⁻¹ * ‖x‖ < δ⁻¹ * (3 * δ / 5) := mul_lt_mul_of_pos_left hx (inv_pos.2 hδ0)
        have hd2 : δ⁻¹ * (3 * δ / 5) = 3 / 5 := by field_simp [hδ0.ne']
        linarith
      have hsq : ‖scaleCLM δ⁻¹ x‖ ^ 2 ≤ 9 / 25 := by nlinarith [norm_nonneg (scaleCLM δ⁻¹ x)]
      rw [norm_sq_eq_coord_sq] at hsq
      have hb : (16 / 25 : ℝ) ≤ bumpDisk (scaleCLM δ⁻¹ x) := by dsimp only [bumpDisk]; linarith
      have hb3 : (4096 / 15625 : ℝ) ≤ (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3 := by
        calc (4096 / 15625 : ℝ) = (16 / 25 : ℝ) ^ 3 := by norm_num
          _ ≤ (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3 := pow_le_pow_left₀ (by norm_num) hb 3
      nlinarith [sq_nonneg δ⁻¹]
    have hle_B : ∫ x in Bh, (δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3) ≤
        ∫ x in B, (δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3) := by
      refine setIntegral_mono_set hint_V
        (ae_restrict_of_forall_mem measurableSet_ball fun x hx ↦ ?_)
        (Filter.Eventually.of_forall fun _ hx ↦ hBh_sub hx)
      have hy : scaleCLM δ⁻¹ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hnorm_scale hx
      exact mul_nonneg (sq_nonneg _) (pow_nonneg (bumpDisk_pos_of_mem_ball hy).le 3)
    have hc : ∫ _ in Bh, ((4096 / 15625 : ℝ) * δ⁻¹ ^ 2) = (36864 / 390625 : ℝ) * Real.pi := by
      simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol_Bh, smul_eq_mul]
      field_simp [hδ0.ne']
      ring
    linarith
  have hV_le : -tripleVolumeIntegral (concBubbleSob δ hδ0 hδ1) ≤
      (206161 / 390625 : ℝ) * Real.pi := by
    rw [hV_eq]
    let g1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ (4096 / 15625 : ℝ) * δ⁻¹ ^ 2
    let g2 : EuclideanSpace ℝ (Fin 2) → ℝ := Bh.indicator (fun _ ↦ (11529 / 15625 : ℝ) * δ⁻¹ ^ 2)
    have hg1_int : IntegrableOn g1 B := integrableOn_const measure_ball_lt_top.ne
    have hg2_int : IntegrableOn g2 B :=
      (integrableOn_const measure_ball_lt_top.ne).indicator measurableSet_ball
    have hle : ∫ x in B, (δ⁻¹ ^ 2 * (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3) ≤
        ∫ x in B, (g1 x + g2 x) := by
      refine setIntegral_mono_on hint_V (hg1_int.add hg2_int) measurableSet_ball fun x hx ↦ ?_
      have hy_ball : scaleCLM δ⁻¹ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hnorm_scale hx
      have hb_nn : 0 ≤ bumpDisk (scaleCLM δ⁻¹ x) := (bumpDisk_pos_of_mem_ball hy_ball).le
      by_cases hxh : x ∈ Bh
      · have hg_val : g1 x + g2 x = δ⁻¹ ^ 2 := by
          dsimp only [g1, g2]
          rw [Set.indicator_of_mem hxh]
          ring
        rw [hg_val]
        have hb_le1 : bumpDisk (scaleCLM δ⁻¹ x) ≤ 1 := by
          dsimp only [bumpDisk]
          nlinarith [sq_nonneg (scaleCLM δ⁻¹ x 0), sq_nonneg (scaleCLM δ⁻¹ x 1)]
        have hb3 : (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3 ≤ 1 := by
          calc (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ hb_nn hb_le1 3
            _ = 1 := one_pow 3
        nlinarith [sq_nonneg δ⁻¹]
      · have hg_val : g1 x + g2 x = (4096 / 15625 : ℝ) * δ⁻¹ ^ 2 := by
          dsimp only [g1, g2]
          rw [Set.indicator_of_notMem hxh, add_zero]
        rw [hg_val]
        have hnorm_ge : 3 * δ / 5 ≤ ‖x‖ := by
          rw [Metric.mem_ball, dist_zero_right, not_lt] at hxh
          exact hxh
        have hy_ge : (3 / 5 : ℝ) ≤ ‖scaleCLM δ⁻¹ x‖ := by
          rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hδ0)]
          have : δ⁻¹ * (3 * δ / 5) ≤ δ⁻¹ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hnorm_ge (inv_pos.2 hδ0).le
          have hd2 : δ⁻¹ * (3 * δ / 5) = 3 / 5 := by field_simp [hδ0.ne']
          linarith
        have hsq_ge : (9 / 25 : ℝ) ≤ ‖scaleCLM δ⁻¹ x‖ ^ 2 := by nlinarith
        rw [norm_sq_eq_coord_sq] at hsq_ge
        have hb_le : bumpDisk (scaleCLM δ⁻¹ x) ≤ 16 / 25 := by dsimp only [bumpDisk]; linarith
        have hb3 : (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3 ≤ 4096 / 15625 := by
          calc (bumpDisk (scaleCLM δ⁻¹ x)) ^ 3 ≤ (16 / 25 : ℝ) ^ 3 :=
                pow_le_pow_left₀ hb_nn hb_le 3
            _ = 4096 / 15625 := by norm_num
        nlinarith [sq_nonneg δ⁻¹]
    have hint_sum : ∫ x in B, (g1 x + g2 x) = (206161 / 390625 : ℝ) * Real.pi := by
      rw [integral_add hg1_int hg2_int]
      have hi1 : ∫ x in B, g1 x = (4096 / 15625 : ℝ) * Real.pi := by
        dsimp only [g1]
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol_B, smul_eq_mul]
        field_simp [hδ0.ne']
      have hi2 : ∫ x in B, g2 x = (103761 / 390625 : ℝ) * Real.pi := by
        dsimp only [g2]
        rw [setIntegral_indicator measurableSet_ball, Set.inter_eq_right.2 hBh_sub]
        simp only [integral_const, Measure.real, Measure.restrict_apply_univ, hvol_Bh, smul_eq_mul]
        field_simp [hδ0.ne']
        ring
      rw [hi1, hi2]
      ring
    linarith
  exact ⟨hL_pos, hL_le, hD_ge, hD_le, hV_ge, hV_le⟩

/-- **Remark 2.1 (concentrated bubble separation on the unit disk)**: on `Ω = B₁(0) ⊆ ℝ²` with
`H₀ = 1`, there exists `u₀ ∈ H¹₀(B₁(0); ℝ³) \ {0}` simultaneously satisfying
`0 < E(u₀) < 4π / (3 H₀²)` and `|∫_Ω u₀ · (u₀_x ∧ u₀_y)| > 4π / |H₀|³`, while violating
`E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`). -/
theorem remark_2_1_unitDisk_joint_separation :
    ∃ u₀ : H10Vec3 unitDisk2D,
      u₀ ≠ 0 ∧
      0 < potentialEnergy 1 u₀ ∧
      potentialEnergy 1 u₀ < 4 * Real.pi / (3 * (1 : ℝ) ^ 2) ∧
      4 * Real.pi / |(1 : ℝ)| ^ 3 < |tripleVolumeIntegral u₀| ∧
      ¬ (potentialEnergy 1 u₀ < (firstDirichletEigenvalue2D unitDisk2D / 6) * l2NormSq u₀) := by
  let lam1 := firstDirichletEigenvalue2D unitDisk2D
  have hlam1 : 0 < lam1 := firstDirichletEigenvalue2D_pos unitDisk2D_isBounded unitDisk2D_nonempty
  let δ : ℝ := min 1 (Real.sqrt (1 / (5000 * lam1)))
  have hδ0 : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.2 (by positivity))
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_le_sqrt : δ ≤ Real.sqrt (1 / (5000 * lam1)) := min_le_right _ _
  have hδ_sq : δ ^ 2 ≤ 1 / (5000 * lam1) := by
    calc δ ^ 2 ≤ (Real.sqrt (1 / (5000 * lam1))) ^ 2 := pow_le_pow_left₀ hδ0.le hδ_le_sqrt 2
      _ = 1 / (5000 * lam1) := Real.sq_sqrt (by positivity)
  let w := concBubbleSob δ hδ0 hδ1
  obtain ⟨hL_pos, hL_le, hD_ge, hD_le, hV_ge, hV_le⟩ := concBubbleSob_bounds hδ0 hδ1
  let D := dirichletNormSq w
  let V := -tripleVolumeIntegral w
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD_pos : 0 < D := by dsimp only [D, w]; linarith
  have hV_pos : 0 < V := by dsimp only [V, w]; linarith
  let η₀ : ℝ := (1 / 5000 : ℝ) * Real.pi
  have hη_pos : 0 < η₀ := by positivity
  have hη_le_D : η₀ ≤ (1 / 18 : ℝ) * D := by dsimp only [η₀, D, w]; linarith
  let s : ℝ := ((1 / 2 : ℝ) * D - η₀) / ((2 / 3 : ℝ) * V)
  have hs_lo : (2 / 3 : ℝ) * (D / V) ≤ s := by
    dsimp only [s]
    have hnum : (4 / 9 : ℝ) * D ≤ (1 / 2 : ℝ) * D - η₀ := by linarith
    have hden : 0 < (2 / 3 : ℝ) * V := by positivity
    calc (2 / 3 : ℝ) * (D / V) = ((4 / 9 : ℝ) * D) / ((2 / 3 : ℝ) * V) := by
          field_simp [hV_pos.ne']; ring
      _ ≤ ((1 / 2 : ℝ) * D - η₀) / ((2 / 3 : ℝ) * V) :=
          div_le_div_of_nonneg_right hnum hden.le
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs_lo
  have hs_hi : s ≤ 390625 / 6144 := by
    have h1 : s ≤ ((1 / 2 : ℝ) * D) / ((2 / 3 : ℝ) * V) := by
      dsimp only [s]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : ((1 / 2 : ℝ) * D) / ((2 / 3 : ℝ) * V) ≤ 390625 / 6144 := by
      rw [div_le_iff₀ (by positivity)]
      dsimp only [D, V, w]
      linarith
    exact h1.trans h2
  let u₀ : H10Vec3 unitDisk2D := s • w
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hl : l2NormSq u₀ = 0 := by rw [h0, l2NormSq_zero]
    rw [l2NormSq_smul] at hl
    have : 0 < s ^ 2 * l2NormSq w := mul_pos (sq_pos_of_pos hs_pos) hL_pos
    linarith
  have hE_eq : potentialEnergy 1 u₀ = s ^ 2 * η₀ := by
    rw [potentialEnergy_def, dirichletNormSq_smul, tripleVolumeIntegral_smul]
    have hV_w : tripleVolumeIntegral w = -V := by dsimp only [V]; ring
    rw [hV_w]
    have hsV : (2 / 3 : ℝ) * V * s = (1 / 2 : ℝ) * D - η₀ := by
      dsimp only [s]
      field_simp [hV_pos.ne']
    dsimp only [D] at hsV
    calc (1 / 2 : ℝ) * (s ^ 2 * dirichletNormSq w) + 2 * 1 / 3 * (s ^ 3 * -V)
        = s ^ 2 * ((1 / 2 : ℝ) * dirichletNormSq w - (2 / 3 : ℝ) * V * s) := by ring
      _ = s ^ 2 * η₀ := by rw [hsV]; ring
  have hE_pos : 0 < potentialEnergy 1 u₀ := by
    rw [hE_eq]
    exact mul_pos (sq_pos_of_pos hs_pos) hη_pos
  have hE_lt : potentialEnergy 1 u₀ < 4 * Real.pi / (3 * (1 : ℝ) ^ 2) := by
    rw [hE_eq]
    have hs2 : s ^ 2 ≤ (390625 / 6144 : ℝ) ^ 2 := pow_le_pow_left₀ hs_pos.le hs_hi 2
    have hmul : s ^ 2 * η₀ ≤ (390625 / 6144 : ℝ) ^ 2 * ((1 / 5000 : ℝ) * Real.pi) :=
      mul_le_mul_of_nonneg_right hs2 hη_pos.le
    linarith
  have hvol_gt : 4 * Real.pi / |(1 : ℝ)| ^ 3 < |tripleVolumeIntegral u₀| := by
    have hsV_cube : (8 / 27 : ℝ) * (D ^ 3 / V ^ 2) ≤ s ^ 3 * V := by
      have hc : ((2 / 3 : ℝ) * (D / V)) ^ 3 ≤ s ^ 3 :=
        pow_le_pow_left₀ (by positivity) hs_lo 3
      have hmul := mul_le_mul_of_nonneg_right hc hV_pos.le
      have hid : ((2 / 3 : ℝ) * (D / V)) ^ 3 * V = (8 / 27 : ℝ) * (D ^ 3 / V ^ 2) := by
        field_simp [hV_pos.ne']
        ring
      linarith
    have hD3 : ((8 / 5 : ℝ) * Real.pi) ^ 3 ≤ D ^ 3 :=
      pow_le_pow_left₀ (by positivity) hD_ge 3
    have hV2 : V ^ 2 ≤ ((206161 / 390625 : ℝ) * Real.pi) ^ 2 :=
      pow_le_pow_left₀ hV_pos.le hV_le 2
    have hquot : (((8 / 5 : ℝ) * Real.pi) ^ 3) / (((206161 / 390625 : ℝ) * Real.pi) ^ 2) ≤
        D ^ 3 / V ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hV_pos)]
      have h1 : (((8 / 5 : ℝ) * Real.pi) ^ 3) * V ^ 2 ≤
          (((8 / 5 : ℝ) * Real.pi) ^ 3) * (((206161 / 390625 : ℝ) * Real.pi) ^ 2) :=
        mul_le_mul_of_nonneg_left hV2 (by positivity)
      have h2 : (((8 / 5 : ℝ) * Real.pi) ^ 3) * (((206161 / 390625 : ℝ) * Real.pi) ^ 2) ≤
          D ^ 3 * (((206161 / 390625 : ℝ) * Real.pi) ^ 2) :=
        mul_le_mul_of_nonneg_right hD3 (by positivity)
      linarith
    have hval_lo :
        (5000000000000 / 1147563663867 : ℝ) * Real.pi ≤ (8 / 27 : ℝ) * (D ^ 3 / V ^ 2) := by
      have hid : (8 / 27 : ℝ) *
          ((((8 / 5 : ℝ) * Real.pi) ^ 3) / (((206161 / 390625 : ℝ) * Real.pi) ^ 2)) =
          (5000000000000 / 1147563663867 : ℝ) * Real.pi := by
        field_simp [hpi.ne']
        ring
      nlinarith
    have hV_u₀ : tripleVolumeIntegral u₀ = -(s ^ 3 * V) := by
      rw [tripleVolumeIntegral_smul]
      dsimp only [V]
      ring
    rw [hV_u₀, abs_neg, abs_of_pos (mul_pos (pow_pos hs_pos 3) hV_pos)]
    simp only [abs_one, one_pow, div_one]
    linarith
  have hnot_init :
      ¬ (potentialEnergy 1 u₀ < (firstDirichletEigenvalue2D unitDisk2D / 6) * l2NormSq u₀) := by
    rw [hE_eq, l2NormSq_smul, not_lt]
    have hL_bound : (lam1 / 6) * l2NormSq w ≤ η₀ := by
      have h1 : (lam1 / 6) * l2NormSq w ≤ (lam1 / 6) * (Real.pi * δ ^ 2) :=
        mul_le_mul_of_nonneg_left hL_le (by positivity)
      have h2 : (lam1 / 6) * (Real.pi * δ ^ 2) ≤
          (lam1 / 6) * (Real.pi * (1 / (5000 * lam1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_sq hpi.le) (by positivity)
      have h3 : (lam1 / 6) * (Real.pi * (1 / (5000 * lam1))) = (1 / 30000 : ℝ) * Real.pi := by
        field_simp [hlam1.ne']
        ring
      dsimp only [η₀]
      linarith
    have hmul : s ^ 2 * ((lam1 / 6) * l2NormSq w) ≤ s ^ 2 * η₀ :=
      mul_le_mul_of_nonneg_left hL_bound (sq_nonneg s)
    dsimp only [lam1] at hmul
    linarith
  exact ⟨u₀, hu₀_ne, hE_pos, hE_lt, hvol_gt, hnot_init⟩

/-- **Remark 2.1 (joint criterion of Huang–Tan–Wang vs `\eqref{initial}`)**: there exist `Ω`,
`H₀ ≠ 0`, and `u₀ ∈ H¹₀(Ω; ℝ³) \ {0}` satisfying the full blow-up condition of Huang–Tan–Wang
(2011) — `E(u₀) < 4π / (3 H₀²)` and `|∫_Ω u₀ · (u₀_x ∧ u₀_y)| > 4π / |H₀|³` when `E(u₀) ≥ 0` —
yet failing `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`). -/
theorem remark_2_1_huang_not_implies_initial :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (_hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (_hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (H₀ : ℝ) (u₀ : H10Vec3 Omega),
      H₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      (potentialEnergy H₀ u₀ < 4 * Real.pi / (3 * H₀ ^ 2) ∧
        (0 ≤ potentialEnergy H₀ u₀ → 4 * Real.pi / |H₀| ^ 3 < |tripleVolumeIntegral u₀|)) ∧
      ¬ (potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) := by
  obtain ⟨u₀, hu₀_ne, _, hE_lt, hvol_gt, hnot_init⟩ := remark_2_1_unitDisk_joint_separation
  exact ⟨unitDisk2D, unitDisk2D_isBounded, unitDisk2D_nonempty, 1, u₀, one_ne_zero, hu₀_ne,
    ⟨hE_lt, fun _ ↦ hvol_gt⟩, hnot_init⟩

/-- **Remark 2.1 (subcritical energy part)**: there exist `Ω`, `H₀ ≠ 0`, and `u₀ ∈ H¹₀(Ω; ℝ³)`
satisfying the subcritical energy condition `E(u₀) < 4π / (3 H₀²)` of Huang–Tan–Wang (2011), yet
failing `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`). -/
theorem remark_2_1_huang_energy_not_implies_initial :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (_hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (_hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (H₀ : ℝ) (u₀ : H10Vec3 Omega),
      H₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      potentialEnergy H₀ u₀ < 4 * Real.pi / (3 * H₀ ^ 2) ∧
      ¬ (potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) := by
  obtain ⟨u₀, hu₀_ne, _, hE_lt, _, hnot_init⟩ := remark_2_1_unitDisk_joint_separation
  exact ⟨unitDisk2D, unitDisk2D_isBounded, unitDisk2D_nonempty, 1, u₀, one_ne_zero, hu₀_ne,
    hE_lt, hnot_init⟩

/-- **Remark 2.1 (supercritical volume part)**: there exist `Ω`, `H₀ ≠ 0`, and `u₀ ∈ H¹₀(Ω; ℝ³)`
satisfying the supercritical volume condition `|∫_Ω u₀ · (u₀_x ∧ u₀_y)| > 4π / |H₀|³` of
Huang–Tan–Wang (2011), yet failing `E(u₀) < (λ₁ / 6) ‖u₀‖₂²` (`\eqref{initial}`). -/
theorem remark_2_1_huang_volume_not_implies_initial :
    ∃ (Omega : Opens (EuclideanSpace ℝ (Fin 2)))
      (_hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
      (_hOmega_ne : (Omega : Set (EuclideanSpace ℝ (Fin 2))).Nonempty)
      (H₀ : ℝ) (u₀ : H10Vec3 Omega),
      H₀ ≠ 0 ∧ u₀ ≠ 0 ∧
      4 * Real.pi / |H₀| ^ 3 < |tripleVolumeIntegral u₀| ∧
      ¬ (potentialEnergy H₀ u₀ < (firstDirichletEigenvalue2D Omega / 6) * l2NormSq u₀) := by
  obtain ⟨u₀, hu₀_ne, _, _, hvol_gt, hnot_init⟩ := remark_2_1_unitDisk_joint_separation
  exact ⟨unitDisk2D, unitDisk2D_isBounded, unitDisk2D_nonempty, 1, u₀, one_ne_zero, hu₀_ne,
    hvol_gt, hnot_init⟩

end Papers.arxiv_2104_01513
