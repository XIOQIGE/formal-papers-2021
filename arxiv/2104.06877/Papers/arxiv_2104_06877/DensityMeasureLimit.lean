/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhi Li, Hongyu Liu, Lan Tang, Jiangwen
   Wang, "Boundary homogenization of a class of obstacle problems", arXiv:2104.06877v1,
   https://arxiv.org/abs/2104.06877. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
public import Papers.arxiv_2104_06877.SphericalCapGrid

import PaperLib.Analysis.PDE.BoundedSobolev
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Dual Measure Convergence and Compatible Nonnegative Perforation Cutoff Sequence

Constructs on the 3D spherical shell `annulusDomain3` ($D = B_2(0) \setminus \overline{B_1(0)}
\subseteq \mathbb{R}^3$) with separated boundary partition $\Gamma = S_2(0)$, $\Sigma = S_1(0)$
and elliptic field $\gamma \equiv I$:

1. **Dual convergence $\mu_m\, dx \to \mu\, dS_x$ in $(W^{1,2}(D))^*$ and $H^{-1}(D)$**:
   With series coefficients `denseCtilde` ($\tilde{C}_1 = -1$, $\tilde{C}_i = 0$ for $i \ge 2$)
   and radii $r_{m,k} = \epsilon_m^2$ on the spherical-cap grid `gridCenter3 m k`, the functionals
   `denseDualSeq m` induced by `denseMuEps m` converge strongly in `(W^{1,2}(D))^*` to the
   positive surface measure functional `limitSurfaceDual` with density `limitDensity` on
   $S_1(0)$, and converge strongly to `0` in `H^{-1}(D)`.
2. **Compatible nonnegative obstacle sequence $u_m \in K_m \cap K^{\mathrm{int}}_m$,
   $u_m \rightharpoonup 0$**:
   Smooth separated radial cutoffs `denseCutoffFun m` around the perforation balls yield Sobolev
   functions `denseCutoffW1p m` that lie in $[0, 1]$ a.e. on $D$ (hence `W1p.negPart` vanishes),
   satisfy both `interiorObstacleAdmissibleSet` ($K^{\mathrm{int}}_m$) and `obstacleAdmissibleSet`
   ($K_m$) for $\psi \equiv 0$, $\varphi \equiv 1$, remain uniformly bounded in $W^{1,2}(D)$, and
   converge weakly to $0$ in $W^{1,2}(D)$.

## Main declarations

* `Papers.arxiv_2104_06877.densePerforationR`
* `Papers.arxiv_2104_06877.denseCtilde`
* `Papers.arxiv_2104_06877.denseMuEps`
* `Papers.arxiv_2104_06877.denseDualSeq`
* `Papers.arxiv_2104_06877.limitSurfaceDual`
* `Papers.arxiv_2104_06877.denseDualSeq_sub_limitSurfaceDual_norm_tendsto`
* `Papers.arxiv_2104_06877.denseDualSeq_hminus1_tendsto`
* `Papers.arxiv_2104_06877.denseDualSeq_comp_w1p0_norm_tendsto`
* `Papers.arxiv_2104_06877.denseCutoffFun`
* `Papers.arxiv_2104_06877.denseCutoffW1p`
* `Papers.arxiv_2104_06877.denseCutoffW1p_mem_interiorObstacle`
* `Papers.arxiv_2104_06877.denseCutoffW1p_mem_obstacle`
* `Papers.arxiv_2104_06877.tendsto_toWeakSpace_denseCutoffW1p`
* `Papers.arxiv_2104_06877.compatibleDensePerforationLimit`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2104_06877

open EllipticPDE TauCeti TauCeti.PDE

/-! ### 1. Dual Measure Convergence in `(W^{1,2}(D))^*` and `H^{-1}(D)` -/

section DualConvergence

/-- Perforation ball radius `r_{m,k} = perforatedRadius 3 (gridEps m) 1 = (gridEps m)^2`. -/
def densePerforationR (m : ℕ) (_ : Fin (gridN m) × Fin (gridN m)) : ℝ :=
  perforatedRadius 3 (gridEps m) 1

/-- Definitional unfolding of `densePerforationR`. -/
theorem densePerforationR_def (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    densePerforationR m k = perforatedRadius 3 (gridEps m) 1 := by
  dsimp only [densePerforationR]

/-- Closed-form value `densePerforationR m k = (gridEps m) ^ 2`. -/
@[simp] theorem densePerforationR_eq (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    densePerforationR m k = (gridEps m) ^ 2 := by
  rw [densePerforationR_def, perforatedRadius_def, one_mul]
  have hexp : (((3 : ℕ) : ℝ) - 1) / (((3 : ℕ) : ℝ) - 2) = 2 := by norm_num
  rw [hexp, Real.rpow_two]

/-- Positivity of `densePerforationR m k`. -/
theorem densePerforationR_pos (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    0 < densePerforationR m k := by
  rw [densePerforationR_eq]
  exact sq_pos_of_pos (gridEps_pos m)

/-- Series coefficient sequence with first term `-1` and remaining terms `0`. -/
def denseCtilde (i : ℕ) : ℝ := if i = 0 then -1 else 0

/-- Definitional unfolding of `denseCtilde`. -/
theorem denseCtilde_def (i : ℕ) : denseCtilde i = if i = 0 then -1 else 0 := by
  dsimp only [denseCtilde]

/-- Microscopic perforation density `μ_m` on the spherical-cap grid for `γ ≡ I`. -/
def denseMuEps (m : ℕ) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  perforationDensity (gridEps m) (gridCenter3 m) (fun _ ↦ 1)
    (fun _ ↦ ∑' i : ℕ, denseCtilde i * (gridEps m) ^ i) (divMatrixField (fun _ ↦ 1))

/-- Definitional unfolding of `denseMuEps`. -/
theorem denseMuEps_def (m : ℕ) :
    denseMuEps m =
      perforationDensity (gridEps m) (gridCenter3 m) (fun _ ↦ 1)
        (fun _ ↦ ∑' i : ℕ, denseCtilde i * (gridEps m) ^ i) (divMatrixField (fun _ ↦ 1)) := by
  dsimp only [denseMuEps]

private def cFac (m : ℕ) : ℝ := 3 / (gridEps m * (1 - gridEps m))

private lemma cFac_pos (m : ℕ) : 0 < cFac m :=
  div_pos (by norm_num) (mul_pos (gridEps_pos m) (by linarith [gridEps_le m]))

private lemma cFac_le (m : ℕ) : cFac m ≤ 6 / gridEps m := by
  have h0 := gridEps_pos m
  have hlow : (1 / 2 : ℝ) * gridEps m ≤ gridEps m * (1 - gridEps m) := by
    rw [mul_comm (1 / 2 : ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [gridEps_le m]) h0.le
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow).trans_eq (by ring)

/-- Explicit formula for `denseMuEps` as a sum of scaled ball indicators. -/
theorem denseMuEps_eq (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    denseMuEps m x =
      ∑ k : Fin (gridN m) × Fin (gridN m),
        (3 / (gridEps m * (1 - gridEps m))) *
          (ball (gridCenter3 m k) (gridEps m)).indicator (fun _ ↦ (1 : ℝ)) x := by
  have hc : (∑' i : ℕ, denseCtilde i * (gridEps m) ^ i) = -1 :=
    (tsum_eq_single 0 fun i hi ↦ by simp [denseCtilde_def, hi]).trans (by simp [denseCtilde_def])
  have hε0 : gridEps m ≠ 0 := (gridEps_pos m).ne'
  have hε1 : gridEps m - 1 ≠ 0 := by linarith [gridEps_le m]
  have h1ε : 1 - gridEps m ≠ 0 := by linarith [gridEps_le m]
  have halg : (-1 : ℝ) * 1 / (gridEps m * 1 - 1) * 3 * (1 / gridEps m) =
      3 / (gridEps m * (1 - gridEps m)) := by field_simp [hε0, hε1, h1ε]; ring
  rw [denseMuEps_def, perforationDensity_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hc, divMatrixField_id3, one_pow, halg]

private lemma isFiniteMeasure_annulus3 :
    IsFiniteMeasure (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact annulusDomain3_measure_lt_top⟩

private lemma denseMuEps_memLp (m : ℕ) :
    MemLp (denseMuEps m) 2
      (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) := by
  let _ : IsFiniteMeasure (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_annulus3
  have hfun : denseMuEps m = fun x ↦ ∑ k : gridIndex m,
      cFac m * (ball (gridCenter3 m k) (gridEps m)).indicator (fun _ ↦ (1 : ℝ)) x :=
    funext (denseMuEps_eq m)
  rw [hfun]
  refine memLp_finsetSum Finset.univ fun k _ ↦ MemLp.of_bound
    (measurable_const.mul
      (measurable_const.indicator isOpen_ball.measurableSet)).aestronglyMeasurable
    (cFac m) (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (cFac_pos m)]
  by_cases hx : x ∈ ball (gridCenter3 m k) (gridEps m)
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, (cFac_pos m).le]

private def denseMuLp (m : ℕ) :
    Lp ℝ 2 (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
  (denseMuEps_memLp m).toLp (denseMuEps m)

/-- Continuous dual functional on `W^{1,2}(annulusDomain3)` induced by `denseMuEps m`. -/
def denseDualSeq (m : ℕ) : StrongDual ℝ (W1p volume annulusDomain3 2) :=
  (InnerProductSpace.toDual ℝ
      (Lp ℝ 2 (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))))
      (denseMuLp m)).comp
    (W1p.valueL (mu := volume) (Omega := annulusDomain3) (p := 2))

/-- Integral evaluation formula for `denseDualSeq m`. -/
theorem denseDualSeq_apply (m : ℕ) (u : W1p volume annulusDomain3 2) :
    denseDualSeq m u =
      ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
        denseMuEps m x * W1p.value u x := by
  dsimp only [denseDualSeq, denseMuLp, ContinuousLinearMap.comp_apply]
  rw [InnerProductSpace.toDual_apply_apply, W1p.valueL_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(denseMuEps_memLp m).coeFn_toLp] with x hx
  change (W1p.value u x) * ((denseMuEps_memLp m).toLp (denseMuEps m) x) =
    denseMuEps m x * W1p.value u x
  rw [hx, mul_comm]

private lemma limitDensity_memLp :
    MemLp limitDensity 2
      (euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) := by
  let _ : IsFiniteMeasure
      (euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
    isFiniteMeasure_euclideanSurfaceMeasure_of_isBoundedLipschitzDomain annulusDomain3_lipschitz
  refine MemLp.of_bound measurable_limitDensity.aestronglyMeasurable (2 * Real.pi / 9)
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (limitDensity_bounds x).1]
  exact (limitDensity_bounds x).2

private def limitSurfaceLp :
    Lp ℝ 2 (euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :=
  limitDensity_memLp.toLp limitDensity

/-- Continuous dual functional on `W^{1,2}(annulusDomain3)` given by pairing the frontier trace
with `limitDensity` on the inner unit sphere `S_1(0)`. -/
def limitSurfaceDual : StrongDual ℝ (W1p volume annulusDomain3 2) :=
  (InnerProductSpace.toDual ℝ
      (Lp ℝ 2 (euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))))
      limitSurfaceLp).comp
    (frontierTraceEuclidL (by decide) annulusDomain3_lipschitz)

/-- Surface integral evaluation formula for `limitSurfaceDual`. -/
theorem limitSurfaceDual_apply (u : W1p volume annulusDomain3 2) :
    limitSurfaceDual u =
      ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        limitDensity x * frontierTraceEuclidL (by decide) annulusDomain3_lipschitz u x
          ∂euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) := by
  let σ := euclideanSurfaceMeasure (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  dsimp only [limitSurfaceDual, limitSurfaceLp, ContinuousLinearMap.comp_apply]
  rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
  have hind :
      ∫ x, frontierTraceEuclidL (by decide) annulusDomain3_lipschitz u x *
          (limitDensity_memLp.toLp limitDensity) x ∂σ =
        ∫ x, (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).indicator
          (fun z ↦ limitDensity z *
            frontierTraceEuclidL (by decide) annulusDomain3_lipschitz u z) x ∂σ := by
    refine integral_congr_ae ?_
    filter_upwards [limitDensity_memLp.coeFn_toLp] with x hx
    rw [hx, mul_comm]
    by_cases hxs : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    · rw [indicator_of_mem hxs]
    · rw [indicator_of_notMem hxs, limitDensity_eq_zero_of_notMem_sphere hxs, zero_mul]
  change ∫ x, frontierTraceEuclidL (by decide) annulusDomain3_lipschitz u x *
      (limitDensity_memLp.toLp limitDensity) x ∂σ = _
  rw [hind, integral_indicator isClosed_sphere.measurableSet]

/-- `limitSurfaceDual` vanishes identically on `W^{1,2}_0(annulusDomain3)`. -/
theorem limitSurfaceDual_comp_w1p0 :
    limitSurfaceDual.comp (w1p0Submodule volume annulusDomain3 2).subtypeL = 0 := by
  ext u
  have htr : frontierTraceEuclidL (by decide) annulusDomain3_lipschitz
      (u : W1p volume annulusDomain3 2) = 0 :=
    (mem_w1p0Submodule_iff_frontierTraceEuclidL_eq_zero (by decide) annulusDomain3_lipschitz
      (u : W1p volume annulusDomain3 2)).mp u.2
  simp [limitSurfaceDual, htr]

private def slabBox (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  gridTile m k ×ˢ Ioo 0 (2 * gridEps m)

private lemma slabBox_def (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    slabBox m k = gridTile m k ×ˢ Ioo 0 (2 * gridEps m) := by
  dsimp only [slabBox]

private lemma measurableSet_slabBox (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    MeasurableSet (slabBox m k) := by
  have hpre : slabBox m k = capShear ⁻¹' superSlab m k := by
    rw [superSlab_def, ← slabBox_def]
    exact (capShear.injective.preimage_image _).symm
  rw [hpre]
  exact (measurableSet_superSlab m k).preimage capShear.continuous.measurable

private lemma volume_real_slabBox (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    volume.real (slabBox m k) = 18 * (gridEps m) ^ 3 := by
  have hmeas : MeasurableSet (capShear '' slabBox m k) := by
    rw [slabBox_def, ← superSlab_def]
    exact measurableSet_superSlab m k
  have hvol : volume (superSlab m k) = volume (slabBox m k) := by
    rw [superSlab_def, ← slabBox_def,
      ← measurePreserving_capShear.measure_preimage hmeas.nullMeasurableSet,
      capShear.injective.preimage_image]
  rw [← volume_real_superSlab m k, measureReal_def, measureReal_def, hvol]

private lemma measure_slabBox_lt_top (m : ℕ) (k : Fin (gridN m) × Fin (gridN m)) :
    volume (slabBox m k) < ⊤ := by
  have hsub : slabBox m k ⊆ patchSquare ×ˢ Icc 0 (2 * gridEps m) := by
    rw [slabBox_def]
    exact prod_mono (gridTile_subset_patchSquare m k) Ioo_subset_Icc_self
  exact (measure_mono hsub).trans_lt (isCompact_patchSquare.prod isCompact_Icc).measure_lt_top

private def slabAvg (m : ℕ) (k : Fin (gridN m) × Fin (gridN m))
    (φ : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (volume.real (slabBox m k))⁻¹ * ∫ p in slabBox m k, φ (capShear p)

private def capOpenCyl : Set (EuclideanSpace ℝ (Fin 2) × ℝ) :=
  {y : EuclideanSpace ℝ (Fin 2) | ‖y‖ < 1} ×ˢ (univ : Set ℝ)

private lemma isOpen_capOpenCyl : IsOpen capOpenCyl :=
  (isOpen_lt continuous_norm continuous_const).prod isOpen_univ

private lemma patchSquare_prod_subset_capOpenCyl :
    patchSquare ×ˢ (univ : Set ℝ) ⊆ capOpenCyl := by
  rintro ⟨y, t⟩ ⟨hy, _⟩
  refine ⟨?_, trivial⟩
  have hsq : ‖y‖ ^ 2 ≤ 1 / 8 := norm_sq_le_of_mem_patchSquare hy
  change ‖y‖ < 1
  rw [← sq_lt_sq₀ (norm_nonneg y) zero_le_one, one_pow]
  linarith

private lemma integrableOn_annulus3_of_cont {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Continuous f) :
    IntegrableOn f (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  (hf.continuousOn.integrableOn_compact
    (isBoundedLipschitzDomain_iff.mp annulusDomain3_lipschitz).1.isCompact_closure).mono_set
    subset_closure

private lemma fderiv_comp_capShear (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    {p : EuclideanSpace ℝ (Fin 2) × ℝ} (hp : p ∈ capOpenCyl) :
    fderiv ℝ (fun q ↦ φ (capShear q)) p =
      (fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) (capShear p)).comp
        (fderiv ℝ capShear p) :=
  ((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp p
    ((contDiffOn_capShear.contDiffAt (isOpen_capOpenCyl.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt).fderiv

private lemma testFun_integrableOn_annulus (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    IntegrableOn (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  integrableOn_annulus3_of_cont φ.continuous

private lemma testFun_sq_integrableOn_annulus (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    IntegrableOn (fun x ↦ (φ x) ^ 2)
      (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  integrableOn_annulus3_of_cont (φ.continuous.pow 2)

private lemma fderiv_testFun_sq_integrableOn_annulus
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    IntegrableOn (fun x ↦ ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2)
      (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) :=
  integrableOn_annulus3_of_cont ((φ.contDiff.continuous_fderiv (by simp)).norm.pow 2)

private lemma testFun_integral_value_sq_le (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), (φ x) ^ 2 ≤
      ‖W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 := by
  let u := W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hcongr :
      ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), (φ x) ^ 2 =
        ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), (W1p.value u x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : annulusDomain3 ≤ ⊤) φ] with x hx
    rw [hx]
  rw [hcongr, W1p.integral_value_sq_eq_norm_value_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W1p.norm_value_le u)

private lemma testFun_integral_fderiv_sq_le (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
        ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 ≤
      ‖W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ ^ 2 := by
  let u := W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have hg : W1p.gradient u =ᵐ[volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))]
      _root_.gradient (φ : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    (W1p.gradient_restrictL_ae (le_top : annulusDomain3 ≤ ⊤) _).trans
      (ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) φ))
  have hcongr :
      ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
          ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 =
        ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), ‖W1p.gradient u x‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [hg] with x hx
    rw [hx, norm_gradient_eq_norm_fderiv]
  rw [hcongr, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (W1p.norm_gradient_le u)

private lemma denseDualSeq_testFun_eq (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    denseDualSeq m
        (W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      ∑ k : gridIndex m,
        cFac m * ∫ x in ball (gridCenter3 m k) (gridEps m) ∩
          (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), φ x := by
  let D := (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  let u := W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  rw [denseDualSeq_apply]
  have hcongr :
      ∫ x in D, denseMuEps m x * W1p.value u x =
        ∫ x in D, ∑ k : gridIndex m,
          cFac m * (ball (gridCenter3 m k) (gridEps m)).indicator (fun z ↦ φ z) x := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : annulusDomain3 ≤ ⊤) φ] with x hx
    rw [hx, denseMuEps_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hxb : x ∈ ball (gridCenter3 m k) (gridEps m)
    · simp [cFac, indicator_of_mem hxb]
    · simp [cFac, indicator_of_notMem hxb]
  change ∫ x in D, denseMuEps m x * W1p.value u x = _
  rw [hcongr, integral_finsetSum _ fun k _ ↦
    ((testFun_integrableOn_annulus φ).indicator isOpen_ball.measurableSet).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, setIntegral_indicator isOpen_ball.measurableSet, inter_comm D]

private lemma limitSurfaceDual_testFun_eq (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    limitSurfaceDual
        (W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      (2 * Real.pi / 9) * ∫ y in patchSquare, φ (capChart y) := by
  let D := (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  let σ := euclideanSurfaceMeasure D
  let u := W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  have htr : frontierTraceEuclidL (by decide) annulusDomain3_lipschitz u =ᵐ[σ] φ :=
    frontierTraceEuclidL_ae_eq_of_continuousOn (by decide) annulusDomain3_lipschitz
      φ.continuous.continuousOn (W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : D ≤ ⊤) φ)
  rw [limitSurfaceDual_apply]
  have hcongr :
      ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          limitDensity x * frontierTraceEuclidL (by decide) annulusDomain3_lipschitz u x ∂σ =
        ∫ x in sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, limitDensity x * φ x ∂σ := by
    refine setIntegral_congr_ae isClosed_sphere.measurableSet ?_
    filter_upwards [htr] with x hx _; rw [hx]
  rw [hcongr, integral_limitDensity_mul φ.continuous]

private lemma integrableOn_comp_capShear_slabBox (m : ℕ) (k : gridIndex m)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IntegrableOn f (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    IntegrableOn (fun p ↦ f (capShear p)) (slabBox m k) := by
  have hpre : capShear ⁻¹' (superSlab m k) = slabBox m k := by
    rw [superSlab_def, ← slabBox_def]; exact capShear.injective.preimage_image _
  change IntegrableOn (f ∘ ⇑capShear) (slabBox m k)
  rw [← hpre, measurePreserving_capShear.integrableOn_comp_preimage
    capShear.isClosedEmbedding.measurableEmbedding]
  exact hf.mono_set (superSlab_subset_annulus3 m k)

private lemma integral_slabBox_eq_superSlab (m : ℕ) (k : gridIndex m)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ p in slabBox m k, f (capShear p) = ∫ x in superSlab m k, f x := by
  rw [superSlab_def, ← slabBox_def]
  have hchg := measurePreserving_capShear.setIntegral_preimage_emb
    capShear.isClosedEmbedding.measurableEmbedding f (capShear '' slabBox m k)
  rwa [capShear.injective.preimage_image] at hchg

private lemma integrableOn_comp_capShear_patchSlab (m : ℕ)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IntegrableOn f (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) :
    IntegrableOn (fun p ↦ f (capShear p)) (patchSquare ×ˢ Ioo 0 (2 * gridEps m)) := by
  have hpre : capShear ⁻¹' (capShear '' (patchSquare ×ˢ Ioo 0 (2 * gridEps m))) =
      patchSquare ×ˢ Ioo 0 (2 * gridEps m) :=
    capShear.injective.preimage_image _
  change IntegrableOn (f ∘ ⇑capShear) _
  rw [← hpre, measurePreserving_capShear.integrableOn_comp_preimage
    capShear.isClosedEmbedding.measurableEmbedding]
  exact hf.mono_set (capShear_patchSquare_slab_subset_annulus3 m)

private lemma slabBox_prod_fubini (m : ℕ) (k : gridIndex m)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ p in slabBox m k, φ (capShear p) =
      ∫ y in gridTile m k, ∫ t in Ioo 0 (2 * gridEps m), φ (capShear (y, t)) := by
  have hint : Integrable (fun p ↦ φ (capShear p))
      ((volume.restrict (gridTile m k)).prod (volume.restrict (Ioo 0 (2 * gridEps m)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← slabBox_def]
    exact integrableOn_comp_capShear_slabBox m k (testFun_integrableOn_annulus φ)
  rw [slabBox_def, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact integral_prod _ hint

private def term1 (m : ℕ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (k : gridIndex m) : ℝ :=
  cFac m * ∫ x in ball (gridCenter3 m k) (gridEps m) ∩
    (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), (φ x - slabAvg m k φ)

private def term23 (m : ℕ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ))
    (k : gridIndex m) : ℝ :=
  (cFac m * volume.real (ball (gridCenter3 m k) (gridEps m) ∩
      (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))) - 2 * Real.pi * (gridEps m) ^ 2) *
    slabAvg m k φ

private def term4 (m : ℕ) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) : ℝ :=
  (2 * Real.pi / 9) * ∫ y in patchSquare,
    ((2 * gridEps m)⁻¹ * (∫ t in Ioo 0 (2 * gridEps m), φ (capShear (y, t))) - φ (capChart y))

private lemma dual_diff_eq_sum_terms (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    denseDualSeq m
        (W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) -
      limitSurfaceDual
        (W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      (∑ k : gridIndex m, term1 m φ k) + (∑ k : gridIndex m, term23 m φ k) + term4 m φ := by
  let D := (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  let ε := gridEps m
  have hε : 0 < ε := gridEps_pos m
  have hterm123 : ∀ k : gridIndex m, term1 m φ k + term23 m φ k =
      (cFac m * ∫ x in ball (gridCenter3 m k) ε ∩ D, φ x) -
        2 * Real.pi * ε ^ 2 * slabAvg m k φ := fun k ↦ by
    let B := ball (gridCenter3 m k) ε ∩ D
    have hB_lt : volume B < ⊤ :=
      (measure_mono inter_subset_right).trans_lt annulusDomain3_measure_lt_top
    have hsub : ∫ x in B, (φ x - slabAvg m k φ) =
        (∫ x in B, φ x) - volume.real B * slabAvg m k φ := by
      rw [integral_sub ((testFun_integrableOn_annulus φ).mono_set inter_subset_right)
        (integrableOn_const hB_lt.ne), setIntegral_const, smul_eq_mul]
    dsimp only [term1, term23]
    rw [show ball (gridCenter3 m k) (gridEps m) ∩
      (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))) = B from rfl, hsub]
    dsimp only [ε]; ring
  have hint_prod : Integrable (fun p ↦ φ (capShear p))
      ((volume.restrict patchSquare).prod (volume.restrict (Ioo 0 (2 * ε)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_comp_capShear_patchSlab m (testFun_integrableOn_annulus φ)
  have hint_left : IntegrableOn
      (fun y ↦ (2 * ε)⁻¹ * ∫ t in Ioo 0 (2 * ε), φ (capShear (y, t))) patchSquare :=
    hint_prod.integral_prod_left.const_mul (2 * ε)⁻¹
  have hint_cap : IntegrableOn (fun y ↦ φ (capChart y)) patchSquare :=
    (φ.continuous.comp continuous_capChart).continuousOn.integrableOn_compact isCompact_patchSquare
  have hterm4_split : term4 m φ =
      (∑ k : gridIndex m, 2 * Real.pi * ε ^ 2 * slabAvg m k φ) -
        (2 * Real.pi / 9) * ∫ y in patchSquare, φ (capChart y) := by
    dsimp only [term4]
    change (2 * Real.pi / 9) * ∫ y in patchSquare,
      ((2 * ε)⁻¹ * (∫ t in Ioo 0 (2 * ε), φ (capShear (y, t))) - φ (capChart y)) = _
    rw [integral_sub hint_left hint_cap, mul_sub]
    congr 1
    rw [integral_patchSquare_eq_sum_gridTile m hint_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul,
      show (∫ y in gridTile m k, ∫ t in Ioo 0 (2 * ε), φ (capShear (y, t))) =
        ∫ p in slabBox m k, φ (capShear p) from (slabBox_prod_fubini m k φ).symm]
    have hbox : ∫ p in slabBox m k, φ (capShear p) = 18 * ε ^ 3 * slabAvg m k φ := by
      dsimp only [slabAvg]; rw [volume_real_slabBox m k]
      dsimp only [ε]; have h18 : (18 : ℝ) * (gridEps m) ^ 3 ≠ 0 := by positivity
      rw [← mul_assoc, mul_inv_cancel₀ h18, one_mul]
    rw [hbox]; have h2ε : 2 * ε ≠ 0 := by positivity
    field_simp [h2ε]; ring
  have hsum : (∑ k : gridIndex m, term1 m φ k) + (∑ k : gridIndex m, term23 m φ k) =
      (∑ k : gridIndex m, cFac m * ∫ x in ball (gridCenter3 m k) ε ∩ D, φ x) -
        ∑ k : gridIndex m, 2 * Real.pi * ε ^ 2 * slabAvg m k φ := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ ↦ hterm123 k,
      Finset.sum_sub_distrib]
  rw [denseDualSeq_testFun_eq m φ, limitSurfaceDual_testFun_eq φ, hsum, hterm4_split]
  dsimp only [ε, D]; ring

private lemma box3_capShear_deriv_bound (m : ℕ) (k : gridIndex m)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    ∫ p in slabBox m k, (φ (capShear p) - slabAvg m k φ) ^ 2 ≤
      120 * (gridEps m) ^ 2 *
        ∫ x in superSlab m k, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 := by
  let ε := gridEps m
  have hε : 0 < ε := gridEps_pos m
  let a₀ : ℝ := -1 / 4 + (k.1 : ℝ) * gridH m
  let b₀ : ℝ := -1 / 4 + ((k.1 : ℝ) + 1) * gridH m
  let a₁ : ℝ := -1 / 4 + (k.2 : ℝ) * gridH m
  let b₁ : ℝ := -1 / 4 + ((k.2 : ℝ) + 1) * gridH m
  have hh_pos : 0 < gridH m := gridH_pos m
  have h0 : a₀ < b₀ := by dsimp only [a₀, b₀]; linarith
  have h1 : a₁ < b₁ := by dsimp only [a₁, b₁]; linarith
  have h2 : (0 : ℝ) < 2 * ε := by positivity
  have hBU : {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Icc a₀ b₀ ∧ y 1 ∈ Icc a₁ b₁} ×ˢ
      Icc 0 (2 * ε) ⊆ capOpenCyl := by
    rintro ⟨y, t⟩ ⟨⟨hy0, hy1⟩, _⟩
    refine patchSquare_prod_subset_capOpenCyl ⟨?_, trivial⟩
    have hax : ∀ (i : Fin (gridN m)) {s : ℝ},
        s ∈ Icc (-1 / 4 + (i : ℝ) * gridH m) (-1 / 4 + ((i : ℝ) + 1) * gridH m) →
        |s| ≤ 1 / 4 := fun i s hs ↦ by
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i.1
      have hiN : (i : ℝ) + 1 ≤ gridN m := by exact_mod_cast i.isLt
      have hnh : (gridN m : ℝ) * gridH m = 1 / 2 := by
        rw [gridH_def]
        have hpos : (gridN m : ℝ) ≠ 0 := (Nat.cast_pos.mpr (gridN_pos m)).ne'
        field_simp
      rw [abs_le]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    exact mem_patchSquare.mpr ⟨hax k.1 hy0, hax k.2 hy1⟩
  let Dφ := fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
  let g : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ φ (capShear p)
  have hg : ContDiffOn ℝ 1 g capOpenCyl :=
    (φ.contDiff.of_le (by simp)).comp_contDiffOn (contDiffOn_capShear.of_le (by simp))
  have hpoin := box3_poincare_sq h0 h1 h2 isOpen_capOpenCyl hBU hg
  dsimp only at hpoin
  have hlen : b₀ - a₀ = 3 * ε ∧ b₁ - a₁ = 3 * ε := by
    have hh : gridH m = 3 * ε := by dsimp only [ε]; rw [gridEps_def]; ring
    dsimp only [a₀, b₀, a₁, b₁]; constructor <;> linarith
  have hbox_eq : {y : EuclideanSpace ℝ (Fin 2) | y 0 ∈ Ioo a₀ b₀ ∧ y 1 ∈ Ioo a₁ b₁} ×ˢ
      Ioo 0 (2 * ε) = slabBox m k := by rw [slabBox_def, gridTile_def]
  rw [hbox_eq] at hpoin
  have hbox_sub_cyl : slabBox m k ⊆ capOpenCyl := fun p hp ↦ by
    rw [slabBox_def] at hp; have hp1 := mem_gridTile.mp hp.1
    exact hBU ⟨⟨Ioo_subset_Icc_self hp1.1, Ioo_subset_Icc_self hp1.2⟩,
      Ioo_subset_Icc_self hp.2⟩
  have hbox_sub_cpt : slabBox m k ⊆ patchSquare ×ˢ Icc 0 (2 * ε) := by
    rw [slabBox_def]; exact prod_mono (gridTile_subset_patchSquare m k) Ioo_subset_Icc_self
  have hpt : ∀ (v : EuclideanSpace ℝ (Fin 2) × ℝ) {C : ℝ}, 0 ≤ C →
      (∀ p ∈ slabBox m k, ‖fderiv ℝ capShear p v‖ ^ 2 ≤ C) →
      ∫ p in slabBox m k, (fderiv ℝ g p v) ^ 2 ≤
        C * ∫ p in slabBox m k, ‖Dφ (capShear p)‖ ^ 2 := fun v C hC hv ↦ by
    have hint_rhs : IntegrableOn (fun p ↦ C * ‖Dφ (capShear p)‖ ^ 2) (slabBox m k) :=
      (integrableOn_comp_capShear_slabBox m k
        (fderiv_testFun_sq_integrableOn_annulus φ)).const_mul C
    have hint_lhs : IntegrableOn (fun p ↦ (fderiv ℝ g p v) ^ 2) (slabBox m k) := by
      have hcont : ContinuousOn (fun p ↦ (fderiv ℝ g p v) ^ 2)
          (patchSquare ×ˢ Icc 0 (2 * ε)) :=
        (((hg.continuousOn_fderiv_of_isOpen isOpen_capOpenCyl le_rfl).clm_apply
          continuousOn_const).pow 2).mono fun p hp ↦
          patchSquare_prod_subset_capOpenCyl ⟨hp.1, trivial⟩
      exact (hcont.integrableOn_compact (isCompact_patchSquare.prod isCompact_Icc)).mono_set
        hbox_sub_cpt
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_slabBox m k) fun p hp ↦ ?_
    rw [fderiv_comp_capShear φ (hbox_sub_cyl hp), ContinuousLinearMap.comp_apply]
    have hnorm : |Dφ (capShear p) (fderiv ℝ capShear p v)| ≤
        ‖Dφ (capShear p)‖ * ‖fderiv ℝ capShear p v‖ :=
      Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
    have hsq : (Dφ (capShear p) (fderiv ℝ capShear p v)) ^ 2 ≤
        ‖Dφ (capShear p)‖ ^ 2 * ‖fderiv ℝ capShear p v‖ ^ 2 := by
      have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hnorm
      rwa [sq_abs, mul_pow] at h1
    exact hsq.trans ((mul_le_mul_of_nonneg_left (hv p hp) (sq_nonneg _)).trans_eq (mul_comm _ _))
  have hb0 := hpt (EuclideanSpace.single 0 1, 0) (C := 2) (by norm_num) fun p hp ↦ by
    rw [slabBox_def] at hp
    exact fderiv_capShear_dir0 (gridTile_subset_patchSquare m k hp.1)
  have hb1 := hpt (EuclideanSpace.single 1 1, 0) (C := 2) (by norm_num) fun p hp ↦ by
    rw [slabBox_def] at hp
    exact fderiv_capShear_dir1 (gridTile_subset_patchSquare m k hp.1)
  have hb2 := hpt (0, 1) (C := 1) zero_le_one fun p hp ↦ by
    rw [slabBox_def] at hp
    rw [fderiv_capShear_dir2 (gridTile_subset_patchSquare m k hp.1), one_pow]
  rw [hlen.1, hlen.2, sub_zero] at hpoin
  calc ∫ p in slabBox m k, (φ (capShear p) - slabAvg m k φ) ^ 2
      ≤ 3 * ((3 * ε) ^ 2 * (2 * ∫ p in slabBox m k, ‖Dφ (capShear p)‖ ^ 2) +
            (3 * ε) ^ 2 * (2 * ∫ p in slabBox m k, ‖Dφ (capShear p)‖ ^ 2) +
            (2 * ε) ^ 2 * (1 * ∫ p in slabBox m k, ‖Dφ (capShear p)‖ ^ 2)) :=
        hpoin.trans (by gcongr)
    _ = 120 * ε ^ 2 * ∫ p in slabBox m k, ‖Dφ (capShear p)‖ ^ 2 := by ring
    _ = 120 * (gridEps m) ^ 2 * ∫ x in superSlab m k, ‖Dφ x‖ ^ 2 := by
        rw [integral_slabBox_eq_superSlab m k (fun x ↦ ‖Dφ x‖ ^ 2)]

private lemma abs_sum_le_sqrt_of_sq_superSlab (m : ℕ) {a : gridIndex m → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → ℝ} {C K U : ℝ} (hC : 0 ≤ C) (hK : 0 ≤ K) (hU : 0 ≤ U)
    (hF_nn : ∀ x ∈ (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), 0 ≤ F x)
    (hF_int : IntegrableOn F (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))))
    (hF_le : ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), F x ≤ U ^ 2)
    (ha_sq : ∀ k : gridIndex m, |a k| ^ 2 ≤ C * (gridEps m) ^ 3 * ∫ x in superSlab m k, F x)
    (hCK : (1 / 36 : ℝ) * C ≤ K ^ 2) :
    |∑ k : gridIndex m, a k| ≤ K * Real.sqrt (gridEps m) * U := by
  let ε := gridEps m
  have hε : 0 < ε := gridEps_pos m
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (gridIndex m)))
    (f := fun k ↦ |a k|)
  rw [Finset.card_univ] at hcs
  have hsum_F : ∑ k : gridIndex m, ∫ x in superSlab m k, F x ≤ U ^ 2 :=
    (integral_set_sum_superSlab_le m hF_nn hF_int).trans hF_le
  have hsum_sq : |∑ k : gridIndex m, a k| ^ 2 ≤ (K * Real.sqrt ε * U) ^ 2 := by
    calc |∑ k : gridIndex m, a k| ^ 2
        ≤ (∑ k : gridIndex m, |a k|) ^ 2 :=
          (sq_le_sq₀ (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr
            (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (Fintype.card (gridIndex m) : ℝ) * ∑ k : gridIndex m, |a k| ^ 2 := hcs
      _ ≤ (Fintype.card (gridIndex m) : ℝ) *
            ∑ k : gridIndex m, (C * ε ^ 3 * ∫ x in superSlab m k, F x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ha_sq k) (Nat.cast_nonneg _)
      _ = ((Fintype.card (gridIndex m) : ℝ) * ε ^ 2) * C * ε *
            ∑ k : gridIndex m, ∫ x in superSlab m k, F x := by rw [← Finset.mul_sum]; ring
      _ ≤ (1 / 36 : ℝ) * C * ε * U ^ 2 := by
          rw [card_gridIndex_mul_gridEps_sq m]
          exact mul_le_mul_of_nonneg_left hsum_F (by positivity)
      _ ≤ K ^ 2 * ε * U ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCK hε.le) (sq_nonneg _)
      _ = (K * Real.sqrt ε * U) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hε.le]
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsum_sq

private lemma term1_sum_abs_le (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    |∑ k : gridIndex m, term1 m φ k| ≤
      47 * Real.sqrt (gridEps m) *
        ‖W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ := by
  let D := (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  let u := W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let ε := gridEps m
  have hε : 0 < ε := gridEps_pos m
  refine abs_sum_le_sqrt_of_sq_superSlab m (C := 77760) (K := 47) (U := ‖u‖)
    (by norm_num) (by norm_num) (norm_nonneg u) (fun _ _ ↦ sq_nonneg _)
    (fderiv_testFun_sq_integrableOn_annulus φ) (testFun_integral_fderiv_sq_le φ)
    (fun k ↦ ?_) (by norm_num)
  let B := ball (gridCenter3 m k) ε ∩ D
  have hB_sub : B ⊆ superSlab m k := ball_inter_annulus3_subset_superSlab m k
  have hB_lt : volume B < ⊤ :=
    (measure_mono inter_subset_right).trans_lt annulusDomain3_measure_lt_top
  have hint_sq : IntegrableOn (fun x ↦ (φ x - slabAvg m k φ) ^ 2) D :=
    integrableOn_annulus3_of_cont ((φ.continuous.sub continuous_const).pow 2)
  have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    (fun x ↦ φ x - slabAvg m k φ) B hB_lt.ne (hint_sq.mono_set inter_subset_right)
  have hvol_le : volume.real B ≤ 18 * ε ^ 3 := by
    rw [← volume_real_superSlab m k]
    exact measureReal_mono hB_sub (measure_lt_top_of_subset (superSlab_subset_annulus3 m k)
      annulusDomain3_measure_lt_top.ne).ne
  have hmono : ∫ x in B, (φ x - slabAvg m k φ) ^ 2 ≤
      ∫ x in superSlab m k, (φ x - slabAvg m k φ) ^ 2 :=
    setIntegral_mono_set (hint_sq.mono_set (superSlab_subset_annulus3 m k))
      (ae_of_all _ fun _ ↦ sq_nonneg _) hB_sub.eventuallySubset
  have hpoin := box3_capShear_deriv_bound m k φ
  rw [integral_slabBox_eq_superSlab m k (fun x ↦ (φ x - slabAvg m k φ) ^ 2)] at hpoin
  have hcf : (cFac m) ^ 2 ≤ (6 / ε) ^ 2 :=
    (sq_le_sq₀ (cFac_pos m).le (by positivity)).mpr (cFac_le m)
  have hB_nn : 0 ≤ ∫ x in B, (φ x - slabAvg m k φ) ^ 2 :=
    setIntegral_nonneg (isOpen_ball.measurableSet.inter annulusDomain3.isOpen.measurableSet)
      fun _ _ ↦ sq_nonneg _
  have hint_bound : (∫ x in B, (φ x - slabAvg m k φ)) ^ 2 ≤
      (18 * ε ^ 3) * (120 * ε ^ 2 *
        ∫ x in superSlab m k, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) :=
    hcs.trans ((mul_le_mul_of_nonneg_right hvol_le hB_nn).trans
      (mul_le_mul_of_nonneg_left (hmono.trans hpoin) (by positivity)))
  dsimp only [term1]
  rw [sq_abs, mul_pow]
  calc (cFac m) ^ 2 * (∫ x in B, (φ x - slabAvg m k φ)) ^ 2
      ≤ (6 / ε) ^ 2 * ((18 * ε ^ 3) * (120 * ε ^ 2 *
          ∫ x in superSlab m k, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2)) :=
        mul_le_mul hcf hint_bound (sq_nonneg _) (by positivity)
    _ = 77760 * ε ^ 3 *
          ∫ x in superSlab m k, ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 := by
        have hε_ne : ε ≠ 0 := hε.ne'; field_simp [hε_ne]; ring

private lemma term23_sum_abs_le (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    |∑ k : gridIndex m, term23 m φ k| ≤
      2 * Real.sqrt (gridEps m) *
        ‖W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ := by
  let D := (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  let u := W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let ε := gridEps m
  have hε : 0 < ε := gridEps_pos m
  have hε_le : ε ≤ 1 / 24 := gridEps_le m
  have h1ε : 1 / 2 ≤ 1 - ε := by linarith
  refine abs_sum_le_sqrt_of_sq_superSlab m (C := 784 / 18) (K := 2) (U := ‖u‖)
    (by norm_num) (by norm_num) (norm_nonneg u) (fun _ _ ↦ sq_nonneg _)
    (testFun_sq_integrableOn_annulus φ) (testFun_integral_value_sq_le φ)
    (fun k ↦ ?_) (by norm_num)
  have hvol := ball_inter_annulus3_volume_bound (gridCenter3_mem_sphere m k) hε
    (hε_le.trans (by norm_num))
  set δV := volume.real (ball (gridCenter3 m k) ε ∩ D) - (2 / 3 : ℝ) * Real.pi * ε ^ 3
  have hvol_eq : volume.real (ball (gridCenter3 m k) ε ∩ D) =
      (2 / 3 : ℝ) * Real.pi * ε ^ 3 + δV := by dsimp only [δV]; ring
  have hsplit : cFac m * volume.real (ball (gridCenter3 m k) ε ∩ D) - 2 * Real.pi * ε ^ 2 =
      cFac m * δV + 2 * Real.pi * ε ^ 3 / (1 - ε) := by
    have hc_eq : cFac m = 3 / (ε * (1 - ε)) := rfl
    rw [hvol_eq, hc_eq]
    have hε_ne : ε ≠ 0 := hε.ne'
    have h1ε_ne : 1 - ε ≠ 0 := by linarith
    field_simp [hε_ne, h1ε_ne]; ring
  have hnonneg : 0 ≤ cFac m * δV + 2 * Real.pi * ε ^ 3 / (1 - ε) :=
    add_nonneg (mul_nonneg (cFac_pos m).le hvol.1) (div_nonneg (by positivity) (by linarith))
  have h1 : cFac m * δV ≤ 12 * ε ^ 3 := by
    calc cFac m * δV ≤ (6 / ε) * (2 * ε ^ 4) := mul_le_mul (cFac_le m) hvol.2 hvol.1 (by positivity)
      _ = 12 * ε ^ 3 := by have hε_ne : ε ≠ 0 := hε.ne'; field_simp [hε_ne]; ring
  have h2 : 2 * Real.pi * ε ^ 3 / (1 - ε) ≤ 16 * ε ^ 3 := by
    have hpi : 2 * Real.pi * ε ^ 3 ≤ 8 * ε ^ 3 := by
      have hlt := Real.pi_lt_four; nlinarith [pow_nonneg hε.le 3]
    exact (div_le_div₀ (by positivity) hpi (by norm_num) h1ε).trans_eq (by ring)
  have hcoeff_bd : |cFac m * volume.real (ball (gridCenter3 m k) ε ∩ D) -
      2 * Real.pi * ε ^ 2| ≤ 28 * ε ^ 3 := by
    rw [hsplit, abs_of_nonneg hnonneg]; linarith
  have havg_sq : (slabAvg m k φ) ^ 2 ≤ (18 * ε ^ 3)⁻¹ * ∫ x in superSlab m k, (φ x) ^ 2 := by
    have hcs := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (fun p ↦ φ (capShear p)) (slabBox m k) (measure_slabBox_lt_top m k).ne
      (integrableOn_comp_capShear_slabBox m k (testFun_sq_integrableOn_annulus φ))
    dsimp only [slabAvg]
    rw [mul_pow, volume_real_slabBox m k, ← integral_slabBox_eq_superSlab m k (fun x ↦ (φ x) ^ 2)]
    have h18_ne : (18 : ℝ) * ε ^ 3 ≠ 0 := by positivity
    calc ((18 * ε ^ 3)⁻¹) ^ 2 * (∫ p in slabBox m k, φ (capShear p)) ^ 2
        ≤ ((18 * ε ^ 3)⁻¹) ^ 2 * (volume.real (slabBox m k) *
            ∫ p in slabBox m k, (φ (capShear p)) ^ 2) := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (18 * ε ^ 3)⁻¹ * ∫ p in slabBox m k, (φ (capShear p)) ^ 2 := by
          rw [volume_real_slabBox m k]; dsimp only [ε]; field_simp [h18_ne]
  have hc2 : (cFac m * volume.real (ball (gridCenter3 m k) ε ∩ D) -
      2 * Real.pi * ε ^ 2) ^ 2 ≤ (28 * ε ^ 3) ^ 2 := by
    rw [← sq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hcoeff_bd
  dsimp only [term23]; rw [sq_abs, mul_pow]
  calc (cFac m * volume.real (ball (gridCenter3 m k) ε ∩ D) - 2 * Real.pi * ε ^ 2) ^ 2 *
          (slabAvg m k φ) ^ 2
      ≤ (28 * ε ^ 3) ^ 2 * ((18 * ε ^ 3)⁻¹ * ∫ x in superSlab m k, (φ x) ^ 2) :=
        mul_le_mul hc2 havg_sq (sq_nonneg _) (by positivity)
    _ = (784 / 18 : ℝ) * ε ^ 3 * ∫ x in superSlab m k, (φ x) ^ 2 := by
        have hε_ne : ε ≠ 0 := hε.ne'; field_simp [hε_ne]; ring

private lemma term4_abs_le (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    |term4 m φ| ≤
      1 * Real.sqrt (gridEps m) *
        ‖W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ := by
  let u := W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
  let Dφ := fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
  let ε := gridEps m
  have hε : 0 < ε := gridEps_pos m
  have h2ε_pos : 0 < 2 * ε := by positivity
  have hvol_I : volume.real (Ioo (0 : ℝ) (2 * ε)) = 2 * ε := by
    rw [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal h2ε_pos.le]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦
    (2 * ε)⁻¹ * (∫ t in Ioo 0 (2 * ε), φ (capShear (y, t))) - φ (capChart y)
  have hF_pt : ∀ y ∈ patchSquare,
      (F y) ^ 2 ≤ 2 * ε * ∫ s in Ioo 0 (2 * ε), ‖Dφ (capShear (y, s))‖ ^ 2 := fun y hy ↦ by
    let ℓ : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t ↦ (y, t)
    have hcs_cd : ContDiff ℝ ∞ (fun t ↦ capShear (y, t)) :=
      contDiffOn_univ.mp (contDiffOn_capShear.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ _ ↦ patchSquare_prod_subset_capOpenCyl ⟨hy, trivial⟩)
    let g : ℝ → ℝ := fun t ↦ φ (capShear (y, t))
    have hg_cd : ContDiff ℝ 1 g := (φ.contDiff.comp hcs_cd).of_le (by simp)
    have hg0 : g 0 = φ (capChart y) := by
      dsimp only [g]; rw [capChart_def, capShear_apply, add_zero]
    have hderiv_sq : ∀ t : ℝ, (deriv g t) ^ 2 ≤ ‖Dφ (capShear (y, t))‖ ^ 2 := fun t ↦ by
      have hcyl : (y, t) ∈ capOpenCyl := patchSquare_prod_subset_capOpenCyl ⟨hy, trivial⟩
      have hfd_cs : HasFDerivAt capShear (fderiv ℝ capShear (y, t)) (y, t) :=
        ((contDiffOn_capShear.contDiffAt (isOpen_capOpenCyl.mem_nhds hcyl)).differentiableAt
          (by simp)).hasFDerivAt
      have hfd_φ : HasFDerivAt (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
          (Dφ (capShear (y, t))) (capShear (y, t)) :=
        (φ.contDiff.differentiable (by simp) _).hasFDerivAt
      have hd_ℓ : HasDerivAt ℓ (0, 1) t := (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
      have hdg : deriv g t = Dφ (capShear (y, t)) (fderiv ℝ capShear (y, t) (0, 1)) :=
        ((hfd_φ.comp (y, t) hfd_cs).comp_hasDerivAt t hd_ℓ).deriv
      have hnorm : |deriv g t| ≤ ‖Dφ (capShear (y, t))‖ := by
        rw [hdg]
        calc |Dφ (capShear (y, t)) (fderiv ℝ capShear (y, t) (0, 1))|
            ≤ ‖Dφ (capShear (y, t))‖ * ‖fderiv ℝ capShear (y, t) (0, 1)‖ :=
              Real.norm_eq_abs _ ▸ ContinuousLinearMap.le_opNorm _ _
          _ = ‖Dφ (capShear (y, t))‖ := by rw [fderiv_capShear_dir2 hy, mul_one]
      rw [← sq_abs (deriv g t)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr hnorm
    have hint_g : IntegrableOn g (Ioo 0 (2 * ε)) :=
      hg_cd.continuous.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_fd : IntegrableOn (fun s ↦ ‖Dφ (capShear (y, s))‖ ^ 2) (Ioo 0 (2 * ε)) :=
      (((φ.contDiff.continuous_fderiv (by simp)).comp hcs_cd.continuous).norm.pow 2
        |>.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have hint_dg : IntegrableOn (fun s ↦ (deriv g s) ^ 2) (Ioo 0 (2 * ε)) :=
      ((hg_cd.continuous_deriv le_rfl).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hid : F y = (2 * ε)⁻¹ * ∫ t in Ioo 0 (2 * ε), (g t - φ (capChart y)) := by
      dsimp only [F]
      rw [integral_sub hint_g (integrableOn_const measure_Ioo_lt_top.ne), setIntegral_const,
        smul_eq_mul, hvol_I, mul_sub, ← mul_assoc, inv_mul_cancel₀ h2ε_pos.ne', one_mul]
    have hdiff_pt : ∀ t ∈ Ioo 0 (2 * ε),
        (g t - φ (capChart y)) ^ 2 ≤ 2 * ε * ∫ s in Ioo 0 (2 * ε), ‖Dφ (capShear (y, s))‖ ^ 2 :=
      fun t ht ↦ by
      have hosc := interval_sq_sub_le_mul_integral_deriv_sq h2ε_pos.le isOpen_univ (subset_univ _)
        hg_cd.contDiffOn (Ioo_subset_Icc_self ht) (left_mem_Icc.mpr h2ε_pos.le)
      rw [hg0, sub_zero] at hosc
      exact hosc.trans (mul_le_mul_of_nonneg_left
        (setIntegral_mono_on hint_dg hint_fd measurableSet_Ioo fun s _ ↦ hderiv_sq s) h2ε_pos.le)
    have hint_diff_sq : IntegrableOn (fun t ↦ (g t - φ (capChart y)) ^ 2) (Ioo 0 (2 * ε)) :=
      ((hg_cd.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_Icc.mono_set
        Ioo_subset_Icc_self
    have hcs_t := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
      (fun t ↦ g t - φ (capChart y)) (Ioo 0 (2 * ε)) measure_Ioo_lt_top.ne hint_diff_sq
    have hint_t : ∫ t in Ioo 0 (2 * ε), (g t - φ (capChart y)) ^ 2 ≤
        (2 * ε) * (2 * ε * ∫ s in Ioo 0 (2 * ε), ‖Dφ (capShear (y, s))‖ ^ 2) :=
      (setIntegral_mono_on hint_diff_sq (integrableOn_const measure_Ioo_lt_top.ne)
        measurableSet_Ioo hdiff_pt).trans_eq (by rw [setIntegral_const, smul_eq_mul, hvol_I])
    calc (F y) ^ 2
        = ((2 * ε)⁻¹) ^ 2 * (∫ t in Ioo 0 (2 * ε), (g t - φ (capChart y))) ^ 2 := by
          rw [hid, mul_pow]
      _ ≤ ((2 * ε)⁻¹) ^ 2 * (volume.real (Ioo 0 (2 * ε)) *
            ∫ t in Ioo 0 (2 * ε), (g t - φ (capChart y)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_t (sq_nonneg _)
      _ ≤ ((2 * ε)⁻¹) ^ 2 * ((2 * ε) * ((2 * ε) * (2 * ε *
            ∫ s in Ioo 0 (2 * ε), ‖Dφ (capShear (y, s))‖ ^ 2))) := by
          rw [hvol_I]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hint_t h2ε_pos.le) (sq_nonneg _)
      _ = 2 * ε * ∫ s in Ioo 0 (2 * ε), ‖Dφ (capShear (y, s))‖ ^ 2 := by
          have hne : 2 * ε ≠ 0 := h2ε_pos.ne'; field_simp [hne]
  have hint_prod : Integrable (fun p ↦ φ (capShear p))
      ((volume.restrict patchSquare).prod (volume.restrict (Ioo 0 (2 * ε)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_comp_capShear_patchSlab m (testFun_integrableOn_annulus φ)
  have hint_F : IntegrableOn F patchSquare :=
    (hint_prod.integral_prod_left.const_mul (2 * ε)⁻¹).sub
      ((φ.continuous.comp continuous_capChart).continuousOn.integrableOn_compact
        isCompact_patchSquare)
  have hint_fd_prod : Integrable (fun p ↦ ‖Dφ (capShear p)‖ ^ 2)
      ((volume.restrict patchSquare).prod (volume.restrict (Ioo 0 (2 * ε)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_comp_capShear_patchSlab m (fderiv_testFun_sq_integrableOn_annulus φ)
  have hint_rhs : IntegrableOn
      (fun y ↦ 2 * ε * ∫ s in Ioo 0 (2 * ε), ‖Dφ (capShear (y, s))‖ ^ 2) patchSquare :=
    hint_fd_prod.integral_prod_left.const_mul (2 * ε)
  have hint_F_sq : IntegrableOn (fun y ↦ (F y) ^ 2) patchSquare := by
    refine hint_rhs.mono' ((continuous_pow 2).comp_aestronglyMeasurable hint_F.aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_patchSquare] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hF_pt y hy
  have hcs_y := TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
    F patchSquare isCompact_patchSquare.measure_lt_top.ne hint_F_sq
  have hfubini :
      ∫ y in patchSquare, ∫ s in Ioo 0 (2 * ε), ‖Dφ (capShear (y, s))‖ ^ 2 =
        ∫ p in patchSquare ×ˢ Ioo 0 (2 * ε), ‖Dφ (capShear p)‖ ^ 2 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (integral_prod _ hint_fd_prod).symm
  have hslab_le : ∫ p in patchSquare ×ˢ Ioo 0 (2 * ε), ‖Dφ (capShear p)‖ ^ 2 ≤ ‖u‖ ^ 2 :=
    (integral_capShear_patchSquare_slab_le m (fun _ _ ↦ sq_nonneg _)
      (fderiv_testFun_sq_integrableOn_annulus φ)).trans (testFun_integral_fderiv_sq_le φ)
  have hF_int_le : ∫ y in patchSquare, (F y) ^ 2 ≤ 2 * ε * ‖u‖ ^ 2 :=
    (setIntegral_mono_on hint_F_sq hint_rhs measurableSet_patchSquare hF_pt).trans
      (by rw [integral_const_mul, hfubini]; exact mul_le_mul_of_nonneg_left hslab_le h2ε_pos.le)
  have hsq : |term4 m φ| ^ 2 ≤ (1 * Real.sqrt ε * ‖u‖) ^ 2 := by
    dsimp only [term4]; change |(2 * Real.pi / 9) * ∫ y in patchSquare, F y| ^ 2 ≤ _
    rw [sq_abs, mul_pow]
    calc (2 * Real.pi / 9) ^ 2 * (∫ y in patchSquare, F y) ^ 2
        ≤ (2 * Real.pi / 9) ^ 2 * (volume.real patchSquare * ∫ y in patchSquare, (F y) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_y (sq_nonneg _)
      _ ≤ (2 * Real.pi / 9) ^ 2 * ((1 / 4 : ℝ) * (2 * ε * ‖u‖ ^ 2)) := by
          rw [volume_real_patchSquare]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hF_int_le (by norm_num))
            (sq_nonneg _)
      _ = (2 * Real.pi ^ 2 / 81) * ε * ‖u‖ ^ 2 := by ring
      _ ≤ 1 * ε * ‖u‖ ^ 2 := by
          have hpi_sq : 2 * Real.pi ^ 2 / 81 ≤ 1 := by
            have hpi4 := Real.pi_lt_four; have hpi0 := Real.pi_pos; nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi_sq hε.le) (sq_nonneg _)
      _ = (1 * Real.sqrt ε * ‖u‖) ^ 2 := by
          rw [mul_pow, mul_pow, one_pow, one_mul, Real.sq_sqrt hε.le]; ring
  exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq

private lemma dual_diff_testFun_abs_le (m : ℕ)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin 3))), ℝ)) :
    |(denseDualSeq m - limitSurfaceDual)
        (W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ))| ≤
      50 * Real.sqrt (gridEps m) *
        ‖W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)‖ := by
  rw [sub_apply, dual_diff_eq_sum_terms m φ]
  have htri :
      |(∑ k : gridIndex m, term1 m φ k) + (∑ k : gridIndex m, term23 m φ k) + term4 m φ| ≤
        |∑ k : gridIndex m, term1 m φ k| + |∑ k : gridIndex m, term23 m φ k| + |term4 m φ| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith [term1_sum_abs_le m φ, term23_sum_abs_le m φ, term4_abs_le m φ]

/-- Strong convergence `denseDualSeq m → limitSurfaceDual` in `(W^{1,2}(annulusDomain3))^*`. -/
theorem denseDualSeq_sub_limitSurfaceDual_norm_tendsto :
    Tendsto (fun m ↦ ‖denseDualSeq m - limitSurfaceDual‖) atTop (𝓝 0) := by
  have hbound : ∀ m : ℕ, ‖denseDualSeq m - limitSurfaceDual‖ ≤ 50 * Real.sqrt (gridEps m) :=
    fun m ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      obtain ⟨φ, hφ_lim⟩ :=
        EllipticPDE.exists_seq_testFunction_tendsto_W1p_of_isBoundedLipschitzDomain
          (by decide) annulusDomain3_lipschitz (p := 2) ENNReal.ofNat_ne_top v
      let T := denseDualSeq m - limitSurfaceDual
      let seq : ℕ → W1p volume annulusDomain3 2 := fun n ↦
        W1p.restrictL (le_top : annulusDomain3 ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 (φ n))
      exact le_of_tendsto_of_tendsto ((T.continuous.tendsto v).comp hφ_lim).norm
        ((hφ_lim.norm).const_mul _) (Eventually.of_forall fun n ↦ by
          dsimp only; rw [Real.norm_eq_abs]; exact dual_diff_testFun_abs_le m (φ n))
  have hlim_rhs : Tendsto (fun m ↦ 50 * Real.sqrt (gridEps m)) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun m ↦ Real.sqrt (gridEps m)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp tendsto_gridEps_zero
    simpa only [mul_zero] using hsqrt.const_mul 50
  exact squeeze_zero (fun m ↦ norm_nonneg (denseDualSeq m - limitSurfaceDual)) hbound hlim_rhs

/-- Strong convergence of `denseDualSeq m - limitSurfaceDual` to `0` in `H^{-1}(annulusDomain3)`. -/
theorem denseDualSeq_hminus1_tendsto :
    Tendsto (fun m ↦ ‖(denseDualSeq m - limitSurfaceDual).comp
      (w1p0Submodule volume annulusDomain3 2).subtypeL‖) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_)
    denseDualSeq_sub_limitSurfaceDual_norm_tendsto
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun _ ↦ by simp) (norm_nonneg (denseDualSeq m - limitSurfaceDual))).trans_eq (mul_one _))

/-- Strong convergence `denseDualSeq m → 0` in `H^{-1}(annulusDomain3)`. -/
theorem denseDualSeq_comp_w1p0_norm_tendsto :
    Tendsto (fun m ↦ ‖(denseDualSeq m).comp
      (w1p0Submodule volume annulusDomain3 2).subtypeL‖) atTop (𝓝 0) := by
  have heq : ∀ m : ℕ,
      (denseDualSeq m).comp (w1p0Submodule volume annulusDomain3 2).subtypeL =
        (denseDualSeq m - limitSurfaceDual).comp
          (w1p0Submodule volume annulusDomain3 2).subtypeL := fun m ↦ by
    ext u
    have h0 : limitSurfaceDual (u : W1p volume annulusDomain3 2) = 0 := by
      simpa using DFunLike.congr_fun limitSurfaceDual_comp_w1p0 u
    simp [h0]
  simpa only [heq] using denseDualSeq_hminus1_tendsto

end DualConvergence

/-! ### 2. Compatible Nonnegative Perforation Cutoff Sequence `u_m ∈ K_m ∩ K^{int}_m` -/

section CompatibleCutoffSequence

private def cutoffConst3 : ℝ :=
  (TauCeti.exists_cutoff_fderiv_bound (E := EuclideanSpace ℝ (Fin 3))).choose

private lemma cutoffConst3_nonneg : 0 ≤ cutoffConst3 :=
  (TauCeti.exists_cutoff_fderiv_bound (E := EuclideanSpace ℝ (Fin 3))).choose_spec.1

private lemma denseCutoffBallSpec (m : ℕ) (k : gridIndex m) :
    ∃ (ρ : EuclideanSpace ℝ (Fin 3) → ℝ)
      (Dρ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      (∀ n : ℕ∞, ContDiff ℝ n ρ) ∧ (∀ x, 0 ≤ ρ x ∧ ρ x ≤ 1) ∧
      (∀ x ∈ closedBall (gridCenter3 m k) (densePerforationR m k), ρ x = 1) ∧
      (∀ x, 2 * densePerforationR m k < dist x (gridCenter3 m k) → ρ x = 0) ∧
      (∀ x, HasFDerivAt ρ (Dρ x) x) ∧
      ∀ x, ‖Dρ x‖ ≤ cutoffConst3 * (densePerforationR m k)⁻¹ :=
  (TauCeti.exists_cutoff_fderiv_bound (E := EuclideanSpace ℝ (Fin 3))).choose_spec.2
    (gridCenter3 m k) (densePerforationR m k) (densePerforationR_pos m k)

private def denseCutoffBall (m : ℕ) (k : gridIndex m) : EuclideanSpace ℝ (Fin 3) → ℝ :=
  (denseCutoffBallSpec m k).choose

private def denseCutoffBallDeriv (m : ℕ) (k : gridIndex m) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (denseCutoffBallSpec m k).choose_spec.choose

private lemma contDiff_denseCutoffBall (m : ℕ) (k : gridIndex m) :
    ContDiff ℝ ∞ (denseCutoffBall m k) :=
  (denseCutoffBallSpec m k).choose_spec.choose_spec.1 (⊤ : ℕ∞)

private lemma denseCutoffBall_bounds (m : ℕ) (k : gridIndex m) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ denseCutoffBall m k x ∧ denseCutoffBall m k x ≤ 1 :=
  (denseCutoffBallSpec m k).choose_spec.choose_spec.2.1 x

private lemma denseCutoffBall_eq_one (m : ℕ) (k : gridIndex m) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closedBall (gridCenter3 m k) (densePerforationR m k)) :
    denseCutoffBall m k x = 1 :=
  (denseCutoffBallSpec m k).choose_spec.choose_spec.2.2.1 x hx

private lemma denseCutoffBall_eq_zero (m : ℕ) (k : gridIndex m) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ closedBall (gridCenter3 m k) (2 * densePerforationR m k)) :
    denseCutoffBall m k x = 0 :=
  (denseCutoffBallSpec m k).choose_spec.choose_spec.2.2.2.1 x (not_le.mp (mt mem_closedBall.mpr hx))

private lemma denseCutoffBall_hasFDerivAt (m : ℕ) (k : gridIndex m)
    (x : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (denseCutoffBall m k) (denseCutoffBallDeriv m k x) x :=
  (denseCutoffBallSpec m k).choose_spec.choose_spec.2.2.2.2.1 x

private lemma denseCutoffBall_norm_fderiv_le (m : ℕ) (k : gridIndex m)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (denseCutoffBall m k) x‖ ≤ cutoffConst3 / densePerforationR m k := by
  rw [(denseCutoffBall_hasFDerivAt m k x).fderiv, div_eq_mul_inv]
  exact (denseCutoffBallSpec m k).choose_spec.choose_spec.2.2.2.2.2 x

private lemma denseCutoffBall_fderiv_eq_zero (m : ℕ) (k : gridIndex m)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ closedBall (gridCenter3 m k) (2 * densePerforationR m k)) :
    fderiv ℝ (denseCutoffBall m k) x = 0 := by
  have hopen : IsOpen
      {y : EuclideanSpace ℝ (Fin 3) | 2 * densePerforationR m k < dist y (gridCenter3 m k)} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hev : denseCutoffBall m k =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
    Filter.Eventually.mono (hopen.mem_nhds (not_le.mp (mt mem_closedBall.mpr hx))) fun y hy ↦
      (denseCutoffBallSpec m k).choose_spec.choose_spec.2.2.2.1 y hy
  simpa using hev.fderiv_eq

/-- Smooth perforation cutoff function `∑ k, ρ_{m,k}` equal to `1` on
`closedBall (gridCenter3 m k) (densePerforationR m k)` and supported in
`⋃ k, closedBall (gridCenter3 m k) (2 * densePerforationR m k)`. -/
def denseCutoffFun (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k : gridIndex m, denseCutoffBall m k x

/-- Smoothness of `denseCutoffFun m`. -/
theorem contDiff_denseCutoffFun (m : ℕ) : ContDiff ℝ ∞ (denseCutoffFun m) := by
  have hfun : denseCutoffFun m = fun x ↦ ∑ k : gridIndex m, denseCutoffBall m k x := by
    ext x; dsimp only [denseCutoffFun]
  rw [hfun]
  exact ContDiff.sum fun k _ ↦ contDiff_denseCutoffBall m k

/-- Pairwise disjointness of the doubled cutoff closed balls around `gridCenter3 m k`. -/
theorem pairwiseDisjoint_closedBall_two_densePerforationR (m : ℕ) :
    (univ : Set (gridIndex m)).PairwiseDisjoint
      fun k ↦ closedBall (gridCenter3 m k) (2 * densePerforationR m k) := by
  intro k₁ _ k₂ _ hne
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hdist := dist_gridCenter3_ge hne
  have hε := gridEps_pos m
  have hε_le := gridEps_le m
  have hr1 : 2 * densePerforationR m k₁ < gridEps m := by rw [densePerforationR_eq]; nlinarith
  have hr2 : 2 * densePerforationR m k₂ < gridEps m := by rw [densePerforationR_eq]; nlinarith
  have htri := dist_triangle (gridCenter3 m k₁) x (gridCenter3 m k₂)
  rw [dist_comm (gridCenter3 m k₁) x] at htri
  linarith [mem_closedBall.mp hx₁, mem_closedBall.mp hx₂]

private lemma denseCutoffFun_eq_single_or_zero (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (∃ k : gridIndex m, x ∈ closedBall (gridCenter3 m k) (2 * densePerforationR m k) ∧
      denseCutoffFun m x = denseCutoffBall m k x) ∨
    ((∀ k : gridIndex m, x ∉ closedBall (gridCenter3 m k) (2 * densePerforationR m k)) ∧
      denseCutoffFun m x = 0) := by
  by_cases hex : ∃ k : gridIndex m, x ∈ closedBall (gridCenter3 m k) (2 * densePerforationR m k)
  · rcases hex with ⟨k, hk⟩
    refine Or.inl ⟨k, hk, ?_⟩
    dsimp only [denseCutoffFun]
    refine Finset.sum_eq_single k (fun j _ hj ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ k) hm)
    exact denseCutoffBall_eq_zero m j (Set.disjoint_left.mp
      (pairwiseDisjoint_closedBall_two_densePerforationR m (mem_univ k) (mem_univ j) hj.symm) hk)
  · push Not at hex
    dsimp only [denseCutoffFun]
    exact Or.inr ⟨hex, Finset.sum_eq_zero fun k _ ↦ denseCutoffBall_eq_zero m k (hex k)⟩

/-- Pointwise `[0, 1]` bounds for `denseCutoffFun m`. -/
theorem denseCutoffFun_bounds (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ denseCutoffFun m x ∧ denseCutoffFun m x ≤ 1 := by
  rcases denseCutoffFun_eq_single_or_zero m x with ⟨k, _, heq⟩ | ⟨_, heq⟩
  · rw [heq]; exact denseCutoffBall_bounds m k x
  · rw [heq]; exact ⟨le_rfl, zero_le_one⟩

/-- `denseCutoffFun m` equals `1` on each perforation closed ball
`closedBall (gridCenter3 m k) (densePerforationR m k)`. -/
theorem denseCutoffFun_eq_one_of_mem_closedBall (m : ℕ) (k : gridIndex m)
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ closedBall (gridCenter3 m k) (densePerforationR m k)) :
    denseCutoffFun m x = 1 := by
  have hx2 : x ∈ closedBall (gridCenter3 m k) (2 * densePerforationR m k) :=
    closedBall_subset_closedBall (by linarith [densePerforationR_pos m k]) hx
  dsimp only [denseCutoffFun]
  rw [Finset.sum_eq_single k (fun j _ hj ↦ denseCutoffBall_eq_zero m j
    (Set.disjoint_left.mp (pairwiseDisjoint_closedBall_two_densePerforationR m
      (mem_univ k) (mem_univ j) hj.symm) hx2)) (fun hm ↦ absurd (Finset.mem_univ k) hm),
    denseCutoffBall_eq_one m k hx]

/-- `denseCutoffFun m` vanishes outside `ball 0 (3 / 2)`, hence on `Γ = S_2(0)`. -/
theorem denseCutoffFun_eq_zero_of_three_halves_le_norm (m : ℕ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : 3 / 2 ≤ ‖x‖) : denseCutoffFun m x = 0 := by
  dsimp only [denseCutoffFun]
  refine Finset.sum_eq_zero fun k _ ↦ denseCutoffBall_eq_zero m k fun hmem ↦ ?_
  have hc_norm : ‖gridCenter3 m k‖ = 1 := mem_sphere_zero_iff_norm.mp (gridCenter3_mem_sphere m k)
  have hdist : ‖x - gridCenter3 m k‖ ≤ 2 * (gridEps m) ^ 2 := by
    rw [← dist_eq_norm, ← densePerforationR_eq m k]; exact mem_closedBall.mp hmem
  have hε := gridEps_pos m
  have hε_le := gridEps_le m
  have hnorm_le : ‖x‖ ≤ ‖x - gridCenter3 m k‖ + ‖gridCenter3 m k‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - gridCenter3 m k) (gridCenter3 m k)
  nlinarith

private lemma denseCutoffFun_sq_le_sum_indicator (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    (denseCutoffFun m x) ^ 2 ≤
      ∑ k : gridIndex m,
        (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator
          (fun _ ↦ (1 : ℝ)) x := by
  let g : gridIndex m → ℝ := fun j ↦
    (closedBall (gridCenter3 m j) (2 * densePerforationR m j)).indicator (fun _ ↦ (1 : ℝ)) x
  change (denseCutoffFun m x) ^ 2 ≤ ∑ j : gridIndex m, g j
  rcases denseCutoffFun_eq_single_or_zero m x with ⟨k, hk, heq⟩ | ⟨_, heq⟩
  · have h01 := denseCutoffBall_bounds m k x
    have hsq1 : (denseCutoffBall m k x) ^ 2 ≤ 1 := by nlinarith
    have hmem : (1 : ℝ) = g k := (indicator_of_mem hk (fun _ ↦ (1 : ℝ))).symm
    have hle := Finset.single_le_sum (f := g)
      (fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x) (Finset.mem_univ k)
    rw [heq]
    linarith
  · rw [heq, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) x

private lemma norm_fderiv_denseCutoffFun_sq_le_sum_indicator (m : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (denseCutoffFun m) x‖ ^ 2 ≤
      ∑ k : gridIndex m,
        (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator
          (fun _ ↦ (cutoffConst3 / (gridEps m) ^ 2) ^ 2) x := by
  let A := (cutoffConst3 / (gridEps m) ^ 2) ^ 2
  let g : gridIndex m → ℝ := fun j ↦
    (closedBall (gridCenter3 m j) (2 * densePerforationR m j)).indicator (fun _ ↦ A) x
  change ‖fderiv ℝ (denseCutoffFun m) x‖ ^ 2 ≤ ∑ j : gridIndex m, g j
  have hfun : denseCutoffFun m = ∑ k : gridIndex m, denseCutoffBall m k := by
    ext y; dsimp only [denseCutoffFun]; rw [Finset.sum_apply]
  have hfd_sum : fderiv ℝ (denseCutoffFun m) x =
      ∑ k : gridIndex m, fderiv ℝ (denseCutoffBall m k) x := by
    have h1 := HasFDerivAt.sum fun k (_ : k ∈ (Finset.univ : Finset (gridIndex m))) ↦
      denseCutoffBall_hasFDerivAt m k x
    rw [← hfun] at h1
    rw [h1.fderiv]
    exact Finset.sum_congr rfl fun k _ ↦ (denseCutoffBall_hasFDerivAt m k x).fderiv.symm
  rw [hfd_sum]
  by_cases hex : ∃ k : gridIndex m, x ∈ closedBall (gridCenter3 m k) (2 * densePerforationR m k)
  · rcases hex with ⟨k, hk⟩
    have hsum_eq : ∑ j : gridIndex m, fderiv ℝ (denseCutoffBall m j) x =
        fderiv ℝ (denseCutoffBall m k) x :=
      Finset.sum_eq_single k (fun j _ hj ↦ denseCutoffBall_fderiv_eq_zero m j
        (Set.disjoint_left.mp (pairwiseDisjoint_closedBall_two_densePerforationR m
          (mem_univ k) (mem_univ j) hj.symm) hk))
        (fun hm ↦ absurd (Finset.mem_univ k) hm)
    have hbd := denseCutoffBall_norm_fderiv_le m k x
    rw [densePerforationR_eq] at hbd
    have hsq : ‖fderiv ℝ (denseCutoffBall m k) x‖ ^ 2 ≤ A :=
      (sq_le_sq₀ (norm_nonneg _) (div_nonneg cutoffConst3_nonneg (sq_nonneg _))).mpr hbd
    have hmem : A = g k := (indicator_of_mem hk (fun _ ↦ A)).symm
    have hle := Finset.single_le_sum (f := g)
      (fun j _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x) (Finset.mem_univ k)
    rw [hsum_eq]
    linarith
  · push Not at hex
    rw [Finset.sum_eq_zero fun j _ ↦ denseCutoffBall_fderiv_eq_zero m j (hex j),
      norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) x

private lemma integral_annulus3_le_of_le_sum_closedBall (m : ℕ) {A : ℝ} (hA : 0 ≤ A)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f)
    (hf_le : ∀ x, f x ≤ ∑ k : gridIndex m,
      (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator (fun _ ↦ A) x) :
    ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), f x ≤
      (8 / 27 : ℝ) * Real.pi * (gridEps m) ^ 4 * A := by
  let D := (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3)))
  have hε := gridEps_pos m
  have hint_ball : ∀ k : gridIndex m,
      Integrable ((closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator
        (fun _ ↦ A)) volume := fun k ↦
    (integrableOn_const (C := A) measure_closedBall_lt_top.ne).integrable_indicator
      isClosed_closedBall.measurableSet
  have hint_rhs : IntegrableOn
      (fun x ↦ ∑ k : gridIndex m,
        (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator (fun _ ↦ A) x) D :=
    integrable_finsetSum Finset.univ fun k _ ↦ (hint_ball k).restrict
  have hmono : ∫ x in D, f x ≤ ∫ x in D, ∑ k : gridIndex m,
      (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator (fun _ ↦ A) x :=
    setIntegral_mono_on (integrableOn_annulus3_of_cont hf) hint_rhs
      annulusDomain3.isOpen.measurableSet fun x _ ↦ hf_le x
  have hsum_eq : ∫ x in D, ∑ k : gridIndex m,
        (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator (fun _ ↦ A) x =
      ∑ k : gridIndex m, ∫ x in D,
        (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator (fun _ ↦ A) x :=
    integral_finsetSum Finset.univ fun k _ ↦ (hint_ball k).restrict
  have hterm : ∀ k : gridIndex m,
      ∫ x in D, (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator
          (fun _ ↦ A) x ≤
        (32 / 3 : ℝ) * Real.pi * (gridEps m) ^ 6 * A := fun k ↦ by
    have hle : ∫ x in D, (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator
          (fun _ ↦ A) x ≤
        ∫ x, (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator
          (fun _ ↦ A) x :=
      setIntegral_le_integral (hint_ball k) (ae_of_all _ fun x ↦ indicator_nonneg (fun _ _ ↦ hA) x)
    have hr_nn : 0 ≤ 2 * densePerforationR m k := by linarith [densePerforationR_pos m k]
    refine hle.trans_eq ?_
    rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, smul_eq_mul,
      measureReal_def, EuclideanSpace.volume_closedBall_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_nn, ENNReal.toReal_ofReal (by positivity),
      densePerforationR_eq]
    ring
  calc ∫ x in D, f x
      ≤ ∑ k : gridIndex m, ∫ x in D,
          (closedBall (gridCenter3 m k) (2 * densePerforationR m k)).indicator (fun _ ↦ A) x :=
        hmono.trans_eq hsum_eq
    _ ≤ ∑ _k : gridIndex m, (32 / 3 : ℝ) * Real.pi * (gridEps m) ^ 6 * A :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ((Fintype.card (gridIndex m) : ℝ) * (gridEps m) ^ 2) *
          (32 / 3 : ℝ) * Real.pi * (gridEps m) ^ 4 * A := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    _ = (8 / 27 : ℝ) * Real.pi * (gridEps m) ^ 4 * A := by
        rw [card_gridIndex_mul_gridEps_sq m]; ring

/-- Sobolev element `u_m ∈ W^{1,2}(annulusDomain3)` induced by `denseCutoffFun m`. -/
def denseCutoffW1p (m : ℕ) : W1p volume annulusDomain3 2 :=
  sobolevOfContDiff annulusDomain3_lipschitz (contDiff_denseCutoffFun m)

/-- Definitional unfolding of `denseCutoffW1p`. -/
theorem denseCutoffW1p_def (m : ℕ) :
    denseCutoffW1p m =
      sobolevOfContDiff annulusDomain3_lipschitz (contDiff_denseCutoffFun m) := by
  dsimp only [denseCutoffW1p]

/-- Almost-everywhere `[0, 1]` bounds on `annulusDomain3` for `denseCutoffW1p m`. -/
theorem denseCutoffW1p_bounds (m : ℕ) :
    ∀ᵐ x ∂volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
      0 ≤ W1p.value (denseCutoffW1p m) x ∧ W1p.value (denseCutoffW1p m) x ≤ 1 := by
  rw [denseCutoffW1p_def]
  filter_upwards [value_sobolevOfContDiff_ae annulusDomain3_lipschitz (contDiff_denseCutoffFun m)]
    with x hx
  rw [hx]
  exact denseCutoffFun_bounds m x

/-- Nonnegativity of `denseCutoffW1p m` expressed as vanishing of `W1p.negPart`. -/
theorem negPart_denseCutoffW1p (m : ℕ) :
    W1p.negPart ENNReal.ofNat_ne_top (denseCutoffW1p m) = 0 := by
  refine W1p.ext_value (Lp.ext ?_)
  have h0 : W1p.value (0 : W1p volume annulusDomain3 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
  filter_upwards [W1p.value_negPart_ae ENNReal.ofNat_ne_top (denseCutoffW1p m),
    denseCutoffW1p_bounds m,
    Lp.coeFn_zero ℝ 2 (volume.restrict (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))))]
    with x hneg hbd hz
  rw [hneg, h0, hz, Pi.zero_apply, max_eq_right (neg_nonpos.mpr hbd.1)]

private lemma denseCutoffW1p_mem_dirichletOuter (m : ℕ) :
    denseCutoffW1p m -
        sobolevOfContDiff annulusDomain3_lipschitz (contDiff_const (c := (0 : ℝ))) ∈
      scalarMixedDirichletSubmodule (by decide) annulusDomain3_lipschitz (sphere 0 2) := by
  let D := annulusDomain3
  let hD := annulusDomain3_lipschitz
  let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
  let σ := euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3)))
  have hzero :
      sobolevOfContDiff hD (contDiff_const (c := (0 : ℝ))) = (0 : W1p volume D 2) := by
    refine W1p.ext_value (Lp.ext ?_)
    have h0 : W1p.value (0 : W1p volume D 2) = 0 := by rw [← W1p.valueL_apply, map_zero]
    filter_upwards [value_sobolevOfContDiff_ae hD (contDiff_const (c := (0 : ℝ))),
      Lp.coeFn_zero ℝ 2 (volume.restrict (D : Set (EuclideanSpace ℝ (Fin 3))))] with x hx hz
    rw [hx, h0, hz, Pi.zero_apply]
  rw [hzero, sub_zero, mem_scalarMixedDirichletSubmodule_iff, denseCutoffW1p_def]
  refine Lp.ext ?_
  filter_upwards [partialBoundaryTraceL_ae_eq (by decide) hD Γ
      (sobolevOfContDiff hD (contDiff_denseCutoffFun m)),
    ae_restrict_of_ae (frontierTraceEuclidL_sobolevOfContDiff_ae (by decide) hD
      (contDiff_denseCutoffFun m)),
    ae_restrict_mem (isClosed_sphere (x := (0 : EuclideanSpace ℝ (Fin 3))) (ε := 2)).measurableSet,
    Lp.coeFn_zero ℝ 2 (σ.restrict Γ)] with x hpa htr hxΓ hz
  have hnx : 3 / 2 ≤ ‖x‖ := by rw [mem_sphere_zero_iff_norm.mp hxΓ]; norm_num
  rw [hpa, htr, denseCutoffFun_eq_zero_of_three_halves_le_norm m hnx, hz, Pi.zero_apply]

/-- `denseCutoffW1p m` belongs to the interior perforation admissible set `K^{int}_m`. -/
theorem denseCutoffW1p_mem_interiorObstacle (m : ℕ) :
    denseCutoffW1p m ∈
      interiorObstacleAdmissibleSet (by decide) annulusDomain3_lipschitz (sphere 0 2)
        (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const
        (interiorPerforationSet annulusDomain3 (gridCenter3 m) (densePerforationR m)) := by
  rw [mem_interiorObstacleAdmissibleSet_iff, mem_homogenizedAdmissibleSet_iff]
  refine ⟨denseCutoffW1p_mem_dirichletOuter m, ?_⟩
  rw [denseCutoffW1p_def]
  filter_upwards [value_sobolevOfContDiff_ae annulusDomain3_lipschitz (contDiff_denseCutoffFun m)]
    with x hx hxT
  rw [interiorPerforationSet_def, mem_inter_iff, mem_iUnion] at hxT
  rcases hxT.1 with ⟨k, hk⟩
  rw [hx, denseCutoffFun_eq_one_of_mem_closedBall m k (ball_subset_closedBall hk)]

/-- `denseCutoffW1p m` belongs to the boundary perforation admissible set `K_m`. -/
theorem denseCutoffW1p_mem_obstacle (m : ℕ) :
    denseCutoffW1p m ∈
      obstacleAdmissibleSet (by decide) annulusDomain3_lipschitz (sphere 0 2)
        (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const
        (boundaryPerforationSet (sphere 0 1) (gridCenter3 m) (densePerforationR m)) :=
  interiorObstacleAdmissibleSet_subset_obstacleAdmissibleSet (by decide) annulusDomain3_lipschitz
    (sphere 0 2) (fun _ ↦ 0) (fun _ ↦ 1) contDiff_const contDiff_const
    (U := ⋃ k : gridIndex m, ball (gridCenter3 m k) (densePerforationR m k))
    (isOpen_iUnion fun _ ↦ isOpen_ball) (by rw [interiorPerforationSet_def])
    (by rw [boundaryPerforationSet_def]; exact inter_subset_left)
    (denseCutoffW1p_mem_interiorObstacle m)

private lemma norm_value_denseCutoffW1p_sq_le (m : ℕ) :
    ‖W1p.value (denseCutoffW1p m)‖ ^ 2 ≤ (8 / 27 : ℝ) * Real.pi * (gridEps m) ^ 4 := by
  have heq : ‖W1p.value (denseCutoffW1p m)‖ ^ 2 =
      ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))), (denseCutoffFun m x) ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq, denseCutoffW1p_def]
    refine integral_congr_ae ?_
    filter_upwards [value_sobolevOfContDiff_ae annulusDomain3_lipschitz
      (contDiff_denseCutoffFun m)] with x hx
    rw [hx]
  rw [heq]
  exact (integral_annulus3_le_of_le_sum_closedBall m zero_le_one
    (f := fun x ↦ (denseCutoffFun m x) ^ 2) ((contDiff_denseCutoffFun m).continuous.pow 2)
    (denseCutoffFun_sq_le_sum_indicator m)).trans_eq (mul_one _)

/-- Strong `L²` convergence `W1p.value (denseCutoffW1p m) → 0`. -/
theorem tendsto_value_denseCutoffW1p :
    Tendsto (fun m ↦ W1p.value (denseCutoffW1p m)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_lim : Tendsto (fun m ↦ ‖W1p.value (denseCutoffW1p m)‖ ^ 2) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun m ↦ (8 / 27 : ℝ) * Real.pi * (gridEps m) ^ 4) atTop (𝓝 0) := by
      simpa only [zero_pow (by decide : 4 ≠ 0), mul_zero] using
        ((tendsto_gridEps_zero.pow 4).const_mul ((8 / 27 : ℝ) * Real.pi))
    exact squeeze_zero (fun m ↦ sq_nonneg ‖W1p.value (denseCutoffW1p m)‖)
      norm_value_denseCutoffW1p_sq_le hrhs
  have hnorm_lim : Tendsto (fun m ↦ ‖W1p.value (denseCutoffW1p m)‖) atTop (𝓝 0) := by
    have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hrt
    exact hrt.congr fun m ↦ Real.sqrt_sq (norm_nonneg (W1p.value (denseCutoffW1p m)))
  simpa only [sub_zero] using hnorm_lim

/-- Uniform `W^{1,2}(annulusDomain3)` norm boundedness of `denseCutoffW1p`. -/
theorem isBounded_range_denseCutoffW1p : IsBounded (range denseCutoffW1p) := by
  let C₂ : ℝ := (8 / 27 : ℝ) * Real.pi * (1 / 24 : ℝ) ^ 4 +
    (8 / 27 : ℝ) * Real.pi * cutoffConst3 ^ 2
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt C₂, ?_⟩
  rintro _ ⟨m, rfl⟩
  refine Real.le_sqrt_of_sq_le ?_
  have hgrad_sq :
      ‖W1p.gradient (denseCutoffW1p m)‖ ^ 2 ≤ (8 / 27 : ℝ) * Real.pi * cutoffConst3 ^ 2 := by
    let A := (cutoffConst3 / (gridEps m) ^ 2) ^ 2
    have heq : ‖W1p.gradient (denseCutoffW1p m)‖ ^ 2 =
        ∫ x in (annulusDomain3 : Set (EuclideanSpace ℝ (Fin 3))),
          ‖fderiv ℝ (denseCutoffFun m) x‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq, denseCutoffW1p_def]
      refine integral_congr_ae ?_
      filter_upwards [gradient_sobolevOfContDiff_ae annulusDomain3_lipschitz
        (contDiff_denseCutoffFun m)] with x hx
      rw [hx, TauCeti.norm_gradient_eq_norm_fderiv]
    rw [heq]
    refine (integral_annulus3_le_of_le_sum_closedBall m (sq_nonneg _)
      ((continuous_pow 2).comp ((contDiff_denseCutoffFun m).continuous_fderiv (by simp)).norm)
      (norm_fderiv_denseCutoffFun_sq_le_sum_indicator m)).trans_eq ?_
    have hε_ne : gridEps m ≠ 0 := (gridEps_pos m).ne'
    field_simp [hε_ne]
  have hval_sq : ‖W1p.value (denseCutoffW1p m)‖ ^ 2 ≤ (8 / 27 : ℝ) * Real.pi * (1 / 24 : ℝ) ^ 4 :=
    (norm_value_denseCutoffW1p_sq_le m).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gridEps_pos m).le (gridEps_le m) 4)
        (by positivity))
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  exact add_le_add hval_sq hgrad_sq

/-- Weak convergence `denseCutoffW1p m ⇀ 0` in `W^{1,2}(annulusDomain3)`. -/
theorem tendsto_toWeakSpace_denseCutoffW1p :
    Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume annulusDomain3 2) (denseCutoffW1p m))
      atTop (𝓝 (toWeakSpace ℝ (W1p volume annulusDomain3 2) 0)) := by
  refine EllipticPDE.tendsto_toWeakSpace_of_bounded_of_tendsto_valueL
    isBounded_range_denseCutoffW1p ?_
  have h0 : W1p.value (0 : W1p volume annulusDomain3 2) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  rw [h0]
  exact tendsto_value_denseCutoffW1p

/-- Combined standing-hypothesis and compatible-cutoff summary on `annulusDomain3`:
the dense spherical-cap grid satisfies all geometric and regularity assumptions, the microscopic
densities `denseMuEps m` converge strongly in `(W^{1,2}(annulusDomain3))^*` to the strictly
positive surface measure `limitSurfaceDual` and to `0` in `H^{-1}(annulusDomain3)`, and the
smooth cutoff sequence `denseCutoffW1p m` lies in `K^{int}_m ∩ K_m`, satisfies `u_m ≥ 0`
(`W1p.negPart = 0`), and converges weakly to `0` in `W^{1,2}(annulusDomain3)`. -/
theorem compatibleDensePerforationLimit :
    let D := annulusDomain3
    let hD := annulusDomain3_lipschitz
    let Γ : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 2
    let Sigma : Set (EuclideanSpace ℝ (Fin 3)) := sphere 0 1
    let γ : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 0
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let hψ : ContDiff ℝ ∞ ψ := contDiff_const
    IsSeparatedBoundaryPartition 1 (3 / 4 : ℝ) (D : Set (EuclideanSpace ℝ (Fin 3))) Γ Sigma ∧
    IsPreconnected (D : Set (EuclideanSpace ℝ (Fin 3))) ∧
    0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Γ ∧
    0 < euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) Sigma ∧
    IsUniformlyPositiveSymmetricOn (D : Set (EuclideanSpace ℝ (Fin 3))) γ 1 1 ∧
    (∀ m, 0 < gridEps m) ∧ Tendsto gridEps atTop (𝓝 0) ∧
    (∀ m k, gridCenter3 m k ∈ Sigma) ∧
    (∀ m ⦃k₁ k₂ : gridIndex m⦄, k₁ ≠ k₂ →
      2 * gridEps m ≤ dist (gridCenter3 m k₁) (gridCenter3 m k₂)) ∧
    (∀ i, |denseCtilde i| ≤ 1) ∧
    (∀ m, (interiorPerforationSet D (gridCenter3 m) (densePerforationR m)).Nonempty ∧
      (boundaryPerforationSet Sigma (gridCenter3 m) (densePerforationR m)).Nonempty) ∧
    (∀ m, denseCutoffW1p m ∈ interiorObstacleAdmissibleSet (by decide) hD Γ ψ φ hψ
      (interiorPerforationSet D (gridCenter3 m) (densePerforationR m))) ∧
    (∀ m, denseCutoffW1p m ∈ obstacleAdmissibleSet (by decide) hD Γ ψ φ hψ
      (boundaryPerforationSet Sigma (gridCenter3 m) (densePerforationR m))) ∧
    (∀ m, W1p.negPart ENNReal.ofNat_ne_top (denseCutoffW1p m) = 0) ∧
    Tendsto (fun m ↦ toWeakSpace ℝ (W1p volume D 2) (denseCutoffW1p m)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume D 2) 0)) ∧
    Tendsto (fun m ↦ ‖denseDualSeq m - limitSurfaceDual‖) atTop (𝓝 0) ∧
    Tendsto (fun m ↦ ‖(denseDualSeq m).comp (w1p0Submodule volume D 2).subtypeL‖)
      atTop (𝓝 0) ∧
    0 < ∫ x in Sigma, limitDensity x
      ∂euclideanSurfaceMeasure (D : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro D hD Γ Sigma γ ψ φ hψ
  refine ⟨annulusDomain3_partition_threeFourths,
    isPreconnected_annulus (by decide) 0 zero_lt_one (by norm_num),
    annulusDomain3_outer_pos, annulusDomain3_inner_pos, isUniformlyPositiveSymmetricOn_id3,
    gridEps_pos, tendsto_gridEps_zero, gridCenter3_mem_sphere,
    fun _ _ _ hne ↦ dist_gridCenter3_ge hne,
    fun i ↦ by rw [denseCtilde_def]; split_ifs <;> norm_num,
    fun m ↦ ?_,
    denseCutoffW1p_mem_interiorObstacle, denseCutoffW1p_mem_obstacle, negPart_denseCutoffW1p,
    tendsto_toWeakSpace_denseCutoffW1p, denseDualSeq_sub_limitSurfaceDual_norm_tendsto,
    denseDualSeq_comp_w1p0_norm_tendsto, integral_limitDensity_pos⟩
  let k₀ : gridIndex m := (⟨0, gridN_pos m⟩, ⟨0, gridN_pos m⟩)
  let r₀ := densePerforationR m k₀
  have hr₀_pos : 0 < r₀ := densePerforationR_pos m k₀
  have hr₀_lt : r₀ < 1 := by
    dsimp only [r₀]; rw [densePerforationR_eq]
    have hε := gridEps_pos m; have hε_le := gridEps_le m; nlinarith
  let y := (1 + r₀ / 2) • gridCenter3 m k₀
  have hc_norm : ‖gridCenter3 m k₀‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (gridCenter3_mem_sphere m k₀)
  refine ⟨⟨y, ?_⟩, ⟨gridCenter3 m k₀, ?_⟩⟩
  · rw [interiorPerforationSet_def, mem_inter_iff, mem_iUnion]
    refine ⟨⟨k₀, ?_⟩, ?_⟩
    · rw [mem_ball, dist_eq_norm, show y - gridCenter3 m k₀ = (r₀ / 2) • gridCenter3 m k₀ by
          dsimp only [y]; rw [add_smul, one_smul, add_sub_cancel_left],
        norm_smul, Real.norm_of_nonneg (by positivity), hc_norm, mul_one]
      exact half_lt_self hr₀_pos
    · rw [annulusDomain3_def, Set.mem_sdiff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_le]
      dsimp only [y]
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hc_norm, mul_one]
      exact ⟨by linarith, by linarith⟩
  · rw [boundaryPerforationSet_def, mem_inter_iff, mem_iUnion]
    exact ⟨⟨k₀, mem_ball_self hr₀_pos⟩, gridCenter3_mem_sphere m k₀⟩

end CompatibleCutoffSequence

end Papers.arxiv_2104_06877
