module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Olaf Steinbach, Carolina Urzúa-Torres, and Marco Zank, "Towards coercive boundary element methods
for the wave equation", arXiv:2106.01646 (v1), https://arxiv.org/abs/2106.01646. Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2106_01646.DirectBEM

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 5 Numerical Benchmark Solutions (`u_1` and `u_2`)

This module formalizes the two analytical benchmark solutions on `\Omega = (0, 3)` (`L = 3`) and
`(0, 6)` (`T = 6`) from Section 5 (`lines 1026–1108`) of Steinbach, Urzúa-Torres, and Zank
(`arXiv:2106.01646v1`), under standard Lean axioms:

1. **Smooth solution `u_1`** (`paper.tex:1032–1043`): `C^2` regularity, homogeneous 1D wave PDE
   and zero initial conditions, direct BIE `` and variational identification,
   `w_1 \in H^1(\Sigma)` (`0 < ‖w_1‖`), and linear `O(h)` convergence via `galerkinBEM_l2_error`
   on uniform meshes `N₀ = N_L = 2^{\ell + 1}`.
2. **Singular solution `u_2`** (`paper.tex:1071–1083`): piecewise-`C^\infty` wave PDE away from
   the characteristic lines `t - x \in \mathbb{N}`, zero initial conditions, direct BIE and
   variational identification via FTC across integer kinks, uniform `O(k^{-1})` Neumann cosine
   decay via integration by parts yielding `w_2 \in H^s(\Sigma)` (`0 < ‖w_2‖`) for all
   `s \in [0, 1 / 2)`, and reduced `O(h^s)` convergence via `galerkinBEM_l2_error`.
3. **Direct Galerkin BEM & linear system instantiation**: well-posedness and invertibility of
   `` and `` on both benchmark problems.

## Main declarations

* `Papers.arxiv_2106_01646.benchmarkMesh`,
  `Papers.arxiv_2106_01646.benchmarkMesh_maxMeshSize`: uniform Section 5 meshes with
  `N₀ = N_L = 2^{\ell + 1}` and `h = 3 / 2^\ell`.
* `Papers.arxiv_2106_01646.u1`, `Papers.arxiv_2106_01646.contDiff_u1`,
  `Papers.arxiv_2106_01646.u1_wave_eq`, `Papers.arxiv_2106_01646.u1FluxHs1`,
  `Papers.arxiv_2106_01646.variationalSolution_u1`,
  `Papers.arxiv_2106_01646.u1_galerkinBEM_l2_error`: smooth `H^1(\Sigma)` benchmark and
  `O(h)` error bound.
* `Papers.arxiv_2106_01646.u2`, `Papers.arxiv_2106_01646.u2_wave_eq_of_Ioo`,
  `Papers.arxiv_2106_01646.variationalSolution_u2`,
  `Papers.arxiv_2106_01646.u2FluxL2_mem_hsSigma`,
  `Papers.arxiv_2106_01646.u2_galerkinBEM_l2_error`: singular `H^s(\Sigma)` (`s < 1 / 2`)
  benchmark and `O(h^s)` error bound.

## Source correspondence

* `paper.tex`, Section 5 (`lines 1026–1108`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real InnerProductSpace Interval Topology

namespace Papers.arxiv_2106_01646

/-! ### 1. Section 5 Benchmark Geometry and Uniform Meshes -/

section BenchmarkGeometry

/-- Positivity of the spatial length `L = 3` for the Section 5 benchmarks. -/
theorem benchL_pos : (0 : ℝ) < 3 := by norm_num

/-- Positivity of the final time `T = 6` for the Section 5 benchmarks. -/
theorem benchT_pos : (0 : ℝ) < 6 := by norm_num

private lemma sin_sq_bench :
    Real.sin (Real.pi / (2 * ((numTimeSlices 6 3 : ℝ) + 1))) ^ 2 = 1 / 4 := by
  have hn2 : numTimeSlices 6 3 = 2 := by rw [numTimeSlices_def]; norm_num
  rw [hn2]
  norm_num [show Real.pi / (2 * (((2 : ℕ) : ℝ) + 1)) = Real.pi / 6 by push_cast; ring]

private lemma bench_error_factor_eq :
    2 + Real.sqrt (8 / 1) *
        (4 + 4 / Real.sin (Real.pi / (2 * ((numTimeSlices 6 3 : ℝ) + 1))) ^ 2) =
      2 + Real.sqrt 8 * 20 := by
  rw [sin_sq_bench, div_one]
  norm_num

/-- Uniform Section 5 time-interval mesh on `(0, 6)` with `N = 2^{\ell + 1}` boundary elements
(`paper.tex:1027–1030`). -/
def benchmarkMesh (ℓ : ℕ) : TimeIntervalMesh 6 (2 ^ (ℓ + 1)) :=
  uniformTimeMesh benchT_pos (2 ^ (ℓ + 1)) (by positivity)

/-- Maximal mesh size `h = 6 / 2^{\ell + 1} = 3 / 2^\ell` of `benchmarkMesh ℓ`. -/
@[simp]
theorem benchmarkMesh_maxMeshSize (ℓ : ℕ) :
    (benchmarkMesh ℓ).maxMeshSize ((benchmarkMesh ℓ).numElem_pos benchT_pos) =
      3 / (2 : ℝ) ^ ℓ := by
  simp only [benchmarkMesh, uniformTimeMesh_maxMeshSize, Nat.cast_pow, Nat.cast_ofNat]
  rw [pow_succ']
  ring

/-- Global quasi-uniformity (`c_{\mathrm{qu}} = 1`) of `(benchmarkMesh ℓ, benchmarkMesh ℓ)`. -/
theorem isQuasiUniformSigmaMesh_benchmarkMesh (ℓ : ℕ) :
    IsQuasiUniformSigmaMesh benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ) 1 :=
  isQuasiUniformSigmaMesh_uniform benchT_pos (2 ^ (ℓ + 1)) (by positivity)

end BenchmarkGeometry

/-! ### 2. Smooth Benchmark Solution `u_1` (`paper.tex:1032–1043`) -/

section SmoothExample

private def p1 (r : ℝ) : ℝ := -(1 / 2 : ℝ) * r ^ 3 * (r - 2) ^ 3
private def dp1 (r : ℝ) : ℝ := -3 * r ^ 2 * (r - 2) ^ 2 * (r - 1)
private def ddp1 (r : ℝ) : ℝ := -3 * r * (r - 2) * (5 * r ^ 2 - 10 * r + 4)

private lemma hasDerivAt_p1 (r : ℝ) : HasDerivAt p1 (dp1 r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * r ^ 2) r := by
    simpa using (hasDerivAt_id' r).fun_pow 3
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - 2) ^ 3) (3 * (r - 2) ^ 2) r := by
    simpa using ((hasDerivAt_id' r).sub_const 2).fun_pow 3
  exact ((h1.const_mul (-(1 / 2 : ℝ))).fun_mul h2).congr_deriv (by dsimp only [dp1]; ring)

private lemma hasDerivAt_dp1 (r : ℝ) : HasDerivAt dp1 (ddp1 r) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_id' r).fun_pow 2
  have h2 : HasDerivAt (fun s : ℝ ↦ (s - 2) ^ 2) (2 * (r - 2)) r := by
    simpa using ((hasDerivAt_id' r).sub_const 2).fun_pow 2
  have h3 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 r := (hasDerivAt_id' r).sub_const 1
  exact (((h1.const_mul (-3 : ℝ)).fun_mul h2).fun_mul h3).congr_deriv (by dsimp only [ddp1]; ring)

private lemma continuous_cutoff_0_2 {f : ℝ → ℝ} (hf : Continuous f) (hf0 : f 0 = 0)
    (hf2 : f 2 = 0) : Continuous (fun r : ℝ ↦ if 0 ≤ r ∧ r ≤ 2 then f r else 0) := by
  have hfn : (fun r : ℝ ↦ if 0 ≤ r ∧ r ≤ 2 then f r else 0) =
      fun r : ℝ ↦ if r ≤ 2 then (if 0 ≤ r then f r else 0) else 0 := by
    ext r
    by_cases h0 : 0 ≤ r <;> by_cases h2 : r ≤ 2 <;> simp [h0, h2]
  rw [hfn]
  have hc0 : Continuous (fun r : ℝ ↦ if 0 ≤ r then f r else 0) :=
    Continuous.if_le hf continuous_const continuous_const continuous_id fun r hr ↦ by
      rw [← hr, hf0]
  refine Continuous.if_le hc0 continuous_const continuous_id continuous_const fun r hr ↦ ?_
  rw [hr]
  simp [hf2]

private lemma hasDerivAt_cutoff_0_2 {f f' : ℝ → ℝ} (hf : ∀ r, HasDerivAt f (f' r) r)
    (hf0 : f 0 = 0) (hf2 : f 2 = 0) (hf'0 : f' 0 = 0) (hf'2 : f' 2 = 0) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if 0 ≤ s ∧ s ≤ 2 then f s else 0)
      (if 0 ≤ r ∧ r ≤ 2 then f' r else 0) r := by
  let fc : ℝ → ℝ := fun s ↦ if 0 ≤ s ∧ s ≤ 2 then f s else 0
  change HasDerivAt fc (if 0 ≤ r ∧ r ≤ 2 then f' r else 0) r
  have hbd : ∀ x : ℝ, ‖fc x‖ ≤ ‖f x‖ := fun x ↦ by
    dsimp only [fc]
    split_ifs <;> simp
  rcases lt_trichotomy r 0 with hr0 | rfl | hr0
  · simp only [not_le.mpr hr0, false_and, ↓reduceIte]
    refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hr0] with s hs
    simp [fc, not_le.mpr hs]
  · simp only [le_rfl, show (0 : ℝ) ≤ 2 by norm_num, and_self, ↓reduceIte, hf'0]
    rw [hasDerivAt_iff_tendsto]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun x' ↦
      ?_) (hasDerivAt_iff_tendsto.mp (hf 0))
    have hfc0 : fc 0 = 0 := by simp [fc, hf0]
    simpa only [fc, hfc0, hf0, hf'0, sub_zero, smul_zero] using
      mul_le_mul_of_nonneg_left (hbd x') (inv_nonneg.mpr (norm_nonneg (x' - 0)))
  · rcases lt_trichotomy r 2 with hr2 | rfl | hr2
    · simp only [hr0.le, hr2.le, and_self, ↓reduceIte]
      refine (hf r).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hr0 hr2] with s hs
      simp [fc, hs.1.le, hs.2.le]
    · simp only [show (0 : ℝ) ≤ 2 by norm_num, le_rfl, and_self, ↓reduceIte, hf'2]
      rw [hasDerivAt_iff_tendsto]
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity)
        (Eventually.of_forall fun x' ↦ ?_) (hasDerivAt_iff_tendsto.mp (hf 2))
      have hfc2 : fc 2 = 0 := by simp [fc, hf2]
      simpa only [hfc2, hf2, hf'2, sub_zero, smul_zero] using
        mul_le_mul_of_nonneg_left (hbd x') (inv_nonneg.mpr (norm_nonneg (x' - 2)))
    · simp only [not_le.mpr hr2, and_false, ↓reduceIte]
      refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hr2] with s hs
      simp [fc, not_le.mpr hs]

/-- Characteristic profile `\varphi_1(r) = -\frac{1}{2} r^3 (r - 2)^3` on `[0, 2]` and `0`
elsewhere, defining `u_1(x, t) = \varphi_1(t - x)`. -/
def phi1 (r : ℝ) : ℝ :=
  if 0 ≤ r ∧ r ≤ 2 then -(1 / 2 : ℝ) * r ^ 3 * (r - 2) ^ 3 else 0

private def phi1' (r : ℝ) : ℝ := if 0 ≤ r ∧ r ≤ 2 then dp1 r else 0
private def phi1'' (r : ℝ) : ℝ := if 0 ≤ r ∧ r ≤ 2 then ddp1 r else 0

private lemma phi1_eq_cutoff : phi1 = fun r ↦ if 0 ≤ r ∧ r ≤ 2 then p1 r else 0 := rfl

private lemma hasDerivAt_phi1 (r : ℝ) : HasDerivAt phi1 (phi1' r) r := by
  rw [phi1_eq_cutoff]
  exact hasDerivAt_cutoff_0_2 hasDerivAt_p1 (by norm_num [p1]) (by norm_num [p1])
    (by norm_num [dp1]) (by norm_num [dp1]) r

private lemma hasDerivAt_phi1' (r : ℝ) : HasDerivAt phi1' (phi1'' r) r :=
  hasDerivAt_cutoff_0_2 hasDerivAt_dp1 (by norm_num [dp1]) (by norm_num [dp1])
    (by norm_num [ddp1]) (by norm_num [ddp1]) r

private lemma deriv_phi1 : deriv phi1 = phi1' := funext fun r ↦ (hasDerivAt_phi1 r).deriv
private lemma deriv_phi1' : deriv phi1' = phi1'' := funext fun r ↦ (hasDerivAt_phi1' r).deriv

private lemma continuous_phi1'' : Continuous phi1'' :=
  continuous_cutoff_0_2
    (by change Continuous (fun r : ℝ ↦ -3 * r * (r - 2) * (5 * r ^ 2 - 10 * r + 4)); fun_prop)
    (by norm_num [ddp1]) (by norm_num [ddp1])

private lemma contDiff_phi1' : ContDiff ℝ 1 phi1' := by
  rw [contDiff_one_iff_deriv, deriv_phi1']
  exact ⟨fun r ↦ (hasDerivAt_phi1' r).differentiableAt, continuous_phi1''⟩

private lemma contDiff_phi1 : ContDiff ℝ 2 phi1 := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv, deriv_phi1]
  exact ⟨fun r ↦ (hasDerivAt_phi1 r).differentiableAt, fun h ↦ by simp at h, contDiff_phi1'⟩

/-- First Section 5 benchmark solution (`paper.tex:1032–1039`):
`u_1(x, t) = \frac{1}{2} (t - x - 2)^3 (x - t)^3` for `x \le t \le 2 + x` and `0` otherwise. -/
def u1 (x t : ℝ) : ℝ :=
  if x ≤ t ∧ t ≤ 2 + x then (1 / 2 : ℝ) * (t - x - 2) ^ 3 * (x - t) ^ 3 else 0

/-- Representation `u_1(x, t) = \varphi_1(t - x)`. -/
theorem u1_eq_phi1 (x t : ℝ) : u1 x t = phi1 (t - x) := by
  dsimp only [u1, phi1]
  have hiff : (x ≤ t ∧ t ≤ 2 + x) ↔ (0 ≤ t - x ∧ t - x ≤ 2) := by
    constructor <;> intro h <;> constructor <;> linarith
  by_cases h1 : x ≤ t ∧ t ≤ 2 + x
  · have h2 : 0 ≤ t - x ∧ t - x ≤ 2 := hiff.mp h1
    simp only [h1, h2]
    ring
  · have h2 : ¬ (0 ≤ t - x ∧ t - x ≤ 2) := fun h ↦ h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte]

/-- Regularity `u_1 \in C^2(\mathbb{R}^2)`. -/
theorem contDiff_u1 : ContDiff ℝ 2 (Function.uncurry u1) := by
  have hfn : Function.uncurry u1 = fun p : ℝ × ℝ ↦ phi1 (p.2 - p.1) :=
    funext fun p ↦ u1_eq_phi1 p.1 p.2
  rw [hfn]
  exact contDiff_phi1.comp (contDiff_snd.sub contDiff_fst)

private lemma deriv_u1_time (x t : ℝ) : deriv (fun τ ↦ u1 x τ) t = phi1' (t - x) := by
  rw [show (fun τ ↦ u1 x τ) = fun τ ↦ phi1 (τ - x) from funext fun τ ↦ u1_eq_phi1 x τ]
  exact (((hasDerivAt_phi1 (t - x)).comp t ((hasDerivAt_id t).sub_const x)).congr_deriv
    (by ring)).deriv

private lemma deriv_u1_space (x t : ℝ) : deriv (fun ξ ↦ u1 ξ t) x = -phi1' (t - x) := by
  rw [show (fun ξ ↦ u1 ξ t) = fun ξ ↦ phi1 (t - ξ) from funext fun ξ ↦ u1_eq_phi1 ξ t]
  exact (((hasDerivAt_phi1 (t - x)).comp x
    ((hasDerivAt_const x t).sub (hasDerivAt_id x))).congr_deriv (by ring)).deriv

/-- Homogeneous 1D wave PDE `\partial_{tt} u_1 - \partial_{xx} u_1 = 0` everywhere on
`\mathbb{R}^2`. -/
theorem u1_wave_eq (x t : ℝ) :
    deriv (deriv (fun τ ↦ u1 x τ)) t - deriv (deriv (fun ξ ↦ u1 ξ t)) x = 0 := by
  have ht : deriv (deriv (fun τ ↦ u1 x τ)) t = phi1'' (t - x) := by
    rw [show deriv (fun τ ↦ u1 x τ) = fun τ ↦ phi1' (τ - x) from funext (deriv_u1_time x)]
    exact (((hasDerivAt_phi1' (t - x)).comp t ((hasDerivAt_id t).sub_const x)).congr_deriv
      (by ring)).deriv
  have hx : deriv (deriv (fun ξ ↦ u1 ξ t)) x = phi1'' (t - x) := by
    rw [show deriv (fun ξ ↦ u1 ξ t) = fun ξ ↦ -phi1' (t - ξ) from funext fun ξ ↦ deriv_u1_space ξ t]
    exact ((((hasDerivAt_phi1' (t - x)).comp x
      ((hasDerivAt_const x t).sub (hasDerivAt_id x))).neg).congr_deriv (by ring)).deriv
  rw [ht, hx, sub_self]

/-- Homogeneous initial value `u_1(x, 0) = 0` for `x > 0`. -/
theorem u1_initial_val {x : ℝ} (hx : 0 < x) : u1 x 0 = 0 := by
  rw [u1_eq_phi1, zero_sub, phi1, ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith]

/-- Homogeneous initial time derivative `\partial_t u_1(x, 0) = 0` for `x > 0`. -/
theorem u1_initial_deriv {x : ℝ} (hx : 0 < x) : deriv (fun τ ↦ u1 x τ) 0 = 0 := by
  rw [deriv_u1_time, zero_sub, phi1', ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith]

/-- Boundary Dirichlet datum `g_1 \in H^1_{0,}(\Sigma)` for `u_1` on `(0, 3) \times (0, 6)`. -/
def u1DirichletH1 : H1LeftZeroSigma benchT_pos :=
  let g₀_cd : ContDiff ℝ 1 (fun s : ℝ ↦ u1 0 s) :=
    (contDiff_u1.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
  let gL_cd : ContDiff ℝ 1 (fun s : ℝ ↦ u1 3 s) :=
    (contDiff_u1.of_le one_le_two).comp (contDiff_const.prodMk contDiff_id)
  have hg₀0 : u1 0 0 = 0 := by simp [u1_eq_phi1, phi1]
  have hgL0 : u1 3 0 = 0 := u1_initial_val (by norm_num)
  WithLp.toLp 2 (h1LeftZeroOfContDiff benchT_pos g₀_cd hg₀0,
    h1LeftZeroOfContDiff benchT_pos gL_cd hgL0)

/-- Boundary Dirichlet datum `g_1 \in H^{1/2}_{0,}(\Sigma)` for `u_1`. -/
def u1DirichletHHalf : HHalfLeftZeroSigma benchT_pos :=
  h1LeftZeroSigmaToHHalf benchT_pos u1DirichletH1

/-- Boundary normal-derivative trace `w_1 = (-\partial_x u_1(0, \cdot), \partial_x u_1(3, \cdot))`
in `L^2(\Sigma)` for `T = 6`. -/
def u1FluxL2 : L2Sigma 6 :=
  WithLp.toLp 2
    ((memLp_continuousOn_Ioo ((contDiff_partial_fst contDiff_u1).continuous.comp
      (continuous_const.prodMk continuous_id)).neg.continuousOn).toLp
        (fun s ↦ -deriv (fun ξ ↦ u1 ξ s) 0),
     (memLp_continuousOn_Ioo ((contDiff_partial_fst contDiff_u1).continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn).toLp
        (fun s ↦ deriv (fun ξ ↦ u1 ξ s) 3))

/-- First-order boundary Sobolev lift `w_1 \in H^1(\Sigma)` (`paper.tex:1040`). -/
def u1FluxHs1 : HsSigma benchT_pos 1 zero_le_one :=
  let hw₀_cd : ContDiff ℝ 1 (fun s : ℝ ↦ -deriv (fun ξ ↦ u1 ξ s) 0) := by
    have heq : (fun s ↦ -deriv (fun ξ ↦ u1 ξ s) 0) = phi1' :=
      funext fun s ↦ by rw [deriv_u1_space, sub_zero, neg_neg]
    rw [heq]
    exact contDiff_phi1'
  let hwL_cd : ContDiff ℝ 1 (fun s : ℝ ↦ deriv (fun ξ ↦ u1 ξ s) 3) := by
    rw [show (fun s ↦ deriv (fun ξ ↦ u1 ξ s) 3) = fun s ↦ -phi1' (s - 3) from
      funext fun s ↦ deriv_u1_space 3 s]
    exact (contDiff_phi1'.comp (contDiff_id.sub contDiff_const)).neg
  have hw₀0 : -deriv (fun ξ ↦ u1 ξ 0) 0 = 0 := by
    rw [deriv_u1_space, sub_zero, neg_neg]
    simp [phi1', dp1]
  have hwL0 : deriv (fun ξ ↦ u1 ξ 0) 3 = 0 := by
    rw [deriv_u1_space, zero_sub, phi1',
      ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith, neg_zero]
  WithLp.toLp 2
    (h1IntervalEquivHsOne benchT_pos
      (h1LeftZeroToH1Interval benchT_pos (h1LeftZeroOfContDiff benchT_pos hw₀_cd hw₀0)),
     h1IntervalEquivHsOne benchT_pos
      (h1LeftZeroToH1Interval benchT_pos (h1LeftZeroOfContDiff benchT_pos hwL_cd hwL0)))

/-- Compatibility `HsSigma.coeL2 u1FluxHs1 = u1FluxL2`. -/
@[simp]
theorem hsSigma_coeL2_u1FluxHs1 : HsSigma.coeL2 u1FluxHs1 = u1FluxL2 := by
  apply WithLp.ofLp_injective (p := 2)
  refine Prod.ext ?_ ?_
  · change WithLp.fst (HsSigma.coeL2 u1FluxHs1) = WithLp.fst u1FluxL2
    rw [HsSigma.coeL2_fst]
    dsimp only [u1FluxHs1, u1FluxL2, WithLp.fst]
    rw [h1IntervalEquivHsOne_val, value_h1LeftZeroToH1Interval]
    exact Lp.ext ((h1LeftZeroOfContDiff_val_ae benchT_pos _ _).trans (MemLp.coeFn_toLp _).symm)
  · change WithLp.snd (HsSigma.coeL2 u1FluxHs1) = WithLp.snd u1FluxL2
    rw [HsSigma.coeL2_snd]
    dsimp only [u1FluxHs1, u1FluxL2, WithLp.snd]
    rw [h1IntervalEquivHsOne_val, value_h1LeftZeroToH1Interval]
    exact Lp.ext ((h1LeftZeroOfContDiff_val_ae benchT_pos _ _).trans (MemLp.coeFn_toLp _).symm)

/-- Non-degeneracy `‖w_1‖_{H^1(\Sigma)} > 0` for the smooth benchmark `u_1`. -/
theorem norm_u1FluxHs1_pos : 0 < ‖u1FluxHs1‖ := by
  have hval_nz : (WithLp.fst u1FluxL2 : L2Interval 6) ≠ 0 := by
    intro h0
    have hae : ((WithLp.fst u1FluxL2 : L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)]
        (0 : ℝ → ℝ) := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    have hae_fn : (fun s : ℝ ↦ phi1' s) =ᵐ[volume.restrict (Ioo 0 6)] 0 := by
      have h1 : ((WithLp.fst u1FluxL2 : L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)]
          fun s ↦ -deriv (fun ξ ↦ u1 ξ s) 0 := by
        dsimp only [u1FluxL2, WithLp.fst]; exact MemLp.coeFn_toLp _
      filter_upwards [h1, hae] with s hs1 hs2
      have hss : -deriv (fun ξ ↦ u1 ξ s) 0 = phi1' s := by
        rw [deriv_u1_space, sub_zero, neg_neg]
      exact hss.symm.trans (hs1.symm.trans hs2)
    have hcont : Continuous (phi1' : ℝ → ℝ) := contDiff_phi1'.continuous
    have heq := Measure.eqOn_Ioo_of_ae_eq volume hae_fn hcont.continuousOn
      continuousOn_const (show (1 / 2 : ℝ) ∈ Ioo 0 6 by norm_num)
    simp only [Pi.zero_apply, phi1', dp1] at heq
    norm_num at heq
  have hnorm_l2 : 0 < ‖WithLp.fst u1FluxL2‖ := norm_pos_iff.mpr hval_nz
  have hle1 : ‖WithLp.fst u1FluxL2‖ ≤ ‖WithLp.fst u1FluxHs1‖ := by
    have hfst : (WithLp.fst u1FluxHs1).val = WithLp.fst u1FluxL2 := by
      rw [← HsSigma.coeL2_fst, hsSigma_coeL2_u1FluxHs1]
    rw [← hfst]
    exact (WithLp.fst u1FluxHs1).norm_coeL2_le
  have hle2 : ‖WithLp.fst u1FluxHs1‖ ≤ ‖u1FluxHs1‖ := by
    have hsq := WithLp.prod_norm_sq_eq_of_L2 u1FluxHs1
    change ‖u1FluxHs1‖ ^ 2 = ‖WithLp.fst u1FluxHs1‖ ^ 2 + ‖WithLp.snd u1FluxHs1‖ ^ 2 at hsq
    nlinarith [sq_nonneg ‖WithLp.snd u1FluxHs1‖, norm_nonneg u1FluxHs1,
      norm_nonneg (WithLp.fst u1FluxHs1)]
  exact hnorm_l2.trans_le (hle1.trans hle2)

/-- Direct BIE `` and variational solution identification for `u_1` on
`L = 3`, `T = 6`. -/
theorem variationalSolution_u1 :
    variationalSolution benchL_pos benchT_pos
        (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u1DirichletHHalf) =
      l2ToHHalfRightZeroSigmaDual benchT_pos u1FluxL2 :=
  directBIE_hhalf_of_wave_eq benchL_pos benchT_pos contDiff_u1
    (fun x _ t _ ↦ u1_wave_eq x t) (fun _ hx ↦ u1_initial_val hx.1)
    (fun _ hx ↦ u1_initial_deriv hx.1)

/-- **`L^2(\Sigma)` error estimate (`paper.tex:1040–1043`, Table 1) for `u_1`**: on
`benchmarkMesh ℓ` (`N₀ = N_L = 2^{\ell + 1}`, `h = 3 / 2^\ell`), the Galerkin BEM approximation
converges linearly (`O(h)`). -/
theorem u1_galerkinBEM_l2_error (ℓ : ℕ) :
    ‖HsSigma.coeL2 u1FluxHs1 - galerkinBEMSolutionL2 benchL_pos benchT_pos
        (benchmarkMesh ℓ) (benchmarkMesh ℓ)
        (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u1DirichletHHalf)‖ ≤
      (2 + Real.sqrt 8 * 20) * (3 / (2 : ℝ) ^ ℓ) * ‖u1FluxHs1‖ := by
  have herr := galerkinBEM_l2_error benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)
    (isQuasiUniformSigmaMesh_benchmarkMesh ℓ)
    (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u1DirichletHHalf) zero_le_one le_rfl
    u1FluxHs1 (hsSigma_coeL2_u1FluxHs1.symm ▸ variationalSolution_u1)
  rw [benchmarkMesh_maxMeshSize ℓ, max_self, Real.rpow_one, bench_error_factor_eq] at herr
  exact herr

/-- Direct Galerkin BEM (``) and linear system (``)
well-posedness and `O(h^{-1/2} ‖Q_h g_1 - g_1‖)` consistency for `u_1` on `benchmarkMesh ℓ`. -/
theorem directGalerkinBEM_u1_wellPosed (ℓ : ℕ) :
    IsUnit (galerkinSystemMatrix benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)).det ∧
      (let g1L2 := hhalfLeftZeroSigmaCoeL2 benchT_pos u1DirichletHHalf
       ‖directGalerkinBEMSolutionL2 benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)
           g1L2 -
         galerkinBEMSolutionL2 benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)
           (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u1DirichletHHalf)‖ ≤
         Real.sqrt 8 * (3 / (2 : ℝ) ^ ℓ) ^ (-(1 / 2 : ℝ)) * 4 *
           ‖l2ProjPiecewiseLinSigmaHHalf benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ) g1L2 -
             u1DirichletHHalf‖) := by
  refine ⟨isUnit_galerkinSystemMatrix_det benchL_pos benchT_pos _ _, ?_⟩
  have hpert := (norm_sub_directGalerkinBEM_le benchL_pos benchT_pos (benchmarkMesh ℓ)
    (benchmarkMesh ℓ) (isQuasiUniformSigmaMesh_benchmarkMesh ℓ) u1DirichletHHalf).2
  rw [benchmarkMesh_maxMeshSize ℓ, max_self, div_one, sin_sq_bench] at hpert
  simpa only [show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num] using hpert

end SmoothExample

/-! ### 3. Singular Benchmark Solution `u_2` (`paper.tex:1071–1083`) -/

section SingularExample

/-- Characteristic profile `\varphi_2(r) = \frac{1}{2} |\sin(\pi r)|` for `r \ge 0` and `0` for
`r < 0`, defining `u_2(x, t) = \varphi_2(t - x)`. -/
def phi2 (r : ℝ) : ℝ :=
  if 0 ≤ r then (1 / 2 : ℝ) * |Real.sin (Real.pi * r)| else 0

/-- Piecewise derivative `\varphi_2'(r) = \frac{\pi}{2} \mathrm{sign}(\sin(\pi r))
\cos(\pi r)` for `r > 0` and `0` elsewhere. -/
def dphi2 (r : ℝ) : ℝ :=
  if 0 < r then (Real.pi / 2) * Real.sign (Real.sin (Real.pi * r)) * Real.cos (Real.pi * r) else 0

/-- Second Section 5 benchmark solution (`paper.tex:1071–1078`):
`u_2(x, t) = \frac{1}{2} |\sin(\pi(x - t))|` for `x \le t` and `0` otherwise. -/
def u2 (x t : ℝ) : ℝ :=
  if x ≤ t then (1 / 2 : ℝ) * |Real.sin (Real.pi * (x - t))| else 0

/-- Representation `u_2(x, t) = \varphi_2(t - x)`. -/
theorem u2_eq_phi2 (x t : ℝ) : u2 x t = phi2 (t - x) := by
  dsimp only [u2, phi2]
  by_cases h1 : x ≤ t
  · have h2 : 0 ≤ t - x := sub_nonneg.mpr h1
    simp only [h1, h2, ↓reduceIte]
    rw [show Real.pi * (x - t) = -(Real.pi * (t - x)) by ring, Real.sin_neg, abs_neg]
  · have h2 : ¬ 0 ≤ t - x := fun h ↦ h1 (sub_nonneg.mp h)
    simp only [h1, h2, ↓reduceIte]

private lemma continuous_phi2 : Continuous phi2 :=
  Continuous.if_le (by fun_prop) continuous_const continuous_const continuous_id fun r hr ↦ by
    rw [← hr]; simp

/-- Global space-time continuity of `u_2`. -/
theorem continuous_u2 : Continuous (Function.uncurry u2) := by
  have hfn : Function.uncurry u2 = fun p : ℝ × ℝ ↦ phi2 (p.2 - p.1) :=
    funext fun p ↦ u2_eq_phi2 p.1 p.2
  rw [hfn]
  exact continuous_phi2.comp (continuous_snd.sub continuous_fst)

private lemma sin_pi_mul_eq_sign (m : ℕ) (r : ℝ) :
    Real.sin (Real.pi * r) = (-1 : ℝ) ^ m * Real.sin (Real.pi * (r - (m : ℝ))) := by
  rw [show Real.pi * r = Real.pi * (r - (m : ℝ)) + (m : ℝ) * Real.pi by ring,
    Real.sin_add_nat_mul_pi]

private lemma abs_sin_pi_mul_Icc (m : ℕ) {r : ℝ} (hm1 : (m : ℝ) ≤ r) (hm2 : r ≤ (m : ℝ) + 1) :
    |Real.sin (Real.pi * r)| = (-1 : ℝ) ^ m * Real.sin (Real.pi * r) := by
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (r - (m : ℝ))) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hm1))
      (mul_le_of_le_one_right Real.pi_pos.le (by linarith))
  have hsign : Real.sin (Real.pi * r) = (-1 : ℝ) ^ m * Real.sin (Real.pi * (r - (m : ℝ))) :=
    sin_pi_mul_eq_sign m r
  rw [hsign, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hsin_nn,
    ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private lemma phi2_eq_on_Icc (m : ℕ) {r : ℝ} (hm1 : (m : ℝ) ≤ r) (hm2 : r ≤ (m : ℝ) + 1) :
    phi2 r = (1 / 2 : ℝ) * (-1 : ℝ) ^ m * Real.sin (Real.pi * r) := by
  have hr0 : 0 ≤ r := le_trans (Nat.cast_nonneg m) hm1
  rw [phi2, ite_eq_left_iff.mpr fun h ↦ absurd hr0 h, abs_sin_pi_mul_Icc m hm1 hm2, mul_assoc]

private lemma dphi2_eq_on_Ioo (m : ℕ) {r : ℝ} (hm1 : (m : ℝ) < r) (hm2 : r < (m : ℝ) + 1) :
    dphi2 r = (Real.pi / 2) * (-1 : ℝ) ^ m * Real.cos (Real.pi * r) := by
  have hr0 : 0 < r := lt_of_le_of_lt (Nat.cast_nonneg m) hm1
  have hsin_pos : 0 < Real.sin (Real.pi * (r - (m : ℝ))) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.mpr hm1))
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
  have hsign : Real.sign (Real.sin (Real.pi * r)) = (-1 : ℝ) ^ m := by
    rw [sin_pi_mul_eq_sign m r]
    rcases Nat.even_or_odd m with hm | hm
    · rw [hm.neg_one_pow, one_mul, Real.sign_of_pos hsin_pos]
    · rw [hm.neg_one_pow, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hsin_pos)]
  rw [dphi2, ite_eq_left_iff.mpr fun h ↦ absurd hr0 h, hsign]

private lemma u2_eventuallyEq_of_lt {x t : ℝ} (htx : t < x) :
    (fun p : ℝ × ℝ ↦ u2 p.1 p.2) =ᶠ[𝓝 (x, t)] fun _ ↦ (0 : ℝ) := by
  have hopen : IsOpen {p : ℝ × ℝ | p.2 < p.1} := isOpen_lt continuous_snd continuous_fst
  filter_upwards [hopen.mem_nhds htx] with p hp
  rw [u2_eq_phi2, phi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sub_neg.mpr hp))]

private lemma u2_eventuallyEq_of_Ioo {x t : ℝ} (m : ℕ) (hm1 : (m : ℝ) < t - x)
    (hm2 : t - x < (m : ℝ) + 1) :
    (fun p : ℝ × ℝ ↦ u2 p.1 p.2) =ᶠ[𝓝 (x, t)]
      fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * (-1 : ℝ) ^ m * Real.sin (Real.pi * (p.2 - p.1)) := by
  have hopen : IsOpen {p : ℝ × ℝ | (m : ℝ) < p.2 - p.1 ∧ p.2 - p.1 < (m : ℝ) + 1} :=
    (isOpen_lt continuous_const (continuous_snd.sub continuous_fst)).inter
      (isOpen_lt (continuous_snd.sub continuous_fst) continuous_const)
  filter_upwards [hopen.mem_nhds ⟨hm1, hm2⟩] with p hp
  rw [u2_eq_phi2, phi2_eq_on_Icc m hp.1.le hp.2.le]

/-- Homogeneous wave PDE `\partial_{tt} u_2 - \partial_{xx} u_2 = 0` on the region `t < x`. -/
theorem u2_wave_eq_of_lt {x t : ℝ} (htx : t < x) :
    deriv (deriv (fun τ ↦ u2 x τ)) t - deriv (deriv (fun ξ ↦ u2 ξ t)) x = 0 := by
  have hopen_t : ∀ᶠ τ in 𝓝 t, τ < x := (isOpen_Iio.mem_nhds htx)
  have hopen_x : ∀ᶠ ξ in 𝓝 x, t < ξ := (isOpen_Ioi.mem_nhds htx)
  have ht0 : (fun τ ↦ u2 x τ) =ᶠ[𝓝 t] 0 := by
    filter_upwards [hopen_t] with τ hτ
    rw [u2_eq_phi2, phi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sub_neg.mpr hτ))]
    rfl
  have hx0 : (fun ξ ↦ u2 ξ t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [hopen_x] with ξ hξ
    rw [u2_eq_phi2, phi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sub_neg.mpr hξ))]
    rfl
  rw [ht0.deriv.deriv.eq_of_nhds, hx0.deriv.deriv.eq_of_nhds, deriv_zero, deriv_zero,
    Pi.zero_apply, Pi.zero_apply, sub_self]

/-- Homogeneous wave PDE `\partial_{tt} u_2 - \partial_{xx} u_2 = 0` on every open strip
`m < t - x < m + 1` (`m \in \mathbb{N}`) away from characteristics. -/
theorem u2_wave_eq_of_Ioo {x t : ℝ} (m : ℕ) (hm1 : (m : ℝ) < t - x)
    (hm2 : t - x < (m : ℝ) + 1) :
    deriv (deriv (fun τ ↦ u2 x τ)) t - deriv (deriv (fun ξ ↦ u2 ξ t)) x = 0 := by
  let c : ℝ := (1 / 2 : ℝ) * (-1 : ℝ) ^ m
  have hopen_t : {τ : ℝ | (m : ℝ) < τ - x ∧ τ - x < (m : ℝ) + 1} ∈ 𝓝 t :=
    ((isOpen_lt continuous_const (continuous_id.sub continuous_const)).inter
      (isOpen_lt (continuous_id.sub continuous_const) continuous_const)).mem_nhds ⟨hm1, hm2⟩
  have hopen_x : {ξ : ℝ | (m : ℝ) < t - ξ ∧ t - ξ < (m : ℝ) + 1} ∈ 𝓝 x :=
    ((isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
      (isOpen_lt (continuous_const.sub continuous_id) continuous_const)).mem_nhds ⟨hm1, hm2⟩
  have ht_eq : (fun τ ↦ u2 x τ) =ᶠ[𝓝 t] fun τ ↦ c * Real.sin (Real.pi * (τ - x)) := by
    filter_upwards [hopen_t] with τ hτ
    rw [u2_eq_phi2, phi2_eq_on_Icc m hτ.1.le hτ.2.le]
  have hx_eq : (fun ξ ↦ u2 ξ t) =ᶠ[𝓝 x] fun ξ ↦ c * Real.sin (Real.pi * (t - ξ)) := by
    filter_upwards [hopen_x] with ξ hξ
    rw [u2_eq_phi2, phi2_eq_on_Icc m hξ.1.le hξ.2.le]
  have hdt : ∀ τ : ℝ, deriv (fun s ↦ c * Real.sin (Real.pi * (s - x))) τ =
      (c * Real.pi) * Real.cos (Real.pi * (τ - x)) := fun τ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.pi * (s - x)) Real.pi τ := by
      simpa using ((hasDerivAt_id' τ).sub_const x).const_mul Real.pi
    exact ((h1.sin.const_mul c).congr_deriv (by ring)).deriv
  have hdx : ∀ ξ : ℝ, deriv (fun s ↦ c * Real.sin (Real.pi * (t - s))) ξ =
      -(c * Real.pi) * Real.cos (Real.pi * (t - ξ)) := fun ξ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.pi * (t - s)) (-Real.pi) ξ := by
      simpa using ((hasDerivAt_const ξ t).sub (hasDerivAt_id' ξ)).const_mul Real.pi
    exact ((h1.sin.const_mul c).congr_deriv (by ring)).deriv
  have htt_d : HasDerivAt (fun τ ↦ (c * Real.pi) * Real.cos (Real.pi * (τ - x)))
      (-(c * Real.pi ^ 2) * Real.sin (Real.pi * (t - x))) t := by
    have h1 : HasDerivAt (fun s ↦ Real.pi * (s - x)) Real.pi t := by
      simpa using ((hasDerivAt_id' t).sub_const x).const_mul Real.pi
    exact (h1.cos.const_mul (c * Real.pi)).congr_deriv (by ring)
  have hxx_d : HasDerivAt (fun ξ ↦ -(c * Real.pi) * Real.cos (Real.pi * (t - ξ)))
      (-(c * Real.pi ^ 2) * Real.sin (Real.pi * (t - x))) x := by
    have h1 : HasDerivAt (fun s ↦ Real.pi * (t - s)) (-Real.pi) x := by
      simpa using ((hasDerivAt_const x t).sub (hasDerivAt_id' x)).const_mul Real.pi
    exact (h1.cos.const_mul (-(c * Real.pi))).congr_deriv (by ring)
  have htt : deriv (deriv (fun τ ↦ u2 x τ)) t =
      -(c * Real.pi ^ 2) * Real.sin (Real.pi * (t - x)) :=
    ((htt_d.congr_of_eventuallyEq (Eventually.of_forall hdt)).congr_of_eventuallyEq
      ht_eq.deriv).deriv
  have hxx : deriv (deriv (fun ξ ↦ u2 ξ t)) x =
      -(c * Real.pi ^ 2) * Real.sin (Real.pi * (t - x)) :=
    ((hxx_d.congr_of_eventuallyEq (Eventually.of_forall hdx)).congr_of_eventuallyEq
      hx_eq.deriv).deriv
  rw [htt, hxx, sub_self]

/-- Homogeneous initial value `u_2(x, 0) = 0` for `x > 0`. -/
theorem u2_initial_val {x : ℝ} (hx : 0 < x) : u2 x 0 = 0 := by
  rw [u2_eq_phi2, zero_sub, phi2,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (neg_lt_zero.mpr hx))]

/-- Homogeneous initial time derivative `\partial_t u_2(x, 0) = 0` for `x > 0`. -/
theorem u2_initial_deriv {x : ℝ} (hx : 0 < x) : deriv (fun τ ↦ u2 x τ) 0 = 0 := by
  have ht0 : (fun τ ↦ u2 x τ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Iio_mem_nhds hx] with τ hτ
    rw [u2_eq_phi2, phi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sub_neg.mpr hτ))]
    rfl
  rw [ht0.deriv.eq_of_nhds, deriv_zero, Pi.zero_apply]

/-- Boundary normal-derivative matching `-\partial_x u_2(0, t) = \varphi_2'(t)` on every open
unit interval `(m, m + 1)`. -/
theorem u2_normalDeriv_boundary_zero {t : ℝ} (m : ℕ) (hm1 : (m : ℝ) < t) (hm2 : t < (m : ℝ) + 1) :
    -deriv (fun ξ ↦ u2 ξ t) 0 = dphi2 t := by
  have hopen : {ξ : ℝ | (m : ℝ) < t - ξ ∧ t - ξ < (m : ℝ) + 1} ∈ 𝓝 (0 : ℝ) :=
    ((isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
      (isOpen_lt (continuous_const.sub continuous_id) continuous_const)).mem_nhds
      ⟨by simpa using hm1, by simpa using hm2⟩
  have hx_eq : (fun ξ ↦ u2 ξ t) =ᶠ[𝓝 (0 : ℝ)]
      fun ξ ↦ ((1 / 2 : ℝ) * (-1 : ℝ) ^ m) * Real.sin (Real.pi * (t - ξ)) := by
    filter_upwards [hopen] with ξ hξ
    rw [u2_eq_phi2, phi2_eq_on_Icc m hξ.1.le hξ.2.le]
  have h1 : HasDerivAt (fun s ↦ Real.pi * (t - s)) (-Real.pi) 0 := by
    simpa using ((hasDerivAt_const (0 : ℝ) t).sub (hasDerivAt_id' (0 : ℝ))).const_mul Real.pi
  have hd : HasDerivAt (fun ξ ↦ ((1 / 2 : ℝ) * (-1 : ℝ) ^ m) * Real.sin (Real.pi * (t - ξ)))
      (-((Real.pi / 2) * (-1 : ℝ) ^ m * Real.cos (Real.pi * t))) 0 :=
    (h1.sin.const_mul ((1 / 2 : ℝ) * (-1 : ℝ) ^ m)).congr_deriv (by rw [sub_zero]; ring)
  rw [(hd.congr_of_eventuallyEq hx_eq).deriv, neg_neg,
    dphi2_eq_on_Ioo m hm1 hm2]

/-- Boundary normal-derivative matching `\partial_x u_2(3, t) = -\varphi_2'(t - 3) = 0` for
`t < 3`. -/
theorem u2_normalDeriv_boundary_L_lt {t : ℝ} (ht : t < 3) :
    deriv (fun ξ ↦ u2 ξ t) 3 = -dphi2 (t - 3) := by
  have hx0 : (fun ξ ↦ u2 ξ t) =ᶠ[𝓝 (3 : ℝ)] 0 := by
    filter_upwards [Ioi_mem_nhds ht] with ξ hξ
    rw [u2_eq_phi2, phi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (sub_neg.mpr hξ))]
    rfl
  rw [hx0.deriv.eq_of_nhds, deriv_zero, Pi.zero_apply, dphi2,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_nonpos.mpr ht.le)), neg_zero]

/-- Boundary normal-derivative matching `\partial_x u_2(3, t) = -\varphi_2'(t - 3)` on every open
unit interval `(m + 3, m + 4)`. -/
theorem u2_normalDeriv_boundary_L_gt {t : ℝ} (m : ℕ) (hm1 : (m : ℝ) < t - 3)
    (hm2 : t - 3 < (m : ℝ) + 1) : deriv (fun ξ ↦ u2 ξ t) 3 = -dphi2 (t - 3) := by
  have hopen : {ξ : ℝ | (m : ℝ) < t - ξ ∧ t - ξ < (m : ℝ) + 1} ∈ 𝓝 (3 : ℝ) :=
    ((isOpen_lt continuous_const (continuous_const.sub continuous_id)).inter
      (isOpen_lt (continuous_const.sub continuous_id) continuous_const)).mem_nhds ⟨hm1, hm2⟩
  have hx_eq : (fun ξ ↦ u2 ξ t) =ᶠ[𝓝 (3 : ℝ)]
      fun ξ ↦ ((1 / 2 : ℝ) * (-1 : ℝ) ^ m) * Real.sin (Real.pi * (t - ξ)) := by
    filter_upwards [hopen] with ξ hξ
    rw [u2_eq_phi2, phi2_eq_on_Icc m hξ.1.le hξ.2.le]
  have h1 : HasDerivAt (fun s ↦ Real.pi * (t - s)) (-Real.pi) 3 := by
    simpa using ((hasDerivAt_const (3 : ℝ) t).sub (hasDerivAt_id' (3 : ℝ))).const_mul Real.pi
  have hd : HasDerivAt (fun ξ ↦ ((1 / 2 : ℝ) * (-1 : ℝ) ^ m) * Real.sin (Real.pi * (t - ξ)))
      (-((Real.pi / 2) * (-1 : ℝ) ^ m * Real.cos (Real.pi * (t - 3)))) 3 :=
    (h1.sin.const_mul ((1 / 2 : ℝ) * (-1 : ℝ) ^ m)).congr_deriv (by ring)
  rw [(hd.congr_of_eventuallyEq hx_eq).deriv, dphi2_eq_on_Ioo m hm1 hm2]

private lemma measurable_real_sign : Measurable Real.sign := by
  change Measurable (fun r : ℝ ↦ if r < 0 then (-1 : ℝ) else if 0 < r then 1 else 0)
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma measurable_dphi2 : Measurable dphi2 := by
  change Measurable (fun r : ℝ ↦
    if 0 < r then (Real.pi / 2) * Real.sign (Real.sin (Real.pi * r)) * Real.cos (Real.pi * r)
    else 0)
  refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
  exact ((measurable_const.mul
    (measurable_real_sign.comp (Real.continuous_sin.measurable.comp
      (measurable_const.mul measurable_id)))).mul
    (Real.continuous_cos.measurable.comp (measurable_const.mul measurable_id)))

private lemma abs_dphi2_le (r : ℝ) : |dphi2 r| ≤ Real.pi / 2 := by
  dsimp only [dphi2]
  split_ifs
  · have hs : |Real.sign (Real.sin (Real.pi * r))| ≤ 1 := by
      dsimp only [Real.sign]
      split_ifs <;> norm_num
    rw [abs_mul, abs_mul, abs_of_pos (by positivity)]
    calc (Real.pi / 2) * |Real.sign (Real.sin (Real.pi * r))| * |Real.cos (Real.pi * r)|
        ≤ (Real.pi / 2) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity)) (Real.abs_cos_le_one _)
            (abs_nonneg _) (by positivity)
      _ = Real.pi / 2 := by ring
  · rw [abs_zero]; positivity

private lemma memLp_dphi2 : MemLp dphi2 2 (volume.restrict (Ioo (0 : ℝ) 6)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 6)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  MemLp.of_bound measurable_dphi2.aestronglyMeasurable (Real.pi / 2)
    (Eventually.of_forall fun r ↦ by simpa [Real.norm_eq_abs] using abs_dphi2_le r)

private lemma memLp_dphi2_shift :
    MemLp (fun s ↦ dphi2 (s - 3)) 2 (volume.restrict (Ioo (0 : ℝ) 6)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 6)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  MemLp.of_bound (measurable_dphi2.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
    (Real.pi / 2) (Eventually.of_forall fun r ↦ by
      simpa only [Real.norm_eq_abs] using abs_dphi2_le (r - 3))

private lemma memLp_neg_dphi2_shift :
    MemLp (fun s ↦ -dphi2 (s - 3)) 2 (volume.restrict (Ioo (0 : ℝ) 6)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 6)) :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  MemLp.of_bound
    (measurable_dphi2.comp (measurable_id.sub measurable_const)).neg.aestronglyMeasurable
    (Real.pi / 2) (Eventually.of_forall fun r ↦ by
      simpa only [Real.norm_eq_abs, abs_neg] using abs_dphi2_le (r - 3))

private lemma intervalIntegrable_dphi2 (a b : ℝ) : IntervalIntegrable dphi2 volume a b := by
  have hbd : Integrable (fun _ : ℝ ↦ Real.pi / 2) (volume.restrict (Set.uIoc a b)) :=
    integrableOn_const (by rw [Real.volume_uIoc]; exact ENNReal.ofReal_ne_top)
  rw [intervalIntegrable_iff]
  exact hbd.mono' measurable_dphi2.aestronglyMeasurable
    (Eventually.of_forall fun r ↦ by simpa [Real.norm_eq_abs] using abs_dphi2_le r)

private lemma integral_dphi2_on_Icc (m : ℕ) {a b : ℝ} (ha : (m : ℝ) ≤ a) (hab : a ≤ b)
    (hb : b ≤ (m : ℝ) + 1) : ∫ s in a..b, dphi2 s = phi2 b - phi2 a := by
  have hae : dphi2 =ᵐ[volume.restrict (Ioc a b)]
      fun s ↦ (Real.pi / 2) * (-1 : ℝ) ^ m * Real.cos (Real.pi * s) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
    exact dphi2_eq_on_Ioo m (lt_of_le_of_lt ha hs.1) (lt_of_lt_of_le hs.2 hb)
  have heq : ∫ s in a..b, dphi2 s =
      ∫ s in a..b, (Real.pi / 2) * (-1 : ℝ) ^ m * Real.cos (Real.pi * s) := by
    rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hae
  have hd : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun r ↦ (1 / 2 : ℝ) * (-1 : ℝ) ^ m * Real.sin (Real.pi * r))
        ((Real.pi / 2) * (-1 : ℝ) ^ m * Real.cos (Real.pi * s)) s := fun s _ ↦ by
    have h1 : HasDerivAt (fun r ↦ Real.pi * r) Real.pi s := by
      simpa using (hasDerivAt_id' s).const_mul Real.pi
    exact (h1.sin.const_mul ((1 / 2 : ℝ) * (-1 : ℝ) ^ m)).congr_deriv (by ring)
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    phi2_eq_on_Icc m ha (hab.trans hb), phi2_eq_on_Icc m (ha.trans hab) hb]

private lemma integral_dphi2_zero_to (n : ℕ) :
    ∀ t : ℝ, 0 ≤ t → t ≤ (n : ℝ) → ∫ s in (0 : ℝ)..t, dphi2 s = phi2 t := by
  induction n with
  | zero =>
    intro t ht0 ht_le
    have ht : t = 0 := le_antisymm (by simpa using ht_le) ht0
    subst ht
    simp [phi2]
  | succ m ih =>
    intro t ht0 ht_le
    rcases le_or_gt t (m : ℝ) with htm | hmt
    · exact ih t ht0 htm
    · have hm := ih (m : ℝ) (Nat.cast_nonneg m) le_rfl
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_dphi2 0 m) (intervalIntegrable_dphi2 m t)
      have hseg := integral_dphi2_on_Icc m (a := (m : ℝ)) (b := t) le_rfl hmt.le
        (by simpa [Nat.cast_add, Nat.cast_one] using ht_le)
      have hphim : phi2 (m : ℝ) = 0 := by
        rw [phi2, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.cast_nonneg m) h,
          mul_comm Real.pi (m : ℝ), Real.sin_nat_mul_pi]
        simp
      rw [← hadj, hm, hseg, hphim, zero_add, sub_zero]

private lemma integral_dphi2_shift {t : ℝ} (ht0 : 0 ≤ t) (ht6 : t ≤ 6) :
    ∫ s in (0 : ℝ)..t, dphi2 (s - 3) = phi2 (t - 3) := by
  rw [intervalIntegral.integral_comp_sub_right dphi2 3, zero_sub]
  rcases le_or_gt t 3 with ht3 | ht3
  · have heq : ∫ s in (-3 : ℝ)..t - 3, dphi2 s = 0 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [dphi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith [hs.2, ht3]))]
      rfl
    rw [heq]
    rcases eq_or_lt_of_le ht3 with rfl | hlt
    · simp [phi2]
    · rw [phi2, ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith]
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_dphi2 (-3) 0) (intervalIntegrable_dphi2 0 (t - 3))
    have hneg : ∫ s in (-3 : ℝ)..0, dphi2 s = 0 := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [dphi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs.2)]
      rfl
    rw [← hsplit, hneg, zero_add]
    exact integral_dphi2_zero_to 6 (t - 3) (by linarith) (by norm_num; linarith)

private lemma memLp_phi2 : MemLp phi2 2 (volume.restrict (Ioo (0 : ℝ) 6)) :=
  memLp_continuousOn_Ioo continuous_phi2.continuousOn

private lemma memLp_phi2_shift :
    MemLp (fun s ↦ phi2 (s - 3)) 2 (volume.restrict (Ioo (0 : ℝ) 6)) :=
  memLp_continuousOn_Ioo (continuous_phi2.comp (continuous_id.sub continuous_const)).continuousOn

/-- Boundary Dirichlet datum `g_2 \in H^1_{0,}(\Sigma)` for `u_2` on `(0, 3) \times (0, 6)`. -/
def u2DirichletH1 : H1LeftZeroSigma benchT_pos :=
  let g₀_lp : L2Interval 6 := memLp_phi2.toLp phi2
  let gL_lp : L2Interval 6 := memLp_phi2_shift.toLp (fun s ↦ phi2 (s - 3))
  let w₀_lp : L2Interval 6 := memLp_dphi2.toLp dphi2
  let wL_lp : L2Interval 6 := memLp_dphi2_shift.toLp (fun s ↦ dphi2 (s - 3))
  let g₀_h1 : H1LeftZero benchT_pos := ⟨g₀_lp, w₀_lp, by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp memLp_phi2,
      coeFn_volterraL2 benchT_pos w₀_lp, ae_restrict_mem measurableSet_Ioo] with t htg htv ht_mem
    have hcongr : ∫ s in (0 : ℝ)..t, (w₀_lp : ℝ → ℝ) s = ∫ s in (0 : ℝ)..t, dphi2 s := by
      rw [intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le ht_mem.1.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact integral_congr_ae (ae_mono (Measure.restrict_mono
        (show Ioo 0 t ⊆ Ioo 0 6 from fun _ hs ↦ ⟨hs.1, hs.2.trans ht_mem.2⟩) le_rfl)
        (MemLp.coeFn_toLp memLp_dphi2))
    rw [htg, htv, hcongr, integral_dphi2_zero_to 6 t ht_mem.1.le ht_mem.2.le]⟩
  let gL_h1 : H1LeftZero benchT_pos := ⟨gL_lp, wL_lp, by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp memLp_phi2_shift,
      coeFn_volterraL2 benchT_pos wL_lp,
      ae_restrict_mem measurableSet_Ioo] with t htg htv ht_mem
    have hcongr : ∫ s in (0 : ℝ)..t, (wL_lp : ℝ → ℝ) s = ∫ s in (0 : ℝ)..t, dphi2 (s - 3) := by
      rw [intervalIntegral.integral_of_le ht_mem.1.le, intervalIntegral.integral_of_le ht_mem.1.le,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact integral_congr_ae (ae_mono (Measure.restrict_mono
        (show Ioo 0 t ⊆ Ioo 0 6 from fun _ hs ↦ ⟨hs.1, hs.2.trans ht_mem.2⟩) le_rfl)
        (MemLp.coeFn_toLp memLp_dphi2_shift))
    rw [htg, htv, hcongr, integral_dphi2_shift ht_mem.1.le ht_mem.2.le]⟩
  WithLp.toLp 2 (g₀_h1, gL_h1)

/-- Boundary Dirichlet datum `g_2 \in H^{1/2}_{0,}(\Sigma)` for `u_2`. -/
def u2DirichletHHalf : HHalfLeftZeroSigma benchT_pos :=
  h1LeftZeroSigmaToHHalf benchT_pos u2DirichletH1

/-- Boundary normal-derivative trace `w_2 = (\varphi_2'(\cdot), -\varphi_2'(\cdot - 3))` in
`L^2(\Sigma)` matching `(-\partial_x u_2(0, \cdot), \partial_x u_2(3, \cdot))` almost
everywhere on `(0, 6)`. -/
def u2FluxL2 : L2Sigma 6 :=
  WithLp.toLp 2 (memLp_dphi2.toLp dphi2, memLp_neg_dphi2_shift.toLp (fun s ↦ -dphi2 (s - 3)))

private lemma ae_shift_of_ae_restrict {L T : ℝ} (hL : 0 < L) {P : ℝ → Prop}
    (hP : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T), P s) :
    ∀ᵐ t ∂volume.restrict (Set.Ioo 0 T), L < t → P (t - L) := by
  rcases le_or_gt T L with hTL | hLT
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht hLt
    exact absurd (hLt.trans ht.2) (not_lt.mpr hTL)
  · have hsub : Set.Ioo (L - L) (T - L) ⊆ Set.Ioo 0 T := fun s hs ↦
      ⟨by linarith [hs.1], by linarith [hs.2, hL]⟩
    have hP_sub : ∀ᵐ s ∂volume.restrict (Set.Ioo (L - L) (T - L)), P s :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hP
    have hP_shift : ∀ᵐ t ∂volume.restrict (Set.Ioo L T), P (t - L) :=
      (measurePreserving_shift (a := L) (b := T) (L := L)).quasiMeasurePreserving.ae hP_sub
    rw [ae_restrict_iff' measurableSet_Ioo] at hP_shift ⊢
    filter_upwards [hP_shift] with t ht ht0 hLt
    exact ht ⟨hLt, ht0.2⟩

private lemma shiftDelayCLM_u2Flux_fst :
    shiftDelayCLM benchL_pos benchT_pos (WithLp.fst u2FluxL2) = -WithLp.snd u2FluxL2 := by
  apply Lp.ext
  have hw₀ : ((WithLp.fst u2FluxL2 : L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)] dphi2 :=
    MemLp.coeFn_toLp memLp_dphi2
  have hwL : ((WithLp.snd u2FluxL2 : L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)]
      fun s ↦ -dphi2 (s - 3) :=
    MemLp.coeFn_toLp memLp_neg_dphi2_shift
  filter_upwards [coeFn_shiftDelayCLM benchL_pos benchT_pos (WithLp.fst u2FluxL2),
    ae_shift_of_ae_restrict benchL_pos hw₀,
    Lp.coeFn_neg (WithLp.snd u2FluxL2), hwL,
    ae_restrict_mem measurableSet_Ioo] with t hsh hsh_w hneg hwL_t _
  rw [hsh, hneg, Pi.neg_apply, hwL_t]
  by_cases h3t : 3 < t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3t h, hsh_w h3t, neg_neg]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3t, neg_neg, dphi2,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (sub_nonpos.mpr (not_lt.mp h3t)))]

private lemma shiftDelayCLM_u2Flux_snd :
    shiftDelayCLM benchL_pos benchT_pos (WithLp.snd u2FluxL2) = 0 := by
  apply Lp.ext
  have hwL : ((WithLp.snd u2FluxL2 : L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)]
      fun s ↦ -dphi2 (s - 3) :=
    MemLp.coeFn_toLp memLp_neg_dphi2_shift
  filter_upwards [coeFn_shiftDelayCLM benchL_pos benchT_pos (WithLp.snd u2FluxL2),
    ae_shift_of_ae_restrict benchL_pos hwL,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 6)),
    ae_restrict_mem measurableSet_Ioo] with t hsh hsh_w hz ht
  rw [hsh, hz, Pi.zero_apply]
  by_cases h3t : 3 < t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3t h, hsh_w h3t, dphi2,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith [ht.2])), neg_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3t]

private lemma shiftDelayCLM_u2Dirichlet_fst :
    shiftDelayCLM benchL_pos benchT_pos
        (WithLp.fst (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf)) =
      WithLp.snd (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf) := by
  apply Lp.ext
  have hg₀ : ((WithLp.fst (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf) :
      L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)] phi2 := by
    rw [hhalfLeftZeroSigmaCoeL2_fst]
    dsimp only [u2DirichletHHalf]
    rw [h1LeftZeroSigmaToHHalf_fst, h1LeftZeroToHHalf_val]
    exact MemLp.coeFn_toLp memLp_phi2
  have hgL : ((WithLp.snd (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf) :
      L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)] fun s ↦ phi2 (s - 3) := by
    rw [hhalfLeftZeroSigmaCoeL2_snd]
    dsimp only [u2DirichletHHalf]
    rw [h1LeftZeroSigmaToHHalf_snd, h1LeftZeroToHHalf_val]
    exact MemLp.coeFn_toLp memLp_phi2_shift
  filter_upwards [coeFn_shiftDelayCLM benchL_pos benchT_pos _,
    ae_shift_of_ae_restrict benchL_pos hg₀, hgL,
    ae_restrict_mem measurableSet_Ioo] with t hsh hsh_g hgL_t _
  rw [hsh, hgL_t]
  by_cases h3t : 3 < t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3t h, hsh_g h3t]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3t]
    rcases eq_or_lt_of_le (not_lt.mp h3t) with rfl | hlt
    · simp [phi2]
    · rw [phi2, ite_eq_right_iff.mpr fun h ↦ by exfalso; linarith]

private lemma shiftDelayCLM_u2Dirichlet_snd :
    shiftDelayCLM benchL_pos benchT_pos
        (WithLp.snd (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf)) = 0 := by
  apply Lp.ext
  have hgL : ((WithLp.snd (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf) :
      L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)] fun s ↦ phi2 (s - 3) := by
    rw [hhalfLeftZeroSigmaCoeL2_snd]
    dsimp only [u2DirichletHHalf]
    rw [h1LeftZeroSigmaToHHalf_snd, h1LeftZeroToHHalf_val]
    exact MemLp.coeFn_toLp memLp_phi2_shift
  filter_upwards [coeFn_shiftDelayCLM benchL_pos benchT_pos _,
    ae_shift_of_ae_restrict benchL_pos hgL,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo 0 6)),
    ae_restrict_mem measurableSet_Ioo] with t hsh hsh_g hz ht
  rw [hsh, hz, Pi.zero_apply]
  by_cases h3t : 3 < t
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd h3t h, hsh_g h3t, phi2,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith [ht.2]))]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h3t]

/-- **Direct boundary integral equation (``) for the singular solution `u_2`**:
`V w_2 = (\frac{1}{2} I + K) g_2` in `L^2(\Sigma)`. -/
theorem directBIE_u2 :
    singleLayerL2Op benchL_pos benchT_pos u2FluxL2 =
      halfAddDoubleLayerL2Op benchL_pos benchT_pos
        (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf) := by
  have hg₀_eq : volterraL2 benchT_pos (WithLp.fst u2FluxL2) =
      WithLp.fst (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf) := by
    rw [hhalfLeftZeroSigmaCoeL2_fst]
    dsimp only [u2DirichletHHalf, u2DirichletH1]
    rw [h1LeftZeroSigmaToHHalf_fst, h1LeftZeroToHHalf_val]
    exact ((WithLp.fst u2DirichletH1).val_eq).symm
  have hgL_eq : volterraL2 benchT_pos (WithLp.snd u2FluxL2) =
      -WithLp.snd (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf) := by
    rw [hhalfLeftZeroSigmaCoeL2_snd]
    dsimp only [u2DirichletHHalf, u2DirichletH1]
    rw [h1LeftZeroSigmaToHHalf_snd, h1LeftZeroToHHalf_val]
    have hneg : WithLp.snd u2FluxL2 = -memLp_dphi2_shift.toLp (fun s ↦ dphi2 (s - 3)) := by
      apply Lp.ext
      filter_upwards [MemLp.coeFn_toLp memLp_neg_dphi2_shift,
        Lp.coeFn_neg (memLp_dphi2_shift.toLp (fun s ↦ dphi2 (s - 3))),
        MemLp.coeFn_toLp memLp_dphi2_shift] with t h1 h2 h3
      exact h1.trans (by rw [h2, Pi.neg_apply, h3])
    rw [hneg, map_neg]
    congr 1
    exact ((WithLp.snd u2DirichletH1).val_eq).symm
  apply WithLp.ofLp_injective (p := 2)
  refine Prod.ext ?_ ?_
  · change WithLp.fst (singleLayerL2Op benchL_pos benchT_pos u2FluxL2) =
      WithLp.fst (halfAddDoubleLayerL2Op benchL_pos benchT_pos
        (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf))
    rw [singleLayerL2Op_fst, dtSingleLayerOp_fst, shiftDelayCLM_u2Flux_snd, add_zero, map_smul,
      hg₀_eq, halfAddDoubleLayerL2Op_fst, shiftDelayCLM_u2Dirichlet_snd, smul_zero, sub_zero]
  · change WithLp.snd (singleLayerL2Op benchL_pos benchT_pos u2FluxL2) =
      WithLp.snd (halfAddDoubleLayerL2Op benchL_pos benchT_pos
        (hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf))
    rw [singleLayerL2Op_snd, dtSingleLayerOp_snd, shiftDelayCLM_u2Flux_fst, neg_add_cancel,
      smul_zero, map_zero, halfAddDoubleLayerL2Op_snd, shiftDelayCLM_u2Dirichlet_fst, sub_self]

/-- **Variational solution identification (``) for the singular solution `u_2`**. -/
theorem variationalSolution_u2 :
    variationalSolution benchL_pos benchT_pos
        (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u2DirichletHHalf) =
      l2ToHHalfRightZeroSigmaDual benchT_pos u2FluxL2 := by
  have heq : singleLayerEnergyCLE benchL_pos benchT_pos (l2ToHHalfRightZeroSigmaDual benchT_pos
      u2FluxL2) = halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u2DirichletHHalf := by
    apply hhalfLeftZeroSigmaCoeL2_injective benchT_pos
    rw [hhalfLeftZeroSigmaCoeL2_halfAddDoubleLayerHHalfOp, ← directBIE_u2]
    apply WithLp.ofLp_injective (p := 2)
    refine Prod.ext ?_ ?_
    · change WithLp.fst (hhalfLeftZeroSigmaCoeL2 benchT_pos
          (singleLayerEnergyCLE benchL_pos benchT_pos
            (l2ToHHalfRightZeroSigmaDual benchT_pos u2FluxL2))) = _
      rw [hhalfLeftZeroSigmaCoeL2_fst, singleLayerEnergyCLE_l2_fst_val]
      rfl
    · change WithLp.snd (hhalfLeftZeroSigmaCoeL2 benchT_pos
          (singleLayerEnergyCLE benchL_pos benchT_pos
            (l2ToHHalfRightZeroSigmaDual benchT_pos u2FluxL2))) = _
      rw [hhalfLeftZeroSigmaCoeL2_snd, singleLayerEnergyCLE_l2_snd_val]
      rfl
  rw [variationalSolution_eq_singleLayerEnergyCLE_symm, ← heq,
    (singleLayerEnergyCLE benchL_pos benchT_pos).symm_apply_apply]

private lemma abs_integral_cos_pi_mul_neumannCosFun_le (k m : ℕ) :
    |∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t| ≤
      (6 * Real.sqrt (1 / 3) * (2 + Real.pi) / Real.pi) / ((k : ℝ) + 1) := by
  let d : ℝ := dirichletFreq 6 k
  have hd_pos : 0 < d := dirichletFreq_pos benchT_pos k
  have hd_val : d = ((k : ℝ) + 1) * Real.pi / 6 := dirichletFreq_def 6 k
  have hu : ∀ t ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (fun s ↦ Real.cos (Real.pi * s)) (-Real.pi * Real.sin (Real.pi * t)) t :=
    fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.pi * s) Real.pi t := by
        simpa using (hasDerivAt_id' t).const_mul Real.pi
      exact h1.cos.congr_deriv (by ring)
  have hv : ∀ t ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
      HasDerivAt (dirichletSinFun 6 k) (d * neumannCosFun 6 (k + 1) t) t :=
    fun t _ ↦ hasDerivAt_dirichletSinFun 6 k t
  have hint_u' : IntervalIntegrable (fun t ↦ -Real.pi * Real.sin (Real.pi * t)) volume
      (m : ℝ) ((m : ℝ) + 1) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hint_v' : IntervalIntegrable (fun t ↦ d * neumannCosFun 6 (k + 1) t) volume
      (m : ℝ) ((m : ℝ) + 1) :=
    (continuous_const.mul (continuous_neumannCosFun 6 (k + 1))).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hint_u' hint_v'
  have hpull : ∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) *
      (d * neumannCosFun 6 (k + 1) t) =
      d * ∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hpull] at hibp
  have hsin_bd : ∀ t : ℝ, |dirichletSinFun 6 k t| ≤ Real.sqrt (1 / 3) := fun t ↦ by
    rw [dirichletSinFun_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      show (2 : ℝ) / 6 = 1 / 3 by norm_num]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)
  have hint_bd : |∫ t in (m : ℝ)..((m : ℝ) + 1),
      (-Real.pi * Real.sin (Real.pi * t)) * dirichletSinFun 6 k t| ≤
      Real.pi * Real.sqrt (1 / 3) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := Real.pi * Real.sqrt (1 / 3)) (a := (m : ℝ)) (b := (m : ℝ) + 1)
      (f := fun t ↦ (-Real.pi * Real.sin (Real.pi * t)) * dirichletSinFun 6 k t) fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos Real.pi_pos]
      exact mul_le_mul (mul_le_of_le_one_right Real.pi_pos.le (Real.abs_sin_le_one _))
        (hsin_bd t) (abs_nonneg _) Real.pi_pos.le
    simpa only [Real.norm_eq_abs, add_sub_cancel_left, abs_one, mul_one] using hnorm
  have hbd_tot : d * |∫ t in (m : ℝ)..((m : ℝ) + 1),
      Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t| ≤ Real.sqrt (1 / 3) * (2 + Real.pi) := by
    rw [← abs_of_pos hd_pos, ← abs_mul, hibp]
    have h1 : |Real.cos (Real.pi * ((m : ℝ) + 1)) * dirichletSinFun 6 k ((m : ℝ) + 1)| ≤
        Real.sqrt (1 / 3) := by
      rw [abs_mul]
      exact mul_le_mul (Real.abs_cos_le_one _) (hsin_bd _) (abs_nonneg _) zero_le_one
        |>.trans_eq (one_mul _)
    have h2 : |Real.cos (Real.pi * (m : ℝ)) * dirichletSinFun 6 k (m : ℝ)| ≤
        Real.sqrt (1 / 3) := by
      rw [abs_mul]
      exact mul_le_mul (Real.abs_cos_le_one _) (hsin_bd _) (abs_nonneg _) zero_le_one
        |>.trans_eq (one_mul _)
    calc |Real.cos (Real.pi * ((m : ℝ) + 1)) * dirichletSinFun 6 k ((m : ℝ) + 1) -
            Real.cos (Real.pi * (m : ℝ)) * dirichletSinFun 6 k (m : ℝ) -
            ∫ t in (m : ℝ)..((m : ℝ) + 1),
              (-Real.pi * Real.sin (Real.pi * t)) * dirichletSinFun 6 k t|
        ≤ |Real.cos (Real.pi * ((m : ℝ) + 1)) * dirichletSinFun 6 k ((m : ℝ) + 1) -
            Real.cos (Real.pi * (m : ℝ)) * dirichletSinFun 6 k (m : ℝ)| +
          |∫ t in (m : ℝ)..((m : ℝ) + 1),
            (-Real.pi * Real.sin (Real.pi * t)) * dirichletSinFun 6 k t| := abs_sub _ _
      _ ≤ (|Real.cos (Real.pi * ((m : ℝ) + 1)) * dirichletSinFun 6 k ((m : ℝ) + 1)| +
            |Real.cos (Real.pi * (m : ℝ)) * dirichletSinFun 6 k (m : ℝ)|) +
          Real.pi * Real.sqrt (1 / 3) := add_le_add (abs_sub _ _) hint_bd
      _ ≤ (Real.sqrt (1 / 3) + Real.sqrt (1 / 3)) + Real.pi * Real.sqrt (1 / 3) :=
          add_le_add (add_le_add h1 h2) le_rfl
      _ = Real.sqrt (1 / 3) * (2 + Real.pi) := by ring
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  have hmul : (((k : ℝ) + 1) * Real.pi / 6) *
      |∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t| ≤
      Real.sqrt (1 / 3) * (2 + Real.pi) := hd_val ▸ hbd_tot
  calc |∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t| *
        ((k : ℝ) + 1)
      = (6 / Real.pi) * ((((k : ℝ) + 1) * Real.pi / 6) *
          |∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t|) := by
        field_simp [Real.pi_ne_zero]
    _ ≤ (6 / Real.pi) * (Real.sqrt (1 / 3) * (2 + Real.pi)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = 6 * Real.sqrt (1 / 3) * (2 + Real.pi) / Real.pi := by ring

private lemma abs_neumann_repr_u2_unit (w : L2Interval 6) {f : ℝ → ℝ}
    (hf : (w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)] f)
    (hf_int : ∀ m ∈ Finset.range 6, IntervalIntegrable f volume (m : ℝ) ((m : ℝ) + 1))
    (hf_bd : ∀ m ∈ Finset.range 6, ∀ k : ℕ,
      |∫ t in (m : ℝ)..((m : ℝ) + 1), f t * neumannCosFun 6 (k + 1) t| ≤
        (3 * Real.sqrt (1 / 3) * (2 + Real.pi)) / ((k : ℝ) + 1)) (k : ℕ) :
    |(neumannCosBasis benchT_pos).repr w (k + 1)| ≤
      (18 * Real.sqrt (1 / 3) * (2 + Real.pi)) / ((k : ℝ) + 1) := by
  have hrepr : (neumannCosBasis benchT_pos).repr w (k + 1) =
      ∫ t in (0 : ℝ)..6, f t * neumannCosFun 6 (k + 1) t := by
    rw [neumannCosBasis_repr_apply, intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact integral_congr_ae (hf.mono fun t ht ↦ by dsimp only; rw [ht])
  have hint : ∀ m ∈ Finset.range 6, IntervalIntegrable
      (fun t ↦ f t * neumannCosFun 6 (k + 1) t) volume (m : ℝ) ((m : ℝ) + 1) := fun m hm ↦
    (hf_int m hm).mul_continuousOn (continuous_neumannCosFun 6 (k + 1)).continuousOn
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (n := 6) (f := fun t ↦
    f t * neumannCosFun 6 (k + 1) t) (a := fun m : ℕ ↦ (m : ℝ)) fun m hm ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using hint m (Finset.mem_range.mpr hm)
  simp only [Nat.cast_zero, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hsplit
  rw [hrepr, ← hsplit]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range 6,
        |∫ t in (m : ℝ)..((m : ℝ) + 1), f t * neumannCosFun 6 (k + 1) t|
      ≤ ∑ _ ∈ Finset.range 6, (3 * Real.sqrt (1 / 3) * (2 + Real.pi)) / ((k : ℝ) + 1) :=
        Finset.sum_le_sum fun m hm ↦ hf_bd m hm k
    _ = 6 * ((3 * Real.sqrt (1 / 3) * (2 + Real.pi)) / ((k : ℝ) + 1)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    _ = (18 * Real.sqrt (1 / 3) * (2 + Real.pi)) / ((k : ℝ) + 1) := by ring

/-- **`H^s(\Sigma)` regularity (`paper.tex:1079`) of `w_2`**: `w_2 \in H^s(\Sigma)` with
`0 < ‖w_2‖_{H^s(\Sigma)}` for every `0 \le s < 1 / 2`. -/
theorem u2FluxL2_mem_hsSigma {s : ℝ} (hs : 0 ≤ s) (hs_lt : s < 1 / 2) :
    ∃ w_reg : HsSigma benchT_pos s hs, HsSigma.coeL2 w_reg = u2FluxL2 ∧ 0 < ‖w_reg‖ := by
  let C : ℝ := 18 * Real.sqrt (1 / 3) * (2 + Real.pi)
  have hbd₀ : ∀ k : ℕ, |(neumannCosBasis benchT_pos).repr (WithLp.fst u2FluxL2) (k + 1)| ≤
      C / ((k : ℝ) + 1) := fun k ↦ by
    refine abs_neumann_repr_u2_unit (WithLp.fst u2FluxL2) (MemLp.coeFn_toLp memLp_dphi2)
      (fun m _ ↦ intervalIntegrable_dphi2 m (m + 1)) (fun m _ k ↦ ?_) k
    have hae : (fun t ↦ dphi2 t * neumannCosFun 6 (k + 1) t) =ᵐ[volume.restrict (Ioc (m : ℝ)
        ((m : ℝ) + 1))]
        fun t ↦ (Real.pi / 2) * (-1 : ℝ) ^ m * (Real.cos (Real.pi * t) *
          neumannCosFun 6 (k + 1) t) := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      dsimp only
      rw [dphi2_eq_on_Ioo m ht.1 ht.2]; ring
    have heq : ∫ t in (m : ℝ)..((m : ℝ) + 1), dphi2 t * neumannCosFun 6 (k + 1) t =
        (Real.pi / 2) * (-1 : ℝ) ^ m *
          ∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t := by
      rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact integral_congr_ae hae
    rw [heq, abs_mul, abs_mul, abs_of_pos (by positivity), abs_pow, abs_neg, abs_one, one_pow,
      mul_one]
    have hunit := abs_integral_cos_pi_mul_neumannCosFun_le k m
    calc (Real.pi / 2) *
          |∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t|
        ≤ (Real.pi / 2) * ((6 * Real.sqrt (1 / 3) * (2 + Real.pi) / Real.pi) / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hunit (by positivity)
      _ = (3 * Real.sqrt (1 / 3) * (2 + Real.pi)) / ((k : ℝ) + 1) := by
          field_simp [Real.pi_ne_zero]; ring
  have hbdL : ∀ k : ℕ, |(neumannCosBasis benchT_pos).repr (WithLp.snd u2FluxL2) (k + 1)| ≤
      C / ((k : ℝ) + 1) := fun k ↦ by
    refine abs_neumann_repr_u2_unit (WithLp.snd u2FluxL2) (MemLp.coeFn_toLp memLp_neg_dphi2_shift)
      (fun m _ ↦ by
        have hcomp := (intervalIntegrable_dphi2 ((m : ℝ) - 3) ((m : ℝ) + 1 - 3)).comp_sub_right 3
        rw [sub_add_cancel, sub_add_cancel] at hcomp
        exact hcomp.neg)
      (fun m hm k ↦ ?_) k
    rw [Finset.mem_range] at hm
    by_cases hm3 : m < 3
    · have hzero : ∫ t in (m : ℝ)..((m : ℝ) + 1),
          -dphi2 (t - 3) * neumannCosFun 6 (k + 1) t = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hm3r : (m : ℝ) + 1 ≤ 3 := by exact_mod_cast hm3
        rw [dphi2, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (by linarith [ht.2])),
          neg_zero, zero_mul]
        rfl
      rw [hzero, abs_zero]
      positivity
    · have hm_ge : 3 ≤ m := not_lt.mp hm3
      let m' : ℕ := m - 3
      have hm'_cast : (m' : ℝ) = (m : ℝ) - 3 := by
        rw [Nat.cast_sub hm_ge]; norm_num
      have hae : (fun t ↦ -dphi2 (t - 3) * neumannCosFun 6 (k + 1) t) =ᵐ[volume.restrict
          (Ioc (m : ℝ) ((m : ℝ) + 1))]
          fun t ↦ -(Real.pi / 2) * (-1 : ℝ) ^ m' * (-1 : ℝ) ^ 3 *
            (Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t) := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
        dsimp only
        rw [dphi2_eq_on_Ioo m' (by linarith [ht.1, hm'_cast]) (by linarith [ht.2, hm'_cast]),
          show Real.pi * (t - 3) = Real.pi * t - (3 : ℕ) * Real.pi by ring,
          Real.cos_sub_nat_mul_pi]
        ring
      have heq : ∫ t in (m : ℝ)..((m : ℝ) + 1), -dphi2 (t - 3) * neumannCosFun 6 (k + 1) t =
          (-(Real.pi / 2) * (-1 : ℝ) ^ m' * (-1 : ℝ) ^ 3) *
            ∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t := by
        rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith),
          intervalIntegral.integral_of_le (by linarith)]
        exact integral_congr_ae hae
      rw [heq, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity), abs_pow, abs_neg,
        abs_one, one_pow, abs_pow, abs_neg, abs_one, one_pow, mul_one, mul_one]
      have hunit := abs_integral_cos_pi_mul_neumannCosFun_le k m
      calc (Real.pi / 2) *
            |∫ t in (m : ℝ)..((m : ℝ) + 1), Real.cos (Real.pi * t) * neumannCosFun 6 (k + 1) t|
          ≤ (Real.pi / 2) * ((6 * Real.sqrt (1 / 3) * (2 + Real.pi) / Real.pi) / ((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hunit (by positivity)
        _ = (3 * Real.sqrt (1 / 3) * (2 + Real.pi)) / ((k : ℝ) + 1) := by
            field_simp [Real.pi_ne_zero]; ring
  obtain ⟨w₀_reg, hw₀_eq⟩ := mem_hsInterval_of_fourier_bound benchT_pos hs hs_lt hbd₀
  obtain ⟨wL_reg, hwL_eq⟩ := mem_hsInterval_of_fourier_bound benchT_pos hs hs_lt hbdL
  let w_reg : HsSigma benchT_pos s hs := WithLp.toLp 2 (w₀_reg, wL_reg)
  have hcoe : HsSigma.coeL2 w_reg = u2FluxL2 := by
    apply WithLp.ofLp_injective (p := 2)
    refine Prod.ext ?_ ?_
    · change WithLp.fst (HsSigma.coeL2 w_reg) = WithLp.fst u2FluxL2
      rw [HsSigma.coeL2_fst]
      exact hw₀_eq
    · change WithLp.snd (HsSigma.coeL2 w_reg) = WithLp.snd u2FluxL2
      rw [HsSigma.coeL2_snd]
      exact hwL_eq
  have hnz : (WithLp.fst u2FluxL2 : L2Interval 6) ≠ 0 := by
    intro h0
    have hae0 : ((WithLp.fst u2FluxL2 : L2Interval 6) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 6)] 0 := by
      rw [h0]; exact Lp.coeFn_zero _ _ _
    have hae_cos : (fun t : ℝ ↦ (Real.pi / 2) * (-1 : ℝ) ^ 0 * Real.cos (Real.pi * t))
        =ᵐ[volume.restrict (Ioo 0 1)] 0 := by
      have hmono := ae_mono (Measure.restrict_mono (show Ioo (0 : ℝ) 1 ⊆ Ioo 0 6 from
        fun _ ht ↦ ⟨ht.1, ht.2.trans (by norm_num)⟩) le_rfl)
        ((MemLp.coeFn_toLp memLp_dphi2).symm.trans hae0)
      filter_upwards [hmono, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
      rw [← dphi2_eq_on_Ioo 0 (by simpa using ht_mem.1) (by simpa using ht_mem.2)]
      exact ht
    have heq := Measure.eqOn_Ioo_of_ae_eq volume hae_cos (by fun_prop : Continuous _).continuousOn
      continuousOn_const (show (1 / 4 : ℝ) ∈ Ioo 0 1 by norm_num)
    simp only [pow_zero, mul_one, Pi.zero_apply] at heq
    have hcos4 : Real.cos (Real.pi * (1 / 4 : ℝ)) = Real.sqrt 2 / 2 := by
      rw [show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.cos_pi_div_four]
    rw [hcos4] at heq
    have hpos : 0 < (Real.pi / 2) * (Real.sqrt 2 / 2) := by positivity
    exact hpos.ne' heq
  have hnorm_pos : 0 < ‖w_reg‖ := by
    have hle1 : ‖WithLp.fst u2FluxL2‖ ≤ ‖w₀_reg‖ := hw₀_eq ▸ w₀_reg.norm_coeL2_le
    have hle2 : ‖w₀_reg‖ ≤ ‖w_reg‖ := by
      have hsq := WithLp.prod_norm_sq_eq_of_L2 w_reg
      change ‖w_reg‖ ^ 2 = ‖w₀_reg‖ ^ 2 + ‖wL_reg‖ ^ 2 at hsq
      nlinarith [sq_nonneg ‖wL_reg‖, norm_nonneg w_reg, norm_nonneg w₀_reg]
    exact (norm_pos_iff.mpr hnz).trans_le (hle1.trans hle2)
  exact ⟨w_reg, hcoe, hnorm_pos⟩

/-- **`L^2(\Sigma)` error estimate (`paper.tex:1079–1083`, Table 2) for `u_2`**: for every
`0 \le s < 1 / 2` and every uniform mesh `benchmarkMesh ℓ` (`N₀ = N_L = 2^{\ell + 1}`,
`h = 3 / 2^\ell`), the Galerkin BEM error converges with rate `O(h^s)`. -/
theorem u2_galerkinBEM_l2_error (ℓ : ℕ) {s : ℝ} (hs : 0 ≤ s) (hs_lt : s < 1 / 2) :
    ∃ w_reg : HsSigma benchT_pos s hs,
      HsSigma.coeL2 w_reg = u2FluxL2 ∧
      0 < ‖w_reg‖ ∧
      ‖HsSigma.coeL2 w_reg - galerkinBEMSolutionL2 benchL_pos benchT_pos
          (benchmarkMesh ℓ) (benchmarkMesh ℓ)
          (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u2DirichletHHalf)‖ ≤
        (2 + Real.sqrt 8 * 20) * (3 / (2 : ℝ) ^ ℓ) ^ s * ‖w_reg‖ := by
  obtain ⟨w_reg, hcoe, hpos⟩ := u2FluxL2_mem_hsSigma hs hs_lt
  have herr := galerkinBEM_l2_error benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)
    (isQuasiUniformSigmaMesh_benchmarkMesh ℓ)
    (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u2DirichletHHalf) hs (by linarith) w_reg
    (hcoe.symm ▸ variationalSolution_u2)
  rw [benchmarkMesh_maxMeshSize ℓ, max_self, bench_error_factor_eq] at herr
  exact ⟨w_reg, hcoe, hpos, herr⟩

/-- Direct Galerkin BEM (``) and linear system (``)
well-posedness and `O(h^{-1/2} ‖Q_h g_2 - g_2‖)` consistency for `u_2` on `benchmarkMesh ℓ`. -/
theorem directGalerkinBEM_u2_wellPosed (ℓ : ℕ) :
    IsUnit (galerkinSystemMatrix benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)).det ∧
      (let g2L2 := hhalfLeftZeroSigmaCoeL2 benchT_pos u2DirichletHHalf
       ‖directGalerkinBEMSolutionL2 benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)
           g2L2 -
         galerkinBEMSolutionL2 benchL_pos benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ)
           (halfAddDoubleLayerHHalfOp benchL_pos benchT_pos u2DirichletHHalf)‖ ≤
         Real.sqrt 8 * (3 / (2 : ℝ) ^ ℓ) ^ (-(1 / 2 : ℝ)) * 4 *
           ‖l2ProjPiecewiseLinSigmaHHalf benchT_pos (benchmarkMesh ℓ) (benchmarkMesh ℓ) g2L2 -
             u2DirichletHHalf‖) := by
  refine ⟨isUnit_galerkinSystemMatrix_det benchL_pos benchT_pos _ _, ?_⟩
  have hpert := (norm_sub_directGalerkinBEM_le benchL_pos benchT_pos (benchmarkMesh ℓ)
    (benchmarkMesh ℓ) (isQuasiUniformSigmaMesh_benchmarkMesh ℓ) u2DirichletHHalf).2
  rw [benchmarkMesh_maxMeshSize ℓ, max_self, div_one, sin_sq_bench] at hpert
  simpa only [show ((1 / 4 : ℝ)⁻¹) = 4 by norm_num] using hpert

end SingularExample

end Papers.arxiv_2106_01646

