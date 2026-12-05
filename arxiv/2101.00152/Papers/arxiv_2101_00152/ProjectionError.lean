module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailiang Liu, Peimeng Yin, "Energy stable
   Runge-Kutta discontinuous Galerkin schemes for fourth order gradient flows",
   arXiv:2101.00152, https://arxiv.org/abs/2101.00152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_00152.LEQRKSchemeRemarks

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Piecewise $L^2$-Projection Error Estimate and Additional Source Discrepancy Proofs

This module formalizes the convex Poincaré–Wirtinger inequality and the Remark 3.1
(``) piecewise $L^2$-projection error estimate
$\|f - \Pi f\|_{L^2(\Omega)} \le 2^{d/2} h |f|_{H^1(\Omega)}$ (with specialization to $P^1$
elements and initial auxiliary data $U_0 = \sqrt{\Phi(u_0) + C_0}$), together with an
intended-domain counterexample refuting literal equality in ``, an explicit
universal refutation of un-repaired Theorem 3.1 unique solvability, unique solvability of the
Remark 3.2 closed linear stage system, the Examples 4.1–4.2 forced stage-time quadrature
discrepancy ($t^n + b_i \tau$ vs $t^n + c_i \tau$), and a concrete periodic boundary pairing
witness on the 1D reference interval mesh in Lean under standard Lean axioms for Hailiang Liu
and Peimeng Yin, *Energy stable Runge-Kutta discontinuous Galerkin schemes for fourth order
gradient flows* (`arXiv:2101.00152v1`).

## Main declarations

* `Papers.arxiv_2101_00152.setIntegral_sub_average_sq_le_of_convex`: convex Poincaré–Wirtinger
  inequality $\int_K (f(x) - \bar{f}_K)^2\,\mathrm{d}x \le 2^d (\mathrm{diam}\,K)^2
  \int_K \|\nabla f(z)\|^2\,\mathrm{d}z$ on any compact convex $K \subset \mathbb{R}^d$ with
  nonempty interior.
* `Papers.arxiv_2101_00152.norm_sub_dgProj_le_diam_mul_h1Seminorm`,
  `Papers.arxiv_2101_00152.norm_sub_dgProj_p1_le_diam_mul_h1Seminorm`,
  `Papers.arxiv_2101_00152.norm_sub_dgProj_ieqInitAux_le`,
  `Papers.arxiv_2101_00152.ieqInitAux_projErrorBound_lt_of_lt`: piecewise $L^2$-projection error
  upper bound $\|f - \Pi f\|_{L^2(\Omega)} \le 2^{d/2} h |f|_{H^1(\Omega)}$, $P^1$ specialization,
  application to $U_0 = \sqrt{\Phi(u_0) + C_0}$, and strict shift monotonicity in $C_0$.
* `Papers.arxiv_2101_00152.dgProj_sub_norm_ne_const_mul_h1Seminorm`: refutation of literal
  equality $\|f - \Pi f\|_{L^2(\Omega)} = C h |f|_{H^1(\Omega)}$ on `unitSquareOpen` with
  `uniformTriMesh 2` and $k = 1$.
* `Papers.arxiv_2101_00152.not_forall_existsUnique_isLEQRKDGStep_of_isAlgebraicallyStable`:
  explicit universal refutation of Theorem 3.1 unique solvability without strict positivity
  $b_i > 0$.
* `Papers.arxiv_2101_00152.existsUnique_closedLinearSystem`: unique solvability of the
  Remark 3.2 closed linear system in $(\xi, \tilde{q})$ when $b_i > 0$ and $\tau > 0$.
* `Papers.arxiv_2101_00152.gaussLegendreTwo_weightNode_quadrature_order_two_only`: proof that
  evaluating nodes at $b_i$ rather than $c_i$ for `gaussLegendreTwoTableau` violates third-order
  quadrature ($\sum_i b_i^3 = 1/4 \ne 1/3$) despite $B(4)$ accuracy.
* `Papers.arxiv_2101_00152.exists_isPeriodicBoundaryPairing_singleton_1d`: explicit witness of
  `IsPeriodicBoundaryPairing` on the 1D unit interval simplex mesh `{refSimplex 1}`.

## Source correspondence

In `LEQRK-DG-PC.tex` (`arXiv:2101.00152v1`):

* Section 3.1, Remark 3.1 (``, lines `604–610`):
  `setIntegral_sub_average_sq_le_of_convex`, `norm_sub_dgProj_le_diam_mul_h1Seminorm`,
  `norm_sub_dgProj_p1_le_diam_mul_h1Seminorm`, `norm_sub_dgProj_ieqInitAux_le`,
  `ieqInitAux_projErrorBound_lt_of_lt`, `dgProj_sub_norm_ne_const_mul_h1Seminorm`.
* Section 3.1, Theorem 3.1 (``, lines `451–456`):
  `not_forall_existsUnique_isLEQRKDGStep_of_isAlgebraicallyStable`.
* Section 3.1, Remark 3.2 (lines `613–622`): `existsUnique_closedLinearSystem`.
* Section 4, Examples 4.1–4.2 (lines `934`, `1014`):
  `gaussLegendreTwo_weightNode_quadrature_order_two_only`.
* Section 2, periodic boundary pairing (`(2.3)`):
  `exists_isPeriodicBoundaryPairing_singleton_1d`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InnerProductSpace MeasureTheory Metric Module Set
open scoped ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2101_00152

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Convex Poincaré–Wirtinger and Remark 3.1 $L^2$-Projection Error Estimate -/

section ConvexPoincareAndProjectionError

private lemma setIntegral_sub_sq_eq_var_add {d : ℕ}
    {K : Set Euc[d]} (hK_fin : volume K ≠ ⊤)
    {f : Euc[d] → ℝ} (hf_int : IntegrableOn f K volume)
    (hf2_int : IntegrableOn (fun x ↦ (f x) ^ 2) K volume) (x : Euc[d]) :
    ∫ y in K, (f x - f y) ^ 2 =
      volume.real K * (f x - ⨍ y in K, f y) ^ 2 +
        ∫ y in K, (f y - ⨍ z in K, f z) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_fin.lt_top]⟩
  let m : ℝ := ⨍ y in K, f y
  have hm_eq : volume.real K * m = ∫ y in K, f y := by
    by_cases hK0 : volume K = 0
    · simp [Measure.real, hK0, m]
    · have hvol_ne : volume.real K ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hK0, hK_fin⟩
      dsimp only [m]
      rw [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ hvol_ne]
  have hpt : (fun y ↦ (f x - f y) ^ 2) =
      fun y ↦ (f x - m) ^ 2 + 2 * (f x - m) * (m - f y) + (f y - m) ^ 2 := by ext y; ring
  have h1 : IntegrableOn (fun _ : Euc[d] ↦ (f x - m) ^ 2) K volume :=
    integrableOn_const (hs := hK_fin)
  have h2 : IntegrableOn (fun y ↦ 2 * (f x - m) * (m - f y)) K volume :=
    ((integrableOn_const (hs := hK_fin)).sub hf_int).const_mul _
  have h12 : IntegrableOn (fun y ↦ (f x - m) ^ 2 + 2 * (f x - m) * (m - f y)) K volume :=
    h1.add h2
  have h3 : IntegrableOn (fun y ↦ (f y - m) ^ 2) K volume := by
    have h3' : (fun y ↦ (f y - m) ^ 2) = fun y ↦ (f y) ^ 2 - 2 * m * f y + m ^ 2 := by ext y; ring
    rw [h3']
    exact (hf2_int.sub (hf_int.const_mul _)).add (integrableOn_const (hs := hK_fin))
  rw [hpt, integral_add h12 h3, integral_add h1 h2, setIntegral_const, smul_eq_mul,
    integral_const_mul, integral_sub (integrableOn_const (hs := hK_fin)) hf_int,
    setIntegral_const, smul_eq_mul, hm_eq, sub_self, mul_zero, add_zero]

private lemma setIntegral_sub_average_sq_eq_double_integral {d : ℕ}
    {K : Set Euc[d]} (hK_fin : volume K ≠ ⊤)
    {f : Euc[d] → ℝ} (hf_int : IntegrableOn f K volume)
    (hf2_int : IntegrableOn (fun x ↦ (f x) ^ 2) K volume) :
    2 * volume.real K * ∫ x in K, (f x - ⨍ y in K, f y) ^ 2 =
      ∫ x in K, ∫ y in K, (f x - f y) ^ 2 := by
  simp_rw [setIntegral_sub_sq_eq_var_add hK_fin hf_int hf2_int]
  let m : ℝ := ⨍ y in K, f y
  have hA : IntegrableOn (fun x ↦ volume.real K * (f x - m) ^ 2) K volume := by
    have hA' : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * m * f x + m ^ 2 := by ext x; ring
    refine Integrable.const_mul ?_ _
    rw [hA']
    exact (hf2_int.sub (hf_int.const_mul _)).add (integrableOn_const (hs := hK_fin))
  rw [integral_add hA (integrableOn_const (hs := hK_fin)), integral_const_mul,
    setIntegral_const, smul_eq_mul]
  ring

private lemma sq_intervalIntegral_zero_one_le {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, g t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (g t) ^ 2 := by
  let c : ℝ := ∫ t in (0 : ℝ)..1, g t
  have hi1 : IntervalIntegrable (fun t ↦ (g t) ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun t ↦ 2 * c * g t) volume 0 1 :=
    (continuous_const.mul hg).intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (g t - c) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ sq_nonneg _
  have hexp : (fun t ↦ (g t - c) ^ 2) = fun t ↦ (g t) ^ 2 - 2 * c * g t + c ^ 2 := by
    ext t; ring
  rw [hexp, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, one_smul] at hnonneg
  dsimp only [c] at hnonneg
  linarith

private lemma sub_sq_le_diam_sq_mul_integral_grad {d : ℕ}
    {K : Set Euc[d]} (hK_bdd : IsBounded K)
    {f : Euc[d] → ℝ} (hf : ContDiff ℝ 1 f) {x y : Euc[d]} (hx : x ∈ K) (hy : y ∈ K) :
    (f x - f y) ^ 2 ≤
      (Metric.diam K) ^ 2 * ∫ t in (0 : ℝ)..1, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2 := by
  let γ : ℝ → Euc[d] := fun t ↦ (1 - t) • x + t • y
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x) ((-1 : ℝ) • x) t :=
      ((hasDerivAt_id' t).const_sub 1).smul_const x
    have h2 : HasDerivAt (fun s : ℝ ↦ s • y) ((1 : ℝ) • y) t :=
      (hasDerivAt_id' t).smul_const y
    convert h1.add h2 using 1; module
  have hcomp_deriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (f ∘ γ) (⟪∇ f (γ t), y - x⟫_ℝ) t := fun t _ ↦ by
    have hdf : HasFDerivAt f (fderiv ℝ f (γ t)) (γ t) :=
      ((hf.differentiable one_ne_zero) (γ t)).hasFDerivAt
    convert hdf.comp_hasDerivAt t (hγ_deriv t) using 1
    rw [inner_gradient_left]
  have hcont_grad : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hcont_γ : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hcont_inner : Continuous (fun t ↦ ⟪∇ f (γ t), y - x⟫_ℝ) :=
    (hcont_grad.comp hcont_γ).inner continuous_const
  have hftc : f (γ 1) - f (γ 0) = ∫ t in (0 : ℝ)..1, ⟪∇ f (γ t), y - x⟫_ℝ :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp_deriv
      (hcont_inner.intervalIntegrable 0 1)).symm
  rw [show γ 0 = x by simp [γ], show γ 1 = y by simp [γ]] at hftc
  have habs_le : |f x - f y| ≤ Metric.diam K * ∫ t in (0 : ℝ)..1, ‖∇ f (γ t)‖ := by
    rw [abs_sub_comm, hftc]
    refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_inner.abs.intervalIntegrable 0 1)
      ((continuous_const.mul (hcont_grad.comp hcont_γ).norm).intervalIntegrable 0 1) fun t _ ↦ ?_
    calc |⟪∇ f (γ t), y - x⟫_ℝ|
        ≤ ‖∇ f (γ t)‖ * ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖∇ f (γ t)‖ * Metric.diam K := by
          gcongr; rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hK_bdd hy hx
      _ = Metric.diam K * ‖∇ f (γ t)‖ := mul_comm _ _
  have hsq1 : (f x - f y) ^ 2 ≤ (Metric.diam K * ∫ t in (0 : ℝ)..1, ‖∇ f (γ t)‖) ^ 2 := by
    rw [← sq_abs (f x - f y)]
    exact pow_le_pow_left₀ (abs_nonneg _) habs_le 2
  calc (f x - f y) ^ 2
      ≤ (Metric.diam K) ^ 2 * (∫ t in (0 : ℝ)..1, ‖∇ f (γ t)‖) ^ 2 := by
        simpa only [mul_pow] using hsq1
    _ ≤ (Metric.diam K) ^ 2 * ∫ t in (0 : ℝ)..1, ‖∇ f (γ t)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sq_intervalIntegral_zero_one_le (hcont_grad.comp hcont_γ).norm)
          (sq_nonneg _)

private lemma setIntegral_affine_slice_le_left {d : ℕ}
    {K : Set Euc[d]} (hK_conv : Convex ℝ K)
    {g : Euc[d] → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g K volume)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {y : Euc[d]} (hy : y ∈ K) :
    ∫ x in K, g ((1 - t) • x + t • y) ≤ ((1 - t) ^ d)⁻¹ * ∫ z in K, g z := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have hsmul := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun u : Euc[d] ↦ g (u + t • y)) K h1t_pos
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
  have hmap := (measurableEmbedding_addRight (t • y)).setIntegral_map
    (μ := volume) g ((fun u : Euc[d] ↦ u + t • y) '' ((1 - t) • K))
  have hinv : Measure.map (fun x : Euc[d] ↦ x + t • y) volume = volume :=
    map_add_right_eq_self volume (t • y)
  rw [hinv, Set.preimage_image_eq _ (add_left_injective (t • y))] at hmap
  have hsub : (fun u : Euc[d] ↦ u + t • y) '' ((1 - t) • K) ⊆ K := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    dsimp only; rw [add_comm]; exact hK_conv hy hx ht0 h1t_pos.le (by ring)
  rw [hsmul, ← hmap]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hg_int (.of_forall hg_nn) (Eventually.of_forall hsub))
    (inv_nonneg.mpr (pow_nonneg h1t_pos.le d))

private lemma setIntegral_affine_slice_le_right {d : ℕ}
    {K : Set Euc[d]} (hK_conv : Convex ℝ K)
    {g : Euc[d] → ℝ} (hg_nn : ∀ z, 0 ≤ g z) (hg_int : IntegrableOn g K volume)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {x : Euc[d]} (hx : x ∈ K) :
    ∫ y in K, g ((1 - t) • x + t • y) ≤ (t ^ d)⁻¹ * ∫ z in K, g z := by
  have hsmul := Measure.setIntegral_comp_smul_of_pos (μ := volume)
    (fun u : Euc[d] ↦ g ((1 - t) • x + u)) K ht0
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
  have hmap := (measurableEmbedding_addLeft ((1 - t) • x)).setIntegral_map
    (μ := volume) g ((fun u : Euc[d] ↦ (1 - t) • x + u) '' (t • K))
  have hinv : Measure.map (fun u : Euc[d] ↦ (1 - t) • x + u) volume = volume :=
    map_add_left_eq_self volume ((1 - t) • x)
  rw [hinv, Set.preimage_image_eq _ (add_right_injective ((1 - t) • x))] at hmap
  have hsub : (fun u : Euc[d] ↦ (1 - t) • x + u) '' (t • K) ⊆ K := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hK_conv hx hy (sub_nonneg.mpr ht1) ht0.le (by ring)
  rw [hsmul, ← hmap]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_set hg_int (.of_forall hg_nn) (Eventually.of_forall hsub))
    (inv_nonneg.mpr (pow_nonneg ht0.le d))

private lemma integrable_prod_restrict_of_continuous {α β : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [T2Space α] [OpensMeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace β] [T2Space β] [OpensMeasurableSpace β]
    [SecondCountableTopology β]
    {μ : Measure α} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {ν : Measure β} [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    {A : Set α} {B : Set β} (hA : IsCompact A) (hB : IsCompact B)
    {φ : α × β → ℝ} (hφ : Continuous φ) :
    Integrable φ ((μ.restrict A).prod (ν.restrict B)) := by
  have hrest : (μ.restrict A).prod (ν.restrict B) = (μ.prod ν).restrict (A ×ˢ B) :=
    Measure.prod_restrict A B
  rw [hrest]
  exact hφ.continuousOn.integrableOn_compact (hA.prod hB)

private lemma setIntegral_Ioc_half_le_of_pointwise {H : ℝ → ℝ}
    (hH_int : IntegrableOn H (Ioc (0 : ℝ) 1) volume) {a b M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hpt : ∀ t ∈ Ioc a b, H t ≤ M) :
    ∫ t in Ioc a b, H t ≤ (b - a) * M := by
  calc ∫ t in Ioc a b, H t
      ≤ ∫ _t in Ioc a b, M :=
        setIntegral_mono_on (hH_int.mono_set (Ioc_subset_Ioc ha hb))
          (integrableOn_const (hs := by simp)) measurableSet_Ioc hpt
    _ = (b - a) * M := by
        rw [setIntegral_const, smul_eq_mul]
        simp [Measure.real, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- **Convex Poincaré–Wirtinger inequality**: on any compact convex subset $K \subset \mathbb{R}^d$
with nonempty interior, for every $f \in C^1(\mathbb{R}^d)$,
$\int_K (f(x) - \bar{f}_K)^2\,\mathrm{d}x \le 2^d (\mathrm{diam}\,K)^2
\int_K \|\nabla f(z)\|^2\,\mathrm{d}z$. -/
theorem setIntegral_sub_average_sq_le_of_convex {d : ℕ}
    {K : Set Euc[d]} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) {f : Euc[d] → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ x in K, (f x - ⨍ y in K, f y) ^ 2 ≤
      2 ^ d * (Metric.diam K) ^ 2 * ∫ z in K, ‖∇ f z‖ ^ 2 := by
  have hK_meas : MeasurableSet K := hK_comp.measurableSet
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hvol_pos : 0 < volume.real K := ENNReal.toReal_pos
    (lt_of_lt_of_le (isOpen_interior.measure_pos volume hK_int) (measure_mono interior_subset)).ne'
    hK_fin
  have hfin_K : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK_fin.lt_top]⟩
  have hcont_grad : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hf_int : IntegrableOn f K volume := hf.continuous.continuousOn.integrableOn_compact hK_comp
  have hf2_int : IntegrableOn (fun x ↦ (f x) ^ 2) K volume :=
    (hf.continuous.pow 2).continuousOn.integrableOn_compact hK_comp
  have hg_int : IntegrableOn (fun z ↦ ‖∇ f z‖ ^ 2) K volume :=
    (hcont_grad.norm.pow 2).continuousOn.integrableOn_compact hK_comp
  let G : Euc[d] × Euc[d] × ℝ → ℝ := fun p ↦ ‖∇ f ((1 - p.2.2) • p.1 + p.2.2 • p.2.1)‖ ^ 2
  have hG_cont : Continuous G :=
    (hcont_grad.comp (((continuous_const.sub continuous_snd.snd).smul continuous_fst).add
      (continuous_snd.snd.smul continuous_snd.fst))).norm.pow 2
  let μK := volume.restrict K
  let μI := volume.restrict (Ioc (0 : ℝ) 1)
  have hI_fin : IsFiniteMeasure μI := ⟨by simp [μI]⟩
  have hG_int_prod : Integrable G (μK.prod (μK.prod μI)) :=
    (integrable_prod_restrict_of_continuous hK_comp (hK_comp.prod isCompact_Icc)
      hG_cont).mono_measure
      (by
        rw [← Measure.prod_restrict (μ := volume) (ν := volume) K (Icc (0 : ℝ) 1)]
        exact Measure.prod_mono le_rfl (Measure.prod_mono le_rfl
          (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)))
  have hinner_bound : ∫ x in K, ∫ y in K, (f x - f y) ^ 2 ≤
      (Metric.diam K) ^ 2 * ∫ x in K, ∫ y in K, ∫ t in (0 : ℝ)..1,
        ‖∇ f ((1 - t) • x + t • y)‖ ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ?_ ?_ hK_meas fun x hx ↦ ?_
    · simp_rw [setIntegral_sub_sq_eq_var_add hK_fin hf_int hf2_int]
      let m : ℝ := ⨍ y in K, f y
      have hA : IntegrableOn (fun x ↦ (f x - m) ^ 2) K volume := by
        have hq' : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x) ^ 2 - 2 * m * f x + m ^ 2 := by
          ext x; ring
        rw [hq']
        exact (hf2_int.sub (hf_int.const_mul _)).add (integrableOn_const (hs := hK_fin))
      exact (hA.const_mul _).add (integrableOn_const (hs := hK_fin))
    · refine Integrable.const_mul ?_ _
      refine hG_int_prod.integral_prod_left.congr (.of_forall fun x ↦ ?_)
      have hqx : Integrable (fun q : Euc[d] × ℝ ↦ G (x, q)) (μK.prod μI) :=
        (integrable_prod_restrict_of_continuous hK_comp isCompact_Icc
          (hG_cont.comp (continuous_const.prodMk continuous_id))).mono_measure
          (Measure.prod_mono le_rfl (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      dsimp only
      rw [integral_prod _ hqx]
      simp only [intervalIntegral.integral_of_le zero_le_one, G]
      rfl
    · rw [← integral_const_mul]
      refine setIntegral_mono_on ?_ ?_ hK_meas fun y hy ↦
        sub_sq_le_diam_sq_mul_integral_grad hK_comp.isBounded hf hx hy
      · have hpt : (fun y ↦ (f x - f y) ^ 2) =
            fun y ↦ (f x) ^ 2 - 2 * f x * f y + (f y) ^ 2 := by ext y; ring
        rw [hpt]
        exact ((integrableOn_const (hs := hK_fin)).sub (hf_int.const_mul _)).add hf2_int
      · have hcont_yt : Continuous (Function.uncurry fun y (t : ℝ) ↦
            ‖∇ f ((1 - t) • x + t • y)‖ ^ 2) :=
          (hcont_grad.comp (((continuous_const.sub continuous_snd).smul continuous_const).add
            (continuous_snd.smul continuous_fst))).norm.pow 2
        exact (continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            hcont_yt 0 1)).continuousOn.integrableOn_compact hK_comp
  let G' : (Euc[d] × Euc[d]) × ℝ → ℝ := fun p ↦ G (p.1.1, p.1.2, p.2)
  have hG'_cont : Continuous G' :=
    hG_cont.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have hG'_int : Integrable G' ((μK.prod μK).prod μI) :=
    (integrable_prod_restrict_of_continuous (hK_comp.prod hK_comp) isCompact_Icc
      hG'_cont).mono_measure
      (by
        rw [← Measure.prod_restrict (μ := volume) (ν := volume) K K]
        exact Measure.prod_mono le_rfl (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
  have hpt_int : ∀ t : ℝ, Integrable (fun p : Euc[d] × Euc[d] ↦ G' (p, t)) (μK.prod μK) :=
    fun t ↦ integrable_prod_restrict_of_continuous hK_comp hK_comp
      (hG'_cont.comp (continuous_id.prodMk continuous_const))
  have hfubini : (∫ x in K, ∫ y in K, ∫ t in (0 : ℝ)..1, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2) =
      ∫ t in Ioc (0 : ℝ) 1, ∫ x in K, ∫ y in K, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2 := by
    have h1 : (∫ x in K, ∫ y in K, ∫ t in (0 : ℝ)..1, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2) =
        ∫ p, (∫ t, G' (p, t) ∂μI) ∂(μK.prod μK) := by
      simp only [intervalIntegral.integral_of_le zero_le_one]
      exact (integral_prod (fun p : Euc[d] × Euc[d] ↦ ∫ t, G' (p, t) ∂μI)
        hG'_int.integral_prod_left).symm
    have h2 : (∫ t in Ioc (0 : ℝ) 1, ∫ x in K, ∫ y in K, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2) =
        ∫ t, (∫ p, G' (p, t) ∂(μK.prod μK)) ∂μI :=
      integral_congr_ae (.of_forall fun t ↦ (integral_prod _ (hpt_int t)).symm)
    rw [h1, h2]
    exact integral_integral_swap hG'_int
  let H : ℝ → ℝ := fun t ↦ ∫ x in K, ∫ y in K, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2
  have hH_int : IntegrableOn H (Ioc (0 : ℝ) 1) volume :=
    hG'_int.integral_prod_right.congr (.of_forall fun t ↦ integral_prod _ (hpt_int t))
  have hsplit : ∫ t in Ioc (0 : ℝ) 1, H t =
      (∫ t in Ioc (0 : ℝ) (1 / 2), H t) + (∫ t in Ioc (1 / 2 : ℝ) 1, H t) := by
    rw [← Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hH_int.mono_set (Ioc_subset_Ioc_right (by norm_num)))
      (hH_int.mono_set (Ioc_subset_Ioc_left (by norm_num)))
  have hleft_bound : ∫ t in Ioc (0 : ℝ) (1 / 2), H t ≤
      (1 / 2 : ℝ) * (volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2) := by
    have hpt_le : ∀ t ∈ Ioc (0 : ℝ) (1 / 2),
        H t ≤ volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2 := fun t ⟨ht0, ht1⟩ ↦ by
      dsimp only [H]
      rw [integral_integral_swap (hpt_int t)]
      have hslice : ∀ y ∈ K, ∫ x in K, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2 ≤
          2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2 := fun y hy ↦ by
        have h1 := setIntegral_affine_slice_le_left hK_conv (fun _ ↦ sq_nonneg _) hg_int
          ht0.le (by linarith) hy
        have hpow_le : ((1 - t) ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
          have hp : (1 / 2 : ℝ) ^ d ≤ (1 - t) ^ d :=
            pow_le_pow_left₀ (by norm_num) (by linarith) d
          simpa [one_div, inv_pow] using inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ d) hp
        exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (integral_nonneg fun _ ↦ sq_nonneg _))
      calc ∫ y in K, ∫ x in K, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2
          ≤ ∫ _y in K, (2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2) :=
            setIntegral_mono_on (hpt_int t).integral_prod_right
              (integrableOn_const (hs := hK_fin)) hK_meas hslice
        _ = volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, mul_assoc]
    simpa only [sub_zero] using setIntegral_Ioc_half_le_of_pointwise hH_int le_rfl
      (by norm_num) (by norm_num) hpt_le
  have hright_bound : ∫ t in Ioc (1 / 2 : ℝ) 1, H t ≤
      (1 / 2 : ℝ) * (volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2) := by
    have hpt_le : ∀ t ∈ Ioc (1 / 2 : ℝ) 1,
        H t ≤ volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2 := fun t ⟨ht0, ht1⟩ ↦ by
      dsimp only [H]
      have hslice : ∀ x ∈ K, ∫ y in K, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2 ≤
          2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2 := fun x hx ↦ by
        have h1 := setIntegral_affine_slice_le_right hK_conv (fun _ ↦ sq_nonneg _) hg_int
          (by linarith) ht1 hx
        have hpow_le : (t ^ d)⁻¹ ≤ (2 : ℝ) ^ d := by
          have hp : (1 / 2 : ℝ) ^ d ≤ t ^ d := pow_le_pow_left₀ (by norm_num) ht0.le d
          simpa [one_div, inv_pow] using inv_anti₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ d) hp
        exact h1.trans (mul_le_mul_of_nonneg_right hpow_le (integral_nonneg fun _ ↦ sq_nonneg _))
      calc ∫ x in K, ∫ y in K, ‖∇ f ((1 - t) • x + t • y)‖ ^ 2
          ≤ ∫ _x in K, (2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2) :=
            setIntegral_mono_on (hpt_int t).integral_prod_left
              (integrableOn_const (hs := hK_fin)) hK_meas hslice
        _ = volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, mul_assoc]
    have hb := setIntegral_Ioc_half_le_of_pointwise hH_int (by norm_num)
      (by norm_num) le_rfl hpt_le
    norm_num at hb
    exact hb
  have hcomb : 2 * volume.real K * ∫ x in K, (f x - ⨍ y in K, f y) ^ 2 ≤
      2 * volume.real K * (2 ^ d * (Metric.diam K) ^ 2 * ∫ z in K, ‖∇ f z‖ ^ 2) := by
    have htotal : ∫ t in Ioc (0 : ℝ) 1, H t ≤ volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2 := by
      linarith [hsplit, hleft_bound, hright_bound]
    have hmain : 2 * volume.real K * ∫ x in K, (f x - ⨍ y in K, f y) ^ 2 ≤
        volume.real K * (2 ^ d * (Metric.diam K) ^ 2 * ∫ z in K, ‖∇ f z‖ ^ 2) := by
      rw [setIntegral_sub_average_sq_eq_double_integral hK_fin hf_int hf2_int]
      calc ∫ x in K, ∫ y in K, (f x - f y) ^ 2
          ≤ (Metric.diam K) ^ 2 * ∫ t in Ioc (0 : ℝ) 1, H t := by
            rw [← hfubini]; exact hinner_bound
        _ ≤ (Metric.diam K) ^ 2 * (volume.real K * 2 ^ d * ∫ z in K, ‖∇ f z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left htotal (sq_nonneg _)
        _ = volume.real K * (2 ^ d * (Metric.diam K) ^ 2 * ∫ z in K, ‖∇ f z‖ ^ 2) := by ring
    have hrhs_nn : 0 ≤ volume.real K * (2 ^ d * (Metric.diam K) ^ 2 * ∫ z in K, ‖∇ f z‖ ^ 2) :=
      mul_nonneg hvol_pos.le
        (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
          (integral_nonneg fun _ ↦ sq_nonneg _))
    linarith
  exact le_of_mul_le_mul_left hcomb (mul_pos two_pos hvol_pos)

/-- **Remark 3.1 (``) piecewise $L^2$-projection error estimate**: on any
$(\sigma, Q)$-conforming simplicial mesh of $\Omega \subset \mathbb{R}^d$ ($d \ge 1$), for every
polynomial degree $k \ge 0$ and every $f \in C^1(\mathbb{R}^d)$ represented in $L^2(\Omega)$ by
`fLp`, $\|f - \Pi f\|_{L^2(\Omega)} \le 2^{d/2} h |f|_{H^1(\Omega)}$, where
$h = \mathrm{simplexMeshDiam}\,\mathcal{T}_h$. -/
theorem norm_sub_dgProj_le_diam_mul_h1Seminorm {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ)
    {f : Euc[d] → ℝ} (hf : ContDiff ℝ 1 f)
    (fLp : Lp ℝ 2 (volume.restrict Ω))
    (hfLp : (fLp : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] f) :
    ‖fLp - (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω))‖ ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ f x‖ ^ 2) := by
  let P_mean : mesh → Module.polyFunSubmodule Euc[d] k := fun T ↦
    ⟨fun _ ↦ ⨍ y in T.1.closedInterior, f y, FiniteElement.const_mem_polyFunSubmodule k _⟩
  let v : dgSubmodule hmesh k := dgAssemble hmesh k P_mean
  have hbest_sq : ‖fLp - (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 ≤
      ‖fLp - (v : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 := by
    have horth : ⟪fLp - (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω)),
        ((dgProj hmesh k fLp - v : dgSubmodule hmesh k) : Lp ℝ 2 (volume.restrict Ω))⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_dgProj_left, sub_self]
    have hcoe_sub : ((dgProj hmesh k fLp - v : dgSubmodule hmesh k) :
          Lp ℝ 2 (volume.restrict Ω)) =
        (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω)) - (v : Lp ℝ 2 (volume.restrict Ω)) :=
      rfl
    have hsplit_v : fLp - (v : Lp ℝ 2 (volume.restrict Ω)) =
        (fLp - (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω))) +
          ((dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω)) -
            (v : Lp ℝ 2 (volume.restrict Ω))) := by
      abel
    rw [hsplit_v, norm_add_sq_real]
    nth_rw 1 [← hcoe_sub]
    rw [horth, mul_zero, add_zero]
    linarith [sq_nonneg ‖(dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω)) -
      (v : Lp ℝ 2 (volume.restrict Ω))‖]
  have hcont_grad : Continuous (∇ f) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hint_grad : IntegrableOn (fun x ↦ ‖∇ f x‖ ^ 2) Ω volume :=
    ((hcont_grad.norm.pow 2).continuousOn.integrableOn_compact
      hmesh.isCompact_closure).mono_set subset_closure
  have hint_diff : IntegrableOn (fun x ↦ (f x - (v : Lp ℝ 2 (volume.restrict Ω)) x) ^ 2)
      Ω volume := by
    have hfin_Ω : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hmesh.isBounded.measure_lt_top]⟩
    obtain ⟨M, hM⟩ :=
      hmesh.isCompact_closure.exists_bound_of_continuousOn hf.continuous.continuousOn
    have hf_mem : MemLp f 2 (volume.restrict Ω) :=
      (memLp_top_of_bound hf.continuous.aestronglyMeasurable M
        ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr
          (.of_forall fun x hx ↦ hM x (subset_closure hx)))).mono_exponent le_top
    have hsub_mem : MemLp (fun x ↦ f x -
      (v : Lp ℝ 2 (volume.restrict Ω)) x) 2 (volume.restrict Ω) :=
      hf_mem.sub (Lp.memLp _)
    exact hsub_mem.integrable_sq
  have hnorm_sq : ‖fLp - (v : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 =
      ∑ T ∈ mesh, ∫ x in T.closedInterior, (f x - ⨍ y in T.closedInterior, f y) ^ 2 := by
    have hL2 : ‖fLp - (v : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 =
        ∫ x in Ω, (f x - (v : Lp ℝ 2 (volume.restrict Ω)) x) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub fLp (v : Lp ℝ 2 (volume.restrict Ω)), hfLp] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply, hx1, hx2]
      ring
    rw [hL2, hmesh.setIntegral_eq_sum_closedInterior hint_diff]
    refine Finset.sum_congr rfl fun T hT ↦ integral_congr_ae ?_
    filter_upwards [ae_eq_dgCellPoly hmesh hT v] with x hx
    have hcp : dgCellPoly hmesh hT v = P_mean ⟨T, hT⟩ :=
      dgCellPoly_dgAssemble hmesh k P_mean ⟨T, hT⟩
    rw [hx, hcp]
  have hsum_le : (∑ T ∈ mesh, ∫ x in T.closedInterior, (f x - ⨍ y in T.closedInterior, f y) ^ 2) ≤
      2 ^ d * (FiniteElement.simplexMeshDiam mesh) ^ 2 * ∫ x in Ω, ‖∇ f x‖ ^ 2 := by
    rw [hmesh.setIntegral_eq_sum_closedInterior hint_grad, Finset.mul_sum]
    refine Finset.sum_le_sum fun T hT ↦ ?_
    have hT_conv : Convex ℝ T.closedInterior := by
      rw [← T.convexHull_eq_closedInterior]
      exact convex_convexHull ℝ (Set.range T.points)
    have hcell := setIntegral_sub_average_sq_le_of_convex
      (FiniteElement.isCompact_closedInterior T) hT_conv
      (FiniteElement.nonempty_interior_closedInterior T) hf
    have hdiam_le : (Metric.diam T.closedInterior) ^ 2 ≤ (FiniteElement.simplexMeshDiam mesh) ^ 2 :=
      pow_le_pow_left₀ Metric.diam_nonneg
        ((FiniteElement.simplexMeshDiam_le_iff hmesh.nonempty).mp le_rfl T hT) 2
    calc ∫ x in T.closedInterior, (f x - ⨍ y in T.closedInterior, f y) ^ 2
        ≤ 2 ^ d * (Metric.diam T.closedInterior) ^ 2 * ∫ z in T.closedInterior, ‖∇ f z‖ ^ 2 := hcell
      _ ≤ 2 ^ d * (FiniteElement.simplexMeshDiam mesh) ^ 2 *
            ∫ z in T.closedInterior, ‖∇ f z‖ ^ 2 := by gcongr
  have hsq_le : ‖fLp - (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2 ≤
      ((2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ f x‖ ^ 2)) ^ 2 := by
    have hpow : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
      have h1 : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ (((d : ℝ) / 2) * (2 : ℝ)) := by
        rw [← Real.rpow_two ((2 : ℝ) ^ ((d : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
      rw [h1, div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [mul_pow, mul_pow, hpow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    exact hbest_sq.trans (hnorm_sq ▸ hsum_le)
  have hrhs_nn : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
      Real.sqrt (∫ x in Ω, ‖∇ f x‖ ^ 2) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hmesh.simplexMeshDiam_pos.le)
      (Real.sqrt_nonneg _)
  calc ‖fLp - (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω))‖
      = Real.sqrt (‖fLp - (dgProj hmesh k fLp : Lp ℝ 2 (volume.restrict Ω))‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
          Real.sqrt (∫ x in Ω, ‖∇ f x‖ ^ 2)) ^ 2) := Real.sqrt_le_sqrt hsq_le
    _ = (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
          Real.sqrt (∫ x in Ω, ‖∇ f x‖ ^ 2) := Real.sqrt_sq hrhs_nn

/-- **$P^1$ specialization of the Remark 3.1 $L^2$-projection error bound** ($k = 1$). -/
theorem norm_sub_dgProj_p1_le_diam_mul_h1Seminorm {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {f : Euc[d] → ℝ} (hf : ContDiff ℝ 1 f)
    (fLp : Lp ℝ 2 (volume.restrict Ω))
    (hfLp : (fLp : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] f) :
    ‖fLp - (dgProj hmesh 1 fLp : Lp ℝ 2 (volume.restrict Ω))‖ ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ f x‖ ^ 2) :=
  norm_sub_dgProj_le_diam_mul_h1Seminorm hmesh 1 hf fLp hfLp

/-- **$P^1$ projection error bound for the initial auxiliary variable**
$U_0 = \sqrt{\Phi(u_0) + C_0}$ in Remark 3.1. -/
theorem norm_sub_dgProj_ieqInitAux_le {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi) (hpos : ∀ w : ℝ, 0 < Phi w + C₀)
    {u₀ : Euc[d] → ℝ} (hu₀ : ContDiff ℝ 1 u₀)
    (U₀Lp : Lp ℝ 2 (volume.restrict Ω))
    (hU₀Lp : (U₀Lp : Euc[d] → ℝ) =ᵐ[volume.restrict Ω] ieqInitAux Phi C₀ u₀) :
    ‖U₀Lp - (dgProj hmesh 1 U₀Lp : Lp ℝ 2 (volume.restrict Ω))‖ ≤
      (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ (ieqInitAux Phi C₀ u₀) x‖ ^ 2) := by
  have hU₀_cd : ContDiff ℝ 1 (ieqInitAux Phi C₀ u₀) := by
    rw [contDiff_one_iff_fderiv]
    have hfd : ∀ x : Euc[d], HasFDerivAt (ieqInitAux Phi C₀ u₀)
        (((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) • fderiv ℝ u₀ x) x := fun x ↦ by
      have hPhi_d : HasDerivAt (fun w ↦ Phi w + C₀) (deriv Phi (u₀ x)) (u₀ x) :=
        ((hPhi.differentiable one_ne_zero (u₀ x)).hasDerivAt).add_const C₀
      have hsqrt_d : HasDerivAt (fun w ↦ Real.sqrt (Phi w + C₀))
          ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) (u₀ x) := by
        refine (HasDerivAt.sqrt hPhi_d (hpos (u₀ x)).ne').congr_deriv ?_
        rw [ieqAuxFactor_def]
        ring
      have hsm : ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) • fderiv ℝ u₀ x =
          (ContinuousLinearMap.toSpanSingleton ℝ
            ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x))).comp (fderiv ℝ u₀ x) := by
        ext v; simp [mul_comm]
      rw [hsm]
      exact hsqrt_d.hasFDerivAt.comp x ((hu₀.differentiable one_ne_zero x).hasFDerivAt)
    refine ⟨fun x ↦ (hfd x).differentiableAt, ?_⟩
    rw [show fderiv ℝ (ieqInitAux Phi C₀ u₀) =
        fun x ↦ ((1 / 2 : ℝ) * ieqAuxFactor Phi C₀ (u₀ x)) • fderiv ℝ u₀ x from
      funext fun x ↦ (hfd x).fderiv]
    exact (continuous_const.mul ((continuous_ieqAuxFactor hPhi hpos).comp hu₀.continuous)).smul
      (hu₀.continuous_fderiv one_ne_zero)
  exact norm_sub_dgProj_p1_le_diam_mul_h1Seminorm hmesh hU₀_cd U₀Lp hU₀Lp

/-- **Shift-parameter reduction of the Remark 3.1 $P^1$ projection error upper bound**: increasing
$C_0$ ($C_1 < C_2$) strictly decreases the upper bound
$2^{d/2} h |U_0|_{H^1(\Omega)}$ for $U_0 = \sqrt{\Phi(u_0) + C_0}$. -/
theorem ieqInitAux_projErrorBound_lt_of_lt {d : ℕ} [NeZero d]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Phi : ℝ → ℝ} {C₁ C₂ : ℝ} {u₀ : Euc[d] → ℝ}
    (hPhi : ContDiff ℝ 1 Phi) (hu₀ : ContDiff ℝ 1 u₀)
    (hC₁ : ∀ x ∈ closure Ω, 0 < Phi (u₀ x) + C₁)
    (hC₁₂ : C₁ < C₂) (hx₀ : ∃ x ∈ Ω, deriv Phi (u₀ x) ≠ 0 ∧ ∇ u₀ x ≠ 0) :
    (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ (ieqInitAux Phi C₂ u₀) x‖ ^ 2) <
      (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ (ieqInitAux Phi C₁ u₀) x‖ ^ 2) := by
  have hpref_pos : 0 < (2 : ℝ) ^ ((d : ℝ) / 2) * FiniteElement.simplexMeshDiam mesh :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) hmesh.simplexMeshDiam_pos
  have hsq_lt := setIntegral_norm_sq_gradient_ieqInitAux_lt_of_lt hmesh.isOpen hPhi hu₀ hC₁
    hmesh.isCompact_closure hC₁₂ hx₀
  exact mul_lt_mul_of_pos_left
    (Real.sqrt_lt_sqrt (integral_nonneg fun _ ↦ sq_nonneg _) hsq_lt) hpref_pos

end ConvexPoincareAndProjectionError

/-! ### 2. Counterexample to Literal Equality in Remark 3.1 (``) -/

section ProjectionEqualityCounterexample

private lemma coord_zero_mem_polyFunSubmodule :
    (fun x : Euc[2] ↦ x 0) ∈ Module.polyFunSubmodule Euc[2] 1 := by
  rw [Module.mem_polyFunSubmodule_euclidean_iff]
  refine ⟨MvPolynomial.X (0 : Fin 2), ?_, fun x ↦ by simp⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  simp [MvPolynomial.totalDegree_X]

private lemma mvPoly_degree_le_one_midpoint (p : MvPolynomial (Fin 2) ℝ)
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ 1) (y z : Fin 2 → ℝ) :
    MvPolynomial.eval (y + z) p + MvPolynomial.eval (y - z) p = 2 * MvPolynomial.eval y p := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hp
  simp only [MvPolynomial.eval_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s 0 + s 1 ≤ 1 := by
    simpa [Finsupp.sum_fintype, Fin.sum_univ_two] using
      (MvPolynomial.le_totalDegree hs).trans hp
  have hprod : ∀ f : Fin 2 → ℝ, (∏ x ∈ s.support, f x ^ s x) = f 0 ^ s 0 * f 1 ^ s 1 := fun f ↦ by
    rw [Finset.prod_subset (Finset.subset_univ s.support)
      (fun x _ hx ↦ by simp [Finsupp.notMem_support_iff.mp hx]), Fin.prod_univ_two]
  rw [hprod (y + z), hprod (y - z), hprod y]
  simp only [Pi.add_apply, Pi.sub_apply]
  have h0_le : s 0 ≤ 1 := by omega
  have h1_le : s 1 ≤ 1 := by omega
  interval_cases h0 : s 0 <;> interval_cases h1 : s 1 <;> simp_all <;> ring

private lemma sq_coord_zero_not_mem_dgSubmodule_one :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    ∀ v : dgSubmodule hmesh 1,
      ¬ (((v : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) : Euc[2] → ℝ)
        =ᵐ[volume.restrict FiniteElement.TaylorHood.unitSquareOpen]
          fun x : Euc[2] ↦ (x 0) ^ 2) := by
  intro hmesh v hae
  let T := FiniteElement.TaylorHood.lowerTri 2 (by norm_num) 0 0
  have hT : T ∈ FiniteElement.TaylorHood.uniformTriMesh 2 (by norm_num) :=
    FiniteElement.TaylorHood.lowerTri_mem_uniformTriMesh (by norm_num) 0 0
  have hae_T : (fun x : Euc[2] ↦ (x 0) ^ 2) =ᵐ[volume.restrict (interior T.closedInterior)]
      (dgCellPoly hmesh hT v : Euc[2] → ℝ) := by
    have hsub : interior T.closedInterior ⊆
        T.closedInterior ∩ FiniteElement.TaylorHood.unitSquareOpen :=
      fun _ hx ↦ ⟨interior_subset hx, hmesh.interior_subset hT hx⟩
    have hres :
        (volume.restrict FiniteElement.TaylorHood.unitSquareOpen).restrict T.closedInterior =
          volume.restrict T.closedInterior := by
      have hae_set : (T.closedInterior ∩ FiniteElement.TaylorHood.unitSquareOpen : Set Euc[2])
          =ᵐ[volume] T.closedInterior := ae_eq_set.mpr
        ⟨by rw [Set.sdiff_eq_empty.mpr Set.inter_subset_left, measure_empty],
         measure_mono_null (Set.sdiff_subset_sdiff_right hsub)
           ((ae_eq_set.mp (FiniteElement.ae_eq_volume_interior_closedInterior T)).2)⟩
      rw [Measure.restrict_restrict (FiniteElement.isClosed_closedInterior T).measurableSet]
      exact Measure.restrict_congr_set hae_set
    have h3 : ((v : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen)) :
          Euc[2] → ℝ) =ᵐ[volume.restrict T.closedInterior] fun x : Euc[2] ↦ (x 0) ^ 2 :=
      hres ▸ ae_restrict_of_ae hae
    exact (Measure.restrict_congr_set
      (FiniteElement.ae_eq_volume_interior_closedInterior T)).symm ▸
      (h3.symm.trans (ae_eq_dgCellPoly hmesh hT v))
  have hc_poly : Continuous (dgCellPoly hmesh hT v : Euc[2] → ℝ) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule
      (dgCellPoly hmesh hT v).2).1.continuous
  have hc_quad : Continuous (fun x : Euc[2] ↦ (x 0) ^ 2) :=
    ((EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).continuous).pow 2
  have heq_on : Set.EqOn (fun x : Euc[2] ↦ (x 0) ^ 2)
      (dgCellPoly hmesh hT v : Euc[2] → ℝ) (interior T.closedInterior) :=
    Measure.eqOn_open_of_ae_eq hae_T isOpen_interior hc_quad.continuousOn hc_poly.continuousOn
  obtain ⟨x₀, hx₀⟩ := FiniteElement.nonempty_interior_closedInterior T
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let e₀ : Euc[2] := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let δ : Euc[2] := (r / 2) • e₀
  have hδ_norm : ‖δ‖ = r / 2 := by simp [δ, e₀, norm_smul, abs_of_pos hr_pos]
  have hx_plus : x₀ + δ ∈ interior T.closedInterior := hr_ball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hδ_norm]; linarith
  have hx_minus : x₀ - δ ∈ interior T.closedInterior := hr_ball <| by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hδ_norm]; linarith
  obtain ⟨p, hp_deg, hp_eval⟩ :=
    Module.mem_polyFunSubmodule_euclidean_iff.mp (dgCellPoly hmesh hT v).2
  have hmid_p : (dgCellPoly hmesh hT v : Euc[2] → ℝ) (x₀ + δ) +
      (dgCellPoly hmesh hT v : Euc[2] → ℝ) (x₀ - δ) =
      2 * (dgCellPoly hmesh hT v : Euc[2] → ℝ) x₀ := by
    rw [hp_eval (x₀ + δ), hp_eval (x₀ - δ), hp_eval x₀]
    exact mvPoly_degree_le_one_midpoint p hp_deg x₀.ofLp δ.ofLp
  rw [← heq_on hx_plus, ← heq_on hx_minus, ← heq_on hx₀] at hmid_p
  dsimp only at hmid_p
  have hplus0 : (x₀ + δ).ofLp 0 = x₀.ofLp 0 + r / 2 := by simp [δ, e₀]
  have hminus0 : (x₀ - δ).ofLp 0 = x₀.ofLp 0 - r / 2 := by simp [δ, e₀]
  rw [hplus0, hminus0] at hmid_p
  nlinarith [sq_pos_of_pos (half_pos hr_pos)]

/-- **Counterexample to literal equality in Remark 3.1 (``)**: on `unitSquareOpen`
with `uniformTriMesh 2` and $k = 1$, there exists no constant $C \in \mathbb{R}$ such that
$\|f - \Pi f\|_{L^2(\Omega)} = C h |f|_{H^1(\Omega)}$ holds for all $f \in C^1(\mathbb{R}^2)$:
$f_1(x) = x_0 \in P^1(\Omega)$ gives $0 = C h \cdot 1$ (forcing $C = 0$), whereas
$f_2(x) = x_0^2 \notin V_h$ has nonzero projection error. -/
theorem dgProj_sub_norm_ne_const_mul_h1Seminorm :
    let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
    let mesh := FiniteElement.TaylorHood.uniformTriMesh 2 (by norm_num)
    ¬ ∃ C : ℝ, ∀ f : Euc[2] → ℝ, ContDiff ℝ 1 f →
      ∀ fLp : Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen),
        (fLp : Euc[2] → ℝ) =ᵐ[volume.restrict FiniteElement.TaylorHood.unitSquareOpen] f →
          ‖fLp - (dgProj hmesh 1 fLp :
            Lp ℝ 2 (volume.restrict FiniteElement.TaylorHood.unitSquareOpen))‖ =
            C * FiniteElement.simplexMeshDiam mesh *
              Real.sqrt (∫ x in FiniteElement.TaylorHood.unitSquareOpen, ‖∇ f x‖ ^ 2) := by
  intro hmesh mesh ⟨C, hC⟩
  let Ω := FiniteElement.TaylorHood.unitSquareOpen
  let f₁ : Euc[2] → ℝ := fun x ↦ x 0
  have hf₁_cd : ContDiff ℝ 1 f₁ := (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff
  let v₁ : dgSubmodule hmesh 1 := dgPolyEmbed hmesh 1 ⟨f₁, coord_zero_mem_polyFunSubmodule⟩
  have h1 := hC f₁ hf₁_cd (v₁ : Lp ℝ 2 (volume.restrict Ω))
    (ae_eq_dgPolyEmbed hmesh 1 ⟨f₁, coord_zero_mem_polyFunSubmodule⟩)
  rw [dgProj_coe_self, sub_self, norm_zero] at h1
  have hgrad1 : ∀ x : Euc[2], ‖∇ f₁ x‖ ^ 2 = 1 := fun x ↦ by
    have hfd : fderiv ℝ f₁ x = (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ) :=
      (EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).hasFDerivAt.fderiv
    have hg : ∇ f₁ x = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      apply ext_inner_right ℝ
      intro w
      rw [inner_gradient_left, hfd]
      simp [EuclideanSpace.inner_single_left]
    rw [← real_inner_self_eq_norm_sq, hg, EuclideanSpace.inner_single_left]
    simp
  have hvol_pos : 0 < volume.real Ω :=
    ENNReal.toReal_pos (hmesh.isOpen.measure_pos volume hmesh.nonempty_domain).ne'
      hmesh.isBounded.measure_lt_top.ne
  have hseminorm1_pos : 0 < Real.sqrt (∫ x in Ω, ‖∇ f₁ x‖ ^ 2) := by
    simp_rw [hgrad1, setIntegral_const, smul_eq_mul, mul_one]
    exact Real.sqrt_pos.mpr hvol_pos
  have hC0 : C = 0 := by
    have hprod_ne : FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ f₁ x‖ ^ 2) ≠ 0 :=
      (mul_pos hmesh.simplexMeshDiam_pos hseminorm1_pos).ne'
    have h1' : C * (FiniteElement.simplexMeshDiam mesh *
        Real.sqrt (∫ x in Ω, ‖∇ f₁ x‖ ^ 2)) = 0 := by linarith
    exact (mul_eq_zero.mp h1').resolve_right hprod_ne
  let f₂ : Euc[2] → ℝ := fun x ↦ (x 0) ^ 2
  have hf₂_cd : ContDiff ℝ 1 f₂ :=
    ((EuclideanSpace.proj (0 : Fin 2) : Euc[2] →L[ℝ] ℝ).contDiff).pow 2
  have hfin_Ω : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (subset_closure (s := Ω))).trans_lt
        hmesh.isCompact_closure.measure_lt_top⟩
  obtain ⟨M, hM⟩ :=
    hmesh.isCompact_closure.exists_bound_of_continuousOn hf₂_cd.continuous.continuousOn
  have hf₂_mem : MemLp f₂ 2 (volume.restrict Ω) :=
    (memLp_top_of_bound hf₂_cd.continuous.aestronglyMeasurable M
      ((ae_restrict_iff' hmesh.isOpen.measurableSet).mpr
        (.of_forall fun x hx ↦ hM x (subset_closure hx)))).mono_exponent le_top
  let fLp₂ : Lp ℝ 2 (volume.restrict Ω) := hf₂_mem.toLp f₂
  have h2 := hC f₂ hf₂_cd fLp₂ hf₂_mem.coeFn_toLp
  rw [hC0, zero_mul, zero_mul, norm_eq_zero, sub_eq_zero] at h2
  have hae2 : (((dgProj hmesh 1 fLp₂ : dgSubmodule hmesh 1) : Lp ℝ 2 (volume.restrict Ω)) :
      Euc[2] → ℝ) =ᵐ[volume.restrict Ω] f₂ := h2 ▸ hf₂_mem.coeFn_toLp
  exact sq_coord_zero_not_mem_dgSubmodule_one (dgProj hmesh 1 fLp₂) hae2

end ProjectionEqualityCounterexample

/-! ### 3. Universal Refutation of Un-repaired Theorem 3.1 Unique Solvability -/

section Theorem31Refutation

/-- **Universal refutation of un-repaired Theorem 3.1 unique solvability**: dropping the strict
positivity hypothesis `∀ i, 0 < T.weights i` from `existsUnique_isLEQRKDGStep_dgSubmodule` yields
a false statement, refuted on `uniformTriMesh 2` by `zeroWeightAlgebraicallyStableTableau`. -/
theorem not_forall_existsUnique_isLEQRKDGStep_of_isAlgebraicallyStable :
    ¬ ∀ {d : ℕ} [NeZero d] {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
      (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) (k : ℕ) (a θ : ℝ)
      (bdryPartner : MeshSimplex[d] × Fin (d + 1) → (MeshSimplex[d] × Fin (d + 1)) × Euc[d])
      {Phi : ℝ → ℝ} {C₀ : ℝ} (hPhi : ContDiff ℝ 1 Phi) (hpos : ∀ w : ℝ, 0 < Phi w + C₀)
      {s : ℕ} (T : ButcherTableau s) (_hTc : IsConsistentTableau T)
      (_hT : T.IsAlgebraicallyStable)
      {τ : ℝ} (_hτ : 0 < τ)
      (u_star : Fin s → dgSubmodule hmesh k) (u_n U_nh : dgSubmodule hmesh k),
      ∃! step : LEQRKDGStageStep (dgSubmodule hmesh k) s,
        IsLEQRKDGStep T (dgBilinearForm hmesh k a θ bdryPartner) τ
          (fun i ↦ memLp_top_ieqAuxFactor_dgSubmodule hmesh k hPhi hpos (u_star i))
          u_n U_nh step := by
  intro hall
  let hmesh := FiniteElement.isConformingMesh_uniformTriMesh 2 (by norm_num)
  obtain ⟨_, _, huniq⟩ := hall hmesh 1 1 0 (fun p ↦ (p, 0))
    (contDiff_swiftHohenbergPotential 0.025 0) swiftHohenberg_benchmark_shift_pos
    zeroWeightAlgebraicallyStableTableau
    ⟨zeroWeightAlgebraicallyStableTableau_isNodeConsistent,
      zeroWeightAlgebraicallyStableTableau_isOrderTwo.isOrderOne⟩
    zeroWeightAlgebraicallyStableTableau_isAlgebraicallyStable
    one_pos (fun _ ↦ 0) 0 0
  obtain ⟨step₀, step₁, h0, h1, hne⟩ :=
    zeroWeightAlgebraicallyStableTableau_nonunique_homogeneous_step
  have hbil : dgBilinearForm hmesh 1 1 0 (fun p ↦ (p, 0)) = dgBilinearFormNeumann hmesh 1 1 := by
    ext w v
    exact dgBilinearForm_zero_eq_neumann hmesh 1 1 (fun p ↦ (p, 0)) w v
  rw [hbil] at huniq
  exact hne ((huniq step₀ h0).trans (huniq step₁ h1).symm)

end Theorem31Refutation

/-! ### 4. Unique Solvability of Remark 3.2 Closed Linear System -/

section Remark32UniqueSolvability

/-- **Unique solvability of the Remark 3.2 closed linear stage system**: for any algebraically
stable Butcher tableau `T` with strictly positive weights `∀ i, 0 < T.weights i`, symmetric
bilinear form `G`, and `0 < τ`, the closed linear system in $(\xi, \tilde{q})$ admits a unique
solution. -/
theorem existsUnique_closedLinearSystem {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {Vh : Submodule ℝ (Lp ℝ 2 μ)} [FiniteDimensional ℝ Vh] {s : ℕ}
    (T : ButcherTableau s) (hT : T.IsAlgebraicallyStable)
    (hb : ∀ i : Fin s, 0 < T.weights i)
    (G : Vh →ₗ[ℝ] Vh →ₗ[ℝ] ℝ) (hG_symm : ∀ w v : Vh, G w v = G v w)
    {τ : ℝ} (hτ : 0 < τ)
    {H_star : Fin s → α → ℝ} (hH : ∀ i : Fin s, MemLp (H_star i) (∞ : ℝ≥0∞) μ)
    (u_n U_nh : Vh) :
    ∃! p : (Fin s → Vh) × (Fin s → Vh),
      (∀ i : Fin s, ∀ φ : Vh,
        ⟪(p.1 i : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ +
          (τ / 2 : ℝ) * ∑ j : Fin s, T.matrix i j *
            (∫ x, H_star i x * H_star j x * (p.1 j : Lp ℝ 2 μ) x * (φ : Lp ℝ 2 μ) x ∂μ) +
          G (p.2 i) φ = -⟪lpSmulTop (hH i) (U_nh : Lp ℝ 2 μ), (φ : Lp ℝ 2 μ)⟫_ℝ) ∧
      (∀ i : Fin s, ∀ ψ : Vh,
        τ * ∑ j : Fin s, T.matrix i j * G (p.1 j) ψ -
          ⟪(p.2 i : Lp ℝ 2 μ), (ψ : Lp ℝ 2 μ)⟫_ℝ = -G u_n ψ) := by
  let : CompleteSpace Vh := FiniteDimensional.completeSpace ℝ Vh
  let step := leqrkDGStep T hT hb G hG_symm hτ hH u_n U_nh
  have hstep := isLEQRKDGStep_leqrkDGStep T hT hb G hG_symm hτ hH u_n U_nh
  refine ⟨(step.ξ, step.qTilde), ?_, ?_⟩
  · refine (isLEQRKDGStage_iff_closedLinearSystem T G τ hH u_n U_nh step.ξ step.qTilde).mp ?_
    obtain ⟨_, _, _, _, h37a, h37b, h37c, h38a, h38b⟩ := hstep
    refine ⟨fun i φ ↦ ?_, fun i ψ ↦ ?_⟩
    · have ha := h37a i φ
      rw [h38b i] at ha
      simp_rw [h37c] at ha
      exact ha
    · have hb' := h37b i ψ
      rw [h38a i] at hb'
      exact hb'
  · rintro ⟨ξ, q_tilde⟩ hsys
    obtain ⟨h37a, h37b⟩ :=
      (isLEQRKDGStage_iff_closedLinearSystem T G τ hH u_n U_nh ξ q_tilde).mpr hsys
    let l : Fin s → Lp ℝ 2 μ := fun i ↦ (1 / 2 : ℝ) • lpSmulTop (hH i) (ξ i : Lp ℝ 2 μ)
    let uTilde : Fin s → Vh := fun i ↦ u_n + τ • ∑ j : Fin s, T.matrix i j • ξ j
    let auxTilde : Fin s → Lp ℝ 2 μ := fun i ↦
      (U_nh : Lp ℝ 2 μ) + τ • ∑ j : Fin s, T.matrix i j • l j
    let uNext : Vh := u_n + τ • ∑ i : Fin s, T.weights i • ξ i
    let auxRawNext : Lp ℝ 2 μ := (U_nh : Lp ℝ 2 μ) + τ • ∑ i : Fin s, T.weights i • l i
    let step' : LEQRKDGStageStep Vh s :=
      { ξ := ξ, qTilde := q_tilde, uTilde := uTilde, l := l, auxTilde := auxTilde,
        uNext := uNext, qNext := dgDiscreteOp G uNext, auxRawNext := auxRawNext,
        auxNext := Vh.orthogonalProjectionOnto auxRawNext }
    have hstep' : IsLEQRKDGStep T G τ hH u_n U_nh step' :=
      ⟨rfl, rfl, rfl, rfl, h37a, h37b, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have heq := eq_leqrkDGStep_of_isLEQRKDGStep T hT hb G hG_symm hτ hH hstep'
    exact Prod.ext (congrArg LEQRKDGStageStep.ξ heq) (congrArg LEQRKDGStageStep.qTilde heq)

end Remark32UniqueSolvability

/-! ### 5. Examples 4.1–4.2 Forced Stage-Time Discrepancy (`t^n + b_i τ` vs `t^n + c_i τ`) -/

section ForcedStageTimeDiscrepancy

/-- **Examples 4.1–4.2 forced stage-time quadrature discrepancy**: evaluating source terms at
$t^n + b_i \tau$ instead of the stage abscissae $t^n + c_i \tau$ for `gaussLegendreTwoTableau`
yields $\sum_{i=0}^1 b_i b_i^2 = 1/4 \ne 1/3$ (violating third-order quadrature), whereas the
true stage nodes satisfy quadrature order $B(4)$. -/
theorem gaussLegendreTwo_weightNode_quadrature_order_two_only :
    (∑ i : Fin 2, gaussLegendreTwoTableau.weights i *
      (gaussLegendreTwoTableau.weights i) ^ 2) = 1 / 4 ∧
    (∑ i : Fin 2, gaussLegendreTwoTableau.weights i *
      (gaussLegendreTwoTableau.weights i) ^ 2) ≠ 1 / 3 ∧
    gaussLegendreTwoTableau.HasQuadratureOrder 4 := by
  have hsum : (∑ i : Fin 2, gaussLegendreTwoTableau.weights i *
      (gaussLegendreTwoTableau.weights i) ^ 2) = 1 / 4 := by
    rw [Fin.sum_univ_two]
    simp
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num, gaussLegendreTwoTableau_isOrderFour.hasQuadratureOrder_four⟩

end ForcedStageTimeDiscrepancy

/-! ### 6. Concrete Periodic Boundary Pairing Witness on the 1D Reference Interval -/

section PeriodicBoundaryPairingWitness1D

private lemma barycentricCoord_refSimplex_one (x : Euc[1]) :
    FiniteElement.barycentricCoord (FiniteElement.refSimplex 1) 0 x = 1 - x 0 ∧
      FiniteElement.barycentricCoord (FiniteElement.refSimplex 1) 1 x = x 0 := by
  let T := FiniteElement.refSimplex 1
  have hx_line : x = AffineMap.lineMap (T.points 0) (T.points 1) (x.ofLp 0) := by
    ext i
    fin_cases i
    dsimp only [T]
    rw [AffineMap.lineMap_apply, FiniteElement.refSimplex_points_zero, ← Fin.succ_zero_eq_one,
      FiniteElement.refSimplex_points_succ]
    simp
  have heval : ∀ i : Fin 2, FiniteElement.barycentricCoord T i x =
      AffineMap.lineMap (FiniteElement.barycentricCoord T i (T.points 0))
        (FiniteElement.barycentricCoord T i (T.points 1)) (x.ofLp 0) := fun i ↦ by
    conv_lhs => rw [hx_line]
    exact (FiniteElement.barycentricCoord T i).apply_lineMap _ _ _
  refine ⟨?_, ?_⟩
  · rw [heval 0, FiniteElement.barycentricCoord_apply_vertex,
      FiniteElement.barycentricCoord_apply_vertex]
    simp only [Fin.isValue, ↓reduceIte, zero_ne_one, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring
  · rw [heval 1, FiniteElement.barycentricCoord_apply_vertex,
      FiniteElement.barycentricCoord_apply_vertex]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, smul_eq_mul]
    ring

private lemma simplexFace_refSimplex_one_zero :
    FiniteElement.simplexFace (FiniteElement.refSimplex 1) 0 =
      {EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} := by
  ext x
  rw [FiniteElement.mem_simplexFace_iff, Set.mem_singleton_iff]
  obtain ⟨hb0, hb1⟩ := barycentricCoord_refSimplex_one x
  rw [hb0]
  constructor
  · rintro ⟨_, h0⟩
    ext i
    fin_cases i
    simp
    linarith
  · rintro rfl
    refine ⟨(FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg _ _).mpr
      fun j ↦ ?_, by simp⟩
    fin_cases j <;> simp [hb0, hb1]

private lemma simplexFace_refSimplex_one_one :
    FiniteElement.simplexFace (FiniteElement.refSimplex 1) 1 = {0} := by
  ext x
  rw [FiniteElement.mem_simplexFace_iff, Set.mem_singleton_iff]
  obtain ⟨hb0, hb1⟩ := barycentricCoord_refSimplex_one x
  rw [hb1]
  constructor
  · rintro ⟨_, h1⟩
    ext i
    fin_cases i
    simpa using h1
  · rintro rfl
    refine ⟨(FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg _ _).mpr
      fun j ↦ ?_, by simp⟩
    fin_cases j <;> simp [hb0, hb1]

private lemma simplexOutwardNormal_refSimplex_one_swap :
    FiniteElement.simplexOutwardNormal (FiniteElement.refSimplex 1) 0 =
      -FiniteElement.simplexOutwardNormal (FiniteElement.refSimplex 1) 1 := by
  rw [FiniteElement.simplexOutwardNormal_def, FiniteElement.simplexOutwardNormal_def,
    FiniteElement.simplexAltitude_def, FiniteElement.simplexAltitude_def]
  have hgrad : FiniteElement.affineGrad
      (FiniteElement.barycentricCoord (FiniteElement.refSimplex 1) 0) =
      -FiniteElement.affineGrad
        (FiniteElement.barycentricCoord (FiniteElement.refSimplex 1) 1) := by
    have haff : FiniteElement.barycentricCoord (FiniteElement.refSimplex 1) 0 =
        AffineMap.const ℝ Euc[1] 1 +
          (-1 : ℝ) • FiniteElement.barycentricCoord (FiniteElement.refSimplex 1) 1 := by
      ext x
      obtain ⟨h0, h1⟩ := barycentricCoord_refSimplex_one x
      simp [h0, h1]; ring
    rw [haff, FiniteElement.affineGrad_add, FiniteElement.affineGrad_const,
      FiniteElement.affineGrad_smul, zero_add, neg_one_smul]
  rw [hgrad, norm_neg, smul_neg]

private lemma refSimplex_one_endpoint_mem_closure_interior (b : Bool) :
    (if b then EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0) ∈
      closure (interior (FiniteElement.refSimplex 1).closedInterior) := by
  let T := FiniteElement.refSimplex 1
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let seq : ℕ → Euc[1] := fun n ↦
    (if b then (1 - (n + 2 : ℝ)⁻¹) else (n + 2 : ℝ)⁻¹) • e₀
  let openBox : Set Euc[1] := {y : Euc[1] | 0 < y.ofLp 0 ∧ y.ofLp 0 < 1}
  have hbox_open : IsOpen openBox :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1) : Euc[1] →L[ℝ] ℝ).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1) : Euc[1] →L[ℝ] ℝ).continuous continuous_const)
  have hbox_sub : openBox ⊆ interior T.closedInterior := by
    refine hbox_open.subset_interior_iff.mpr fun y ⟨hy0, hy1⟩ ↦ ?_
    refine (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T y).mpr fun j ↦ ?_
    obtain ⟨hb0, hb1⟩ := barycentricCoord_refSimplex_one y
    fin_cases j <;> dsimp only [T] <;> simp [hb0, hb1] <;> linarith
  have hmem : ∀ n : ℕ, seq n ∈ interior T.closedInterior := fun n ↦ by
    refine hbox_sub ⟨?_, ?_⟩
    · have hpos : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hlt1 : (n + 2 : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      cases b <;> simp [seq, e₀] <;> linarith
    · have hpos : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hlt1 : (n + 2 : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      cases b <;> simp [seq, e₀] <;> linarith
  have htend : Tendsto seq atTop
      (𝓝 (if b then EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0)) := by
    have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    cases b
    · simpa [seq, e₀] using hinv.smul_const e₀
    · simpa [seq, e₀] using ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).smul_const e₀
  exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)

private lemma refSimplex_one_endpoint_notMem_interior (b : Bool) :
    (if b then EuclideanSpace.single (0 : Fin 1) (1 : ℝ) else 0) ∉
      interior (FiniteElement.refSimplex 1).closedInterior := by
  intro hint
  let T := FiniteElement.refSimplex 1
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
  let dir : Euc[1] := if b then (r / 2) • e₀ else -(r / 2) • e₀
  have hdir_norm : ‖dir‖ = r / 2 := by
    cases b <;> simp [dir, e₀, norm_smul, abs_of_pos hr_pos]
  have hpt_mem : ((if b then e₀ else 0) + dir) ∈ T.closedInterior :=
    interior_subset (hr_ball <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hdir_norm]; linarith)
  have hb_nn := (FiniteElement.mem_closedInterior_iff_barycentricCoord_nonneg T _).mp hpt_mem
  obtain ⟨hb0, hb1⟩ := barycentricCoord_refSimplex_one ((if b then e₀ else 0) + dir)
  cases b
  · have h1 := hb_nn 1
    dsimp only [T] at h1
    rw [hb1] at h1
    simp [dir, e₀] at h1
    linarith
  · have h0 := hb_nn 0
    dsimp only [T] at h0
    rw [hb0] at h0
    simp [dir, e₀] at h0
    linarith

/-- **Concrete periodic boundary pairing witness**: on the 1D reference unit interval simplex mesh
`{refSimplex 1}`, swapping the left endpoint facet `(refSimplex 1, 1)` at $x = 0$ and the right
endpoint facet `(refSimplex 1, 0)` at $x = 1$ with shifts $\pm e_0$ satisfies
`IsPeriodicBoundaryPairing`. -/
theorem exists_isPeriodicBoundaryPairing_singleton_1d :
    let T := FiniteElement.refSimplex 1
    let Ω := interior T.closedInterior
    let mesh : Finset MeshSimplex[1] := {T}
    ∃ bdryPartner : MeshSimplex[1] × Fin 2 → (MeshSimplex[1] × Fin 2) × Euc[1],
      IsPeriodicBoundaryPairing Ω mesh bdryPartner := by
  intro T Ω mesh
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let bdryPartner : MeshSimplex[1] × Fin 2 → (MeshSimplex[1] × Fin 2) × Euc[1] :=
    fun p ↦ if p.2 = 0 then ((T, 1), -e₀) else ((T, 0), e₀)
  have hmem_bdry : ∀ i : Fin 2, (T, i) ∈ FiniteElement.boundaryMeshFacets Ω mesh := fun i ↦ by
    rw [FiniteElement.mem_boundaryMeshFacets_iff]
    refine ⟨Finset.mem_singleton_self T, fun x hx ↦ ?_⟩
    fin_cases i
    · change x ∈ FiniteElement.simplexFace (FiniteElement.refSimplex 1) 0 at hx
      rw [simplexFace_refSimplex_one_zero, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨by simpa using refSimplex_one_endpoint_mem_closure_interior true,
        by rw [interior_interior]; simpa using refSimplex_one_endpoint_notMem_interior true⟩
    · change x ∈ FiniteElement.simplexFace (FiniteElement.refSimplex 1) 1 at hx
      rw [simplexFace_refSimplex_one_one, Set.mem_singleton_iff] at hx
      subst hx
      exact ⟨by simpa using refSimplex_one_endpoint_mem_closure_interior false,
        by rw [interior_interior]; simpa using refSimplex_one_endpoint_notMem_interior false⟩
  refine ⟨bdryPartner, fun p hp ↦ ?_⟩
  rw [FiniteElement.mem_boundaryMeshFacets_iff, Finset.mem_singleton] at hp
  rcases hp with ⟨hp1, _⟩
  rcases p with ⟨K, i⟩
  dsimp only at hp1
  subst hp1
  fin_cases i
  · refine ⟨hmem_bdry 1, ?_, ?_, ?_⟩
    · simp [bdryPartner]
    · dsimp only [bdryPartner, T]
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      exact Eq.symm (by rw [simplexOutwardNormal_refSimplex_one_swap, neg_neg])
    · dsimp only [bdryPartner, T, e₀]
      simp [simplexFace_refSimplex_one_zero, simplexFace_refSimplex_one_one]
  · refine ⟨hmem_bdry 0, ?_, ?_, ?_⟩
    · simp [bdryPartner]
    · dsimp only [bdryPartner, T]
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact simplexOutwardNormal_refSimplex_one_swap
    · dsimp only [bdryPartner, T, e₀]
      simp [simplexFace_refSimplex_one_zero, simplexFace_refSimplex_one_one]

end PeriodicBoundaryPairingWitness1D

end Papers.arxiv_2101_00152

end
