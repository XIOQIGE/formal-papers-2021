module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernd Hofmann, Peter Mathé, "The degree of
   ill-posedness of composite linear ill-posed problems with focus on the impact of the
   non-compact Hausdorff moment operator", arXiv:2111.01036, https://arxiv.org/abs/2111.01036,
   DOI: https://doi.org/10.1553/etna_vol57s1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreBasis
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2111_01036.Operators
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.MinMax

/-!
# Fredholm Integral Operators on $L^2(0, 1)$ and Rank-One Non-Smooth Example

This module formalizes the Fredholm integral operator $[G x](s) = \int_0^1 k(s, t) x(t)\,dt$ on
$L^2(0, 1)$ for square-integrable kernels $k \in L^2((0, 1)^2)$ and the rank-one non-smooth
kernel $k(s, t) = (s - \tfrac{1}{2})_+ (t - \tfrac{1}{2})_+$ from Section 4 (`\label{sec:kernel}`,
lines 688–732) of Hofmann and Mathé (`arXiv:2111.01036`).

## Main declarations

- `Papers.«arxiv-2111.01036».fredholmIntegralOp`,
  `Papers.«arxiv-2111.01036».fredholmIntegralOp_coeFn_ae`,
  `Papers.«arxiv-2111.01036».norm_fredholmIntegralOp_le`,
  `Papers.«arxiv-2111.01036».inner_fredholmIntegralOp_eq_integral`: Fredholm integral operator
  $[G x](s) = \int_0^1 k(s, t) x(t)\,dt$ on $L^2(0, 1)$ for $k \in L^2((0, 1)^2)$, its norm
  bound, and its inner-product bilinear integral formula.
- `Papers.«arxiv-2111.01036».rankOneHalfKernel`,
  `Papers.«arxiv-2111.01036».memLp_rankOneHalfKernel`,
  `Papers.«arxiv-2111.01036».singularValue_rankOneHalfOp_zero`,
  `Papers.«arxiv-2111.01036».singularValue_rankOneHalfOp_succ`,
  `Papers.«arxiv-2111.01036».counterexample_rankOneHalf_sigma_zero_ne_one`: rank-one non-smooth
  kernel $k(s, t) = (s - \tfrac{1}{2})_+ (t - \tfrac{1}{2})_+$ with exact singular values
  $\sigma_0(G) = \tfrac{1}{24}$ and $\sigma_i(G) = 0$ ($i \ge 1$).

## Source correspondence

- `HM-arxiv.tex`, Section 4 (`\label{sec:kernel}`, lines 688–732).

## Formalization Notes

- In Section 4 (`HM-arxiv.tex`, lines 740–742), the rank-one kernel
  $k(s, t) = (s - 1/2)_+ (t - 1/2)_+$ on $[0, 1]^2$ is stated to have leading singular value
  $\sigma_1 = 1$ (1-indexed). Since $\int_0^1 (s - 1/2)_+^2\,ds = 1/24$, the exact leading
  singular value is $\sigma_0(G) = 1/24 \ne 1$ (`singularValue_rankOneHalfOp_zero`,
  `counterexample_rankOneHalf_sigma_zero_ne_one`).
-/

namespace Papers.arxiv_2111_01036

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial Real

private abbrev unitMeasure : Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)

private instance instIsFiniteMeasureUnitMeasure : IsFiniteMeasure unitMeasure :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩

private lemma intervalIntegral_eq_integral_unit (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t, f t ∂unitMeasure := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma norm_l2Unit_sq_eq_intervalIntegral (x : L2Unit) :
    ‖x‖ ^ 2 = ∫ t in (0 : ℝ)..1, (x t) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, sq]

private lemma inner_l2Unit_eq_intervalIntegral (x y : L2Unit) :
    ⟪x, y⟫_ℝ = ∫ t in (0 : ℝ)..1, x t * y t := by
  rw [L2.inner_def, intervalIntegral_eq_integral_unit]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

section FredholmOperator

private noncomputable def kernelL2Norm (k : ℝ → ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ q : ℝ × ℝ, (Function.uncurry k q) ^ 2 ∂(unitMeasure.prod unitMeasure))

private lemma integrable_uncurry_sq_of_memLp {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) :
    Integrable (fun q : ℝ × ℝ ↦ (Function.uncurry k q) ^ 2) (unitMeasure.prod unitMeasure) :=
  (memLp_two_iff_integrable_sq hk.aestronglyMeasurable).1 hk

private lemma integrable_l2Unit_sq (x : L2Unit) :
    Integrable (fun t : ℝ ↦ (x t) ^ 2) unitMeasure :=
  (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable x)).1 (Lp.memLp x)

private lemma ae_memLp_slice_of_memLp {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) :
    ∀ᵐ s ∂unitMeasure, MemLp (k s) 2 unitMeasure := by
  have hsq := integrable_uncurry_sq_of_memLp hk
  have hae_meas : ∀ᵐ s ∂unitMeasure, AEStronglyMeasurable (k s) unitMeasure :=
    hk.aestronglyMeasurable.prodMk_left
  filter_upwards [hae_meas, hsq.prod_right_ae] with s hs_meas hs_int
  exact (memLp_two_iff_integrable_sq hs_meas).2 hs_int

private lemma integrable_kernel_mul_l2Unit {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) (x : L2Unit) :
    ∀ᵐ s ∂unitMeasure, Integrable (fun t ↦ k s t * x t) unitMeasure := by
  filter_upwards [ae_memLp_slice_of_memLp hk] with s hks
  exact hks.integrable_mul (Lp.memLp x)

private lemma memLp_fredholm_apply {k : ℝ → ℝ → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) (x : L2Unit) :
    MemLp (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, k s t * x t) 2 unitMeasure := by
  have hsq := integrable_uncurry_sq_of_memLp hk
  have hae_meas :
      AEStronglyMeasurable (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, k s t * x t) unitMeasure := by
    have hmeas_prod : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ k q.1 q.2 * x q.2)
        (unitMeasure.prod unitMeasure) :=
      hk.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable x).comp_snd)
    simpa only [intervalIntegral_eq_integral_unit] using hmeas_prod.integral_prod_right'
  refine (memLp_two_iff_integrable_sq hae_meas).2 ?_
  have hdom : Integrable (fun s : ℝ ↦ (∫ t, (k s t) ^ 2 ∂unitMeasure) * ‖x‖ ^ 2) unitMeasure :=
    hsq.integral_prod_left.mul_const (‖x‖ ^ 2)
  refine hdom.mono' (hae_meas.pow 2) ?_
  filter_upwards [ae_memLp_slice_of_memLp hk] with s hks
  have hcs := abs_real_inner_le_norm (hks.toLp (k s)) x
  have hinner : inner ℝ (hks.toLp (k s)) x = ∫ t in (0 : ℝ)..1, k s t * x t := by
    rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
      intervalIntegral_eq_integral_unit]
    exact integral_congr_ae (μ := unitMeasure)
      (f := fun t ↦ (hks.toLp (k s)) t * x t) (g := fun t ↦ k s t * x t)
      (hks.coeFn_toLp.mono fun t ht ↦ congrArg (· * x t) ht)
  have hnorm_ks : ‖hks.toLp (k s)‖ ^ 2 = ∫ t, (k s t) ^ 2 ∂unitMeasure := by
    rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
    exact integral_congr_ae (μ := unitMeasure)
      (f := fun t ↦ ((hks.toLp (k s)) t) ^ 2) (g := fun t ↦ (k s t) ^ 2)
      (hks.coeFn_toLp.mono fun t ht ↦ congrArg (· ^ 2) ht)
  rw [hinner] at hcs
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  calc (∫ t in (0 : ℝ)..1, k s t * x t) ^ 2
      ≤ (‖hks.toLp (k s)‖ * ‖x‖) ^ 2 := by
        nlinarith [abs_nonneg (∫ t in (0 : ℝ)..1, k s t * x t),
          sq_abs (∫ t in (0 : ℝ)..1, k s t * x t),
          mul_nonneg (norm_nonneg (hks.toLp (k s))) (norm_nonneg x)]
    _ = ‖hks.toLp (k s)‖ ^ 2 * ‖x‖ ^ 2 := by ring
    _ = (∫ t, (k s t) ^ 2 ∂unitMeasure) * ‖x‖ ^ 2 := by rw [hnorm_ks]

private noncomputable def fredholmIntegralLinearMap (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) : L2Unit →ₗ[ℝ] L2Unit where
  toFun x := (memLp_fredholm_apply hk x).toLp (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, k s t * x t)
  map_add' x y := Lp.ext <| by
    filter_upwards [(memLp_fredholm_apply hk (x + y)).coeFn_toLp,
      Lp.coeFn_add ((memLp_fredholm_apply hk x).toLp (fun s ↦ ∫ t in (0 : ℝ)..1, k s t * x t))
        ((memLp_fredholm_apply hk y).toLp (fun s ↦ ∫ t in (0 : ℝ)..1, k s t * y t)),
      (memLp_fredholm_apply hk x).coeFn_toLp,
      (memLp_fredholm_apply hk y).coeFn_toLp,
      integrable_kernel_mul_l2Unit hk x,
      integrable_kernel_mul_l2Unit hk y] with s h1 h2 h3 h4 hix hiy
    rw [h1, h2, Pi.add_apply, h3, h4, intervalIntegral_eq_integral_unit,
      intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit, ← integral_add hix hiy]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add x y] with t ht
    rw [ht, Pi.add_apply, mul_add]
  map_smul' r x := Lp.ext <| by
    filter_upwards [(memLp_fredholm_apply hk (r • x)).coeFn_toLp,
      Lp.coeFn_smul r ((memLp_fredholm_apply hk x).toLp (fun s ↦ ∫ t in (0 : ℝ)..1, k s t * x t)),
      (memLp_fredholm_apply hk x).coeFn_toLp] with s h1 h2 h3
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 ⊢
    rw [h1, h2, h3, intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul r x] with t ht
    rw [ht, Pi.smul_apply, smul_eq_mul]; ring

private lemma fredholmIntegralLinearMap_norm_le (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2 (unitMeasure.prod unitMeasure)) (x : L2Unit) :
    ‖fredholmIntegralLinearMap k hk x‖ ≤ kernelL2Norm k * ‖x‖ := by
  have hL : fredholmIntegralLinearMap k hk x =
      (memLp_fredholm_apply hk x).toLp (fun s : ℝ ↦ ∫ t in (0 : ℝ)..1, k s t * x t) := rfl
  have hsq_int : 0 ≤ ∫ q : ℝ × ℝ, (Function.uncurry k q) ^ 2 ∂(unitMeasure.prod unitMeasure) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsq : ‖fredholmIntegralLinearMap k hk x‖ ^ 2 ≤ (kernelL2Norm k * ‖x‖) ^ 2 := by
    have hcoe : ∀ᵐ s ∂unitMeasure,
        (fredholmIntegralLinearMap k hk x s) ^ 2 = (∫ t in (0 : ℝ)..1, k s t * x t) ^ 2 :=
      (memLp_fredholm_apply hk x).coeFn_toLp.mono fun s hs ↦ by
        rw [hL, hs]
    rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
      integral_congr_ae hcoe, mul_pow]
    have hker_sq : kernelL2Norm k ^ 2 =
        ∫ q : ℝ × ℝ, (Function.uncurry k q) ^ 2 ∂(unitMeasure.prod unitMeasure) :=
      Real.sq_sqrt hsq_int
    rw [hker_sq]
    have hsq_k := integrable_uncurry_sq_of_memLp hk
    have hpt : ∀ᵐ s ∂unitMeasure,
        (∫ t in (0 : ℝ)..1, k s t * x t) ^ 2 ≤ (∫ t, (k s t) ^ 2 ∂unitMeasure) * ‖x‖ ^ 2 := by
      filter_upwards [ae_memLp_slice_of_memLp hk] with s hks
      have hcs := abs_real_inner_le_norm (hks.toLp (k s)) x
      have hinner : inner ℝ (hks.toLp (k s)) x = ∫ t in (0 : ℝ)..1, k s t * x t := by
        rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit,
          intervalIntegral_eq_integral_unit]
        exact integral_congr_ae (μ := unitMeasure)
          (f := fun t ↦ (hks.toLp (k s)) t * x t) (g := fun t ↦ k s t * x t)
          (hks.coeFn_toLp.mono fun t ht ↦ congrArg (· * x t) ht)
      have hnorm_ks : ‖hks.toLp (k s)‖ ^ 2 = ∫ t, (k s t) ^ 2 ∂unitMeasure := by
        rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
        exact integral_congr_ae (μ := unitMeasure)
          (f := fun t ↦ ((hks.toLp (k s)) t) ^ 2) (g := fun t ↦ (k s t) ^ 2)
          (hks.coeFn_toLp.mono fun t ht ↦ congrArg (· ^ 2) ht)
      rw [hinner] at hcs
      calc (∫ t in (0 : ℝ)..1, k s t * x t) ^ 2
          ≤ (‖hks.toLp (k s)‖ * ‖x‖) ^ 2 := by
            nlinarith [abs_nonneg (∫ t in (0 : ℝ)..1, k s t * x t),
              sq_abs (∫ t in (0 : ℝ)..1, k s t * x t),
              mul_nonneg (norm_nonneg (hks.toLp (k s))) (norm_nonneg x)]
        _ = ‖hks.toLp (k s)‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ = (∫ t, (k s t) ^ 2 ∂unitMeasure) * ‖x‖ ^ 2 := by rw [hnorm_ks]
    have hint_lhs :
        Integrable (fun s : ℝ ↦ (∫ t in (0 : ℝ)..1, k s t * x t) ^ 2) unitMeasure :=
      (memLp_two_iff_integrable_sq (memLp_fredholm_apply hk x).aestronglyMeasurable).1
        (memLp_fredholm_apply hk x)
    refine (integral_mono_ae hint_lhs
      (hsq_k.integral_prod_left.mul_const (‖x‖ ^ 2)) hpt).trans_eq ?_
    rw [integral_mul_const, MeasureTheory.integral_prod _ hsq_k]
  have hmul_nn : 0 ≤ kernelL2Norm k * ‖x‖ := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg (fredholmIntegralLinearMap k hk x)]

/-- The Fredholm integral operator $[G x](s) = \int_0^1 k(s, t) x(t)\,dt$ on $L^2(0, 1)$
for a square-integrable kernel $k \in L^2((0, 1)^2)$ (`\label{sec:kernel}`, lines 695–697). -/
def fredholmIntegralOp (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    L2Unit →L[ℝ] L2Unit :=
  LinearMap.mkContinuous (fredholmIntegralLinearMap k hk) (kernelL2Norm k)
    (fredholmIntegralLinearMap_norm_le k hk)

/-- Almost-everywhere evaluation of `fredholmIntegralOp k hk x` on $(0, 1)$. -/
theorem fredholmIntegralOp_coeFn_ae (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))))
    (x : L2Unit) :
    ∀ᵐ s ∂MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1),
      fredholmIntegralOp k hk x s = ∫ t in (0 : ℝ)..1, k s t * x t :=
  (memLp_fredholm_apply hk x).coeFn_toLp

/-- Operator norm bound `‖fredholmIntegralOp k hk‖ ≤ √(∫_{(0,1)²} k(s,t)² d(s,t))`. -/
theorem norm_fredholmIntegralOp_le (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))) :
    ‖fredholmIntegralOp k hk‖ ≤
      Real.sqrt (∫ q : ℝ × ℝ, (Function.uncurry k q) ^ 2 ∂
        ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)))) :=
  LinearMap.mkContinuous_norm_le (fredholmIntegralLinearMap k hk) (Real.sqrt_nonneg _)
    (fredholmIntegralLinearMap_norm_le k hk)

/-- Inner-product representation $\langle G_k x, y \rangle_{L^2(0, 1)} =
\int_{(0, 1)^2} k(s, t) x(t) y(s)\,d(s, t)$ for $k \in L^2((0, 1)^2)$ and $x, y \in L^2(0, 1)$. -/
theorem inner_fredholmIntegralOp_eq_integral (k : ℝ → ℝ → ℝ)
    (hk : MemLp (Function.uncurry k) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))))
    (x y : L2Unit) :
    ⟪fredholmIntegralOp k hk x, y⟫_ℝ =
      ∫ q : ℝ × ℝ, k q.1 q.2 * x q.2 * y q.1 ∂
        ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
          (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  rw [inner_l2Unit_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae : (fun s : ℝ ↦ fredholmIntegralOp k hk x s * y s) =ᵐ[unitMeasure]
      fun s : ℝ ↦ ∫ t, k s t * x t * y s ∂unitMeasure := by
    filter_upwards [fredholmIntegralOp_coeFn_ae k hk x] with s hs
    rw [hs, intervalIntegral_eq_integral_unit, ← integral_mul_const]
  rw [integral_congr_ae hae]
  have hint : Integrable (fun q : ℝ × ℝ ↦ k q.1 q.2 * x q.2 * y q.1)
      (unitMeasure.prod unitMeasure) := by
    have hsq_k := integrable_uncurry_sq_of_memLp hk
    have hsq_xy : Integrable (fun q : ℝ × ℝ ↦ (y q.1) ^ 2 * (x q.2) ^ 2)
        (unitMeasure.prod unitMeasure) :=
      (integrable_l2Unit_sq y).mul_prod (integrable_l2Unit_sq x)
    have hdom := (hsq_k.add hsq_xy).div_const 2
    have hmeas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ k q.1 q.2 * x q.2 * y q.1)
        (unitMeasure.prod unitMeasure) :=
      (hk.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable x).comp_snd)).mul
        ((Lp.aestronglyMeasurable y).comp_fst)
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun q ↦ ?_)
    have h1 : 2 * (|k q.1 q.2| * |x q.2 * y q.1|) ≤
        (k q.1 q.2) ^ 2 + (x q.2 * y q.1) ^ 2 := by
      nlinarith [sq_nonneg (|k q.1 q.2| - |x q.2 * y q.1|),
        sq_abs (k q.1 q.2), sq_abs (x q.2 * y q.1)]
    have h2 : (x q.2 * y q.1) ^ 2 = (y q.1) ^ 2 * (x q.2) ^ 2 := by ring
    have h3 : |k q.1 q.2| * |x q.2 * y q.1| = |k q.1 q.2| * |x q.2| * |y q.1| := by
      rw [abs_mul, mul_assoc]
    have h4 : ‖k q.1 q.2 * x q.2 * y q.1‖ = |k q.1 q.2| * |x q.2| * |y q.1| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h5 : ((fun q : ℝ × ℝ ↦ Function.uncurry k q ^ 2) +
        fun q : ℝ × ℝ ↦ y q.1 ^ 2 * x q.2 ^ 2) q / 2 =
        ((k q.1 q.2) ^ 2 + (y q.1) ^ 2 * (x q.2) ^ 2) / 2 := rfl
    linarith
  rw [MeasureTheory.integral_prod _ hint]

end FredholmOperator

section RankOneNonSmoothExample

/-- Rank-one non-smooth kernel $k(s, t) = (s - \tfrac{1}{2})_+ (t - \tfrac{1}{2})_+$
(`HM-arxiv.tex`, line 725). -/
def rankOneHalfKernel (s t : ℝ) : ℝ :=
  max (s - 1 / 2) 0 * max (t - 1 / 2) 0

private def halfRampFun (s : ℝ) : ℝ :=
  max (s - 1 / 2) 0

private lemma continuous_halfRampFun : Continuous halfRampFun :=
  (continuous_id.sub continuous_const).max continuous_const

private lemma memLp_halfRampFun : MemLp halfRampFun 2 unitMeasure :=
  Polynomial.memLp_of_continuousOn_Icc continuous_halfRampFun.continuousOn

private def halfRampLp : L2Unit :=
  memLp_halfRampFun.toLp halfRampFun

private lemma halfRampLp_coeFn_ae : ∀ᵐ s ∂unitMeasure, halfRampLp s = halfRampFun s :=
  memLp_halfRampFun.coeFn_toLp

private lemma norm_halfRampLp_sq : ‖halfRampLp‖ ^ 2 = 1 / 24 := by
  rw [norm_l2Unit_sq_eq_intervalIntegral, intervalIntegral_eq_integral_unit]
  have hae : (fun s : ℝ ↦ (halfRampLp s) ^ 2) =ᵐ[unitMeasure] fun s : ℝ ↦ (halfRampFun s) ^ 2 :=
    halfRampLp_coeFn_ae.mono fun s hs ↦ by dsimp only; rw [hs]
  rw [integral_congr_ae hae, ← intervalIntegral_eq_integral_unit]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
    ((continuous_halfRampFun.pow 2).continuousOn.intervalIntegrable
      (μ := MeasureTheory.volume))
    ((continuous_halfRampFun.pow 2).continuousOn.intervalIntegrable
      (μ := MeasureTheory.volume))
  change (∫ x in (0 : ℝ)..(1 / 2 : ℝ), (halfRampFun x) ^ 2) +
      (∫ x in (1 / 2 : ℝ)..(1 : ℝ), (halfRampFun x) ^ 2) =
      ∫ x in (0 : ℝ)..(1 : ℝ), (halfRampFun x) ^ 2 at hsplit
  rw [← hsplit]
  have hleft : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (halfRampFun s) ^ 2 = 0 := by
    have hcongr : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), (halfRampFun s) ^ 2 =
        ∫ _s in (0 : ℝ)..(1 / 2 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hs
      have hle : s - 1 / 2 ≤ 0 := by linarith [hs.2]
      dsimp only [halfRampFun]
      rw [max_eq_right hle, zero_pow two_ne_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ s in (1 / 2 : ℝ)..(1 : ℝ), (halfRampFun s) ^ 2 = 1 / 24 := by
    have hcongr : ∫ s in (1 / 2 : ℝ)..(1 : ℝ), (halfRampFun s) ^ 2 =
        ∫ s in (1 / 2 : ℝ)..(1 : ℝ), (s - 1 / 2) ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hs
      have hge : 0 ≤ s - 1 / 2 := by linarith [hs.1]
      dsimp only [halfRampFun]
      rw [max_eq_left hge]
    rw [hcongr, intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ 2) (1 / 2 : ℝ),
      integral_pow]
    norm_num
  rw [hleft, hright, zero_add]

/-- Square-integrability of `rankOneHalfKernel` on $(0, 1)^2$. -/
theorem memLp_rankOneHalfKernel :
    MemLp (Function.uncurry rankOneHalfKernel) 2
      ((MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)).prod
        (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
  have hcont : Continuous (Function.uncurry rankOneHalfKernel) :=
    (continuous_halfRampFun.comp continuous_fst).mul (continuous_halfRampFun.comp continuous_snd)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hcont.continuousOn
  have htop : MemLp (Function.uncurry rankOneHalfKernel) ⊤ (unitMeasure.prod unitMeasure) := by
    refine memLp_top_of_bound hcont.aestronglyMeasurable C ?_
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with q hq
    exact hC q (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hq)
  exact htop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)

private lemma fredholmIntegralOp_rankOneHalfKernel_apply (x : L2Unit) :
    fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel x =
      ⟪halfRampLp, x⟫_ℝ • halfRampLp := by
  apply Lp.ext
  filter_upwards [fredholmIntegralOp_coeFn_ae rankOneHalfKernel memLp_rankOneHalfKernel x,
    Lp.coeFn_smul ⟪halfRampLp, x⟫_ℝ halfRampLp, halfRampLp_coeFn_ae] with s hs_op hs_smul hs_ramp
  rw [hs_op, hs_smul, Pi.smul_apply, smul_eq_mul, hs_ramp, inner_l2Unit_eq_intervalIntegral,
    intervalIntegral_eq_integral_unit, intervalIntegral_eq_integral_unit]
  have hae : (fun t : ℝ ↦ rankOneHalfKernel s t * x t) =ᵐ[unitMeasure]
      fun t : ℝ ↦ halfRampFun s * (halfRampLp t * x t) := by
    filter_upwards [halfRampLp_coeFn_ae] with t ht
    dsimp only [rankOneHalfKernel, halfRampFun]
    rw [ht]; dsimp only [halfRampFun]; ring
  rw [integral_congr_ae hae, integral_const_mul, mul_comm]

/-- **Exact leading singular value of $k(s, t) = (s - \tfrac{1}{2})_+ (t - \tfrac{1}{2})_+$**:
$\sigma_0(G_k) = \frac{1}{24}$
(repairing the paper's $\sigma_1 = 1$ slip at `HM-arxiv.tex`, lines 740–742). -/
theorem singularValue_rankOneHalfOp_zero :
    ((fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel).singularValue 0 : ℝ) =
      1 / 24 := by
  rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [fredholmIntegralOp_rankOneHalfKernel_apply, norm_smul, Real.norm_eq_abs]
    calc |⟪halfRampLp, x⟫_ℝ| * ‖halfRampLp‖
        ≤ (‖halfRampLp‖ * ‖x‖) * ‖halfRampLp‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm halfRampLp x) (norm_nonneg _)
      _ = ‖halfRampLp‖ ^ 2 * ‖x‖ := by ring
      _ = (1 / 24 : ℝ) * ‖x‖ := by rw [norm_halfRampLp_sq]
  · have hpos : 0 < ‖halfRampLp‖ := by
      by_contra h0
      have heq : ‖halfRampLp‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
      have hsq := norm_halfRampLp_sq
      rw [heq] at hsq
      norm_num at hsq
    have hmul : (1 / 24 : ℝ) * ‖halfRampLp‖ ≤
        ‖fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel‖ * ‖halfRampLp‖ := by
      calc (1 / 24 : ℝ) * ‖halfRampLp‖
          = ‖halfRampLp‖ ^ 2 * ‖halfRampLp‖ := by rw [norm_halfRampLp_sq]
        _ = ‖⟪halfRampLp, halfRampLp⟫_ℝ • halfRampLp‖ := by
              rw [norm_smul, Real.norm_eq_abs, real_inner_self_eq_norm_sq,
                abs_of_nonneg (sq_nonneg _)]
        _ = ‖fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel halfRampLp‖ := by
              rw [fredholmIntegralOp_rankOneHalfKernel_apply]
        _ ≤ ‖fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel‖ * ‖halfRampLp‖ :=
              (fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel).le_opNorm halfRampLp
    exact le_of_mul_le_mul_right hmul hpos

/-- All higher singular values of the rank-one operator vanish: $\sigma_{i+1}(G_k) = 0$. -/
theorem singularValue_rankOneHalfOp_succ (i : ℕ) :
    (fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel).singularValue (i + 1) = 0 := by
  refine ContinuousLinearMap.singularValue_eq_zero_of_rank_le ?_
  have hrange : LinearMap.range
      ((fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel : L2Unit →L[ℝ] L2Unit) :
        L2Unit →ₗ[ℝ] L2Unit) ≤ Submodule.span ℝ ({halfRampLp} : Set L2Unit) := by
    rintro _ ⟨x, rfl⟩
    change fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel x ∈ _
    rw [fredholmIntegralOp_rankOneHalfKernel_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  calc ((fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel).rank : Cardinal)
      ≤ Module.rank ℝ (Submodule.span ℝ ({halfRampLp} : Set L2Unit)) := Submodule.rank_mono hrange
    _ ≤ 1 := by
          refine (rank_span_le _).trans ?_
          simp
    _ ≤ ((i + 1 : ℕ) : Cardinal) := by exact_mod_cast (by omega : 1 ≤ i + 1)

/-- Explicit refutation of the $\sigma_1 = 1$ claim in `HM-arxiv.tex`, lines 740–742. -/
theorem counterexample_rankOneHalf_sigma_zero_ne_one :
    ((fredholmIntegralOp rankOneHalfKernel memLp_rankOneHalfKernel).singularValue 0 : ℝ) ≠ 1 := by
  rw [singularValue_rankOneHalfOp_zero]
  norm_num

end RankOneNonSmoothExample

end

end

end Papers.arxiv_2111_01036
