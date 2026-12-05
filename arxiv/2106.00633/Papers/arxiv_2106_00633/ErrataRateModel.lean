module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Philip Trautmann and Daniel Walter,
"A fast Primal-Dual-Active-Jump method for minimization in $\mathrm{BV}((0,T);\mathbb{R}^d)$",
arXiv:2106.00633 (arXiv:2106.00633v1), https://arxiv.org/abs/2106.00633.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2106_00633.ConcreteInstance

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D ROF+Moment Model for the Sublinear-Rate Erratum

Constructs the one-dimensional tracking-plus-moment ROF problem `(roflinK, roflinF L, 1/10)` on
`RoflinY = L²((0, 1); ℝ¹) ×₂ ℝ`, verifies all standing and regularity assumptions
(`roflinF_strictConvex`, `roflinF_contDiff`, `roflinF_hasLipschitzGrad`,
`roflinF_locallyStronglyConvex`, `roflin_bvObjective_radiallyUnbounded`), and proves that no
finite-jump active-set iterate can be a global minimizer (`roflin_not_isBVMinimizer_of_activeSet`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Non-terminating 1D ROF+moment witness falsifying eq. (5.4) -/

section RateCounterexample

/-- Hilbert observation space `Y = L²((0, 1); ℝ¹) ×₂ ℝ` for the sublinear-rate counterexample. -/
abbrev RoflinY : Type :=
  WithLp 2 (Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) × ℝ)

/-- Coordinate expansion in `EuclideanSpace ℝ (Fin 1)`. -/
theorem fin1_eq (v : EuclideanSpace ℝ (Fin 1)) :
    v = v 0 • witUnitVec := by
  ext i; fin_cases i
  simp

/-- Inner product in `EuclideanSpace ℝ (Fin 1)` reduces to coordinate multiplication. -/
theorem fin1_inner (v w : EuclideanSpace ℝ (Fin 1)) : ⟪v, w⟫_ℝ = v 0 * w 0 := by
  conv_lhs => rw [fin1_eq v, fin1_eq w]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, witUnitVec_norm]
  ring

private lemma roflinK₁Fun_memLp :
    MemLp ((Ioo (0 : ℝ) 1).indicator fun t ↦ (1 - 2 * t) • witUnitVec)
      2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h_fin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have h_cont : Continuous (fun t : ℝ ↦ (1 - 2 * t) • witUnitVec) := by fun_prop
  refine (MemLp.of_bound (h_cont.aestronglyMeasurable.indicator measurableSet_Ioo) 1
    (ae_of_all _ fun t ↦ ?_)).mono_exponent le_top
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [ht, indicator_of_mem, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · simp [ht]

/-- Moment weight `(1 - 2t) e₀` in `L²((0, 1); ℝ¹)` for the sublinear-rate counterexample. -/
def roflinG₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  roflinK₁Fun_memLp.toLp ((Ioo (0 : ℝ) 1).indicator fun t ↦ (1 - 2 * t) • witUnitVec)

private lemma coeFn_roflinG₁ :
    (roflinG₁ : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Ioo 0 1)]
      (Ioo (0 : ℝ) 1).indicator fun t ↦ (1 - 2 * t) • witUnitVec :=
  roflinK₁Fun_memLp.coeFn_toLp

private lemma norm_roflinG₁_le_one : ‖roflinG₁‖ ≤ 1 := by
  have hsq : ‖roflinG₁‖ ^ 2 ≤ 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (fun t ↦ ⟪(roflinG₁ : ℝ → EuclideanSpace ℝ (Fin 1)) t,
          (roflinG₁ : ℝ → EuclideanSpace ℝ (Fin 1)) t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
        fun t ↦ (1 - 2 * t) ^ 2 := by
      filter_upwards [coeFn_roflinG₁,
        ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with t ht htm
      rw [ht, indicator_of_mem htm, fin1_inner, PiLp.smul_apply, smul_eq_mul, witUnitVec_apply,
        mul_one, sq]
    rw [integral_congr_ae hae]
    have hint1 : IntegrableOn (fun t : ℝ ↦ (1 - 2 * t) ^ 2) (Ioo 0 1) volume :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (1 - 2 * t) ^ 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc ∫ t in Ioo (0 : ℝ) 1, (1 - 2 * t) ^ 2
        ≤ ∫ _t in Ioo (0 : ℝ) 1, (1 : ℝ) :=
          integral_mono_ae hint1 (integrableOn_const measure_Ioo_lt_top.ne)
            ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by nlinarith [ht.1, ht.2])
      _ = 1 ^ 2 := by simp
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma roflinYdFun_memLp :
    MemLp (Ioo (0 : ℝ) 1 |>.indicator fun t ↦ (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) • witUnitVec)
      2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have h_fin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  have h_cont : Continuous (fun t : ℝ ↦ (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) • witUnitVec) := by
    fun_prop
  refine (MemLp.of_bound (h_cont.aestronglyMeasurable.indicator measurableSet_Ioo) 20
    (ae_of_all _ fun t ↦ ?_)).mono_exponent le_top
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [ht, indicator_of_mem, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs, abs_le]
    have hsq1 : (0 : ℝ) ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
    have hsq2 : (t - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
    constructor <;> linarith
  · simp [ht]

/-- Target function `y_{d,1}(t) = 120((t - 1/2)^2 - 1/12) e₀` in `L²((0, 1); ℝ¹)`. -/
def roflinYd : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  roflinYdFun_memLp.toLp
    (Ioo (0 : ℝ) 1 |>.indicator fun t ↦ (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) • witUnitVec)

/-- Almost-everywhere formula for `roflinYd` on `(0, 1)`. -/
theorem coeFn_roflinYd :
    (roflinYd : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Ioo 0 1)]
      (Ioo (0 : ℝ) 1).indicator fun t ↦ (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) • witUnitVec :=
  roflinYdFun_memLp.coeFn_toLp

private lemma roflinK_norm_prod (u : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo 0 1)))
    (w : ℝ) : ‖(WithLp.toLp 2 (u, w) : RoflinY)‖ ≤ ‖u‖ + |w| := by
  have hsq : ‖(WithLp.toLp 2 (u, w) : RoflinY)‖ ^ 2 ≤ (‖u‖ + |w|) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖u‖ ^ 2 + ‖w‖ ^ 2 ≤ (‖u‖ + |w|) ^ 2
    rw [Real.norm_eq_abs, sq_abs]
    have hmul : 0 ≤ 2 * (‖u‖ * |w|) := by positivity
    nlinarith [show (‖u‖ + |w|) ^ 2 = ‖u‖ ^ 2 + 2 * (‖u‖ * |w|) + |w| ^ 2 by ring, sq_abs w]
  exact (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg u) (abs_nonneg w))).mp hsq

/-- Continuous linear observation `K u = (u, ⟪roflinG₁, u⟫)` mapping
`L²((0, 1); ℝ¹) →L[ℝ] RoflinY`. -/
def roflinK :
    Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ] RoflinY :=
  ({ toFun := fun u ↦ WithLp.toLp 2 (u, ⟪roflinG₁, u⟫_ℝ)
     map_add' := fun u v ↦
       WithLp.ofLp_injective 2 (Prod.ext rfl (inner_add_right _ _ _))
     map_smul' := fun r u ↦
       WithLp.ofLp_injective 2 (Prod.ext rfl (real_inner_smul_right _ _ _)) } :
    Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ[ℝ]
      RoflinY).mkContinuous (1 + ‖roflinG₁‖) fun u ↦ by
    calc ‖(WithLp.toLp 2 (u, ⟪roflinG₁, u⟫_ℝ) : RoflinY)‖
        ≤ ‖u‖ + |⟪roflinG₁, u⟫_ℝ| := roflinK_norm_prod u _
      _ ≤ ‖u‖ + ‖roflinG₁‖ * ‖u‖ := add_le_add le_rfl (abs_real_inner_le_norm _ _)
      _ = (1 + ‖roflinG₁‖) * ‖u‖ := by ring

@[simp]
theorem roflinK_apply
    (u : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    roflinK u = WithLp.toLp 2 (u, ⟪roflinG₁, u⟫_ℝ) := by rfl

theorem roflinK_adjoint_eq (y : RoflinY) :
    roflinK.adjoint y = (WithLp.ofLp y).1 + (WithLp.ofLp y).2 • roflinG₁ := by
  symm
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (roflinK u) y, roflinK_apply,
    WithLp.prod_inner_apply]
  simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    RCLike.inner_apply]
  rw [real_inner_comm u (WithLp.ofLp y).1]

theorem norm_obsOp_roflinK_le : ‖obsOp zero_lt_one roflinK‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun u ↦ ?_
  have hl2_sq : ‖VectorIntervalBV.toLp2 zero_lt_one u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have hm := VectorIntervalBV.norm_toLp2_sq_le_of_ae_bound zero_lt_one u
      (VectorIntervalBV.ae_norm_le_poincare zero_lt_one u)
    have hp := VectorIntervalBV.norm_derivMeasure_add_norm_meanValue_le zero_lt_one u
    rw [sub_zero, inv_one, max_self, one_mul] at hp
    have hl1 : ‖u.toL1‖ ≤ ‖u‖ := by
      rw [VectorIntervalBV.norm_def]
      linarith [norm_nonneg u.derivMeasure]
    have hmul : (‖u.derivMeasure‖ + ‖u.meanValue‖) * ‖u.toL1‖ ≤ ‖u‖ * ‖u‖ :=
      mul_le_mul hp hl1 (norm_nonneg _) (norm_nonneg u)
    exact hm.trans (hmul.trans_eq (sq ‖u‖).symm)
  have hl2 : ‖VectorIntervalBV.toLp2 zero_lt_one u‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hl2_sq
  have hk : ‖roflinK (VectorIntervalBV.toLp2 zero_lt_one u)‖ ≤
      2 * ‖VectorIntervalBV.toLp2 zero_lt_one u‖ := by
    calc ‖roflinK (VectorIntervalBV.toLp2 zero_lt_one u)‖
        ≤ ‖VectorIntervalBV.toLp2 zero_lt_one u‖ +
            |⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ| := by
          rw [roflinK_apply]; exact roflinK_norm_prod _ _
      _ ≤ ‖VectorIntervalBV.toLp2 zero_lt_one u‖ +
            ‖roflinG₁‖ * ‖VectorIntervalBV.toLp2 zero_lt_one u‖ :=
          add_le_add le_rfl (abs_real_inner_le_norm _ _)
      _ ≤ ‖VectorIntervalBV.toLp2 zero_lt_one u‖ + 1 * ‖VectorIntervalBV.toLp2 zero_lt_one u‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right norm_roflinG₁_le_one (norm_nonneg _))
      _ = 2 * ‖VectorIntervalBV.toLp2 zero_lt_one u‖ := by ring
  rw [obsOp_apply]
  linarith

theorem roflinK2_toLp2 (u : BVSpace 1 1) :
    ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ =
      ∫ t in Ioo (0 : ℝ) 1, (1 - 2 * t) * (u t) 0 := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_roflinG₁, VectorIntervalBV.coeFn_toLp2 zero_lt_one u,
    ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
    with t ht1 ht2 htm
  rw [ht1, ht2, indicator_of_mem htm, fin1_inner, PiLp.smul_apply, smul_eq_mul, witUnitVec_apply,
    mul_one]

/-- Parameterized fidelity `F_L(z, w) = (1/2)‖z - roflinYd‖² + (L/2) w²` on `RoflinY`. -/
def roflinF (L : ℝ) (y : RoflinY) : ℝ :=
  (1 / 2 : ℝ) * ‖(WithLp.ofLp y).1 - roflinYd‖ ^ 2 + (L / 2) * ((WithLp.ofLp y).2) ^ 2

theorem roflinF_def (L : ℝ) (y : RoflinY) :
    roflinF L y =
      (1 / 2 : ℝ) * ‖(WithLp.ofLp y).1 - roflinYd‖ ^ 2 + (L / 2) * ((WithLp.ofLp y).2) ^ 2 := by
  rfl

theorem roflinF_hasFDerivAt (L : ℝ) (y : RoflinY) :
    HasFDerivAt (roflinF L) (InnerProductSpace.toDual ℝ RoflinY
      (WithLp.toLp 2 ((WithLp.ofLp y).1 - roflinYd, L * (WithLp.ofLp y).2))) y := by
  let p1 : RoflinY →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    WithLp.fstL 2 ℝ _ ℝ
  let p2 : RoflinY →L[ℝ] ℝ := WithLp.sndL 2 ℝ _ ℝ
  have ha : HasFDerivAt (fun z : RoflinY ↦ p1 z - roflinYd) p1 y := by
    simpa using p1.hasFDerivAt.sub_const roflinYd
  have h1 : HasFDerivAt (fun z : RoflinY ↦ (1 / 2 : ℝ) * ‖p1 z - roflinYd‖ ^ 2)
      ((1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (p1 y - roflinYd)).comp p1)) y :=
    (HasFDerivAt.norm_sq ha).const_mul (1 / 2 : ℝ)
  have h2 : HasFDerivAt (fun z : RoflinY ↦ (L / 2) * (p2 z) ^ 2)
      ((L / 2) • ((2 : ℕ) • ((p2 y : ℝ) • p2))) y := by
    have hsq : HasFDerivAt (fun z : RoflinY ↦ (p2 z) ^ 2) ((2 : ℕ) • ((p2 y : ℝ) • p2)) y := by
      simpa [sq, two_smul] using p2.hasFDerivAt.fun_mul p2.hasFDerivAt
    exact hsq.const_mul (L / 2)
  have h_sum := h1.add h2
  have hd : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (p1 y - roflinYd)).comp p1) +
      (L / 2) • ((2 : ℕ) • ((p2 y : ℝ) • p2)) =
      InnerProductSpace.toDual ℝ RoflinY
        (WithLp.toLp 2 ((WithLp.ofLp y).1 - roflinYd, L * (WithLp.ofLp y).2)) := by
    ext dx
    rw [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, p1, p2, WithLp.fstL_apply, WithLp.sndL_apply,
      RCLike.inner_apply, starRingEnd_apply, star_trivial]
    change (1 / 2 : ℝ) * (2 * ⟪(WithLp.ofLp y).1 - roflinYd, (WithLp.ofLp dx).1⟫_ℝ) +
        (L / 2) * (2 * ((WithLp.ofLp y).2 * (WithLp.ofLp dx).2)) =
      ⟪(WithLp.ofLp y).1 - roflinYd, (WithLp.ofLp dx).1⟫_ℝ +
        (WithLp.ofLp dx).2 * (L * (WithLp.ofLp y).2)
    ring
  exact (h_sum.congr_fderiv hd).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

theorem roflinF_contDiff (L : ℝ) : ContDiff ℝ 1 (roflinF L) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (roflinF_hasFDerivAt L y).differentiableAt, ?_⟩
  have hf_eq : fderiv ℝ (roflinF L) = fun y : RoflinY ↦
      InnerProductSpace.toDual ℝ RoflinY
        (WithLp.toLp 2 ((WithLp.ofLp y).1 - roflinYd, L * (WithLp.ofLp y).2)) := by
    ext y dx
    rw [(roflinF_hasFDerivAt L y).fderiv]
  rw [hf_eq]
  let p1 : RoflinY →L[ℝ] Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    WithLp.fstL 2 ℝ _ ℝ
  let p2 : RoflinY →L[ℝ] ℝ := WithLp.sndL 2 ℝ _ ℝ
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) ℝ
  have hinner_cont : Continuous (fun y : RoflinY ↦
      e.symm (p1 y - roflinYd, L * p2 y)) :=
    e.symm.continuous.comp ((p1.continuous.sub continuous_const).prodMk
      (continuous_const.mul p2.continuous))
  exact (InnerProductSpace.toDual ℝ RoflinY).continuous.comp hinner_cont

theorem gradF_roflinF (L : ℝ) (y : RoflinY) :
    gradF (roflinF L) y =
      WithLp.toLp 2 ((WithLp.ofLp y).1 - roflinYd, L * (WithLp.ofLp y).2) := by
  rw [gradF_def, (roflinF_hasFDerivAt L y).fderiv, LinearIsometryEquiv.symm_apply_apply]

theorem roflinF_strictConvex {L : ℝ} (hL : 0 < L) :
    StrictConvexOn ℝ Set.univ (roflinF L) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [roflinF_def, smul_eq_mul]
  let x1 := (WithLp.ofLp x).1
  let y1 := (WithLp.ofLp y).1
  let x2 := (WithLp.ofLp x).2
  let y2 := (WithLp.ofLp y).2
  have hb' : b = 1 - a := by linarith
  have hfst : (WithLp.ofLp (a • x + b • y)).1 - roflinYd =
      a • (x1 - roflinYd) + b • (y1 - roflinYd) := by
    calc (WithLp.ofLp (a • x + b • y)).1 - roflinYd
        = (a • x1 + b • y1) - (a + b) • roflinYd := by rw [hab, one_smul]; rfl
      _ = a • (x1 - roflinYd) + b • (y1 - roflinYd) := by module
  have hsnd : (WithLp.ofLp (a • x + b • y)).2 = a * x2 + b * y2 := rfl
  have hxy_sq : ‖x1 - y1‖ ^ 2 =
      ‖x1 - roflinYd‖ ^ 2 - 2 * ⟪x1 - roflinYd, y1 - roflinYd⟫_ℝ + ‖y1 - roflinYd‖ ^ 2 := by
    have hsub : x1 - y1 = (x1 - roflinYd) - (y1 - roflinYd) := by abel
    rw [hsub, norm_sub_sq_real]
  have hid1 : a * ‖x1 - roflinYd‖ ^ 2 + b * ‖y1 - roflinYd‖ ^ 2 -
      ‖a • (x1 - roflinYd) + b • (y1 - roflinYd)‖ ^ 2 = a * b * ‖x1 - y1‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, hxy_sq, hb']
    ring
  have hid2 : a * x2 ^ 2 + b * y2 ^ 2 - (a * x2 + b * y2) ^ 2 = a * b * (x2 - y2) ^ 2 := by
    rw [hb']; ring
  have h_neq : x1 ≠ y1 ∨ x2 ≠ y2 := by
    by_contra h_eq
    push Not at h_eq
    exact hxy (WithLp.ofLp_injective 2 (Prod.ext h_eq.1 h_eq.2))
  have hpos : 0 < (1 / 2 : ℝ) * (a * b * ‖x1 - y1‖ ^ 2) + (L / 2) * (a * b * (x2 - y2) ^ 2) := by
    rcases h_neq with h1 | h2
    · have hp1 : 0 < (1 / 2 : ℝ) * (a * b * ‖x1 - y1‖ ^ 2) :=
        mul_pos (by norm_num) (mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr
          (sub_ne_zero.mpr h1))))
      have hp2 : 0 ≤ (L / 2) * (a * b * (x2 - y2) ^ 2) :=
        mul_nonneg (by linarith) (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
      linarith
    · have hp1 : 0 ≤ (1 / 2 : ℝ) * (a * b * ‖x1 - y1‖ ^ 2) :=
        mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg _))
      have hp2 : 0 < (L / 2) * (a * b * (x2 - y2) ^ 2) :=
        mul_pos (by linarith) (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h2)))
      linarith
  rw [hfst, hsnd]
  change (1 / 2 : ℝ) * ‖a • (x1 - roflinYd) + b • (y1 - roflinYd)‖ ^ 2 +
      (L / 2) * (a * x2 + b * y2) ^ 2 <
    a * ((1 / 2 : ℝ) * ‖x1 - roflinYd‖ ^ 2 + (L / 2) * x2 ^ 2) +
      b * ((1 / 2 : ℝ) * ‖y1 - roflinYd‖ ^ 2 + (L / 2) * y2 ^ 2)
  have hdiff_eq :
      (a * ((1 / 2 : ℝ) * ‖x1 - roflinYd‖ ^ 2 + (L / 2) * x2 ^ 2) +
        b * ((1 / 2 : ℝ) * ‖y1 - roflinYd‖ ^ 2 + (L / 2) * y2 ^ 2)) -
      ((1 / 2 : ℝ) * ‖a • (x1 - roflinYd) + b • (y1 - roflinYd)‖ ^ 2 +
        (L / 2) * (a * x2 + b * y2) ^ 2) =
      (1 / 2 : ℝ) * (a * ‖x1 - roflinYd‖ ^ 2 + b * ‖y1 - roflinYd‖ ^ 2 -
          ‖a • (x1 - roflinYd) + b • (y1 - roflinYd)‖ ^ 2) +
        (L / 2) * (a * x2 ^ 2 + b * y2 ^ 2 - (a * x2 + b * y2) ^ 2) := by ring
  rw [hid1, hid2] at hdiff_eq
  linarith

theorem roflinF_hasLipschitzGrad {L : ℝ} (hL : 1 ≤ L) :
    HasLipschitzGrad (roflinF L) L := by
  rw [hasLipschitzGrad_iff]
  refine ⟨by linarith, fun y₁ y₂ ↦ ?_⟩
  rw [gradF_roflinF, gradF_roflinF]
  have hdiff :
      (WithLp.toLp 2 ((WithLp.ofLp y₁).1 - roflinYd, L * (WithLp.ofLp y₁).2) -
        WithLp.toLp 2 ((WithLp.ofLp y₂).1 - roflinYd, L * (WithLp.ofLp y₂).2) : RoflinY) =
      WithLp.toLp 2 ((WithLp.ofLp y₁).1 - (WithLp.ofLp y₂).1,
        L * ((WithLp.ofLp y₁).2 - (WithLp.ofLp y₂).2)) := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext ?_ ?_
    · change ((WithLp.ofLp y₁).1 - roflinYd) - ((WithLp.ofLp y₂).1 - roflinYd) =
        (WithLp.ofLp y₁).1 - (WithLp.ofLp y₂).1
      abel
    · change L * (WithLp.ofLp y₁).2 - L * (WithLp.ofLp y₂).2 =
        L * ((WithLp.ofLp y₁).2 - (WithLp.ofLp y₂).2)
      ring
  rw [hdiff]
  have hsq : ‖(WithLp.toLp 2 ((WithLp.ofLp y₁).1 - (WithLp.ofLp y₂).1,
      L * ((WithLp.ofLp y₁).2 - (WithLp.ofLp y₂).2)) : RoflinY)‖ ^ 2 ≤
      (L * ‖y₁ - y₂‖) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖(WithLp.ofLp y₁).1 - (WithLp.ofLp y₂).1‖ ^ 2 +
        ‖L * ((WithLp.ofLp y₁).2 - (WithLp.ofLp y₂).2)‖ ^ 2 ≤
      L ^ 2 * (‖(WithLp.ofLp y₁).1 - (WithLp.ofLp y₂).1‖ ^ 2 +
        ‖(WithLp.ofLp y₁).2 - (WithLp.ofLp y₂).2‖ ^ 2)
    have hL2 : 1 ≤ L ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_add]
    have h1 : ‖(WithLp.ofLp y₁).1 - (WithLp.ofLp y₂).1‖ ^ 2 ≤
        L ^ 2 * ‖(WithLp.ofLp y₁).1 - (WithLp.ofLp y₂).1‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hL2
    linarith [show (L * ((WithLp.ofLp y₁).2 - (WithLp.ofLp y₂).2)) ^ 2 =
      L ^ 2 * ((WithLp.ofLp y₁).2 - (WithLp.ofLp y₂).2) ^ 2 by ring]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _))).mp hsq

theorem roflinF_locallyStronglyConvex {L : ℝ} (hL : 1 ≤ L) (yBar : RoflinY) :
    IsLocallyStronglyConvexAt (roflinF L) yBar Set.univ (1 / 2) := by
  rw [isLocallyStronglyConvexAt_iff]
  refine ⟨Filter.univ_mem, by norm_num, fun y _ ↦ ?_⟩
  rw [gradF_roflinF, roflinF_def, roflinF_def, WithLp.prod_inner_apply]
  let y1 := (WithLp.ofLp y).1
  let b1 := (WithLp.ofLp yBar).1
  let y2 := (WithLp.ofLp y).2
  let b2 := (WithLp.ofLp yBar).2
  have hsub : y1 - roflinYd = (b1 - roflinYd) + (y1 - b1) := by abel
  have hid1 : ‖y1 - roflinYd‖ ^ 2 =
      ‖b1 - roflinYd‖ ^ 2 + 2 * ⟪b1 - roflinYd, y1 - b1⟫_ℝ + ‖y1 - b1‖ ^ 2 := by
    rw [hsub, norm_add_sq_real]
  have hnorm : ‖y - yBar‖ ^ 2 = ‖y1 - b1‖ ^ 2 + (y2 - b2) ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖y1 - b1‖ ^ 2 + ‖y2 - b2‖ ^ 2 = _
    rw [Real.norm_eq_abs, sq_abs]
  change (1 / 2 : ℝ) * ‖b1 - roflinYd‖ ^ 2 + (L / 2) * b2 ^ 2 +
      (⟪b1 - roflinYd, y1 - b1⟫_ℝ + ⟪L * b2, y2 - b2⟫_ℝ) + (1 / 2 : ℝ) * ‖y - yBar‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖y1 - roflinYd‖ ^ 2 + (L / 2) * y2 ^ 2
  rw [RCLike.inner_apply, starRingEnd_apply, star_trivial, hid1, hnorm]
  nlinarith [sq_nonneg (y2 - b2)]

private lemma toL1_norm_le_toLp2_norm (u : BVSpace 1 1) :
    ‖u.toL1‖ ≤ ‖VectorIntervalBV.toLp2 zero_lt_one u‖ := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have h_eLp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (f := (u : ℝ → EuclideanSpace ℝ (Fin 1))) (μ := μ) one_le_two
    u.integrableOn.aestronglyMeasurable
  have ha : eLpNorm (u : ℝ → EuclideanSpace ℝ (Fin 1)) 1 μ = ENNReal.ofReal ‖u.toL1‖ := by
    rw [L1.norm_eq_integral_norm,
      eLpNorm_one_eq_lintegral_eNorm u.integrableOn.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm u.integrableOn]
  have hb : eLpNorm (u : ℝ → EuclideanSpace ℝ (Fin 1)) 2 μ =
      ENNReal.ofReal ‖VectorIntervalBV.toLp2 zero_lt_one u‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_congr_ae (VectorIntervalBV.coeFn_toLp2 zero_lt_one u).symm]
  have hμ : μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) = 1 := by
    simp only [ENNReal.toReal_one, ENNReal.toReal_ofNat, div_one]
    have hvol : μ Set.univ = 1 := by simp [μ]
    rw [hvol, ENNReal.one_rpow]
  rw [ha, hb, hμ, mul_one, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] at h_eLp
  exact h_eLp

theorem roflin_bvObjective_nonneg {L : ℝ} (hL : 0 ≤ L) (u : BVSpace 1 1) :
    0 ≤ bvObjective zero_lt_one roflinK (roflinF L) (1 / 10) u := by
  rw [bvObjective_def, roflinF_def]
  positivity

/-- Squared `L²` norm of the tracking target `roflinYd`. -/
theorem yd_sq_integral : ‖roflinYd‖ ^ 2 = 80 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun t ↦ ⟪(roflinYd : ℝ → EuclideanSpace ℝ (Fin 1)) t,
        (roflinYd : ℝ → EuclideanSpace ℝ (Fin 1)) t⟫_ℝ) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t ↦ (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) ^ 2 := by
    filter_upwards [coeFn_roflinYd,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))] with t ht htm
    rw [ht, indicator_of_mem htm, fin1_inner, PiLp.smul_apply, smul_eq_mul, witUnitVec_apply,
      mul_one, ← sq]
  rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  let H : ℝ → ℝ := fun t ↦ 2880 * t ^ 5 - 7200 * t ^ 4 + 6400 * t ^ 3 - 2400 * t ^ 2 + 400 * t
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt H ((120 * ((t - 1 / 2) ^ 2 - 1 / 12)) ^ 2) t := fun t _ ↦ by
    have h5 := (hasDerivAt_pow 5 t).const_mul (2880 : ℝ)
    have h4 := (hasDerivAt_pow 4 t).const_mul (7200 : ℝ)
    have h3 := (hasDerivAt_pow 3 t).const_mul (6400 : ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul (2400 : ℝ)
    have h1 := (hasDerivAt_id' t).const_mul (400 : ℝ)
    exact ((((h5.sub h4).add h3).sub h2).add h1).congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by fun_prop : Continuous fun t : ℝ ↦
      (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) ^ 2).continuousOn.intervalIntegrable]
  norm_num [H]

theorem roflinYd_norm_lt_nine : ‖roflinYd‖ < 9 := by
  have hsq : ‖roflinYd‖ ^ 2 < 9 ^ 2 := by rw [yd_sq_integral]; norm_num
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp hsq

theorem roflin_sublevel_norm_le {L : ℝ} (hL : 0 ≤ L) (C : ℝ) (u : BVSpace 1 1)
    (hu : bvObjective zero_lt_one roflinK (roflinF L) (1 / 10) u ≤ C) :
    ‖u‖ ≤ 12 * max C 0 + ‖roflinYd‖ + 1 := by
  rw [bvObjective_def, obsOp_apply, roflinK_apply, roflinF_def] at hu
  change (1 / 2 : ℝ) * ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ ^ 2 +
      (L / 2) * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ ^ 2 +
      (1 / 10 : ℝ) * ‖u.derivMeasure‖ ≤ C at hu
  have h_l2_bd : (1 / 2 : ℝ) * ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ ^ 2 ≤
      max C 0 := by
    have hnn : 0 ≤ (L / 2) * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ ^ 2 +
        (1 / 10 : ℝ) * ‖u.derivMeasure‖ := by positivity
    linarith [le_max_left C 0]
  have h_tv_bd : (1 / 10 : ℝ) * ‖u.derivMeasure‖ ≤ max C 0 := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ ^ 2 +
        (L / 2) * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ ^ 2 := by positivity
    linarith [le_max_left C 0]
  have h_diff_le : ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ ≤ 2 * max C 0 + 1 := by
    have h1 : ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ ≤
        (1 / 2 : ℝ) * ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ ^ 2 + 1 := by
      nlinarith [sq_nonneg (‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ - 1)]
    have h2 : (1 / 2 : ℝ) * ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ ^ 2 ≤
        2 * max C 0 := by linarith [le_max_right C 0]
    linarith
  have h_tri : ‖VectorIntervalBV.toLp2 zero_lt_one u‖ ≤
      ‖VectorIntervalBV.toLp2 zero_lt_one u - roflinYd‖ + ‖roflinYd‖ := by
    simpa only [sub_add_cancel] using norm_add_le
      (VectorIntervalBV.toLp2 zero_lt_one u - roflinYd) roflinYd
  have h_l1_bd : ‖u.toL1‖ ≤ 2 * max C 0 + ‖roflinYd‖ + 1 :=
    (toL1_norm_le_toLp2_norm u).trans (h_tri.trans (by linarith))
  have h_tv : ‖u.derivMeasure‖ ≤ 10 * max C 0 := by linarith
  rw [VectorIntervalBV.norm_def]
  linarith

theorem roflin_bvObjective_radiallyUnbounded {L : ℝ} (hL : 0 ≤ L) :
    IsRadiallyUnbounded (bvObjective zero_lt_one roflinK (roflinF L) (1 / 10)) := by
  rw [isRadiallyUnbounded_iff]
  intro M
  refine ⟨12 * max M 0 + ‖roflinYd‖ + 2, fun u hu ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hbd := roflin_sublevel_norm_le hL M u hlt.le
  linarith

/-- Exact interval integral of the scalar tracking target `120 ((s - 1/2)^2 - 1/12)`. -/
theorem roflin_yd_integral (a b : ℝ) :
    ∫ t in a..b, (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) =
      (40 * b ^ 3 - 60 * b ^ 2 + 20 * b) - (40 * a ^ 3 - 60 * a ^ 2 + 20 * a) := by
  let G : ℝ → ℝ := fun t ↦ 40 * t ^ 3 - 60 * t ^ 2 + 20 * t
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt G (120 * ((t - 1 / 2) ^ 2 - 1 / 12)) t := fun t _ ↦ by
    have h3 := (hasDerivAt_pow 3 t).const_mul (40 : ℝ)
    have h2 := (hasDerivAt_pow 2 t).const_mul (60 : ℝ)
    have h1 := (hasDerivAt_id' t).const_mul (20 : ℝ)
    exact ((h3.sub h2).add h1).congr_deriv (by norm_num; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by fun_prop : Continuous fun t : ℝ ↦
      120 * ((t - 1 / 2) ^ 2 - 1 / 12)).continuousOn.intervalIntegrable

private lemma roflin_one_sub_two_t_integral (a b : ℝ) :
    ∫ t in a..b, (1 - 2 * t) = (b - b ^ 2) - (a - a ^ 2) := by
  let P : ℝ → ℝ := fun t ↦ t - t ^ 2
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt P (1 - 2 * t) t := fun t _ ↦ by
    have h2 := hasDerivAt_pow 2 t
    exact ((hasDerivAt_id' t).sub h2).congr_deriv (by norm_num)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * t).continuousOn.intervalIntegrable

private lemma dualCurve_roflinK_eq {L : ℝ} (u : BVSpace 1 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dualCurve zero_lt_one roflinK (roflinF L) u t =
      (∫ s in Ioc 0 t, ((u s) 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
        L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s))) • witUnitVec := by
  rw [dualCurve_def, gradF_roflinF, obsOp_apply, roflinK_apply]
  simp only [roflinK_adjoint_eq]
  let a : ℝ := L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ
  have hmono : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 1) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hae : ((VectorIntervalBV.toLp2 zero_lt_one u - roflinYd + a • roflinG₁ :
        Lp (EuclideanSpace ℝ (Fin 1)) 2 _) : ℝ → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (Ioo 0 t)]
      fun s ↦ ((u s) 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) + a * (1 - 2 * s)) • witUnitVec := by
    have hadd := (Lp.coeFn_add (VectorIntervalBV.toLp2 zero_lt_one u - roflinYd)
      (a • roflinG₁)).filter_mono (ae_mono hmono)
    have hsub := (Lp.coeFn_sub (VectorIntervalBV.toLp2 zero_lt_one u) roflinYd).filter_mono
      (ae_mono hmono)
    have hsml := (Lp.coeFn_smul a roflinG₁).filter_mono (ae_mono hmono)
    have hu := (VectorIntervalBV.coeFn_toLp2 zero_lt_one u).filter_mono (ae_mono hmono)
    have hy := coeFn_roflinYd.filter_mono (ae_mono hmono)
    have hg := coeFn_roflinG₁.filter_mono (ae_mono hmono)
    have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := t))
    filter_upwards [hadd, hsub, hsml, hu, hy, hg, hmem] with s ha hs hs1 hu1 hy1 hg1 hm
    have hm01 : s ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2 hm
    rw [ha, Pi.add_apply, hs, Pi.sub_apply, hs1, Pi.smul_apply, hu1, hy1, hg1]
    simp only [hm01, indicator_of_mem, smul_smul]
    conv_lhs => rw [fin1_eq (u s)]
    rw [← sub_smul, ← add_smul]
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc.symm, integral_congr_ae hae, integral_smul_const,
    setIntegral_congr_set Ioo_ae_eq_Ioc]

private lemma coeFn_sum_bv {ι : Type*} (s : Finset ι) (f : ι → BVSpace 1 1) :
    ((∑ i ∈ s, f i : BVSpace 1 1) : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Ioo 0 1)]
      fun t ↦ ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [VectorIntervalBV.coeFn_zero (a := (0 : ℝ)) (b := 1)
      (E := EuclideanSpace ℝ (Fin 1))] with t ht
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ht
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [VectorIntervalBV.coeFn_add (f i) (∑ j ∈ s, f j), ih] with t hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma integral_Ioc_sub {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Ioc a c) volume) :
    (∫ s in Ioc a c, f s) - ∫ s in Ioc a b, f s = ∫ s in Ioc b c, f s := by
  have hunion : Ioc a b ∪ Ioc b c = Ioc a c := Ioc_union_Ioc_eq_Ioc hab hbc
  have hdisj : Disjoint (Ioc a b) (Ioc b c) := Set.disjoint_left.mpr fun _ h1 h2 ↦
    not_lt.mpr h1.2 h2.1
  have hadd : (∫ s in Ioc a b, f s) + ∫ s in Ioc b c, f s = ∫ s in Ioc a c, f s := by
    rw [← setIntegral_union hdisj measurableSet_Ioc (hf.mono_set (Ioc_subset_Ioc_right hbc))
      (hf.mono_set (Ioc_subset_Ioc_left hab)), hunion]
  linarith

private lemma dualCurve_roflinK_diff {L : ℝ} (u : BVSpace 1 1) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    (dualCurve zero_lt_one roflinK (roflinF L) u b -
      dualCurve zero_lt_one roflinK (roflinF L) u a) 0 =
      ∫ s in Ioc a b, ((u s) 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
        L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s)) := by
  rw [dualCurve_roflinK_eq u hb, dualCurve_roflinK_eq u ha]
  rw [PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    witUnitVec_apply, mul_one, mul_one]
  let g : ℝ → ℝ := fun s ↦ (u s) 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
    L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s)
  have hint_u : IntegrableOn (fun s ↦ (u s) 0) (Ioc 0 b) volume := by
    have h01 : IntegrableOn (fun s ↦ (u s) 0) (Ioo 0 1) volume :=
      (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).integrable_comp u.integrableOn
    exact (h01.congr_set_ae Ioo_ae_eq_Ioc.symm).mono_set (Ioc_subset_Ioc_right hb.2)
  have hint_c : IntegrableOn (fun s : ℝ ↦ -120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
      L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s)) (Ioc 0 b) volume :=
    (by fun_prop : Continuous fun s : ℝ ↦ -120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
      L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ *
        (1 - 2 * s)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint : IntegrableOn g (Ioc 0 b) volume := by
    have h_eq : g = fun s ↦ (u s) 0 + (-120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
        L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s)) := by
      ext s; dsimp [g]; ring
    rw [h_eq]
    exact hint_u.add hint_c
  exact integral_Ioc_sub ha.1 hab hint

/-- The moment component `⟪roflinG₁, ·⟫` vanishes on constant `BV` functions. -/
theorem roflinK2_constBV (c : EuclideanSpace ℝ (Fin 1)) :
    ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one (VectorIntervalBV.constBV 0 1 c)⟫_ℝ = 0 := by
  rw [roflinK2_toLp2]
  have hae : (fun s ↦ (1 - 2 * s) * (VectorIntervalBV.constBV 0 1 c s) 0)
      =ᵐ[volume.restrict (Ioo 0 1)] fun s ↦ (1 - 2 * s) * c 0 := by
    filter_upwards [VectorIntervalBV.coeFn_constBV 0 1 c] with s hs; rw [hs]
  rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_mul_const,
    roflin_one_sub_two_t_integral]
  norm_num

/-- Exact value of `⟪roflinG₁, ·⟫` on a single jump indicator `χ_{t₀} v`. -/
theorem roflinK2_jumpIndicator {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1)
    (v : EuclideanSpace ℝ (Fin 1)) :
    ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one
      (VectorIntervalBV.jumpIndicator zero_lt_one ht₀ v)⟫_ℝ = -(v 0) * t₀ * (1 - t₀) := by
  rw [roflinK2_toLp2]
  have hae : (fun s ↦ (1 - 2 * s) * (VectorIntervalBV.jumpIndicator zero_lt_one ht₀ v s) 0)
      =ᵐ[volume.restrict (Ioo 0 1)] (Ioo t₀ 1).indicator fun s ↦ (1 - 2 * s) * v 0 := by
    filter_upwards [VectorIntervalBV.coeFn_jumpIndicator zero_lt_one ht₀ v] with s hs
    rw [hs]
    by_cases h : s ∈ Ioo t₀ 1 <;> simp [h]
  have h_inter : Ioo (0 : ℝ) 1 ∩ Ioo t₀ 1 = Ioo t₀ 1 :=
    inter_eq_right.mpr (Ioo_subset_Ioo ht₀.1.le le_rfl)
  rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo, h_inter,
    setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht₀.2.le,
    intervalIntegral.integral_mul_const, roflin_one_sub_two_t_integral]
  ring

/-- Explicit polynomial formula for the dual curve of `(roflinK, roflinF L)` at a constant. -/
theorem dualCurve_roflinK_constBV {L : ℝ} (c : EuclideanSpace ℝ (Fin 1))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dualCurve zero_lt_one roflinK (roflinF L) (VectorIntervalBV.constBV 0 1 c) t =
      (c 0 * t - (40 * t ^ 3 - 60 * t ^ 2 + 20 * t)) • witUnitVec := by
  rw [dualCurve_roflinK_eq (VectorIntervalBV.constBV 0 1 c) ht]
  have hk2 := roflinK2_constBV c
  have hae : (fun s ↦ (VectorIntervalBV.constBV 0 1 c s) 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
        L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one (VectorIntervalBV.constBV 0 1 c)⟫_ℝ *
          (1 - 2 * s))
      =ᵐ[volume.restrict (Ioc 0 t)] fun s ↦ c 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) := by
    have hsub : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 1) :=
      Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
    have hc := (VectorIntervalBV.coeFn_constBV 0 1 c).filter_mono (ae_mono hsub)
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [hc] with s hs; rw [hs, hk2, mul_zero, zero_mul, add_zero]
  rw [integral_congr_ae hae, ← intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous fun s : ℝ ↦
        120 * ((s - 1 / 2) ^ 2 - 1 / 12)).continuousOn.intervalIntegrable),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, roflin_yd_integral]
  congr 1; ring

private lemma roflin_ae_left_right_near_atom {u : BVSpace 1 1}
    {c' : EuclideanSpace ℝ (Fin 1)} {S : Finset (Ioo (0 : ℝ) 1)}
    {w : Ioo (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1)}
    {x₀ : Ioo (0 : ℝ) 1} (hx₀_S : x₀ ∈ S)
    (hu_decomp : u = VectorIntervalBV.constBV 0 1 c' +
      ∑ x ∈ S, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x)) :
    ∃ r > 0, Ioo ((x₀ : ℝ) - r) ((x₀ : ℝ) + r) ⊆ Ioo 0 1 ∧
      ∃ κ : ℝ,
        (∀ᵐ s ∂volume.restrict (Ioo ((x₀ : ℝ) - r) (x₀ : ℝ)), (u s) 0 = κ) ∧
        (∀ᵐ s ∂volume.restrict (Ioo (x₀ : ℝ) ((x₀ : ℝ) + r)), (u s) 0 = κ + (w x₀) 0) := by
  classical
  let T_pts : Finset ℝ := ({0, 1} : Finset ℝ) ∪ (S.erase x₀).image Subtype.val
  have hT_ne : T_pts.Nonempty := ⟨0, Finset.mem_union_left _ (by simp)⟩
  let r : ℝ := T_pts.inf' hT_ne fun y ↦ |y - (x₀ : ℝ)|
  have hr_pos : 0 < r := by
    refine (Finset.lt_inf'_iff hT_ne).mpr fun y hy ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
    simp only [T_pts, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_erase, ne_eq] at hy
    rcases hy with (rfl | rfl) | ⟨x, ⟨hx_ne, _⟩, rfl⟩
    · exact x₀.2.1.ne
    · exact x₀.2.2.ne'
    · exact fun h_eq ↦ hx_ne (Subtype.ext h_eq)
  have hr_sub : Ioo ((x₀ : ℝ) - r) ((x₀ : ℝ) + r) ⊆ Ioo 0 1 := fun s hs ↦ by
    have h0 : r ≤ |0 - (x₀ : ℝ)| := Finset.inf'_le _ (Finset.mem_union_left _ (by simp))
    have h1 : r ≤ |1 - (x₀ : ℝ)| := Finset.inf'_le _ (Finset.mem_union_left _ (by simp))
    rw [zero_sub, abs_neg, abs_of_pos x₀.2.1] at h0
    rw [abs_of_pos (sub_pos.mpr x₀.2.2)] at h1
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hr_avoid : ∀ x ∈ S, x ≠ x₀ →
      (x : ℝ) ≤ (x₀ : ℝ) - r ∨ (x₀ : ℝ) + r ≤ (x : ℝ) := fun x hx hne ↦ by
    have h_inf : r ≤ |(x : ℝ) - (x₀ : ℝ)| :=
      Finset.inf'_le _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem Subtype.val (Finset.mem_erase.mpr ⟨hne, hx⟩)))
    rcases le_abs.mp h_inf with h1 | h2
    · right; linarith
    · left; linarith
  let κ : ℝ := c' 0 + ∑ x ∈ S.filter (fun y : Ioo (0 : ℝ) 1 ↦ (y : ℝ) < (x₀ : ℝ)), (w x) 0
  have hu_left : ∀ᵐ s ∂volume.restrict (Ioo ((x₀ : ℝ) - r) (x₀ : ℝ)), (u s) 0 = κ := by
    have hsub_set : Ioo ((x₀ : ℝ) - r) (x₀ : ℝ) ⊆ Ioo (0 : ℝ) 1 := fun _ hs ↦
      hr_sub ⟨hs.1, hs.2.trans (by linarith)⟩
    have hsub : volume.restrict (Ioo ((x₀ : ℝ) - r) (x₀ : ℝ)) ≤ volume.restrict (Ioo 0 1) :=
      Measure.restrict_mono hsub_set le_rfl
    have h_add := (VectorIntervalBV.coeFn_add (VectorIntervalBV.constBV 0 1 c')
      (∑ x ∈ S, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x))).filter_mono
      (ae_mono hsub)
    have hc' := (VectorIntervalBV.coeFn_constBV 0 1 c').filter_mono (ae_mono hsub)
    have hsum := (coeFn_sum_bv S fun x ↦ VectorIntervalBV.jumpIndicator zero_lt_one x.2
      (w x)).filter_mono (ae_mono hsub)
    have hmem := ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (x₀ : ℝ) - r) (b := (x₀ : ℝ)))
    have hind : ∀ᵐ s ∂volume.restrict (Ioo ((x₀ : ℝ) - r) (x₀ : ℝ)),
        ∀ x ∈ (S : Set (Ioo (0 : ℝ) 1)),
          (VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) =
            (Ioo (x : ℝ) 1).indicator (fun _ ↦ w x) s := by
      rw [ae_ball_iff S.countable_toSet]
      intro x _
      exact ((VectorIntervalBV.coeFn_jumpIndicator zero_lt_one x.2 (w x)).filter_mono
        (ae_mono hsub))
    filter_upwards [h_add, hc', hsum, hind, hmem] with s hsa hsc hss hsi hm
    conv_lhs => rw [hu_decomp]
    rw [hsa, Pi.add_apply, hsc, hss, PiLp.add_apply]
    have hsum0 : (∑ x ∈ S, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) 0 =
        ∑ x ∈ S, (VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) 0 := by
      change (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (∑ x ∈ S, _) = _
      exact map_sum _ _ _
    rw [hsum0]
    dsimp only [κ]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [hsi x hx]
    by_cases hx_eq : x = x₀
    · subst hx_eq
      have hnot : s ∉ Ioo (x : ℝ) 1 := fun h ↦ not_lt.mpr h.1.le hm.2
      simp [hnot]
    · rcases hr_avoid x hx hx_eq with hlt | hgt
      · have h_x_lt : (x : ℝ) < (x₀ : ℝ) := lt_of_le_of_lt hlt (by linarith)
        have hmem1 : s ∈ Ioo (x : ℝ) 1 :=
          ⟨lt_of_le_of_lt hlt hm.1, (hr_sub ⟨hm.1, hm.2.trans (by linarith)⟩).2⟩
        simp [h_x_lt, hmem1]
      · have h_not_lt : ¬ (x : ℝ) < (x₀ : ℝ) := not_lt.mpr (by linarith)
        have hnot : s ∉ Ioo (x : ℝ) 1 := fun h ↦ by linarith [h.1, hm.2]
        simp [h_not_lt, hnot]
  have hu_right : ∀ᵐ s ∂volume.restrict (Ioo (x₀ : ℝ) ((x₀ : ℝ) + r)),
      (u s) 0 = κ + (w x₀) 0 := by
    have hsub_set : Ioo (x₀ : ℝ) ((x₀ : ℝ) + r) ⊆ Ioo (0 : ℝ) 1 := fun _ hs ↦
      hr_sub ⟨by linarith [hs.1], hs.2⟩
    have hsub : volume.restrict (Ioo (x₀ : ℝ) ((x₀ : ℝ) + r)) ≤ volume.restrict (Ioo 0 1) :=
      Measure.restrict_mono hsub_set le_rfl
    have h_add := (VectorIntervalBV.coeFn_add (VectorIntervalBV.constBV 0 1 c')
      (∑ x ∈ S, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x))).filter_mono
      (ae_mono hsub)
    have hc' := (VectorIntervalBV.coeFn_constBV 0 1 c').filter_mono (ae_mono hsub)
    have hsum := (coeFn_sum_bv S fun x ↦ VectorIntervalBV.jumpIndicator zero_lt_one x.2
      (w x)).filter_mono (ae_mono hsub)
    have hmem := ae_restrict_mem (μ := volume)
      (measurableSet_Ioo (a := (x₀ : ℝ)) (b := (x₀ : ℝ) + r))
    have hind : ∀ᵐ s ∂volume.restrict (Ioo (x₀ : ℝ) ((x₀ : ℝ) + r)),
        ∀ x ∈ (S : Set (Ioo (0 : ℝ) 1)),
          (VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) =
            (Ioo (x : ℝ) 1).indicator (fun _ ↦ w x) s := by
      rw [ae_ball_iff S.countable_toSet]
      intro x _
      exact ((VectorIntervalBV.coeFn_jumpIndicator zero_lt_one x.2 (w x)).filter_mono
        (ae_mono hsub))
    filter_upwards [h_add, hc', hsum, hind, hmem] with s hsa hsc hss hsi hm
    conv_lhs => rw [hu_decomp]
    rw [hsa, Pi.add_apply, hsc, hss, PiLp.add_apply]
    have hsum0 : (∑ x ∈ S, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) 0 =
        ∑ x ∈ S, (VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) 0 := by
      change (EuclideanSpace.proj (0 : Fin 1) :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) (∑ x ∈ S, _) = _
      exact map_sum _ _ _
    rw [hsum0]
    dsimp only [κ]
    have h_split : (∑ x ∈ S, (VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) 0) =
        (w x₀) 0 +
          ∑ x ∈ S.erase x₀, (VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) 0 := by
      rw [← Finset.add_sum_erase S _ hx₀_S, hsi x₀ hx₀_S]
      have hm_x₀ : s ∈ Ioo (x₀ : ℝ) 1 := ⟨hm.1, (hr_sub ⟨by linarith [hm.1], hm.2⟩).2⟩
      simp [hm_x₀]
    have h_split2 :
        (∑ x ∈ S.filter (fun y : Ioo (0 : ℝ) 1 ↦ (y : ℝ) < (x₀ : ℝ)), (w x) 0) =
        ∑ x ∈ S.erase x₀, if (x : ℝ) < (x₀ : ℝ) then (w x) 0 else 0 := by
      rw [Finset.sum_filter, ← Finset.add_sum_erase S _ hx₀_S]
      simp
    rw [h_split, h_split2]
    have h_tail : (∑ x ∈ S.erase x₀, (VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) s) 0) =
        ∑ x ∈ S.erase x₀, if (x : ℝ) < (x₀ : ℝ) then (w x) 0 else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxS : x ∈ S := (Finset.mem_erase.mp hx).2
      have hx_ne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      rw [hsi x hxS]
      rcases hr_avoid x hxS hx_ne with hlt | hgt
      · have h_x_lt : (x : ℝ) < (x₀ : ℝ) := lt_of_le_of_lt hlt (by linarith)
        have hmem1 : s ∈ Ioo (x : ℝ) 1 :=
          ⟨lt_of_le_of_lt hlt (by linarith [hm.1]), (hr_sub ⟨by linarith [hm.1], hm.2⟩).2⟩
        simp [h_x_lt, hmem1]
      · have h_not_lt : ¬ (x : ℝ) < (x₀ : ℝ) := not_lt.mpr (by linarith)
        have hnot : s ∉ Ioo (x : ℝ) 1 := fun h ↦ by linarith [h.1, hm.2]
        simp [h_not_lt, hnot]
    rw [h_tail]; ring
  exact ⟨r, hr_pos, hr_sub, κ, hu_left, hu_right⟩

private lemma roflin_dualCurve_corner_absurd {L : ℝ} {u : BVSpace 1 1}
    (hT0 : dualCurve zero_lt_one roflinK (roflinF L) u 1 = 0)
    (hp_norm_le : ‖dualCurveC0 zero_lt_one roflinK (roflinF L) u hT0‖ ≤ 1 / 10)
    {x₀ : Ioo (0 : ℝ) 1} {w₀ : EuclideanSpace ℝ (Fin 1)} (hx₀_ne : w₀ ≠ 0)
    (hp_each : ⟪dualCurveC0 zero_lt_one roflinK (roflinF L) u hT0 x₀, w₀⟫_ℝ =
      (1 / 10 : ℝ) * ‖w₀‖)
    {r : ℝ} (hr_pos : 0 < r) (hr_sub : Ioo ((x₀ : ℝ) - r) ((x₀ : ℝ) + r) ⊆ Ioo 0 1)
    {κ : ℝ}
    (hu_left : ∀ᵐ s ∂volume.restrict (Ioo ((x₀ : ℝ) - r) (x₀ : ℝ)), (u s) 0 = κ)
    (hu_right : ∀ᵐ s ∂volume.restrict (Ioo (x₀ : ℝ) ((x₀ : ℝ) + r)), (u s) 0 = κ + w₀ 0) :
    False := by
  let p := dualCurveC0 zero_lt_one roflinK (roflinF L) u hT0
  let w0 : ℝ := w₀ 0
  have hw0_ne : w0 ≠ 0 := fun h0 ↦ hx₀_ne (by rw [fin1_eq w₀]; simp [w0, h0])
  let g : ℝ → ℝ := fun s ↦ 120 * ((s - 1 / 2) ^ 2 - 1 / 12) -
    L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s)
  have hg_cont : Continuous g := by fun_prop
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuous_iff.mp hg_cont (x₀ : ℝ) (|w0| / 4) (by have := abs_pos.mpr hw0_ne; positivity)
  let h : ℝ := min (r / 2) (δ₁ / 2)
  have hh_pos : 0 < h := lt_min (half_pos hr_pos) (half_pos hδ₁_pos)
  have hh_r : h < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  have hh_d : h < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁_pos)
  let tL : ℝ := (x₀ : ℝ) - h
  let tR : ℝ := (x₀ : ℝ) + h
  have htL_mem : tL ∈ Ioo (0 : ℝ) 1 := hr_sub ⟨by dsimp [tL]; linarith, by dsimp [tL]; linarith⟩
  have htR_mem : tR ∈ Ioo (0 : ℝ) 1 := hr_sub ⟨by dsimp [tR]; linarith, by dsimp [tR]; linarith⟩
  have h_diff_L : (dualCurve zero_lt_one roflinK (roflinF L) u (x₀ : ℝ) -
      dualCurve zero_lt_one roflinK (roflinF L) u tL) 0 =
      h * (κ - g (x₀ : ℝ)) - ∫ s in tL..(x₀ : ℝ), (g s - g (x₀ : ℝ)) := by
    rw [dualCurve_roflinK_diff u (Ioo_subset_Icc_self htL_mem) (Ioo_subset_Icc_self x₀.2)
      (by dsimp [tL]; linarith)]
    have h_sub_Ioo : volume.restrict (Ioo tL (x₀ : ℝ)) ≤
        volume.restrict (Ioo ((x₀ : ℝ) - r) (x₀ : ℝ)) :=
      Measure.restrict_mono (Ioo_subset_Ioo_left (by dsimp [tL]; linarith)) le_rfl
    have hae : (fun s ↦ (u s) 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
          L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s))
        =ᵐ[volume.restrict (Ioo tL (x₀ : ℝ))] fun s ↦ κ - g s := by
      filter_upwards [hu_left.filter_mono (ae_mono h_sub_Ioo)] with s hs
      rw [hs]; dsimp only [g]; ring
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, integral_congr_ae hae,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by dsimp [tL]; linarith)]
    have heq : (fun s ↦ κ - g s) = fun s ↦ (κ - g (x₀ : ℝ)) - (g s - g (x₀ : ℝ)) := by
      ext s; ring
    rw [heq, intervalIntegral.integral_sub (f := fun _ ↦ κ - g (x₀ : ℝ))
        (g := fun s ↦ g s - g (x₀ : ℝ)) intervalIntegrable_const
        ((hg_cont.sub continuous_const).continuousOn.intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul]
    simp [tL]
  have h_diff_R : (dualCurve zero_lt_one roflinK (roflinF L) u tR -
      dualCurve zero_lt_one roflinK (roflinF L) u (x₀ : ℝ)) 0 =
      h * (κ + w0 - g (x₀ : ℝ)) - ∫ s in (x₀ : ℝ)..tR, (g s - g (x₀ : ℝ)) := by
    rw [dualCurve_roflinK_diff u (Ioo_subset_Icc_self x₀.2) (Ioo_subset_Icc_self htR_mem)
      (by dsimp [tR]; linarith)]
    have h_sub_Ioo : volume.restrict (Ioo (x₀ : ℝ) tR) ≤
        volume.restrict (Ioo (x₀ : ℝ) ((x₀ : ℝ) + r)) :=
      Measure.restrict_mono (Ioo_subset_Ioo_right (by dsimp [tR]; linarith)) le_rfl
    have hae : (fun s ↦ (u s) 0 - 120 * ((s - 1 / 2) ^ 2 - 1 / 12) +
          L * ⟪roflinG₁, VectorIntervalBV.toLp2 zero_lt_one u⟫_ℝ * (1 - 2 * s))
        =ᵐ[volume.restrict (Ioo (x₀ : ℝ) tR)] fun s ↦ (κ + w0) - g s := by
      filter_upwards [hu_right.filter_mono (ae_mono h_sub_Ioo)] with s hs
      rw [hs]; dsimp only [g, w0]; ring
    rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, integral_congr_ae hae,
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by dsimp [tR]; linarith)]
    have heq : (fun s ↦ (κ + w0) - g s) = fun s ↦ (κ + w0 - g (x₀ : ℝ)) - (g s - g (x₀ : ℝ)) := by
      ext s; ring
    rw [heq, intervalIntegral.integral_sub (f := fun _ ↦ κ + w0 - g (x₀ : ℝ))
        (g := fun s ↦ g s - g (x₀ : ℝ)) intervalIntegrable_const
        ((hg_cont.sub continuous_const).continuousOn.intervalIntegrable),
      intervalIntegral.integral_const, smul_eq_mul]
    simp [tR]
  have h_err_L : |∫ s in tL..(x₀ : ℝ), (g s - g (x₀ : ℝ))| ≤ (|w0| / 4) * h := by
    have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := tL) (b := (x₀ : ℝ))
      (f := fun s ↦ g s - g (x₀ : ℝ)) (C := |w0| / 4) fun s hs ↦ by
      rw [uIoc_of_le (by dsimp [tL]; linarith)] at hs
      have hdist : dist s (x₀ : ℝ) < δ₁ := by
        rw [Real.dist_eq, abs_lt]; dsimp [tL] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (Real.dist_eq (g s) (g (x₀ : ℝ)) ▸ hδ₁ s hdist).le
    simpa [Real.norm_eq_abs, tL, abs_of_pos hh_pos] using h_le
  have h_err_R : |∫ s in (x₀ : ℝ)..tR, (g s - g (x₀ : ℝ))| ≤ (|w0| / 4) * h := by
    have h_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (x₀ : ℝ)) (b := tR)
      (f := fun s ↦ g s - g (x₀ : ℝ)) (C := |w0| / 4) fun s hs ↦ by
      rw [uIoc_of_le (by dsimp [tR]; linarith)] at hs
      have hdist : dist s (x₀ : ℝ) < δ₁ := by
        rw [Real.dist_eq, abs_lt]; dsimp [tR] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      exact (Real.dist_eq (g s) (g (x₀ : ℝ)) ▸ hδ₁ s hdist).le
    simpa [Real.norm_eq_abs, tR, abs_of_pos hh_pos] using h_le
  have hpL_le : |dualCurve zero_lt_one roflinK (roflinF L) u tL 0| ≤ 1 / 10 := by
    have hbd := (p.norm_coe_le_norm ⟨tL, htL_mem⟩).trans hp_norm_le
    rw [dualCurveC0_apply] at hbd
    have h0 : |dualCurve zero_lt_one roflinK (roflinF L) u tL 0| ≤
        ‖dualCurve zero_lt_one roflinK (roflinF L) u tL‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (dualCurve zero_lt_one roflinK (roflinF L) u tL) 0
    exact h0.trans hbd
  have hpR_le : |dualCurve zero_lt_one roflinK (roflinF L) u tR 0| ≤ 1 / 10 := by
    have hbd := (p.norm_coe_le_norm ⟨tR, htR_mem⟩).trans hp_norm_le
    rw [dualCurveC0_apply] at hbd
    have h0 : |dualCurve zero_lt_one roflinK (roflinF L) u tR 0| ≤
        ‖dualCurve zero_lt_one roflinK (roflinF L) u tR‖ := by
      simpa only [Real.norm_eq_abs] using
        PiLp.norm_apply_le (dualCurve zero_lt_one roflinK (roflinF L) u tR) 0
    exact h0.trans hbd
  have hpx_prod : p x₀ 0 * w0 = (1 / 10 : ℝ) * |w0| := by
    have h1 : ⟪p x₀, w₀⟫_ℝ = p x₀ 0 * w0 := fin1_inner (p x₀) w₀
    have h2 : ‖w₀‖ = |w0| := by
      conv_lhs => rw [fin1_eq w₀]
      simp [norm_smul, witUnitVec_norm, Real.norm_eq_abs, w0]
    linarith [hp_each]
  rcases lt_or_gt_of_ne hw0_ne with hw_neg | hw_pos
  · have hpx0 : p x₀ 0 = -(1 / 10 : ℝ) := by
      rw [abs_of_neg hw_neg] at hpx_prod
      exact mul_right_cancel₀ hw0_ne (by linarith)
    rw [dualCurveC0_apply] at hpx0
    have hL_le : (dualCurve zero_lt_one roflinK (roflinF L) u (x₀ : ℝ) -
        dualCurve zero_lt_one roflinK (roflinF L) u tL) 0 ≤ 0 := by
      simp only [PiLp.sub_apply]; linarith [(abs_le.mp hpL_le).1]
    have hR_ge : 0 ≤ (dualCurve zero_lt_one roflinK (roflinF L) u tR -
        dualCurve zero_lt_one roflinK (roflinF L) u (x₀ : ℝ)) 0 := by
      simp only [PiLp.sub_apply]; linarith [(abs_le.mp hpR_le).1]
    rw [abs_of_neg hw_neg] at h_err_L h_err_R
    have h1' : h * (κ - g (x₀ : ℝ)) ≤ -(w0 / 4) * h := by linarith [(abs_le.mp h_err_L).2]
    have h2' : (w0 / 4) * h ≤ h * (κ + w0 - g (x₀ : ℝ)) := by linarith [(abs_le.mp h_err_R).1]
    have hsum_ineq : 0 ≤ h * (w0 / 2) := by
      have hdiff : h * (κ + w0 - g (x₀ : ℝ)) - h * (κ - g (x₀ : ℝ)) = h * w0 := by ring
      linarith
    linarith [mul_neg_of_pos_of_neg hh_pos (show w0 / 2 < 0 by linarith)]
  · have hpx0 : p x₀ 0 = 1 / 10 := by
      rw [abs_of_pos hw_pos] at hpx_prod
      exact mul_right_cancel₀ hw0_ne (by linarith)
    rw [dualCurveC0_apply] at hpx0
    have hL_ge : 0 ≤ (dualCurve zero_lt_one roflinK (roflinF L) u (x₀ : ℝ) -
        dualCurve zero_lt_one roflinK (roflinF L) u tL) 0 := by
      simp only [PiLp.sub_apply]; linarith [(abs_le.mp hpL_le).2]
    have hR_le : (dualCurve zero_lt_one roflinK (roflinF L) u tR -
        dualCurve zero_lt_one roflinK (roflinF L) u (x₀ : ℝ)) 0 ≤ 0 := by
      simp only [PiLp.sub_apply]; linarith [(abs_le.mp hpR_le).2]
    rw [abs_of_pos hw_pos] at h_err_L h_err_R
    have h1' : -(w0 / 4) * h ≤ h * (κ - g (x₀ : ℝ)) := by linarith [(abs_le.mp h_err_L).1]
    have h2' : h * (κ + w0 - g (x₀ : ℝ)) ≤ (w0 / 4) * h := by linarith [(abs_le.mp h_err_R).2]
    have hsum_ineq : h * (w0 / 2) ≤ 0 := by
      have hdiff : h * (κ + w0 - g (x₀ : ℝ)) - h * (κ - g (x₀ : ℝ)) = h * w0 := by ring
      linarith
    linarith [mul_pos hh_pos (show 0 < w0 / 2 by linarith)]

/-- No finite-jump iterate `A.iterate zero_lt_one c` can be a global minimizer of
`bvObjective zero_lt_one roflinK (roflinF L) (1 / 10)` (`L > 0`). Hence no PDAJ trajectory
terminates finitely on `(roflinK, roflinF L, 1 / 10)`. -/
theorem roflin_not_isBVMinimizer_of_activeSet {L : ℝ} (hL : 0 < L)
    (A : ActiveSet 1 1) (c : EuclideanSpace ℝ (Fin 1)) :
    ¬ IsBVMinimizer zero_lt_one roflinK (roflinF L) (1 / 10) (A.iterate zero_lt_one c) := by
  classical
  intro hmin
  let u := A.iterate zero_lt_one c
  have hu_dm : u.derivMeasure = A.measure := ActiveSet.derivMeasure_iterate zero_lt_one A c
  have hu_mv : u.meanValue = c := ActiveSet.meanValue_iterate zero_lt_one A c
  obtain ⟨hT0, hp_mem⟩ :=
    (isBVMinimizer_iff_firstOrder zero_lt_one (by norm_num) roflinK
      (roflinF_strictConvex hL).convexOn (roflinF_contDiff L) u).mp hmin
  let p := dualCurveC0 zero_lt_one roflinK (roflinF L) u hT0
  have hp_pair : VectorMeasure.toC0Dual u.derivMeasure p = (1 / 10 : ℝ) * ‖u.derivMeasure‖ :=
    hp_mem.2
  have hp_norm_le : ‖p‖ ≤ 1 / 10 := by
    have hm := hp_mem.1
    by_cases hq0 : u.derivMeasure = 0
    · simp only [hq0, ne_eq, not_true_eq_false, ↓reduceIte, mem_Icc] at hm
      exact hm.2
    · simp only [ne_eq, hq0, not_false_eq_true, ↓reduceIte, mem_singleton_iff] at hm
      exact hm.le
  by_cases hq0 : A.measure = 0
  · have hu_const : u = VectorIntervalBV.constBV 0 1 c := by
      apply (VectorIntervalBV.bvEquivMeasureProd zero_lt_one).injective
      refine Prod.ext ?_ ?_
      · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
          hu_dm, hq0, VectorIntervalBV.derivMeasure_constBV]
      · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
          hu_mv, VectorIntervalBV.meanValue_constBV zero_lt_one]
    have hT0' := hT0
    rw [hu_const, dualCurve_roflinK_constBV c (right_mem_Icc.mpr zero_le_one)] at hT0'
    have hc0 : c 0 = 0 := by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hT0'
      rw [PiLp.smul_apply, smul_eq_mul, witUnitVec_apply, mul_one, PiLp.zero_apply] at h0
      linarith
    have h14_mem : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hp14_le : ‖p ⟨1 / 4, h14_mem⟩‖ ≤ 1 / 10 := (p.norm_coe_le_norm _).trans hp_norm_le
    rw [dualCurveC0_apply, hu_const, dualCurve_roflinK_constBV c (Ioo_subset_Icc_self h14_mem),
      hc0, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs] at hp14_le
    norm_num at hp14_le
  · have hu_dm_ne : u.derivMeasure ≠ 0 := by rwa [hu_dm]
    let pos : Fin A.size → Ioo (0 : ℝ) 1 := fun j ↦ (A.jump j).pos
    let vec : Fin A.size → EuclideanSpace ℝ (Fin 1) := fun j ↦ A.weight j • (A.jump j).dir
    let S : Finset (Ioo (0 : ℝ) 1) := Finset.univ.image pos
    let w : Ioo (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ ∑ j ∈ Finset.univ with pos j = x, vec j
    have hq_eq : u.derivMeasure = ∑ x ∈ S, VectorMeasure.bvDirac x (w x) := by
      rw [hu_dm, ActiveSet.measure_def]
      have h1 : (∑ j : Fin A.size, A.weight j • (A.jump j).toMeasure) =
          ∑ j : Fin A.size, VectorMeasure.bvDirac (pos j) (vec j) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [ActiveJump.toMeasure_def, VectorMeasure.bvDirac_smul]
      rw [h1, ← Finset.sum_fiberwise_of_maps_to (f := fun j ↦ VectorMeasure.bvDirac (pos j) (vec j))
        (g := pos) (s := Finset.univ) (t := S) (fun j _ ↦ Finset.mem_image_of_mem pos
          (Finset.mem_univ j))]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h_in : ∀ s : Finset (Fin A.size),
          (∀ j ∈ s, pos j = x) →
          ∑ j ∈ s, VectorMeasure.bvDirac (pos j) (vec j) =
            VectorMeasure.bvDirac x (∑ j ∈ s, vec j) := fun s hs ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hs a (Finset.mem_insert_self a s),
            ih (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)), VectorMeasure.bvDirac_add]
      exact h_in _ fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hq_norm : ‖u.derivMeasure‖ = ∑ x ∈ S, ‖w x‖ := by
      conv_lhs => rw [hq_eq]
      exact VectorMeasure.norm_finset_sum_bvDirac (t := fun x : Ioo (0 : ℝ) 1 ↦ x)
        (fun _ _ _ _ h ↦ h) w
    have hx₀_ex : ∃ x₀ ∈ S, w x₀ ≠ 0 := by
      by_contra h_all0
      push Not at h_all0
      have h0 : ‖u.derivMeasure‖ = 0 := by
        rw [hq_norm]
        exact Finset.sum_eq_zero fun x hx ↦ by rw [h_all0 x hx, norm_zero]
      exact hu_dm_ne (norm_eq_zero.mp h0)
    obtain ⟨x₀, hx₀_S, hx₀_ne⟩ := hx₀_ex
    have hp_each : ⟪p x₀, w x₀⟫_ℝ = (1 / 10 : ℝ) * ‖w x₀‖ := by
      have hsum_eq : ∑ x ∈ S, ((1 / 10 : ℝ) * ‖w x‖ - ⟪p x, w x⟫_ℝ) = 0 := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hq_norm]
        have hdual : ∑ x ∈ S, ⟪p x, w x⟫_ℝ = VectorMeasure.toC0Dual u.derivMeasure p := by
          conv_rhs => rw [hq_eq, VectorMeasure.toC0Dual_sum]
          simp [VectorMeasure.toC0Dual_bvDirac_apply]
        linarith [hp_pair]
      have h_nn : ∀ x ∈ S, 0 ≤ (1 / 10 : ℝ) * ‖w x‖ - ⟪p x, w x⟫_ℝ := fun x _ ↦ by
        have h1 : ⟪p x, w x⟫_ℝ ≤ ‖p x‖ * ‖w x‖ := real_inner_le_norm _ _
        have h2 : ‖p x‖ ≤ 1 / 10 := (p.norm_coe_le_norm x).trans hp_norm_le
        nlinarith [norm_nonneg (w x)]
      linarith [(Finset.sum_eq_zero_iff_of_nonneg h_nn).mp hsum_eq x₀ hx₀_S]
    let c' : EuclideanSpace ℝ (Fin 1) := c - ∑ x ∈ S, ((1 - (x : ℝ)) • w x)
    have hsum_dm : ∀ s : Finset (Ioo (0 : ℝ) 1),
        (∑ x ∈ s, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x)).derivMeasure =
          ∑ x ∈ s, VectorMeasure.bvDirac x (w x) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [VectorIntervalBV.derivMeasure_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, VectorIntervalBV.derivMeasure_add,
          VectorIntervalBV.derivMeasure_jumpIndicator, ih]
    have hsum_mv : ∀ s : Finset (Ioo (0 : ℝ) 1),
        (∑ x ∈ s, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x)).meanValue =
          ∑ x ∈ s, ((1 - (x : ℝ)) • w x) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [VectorIntervalBV.meanValue_zero]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, VectorIntervalBV.meanValue_add,
          VectorIntervalBV.meanValue_jumpIndicator zero_lt_one, sub_zero, div_one, ih]
    have hu_decomp : u = VectorIntervalBV.constBV 0 1 c' +
        ∑ x ∈ S, VectorIntervalBV.jumpIndicator zero_lt_one x.2 (w x) := by
      apply (VectorIntervalBV.bvEquivMeasureProd zero_lt_one).injective
      refine Prod.ext ?_ ?_
      · simp only [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.derivMeasure_add,
          VectorIntervalBV.derivMeasure_constBV, zero_add, hsum_dm, hq_eq]
      · simp only [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.meanValue_add,
          VectorIntervalBV.meanValue_constBV zero_lt_one, hsum_mv, hu_mv]
        dsimp only [c']; abel
    obtain ⟨r, hr_pos, hr_sub, κ, hu_left, hu_right⟩ :=
      roflin_ae_left_right_near_atom hx₀_S hu_decomp
    exact roflin_dualCurve_corner_absurd hT0 hp_norm_le hx₀_ne hp_each hr_pos hr_sub hu_left
      hu_right

/-- Starting PDAJ from `ActiveSet.empty 1 1` produces the zero iterate at step `k = 1`. -/
theorem activeSet_one_zero_of_empty {L : ℝ} (hL : 0 < L)
    {A : ℕ → ActiveSet 1 1} {c : ℕ → EuclideanSpace ℝ (Fin 1)} {tHat : ℕ → Ioo (0 : ℝ) 1}
    (hseq : IsPDAJSequence zero_lt_one roflinK (roflinF L) (1 / 10)
      (ActiveSet.empty 1 1) A c tHat) :
    (A 1).size = 0 ∧ (A 1).measure = 0 ∧ (A 1).totalWeight = 0 ∧
      (A 1).iterate zero_lt_one (c 1) = 0 ∧ c 1 = 0 := by
  obtain ⟨_, ⟨μ₁, _, hA1⟩, _⟩ :=
    (isPDAJSequence_iff zero_lt_one roflinK (roflinF L) (1 / 10)
      (ActiveSet.empty 1 1) A c tHat).mp hseq
  have h1_size : (A 1).size = 0 := by
    by_contra hne
    have hpos : 0 < (A 1).size := Nat.pos_of_ne_zero hne
    have hpos' : 0 < (pruneActiveSet (ActiveSet.empty 1 1).jump μ₁).size := hA1 ▸ hpos
    obtain ⟨i, _, _, _⟩ := exists_mem_of_pruneActiveSet (ActiveSet.empty 1 1).jump μ₁ ⟨0, hpos'⟩
    exact Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 (ActiveSet.size_empty 1 1))
  have h1_meas : (A 1).measure = 0 := by
    rw [ActiveSet.measure_def]
    exact Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 h1_size)).elim
  have h1_w : (A 1).totalWeight = 0 := by
    rw [ActiveSet.totalWeight_def]
    exact Finset.sum_eq_zero fun i _ ↦ (Nat.not_lt_zero i.1 (lt_of_lt_of_eq i.2 h1_size)).elim
  have hu1_const : (A 1).iterate zero_lt_one (c 1) = VectorIntervalBV.constBV 0 1 (c 1) := by
    apply (VectorIntervalBV.bvEquivMeasureProd zero_lt_one).injective
    refine Prod.ext ?_ ?_
    · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
        ActiveSet.derivMeasure_iterate, h1_meas, VectorIntervalBV.derivMeasure_constBV]
    · rw [VectorIntervalBV.bvEquivMeasureProd_apply, VectorIntervalBV.bvEquivMeasureProd_apply,
        ActiveSet.meanValue_iterate, VectorIntervalBV.meanValue_constBV zero_lt_one]
  have hT0 := dualCurve_T_eq_zero_of_isPDAJSequence (roflinF_strictConvex hL).convexOn
    (roflinF_contDiff L) hseq le_rfl
  rw [hu1_const, dualCurve_roflinK_constBV (c 1) (right_mem_Icc.mpr zero_le_one)] at hT0
  have hc1_0 : (c 1) 0 = 0 := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hT0
    rw [PiLp.smul_apply, smul_eq_mul, witUnitVec_apply, mul_one, PiLp.zero_apply] at h0
    linarith
  have hc1 : c 1 = 0 := by rw [fin1_eq (c 1), hc1_0, zero_smul]
  have hu1 : (A 1).iterate zero_lt_one (c 1) = 0 := by
    rw [hu1_const, hc1, VectorIntervalBV.constBV_zero]
  exact ⟨h1_size, h1_meas, h1_w, hu1, hc1⟩

/-- Existence of a valid PDAJ trajectory on `(roflinK, roflinF L, 1/10)` starting from
`ActiveSet.empty 1 1`. -/
theorem roflin_exists_pdaj_sequence {L : ℝ} (hL : 0 < L) :
    ∃ (A : ℕ → ActiveSet 1 1) (c : ℕ → EuclideanSpace ℝ (Fin 1)) (tHat : ℕ → Ioo (0 : ℝ) 1),
      IsPDAJSequence zero_lt_one roflinK (roflinF L) (1 / 10) (ActiveSet.empty 1 1) A c tHat :=
  exists_isPDAJSequence zero_lt_one (by norm_num) roflinK
    (roflinF_strictConvex hL).convexOn (roflinF_contDiff L)
    (roflin_bvObjective_radiallyUnbounded hL.le) (ActiveSet.empty 1 1)


end RateCounterexample

end Papers.arxiv_2106_00633

end
