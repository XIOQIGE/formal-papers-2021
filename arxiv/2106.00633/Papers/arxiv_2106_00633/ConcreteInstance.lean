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

public import Papers.arxiv_2106_00633.LinearIterates

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Nondegenerate Intended-Domain Witness

Constructs a concrete, non-degenerate intended-domain instance on $T = 1$, $d = 1$, and
$Y = \mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) satisfying all assumptions of Trautmann–Walter
(Assumption 1, Assumption 2 (**A1–A2**), Assumption 3,
eq. (5.8), and Assumption 4), and instantiates the main
convergence theorems (`pdaj_finite_termination_or_linear_convergence` and
`auxResidual_le_sublinear`) on a concrete PDAJ trajectory.

## Main declarations

- `Papers.arxiv_2106_00633.quadF`: quadratic Hilbert-space tracking functional
  `y ↦ (1 / 2) * ‖y - target‖ ^ 2` with `quadF_contDiff`, `quadF_strictConvex`, `gradF_quadF`,
  `quadF_hasLipschitzGrad`, and `quadF_locallyStronglyConvex`.
- `Papers.arxiv_2106_00633.witUnitVec`, `Papers.arxiv_2106_00633.witK`,
  `Papers.arxiv_2106_00633.witKAdjInf`, `Papers.arxiv_2106_00633.witTarget`,
  `Papers.arxiv_2106_00633.witF`, `Papers.arxiv_2106_00633.witUBar`,
  `Papers.arxiv_2106_00633.witTBar`: concrete bounded-variation optimization instance with
  $K u = (\int_0^1 u, \int_0^1 (1 - 2t)u)$, $y_d = (1/2, -17/4)$, and unique optimal control
  $\bar{u} = \chi_{1/2}\mathbf{e}_0 \neq 0$.
- `Papers.arxiv_2106_00633.wit_bvObjective_radiallyUnbounded`,
  `Papers.arxiv_2106_00633.witUBar_isBVMinimizer`, `Papers.arxiv_2106_00633.wit_bvMinVal`,
  `Papers.arxiv_2106_00633.wit_nondegenerate1`, `Papers.arxiv_2106_00633.wit_isolated`,
  `Papers.arxiv_2106_00633.wit_nondegenerate2`,
  `Papers.arxiv_2106_00633.wit_exists_pdaj_sequence`:
  joint satisfiability of all problem and nondegeneracy hypotheses on `witUBar`.

## Source correspondence

Supports non-vacuity and intended-domain instantiation for Sections 3–5 of `arXiv:2106.00633v1`
(`SuperfastBV.tex`). See `Papers/arxiv_2106_00633/ErrataCounterexamples.lean` for counterexamples
on this witness and on an explicit non-terminating ROF instance.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology InnerProductSpace ZeroAtInfty MeasureTheory.VectorIntervalBV

namespace Papers.arxiv_2106_00633

/-! ### 1. Quadratic tracking fidelity in any Hilbert space -/

section QuadFidelity

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Quadratic Hilbert-space fidelity functional `y ↦ (1 / 2) * ‖y - target‖ ^ 2`. -/
def quadF (target y : Y) : ℝ := (1 / 2 : ℝ) * ‖y - target‖ ^ 2

theorem quadF_def (target y : Y) : quadF target y = (1 / 2 : ℝ) * ‖y - target‖ ^ 2 := by rfl

section InnerProduct

variable [InnerProductSpace ℝ Y]

theorem quadF_contDiff (target : Y) : ContDiff ℝ 1 (quadF target) := by
  have h_eq : quadF target = fun y : Y ↦ (1 / 2 : ℝ) * ‖y - target‖ ^ 2 := by
    ext y; exact quadF_def target y
  have h_sub : ContDiff ℝ 1 (fun y : Y ↦ y - target) := contDiff_id.sub contDiff_const
  rw [h_eq]
  exact contDiff_const.mul (h_sub.norm_sq ℝ)

theorem quadF_strictConvex (target : Y) : StrictConvexOn ℝ Set.univ (quadF target) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [quadF_def, smul_eq_mul]
  have hlin : (a • x + b • y) - target = a • (x - target) + b • (y - target) := by
    calc (a • x + b • y) - target
        = (a • x + b • y) - (a + b) • target := by rw [hab, one_smul]
      _ = a • (x - target) + b • (y - target) := by module
  have hb' : b = 1 - a := by linarith
  have hxy_sq : ‖x - y‖ ^ 2 =
      ‖x - target‖ ^ 2 - 2 * ⟪x - target, y - target⟫_ℝ + ‖y - target‖ ^ 2 := by
    have hsub : x - y = (x - target) - (y - target) := by abel
    rw [hsub, norm_sub_sq_real]
  have hid : a * ‖x - target‖ ^ 2 + b * ‖y - target‖ ^ 2 -
      ‖a • (x - target) + b • (y - target)‖ ^ 2 =
      a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg hb.le, real_inner_smul_left, real_inner_smul_right, hxy_sq, hb']
    ring
  have hpos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))
  rw [hlin]
  linarith

section HilbertGrad

variable [CompleteSpace Y]

theorem quadF_hasFDerivAt (target y : Y) :
    HasFDerivAt (quadF target) (InnerProductSpace.toDual ℝ Y (y - target)) y := by
  have h1 := (HasFDerivAt.norm_sq ((hasFDerivAt_id y).sub_const target)).const_mul (1 / 2 : ℝ)
  have hd_eq : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (id y - target)).comp
      (ContinuousLinearMap.id ℝ Y)) = InnerProductSpace.toDual ℝ Y (y - target) := by
    ext dx
    rw [InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      innerSL_apply_apply, id_eq, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  exact (h1.congr_fderiv hd_eq).congr_of_eventuallyEq
    (Eventually.of_forall fun z ↦ (quadF_def target z).symm)

theorem gradF_quadF (target y : Y) : gradF (quadF target) y = y - target := by
  rw [gradF_def, (quadF_hasFDerivAt target y).fderiv, LinearIsometryEquiv.symm_apply_apply]

theorem quadF_hasLipschitzGrad (target : Y) : HasLipschitzGrad (quadF target) 1 := by
  rw [hasLipschitzGrad_iff]
  refine ⟨zero_lt_one, fun y₁ y₂ ↦ ?_⟩
  rw [gradF_quadF, gradF_quadF, one_mul, show (y₁ - target) - (y₂ - target) = y₁ - y₂ by abel]

theorem quadF_locallyStronglyConvex (target yBar : Y) :
    IsLocallyStronglyConvexAt (quadF target) yBar Set.univ (1 / 2) := by
  rw [isLocallyStronglyConvexAt_iff]
  refine ⟨Filter.univ_mem, by norm_num, fun y _ ↦ ?_⟩
  rw [gradF_quadF, quadF_def, quadF_def]
  have hsub : y - target = (yBar - target) + (y - yBar) := by abel
  rw [hsub, norm_add_sq_real]
  linarith

end HilbertGrad

end InnerProduct

end QuadFidelity

/-! ### 2. Concrete nondegenerate BV witness on `(0, 1) × ℝ¹` with `Y = ℝ²` -/

section ConcreteWitness

private lemma fin1_eq_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = v 0 • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i; simp

private lemma fin1_norm_eq_abs (v : EuclideanSpace ℝ (Fin 1)) : ‖v‖ = |v 0| := by
  conv_lhs => rw [fin1_eq_single v]
  simp [norm_smul, Real.norm_eq_abs]

private lemma fin1_inner_eq (v w : EuclideanSpace ℝ (Fin 1)) : ⟪v, w⟫_ℝ = v 0 * w 0 := by
  conv_lhs => rw [fin1_eq_single v, fin1_eq_single w]
  simp [inner_smul_left, inner_smul_right]
  ring

private lemma fin2_norm_le_abs_sum (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ ≤ |a| + |b| := by
  have h1 : (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  rw [h1]
  calc ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖
      ≤ ‖a • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
          ‖b • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
    _ = |a| + |b| := by simp [norm_smul, Real.norm_eq_abs]

/-- Canonical unit vector `e₀ ∈ ℝ¹`. -/
def witUnitVec : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

@[simp]
theorem witUnitVec_apply (i : Fin 1) : witUnitVec i = 1 := by
  fin_cases i
  simp [witUnitVec]

@[simp]
theorem witUnitVec_norm : ‖witUnitVec‖ = 1 := by
  simp [witUnitVec]

/-- Membership witness `1 / 2 ∈ Ioo 0 1`. -/
lemma witHalfMem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

private def witK₀Fun : ℝ → EuclideanSpace ℝ (Fin 1) :=
  (Ioo (0 : ℝ) 1).indicator (fun _ ↦ witUnitVec)

private def witK₁Fun : ℝ → EuclideanSpace ℝ (Fin 1) :=
  (Ioo (0 : ℝ) 1).indicator (fun t ↦ (1 - 2 * t) • witUnitVec)

private lemma memLp_top_witK₀Fun :
    MemLp witK₀Fun ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
  refine MemLp.of_bound (aestronglyMeasurable_const.indicator measurableSet_Ioo) 1
    (ae_of_all _ fun t ↦ ?_)
  dsimp only [witK₀Fun]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht]

private lemma memLp_top_witK₁Fun :
    MemLp witK₁Fun ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hmeas : AEStronglyMeasurable witK₁Fun (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hcont : Continuous (fun t : ℝ ↦ (1 - 2 * t) • witUnitVec) := by fun_prop
    exact hcont.aestronglyMeasurable.indicator measurableSet_Ioo
  refine MemLp.of_bound hmeas 1 (ae_of_all _ fun t ↦ ?_)
  dsimp only [witK₁Fun]
  by_cases ht : t ∈ Ioo (0 : ℝ) 1
  · simp only [ht, indicator_of_mem, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  · simp [ht]

private lemma memLp_two_witK₀Fun :
    MemLp witK₀Fun 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact memLp_top_witK₀Fun.mono_exponent le_top

private lemma memLp_two_witK₁Fun :
    MemLp witK₁Fun 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have _ : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
  exact memLp_top_witK₁Fun.mono_exponent le_top

/-- Constant `e₀` test mode in `L²((0, 1); ℝ¹)`. -/
def witG₀ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_two_witK₀Fun.toLp witK₀Fun

/-- Linear-in-time test mode `(1 - 2t) e₀` in `L²((0, 1); ℝ¹)`. -/
def witG₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_two_witK₁Fun.toLp witK₁Fun

private def witG₀Inf : Lp (EuclideanSpace ℝ (Fin 1)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_top_witK₀Fun.toLp witK₀Fun

private def witG₁Inf : Lp (EuclideanSpace ℝ (Fin 1)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  memLp_top_witK₁Fun.toLp witK₁Fun

private lemma coeFn_witG₀ :
    (witG₀ : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Ioo 0 1)] witK₀Fun :=
  memLp_two_witK₀Fun.coeFn_toLp

private lemma coeFn_witG₁ :
    (witG₁ : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Ioo 0 1)] witK₁Fun :=
  memLp_two_witK₁Fun.coeFn_toLp

private lemma coeFn_witG₀Inf :
    (witG₀Inf : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Ioo 0 1)] witK₀Fun :=
  memLp_top_witK₀Fun.coeFn_toLp

private lemma coeFn_witG₁Inf :
    (witG₁Inf : ℝ → EuclideanSpace ℝ (Fin 1)) =ᵐ[volume.restrict (Ioo 0 1)] witK₁Fun :=
  memLp_top_witK₁Fun.coeFn_toLp

/-- Concrete observation operator `K : L²((0, 1); ℝ¹) →L[ℝ] ℝ²` integrating `u` against
`1` and `1 - 2t`. -/
def witK :
    Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) :=
  ({ toFun := fun u ↦ WithLp.toLp 2 ![⟪witG₀, u⟫_ℝ, ⟪witG₁, u⟫_ℝ]
     map_add' := fun u v ↦ by
       ext i; fin_cases i <;> simp [inner_add_right]
     map_smul' := fun r u ↦ by
       ext i; fin_cases i <;> simp [inner_smul_right] } :
    Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)).mkContinuous (‖witG₀‖ + ‖witG₁‖) fun u ↦ by
    change ‖(WithLp.toLp 2 ![⟪witG₀, u⟫_ℝ, ⟪witG₁, u⟫_ℝ] : EuclideanSpace ℝ (Fin 2))‖ ≤
      (‖witG₀‖ + ‖witG₁‖) * ‖u‖
    calc ‖(WithLp.toLp 2 ![⟪witG₀, u⟫_ℝ, ⟪witG₁, u⟫_ℝ] : EuclideanSpace ℝ (Fin 2))‖
        ≤ |⟪witG₀, u⟫_ℝ| + |⟪witG₁, u⟫_ℝ| := fin2_norm_le_abs_sum _ _
      _ ≤ ‖witG₀‖ * ‖u‖ + ‖witG₁‖ * ‖u‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = (‖witG₀‖ + ‖witG₁‖) * ‖u‖ := by ring

@[simp]
theorem witK_apply (u : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (Ioo (0 : ℝ) 1))) :
    witK u = WithLp.toLp 2 ![⟪witG₀, u⟫_ℝ, ⟪witG₁, u⟫_ℝ] := by rfl

/-- Bounded $L^\infty$ adjoint realization `K_adj_inf : ℝ² →L[ℝ] L^∞((0, 1); ℝ¹)` of `witK`. -/
def witKAdjInf :
    EuclideanSpace ℝ (Fin 2) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin 1)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1)) :=
  ({ toFun := fun y ↦ y 0 • witG₀Inf + y 1 • witG₁Inf
     map_add' := fun y₁ y₂ ↦ by
       simp only [PiLp.add_apply, add_smul]
       abel
     map_smul' := fun r y ↦ by
       simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] } :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      Lp (EuclideanSpace ℝ (Fin 1)) ⊤ (volume.restrict (Ioo (0 : ℝ) 1))).mkContinuous
    (‖witG₀Inf‖ + ‖witG₁Inf‖) fun y ↦ by
    change ‖y 0 • witG₀Inf + y 1 • witG₁Inf‖ ≤ (‖witG₀Inf‖ + ‖witG₁Inf‖) * ‖y‖
    have hy0 : |y 0| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    have hy1 : |y 1| ≤ ‖y‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y 1
    calc ‖y 0 • witG₀Inf + y 1 • witG₁Inf‖
        ≤ ‖y 0 • witG₀Inf‖ + ‖y 1 • witG₁Inf‖ := norm_add_le _ _
      _ = |y 0| * ‖witG₀Inf‖ + |y 1| * ‖witG₁Inf‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖y‖ * ‖witG₀Inf‖ + ‖y‖ * ‖witG₁Inf‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hy0 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hy1 (norm_nonneg _))
      _ = (‖witG₀Inf‖ + ‖witG₁Inf‖) * ‖y‖ := by ring

private lemma witKAdjInf_apply (y : EuclideanSpace ℝ (Fin 2)) :
    witKAdjInf y = y 0 • witG₀Inf + y 1 • witG₁Inf := by rfl

theorem witK_adjoint_eq (y : EuclideanSpace ℝ (Fin 2)) :
    witK.adjoint y = y 0 • witG₀ + y 1 • witG₁ := by
  symm
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm (witK u) y]
  have hy_in : ⟪witK u, y⟫_ℝ = ⟪witG₀, u⟫_ℝ * y 0 + ⟪witG₁, u⟫_ℝ * y 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, witK_apply, mul_comm]
  rw [hy_in, inner_add_left, inner_smul_left, inner_smul_left]
  simp only [starRingEnd_apply, star_trivial, mul_comm]

theorem wit_hasAdjointLInfty : HasAdjointLInfty 1 witK witKAdjInf := by
  rw [hasAdjointLInfty_iff]
  intro y
  rw [witK_adjoint_eq, witKAdjInf_apply]
  have hinf : ((y 0 • witG₀Inf + y 1 • witG₁Inf : Lp (EuclideanSpace ℝ (Fin 1)) ⊤ _) :
        ℝ → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (Ioo 0 1)] fun t ↦ y 0 • witK₀Fun t + y 1 • witK₁Fun t := by
    filter_upwards [Lp.coeFn_add (y 0 • witG₀Inf) (y 1 • witG₁Inf),
      Lp.coeFn_smul (y 0) witG₀Inf, Lp.coeFn_smul (y 1) witG₁Inf,
      coeFn_witG₀Inf, coeFn_witG₁Inf] with t hadd hs0 hs1 hg0 hg1
    rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hg0, hg1]
  have hl2 : ((y 0 • witG₀ + y 1 • witG₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 _) :
        ℝ → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (Ioo 0 1)] fun t ↦ y 0 • witK₀Fun t + y 1 • witK₁Fun t := by
    filter_upwards [Lp.coeFn_add (y 0 • witG₀) (y 1 • witG₁),
      Lp.coeFn_smul (y 0) witG₀, Lp.coeFn_smul (y 1) witG₁,
      coeFn_witG₀, coeFn_witG₁] with t hadd hs0 hs1 hg0 hg1
    rw [hadd, Pi.add_apply, hs0, hs1, Pi.smul_apply, Pi.smul_apply, hg0, hg1]
  exact hinf.trans hl2.symm

/-- Target vector `y_d = (1/2, -17/4) ∈ ℝ²`. -/
def witTarget : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, -17 / 4]

/-- Quadratic fidelity loss `F y = (1/2) * ‖y - witTarget‖ ^ 2`. -/
def witF : EuclideanSpace ℝ (Fin 2) → ℝ := quadF witTarget

theorem witF_def (y : EuclideanSpace ℝ (Fin 2)) : witF y = quadF witTarget y := by rfl

theorem witF_eq : witF = quadF witTarget := by rfl

/-- Optimal BV control `uBar = jumpIndicator zero_lt_one witHalfMem e₀` on `(0, 1)`. -/
def witUBar : BVSpace 1 1 :=
  VectorIntervalBV.jumpIndicator zero_lt_one witHalfMem witUnitVec

theorem witUBar_def :
    witUBar = VectorIntervalBV.jumpIndicator zero_lt_one witHalfMem witUnitVec := by rfl

/-- Optimal jump location vector `tBar : Fin 1 → Ioo 0 1` with `tBar 0 = 1/2`. -/
def witTBar : Fin 1 → Ioo (0 : ℝ) 1 :=
  fun _ ↦ ⟨1 / 2, witHalfMem⟩

@[simp]
theorem witTBar_apply (i : Fin 1) : (witTBar i : ℝ) = 1 / 2 := by rfl

theorem witUBar_ne_zero : witUBar ≠ 0 := by
  intro h0
  have hd : witUBar.derivMeasure = 0 := by rw [h0, VectorIntervalBV.derivMeasure_zero]
  have hn : ‖witUBar.derivMeasure‖ = 1 := by
    rw [witUBar_def, VectorIntervalBV.derivMeasure_jumpIndicator, VectorMeasure.norm_bvDirac,
      witUnitVec_norm]
  rw [hd, norm_zero] at hn
  norm_num at hn

theorem obsOp_witK_eq (u : BVSpace 1 1) :
    obsOp zero_lt_one witK u =
      WithLp.toLp 2 ![u.meanValue 0,
        ∫ t in Ioo (0 : ℝ) 1, (1 - 2 * t) * (u t) 0] := by
  rw [obsOp_apply, witK_apply]
  congr 1
  ext i
  fin_cases i
  · dsimp
    rw [L2.inner_def]
    have hae : (fun t ↦ ⟪(witG₀ : ℝ → EuclideanSpace ℝ (Fin 1)) t,
          (VectorIntervalBV.toLp2 zero_lt_one u : ℝ → EuclideanSpace ℝ (Fin 1)) t⟫_ℝ)
        =ᵐ[volume.restrict (Ioo 0 1)] fun t ↦ (u t) 0 := by
      filter_upwards [coeFn_witG₀, VectorIntervalBV.coeFn_toLp2 zero_lt_one u,
        ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
        with t ht1 ht2 htm
      rw [ht1, ht2]
      simp [witK₀Fun, htm, fin1_inner_eq, witUnitVec]
    have hm : (u.meanValue) 0 = ∫ t in Ioo (0 : ℝ) 1, (u t) 0 := by
      rw [VectorIntervalBV.meanValue_def, sub_zero, inv_one, one_smul]
      let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
      change eval0 (∫ t in Ioo (0 : ℝ) 1, u t) = ∫ t in Ioo (0 : ℝ) 1, eval0 (u t)
      exact (eval0.integral_comp_comm u.integrableOn).symm
    rw [integral_congr_ae hae, hm]
  · dsimp
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_witG₁, VectorIntervalBV.coeFn_toLp2 zero_lt_one u,
      ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))]
      with t ht1 ht2 htm
    rw [ht1, ht2]
    simp [witK₁Fun, htm, fin1_inner_eq, witUnitVec]

theorem obsOp_witK_constBV (c : EuclideanSpace ℝ (Fin 1)) :
    obsOp zero_lt_one witK (VectorIntervalBV.constBV 0 1 c) = WithLp.toLp 2 ![c 0, 0] := by
  rw [obsOp_witK_eq, VectorIntervalBV.meanValue_constBV zero_lt_one]
  congr 1
  ext i
  fin_cases i
  · simp
  · dsimp
    have hae : (fun t ↦ (1 - 2 * t) * (VectorIntervalBV.constBV 0 1 c t) 0)
        =ᵐ[volume.restrict (Ioo 0 1)] fun t ↦ (1 - 2 * t) * c 0 := by
      filter_upwards [VectorIntervalBV.coeFn_constBV 0 1 c] with t ht
      rw [ht]
    rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    let Fp : ℝ → ℝ := fun t ↦ (t - t ^ 2) * c 0
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt Fp ((1 - 2 * t) * c 0) t := fun t _ ↦ by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa [sq, two_mul] using (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
      exact ((hasDerivAt_id t).sub hsq).mul_const (c 0)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by fun_prop : Continuous (fun t ↦ (1 - 2 * t) * c 0)).continuousOn.intervalIntegrable]
    simp [Fp]

theorem obsOp_witK_jumpIndicator {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (r : ℝ) :
    obsOp zero_lt_one witK (VectorIntervalBV.jumpIndicator zero_lt_one ht₀ (r • witUnitVec)) =
      WithLp.toLp 2 ![r * (1 - t₀), -r * t₀ * (1 - t₀)] := by
  rw [obsOp_witK_eq, VectorIntervalBV.meanValue_jumpIndicator zero_lt_one]
  congr 1
  ext i
  fin_cases i
  · simp [witUnitVec, smul_eq_mul]
    ring
  · dsimp
    have hae : (fun t ↦ (1 - 2 * t) *
          (VectorIntervalBV.jumpIndicator zero_lt_one ht₀ (r • witUnitVec) t) 0)
        =ᵐ[volume.restrict (Ioo 0 1)]
          (Ioo t₀ 1).indicator (fun t ↦ (1 - 2 * t) * r) := by
      filter_upwards [VectorIntervalBV.coeFn_jumpIndicator zero_lt_one ht₀
        (r • witUnitVec)] with t ht
      rw [ht]
      by_cases h : t ∈ Ioo t₀ 1 <;> simp [h, witUnitVec]
    have h_inter : Ioo (0 : ℝ) 1 ∩ Ioo t₀ 1 = Ioo t₀ 1 :=
      inter_eq_right.mpr (Ioo_subset_Ioo ht₀.1.le le_rfl)
    rw [integral_congr_ae hae, setIntegral_indicator measurableSet_Ioo, h_inter,
      setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le ht₀.2.le]
    let Fp : ℝ → ℝ := fun t ↦ (t - t ^ 2) * r
    have hderiv : ∀ t ∈ uIcc t₀ 1, HasDerivAt Fp ((1 - 2 * t) * r) t := fun t _ ↦ by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa [sq, two_mul] using (hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)
      exact ((hasDerivAt_id t).sub hsq).mul_const r
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by fun_prop : Continuous (fun t ↦ (1 - 2 * t) * r)).continuousOn.intervalIntegrable]
    dsimp only [Fp]; ring

theorem obsOp_witK_witUBar :
    obsOp zero_lt_one witK witUBar = WithLp.toLp 2 ![1 / 2, -1 / 4] := by
  have h1 := obsOp_witK_jumpIndicator witHalfMem 1
  rw [one_smul] at h1
  rw [witUBar_def, h1]
  ext i; fin_cases i <;> norm_num

theorem dualCurve_witK_eq (u : BVSpace 1 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dualCurve zero_lt_one witK witF u t =
      ((obsOp zero_lt_one witK u - witTarget) 0 * t +
        (obsOp zero_lt_one witK u - witTarget) 1 * (t * (1 - t))) • witUnitVec := by
  rw [dualCurve_def, witF_eq, gradF_quadF, witK_adjoint_eq,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  set y := obsOp zero_lt_one witK u - witTarget
  have hmono : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioo 0 1) :=
    Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl
  have hae : ((y 0 • witG₀ + y 1 • witG₁ : Lp (EuclideanSpace ℝ (Fin 1)) 2 _) :
        ℝ → EuclideanSpace ℝ (Fin 1))
      =ᵐ[volume.restrict (Ioo 0 t)]
        fun s ↦ (y 0 + y 1 * (1 - 2 * s)) • witUnitVec := by
    have h0 := coeFn_witG₀.filter_mono (ae_mono hmono)
    have h1 := coeFn_witG₁.filter_mono (ae_mono hmono)
    have hadd := (Lp.coeFn_add (y 0 • witG₀) (y 1 • witG₁)).filter_mono (ae_mono hmono)
    have hs0 := (Lp.coeFn_smul (y 0) witG₀).filter_mono (ae_mono hmono)
    have hs1 := (Lp.coeFn_smul (y 1) witG₁).filter_mono (ae_mono hmono)
    have hae_ioo := ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := t))
    filter_upwards [hadd, hs0, hs1, h0, h1, hae_ioo] with s ha s0 s1 g0 g1 hs
    have hs01 : s ∈ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right ht.2 hs
    rw [ha, Pi.add_apply, s0, s1, Pi.smul_apply, Pi.smul_apply, g0, g1]
    simp [witK₀Fun, witK₁Fun, hs01, add_smul, smul_smul]
  rw [integral_congr_ae hae, setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le ht.1]
  let Fp : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun s ↦ (y 0 * s + y 1 * (s - s ^ 2)) • witUnitVec
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt Fp ((y 0 + y 1 * (1 - 2 * s)) • witUnitVec) s := fun s _ ↦ by
    have hsq : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s := by
      simpa [sq, two_mul] using (hasDerivAt_id' s).fun_mul (hasDerivAt_id' s)
    have hscalar : HasDerivAt (fun r : ℝ ↦ y 0 * r + y 1 * (r - r ^ 2))
        (y 0 + y 1 * (1 - 2 * s)) s := by
      simpa [mul_one] using
        ((hasDerivAt_id' s).const_mul (y 0)).fun_add
          (((hasDerivAt_id' s).fun_sub hsq).const_mul (y 1))
    exact hscalar.smul_const witUnitVec
  have hint_cont : Continuous (fun s ↦ (y 0 + y 1 * (1 - 2 * s)) • witUnitVec) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    hint_cont.continuousOn.intervalIntegrable]
  dsimp only [Fp]
  simp [sub_zero]
  congr 1
  ring

theorem dualCurve_witUBar_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dualCurve zero_lt_one witK witF witUBar t = (4 * t * (1 - t)) • witUnitVec := by
  rw [dualCurve_witK_eq witUBar ht, obsOp_witK_witUBar]
  have hy0 : (WithLp.toLp 2 (![1 / 2, -1 / 4] : Fin 2 → ℝ) - witTarget) 0 = 0 := by
    simp [witTarget]
  have hy1 : (WithLp.toLp 2 (![1 / 2, -1 / 4] : Fin 2 → ℝ) - witTarget) 1 = 4 := by
    simp [witTarget]; norm_num
  rw [hy0, hy1, zero_mul, zero_add]
  congr 1
  ring

theorem wit_bvObjective_radiallyUnbounded :
    IsRadiallyUnbounded (bvObjective zero_lt_one witK witF 1) := by
  rw [isRadiallyUnbounded_iff]
  intro M
  refine ⟨2 * max M 0 + 2 * ‖witTarget‖ + 1, fun u hu ↦ ?_⟩
  have hpoinc := VectorIntervalBV.poincare_upper zero_lt_one u
  rw [sub_zero] at hpoinc
  norm_num at hpoinc
  have hmean_le : ‖u.meanValue‖ ≤ ‖obsOp zero_lt_one witK u‖ := by
    rw [fin1_norm_eq_abs u.meanValue, obsOp_witK_eq]
    simpa only [Real.norm_eq_abs, Matrix.cons_val_zero] using
      PiLp.norm_apply_le (WithLp.toLp 2 ![u.meanValue 0,
        ∫ t in Ioo (0 : ℝ) 1, (1 - 2 * t) * (u t) 0] : EuclideanSpace ℝ (Fin 2)) 0
  have hobs_tri : ‖obsOp zero_lt_one witK u‖ ≤
      ‖obsOp zero_lt_one witK u - witTarget‖ + ‖witTarget‖ := by
    simpa only [sub_add_cancel] using norm_add_le (obsOp zero_lt_one witK u - witTarget) witTarget
  have hsq : ‖obsOp zero_lt_one witK u - witTarget‖ ≤
      (1 / 2 : ℝ) * ‖obsOp zero_lt_one witK u - witTarget‖ ^ 2 + 1 / 2 := by
    nlinarith [sq_nonneg (‖obsOp zero_lt_one witK u - witTarget‖ - 1)]
  rw [bvObjective_def, witF_def, quadF_def, one_mul]
  linarith [le_max_left M 0]

theorem witUBar_isBVMinimizer : IsBVMinimizer zero_lt_one witK witF 1 witUBar := by
  rw [witF_eq, isBVMinimizer_iff_firstOrder zero_lt_one zero_lt_one witK
    (quadF_strictConvex witTarget).convexOn (quadF_contDiff witTarget)]
  have hT0 : dualCurve zero_lt_one witK (quadF witTarget) witUBar 1 = 0 := by
    rw [← witF_eq, dualCurve_witUBar_eq (right_mem_Icc.mpr zero_le_one)]
    simp
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dualCurve zero_lt_one witK (quadF witTarget) witUBar t‖ =
        1 - 4 * (t - 1 / 2) ^ 2 := fun t ht ↦ by
    rw [← witF_eq, dualCurve_witUBar_eq ht, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [ht.1, ht.2])]
    ring
  have hnorm_eq : ‖dualCurveC0 zero_lt_one witK (quadF witTarget) witUBar hT0‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun t ↦ ?_
      rw [dualCurveC0_apply, hpt t (Ioo_subset_Icc_self t.2)]
      linarith [sq_nonneg ((t : ℝ) - 1 / 2)]
    · have hh := (dualCurveC0 zero_lt_one witK (quadF witTarget) witUBar hT0).norm_coe_le_norm
        (witTBar 0)
      rw [dualCurveC0_apply, hpt (witTBar 0 : ℝ) (Ioo_subset_Icc_self (witTBar 0).2)] at hh
      simpa [witTBar] using hh
  have h_deriv : witUBar.derivMeasure = VectorMeasure.bvDirac ⟨1 / 2, witHalfMem⟩ witUnitVec := by
    rw [witUBar_def, VectorIntervalBV.derivMeasure_jumpIndicator]
  have hderiv_ne : witUBar.derivMeasure ≠ 0 := by
    intro hd
    have hn : ‖witUBar.derivMeasure‖ = 1 := by
      rw [h_deriv, VectorMeasure.norm_bvDirac, witUnitVec_norm]
    rw [hd, norm_zero] at hn
    norm_num at hn
  refine ⟨hT0, ?_, ?_⟩
  · simp only [ne_eq, hderiv_ne, not_false_eq_true, ↓reduceIte, mem_singleton_iff, hnorm_eq]
  · rw [h_deriv, VectorMeasure.toC0Dual_bvDirac_apply, dualCurveC0_apply, ← witF_eq,
      dualCurve_witUBar_eq (by constructor <;> norm_num), VectorMeasure.norm_bvDirac,
      witUnitVec_norm, mul_one, fin1_inner_eq, witUnitVec]
    norm_num

theorem wit_bvMinVal : bvMinVal zero_lt_one witK witF 1 = 9 := by
  rw [← bvObjective_eq_bvMinVal_of_isBVMinimizer zero_lt_one witK witUBar_isBVMinimizer,
    bvObjective_def, obsOp_witK_witUBar, witUBar_def, VectorIntervalBV.derivMeasure_jumpIndicator,
    VectorMeasure.norm_bvDirac, witUnitVec_norm, witF_def, quadF_def, one_mul]
  have hnorm_sq : ‖(WithLp.toLp 2 (![1 / 2, -1 / 4] : Fin 2 → ℝ) - witTarget :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [witTarget, Fin.sum_univ_two]
    norm_num
  rw [hnorm_sq]
  norm_num

theorem wit_nondegenerate1 :
    NondegenerateSourceAssump1 zero_lt_one witK witF 1 witUBar witTBar := by
  have hT0 : dualCurve zero_lt_one witK witF witUBar 1 = 0 := by
    rw [dualCurve_witUBar_eq (right_mem_Icc.mpr zero_le_one)]
    simp
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖dualCurve zero_lt_one witK witF witUBar t‖ = 1 - 4 * (t - 1 / 2) ^ 2 := fun t ht ↦ by
    rw [dualCurve_witUBar_eq ht, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [ht.1, ht.2])]
    ring
  have hnorm_eq : ‖dualCurveC0 zero_lt_one witK witF witUBar hT0‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le zero_le_one).mpr fun t ↦ ?_
      rw [dualCurveC0_apply, hpt t (Ioo_subset_Icc_self t.2)]
      linarith [sq_nonneg ((t : ℝ) - 1 / 2)]
    · have hh := (dualCurveC0 zero_lt_one witK witF witUBar hT0).norm_coe_le_norm (witTBar 0)
      rw [dualCurveC0_apply, hpt (witTBar 0 : ℝ) (Ioo_subset_Icc_self (witTBar 0).2)] at hh
      simpa [witTBar] using hh
  have hrange : Set.range witTBar =
      {t : Ioo (0 : ℝ) 1 | ‖dualCurve zero_lt_one witK witF witUBar (t : ℝ)‖ = 1} := by
    ext t
    simp only [Set.mem_range, Set.mem_ofPred_eq, witTBar]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, rfl⟩
      rw [hpt _ (by constructor <;> norm_num)]
      norm_num
    · intro ht_eq
      rw [hpt t (Ioo_subset_Icc_self t.2)] at ht_eq
      have hsq0 : ((t : ℝ) - 1 / 2) ^ 2 = 0 := by linarith
      refine ⟨0, Subtype.ext ?_⟩
      linarith [sq_eq_zero_iff.mp hsq0]
  have hp_half : dualCurve zero_lt_one witK witF witUBar (witTBar 0 : ℝ) = witUnitVec := by
    rw [dualCurve_witUBar_eq (Ioo_subset_Icc_self (witTBar 0).2)]
    dsimp only [witTBar]
    norm_num
  have hli : LinearIndependent ℝ (Sum.elim
      (fun i : Fin 1 ↦ obsOp zero_lt_one witK (VectorIntervalBV.jumpIndicator zero_lt_one
        (witTBar i).2 (dualCurve zero_lt_one witK witF witUBar (witTBar i : ℝ))))
      (fun j : Fin 1 ↦ obsOp zero_lt_one witK (VectorIntervalBV.constBV 0 1
        (EuclideanSpace.single j (1 : ℝ))))) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one] at ha
    simp only [Sum.elim_inl, Sum.elim_inr] at ha
    have hinl : obsOp zero_lt_one witK (VectorIntervalBV.jumpIndicator zero_lt_one (witTBar 0).2
        (dualCurve zero_lt_one witK witF witUBar (witTBar 0 : ℝ))) =
        WithLp.toLp 2 ![1 / 2, -1 / 4] := by
      have h_ind : VectorIntervalBV.jumpIndicator zero_lt_one (witTBar 0).2
          (dualCurve zero_lt_one witK witF witUBar (witTBar 0 : ℝ)) = witUBar := by
        rw [hp_half]
        exact witUBar_def.symm
      rw [h_ind, obsOp_witK_witUBar]
    have hinr : obsOp zero_lt_one witK
        (VectorIntervalBV.constBV 0 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        WithLp.toLp 2 ![1, 0] := by
      rw [obsOp_witK_constBV]
      ext i; fin_cases i <;> simp
    rw [hinl, hinr] at ha
    have ha0 : a (Sum.inl 0) * (1 / 2) + a (Sum.inr 0) * 1 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) ha
      simpa using this
    have ha1 : a (Sum.inl 0) * (-1 / 4) + a (Sum.inr 0) * 0 = 0 := by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) ha
      simpa using this
    have h_inl0 : a (Sum.inl 0) = 0 := by linarith
    have h_inr0 : a (Sum.inr 0) = 0 := by linarith
    intro x
    rcases x with i | j
    · fin_cases i; exact h_inl0
    · fin_cases j; exact h_inr0
  exact (nondegenerateSourceAssump1_iff zero_lt_one witK witF 1 witUBar witTBar).mpr
    ⟨hT0, hnorm_eq, hrange, hli⟩

theorem wit_isolated :
    IsIsolatedMaximizers zero_lt_one witK witF 1 witUBar witTBar (1 / 4) (1 / 4) := by
  rw [isIsolatedMaximizers_iff]
  refine ⟨by norm_num, by norm_num, Fin.forall_fin_one.mpr fun t ht ↦ ?_,
    fun i j hij ↦ absurd (Subsingleton.elim i j) hij, fun t ht hnot ↦ ?_⟩
  · dsimp only [witTBar] at ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have ht_not := hnot 0
    dsimp only [witTBar] at ht_not
    have hdist : (1 / 4 : ℝ) ≤ |t - 1 / 2| := by
      rw [le_abs']
      by_contra hlt
      push Not at hlt
      exact ht_not ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    have hsq : (1 / 16 : ℝ) ≤ (t - 1 / 2) ^ 2 := by
      nlinarith [sq_abs (t - 1 / 2)]
    rw [dualCurve_witUBar_eq ht, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [ht.1, ht.2])]
    nlinarith

theorem wit_nondegenerate2 :
    NondegenerateSourceAssump2 zero_lt_one witK witF 1 witUBar witTBar (1 / 4) 4 witKAdjInf := by
  rw [nondegenerateSourceAssump2_iff]
  refine ⟨by norm_num, Fin.forall_fin_one.mpr ?_, Fin.forall_fin_one.mpr fun t ht ↦ ?_,
    wit_hasAdjointLInfty⟩
  · obtain ⟨_, _, h_norm, _⟩ := coroll_uniqueness_decomp one_pos
      (quadF_strictConvex witTarget).convexOn (quadF_contDiff witTarget)
      (witF_eq ▸ witUBar_isBVMinimizer) (witF_eq ▸ wit_nondegenerate1)
    rw [Fin.sum_univ_one] at h_norm
    rw [← h_norm, witUBar_def, VectorIntervalBV.derivMeasure_jumpIndicator,
      VectorMeasure.norm_bvDirac, witUnitVec_norm]
    exact zero_lt_one
  · have ht01 : t ∈ Icc (0 : ℝ) 1 := by
      dsimp only [witTBar] at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [dualCurve_witUBar_eq ht01, norm_smul, witUnitVec_norm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ 4 * t * (1 - t) by nlinarith [ht01.1, ht01.2]), sq_abs]
    dsimp only [witTBar]
    nlinarith

/-- Joint non-vacuity instantiation of `auxResidual_le_sublinear` and
`pdaj_finite_termination_or_linear_convergence` on the concrete witness
`(witK, witF, witUBar, witTBar, witKAdjInf)` starting from `ActiveSet.empty 1 1`. -/
theorem wit_exists_pdaj_sequence :
    ∃ (A : ℕ → ActiveSet 1 1) (c : ℕ → EuclideanSpace ℝ (Fin 1))
      (tHat : ℕ → Ioo (0 : ℝ) 1),
      IsPDAJSequence zero_lt_one witK witF 1 (ActiveSet.empty 1 1) A c tHat ∧
      ((∃ K₀ ≥ 1, ∀ k : ℕ, K₀ ≤ k → (A k).iterate zero_lt_one (c k) = witUBar) ∨
        ∃ (ζ : ℝ) (C : ℝ) (K₀ : ℕ), 0 < ζ ∧ ζ < 1 ∧ 0 < C ∧ 1 ≤ K₀ ∧
          ∀ k : ℕ, K₀ ≤ k →
            primalResidual zero_lt_one witK witF 1 ((A k).iterate zero_lt_one (c k)) +
              VectorIntervalBV.strictDist ((A k).iterate zero_lt_one (c k)) witUBar ≤
                C * ζ ^ k) := by
  obtain ⟨A, c, tHat, hseq⟩ := exists_isPDAJSequence zero_lt_one zero_lt_one witK
    (quadF_strictConvex witTarget).convexOn (quadF_contDiff witTarget)
    (witF_eq ▸ wit_bvObjective_radiallyUnbounded) (ActiveSet.empty 1 1)
  refine ⟨A, c, tHat, witF_eq ▸ hseq, ?_⟩
  exact pdaj_finite_termination_or_linear_convergence zero_lt_one
    (quadF_strictConvex witTarget) (quadF_contDiff witTarget)
    (witF_eq ▸ wit_bvObjective_radiallyUnbounded) (quadF_hasLipschitzGrad witTarget)
    (witF_eq ▸ witUBar_isBVMinimizer) (quadF_locallyStronglyConvex witTarget _)
    (witF_eq ▸ wit_nondegenerate1) (witF_eq ▸ wit_isolated) (witF_eq ▸ wit_nondegenerate2) hseq

end ConcreteWitness

end Papers.arxiv_2106_00633

end
