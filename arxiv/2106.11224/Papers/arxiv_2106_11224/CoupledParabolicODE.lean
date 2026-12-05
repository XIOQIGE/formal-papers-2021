module

public import PaperLib.Analysis.PDE.SemilinearParabolicODE.WellPosedness
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2106_11224.ImpulsiveSystem

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Nonlinear Coupled Parabolic--ODE Impulsive System: Well-Posedness and Growth Bounds

Formalization of the nonlinear coupled parabolic--ODE impulsive system setup, forcing regularity,
global well-posedness, impulsive cocycle verification, and finite-horizon / discrete growth
bounds from Section 5 (and Appendix, Section 7.3) of Dashkovskiy and Slynko (`arXiv:2106.11224v1`):
$$\partial_t x = a^2 \partial_{zz} x + \Phi(x) + B(z) y + d_{11}(z, t), \qquad
  \dot{y} = c^2 y + \int_0^l D(z) x(z, t)\,dz + d_{12}(t),$$
with homogeneous Dirichlet boundary conditions $x(0, t) = x(l, t) = 0$ and impulsive jump map
$$g(x, y, \mu) = \Big(\alpha(\cdot) x + \beta(\cdot) y + \mu_1,\;
  \int_0^l \gamma(z) x(z)\,dz + \delta y + \mu_2\Big).$$

All results in this module—including forcing regularity, energy and finite-interval a priori /
linear-growth estimates, and the global continuous evolution cocycle `coupledFlow` built on
`SemilinearParabolicODE.coupledParabolicODEFlow`—are proved unconditionally under standard Lean
axioms.

## Main declarations

* `CoupledState`, `L2State`, `CoupledSignal`, `CoupledDiscreteSignal`,
  `coupledSignal_isContinuousInputSpace`, `coupledDiscreteSignal_isDiscreteInputSpace`:
  Hilbert state spaces $X = U_1 = U_2 = H_0^1(0, l) \times \mathbb{R}$, $\widehat X = L^2(0, l)
  \times \mathbb{R}$, locally Hölder bounded continuous input space $\mathcal{U}_1$, and bounded
  discrete input space $\mathcal{U}_2$.
* `CoupledParabolicSystem`, `exampleCoupledSystem`: system parameters and non-vacuity witness
  instantiated on Subsection 5.1.
* `symMat2`, `symMat2MaxEig`, `symMat2_quad_le_maxEig`: explicit $2\times 2$ symmetric Rayleigh
  bound.
* `coupledForcing₁`, `coupledForcing₂`, `coupledJump`, `coupledForcing_isLocHolderLocLipOn`,
  `coupledForcing_isBoundedOnBoundedOn`: forcing regularity and boundedness on bounded sets
  (`\eqref{loclip}`).
* `hasDerivAt_V_coupled`, `coupledForcing_apriori_bound`, `coupledFlow`,
  `coupledFlow_isContinuousDynSysWithInputs`, `coupledImpulsiveTraj`,
  `coupledImpulsive_isImpulsiveSystem`, `coupledImpulsive_satisfiesGrowthAssumption`: $H_0^1
  \times \mathbb{R}$ energy inequality (`\eqref{metka}`), global existence cocycle, impulsive
  system verification, and Assumption 1 (`\eqref{1.2}`--`\eqref{1.3}`).

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`, Section 5 & Appendix):
  * Section 5 setup (`\eqref{Exampl}`--`\eqref{Exampl**}`): `CoupledState`, `L2State`,
    `CoupledSignal`, `CoupledDiscreteSignal`, `CoupledParabolicSystem`, `coupledForcing₁`,
    `coupledForcing₂`, `coupledJump`.
  * `\eqref{loclip}`: `compContDiffDirichletH10_lipschitzOn`,
    `coupledForcing_isLocHolderLocLipOn`, `coupledForcing_isBoundedOnBoundedOn`.
  * Global existence (`\eqref{GlobalEx}`, `\eqref{metka}`): `hasDerivAt_V_coupled`,
    `coupledForcing_apriori_bound`, `coupledFlow`,
    `coupledFlow_isContinuousDynSysWithInputs`, `coupledImpulsive_isImpulsiveSystem`,
    `coupledImpulsive_satisfiesGrowthAssumption`.

## Formalization notes

* In condition (i) (`ISS-2.tex:936`), local Lipschitzness of `Φ'` is parenthetically phrased
  with one center point `s₀`; the composition Lipschitz argument (`\eqref{loclip}`) uses
  standard local Lipschitzness `LocallyLipschitz (deriv Φ)` on compact intervals.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter Matrix MeasureTheory Metric Set SemilinearParabolicODE TauCeti TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal InnerProductSpace Matrix Real Topology
open intervalIntegral

/-! ### 1. State Spaces, Input Signal Spaces, and System Parameters -/

section SpacesAndParameters

/-- Coupled Sobolev--ODE state space $X = U_1 = U_2 = H_0^1(0, l) \times \mathbb{R}$ equipped
with the Hilbert norm `‖(x, y)‖² = ‖x‖_{H₀¹}² + y²`. -/
abbrev CoupledState (l : ℝ) : Type := WithLp 2 (DirichletH10Space l × ℝ)

/-- Coupled $L^2$ ambient space $\widehat X = L^2(0, l) \times \mathbb{R}$ equipped with the
Hilbert norm `‖(x, y)‖² = ‖x‖_{L²}² + y²`. -/
abbrev L2State (l : ℝ) : Type := WithLp 2 (Lp ℝ 2 (volume.restrict (Ioo 0 l)) × ℝ)

theorem coupledState_norm_sq {l : ℝ} (x : DirichletH10Space l) (y : ℝ) :
    ‖(WithLp.toLp 2 (x, y) : CoupledState l)‖ ^ 2 = ‖x‖ ^ 2 + y ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

theorem coupledState_norm_fst_le {l : ℝ} (z : CoupledState l) : ‖z.ofLp.1‖ ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg ‖z.snd‖)

theorem coupledState_abs_snd_le {l : ℝ} (z : CoupledState l) : |z.ofLp.2| ≤ ‖z‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg z)
  rw [WithLp.prod_norm_sq_eq_of_L2, sq_abs]
  change z.ofLp.2 ^ 2 ≤ ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2
  simp [Real.norm_eq_abs, sq_abs]

theorem coupledState_norm_le_add {l : ℝ} (z : CoupledState l) :
    ‖z‖ ≤ ‖z.ofLp.1‖ + |z.ofLp.2| := by
  refine le_of_sq_le_sq ?_ (add_nonneg (norm_nonneg _) (abs_nonneg _))
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
  change ‖z.ofLp.1‖ ^ 2 + z.ofLp.2 ^ 2 ≤ _
  nlinarith [norm_nonneg z.ofLp.1, abs_nonneg z.ofLp.2, sq_abs z.ofLp.2]

theorem l2State_norm_sq {l : ℝ} (x : Lp ℝ 2 (volume.restrict (Ioo 0 l))) (y : ℝ) :
    ‖(WithLp.toLp 2 (x, y) : L2State l)‖ ^ 2 = ‖x‖ ^ 2 + y ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- Continuous input signal space `𝒰₁ = L^∞(U₁) ∩ H_loc(ℝ, U₁)` taking values in
`CoupledState l` with supremum norm induced from `ℝ →ᵇ CoupledState l`. -/
@[ext]
structure CoupledSignal (l : ℝ) where
  /-- Underlying bounded continuous function `ℝ →ᵇ CoupledState l`. -/
  toBCF : ℝ →ᵇ CoupledState l
  locHolder : ∀ tStar : ℝ, ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
    ∀ t₁ t₂ : ℝ, |t₁ - tStar| < ρ → |t₂ - tStar| < ρ →
      ‖toBCF t₁ - toBCF t₂‖ ≤ L * |t₁ - t₂| ^ ν

private lemma rpow_le_rpow_of_le_one {r ν₁ ν₂ : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hν : ν₂ ≤ ν₁) (hν₂ : 0 < ν₂) : r ^ ν₁ ≤ r ^ ν₂ := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · rw [Real.zero_rpow (lt_of_lt_of_le hν₂ hν).ne', Real.zero_rpow hν₂.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge hr_pos hr1 hν

private lemma locHolder_add {l : ℝ} (f g : ℝ →ᵇ CoupledState l)
    (hf : ∀ tStar : ℝ, ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t₁ t₂ : ℝ, |t₁ - tStar| < ρ → |t₂ - tStar| < ρ → ‖f t₁ - f t₂‖ ≤ L * |t₁ - t₂| ^ ν)
    (hg : ∀ tStar : ℝ, ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t₁ t₂ : ℝ, |t₁ - tStar| < ρ → |t₂ - tStar| < ρ → ‖g t₁ - g t₂‖ ≤ L * |t₁ - t₂| ^ ν) :
    ∀ tStar : ℝ, ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t₁ t₂ : ℝ, |t₁ - tStar| < ρ → |t₂ - tStar| < ρ →
        ‖(f + g) t₁ - (f + g) t₂‖ ≤ L * |t₁ - t₂| ^ ν := fun tStar ↦ by
  obtain ⟨ρ₁, hρ₁, L₁, hL₁, ν₁, hν₁, hf'⟩ := hf tStar
  obtain ⟨ρ₂, hρ₂, L₂, hL₂, ν₂, hν₂, hg'⟩ := hg tStar
  refine ⟨min (min ρ₁ ρ₂) (1 / 2), by positivity, L₁ + L₂, add_nonneg hL₁ hL₂,
    min ν₁ ν₂, ⟨lt_min hν₁.1 hν₂.1, (min_le_left _ _).trans hν₁.2⟩, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  have hdist : |t₁ - t₂| ≤ 1 := by
    rw [show t₁ - t₂ = (t₁ - tStar) - (t₂ - tStar) by ring]
    linarith [abs_sub (t₁ - tStar) (t₂ - tStar),
      ht₁.trans_le (min_le_right _ _), ht₂.trans_le (min_le_right _ _)]
  have hp₁ := rpow_le_rpow_of_le_one (abs_nonneg _) hdist (min_le_left ν₁ ν₂) (lt_min hν₁.1 hν₂.1)
  have hp₂ := rpow_le_rpow_of_le_one (abs_nonneg _) hdist (min_le_right ν₁ ν₂) (lt_min hν₁.1 hν₂.1)
  calc ‖(f + g) t₁ - (f + g) t₂‖
      = ‖(f t₁ - f t₂) + (g t₁ - g t₂)‖ := by
        simp only [FunLike.coe_add, Pi.add_apply]; abel_nf
    _ ≤ ‖f t₁ - f t₂‖ + ‖g t₁ - g t₂‖ := norm_add_le _ _
    _ ≤ L₁ * |t₁ - t₂| ^ ν₁ + L₂ * |t₁ - t₂| ^ ν₂ := add_le_add
        (hf' t₁ t₂ (ht₁.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
          (ht₂.trans_le ((min_le_left _ _).trans (min_le_left _ _))))
        (hg' t₁ t₂ (ht₁.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
          (ht₂.trans_le ((min_le_left _ _).trans (min_le_right _ _))))
    _ ≤ L₁ * |t₁ - t₂| ^ min ν₁ ν₂ + L₂ * |t₁ - t₂| ^ min ν₁ ν₂ := add_le_add
        (mul_le_mul_of_nonneg_left hp₁ hL₁) (mul_le_mul_of_nonneg_left hp₂ hL₂)
    _ = (L₁ + L₂) * |t₁ - t₂| ^ min ν₁ ν₂ := by ring

private lemma locHolder_smul {l : ℝ} (c : ℝ) (f : ℝ →ᵇ CoupledState l)
    (hf : ∀ tStar : ℝ, ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t₁ t₂ : ℝ, |t₁ - tStar| < ρ → |t₂ - tStar| < ρ → ‖f t₁ - f t₂‖ ≤ L * |t₁ - t₂| ^ ν) :
    ∀ tStar : ℝ, ∃ ρ > (0 : ℝ), ∃ L : ℝ, 0 ≤ L ∧ ∃ ν ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t₁ t₂ : ℝ, |t₁ - tStar| < ρ → |t₂ - tStar| < ρ →
        ‖(c • f) t₁ - (c • f) t₂‖ ≤ L * |t₁ - t₂| ^ ν := fun tStar ↦ by
  obtain ⟨ρ, hρ, L, hL, ν, hν, hf'⟩ := hf tStar
  refine ⟨ρ, hρ, |c| * L, by positivity, ν, hν, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
  calc ‖(c • f) t₁ - (c • f) t₂‖
      = ‖c • (f t₁ - f t₂)‖ := by simp only [FunLike.coe_smul, Pi.smul_apply, smul_sub]
    _ = |c| * ‖f t₁ - f t₂‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * (L * |t₁ - t₂| ^ ν) := mul_le_mul_of_nonneg_left (hf' t₁ t₂ ht₁ ht₂) (abs_nonneg _)
    _ = |c| * L * |t₁ - t₂| ^ ν := by ring

/-- Additive commutative group structure on `CoupledSignal l`. -/
scoped instance instAddCommGroupCoupledSignal (l : ℝ) : AddCommGroup (CoupledSignal l) where
  add f g := ⟨f.toBCF + g.toBCF, by exact locHolder_add f.toBCF g.toBCF f.locHolder g.locHolder⟩
  zero := ⟨0, by exact fun _ ↦ ⟨1, zero_lt_one, 0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩,
    fun _ _ _ _ ↦ by simp⟩⟩
  neg f := ⟨-f.toBCF, by
    simpa only [neg_one_smul] using locHolder_smul (-1 : ℝ) f.toBCF f.locHolder⟩
  sub f g := ⟨f.toBCF - g.toBCF, by
    simpa only [sub_eq_add_neg, ← neg_one_smul ℝ g.toBCF] using
      locHolder_add f.toBCF ((-1 : ℝ) • g.toBCF) f.locHolder
        (locHolder_smul (-1 : ℝ) g.toBCF g.locHolder)⟩
  nsmul n f := ⟨n • f.toBCF, by
    simpa only [Nat.cast_smul_eq_nsmul] using locHolder_smul (n : ℝ) f.toBCF f.locHolder⟩
  zsmul n f := ⟨n • f.toBCF, by
    simpa only [Int.cast_smul_eq_zsmul] using locHolder_smul (n : ℝ) f.toBCF f.locHolder⟩
  add_assoc _ _ _ := by ext1; exact add_assoc _ _ _
  zero_add _ := by ext1; exact zero_add _
  add_zero _ := by ext1; exact add_zero _
  neg_add_cancel _ := by ext1; exact neg_add_cancel _
  add_comm _ _ := by ext1; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext1; exact sub_eq_add_neg _ _
  nsmul_zero _ := by ext1; exact zero_nsmul _
  nsmul_succ _ _ := by ext1; exact succ_nsmul _ _
  zsmul_zero' _ := by ext1; exact zero_zsmul _
  zsmul_succ' _ _ := by ext1; exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' _ _ := by ext1; exact SubNegMonoid.zsmul_neg' _ _

/-- Supremum-normed additive commutative group structure on `CoupledSignal l`. -/
scoped instance instNormedAddCommGroupCoupledSignal (l : ℝ) :
    NormedAddCommGroup (CoupledSignal l) :=
  NormedAddCommGroup.induced (CoupledSignal l) (ℝ →ᵇ CoupledState l)
    ({ toFun := CoupledSignal.toBCF, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      CoupledSignal l →+ (ℝ →ᵇ CoupledState l))
    (fun _ _ h ↦ CoupledSignal.ext h)

theorem coupledSignal_norm_eq {l : ℝ} (d : CoupledSignal l) : ‖d‖ = ‖d.toBCF‖ := rfl

/-- Pointwise evaluation `eval₁ d t = d(t)` on `CoupledSignal l`. -/
def coupledEval₁ {l : ℝ} (d : CoupledSignal l) (t : ℝ) : CoupledState l := d.toBCF t

theorem coupledEval₁_apply {l : ℝ} (d : CoupledSignal l) (t : ℝ) :
    coupledEval₁ d t = d.toBCF t := rfl

/-- Time shift `(shift τ d)(t) = d(t + τ)` on `CoupledSignal l`. -/
def coupledShift {l : ℝ} (τ : ℝ) (d : CoupledSignal l) : CoupledSignal l where
  toBCF := d.toBCF.compContinuous ⟨fun t ↦ t + τ, continuous_id.add continuous_const⟩
  locHolder := fun tStar ↦ by
    obtain ⟨ρ, hρ, L, hL, ν, hν, hd⟩ := d.locHolder (tStar + τ)
    refine ⟨ρ, hρ, L, hL, ν, hν, fun t₁ t₂ ht₁ ht₂ ↦ ?_⟩
    simpa only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
      show (t₁ + τ) - (t₂ + τ) = t₁ - t₂ by ring] using hd (t₁ + τ) (t₂ + τ)
      (by simpa [show t₁ + τ - (tStar + τ) = t₁ - tStar by ring] using ht₁)
      (by simpa [show t₂ + τ - (tStar + τ) = t₂ - tStar by ring] using ht₂)

@[simp]
theorem coupledEval₁_coupledShift {l : ℝ} (τ : ℝ) (d : CoupledSignal l) (t : ℝ) :
    coupledEval₁ (coupledShift τ d) t = coupledEval₁ d (t + τ) := rfl

/-- Constant disturbance signal `t ↦ ξ` in `CoupledSignal l`. -/
def coupledConstSig {l : ℝ} (ξ : CoupledState l) : CoupledSignal l where
  toBCF := BoundedContinuousFunction.const ℝ ξ
  locHolder := fun _ ↦ ⟨1, zero_lt_one, 0, le_rfl, 1, ⟨zero_lt_one, le_rfl⟩,
    fun _ _ _ _ ↦ by simp⟩

@[simp]
theorem coupledEval₁_coupledConstSig {l : ℝ} (ξ : CoupledState l) (t : ℝ) :
    coupledEval₁ (coupledConstSig ξ) t = ξ := rfl

/-- The continuous signal space `CoupledSignal l` satisfies `IsContinuousInputSpace`. -/
theorem coupledSignal_isContinuousInputSpace (l : ℝ) :
    IsContinuousInputSpace (coupledEval₁ (l := l)) coupledShift coupledConstSig := by
  refine ⟨fun _ _ _ ↦ rfl, fun d τ ↦ d.toBCF.norm_compContinuous_le _,
    fun d t ↦ d.toBCF.norm_coe_le_norm t, fun _ _ ↦ rfl, fun ξ ↦ ?_⟩
  rw [coupledSignal_norm_eq]
  refine le_antisymm (BoundedContinuousFunction.norm_const_le ξ) ?_
  change ‖(coupledConstSig ξ).toBCF 0‖ ≤ ‖(coupledConstSig ξ).toBCF‖
  exact (coupledConstSig ξ).toBCF.norm_coe_le_norm 0

/-- Discrete input signal space `𝒰₂ = l^∞(ℕ, U₂)` taking values in `CoupledState l`. -/
abbrev CoupledDiscreteSignal (l : ℝ) : Type := ℕ →ᵇ CoupledState l

/-- Pointwise evaluation `eval₂ d k = d(k)` on `CoupledDiscreteSignal l`. -/
def coupledEval₂ {l : ℝ} (d : CoupledDiscreteSignal l) (k : ℕ) : CoupledState l := d k

theorem coupledEval₂_apply {l : ℝ} (d : CoupledDiscreteSignal l) (k : ℕ) :
    coupledEval₂ d k = d k := rfl

/-- The discrete signal space `CoupledDiscreteSignal l` satisfies `IsDiscreteInputSpace`. -/
theorem coupledDiscreteSignal_isDiscreteInputSpace (l : ℝ) :
    IsDiscreteInputSpace (coupledEval₂ (l := l)) :=
  fun d k ↦ d.norm_coe_le_norm k

/-- Parameters defining the coupled parabolic--ODE impulsive system (`\eqref{Exampl}`) on
$(0, l)$ ($l > 0$). -/
structure CoupledParabolicSystem (l : ℝ) where
  hl : 0 < l
  /-- Diffusion coefficient $a \in \mathbb{R} \setminus \{0\}$ (`ISS-2.tex:987`). -/
  a : ℝ
  ha : a ≠ 0
  /-- Coupling coefficient $c \in \mathbb{R}$ (`ISS-2.tex:987`). -/
  c : ℝ
  /-- Spatially dependent coupling function $B \in H_0^1(0, l)$ (`ISS-2.tex:994`). -/
  B : DirichletH10Space l
  /-- ODE input coefficient $D \in L^2(0, l)$ (`ISS-2.tex:994`). -/
  D : Lp ℝ 2 (volume.restrict (Ioo 0 l))
  /-- Impulsive PDE state multiplier $\alpha \in C^2([0, l])$ (`ISS-2.tex:994`). -/
  α : ℝ → ℝ
  hα : ContDiffOn ℝ 2 α (Icc 0 l)
  /-- Impulsive ODE-to-PDE coupling $\beta \in H_0^1(0, l)$ (`ISS-2.tex:994`). -/
  β : DirichletH10Space l
  /-- Impulsive PDE-to-ODE kernel $\gamma \in L^2(0, l)$ (`ISS-2.tex:994`). -/
  γ : Lp ℝ 2 (volume.restrict (Ioo 0 l))
  /-- Impulsive ODE scalar multiplier $\delta \in \mathbb{R}$ (`ISS-2.tex:994`). -/
  δ : ℝ
  /-- Nonlinear dissipation function $\Phi \in C^1(\mathbb{R})$ (`ISS-2.tex:994`). -/
  Φ : ℝ → ℝ
  hΦ : ContDiff ℝ 1 Φ
  hΦ_lip : LocallyLipschitz (deriv Φ)
  hΦ_deriv_nonpos : ∀ s : ℝ, deriv Φ s ≤ 0
  hΦ_sign : ∀ s : ℝ, s * Φ s ≤ 0

theorem CoupledParabolicSystem.phi_zero {l : ℝ} (P : CoupledParabolicSystem l) :
    P.Φ 0 = 0 := by
  have hcont : Continuous P.Φ := P.hΦ.continuous
  have hle : P.Φ 0 ≤ 0 := by
    refine le_of_tendsto
      (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
    by_contra hlt; linarith [mul_pos hs (not_le.mp hlt), P.hΦ_sign s]
  have hge : 0 ≤ P.Φ 0 := by
    refine ge_of_tendsto
      (hcont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      (eventually_nhdsWithin_of_forall fun s (hs : s < 0) ↦ ?_)
    by_contra hlt; linarith [mul_pos_of_neg_of_neg hs (not_le.mp hlt), P.hΦ_sign s]
  exact le_antisymm hle hge

/-- Non-vacuity witness instantiating `CoupledParabolicSystem` on Subsection 5.1 of
`arXiv:2106.11224v1`: `l = π`, `a = 1`, `c = 0.5`, `D(z) = 0.05 z`, `B(z) = 0.05 z (π - z)`,
`α(z) = 1`, `β = 0`, `γ(z) = 0.05`, `δ = 0.25`, and `Φ(s) = -s³`. -/
def exampleCoupledSystem : CoupledParabolicSystem Real.pi where
  hl := Real.pi_pos
  a := 1
  ha := one_ne_zero
  c := 0.5
  B := (ofContDiffOnDirichletH10 Real.pi_pos
    ((contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id))).contDiffOn :
      ContDiffOn ℝ 1 (fun z : ℝ ↦ 0.05 * (z * (Real.pi - z))) (Icc 0 Real.pi))
    (by simp) (by simp)).choose
  D := MemLp.toLp (fun z : ℝ ↦ 0.05 * z) (by
    exact ContinuousOn.memLp_restrict_of_subset_isCompact
      (continuous_const.mul continuous_id).continuousOn
      isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
  α := fun _ ↦ 1
  hα := contDiffOn_const
  β := 0
  γ := MemLp.toLp (fun _ : ℝ ↦ (0.05 : ℝ)) (by
    exact ContinuousOn.memLp_restrict_of_subset_isCompact
      continuousOn_const isCompact_Icc measurableSet_Ioo Ioo_subset_Icc_self 2)
  δ := 0.25
  Φ := fun s ↦ -s ^ 3
  hΦ := (contDiff_id.pow 3).neg
  hΦ_lip := by
    have hderiv : deriv (fun s : ℝ ↦ -s ^ 3) = fun s ↦ -3 * s ^ 2 := by
      ext s
      have hd : HasDerivAt (fun r : ℝ ↦ -r ^ 3) (-3 * s ^ 2) s := by
        convert ((hasDerivAt_id' s).fun_pow 3).fun_neg using 1; ring
      exact hd.deriv
    rw [hderiv]
    exact ((contDiff_const.mul (contDiff_id.pow 2) :
      ContDiff ℝ 1 (fun s : ℝ ↦ (-3 : ℝ) * s ^ 2))).locallyLipschitz
  hΦ_deriv_nonpos := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ -r ^ 3) (-3 * s ^ 2) s := by
      convert ((hasDerivAt_id' s).fun_pow 3).fun_neg using 1; ring
    rw [hd.deriv]; nlinarith [sq_nonneg s]
  hΦ_sign := fun s ↦ by nlinarith [sq_nonneg (s ^ 2), show s * (-s ^ 3) = -(s ^ 2) ^ 2 by ring]

end SpacesAndParameters

/-! ### 2. $2\times 2$ Symmetric Rayleigh Bound, Young, and $L^2$ Helpers -/

section MatrixAndInnerHelpers

/-- Symmetric $2 \times 2$ matrix `[[p, q], [q, r]]`. -/
def symMat2 (p q r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![p, q; q, r]

/-- Largest eigenvalue `((p + r) + √((p - r)² + 4 q²)) / 2` of `symMat2 p q r`. -/
def symMat2MaxEig (p q r : ℝ) : ℝ := (p + r + Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)) / 2

theorem symMat2MaxEig_def (p q r : ℝ) :
    symMat2MaxEig p q r = (p + r + Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)) / 2 := rfl

/-- Exact Rayleigh-quotient upper bound for a $2\times 2$ symmetric matrix:
`p * v₁² + 2 * q * v₁ * v₂ + r * v₂² ≤ symMat2MaxEig p q r * (v₁² + v₂²)`. -/
theorem symMat2_quad_le_maxEig (p q r v₁ v₂ : ℝ) :
    p * v₁ ^ 2 + 2 * q * v₁ * v₂ + r * v₂ ^ 2 ≤ symMat2MaxEig p q r * (v₁ ^ 2 + v₂ ^ 2) := by
  set D := Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)
  set lam := symMat2MaxEig p q r
  have hD_sq : D ^ 2 = (p - r) ^ 2 + 4 * q ^ 2 := Real.sq_sqrt (by positivity)
  have hD_ge1 : p - r ≤ D := (le_abs_self (p - r)).trans <| by
    simpa only [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt
      (by linarith [sq_nonneg q] : (p - r) ^ 2 ≤ D ^ 2)).trans_eq
        (Real.sqrt_sq (Real.sqrt_nonneg _))
  have hD_ge2 : r - p ≤ D := (le_abs_self (r - p)).trans <| by
    simpa only [Real.sqrt_sq_eq_abs] using (Real.sqrt_le_sqrt
      (by nlinarith [sq_nonneg q] : (r - p) ^ 2 ≤ D ^ 2)).trans_eq
        (Real.sqrt_sq (Real.sqrt_nonneg _))
  have h1 : 0 ≤ lam - p := by dsimp [lam, symMat2MaxEig]; linarith
  have h2 : 0 ≤ lam - r := by dsimp [lam, symMat2MaxEig]; linarith
  have hprod : (lam - p) * (lam - r) = q ^ 2 := by dsimp [lam, symMat2MaxEig]; nlinarith [hD_sq]
  rcases h1.eq_or_lt with hp_eq | hp_pos
  · have hlp : lam = p := by linarith
    have hq0 : q = 0 := by nlinarith [hprod]
    subst hq0; rw [hlp]; nlinarith [sq_nonneg v₂, h2]
  · have hid : (lam - p) * ((lam - p) * v₁ ^ 2 - 2 * q * v₁ * v₂ + (lam - r) * v₂ ^ 2) =
        ((lam - p) * v₁ - q * v₂) ^ 2 := by
      calc (lam - p) * ((lam - p) * v₁ ^ 2 - 2 * q * v₁ * v₂ + (lam - r) * v₂ ^ 2)
          = (lam - p) ^ 2 * v₁ ^ 2 - 2 * (lam - p) * v₁ * (q * v₂) +
              ((lam - p) * (lam - r)) * v₂ ^ 2 := by ring
        _ = ((lam - p) * v₁ - q * v₂) ^ 2 := by rw [hprod]; ring
    have hnn : 0 ≤ (lam - p) * v₁ ^ 2 - 2 * q * v₁ * v₂ + (lam - r) * v₂ ^ 2 := by
      nlinarith [sq_nonneg ((lam - p) * v₁ - q * v₂)]
    linarith

/-- Quadratic form expansion of `(symMat2 p q r + ε • 1)` evaluated at `![v₁, v₂]`. -/
theorem symMat2_add_smul_quad_eq (p q r ε v₁ v₂ : ℝ) :
    (![v₁, v₂] : Fin 2 → ℝ) ⬝ᵥ
      ((symMat2 p q r + ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ ![v₁, v₂]) =
      (p + ε) * v₁ ^ 2 + 2 * q * v₁ * v₂ + (r + ε) * v₂ ^ 2 := by
  simp [symMat2, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring

theorem two_mul_le_eps {ε : ℝ} (hε : 0 < ε) (a b : ℝ) :
    2 * a * b ≤ ε * a ^ 2 + ε⁻¹ * b ^ 2 := by
  have hs1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hs2 : Real.sqrt ε⁻¹ ^ 2 = ε⁻¹ := Real.sq_sqrt (inv_pos.mpr hε).le
  have hs12 : Real.sqrt ε * Real.sqrt ε⁻¹ = 1 := by
    rw [← Real.sqrt_mul hε.le, mul_inv_cancel₀ hε.ne', Real.sqrt_one]
  have hid : (Real.sqrt ε * a - Real.sqrt ε⁻¹ * b) ^ 2 = ε * a ^ 2 - 2 * a * b + ε⁻¹ * b ^ 2 := by
    calc (Real.sqrt ε * a - Real.sqrt ε⁻¹ * b) ^ 2
        = Real.sqrt ε ^ 2 * a ^ 2 - 2 * (Real.sqrt ε * Real.sqrt ε⁻¹) * a * b +
            Real.sqrt ε⁻¹ ^ 2 * b ^ 2 := by ring
      _ = ε * a ^ 2 - 2 * a * b + ε⁻¹ * b ^ 2 := by rw [hs1, hs2, hs12]; ring
  linarith [sq_nonneg (Real.sqrt ε * a - Real.sqrt ε⁻¹ * b)]

theorem two_inner_le_eps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (u v : E) : 2 * ⟪u, v⟫_ℝ ≤ ε * ‖u‖ ^ 2 + ε⁻¹ * ‖v‖ ^ 2 := by
  have h1 : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := (le_abs_self _).trans (abs_real_inner_le_norm u v)
  linarith [two_mul_le_eps hε ‖u‖ ‖v‖]

theorem l2_integral_eq_inner {l : ℝ} (hl : 0 < l)
    (u v : Lp ℝ 2 (volume.restrict (Ioo 0 l))) :
    (∫ z in (0 : ℝ)..l, u z * v z) = ⟪u, v⟫_ℝ := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [RCLike.inner_apply, conj_trivial, mul_comm])

theorem compContDiffDirichletH10_zero {l : ℝ} (P : CoupledParabolicSystem l) :
    compContDiffDirichletH10 P.hl P.hΦ P.phi_zero 0 = 0 := by
  have hrep : dirichletH10RepL P.hl (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero 0) =
      dirichletH10RepL P.hl 0 := by
    ext z; rw [dirichletH10RepL_compContDiffDirichletH10, map_zero,
      ContinuousMap.zero_apply, P.phi_zero]
  rw [dirichletH10RepL_apply, dirichletH10RepL_apply] at hrep
  exact DirichletH10Space.ext (Subtype.ext
    (W1p.intervalRepresentativeL_injective (p := (2 : ENNReal)) P.hl hrep))

private lemma dirichletH10_norm_sq_le_of_ae_grad_le {l : ℝ} (hl : 0 < l)
    (y : DirichletH10Space l) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : Integrable (fun z ↦ g₁ z ^ 2) (volume.restrict (Ioo 0 l)))
    (hg₂ : Integrable (fun z ↦ g₂ z ^ 2) (volume.restrict (Ioo 0 l))) (a₁ a₂ : ℝ)
    (hae : ∀ᵐ z ∂volume.restrict (Ioo 0 l),
      |W1p.gradient (y.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) z| ≤
        a₁ * |g₁ z| + a₂ * |g₂ z|) :
    ‖y‖ ^ 2 ≤ 2 * a₁ ^ 2 * (∫ z in Ioo 0 l, g₁ z ^ 2) +
      2 * a₂ ^ 2 * (∫ z in Ioo 0 l, g₂ z ^ 2) := by
  let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩
  have hpoint : (fun z ↦ W1p.gradient (y.toW1p0 : W1p volume Ω 2) z ^ 2)
      ≤ᵐ[volume.restrict (Ioo 0 l)] fun z ↦ 2 * a₁ ^ 2 * g₁ z ^ 2 + 2 * a₂ ^ 2 * g₂ z ^ 2 := by
    filter_upwards [hae] with z hz
    have hsq1 : W1p.gradient (y.toW1p0 : W1p volume Ω 2) z ^ 2 ≤
        (a₁ * |g₁ z| + a₂ * |g₂ z|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    nlinarith [sq_nonneg (a₁ * |g₁ z| - a₂ * |g₂ z|), sq_abs (g₁ z), sq_abs (g₂ z)]
  have hi_y : Integrable (fun z ↦ W1p.gradient (y.toW1p0 : W1p volume Ω 2) z ^ 2)
      (volume.restrict (Ioo 0 l)) := by
    simpa only [Opens.coe_mk] using
      (Lp.memLp (W1p.gradient (y.toW1p0 : W1p volume Ω 2))).integrable_sq
  rw [norm_dirichletH10Space_sq_eq_integral hl.le y, intervalIntegral.integral_of_le hl.le,
    integral_Ioc_eq_integral_Ioo]
  calc ∫ z in Ioo 0 l, W1p.gradient (y.toW1p0 : W1p volume Ω 2) z ^ 2
      ≤ ∫ z in Ioo 0 l, (2 * a₁ ^ 2 * g₁ z ^ 2 + 2 * a₂ ^ 2 * g₂ z ^ 2) :=
        MeasureTheory.integral_mono_ae hi_y ((hg₁.const_mul _).add (hg₂.const_mul _)) hpoint
    _ = 2 * a₁ ^ 2 * (∫ z in Ioo 0 l, g₁ z ^ 2) + 2 * a₂ ^ 2 * (∫ z in Ioo 0 l, g₂ z ^ 2) := by
        rw [MeasureTheory.integral_add (hg₁.const_mul _) (hg₂.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]

end MatrixAndInnerHelpers

/-! ### 3. Coupled Forcing, Jump Operator, and Local Regularity -/

section ForcingAndJump

/-- First forcing component `f₁(t, x, y) = Φ(x) + B y + d₁₁(·, t)` in `H₀¹(0, l)`. -/
def coupledForcing₁ {l : ℝ} (P : CoupledParabolicSystem l) (d₁ : CoupledSignal l)
    (t : ℝ) (x : DirichletH10Space l) (y : ℝ) : DirichletH10Space l :=
  compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x + y • P.B + (coupledEval₁ d₁ t).ofLp.1

theorem coupledForcing₁_apply {l : ℝ} (P : CoupledParabolicSystem l) (d₁ : CoupledSignal l)
    (t : ℝ) (x : DirichletH10Space l) (y : ℝ) :
    coupledForcing₁ P d₁ t x y =
      compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x +
        y • P.B + (coupledEval₁ d₁ t).ofLp.1 := rfl

/-- Second forcing component `f₂(t, x, y) = ∫₀ˡ D(z) x(z) dz + d₁₂(t)` in `ℝ`. -/
def coupledForcing₂ {l : ℝ} (P : CoupledParabolicSystem l) (d₁ : CoupledSignal l)
    (t : ℝ) (x : DirichletH10Space l) (_y : ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z) + (coupledEval₁ d₁ t).ofLp.2

theorem coupledForcing₂_apply {l : ℝ} (P : CoupledParabolicSystem l) (d₁ : CoupledSignal l)
    (t : ℝ) (x : DirichletH10Space l) (y : ℝ) :
    coupledForcing₂ P d₁ t x y =
      (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z) + (coupledEval₁ d₁ t).ofLp.2 := rfl

/-- Impulsive jump map `g((x, y), μ)` mapping `H₀¹(0, l) × ℝ × U₂ → H₀¹(0, l) × ℝ`. -/
def coupledJump {l : ℝ} (P : CoupledParabolicSystem l) (z μ : CoupledState l) : CoupledState l :=
  WithLp.toLp 2
    (mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) z.ofLp.1 + z.ofLp.2 • P.β + μ.ofLp.1,
     (∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l z.ofLp.1 r) + P.δ * z.ofLp.2 + μ.ofLp.2)

theorem coupledJump_apply {l : ℝ} (P : CoupledParabolicSystem l) (z μ : CoupledState l) :
    coupledJump P z μ =
      WithLp.toLp 2
        (mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) z.ofLp.1 +
          z.ofLp.2 • P.β + μ.ofLp.1,
         (∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l z.ofLp.1 r) +
          P.δ * z.ofLp.2 + μ.ofLp.2) := rfl

/-- On any ball `‖x‖ ≤ R` in `H₀¹(0, l)`, the Nemytskii operator `x ↦ Φ ∘ x` is Lipschitz into
`H₀¹(0, l)`. -/
theorem compContDiffDirichletH10_lipschitzOn {l : ℝ} (P : CoupledParabolicSystem l) (R : ℝ) :
    ∃ L_Φ : ℝ, 0 ≤ L_Φ ∧ ∀ x₁ x₂ : DirichletH10Space l, ‖x₁‖ ≤ R → ‖x₂‖ ≤ R →
      ‖compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₁ -
        compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₂‖ ≤ L_Φ * ‖x₁ - x₂‖ := by
  set M_R := Real.sqrt l * R
  obtain ⟨K_Φ, hK_Φ⟩ := P.hΦ_lip.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc (a := -M_R) (b := M_R))
  obtain ⟨M_d, hM_d⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((P.hΦ.continuous_deriv le_rfl).continuousOn : ContinuousOn (deriv P.Φ) (Icc (-M_R) M_R))
  set M_d' := max M_d 0
  set L_Φ := Real.sqrt (2 * ((K_Φ : ℝ) * Real.sqrt l * R) ^ 2 + 2 * M_d' ^ 2)
  refine ⟨L_Φ, Real.sqrt_nonneg _, fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  let y₁ := compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₁
  let y₂ := compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₂
  let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩
  have hgrad_sub : ∀ u v : DirichletH10Space l,
      W1p.gradient ((u - v).toW1p0 : W1p volume Ω 2) =
        W1p.gradient (u.toW1p0 : W1p volume Ω 2) - W1p.gradient (v.toW1p0 : W1p volume Ω 2) :=
    fun u v ↦ by rw [toW1p0_sub, Submodule.coe_sub, ← W1p.gradientL_apply, map_sub,
      W1p.gradientL_apply, W1p.gradientL_apply]
  have hae : ∀ᵐ z ∂volume.restrict (Ioo 0 l),
      |W1p.gradient ((y₁ - y₂).toW1p0 : W1p volume Ω 2) z| ≤
        ((K_Φ : ℝ) * Real.sqrt l * ‖x₁ - x₂‖) *
          |W1p.gradient (x₁.toW1p0 : W1p volume Ω 2) z| +
        M_d' * |W1p.gradient ((x₁ - x₂).toW1p0 : W1p volume Ω 2) z| := by
    filter_upwards [hgrad_sub y₁ y₂ ▸ Lp.coeFn_sub
        (W1p.gradient (y₁.toW1p0 : W1p volume Ω 2)) (W1p.gradient (y₂.toW1p0 : W1p volume Ω 2)),
      hgrad_sub x₁ x₂ ▸ Lp.coeFn_sub
        (W1p.gradient (x₁.toW1p0 : W1p volume Ω 2)) (W1p.gradient (x₂.toW1p0 : W1p volume Ω 2)),
      gradient_compContDiffDirichletH10_ae P.hl P.hΦ P.phi_zero x₁,
      gradient_compContDiffDirichletH10_ae P.hl P.hΦ P.phi_zero x₂] with z hgy hgx h1 h2
    rw [hgy, Pi.sub_apply, h1, h2, hgx, Pi.sub_apply]
    set s₁ := dirichletH10RepL P.hl x₁ (projIcc 0 l P.hl.le z)
    set s₂ := dirichletH10RepL P.hl x₂ (projIcc 0 l P.hl.le z)
    have hs₁ : s₁ ∈ Icc (-M_R) M_R := abs_le.mp <|
      (abs_dirichletH10RepL_le P.hl x₁ _).trans (mul_le_mul_of_nonneg_left hx₁ (Real.sqrt_nonneg l))
    have hs₂ : s₂ ∈ Icc (-M_R) M_R := abs_le.mp <|
      (abs_dirichletH10RepL_le P.hl x₂ _).trans (mul_le_mul_of_nonneg_left hx₂ (Real.sqrt_nonneg l))
    have hs_diff : |s₁ - s₂| ≤ Real.sqrt l * ‖x₁ - x₂‖ := by
      have hsub : s₁ - s₂ = dirichletH10RepL P.hl (x₁ - x₂) (projIcc 0 l P.hl.le z) := by
        dsimp [s₁, s₂]; rw [map_sub, ContinuousMap.sub_apply]
      rw [hsub]; exact abs_dirichletH10RepL_le P.hl (x₁ - x₂) _
    have hΦ_lip : |deriv P.Φ s₁ - deriv P.Φ s₂| ≤ (K_Φ : ℝ) * Real.sqrt l * ‖x₁ - x₂‖ := by
      have hdist := hK_Φ.dist_le_mul s₁ hs₁ s₂ hs₂
      rw [Real.dist_eq, Real.dist_eq] at hdist
      exact hdist.trans ((mul_le_mul_of_nonneg_left hs_diff K_Φ.coe_nonneg).trans_eq (by ring))
    have hΦ_bd : |deriv P.Φ s₂| ≤ M_d' :=
      (Real.norm_eq_abs _).symm.trans_le ((hM_d s₂ hs₂).trans (le_max_left _ _))
    rw [show deriv P.Φ s₁ * W1p.gradient (x₁.toW1p0 : W1p volume Ω 2) z -
          deriv P.Φ s₂ * W1p.gradient (x₂.toW1p0 : W1p volume Ω 2) z =
        (deriv P.Φ s₁ - deriv P.Φ s₂) * W1p.gradient (x₁.toW1p0 : W1p volume Ω 2) z +
          deriv P.Φ s₂ * (W1p.gradient (x₁.toW1p0 : W1p volume Ω 2) z -
            W1p.gradient (x₂.toW1p0 : W1p volume Ω 2) z) by ring]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΦ_lip (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hΦ_bd (abs_nonneg _)))
  have hi_1 : Integrable (fun z ↦ W1p.gradient (x₁.toW1p0 : W1p volume Ω 2) z ^ 2)
      (volume.restrict (Ioo 0 l)) := by
    simpa only [Opens.coe_mk] using
      (Lp.memLp (W1p.gradient (x₁.toW1p0 : W1p volume Ω 2))).integrable_sq
  have hi_d : Integrable (fun z ↦ W1p.gradient ((x₁ - x₂).toW1p0 : W1p volume Ω 2) z ^ 2)
      (volume.restrict (Ioo 0 l)) := by
    simpa only [Opens.coe_mk] using
      (Lp.memLp (W1p.gradient ((x₁ - x₂).toW1p0 : W1p volume Ω 2))).integrable_sq
  have hbound := dirichletH10_norm_sq_le_of_ae_grad_le P.hl (y₁ - y₂) hi_1 hi_d _ _ hae
  have hnorm_sq : ∀ u : DirichletH10Space l,
      ∫ z in Ioo 0 l, W1p.gradient (u.toW1p0 : W1p volume Ω 2) z ^ 2 = ‖u‖ ^ 2 := fun u ↦ by
    rw [norm_dirichletH10Space_sq_eq_integral P.hl.le u,
      intervalIntegral.integral_of_le P.hl.le, integral_Ioc_eq_integral_Ioo]
  rw [hnorm_sq x₁, hnorm_sq (x₁ - x₂)] at hbound
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ (L_Φ * ‖x₁ - x₂‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : ‖x₁‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₁ 2
    have h1 : 2 * ((K_Φ : ℝ) * Real.sqrt l * ‖x₁ - x₂‖) ^ 2 * ‖x₁‖ ^ 2 ≤
        2 * ((K_Φ : ℝ) * Real.sqrt l * R) ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
      calc _ = 2 * ((K_Φ : ℝ) * Real.sqrt l) ^ 2 * ‖x₁‖ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by ring
        _ ≤ 2 * ((K_Φ : ℝ) * Real.sqrt l) ^ 2 * R ^ 2 * ‖x₁ - x₂‖ ^ 2 := by gcongr
        _ = _ := by ring
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Local Hölder-in-time and local Lipschitz-in-state forcing regularity (`\eqref{loclip}`). -/
theorem coupledForcing_isLocHolderLocLipOn {l : ℝ} (P : CoupledParabolicSystem l)
    (d₁ : CoupledSignal l) :
    IsLocHolderLocLipCoupledOn l Set.univ (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) := by
  rw [isLocHolderLocLipCoupledOn_iff]
  intro tStar _ xStar yStar
  obtain ⟨ρ₁, hρ₁, L_d, hL_d, ν, hν, hd_loc⟩ := d₁.locHolder tStar
  set ρ := min ρ₁ 1
  set R := ‖xStar‖ + 1
  obtain ⟨L_Φ, hL_Φ, hΦ_lip⟩ := compContDiffDirichletH10_lipschitzOn P R
  set L_x := L_Φ + (l / Real.pi) * ‖P.D‖
  set L_y := ‖P.B‖
  set L_t := 2 * L_d
  set L := max L_t (max L_x L_y)
  have hL_nonneg : 0 ≤ L := (norm_nonneg P.B).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨ρ, lt_min hρ₁ zero_lt_one, L, hL_nonneg, ν, hν,
    fun t₁ _ t₂ _ x₁ x₂ y₁ y₂ ht₁ hx₁ _ ht₂ hx₂ _ ↦ ?_⟩
  have hx₁_le : ‖x₁‖ ≤ R := by
    linarith [norm_sub_norm_le x₁ xStar, hx₁.trans_le (min_le_right ρ₁ 1)]
  have hx₂_le : ‖x₂‖ ≤ R := by
    linarith [norm_sub_norm_le x₂ xStar, hx₂.trans_le (min_le_right ρ₁ 1)]
  have hd_t : ‖coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂‖ ≤ L_d * |t₁ - t₂| ^ ν :=
    hd_loc t₁ t₂ (ht₁.trans_le (min_le_left _ _)) (ht₂.trans_le (min_le_left _ _))
  have hof1 : (coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂).ofLp.1 =
      (coupledEval₁ d₁ t₁).ofLp.1 - (coupledEval₁ d₁ t₂).ofLp.1 := rfl
  have hf₁_diff : coupledForcing₁ P d₁ t₁ x₁ y₁ - coupledForcing₁ P d₁ t₂ x₂ y₂ =
      (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₁ -
        compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₂) +
      (y₁ - y₂) • P.B + (coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂).ofLp.1 := by
    simp only [coupledForcing₁, hof1, sub_smul]; abel
  have hf₁_norm : ‖coupledForcing₁ P d₁ t₁ x₁ y₁ - coupledForcing₁ P d₁ t₂ x₂ y₂‖ ≤
      L_Φ * ‖x₁ - x₂‖ + ‖P.B‖ * |y₁ - y₂| + ‖coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂‖ := by
    rw [hf₁_diff]
    have htri : ‖(compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₁ -
          compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₂) +
        (y₁ - y₂) • P.B + (coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂).ofLp.1‖ ≤
        ‖compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₁ -
          compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x₂‖ +
        ‖(y₁ - y₂) • P.B‖ + ‖(coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂).ofLp.1‖ := by
      calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
        _ ≤ _ := by gcongr; exact norm_add_le _ _
    have hsm : ‖(y₁ - y₂) • P.B‖ = |y₁ - y₂| * ‖P.B‖ := by rw [norm_smul, Real.norm_eq_abs]
    have h1 := hΦ_lip x₁ x₂ hx₁_le hx₂_le
    have h3 := coupledState_norm_fst_le (coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂)
    linarith
  have hf₂_norm : |coupledForcing₂ P d₁ t₁ x₁ y₁ - coupledForcing₂ P d₁ t₂ x₂ y₂| ≤
      (l / Real.pi) * ‖P.D‖ * ‖x₁ - x₂‖ + ‖coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂‖ := by
    have hdiff : coupledForcing₂ P d₁ t₁ x₁ y₁ - coupledForcing₂ P d₁ t₂ x₂ y₂ =
        ⟪P.D, dirichletH10ToL2L l (x₁ - x₂)⟫_ℝ +
          (coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂).ofLp.2 := by
      simp only [coupledForcing₂, l2_integral_eq_inner P.hl, map_sub, inner_sub_right]
      change _ = _ + ((coupledEval₁ d₁ t₁).ofLp.2 - (coupledEval₁ d₁ t₂).ofLp.2); ring
    rw [hdiff]
    have h1 := (abs_real_inner_le_norm P.D (dirichletH10ToL2L l (x₁ - x₂))).trans
      (mul_le_mul_of_nonneg_left (norm_dirichletH10ToL2L_le P.hl _) (norm_nonneg _))
    linarith [abs_add_le ⟪P.D, dirichletH10ToL2L l (x₁ - x₂)⟫_ℝ
      (coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂).ofLp.2,
      coupledState_abs_snd_le (coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂)]
  have ht_bd : 2 * ‖coupledEval₁ d₁ t₁ - coupledEval₁ d₁ t₂‖ ≤ L_t * |t₁ - t₂| ^ ν := by
    dsimp [L_t]; linarith [mul_le_mul_of_nonneg_left hd_t zero_le_two]
  have hsum : ‖coupledForcing₁ P d₁ t₁ x₁ y₁ - coupledForcing₁ P d₁ t₂ x₂ y₂‖ +
      |coupledForcing₂ P d₁ t₁ x₁ y₁ - coupledForcing₂ P d₁ t₂ x₂ y₂| ≤
      L_t * |t₁ - t₂| ^ ν + L_x * ‖x₁ - x₂‖ + L_y * |y₁ - y₂| := by
    dsimp [L_x, L_y]; linarith
  calc _ ≤ L_t * |t₁ - t₂| ^ ν + L_x * ‖x₁ - x₂‖ + L_y * |y₁ - y₂| := hsum
    _ ≤ L * |t₁ - t₂| ^ ν + L * ‖x₁ - x₂‖ + L * |y₁ - y₂| := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))
    _ = L * (|t₁ - t₂| ^ ν + ‖x₁ - x₂‖ + |y₁ - y₂|) := by ring

/-- Boundedness of `(coupledForcing₁ P d₁, coupledForcing₂ P d₁)` on bounded sets of
`H₀¹(0, l) × ℝ` uniformly in `t ∈ ℝ`. -/
theorem coupledForcing_isBoundedOnBoundedOn {l : ℝ} (P : CoupledParabolicSystem l)
    (d₁ : CoupledSignal l) :
    IsBoundedOnBoundedCoupledOn l Set.univ (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) := by
  rw [isBoundedOnBoundedCoupledOn_iff]
  intro _ _ R hR
  obtain ⟨L_Φ, hL_Φ, hΦ_lip⟩ := compContDiffDirichletH10_lipschitzOn P R
  set M := (L_Φ + (l / Real.pi) * ‖P.D‖ + ‖P.B‖) * R + 2 * ‖d₁‖
  have hM : 0 ≤ M := by have : 0 ≤ l / Real.pi := div_nonneg P.hl.le Real.pi_pos.le; positivity
  refine ⟨M, hM, fun t _ x hx y hy ↦ ?_⟩
  have hcomp_norm : ‖compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x‖ ≤ L_Φ * R := by
    have hlip := hΦ_lip x 0 hx (by simpa using hR)
    rw [compContDiffDirichletH10_zero P, sub_zero, sub_zero] at hlip
    exact hlip.trans (mul_le_mul_of_nonneg_left hx hL_Φ)
  set c₁ := compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x
  set c₂ := y • P.B
  set c₃ := (coupledEval₁ d₁ t).ofLp.1
  have htri : ‖c₁ + c₂ + c₃‖ ≤ ‖c₁‖ + ‖c₂‖ + ‖c₃‖ := by
    calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact norm_add_le _ _
  have hc₂ : ‖c₂‖ ≤ R * ‖P.B‖ := by
    dsimp [c₂]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hy le_rfl (norm_nonneg _) hR
  have hc₃ : ‖c₃‖ ≤ ‖d₁‖ := by
    rw [coupledSignal_norm_eq]
    exact (coupledState_norm_fst_le _).trans (d₁.toBCF.norm_coe_le_norm t)
  have hf₁ : ‖coupledForcing₁ P d₁ t x y‖ ≤ L_Φ * R + ‖P.B‖ * R + ‖d₁‖ := by
    change ‖c₁ + c₂ + c₃‖ ≤ _; linarith
  have hf₂ : |coupledForcing₂ P d₁ t x y| ≤ (l / Real.pi) * ‖P.D‖ * R + ‖d₁‖ := by
    rw [coupledForcing₂_apply, l2_integral_eq_inner P.hl]
    have h1 := (abs_real_inner_le_norm P.D (dirichletH10ToL2L l x)).trans
      (mul_le_mul_of_nonneg_left ((norm_dirichletH10ToL2L_le P.hl x).trans
        (mul_le_mul_of_nonneg_left hx (div_nonneg P.hl.le Real.pi_pos.le))) (norm_nonneg _))
    have h2 : |(coupledEval₁ d₁ t).ofLp.2| ≤ ‖d₁‖ := by
      rw [coupledSignal_norm_eq]
      exact (coupledState_abs_snd_le (coupledEval₁ d₁ t)).trans (d₁.toBCF.norm_coe_le_norm t)
    linarith [abs_add_le ⟪P.D, dirichletH10ToL2L l x⟫_ℝ (coupledEval₁ d₁ t).ofLp.2]
  dsimp [M]; linarith

end ForcingAndJump

/-! ### 4. $H_0^1 \times \mathbb{R}$ Energy Inequality, Global Flow, and Assumption 1 -/

section WellPosednessAndGrowth

/-- Symmetric $2\times 2$ matrix $A_0$ (`ISS-2.tex:1140`) governing the $H_0^1 \times \mathbb{R}$
Lyapunov estimate. -/
def matA0 {l : ℝ} (P : CoupledParabolicSystem l) : Matrix (Fin 2) (Fin 2) ℝ :=
  symMat2 (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2)

theorem matA0_def {l : ℝ} (P : CoupledParabolicSystem l) :
    matA0 P = symMat2 (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2) := rfl

/-- Largest eigenvalue $\lambda_{\max}(A_0)$ of `matA0 P`. -/
def matA0MaxEig {l : ℝ} (P : CoupledParabolicSystem l) : ℝ :=
  symMat2MaxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2)

theorem wkp_inner_eq_integral {l : ℝ} (hl : 0 < l)
    (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2) (g : Lp ℝ 2 (volume.restrict (Ioo 0 l))) :
    ⟪W1p.gradient (Wkp.derivW1pL 0 l 2 w), g⟫_ℝ =
      ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) * g z := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [Wkp.gradient_derivW1pL_ae w] with z hz
  rw [RCLike.inner_apply, conj_trivial, hz, mul_comm]

theorem wkp_nonlinear_pairing_nonneg {l : ℝ} (P : CoupledParabolicSystem l)
    (x : DirichletH10Space l) (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2)
    (hxw : (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w) :
    0 ≤ ⟪W1p.gradient (Wkp.derivW1pL 0 l 2 w),
      dirichletH10ToL2L l (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x)⟫_ℝ := by
  let y := compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x
  have h1 : ⟪W1p.gradient (Wkp.derivW1pL 0 l 2 w), dirichletH10ToL2L l y⟫_ℝ =
      ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) *
        P.Φ (W1p.intervalRepresentativeL P.hl (Wkp.lowerOrder 1 w) (projIcc 0 l P.hl.le z)) := by
    rw [wkp_inner_eq_integral P.hl w (dirichletH10ToL2L l y),
      intervalIntegral.integral_of_le P.hl.le, intervalIntegral.integral_of_le P.hl.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [dirichletH10ToL2L_ae_eq_dirichletH10RepL P.hl y] with z hz
    rw [hz]; change Wkp.iteratedGradient 1 w z 1 *
      dirichletH10RepL P.hl (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x) _ = _
    rw [dirichletH10RepL_compContDiffDirichletH10, dirichletH10RepL_apply, hxw]
  have hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 := by
    rw [← hxw]; exact x.toW1p0.2
  rw [h1, wkp_dirichlet_ibp_nonlinear P.hl w hw0 P.hΦ P.phi_zero, ← intervalIntegral.integral_neg]
  exact intervalIntegral.integral_nonneg P.hl.le fun _ _ ↦
    neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (P.hΦ_deriv_nonpos _) (sq_nonneg _))

theorem dirichletH10_friedrichs_second_deriv {l : ℝ} (hl : 0 < l)
    (x : DirichletH10Space l) (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2)
    (hxw : (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w) :
    (Real.pi / l) ^ 2 * ‖x‖ ^ 2 ≤ ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w)‖ ^ 2 := by
  have hw0 : Wkp.lowerOrder 1 w ∈ w1p0Submodule volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 := by
    rw [← hxw]; exact x.toW1p0.2
  have hf := wkp_dirichlet_second_deriv_friedrichs hl w hw0
  have hlhs : ∫ z in (0 : ℝ)..l, W1p.gradient (Wkp.lowerOrder 1 w) z ^ 2 = ‖x‖ ^ 2 := by
    rw [← hxw, norm_dirichletH10Space_sq_eq_integral hl.le x]
  have hrhs : ∫ z in (0 : ℝ)..l, (Wkp.iteratedGradient 1 w z 1) ^ 2 =
      ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w)‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (Wkp.derivW1pL 0 l 2 w)]
    refine MeasureTheory.integral_congr_ae ((Wkp.gradient_derivW1pL_ae w).mono fun z hz ↦ ?_)
    simp only [Opens.coe_mk, Real.norm_eq_abs, sq_abs]
    exact congrArg (· ^ 2) hz.symm
  rw [hlhs, hrhs] at hf
  have hm := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ (Real.pi / l) ^ 2)
  have hcancel : (Real.pi / l) ^ 2 * ((l / Real.pi) ^ 2 *
      ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w)‖ ^ 2) =
      ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w)‖ ^ 2 := by field_simp [hl.ne', Real.pi_ne_zero]
  linarith

/-- Derivative and quadratic energy estimate `\eqref{metka}` for $V(x, y) = \|x\|_{H_0^1}^2 + y^2$
along any classical solution of `\eqref{ExamplCD}` at interior times $t \in (t_0, T)$. -/
theorem hasDerivAt_V_coupled {l a c t₀ : ℝ} {T : WithTop ℝ}
    (P : CoupledParabolicSystem l) (ha_eq : a = P.a) (hc_eq : c = P.c)
    (d₁ : CoupledSignal l) {x₀ : DirichletH10Space l} {y₀ : ℝ}
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l a c t₀ T
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ < t) (htT : (t : WithTop ℝ) < T) :
    ∃ v' : ℝ, HasDerivAt (fun s ↦ ‖x s‖ ^ 2 + y s ^ 2) v' t ∧
      (∀ ε > (0 : ℝ),
        v' ≤ (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 + ε) * ‖x t‖ ^ 2 +
          2 * (‖P.B‖ + (l / Real.pi) * ‖P.D‖) * ‖x t‖ * |y t| +
          (2 * P.c ^ 2 + ε) * y t ^ 2 + ε⁻¹ * ‖coupledEval₁ d₁ t‖ ^ 2) ∧
      (∀ ε > (0 : ℝ),
        v' ≤ (matA0MaxEig P + ε) * (‖x t‖ ^ 2 + y t ^ 2) +
          ε⁻¹ * ‖coupledEval₁ d₁ t‖ ^ 2) := by
  subst ha_eq hc_eq
  obtain ⟨w, hxw, hpde, hode⟩ := hsol.evolution_at ht₀ htT
  set wdd := W1p.gradient (Wkp.derivW1pL 0 l 2 w)
  have hx_deriv : HasDerivAt (fun s ↦ ‖x s‖ ^ 2)
      (-2 * ⟪wdd, dirichletH10ToL2L l (deriv x t)⟫_ℝ) t := by
    simpa only [← wkp_inner_eq_integral P.hl w] using
      hasDerivAt_norm_sq_dirichletH10_of_wkp P.hl (hsol.hasDerivAt_x ht₀ htT) hxw
  have hy_deriv : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * deriv y t) t := by
    convert ((hsol.hasDerivAt_y ht₀ htT).fun_pow 2) using 1; ring
  set v' : ℝ := -2 * ⟪wdd, dirichletH10ToL2L l (deriv x t)⟫_ℝ + 2 * y t * deriv y t
  have hstep : ∀ ε > (0 : ℝ),
      v' ≤ (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 + ε) * ‖x t‖ ^ 2 +
        2 * (‖P.B‖ + (l / Real.pi) * ‖P.D‖) * ‖x t‖ * |y t| +
        (2 * P.c ^ 2 + ε) * y t ^ 2 + ε⁻¹ * ‖coupledEval₁ d₁ t‖ ^ 2 := by
    intro ε hε
    set d1x := (coupledEval₁ d₁ t).ofLp.1
    set d1y := (coupledEval₁ d₁ t).ofLp.2
    have hwdd_expand : ⟪wdd, dirichletH10ToL2L l (deriv x t)⟫_ℝ = P.a ^ 2 * ‖wdd‖ ^ 2 +
        ⟪wdd, dirichletH10ToL2L l (compContDiffDirichletH10 P.hl P.hΦ P.phi_zero (x t))⟫_ℝ +
        y t * ⟪wdd, dirichletH10ToL2L l P.B⟫_ℝ + ⟪wdd, dirichletH10ToL2L l d1x⟫_ℝ := by
      rw [hpde, coupledForcing₁_apply, map_add, map_add, map_smul]
      simp only [inner_add_right, inner_smul_right]
      rw [real_inner_self_eq_norm_sq]; dsimp [d1x]; ring
    have hdiff_bd : -2 * P.a ^ 2 * ‖wdd‖ ^ 2 ≤
        (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) * ‖x t‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left
        (dirichletH10_friedrichs_second_deriv P.hl (x t) w hxw) (by positivity : 0 ≤ 2 * P.a ^ 2)
      have heq : 2 * P.a ^ 2 * ((Real.pi / l) ^ 2 * ‖x t‖ ^ 2) =
          -((-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) * ‖x t‖ ^ 2) := by field_simp [P.hl.ne']
      rw [heq] at h1; linarith
    have hphi_nn := wkp_nonlinear_pairing_nonneg P (x t) w hxw
    have hB_eq : -⟪wdd, dirichletH10ToL2L l P.B⟫_ℝ = ⟪x t, P.B⟫_ℝ := by
      rw [wkp_dirichlet_ibp_dirichletH10Space P.hl hxw P.B, wkp_inner_eq_integral P.hl w]
    have hd1_eq : -⟪wdd, dirichletH10ToL2L l d1x⟫_ℝ = ⟪x t, d1x⟫_ℝ := by
      rw [wkp_dirichlet_ibp_dirichletH10Space P.hl hxw d1x, wkp_inner_eq_integral P.hl w]
    have hB_bd : -2 * (y t * ⟪wdd, dirichletH10ToL2L l P.B⟫_ℝ) ≤ 2 * ‖P.B‖ * ‖x t‖ * |y t| := by
      rw [show -2 * (y t * ⟪wdd, dirichletH10ToL2L l P.B⟫_ℝ) =
          2 * y t * (-⟪wdd, dirichletH10ToL2L l P.B⟫_ℝ) by ring, hB_eq]
      have h1 := le_abs_self (y t * ⟪x t, P.B⟫_ℝ); rw [abs_mul] at h1
      linarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (x t) P.B)
        (by positivity : 0 ≤ 2 * |y t|)]
    have hd1_bd : -2 * ⟪wdd, dirichletH10ToL2L l d1x⟫_ℝ ≤ ε * ‖x t‖ ^ 2 + ε⁻¹ * ‖d1x‖ ^ 2 := by
      rw [show -2 * ⟪wdd, dirichletH10ToL2L l d1x⟫_ℝ =
          2 * (-⟪wdd, dirichletH10ToL2L l d1x⟫_ℝ) by ring, hd1_eq]
      exact two_inner_le_eps hε _ _
    have hode_exp : 2 * y t * deriv y t =
        2 * P.c ^ 2 * y t ^ 2 + 2 * y t * ⟪P.D, dirichletH10ToL2L l (x t)⟫_ℝ + 2 * y t * d1y := by
      rw [hode, coupledForcing₂_apply, l2_integral_eq_inner P.hl]; ring
    have hD_bd : 2 * y t * ⟪P.D, dirichletH10ToL2L l (x t)⟫_ℝ ≤
        2 * ((l / Real.pi) * ‖P.D‖) * ‖x t‖ * |y t| := by
      have h1 := le_abs_self (y t * ⟪P.D, dirichletH10ToL2L l (x t)⟫_ℝ); rw [abs_mul] at h1
      linarith [mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm P.D _).trans
        (mul_le_mul_of_nonneg_left (norm_dirichletH10ToL2L_le P.hl (x t)) (norm_nonneg _)))
        (by positivity : 0 ≤ 2 * |y t|)]
    have hd2_bd : 2 * y t * d1y ≤ ε * y t ^ 2 + ε⁻¹ * d1y ^ 2 := by
      linarith [two_mul_le_eps hε (y t) d1y]
    have hinput_sq : ‖d1x‖ ^ 2 + d1y ^ 2 = ‖coupledEval₁ d₁ t‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [d1x, d1y, Real.norm_eq_abs, sq_abs]
    have h_inv_le : ε⁻¹ * ‖d1x‖ ^ 2 + ε⁻¹ * d1y ^ 2 = ε⁻¹ * ‖coupledEval₁ d₁ t‖ ^ 2 := by
      rw [← mul_add, hinput_sq]
    dsimp [v']; rw [hwdd_expand, hode_exp]; linarith
  refine ⟨v', hx_deriv.add hy_deriv, hstep, fun ε hε ↦ ?_⟩
  have hq := symMat2_quad_le_maxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
    (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2) ‖x t‖ |y t|
  dsimp [matA0MaxEig]; rw [sq_abs] at hq
  linarith [hstep ε hε]

theorem gronwall_of_continuousOn_Ico_hasDerivAt {w w' : ℝ → ℝ} {a b K C : ℝ}
    (hab : a ≤ b) (hK : 0 < K) (hcont : ContinuousOn w (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t ∧ w' t ≤ K * w t + C) :
    w b ≤ w a * Real.exp (K * (b - a)) + (C / K) * (Real.exp (K * (b - a)) - 1) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · have hbound : ∀ s ∈ Ioo a b,
        w b ≤ w s * Real.exp (K * (b - s)) + (C / K) * (Real.exp (K * (b - s)) - 1) := fun s hs ↦ by
      have hgr := le_gronwallBound_of_liminf_deriv_right_le (f := w) (f' := w')
        (δ := w s) (K := K) (ε := C) (a := s) (b := b) (hcont.mono (Icc_subset_Icc_left hs.1.le))
        (fun t ht _ hr ↦
          (hderiv t ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩).1.hasDerivWithinAt.liminf_right_slope_le hr)
        le_rfl (fun t ht ↦ (hderiv t ⟨lt_of_lt_of_le hs.1 ht.1, ht.2⟩).2) b ⟨hs.2.le, le_rfl⟩
      simpa only [gronwallBound, hK.ne', ↓reduceIte] using hgr
    have hw_lim : Tendsto w (𝓝[>] a) (𝓝 (w a)) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hlt]
      exact ((hcont a (left_mem_Icc.mpr hlt.le)).mono Ioo_subset_Icc_self).tendsto
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (K * (b - s))) (𝓝[>] a)
        (𝓝 (Real.exp (K * (b - a)))) :=
      (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    exact ge_of_tendsto
      ((hw_lim.mul hexp).add (tendsto_const_nhds.mul (hexp.sub tendsto_const_nhds)))
      (by filter_upwards [Ioo_mem_nhdsGT hlt] with s hs; exact hbound s hs)

private lemma coupledForcing_gronwall_bound {l t₀ : ℝ} {T : WithTop ℝ}
    (P : CoupledParabolicSystem l) (d₁ : CoupledSignal l)
    {x₀ : DirichletH10Space l} {y₀ : ℝ} {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l P.a P.c t₀ T
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ ≤ t) (htT : (t : WithTop ℝ) < T) :
    let K := max (matA0MaxEig P + 1) 1
    ‖x t‖ ^ 2 + y t ^ 2 ≤
      (‖x₀‖ ^ 2 + y₀ ^ 2) * Real.exp (K * (t - t₀)) +
        (‖d₁‖ ^ 2 / K) * (Real.exp (K * (t - t₀)) - 1) := by
  dsimp only
  set K := max (matA0MaxEig P + 1) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let w : ℝ → ℝ := fun s ↦ ‖x s‖ ^ 2 + y s ^ 2
  have hcont_w : ContinuousOn w (Icc t₀ t) := by
    have hsub : Icc t₀ t ⊆ {s : ℝ | t₀ ≤ s ∧ (s : WithTop ℝ) < T} := fun s hs ↦
      ⟨hs.1, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hs.2) htT⟩
    exact ((hsol.continuousOn_x.mono hsub).norm.pow 2).add ((hsol.continuousOn_y.mono hsub).pow 2)
  have hex : ∀ s : ℝ, ∃ d : ℝ,
      s ∈ Ioo t₀ t → HasDerivAt w d s ∧ d ≤ K * w s + ‖d₁‖ ^ 2 := fun s ↦ by
    by_cases hs : s ∈ Ioo t₀ t
    · obtain ⟨v', hv', _, hv_bd⟩ := hasDerivAt_V_coupled P rfl rfl d₁ hsol hs.1
        (lt_trans (WithTop.coe_lt_coe.mpr hs.2) htT)
      refine ⟨v', fun _ ↦ ⟨hv', ?_⟩⟩
      have h1 := hv_bd 1 zero_lt_one
      have hK_le : (matA0MaxEig P + 1) * w s ≤ K * w s :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by dsimp [w]; positivity)
      have hd_le : (1 : ℝ)⁻¹ * ‖coupledEval₁ d₁ s‖ ^ 2 ≤ ‖d₁‖ ^ 2 := by
        rw [inv_one, one_mul, coupledSignal_norm_eq]
        exact pow_le_pow_left₀ (norm_nonneg _) (d₁.toBCF.norm_coe_le_norm s) 2
      dsimp [w]; linarith
    · exact ⟨0, fun h ↦ (hs h).elim⟩
  choose w' hw' using hex
  simpa only [w, hsol.init_x, hsol.init_y] using
    gronwall_of_continuousOn_Ico_hasDerivAt ht₀ hK hcont_w hw'

/-- A priori $H_0^1 \times \mathbb{R}$ uniform bound on every finite-interval classical solution of
`\eqref{ExamplCD}`, supplying the growth hypothesis for global well-posedness. -/
theorem coupledForcing_apriori_bound {l : ℝ} (P : CoupledParabolicSystem l)
    (d₁ : CoupledSignal l) (t₀ : ℝ) (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    ∀ T : ℝ, t₀ < T → ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l P.a P.c t₀ (T : WithTop ℝ)
        (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ t : ℝ, t₀ ≤ t → t < T → ‖x t‖ ≤ R ∧ |y t| ≤ R := by
  intro T hT x y hsol
  set K := max (matA0MaxEig P + 1) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set B_sq := (‖x₀‖ ^ 2 + y₀ ^ 2) * Real.exp (K * (T - t₀)) +
    (‖d₁‖ ^ 2 / K) * (Real.exp (K * (T - t₀)) - 1)
  have hB_sq : 0 ≤ B_sq := by
    have hexp : 1 ≤ Real.exp (K * (T - t₀)) := Real.one_le_exp (by nlinarith)
    dsimp [B_sq]; positivity
  refine ⟨Real.sqrt B_sq, Real.sqrt_nonneg _, fun t ht₀ htT ↦ ?_⟩
  have hgr := coupledForcing_gronwall_bound P d₁ hsol ht₀ (WithTop.coe_lt_coe.mpr htT)
  have hexp_mono : Real.exp (K * (t - t₀)) ≤ Real.exp (K * (T - t₀)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hle_B : ‖x t‖ ^ 2 + y t ^ 2 ≤ B_sq := by refine hgr.trans ?_; dsimp [B_sq]; gcongr
  exact ⟨le_of_sq_le_sq (by rw [Real.sq_sqrt hB_sq]; linarith [sq_nonneg (y t)])
      (Real.sqrt_nonneg _),
    le_of_sq_le_sq (by rw [Real.sq_sqrt hB_sq, sq_abs]; linarith [sq_nonneg ‖x t‖])
      (Real.sqrt_nonneg _)⟩

/-- Linear growth of forcing along finite-interval classical solutions (used in `coupledFlow`). -/
theorem coupledForcing_linear_growth {l : ℝ} (P : CoupledParabolicSystem l)
    (d₁ : CoupledSignal l) (t₀ : ℝ) (x₀ : DirichletH10Space l) (y₀ : ℝ) :
    ∀ T : ℝ, t₀ < T → ∀ (x : ℝ → DirichletH10Space l) (y : ℝ → ℝ),
      IsClassicalCoupledParabolicODESol l P.a P.c t₀ (T : WithTop ℝ)
        (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t₀ ≤ t → t < T →
        ‖coupledForcing₁ P d₁ t (x t) (y t)‖ + |coupledForcing₂ P d₁ t (x t) (y t)| ≤
          C * (1 + ‖x t‖ + |y t|) := by
  intro T hT x y hsol
  obtain ⟨R, hR, hbd⟩ := coupledForcing_apriori_bound P d₁ t₀ x₀ y₀ T hT x y hsol
  obtain ⟨M, hM, hMbd⟩ :=
    (isBoundedOnBoundedCoupledOn_iff _ _ _ _).mp (coupledForcing_isBoundedOnBoundedOn P d₁)
      t₀ T R hR
  refine ⟨M, hM, fun t ht₀ htT ↦ ?_⟩
  exact (hMbd t ⟨trivial, ht₀, htT.le⟩ (x t) (hbd t ht₀ htT).1 (y t) (hbd t ht₀ htT).2).trans
    (le_mul_of_one_le_right hM (by linarith [norm_nonneg (x t), abs_nonneg (y t)]))

/-- Global forward-complete continuous evolution cocycle `φc(t, t₀, x₀, d₁)` on `CoupledState l`
for `\eqref{ExamplCD}`. -/
def coupledFlow {l : ℝ} (P : CoupledParabolicSystem l) (t t₀ : ℝ) (x : CoupledState l)
    (d₁ : CoupledSignal l) : CoupledState l :=
  WithLp.toLp 2
    (coupledParabolicODEFlow P.hl P.ha (coupledForcing_isLocHolderLocLipOn P d₁)
      (coupledForcing_isBoundedOnBoundedOn P d₁) (coupledForcing_linear_growth P d₁)
      t t₀ x.ofLp.1 x.ofLp.2)

theorem coupledFlow_isSol {l : ℝ} (P : CoupledParabolicSystem l) (t₀ : ℝ)
    (x : CoupledState l) (d₁ : CoupledSignal l) :
    IsClassicalCoupledParabolicODESol l P.a P.c t₀ ⊤
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x.ofLp.1 x.ofLp.2
      (fun t ↦ (coupledFlow P t t₀ x d₁).ofLp.1)
      (fun t ↦ (coupledFlow P t t₀ x d₁).ofLp.2) :=
  coupledParabolicODEFlow_isSol P.hl P.ha (coupledForcing_isLocHolderLocLipOn P d₁)
    (coupledForcing_isBoundedOnBoundedOn P d₁) (coupledForcing_linear_growth P d₁)
    t₀ x.ofLp.1 x.ofLp.2

theorem coupledFlow_eq_of_isSol {l : ℝ} (P : CoupledParabolicSystem l)
    {t₀ : ℝ} {T : WithTop ℝ} {x₀ : DirichletH10Space l} {y₀ : ℝ}
    {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ} (d₁ : CoupledSignal l)
    (hsol : IsClassicalCoupledParabolicODESol l P.a P.c t₀ T
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ ≤ t) (htT : (t : WithTop ℝ) < T) :
    WithLp.toLp 2 (x t, y t) = coupledFlow P t t₀ (WithLp.toLp 2 (x₀, y₀)) d₁ :=
  congrArg (WithLp.toLp 2) <|
    coupledParabolicODEFlow_eq_of_isSol P.hl P.ha (coupledForcing_isLocHolderLocLipOn P d₁)
      (coupledForcing_isBoundedOnBoundedOn P d₁) (coupledForcing_linear_growth P d₁)
      hsol ht₀ htT

theorem coupledFlow_continuousOn_Ici {l : ℝ} (P : CoupledParabolicSystem l)
    (t₀ : ℝ) (x : CoupledState l) (d₁ : CoupledSignal l) :
    ContinuousOn (fun t ↦ coupledFlow P t t₀ x d₁) (Ici t₀) := by
  have hsol := coupledFlow_isSol P t₀ x d₁
  exact (WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
    ((hsol.continuousOn_x.mono fun _ ht ↦ ⟨ht, WithTop.coe_lt_top _⟩).prodMk
      (hsol.continuousOn_y.mono fun _ ht ↦ ⟨ht, WithTop.coe_lt_top _⟩))

/-- The continuous subsystem `Σ_c = (CoupledState l, CoupledSignal l, coupledFlow P)` satisfies
all axioms of `IsContinuousDynSysWithInputs`. -/
theorem coupledFlow_isContinuousDynSysWithInputs {l : ℝ} (P : CoupledParabolicSystem l) :
    IsContinuousDynSysWithInputs (coupledEval₁ (l := l)) coupledShift (coupledFlow P)
      (fun _ _ _ ↦ ⊤) := by
  refine ⟨fun _ _ _ ↦ WithTop.coe_lt_top 0, ?_, ?_, ?_, ?_, fun _ _ _ _ ↦ rfl, ?_⟩
  · intro t₀ x d₁; exact (coupledFlow_continuousOn_Ici P t₀ x d₁).mono fun _ h ↦ h.1
  · intro t x d₁
    exact congrArg (WithLp.toLp 2) (coupledParabolicODEFlow_init P.hl P.ha
      (coupledForcing_isLocHolderLocLipOn P d₁) (coupledForcing_isBoundedOnBoundedOn P d₁)
      (coupledForcing_linear_growth P d₁) t x.ofLp.1 x.ofLp.2)
  · intro t₀ t x d₁ d₁' ht _ heq
    rcases ht.eq_or_lt with rfl | ht_lt
    · exact (congrArg (WithLp.toLp 2) (coupledParabolicODEFlow_init P.hl P.ha
        (coupledForcing_isLocHolderLocLipOn P d₁) (coupledForcing_isBoundedOnBoundedOn P d₁)
        (coupledForcing_linear_growth P d₁) t₀ x.ofLp.1 x.ofLp.2)).trans
        (congrArg (WithLp.toLp 2) (coupledParabolicODEFlow_init P.hl P.ha
          (coupledForcing_isLocHolderLocLipOn P d₁') (coupledForcing_isBoundedOnBoundedOn P d₁')
          (coupledForcing_linear_growth P d₁') t₀ x.ofLp.1 x.ofLp.2)).symm
    · have hsol₁ := (coupledFlow_isSol P t₀ x d₁).mono (WithTop.coe_lt_coe.mpr ht_lt) le_top
      have hsol₂_raw := (coupledFlow_isSol P t₀ x d₁').mono (WithTop.coe_lt_coe.mpr ht_lt) le_top
      have hsol₂ : IsClassicalCoupledParabolicODESol l P.a P.c t₀ (t : WithTop ℝ)
          (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x.ofLp.1 x.ofLp.2
          (fun s ↦ (coupledFlow P s t₀ x d₁').ofLp.1)
          (fun s ↦ (coupledFlow P s t₀ x d₁').ofLp.2) :=
        hsol₂_raw.congr (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
          (fun s hs₀ hsT u r ↦ by
            simp only [coupledForcing₁, heq s ⟨hs₀.le, (WithTop.coe_lt_coe.mp hsT).le⟩])
          (fun s hs₀ hsT u r ↦ by
            simp only [coupledForcing₂, heq s ⟨hs₀.le, (WithTop.coe_lt_coe.mp hsT).le⟩])
      have heq_oo : ∀ s ∈ Ioo t₀ t,
          coupledFlow P s t₀ x d₁ = coupledFlow P s t₀ x d₁' := fun s hs ↦ by
        have hu := henry_local_uniqueness_coupledParabolicODE P.hl P.ha
          ((coupledForcing_isLocHolderLocLipOn P d₁).mono (Set.subset_univ _))
          hsol₁ hsol₂ hs.1.le (WithTop.coe_lt_coe.mpr hs.2) (WithTop.coe_lt_coe.mpr hs.2)
        exact congrArg (WithLp.toLp 2) (Prod.ext hu.1 hu.2)
      have hc₁ := (coupledFlow_continuousOn_Ici P t₀ x d₁ t ht_lt.le).mono
        (fun _ (hs : _ ∈ Ioo t₀ t) ↦ hs.1.le)
      have hc₂ := (coupledFlow_continuousOn_Ici P t₀ x d₁' t ht_lt.le).mono
        (fun _ (hs : _ ∈ Ioo t₀ t) ↦ hs.1.le)
      have hne : (𝓝[Ioo t₀ t] t).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT ht_lt]; infer_instance
      exact tendsto_nhds_unique hc₁.tendsto
        (hc₂.tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ (heq_oo s hs).symm))
  · intro t₀ τ t x d₁ h1 h2 _ _
    exact congrArg (WithLp.toLp 2) (coupledParabolicODEFlow_cocycle P.hl P.ha
      (coupledForcing_isLocHolderLocLipOn P d₁) (coupledForcing_isBoundedOnBoundedOn P d₁)
      (coupledForcing_linear_growth P d₁) h1 h2 x.ofLp.1 x.ofLp.2).symm
  · intro t₀ τ t x d₁ ht _
    have hshifted := (isClassicalCoupledParabolicODESol_shift_iff l P.a P.c (t₀ + τ) τ ⊤
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x.ofLp.1 x.ofLp.2
      (fun s ↦ (coupledFlow P s (t₀ + τ) x d₁).ofLp.1)
      (fun s ↦ (coupledFlow P s (t₀ + τ) x d₁).ofLp.2)).mpr (coupledFlow_isSol P (t₀ + τ) x d₁)
    rw [add_sub_cancel_right, WithTop.map_top] at hshifted
    have horig := hshifted.congr (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
      (fun _ _ _ _ _ ↦ rfl)
    exact congrArg (WithLp.toLp 2) (coupledParabolicODEFlow_eq_of_isSol P.hl P.ha
      (coupledForcing_isLocHolderLocLipOn P (coupledShift τ d₁))
      (coupledForcing_isBoundedOnBoundedOn P (coupledShift τ d₁))
      (coupledForcing_linear_growth P (coupledShift τ d₁))
      horig ht (WithTop.coe_lt_top t))

/-- Canonical impulsive trajectory `impulsiveTraj` for the coupled parabolic--ODE system along
schedule `τ`. -/
def coupledImpulsiveTraj {l : ℝ} (P : CoupledParabolicSystem l) (τ : ℕ → ℝ) :
    ℝ → ℝ → CoupledState l → CoupledSignal l → CoupledDiscreteSignal l → CoupledState l :=
  impulsiveTraj coupledEval₂ (coupledFlow P) (coupledJump P) τ

/-- Along any impulsive schedule `τ`, `(coupledFlow P, coupledJump P, coupledImpulsiveTraj P τ)`
satisfies `IsImpulsiveSystem`. -/
theorem coupledImpulsive_isImpulsiveSystem {l : ℝ} (P : CoupledParabolicSystem l)
    {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ) :
    IsImpulsiveSystem (coupledEval₁ (l := l)) coupledShift coupledEval₂ (coupledFlow P)
      (fun _ _ _ ↦ ⊤) (coupledJump P) τ (coupledImpulsiveTraj P τ) :=
  isImpulsiveSystem_impulsiveTraj (coupledFlow_isContinuousDynSysWithInputs P) hτ
    (fun _ _ _ ↦ WithTop.coe_lt_top _) (fun _ _ _ ↦ WithTop.coe_lt_top _)

private theorem mulContDiffDirichletH10_norm_le {l : ℝ} (P : CoupledParabolicSystem l) :
    ∃ C_α : ℝ, 0 ≤ C_α ∧ ∀ x : DirichletH10Space l,
      ‖mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) x‖ ≤ C_α * ‖x‖ := by
  have hα1 : ContDiffOn ℝ 1 P.α (Icc 0 l) := P.hα.of_le one_le_two
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hα1.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hα1.continuousOn_derivWithin (uniqueDiffOn_Icc P.hl) le_rfl)
  set M₀' := max M₀ 0; set M₁' := max M₁ 0
  set C_α := Real.sqrt (2 * M₁' ^ 2 * (l / Real.pi) ^ 2 + 2 * M₀' ^ 2)
  refine ⟨C_α, Real.sqrt_nonneg _, fun x ↦ ?_⟩
  let y := mulContDiffDirichletH10 P.hl hα1 x
  let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩
  have hd_ae : deriv P.α =ᵐ[volume.restrict (Ioo 0 l)] derivWithin P.α (Icc 0 l) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hz
    exact (derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)).symm
  have hae : ∀ᵐ z ∂volume.restrict (Ioo 0 l),
      |W1p.gradient (y.toW1p0 : W1p volume Ω 2) z| ≤
        M₁' * |dirichletH10ToL2L l x z| +
          M₀' * |W1p.gradient (x.toW1p0 : W1p volume Ω 2) z| := by
    filter_upwards [gradient_mulContDiffDirichletH10_ae P.hl hα1 x, hd_ae,
      dirichletH10ToL2L_ae_eq_dirichletH10RepL P.hl x,
      ae_restrict_mem measurableSet_Ioo] with z hgz hdα hrep hzI
    have hzIcc : z ∈ Icc 0 l := Ioo_subset_Icc_self hzI
    have h0 : |P.α z| ≤ M₀' :=
      (Real.norm_eq_abs _).symm.trans_le ((hM₀ z hzIcc).trans (le_max_left _ _))
    have h1 : |deriv P.α z| ≤ M₁' := by
      rw [hdα]; exact (Real.norm_eq_abs _).symm.trans_le ((hM₁ z hzIcc).trans (le_max_left _ _))
    rw [hgz, ← hrep]
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h0 (abs_nonneg _)))
  have hi_v : Integrable (fun z ↦ dirichletH10ToL2L l x z ^ 2) (volume.restrict (Ioo 0 l)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (dirichletH10ToL2L l x)).integrable_sq
  have hi_g : Integrable (fun z ↦ W1p.gradient (x.toW1p0 : W1p volume Ω 2) z ^ 2)
      (volume.restrict (Ioo 0 l)) := by
    simpa only [Opens.coe_mk] using
      (Lp.memLp (W1p.gradient (x.toW1p0 : W1p volume Ω 2))).integrable_sq
  have hbound := dirichletH10_norm_sq_le_of_ae_grad_le P.hl y hi_v hi_g M₁' M₀' hae
  have hx_norm : ∫ z in Ioo 0 l, W1p.gradient (x.toW1p0 : W1p volume Ω 2) z ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_dirichletH10Space_sq_eq_integral P.hl.le x,
      intervalIntegral.integral_of_le P.hl.le, integral_Ioc_eq_integral_Ioo]
  have hv_norm : ∫ z in Ioo 0 l, dirichletH10ToL2L l x z ^ 2 = ‖dirichletH10ToL2L l x‖ ^ 2 := by
    rw [dirichletH10ToL2L_apply, ← W1p.integral_value_sq_eq_norm_value_sq]; rfl
  have hv_le : ‖dirichletH10ToL2L l x‖ ^ 2 ≤ (l / Real.pi) ^ 2 * ‖x‖ ^ 2 := by
    simpa only [mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_dirichletH10ToL2L_le P.hl x) 2
  rw [hx_norm, hv_norm] at hbound
  have hsq : ‖y‖ ^ 2 ≤ (C_α * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg M₁']
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Assumption 1 (`\eqref{1.2}`--`\eqref{1.3}`): the continuous flow `coupledFlow P` and jump map
`coupledJump P` satisfy finite-horizon and discrete linear $\mathcal{K}_\infty$ growth bounds. -/
theorem coupledImpulsive_satisfiesGrowthAssumption {l : ℝ} (P : CoupledParabolicSystem l) :
    SatisfiesGrowthAssumption (coupledFlow P) (coupledJump P) := by
  constructor
  · intro τ hτ
    set K := max (matA0MaxEig P + 1) 1
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set c₁ := Real.sqrt (Real.exp (K * τ))
    set c₂ := Real.sqrt ((Real.exp (K * τ) - 1) / K + 1)
    have hc₁ : 0 < c₁ := Real.sqrt_pos.mpr (Real.exp_pos _)
    have hc₂ : 0 < c₂ := Real.sqrt_pos.mpr (by
      linarith [div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le hτ))) hK.le])
    refine ⟨fun r ↦ c₁ * r, fun r ↦ c₂ * r,
      ODE.isClassKInf_mul_left hc₁, ODE.isClassKInf_mul_left hc₂, fun t ht z d₁ ↦ ?_⟩
    have hgr := coupledForcing_gronwall_bound P d₁ (coupledFlow_isSol P 0 z d₁)
      ht.1 (WithTop.coe_lt_top t)
    have hnorm_eq : ‖coupledFlow P t 0 z d₁‖ ^ 2 =
        ‖(coupledFlow P t 0 z d₁).ofLp.1‖ ^ 2 + (coupledFlow P t 0 z d₁).ofLp.2 ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    have hz_eq : ‖z.ofLp.1‖ ^ 2 + z.ofLp.2 ^ 2 = ‖z‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    rw [sub_zero, hz_eq] at hgr
    have hexp_le : Real.exp (K * t) ≤ Real.exp (K * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK.le)
    have hsq_le : ‖coupledFlow P t 0 z d₁‖ ^ 2 ≤ (c₁ * ‖z‖ + c₂ * ‖d₁‖) ^ 2 := by
      have h1 : ‖coupledFlow P t 0 z d₁‖ ^ 2 ≤
          Real.exp (K * τ) * ‖z‖ ^ 2 + ((Real.exp (K * τ) - 1) / K + 1) * ‖d₁‖ ^ 2 := by
        rw [hnorm_eq]
        refine hgr.trans (add_le_add
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hexp_le (sq_nonneg _))
          (by have hdiv : (Real.exp (K * t) - 1) / K ≤ (Real.exp (K * τ) - 1) / K + 1 := by
                linarith [div_le_div_of_nonneg_right (sub_le_sub_right hexp_le 1) hK.le]
              calc (‖d₁‖ ^ 2 / K) * (Real.exp (K * t) - 1)
                  = ((Real.exp (K * t) - 1) / K) * ‖d₁‖ ^ 2 := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)))
      have hc1_sq : c₁ ^ 2 = Real.exp (K * τ) := Real.sq_sqrt (Real.exp_pos _).le
      have hc2_sq : c₂ ^ 2 = (Real.exp (K * τ) - 1) / K + 1 := Real.sq_sqrt (by
        linarith [div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hK.le hτ))) hK.le])
      exact h1.trans (by
        nlinarith [mul_nonneg hc₁.le (norm_nonneg z), mul_nonneg hc₂.le (norm_nonneg d₁)])
    exact le_of_sq_le_sq hsq_le (add_nonneg (mul_nonneg hc₁.le (norm_nonneg _))
      (mul_nonneg hc₂.le (norm_nonneg _)))
  · obtain ⟨C_α, hC_α, hα_bd⟩ := mulContDiffDirichletH10_norm_le P
    set C_z := max (C_α + ‖P.β‖ + ‖P.γ‖ * (l / Real.pi) + |P.δ|) 1
    refine ⟨fun r ↦ C_z * r, fun r ↦ 2 * r,
      ODE.isClassKInf_mul_left (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
      ODE.isClassKInf_mul_left two_pos, fun z μ ↦ ?_⟩
    set j₁ := mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) z.ofLp.1 +
      z.ofLp.2 • P.β + μ.ofLp.1
    set j₂ := (∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l z.ofLp.1 r) +
      P.δ * z.ofLp.2 + μ.ofLp.2
    have hx_le := coupledState_norm_fst_le z
    have hy_le := coupledState_abs_snd_le z
    have hj₁ : ‖j₁‖ ≤ (C_α + ‖P.β‖) * ‖z‖ + ‖μ‖ := by
      have htri : ‖j₁‖ ≤ ‖mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) z.ofLp.1‖ +
          ‖z.ofLp.2 • P.β‖ + ‖μ.ofLp.1‖ := by
        calc ‖_ + _ + _‖ ≤ ‖_ + _‖ + ‖_‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      have ha1 := (hα_bd z.ofLp.1).trans (mul_le_mul_of_nonneg_left hx_le hC_α)
      have ha2 : ‖z.ofLp.2 • P.β‖ ≤ ‖P.β‖ * ‖z‖ := by
        rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left hy_le (norm_nonneg _)
      linarith [coupledState_norm_fst_le μ]
    have hj₂ : |j₂| ≤ (‖P.γ‖ * (l / Real.pi) + |P.δ|) * ‖z‖ + ‖μ‖ := by
      have hj₂_eq : j₂ = ⟪P.γ, dirichletH10ToL2L l z.ofLp.1⟫_ℝ + P.δ * z.ofLp.2 + μ.ofLp.2 := by
        dsimp [j₂]; rw [l2_integral_eq_inner P.hl]
      have htri : |j₂| ≤
          |⟪P.γ, dirichletH10ToL2L l z.ofLp.1⟫_ℝ| + |P.δ * z.ofLp.2| + |μ.ofLp.2| := by
        rw [hj₂_eq]
        calc |⟪P.γ, dirichletH10ToL2L l z.ofLp.1⟫_ℝ + P.δ * z.ofLp.2 + μ.ofLp.2|
            ≤ |⟪P.γ, dirichletH10ToL2L l z.ofLp.1⟫_ℝ + P.δ * z.ofLp.2| + |μ.ofLp.2| :=
              abs_add_le _ _
          _ ≤ |⟪P.γ, dirichletH10ToL2L l z.ofLp.1⟫_ℝ| + |P.δ * z.ofLp.2| + |μ.ofLp.2| := by
              gcongr; exact abs_add_le _ _
      have hg1 : |⟪P.γ, dirichletH10ToL2L l z.ofLp.1⟫_ℝ| ≤ ‖P.γ‖ * (l / Real.pi) * ‖z‖ :=
        (abs_real_inner_le_norm _ _).trans <| by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((norm_dirichletH10ToL2L_le P.hl _).trans
            (mul_le_mul_of_nonneg_left hx_le (div_nonneg P.hl.le Real.pi_pos.le))) (norm_nonneg _)
      have hg2 : |P.δ * z.ofLp.2| ≤ |P.δ| * ‖z‖ := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy_le (abs_nonneg _)
      linarith [coupledState_abs_snd_le μ]
    have hj : ‖(WithLp.toLp 2 (j₁, j₂) : CoupledState l)‖ ≤ ‖j₁‖ + |j₂| :=
      coupledState_norm_le_add (WithLp.toLp 2 (j₁, j₂))
    change ‖(WithLp.toLp 2 (j₁, j₂) : CoupledState l)‖ ≤ C_z * ‖z‖ + 2 * ‖μ‖
    have hCz := mul_le_mul_of_nonneg_right
      (le_max_left (C_α + ‖P.β‖ + ‖P.γ‖ * (l / Real.pi) + |P.δ|) 1) (norm_nonneg z)
    linarith

end WellPosednessAndGrowth

end Papers.arxiv_2106_11224

end
