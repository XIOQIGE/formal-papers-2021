module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente F. Candela, "On the Adimensional
   Scale Invariant Steffensen (ASIS) Method", arXiv:2106.07603 (arXiv:2106.07603v1),
   https://arxiv.org/abs/2106.07603. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Scale Invariance, Adimensional Convergence Orders, and Scalar Adimensional Forms

Formalization under standard Lean axioms of the dimensional and scale-invariance foundations of
iterative methods from Sections 1--4 and the introductory scalar framework of Section 5 of
Vicente F. Candela, *On the Adimensional Scale Invariant Steffensen (ASIS) Method*
(`arXiv:2106.07603`).

## Main declarations

- Convergence orders & majorants: `HasQOrderAtLeast`, `norm_sub_div_rpow_le`,
  `hasQOrderAtLeast_smul_iff`, `rootOrderExponent`, `rootOrderFactor`,
  `rootOrderFactor_continuousLinearEquiv`, `HasROrderAtLeast`, `HasROrderAtLeast.tendsto`,
  `IsMajorizingSeq`, `IsMajorizingSeq.tendsto_of_tendsto`, `IsMajorizingFun`, `HasAQOrderAtLeast`,
  `HasAROrderAtLeast`, `hasAQOrderAtLeast_continuousLinearEquiv_iff`,
  `hasAROrderAtLeast_continuousLinearEquiv_iff`, `HasQOrderAtLeast.hasAQOrderAtLeast`,
  `HasAQOrderAtLeast.hasAROrderAtLeast`,
  `hasAROrderAtLeast_iff_exists_tendsto_and_hasROrderAtLeast`, `aqOrderSeparationSeq`,
  `exists_hasAQOrderAtLeast_and_not_hasQOrderAtLeast`.
- Scalar methods & logarithmic convexity: `rescaledFun`, `scalarDividedDiff`,
  `exists_mem_uIoo_scalarDividedDiff_eq`, `scalarNewtonStep`, `scalarSecantStep`,
  `scalarSteffensenStep`, `scalarSteffensenIter`, `dampedSteffensenStep`,
  `exists_scalarSteffensenStep_rescaledFun_ne`, `IsScaleEquivariantDelta`,
  `IsScaleInvariantFactor`, `newtonFactor`, `logConvexityDeg`, `logConvexityStep`,
  `hasDerivAt_logConvexityStep_of_root`, `exists_hasQOrderAtLeast_two_logConvexityStep`,
  `deriv_deriv_logConvexityStep_of_root`, `exists_hasQOrderAtLeast_three_logConvexityStep`.
- Scalar adimensional forms: `adimCubic`, `cubic_eq_mul_adimCubic`, `scalarAdimForm`,
  `scalarAdimFormZero`, `eq_mul_scalarAdimForm`, `scalarAdimForm_rescaledFun`,
  `scalarAdimFormZero_cubic`.

## Source correspondence

- `dimitstefarx.tex`: `\label{qorder}`, `\label{rorder}` (§1);
  `\label{divdif}`, Corollary 1 (§2.2); Definitions 1--3 (§3); Definition 4 (§4); `\label{stefsc}`,
  `\label{aprox}` (§5).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Asymptotics
open scoped Topology ENNReal

namespace Papers.arxiv_2106_07603

/-! ### Part 1: Q-Order, R-Order, Majorants, and Adimensional Convergence Orders -/

section SeminormedOrders

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Q-order of convergence at least `p ≥ 1` toward `xStar`. -/
def HasQOrderAtLeast (x : ℕ → E) (xStar : E) (p : ℝ) : Prop :=
  1 ≤ p ∧ Tendsto x atTop (𝓝 xStar) ∧
    ∃ K : ℝ, 0 < K ∧ (p = 1 → K < 1) ∧ ∀ᶠ n in atTop, ‖x (n + 1) - xStar‖ ≤ K * ‖x n - xStar‖ ^ p
theorem hasQOrderAtLeast_def (x : ℕ → E) (xStar : E) (p : ℝ) :
    HasQOrderAtLeast x xStar p = (1 ≤ p ∧ Tendsto x atTop (𝓝 xStar) ∧
      ∃ K : ℝ, 0 < K ∧ (p = 1 → K < 1) ∧
        ∀ᶠ n in atTop, ‖x (n + 1) - xStar‖ ≤ K * ‖x n - xStar‖ ^ p) := rfl
@[simp, grind =]
theorem hasQOrderAtLeast_iff {x : ℕ → E} {xStar : E} {p : ℝ} :
    HasQOrderAtLeast x xStar p ↔ 1 ≤ p ∧ Tendsto x atTop (𝓝 xStar) ∧
      ∃ K : ℝ, 0 < K ∧ (p = 1 → K < 1) ∧
        ∀ᶠ n in atTop, ‖x (n + 1) - xStar‖ ≤ K * ‖x n - xStar‖ ^ p := Iff.rfl

/-- Guarded Q-order ratio inequality when `‖x n - xStar‖ ≠ 0`. -/
theorem norm_sub_div_rpow_le {x : ℕ → E} {xStar : E} {p K : ℝ} {n : ℕ}
    (h : ‖x (n + 1) - xStar‖ ≤ K * ‖x n - xStar‖ ^ p) (hne : ‖x n - xStar‖ ≠ 0) :
    ‖x (n + 1) - xStar‖ / ‖x n - xStar‖ ^ p ≤ K := by
  rw [div_le_iff₀ (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hne.symm) p)]; linarith

/-- Root-order exponent `1 / n` (for `p = 1`) or `1 / p ^ n` (for `p ≠ 1`). -/
noncomputable def rootOrderExponent (p : ℝ) (n : ℕ) : ℝ :=
  if p = 1 then 1 / (n : ℝ) else 1 / p ^ n
theorem rootOrderExponent_def (p : ℝ) (n : ℕ) :
    rootOrderExponent p n = if p = 1 then 1 / (n : ℝ) else 1 / p ^ n := rfl
@[simp, grind =]
theorem rootOrderExponent_one (n : ℕ) : rootOrderExponent 1 n = 1 / (n : ℝ) := by
  simp [rootOrderExponent]
@[grind =]
theorem rootOrderExponent_of_ne_one {p : ℝ} (hp : p ≠ 1) (n : ℕ) :
    rootOrderExponent p n = 1 / p ^ n := by simp [rootOrderExponent, hp]

/-- For `p > 1`, `rootOrderExponent p n = 1 / p ^ n`. -/
theorem rootOrderExponent_of_one_lt {p : ℝ} (hp : 1 < p) (n : ℕ) :
    rootOrderExponent p n = 1 / p ^ n := rootOrderExponent_of_ne_one hp.ne' n

private lemma rootOrderExponent_nonneg {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    0 ≤ rootOrderExponent p n := by
  by_cases hp1 : p = 1
  · subst hp1; rw [rootOrderExponent_one]; positivity
  · rw [rootOrderExponent_of_ne_one hp1]; have : 0 ≤ p := by linarith
    positivity

private lemma rootOrderExponent_pos {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    0 < rootOrderExponent p n := by
  by_cases hp1 : p = 1
  · subst hp1; rw [rootOrderExponent_one]; have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  · rw [rootOrderExponent_of_ne_one hp1]; have : 0 < p := by linarith
    positivity

private lemma tendsto_rootOrderExponent_zero {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (rootOrderExponent p) atTop (𝓝 0) := by
  change Tendsto (fun n ↦ rootOrderExponent p n) atTop (𝓝 0)
  rcases eq_or_lt_of_le hp with rfl | hplt
  · simp only [rootOrderExponent_one]; exact tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  · simp only [rootOrderExponent_of_one_lt hplt]
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hplt)

/-- Extended-nonnegative-real root-order factor
`limsup_{n → ∞} ENNReal.ofReal (‖x n - xStar‖ ^ rootOrderExponent p n)`. -/
noncomputable def rootOrderFactor (x : ℕ → E) (xStar : E) (p : ℝ) : ℝ≥0∞ :=
  Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖x n - xStar‖ ^ rootOrderExponent p n)) atTop
@[grind =]
theorem rootOrderFactor_def (x : ℕ → E) (xStar : E) (p : ℝ) :
    rootOrderFactor x xStar p =
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (‖x n - xStar‖ ^ rootOrderExponent p n)) atTop :=
  rfl

/-- R-order of convergence at least `p ≥ 1` toward `xStar`. -/
def HasROrderAtLeast (x : ℕ → E) (xStar : E) (p : ℝ) : Prop :=
  1 ≤ p ∧ ∃ K : ℝ, 0 ≤ K ∧ K < 1 ∧ rootOrderFactor x xStar p ≤ ENNReal.ofReal K
theorem hasROrderAtLeast_def (x : ℕ → E) (xStar : E) (p : ℝ) :
    HasROrderAtLeast x xStar p =
      (1 ≤ p ∧ ∃ K : ℝ, 0 ≤ K ∧ K < 1 ∧ rootOrderFactor x xStar p ≤ ENNReal.ofReal K) := rfl
@[simp, grind =]
theorem hasROrderAtLeast_iff {x : ℕ → E} {xStar : E} {p : ℝ} :
    HasROrderAtLeast x xStar p ↔
      1 ≤ p ∧ ∃ K : ℝ, 0 ≤ K ∧ K < 1 ∧ rootOrderFactor x xStar p ≤ ENNReal.ofReal K := Iff.rfl

private lemma rootOrderFactor_le_of_norm_le {F : Type*} [SeminormedAddCommGroup F]
    {x : ℕ → E} {xStar : E} {y : ℕ → F} {yStar : F} {p C : ℝ} (hp : 1 ≤ p) (hC : 0 < C)
    (h : ∀ᶠ n in atTop, ‖y n - yStar‖ ≤ C * ‖x n - xStar‖) :
    rootOrderFactor y yStar p ≤ rootOrderFactor x xStar p := by
  by_cases htop : rootOrderFactor x xStar p = ⊤
  · rw [htop]; exact le_top
  · have hbound : ∀ ε > 0, rootOrderFactor y yStar p ≤
        ENNReal.ofReal (1 + ε) * (rootOrderFactor x xStar p + ENNReal.ofReal ε) := fun ε hε ↦ by
      have hCrpow : Tendsto (fun n : ℕ ↦ C ^ rootOrderExponent p n) atTop (𝓝 (C ^ (0 : ℝ))) :=
        (ContinuousAt.tendsto (Real.continuousAt_const_rpow hC.ne')).comp
          (tendsto_rootOrderExponent_zero hp)
      rw [Real.rpow_zero] at hCrpow
      have hevC := (hCrpow.eventually (gt_mem_nhds (by linarith : 1 < 1 + ε))).mono fun _ ↦ le_of_lt
      have hevX := Filter.eventually_lt_of_limsup_lt
        (ENNReal.lt_add_right htop (ENNReal.ofReal_pos.mpr hε).ne')
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [h, hevC, hevX] with n hn hnC hnX
      have h1 : ‖y n - yStar‖ ^ rootOrderExponent p n ≤
          (1 + ε) * ‖x n - xStar‖ ^ rootOrderExponent p n :=
        (Real.rpow_le_rpow (norm_nonneg _) hn (rootOrderExponent_nonneg hp n)).trans <|
          (Real.mul_rpow hC.le (norm_nonneg _)).trans_le
            (mul_le_mul_of_nonneg_right hnC (Real.rpow_nonneg (norm_nonneg _) _))
      exact (ENNReal.ofReal_le_ofReal h1).trans <|
        (ENNReal.ofReal_mul (by linarith)).trans_le (mul_le_mul_of_nonneg_left hnX.le zero_le)
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have htend : Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 + 1 / ((k : ℝ) + 1)) *
        (rootOrderFactor x xStar p + ENNReal.ofReal (1 / ((k : ℝ) + 1)))) atTop
        (𝓝 (ENNReal.ofReal (1 + 0) * (rootOrderFactor x xStar p + ENNReal.ofReal 0))) :=
      ENNReal.Tendsto.mul
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.add h0))
        (Or.inr (by simp [htop])) (tendsto_const_nhds.add
          (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h0)) (Or.inr ENNReal.ofReal_ne_top)
    simpa using ge_of_tendsto htend (Eventually.of_forall fun _ ↦ hbound _ (by positivity))
private lemma nat_cast_le_rootOrderExponent_inv_eventually {p : ℝ} (hp : 1 ≤ p) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) ≤ (rootOrderExponent p n)⁻¹ := by
  rcases eq_or_lt_of_le hp with rfl | hplt
  · filter_upwards [eventually_ge_atTop 1] with n _ using by simp [rootOrderExponent_one]
  · filter_upwards [(tendsto_pow_const_div_const_pow_of_one_lt 1 hplt).eventually
      (gt_mem_nhds zero_lt_one)] with n hn
    rw [pow_one, div_lt_one (pow_pos (by linarith) n)] at hn
    simpa [rootOrderExponent_of_one_lt hplt] using hn.le
private lemma exists_eventually_rpow_inv_bound_of_hasROrderAtLeast {x : ℕ → E} {xStar : E}
    {p : ℝ} (hx : HasROrderAtLeast x xStar p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ᶠ n in atTop, ‖x n - xStar‖ ≤ q ^ (rootOrderExponent p n)⁻¹ := by
  rcases hx with ⟨hp, K, hK0, hK1, hfac⟩
  let q : ℝ := (K + 1) / 2
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hlt := lt_of_le_of_lt hfac ((ENNReal.ofReal_lt_ofReal_iff hq0).mpr (by dsimp [q]; linarith))
  refine ⟨q, hq0, by dsimp [q]; linarith, ?_⟩
  filter_upwards [Filter.eventually_lt_of_limsup_lt hlt, eventually_ge_atTop 1] with n hn hn1
  have hrpos : 0 < rootOrderExponent p n := rootOrderExponent_pos hp hn1
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _)
    ((ENNReal.ofReal_lt_ofReal_iff hq0).mp hn).le (inv_nonneg.mpr hrpos.le)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hrpos.ne', Real.rpow_one] at hpow
private lemma rootOrderFactor_le_of_rpow_inv_bound {x : ℕ → E} {xStar : E} {p M q : ℝ}
    (hp : 1 ≤ p) (hM : 0 < M) (hq0 : 0 < q)
    (h : ∀ᶠ n in atTop, ‖x n - xStar‖ ≤ M * q ^ (rootOrderExponent p n)⁻¹) :
    rootOrderFactor x xStar p ≤ ENNReal.ofReal q := by
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (M ^ rootOrderExponent p n * q)) atTop
      (𝓝 (ENNReal.ofReal (M ^ (0 : ℝ) * q))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((ContinuousAt.tendsto (Real.continuousAt_const_rpow hM.ne')).comp
        (tendsto_rootOrderExponent_zero hp)).mul_const q)
  rw [Real.rpow_zero, one_mul] at htend
  refine (Filter.limsup_le_limsup ?_).trans_eq htend.limsup_eq
  filter_upwards [h, eventually_ge_atTop 1] with n hn hn1
  have hrpos : 0 < rootOrderExponent p n := rootOrderExponent_pos hp hn1
  refine ENNReal.ofReal_le_ofReal <| (Real.rpow_le_rpow (norm_nonneg _) hn hrpos.le).trans_eq ?_
  rw [Real.mul_rpow hM.le (Real.rpow_nonneg hq0.le _), ← Real.rpow_mul hq0.le,
    inv_mul_cancel₀ hrpos.ne', Real.rpow_one]

/-- Any sequence with R-order at least `p ≥ 1` toward `xStar` has summable error norms. -/
theorem HasROrderAtLeast.summable_norm_sub {x : ℕ → E} {xStar : E} {p : ℝ}
    (hx : HasROrderAtLeast x xStar p) : Summable (fun n ↦ ‖x n - xStar‖) := by
  rcases exists_eventually_rpow_inv_bound_of_hasROrderAtLeast hx with ⟨q, hq0, hq1, hev⟩
  refine Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq0.le hq1) ?_
  filter_upwards [hev, nat_cast_le_rootOrderExponent_inv_eventually hx.1] with n hn hnpow
  rw [Real.norm_of_nonneg (norm_nonneg _), ← Real.rpow_natCast]
  exact hn.trans (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hnpow)

/-- Any sequence with R-order at least `p ≥ 1` toward `xStar` converges to `xStar`. -/
theorem HasROrderAtLeast.tendsto {x : ℕ → E} {xStar : E} {p : ℝ}
    (hx : HasROrderAtLeast x xStar p) : Tendsto x atTop (𝓝 xStar) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr hx.summable_norm_sub.tendsto_atTop_zero

/-- Majorizing sequence predicate `∀ k, ‖x (k + 1) - x k‖ ≤ t (k + 1) - t k`. -/
def IsMajorizingSeq (x : ℕ → E) (t : ℕ → ℝ) : Prop := ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ t (k + 1) - t k
theorem isMajorizingSeq_def (x : ℕ → E) (t : ℕ → ℝ) :
    IsMajorizingSeq x t = ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ t (k + 1) - t k := rfl
@[simp, grind =]
theorem isMajorizingSeq_iff {x : ℕ → E} {t : ℕ → ℝ} :
    IsMajorizingSeq x t ↔ ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ t (k + 1) - t k := Iff.rfl

/-- Every majorizing sequence is monotone nondecreasing. -/
theorem IsMajorizingSeq.monotone {x : ℕ → E} {t : ℕ → ℝ} (h : IsMajorizingSeq x t) :
    Monotone t := monotone_nat_of_le_succ fun k ↦ by linarith [h k, norm_nonneg (x (k + 1) - x k)]

/-- Multi-step telescoping error estimate for a majorizing sequence. -/
theorem IsMajorizingSeq.norm_sub_le {x : ℕ → E} {t : ℕ → ℝ} (h : IsMajorizingSeq x t)
    {k m : ℕ} (hkm : k ≤ m) : ‖x m - x k‖ ≤ t m - t k := by
  induction m, hkm using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have htri : ‖x (m + 1) - x k‖ ≤ ‖x (m + 1) - x m‖ + ‖x m - x k‖ := by
      rw [← sub_add_sub_cancel (x (m + 1)) (x m) (x k)]; exact norm_add_le _ _
    linarith [h m]

/-- Scalar majorizing function predicate on a neighborhood `U` of `x₀`. -/
def IsMajorizingFun {V : Type*} [SeminormedAddCommGroup V]
    (F : E → V) (x₀ : E) (U : Set E) (f : ℝ → ℝ) : Prop :=
  x₀ ∈ U ∧ U ∈ 𝓝 x₀ ∧ ∀ x ∈ U, ‖F x‖ ≤ |f ‖x - x₀‖|
theorem isMajorizingFun_def {V : Type*} [SeminormedAddCommGroup V]
    (F : E → V) (x₀ : E) (U : Set E) (f : ℝ → ℝ) :
    IsMajorizingFun F x₀ U f = (x₀ ∈ U ∧ U ∈ 𝓝 x₀ ∧ ∀ x ∈ U, ‖F x‖ ≤ |f ‖x - x₀‖|) := rfl
@[simp, grind =]
theorem isMajorizingFun_iff {V : Type*} [SeminormedAddCommGroup V]
    {F : E → V} {x₀ : E} {U : Set E} {f : ℝ → ℝ} :
    IsMajorizingFun F x₀ U f ↔ x₀ ∈ U ∧ U ∈ 𝓝 x₀ ∧ ∀ x ∈ U, ‖F x‖ ≤ |f ‖x - x₀‖| := Iff.rfl

/-- Adimensional Q-order (AQ-order) at least `p`. -/
def HasAQOrderAtLeast (x : ℕ → E) (p : ℝ) : Prop :=
  ∃ (d : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ n, 0 ≤ d n) ∧ HasQOrderAtLeast d 0 p ∧
    ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η
theorem hasAQOrderAtLeast_def (x : ℕ → E) (p : ℝ) :
    HasAQOrderAtLeast x p = (∃ (d : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ n, 0 ≤ d n) ∧
      HasQOrderAtLeast d 0 p ∧ ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η) := rfl
@[simp, grind =]
theorem hasAQOrderAtLeast_iff {x : ℕ → E} {p : ℝ} :
    HasAQOrderAtLeast x p ↔ ∃ (d : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ n, 0 ≤ d n) ∧
      HasQOrderAtLeast d 0 p ∧ ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η := Iff.rfl

/-- Adimensional R-order (AR-order) at least `p`. -/
def HasAROrderAtLeast (x : ℕ → E) (p : ℝ) : Prop :=
  ∃ (d : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ n, 0 ≤ d n) ∧ Summable d ∧ HasROrderAtLeast d 0 p ∧
    ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η
theorem hasAROrderAtLeast_def (x : ℕ → E) (p : ℝ) :
    HasAROrderAtLeast x p = (∃ (d : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ n, 0 ≤ d n) ∧ Summable d ∧
      HasROrderAtLeast d 0 p ∧ ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η) := rfl
@[simp, grind =]
theorem hasAROrderAtLeast_iff {x : ℕ → E} {p : ℝ} :
    HasAROrderAtLeast x p ↔ ∃ (d : ℕ → ℝ) (η : ℝ), 0 < η ∧ (∀ n, 0 ≤ d n) ∧ Summable d ∧
      HasROrderAtLeast d 0 p ∧ ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η := Iff.rfl
private lemma exists_geom_envelope_of_hasQOrderAtLeast_one {x : ℕ → E} {xStar : E}
    (hx : HasQOrderAtLeast x xStar 1) :
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ K < 1 ∧ ∀ k : ℕ, ‖x (N + k) - xStar‖ ≤ K ^ k * ‖x N - xStar‖ := by
  rcases hx with ⟨_, _, K, hK0, hK1_imp, hev⟩
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  refine ⟨K, N, hK0, hK1_imp rfl, fun k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hN (N + k) (Nat.le_add_right N k); rw [Real.rpow_one] at hstep
    rw [show N + (k + 1) = N + k + 1 by omega]
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih hK0.le).trans_eq (by ring))
private lemma exists_supergeom_envelope_of_hasQOrderAtLeast_gt_one {x : ℕ → E} {xStar : E}
    {p : ℝ} (hplt : 1 < p) (hx : HasQOrderAtLeast x xStar p) :
    ∃ (σ c : ℝ) (N : ℕ), 0 < σ ∧ σ < 1 ∧ 0 < c ∧ ∀ n ≥ N, c * ‖x n - xStar‖ ≤ σ ^ (p ^ n) := by
  rcases hx with ⟨_, htend, K, hK0, _, hev⟩
  let c : ℝ := K ^ (1 / (p - 1))
  have hc0 : 0 < c := Real.rpow_pos_of_pos hK0 _
  have hcp : c * K = c ^ p := by
    have : p - 1 ≠ 0 := (sub_pos.mpr hplt).ne'
    rw [show c * K = K ^ (1 / (p - 1) + 1) by rw [Real.rpow_add hK0, Real.rpow_one],
      show 1 / (p - 1) + 1 = (1 / (p - 1)) * p by field_simp; ring, Real.rpow_mul hK0.le]
  have hnorm_zero : Tendsto (fun n ↦ c * ‖x n - xStar‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp htend).const_mul c
  rcases eventually_atTop.mp
    (hev.and (hnorm_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))) with ⟨N, hN⟩
  have hpow_pos : 0 < p ^ N := pow_pos (by linarith) N
  let σ : ℝ := (1 / 2 : ℝ) ^ (1 / p ^ N)
  have hind : ∀ k : ℕ, c * ‖x (N + k) - xStar‖ ≤ (1 / 2 : ℝ) ^ (p ^ k) := fun k ↦ by
    induction k with
    | zero => simpa using (hN N (le_refl N)).2.le
    | succ k ih =>
      rw [show N + (k + 1) = N + k + 1 by omega]
      refine (mul_le_mul_of_nonneg_left (hN (N + k) (Nat.le_add_right N k)).1 hc0.le).trans ?_
      rw [← mul_assoc, hcp, ← Real.mul_rpow hc0.le (norm_nonneg _)]
      exact (Real.rpow_le_rpow (mul_nonneg hc0.le (norm_nonneg _)) ih (by linarith)).trans_eq
        (by rw [← Real.rpow_mul (by norm_num), ← pow_succ])
  refine ⟨σ, c, N, Real.rpow_pos_of_pos (by norm_num) _,
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity), hc0, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  refine (hind k).trans_eq ?_
  simp only [σ, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), pow_add]; congr 1; field_simp

/-- Q-order at least `p` implies R-order at least `p`. -/
theorem HasQOrderAtLeast.hasROrderAtLeast {x : ℕ → E} {xStar : E} {p : ℝ}
    (hx : HasQOrderAtLeast x xStar p) : HasROrderAtLeast x xStar p := by
  rcases eq_or_lt_of_le hx.1 with rfl | hplt
  · obtain ⟨K, N, hK0, hK1, hgeom⟩ := exists_geom_envelope_of_hasQOrderAtLeast_one hx
    let M : ℝ := max 1 (‖x N - xStar‖ / K ^ N)
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 (‖x N - xStar‖ / K ^ N))
    refine ⟨le_refl 1, K, hK0.le, hK1, rootOrderFactor_le_of_rpow_inv_bound (le_refl 1) hM hK0 ?_⟩
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (le_max_left N 1) hn)
    rw [rootOrderExponent_one, one_div, inv_inv, Real.rpow_natCast]
    exact (hgeom k).trans <| (show K ^ k * ‖x N - xStar‖ = (‖x N - xStar‖ / K ^ N) * K ^ (N + k) by
      rw [pow_add]; field_simp).trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (by positivity))
  · obtain ⟨σ, c, N, hσ0, hσ1, hc0, hsup⟩ :=
      exists_supergeom_envelope_of_hasQOrderAtLeast_gt_one hplt hx
    refine ⟨hplt.le, σ, hσ0.le, hσ1,
      rootOrderFactor_le_of_rpow_inv_bound hplt.le (inv_pos.mpr hc0) hσ0 ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [rootOrderExponent_of_one_lt hplt, one_div, inv_inv]
    exact (le_inv_mul_iff₀ hc0).mpr (hsup n hn)
private lemma exists_scale_of_tail_step_bound {x : ℕ → E} {d : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hd : ∀ n, 0 < d n) (hC : 0 ≤ C) (htail : ∀ n ≥ N, ‖x (n + 1) - x n‖ ≤ d n * C) :
    ∃ η > 0, ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η := by
  let S : ℝ := ∑ j ∈ Finset.range N, ‖x (j + 1) - x j‖ / d j
  refine ⟨max 1 (C + S), lt_of_lt_of_le zero_lt_one (le_max_left 1 (C + S)), fun n ↦ ?_⟩
  by_cases hn : n < N
  · have hj : ‖x (n + 1) - x n‖ / d n ≤ max 1 (C + S) :=
      (Finset.single_le_sum (f := fun j ↦ ‖x (j + 1) - x j‖ / d j)
        (fun j _ ↦ div_nonneg (norm_nonneg _) (hd j).le) (Finset.mem_range.mpr hn)).trans
        ((by linarith : S ≤ C + S).trans (le_max_right 1 (C + S)))
    rw [mul_comm]; exact (div_le_iff₀ (hd n)).mp hj
  · have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ div_nonneg (norm_nonneg _) (hd j).le
    exact (htail n (not_lt.mp hn)).trans (mul_le_mul_of_nonneg_left
      ((by linarith : C ≤ C + S).trans (le_max_right 1 (C + S))) (hd n).le)

/-- Q-order at least `p` implies adimensional Q-order (AQ-order) at least `p`. -/
theorem HasQOrderAtLeast.hasAQOrderAtLeast {x : ℕ → E} {xStar : E} {p : ℝ}
    (hx : HasQOrderAtLeast x xStar p) : HasAQOrderAtLeast x p := by
  rcases eq_or_lt_of_le hx.1 with rfl | hplt
  · obtain ⟨K, N, hK0, hK1, hgeom⟩ := exists_geom_envelope_of_hasQOrderAtLeast_one hx
    let d : ℕ → ℝ := fun n ↦ K ^ n
    have hdQ : HasQOrderAtLeast d 0 1 := by
      refine ⟨le_refl 1, tendsto_pow_atTop_nhds_zero_of_lt_one hK0.le hK1, K, hK0,
        fun _ ↦ hK1, Eventually.of_forall fun n ↦ ?_⟩
      simp only [d, sub_zero, Real.rpow_one, Real.norm_eq_abs]
      rw [abs_of_nonneg (pow_nonneg hK0.le _), abs_of_nonneg (pow_nonneg hK0.le _), pow_succ']
    obtain ⟨η, hη, hstep⟩ := exists_scale_of_tail_step_bound (x := x) (d := d)
      (C := (K + 1) * ‖x N - xStar‖ / K ^ N) (N := N) (fun n ↦ pow_pos hK0 n) (by positivity)
      fun n hn ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
        have htri : ‖x (N + k + 1) - x (N + k)‖ ≤
            ‖x (N + (k + 1)) - xStar‖ + ‖x (N + k) - xStar‖ := by
          simpa only [show x (N + (k + 1)) - xStar - (x (N + k) - xStar) =
            x (N + k + 1) - x (N + k) by abel_nf] using
            norm_sub_le (x (N + (k + 1)) - xStar) (x (N + k) - xStar)
        exact htri.trans <| (add_le_add (hgeom (k + 1)) (hgeom k)).trans_eq
          (by simp only [d, pow_add, pow_one]; field_simp)
    exact ⟨d, η, hη, fun n ↦ pow_nonneg hK0.le n, hdQ, hstep⟩
  · obtain ⟨σ, c, N, hσ0, hσ1, hc0, hsup⟩ :=
      exists_supergeom_envelope_of_hasQOrderAtLeast_gt_one hplt hx
    let d : ℕ → ℝ := fun n ↦ σ ^ (p ^ n)
    have hd_pos : ∀ n, 0 < d n := fun n ↦ Real.rpow_pos_of_pos hσ0 (p ^ n)
    have hdQ : HasQOrderAtLeast d 0 p := by
      refine ⟨hplt.le, (tendsto_rpow_atTop_of_base_lt_one σ (by linarith) hσ1).comp
        (tendsto_pow_atTop_atTop_of_one_lt hplt), 1, zero_lt_one,
        fun hp1 ↦ absurd hp1 hplt.ne', Eventually.of_forall fun n ↦ ?_⟩
      simp only [d, sub_zero, Real.norm_eq_abs, abs_of_pos (hd_pos _), one_mul]
      rw [← Real.rpow_mul hσ0.le, ← pow_succ]
    obtain ⟨η, hη, hstep⟩ := exists_scale_of_tail_step_bound (x := x) (d := d)
      (C := 2 * c⁻¹) (N := N) hd_pos (by positivity) fun n hnN ↦ by
        have hd_dec : d (n + 1) ≤ d n := Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1.le <| by
          rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg (by linarith) n) hplt.le
        have htri : ‖x (n + 1) - x n‖ ≤ ‖x (n + 1) - xStar‖ + ‖x n - xStar‖ := by
          simpa only [show x (n + 1) - xStar - (x n - xStar) = x (n + 1) - x n by abel_nf]
            using norm_sub_le (x (n + 1) - xStar) (x n - xStar)
        have h1 : ‖x (n + 1) - xStar‖ ≤ c⁻¹ * d (n + 1) :=
          (le_inv_mul_iff₀ hc0).mpr (hsup (n + 1) (Nat.le_succ_of_le hnN))
        linarith [(le_inv_mul_iff₀ hc0).mpr (hsup n hnN),
          mul_le_mul_of_nonneg_left hd_dec (inv_nonneg.mpr hc0.le)]
    exact ⟨d, η, hη, fun n ↦ (hd_pos n).le, hdQ, hstep⟩

/-- Adimensional Q-order at least `p` implies adimensional R-order at least `p`. -/
theorem HasAQOrderAtLeast.hasAROrderAtLeast {x : ℕ → E} {p : ℝ} (hx : HasAQOrderAtLeast x p) :
    HasAROrderAtLeast x p := by
  rcases hx with ⟨d, η, hη, hd, hdQ, hstep⟩
  have hdR : HasROrderAtLeast d 0 p := hdQ.hasROrderAtLeast
  exact ⟨d, η, hη, hd, by simpa [Real.norm_of_nonneg (hd _)] using hdR.summable_norm_sub,
    hdR, hstep⟩
end SeminormedOrders

section NormedSpaceOrders
variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

/-- Under nonzero real scalar rescaling `c`, a Q-order step constant `K` scales by `|c|^(1-p)`. -/
theorem norm_smul_sub_le_of_norm_sub_le {x : ℕ → E} {xStar : E} {p K c : ℝ} {n : ℕ} (hc : c ≠ 0)
    (h : ‖x (n + 1) - xStar‖ ≤ K * ‖x n - xStar‖ ^ p) :
    ‖c • x (n + 1) - c • xStar‖ ≤ (|c| ^ (1 - p) * K) * ‖c • x n - c • xStar‖ ^ p := by
  have hpow : |c| ^ (1 - p) * |c| ^ p = |c| := by
    rw [← Real.rpow_add (abs_pos.mpr hc), sub_add_cancel, Real.rpow_one]
  rw [← smul_sub, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _)]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg c)).trans_eq (by (conv_lhs => rw [← hpow]); ring)

private lemma hasQOrderAtLeast_smul_of_ne_zero {x : ℕ → E} {xStar : E} {p c : ℝ} (hc : c ≠ 0)
    (hx : HasQOrderAtLeast x xStar p) : HasQOrderAtLeast (fun n ↦ c • x n) (c • xStar) p := by
  rcases hx with ⟨hp, htend, K, hK0, hK1, hev⟩
  refine ⟨hp, htend.const_smul c, |c| ^ (1 - p) * K,
    mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr hc) (1 - p)) hK0, fun hp1 ↦ ?_,
    hev.mono fun _ hn ↦ norm_smul_sub_le_of_norm_sub_le hc hn⟩
  simpa [hp1] using hK1 hp1

/-- Q-order at least `p` is preserved under nonzero real scalar rescaling. -/
theorem hasQOrderAtLeast_smul_iff {x : ℕ → E} {xStar : E} {p c : ℝ} (hc : c ≠ 0) :
    HasQOrderAtLeast (fun n ↦ c • x n) (c • xStar) p ↔ HasQOrderAtLeast x xStar p :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using hasQOrderAtLeast_smul_of_ne_zero (inv_ne_zero hc) h,
    hasQOrderAtLeast_smul_of_ne_zero hc⟩

/-- Exact invariance of `rootOrderFactor` under any `e : E ≃L[ℝ] F` when `1 ≤ p`. -/
theorem rootOrderFactor_continuousLinearEquiv (e : E ≃L[ℝ] F) (x : ℕ → E) (xStar : E)
    {p : ℝ} (hp : 1 ≤ p) :
    rootOrderFactor (fun n ↦ e (x n)) (e xStar) p = rootOrderFactor x xStar p := by
  apply le_antisymm
  · refine rootOrderFactor_le_of_norm_le hp (by positivity : 0 < ‖(e : E →L[ℝ] F)‖ + 1) <|
      Eventually.of_forall fun n ↦ ?_
    rw [← map_sub]
    exact ((e : E →L[ℝ] F).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · refine rootOrderFactor_le_of_norm_le hp (by positivity : 0 < ‖(e.symm : F →L[ℝ] E)‖ + 1) <|
      Eventually.of_forall fun n ↦ ?_
    have heq : x n - xStar = (e.symm : F →L[ℝ] E) (e (x n) - e xStar) := by
      change x n - xStar = e.symm (e (x n) - e xStar); rw [← map_sub, e.symm_apply_apply]
    exact (congrArg norm heq).trans_le <| ((e.symm : F →L[ℝ] E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Exact scale invariance of `rootOrderFactor` under nonzero scalar multiplication when `1 ≤ p`. -/
theorem rootOrderFactor_smul (x : ℕ → E) (xStar : E) {p c : ℝ} (hp : 1 ≤ p) (hc : c ≠ 0) :
    rootOrderFactor (fun n ↦ c • x n) (c • xStar) p = rootOrderFactor x xStar p := by
  let e : E ≃L[ℝ] E := (Units.mk0 c hc) • ContinuousLinearEquiv.refl ℝ E
  simpa [e, Units.smul_def] using rootOrderFactor_continuousLinearEquiv e x xStar hp

/-- Exact invariance of `HasROrderAtLeast` under any continuous linear equivalence. -/
theorem hasROrderAtLeast_continuousLinearEquiv_iff (e : E ≃L[ℝ] F) {x : ℕ → E} {xStar : E}
    {p : ℝ} : HasROrderAtLeast (fun n ↦ e (x n)) (e xStar) p ↔ HasROrderAtLeast x xStar p := by
  constructor <;> rintro ⟨hp, K, hK0, hK1, hfac⟩
  · rw [rootOrderFactor_continuousLinearEquiv e x xStar hp] at hfac; exact ⟨hp, K, hK0, hK1, hfac⟩
  · exact ⟨hp, K, hK0, hK1, by rwa [rootOrderFactor_continuousLinearEquiv e x xStar hp]⟩

/-- Exact scale invariance of `HasROrderAtLeast` under nonzero scalar multiplication. -/
theorem hasROrderAtLeast_smul_iff {x : ℕ → E} {xStar : E} {p c : ℝ} (hc : c ≠ 0) :
    HasROrderAtLeast (fun n ↦ c • x n) (c • xStar) p ↔ HasROrderAtLeast x xStar p := by
  let e : E ≃L[ℝ] E := (Units.mk0 c hc) • ContinuousLinearEquiv.refl ℝ E
  simpa [e, Units.smul_def] using hasROrderAtLeast_continuousLinearEquiv_iff e

private lemma map_step_bound_continuousLinearMap (L : E →L[ℝ] F) (x : ℕ → E) {d : ℕ → ℝ} {η : ℝ}
    (hη : 0 < η) (hd : ∀ n, 0 ≤ d n) (hx : ∀ n, ‖x (n + 1) - x n‖ ≤ d n * η) :
    ∃ η' : ℝ, 0 < η' ∧ ∀ n, ‖L (x (n + 1)) - L (x n)‖ ≤ d n * η' := by
  by_cases hL : 0 < ‖L‖
  · refine ⟨‖L‖ * η, mul_pos hL hη, fun n ↦ ?_⟩
    rw [← map_sub]; exact (L.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left (hx n) hL.le).trans_eq (by ring))
  · have hL0 : ‖L‖ = 0 := le_antisymm (not_lt.mp hL) (norm_nonneg L)
    refine ⟨η, hη, fun n ↦ ?_⟩
    rw [← map_sub]; exact (L.le_opNorm _).trans (by simp [hL0, mul_nonneg (hd n) hη.le])

/-- Invariance of `HasAQOrderAtLeast` under any `e : E ≃L[ℝ] F`, preserving `d`. -/
theorem hasAQOrderAtLeast_continuousLinearEquiv_iff (e : E ≃L[ℝ] F) {x : ℕ → E} {p : ℝ} :
    HasAQOrderAtLeast (fun n ↦ e (x n)) p ↔ HasAQOrderAtLeast x p := by
  constructor <;> rintro ⟨d, η, hη, hd, hdQ, hstep⟩
  · obtain ⟨η', hη', hstep'⟩ :=
      map_step_bound_continuousLinearMap (e.symm : F →L[ℝ] E) (fun n ↦ e (x n)) hη hd hstep
    exact ⟨d, η', hη', hd, hdQ, fun n ↦ by simpa using hstep' n⟩
  · obtain ⟨η', hη', hstep'⟩ := map_step_bound_continuousLinearMap (e : E →L[ℝ] F) x hη hd hstep
    exact ⟨d, η', hη', hd, hdQ, hstep'⟩

/-- Invariance of `HasAROrderAtLeast` under any `e : E ≃L[ℝ] F`, preserving `d`. -/
theorem hasAROrderAtLeast_continuousLinearEquiv_iff (e : E ≃L[ℝ] F) {x : ℕ → E} {p : ℝ} :
    HasAROrderAtLeast (fun n ↦ e (x n)) p ↔ HasAROrderAtLeast x p := by
  constructor <;> rintro ⟨d, η, hη, hd, hsum, hdR, hstep⟩
  · obtain ⟨η', hη', hstep'⟩ :=
      map_step_bound_continuousLinearMap (e.symm : F →L[ℝ] E) (fun n ↦ e (x n)) hη hd hstep
    exact ⟨d, η', hη', hd, hsum, hdR, fun n ↦ by simpa using hstep' n⟩
  · obtain ⟨η', hη', hstep'⟩ := map_step_bound_continuousLinearMap (e : E →L[ℝ] F) x hη hd hstep
    exact ⟨d, η', hη', hd, hsum, hdR, hstep'⟩

end NormedSpaceOrders

section CompleteOrders

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

/-- In a Banach space, convergence of a majorizing sequence `t` to `tStar` implies convergence of
`x` to some `xStar` with `‖x k - xStar‖ ≤ tStar - t k` for all `k`. -/
theorem IsMajorizingSeq.tendsto_of_tendsto {x : ℕ → E} {t : ℕ → ℝ} {tStar : ℝ}
    (hmaj : IsMajorizingSeq x t) (ht : Tendsto t atTop (𝓝 tStar)) :
    ∃ xStar : E, Tendsto x atTop (𝓝 xStar) ∧ ∀ k : ℕ, ‖x k - xStar‖ ≤ tStar - t k := by
  have hsum_t : HasSum (fun k ↦ t (k + 1) - t k) (tStar - t 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · rw [show (fun n ↦ ∑ i ∈ Finset.range n, (t (i + 1) - t i)) = fun n ↦ t n - t 0 from
        funext (Finset.sum_range_sub t)]
      exact ht.sub_const (t 0)
    · intro k; linarith [hmaj k, norm_nonneg (x (k + 1) - x k)]
  have hsum_dist : Summable (fun k ↦ dist (x k) (x (k + 1))) :=
    Summable.of_nonneg_of_le (fun _ ↦ dist_nonneg)
      (fun k ↦ by rw [dist_comm, dist_eq_norm]; exact hmaj k) hsum_t.summable
  obtain ⟨xStar, hxStar⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dist)
  refine ⟨xStar, hxStar, fun k ↦ le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := x k)).sub (hxStar.comp (tendsto_add_atTop_nat k))).norm)
    ((ht.comp (tendsto_add_atTop_nat k)).sub_const (t k)) (Eventually.of_forall fun m ↦ ?_)⟩
  dsimp only; rw [norm_sub_rev]; exact hmaj.norm_sub_le (Nat.le_add_left k m)

private lemma rootOrderExponent_inv_add_ge {p : ℝ} (hp : 1 ≤ p) (n m : ℕ) :
    (rootOrderExponent p n)⁻¹ + (m : ℝ) * (if p = 1 then 1 else p - 1) ≤
      (rootOrderExponent p (m + n))⁻¹ := by
  rcases eq_or_lt_of_le hp with rfl | hplt
  · simp only [↓reduceIte, rootOrderExponent_one, one_div, inv_inv, Nat.cast_add]
    ring_nf; exact le_refl _
  · split_ifs with hp1
    · exact absurd hp1 hplt.ne'
    · rw [rootOrderExponent_of_one_lt hplt, rootOrderExponent_of_one_lt hplt,
        one_div, one_div, inv_inv, inv_inv]
      have hbern : 1 + (m : ℝ) * (p - 1) ≤ p ^ m := by
        simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ p - 1) m
      calc
        p ^ n + (m : ℝ) * (p - 1) ≤ p ^ n * (1 + (m : ℝ) * (p - 1)) := by
          linarith [le_mul_of_one_le_left (by positivity : 0 ≤ (m : ℝ) * (p - 1))
            (one_le_pow₀ hplt.le : 1 ≤ p ^ n)]
        _ ≤ p ^ (m + n) := (mul_le_mul_of_nonneg_left hbern (by positivity)).trans_eq
          (by rw [← pow_add, add_comm])

/-- In a Banach space, adimensional R-order (AR-order) at least `p` is equivalent to convergence
toward some limit `xStar` with R-order at least `p`. -/
theorem hasAROrderAtLeast_iff_exists_tendsto_and_hasROrderAtLeast {x : ℕ → E} {p : ℝ} :
    HasAROrderAtLeast x p ↔
      ∃ xStar : E, Tendsto x atTop (𝓝 xStar) ∧ HasROrderAtLeast x xStar p := by
  constructor
  · rintro ⟨d, η, hη, hd, hsum, hdR, hstep⟩
    let t : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, (d k * η)
    have hmaj : IsMajorizingSeq x t := fun k ↦ by simpa [t, Finset.sum_range_succ] using hstep k
    have hsum_η : Summable (fun k ↦ d k * η) := hsum.mul_right η
    obtain ⟨xStar, hxStar, hbound⟩ := hmaj.tendsto_of_tendsto hsum_η.hasSum.tendsto_sum_nat
    have htail : ∀ n : ℕ, ‖x n - xStar‖ ≤ (∑' m : ℕ, d (m + n)) * η := fun n ↦ by
      have hsplit := hsum_η.sum_add_tsum_nat_add n
      have htsum_mul : (∑' m : ℕ, d (m + n) * η) = (∑' m : ℕ, d (m + n)) * η := tsum_mul_right
      linarith [hbound n]
    have hp : 1 ≤ p := hdR.1
    rcases exists_eventually_rpow_inv_bound_of_hasROrderAtLeast hdR with ⟨q, hq0, hq1, hev⟩
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    let δ : ℝ := if p = 1 then 1 else p - 1
    have hδ : 0 < δ := by
      dsimp [δ]; split_ifs with hp1 <;> [exact zero_lt_one;
        exact sub_pos.mpr (lt_of_le_of_ne hp (Ne.symm hp1))]
    let r : ℝ := q ^ δ
    have hr0 : 0 < r := Real.rpow_pos_of_pos hq0 δ
    have hr1 : r < 1 := Real.rpow_lt_one hq0.le hq1 hδ
    refine ⟨xStar, hxStar, hp, q, hq0.le, hq1, rootOrderFactor_le_of_rpow_inv_bound hp
      (mul_pos hη (inv_pos.mpr (sub_pos.mpr hr1))) hq0 ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hnN
    have hterm : ∀ m : ℕ, d (m + n) ≤ q ^ (rootOrderExponent p n)⁻¹ * r ^ m := fun m ↦ by
      have h1 := hN (m + n) (le_trans hnN (Nat.le_add_left n m))
      rw [sub_zero, Real.norm_of_nonneg (hd (m + n))] at h1
      exact h1.trans <| (Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le
        (rootOrderExponent_inv_add_ge hp n m)).trans_eq
        (by rw [Real.rpow_add hq0, mul_comm (m : ℝ) δ, Real.rpow_mul hq0.le, Real.rpow_natCast])
    have htsum_le : (∑' m : ℕ, d (m + n)) ≤ q ^ (rootOrderExponent p n)⁻¹ * (1 - r)⁻¹ :=
      (Summable.tsum_le_tsum hterm (hsum.comp_injective (add_left_injective n))
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left _)).trans_eq
        (by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1])
    exact (htail n).trans <| (mul_le_mul_of_nonneg_right htsum_le hη.le).trans_eq (by ring)
  · rintro ⟨xStar, _, hxR⟩
    let d : ℕ → ℝ := fun n ↦ ‖x (n + 1) - xStar‖ + ‖x n - xStar‖
    have hd : ∀ n, 0 ≤ d n := fun n ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hsum_e : Summable (fun n ↦ ‖x n - xStar‖) := hxR.summable_norm_sub
    have hstep : ∀ n, ‖x (n + 1) - x n‖ ≤ d n * 1 := fun n ↦ by
      rw [mul_one]; exact (by congr 1; abel_nf :
        ‖x (n + 1) - x n‖ = ‖(x (n + 1) - xStar) - (x n - xStar)‖).trans_le (norm_sub_le _ _)
    have hp : 1 ≤ p := hxR.1
    rcases exists_eventually_rpow_inv_bound_of_hasROrderAtLeast hxR with ⟨q, hq0, hq1, hev⟩
    rcases eventually_atTop.mp hev with ⟨N, hN⟩
    refine ⟨d, 1, zero_lt_one, hd, ((summable_nat_add_iff 1).mpr hsum_e).add hsum_e,
      ⟨hp, q, hq0.le, hq1, rootOrderFactor_le_of_rpow_inv_bound hp zero_lt_two hq0 ?_⟩, hstep⟩
    filter_upwards [eventually_ge_atTop N] with n hnN
    have hdec : q ^ (rootOrderExponent p (1 + n))⁻¹ ≤ q ^ (rootOrderExponent p n)⁻¹ := by
      refine Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le ?_
      have hge := rootOrderExponent_inv_add_ge hp n 1
      have hnn : 0 ≤ (1 : ℝ) * (if p = 1 then 1 else p - 1) := by
        split_ifs <;> [positivity; (have : 0 ≤ p - 1 := sub_nonneg.mpr hp; positivity)]
      linarith
    have h1 : ‖x (n + 1) - xStar‖ ≤ q ^ (rootOrderExponent p (1 + n))⁻¹ := by
      simpa [Nat.add_comm] using hN (n + 1) (Nat.le_succ_of_le hnN)
    rw [sub_zero, Real.norm_of_nonneg (hd n)]; linarith [hN n hnN]

/-- In a Banach space, AQ-order at least `p` implies convergence with R-order at least `p`. -/
theorem HasAQOrderAtLeast.exists_tendsto_and_hasROrderAtLeast {x : ℕ → E} {p : ℝ}
    (hx : HasAQOrderAtLeast x p) :
    ∃ xStar : E, Tendsto x atTop (𝓝 xStar) ∧ HasROrderAtLeast x xStar p :=
  hasAROrderAtLeast_iff_exists_tendsto_and_hasROrderAtLeast.mp hx.hasAROrderAtLeast
end CompleteOrders

/-- Scalar separation witness `n ↦ if Even n then (1 / 2) ^ (2 ^ n) else 0`. -/
noncomputable def aqOrderSeparationSeq (n : ℕ) : ℝ := if Even n then (1 / 2 : ℝ) ^ (2 ^ n) else 0
theorem aqOrderSeparationSeq_def (n : ℕ) :
    aqOrderSeparationSeq n = if Even n then (1 / 2 : ℝ) ^ (2 ^ n) else 0 := rfl
@[simp, grind =]
theorem aqOrderSeparationSeq_apply (n : ℕ) :
    aqOrderSeparationSeq n = if Even n then (1 / 2 : ℝ) ^ (2 ^ n) else 0 := rfl
private lemma tendsto_half_pow_two_pow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (2 ^ n)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).comp
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

/-- `aqOrderSeparationSeq` converges to `0`. -/
theorem tendsto_aqOrderSeparationSeq : Tendsto aqOrderSeparationSeq atTop (𝓝 0) := by
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) tendsto_half_pow_two_pow
  · simp only [aqOrderSeparationSeq_apply]; split_ifs <;> positivity
  · simp only [aqOrderSeparationSeq_apply]; split_ifs <;> [exact le_refl _; positivity]

/-- `aqOrderSeparationSeq` satisfies `HasAQOrderAtLeast aqOrderSeparationSeq 2`. -/
theorem hasAQOrderAtLeast_aqOrderSeparationSeq : HasAQOrderAtLeast aqOrderSeparationSeq 2 := by
  let d : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (2 ^ n)
  have hd_pos : ∀ n, 0 < d n := fun n ↦ pow_pos (by norm_num) (2 ^ n)
  have hdQ : HasQOrderAtLeast d 0 2 := by
    refine ⟨by norm_num, tendsto_half_pow_two_pow, 1, zero_lt_one, by norm_num,
      Eventually.of_forall fun n ↦ ?_⟩
    have hpow : d (n + 1) = (d n) ^ (2 : ℝ) := by rw [Real.rpow_two]; simp [d, pow_succ, pow_mul]
    simp [Real.norm_of_nonneg (hd_pos _).le, hpow]
  refine ⟨d, 2, zero_lt_two, fun n ↦ (hd_pos n).le, hdQ, fun n ↦ ?_⟩
  have hle : ∀ k, |aqOrderSeparationSeq k| ≤ d k := fun k ↦ by
    rw [aqOrderSeparationSeq_apply]; split_ifs <;>
      [rw [abs_of_pos (hd_pos k)]; (rw [abs_zero]; exact (hd_pos k).le)]
  have hdec : d (n + 1) ≤ d n := by
    rw [show d (n + 1) = d n * d n by simp [d, pow_succ, pow_mul]]
    exact mul_le_of_le_one_right (hd_pos n).le (pow_le_one₀ (by norm_num) (by norm_num))
  have htri : ‖aqOrderSeparationSeq (n + 1) - aqOrderSeparationSeq n‖ ≤
      |aqOrderSeparationSeq (n + 1)| + |aqOrderSeparationSeq n| := by
    simpa [Real.norm_eq_abs] using norm_sub_le (aqOrderSeparationSeq (n + 1))
      (aqOrderSeparationSeq n)
  linarith [hle (n + 1), hle n]

/-- `aqOrderSeparationSeq` does not satisfy `HasQOrderAtLeast aqOrderSeparationSeq 0 2`. -/
theorem not_hasQOrderAtLeast_aqOrderSeparationSeq :
    ¬ HasQOrderAtLeast aqOrderSeparationSeq 0 2 := by
  rintro ⟨_, _, K, _, _, hev⟩
  rcases eventually_atTop.mp hev with ⟨N, hN⟩
  have hstep := hN (2 * N + 1) (by omega)
  have hx_odd : aqOrderSeparationSeq (2 * N + 1) = 0 := by simp [aqOrderSeparationSeq]
  have hx_even : 0 < aqOrderSeparationSeq (2 * N + 1 + 1) := by
    simp only [aqOrderSeparationSeq, show Even (2 * N + 1 + 1) from ⟨N + 1, by ring⟩, ↓reduceIte]
    positivity
  rw [sub_zero, sub_zero, hx_odd, norm_zero, Real.zero_rpow (by norm_num), mul_zero,
    Real.norm_of_nonneg hx_even.le] at hstep; linarith

/-- Explicit scalar witness separating adimensional Q-order from classic Q-order at order `2`. -/
theorem exists_hasAQOrderAtLeast_and_not_hasQOrderAtLeast :
    ∃ x : ℕ → ℝ, Tendsto x atTop (𝓝 0) ∧ HasAQOrderAtLeast x 2 ∧ ¬ HasQOrderAtLeast x 0 2 :=
  ⟨aqOrderSeparationSeq, tendsto_aqOrderSeparationSeq,
    hasAQOrderAtLeast_aqOrderSeparationSeq, not_hasQOrderAtLeast_aqOrderSeparationSeq⟩

/-! ### Part 2: Scalar Iterative Methods, Scale Equivariance, and Logarithmic Convexity -/
section ScalarMethods

/-- Independent domain-and-codomain rescaling `y ↦ k * f (y / c)` of a scalar function `f`. -/
noncomputable def rescaledFun (c k : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun y ↦ k * f (y / c)
theorem rescaledFun_def (c k : ℝ) (f : ℝ → ℝ) : rescaledFun c k f = fun y ↦ k * f (y / c) := rfl
@[simp, grind =]
theorem rescaledFun_apply (c k : ℝ) (f : ℝ → ℝ) (y : ℝ) : rescaledFun c k f y = k * f (y / c) := rfl
private lemma deriv_const_mul_any (k : ℝ) (g : ℝ → ℝ) (y : ℝ) :
    deriv (fun z ↦ k * g z) y = k * deriv g y := by
  by_cases hk : k = 0
  · subst hk; simp
  · by_cases hdg : DifferentiableAt ℝ g y
    · exact (hdg.hasDerivAt.const_mul k).deriv
    · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ k * g z) y := fun hd ↦ hdg <| by
        simpa [inv_mul_cancel_left₀ hk] using hd.const_mul k⁻¹
      rw [deriv_zero_of_not_differentiableAt hdg, deriv_zero_of_not_differentiableAt hnd, mul_zero]
private lemma deriv_comp_div_const {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (y : ℝ) :
    deriv (fun z ↦ f (z / c)) y = c⁻¹ * deriv f (y / c) := by
  by_cases hdf : DifferentiableAt ℝ f (y / c)
  · have h2 : HasDerivAt (fun z ↦ f (z / c)) (deriv f (y / c) * (1 / c)) y :=
      hdf.hasDerivAt.comp y ((hasDerivAt_id y).div_const c)
    rw [h2.deriv, one_div, mul_comm]
  · have hnd : ¬ DifferentiableAt ℝ (fun z ↦ f (z / c)) y := fun hd ↦ hdf <| by
      rw [← mul_div_cancel₀ y hc] at hd
      have hcomp := hd.comp (y / c) (differentiableAt_id.const_mul c)
      rwa [show ((fun z ↦ f (z / c)) ∘ fun w ↦ c * w) = f from
        funext fun w ↦ congrArg f (mul_div_cancel_left₀ w hc)] at hcomp
    rw [deriv_zero_of_not_differentiableAt hdf, deriv_zero_of_not_differentiableAt hnd, mul_zero]

/-- Derivative of `rescaledFun c k f` for any nonzero domain scale `c`. -/
theorem deriv_rescaledFun {c : ℝ} (hc : c ≠ 0) (k : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    deriv (rescaledFun c k f) y = (k / c) * deriv f (y / c) := by
  change deriv (fun z ↦ k * f (z / c)) y = (k / c) * deriv f (y / c)
  rw [deriv_const_mul_any, deriv_comp_div_const hc]; ring

/-- Derivative of `rescaledFun c k f` at `c * x`. -/
theorem deriv_rescaledFun_mul {c : ℝ} (hc : c ≠ 0) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (rescaledFun c k f) (c * x) = (k / c) * deriv f x := by
  rw [deriv_rescaledFun hc, mul_div_cancel_left₀ x hc]

/-- Second derivative of `rescaledFun c k f` at `c * x`. -/
theorem deriv_deriv_rescaledFun_mul {c : ℝ} (hc : c ≠ 0) (k : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    deriv (deriv (rescaledFun c k f)) (c * x) = (k / c ^ 2) * deriv (deriv f) x := by
  rw [show deriv (rescaledFun c k f) = rescaledFun c (k / c) (deriv f) from
    funext (deriv_rescaledFun hc k f), deriv_rescaledFun_mul hc, div_div, sq]

/-- First-order scalar divided difference `f[x, y]`. -/
noncomputable def scalarDividedDiff (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x = y then deriv f x else (f y - f x) / (y - x)
theorem scalarDividedDiff_def (f : ℝ → ℝ) (x y : ℝ) :
    scalarDividedDiff f x y = if x = y then deriv f x else (f y - f x) / (y - x) := rfl
@[simp, grind =]
theorem scalarDividedDiff_self (f : ℝ → ℝ) (x : ℝ) : scalarDividedDiff f x x = deriv f x := by
  simp [scalarDividedDiff]
@[grind =]
theorem scalarDividedDiff_of_ne (f : ℝ → ℝ) {x y : ℝ} (hxy : x ≠ y) :
    scalarDividedDiff f x y = (f y - f x) / (y - x) := by simp [scalarDividedDiff, hxy]

/-- Symmetry of the scalar divided difference: `f[x, y] = f[y, x]`. -/
theorem scalarDividedDiff_comm (f : ℝ → ℝ) (x y : ℝ) :
    scalarDividedDiff f x y = scalarDividedDiff f y x := by
  by_cases hxy : x = y
  · subst hxy; rfl
  · rw [scalarDividedDiff_of_ne f hxy, scalarDividedDiff_of_ne f (Ne.symm hxy),
      show x - y = -(y - x) by ring, show f x - f y = -(f y - f x) by ring, neg_div_neg_eq]

/-- Interpolatory identity `f[x, y] * (x - y) = f x - f y`. -/
theorem scalarDividedDiff_mul_sub (f : ℝ → ℝ) (x y : ℝ) :
    scalarDividedDiff f x y * (x - y) = f x - f y := by
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [scalarDividedDiff_of_ne f hxy]
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    rw [show (f y - f x) / (y - x) * (x - y) = -((f y - f x) / (y - x) * (y - x)) by ring,
      div_mul_cancel₀ _ hyx]; ring

/-- Scale transformation law for scalar divided differences under `rescaledFun c k f`. -/
theorem scalarDividedDiff_rescaledFun {c : ℝ} (hc : c ≠ 0) (k : ℝ) (f : ℝ → ℝ) (x y : ℝ) :
    scalarDividedDiff (rescaledFun c k f) (c * x) (c * y) = (k / c) * scalarDividedDiff f x y := by
  by_cases hxy : x = y
  · subst hxy; simp [deriv_rescaledFun_mul hc]
  · have hcxy : c * x ≠ c * y := (mul_right_injective₀ hc).ne hxy
    have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    rw [scalarDividedDiff_of_ne _ hcxy, scalarDividedDiff_of_ne f hxy]
    simp only [rescaledFun_apply, mul_div_cancel_left₀ _ hc]; field_simp

/-- Second-derivative Lagrange remainder formula for `scalarDividedDiff` on `C^2` functions. -/
theorem exists_mem_uIoo_scalarDividedDiff_eq {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {x y : ℝ}
    (hxy : x ≠ y) :
    ∃ ξ ∈ Set.uIoo x y,
      scalarDividedDiff f x y = deriv f x + (deriv (deriv f) ξ / 2) * (y - x) := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf2 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  let C : ℝ := (f y - f x - deriv f x * (y - x)) / (y - x) ^ 2
  let g : ℝ → ℝ := fun t ↦ f y - f t - deriv f t * (y - t) - C * (y - t) ^ 2
  let g' : ℝ → ℝ := fun t ↦ (2 * C - deriv (deriv f) t) * (y - t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have h_yt : HasDerivAt (fun s ↦ y - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub y
    have h_all : HasDerivAt g _ t :=
      (((hf1 t).hasDerivAt.const_sub (f y)).sub ((hf2 t).hasDerivAt.mul h_yt)).sub
        ((h_yt.pow 2).const_mul C)
    convert h_all using 1; dsimp [g']; ring
  have hg_cont : ContinuousOn g (Icc (min x y) (max x y)) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hg_deriv t).continuousAt).continuousOn
  have hgx : g x = 0 := by dsimp [g, C]; field_simp; ring
  have hgy : g y = 0 := by simp [g]
  have hgab : g (min x y) = g (max x y) := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt <;>
      [rw [min_eq_left hlt.le, max_eq_right hlt.le, hgx, hgy];
       rw [min_eq_right hgt.le, max_eq_left hgt.le, hgy, hgx]]
  obtain ⟨ξ, hξ_mem, hξ_zero⟩ :=
    exists_hasDerivAt_eq_zero (min_lt_max.mpr hxy) hg_cont hgab (fun t _ ↦ hg_deriv t)
  have hyξ : y - ξ ≠ 0 := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hξ_mem; linarith [hξ_mem.2]
    · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hξ_mem; linarith [hξ_mem.1]
  have hC_eq : C = deriv (deriv f) ξ / 2 := by
    linarith [(mul_eq_zero.mp hξ_zero).resolve_right hyξ]
  exact ⟨ξ, hξ_mem, by rw [scalarDividedDiff_of_ne f hxy, ← hC_eq]; dsimp [C]; field_simp; ring⟩

/-- Scalar Newton step `x - f x / deriv f x`. -/
noncomputable def scalarNewtonStep (f : ℝ → ℝ) (x : ℝ) : ℝ := x - f x / deriv f x
theorem scalarNewtonStep_def (f : ℝ → ℝ) (x : ℝ) : scalarNewtonStep f x = x - f x / deriv f x := rfl
@[simp, grind =]
theorem scalarNewtonStep_apply (f : ℝ → ℝ) (x : ℝ) :
    scalarNewtonStep f x = x - f x / deriv f x := rfl

/-- Scalar secant step `x - (scalarDividedDiff f xPrev x)⁻¹ * f x`. -/
noncomputable def scalarSecantStep (f : ℝ → ℝ) (xPrev x : ℝ) : ℝ :=
  x - (scalarDividedDiff f xPrev x)⁻¹ * f x
theorem scalarSecantStep_def (f : ℝ → ℝ) (xPrev x : ℝ) :
    scalarSecantStep f xPrev x = x - (scalarDividedDiff f xPrev x)⁻¹ * f x := rfl
@[simp, grind =]
theorem scalarSecantStep_apply (f : ℝ → ℝ) (xPrev x : ℝ) :
    scalarSecantStep f xPrev x = x - (scalarDividedDiff f xPrev x)⁻¹ * f x := rfl

/-- Scalar Steffensen step `x - (scalarDividedDiff f (x + f x) x)⁻¹ * f x`. -/
noncomputable def scalarSteffensenStep (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - (scalarDividedDiff f (x + f x) x)⁻¹ * f x
theorem scalarSteffensenStep_def (f : ℝ → ℝ) (x : ℝ) :
    scalarSteffensenStep f x = x - (scalarDividedDiff f (x + f x) x)⁻¹ * f x := rfl
@[simp, grind =]
theorem scalarSteffensenStep_apply (f : ℝ → ℝ) (x : ℝ) :
    scalarSteffensenStep f x = x - (scalarDividedDiff f (x + f x) x)⁻¹ * f x := rfl

/-- Iterates `(scalarSteffensenStep f)^[n] x₀` of the scalar Steffensen method. -/
noncomputable def scalarSteffensenIter (f : ℝ → ℝ) (x₀ : ℝ) : ℕ → ℝ :=
  fun n ↦ (scalarSteffensenStep f)^[n] x₀
theorem scalarSteffensenIter_def (f : ℝ → ℝ) (x₀ : ℝ) :
    scalarSteffensenIter f x₀ = fun n ↦ (scalarSteffensenStep f)^[n] x₀ := rfl
@[simp, grind =]
theorem scalarSteffensenIter_apply (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    scalarSteffensenIter f x₀ n = (scalarSteffensenStep f)^[n] x₀ := rfl

/-- Damped derivative-normalized Steffensen step using node `x + lam * f x / deriv f x₀`. -/
noncomputable def dampedSteffensenStep (lam : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ) : ℝ :=
  x - (scalarDividedDiff f x (x + lam * f x / deriv f x₀))⁻¹ * f x
theorem dampedSteffensenStep_def (lam : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ) :
    dampedSteffensenStep lam f x₀ x =
      x - (scalarDividedDiff f x (x + lam * f x / deriv f x₀))⁻¹ * f x := rfl
@[simp, grind =]
theorem dampedSteffensenStep_apply (lam : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ) :
    dampedSteffensenStep lam f x₀ x =
      x - (scalarDividedDiff f x (x + lam * f x / deriv f x₀))⁻¹ * f x := rfl

/-- Scale equivariance of the scalar Newton step. -/
theorem scalarNewtonStep_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    scalarNewtonStep (rescaledFun c k f) (c * x) = c * scalarNewtonStep f x := by
  simp only [scalarNewtonStep_apply, rescaledFun_apply, deriv_rescaledFun_mul hc,
    mul_div_cancel_left₀ x hc]
  by_cases hdf : deriv f x = 0 <;> [simp [hdf]; field_simp]

/-- Scale equivariance of the scalar secant step. -/
theorem scalarSecantStep_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ)
    (xPrev x : ℝ) :
    scalarSecantStep (rescaledFun c k f) (c * xPrev) (c * x) = c * scalarSecantStep f xPrev x := by
  simp only [scalarSecantStep_apply, scalarDividedDiff_rescaledFun hc, rescaledFun_apply,
    mul_div_cancel_left₀ x hc]
  by_cases hD : scalarDividedDiff f xPrev x = 0 <;> [simp [hD]; field_simp]

/-- Scale equivariance of the damped derivative-normalized Steffensen step. -/
theorem dampedSteffensenStep_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (lam : ℝ)
    (f : ℝ → ℝ) (x₀ x : ℝ) :
    dampedSteffensenStep lam (rescaledFun c k f) (c * x₀) (c * x) =
      c * dampedSteffensenStep lam f x₀ x := by
  have hnode : c * x + lam * rescaledFun c k f (c * x) / deriv (rescaledFun c k f) (c * x₀) =
      c * (x + lam * f x / deriv f x₀) := by
    simp only [rescaledFun_apply, deriv_rescaledFun_mul hc, mul_div_cancel_left₀ x hc]
    by_cases hdf₀ : deriv f x₀ = 0 <;> [simp [hdf₀]; field_simp]
  rw [dampedSteffensenStep_apply, dampedSteffensenStep_apply, hnode,
    scalarDividedDiff_rescaledFun hc, rescaledFun_apply, mul_div_cancel_left₀ x hc]
  by_cases hD : scalarDividedDiff f x (x + lam * f x / deriv f x₀) = 0 <;> [simp [hD]; field_simp]

/-- Explicit counterexample showing `scalarSteffensenStep` is not scale equivariant. -/
theorem exists_scalarSteffensenStep_rescaledFun_ne :
    ∃ (c k : ℝ) (f : ℝ → ℝ) (x : ℝ), c ≠ 0 ∧ k ≠ 0 ∧
      scalarSteffensenStep (rescaledFun c k f) (c * x) ≠ c * scalarSteffensenStep f x := by
  refine ⟨2, 1, fun z ↦ z ^ 2 - 1, 2, by norm_num, by norm_num, ?_⟩
  have h1 : (2 : ℝ) + ((2 : ℝ) ^ 2 - 1) ≠ 2 := by norm_num
  have h2 : (2 : ℝ) * 2 + rescaledFun 2 1 (fun z ↦ z ^ 2 - 1) (2 * 2) ≠ 2 * 2 := by
    simp [rescaledFun]; norm_num
  rw [scalarSteffensenStep_apply, scalarSteffensenStep_apply,
    scalarDividedDiff_of_ne _ h2, scalarDividedDiff_of_ne _ h1]
  simp only [rescaledFun_apply]; norm_num

/-- Scale equivariance (`[Δ] = [x]`) for a scalar increment operator `Δ`. -/
def IsScaleEquivariantDelta (Δ : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ ⦃c k : ℝ⦄, c ≠ 0 → k ≠ 0 → ∀ (f : ℝ → ℝ) (x : ℝ), Δ (rescaledFun c k f) (c * x) = c * Δ f x
theorem isScaleEquivariantDelta_def (Δ : (ℝ → ℝ) → ℝ → ℝ) :
    IsScaleEquivariantDelta Δ = (∀ ⦃c k : ℝ⦄, c ≠ 0 → k ≠ 0 → ∀ (f : ℝ → ℝ) (x : ℝ),
      Δ (rescaledFun c k f) (c * x) = c * Δ f x) := rfl
@[simp, grind =]
theorem isScaleEquivariantDelta_iff {Δ : (ℝ → ℝ) → ℝ → ℝ} :
    IsScaleEquivariantDelta Δ ↔ ∀ ⦃c k : ℝ⦄, c ≠ 0 → k ≠ 0 → ∀ (f : ℝ → ℝ) (x : ℝ),
      Δ (rescaledFun c k f) (c * x) = c * Δ f x := Iff.rfl

/-- Scale invariance (`[h] = [1]`) for a scalar factor functional `h`. -/
def IsScaleInvariantFactor (h : (ℝ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ ⦃c k : ℝ⦄, c ≠ 0 → k ≠ 0 → ∀ (f : ℝ → ℝ) (x : ℝ), h (rescaledFun c k f) (c * x) = h f x
theorem isScaleInvariantFactor_def (h : (ℝ → ℝ) → ℝ → ℝ) :
    IsScaleInvariantFactor h = (∀ ⦃c k : ℝ⦄, c ≠ 0 → k ≠ 0 → ∀ (f : ℝ → ℝ) (x : ℝ),
      h (rescaledFun c k f) (c * x) = h f x) := rfl
@[simp, grind =]
theorem isScaleInvariantFactor_iff {h : (ℝ → ℝ) → ℝ → ℝ} :
    IsScaleInvariantFactor h ↔ ∀ ⦃c k : ℝ⦄, c ≠ 0 → k ≠ 0 → ∀ (f : ℝ → ℝ) (x : ℝ),
      h (rescaledFun c k f) (c * x) = h f x := Iff.rfl

/-- Dimensionless Newton factor `-Δ f x * (deriv f x / f x)`. -/
noncomputable def newtonFactor (Δ : (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  -Δ f x * (deriv f x / f x)
theorem newtonFactor_def (Δ : (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    newtonFactor Δ f x = -Δ f x * (deriv f x / f x) := rfl
@[simp, grind =]
theorem newtonFactor_apply (Δ : (ℝ → ℝ) → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    newtonFactor Δ f x = -Δ f x * (deriv f x / f x) := rfl

/-- Canonical factorization `Δ f x = -newtonFactor Δ f x * (f x / deriv f x)`. -/
theorem eq_neg_newtonFactor_mul_div (Δ : (ℝ → ℝ) → ℝ → ℝ) {f : ℝ → ℝ} {x : ℝ}
    (hf : f x ≠ 0) (hdf : deriv f x ≠ 0) :
    Δ f x = -newtonFactor Δ f x * (f x / deriv f x) := by rw [newtonFactor_apply]; field_simp

/-- Scale equivariance of `Δ` implies scale invariance (`[h] = [1]`) of `newtonFactor Δ`. -/
theorem IsScaleEquivariantDelta.isScaleInvariantFactor_newtonFactor {Δ : (ℝ → ℝ) → ℝ → ℝ}
    (hΔ : IsScaleEquivariantDelta Δ) : IsScaleInvariantFactor (newtonFactor Δ) := by
  intro c k hc hk f x
  simp only [newtonFactor_apply, hΔ hc hk f x, deriv_rescaledFun_mul hc, rescaledFun_apply,
    mul_div_cancel_left₀ x hc]
  by_cases hfx : f x = 0 <;> [simp [hfx]; field_simp]

/-- Multiplying the Newton step by any scale-invariant factor produces a scale-equivariant `Δ`. -/
theorem IsScaleInvariantFactor.isScaleEquivariantDelta_neg_mul_div {h : (ℝ → ℝ) → ℝ → ℝ}
    (hh : IsScaleInvariantFactor h) :
    IsScaleEquivariantDelta (fun f x ↦ -h f x * (f x / deriv f x)) := by
  intro c k hc hk f x
  simp only [hh hc hk f x, rescaledFun_apply, deriv_rescaledFun_mul hc, mul_div_cancel_left₀ x hc]
  by_cases hdf : deriv f x = 0 <;> [simp [hdf]; field_simp]

/-- Steffensen's increment `x ↦ scalarSteffensenStep f x - x` is not scale equivariant. -/
theorem not_isScaleEquivariantDelta_scalarSteffensen :
    ¬ IsScaleEquivariantDelta (fun f x ↦ scalarSteffensenStep f x - x) := by
  intro hΔ
  obtain ⟨c, k, f, x, hc, hk, hne⟩ := exists_scalarSteffensenStep_rescaledFun_ne
  exact hne (by linarith [hΔ hc hk f x])

/-- Degree of logarithmic convexity `L_f(x) = f''(x) * f(x) / f'(x) ^ 2`. -/
noncomputable def logConvexityDeg (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (deriv f) x * f x / (deriv f x) ^ 2
theorem logConvexityDeg_def (f : ℝ → ℝ) (x : ℝ) :
    logConvexityDeg f x = deriv (deriv f) x * f x / (deriv f x) ^ 2 := rfl
@[simp, grind =]
theorem logConvexityDeg_apply (f : ℝ → ℝ) (x : ℝ) :
    logConvexityDeg f x = deriv (deriv f) x * f x / (deriv f x) ^ 2 := rfl

/-- Quotient-derivative identity `(f / f')'(x) = 1 - L_f(x)` (`HasDerivAt` version). -/
theorem hasDerivAt_div_deriv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hdf : DifferentiableAt ℝ (deriv f) x) (hne : deriv f x ≠ 0) :
    HasDerivAt (fun z ↦ f z / deriv f z) (1 - logConvexityDeg f x) x := by
  have hd : HasDerivAt (fun z ↦ f z / deriv f z) _ x := hf.hasDerivAt.div hdf.hasDerivAt hne
  convert hd using 1; rw [logConvexityDeg_apply]; field_simp

/-- Quotient-derivative identity `deriv (fun z ↦ f z / deriv f z) x = 1 - logConvexityDeg f x`. -/
theorem deriv_div_deriv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hdf : DifferentiableAt ℝ (deriv f) x) (hne : deriv f x ≠ 0) :
    deriv (fun z ↦ f z / deriv f z) x = 1 - logConvexityDeg f x :=
  (hasDerivAt_div_deriv hf hdf hne).deriv

/-- Exact scale invariance of `logConvexityDeg`. -/
theorem logConvexityDeg_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ) (x : ℝ) :
    logConvexityDeg (rescaledFun c k f) (c * x) = logConvexityDeg f x := by
  simp only [logConvexityDeg_apply, deriv_deriv_rescaledFun_mul hc, rescaledFun_apply,
    deriv_rescaledFun_mul hc, mul_div_cancel_left₀ x hc]
  by_cases hdf : deriv f x = 0 <;> [simp [hdf]; field_simp]

/-- Iterative map `x - h (logConvexityDeg f x) * (f x / deriv f x)`. -/
noncomputable def logConvexityStep (h : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - h (logConvexityDeg f x) * (f x / deriv f x)
theorem logConvexityStep_def (h : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    logConvexityStep h f x = x - h (logConvexityDeg f x) * (f x / deriv f x) := rfl
@[simp, grind =]
theorem logConvexityStep_apply (h : ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    logConvexityStep h f x = x - h (logConvexityDeg f x) * (f x / deriv f x) := rfl

/-- Scale equivariance of `logConvexityStep h`. -/
theorem logConvexityStep_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (h : ℝ → ℝ)
    (f : ℝ → ℝ) (x : ℝ) :
    logConvexityStep h (rescaledFun c k f) (c * x) = c * logConvexityStep h f x := by
  simp only [logConvexityStep_apply, logConvexityDeg_rescaledFun hc hk, rescaledFun_apply,
    deriv_rescaledFun_mul hc, mul_div_cancel_left₀ x hc]
  by_cases hdf : deriv f x = 0 <;> [simp [hdf]; field_simp]

/-- Any root `xStar` of `f` (`f xStar = 0`) is a fixed point of `logConvexityStep h f`. -/
theorem logConvexityStep_of_root (h : ℝ → ℝ) {f : ℝ → ℝ} {xStar : ℝ} (hroot : f xStar = 0) :
    logConvexityStep h f xStar = xStar := by simp [logConvexityStep_apply, hroot]

private lemma contDiffAt_logConvexityDeg {f : ℝ → ℝ} {x : ℝ} {m : ℕ}
    (hf : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) f x) (hne : deriv f x ≠ 0) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (logConvexityDeg f) x := by
  have hf1 : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (deriv f) x :=
    hf.derivWithin (by exact_mod_cast le_refl (m + 2))
  exact ((hf1.derivWithin (by exact_mod_cast le_refl (m + 1))).mul
    (hf.of_le (by exact_mod_cast Nat.le_add_right m 2))).div
    ((hf1.of_le (by exact_mod_cast Nat.le_succ m)).pow 2) (pow_ne_zero 2 hne)

/-- At a simple root `xStar` of a `C^3` function `f`, `logConvexityStep h f` has derivative
`1 - h 0` at `xStar`. -/
theorem hasDerivAt_logConvexityStep_of_root {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hh : DifferentiableAt ℝ h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) :
    HasDerivAt (logConvexityStep h f) (1 - h 0) xStar := by
  have hL_cd : ContDiffAt ℝ 1 (logConvexityDeg f) xStar :=
    contDiffAt_logConvexityDeg (m := 1) hf hne
  have hL0 : logConvexityDeg f xStar = 0 := by simp [logConvexityDeg_apply, hroot]
  have hh' : HasDerivAt h (deriv h 0) (logConvexityDeg f xStar) := by rw [hL0]; exact hh.hasDerivAt
  have hhL := hh'.comp xStar (hL_cd.differentiableAt (by simp)).hasDerivAt
  have hu : HasDerivAt (fun x ↦ f x / deriv f x) 1 xStar := by
    have h1 := hasDerivAt_div_deriv (hf.differentiableAt (by norm_num))
      ((hf.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)) hne
    rwa [hL0, sub_zero] at h1
  have hG : HasDerivAt (logConvexityStep h f) _ xStar := (hasDerivAt_id xStar).sub (hhL.mul hu)
  convert hG using 1; dsimp only [Function.comp_apply]; rw [hL0, hroot]; ring

/-- Derivative formula `deriv (logConvexityStep h f) xStar = 1 - h 0` at a simple root. -/
theorem deriv_logConvexityStep_of_root {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hh : DifferentiableAt ℝ h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) : deriv (logConvexityStep h f) xStar = 1 - h 0 :=
  (hasDerivAt_logConvexityStep_of_root hf hh hroot hne).deriv

/-- At a simple root `xStar`, `deriv (logConvexityStep h f) xStar = 0` iff `h 0 = 1`. -/
theorem deriv_logConvexityStep_eq_zero_iff {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hh : DifferentiableAt ℝ h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) : deriv (logConvexityStep h f) xStar = 0 ↔ h 0 = 1 := by
  rw [deriv_logConvexityStep_of_root hf hh hroot hne]; constructor <;> intro h1 <;> linarith

private lemma isBigO_sub_of_differentiableAt {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : DifferentiableAt ℝ g x₀) (h0 : g x₀ = 0) : g =O[𝓝 x₀] (fun x ↦ x - x₀) := by
  have h := hg.isBigO_sub; rw [h0] at h; simpa only [sub_zero] using h

private lemma continuousAt_deriv_of_contDiffAt {g : ℝ → ℝ} {x₀ : ℝ}
    (hg : ContDiffAt ℝ 1 g x₀) : ContinuousAt (deriv g) x₀ := by
  rcases Metric.eventually_nhds_iff.mp (hg.eventually (by simp)) with ⟨r, hr0, hr⟩
  have hcd_on : ContDiffOn ℝ 1 g (Metric.ball x₀ r) := fun _ hy ↦ (hr hy).contDiffWithinAt
  exact (hcd_on.continuousOn_deriv_of_isOpen Metric.isOpen_ball (le_refl 1)).continuousAt
    (Metric.ball_mem_nhds x₀ hr0)

private lemma exists_abs_sub_le_mul_pow_of_deriv_isBigO {g : ℝ → ℝ} {x₀ : ℝ} {m : ℕ}
    (hdiff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ g x)
    (hbigO : deriv g =O[𝓝 x₀] fun x ↦ (x - x₀) ^ m) :
    ∃ δ > 0, ∃ K > 0, ∀ x, |x - x₀| < δ → |g x - g x₀| ≤ K * |x - x₀| ^ (m + 1) := by
  obtain ⟨C, hC0, hC⟩ := hbigO.exists_pos
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp (hdiff.and hC.bound)
  refine ⟨δ, hδ0, C, hC0, fun x hx ↦ ?_⟩
  have hmem : ∀ z ∈ uIcc x₀ x, |z - x₀| < δ := fun z hz ↦ (abs_sub_left_of_mem_uIcc hz).trans_lt hx
  have hd_on : ∀ z ∈ uIcc x₀ x, HasDerivWithinAt g (deriv g z) (uIcc x₀ x) z := fun z hz ↦
    (hδ (by simpa [Real.dist_eq] using hmem z hz)).1.hasDerivAt.hasDerivWithinAt
  have hb_on : ∀ z ∈ uIcc x₀ x, ‖deriv g z‖ ≤ C * |x - x₀| ^ m := fun z hz ↦ by
    have hz_bound := (hδ (by simpa [Real.dist_eq] using hmem z hz)).2
    simp only [Real.norm_eq_abs, abs_pow] at hz_bound ⊢
    exact hz_bound.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sub_left_of_mem_uIcc hz) m) hC0.le)
  simpa only [Real.norm_eq_abs, pow_succ, mul_assoc] using
    (convex_uIcc x₀ x).norm_image_sub_le_of_norm_hasDerivWithin_le
      hd_on hb_on left_mem_uIcc right_mem_uIcc

private lemma isBigO_mul_of_continuousAt_left {a b c : ℝ → ℝ} {x₀ : ℝ}
    (ha : ContinuousAt a x₀) (hb : b =O[𝓝 x₀] c) : (fun x ↦ a x * b x) =O[𝓝 x₀] c :=
  ((ha.isBigO_one ℝ).mul hb).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ one_mul _)

private lemma isBigO_mul_of_continuousAt_right {a b c : ℝ → ℝ} {x₀ : ℝ}
    (hb : b =O[𝓝 x₀] c) (ha : ContinuousAt a x₀) : (fun x ↦ b x * a x) =O[𝓝 x₀] c :=
  (hb.mul (ha.isBigO_one ℝ)).congr' EventuallyEq.rfl (Eventually.of_forall fun _ ↦ mul_one _)

private lemma exists_local_hasQOrderAtLeast_of_pow_bound {G : ℝ → ℝ} {xStar : ℝ} {m : ℕ}
    (hm : 2 ≤ m) {δ K : ℝ} (hδ : 0 < δ) (hK : 0 < K)
    (hbound : ∀ x, |x - xStar| < δ → |G x - xStar| ≤ K * |x - xStar| ^ m) :
    ∃ r > 0, ∀ x₀, |x₀ - xStar| < r → HasQOrderAtLeast (fun n ↦ G^[n] x₀) xStar (m : ℝ) := by
  let r : ℝ := min (δ / 2) (min 1 (1 / (2 * K)))
  refine ⟨r, by dsimp [r]; positivity, fun x₀ hx₀ ↦ ?_⟩
  have hr_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr_1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_K : r ≤ 1 / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
  have hstep_half : ∀ y, |y - xStar| < r → |G y - xStar| ≤ (1 / 2) * |y - xStar| := fun y hy ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : K * |y - xStar| ^ k ≤ K * 1 :=
      mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) (hy.le.trans hr_1)) hK.le
    calc
      |G y - xStar| ≤ K * |y - xStar| ^ (2 + k) := hbound y (hy.trans hr_δ)
      _ = K * |y - xStar| ^ k * |y - xStar| * |y - xStar| := by rw [add_comm 2 k, pow_add, sq]; ring
      _ ≤ (K * 1) * (1 / (2 * K)) * |y - xStar| := mul_le_mul_of_nonneg_right
          (mul_le_mul h1 (hy.le.trans hr_K) (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = (1 / 2) * |y - xStar| := by field_simp
  have hiter : ∀ n : ℕ, |G^[n] x₀ - xStar| ≤ (1 / 2 : ℝ) ^ n * |x₀ - xStar| ∧
      |G^[n] x₀ - xStar| < r := fun n ↦ by
    induction n with
    | zero => simpa using hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have h2 : |G (G^[n] x₀) - xStar| ≤ (1 / 2 : ℝ) ^ (n + 1) * |x₀ - xStar| :=
        (hstep_half _ ih.2).trans <| (mul_le_mul_of_nonneg_left ih.1 (by norm_num)).trans_eq
          (by rw [pow_succ']; ring)
      refine ⟨h2, h2.trans_lt <| (mul_le_mul_of_nonneg_right
        (pow_le_one₀ (by norm_num) (by norm_num)) (abs_nonneg _)).trans_lt (by simpa using hx₀)⟩
  have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * |x₀ - xStar|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const |x₀ - xStar|
  have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le one_lt_two hm)
  refine ⟨hm1.le, tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ by rw [Real.norm_eq_abs]; exact (hiter n).1) h0, K, hK, fun hp1 ↦ absurd hp1 hm1.ne',
    Eventually.of_forall fun n ↦ ?_⟩
  dsimp only
  rw [Function.iterate_succ_apply', Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast]
  exact hbound _ ((hiter n).2.trans hr_δ)

private lemma eventually_deriv_logConvexityStep {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hh : ContDiffAt ℝ 2 h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) :
    ∀ᶠ x in 𝓝 xStar, DifferentiableAt ℝ (logConvexityStep h f) x ∧
      deriv (logConvexityStep h f) x =
        1 - deriv h (logConvexityDeg f x) * deriv (logConvexityDeg f) x * (f x / deriv f x) -
          h (logConvexityDeg f x) * (1 - logConvexityDeg f x) := by
  have hL0 : logConvexityDeg f xStar = 0 := by simp [logConvexityDeg_apply, hroot]
  have hL_cd : ContDiffAt ℝ 1 (logConvexityDeg f) xStar :=
    contDiffAt_logConvexityDeg (m := 1) hf hne
  have hh_ev : ∀ᶠ w in 𝓝 (logConvexityDeg f xStar), ContDiffAt ℝ 2 h w := by
    rw [hL0]; exact hh.eventually (by simp)
  filter_upwards [hf.eventually (by simp),
    (hf.derivWithin (m := 2) (by norm_num)).continuousAt.eventually_ne hne,
    hL_cd.continuousAt.eventually hh_ev] with x hfx hnex hhx
  have hLx_diff := (contDiffAt_logConvexityDeg (m := 1) hfx hnex).differentiableAt (by simp)
  have hhL := (hhx.differentiableAt (by norm_num)).hasDerivAt.comp x hLx_diff.hasDerivAt
  have hu := hasDerivAt_div_deriv (hfx.differentiableAt (by norm_num))
    ((hfx.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)) hnex
  have hG : HasDerivAt (logConvexityStep h f) _ x := (hasDerivAt_id x).sub (hhL.mul hu)
  refine ⟨hG.differentiableAt, ?_⟩
  rw [hG.deriv]; dsimp only [Function.comp_apply]; ring

/-- Local quadratic error bound `|logConvexityStep h f x - xStar| ≤ K * |x - xStar| ^ 2` near a
simple root `xStar` when `h 0 = 1`. -/
theorem exists_abs_logConvexityStep_sub_le_sq {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hh : ContDiffAt ℝ 2 h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) (hh0 : h 0 = 1) :
    ∃ δ > 0, ∃ K > 0, ∀ x, |x - xStar| < δ →
      |logConvexityStep h f x - xStar| ≤ K * |x - xStar| ^ 2 := by
  have hL0 : logConvexityDeg f xStar = 0 := by simp [logConvexityDeg_apply, hroot]
  have hL_cd : ContDiffAt ℝ 1 (logConvexityDeg f) xStar :=
    contDiffAt_logConvexityDeg (m := 1) hf hne
  have hL_bigO := isBigO_sub_of_differentiableAt (hL_cd.differentiableAt (by simp)) hL0
  have hu_bigO : (fun x ↦ f x / deriv f x) =O[𝓝 xStar] (· - xStar) :=
    isBigO_sub_of_differentiableAt ((hf.differentiableAt (by norm_num)).div
      ((hf.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)) hne)
      (by simp [hroot])
  have hh_sub0 : (fun w ↦ h w - 1) =O[𝓝 0] (fun w ↦ w) := by
    simpa only [sub_zero] using isBigO_sub_of_differentiableAt (g := fun w ↦ h w - 1)
      ((hh.differentiableAt (by norm_num)).sub_const 1) (by simp [hh0])
  have hh_bigO : (fun x ↦ h (logConvexityDeg f x) - 1) =O[𝓝 xStar] (· - xStar) :=
    (hh_sub0.comp_tendsto (by rw [← hL0]; exact hL_cd.continuousAt.tendsto)).trans hL_bigO
  have hh1 : ContDiffAt ℝ 1 (deriv h) (logConvexityDeg f xStar) := by
    rw [hL0]; exact hh.derivWithin (by norm_num)
  have hterm1 := isBigO_mul_of_continuousAt_left
    ((hh1.continuousAt.comp hL_cd.continuousAt).mul (continuousAt_deriv_of_contDiffAt hL_cd))
    hu_bigO
  have hterm2 := isBigO_mul_of_continuousAt_right hh_bigO
    ((continuousAt_const (y := (1 : ℝ))).sub hL_cd.continuousAt)
  have hev := eventually_deriv_logConvexityStep hf hh hroot hne
  have hG'_bigO : deriv (logConvexityStep h f) =O[𝓝 xStar] fun x ↦ (x - xStar) ^ 1 :=
    IsBigO.congr' ((hL_bigO.sub hterm1).sub hterm2)
      (hev.mono fun x hx ↦ by
        rw [hx.2]; dsimp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]; ring)
      (Eventually.of_forall fun _ ↦ (pow_one _).symm)
  obtain ⟨δ, hδ, K, hK, hb⟩ := exists_abs_sub_le_mul_pow_of_deriv_isBigO (m := 1)
    (hev.mono fun _ hx ↦ hx.1) hG'_bigO
  exact ⟨δ, hδ, K, hK, fun x hx ↦ by
    have hbx := hb x hx; rwa [logConvexityStep_of_root h hroot] at hbx⟩

/-- When `h 0 = 1`, iterates of `logConvexityStep h f` initialized close to `xStar` converge with
Q-order at least `2`. -/
theorem exists_hasQOrderAtLeast_two_logConvexityStep {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hh : ContDiffAt ℝ 2 h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) (hh0 : h 0 = 1) :
    ∃ δ > 0, ∀ x₀, |x₀ - xStar| < δ →
      HasQOrderAtLeast (fun n ↦ (logConvexityStep h f)^[n] x₀) xStar 2 := by
  obtain ⟨δ, hδ, K, hK, hb⟩ := exists_abs_logConvexityStep_sub_le_sq hf hh hroot hne hh0
  simpa using exists_local_hasQOrderAtLeast_of_pow_bound (le_refl 2) hδ hK hb

private lemma eventually_deriv_logConvexityDeg {f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 4 f xStar) (hne : deriv f xStar ≠ 0) :
    ∀ᶠ x in 𝓝 xStar, deriv f x ≠ 0 ∧ deriv (logConvexityDeg f) x =
      deriv (fun z ↦ deriv (deriv f) z / (deriv f z) ^ 2) x * f x +
        deriv (deriv f) x / deriv f x := by
  let A : ℝ → ℝ := fun z ↦ deriv (deriv f) z / (deriv f z) ^ 2
  have hA_cd2 : ContDiffAt ℝ 2 A xStar :=
    ((hf.derivWithin (m := 3) (by norm_num)).derivWithin (m := 2) (by norm_num)).div
      (((hf.derivWithin (m := 3) (by norm_num)).of_le (by norm_num)).pow 2) (pow_ne_zero 2 hne)
  filter_upwards [hf.eventually (by simp), hA_cd2.eventually (by simp),
    (hf.derivWithin (m := 3) (by norm_num)).continuousAt.eventually_ne hne] with x hfx hAx hnex
  have heqL : logConvexityDeg f = A * f :=
    funext fun z ↦ by simp [logConvexityDeg_apply, A, div_mul_eq_mul_div]
  refine ⟨hnex, ?_⟩
  rw [heqL, ((hAx.differentiableAt (by norm_num)).hasDerivAt.mul
    (hfx.differentiableAt (by norm_num)).hasDerivAt).deriv]; dsimp [A]; field_simp

/-- Second derivative of `logConvexityStep h f` at a simple root `xStar` when `h 0 = 1`. -/
theorem deriv_deriv_logConvexityStep_of_root {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 4 f xStar) (hh : ContDiffAt ℝ 3 h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) (hh0 : h 0 = 1) :
    deriv (deriv (logConvexityStep h f)) xStar =
      (1 - 2 * deriv h 0) * (deriv (deriv f) xStar / deriv f xStar) := by
  have hL0 : logConvexityDeg f xStar = 0 := by simp [logConvexityDeg_apply, hroot]
  have hL_cd2 : ContDiffAt ℝ 2 (logConvexityDeg f) xStar :=
    contDiffAt_logConvexityDeg (m := 2) hf hne
  have hL_diff := hL_cd2.differentiableAt (by norm_num)
  have hL'_diff := (hL_cd2.derivWithin (m := 1) (by norm_num)).differentiableAt (by simp)
  have hL'_val : deriv (logConvexityDeg f) xStar = deriv (deriv f) xStar / deriv f xStar := by
    simpa [hroot] using (eventually_deriv_logConvexityDeg hf hne).self_of_nhds.2
  have hh'_diff : DifferentiableAt ℝ (deriv h) (logConvexityDeg f xStar) := by
    rw [hL0]; exact (hh.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hu_hd : HasDerivAt (fun x ↦ f x / deriv f x) 1 xStar := by
    have h1 := hasDerivAt_div_deriv (hf.differentiableAt (by norm_num))
      ((hf.derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)) hne
    rwa [hL0, sub_zero] at h1
  have hp1 : HasDerivAt
      (fun x ↦ deriv h (logConvexityDeg f x) * deriv (logConvexityDeg f) x * (f x / deriv f x))
      (deriv h 0 * deriv (logConvexityDeg f) xStar) xStar := by
    have h1 : HasDerivAt
        (fun x ↦ deriv h (logConvexityDeg f x) * deriv (logConvexityDeg f) x * (f x / deriv f x))
        _ xStar := ((hh'_diff.comp xStar hL_diff).mul hL'_diff).hasDerivAt.mul hu_hd
    convert h1 using 1; dsimp only [Pi.mul_apply, Function.comp_apply]; rw [hL0, hroot]; ring
  have hh_diff0 : DifferentiableAt ℝ h (logConvexityDeg f xStar) := by
    rw [hL0]; exact hh.differentiableAt (by norm_num)
  have hp2 : HasDerivAt (fun x ↦ h (logConvexityDeg f x) * (1 - logConvexityDeg f x))
      ((deriv h 0 - 1) * deriv (logConvexityDeg f) xStar) xStar := by
    have h2 : HasDerivAt (fun x ↦ h (logConvexityDeg f x) * (1 - logConvexityDeg f x)) _ xStar :=
      (hh_diff0.hasDerivAt.comp xStar hL_diff.hasDerivAt).mul (hL_diff.hasDerivAt.const_sub 1)
    convert h2 using 1; dsimp only [Function.comp_apply]; rw [hL0, hh0]; ring
  have hev := eventually_deriv_logConvexityStep (hf.of_le (by norm_num)) (hh.of_le (by norm_num))
    hroot hne
  have h_rhs : HasDerivAt
      (fun x ↦ 1 - deriv h (logConvexityDeg f x) * deriv (logConvexityDeg f) x *
        (f x / deriv f x) - h (logConvexityDeg f x) * (1 - logConvexityDeg f x))
      ((1 - 2 * deriv h 0) * (deriv (deriv f) xStar / deriv f xStar)) xStar := by
    have h3 : HasDerivAt
        (fun x ↦ 1 - deriv h (logConvexityDeg f x) * deriv (logConvexityDeg f) x *
          (f x / deriv f x) - h (logConvexityDeg f x) * (1 - logConvexityDeg f x)) _ xStar :=
      (hp1.const_sub (1 : ℝ)).sub hp2
    convert h3 using 1; rw [hL'_val]; ring
  exact (h_rhs.congr_of_eventuallyEq (hev.mono fun _ hx ↦ hx.2)).deriv

/-- When `h 0 = 1` and `deriv h 0 = 1 / 2`, `deriv (deriv (logConvexityStep h f)) xStar = 0`. -/
theorem deriv_deriv_logConvexityStep_eq_zero_of_deriv_eq_half {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 4 f xStar) (hh : ContDiffAt ℝ 3 h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) (hh0 : h 0 = 1) (hh1 : deriv h 0 = 1 / 2) :
    deriv (deriv (logConvexityStep h f)) xStar = 0 := by
  rw [deriv_deriv_logConvexityStep_of_root hf hh hroot hne hh0, hh1]; ring

/-- Local cubic error bound `|logConvexityStep h f x - xStar| ≤ K * |x - xStar| ^ 3` near a simple
root `xStar` when `h 0 = 1` and `deriv h 0 = 1 / 2`. -/
theorem exists_abs_logConvexityStep_sub_le_cube {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 4 f xStar) (hh : ContDiffAt ℝ 3 h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) (hh0 : h 0 = 1) (hh1 : deriv h 0 = 1 / 2) :
    ∃ δ > 0, ∃ K > 0, ∀ x, |x - xStar| < δ →
      |logConvexityStep h f x - xStar| ≤ K * |x - xStar| ^ 3 := by
  have hL0 : logConvexityDeg f xStar = 0 := by simp [logConvexityDeg_apply, hroot]
  have hL_cd2 : ContDiffAt ℝ 2 (logConvexityDeg f) xStar :=
    contDiffAt_logConvexityDeg (m := 2) hf hne
  have hL_bigO := isBigO_sub_of_differentiableAt (hL_cd2.differentiableAt (by norm_num)) hL0
  have hf_bigO := isBigO_sub_of_differentiableAt (hf.differentiableAt (by norm_num)) hroot
  have hu_bigO : (fun x ↦ f x / deriv f x) =O[𝓝 xStar] (· - xStar) :=
    isBigO_sub_of_differentiableAt ((hf.differentiableAt (by norm_num)).div
      ((hf.derivWithin (m := 3) (by norm_num)).differentiableAt (by norm_num)) hne)
      (by simp [hroot])
  let R : ℝ → ℝ := fun w ↦ h w - 1 - (1 / 2) * w
  have hh'_0 : (fun w ↦ deriv h w - 1 / 2) =O[𝓝 0] (fun w ↦ w) := by
    simpa only [sub_zero] using isBigO_sub_of_differentiableAt (g := fun w ↦ deriv h w - 1 / 2)
      (((hh.derivWithin (m := 2) (by norm_num)).differentiableAt (by norm_num)).sub_const _)
      (by simp [hh1])
  have hR_sq : R =O[𝓝 0] (fun w ↦ w ^ 2) := by
    have hR_ev : ∀ᶠ w in 𝓝 0, DifferentiableAt ℝ R w ∧ deriv R w = deriv h w - 1 / 2 := by
      filter_upwards [hh.eventually (by simp)] with w hw
      have hd0 : HasDerivAt R _ w := (((hw.differentiableAt (by norm_num)).hasDerivAt.sub
        (hasDerivAt_const w (1 : ℝ))).sub ((hasDerivAt_id w).const_mul (1 / 2 : ℝ)))
      have hd : HasDerivAt R (deriv h w - 1 / 2) w := by convert hd0 using 1; ring
      exact ⟨hd.differentiableAt, hd.deriv⟩
    obtain ⟨δR, hδR, KR, _, hbR⟩ := exists_abs_sub_le_mul_pow_of_deriv_isBigO (m := 1)
      (hR_ev.mono fun _ hw ↦ hw.1) (IsBigO.congr' hh'_0 (hR_ev.mono fun _ hw ↦ hw.2.symm)
        (Eventually.of_forall fun _ ↦ by ring))
    refine isBigO_iff.mpr ⟨KR, Metric.eventually_nhds_iff.mpr ⟨δR, hδR, fun w hw ↦ ?_⟩⟩
    simpa [Real.norm_eq_abs, R, hh0] using hbR w (by simpa [Real.dist_eq] using hw)
  have hRL_bigO := (hR_sq.comp_tendsto
    (by rw [← hL0]; exact hL_cd2.continuousAt.tendsto)).trans (hL_bigO.pow 2)
  have hh'_sub : (fun x ↦ deriv h (logConvexityDeg f x) - 1 / 2) =O[𝓝 xStar] (· - xStar) :=
    (hh'_0.comp_tendsto (by rw [← hL0]; exact hL_cd2.continuousAt.tendsto)).trans hL_bigO
  let A : ℝ → ℝ := fun x ↦ deriv (deriv f) x / (deriv f x) ^ 2
  have hA_cd2 : ContDiffAt ℝ 2 A xStar :=
    ((hf.derivWithin (m := 3) (by norm_num)).derivWithin (m := 2) (by norm_num)).div
      (((hf.derivWithin (m := 3) (by norm_num)).of_le (by norm_num)).pow 2) (pow_ne_zero 2 hne)
  have hev_G := eventually_deriv_logConvexityStep (hf.of_le (by norm_num))
    (hh.of_le (by norm_num)) hroot hne
  have hev_Lu : ∀ᶠ x in 𝓝 xStar,
      deriv (logConvexityDeg f) x * (f x / deriv f x) - logConvexityDeg f x =
        deriv A x * f x * (f x / deriv f x) :=
    (eventually_deriv_logConvexityDeg hf hne).mono fun x ⟨hnex, hxL⟩ ↦ by
      rw [hxL, logConvexityDeg_apply]; dsimp only [A]; field_simp; ring
  have hp1 := isBigO_mul_of_continuousAt_right hRL_bigO
    ((continuousAt_const (y := (1 : ℝ))).sub hL_cd2.continuousAt)
  have hp2 := (hL_bigO.pow 2).const_mul_left (1 / 2 : ℝ)
  have hp3 := ((isBigO_mul_of_continuousAt_right hh'_sub
    (continuousAt_deriv_of_contDiffAt (hL_cd2.of_le (by norm_num)))).mul hu_bigO).congr'
    EventuallyEq.rfl (Eventually.of_forall fun _ ↦ (sq _).symm)
  have hp4 := (((isBigO_mul_of_continuousAt_left
    (continuousAt_deriv_of_contDiffAt (hA_cd2.of_le (by norm_num))) hf_bigO).mul
    hu_bigO).const_mul_left (1 / 2 : ℝ)).congr' EventuallyEq.rfl
    (Eventually.of_forall fun _ ↦ (sq _).symm)
  have hG'_bigO : deriv (logConvexityStep h f) =O[𝓝 xStar] (fun x ↦ (x - xStar) ^ 2) :=
    IsBigO.congr' (((hp2.sub hp1).sub hp3).sub hp4) (by
      filter_upwards [hev_G, hev_Lu] with x hxG hxLu
      rw [hxG.2, ← hxLu]; dsimp only [R, Function.comp_apply, Pi.sub_apply]; ring)
      EventuallyEq.rfl
  obtain ⟨δ, hδ, K, hK, hb⟩ := exists_abs_sub_le_mul_pow_of_deriv_isBigO (m := 2)
    (hev_G.mono fun _ hx ↦ hx.1) hG'_bigO
  exact ⟨δ, hδ, K, hK, fun x hx ↦ by
    have hbx := hb x hx; rwa [logConvexityStep_of_root h hroot] at hbx⟩

/-- When `h 0 = 1` and `deriv h 0 = 1 / 2`, iterates of `logConvexityStep h f` initialized close
to `xStar` converge with Q-order at least `3`. -/
theorem exists_hasQOrderAtLeast_three_logConvexityStep {h f : ℝ → ℝ} {xStar : ℝ}
    (hf : ContDiffAt ℝ 4 f xStar) (hh : ContDiffAt ℝ 3 h 0) (hroot : f xStar = 0)
    (hne : deriv f xStar ≠ 0) (hh0 : h 0 = 1) (hh1 : deriv h 0 = 1 / 2) :
    ∃ δ > 0, ∀ x₀, |x₀ - xStar| < δ →
      HasQOrderAtLeast (fun n ↦ (logConvexityStep h f)^[n] x₀) xStar 3 := by
  obtain ⟨δ, hδ, K, hK, hb⟩ := exists_abs_logConvexityStep_sub_le_cube hf hh hroot hne hh0 hh1
  simpa using exists_local_hasQOrderAtLeast_of_pow_bound (by norm_num : 2 ≤ 3) hδ hK hb

end ScalarMethods

/-! ### Part 3: Scalar Adimensional Cubic and Scalar Adimensional Form -/

section AdimensionalForm

/-- Normalized adimensional cubic polynomial `q(s) = (b / 6) * s ^ 3 + (a / 2) * s ^ 2 - s + 1`. -/
noncomputable def adimCubic (a b s : ℝ) : ℝ := (b / 6) * s ^ 3 + (a / 2) * s ^ 2 - s + 1
theorem adimCubic_def (a b s : ℝ) :
    adimCubic a b s = (b / 6) * s ^ 3 + (a / 2) * s ^ 2 - s + 1 := rfl
@[simp, grind =]
theorem adimCubic_apply (a b s : ℝ) :
    adimCubic a b s = (b / 6) * s ^ 3 + (a / 2) * s ^ 2 - s + 1 := rfl

/-- `adimCubic a b` takes value `1` at `s = 0`. -/
theorem adimCubic_zero (a b : ℝ) : adimCubic a b 0 = 1 := by simp

/-- `adimCubic a b` has first derivative `-1` at `s = 0`. -/
theorem deriv_adimCubic_zero (a b : ℝ) : deriv (adimCubic a b) 0 = -1 := by
  have hd : HasDerivAt (adimCubic a b) _ 0 :=
    ((((hasDerivAt_pow 3 (0 : ℝ)).const_mul (b / 6)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (a / 2))).sub (hasDerivAt_id (0 : ℝ))).add_const 1
  rw [hd.deriv]; norm_num

/-- Dimensional reduction of `(K₃ / 6) * t ^ 3 + (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B`
into `(η / B) * adimCubic (K₂ * B * η) (K₃ * B * η ^ 2) (t / η)`. -/
theorem cubic_eq_mul_adimCubic (K₂ K₃ B η t : ℝ) (hB : B ≠ 0) (hη : η ≠ 0) :
    (K₃ / 6) * t ^ 3 + (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B =
      (η / B) * adimCubic (K₂ * B * η) (K₃ * B * η ^ 2) (t / η) := by
  rw [adimCubic_apply]; field_simp

/-- Scalar adimensional form `g(y) = f (x₀ - (f x₀ / deriv f x₀) * y) / f x₀` centered at `x₀`. -/
noncomputable def scalarAdimForm (f : ℝ → ℝ) (x₀ y : ℝ) : ℝ :=
  f (x₀ - (f x₀ / deriv f x₀) * y) / f x₀
theorem scalarAdimForm_def (f : ℝ → ℝ) (x₀ y : ℝ) :
    scalarAdimForm f x₀ y = f (x₀ - (f x₀ / deriv f x₀) * y) / f x₀ := rfl
@[simp, grind =]
theorem scalarAdimForm_apply (f : ℝ → ℝ) (x₀ y : ℝ) :
    scalarAdimForm f x₀ y = f (x₀ - (f x₀ / deriv f x₀) * y) / f x₀ := rfl

/-- Scalar adimensional form centered at `0`: `scalarAdimFormZero f = scalarAdimForm f 0`. -/
noncomputable def scalarAdimFormZero (f : ℝ → ℝ) : ℝ → ℝ := scalarAdimForm f 0
theorem scalarAdimFormZero_def (f : ℝ → ℝ) : scalarAdimFormZero f = scalarAdimForm f 0 := rfl
@[simp, grind =]
theorem scalarAdimFormZero_apply (f : ℝ → ℝ) (y : ℝ) :
    scalarAdimFormZero f y = f (0 - (f 0 / deriv f 0) * y) / f 0 := rfl

/-- Normalization at `0`: `scalarAdimForm f x₀ 0 = 1` whenever `f x₀ ≠ 0`. -/
theorem scalarAdimForm_zero {f : ℝ → ℝ} {x₀ : ℝ} (hf₀ : f x₀ ≠ 0) :
    scalarAdimForm f x₀ 0 = 1 := by simp [hf₀]

/-- `HasDerivAt` normalization at `0`: `scalarAdimForm f x₀` has derivative `-1` at `0`. -/
theorem hasDerivAt_scalarAdimForm_zero {f : ℝ → ℝ} {x₀ : ℝ} (hdf : DifferentiableAt ℝ f x₀)
    (hf₀ : f x₀ ≠ 0) (hdf' : deriv f x₀ ≠ 0) : HasDerivAt (scalarAdimForm f x₀) (-1) 0 := by
  have hinner : HasDerivAt (fun y : ℝ ↦ x₀ - (f x₀ / deriv f x₀) * y)
      (-(f x₀ / deriv f x₀)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (f x₀ / deriv f x₀)).const_sub x₀
  have hdf0 : HasDerivAt f (deriv f x₀) (x₀ - (f x₀ / deriv f x₀) * 0) := by
    simpa using hdf.hasDerivAt
  have hcomp : HasDerivAt (scalarAdimForm f x₀) _ 0 :=
    (hdf0.comp (0 : ℝ) hinner).div_const (f x₀)
  convert hcomp using 1; field_simp

/-- Derivative normalization at `0`: `deriv (scalarAdimForm f x₀) 0 = -1`. -/
theorem deriv_scalarAdimForm_zero {f : ℝ → ℝ} {x₀ : ℝ} (hdf : DifferentiableAt ℝ f x₀)
    (hf₀ : f x₀ ≠ 0) (hdf' : deriv f x₀ ≠ 0) : deriv (scalarAdimForm f x₀) 0 = -1 :=
  (hasDerivAt_scalarAdimForm_zero hdf hf₀ hdf').deriv

/-- Exact reconstruction of `f` from `scalarAdimForm f x₀`. -/
theorem eq_mul_scalarAdimForm {f : ℝ → ℝ} {x₀ : ℝ} (hf₀ : f x₀ ≠ 0) (hdf' : deriv f x₀ ≠ 0)
    (x : ℝ) : f x = f x₀ * scalarAdimForm f x₀ (-(deriv f x₀ / f x₀) * (x - x₀)) := by
  rw [scalarAdimForm_apply,
    show x₀ - (f x₀ / deriv f x₀) * (-(deriv f x₀ / f x₀) * (x - x₀)) = x by field_simp; ring,
    mul_div_cancel₀ _ hf₀]

/-- Exact scale invariance of `scalarAdimForm` under independent nonzero rescalings. -/
theorem scalarAdimForm_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ) (x₀ y : ℝ) :
    scalarAdimForm (rescaledFun c k f) (c * x₀) y = scalarAdimForm f x₀ y := by
  simp only [scalarAdimForm_apply, rescaledFun_apply, deriv_rescaledFun_mul hc,
    mul_div_cancel_left₀ x₀ hc]
  have harg : (c * x₀ - k * f x₀ / (k / c * deriv f x₀) * y) / c =
      x₀ - f x₀ / deriv f x₀ * y := by
    by_cases hdf' : deriv f x₀ = 0 <;> [simp [hdf', mul_div_cancel_left₀ x₀ hc]; field_simp]
  rw [harg, mul_div_mul_left _ _ hk]

/-- Normalization at `0` for `scalarAdimFormZero`. -/
theorem scalarAdimFormZero_zero {f : ℝ → ℝ} (hf₀ : f 0 ≠ 0) : scalarAdimFormZero f 0 = 1 :=
  scalarAdimForm_zero hf₀

/-- Derivative normalization at `0` for `scalarAdimFormZero`. -/
theorem deriv_scalarAdimFormZero_zero {f : ℝ → ℝ} (hdf : DifferentiableAt ℝ f 0)
    (hf₀ : f 0 ≠ 0) (hdf' : deriv f 0 ≠ 0) : deriv (scalarAdimFormZero f) 0 = -1 :=
  deriv_scalarAdimForm_zero hdf hf₀ hdf'

/-- Reconstruction formula from `scalarAdimFormZero`. -/
theorem eq_mul_scalarAdimFormZero {f : ℝ → ℝ} (hf₀ : f 0 ≠ 0) (hdf' : deriv f 0 ≠ 0) (x : ℝ) :
    f x = f 0 * scalarAdimFormZero f (-(deriv f 0 / f 0) * x) := by
  simpa only [scalarAdimFormZero_def, sub_zero] using eq_mul_scalarAdimForm hf₀ hdf' x

/-- Exact scale invariance of `scalarAdimFormZero` under `rescaledFun c k f`. -/
theorem scalarAdimFormZero_rescaledFun {c k : ℝ} (hc : c ≠ 0) (hk : k ≠ 0) (f : ℝ → ℝ) (y : ℝ) :
    scalarAdimFormZero (rescaledFun c k f) y = scalarAdimFormZero f y := by
  simpa only [scalarAdimFormZero_def, mul_zero] using scalarAdimForm_rescaledFun hc hk f 0 y

/-- `scalarAdimFormZero` applied to the majorant cubic recovers `adimCubic`. -/
theorem scalarAdimFormZero_cubic (K₂ K₃ B η s : ℝ) (hB : B ≠ 0) (hη : η ≠ 0) :
    scalarAdimFormZero (fun t ↦ (K₃ / 6) * t ^ 3 + (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B) s =
      adimCubic (K₂ * B * η) (K₃ * B * η ^ 2) s := by
  have hd : HasDerivAt (fun t ↦ (K₃ / 6) * t ^ 3 + (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B) _ 0 :=
    ((((hasDerivAt_pow 3 (0 : ℝ)).const_mul (K₃ / 6)).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (K₂ / 2))).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (1 / B))).add_const (η / B)
  have hd_val : deriv (fun t ↦ (K₃ / 6) * t ^ 3 + (K₂ / 2) * t ^ 2 - (1 / B) * t + η / B) 0 =
      -(1 / B) := by rw [hd.deriv]; norm_num
  have harg : (0 : ℝ) - ((K₃ / 6) * 0 ^ 3 + (K₂ / 2) * 0 ^ 2 - (1 / B) * 0 + η / B) /
      -(1 / B) * s = η * s := by field_simp; ring
  have hf0 : (K₃ / 6) * (0 : ℝ) ^ 3 + (K₂ / 2) * 0 ^ 2 - (1 / B) * 0 + η / B = η / B := by ring
  rw [scalarAdimFormZero_apply, hd_val, harg, hf0, adimCubic_apply]; field_simp

end AdimensionalForm

end Papers.arxiv_2106_07603
