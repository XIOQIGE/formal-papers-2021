module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Xu, "Fourier orthogonal series on a
   paraboloid", arXiv:2108.00247, https://arxiv.org/abs/2108.00247. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitBallJacobi
public import PaperLib.Analysis.OrthogonalPolynomials.ZonalGegenbauer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Geometry, Scaled Coordinates, and Measures on the Solid Paraboloid

This module formalizes the compact solid paraboloid of revolution
$\mathbb{V}^{d+1} = \{(x, t) \in \mathbb{R}^d \times \mathbb{R} : \|x\|^2 \le t,\ 0 \le t \le 1\}$,
its scaled unit-ball coordinates, the $\xi_0$ and $\xi$ kernel arguments, and the normalized
probability measure $W_{\beta,\gamma,\mu}(x, t)\,\mathrm{d}x\,\mathrm{d}t$ (`main.tex:1025--1096`)
of Yuan Xu, *Fourier orthogonal series on a paraboloid* (`arXiv:2108.00247v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_00247.paraboloidSolid`,
  `Papers.arxiv_2108_00247.paraboloidSolidWeight`,
  `Papers.arxiv_2108_00247.paraboloidSolidNormConst`,
  `Papers.arxiv_2108_00247.solidScaledPoint`,
  `Papers.arxiv_2108_00247.solidXi0`,
  `Papers.arxiv_2108_00247.solidXi`, and
  `Papers.arxiv_2108_00247.paraboloidSolidMeasure`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_00247

open Finset MeasureTheory Metric Set
open scoped ENNReal Nat Polynomial RealInnerProductSpace Topology

/-! ## 1. Solid Paraboloid Geometry, Scaled Coordinates, and Measures -/

/-- Compact solid paraboloid of revolution
`{(x, t) ∈ ℝ^d × ℝ | ‖x‖^2 ≤ t ∧ 0 ≤ t ∧ t ≤ 1}`. -/
def paraboloidSolid (d : ℕ) : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
  {p | ‖p.1‖ ^ 2 ≤ p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

/-- Definitional unfolding of `paraboloidSolid`. -/
theorem paraboloidSolid_def (d : ℕ) :
    paraboloidSolid d = {p | ‖p.1‖ ^ 2 ≤ p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1} := by rfl

@[simp]
theorem mem_paraboloidSolid_iff {d : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ} :
    p ∈ paraboloidSolid d ↔ ‖p.1‖ ^ 2 ≤ p.2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  rw [paraboloidSolid_def]; rfl

theorem paraboloidSolid_norm_sq_le (d : ℕ) (p : paraboloidSolid d) : ‖p.1.1‖ ^ 2 ≤ p.1.2 :=
  (mem_paraboloidSolid_iff.mp p.2).1

theorem paraboloidSolid_snd_nonneg (d : ℕ) (p : paraboloidSolid d) : 0 ≤ p.1.2 :=
  (mem_paraboloidSolid_iff.mp p.2).2.1

theorem paraboloidSolid_snd_le_one (d : ℕ) (p : paraboloidSolid d) : p.1.2 ≤ 1 :=
  (mem_paraboloidSolid_iff.mp p.2).2.2

theorem paraboloidSolid_snd_mem_Icc (d : ℕ) (p : paraboloidSolid d) :
    p.1.2 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨paraboloidSolid_snd_nonneg d p, paraboloidSolid_snd_le_one d p⟩

/-- Compactness of `paraboloidSolid d` in `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem isCompact_paraboloidSolid (d : ℕ) : IsCompact (paraboloidSolid d) := by
  have hsub : paraboloidSolid d ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, t⟩ hxt
    obtain ⟨hx, ht0, ht1⟩ := mem_paraboloidSolid_iff.mp hxt
    exact ⟨mem_closedBall_zero_iff.mpr (by nlinarith [norm_nonneg x]), ht0, ht1⟩
  have hclosed : IsClosed (paraboloidSolid d) := by
    rw [paraboloidSolid_def]
    exact (isClosed_le (by fun_prop) continuous_snd).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
  exact ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).prod
    isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Compactness instance on the subtype `↥(paraboloidSolid d)`. -/
instance instCompactSpaceParaboloidSolid (d : ℕ) : CompactSpace ↥(paraboloidSolid d) :=
  isCompact_iff_compactSpace.mp (isCompact_paraboloidSolid d)

/-- The solid paraboloid is nonempty, containing the vertex `(0, 0)`. -/
theorem paraboloidSolid_nonempty (d : ℕ) : (paraboloidSolid d).Nonempty := ⟨(0, 0), by simp⟩

/-- Nonemptiness instance on the subtype `↥(paraboloidSolid d)`. -/
instance instNonemptyParaboloidSolid (d : ℕ) : Nonempty ↥(paraboloidSolid d) :=
  (paraboloidSolid_nonempty d).to_subtype

/-- Convexity of `paraboloidSolid d` in `EuclideanSpace ℝ (Fin d) × ℝ`. -/
theorem convex_paraboloidSolid (d : ℕ) : Convex ℝ (paraboloidSolid d) := by
  rintro ⟨x, t⟩ hxt ⟨y, s⟩ hys a b ha hb hab
  obtain ⟨hx, ht0, ht1⟩ := mem_paraboloidSolid_iff.mp hxt
  obtain ⟨hy, hs0, hs1⟩ := mem_paraboloidSolid_iff.mp hys
  dsimp only at hx ht0 ht1 hy hs0 hs1
  refine mem_paraboloidSolid_iff.mpr ?_
  change ‖a • x + b • y‖ ^ 2 ≤ a * t + b * s ∧ 0 ≤ a * t + b * s ∧ a * t + b * s ≤ 1
  refine ⟨?_, by nlinarith, by nlinarith⟩
  have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le (a • x) (b • y)).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
  have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hdiff : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
        a * b * (‖x‖ - ‖y‖) ^ 2 := by
      calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
          = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
        _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans (hsq.trans (by nlinarith))

/-- Nonemptiness of the interior of `paraboloidSolid d` (`(0, 1 / 2) ∈ interior`). -/
theorem interior_paraboloidSolid_nonempty (d : ℕ) :
    (interior (paraboloidSolid d)).Nonempty := by
  let U : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2) ×ˢ Set.Ioo (1 / 3 : ℝ) (2 / 3)
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hU_sub : U ⊆ paraboloidSolid d := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    rw [mem_ball_zero_iff] at hx
    have hx2 : ‖x‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg x]
    exact mem_paraboloidSolid_iff.mpr ⟨by linarith [ht.1], by linarith [ht.1], by linarith [ht.2]⟩
  exact ⟨(0, 1 / 2), hU_open.subset_interior_iff.mpr hU_sub
    ⟨mem_ball_self (by norm_num), by norm_num, by norm_num⟩⟩

/-- Weight function `t ^ β * (1 - t) ^ γ * (t - ‖x‖ ^ 2) ^ (μ - 1 / 2)` on `paraboloidSolid d`. -/
def paraboloidSolidWeight {d : ℕ} (β γ μ : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) : ℝ :=
  p.2 ^ β * (1 - p.2) ^ γ * (p.2 - ‖p.1‖ ^ 2) ^ (μ - 1 / 2)

/-- Definitional unfolding of `paraboloidSolidWeight`. -/
theorem paraboloidSolidWeight_def {d : ℕ} (β γ μ : ℝ) :
    paraboloidSolidWeight (d := d) β γ μ =
      fun p ↦ p.2 ^ β * (1 - p.2) ^ γ * (p.2 - ‖p.1‖ ^ 2) ^ (μ - 1 / 2) := by rfl

@[simp]
theorem paraboloidSolidWeight_apply {d : ℕ} (β γ μ : ℝ) (p : EuclideanSpace ℝ (Fin d) × ℝ) :
    paraboloidSolidWeight β γ μ p =
      p.2 ^ β * (1 - p.2) ^ γ * (p.2 - ‖p.1‖ ^ 2) ^ (μ - 1 / 2) := by rfl

theorem paraboloidSolidWeight_nonneg {d : ℕ} (β γ μ : ℝ) {p : EuclideanSpace ℝ (Fin d) × ℝ}
    (hp : p ∈ paraboloidSolid d) : 0 ≤ paraboloidSolidWeight β γ μ p := by
  obtain ⟨hx, ht0, ht1⟩ := mem_paraboloidSolid_iff.mp hp
  rw [paraboloidSolidWeight_apply]
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht0 _) (Real.rpow_nonneg (sub_nonneg.mpr ht1) _))
    (Real.rpow_nonneg (sub_nonneg.mpr hx) _)

/-- Probability normalization constant
`UnitBallJacobi.ballJacobiNormConst d μ * Polynomial.jacobiBetaConst (β + μ + (d - 1) / 2) γ`. -/
def paraboloidSolidNormConst (d : ℕ) (β γ μ : ℝ) : ℝ :=
  UnitBallJacobi.ballJacobiNormConst d μ *
    Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ

/-- Definitional unfolding of `paraboloidSolidNormConst`. -/
theorem paraboloidSolidNormConst_def (d : ℕ) (β γ μ : ℝ) :
    paraboloidSolidNormConst d β γ μ =
      UnitBallJacobi.ballJacobiNormConst d μ *
        Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ := by rfl

/-- Strict positivity of `paraboloidSolidNormConst d β γ μ` under `-((d + 1) / 2) < β + μ`,
`-1 < γ`, and `-1 / 2 < μ`. -/
theorem paraboloidSolidNormConst_pos {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ) :
    0 < paraboloidSolidNormConst d β γ μ := by
  rw [paraboloidSolidNormConst_def]
  exact mul_pos (UnitBallJacobi.ballJacobiNormConst_pos hμ)
    (Polynomial.jacobiBetaConst_pos (by linarith) hγ)

theorem paraboloidSolidNormConst_ne_zero {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ) :
    paraboloidSolidNormConst d β γ μ ≠ 0 :=
  (paraboloidSolidNormConst_pos hβμ hγ hμ).ne'

/-- Scaled unit-ball point `x / √t ∈ closedBall 0 1` for `p = (x, t) ∈ paraboloidSolid d`,
vanishing at `t = 0`. -/
def solidScaledPoint (d : ℕ) (p : paraboloidSolid d) : EuclideanSpace ℝ (Fin d) :=
  if p.1.2 = 0 then 0 else (Real.sqrt p.1.2)⁻¹ • p.1.1

/-- Definitional unfolding of `solidScaledPoint`. -/
theorem solidScaledPoint_def (d : ℕ) (p : paraboloidSolid d) :
    solidScaledPoint d p = if p.1.2 = 0 then 0 else (Real.sqrt p.1.2)⁻¹ • p.1.1 := by rfl

theorem solidScaledPoint_mem_closedBall (d : ℕ) (p : paraboloidSolid d) :
    solidScaledPoint d p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
  rw [solidScaledPoint_def, mem_closedBall_zero_iff]
  split_ifs with hp
  · simp
  · have ht0 : 0 < p.1.2 :=
      lt_of_le_of_ne (paraboloidSolid_snd_nonneg d p) (Ne.symm hp)
    have hs : 0 < Real.sqrt p.1.2 := Real.sqrt_pos.mpr ht0
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hs.le, inv_mul_le_one₀ hs]
    exact Real.le_sqrt_of_sq_le (paraboloidSolid_norm_sq_le d p)

@[simp]
theorem sqrt_smul_solidScaledPoint (d : ℕ) (p : paraboloidSolid d) :
    Real.sqrt p.1.2 • solidScaledPoint d p = p.1.1 := by
  rw [solidScaledPoint_def]; split_ifs with hp
  · have hx : ‖p.1.1‖ ^ 2 ≤ 0 := hp ▸ paraboloidSolid_norm_sq_le d p
    have hx0 : p.1.1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hx (sq_nonneg _)))
    rw [hp, Real.sqrt_zero, zero_smul, hx0]
  · have hs : Real.sqrt p.1.2 ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (paraboloidSolid_snd_nonneg d p) (Ne.symm hp))).ne'
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- Polar parametrization `(y, t) ↦ (√t • y, t)` into `ℝ^d × ℝ`. -/
def paraboloidSolidMap (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) × ℝ :=
  (Real.sqrt t • y, t)

/-- Definitional unfolding of `paraboloidSolidMap`. -/
theorem paraboloidSolidMap_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    paraboloidSolidMap d y t = (Real.sqrt t • y, t) := by rfl

@[simp]
theorem paraboloidSolidMap_apply (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    paraboloidSolidMap d y t = (Real.sqrt t • y, t) := by rfl

theorem paraboloidSolidMap_mem (d : ℕ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    paraboloidSolidMap d y t ∈ paraboloidSolid d := by
  rw [mem_closedBall_zero_iff] at hy
  rw [mem_paraboloidSolid_iff, paraboloidSolidMap_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg t), mul_pow, Real.sq_sqrt ht.1]
  have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
  exact ⟨mul_le_of_le_one_right ht.1 hy2, ht.1, ht.2⟩

/-- Polar constructor into `↥(paraboloidSolid d)` for `y ∈ closedBall 0 1` and `t ∈ [0, 1]`. -/
def paraboloidSolidMk (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : paraboloidSolid d :=
  ⟨paraboloidSolidMap d y t, paraboloidSolidMap_mem d hy ht⟩

/-- Definitional unfolding of `paraboloidSolidMk`. -/
theorem paraboloidSolidMk_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    paraboloidSolidMk d y hy t ht = ⟨paraboloidSolidMap d y t, paraboloidSolidMap_mem d hy ht⟩ :=
  by rfl

@[simp]
theorem coe_paraboloidSolidMk (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (paraboloidSolidMk d y hy t ht : EuclideanSpace ℝ (Fin d) × ℝ) = paraboloidSolidMap d y t :=
  by rfl

/-- Globally continuous clamped polar map `ℝ^d × ℝ → paraboloidSolid d` agreeing with
`paraboloidSolidMk` on `closedBall 0 1 ×ˢ Icc 0 1`. -/
def paraboloidSolidClamp (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) : paraboloidSolid d :=
  paraboloidSolidMk d ((max 1 ‖y‖)⁻¹ • y)
    (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv]
      have h1 : 1 ≤ max 1 ‖y‖ := le_max_left _ _
      rw [abs_of_nonneg (by positivity), inv_mul_le_one₀ (by positivity)]
      exact le_max_right _ _)
    (max 0 (min t 1)) ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

/-- Definitional unfolding of `paraboloidSolidClamp` on underlying coordinates. -/
theorem paraboloidSolidClamp_def (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (paraboloidSolidClamp d y t : EuclideanSpace ℝ (Fin d) × ℝ) =
      paraboloidSolidMap d ((max 1 ‖y‖)⁻¹ • y) (max 0 (min t 1)) := by rfl

@[simp]
theorem coe_paraboloidSolidClamp (d : ℕ) (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    (paraboloidSolidClamp d y t : EuclideanSpace ℝ (Fin d) × ℝ) =
      paraboloidSolidMap d ((max 1 ‖y‖)⁻¹ • y) (max 0 (min t 1)) := by rfl

theorem paraboloidSolidClamp_of_mem (d : ℕ) {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    paraboloidSolidClamp d y t = paraboloidSolidMk d y hy t ht := by
  rw [mem_closedBall_zero_iff] at hy
  ext1
  rw [coe_paraboloidSolidClamp, coe_paraboloidSolidMk, max_eq_left hy, inv_one, one_smul,
    min_eq_left ht.2, max_eq_right ht.1]

theorem continuous_paraboloidSolidClamp (d : ℕ) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ paraboloidSolidClamp d q.1 q.2) := by
  refine Continuous.subtype_mk ?_ _
  have hmax1 : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ max (1 : ℝ) ‖q.1‖) :=
    continuous_const.max continuous_fst.norm
  have hinv : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ (max (1 : ℝ) ‖q.1‖)⁻¹) :=
    hmax1.inv₀ fun q ↦ by linarith [le_max_left (1 : ℝ) ‖q.1‖]
  have hball : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (max (1 : ℝ) ‖q.1‖)⁻¹ • q.1) := hinv.smul continuous_fst
  have ht : Continuous (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ max (0 : ℝ) (min q.2 1)) :=
    continuous_const.max (continuous_snd.min continuous_const)
  exact ((Real.continuous_sqrt.comp ht).smul hball).prodMk ht

theorem solidScaledPoint_paraboloidSolidMk (d : ℕ) (y : EuclideanSpace ℝ (Fin d))
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht0 : 0 < t) :
    solidScaledPoint d (paraboloidSolidMk d y hy t ht) = y := by
  rw [solidScaledPoint_def, coe_paraboloidSolidMk, paraboloidSolidMap_apply,
    ite_eq_right_iff.mpr (fun h ↦ (ht0.ne' h).elim), smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr ht0).ne', one_smul]

/-- Inner ultraspherical argument `ξ₀(p, q; u)` on `paraboloidSolid d`. -/
def solidXi0 (d : ℕ) (p q : paraboloidSolid d) (u : ℝ) : ℝ :=
  @inner ℝ _ _ (solidScaledPoint d p) (solidScaledPoint d q) +
    u * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) * Real.sqrt (1 - ‖solidScaledPoint d q‖ ^ 2)

/-- Definitional unfolding of `solidXi0`. -/
theorem solidXi0_def (d : ℕ) (p q : paraboloidSolid d) (u : ℝ) :
    solidXi0 d p q u =
      @inner ℝ _ _ (solidScaledPoint d p) (solidScaledPoint d q) +
        u * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) *
          Real.sqrt (1 - ‖solidScaledPoint d q‖ ^ 2) := by rfl

@[simp]
theorem solidXi0_apply (d : ℕ) (p q : paraboloidSolid d) (u : ℝ) :
    solidXi0 d p q u =
      @inner ℝ _ _ (solidScaledPoint d p) (solidScaledPoint d q) +
        u * Real.sqrt (1 - ‖solidScaledPoint d p‖ ^ 2) *
          Real.sqrt (1 - ‖solidScaledPoint d q‖ ^ 2) := by rfl

theorem solidXi0_mem_Icc (d : ℕ) (p q : paraboloidSolid d) {u : ℝ}
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) : solidXi0 d p q u ∈ Set.Icc (-1 : ℝ) 1 := by
  set x' := solidScaledPoint d p
  set y' := solidScaledPoint d q
  have hx' : ‖x'‖ ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.mp (solidScaledPoint_mem_closedBall d p)
    nlinarith [norm_nonneg x']
  have hy' : ‖y'‖ ^ 2 ≤ 1 := by
    have := mem_closedBall_zero_iff.mp (solidScaledPoint_mem_closedBall d q)
    nlinarith [norm_nonneg y']
  set sx := Real.sqrt (1 - ‖x'‖ ^ 2)
  set sy := Real.sqrt (1 - ‖y'‖ ^ 2)
  have hprod_le : ‖x'‖ * ‖y'‖ + sx * sy ≤ 1 := by
    refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
    have hlag : 1 - (‖x'‖ * ‖y'‖ + sx * sy) ^ 2 = (‖x'‖ * sy - sx * ‖y'‖) ^ 2 := by
      calc 1 - (‖x'‖ * ‖y'‖ + sx * sy) ^ 2
          = (‖x'‖ ^ 2 + sx ^ 2) * (‖y'‖ ^ 2 + sy ^ 2) - (‖x'‖ * ‖y'‖ + sx * sy) ^ 2 := by
              rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
        _ = (‖x'‖ * sy - sx * ‖y'‖) ^ 2 := by ring
    nlinarith [sq_nonneg (‖x'‖ * sy - sx * ‖y'‖)]
  rw [Set.mem_Icc, ← abs_le, solidXi0_apply]
  calc |⟪x', y'⟫ + u * sx * sy|
      ≤ |⟪x', y'⟫| + |u * sx * sy| := abs_add_le _ _
    _ = |⟪x', y'⟫| + |u| * (sx * sy) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    _ ≤ ‖x'‖ * ‖y'‖ + 1 * (sx * sy) := add_le_add (abs_real_inner_le_norm x' y')
        (mul_le_mul_of_nonneg_right (abs_le.mpr hu) (by positivity))
    _ ≤ 1 := by linarith

theorem solidXi0_eq_of_pos (d : ℕ) {p q : paraboloidSolid d} (hp : 0 < p.1.2)
    (hq : 0 < q.1.2) (u : ℝ) :
    solidXi0 d p q u =
      (⟪p.1.1, q.1.1⟫ +
          u * Real.sqrt (p.1.2 - ‖p.1.1‖ ^ 2) * Real.sqrt (q.1.2 - ‖q.1.1‖ ^ 2)) /
        Real.sqrt (p.1.2 * q.1.2) := by
  have hsp : solidScaledPoint d p = (Real.sqrt p.1.2)⁻¹ • p.1.1 := by
    rw [solidScaledPoint_def, ite_eq_right_iff.mpr (fun h ↦ (hp.ne' h).elim)]
  have hsq : solidScaledPoint d q = (Real.sqrt q.1.2)⁻¹ • q.1.1 := by
    rw [solidScaledPoint_def, ite_eq_right_iff.mpr (fun h ↦ (hq.ne' h).elim)]
  have hsqrtp : 0 < Real.sqrt p.1.2 := Real.sqrt_pos.mpr hp
  have hsqrtq : 0 < Real.sqrt q.1.2 := Real.sqrt_pos.mpr hq
  have hrp : 1 - ‖solidScaledPoint d p‖ ^ 2 = (p.1.2 - ‖p.1.1‖ ^ 2) / p.1.2 := by
    rw [hsp, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hsqrtp.le, mul_pow,
      inv_pow, Real.sq_sqrt hp.le]
    field_simp [hp.ne']
  have hrq : 1 - ‖solidScaledPoint d q‖ ^ 2 = (q.1.2 - ‖q.1.1‖ ^ 2) / q.1.2 := by
    rw [hsq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hsqrtq.le, mul_pow,
      inv_pow, Real.sq_sqrt hq.le]
    field_simp [hq.ne']
  rw [solidXi0_apply, hrp, hrq, Real.sqrt_div (sub_nonneg.mpr (paraboloidSolid_norm_sq_le d p)),
    Real.sqrt_div (sub_nonneg.mpr (paraboloidSolid_norm_sq_le d q)), Real.sqrt_mul hp.le]
  rw [hsp, hsq, real_inner_smul_left, real_inner_smul_right]
  field_simp [hsqrtp.ne', hsqrtq.ne']

/-- Index-raising ultraspherical argument `ξ(p, q; z₁, z₂, u)` on `paraboloidSolid d`. -/
def solidXi (d : ℕ) (p q : paraboloidSolid d) (z₁ z₂ u : ℝ) : ℝ :=
  (1 - z₁) / 2 * solidXi0 d p q u + (1 + z₁) / 2 * z₂

/-- Definitional unfolding of `solidXi`. -/
theorem solidXi_def (d : ℕ) (p q : paraboloidSolid d) (z₁ z₂ u : ℝ) :
    solidXi d p q z₁ z₂ u = (1 - z₁) / 2 * solidXi0 d p q u + (1 + z₁) / 2 * z₂ := by rfl

@[simp]
theorem solidXi_apply (d : ℕ) (p q : paraboloidSolid d) (z₁ z₂ u : ℝ) :
    solidXi d p q z₁ z₂ u = (1 - z₁) / 2 * solidXi0 d p q u + (1 + z₁) / 2 * z₂ := by rfl

theorem solidXi_mem_Icc (d : ℕ) (p q : paraboloidSolid d) {z₁ z₂ u : ℝ}
    (hz₁ : z₁ ∈ Set.Icc (-1 : ℝ) 1) (hz₂ : z₂ ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    solidXi d p q z₁ z₂ u ∈ Set.Icc (-1 : ℝ) 1 := by
  have h0 := solidXi0_mem_Icc d p q hu
  rw [solidXi_apply, Set.mem_Icc]
  constructor <;> nlinarith [hz₁.1, hz₁.2, hz₂.1, hz₂.2, h0.1, h0.2]

/-- Probability-normalized weighted measure on `paraboloidSolid d` associated to
`paraboloidSolidWeight β γ μ`. -/
def paraboloidSolidMeasure (d : ℕ) (β γ μ : ℝ) : Measure ↥(paraboloidSolid d) :=
  Measure.map (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ paraboloidSolidClamp d q.1 q.2)
    ((UnitBallJacobi.ballJacobiMeasure d μ).prod
      (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
        ENNReal.ofReal (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
          (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))))

/-- Definitional unfolding of `paraboloidSolidMeasure`. -/
theorem paraboloidSolidMeasure_def (d : ℕ) (β γ μ : ℝ) :
    paraboloidSolidMeasure d β γ μ =
      Measure.map (fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦ paraboloidSolidClamp d q.1 q.2)
        ((UnitBallJacobi.ballJacobiMeasure d μ).prod
          (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
            ENNReal.ofReal (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
              (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ)))) := by rfl

private lemma radial_beta_lintegral_univ {α γ : ℝ} (hα : -1 < α) (hγ : -1 < γ) :
    ∫⁻ t in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ)) = 1 := by
  have hc_pos := Polynomial.jacobiBetaConst_pos hα hγ
  have hint_iv : IntervalIntegrable (fun t : ℝ ↦ t ^ α * (1 - t) ^ γ) volume 0 1 := by
    by_contra hni; have h := Polynomial.intervalIntegral_rpow_one_sub_rpow hα hγ
    rw [intervalIntegral.integral_undef hni] at h; exact (inv_ne_zero hc_pos.ne') h.symm
  have hint_on : IntegrableOn (fun t : ℝ ↦ Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ))
      (Set.Ioo (0 : ℝ) 1) volume := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
      ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]; exact hint_iv.const_mul _
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ Polynomial.jacobiBetaConst α γ * (t ^ α * (1 - t) ^ γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg hc_pos.le
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    Polynomial.intervalIntegral_rpow_one_sub_rpow hα hγ, mul_inv_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one]

/-- `paraboloidSolidMeasure d β γ μ` is a probability measure whenever `-((d + 1) / 2) < β + μ`,
`-1 < γ`, and `-1 / 2 < μ`. -/
theorem isProbabilityMeasure_paraboloidSolidMeasure {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ) :
    IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) := by
  have : IsProbabilityMeasure (UnitBallJacobi.ballJacobiMeasure d μ) :=
    UnitBallJacobi.isProbabilityMeasure_ballJacobiMeasure d hμ
  have : IsProbabilityMeasure (((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity
      fun t ↦ ENNReal.ofReal (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
        (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact radial_beta_lintegral_univ (by linarith) hγ⟩
  refine ⟨?_⟩
  rw [paraboloidSolidMeasure_def,
    Measure.map_apply (continuous_paraboloidSolidClamp d).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma lintegral_ball_eq_closedBall {d : ℕ} (hd : 1 ≤ d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1, f y =
      ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, fun h ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, by omega⟩) h; simp at this⟩
  have h0 : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 : Set _) =ᵐ[volume] (∅ : Set _) :=
    ae_eq_empty.mpr (Measure.addHaar_sphere volume 0 1)
  refine setLIntegral_congr ?_; rw [← Metric.ball_union_sphere]
  exact ((Filter.EventuallyEqSet.union Filter.EventuallyEqSet.rfl h0).trans (by simp)).symm

private lemma lintegral_volume_smul_euclidean (d : ℕ) {s : ℝ} (hs : 0 < s)
    (H : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ z, H z ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ENNReal.ofReal (s ^ d) *
        ∫⁻ u, H (s • u) ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hemb : MeasurableEmbedding (fun u : EuclideanSpace ℝ (Fin d) ↦ s • u) :=
    (Homeomorph.smulOfNeZero s hs.ne').toMeasurableEquiv.measurableEmbedding
  have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hs.ne'
  rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.mpr (pow_pos hs d))] at hmap
  have hint := hemb.lintegral_map (μ := volume) H
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at hint
  have h1 := congrArg (ENNReal.ofReal (s ^ d) * ·) hint
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hs.le d),
    mul_inv_cancel₀ (pow_pos hs d).ne', ENNReal.ofReal_one, one_mul] at h1

private lemma measurable_ballJacobiWeight (d : ℕ) (μ : ℝ) :
    Measurable (UnitBallJacobi.ballJacobiWeight d μ) := by
  simp only [UnitBallJacobi.ballJacobiWeight_def]
  exact (continuous_const.sub (continuous_norm.pow 2)).measurable.pow_const _

private lemma measurable_paraboloidSolidWeight {d : ℕ} (β γ μ : ℝ) :
    Measurable (paraboloidSolidWeight (d := d) β γ μ) := by
  simp only [paraboloidSolidWeight_def]; fun_prop

/-- Pushforward of `paraboloidSolidMeasure d β γ μ` onto `EuclideanSpace ℝ (Fin d) × ℝ` equals
Lebesgue measure restricted to `paraboloidSolid d` with density
`paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ`. -/
theorem paraboloidSolidMeasure_map_val {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ) :
    Measure.map Subtype.val (paraboloidSolidMeasure d β γ μ) =
      ((volume : Measure (EuclideanSpace ℝ (Fin d) × ℝ)).restrict (paraboloidSolid d)).withDensity
        fun p ↦ ENNReal.ofReal
          (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p) := by
  have : IsProbabilityMeasure (UnitBallJacobi.ballJacobiMeasure d μ) :=
    UnitBallJacobi.isProbabilityMeasure_ballJacobiMeasure d hμ
  let ν_t := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
    ENNReal.ofReal (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
      (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))
  have : IsProbabilityMeasure ν_t := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact radial_beta_lintegral_univ (by linarith) hγ⟩
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun q ↦ (paraboloidSolidClamp d q.1 q.2 : EuclideanSpace ℝ (Fin d) × ℝ)
  have hΦ : Measurable Φ :=
    continuous_subtype_val.measurable.comp (continuous_paraboloidSolidClamp d).measurable
  have hΦ_map : Measure.map Subtype.val (paraboloidSolidMeasure d β γ μ) =
      Measure.map Φ ((UnitBallJacobi.ballJacobiMeasure d μ).prod ν_t) := by
    rw [paraboloidSolidMeasure_def, Measure.map_map continuous_subtype_val.measurable
      (continuous_paraboloidSolidClamp d).measurable]; rfl
  rw [hΦ_map]; ext s hs
  have hind_eq : (Φ ⁻¹' s).indicator (1 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞) =
      fun q ↦ s.indicator 1 (Φ q) := by
    ext q; by_cases hq : Φ q ∈ s <;> simp [hq]
  rw [Measure.map_apply hΦ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator_one (hΦ hs), hind_eq]
  have hw_m : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ s.indicator (fun p ↦
      ENNReal.ofReal (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p)) p :=
    ((measurable_paraboloidSolidWeight β γ μ).const_mul _).ennreal_ofReal.indicator hs
  have hm_ind : Measurable fun q : EuclideanSpace ℝ (Fin d) × ℝ ↦
      s.indicator (1 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞) (Φ q) := by
    change Measurable ((s.indicator (1 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞)) ∘ Φ)
    exact (measurable_const.indicator hs).comp hΦ
  have hbw_m : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal
      (UnitBallJacobi.ballJacobiNormConst d μ * UnitBallJacobi.ballJacobiWeight d μ y) :=
    ((measurable_ballJacobiWeight d μ).const_mul _).ennreal_ofReal
  have htw_m : Measurable fun t : ℝ ↦ ENNReal.ofReal
      (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
        (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ)) := by
    refine Measurable.ennreal_ofReal (Measurable.const_mul ?_ _)
    exact ((continuous_id.measurable.pow_const _).mul
      ((continuous_const.sub continuous_id).measurable.pow_const _))
  have hL : (∫⁻ q, s.indicator 1 (Φ q) ∂((UnitBallJacobi.ballJacobiMeasure d μ).prod ν_t)) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal
          (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
            (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ)) *
        ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          ENNReal.ofReal (UnitBallJacobi.ballJacobiNormConst d μ *
              UnitBallJacobi.ballJacobiWeight d μ y) *
            s.indicator 1 (Real.sqrt t • y, t) := by
    rw [lintegral_prod_symm (fun q ↦ s.indicator 1 (Φ q)) hm_ind.aemeasurable]
    have hm_t : Measurable fun t : ℝ ↦
        ∫⁻ y : EuclideanSpace ℝ (Fin d), s.indicator 1 (Φ (y, t))
          ∂(UnitBallJacobi.ballJacobiMeasure d μ) := by
      simpa only [Function.comp_apply, Prod.swap_prod_mk] using
        (hm_ind.comp measurable_swap).lintegral_prod_right'
    dsimp only [ν_t]
    rw [lintegral_withDensity_eq_lintegral_mul _ htw_m hm_t]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [Pi.mul_apply]; congr 1
    have hm_y : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
        s.indicator (1 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞) (Φ (y, t)) :=
      hm_ind.comp measurable_prodMk_right
    rw [UnitBallJacobi.ballJacobiMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hbw_m hm_y,
      lintegral_ball_eq_closedBall hd]
    refine setLIntegral_congr_fun
      (measurableSet_closedBall :
        MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) fun y hy ↦ ?_
    have hΦy : Φ (y, t) = (Real.sqrt t • y, t) := by
      dsimp only [Φ]
      rw [paraboloidSolidClamp_of_mem d hy ⟨ht.1.le, ht.2.le⟩]; rfl
    rw [Pi.mul_apply, hΦy, mul_comm]
  have hmeas_par : MeasurableSet (paraboloidSolid d) :=
    (isCompact_paraboloidSolid d).isClosed.measurableSet
  have hR : (∫⁻ p in paraboloidSolid d, s.indicator (fun p ↦ ENNReal.ofReal
        (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p)) p) =
      ∫⁻ t in Set.Ioo (0 : ℝ) 1,
        ∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t),
          s.indicator (fun p ↦ ENNReal.ofReal
            (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p)) (x, t) := by
    rw [← lintegral_indicator hmeas_par, Measure.volume_eq_prod,
      lintegral_prod_symm _ (hw_m.indicator hmeas_par).aemeasurable]
    have hIoo_compl : ∀ᵐ t : ℝ ∂volume, t ∈ (Set.Ioo (0 : ℝ) 1)ᶜ →
        (∫⁻ x : EuclideanSpace ℝ (Fin d), (paraboloidSolid d).indicator (s.indicator fun p ↦
          ENNReal.ofReal (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p))
          (x, t)) = 0 := by
      filter_upwards [((volume : Measure ℝ).ae_ne 0).and
        ((volume : Measure ℝ).ae_ne 1)] with t ⟨ht0, ht1⟩ htc
      have hnot : ¬ (0 ≤ t ∧ t ≤ 1) := fun ⟨h0, h1⟩ ↦
        htc ⟨lt_of_le_of_ne h0 (Ne.symm ht0), lt_of_le_of_ne h1 ht1⟩
      have hzero : ∀ x, (paraboloidSolid d).indicator (s.indicator fun p ↦
          ENNReal.ofReal (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p))
          (x, t) = 0 := fun x ↦
        Set.indicator_of_notMem (fun h ↦ hnot (mem_paraboloidSolid_iff.mp h).2) _
      simp_rw [hzero]; simp
    rw [← lintegral_add_compl (s := Set.Ioo (0 : ℝ) 1) _ measurableSet_Ioo,
      (lintegral_eq_zero_iff' (by measurability)).mpr
        ((ae_restrict_iff' measurableSet_Ioo.compl).mpr
          (by filter_upwards [hIoo_compl] with t ht htc; exact ht htc)), add_zero]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [← lintegral_indicator measurableSet_closedBall]; refine lintegral_congr fun x ↦ ?_
    have hiff : (x, t) ∈ paraboloidSolid d ↔ x ∈ Metric.closedBall 0 (Real.sqrt t) := by
      rw [mem_paraboloidSolid_iff, mem_closedBall_zero_iff]; dsimp only
      exact ⟨fun ⟨hx, _⟩ ↦ Real.le_sqrt_of_sq_le hx, fun hx ↦
        ⟨by nlinarith [Real.sq_sqrt ht.1.le, Real.sqrt_nonneg t, norm_nonneg x], ht.1.le, ht.2.le⟩⟩
    by_cases hx : x ∈ Metric.closedBall 0 (Real.sqrt t)
    · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]
  refine hL.trans (Eq.trans ?_ hR.symm)
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
  have hchg : (∫⁻ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t),
      s.indicator (fun p ↦ ENNReal.ofReal
        (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p)) (x, t)) =
      ENNReal.ofReal (Real.sqrt t ^ d) *
        ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          s.indicator (fun p ↦ ENNReal.ofReal
            (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p))
            (Real.sqrt t • y, t) := by
    rw [← lintegral_indicator measurableSet_closedBall,
      ← lintegral_indicator measurableSet_closedBall, lintegral_volume_smul_euclidean d hst]
    congr 1; refine lintegral_congr fun y ↦ ?_
    have hy_iff : Real.sqrt t • y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
        (Real.sqrt t) ↔ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [norm_smul, Real.norm_of_nonneg hst.le, mul_le_iff_le_one_right hst]
    by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
    · rw [Set.indicator_of_mem (hy_iff.mpr hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (mt hy_iff.mp hy), Set.indicator_of_notMem hy]
  rw [hchg]
  have hmL : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (UnitBallJacobi.ballJacobiNormConst d μ *
        UnitBallJacobi.ballJacobiWeight d μ y) * s.indicator 1 (Real.sqrt t • y, t) :=
    (((measurable_ballJacobiWeight d μ).const_mul _).ennreal_ofReal).mul
      (by
        change Measurable ((s.indicator (1 : EuclideanSpace ℝ (Fin d) × ℝ → ℝ≥0∞)) ∘
          fun y ↦ (Real.sqrt t • y, t))
        exact (measurable_const.indicator hs).comp
          ((measurable_const_smul (Real.sqrt t)).prodMk measurable_const))
  have hmR : Measurable fun y : EuclideanSpace ℝ (Fin d) ↦ s.indicator (fun p ↦ ENNReal.ofReal
      (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p)) (Real.sqrt t • y, t) :=
    (hw_m.comp measurable_prodMk_right).comp (measurable_const_smul (Real.sqrt t))
  rw [← lintegral_const_mul _ hmL, ← lintegral_const_mul _ hmR]
  refine setLIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
  by_cases hmem : (Real.sqrt t • y, t) ∈ s
  · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    have hy_norm : ‖y‖ ^ 2 ≤ 1 := by
      have := mem_closedBall_zero_iff.mp hy; nlinarith [norm_nonneg y]
    have hc_b : 0 ≤ Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
        (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ) :=
      mul_nonneg (Polynomial.jacobiBetaConst_pos (by linarith) hγ).le
        (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
    rw [← ENNReal.ofReal_mul hc_b, ← ENNReal.ofReal_mul (pow_nonneg hst.le d)]; congr 1
    have hsqrt_pow : Real.sqrt t ^ d = t ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; congr 1; ring
    have hw_eq : paraboloidSolidWeight β γ μ (Real.sqrt t • y, t) =
        t ^ (β + μ - 1 / 2) * (1 - t) ^ γ * UnitBallJacobi.ballJacobiWeight d μ y := by
      rw [paraboloidSolidWeight_apply, UnitBallJacobi.ballJacobiWeight_apply]; dsimp only
      rw [norm_smul, Real.norm_of_nonneg hst.le, mul_pow, Real.sq_sqrt ht.1.le,
        show t - t * ‖y‖ ^ 2 = t * (1 - ‖y‖ ^ 2) by ring,
        Real.mul_rpow ht.1.le (sub_nonneg.mpr hy_norm),
        show t ^ β * (1 - t) ^ γ * (t ^ (μ - 1 / 2) * (1 - ‖y‖ ^ 2) ^ (μ - 1 / 2)) =
          (t ^ β * t ^ (μ - 1 / 2)) * (1 - t) ^ γ * (1 - ‖y‖ ^ 2) ^ (μ - 1 / 2) by ring,
        ← Real.rpow_add ht.1, show β + (μ - 1 / 2) = β + μ - 1 / 2 by ring]
    have hpow_t : t ^ ((d : ℝ) / 2) * t ^ (β + μ - 1 / 2) = t ^ (β + μ + ((d : ℝ) - 1) / 2) := by
      rw [← Real.rpow_add ht.1]; congr 1; ring
    rw [hsqrt_pow, hw_eq, paraboloidSolidNormConst_def]
    linear_combination
      (UnitBallJacobi.ballJacobiNormConst d μ * UnitBallJacobi.ballJacobiWeight d μ y *
        Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ * (1 - t) ^ γ) * hpow_t.symm
  · simp [hmem]

/-- Equivalence between `paraboloidSolidMeasure d β γ μ` and the weighted Lebesgue set integral
on `paraboloidSolid d` for `1 ≤ d`, `-((d + 1) / 2) < β + μ`, `-1 < γ`, and `-1 / 2 < μ`. -/
theorem integral_paraboloidSolidMeasure_eq_setIntegral {d : ℕ} (hd : 1 ≤ d) {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ) :
    ∫ p : paraboloidSolid d, f p.1 ∂(paraboloidSolidMeasure d β γ μ) =
      paraboloidSolidNormConst d β γ μ *
        ∫ p in paraboloidSolid d, f p * paraboloidSolidWeight β γ μ p := by
  have hmeas_par : MeasurableSet (paraboloidSolid d) :=
    (isCompact_paraboloidSolid d).isClosed.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : paraboloidSolid d →
      EuclideanSpace ℝ (Fin d) × ℝ) := MeasurableEmbedding.subtype_coe hmeas_par
  have hw_m : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (paraboloidSolidNormConst d β γ μ * paraboloidSolidWeight β γ μ p) :=
    ((measurable_paraboloidSolidWeight β γ μ).const_mul _).ennreal_ofReal
  rw [← hemb.integral_map f, paraboloidSolidMeasure_map_val hd hβμ hγ hμ,
    integral_withDensity_eq_integral_toReal_smul hw_m
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun hmeas_par fun p hp ↦ ?_
  rw [ENNReal.toReal_ofReal (mul_nonneg (paraboloidSolidNormConst_pos hβμ hγ hμ).le
    (paraboloidSolidWeight_nonneg β γ μ hp)), smul_eq_mul]; ring

/-- Slice integral formula on `Set.Ioo 0 1 × closedBall 0 1` for any `f` integrable with respect
to `paraboloidSolidMeasure d β γ μ`. -/
theorem integral_paraboloidSolidMeasure_eq {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    {f : paraboloidSolid d → ℝ} (hf : Integrable f (paraboloidSolidMeasure d β γ μ)) :
    ∫ p, f p ∂(paraboloidSolidMeasure d β γ μ) =
      Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
        ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ *
          ∫ y, f (paraboloidSolidClamp d y t) ∂(UnitBallJacobi.ballJacobiMeasure d μ) := by
  have : IsProbabilityMeasure (UnitBallJacobi.ballJacobiMeasure d μ) :=
    UnitBallJacobi.isProbabilityMeasure_ballJacobiMeasure d hμ
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → paraboloidSolid d := fun q ↦ paraboloidSolidClamp d q.1 q.2
  have hΦ : Measurable Φ := (continuous_paraboloidSolidClamp d).measurable
  let ν := ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)).withDensity fun t ↦
    ENNReal.ofReal (Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
      (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ))
  have : IsProbabilityMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact radial_beta_lintegral_univ (by linarith) hγ⟩
  have hf_map : Integrable f (Measure.map Φ ((UnitBallJacobi.ballJacobiMeasure d μ).prod ν)) := by
    rwa [← paraboloidSolidMeasure_def]
  have hf_prod : Integrable (f ∘ Φ) ((UnitBallJacobi.ballJacobiMeasure d μ).prod ν) :=
    (integrable_map_measure hf_map.aestronglyMeasurable hΦ.aemeasurable).mp hf_map
  rw [paraboloidSolidMeasure_def]
  change ∫ p, f p ∂Measure.map Φ ((UnitBallJacobi.ballJacobiMeasure d μ).prod ν) = _
  rw [integral_map hΦ.aemeasurable hf_map.aestronglyMeasurable]
  change ∫ q, (f ∘ Φ) q ∂((UnitBallJacobi.ballJacobiMeasure d μ).prod ν) = _
  rw [integral_prod_symm _ hf_prod]; dsimp only [ν]
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have hw : 0 ≤ Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
      (t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ) :=
    mul_nonneg (Polynomial.jacobiBetaConst_pos (by linarith) hγ).le
      (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
  rw [ENNReal.toReal_ofReal hw, smul_eq_mul]; dsimp only [Function.comp_apply, Φ]; ring

/-- Interval-integral slice formula on `0..1` for continuous functions on `paraboloidSolid d`. -/
theorem integral_paraboloidSolidMeasure_continuous {d : ℕ} {β γ μ : ℝ}
    (hβμ : -(((d : ℝ) + 1) / 2) < β + μ) (hγ : -1 < γ) (hμ : -1 / 2 < μ)
    (f : C(paraboloidSolid d, ℝ)) :
    ∫ p, f p ∂(paraboloidSolidMeasure d β γ μ) =
      Polynomial.jacobiBetaConst (β + μ + ((d : ℝ) - 1) / 2) γ *
        ∫ t in (0 : ℝ)..1, t ^ (β + μ + ((d : ℝ) - 1) / 2) * (1 - t) ^ γ *
          ∫ y, f (paraboloidSolidClamp d y t) ∂(UnitBallJacobi.ballJacobiMeasure d μ) := by
  have : IsProbabilityMeasure (paraboloidSolidMeasure d β γ μ) :=
    isProbabilityMeasure_paraboloidSolidMeasure hβμ hγ hμ
  rw [integral_paraboloidSolidMeasure_eq hβμ hγ hμ
    (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

/-- Unweighted polar slice formula `(1094)` on `paraboloidSolid d` (`1 ≤ d`) for any
Lebesgue-integrable function `f` on `paraboloidSolid d`. -/
theorem setIntegral_paraboloidSolid_eq_slice {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : IntegrableOn f (paraboloidSolid d) volume) :
    ∫ p in paraboloidSolid d, f p =
      ∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2) *
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (Real.sqrt t • y, t) := by
  have hβμ : -(((d : ℝ) + 1) / 2) < (0 : ℝ) + 1 / 2 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hγ : (-1 : ℝ) < 0 := by norm_num
  have hμ : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  have hc_pos := paraboloidSolidNormConst_pos hβμ hγ hμ
  have hmeas_par : MeasurableSet (paraboloidSolid d) :=
    (isCompact_paraboloidSolid d).isClosed.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : paraboloidSolid d →
      EuclideanSpace ℝ (Fin d) × ℝ) := MeasurableEmbedding.subtype_coe hmeas_par
  have hw1 : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, paraboloidSolidWeight 0 0 (1 / 2) p = 1 :=
    fun p ↦ by rw [paraboloidSolidWeight_apply, show (1 / 2 : ℝ) - 1 / 2 = 0 by ring]; simp
  have hw_m : Measurable fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      ENNReal.ofReal (paraboloidSolidNormConst d 0 0 (1 / 2) *
        paraboloidSolidWeight 0 0 (1 / 2) p) := by
    simp_rw [hw1, mul_one]; exact measurable_const
  have hf_sub : Integrable (fun p : paraboloidSolid d ↦ f p.1)
      (paraboloidSolidMeasure d 0 0 (1 / 2)) := by
    change Integrable (f ∘ Subtype.val) (paraboloidSolidMeasure d 0 0 (1 / 2))
    rw [← hemb.integrable_map_iff, paraboloidSolidMeasure_map_val hd hβμ hγ hμ,
      integrable_withDensity_iff hw_m (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (Integrable.smul (paraboloidSolidNormConst d 0 0 (1 / 2)) hf).congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Pi.smul_apply, smul_eq_mul, hw1, mul_one, ENNReal.toReal_ofReal hc_pos.le]; ring
  have h1 := integral_paraboloidSolidMeasure_eq_setIntegral hd hβμ hγ hμ f
  have h2 := integral_paraboloidSolidMeasure_eq hβμ hγ hμ hf_sub
  simp_rw [hw1, mul_one] at h1; rw [h1] at h2
  have hslice_eq : (∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ ((0 : ℝ) + 1 / 2 + ((d : ℝ) - 1) / 2) * (1 - t) ^ (0 : ℝ) *
          ∫ y, f (paraboloidSolidClamp d y t).1 ∂(UnitBallJacobi.ballJacobiMeasure d (1 / 2))) =
      UnitBallJacobi.ballJacobiNormConst d (1 / 2) *
        ∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2) *
          ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (Real.sqrt t • y, t) := by
    rw [← intervalIntegral.integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Real.rpow_zero, mul_one,
      show (0 : ℝ) + 1 / 2 + ((d : ℝ) - 1) / 2 = (d : ℝ) / 2 by ring,
      UnitBallJacobi.integral_ballJacobiMeasure_eq_closedBall hd hμ]
    have hinner : (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
          f (paraboloidSolidClamp d y t).1 * UnitBallJacobi.ballJacobiWeight d (1 / 2) y) =
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (Real.sqrt t • y, t) := by
      refine setIntegral_congr_fun measurableSet_closedBall fun y hy ↦ ?_
      rw [UnitBallJacobi.ballJacobiWeight_apply, show (1 / 2 : ℝ) - 1 / 2 = 0 by ring,
        Real.rpow_zero, mul_one, paraboloidSolidClamp_of_mem d hy ht, coe_paraboloidSolidMk,
        paraboloidSolidMap_apply]
    rw [hinner]; ring
  rw [hslice_eq, paraboloidSolidNormConst_def] at h2
  have hmul : paraboloidSolidNormConst d 0 0 (1 / 2) * (∫ p in paraboloidSolid d, f p) =
      paraboloidSolidNormConst d 0 0 (1 / 2) * (∫ t in (0 : ℝ)..1, t ^ ((d : ℝ) / 2) *
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, f (Real.sqrt t • y, t)) := by
    rw [paraboloidSolidNormConst_def]; linarith
  exact mul_left_cancel₀ hc_pos.ne' hmul

/-- Unweighted slice formula `(1093)` on `paraboloidSolid d` in terms of `t`-sections
`Metric.closedBall 0 (Real.sqrt t)`. -/
theorem setIntegral_paraboloidSolid_eq_integral_closedBall {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hf : IntegrableOn f (paraboloidSolid d) volume) :
    ∫ p in paraboloidSolid d, f p =
      ∫ t in (0 : ℝ)..1,
        ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt t), f (x, t) := by
  have hmeas_par : MeasurableSet (paraboloidSolid d) :=
    (isCompact_paraboloidSolid d).isClosed.measurableSet
  rw [← integral_indicator hmeas_par, Measure.volume_eq_prod,
    integral_prod_symm _ (hf.integrable_indicator hmeas_par)]
  have hcompl : ∀ t ∉ Set.Icc (0 : ℝ) 1,
      (∫ x : EuclideanSpace ℝ (Fin d), (paraboloidSolid d).indicator f (x, t)) = 0 := fun t ht ↦ by
    have hzero : ∀ x, (paraboloidSolid d).indicator f (x, t) = 0 := fun x ↦
      Set.indicator_of_notMem (fun h ↦ ht ⟨(mem_paraboloidSolid_iff.mp h).2.1,
        (mem_paraboloidSolid_iff.mp h).2.2⟩) _
    simp_rw [hzero]; simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t _ ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hiff : (x, t) ∈ paraboloidSolid d ↔ x ∈ Metric.closedBall 0 (Real.sqrt t) := by
    rw [mem_paraboloidSolid_iff, mem_closedBall_zero_iff]; dsimp only
    exact ⟨fun ⟨hx, _⟩ ↦ Real.le_sqrt_of_sq_le hx, fun hx ↦
      ⟨by nlinarith [Real.sq_sqrt ht.1.le, Real.sqrt_nonneg t, norm_nonneg x], ht.1.le, ht.2⟩⟩
  change (paraboloidSolid d).indicator f (x, t) =
    (Metric.closedBall 0 (Real.sqrt t)).indicator (fun x ↦ f (x, t)) x
  by_cases hx : x ∈ Metric.closedBall 0 (Real.sqrt t)
  · rw [Set.indicator_of_mem (hiff.mpr hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem (mt hiff.mp hx), Set.indicator_of_notMem hx]


end Papers.arxiv_2108_00247
