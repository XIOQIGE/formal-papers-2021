module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "On Efficient Aggregation of Distributed Energy Resources", arXiv:2103.14254,
   https://arxiv.org/abs/2103.14254. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14254.Assumptions
public import Papers.arxiv_2103_14254.DirectModel
public import Papers.arxiv_2103_14254.EfficientModel
public import Papers.arxiv_2103_14254.Witnesses
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section IV Illustrative Examples

Formalizes the Section IV illustrative examples from *On Efficient Aggregation of Distributed
Energy Resources* (`arXiv:2103.14254`, `examples.tex`), and
re-exports the canonical regular utility/cost witnesses and 2-node intended-domain equilibrium
witness from `Papers.arxiv_2103_14254.Witnesses`:

1. Quadratic cost (`quadGenCost`), isoelastic utility (`isoelasticUtility`), and isoelastic
   two-part Stackelberg equilibrium (`isoelastic_twoPart_eq`).
2. 1-node efficient vs. no-DER dispatch (`IsExAggFeasible`, `IsExNoDerFeasible`,
   `exNoDerWelfare_le_exAggWelfare`) and 2-prosumer welfare improvement (`IsExTwoProsFeasible`,
   `exOneProsWelfare_le_exTwoProsWelfare`, `exTwoPros_strict_improvement_witness`).
3. One-part pricing (`P = 0`), aggregator optimization (`existsUnique_onePartAggregatorOpt`,
   `onePartLogOpt`), inverse supply verification and integral (`onePartInvSupply`,
   `onePartInvSupply_onePartLogOptX`, `onePartLogOptX_onePartInvSupply`,
   `integral_onePartInvSupply`), and strict efficiency loss
   (`onePart_strict_efficiency_loss_witness`).

## Main declarations

- `quadGenCost`, `isoelasticUtility`, `hasDerivAt_isoelasticUtility`,
  `strictConcaveOn_isoelasticUtility`, `isoelastic_twoPart_eq`
- `IsExAggFeasible`, `IsExNoDerFeasible`, `exAggWelfare`, `exNoDerWelfare`,
  `exNoDerWelfare_le_exAggWelfare`, `IsExTwoProsFeasible`, `exTwoProsWelfare`,
  `exOneProsWelfare_le_exTwoProsWelfare`, `exTwoPros_strict_improvement_witness`
- `onePartProsumerPayoff`, `onePartProsumerOptX`, `onePartProsumerOptD`,
  `onePartProsumer_isMaxOn`, `onePartAggregatorProfit`, `existsUnique_onePartAggregatorOpt`,
  `onePartLogOpt`, `onePartInvSupply`, `onePartInvSupply_onePartLogOptX`,
  `onePartLogOptX_onePartInvSupply`, `integral_onePartInvSupply`, `onePartCost`,
  `onePartDispatchCost`, `onePart_strict_efficiency_loss_witness`

## Source correspondence

- ``: `quadGenCost`, `isoelasticUtility`, `isoelastic_twoPart_eq`
- ``, ``: `IsExAggFeasible`, `IsExNoDerFeasible`, `exAggWelfare`,
  `exNoDerWelfare`, `exNoDerWelfare_le_exAggWelfare`, `IsExTwoProsFeasible`, `exTwoProsWelfare`,
  `exOneProsWelfare_le_exTwoProsWelfare`, `exTwoPros_strict_improvement_witness`
- ``: `onePartProsumerPayoff`, `onePartProsumer_isMaxOn`,
  `onePartAggregatorProfit`, `existsUnique_onePartAggregatorOpt`, `onePartLogOpt`,
  `onePartInvSupply`, `onePartInvSupply_onePartLogOptX`, `onePartLogOptX_onePartInvSupply`,
  `integral_onePartInvSupply`, `onePartCost`, `onePartDispatchCost`,
  `onePart_strict_efficiency_loss_witness`

## Formalization Notes

In `examples.tex`, the one-part pricing cost comparison defines `C_A := -W_A` and writes
`PoAg := C_O* / C_A* >= 1` unconditionally; when `W_A* > 0` (`C_A* < 0`), `C_O* / C_A* >= 1`
can fail, and `C_O` uses generator cost plus the integrated one-part inverse supply curve
`x / (C - x)` rather than `-u(C - x)`. The Section IV efficiency loss holds directly via
social welfare `W_N* < W_A(x_O, 0, y_O) < W_A*`, proven at the benchmark parameters alongside
`PoAg > 1` (`onePart_strict_efficiency_loss_witness`). Also, the prose at `p* = lam` writes
`C > p^{-1/η}` instead of `C > lam^{-1/η}` and omits the star superscript in
`x*(p*) = C - p^{-1/η}`.
-/

@[expose] public section

open Filter Set Matrix MeasureTheory
open scoped Topology BigOperators

namespace Papers.arxiv_2103_14254

/-! ### 1. Quadratic Generator Cost, Isoelastic Utility, and Two-Part Pricing -/

section IsoelasticTwoPart

/-- Quadratic conventional generator production cost `c(y) = α y^2 + β y`. -/
def quadGenCost (α β y : ℝ) : ℝ :=
  α * y ^ 2 + β * y

theorem quadGenCost_def (α β y : ℝ) :
    quadGenCost α β y = α * y ^ 2 + β * y := rfl

/-- Isoelastic prosumer consumption utility with risk-aversion parameter `η`. -/
noncomputable def isoelasticUtility (η z : ℝ) : ℝ :=
  if η = 1 then Real.log z else (z ^ (1 - η) - 1) / (1 - η)

theorem isoelasticUtility_def (η z : ℝ) :
    isoelasticUtility η z = if η = 1 then Real.log z else (z ^ (1 - η) - 1) / (1 - η) := rfl

@[simp, grind =]
theorem isoelasticUtility_one (z : ℝ) : isoelasticUtility 1 z = Real.log z := by
  rw [isoelasticUtility_def, ite_eq_left rfl]

theorem isoelasticUtility_ne_one {η : ℝ} (hη : η ≠ 1) (z : ℝ) :
    isoelasticUtility η z = (z ^ (1 - η) - 1) / (1 - η) := by
  rw [isoelasticUtility_def, ite_eq_right hη]

/-- Derivative of `isoelasticUtility η` on `(0, ∞)` is `z ↦ z ^ (-η)`. -/
theorem hasDerivAt_isoelasticUtility (η : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (isoelasticUtility η) (z ^ (-η)) z := by
  by_cases hη : η = 1
  · subst hη
    convert Real.hasDerivAt_log hz.ne' using 1
    · ext t; exact isoelasticUtility_one t
    · exact Real.rpow_neg_one z
  · have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - η)) ((1 - η) * z ^ (1 - η - 1)) z :=
      Real.hasDerivAt_rpow_const (Or.inl hz.ne')
    have hdiv : HasDerivAt (fun t : ℝ ↦ (t ^ (1 - η) - 1) / (1 - η))
        (((1 - η) * z ^ (1 - η - 1)) / (1 - η)) z :=
      (hpow.sub_const 1).div_const (1 - η)
    have hne : 1 - η ≠ 0 := sub_ne_zero.2 (Ne.symm hη)
    convert hdiv using 1
    · ext t; exact isoelasticUtility_ne_one hη t
    · rw [show (1 - η - 1 : ℝ) = -η by ring, mul_div_cancel_left₀ _ hne]

/-- `isoelasticUtility η` is strictly increasing on `(0, ∞)` for every `η`. -/
theorem strictMonoOn_isoelasticUtility (η : ℝ) :
    StrictMonoOn (isoelasticUtility η) (Ioi 0) := by
  have hcont : ContinuousOn (isoelasticUtility η) (Ioi 0) := fun z hz ↦
    (hasDerivAt_isoelasticUtility η hz).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont ?_
  rw [interior_Ioi]
  intro z hz
  rw [(hasDerivAt_isoelasticUtility η hz).deriv]
  exact Real.rpow_pos_of_pos hz (-η)

/-- `isoelasticUtility η` is strictly concave on `(0, ∞)` for every `η > 0`. -/
theorem strictConcaveOn_isoelasticUtility {η : ℝ} (hη : 0 < η) :
    StrictConcaveOn ℝ (Ioi 0) (isoelasticUtility η) := by
  by_cases hη1 : η = 1
  · subst hη1
    convert strictConcaveOn_log_Ioi using 1
    ext z; exact isoelasticUtility_one z
  · have hcont : ContinuousOn (isoelasticUtility η) (Ioi 0) := fun z hz ↦
      (hasDerivAt_isoelasticUtility η hz).continuousAt.continuousWithinAt
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) hcont ?_
    rw [interior_Ioi]
    intro z₁ hz₁ z₂ hz₂ hlt
    rw [(hasDerivAt_isoelasticUtility η hz₁).deriv,
      (hasDerivAt_isoelasticUtility η hz₂).deriv]
    rw [Real.rpow_neg hz₁.le, Real.rpow_neg hz₂.le]
    have hpow : z₁ ^ η < z₂ ^ η := Real.rpow_lt_rpow hz₁.le hlt hη
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hz₁ η) hpow

private lemma rpow_neg_inv_rpow {η p : ℝ} (hp : 0 < p) (hη : η ≠ 0) :
    p = ((p ^ (-1 / η)) ^ η)⁻¹ := by
  rw [← Real.rpow_neg (Real.rpow_pos_of_pos hp _).le, ← Real.rpow_mul hp.le,
    show (-1 / η) * (-η) = 1 by field_simp, Real.rpow_one]

private lemma isoelastic_slope_gt {η p a b : ℝ} (hη : 0 < η) (hp : 0 < p)
    (ha : 0 < a) (hab : a < b) (hbz : b ≤ p ^ (-1 / η)) :
    p * (b - a) < isoelasticUtility η b - isoelasticUtility η a := by
  have hcont : ContinuousOn (isoelasticUtility η) (Icc a b) := fun x hx ↦
    (hasDerivAt_isoelasticUtility η (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (isoelasticUtility η) hab hcont
    (fun x hx ↦ (hasDerivAt_isoelasticUtility η (ha.trans hx.1)).differentiableAt
      |>.differentiableWithinAt)
  have hξ_pos : 0 < ξ := ha.trans hξ.1
  have hderiv : p < deriv (isoelasticUtility η) ξ := by
    rw [(hasDerivAt_isoelasticUtility η hξ_pos).deriv, Real.rpow_neg hξ_pos.le,
      rpow_neg_inv_rpow hp hη.ne']
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos hξ_pos η)
      (Real.rpow_lt_rpow hξ_pos.le (hξ.2.trans_le hbz) hη)
  rwa [hslope, lt_div_iff₀ (sub_pos.2 hab)] at hderiv

private lemma isoelastic_slope_lt {η p a b : ℝ} (hη : 0 < η) (hp : 0 < p)
    (ha : 0 < a) (hab : a < b) (hza : p ^ (-1 / η) ≤ a) :
    isoelasticUtility η b - isoelasticUtility η a < p * (b - a) := by
  have hcont : ContinuousOn (isoelasticUtility η) (Icc a b) := fun x hx ↦
    (hasDerivAt_isoelasticUtility η (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (isoelasticUtility η) hab hcont
    (fun x hx ↦ (hasDerivAt_isoelasticUtility η (ha.trans hx.1)).differentiableAt
      |>.differentiableWithinAt)
  have hξ_pos : 0 < ξ := ha.trans hξ.1
  have hderiv : deriv (isoelasticUtility η) ξ < p := by
    rw [(hasDerivAt_isoelasticUtility η hξ_pos).deriv, Real.rpow_neg hξ_pos.le,
      rpow_neg_inv_rpow hp hη.ne']
    exact inv_strictAnti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hp _) η)
      (Real.rpow_lt_rpow (Real.rpow_pos_of_pos hp _).le (hza.trans_lt hξ.1) hη)
  rwa [hslope, div_lt_iff₀ (sub_pos.2 hab)] at hderiv

private lemma isoelastic_tangent_le {η p z : ℝ} (hη : 0 < η) (hp : 0 < p) (hz : 0 < z) :
    isoelasticUtility η z - p * z ≤
      isoelasticUtility η (p ^ (-1 / η)) - p * (p ^ (-1 / η)) := by
  let z₀ : ℝ := p ^ (-1 / η)
  have hz₀ : 0 < z₀ := Real.rpow_pos_of_pos hp (-1 / η)
  rcases lt_trichotomy z z₀ with hlt | rfl | hgt
  · have hsl := isoelastic_slope_gt hη hp hz hlt le_rfl; linarith
  · exact le_rfl
  · have hsl := isoelastic_slope_lt hη hp hz₀ hgt le_rfl; linarith

/-- Prosumer optimal energy sale `x*` under isoelastic utility when `0 < p ≤ lam`. -/
noncomputable def isoelasticOptX (η C P p : ℝ) : ℝ :=
  if C ≤ p ^ (-1 / η) then 0
  else if P ≤ p * (C - p ^ (-1 / η)) + isoelasticUtility η (p ^ (-1 / η)) - isoelasticUtility η C
    then C - p ^ (-1 / η)
    else 0

theorem isoelasticOptX_def (η C P p : ℝ) :
    isoelasticOptX η C P p =
      if C ≤ p ^ (-1 / η) then 0
      else if P ≤ p * (C - p ^ (-1 / η)) + isoelasticUtility η (p ^ (-1 / η)) -
          isoelasticUtility η C
        then C - p ^ (-1 / η)
        else 0 := rfl

/-- Prosumer optimal energy purchase `d*` under isoelastic utility when `0 < p ≤ lam`. -/
noncomputable def isoelasticOptD (η C p lam : ℝ) : ℝ :=
  if C ≤ p ^ (-1 / η) then max (lam ^ (-1 / η) - C) 0 else 0

theorem isoelasticOptD_def (η C p lam : ℝ) :
    isoelasticOptD η C p lam =
      if C ≤ p ^ (-1 / η) then max (lam ^ (-1 / η) - C) 0 else 0 := rfl

/-- Optimal participation fee `P*` for an isoelastic prosumer when `lam ^ (-1 / η) < C`
(and `0` otherwise). -/
noncomputable def isoelasticOptimalP (η C lam : ℝ) : ℝ :=
  if lam ^ (-1 / η) < C then
    max (lam * (C - lam ^ (-1 / η)) + isoelasticUtility η (lam ^ (-1 / η)) -
      isoelasticUtility η C) 0
  else 0

theorem isoelasticOptimalP_def (η C lam : ℝ) :
    isoelasticOptimalP η C lam =
      if lam ^ (-1 / η) < C then
        max (lam * (C - lam ^ (-1 / η)) + isoelasticUtility η (lam ^ (-1 / η)) -
          isoelasticUtility η C) 0
      else 0 := rfl

private lemma rpow_neg_inv_eq_inv {x η : ℝ} (hx : 0 ≤ x) :
    x ^ (-1 / η) = (x ^ (1 / η))⁻¹ := by
  rw [← Real.rpow_neg hx, show -(1 / η) = -1 / η by ring]

private lemma isoelastic_zero_branch_le {η Z C P p lam d : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hdC : 0 < d + C) (hd : IsAggProsumerFeasible Z C 0 d) :
    aggProsumerPayoff C P p lam (isoelasticUtility η) 0 d ≤
      aggProsumerPayoff C P p lam (isoelasticUtility η) 0 (max (lam ^ (-1 / η) - C) 0) := by
  let z₁ : ℝ := lam ^ (-1 / η)
  have hz₁ : 0 < z₁ := Real.rpow_pos_of_pos hlam (-1 / η)
  rw [isAggProsumerFeasible_iff] at hd; rw [aggProsumerPayoff_zero, aggProsumerPayoff_zero]
  rcases le_or_gt C z₁ with hCz | hzC
  · rw [max_eq_left (sub_nonneg.2 hCz), show z₁ - C + C = z₁ by ring]
    linarith [isoelastic_tangent_le hη hlam hdC]
  · have hCpos : 0 < C := hz₁.trans hzC
    rw [max_eq_right (sub_nonpos.2 hzC.le), zero_add, mul_zero, sub_zero]
    rcases eq_or_lt_of_le hd.2.1 with rfl | _
    · simp
    · linarith [isoelastic_slope_lt hη hlam hCpos (by linarith : C < d + C) hzC.le]

private lemma rpow_neg_inv_antitone {η a b : ℝ} (hη : 0 < η) (ha : 0 < a) (hab : a ≤ b) :
    b ^ (-1 / η) ≤ a ^ (-1 / η) := by
  rw [rpow_neg_inv_eq_inv (ha.trans_le hab).le, rpow_neg_inv_eq_inv ha.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos ha _) (Real.rpow_le_rpow ha.le hab (by positivity))

private lemma isoelastic_dx_branch_le {η Z C P p lam x d : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hplam : p ≤ lam) (hP0 : 0 ≤ P) (hC0 : 0 ≤ C)
    (hx_pos : 0 < x) (hxd : x < d) (hq : x ∈ Icc 0 C ∧ d ∈ Icc 0 (Z - C + x)) :
    aggProsumerPayoff C P p lam (isoelasticUtility η) x d ≤
      aggProsumerPayoff C P p lam (isoelasticUtility η) 0 (max (lam ^ (-1 / η) - C) 0) := by
  have hd'_feas : IsAggProsumerFeasible Z C 0 (d - x) :=
    (isAggProsumerFeasible_iff _ _ _ _).2 ⟨⟨le_rfl, hC0⟩, (sub_pos.2 hxd).le, by linarith [hq.2.2]⟩
  have h0_le := isoelastic_zero_branch_le (P := P) (p := p) hη hlam (by linarith) hd'_feas
  have hle : aggProsumerPayoff C P p lam (isoelasticUtility η) x d ≤
      aggProsumerPayoff C P p lam (isoelasticUtility η) 0 (d - x) := by
    rw [aggProsumerPayoff_pos C P p lam (isoelasticUtility η) hx_pos d, aggProsumerPayoff_zero,
      show d - x + C = d + C - x by ring]
    nlinarith
  exact hle.trans h0_le

private lemma isoelastic_prosumer_isMaxOn {η Z C P p lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hp0 : 0 < p) (hplam : p ≤ lam) (hP0 : 0 ≤ P)
    (hC0 : 0 ≤ C) (hCZ : C ≤ Z) (hz₁Z : lam ^ (-1 / η) ≤ Z) :
    let S := { q : ℝ × ℝ | IsAggProsumerFeasible Z C q.1 q.2 ∧ 0 < q.2 + C - q.1 }
    (isoelasticOptX η C P p, isoelasticOptD η C p lam) ∈ S ∧
    IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P p lam (isoelasticUtility η) q.1 q.2) S
      (isoelasticOptX η C P p, isoelasticOptD η C p lam) ∧
    (isoelasticOptX η C P p = 0 ∨ isoelasticOptD η C p lam = 0) := by
  intro S
  let z₁ : ℝ := lam ^ (-1 / η); let z₂ : ℝ := p ^ (-1 / η)
  have hz₁ : 0 < z₁ := Real.rpow_pos_of_pos hlam (-1 / η)
  have hz₂ : 0 < z₂ := Real.rpow_pos_of_pos hp0 (-1 / η)
  have hz₁_le_z₂ : z₁ ≤ z₂ := rpow_neg_inv_antitone hη hp0 hplam
  have h0d_mem : (0, max (z₁ - C) 0) ∈ S := by
    rw [Set.mem_ofPred_eq]
    refine ⟨(isAggProsumerFeasible_iff _ _ _ _).2 ⟨⟨le_rfl, hC0⟩, le_max_right _ _, ?_⟩,
      by linarith [le_max_left (z₁ - C) 0]⟩
    linarith [max_le (sub_le_sub_right hz₁Z C) (sub_nonneg.2 hCZ)]
  rcases le_or_gt C z₂ with hCz₂ | hz₂C
  · have hx_eq : isoelasticOptX η C P p = 0 := by rw [isoelasticOptX_def, ite_eq_left hCz₂]
    have hd_eq : isoelasticOptD η C p lam = max (z₁ - C) 0 := by
      rw [isoelasticOptD_def, ite_eq_left hCz₂]
    rw [hx_eq, hd_eq]; refine ⟨h0d_mem, fun ⟨x, d⟩ ⟨hq, hpos⟩ ↦ ?_, Or.inl rfl⟩
    dsimp only at hq hpos ⊢; rw [isAggProsumerFeasible_iff] at hq
    rcases eq_or_lt_of_le hq.1.1 with rfl | hx_pos
    · exact isoelastic_zero_branch_le hη hlam (by linarith)
        ((isAggProsumerFeasible_iff Z C 0 d).2 hq)
    · have hC_pos : 0 < C := hx_pos.trans_le hq.1.2
      rcases le_or_gt d x with hdx | hxd
      · have hle_p : aggProsumerPayoff C P p lam (isoelasticUtility η) x d ≤
            p * (x - d) + isoelasticUtility η (C - (x - d)) := by
          rw [aggProsumerPayoff_pos C P p lam (isoelasticUtility η) hx_pos d,
            show d + C - x = C - (x - d) by ring]
          nlinarith [hq.2.1]
        have hle_uC : p * (x - d) + isoelasticUtility η (C - (x - d)) ≤ isoelasticUtility η C := by
          rcases eq_or_lt_of_le (sub_nonneg.2 hdx) with heq | _
          · rw [← heq, sub_zero, mul_zero, zero_add]
          · linarith [isoelastic_slope_gt hη hp0 (by linarith : 0 < C - (x - d))
              (by linarith : C - (x - d) < C) hCz₂]
        have h00_le := isoelastic_zero_branch_le (P := P) (p := p) hη hlam (by linarith)
          ((isAggProsumerFeasible_iff Z C 0 0).2 ⟨⟨le_rfl, hC0⟩, le_rfl, by linarith⟩)
        rw [aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero] at h00_le
        exact (hle_p.trans hle_uC).trans h00_le
      · exact isoelastic_dx_branch_le hη hlam hplam hP0 hC0 hx_pos hxd hq
  · have hCz₂_not : ¬ C ≤ z₂ := not_le.2 hz₂C
    have hd_eq : isoelasticOptD η C p lam = 0 := by rw [isoelasticOptD_def, ite_eq_right hCz₂_not]
    have hz₁C : z₁ < C := hz₁_le_z₂.trans_lt hz₂C
    have hopt_mem : (isoelasticOptX η C P p, 0) ∈ S := by
      rw [isoelasticOptX_def, ite_eq_right hCz₂_not]; split_ifs with hP
      · refine ⟨(isAggProsumerFeasible_iff _ _ _ _).2
          ⟨⟨sub_nonneg.2 hz₂C.le, by linarith [hz₂]⟩, le_rfl, by linarith [hz₂, hCZ]⟩, by linarith⟩
      · refine ⟨(isAggProsumerFeasible_iff _ _ _ _).2 ⟨⟨le_rfl, hC0⟩, le_rfl, by linarith⟩,
          by linarith [hz₂.trans hz₂C]⟩
    rw [hd_eq]; refine ⟨hopt_mem, ?_, Or.inr rfl⟩
    have huC_le : isoelasticUtility η C ≤
        aggProsumerPayoff C P p lam (isoelasticUtility η) (isoelasticOptX η C P p) 0 := by
      rw [isoelasticOptX_def, ite_eq_right hCz₂_not]; split_ifs with hP
      · rw [aggProsumerPayoff_pos C P p lam _ (sub_pos.2 hz₂C) 0,
          show 0 + C - (C - z₂) = z₂ by ring, mul_zero, sub_zero]
        dsimp only [z₂] at hP ⊢; linarith
      · rw [aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero]
    have hsell_le : p * (C - z₂) - P + isoelasticUtility η z₂ ≤
        aggProsumerPayoff C P p lam (isoelasticUtility η) (isoelasticOptX η C P p) 0 := by
      rw [isoelasticOptX_def, ite_eq_right hCz₂_not]; split_ifs with hP
      · rw [aggProsumerPayoff_pos C P p lam _ (sub_pos.2 hz₂C) 0,
          show 0 + C - (C - z₂) = z₂ by ring, mul_zero, sub_zero]
      · rw [aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero]
        dsimp only [z₂] at hP ⊢; linarith
    have h00_uC : aggProsumerPayoff C P p lam (isoelasticUtility η) 0 (max (z₁ - C) 0) =
        isoelasticUtility η C := by
      rw [max_eq_right (sub_nonpos.2 hz₁C.le), aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero]
    intro ⟨x, d⟩ ⟨hq, hpos⟩; dsimp only at hq hpos ⊢; rw [isAggProsumerFeasible_iff] at hq
    rcases eq_or_lt_of_le hq.1.1 with rfl | hx_pos
    · have h0_le := isoelastic_zero_branch_le (P := P) (p := p) hη hlam (by linarith)
        ((isAggProsumerFeasible_iff Z C 0 d).2 hq)
      dsimp only [z₁] at h00_uC; rw [h00_uC] at h0_le; exact h0_le.trans huC_le
    · rcases le_or_gt d x with hdx | hxd
      · have htan := isoelastic_tangent_le hη hp0 hpos
        have hle_net : aggProsumerPayoff C P p lam (isoelasticUtility η) x d ≤
            p * (x - d) + isoelasticUtility η (d + C - x) - P := by
          rw [aggProsumerPayoff_pos C P p lam _ hx_pos d]; nlinarith [hq.2.1]
        have hle_z₂ : p * (x - d) + isoelasticUtility η (d + C - x) ≤
            p * (C - z₂) + isoelasticUtility η z₂ := by dsimp only [z₂] at htan ⊢; linarith
        exact (hle_net.trans (sub_le_sub_right hle_z₂ P)).trans (by convert hsell_le using 1; ring)
      · have h0_le := isoelastic_dx_branch_le hη hlam hplam hP0 hC0 hx_pos hxd hq
        dsimp only [z₁] at h00_uC; rw [h00_uC] at h0_le; exact h0_le.trans huC_le

/-- Isoelastic two-part Stackelberg equilibrium pricing `(P*, p*)`, optimal response
`(x*, d*)`, and aggregator profit optimality on the positive-consumption domain
`{ (x, d) | IsAggProsumerFeasible Z C x d ∧ 0 < d + C - x }`. -/
theorem isoelastic_twoPart_eq {η Z C P p lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hp0 : 0 < p) (hplam : p ≤ lam)
    (hP0 : 0 ≤ P) (hC0 : 0 ≤ C) (hCZ : C ≤ Z) (hz₁Z : lam ^ (-1 / η) ≤ Z) :
    let S : Set (ℝ × ℝ) :=
      { q | IsAggProsumerFeasible Z C q.1 q.2 ∧ 0 < q.2 + C - q.1 }
    let z₁ : ℝ := lam ^ (-1 / η)
    let PStar : ℝ := isoelasticOptimalP η C lam
    let pStar : ℝ := lam
    ((isoelasticOptX η C P p, isoelasticOptD η C p lam) ∈ S ∧
      IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P p lam (isoelasticUtility η) q.1 q.2) S
        (isoelasticOptX η C P p, isoelasticOptD η C p lam) ∧
      (isoelasticOptX η C P p = 0 ∨ isoelasticOptD η C p lam = 0)) ∧
    0 ≤ PStar ∧ 0 < pStar ∧
    (z₁ < C → 0 < PStar ∧
      PStar = lam * (C - z₁) + isoelasticUtility η z₁ - isoelasticUtility η C ∧
      isoelasticOptX η C PStar pStar = C - z₁ ∧ isoelasticOptD η C pStar lam = 0 ∧
      aggregatorAgentProfit lam PStar pStar (isoelasticOptX η C PStar pStar) = PStar) ∧
    (C ≤ z₁ → PStar = 0 ∧ isoelasticOptX η C PStar pStar = 0 ∧
      isoelasticOptD η C pStar lam = z₁ - C ∧
      aggregatorAgentProfit lam PStar pStar (isoelasticOptX η C PStar pStar) = 0) ∧
    isoelasticOptX η C PStar pStar = max (C - z₁) 0 ∧
    isoelasticOptD η C pStar lam = max (z₁ - C) 0 ∧
    aggregatorAgentProfit lam P p (isoelasticOptX η C P p) ≤
      aggregatorAgentProfit lam PStar pStar (isoelasticOptX η C PStar pStar) ∧
    (∀ P' p' x' d', 0 ≤ P' → 0 ≤ p' → p' ≤ lam → (x', d') ∈ S →
      IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P' p' lam (isoelasticUtility η) q.1 q.2)
        S (x', d') →
      aggregatorAgentProfit lam P' p' x' ≤
        aggregatorAgentProfit lam PStar pStar (isoelasticOptX η C PStar pStar)) := by
  intro S z₁ PStar pStar
  have hbr := isoelastic_prosumer_isMaxOn hη hlam hp0 hplam hP0 hC0 hCZ hz₁Z
  have hz₁_pos : 0 < z₁ := Real.rpow_pos_of_pos hlam (-1 / η)
  have hPStar0 : 0 ≤ PStar := by
    dsimp only [PStar]; rw [isoelasticOptimalP_def]; split_ifs <;> [exact le_max_right _ _; rfl]
  have hlt_case : z₁ < C →
      0 < PStar ∧ PStar = lam * (C - z₁) + isoelasticUtility η z₁ - isoelasticUtility η C ∧
      isoelasticOptX η C PStar pStar = C - z₁ ∧ isoelasticOptD η C pStar lam = 0 ∧
      aggregatorAgentProfit lam PStar pStar (isoelasticOptX η C PStar pStar) = PStar := fun hlt ↦ by
    have hpos_val : 0 < lam * (C - z₁) + isoelasticUtility η z₁ - isoelasticUtility η C := by
      linarith [isoelastic_slope_lt hη hlam hz₁_pos hlt le_rfl]
    have hPeq : PStar = lam * (C - z₁) + isoelasticUtility η z₁ - isoelasticUtility η C := by
      dsimp only [PStar]; rw [isoelasticOptimalP_def, ite_eq_left hlt, max_eq_left hpos_val.le]
    have hx_eq : isoelasticOptX η C PStar pStar = C - z₁ := by
      rw [isoelasticOptX_def, ite_eq_right (not_le.2 hlt), ite_eq_left hPeq.le]
    have hd_eq : isoelasticOptD η C pStar lam = 0 := by
      rw [isoelasticOptD_def, ite_eq_right (not_le.2 hlt)]
    have hprof : aggregatorAgentProfit lam PStar pStar
        (isoelasticOptX η C PStar pStar) = PStar := by
      rw [hx_eq, aggregatorAgentProfit_pos lam PStar pStar (sub_pos.2 hlt)]
      dsimp only [pStar]; ring
    exact ⟨hPeq ▸ hpos_val, hPeq, hx_eq, hd_eq, hprof⟩
  have hle_case : C ≤ z₁ →
      PStar = 0 ∧ isoelasticOptX η C PStar pStar = 0 ∧
      isoelasticOptD η C pStar lam = z₁ - C ∧
      aggregatorAgentProfit lam PStar pStar (isoelasticOptX η C PStar pStar) = 0 := fun hle ↦ by
    have hPeq : PStar = 0 := by
      dsimp only [PStar]; rw [isoelasticOptimalP_def, ite_eq_right (not_lt.2 hle)]
    have hx_eq : isoelasticOptX η C PStar pStar = 0 := by rw [isoelasticOptX_def, ite_eq_left hle]
    have hd_eq : isoelasticOptD η C pStar lam = z₁ - C := by
      rw [isoelasticOptD_def, ite_eq_left hle, max_eq_left (sub_nonneg.2 hle)]
    exact ⟨hPeq, hx_eq, hd_eq, by rw [hx_eq]; exact aggregatorAgentProfit_zero lam PStar pStar⟩
  have hx_max : isoelasticOptX η C PStar pStar = max (C - z₁) 0 :=
    (le_or_gt C z₁).elim (fun h ↦ by rw [(hle_case h).2.1, max_eq_right (sub_nonpos.2 h)])
      fun h ↦ by rw [(hlt_case h).2.2.1, max_eq_left (sub_nonneg.2 h.le)]
  have hd_max : isoelasticOptD η C pStar lam = max (z₁ - C) 0 :=
    (le_or_gt C z₁).elim (fun h ↦ by rw [(hle_case h).2.2.1, max_eq_left (sub_nonneg.2 h)])
      fun h ↦ by rw [(hlt_case h).2.2.2.1, max_eq_right (sub_nonpos.2 h.le)]
  have hagg_bound : ∀ P' p' x' d', 0 ≤ P' → 0 ≤ p' → p' ≤ lam → (x', d') ∈ S →
      IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C P' p' lam (isoelasticUtility η) q.1 q.2)
        S (x', d') →
      aggregatorAgentProfit lam P' p' x' ≤
        aggregatorAgentProfit lam PStar pStar (isoelasticOptX η C PStar pStar) := by
    intro P' p' x' d' _ _ _ hx' hmax'
    have hx'0 : 0 ≤ x' := ((isAggProsumerFeasible_iff Z C x' d').1 hx'.1).1.1
    have hcons : aggProsumerPayoff C P' p' lam (isoelasticUtility η) x' d' +
        aggregatorAgentProfit lam P' p' x' =
        lam * (x' - d') + isoelasticUtility η (d' + C - x') := by
      rcases eq_or_lt_of_le hx'0 with rfl | hx'_pos
      · rw [aggProsumerPayoff_zero, aggregatorAgentProfit_zero, add_zero, sub_zero]; ring
      · rw [aggProsumerPayoff_pos C P' p' lam (isoelasticUtility η) hx'_pos d',
          aggregatorAgentProfit_pos lam P' p' hx'_pos]; ring
    have htan := isoelastic_tangent_le hη hlam hx'.2
    have hsum_le : lam * (x' - d') + isoelasticUtility η (d' + C - x') ≤
        lam * (C - z₁) + isoelasticUtility η z₁ := by dsimp only [z₁] at htan ⊢; linarith
    rcases le_or_gt C z₁ with hle | hlt
    · have h0_mem : (0, z₁ - C) ∈ S :=
        ⟨(isAggProsumerFeasible_iff Z C 0 (z₁ - C)).2
          ⟨⟨le_rfl, hC0⟩, sub_nonneg.2 hle, by linarith⟩, by linarith⟩
      have h0_le : aggProsumerPayoff C P' p' lam (isoelasticUtility η) 0 (z₁ - C) ≤
          aggProsumerPayoff C P' p' lam (isoelasticUtility η) x' d' :=
        hmax' h0_mem
      rw [aggProsumerPayoff_zero, show z₁ - C + C = z₁ by ring] at h0_le
      rw [(hle_case hle).2.2.2]; linarith
    · have h00_mem : (0, 0) ∈ S :=
        ⟨(isAggProsumerFeasible_iff Z C 0 0).2 ⟨⟨le_rfl, hC0⟩, le_rfl, by linarith⟩, by linarith⟩
      have h00_le : aggProsumerPayoff C P' p' lam (isoelasticUtility η) 0 0 ≤
          aggProsumerPayoff C P' p' lam (isoelasticUtility η) x' d' :=
        hmax' h00_mem
      rw [aggProsumerPayoff_zero, zero_add, mul_zero, sub_zero] at h00_le
      have hres := hlt_case hlt
      rw [hres.2.2.2.2, hres.2.1]; linarith
  exact ⟨hbr, hPStar0, hlam, hlt_case, hle_case, hx_max, hd_max,
    hagg_bound P p _ _ hP0 hp0.le hplam hbr.1 hbr.2.1, hagg_bound⟩

end IsoelasticTwoPart

/-! ### 2. 1-Node Dispatch Models and 2-Prosumer Welfare Improvement -/

section DispatchComparison

/-- Feasibility predicate for the 1-node ISO dispatch problem with efficient aggregation,
fixed inelastic demand `Dbar`, and strictly positive consumption `0 < d + C - x`. -/
def IsExAggFeasible (Z C yHi Dbar x d y : ℝ) : Prop :=
  IsAggProsumerFeasible Z C x d ∧ 0 < d + C - x ∧ y ∈ Icc 0 yHi ∧ Dbar + d - x - y = 0

theorem isExAggFeasible_def (Z C yHi Dbar x d y : ℝ) :
    IsExAggFeasible Z C yHi Dbar x d y =
      (IsAggProsumerFeasible Z C x d ∧ 0 < d + C - x ∧ y ∈ Icc 0 yHi ∧ Dbar + d - x - y = 0) := rfl

@[simp, grind =]
theorem isExAggFeasible_iff (Z C yHi Dbar x d y : ℝ) :
    IsExAggFeasible Z C yHi Dbar x d y ↔
      IsAggProsumerFeasible Z C x d ∧ 0 < d + C - x ∧ y ∈ Icc 0 yHi ∧
        Dbar + d - x - y = 0 := Iff.rfl

/-- Feasibility predicate for the 1-node no-DER dispatch model (`x = 0`). -/
def IsExNoDerFeasible (Z C yHi Dbar d y : ℝ) : Prop :=
  d ∈ Icc 0 (Z - C) ∧ 0 < C + d ∧ y ∈ Icc 0 yHi ∧ Dbar + d - y = 0

theorem isExNoDerFeasible_def (Z C yHi Dbar d y : ℝ) :
    IsExNoDerFeasible Z C yHi Dbar d y =
      (d ∈ Icc 0 (Z - C) ∧ 0 < C + d ∧ y ∈ Icc 0 yHi ∧ Dbar + d - y = 0) := rfl

@[simp, grind =]
theorem isExNoDerFeasible_iff (Z C yHi Dbar d y : ℝ) :
    IsExNoDerFeasible Z C yHi Dbar d y ↔
      d ∈ Icc 0 (Z - C) ∧ 0 < C + d ∧ y ∈ Icc 0 yHi ∧ Dbar + d - y = 0 := Iff.rfl

/-- Social welfare objective `W_A(x, d, y)` in the 1-node efficient aggregation example. -/
noncomputable def exAggWelfare (η α β C x d y : ℝ) : ℝ :=
  isoelasticUtility η (d + C - x) - quadGenCost α β y

theorem exAggWelfare_def (η α β C x d y : ℝ) :
    exAggWelfare η α β C x d y = isoelasticUtility η (d + C - x) - quadGenCost α β y := rfl

/-- Social welfare objective `W_N(d, y)` in the 1-node no-DER benchmark. -/
noncomputable def exNoDerWelfare (η α β C d y : ℝ) : ℝ :=
  isoelasticUtility η (d + C) - quadGenCost α β y

theorem exNoDerWelfare_def (η α β C d y : ℝ) :
    exNoDerWelfare η α β C d y = isoelasticUtility η (d + C) - quadGenCost α β y := rfl

/-- Optimal social welfare `W_A*` for the 1-node efficient aggregation problem. -/
noncomputable def exAggOptWelfare (η α β Z C yHi Dbar : ℝ) : ℝ :=
  sSup { w | ∃ x d y, IsExAggFeasible Z C yHi Dbar x d y ∧ exAggWelfare η α β C x d y = w }

theorem exAggOptWelfare_def (η α β Z C yHi Dbar : ℝ) :
    exAggOptWelfare η α β Z C yHi Dbar =
      sSup { w | ∃ x d y, IsExAggFeasible Z C yHi Dbar x d y ∧ exAggWelfare η α β C x d y = w } :=
  rfl

/-- Optimal social welfare `W_N*` for the 1-node no-DER problem. -/
noncomputable def exNoDerOptWelfare (η α β Z C yHi Dbar : ℝ) : ℝ :=
  sSup { w | ∃ d y, IsExNoDerFeasible Z C yHi Dbar d y ∧ exNoDerWelfare η α β C d y = w }

theorem exNoDerOptWelfare_def (η α β Z C yHi Dbar : ℝ) :
    exNoDerOptWelfare η α β Z C yHi Dbar =
      sSup { w | ∃ d y, IsExNoDerFeasible Z C yHi Dbar d y ∧ exNoDerWelfare η α β C d y = w } :=
  rfl

/-- Every feasible no-DER dispatch `(d, y)` induces a feasible aggregation dispatch `(0, d, y)`
with identical social welfare. -/
theorem exNoDer_to_exAgg_feasible {η α β Z C yHi Dbar d y : ℝ} (hC0 : 0 ≤ C)
    (hf : IsExNoDerFeasible Z C yHi Dbar d y) :
    IsExAggFeasible Z C yHi Dbar 0 d y ∧
      exNoDerWelfare η α β C d y = exAggWelfare η α β C 0 d y := by
  rw [isExNoDerFeasible_iff] at hf
  rw [isExAggFeasible_iff, isAggProsumerFeasible_iff, exNoDerWelfare_def, exAggWelfare_def]
  exact ⟨⟨⟨⟨le_rfl, hC0⟩, by simpa using hf.1⟩, by linarith [hf.2.1], hf.2.2.1,
    by linarith [hf.2.2.2]⟩, by simp⟩

private lemma isoelasticUtility_bddAbove_Ioc {η Z : ℝ} (hη : 0 < η) :
    ∃ U : ℝ, ∀ z, 0 < z → z ≤ Z → isoelasticUtility η z ≤ U := by
  by_cases hη1 : η = 1
  · subst hη1; exact ⟨Real.log (max Z 1), fun z hz0 hzZ ↦
      by rw [isoelasticUtility_one]; exact Real.log_le_log hz0 (hzZ.trans (le_max_left _ _))⟩
  · rcases lt_or_gt_of_ne hη1 with hlt | hgt
    · refine ⟨((max Z 0) ^ (1 - η) - 1) / (1 - η), fun z hz0 hzZ ↦ ?_⟩
      rw [isoelasticUtility_ne_one hη1]; have h1η : 0 < 1 - η := sub_pos.2 hlt
      exact div_le_div_of_nonneg_right (sub_le_sub_right (Real.rpow_le_rpow hz0.le
        (hzZ.trans (le_max_left _ _)) h1η.le) 1) h1η.le
    · refine ⟨1 / (η - 1), fun z hz0 _ ↦ ?_⟩
      rw [isoelasticUtility_ne_one hη1, show (z ^ (1 - η) - 1) / (1 - η) =
        (1 - z ^ (1 - η)) / (η - 1) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_pos_of_pos hz0 (1 - η)])
        (sub_pos.2 hgt).le

private lemma quadGenCost_bddBelow_Icc {α β yHi y : ℝ} (hy : y ∈ Icc 0 yHi) :
    -(|α| * yHi ^ 2 + |β| * yHi) ≤ quadGenCost α β y := by
  rw [quadGenCost_def]
  have hsq : y ^ 2 ≤ yHi ^ 2 := by nlinarith [hy.1, hy.2]
  have h1 : -(|α| * yHi ^ 2) ≤ α * y ^ 2 := by nlinarith [neg_abs_le α, abs_nonneg α, sq_nonneg y]
  have h2 : -(|β| * yHi) ≤ β * y := by nlinarith [neg_abs_le β, abs_nonneg β, hy.1, hy.2]
  linarith

private lemma exAggWelfare_bddAbove {η α β Z C yHi Dbar : ℝ} (hη : 0 < η) :
    BddAbove { w | ∃ x d y, IsExAggFeasible Z C yHi Dbar x d y ∧
      exAggWelfare η α β C x d y = w } := by
  obtain ⟨U, hU⟩ := isoelasticUtility_bddAbove_Ioc (Z := Z) hη
  refine ⟨U + (|α| * yHi ^ 2 + |β| * yHi), ?_⟩
  rintro w ⟨x, d, y, hf, rfl⟩
  rw [isExAggFeasible_iff, isAggProsumerFeasible_iff] at hf; rw [exAggWelfare_def]
  linarith [hU (d + C - x) hf.2.1 (by linarith [hf.1.2.2]),
    quadGenCost_bddBelow_Icc (α := α) (β := β) hf.2.2.1]

/-- Optimal social welfare in the no-DER model is bounded above by optimal social welfare in the
efficient aggregation model (`W_N* ≤ W_A*`). -/
theorem exNoDerWelfare_le_exAggWelfare {η α β Z C yHi Dbar : ℝ}
    (hη : 0 < η) (hC0 : 0 ≤ C) (hfeas : ∃ d y, IsExNoDerFeasible Z C yHi Dbar d y) :
    exNoDerOptWelfare η α β Z C yHi Dbar ≤ exAggOptWelfare η α β Z C yHi Dbar := by
  rw [exNoDerOptWelfare_def, exAggOptWelfare_def]; obtain ⟨d₀, y₀, hf₀⟩ := hfeas
  refine csSup_le_csSup (exAggWelfare_bddAbove hη) ⟨_, d₀, y₀, hf₀, rfl⟩ ?_
  rintro w ⟨d, y, hf, rfl⟩
  obtain ⟨hfA, hweq⟩ := exNoDer_to_exAgg_feasible (η := η) (α := α) (β := β) hC0 hf
  exact ⟨0, d, y, hfA, hweq.symm⟩

/-- Feasibility predicate for the 1-node two-prosumer aggregation dispatch problem. -/
def IsExTwoProsFeasible (Z C yHi Dbar x₁ d₁ x₂ d₂ y : ℝ) : Prop :=
  IsAggProsumerFeasible Z C x₁ d₁ ∧ 0 < d₁ + C - x₁ ∧
  IsAggProsumerFeasible Z C x₂ d₂ ∧ 0 < d₂ + C - x₂ ∧
  y ∈ Icc 0 yHi ∧ Dbar + d₁ + d₂ - x₁ - x₂ - y = 0

theorem isExTwoProsFeasible_def (Z C yHi Dbar x₁ d₁ x₂ d₂ y : ℝ) :
    IsExTwoProsFeasible Z C yHi Dbar x₁ d₁ x₂ d₂ y =
      (IsAggProsumerFeasible Z C x₁ d₁ ∧ 0 < d₁ + C - x₁ ∧
        IsAggProsumerFeasible Z C x₂ d₂ ∧ 0 < d₂ + C - x₂ ∧
        y ∈ Icc 0 yHi ∧ Dbar + d₁ + d₂ - x₁ - x₂ - y = 0) := rfl

@[simp, grind =]
theorem isExTwoProsFeasible_iff (Z C yHi Dbar x₁ d₁ x₂ d₂ y : ℝ) :
    IsExTwoProsFeasible Z C yHi Dbar x₁ d₁ x₂ d₂ y ↔
      IsAggProsumerFeasible Z C x₁ d₁ ∧ 0 < d₁ + C - x₁ ∧
      IsAggProsumerFeasible Z C x₂ d₂ ∧ 0 < d₂ + C - x₂ ∧
      y ∈ Icc 0 yHi ∧ Dbar + d₁ + d₂ - x₁ - x₂ - y = 0 := Iff.rfl

/-- Social welfare objective in the 1-node two-prosumer efficient aggregation problem. -/
noncomputable def exTwoProsWelfare (η α β C x₁ d₁ x₂ d₂ y : ℝ) : ℝ :=
  isoelasticUtility η (d₁ + C - x₁) + isoelasticUtility η (d₂ + C - x₂) - quadGenCost α β y

theorem exTwoProsWelfare_def (η α β C x₁ d₁ x₂ d₂ y : ℝ) :
    exTwoProsWelfare η α β C x₁ d₁ x₂ d₂ y =
      isoelasticUtility η (d₁ + C - x₁) + isoelasticUtility η (d₂ + C - x₂) - quadGenCost α β y :=
  rfl

/-- Optimal social welfare in the 1-node two-prosumer efficient aggregation problem. -/
noncomputable def exTwoProsOptWelfare (η α β Z C yHi Dbar : ℝ) : ℝ :=
  sSup { w | ∃ x₁ d₁ x₂ d₂ y, IsExTwoProsFeasible Z C yHi Dbar x₁ d₁ x₂ d₂ y ∧
    exTwoProsWelfare η α β C x₁ d₁ x₂ d₂ y = w }

theorem exTwoProsOptWelfare_def (η α β Z C yHi Dbar : ℝ) :
    exTwoProsOptWelfare η α β Z C yHi Dbar =
      sSup { w | ∃ x₁ d₁ x₂ d₂ y, IsExTwoProsFeasible Z C yHi Dbar x₁ d₁ x₂ d₂ y ∧
        exTwoProsWelfare η α β C x₁ d₁ x₂ d₂ y = w } := rfl

private lemma exTwoProsWelfare_bddAbove {η α β Z C yHi Dbar : ℝ} (hη : 0 < η) :
    BddAbove { w | ∃ x₁ d₁ x₂ d₂ y, IsExTwoProsFeasible Z C yHi Dbar x₁ d₁ x₂ d₂ y ∧
      exTwoProsWelfare η α β C x₁ d₁ x₂ d₂ y = w } := by
  obtain ⟨U, hU⟩ := isoelasticUtility_bddAbove_Ioc (Z := Z) hη
  refine ⟨U + U + (|α| * yHi ^ 2 + |β| * yHi), ?_⟩
  rintro w ⟨x₁, d₁, x₂, d₂, y, hf, rfl⟩
  rw [isExTwoProsFeasible_iff, isAggProsumerFeasible_iff, isAggProsumerFeasible_iff] at hf
  rw [exTwoProsWelfare_def]
  linarith [hU (d₁ + C - x₁) hf.2.1 (by linarith [hf.1.2.2]),
    hU (d₂ + C - x₂) hf.2.2.2.1 (by linarith [hf.2.2.1.2.2]),
    quadGenCost_bddBelow_Icc (α := α) (β := β) hf.2.2.2.2.1]

/-- Locking the second prosumer at `(x₂, d₂) = (0, 0)` in any feasible 1-prosumer dispatch yields
a feasible 2-prosumer dispatch whose welfare is bounded above by the full 2-prosumer optimal
welfare. -/
theorem exTwoPros_lock_le {η α β Z C yHi Dbar x₁ d₁ y : ℝ}
    (hη : 0 < η) (hC0 : 0 < C) (hCZ : C ≤ Z) (hf : IsExAggFeasible Z C yHi Dbar x₁ d₁ y) :
    IsExTwoProsFeasible Z C yHi Dbar x₁ d₁ 0 0 y ∧
      exTwoProsWelfare η α β C x₁ d₁ 0 0 y =
        exAggWelfare η α β C x₁ d₁ y + isoelasticUtility η C ∧
      exTwoProsWelfare η α β C x₁ d₁ 0 0 y ≤ exTwoProsOptWelfare η α β Z C yHi Dbar := by
  rw [isExAggFeasible_iff] at hf
  have hf2 : IsExTwoProsFeasible Z C yHi Dbar x₁ d₁ 0 0 y :=
    (isExTwoProsFeasible_iff _ _ _ _ _ _ _ _ _).2 ⟨hf.1, hf.2.1,
      (isAggProsumerFeasible_iff _ _ _ _).2 ⟨⟨le_rfl, hC0.le⟩, le_rfl, by linarith⟩, by linarith,
      hf.2.2.1, by linarith [hf.2.2.2]⟩
  have hweq : exTwoProsWelfare η α β C x₁ d₁ 0 0 y =
      exAggWelfare η α β C x₁ d₁ y + isoelasticUtility η C := by
    rw [exTwoProsWelfare_def, exAggWelfare_def, show 0 + C - 0 = C by ring]; ring
  rw [exTwoProsOptWelfare_def]
  exact ⟨hf2, hweq, le_csSup (exTwoProsWelfare_bddAbove hη) ⟨x₁, d₁, 0, 0, y, hf2, rfl⟩⟩

/-- Adding a second identical prosumer never decreases optimal social welfare whenever
`0 ≤ isoelasticUtility η C` (and `0 < C ≤ Z`). -/
theorem exOneProsWelfare_le_exTwoProsWelfare {η α β Z C yHi Dbar : ℝ}
    (hη : 0 < η) (hC0 : 0 < C) (hCZ : C ≤ Z) (huC : 0 ≤ isoelasticUtility η C)
    (hfeas : ∃ x d y, IsExAggFeasible Z C yHi Dbar x d y) :
    exAggOptWelfare η α β Z C yHi Dbar ≤ exTwoProsOptWelfare η α β Z C yHi Dbar := by
  rw [exAggOptWelfare_def]; obtain ⟨x₀, d₀, y₀, hf₀⟩ := hfeas
  refine csSup_le ⟨_, x₀, d₀, y₀, hf₀, rfl⟩ ?_
  rintro w ⟨x, d, y, hf, rfl⟩
  obtain ⟨_, hweq, hle⟩ := exTwoPros_lock_le (α := α) (β := β) hη hC0 hCZ hf; linarith

private lemma exAggBench49 :
    IsExAggFeasible 1000 50 1000 100 49 0 51 ∧
    exAggWelfare 1 0.01 1 50 49 0 51 = -77.01 ∧
    -77.01 ≤ exAggOptWelfare 1 0.01 1 1000 50 1000 100 ∧
    exAggOptWelfare 1 0.01 1 1000 50 1000 100 ≤ -76 := by
  have hf49 : IsExAggFeasible 1000 50 1000 100 49 0 51 :=
    (isExAggFeasible_iff _ _ _ _ _ _ _).2 ⟨(isAggProsumerFeasible_iff _ _ _ _).2
      ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩,
      by norm_num, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have hval49 : exAggWelfare 1 0.01 1 50 49 0 51 = -77.01 := by
    rw [exAggWelfare_def, isoelasticUtility_one, quadGenCost_def,
      show (0 + 50 - 49 : ℝ) = 1 by norm_num, Real.log_one]; norm_num
  have hlb : -77.01 ≤ exAggOptWelfare 1 0.01 1 1000 50 1000 100 := by
    rw [exAggOptWelfare_def, ← hval49]
    exact le_csSup (exAggWelfare_bddAbove zero_lt_one) ⟨49, 0, 51, hf49, rfl⟩
  have hub : exAggOptWelfare 1 0.01 1 1000 50 1000 100 ≤ -76 := by
    rw [exAggOptWelfare_def]
    refine csSup_le ⟨_, 49, 0, 51, hf49, rfl⟩ ?_
    rintro w ⟨x, d, y, hf, rfl⟩
    rw [isExAggFeasible_iff, isAggProsumerFeasible_iff] at hf
    rw [exAggWelfare_def, isoelasticUtility_one, quadGenCost_def]
    have hz : d + 50 - x = y - 50 := by linarith [hf.2.2.2]
    have hy50 : 50 ≤ y := by linarith [hf.1.1.2, hf.1.2.1, hf.2.2.2]
    have hlog := Real.log_le_sub_one_of_pos hf.2.1
    have hcost : 75 + (y - 50) ≤ 0.01 * y ^ 2 + 1 * y := by nlinarith [sq_nonneg (y - 50)]
    rw [hz] at hlog ⊢; linarith
  exact ⟨hf49, hval49, hlb, hub⟩

private lemma exNoDerBench_ub :
    exNoDerOptWelfare 1 0.01 1 1000 50 1000 100 ≤ -151 := by
  have hN_feas : IsExNoDerFeasible 1000 50 1000 100 0 100 :=
    (isExNoDerFeasible_iff _ _ _ _ _ _).2 ⟨⟨le_rfl, by norm_num⟩, by norm_num,
      ⟨by norm_num, by norm_num⟩, by norm_num⟩
  rw [exNoDerOptWelfare_def]
  refine csSup_le ⟨_, 0, 100, hN_feas, rfl⟩ ?_
  rintro w ⟨d, y, hf, rfl⟩
  rw [isExNoDerFeasible_iff] at hf
  rw [exNoDerWelfare_def, isoelasticUtility_one, quadGenCost_def]
  have hy : y = 100 + d := by linarith [hf.2.2.2]
  have hlog := Real.log_le_sub_one_of_pos hf.2.1; have hd0 : 0 ≤ d := hf.1.1
  have hcost : 200 + 2 * d ≤ 0.01 * (100 + d) ^ 2 + 1 * (100 + d) := by nlinarith [sq_nonneg d]
  rw [hy, add_comm d 50]; linarith

/-- At the benchmark parameters (`η = 1, α = 0.01, β = 1, Dbar = 100, C = 50, Z = 1000`,
`yHi = 1000`), two-prosumer efficient aggregation strictly improves optimal social welfare over one
prosumer, and one-prosumer efficient aggregation strictly improves over no-DER participation. -/
theorem exTwoPros_strict_improvement_witness :
    exNoDerOptWelfare 1 0.01 1 1000 50 1000 100 <
      exAggOptWelfare 1 0.01 1 1000 50 1000 100 ∧
    exAggOptWelfare 1 0.01 1 1000 50 1000 100 <
      exTwoProsOptWelfare 1 0.01 1 1000 50 1000 100 := by
  have hN_ub := exNoDerBench_ub
  obtain ⟨_, _, hA_lb, hA_ub⟩ := exAggBench49
  have h2_feas : IsExTwoProsFeasible 1000 50 1000 100 49 0 49 0 2 := by
    rw [isExTwoProsFeasible_iff]; simp only [isAggProsumerFeasible_iff]
    exact ⟨⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, by norm_num,
      ⟨⟨by norm_num, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, by norm_num,
      ⟨by norm_num, by norm_num⟩, by norm_num⟩
  have h2_val : exTwoProsWelfare 1 0.01 1 50 49 0 49 0 2 = -2.04 := by
    rw [exTwoProsWelfare_def, isoelasticUtility_one, quadGenCost_def,
      show (0 + 50 - 49 : ℝ) = 1 by norm_num, Real.log_one]; norm_num
  have h2_lb : -2.04 ≤ exTwoProsOptWelfare 1 0.01 1 1000 50 1000 100 := by
    rw [exTwoProsOptWelfare_def, ← h2_val]
    exact le_csSup (exTwoProsWelfare_bddAbove zero_lt_one) ⟨49, 0, 49, 0, 2, h2_feas, rfl⟩
  exact ⟨by linarith, by linarith⟩

end DispatchComparison

/-! ### 3. One-Part Pricing (`P = 0`) and Strict Efficiency Loss -/

section OnePartPricing

/-- Prosumer payoff under one-part pricing (`P = 0`) with isoelastic utility `η`. -/
noncomputable def onePartProsumerPayoff (η C p lam x d : ℝ) : ℝ :=
  isoelasticUtility η (C + d - x) - lam * d + p * x

theorem onePartProsumerPayoff_def (η C p lam x d : ℝ) :
    onePartProsumerPayoff η C p lam x d = isoelasticUtility η (C + d - x) - lam * d + p * x :=
  rfl

theorem onePartProsumerPayoff_eq_aggProsumerPayoff {η C p lam x d : ℝ} (hx : 0 ≤ x) :
    onePartProsumerPayoff η C p lam x d =
      aggProsumerPayoff C 0 p lam (isoelasticUtility η) x d := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [onePartProsumerPayoff_def, aggProsumerPayoff_zero, show C + d - 0 = d + C by ring]; ring
  · rw [onePartProsumerPayoff_def, aggProsumerPayoff_pos C 0 p lam (isoelasticUtility η) hx_pos d,
      show C + d - x = d + C - x by ring]; ring

/-- Prosumer optimal energy sale `x* = [C - p ^ (-1 / η)]⁺` under one-part pricing. -/
noncomputable def onePartProsumerOptX (η C p : ℝ) : ℝ :=
  max (C - p ^ (-1 / η)) 0

theorem onePartProsumerOptX_def (η C p : ℝ) :
    onePartProsumerOptX η C p = max (C - p ^ (-1 / η)) 0 := rfl

/-- Prosumer optimal energy purchase `d* = [lam ^ (-1 / η) - C]⁺` under one-part pricing. -/
noncomputable def onePartProsumerOptD (η C lam : ℝ) : ℝ :=
  max (lam ^ (-1 / η) - C) 0

theorem onePartProsumerOptD_def (η C lam : ℝ) :
    onePartProsumerOptD η C lam = max (lam ^ (-1 / η) - C) 0 := rfl

/-- Under one-part pricing (`P = 0`) with `0 < p ≤ lam` and `0 ≤ C ≤ Z`,
`(onePartProsumerOptX, onePartProsumerOptD)` is feasible and maximizes `onePartProsumerPayoff` on
`{ (x, d) | IsAggProsumerFeasible Z C x d ∧ 0 < d + C - x }`. -/
theorem onePartProsumer_isMaxOn {η Z C p lam : ℝ}
    (hη : 0 < η) (hp0 : 0 < p) (hplam : p ≤ lam) (hC0 : 0 ≤ C) (hCZ : C ≤ Z)
    (hz₁Z : lam ^ (-1 / η) ≤ Z) :
    let S : Set (ℝ × ℝ) :=
      { q | IsAggProsumerFeasible Z C q.1 q.2 ∧ 0 < q.2 + C - q.1 }
    (onePartProsumerOptX η C p, onePartProsumerOptD η C lam) ∈ S ∧
    IsMaxOn (fun q : ℝ × ℝ ↦ onePartProsumerPayoff η C p lam q.1 q.2) S
      (onePartProsumerOptX η C p, onePartProsumerOptD η C lam) ∧
    (onePartProsumerOptX η C p = 0 ∨ onePartProsumerOptD η C lam = 0) := by
  intro S
  have hlam : 0 < lam := hp0.trans_le hplam
  have hbr := isoelastic_prosumer_isMaxOn hη hlam hp0 hplam le_rfl hC0 hCZ hz₁Z
  let z₁ : ℝ := lam ^ (-1 / η); let z₂ : ℝ := p ^ (-1 / η)
  have hz₂ : 0 < z₂ := Real.rpow_pos_of_pos hp0 (-1 / η)
  have hz₁_le_z₂ : z₁ ≤ z₂ := rpow_neg_inv_antitone hη hp0 hplam
  have hx_eq : onePartProsumerOptX η C p = isoelasticOptX η C 0 p := by
    rw [onePartProsumerOptX_def, isoelasticOptX_def]
    rcases le_or_gt C z₂ with hCz | hzC
    · rw [ite_eq_left hCz, max_eq_right (sub_nonpos.2 hCz)]
    · have hP0 : 0 ≤ p * (C - z₂) + isoelasticUtility η z₂ - isoelasticUtility η C := by
        linarith [isoelastic_slope_lt hη hp0 hz₂ hzC le_rfl]
      rw [ite_eq_right (not_le.2 hzC), ite_eq_left hP0, max_eq_left (sub_nonneg.2 hzC.le)]
  have hd_eq : onePartProsumerOptD η C lam = isoelasticOptD η C p lam := by
    rw [onePartProsumerOptD_def, isoelasticOptD_def]
    rcases le_or_gt C z₂ with hCz | hzC
    · rw [ite_eq_left hCz]
    · rw [ite_eq_right (not_le.2 hzC), max_eq_right (sub_nonpos.2 (hz₁_le_z₂.trans_lt hzC).le)]
  rw [hx_eq, hd_eq]; refine ⟨hbr.1, fun ⟨x, d⟩ hq ↦ ?_, hbr.2.2⟩
  have hx0 : 0 ≤ x := ((isAggProsumerFeasible_iff Z C x d).1 hq.1).1.1
  have hopt0 : 0 ≤ isoelasticOptX η C 0 p := ((isAggProsumerFeasible_iff Z C _ _).1 hbr.1.1).1.1
  change onePartProsumerPayoff η C p lam x d ≤
    onePartProsumerPayoff η C p lam (isoelasticOptX η C 0 p) (isoelasticOptD η C p lam)
  rw [onePartProsumerPayoff_eq_aggProsumerPayoff hx0,
    onePartProsumerPayoff_eq_aggProsumerPayoff hopt0]
  exact hbr.2.1 hq

/-- Aggregator profit `(lam - p) * x*(p)` under one-part pricing (`P = 0`). -/
noncomputable def onePartAggregatorProfit (η C lam p : ℝ) : ℝ :=
  (lam - p) * onePartProsumerOptX η C p

theorem onePartAggregatorProfit_def (η C lam p : ℝ) :
    onePartAggregatorProfit η C lam p = (lam - p) * onePartProsumerOptX η C p := rfl

/-- When `C ≤ lam ^ (-1 / η)`, the prosumer does not sell for any `p ∈ (0, lam]` and the
aggregator earns zero profit. -/
theorem onePartAggregatorProfit_eq_zero_of_le {η C lam p : ℝ}
    (hη : 0 < η) (hp0 : 0 < p) (hplam : p ≤ lam) (hle : C ≤ lam ^ (-1 / η)) :
    onePartAggregatorProfit η C lam p = 0 := by
  rw [onePartAggregatorProfit_def, onePartProsumerOptX_def,
    max_eq_right (sub_nonpos.2 (hle.trans (rpow_neg_inv_antitone hη hp0 hplam))), mul_zero]

private lemma rpow_neg_eta_inv_eta {C η : ℝ} (hC : 0 < C) (hη : η ≠ 0) :
    (C ^ (-η)) ^ (1 / η) = C⁻¹ := by
  rw [← Real.rpow_mul hC.le, show (-η) * (1 / η) = -1 by field_simp, Real.rpow_neg_one]

private lemma rpow_neg_eta_one_add {C η : ℝ} (hC : 0 < C) (hη : η ≠ 0) :
    C * (C ^ (-η)) ^ (1 + 1 / η) = C ^ (-η) := by
  rw [← Real.rpow_mul hC.le, show (-η) * (1 + 1 / η) = -η - 1 by field_simp; ring]
  nth_rw 1 [← Real.rpow_one C]; rw [← Real.rpow_add hC, show 1 + (-η - 1) = -η by ring]

/-- When `lam ^ (-1 / η) < C` (`0 < η`, `0 < lam`), there exists a unique maximizer `p*` of the
one-part aggregator profit on `(0, lam]`, satisfying `p* ∈ (C ^ (-η), lam)` and the first-order
equation `(1 - η) * p* + η * C * p* ^ (1 + 1 / η) = lam`. -/
theorem existsUnique_onePartAggregatorOpt {η C lam : ℝ}
    (hη : 0 < η) (hlam : 0 < lam) (hlt : lam ^ (-1 / η) < C) :
    ∃! pStar : ℝ, pStar ∈ Ioo (C ^ (-η)) lam ∧
      IsMaxOn (onePartAggregatorProfit η C lam) (Ioc 0 lam) pStar ∧
      (1 - η) * pStar + η * C * pStar ^ (1 + 1 / η) = lam ∧
      (∀ p ∈ Ioc 0 lam, IsMaxOn (onePartAggregatorProfit η C lam) (Ioc 0 lam) p → p = pStar) := by
  have hC : 0 < C := (Real.rpow_pos_of_pos hlam (-1 / η)).trans hlt
  let p₀ : ℝ := C ^ (-η)
  have hp₀ : 0 < p₀ := Real.rpow_pos_of_pos hC (-η)
  have hp₀_lt : p₀ < lam := by
    have hpow : (lam ^ (-1 / η)) ^ η < C ^ η :=
      Real.rpow_lt_rpow (Real.rpow_pos_of_pos hlam _).le hlt hη
    rw [← Real.rpow_mul hlam.le, show (-1 / η) * η = -1 by field_simp, Real.rpow_neg_one] at hpow
    simpa [p₀, Real.rpow_neg hC.le] using (inv_lt_comm₀ (Real.rpow_pos_of_pos hC η) hlam).2 hpow
  let φ : ℝ → ℝ := fun p ↦ (1 - η) * p + η * C * p ^ (1 + 1 / η)
  have hφ_deriv : ∀ p, 0 < p → HasDerivAt φ (1 - η + (η + 1) * C * p ^ (1 / η)) p := fun p hp ↦ by
    have h1 : HasDerivAt (fun t ↦ (1 - η) * t) (1 - η) p := by
      simpa using (hasDerivAt_id p).const_mul (1 - η)
    have h2 : HasDerivAt (fun t ↦ η * C * t ^ (1 + 1 / η))
        (η * C * ((1 + 1 / η) * p ^ (1 + 1 / η - 1))) p :=
      (Real.hasDerivAt_rpow_const (Or.inl hp.ne')).const_mul (η * C)
    convert h1.add h2 using 1
    rw [show 1 + 1 / η - 1 = 1 / η by ring,
      show η * C * ((1 + 1 / η) * p ^ (1 / η)) = (η + 1) * C * p ^ (1 / η) by field_simp]
  have hφ_pos : ∀ p, p₀ ≤ p → 0 < 1 - η + (η + 1) * C * p ^ (1 / η) := fun p hp ↦ by
    have hpow : C⁻¹ ≤ p ^ (1 / η) :=
      rpow_neg_eta_inv_eta hC hη.ne' ▸ Real.rpow_le_rpow hp₀.le hp (by positivity)
    have hCmul : 1 ≤ C * p ^ (1 / η) := by
      simpa [mul_inv_cancel₀ hC.ne'] using mul_le_mul_of_nonneg_left hpow hC.le
    nlinarith
  have hφ_cont : ContinuousOn φ (Icc p₀ lam) := fun p hp ↦
    (hφ_deriv p (hp₀.trans_le hp.1)).continuousAt.continuousWithinAt
  have hφ_mono : StrictMonoOn φ (Icc p₀ lam) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p₀ lam) hφ_cont fun p hp ↦ ?_
    rw [interior_Icc] at hp; rw [(hφ_deriv p (hp₀.trans hp.1)).deriv]; exact hφ_pos p hp.1.le
  have hφ_p₀ : φ p₀ = p₀ := by
    dsimp only [φ, p₀]; rw [mul_assoc η C, rpow_neg_eta_one_add hC hη.ne']; ring
  have hφ_lam : lam < φ lam := by
    have hpos := Real.rpow_pos_of_pos hlam (1 / η)
    have hCmul : 1 < C * lam ^ (1 / η) := by
      have hmul := mul_lt_mul_of_pos_right ((rpow_neg_inv_eq_inv hlam.le).symm ▸ hlt) hpos
      rwa [inv_mul_cancel₀ hpos.ne'] at hmul
    dsimp only [φ]; rw [Real.rpow_add hlam, Real.rpow_one]; nlinarith [mul_pos hη hlam]
  obtain ⟨pStar, hpStar_icc, hpStar_eq⟩ :=
    intermediate_value_Icc hp₀_lt.le hφ_cont ⟨hφ_p₀.le.trans hp₀_lt.le, hφ_lam.le⟩
  have hpStar_ioo : pStar ∈ Ioo p₀ lam :=
    ⟨lt_of_le_of_ne hpStar_icc.1 (fun h ↦ by rw [← h, hφ_p₀] at hpStar_eq; linarith),
     lt_of_le_of_ne hpStar_icc.2 (fun h ↦ by rw [h] at hpStar_eq; linarith)⟩
  have hpStar_pos : 0 < pStar := hp₀.trans hpStar_ioo.1
  let g : ℝ → ℝ := fun p ↦ (lam - p) * (C - p ^ (-1 / η))
  have hg_deriv : ∀ p, 0 < p → HasDerivAt g ((1 / η) * p ^ (-1 / η - 1) * (lam - φ p)) p :=
    fun p hp ↦ by
      have h1 : HasDerivAt (fun t ↦ lam - t) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub lam
      have h2 : HasDerivAt (fun t ↦ C - t ^ (-1 / η)) (-((-1 / η) * p ^ (-1 / η - 1))) p :=
        (Real.hasDerivAt_rpow_const (p := -1 / η) (Or.inl hp.ne')).const_sub C
      convert h1.mul h2 using 1
      have hp1 : p ^ (-1 / η - 1) * p = p ^ (-1 / η) := by
        nth_rw 2 [← Real.rpow_one p]; rw [← Real.rpow_add hp, show -1 / η - 1 + 1 = -1 / η by ring]
      have hp2 : p ^ (-1 / η - 1) * p ^ (1 + 1 / η) = 1 := by
        rw [← Real.rpow_add hp, show -1 / η - 1 + (1 + 1 / η) = 0 by ring, Real.rpow_zero]
      set a : ℝ := p ^ (-1 / η - 1); set X : ℝ := p ^ (1 + 1 / η)
      have hspec : -(C * (a * X) - a * p) + (lam - p) * ((1 / η) * a) =
          (1 / η) * a * (lam - ((1 - η) * p + η * C * X)) := by field_simp [hη.ne']; ring
      rw [hp2, mul_one] at hspec; dsimp only [φ]
      exact Eq.symm <| calc (-1) * (C - p ^ (-1 / η)) + (lam - p) * -((-1 / η) * p ^ (-1 / η - 1))
          = -(C - a * p) + (lam - p) * ((1 / η) * a) := by rw [← hp1]; ring
        _ = (1 / η) * a * (lam - ((1 - η) * p + η * C * X)) := hspec
  have hg_cont : ContinuousOn g (Icc p₀ lam) := fun p hp ↦
    (hg_deriv p (hp₀.trans_le hp.1)).continuousAt.continuousWithinAt
  have hg_mono : StrictMonoOn g (Icc p₀ pStar) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc p₀ pStar)
      (hg_cont.mono (Icc_subset_Icc_right hpStar_ioo.2.le)) fun p hp ↦ ?_
    rw [interior_Icc] at hp; have hp_pos : 0 < p := hp₀.trans hp.1
    rw [(hg_deriv p hp_pos).deriv]
    exact mul_pos (mul_pos (one_div_pos.2 hη) (Real.rpow_pos_of_pos hp_pos _))
      (sub_pos.2 (hpStar_eq ▸ hφ_mono ⟨hp.1.le, hp.2.le.trans hpStar_ioo.2.le⟩ hpStar_icc hp.2))
  have hg_anti : StrictAntiOn g (Icc pStar lam) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc pStar lam)
      (hg_cont.mono (Icc_subset_Icc_left hpStar_ioo.1.le)) fun p hp ↦ ?_
    rw [interior_Icc] at hp; have hp_pos : 0 < p := hpStar_pos.trans hp.1
    rw [(hg_deriv p hp_pos).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (one_div_pos.2 hη) (Real.rpow_pos_of_pos hp_pos _))
      (sub_neg.2 (hpStar_eq ▸ hφ_mono hpStar_icc ⟨hpStar_ioo.1.le.trans hp.1.le, hp.2.le⟩ hp.1))
  have hg_p₀ : g p₀ = 0 := by
    dsimp only [g, p₀]; rw [← Real.rpow_mul hC.le, show (-η) * (-1 / η) = 1 by field_simp]; simp
  have hprof_le : ∀ p, 0 < p → p ≤ p₀ → onePartAggregatorProfit η C lam p = 0 := fun p hp hle ↦ by
    have hle' : p ^ (1 / η) ≤ C⁻¹ :=
      (rpow_neg_eta_inv_eta hC hη.ne') ▸ Real.rpow_le_rpow hp.le hle (by positivity)
    have hpow : C ≤ p ^ (-1 / η) := by
      rw [rpow_neg_inv_eq_inv hp.le]; exact (le_inv_comm₀ (Real.rpow_pos_of_pos hp _) hC).1 hle'
    rw [onePartAggregatorProfit_def, onePartProsumerOptX_def,
      max_eq_right (sub_nonpos.2 hpow), mul_zero]
  have hprof_gt : ∀ p, p₀ < p → onePartAggregatorProfit η C lam p = g p := fun p hp ↦ by
    have hlt' : C⁻¹ < p ^ (1 / η) :=
      (rpow_neg_eta_inv_eta hC hη.ne') ▸ Real.rpow_lt_rpow hp₀.le hp (by positivity)
    have hpow : p ^ (-1 / η) < C := by
      rw [rpow_neg_inv_eq_inv (hp₀.trans hp).le]
      exact (inv_lt_comm₀ hC (Real.rpow_pos_of_pos (hp₀.trans hp) _)).1 hlt'
    rw [onePartAggregatorProfit_def, onePartProsumerOptX_def, max_eq_left (sub_nonneg.2 hpow.le)]
  have hstrict : ∀ p ∈ Ioc 0 lam, p ≠ pStar →
      onePartAggregatorProfit η C lam p < onePartAggregatorProfit η C lam pStar := by
    intro p hp hne; rw [hprof_gt pStar hpStar_ioo.1]
    rcases le_or_gt p p₀ with hle₀ | hgt₀
    · rw [hprof_le p hp.1 hle₀, ← hg_p₀]
      exact hg_mono ⟨le_rfl, hpStar_ioo.1.le⟩ ⟨hpStar_ioo.1.le, le_rfl⟩ hpStar_ioo.1
    · rw [hprof_gt p hgt₀]
      rcases lt_or_gt_of_ne hne with hltp | hgtp
      · exact hg_mono ⟨hgt₀.le, hltp.le⟩ ⟨hpStar_ioo.1.le, le_rfl⟩ hltp
      · exact hg_anti ⟨le_rfl, hpStar_ioo.2.le⟩ ⟨hgtp.le, hp.2⟩ hgtp
  have hmax : IsMaxOn (onePartAggregatorProfit η C lam) (Ioc 0 lam) pStar := fun p hp ↦
    (eq_or_ne p pStar).elim (fun h ↦ h ▸ le_rfl) (fun hne ↦ (hstrict p hp hne).le)
  have huniq_max : ∀ p ∈ Ioc 0 lam,
      IsMaxOn (onePartAggregatorProfit η C lam) (Ioc 0 lam) p → p = pStar := fun p hp hpmax ↦ by
    by_contra hne
    have h1 : onePartAggregatorProfit η C lam pStar ≤ onePartAggregatorProfit η C lam p :=
      hpmax ⟨hpStar_pos, hpStar_ioo.2.le⟩
    linarith [hstrict p hp hne]
  exact ⟨pStar, ⟨hpStar_ioo, hmax, hpStar_eq, huniq_max⟩, fun p ⟨hp_ioo, hpmax, _, _⟩ ↦
    huniq_max p ⟨hp₀.trans hp_ioo.1, hp_ioo.2.le⟩ hpmax⟩

/-- Under logarithmic utility (`η = 1`) and `lam⁻¹ < C`, the unique one-part optimal price is
`p* = √(lam / C)` with prosumer response `x*(p*) = C - √(C / lam)`. -/
theorem onePartLogOpt {C lam : ℝ} (hlam : 0 < lam) (hlt : lam ^ (-1 : ℝ) < C) :
    let pStar : ℝ := Real.sqrt (lam / C)
    pStar ∈ Ioo (C ^ (-1 : ℝ)) lam ∧
    IsMaxOn (onePartAggregatorProfit 1 C lam) (Ioc 0 lam) pStar ∧
    (∀ p ∈ Ioc 0 lam, IsMaxOn (onePartAggregatorProfit 1 C lam) (Ioc 0 lam) p → p = pStar) ∧
    onePartProsumerOptX 1 C pStar = C - Real.sqrt (C / lam) ∧
    (1 - (1 : ℝ)) * pStar + 1 * C * pStar ^ (1 + 1 / (1 : ℝ)) = lam := by
  intro pStar
  have hC : 0 < C := (Real.rpow_pos_of_pos hlam (-1 : ℝ)).trans hlt
  obtain ⟨q, ⟨hq_ioo, hq_max, hq_foc, hq_uniq⟩, _⟩ :=
    existsUnique_onePartAggregatorOpt zero_lt_one hlam (by simpa using hlt)
  have hpStar_pos : 0 < pStar := Real.sqrt_pos.2 (div_pos hlam hC)
  have hlt1 : lam⁻¹ < C := by simpa [Real.rpow_neg_one] using hlt
  have hClam : 1 < C * lam := by
    simpa [inv_mul_cancel₀ hlam.ne'] using mul_lt_mul_of_pos_right hlt1 hlam
  have hpStar_ioo : pStar ∈ Ioo (C ^ (-1 : ℝ)) lam := by
    constructor
    · rw [Real.rpow_neg_one, ← Real.sqrt_sq (inv_nonneg.2 hC.le)]
      refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
      rw [inv_pow, lt_div_iff₀ hC, show (C ^ 2)⁻¹ * C = C⁻¹ by field_simp]
      exact (inv_lt_comm₀ hC hlam).2 hlt1
    · rw [← Real.sqrt_sq hlam.le]
      exact Real.sqrt_lt_sqrt (div_pos hlam hC).le (by rw [div_lt_iff₀ hC]; nlinarith)
  have hpStar_foc : (1 - (1 : ℝ)) * pStar + 1 * C * pStar ^ (1 + 1 / (1 : ℝ)) = lam := by
    rw [sub_self, zero_mul, zero_add, one_mul, show (1 + 1 / (1 : ℝ)) = (2 : ℝ) by norm_num,
      Real.rpow_two, Real.sq_sqrt (div_pos hlam hC).le]; field_simp
  have hq_sq : C * q ^ 2 = lam := by
    have h := hq_foc
    rw [sub_self, zero_mul, zero_add, one_mul, show (1 + 1 / (1 : ℝ)) = (2 : ℝ) by norm_num,
      Real.rpow_two] at h
    exact h
  have hp_eq_q : pStar = q := by
    have hq_pos : 0 < q := (Real.rpow_pos_of_pos hC (-1 : ℝ)).trans hq_ioo.1
    rw [← Real.sqrt_sq hq_pos.le, show q ^ 2 = lam / C by rw [← hq_sq]; field_simp]
  have hx_eq : onePartProsumerOptX 1 C pStar = C - Real.sqrt (C / lam) := by
    rw [onePartProsumerOptX_def, show (-1 / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    have hinv : pStar⁻¹ = Real.sqrt (C / lam) := by
      dsimp only [pStar]; rw [← Real.sqrt_inv, inv_div]
    rw [hinv]
    have hmem : C⁻¹ < pStar := by simpa [Real.rpow_neg_one] using hpStar_ioo.1
    exact max_eq_left (sub_nonneg.2 (hinv ▸ ((inv_lt_comm₀ hpStar_pos hC).2 hmem).le))
  rw [← hp_eq_q] at hq_max hq_uniq
  exact ⟨hpStar_ioo, hq_max, hq_uniq, hx_eq, hpStar_foc⟩

/-- Induced inverse supply function `p_A(x) = C / (C - x) ^ 2` for `η = 1` under one-part
pricing. -/
noncomputable def onePartInvSupply (C x : ℝ) : ℝ :=
  C / (C - x) ^ 2

theorem onePartInvSupply_def (C x : ℝ) :
    onePartInvSupply C x = C / (C - x) ^ 2 := rfl

/-- `onePartInvSupply C` is the left inverse of the logarithmic one-part supply function
`lam ↦ onePartProsumerOptX 1 C (√(lam / C))` on `{lam | 0 < lam ∧ lam⁻¹ < C}`. -/
theorem onePartInvSupply_onePartLogOptX {C lam : ℝ} (hlam : 0 < lam)
    (hlt : lam ^ (-1 : ℝ) < C) :
    onePartInvSupply C (onePartProsumerOptX 1 C (Real.sqrt (lam / C))) = lam := by
  have hC : 0 < C := (Real.rpow_pos_of_pos hlam (-1 : ℝ)).trans hlt
  have hx := (onePartLogOpt hlam hlt).2.2.2.1
  rw [hx, onePartInvSupply_def, sub_sub_cancel, Real.sq_sqrt (div_pos hC hlam).le]
  field_simp

/-- `onePartInvSupply C` is the right inverse of the logarithmic one-part supply function on
`[0, C)`: setting `lam = onePartInvSupply C x` yields `onePartProsumerOptX 1 C (√(lam / C)) = x`. -/
theorem onePartLogOptX_onePartInvSupply {C x : ℝ} (hx0 : 0 ≤ x) (hxC : x < C) :
    onePartProsumerOptX 1 C (Real.sqrt (onePartInvSupply C x / C)) = x := by
  have hC : 0 < C := hx0.trans_lt hxC
  have hCx : 0 < C - x := sub_pos.2 hxC
  have hdiv : onePartInvSupply C x / C = ((C - x)⁻¹) ^ 2 := by
    rw [onePartInvSupply_def]
    field_simp
  rw [hdiv, Real.sqrt_sq (inv_nonneg.2 hCx.le), onePartProsumerOptX_def,
    show (-1 / (1 : ℝ)) = (-1 : ℝ) by norm_num, Real.rpow_neg_one, inv_inv, sub_sub_cancel,
    max_eq_left hx0]

/-- For `0 ≤ x < C`, `onePartInvSupply C` is interval integrable on `[0, x]` with exact integral
`x / (C - x)`. -/
theorem integral_onePartInvSupply {C x : ℝ} (hx0 : 0 ≤ x) (hxC : x < C) :
    IntervalIntegrable (onePartInvSupply C) volume 0 x ∧
      ∫ t in (0 : ℝ)..x, onePartInvSupply C t = x / (C - x) := by
  have hcont : ContinuousOn (onePartInvSupply C) (uIcc 0 x) := by
    rw [uIcc_of_le hx0]
    exact continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2) fun t ht ↦
      pow_ne_zero 2 (sub_pos.2 (lt_of_le_of_lt ht.2 hxC)).ne'
  have hint : IntervalIntegrable (onePartInvSupply C) volume 0 x := hcont.intervalIntegrable
  have hderiv : ∀ t ∈ uIcc 0 x, HasDerivAt (fun s ↦ s / (C - s)) (onePartInvSupply C t) t := by
    intro t ht; rw [uIcc_of_le hx0] at ht
    have hne : C - t ≠ 0 := (sub_pos.2 (lt_of_le_of_lt ht.2 hxC)).ne'
    have hsub : HasDerivAt (fun s : ℝ ↦ C - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub C
    have hd : HasDerivAt (fun s : ℝ ↦ s / (C - s))
        ((1 * (C - t) - t * (-1)) / (C - t) ^ 2) t := (hasDerivAt_id t).div hsub hne
    rwa [show (1 * (C - t) - t * (-1)) / (C - t) ^ 2 = onePartInvSupply C t by
      rw [onePartInvSupply_def]; field_simp; ring] at hd
  exact ⟨hint, by simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint⟩

/-- One-part ISO dispatch cost `c(y) + ∫_0^x p_A(t) dt` using the induced inverse supply
integral. -/
noncomputable def onePartCost (C α β x y : ℝ) : ℝ :=
  quadGenCost α β y + ∫ t in (0 : ℝ)..x, onePartInvSupply C t

theorem onePartCost_def (C α β x y : ℝ) :
    onePartCost C α β x y = quadGenCost α β y + ∫ t in (0 : ℝ)..x, onePartInvSupply C t := rfl

/-- Closed-form one-part dispatch cost `C_O(x, y) = α y^2 + β y + x / (C - x)`. -/
noncomputable def onePartDispatchCost (C α β x y : ℝ) : ℝ :=
  quadGenCost α β y + x / (C - x)

theorem onePartDispatchCost_def (C α β x y : ℝ) :
    onePartDispatchCost C α β x y = quadGenCost α β y + x / (C - x) := rfl

/-- For `0 ≤ x < C`, the integral cost `onePartCost` coincides with `onePartDispatchCost`. -/
theorem onePartCost_eq_onePartDispatchCost {C α β x y : ℝ} (hx0 : 0 ≤ x) (hxC : x < C) :
    onePartCost C α β x y = onePartDispatchCost C α β x y := by
  rw [onePartCost_def, onePartDispatchCost_def, (integral_onePartInvSupply hx0 hxC).2]

/-- At the benchmark parameters (`η = 1, α = 0.01, β = 1, Dbar = 100, C = 50, Z = 1000`,
`yHi = 1000`), the one-part cost minimization problem admits a minimizer `(x_O, y_O)` on
`0 ≤ x < 50, 0 ≤ y ≤ 1000, 100 - x - y = 0`, every such minimizer satisfies `40 < x_O < 46`,
strictly improves social welfare over no-DER participation (`W_N* < W_A(x_O, 0, y_O)`), yet incurs
strictly lower social welfare than `(x = 49, d = 0, y = 51)` while exhibiting
`PoAg = C_O(x_O, y_O) / (-W_A*) > 1`. -/
theorem onePart_strict_efficiency_loss_witness :
    let S : Set (ℝ × ℝ) :=
      { q | 0 ≤ q.1 ∧ q.1 < 50 ∧ 0 ≤ q.2 ∧ q.2 ≤ 1000 ∧ 100 - q.1 - q.2 = 0 }
    (∃ q ∈ S, IsMinOn (fun p : ℝ × ℝ ↦ onePartDispatchCost 50 0.01 1 p.1 p.2) S q) ∧
    (∀ x_O y_O : ℝ, (x_O, y_O) ∈ S →
      IsMinOn (fun p : ℝ × ℝ ↦ onePartDispatchCost 50 0.01 1 p.1 p.2) S (x_O, y_O) →
      40 < x_O ∧ x_O < 46 ∧
      IsExAggFeasible 1000 50 1000 100 x_O 0 y_O ∧
      IsExAggFeasible 1000 50 1000 100 49 0 51 ∧
      exNoDerOptWelfare 1 0.01 1 1000 50 1000 100 <
        exAggWelfare 1 0.01 1 50 x_O 0 y_O ∧
      exAggWelfare 1 0.01 1 50 x_O 0 y_O < exAggWelfare 1 0.01 1 50 49 0 51 ∧
      1 < onePartDispatchCost 50 0.01 1 x_O y_O /
        (-exAggOptWelfare 1 0.01 1 1000 50 1000 100)) := by
  intro S
  let f : ℝ → ℝ := fun x ↦ onePartDispatchCost 50 0.01 1 x (100 - x)
  have hf_val45 : f 45 = 94.25 := by
    dsimp only [f]; rw [onePartDispatchCost_def, quadGenCost_def]; norm_num
  have hf_val46 : f 46 = 94.66 := by
    dsimp only [f]; rw [onePartDispatchCost_def, quadGenCost_def]; norm_num
  have h45_mem : (45, 55) ∈ S := ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hf_deriv : ∀ x, x < 50 →
      HasDerivAt f (50 / (50 - x) ^ 2 - (0.02 * (100 - x) + 1)) x := fun x hx ↦ by
    have hne : 50 - x ≠ 0 := (sub_pos.2 hx).ne'
    have hsub1 : HasDerivAt (fun t : ℝ ↦ 100 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (100 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ ↦ 0.01 * (100 - t) ^ 2 + (100 - t))
        (-(0.02 * (100 - x) + 1)) x := by
      convert ((hsub1.pow 2).const_mul (0.01 : ℝ)).add hsub1 using 1; norm_num; ring
    have hsub2 : HasDerivAt (fun t : ℝ ↦ 50 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub (50 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ t / (50 - t))
        ((1 * (50 - x) - x * (-1)) / (50 - x) ^ 2) x := (hasDerivAt_id x).div hsub2 hne
    have hf_eq : f = (fun t ↦ 0.01 * (100 - t) ^ 2 + (100 - t)) + (fun t ↦ t / (50 - t)) := by
      ext t; dsimp only [f]; rw [onePartDispatchCost_def, quadGenCost_def, Pi.add_apply]; ring
    rw [hf_eq]; convert h1.add h2 using 1; field_simp; ring
  have hf_cont_sub : ∀ b, b < 50 → ContinuousOn f (Icc 0 b) := fun b hb x hx ↦
    (hf_deriv x (lt_of_le_of_lt hx.2 hb)).continuousAt.continuousWithinAt
  have hf_ge46 : ∀ x, 46 ≤ x → x < 50 → 94.66 ≤ f x := fun x hx46 hx50 ↦ by
    have hmono : MonotoneOn f (Icc 46 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 46 x)
        ((hf_cont_sub x hx50).mono (Icc_subset_Icc_left (by norm_num)))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hf_deriv t (lt_trans ht.2 hx50)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hf_deriv t (lt_trans ht.2 hx50)).deriv]
      have hgap_pos : 0 < 50 - t := sub_pos.2 (lt_trans ht.2 hx50)
      have hdiv : (50 / 16 : ℝ) ≤ 50 / (50 - t) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hgap_pos) (by nlinarith [ht.1])
      linarith [ht.1]
    exact hf_val46 ▸ hmono (left_mem_Icc.2 hx46) (right_mem_Icc.2 hx46) hx46
  have hex : ∃ q ∈ S, IsMinOn (fun p : ℝ × ℝ ↦ onePartDispatchCost 50 0.01 1 p.1 p.2) S q := by
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨(45 : ℝ), by norm_num, by norm_num⟩ (hf_cont_sub 46 (by norm_num))
    refine ⟨(x₀, 100 - x₀), ⟨hx₀_mem.1, lt_of_le_of_lt hx₀_mem.2 (by norm_num),
      by linarith [hx₀_mem.2], by linarith [hx₀_mem.1], by ring⟩, fun ⟨x, y⟩ hxy ↦ ?_⟩
    have hy : y = 100 - x := by linarith [hxy.2.2.2.2]
    dsimp only; rw [hy]; change f x₀ ≤ f x
    rcases le_or_gt x 46 with hx_le | hx_gt
    · exact hx₀_min ⟨hxy.1, hx_le⟩
    · have h45 : f x₀ ≤ f 45 := hx₀_min ⟨by norm_num, by norm_num⟩
      rw [hf_val45] at h45; exact h45.trans (by linarith [hf_ge46 x hx_gt.le hxy.2.1])
  have hlog50 : Real.log 50 < 4 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num,
      Real.exp_nat_mul]
    have hexp4 : (2.7182818283 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr; exact Real.exp_one_gt_d9
    linarith [show (50 : ℝ) < (2.7182818283 : ℝ) ^ 4 by norm_num]
  refine ⟨hex, fun x_O y_O hmem hmin ↦ ?_⟩
  have hy_eq : y_O = 100 - x_O := by linarith [hmem.2.2.2.2]
  have hfO_le : f x_O ≤ f 45 := by
    dsimp only [f]; rw [← hy_eq, show (100 - 45 : ℝ) = 55 by norm_num]; exact hmin h45_mem
  have hx_gt40 : 40 < x_O := by
    by_contra hle; push Not at hle
    have hdiv_nn : 0 ≤ x_O / (50 - x_O) := div_nonneg hmem.1 (sub_pos.2 hmem.2.1).le
    have hf_ge96 : 96 ≤ f x_O := by
      dsimp only [f]; rw [onePartDispatchCost_def, quadGenCost_def]
      nlinarith [hle, hdiv_nn]
    linarith [hf_val45]
  have hx_lt46 : x_O < 46 := by
    by_contra hge; push Not at hge
    linarith [hf_ge46 x_O hge hmem.2.1]
  have hfeasO : IsExAggFeasible 1000 50 1000 100 x_O 0 y_O :=
    (isExAggFeasible_iff _ _ _ _ _ _ _).2 ⟨(isAggProsumerFeasible_iff _ _ _ _).2
      ⟨⟨hmem.1, hmem.2.1.le⟩, ⟨le_rfl, by linarith [hmem.1]⟩⟩,
      by linarith [hmem.2.1], ⟨hmem.2.2.1, hmem.2.2.2.1⟩, by linarith [hmem.2.2.2.2]⟩
  obtain ⟨hfeas49, hW49, hA_lb, hA_ub⟩ := exAggBench49
  have hy54 : 54 < y_O := by linarith
  have hcost : 83.16 < 0.01 * y_O ^ 2 + 1 * y_O := by nlinarith [hy54]
  have hWO : exAggWelfare 1 0.01 1 50 x_O 0 y_O < -77.01 := by
    rw [exAggWelfare_def, isoelasticUtility_one, quadGenCost_def]
    have hlog_le : Real.log (0 + 50 - x_O) ≤ Real.log 50 :=
      Real.log_le_log (by linarith [hmem.2.1]) (by linarith [hmem.1])
    exact (sub_lt_sub (hlog_le.trans_lt hlog50) hcost).trans (by norm_num)
  have hWN_lt : exNoDerOptWelfare 1 0.01 1 1000 50 1000 100 <
      exAggWelfare 1 0.01 1 50 x_O 0 y_O := by
    rw [exAggWelfare_def, isoelasticUtility_one, quadGenCost_def]
    have hlog_nn : 0 ≤ Real.log (0 + 50 - x_O) := Real.log_nonneg (by linarith)
    have hcost_le : 0.01 * y_O ^ 2 + 1 * y_O ≤ 96 := by nlinarith [hx_gt40, hy_eq]
    calc exNoDerOptWelfare 1 0.01 1 1000 50 1000 100
        ≤ -151 := exNoDerBench_ub
      _ < 0 - 96 := by norm_num
      _ ≤ Real.log (0 + 50 - x_O) - (0.01 * y_O ^ 2 + 1 * y_O) := sub_le_sub hlog_nn hcost_le
  have hpoag : 1 < onePartDispatchCost 50 0.01 1 x_O y_O /
      (-exAggOptWelfare 1 0.01 1 1000 50 1000 100) := by
    refine (one_lt_div (by linarith)).2 ?_
    rw [onePartDispatchCost_def, quadGenCost_def]
    linarith [div_nonneg hmem.1 (sub_pos.2 hmem.2.1).le]
  exact ⟨hx_gt40, hx_lt46, hfeasO, hfeas49, hWN_lt, hW49 ▸ hWO, hpoag⟩

end OnePartPricing

end Papers.arxiv_2103_14254
