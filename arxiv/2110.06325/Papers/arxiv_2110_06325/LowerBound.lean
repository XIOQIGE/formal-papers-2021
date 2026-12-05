module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudeep Salgia, Qing Zhao, Lang Tong, "As
   Easy as ABC: Adaptive Binning Coincidence Test for Uniformity Testing", arXiv:2110.06325,
   https://arxiv.org/abs/2110.06325. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.Renyi.Hellinger
public import PaperLib.InformationTheory.FDivergence.Basic
public import Papers.arxiv_2110_06325.ContinuousDefs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Sample Complexity Lower Bound for Continuous Uniformity Testing

Proof of the minimax sample-complexity lower bound `Ω(ε^{-5/2})` (Theorem 3,
`\label{thm:lower_bound}`) for `L`-Lipschitz continuous uniformity testing on `[0, 1]` from
S. Salgia, Q. Zhao, and L. Tong, "As Easy as ABC: Adaptive Binning Coincidence Test for Uniformity
Testing" (`arXiv:2110.06325v1`).

## Main declarations

- `Papers.arxiv_2110_06325.bumpDensity`, `Papers.arxiv_2110_06325.lowerBoundDensity`:
  piecewise-linear `L`-Lipschitz tent perturbation family `Q` on `[0, 1]` of size `2 ^ k`.
- `Papers.arxiv_2110_06325.isUnitIntervalLipDensity_lowerBoundDensity`,
  `Papers.arxiv_2110_06325.tvDist_lowerBoundDensity_uniform`: membership of every member of `Q`
  in `continuousAltSet L ε` with exact total variation distance `L / (8 * k)`.
- `Papers.arxiv_2110_06325.lowerBoundMixSampleMeasure`,
  `Papers.arxiv_2110_06325.poissonizedUniform`,
  `Papers.arxiv_2110_06325.poissonizedMix`: `Po(2n)` Poissonized null and uniform-mixture laws.
- `Papers.arxiv_2110_06325.poissonMeasure_ge_half`,
  `Papers.arxiv_2110_06325.chiSqDiv_poissonizedMix_le`: `Po(2n)` tail bound and exact `χ²`
  product upper bound `exp(n² L⁴ Δ⁵ / 36) - 1`.
- `Papers.arxiv_2110_06325.continuous_uniformity_lower_bound`,
  `Papers.arxiv_2110_06325.continuous_uniformity_lower_bound_bool`: Theorem 3 (`Ω(ε^{-5/2})`
  sample-complexity lower bound) for arbitrary randomized and deterministic tests.

## Source correspondence

- `continuous_distributions.tex` (`\label{thm:lower_bound}`) and `appendix.tex`
  (`\label{proof:theorem_lower_bound}`) of `arXiv:2110.06325v1`.

## Formalization notes

See `README.md#formalization-notes` (`p_{±1} = Δ ± L Δ² / 4`, not `Δ ± L Δ² / 2`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

namespace Papers.arxiv_2110_06325

/-! ### Construction of the Adversarial Density Family `Q` -/

/-- Tent-perturbation bump density `f_w(x)` on `[0, Δ]` with slope `± w * L`. -/
def bumpDensity (L Δ w x : ℝ) : ℝ :=
  if x ∈ Set.Icc 0 (Δ / 2) then 1 + w * L * x
  else if x ∈ Set.Ioc (Δ / 2) Δ then 1 + w * L * (Δ - x)
  else 0

/-- Definitional unfolding of `bumpDensity`. -/
lemma bumpDensity_def (L Δ w x : ℝ) :
    bumpDensity L Δ w x =
      if x ∈ Set.Icc 0 (Δ / 2) then 1 + w * L * x
      else if x ∈ Set.Ioc (Δ / 2) Δ then 1 + w * L * (Δ - x)
      else 0 := by rfl

private lemma bumpDensity_of_mem_Icc_left {L Δ w x : ℝ} (hx : x ∈ Set.Icc 0 (Δ / 2)) :
    bumpDensity L Δ w x = 1 + w * L * x := by
  rw [bumpDensity_def]; simp [hx]

private lemma bumpDensity_of_mem_Icc_right {L Δ w x : ℝ} (hΔ : 0 < Δ)
    (hx : x ∈ Set.Icc (Δ / 2) Δ) :
    bumpDensity L Δ w x = 1 + w * L * (Δ - x) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [bumpDensity_of_mem_Icc_left ⟨by linarith, le_rfl⟩]; ring
  · have hnot : ¬ x ∈ Set.Icc 0 (Δ / 2) := fun h ↦ absurd h.2 (not_le.mpr hgt)
    rw [bumpDensity_def]; simp [hnot, hgt, hx.2]

private lemma measurable_bumpDensity (L Δ w : ℝ) : Measurable (bumpDensity L Δ w) := by
  rw [show bumpDensity L Δ w = fun x ↦ if x ∈ Set.Icc 0 (Δ / 2) then 1 + w * L * x
    else if x ∈ Set.Ioc (Δ / 2) Δ then 1 + w * L * (Δ - x) else 0 from
      funext (bumpDensity_def L Δ w)]
  exact Measurable.ite measurableSet_Icc (by fun_prop)
    (Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const)

private lemma bumpDensity_nonneg {L Δ w x : ℝ} (hL : 0 ≤ L) (hΔ : 0 < Δ)
    (hw : |w| ≤ 1) (hbound : L * Δ / 2 ≤ 1) : 0 ≤ bumpDensity L Δ w x := by
  by_cases hx1 : x ∈ Set.Icc 0 (Δ / 2)
  · rw [bumpDensity_of_mem_Icc_left hx1]
    have h1 : |w * L * x| ≤ L * Δ / 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg hx1.1]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hw hL) hx1.2 hx1.1 (by positivity)).trans_eq
        (by ring)
    linarith [(abs_le.mp h1).1]
  · by_cases hx2 : x ∈ Set.Ioc (Δ / 2) Δ
    · rw [bumpDensity_of_mem_Icc_right hΔ ⟨hx2.1.le, hx2.2⟩]
      have h1 : |w * L * (Δ - x)| ≤ L * Δ / 2 := by
        have hdx : 0 ≤ Δ - x := sub_nonneg.mpr hx2.2
        rw [abs_mul, abs_mul, abs_of_nonneg hL, abs_of_nonneg hdx]
        have hbd : |w| * L * (Δ - x) ≤ (1 * L) * (Δ / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hw hL) (by linarith [hx2.1]) hdx (by positivity)
        exact hbd.trans_eq (by ring)
      linarith [(abs_le.mp h1).1]
    · rw [bumpDensity_def]; simp [hx1, hx2]

private lemma lipschitzOnWith_Icc_trans {L : ℝ≥0} {f : ℝ → ℝ} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hf1 : LipschitzOnWith L f (Set.Icc a b))
    (hf2 : LipschitzOnWith L f (Set.Icc b c)) : LipschitzOnWith L f (Set.Icc a c) := by
  rw [lipschitzOnWith_iff_dist_le_mul] at hf1 hf2 ⊢
  have hcross : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc b c, dist (f u) (f v) ≤ (L : ℝ) * dist u v :=
    fun u hu v hv ↦ by
      calc dist (f u) (f v) ≤ dist (f u) (f b) + dist (f b) (f v) := dist_triangle _ _ _
        _ ≤ (L : ℝ) * dist u b + (L : ℝ) * dist b v :=
          add_le_add (hf1 u hu b ⟨hab, le_rfl⟩) (hf2 b ⟨le_rfl, hbc⟩ v hv)
        _ = (L : ℝ) * dist u v := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2),
            abs_of_nonpos (sub_nonpos.mpr hv.1), abs_of_nonpos (sub_nonpos.mpr (hu.2.trans hv.1))]
          ring
  intro x hx y hy
  rcases le_or_gt x b with hxb | hbx <;> rcases le_or_gt y b with hyb | hby
  · exact hf1 x ⟨hx.1, hxb⟩ y ⟨hy.1, hyb⟩
  · exact hcross x ⟨hx.1, hxb⟩ y ⟨hby.le, hy.2⟩
  · rw [dist_comm, dist_comm x y]; exact hcross y ⟨hy.1, hyb⟩ x ⟨hbx.le, hx.2⟩
  · exact hf2 x ⟨hbx.le, hx.2⟩ y ⟨hby.le, hy.2⟩

private lemma lipschitzOnWith_bumpDensity {L : ℝ≥0} {Δ w : ℝ} (hΔ : 0 < Δ) (hw : |w| ≤ 1) :
    LipschitzOnWith L (bumpDensity L Δ w) (Set.Icc 0 Δ) := by
  have h1 : LipschitzOnWith L (bumpDensity L Δ w) (Set.Icc 0 (Δ / 2)) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [bumpDensity_of_mem_Icc_left hx, bumpDensity_of_mem_Icc_left hy,
        Real.dist_eq, Real.dist_eq,
        show 1 + w * L * x - (1 + w * L * y) = w * (L * (x - y)) by ring,
        abs_mul, abs_mul, abs_of_nonneg L.coe_nonneg]
      simpa using mul_le_mul_of_nonneg_right hw (mul_nonneg L.coe_nonneg (abs_nonneg (x - y)))
  have h2 : LipschitzOnWith L (bumpDensity L Δ w) (Set.Icc (Δ / 2) Δ) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [bumpDensity_of_mem_Icc_right hΔ hx, bumpDensity_of_mem_Icc_right hΔ hy,
        Real.dist_eq, Real.dist_eq,
        show 1 + w * L * (Δ - x) - (1 + w * L * (Δ - y)) = (-w) * (L * (x - y)) by ring,
        abs_mul, abs_neg, abs_mul, abs_of_nonneg L.coe_nonneg]
      simpa using mul_le_mul_of_nonneg_right hw (mul_nonneg L.coe_nonneg (abs_nonneg (x - y)))
  exact lipschitzOnWith_Icc_trans (by linarith) (by linarith) h1 h2

private lemma integral_symm_quad_piece {g : ℝ → ℝ} {Δ a b c : ℝ} (hΔ : 0 < Δ)
    (hg1 : ∀ x ∈ Set.Icc 0 (Δ / 2), g x = a + b * x + c * x ^ 2)
    (hg2 : ∀ x ∈ Set.Icc (Δ / 2) Δ, g x = a + b * (Δ - x) + c * (Δ - x) ^ 2) :
    ∫ x in (0 : ℝ)..Δ, g x = a * Δ + b * Δ ^ 2 / 4 + c * Δ ^ 3 / 12 := by
  let P : ℝ → ℝ := fun t ↦ a * t + b * t ^ 2 / 2 + c * t ^ 3 / 3
  let Q : ℝ → ℝ := fun t ↦ a + b * t + c * t ^ 2
  have hP : ∀ t : ℝ, HasDerivAt P (Q t) t := fun t ↦ by
    have h := (((hasDerivAt_id t).const_mul a).add (((hasDerivAt_pow 2 t).const_mul b).div_const
      2)).add (((hasDerivAt_pow 3 t).const_mul c).div_const 3)
    convert h using 1
    · ext x; simp [P]
    · dsimp only [Q]; ring
  have hleft : ∫ x in (0 : ℝ)..(Δ / 2), g x = P (Δ / 2) - P 0 := by
    rw [intervalIntegral.integral_congr fun x hx ↦
      hg1 x (by rwa [uIcc_of_le (by linarith)] at hx)]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hP x)
      (Continuous.intervalIntegrable (by fun_prop) 0 (Δ / 2))
  have hright : ∫ x in (Δ / 2)..Δ, g x = (-P 0) - (-P (Δ / 2)) := by
    rw [intervalIntegral.integral_congr fun x hx ↦
      hg2 x (by rwa [uIcc_of_le (by linarith)] at hx)]
    have hderiv : ∀ x : ℝ, HasDerivAt (fun t ↦ -P (Δ - t)) (Q (Δ - x)) x := fun x ↦ by
      have hd := ((hP (Δ - x)).comp x ((hasDerivAt_id x).const_sub Δ)).neg
      rwa [show -(Q (Δ - x) * -1) = Q (Δ - x) by ring] at hd
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (by fun_prop) (Δ / 2) Δ)
    rwa [sub_self, show Δ - Δ / 2 = Δ / 2 by ring] at hsub
  have hi1 : IntervalIntegrable g volume 0 (Δ / 2) :=
    (Continuous.intervalIntegrable (by fun_prop : Continuous Q) 0 (Δ / 2)).congr fun x hx ↦
      (hg1 x (by rw [uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩)).symm
  have hi2 : IntervalIntegrable g volume (Δ / 2) Δ :=
    (Continuous.intervalIntegrable (by fun_prop : Continuous fun x ↦ Q (Δ - x))
      (Δ / 2) Δ).congr fun x hx ↦
        (hg2 x (by rw [uIoc_of_le (by linarith)] at hx; exact ⟨hx.1.le, hx.2⟩)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hleft, hright]
  simp only [P]; ring

/-- Integral of `bumpDensity L Δ 1` over `[0, Δ]` equals `Δ + L * Δ ^ 2 / 4`. -/
theorem integral_bumpDensity_one {L Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ 1 x = Δ + L * Δ ^ 2 / 4 :=
  (integral_symm_quad_piece (g := bumpDensity L Δ 1) (a := 1) (b := L) (c := 0) hΔ
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_left hx]; ring)
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_right hΔ hx]; ring)).trans (by ring)

/-- Integral of `bumpDensity L Δ (-1)` over `[0, Δ]` equals `Δ - L * Δ ^ 2 / 4`. -/
theorem integral_bumpDensity_neg_one {L Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ (-1) x = Δ - L * Δ ^ 2 / 4 :=
  (integral_symm_quad_piece (g := bumpDensity L Δ (-1)) (a := 1) (b := -L) (c := 0) hΔ
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_left hx]; ring)
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_right hΔ hx]; ring)).trans (by ring)

/-- Integral of `(bumpDensity L Δ 1) ^ 2` over `[0, Δ]` equals
`Δ + L * Δ ^ 2 / 2 + L ^ 2 * Δ ^ 3 / 12`. -/
theorem integral_bumpDensity_sq_one {L Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ 1 x ^ 2 = Δ + L * Δ ^ 2 / 2 + L ^ 2 * Δ ^ 3 / 12 :=
  (integral_symm_quad_piece (g := fun x ↦ bumpDensity L Δ 1 x ^ 2)
    (a := 1) (b := 2 * L) (c := L ^ 2) hΔ
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_left hx]; ring)
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_right hΔ hx]; ring)).trans (by ring)

/-- Integral of `(bumpDensity L Δ (-1)) ^ 2` over `[0, Δ]` equals
`Δ - L * Δ ^ 2 / 2 + L ^ 2 * Δ ^ 3 / 12`. -/
theorem integral_bumpDensity_sq_neg_one {L Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ (-1) x ^ 2 = Δ - L * Δ ^ 2 / 2 + L ^ 2 * Δ ^ 3 / 12 :=
  (integral_symm_quad_piece (g := fun x ↦ bumpDensity L Δ (-1) x ^ 2)
    (a := 1) (b := -(2 * L)) (c := L ^ 2) hΔ
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_left hx]; ring)
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_right hΔ hx]; ring)).trans (by ring)

/-- Integral of `bumpDensity L Δ 1 * bumpDensity L Δ (-1)` over `[0, Δ]` equals
`Δ - L ^ 2 * Δ ^ 3 / 12`. -/
theorem integral_bumpDensity_mul {L Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ x in (0 : ℝ)..Δ, bumpDensity L Δ 1 x * bumpDensity L Δ (-1) x =
      Δ - L ^ 2 * Δ ^ 3 / 12 :=
  (integral_symm_quad_piece (g := fun x ↦ bumpDensity L Δ 1 x * bumpDensity L Δ (-1) x)
    (a := 1) (b := 0) (c := -L ^ 2) hΔ
    (fun x hx ↦ by rw [bumpDensity_of_mem_Icc_left hx, bumpDensity_of_mem_Icc_left hx]; ring)
    (fun x hx ↦ by
      rw [bumpDensity_of_mem_Icc_right hΔ hx, bumpDensity_of_mem_Icc_right hΔ hx]; ring)).trans
    (by ring)

private lemma integral_abs_bumpDensity_sub_one {L Δ w : ℝ} (hL : 0 ≤ L) (hΔ : 0 < Δ)
    (hw : w = 1 ∨ w = -1) :
    ∫ x in (0 : ℝ)..Δ, |bumpDensity L Δ w x - 1| = L * Δ ^ 2 / 4 :=
  (integral_symm_quad_piece (g := fun x ↦ |bumpDensity L Δ w x - 1|) (a := 0) (b := L) (c := 0) hΔ
    (fun x hx ↦ by
      rw [bumpDensity_of_mem_Icc_left hx]
      rcases hw with rfl | rfl
      · simp [abs_of_nonneg (mul_nonneg hL hx.1)]
      · rw [show 1 + -1 * L * x - 1 = -(L * x) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hL hx.1)]; ring)
    (fun x hx ↦ by
      rw [bumpDensity_of_mem_Icc_right hΔ hx]
      rcases hw with rfl | rfl
      · simp [abs_of_nonneg (mul_nonneg hL (sub_nonneg.mpr hx.2))]
      · rw [show 1 + -1 * L * (Δ - x) - 1 = -(L * (Δ - x)) by ring, abs_neg,
          abs_of_nonneg (mul_nonneg hL (sub_nonneg.mpr hx.2))]; ring)).trans (by ring)

/-- Piecewise `L`-Lipschitz adversarial density `f_q` indexed by `z : Fin k → Bool` on `[0, 1]`. -/
def lowerBoundDensity (L : ℝ≥0) (k : ℕ) (z : Fin k → Bool) (x : ℝ) : ℝ :=
  if hk : 0 < k then
    let _ : NeZero (2 * k) := ⟨by omega⟩
    if x ∈ Set.Icc (0 : ℝ) 1 then
      let i := binIndex (2 * k) x
      let j : Fin k := ⟨i.1 / 2, by omega⟩
      let w : ℝ := if xor (z j) (decide (i.1 % 2 = 1)) then 1 else -1
      bumpDensity L ((1 : ℝ) / (2 * k)) w (x - (i : ℝ) / (2 * k))
    else 0
  else 0

/-- Definitional unfolding of `lowerBoundDensity`. -/
lemma lowerBoundDensity_def (L : ℝ≥0) (k : ℕ) (z : Fin k → Bool) (x : ℝ) :
    lowerBoundDensity L k z x =
      if hk : 0 < k then
        let _ : NeZero (2 * k) := ⟨by omega⟩
        if x ∈ Set.Icc (0 : ℝ) 1 then
          let i := binIndex (2 * k) x
          let j : Fin k := ⟨i.1 / 2, by omega⟩
          let w : ℝ := if xor (z j) (decide (i.1 % 2 = 1)) then 1 else -1
          bumpDensity L ((1 : ℝ) / (2 * k)) w (x - (i : ℝ) / (2 * k))
        else 0
      else 0 := by rfl

private def pairSign {k : ℕ} (z : Fin k → Bool) (i : ℕ) : ℝ :=
  if h : i / 2 < k then
    if xor (z ⟨i / 2, h⟩) (decide (i % 2 = 1)) then 1 else -1
  else 1

private lemma pairSign_even {k : ℕ} (z : Fin k → Bool) (j : Fin k) :
    pairSign z (2 * j.1) = if z j then 1 else -1 := by
  have hmod : (2 * j.1) % 2 = 0 := by omega
  simp [pairSign, hmod]

private lemma pairSign_odd {k : ℕ} (z : Fin k → Bool) (j : Fin k) :
    pairSign z (2 * j.1 + 1) = if z j then -1 else 1 := by
  have hj : (2 * j.1 + 1) / 2 < k := by omega
  have hmod : (2 * j.1 + 1) % 2 = 1 := by omega
  have hidx : (⟨(2 * j.1 + 1) / 2, hj⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
  simp only [pairSign, hj, hmod, hidx, decide_true, Bool.xor_true, ↓reduceDIte]
  cases z j <;> simp

private lemma pairSign_abs_eq_one {k : ℕ} (z : Fin k → Bool) (i : ℕ) :
    pairSign z i = 1 ∨ pairSign z i = -1 := by
  dsimp only [pairSign]; split_ifs <;> simp

private lemma lowerBoundDensity_eq_of_binIndex {L : ℝ≥0} {k : ℕ} (hk : 0 < k)
    (z : Fin k → Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (i₀ : Fin (2 * k))
    (hbin : let _ : NeZero (2 * k) := ⟨by omega⟩; binIndex (2 * k) x = i₀) :
    lowerBoundDensity L k z x =
      bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i₀.1) (x - (i₀ : ℝ) / (2 * k)) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  rw [lowerBoundDensity_def]; simp only [hk, hx, ↓reduceDIte, ↓reduceIte]
  have hval : (binIndex (2 * k) x).1 = i₀.1 := congrArg Fin.val hbin
  simp only [pairSign, show i₀.1 / 2 < k by omega, ↓reduceDIte]
  have hj : (⟨(binIndex (2 * k) x).1 / 2, by omega⟩ : Fin k) = ⟨i₀.1 / 2, by omega⟩ :=
    Fin.ext (by dsimp; rw [hval])
  rw [hj, hval]

private lemma lowerBoundDensity_eq_bump_on_bin {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) (z : Fin k → Bool)
    (i : Fin (2 * k)) {x : ℝ}
    (hx : x ∈ Set.Icc ((i : ℝ) / (2 * k)) (((i : ℕ) + 1 : ℝ) / (2 * k))) :
    lowerBoundDensity L k z x =
      bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i.1) (x - (i : ℝ) / (2 * k)) := by
  let _ : NeZero (2 * k) := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < 2 * k := by positivity
  have hΔ_pos : (0 : ℝ) < 1 / (2 * k) := by positivity
  have hi_le : ((i : ℕ) + 1 : ℝ) ≤ 2 * k := by exact_mod_cast i.2
  have hx01 : x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one hk_pos).mpr hi_le)⟩
  rcases eq_or_lt_of_le hx.2 with heq | hlt
  · rw [show bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i.1) (x - (i : ℝ) / (2 * k)) = 1 by
      rw [show x - (i : ℝ) / (2 * k) = 1 / (2 * k) by rw [heq]; ring]
      exact (bumpDensity_of_mem_Icc_right hΔ_pos ⟨by linarith, le_rfl⟩).trans (by ring)]
    by_cases hlast : i.1 + 1 < 2 * k
    · let i' : Fin (2 * k) := ⟨i.1 + 1, hlast⟩
      have hico : x ∈ Set.Ico ((i' : ℝ) / ↑(2 * k)) (((i' : ℕ) + 1 : ℝ) / ↑(2 * k)) := by
        refine ⟨by push_cast; simp [i', heq], ?_⟩
        push_cast; rw [heq, div_lt_div_iff_of_pos_right hk_pos]; simp [i']
      rw [lowerBoundDensity_eq_of_binIndex hk z hx01 i' (binIndex_eq_of_mem_Ico i' hico),
        show x - (i' : ℝ) / (2 * k) = 0 by simp [i', heq],
        bumpDensity_of_mem_Icc_left ⟨le_rfl, by linarith⟩]; ring
    · have hi_eq : i.1 = 2 * k - 1 := by omega
      have hx1 : x = 1 := by
        rw [heq, show ((i.1 : ℝ) + 1) = (2 * k : ℝ) by exact_mod_cast (by omega : i.1 + 1 = 2 * k)]
        field_simp
      have hbin : binIndex (2 * k) x = i := by
        ext
        rw [binIndex_def, hx1, mul_one, Nat.floor_natCast, min_eq_right (Nat.sub_le _ _), hi_eq]
      rw [lowerBoundDensity_eq_of_binIndex hk z hx01 i hbin,
        show x - (i : ℝ) / (2 * k) = 1 / (2 * k) by rw [heq]; ring,
        bumpDensity_of_mem_Icc_right hΔ_pos ⟨by linarith, le_rfl⟩]; ring
  · exact lowerBoundDensity_eq_of_binIndex hk z hx01 i
      (binIndex_eq_of_mem_Ico i (by push_cast; exact ⟨hx.1, hlt⟩))

private lemma lowerBoundDensity_nonneg {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (z : Fin k → Bool) (x : ℝ) :
    0 ≤ lowerBoundDensity L k z x := by
  by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
  · let _ : NeZero (2 * k) := ⟨by omega⟩
    rw [lowerBoundDensity_def]; simp only [show 0 < k by omega, hx, ↓reduceDIte, ↓reduceIte]
    have hb : (L : ℝ) * ((1 : ℝ) / (2 * k)) / 2 ≤ 1 := by
      rw [show (L : ℝ) * ((1 : ℝ) / (2 * k)) / 2 = (L : ℝ) / (4 * k) by ring]; exact hL
    have hw : |(if xor (z ⟨(binIndex (2 * k) x).1 / 2, by omega⟩)
        (decide ((binIndex (2 * k) x).1 % 2 = 1)) then (1 : ℝ) else -1)| ≤ 1 := by
      split_ifs <;> norm_num
    exact bumpDensity_nonneg L.coe_nonneg (by positivity) hw hb
  · rw [lowerBoundDensity_def]; split_ifs <;> simp_all

private lemma measurable_lowerBoundDensity (L : ℝ≥0) (k : ℕ) (z : Fin k → Bool) :
    Measurable (lowerBoundDensity L k z) := by
  by_cases hk : 0 < k
  · let _ : NeZero (2 * k) := ⟨by omega⟩
    have heq : lowerBoundDensity L k z = fun x ↦
        if x ∈ Set.Icc (0 : ℝ) 1 then
          ∑ i : Fin (2 * k), if binIndex (2 * k) x = i then
            bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i.1) (x - (i : ℝ) / (2 * k))
          else 0
        else 0 := by
      funext x
      by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h,
          Finset.sum_eq_single (binIndex (2 * k) x) (fun b _ hb ↦ by simp [hb.symm])
            (fun h ↦ False.elim (h (Finset.mem_univ _))),
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        exact lowerBoundDensity_eq_of_binIndex hk z hx _ rfl
      · rw [lowerBoundDensity_def]; simp [hk, hx]
    rw [heq]
    refine Measurable.ite measurableSet_Icc (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      measurable_const
    exact Measurable.ite ((measurable_binIndex (2 * k)) (measurableSet_singleton i))
      ((measurable_bumpDensity _ _ _).comp (measurable_id.sub measurable_const)) measurable_const
  · rw [show lowerBoundDensity L k z = fun _ ↦ 0 from funext fun x ↦ by
      rw [lowerBoundDensity_def]; simp [hk]]
    exact measurable_const

private lemma intervalIntegrable_on_bin_of_continuousOn {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (i : Fin (2 * k)) :
    IntervalIntegrable g volume ((i : ℝ) / (2 * k)) (((i : ℕ) + 1 : ℝ) / (2 * k)) := by
  have hi_le : ((i : ℕ) + 1 : ℝ) ≤ 2 * k := by exact_mod_cast i.2
  have hsub : Set.uIcc ((i : ℝ) / (2 * k)) (((i : ℕ) + 1 : ℝ) / (2 * k)) ⊆ Set.Icc 0 1 := by
    rw [uIcc_of_le (by gcongr; linarith)]
    exact fun x hx ↦
      ⟨le_trans (by positivity) hx.1, hx.2.trans ((div_le_one (by positivity)).mpr hi_le)⟩
  exact (hg.mono hsub).intervalIntegrable

private lemma intervalIntegral_split_bins {k : ℕ} (hk : 1 ≤ k) (g : ℝ → ℝ)
    (hg : ∀ i : Fin (2 * k),
      IntervalIntegrable g volume ((i : ℝ) / (2 * k)) (((i : ℕ) + 1 : ℝ) / (2 * k))) :
    ∫ x in (0 : ℝ)..1, g x =
      ∑ i : Fin (2 * k),
        ∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)), g x := by
  have hk_ne : (2 * k : ℝ) ≠ 0 := by positivity
  have h0m : ∀ m ≤ 2 * k, IntervalIntegrable g volume 0 ((m : ℝ) / (2 * k)) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih => exact (ih (Nat.le_of_succ_le hm)).trans (by simpa using hg ⟨m, hm⟩)
  have hrec : ∀ m ≤ 2 * k,
      (∫ x in (0 : ℝ)..((m : ℝ) / (2 * k)), g x) =
        ∑ i ∈ Finset.range m,
          ∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)), g x := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      have hi : IntervalIntegrable g volume ((m : ℝ) / (2 * k)) (((m + 1 : ℕ) : ℝ) / (2 * k)) :=
        by simpa using hg ⟨m, hm⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (h0m m (Nat.le_of_succ_le hm)) hi,
        ih (Nat.le_of_succ_le hm), Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  have h1 : ((2 * k : ℕ) : ℝ) / (2 * k) = 1 := by push_cast; exact div_self hk_ne
  nth_rw 1 [← h1]
  rw [hrec (2 * k) le_rfl, ← Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ ∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)), g x) (2 * k)]

private lemma integral_bin_comp_sub {k : ℕ} (g : ℝ → ℝ) (i : Fin (2 * k)) :
    (∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)), g (x - (i : ℝ) / (2 * k))) =
      ∫ t in (0 : ℝ)..((1 : ℝ) / (2 * k)), g t := by
  rw [intervalIntegral.integral_comp_sub_right g ((i : ℝ) / (2 * k)), sub_self,
    show (((i : ℕ) + 1 : ℝ) / (2 * k)) - (i : ℝ) / (2 * k) = 1 / (2 * k) by ring]

private lemma integral_bin_comp₂ {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k) (z z' : Fin k → Bool)
    (F : ℝ → ℝ → ℝ) (i : Fin (2 * k)) :
    (∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)),
      F (lowerBoundDensity L k z x) (lowerBoundDensity L k z' x)) =
      ∫ t in (0 : ℝ)..((1 : ℝ) / (2 * k)),
        F (bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i.1) t)
          (bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z' i.1) t) := by
  have hcongr :
      (∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)),
        F (lowerBoundDensity L k z x) (lowerBoundDensity L k z' x)) =
      ∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)),
        F (bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i.1) (x - (i : ℝ) / (2 * k)))
          (bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z' i.1) (x - (i : ℝ) / (2 * k))) :=
    intervalIntegral.integral_congr fun x hx ↦ by
      rw [uIcc_of_le (by gcongr; linarith)] at hx
      rw [lowerBoundDensity_eq_bump_on_bin hk z i hx, lowerBoundDensity_eq_bump_on_bin hk z' i hx]
  exact hcongr.trans (integral_bin_comp_sub
    (fun t ↦ F (bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i.1) t)
      (bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z' i.1) t)) i)

/-- Every density in the adversarial family `Q` belongs to `P([0, 1]; L)` whenever
`(L : ℝ) / (4 * k) ≤ 1`. -/
theorem isUnitIntervalLipDensity_lowerBoundDensity {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (z : Fin k → Bool) :
    IsUnitIntervalLipDensity L (lowerBoundDensity L k z) := by
  have hΔ : (0 : ℝ) < 1 / (2 * k) := by positivity
  have hlip_bin : ∀ i : Fin (2 * k), LipschitzOnWith L (lowerBoundDensity L k z)
      (Set.Icc ((i : ℝ) / (2 * k)) (((i : ℕ) + 1 : ℝ) / (2 * k))) := fun i ↦ by
    have hhw : |pairSign z i.1| ≤ 1 := by
      rcases pairSign_abs_eq_one z i.1 with h | h <;> simp [h]
    have hbump := lipschitzOnWith_iff_dist_le_mul.mp (lipschitzOnWith_bumpDensity (L := L) hΔ hhw)
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_
    rw [lowerBoundDensity_eq_bump_on_bin hk z i hx, lowerBoundDensity_eq_bump_on_bin hk z i hy]
    have hlen : (((i : ℕ) + 1 : ℝ) / (2 * k)) - (i : ℝ) / (2 * k) = 1 / (2 * k) := by ring
    simpa [Real.dist_eq] using hbump _ ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩
      _ ⟨sub_nonneg.mpr hy.1, by linarith [hy.2]⟩
  have hlip_prefix : ∀ m ≤ 2 * k,
      LipschitzOnWith L (lowerBoundDensity L k z) (Set.Icc 0 ((m : ℝ) / (2 * k))) := fun m hm ↦ by
    induction m with
    | zero =>
      rw [Nat.cast_zero, zero_div, Set.Icc_self, lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy; simp_all
    | succ m ih =>
      exact lipschitzOnWith_Icc_trans (by positivity) (by gcongr; norm_num)
        (ih (Nat.le_of_succ_le hm)) (by simpa using hlip_bin ⟨m, hm⟩)
  have h1 : ((2 * k : ℕ) : ℝ) / (2 * k) = 1 := by
    have hk_ne : (2 * k : ℝ) ≠ 0 := by positivity
    push_cast; exact div_self hk_ne
  have hlip : LipschitzOnWith L (lowerBoundDensity L k z) (Set.Icc 0 1) := by
    rw [← h1]; exact hlip_prefix (2 * k) le_rfl
  refine isUnitIntervalLipDensity_iff.mpr ⟨hlip, fun x _ ↦ lowerBoundDensity_nonneg hk hL z x, ?_⟩
  rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_split_bins hk _
      (intervalIntegrable_on_bin_of_continuousOn hk hlip.continuousOn)]
  have hbin_val : ∀ i : Fin (2 * k),
      (∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)), lowerBoundDensity L k z x) =
        (1 : ℝ) / (2 * k) + pairSign z i.1 * (L : ℝ) * ((1 : ℝ) / (2 * k)) ^ 2 / 4 := fun i ↦ by
    rw [integral_bin_comp₂ hk z z (fun a _ ↦ a) i]
    rcases pairSign_abs_eq_one z i.1 with hw | hw <;> rw [hw]
    · rw [one_mul]; exact integral_bumpDensity_one (L := (L : ℝ)) hΔ
    · rw [show (-1 : ℝ) * (L : ℝ) * ((1 : ℝ) / (2 * k)) ^ 2 / 4 =
        -((L : ℝ) * ((1 : ℝ) / (2 * k)) ^ 2 / 4) by ring, ← sub_eq_add_neg]
      exact integral_bumpDensity_neg_one (L := (L : ℝ)) hΔ
  simp_rw [hbin_val]
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ ↦ (1 : ℝ) / (2 * k) + pairSign z i * (L : ℝ) * ((1 : ℝ) / (2 * k)) ^ 2 / 4)
    (2 * k)]
  have hpair : ∀ m ≤ k, ∑ i ∈ Finset.range (2 * m),
      ((1 : ℝ) / (2 * k) + pairSign z i * (L : ℝ) * ((1 : ℝ) / (2 * k)) ^ 2 / 4) =
      (m : ℝ) * (2 * ((1 : ℝ) / (2 * k))) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih (Nat.le_of_succ_le hm), pairSign_even z ⟨m, hm⟩, pairSign_odd z ⟨m, hm⟩]
      cases z ⟨m, hm⟩ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> ring
  rw [hpair k le_rfl]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  field_simp

/-- Total variation distance from every member of `Q` to uniform equals `L / (8 * k)`. -/
theorem tvDist_lowerBoundDensity_uniform {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (z : Fin k → Bool) :
    tvDist (densityMeasureOnUnit (lowerBoundDensity L k z)) continuousUniformMeasure =
      (L : ℝ) / (8 * k) := by
  have hlip := isUnitIntervalLipDensity_lowerBoundDensity hk hL z
  have hcont : ContinuousOn (fun x ↦ |lowerBoundDensity L k z x - 1|) (Set.Icc 0 1) :=
    ((isUnitIntervalLipDensity_iff.mp hlip).1.continuousOn.sub continuousOn_const).abs
  rw [tvDist_densityMeasureOnUnit_uniform hlip, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral_split_bins hk _ (intervalIntegrable_on_bin_of_continuousOn hk hcont)]
  have hΔ : (0 : ℝ) < 1 / (2 * k) := by positivity
  have hbin : ∀ i : Fin (2 * k),
      (∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)),
          |lowerBoundDensity L k z x - 1|) = (L : ℝ) * ((1 : ℝ) / (2 * k)) ^ 2 / 4 := fun i ↦ by
    rw [integral_bin_comp₂ hk z z (fun a _ ↦ |a - 1|) i]
    exact integral_abs_bumpDensity_sub_one L.coe_nonneg hΔ (pairSign_abs_eq_one z i.1)
  simp_rw [hbin, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  push_cast; field_simp; ring

/-- Every member of `Q` lies in `continuousAltSet L ε` whenever `ε < L / (8 * k)`. -/
theorem densityMeasureOnUnit_lowerBoundDensity_mem_alt {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) {ε : ℝ} (hε : ε < (L : ℝ) / (8 * k)) (z : Fin k → Bool) :
    densityMeasureOnUnit (lowerBoundDensity L k z) ∈ continuousAltSet L ε := by
  rw [mem_continuousAltSet_iff]
  refine ⟨⟨lowerBoundDensity L k z, isUnitIntervalLipDensity_lowerBoundDensity hk hL z, rfl⟩, ?_⟩
  rwa [tvDist_lowerBoundDensity_uniform hk hL z]

private lemma integral_lowerBoundDensity_mul {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (z z' : Fin k → Bool) :
    ∫ x in (0 : ℝ)..1, lowerBoundDensity L k z x * lowerBoundDensity L k z' x =
      1 + (L : ℝ) ^ 2 * ((1 : ℝ) / (2 * k)) ^ 3 / 6 *
        ∑ j : Fin k, (if z j = z' j then (1 : ℝ) else -1) := by
  have h1 := (isUnitIntervalLipDensity_iff.mp
    (isUnitIntervalLipDensity_lowerBoundDensity hk hL z)).1.continuousOn
  have h2 := (isUnitIntervalLipDensity_iff.mp
    (isUnitIntervalLipDensity_lowerBoundDensity hk hL z')).1.continuousOn
  rw [intervalIntegral_split_bins hk
    (fun x ↦ lowerBoundDensity L k z x * lowerBoundDensity L k z' x)
    (intervalIntegrable_on_bin_of_continuousOn hk (h1.mul h2))]
  have hΔ : (0 : ℝ) < 1 / (2 * k) := by positivity
  have hbin : ∀ i : Fin (2 * k),
      (∫ x in ((i : ℝ) / (2 * k))..(((i : ℕ) + 1 : ℝ) / (2 * k)),
          lowerBoundDensity L k z x * lowerBoundDensity L k z' x) =
        ∫ t in (0 : ℝ)..((1 : ℝ) / (2 * k)),
          bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i.1) t *
            bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z' i.1) t :=
    fun i ↦ integral_bin_comp₂ hk z z' (fun a b ↦ a * b) i
  simp_rw [hbin, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ ∫ t in (0 : ℝ)..((1 : ℝ) / (2 * k)),
    bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i) t *
      bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z' i) t) (2 * k)]
  have hpair : ∀ m ≤ k, ∑ i ∈ Finset.range (2 * m),
      (∫ t in (0 : ℝ)..((1 : ℝ) / (2 * k)),
        bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z i) t *
          bumpDensity L ((1 : ℝ) / (2 * k)) (pairSign z' i) t) =
      ∑ j ∈ Finset.range m, (2 * ((1 : ℝ) / (2 * k)) + (L : ℝ) ^ 2 * ((1 : ℝ) / (2 * k)) ^ 3 / 6 *
        (if h : j < k then if z ⟨j, h⟩ = z' ⟨j, h⟩ then (1 : ℝ) else -1 else 0)) := fun m hm ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hmk : m < k := hm
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih (Nat.le_of_succ_le hm), Finset.sum_range_succ,
        pairSign_even z ⟨m, hm⟩, pairSign_even z' ⟨m, hm⟩,
        pairSign_odd z ⟨m, hm⟩, pairSign_odd z' ⟨m, hm⟩]
      simp only [hmk, ↓reduceDIte]
      have hs1 := integral_bumpDensity_sq_one (L := (L : ℝ)) hΔ
      have hs2 := integral_bumpDensity_sq_neg_one (L := (L : ℝ)) hΔ
      have hm1 := integral_bumpDensity_mul (L := (L : ℝ)) hΔ
      have hm2 : ∫ x in (0 : ℝ)..((1 : ℝ) / (2 * k)),
          bumpDensity L ((1 : ℝ) / (2 * k)) (-1) x * bumpDensity L ((1 : ℝ) / (2 * k)) 1 x =
          (1 : ℝ) / (2 * k) - (L : ℝ) ^ 2 * ((1 : ℝ) / (2 * k)) ^ 3 / 12 := by
        simpa [mul_comm] using hm1
      cases z ⟨m, hm⟩ <;> cases z' ⟨m, hm⟩ <;>
        simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte,
          ← sq, hs1, hs2, hm1, hm2] <;> ring
  rw [hpair k le_rfl, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
      if h : j < k then if z ⟨j, h⟩ = z' ⟨j, h⟩ then (1 : ℝ) else -1 else 0) k]
  have hsum_fin : ∑ j : Fin k,
      (if h : j.1 < k then if z ⟨j.1, h⟩ = z' ⟨j.1, h⟩ then (1 : ℝ) else -1 else 0) =
      ∑ j : Fin k, (if z j = z' j then (1 : ℝ) else -1) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  rw [hsum_fin]
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  congr 1; field_simp

/-! ### Mixture, `Po(2n)` Poissonization & Chi-Square Bound -/

/-- Mixture density on `Fin m → ℝ` averaging product densities across `z : Fin k → Bool`. -/
def lowerBoundMixDensity (L : ℝ≥0) (k m : ℕ) (v : Fin m → ℝ) : ℝ :=
  (2 : ℝ)⁻¹ ^ k * ∑ z : Fin k → Bool, ∏ i : Fin m, lowerBoundDensity L k z (v i)

/-- Definitional unfolding of `lowerBoundMixDensity`. -/
lemma lowerBoundMixDensity_def (L : ℝ≥0) (k m : ℕ) (v : Fin m → ℝ) :
    lowerBoundMixDensity L k m v =
      (2 : ℝ)⁻¹ ^ k * ∑ z : Fin k → Bool, ∏ i : Fin m, lowerBoundDensity L k z (v i) := by rfl

/-- Uniform mixture of `n`-sample product distributions over `Q` on `Fin n → ℝ`. -/
def lowerBoundMixSampleMeasure (L : ℝ≥0) (k n : ℕ) : Measure (Fin n → ℝ) :=
  ((2 : ℝ≥0∞)⁻¹ ^ k) •
    ∑ z : Fin k → Bool, Measure.pi fun _ : Fin n ↦ densityMeasureOnUnit (lowerBoundDensity L k z)

/-- Definitional unfolding of `lowerBoundMixSampleMeasure`. -/
lemma lowerBoundMixSampleMeasure_def (L : ℝ≥0) (k n : ℕ) :
    lowerBoundMixSampleMeasure L k n = ((2 : ℝ≥0∞)⁻¹ ^ k) • ∑ z : Fin k → Bool,
      Measure.pi fun _ : Fin n ↦ densityMeasureOnUnit (lowerBoundDensity L k z) := by rfl

/-- `Po(2n)`-Poissonized uniform sample measure on `Σ m : ℕ, (Fin m → ℝ)`. -/
def poissonizedUniform (n : ℕ) : Measure (Σ m : ℕ, (Fin m → ℝ)) :=
  Measure.sum fun m : ℕ ↦ (poissonMeasure (2 * n : ℝ≥0) {m}) •
    (Measure.pi fun _ : Fin m ↦ continuousUniformMeasure).map (Sigma.mk m)

/-- Definitional unfolding of `poissonizedUniform`. -/
lemma poissonizedUniform_def (n : ℕ) : poissonizedUniform n = Measure.sum fun m : ℕ ↦
    (poissonMeasure (2 * n : ℝ≥0) {m}) •
      (Measure.pi fun _ : Fin m ↦ continuousUniformMeasure).map (Sigma.mk m) := by rfl

/-- `Po(2n)`-Poissonized mixture sample measure on `Σ m : ℕ, (Fin m → ℝ)`. -/
def poissonizedMix (L : ℝ≥0) (k n : ℕ) : Measure (Σ m : ℕ, (Fin m → ℝ)) :=
  Measure.sum fun m : ℕ ↦ (poissonMeasure (2 * n : ℝ≥0) {m}) •
    (lowerBoundMixSampleMeasure L k m).map (Sigma.mk m)

/-- Definitional unfolding of `poissonizedMix`. -/
lemma poissonizedMix_def (L : ℝ≥0) (k n : ℕ) : poissonizedMix L k n = Measure.sum fun m : ℕ ↦
    (poissonMeasure (2 * n : ℝ≥0) {m}) •
      (lowerBoundMixSampleMeasure L k m).map (Sigma.mk m) := by rfl

private lemma measurable_sigmaMk {α : Type*} {β : α → Type*} [∀ a, MeasurableSpace (β a)]
    (a : α) : Measurable (Sigma.mk a : β a → Sigma β) :=
  Measurable.of_le_map (iInf_le _ a)

private lemma measurable_of_sigma {α : Type*} {β : α → Type*} {γ : Type*}
    [∀ a, MeasurableSpace (β a)] [MeasurableSpace γ] {f : Sigma β → γ}
    (hf : ∀ a, Measurable fun b ↦ f ⟨a, b⟩) : Measurable f :=
  Measurable.of_comap_le <| le_iInf fun a ↦ MeasurableSpace.comap_le_iff_le_map.mpr (hf a)

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_measure s μ (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma lintegral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (G : ι → α → ℝ≥0∞) (hG : ∀ i ∈ s, Measurable (G i)) :
    ∫⁻ v, ∑ i ∈ s, G i v ∂μ = ∑ i ∈ s, ∫⁻ v, G i v ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih (fun i hi ↦ hG i (Finset.mem_insert_of_mem hi))]
    simp_rw [Finset.sum_insert ha]; exact lintegral_add_left (hG a (Finset.mem_insert_self a s)) _

private lemma ennreal_tsum_finset_sum {ι : Type*} (s : Finset ι) (G : ι → ℕ → ℝ≥0∞) :
    ∑' m : ℕ, ∑ i ∈ s, G i m = ∑ i ∈ s, ∑' m : ℕ, G i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert _ _ ha ih => simp_rw [Finset.sum_insert ha, tsum_add, ih]

private lemma poissonMeasure_tsum_singleton (r : ℝ≥0) :
    ∑' m : ℕ, poissonMeasure r {m} = 1 := by
  calc ∑' m : ℕ, poissonMeasure r {m} = ∑' m : ℕ, (1 : ℝ≥0∞) * poissonMeasure r {m} := by simp
    _ = ∫⁻ _, (1 : ℝ≥0∞) ∂poissonMeasure r := (lintegral_countable' _).symm
    _ = 1 := by simp

private lemma measurable_lowerBoundMixDensity (L : ℝ≥0) (k m : ℕ) :
    Measurable (lowerBoundMixDensity L k m) := by
  rw [show lowerBoundMixDensity L k m = fun v ↦
    (2 : ℝ)⁻¹ ^ k * ∑ z : Fin k → Bool, ∏ i : Fin m, lowerBoundDensity L k z (v i) from
      funext (lowerBoundMixDensity_def L k m)]
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun z _ ↦
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_lowerBoundDensity L k z).comp (measurable_pi_apply i))

private lemma continuousUniformMeasure_eq_restrict_Icc :
    continuousUniformMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  rw [continuousUniformMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul,
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  simp

private lemma isProbabilityMeasure_lowerBoundMixSampleMeasure {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (m : ℕ) :
    IsProbabilityMeasure (lowerBoundMixSampleMeasure L k m) := by
  refine ⟨?_⟩
  rw [lowerBoundMixSampleMeasure_def, smul_apply, finset_sum_measure_apply]
  have hprob : ∀ z : Fin k → Bool,
      (Measure.pi fun _ : Fin m ↦ densityMeasureOnUnit (lowerBoundDensity L k z)) Set.univ = 1 :=
    fun z ↦ by
      have _ : IsProbabilityMeasure (densityMeasureOnUnit (lowerBoundDensity L k z)) :=
        isProbabilityMeasure_densityMeasureOnUnit
          (isUnitIntervalLipDensity_lowerBoundDensity hk hL z)
      exact measure_univ
  simp_rw [hprob]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]

private lemma isProbabilityMeasure_poissonSigma {p : ℕ → ℝ≥0∞} (hsum : ∑' m, p m = 1)
    (ν : ∀ m : ℕ, Measure (Fin m → ℝ)) (hν : ∀ m, IsProbabilityMeasure (ν m)) :
    IsProbabilityMeasure (Measure.sum fun m : ℕ ↦ p m • (ν m).map (Sigma.mk m)) := by
  refine ⟨?_⟩
  rw [Measure.sum_apply _ MeasurableSet.univ]
  have ht (m : ℕ) :
      (p m • (ν m).map (@Sigma.mk ℕ (fun k ↦ Fin k → ℝ) m)) Set.univ = p m := by
    rw [smul_apply, Measure.map_apply (measurable_sigmaMk (β := fun k ↦ Fin k → ℝ) m)
      MeasurableSet.univ, Set.preimage_univ, @measure_univ _ _ (ν m) (hν m), smul_eq_mul, mul_one]
  simp_rw [ht, hsum]

private lemma isProbabilityMeasure_poissonizedUniform (n : ℕ) :
    IsProbabilityMeasure (poissonizedUniform n) := by
  rw [poissonizedUniform_def]
  exact isProbabilityMeasure_poissonSigma (poissonMeasure_tsum_singleton (2 * n : ℝ≥0))
    (fun m ↦ Measure.pi fun _ : Fin m ↦ continuousUniformMeasure) (fun _ ↦ inferInstance)

private lemma isProbabilityMeasure_poissonizedMix {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (n : ℕ) :
    IsProbabilityMeasure (poissonizedMix L k n) := by
  rw [poissonizedMix_def]
  exact isProbabilityMeasure_poissonSigma (poissonMeasure_tsum_singleton (2 * n : ℝ≥0))
    (fun m ↦ lowerBoundMixSampleMeasure L k m)
    (isProbabilityMeasure_lowerBoundMixSampleMeasure hk hL)

private lemma withDensity_finset_sum {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    (∑ i ∈ s, μ.withDensity (f i)) = μ.withDensity (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ← withDensity_add_left (hf a (Finset.mem_insert_self a s))]
    congr 1; funext x; simp only [Pi.add_apply, Finset.sum_insert ha]

private lemma lowerBoundMixSampleMeasure_eq_withDensity {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (m : ℕ) :
    lowerBoundMixSampleMeasure L k m =
      (Measure.pi fun _ : Fin m ↦ continuousUniformMeasure).withDensity
        (fun v ↦ ENNReal.ofReal (lowerBoundMixDensity L k m v)) := by
  rw [lowerBoundMixSampleMeasure_def]
  let g : (Fin k → Bool) → (Fin m → ℝ) → ℝ≥0∞ :=
    fun z v ↦ ∏ i : Fin m, ENNReal.ofReal (lowerBoundDensity L k z (v i))
  have hg : ∀ z : Fin k → Bool, Measurable (g z) := fun z ↦
    Finset.measurable_prod Finset.univ fun i _ ↦
      ENNReal.continuous_ofReal.measurable.comp
        ((measurable_lowerBoundDensity L k z).comp (measurable_pi_apply i))
  have hpi : ∀ z : Fin k → Bool,
      (Measure.pi fun _ : Fin m ↦ densityMeasureOnUnit (lowerBoundDensity L k z)) =
        (Measure.pi fun _ : Fin m ↦ continuousUniformMeasure).withDensity (g z) := fun z ↦ by
    have _ : IsProbabilityMeasure (densityMeasureOnUnit (lowerBoundDensity L k z)) :=
      isProbabilityMeasure_densityMeasureOnUnit (isUnitIntervalLipDensity_lowerBoundDensity hk hL z)
    rw [show (fun _ : Fin m ↦ densityMeasureOnUnit (lowerBoundDensity L k z)) =
      fun _ : Fin m ↦ continuousUniformMeasure.withDensity
        (fun x ↦ ENNReal.ofReal (lowerBoundDensity L k z x)) from
      funext fun _ ↦ by rw [densityMeasureOnUnit_def, continuousUniformMeasure_eq_restrict_Icc]]
    exact TauCeti.pi_withDensity (fun _ : Fin m ↦ continuousUniformMeasure)
      fun _ ↦ ENNReal.continuous_ofReal.measurable.comp (measurable_lowerBoundDensity L k z)
  simp_rw [hpi]
  rw [withDensity_finset_sum _ Finset.univ (fun z _ ↦ hg z),
    ← withDensity_smul ((2 : ℝ≥0∞)⁻¹ ^ k) (Finset.measurable_sum Finset.univ fun z _ ↦ hg z)]
  congr 1; funext v
  have hnn : ∀ z : Fin k → Bool, 0 ≤ ∏ i : Fin m, lowerBoundDensity L k z (v i) := fun z ↦
    Finset.prod_nonneg fun i _ ↦ lowerBoundDensity_nonneg hk hL z (v i)
  rw [Pi.smul_apply, smul_eq_mul, lowerBoundMixDensity_def, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ hnn z)]
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦
    (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ lowerBoundDensity_nonneg hk hL z (v i)).symm

private lemma poissonizedMix_eq_withDensity {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (n : ℕ) :
    poissonizedMix L k n =
      (poissonizedUniform n).withDensity
        (fun s ↦ ENNReal.ofReal (lowerBoundMixDensity L k s.1 s.2)) := by
  let F : (Σ m : ℕ, Fin m → ℝ) → ℝ≥0∞ :=
    fun s ↦ ENNReal.ofReal (lowerBoundMixDensity L k s.1 s.2)
  have hF : Measurable F := measurable_of_sigma fun m ↦
    ENNReal.continuous_ofReal.measurable.comp (measurable_lowerBoundMixDensity L k m)
  ext S hS
  rw [withDensity_apply _ hS, ← lintegral_indicator hS, poissonizedUniform_def,
    lintegral_sum_measure, poissonizedMix_def, Measure.sum_apply _ hS]
  refine tsum_congr fun m ↦ ?_
  rw [lintegral_smul_measure, lintegral_map (hF.indicator hS) (measurable_sigmaMk m),
    smul_apply, Measure.map_apply (measurable_sigmaMk m) hS,
    lowerBoundMixSampleMeasure_eq_withDensity hk hL m,
    withDensity_apply _ (measurable_sigmaMk m hS), ← lintegral_indicator (measurable_sigmaMk m hS)]
  congr 1

/-- Tail bound for `Po(2n)`: for all `n ≥ 1`, `Po(2n) {m | n ≤ m} ≥ 1 / 2`. -/
theorem poissonMeasure_ge_half {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) ≤ (poissonMeasure (2 * n : ℝ≥0)).real {m : ℕ | n ≤ m} := by
  have hcompl : {m : ℕ | n ≤ m} = ({m : ℕ | m < n} : Set ℕ)ᶜ := by ext m; simp
  rw [hcompl, measureReal_compl .of_discrete, probReal_univ]
  suffices hlt : (poissonMeasure (2 * n : ℝ≥0)).real {m : ℕ | m < n} ≤ 1 / 2 by linarith
  have hexp_pow : ∀ j : ℕ, (2 : ℝ) ^ j ≤ Real.exp j := fun j ↦ by
    calc (2 : ℝ) ^ j ≤ (Real.exp 1) ^ j := by
          gcongr; exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
      _ = Real.exp j := by rw [← Real.exp_nat_mul, mul_one]
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
  · have h2 : (4 : ℝ) ≤ Real.exp 2 :=
      (by norm_num : (4 : ℝ) = (2 : ℝ) ^ 2).trans_le (by simpa using hexp_pow 2)
    rw [show ({m : ℕ | m < 1} : Set ℕ) = {0} by ext m; simp, poissonMeasure_real_singleton]
    simp only [NNReal.coe_ofNat, Nat.cast_one, mul_one, pow_zero, Nat.factorial_zero,
      div_one, Real.exp_neg]
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos 2)]; linarith
  · have h4 : (16 : ℝ) ≤ Real.exp 4 :=
      (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (by simpa using hexp_pow 4)
    rw [show ({m : ℕ | m < 2} : Set ℕ) = {0} ∪ {1} by ext m; simp; omega,
      measureReal_union (by simp) .of_discrete, poissonMeasure_real_singleton,
      poissonMeasure_real_singleton]
    simp only [Nat.cast_ofNat, NNReal.coe_mul, NNReal.coe_ofNat, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, mul_one]
    rw [show (2 : ℝ) * 2 = 4 by norm_num, Real.exp_neg,
      show (Real.exp 4)⁻¹ + (Real.exp 4)⁻¹ * 4 = 5 / Real.exp 4 by ring,
      div_le_iff₀ (Real.exp_pos 4)]; linarith
  · have h6 : (64 : ℝ) ≤ Real.exp 6 :=
      (by norm_num : (64 : ℝ) = (2 : ℝ) ^ 6).trans_le (by simpa using hexp_pow 6)
    rw [show ({m : ℕ | m < 3} : Set ℕ) = {0} ∪ ({1} ∪ {2}) by ext m; simp; omega,
      measureReal_union (by simp) .of_discrete, measureReal_union (by simp) .of_discrete,
      poissonMeasure_real_singleton, poissonMeasure_real_singleton, poissonMeasure_real_singleton]
    simp only [Nat.cast_ofNat, NNReal.coe_mul, NNReal.coe_ofNat, pow_zero, pow_one,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one]
    rw [show (2 : ℝ) * 3 = 6 by norm_num, Real.exp_neg,
      show (Real.exp 6)⁻¹ * 1 / 1 + ((Real.exp 6)⁻¹ * 6 / 1 + (Real.exp 6)⁻¹ * 6 ^ 2 / 2) =
        25 / Real.exp 6 by ring, div_le_iff₀ (Real.exp_pos 6)]; linarith
  · have hmem : MemLp (fun m : ℕ ↦ (m : ℝ)) 2 (poissonMeasure (2 * n : ℝ≥0)) := by
      have h := (memLp_map_measure_iff (μ := poissonMeasure (2 * n : ℝ≥0))
        (g := (id : ℝ → ℝ)) (f := (Nat.cast : ℕ → ℝ))
        aestronglyMeasurable_id measurable_from_top.aemeasurable).mp
        (TauCeti.Probability.memLp_id_map_cast_poissonMeasure (2 * n : ℝ≥0) 2)
      convert h <;> norm_num
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq
      (μ := poissonMeasure (2 * n : ℝ≥0)) (X := fun m : ℕ ↦ (m : ℝ)) hmem
      (by positivity : (0 : ℝ) < (n : ℝ))
    have hsub : {m : ℕ | m < n} ⊆
        {m : ℕ | (n : ℝ) ≤ |(m : ℝ) - (poissonMeasure (2 * n : ℝ≥0))[fun m : ℕ ↦ (m : ℝ)]|} := by
      intro m hm
      rw [mem_ofPred_eq, TauCeti.Probability.integral_natCast_poissonMeasure, NNReal.coe_mul,
        NNReal.coe_ofNat, NNReal.coe_natCast,
        abs_of_neg (by linarith [show (m : ℝ) < n by exact_mod_cast hm])]
      linarith [show (m : ℝ) < n by exact_mod_cast hm]
    have hle := (measure_mono hsub).trans hcheb
    rw [TauCeti.Probability.variance_natCast_poissonMeasure, NNReal.coe_mul, NNReal.coe_ofNat,
      NNReal.coe_natCast] at hle
    have hreal : (poissonMeasure (2 * n : ℝ≥0)).real {m : ℕ | m < n} ≤ 2 * (n : ℝ) / (n : ℝ) ^ 2 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    exact hreal.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith)

private lemma two_pow_mul_factorial_le_double_factorial (m : ℕ) :
    2 ^ m * Nat.factorial m ≤ Nat.factorial (2 * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : Nat.factorial (2 * (m + 1)) =
        (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      ring
    calc 2 ^ (m + 1) * Nat.factorial (m + 1)
        = (2 * m + 2) * (2 ^ m * Nat.factorial m) := by rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ (2 * m + 2) * 1 * Nat.factorial (2 * m) := by
          rw [mul_one]; exact Nat.mul_le_mul_left _ ih
      _ ≤ (2 * m + 2) * (2 * m + 1) * Nat.factorial (2 * m) := by gcongr; omega
      _ = Nat.factorial (2 * (m + 1)) := hfac.symm

private lemma half_exp_add_exp_neg_le (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  have h1 : HasSum (fun k : ℕ ↦ x ^ k / (Nat.factorial k : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have h2 : HasSum (fun k : ℕ ↦ (-x) ^ k / (Nat.factorial k : ℝ)) (Real.exp (-x)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-x)
  have hsum : HasSum (fun k : ℕ ↦ (x ^ k / (Nat.factorial k : ℝ) +
      (-x) ^ k / (Nat.factorial k : ℝ)) / 2) ((Real.exp x + Real.exp (-x)) / 2) :=
    (h1.add h2).div_const 2
  have h3 : HasSum (fun m : ℕ ↦ (x ^ 2 / 2) ^ m / (Nat.factorial m : ℝ))
      (Real.exp (x ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)
  have he : Summable fun m : ℕ ↦ (x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) +
      (-x) ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) / 2 :=
    hsum.summable.comp_injective fun _ _ h ↦ by omega
  have ho : Summable fun m : ℕ ↦ (x ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) +
      (-x) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) / 2 :=
    hsum.summable.comp_injective fun _ _ h ↦ by omega
  rw [← hsum.tsum_eq, ← tsum_even_add_odd he ho]
  have hodd_has : HasSum (fun m : ℕ ↦ (x ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ) +
      (-x) ^ (2 * m + 1) / (Nat.factorial (2 * m + 1) : ℝ)) / 2) 0 := by
    convert hasSum_zero using 1; ext m; rw [neg_pow, Odd.neg_one_pow ⟨m, rfl⟩]; ring
  rw [hodd_has.tsum_eq, add_zero, ← h3.tsum_eq]
  refine he.tsum_le_tsum (fun m ↦ ?_) h3.summable
  rw [neg_pow, (even_two_mul m).neg_one_pow]
  rw [show (x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ) +
      1 * x ^ (2 * m) / (Nat.factorial (2 * m) : ℝ)) / 2 =
      (x ^ 2) ^ m / (Nat.factorial (2 * m) : ℝ) by rw [pow_mul]; ring,
    div_pow, div_div, mul_comm (2 ^ m : ℝ) (Nat.factorial m : ℝ)]
  refine div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg x) m) (by positivity) ?_
  exact_mod_cast (by simpa [mul_comm] using two_pow_mul_factorial_le_double_factorial m)

/-- Exact `χ²`-divergence upper bound between `Po(2n)`-Poissonized mixture and uniform laws. -/
theorem chiSqDiv_poissonizedMix_le {L : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hL : (L : ℝ) / (4 * k) ≤ 1) (n : ℕ) :
    chiSqDiv (poissonizedMix L k n) (poissonizedUniform n) ≤
      ENNReal.ofReal
        (Real.exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * ((1 : ℝ) / (2 * k)) ^ 5 / 36) - 1) := by
  have instU := isProbabilityMeasure_poissonizedUniform n
  have instM := isProbabilityMeasure_poissonizedMix hk hL n
  let F : (Σ m : ℕ, Fin m → ℝ) → ℝ≥0∞ :=
    fun s ↦ ENNReal.ofReal (lowerBoundMixDensity L k s.1 s.2)
  have hF : Measurable F := measurable_of_sigma fun m ↦
    ENNReal.continuous_ofReal.measurable.comp (measurable_lowerBoundMixDensity L k m)
  have hchi : chiSqDiv (poissonizedMix L k n) (poissonizedUniform n) + 1 =
      ∫⁻ s, F s ^ (2 : ℝ) ∂(poissonizedUniform n) := by
    rw [← @hellingerIntegral_two_eq_chiSqDiv_add_one _ _ _ _ instM instU,
      poissonizedMix_eq_withDensity hk hL n,
      @hellingerIntegral_withDensity _ _ (poissonizedUniform n) inferInstance F hF.aemeasurable 2
        two_pos]
  let Δ : ℝ := (1 : ℝ) / (2 * k)
  let c : (Fin k → Bool) → (Fin k → Bool) → ℝ := fun z z' ↦
    1 + (L : ℝ) ^ 2 * Δ ^ 3 / 6 * ∑ j : Fin k, (if z j = z' j then (1 : ℝ) else -1)
  have hc_eq : ∀ z z', c z z' =
      ∫ x in (0 : ℝ)..1, lowerBoundDensity L k z x * lowerBoundDensity L k z' x := fun z z' ↦
    (integral_lowerBoundDensity_mul hk hL z z').symm
  have hc_nn : ∀ z z', 0 ≤ c z z' := fun z z' ↦ by
    rw [hc_eq]
    exact intervalIntegral.integral_nonneg zero_le_one fun x _ ↦
      mul_nonneg (lowerBoundDensity_nonneg hk hL z x) (lowerBoundDensity_nonneg hk hL z' x)
  have hlint_one : ∀ z z',
      (∫⁻ x : ℝ, ENNReal.ofReal (lowerBoundDensity L k z x * lowerBoundDensity L k z' x)
        ∂continuousUniformMeasure) = ENNReal.ofReal (c z z') := fun z z' ↦ by
    have hc1 := (isUnitIntervalLipDensity_iff.mp
      (isUnitIntervalLipDensity_lowerBoundDensity hk hL z)).1.continuousOn
    have hc2 := (isUnitIntervalLipDensity_iff.mp
      (isUnitIntervalLipDensity_lowerBoundDensity hk hL z')).1.continuousOn
    have hint : Integrable (fun x ↦ lowerBoundDensity L k z x * lowerBoundDensity L k z' x)
        (volume.restrict (Set.Icc 0 1)) := (hc1.mul hc2).integrableOn_Icc
    rw [continuousUniformMeasure_eq_restrict_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ mul_nonneg (lowerBoundDensity_nonneg hk hL z x)
          (lowerBoundDensity_nonneg hk hL z' x)),
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one, hc_eq]
  have hlint_m : ∀ m : ℕ,
      (∫⁻ v : Fin m → ℝ, (ENNReal.ofReal (lowerBoundMixDensity L k m v)) ^ (2 : ℝ)
        ∂(Measure.pi fun _ : Fin m ↦ continuousUniformMeasure)) =
      ((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 *
        ∑ z : Fin k → Bool, ∑ z' : Fin k → Bool, (ENNReal.ofReal (c z z')) ^ m := fun m ↦ by
    let g : (Fin k → Bool) → (Fin k → Bool) → (Fin m → ℝ) → ℝ≥0∞ := fun z z' v ↦
      ∏ i : Fin m, ENNReal.ofReal (lowerBoundDensity L k z (v i) * lowerBoundDensity L k z' (v i))
    have hg : ∀ z z', Measurable (g z z') := fun z z' ↦ Finset.measurable_prod Finset.univ fun i _ ↦
      ENNReal.continuous_ofReal.measurable.comp
        (((measurable_lowerBoundDensity L k z).mul
          (measurable_lowerBoundDensity L k z')).comp (measurable_pi_apply i))
    have hsq : (fun v : Fin m → ℝ ↦ (ENNReal.ofReal (lowerBoundMixDensity L k m v)) ^ (2 : ℝ)) =
        fun v ↦ ((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * ∑ z : Fin k → Bool, ∑ z' : Fin k → Bool, g z z' v := by
      funext v
      have hmix_nn : 0 ≤ lowerBoundMixDensity L k m v := mul_nonneg (by positivity)
        (Finset.sum_nonneg fun z _ ↦ Finset.prod_nonneg fun i _ ↦
          lowerBoundDensity_nonneg hk hL z (v i))
      have hterm_nn : ∀ z z', 0 ≤ ∏ i : Fin m,
          lowerBoundDensity L k z (v i) * lowerBoundDensity L k z' (v i) := fun z z' ↦
        Finset.prod_nonneg fun i _ ↦
          mul_nonneg (lowerBoundDensity_nonneg hk hL z (v i))
            (lowerBoundDensity_nonneg hk hL z' (v i))
      have hsum_sq : (∑ z : Fin k → Bool, ∏ i : Fin m, lowerBoundDensity L k z (v i)) ^ 2 =
          ∑ z : Fin k → Bool, ∑ z' : Fin k → Bool,
            ∏ i : Fin m, (lowerBoundDensity L k z (v i) * lowerBoundDensity L k z' (v i)) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z' _ ↦ Finset.prod_mul_distrib.symm
      rw [ENNReal.ofReal_rpow_of_nonneg hmix_nn zero_le_two, Real.rpow_two,
        lowerBoundMixDensity_def, mul_pow, hsum_sq, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ Finset.sum_nonneg fun z' _ ↦ hterm_nn z z')]
      congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun z' _ ↦ hterm_nn z z')]
      refine Finset.sum_congr rfl fun z' _ ↦ ?_
      exact ENNReal.ofReal_prod_of_nonneg fun i _ ↦
        mul_nonneg (lowerBoundDensity_nonneg hk hL z (v i))
          (lowerBoundDensity_nonneg hk hL z' (v i))
    rw [hsq, lintegral_const_mul (((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2)
      (Finset.measurable_sum Finset.univ fun z _ ↦ Finset.measurable_sum Finset.univ fun z' _ ↦
        hg z z')]
    congr 1
    rw [lintegral_finset_sum_fun _ Finset.univ _ (fun z _ ↦
      Finset.measurable_sum Finset.univ fun z' _ ↦ hg z z')]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [lintegral_finset_sum_fun _ Finset.univ _ (fun z' _ ↦ hg z z')]
    refine Finset.sum_congr rfl fun z' _ ↦ ?_
    dsimp only [g]
    rw [TauCeti.lintegral_fintype_prod_eq_prod (fun _ : Fin m ↦ continuousUniformMeasure)
      (f := fun (_ : Fin m) x ↦
        ENNReal.ofReal (lowerBoundDensity L k z x * lowerBoundDensity L k z' x))
      fun _ ↦ ENNReal.continuous_ofReal.measurable.comp
        ((measurable_lowerBoundDensity L k z).mul (measurable_lowerBoundDensity L k z'))]
    simp_rw [hlint_one z z', Finset.prod_const, Finset.card_fin]
  have hint_total : ∫⁻ s, F s ^ (2 : ℝ) ∂(poissonizedUniform n) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k *
        ∑ z : Fin k → Bool, ∑ z' : Fin k → Bool,
          Real.exp ((c z z' - 1) * (2 * n : ℝ))) := by
    rw [poissonizedUniform_def, lintegral_sum_measure]
    have hterm : ∀ m : ℕ,
        ∫⁻ s, F s ^ (2 : ℝ) ∂((poissonMeasure (2 * n : ℝ≥0) {m}) •
          (Measure.pi fun _ : Fin m ↦ continuousUniformMeasure).map (Sigma.mk m)) =
        ((2 : ℝ≥0∞)⁻¹ ^ k) ^ 2 * ∑ z : Fin k → Bool, ∑ z' : Fin k → Bool,
          poissonMeasure (2 * n : ℝ≥0) {m} * (ENNReal.ofReal (c z z')) ^ m := fun m ↦ by
      rw [lintegral_smul_measure, lintegral_map (hF.pow_const 2) (measurable_sigmaMk m),
        smul_eq_mul, hlint_m m, ← mul_assoc, mul_comm (poissonMeasure (2 * n : ℝ≥0) {m}),
        mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
    simp_rw [hterm, ENNReal.tsum_mul_left, ennreal_tsum_finset_sum Finset.univ]
    have hpo : ∀ z z' : Fin k → Bool,
        ∑' m : ℕ, poissonMeasure (2 * n : ℝ≥0) {m} * (ENNReal.ofReal (c z z')) ^ m =
          ENNReal.ofReal (Real.exp ((c z z' - 1) * (2 * n : ℝ))) := fun z z' ↦ by
      have hhas := TauCeti.Probability.hasSum_pow_poissonMeasure (2 * n : ℝ≥0) (c z z')
      rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast] at hhas
      have hnn : ∀ m : ℕ, 0 ≤ Real.exp (-(2 * (n : ℝ))) * (2 * (n : ℝ)) ^ m /
          (Nat.factorial m : ℝ) * (c z z') ^ m := fun m ↦
        mul_nonneg (by positivity) (pow_nonneg (hc_nn z z') m)
      rw [← hhas.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hhas.summable]
      refine tsum_congr fun m ↦ ?_
      rw [poissonMeasure_singleton, ← ENNReal.ofReal_pow (hc_nn z z') m,
        ← ENNReal.ofReal_mul (by positivity)]
      simp [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast]
    simp_rw [hpo]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ← sq, ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ Finset.sum_nonneg
        fun z' _ ↦ (Real.exp_pos _).le)]
    congr 2; funext z
    exact (ENNReal.ofReal_sum_of_nonneg fun z' _ ↦ (Real.exp_pos _).le).symm
  let t : ℝ := (n : ℝ) * (L : ℝ) ^ 2 * Δ ^ 3 / 3
  have hreal_bound :
      (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k *
        ∑ z : Fin k → Bool, ∑ z' : Fin k → Bool, Real.exp ((c z z' - 1) * (2 * n : ℝ)) ≤
        Real.exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * Δ ^ 5 / 36) := by
    have hexp_split : ∀ z z' : Fin k → Bool, Real.exp ((c z z' - 1) * (2 * n : ℝ)) =
          ∏ j : Fin k, Real.exp (t * (if z j = z' j then (1 : ℝ) else -1)) := fun z z' ↦ by
      rw [← Real.exp_sum]; congr 1; dsimp [c, t]
      rw [add_sub_cancel_left, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hexp_split]
    have hprod_sum : (∑ z : Fin k → Bool, ∑ z' : Fin k → Bool,
          ∏ j : Fin k, Real.exp (t * (if z j = z' j then (1 : ℝ) else -1))) =
        ∏ _j : Fin k, (2 * Real.exp t + 2 * Real.exp (-t)) := by
      let e : (Fin k → Bool) × (Fin k → Bool) ≃ (Fin k → Bool × Bool) :=
        ⟨fun p j ↦ (p.1 j, p.2 j), fun q ↦ (fun j ↦ (q j).1, fun j ↦ (q j).2),
          fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.sum_prod_type', Fintype.sum_equiv e
        (fun p : (Fin k → Bool) × (Fin k → Bool) ↦
          ∏ j : Fin k, Real.exp (t * (if p.1 j = p.2 j then (1 : ℝ) else -1)))
        (fun q : Fin k → Bool × Bool ↦
          ∏ j : Fin k, Real.exp (t * (if (q j).1 = (q j).2 then (1 : ℝ) else -1)))
        (fun _ ↦ rfl), ← Fintype.prod_sum (fun (_j : Fin k) (p : Bool × Bool) ↦
          Real.exp (t * (if p.1 = p.2 then (1 : ℝ) else -1)))]
      refine Finset.prod_congr rfl fun _ _ ↦ ?_
      rw [Fintype.sum_prod_type]; simp; ring
    rw [hprod_sum, Finset.prod_const, Finset.card_fin]
    have heq_cosh : (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹ ^ k * (2 * Real.exp t + 2 * Real.exp (-t)) ^ k =
        ((Real.exp t + Real.exp (-t)) / 2) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 1; ring
    rw [heq_cosh]
    calc ((Real.exp t + Real.exp (-t)) / 2) ^ k ≤ (Real.exp (t ^ 2 / 2)) ^ k := by
          gcongr; exact half_exp_add_exp_neg_le t
      _ = Real.exp ((k : ℝ) * (t ^ 2 / 2)) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * Δ ^ 5 / 36) := by
          congr 1; dsimp [t, Δ]; have hk_ne : (k : ℝ) ≠ 0 := by positivity
          field_simp; ring
  have hle_exp : chiSqDiv (poissonizedMix L k n) (poissonizedUniform n) + 1 ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * Δ ^ 5 / 36)) := by
    rw [hchi, hint_total]; exact ENNReal.ofReal_le_ofReal hreal_bound
  have hsub_add :
      ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * Δ ^ 5 / 36) - 1) + 1 =
        ENNReal.ofReal (Real.exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * Δ ^ 5 / 36)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add
      (sub_nonneg.mpr (Real.one_le_exp (by positivity))) zero_le_one, sub_add_cancel]
  rw [← hsub_add] at hle_exp
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hle_exp

/-! ### Le Cam Reduction & Theorem 3 (`\label{thm:lower_bound}`) -/

private lemma pi_map_prefix_eq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {n m : ℕ} (hnm : n ≤ m) :
    (Measure.pi fun _ : Fin m ↦ μ).map
        (fun v : Fin m → ℝ ↦ fun i : Fin n ↦ v ⟨i.1, lt_of_lt_of_le i.2 hnm⟩) =
      Measure.pi fun _ : Fin n ↦ μ := by
  let proj : (Fin m → ℝ) → (Fin n → ℝ) := fun v i ↦ v ⟨i.1, lt_of_lt_of_le i.2 hnm⟩
  have hproj : Measurable proj := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hproj (MeasurableSet.univ_pi hs)]
  let s' : Fin m → Set ℝ := fun j ↦ if hj : j.1 < n then s ⟨j.1, hj⟩ else Set.univ
  have hpre : proj ⁻¹' Set.pi Set.univ s = Set.pi Set.univ s' := by
    ext v; simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, proj, s']
    refine ⟨fun h j ↦ ?_, fun h i ↦ by simpa [i.2] using h ⟨i.1, lt_of_lt_of_le i.2 hnm⟩⟩
    split_ifs with hj <;> [exact h ⟨j.1, hj⟩; exact mem_univ _]
  rw [hpre, Measure.pi_pi]
  let f' : ℕ → ℝ≥0∞ := fun j ↦ if hj : j < n then μ (s ⟨j, hj⟩) else 1
  have hs' : ∀ j : Fin m, μ (s' j) = f' j.1 := fun j ↦ by dsimp [s', f']; split_ifs <;> simp
  simp_rw [hs']
  have htail : ∏ j ∈ Finset.Ico n m, f' j = 1 :=
    Finset.prod_eq_one fun j hj ↦ by simp [f', not_lt.mpr (Finset.mem_Ico.mp hj).1]
  rw [Fin.prod_univ_eq_prod_range f' m, ← Finset.prod_range_mul_prod_Ico f' hnm,
    htail, mul_one, ← Fin.prod_univ_eq_prod_range f' n]
  exact (Finset.prod_congr rfl fun i _ ↦ by simp [f', i.2]).symm

private lemma measurable_prefix_test {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ) :
    Measurable (fun s : Σ m : ℕ, Fin m → ℝ ↦
      if h : n ≤ s.1 then φ (fun i : Fin n ↦ s.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩) else 0) := by
  refine measurable_of_sigma fun m ↦ ?_
  by_cases hnm : n ≤ m
  · rw [show (fun v : Fin m → ℝ ↦
        if h : n ≤ m then φ (fun i : Fin n ↦ v ⟨i.1, lt_of_lt_of_le i.2 h⟩) else 0) =
        fun v ↦ φ (fun i : Fin n ↦ v ⟨i.1, lt_of_lt_of_le i.2 hnm⟩) from
      funext fun v ↦ by simp [hnm]]
    exact hφ.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  · simp [hnm, measurable_const]

private lemma integral_induced_test {μ : Measure ℝ}
    {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Measurable φ) (hφ_bd : ∀ x, φ x ∈ Set.Icc (0 : ℝ) 1)
    (p : ℕ → ℝ≥0∞) (hsum : ∑' m, p m = 1) (ν : ∀ m, Measure (Fin m → ℝ))
    (hν : ∀ m, IsProbabilityMeasure (ν m))
    (hprefix : ∀ m (hm : n ≤ m),
      (ν m).map (fun v : Fin m → ℝ ↦ fun i : Fin n ↦ v ⟨i.1, lt_of_lt_of_le i.2 hm⟩) =
        Measure.pi fun _ : Fin n ↦ μ) :
    ∫ s : Σ m : ℕ, Fin m → ℝ,
        (if h : n ≤ s.1 then φ (fun i : Fin n ↦ s.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩) else 0)
        ∂(Measure.sum fun m : ℕ ↦ p m • (ν m).map (Sigma.mk m)) =
      (∑' m : ℕ, if n ≤ m then (p m).toReal else 0) *
        ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
  let Ψ : (Σ m : ℕ, Fin m → ℝ) → ℝ := fun s ↦
    if h : n ≤ s.1 then φ (fun i : Fin n ↦ s.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩) else 0
  have hΨ_meas : Measurable Ψ := measurable_prefix_test hφ
  have hΨ_bd : ∀ s, Ψ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
    dsimp [Ψ]; split_ifs <;> [exact hφ_bd _; simp]
  have _ := isProbabilityMeasure_poissonSigma hsum ν hν
  rw [integral_sum_measure (Integrable.of_bound hΨ_meas.aestronglyMeasurable 1
    (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hΨ_bd s).1]; exact (hΨ_bd s).2))]
  have hterm (m : ℕ) : ∫ s, Ψ s ∂(p m • (ν m).map (Sigma.mk m)) =
      (if n ≤ m then (p m).toReal else 0) * ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦ μ) := by
    have _ := hν m
    rw [integral_smul_measure, integral_map (measurable_sigmaMk m).aemeasurable
      hΨ_meas.aestronglyMeasurable]
    by_cases hnm : n ≤ m
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hnm h,
        show (fun v : Fin m → ℝ ↦ Ψ ⟨m, v⟩) = fun v ↦ φ (fun i : Fin n ↦
          v ⟨i.1, lt_of_lt_of_le i.2 hnm⟩) from funext fun v ↦ by simp [Ψ, hnm],
        smul_eq_mul, ← hprefix m hnm,
        integral_map (Measurable.of_eval fun _ ↦ measurable_pi_apply _).aemeasurable
          hφ.aestronglyMeasurable]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnm]; simp [Ψ, hnm]
  simp_rw [hterm, tsum_mul_right]

private lemma test_diff_sq_le_chiSqDiv {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : α → ℝ} (hf : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hμ : μ = ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    {Ψ : α → ℝ} (hΨ : Measurable Ψ) (hΨ_bd : ∀ x, Ψ x ∈ Set.Icc (0 : ℝ) 1)
    (hχ : chiSqDiv μ ν ≠ ∞) :
    4 * (∫ x, Ψ x ∂μ - ∫ x, Ψ x ∂ν) ^ 2 ≤ (chiSqDiv μ ν).toReal := by
  have hμ_univ : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = 1 := by
    rw [← measure_univ (μ := μ), hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hf_int_enn : Integrable (fun x ↦ ENNReal.ofReal (f x)) ν :=
    ⟨(ENNReal.continuous_ofReal.measurable.comp hf).aemeasurable.aestronglyMeasurable,
      by rw [hasFiniteIntegral_iff_eNorm]; simp [hμ_univ]⟩
  have hf_int : Integrable f ν := ⟨hf.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm]; simp_rw [Real.eNorm_eq_ofReal (hf_nn _)]
    rw [hμ_univ]; exact ENNReal.one_lt_top⟩
  have hΨ_int_ν : Integrable Ψ ν := Integrable.of_bound hΨ.aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hΨ_bd x).1]; exact (hΨ_bd x).2)
  have hΨf_int : Integrable (fun x ↦ Ψ x * f x) ν := hf_int.mono'
    (hΨ.mul hf).aestronglyMeasurable (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΨ_bd x).1, abs_of_nonneg (hf_nn x)]
      exact mul_le_of_le_one_left (hf_nn x) (hΨ_bd x).2)
  have hf_one : ∫ x, f x ∂ν = 1 := by
    have h := ENNReal.toReal_ofReal (integral_nonneg hf_nn : 0 ≤ ∫ x, f x ∂ν)
    rw [← h, ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hμ_univ,
      ENNReal.toReal_one]
  have hμ_int : ∫ x, Ψ x ∂μ = ∫ x, Ψ x * f x ∂ν := by
    rw [hμ, integral_withDensity_eq_integral_toReal_smul (f := fun x ↦ ENNReal.ofReal (f x))
      (ENNReal.continuous_ofReal.measurable.comp hf) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hf_nn x), smul_eq_mul, mul_comm])
  have hdiff : ∫ x, Ψ x ∂μ - ∫ x, Ψ x ∂ν = ∫ x, (Ψ x - 1 / 2) * (f x - 1) ∂ν := by
    have h1 : Integrable (fun x ↦ Ψ x * f x - Ψ x) ν := hΨf_int.sub hΨ_int_ν
    have h2 : Integrable (fun x ↦ 1 / 2 * f x - 1 / 2) ν :=
      (hf_int.const_mul (1 / 2)).sub (integrable_const (1 / 2))
    rw [show (fun x ↦ (Ψ x - 1 / 2) * (f x - 1)) =
        fun x ↦ (Ψ x * f x - Ψ x) - (1 / 2 * f x - 1 / 2) from funext fun x ↦ by ring,
      integral_sub h1 h2, integral_sub hΨf_int hΨ_int_ν,
      integral_sub (hf_int.const_mul (1 / 2)) (integrable_const (1 / 2)), integral_const_mul,
      hf_one, integral_const, smul_eq_mul, probReal_univ, one_mul, mul_one, sub_self, sub_zero,
      hμ_int]
  have hle_tv : 2 * |∫ x, Ψ x ∂μ - ∫ x, Ψ x ∂ν| ≤ tvDist μ ν := by
    have htv_eq : tvDist μ ν = ∫ x, |1 - f x| ∂ν := by
      rw [hμ, tvDist_withDensity_self_eq_integral hf_int_enn]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hf_nn x)])
    rw [hdiff, htv_eq]
    have hprod_int : Integrable (fun x ↦ (Ψ x - 1 / 2) * (f x - 1)) ν :=
      ((hΨf_int.sub hΨ_int_ν).sub ((hf_int.const_mul (1 / 2)).sub
        (integrable_const (1 / 2)))).congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply]; ring)
    calc 2 * |∫ x, (Ψ x - 1 / 2) * (f x - 1) ∂ν|
        ≤ 2 * ∫ x, |(Ψ x - 1 / 2) * (f x - 1)| ∂ν := mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun x ↦ (Ψ x - 1 / 2) * (f x - 1))) (by norm_num)
      _ = ∫ x, 2 * |(Ψ x - 1 / 2) * (f x - 1)| ∂ν := (integral_const_mul 2 _).symm
      _ ≤ ∫ x, |1 - f x| ∂ν := by
        refine integral_mono (hprod_int.abs.const_mul 2) ((integrable_const 1).sub hf_int).abs
          fun x ↦ ?_
        rw [abs_mul, abs_sub_comm (f x) 1]
        have hΨ_half : |Ψ x - 1 / 2| ≤ 1 / 2 :=
          abs_sub_le_iff.mpr ⟨by linarith [(hΨ_bd x).2], by linarith [(hΨ_bd x).1]⟩
        calc 2 * (|Ψ x - 1 / 2| * |1 - f x|) ≤ 2 * (1 / 2 * |1 - f x|) := by gcongr
          _ = |1 - f x| := by ring
  have hsq_tv : 4 * (∫ x, Ψ x ∂μ - ∫ x, Ψ x ∂ν) ^ 2 ≤ ((etvDist μ ν ^ 2).toReal) := by
    rw [show 4 * (∫ x, Ψ x ∂μ - ∫ x, Ψ x ∂ν) ^ 2 = (2 * |∫ x, Ψ x ∂μ - ∫ x, Ψ x ∂ν|) ^ 2 by
        rw [mul_pow, sq_abs]; ring, ENNReal.toReal_pow, ← tvDist]
    exact pow_le_pow_left₀ (by positivity) hle_tv 2
  exact hsq_tv.trans (ENNReal.toReal_mono hχ (etvDist_sq_le_chiSqDiv (μ := μ) (ν := ν)))

/-- **Theorem 3 (`\label{thm:lower_bound}`):** any randomized test distinguishing `u` from
`continuousAltSet L ε` with Type I and Type II errors at most `0.1` requires `Ω(ε^{-5/2})`
samples. -/
theorem continuous_uniformity_lower_bound {L : ℝ≥0} (hL : 0 < L) :
    ∃ c > 0, ∀ ε : ℝ, 0 < ε → ε ≤ min (1 / 8 : ℝ) ((L : ℝ) / 16) →
      ∀ (n : ℕ) (φ : (Fin n → ℝ) → ℝ), Measurable φ → (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) →
        (∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦ continuousUniformMeasure) ≤ 0.1) →
        (∀ μ ∈ continuousAltSet L ε, ∫ x, (1 - φ x) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤ 0.1) →
        c * ε ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) := by
  have hlog_pos : 0 < Real.log 1.64 := Real.log_pos (by norm_num)
  refine ⟨Real.sqrt (36 * Real.log 1.64 / 16 ^ 5 * (L : ℝ)), by positivity, ?_⟩
  intro ε hε0 hε_le n φ hφ_meas hφ_bd htype1 htype2
  have hε_eight : ε ≤ 1 / 8 := hε_le.trans (min_le_left _ _)
  have hε_L : ε ≤ (L : ℝ) / 16 := hε_le.trans (min_le_right _ _)
  let k : ℕ := Nat.floor ((L : ℝ) / (16 * ε))
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  have hk_ge_one : 1 ≤ k := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr (by linarith))
  have hk_le : (k : ℝ) ≤ (L : ℝ) / (16 * ε) := Nat.floor_le (by positivity)
  have hk_ge_half : (L : ℝ) / (32 * ε) ≤ (k : ℝ) := by
    have hhalf : (L : ℝ) / (32 * ε) = ((L : ℝ) / (16 * ε)) / 2 := by ring
    by_cases hlt2 : (L : ℝ) / (16 * ε) < 2
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_ge_one
      linarith
    · have hk_gt : (L : ℝ) / (16 * ε) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
      have hge2 : 2 ≤ (L : ℝ) / (16 * ε) := not_lt.mp hlt2
      linarith
  have hL_bound : (L : ℝ) / (4 * k) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hmul : (L : ℝ) ≤ (k : ℝ) * (32 * ε) := (div_le_iff₀ (by positivity)).mp hk_ge_half
    nlinarith
  have hε_alt : ε < (L : ℝ) / (8 * k) := by
    rw [lt_div_iff₀ (by positivity)]
    have hmul : (k : ℝ) * (16 * ε) ≤ (L : ℝ) := (le_div_iff₀ (by positivity)).mp hk_le
    nlinarith [show (0 : ℝ) < k by exact_mod_cast hk_ge_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exfalso
    let μ0 := densityMeasureOnUnit (lowerBoundDensity L k fun _ ↦ true)
    have hμ0_mem := densityMeasureOnUnit_lowerBoundDensity_mem_alt hk_ge_one hL_bound hε_alt
      (fun _ ↦ true)
    have _ := isProbabilityMeasure_densityMeasureOnUnit
      (isUnitIntervalLipDensity_lowerBoundDensity hk_ge_one hL_bound (fun _ ↦ true))
    have hfin0 : ∀ (g : (Fin 0 → ℝ) → ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
        ∫ x, g x ∂(Measure.pi fun _ ↦ μ) = g Fin.elim0 := fun g μ _ ↦ by
      rw [show g = fun _ ↦ g Fin.elim0 from funext fun x ↦ congrArg g (Subsingleton.elim x _),
        integral_const, smul_eq_mul, probReal_univ, one_mul]
    rw [hfin0 φ continuousUniformMeasure] at htype1
    have htype2' := htype2 μ0 hμ0_mem; rw [hfin0 (fun x ↦ 1 - φ x) μ0] at htype2'; linarith
  · have hsum_p : ∑' m : ℕ, poissonMeasure (2 * n : ℝ≥0) {m} = 1 :=
      poissonMeasure_tsum_singleton (2 * n : ℝ≥0)
    have htail : (1 / 2 : ℝ) ≤
        ∑' m : ℕ, if n ≤ m then (poissonMeasure (2 * n : ℝ≥0) {m}).toReal else 0 := by
      have hge := poissonMeasure_ge_half hn_pos
      have hsum_set : (poissonMeasure (2 * n : ℝ≥0)).real {m : ℕ | n ≤ m} =
          ∑' m : ℕ, if n ≤ m then (poissonMeasure (2 * n : ℝ≥0) {m}).toReal else 0 := by
        rw [Measure.real_def, ← lintegral_indicator_one .of_discrete, lintegral_countable',
          ENNReal.tsum_toReal_eq (fun m ↦ by
            by_cases hm : n ≤ m <;> simp [hm, poissonMeasure_singleton])]
        exact tsum_congr fun m ↦ by by_cases hm : n ≤ m <;> simp [hm]
      linarith
    let Ψ : (Σ m : ℕ, Fin m → ℝ) → ℝ := fun s ↦
      if h : n ≤ s.1 then φ (fun i : Fin n ↦ s.2 ⟨i.1, lt_of_lt_of_le i.2 h⟩) else 0
    have hΨ_meas : Measurable Ψ := measurable_prefix_test hφ_meas
    have hΨ_bd : ∀ s, Ψ s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
      dsimp [Ψ]; split_ifs <;> [exact hφ_bd _; simp]
    have hnull_int : ∫ s, Ψ s ∂(poissonizedUniform n) =
        (∑' m : ℕ, if n ≤ m then (poissonMeasure (2 * n : ℝ≥0) {m}).toReal else 0) *
          ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦ continuousUniformMeasure) := by
      rw [poissonizedUniform_def]
      exact integral_induced_test (μ := continuousUniformMeasure) hφ_meas hφ_bd
        (fun m ↦ poissonMeasure (2 * n : ℝ≥0) {m}) hsum_p
        (fun m ↦ Measure.pi fun _ : Fin m ↦ continuousUniformMeasure) (fun _ ↦ inferInstance)
        (fun m hm ↦ pi_map_prefix_eq continuousUniformMeasure hm)
    have halt_int : ∀ z : Fin k → Bool,
        ∫ s, Ψ s ∂(Measure.sum fun m : ℕ ↦ poissonMeasure (2 * n : ℝ≥0) {m} •
          (Measure.pi fun _ : Fin m ↦ densityMeasureOnUnit (lowerBoundDensity L k z)).map
            (Sigma.mk m)) =
        (∑' m : ℕ, if n ≤ m then (poissonMeasure (2 * n : ℝ≥0) {m}).toReal else 0) *
          ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦ densityMeasureOnUnit (lowerBoundDensity L k z)) :=
      fun z ↦ by
        have _ := isProbabilityMeasure_densityMeasureOnUnit
          (isUnitIntervalLipDensity_lowerBoundDensity hk_ge_one hL_bound z)
        exact integral_induced_test (μ := densityMeasureOnUnit (lowerBoundDensity L k z))
          hφ_meas hφ_bd (fun m ↦ poissonMeasure (2 * n : ℝ≥0) {m}) hsum_p
          (fun m ↦ Measure.pi fun _ : Fin m ↦ densityMeasureOnUnit (lowerBoundDensity L k z))
          (fun _ ↦ inferInstance)
          (fun m hm ↦ pi_map_prefix_eq (densityMeasureOnUnit (lowerBoundDensity L k z)) hm)
    have hmix_int : ∫ s, Ψ s ∂(poissonizedMix L k n) =
        (∑' m : ℕ, if n ≤ m then (poissonMeasure (2 * n : ℝ≥0) {m}).toReal else 0) *
          ((2 : ℝ)⁻¹ ^ k * ∑ z : Fin k → Bool, ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦
            densityMeasureOnUnit (lowerBoundDensity L k z))) := by
      have hmix_eq : poissonizedMix L k n = ((2 : ℝ≥0∞)⁻¹ ^ k) • ∑ z : Fin k → Bool,
          Measure.sum fun m : ℕ ↦ poissonMeasure (2 * n : ℝ≥0) {m} •
            (Measure.pi fun _ : Fin m ↦ densityMeasureOnUnit (lowerBoundDensity L k z)).map
              (Sigma.mk m) := by
        ext S hS
        rw [poissonizedMix_def, Measure.sum_apply _ hS, smul_apply, finset_sum_measure_apply]
        simp_rw [Measure.sum_apply _ hS]
        have hterm (m : ℕ) : (poissonMeasure (2 * n : ℝ≥0) {m} •
            (lowerBoundMixSampleMeasure L k m).map (Sigma.mk m)) S =
            ((2 : ℝ≥0∞)⁻¹ ^ k) * ∑ z : Fin k → Bool,
              (poissonMeasure (2 * n : ℝ≥0) {m} • (Measure.pi fun _ : Fin m ↦
                densityMeasureOnUnit (lowerBoundDensity L k z)).map (Sigma.mk m)) S := by
          rw [smul_apply, Measure.map_apply (measurable_sigmaMk m) hS,
            lowerBoundMixSampleMeasure_def, smul_apply, finset_sum_measure_apply, smul_eq_mul,
            smul_eq_mul, mul_left_comm, Finset.mul_sum]
          refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
          rw [smul_apply, Measure.map_apply (measurable_sigmaMk m) hS, smul_eq_mul]
        simp_rw [hterm, ENNReal.tsum_mul_left, ennreal_tsum_finset_sum Finset.univ]; rfl
      have hint_z : ∀ z : Fin k → Bool, Integrable Ψ (Measure.sum fun m : ℕ ↦
          poissonMeasure (2 * n : ℝ≥0) {m} • (Measure.pi fun _ : Fin m ↦
            densityMeasureOnUnit (lowerBoundDensity L k z)).map (Sigma.mk m)) := fun z ↦ by
        have _ := isProbabilityMeasure_densityMeasureOnUnit
          (isUnitIntervalLipDensity_lowerBoundDensity hk_ge_one hL_bound z)
        have _ := isProbabilityMeasure_poissonSigma hsum_p
          (fun m ↦ Measure.pi fun _ : Fin m ↦ densityMeasureOnUnit (lowerBoundDensity L k z))
          (fun _ ↦ inferInstance)
        exact Integrable.of_bound hΨ_meas.aestronglyMeasurable 1
          (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hΨ_bd s).1]; exact (hΨ_bd s).2)
      rw [hmix_eq, integral_smul_measure,
        integral_finset_sum_measure Finset.univ _ (fun z _ ↦ hint_z z)]
      simp_rw [halt_int, ← Finset.mul_sum, ENNReal.toReal_pow, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat, smul_eq_mul]; ring
    have htype2_alt : ∀ z : Fin k → Bool, 0.9 ≤ ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦
        densityMeasureOnUnit (lowerBoundDensity L k z)) := fun z ↦ by
      let μz := densityMeasureOnUnit (lowerBoundDensity L k z)
      have _ := isProbabilityMeasure_densityMeasureOnUnit
        (isUnitIntervalLipDensity_lowerBoundDensity hk_ge_one hL_bound z)
      have h2 := htype2 μz
        (densityMeasureOnUnit_lowerBoundDensity_mem_alt hk_ge_one hL_bound hε_alt z)
      have hint_φ : Integrable φ (Measure.pi fun _ : Fin n ↦ μz) :=
        Integrable.of_bound hφ_meas.aestronglyMeasurable 1
          (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (hφ_bd x).1]; exact (hφ_bd x).2)
      rw [integral_sub (integrable_const 1) hint_φ, integral_const, smul_eq_mul,
        probReal_univ, one_mul] at h2; linarith
    have havg : 0.9 ≤ (2 : ℝ)⁻¹ ^ k * ∑ z : Fin k → Bool,
        ∫ x, φ x ∂(Measure.pi fun _ : Fin n ↦ densityMeasureOnUnit (lowerBoundDensity L k z)) := by
      have hsum_ge := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ htype2_alt z
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul] at hsum_ge
      calc (0.9 : ℝ) = (2 : ℝ)⁻¹ ^ k * ((2 ^ k : ℕ) * 0.9) := by
            push_cast; rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
        _ ≤ _ := by gcongr
    have hdiff_ge : 0.4 ≤ ∫ s, Ψ s ∂(poissonizedMix L k n) - ∫ s, Ψ s ∂(poissonizedUniform n) := by
      rw [hmix_int, hnull_int, ← mul_sub]
      exact (by norm_num : (0.4 : ℝ) = (1 / 2 : ℝ) * 0.8).trans_le
        (mul_le_mul htail (by linarith) (by norm_num) (by linarith))
    have instU := isProbabilityMeasure_poissonizedUniform n
    have instM := isProbabilityMeasure_poissonizedMix hk_ge_one hL_bound n
    have hchi_le := chiSqDiv_poissonizedMix_le hk_ge_one hL_bound n
    have hmix_nn : ∀ s : Σ m : ℕ, Fin m → ℝ, 0 ≤ lowerBoundMixDensity L k s.1 s.2 := fun s ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦
        Finset.prod_nonneg fun i _ ↦ lowerBoundDensity_nonneg hk_ge_one hL_bound z (s.2 i))
    have htest_bound := @test_diff_sq_le_chiSqDiv _ _ _ _ instM instU
      (fun s ↦ lowerBoundMixDensity L k s.1 s.2)
      (measurable_of_sigma fun m ↦ measurable_lowerBoundMixDensity L k m) hmix_nn
      (poissonizedMix_eq_withDensity hk_ge_one hL_bound n) Ψ hΨ_meas hΨ_bd
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hchi_le)
    have h064 : 0.64 ≤ (chiSqDiv (poissonizedMix L k n) (poissonizedUniform n)).toReal :=
      (by nlinarith [hdiff_ge] : (0.64 : ℝ) ≤ 4 * (∫ s, Ψ s ∂(poissonizedMix L k n) -
        ∫ s, Ψ s ∂(poissonizedUniform n)) ^ 2).trans htest_bound
    have hchi_real : (chiSqDiv (poissonizedMix L k n) (poissonizedUniform n)).toReal ≤
        Real.exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * ((1 : ℝ) / (2 * k)) ^ 5 / 36) - 1 :=
      (ENNReal.toReal_mono ENNReal.ofReal_ne_top hchi_le).trans_eq
        (ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.one_le_exp (by positivity))))
    have hlog_le : Real.log 1.64 ≤ (n : ℝ) ^ 2 * (L : ℝ) ^ 4 * ((1 : ℝ) / (2 * k)) ^ 5 / 36 := by
      rw [← Real.log_exp ((n : ℝ) ^ 2 * (L : ℝ) ^ 4 * ((1 : ℝ) / (2 * k)) ^ 5 / 36)]
      exact Real.log_le_log (by norm_num) (by linarith)
    have hΔ_le : (1 : ℝ) / (2 * k) ≤ 16 * ε / L := by
      rw [div_le_div_iff₀ (by positivity) hL_pos]
      linarith [(div_le_iff₀ (by positivity)).mp hk_ge_half]
    have hlog_le' := hlog_le.trans (by gcongr :
      (n : ℝ) ^ 2 * (L : ℝ) ^ 4 * ((1 : ℝ) / (2 * k)) ^ 5 / 36 ≤
        (n : ℝ) ^ 2 * (L : ℝ) ^ 4 * (16 * ε / L) ^ 5 / 36)
    have hn_sq : 36 * Real.log 1.64 / 16 ^ 5 * (L : ℝ) * ε ^ (-5 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hε0.le, Real.rpow_natCast]
      rw [show (n : ℝ) ^ 2 * (L : ℝ) ^ 4 * (16 * ε / L) ^ 5 / 36 =
          (n : ℝ) ^ 2 * 16 ^ 5 * ε ^ 5 / (36 * (L : ℝ)) by field_simp,
        le_div_iff₀ (by positivity)] at hlog_le'
      rw [mul_inv_le_iff₀ (pow_pos hε0 5)]; nlinarith
    have hsq_eq : (Real.sqrt (36 * Real.log 1.64 / 16 ^ 5 * (L : ℝ)) * ε ^ (-(5 / 2 : ℝ))) ^ 2 ≤
        (n : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (ε ^ (-(5 / 2 : ℝ))) 2,
        ← Real.rpow_mul hε0.le, show (-(5 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -5 by norm_num]
      exact hn_sq
    exact le_of_sq_le_sq hsq_eq (Nat.cast_nonneg n)

/-- Deterministic `Bool`-valued test corollary of Theorem 3 (`\label{thm:lower_bound}`). -/
theorem continuous_uniformity_lower_bound_bool {L : ℝ≥0} (hL : 0 < L) :
    ∃ c > 0, ∀ ε : ℝ, 0 < ε → ε ≤ min (1 / 8 : ℝ) ((L : ℝ) / 16) →
      ∀ (n : ℕ) (φ : (Fin n → ℝ) → Bool), Measurable φ →
        ((Measure.pi fun _ : Fin n ↦ continuousUniformMeasure).real {x | φ x = true} ≤ 0.1) →
        (∀ μ ∈ continuousAltSet L ε,
          (Measure.pi fun _ : Fin n ↦ μ).real {x | φ x = false} ≤ 0.1) →
        c * ε ^ (-(5 / 2 : ℝ)) ≤ (n : ℝ) := by
  obtain ⟨c, hc, hbound⟩ := continuous_uniformity_lower_bound hL
  refine ⟨c, hc, fun ε hε0 hε_le n φ hφ_meas htype1 htype2 ↦ ?_⟩
  let ψ : (Fin n → ℝ) → ℝ := fun x ↦ if φ x then 1 else 0
  have hψ_meas : Measurable ψ :=
    Measurable.ite (hφ_meas (measurableSet_singleton true)) measurable_const measurable_const
  have hψ_bd : ∀ x, ψ x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦ by dsimp [ψ]; split_ifs <;> simp
  have h1 : ∫ x, ψ x ∂(Measure.pi fun _ : Fin n ↦ continuousUniformMeasure) ≤ 0.1 := by
    rw [show ψ = (φ ⁻¹' {true}).indicator (fun _ ↦ (1 : ℝ)) from
        funext fun x ↦ by by_cases hx : φ x = true <;> simp [ψ, hx],
      integral_indicator (hφ_meas (measurableSet_singleton true)), setIntegral_const,
      smul_eq_mul, mul_one]
    exact htype1
  have h2 : ∀ μ ∈ continuousAltSet L ε,
      ∫ x, (1 - ψ x) ∂(Measure.pi fun _ : Fin n ↦ μ) ≤ 0.1 := fun μ hμ ↦ by
    rw [show (fun x ↦ 1 - ψ x) = (φ ⁻¹' {false}).indicator (fun _ ↦ (1 : ℝ)) from
        funext fun x ↦ by cases hx : φ x <;> simp [ψ, hx],
      integral_indicator (hφ_meas (measurableSet_singleton false)), setIntegral_const,
      smul_eq_mul, mul_one]
    exact htype2 μ hμ
  exact hbound ε hε0 hε_le n ψ hψ_meas hψ_bd h1 h2

end Papers.arxiv_2110_06325
