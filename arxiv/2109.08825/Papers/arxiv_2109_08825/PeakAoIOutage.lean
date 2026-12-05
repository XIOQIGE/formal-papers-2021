module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Howard H. Yang, Ahmed Arafa, Tony Q. S.
   Quek, H. Vincent Poor, "Spatiotemporal Analysis for Age of Information in Random Access
   Networks under Last-Come First-Serve with Replacement Protocol", arXiv:2109.08825 (v1),
   https://arxiv.org/abs/2109.08825. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2109_08825.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Cdf

/-!
# Repaired Peak AoI Outage Probability (Theorem 3)

Formalizes Section III.C.2 (`AoI_RAN_TWC_v3.tex`, lines 536–568, eqs. (28)–(32)) of
`arXiv:2109.08825v1` (Yang, Arafa, Quek, Poor) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `peakAoIOutageAux`, `peakAoIOutageThreshold`, `repairedPeakAoIOutageProb`: shifted threshold
  parameter `c = A + 2 - 1 / xi`, repaired critical outage threshold, and piecewise CDF formula.
* `lt_condPeakAoIFormula_iff_lt_threshold`, `prob_peakAoI_outage_eq_measureReal_Iio`,
  `prob_peakAoI_outage_eq_cdf`, `prob_peakAoI_outage_eq_repaired`: exact algebraic equivalence and
  outage probability identities covering all `0 < xi <= 1`, `0 < p`, and `A : ℝ`.
* `errata_paperPeakAoIOutage_stmt_counterexample`,
  `errata_paperPeakAoIOutage_proof_counterexample`, `errata_paperPeakAoIOutage_uniform_cdf_lt`:
  pointwise and Uniform(0, 1) distribution counterexamples exposing the un-repaired source
  formulas in eqs. (28), (30), and (32).

## Formalization Notes

In Theorem 3 (`AoI_RAN_TWC_v3.tex`, lines 545, 557, 565), the proof flips the `+` sign on
`1 / (1 - (1 - xi) * (1 - p * mu))` to `-` in eq. (30) (line 557), producing an incorrect
quadratic root in eq. (32) (line 565), while eq. (28) (line 545) additionally mis-expands the
discriminant (`+ 2 * xi ^ 2 * c` and `- 3 * xi ^ 2` instead of `- 2 * xi ^ 2 * c` and `+ xi ^ 2`).
The repaired threshold `peakAoIOutageThreshold` uses the exact discriminant
`(xi * (c - 1)) ^ 2 + 4 * (1 - xi)` and linear term `2 - xi * (1 + c)`, and
`repairedPeakAoIOutageProb` also handles `xi = 1` (`1 / (A * p)` when `0 < A`) and `c <= 0`. Both
original paper formulas fail at `(xi, p, A, mu) = (1 / 2, 1 / 2, 4, 3 / 5)` and on the uniform
distribution over `(0, 1)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_08825

open MeasureTheory ProbabilityTheory Set

/-! ### Repaired peak AoI outage probability and counterexamples -/

/-- Auxiliary shifted threshold parameter `c = A + 2 - 1 / xi` for peak AoI outage analysis. -/
def peakAoIOutageAux (xi A : ℝ) : ℝ :=
  A + 2 - 1 / xi

/-- Defining equation for `peakAoIOutageAux`. -/
theorem peakAoIOutageAux_def (xi A : ℝ) :
    peakAoIOutageAux xi A = A + 2 - 1 / xi := (rfl)

/-- Applied formula for `peakAoIOutageAux`. -/
@[simp]
theorem peakAoIOutageAux_apply (xi A : ℝ) :
    peakAoIOutageAux xi A = A + 2 - 1 / xi := (rfl)

/-- Repaired critical transmission success threshold for peak AoI outage when `0 < xi < 1` and
`0 < c = A + 2 - 1 / xi`:
`(2 - xi * (1 + c) + sqrt ((xi * (c - 1)) ^ 2 + 4 * (1 - xi))) / (2 * c * (1 - xi) * p)`. -/
def peakAoIOutageThreshold (xi p A : ℝ) : ℝ :=
  let c := peakAoIOutageAux xi A
  (2 - xi * (1 + c) + Real.sqrt ((xi * (c - 1)) ^ 2 + 4 * (1 - xi))) /
    (2 * c * (1 - xi) * p)

/-- Defining equation for `peakAoIOutageThreshold`. -/
theorem peakAoIOutageThreshold_def (xi p A : ℝ) :
    peakAoIOutageThreshold xi p A =
      let c := peakAoIOutageAux xi A
      (2 - xi * (1 + c) + Real.sqrt ((xi * (c - 1)) ^ 2 + 4 * (1 - xi))) /
        (2 * c * (1 - xi) * p) := (rfl)

/-- Applied formula for `peakAoIOutageThreshold`. -/
@[simp]
theorem peakAoIOutageThreshold_apply (xi p A : ℝ) :
    peakAoIOutageThreshold xi p A =
      let c := peakAoIOutageAux xi A
      (2 - xi * (1 + c) + Real.sqrt ((xi * (c - 1)) ^ 2 + 4 * (1 - xi))) /
        (2 * c * (1 - xi) * p) := (rfl)

/-- Full piecewise repaired peak AoI outage probability against a probability distribution `F` on
`(0, ∞)`, covering `xi = 1`, `peakAoIOutageAux xi A <= 0`, and `0 < peakAoIOutageAux xi A`. -/
def repairedPeakAoIOutageProb (xi p A : ℝ) (F : Measure ℝ) : ℝ :=
  if xi = 1 then
    if A ≤ 0 then 1 else F.real (Set.Iio (1 / (A * p)))
  else if peakAoIOutageAux xi A ≤ 0 then
    1
  else
    F.real (Set.Iio (peakAoIOutageThreshold xi p A))

/-- Defining equation for `repairedPeakAoIOutageProb`. -/
theorem repairedPeakAoIOutageProb_def (xi p A : ℝ) (F : Measure ℝ) :
    repairedPeakAoIOutageProb xi p A F =
      if xi = 1 then
        if A ≤ 0 then 1 else F.real (Set.Iio (1 / (A * p)))
      else if peakAoIOutageAux xi A ≤ 0 then
        1
      else
        F.real (Set.Iio (peakAoIOutageThreshold xi p A)) := (rfl)

/-- Discriminant identity for the repaired quadratic peak AoI outage inequality:
`(xi * (c - 1)) ^ 2 + 4 * (1 - xi) = (xi * (1 + c) - 2) ^ 2 + 4 * c * (1 - xi) * xi`. -/
theorem peakAoIOutageDiscriminant_eq (xi A : ℝ) :
    let c := peakAoIOutageAux xi A
    (xi * (c - 1)) ^ 2 + 4 * (1 - xi) =
      (xi * (1 + c) - 2) ^ 2 + 4 * c * (1 - xi) * xi := by
  dsimp only; ring

/-- Positivity of the repaired outage discriminant whenever `xi < 1`. -/
theorem peakAoIOutageDiscriminant_pos {xi : ℝ} (hxi1 : xi < 1) (A : ℝ) :
    0 < (xi * (peakAoIOutageAux xi A - 1)) ^ 2 + 4 * (1 - xi) := by
  linarith [sq_nonneg (xi * (peakAoIOutageAux xi A - 1))]

/-- Positivity of `peakAoIOutageThreshold` for `0 < xi < 1`, `0 < p`, and `0 < c`. -/
theorem peakAoIOutageThreshold_pos {xi p A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi < 1) (hp : 0 < p)
    (hc : 0 < peakAoIOutageAux xi A) :
    0 < peakAoIOutageThreshold xi p A := by
  let c := peakAoIOutageAux xi A
  have hden : 0 < 2 * c * (1 - xi) * p := by positivity [sub_pos.mpr hxi1]
  have hdisc_lt : (2 - xi * (1 + c)) ^ 2 < (xi * (c - 1)) ^ 2 + 4 * (1 - xi) := by
    have heq := peakAoIOutageDiscriminant_eq xi A
    have h4 : 0 < 4 * c * (1 - xi) * xi := by positivity [sub_pos.mpr hxi1]
    have hsq : (2 - xi * (1 + c)) ^ 2 = (xi * (1 + c) - 2) ^ 2 := by ring
    dsimp only at heq; linarith
  have hsqrt : |2 - xi * (1 + c)| < Real.sqrt ((xi * (c - 1)) ^ 2 + 4 * (1 - xi)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hdisc_lt
  rw [peakAoIOutageThreshold_apply]
  exact div_pos (by linarith [neg_abs_le (2 - xi * (1 + c))]) hden

/-- Lower bound `1 / xi ≤ condPeakAoIFormula xi p mu` whenever `0 < xi ≤ 1`, `0 < p`,
`0 < mu`, and `p * mu ≤ 1`. -/
theorem inv_xi_le_condPeakAoIFormula {xi p mu : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp : 0 < p) (hmu : 0 < mu) (hpmu : p * mu ≤ 1) :
    1 / xi ≤ condPeakAoIFormula xi p mu := by
  have hpmu_pos : 0 < p * mu := mul_pos hp hmu
  have h1 : 1 ≤ 1 / (p * mu) := (one_le_div hpmu_pos).mpr hpmu
  have hden_pos : 0 < 1 - (1 - xi) * (1 - p * mu) := by
    rw [show 1 - (1 - xi) * (1 - p * mu) = xi + (1 - xi) * (p * mu) by ring]
    linarith [mul_nonneg (sub_nonneg.mpr hxi1) hpmu_pos.le]
  have h2 : 1 ≤ 1 / (1 - (1 - xi) * (1 - p * mu)) :=
    (one_le_div hden_pos).mpr
      (by linarith [mul_nonneg (sub_nonneg.mpr hxi1) (sub_nonneg.mpr hpmu)])
  rw [condPeakAoIFormula_apply]; linarith

/-- Whenever `A < 1 / xi` (and `0 < xi ≤ 1`, `0 < p`, `0 < mu`, `p * mu ≤ 1`), peak AoI outage
`A < condPeakAoIFormula xi p mu` always holds. -/
theorem lt_condPeakAoIFormula_of_lt_inv_xi {xi p mu A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp : 0 < p) (hmu : 0 < mu) (hpmu : p * mu ≤ 1) (hA : A < 1 / xi) :
    A < condPeakAoIFormula xi p mu :=
  hA.trans_le (inv_xi_le_condPeakAoIFormula hxi0 hxi1 hp hmu hpmu)

/-- Whenever `peakAoIOutageAux xi A ≤ 0`, `A < condPeakAoIFormula xi p mu` holds for all
`0 < xi ≤ 1`, `0 < p`, and `0 < mu`. -/
theorem lt_condPeakAoIFormula_of_aux_nonpos {xi p mu A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp : 0 < p) (hmu : 0 < mu) (hc : peakAoIOutageAux xi A ≤ 0) :
    A < condPeakAoIFormula xi p mu := by
  have hpmu_pos : 0 < p * mu := mul_pos hp hmu
  have hden_pos : 0 < 1 - (1 - xi) * (1 - p * mu) := by
    rw [show 1 - (1 - xi) * (1 - p * mu) = xi + (1 - xi) * (p * mu) by ring]
    linarith [mul_nonneg (sub_nonneg.mpr hxi1) hpmu_pos.le]
  rw [peakAoIOutageAux_apply] at hc; rw [condPeakAoIFormula_apply]
  linarith [one_div_pos.mpr hpmu_pos, one_div_pos.mpr hden_pos]

/-- Boundary case `xi = 1`: `A < condPeakAoIFormula 1 p mu ↔ A ≤ 0 ∨ mu < 1 / (A * p)` for
`0 < p`, `0 < mu`. -/
theorem lt_condPeakAoIFormula_xi_one_iff {p mu A : ℝ} (hp : 0 < p) (hmu : 0 < mu) :
    A < condPeakAoIFormula 1 p mu ↔ A ≤ 0 ∨ mu < 1 / (A * p) := by
  have hval : condPeakAoIFormula 1 p mu = 1 / (p * mu) := by
    simp only [condPeakAoIFormula_apply, sub_self, zero_mul, sub_zero, div_one]; ring
  rw [hval]
  have hpmu : 0 < p * mu := mul_pos hp hmu
  by_cases hA : A ≤ 0
  · exact ⟨fun _ ↦ Or.inl hA, fun _ ↦ hA.trans_lt (one_div_pos.mpr hpmu)⟩
  · push Not at hA
    simp only [hA.not_ge, false_or, lt_div_iff₀ hpmu, lt_div_iff₀ (mul_pos hA hp)]
    constructor <;> intro h <;> nlinarith

private lemma lt_condPeakAoIFormula_iff_quad {xi p mu A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp : 0 < p) (hmu : 0 < mu) :
    A < condPeakAoIFormula xi p mu ↔
      let b := p * mu; let c := peakAoIOutageAux xi A
      c * (1 - xi) * b ^ 2 + (xi * (1 + c) - 2) * b - xi < 0 := by
  let b := p * mu; let c := peakAoIOutageAux xi A
  have hb : 0 < b := mul_pos hp hmu
  have hden_eq : 1 - (1 - xi) * (1 - b) = xi + (1 - xi) * b := by ring
  have hden_pos : 0 < xi + (1 - xi) * b := by linarith [mul_nonneg (sub_nonneg.mpr hxi1) hb.le]
  have hsub : A < condPeakAoIFormula xi p mu ↔ c < 1 / b + 1 / (xi + (1 - xi) * b) := by
    dsimp only [c]; rw [condPeakAoIFormula_apply, peakAoIOutageAux_apply, hden_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hbd : 0 < b * (xi + (1 - xi) * b) := mul_pos hb hden_pos
  have hid : (1 / b + 1 / (xi + (1 - xi) * b)) * (b * (xi + (1 - xi) * b)) =
      (xi + (1 - xi) * b) + b := by field_simp [hb.ne', hden_pos.ne']
  rw [hsub, ← mul_lt_mul_iff_left₀ hbd, hid]
  dsimp only [b, c]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Repaired exact algebraic equivalence for peak AoI outage when `0 < xi < 1`, `0 < p`,
`0 < mu`, and `0 < peakAoIOutageAux xi A`:
`A < condPeakAoIFormula xi p mu ↔ mu < peakAoIOutageThreshold xi p A`. -/
theorem lt_condPeakAoIFormula_iff_lt_threshold {xi p mu A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi < 1)
    (hp : 0 < p) (hmu : 0 < mu) (hc : 0 < peakAoIOutageAux xi A) :
    A < condPeakAoIFormula xi p mu ↔ mu < peakAoIOutageThreshold xi p A := by
  rw [lt_condPeakAoIFormula_iff_quad hxi0 hxi1.le hp hmu, peakAoIOutageThreshold_apply]
  let c := peakAoIOutageAux xi A; let b := p * mu; let k := xi * (1 + c) - 2
  let D := (xi * (c - 1)) ^ 2 + 4 * (1 - xi)
  have hD : 0 < D := peakAoIOutageDiscriminant_pos hxi1 A
  have hc1xi : 0 < c * (1 - xi) := mul_pos hc (sub_pos.mpr hxi1)
  have hDeq : D = k ^ 2 + 4 * c * (1 - xi) * xi := by
    simpa [D, k, c] using peakAoIOutageDiscriminant_eq xi A
  have hquad_factor : 4 * c * (1 - xi) * (c * (1 - xi) * b ^ 2 + k * b - xi) =
      (2 * c * (1 - xi) * b + k) ^ 2 - Real.sqrt D ^ 2 := by
    rw [Real.sq_sqrt hD.le, hDeq]; ring
  have hquad_neg : c * (1 - xi) * b ^ 2 + k * b - xi < 0 ↔
      (2 * c * (1 - xi) * b + k) ^ 2 < Real.sqrt D ^ 2 := by
    rw [← mul_lt_mul_iff_of_pos_left (show 0 < 4 * c * (1 - xi) by linarith),
      mul_zero, hquad_factor, sub_neg]
  have hleft_pos : 0 < Real.sqrt D + (2 * c * (1 - xi) * b + k) := by
    have h4 : 0 < 4 * c * (1 - xi) * xi := by positivity
    have hsqrt_gt : |k| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg k) (by linarith [hDeq])
    linarith [neg_abs_le k, mul_pos (by linarith : 0 < 2 * c * (1 - xi)) (mul_pos hp hmu)]
  have hsq_lt : (2 * c * (1 - xi) * b + k) ^ 2 < Real.sqrt D ^ 2 ↔
      2 * c * (1 - xi) * b + k < Real.sqrt D := by
    rw [← sub_pos, sq_sub_sq, mul_pos_iff_of_pos_left hleft_pos, sub_pos]
  have hlin : 2 * c * (1 - xi) * b + k < Real.sqrt D ↔
      mu < (-k + Real.sqrt D) / (2 * c * (1 - xi) * p) := by
    rw [lt_div_iff₀ (mul_pos (by linarith) hp)]; dsimp [b]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  dsimp only [c, k] at hquad_neg
  rw [hquad_neg, hsq_lt, hlin, show (-k + Real.sqrt D) / (2 * c * (1 - xi) * p) =
    (2 - xi * (1 + c) + Real.sqrt ((xi * (c - 1)) ^ 2 + 4 * (1 - xi))) /
      (2 * c * (1 - xi) * p) by dsimp [k, D]; ring_nf]

/-- When `0 < xi < 1`, `0 < p ≤ 1`, `0 < peakAoIOutageAux xi A`, and `A < 1 / xi`, the
repaired outage threshold strictly exceeds `1`. -/
theorem one_lt_peakAoIOutageThreshold {xi p A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hc : 0 < peakAoIOutageAux xi A) (hA : A < 1 / xi) :
    1 < peakAoIOutageThreshold xi p A :=
  (lt_condPeakAoIFormula_iff_lt_threshold hxi0 hxi1 hp0 zero_lt_one hc).mp
    (lt_condPeakAoIFormula_of_lt_inv_xi hxi0 hxi1.le hp0 zero_lt_one (by linarith) hA)

/-- Probability identity for peak AoI outage when `0 < xi < 1`, `0 < p`, and
`0 < peakAoIOutageAux xi A`. -/
theorem prob_peakAoI_outage_eq_measureReal_Iio {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mu0 : Ω → ℝ} {F : Measure ℝ}
    (hF : HasLaw mu0 F P) {xi p A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi < 1) (hp : 0 < p)
    (hc : 0 < peakAoIOutageAux xi A) (hmu_pos : ∀ᵐ ω ∂P, 0 < mu0 ω) :
    P.real {ω | A < condPeakAoIFormula xi p (mu0 ω)} =
      F.real (Set.Iio (peakAoIOutageThreshold xi p A)) := by
  have hae : ({ω : Ω | A < condPeakAoIFormula xi p (mu0 ω)} : Set Ω) =ᵐ[P]
      {ω : Ω | mu0 ω < peakAoIOutageThreshold xi p A} :=
    hmu_pos.mono fun _ hω ↦ lt_condPeakAoIFormula_iff_lt_threshold hxi0 hxi1 hp hω hc
  rw [measureReal_congr hae]; exact hF.measureReal_eq measurableSet_Iio

/-- CDF representation of peak AoI outage probability when `F` has no atom at the critical
threshold `peakAoIOutageThreshold xi p A`. -/
theorem prob_peakAoI_outage_eq_cdf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {mu0 : Ω → ℝ} {F : Measure ℝ} (hF : HasLaw mu0 F P)
    {xi p A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi < 1) (hp : 0 < p)
    (hc : 0 < peakAoIOutageAux xi A) (hmu_pos : ∀ᵐ ω ∂P, 0 < mu0 ω)
    (hnoatom : F {peakAoIOutageThreshold xi p A} = 0) :
    P.real {ω | A < condPeakAoIFormula xi p (mu0 ω)} =
      ProbabilityTheory.cdf F (peakAoIOutageThreshold xi p A) := by
  let _ : IsProbabilityMeasure F := hF.isProbabilityMeasure_iff.mp inferInstance
  have hu_ae : (Set.Iio (peakAoIOutageThreshold xi p A) : Set ℝ) =ᵐ[F]
      Set.Iic (peakAoIOutageThreshold xi p A) :=
    (ae_iff.mpr (by convert hnoatom using 2; ext; simp)).mono fun _ ht ↦
      ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle ht⟩
  rw [prob_peakAoI_outage_eq_measureReal_Iio hF hxi0 hxi1 hp hc hmu_pos,
    measureReal_congr hu_ae, ← cdf_eq_real]

/-- Full piecewise repaired peak AoI outage probability theorem covering all `0 < xi ≤ 1`,
`0 < p`, and `A : ℝ`. -/
theorem prob_peakAoI_outage_eq_repaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {mu0 : Ω → ℝ} {F : Measure ℝ} (hF : HasLaw mu0 F P)
    {xi p A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1) (hp : 0 < p)
    (hmu_pos : ∀ᵐ ω ∂P, 0 < mu0 ω) :
    P.real {ω | A < condPeakAoIFormula xi p (mu0 ω)} =
      repairedPeakAoIOutageProb xi p A F := by
  rw [repairedPeakAoIOutageProb_def]
  by_cases hxi_eq : xi = 1
  · subst hxi_eq; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    by_cases hA : A ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hA h]
      exact (measureReal_congr (hmu_pos.mono fun _ hω ↦ by
        simpa using (lt_condPeakAoIFormula_xi_one_iff hp hω).mpr (Or.inl hA))).trans probReal_univ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hA]
      have hae : ({ω : Ω | A < condPeakAoIFormula 1 p (mu0 ω)} : Set Ω) =ᵐ[P]
          {ω : Ω | mu0 ω < 1 / (A * p)} := hmu_pos.mono fun _ hω ↦ by
        simpa [hA] using lt_condPeakAoIFormula_xi_one_iff (A := A) hp hω
      rw [measureReal_congr hae]; exact hF.measureReal_eq measurableSet_Iio
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxi_eq]
    by_cases hc : peakAoIOutageAux xi A ≤ 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hc h]
      exact (measureReal_congr (hmu_pos.mono fun _ hω ↦ by
        simpa using lt_condPeakAoIFormula_of_aux_nonpos hxi0 hxi1 hp hω hc)).trans probReal_univ
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      exact prob_peakAoI_outage_eq_measureReal_Iio hF hxi0 (lt_of_le_of_ne hxi1 hxi_eq) hp
        (not_le.mp hc) hmu_pos

/-- Whenever `A < 1 / xi` and `0 < mu0 ω` with `p * mu0 ω ≤ 1` almost surely, peak AoI outage
holds with probability `1`. -/
theorem prob_peakAoI_outage_eq_one_of_lt_inv_xi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {mu0 : Ω → ℝ} {xi p A : ℝ} (hxi0 : 0 < xi) (hxi1 : xi ≤ 1)
    (hp : 0 < p) (hpmu : ∀ᵐ ω ∂P, 0 < mu0 ω ∧ p * mu0 ω ≤ 1) (hA : A < 1 / xi) :
    P.real {ω | A < condPeakAoIFormula xi p (mu0 ω)} = 1 :=
  (measureReal_congr (hpmu.mono fun _ ⟨hω0, hω1⟩ ↦ by
    simpa using lt_condPeakAoIFormula_of_lt_inv_xi hxi0 hxi1 hp hω0 hω1 hA)).trans probReal_univ

/-- Un-repaired critical threshold printed in the source theorem statement. -/
def paperPeakAoIOutageThresholdStmt (xi p A : ℝ) : ℝ :=
  let c := peakAoIOutageAux xi A
  (-xi * (1 + c) + Real.sqrt (xi ^ 2 * c ^ 2 + 4 * xi * c + 2 * xi ^ 2 * c - 3 * xi ^ 2)) /
    (2 * c * (1 - xi) * p)

/-- Defining equation for `paperPeakAoIOutageThresholdStmt`. -/
theorem paperPeakAoIOutageThresholdStmt_def (xi p A : ℝ) :
    paperPeakAoIOutageThresholdStmt xi p A =
      let c := peakAoIOutageAux xi A
      (-xi * (1 + c) + Real.sqrt (xi ^ 2 * c ^ 2 + 4 * xi * c + 2 * xi ^ 2 * c - 3 * xi ^ 2)) /
        (2 * c * (1 - xi) * p) := (rfl)

/-- Un-repaired critical threshold printed in the source proof. -/
def paperPeakAoIOutageThresholdProof (xi p A : ℝ) : ℝ :=
  let c := peakAoIOutageAux xi A
  (-xi * (1 + c) + Real.sqrt ((xi * (1 + c)) ^ 2 + 4 * xi * c * (1 - xi))) /
    (2 * c * (1 - xi) * p)

/-- Defining equation for `paperPeakAoIOutageThresholdProof`. -/
theorem paperPeakAoIOutageThresholdProof_def (xi p A : ℝ) :
    paperPeakAoIOutageThresholdProof xi p A =
      let c := peakAoIOutageAux xi A
      (-xi * (1 + c) + Real.sqrt ((xi * (1 + c)) ^ 2 + 4 * xi * c * (1 - xi))) /
        (2 * c * (1 - xi) * p) := (rfl)

/-- Concrete counterexample at `(xi, p, A, mu) = (1 / 2, 1 / 2, 4, 3 / 5)` showing that the
un-repaired source theorem-statement threshold fails: all standing parameter assumptions hold and
`4 < condPeakAoIFormula (1 / 2) (1 / 2) (3 / 5) = 190 / 39`, yet `3 / 5` strictly exceeds the
source statement threshold `(sqrt 53 - 5) / 4` (while lying strictly below the repaired
threshold `(sqrt 17 - 1) / 4`). -/
theorem errata_paperPeakAoIOutage_stmt_counterexample :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (3 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < peakAoIOutageAux (1 / 2) 4 ∧
      4 < condPeakAoIFormula (1 / 2) (1 / 2) (3 / 5) ∧
      paperPeakAoIOutageThresholdStmt (1 / 2) (1 / 2) 4 < 3 / 5 ∧
      3 / 5 < peakAoIOutageThreshold (1 / 2) (1 / 2) 4 := by
  have hc : peakAoIOutageAux (1 / 2) 4 = 4 := by rw [peakAoIOutageAux_apply]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hc]; norm_num,
    by rw [condPeakAoIFormula_apply]; norm_num, ?_, ?_⟩
  · rw [paperPeakAoIOutageThresholdStmt_def, hc]
    have hsqrt : Real.sqrt (53 / 4) < 37 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only
    rw [show (1 / 2 : ℝ) ^ 2 * 4 ^ 2 + 4 * (1 / 2) * 4 + 2 * (1 / 2) ^ 2 * 4 -
      3 * (1 / 2) ^ 2 = 53 / 4 by norm_num]; linarith
  · rw [peakAoIOutageThreshold_apply, hc]
    have hsqrt : (17 / 10 : ℝ) < Real.sqrt (17 / 4) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    dsimp only; rw [show ((1 / 2 : ℝ) * (4 - 1)) ^ 2 + 4 * (1 - 1 / 2) = 17 / 4 by norm_num]
    linarith

/-- Concrete counterexample at `(xi, p, A, mu) = (1 / 2, 1 / 2, 4, 3 / 5)` showing that the
un-repaired source proof threshold also fails: `4 < condPeakAoIFormula (1 / 2) (1 / 2) (3 / 5)`,
yet `3 / 5` strictly exceeds the source proof threshold `(sqrt 41 - 5) / 4`. -/
theorem errata_paperPeakAoIOutage_proof_counterexample :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (3 / 5 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < peakAoIOutageAux (1 / 2) 4 ∧
      4 < condPeakAoIFormula (1 / 2) (1 / 2) (3 / 5) ∧
      paperPeakAoIOutageThresholdProof (1 / 2) (1 / 2) 4 < 3 / 5 ∧
      3 / 5 < peakAoIOutageThreshold (1 / 2) (1 / 2) 4 := by
  have hc : peakAoIOutageAux (1 / 2) 4 = 4 := by rw [peakAoIOutageAux_apply]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by rw [hc]; norm_num,
    by rw [condPeakAoIFormula_apply]; norm_num, ?_,
    errata_paperPeakAoIOutage_stmt_counterexample.2.2.2.2.2.2⟩
  rw [paperPeakAoIOutageThresholdProof_def, hc]
  have hsqrt : Real.sqrt (41 / 4) < 37 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  dsimp only
  rw [show ((1 / 2 : ℝ) * (1 + 4)) ^ 2 + 4 * (1 / 2) * 4 * (1 - 1 / 2) = 41 / 4 by norm_num]
  linarith

/-- Distribution-level counterexample for the uniform probability measure on `(0, 1)`: both
un-repaired threshold CDF values strictly underestimate the true peak AoI outage probability. -/
theorem errata_paperPeakAoIOutage_uniform_cdf_lt :
    let F : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
    ProbabilityTheory.cdf F (paperPeakAoIOutageThresholdStmt (1 / 2) (1 / 2) 4) <
        F.real {mu : ℝ | 4 < condPeakAoIFormula (1 / 2) (1 / 2) mu} ∧
      ProbabilityTheory.cdf F (paperPeakAoIOutageThresholdProof (1 / 2) (1 / 2) 4) <
        F.real {mu : ℝ | 4 < condPeakAoIFormula (1 / 2) (1 / 2) mu} := by
  intro F
  let _ : IsProbabilityMeasure F := ⟨by simp [F, Real.volume_Ioo]⟩
  have hprob : F.real {mu : ℝ | 4 < condPeakAoIFormula (1 / 2) (1 / 2) mu} =
      F.real (Set.Iio (peakAoIOutageThreshold (1 / 2) (1 / 2) 4)) :=
    measureReal_congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with mu hmu
      exact lt_condPeakAoIFormula_iff_lt_threshold (by norm_num) (by norm_num)
        (by norm_num) hmu.1 (by rw [peakAoIOutageAux_apply]; norm_num)
  have hF_Iic_le {u : ℝ} : ProbabilityTheory.cdf F u ≤ max u 0 := by
    rw [cdf_eq_real, measureReal_def, Measure.restrict_apply measurableSet_Iic]
    have hle : (volume : Measure ℝ) (Set.Iic u ∩ Set.Ioo (0 : ℝ) 1) ≤
        (volume : Measure ℝ) (Set.Ioc (0 : ℝ) (max u 0)) :=
      measure_mono fun _ ⟨hx1, hx2, _⟩ ↦ ⟨hx2, hx1.trans (le_max_left u 0)⟩
    rw [Real.volume_Ioc, sub_zero] at hle
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (le_max_right u 0))
  have hF_three_fifths :
      (3 / 5 : ℝ) ≤ F.real (Set.Iio (peakAoIOutageThreshold (1 / 2) (1 / 2) 4)) := by
    have hlt := errata_paperPeakAoIOutage_stmt_counterexample.2.2.2.2.2.2
    have hle : ENNReal.ofReal (3 / 5) ≤
        F (Set.Iio (peakAoIOutageThreshold (1 / 2) (1 / 2) 4)) := by
      rw [Measure.restrict_apply measurableSet_Iio]
      have hm : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) (3 / 5)) ≤ (volume : Measure ℝ)
          (Set.Iio (peakAoIOutageThreshold (1 / 2) (1 / 2) 4) ∩ Set.Ioo (0 : ℝ) 1) :=
        measure_mono fun _ ⟨hx0, hx35⟩ ↦ ⟨hx35.trans hlt, hx0, hx35.trans (by norm_num)⟩
      rwa [Real.volume_Ioo, sub_zero] at hm
    exact (ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 5)).symm.trans_le
      (ENNReal.toReal_mono (measure_ne_top F _) hle)
  have h1 : max (paperPeakAoIOutageThresholdStmt (1 / 2) (1 / 2) 4) 0 < 3 / 5 :=
    max_lt errata_paperPeakAoIOutage_stmt_counterexample.2.2.2.2.2.1 (by norm_num)
  have h2 : max (paperPeakAoIOutageThresholdProof (1 / 2) (1 / 2) 4) 0 < 3 / 5 :=
    max_lt errata_paperPeakAoIOutage_proof_counterexample.2.2.2.2.2.1 (by norm_num)
  rw [hprob]
  exact ⟨by linarith [hF_Iic_le (u := paperPeakAoIOutageThresholdStmt (1 / 2) (1 / 2) 4)],
    by linarith [hF_Iic_le (u := paperPeakAoIOutageThresholdProof (1 / 2) (1 / 2) 4)]⟩

end Papers.arxiv_2109_08825
