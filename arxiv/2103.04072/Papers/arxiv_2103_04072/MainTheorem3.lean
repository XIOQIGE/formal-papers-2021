module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song-Liang Qiu, Qi Bao, Xiao-Yan Ma,
   Hong-Biao Jiang, "On a Conjecture Concerning the Approximates of Complete Elliptic Integral
   of the First Kind by Inverse Hyperbolic Tangent", arXiv:2103.04072,
   https://arxiv.org/abs/2103.04072. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_04072.PreliminariesC

import PaperLib.Analysis.Calculus.MonotoneRatio.BiernackiKrzyz
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Elementary
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.ModulusDerivative

/-!
# Question 1.5 and Theorem 1.3: Concavity of $h_1$ and Approximations of $\mathscr{K}(r)$

This module formalizes the positive resolution of Question 1.5 (`\label{Q1}`) and Theorem 1.3(1)–(5)
(`\label{Th3}`, `\label{K-arth1}`, `\label{K-arth2}`, `\label{K-arth3}`) of Song-Liang Qiu, Qi Bao,
Xiao-Yan Ma, and Hong-Biao Jiang (`arXiv:2103.04072`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2103.04072».strictConcaveOn_funH1`,
  `Papers.«arxiv-2103.04072».concaveOn_funH1`: strict concavity and concavity of
  $h_1(r) = r\mathscr{K}(r)/\mathrm{arth}\,r$ on $(0, 1)$ (Question 1.5 and Theorem 1.3(1)).
* `Papers.«arxiv-2103.04072».seqATilde_pos_of_two_le`,
  `Papers.«arxiv-2103.04072».hasSum_funH2`,
  `Papers.«arxiv-2103.04072».iteratedDeriv_funH2_pos`,
  `Papers.«arxiv-2103.04072».strictMonoOn_funH2`,
  `Papers.«arxiv-2103.04072».image_funH2_Ioo`: Maclaurin series, strict absolute monotonicity,
  and range of $h_2(n, \cdot)$ for $n \ge 1$ (Theorem 1.3(2)).
* `Papers.«arxiv-2103.04072».strictMonoOn_funH3`,
  `Papers.«arxiv-2103.04072».image_funH3_Ioo`: monotonicity and range of $h_3(n, \cdot)$ for
  $n \ge 1$ (Theorem 1.3(3)).
* `Papers.«arxiv-2103.04072».hasSum_funH4_num`,
  `Papers.«arxiv-2103.04072».strictMonoOn_funH4`,
  `Papers.«arxiv-2103.04072».image_funH4_Ioo`: monotonicity and range of $h_4$ (Theorem 1.3(4)).
* `Papers.«arxiv-2103.04072».two_div_pi_mul_legendreK_bounds_series`,
  `Papers.«arxiv-2103.04072».two_div_pi_mul_legendreK_bounds_polyP3`,
  `Papers.«arxiv-2103.04072».two_div_pi_mul_legendreK_bounds_quartic`,
  `Papers.«arxiv-2103.04072».best_lower_const_K_arth2`,
  `Papers.«arxiv-2103.04072».best_upper_const_K_arth2`,
  `Papers.«arxiv-2103.04072».best_lower_const_K_arth3`,
  `Papers.«arxiv-2103.04072».best_upper_const_K_arth3`: sharp double inequalities
  `\eqref{K-arth1}`–`\eqref{K-arth3}` and optimality of $\alpha, \beta, \delta, \eta$
  (Theorem 1.3(5)).

## Source correspondence

* `main.tex` (`arXiv:2103.04072`):
  - Question `\ref{Q1}` (lines 156–159).
  - Theorem `\ref{Th3}`(1)–(5), `\eqref{K-arth1}`–`\eqref{K-arth3}` (lines 216–248, 868–953).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2103_04072

open Filter Finset Set TauCeti.Real
open scoped Nat Topology

/-! ### Question 1.5 and Theorem 1.3(1): Concavity of $h_1$ -/

private def funH11 (r : ℝ) : ℝ := r * (r / (√(1 - r ^ 2) * Real.artanh r)) ^ 2

private def funH12 (r : ℝ) : ℝ := (r * legendreK r - legendreEc r * Real.artanh r) / r ^ 3

private lemma hasDerivAt_funH1 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt funH1 (-funH11 r * funH12 r) r := by
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have h1r : 0 < 1 - r ^ 2 := by linarith
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
  have hart : 0 < Real.artanh r := Real.artanh_pos hr
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hd_num : HasDerivAt (fun t : ℝ ↦ t * legendreK t)
      (1 * legendreK r + r * ((legendreEc r - (1 - r ^ 2) * legendreK r) / (r * (1 - r ^ 2))))
      r :=
    (hasDerivAt_id r).mul (hasDerivAt_legendreK hr1)
  have hd_q : HasDerivAt (fun t : ℝ ↦ t * legendreK t / Real.artanh t)
      (((1 * legendreK r + r * ((legendreEc r - (1 - r ^ 2) * legendreK r) /
          (r * (1 - r ^ 2)))) * Real.artanh r -
        r * legendreK r * (1 - r ^ 2)⁻¹) / Real.artanh r ^ 2) r :=
    hd_num.div (Real.hasDerivAt_artanh hr') hart.ne'
  have hd' : HasDerivAt funH1
      (((1 * legendreK r + r * ((legendreEc r - (1 - r ^ 2) * legendreK r) /
          (r * (1 - r ^ 2)))) * Real.artanh r -
        r * legendreK r * (1 - r ^ 2)⁻¹) / Real.artanh r ^ 2) r := by
    have heq : funH1 = fun t : ℝ ↦ t * legendreK t / Real.artanh t :=
      funext fun t ↦ funH1_def t
    rwa [heq]
  refine hd'.congr_deriv ?_
  have hsq : √(1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1r.le
  dsimp only [funH11, funH12]
  rw [div_pow, mul_pow, hsq]
  field_simp [hr.1.ne', h1r.ne', hart.ne']
  ring

private lemma funH11_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funH11 r := by
  have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r
  have hart : 0 < Real.artanh r := Real.artanh_pos hr
  dsimp only [funH11]
  exact mul_pos hr.1 (sq_pos_of_pos (div_pos hr.1 (mul_pos hs hart)))

private lemma strictMonoOn_funH11 : StrictMonoOn funH11 (Ioo 0 1) := by
  have heq : ∀ r ∈ Ioo (0 : ℝ) 1,
      funH11 r = r ^ 3 / ((1 - r ^ 2) * (Real.artanh r) ^ 2) := by
    intro r hr
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    dsimp only [funH11]
    rw [div_pow, mul_pow, Real.sq_sqrt h1r.le]
    ring
  refine (strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun r hr0 ↦ ?_).congr
    (fun r hr ↦ (heq r hr).symm)
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have h1r : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have hart : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
    exact ((continuousAt_id.pow 3).div
      ((continuousAt_const.sub (continuousAt_id.pow 2)).mul
        ((Real.continuousAt_artanh hr').pow 2))
      (mul_ne_zero h1r (pow_ne_zero 2 hart))).continuousWithinAt
  · rw [interior_Ioo] at hr0
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr0.1], hr0.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0.1, hr0.2]
    have hart : 0 < Real.artanh r := Real.artanh_pos hr0
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * r ^ 2) r := by
      convert (hasDerivAt_id' r).pow 3 using 1; ring
    have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * r) r :=
      ((hasDerivAt_const r 1).sub ((hasDerivAt_id r).pow 2)).congr_deriv (by simp)
    have hd_art2 : HasDerivAt (fun t : ℝ ↦ (Real.artanh t) ^ 2)
        (2 * Real.artanh r * (1 - r ^ 2)⁻¹) r := by
      convert (Real.hasDerivAt_artanh hr').pow 2 using 1; ring
    have hd_den : HasDerivAt (fun t : ℝ ↦ (1 - t ^ 2) * (Real.artanh t) ^ 2)
        (-2 * r * (Real.artanh r) ^ 2 +
          (1 - r ^ 2) * (2 * Real.artanh r * (1 - r ^ 2)⁻¹)) r :=
      hd_sub.mul hd_art2
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 3 / ((1 - t ^ 2) * (Real.artanh t) ^ 2)) _ r :=
      hd_num.div hd_den (mul_ne_zero h1r.ne' (pow_ne_zero 2 hart.ne'))
    rw [hd.deriv]
    have hnum_eq :
        3 * r ^ 2 * ((1 - r ^ 2) * (Real.artanh r) ^ 2) -
          r ^ 3 * (-2 * r * (Real.artanh r) ^ 2 +
            (1 - r ^ 2) * (2 * Real.artanh r * (1 - r ^ 2)⁻¹)) =
        r ^ 2 * Real.artanh r * ((3 - r ^ 2) * Real.artanh r - 2 * r) := by
      field_simp [h1r.ne']; ring
    rw [hnum_eq]
    have hart_gt : r < Real.artanh r := (one_lt_div hr0.1).mp (artanh_div_gt_one hr0)
    have hpos_fac : 0 < (3 - r ^ 2) * Real.artanh r - 2 * r := by
      nlinarith [sq_pos_of_pos hr0.1, hr0.2]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hr0.1) hart) hpos_fac)
      (sq_pos_of_pos (mul_pos h1r (sq_pos_of_pos hart)))

private lemma strictMonoOn_artanh_div : StrictMonoOn (fun r ↦ Real.artanh r / r) (Ioo 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ fun r hr0 ↦ ?_
  · intro r hr
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    exact ((Real.continuousAt_artanh hr').div continuousAt_id hr.1.ne').continuousWithinAt
  · rw [interior_Ioo] at hr0
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr0.1], hr0.2⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith [hr0.1, hr0.2]
    have hd : HasDerivAt (fun r : ℝ ↦ Real.artanh r / r)
        (((1 - r ^ 2)⁻¹ * r - Real.artanh r * 1) / r ^ 2) r :=
      (Real.hasDerivAt_artanh hr').div (hasDerivAt_id' r) hr0.1.ne'
    rw [hd.deriv]
    have hnum : (1 - r ^ 2)⁻¹ * r - Real.artanh r * 1 =
        (r - (1 - r ^ 2) * Real.artanh r) / (1 - r ^ 2) := by
      field_simp [h1r.ne']
    rw [hnum]
    exact div_pos (div_pos (sub_pos.mpr (one_sub_sq_mul_artanh_lt_self hr0)) h1r)
      (sq_pos_of_pos hr0.1)

private lemma strictMonoOn_funH12 : StrictMonoOn funH12 (Ioo 0 1) := by
  let num : ℝ → ℝ := fun r ↦ r * legendreK r - legendreEc r * Real.artanh r
  let den : ℝ → ℝ := fun r ↦ r ^ 3
  have hnum_diff : ∀ r ∈ Ioo (0 : ℝ) 1,
      HasDerivAt num (((legendreK r - legendreEc r) / r) * Real.artanh r) r := by
    intro r hr
    have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have h1r : 1 - r ^ 2 ≠ 0 := by linarith
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hd1 := (hasDerivAt_id' r).mul (hasDerivAt_legendreK hr1)
    have hd2 := (hasDerivAt_legendreEc hr1).mul (Real.hasDerivAt_artanh hr')
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [hr.1.ne', h1r]; ring
  have hden_diff : ∀ r : ℝ, HasDerivAt den (3 * r ^ 2) r := by
    intro r
    convert (hasDerivAt_id' r).pow 3 using 1; ring
  refine strictMonoOn_div_of_tendsto_zero_left
    (fun r hr ↦ (hnum_diff r hr).differentiableAt.differentiableWithinAt)
    (fun r _ ↦ (hden_diff r).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ by
      rw [(hden_diff r).deriv]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hr.1.ne'))
    ?_ ?_ ?_
  · have hcont : ContinuousAt num 0 :=
      (continuousAt_id.mul (hasDerivAt_legendreK_zero.continuousAt)).sub
        (continuous_legendreEc.continuousAt.mul
          (Real.continuousAt_artanh ⟨by norm_num, by norm_num⟩))
    have h0 : num 0 = 0 := by simp [num]
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont : ContinuousAt den 0 := (continuous_id.pow 3).continuousAt
    have h0 : den 0 = 0 := by simp [den]
    simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  · intro r hr s hs hrs
    dsimp only
    rw [(hnum_diff r hr).deriv, (hden_diff r).deriv,
      (hnum_diff s hs).deriv, (hden_diff s).deriv]
    have heq_rat : ∀ t ∈ Ioo (0 : ℝ) 1,
        (((legendreK t - legendreEc t) / t) * Real.artanh t) / (3 * t ^ 2) =
        (1 / 3) * (((legendreK t - legendreEc t) / t ^ 2) * (Real.artanh t / t)) := by
      intro t ht
      field_simp [ht.1.ne']
    rw [heq_rat r hr, heq_rat s hs]
    have h1 := strictMonoOn_legendreK_sub_legendreEc_div_sq hr hs hrs
    have h2 := strictMonoOn_artanh_div hr hs hrs
    have h1_pos : 0 < (legendreK r - legendreEc r) / r ^ 2 :=
      div_pos (sub_pos.mpr (legendreEc_lt_legendreK hr)) (sq_pos_of_pos hr.1)
    have h2_pos : 0 < Real.artanh r / r := div_pos (Real.artanh_pos hr) hr.1
    exact mul_lt_mul_of_pos_left (mul_lt_mul'' h1 h2 h1_pos.le h2_pos.le) (by norm_num)

private lemma funH12_pos {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 < funH12 r := by
  let s : ℝ := min (r / 2) (1 / 4)
  have hs0 : 0 < s := lt_min (by linarith [hr.1]) (by norm_num)
  have hs_le4 : s ≤ 1 / 4 := min_le_right _ _
  have hs1 : s < 1 := by linarith
  have hs_mem : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
  have hsr : s < r := (min_le_left _ _).trans_lt (by linarith [hr.1])
  have hs2_lt : s ^ 2 < 1 := by nlinarith
  have hs2_le : s ^ 2 ≤ 1 / 16 := by nlinarith
  have hK_ge : 1 + s ^ 2 / 4 ≤ 2 / Real.pi * legendreK s := by
    have hsum := hasSum_two_div_pi_mul_legendreK hs2_lt
    rw [← hsum.tsum_eq]
    have hle := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ)
      (fun n _ ↦ mul_nonneg (seqA_pos n).le (pow_nonneg hs0.le (2 * n)))
    rw [Finset.sum_pair (by decide)] at hle
    simp only [mul_zero, pow_zero, seqA_zero, mul_one, seqA_one] at hle
    linarith
  have hE_le : 2 / Real.pi * legendreEc s ≤ 1 - s ^ 2 / 4 := by
    have hsum := (hasSum_two_div_pi_mul_legendreEc hs2_lt).neg
    rw [← neg_neg (2 / Real.pi * legendreEc s), ← hsum.tsum_eq]
    have hle := hsum.summable.sum_le_tsum ({0, 1} : Finset ℕ) (fun n hn ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      have hn2 : 2 ≤ n := by omega
      have h2n1 : 0 < 2 * (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        linarith
      rw [neg_div, neg_mul, neg_neg]
      exact mul_nonneg (div_nonneg (seqA_pos n).le h2n1.le) (pow_nonneg hs0.le (2 * n)))
    rw [Finset.sum_pair (by decide)] at hle
    simp only [Nat.cast_zero, mul_zero, pow_zero, seqA_zero, mul_one,
      Nat.cast_one, seqA_one] at hle
    norm_num at hle
    linarith
  have hart_le : Real.artanh s / s ≤ 1 + 2 / 5 * s ^ 2 := by
    have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hs1⟩
    have hsum := hasSum_artanh_div hs' hs0.ne'
    have hshift := (hasSum_nat_add_iff' 2).mpr hsum
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hshift
    norm_num at hshift
    have hgeom : HasSum (fun n : ℕ ↦ s ^ 4 * (s ^ 2) ^ n) (s ^ 4 / (1 - s ^ 2)) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg s) hs2_lt).mul_left (s ^ 4)
      rwa [div_eq_mul_inv]
    have htail_le : Real.artanh s / s - (1 + s ^ 2 / 3) ≤ s ^ 4 / (1 - s ^ 2) := by
      rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
      refine hshift.summable.tsum_le_tsum (fun n ↦ ?_) hgeom.summable
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpow : s ^ (2 * (n + 2)) = s ^ 4 * (s ^ 2) ^ n := by
        rw [show 2 * (n + 2) = 4 + 2 * n by omega, pow_add, pow_mul]
      rw [hpow]
      exact div_le_self (by positivity) (by linarith)
    have h1s2 : 0 < 1 - s ^ 2 := by linarith
    have hfrac_le : s ^ 4 / (1 - s ^ 2) ≤ 1 / 15 * s ^ 2 := by
      rw [div_le_iff₀ h1s2]
      nlinarith [sq_pos_of_pos hs0]
    linarith
  have hnum_s : 0 < s * legendreK s - legendreEc s * Real.artanh s := by
    have hpi : 0 < Real.pi / 2 := Real.pi_div_two_pos
    have hdiff_pos : 0 < (1 + s ^ 2 / 4) - (1 - s ^ 2 / 4) * (1 + 2 / 5 * s ^ 2) := by
      nlinarith [sq_pos_of_pos hs0]
    have hE_nn : 0 ≤ legendreEc s :=
      (mul_pos (by linarith : 0 < 1 - s ^ 2) (legendreK_pos hs2_lt)).le.trans
        (one_sub_sq_mul_legendreK_lt_legendreEc hs_mem).le
    have hE_nonneg : 0 ≤ 2 / Real.pi * legendreEc s := by positivity
    have hart_nonneg : 0 ≤ Real.artanh s / s := div_nonneg (Real.artanh_nonneg hs0.le) hs0.le
    have hprod_le : (2 / Real.pi * legendreEc s) * (Real.artanh s / s) ≤
        (1 - s ^ 2 / 4) * (1 + 2 / 5 * s ^ 2) :=
      mul_le_mul hE_le hart_le hart_nonneg (by linarith)
    have hpi_eq : s * legendreK s - legendreEc s * Real.artanh s =
        (Real.pi / 2 * s) * ((2 / Real.pi * legendreK s) -
          (2 / Real.pi * legendreEc s) * (Real.artanh s / s)) := by
      field_simp [hs0.ne', Real.pi_ne_zero]
    rw [hpi_eq]
    exact mul_pos (mul_pos hpi hs0) (by linarith)
  have hs_pos : 0 < funH12 s := div_pos hnum_s (pow_pos hs0 3)
  exact hs_pos.trans (strictMonoOn_funH12 hs_mem hr hsr)

private lemma strictAntiOn_deriv_funH1 : StrictAntiOn (deriv funH1) (Ioo 0 1) := by
  intro r hr s hs hrs
  rw [(hasDerivAt_funH1 hr).deriv, (hasDerivAt_funH1 hs).deriv]
  have h1 := strictMonoOn_funH11 hr hs hrs
  have h2 := strictMonoOn_funH12 hr hs hrs
  have hprod := mul_lt_mul'' h1 h2 (funH11_pos hr).le (funH12_pos hr).le
  linarith

/-- Question 1.5 (`\label{Q1}`) and Theorem 1.3(1) (`\label{Th3}`):
$h_1(r) = r\mathscr{K}(r)/\mathrm{arth}\,r$ is strictly concave on $(0, 1)$. -/
theorem strictConcaveOn_funH1 : StrictConcaveOn ℝ (Ioo 0 1) funH1 := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1) ?_ ?_
  · intro r hr
    have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
    have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    exact ((continuousAt_id.mul ((hasDerivAt_legendreK hr1).continuousAt)).div
      (Real.continuousAt_artanh hr') (Real.artanh_pos hr).ne').continuousWithinAt
  · rw [interior_Ioo]
    exact strictAntiOn_deriv_funH1

/-- Question 1.5 (`\label{Q1}`) and Theorem 1.3(1) (`\label{Th3}`):
$h_1(r) = r\mathscr{K}(r)/\mathrm{arth}\,r$ is concave on $(0, 1)$. -/
theorem concaveOn_funH1 : ConcaveOn ℝ (Ioo 0 1) funH1 :=
  strictConcaveOn_funH1.concaveOn

/-! ### Theorem 1.3(2): Maclaurin Series, Absolute Monotonicity, and Range of $h_2$ -/

/-- Positivity of $\tilde{a}_k = \frac{3}{4(2k+1)} - a_k$ for all $k \ge 2$
(`\eqref{tildeak-ck}`). -/
theorem seqATilde_pos_of_two_le {k : ℕ} (hk : 2 ≤ k) : 0 < seqATilde k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h2m5 : 0 < 2 * ((m + 2 : ℕ) : ℝ) + 1 := by positivity
  have heq : seqATilde (m + 2) = (3 / 4 - seqC (m + 1)) / (2 * ((m + 2 : ℕ) : ℝ) + 1) := by
    rw [seqATilde_def, seqC_def]
    push_cast
    field_simp [h2m5.ne']; ring
  rw [heq]
  have hc_lt : seqC (m + 1) < 3 / 4 := by
    rw [← seqC_zero]
    exact strictAnti_seqC (Nat.succ_pos m)
  exact div_pos (sub_pos.mpr hc_lt) h2m5

lemma seqATilde_nonneg_of_one_le {k : ℕ} (hk : 1 ≤ k) : 0 ≤ seqATilde k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [seqATilde_one]
  · exact (seqATilde_pos_of_two_le hk2).le

/-- Maclaurin series expansion `\eqref{h2}` for $h_2(n, r)$ on $(-1, 1) \setminus \{0\}$. -/
theorem hasSum_funH2_of_ne_zero {n : ℕ} {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    HasSum (fun k : ℕ ↦ seqATilde (k + n + 1) * r ^ (2 * k)) (funH2 n r) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hart := (hasSum_artanh_div hr hr0).mul_left (3 / 4 : ℝ)
  have hK := hasSum_two_div_pi_mul_legendreK hr2
  have hdiff := hart.sub hK
  have hdiff_eq : (fun m : ℕ ↦ 3 / 4 * (r ^ (2 * m) / (2 * (m : ℝ) + 1)) - seqA m * r ^ (2 * m)) =
      fun m : ℕ ↦ seqATilde m * r ^ (2 * m) := by
    ext m
    rw [seqATilde_def]
    field_simp
  rw [hdiff_eq] at hdiff
  have hshift := (hasSum_nat_add_iff' (n + 1)).mpr hdiff
  have hdiv := hshift.div_const (r ^ (2 * (n + 1)))
  have hrhs : (3 / 4 * (Real.artanh r / r) - 2 / Real.pi * legendreK r -
      ∑ i ∈ range (n + 1), seqATilde i * r ^ (2 * i)) / r ^ (2 * (n + 1)) = funH2 n r := by
    rw [funH2_def]
    congr 1
    ring
  rw [hrhs] at hdiv
  refine hdiv.congr_fun fun k : ℕ ↦ ?_
  have hr_pow : r ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ hr0
  have hidx : k + (n + 1) = k + n + 1 := by omega
  rw [hidx, show 2 * (k + n + 1) = 2 * k + 2 * (n + 1) by omega, pow_add]
  field_simp [hr_pow]

/-- Theorem 1.3(2), `\eqref{h2}`: Maclaurin series of $h_2(n, r)$ on $(0, 1)$. -/
theorem hasSum_funH2 {n : ℕ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun k : ℕ ↦ seqATilde (k + n + 1) * r ^ (2 * k)) (funH2 n r) :=
  hasSum_funH2_of_ne_zero ⟨by linarith [hr.1], hr.2⟩ hr.1.ne'

/-- Theorem 1.3(2): for $n \ge 1$, $h_2(n, \cdot)$ is strictly absolutely monotone on $(0, 1)$,
i.e. $h_2^{(k)}(n, r) > 0$ for all $k \in \mathbb{N}_0$ and $r \in (0, 1)$. -/
theorem iteratedDeriv_funH2_pos {n : ℕ} (hn : 1 ≤ n) {k : ℕ} {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < iteratedDeriv k (funH2 n) r := by
  refine iteratedDeriv_pos_of_hasSum_even (f := funH2 n)
    (c := fun m ↦ seqATilde (m + n + 1)) (B := 1) ?_ ?_ ?_ k hr
  · intro m
    exact seqATilde_pos_of_two_le (by omega)
  · intro m
    rw [seqATilde_def]
    have hden : (3 : ℝ) ≤ 4 * (2 * ((m + n + 1 : ℕ) : ℝ) + 1) := by
      have : (0 : ℝ) ≤ ((m + n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hfrac : 3 / (4 * (2 * ((m + n + 1 : ℕ) : ℝ) + 1)) ≤ 1 :=
      div_le_one (by positivity) |>.mpr hden
    have ha := seqA_pos (m + n + 1)
    linarith
  · intro x hx hx0
    exact hasSum_funH2_of_ne_zero hx hx0

/-- Theorem 1.3(2): for $n \ge 1$, $h_2(n, \cdot)$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funH2 {n : ℕ} (hn : 1 ≤ n) : StrictMonoOn (funH2 n) (Ioo 0 1) := by
  intro r hr s hs hrs
  have hsr := hasSum_funH2 (n := n) hr
  have hss := hasSum_funH2 (n := n) hs
  rw [← hsr.tsum_eq, ← hss.tsum_eq]
  refine hsr.summable.tsum_lt_tsum (fun k ↦ ?_) (i := 1) ?_ hss.summable
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hrs.le (2 * k))
      (seqATilde_pos_of_two_le (by omega)).le
  · have hpow : r ^ 2 < s ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs)
    simp only [mul_one]
    exact mul_lt_mul_of_pos_left hpow (seqATilde_pos_of_two_le (by omega))

/-- Theorem 1.3(2): $\lim_{r \to 0^+} h_2(n, r) = \tilde{a}_{n+1}$. -/
theorem tendsto_funH2_nhdsGT_zero (n : ℕ) :
    Tendsto (funH2 n) (𝓝[>] 0) (𝓝 (seqATilde (n + 1))) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hup : Tendsto (fun r : ℝ ↦ r ^ 2 / (1 - r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ r ^ 2 / (1 - r ^ 2)) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2))) :=
      (tendsto_id.pow 2).div (tendsto_const_nhds.sub (tendsto_id.pow 2)) (by norm_num)
    norm_num at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hdiff : Tendsto (fun r : ℝ ↦ funH2 n r - seqATilde (n + 1)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hmem] with r hr
      have hsum := hasSum_funH2 (n := n) hr
      have h0le : seqATilde (n + 1) ≤ funH2 n r := by
        rw [← hsum.tsum_eq]
        have hterm := hsum.summable.le_tsum 0 (fun k _ ↦
          mul_nonneg (seqATilde_nonneg_of_one_le (by omega)) (pow_nonneg hr.1.le (2 * k)))
        simp only [zero_add, mul_zero, pow_zero, mul_one] at hterm
        linarith
      linarith
    · filter_upwards [hmem] with r hr
      have hsum := hasSum_funH2 (n := n) hr
      have hshift := (hasSum_nat_add_iff' 1).mpr hsum
      rw [Finset.sum_range_one] at hshift
      simp only [zero_add, mul_zero, pow_zero, mul_one] at hshift
      have hgeom : HasSum (fun k : ℕ ↦ r ^ 2 * (r ^ 2) ^ k) (r ^ 2 / (1 - r ^ 2)) := by
        have hg := (hasSum_geometric_of_lt_one (sq_nonneg r)
          (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)).mul_left (r ^ 2)
        rwa [div_eq_mul_inv]
      rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
      refine hshift.summable.tsum_le_tsum (fun k ↦ ?_) hgeom.summable
      have ha_le : seqATilde (k + 1 + n + 1) ≤ 1 := by
        rw [seqATilde_def]
        have hden : (3 : ℝ) ≤ 4 * (2 * ((k + 1 + n + 1 : ℕ) : ℝ) + 1) := by
          have : (0 : ℝ) ≤ ((k + 1 + n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have hfrac : 3 / (4 * (2 * ((k + 1 + n + 1 : ℕ) : ℝ) + 1)) ≤ 1 :=
          div_le_one (by positivity) |>.mpr hden
        have ha := seqA_pos (k + 1 + n + 1)
        linarith
      have hpow : r ^ (2 * (k + 1)) = r ^ 2 * (r ^ 2) ^ k := by
        rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, pow_mul]
      rw [hpow]
      exact (mul_le_mul_of_nonneg_right ha_le (by positivity)).trans_eq (by ring)
  simpa using hdiff.add_const (seqATilde (n + 1))

private lemma tendsto_neg_log_one_sub_nhdsLT_one_h2 :
    Tendsto (fun r : ℝ ↦ -Real.log (1 - r)) (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have h1mr : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with r hr
      exact sub_pos.mpr hr.2
  have hlog := Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp h1mr)
  refine hlog.congr' ?_
  filter_upwards [hmem] with r _
  exact Real.log_inv (1 - r)

/-- Theorem 1.3(2): $\lim_{r \to 1^-} h_2(n, r) = \infty$. -/
theorem tendsto_funH2_nhdsLT_one (n : ℕ) : Tendsto (funH2 n) (𝓝[<] 1) atTop := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hcoeff_pos : 0 < 3 / 8 - 1 / Real.pi := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hinv : 1 / Real.pi < 1 / 3 := one_div_lt_one_div_of_lt (by norm_num) hpi3
    linarith
  let C : ℝ := 2 / Real.pi * (Real.log 4 + 1) + ∑ k ∈ range (n + 1), |seqATilde k|
  have hlow : Tendsto (fun r : ℝ ↦ (3 / 8 - 1 / Real.pi) * (-Real.log (1 - r)) - C)
      (𝓝[<] 1) atTop :=
    tendsto_atTop_add_const_right _ (-C)
      (tendsto_neg_log_one_sub_nhdsLT_one_h2.const_mul_atTop hcoeff_pos)
  have hKasymp := (tendsto_order.mp tendsto_legendreK_sub_log_nhdsLT_one).2 1 zero_lt_one
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [hmem, hKasymp, tendsto_atTop.mp hlow 0] with r hr hK_lt hnonneg
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hs : 0 < √(1 - r ^ 2) := Real.sqrt_pos.mpr h1r2
  have hart_ge : 3 / 8 * (-Real.log (1 - r)) ≤ 3 * Real.artanh r / (4 * r) := by
    have hart1 : 1 / 2 * (-Real.log (1 - r)) ≤ Real.artanh r := by
      rw [Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩, ← Real.log_inv]
      gcongr
      rw [inv_eq_one_div, div_le_div_iff₀ h1r h1r]
      nlinarith [hr.1]
    have hart2 : Real.artanh r ≤ Real.artanh r / r := by
      rw [le_div_iff₀ hr.1]
      nlinarith [Real.artanh_pos hr, hr.2]
    have heq : 3 * Real.artanh r / (4 * r) = 3 / 4 * (Real.artanh r / r) := by ring
    linarith
  have hK_le : legendreK r ≤ Real.log 4 + 1 + 1 / 2 * (-Real.log (1 - r)) := by
    have hlog4 : Real.log (4 / √(1 - r ^ 2)) ≤ Real.log 4 + 1 / 2 * (-Real.log (1 - r)) := by
      rw [Real.log_div (by norm_num) hs.ne', Real.log_sqrt h1r2.le,
        show 1 - r ^ 2 = (1 - r) * (1 + r) by ring,
        Real.log_mul h1r.ne' (by linarith [hr.1])]
      have h1pr : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith [hr.1])
      linarith
    linarith
  have hsum_le : ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k) ≤
      ∑ k ∈ range (n + 1), |seqATilde k| := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hrk : r ^ (2 * k) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    calc
      seqATilde k * r ^ (2 * k) ≤ |seqATilde k| * 1 :=
        mul_le_mul (le_abs_self _) hrk (pow_nonneg hr.1.le (2 * k)) (abs_nonneg _)
      _ = |seqATilde k| := mul_one _
  have hnum_ge : (3 / 8 - 1 / Real.pi) * (-Real.log (1 - r)) - C ≤
      3 * Real.artanh r / (4 * r) - 2 / Real.pi * legendreK r -
        ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k) := by
    have hpi_pos : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
    have h2K : 2 / Real.pi * legendreK r ≤
        2 / Real.pi * (Real.log 4 + 1 + 1 / 2 * (-Real.log (1 - r))) :=
      mul_le_mul_of_nonneg_left hK_le hpi_pos.le
    have h2K' : 2 / Real.pi * (Real.log 4 + 1 + 1 / 2 * (-Real.log (1 - r))) =
        2 / Real.pi * (Real.log 4 + 1) + 1 / Real.pi * (-Real.log (1 - r)) := by ring
    dsimp only [C]
    linarith
  rw [funH2_def, le_div_iff₀ (pow_pos hr.1 (2 * (n + 1)))]
  have hrpow_le : r ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  calc
    ((3 / 8 - 1 / Real.pi) * (-Real.log (1 - r)) - C) * r ^ (2 * (n + 1))
      ≤ ((3 / 8 - 1 / Real.pi) * (-Real.log (1 - r)) - C) * 1 :=
        mul_le_mul_of_nonneg_left hrpow_le hnonneg
    _ = (3 / 8 - 1 / Real.pi) * (-Real.log (1 - r)) - C := mul_one _
    _ ≤ 3 * Real.artanh r / (4 * r) - 2 / Real.pi * legendreK r -
          ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k) := hnum_ge

/-- Theorem 1.3(2): for $n \ge 1$, $h_2(n, \cdot)$ maps $(0, 1)$ onto
$(\tilde{a}_{n+1}, \infty)$. -/
theorem image_funH2_Ioo {n : ℕ} (hn : 1 ≤ n) :
    funH2 n '' Ioo 0 1 = Set.Ioi (seqATilde (n + 1)) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto_atTop zero_lt_one (strictMonoOn_funH2 hn) ?_
    (tendsto_funH2_nhdsGT_zero n) (tendsto_funH2_nhdsLT_one n)
  intro r hr
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hnum : ContinuousAt (fun t : ℝ ↦
      3 * Real.artanh t / (4 * t) - 2 / Real.pi * legendreK t -
        ∑ k ∈ range (n + 1), seqATilde k * t ^ (2 * k)) r := by
    refine (((continuousAt_const.mul (Real.continuousAt_artanh hr')).div
      (continuousAt_const.mul continuousAt_id) (mul_ne_zero (by norm_num) hr.1.ne')).sub
      (continuousAt_const.mul ((hasDerivAt_legendreK hr1).continuousAt))).sub ?_
    have hsum_cont : Continuous (fun t : ℝ ↦ ∑ k ∈ range (n + 1), seqATilde k * t ^ (2 * k)) := by
      fun_prop
    exact hsum_cont.continuousAt
  exact (hnum.div (continuousAt_id.pow (2 * (n + 1)))
    (pow_ne_zero _ hr.1.ne')).continuousWithinAt

/-! ### Theorem 1.3(3): Monotonicity and Range of $h_3$ -/

/-- Theorem 1.3(3): for $n \ge 1$, $h_3(n, r) = r h_2(n, r) / \mathrm{arth}\,r$ is strictly
increasing on $(0, 1)$. -/
theorem strictMonoOn_funH3 {n : ℕ} (hn : 1 ≤ n) : StrictMonoOn (funH3 n) (Ioo 0 1) := by
  have hmono_x : StrictMonoOn
      (fun x ↦ (∑' k : ℕ, seqATilde (k + n + 1) * x ^ k) /
        (∑' k : ℕ, (1 / (2 * (k : ℝ) + 1)) * x ^ k)) (Ioo 0 1) := by
    refine PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono ?_ ?_
      (fun k ↦ by positivity) ?_
    · intro x hx
      refine Summable.of_norm_bounded (hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable
        fun k ↦ ?_
      have hpos : 0 < seqATilde (k + n + 1) := seqATilde_pos_of_two_le (by omega)
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hpos]
      have ha_le : seqATilde (k + n + 1) ≤ 1 := by
        rw [seqATilde_def]
        have hden : (3 : ℝ) ≤ 4 * (2 * ((k + n + 1 : ℕ) : ℝ) + 1) := by
          have : (0 : ℝ) ≤ ((k + n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have hfrac : 3 / (4 * (2 * ((k + n + 1 : ℕ) : ℝ) + 1)) ≤ 1 :=
          div_le_one (by positivity) |>.mpr hden
        have ha := seqA_pos (k + n + 1)
        linarith
      exact (mul_le_mul_of_nonneg_right ha_le (pow_nonneg (abs_nonneg x) k)).trans_eq (one_mul _)
    · intro x hx
      refine (hasSum_funF1 hx).summable.congr fun k ↦ ?_
      ring
    · refine strictMono_nat_of_lt_succ fun k ↦ ?_
      have hrat : ∀ m : ℕ,
          seqATilde (m + n + 1) / (1 / (2 * (m : ℝ) + 1)) =
          (1 - 2 * ((n : ℝ) + 1) / (2 * ((m + n : ℕ) : ℝ) + 3)) * (3 / 4 - seqC (m + n)) := by
        intro m
        rw [seqATilde_def, seqC_def]
        have h2mn3 : 2 * ((m + n : ℕ) : ℝ) + 3 ≠ 0 := by positivity
        push_cast
        field_simp [h2mn3]; ring
      rw [hrat k, hrat (k + 1)]
      have h1_pos : 0 < 1 - 2 * ((n : ℝ) + 1) / (2 * ((k + n : ℕ) : ℝ) + 3) := by
        rw [sub_pos, div_lt_one (by positivity)]
        push_cast; linarith
      have h2_pos : 0 < 3 / 4 - seqC (k + n) := by
        rw [sub_pos, ← seqC_zero]
        exact strictAnti_seqC (by omega)
      have h1_lt : 1 - 2 * ((n : ℝ) + 1) / (2 * ((k + n : ℕ) : ℝ) + 3) <
          1 - 2 * ((n : ℝ) + 1) / (2 * ((k + 1 + n : ℕ) : ℝ) + 3) := by
        rw [sub_lt_sub_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      have h2_lt : 3 / 4 - seqC (k + n) < 3 / 4 - seqC (k + 1 + n) := by
        rw [sub_lt_sub_iff_left]
        exact strictAnti_seqC (by omega)
      exact mul_lt_mul'' h1_lt h2_lt h1_pos.le h2_pos.le
  intro r hr s hs hrs
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  have hlt := hmono_x hr2 hs2 (sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs))
  dsimp only at hlt
  have heq_quot : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∑' k : ℕ, seqATilde (k + n + 1) * (t ^ 2) ^ k) /
        (∑' k : ℕ, (1 / (2 * (k : ℝ) + 1)) * (t ^ 2) ^ k) = funH3 n t := by
    intro t ht
    have hnum := (hasSum_funH2 (n := n) ht).tsum_eq
    have hden_raw := (hasSum_artanh_div ⟨by linarith [ht.1], ht.2⟩ ht.1.ne').tsum_eq
    have hden : ∑' k : ℕ, (1 / (2 * (k : ℝ) + 1)) * t ^ (2 * k) = Real.artanh t / t := by
      rw [← hden_raw]
      exact tsum_congr fun k ↦ by ring
    simp only [pow_mul] at hnum hden
    rw [hnum, hden, funH3_def]
    field_simp [ht.1.ne', (Real.artanh_pos ht).ne']
  rw [heq_quot r hr, heq_quot s hs] at hlt
  exact hlt

/-- Theorem 1.3(3): $\lim_{r \to 0^+} h_3(n, r) = \tilde{a}_{n+1}$. -/
theorem tendsto_funH3_nhdsGT_zero (n : ℕ) :
    Tendsto (funH3 n) (𝓝[>] 0) (𝓝 (seqATilde (n + 1))) := by
  have hsub0 : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hu ↦ ne_of_gt hu
  have h1 : Tendsto (fun r ↦ r / Real.artanh r) (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.tendsto_artanh_div_nhdsNE_zero.mono_left
      (nhdsWithin_mono 0 hsub0)).inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h
  have hprod := (tendsto_funH2_nhdsGT_zero n).mul h1
  rw [mul_one] at hprod
  refine hprod.congr fun r ↦ ?_
  rw [funH3_def]; ring

/-- Theorem 1.3(3): $\lim_{r \to 1^-} h_3(n, r) = 3/4 - 2/\pi$. -/
theorem tendsto_funH3_nhdsLT_one (n : ℕ) :
    Tendsto (funH3 n) (𝓝[<] 1) (𝓝 (3 / 4 - 2 / Real.pi)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hart : Tendsto Real.artanh (𝓝[<] 1) atTop := by
    have hnum : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝[<] 1) (𝓝 2) := by
      have ht : Tendsto (fun r : ℝ ↦ 1 + r) (𝓝 1) (𝓝 (1 + 1)) :=
        tendsto_const_nhds.add tendsto_id
      norm_num at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hden_lim : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have ht : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub tendsto_id
        norm_num at ht
        exact ht.mono_left nhdsWithin_le_nhds
      · filter_upwards [hmem] with r hr
        exact sub_pos.mpr hr.2
    have hinf : Tendsto (fun r : ℝ ↦ (1 + r) / (1 - r)) (𝓝[<] 1) atTop := by
      simpa only [div_eq_mul_inv, Function.comp_apply] using
        hnum.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) (tendsto_inv_nhdsGT_zero.comp hden_lim)
    refine ((Real.tendsto_log_atTop.comp hinf).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2)).congr' ?_
    filter_upwards [hmem] with r hr
    exact (Real.artanh_eq_half_log ⟨by linarith [hr.1], hr.2.le⟩).symm
  have hdiv0 : Tendsto (fun r : ℝ ↦ r / Real.artanh r) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' ?_ (hart.const_div_atTop 1)
    filter_upwards [hmem] with r hr
    rw [norm_norm, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.1.le (Real.artanh_pos hr).le)]
    exact div_le_div_of_nonneg_right hr.2.le (Real.artanh_pos hr).le
  have hpoly : Tendsto (fun r : ℝ ↦ ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k))
      (𝓝[<] 1) (𝓝 (∑ k ∈ range (n + 1), seqATilde k * (1 : ℝ) ^ (2 * k))) := by
    have hc : Continuous (fun r : ℝ ↦ ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k)) := by
      fun_prop
    exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hpow : Tendsto (fun r : ℝ ↦ r ^ (2 * (n + 1))) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ (2 * (n + 1)))) :=
    ((continuous_id.pow (2 * (n + 1))).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow] at hpow
  have hnum_lim : Tendsto (fun r : ℝ ↦
      3 / 4 - 2 / Real.pi * funH1 r -
        (r / Real.artanh r) * ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k))
      (𝓝[<] 1) (𝓝 (3 / 4 - 2 / Real.pi)) := by
    have ht := ((tendsto_const_nhds (x := (3 / 4 : ℝ))).sub
      (tendsto_funH1_nhdsLT_one.const_mul (2 / Real.pi))).sub (hdiv0.mul hpoly)
    convert ht using 2
    ring
  have hquot := hnum_lim.div hpow one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [hmem] with r hr
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  dsimp only [Pi.div_apply]
  rw [funH3_def, funH2_def, funH1_def]
  field_simp [hr.1.ne', hart_ne]

/-- Theorem 1.3(3): for $n \ge 1$, $h_3(n, \cdot)$ maps $(0, 1)$ onto
$(\tilde{a}_{n+1}, 3/4 - 2/\pi)$. -/
theorem image_funH3_Ioo {n : ℕ} (hn : 1 ≤ n) :
    funH3 n '' Ioo 0 1 = Ioo (seqATilde (n + 1)) (3 / 4 - 2 / Real.pi) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one (strictMonoOn_funH3 hn) ?_
    (tendsto_funH3_nhdsGT_zero n) (tendsto_funH3_nhdsLT_one n)
  intro r hr
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hnum : ContinuousAt (fun t : ℝ ↦
      3 * Real.artanh t / (4 * t) - 2 / Real.pi * legendreK t -
        ∑ k ∈ range (n + 1), seqATilde k * t ^ (2 * k)) r := by
    refine (((continuousAt_const.mul (Real.continuousAt_artanh hr')).div
      (continuousAt_const.mul continuousAt_id) (mul_ne_zero (by norm_num) hr.1.ne')).sub
      (continuousAt_const.mul ((hasDerivAt_legendreK hr1).continuousAt))).sub ?_
    have hc : Continuous (fun t : ℝ ↦ ∑ k ∈ range (n + 1), seqATilde k * t ^ (2 * k)) := by
      fun_prop
    exact hc.continuousAt
  have hh2 : ContinuousAt (funH2 n) r :=
    hnum.div (continuousAt_id.pow (2 * (n + 1))) (pow_ne_zero _ hr.1.ne')
  exact ((continuousAt_id.mul hh2).div (Real.continuousAt_artanh hr')
    (Real.artanh_pos hr).ne').continuousWithinAt

/-! ### Theorem 1.3(4): Monotonicity and Range of $h_4$ -/

/-- Power series expansion of the numerator of $h_4(r)$ (`\eqref{h4}`):
$$\frac{\pi}{2}\left(1 - \frac{1}{12}r^2 - \frac{91}{2880}r^4\right)\frac{\mathrm{arth}\,r}{r}
- \mathscr{K}(r) = \frac{\pi}{5760}r^6\sum_{n=0}^{\infty}\frac{d_n}{2n+1}r^{2n}.$$ -/
theorem hasSum_funH4_num {r : ℝ} (hr : r ∈ Ioo (-1 : ℝ) 1) (hr0 : r ≠ 0) :
    HasSum (fun n : ℕ ↦ (Real.pi / 5760) * (seqD n / (2 * (n : ℝ) + 1)) * r ^ (2 * n))
      ((Real.pi / 2 * polyP3 r * (Real.artanh r / r) - legendreK r) / r ^ 6) := by
  have hr2 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hart := hasSum_artanh_div hr hr0
  have hK := (hasSum_two_div_pi_mul_legendreK hr2).mul_left (Real.pi / 2)
  have hK_val : Real.pi / 2 * (2 / Real.pi * legendreK r) = legendreK r := by
    field_simp [Real.pi_ne_zero]
  rw [hK_val] at hK
  have hA3 := (hasSum_nat_add_iff' 3).mpr hart
  have hA2 := (hasSum_nat_add_iff' 2).mpr hart
  have hA1 := (hasSum_nat_add_iff' 1).mpr hart
  have hK3 := (hasSum_nat_add_iff' 3).mpr hK
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, seqA_zero, seqA_one, seqA_two] at hA3 hA2 hA1 hK3
  have hsA3 : 0 + r ^ (2 * 0) / (2 * (0 : ℝ) + 1) + r ^ (2 * 1) / (2 * (1 : ℝ) + 1) +
      r ^ (2 * 2) / (2 * (2 : ℝ) + 1) = 1 + r ^ 2 / 3 + r ^ 4 / 5 := by ring
  have hsA2 : 0 + r ^ (2 * 0) / (2 * (0 : ℝ) + 1) + r ^ (2 * 1) / (2 * (1 : ℝ) + 1) =
      1 + r ^ 2 / 3 := by ring
  have hsA1 : 0 + r ^ (2 * 0) / (2 * (0 : ℝ) + 1) = 1 := by ring
  have hsK3 : 0 + Real.pi / 2 * (1 * r ^ (2 * 0)) + Real.pi / 2 * (1 / 4 * r ^ (2 * 1)) +
      Real.pi / 2 * (9 / 64 * r ^ (2 * 2)) =
      Real.pi / 2 * (1 + r ^ 2 / 4 + 9 / 64 * r ^ 4) := by ring
  rw [hsA3] at hA3
  rw [hsA2] at hA2
  rw [hsA1] at hA1
  rw [hsK3] at hK3
  have hcomb := (((hA3.sub (hA2.mul_left (r ^ 2 / 12))).sub
    (hA1.mul_left (91 / 2880 * r ^ 4))).mul_left (Real.pi / 2)).sub hK3
  have hrhs_eq :
      Real.pi / 2 * ((Real.artanh r / r - (1 + r ^ 2 / 3 + r ^ 4 / 5)) -
        r ^ 2 / 12 * (Real.artanh r / r - (1 + r ^ 2 / 3)) -
        91 / 2880 * r ^ 4 * (Real.artanh r / r - 1)) -
      (legendreK r - Real.pi / 2 * (1 + r ^ 2 / 4 + 9 / 64 * r ^ 4)) =
      Real.pi / 2 * polyP3 r * (Real.artanh r / r) - legendreK r := by
    rw [polyP3_def]; ring
  rw [hrhs_eq] at hcomb
  have hdiv := hcomb.div_const (r ^ 6)
  refine hdiv.congr_fun fun n : ℕ ↦ ?_
  have hr6_ne : r ^ 6 ≠ 0 := pow_ne_zero 6 hr0
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h2n3 : 2 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h2n5 : 2 * (n : ℝ) + 5 ≠ 0 := by positivity
  have h2n7 : 2 * (n : ℝ) + 7 ≠ 0 := by positivity
  rw [show 2 * (n + 3) = 6 + 2 * n by omega,
    show 2 * (n + 2) = 4 + 2 * n by omega,
    show 2 * (n + 1) = 2 + 2 * n by omega,
    pow_add, pow_add, pow_add, seqD_def]
  push_cast
  field_simp [hr6_ne, h2n1, h2n3, h2n5, h2n7]; ring

/-- Theorem 1.3(4): $h_4$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_funH4 : StrictMonoOn funH4 (Ioo 0 1) := by
  have hmono_x : StrictMonoOn
      (fun x ↦ (∑' n : ℕ, (Real.pi / 5760) * (seqD n / (2 * (n : ℝ) + 1)) * x ^ n) /
        (∑' n : ℕ, (1 / (2 * (n : ℝ) + 1)) * x ^ n)) (Ioo 0 1) := by
    refine PaperLib.Real.strictMonoOn_tsum_pow_div_of_strictMono ?_ ?_
      (fun n ↦ by positivity) ?_
    · intro x hx
      have hdom : Summable (fun n : ℕ ↦ (Real.pi / 5760 * 2549) * |x| ^ n) :=
        (hasSum_geometric_of_lt_one (abs_nonneg x) hx).summable.mul_left _
      refine Summable.of_norm_bounded hdom fun n ↦ ?_
      have hd_pos : 0 < seqD n := by
        have hle := strictMono_seqD.monotone (Nat.zero_le n)
        rw [seqD_zero] at hle
        linarith
      have hd_le : seqD n ≤ 2549 := by
        have hlt := (tendsto_order.mp tendsto_seqD_atTop).2 2549
          (by have := div_pos (by norm_num : (0 : ℝ) < 5760) Real.pi_pos; linarith)
        rw [Filter.eventually_atTop] at hlt
        rcases hlt with ⟨N, hN⟩
        exact (strictMono_seqD.monotone (Nat.le_max_left n N)).trans (hN _ (le_max_right n N)).le
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      rw [Real.norm_eq_abs, abs_mul, abs_pow,
        abs_of_pos (mul_pos (by positivity) (div_pos hd_pos (by positivity)))]
      have hcoeff_le : Real.pi / 5760 * (seqD n / (2 * (n : ℝ) + 1)) ≤ Real.pi / 5760 * 2549 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (div_le_self hd_pos.le (by linarith)).trans hd_le
      exact mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg (abs_nonneg x) n)
    · intro x hx
      refine (hasSum_funF1 hx).summable.congr fun n ↦ ?_
      ring
    · refine strictMono_nat_of_lt_succ fun n ↦ ?_
      have hrat : ∀ m : ℕ,
          ((Real.pi / 5760) * (seqD m / (2 * (m : ℝ) + 1))) / (1 / (2 * (m : ℝ) + 1)) =
          (Real.pi / 5760) * seqD m := by
        intro m
        have h2m1 : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
        field_simp [h2m1]
      rw [hrat n, hrat (n + 1)]
      exact mul_lt_mul_of_pos_left (strictMono_seqD (Nat.lt_succ_self n)) (by positivity)
  intro r hr s hs hrs
  have hr2 : r ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2]⟩
  have hs2 : s ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs.1, by nlinarith [hs.1, hs.2]⟩
  have hlt := hmono_x hr2 hs2 (sq_lt_sq.mpr (by rw [abs_of_pos hr.1, abs_of_pos hs.1]; exact hrs))
  dsimp only at hlt
  have heq_quot : ∀ t ∈ Ioo (0 : ℝ) 1,
      (∑' n : ℕ, (Real.pi / 5760) * (seqD n / (2 * (n : ℝ) + 1)) * (t ^ 2) ^ n) /
        (∑' n : ℕ, (1 / (2 * (n : ℝ) + 1)) * (t ^ 2) ^ n) = funH4 t := by
    intro t ht
    have hnum := (hasSum_funH4_num ⟨by linarith [ht.1], ht.2⟩ ht.1.ne').tsum_eq
    have hden_raw := (hasSum_artanh_div ⟨by linarith [ht.1], ht.2⟩ ht.1.ne').tsum_eq
    have hden : ∑' n : ℕ, (1 / (2 * (n : ℝ) + 1)) * t ^ (2 * n) = Real.artanh t / t := by
      rw [← hden_raw]
      exact tsum_congr fun n ↦ by ring
    simp only [pow_mul] at hnum hden
    rw [hnum, hden, funH4_def, polyP3_def]
    field_simp [ht.1.ne', (Real.artanh_pos ht).ne']
  rw [heq_quot r hr, heq_quot s hs] at hlt
  exact hlt

private lemma tendsto_funH4_num_sub_nhdsGT_zero :
    Tendsto (fun r : ℝ ↦
      (Real.pi / 2 * polyP3 r * (Real.artanh r / r) - legendreK r) / r ^ 6 -
        871 * Real.pi / 96768) (𝓝[>] 0) (𝓝 0) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hup : Tendsto (fun r : ℝ ↦ (Real.pi / 5760 * 2549) * (r ^ 2 / (1 - r ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ ↦ r ^ 2 / (1 - r ^ 2)) (𝓝 0)
        (𝓝 ((0 : ℝ) ^ 2 / (1 - (0 : ℝ) ^ 2))) :=
      (tendsto_id.pow 2).div (tendsto_const_nhds.sub (tendsto_id.pow 2)) (by norm_num)
    norm_num at ht
    simpa using (ht.mono_left nhdsWithin_le_nhds).const_mul (Real.pi / 5760 * 2549)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hmem] with r hr
    have hsum := hasSum_funH4_num ⟨by linarith [hr.1], hr.2⟩ hr.1.ne'
    have h0le : 871 * Real.pi / 96768 ≤
        (Real.pi / 2 * polyP3 r * (Real.artanh r / r) - legendreK r) / r ^ 6 := by
      rw [← hsum.tsum_eq]
      have hterm := hsum.summable.le_tsum 0 fun n _ ↦ by
        have hd_pos : 0 < seqD n := by
          have hle := strictMono_seqD.monotone (Nat.zero_le n)
          rw [seqD_zero] at hle
          linarith
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg hd_pos.le (by positivity)))
          (pow_nonneg hr.1.le (2 * n))
      simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, pow_zero, mul_one,
        seqD_zero] at hterm
      linarith
    linarith
  · filter_upwards [hmem] with r hr
    have hsum := hasSum_funH4_num ⟨by linarith [hr.1], hr.2⟩ hr.1.ne'
    have hshift := (hasSum_nat_add_iff' 1).mpr hsum
    rw [Finset.sum_range_one] at hshift
    simp only [CharP.cast_eq_zero, mul_zero, zero_add, div_one, pow_zero, mul_one,
      seqD_zero] at hshift
    have hval0 : Real.pi / 5760 * (4355 / 84) = 871 * Real.pi / 96768 := by ring
    rw [hval0] at hshift
    have hgeom : HasSum (fun n : ℕ ↦ (Real.pi / 5760 * 2549) * (r ^ 2 * (r ^ 2) ^ n))
        ((Real.pi / 5760 * 2549) * (r ^ 2 / (1 - r ^ 2))) := by
      have hg := (hasSum_geometric_of_lt_one (sq_nonneg r)
        (by nlinarith [hr.1, hr.2] : r ^ 2 < 1)).mul_left (r ^ 2)
      rw [← div_eq_mul_inv] at hg
      exact hg.mul_left _
    rw [← hshift.tsum_eq, ← hgeom.tsum_eq]
    refine hshift.summable.tsum_le_tsum (fun n ↦ ?_) hgeom.summable
    have hd_pos : 0 < seqD (n + 1) := by
      have hle := strictMono_seqD.monotone (Nat.zero_le (n + 1))
      rw [seqD_zero] at hle
      linarith
    have hd_le : seqD (n + 1) ≤ 2549 := by
      have hlt := (tendsto_order.mp tendsto_seqD_atTop).2 2549
        (by have := div_pos (by norm_num : (0 : ℝ) < 5760) Real.pi_pos; linarith)
      rw [Filter.eventually_atTop] at hlt
      rcases hlt with ⟨N, hN⟩
      exact (strictMono_seqD.monotone (Nat.le_max_left (n + 1) N)).trans
        (hN _ (le_max_right (n + 1) N)).le
    have hn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcoeff_le :
        Real.pi / 5760 * (seqD (n + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 1)) ≤
          Real.pi / 5760 * 2549 := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (div_le_self hd_pos.le (by linarith)).trans hd_le
    have hpow : r ^ (2 * (n + 1)) = r ^ 2 * (r ^ 2) ^ n := by
      rw [show 2 * (n + 1) = 2 + 2 * n by omega, pow_add, pow_mul]
    rw [hpow]
    exact mul_le_mul_of_nonneg_right hcoeff_le (by positivity)

/-- Theorem 1.3(4): $\lim_{r \to 0^+} h_4(r) = 871\pi / 96768$. -/
theorem tendsto_funH4_nhdsGT_zero : Tendsto funH4 (𝓝[>] 0) (𝓝 (871 * Real.pi / 96768)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hadd : Continuous (fun y : ℝ ↦ y + 871 * Real.pi / 96768) := by fun_prop
  have hnum_lim' : Tendsto (fun r : ℝ ↦
      (Real.pi / 2 * polyP3 r * (Real.artanh r / r) - legendreK r) / r ^ 6)
      (𝓝[>] 0) (𝓝 (871 * Real.pi / 96768)) := by
    have h := (hadd.tendsto 0).comp tendsto_funH4_num_sub_nhdsGT_zero
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using h
  have hsub0 : Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hu ↦ ne_of_gt hu
  have hart_div : Tendsto (fun r : ℝ ↦ Real.artanh r / r) (𝓝[>] 0) (𝓝 1) :=
    Real.tendsto_artanh_div_nhdsNE_zero.mono_left (nhdsWithin_mono 0 hsub0)
  have hdiv := hnum_lim'.div hart_div one_ne_zero
  have hval : (871 * Real.pi / 96768) / 1 = 871 * Real.pi / 96768 := div_one _
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hmem] with r hr
  dsimp only [Pi.div_apply]
  rw [funH4_def, polyP3_def]
  field_simp [hr.1.ne', (Real.artanh_pos hr).ne']

private lemma continuous_polyP3 : Continuous polyP3 := by
  have heq : polyP3 = fun t : ℝ ↦ 1 - t ^ 2 / 12 - 91 / 2880 * t ^ 4 := by
    ext t; exact polyP3_def t
  rw [heq]
  fun_prop

/-- Theorem 1.3(4): $\lim_{r \to 1^-} h_4(r) = 2549\pi / 5760 - 1$. -/
theorem tendsto_funH4_nhdsLT_one : Tendsto funH4 (𝓝[<] 1) (𝓝 (2549 * Real.pi / 5760 - 1)) := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hp3 : Tendsto polyP3 (𝓝[<] 1) (𝓝 (2549 / 2880)) := by
    have h := (continuous_polyP3.tendsto 1).mono_left (@nhdsWithin_le_nhds ℝ _ 1 (Set.Iio 1))
    convert h using 2
    rw [polyP3_def]; norm_num
  have hpow : Tendsto (fun r : ℝ ↦ r ^ 6) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ 6)) :=
    ((continuous_id.pow 6).tendsto 1).mono_left nhdsWithin_le_nhds
  rw [one_pow] at hpow
  have hnum := (hp3.const_mul (Real.pi / 2)).sub tendsto_funH1_nhdsLT_one
  have hdiv := hnum.div hpow one_ne_zero
  have hval : (Real.pi / 2 * (2549 / 2880) - 1) / 1 = 2549 * Real.pi / 5760 - 1 := by ring
  rw [hval] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [hmem] with _ _
  dsimp only [Pi.div_apply]
  rw [funH4_def, funH1_def, polyP3_def]

/-- Theorem 1.3(4): $h_4$ maps $(0, 1)$ onto $(871\pi/96768, 2549\pi/5760 - 1)$. -/
theorem image_funH4_Ioo :
    funH4 '' Ioo 0 1 = Ioo (871 * Real.pi / 96768) (2549 * Real.pi / 5760 - 1) := by
  refine image_Ioo_of_strictMonoOn_of_tendsto zero_lt_one strictMonoOn_funH4 ?_
    tendsto_funH4_nhdsGT_zero tendsto_funH4_nhdsLT_one
  intro r hr
  have hr1 : r ^ 2 < 1 := by nlinarith [hr.1, hr.2]
  have hr' : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hh1 : ContinuousAt funH1 r :=
    (continuousAt_id.mul ((hasDerivAt_legendreK hr1).continuousAt)).div
      (Real.continuousAt_artanh hr') (Real.artanh_pos hr).ne'
  have heq : funH4 = fun t ↦ (Real.pi / 2 * polyP3 t - funH1 t) / t ^ 6 := by
    ext t; rw [funH4_def, funH1_def, polyP3_def]
  rw [heq]
  exact (((continuousAt_const.mul continuous_polyP3.continuousAt).sub hh1).div
    (continuousAt_id.pow 6) (pow_ne_zero 6 hr.1.ne')).continuousWithinAt

/-! ### Theorem 1.3(5): Sharp Bounds for $\frac{2}{\pi}\mathscr{K}(r)$ -/

private lemma funH4_mul_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funH4 r * ((2 / Real.pi) * (Real.artanh r / r) * r ^ 6) =
      polyP3 r * (Real.artanh r / r) - 2 / Real.pi * legendreK r := by
  rw [funH4_def, polyP3_def]
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  have hr6_ne : r ^ 6 ≠ 0 := pow_ne_zero 6 hr.1.ne'
  field_simp [hr.1.ne', hart_ne, hr6_ne, Real.pi_ne_zero]

private lemma funH3_one_mul_eq {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    funH3 1 r * ((Real.artanh r / r) * r ^ 4) =
      1 / 4 + 3 * Real.artanh r / (4 * r) - 2 / Real.pi * legendreK r := by
  rw [funH3_def, funH2_def, show 2 * (1 + 1) = 4 by norm_num, Finset.sum_range_succ,
    Finset.sum_range_one, seqATilde_zero, seqATilde_one]
  have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
  have hr4_ne : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.1.ne'
  field_simp [hr.1.ne', hart_ne, hr4_ne]; ring

/-- Theorem 1.3(5), equation `\eqref{K-arth1}`: for every $n \ge 1$ and $r \in (0, 1)$,
$$\frac{1}{4} + \frac{3\mathrm{arth}\,r}{4r} - \sum_{k=2}^{n+1} \tilde{a}_k r^{2k} -
P_1(n, r) r^{2n+2} < \frac{2}{\pi}\mathscr{K}(r) <
\frac{1}{4} + \frac{3\mathrm{arth}\,r}{4r} - \sum_{k=2}^{n+1} \tilde{a}_k r^{2k} -
P_2(n, r) r^{2n+2}.$$ -/
theorem two_div_pi_mul_legendreK_bounds_series {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    1 / 4 + 3 * Real.artanh r / (4 * r) -
      ∑ k ∈ Finset.Ico 2 (n + 2), seqATilde k * r ^ (2 * k) - polyP1 n r * r ^ (2 * n + 2) <
        2 / Real.pi * legendreK r ∧
    2 / Real.pi * legendreK r <
      1 / 4 + 3 * Real.artanh r / (4 * r) -
        ∑ k ∈ Finset.Ico 2 (n + 2), seqATilde k * r ^ (2 * k) - polyP2 n r * r ^ (2 * n + 2) := by
  have hmem : funH3 n r ∈ Ioo (seqATilde (n + 1)) (3 / 4 - 2 / Real.pi) := by
    rw [← image_funH3_Ioo hn]
    exact ⟨r, hr, rfl⟩
  have hpos_fac : 0 < (Real.artanh r / r) * r ^ (2 * (n + 1)) :=
    mul_pos (div_pos (Real.artanh_pos hr) hr.1) (pow_pos hr.1 _)
  have hlow_mul := mul_lt_mul_of_pos_right hmem.1 hpos_fac
  have hup_mul := mul_lt_mul_of_pos_right hmem.2 hpos_fac
  have hprod_eq : funH3 n r * ((Real.artanh r / r) * r ^ (2 * (n + 1))) =
      3 * Real.artanh r / (4 * r) - 2 / Real.pi * legendreK r -
        ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k) := by
    rw [funH3_def, funH2_def]
    have hart_ne : Real.artanh r ≠ 0 := (Real.artanh_pos hr).ne'
    have hrpow_ne : r ^ (2 * (n + 1)) ≠ 0 := pow_ne_zero _ hr.1.ne'
    field_simp [hr.1.ne', hart_ne, hrpow_ne]
  rw [hprod_eq] at hlow_mul hup_mul
  have hsplit1 : ∑ k ∈ range (n + 1), seqATilde k * r ^ (2 * k) =
      -1 / 4 + ∑ k ∈ Finset.Ico 2 (n + 1), seqATilde k * r ^ (2 * k) := by
    have h01 : range (n + 1) = insert 0 (insert 1 (Finset.Ico 2 (n + 1))) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [h01, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      seqATilde_zero, seqATilde_one]
    simp
  have hsplit2 : ∑ k ∈ Finset.Ico 2 (n + 2), seqATilde k * r ^ (2 * k) =
      ∑ k ∈ Finset.Ico 2 (n + 1), seqATilde k * r ^ (2 * k) +
        seqATilde (n + 1) * r ^ (2 * n + 2) := by
    have hico : Finset.Ico 2 (n + 2) = insert (n + 1) (Finset.Ico 2 (n + 1)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hico, Finset.sum_insert (by simp), show 2 * (n + 1) = 2 * n + 2 by omega]
    ring
  rw [hsplit1, show 2 * (n + 1) = 2 * n + 2 by omega] at hlow_mul hup_mul
  rw [hsplit2, polyP1_def, polyP2_def]
  have hpi_eq : 3 / 4 - 2 / Real.pi = (3 * Real.pi - 8) / (4 * Real.pi) := by
    field_simp [Real.pi_ne_zero]; ring
  have hup_exp :
      (3 / 4 - 2 / Real.pi) * (Real.artanh r / r * r ^ (2 * n + 2)) =
      ((3 * Real.pi - 8) / (4 * Real.pi) * (Real.artanh r / r) - seqATilde (n + 1)) *
        r ^ (2 * n + 2) + seqATilde (n + 1) * r ^ (2 * n + 2) := by
    rw [hpi_eq]; ring
  have hlow_exp :
      seqATilde (n + 1) * (Real.artanh r / r * r ^ (2 * n + 2)) =
      seqATilde (n + 1) * (Real.artanh r / r - 1) * r ^ (2 * n + 2) +
        seqATilde (n + 1) * r ^ (2 * n + 2) := by ring
  constructor
  · linarith
  · linarith

/-- Theorem 1.3(5), equation `\eqref{K-arth2}`: for all $r \in (0, 1)$,
$$(P_3(r) - \alpha r^6)\frac{\mathrm{arth}\,r}{r} < \frac{2}{\pi}\mathscr{K}(r) <
(P_3(r) - \beta r^6)\frac{\mathrm{arth}\,r}{r}.$$ -/
theorem two_div_pi_mul_legendreK_bounds_polyP3 {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (polyP3 r - constAlpha * r ^ 6) * (Real.artanh r / r) < 2 / Real.pi * legendreK r ∧
    2 / Real.pi * legendreK r < (polyP3 r - constBeta * r ^ 6) * (Real.artanh r / r) := by
  have hmem : funH4 r ∈ Ioo (871 * Real.pi / 96768) (2549 * Real.pi / 5760 - 1) := by
    rw [← image_funH4_Ioo]
    exact ⟨r, hr, rfl⟩
  have hpos_fac : 0 < (2 / Real.pi) * (Real.artanh r / r) * r ^ 6 :=
    mul_pos (mul_pos (div_pos two_pos Real.pi_pos) (div_pos (Real.artanh_pos hr) hr.1))
      (pow_pos hr.1 6)
  have hlow_mul := mul_lt_mul_of_pos_right hmem.1 hpos_fac
  have hup_mul := mul_lt_mul_of_pos_right hmem.2 hpos_fac
  have hleft : (871 * Real.pi / 96768) * ((2 / Real.pi) * (Real.artanh r / r) * r ^ 6) =
      (constBeta * r ^ 6) * (Real.artanh r / r) := by
    rw [constBeta_def]
    field_simp [Real.pi_ne_zero]; ring
  have hright : (2549 * Real.pi / 5760 - 1) * ((2 / Real.pi) * (Real.artanh r / r) * r ^ 6) =
      (constAlpha * r ^ 6) * (Real.artanh r / r) := by
    rw [constAlpha_def]
    field_simp [Real.pi_ne_zero]; ring
  rw [funH4_mul_eq hr, hleft] at hlow_mul
  rw [funH4_mul_eq hr, hright] at hup_mul
  constructor <;> linarith

/-- Theorem 1.3(5), equation `\eqref{K-arth3}`: for all $r \in (0, 1)$,
$$\frac{1}{4} + \frac{3}{4}(1 - \delta r^4)\frac{\mathrm{arth}\,r}{r} <
\frac{2}{\pi}\mathscr{K}(r) <
\frac{1}{4} + \frac{3}{4}(1 - \eta r^4)\frac{\mathrm{arth}\,r}{r}.$$ -/
theorem two_div_pi_mul_legendreK_bounds_quartic {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    1 / 4 + 3 / 4 * (1 - constDelta * r ^ 4) * (Real.artanh r / r) <
      2 / Real.pi * legendreK r ∧
    2 / Real.pi * legendreK r <
      1 / 4 + 3 / 4 * (1 - constEta * r ^ 4) * (Real.artanh r / r) := by
  have hb := two_div_pi_mul_legendreK_bounds_series (n := 1) le_rfl hr
  have hico : ∑ k ∈ Finset.Ico 2 3, seqATilde k * r ^ (2 * k) = (3 / 320) * r ^ 4 := by
    have h23 : Finset.Ico 2 3 = {2} := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [h23, Finset.sum_singleton, seqATilde_two]
  have hlow_eq :
      1 / 4 + 3 * Real.artanh r / (4 * r) -
        ∑ k ∈ Finset.Ico 2 (1 + 2), seqATilde k * r ^ (2 * k) - polyP1 1 r * r ^ (2 * 1 + 2) =
      1 / 4 + 3 / 4 * (1 - constDelta * r ^ 4) * (Real.artanh r / r) := by
    rw [show 1 + 2 = 3 by norm_num, hico, polyP1_def, seqATilde_two, constDelta_def]
    field_simp [hr.1.ne', Real.pi_ne_zero]; ring
  have hup_eq :
      1 / 4 + 3 * Real.artanh r / (4 * r) -
        ∑ k ∈ Finset.Ico 2 (1 + 2), seqATilde k * r ^ (2 * k) - polyP2 1 r * r ^ (2 * 1 + 2) =
      1 / 4 + 3 / 4 * (1 - constEta * r ^ 4) * (Real.artanh r / r) := by
    rw [show 1 + 2 = 3 by norm_num, hico, polyP2_def, seqATilde_two, constEta_def]
    ring
  rw [hlow_eq, hup_eq] at hb
  exact hb

/-- Theorem 1.3(5): best-possible sharpness of the lower constant $\alpha = 2549/2880 - 2/\pi$
in `\eqref{K-arth2}`. -/
theorem best_lower_const_K_arth2 {α' : ℝ}
    (h : ∀ r ∈ Ioo (0 : ℝ) 1,
      (polyP3 r - α' * r ^ 6) * (Real.artanh r / r) < 2 / Real.pi * legendreK r) :
    constAlpha ≤ α' := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlim : Tendsto (fun r ↦ (2 / Real.pi) * funH4 r) (𝓝[<] 1) (𝓝 constAlpha) := by
    have ht := tendsto_funH4_nhdsLT_one.const_mul (2 / Real.pi)
    have heq : 2 / Real.pi * (2549 * Real.pi / 5760 - 1) = constAlpha := by
      rw [constAlpha_def]; field_simp [Real.pi_ne_zero]; ring
    rwa [heq] at ht
  refine le_of_tendsto hlim ?_
  filter_upwards [hmem] with r hr
  have hr_ineq := h r hr
  have hpos_fac : 0 < (Real.artanh r / r) * r ^ 6 :=
    mul_pos (div_pos (Real.artanh_pos hr) hr.1) (pow_pos hr.1 6)
  have hlt_mul : ((2 / Real.pi) * funH4 r) * ((Real.artanh r / r) * r ^ 6) <
      α' * ((Real.artanh r / r) * r ^ 6) := by
    have hlhs : ((2 / Real.pi) * funH4 r) * ((Real.artanh r / r) * r ^ 6) =
        funH4 r * ((2 / Real.pi) * (Real.artanh r / r) * r ^ 6) := by ring
    have hrhs : α' * ((Real.artanh r / r) * r ^ 6) =
        (α' * r ^ 6) * (Real.artanh r / r) := by ring
    rw [hlhs, funH4_mul_eq hr, hrhs]
    linarith
  exact (lt_of_mul_lt_mul_right hlt_mul hpos_fac.le).le

/-- Theorem 1.3(5): best-possible sharpness of the upper constant $\beta = 871/48384$
in `\eqref{K-arth2}`. -/
theorem best_upper_const_K_arth2 {β' : ℝ}
    (h : ∀ r ∈ Ioo (0 : ℝ) 1,
      2 / Real.pi * legendreK r < (polyP3 r - β' * r ^ 6) * (Real.artanh r / r)) :
    β' ≤ constBeta := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hlim : Tendsto (fun r ↦ (2 / Real.pi) * funH4 r) (𝓝[>] 0) (𝓝 constBeta) := by
    have ht := tendsto_funH4_nhdsGT_zero.const_mul (2 / Real.pi)
    have heq : 2 / Real.pi * (871 * Real.pi / 96768) = constBeta := by
      rw [constBeta_def]; field_simp [Real.pi_ne_zero]; ring
    rwa [heq] at ht
  refine ge_of_tendsto hlim ?_
  filter_upwards [hmem] with r hr
  have hr_ineq := h r hr
  have hpos_fac : 0 < (Real.artanh r / r) * r ^ 6 :=
    mul_pos (div_pos (Real.artanh_pos hr) hr.1) (pow_pos hr.1 6)
  have hlt_mul : β' * ((Real.artanh r / r) * r ^ 6) <
      ((2 / Real.pi) * funH4 r) * ((Real.artanh r / r) * r ^ 6) := by
    have hlhs : β' * ((Real.artanh r / r) * r ^ 6) =
        (β' * r ^ 6) * (Real.artanh r / r) := by ring
    have hrhs : ((2 / Real.pi) * funH4 r) * ((Real.artanh r / r) * r ^ 6) =
        funH4 r * ((2 / Real.pi) * (Real.artanh r / r) * r ^ 6) := by ring
    rw [hlhs, hrhs, funH4_mul_eq hr]
    linarith
  exact (lt_of_mul_lt_mul_right hlt_mul hpos_fac.le).le

/-- Theorem 1.3(5): best-possible sharpness of the lower constant $\delta = 1 - 8/(3\pi)$
in `\eqref{K-arth3}`. -/
theorem best_lower_const_K_arth3 {δ' : ℝ}
    (h : ∀ r ∈ Ioo (0 : ℝ) 1,
      1 / 4 + 3 / 4 * (1 - δ' * r ^ 4) * (Real.artanh r / r) < 2 / Real.pi * legendreK r) :
    constDelta ≤ δ' := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[<] 1 := Ioo_mem_nhdsLT zero_lt_one
  have hlim := tendsto_funH3_nhdsLT_one 1
  have hle : 3 / 4 - 2 / Real.pi ≤ 3 / 4 * δ' := by
    refine le_of_tendsto hlim ?_
    filter_upwards [hmem] with r hr
    have hr_ineq := h r hr
    have hpos_fac : 0 < (Real.artanh r / r) * r ^ 4 :=
      mul_pos (div_pos (Real.artanh_pos hr) hr.1) (pow_pos hr.1 4)
    have hlt_mul : funH3 1 r * ((Real.artanh r / r) * r ^ 4) <
        (3 / 4 * δ') * ((Real.artanh r / r) * r ^ 4) := by
      have hrhs : (3 / 4 * δ') * ((Real.artanh r / r) * r ^ 4) =
          3 * Real.artanh r / (4 * r) -
            3 / 4 * (1 - δ' * r ^ 4) * (Real.artanh r / r) := by ring
      rw [funH3_one_mul_eq hr, hrhs]
      linarith
    exact (lt_of_mul_lt_mul_right hlt_mul hpos_fac.le).le
  rw [constDelta_def]
  have hpi_eq : 8 / (3 * Real.pi) = 4 / 3 * (2 / Real.pi) := by ring
  linarith

/-- Theorem 1.3(5): best-possible sharpness of the upper constant $\eta = 1/80$
in `\eqref{K-arth3}`. -/
theorem best_upper_const_K_arth3 {η' : ℝ}
    (h : ∀ r ∈ Ioo (0 : ℝ) 1,
      2 / Real.pi * legendreK r < 1 / 4 + 3 / 4 * (1 - η' * r ^ 4) * (Real.artanh r / r)) :
    η' ≤ constEta := by
  have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT zero_lt_one
  have hlim := tendsto_funH3_nhdsGT_zero 1
  rw [show 1 + 1 = 2 by norm_num, seqATilde_two] at hlim
  have hle : 3 / 4 * η' ≤ 3 / 320 := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hmem] with r hr
    have hr_ineq := h r hr
    have hpos_fac : 0 < (Real.artanh r / r) * r ^ 4 :=
      mul_pos (div_pos (Real.artanh_pos hr) hr.1) (pow_pos hr.1 4)
    have hlt_mul : (3 / 4 * η') * ((Real.artanh r / r) * r ^ 4) <
        funH3 1 r * ((Real.artanh r / r) * r ^ 4) := by
      have hlhs : (3 / 4 * η') * ((Real.artanh r / r) * r ^ 4) =
          3 * Real.artanh r / (4 * r) -
            3 / 4 * (1 - η' * r ^ 4) * (Real.artanh r / r) := by ring
      rw [funH3_one_mul_eq hr, hlhs]
      linarith
    exact (lt_of_mul_lt_mul_right hlt_mul hpos_fac.le).le
  rw [constEta_def]
  linarith

end Papers.arxiv_2103_04072
