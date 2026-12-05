module

/- Source paper attribution (adapted work):
   Adapted from: Tobias Harz, "On smoothing of plurisubharmonic functions on
   unbounded domains", arXiv:2104.14448, https://arxiv.org/abs/2104.14448
   (DOI: https://doi.org/10.1090/proc/16237). Copyright (c) Tobias Harz,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties (Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source preprint; no endorsement by the
   original author is implied.
-/

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Core
public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Locality
public import Papers.arxiv_2104_14448.LogSeries

import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2104_14448.SubharmonicDimOne
import TauCeti.Topology.ConnectedComponents

/-!
# Counterexamples for Compiled-Source Proof Discrepancies in `arXiv:2104.14448`

This module formalizes concrete counterexamples (satisfying all standing and local hypotheses of
`main.tex`) witnessing three minor proof-level discrepancies recorded
in `README.md#formalization-notes`:

1. **Section 3, line 375
   (`Papers.arxiv_2104_14448.errata_sec3_log5_not_lt_three_fourths`,
   `Papers.arxiv_2104_14448.errata_sec3_polydisc_and_positivity_fail_for_valid_weights`)**:
   with `‖w₀‖ = 4`, sublevel threshold `3`, dense angle sequence `θ` in `[0, 2π]`, one-dimensional
   continuous subharmonic function `u` with open-disc plateaus
   `D_j = ball (a_j) (r_j) ⊂⊂ ℂ \ closedBall 0 1`, and valid weights satisfying Section 3's
   conditions `(1)–(3)` (`σ` subharmonic, `σ < 1 / 4` on `closedBall 0 1`, `σ ≥ -1` outside
   `⋃ j, D_j`), the claimed inequality `Real.log 5 < 3 / 4` fails (`3 / 4 < Real.log 5`), so the
   closed unit polydisc `closedBall 0 1 × closedBall 0 1` need not lie in `{p | pot(p) < 3}`
   (failing at `z = -1`, `w = -w₀ / 4`), and `σ(z) > 0` fails for `z = 11 / 4`
   (`‖z‖ = 11 / 4 > 5 / 2`, where `‖z - a₀‖ = 3 / 4 < 1`).
2. **Section 2, line 296 (`Papers.arxiv_2104_14448.errata_sec2_unshifted_max_positive`)**:
   without subtracting the upper bound `4`, the unshifted truncation `max (tildePhi) (-2)` fails
   the required inequality `φ < 0` on `Ω` for valid Section 2 parameters (`θ` dense in `[0, 2π]`,
   `|σ| < 1` on `closedBall 0 1`, `‖w₀‖ = 2`), taking positive values even inside `ω ⊆ Ω` at
   `Papers.arxiv_2104_14448.prodToEuclideanCLE hn (7 / 8, 0)`.
3. **Section 3, line 422
   (`Papers.arxiv_2104_14448.errata_sec3_lhopital_oscillation_counterexample`)**:
   while Glaeser's inequality `(deriv lam t) ^ 2 ≤ L * lam t` holds unconditionally for all smooth
   cutoffs as in the Section 3 Lemma (`SmoothPerturbation.lean`), justifying it via L'Hôpital's rule
   requires `deriv lam` to be nonvanishing on some left punctured neighborhood `(a, 1)` of `1`; an
   oscillatory `C^∞` cutoff `lam : ℝ → ℝ` satisfying every hypothesis of the Section 3 Lemma
   (`lam(t) ∈ [0, 1]`, `{t ≥ 0 | 0 < lam t} = [0, 1)`, `lam ≡ 1` near `0`) can have `deriv lam`
   taking both strictly positive and strictly negative values, and vanishing, on every `(a, 1)`
   with `a < 1`.

## Main declarations

* `Papers.arxiv_2104_14448.errata_sec3_log5_not_lt_three_fourths`: refutation of
  `Real.log 5 < 3 / 4` and `Real.log 5 + 2 < 3`.
* `Papers.arxiv_2104_14448.errata_sec3_polydisc_and_positivity_fail_for_valid_weights`:
  concrete counterexample for every `n ≥ 2` satisfying all standing and local hypotheses of
  Section 3 (`θ` dense in `[0, 2π]`, `(u, D_j)` from Lemma 1, `(1)–(3)` on `σ`, `‖w₀‖ = 4`)
  refuting both the threshold-`3` polydisc inclusion `(5)` and positivity `σ(z) > 0` for
  `‖z‖ > 5 / 2`.
* `Papers.arxiv_2104_14448.errata_sec2_unshifted_max_positive`: concrete counterexample for
  every `n ≥ 2` satisfying all Section 2 hypotheses showing `max (tildePhi) (-2)` takes positive
  values on `ω ⊆ Ω` unless shifted down.
* `Papers.arxiv_2104_14448.errata_sec3_lhopital_oscillation_counterexample`: explicit `C^∞`
  cutoff satisfying every hypothesis of the Section 3 Lemma whose derivative oscillates in sign and
  vanishes arbitrarily close to `1⁻`, violating L'Hôpital's nonvanishing-derivative hypothesis on
  every `(a, 1)`.

## Source correspondence

In `main.tex`:

* Section 2 (line 296): `Papers.arxiv_2104_14448.errata_sec2_unshifted_max_positive`.
* Section 3 (line 375): `Papers.arxiv_2104_14448.errata_sec3_log5_not_lt_three_fourths`,
  `Papers.arxiv_2104_14448.errata_sec3_polydisc_and_positivity_fail_for_valid_weights`.
* Section 3 (line 422):
  `Papers.arxiv_2104_14448.errata_sec3_lhopital_oscillation_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2104_14448

open Complex Filter Metric Set
open scoped ContDiff ENNReal Topology

/-! ### Erratum 1: Section 3 line 375 (`‖w₀‖ = 4`, threshold `3`, and `‖z‖ > 5 / 2`) -/

section Sec3ThresholdAndSign

/-- Numerical counterexample refuting `Real.log 5 < 3 / 4` in Section 3, line 375. -/
theorem errata_sec3_log5_not_lt_three_fourths :
    (3 / 4 : ℝ) < Real.log 5 ∧ ¬ (Real.log 5 + 2 < 3) := by
  have hexp3_lt_64 : Real.exp 3 < 64 := by
    calc
      Real.exp 3 = (Real.exp 1) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      _ < 3 ^ 3 :=
        pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by norm_num)
      _ = 27 := by norm_num
      _ < 64 := by norm_num
  have hlog5_gt : (3 / 4 : ℝ) < Real.log 5 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    have h4 : (Real.exp (3 / 4 : ℝ)) ^ 4 = Real.exp 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hlt54 : (Real.exp (3 / 4 : ℝ)) ^ 4 < 5 ^ 4 := by
      linarith [show (5 : ℝ) ^ 4 = 625 by norm_num]
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hlt54
  have hlog5_gt1 : (1 : ℝ) < Real.log 5 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    exact Real.exp_one_lt_three.trans (by norm_num)
  exact ⟨hlog5_gt, fun h ↦ by linarith⟩

/-- Concrete counterexample for Section 3, line 375 (for every `n ≥ 2`): under a dense angle
sequence `θ` in `[0, 2π]`, a continuous entire subharmonic function `u` with open-disc plateaus
`D_j = ball (a_j) (r_j) ⊂⊂ ℂ \ closedBall 0 1`, valid weights `δ` satisfying conditions `(1)–(3)`
of Section 3 (`σ` subharmonic, `σ < 1 / 4` on `closedBall 0 1`, `σ ≥ -1` outside `⋃ j, D_j`), and
`‖w₀‖ = 4`, both the closed unit polydisc inclusion `(5)` at sublevel threshold `3` (failing at
`z = -1`, `w = -w₀ / 4`) and the claim `σ(z) > 0` for `‖z‖ > 5 / 2` (failing at
`z = 11 / 4 ∉ ⋃ j, D_j`) fail. -/
theorem errata_sec3_polydisc_and_positivity_fail_for_valid_weights {n : ℕ} (hn : 2 ≤ n) :
    ∃ (θ : ℕ → ℝ) (u : ℂ → ℝ) (r δ : ℕ → ℝ) (w₀ : EuclideanSpace ℂ (Fin (n - 1))),
      (∀ j, θ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ) ∧
      Continuous u ∧ IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) univ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, u z = ‖z‖ ^ 2) ∧
      (∀ j, 0 < r j ∧ r j < 1 ∧
        Disjoint (closedBall (circleApproxPt θ j) (r j)) (closedBall (0 : ℂ) 1) ∧
        ∀ z ∈ ball (circleApproxPt θ j) (r j), u z = 1) ∧
      (∀ j, 0 < δ j) ∧ Summable δ ∧
      IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        logPotentialSeries (circleApproxPt θ) δ z < ((1 / 4 : ℝ) : EReal)) ∧
      (∀ z : ℂ, (∀ j, z ∉ ball (circleApproxPt θ j) (r j)) →
        ((-1 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z) ∧
      ‖w₀‖ = 4 ∧
      (∃ z : ℂ, ∃ w : EuclideanSpace ℂ (Fin (n - 1)),
        z ∈ closedBall (0 : ℂ) 1 ∧ w ∈ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1 ∧
        ¬ (logPotentialSeries (circleApproxPt θ) δ z +
            ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
            ((‖z‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal) < (3 : EReal))) ∧
      (∃ z : ℂ, (5 / 2 : ℝ) < ‖z‖ ∧
        (∀ j, z ∉ ball (circleApproxPt θ j) (r j)) ∧
        ¬ ((0 : EReal) < logPotentialSeries (circleApproxPt θ) δ z)) := by
  obtain ⟨θ', hθ'_mem, hθ'_dense⟩ := exists_dense_seq_Icc_two_pi
  let θ : ℕ → ℝ := fun j ↦ match j with | 0 => 0 | j + 1 => θ' j
  have hθ_mem : ∀ j : ℕ, θ j ∈ Icc (0 : ℝ) (2 * Real.pi) := fun j ↦ by
    cases j with
    | zero => exact left_mem_Icc.2 Real.two_pi_pos.le
    | succ k => exact hθ'_mem k
  have hθ_dense : Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ) := by
    refine hθ'_dense.trans (closure_mono ?_)
    rintro x ⟨j, rfl⟩
    exact ⟨j + 1, rfl⟩
  have hθ0 : θ 0 = 0 := rfl
  have ha0 : circleApproxPt θ 0 = 2 := by
    rw [circleApproxPt_def, hθ0]
    norm_num
  obtain ⟨u, ρ₀, hu_cont, hu_psh, hu_cb, _, hdiscs₀⟩ :=
    exists_continuous_subharmonic_eq_one_on_discs (θ := θ)
  have hdiscs : ∀ j : ℕ, 0 < ρ₀ j ∧ ρ₀ j < 1 ∧
      Disjoint (closedBall (circleApproxPt θ j) (ρ₀ j)) (closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ ball (circleApproxPt θ j) (ρ₀ j), u z = 1 := by
    simpa only [← circleApproxPt_def] using hdiscs₀
  let r : ℕ → ℝ := fun j ↦ min (ρ₀ j) (1 / 6 : ℝ)
  have hr_props : ∀ j : ℕ, 0 < r j ∧ r j ≤ 1 / 6 ∧ r j < 1 ∧
      Disjoint (closedBall (circleApproxPt θ j) (r j)) (closedBall (0 : ℂ) 1) ∧
      ∀ z ∈ ball (circleApproxPt θ j) (r j), u z = 1 := fun j ↦ by
    have hr_pos : 0 < r j := lt_min (hdiscs j).1 (by norm_num)
    have hr_le6 : r j ≤ 1 / 6 := min_le_right _ _
    have hr_lt1 : r j < 1 := hr_le6.trans_lt (by norm_num)
    have hr_le_ρ : r j ≤ ρ₀ j := min_le_left _ _
    refine ⟨hr_pos, hr_le6, hr_lt1, ?_, fun z hz ↦ ?_⟩
    · exact (hdiscs j).2.2.1.mono_left (closedBall_subset_closedBall hr_le_ρ)
    · exact (hdiscs j).2.2.2 z (ball_subset_ball hr_le_ρ hz)
  let α : ℝ := (1 / 16 : ℝ) / (1 + (-Real.log (r 0)))
  have hneglog_pos : ∀ j : ℕ, 0 < -Real.log (r j) := fun j ↦ by
    rw [neg_pos]
    exact Real.log_neg (hr_props j).1 (hr_props j).2.2.1
  have hneglog_nn : ∀ j : ℕ, 0 ≤ -Real.log (r j) := fun j ↦ (hneglog_pos j).le
  have hα_pos : 0 < α := by
    have hden : 0 < 1 + (-Real.log (r 0)) := by linarith [hneglog_pos 0]
    dsimp only [α]
    positivity
  have hα_le : α ≤ 1 / 16 := div_le_self (by norm_num) (by linarith [hneglog_pos 0])
  let c : ℝ := α / 1000
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let den : ℕ → ℝ := fun j ↦ 1 + (-Real.log (r j)) + Real.log ((j : ℝ) + 1)
  have hden_ge : ∀ j : ℕ, 1 ≤ den j := fun j ↦ by
    have hlogj_nn : 0 ≤ Real.log ((j : ℝ) + 1) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
    dsimp only [den]
    linarith [hneglog_nn j]
  let δ : ℕ → ℝ := fun j ↦ if j = 0 then α else c * (1 / 2 : ℝ) ^ j / den j
  have hδ_pos : ∀ j : ℕ, 0 < δ j := fun j ↦ by
    dsimp only [δ]
    split_ifs
    · exact hα_pos
    · have hden_pos : 0 < den j := by linarith [hden_ge j]
      positivity
  have hδ_succ : ∀ j : ℕ, δ (j + 1) = c * (1 / 2 : ℝ) ^ (j + 1) / den (j + 1) := fun j ↦ by
    dsimp only [δ]; simp
  have hδ_succ_le : ∀ j : ℕ, δ (j + 1) ≤ c * (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
    rw [hδ_succ]; exact div_le_self (by positivity) (hden_ge (j + 1))
  have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_half : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hgeom1 : Summable fun j : ℕ ↦ c * (1 / 2 : ℝ) ^ (j + 1) :=
    (hgeom.comp_injective Nat.succ_injective).mul_left c
  have hsum1 : (∑' j : ℕ, c * (1 / 2 : ℝ) ^ (j + 1)) = c := by
    have hsucc : (fun j : ℕ ↦ c * (1 / 2 : ℝ) ^ (j + 1)) =
        fun j ↦ (c * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ j := funext fun j ↦ by ring
    rw [hsucc, tsum_mul_left, htsum_half]; ring
  have hδ_le : ∀ j : ℕ, δ j ≤ (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦ by
    cases j with
    | zero => simpa [δ] using hα_le
    | succ k =>
      have hc_le : c ≤ 1 / 16 := by dsimp only [c]; linarith
      exact (hδ_succ_le k).trans (mul_le_mul_of_nonneg_right hc_le (by positivity))
  have hδ_sum : Summable δ :=
    Summable.of_nonneg_of_le (fun j ↦ (hδ_pos j).le) hδ_le (hgeom.mul_left _)
  have hδ_succ_sum : Summable (fun j : ℕ ↦ δ (j + 1)) :=
    hδ_sum.comp_injective Nat.succ_injective
  have hδ_tsum_le : ∑' j : ℕ, δ j ≤ α + c := by
    rw [hδ_sum.tsum_eq_zero_add]
    have h0 : δ 0 = α := rfl
    have htail : ∑' j : ℕ, δ (j + 1) ≤ c :=
      (hδ_succ_sum.tsum_le_tsum hδ_succ_le hgeom1).trans_eq hsum1
    linarith
  have hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ :=
    isPlurisubharmonicOn_logPotentialSeries ⟨2, norm_circleApproxPt_le_two θ⟩
      (fun j ↦ (hδ_pos j).le) hδ_sum
  have hσ_cb : ∀ z ∈ closedBall (0 : ℂ) 1,
      logPotentialSeries (circleApproxPt θ) δ z < ((1 / 4 : ℝ) : EReal) := fun z hz ↦ by
    have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have hlog3_le : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hprod_le : (∑' j, δ j) * Real.log 3 < 1 / 4 := by
      have htsum_nn : 0 ≤ ∑' j, δ j := tsum_nonneg fun j ↦ (hδ_pos j).le
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hsum_bound : ∑' j, δ j ≤ 1 / 16 + 1 / 16000 := by
        have hc_le : c ≤ 1 / 16000 := by dsimp only [c]; linarith
        linarith
      have h1 : (∑' j, δ j) * Real.log 3 ≤ (1 / 16 + 1 / 16000) * 2 :=
        mul_le_mul hsum_bound hlog3_le hlog3_nn (by positivity)
      linarith
    refine (logPotentialSeries_le_of_norm_sub_le (B := 3) (fun j ↦ (hδ_pos j).le) hδ_sum
      (by norm_num) fun j ↦ (norm_sub_le z (circleApproxPt θ j)).trans
        (by linarith [norm_circleApproxPt_le_two θ j])).trans_lt ?_
    exact EReal.coe_lt_coe_iff.2 hprod_le
  have hσ_out : ∀ z : ℂ, (∀ j, z ∉ ball (circleApproxPt θ j) (r j)) →
      ((-1 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z := fun z hz_out ↦ by
    have hge : ∀ j : ℕ, r j ≤ ‖z - circleApproxPt θ j‖ := fun j ↦ by
      have hnot := hz_out j
      rw [mem_ball, dist_eq_norm] at hnot
      exact not_lt.1 hnot
    have hterm_le : ∀ j : ℕ, δ (j + 1) * (-Real.log (r (j + 1))) ≤ c * (1 / 2 : ℝ) ^ (j + 1) :=
      fun j ↦ by
        rw [hδ_succ, div_mul_eq_mul_div, div_le_iff₀ (by linarith [hden_ge (j + 1)])]
        have hlogj_nn : 0 ≤ Real.log (((j + 1 : ℕ) : ℝ) + 1) :=
          Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (j + 1)])
        have hden_ge_neglog : -Real.log (r (j + 1)) ≤ den (j + 1) := by
          dsimp only [den]; linarith
        exact mul_le_mul_of_nonneg_left hden_ge_neglog (by positivity)
    have hterm_nn : ∀ j : ℕ, 0 ≤ δ j * (-Real.log (r j)) := fun j ↦
      mul_nonneg (hδ_pos j).le (hneglog_nn j)
    have hsucc_sum : Summable fun j : ℕ ↦ δ (j + 1) * (-Real.log (r (j + 1))) :=
      Summable.of_nonneg_of_le (fun j ↦ hterm_nn (j + 1)) hterm_le hgeom1
    have hneg_sum : Summable fun j : ℕ ↦ δ j * (-Real.log (r j)) :=
      (summable_nat_add_iff 1).1 hsucc_sum
    have htsum_neg_le : ∑' j : ℕ, δ j * (-Real.log (r j)) ≤ 1 := by
      rw [hneg_sum.tsum_eq_zero_add]
      have h0_le : δ 0 * (-Real.log (r 0)) ≤ 1 / 16 := by
        change α * (-Real.log (r 0)) ≤ 1 / 16
        dsimp only [α]
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith [hneglog_pos 0])]
        linarith
      have htail_le : ∑' j : ℕ, δ (j + 1) * (-Real.log (r (j + 1))) ≤ c :=
        (hsucc_sum.tsum_le_tsum hterm_le hgeom1).trans_eq hsum1
      have hc_le : c ≤ 1 / 16000 := by dsimp only [c]; linarith
      linarith
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans
      (le_logPotentialSeries_of_norm_sub_ge (fun j ↦ (hδ_pos j).le) (fun j ↦ (hr_props j).1)
        (fun j ↦ (hr_props j).2.2.1.le) hneg_sum hge)
  obtain ⟨e₁, he₁⟩ := exists_norm_eq_in_tail hn (by norm_num : (0 : ℝ) ≤ 1)
  let w₀ : EuclideanSpace ℂ (Fin (n - 1)) := (4 : ℝ) • e₁
  have hw₀ : ‖w₀‖ = 4 := by
    dsimp only [w₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₁]; norm_num
  let w : EuclideanSpace ℂ (Fin (n - 1)) := -e₁
  have hw_norm : ‖w‖ = 1 := by simp [w, he₁]
  have hw_cb : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin (n - 1))) 1 := by
    rw [mem_closedBall_zero_iff, hw_norm]
  have hw_sub : ‖w - w₀‖ = 5 := by
    have hdiff : w - w₀ = (-5 : ℝ) • e₁ := by
      dsimp only [w, w₀]
      module
    rw [hdiff, norm_smul, Real.norm_of_nonpos (by norm_num), he₁]; norm_num
  have hσ_neg1_pos : (0 : EReal) < logPotentialSeries (circleApproxPt θ) δ (-1) := by
    let ρ₁ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
    have hρ₁_pos : ∀ j : ℕ, 0 < ρ₁ j := fun j ↦ by dsimp only [ρ₁]; positivity
    have hρ₁_le : ∀ j : ℕ, ρ₁ j ≤ 1 := fun j ↦
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])
    have hge_neg1 : ∀ j : ℕ, ρ₁ j ≤ ‖(-1 : ℂ) - circleApproxPt θ j‖ := fun j ↦ by
      cases j with
      | zero =>
        rw [ha0]
        dsimp only [ρ₁]
        norm_num
      | succ k =>
        have htri := norm_sub_norm_le (circleApproxPt θ (k + 1)) (-1 : ℂ)
        rw [norm_sub_rev, norm_circleApproxPt, norm_neg, norm_one] at htri
        dsimp only [ρ₁]
        linarith
    have hneg1_term_le : ∀ j : ℕ,
        δ (j + 1) * (-Real.log (ρ₁ (j + 1))) ≤ c * (1 / 2 : ℝ) ^ (j + 1) := fun j ↦ by
      rw [hδ_succ]
      dsimp only [ρ₁]
      rw [Real.log_inv, neg_neg, div_mul_eq_mul_div, div_le_iff₀ (by linarith [hden_ge (j + 1)])]
      have hden_ge_log : Real.log (((j + 1 : ℕ) : ℝ) + 1) ≤ den (j + 1) := by
        dsimp only [den]; linarith [hneglog_nn (j + 1)]
      exact mul_le_mul_of_nonneg_left hden_ge_log (by positivity)
    have hneg1_succ_sum : Summable fun j : ℕ ↦ δ (j + 1) * (-Real.log (ρ₁ (j + 1))) :=
      Summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (hδ_pos (j + 1)).le
          (neg_nonneg.2 (Real.log_nonpos (hρ₁_pos (j + 1)).le (hρ₁_le (j + 1)))))
        hneg1_term_le hgeom1
    have hneg1_sum : Summable fun j : ℕ ↦ δ j * (-Real.log (ρ₁ j)) :=
      (summable_nat_add_iff 1).1 hneg1_succ_sum
    have htsum_eq := logPotentialSeries_eq_tsum_of_norm_sub_ge (a := circleApproxPt θ) (δ := δ)
      (z := -1) (ρ := ρ₁) (fun j ↦ (hδ_pos j).le) hδ_sum hρ₁_pos hρ₁_le hneg1_sum
      ⟨2, norm_circleApproxPt_le_two θ⟩ hge_neg1
    rw [htsum_eq, EReal.coe_pos]
    let f₁ : ℕ → ℝ := fun j ↦ δ j * Real.log ‖(-1 : ℂ) - circleApproxPt θ j‖
    have hneg_tail_sum : Summable fun j : ℕ ↦ -δ (j + 1) * (-Real.log (ρ₁ (j + 1))) :=
      (hneg1_succ_sum.neg).congr fun j ↦ by ring
    have hf₁_bnd : ∀ j : ℕ, |f₁ j| ≤
        max (δ j * (-Real.log (ρ₁ j))) (δ j * Real.log 3) := fun j ↦ by
      dsimp only [f₁]
      rw [abs_mul, abs_of_pos (hδ_pos j)]
      have hdist_le3 : ‖(-1 : ℂ) - circleApproxPt θ j‖ ≤ 3 :=
        (norm_sub_le (-1 : ℂ) (circleApproxPt θ j)).trans
          (by rw [norm_neg, norm_one]; linarith [norm_circleApproxPt_le_two θ j])
      have hlog_ge : -(-Real.log (ρ₁ j)) ≤ Real.log ‖(-1 : ℂ) - circleApproxPt θ j‖ := by
        rw [neg_neg]; exact Real.log_le_log (hρ₁_pos j) (hge_neg1 j)
      have hlog_le : Real.log ‖(-1 : ℂ) - circleApproxPt θ j‖ ≤ Real.log 3 :=
        Real.log_le_log ((hρ₁_pos j).trans_le (hge_neg1 j)) hdist_le3
      have habs : |Real.log ‖(-1 : ℂ) - circleApproxPt θ j‖| ≤
          max (-Real.log (ρ₁ j)) (Real.log 3) := by
        rw [abs_le]
        exact ⟨by linarith [le_max_left (-Real.log (ρ₁ j)) (Real.log 3)],
          hlog_le.trans (le_max_right _ _)⟩
      have hmul := mul_le_mul_of_nonneg_left habs (hδ_pos j).le
      rwa [mul_max_of_nonneg _ _ (hδ_pos j).le] at hmul
    have hf₁_sum : Summable f₁ :=
      Summable.of_norm_bounded (hneg1_sum.add (hδ_sum.mul_right (Real.log 3))) fun j ↦ by
        rw [Real.norm_eq_abs]
        exact (hf₁_bnd j).trans (max_le_add_of_nonneg
          (mul_nonneg (hδ_pos j).le (neg_nonneg.2 (Real.log_nonpos (hρ₁_pos j).le (hρ₁_le j))))
          (mul_nonneg (hδ_pos j).le (Real.log_nonneg (by norm_num))))
    have hf₁_succ_sum : Summable fun j : ℕ ↦ f₁ (j + 1) :=
      hf₁_sum.comp_injective Nat.succ_injective
    have hsplit : ∑' j, f₁ j = f₁ 0 + ∑' j, f₁ (j + 1) := hf₁_sum.tsum_eq_zero_add
    have hf₁_0 : α ≤ f₁ 0 := by
      dsimp only [f₁]
      rw [ha0, show δ 0 = α from rfl, show ‖(-1 : ℂ) - 2‖ = 3 by norm_num]
      have hlog3_ge1 : (1 : ℝ) ≤ Real.log 3 := by
        rw [← Real.exp_le_exp, Real.exp_log (by norm_num)]
        exact Real.exp_one_lt_three.le
      nlinarith [hα_pos]
    have hf₁_tail : -c ≤ ∑' j : ℕ, f₁ (j + 1) := by
      have hle_neg : ∀ j : ℕ, -(c * (1 / 2 : ℝ) ^ (j + 1)) ≤ f₁ (j + 1) := fun j ↦ by
        dsimp only [f₁]
        have h1 : -(δ (j + 1) * (-Real.log (ρ₁ (j + 1)))) ≤
            δ (j + 1) * Real.log ‖(-1 : ℂ) - circleApproxPt θ (j + 1)‖ := by
          have := mul_le_mul_of_nonneg_left
            (Real.log_le_log (hρ₁_pos (j + 1)) (hge_neg1 (j + 1))) (hδ_pos (j + 1)).le
          linarith
        linarith [hneg1_term_le j]
      have htsum_ge := (hgeom1.neg).tsum_le_tsum hle_neg hf₁_succ_sum
      rw [tsum_neg, hsum1] at htsum_ge
      exact htsum_ge
    change 0 < ∑' j, f₁ j
    rw [hsplit]
    dsimp only [c] at hf₁_tail
    linarith
  have hbad_polydisc : ¬ (logPotentialSeries (circleApproxPt θ) δ (-1) +
      ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
      ((‖(-1 : ℂ)‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : EReal) < (3 : EReal)) := by
    rw [hw_sub, norm_neg, norm_one, hw_norm, one_pow,
      ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 5)]
    have hge_three : (3 : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ (-1) +
        ((Real.log 5 : ℝ) : EReal) + ((1 + 1 : ℝ) : EReal) := by
      have hlog5_gt1 : (1 : ℝ) < Real.log 5 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        exact Real.exp_one_lt_three.trans (by norm_num)
      have h2_ge : (3 : ℝ) ≤ Real.log 5 + (1 + 1) := by linarith
      calc
        (3 : EReal) ≤ ((Real.log 5 + (1 + 1) : ℝ) : EReal) := EReal.coe_le_coe_iff.2 h2_ge
        _ = (0 : EReal) + ((Real.log 5 : ℝ) : EReal) + ((1 + 1 : ℝ) : EReal) := by
          rw [zero_add, ← EReal.coe_add]
        _ ≤ logPotentialSeries (circleApproxPt θ) δ (-1) +
              ((Real.log 5 : ℝ) : EReal) + ((1 + 1 : ℝ) : EReal) :=
          add_le_add (add_le_add hσ_neg1_pos.le le_rfl) le_rfl
    exact not_lt_of_ge hge_three
  let z_bad : ℂ := ((11 / 4 : ℝ) : ℂ)
  have hz_bad_norm : (5 / 2 : ℝ) < ‖z_bad‖ := by
    dsimp only [z_bad]
    rw [Complex.norm_of_nonneg (by norm_num)]
    norm_num
  have hdist_ge : ∀ j : ℕ, (3 / 4 : ℝ) ≤ ‖z_bad - circleApproxPt θ j‖ := fun j ↦ by
    have htri := norm_sub_norm_le z_bad (circleApproxPt θ j)
    have hzn : ‖z_bad‖ = 11 / 4 := by dsimp only [z_bad]; rw [Complex.norm_of_nonneg (by norm_num)]
    have hle := norm_circleApproxPt_le_two θ j
    linarith
  have hdist_le : ∀ j : ℕ, ‖z_bad - circleApproxPt θ j‖ ≤ 19 / 4 := fun j ↦ by
    have hzn : ‖z_bad‖ = 11 / 4 := by dsimp only [z_bad]; rw [Complex.norm_of_nonneg (by norm_num)]
    exact (norm_sub_le z_bad (circleApproxPt θ j)).trans
      (by linarith [norm_circleApproxPt_le_two θ j])
  have hz_bad_out : ∀ j : ℕ, z_bad ∉ ball (circleApproxPt θ j) (r j) := fun j hj ↦ by
    rw [mem_ball, dist_eq_norm] at hj
    linarith [hdist_ge j, (hr_props j).2.1]
  have hσ_zbad_neg : logPotentialSeries (circleApproxPt θ) δ z_bad < (0 : EReal) := by
    have hdist0 : ‖z_bad - circleApproxPt θ 0‖ = 3 / 4 := by
      rw [ha0]
      dsimp only [z_bad]
      rw [show ((11 / 4 : ℝ) : ℂ) - (2 : ℂ) = ((3 / 4 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by norm_num)]
    have hsum_neg34 : Summable fun j : ℕ ↦ δ j * (-Real.log (3 / 4 : ℝ)) :=
      hδ_sum.mul_right _
    have htsum_eq := logPotentialSeries_eq_tsum_of_norm_sub_ge (a := circleApproxPt θ) (δ := δ)
      (z := z_bad) (ρ := fun _ ↦ 3 / 4) (fun j ↦ (hδ_pos j).le) hδ_sum
      (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) hsum_neg34
      ⟨2, norm_circleApproxPt_le_two θ⟩ hdist_ge
    rw [htsum_eq, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    let f₂ : ℕ → ℝ := fun j ↦ δ j * Real.log ‖z_bad - circleApproxPt θ j‖
    have hlog_bnd : ∀ j : ℕ, |Real.log ‖z_bad - circleApproxPt θ j‖| ≤
        max (-Real.log (3 / 4)) (Real.log (19 / 4)) := fun j ↦ by
      rw [abs_le]
      have h1 := Real.log_le_log (by norm_num) (hdist_ge j)
      have h2 := Real.log_le_log (by linarith [hdist_ge j]) (hdist_le j)
      exact ⟨by linarith [le_max_left (-Real.log (3 / 4)) (Real.log (19 / 4))],
        h2.trans (le_max_right _ _)⟩
    have hf₂_sum : Summable f₂ :=
      Summable.of_norm_bounded (hδ_sum.mul_right _) fun j ↦ by
        dsimp only [f₂]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hδ_pos j)]
        exact mul_le_mul_of_nonneg_left (hlog_bnd j) (hδ_pos j).le
    have hf₂_tail_sum : Summable (fun j : ℕ ↦ f₂ (j + 1)) :=
      hf₂_sum.comp_injective Nat.succ_injective
    have hlog194_upper : Real.log (19 / 4 : ℝ) ≤ 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 19 / 4)]
    have htail_le : ∑' j : ℕ, f₂ (j + 1) ≤ 4 * c := by
      have hle : ∀ j : ℕ, f₂ (j + 1) ≤ 4 * (c * (1 / 2 : ℝ) ^ (j + 1)) := fun j ↦ by
        dsimp only [f₂]
        have h1 : Real.log ‖z_bad - circleApproxPt θ (j + 1)‖ ≤ 4 :=
          (Real.log_le_log (by linarith [hdist_ge (j + 1)]) (hdist_le (j + 1))).trans hlog194_upper
        have h2 := mul_le_mul_of_nonneg_left h1 (hδ_pos (j + 1)).le
        have h3 := mul_le_mul_of_nonneg_right (hδ_succ_le j) (by norm_num : (0 : ℝ) ≤ 4)
        linarith
      have hsum4 : (∑' j : ℕ, 4 * (c * (1 / 2 : ℝ) ^ (j + 1))) = 4 * c := by
        rw [tsum_mul_left, hsum1]
      exact (hf₂_tail_sum.tsum_le_tsum hle (hgeom1.mul_left 4)).trans_eq hsum4
    have hlog34_upper : Real.log (3 / 4 : ℝ) ≤ -1 / 4 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
    have hf0 : f₂ 0 ≤ α * (-1 / 4) := by
      dsimp only [f₂]
      rw [show δ 0 = α from rfl, hdist0]
      exact mul_le_mul_of_nonneg_left hlog34_upper hα_pos.le
    have hsplit : ∑' j, f₂ j = f₂ 0 + ∑' j, f₂ (j + 1) := hf₂_sum.tsum_eq_zero_add
    change ∑' j, f₂ j < 0
    rw [hsplit]
    dsimp only [c] at htail_le
    linarith
  refine ⟨θ, u, r, δ, w₀, hθ_mem, hθ_dense, hu_cont, hu_psh, hu_cb,
    fun j ↦ ⟨(hr_props j).1, (hr_props j).2.2.1, (hr_props j).2.2.2.1, (hr_props j).2.2.2.2⟩,
    hδ_pos, hδ_sum, hσ_psh, hσ_cb, hσ_out, hw₀,
    ⟨-1, w, by simp, hw_cb, hbad_polydisc⟩,
    ⟨z_bad, hz_bad_norm, hz_bad_out, not_lt_of_gt hσ_zbad_neg⟩⟩

end Sec3ThresholdAndSign

/-! ### Erratum 2: Section 2 line 296 (unshifted `max(φ̃, -2)` can be positive) -/

section Sec2UnshiftedMax

/-- Concrete counterexample for Section 2, line 296 (for every `n ≥ 2`): under valid Section 2
parameters (`θ` dense in `[0, 2π]`, `|σ| < 1` on `closedBall 0 1`, `‖w₀‖ = 2`), the domain `Ω`
(connected component of `{σ(z) + log ‖z‖ + (1 / 2) log ‖w - w₀‖ + ‖z‖² + ‖w‖² < 4}` containing
`0`) contains `p = Papers.arxiv_2104_14448.prodToEuclideanCLE hn (7 / 8, 0) ∈ ω`, at which
`φ̃(p) > 0` and hence `max(φ̃(p), -2) > 0`, violating `φ < 0` on `Ω` unless `4` (or `5`) is
subtracted. -/
theorem errata_sec2_unshifted_max_positive {n : ℕ} (hn : 2 ≤ n) :
    ∃ (θ : ℕ → ℝ) (δ : ℕ → ℝ) (w₀ : EuclideanSpace ℂ (Fin (n - 1))),
      (∀ j, θ j ∈ Icc (0 : ℝ) (2 * Real.pi)) ∧
      Icc (0 : ℝ) (2 * Real.pi) ⊆ closure (Set.range θ) ∧
      (∀ j, 0 < δ j) ∧ Summable δ ∧
      IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ ∧
      (∀ z ∈ closedBall (0 : ℂ) 1,
        ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
          logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal)) ∧
      ‖w₀‖ = 2 ∧
      ∃ p : EuclideanSpace ℂ (Fin n),
        p ∈ prodToEuclideanCLE hn ''
          ({z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} ×ˢ
            ball (0 : EuclideanSpace ℂ (Fin (n - 1))) 1) ∧
        p ∈ connectedComponentIn
          {q : EuclideanSpace ℂ (Fin n) |
            logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn q) +
              ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn q‖) +
              ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn q - w₀‖) +
              ((‖fstCoordCLM hn q‖ ^ 2 + ‖tailCoordsCLM hn q‖ ^ 2 : ℝ) : EReal) < (4 : EReal)}
          0 ∧
        (0 : EReal) <
          max
            (logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
              ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
              ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
              ((‖fstCoordCLM hn p‖ ^ 2 + (1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal))
            ((-2 : ℝ) : EReal) := by
  obtain ⟨θ, hθ_mem, hθ_dense⟩ := exists_dense_seq_Icc_two_pi
  let ρ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
  let δ : ℕ → ℝ := fun j ↦ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ j / (1 + Real.log ((j : ℝ) + 1))
  have hlogj_nn : ∀ j : ℕ, 0 ≤ Real.log ((j : ℝ) + 1) := fun j ↦
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have hδ_pos : ∀ j : ℕ, 0 < δ j := fun j ↦ by
    have hden : 0 < 1 + Real.log ((j : ℝ) + 1) := by linarith [hlogj_nn j]
    dsimp only [δ]
    positivity
  have hδ_le : ∀ j : ℕ, δ j ≤ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ j := fun j ↦
    div_le_self (by positivity) (by linarith [hlogj_nn j])
  have hgeom : Summable fun j : ℕ ↦ (1 / 2 : ℝ) ^ j :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have htsum_half : (∑' j : ℕ, (1 / 2 : ℝ) ^ j) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have hδ_sum : Summable δ :=
    Summable.of_nonneg_of_le (fun j ↦ (hδ_pos j).le) hδ_le (hgeom.mul_left _)
  have htsum_δ_le : ∑' j : ℕ, δ j ≤ 1 / 32 := by
    have hle := hδ_sum.tsum_le_tsum hδ_le (hgeom.mul_left (1 / 64))
    rw [tsum_mul_left, htsum_half] at hle
    linarith
  have hσ_psh : IsPlurisubharmonicOn (logPotentialSeries (circleApproxPt θ) δ) univ :=
    isPlurisubharmonicOn_logPotentialSeries ⟨2, norm_circleApproxPt_le_two θ⟩
      (fun j ↦ (hδ_pos j).le) hδ_sum
  have hneg_term_le : ∀ j : ℕ, δ j * (-Real.log (ρ j)) ≤ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ j :=
    fun j ↦ by
      dsimp only [δ, ρ]
      rw [Real.log_inv, neg_neg, div_mul_eq_mul_div, div_le_iff₀ (by linarith [hlogj_nn j])]
      have hnn : 0 ≤ (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ j := by positivity
      nlinarith [hlogj_nn j]
  have hneg_sum : Summable fun j : ℕ ↦ δ j * (-Real.log (ρ j)) :=
    Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (hδ_pos j).le
        (neg_nonneg.2 (Real.log_nonpos (by dsimp only [ρ]; positivity)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j])))))
      hneg_term_le (hgeom.mul_left (1 / 64))
  have htsum_neg_le : ∑' j : ℕ, δ j * (-Real.log (ρ j)) ≤ 1 / 32 := by
    have hle := hneg_sum.tsum_le_tsum hneg_term_le (hgeom.mul_left (1 / 64))
    rw [tsum_mul_left, htsum_half] at hle
    linarith
  have hσ_lower_cb : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 / 32 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z := fun z hz ↦ by
    have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have hge : ∀ j : ℕ, ρ j ≤ ‖z - circleApproxPt θ j‖ := fun j ↦ by
      have hrev := norm_sub_norm_le (circleApproxPt θ j) z
      rw [norm_sub_rev, norm_circleApproxPt] at hrev
      dsimp only [ρ]; linarith
    have hlow := le_logPotentialSeries_of_norm_sub_ge (a := circleApproxPt θ) (δ := δ) (z := z)
      (ρ := ρ) (fun j ↦ (hδ_pos j).le) (fun j ↦ by dsimp only [ρ]; positivity)
      (fun j ↦ inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      hneg_sum hge
    exact (EReal.coe_le_coe_iff.2 (by linarith)).trans hlow
  have hσ_abs : ∀ z ∈ closedBall (0 : ℂ) 1,
      ((-1 : ℝ) : EReal) < logPotentialSeries (circleApproxPt θ) δ z ∧
        logPotentialSeries (circleApproxPt θ) δ z < (1 : EReal) := fun z hz ↦ by
    refine ⟨(EReal.coe_lt_coe_iff.2 (by norm_num : (-1 : ℝ) < -1 / 32)).trans_le
      (hσ_lower_cb z hz), ?_⟩
    have hle := logPotentialSeries_le_of_norm_sub_le (a := circleApproxPt θ) (δ := δ) (z := z)
      (B := 3) (fun j ↦ (hδ_pos j).le) hδ_sum (by norm_num) fun j ↦ by
        have hz_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
        exact (norm_sub_le z (circleApproxPt θ j)).trans
          (by linarith [norm_circleApproxPt_le_two θ j])
    have hlog3 : (∑' j : ℕ, δ j) * Real.log 3 < 1 := by
      have hlog3_le : Real.log 3 ≤ 2 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have htsum_nn : 0 ≤ ∑' j : ℕ, δ j := tsum_nonneg fun j ↦ (hδ_pos j).le
      have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      nlinarith
    exact hle.trans_lt (by simpa only [EReal.coe_one] using EReal.coe_lt_coe_iff.2 hlog3)
  obtain ⟨w₀, hw₀⟩ := exists_norm_eq_in_tail hn (by norm_num : (0 : ℝ) ≤ 2)
  let W := EuclideanSpace ℂ (Fin (n - 1))
  let sublevel : Set (EuclideanSpace ℂ (Fin n)) :=
    {q | logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn q) +
      ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn q‖) +
      ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn q - w₀‖) +
      ((‖fstCoordCLM hn q‖ ^ 2 + ‖tailCoordsCLM hn q‖ ^ 2 : ℝ) : EReal) < (4 : EReal)}
  have hpoly_sub : prodToEuclideanCLE hn '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1) ⊆
      sublevel := by
    rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
    change logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn (prodToEuclideanCLE hn (z, w))) +
      ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn (prodToEuclideanCLE hn (z, w))‖) +
      ((1 / 2 : ℝ) : EReal) *
        ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn (prodToEuclideanCLE hn (z, w)) - w₀‖) +
      ((‖fstCoordCLM hn (prodToEuclideanCLE hn (z, w))‖ ^ 2 +
        ‖tailCoordsCLM hn (prodToEuclideanCLE hn (z, w))‖ ^ 2 : ℝ) : EReal) < (4 : EReal)
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE]
    have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    have hw_norm : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    have hsub_ge : 1 ≤ ‖w - w₀‖ := by
      have htri := norm_sub_norm_le w₀ w
      rw [norm_sub_rev, hw₀] at htri
      linarith
    have hsub_le : ‖w - w₀‖ ≤ 3 := (norm_sub_le w w₀).trans (by linarith [hw₀])
    have hsub_pos : 0 < ‖w - w₀‖ := by linarith
    have hlog_w_le : Real.log ‖w - w₀‖ ≤ 2 :=
      (Real.log_le_log hsub_pos hsub_le).trans
        (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
    have hlog_w_term :
        ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) ≤ (1 : EReal) := by
      rw [ENNReal.log_ofReal_of_pos hsub_pos, ← EReal.coe_mul]
      exact EReal.coe_le_coe_iff.2 (by linarith)
    have hlog_z_le : ENNReal.log (ENNReal.ofReal ‖z‖) ≤ (0 : EReal) := by
      rw [← ENNReal.log_one, ENNReal.log_le_log_iff]
      exact ENNReal.ofReal_le_one.2 hz_norm
    have hsq_le : ‖z‖ ^ 2 + ‖w‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg z, norm_nonneg w]
    have h12 : logPotentialSeries (circleApproxPt θ) δ z +
        ENNReal.log (ENNReal.ofReal ‖z‖) < (1 : EReal) :=
      ((add_le_add le_rfl hlog_z_le).trans_eq (add_zero _)).trans_lt (hσ_abs z hz).2
    have h123 : logPotentialSeries (circleApproxPt θ) δ z +
        ENNReal.log (ENNReal.ofReal ‖z‖) +
        ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) < (2 : EReal) := by
      have hlt1 : logPotentialSeries (circleApproxPt θ) δ z +
          ENNReal.log (ENNReal.ofReal ‖z‖) + ((1 : ℝ) : EReal) < (2 : EReal) := by
        have h' := (EReal.add_lt_add_iff_coe_right 1).2 h12
        exact h'.trans_eq (by
          rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
            show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_add]
          norm_num)
      exact (add_le_add le_rfl hlog_w_term).trans_lt hlt1
    have hlt2 : logPotentialSeries (circleApproxPt θ) δ z +
        ENNReal.log (ENNReal.ofReal ‖z‖) +
        ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖w - w₀‖) +
        ((2 : ℝ) : EReal) < (4 : EReal) := by
      have h' := (EReal.add_lt_add_iff_coe_right 2).2 h123
      exact h'.trans_eq (by
        rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
          show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_add]
        norm_num)
    exact (add_le_add le_rfl (EReal.coe_le_coe_iff.2 hsq_le)).trans_lt hlt2
  have hpoly_conn : prodToEuclideanCLE hn '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1) ⊆
      connectedComponentIn sublevel 0 := by
    have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ prodToEuclideanCLE hn ''
        (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1) :=
      ⟨(0, 0), ⟨mem_closedBall_self zero_le_one, mem_closedBall_self zero_le_one⟩, map_zero _⟩
    have hpre : IsPreconnected
        (prodToEuclideanCLE hn '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : W) 1)) :=
      ((convex_closedBall (0 : ℂ) 1).prod (convex_closedBall 0 1)).isPreconnected.image _
        (prodToEuclideanCLE hn).continuous.continuousOn
    exact hpre.subset_connectedComponentIn h0_mem hpoly_sub
  let z_p : ℂ := ((7 / 8 : ℝ) : ℂ)
  let p : EuclideanSpace ℂ (Fin n) := prodToEuclideanCLE hn (z_p, 0)
  have hz_p_norm : ‖z_p‖ = 7 / 8 := by
    dsimp only [z_p]; rw [Complex.norm_of_nonneg (by norm_num)]
  have hz_p_cb : z_p ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, hz_p_norm]; norm_num
  have hp_ω : p ∈ prodToEuclideanCLE hn ''
      ({z : ℂ | 1 / 2 < ‖z‖ ∧ ‖z‖ < 1} ×ˢ ball (0 : W) 1) :=
    ⟨(z_p, 0), ⟨⟨by linarith, by linarith⟩, mem_ball_self zero_lt_one⟩, rfl⟩
  have hp_Ω : p ∈ connectedComponentIn sublevel 0 :=
    hpoly_conn ⟨(z_p, 0), ⟨hz_p_cb, mem_closedBall_self zero_le_one⟩, rfl⟩
  have hp_pos : (0 : EReal) <
      max
        (logPotentialSeries (circleApproxPt θ) δ (fstCoordCLM hn p) +
          ENNReal.log (ENNReal.ofReal ‖fstCoordCLM hn p‖) +
          ((1 / 2 : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal ‖tailCoordsCLM hn p - w₀‖) +
          ((‖fstCoordCLM hn p‖ ^ 2 + (1 / 2 : ℝ) * ‖tailCoordsCLM hn p‖ ^ 2 : ℝ) : EReal))
        ((-2 : ℝ) : EReal) := by
    refine lt_max_of_lt_left ?_
    dsimp only [p]
    rw [fstCoordCLM_prodToEuclideanCLE, tailCoordsCLM_prodToEuclideanCLE, hz_p_norm,
      zero_sub, norm_neg, hw₀, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero,
      ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 7 / 8),
      ENNReal.log_ofReal_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog78 : (-1 / 7 : ℝ) ≤ Real.log (7 / 8 : ℝ) := by
      have h1 : Real.log (8 / 7 : ℝ) ≤ 8 / 7 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      rw [show (7 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num, Real.log_inv]
      linarith
    have hlog2_nn : 0 ≤ (1 / 2 : ℝ) * Real.log 2 :=
      mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    have hσ_lb : ((-1 / 32 : ℝ) : EReal) ≤ logPotentialSeries (circleApproxPt θ) δ z_p :=
      hσ_lower_cb z_p hz_p_cb
    have hreal_pos : (0 : ℝ) < (-1 / 32 : ℝ) + (-1 / 7 : ℝ) + 0 + (7 / 8) ^ 2 := by norm_num
    calc
      (0 : EReal) < (((-1 / 32 : ℝ) + (-1 / 7 : ℝ) + 0 + (7 / 8) ^ 2 : ℝ) : EReal) :=
        EReal.coe_pos.2 hreal_pos
      _ = ((-1 / 32 : ℝ) : EReal) + ((-1 / 7 : ℝ) : EReal) + (0 : EReal) +
            (((7 / 8 : ℝ) ^ 2 : ℝ) : EReal) := by
          rw [← EReal.coe_zero, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
      _ ≤ logPotentialSeries (circleApproxPt θ) δ z_p +
            ((Real.log (7 / 8) : ℝ) : EReal) +
            ((1 / 2 : ℝ) : EReal) * ((Real.log 2 : ℝ) : EReal) +
            (((7 / 8 : ℝ) ^ 2 : ℝ) : EReal) := by
          refine add_le_add (add_le_add (add_le_add hσ_lb (EReal.coe_le_coe_iff.2 hlog78)) ?_)
            le_rfl
          rw [← EReal.coe_mul]
          exact EReal.coe_le_coe_iff.2 hlog2_nn
  exact ⟨θ, δ, w₀, hθ_mem, hθ_dense, hδ_pos, hδ_sum, hσ_psh, hσ_abs, hw₀, p, hp_ω, hp_Ω, hp_pos⟩

end Sec2UnshiftedMax

/-! ### Erratum 3: Section 3 line 422 (L'Hôpital oscillation obstruction for smooth cutoffs) -/

section Sec3LHopitalOscillation

private noncomputable def oscGlue (p q : Polynomial ℝ) (x : ℝ) : ℝ :=
  (p.eval x⁻¹ * Real.sin (3 * x⁻¹) + q.eval x⁻¹ * Real.cos (3 * x⁻¹)) * expNegInvGlue x

private lemma oscGlue_zero_of_nonpos (p q : Polynomial ℝ) {x : ℝ} (hx : x ≤ 0) :
    oscGlue p q x = 0 := by
  simp [oscGlue, expNegInvGlue.zero_of_nonpos hx]

private lemma oscGlue_tendsto_zero (p q : Polynomial ℝ) :
    Tendsto (oscGlue p q) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hle : ∀ x : ℝ, ‖oscGlue p q x‖ ≤
      |p.eval x⁻¹ * expNegInvGlue x| + |q.eval x⁻¹ * expNegInvGlue x| := fun x ↦ by
    rw [oscGlue, Real.norm_eq_abs]
    calc
      |(p.eval x⁻¹ * Real.sin (3 * x⁻¹) + q.eval x⁻¹ * Real.cos (3 * x⁻¹)) * expNegInvGlue x|
          = |p.eval x⁻¹ * expNegInvGlue x * Real.sin (3 * x⁻¹) +
              q.eval x⁻¹ * expNegInvGlue x * Real.cos (3 * x⁻¹)| := by
            congr 1; ring
      _ ≤ |p.eval x⁻¹ * expNegInvGlue x * Real.sin (3 * x⁻¹)| +
            |q.eval x⁻¹ * expNegInvGlue x * Real.cos (3 * x⁻¹)| := abs_add_le _ _
      _ = |p.eval x⁻¹ * expNegInvGlue x| * |Real.sin (3 * x⁻¹)| +
            |q.eval x⁻¹ * expNegInvGlue x| * |Real.cos (3 * x⁻¹)| := by
            simp only [abs_mul]
      _ ≤ |p.eval x⁻¹ * expNegInvGlue x| * 1 + |q.eval x⁻¹ * expNegInvGlue x| * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_cos_le_one _
      _ = |p.eval x⁻¹ * expNegInvGlue x| + |q.eval x⁻¹ * expNegInvGlue x| := by ring
  have htend : Tendsto (fun x : ℝ ↦ |p.eval x⁻¹ * expNegInvGlue x| + |q.eval x⁻¹ * expNegInvGlue x|)
      (𝓝 0) (𝓝 0) := by
    have hp := tendsto_zero_iff_norm_tendsto_zero.1
        (expNegInvGlue.tendsto_polynomial_inv_mul_zero p)
    have hq := tendsto_zero_iff_norm_tendsto_zero.1
        (expNegInvGlue.tendsto_polynomial_inv_mul_zero q)
    simpa [Real.norm_eq_abs] using hp.add hq
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle htend

private lemma hasDerivAt_oscGlue (p q : Polynomial ℝ) (x : ℝ) :
    HasDerivAt (oscGlue p q)
      (oscGlue
        (Polynomial.X ^ 2 * (p - Polynomial.derivative p + Polynomial.C 3 * q))
        (Polynomial.X ^ 2 * (q - Polynomial.derivative q - Polynomial.C 3 * p))
        x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [oscGlue_zero_of_nonpos _ _ hx.le]
    refine (hasDerivAt_const x 0).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact oscGlue_zero_of_nonpos _ _ hy.le
  · rw [oscGlue_zero_of_nonpos _ _ le_rfl, hasDerivAt_iff_tendsto_slope]
    refine ((oscGlue_tendsto_zero (Polynomial.X * p) (Polynomial.X * q)).mono_left
      inf_le_left).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp only [slope_def_field, sub_zero, oscGlue, Polynomial.eval_mul, Polynomial.eval_X,
      inv_zero, expNegInvGlue.zero_of_nonpos le_rfl, mul_zero]
    field_simp [hy]
  · have hp := (p.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne')
    have hq := (q.hasDerivAt x⁻¹).comp x (hasDerivAt_inv hx.ne')
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin (3 * y⁻¹))
        (Real.cos (3 * x⁻¹) * (3 * -(x ^ 2)⁻¹)) x :=
      ((hasDerivAt_inv hx.ne').const_mul 3).sin
    have hcos : HasDerivAt (fun y : ℝ ↦ Real.cos (3 * y⁻¹))
        (-Real.sin (3 * x⁻¹) * (3 * -(x ^ 2)⁻¹)) x := by
      simpa [neg_mul] using ((hasDerivAt_inv hx.ne').const_mul 3).cos
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-y⁻¹))
        (Real.exp (-x⁻¹) * -1 * -(x ^ 2)⁻¹) x :=
      ((hasDerivAt_neg x⁻¹).exp).comp x (hasDerivAt_inv hx.ne')
    have hprod := ((hp.mul hsin).add (hq.mul hcos)).mul hexp
    refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hx] with y (hy : 0 < y)
      simp [oscGlue, expNegInvGlue, not_le.2 hy]
    · simp only [oscGlue, expNegInvGlue, not_le.2 hx, ↓reduceIte, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add,
        Polynomial.eval_C, Pi.add_apply, Pi.mul_apply, Function.comp_apply, inv_pow]
      ring

private lemma differentiable_oscGlue (p q : Polynomial ℝ) :
    Differentiable ℝ (oscGlue p q) := fun x ↦
  (hasDerivAt_oscGlue p q x).differentiableAt

private lemma contDiff_oscGlue {m : ℕ∞} (p q : Polynomial ℝ) :
    ContDiff ℝ m (oscGlue p q) := by
  apply contDiff_all_iff_nat.2 (fun k ↦ ?_) m
  induction k generalizing p q with
  | zero => exact contDiff_zero.2 (differentiable_oscGlue p q).continuous
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = k + 1 from rfl]
    refine contDiff_succ_iff_deriv.2 ⟨differentiable_oscGlue p q, by simp, ?_⟩
    have hdeq : deriv (oscGlue p q) =
        oscGlue
          (Polynomial.X ^ 2 * (p - Polynomial.derivative p + Polynomial.C 3 * q))
          (Polynomial.X ^ 2 * (q - Polynomial.derivative q - Polynomial.C 3 * p)) :=
      funext fun x ↦ (hasDerivAt_oscGlue p q x).deriv
    rw [hdeq]
    exact ih _ _

/-- Genuine-carrier counterexample for Section 3, line 422: there exists a `C^∞` cutoff
`lam : ℝ → ℝ` on `[0, ∞)` satisfying every hypothesis of the Section 3 Lemma (`lam t ∈ [0, 1]`,
`{t ≥ 0 | 0 < lam t} = [0, 1)`, `lam ≡ 1` near `0`), yet for every `a < 1`, `deriv lam` takes both
strictly positive and strictly negative values and vanishes on `Ioo a 1` (so L'Hôpital's
nonvanishing-denominator condition `∀ t ∈ Ioo a 1, deriv lam t ≠ 0` fails on every left
neighborhood of `1`). -/
theorem errata_sec3_lhopital_oscillation_counterexample :
    ∃ lam : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) lam (Ici 0) ∧
      (∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1) ∧
      (∀ a < (1 : ℝ),
        (∃ t ∈ Ioo a 1, 0 < deriv lam t) ∧
        (∃ t ∈ Ioo a 1, deriv lam t < 0) ∧
        (∃ t ∈ Ioo a 1, deriv lam t = 0)) ∧
      (¬ ∃ a < (1 : ℝ), ∀ t ∈ Ioo a 1, deriv lam t ≠ 0) ∧
      (¬ ∀ᶠ t in 𝓝[<] (1 : ℝ), deriv lam t ≠ 0) := by
  let f : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * (2 * expNegInvGlue (1 - t) + oscGlue 1 0 (1 - t))
  let chi : ℝ → ℝ := fun t ↦ Real.smoothTransition (2 - 4 * t)
  let lam : ℝ → ℝ := fun t ↦ chi t + (1 - chi t) * f t
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hsub : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ 1 - t) := contDiff_const.sub contDiff_id
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ expNegInvGlue (1 - t)) :=
      expNegInvGlue.contDiff.comp hsub
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ oscGlue 1 0 (1 - t)) :=
      (contDiff_oscGlue 1 0).comp hsub
    exact ((contDiff_const.mul h1).add h2).const_smul (1 / 4 : ℝ)
  have hchi_smooth : ContDiff ℝ (⊤ : ℕ∞) chi :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  have hlam_smooth : ContDiff ℝ (⊤ : ℕ∞) lam :=
    hchi_smooth.add ((contDiff_const.sub hchi_smooth).mul hf_smooth)
  have hf_eq : ∀ t : ℝ, f t =
      (1 / 4 : ℝ) * (2 + Real.sin (3 * (1 - t)⁻¹)) * expNegInvGlue (1 - t) := fun t ↦ by
    dsimp only [f, oscGlue]
    simp only [Polynomial.eval_one, Polynomial.eval_zero, one_mul, zero_mul, add_zero]
    ring
  have hexp_le_one : ∀ x : ℝ, expNegInvGlue x ≤ 1 := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · rw [expNegInvGlue.zero_of_nonpos hx]; exact zero_le_one
    · simp only [expNegInvGlue, not_le.2 hx, ↓reduceIte, Real.exp_le_one_iff]
      linarith [inv_pos.2 hx]
  have hf_bounds : ∀ t : ℝ, f t ∈ Icc (0 : ℝ) 1 := fun t ↦ by
    rw [hf_eq]
    have hexp_nn : 0 ≤ expNegInvGlue (1 - t) := expNegInvGlue.nonneg _
    have hsin := Real.sin_mem_Icc (3 * (1 - t)⁻¹)
    refine ⟨?_, ?_⟩
    · refine mul_nonneg (mul_nonneg (by norm_num) ?_) hexp_nn
      linarith [hsin.1]
    · calc
        (1 / 4 : ℝ) * (2 + Real.sin (3 * (1 - t)⁻¹)) * expNegInvGlue (1 - t)
            ≤ (1 / 4 : ℝ) * (2 + 1) * 1 := by
              gcongr
              · linarith [hsin.2]
              · exact hexp_le_one _
        _ ≤ 1 := by norm_num
  have hf_pos_of_lt_one : ∀ {t : ℝ}, t < 1 → 0 < f t := fun {t} ht ↦ by
    rw [hf_eq]
    have hexp_pos : 0 < expNegInvGlue (1 - t) := expNegInvGlue.pos_of_pos (sub_pos.2 ht)
    have hsin := Real.sin_mem_Icc (3 * (1 - t)⁻¹)
    exact mul_pos (mul_pos (by norm_num) (by linarith [hsin.1])) hexp_pos
  have hf_zero_of_one_le : ∀ {t : ℝ}, 1 ≤ t → f t = 0 := fun {t} ht ↦ by
    rw [hf_eq, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 ht), mul_zero]
  have hlam_range : ∀ t ∈ Ici (0 : ℝ), lam t ∈ Icc (0 : ℝ) 1 := fun t _ ↦ by
    dsimp only [lam]
    have hchi_nn : 0 ≤ chi t := Real.smoothTransition.nonneg _
    have hchi_le : chi t ≤ 1 := Real.smoothTransition.le_one _
    have hf_mem := hf_bounds t
    refine ⟨add_nonneg hchi_nn (mul_nonneg (sub_nonneg.2 hchi_le) hf_mem.1), ?_⟩
    calc
      chi t + (1 - chi t) * f t ≤ chi t + (1 - chi t) * 1 := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left hf_mem.2 (sub_nonneg.2 hchi_le))
      _ = 1 := by ring
  have hlam_pos : ∀ t ∈ Ici (0 : ℝ), 0 < lam t ↔ t < 1 := fun t _ ↦ by
    constructor
    · intro hpos
      by_contra! hge
      have hchi0 : chi t = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      have hf0 : f t = 0 := hf_zero_of_one_le hge
      dsimp only [lam] at hpos
      rw [hchi0, hf0] at hpos
      linarith
    · intro hlt
      have hf_p : 0 < f t := hf_pos_of_lt_one hlt
      have hchi_nn : 0 ≤ chi t := Real.smoothTransition.nonneg _
      have hchi_le : chi t ≤ 1 := Real.smoothTransition.le_one _
      dsimp only [lam]
      rcases eq_or_lt_of_le hchi_le with hchi1 | hchi_lt
      · rw [hchi1]; norm_num
      · exact add_pos_of_nonneg_of_pos hchi_nn (mul_pos (sub_pos.2 hchi_lt) hf_p)
  have hlam_one_near_zero : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Ico (0 : ℝ) δ, lam t = 1 := by
    refine ⟨1 / 4, by norm_num, fun t ht ↦ ?_⟩
    have hchi1 : chi t = 1 := Real.smoothTransition.one_of_one_le (by linarith [ht.2])
    dsimp only [lam]
    rw [hchi1]; ring
  have hf_deriv : ∀ {t : ℝ}, t < 1 →
      HasDerivAt f
        (-(1 / 4 : ℝ) * ((1 - t) ^ 2)⁻¹ *
          (2 + Real.sin (3 * (1 - t)⁻¹) - 3 * Real.cos (3 * (1 - t)⁻¹)) *
          expNegInvGlue (1 - t)) t := fun {t} ht ↦ by
    have hsub_pos : 0 < 1 - t := sub_pos.2 ht
    have h_inner : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      rw [zero_sub] at h
      exact h
    have h1 := (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 - t)).comp t h_inner
    have h2 := (hasDerivAt_oscGlue 1 0 (1 - t)).comp t h_inner
    have hcomb := ((h1.const_mul (2 : ℝ)).add h2).const_mul (1 / 4 : ℝ)
    have hcomb' : HasDerivAt f
        ((1 / 4 : ℝ) *
          (2 * ((Polynomial.X ^ 2 * (1 - Polynomial.derivative (R := ℝ) 1)).eval (1 - t)⁻¹ *
              expNegInvGlue (1 - t) * -1) +
            oscGlue (Polynomial.X ^ 2 * (1 - Polynomial.derivative 1 + Polynomial.C 3 * 0))
              (Polynomial.X ^ 2 * (0 - Polynomial.derivative 0 - Polynomial.C 3 * 1))
              (1 - t) * -1)) t := by
      refine hcomb.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      dsimp only [f, Function.comp_apply]
      simp [Polynomial.eval_one]
    refine hcomb'.congr_deriv ?_
    simp only [oscGlue, expNegInvGlue, not_le.2 hsub_pos, ↓reduceIte, Polynomial.eval_one,
      Polynomial.eval_zero, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.derivative_one, Polynomial.derivative_zero, inv_pow]
    ring
  have hlam_deriv_gt_half : ∀ {t : ℝ}, 1 / 2 < t → t < 1 →
      deriv lam t = -(1 / 4 : ℝ) * ((1 - t) ^ 2)⁻¹ *
        (2 + Real.sin (3 * (1 - t)⁻¹) - 3 * Real.cos (3 * (1 - t)⁻¹)) *
        expNegInvGlue (1 - t) := fun {t} ht_half ht_one ↦ by
    have heq : lam =ᶠ[𝓝 t] f := by
      filter_upwards [Ioi_mem_nhds ht_half] with s (hs : 1 / 2 < s)
      have hchi0 : chi s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
      dsimp only [lam]
      rw [hchi0]; ring
    rw [heq.deriv_eq]
    exact (hf_deriv ht_one).deriv
  have hderiv_cont : Continuous (deriv lam) :=
    (hlam_smooth.of_le (by exact_mod_cast le_top :
      ((1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).continuous_deriv le_rfl
  have hosc : ∀ a < (1 : ℝ),
      (∃ t ∈ Ioo a 1, 0 < deriv lam t) ∧
      (∃ t ∈ Ioo a 1, deriv lam t < 0) ∧
      (∃ t ∈ Ioo a 1, deriv lam t = 0) := by
    intro a ha
    let b : ℝ := max a (1 / 2)
    have hb_lt : b < 1 := max_lt ha (by norm_num)
    have hb_pos : 0 < 1 - b := sub_pos.2 hb_lt
    obtain ⟨k, hk⟩ := exists_nat_gt (3 / ((1 - b) * (2 * Real.pi)))
    have hk_bound : 3 / ((1 - b) * (2 * Real.pi)) < ((k + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have hk2_bound : 3 < (1 - b) * ((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi) := by
      have hden_pos : 0 < (1 - b) * (2 * Real.pi) := mul_pos hb_pos Real.two_pi_pos
      have := (div_lt_iff₀ hden_pos).1 hk_bound
      linarith
    let u₁ : ℝ := 3 / ((2 * ((k + 1 : ℕ) : ℝ)) * Real.pi)
    let u₂ : ℝ := 3 / ((2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi)
    have hu₁_pos : 0 < u₁ := by dsimp only [u₁]; positivity
    have hu₂_pos : 0 < u₂ := by dsimp only [u₂]; positivity
    have hu₂_lt_u₁ : u₂ < u₁ := by
      dsimp only [u₁, u₂]
      exact div_lt_div_of_pos_left (by norm_num) (by positivity)
        (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos)
    have hu₁_lt : u₁ < 1 - b := by
      dsimp only [u₁]
      rw [div_lt_iff₀ (by positivity)]
      linarith
    have hu₂_lt : u₂ < 1 - b := hu₂_lt_u₁.trans hu₁_lt
    let t₁ : ℝ := 1 - u₁
    let t₂ : ℝ := 1 - u₂
    have ht₁_mem : t₁ ∈ Ioo a 1 :=
      ⟨lt_of_le_of_lt (le_max_left a (1 / 2)) (by dsimp only [t₁]; linarith),
        by dsimp only [t₁]; linarith⟩
    have ht₂_mem : t₂ ∈ Ioo a 1 :=
      ⟨lt_of_le_of_lt (le_max_left a (1 / 2)) (by dsimp only [t₂]; linarith),
        by dsimp only [t₂]; linarith⟩
    have ht₁_half : 1 / 2 < t₁ :=
      lt_of_le_of_lt (le_max_right a (1 / 2)) (by dsimp only [t₁]; linarith)
    have ht₂_half : 1 / 2 < t₂ :=
      lt_of_le_of_lt (le_max_right a (1 / 2)) (by dsimp only [t₂]; linarith)
    have ht₁_lt_t₂ : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith
    have hθ₁ : 3 * (1 - t₁)⁻¹ = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      have h1 : 1 - t₁ = u₁ := by dsimp only [t₁]; ring
      rw [h1]
      dsimp only [u₁]
      field_simp [Real.pi_ne_zero]
    have hθ₂ : 3 * (1 - t₂)⁻¹ = ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi := by
      have h1 : 1 - t₂ = u₂ := by dsimp only [t₂]; ring
      rw [h1]
      dsimp only [u₂]
      field_simp [Real.pi_ne_zero]
    have hd₁_pos : 0 < deriv lam t₁ := by
      rw [hlam_deriv_gt_half ht₁_half ht₁_mem.2, hθ₁]
      have hsin : Real.sin (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
          push_cast; ring]
        exact Real.sin_nat_mul_pi (2 * (k + 1))
      have hcos : Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi)) = 1 :=
        Real.cos_nat_mul_two_pi (k + 1)
      rw [hsin, hcos]
      have hexp := expNegInvGlue.pos_of_pos (sub_pos.2 ht₁_mem.2)
      have hinv : 0 < ((1 - t₁) ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos (sub_pos.2 ht₁_mem.2))
      nlinarith
    have hd₂_neg : deriv lam t₂ < 0 := by
      rw [hlam_deriv_gt_half ht₂_half ht₂_mem.2, hθ₂]
      have hsin : Real.sin (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi) = 0 := by
        rw [Real.sin_add_pi,
          show ((k + 1 : ℕ) : ℝ) * (2 * Real.pi) = ((2 * (k + 1) : ℕ) : ℝ) * Real.pi by
            push_cast; ring,
          Real.sin_nat_mul_pi, neg_zero]
      have hcos : Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi) + Real.pi) = -1 :=
        Real.cos_nat_mul_two_pi_add_pi (k + 1)
      rw [hsin, hcos]
      have hexp := expNegInvGlue.pos_of_pos (sub_pos.2 ht₂_mem.2)
      have hinv : 0 < ((1 - t₂) ^ 2)⁻¹ := inv_pos.2 (sq_pos_of_pos (sub_pos.2 ht₂_mem.2))
      nlinarith
    have hzero : ∃ t ∈ Ioo a 1, deriv lam t = 0 := by
      have hivt := intermediate_value_Icc' ht₁_lt_t₂.le hderiv_cont.continuousOn
      have h0_mem : (0 : ℝ) ∈ Icc (deriv lam t₂) (deriv lam t₁) :=
        ⟨hd₂_neg.le, hd₁_pos.le⟩
      obtain ⟨t₃, ht₃_mem, ht₃_eq⟩ := hivt h0_mem
      exact ⟨t₃, ⟨ht₁_mem.1.trans_le ht₃_mem.1, ht₃_mem.2.trans_lt ht₂_mem.2⟩, ht₃_eq⟩
    exact ⟨⟨t₁, ht₁_mem, hd₁_pos⟩, ⟨t₂, ht₂_mem, hd₂_neg⟩, hzero⟩
  refine ⟨lam, hlam_smooth.contDiffOn, hlam_range, hlam_pos, hlam_one_near_zero, hosc, ?_, ?_⟩
  · rintro ⟨a, ha, hne⟩
    obtain ⟨_, _, ⟨t, ht, h0⟩⟩ := hosc a ha
    exact hne t ht h0
  · intro hev
    obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
    obtain ⟨_, _, ⟨t, ht, h0⟩⟩ := hosc a ha
    exact hsub ht h0

end Sec3LHopitalOscillation

end Papers.arxiv_2104_14448
