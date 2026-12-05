module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yacov Satin, Rostislav Razumchik, Alexander
   Zeifman, Ivan Kovalev, "Upper bound on the rate of convergence and truncation bound for
   nonhomogeneous birth and death processes on $\mathbb{Z}$", arXiv:2110.02191,
   https://arxiv.org/abs/2110.02191. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_02191.Convergence
public import Papers.arxiv_2110_02191.Truncation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic

/-!
# Section 4, Example 2: Double-Ended Queueing System

Formalizes Example 2 from Section 4 of Satin, Razumchik, Zeifman, and Kovalev,
*Upper bound on the rate of convergence and truncation bound for non-homogeneous birth and death
processes on $\mathbb{Z}$* (`srzk_2021_10_15.tex:1410-1485`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.ex2GeneralBDP`, `Papers.arxiv_2110_02191.ex2Weights`:
  general double-ended queue birth-and-death parameters matching `A(t)`
  (`srzk_2021_10_15.tex:1432-1443`) and asymmetric geometric weights.
* `Papers.arxiv_2110_02191.ex2Weights_betaStarStarTerm_lt_negOne`,
  `Papers.arxiv_2110_02191.ex2Weights_betaStarStarTerm_negOne`,
  `Papers.arxiv_2110_02191.ex2Weights_betaStarStarTerm_posOne`,
  `Papers.arxiv_2110_02191.ex2Weights_betaStarStarTerm_gt_posOne`:
  closed-form `\eqref{2112}` expressions for $\beta^{**}_k(t)$ in all four cases.
* `Papers.arxiv_2110_02191.ex2BDP`, `Papers.arxiv_2110_02191.ex2_betaStarStar_ge`,
  `Papers.arxiv_2110_02191.ex2_weakErgodicity`,
  `Papers.arxiv_2110_02191.ex2_convergence`: concrete periodic parameters
  $\lambda(t) = 2 + \sin(2\pi t)/4$, $\mu_1(t) = 1 + \sin(2\pi t)/8$,
  $\mu_2(t) = 4 + \cos(2\pi t)/4$, yielding $\beta^{**} = 3/32 = 0.09375$ and $M = 1$.
* `Papers.arxiv_2110_02191.ex2_trunc_betaStar_ge`,
  `Papers.arxiv_2110_02191.ex2_trunc_weighted_bound`,
  `Papers.arxiv_2110_02191.ex2_trunc_prob_bound`,
  `Papers.arxiv_2110_02191.ex2_trunc_mean_bound`: truncation on `[-150, 150]` with
  $d^* = \sqrt{2}$, $c^* = 2$, $\beta^* = 3/32$, $M^* = 1$, establishing weighted, $\ell^1$, and
  mean truncation bounds $\le 10^{-7}$.
* `Papers.arxiv_2110_02191.ex2_delta_lt_one_erratum`: witness that the printed `δ < 1`
  condition (`srzk_2021_10_15.tex:1450`) yields negative $\beta^{**}_k(t)$ and
  $\beta^{**}(t) < 0$ for $\delta = 7/8$.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_02191

/-! ### Section 1: General Example 2 construction and `\eqref{2112}` formulas -/

section GeneralExampleTwo

/-- General double-ended queueing birth-and-death process (`srzk_2021_10_15.tex:1410-1443`) with
constant-in-state arrival rate `lam t` and piecewise taxi rate `mu1 t` (`i ≤ 0`) vs. `mu2 t`
(`0 < i`). -/
def ex2GeneralBDP (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (hlam_nn : ∀ t ≥ 0, 0 ≤ lam t) (hmu1_nn : ∀ t ≥ 0, 0 ≤ mu1 t)
    (hmu2_nn : ∀ t ≥ 0, 0 ≤ mu2 t) (hlam_bar : ∀ t ≥ 0, lam t ≤ lamBar)
    (hmu1_bar : ∀ t ≥ 0, mu1 t ≤ mu1Bar) (hmu2_bar : ∀ t ≥ 0, mu2 t ≤ mu2Bar)
    (hlam_delta : lamBar ≤ delta) (hmu1_delta : mu1Bar ≤ delta)
    (hmu2_delta : mu2Bar ≤ delta) (hdelta_nn : 0 ≤ delta)
    (hlam_cont : ContinuousOn lam (Ici 0)) (hmu1_cont : ContinuousOn mu1 (Ici 0))
    (hmu2_cont : ContinuousOn mu2 (Ici 0)) : BilateralBDP :=
  BilateralBDP.ofContinuous
    (fun t _ ↦ lam t)
    (fun t i ↦ if i ≤ 0 then mu1 t else mu2 t)
    (fun _ ↦ lamBar)
    (fun i ↦ if i ≤ 0 then mu1Bar else mu2Bar)
    delta
    (fun t ht _ ↦ hlam_nn t ht)
    (fun t ht i ↦ by split_ifs; exacts [hmu1_nn t ht, hmu2_nn t ht])
    (fun t ht _ ↦ hlam_bar t ht)
    (fun t ht i ↦ by split_ifs; exacts [hmu1_bar t ht, hmu2_bar t ht])
    (fun _ ↦ hlam_delta)
    (fun i ↦ by split_ifs; exacts [hmu1_delta, hmu2_delta])
    hdelta_nn
    (fun _ ↦ hlam_cont)
    (fun i ↦ by
      by_cases hi : i ≤ 0 <;> simp only [hi, ↓reduceIte]
      · exact hmu1_cont
      · exact hmu2_cont)

/-- Birth rate evaluation of `ex2GeneralBDP`. -/
@[simp, grind =]
theorem ex2GeneralBDP_lam (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (t : ℝ) (i : ℤ) :
    (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).lam t i = lam t := by
  dsimp only [ex2GeneralBDP]
  rw [BilateralBDP.ofContinuous_lam]

/-- Death rate evaluation of `ex2GeneralBDP`. -/
@[simp, grind =]
theorem ex2GeneralBDP_mu (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (t : ℝ) (i : ℤ) :
    (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).mu t i = if i ≤ 0 then mu1 t else mu2 t := by
  dsimp only [ex2GeneralBDP]
  rw [BilateralBDP.ofContinuous_mu]

/-- Uniform birth-rate bound of `ex2GeneralBDP`. -/
@[simp, grind =]
theorem ex2GeneralBDP_lamBar (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (i : ℤ) :
    (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).lamBar i = lamBar := by
  dsimp only [ex2GeneralBDP]
  rw [BilateralBDP.ofContinuous_lamBar]

/-- Uniform death-rate bound of `ex2GeneralBDP`. -/
@[simp, grind =]
theorem ex2GeneralBDP_muBar (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (i : ℤ) :
    (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).muBar i =
      if i ≤ 0 then mu1Bar else mu2Bar := by
  dsimp only [ex2GeneralBDP]
  rw [BilateralBDP.ofContinuous_muBar]

/-- Global intensity bound `delta` of `ex2GeneralBDP`. -/
@[simp, grind =]
theorem ex2GeneralBDP_delta (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) :
    (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13).delta = delta := by
  dsimp only [ex2GeneralBDP]
  rw [BilateralBDP.ofContinuous_delta]

/-- Verifies that `generatorEntry` of `ex2GeneralBDP` reproduces the transposed intensity matrix
`A(t)` (`srzk_2021_10_15.tex:1432-1443`). -/
theorem ex2GeneralBDP_generatorEntry (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (t : ℝ) (i j : ℤ) :
    generatorEntry (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) t i j =
      let mu := if j ≤ 0 then mu1 t else mu2 t
      if i = j then -(lam t + mu)
      else if i = j + 1 then lam t
      else if i = j - 1 then mu
      else 0 := by
  rw [generatorEntry_apply, ex2GeneralBDP_lam, ex2GeneralBDP_mu]

/-- Asymmetric geometric weight sequence for Example 2 (`srzk_2021_10_15.tex:1450`):
`d_k = δ^{k-1}` (`k ≥ 1`) and `d_{-k} = c * δ^{k-1}` (`k ≥ 1`). -/
def ex2Weights (c δ : ℝ) (k : IntNonzero) : ℝ :=
  (if k.1 < 0 then c else 1) * δ ^ (k.1.natAbs - 1)

/-- Function-level unfolding of `ex2Weights`. -/
theorem ex2Weights_def (c δ : ℝ) :
    ex2Weights c δ = fun k : IntNonzero ↦ (if k.1 < 0 then c else 1) * δ ^ (k.1.natAbs - 1) := by
  rfl

/-- Coordinate evaluation of `ex2Weights`. -/
@[simp, grind =]
theorem ex2Weights_apply (c δ : ℝ) (k : IntNonzero) :
    ex2Weights c δ k = (if k.1 < 0 then c else 1) * δ ^ (k.1.natAbs - 1) := by
  rfl

/-- Value of `ex2Weights` at `k = 1`. -/
theorem ex2Weights_posOne (c δ : ℝ) : ex2Weights c δ posOne = 1 := by
  rw [ex2Weights_apply, posOne_val]
  norm_num

/-- Value of `ex2Weights` at `k = -1`. -/
theorem ex2Weights_negOne (c δ : ℝ) : ex2Weights c δ negOne = c := by
  rw [ex2Weights_apply, negOne_val]
  norm_num

/-- Strict positivity of `ex2Weights c δ` for `0 < c` and `0 < δ`. -/
theorem ex2Weights_pos {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (k : IntNonzero) :
    0 < ex2Weights c δ k := by
  rw [ex2Weights_apply]
  refine mul_pos ?_ (pow_pos hδ _)
  split_ifs
  · exact hc
  · exact zero_lt_one

/-- Lower bound `1 ≤ ex2Weights c δ k` for `1 ≤ c` and `1 ≤ δ`. -/
theorem ex2Weights_ge_one {c δ : ℝ} (hc : 1 ≤ c) (hδ : 1 ≤ δ) (k : IntNonzero) :
    1 ≤ ex2Weights c δ k := by
  rw [ex2Weights_apply]
  refine one_le_mul_of_one_le_of_one_le ?_ (one_le_pow₀ hδ)
  split_ifs
  · exact hc
  · exact le_rfl

/-- Infimum `⨅ k, ex2Weights c δ k = 1` for `1 ≤ c` and `1 ≤ δ`. -/
theorem iInf_ex2Weights {c δ : ℝ} (hc : 1 ≤ c) (hδ : 1 ≤ δ) :
    ⨅ k : IntNonzero, ex2Weights c δ k = 1 := by
  have : Nonempty IntNonzero := nonempty_intNonzero
  have hbdd : BddBelow (Set.range (ex2Weights c δ)) :=
    ⟨1, Set.forall_mem_range.2 (ex2Weights_ge_one hc hδ)⟩
  exact le_antisymm ((ciInf_le hbdd posOne).trans_eq (ex2Weights_posOne c δ))
    (le_ciInf (ex2Weights_ge_one hc hδ))

private lemma ex2Weights_ratio_neg_up {c δ : ℝ} (hc : c ≠ 0) (hδ : δ ≠ 0) {k : IntNonzero}
    (hk : k.1 < -1) :
    ex2Weights c δ ⟨k.1 + 1, by omega⟩ / ex2Weights c δ k = 1 / δ := by
  rw [ex2Weights_apply, ex2Weights_apply,
    ite_eq_left (by omega : k.1 + 1 < 0), ite_eq_left (by omega : k.1 < 0)]
  have hnat : k.1.natAbs - 1 = (k.1 + 1).natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  field_simp [hc, hδ]

private lemma ex2Weights_ratio_neg_down {c δ : ℝ} (hc : c ≠ 0) {k : IntNonzero} (hk : k.1 < 0) :
    ex2Weights c δ ⟨k.1 - 1, by omega⟩ / ex2Weights c δ k = δ := by
  rw [ex2Weights_apply, ex2Weights_apply,
    ite_eq_left (by omega : k.1 - 1 < 0), ite_eq_left hk]
  have hnat : (k.1 - 1).natAbs - 1 = k.1.natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hpos : k.1.natAbs - 1 = 0 ∨ 0 < k.1.natAbs - 1 := Nat.eq_zero_or_pos _
    rcases hpos with h0 | hgt
    · rw [h0]; simp
    · simp [Nat.ne_of_gt hgt]
  · field_simp [hc, hδ0]

private lemma ex2Weights_ratio_pos_up {c δ : ℝ} {k : IntNonzero} (hk : 0 < k.1) :
    ex2Weights c δ ⟨k.1 + 1, by omega⟩ / ex2Weights c δ k = δ := by
  rw [ex2Weights_apply, ex2Weights_apply,
    ite_eq_right (by omega : ¬ k.1 + 1 < 0), ite_eq_right (by omega : ¬ k.1 < 0)]
  have hnat : (k.1 + 1).natAbs - 1 = k.1.natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hpos : k.1.natAbs - 1 = 0 ∨ 0 < k.1.natAbs - 1 := Nat.eq_zero_or_pos _
    rcases hpos with h0 | hgt
    · rw [h0]; simp
    · simp [Nat.ne_of_gt hgt]
  · field_simp [hδ0]

private lemma ex2Weights_ratio_pos_down {c δ : ℝ} (hδ : δ ≠ 0) {k : IntNonzero} (hk : 1 < k.1) :
    ex2Weights c δ ⟨k.1 - 1, by omega⟩ / ex2Weights c δ k = 1 / δ := by
  rw [ex2Weights_apply, ex2Weights_apply,
    ite_eq_right (by omega : ¬ k.1 - 1 < 0), ite_eq_right (by omega : ¬ k.1 < 0)]
  have hnat : k.1.natAbs - 1 = (k.1 - 1).natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  field_simp [hδ]

/-- Case `k < -1` of `\eqref{2112}` for Example 2 (`srzk_2021_10_15.tex:1454`). -/
theorem ex2Weights_betaStarStarTerm_lt_negOne (lam mu1 mu2 : ℝ → ℝ)
    (lamBar mu1Bar mu2Bar delta : ℝ) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    {c δ : ℝ} (hc : c ≠ 0) (hδ : δ ≠ 0) (t : ℝ) {k : IntNonzero} (hk : k.1 < -1) :
    betaStarStarTerm (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (ex2Weights c δ) t k =
      (1 / δ - 1) * (δ * mu1 t - lam t) := by
  rw [betaStarStarTerm_lt_negOne _ _ _ hk, ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ite_eq_left (by omega : k.1 + 1 ≤ 0), ite_eq_left (by omega : k.1 ≤ 0),
    ex2Weights_ratio_neg_up hc hδ hk, ex2Weights_ratio_neg_down hc (by omega : k.1 < 0)]
  field_simp [hδ]
  ring

/-- Case `k = -1` of `\eqref{2112}` for Example 2 (`srzk_2021_10_15.tex:1455`). -/
theorem ex2Weights_betaStarStarTerm_negOne (lam mu1 mu2 : ℝ → ℝ)
    (lamBar mu1Bar mu2Bar delta : ℝ) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    {c : ℝ} (hc : c ≠ 0) (δ t : ℝ) :
    betaStarStarTerm (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (ex2Weights c δ) t negOne =
      (1 - δ) * mu1 t + (1 - 1 / c) * lam t := by
  rw [betaStarStarTerm_negOne, ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ite_eq_left (by decide : (0 : ℤ) ≤ 0), ite_eq_left (by decide : (-1 : ℤ) ≤ 0),
    ex2Weights_posOne, ex2Weights_negOne, ex2Weights_apply]
  dsimp only
  norm_num
  field_simp [hc]
  ring

/-- Case `k = 1` of `\eqref{2112}` for Example 2 (`srzk_2021_10_15.tex:1456`). -/
theorem ex2Weights_betaStarStarTerm_posOne (lam mu1 mu2 : ℝ → ℝ)
    (lamBar mu1Bar mu2Bar delta : ℝ) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    (c δ t : ℝ) :
    betaStarStarTerm (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (ex2Weights c δ) t posOne =
      (1 - δ) * lam t + mu2 t - c * mu1 t := by
  rw [betaStarStarTerm_posOne, ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ite_eq_right (by decide : ¬ (1 : ℤ) ≤ 0), ite_eq_left (by decide : (0 : ℤ) ≤ 0),
    ex2Weights_posOne, ex2Weights_negOne, ex2Weights_apply]
  dsimp only
  norm_num
  ring

/-- Case `1 < k` of `\eqref{2112}` for Example 2 (`srzk_2021_10_15.tex:1457`). -/
theorem ex2Weights_betaStarStarTerm_gt_posOne (lam mu1 mu2 : ℝ → ℝ)
    (lamBar mu1Bar mu2Bar delta : ℝ) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    (c : ℝ) {δ : ℝ} (hδ : δ ≠ 0) (t : ℝ) {k : IntNonzero} (hk : 1 < k.1) :
    betaStarStarTerm (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (ex2Weights c δ) t k =
      (1 / δ - 1) * (δ * lam t - mu2 t) := by
  rw [betaStarStarTerm_gt_posOne _ _ _ hk, ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ex2GeneralBDP_lam, ex2GeneralBDP_mu,
    ite_eq_right (by omega : ¬ k.1 ≤ 0), ite_eq_right (by omega : ¬ k.1 - 1 ≤ 0),
    ex2Weights_ratio_pos_up (by omega : 0 < k.1), ex2Weights_ratio_pos_down hδ hk]
  field_simp [hδ]
  ring

private lemma ex2Weights_betaStarStarTerm_ge_min (lam mu1 mu2 : ℝ → ℝ)
    (lamBar mu1Bar mu2Bar delta : ℝ) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    {c δ : ℝ} (hc : c ≠ 0) (hδ : δ ≠ 0) (t : ℝ) (k : IntNonzero) :
    min (min ((1 / δ - 1) * (δ * mu1 t - lam t)) ((1 - δ) * mu1 t + (1 - 1 / c) * lam t))
        (min ((1 - δ) * lam t + mu2 t - c * mu1 t) ((1 / δ - 1) * (δ * lam t - mu2 t))) ≤
      betaStarStarTerm (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (ex2Weights c δ) t k := by
  have hk := k.2
  rcases lt_or_gt_of_ne hk with hkneg | hkpos
  · rcases eq_or_lt_of_le (show k.1 ≤ -1 by omega) with hk1 | hklt
    · have hkeq : k = negOne := Subtype.ext (hk1.trans negOne_val.symm)
      rw [hkeq, ex2Weights_betaStarStarTerm_negOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc]
      exact (min_le_left _ _).trans (min_le_right _ _)
    · rw [ex2Weights_betaStarStarTerm_lt_negOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hδ
        t hklt]
      exact (min_le_left _ _).trans (min_le_left _ _)
  · rcases eq_or_lt_of_le (show 1 ≤ k.1 by omega) with hk1 | hkgt
    · have hkeq : k = posOne := Subtype.ext (hk1.symm.trans posOne_val.symm)
      rw [hkeq, ex2Weights_betaStarStarTerm_posOne]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [ex2Weights_betaStarStarTerm_gt_posOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hδ t
        hkgt]
      exact (min_le_right _ _).trans (min_le_right _ _)

/-- `betaStarStarTerm` of `ex2GeneralBDP` with `ex2Weights c δ` takes at most four values and is
therefore bounded below, with `betaStarStar` equal to the four-way minimum. -/
theorem ex2Weights_betaStarStar_eq (lam mu1 mu2 : ℝ → ℝ) (lamBar mu1Bar mu2Bar delta : ℝ)
    (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) {c δ : ℝ} (hc : c ≠ 0) (hδ : δ ≠ 0) (t : ℝ) :
    betaStarStar (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
        h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (ex2Weights c δ) t =
      min (min ((1 / δ - 1) * (δ * mu1 t - lam t)) ((1 - δ) * mu1 t + (1 - 1 / c) * lam t))
        (min ((1 - δ) * lam t + mu2 t - c * mu1 t) ((1 / δ - 1) * (δ * lam t - mu2 t))) := by
  let P := ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  have hge := ex2Weights_betaStarStarTerm_ge_min lam mu1 mu2 lamBar mu1Bar mu2Bar delta
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hc hδ t
  have hbdd : BddBelow (Set.range (betaStarStarTerm P (ex2Weights c δ) t)) :=
    ⟨_, Set.forall_mem_range.2 hge⟩
  refine le_antisymm ?_ (le_betaStarStar P (ex2Weights c δ) t hge)
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (betaStarStar_le P (ex2Weights c δ) t hbdd ⟨-2, by decide⟩).trans_eq
      (ex2Weights_betaStarStarTerm_lt_negOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hδ t
        (by decide))
  · exact (betaStarStar_le P (ex2Weights c δ) t hbdd negOne).trans_eq
      (ex2Weights_betaStarStarTerm_negOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc δ t)
  · exact (betaStarStar_le P (ex2Weights c δ) t hbdd posOne).trans_eq
      (ex2Weights_betaStarStarTerm_posOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c δ t)
  · exact (betaStarStar_le P (ex2Weights c δ) t hbdd ⟨2, by decide⟩).trans_eq
      (ex2Weights_betaStarStarTerm_gt_posOne _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c hδ t
        (by decide))

/-- Boundedness below of `Set.range (betaStarStarTerm ... t)` for `ex2GeneralBDP` with
`ex2Weights c δ`. -/
theorem ex2Weights_betaStarStarTerm_bddBelow (lam mu1 mu2 : ℝ → ℝ)
    (lamBar mu1Bar mu2Bar delta : ℝ) (h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13)
    {c δ : ℝ} (hc : c ≠ 0) (hδ : δ ≠ 0) (t : ℝ) :
    BddBelow (Set.range (betaStarStarTerm (ex2GeneralBDP lam mu1 mu2 lamBar mu1Bar mu2Bar delta
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) (ex2Weights c δ) t)) :=
  ⟨_, Set.forall_mem_range.2 (ex2Weights_betaStarStarTerm_ge_min lam mu1 mu2 lamBar mu1Bar mu2Bar
    delta h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 hc hδ t)⟩

end GeneralExampleTwo

/-! ### Section 2: Concrete Example 2, weak ergodicity, and convergence rate -/

section ConcreteExampleTwo

/-- Concrete passenger arrival rate `λ(t) = 2 + sin(2π t) / 4` (`srzk_2021_10_15.tex:1465`). -/
noncomputable def ex2Lam (t : ℝ) : ℝ := 2 + Real.sin (2 * Real.pi * t) / 4

/-- Concrete taxi arrival rate `μ₁(t) = 1 + sin(2π t) / 8` for `X(t) ≤ 0`. -/
noncomputable def ex2Mu1 (t : ℝ) : ℝ := 1 + Real.sin (2 * Real.pi * t) / 8

/-- Concrete taxi arrival rate `μ₂(t) = 4 + cos(2π t) / 4` for `X(t) > 0`. -/
noncomputable def ex2Mu2 (t : ℝ) : ℝ := 4 + Real.cos (2 * Real.pi * t) / 4

/-- Evaluation of `ex2Lam`. -/
@[simp]
theorem ex2Lam_apply (t : ℝ) : ex2Lam t = 2 + Real.sin (2 * Real.pi * t) / 4 := by rfl

/-- Evaluation of `ex2Mu1`. -/
@[simp]
theorem ex2Mu1_apply (t : ℝ) : ex2Mu1 t = 1 + Real.sin (2 * Real.pi * t) / 8 := by rfl

/-- Evaluation of `ex2Mu2`. -/
@[simp]
theorem ex2Mu2_apply (t : ℝ) : ex2Mu2 t = 4 + Real.cos (2 * Real.pi * t) / 4 := by rfl

private lemma ex2Lam_bounds (t : ℝ) : 7 / 4 ≤ ex2Lam t ∧ ex2Lam t ≤ 9 / 4 := by
  rw [ex2Lam_apply]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * t)],
    by linarith [Real.sin_le_one (2 * Real.pi * t)]⟩

private lemma ex2Mu1_bounds (t : ℝ) : 7 / 8 ≤ ex2Mu1 t ∧ ex2Mu1 t ≤ 9 / 8 := by
  rw [ex2Mu1_apply]
  exact ⟨by linarith [Real.neg_one_le_sin (2 * Real.pi * t)],
    by linarith [Real.sin_le_one (2 * Real.pi * t)]⟩

private lemma ex2Mu2_bounds (t : ℝ) : 15 / 4 ≤ ex2Mu2 t ∧ ex2Mu2 t ≤ 17 / 4 := by
  rw [ex2Mu2_apply]
  exact ⟨by linarith [Real.neg_one_le_cos (2 * Real.pi * t)],
    by linarith [Real.cos_le_one (2 * Real.pi * t)]⟩

/-- Concrete bilateral birth-and-death process of Example 2 (`srzk_2021_10_15.tex:1465-1469`)
with `lamBar ≡ 9/4`, `muBar i = if i ≤ 0 then 9/8 else 17/4`, and `delta = 17/4`. -/
noncomputable def ex2BDP : BilateralBDP :=
  ex2GeneralBDP ex2Lam ex2Mu1 ex2Mu2 (9 / 4) (9 / 8) (17 / 4) (17 / 4)
    (fun t _ ↦ by linarith [(ex2Lam_bounds t).1])
    (fun t _ ↦ by linarith [(ex2Mu1_bounds t).1])
    (fun t _ ↦ by linarith [(ex2Mu2_bounds t).1])
    (fun t _ ↦ (ex2Lam_bounds t).2)
    (fun t _ ↦ (ex2Mu1_bounds t).2)
    (fun t _ ↦ (ex2Mu2_bounds t).2)
    (by norm_num) (by norm_num) le_rfl (by norm_num)
    (by unfold ex2Lam; fun_prop)
    (by unfold ex2Mu1; fun_prop)
    (by unfold ex2Mu2; fun_prop)

/-- Birth rate evaluation of `ex2BDP`. -/
@[simp]
theorem ex2BDP_lam (t : ℝ) (i : ℤ) : ex2BDP.lam t i = ex2Lam t := by
  dsimp only [ex2BDP]; rw [ex2GeneralBDP_lam]

/-- Death rate evaluation of `ex2BDP`. -/
@[simp]
theorem ex2BDP_mu (t : ℝ) (i : ℤ) :
    ex2BDP.mu t i = if i ≤ 0 then ex2Mu1 t else ex2Mu2 t := by
  dsimp only [ex2BDP]; rw [ex2GeneralBDP_mu]

/-- Uniform birth-rate bound of `ex2BDP`. -/
@[simp]
theorem ex2BDP_lamBar (i : ℤ) : ex2BDP.lamBar i = 9 / 4 := by
  dsimp only [ex2BDP]; rw [ex2GeneralBDP_lamBar]

/-- Uniform death-rate bound of `ex2BDP`. -/
@[simp]
theorem ex2BDP_muBar (i : ℤ) :
    ex2BDP.muBar i = if i ≤ 0 then 9 / 8 else 17 / 4 := by
  dsimp only [ex2BDP]; rw [ex2GeneralBDP_muBar]

/-- Global intensity bound `delta` of `ex2BDP`. -/
@[simp]
theorem ex2BDP_delta : ex2BDP.delta = 17 / 4 := by
  dsimp only [ex2BDP]; rw [ex2GeneralBDP_delta]

private lemma ex2BDP_betaStarStar_eq (c δ t : ℝ) (hc : c ≠ 0) (hδ : δ ≠ 0) :
    betaStarStar ex2BDP (ex2Weights c δ) t =
      min (min ((1 / δ - 1) * (δ * ex2Mu1 t - ex2Lam t))
          ((1 - δ) * ex2Mu1 t + (1 - 1 / c) * ex2Lam t))
        (min ((1 - δ) * ex2Lam t + ex2Mu2 t - c * ex2Mu1 t)
          ((1 / δ - 1) * (δ * ex2Lam t - ex2Mu2 t))) :=
  ex2Weights_betaStarStar_eq ex2Lam ex2Mu1 ex2Mu2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc hδ t

private lemma ex2BDP_betaStarStarTerm_bdd (c δ t : ℝ) (hc : c ≠ 0) (hδ : δ ≠ 0) :
    BddBelow (Set.range (betaStarStarTerm ex2BDP (ex2Weights c δ) t)) :=
  ex2Weights_betaStarStarTerm_bddBelow ex2Lam ex2Mu1 ex2Mu2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    hc hδ t

private lemma ex2BDP_betaStarStar_int (c δ : ℝ) (hc : c ≠ 0) (hδ : δ ≠ 0) (a b : ℝ) :
    IntervalIntegrable (betaStarStar ex2BDP (ex2Weights c δ)) volume a b := by
  have hcont : Continuous (betaStarStar ex2BDP (ex2Weights c δ)) := by
    have heq : betaStarStar ex2BDP (ex2Weights c δ) = fun t ↦
        min (min ((1 / δ - 1) * (δ * ex2Mu1 t - ex2Lam t))
            ((1 - δ) * ex2Mu1 t + (1 - 1 / c) * ex2Lam t))
          (min ((1 - δ) * ex2Lam t + ex2Mu2 t - c * ex2Mu1 t)
            ((1 / δ - 1) * (δ * ex2Lam t - ex2Mu2 t))) :=
      funext fun t ↦ ex2BDP_betaStarStar_eq c δ t hc hδ
    rw [heq]
    have hlam : Continuous ex2Lam := by unfold ex2Lam; fun_prop
    have hmu1 : Continuous ex2Mu1 := by unfold ex2Mu1; fun_prop
    have hmu2 : Continuous ex2Mu2 := by unfold ex2Mu2; fun_prop
    fun_prop
  exact hcont.intervalIntegrable a b

/-- **Example 2 damping rate (`srzk_2021_10_15.tex:1466-1469`)**: with `c = 2` and `δ = 8/7`,
`3/32 = 0.09375 ≤ betaStarStar ex2BDP (ex2Weights 2 (8/7)) t` for all `t`. -/
theorem ex2_betaStarStar_ge (t : ℝ) :
    3 / 32 ≤ betaStarStar ex2BDP (ex2Weights 2 (8 / 7)) t := by
  rw [ex2BDP_betaStarStar_eq 2 (8 / 7) t (by norm_num) (by norm_num)]
  have hsin_lo : -1 ≤ Real.sin (2 * Real.pi * t) := Real.neg_one_le_sin _
  have hsin_hi : Real.sin (2 * Real.pi * t) ≤ 1 := Real.sin_le_one _
  have hcos_lo : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;>
    simp only [ex2Lam_apply, ex2Mu1_apply, ex2Mu2_apply] <;> linarith

/-- Sharpness witness: `betaStarStar ex2BDP (ex2Weights 2 (8/7)) (3/4) = 3/32 = 0.09375`. -/
theorem ex2_betaStarStar_three_quarters :
    betaStarStar ex2BDP (ex2Weights 2 (8 / 7)) (3 / 4) = 3 / 32 := by
  refine le_antisymm ?_ (ex2_betaStarStar_ge (3 / 4))
  rw [ex2BDP_betaStarStar_eq 2 (8 / 7) (3 / 4) (by norm_num) (by norm_num)]
  refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
  have hsin : Real.sin (2 * Real.pi * (3 / 4)) = -1 := by
    rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  simp only [ex2Lam_apply, ex2Mu1_apply, hsin]
  norm_num

private lemma ex2_betaStarStar_exp {s t : ℝ} (hst : s ≤ t) :
    Real.exp (-∫ τ in s..t, betaStarStar ex2BDP (ex2Weights 2 (8 / 7)) τ) ≤
      1 * Real.exp (-(3 / 32 : ℝ) * (t - s)) := by
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (3 / 32 : ℝ)) volume s t :=
    intervalIntegrable_const
  have hint_beta := ex2BDP_betaStarStar_int 2 (8 / 7) (by norm_num) (by norm_num) s t
  have hmono := intervalIntegral.integral_mono hst hint_const hint_beta ex2_betaStarStar_ge
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [one_mul, Real.exp_le_exp]
  linarith

/-- **Example 2 weak ergodicity (`srzk_2021_10_15.tex:1469`)**: for all initial probability
distributions `p₁, p₂ ∈ ℓ¹(ℤ)`, `‖p₁(t) - p₂(t)‖₁ → 0` as `t → ∞`. -/
theorem ex2_weakErgodicity (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₁ : IsProbVec p₁)
    (hp₂ : IsProbVec p₂) :
    Tendsto (fun t ↦ ‖bdpProb ex2BDP p₁ t - bdpProb ex2BDP p₂ t‖) atTop (𝓝 0) := by
  have hdiv : Tendsto
      (fun t ↦ ∫ u in (0 : ℝ)..t, betaStarStar ex2BDP (ex2Weights 2 (8 / 7)) u) atTop atTop := by
    refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 32))
    have hmono := intervalIntegral.integral_mono ht intervalIntegrable_const
      (ex2BDP_betaStarStar_int 2 (8 / 7) (by norm_num) (by norm_num) 0 t) ex2_betaStarStar_ge
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    exact hmono.trans_eq' (mul_comm _ _)
  exact theorem1_weakErgodicity ex2BDP (ex2Weights 2 (8 / 7))
    (ex2Weights_pos (by norm_num) (by norm_num)) (iInf_ex2Weights (by norm_num) (by norm_num))
    (fun t _ ↦ ex2BDP_betaStarStarTerm_bdd 2 (8 / 7) t (by norm_num) (by norm_num))
    (fun T _ ↦ ex2BDP_betaStarStar_int 2 (8 / 7) (by norm_num) (by norm_num) 0 T)
    hdiv p₁ p₂ hp₁ hp₂

/-- **Example 2 convergence rate (`srzk_2021_10_15.tex:1469`)**: Theorem 1 holds with
`M = 1` and `β** = 3/32 = 0.09375` for every pair of initial probability vectors having finite
`ex2Weights 2 (8/7)` prefix-sum moment. -/
theorem ex2_convergence (p₁ p₂ : lp (fun _ : ℤ ↦ ℝ) 1) (hp₁ : IsProbVec p₁)
    (hp₂ : IsProbVec p₂)
    (hinit : Summable fun k : IntNonzero ↦
      |p₁ k.1 - p₂ k.1| * weightPrefixSum (ex2Weights 2 (8 / 7)) k)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖bdpProb ex2BDP p₁ t - bdpProb ex2BDP p₂ t‖ ≤
      2 * Real.exp (-(3 / 32 : ℝ) * t) *
        ∑' k : IntNonzero, |p₁ k.1 - p₂ k.1| * weightPrefixSum (ex2Weights 2 (8 / 7)) k := by
  have hbd := theorem1_bound ex2BDP (ex2Weights 2 (8 / 7))
    (ex2Weights_ge_one (by norm_num) (by norm_num))
    (fun τ _ ↦ ex2BDP_betaStarStarTerm_bdd 2 (8 / 7) τ (by norm_num) (by norm_num))
    (fun T _ ↦ ex2BDP_betaStarStar_int 2 (8 / 7) (by norm_num) (by norm_num) 0 T)
    p₁ p₂ hp₁ hp₂ hinit ht
  have hexp : Real.exp (-∫ u in (0 : ℝ)..t, betaStarStar ex2BDP (ex2Weights 2 (8 / 7)) u) ≤
      Real.exp (-(3 / 32 : ℝ) * t) := by
    simpa [one_mul, sub_zero] using ex2_betaStarStar_exp ht
  have hsum_nn : 0 ≤ ∑' k : IntNonzero,
      |p₁ k.1 - p₂ k.1| * weightPrefixSum (ex2Weights 2 (8 / 7)) k :=
    tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _)
      (weightPrefixSum_nonneg _ (fun j ↦ (ex2Weights_pos (by norm_num) (by norm_num) j).le) k)
  refine hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num))
    hsum_nn)

end ConcreteExampleTwo

/-! ### Section 3: Truncation bounds on `[-150, 150]` (`srzk_2021_10_15.tex:1470-1485`) -/

section TruncationExampleTwo

private lemma betaStarStarTerm_le_betaStarTerm (P : BilateralBDP) {N₁ N₂ : ℤ}
    (hN₁ : N₁ < 0) (hN₂ : 0 < N₂) (dStar : IntNonzero → ℝ) (hdStar : ∀ k, 0 < dStar k)
    (t : ℝ) (hlam_nn : ∀ i : ℤ, 0 ≤ P.lam t i) (hmu_nn : ∀ i : ℤ, 0 ≤ P.mu t i)
    (k : TruncIndex N₁ N₂) :
    betaStarStarTerm P dStar t k.1 ≤ betaStarTerm P dStar N₁ N₂ t k.1 := by
  have hk_icc := k.2
  rw [Set.mem_Icc] at hk_icc
  rw [betaStarTerm_apply, betaStarStarTerm_apply, betaStarStarTerm_apply]
  by_cases hk : k.1.1 < 0
  · rw [ite_eq_left hk, ite_eq_left hk, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
      ite_eq_left ⟨hk_icc.1, by omega⟩, ite_eq_left (by omega : N₁ < k.1.1 + 1 ∧ k.1.1 + 1 ≤ N₂),
      ite_eq_left (by omega : N₁ ≤ k.1.1 + 1 ∧ k.1.1 + 1 < N₂)]
    have hmu_le : (if N₁ < k.1.1 ∧ k.1.1 ≤ N₂ then P.mu t k.1.1 else 0) ≤ P.mu t k.1.1 := by
      split_ifs; exacts [le_rfl, hmu_nn k.1.1]
    have hmul := mul_le_mul_of_nonneg_left hmu_le
      (div_nonneg (hdStar (nextDown k.1)).le (hdStar k.1).le)
    linarith
  · have hkpos : 0 < k.1.1 := by have := k.1.2; omega
    rw [ite_eq_right hk, ite_eq_right hk, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
      ite_eq_left (by omega : N₁ ≤ k.1.1 - 1 ∧ k.1.1 - 1 < N₂),
      ite_eq_left ⟨by omega, hk_icc.2⟩, ite_eq_left (by omega : N₁ < k.1.1 - 1 ∧ k.1.1 - 1 ≤ N₂)]
    have hlam_le : (if N₁ ≤ k.1.1 ∧ k.1.1 < N₂ then P.lam t k.1.1 else 0) ≤ P.lam t k.1.1 := by
      split_ifs; exacts [le_rfl, hlam_nn k.1.1]
    have hmul := mul_le_mul_of_nonneg_left hlam_le
      (div_nonneg (hdStar (nextUp k.1)).le (hdStar k.1).le)
    linarith

private lemma seven_fifths_lt_sqrt_two : (7 / 5 : ℝ) < Real.sqrt 2 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

private lemma sqrt_two_lt_seventeen_twelfths : Real.sqrt 2 < (17 / 12 : ℝ) :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

private lemma ex2_sqrt_two_betaStarStar_ge (t : ℝ) :
    3 / 32 ≤ betaStarStar ex2BDP (ex2Weights 2 (Real.sqrt 2)) t := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hlo : (7 / 5 : ℝ) < Real.sqrt 2 := seven_fifths_lt_sqrt_two
  have hhi : Real.sqrt 2 < (17 / 12 : ℝ) := sqrt_two_lt_seventeen_twelfths
  have hinv : 1 / Real.sqrt 2 < 5 / 7 := by
    rw [div_lt_iff₀ hsqrt_pos]
    linarith
  have hlam_lo : 7 / 4 ≤ ex2Lam t := (ex2Lam_bounds t).1
  have hlam_hi : ex2Lam t ≤ 9 / 4 := (ex2Lam_bounds t).2
  have hmu1_hi : ex2Mu1 t ≤ 9 / 8 := (ex2Mu1_bounds t).2
  have hmu2_lo : 15 / 4 ≤ ex2Mu2 t := (ex2Mu2_bounds t).1
  rw [ex2BDP_betaStarStar_eq 2 (Real.sqrt 2) t (by norm_num) hsqrt_pos.ne']
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · have hmu1_eq : ex2Mu1 t = ex2Lam t / 2 := by rw [ex2Mu1_apply, ex2Lam_apply]; ring
    have hfac1 : (2 / 7 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by linarith
    have hfac2 : (7 / 24 : ℝ) ≤ 1 - Real.sqrt 2 / 2 := by linarith
    have hprod : (3 / 32 : ℝ) ≤ (1 - 1 / Real.sqrt 2) * (1 - Real.sqrt 2 / 2) * ex2Lam t := by
      have h12 : (2 / 7 : ℝ) * (7 / 24) ≤ (1 - 1 / Real.sqrt 2) * (1 - Real.sqrt 2 / 2) :=
        mul_le_mul hfac1 hfac2 (by norm_num) (by linarith)
      have h123 : (2 / 7 : ℝ) * (7 / 24) * (7 / 4) ≤
          (1 - 1 / Real.sqrt 2) * (1 - Real.sqrt 2 / 2) * ex2Lam t :=
        mul_le_mul h12 hlam_lo (by norm_num) (by linarith)
      linarith
    have hid : (1 / Real.sqrt 2 - 1) * (Real.sqrt 2 * ex2Mu1 t - ex2Lam t) =
        (1 - 1 / Real.sqrt 2) * (1 - Real.sqrt 2 / 2) * ex2Lam t := by
      rw [hmu1_eq]; ring
    exact hprod.trans_eq hid.symm
  · have hmul : -(5 / 12 : ℝ) * (9 / 8) ≤ (1 - Real.sqrt 2) * ex2Mu1 t := by
      have h1 : -(5 / 12 : ℝ) ≤ 1 - Real.sqrt 2 := by linarith
      have h2 : -(5 / 12 : ℝ) * (9 / 8) ≤ -(5 / 12 : ℝ) * ex2Mu1 t := by linarith
      have h3 : -(5 / 12 : ℝ) * ex2Mu1 t ≤ (1 - Real.sqrt 2) * ex2Mu1 t :=
        mul_le_mul_of_nonneg_right h1 (by linarith [(ex2Mu1_bounds t).1])
      exact h2.trans h3
    linarith
  · have hmul : -(5 / 12 : ℝ) * (9 / 4) ≤ (1 - Real.sqrt 2) * ex2Lam t := by
      have h1 : -(5 / 12 : ℝ) ≤ 1 - Real.sqrt 2 := by linarith
      have h2 : -(5 / 12 : ℝ) * (9 / 4) ≤ -(5 / 12 : ℝ) * ex2Lam t := by linarith
      have h3 : -(5 / 12 : ℝ) * ex2Lam t ≤ (1 - Real.sqrt 2) * ex2Lam t :=
        mul_le_mul_of_nonneg_right h1 (by linarith)
      exact h2.trans h3
    have hsin_hi : Real.sin (2 * Real.pi * t) ≤ 1 := Real.sin_le_one _
    have hcos_lo : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
    have hdiff : (3 / 2 : ℝ) ≤ ex2Mu2 t - 2 * ex2Mu1 t := by
      rw [ex2Mu2_apply, ex2Mu1_apply]; linarith
    linarith
  · have hfac1 : (2 / 7 : ℝ) ≤ 1 - 1 / Real.sqrt 2 := by linarith
    have hmul_hi : Real.sqrt 2 * ex2Lam t ≤ (17 / 12 : ℝ) * (9 / 4) :=
      mul_le_mul hhi.le hlam_hi (by linarith) (by norm_num)
    have hfac2 : (9 / 16 : ℝ) ≤ ex2Mu2 t - Real.sqrt 2 * ex2Lam t := by linarith
    have hprod : (3 / 32 : ℝ) ≤ (1 - 1 / Real.sqrt 2) * (ex2Mu2 t - Real.sqrt 2 * ex2Lam t) := by
      have h12 : (2 / 7 : ℝ) * (9 / 16) ≤
          (1 - 1 / Real.sqrt 2) * (ex2Mu2 t - Real.sqrt 2 * ex2Lam t) :=
        mul_le_mul hfac1 hfac2 (by norm_num) (by linarith)
      linarith
    exact hprod.trans_eq (by ring)

/-- **Truncated Example 2 exponent (`srzk_2021_10_15.tex:1471-1474`)**: for `N = 150` and
`d* = √2, c* = 2`, `3/32 = 0.09375 ≤ betaStar ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 t`
for all `t`. -/
theorem ex2_trunc_betaStar_ge (t : ℝ) :
    3 / 32 ≤ betaStar ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 t := by
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  refine le_betaStar ex2BDP (ex2Weights 2 (Real.sqrt 2)) (by decide) (by decide) t fun k ↦ ?_
  have h1 : 3 / 32 ≤ betaStarStarTerm ex2BDP (ex2Weights 2 (Real.sqrt 2)) t k.1 :=
    (ex2_sqrt_two_betaStarStar_ge t).trans
      (betaStarStar_le ex2BDP (ex2Weights 2 (Real.sqrt 2)) t
        (ex2BDP_betaStarStarTerm_bdd 2 (Real.sqrt 2) t (by norm_num) hsqrt_pos.ne') k.1)
  have h2 := betaStarStarTerm_le_betaStarTerm ex2BDP (by decide) (by decide)
    (ex2Weights 2 (Real.sqrt 2)) (ex2Weights_pos (by norm_num) hsqrt_pos) t
    (fun _ ↦ by rw [ex2BDP_lam]; linarith [(ex2Lam_bounds t).1])
    (fun i ↦ by
      rw [ex2BDP_mu]; split_ifs
      · linarith [(ex2Mu1_bounds t).1]
      · linarith [(ex2Mu2_bounds t).1])
    k
  exact h1.trans h2

private lemma ex2_trunc_betaStar_exp (s t : ℝ) (_hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-∫ τ in s..t, betaStar ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 τ) ≤
      1 * Real.exp (-(3 / 32 : ℝ) * (t - s)) := by
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (3 / 32 : ℝ)) volume s t :=
    intervalIntegrable_const
  have hint_beta : IntervalIntegrable
      (betaStar ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150) volume s t := by
    let S : Finset IntNonzero := (Finset.Icc (-150 : ℤ) 150).subtype (· ≠ 0)
    have hS : S.Nonempty := ⟨posOne, Finset.mem_subtype.mpr (Finset.mem_Icc.mpr (by
      rw [posOne_val]; decide))⟩
    have heq : betaStar ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 =
        fun τ ↦ S.inf' hS (betaStarTerm ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 τ) := by
      funext τ
      refine le_antisymm ?_ (le_betaStar _ _ (by decide) (by decide) τ fun k ↦
        Finset.inf'_le _ (Finset.mem_subtype.mpr (Finset.mem_Icc.mpr k.2)))
      exact Finset.le_inf' hS _ fun k hk ↦
        betaStar_le _ _ (-150) 150 τ ⟨k, Finset.mem_Icc.mp (Finset.mem_subtype.mp hk)⟩
    have hcont_term : ∀ k : IntNonzero,
        Continuous (fun τ ↦ betaStarTerm ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 τ k) :=
      fun k ↦ by
        have hlam : Continuous ex2Lam := by unfold ex2Lam; fun_prop
        have hmu1 : Continuous ex2Mu1 := by unfold ex2Mu1; fun_prop
        have hmu2 : Continuous ex2Mu2 := by unfold ex2Mu2; fun_prop
        have hlamc : ∀ i : ℤ, Continuous (fun τ ↦ (truncBDP ex2BDP (-150) 150).lam τ i) :=
          fun i ↦ by
            simp_rw [truncBDP_lam, ex2BDP_lam]; split_ifs <;> [exact hlam; exact continuous_const]
        have hmuc : ∀ i : ℤ, Continuous (fun τ ↦ (truncBDP ex2BDP (-150) 150).mu τ i) :=
          fun i ↦ by
            simp_rw [truncBDP_mu]; split_ifs
            · simp_rw [ex2BDP_mu]; split_ifs <;> assumption
            · exact continuous_const
        simp only [betaStarTerm_apply, betaStarStarTerm_apply]
        by_cases hkneg : k.1 < 0 <;> simp only [hkneg, ↓reduceIte] <;> fun_prop
    have hcont_inf : ∀ (T : Finset IntNonzero) (hT : T.Nonempty),
        Continuous (fun τ ↦
          T.inf' hT (betaStarTerm ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 τ)) := by
      intro T hT
      induction hT using Finset.Nonempty.cons_induction with
      | singleton k => simpa using hcont_term k
      | cons k T hkT hT ih =>
        have hfun : (fun τ ↦ (Finset.cons k T hkT).inf' ⟨k, Finset.mem_cons_self _ _⟩
            (betaStarTerm ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 τ)) =
            (fun τ ↦ min (betaStarTerm ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 τ k)
              (T.inf' hT (betaStarTerm ex2BDP (ex2Weights 2 (Real.sqrt 2)) (-150) 150 τ))) :=
          funext fun τ ↦ Finset.inf'_cons hT _
        rw [hfun]
        exact (hcont_term k).min ih
    rw [heq]
    exact (hcont_inf S hS).intervalIntegrable s t
  have hmono := intervalIntegral.integral_mono hst hint_const hint_beta ex2_trunc_betaStar_ge
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  rw [one_mul, Real.exp_le_exp]
  linarith

private lemma ex2_trunc_bracket_le :
    let d := ex2Weights 2 (8 / 7)
    let dStar := ex2Weights 2 (Real.sqrt 2)
    d ⟨-151, by decide⟩ * ex2BDP.muBar (-150) /
        (∑ j ∈ Finset.Icc (-150 : ℤ) (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) +
      d ⟨151, by decide⟩ * ex2BDP.lamBar 150 /
        (∑ j ∈ Finset.Icc (1 : ℤ) 150, if hj : j = 0 then 0 else dStar ⟨j, hj⟩) ≤
      (1e-11 : ℝ) := by
  intro d dStar
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h75 : (7 / 5 : ℝ) ^ 149 ≤ (Real.sqrt 2) ^ 149 :=
    pow_le_pow_left₀ (by norm_num) seven_fifths_lt_sqrt_two.le 149
  have hS_neg : 2 * (7 / 5 : ℝ) ^ 149 ≤
      ∑ j ∈ Finset.Icc (-150 : ℤ) (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩ := by
    have hmem : (-150 : ℤ) ∈ Finset.Icc (-150 : ℤ) (-1) := Finset.mem_Icc.mpr (by decide)
    have hle := Finset.single_le_sum
      (f := fun j : ℤ ↦ if hj : j = 0 then 0 else dStar ⟨j, hj⟩)
      (fun j _ ↦ by
        split_ifs
        · exact le_rfl
        · exact (ex2Weights_pos (by norm_num) hsqrt_pos _).le)
      hmem
    rw [dite_eq_right (by decide : (-150 : ℤ) ≠ 0)] at hle
    have hd_val : dStar ⟨-150, by decide⟩ = 2 * (Real.sqrt 2) ^ 149 := by
      dsimp only [dStar]; rw [ex2Weights_apply]; norm_num
    rw [hd_val] at hle
    linarith
  have hS_pos : (7 / 5 : ℝ) ^ 149 ≤
      ∑ j ∈ Finset.Icc (1 : ℤ) 150, if hj : j = 0 then 0 else dStar ⟨j, hj⟩ := by
    have hmem : (150 : ℤ) ∈ Finset.Icc (1 : ℤ) 150 := Finset.mem_Icc.mpr (by decide)
    have hle := Finset.single_le_sum
      (f := fun j : ℤ ↦ if hj : j = 0 then 0 else dStar ⟨j, hj⟩)
      (fun j _ ↦ by
        split_ifs
        · exact le_rfl
        · exact (ex2Weights_pos (by norm_num) hsqrt_pos _).le)
      hmem
    rw [dite_eq_right (by decide : (150 : ℤ) ≠ 0)] at hle
    have hd_val : dStar ⟨150, by decide⟩ = (Real.sqrt 2) ^ 149 := by
      dsimp only [dStar]; rw [ex2Weights_apply]; norm_num
    rw [hd_val] at hle
    exact h75.trans hle
  have hd_neg : d ⟨-151, by decide⟩ = 2 * (8 / 7 : ℝ) ^ 150 := by
    dsimp only [d]; rw [ex2Weights_apply]; norm_num
  have hd_pos : d ⟨151, by decide⟩ = (8 / 7 : ℝ) ^ 150 := by
    dsimp only [d]; rw [ex2Weights_apply]; norm_num
  have hmu : ex2BDP.muBar (-150) = 9 / 8 := by rw [ex2BDP_muBar]; norm_num
  have hlam : ex2BDP.lamBar 150 = 9 / 4 := by rw [ex2BDP_lamBar]
  have ht1 : d ⟨-151, by decide⟩ * ex2BDP.muBar (-150) /
      (∑ j ∈ Finset.Icc (-150 : ℤ) (-1), if hj : j = 0 then 0 else dStar ⟨j, hj⟩) ≤
      (9 / 7 : ℝ) * (40 / 49 : ℝ) ^ 149 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hS_neg).trans_eq ?_
    rw [hd_neg, hmu]
    have hr : (40 / 49 : ℝ) = (8 / 7 : ℝ) / (7 / 5 : ℝ) := by norm_num
    rw [hr, div_pow, show (150 : ℕ) = 149 + 1 by rfl, pow_succ]
    field_simp
  have ht2 : d ⟨151, by decide⟩ * ex2BDP.lamBar 150 /
      (∑ j ∈ Finset.Icc (1 : ℤ) 150, if hj : j = 0 then 0 else dStar ⟨j, hj⟩) ≤
      (18 / 7 : ℝ) * (40 / 49 : ℝ) ^ 149 := by
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hS_pos).trans_eq ?_
    rw [hd_pos, hlam]
    have hr : (40 / 49 : ℝ) = (8 / 7 : ℝ) / (7 / 5 : ℝ) := by norm_num
    rw [hr, div_pow, show (150 : ℕ) = 149 + 1 by rfl, pow_succ]
    field_simp
    ring
  have hpow7 : (40 / 49 : ℝ) ^ 7 ≤ 1 / 4 := by norm_num
  have hpow149 : (40 / 49 : ℝ) ^ 149 ≤ (1 / 4 : ℝ) ^ 21 := by
    have hsplit : (40 / 49 : ℝ) ^ 149 = ((40 / 49 : ℝ) ^ 7) ^ 21 * (40 / 49 : ℝ) ^ 2 := by ring
    rw [hsplit]
    have h21 : ((40 / 49 : ℝ) ^ 7) ^ 21 ≤ (1 / 4 : ℝ) ^ 21 :=
      pow_le_pow_left₀ (by positivity) hpow7 21
    have h2 : (40 / 49 : ℝ) ^ 2 ≤ 1 := by norm_num
    nlinarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ 21 by positivity]
  calc _ ≤ (9 / 7 : ℝ) * (40 / 49 : ℝ) ^ 149 + (18 / 7 : ℝ) * (40 / 49 : ℝ) ^ 149 :=
        add_le_add ht1 ht2
    _ = (27 / 7 : ℝ) * (40 / 49 : ℝ) ^ 149 := by ring
    _ ≤ (27 / 7 : ℝ) * (1 / 4 : ℝ) ^ 21 := by gcongr
    _ ≤ (1e-11 : ℝ) := by norm_num

private lemma ex2_d_pos : ∀ k, 0 < ex2Weights 2 (8 / 7) k :=
  ex2Weights_pos (by norm_num) (by norm_num)

private lemma ex2_d_bdd (τ : ℝ) (_ : 0 ≤ τ) :
    BddBelow (Set.range (betaStarStarTerm ex2BDP (ex2Weights 2 (8 / 7)) τ)) :=
  ex2BDP_betaStarStarTerm_bdd 2 (8 / 7) τ (by norm_num) (by norm_num)

private lemma ex2_d_int (T : ℝ) (_ : 0 ≤ T) :
    IntervalIntegrable (betaStarStar ex2BDP (ex2Weights 2 (8 / 7))) volume 0 T :=
  ex2BDP_betaStarStar_int 2 (8 / 7) (by norm_num) (by norm_num) 0 T

private lemma ex2_dStar_pos : ∀ k, 0 < ex2Weights 2 (Real.sqrt 2) k :=
  ex2Weights_pos (by norm_num) (by positivity)

private lemma ex2_trunc_prefactor_val :
    ex2Weights 2 (Real.sqrt 2) negOne * ex2BDP.muBar 0 +
        ex2Weights 2 (Real.sqrt 2) posOne * ex2BDP.lamBar 0 = 9 / 2 := by
  rw [ex2Weights_negOne, ex2Weights_posOne, ex2BDP_muBar, ex2BDP_lamBar]
  norm_num

private lemma ex2_trunc_rhs_le {k : ℝ} (hk : k ≤ 6) :
    k * ((1 : ℝ) * 1 * (ex2Weights 2 (Real.sqrt 2) negOne * ex2BDP.muBar 0 +
          ex2Weights 2 (Real.sqrt 2) posOne * ex2BDP.lamBar 0) /
          ((3 / 32 : ℝ) * (3 / 32))) *
        (ex2Weights 2 (8 / 7) ⟨-150 - 1, by decide⟩ * ex2BDP.muBar (-150) /
            (∑ j ∈ Finset.Icc (-150 : ℤ) (-1),
              if hj : j = 0 then 0 else ex2Weights 2 (Real.sqrt 2) ⟨j, hj⟩) +
          ex2Weights 2 (8 / 7) ⟨150 + 1, by decide⟩ * ex2BDP.lamBar 150 /
            (∑ j ∈ Finset.Icc (1 : ℤ) 150,
              if hj : j = 0 then 0 else ex2Weights 2 (Real.sqrt 2) ⟨j, hj⟩)) ≤
      (1e-7 : ℝ) := by
  have h151n : (⟨-150 - 1, by decide⟩ : IntNonzero) = ⟨-151, by decide⟩ :=
    Subtype.ext (by decide)
  have h151p : (⟨150 + 1, by decide⟩ : IntNonzero) = ⟨151, by decide⟩ :=
    Subtype.ext (by decide)
  rw [h151n, h151p, ex2_trunc_prefactor_val]
  have hbr := ex2_trunc_bracket_le
  dsimp only at hbr
  have hbr_nn : 0 ≤
      ex2Weights 2 (8 / 7) ⟨-151, by decide⟩ * ex2BDP.muBar (-150) /
          (∑ j ∈ Finset.Icc (-150 : ℤ) (-1),
            if hj : j = 0 then 0 else ex2Weights 2 (Real.sqrt 2) ⟨j, hj⟩) +
        ex2Weights 2 (8 / 7) ⟨151, by decide⟩ * ex2BDP.lamBar 150 /
          (∑ j ∈ Finset.Icc (1 : ℤ) 150,
            if hj : j = 0 then 0 else ex2Weights 2 (Real.sqrt 2) ⟨j, hj⟩) := by
    refine add_nonneg (div_nonneg (mul_nonneg (ex2_d_pos _).le ?_) ?_)
        (div_nonneg (mul_nonneg (ex2_d_pos _).le ?_) ?_) <;>
      first
      | (rw [ex2BDP_muBar]; norm_num)
      | (rw [ex2BDP_lamBar]; norm_num)
      | exact Finset.sum_nonneg fun _ _ ↦ by
          split_ifs; exacts [le_rfl, (ex2_dStar_pos _).le]
  have h1 : k * ((1 : ℝ) * 1 * (9 / 2) / ((3 / 32 : ℝ) * (3 / 32))) ≤ 6 * 512 := by
    nlinarith
  have h3 : k * ((1 : ℝ) * 1 * (9 / 2) / ((3 / 32 : ℝ) * (3 / 32))) * _ ≤
      (6 * 512) * (1e-11 : ℝ) :=
    mul_le_mul h1 hbr hbr_nn (by norm_num)
  exact h3.trans (by norm_num)

/-- **Example 2 weighted truncation error bound (`srzk_2021_10_15.tex:1475`)**:
`‖D(z(t) - z*(t))‖₁ ≤ 10⁻⁷` for all `t ≥ 0`. -/
theorem ex2_trunc_weighted_bound {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb ex2BDP (lp.single 1 (0 : ℤ) 1) t
    let pStar := bdpProb (truncBDP ex2BDP (-150) 150) (lp.single 1 (0 : ℤ) 1) t
    ∑' k : IntNonzero,
        |weightedTailSum (ex2Weights 2 (8 / 7)) (reducedVecCLM (p - pStar)) k| ≤
      (1e-7 : ℝ) := by
  have hbd := weighted_trunc_diff_norm_le ex2BDP (N₁ := -150) (N₂ := 150) (by decide) (by decide)
    (ex2Weights 2 (8 / 7)) ex2_d_pos
    ⟨1, zero_lt_one, ex2Weights_ge_one (by norm_num) (by norm_num)⟩
    ex2_d_bdd ex2_d_int zero_lt_one (by norm_num : (0 : ℝ) < 3 / 32)
    (fun _ _ _ hst ↦ ex2_betaStarStar_exp hst) (ex2Weights 2 (Real.sqrt 2)) ex2_dStar_pos
    zero_lt_one (by norm_num : (0 : ℝ) < 3 / 32) ex2_trunc_betaStar_exp ht
  rw [weightPrefixSum_neg (ex2Weights 2 (Real.sqrt 2)) (k := ⟨-150, by decide⟩) (by decide),
    weightPrefixSum_pos (ex2Weights 2 (Real.sqrt 2)) (k := ⟨150, by decide⟩) (by decide)] at hbd
  refine hbd.trans ?_
  simpa only [one_mul] using ex2_trunc_rhs_le (k := 1) (by norm_num)

/-- **Example 2 probability truncation error bound (`srzk_2021_10_15.tex:1478`)**:
`‖p(t) - p*(t)‖₁ ≤ 10⁻⁷` for all `t ≥ 0`. -/
theorem ex2_trunc_prob_bound {t : ℝ} (ht : 0 ≤ t) :
    ‖bdpProb ex2BDP (lp.single 1 (0 : ℤ) 1) t -
        bdpProb (truncBDP ex2BDP (-150) 150) (lp.single 1 (0 : ℤ) 1) t‖ ≤
      (1e-7 : ℝ) := by
  have hbd := theorem2_sharp ex2BDP (N₁ := -150) (N₂ := 150) (by decide) (by decide)
    (ex2Weights 2 (8 / 7)) ex2_d_pos zero_lt_one (ex2Weights_ge_one (by norm_num) (by norm_num))
    ex2_d_bdd ex2_d_int zero_lt_one (by norm_num : (0 : ℝ) < 3 / 32)
    (fun _ _ _ hst ↦ ex2_betaStarStar_exp hst) (ex2Weights 2 (Real.sqrt 2)) ex2_dStar_pos
    zero_lt_one (by norm_num : (0 : ℝ) < 3 / 32) ex2_trunc_betaStar_exp ht
  have h2 := ex2_trunc_rhs_le (k := 2) (by norm_num)
  refine hbd.trans (le_trans (le_of_eq ?_) h2)
  ring

private lemma ex2_mean_ratio_nat_le (n : ℕ) (hn : 1 ≤ n) :
    (2 * (n : ℝ) - 1) / (8 / 7 : ℝ) ^ (n - 1) ≤ 6 := by
  by_cases h8 : n ≤ 8
  · interval_cases n <;> norm_num
  · have hn8 : 8 ≤ n := by omega
    refine Nat.le_induction (motive := fun m _ ↦
        (2 * (m : ℝ) - 1) / (8 / 7 : ℝ) ^ (m - 1) ≤ 6) (by norm_num) ?_ n hn8
    intro k hk ih
    have hkr : (8 : ℝ) ≤ k := by exact_mod_cast hk
    have hk_pow : k - 1 + 1 = k := by omega
    have hnum : 2 * ((k + 1 : ℕ) : ℝ) - 1 ≤ (8 / 7 : ℝ) * (2 * (k : ℝ) - 1) := by
      push_cast; linarith
    have hdiv : (2 * ((k + 1 : ℕ) : ℝ) - 1) / (8 / 7 : ℝ) ^ k ≤
        (2 * (k : ℝ) - 1) / (8 / 7 : ℝ) ^ (k - 1) := by
      rw [show (8 / 7 : ℝ) ^ k = (8 / 7 : ℝ) * (8 / 7 : ℝ) ^ (k - 1) by
        rw [← pow_succ', hk_pow]]
      rw [← div_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 8 / 7)).mpr
        (hnum.trans_eq (mul_comm _ _))
    rw [show k + 1 - 1 = k by omega]
    exact hdiv.trans ih

private lemma ex2_mean_weight_ratio_le (j : IntNonzero) :
    (2 * |(j.1 : ℝ)| - 1) / ex2Weights 2 (8 / 7) j ≤ 6 := by
  have hn : 1 ≤ j.1.natAbs := Int.natAbs_pos.mpr j.2
  have habs : |(j.1 : ℝ)| = (j.1.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hd_ge : (8 / 7 : ℝ) ^ (j.1.natAbs - 1) ≤ ex2Weights 2 (8 / 7) j := by
    rw [ex2Weights_apply]
    refine le_mul_of_one_le_left (by positivity) ?_
    split_ifs <;> norm_num
  have hnum_nn : 0 ≤ 2 * |(j.1 : ℝ)| - 1 := by
    rw [habs]
    have : (1 : ℝ) ≤ (j.1.natAbs : ℝ) := by exact_mod_cast hn
    linarith
  refine (div_le_div_of_nonneg_left hnum_nn (by positivity) hd_ge).trans ?_
  rw [habs]
  exact ex2_mean_ratio_nat_le j.1.natAbs hn

/-- **Example 2 mean truncation error bound (`srzk_2021_10_15.tex:1480-1485`)**:
the mean-error series converges and satisfies `∑' k ≠ 0, |k| |p_k(t) - p*_k(t)| ≤ 10⁻⁷` for all
`t ≥ 0`. -/
theorem ex2_trunc_mean_bound {t : ℝ} (ht : 0 ≤ t) :
    let p := bdpProb ex2BDP (lp.single 1 (0 : ℤ) 1) t
    let pStar := bdpProb (truncBDP ex2BDP (-150) 150) (lp.single 1 (0 : ℤ) 1) t
    Summable (fun k : IntNonzero ↦ |(k.1 : ℝ)| * |p k.1 - pStar k.1|) ∧
      ∑' k : IntNonzero, |(k.1 : ℝ)| * |p k.1 - pStar k.1| ≤ (1e-7 : ℝ) := by
  obtain ⟨hsum, hbd⟩ :=
    mean_truncation_bound ex2BDP (N₁ := -150) (N₂ := 150) (by decide) (by decide)
      (ex2Weights 2 (8 / 7)) ex2_d_pos ex2_mean_weight_ratio_le
      ex2_d_bdd ex2_d_int zero_lt_one (by norm_num : (0 : ℝ) < 3 / 32)
      (fun _ _ _ hst ↦ ex2_betaStarStar_exp hst) (ex2Weights 2 (Real.sqrt 2)) ex2_dStar_pos
      zero_lt_one (by norm_num : (0 : ℝ) < 3 / 32) ex2_trunc_betaStar_exp ht
  exact ⟨hsum, hbd.trans (ex2_trunc_rhs_le (k := 6) (by norm_num))⟩

end TruncationExampleTwo

/-! ### Section 4: `δ < 1` typo counterexample (`srzk_2021_10_15.tex:1450`) -/

section DeltaLtOneErratum

/-- **Erratum check (`srzk_2021_10_15.tex:1450`)**: the paper's condition `δ < 1` in the
Example 2 weight ansatz fails on `ex2BDP` when `δ = 7/8 < 1` and `c = 2`:
`betaStarStarTerm` is strictly negative at `k = -2` (and all `k < -1`) and `k = 2` (and all
`k > 1`), `betaStarStar ex2BDP (ex2Weights 2 (7/8)) t ≤ -7/64 < 0` for all `t`, and
`⨅ k, ex2Weights 2 (7/8) k = 0 ≠ 1`. -/
theorem ex2_delta_lt_one_erratum (t : ℝ) :
    betaStarStarTerm ex2BDP (ex2Weights 2 (7 / 8)) t ⟨-2, by decide⟩ ≤ -7 / 64 ∧
      betaStarStarTerm ex2BDP (ex2Weights 2 (7 / 8)) t ⟨2, by decide⟩ ≤ -57 / 256 ∧
      betaStarStar ex2BDP (ex2Weights 2 (7 / 8)) t ≤ -7 / 64 ∧
      ⨅ k : IntNonzero, ex2Weights 2 (7 / 8) k = 0 := by
  have hkneg : betaStarStarTerm ex2BDP (ex2Weights 2 (7 / 8)) t ⟨-2, by decide⟩ ≤ -7 / 64 := by
    dsimp only [ex2BDP]
    rw [ex2Weights_betaStarStarTerm_lt_negOne ex2Lam ex2Mu1 ex2Mu2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ (by norm_num) (by norm_num) t (by decide)]
    have hlam : 7 / 4 ≤ ex2Lam t := (ex2Lam_bounds t).1
    have hmu1 : ex2Mu1 t ≤ 9 / 8 := (ex2Mu1_bounds t).2
    linarith
  have hkpos : betaStarStarTerm ex2BDP (ex2Weights 2 (7 / 8)) t ⟨2, by decide⟩ ≤ -57 / 256 := by
    dsimp only [ex2BDP]
    rw [ex2Weights_betaStarStarTerm_gt_posOne ex2Lam ex2Mu1 ex2Mu2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ 2 (by norm_num) t (by decide)]
    have hlam : ex2Lam t ≤ 9 / 4 := (ex2Lam_bounds t).2
    have hmu2 : 15 / 4 ≤ ex2Mu2 t := (ex2Mu2_bounds t).1
    linarith
  have hbeta : betaStarStar ex2BDP (ex2Weights 2 (7 / 8)) t ≤ -7 / 64 :=
    (betaStarStar_le ex2BDP (ex2Weights 2 (7 / 8)) t
      (ex2BDP_betaStarStarTerm_bdd 2 (7 / 8) t (by norm_num) (by norm_num))
      ⟨-2, by decide⟩).trans hkneg
  have hinf : ⨅ k : IntNonzero, ex2Weights 2 (7 / 8) k = 0 := by
    have : Nonempty IntNonzero := nonempty_intNonzero
    refine le_antisymm ?_ (le_ciInf fun k ↦
      (ex2Weights_pos (by norm_num) (by norm_num) k).le)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    have htend : Tendsto (fun n : ℕ ↦ (7 / 8 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
    have hk_le : ⨅ k : IntNonzero, ex2Weights 2 (7 / 8) k ≤
        ex2Weights 2 (7 / 8) ⟨(n + 1 : ℤ), by omega⟩ :=
      ciInf_le ⟨0, Set.forall_mem_range.2 fun k ↦
        (ex2Weights_pos (by norm_num) (by norm_num) k).le⟩ ⟨(n + 1 : ℤ), by omega⟩
    have hval : ex2Weights 2 (7 / 8) ⟨(n + 1 : ℤ), by omega⟩ = (7 / 8 : ℝ) ^ n := by
      rw [ex2Weights_apply, ite_eq_right (by omega : ¬ (n + 1 : ℤ) < 0)]
      have hnat : ((n + 1 : ℤ)).natAbs - 1 = n := by omega
      rw [hnat, one_mul]
    exact (hk_le.trans_eq hval).trans hn.le
  exact ⟨hkneg, hkpos, hbeta, hinf⟩

end DeltaLtOneErratum

end Papers.arxiv_2110_02191
