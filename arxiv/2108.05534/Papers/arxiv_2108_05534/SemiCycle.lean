module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mai Nam Phong, "Global behavior of positive
   solutions of a third order difference equations system", arXiv:2108.05534,
   https://arxiv.org/abs/2108.05534. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_05534.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Semi-Cycle Analysis of the Third-Order Difference Equation System

This module formalizes all semi-cycle, periodicity, and monotonicity results from Section 2 of
Mai Nam Phong, *Global behavior of positive solutions of a third order difference equations
system* (`arXiv:2108.05534`):

- **Lemma 2.1**: if there exists a joint semi-cycle of length at least two
  ending at $n_0 \ge 0$, then the consecutive semi-cycle starting at $n_0 + 1$ and every
  subsequent consecutive semi-cycle has at least three terms
  (`pos_semiCycle_ge_three_of_prev_neg`, `neg_semiCycle_ge_three_of_prev_pos`,
  `every_consecutive_semiCycle_ge_three`, `lemma_2_1_semiCycle_trichotomy`).
- **Lemma 2.2**: system `\eqref{E:pt1}` has no nontrivial $2$-periodic
  positive solutions (`lemma_2_2_no_nontrivial_two_periodic`).
- **Lemma 2.3a (`\label{L:bd3}`, first)**: every increasing positive solution satisfies
  $x_n \ge \alpha + 1$ and $y_n \ge \alpha + 1$ for all $n \ge 1$, and every strictly increasing
  positive solution is non-oscillatory (`lemma_2_3a_increasing_nonoscillatory`).
- **Lemma 2.3b (`\label{L:bd3}`, second)**: system `\eqref{E:pt1}` has no positive solution with
  an infinite negative semi-cycle (`lemma_2_3b_no_infinite_neg_semiCycle`).
- **Lemma 2.4**: system `\eqref{E:pt1}` has no nontrivial decreasing positive
  solutions: every decreasing positive solution satisfies $x_n = y_n = \alpha + 1$ for all
  $n \ge 1$ (`lemma_2_4_no_decreasing_nonoscillatory`).

## Main declarations

- `Papers.arxiv_2108_05534.pos_semiCycle_ge_three_of_prev_neg`
- `Papers.arxiv_2108_05534.neg_semiCycle_ge_three_of_prev_pos`
- `Papers.arxiv_2108_05534.every_consecutive_semiCycle_ge_three`
- `Papers.arxiv_2108_05534.lemma_2_1_semiCycle_trichotomy`
- `Papers.arxiv_2108_05534.lemma_2_2_no_nontrivial_two_periodic`
- `Papers.arxiv_2108_05534.lemma_2_3a_increasing_nonoscillatory`
- `Papers.arxiv_2108_05534.lemma_2_3b_no_infinite_neg_semiCycle`
- `Papers.arxiv_2108_05534.lemma_2_4_no_decreasing_nonoscillatory`

## Source correspondence

Corresponds to `Phonghptspht08_8_2021.tex`, Section 2:
- Lemma 2.1: `pos_semiCycle_ge_three_of_prev_neg`,
  `neg_semiCycle_ge_three_of_prev_pos`, `every_consecutive_semiCycle_ge_three`,
  `lemma_2_1_semiCycle_trichotomy`.
- Lemma 2.2: `lemma_2_2_no_nontrivial_two_periodic`.
- Lemma 2.3 (`\label{L:bd3}`, line 264): `lemma_2_3a_increasing_nonoscillatory`.
- Lemma 2.3 (`\label{L:bd3}`, line 275): `lemma_2_3b_no_infinite_neg_semiCycle`.
- Lemma 2.4: `lemma_2_4_no_decreasing_nonoscillatory`.

## Formalization Notes

None (note that the source TeX reuses `\label{L:bd3}` for the two consecutive lemmas on lines 264
and 275, formalized distinctly as `lemma_2_3a_increasing_nonoscillatory` and
`lemma_2_3b_no_infinite_neg_semiCycle`).
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2108_05534

/-! ### 1. Lemma 2.1: Semi-cycle length propagation -/

private lemma one_lt_rpow_div_of_lt {u v p : ℝ} (hu : 0 < u) (huv : u < v) (hp : 0 < p) :
    1 < v ^ p / u ^ p := by
  have up_pos : 0 < u ^ p := Real.rpow_pos_of_pos hu p
  rw [one_lt_div up_pos]
  exact Real.rpow_lt_rpow hu.le huv hp

private lemma rpow_div_lt_one_of_lt {u v p : ℝ} (hv : 0 < v) (hvu : v < u) (hp : 0 < p) :
    v ^ p / u ^ p < 1 := by
  have up_pos : 0 < u ^ p := Real.rpow_pos_of_pos (hv.trans hvu) p
  rw [div_lt_one up_pos]
  exact Real.rpow_lt_rpow hv.le hvu hp

/-- Case 1 of Lemma 2.1: if `n₀ ≥ 0` ends a negative phase of length at least two
(`x (n₀ - 1), x n₀ < α + 1` and `y (n₀ - 1), y n₀ < α + 1`) and `x (n₀ + 1), y (n₀ + 1) ≥ α + 1`,
then `x (n₀ + 2), y (n₀ + 2), x (n₀ + 3), y (n₀ + 3) > α + 1`. -/
theorem pos_semiCycle_ge_three_of_prev_neg {α p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) {n₀ : ℤ} (hn₀ : 0 ≤ n₀)
    (hx_m1 : x (n₀ - 1) < α + 1) (hx_0 : x n₀ < α + 1) (hx_1 : α + 1 ≤ x (n₀ + 1))
    (hy_m1 : y (n₀ - 1) < α + 1) (hy_0 : y n₀ < α + 1) (hy_1 : α + 1 ≤ y (n₀ + 1)) :
    α + 1 < x (n₀ + 2) ∧ α + 1 < y (n₀ + 2) ∧
      α + 1 < x (n₀ + 3) ∧ α + 1 < y (n₀ + 3) := by
  obtain ⟨_, hy_m1_pos⟩ := hsol.1 (n₀ - 1) (by omega)
  obtain ⟨hx_m1_pos, _⟩ := hsol.1 (n₀ - 1) (by omega)
  obtain ⟨hx_0_pos, hy_0_pos⟩ := hsol.1 n₀ (by omega)
  obtain ⟨hrec_x1, hrec_y1⟩ := hsol.2 (n₀ + 1) (by omega)
  have hidx1 : n₀ + 1 + 1 = n₀ + 2 := by omega
  have hidx1m : n₀ + 1 - 2 = n₀ - 1 := by omega
  rw [hidx1, hidx1m] at hrec_x1 hrec_y1
  have hx2 : α + 1 < x (n₀ + 2) := by
    rw [hrec_x1]
    linarith [one_lt_rpow_div_of_lt hy_m1_pos (hy_m1.trans_le hy_1) hp]
  have hy2 : α + 1 < y (n₀ + 2) := by
    rw [hrec_y1]
    linarith [one_lt_rpow_div_of_lt hx_m1_pos (hx_m1.trans_le hx_1) hq]
  obtain ⟨hrec_x2, hrec_y2⟩ := hsol.2 (n₀ + 2) (by omega)
  have hidx2 : n₀ + 2 + 1 = n₀ + 3 := by omega
  have hidx2m : n₀ + 2 - 2 = n₀ := by omega
  rw [hidx2, hidx2m] at hrec_x2 hrec_y2
  have hx3 : α + 1 < x (n₀ + 3) := by
    rw [hrec_x2]
    linarith [one_lt_rpow_div_of_lt hy_0_pos (hy_0.trans hy2) hp]
  have hy3 : α + 1 < y (n₀ + 3) := by
    rw [hrec_y2]
    linarith [one_lt_rpow_div_of_lt hx_0_pos (hx_0.trans hx2) hq]
  exact ⟨hx2, hy2, hx3, hy3⟩

/-- Case 2 of Lemma 2.1: if `n₀ ≥ 0` ends a positive phase of length at least two
(`x (n₀ - 1), x n₀ ≥ α + 1` and `y (n₀ - 1), y n₀ ≥ α + 1`) and `x (n₀ + 1), y (n₀ + 1) < α + 1`,
then `x (n₀ + 2), y (n₀ + 2), x (n₀ + 3), y (n₀ + 3) < α + 1`. -/
theorem neg_semiCycle_ge_three_of_prev_pos {α p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) {n₀ : ℤ} (hn₀ : 0 ≤ n₀)
    (hx_m1 : α + 1 ≤ x (n₀ - 1)) (hx_0 : α + 1 ≤ x n₀) (hx_1 : x (n₀ + 1) < α + 1)
    (hy_m1 : α + 1 ≤ y (n₀ - 1)) (hy_0 : α + 1 ≤ y n₀) (hy_1 : y (n₀ + 1) < α + 1) :
    x (n₀ + 2) < α + 1 ∧ y (n₀ + 2) < α + 1 ∧
      x (n₀ + 3) < α + 1 ∧ y (n₀ + 3) < α + 1 := by
  obtain ⟨hx_1_pos, hy_1_pos⟩ := hsol.1 (n₀ + 1) (by omega)
  obtain ⟨hrec_x1, hrec_y1⟩ := hsol.2 (n₀ + 1) (by omega)
  have hidx1 : n₀ + 1 + 1 = n₀ + 2 := by omega
  have hidx1m : n₀ + 1 - 2 = n₀ - 1 := by omega
  rw [hidx1, hidx1m] at hrec_x1 hrec_y1
  have hx2 : x (n₀ + 2) < α + 1 := by
    rw [hrec_x1]
    linarith [rpow_div_lt_one_of_lt hy_1_pos (hy_1.trans_le hy_m1) hp]
  have hy2 : y (n₀ + 2) < α + 1 := by
    rw [hrec_y1]
    linarith [rpow_div_lt_one_of_lt hx_1_pos (hx_1.trans_le hx_m1) hq]
  obtain ⟨hx_2_pos, hy_2_pos⟩ := hsol.1 (n₀ + 2) (by omega)
  obtain ⟨hrec_x2, hrec_y2⟩ := hsol.2 (n₀ + 2) (by omega)
  have hidx2 : n₀ + 2 + 1 = n₀ + 3 := by omega
  have hidx2m : n₀ + 2 - 2 = n₀ := by omega
  rw [hidx2, hidx2m] at hrec_x2 hrec_y2
  have hx3 : x (n₀ + 3) < α + 1 := by
    rw [hrec_x2]
    linarith [rpow_div_lt_one_of_lt hy_2_pos (hy2.trans_le hy_0) hp]
  have hy3 : y (n₀ + 3) < α + 1 := by
    rw [hrec_y2]
    linarith [rpow_div_lt_one_of_lt hx_2_pos (hx2.trans_le hx_0) hq]
  exact ⟨hx2, hy2, hx3, hy3⟩

/-- Inductive propagation along consecutive semi-cycles (Lemma 2.1): if `n₀ ≥ 0` is the final
term of a joint semi-cycle of length at least two (`s₀ + 1 ≤ n₀`) and `endPt : ℕ → ℤ` records the
endpoints of the consecutive finite semi-cycles starting at `n₀ + 1` (`endPt 0 = n₀`, and for every
`r : ℕ`, `{endPt r + 1, ..., endPt (r + 1)}` is a joint positive or negative semi-cycle), then
every consecutive semi-cycle `r + 1` has at least three terms (`endPt r + 3 ≤ endPt (r + 1)`). -/
theorem every_consecutive_semiCycle_ge_three {α p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    {s₀ n₀ : ℤ} (hn₀ : 0 ≤ n₀) (hlen₀ : s₀ + 1 ≤ n₀)
    (hprev : IsPosSemiCycle x y (α + 1) (α + 1) s₀ (some n₀) ∨
      IsNegSemiCycle x y (α + 1) (α + 1) s₀ (some n₀))
    (endPt : ℕ → ℤ) (hend0 : endPt 0 = n₀)
    (hchain : ∀ r : ℕ,
      IsPosSemiCycle x y (α + 1) (α + 1) (endPt r + 1) (some (endPt (r + 1))) ∨
      IsNegSemiCycle x y (α + 1) (α + 1) (endPt r + 1) (some (endPt (r + 1)))) :
    ∀ r : ℕ, (endPt r + 1) + 2 ≤ endPt (r + 1) := by
  let TransAt : ℤ → Prop := fun k ↦
    (x (k - 1) < α + 1 ∧ x k < α + 1 ∧ y (k - 1) < α + 1 ∧ y k < α + 1 ∧
      α + 1 ≤ x (k + 1) ∧ α + 1 ≤ y (k + 1)) ∨
    (α + 1 ≤ x (k - 1) ∧ α + 1 ≤ x k ∧ α + 1 ≤ y (k - 1) ∧ α + 1 ≤ y k ∧
      x (k + 1) < α + 1 ∧ y (k + 1) < α + 1)
  have hstep : ∀ k m : ℤ, 0 ≤ k → TransAt k →
      (IsPosSemiCycle x y (α + 1) (α + 1) (k + 1) (some m) ∨
        IsNegSemiCycle x y (α + 1) (α + 1) (k + 1) (some m)) →
      (k + 1) + 2 ≤ m ∧ TransAt m := by
    intro k m hk htk hsc
    rcases htk with ⟨hxm1, hx0, hym1, hy0, hx1, hy1⟩ | ⟨hxm1, hx0, hym1, hy0, hx1, hy1⟩
    · have ⟨hx2, _, hx3, _⟩ :=
        pos_semiCycle_ge_three_of_prev_neg hp hq hsol hk hxm1 hx0 hx1 hym1 hy0 hy1
      rcases hsc with hpos | hneg
      · have hm_ge : (k + 1) + 2 ≤ m := by
          have hm0 := hpos.1.2.1 m rfl
          have hx_mp1 := hpos.1.2.2.2.2 m rfl
          by_contra hlt
          have : m = k + 1 ∨ m = k + 2 := by omega
          rcases this with rfl | rfl
          · have : k + 1 + 1 = k + 2 := by omega
            rw [this] at hx_mp1; linarith
          · have : k + 2 + 1 = k + 3 := by omega
            rw [this] at hx_mp1; linarith
        refine ⟨hm_ge, Or.inr ⟨?_, ?_, ?_, ?_, hpos.1.2.2.2.2 m rfl, hpos.2.2.2.2.2 m rfl⟩⟩
        · exact hpos.1.2.2.1 (m - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega)
        · exact hpos.1.2.2.1 m (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl)
        · exact hpos.2.2.2.1 (m - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega)
        · exact hpos.2.2.2.1 m (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl)
      · have := hneg.1.2.2.1 (k + 1) le_rfl (fun _ hm' ↦ by cases hm'; exact hneg.1.2.1 m rfl)
        linarith
    · have ⟨hx2, _, hx3, _⟩ :=
        neg_semiCycle_ge_three_of_prev_pos hp hq hsol hk hxm1 hx0 hx1 hym1 hy0 hy1
      rcases hsc with hpos | hneg
      · have := hpos.1.2.2.1 (k + 1) le_rfl (fun _ hm' ↦ by cases hm'; exact hpos.1.2.1 m rfl)
        linarith
      · have hm_ge : (k + 1) + 2 ≤ m := by
          have hm0 := hneg.1.2.1 m rfl
          have hx_mp1 := hneg.1.2.2.2.2 m rfl
          by_contra hlt
          have : m = k + 1 ∨ m = k + 2 := by omega
          rcases this with rfl | rfl
          · have : k + 1 + 1 = k + 2 := by omega
            rw [this] at hx_mp1; linarith
          · have : k + 2 + 1 = k + 3 := by omega
            rw [this] at hx_mp1; linarith
        refine ⟨hm_ge, Or.inl ⟨?_, ?_, ?_, ?_, hneg.1.2.2.2.2 m rfl, hneg.2.2.2.2.2 m rfl⟩⟩
        · exact hneg.1.2.2.1 (m - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega)
        · exact hneg.1.2.2.1 m (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl)
        · exact hneg.2.2.2.1 (m - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega)
        · exact hneg.2.2.2.1 m (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl)
  have htrans0 : TransAt n₀ := by
    rcases hprev with hpos | hneg
    · right
      refine ⟨hpos.1.2.2.1 (n₀ - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega),
        hpos.1.2.2.1 n₀ (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl),
        hpos.2.2.2.1 (n₀ - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega),
        hpos.2.2.2.1 n₀ (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl),
        hpos.1.2.2.2.2 n₀ rfl, hpos.2.2.2.2.2 n₀ rfl⟩
    · left
      refine ⟨hneg.1.2.2.1 (n₀ - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega),
        hneg.1.2.2.1 n₀ (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl),
        hneg.2.2.2.1 (n₀ - 1) (by omega) (fun _ hm' ↦ by cases hm'; omega),
        hneg.2.2.2.1 n₀ (by omega) (fun _ hm' ↦ by cases hm'; exact le_rfl),
        hneg.1.2.2.2.2 n₀ rfl, hneg.2.2.2.2.2 n₀ rfl⟩
  suffices hinv : ∀ r : ℕ, 0 ≤ endPt r ∧ TransAt (endPt r) by
    intro r
    exact (hstep (endPt r) (endPt (r + 1)) (hinv r).1 (hinv r).2 (hchain r)).1
  intro r
  induction r with
  | zero =>
    rw [hend0]
    exact ⟨hn₀, htrans0⟩
  | succ r ih =>
    obtain ⟨hlen, htm⟩ := hstep (endPt r) (endPt (r + 1)) ih.1 ih.2 (hchain r)
    exact ⟨by omega, htm⟩

/-- Lemma 2.1: every positive solution `{(x_n, y_n)}_{n=-2}^∞` of `\eqref{E:pt1}`
either does not oscillate about `(α + 1, α + 1)` or oscillates about `(α + 1, α + 1)` with the
property that if there exists a joint semi-cycle of length at least two ending at `n₀ ≥ 0`, then
every consecutive semi-cycle has at least three terms. -/
theorem lemma_2_1_semiCycle_trichotomy {α p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) :
    ¬ OscillatesAbout x y (α + 1) (α + 1) ∨
      (OscillatesAbout x y (α + 1) (α + 1) ∧
        ∀ (s₀ n₀ : ℤ), 0 ≤ n₀ → s₀ + 1 ≤ n₀ →
          (IsPosSemiCycle x y (α + 1) (α + 1) s₀ (some n₀) ∨
            IsNegSemiCycle x y (α + 1) (α + 1) s₀ (some n₀)) →
          ∀ (endPt : ℕ → ℤ), endPt 0 = n₀ →
            (∀ r : ℕ,
              IsPosSemiCycle x y (α + 1) (α + 1) (endPt r + 1) (some (endPt (r + 1))) ∨
              IsNegSemiCycle x y (α + 1) (α + 1) (endPt r + 1) (some (endPt (r + 1)))) →
            ∀ r : ℕ, (endPt r + 1) + 2 ≤ endPt (r + 1)) := by
  by_cases hosc : OscillatesAbout x y (α + 1) (α + 1)
  · right
    exact ⟨hosc, fun s₀ n₀ hn₀ hlen₀ hprev endPt hend0 hchain r ↦
      every_consecutive_semiCycle_ge_three hp hq hsol hn₀ hlen₀ hprev endPt hend0 hchain r⟩
  · exact Or.inl hosc

/-! ### 2. Lemma 2.2: Absence of nontrivial 2-periodic solutions -/

/-- Lemma 2.2: system `\eqref{E:pt1}` has no nontrivial `2`-periodic positive
solutions; any positive solution satisfying `x (n + 2) = x n` and `y (n + 2) = y n` for all
`n ≥ -2` is identically equal to the positive equilibrium `(α + 1, α + 1)`. -/
theorem lemma_2_2_no_nontrivial_two_periodic {α p q : ℝ}
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    (hper : ∀ n : ℤ, -2 ≤ n → x (n + 2) = x n ∧ y (n + 2) = y n) :
    ∀ n : ℤ, -2 ≤ n → x n = α + 1 ∧ y n = α + 1 := by
  have heq_pos : ∀ k : ℤ, 1 ≤ k → x k = α + 1 ∧ y k = α + 1 := by
    intro k hk
    have hm1 : 0 ≤ k - 1 := by omega
    have hm3 : -2 ≤ k - 1 - 2 := by omega
    obtain ⟨hrec_x, hrec_y⟩ := hsol.2 (k - 1) hm1
    have hk_eq : k - 1 + 1 = k := by omega
    rw [hk_eq] at hrec_x hrec_y
    obtain ⟨hx_pos, hy_pos⟩ := hsol.1 (k - 1 - 2) hm3
    obtain ⟨hper_x, hper_y⟩ := hper (k - 1 - 2) hm3
    have hidx : k - 1 - 2 + 2 = k - 1 := by omega
    rw [hidx] at hper_x hper_y
    have hyp : y (k - 1 - 2) ^ p ≠ 0 := (Real.rpow_pos_of_pos hy_pos p).ne'
    have hxq : x (k - 1 - 2) ^ q ≠ 0 := (Real.rpow_pos_of_pos hx_pos q).ne'
    refine ⟨?_, ?_⟩
    · rw [hrec_x, hper_y, div_self hyp]
    · rw [hrec_y, hper_x, div_self hxq]
  intro n hn
  have h1 := hper n hn
  have h2 := hper (n + 2) (by omega)
  have hpos := heq_pos (n + 2 + 2) (by omega)
  exact ⟨by linarith [h1.1, h2.1, hpos.1], by linarith [h1.2, h2.2, hpos.2]⟩

/-! ### 3. Lemma 2.3a (`\label{L:bd3}`, first): Increasing solutions -/

/-- Lemma 2.3a (`\label{L:bd3}`, line 264): if a positive solution `{(x_n, y_n)}_{n=-2}^∞` of
`\eqref{E:pt1}` with `p, q > 0` is nondecreasing (`x m ≤ x n` and `y m ≤ y n` for `-2 ≤ m ≤ n`),
then `x n ≥ α + 1` and `y n ≥ α + 1` for all `n ≥ 1`. Moreover, if the solution is strictly
increasing, then `x n > α + 1` and `y n > α + 1` for all `n ≥ 1` and the solution does not
oscillate about `(α + 1, α + 1)`. -/
theorem lemma_2_3a_increasing_nonoscillatory {α p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    (hmono : ∀ m n : ℤ, -2 ≤ m → m ≤ n → x m ≤ x n ∧ y m ≤ y n) :
    (∀ n : ℤ, 1 ≤ n → α + 1 ≤ x n ∧ α + 1 ≤ y n) ∧
      ((∀ m n : ℤ, -2 ≤ m → m < n → x m < x n ∧ y m < y n) →
        (∀ n : ℤ, 1 ≤ n → α + 1 < x n ∧ α + 1 < y n) ∧
          ¬ OscillatesAbout x y (α + 1) (α + 1)) := by
  have hx1_ge : α + 1 ≤ x 1 := by
    obtain ⟨hrec_x, _⟩ := hsol.2 0 le_rfl
    simp only [zero_add, zero_sub] at hrec_x
    obtain ⟨_, hy_m2_pos⟩ := hsol.1 (-2) le_rfl
    have hy_le : y (-2) ≤ y 0 := (hmono (-2) 0 le_rfl (by omega)).2
    have hdiv : 1 ≤ y 0 ^ p / y (-2) ^ p := by
      rw [one_le_div (Real.rpow_pos_of_pos hy_m2_pos p)]
      exact Real.rpow_le_rpow hy_m2_pos.le hy_le hp.le
    linarith
  have hy1_ge : α + 1 ≤ y 1 := by
    obtain ⟨_, hrec_y⟩ := hsol.2 0 le_rfl
    simp only [zero_add, zero_sub] at hrec_y
    obtain ⟨hx_m2_pos, _⟩ := hsol.1 (-2) le_rfl
    have hx_le : x (-2) ≤ x 0 := (hmono (-2) 0 le_rfl (by omega)).1
    have hdiv : 1 ≤ x 0 ^ q / x (-2) ^ q := by
      rw [one_le_div (Real.rpow_pos_of_pos hx_m2_pos q)]
      exact Real.rpow_le_rpow hx_m2_pos.le hx_le hq.le
    linarith
  refine ⟨fun n hn ↦ ?_, fun hstrict ↦ ?_⟩
  · obtain ⟨hx_n, hy_n⟩ := hmono 1 n (by omega) hn
    exact ⟨hx1_ge.trans hx_n, hy1_ge.trans hy_n⟩
  · have hx1_gt : α + 1 < x 1 := by
      obtain ⟨hrec_x, _⟩ := hsol.2 0 le_rfl
      simp only [zero_add, zero_sub] at hrec_x
      obtain ⟨_, hy_m2_pos⟩ := hsol.1 (-2) le_rfl
      have hy_lt : y (-2) < y 0 := (hstrict (-2) 0 le_rfl (by omega)).2
      linarith [one_lt_rpow_div_of_lt hy_m2_pos hy_lt hp]
    have hy1_gt : α + 1 < y 1 := by
      obtain ⟨_, hrec_y⟩ := hsol.2 0 le_rfl
      simp only [zero_add, zero_sub] at hrec_y
      obtain ⟨hx_m2_pos, _⟩ := hsol.1 (-2) le_rfl
      have hx_lt : x (-2) < x 0 := (hstrict (-2) 0 le_rfl (by omega)).1
      linarith [one_lt_rpow_div_of_lt hx_m2_pos hx_lt hq]
    have hgt_all : ∀ n : ℤ, 1 ≤ n → α + 1 < x n ∧ α + 1 < y n := by
      intro n hn
      rcases eq_or_lt_of_le hn with rfl | hgt
      · exact ⟨hx1_gt, hy1_gt⟩
      · obtain ⟨hx_n, hy_n⟩ := hstrict 1 n (by omega) hgt
        exact ⟨hx1_gt.trans hx_n, hy1_gt.trans hy_n⟩
    refine ⟨hgt_all, ?_⟩
    rintro (hosc_x | hosc_y)
    · obtain ⟨l, m, hl, hm, hprod⟩ := hosc_x 1
      have hxl : 0 < x (l : ℤ) - (α + 1) :=
        sub_pos.mpr (hgt_all (l : ℤ) (Int.ofNat_le.mpr hl)).1
      have hxm : 0 < x (m : ℤ) - (α + 1) :=
        sub_pos.mpr (hgt_all (m : ℤ) (Int.ofNat_le.mpr hm)).1
      linarith [mul_pos hxl hxm]
    · obtain ⟨l, m, hl, hm, hprod⟩ := hosc_y 1
      have hyl : 0 < y (l : ℤ) - (α + 1) :=
        sub_pos.mpr (hgt_all (l : ℤ) (Int.ofNat_le.mpr hl)).2
      have hym : 0 < y (m : ℤ) - (α + 1) :=
        sub_pos.mpr (hgt_all (m : ℤ) (Int.ofNat_le.mpr hm)).2
      linarith [mul_pos hyl hym]

/-! ### 4. Lemma 2.3b (`\label{L:bd3}`, second): Absence of infinite negative semi-cycles -/

/-- Lemma 2.3b (`\label{L:bd3}`, line 275): system `\eqref{E:pt1}` has no positive solution with
an infinite negative semi-cycle (no non-oscillatory negative solution). -/
theorem lemma_2_3b_no_infinite_neg_semiCycle {α p q : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y) :
    ¬ ∃ N : ℤ, -2 ≤ N ∧ ∀ n : ℤ, N ≤ n → x n < α + 1 ∧ y n < α + 1 := by
  rintro ⟨N, hN, hneg⟩
  have hstep_dec : ∀ n : ℤ, N + 2 ≤ n → x n < x (n - 2) ∧ y n < y (n - 2) := by
    intro n hn
    obtain ⟨hrec_xp1, hrec_yp1⟩ := hsol.2 n (by omega)
    obtain ⟨hx_p1_lt, hy_p1_lt⟩ := hneg (n + 1) (by omega)
    obtain ⟨hx2_pos, hy2_pos⟩ := hsol.1 (n - 2) (by omega)
    have hy_div' : y n ^ p / y (n - 2) ^ p < 1 := by linarith
    have hx_div' : x n ^ q / x (n - 2) ^ q < 1 := by linarith
    rw [div_lt_one (Real.rpow_pos_of_pos hy2_pos p)] at hy_div'
    rw [div_lt_one (Real.rpow_pos_of_pos hx2_pos q)] at hx_div'
    have hy_n_lt : y n < y (n - 2) := by
      by_contra hge; push Not at hge
      linarith [Real.rpow_le_rpow hy2_pos.le hge hp.le]
    have hx_n_lt : x n < x (n - 2) := by
      by_contra hge; push Not at hge
      linarith [Real.rpow_le_rpow hx2_pos.le hge hq.le]
    exact ⟨hx_n_lt, hy_n_lt⟩
  let M : ℕ := (max N 1 + 4).toNat
  let xe : ℕ → ℝ := fun k ↦ x (2 * ((k + M : ℕ) : ℤ))
  let xo : ℕ → ℝ := fun k ↦ x (2 * ((k + M : ℕ) : ℤ) + 1)
  let ye : ℕ → ℝ := fun k ↦ y (2 * ((k + M : ℕ) : ℤ))
  let yo : ℕ → ℝ := fun k ↦ y (2 * ((k + M : ℕ) : ℤ) + 1)
  have hxe_anti : Antitone xe := antitone_nat_of_succ_le fun k ↦ by
    have idx : 2 * (((k + 1 + M : ℕ) : ℤ)) - 2 = 2 * ((k + M : ℕ) : ℤ) := by push_cast; ring
    have hle := (hstep_dec (2 * (((k + 1 + M : ℕ) : ℤ))) (by omega)).1.le
    rwa [idx] at hle
  have hxo_anti : Antitone xo := antitone_nat_of_succ_le fun k ↦ by
    have idx : (2 * (((k + 1 + M : ℕ) : ℤ)) + 1) - 2 = 2 * ((k + M : ℕ) : ℤ) + 1 := by
      push_cast; ring
    have hle := (hstep_dec (2 * (((k + 1 + M : ℕ) : ℤ)) + 1) (by omega)).1.le
    rwa [idx] at hle
  have hye_anti : Antitone ye := antitone_nat_of_succ_le fun k ↦ by
    have idx : 2 * (((k + 1 + M : ℕ) : ℤ)) - 2 = 2 * ((k + M : ℕ) : ℤ) := by push_cast; ring
    have hle := (hstep_dec (2 * (((k + 1 + M : ℕ) : ℤ))) (by omega)).2.le
    rwa [idx] at hle
  have hyo_anti : Antitone yo := antitone_nat_of_succ_le fun k ↦ by
    have idx : (2 * (((k + 1 + M : ℕ) : ℤ)) + 1) - 2 = 2 * ((k + M : ℕ) : ℤ) + 1 := by
      push_cast; ring
    have hle := (hstep_dec (2 * (((k + 1 + M : ℕ) : ℤ)) + 1) (by omega)).2.le
    rwa [idx] at hle
  have hxe_bdd : BddBelow (Set.range xe) :=
    ⟨α, by rintro _ ⟨k, rfl⟩; exact (hsol.gt_alpha (by omega)).1.le⟩
  have hxo_bdd : BddBelow (Set.range xo) :=
    ⟨α, by rintro _ ⟨k, rfl⟩; exact (hsol.gt_alpha (by omega)).1.le⟩
  have hye_bdd : BddBelow (Set.range ye) :=
    ⟨α, by rintro _ ⟨k, rfl⟩; exact (hsol.gt_alpha (by omega)).2.le⟩
  have hyo_bdd : BddBelow (Set.range yo) :=
    ⟨α, by rintro _ ⟨k, rfl⟩; exact (hsol.gt_alpha (by omega)).2.le⟩
  set a₁ : ℝ := ⨅ k, xe k
  set a₂ : ℝ := ⨅ k, xo k
  set b₁ : ℝ := ⨅ k, ye k
  set b₂ : ℝ := ⨅ k, yo k
  have hlim_xe : Tendsto xe atTop (𝓝 a₁) := tendsto_atTop_ciInf hxe_anti hxe_bdd
  have hlim_xo : Tendsto xo atTop (𝓝 a₂) := tendsto_atTop_ciInf hxo_anti hxo_bdd
  have hlim_ye : Tendsto ye atTop (𝓝 b₁) := tendsto_atTop_ciInf hye_anti hye_bdd
  have _ := tendsto_atTop_ciInf hyo_anti hyo_bdd
  have hb₁_pos : 0 < b₁ :=
    hα.trans_le (le_ciInf fun k ↦ (hsol.gt_alpha (by omega)).2.le)
  have hrec_xo : ∀ k : ℕ, xo (k + 1) = α + ye (k + 1) ^ p / ye k ^ p := by
    intro k
    obtain ⟨hx_eq, _⟩ := hsol.2 (2 * (((k + 1 + M : ℕ) : ℤ))) (by omega)
    have idx2 : 2 * (((k + 1 + M : ℕ) : ℤ)) - 2 = 2 * ((k + M : ℕ) : ℤ) := by push_cast; ring
    dsimp only [xo, ye]
    rw [hx_eq, idx2]
  have hlim_rhs : Tendsto (fun k : ℕ ↦ α + ye (k + 1) ^ p / ye k ^ p) atTop
      (𝓝 (α + b₁ ^ p / b₁ ^ p)) := by
    have hye_s : Tendsto (fun k : ℕ ↦ ye (k + 1)) atTop (𝓝 b₁) :=
      hlim_ye.comp (tendsto_add_atTop_nat 1)
    have hp1 : Tendsto (fun k : ℕ ↦ ye (k + 1) ^ p) atTop (𝓝 (b₁ ^ p)) :=
      hye_s.rpow_const (Or.inl hb₁_pos.ne')
    have hp0 : Tendsto (fun k : ℕ ↦ ye k ^ p) atTop (𝓝 (b₁ ^ p)) :=
      hlim_ye.rpow_const (Or.inl hb₁_pos.ne')
    exact tendsto_const_nhds.add (hp1.div hp0 (Real.rpow_pos_of_pos hb₁_pos p).ne')
  have hlim_xo_s : Tendsto (fun k : ℕ ↦ xo (k + 1)) atTop (𝓝 a₂) :=
    hlim_xo.comp (tendsto_add_atTop_nat 1)
  have ha₂_eq : a₂ = α + 1 := by
    have heq := tendsto_nhds_unique hlim_xo_s (hlim_rhs.congr fun k ↦ (hrec_xo k).symm)
    rwa [div_self (Real.rpow_pos_of_pos hb₁_pos p).ne'] at heq
  have ha₂_le : a₂ ≤ xo 0 := ciInf_le hxo_bdd 0
  have hxo0_lt : xo 0 < α + 1 := (hneg (2 * ((0 + M : ℕ) : ℤ) + 1) (by omega)).1
  linarith

/-! ### 5. Lemma 2.4: Absence of nontrivial decreasing solutions -/

/-- Lemma 2.4: system `\eqref{E:pt1}` has no nontrivial decreasing positive
solutions: if a positive solution `{(x_n, y_n)}_{n=-2}^∞` with `α, p, q > 0` is nonincreasing
(`x n ≤ x m` and `y n ≤ y m` for `-2 ≤ m ≤ n`), then `x n = α + 1` and `y n = α + 1` for all
`n ≥ 1`. In particular, no strictly decreasing positive solution exists. -/
theorem lemma_2_4_no_decreasing_nonoscillatory {α p q : ℝ} (hα : 0 < α) (hp : 0 < p) (hq : 0 < q)
    {x y : ℤ → ℝ} (hsol : IsPositiveSolution α p q x y)
    (hanti : ∀ m n : ℤ, -2 ≤ m → m ≤ n → x n ≤ x m ∧ y n ≤ y m) :
    (∀ n : ℤ, 1 ≤ n → x n = α + 1 ∧ y n = α + 1) ∧
      ¬ (∀ m n : ℤ, -2 ≤ m → m < n → x n < x m ∧ y n < y m) := by
  have hle_eq : ∀ n : ℤ, 1 ≤ n → x n ≤ α + 1 ∧ y n ≤ α + 1 := by
    intro n hn
    obtain ⟨hrec_x, hrec_y⟩ := hsol.2 (n - 1) (by omega)
    have hn_eq : n - 1 + 1 = n := by omega
    have hm3 : n - 1 - 2 = n - 3 := by omega
    rw [hn_eq, hm3] at hrec_x hrec_y
    obtain ⟨hx3_pos, hy3_pos⟩ := hsol.1 (n - 3) (by omega)
    obtain ⟨hx_le, hy_le⟩ := hanti (n - 3) (n - 1) (by omega) (by omega)
    have hdiv_y : y (n - 1) ^ p / y (n - 3) ^ p ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hy3_pos p)]
      exact Real.rpow_le_rpow (hsol.1 (n - 1) (by omega)).2.le hy_le hp.le
    have hdiv_x : x (n - 1) ^ q / x (n - 3) ^ q ≤ 1 := by
      rw [div_le_one (Real.rpow_pos_of_pos hx3_pos q)]
      exact Real.rpow_le_rpow (hsol.1 (n - 1) (by omega)).1.le hx_le hq.le
    exact ⟨by linarith, by linarith⟩
  have heq_all : ∀ n : ℤ, 1 ≤ n → x n = α + 1 ∧ y n = α + 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨n₀, hn₀, hne⟩ := hnot
    have hex_both : ∃ N : ℤ, -2 ≤ N ∧ ∀ n : ℤ, N ≤ n → x n < α + 1 ∧ y n < α + 1 := by
      rcases lt_or_eq_of_le (hle_eq n₀ hn₀).1 with hx_lt | hx_eq
      · by_cases hy_all : ∀ k : ℤ, n₀ ≤ k → y k = α + 1
        · obtain ⟨hrec_x, _⟩ := hsol.2 (n₀ + 2) (by omega)
          have h1 : n₀ + 2 + 1 = n₀ + 3 := by omega
          have h2 : n₀ + 2 - 2 = n₀ := by omega
          rw [h1, h2, hy_all (n₀ + 2) (by omega), hy_all n₀ le_rfl] at hrec_x
          have hp0 : (α + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos (by linarith : 0 < α + 1) p).ne'
          rw [div_self hp0] at hrec_x
          have hanti_x : x (n₀ + 3) ≤ x n₀ := (hanti n₀ (n₀ + 3) (by omega) (by omega)).1
          linarith
        · push Not at hy_all
          obtain ⟨k₁, hk₁, hy_ne⟩ := hy_all
          have hy_lt : y k₁ < α + 1 :=
            lt_of_le_of_ne (hle_eq k₁ (by omega)).2 hy_ne
          refine ⟨max n₀ k₁, by omega, fun n hn ↦ ?_⟩
          exact ⟨(hanti n₀ n (by omega) (by omega)).1.trans_lt hx_lt,
            (hanti k₁ n (by omega) (by omega)).2.trans_lt hy_lt⟩
      · have hy_lt : y n₀ < α + 1 :=
          lt_of_le_of_ne (hle_eq n₀ hn₀).2 (fun hy_eq ↦ hne hx_eq hy_eq)
        by_cases hx_all : ∀ k : ℤ, n₀ ≤ k → x k = α + 1
        · obtain ⟨_, hrec_y⟩ := hsol.2 (n₀ + 2) (by omega)
          have h1 : n₀ + 2 + 1 = n₀ + 3 := by omega
          have h2 : n₀ + 2 - 2 = n₀ := by omega
          rw [h1, h2, hx_all (n₀ + 2) (by omega), hx_all n₀ le_rfl] at hrec_y
          have hq0 : (α + 1) ^ q ≠ 0 := (Real.rpow_pos_of_pos (by linarith : 0 < α + 1) q).ne'
          rw [div_self hq0] at hrec_y
          have hanti_y : y (n₀ + 3) ≤ y n₀ := (hanti n₀ (n₀ + 3) (by omega) (by omega)).2
          linarith
        · push Not at hx_all
          obtain ⟨k₁, hk₁, hx_ne⟩ := hx_all
          have hx_lt : x k₁ < α + 1 :=
            lt_of_le_of_ne (hle_eq k₁ (by omega)).1 hx_ne
          refine ⟨max n₀ k₁, by omega, fun n hn ↦ ?_⟩
          exact ⟨(hanti k₁ n (by omega) (by omega)).1.trans_lt hx_lt,
            (hanti n₀ n (by omega) (by omega)).2.trans_lt hy_lt⟩
    exact lemma_2_3b_no_infinite_neg_semiCycle hα hp hq hsol hex_both
  refine ⟨heq_all, fun hstrict ↦ ?_⟩
  have h1 := (heq_all 1 le_rfl).1
  have h2 := (heq_all 2 (by omega)).1
  have hlt := (hstrict 1 2 (by omega) (by omega)).1
  linarith

end Papers.arxiv_2108_05534
