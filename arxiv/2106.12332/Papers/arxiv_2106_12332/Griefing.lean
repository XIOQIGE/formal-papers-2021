module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, Shyam Sridhar, "From Griefing to Stability in Blockchain Mining
   Economies", arXiv:2106.12332 (v1), https://arxiv.org/abs/2106.12332. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12332.EvolutionaryStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relative-Payoff Equilibria, Expenditure Bounds, Pairwise Griefing, and Break-Even Analysis

Evolutionary relative-payoff equilibria, aggregate mining expenditure bounds, pairwise griefing
analysis, and break-even over-mining loss maximization for `arXiv:2106.12332v1` (*From Griefing to
Stability in Blockchain Mining Economies* by Yun Kuen Cheung, Stefanos Leonardos, Georgios
Piliouras, and Shyam Sridhar), proved under standard Lean axioms. Re-exports
`Papers.arxiv_2106_12332.EvolutionaryStability`.

## Main declarations

- `Papers.arxiv_2106_12332.isNashEquilibriumOn_relativePayoff_iff_eq_nonGriefableAlloc`,
  `Papers.arxiv_2106_12332.networkGriefingFactor_nonGriefableAlloc_add_lt`,
  `Papers.arxiv_2106_12332.exists_counterexample_thm_grief_iii_heterogeneous`,
  `Papers.arxiv_2106_12332.not_thm_grief_iii_literal`: unique pure Nash equilibrium of
  `relativePayoff` at $y_i = \frac{n}{n-1} x_i^*$, bounded average upward griefing factor,
  homogeneous ESA specialization, and genuine-carrier counterexamples.
- `Papers.arxiv_2106_12332.totalExpenditure_nonGriefableAlloc_le_one`,
  `Papers.arxiv_2106_12332.totalExpenditure_nonGriefableAlloc_eq_one_iff`,
  `Papers.arxiv_2106_12332.indivGriefingFactor_gt_one_of_lt_nashAlloc`,
  `Papers.arxiv_2106_12332.miningPayoff_nashAlloc_own_loss_lt_peer_loss_of_lt_nashAlloc`,
  `Papers.arxiv_2106_12332.miningPayoff_update_nashAlloc_add_eq_zero_iff`,
  `Papers.arxiv_2106_12332.strictMonoOn_peer_loss_nashAlloc`,
  `Papers.arxiv_2106_12332.sum_peer_loss_nashAlloc_breakevenIncrease`,
  `Papers.arxiv_2106_12332.peer_loss_nashAlloc_le_of_le_breakevenIncrease`,
  `Papers.arxiv_2106_12332.exists_asymmetric_three_miner_griefing_witness`: Cauchy--Schwarz
  expenditure bounds, pairwise griefability, break-even over-mining analysis, and non-vacuity.

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{thm:grief}`(iii) and `\label{eq:yi}` (Section 2.3, line 237, Appendix A, lines 543–564);
  - `\label{rem:part2}`, and `\label{prop:breakeven}` (Section 2.3,
    lines 242–265, and Appendix A, lines 566–591).

## Formalization notes

- In `\label{thm:grief}`(iii) (lines 237, 548–552), letting $\Delta \to 0^+$ yields $c_i Y^2 \ge
  Y + y_j - y_i$ rather than pairwise equality, so `nonGriefableAlloc c` characterizes the unique
  Nash equilibrium of `relativePayoff c` with average upward griefing factor $< 1$, while failing
  literal pairwise non-griefability (`exists_counterexample_thm_grief_iii_homogeneous_uniqueness`,
  `exists_counterexample_thm_grief_iii_heterogeneous`, `not_thm_grief_iii_literal`). In
  `\label{rem:part2}` (line 244), the inline middle step writes $\frac{n-1}{n}$ for
  $\frac{n}{n-1}$, while the closed form for $E(y)$ and $E(x^*) = \frac{n-1}{n} E(y)$ (line 246)
  are exact.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_12332

variable {ι : Type*}

private lemma cast_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn; linarith

private lemma cast_sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := mod_cast hn; linarith

private lemma exists_ne_of_two_le_card [Fintype ι] (hn : 2 ≤ Fintype.card ι) :
    ∃ i j : ι, j ≠ i := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨i, j, hij.symm⟩

/-! ### 1. Evolutionary Relative-Payoff Equilibrium and Scaled Allocations -/

/-- Under active-miner participation, `nonGriefableAlloc c` assigns strictly positive effort to
every miner. -/
theorem nonGriefableAlloc_pos [Fintype ι] (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) :
    0 < nonGriefableAlloc c i := by
  rw [nonGriefableAlloc_apply]
  exact mul_pos (div_pos (cast_pos_of_two_le hn) (cast_sub_one_pos_of_two_le hn))
    (nashAlloc_pos hn hc hpart i)

/-- Aggregate effort at `nonGriefableAlloc c` equals $\frac{n}{(n - 1) c^*}$. -/
theorem totalAlloc_nonGriefableAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) :
    totalAlloc (nonGriefableAlloc c) =
      (Fintype.card ι : ℝ) / (((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c) := by
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [totalAlloc_def]
  simp_rw [nonGriefableAlloc_apply, ← Finset.mul_sum, ← totalAlloc_def,
    totalAlloc_nashAlloc hn hc]
  field_simp [hn1_pos.ne', hcStar.ne']

/-- Peer effort at `nonGriefableAlloc c` equals $\frac{n}{n - 1} X_{-i}^*$. -/
theorem otherAlloc_nonGriefableAlloc [Fintype ι] [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    otherAlloc (nonGriefableAlloc c) i =
      (Fintype.card ι : ℝ) * c i /
        (((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c ^ 2) := by
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [otherAlloc_def]
  simp_rw [nonGriefableAlloc_apply, ← Finset.mul_sum, ← otherAlloc_def,
    otherAlloc_nashAlloc hn hc i]
  field_simp [hn1_pos.ne', hcStar.ne']

private lemma relativePayoff_update_sub_eq_rescaled [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) (c y : ι → ℝ) (i : ι)
    (hother : 0 < otherAlloc y i) {y1 y2 : ℝ} (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    let scale := ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)
    relativePayoff c i (Function.update y i y1) - relativePayoff c i (Function.update y i y2) =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        (miningPayoff (fun k ↦ scale * c k) i (Function.update y i y1) -
          miningPayoff (fun k ↦ scale * c k) i (Function.update y i y2)) := by
  intro scale
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have h1_pos : 0 < y1 + otherAlloc y i := by linarith
  have h2_pos : 0 < y2 + otherAlloc y i := by linarith
  have hpeer_sum : ∀ z : ℝ,
      ∑ j ∈ Finset.univ.erase i, miningPayoff c j (Function.update y i z) =
        otherAlloc y i / (z + otherAlloc y i) - ∑ j ∈ Finset.univ.erase i, c j * y j := fun z ↦ by
    have hcongr : ∑ j ∈ Finset.univ.erase i, miningPayoff c j (Function.update y i z) =
        ∑ j ∈ Finset.univ.erase i, (y j / (z + otherAlloc y i) - c j * y j) :=
      Finset.sum_congr rfl fun j hj ↦
        miningPayoff_update_of_ne c y (Finset.ne_of_mem_erase hj) z
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_div, ← otherAlloc_def]
  rw [relativePayoff_def, relativePayoff_def, hpeer_sum y1, hpeer_sum y2,
    miningPayoff_update_self, miningPayoff_update_self,
    miningPayoff_update_self, miningPayoff_update_self]
  dsimp [scale]; field_simp [hn_pos.ne', hn1_pos.ne', h1_pos.ne', h2_pos.ne']; ring

private lemma nashAlloc_rescaled_cost [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    nashAlloc (fun k ↦ (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * c k) =
      nonGriefableAlloc c := by
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hthresh : equilibriumCostThreshold
      (fun k ↦ (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * c k) =
      (((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)) * equilibriumCostThreshold c := by
    rw [equilibriumCostThreshold_def, equilibriumCostThreshold_def, ← Finset.mul_sum, mul_div_assoc]
  ext i
  rw [nashAlloc_apply, hthresh, nonGriefableAlloc_apply, nashAlloc_apply]
  field_simp [hn_pos.ne', hn1_pos.ne', hcStar.ne']

/-- Complete characterization of pure-strategy Nash equilibria of the finite-population
evolutionary `relativePayoff` game on $[0, \infty)^\iota$: under active-miner participation,
`nonGriefableAlloc c` is the unique pure Nash equilibrium. -/
theorem isNashEquilibriumOn_relativePayoff_iff_eq_nonGriefableAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {y : ι → ℝ} :
    GameTheory.IsNashEquilibriumOn (miningStrategySet ι) (relativePayoff c) y ↔
      y = nonGriefableAlloc c := by
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  let scale : ℝ := ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ)
  have hscale_pos : 0 < scale := div_pos hn1_pos hn_pos
  let c' : ι → ℝ := fun k ↦ scale * c k
  have hc'_pos : ∀ k, 0 < c' k := fun k ↦ mul_pos hscale_pos (hc k)
  have hthresh : equilibriumCostThreshold c' = scale * equilibriumCostThreshold c := by
    rw [equilibriumCostThreshold_def, equilibriumCostThreshold_def, ← Finset.mul_sum, mul_div_assoc]
  have hpart' : ∀ k, c' k < equilibriumCostThreshold c' := fun k ↦ by
    rw [hthresh]; exact mul_lt_mul_of_pos_left (hpart k) hscale_pos
  have hnash_eq : nashAlloc c' = nonGriefableAlloc c := nashAlloc_rescaled_cost hn hc
  have hfac_pos : 0 < (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) := div_pos hn_pos hn1_pos
  constructor
  · intro hrel
    rw [GameTheory.isNashEquilibriumOn_iff] at hrel
    simp only [mem_miningStrategySet_iff] at hrel
    obtain ⟨hy_nonneg, hopt⟩ := hrel
    have hother_pos : ∀ i, 0 < otherAlloc y i := fun i ↦ by
      by_contra hle0
      have hother0 : otherAlloc y i = 0 :=
        le_antisymm (not_lt.mp hle0) (otherAlloc_nonneg hy_nonneg i)
      have hy_erase0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hy_nonneg j).mp
        (by rwa [← otherAlloc_def] : ∑ j ∈ Finset.univ.erase i, y j = 0)
      have hpeer0 : ∀ z : ℝ,
          ∑ j ∈ Finset.univ.erase i, miningPayoff c j (Function.update y i z) = 0 := fun z ↦
        Finset.sum_eq_zero fun j hj ↦ by
          rw [miningPayoff_update_of_ne c y (Finset.ne_of_mem_erase hj) z, hy_erase0 j hj]; simp
      by_cases hyi0 : y i = 0
      · have hrel_y0 : relativePayoff c i y = 0 := by
          rw [← Function.update_eq_self i y, relativePayoff_def, hpeer0 (y i),
            miningPayoff_update_self, hyi0]; simp
        have hz_pos : 0 < 1 / (2 * c i) := div_pos one_pos (mul_pos two_pos (hc i))
        have hle := hopt i (1 / (2 * c i)) hz_pos.le
        rw [relativePayoff_def, hpeer0 _, miningPayoff_update_self, hother0, add_zero,
          div_self hz_pos.ne', zero_div, sub_zero, hrel_y0] at hle
        have hcz : c i * (1 / (2 * c i)) = 1 / 2 := by field_simp [(hc i).ne']
        linarith
      · have hyi_pos : 0 < y i := lt_of_le_of_ne (hy_nonneg i) (Ne.symm hyi0)
        have hrel_y : relativePayoff c i y = 1 - c i * y i := by
          rw [← Function.update_eq_self i y, relativePayoff_def, hpeer0 (y i),
            miningPayoff_update_self, hother0, add_zero, div_self hyi_pos.ne']; simp
        have hle := hopt i (y i / 2) (half_pos hyi_pos).le
        rw [relativePayoff_def, hpeer0 _, miningPayoff_update_self, hother0, add_zero,
          div_self (half_pos hyi_pos).ne', zero_div, sub_zero, hrel_y] at hle
        linarith [mul_pos (hc i) hyi_pos]
    have hne_c' : IsMiningNashEquilibrium c' y := by
      rw [isMiningNashEquilibrium_iff]
      refine ⟨hy_nonneg, fun i z hz ↦ ?_⟩
      have hres := relativePayoff_update_sub_eq_rescaled hn c y i (hother_pos i) hz (hy_nonneg i)
      dsimp only at hres; rw [Function.update_eq_self] at hres
      have hsub_nonpos := sub_nonpos.mpr (hopt i z hz)
      rw [hres] at hsub_nonpos
      linarith [nonpos_of_mul_nonpos_right hsub_nonpos hfac_pos]
    rw [← hnash_eq]
    exact (isMiningNashEquilibrium_iff_eq_nashAlloc hn hc'_pos hpart').mp hne_c'
  · rintro rfl
    rw [← hnash_eq]
    obtain ⟨hy_nonneg, hopt'⟩ :=
      isMiningNashEquilibrium_iff.mp (isMiningNashEquilibrium_nashAlloc hn hc'_pos hpart')
    rw [GameTheory.isNashEquilibriumOn_iff]
    simp only [mem_miningStrategySet_iff]
    refine ⟨hy_nonneg, fun i z hz ↦ ?_⟩
    have hres := relativePayoff_update_sub_eq_rescaled hn c (nashAlloc c') i
      (otherAlloc_nashAlloc_pos hn hc'_pos i) hz (hy_nonneg i)
    dsimp only at hres; rw [Function.update_eq_self] at hres
    linarith [mul_nonpos_of_nonneg_of_nonpos hfac_pos.le (sub_nonpos.mpr (hopt' i z hz))]

/-- `nonGriefableAlloc c` is a pure-strategy Nash equilibrium of `relativePayoff c` on
`miningStrategySet ι`. -/
theorem isNashEquilibriumOn_relativePayoff_nonGriefableAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    GameTheory.IsNashEquilibriumOn (miningStrategySet ι) (relativePayoff c)
      (nonGriefableAlloc c) :=
  (isNashEquilibriumOn_relativePayoff_iff_eq_nonGriefableAlloc hn hc hpart).mpr rfl

/-- Global existence and uniqueness of a pure-strategy Nash equilibrium for `relativePayoff c` on
`[0, \infty)^\iota`. -/
theorem existsUnique_isNashEquilibriumOn_relativePayoff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    ∃! y, GameTheory.IsNashEquilibriumOn (miningStrategySet ι) (relativePayoff c) y :=
  ⟨nonGriefableAlloc c, isNashEquilibriumOn_relativePayoff_nonGriefableAlloc hn hc hpart,
    fun _ hy ↦ (isNashEquilibriumOn_relativePayoff_iff_eq_nonGriefableAlloc hn hc hpart).mp hy⟩

/-- Closed-form network griefing factor $\frac{n - 1}{1 + \Delta \sum_j c_j}$ at
`nonGriefableAlloc c` for any positive upward deviation $\Delta > 0$. -/
theorem networkGriefingFactor_nonGriefableAlloc_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) {Δ : ℝ} (hΔ : 0 < Δ) :
    networkGriefingFactor c (nonGriefableAlloc c) i (nonGriefableAlloc c i + Δ) =
      ((Fintype.card ι : ℝ) - 1) / (1 + Δ * ∑ j, c j) := by
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hcStar := equilibriumCostThreshold_pos hn hc
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  set Y := totalAlloc (nonGriefableAlloc c)
  have hY_eq : Y = (Fintype.card ι : ℝ) /
      (((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c) :=
    totalAlloc_nonGriefableAlloc hn hc
  have hY_pos : 0 < Y := by rw [hY_eq]; exact div_pos hn_pos (mul_pos hn1_pos hcStar)
  have hYΔ_pos : 0 < Y + Δ := by linarith
  have hsum_upd : nonGriefableAlloc c i + Δ + otherAlloc (nonGriefableAlloc c) i = Y + Δ := by
    have := self_add_otherAlloc (nonGriefableAlloc c) i; dsimp [Y]; linarith
  have hpeer_sum : ∑ j ∈ Finset.univ.erase i, (miningPayoff c j (nonGriefableAlloc c) -
        miningPayoff c j (Function.update (nonGriefableAlloc c) i (nonGriefableAlloc c i + Δ))) =
      otherAlloc (nonGriefableAlloc c) i * Δ / (Y * (Y + Δ)) := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, (miningPayoff c j (nonGriefableAlloc c) -
          miningPayoff c j (Function.update (nonGriefableAlloc c) i (nonGriefableAlloc c i + Δ))) =
        ∑ j ∈ Finset.univ.erase i, (nonGriefableAlloc c j * Δ / (Y * (Y + Δ))) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [miningPayoff_def, miningPayoff_update_of_ne _ _ (Finset.ne_of_mem_erase hj), hsum_upd]
        change nonGriefableAlloc c j / Y - c j * nonGriefableAlloc c j -
            (nonGriefableAlloc c j / (Y + Δ) - c j * nonGriefableAlloc c j) = _
        field_simp [hY_pos.ne', hYΔ_pos.ne']; ring
    rw [hcongr, ← Finset.sum_div, ← Finset.sum_mul, ← otherAlloc_def]
  have hown_loss : miningPayoff c i (nonGriefableAlloc c) -
        miningPayoff c i (Function.update (nonGriefableAlloc c) i (nonGriefableAlloc c i + Δ)) =
      Δ * (c i * Y * (Y + Δ) - otherAlloc (nonGriefableAlloc c) i) / (Y * (Y + Δ)) := by
    rw [miningPayoff_def, miningPayoff_update_self, hsum_upd]
    have hy_other : Y - nonGriefableAlloc c i = otherAlloc (nonGriefableAlloc c) i := by
      have := self_add_otherAlloc (nonGriefableAlloc c) i; dsimp [Y]; linarith
    change nonGriefableAlloc c i / Y - c i * nonGriefableAlloc c i -
        ((nonGriefableAlloc c i + Δ) / (Y + Δ) - c i * (nonGriefableAlloc c i + Δ)) = _
    rw [← hy_other]; field_simp [hY_pos.ne', hYΔ_pos.ne']; ring
  have hother_eq : otherAlloc (nonGriefableAlloc c) i = c i * Y / equilibriumCostThreshold c := by
    rw [otherAlloc_nonGriefableAlloc hn hc i, hY_eq]; field_simp [hn1_pos.ne', hcStar.ne']
  have hsum_c : ∑ j, c j = ((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c := by
    rw [equilibriumCostThreshold_def, mul_div_cancel₀ _ hn1_pos.ne']
  have hden1_pos : 0 < 1 + Δ * ∑ j, c j := by positivity
  have hnum_eq : c i * Y * (Y + Δ) - c i * Y / equilibriumCostThreshold c =
      c i * Y * (1 + Δ * (((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c)) /
        (((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c) := by
    rw [hY_eq]; field_simp [hn1_pos.ne', hcStar.ne']; ring
  rw [networkGriefingFactor_def, hpeer_sum, hown_loss, hother_eq, hsum_c, hnum_eq]
  field_simp [(hc i).ne', hY_pos.ne', hYΔ_pos.ne', hΔ.ne', hn1_pos.ne', hcStar.ne', hden1_pos.ne']

/-- At `nonGriefableAlloc c`, every positive upward deviation $\Delta > 0$ has network griefing
factor strictly below $n - 1$, i.e., average pairwise griefing factor strictly below $1$. -/
theorem networkGriefingFactor_nonGriefableAlloc_add_lt [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) {Δ : ℝ} (hΔ : 0 < Δ) :
    networkGriefingFactor c (nonGriefableAlloc c) i (nonGriefableAlloc c i + Δ) <
      (Fintype.card ι : ℝ) - 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  rw [networkGriefingFactor_nonGriefableAlloc_add hn hc i hΔ]
  exact div_lt_self (cast_sub_one_pos_of_two_le hn) (by have := mul_pos hΔ hsum_pos; linarith)

/-- In a symmetric mining game with unit cost $c_0 > 0$, `nonGriefableAlloc` coincides with the
unique Evolutionary Stable Allocation `symmetricAlloc ι (1 / (n * c₀))`. -/
theorem nonGriefableAlloc_symmetricAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    nonGriefableAlloc (symmetricAlloc ι c₀) =
      symmetricAlloc ι (1 / ((Fintype.card ι : ℝ) * c₀)) := by
  ext i
  rw [nonGriefableAlloc_apply, nashAlloc_symmetricAlloc hn hc₀ i, symmetricAlloc_apply]
  field_simp [(cast_pos_of_two_le hn).ne', (cast_sub_one_pos_of_two_le hn).ne', hc₀.ne']

/-- Among positive symmetric allocations in a homogeneous mining game, `nonGriefableAlloc` is the
unique individually rational allocation that is upward individually non-griefable. -/
theorem eq_nonGriefableAlloc_symmetricAlloc_iff_ir_and_not_upward [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c₀ s : ℝ} (hc₀ : 0 < c₀) (hs : 0 < s) (i₀ : ι) :
    symmetricAlloc ι s = nonGriefableAlloc (symmetricAlloc ι c₀) ↔
      0 ≤ miningPayoff (symmetricAlloc ι c₀) i₀ (symmetricAlloc ι s) ∧
        ¬ IsUpwardIndividuallyGriefable (symmetricAlloc ι c₀) (symmetricAlloc ι s) := by
  rw [nonGriefableAlloc_symmetricAlloc hn hc₀,
    ← isESA_iff_ir_and_not_isUpwardIndividuallyGriefable hn hc₀ hs i₀,
    isESA_symmetricAlloc_iff hn hc₀]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have h0 := congr_fun h i₀
  rwa [symmetricAlloc_apply, symmetricAlloc_apply] at h0

/-- Genuine-carrier counterexample on `Fin 2` ($c_0 = 1 / 4$): without individual rationality,
large symmetric efforts such as `symmetricAlloc (Fin 2) 100` are distinct from `nonGriefableAlloc`
($= 2$) yet remain upward individually non-griefable. -/
theorem exists_counterexample_thm_grief_iii_homogeneous_uniqueness :
    symmetricAlloc (Fin 2) 100 ≠ nonGriefableAlloc (symmetricAlloc (Fin 2) (1 / 4)) ∧
      ¬ IsUpwardIndividuallyGriefable (symmetricAlloc (Fin 2) (1 / 4))
        (symmetricAlloc (Fin 2) 100) := by
  refine ⟨?_, ?_⟩
  · rw [nonGriefableAlloc_symmetricAlloc (by decide) (by norm_num)]
    intro heq
    have h0 := congr_fun heq 0
    simp only [symmetricAlloc_apply, Fintype.card_fin] at h0; norm_num at h0
  · rw [not_isUpwardIndividuallyGriefable_symmetricAlloc_iff (by decide) (by norm_num)
      (by norm_num), Fintype.card_fin]; norm_num

/-- Genuine-carrier counterexample on `Fin 3` with heterogeneous costs $c = (1/5, 3/10, 2/5)$
($0 < c_i < 1$, $c_i < c^* = 9/20$): at $y = \mathrm{nonGriefableAlloc}(c)$ and $\Delta = 1/9 > 0$,
the pairwise griefing factor against miner $1$ equals $15/11 > 1$, so `nonGriefableAlloc c` is
upward individually griefable. -/
theorem exists_counterexample_thm_grief_iii_heterogeneous :
    ∃ c : Fin 3 → ℝ,
      2 ≤ Fintype.card (Fin 3) ∧ (∀ i, 0 < c i) ∧ (∀ i, c i < 1) ∧
      (∀ i, c i < equilibriumCostThreshold c) ∧
      let y := nonGriefableAlloc c
      indivGriefingFactor c y 0 1 (y 0 + 1 / 9) = 15 / 11 ∧
      IsUpwardIndividuallyGriefable c (nonGriefableAlloc c) ∧
      IsIndividuallyGriefable c (nonGriefableAlloc c) := by
  let c : Fin 3 → ℝ := ![1 / 5, 3 / 10, 2 / 5]
  have hc_pos : ∀ i, 0 < c i := by intro i; fin_cases i <;> norm_num [c]
  have hc_lt_one : ∀ i, c i < 1 := by intro i; fin_cases i <;> norm_num [c]
  have hcStar : equilibriumCostThreshold c = 9 / 20 := by
    rw [equilibriumCostThreshold_def, Fintype.card_fin, Fin.sum_univ_three]; norm_num [c]
  have hpart : ∀ i, c i < equilibriumCostThreshold c := by
    intro i; rw [hcStar]; fin_cases i <;> norm_num [c]
  let y : Fin 3 → ℝ := nonGriefableAlloc c
  have hy : y 0 = 50 / 27 ∧ y 1 = 10 / 9 ∧ y 2 = 10 / 27 := by
    change nonGriefableAlloc c 0 = 50 / 27 ∧ nonGriefableAlloc c 1 = 10 / 9 ∧
      nonGriefableAlloc c 2 = 10 / 27
    simp only [nonGriefableAlloc_apply, Fintype.card_fin, nashAlloc_apply, hcStar]; norm_num [c]
  obtain ⟨hy0, hy1, hy2⟩ := hy
  have htot_y : totalAlloc y = 10 / 3 := by
    rw [totalAlloc_def, Fin.sum_univ_three, hy0, hy1, hy2]; norm_num
  have hother_y0 : otherAlloc y 0 = 40 / 27 := by
    have h := otherAlloc_add_self y 0; rw [hy0, htot_y] at h; linarith
  have hgf : indivGriefingFactor c y 0 1 (y 0 + 1 / 9) = 15 / 11 := by
    rw [indivGriefingFactor_def, miningPayoff_update_of_ne _ _ (by decide : (1 : Fin 3) ≠ 0),
      miningPayoff_update_self, miningPayoff_def, miningPayoff_def, htot_y, hother_y0, hy0, hy1]
    norm_num [c]
  exact ⟨c, by decide, hc_pos, hc_lt_one, hpart, hgf,
    isUpwardIndividuallyGriefable_iff.mpr ⟨0, 1, by decide, 1 / 9, by norm_num,
      by rw [hgf]; norm_num⟩,
    isIndividuallyGriefable_iff.mpr ⟨0, 1, by decide, y 0 + 1 / 9,
      by rw [hy0]; norm_num, by linarith, by rw [hgf]; norm_num⟩⟩

/-- Disproof of literal uniqueness of upward individually non-griefable allocations across active
mining games, witnessed by the two distinct upward individually non-griefable allocations in
`exists_counterexample_thm_grief_iii_homogeneous_uniqueness`. -/
theorem not_thm_grief_iii_literal :
    ¬ (∀ (n : ℕ), 2 ≤ n → ∀ (c : Fin n → ℝ), (∀ i, 0 < c i) →
      (∀ i, c i < equilibriumCostThreshold c) →
      ∃! y, ¬ IsUpwardIndividuallyGriefable c y) := by
  intro h
  have hc_pos : ∀ i : Fin 2, 0 < symmetricAlloc (Fin 2) (1 / 4) i := fun _ ↦ by
    rw [symmetricAlloc_apply]; norm_num
  have hpart : ∀ i : Fin 2,
      symmetricAlloc (Fin 2) (1 / 4) i < equilibriumCostThreshold (symmetricAlloc (Fin 2) (1 / 4))
        :=
    fun _ ↦ by
      rw [symmetricAlloc_apply, equilibriumCostThreshold_def, Fintype.card_fin, Fin.sum_univ_two]
      simp only [symmetricAlloc_apply]; norm_num
  obtain ⟨y₀, _, huniq⟩ := h 2 (by decide) (symmetricAlloc (Fin 2) (1 / 4)) hc_pos hpart
  obtain ⟨hne, h100⟩ := exists_counterexample_thm_grief_iii_homogeneous_uniqueness
  have h2 : ¬ IsUpwardIndividuallyGriefable (symmetricAlloc (Fin 2) (1 / 4))
      (nonGriefableAlloc (symmetricAlloc (Fin 2) (1 / 4))) := by
    rw [nonGriefableAlloc_symmetricAlloc (by decide) (by norm_num),
      not_isUpwardIndividuallyGriefable_symmetricAlloc_iff (by decide) (by norm_num)
        (by rw [Fintype.card_fin]; norm_num)]
  exact hne ((huniq _ h100).trans (huniq _ h2).symm)

/-! ### 2. Aggregate Expenditure Bounds, Pairwise Griefability, and Break-Even Analysis -/

/-- Closed-form aggregate expenditure at `nashAlloc c`:
$E(x^*) = (n - 1)\left(1 - (n - 1)\frac{\sum_i c_i^2}{(\sum_i c_i)^2}\right)$. -/
theorem totalExpenditure_nashAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    totalExpenditure c (nashAlloc c) =
      ((Fintype.card ι : ℝ) - 1) *
        (1 - ((Fintype.card ι : ℝ) - 1) * (∑ i, c i ^ 2) / (∑ i, c i) ^ 2) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ i, c i := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hcongr : ∑ i, c i * nashAlloc c i =
      ∑ i, (c i / equilibriumCostThreshold c - c i ^ 2 / equilibriumCostThreshold c ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [nashAlloc_apply]; field_simp [hcStar.ne']
  rw [totalExpenditure_def, hcongr, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
    equilibriumCostThreshold_def]
  field_simp [(cast_sub_one_pos_of_two_le hn).ne', hsum_pos.ne']

/-- Under active-miner participation, aggregate expenditure at `nashAlloc c` is strictly
positive. -/
theorem totalExpenditure_nashAlloc_pos [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    0 < totalExpenditure c (nashAlloc c) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  rw [totalExpenditure_def]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hc i) (nashAlloc_pos hn hc hpart i))
    Finset.univ_nonempty

/-- Aggregate expenditure at `nonGriefableAlloc c` equals $\frac{n}{n - 1} E(x^*)$. -/
theorem totalExpenditure_nonGriefableAlloc_eq_mul [Fintype ι] (c : ι → ℝ) :
    totalExpenditure c (nonGriefableAlloc c) =
      ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1)) *
        totalExpenditure c (nashAlloc c) := by
  rw [totalExpenditure_def, totalExpenditure_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [nonGriefableAlloc_apply]; ring

/-- Closed-form aggregate expenditure at `nonGriefableAlloc c`:
$E(y) = n\left(1 - (n - 1)\frac{\sum_i c_i^2}{(\sum_i c_i)^2}\right)$. -/
theorem totalExpenditure_nonGriefableAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    totalExpenditure c (nonGriefableAlloc c) =
      (Fintype.card ι : ℝ) *
        (1 - ((Fintype.card ι : ℝ) - 1) * (∑ i, c i ^ 2) / (∑ i, c i) ^ 2) := by
  rw [totalExpenditure_nonGriefableAlloc_eq_mul, totalExpenditure_nashAlloc hn hc]
  field_simp [(cast_sub_one_pos_of_two_le hn).ne']

private lemma one_sub_totalExpenditure_nonGriefableAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    1 - totalExpenditure c (nonGriefableAlloc c) =
      ((Fintype.card ι : ℝ) - 1) * ((Fintype.card ι : ℝ) * ∑ i, (c i - meanCost c) ^ 2) /
        (∑ i, c i) ^ 2 := by
  have hn_pos := cast_pos_of_two_le hn
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ i, c i := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
  have hvar : (Fintype.card ι : ℝ) * (∑ i, c i ^ 2) - (∑ i, c i) ^ 2 =
      (Fintype.card ι : ℝ) * ∑ i, (c i - meanCost c) ^ 2 := by
    have hexp : ∑ i, (c i - meanCost c) ^ 2 =
        (∑ i, c i ^ 2) - 2 * meanCost c * (∑ i, c i) + (Fintype.card ι : ℝ) * meanCost c ^ 2 := by
      have hsub : ∑ i, (c i - meanCost c) ^ 2 =
          ∑ i, (c i ^ 2 - 2 * meanCost c * c i + meanCost c ^ 2) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexp, meanCost_def]; field_simp [hn_pos.ne']; ring
  rw [totalExpenditure_nonGriefableAlloc hn hc, ← hvar]
  field_simp [hsum_pos.ne']; ring

/-- Aggregate expenditure at `nonGriefableAlloc c` never exceeds the normalized block revenue $1$
(by the Cauchy--Schwarz inequality $(\sum_i c_i)^2 \le n \sum_i c_i^2$). -/
theorem totalExpenditure_nonGriefableAlloc_le_one [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    totalExpenditure c (nonGriefableAlloc c) ≤ 1 := by
  have hnonneg : 0 ≤ 1 - totalExpenditure c (nonGriefableAlloc c) := by
    rw [one_sub_totalExpenditure_nonGriefableAlloc hn hc]
    exact div_nonneg (mul_nonneg (cast_sub_one_pos_of_two_le hn).le
      (mul_nonneg (cast_pos_of_two_le hn).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      (sq_nonneg _)
  linarith

/-- Aggregate expenditure at `nonGriefableAlloc c` equals $1$ if and only if all miners have equal
unit costs ($\forall i\, j, c_i = c_j$). -/
theorem totalExpenditure_nonGriefableAlloc_eq_one_iff [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    totalExpenditure c (nonGriefableAlloc c) = 1 ↔ ∀ i j, c i = c j := by
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ i, c i := Finset.sum_pos (fun i _ ↦ hc i) Finset.univ_nonempty
  have hgap := one_sub_totalExpenditure_nonGriefableAlloc hn hc
  constructor
  · intro heq
    have hzero : 1 - totalExpenditure c (nonGriefableAlloc c) = 0 := by linarith
    rw [hgap, div_eq_zero_iff, or_iff_left (sq_pos_of_pos hsum_pos).ne',
      mul_eq_zero, or_iff_right hn1_pos.ne', mul_eq_zero, or_iff_right hn_pos.ne'] at hzero
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i - meanCost c)).mp hzero
    have hci_eq : ∀ i, c i = meanCost c := fun i ↦
      sub_eq_zero.mp (sq_eq_zero_iff.mp (hall0 i (Finset.mem_univ i)))
    exact fun i j ↦ by rw [hci_eq i, hci_eq j]
  · intro hall
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hsum_c : ∑ i, c i = (Fintype.card ι : ℝ) * c i₀ :=
      (Finset.sum_congr rfl fun i _ ↦ hall i i₀).trans (by simp [nsmul_eq_mul])
    have hmean : meanCost c = c i₀ := by
      rw [meanCost_def, hsum_c, mul_div_cancel_left₀ _ hn_pos.ne']
    have hsum0 : ∑ i, (c i - meanCost c) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [hmean, hall i i₀, sub_self, sq, mul_zero]
    rw [hsum0, mul_zero, mul_zero, zero_div] at hgap
    linarith

/-- Under active-miner participation, aggregate expenditure at `nashAlloc c` is strictly smaller
than aggregate expenditure at `nonGriefableAlloc c`. -/
theorem totalExpenditure_nashAlloc_lt_nonGriefableAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    totalExpenditure c (nashAlloc c) < totalExpenditure c (nonGriefableAlloc c) := by
  rw [totalExpenditure_nonGriefableAlloc_eq_mul]
  exact lt_mul_of_one_lt_left (totalExpenditure_nashAlloc_pos hn hc hpart)
    ((one_lt_div (cast_sub_one_pos_of_two_le hn)).mpr (by linarith))

/-- Aggregate expenditure at `nashAlloc c` is strictly below normalized block revenue $1$. -/
theorem totalExpenditure_nashAlloc_lt_one [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    totalExpenditure c (nashAlloc c) < 1 :=
  (totalExpenditure_nashAlloc_lt_nonGriefableAlloc hn hc hpart).trans_le
    (totalExpenditure_nonGriefableAlloc_le_one hn hc)

/-- Closed-form pairwise griefing factor $\frac{c^* - c_j}{\Delta c_i c^*}$ for an upward deviation
`nashAlloc c i + Δ` ($\Delta > 0$) against peer $j \neq i$. -/
theorem indivGriefingFactor_nashAlloc_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    indivGriefingFactor c (nashAlloc c) i j (nashAlloc c i + Δ) =
      (equilibriumCostThreshold c - c j) / (Δ * c i * equilibriumCostThreshold c) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden : 0 < 1 + equilibriumCostThreshold c * Δ := by positivity
  rw [indivGriefingFactor_def, miningPayoff_nashAlloc_peer_sub_update_add hn hc hji hΔ.le,
    miningPayoff_nashAlloc_sub_update_add hn hc i hΔ.le]
  field_simp [hΔ.ne', (hc i).ne', hcStar.ne', hden.ne']

/-- Exact characterization of when an upward deviation `nashAlloc c i + Δ` ($\Delta > 0$) inflicts
strictly greater utility loss on peer $j \neq i$ than on the deviator $i$:
$\mathrm{GF}_{ij} > 1 \iff \Delta < \frac{1 - c_j / c^*}{c_i}$. -/
theorem one_lt_indivGriefingFactor_nashAlloc_add_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    1 < indivGriefingFactor c (nashAlloc c) i j (nashAlloc c i + Δ) ↔
      Δ < (1 - c j / equilibriumCostThreshold c) / c i := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [indivGriefingFactor_nashAlloc_add hn hc hji hΔ,
    one_lt_div (mul_pos (mul_pos hΔ (hc i)) hcStar), lt_div_iff₀ (hc i)]
  have hrhs : (1 - c j / equilibriumCostThreshold c) * equilibriumCostThreshold c =
      equilibriumCostThreshold c - c j := by field_simp [hcStar.ne']
  rw [← hrhs, mul_lt_mul_iff_left₀ hcStar]

/-- Under active-miner participation, any upward increment $0 < \Delta \le x_j^*$ by miner $i$
yields pairwise griefing factor $\mathrm{GF}_{ij} > 1$ against peer $j \neq i$. -/
theorem indivGriefingFactor_gt_one_of_le_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ nashAlloc c j) :
    1 < indivGriefingFactor c (nashAlloc c) i j (nashAlloc c i + Δ) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hlt_bound : nashAlloc c j < (1 - c j / equilibriumCostThreshold c) / c i := by
    rw [nashAlloc_apply]
    exact div_lt_div_of_pos_left (sub_pos.mpr ((div_lt_one hcStar).mpr (hpart j))) (hc i) (hpart i)
  exact (one_lt_indivGriefingFactor_nashAlloc_add_iff hn hc hji hΔ_pos).mpr
    (hΔ_le.trans_lt hlt_bound)

/-- Under active-miner participation, every upward increment $0 < \Delta < x_j^*$ by miner $i$
inflicts strictly greater utility loss on peer $j \neq i$ than on miner $i$
($\mathrm{GF}_{ij} > 1$). -/
theorem indivGriefingFactor_gt_one_of_lt_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < nashAlloc c j) :
    1 < indivGriefingFactor c (nashAlloc c) i j (nashAlloc c i + Δ) :=
  indivGriefingFactor_gt_one_of_le_nashAlloc hn hc hpart hji hΔ_pos hΔ_lt.le

/-- Under active-miner participation, for every upward increment $0 < \Delta < x_j^*$ by miner $i$,
miner $i$'s own absolute utility loss is strictly smaller than peer $j$'s absolute utility loss. -/
theorem miningPayoff_nashAlloc_own_loss_lt_peer_loss_of_lt_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < nashAlloc c j) :
    miningPayoff c i (nashAlloc c) -
        miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) <
      miningPayoff c j (nashAlloc c) -
        miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden_pos : 0 < 1 + equilibriumCostThreshold c * Δ := by
    linarith [mul_nonneg hcStar.le hΔ_pos.le]
  have hown_pos : 0 < miningPayoff c i (nashAlloc c) -
      miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) := by
    rw [miningPayoff_nashAlloc_sub_update_add hn hc i hΔ_pos.le]
    exact div_pos (mul_pos (mul_pos (sq_pos_of_pos hΔ_pos) (hc i)) hcStar) hden_pos
  have hgf := indivGriefingFactor_gt_one_of_lt_nashAlloc hn hc hpart hji hΔ_pos hΔ_lt
  rwa [indivGriefingFactor_def, one_lt_div hown_pos] at hgf

/-- Under active-miner participation, `nashAlloc c` is upward individually griefable. -/
theorem isUpwardIndividuallyGriefable_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    IsUpwardIndividuallyGriefable c (nashAlloc c) := by
  obtain ⟨i, j, hji⟩ := exists_ne_of_two_le_card hn
  have hxj_pos := nashAlloc_pos hn hc hpart j
  exact isUpwardIndividuallyGriefable_iff.mpr ⟨i, j, hji, nashAlloc c j / 2, half_pos hxj_pos,
    indivGriefingFactor_gt_one_of_lt_nashAlloc hn hc hpart hji (half_pos hxj_pos)
      (half_lt_self hxj_pos)⟩

/-- Under active-miner participation, `nashAlloc c` is individually griefable. -/
theorem isIndividuallyGriefable_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    IsIndividuallyGriefable c (nashAlloc c) := by
  obtain ⟨i, j, hji, Δ, hΔ_pos, hgf⟩ :=
    isUpwardIndividuallyGriefable_iff.mp (isUpwardIndividuallyGriefable_nashAlloc hn hc hpart)
  have hxi_pos := nashAlloc_pos hn hc hpart i
  exact isIndividuallyGriefable_iff.mpr
    ⟨i, j, hji, nashAlloc c i + Δ, by linarith, by linarith, hgf⟩

/-- Every pure-strategy Nash equilibrium `xStar` under active-miner participation is individually
griefable. -/
theorem isIndividuallyGriefable_of_isMiningNashEquilibrium [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c xStar : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c)
    (hne : IsMiningNashEquilibrium c xStar) :
    IsIndividuallyGriefable c xStar := by
  rw [(isMiningNashEquilibrium_iff_eq_nashAlloc hn hc hpart).mp hne]
  exact isIndividuallyGriefable_nashAlloc hn hc hpart

/-- Under active-miner participation $c_i < c^*$, miner $i$'s break-even over-mining increment
$\Delta_i = \frac{1}{c_i} - \frac{1}{c^*}$ is strictly positive. -/
theorem breakevenIncrease_pos [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) :
    0 < breakevenIncrease c i := by
  rw [breakevenIncrease_def]
  exact sub_pos.mpr (div_lt_div_of_pos_left one_pos (hc i) (hpart i))

private lemma miningPayoff_update_nashAlloc_add_pos_factor [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∃ K > 0, miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) =
      K * (breakevenIncrease c i - Δ) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hx_pos := nashAlloc_pos hn hc hpart i
  have hden_pos : 0 < 1 + equilibriumCostThreshold c * Δ := by
    have := mul_nonneg hcStar.le hΔ; linarith
  refine ⟨c i * equilibriumCostThreshold c * (nashAlloc c i + Δ) /
      (1 + equilibriumCostThreshold c * Δ),
    div_pos (mul_pos (mul_pos (hc i) hcStar) (by linarith)) hden_pos, ?_⟩
  rw [miningPayoff_update_self, nashAlloc_add_otherAlloc_eq hn hc i Δ, breakevenIncrease_def]
  field_simp [(hc i).ne', hcStar.ne', hden_pos.ne']; ring

/-- Miner $i$'s payoff after increasing effort from `nashAlloc c` by $\Delta \ge 0$ equals zero if
and only if $\Delta = \mathrm{breakevenIncrease}(c, i)$. -/
theorem miningPayoff_update_nashAlloc_add_eq_zero_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) = 0 ↔
      Δ = breakevenIncrease c i := by
  obtain ⟨K, hK, heq⟩ := miningPayoff_update_nashAlloc_add_pos_factor hn hc hpart i hΔ
  rw [heq, mul_eq_zero, or_iff_right hK.ne', sub_eq_zero, eq_comm]

/-- Miner $i$'s payoff after increasing effort from `nashAlloc c` by $\Delta \ge 0$ remains
strictly positive if and only if $\Delta < \mathrm{breakevenIncrease}(c, i)$. -/
theorem miningPayoff_update_nashAlloc_add_pos_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    0 < miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) ↔
      Δ < breakevenIncrease c i := by
  obtain ⟨K, hK, heq⟩ := miningPayoff_update_nashAlloc_add_pos_factor hn hc hpart i hΔ
  rw [heq, mul_pos_iff_of_pos_left hK, sub_pos]

/-- Miner $i$'s payoff after increasing effort from `nashAlloc c` by $\Delta \ge 0$ becomes
strictly negative if and only if $\mathrm{breakevenIncrease}(c, i) < \Delta$. -/
theorem miningPayoff_update_nashAlloc_add_neg_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) < 0 ↔
      breakevenIncrease c i < Δ := by
  obtain ⟨K, hK, heq⟩ := miningPayoff_update_nashAlloc_add_pos_factor hn hc hpart i hΔ
  rw [heq, mul_neg_iff, or_iff_left (by intro ⟨h, _⟩; linarith), and_iff_right hK, sub_neg]

/-- More cost-efficient miners have strictly larger break-even over-mining budgets:
$\Delta_i < \Delta_j \iff c_j < c_i$. -/
theorem breakevenIncrease_lt_breakevenIncrease_iff [Fintype ι] {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (i j : ι) :
    breakevenIncrease c i < breakevenIncrease c j ↔ c j < c i := by
  rw [breakevenIncrease_def, breakevenIncrease_def, sub_lt_sub_iff_right,
    one_div_lt_one_div (hc i) (hc j)]

/-- Exact derivative $\frac{c_i}{(1 + c^* \Delta)^2}$ of the closed-form aggregate network loss
$\Delta \mapsto \frac{\Delta c_i}{1 + c^* \Delta}$ at $\Delta \ge 0$. -/
theorem hasDerivAt_peer_loss_formula [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    HasDerivAt (fun x ↦ x * c i / (1 + equilibriumCostThreshold c * x))
      (c i / (1 + equilibriumCostThreshold c * Δ) ^ 2) Δ := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden_pos : 0 < 1 + equilibriumCostThreshold c * Δ := by
    have := mul_nonneg hcStar.le hΔ; linarith
  have hdiv := ((hasDerivAt_id' Δ).mul_const (c i)).div
    (((hasDerivAt_id' Δ).const_mul (equilibriumCostThreshold c)).const_add 1) hden_pos.ne'
  have hsimp : (1 * c i * (1 + equilibriumCostThreshold c * Δ) -
      Δ * c i * (equilibriumCostThreshold c * 1)) /
      (1 + equilibriumCostThreshold c * Δ) ^ 2 =
      c i / (1 + equilibriumCostThreshold c * Δ) ^ 2 := by ring
  rwa [hsimp] at hdiv

/-- Exact positive derivative $\frac{c_i}{(1 + c^* \Delta)^2} > 0$ of the aggregate peer utility
loss with respect to $\Delta$ at every $\Delta \ge 0$. -/
theorem hasDerivAt_sum_peer_loss_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    HasDerivAt
      (fun x ↦ ∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + x))))
      (c i / (1 + equilibriumCostThreshold c * Δ) ^ 2) Δ ∧
      0 < c i / (1 + equilibriumCostThreshold c * Δ) ^ 2 := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden_pos : 0 < 1 + equilibriumCostThreshold c * Δ := by
    have := mul_nonneg hcStar.le hΔ; linarith
  have hopen : IsOpen {x : ℝ | 0 < 1 + equilibriumCostThreshold c * x} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id'))
  have hev :
      (fun x ↦ ∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + x)))) =ᶠ[nhds Δ]
        fun x ↦ x * c i / (1 + equilibriumCostThreshold c * x) := by
    filter_upwards [hopen.mem_nhds hden_pos] with x (hx : 0 < 1 + equilibriumCostThreshold c * x)
    exact sum_peer_loss_nashAlloc_add_of_ne_zero hn hc i hx.ne'
  exact ⟨(hasDerivAt_peer_loss_formula hn hc i hΔ).congr_of_eventuallyEq hev,
    div_pos (hc i) (sq_pos_of_pos hden_pos)⟩

private lemma strictMonoOn_linear_frac {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (fun Δ : ℝ ↦ Δ * a / (1 + b * Δ)) (Set.Ici 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hlt
  have h1 : 0 < 1 + b * Δ₁ := by have := mul_nonneg hb.le (Set.mem_Ici.mp hΔ₁); linarith
  have h2 : 0 < 1 + b * Δ₂ := by have := mul_nonneg hb.le (Set.mem_Ici.mp hΔ₂); linarith
  have hdiff : Δ₂ * a / (1 + b * Δ₂) - Δ₁ * a / (1 + b * Δ₁) =
      a * (Δ₂ - Δ₁) / ((1 + b * Δ₁) * (1 + b * Δ₂)) := by
    rw [div_sub_div _ _ h2.ne' h1.ne']; ring
  linarith [div_pos (mul_pos ha (sub_pos.mpr hlt)) (mul_pos h1 h2)]

/-- Aggregate peer utility loss is strictly increasing in miner $i$'s resource increment $\Delta$ on
$[0, \infty)$. -/
theorem strictMonoOn_sum_peer_loss_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    StrictMonoOn
      (fun Δ ↦ ∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ))))
      (Set.Ici 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hlt
  dsimp only
  rw [sum_peer_loss_nashAlloc_add hn hc i hΔ₁, sum_peer_loss_nashAlloc_add hn hc i hΔ₂]
  exact strictMonoOn_linear_frac (hc i) (equilibriumCostThreshold_pos hn hc) hΔ₁ hΔ₂ hlt

/-- Under active participation $c_j < c^*$, the individual utility loss inflicted on peer $j \neq i$
is strictly increasing in miner $i$'s resource increment $\Delta$ on $[0, \infty)$. -/
theorem strictMonoOn_peer_loss_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    {i j : ι} (hji : j ≠ i) (hj : c j < equilibriumCostThreshold c) :
    StrictMonoOn
      (fun Δ ↦ miningPayoff c j (nashAlloc c) -
        miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)))
      (Set.Ici 0) := by
  intro Δ₁ hΔ₁ Δ₂ hΔ₂ hlt
  dsimp only
  rw [miningPayoff_nashAlloc_peer_sub_update_add hn hc hji hΔ₁,
    miningPayoff_nashAlloc_peer_sub_update_add hn hc hji hΔ₂]
  exact strictMonoOn_linear_frac (sub_pos.mpr hj) (equilibriumCostThreshold_pos hn hc) hΔ₁ hΔ₂ hlt

/-- At the break-even increment $\Delta = \mathrm{breakevenIncrease}(c, i)$, the aggregate utility
loss inflicted on all peers $j \neq i$ equals miner $i$'s equilibrium spending $c_i x_i^*$. -/
theorem sum_peer_loss_nashAlloc_breakevenIncrease [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) :
    ∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j
            (Function.update (nashAlloc c) i (nashAlloc c i + breakevenIncrease c i))) =
      c i * nashAlloc c i := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [sum_peer_loss_nashAlloc_add hn hc i (breakevenIncrease_pos hc hpart i).le,
    breakevenIncrease_def, nashAlloc_apply]
  field_simp [(hc i).ne', hcStar.ne']; ring

/-- Over all non-loss-making resource increases $0 \le \Delta \le \Delta_i$, the aggregate peer
utility loss is bounded above by $c_i x_i^*$, achieving $c_i x_i^*$ uniquely at
$\Delta = \Delta_i$. -/
theorem sum_peer_loss_nashAlloc_le_of_le_breakevenIncrease [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι)
    {Δ : ℝ} (hΔ_nonneg : 0 ≤ Δ) (hΔ_le : Δ ≤ breakevenIncrease c i) :
    (∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ))) ≤
      c i * nashAlloc c i) ∧
    (∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ))) =
      c i * nashAlloc c i ↔ Δ = breakevenIncrease c i) := by
  have hmono := strictMonoOn_sum_peer_loss_nashAlloc hn hc i
  have hbi_mem : breakevenIncrease c i ∈ Set.Ici (0 : ℝ) := (breakevenIncrease_pos hc hpart i).le
  rw [← sum_peer_loss_nashAlloc_breakevenIncrease hn hc hpart i]
  refine ⟨hmono.monotoneOn hΔ_nonneg hbi_mem hΔ_le,
    ⟨fun heq ↦ by_contra fun hne ↦ (hmono hΔ_nonneg hbi_mem (lt_of_le_of_ne hΔ_le hne)).ne heq,
      fun h ↦ by rw [h]⟩⟩

/-- Over all non-loss-making resource increases $0 \le \Delta \le \Delta_i$, the individual utility
loss inflicted on each active peer $j \neq i$ is maximized uniquely at $\Delta = \Delta_i$. -/
theorem peer_loss_nashAlloc_le_of_le_breakevenIncrease [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ_nonneg : 0 ≤ Δ) (hΔ_le : Δ ≤ breakevenIncrease c i) :
    (miningPayoff c j (nashAlloc c) -
        miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) ≤
      miningPayoff c j (nashAlloc c) -
        miningPayoff c j
          (Function.update (nashAlloc c) i (nashAlloc c i + breakevenIncrease c i))) ∧
    (miningPayoff c j (nashAlloc c) -
        miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) =
      miningPayoff c j (nashAlloc c) -
        miningPayoff c j
          (Function.update (nashAlloc c) i (nashAlloc c i + breakevenIncrease c i)) ↔
      Δ = breakevenIncrease c i) := by
  have hmono := strictMonoOn_peer_loss_nashAlloc hn hc hji (hpart j)
  have hbi_mem : breakevenIncrease c i ∈ Set.Ici (0 : ℝ) := (breakevenIncrease_pos hc hpart i).le
  refine ⟨hmono.monotoneOn hΔ_nonneg hbi_mem hΔ_le,
    ⟨fun heq ↦ by_contra fun hne ↦ (hmono hΔ_nonneg hbi_mem (lt_of_le_of_ne hΔ_le hne)).ne heq,
      fun h ↦ by rw [h]⟩⟩

/-! ### 3. Joint Intended-Domain Non-Vacuity -/

/-- Concrete asymmetric 3-miner game $c = (1/5, 1/4, 3/10)$ on `Fin 3` jointly instantiating all
standing assumptions ($n \ge 2$, distinct normalized unit costs $0 < c_i < 1$, active-miner
participation $c_i < c^* = 3/8$), unique pure Nash equilibrium, network and upward individual
griefability, unique evolutionary `relativePayoff` Nash equilibrium, and strict expenditure chain
$0 < E(x^*) < E(y) < 1$. -/
theorem exists_asymmetric_three_miner_griefing_witness :
    ∃ c : Fin 3 → ℝ,
      2 ≤ Fintype.card (Fin 3) ∧
      Function.Injective c ∧
      (∀ i, 0 < c i) ∧
      (∀ i, c i < 1) ∧
      (∀ i, c i < equilibriumCostThreshold c) ∧
      (∃! x, IsMiningNashEquilibrium c x) ∧
      IsGriefable c (nashAlloc c) ∧
      IsUpwardIndividuallyGriefable c (nashAlloc c) ∧
      (∃! y, GameTheory.IsNashEquilibriumOn (miningStrategySet (Fin 3)) (relativePayoff c) y) ∧
      0 < totalExpenditure c (nashAlloc c) ∧
      totalExpenditure c (nashAlloc c) < totalExpenditure c (nonGriefableAlloc c) ∧
      totalExpenditure c (nonGriefableAlloc c) < 1 := by
  let c : Fin 3 → ℝ := ![1 / 5, 1 / 4, 3 / 10]
  have hn : 2 ≤ Fintype.card (Fin 3) := by decide
  have hinj : Function.Injective c := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [c] at hij ⊢ <;> norm_num at hij
  have hc_pos : ∀ i, 0 < c i := by intro i; fin_cases i <;> norm_num [c]
  have hc_lt_one : ∀ i, c i < 1 := by intro i; fin_cases i <;> norm_num [c]
  have hcStar : equilibriumCostThreshold c = 3 / 8 := by
    rw [equilibriumCostThreshold_def, Fintype.card_fin, Fin.sum_univ_three]; norm_num [c]
  have hpart : ∀ i, c i < equilibriumCostThreshold c := by
    intro i; rw [hcStar]; fin_cases i <;> norm_num [c]
  have hlt_one : totalExpenditure c (nonGriefableAlloc c) < 1 := by
    refine lt_of_le_of_ne (totalExpenditure_nonGriefableAlloc_le_one hn hc_pos) fun heq ↦ ?_
    have hall := (totalExpenditure_nonGriefableAlloc_eq_one_iff hn hc_pos).mp heq 0 1
    norm_num [c] at hall
  exact ⟨c, hn, hinj, hc_pos, hc_lt_one, hpart,
    existsUnique_isMiningNashEquilibrium hn hc_pos hpart,
    isGriefable_nashAlloc hn hc_pos hpart,
    isUpwardIndividuallyGriefable_nashAlloc hn hc_pos hpart,
    existsUnique_isNashEquilibriumOn_relativePayoff hn hc_pos hpart,
    totalExpenditure_nashAlloc_pos hn hc_pos hpart,
    totalExpenditure_nashAlloc_lt_nonGriefableAlloc hn hc_pos hpart,
    hlt_one⟩

end Papers.arxiv_2106_12332
