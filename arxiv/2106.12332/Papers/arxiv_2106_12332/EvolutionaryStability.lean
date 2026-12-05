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

public import Papers.arxiv_2106_12332.StrategicEquilibrium

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Evolutionary Stability and Nash-Equilibrium Griefability

Single-blockchain evolutionary stability, symmetric griefability characterizations, and instability
and griefability of pure-strategy Nash equilibria for `arXiv:2106.12332v1` (*From Griefing to
Stability in Blockchain Mining Economies* by Yun Kuen Cheung, Stefanos Leonardos, Georgios
Piliouras, and Shyam Sridhar), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_12332.isESA_iff_signed_loss_lt`,
  `Papers.arxiv_2106_12332.isESA_symmetricAlloc_iff`,
  `Papers.arxiv_2106_12332.isESA_iff_ir_and_not_isUpwardIndividuallyGriefable`,
  `Papers.arxiv_2106_12332.exists_counterexample_lem_equivalent_downward`,
  `Papers.arxiv_2106_12332.not_lem_equivalent_literal`: signed-loss equivalence, closed-form
  $x_{\mathrm{ESA}} = \frac{1}{n c_0}$, upward non-griefability plus individual rationality, and
  refutation of the literal downward-deviation equivalence.
- `Papers.arxiv_2106_12332.not_isESA_nashAlloc_symmetricAlloc`,
  `Papers.arxiv_2106_12332.exists_deviator_relative_gain_nashAlloc_symmetricAlloc`,
  `Papers.arxiv_2106_12332.miningPayoff_sub_lt_update_nashAlloc_add`,
  `Papers.arxiv_2106_12332.networkGriefingFactor_nashAlloc_add`,
  `Papers.arxiv_2106_12332.griefingFactorSup_nashAlloc`,
  `Papers.arxiv_2106_12332.isGriefable_nashAlloc`,
  `Papers.arxiv_2106_12332.relativePayoff_lt_update_nashAlloc_add`,
  `Papers.arxiv_2106_12332.exists_add_relativePayoff_lt_update_nashAlloc`,
  `Papers.arxiv_2106_12332.tendsto_networkGriefingFactor_nashAlloc_nhdsGT_zero`,
  `Papers.arxiv_2106_12332.tendsto_sum_peer_loss_nashAlloc_nhdsGT_zero`: instability and
  griefability of the pure Nash equilibrium, pairwise and aggregate relative-payoff improvement,
  and $\Delta \to 0^+$ asymptotics.

## Source correspondence

- `Griefing_arxiv.tex`, `arXiv:2106.12332v1`:
  - `\label{lem:equivalent}` and `\label{eq:char}` (Section 2.2, lines 211–222);
  - `\label{thm:grief}`(i)–(ii), and unlabelled small-increment remark (Section 2.3, lines 230–241,
    and Appendix A, lines 519–542).

## Formalization notes

- In `\label{lem:equivalent}` (line 220), dividing by $\Pi_i(x_{\mathrm{ESA}}) - \Pi_i(x',
  x_{\mathrm{ESA},-i})$ reverses the inequality on profitable downward deviations $x' <
  x_{\mathrm{ESA}}$ (`exists_counterexample_lem_equivalent_downward`,
  `not_lem_equivalent_literal`); restricting to upward deviations with $\Pi_i(s) \ge 0$ gives
  `isESA_iff_ir_and_not_isUpwardIndividuallyGriefable`.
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

/-! ### 1. Evolutionary Stable Allocations and Symmetric Griefability -/

/-- Under homogeneous costs `symmetricAlloc ι c₀`, all miners receive identical payoffs at any
symmetric allocation `symmetricAlloc ι s`. -/
theorem miningPayoff_symmetricAlloc_eq [Fintype ι] (c₀ s : ℝ) (i j : ι) :
    miningPayoff (symmetricAlloc ι c₀) i (symmetricAlloc ι s) =
      miningPayoff (symmetricAlloc ι c₀) j (symmetricAlloc ι s) := by
  simp [miningPayoff_def]

/-- Closed-form individual payoff $\frac{1}{n} - c_0 s$ at a nonzero symmetric allocation
`symmetricAlloc ι s` under homogeneous unit cost $c_0$. -/
theorem miningPayoff_symmetricAlloc [Fintype ι] (hn : 1 ≤ Fintype.card ι) (c₀ : ℝ)
    {s : ℝ} (hs : s ≠ 0) (i : ι) :
    miningPayoff (symmetricAlloc ι c₀) i (symmetricAlloc ι s) =
      1 / (Fintype.card ι : ℝ) - c₀ * s := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  rw [miningPayoff_def, symmetricAlloc_apply, symmetricAlloc_apply, totalAlloc_symmetricAlloc]
  field_simp [hn_pos.ne', hs]

/-- Exact signed-loss equivalence for Evolutionary Stable Allocations in a symmetric mining game:
`xEsa` is an ESA iff it is nonnegative and every distinct unilateral deviation $x_i \ge 0$ inflicts
a strictly smaller signed utility loss on each peer $j \neq i$ than on the deviator $i$. -/
theorem isESA_iff_signed_loss_lt [Fintype ι] [DecidableEq ι] {c₀ xEsa : ℝ} :
    IsESA (symmetricAlloc ι c₀) xEsa ↔
      0 ≤ xEsa ∧
        ∀ i j : ι, j ≠ i → ∀ xi : ℝ, 0 ≤ xi → xi ≠ xEsa →
          miningPayoff (symmetricAlloc ι c₀) j (symmetricAlloc ι xEsa) -
              miningPayoff (symmetricAlloc ι c₀) j
                (Function.update (symmetricAlloc ι xEsa) i xi) <
            miningPayoff (symmetricAlloc ι c₀) i (symmetricAlloc ι xEsa) -
              miningPayoff (symmetricAlloc ι c₀) i
                (Function.update (symmetricAlloc ι xEsa) i xi) := by
  rw [isESA_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun j ↦
    imp_congr_right fun _ ↦ forall_congr' fun xi ↦ imp_congr_right fun _ ↦
    imp_congr_right fun _ ↦ ?_
  have hsymm := miningPayoff_symmetricAlloc_eq (ι := ι) c₀ xEsa i j
  constructor <;> intro h <;> linarith

private lemma symmetricAlloc_peer_sub_deviator_payoff [Fintype ι] [DecidableEq ι]
    (c₀ s : ℝ) {i j : ι} (hji : j ≠ i) {xi : ℝ}
    (hD : xi + ((Fintype.card ι : ℝ) - 1) * s ≠ 0) :
    miningPayoff (symmetricAlloc ι c₀) j (Function.update (symmetricAlloc ι s) i xi) -
        miningPayoff (symmetricAlloc ι c₀) i (Function.update (symmetricAlloc ι s) i xi) =
      (xi - s) * (c₀ * (xi + ((Fintype.card ι : ℝ) - 1) * s) - 1) /
        (xi + ((Fintype.card ι : ℝ) - 1) * s) := by
  rw [miningPayoff_update_of_ne _ _ hji, miningPayoff_update_self]
  simp only [symmetricAlloc_apply, otherAlloc_symmetricAlloc]
  generalize xi + ((Fintype.card ι : ℝ) - 1) * s = D at hD ⊢
  field_simp [hD]; ring

/-- Complete closed-form characterization of Evolutionary Stable Allocations in a symmetric mining
game with $n \ge 2$ miners and unit cost $c_0 > 0$: $x_{\mathrm{ESA}} = \frac{1}{n c_0}$ is the
unique ESA. -/
theorem isESA_symmetricAlloc_iff [Fintype ι] [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {xEsa : ℝ} :
    IsESA (symmetricAlloc ι c₀) xEsa ↔ xEsa = 1 / ((Fintype.card ι : ℝ) * c₀) := by
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  rw [isESA_iff]
  constructor
  · rintro ⟨hx0, hesa⟩
    obtain ⟨i, j, hji⟩ := exists_ne_of_two_le_card hn
    by_cases hs0 : xEsa = 0
    · subst hs0
      let xi : ℝ := 1 / (2 * c₀)
      have hxi_pos : 0 < xi := div_pos one_pos (mul_pos two_pos hc₀)
      have hlt := hesa i j hji xi hxi_pos.le hxi_pos.ne'
      rw [miningPayoff_update_self, miningPayoff_update_of_ne _ _ hji] at hlt
      simp only [symmetricAlloc_apply, otherAlloc_symmetricAlloc, mul_zero, add_zero, zero_div,
        sub_zero, div_self hxi_pos.ne'] at hlt
      have hcxi : c₀ * xi = 1 / 2 := by dsimp [xi]; field_simp [hc₀.ne']
      linarith
    · have hs_pos : 0 < xEsa := lt_of_le_of_ne hx0 (Ne.symm hs0)
      by_contra hne_esa
      rcases lt_or_gt_of_ne hne_esa with hlt_esa | hgt_esa
      · have hncs : (Fintype.card ι : ℝ) * c₀ * xEsa < 1 := by
          have := (lt_div_iff₀ (mul_pos hn_pos hc₀)).mp hlt_esa; linarith
        let xi : ℝ := 1 / c₀ - ((Fintype.card ι : ℝ) - 1) * xEsa
        have hxi_gt : xEsa < xi := by
          dsimp [xi]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hc₀]; linarith
        have hD_pos : 0 < xi + ((Fintype.card ι : ℝ) - 1) * xEsa := by
          have := mul_pos hn1_pos hs_pos; linarith
        have hlt := hesa i j hji xi (by linarith) hxi_gt.ne'
        have hdiff := symmetricAlloc_peer_sub_deviator_payoff c₀ xEsa hji hD_pos.ne'
        have hsum_eq : xi + ((Fintype.card ι : ℝ) - 1) * xEsa = 1 / c₀ := by dsimp [xi]; ring
        rw [hsum_eq, mul_one_div_cancel hc₀.ne', sub_self, mul_zero, zero_div] at hdiff
        linarith
      · have hncs : 1 < (Fintype.card ι : ℝ) * c₀ * xEsa := by
          have := (div_lt_iff₀ (mul_pos hn_pos hc₀)).mp hgt_esa; linarith
        let xi : ℝ := max 0 (1 / c₀ - ((Fintype.card ι : ℝ) - 1) * xEsa)
        have hxi_lt : xi < xEsa := max_lt hs_pos (by
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hc₀]; linarith)
        have hD_pos : 0 < xi + ((Fintype.card ι : ℝ) - 1) * xEsa := by
          have := le_max_left 0 (1 / c₀ - ((Fintype.card ι : ℝ) - 1) * xEsa)
          have := mul_pos hn1_pos hs_pos; linarith
        have hD_ge : 1 ≤ c₀ * (xi + ((Fintype.card ι : ℝ) - 1) * xEsa) := by
          have hge : 1 / c₀ ≤ xi + ((Fintype.card ι : ℝ) - 1) * xEsa := by
            have := le_max_right 0 (1 / c₀ - ((Fintype.card ι : ℝ) - 1) * xEsa); linarith
          have := (div_le_iff₀ hc₀).mp hge; linarith
        have hlt := hesa i j hji xi (le_max_left _ _) hxi_lt.ne
        have hdiff := symmetricAlloc_peer_sub_deviator_payoff c₀ xEsa hji hD_pos.ne'
        have hnum :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxi_lt.le) (sub_nonneg.mpr hD_ge)
        linarith [div_nonpos_of_nonpos_of_nonneg hnum hD_pos.le]
  · rintro rfl
    set s := 1 / ((Fintype.card ι : ℝ) * c₀)
    have hs_pos : 0 < s := div_pos one_pos (mul_pos hn_pos hc₀)
    refine ⟨hs_pos.le, fun i j hji xi hxi hne ↦ ?_⟩
    have hD_pos : 0 < xi + ((Fintype.card ι : ℝ) - 1) * s := by
      have := mul_pos hn1_pos hs_pos; linarith
    have hdiff := symmetricAlloc_peer_sub_deviator_payoff c₀ s hji hD_pos.ne'
    have hcD : c₀ * (xi + ((Fintype.card ι : ℝ) - 1) * s) - 1 = c₀ * (xi - s) := by
      dsimp [s]; field_simp [hn_pos.ne', hc₀.ne']; ring
    have hsq : (xi - s) * (c₀ * (xi - s)) = c₀ * (xi - s) ^ 2 := by ring
    rw [hcD, hsq] at hdiff
    have hpos := div_pos (mul_pos hc₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) hD_pos
    linarith

/-- Whenever `xEsa` is an ESA of a symmetric mining game and a deviation $x_i \neq x_{\mathrm{ESA}}$
strictly reduces the deviating miner's own payoff, the pairwise griefing factor against every peer
$j \neq i$ is strictly less than $1$. -/
theorem indivGriefingFactor_lt_one_of_isESA_of_costly [Fintype ι] [DecidableEq ι]
    {c₀ xEsa : ℝ} (hesa : IsESA (symmetricAlloc ι c₀) xEsa) {i j : ι} (hji : j ≠ i)
    {xi : ℝ} (hxi : 0 ≤ xi) (hne : xi ≠ xEsa)
    (hcostly :
      miningPayoff (symmetricAlloc ι c₀) i (Function.update (symmetricAlloc ι xEsa) i xi) <
        miningPayoff (symmetricAlloc ι c₀) i (symmetricAlloc ι xEsa)) :
    indivGriefingFactor (symmetricAlloc ι c₀) (symmetricAlloc ι xEsa) i j xi < 1 := by
  rw [indivGriefingFactor_def]
  exact (div_lt_one (sub_pos.mpr hcostly)).mpr
    ((isESA_iff_signed_loss_lt.mp hesa).2 i j hji xi hxi hne)

private lemma symmetricAlloc_own_loss_add [Fintype ι] [DecidableEq ι]
    (hn : 1 ≤ Fintype.card ι) (c₀ : ℝ) {s : ℝ} (hs : 0 < s) (i : ι) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    miningPayoff (symmetricAlloc ι c₀) i (symmetricAlloc ι s) -
        miningPayoff (symmetricAlloc ι c₀) i (Function.update (symmetricAlloc ι s) i (s + Δ)) =
      Δ * (c₀ * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ) -
        ((Fintype.card ι : ℝ) - 1)) /
        ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hns_pos : 0 < (Fintype.card ι : ℝ) * s + Δ := by have := mul_pos hn_pos hs; linarith
  have hsum_eq : s + Δ + otherAlloc (symmetricAlloc ι s) i = (Fintype.card ι : ℝ) * s + Δ := by
    rw [otherAlloc_symmetricAlloc]; ring
  rw [miningPayoff_symmetricAlloc hn c₀ hs.ne' i, miningPayoff_update_self,
    symmetricAlloc_apply, hsum_eq]
  field_simp [hn_pos.ne', hns_pos.ne']
  ring

private lemma symmetricAlloc_peer_loss_add [Fintype ι] [DecidableEq ι]
    (hn : 1 ≤ Fintype.card ι) (c₀ : ℝ) {s : ℝ} (hs : 0 < s) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    miningPayoff (symmetricAlloc ι c₀) j (symmetricAlloc ι s) -
        miningPayoff (symmetricAlloc ι c₀) j (Function.update (symmetricAlloc ι s) i (s + Δ)) =
      Δ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hns_pos : 0 < (Fintype.card ι : ℝ) * s + Δ := by have := mul_pos hn_pos hs; linarith
  have hsum_eq : s + Δ + otherAlloc (symmetricAlloc ι s) i = (Fintype.card ι : ℝ) * s + Δ := by
    rw [otherAlloc_symmetricAlloc]; ring
  rw [miningPayoff_symmetricAlloc hn c₀ hs.ne' j, miningPayoff_update_of_ne _ _ hji,
    symmetricAlloc_apply, symmetricAlloc_apply, hsum_eq]
  field_simp [hn_pos.ne', hns_pos.ne']
  ring

private lemma one_lt_symmetricAlloc_loss_factor [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c₀ s : ℝ} (hc₀ : 0 < c₀) (hs_ge : 1 / ((Fintype.card ι : ℝ) * c₀) ≤ s)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    1 < c₀ * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ) -
      ((Fintype.card ι : ℝ) - 1) := by
  have hn_pos := cast_pos_of_two_le hn
  have hncs : 1 ≤ (Fintype.card ι : ℝ) * c₀ * s := by
    have := (div_le_iff₀ (mul_pos hn_pos hc₀)).mp hs_ge; linarith
  have hcΔ := mul_pos (mul_pos hc₀ hn_pos) hΔ
  have hns : (Fintype.card ι : ℝ) ≤
      c₀ * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s) := by
    have : c₀ * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s) =
        (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * c₀ * s) := by ring
    rw [this]; exact le_mul_of_one_le_right hn_pos.le hncs
  linarith

/-- Every upward unilateral deviation $s + \Delta$ ($\Delta > 0$) from a symmetric effort
$s \ge \frac{1}{n c_0}$ strictly reduces the deviating miner's own payoff. -/
theorem miningPayoff_update_symmetricAlloc_add_lt [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c₀ s : ℝ} (hc₀ : 0 < c₀)
    (hs_ge : 1 / ((Fintype.card ι : ℝ) * c₀) ≤ s) (i : ι) {Δ : ℝ} (hΔ : 0 < Δ) :
    miningPayoff (symmetricAlloc ι c₀) i (Function.update (symmetricAlloc ι s) i (s + Δ)) <
      miningPayoff (symmetricAlloc ι c₀) i (symmetricAlloc ι s) := by
  have hn_pos := cast_pos_of_two_le hn
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos one_pos (mul_pos hn_pos hc₀)) hs_ge
  have hloss := symmetricAlloc_own_loss_add (by omega) c₀ hs_pos i hΔ.le
  have hA := one_lt_symmetricAlloc_loss_factor hn hc₀ hs_ge hΔ
  have hden_pos : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ) :=
    mul_pos hn_pos (by have := mul_pos hn_pos hs_pos; linarith)
  linarith [div_pos (mul_pos hΔ (zero_lt_one.trans hA)) hden_pos]

/-- Upward individual non-griefability characterization for positive symmetric allocations:
`symmetricAlloc ι s` ($s > 0$) is upward individually non-griefable if and only if
$s \ge \frac{1}{n c_0}$. -/
theorem not_isUpwardIndividuallyGriefable_symmetricAlloc_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c₀ s : ℝ} (hc₀ : 0 < c₀) (hs : 0 < s) :
    ¬ IsUpwardIndividuallyGriefable (symmetricAlloc ι c₀) (symmetricAlloc ι s) ↔
      1 / ((Fintype.card ι : ℝ) * c₀) ≤ s := by
  have hn_pos := cast_pos_of_two_le hn
  rw [isUpwardIndividuallyGriefable_iff]
  push Not
  constructor
  · intro hnot
    by_contra hlt_s
    rw [not_le] at hlt_s
    obtain ⟨i, j, hji⟩ := exists_ne_of_two_le_card hn
    have hB_lt : c₀ * (Fintype.card ι : ℝ) ^ 2 * s < (Fintype.card ι : ℝ) := by
      have := (lt_div_iff₀ (mul_pos hn_pos hc₀)).mp hlt_s; nlinarith
    let M : ℝ := max ((Fintype.card ι : ℝ) - 1) (c₀ * (Fintype.card ι : ℝ) ^ 2 * s)
    have hM_lt : M < (Fintype.card ι : ℝ) := max_lt (by linarith) hB_lt
    have hM_ge_B : c₀ * (Fintype.card ι : ℝ) ^ 2 * s ≤ M := le_max_right _ _
    have hM_ge_n1 : (Fintype.card ι : ℝ) - 1 ≤ M := le_max_left _ _
    let Δ : ℝ := ((M + (Fintype.card ι : ℝ)) / 2 - c₀ * (Fintype.card ι : ℝ) ^ 2 * s) /
      (c₀ * (Fintype.card ι : ℝ))
    have hΔ_pos : 0 < Δ := div_pos (by linarith) (mul_pos hc₀ hn_pos)
    have hle_one := hnot i j hji Δ hΔ_pos
    rw [symmetricAlloc_apply] at hle_one
    set A := (M + (Fintype.card ι : ℝ)) / 2 - ((Fintype.card ι : ℝ) - 1)
    have hA_pos : 0 < A := by dsimp [A]; linarith
    have hA_lt_one : A < 1 := by dsimp [A]; linarith
    have hA_eq : c₀ * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ) -
        ((Fintype.card ι : ℝ) - 1) = A := by
      dsimp [Δ, A]
      field_simp [(mul_pos hc₀ hn_pos).ne']; ring
    have hden_pos : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ) :=
      mul_pos hn_pos (by have := mul_pos hn_pos hs; linarith)
    have hgf : indivGriefingFactor (symmetricAlloc ι c₀) (symmetricAlloc ι s) i j (s + Δ) =
        1 / A := by
      rw [indivGriefingFactor_def, symmetricAlloc_peer_loss_add (by omega) c₀ hs hji hΔ_pos.le,
        symmetricAlloc_own_loss_add (by omega) c₀ hs i hΔ_pos.le, hA_eq]
      field_simp [hΔ_pos.ne', hden_pos.ne', hA_pos.ne']
    rw [hgf] at hle_one
    linarith [(one_lt_div hA_pos).mpr hA_lt_one]
  · intro hs_ge i j hji Δ hΔ
    rw [symmetricAlloc_apply]
    set A := c₀ * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ) -
      ((Fintype.card ι : ℝ) - 1)
    have hA_gt_one : 1 < A := one_lt_symmetricAlloc_loss_factor hn hc₀ hs_ge hΔ
    have hA_pos : 0 < A := by linarith
    have hden_pos : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ) :=
      mul_pos hn_pos (by have := mul_pos hn_pos hs; linarith)
    rw [indivGriefingFactor_def, symmetricAlloc_peer_loss_add (by omega) c₀ hs hji hΔ.le,
      symmetricAlloc_own_loss_add (by omega) c₀ hs i hΔ.le]
    have hgf : (Δ / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ))) /
        (Δ * A / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * s + Δ))) = 1 / A := by
      field_simp [hΔ.ne', hden_pos.ne', hA_pos.ne']
    rw [hgf]
    exact div_le_one_of_le₀ hA_gt_one.le hA_pos.le

/-- Repaired characterization of Evolutionary Stable Allocations in a symmetric mining game: a
positive symmetric allocation `symmetricAlloc ι s` ($s > 0$) is an ESA if and only if it is
individually rational ($\Pi_{i_0}(s) \ge 0$) and upward individually non-griefable. -/
theorem isESA_iff_ir_and_not_isUpwardIndividuallyGriefable [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c₀ s : ℝ} (hc₀ : 0 < c₀) (hs : 0 < s) (i₀ : ι) :
    IsESA (symmetricAlloc ι c₀) s ↔
      0 ≤ miningPayoff (symmetricAlloc ι c₀) i₀ (symmetricAlloc ι s) ∧
        ¬ IsUpwardIndividuallyGriefable (symmetricAlloc ι c₀) (symmetricAlloc ι s) := by
  have hn_pos := cast_pos_of_two_le hn
  rw [isESA_symmetricAlloc_iff hn hc₀,
    not_isUpwardIndividuallyGriefable_symmetricAlloc_iff hn hc₀ hs,
    miningPayoff_symmetricAlloc (by omega) c₀ hs.ne' i₀]
  have hir : 0 ≤ 1 / (Fintype.card ι : ℝ) - c₀ * s ↔
      s ≤ 1 / ((Fintype.card ι : ℝ) * c₀) := by
    rw [sub_nonneg, le_div_iff₀ (mul_pos hn_pos hc₀), le_div_iff₀ hn_pos]
    constructor <;> intro h <;> linarith
  rw [hir]
  exact ⟨fun h ↦ ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2⟩

/-- Genuine-carrier counterexample on `Fin 2` with $c_0 = 1 / 4$ and $x_{\mathrm{ESA}} = 2$:
$x_{\mathrm{ESA}} = 2$ is an Evolutionary Stable Allocation, yet at the downward unilateral
deviation $x_0 = 1$ ($0 \le 1 \neq 2$) both miners gain absolute utility and the pairwise griefing
factor equals $2 > 1$, so `symmetricAlloc (Fin 2) 2` is both individually griefable and network
griefable. -/
theorem exists_counterexample_lem_equivalent_downward :
    IsESA (symmetricAlloc (Fin 2) (1 / 4)) 2 ∧
      indivGriefingFactor (symmetricAlloc (Fin 2) (1 / 4))
        (symmetricAlloc (Fin 2) 2) 0 1 1 = 2 ∧
      IsIndividuallyGriefable (symmetricAlloc (Fin 2) (1 / 4)) (symmetricAlloc (Fin 2) 2) ∧
      IsGriefable (symmetricAlloc (Fin 2) (1 / 4)) (symmetricAlloc (Fin 2) 2) := by
  have hesa : IsESA (symmetricAlloc (Fin 2) (1 / 4)) 2 := by
    rw [isESA_symmetricAlloc_iff (by decide) (by norm_num), Fintype.card_fin]; norm_num
  have hgf : indivGriefingFactor (symmetricAlloc (Fin 2) (1 / 4))
      (symmetricAlloc (Fin 2) 2) 0 1 1 = 2 := by
    rw [indivGriefingFactor_def, miningPayoff_update_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0),
      miningPayoff_update_self, miningPayoff_symmetricAlloc (by decide) (1 / 4) (by norm_num) 1,
      miningPayoff_symmetricAlloc (by decide) (1 / 4) (by norm_num) 0]
    simp only [symmetricAlloc_apply, otherAlloc_symmetricAlloc, Fintype.card_fin]; norm_num
  have hindiv :
      IsIndividuallyGriefable (symmetricAlloc (Fin 2) (1 / 4)) (symmetricAlloc (Fin 2) 2) :=
    isIndividuallyGriefable_iff.mpr ⟨0, 1, by decide, 1, by norm_num, by norm_num,
      by rw [hgf]; norm_num⟩
  have hnet : IsGriefable (symmetricAlloc (Fin 2) (1 / 4)) (symmetricAlloc (Fin 2) 2) := by
    rw [isGriefable_iff]
    refine ⟨0, 1, by norm_num, by norm_num, ?_⟩
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [networkGriefingFactor_eq_sum_indivGriefingFactor, herase, Finset.sum_singleton, hgf]
    norm_num
  exact ⟨hesa, hgf, hindiv, hnet⟩

/-- Disproof of the literal equivalence between evolutionary stability and unrestricted individual
non-griefability across symmetric mining games, witnessed by the downward deviation in
`exists_counterexample_lem_equivalent_downward`. -/
theorem not_lem_equivalent_literal :
    ¬ (∀ (n : ℕ), 2 ≤ n → ∀ (c₀ : ℝ), 0 < c₀ → ∀ (xEsa : ℝ),
      IsESA (symmetricAlloc (Fin n) c₀) xEsa ↔
        ¬ IsIndividuallyGriefable (symmetricAlloc (Fin n) c₀) (symmetricAlloc (Fin n) xEsa)) := by
  intro h
  obtain ⟨hesa, _, hindiv, _⟩ := exists_counterexample_lem_equivalent_downward
  exact ((h 2 (by decide) (1 / 4) (by norm_num) 2).mp hesa) hindiv

/-! ### 2. Instability and Griefability of the Pure Nash Equilibrium -/

/-- In a symmetric mining game with $n \ge 2$ miners and unit cost $c_0 > 0$, the unique Nash
equilibrium effort $x^* = \frac{n - 1}{n^2 c_0}$ is not an Evolutionary Stable Allocation. -/
theorem not_isESA_nashAlloc_symmetricAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ¬ IsESA (symmetricAlloc ι c₀)
        (((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) ^ 2 * c₀)) := by
  rw [isESA_symmetricAlloc_iff hn hc₀]
  have hn_pos := cast_pos_of_two_le hn
  intro heq
  field_simp [hn_pos.ne', hc₀.ne'] at heq
  nlinarith

/-- In a symmetric mining game, increasing miner $i$'s effort from the Nash equilibrium by any
$0 < \Delta < x_j^*$ yields strictly higher payoff for the deviator $i$ than for any peer
$j \neq i$. -/
theorem miningPayoff_peer_lt_deviator_nashAlloc_symmetricAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c₀ : ℝ} (hc₀ : 0 < c₀) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < nashAlloc (symmetricAlloc ι c₀) j) :
    miningPayoff (symmetricAlloc ι c₀) j
        (Function.update (nashAlloc (symmetricAlloc ι c₀)) i
          (nashAlloc (symmetricAlloc ι c₀) i + Δ)) <
      miningPayoff (symmetricAlloc ι c₀) i
        (Function.update (nashAlloc (symmetricAlloc ι c₀)) i
          (nashAlloc (symmetricAlloc ι c₀) i + Δ)) := by
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  set sStar := ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) ^ 2 * c₀)
  have hns_eq : nashAlloc (symmetricAlloc ι c₀) = symmetricAlloc ι sStar := by
    ext k; rw [symmetricAlloc_apply]; exact nashAlloc_symmetricAlloc hn hc₀ k
  rw [nashAlloc_symmetricAlloc hn hc₀ j] at hΔ_lt
  rw [hns_eq, symmetricAlloc_apply]
  have hsStar_pos : 0 < sStar := div_pos hn1_pos (mul_pos (sq_pos_of_pos hn_pos) hc₀)
  have hD_pos : 0 < sStar + Δ + ((Fintype.card ι : ℝ) - 1) * sStar := by
    have := mul_pos hn1_pos hsStar_pos; linarith
  have hdiff := symmetricAlloc_peer_sub_deviator_payoff c₀ sStar hji hD_pos.ne'
  have hcD_neg : c₀ * (sStar + Δ + ((Fintype.card ι : ℝ) - 1) * sStar) - 1 < 0 := by
    have hΔ_bound : sStar < 1 / ((Fintype.card ι : ℝ) * c₀) := by
      dsimp [sStar]
      rw [div_lt_div_iff₀ (mul_pos (sq_pos_of_pos hn_pos) hc₀) (mul_pos hn_pos hc₀)]; nlinarith
    have hlt_inv := (lt_div_iff₀ (mul_pos hn_pos hc₀)).mp (hΔ_lt.trans hΔ_bound)
    have hident : c₀ * (sStar + Δ + ((Fintype.card ι : ℝ) - 1) * sStar) - 1 =
        ((Fintype.card ι : ℝ) * c₀ * Δ - 1) / (Fintype.card ι : ℝ) := by
      dsimp [sStar]; field_simp [hn_pos.ne', hc₀.ne']; ring
    rw [hident]
    exact div_neg_of_neg_of_pos (by linarith) hn_pos
  have hsub_eq : sStar + Δ - sStar = Δ := by ring
  rw [hsub_eq] at hdiff
  have hneg := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hΔ_pos hcD_neg) hD_pos
  linarith

/-- In a symmetric mining game with $n \ge 2$ miners and unit cost $c_0 > 0$, there exists a
nonnegative deviation $x' \neq x^*$ from the unique Nash equilibrium $x^* = \frac{n - 1}{n^2 c_0}$
that strictly increases every deviator $i$'s pairwise relative payoff
$\Pi_i - \Pi_j$ against every peer $j \neq i$. -/
theorem exists_deviator_relative_gain_nashAlloc_symmetricAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    let sStar := ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) ^ 2 * c₀)
    ∃ x' : ℝ, 0 ≤ x' ∧ x' ≠ sStar ∧
      ∀ i j : ι, j ≠ i →
        miningPayoff (symmetricAlloc ι c₀) i (symmetricAlloc ι sStar) -
            miningPayoff (symmetricAlloc ι c₀) j (symmetricAlloc ι sStar) <
          miningPayoff (symmetricAlloc ι c₀) i (Function.update (symmetricAlloc ι sStar) i x') -
            miningPayoff (symmetricAlloc ι c₀) j
              (Function.update (symmetricAlloc ι sStar) i x') := by
  intro sStar
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hsStar_pos : 0 < sStar := div_pos hn1_pos (mul_pos (sq_pos_of_pos hn_pos) hc₀)
  have hns_eq : nashAlloc (symmetricAlloc ι c₀) = symmetricAlloc ι sStar := by
    ext k; rw [symmetricAlloc_apply]; exact nashAlloc_symmetricAlloc hn hc₀ k
  refine ⟨sStar + sStar / 2, by linarith, by linarith, fun i j hji ↦ ?_⟩
  have hΔ_lt : sStar / 2 < nashAlloc (symmetricAlloc ι c₀) j := by
    rw [nashAlloc_symmetricAlloc hn hc₀ j]; exact half_lt_self hsStar_pos
  have hlt := miningPayoff_peer_lt_deviator_nashAlloc_symmetricAlloc hn hc₀ hji
    (half_pos hsStar_pos) hΔ_lt
  rw [hns_eq, symmetricAlloc_apply] at hlt
  have hsymm := miningPayoff_symmetricAlloc_eq (ι := ι) c₀ sStar i j
  linarith

/-- Total effort after miner $i$ shifts their Nash equilibrium effort by $\Delta$:
$x_i^* + \Delta + X_{-i}^* = \frac{1 + c^* \Delta}{c^*}$. -/
theorem nashAlloc_add_otherAlloc_eq [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) (Δ : ℝ) :
    nashAlloc c i + Δ + otherAlloc (nashAlloc c) i =
      (1 + equilibriumCostThreshold c * Δ) / equilibriumCostThreshold c := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have h := self_add_otherAlloc (nashAlloc c) i
  rw [totalAlloc_nashAlloc hn hc] at h
  have htot : nashAlloc c i + Δ + otherAlloc (nashAlloc c) i =
      1 / equilibriumCostThreshold c + Δ := by linarith
  rw [htot]
  field_simp [hcStar.ne']

/-- Closed-form aggregate peer utility loss $\frac{\Delta c_i}{1 + c^* \Delta}$ at `nashAlloc c`
for any real shift $\Delta$ satisfying $1 + c^* \Delta \neq 0$. -/
theorem sum_peer_loss_nashAlloc_add_of_ne_zero [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hden : 1 + equilibriumCostThreshold c * Δ ≠ 0) :
    ∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ))) =
      Δ * c i / (1 + equilibriumCostThreshold c * Δ) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hcongr :
      ∑ j ∈ Finset.univ.erase i,
          (miningPayoff c j (nashAlloc c) -
            miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ))) =
        ∑ j ∈ Finset.univ.erase i,
          (Δ * (equilibriumCostThreshold c - c j) / (1 + equilibriumCostThreshold c * Δ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [miningPayoff_def, miningPayoff_update_of_ne _ _ (Finset.ne_of_mem_erase hj),
      totalAlloc_nashAlloc hn hc, nashAlloc_add_otherAlloc_eq hn hc i Δ, nashAlloc_apply]
    field_simp [hcStar.ne', hden]; ring
  rw [hcongr]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul]
  have hcard_cast : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one]
  have herase_c : (∑ j ∈ Finset.univ.erase i, c j) = (∑ j, c j) - c i := by
    have := Finset.sum_erase_add Finset.univ c (Finset.mem_univ i); linarith
  have hsum_c : ((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c = ∑ j, c j := by
    rw [equilibriumCostThreshold_def, mul_div_cancel₀ _ hn1_pos.ne']
  rw [hcard_cast, hsum_c, herase_c]; ring

/-- Exact own utility loss $\frac{\Delta^2 c_i c^*}{1 + c^* \Delta}$ incurred by miner $i$ when
deviating from `nashAlloc c` to `nashAlloc c i + Δ` ($\Delta \ge 0$). -/
theorem miningPayoff_nashAlloc_sub_update_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    miningPayoff c i (nashAlloc c) -
        miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) =
      Δ ^ 2 * c i * equilibriumCostThreshold c / (1 + equilibriumCostThreshold c * Δ) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden : 0 < 1 + equilibriumCostThreshold c * Δ := by
    have := mul_nonneg hcStar.le hΔ; linarith
  have hsum := nashAlloc_add_otherAlloc_eq hn hc i Δ
  have hy_ne : nashAlloc c i + Δ + otherAlloc (nashAlloc c) i ≠ 0 := by
    rw [hsum]; exact div_ne_zero hden.ne' hcStar.ne'
  rw [miningPayoff_nashAlloc_sub_update hn hc i hy_ne, hsum]
  field_simp [hcStar.ne', hden.ne']; ring

/-- Exact utility loss $\frac{\Delta (c^* - c_j)}{1 + c^* \Delta}$ incurred by peer $j \neq i$ when
miner $i$ deviates from `nashAlloc c` to `nashAlloc c i + Δ` ($\Delta \ge 0$). -/
theorem miningPayoff_nashAlloc_peer_sub_update_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    miningPayoff c j (nashAlloc c) -
        miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) =
      Δ * (equilibriumCostThreshold c - c j) / (1 + equilibriumCostThreshold c * Δ) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden : 0 < 1 + equilibriumCostThreshold c * Δ := by
    have := mul_nonneg hcStar.le hΔ; linarith
  rw [miningPayoff_def, miningPayoff_update_of_ne _ _ hji, totalAlloc_nashAlloc hn hc,
    nashAlloc_add_otherAlloc_eq hn hc i Δ, nashAlloc_apply]
  field_simp [hcStar.ne', hden.ne']; ring

/-- Under active-miner participation $c_j < c^*$, every positive resource increase $\Delta > 0$ by
miner $i$ inflicts a strictly positive utility loss on each peer $j \neq i$. -/
theorem miningPayoff_nashAlloc_peer_loss_pos [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < miningPayoff c j (nashAlloc c) -
        miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [miningPayoff_nashAlloc_peer_sub_update_add hn hc hji hΔ.le]
  exact div_pos (mul_pos hΔ (sub_pos.mpr (hpart j))) (by positivity)

/-- For any positive effort increment $0 < \Delta < \frac{1 - c_j / c^*}{c_i}$ from `nashAlloc c`,
miner $i$ strictly increases their pairwise payoff advantage $\Pi_i - \Pi_j$ over peer $j \neq i$.
-/
theorem miningPayoff_sub_lt_update_nashAlloc_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) {i j : ι} (hji : j ≠ i)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < (1 - c j / equilibriumCostThreshold c) / c i) :
    miningPayoff c i (nashAlloc c) - miningPayoff c j (nashAlloc c) <
      miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) -
        miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden : 0 < 1 + equilibriumCostThreshold c * Δ := by positivity
  have hown := miningPayoff_nashAlloc_sub_update_add hn hc i hΔ_pos.le
  have hpeer := miningPayoff_nashAlloc_peer_sub_update_add hn hc hji hΔ_pos.le
  have hmul : Δ * c i * equilibriumCostThreshold c < equilibriumCostThreshold c - c j := by
    have h1 := (lt_div_iff₀ (hc i)).mp hΔ_lt
    have h2 : (1 - c j / equilibriumCostThreshold c) * equilibriumCostThreshold c =
        equilibriumCostThreshold c - c j := by field_simp [hcStar.ne']
    nlinarith [mul_lt_mul_of_pos_right h1 hcStar]
  have hnum : Δ ^ 2 * c i * equilibriumCostThreshold c <
      Δ * (equilibriumCostThreshold c - c j) := by
    have := mul_lt_mul_of_pos_left hmul hΔ_pos; linarith
  have hdiv := div_lt_div_of_pos_right hnum hden
  linarith

/-- Exact aggregate peer utility loss $\frac{\Delta c_i}{1 + c^* \Delta}$ incurred by the rest of
the network when miner $i$ deviates from `nashAlloc c` to `nashAlloc c i + Δ` ($\Delta \ge 0$). -/
theorem sum_peer_loss_nashAlloc_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ))) =
      Δ * c i / (1 + equilibriumCostThreshold c * Δ) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden : 0 < 1 + equilibriumCostThreshold c * Δ := by
    have := mul_nonneg hcStar.le hΔ; linarith
  exact sum_peer_loss_nashAlloc_add_of_ne_zero hn hc i hden.ne'

/-- Closed-form network griefing factor $\frac{1}{c^* \Delta}$ for an upward deviation
`nashAlloc c i + Δ` ($\Delta > 0$) from `nashAlloc c`. -/
theorem networkGriefingFactor_nashAlloc_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    networkGriefingFactor c (nashAlloc c) i (nashAlloc c i + Δ) =
      1 / (equilibriumCostThreshold c * Δ) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hden : 0 < 1 + equilibriumCostThreshold c * Δ := by positivity
  rw [networkGriefingFactor_def, sum_peer_loss_nashAlloc_add hn hc i hΔ.le,
    miningPayoff_nashAlloc_sub_update_add hn hc i hΔ.le]
  field_simp [hΔ.ne', (hc i).ne', hcStar.ne', hden.ne']

/-- Equivalent cost-sum form $\frac{n - 1}{\Delta \sum_j c_j}$ of the network griefing factor for an
upward deviation `nashAlloc c i + Δ` ($\Delta > 0$). -/
theorem networkGriefingFactor_nashAlloc_add_eq_card_sub_one_div [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    networkGriefingFactor c (nashAlloc c) i (nashAlloc c i + Δ) =
      ((Fintype.card ι : ℝ) - 1) / (Δ * ∑ j, c j) := by
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  rw [networkGriefingFactor_nashAlloc_add hn hc i hΔ, equilibriumCostThreshold_def]
  field_simp [hn1_pos.ne', hsum_pos.ne', hΔ.ne']

/-- Closed-form network griefing factor at any pure-strategy Nash equilibrium `xStar` under
active-miner participation. -/
theorem networkGriefingFactor_of_isMiningNashEquilibrium [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c xStar : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c)
    (hne : IsMiningNashEquilibrium c xStar) (i : ι) {Δ : ℝ} (hΔ : 0 < Δ) :
    networkGriefingFactor c xStar i (xStar i + Δ) =
      ((Fintype.card ι : ℝ) - 1) / (Δ * ∑ j, c j) := by
  rw [(isMiningNashEquilibrium_iff_eq_nashAlloc hn hc hpart).mp hne]
  exact networkGriefingFactor_nashAlloc_add_eq_card_sub_one_div hn hc i hΔ

/-- Because $\mathrm{GF}_i((x_i^* + \Delta, x_{-i}^*); x^*) = \frac{1}{c^* \Delta} \to \infty$ as
$\Delta \to 0^+$, the extended-real supremum griefing factor of `nashAlloc c` equals `⊤`. -/
theorem griefingFactorSup_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    griefingFactorSup c (nashAlloc c) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro M
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hcStar := equilibriumCostThreshold_pos hn hc
  let M' : ℝ := max M 1 + 1
  have hM'_pos : 0 < M' := by have := le_max_right M 1; linarith
  have hM_lt : M < M' := by have := le_max_left M 1; linarith
  let Δ : ℝ := 1 / (equilibriumCostThreshold c * M')
  have hΔ_pos : 0 < Δ := div_pos one_pos (mul_pos hcStar hM'_pos)
  have hx_pos := nashAlloc_pos hn hc hpart i₀
  let xi : {y : ℝ // 0 ≤ y ∧ y ≠ nashAlloc c i₀} :=
    ⟨nashAlloc c i₀ + Δ, by linarith, by linarith⟩
  have hgf_eq : networkGriefingFactor c (nashAlloc c) i₀ xi.1 = M' := by
    change networkGriefingFactor c (nashAlloc c) i₀ (nashAlloc c i₀ + Δ) = M'
    rw [networkGriefingFactor_nashAlloc_add hn hc i₀ hΔ_pos]
    dsimp [Δ]; field_simp [hcStar.ne', hM'_pos.ne']
  calc
    (M : EReal) < (M' : EReal) := EReal.coe_lt_coe_iff.mpr hM_lt
    _ = (networkGriefingFactor c (nashAlloc c) i₀ xi.1 : EReal) := by rw [hgf_eq]
    _ ≤ ⨆ z : {y : ℝ // 0 ≤ y ∧ y ≠ nashAlloc c i₀},
          (networkGriefingFactor c (nashAlloc c) i₀ z.1 : EReal) :=
        le_iSup (fun z : {y : ℝ // 0 ≤ y ∧ y ≠ nashAlloc c i₀} ↦
          (networkGriefingFactor c (nashAlloc c) i₀ z.1 : EReal)) xi
    _ ≤ griefingFactorSup c (nashAlloc c) := by
        rw [griefingFactorSup_def]
        exact le_iSup
          (fun i ↦ ⨆ z : {y : ℝ // 0 ≤ y ∧ y ≠ nashAlloc c i},
            (networkGriefingFactor c (nashAlloc c) i z.1 : EReal)) i₀

/-- Under active-miner participation, `nashAlloc c` is griefable. -/
theorem isGriefable_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    IsGriefable c (nashAlloc c) := by
  rw [isGriefable_def, griefingFactorSup_nashAlloc hn hc hpart]
  exact EReal.coe_lt_top 1

/-- Every pure-strategy Nash equilibrium `xStar` of the single-blockchain mining game under
active-miner participation is griefable. -/
theorem isGriefable_of_isMiningNashEquilibrium [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c xStar : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c)
    (hne : IsMiningNashEquilibrium c xStar) :
    IsGriefable c xStar := by
  rw [(isMiningNashEquilibrium_iff_eq_nashAlloc hn hc hpart).mp hne]
  exact isGriefable_nashAlloc hn hc hpart

/-- Exact characterization of when an upward deviation `nashAlloc c i + Δ` ($\Delta > 0$) strictly
improves miner $i$'s evolutionary `relativePayoff`: this holds if and only if
$\Delta < \frac{1}{\sum_j c_j}$. -/
theorem relativePayoff_lt_update_nashAlloc_add_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    relativePayoff c i (nashAlloc c) <
        relativePayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) ↔
      Δ < 1 / ∑ j, c j := by
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hcStar := equilibriumCostThreshold_pos hn hc
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum_pos : 0 < ∑ j, c j := Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty
  have hden : 0 < 1 + equilibriumCostThreshold c * Δ := by positivity
  have hdiff :
      relativePayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) -
          relativePayoff c i (nashAlloc c) =
        (∑ j ∈ Finset.univ.erase i,
          (miningPayoff c j (nashAlloc c) -
            miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ)))) /
          ((Fintype.card ι : ℝ) - 1) -
        (miningPayoff c i (nashAlloc c) -
          miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ))) := by
    rw [relativePayoff_def, relativePayoff_def, Finset.sum_sub_distrib]; ring
  have hclosed :
      relativePayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) -
          relativePayoff c i (nashAlloc c) =
        Δ * c i * (1 - Δ * ∑ j, c j) /
          (((Fintype.card ι : ℝ) - 1) * (1 + equilibriumCostThreshold c * Δ)) := by
    rw [hdiff, sum_peer_loss_nashAlloc_add hn hc i hΔ.le,
      miningPayoff_nashAlloc_sub_update_add hn hc i hΔ.le]
    have hsum_c : (∑ j, c j) = ((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c := by
      rw [equilibriumCostThreshold_def, mul_div_cancel₀ _ hn1_pos.ne']
    rw [hsum_c]; field_simp [hn1_pos.ne', hden.ne']
  rw [← sub_pos, hclosed, div_pos_iff_of_pos_right (mul_pos hn1_pos hden),
    mul_pos_iff_of_pos_left (mul_pos hΔ (hc i)), sub_pos, lt_div_iff₀ hsum_pos]

/-- Any miner $i$ can strictly improve their evolutionary `relativePayoff` at `nashAlloc c` by
increasing mining effort by $0 < \Delta < \frac{1}{\sum_j c_j}$. -/
theorem relativePayoff_lt_update_nashAlloc_add [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < 1 / ∑ j, c j) :
    relativePayoff c i (nashAlloc c) <
      relativePayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) :=
  (relativePayoff_lt_update_nashAlloc_add_iff hn hc i hΔ_pos).mpr hΔ_lt

/-- At `nashAlloc c`, every miner $i$ has a positive effort increment $\Delta > 0$ that strictly
improves their evolutionary `relativePayoff`. -/
theorem exists_add_relativePayoff_lt_update_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    ∃ Δ : ℝ, 0 < Δ ∧
      relativePayoff c i (nashAlloc c) <
        relativePayoff c i (Function.update (nashAlloc c) i (nashAlloc c i + Δ)) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hinv_pos : 0 < 1 / ∑ j, c j :=
    div_pos one_pos (Finset.sum_pos (fun j _ ↦ hc j) Finset.univ_nonempty)
  exact ⟨(1 / ∑ j, c j) / 2, half_pos hinv_pos,
    relativePayoff_lt_update_nashAlloc_add hn hc i (half_pos hinv_pos) (half_lt_self hinv_pos)⟩

/-- As the resource increment $\Delta \to 0^+$, the network griefing factor at `nashAlloc c`
diverges to $+\infty$. -/
theorem tendsto_networkGriefingFactor_nashAlloc_nhdsGT_zero [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    Filter.Tendsto (fun Δ ↦ networkGriefingFactor c (nashAlloc c) i (nashAlloc c i + Δ))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  refine (Filter.Tendsto.const_mul_atTop (inv_pos.mpr hcStar) tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ hΔ
  rw [networkGriefingFactor_nashAlloc_add hn hc i hΔ, one_div, mul_inv]

/-- Even though the relative griefing factor diverges as $\Delta \to 0^+$, the aggregate absolute
utility harm to the network converges to $0$ as $\Delta \to 0^+$. -/
theorem tendsto_sum_peer_loss_nashAlloc_nhdsGT_zero [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    Filter.Tendsto
      (fun Δ ↦ ∑ j ∈ Finset.univ.erase i,
        (miningPayoff c j (nashAlloc c) -
          miningPayoff c j (Function.update (nashAlloc c) i (nashAlloc c i + Δ))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hcont : ContinuousAt (fun Δ : ℝ ↦ Δ * c i / (1 + equilibriumCostThreshold c * Δ)) 0 :=
    ContinuousAt.div (continuousAt_id.mul continuousAt_const)
      (continuousAt_const.add (continuousAt_const.mul continuousAt_id)) (by norm_num)
  have hlim : Filter.Tendsto (fun Δ : ℝ ↦ Δ * c i / (1 + equilibriumCostThreshold c * Δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Δ (hΔ : 0 < Δ)
  exact (sum_peer_loss_nashAlloc_add hn hc i hΔ.le).symm

end Papers.arxiv_2106_12332
