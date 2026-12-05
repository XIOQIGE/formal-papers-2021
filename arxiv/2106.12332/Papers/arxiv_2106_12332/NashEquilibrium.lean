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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2106_12332.FisherMarket

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Blockchain Nash Equilibrium, Cost Variance Bounds, and Multi-Coin Reparameterizations

Pure-strategy Nash equilibrium existence and uniqueness, active-miner cost sample variance
bounds, multi-blockchain spending reparameterizations, and Gradient Ascent / Best Response
fixed-point characterizations for `arXiv:2106.12332v1` (*From Griefing to Stability in Blockchain
Mining Economies* by Yun Kuen Cheung, Stefanos Leonardos, Georgios Piliouras, and Shyam Sridhar),
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_12332.nashAlloc_pos`, `Papers.arxiv_2106_12332.totalAlloc_nashAlloc`,
  `Papers.arxiv_2106_12332.otherAlloc_nashAlloc`,
  `Papers.arxiv_2106_12332.miningPayoff_nashAlloc`,
  `Papers.arxiv_2106_12332.totalAlloc_nashAlloc_rev`,
  `Papers.arxiv_2106_12332.miningPayoffRev_nashAlloc`: closed-form positivity, aggregate effort,
  peer effort, and equilibrium payoff identities for `nashAlloc`.
- `Papers.arxiv_2106_12332.isMiningNashEquilibrium_nashAlloc`,
  `Papers.arxiv_2106_12332.isMiningNashEquilibrium_iff_eq_nashAlloc`,
  `Papers.arxiv_2106_12332.existsUnique_isMiningNashEquilibrium`,
  `Papers.arxiv_2106_12332.isMiningNashEquilibrium_two_miner_of_pos`: existence, strict unilateral
  optimality, uniqueness, and automatic two-miner participation for pure-strategy Nash equilibria.
- `Papers.arxiv_2106_12332.costSampleVariance_lt_equilibriumCostThreshold_bound`,
  `Papers.arxiv_2106_12332.costSampleVariance_lt_max_cost_bound`,
  `Papers.arxiv_2106_12332.costSampleVariance_lt_max_cost_bound_rev`,
  `Papers.arxiv_2106_12332.exists_counterexample_obs_bound_without_lt_one`,
  `Papers.arxiv_2106_12332.not_obs_bound_literal`: active-miner cost sample variance bounds and
  refutation of the unnormalized literal inequality.
- `Papers.arxiv_2106_12332.multiCoinStrategicPayoff_eq_quasiLinearSpendingPayoff`,
  `Papers.arxiv_2106_12332.minerCoinRate_eq_profitabilityRatio_mul`,
  `Papers.arxiv_2106_12332.quasiCESPayoff_one`: multi-blockchain spending reparameterizations.
- `Papers.arxiv_2106_12332.hasDerivAt_miningPayoff_update`,
  `Papers.arxiv_2106_12332.gradientAscentStep_eq_self_iff`,
  `Papers.arxiv_2106_12332.isBestResponseOn_iff_eq_bestResponseStep`,
  `Papers.arxiv_2106_12332.bestResponseStep_eq_self_iff`: unilateral payoff derivative and
  fixed-point characterizations for simultaneous Gradient Ascent and Best Response.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2106_12332

variable {ι κ : Type*}

private lemma cast_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma cast_sub_one_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) : (0 : ℝ) < (n : ℝ) - 1 := by
  have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-! ### 1. One-Dimensional Best-Response Algebra and Single-Blockchain Nash Equilibrium -/

private lemma sqrt_div_sub_pos {c_i A : ℝ} (hc : 0 < c_i) (hA : 0 < A) (hAc : A < 1 / c_i) :
    0 < Real.sqrt (A / c_i) - A := by
  have hmul : A * c_i < 1 := (lt_div_iff₀ hc).mp hAc
  have hsq_lt : A ^ 2 < A / c_i := (lt_div_iff₀ hc).mpr (by nlinarith)
  have hlt : A < Real.sqrt (A / c_i) :=
    (Real.sqrt_sq hA.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg A) hsq_lt)
  linarith

/-- Exact quadratic payoff-gap identity around $y^* = \sqrt{A / c_i} - A$ for $A, c_i > 0$. -/
theorem bestResponse_payoff_sub_eq {c_i A : ℝ} (hc : 0 < c_i) (hA : 0 < A)
    {y : ℝ} (hy : y + A ≠ 0) :
    let yStar := Real.sqrt (A / c_i) - A
    (yStar / (yStar + A) - c_i * yStar) - (y / (y + A) - c_i * y) =
      c_i * (yStar - y) ^ 2 / (y + A) := by
  dsimp only
  set s := Real.sqrt (A / c_i)
  have hdiv_pos : 0 < A / c_i := div_pos hA hc
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr hdiv_pos).ne'
  have hA_eq : A = c_i * s ^ 2 := by rw [Real.sq_sqrt hdiv_pos.le, mul_div_cancel₀ _ hc.ne']
  rw [sub_add_cancel s A]; field_simp [hs_ne, hy]; rw [hA_eq]; ring

/-- Global optimality of $y^* = \sqrt{A / c_i} - A$ on $[0, \infty)$ when $A, c_i > 0$. -/
theorem bestResponse_payoff_le {c_i A : ℝ} (hc : 0 < c_i) (hA : 0 < A)
    {y : ℝ} (hy : 0 ≤ y) :
    let yStar := Real.sqrt (A / c_i) - A
    y / (y + A) - c_i * y ≤ yStar / (yStar + A) - c_i * yStar := by
  dsimp only
  have hyA : 0 < y + A := by linarith
  have hsub := bestResponse_payoff_sub_eq hc hA hyA.ne'
  dsimp only at hsub
  have hnonneg : 0 ≤ c_i * (Real.sqrt (A / c_i) - A - y) ^ 2 / (y + A) :=
    div_nonneg (mul_nonneg hc.le (sq_nonneg _)) hyA.le
  linarith

/-- Strict optimality of $y^* = \sqrt{A / c_i} - A$ against any distinct $y \ge 0$. -/
theorem bestResponse_payoff_lt_of_ne {c_i A : ℝ} (hc : 0 < c_i) (hA : 0 < A)
    {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ Real.sqrt (A / c_i) - A) :
    let yStar := Real.sqrt (A / c_i) - A
    y / (y + A) - c_i * y < yStar / (yStar + A) - c_i * yStar := by
  dsimp only
  have hyA : 0 < y + A := by linarith
  have hsub := bestResponse_payoff_sub_eq hc hA hyA.ne'
  dsimp only at hsub
  have hpos : 0 < c_i * (Real.sqrt (A / c_i) - A - y) ^ 2 / (y + A) :=
    div_pos (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))) hyA
  linarith

/-- Equality in the interior 1D best-response problem holds iff $y = \sqrt{A / c_i} - A$. -/
theorem bestResponse_payoff_eq_iff {c_i A : ℝ} (hc : 0 < c_i) (hA : 0 < A)
    {y : ℝ} (hy : 0 ≤ y) :
    let yStar := Real.sqrt (A / c_i) - A
    y / (y + A) - c_i * y = yStar / (yStar + A) - c_i * yStar ↔ y = yStar := by
  dsimp only
  exact ⟨fun heq ↦ by_contra fun hne ↦ (bestResponse_payoff_lt_of_ne hc hA hy hne).ne heq,
    fun h ↦ by rw [h]⟩

private lemma payoff_nonpos_of_inv_le {c_i A : ℝ} (hc : 0 < c_i) (hA : 0 < A)
    (hAc : 1 / c_i ≤ A) {y : ℝ} (hy : 0 ≤ y) :
    y / (y + A) - c_i * y ≤ 0 := by
  have hyA : 0 < y + A := by linarith
  have hmul : 1 ≤ c_i * A := by have h1 := (div_le_iff₀ hc).mp hAc; linarith
  have hy_mul : y ≤ y * (c_i * A) := le_mul_of_one_le_right hy hmul
  have hy2 : 0 ≤ c_i * y ^ 2 := mul_nonneg hc.le (sq_nonneg y)
  have hrew : y / (y + A) - c_i * y = (y - c_i * y * (y + A)) / (y + A) := by field_simp [hyA.ne']
  rw [hrew]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hyA.le

private lemma payoff_eq_zero_iff_of_inv_le {c_i A : ℝ} (hc : 0 < c_i) (hA : 0 < A)
    (hAc : 1 / c_i ≤ A) {y : ℝ} (hy : 0 ≤ y) :
    y / (y + A) - c_i * y = 0 ↔ y = 0 := by
  refine ⟨fun heq ↦ by_contra fun hy_ne ↦ ?_, fun h ↦ by simp [h]⟩
  have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy_ne)
  have hyA : 0 < y + A := by linarith
  have hmul : 1 ≤ c_i * A := by have h1 := (div_le_iff₀ hc).mp hAc; linarith
  have hy_mul : y ≤ y * (c_i * A) := le_mul_of_one_le_right hy_pos.le hmul
  have hy2 : 0 < c_i * y ^ 2 := mul_pos hc (sq_pos_of_pos hy_pos)
  have hrew : y / (y + A) - c_i * y = (y - c_i * y * (y + A)) / (y + A) := by field_simp [hyA.ne']
  rw [hrew] at heq; exact (div_neg_of_neg_of_pos (by linarith) hyA).ne heq

/-- When $1 / c_i \le X_{-i}$ with $c_i, X_{-i} > 0$, every $y \ge 0$ yields nonpositive payoff,
with zero payoff iff $y = 0$. -/
theorem miningPayoff_update_nonpos_and_eq_zero_iff [Fintype ι] [DecidableEq ι]
    {c x : ι → ℝ} {i : ι} (hc : 0 < c i) (hother : 0 < otherAlloc x i)
    (hle : 1 / c i ≤ otherAlloc x i) {y : ℝ} (hy : 0 ≤ y) :
    miningPayoff c i (Function.update x i y) ≤ 0 ∧
      (miningPayoff c i (Function.update x i y) = 0 ↔ y = 0) := by
  rw [miningPayoff_update_self]
  exact ⟨payoff_nonpos_of_inv_le hc hother hle hy,
    payoff_eq_zero_iff_of_inv_le hc hother hle hy⟩

/-- Strict positivity of `nashAlloc c i` under the active-miner condition $c_i < c^*$. -/
theorem nashAlloc_pos [Fintype ι] (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) :
    0 < nashAlloc c i := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [nashAlloc_apply]; exact div_pos (sub_pos.mpr ((div_lt_one hcStar).mpr (hpart i))) hcStar

/-- Aggregate equilibrium mining effort satisfies $X^* = 1 / c^*$. -/
theorem totalAlloc_nashAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) :
    totalAlloc (nashAlloc c) = 1 / equilibriumCostThreshold c := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hn_gt := cast_sub_one_pos_of_two_le hn
  have hsum_c : ∑ i, c i = ((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c := by
    rw [equilibriumCostThreshold_def, mul_div_cancel₀ _ hn_gt.ne']
  rw [totalAlloc_def]
  simp_rw [nashAlloc_apply, div_eq_mul_inv, ← Finset.sum_mul, sub_eq_add_neg,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_neg_distrib, ← Finset.sum_mul, hsum_c]
  field_simp [hcStar.ne']; ring

/-- Aggregate equilibrium effort of miners other than $i$ equals $X_{-i}^* = c_i / (c^*)^2$. -/
theorem otherAlloc_nashAlloc [Fintype ι] [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    otherAlloc (nashAlloc c) i = c i / equilibriumCostThreshold c ^ 2 := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have h := otherAlloc_add_self (nashAlloc c) i
  rw [totalAlloc_nashAlloc hn hc, nashAlloc_apply] at h
  have heq : otherAlloc (nashAlloc c) i =
      1 / equilibriumCostThreshold c -
        (1 - c i / equilibriumCostThreshold c) / equilibriumCostThreshold c := by linarith
  rw [heq]; field_simp [hcStar.ne']; ring

/-- Peer equilibrium effort $X_{-i}^*$ is strictly positive for every miner $i$. -/
theorem otherAlloc_nashAlloc_pos [Fintype ι] [DecidableEq ι] (hn : 2 ≤ Fintype.card ι)
    {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    0 < otherAlloc (nashAlloc c) i := by
  rw [otherAlloc_nashAlloc hn hc]
  exact div_pos (hc i) (sq_pos_of_pos (equilibriumCostThreshold_pos hn hc))

/-- Equilibrium payoff of miner $i$ at `nashAlloc c` equals $(1 - c_i / c^*)^2$. -/
theorem miningPayoff_nashAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (i : ι) :
    miningPayoff c i (nashAlloc c) = (1 - c i / equilibriumCostThreshold c) ^ 2 := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [miningPayoff_def, totalAlloc_nashAlloc hn hc, nashAlloc_apply]
  field_simp [hcStar.ne']

/-- Equilibrium payoff at `nashAlloc c` is strictly positive for every active miner. -/
theorem miningPayoff_nashAlloc_pos [Fintype ι] (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ}
    (hc : ∀ i, 0 < c i) (hpart : ∀ i, c i < equilibriumCostThreshold c) (i : ι) :
    0 < miningPayoff c i (nashAlloc c) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  rw [miningPayoff_nashAlloc hn hc]
  exact sq_pos_of_pos (sub_pos.mpr ((div_lt_one hcStar).mpr (hpart i)))

/-- Exact unilateral deviation loss identity around `nashAlloc c`. -/
theorem miningPayoff_nashAlloc_sub_update [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {y : ℝ} (hy : y + otherAlloc (nashAlloc c) i ≠ 0) :
    miningPayoff c i (nashAlloc c) - miningPayoff c i (Function.update (nashAlloc c) i y) =
      c i * (nashAlloc c i - y) ^ 2 / (y + otherAlloc (nashAlloc c) i) := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hA_pos := otherAlloc_nashAlloc_pos hn hc i
  have hyStar_eq : Real.sqrt (otherAlloc (nashAlloc c) i / c i) - otherAlloc (nashAlloc c) i =
      nashAlloc c i := by
    rw [otherAlloc_nashAlloc hn hc, nashAlloc_apply]
    have hquot : c i / equilibriumCostThreshold c ^ 2 / c i =
        (1 / equilibriumCostThreshold c) ^ 2 := by
      have hci := (hc i).ne'; field_simp [hci, hcStar.ne']
    rw [hquot, Real.sqrt_sq (one_div_nonneg.mpr hcStar.le)]
    field_simp [hcStar.ne']
  have hself : miningPayoff c i (nashAlloc c) =
      miningPayoff c i (Function.update (nashAlloc c) i (nashAlloc c i)) := by
    rw [Function.update_eq_self]
  rw [hself, miningPayoff_update_self, miningPayoff_update_self, ← hyStar_eq]
  exact bestResponse_payoff_sub_eq (hc i) hA_pos hy

/-- Strict unilateral optimality of `nashAlloc c` against every distinct nonnegative deviation. -/
theorem miningPayoff_update_nashAlloc_lt [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι)
    {y : ℝ} (hy : 0 ≤ y) (hne : y ≠ nashAlloc c i) :
    miningPayoff c i (Function.update (nashAlloc c) i y) < miningPayoff c i (nashAlloc c) := by
  have hA_pos := otherAlloc_nashAlloc_pos hn hc i
  have hyA_pos : 0 < y + otherAlloc (nashAlloc c) i := by linarith
  have hsub := miningPayoff_nashAlloc_sub_update hn hc i hyA_pos.ne'
  have hpos : 0 < c i * (nashAlloc c i - y) ^ 2 / (y + otherAlloc (nashAlloc c) i) :=
    div_pos (mul_pos (hc i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))) hyA_pos
  linarith

/-- Under $c_i < c^*$, `nashAlloc c` is a pure-strategy Nash equilibrium. -/
theorem isMiningNashEquilibrium_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    IsMiningNashEquilibrium c (nashAlloc c) := by
  rw [isMiningNashEquilibrium_iff]
  refine ⟨fun i ↦ (nashAlloc_pos hn hc hpart i).le, fun i y hy ↦ ?_⟩
  by_cases hne : y = nashAlloc c i
  · subst hne; rw [Function.update_eq_self]
  · exact (miningPayoff_update_nashAlloc_lt hn hc i hy hne).le

private lemma eq_nashAlloc_of_isMiningNashEquilibrium [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {x : ι → ℝ}
    (hne : IsMiningNashEquilibrium c x) :
    x = nashAlloc c := by
  obtain ⟨hx_nonneg, hopt⟩ := isMiningNashEquilibrium_iff.mp hne
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let S : Finset ι := Finset.univ.filter fun j ↦ 0 < x j
  have hS_zero : ∀ j, j ∉ S → x j = 0 := fun j hj ↦
    le_antisymm (not_lt.mp (by simpa [S] using hj)) (hx_nonneg j)
  have hS_nonempty : S.Nonempty := by
    by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hx0 : ∀ j, x j = 0 := fun j ↦ hS_zero j (by simp [hS_empty])
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hother0 : otherAlloc x i₀ = 0 := by
      rw [otherAlloc_def]; exact Finset.sum_eq_zero fun j _ ↦ hx0 j
    have htot0 : totalAlloc x = 0 := by
      rw [totalAlloc_def]; exact Finset.sum_eq_zero fun j _ ↦ hx0 j
    have hpay0 : miningPayoff c i₀ x = 0 := by rw [miningPayoff_def, hx0 i₀, htot0]; simp
    have hy_pos : 0 < 1 / (2 * c i₀) := div_pos one_pos (mul_pos two_pos (hc i₀))
    have hle := hopt i₀ (1 / (2 * c i₀)) hy_pos.le
    rw [miningPayoff_update_self, hother0, add_zero, div_self hy_pos.ne', hpay0] at hle
    have hcy : c i₀ * (1 / (2 * c i₀)) = 1 / 2 := by have hci := (hc i₀).ne'; field_simp [hci]
    linarith
  have hS_card : 2 ≤ S.card := by
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr hS_nonempty
    by_contra hlt2; obtain ⟨j₀, hj₀S⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
    have hx_j₀_pos : 0 < x j₀ := (Finset.mem_filter.mp (by simp [hj₀S] : j₀ ∈ S)).2
    have hother_j₀ : otherAlloc x j₀ = 0 := by
      rw [otherAlloc_def]; refine Finset.sum_eq_zero fun j hj ↦ hS_zero j ?_
      rw [hj₀S, Finset.mem_singleton]; exact Finset.ne_of_mem_erase hj
    have htot_j₀ : totalAlloc x = x j₀ := by have h := self_add_otherAlloc x j₀; linarith
    have hpay_j₀ : miningPayoff c j₀ x = 1 - c j₀ * x j₀ := by
      rw [miningPayoff_def, htot_j₀, div_self hx_j₀_pos.ne']
    have hy_pos : 0 < x j₀ / 2 := half_pos hx_j₀_pos
    have hle := hopt j₀ (x j₀ / 2) hy_pos.le
    rw [miningPayoff_update_self, hother_j₀, add_zero, div_self hy_pos.ne', hpay_j₀] at hle
    have hcx_pos : 0 < c j₀ * x j₀ := mul_pos (hc j₀) hx_j₀_pos
    linarith
  have hother_pos : ∀ i, 0 < otherAlloc x i := by
    intro i
    have herase_card : 1 ≤ (S.erase i).card := by
      have hle := Finset.pred_card_le_card_erase (s := S) (a := i); omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp herase_card
    rw [otherAlloc_def]
    exact Finset.sum_pos' (fun k _ ↦ hx_nonneg k) ⟨j,
      Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩,
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2⟩
  have htot_pos : 0 < totalAlloc x := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›; have h := self_add_otherAlloc x i₀
    have := hx_nonneg i₀; have := hother_pos i₀; linarith
  have hactive_eq : ∀ j ∈ S, x j = totalAlloc x - c j * totalAlloc x ^ 2 := by
    intro j hj; have hxj_pos : 0 < x j := (Finset.mem_filter.mp hj).2
    have hAj_pos := hother_pos j
    have hpay_self : miningPayoff c j x = x j / (x j + otherAlloc x j) - c j * x j := by
      rw [← Function.update_eq_self j x, miningPayoff_update_self, Function.update_eq_self]
    have hAj_lt : otherAlloc x j < 1 / c j := by
      by_contra hge; rw [not_lt] at hge
      have hle0 := hopt j 0 le_rfl; rw [miningPayoff_update_self, hpay_self] at hle0
      simp only [zero_add, zero_div, mul_zero, sub_zero] at hle0
      have heq0 := le_antisymm (payoff_nonpos_of_inv_le (hc j) hAj_pos hge (hx_nonneg j)) hle0
      have hxj0 := (payoff_eq_zero_iff_of_inv_le (hc j) hAj_pos hge (hx_nonneg j)).mp heq0
      linarith
    let yStar := Real.sqrt (otherAlloc x j / c j) - otherAlloc x j
    have hyStar_pos := sqrt_div_sub_pos (hc j) hAj_pos hAj_lt
    have hxj_eq : x j = yStar := by
      by_contra hne_y
      have hlt := bestResponse_payoff_lt_of_ne (hc j) hAj_pos (hx_nonneg j) hne_y
      dsimp only at hlt; have hle := hopt j yStar hyStar_pos.le
      rw [miningPayoff_update_self, hpay_self] at hle; linarith
    have htot_sqrt : totalAlloc x = Real.sqrt (otherAlloc x j / c j) := by
      have h := self_add_otherAlloc x j; dsimp [yStar] at hxj_eq; linarith
    have hother_sq : otherAlloc x j = c j * totalAlloc x ^ 2 := by
      have hsq : totalAlloc x ^ 2 = otherAlloc x j / c j := by
        rw [htot_sqrt, Real.sq_sqrt (div_pos hAj_pos (hc j)).le]
      rw [hsq, mul_div_cancel₀ _ (hc j).ne']
    have h := self_add_otherAlloc x j; linarith
  have hinactive_ge : ∀ j, j ∉ S → 1 ≤ c j * totalAlloc x := by
    intro j hj; have hxj0 := hS_zero j hj
    have hAj_eq : otherAlloc x j = totalAlloc x := by have h := self_add_otherAlloc x j; linarith
    have hpay0 : miningPayoff c j x = 0 := by rw [miningPayoff_def, hxj0]; simp
    have hge : 1 / c j ≤ otherAlloc x j := by
      by_contra hlt; rw [not_le] at hlt
      let yStar := Real.sqrt (otherAlloc x j / c j) - otherAlloc x j
      have hyStar_pos := sqrt_div_sub_pos (hc j) (hother_pos j) hlt
      have hstrict := bestResponse_payoff_lt_of_ne (hc j) (hother_pos j) le_rfl hyStar_pos.ne
      dsimp only at hstrict; simp only [zero_add, zero_div, mul_zero, sub_zero] at hstrict
      have hle := hopt j yStar hyStar_pos.le; rw [miningPayoff_update_self, hpay0] at hle; linarith
    rw [hAj_eq] at hge; have h1 := (div_le_iff₀ (hc j)).mp hge; linarith
  have hsum_S_x : ∑ j ∈ S, x j = totalAlloc x := by
    rw [totalAlloc_def]; exact Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ hS_zero j hj
  have hsum_S_c : ∑ j ∈ S, c j = ((S.card : ℝ) - 1) / totalAlloc x := by
    have hsum_eq : ∑ j ∈ S, x j =
        (S.card : ℝ) * totalAlloc x - totalAlloc x ^ 2 * ∑ j ∈ S, c j := by
      calc
        ∑ j ∈ S, x j = ∑ j ∈ S, (totalAlloc x - c j * totalAlloc x ^ 2) :=
          Finset.sum_congr rfl fun j hj ↦ hactive_eq j hj
        _ = (∑ _j ∈ S, totalAlloc x) - ∑ j ∈ S, c j * totalAlloc x ^ 2 := by
          rw [Finset.sum_sub_distrib]
        _ = (S.card : ℝ) * totalAlloc x - totalAlloc x ^ 2 * ∑ j ∈ S, c j := by
          simp_rw [Finset.sum_const, nsmul_eq_mul, mul_comm (c _) (totalAlloc x ^ 2),
            ← Finset.mul_sum]
    rw [hsum_S_x] at hsum_eq
    have hmul_eq : totalAlloc x * ∑ j ∈ S, c j = (S.card : ℝ) - 1 :=
      mul_left_cancel₀ htot_pos.ne' (by nlinarith)
    rw [eq_div_iff htot_pos.ne']; linarith
  have hS_univ : S = Finset.univ := by
    by_contra hne_univ
    have hSc_nonempty : (Sᶜ : Finset ι).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦
      hne_univ (by rw [← compl_compl S, h, Finset.compl_empty])
    obtain ⟨iMax, hiMax_mem, hiMax_max⟩ := Finset.exists_max_image (Sᶜ) c hSc_nonempty
    have hiMax_ge : 1 / totalAlloc x ≤ c iMax :=
      (div_le_iff₀ htot_pos).mpr (hinactive_ge iMax (Finset.mem_compl.mp hiMax_mem))
    have hsum_Sc_le : ∑ j ∈ Sᶜ, c j ≤ (Sᶜ.card : ℝ) * c iMax :=
      (Finset.sum_le_sum fun j hj ↦ hiMax_max j hj).trans_eq (by simp)
    have hcard_compl : (Sᶜ.card : ℝ) = (Fintype.card ι : ℝ) - (S.card : ℝ) := by
      rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ S)]
    have hn_gt := cast_sub_one_pos_of_two_le hn
    have hpart_iMax : ((Fintype.card ι : ℝ) - 1) * c iMax < ∑ j, c j := by
      have h := hpart iMax; rw [equilibriumCostThreshold_def, lt_div_iff₀ hn_gt] at h; linarith
    have hSc_bound : ((S.card : ℝ) - 1) / totalAlloc x ≤ ((S.card : ℝ) - 1) * c iMax := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hiMax_ge)
        (cast_sub_one_pos_of_two_le hS_card).le
    rw [← Finset.sum_add_sum_compl S c, hsum_S_c] at hpart_iMax
    rw [hcard_compl] at hsum_Sc_le; linarith
  have htot_eq : totalAlloc x = 1 / equilibriumCostThreshold c := by
    have hcard_S : (S.card : ℝ) = (Fintype.card ι : ℝ) := by simp [hS_univ]
    have hsum_univ : ∑ j ∈ S, c j = ∑ j, c j := by simp [hS_univ]
    rw [hsum_univ, hcard_S] at hsum_S_c
    have hn_gt := cast_sub_one_pos_of_two_le hn
    rw [equilibriumCostThreshold_def]
    have hsum_pos : 0 < ∑ j, c j := by rw [hsum_S_c]; exact div_pos hn_gt htot_pos
    field_simp [htot_pos.ne', hn_gt.ne', hsum_pos.ne'] at hsum_S_c ⊢; linarith
  ext i; have hcStar := equilibriumCostThreshold_pos hn hc
  rw [hactive_eq i (by simp [hS_univ]), htot_eq, nashAlloc_apply]; field_simp [hcStar.ne']

/-- Complete characterization of pure-strategy Nash equilibria under $c_i < c^*$. -/
theorem isMiningNashEquilibrium_iff_eq_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) {x : ι → ℝ} :
    IsMiningNashEquilibrium c x ↔ x = nashAlloc c :=
  ⟨eq_nashAlloc_of_isMiningNashEquilibrium hn hc hpart,
    fun h ↦ h ▸ isMiningNashEquilibrium_nashAlloc hn hc hpart⟩

/-- Existence and uniqueness of a pure-strategy Nash equilibrium under $c_i < c^*$. -/
theorem existsUnique_isMiningNashEquilibrium [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    ∃! x, IsMiningNashEquilibrium c x :=
  ⟨nashAlloc c, isMiningNashEquilibrium_nashAlloc hn hc hpart,
    fun _ hx ↦ eq_nashAlloc_of_isMiningNashEquilibrium hn hc hpart hx⟩

/-- In a two-miner game ($n = 2$), any positive cost profile $c_i > 0$ automatically satisfies
$c_i < c^* = c_1 + c_2$, so `nashAlloc c` is a pure Nash equilibrium with both miners active. -/
theorem isMiningNashEquilibrium_two_miner_of_pos [Fintype ι] [DecidableEq ι]
    (hcard : Fintype.card ι = 2) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    (∀ i, c i < equilibriumCostThreshold c) ∧ IsMiningNashEquilibrium c (nashAlloc c) := by
  have hpart : ∀ i, c i < equilibriumCostThreshold c := by
    intro i
    have herase_card : (Finset.univ.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp herase_card
    have hsum : ∑ k, c k = c i + c j := by
      rw [← Finset.add_sum_erase Finset.univ c (Finset.mem_univ i), hj, Finset.sum_singleton]
    rw [equilibriumCostThreshold_def, hcard]; norm_num; linarith [hc j]
  exact ⟨hpart, isMiningNashEquilibrium_nashAlloc (by omega) hc hpart⟩

/-- Scaling unit costs by block revenue $v$ scales the equilibrium cost threshold by $1 / v$. -/
theorem equilibriumCostThreshold_div_const [Fintype ι] (c : ι → ℝ) (v : ℝ) :
    equilibriumCostThreshold (fun j ↦ c j / v) = equilibriumCostThreshold c / v := by
  rw [equilibriumCostThreshold_def, equilibriumCostThreshold_def, ← Finset.sum_div,
    div_right_comm]

/-- Aggregate equilibrium mining effort under block revenue $v > 0$ equals $X^* = v / c^*$. -/
theorem totalAlloc_nashAlloc_rev [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {v : ℝ} (hv : 0 < v) {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    totalAlloc (nashAlloc (fun j ↦ c j / v)) = v / equilibriumCostThreshold c := by
  rw [totalAlloc_nashAlloc hn (fun j ↦ div_pos (hc j) hv),
    equilibriumCostThreshold_div_const, one_div_div]

/-- Equilibrium payoff of miner $i$ under block revenue $v > 0$ equals
$v (1 - c_i / c^*)^2$. -/
theorem miningPayoffRev_nashAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {v : ℝ} (hv : 0 < v) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (i : ι) :
    miningPayoffRev v c i (nashAlloc (fun j ↦ c j / v)) =
      v * (1 - c i / equilibriumCostThreshold c) ^ 2 := by
  rw [miningPayoffRev_eq_mul_miningPayoff hv.ne',
    miningPayoff_nashAlloc hn (fun j ↦ div_pos (hc j) hv),
    equilibriumCostThreshold_div_const, div_div_div_cancel_right₀ hv.ne']

/-- Equivalence between pure Nash equilibria of the unnormalized block-revenue game ($v > 0$) and
the unit-revenue game with normalized costs $c_j / v$. -/
theorem isNashEquilibriumOn_miningPayoffRev_iff [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 < v) (c x : ι → ℝ) :
    GameTheory.IsNashEquilibriumOn (miningStrategySet ι) (miningPayoffRev v c) x ↔
      IsMiningNashEquilibrium (fun j ↦ c j / v) x := by
  rw [GameTheory.isNashEquilibriumOn_iff, isMiningNashEquilibrium_iff]
  simp only [mem_miningStrategySet_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun y ↦
    imp_congr_right fun _ ↦ ?_
  rw [miningPayoffRev_eq_mul_miningPayoff hv.ne', miningPayoffRev_eq_mul_miningPayoff hv.ne']
  exact mul_le_mul_iff_right₀ hv

/-- Uniqueness and closed form of the pure Nash equilibrium for block revenue $v > 0$. -/
theorem isNashEquilibriumOn_miningPayoffRev_iff_eq_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {v : ℝ} (hv : 0 < v) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart_v : ∀ i, c i / v < equilibriumCostThreshold (fun j ↦ c j / v)) {x : ι → ℝ} :
    GameTheory.IsNashEquilibriumOn (miningStrategySet ι) (miningPayoffRev v c) x ↔
      x = nashAlloc (fun j ↦ c j / v) := by
  rw [isNashEquilibriumOn_miningPayoffRev_iff hv]
  exact isMiningNashEquilibrium_iff_eq_nashAlloc hn (fun j ↦ div_pos (hc j) hv) hpart_v

/-- In a symmetric game with $c_0 > 0$ and $n \ge 2$, $c_0 < c^*$ holds automatically. -/
theorem symmetricAlloc_lt_equilibriumCostThreshold [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (i : ι) :
    symmetricAlloc ι c₀ i < equilibriumCostThreshold (symmetricAlloc ι c₀) := by
  rw [symmetricAlloc_apply, equilibriumCostThreshold_symmetricAlloc,
    lt_div_iff₀ (cast_sub_one_pos_of_two_le hn)]
  nlinarith

/-- Closed-form individual Nash equilibrium effort $x_i^* = \frac{n - 1}{n^2 c_0}$ in the
symmetric mining game. -/
theorem nashAlloc_symmetricAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (i : ι) :
    nashAlloc (symmetricAlloc ι c₀) i =
      ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) ^ 2 * c₀) := by
  rw [nashAlloc_apply, symmetricAlloc_apply, equilibriumCostThreshold_symmetricAlloc]
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']; ring

/-- Closed-form aggregate Nash equilibrium effort $X^* = \frac{n - 1}{n c_0}$ in the symmetric
mining game. -/
theorem totalAlloc_nashAlloc_symmetricAlloc [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    totalAlloc (nashAlloc (symmetricAlloc ι c₀)) =
      ((Fintype.card ι : ℝ) - 1) / ((Fintype.card ι : ℝ) * c₀) := by
  rw [totalAlloc_nashAlloc hn (fun _ ↦ by simpa using hc₀),
    equilibriumCostThreshold_symmetricAlloc]
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  field_simp [hn_pos.ne', hn1_pos.ne', hc₀.ne']

/-! ### 2. Active-Miner Cost Sample Variance Bounds and Counterexample -/

private lemma sum_sq_sub_meanCost [Fintype ι] (hn : 1 ≤ Fintype.card ι) (c : ι → ℝ) :
    ∑ i, (c i - meanCost c) ^ 2 =
      (∑ i, c i ^ 2) - (∑ i, c i) ^ 2 / (Fintype.card ι : ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by exact_mod_cast hn
  have hexpand : ∑ i, (c i - meanCost c) ^ 2 =
      (∑ i, c i ^ 2) - 2 * meanCost c * (∑ i, c i) +
        (Fintype.card ι : ℝ) * meanCost c ^ 2 := by
    calc
      ∑ i, (c i - meanCost c) ^ 2 =
          ∑ i, (c i ^ 2 - 2 * meanCost c * c i + meanCost c ^ 2) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, c i ^ 2) - 2 * meanCost c * (∑ i, c i) +
          (Fintype.card ι : ℝ) * meanCost c ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hexpand, meanCost_def]; field_simp [hn_pos.ne']; ring

private lemma sum_sq_le_sq_sum {α : Type*} (s : Finset α) {d : α → ℝ}
    (hd : ∀ a ∈ s, 0 ≤ d a) :
    ∑ a ∈ s, d a ^ 2 ≤ (∑ a ∈ s, d a) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hda := hd a (Finset.mem_insert_self a s)
    have hds := Finset.sum_nonneg fun b hb ↦ hd b (Finset.mem_insert_of_mem hb)
    have ih' := ih fun b hb ↦ hd b (Finset.mem_insert_of_mem hb)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

/-- Intermediate upper bound on active-miner cost sample variance in terms of $c^*$ when all unit
costs satisfy $0 < c_i < 1$. -/
theorem costSampleVariance_lt_equilibriumCostThreshold_bound [Fintype ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc_pos : ∀ i, 0 < c i)
    (hc_lt_one : ∀ i, c i < 1) :
    costSampleVariance c <
      equilibriumCostThreshold c *
        (1 - ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι : ℝ) *
          equilibriumCostThreshold c) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have hsq_lt : ∑ i, c i ^ 2 < ∑ i, c i :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
      have := hc_pos i; have := hc_lt_one i; nlinarith
  rw [costSampleVariance_def, sum_sq_sub_meanCost (by omega) c, equilibriumCostThreshold_def]
  refine (div_lt_div_of_pos_right (by linarith :
    (∑ i, c i ^ 2) - (∑ i, c i) ^ 2 / (Fintype.card ι : ℝ) <
      (∑ i, c i) - (∑ i, c i) ^ 2 / (Fintype.card ι : ℝ)) hn1_pos).trans_eq ?_
  field_simp [hn_pos.ne', hn1_pos.ne']

/-- Sharp active-miner cost sample variance bound in terms of $c_{\max} = \max_i c_i$: for
$n \ge 2$ miners with $0 < c_i \le 1$ and $c_i < c^*$,
$\sigma_c^2 < c_{\max}\left(\frac{n}{n - 1} - c_{\max}\right)$. -/
theorem costSampleVariance_lt_max_cost_bound [Fintype ι] [Nonempty ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc_pos : ∀ i, 0 < c i)
    (hc_le_one : ∀ i, c i ≤ 1) (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    let cMax := Finset.univ.sup' Finset.univ_nonempty c
    costSampleVariance c <
      cMax * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) - cMax) := by
  intro cMax
  have hn_pos := cast_pos_of_two_le hn
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  obtain ⟨iMax, _, hiMax_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  have hcMax_pos : 0 < cMax := by dsimp [cMax]; rw [hiMax_eq]; exact hc_pos iMax
  have hcMax_le_one : cMax ≤ 1 := by dsimp [cMax]; rw [hiMax_eq]; exact hc_le_one iMax
  let d : ι → ℝ := fun i ↦ cMax - c i
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ sub_nonneg.mpr (Finset.le_sup' c (Finset.mem_univ i))
  let δ : ℝ := ∑ i, d i
  have hδ_nonneg : 0 ≤ δ := Finset.sum_nonneg fun i _ ↦ hd_nonneg i
  have hδ_eq : δ = (Fintype.card ι : ℝ) * cMax - ∑ i, c i := by
    dsimp [δ, d]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hδ_lt_cMax : δ < cMax := by
    have hpart_max : cMax < equilibriumCostThreshold c := by
      dsimp [cMax]; rw [hiMax_eq]; exact hpart iMax
    rw [equilibriumCostThreshold_def, lt_div_iff₀ hn1_pos] at hpart_max; linarith
  have hsum_d_sq : ∑ i, d i ^ 2 ≤ δ ^ 2 := sum_sq_le_sq_sum Finset.univ fun i _ ↦ hd_nonneg i
  have hvar_eq : ∑ i, (c i - meanCost c) ^ 2 = (∑ i, d i ^ 2) - δ ^ 2 / (Fintype.card ι : ℝ) := by
    have hmean_d : ∀ i, c i - meanCost c = -(d i - δ / (Fintype.card ι : ℝ)) := fun i ↦ by
      rw [meanCost_def, hδ_eq]; dsimp [d]; field_simp [hn_pos.ne']; ring
    calc
      ∑ i, (c i - meanCost c) ^ 2 = ∑ i, (d i - δ / (Fintype.card ι : ℝ)) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hmean_d i, neg_sq]
      _ = ∑ i, (d i ^ 2 - 2 * (δ / (Fintype.card ι : ℝ)) * d i +
            (δ / (Fintype.card ι : ℝ)) ^ 2) := Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i, d i ^ 2) - δ ^ 2 / (Fintype.card ι : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        field_simp [hn_pos.ne']; ring
  have hvar_le : costSampleVariance c ≤ δ ^ 2 / (Fintype.card ι : ℝ) := by
    rw [costSampleVariance_def, hvar_eq, div_le_iff₀ hn1_pos]
    have h2 : δ ^ 2 - δ ^ 2 / (Fintype.card ι : ℝ) =
        δ ^ 2 / (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by field_simp [hn_pos.ne']
    linarith
  have hδ_sq_lt : δ ^ 2 / (Fintype.card ι : ℝ) < cMax ^ 2 / (Fintype.card ι : ℝ) :=
    div_lt_div_of_pos_right (by nlinarith) hn_pos
  have hcMax_rhs : cMax ^ 2 / (Fintype.card ι : ℝ) <
      cMax * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) - cMax) := by
    have hn_ge2 : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hn
    have hdiff_pos : 0 < (Fintype.card ι : ℝ) ^ 2 - ((Fintype.card ι : ℝ) ^ 2 - 1) * cMax := by
      have : 0 < (Fintype.card ι : ℝ) ^ 2 - 1 := by nlinarith
      nlinarith
    have hquot : cMax * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) - cMax) -
        cMax ^ 2 / (Fintype.card ι : ℝ) =
        cMax * ((Fintype.card ι : ℝ) ^ 2 - ((Fintype.card ι : ℝ) ^ 2 - 1) * cMax) /
          ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)) := by
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have hpos_rhs := div_pos (mul_pos hcMax_pos hdiff_pos) (mul_pos hn_pos hn1_pos)
    linarith
  exact hvar_le.trans_lt (hδ_sq_lt.trans hcMax_rhs)

/-- Unnormalized block-revenue ($v > 0$) version of Observation 1: for $n \ge 2$ active miners
with $0 < c_i \le v$ and $c_i < c^*$,
$\sigma_c^2 < c_{\max}\left(\frac{n}{n - 1} v - c_{\max}\right)$. -/
theorem costSampleVariance_lt_max_cost_bound_rev [Fintype ι] [Nonempty ι]
    (hn : 2 ≤ Fintype.card ι) {v : ℝ} (hv : 0 < v) {c : ι → ℝ} (hc_pos : ∀ i, 0 < c i)
    (hc_le : ∀ i, c i ≤ v) (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    let cMax := Finset.univ.sup' Finset.univ_nonempty c
    costSampleVariance c <
      cMax * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * v - cMax) := by
  intro cMax; let c' : ι → ℝ := fun j ↦ c j / v
  have hpart' : ∀ i, c' i < equilibriumCostThreshold c' := fun i ↦ by
    dsimp [c']; rw [equilibriumCostThreshold_div_const]
    exact (div_lt_div_iff_of_pos_right hv).mpr (hpart i)
  have hbound := costSampleVariance_lt_max_cost_bound hn
    (fun i ↦ div_pos (hc_pos i) hv) (fun i ↦ (div_le_one hv).mpr (hc_le i)) hpart'
  dsimp only at hbound
  have hmean' : meanCost c' = meanCost c / v := by
    rw [meanCost_def, meanCost_def, ← Finset.sum_div, div_right_comm]
  have hvar' : costSampleVariance c' = costSampleVariance c / v ^ 2 := by
    rw [costSampleVariance_def, costSampleVariance_def, div_right_comm]
    congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [c']; rw [hmean', ← sub_div, div_pow]
  have hsup' : Finset.univ.sup' Finset.univ_nonempty c' = cMax / v := by
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      exact fun i _ ↦ (div_le_div_iff_of_pos_right hv).mpr (Finset.le_sup' c (Finset.mem_univ i))
    · obtain ⟨iMax, _, hiMax_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
      have hcMax_eq : cMax = c iMax := hiMax_eq
      rw [hcMax_eq]; exact Finset.le_sup' c' (Finset.mem_univ iMax)
  rw [hvar', hsup'] at hbound
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hv)).mp hbound
  have hrhs : cMax / v * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) - cMax / v) * v ^ 2 =
      cMax * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - 1) * v - cMax) := by
    field_simp [hv.ne']
  linarith

/-- Genuine-carrier counterexample showing that without $c_i \le 1$, the variance bound
$\sigma_c^2 < c_{\max}(\frac{n}{n-1} - c_{\max})$ fails on `Fin 2` under $c_i > 0$ and
$c_i < c^*$. -/
theorem exists_counterexample_obs_bound_without_lt_one :
    ∃ c : Fin 2 → ℝ,
      2 ≤ Fintype.card (Fin 2) ∧
      (∀ i, 0 < c i) ∧
      (∀ i, c i < equilibriumCostThreshold c) ∧
      costSampleVariance c = 1 / 2 ∧
      let cMax := Finset.univ.sup' Finset.univ_nonempty c
      cMax * ((Fintype.card (Fin 2) : ℝ) / ((Fintype.card (Fin 2) : ℝ) - 1) - cMax) = -21 / 4 ∧
      cMax * ((Fintype.card (Fin 2) : ℝ) / ((Fintype.card (Fin 2) : ℝ) - 1) - cMax) <
        costSampleVariance c := by
  have hvar : costSampleVariance (![5 / 2, 7 / 2] : Fin 2 → ℝ) = 1 / 2 := by
    rw [costSampleVariance_def, meanCost_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  refine ⟨![5 / 2, 7 / 2], by decide, ?_, ?_, hvar, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · have hcStar : equilibriumCostThreshold (![5 / 2, 7 / 2] : Fin 2 → ℝ) = 6 := by
      rw [equilibriumCostThreshold_def, Fin.sum_univ_two]; norm_num
    intro i; rw [hcStar]; fin_cases i <;> norm_num
  · dsimp only
    have hcMax : Finset.univ.sup' Finset.univ_nonempty (![5 / 2, 7 / 2] : Fin 2 → ℝ) = 7 / 2 := by
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; intro i _; fin_cases i <;> norm_num
      · exact (by norm_num : (7 / 2 : ℝ) ≤ (![5 / 2, 7 / 2] : Fin 2 → ℝ) 1).trans
          (Finset.le_sup' (![5 / 2, 7 / 2] : Fin 2 → ℝ) (Finset.mem_univ 1))
    rw [hcMax, hvar]; norm_num

/-- Direct refutation of the literal Observation 1 inequality when $c_i \le 1$ is omitted. -/
theorem not_obs_bound_literal :
    ¬ (∀ (n : ℕ) (hn : 2 ≤ n), ∀ c : Fin n → ℝ,
      (∀ i, 0 < c i) → (∀ i, c i < equilibriumCostThreshold c) →
      let cMax := Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))) c
      costSampleVariance c < cMax * ((n : ℝ) / ((n : ℝ) - 1) - cMax)) := by
  intro h
  obtain ⟨c, hn, hc_pos, hpart, _, _, hgt⟩ := exists_counterexample_obs_bound_without_lt_one
  have hlt :
      let cMax := Finset.univ.sup' Finset.univ_nonempty c
      costSampleVariance c < cMax * ((2 : ℝ) / ((2 : ℝ) - 1) - cMax) :=
    h 2 hn c hc_pos hpart
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hgt hlt
  exact not_lt_of_gt hgt hlt

/-! ### 3. Multi-Coin Spending Reparameterization and Dynamics Fixed Points -/

/-- Reparameterization of multi-blockchain strategic utility in terms of monetary spendings
$b_{ik} = c_{ik} x_{ik}$ and per-unit-spending return rates $v_{ik} = v_k / (X_k c_{ik})$. -/
theorem multiCoinStrategicPayoff_eq_quasiLinearSpendingPayoff [Fintype ι] [Fintype κ]
    (v : κ → ℝ) (c : ι → κ → ℝ) (i : ι) (x : ι → κ → ℝ) (hc : ∀ k, c i k ≠ 0) :
    multiCoinStrategicPayoff v c i x =
      quasiLinearSpendingPayoff (minerCoinRate v c x i) (fun k ↦ c i k * x i k) := by
  rw [multiCoinStrategicPayoff_def, quasiLinearSpendingPayoff_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [minerCoinRate_def]
  by_cases hX : coinTotalAlloc x k = 0
  · simp [hX]
  · have hck := hc k; field_simp [hX, hck]

/-- Factorization of miner $i$'s return rate $v_{ik}$ into network profitability ratio
$\mathrm{PFR}_k = v_k / b_k$ times relative cost efficiency $\bar{c}_k / c_{ik}$. -/
theorem minerCoinRate_eq_profitabilityRatio_mul [Fintype ι]
    (v : κ → ℝ) (c : ι → κ → ℝ) (x : ι → κ → ℝ) (b cBar : κ → ℝ) (i : ι) (k : κ)
    (hb : b k = cBar k * coinTotalAlloc x k) (hcBar : cBar k ≠ 0)
    (hX : coinTotalAlloc x k ≠ 0) (hc : c i k ≠ 0) :
    minerCoinRate v c x i k = profitabilityRatio v b k * (cBar k / c i k) := by
  rw [minerCoinRate_def, profitabilityRatio_def, hb]; field_simp [hcBar, hX, hc]

/-- At unit substitution parameter $\rho = 1$, quasi-CES spending utility reduces identically to
quasi-linear spending utility. -/
@[simp]
theorem quasiCESPayoff_one [Fintype κ] (rate b : κ → ℝ) :
    quasiCESPayoff rate 1 b = quasiLinearSpendingPayoff rate b := by
  rw [quasiCESPayoff_def, quasiLinearSpendingPayoff_def, div_one, Real.rpow_one]
  simp_rw [Real.rpow_one]

/-- Exact partial derivative $\frac{\partial \Pi_i}{\partial x_i}(x) = \frac{X_{-i}}{X^2} - c_i$
justifying the simultaneous Gradient Ascent update rule. -/
theorem hasDerivAt_miningPayoff_update [Fintype ι] [DecidableEq ι]
    (c x : ι → ℝ) (i : ι) (hpos : 0 < x i + otherAlloc x i) :
    HasDerivAt (fun y ↦ miningPayoff c i (Function.update x i y))
      (otherAlloc x i / totalAlloc x ^ 2 - c i) (x i) := by
  have hfun : (fun y ↦ miningPayoff c i (Function.update x i y)) =
      fun y ↦ y / (y + otherAlloc x i) - c i * y :=
    funext fun y ↦ miningPayoff_update_self c x i y
  rw [hfun]
  have hd : HasDerivAt (fun y ↦ y / (y + otherAlloc x i) - c i * y)
      ((1 * (x i + otherAlloc x i) - x i * 1) / (x i + otherAlloc x i) ^ 2 - c i * 1) (x i) :=
    ((hasDerivAt_id (x i)).div ((hasDerivAt_id (x i)).add_const (otherAlloc x i)) hpos.ne').sub
      ((hasDerivAt_id (x i)).const_mul (c i))
  have hderiv_eq :
      (1 * (x i + otherAlloc x i) - x i * 1) / (x i + otherAlloc x i) ^ 2 - c i * 1 =
        otherAlloc x i / totalAlloc x ^ 2 - c i := by
    rw [← self_add_otherAlloc x i]; ring
  rwa [hderiv_eq] at hd

/-- Expresses `gradientAscentStep` in terms of the unilateral payoff derivative when
$x_i + X_{-i} > 0$. -/
theorem gradientAscentStep_eq_add_mul_deriv [Fintype ι] [DecidableEq ι]
    (c θ x : ι → ℝ) (i : ι) (hpos : 0 < x i + otherAlloc x i) :
    gradientAscentStep c θ x i =
      x i + θ i * deriv (fun y ↦ miningPayoff c i (Function.update x i y)) (x i) := by
  rw [gradientAscentStep_def, (hasDerivAt_miningPayoff_update c x i hpos).deriv]

/-- `nashAlloc c` is a stationary point of simultaneous Gradient Ascent for any step-size
$\theta$. -/
theorem gradientAscentStep_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i) (θ : ι → ℝ) :
    gradientAscentStep c θ (nashAlloc c) = nashAlloc c := by
  have hcStar := equilibriumCostThreshold_pos hn hc
  ext i; rw [gradientAscentStep_def, otherAlloc_nashAlloc hn hc, totalAlloc_nashAlloc hn hc]
  have hzero : c i / equilibriumCostThreshold c ^ 2 / (1 / equilibriumCostThreshold c) ^ 2 -
      c i = 0 := by field_simp [hcStar.ne']; ring
  rw [hzero, mul_zero, add_zero]

/-- Among profiles with $X > 0$, `nashAlloc c` is the unique fixed point of simultaneous
Gradient Ascent with $\theta_i > 0$. -/
theorem gradientAscentStep_eq_self_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c θ x : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hθ : ∀ i, 0 < θ i) (hX : 0 < totalAlloc x) :
    gradientAscentStep c θ x = x ↔ x = nashAlloc c := by
  refine ⟨fun hfp ↦ ?_, fun h ↦ h ▸ gradientAscentStep_nashAlloc hn hc θ⟩
  have hother_eq : ∀ i, otherAlloc x i = c i * totalAlloc x ^ 2 := fun i ↦ by
    have hi := congr_fun hfp i; rw [gradientAscentStep_def] at hi
    have hmul0 : θ i * (otherAlloc x i / totalAlloc x ^ 2 - c i) = 0 := by linarith
    have hdiv_eq := sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (hθ i).ne')
    rw [← hdiv_eq, div_mul_cancel₀ _ (pow_ne_zero 2 hX.ne')]
  have hsum_other : ∑ i, otherAlloc x i = ((Fintype.card ι : ℝ) - 1) * totalAlloc x := by
    calc
      ∑ i, otherAlloc x i = ∑ i, (totalAlloc x - x i) :=
        Finset.sum_congr rfl fun i _ ↦ by have h := otherAlloc_add_self x i; linarith
      _ = ((Fintype.card ι : ℝ) - 1) * totalAlloc x := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← totalAlloc_def]; ring
  have hsum_rhs : ∑ i, otherAlloc x i = (∑ i, c i) * totalAlloc x ^ 2 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ hother_eq i
  have hcStar := equilibriumCostThreshold_pos hn hc
  have hn1_pos := cast_sub_one_pos_of_two_le hn
  have htot_eq : totalAlloc x = 1 / equilibriumCostThreshold c := by
    have hlin : (Fintype.card ι : ℝ) - 1 = (∑ i, c i) * totalAlloc x :=
      mul_right_cancel₀ hX.ne' (by nlinarith [hsum_other, hsum_rhs])
    have hsum_c : ∑ i, c i = ((Fintype.card ι : ℝ) - 1) * equilibriumCostThreshold c := by
      rw [equilibriumCostThreshold_def, mul_div_cancel₀ _ hn1_pos.ne']
    rw [hsum_c] at hlin
    have hprod : equilibriumCostThreshold c * totalAlloc x = 1 :=
      mul_left_cancel₀ hn1_pos.ne' (by linarith)
    rw [eq_div_iff hcStar.ne']; linarith
  ext i; have h := otherAlloc_add_self x i
  have hxi : x i = totalAlloc x - otherAlloc x i := by linarith
  rw [hxi, hother_eq i, htot_eq, nashAlloc_apply]; field_simp [hcStar.ne']

/-- Full feasible fixed-point characterization for simultaneous Gradient Ascent under active-miner
participation. -/
theorem feasible_and_gradientAscentStep_eq_self_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c θ x : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) (hθ : ∀ i, 0 < θ i) :
    ((∀ i, 0 ≤ x i) ∧ 0 < totalAlloc x ∧ gradientAscentStep c θ x = x) ↔ x = nashAlloc c := by
  refine ⟨fun ⟨_, hX, hfp⟩ ↦ (gradientAscentStep_eq_self_iff hn hc hθ hX).mp hfp, ?_⟩
  rintro rfl
  refine ⟨fun i ↦ (nashAlloc_pos hn hc hpart i).le, ?_, gradientAscentStep_nashAlloc hn hc θ⟩
  rw [totalAlloc_nashAlloc hn hc]; exact one_div_pos.mpr (equilibriumCostThreshold_pos hn hc)

/-- When $X_{-i} \le 1 / c_i$ with $X_{-i} \ge 0$ and $c_i > 0$, `bestResponseStep` agrees with
`rawBestResponseStep`. -/
theorem bestResponseStep_eq_rawBestResponseStep [Fintype ι] [DecidableEq ι]
    {c x : ι → ℝ} {i : ι} (hc : 0 < c i) (hother_nonneg : 0 ≤ otherAlloc x i)
    (hle : otherAlloc x i ≤ 1 / c i) :
    bestResponseStep c x i = rawBestResponseStep c x i := by
  rw [bestResponseStep_def, max_eq_right_iff, rawBestResponseStep_def]
  have hmul : otherAlloc x i * c i ≤ 1 := (le_div_iff₀ hc).mp hle
  have hsq_le : otherAlloc x i ^ 2 ≤ otherAlloc x i / c i := (le_div_iff₀ hc).mpr (by nlinarith)
  have hsqrt_le : otherAlloc x i ≤ Real.sqrt (otherAlloc x i / c i) :=
    (Real.sqrt_sq hother_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq_le)
  linarith

/-- Whenever $X_{-i} > 0$ and $c_i > 0$, `bestResponseStep c x i` is the unique best response
of miner $i$ on $[0, \infty)$. -/
theorem isBestResponseOn_iff_eq_bestResponseStep [Fintype ι] [DecidableEq ι]
    {c x : ι → ℝ} {i : ι} (hc : 0 < c i) (hother : 0 < otherAlloc x i) {y : ℝ} :
    GameTheory.IsBestResponseOn (miningStrategySet ι) (miningPayoff c) i x y ↔
      y = bestResponseStep c x i := by
  rw [GameTheory.isBestResponseOn_iff, mem_miningStrategySet_iff]
  simp_rw [mem_miningStrategySet_iff, miningPayoff_update_self]
  by_cases hlt : otherAlloc x i < 1 / c i
  · rw [bestResponseStep_eq_rawBestResponseStep hc hother.le hlt.le, rawBestResponseStep_def]
    let yStar := Real.sqrt (otherAlloc x i / c i) - otherAlloc x i
    have hyStar_pos := sqrt_div_sub_pos hc hother hlt
    refine ⟨fun ⟨hy, hmax⟩ ↦ by_contra fun hne ↦ ?_,
      fun h ↦ h ▸ ⟨hyStar_pos.le, fun z hz ↦ bestResponse_payoff_le hc hother hz⟩⟩
    have hstrict := bestResponse_payoff_lt_of_ne hc hother hy hne; dsimp only at hstrict
    have hle := hmax yStar hyStar_pos.le; linarith
  · rw [not_lt] at hlt
    have hbr_zero : bestResponseStep c x i = 0 := by
      rw [bestResponseStep_def, max_eq_left_iff, rawBestResponseStep_def]
      have hmul : 1 ≤ c i * otherAlloc x i := by have h1 := (div_le_iff₀ hc).mp hlt; linarith
      have hdiv_le : otherAlloc x i / c i ≤ otherAlloc x i ^ 2 :=
        (div_le_iff₀ hc).mpr (by nlinarith)
      have hsqrt_le : Real.sqrt (otherAlloc x i / c i) ≤ otherAlloc x i :=
        (Real.sqrt_le_sqrt hdiv_le).trans_eq (Real.sqrt_sq hother.le)
      linarith
    rw [hbr_zero]
    refine ⟨fun ⟨hy, hmax⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hle0 := hmax 0 le_rfl; simp only [zero_add, zero_div, mul_zero, sub_zero] at hle0
      exact (payoff_eq_zero_iff_of_inv_le hc hother hlt hy).mp
        (le_antisymm (payoff_nonpos_of_inv_le hc hother hlt hy) hle0)
    · subst h; exact ⟨le_rfl, fun z hz ↦ by
        simp only [zero_add, zero_div, mul_zero, sub_zero]
        exact payoff_nonpos_of_inv_le hc hother hlt hz⟩

/-- `nashAlloc c` is a fixed point of simultaneous Best Response under active-miner
participation. -/
theorem bestResponseStep_nashAlloc [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    bestResponseStep c (nashAlloc c) = nashAlloc c := by
  have hne := isMiningNashEquilibrium_nashAlloc hn hc hpart
  rw [isMiningNashEquilibrium_def,
    GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn] at hne
  ext i; exact ((isBestResponseOn_iff_eq_bestResponseStep (hc i)
    (otherAlloc_nashAlloc_pos hn hc i)).mp (hne i)).symm

/-- Fixed-point characterization of simultaneous Best Response on profiles with positive peer
allocations: `nashAlloc c` is the unique fixed point. -/
theorem bestResponseStep_eq_self_iff [Fintype ι] [DecidableEq ι]
    (hn : 2 ≤ Fintype.card ι) {c x : ι → ℝ} (hc : ∀ i, 0 < c i)
    (hpart : ∀ i, c i < equilibriumCostThreshold c) :
    (bestResponseStep c x = x ∧ ∀ i, 0 < otherAlloc x i) ↔ x = nashAlloc c := by
  refine ⟨fun ⟨hfp, hother⟩ ↦ ?_,
    fun h ↦ h ▸ ⟨bestResponseStep_nashAlloc hn hc hpart, otherAlloc_nashAlloc_pos hn hc⟩⟩
  have hne : IsMiningNashEquilibrium c x := by
    rw [isMiningNashEquilibrium_def, GameTheory.isNashEquilibriumOn_iff_forall_isBestResponseOn]
    intro i; rw [isBestResponseOn_iff_eq_bestResponseStep (hc i) (hother i)]
    exact (congr_fun hfp i).symm
  exact (isMiningNashEquilibrium_iff_eq_nashAlloc hn hc hpart).mp hne

end Papers.arxiv_2106_12332
