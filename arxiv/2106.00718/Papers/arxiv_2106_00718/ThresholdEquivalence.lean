module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Papadimitriou, Binghui Peng,
   "Public Goods Games in Directed Networks", arXiv:2106.00718,
   https://arxiv.org/abs/2106.00718. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00718.Defs
public import Papers.arxiv_2106_00718.PureDichotomyBase
public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Equivalence Between Threshold Games and Indivisible Public Goods Games

Formalizes Section 4.1 and Appendix A.1
of *Public Goods Games in Directed Networks* (`arXiv:2106.00718`) by Christos Papadimitriou and
Binghui Peng under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2106_00718.publicToThreshold`: exact map `x_i = min(-log (1 - s_i), 1)`
  from mixed profiles in an indivisible max public goods game to threshold-game profiles.
* `Papers.arxiv_2106_00718.thresholdToPublic`: exact map `s_i = 1 - p^(2 x_i)` (for
  `x_i ≤ 1/2 + ε`, else `1`) from threshold-game profiles to mixed public goods profiles.
* `Papers.arxiv_2106_00718.publicToThresholdRat`: fixed-degree polynomial-time rational
  approximation of `publicToThreshold`.
* `Papers.arxiv_2106_00718.thresholdEqSearch`,
  `Papers.arxiv_2106_00718.maxPublicGoodsWSNESearch`: encoded rational search problems for
  approximate threshold equilibria and approximate well-supported Nash equilibria.

## Main results

* `Papers.arxiv_2106_00718.neg_log_exp_sub_lt`, `Papers.arxiv_2106_00718.lt_neg_log_exp_add`:
  **Lemma A.1**.
* `Papers.arxiv_2106_00718.publicToThreshold_isWellSupportedApproxThresholdEq`,
  `Papers.arxiv_2106_00718.publicToThreshold_isApproxThresholdEq`: **Lemma 4.4(1)**.
* `Papers.arxiv_2106_00718.counterexample_thresholdToPublic_wsne`: compiling 3-vertex
  counterexample showing literal Definition 4.3 fails WSNE under `thresholdToPublic`.
* `Papers.arxiv_2106_00718.thresholdToPublic_isApproxMaxWSNE`,
  `Papers.arxiv_2106_00718.thresholdToPublic_isApproxMaxMixedNash`: sharp repairs of
  **Lemma 4.4(2)** yielding `(-4 * p * log p * ε)`-WSNE from well-supported threshold equilibria
  and expected-utility `(-4 * p * log p * ε)`-Nash from literal Definition 4.3 equilibria.
* `Papers.arxiv_2106_00718.exists_isMaxMixedNash`,
  `Papers.arxiv_2106_00718.maxPublicGoodsWSNESearch_isTotalSearch`: unconditional existence of
  exact mixed NE and rational `ε`-WSNE for every finite directed network.
* `Papers.arxiv_2106_00718.thresholdEqSearch_searchReducible_maxPublicGoodsWSNESearch`:
  polynomial-time `SearchReducible` reduction on bounded-in-degree networks. -/

public section

namespace Papers.arxiv_2106_00718

open scoped BigOperators
open Cslib.Complexity Turing.MultiTapeTM

/-- Local decidability instance for `G.toDigraph.Adj` in `ThresholdEquivalence`. -/
local instance instDecidableRelGraphToDigraphTE (G : Graph) : DecidableRel G.toDigraph.Adj :=
  graphDigraphDec G

/-! ### Lemma A.1 (`\label{lem:calculate1}`, `main.tex:1198-1218`) -/

private theorem exp_neg_gt_one_third {t : ℝ} (ht1 : t < 1) : (1 / 3 : ℝ) < Real.exp (-t) := by
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h1 : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.exp_pos 1) hexp1
  have h2 : (Real.exp 1)⁻¹ = Real.exp (-1) := (Real.exp_neg 1).symm
  have h3 : Real.exp (-1) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith)
  linarith

private theorem exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hb := Real.exp_bound' hx0 hx1 (n := 2) (by omega)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    Nat.cast_one, pow_zero, pow_one, div_one, zero_add] at hb
  norm_num at hb
  nlinarith

/-- **Lemma A.1 (positivity guard)**: `e^{-t} - ε > 0` for `t < 1` and `ε < 1/10`. -/
theorem exp_neg_sub_pos {t ε : ℝ} (ht1 : t < 1) (hε : ε < 1 / 10) : 0 < Real.exp (-t) - ε := by
  linarith [exp_neg_gt_one_third ht1]

/-- **Lemma A.1(1) (`\label{lem:calculate1}`, `main.tex:1203`)**:
`-\log(e^{-t} - \varepsilon) < t + 8\varepsilon` for `0 < t < 1` and
`0 < ε < min(1/10, t/8, (1-t)/8)`. -/
theorem neg_log_exp_sub_lt {t ε : ℝ} (_ht0 : 0 < t) (ht1 : t < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) : -Real.log (Real.exp (-t) - ε) < t + 8 * ε := by
  have hpos : 0 < Real.exp (-t) - ε := exp_neg_sub_pos ht1 hε1
  have hlog : -(t + 8 * ε) < Real.log (Real.exp (-t) - ε) := by
    rw [Real.lt_log_iff_exp_lt hpos]
    have h8 : Real.exp (-(t + 8 * ε)) = Real.exp (-t) * Real.exp (-(8 * ε)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h8]
    have hexp_ge : 1 + 8 * ε + 32 * ε ^ 2 ≤ Real.exp (8 * ε) := by
      have hs := Real.sum_le_exp_of_nonneg (x := 8 * ε) (by linarith) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, Nat.cast_one, div_one, zero_add] at hs
      linarith
    have hprod : 1 < (1 - 3 * ε) * Real.exp (8 * ε) := by
      have h13 : 0 < 1 - 3 * ε := by linarith
      have hmul : (1 - 3 * ε) * (1 + 8 * ε + 32 * ε ^ 2) ≤ (1 - 3 * ε) * Real.exp (8 * ε) :=
        mul_le_mul_of_nonneg_left hexp_ge (by linarith)
      have hpoly : 1 < (1 - 3 * ε) * (1 + 8 * ε + 32 * ε ^ 2) := by
        have hsq : ε ^ 2 < (1 / 10) * ε := by nlinarith
        have hcube : ε ^ 3 < (1 / 100) * ε := by nlinarith
        nlinarith
      linarith
    have hneg_lt : Real.exp (-(8 * ε)) < 1 - 3 * ε := by
      rw [Real.exp_neg]
      exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos _)).mpr (by linarith)
    have h3 : (1 / 3 : ℝ) < Real.exp (-t) := exp_neg_gt_one_third ht1
    have hfactor : 3 * ε < 1 - Real.exp (-(8 * ε)) := by linarith
    have hmul2 : (1 / 3 : ℝ) * (3 * ε) < Real.exp (-t) * (1 - Real.exp (-(8 * ε))) := by
      nlinarith [Real.exp_pos (-t)]
    linarith
  linarith

/-- **Lemma A.1(2) (`\label{lem:calculate1}`, `main.tex:1204`)**:
`t - 8\varepsilon < -\log(e^{-t} + \varepsilon)` for `0 < t < 1` and `0 < ε`. -/
theorem lt_neg_log_exp_add {t ε : ℝ} (_ht0 : 0 < t) (ht1 : t < 1) (hε0 : 0 < ε) :
    t - 8 * ε < -Real.log (Real.exp (-t) + ε) := by
  have hpos : 0 < Real.exp (-t) + ε := by linarith [Real.exp_pos (-t)]
  have hlog : Real.log (Real.exp (-t) + ε) < -(t - 8 * ε) := by
    rw [Real.log_lt_iff_lt_exp hpos]
    have h8 : Real.exp (-(t - 8 * ε)) = Real.exp (-t) * Real.exp (8 * ε) := by
      rw [← Real.exp_add]; ring_nf
    rw [h8]
    have hlin : 1 + 8 * ε ≤ Real.exp (8 * ε) := by linarith [Real.add_one_le_exp (8 * ε)]
    have h3 : (1 / 3 : ℝ) < Real.exp (-t) := exp_neg_gt_one_third ht1
    nlinarith [Real.exp_pos (-t)]
  linarith

/-! ### Lemma 4.4(1): Public Goods Game → Threshold Game (`main.tex:679, 1135-1180`) -/

section PublicToThreshold

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact transformation `x_i = min(-log(1 - s_i), 1)` (with `x_i = 1` at `s_i = 1`) mapping mixed
public goods strategies `s : V → ℝ` into threshold-game strategies (`main.tex:1141`). -/
@[expose] noncomputable def publicToThreshold (s : V → ℝ) (i : V) : ℝ :=
  if s i = 1 then 1 else min (-Real.log (1 - s i)) 1

omit [Fintype V] [DecidableEq V] in
theorem publicToThreshold_mem_Icc {s : V → ℝ} (hs : ∀ i, 0 ≤ s i ∧ s i ≤ 1) (i : V) :
    0 ≤ publicToThreshold s i ∧ publicToThreshold s i ≤ 1 := by
  unfold publicToThreshold
  split_ifs with h1
  · exact ⟨by norm_num, le_rfl⟩
  · rcases hs i with ⟨h0, hle1⟩
    have hpos : 0 < 1 - s i := by
      have : s i < 1 := lt_of_le_of_ne hle1 h1
      linarith
    have hlog : Real.log (1 - s i) ≤ 0 := Real.log_nonpos hpos.le (by linarith)
    exact ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩

/-- **Lemma 4.4(1) (`\label{lem:threshold-to-public}`, `main.tex:679, 1135-1180`)**:
Any `ε`-WSNE of the indivisible max public goods game with price `p = e^{-t}` maps under
`publicToThreshold` to a well-supported `8ε`-approximate equilibrium of the threshold game
`\mathcal{G}(V, E, t)`. -/
theorem publicToThreshold_isWellSupportedApproxThresholdEq
    (G : Digraph V) [DecidableRel G.Adj] {t ε : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) (_hε2 : ε < t / 8) (hε3 : ε < (1 - t) / 8)
    {s : V → ℝ} (hs : IsApproxMaxWSNE G (Real.exp (-t)) ε s) :
    IsWellSupportedApproxThresholdEq G t (8 * ε) (publicToThreshold s) := by
  refine ⟨fun i ↦ publicToThreshold_mem_Icc hs.1 i, fun i ↦ ?_⟩
  constructor
  · -- Case 1: ∑_{j ∈ N_i} x_j > t + 8ε ⇒ x_i = 0
    intro hgt
    have hsi0 : s i = 0 := by
      by_contra hne
      have hpos : 0 < s i := lt_of_le_of_ne (hs.1 i).1 (Ne.symm hne)
      have hws := (hs.2 i).1 hpos
      have hdiff := maxPureExpectedUtility_true_sub_false G (Real.exp (-t)) s i
      have hprod_ge : Real.exp (-t) - ε ≤ ∏ j ∈ inNeighbors G i, (1 - s j) := by linarith
      have hprod_pos : 0 < Real.exp (-t) - ε := exp_neg_sub_pos ht1 hε1
      have hne_one : ∀ j ∈ inNeighbors G i, s j ≠ 1 := by
        intro j hj h1
        have hzero : ∏ u ∈ inNeighbors G i, (1 - s u) = 0 :=
          Finset.prod_eq_zero hj (by simp [h1])
        linarith
      have hfac_pos : ∀ j ∈ inNeighbors G i, 0 < 1 - s j := by
        intro j hj
        have hlt : s j < 1 := lt_of_le_of_ne (hs.1 j).2 (hne_one j hj)
        linarith
      have hlog_le : Real.log (Real.exp (-t) - ε) ≤
          Real.log (∏ j ∈ inNeighbors G i, (1 - s j)) :=
        Real.log_le_log hprod_pos hprod_ge
      rw [Real.log_prod fun j hj ↦ ne_of_gt (hfac_pos j hj)] at hlog_le
      have hsum_le : inNeighborSum G (publicToThreshold s) i ≤
          ∑ j ∈ inNeighbors G i, (-Real.log (1 - s j)) := by
        rw [inNeighborSum_eq_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        unfold publicToThreshold
        simp only [hne_one j hj, ↓reduceIte]
        exact min_le_left _ _
      have hneg_sum : ∑ j ∈ inNeighbors G i, (-Real.log (1 - s j)) =
          -(∑ j ∈ inNeighbors G i, Real.log (1 - s j)) := by
        rw [Finset.sum_neg_distrib]
      have hcalc := neg_log_exp_sub_lt ht0 ht1 hε0 hε1
      linarith
    unfold publicToThreshold
    rw [hsi0]
    norm_num
  · -- Case 2: ∑_{j ∈ N_i} x_j < t - 8ε ⇒ x_i = 1
    intro hlt
    have hall_lt1 : ∀ j ∈ inNeighbors G i, publicToThreshold s j < 1 := by
      intro j hj
      have hle : publicToThreshold s j ≤ inNeighborSum G (publicToThreshold s) i :=
        Finset.single_le_sum (fun u _ ↦ (publicToThreshold_mem_Icc hs.1 u).1) hj
      linarith
    have hne_one : ∀ j ∈ inNeighbors G i, s j ≠ 1 := by
      intro j hj h1
      have hxj : publicToThreshold s j = 1 := by simp [publicToThreshold, h1]
      linarith [hall_lt1 j hj]
    have hxj_eq : ∀ j ∈ inNeighbors G i, publicToThreshold s j = -Real.log (1 - s j) := by
      intro j hj
      have hlt1 := hall_lt1 j hj
      unfold publicToThreshold at hlt1 ⊢
      simp only [hne_one j hj, ↓reduceIte] at hlt1 ⊢
      exact min_eq_left (by
        by_contra hge; push Not at hge
        have : min (-Real.log (1 - s j)) 1 = 1 := min_eq_right hge.le
        linarith)
    have hprod_eq : ∏ j ∈ inNeighbors G i, (1 - s j) =
        Real.exp (-inNeighborSum G (publicToThreshold s) i) := by
      rw [inNeighborSum_eq_sum]
      rw [Finset.sum_congr rfl fun j hj ↦ hxj_eq j hj, Finset.sum_neg_distrib, neg_neg,
        Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hpos : 0 < 1 - s j := by
        have : s j < 1 := lt_of_le_of_ne (hs.1 j).2 (hne_one j hj)
        linarith
      exact (Real.exp_log hpos).symm
    have hprod_gt : Real.exp (-t) + ε < ∏ j ∈ inNeighbors G i, (1 - s j) := by
      rw [hprod_eq]
      have hcalc := lt_neg_log_exp_add ht0 ht1 hε0
      have hpos : 0 < Real.exp (-t) + ε := by linarith [Real.exp_pos (-t)]
      have h1 : Real.log (Real.exp (-t) + ε) < -inNeighborSum G (publicToThreshold s) i := by
        linarith
      exact (Real.log_lt_iff_lt_exp hpos).mp h1
    have hsi1 : s i = 1 := by
      by_contra hne
      have hlt1 : s i < 1 := lt_of_le_of_ne (hs.1 i).2 hne
      have hws := (hs.2 i).2 hlt1
      have hdiff := maxPureExpectedUtility_true_sub_false G (Real.exp (-t)) s i
      linarith
    simp [publicToThreshold, hsi1]

/-- Corollary of **Lemma 4.4(1)** for literal Definition 4.3 (`IsApproxThresholdEq`). -/
theorem publicToThreshold_isApproxThresholdEq
    (G : Digraph V) [DecidableRel G.Adj] {t ε : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hε0 : 0 < ε)
    (hε1 : ε < 1 / 10) (hε2 : ε < t / 8) (hε3 : ε < (1 - t) / 8)
    {s : V → ℝ} (hs : IsApproxMaxWSNE G (Real.exp (-t)) ε s) :
    IsApproxThresholdEq G t (8 * ε) (publicToThreshold s) :=
  (publicToThreshold_isWellSupportedApproxThresholdEq G ht0 ht1 hε0 hε1 hε2 hε3
    hs).isApproxThresholdEq (by linarith)

/-- Perturbing the price `p` by at most `δ` shifts the WSNE error by at most `δ`. -/
theorem isApproxMaxWSNE_of_cost_close (G : Digraph V) [DecidableRel G.Adj] {p₁ p₂ ε δ : ℝ}
    {s : V → ℝ} (h : IsApproxMaxWSNE G p₁ ε s) (hclose : |p₁ - p₂| ≤ δ) :
    IsApproxMaxWSNE G p₂ (ε + δ) s := by
  have habs := abs_le.mp hclose
  refine ⟨h.1, fun i ↦ ⟨fun hpos ↦ ?_, fun hlt ↦ ?_⟩⟩
  · have h1 := (h.2 i).1 hpos
    simp only [maxPureExpectedUtility_true, maxPureExpectedUtility_false] at h1 ⊢
    linarith
  · have h2 := (h.2 i).2 hlt
    simp only [maxPureExpectedUtility_true, maxPureExpectedUtility_false] at h2 ⊢
    linarith

end PublicToThreshold

/-! ### Lemma 4.4(2): Threshold Game → Public Goods Game (`main.tex:680, 1181-1197`) -/

section ThresholdToPublic

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Transformation `s_i = if x_i ≤ 1/2 + ε then 1 - p^(2 x_i) else 1` mapping threshold-game
profiles (`t = 1/2`) to mixed public goods profiles (`main.tex:1184-1189`). -/
@[expose] noncomputable def thresholdToPublic (p ε : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  if x i ≤ 1 / 2 + ε then 1 - p ^ (2 * x i) else 1

omit [Fintype V] [DecidableEq V] in
theorem thresholdToPublic_mem_Icc {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : V) :
    0 ≤ thresholdToPublic p ε x i ∧ thresholdToPublic p ε x i ≤ 1 := by
  unfold thresholdToPublic
  split_ifs
  · have hpos : 0 < p ^ (2 * x i) := Real.rpow_pos_of_pos hp0 _
    have hle1 : p ^ (2 * x i) ≤ 1 :=
      Real.rpow_le_one hp0.le hp1.le (by linarith [(hx i).1])
    exact ⟨by linarith, by linarith⟩
  · exact ⟨by norm_num, le_rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem one_sub_thresholdToPublic_le {p ε : ℝ} (hp0 : 0 < p) (x : V → ℝ) (j : V) :
    1 - thresholdToPublic p ε x j ≤ p ^ (2 * x j) := by
  unfold thresholdToPublic
  split_ifs
  · linarith
  · linarith [Real.rpow_pos_of_pos hp0 (2 * x j)]

private theorem prod_one_sub_thresholdToPublic_le (G : Digraph V) [DecidableRel G.Adj]
    {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : V → ℝ} (hx : ∀ j, 0 ≤ x j ∧ x j ≤ 1) (i : V) :
    ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) ≤
      p ^ (2 * inNeighborSum G x i) := by
  have h1 : ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) ≤
      ∏ j ∈ inNeighbors G i, p ^ (2 * x j) := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ one_sub_thresholdToPublic_le hp0 x j)
    linarith [(thresholdToPublic_mem_Icc (ε := ε) hp0 hp1 hx j).2]
  have h2 : ∏ j ∈ inNeighbors G i, p ^ (2 * x j) = p ^ (2 * inNeighborSum G x i) := by
    rw [inNeighborSum_eq_sum, Finset.mul_sum, Real.rpow_sum_of_pos hp0]
  linarith

private theorem prod_one_sub_thresholdToPublic_eq (G : Digraph V) [DecidableRel G.Adj]
    {p ε : ℝ} (hp0 : 0 < p) {x : V → ℝ} (i : V)
    (hle : ∀ j ∈ inNeighbors G i, x j ≤ 1 / 2 + ε) :
    ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) =
      p ^ (2 * inNeighborSum G x i) := by
  rw [inNeighborSum_eq_sum, Finset.mul_sum, Real.rpow_sum_of_pos hp0]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  unfold thresholdToPublic
  simp only [hle j hj, ↓reduceIte]
  ring

private theorem rpow_band_bound {p ε y : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 ≤ ε)
    (hlam : -2 * Real.log p * ε ≤ 1) (hy1 : 1 / 2 - ε ≤ y) (hy2 : y ≤ 1 / 2 + ε) :
    |p ^ (2 * y) - p| ≤ -4 * p * Real.log p * ε := by
  have hlog_neg : Real.log p < 0 := Real.log_neg hp0 hp1
  let lam : ℝ := -2 * Real.log p * ε
  have hlam0 : 0 ≤ lam := by dsimp only [lam]; nlinarith
  have hlam1 : lam ≤ 1 := hlam
  have hupper : p ^ (2 * y) - p ≤ -4 * p * Real.log p * ε := by
    have hmono : p ^ (2 * y) ≤ p ^ (1 - 2 * ε) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
    have hexp : p ^ (1 - 2 * ε) = p * Real.exp lam := by
      rw [Real.rpow_def_of_pos hp0]
      have heq : Real.log p * (1 - 2 * ε) = Real.log p + lam := by dsimp only [lam]; ring
      rw [heq, Real.exp_add, Real.exp_log hp0]
    have hb := exp_sub_one_le_two_mul hlam0 hlam1
    have hmul : p * (Real.exp lam - 1) ≤ p * (2 * lam) := mul_le_mul_of_nonneg_left hb hp0.le
    dsimp only [lam] at hmul
    linarith
  have hlower : p - p ^ (2 * y) ≤ -4 * p * Real.log p * ε := by
    have hmono : p ^ (1 + 2 * ε) ≤ p ^ (2 * y) :=
      Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
    have hexp : p ^ (1 + 2 * ε) = p * Real.exp (-lam) := by
      rw [Real.rpow_def_of_pos hp0]
      have heq : Real.log p * (1 + 2 * ε) = Real.log p + -lam := by dsimp only [lam]; ring
      rw [heq, Real.exp_add, Real.exp_log hp0]
    have hb : 1 - lam ≤ Real.exp (-lam) := by linarith [Real.add_one_le_exp (-lam)]
    have hmul : p * (1 - Real.exp (-lam)) ≤ p * lam :=
      mul_le_mul_of_nonneg_left (by linarith) hp0.le
    dsimp only [lam] at hmul
    nlinarith
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- **Counterexample to literal Lemma 4.4(2) under Definition 4.3 (`main.tex:660-681, 1181-1196`)**:
On the 3-vertex digraph `0 → 1 ← 2` with `p = 1/2` and `ε = 1/100`, the profile
`x = (1, 1/100, 1)` satisfies literal Definition 4.3 (`IsApproxThresholdEq`), yet
`thresholdToPublic (1/2) (1/100) x` puts positive mass `1 - (1/2)^(1/50) > 0` on action `1` at
vertex `1` despite a strict utility deficit `1/2 > -4 * (1/2) * log (1/2) * (1/100)`, violating
`IsApproxMaxWSNE`. -/
theorem counterexample_thresholdToPublic_wsne :
    let G : Digraph (Fin 3) := { Adj := fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 1) }
    let _ : DecidableRel G.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))
    let x : Fin 3 → ℝ := fun i ↦ if i = 1 then 1 / 100 else 1
    IsApproxThresholdEq G (1 / 2) (1 / 100) x ∧
      ¬ IsApproxMaxWSNE G (1 / 2) (-4 * (1 / 2) * Real.log (1 / 2) * (1 / 100))
          (thresholdToPublic (1 / 2) (1 / 100) x) := by
  intro G _ x
  have hin0 : inNeighbors G 0 = ∅ := by ext j; fin_cases j <;> simp [mem_inNeighbors, G]
  have hin2 : inNeighbors G 2 = ∅ := by ext j; fin_cases j <;> simp [mem_inNeighbors, G]
  have hin1 : inNeighbors G 1 = {0, 2} := by ext j; fin_cases j <;> simp [mem_inNeighbors, G]
  constructor
  · refine ⟨fun i ↦ by fin_cases i <;> (simp only [x]; norm_num), fun i ↦ ?_⟩
    fin_cases i
    · change (1 / 2 + 1 / 100 < inNeighborSum G x 0 → x 0 ≤ 1 / 100) ∧
        (inNeighborSum G x 0 < 1 / 2 - 1 / 100 → 1 - 1 / 100 ≤ x 0)
      have hs0 : inNeighborSum G x 0 = 0 := by rw [inNeighborSum_eq_sum, hin0, Finset.sum_empty]
      rw [hs0]; simp only [x]; constructor <;> intro <;> norm_num at *
    · change (1 / 2 + 1 / 100 < inNeighborSum G x 1 → x 1 ≤ 1 / 100) ∧
        (inNeighborSum G x 1 < 1 / 2 - 1 / 100 → 1 - 1 / 100 ≤ x 1)
      have hs1 : inNeighborSum G x 1 = 2 := by
        rw [inNeighborSum_eq_sum, hin1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
        simp [x]; norm_num
      rw [hs1]; simp only [x]; constructor <;> intro <;> norm_num at *
    · change (1 / 2 + 1 / 100 < inNeighborSum G x 2 → x 2 ≤ 1 / 100) ∧
        (inNeighborSum G x 2 < 1 / 2 - 1 / 100 → 1 - 1 / 100 ≤ x 2)
      have hs2 : inNeighborSum G x 2 = 0 := by rw [inNeighborSum_eq_sum, hin2, Finset.sum_empty]
      rw [hs2]; simp only [x]; constructor <;> intro <;> norm_num at *
  · intro hws
    have hs1_pos : 0 < thresholdToPublic (1 / 2) (1 / 100) x 1 := by
      unfold thresholdToPublic
      have hx1 : x 1 = 1 / 100 := by simp [x]
      split_ifs with h
      · rw [hx1]
        have hlt : (1 / 2 : ℝ) ^ (2 * (1 / 100 : ℝ)) < 1 :=
          Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
        linarith
      · norm_num
    have hs0 : thresholdToPublic (1 / 2) (1 / 100) x 0 = 1 := by
      unfold thresholdToPublic; simp [x]; norm_num
    have hs2 : thresholdToPublic (1 / 2) (1 / 100) x 2 = 1 := by
      unfold thresholdToPublic; simp [x]; norm_num
    have hcond := (hws.2 1).1 hs1_pos
    have hdiff := maxPureExpectedUtility_true_sub_false G (1 / 2)
      (thresholdToPublic (1 / 2) (1 / 100) x) 1
    have hprod : ∏ j ∈ inNeighbors G 1, (1 - thresholdToPublic (1 / 2) (1 / 100) x j) = 0 := by
      rw [hin1, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2), hs0, hs2]
      norm_num
    have hlog2 : -Real.log (1 / 2) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hcp : -4 * (1 / 2 : ℝ) * Real.log (1 / 2) * (1 / 100) < 1 / 50 := by
      have : -4 * (1 / 2 : ℝ) * Real.log (1 / 2) * (1 / 100) = Real.log 2 / 50 := by
        rw [show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]; ring
      linarith
    linarith

/-- **Lemma 4.4(2), Sharp Repair A (`\label{lem:threshold-to-public}`, `main.tex:680, 1181-1197`)**:
For `0 < p < 1`, `0 ≤ ε < 1/4`, and `-2 * log p * ε ≤ 1`, `thresholdToPublic p ε` maps any
well-supported `ε`-approximate threshold equilibrium (`t = 1/2`) to a `(-4 * p * log p * ε)`-WSNE
of the indivisible max public goods game. -/
theorem thresholdToPublic_isApproxMaxWSNE (G : Digraph V) [DecidableRel G.Adj] {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    (hlam : -2 * Real.log p * ε ≤ 1)
    {x : V → ℝ} (hx : IsWellSupportedApproxThresholdEq G (1 / 2) ε x) :
    IsApproxMaxWSNE G p (-4 * p * Real.log p * ε) (thresholdToPublic p ε x) := by
  have hcp0 : 0 ≤ -4 * p * Real.log p * ε := by
    have hlog : Real.log p < 0 := Real.log_neg hp0 hp1
    have h1 : 0 ≤ -4 * p * Real.log p := by nlinarith
    exact mul_nonneg h1 hε0
  refine ⟨fun i ↦ thresholdToPublic_mem_Icc hp0 hp1 hx.1 i, fun i ↦ ?_⟩
  have hdiff := maxPureExpectedUtility_true_sub_false G p (thresholdToPublic p ε x) i
  by_cases hgt : 1 / 2 + ε < inNeighborSum G x i
  · -- Sum > 1/2 + ε ⇒ x_i = 0 ⇒ s_i = 0, and ∏ (1 - s_j) ≤ p^(2 ∑ x_j) < p
    have hxi : x i = 0 := (hx.2 i).1 hgt
    have hsi : thresholdToPublic p ε x i = 0 := by
      unfold thresholdToPublic
      split_ifs with h
      · rw [hxi]; norm_num
      · exfalso; exact h (by linarith)
    have hprod_le : ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) ≤ p := by
      calc ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j)
          ≤ p ^ (2 * inNeighborSum G x i) := prod_one_sub_thresholdToPublic_le G hp0 hp1 hx.1 i
        _ ≤ p ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
        _ = p := Real.rpow_one p
    refine ⟨fun hpos ↦ by linarith, fun _ ↦ by linarith⟩
  · by_cases hlt : inNeighborSum G x i < 1 / 2 - ε
    · -- Sum < 1/2 - ε ⇒ x_i = 1 ⇒ s_i = 1, and ∏ (1 - s_j) = p^(2 ∑ x_j) ≥ p
      have hxi : x i = 1 := (hx.2 i).2 hlt
      have hsi : thresholdToPublic p ε x i = 1 := by
        unfold thresholdToPublic
        have hnot : ¬ x i ≤ 1 / 2 + ε := by linarith
        simp only [hnot, ↓reduceIte]
      have hall : ∀ j ∈ inNeighbors G i, x j ≤ 1 / 2 + ε := fun j hj ↦ by
        have := Finset.single_le_sum (fun u _ ↦ (hx.1 u).1) hj
        change x j ≤ inNeighborSum G x i at this
        linarith
      have hprod_ge : p ≤ ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) := by
        rw [prod_one_sub_thresholdToPublic_eq G hp0 i hall]
        calc p = p ^ (1 : ℝ) := (Real.rpow_one p).symm
          _ ≤ p ^ (2 * inNeighborSum G x i) :=
              Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
      refine ⟨fun _ ↦ by linarith, fun hlt1 ↦ by linarith⟩
    · -- Band: 1/2 - ε ≤ ∑ x_j ≤ 1/2 + ε ⇒ |U(1) - U(0)| ≤ -4 p log(p) ε
      have hall : ∀ j ∈ inNeighbors G i, x j ≤ 1 / 2 + ε := fun j hj ↦ by
        have := Finset.single_le_sum (fun u _ ↦ (hx.1 u).1) hj
        change x j ≤ inNeighborSum G x i at this
        linarith
      rw [prod_one_sub_thresholdToPublic_eq G hp0 i hall] at hdiff
      have hbd := abs_le.mp (rpow_band_bound hp0 hp1 hε0 hlam (not_lt.mp hlt) (not_lt.mp hgt))
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩

/-- **Lemma 4.4(2), Sharp Repair B (`\label{lem:threshold-to-public}`, `main.tex:680, 1181-1197`)**:
Under literal Definition 4.3 (`IsApproxThresholdEq`), `thresholdToPublic p ε` yields an
expected-utility `(-4 * p * log p * ε)`-approximate mixed Nash equilibrium (`IsApproxMaxMixedNash`)
for all `0 < p < 1`, `0 ≤ ε < 1/4`, and `-2 * log p * ε ≤ 1`. -/
theorem thresholdToPublic_isApproxMaxMixedNash (G : Digraph V) [DecidableRel G.Adj] {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 ≤ ε) (hε4 : ε < 1 / 4)
    (hlam : -2 * Real.log p * ε ≤ 1)
    {x : V → ℝ} (hx : IsApproxThresholdEq G (1 / 2) ε x) :
    IsApproxMaxMixedNash G p (-4 * p * Real.log p * ε) (thresholdToPublic p ε x) := by
  have hlog_neg : Real.log p < 0 := Real.log_neg hp0 hp1
  have hcp0 : 0 ≤ -4 * p * Real.log p * ε := mul_nonneg (by nlinarith) hε0
  refine ⟨fun i ↦ thresholdToPublic_mem_Icc hp0 hp1 hx.1 i, fun i a ↦ ?_⟩
  have hsi := thresholdToPublic_mem_Icc (ε := ε) hp0 hp1 hx.1 i
  have hdiff := maxPureExpectedUtility_true_sub_false G p (thresholdToPublic p ε x) i
  rw [maxMixedUtility_eq_linear_comb]
  by_cases hgt : 1 / 2 + ε < inNeighborSum G x i
  · -- Sum > 1/2 + ε ⇒ 0 ≤ x_i ≤ ε ⇒ s_i ≤ -2 log(p) ε, and U(1) ≤ U(0) with U(0) - U(1) ≤ p
    have hxi_le : x i ≤ ε := (hx.2 i).1 hgt
    have hsi_le : thresholdToPublic p ε x i ≤ -2 * Real.log p * ε := by
      unfold thresholdToPublic
      have hle : x i ≤ 1 / 2 + ε := by linarith
      simp only [hle, ↓reduceIte]
      have hpow : p ^ (2 * ε) ≤ p ^ (2 * x i) :=
        Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
      have hexp : p ^ (2 * ε) = Real.exp (2 * Real.log p * ε) := by
        rw [Real.rpow_def_of_pos hp0]; ring_nf
      have hlin : 2 * Real.log p * ε + 1 ≤ Real.exp (2 * Real.log p * ε) :=
        Real.add_one_le_exp _
      linarith
    have hprod_nn : 0 ≤ ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) :=
      Finset.prod_nonneg fun j _ ↦ by
        linarith [(thresholdToPublic_mem_Icc (ε := ε) hp0 hp1 hx.1 j).2]
    have hprod_le : ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) ≤ p := by
      calc ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j)
          ≤ p ^ (2 * inNeighborSum G x i) := prod_one_sub_thresholdToPublic_le G hp0 hp1 hx.1 i
        _ ≤ p ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
        _ = p := Real.rpow_one p
    have hgap_nn : 0 ≤ maxPureExpectedUtility G p (thresholdToPublic p ε x) i false -
        maxPureExpectedUtility G p (thresholdToPublic p ε x) i true := by linarith
    have hgap_le : maxPureExpectedUtility G p (thresholdToPublic p ε x) i false -
        maxPureExpectedUtility G p (thresholdToPublic p ε x) i true ≤ p := by linarith
    cases a
    · have hmul : thresholdToPublic p ε x i *
          (maxPureExpectedUtility G p (thresholdToPublic p ε x) i false -
            maxPureExpectedUtility G p (thresholdToPublic p ε x) i true) ≤
          (-2 * Real.log p * ε) * p :=
        mul_le_mul hsi_le hgap_le hgap_nn (by nlinarith)
      nlinarith
    · nlinarith
  · by_cases hlt : inNeighborSum G x i < 1 / 2 - ε
    · -- Sum < 1/2 - ε ⇒ 1 - ε ≤ x_i ⇒ 1/2 + ε < x_i ⇒ s_i = 1, and U(1) ≥ U(0)
      have hxi_ge : 1 - ε ≤ x i := (hx.2 i).2 hlt
      have hsi_eq : thresholdToPublic p ε x i = 1 := by
        unfold thresholdToPublic
        have hnot : ¬ x i ≤ 1 / 2 + ε := by linarith
        simp only [hnot, ↓reduceIte]
      have hall : ∀ j ∈ inNeighbors G i, x j ≤ 1 / 2 + ε := fun j hj ↦ by
        have := Finset.single_le_sum (fun u _ ↦ (hx.1 u).1) hj
        change x j ≤ inNeighborSum G x i at this
        linarith
      have hprod_ge : p ≤ ∏ j ∈ inNeighbors G i, (1 - thresholdToPublic p ε x j) := by
        rw [prod_one_sub_thresholdToPublic_eq G hp0 i hall]
        calc p = p ^ (1 : ℝ) := (Real.rpow_one p).symm
          _ ≤ p ^ (2 * inNeighborSum G x i) :=
              Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
      rw [hsi_eq]
      cases a <;> linarith
    · -- Band: 1/2 - ε ≤ ∑ x_j ≤ 1/2 + ε ⇒ |U(1) - U(0)| ≤ -4 p log(p) ε
      have hall : ∀ j ∈ inNeighbors G i, x j ≤ 1 / 2 + ε := fun j hj ↦ by
        have := Finset.single_le_sum (fun u _ ↦ (hx.1 u).1) hj
        change x j ≤ inNeighborSum G x i at this
        linarith
      rw [prod_one_sub_thresholdToPublic_eq G hp0 i hall] at hdiff
      have hbd := abs_le.mp (rpow_band_bound hp0 hp1 hε0 hlam (not_lt.mp hlt) (not_lt.mp hgt))
      cases a <;> nlinarith

/-- Every finite directed indivisible max public goods game with `0 < p < 1` admits an exact mixed
Nash equilibrium (corollary of Brouwer existence for threshold games and Lemma 4.4(2)). -/
theorem exists_isMaxMixedNash (G : Digraph V) [DecidableRel G.Adj] {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) : ∃ s : V → ℝ, IsMaxMixedNash G p s := by
  obtain ⟨x, hx⟩ := exists_isThresholdEq G (1 / 2)
  refine ⟨thresholdToPublic p 0 x, ?_⟩
  have hws := thresholdToPublic_isApproxMaxWSNE G hp0 hp1 le_rfl (by norm_num) (by norm_num)
    (hx.isWellSupportedApproxThresholdEq le_rfl)
  rw [isMaxMixedNash_iff]
  simpa using hws

/-- Product perturbation bound on `[0, 1]`:
`|∏_{j ∈ S} a_j - ∏_{j ∈ S} b_j| ≤ ∑_{j ∈ S} |a_j - b_j|`. -/
theorem abs_prod_sub_prod_le_sum {ι : Type*} (S : Finset ι) {a b : ι → ℝ}
    (ha : ∀ j ∈ S, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j ∈ S, 0 ≤ b j ∧ b j ≤ 1) :
    |(∏ j ∈ S, a j) - (∏ j ∈ S, b j)| ≤ ∑ j ∈ S, |a j - b j| := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx]
    have ha_x := ha x (Finset.mem_insert_self x s)
    have hb_x := hb x (Finset.mem_insert_self x s)
    have ha_s : ∀ j ∈ s, 0 ≤ a j ∧ a j ≤ 1 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hb_s : ∀ j ∈ s, 0 ≤ b j ∧ b j ≤ 1 := fun j hj ↦ hb j (Finset.mem_insert_of_mem hj)
    have hih := ih ha_s hb_s
    have hprod_b : 0 ≤ ∏ j ∈ s, b j ∧ ∏ j ∈ s, b j ≤ 1 :=
      ⟨Finset.prod_nonneg fun j hj ↦ (hb_s j hj).1,
       Finset.prod_le_one₀ (fun j hj ↦ (hb_s j hj).1) (fun j hj ↦ (hb_s j hj).2)⟩
    have hsplit : a x * (∏ j ∈ s, a j) - b x * (∏ j ∈ s, b j) =
        a x * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) + (a x - b x) * (∏ j ∈ s, b j) := by ring
    rw [hsplit]
    calc |a x * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j)) + (a x - b x) * (∏ j ∈ s, b j)|
        ≤ |a x * ((∏ j ∈ s, a j) - (∏ j ∈ s, b j))| + |(a x - b x) * (∏ j ∈ s, b j)| :=
          abs_add_le _ _
      _ = a x * |(∏ j ∈ s, a j) - (∏ j ∈ s, b j)| + |a x - b x| * (∏ j ∈ s, b j) := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha_x.1, abs_of_nonneg hprod_b.1]
      _ ≤ 1 * (∑ j ∈ s, |a j - b j|) + |a x - b x| * 1 := by
          have h1 : a x * |(∏ j ∈ s, a j) - (∏ j ∈ s, b j)| ≤ 1 * (∑ j ∈ s, |a j - b j|) :=
            mul_le_mul ha_x.2 hih (abs_nonneg _) zero_le_one
          have h2 : |a x - b x| * (∏ j ∈ s, b j) ≤ |a x - b x| * 1 :=
            mul_le_mul_of_nonneg_left hprod_b.2 (abs_nonneg _)
          linarith
      _ = |a x - b x| + ∑ j ∈ s, |a j - b j| := by ring

/-- Every finite directed indivisible max public goods game with `0 < p < 1` admits a rational
`ε`-WSNE for every `ε > 0` (by support-preserving rational rounding of an exact mixed NE). -/
theorem exists_rat_isApproxMaxWSNE (G : Digraph V) [DecidableRel G.Adj] {p ε : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hε0 : 0 < ε) :
    ∃ q : V → ℚ, IsApproxMaxWSNE G p ε (fun i ↦ (q i : ℝ)) := by
  obtain ⟨s, hs⟩ := exists_isMaxMixedNash G hp0 hp1
  let δ : ℝ := ε / ((Fintype.card V : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε0 (by positivity)
  have hpick : ∀ i : V, ∃ qi : ℚ,
      0 ≤ (qi : ℝ) ∧ (qi : ℝ) ≤ 1 ∧ |(qi : ℝ) - s i| ≤ δ ∧
      (0 < (qi : ℝ) → 0 < s i) ∧ ((qi : ℝ) < 1 → s i < 1) := by
    intro i
    rcases hs.1 i with ⟨hs0, hs1⟩
    by_cases h0 : s i = 0
    · refine ⟨0, by norm_num, by norm_num, ?_, by simp, fun _ ↦ by linarith⟩
      rw [h0]; simp [hδ.le]
    · by_cases h1 : s i = 1
      · refine ⟨1, by norm_num, by norm_num, ?_, fun _ ↦ by linarith, by simp⟩
        rw [h1]; simp [hδ.le]
      · have hlt0 : 0 < s i := lt_of_le_of_ne hs0 (Ne.symm h0)
        have hlt1 : s i < 1 := lt_of_le_of_ne hs1 h1
        let lo : ℝ := max 0 (s i - δ)
        let hi : ℝ := min 1 (s i + δ)
        have hlohi : lo < hi := by
          dsimp only [lo, hi]
          exact max_lt (lt_min zero_lt_one (by linarith)) (lt_min (by linarith) (by linarith))
        obtain ⟨qi, hlo, hhi⟩ := exists_rat_btwn hlohi
        refine ⟨qi, le_trans (le_max_left _ _) hlo.le, le_trans hhi.le (min_le_left _ _), ?_,
          fun _ ↦ hlt0, fun _ ↦ hlt1⟩
        exact abs_le.mpr ⟨by linarith [le_max_right (0 : ℝ) (s i - δ)],
          by linarith [min_le_right (1 : ℝ) (s i + δ)]⟩
  choose q hq0 hq1 hqdist hqpos hqlt using hpick
  refine ⟨q, fun i ↦ ⟨hq0 i, hq1 i⟩, fun i ↦ ?_⟩
  have hprod_diff : |(∏ j ∈ inNeighbors G i, (1 - (q j : ℝ))) -
      (∏ j ∈ inNeighbors G i, (1 - s j))| ≤ ε := by
    have h1 := abs_prod_sub_prod_le_sum (inNeighbors G i)
      (a := fun j ↦ 1 - (q j : ℝ)) (b := fun j ↦ 1 - s j)
      (fun j _ ↦ ⟨by linarith [hq1 j], by linarith [hq0 j]⟩)
      (fun j _ ↦ ⟨by linarith [(hs.1 j).2], by linarith [(hs.1 j).1]⟩)
    have h2 : ∑ j ∈ inNeighbors G i, |(1 - (q j : ℝ)) - (1 - s j)| ≤
        ((inNeighbors G i).card : ℝ) * δ := by
      calc ∑ j ∈ inNeighbors G i, |(1 - (q j : ℝ)) - (1 - s j)|
          = ∑ j ∈ inNeighbors G i, |(q j : ℝ) - s j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [show (1 - (q j : ℝ)) - (1 - s j) = -((q j : ℝ) - s j) by ring, abs_neg]
        _ ≤ ∑ _j ∈ inNeighbors G i, δ := Finset.sum_le_sum fun j _ ↦ hqdist j
        _ = ((inNeighbors G i).card : ℝ) * δ := by simp
    have hcard : ((inNeighbors G i).card : ℝ) ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast Finset.card_le_univ (inNeighbors G i)
    have hmul : ((inNeighbors G i).card : ℝ) * δ ≤ ε := by
      dsimp only [δ]
      have hden : 0 < (Fintype.card V : ℝ) + 1 := by positivity
      rw [mul_div_assoc', div_le_iff₀ hden]
      nlinarith
    linarith
  have hbd := abs_le.mp hprod_diff
  have hdiff_q := maxPureExpectedUtility_true_sub_false G p (fun j ↦ (q j : ℝ)) i
  have hdiff_s := maxPureExpectedUtility_true_sub_false G p s i
  constructor
  · intro hpos
    have h1 := (hs.2 i).1 (hqpos i hpos)
    linarith
  · intro hlt
    have h2 := (hs.2 i).2 (hqlt i hlt)
    linarith

end ThresholdToPublic

/-! ### Polynomial-Time Rational Approximation & `SearchReducible` Reduction -/

/-- `M`-term rational Taylor partial sum `∑_{k=0}^{M-1} s^(k+1) / (k+1)` approximating
`-\log(1 - s)`. -/
@[expose] def negLogTaylorRat : ℕ → ℚ → ℚ
  | 0, _ => 0
  | k + 1, s => negLogTaylorRat k s + s ^ (k + 1) / (k + 1 : ℚ)

/-- Fixed-precision rational approximation to `publicToThreshold`: returns `1` for `s ≥ 2/3`
and `min (negLogTaylorRat M s) 1` otherwise. -/
@[expose] def publicToThresholdRat (M : ℕ) (s : ℚ) : ℚ :=
  if (2 / 3 : ℚ) ≤ s then 1 else min (negLogTaylorRat M s) 1

private theorem negLogTaylorRat_cast (M : ℕ) (s : ℚ) :
    (negLogTaylorRat M s : ℝ) = ∑ k ∈ Finset.range M, (s : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
  induction M with
  | zero => simp [negLogTaylorRat]
  | succ k ih =>
    rw [negLogTaylorRat, Finset.sum_range_succ, ← ih]
    push_cast
    ring

private theorem neg_log_sub_taylor_bounds {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx0 : 0 ≤ x) (hx23 : x ≤ 2 / 3) :
    0 ≤ -Real.log (1 - x) - ∑ k ∈ Finset.range M, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ∧
    -Real.log (1 - x) - ∑ k ∈ Finset.range M, x ^ (k + 1) / ((k + 1 : ℕ) : ℝ) ≤
      (2 / 3 : ℝ) ^ M := by
  let f : ℝ → ℝ := fun t ↦
    -Real.log (1 - t) - ∑ k ∈ Finset.range M, t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
  have hf_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (t ^ M / (1 - t)) t := by
    intro t ht
    have h1t : 1 - t ≠ 0 := by linarith [ht.2]
    have hlog : HasDerivAt (fun u ↦ -Real.log (1 - u)) (1 / (1 - t)) t := by
      have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hl := (hsub.log h1t).neg
      convert hl using 1
      field_simp [h1t]
    have hsum : HasDerivAt (fun u ↦ ∑ k ∈ Finset.range M, u ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
        (∑ k ∈ Finset.range M, t ^ k) t := by
      have hterm : ∀ k ∈ Finset.range M,
          HasDerivAt (fun u : ℝ ↦ u ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) (t ^ k) t := by
        intro k _
        have hp := (hasDerivAt_pow (k + 1) t).div_const ((k + 1 : ℕ) : ℝ)
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        convert hp using 1
        simp only [Nat.add_sub_cancel]
        field_simp [hne]
      simpa using HasDerivAt.fun_sum hterm
    have hgeom : 1 / (1 - t) - ∑ k ∈ Finset.range M, t ^ k = t ^ M / (1 - t) := by
      have hgs := geom_sum_mul t M
      have hmul : (∑ k ∈ Finset.range M, t ^ k) * (1 - t) = 1 - t ^ M := by linarith
      field_simp [h1t]
      linarith
    rw [← hgeom]
    exact hlog.sub hsum
  have hf_cont : ContinuousOn f (Set.Icc 0 (2 / 3)) := fun t ht ↦
    (hf_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt
  have hmono_f : MonotoneOn f (Set.Icc 0 (2 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3)) hf_cont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hf_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hf_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
      exact div_nonneg (pow_nonneg ht.1.le M) (by linarith [ht.2])
  have hf0 : f 0 = 0 := by simp [f]
  have hlower : 0 ≤ f x := by
    rw [← hf0]
    exact hmono_f ⟨le_rfl, by norm_num⟩ ⟨hx0, hx23⟩ hx0
  let g : ℝ → ℝ := fun t ↦ 3 * (t ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) - f t
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (2 / 3),
      HasDerivAt g (3 * t ^ M - t ^ M / (1 - t)) t := by
    intro t ht
    have hp : HasDerivAt (fun u : ℝ ↦ 3 * (u ^ (M + 1) / ((M + 1 : ℕ) : ℝ))) (3 * t ^ M) t := by
      have hne : ((M + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 := ((hasDerivAt_pow (M + 1) t).div_const ((M + 1 : ℕ) : ℝ)).const_mul 3
      convert h1 using 1
      simp only [Nat.add_sub_cancel]
      field_simp [hne]
    exact hp.sub (hf_deriv t ⟨ht.1, by linarith [ht.2]⟩)
  have hmono_g : MonotoneOn g (Set.Icc 0 (2 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (2 / 3))
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      have h1t : (1 / 3 : ℝ) ≤ 1 - t := by linarith [ht.2]
      have hdiv : t ^ M / (1 - t) ≤ t ^ M / (1 / 3) :=
        div_le_div_of_nonneg_left (pow_nonneg ht.1.le M) (by norm_num) h1t
      linarith
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgx : 0 ≤ g x := by
    rw [← hg0]
    exact hmono_g ⟨le_rfl, by norm_num⟩ ⟨hx0, hx23⟩ hx0
  have hupper : f x ≤ (2 / 3 : ℝ) ^ M := by
    have h1 : f x ≤ 3 * (x ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) := by dsimp only [g] at hgx; linarith
    have hpow : x ^ (M + 1) ≤ (2 / 3 : ℝ) ^ (M + 1) := pow_le_pow_left₀ hx0 hx23 (M + 1)
    have hM2 : (2 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ M + 1)
    have hden_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have hfrac : 3 * ((2 / 3 : ℝ) ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) ≤ (2 / 3 : ℝ) ^ M := by
      rw [pow_succ, mul_div_assoc', div_le_iff₀ hden_pos]
      have hnn : 0 ≤ (2 / 3 : ℝ) ^ M := by positivity
      nlinarith
    have hstep : 3 * (x ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) ≤
        3 * ((2 / 3 : ℝ) ^ (M + 1) / ((M + 1 : ℕ) : ℝ)) := by
      gcongr
    linarith
  exact ⟨hlower, hupper⟩

/-- Exact real approximation error of `publicToThresholdRat M` on `[0, 1]`. -/
theorem abs_publicToThresholdRat_sub_le {M : ℕ} (hM : 1 ≤ M) {s : ℚ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    |(publicToThresholdRat M s : ℝ) -
      (if (s : ℝ) = 1 then 1 else min (-Real.log (1 - (s : ℝ))) 1)| ≤ (2 / 3 : ℝ) ^ M := by
  have hsr0 : (0 : ℝ) ≤ (s : ℝ) := Rat.cast_nonneg.mpr hs0
  have hsr1 : (s : ℝ) ≤ 1 := by simpa using (Rat.cast_le (K := ℝ)).mpr hs1
  unfold publicToThresholdRat
  by_cases h23 : (2 / 3 : ℚ) ≤ s
  · simp only [h23, ↓reduceIte]
    have hsr23 : (2 / 3 : ℝ) ≤ (s : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr h23
    split_ifs with h1
    · simp only [Rat.cast_one, sub_self, abs_zero]; positivity
    · have hpos : 0 < 1 - (s : ℝ) := by linarith [lt_of_le_of_ne hsr1 h1]
      have hlog : 1 ≤ -Real.log (1 - (s : ℝ)) := by
        have hle : 1 - (s : ℝ) ≤ 1 / 3 := by linarith
        have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hinv : 1 - (s : ℝ) < Real.exp (-1) := by
          rw [Real.exp_neg]
          have : (1 / 3 : ℝ) < (Real.exp 1)⁻¹ := by
            rw [one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) hexp
          linarith
        have hl := (Real.log_lt_iff_lt_exp hpos).mpr hinv
        linarith
      rw [min_eq_right hlog]
      simp only [Rat.cast_one, sub_self, abs_zero]; positivity
  · simp only [h23, ↓reduceIte]
    have hlt23 : (s : ℝ) < 2 / 3 := by
      have : s < 2 / 3 := lt_of_not_ge h23
      simpa using (Rat.cast_lt (K := ℝ)).mpr this
    have hne1 : (s : ℝ) ≠ 1 := by linarith
    simp only [hne1, ↓reduceIte]
    push_cast
    rw [negLogTaylorRat_cast]
    obtain ⟨hl, hu⟩ := neg_log_sub_taylor_bounds hM hsr0 hlt23.le
    have hmin_lip : ∀ a b : ℝ, |min a 1 - min b 1| ≤ |a - b| := fun a b ↦ by
      rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
      · rw [min_eq_left ha, min_eq_left hb]
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (by linarith),
          abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (by linarith),
          abs_of_nonneg (by linarith)]; linarith
      · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
    have hlip := hmin_lip (∑ k ∈ Finset.range M, (s : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
      (-Real.log (1 - (s : ℝ)))
    rw [abs_sub_comm (∑ k ∈ Finset.range M, (s : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ)),
      abs_of_nonneg hl] at hlip
    linarith

/-- For any fixed degree `M`, `publicToThresholdRat M` is computable in polynomial time. -/
theorem computableInPolyTime_publicToThresholdRat (M : ℕ) :
    ComputableInPolyTime (publicToThresholdRat M) encRat encRat := by
  have htaylor : ∀ k : ℕ, ComputableInPolyTime (negLogTaylorRat k) encRat encRat := by
    intro k
    induction k with
    | zero => exact ComputableInPolyTime.const 0
    | succ k ih =>
      change ComputableInPolyTime (fun s : ℚ ↦ negLogTaylorRat k s + s ^ (k + 1) / (k + 1 : ℚ))
        encRat encRat
      have hpow : ComputableInPolyTime (fun s : ℚ ↦ s ^ (k + 1)) encRat encRat :=
        ComputableInPolyTime.rat_pow' ComputableInPolyTime.id' (ComputableInPolyTime.const (k + 1))
      have hdiv : ComputableInPolyTime (fun s : ℚ ↦ s ^ (k + 1) / (k + 1 : ℚ)) encRat encRat :=
        ComputableInPolyTime.rat_div' hpow (ComputableInPolyTime.const _)
      exact ComputableInPolyTime.rat_add' ih hdiv
  unfold publicToThresholdRat
  have hle : ComputableInPolyTime (fun s : ℚ ↦ decide ((2 / 3 : ℚ) ≤ s)) encRat encBool :=
    ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (2 / 3)) ComputableInPolyTime.id'
  have hmin : ComputableInPolyTime (fun s : ℚ ↦ min (negLogTaylorRat M s) 1) encRat encRat := by
    have h1 : ComputableInPolyTime
        (fun s : ℚ ↦ if negLogTaylorRat M s ≤ 1 then negLogTaylorRat M s else 1) encRat encRat := by
      have hc : ComputableInPolyTime (fun s : ℚ ↦ decide (negLogTaylorRat M s ≤ 1))
          encRat encBool :=
        ComputableInPolyTime.rat_le' (htaylor M) (ComputableInPolyTime.const 1)
      have hconst1 : ComputableInPolyTime (fun _ : ℚ ↦ (1 : ℚ)) encRat encRat :=
        ComputableInPolyTime.const 1
      fun_prop
    exact h1.of_enc_eq fun s ↦ congrArg encRat (by simp [min_def])
  have hconst1 : ComputableInPolyTime (fun _ : ℚ ↦ (1 : ℚ)) encRat encRat :=
    ComputableInPolyTime.const 1
  have hite : ComputableInPolyTime
      (fun s : ℚ ↦ if decide ((2 / 3 : ℚ) ≤ s) then (1 : ℚ) else min (negLogTaylorRat M s) 1)
      encRat encRat := by
    fun_prop
  exact hite.of_enc_eq fun s ↦ congrArg encRat (by simp)

/-- Real strategy profile on `{v // v ∈ G.vertices}` decoded from a rational list aligned with
`G.distinctVertices`. -/
@[expose] def profileOfRatList (G : Graph) (xs : List ℚ) : {v // v ∈ G.vertices} → ℝ :=
  fun v ↦ (xs.getD (G.distinctVertices.idxOf v.1) 0 : ℝ)

theorem profileOfRatList_eq_getD (G : Graph) (xs : List ℚ) (v : {v // v ∈ G.vertices}) :
    profileOfRatList G xs v = (xs.getD (G.distinctVertices.idxOf v.1) 0 : ℝ) := rfl

theorem profileOfRatList_map_distinctVertices (G : Graph) (q : {v // v ∈ G.vertices} → ℚ) :
    profileOfRatList G
        (G.distinctVertices.map fun v ↦ if hv : v ∈ G.vertices then q ⟨v, hv⟩ else 0) =
      fun v ↦ (q v : ℝ) := by
  funext ⟨v, hv⟩
  unfold profileOfRatList
  have hmem : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
  have hlt : G.distinctVertices.idxOf v < G.distinctVertices.length :=
    List.idxOf_lt_length_of_mem hmem
  have hget : (G.distinctVertices.map fun u ↦ if hu : u ∈ G.vertices then q ⟨u, hu⟩ else 0).getD
      (G.distinctVertices.idxOf v) 0 = q ⟨v, hv⟩ := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
    have hidx : G.distinctVertices[G.distinctVertices.idxOf v] = v := List.getElem_idxOf hlt
    simp [hidx, hv]
  rw [hget]

/-- Encoded rational search problem for `ε`-approximate threshold equilibria (`t`) on `Graph`. -/
@[expose] def thresholdEqSearch (t ε : ℝ) (G : Graph) (w : List Bool) : Prop :=
  ∃ xs : List ℚ, w = encList encRat xs ∧ xs.length = G.distinctVertices.length ∧
    @IsApproxThresholdEq _ _ _ G.toDigraph (graphDigraphDec G) t ε (profileOfRatList G xs)

/-- Encoded rational search problem for `ε`-WSNE of the indivisible max public goods game on
`Graph`. -/
@[expose] def maxPublicGoodsWSNESearch (p ε : ℝ) (G : Graph) (w : List Bool) : Prop :=
  ∃ ss : List ℚ, w = encList encRat ss ∧ ss.length = G.distinctVertices.length ∧
    @IsApproxMaxWSNE _ _ _ G.toDigraph (graphDigraphDec G) p ε (profileOfRatList G ss)

theorem maxPublicGoodsWSNESearch_iff (p ε : ℝ) (G : Graph) (w : List Bool) :
    maxPublicGoodsWSNESearch p ε G w ↔
      ∃ ss : List ℚ, w = encList encRat ss ∧ ss.length = G.distinctVertices.length ∧
        @IsApproxMaxWSNE _ _ _ G.toDigraph (graphDigraphDec G) p ε (profileOfRatList G ss) :=
  Iff.rfl

/-- `maxPublicGoodsWSNESearch p ε` is a total search problem for every `0 < p < 1` and `ε > 0`. -/
theorem maxPublicGoodsWSNESearch_isTotalSearch {p ε : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) : IsTotalSearch (maxPublicGoodsWSNESearch p ε) := by
  intro G
  obtain ⟨q, hq⟩ := exists_rat_isApproxMaxWSNE G.toDigraph hp0 hp1 hε0
  let ss : List ℚ := G.distinctVertices.map fun v ↦
    if hv : v ∈ G.vertices then q ⟨v, hv⟩ else 0
  refine ⟨encList encRat ss, ss, rfl, by simp [ss], ?_⟩
  have hprof : profileOfRatList G ss = fun v ↦ (q v : ℝ) := by
    funext ⟨v, hv⟩
    unfold profileOfRatList
    have hmem : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
    have hlt : G.distinctVertices.idxOf v < G.distinctVertices.length :=
      List.idxOf_lt_length_of_mem hmem
    have hget : ss.getD (G.distinctVertices.idxOf v) 0 = q ⟨v, hv⟩ := by
      simp only [ss, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      have hidx : G.distinctVertices[G.distinctVertices.idxOf v] = v :=
        List.getElem_idxOf hlt
      simp [hidx, hv]
    rw [hget]
  rwa [hprof]

/-- Polynomial-time decoder from raw bitstrings to `List ℚ` inverting `encList encRat`. -/
def decodeRatList (w : List Bool) : List ℚ :=
  ((Decoder.list (Decoder.pair Decoder.intBin Decoder.nat)).decode w).map fun pq ↦
    Rat.divInt pq.1 (pq.2 : ℤ)

theorem decodeRatList_encList (qs : List ℚ) : decodeRatList (encList encRat qs) = qs := by
  unfold decodeRatList
  have hmap : encList encRat qs = encList encRatData (qs.map fun q ↦ (q.num, q.den)) := by
    induction qs with
    | nil => rfl
    | cons q qs ih => simp only [encList_cons, List.map_cons, ih, encRat_apply]
  rw [hmap, Decoder.decode_enc]
  simp only [List.map_map, Function.comp_def]
  conv_rhs => rw [← List.map_id qs]
  refine List.map_congr_left fun q _ ↦ ?_
  simp only [id_eq, Rat.divInt_eq_div, Int.cast_natCast, Rat.num_div_den]

theorem computableInPolyTime_decodeRatList :
    ComputableInPolyTime decodeRatList encBits (encList encRat) := by
  unfold decodeRatList
  have hdec : ComputableInPolyTime
      (Decoder.list (Decoder.pair Decoder.intBin Decoder.nat)).decode
      encBits (encList encRatData) :=
    (Decoder.list (Decoder.pair Decoder.intBin Decoder.nat)).computableInPolyTime
  have hstep : ComputableInPolyTime (fun pq : ℤ × ℕ ↦ Rat.divInt pq.1 (pq.2 : ℤ))
      encRatData encRat :=
    ComputableInPolyTime.rat_divInt' (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.intBin_natCast.comp (ComputableInPolyTime.snd _ _))
  exact (ComputableInPolyTime.map hstep).comp hdec

/-- Every bounded-in-degree graph family admits a polynomial-time `SearchReducible` reduction from
approximate threshold equilibria to approximate WSNE of the indivisible max public goods game
(**Lemma 4.4(1)** in `Cslib.Complexity.SearchReducible` form). -/
theorem thresholdEqSearch_searchReducible_maxPublicGoodsWSNESearch
    {t p ε δ : ℝ} {D M : ℕ}
    (ht0 : 0 < t) (ht1 : t < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hε0 : 0 < ε) (hδ0 : 0 ≤ δ) (hpclose : |p - Real.exp (-t)| ≤ δ)
    (hε1 : ε + δ < 1 / 10) (hε2 : ε + δ < t / 8) (hε3 : ε + δ < (1 - t) / 8)
    (hM : 1 ≤ M) :
    SearchReducible encGraph encGraph
      (fun G w ↦ (∀ v : {u // u ∈ G.vertices}, (inNeighbors G.toDigraph v).card ≤ D) →
        thresholdEqSearch t (8 * (ε + δ) + (D + 1 : ℝ) * (2 / 3 : ℝ) ^ M) G w)
      (maxPublicGoodsWSNESearch p ε) := by
  let g : Graph × List Bool → List Bool := fun x ↦
    encList encRat ((decodeRatList x.2).map (publicToThresholdRat M))
  have hg : ComputableInPolyTime g (encPair encGraph encBits) encBits := by
    have hmap : ComputableInPolyTime
        (fun x : Graph × List Bool ↦ (decodeRatList x.2).map (publicToThresholdRat M))
        (encPair encGraph encBits) (encList encRat) :=
      (ComputableInPolyTime.map (computableInPolyTime_publicToThresholdRat M)).comp
        (computableInPolyTime_decodeRatList.comp (ComputableInPolyTime.snd _ _))
    exact hmap.of_enc_eq fun x ↦ by simp [g, encBits_apply]
  refine SearchReducible.of_isTotalSearch
    (maxPublicGoodsWSNESearch_isTotalSearch hp0 hp1 hε0)
    ComputableInPolyTime.id' hg ?_
  intro G w hw hdeg
  rcases hw with ⟨ss, rfl, hlen, hws⟩
  let xs : List ℚ := ss.map (publicToThresholdRat M)
  refine ⟨xs, ?_, by simp [xs, hlen], ?_⟩
  · simp [g, xs, decodeRatList_encList]
  · have hws_exp : IsApproxMaxWSNE G.toDigraph (Real.exp (-t)) (ε + δ) (profileOfRatList G ss) :=
      isApproxMaxWSNE_of_cost_close G.toDigraph hws hpclose
    have hth := publicToThreshold_isWellSupportedApproxThresholdEq G.toDigraph
      ht0 ht1 (by linarith) hε1 hε2 hε3 hws_exp
    have hcoord : ∀ v : {u // u ∈ G.vertices},
        |profileOfRatList G xs v - publicToThreshold (profileOfRatList G ss) v| ≤
          (2 / 3 : ℝ) ^ M := by
      intro ⟨v, hv⟩
      have hmem : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
      have hlt : G.distinctVertices.idxOf v < ss.length := by
        rw [hlen]; exact List.idxOf_lt_length_of_mem hmem
      have hget : xs.getD (G.distinctVertices.idxOf v) 0 =
          publicToThresholdRat M (ss.getD (G.distinctVertices.idxOf v) 0) := by
        simp [xs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have hss_bd := hws.1 ⟨v, hv⟩
      have hq0 : 0 ≤ ss.getD (G.distinctVertices.idxOf v) 0 := by
        have h := hss_bd.1
        unfold profileOfRatList at h
        exact Rat.cast_nonneg.mp h
      have hq1 : ss.getD (G.distinctVertices.idxOf v) 0 ≤ 1 := by
        have h := hss_bd.2
        unfold profileOfRatList at h
        rw [← Rat.cast_one (α := ℝ)] at h
        exact (Rat.cast_le (K := ℝ)).mp h
      have herr := abs_publicToThresholdRat_sub_le hM hq0 hq1
      unfold profileOfRatList publicToThreshold
      rw [hget]
      exact herr
    have hbox : ∀ v : {u // u ∈ G.vertices},
        0 ≤ profileOfRatList G xs v ∧ profileOfRatList G xs v ≤ 1 := by
      intro ⟨v, hv⟩
      have hmem : v ∈ G.distinctVertices := Graph.mem_distinctVertices.mpr hv
      have hlt : G.distinctVertices.idxOf v < ss.length := by
        rw [hlen]; exact List.idxOf_lt_length_of_mem hmem
      have hget : xs.getD (G.distinctVertices.idxOf v) 0 =
          publicToThresholdRat M (ss.getD (G.distinctVertices.idxOf v) 0) := by
        simp [xs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      have hss_bd := hws.1 ⟨v, hv⟩
      have hq0 : 0 ≤ ss.getD (G.distinctVertices.idxOf v) 0 := Rat.cast_nonneg.mp hss_bd.1
      unfold profileOfRatList
      rw [hget]
      unfold publicToThresholdRat
      split_ifs
      · norm_num
      · have htnn : 0 ≤ negLogTaylorRat M (ss.getD (G.distinctVertices.idxOf v) 0) := by
          have : ∀ k : ℕ, 0 ≤ negLogTaylorRat k (ss.getD (G.distinctVertices.idxOf v) 0) := by
            intro k; induction k with
            | zero => simp [negLogTaylorRat]
            | succ k ih =>
              unfold negLogTaylorRat
              exact add_nonneg ih (div_nonneg (pow_nonneg hq0 _) (by positivity))
          exact this M
        have hmin1 : min (negLogTaylorRat M (ss.getD (G.distinctVertices.idxOf v) 0)) 1 ≤ 1 :=
          min_le_right _ 1
        refine ⟨Rat.cast_nonneg.mpr (le_min htnn (by norm_num : (0 : ℚ) ≤ 1)), ?_⟩
        rw [← Rat.cast_one (α := ℝ)]
        exact (Rat.cast_le (K := ℝ)).mpr hmin1
    have hsum_diff : ∀ v : {u // u ∈ G.vertices},
        |inNeighborSum G.toDigraph (profileOfRatList G xs) v -
          inNeighborSum G.toDigraph (publicToThreshold (profileOfRatList G ss)) v| ≤
          (D : ℝ) * (2 / 3 : ℝ) ^ M := by
      intro v
      rw [inNeighborSum_sub]
      calc |∑ j ∈ inNeighbors G.toDigraph v,
              (profileOfRatList G xs j - publicToThreshold (profileOfRatList G ss) j)|
          ≤ ∑ j ∈ inNeighbors G.toDigraph v,
              |profileOfRatList G xs j - publicToThreshold (profileOfRatList G ss) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ inNeighbors G.toDigraph v, (2 / 3 : ℝ) ^ M :=
            Finset.sum_le_sum fun j _ ↦ hcoord j
        _ = ((inNeighbors G.toDigraph v).card : ℝ) * (2 / 3 : ℝ) ^ M := by simp
        _ ≤ (D : ℝ) * (2 / 3 : ℝ) ^ M := by
            have hD : ((inNeighbors G.toDigraph v).card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hdeg v
            exact mul_le_mul_of_nonneg_right hD (by positivity)
    refine ⟨hbox, fun v ↦ ?_⟩
    have hsd := abs_le.mp (hsum_diff v)
    have hcd := abs_le.mp (hcoord v)
    have hpow_nn : 0 ≤ (2 / 3 : ℝ) ^ M := by positivity
    constructor
    · intro hgt
      have hgt' : t + 8 * (ε + δ) <
          inNeighborSum G.toDigraph (publicToThreshold (profileOfRatList G ss)) v := by
        linarith
      have hx0 := (hth.2 v).1 hgt'
      linarith
    · intro hlt
      have hlt' : inNeighborSum G.toDigraph (publicToThreshold (profileOfRatList G ss)) v <
          t - 8 * (ε + δ) := by
        linarith
      have hx1 := (hth.2 v).2 hlt'
      linarith

end Papers.arxiv_2106_00718
