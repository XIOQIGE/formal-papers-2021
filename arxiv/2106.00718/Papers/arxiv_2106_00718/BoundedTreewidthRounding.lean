/-
Copyright (c) 2026 FormalPapers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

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

public import Papers.arxiv_2106_00718.ThresholdEquivalence

import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Discretized Equilibrium Existence via Rounding (`arXiv:2106.00718`, Lemma 6.3)

This module proves existence of discretized approximate equilibria on the uniform grid
`{0, 1/K, ..., 1}^V` for both threshold games (**Lemma 6.3**)
and divisible summation public goods games (used in **Theorem 6.5**):

* **Deterministic total-variation rounding**: rounding an exact equilibrium to the nearest
  multiple of `1 / K` (fixing `0` and `1`) achieves error `≤ ε` whenever `maxInDeg / (2 * K) ≤ ε`
  (for threshold games) or `(maxInDeg + 2) / (2 * K) ≤ ε` (for divisible summation games).
* **Probabilistic randomized rounding (`CslibFrontier.Probability.Chernoff`)**: independently
  rounding each coordinate `x_i ∈ [t_i / K, (t_i + 1) / K]` to `{t_i / K, (t_i + 1) / K}` with
  mean `x_i` preserves exact `0` and `1` and satisfies the multiplicative Chernoff concentration
  bounds whenever `1 / K ≤ ε ^ 2 / (32 * Real.log |V|)` (threshold games) or
  `1 / K ≤ ε ^ 2 / (128 * Real.log |V|)` (divisible summation games), fixing the `ε` vs `ε ^ 2`
  exponent slip in `main.tex:977` eq. (8).

## Main definitions

* `Papers.arxiv_2106_00718.gridVal`: maps a discrete strategy `Fin (K + 1)` to `(k : ℝ) / K`.
* `Papers.arxiv_2106_00718.maxInDegree`: maximum in-degree `max_{v ∈ V} |inNeighbors G v|`.

## Main results

* `Papers.arxiv_2106_00718.exists_discretized_thresholdEq_of_deg`: deterministic total-variation
  discretization for threshold games (well-supported).
* `Papers.arxiv_2106_00718.exists_discretized_thresholdEq_chernoff`: **Lemma 6.3** via
  multiplicative Chernoff bounds (well-supported).
* `Papers.arxiv_2106_00718.exists_discretized_divisibleSumPureNE_of_deg` and
  `exists_discretized_divisibleSumPureNE_chernoff`: discretization for divisible summation games.

## References

* Christos Papadimitriou and Binghui Peng, *Public Goods Games in Directed Networks*,
  arXiv:2106.00718 (EC '21), Section 6, Lemma 6.3.
-/

public section

namespace Papers.arxiv_2106_00718

open Cslib.Probability.PMF

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Real grid value `(k : ℝ) / (K : ℝ)` of a discrete strategy `k : Fin (K + 1)`. -/
@[expose] noncomputable def gridVal (K : ℕ) (k : Fin (K + 1)) : ℝ :=
  (k.val : ℝ) / (K : ℝ)

theorem gridVal_eq_div (K : ℕ) (k : Fin (K + 1)) :
    gridVal K k = (k.val : ℝ) / (K : ℝ) := rfl

theorem gridVal_eq_zero_iff {K : ℕ} (hK : 1 ≤ K) (k : Fin (K + 1)) :
    gridVal K k = 0 ↔ k.val = 0 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [gridVal, div_eq_zero_iff]
  simp [hKpos.ne']

theorem gridVal_eq_one_iff {K : ℕ} (hK : 1 ≤ K) (k : Fin (K + 1)) :
    gridVal K k = 1 ↔ k.val = K := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  rw [gridVal, div_eq_one_iff_eq hKpos.ne']
  exact_mod_cast Iff.rfl

theorem gridVal_mem_Icc {K : ℕ} (hK : 1 ≤ K) (k : Fin (K + 1)) :
    0 ≤ gridVal K k ∧ gridVal K k ≤ 1 := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hKpos.le
  · rw [gridVal, div_le_one hKpos]
    exact_mod_cast Nat.le_of_lt_succ k.isLt

/-- Maximum strict in-degree of a finite digraph `G`. -/
@[expose] def maxInDegree (G : Digraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun v ↦ (inNeighbors G v).card

theorem card_inNeighbors_le_maxInDegree (G : Digraph V) [DecidableRel G.Adj] (v : V) :
    (inNeighbors G v).card ≤ maxInDegree G :=
  Finset.le_sup (f := fun u ↦ (inNeighbors G u).card) (Finset.mem_univ v)

/-! ### Deterministic Total-Variation Rounding -/

/-- Nearest-grid rounding of `x ∈ [0, 1]` onto `Fin (K + 1)` that fixes `0 ↦ 0` and `1 ↦ K` and
satisfies `|(k : ℝ) / K - x| ≤ 1 / (2 * K)`. -/
private noncomputable def nearestGrid (K : ℕ) (hK : 1 ≤ K) (x : ℝ) : Fin (K + 1) :=
  if x ≤ 0 then ⟨0, by omega⟩
  else if 1 ≤ x then ⟨K, by omega⟩
  else ⟨min (Nat.floor ((K : ℝ) * x + 1 / 2)) K, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem nearestGrid_zero {K : ℕ} (hK : 1 ≤ K) :
    (nearestGrid K hK 0).val = 0 := by
  simp [nearestGrid]

private theorem nearestGrid_one {K : ℕ} (hK : 1 ≤ K) :
    (nearestGrid K hK 1).val = K := by
  simp [nearestGrid]
  norm_num

private theorem abs_gridVal_nearestGrid_sub_le {K : ℕ} (hK : 1 ≤ K) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |gridVal K (nearestGrid K hK x) - x| ≤ 1 / (2 * (K : ℝ)) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  unfold gridVal nearestGrid
  split_ifs with h0 h1
  · have hx : x = 0 := le_antisymm h0 hx0
    subst hx; simp
  · have hx : x = 1 := le_antisymm hx1 h1
    subst hx; simp [div_self hKpos.ne']
  · push Not at h0 h1
    set m : ℕ := Nat.floor ((K : ℝ) * x + 1 / 2)
    have hnn : 0 ≤ (K : ℝ) * x + 1 / 2 := by positivity
    have hfl_le : (m : ℝ) ≤ (K : ℝ) * x + 1 / 2 := Nat.floor_le hnn
    have hlt_fl : (K : ℝ) * x + 1 / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have habs : |(min m K : ℕ) - (K : ℝ) * x| ≤ 1 / 2 := by
      rcases le_total m K with hmK | hKm
      · rw [Nat.min_eq_left hmK]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [Nat.min_eq_right hKm]
        have hKmR : (K : ℝ) ≤ (m : ℝ) := by exact_mod_cast hKm
        have hKx : (K : ℝ) * x ≤ (K : ℝ) := by nlinarith
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hdiv : |((min m K : ℕ) : ℝ) / (K : ℝ) - x| =
        |((min m K : ℕ) : ℝ) - (K : ℝ) * x| / (K : ℝ) := by
      rw [show ((min m K : ℕ) : ℝ) / (K : ℝ) - x =
        (((min m K : ℕ) : ℝ) - (K : ℝ) * x) / (K : ℝ) by field_simp [hKpos.ne'],
        abs_div, abs_of_pos hKpos]
    rw [hdiv]
    calc |((min m K : ℕ) : ℝ) - (K : ℝ) * x| / (K : ℝ)
        ≤ (1 / 2) / (K : ℝ) := div_le_div_of_nonneg_right habs hKpos.le
      _ = 1 / (2 * (K : ℝ)) := by ring

/-- Deterministic total-variation rounding for threshold games: when `maxInDegree G / (2 * K) ≤ ε`,
there exists a well-supported `ε`-approximate threshold equilibrium on `{0, 1/K, ..., 1}`. -/
theorem exists_discretized_thresholdEq_of_deg (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hdeg : (maxInDegree G : ℝ) / (2 * (K : ℝ)) ≤ ε) :
    ∃ k : V → Fin (K + 1),
      IsWellSupportedApproxThresholdEq G (1 / 2) ε (fun v ↦ gridVal K (k v)) := by
  obtain ⟨x, hx⟩ := exists_isThresholdEq G (1 / 2)
  refine ⟨fun v ↦ nearestGrid K hK (x v), fun v ↦ gridVal_mem_Icc hK _, fun i ↦ ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hdiff : |inNeighborSum G (fun v ↦ gridVal K (nearestGrid K hK (x v))) i -
      inNeighborSum G x i| ≤ ε := by
    rw [inNeighborSum_sub]
    calc |∑ j ∈ inNeighbors G i, (gridVal K (nearestGrid K hK (x j)) - x j)|
        ≤ ∑ j ∈ inNeighbors G i, |gridVal K (nearestGrid K hK (x j)) - x j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ inNeighbors G i, (1 / (2 * (K : ℝ))) :=
          Finset.sum_le_sum fun j _ ↦
            abs_gridVal_nearestGrid_sub_le hK (hx.1 j).1 (hx.1 j).2
      _ = ((inNeighbors G i).card : ℝ) / (2 * (K : ℝ)) := by
          simp [div_eq_mul_inv]
      _ ≤ (maxInDegree G : ℝ) / (2 * (K : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast card_inNeighbors_le_maxInDegree G i
      _ ≤ ε := hdeg
  have hdiff_lo := (abs_le.mp hdiff).1
  have hdiff_hi := (abs_le.mp hdiff).2
  constructor
  · intro hgt
    have hxi0 : x i = 0 := (hx.2 i).1 (by linarith)
    simp only [hxi0, gridVal, nearestGrid_zero, Nat.cast_zero, zero_div]
  · intro hlt
    have hxi1 : x i = 1 := (hx.2 i).2 (by linarith)
    simp only [hxi1, gridVal, nearestGrid_one, div_self hKpos.ne']

/-- Deterministic total-variation rounding for divisible summation public goods games: when
`((maxInDegree G : ℝ) + 1) / (2 * K) ≤ ε`, there exists an `ε`-approximate pure Nash equilibrium
supported on `{0, 1/K, ..., 1}`. -/
theorem exists_discretized_divisibleSumPureNE_of_deg (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hdeg : ((maxInDegree G : ℝ) + 1) / (2 * (K : ℝ)) ≤ ε) :
    ∃ k : V → Fin (K + 1),
      IsApproxDivisibleSumPureNE G ε (fun v ↦ gridVal K (k v)) := by
  obtain ⟨s, hs⟩ := exists_isDivisibleSumPureNash G
  have hs_le1 : ∀ v, s v ≤ 1 := hs.le_one
  refine ⟨fun v ↦ nearestGrid K hK (s v), fun v ↦ (gridVal_mem_Icc hK _).1, fun i ↦ ?_⟩
  have hself := abs_gridVal_nearestGrid_sub_le hK (hs.1 i) (hs_le1 i)
  have hsum_diff : |inNeighborSum G (fun v ↦ gridVal K (nearestGrid K hK (s v))) i -
      inNeighborSum G s i| ≤ (maxInDegree G : ℝ) / (2 * (K : ℝ)) := by
    rw [inNeighborSum_sub]
    calc |∑ j ∈ inNeighbors G i, (gridVal K (nearestGrid K hK (s j)) - s j)|
        ≤ ∑ j ∈ inNeighbors G i, |gridVal K (nearestGrid K hK (s j)) - s j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ inNeighbors G i, (1 / (2 * (K : ℝ))) :=
          Finset.sum_le_sum fun j _ ↦
            abs_gridVal_nearestGrid_sub_le hK (hs.1 j) (hs_le1 j)
      _ = ((inNeighbors G i).card : ℝ) / (2 * (K : ℝ)) := by simp [div_eq_mul_inv]
      _ ≤ (maxInDegree G : ℝ) / (2 * (K : ℝ)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact_mod_cast card_inNeighbors_le_maxInDegree G i
  have hbr_diff : |divisibleSumBestResponse G (fun v ↦ gridVal K (nearestGrid K hK (s v))) i -
      divisibleSumBestResponse G s i| ≤ (maxInDegree G : ℝ) / (2 * (K : ℝ)) :=
    (abs_divisibleSumBestResponse_sub_le G _ _ i).trans hsum_diff
  have htri : |gridVal K (nearestGrid K hK (s i)) -
      divisibleSumBestResponse G (fun v ↦ gridVal K (nearestGrid K hK (s v))) i| ≤
      |gridVal K (nearestGrid K hK (s i)) - s i| +
        |divisibleSumBestResponse G (fun v ↦ gridVal K (nearestGrid K hK (s v))) i -
          divisibleSumBestResponse G s i| := by
    calc |gridVal K (nearestGrid K hK (s i)) -
            divisibleSumBestResponse G (fun v ↦ gridVal K (nearestGrid K hK (s v))) i|
        ≤ |gridVal K (nearestGrid K hK (s i)) - s i| +
            |s i - divisibleSumBestResponse G (fun v ↦ gridVal K (nearestGrid K hK (s v))) i| :=
          abs_sub_le _ _ _
      _ = |gridVal K (nearestGrid K hK (s i)) - s i| +
            |divisibleSumBestResponse G (fun v ↦ gridVal K (nearestGrid K hK (s v))) i -
              divisibleSumBestResponse G s i| := by
          congr 1; rw [hs.2 i, abs_sub_comm]
  have hadd : 1 / (2 * (K : ℝ)) + (maxInDegree G : ℝ) / (2 * (K : ℝ)) =
      ((maxInDegree G : ℝ) + 1) / (2 * (K : ℝ)) := by ring
  linarith

/-! ### Randomized Rounding via Multiplicative Chernoff Bounds (Lemma 6.3) -/

/-- Bernoulli distribution on `Bool` with `Pr[true] = q` for `q ∈ [0, 1]`. -/
private noncomputable def bernoulliBoolPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal q else ENNReal.ofReal (1 - q)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one])

private theorem bernoulliBoolPMF_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliBoolPMF q hq0 hq1 true).toReal = q := by
  simp [bernoulliBoolPMF, ENNReal.toReal_ofReal hq0]

private theorem bernoulliBoolPMF_false {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (bernoulliBoolPMF q hq0 hq1 false).toReal = 1 - q := by
  simp [bernoulliBoolPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

private theorem exp_neg_five_log_lt {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-(5 * Real.log (n : ℝ))) < 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show -(5 * Real.log (n : ℝ)) = (-5 : ℝ) * Real.log (n : ℝ) by ring,
    mul_comm (-5 : ℝ), ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le,
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg ((n : ℝ) - 2), sq_nonneg ((n : ℝ) ^ 2)]

private theorem two_mul_exp_neg_five_log_lt {n : ℕ} (hn : 2 ≤ n) :
    2 * Real.exp (-(5 * Real.log (n : ℝ))) < 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [show -(5 * Real.log (n : ℝ)) = (-5 : ℝ) * Real.log (n : ℝ) by ring,
    mul_comm (-5 : ℝ), ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le,
    show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_eq_one_div, mul_one_div]
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have h1 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn2 4
    norm_num at this; exact this
  nlinarith

/-- Core Chernoff randomized rounding theorem shared by Lemma 6.3 (threshold games) and Theorem 6.5
(divisible summation games): given `x : V → [0, 1]`, `|V| ≥ 2`, `0 < ε ≤ 1/2`, and `K ≥ 1` with
`1 / K ≤ ε ^ 2 / (32 * log |V|)`, there exists a discrete profile `k : V → Fin (K + 1)` such that:
1. `x v = 0 → k v = 0` and `x v = 1 → k v = K`;
2. `|gridVal K (k v) - x v| ≤ 1 / K` for every `v`;
3. for every `i`, either `|inNeighborSum G (gridVal K ∘ k) i - inNeighborSum G x i| < ε`, OR
   both `inNeighborSum G x i > 2` and `inNeighborSum G (gridVal K ∘ k) i > 1`. -/
private theorem exists_chernoff_rounded_profile (G : Digraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {K : ℕ} (hK : 1 ≤ K)
    (hK_bound : 1 / (K : ℝ) ≤ ε ^ 2 / (32 * Real.log (Fintype.card V : ℝ)))
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ 1) :
    ∃ k : V → Fin (K + 1),
      (∀ v, x v = 0 → (k v).val = 0) ∧
      (∀ v, x v = 1 → (k v).val = K) ∧
      (∀ v, |gridVal K (k v) - x v| ≤ 1 / (K : ℝ)) ∧
      ∀ i : V,
        |inNeighborSum G (fun v ↦ gridVal K (k v)) i - inNeighborSum G x i| < ε ∨
        (2 < inNeighborSum G x i ∧ 1 < inNeighborSum G (fun v ↦ gridVal K (k v)) i) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 0 < Fintype.card V)
  have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
  have hK_ge : 32 * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (K : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := hK_bound
    rw [div_le_div_iff₀ hKpos (by positivity)] at h1
    linarith
  -- Per-vertex base bucket `t v ≤ K - 1` and fractional part `q v ∈ [0, 1]`
  let t : V → ℕ := fun v ↦ if x v = 1 then K - 1 else Nat.floor ((K : ℝ) * x v)
  let q : V → ℝ := fun v ↦ (K : ℝ) * x v - (t v : ℝ)
  have ht_lt : ∀ v, t v < K := fun v ↦ by
    dsimp only [t]
    split_ifs with h1
    · omega
    · have hlt : (K : ℝ) * x v < (K : ℝ) := by
        have hxlt : x v < 1 := lt_of_le_of_ne (hx v).2 h1
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hKpos.le (hx v).1)).mpr hlt
  have hq0 : ∀ v, 0 ≤ q v := fun v ↦ by
    dsimp only [q, t]
    split_ifs with h1
    · rw [h1, mul_one, Nat.cast_sub hK, Nat.cast_one]; linarith
    · linarith [Nat.floor_le (mul_nonneg hKpos.le (hx v).1)]
  have hq1 : ∀ v, q v ≤ 1 := fun v ↦ by
    dsimp only [q, t]
    split_ifs with h1
    · rw [h1, mul_one, Nat.cast_sub hK, Nat.cast_one]; linarith
    · linarith [Nat.lt_floor_add_one ((K : ℝ) * x v)]
  have hq_zero : ∀ v, x v = 0 → t v = 0 ∧ q v = 0 := fun v h0 ↦ by
    simp [t, q, h0]
  have hq_one : ∀ v, x v = 1 → t v = K - 1 ∧ q v = 1 := fun v h1 ↦ by
    refine ⟨by simp [t, h1], ?_⟩
    dsimp only [q, t]
    simp only [h1, ↓reduceIte, mul_one, Nat.cast_sub hK, Nat.cast_one]; ring
  -- Independent product distribution `P = PMF.pi p` on `V → Bool`
  let p : V → PMF Bool := fun v ↦ bernoulliBoolPMF (q v) (hq0 v) (hq1 v)
  let P : PMF (V → Bool) := Cslib.Probability.PMF.pi p
  let kOf : (V → Bool) → V → Fin (K + 1) := fun ω v ↦
    ⟨t v + if ω v then 1 else 0, by have := ht_lt v; split_ifs <;> omega⟩
  -- For each vertex `i`, define the indicator score on `inNeighbors G i`
  let score : V → V → Bool → ℝ := fun i j b ↦
    if j ∈ inNeighbors G i then (if b then 1 else 0) else 0
  have hscore_Icc : ∀ i j b, b ∈ (p j).support → score i j b ∈ Set.Icc (0 : ℝ) 1 := by
    intro i j b _
    dsimp only [score]
    split_ifs <;> norm_num
  let μ : V → ℝ := fun i ↦ ∑ j ∈ inNeighbors G i, q j
  have hmean : ∀ i : V, ∑ j : V, ∑ b : Bool, (p j b).toReal * score i j b = μ i := fun i ↦ by
    dsimp only [μ, score, p]
    rw [← Finset.sum_subset (Finset.subset_univ (inNeighbors G i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [hj, ↓reduceIte, Fintype.sum_bool, Bool.false_eq_true, mul_one, mul_zero,
        add_zero, bernoulliBoolPMF_true]
    · intro j _ hj
      simp only [hj, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  have hsum_rel : ∀ (ω : V → Bool) (i : V),
      inNeighborSum G (fun v ↦ gridVal K (kOf ω v)) i - inNeighborSum G x i =
        ((∑ j : V, score i j (ω j)) - μ i) / (K : ℝ) := fun ω i ↦ by
    have hscore_sum : ∑ j : V, score i j (ω j) =
        ∑ j ∈ inNeighbors G i, (if ω j then (1 : ℝ) else 0) := by
      dsimp only [score]
      rw [← Finset.sum_subset (Finset.subset_univ (inNeighbors G i))]
      · refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
      · intro j _ hj; simp [hj]
    rw [hscore_sum, inNeighborSum_sub]
    unfold gridVal
    dsimp only [kOf, μ]
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [q]
    split_ifs <;> push_cast <;> field_simp [hKpos.ne'] <;> ring
  -- Bad event for vertex `i`
  let bad : V → Set (V → Bool) := fun i ↦
    {ω | ¬ (|inNeighborSum G (fun v ↦ gridVal K (kOf ω v)) i - inNeighborSum G x i| < ε ∨
      (2 < inNeighborSum G x i ∧ 1 < inNeighborSum G (fun v ↦ gridVal K (kOf ω v)) i))}
  have hbad_lt : ∀ i : V, (P.toOuterMeasure (bad i)).toReal < 1 / (2 * (Fintype.card V : ℝ)) := by
    intro i
    have hμ_nn : 0 ≤ μ i := Finset.sum_nonneg fun j _ ↦ hq0 j
    rcases lt_or_ge (μ i) ((K : ℝ) * ε) with hlt_eps | hge_eps
    · -- Case 1: `μ i < K * ε` (lower tail is empty; upper tail split at `K * ε / 2`)
      have hsub : bad i ⊆ {ω | (K : ℝ) * ε ≤ ∑ j : V, score i j (ω j) - μ i} := by
        intro ω hω
        change (K : ℝ) * ε ≤ ∑ j : V, score i j (ω j) - μ i
        by_contra hnot
        push Not at hnot
        apply hω; left
        rw [hsum_rel ω i]
        have hS_nn : 0 ≤ ∑ j : V, score i j (ω j) :=
          Finset.sum_nonneg fun j _ ↦ by dsimp only [score]; split_ifs <;> norm_num
        rw [abs_lt]
        constructor
        · rw [lt_div_iff₀ hKpos]; linarith
        · rw [div_lt_iff₀ hKpos]; linarith
      rcases le_or_gt (μ i) ((K : ℝ) * ε / 2) with hhalf | hhalf
      · have hsub2 : bad i ⊆ {ω | (1 + (1 : ℝ)) * ((K : ℝ) * ε / 2) ≤ ∑ j : V, score i j (ω j)} :=
          hsub.trans fun ω hω ↦ by
            change (K : ℝ) * ε ≤ ∑ j : V, score i j (ω j) - μ i at hω
            change (1 + (1 : ℝ)) * ((K : ℝ) * ε / 2) ≤ ∑ j : V, score i j (ω j)
            linarith
        have hch := pi_sum_ge_one_add_mul_of_le_one p (score i) (hscore_Icc i)
          (μ := (K : ℝ) * ε / 2) (δ := 1) (by rw [hmean i]; exact hhalf) zero_le_one le_rfl
        have hmono := toOuterMeasure_toReal_mono P hsub2
        have hexp : Real.exp (-(1 ^ 2 * ((K : ℝ) * ε / 2) / 3)) ≤
            Real.exp (-(5 * Real.log (Fintype.card V : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hKe : 64 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ) * ε := by
            have h1 : 32 * Real.log (Fintype.card V : ℝ) / ε ≤ (K : ℝ) * ε := by
              rw [div_le_iff₀ hε0]
              have h2 := hK_ge; rw [div_le_iff₀ (by positivity)] at h2; nlinarith
            have h2 : 64 * Real.log (Fintype.card V : ℝ) ≤
                32 * Real.log (Fintype.card V : ℝ) / ε := by
              rw [le_div_iff₀ hε0]; nlinarith
            linarith
          linarith
        exact lt_of_le_of_lt (hmono.trans (hch.trans hexp)) (exp_neg_five_log_lt hn)
      · have hsub2 : bad i ⊆
            {ω | (1 + (1 / 2 : ℝ)) * ((K : ℝ) * ε) ≤ ∑ j : V, score i j (ω j)} :=
          hsub.trans fun ω hω ↦ by
            change (K : ℝ) * ε ≤ ∑ j : V, score i j (ω j) - μ i at hω
            change (1 + (1 / 2 : ℝ)) * ((K : ℝ) * ε) ≤ ∑ j : V, score i j (ω j)
            linarith
        have hch := pi_sum_ge_one_add_mul_of_le_one p (score i) (hscore_Icc i)
          (μ := (K : ℝ) * ε) (δ := 1 / 2) (by rw [hmean i]; exact hlt_eps.le)
          (by norm_num) (by norm_num)
        have hmono := toOuterMeasure_toReal_mono P hsub2
        have hexp : Real.exp (-((1 / 2) ^ 2 * ((K : ℝ) * ε) / 3)) ≤
            Real.exp (-(5 * Real.log (Fintype.card V : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hKe : 64 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ) * ε := by
            have h1 : 32 * Real.log (Fintype.card V : ℝ) / ε ≤ (K : ℝ) * ε := by
              rw [div_le_iff₀ hε0]
              have h2 := hK_ge; rw [div_le_iff₀ (by positivity)] at h2; nlinarith
            have h2 : 64 * Real.log (Fintype.card V : ℝ) ≤
                32 * Real.log (Fintype.card V : ℝ) / ε := by
              rw [le_div_iff₀ hε0]; nlinarith
            linarith
          linarith
        exact lt_of_le_of_lt (hmono.trans (hch.trans hexp)) (exp_neg_five_log_lt hn)
    · rcases le_or_gt (μ i) (2 * (K : ℝ)) with hle2 | hgt2
      · -- Case 2: `K * ε ≤ μ i ≤ 2 * K` (two-sided multiplicative Chernoff)
        have hμ_pos : 0 < μ i := lt_of_lt_of_le (by positivity) hge_eps
        let δc : ℝ := (K : ℝ) * ε / μ i
        have hδc0 : 0 ≤ δc := by positivity
        have hδc1 : δc ≤ 1 := (div_le_one hμ_pos).mpr hge_eps
        have hsub : bad i ⊆ {ω | δc * ∑ j : V, ∑ b : Bool, (p j b).toReal * score i j b ≤
            |∑ j : V, score i j (ω j) - ∑ j : V, ∑ b : Bool, (p j b).toReal * score i j b|} := by
          intro ω hω
          change δc * ∑ j : V, ∑ b : Bool, (p j b).toReal * score i j b ≤
            |∑ j : V, score i j (ω j) - ∑ j : V, ∑ b : Bool, (p j b).toReal * score i j b|
          rw [hmean i]
          dsimp only [δc]
          rw [div_mul_cancel₀ _ hμ_pos.ne']
          by_contra hnot
          push Not at hnot
          apply hω; left
          rw [hsum_rel ω i, abs_div, abs_of_pos hKpos, div_lt_iff₀ hKpos]
          linarith
        have hch := pi_sum_abs_sub_mean_ge_mul p (score i) (hscore_Icc i) hδc0 hδc1
        have hmono := toOuterMeasure_toReal_mono P hsub
        have hcomb : (P.toOuterMeasure (bad i)).toReal ≤ 2 * Real.exp (-(δc ^ 2 * μ i / 3)) := by
          have h1 := hmono.trans hch
          rwa [hmean i] at h1
        have hexp : 2 * Real.exp (-(δc ^ 2 * μ i / 3)) ≤
            2 * Real.exp (-(5 * Real.log (Fintype.card V : ℝ))) := by
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) zero_le_two
          have hsimp : δc ^ 2 * μ i / 3 = ((K : ℝ) * ε) ^ 2 / (3 * μ i) := by
            dsimp only [δc]; field_simp [hμ_pos.ne']
          rw [hsimp, neg_le_neg_iff]
          have h1 : 5 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ) * ε ^ 2 / 6 := by
            have h2 := hK_ge; rw [div_le_iff₀ (by positivity)] at h2; linarith
          have h2 : (K : ℝ) * ε ^ 2 / 6 ≤ ((K : ℝ) * ε) ^ 2 / (3 * μ i) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith
          linarith
        exact lt_of_le_of_lt (hcomb.trans hexp) (two_mul_exp_neg_five_log_lt hn)
      · -- Case 3: `2 * K < μ i` (lower tail `∑ score ≤ K`)
        have hx_gt2 : 2 < inNeighborSum G x i := by
          have hge : μ i / (K : ℝ) ≤ inNeighborSum G x i := by
            dsimp only [μ]
            rw [inNeighborSum_eq_sum, Finset.sum_div]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            dsimp only [q]
            rw [div_le_iff₀ hKpos]
            have : (0 : ℝ) ≤ (t j : ℝ) := Nat.cast_nonneg _
            linarith
          have : 2 < μ i / (K : ℝ) := by rw [lt_div_iff₀ hKpos]; linarith
          linarith
        have hsub : bad i ⊆ {ω | ∑ j : V, score i j (ω j) ≤ (1 - (1 / 2 : ℝ)) * (2 * (K : ℝ))} := by
          intro ω hω
          change ∑ j : V, score i j (ω j) ≤ (1 - (1 / 2 : ℝ)) * (2 * (K : ℝ))
          by_contra hnot
          push Not at hnot
          apply hω; right; refine ⟨hx_gt2, ?_⟩
          have hgtK : (K : ℝ) < ∑ j : V, score i j (ω j) := by linarith
          have hge_sc : (∑ j : V, score i j (ω j)) / (K : ℝ) ≤
              inNeighborSum G (fun v ↦ gridVal K (kOf ω v)) i := by
            have hscore_sum : ∑ j : V, score i j (ω j) =
                ∑ j ∈ inNeighbors G i, (if ω j then (1 : ℝ) else 0) := by
              dsimp only [score]
              rw [← Finset.sum_subset (Finset.subset_univ (inNeighbors G i))]
              · refine Finset.sum_congr rfl fun j hj ↦ by simp [hj]
              · intro j _ hj; simp [hj]
            rw [hscore_sum, inNeighborSum_eq_sum]
            unfold gridVal
            dsimp only [kOf]
            rw [Finset.sum_div]
            refine Finset.sum_le_sum fun j _ ↦ ?_
            apply div_le_div_of_nonneg_right _ hKpos.le
            have : (0 : ℝ) ≤ (t j : ℝ) := Nat.cast_nonneg _
            split_ifs <;> push_cast <;> linarith
          have : 1 < (∑ j : V, score i j (ω j)) / (K : ℝ) := by
            rw [one_lt_div hKpos]; exact hgtK
          linarith
        have hch := pi_sum_le_one_sub_mul p (score i) (hscore_Icc i)
          (μ := 2 * (K : ℝ)) (δ := 1 / 2) (by rw [hmean i]; exact hgt2.le) (by norm_num)
        have hmono := toOuterMeasure_toReal_mono P hsub
        have hexp : Real.exp (-((1 / 2) ^ 2 * (2 * (K : ℝ)) / 2)) ≤
            Real.exp (-(5 * Real.log (Fintype.card V : ℝ))) := by
          apply Real.exp_le_exp.mpr
          have hK_big : 128 * Real.log (Fintype.card V : ℝ) ≤ (K : ℝ) := by
            have h1 : ε ^ 2 ≤ 1 / 4 := by nlinarith
            have h2 := hK_ge; rw [div_le_iff₀ (by positivity)] at h2
            nlinarith
          linarith
        exact lt_of_le_of_lt (hmono.trans (hch.trans hexp)) (exp_neg_five_log_lt hn)
  -- Union bound over all `i : V`
  let allBad : Set (V → Bool) := ⋃ i : V, bad i
  have hallBad_lt : (P.toOuterMeasure allBad).toReal < 1 := by
    have hsum_le :
        (P.toOuterMeasure allBad).toReal ≤ ∑ i : V, (P.toOuterMeasure (bad i)).toReal := by
      have h1 : P.toOuterMeasure allBad ≤ ∑ i : V, P.toOuterMeasure (bad i) := by
        simpa [allBad] using MeasureTheory.measure_iUnion_fintype_le P.toOuterMeasure bad
      have hne : ∀ i ∈ (Finset.univ : Finset V), P.toOuterMeasure (bad i) ≠ ⊤ := fun i _ ↦
        toOuterMeasure_ne_top P (bad i)
      calc (P.toOuterMeasure allBad).toReal
          ≤ (∑ i : V, P.toOuterMeasure (bad i)).toReal :=
            ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hne) h1
        _ = ∑ i : V, (P.toOuterMeasure (bad i)).toReal := ENNReal.toReal_sum hne
    have hsum_lt : ∑ i : V, (P.toOuterMeasure (bad i)).toReal <
        ∑ _i : V, (1 / (2 * (Fintype.card V : ℝ))) := by
      have hneV : (Finset.univ : Finset V).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
      exact Finset.sum_lt_sum_of_nonempty hneV fun i _ ↦ hbad_lt i
    have hrhs : ∑ _i : V, (1 / (2 * (Fintype.card V : ℝ))) = 1 / 2 := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    linarith
  -- Extract a concrete outcome `ω ∈ P.support \ allBad`
  have hex : ∃ ω : V → Bool, ω ∈ P.support ∧ ω ∉ allBad := by
    by_contra hall
    push Not at hall
    have h1 : (P.toOuterMeasure allBad).toReal = 1 := by
      classical
      rw [toOuterMeasure_apply_toReal]
      have heq : ∑ ω : V → Bool, (if ω ∈ allBad then (P ω).toReal else 0) =
          ∑ ω : V → Bool, (P ω).toReal := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hmem : ω ∈ allBad
        · simp [hmem]
        · have hns : ω ∉ P.support := fun hs ↦ hmem (hall ω hs)
          simp only [hmem, ↓reduceIte, (PMF.apply_eq_zero_iff P ω).mpr hns, ENNReal.toReal_zero]
      rw [heq]
      have htot : (∑ ω : V → Bool, P ω) = 1 := by simpa [tsum_fintype] using P.tsum_coe
      rw [← ENNReal.toReal_sum (fun ω _ ↦ PMF.apply_ne_top P ω), htot, ENNReal.toReal_one]
    linarith
  obtain ⟨ω, hω_supp, hω_good⟩ := hex
  have hω_coord : ∀ v, ω v ∈ (p v).support := (mem_support_pi_iff p ω).mp hω_supp
  refine ⟨kOf ω, ?_, ?_, ?_, ?_⟩
  · intro v h0
    obtain ⟨ht0, hq0'⟩ := hq_zero v h0
    have hfalse : ω v = false := by
      cases hωv : ω v
      · rfl
      · exfalso
        have hne0 := (PMF.mem_support_iff (p v) (ω v)).mp (hω_coord v)
        rw [hωv] at hne0
        simp [p, bernoulliBoolPMF, hq0'] at hne0
    simp [kOf, ht0, hfalse]
  · intro v h1
    obtain ⟨ht1, hq1'⟩ := hq_one v h1
    have htrue : ω v = true := by
      cases hωv : ω v
      · exfalso
        have hne0 := (PMF.mem_support_iff (p v) (ω v)).mp (hω_coord v)
        rw [hωv] at hne0
        simp [p, bernoulliBoolPMF, hq1'] at hne0
      · rfl
    simp only [kOf, ht1, htrue, ↓reduceIte]; omega
  · intro v
    unfold gridVal
    dsimp only [kOf]
    have hq_def : (K : ℝ) * x v = (t v : ℝ) + q v := by dsimp only [q]; ring
    have hsub : (((t v + if ω v then 1 else 0 : ℕ) : ℝ) / (K : ℝ)) - x v =
        ((if ω v then (1 : ℝ) else 0) - q v) / (K : ℝ) := by
      split_ifs <;> push_cast <;> field_simp [hKpos.ne'] <;> linarith
    rw [hsub, abs_div, abs_of_pos hKpos]
    apply div_le_div_of_nonneg_right _ hKpos.le
    have := hq0 v; have := hq1 v
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · intro i
    have hi : ω ∉ bad i := fun hb ↦ hω_good (Set.mem_iUnion.mpr ⟨i, hb⟩)
    change ¬ ¬ (|inNeighborSum G (fun v ↦ gridVal K (kOf ω v)) i - inNeighborSum G x i| < ε ∨
      (2 < inNeighborSum G x i ∧ 1 < inNeighborSum G (fun v ↦ gridVal K (kOf ω v)) i)) at hi
    exact not_not.mp hi

/-- **Lemma 6.3 (`\label{lem:discretize-existence}`, `main.tex:947-986`)**:
For any directed network `G` with `|V| ≥ 2`, `0 < ε ≤ 1/2`, and grid size `K ≥ 1` satisfying
`1 / K ≤ ε ^ 2 / (32 * Real.log |V|)`, there exists a well-supported `ε`-approximate threshold
equilibrium of `G` with threshold `1/2` supported on the discrete grid `{0, 1/K, ..., 1}^V`. -/
theorem exists_discretized_thresholdEq_chernoff (G : Digraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    {K : ℕ} (hK : 1 ≤ K)
    (hK_bound : 1 / (K : ℝ) ≤ ε ^ 2 / (32 * Real.log (Fintype.card V : ℝ))) :
    ∃ k : V → Fin (K + 1),
      IsWellSupportedApproxThresholdEq G (1 / 2) ε (fun v ↦ gridVal K (k v)) := by
  obtain ⟨x, hx⟩ := exists_isThresholdEq G (1 / 2)
  obtain ⟨k, hk0, hk1, _, hcond⟩ :=
    exists_chernoff_rounded_profile G hn hε0 hε_half hK hK_bound hx.1
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine ⟨k, fun v ↦ gridVal_mem_Icc hK _, fun i ↦ ?_⟩
  rcases hcond i with hclose | ⟨hx2, hk1_sum⟩
  · have hlo := (abs_lt.mp hclose).1
    have hhi := (abs_lt.mp hclose).2
    constructor
    · intro hgt
      have hxi0 : x i = 0 := (hx.2 i).1 (by linarith)
      simp only [gridVal, hk0 i hxi0, Nat.cast_zero, zero_div]
    · intro hlt
      have hxi1 : x i = 1 := (hx.2 i).2 (by linarith)
      simp only [gridVal, hk1 i hxi1, div_self hKpos.ne']
  · have hxi0 : x i = 0 := (hx.2 i).1 (by linarith)
    constructor
    · intro _
      simp only [gridVal, hk0 i hxi0, Nat.cast_zero, zero_div]
    · intro hlt; exfalso; linarith

/-- **Section 6.5 discretization for divisible summation games (used in Theorem 6.5)**:
For any directed network `G` with `|V| ≥ 2`, `0 < ε ≤ 1`, and grid size `K ≥ 1` satisfying
`1 / K ≤ ε ^ 2 / (128 * Real.log |V|)`, there exists an `ε`-approximate pure Nash equilibrium of
the divisible summation public goods game supported on `{0, 1/K, ..., 1}^V`. -/
theorem exists_discretized_divisibleSumPureNE_chernoff (G : Digraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {K : ℕ} (hK : 1 ≤ K)
    (hK_bound : 1 / (K : ℝ) ≤ ε ^ 2 / (128 * Real.log (Fintype.card V : ℝ))) :
    ∃ k : V → Fin (K + 1),
      IsApproxDivisibleSumPureNE G ε (fun v ↦ gridVal K (k v)) := by
  obtain ⟨s, hs⟩ := exists_isDivisibleSumPureNash G
  have hs_le1 : ∀ v, s v ≤ 1 := hs.le_one
  have hε2_bound : 1 / (K : ℝ) ≤ (ε / 2) ^ 2 / (32 * Real.log (Fintype.card V : ℝ)) := by
    have : (ε / 2) ^ 2 / (32 * Real.log (Fintype.card V : ℝ)) =
        ε ^ 2 / (128 * Real.log (Fintype.card V : ℝ)) := by ring
    linarith
  obtain ⟨k, hk0, _, hself, hcond⟩ :=
    exists_chernoff_rounded_profile G hn (by linarith : 0 < ε / 2) (by linarith : ε / 2 ≤ 1 / 2)
      hK hε2_bound (fun v ↦ ⟨hs.1 v, hs_le1 v⟩)
  have hinvK_le : 1 / (K : ℝ) ≤ ε / 2 := by
    have hlog_ge : (1 : ℝ) / 2 ≤ Real.log (Fintype.card V : ℝ) := by
      have h2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
      have hle : Real.log 2 ≤ Real.log (Fintype.card V : ℝ) := Real.log_le_log (by norm_num) h2
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        have hexp_sq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have hlt4 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
          rw [hexp_sq]; linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2)]
      linarith
    have hden : 64 ≤ 128 * Real.log (Fintype.card V : ℝ) := by linarith
    have h1 : ε ^ 2 / (128 * Real.log (Fintype.card V : ℝ)) ≤ ε ^ 2 / 64 :=
      div_le_div_of_nonneg_left (sq_nonneg ε) (by norm_num) hden
    have h2 : ε ^ 2 / 64 ≤ ε / 2 := by nlinarith
    linarith
  refine ⟨k, fun v ↦ (gridVal_mem_Icc hK _).1, fun i ↦ ?_⟩
  rcases hcond i with hclose | ⟨hs2, hk1_sum⟩
  · have hbr_diff : |divisibleSumBestResponse G (fun v ↦ gridVal K (k v)) i -
        divisibleSumBestResponse G s i| < ε / 2 :=
      lt_of_le_of_lt (abs_divisibleSumBestResponse_sub_le G _ _ i) hclose
    have htri : |gridVal K (k i) - divisibleSumBestResponse G (fun v ↦ gridVal K (k v)) i| ≤
        |gridVal K (k i) - s i| +
          |divisibleSumBestResponse G (fun v ↦ gridVal K (k v)) i -
            divisibleSumBestResponse G s i| := by
      calc |gridVal K (k i) - divisibleSumBestResponse G (fun v ↦ gridVal K (k v)) i|
          ≤ |gridVal K (k i) - s i| +
              |s i - divisibleSumBestResponse G (fun v ↦ gridVal K (k v)) i| := abs_sub_le _ _ _
        _ = |gridVal K (k i) - s i| +
              |divisibleSumBestResponse G (fun v ↦ gridVal K (k v)) i -
                divisibleSumBestResponse G s i| := by
            congr 1; rw [hs.2 i, abs_sub_comm]
    linarith [hself i]
  · have hsi0 : s i = 0 := by
      rw [hs.2 i, divisibleSumBestResponse_eq_max]; exact max_eq_right (by linarith)
    have hki0 : gridVal K (k i) = 0 := by
      simp only [gridVal, hk0 i hsi0, Nat.cast_zero, zero_div]
    have hbr0 : divisibleSumBestResponse G (fun v ↦ gridVal K (k v)) i = 0 := by
      rw [divisibleSumBestResponse_eq_max]; exact max_eq_right (by linarith)
    dsimp only
    rw [hki0, hbr0, sub_self, abs_zero]
    exact hε0.le

/-- Combined grid size matching `min {⌈2 d / ε⌉, ⌈32 log n / ε^2⌉}` for Lemma 6.3 & Theorem 6.2. -/
@[expose] noncomputable def thresholdGridSize (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) : ℕ :=
  let kDeg := max 1 (Nat.ceil ((maxInDegree G : ℝ) / (2 * ε)))
  if 2 ≤ Fintype.card V then
    min kDeg (max 1 (Nat.ceil (32 * Real.log (Fintype.card V : ℝ) / ε ^ 2)))
  else kDeg

theorem thresholdGridSize_pos (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) :
    1 ≤ thresholdGridSize G ε := by
  unfold thresholdGridSize
  split_ifs
  · exact le_min (le_max_left _ _) (le_max_left _ _)
  · exact le_max_left _ _

theorem exists_discretized_thresholdEq (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ∃ k : V → Fin (thresholdGridSize G ε + 1),
      IsWellSupportedApproxThresholdEq G (1 / 2) ε
        (fun v ↦ gridVal (thresholdGridSize G ε) (k v)) := by
  set K := thresholdGridSize G ε
  have hK : 1 ≤ K := thresholdGridSize_pos G ε
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hn : 2 ≤ Fintype.card V
  · have hK_eq : K = min (max 1 (Nat.ceil ((maxInDegree G : ℝ) / (2 * ε))))
        (max 1 (Nat.ceil (32 * Real.log (Fintype.card V : ℝ) / ε ^ 2))) := by
      simp [K, thresholdGridSize, hn]
    rcases min_cases (max 1 (Nat.ceil ((maxInDegree G : ℝ) / (2 * ε))))
        (max 1 (Nat.ceil (32 * Real.log (Fintype.card V : ℝ) / ε ^ 2))) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · apply exists_discretized_thresholdEq_of_deg G hK
      have hge : (maxInDegree G : ℝ) / (2 * ε) ≤ (K : ℝ) := by
        rw [hK_eq, hmin]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hge
      linarith
    · apply exists_discretized_thresholdEq_chernoff G hn hε0 hε_half hK
      have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
      have hge : 32 * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (K : ℝ) := by
        rw [hK_eq, hmin]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      rw [div_le_div_iff₀ hKpos (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hge
      linarith
  · apply exists_discretized_thresholdEq_of_deg G hK
    have hK_eq : K = max 1 (Nat.ceil ((maxInDegree G : ℝ) / (2 * ε))) := by
      simp [K, thresholdGridSize, hn]
    have hge : (maxInDegree G : ℝ) / (2 * ε) ≤ (K : ℝ) := by
      rw [hK_eq]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hge
    linarith

/-- Combined grid size matching `min {⌈(d + 1) / (2 ε)⌉, ⌈128 log n / ε^2⌉}` for Theorem 6.5. -/
@[expose] noncomputable def divisibleSumGridSize (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) : ℕ :=
  let kDeg := max 1 (Nat.ceil (((maxInDegree G : ℝ) + 1) / (2 * ε)))
  if 2 ≤ Fintype.card V then
    min kDeg (max 1 (Nat.ceil (128 * Real.log (Fintype.card V : ℝ) / ε ^ 2)))
  else kDeg

theorem divisibleSumGridSize_pos (G : Digraph V) [DecidableRel G.Adj] (ε : ℝ) :
    1 ≤ divisibleSumGridSize G ε := by
  unfold divisibleSumGridSize
  split_ifs
  · exact le_min (le_max_left _ _) (le_max_left _ _)
  · exact le_max_left _ _

theorem exists_discretized_divisibleSumPureNE (G : Digraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : V → Fin (divisibleSumGridSize G ε + 1),
      IsApproxDivisibleSumPureNE G ε (fun v ↦ gridVal (divisibleSumGridSize G ε) (k v)) := by
  set K := divisibleSumGridSize G ε
  have hK : 1 ≤ K := divisibleSumGridSize_pos G ε
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  by_cases hn : 2 ≤ Fintype.card V
  · have hK_eq : K = min (max 1 (Nat.ceil (((maxInDegree G : ℝ) + 1) / (2 * ε))))
        (max 1 (Nat.ceil (128 * Real.log (Fintype.card V : ℝ) / ε ^ 2))) := by
      simp [K, divisibleSumGridSize, hn]
    rcases min_cases (max 1 (Nat.ceil (((maxInDegree G : ℝ) + 1) / (2 * ε))))
        (max 1 (Nat.ceil (128 * Real.log (Fintype.card V : ℝ) / ε ^ 2))) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
    · apply exists_discretized_divisibleSumPureNE_of_deg G hK
      have hge : ((maxInDegree G : ℝ) + 1) / (2 * ε) ≤ (K : ℝ) := by
        rw [hK_eq, hmin]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hge
      linarith
    · apply exists_discretized_divisibleSumPureNE_chernoff G hn hε0 hε1 hK
      have hlog_pos : 0 < Real.log (Fintype.card V : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card V))
      have hge : 128 * Real.log (Fintype.card V : ℝ) / ε ^ 2 ≤ (K : ℝ) := by
        rw [hK_eq, hmin]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
      rw [div_le_div_iff₀ hKpos (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hge
      linarith
  · apply exists_discretized_divisibleSumPureNE_of_deg G hK
    have hK_eq : K = max 1 (Nat.ceil (((maxInDegree G : ℝ) + 1) / (2 * ε))) := by
      simp [K, divisibleSumGridSize, hn]
    have hge : ((maxInDegree G : ℝ) + 1) / (2 * ε) ≤ (K : ℝ) := by
      rw [hK_eq]
      exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hge
    linarith

end Papers.arxiv_2106_00718
