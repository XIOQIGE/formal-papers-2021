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

public import Papers.arxiv_2110_02191.Truncation

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Section 3 Truncation Errata Counterexamples

Formalizes compiling counterexamples for all mathematical errata in the truncation analysis of
Satin, Razumchik, Zeifman, and Kovalev, *Upper bound on the rate of convergence and truncation
bound for non-homogeneous birth and death processes on $\mathbb{Z}$*:

* `srzk_2021_10_15.tex:1113`: unrestricted infimum over `k ∈ ℤ \ {0}` in $\beta^*(t)$ becomes
  strictly negative at the boundary neighbors `N₂ + 1` / `N₁ - 1` even on Example 1.
* `srzk_2021_10_15.tex:1212`: reversed intermediate inequality in the proof of `\eqref{teor2}`
  and omission of the factor `2` / `|p₀ - p*₀|`.
* `srzk_2021_10_15.tex:1225-1259`: reversed intermediate inequality in the mean truncation bound
  proof, and divergence of `∑' k ≠ 0, |k| |p_k - p*_k|` when `meanWeightInf d > 0` (`d ≡ 1`)
  despite `‖D(z - z*)‖₁ < ∞`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2110_02191.truncErratumEx1BDP`,
  `Papers.arxiv_2110_02191.truncation_betaStar_unrestricted_erratum`
* `Papers.arxiv_2110_02191.theorem2_intermediate_inequality_erratum`
* `Papers.arxiv_2110_02191.meanWeightInf`,
  `Papers.arxiv_2110_02191.meanWeightInf_def`,
  `Papers.arxiv_2110_02191.mean_truncation_intermediate_erratum`,
  `Papers.arxiv_2110_02191.mean_truncation_d_const_divergence_erratum`
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2110_02191

/-! ### Truncation errata counterexamples -/

section TruncationErrata

private lemma lpOne_norm_eq_tsum {ι : Type*} (x : lp (fun _ : ι ↦ ℝ) 1) :
    ‖x‖ = ∑' i : ι, |x i| := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp [Real.norm_eq_abs]

/-- Example 1 bilateral birth-and-death process (`srzk_2021_10_15.tex:1364`):
`S = 2`, `λ(t) = 1 + sin(2π t)` away from `0` (and at `0`), and `μ_k(t) = 3 min(|k|, 2)`
pointing toward `0`. -/
noncomputable def truncErratumEx1BDP : BilateralBDP :=
  BilateralBDP.ofContinuous
    (fun t i ↦ if i < 0 then 3 * min (-i : ℝ) 2 else 1 + Real.sin (2 * Real.pi * t))
    (fun t i ↦ if 0 < i then 3 * min (i : ℝ) 2 else 1 + Real.sin (2 * Real.pi * t))
    (fun i ↦ if i < 0 then 3 * min (-i : ℝ) 2 else 2)
    (fun i ↦ if 0 < i then 3 * min (i : ℝ) 2 else 2)
    6
    (fun t _ i ↦ by
      split_ifs with hi
      · have : (1 : ℝ) ≤ -i := by exact_mod_cast (by omega : 1 ≤ -i)
        linarith [le_min this (by norm_num : (1 : ℝ) ≤ 2)]
      · linarith [Real.neg_one_le_sin (2 * Real.pi * t)])
    (fun t _ i ↦ by
      split_ifs with hi
      · have : (1 : ℝ) ≤ i := by exact_mod_cast (by omega : 1 ≤ i)
        linarith [le_min this (by norm_num : (1 : ℝ) ≤ 2)]
      · linarith [Real.neg_one_le_sin (2 * Real.pi * t)])
    (fun t _ _ ↦ by
      split_ifs
      · exact le_rfl
      · linarith [Real.sin_le_one (2 * Real.pi * t)])
    (fun t _ _ ↦ by
      split_ifs
      · exact le_rfl
      · linarith [Real.sin_le_one (2 * Real.pi * t)])
    (fun i ↦ by
      split_ifs
      · linarith [min_le_right (-i : ℝ) 2]
      · norm_num)
    (fun i ↦ by
      split_ifs
      · linarith [min_le_right (i : ℝ) 2]
      · norm_num)
    (by norm_num)
    (fun i ↦ by
      by_cases hi : i < 0
      · simp only [ite_eq_left hi]; exact continuousOn_const
      · simp only [ite_eq_right hi]; fun_prop)
    (fun i ↦ by
      by_cases hi : 0 < i
      · simp only [ite_eq_left hi]; exact continuousOn_const
      · simp only [ite_eq_right hi]; fun_prop)

private lemma truncErratumEx1BDP_lam (t : ℝ) (i : ℤ) :
    truncErratumEx1BDP.lam t i =
      if i < 0 then 3 * min (-i : ℝ) 2 else 1 + Real.sin (2 * Real.pi * t) := by
  dsimp only [truncErratumEx1BDP]
  rw [BilateralBDP.ofContinuous_lam]

private lemma truncErratumEx1BDP_mu (t : ℝ) (i : ℤ) :
    truncErratumEx1BDP.mu t i =
      if 0 < i then 3 * min (i : ℝ) 2 else 1 + Real.sin (2 * Real.pi * t) := by
  dsimp only [truncErratumEx1BDP]
  rw [BilateralBDP.ofContinuous_mu]

private lemma ex1DStar_ratio_neg_up {k : IntNonzero} (hk : k.1 < -1) :
    ((4 / 3 : ℝ) ^ ((⟨k.1 + 1, by omega⟩ : IntNonzero).1.natAbs - 1)) /
      ((4 / 3 : ℝ) ^ (k.1.natAbs - 1)) = 3 / 4 := by
  have hnat : k.1.natAbs - 1 = (k.1 + 1).natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  field_simp

private lemma ex1DStar_ratio_neg_down {k : IntNonzero} (hk : k.1 < 0) :
    ((4 / 3 : ℝ) ^ ((⟨k.1 - 1, by omega⟩ : IntNonzero).1.natAbs - 1)) /
      ((4 / 3 : ℝ) ^ (k.1.natAbs - 1)) = 4 / 3 := by
  have hnat : (k.1 - 1).natAbs - 1 = k.1.natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  field_simp

private lemma ex1DStar_ratio_pos_down {k : IntNonzero} (hk : 1 < k.1) :
    ((4 / 3 : ℝ) ^ ((⟨k.1 - 1, by omega⟩ : IntNonzero).1.natAbs - 1)) /
      ((4 / 3 : ℝ) ^ (k.1.natAbs - 1)) = 3 / 4 := by
  have hnat : k.1.natAbs - 1 = (k.1 - 1).natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  field_simp

private lemma ex1DStar_ratio_pos_up {k : IntNonzero} (hk : 0 < k.1) :
    ((4 / 3 : ℝ) ^ ((⟨k.1 + 1, by omega⟩ : IntNonzero).1.natAbs - 1)) /
      ((4 / 3 : ℝ) ^ (k.1.natAbs - 1)) = 4 / 3 := by
  have hnat : (k.1 + 1).natAbs - 1 = k.1.natAbs - 1 + 1 := by omega
  dsimp only
  rw [hnat, pow_succ]
  field_simp

/-- **Erratum check (`srzk_2021_10_15.tex:1113`)**: defining `\beta^*(t)` as the unrestricted
infimum over all `k ∈ ℤ \ {0}` (`betaStarStar (truncBDP P N₁ N₂) d* t`) rather than restricting
`k` to `[N₁, N₂] \ {0}` (`betaStar`) makes `\beta^*(t) < 0` on `truncErratumEx1BDP` at `N₂ + 1`
for every `N₁ < 0 < N₂` and positive `d*`; specifically for Example 1 (`N₁ = -150`, `N₂ = 150`,
`d*_k = (4/3)^{|k|-1}`), `1/3 ≤ betaStar ... t` while `betaStarStar ... t ≤ -9/2 < 0`. -/
theorem truncation_betaStar_unrestricted_erratum {N₁ N₂ : ℤ} (hN₁ : N₁ < 0) (hN₂ : 0 < N₂)
    (dStar : IntNonzero → ℝ) (hdStar : ∀ k, 0 < dStar k) (t : ℝ) :
    let PStar := truncBDP truncErratumEx1BDP N₁ N₂
    let dEx1 : IntNonzero → ℝ := fun k ↦ (4 / 3 : ℝ) ^ (k.1.natAbs - 1)
    BddBelow (Set.range (betaStarStarTerm PStar dStar t)) ∧
      betaStarStarTerm PStar dStar t ⟨N₂ + 1, by omega⟩ =
        -(dStar ⟨N₂, hN₂.ne'⟩ / dStar ⟨N₂ + 1, by omega⟩) * (3 * min (N₂ : ℝ) 2) ∧
      betaStarStarTerm PStar dStar t ⟨N₂ + 1, by omega⟩ < 0 ∧
      betaStarStar PStar dStar t < 0 ∧
      (1 / 3 ≤ betaStar truncErratumEx1BDP dEx1 (-150) 150 t ∧
        betaStarStar (truncBDP truncErratumEx1BDP (-150) 150) dEx1 t ≤ -9 / 2) := by
  intro PStar dEx1
  have hbdd_gen : ∀ (d : IntNonzero → ℝ),
      BddBelow (Set.range (betaStarStarTerm PStar d t)) := fun d ↦ by
    let S : Finset IntNonzero := (Finset.Icc (N₁ - 1) (N₂ + 1)).subtype (· ≠ 0)
    refine ((S.image (betaStarStarTerm PStar d t)).finite_toSet.insert 0).bddBelow.mono ?_
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ∈ S
    · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))
    · left
      rw [Finset.mem_subtype, Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hklt | hkgt
      · have hlt : k.1 < -1 := by omega
        rw [betaStarStarTerm_lt_negOne PStar d t hlt]
        dsimp only [PStar]
        rw [truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
          ite_eq_right (by omega : ¬ (N₁ ≤ k.1 ∧ k.1 < N₂)),
          ite_eq_right (by omega : ¬ (N₁ < k.1 + 1 ∧ k.1 + 1 ≤ N₂)),
          ite_eq_right (by omega : ¬ (N₁ ≤ k.1 + 1 ∧ k.1 + 1 < N₂)),
          ite_eq_right (by omega : ¬ (N₁ < k.1 ∧ k.1 ≤ N₂))]
        ring
      · have hgt : 1 < k.1 := by omega
        rw [betaStarStarTerm_gt_posOne PStar d t hgt]
        dsimp only [PStar]
        rw [truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
          ite_eq_right (by omega : ¬ (N₁ ≤ k.1 - 1 ∧ k.1 - 1 < N₂)),
          ite_eq_right (by omega : ¬ (N₁ < k.1 ∧ k.1 ≤ N₂)),
          ite_eq_right (by omega : ¬ (N₁ ≤ k.1 ∧ k.1 < N₂)),
          ite_eq_right (by omega : ¬ (N₁ < k.1 - 1 ∧ k.1 - 1 ≤ N₂))]
        ring
  have hbdd := hbdd_gen dStar
  let k₂ : IntNonzero := ⟨N₂ + 1, by omega⟩
  have hk₂_gt : 1 < k₂.1 := by dsimp [k₂]; omega
  have heq_k₂ : betaStarStarTerm PStar dStar t k₂ =
      -(dStar ⟨N₂, hN₂.ne'⟩ / dStar k₂) * (3 * min (N₂ : ℝ) 2) := by
    rw [betaStarStarTerm_gt_posOne PStar dStar t hk₂_gt]
    dsimp only [PStar, k₂]
    rw [truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
      ite_eq_right (by omega : ¬ (N₁ ≤ N₂ + 1 - 1 ∧ N₂ + 1 - 1 < N₂)),
      ite_eq_right (by omega : ¬ (N₁ < N₂ + 1 ∧ N₂ + 1 ≤ N₂)),
      ite_eq_right (by omega : ¬ (N₁ ≤ N₂ + 1 ∧ N₂ + 1 < N₂)),
      ite_eq_left (by omega : N₁ < N₂ + 1 - 1 ∧ N₂ + 1 - 1 ≤ N₂),
      show (⟨N₂ + 1 - 1, by omega⟩ : IntNonzero) = ⟨N₂, hN₂.ne'⟩ from
        Subtype.ext (by dsimp; omega),
      show N₂ + 1 - 1 = N₂ by omega, truncErratumEx1BDP_mu, ite_eq_left hN₂]
    ring
  have hN₂_pos : (1 : ℝ) ≤ (N₂ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₂)
  have hmin_pos : 0 < 3 * min (N₂ : ℝ) 2 := by
    linarith [le_min hN₂_pos (by norm_num : (1 : ℝ) ≤ 2)]
  have hlt_k₂ : betaStarStarTerm PStar dStar t k₂ < 0 := by
    rw [heq_k₂]
    exact mul_neg_of_neg_of_pos
      (neg_neg_of_pos (div_pos (hdStar _) (hdStar _))) hmin_pos
  have hinf_lt : betaStarStar PStar dStar t < 0 :=
    (betaStarStar_le PStar dStar t hbdd k₂).trans_lt hlt_k₂
  have hex1_ge : 1 / 3 ≤ betaStar truncErratumEx1BDP dEx1 (-150) 150 t := by
    refine le_betaStar truncErratumEx1BDP dEx1 (by decide) (by decide) t fun k ↦ ?_
    have hsin_lo : -1 ≤ Real.sin (2 * Real.pi * t) := Real.neg_one_le_sin _
    have hsin_hi : Real.sin (2 * Real.pi * t) ≤ 1 := Real.sin_le_one _
    have hk_icc := k.2
    rw [Set.mem_Icc] at hk_icc
    rw [betaStarTerm_apply]
    rcases lt_or_gt_of_ne k.1.2 with hkneg | hkpos
    · rcases eq_or_lt_of_le (show k.1.1 ≤ -1 by omega) with hk1 | hklt
      · have hkeq : k.1 = negOne := Subtype.ext (hk1.trans negOne_val.symm)
        rw [hkeq, betaStarStarTerm_negOne, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
          ite_eq_left (by decide : (-150 : ℤ) ≤ -1 ∧ (-1 : ℤ) < 150),
          ite_eq_left (by decide : (-150 : ℤ) < 0 ∧ (0 : ℤ) ≤ 150),
          ite_eq_left (by decide : (-150 : ℤ) ≤ 0 ∧ (0 : ℤ) < 150),
          ite_eq_left (by decide : (-150 : ℤ) < -1 ∧ (-1 : ℤ) ≤ 150),
          truncErratumEx1BDP_lam, truncErratumEx1BDP_mu, truncErratumEx1BDP_lam,
          truncErratumEx1BDP_mu]
        have hd1 : dEx1 posOne / dEx1 negOne = 1 := by
          dsimp only [dEx1]; rw [posOne_val, negOne_val]; norm_num
        have hd2 : dEx1 ⟨-2, by decide⟩ / dEx1 negOne = 4 / 3 := by
          dsimp only [dEx1]; rw [negOne_val]; norm_num
        rw [hd1, hd2]
        norm_num
        linarith
      · rw [betaStarStarTerm_lt_negOne _ _ _ hklt]
        have hd_up : dEx1 ⟨k.1.1 + 1, by omega⟩ / dEx1 k.1 = 3 / 4 :=
          ex1DStar_ratio_neg_up hklt
        have hd_dn : dEx1 ⟨k.1.1 - 1, by omega⟩ / dEx1 k.1 = 4 / 3 :=
          ex1DStar_ratio_neg_down hkneg
        rw [hd_up, hd_dn, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
          ite_eq_left ⟨hk_icc.1, by omega⟩,
          ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_left ⟨by omega, by omega⟩]
        have hk_min1 : min (-(k.1.1 : ℝ)) 2 = 2 := by
          have : (2 : ℝ) ≤ -(k.1.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ -k.1.1)
          exact min_eq_right this
        have hk_min2 : min (-((k.1.1 + 1 : ℤ) : ℝ)) 2 ≤ 2 := min_le_right _ 2
        rw [truncErratumEx1BDP_lam, ite_eq_left hkneg, hk_min1,
          truncErratumEx1BDP_mu, ite_eq_right (by omega : ¬ 0 < k.1.1 + 1),
          truncErratumEx1BDP_mu, ite_eq_right (by omega : ¬ 0 < k.1.1)]
        by_cases hleft : -150 < k.1.1
        · rw [ite_eq_left ⟨hleft, by omega⟩, truncErratumEx1BDP_lam,
            ite_eq_left (by omega : k.1.1 + 1 < 0)]
          push_cast at hk_min2 ⊢
          linarith
        · rw [ite_eq_right (by omega : ¬ (-150 < k.1.1 ∧ k.1.1 ≤ 150)),
            truncErratumEx1BDP_lam, ite_eq_left (by omega : k.1.1 + 1 < 0)]
          push_cast at hk_min2 ⊢
          linarith
    · rcases eq_or_lt_of_le (show 1 ≤ k.1.1 by omega) with hk1 | hkgt
      · have hkeq : k.1 = posOne := Subtype.ext (hk1.symm.trans posOne_val.symm)
        rw [hkeq, betaStarStarTerm_posOne, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
          ite_eq_left (by decide : (-150 : ℤ) ≤ 0 ∧ (0 : ℤ) < 150),
          ite_eq_left (by decide : (-150 : ℤ) < 1 ∧ (1 : ℤ) ≤ 150),
          ite_eq_left (by decide : (-150 : ℤ) ≤ 1 ∧ (1 : ℤ) < 150),
          ite_eq_left (by decide : (-150 : ℤ) < 0 ∧ (0 : ℤ) ≤ 150),
          truncErratumEx1BDP_lam, truncErratumEx1BDP_mu, truncErratumEx1BDP_lam,
          truncErratumEx1BDP_mu]
        have hd1 : dEx1 ⟨2, by decide⟩ / dEx1 posOne = 4 / 3 := by
          dsimp only [dEx1]; rw [posOne_val]; norm_num
        have hd2 : dEx1 negOne / dEx1 posOne = 1 := by
          dsimp only [dEx1]; rw [negOne_val, posOne_val]; norm_num
        rw [hd1, hd2]
        norm_num
        linarith
      · rw [betaStarStarTerm_gt_posOne _ _ _ hkgt]
        have hd_up : dEx1 ⟨k.1.1 + 1, by omega⟩ / dEx1 k.1 = 4 / 3 :=
          ex1DStar_ratio_pos_up hkpos
        have hd_dn : dEx1 ⟨k.1.1 - 1, by omega⟩ / dEx1 k.1 = 3 / 4 :=
          ex1DStar_ratio_pos_down hkgt
        rw [hd_up, hd_dn, truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
          ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_left ⟨by omega, hk_icc.2⟩]
        have hk_min1 : min (k.1.1 : ℝ) 2 = 2 := by
          have : (2 : ℝ) ≤ (k.1.1 : ℝ) := by exact_mod_cast (by omega : 2 ≤ k.1.1)
          exact min_eq_right this
        have hk_min2 : min (((k.1.1 - 1 : ℤ) : ℝ)) 2 ≤ 2 := min_le_right _ 2
        rw [truncErratumEx1BDP_lam, ite_eq_right (by omega : ¬ k.1.1 - 1 < 0),
          truncErratumEx1BDP_mu, ite_eq_left hkpos]
        by_cases hright : k.1.1 < 150
        · rw [ite_eq_left ⟨by omega, hright⟩,
            ite_eq_left (by omega : -150 < k.1.1 - 1 ∧ k.1.1 - 1 ≤ 150),
            truncErratumEx1BDP_lam, ite_eq_right (by omega : ¬ k.1.1 < 0),
            truncErratumEx1BDP_mu, ite_eq_left (by omega : 0 < k.1.1 - 1)]
          push_cast at hk_min2 ⊢
          linarith
        · rw [ite_eq_right (by omega : ¬ (-150 ≤ k.1.1 ∧ k.1.1 < 150)),
            ite_eq_left (by omega : -150 < k.1.1 - 1 ∧ k.1.1 - 1 ≤ 150),
            truncErratumEx1BDP_mu, ite_eq_left (by omega : 0 < k.1.1 - 1)]
          push_cast at hk_min2 ⊢
          linarith
  have hex1_le : betaStarStar (truncBDP truncErratumEx1BDP (-150) 150) dEx1 t ≤ -9 / 2 := by
    let k₁₅₁ : IntNonzero := ⟨151, by decide⟩
    have hbdd_151 : BddBelow (Set.range
        (betaStarStarTerm (truncBDP truncErratumEx1BDP (-150) 150) dEx1 t)) := by
      let S : Finset IntNonzero := (Finset.Icc (-151 : ℤ) 151).subtype (· ≠ 0)
      refine ((S.image (betaStarStarTerm (truncBDP truncErratumEx1BDP (-150) 150)
          dEx1 t)).finite_toSet.insert 0).bddBelow.mono ?_
      rintro _ ⟨k, rfl⟩
      by_cases hk : k ∈ S
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))
      · left
        rw [Finset.mem_subtype, Finset.mem_Icc, not_and_or, not_le, not_le] at hk
        rcases hk with hklt | hkgt
        · rw [betaStarStarTerm_lt_negOne _ _ _ (by omega),
            truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
        · rw [betaStarStarTerm_gt_posOne _ _ _ (by omega),
            truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
          ring
    have hle := betaStarStar_le (truncBDP truncErratumEx1BDP (-150) 150) dEx1 t hbdd_151 k₁₅₁
    have heq_151 : betaStarStarTerm (truncBDP truncErratumEx1BDP (-150) 150) dEx1 t k₁₅₁ =
        -9 / 2 := by
      rw [betaStarStarTerm_gt_posOne _ _ _ (by decide : 1 < k₁₅₁.1)]
      have hrat : dEx1 ⟨k₁₅₁.1 - 1, by dsimp [k₁₅₁]; decide⟩ / dEx1 k₁₅₁ = 3 / 4 :=
        ex1DStar_ratio_pos_down (k := k₁₅₁) (by decide)
      rw [hrat]
      dsimp only [k₁₅₁]
      rw [show (151 : ℤ) - 1 = 150 by decide,
        truncBDP_lam, truncBDP_mu, truncBDP_lam, truncBDP_mu,
        ite_eq_right (by decide : ¬ ((-150 : ℤ) ≤ 150 ∧ (150 : ℤ) < 150)),
        ite_eq_right (by decide : ¬ ((-150 : ℤ) < 151 ∧ (151 : ℤ) ≤ 150)),
        ite_eq_right (by decide : ¬ ((-150 : ℤ) ≤ 151 ∧ (151 : ℤ) < 150)),
        ite_eq_left (by decide : (-150 : ℤ) < 150 ∧ (150 : ℤ) ≤ 150),
        truncErratumEx1BDP_mu, ite_eq_left (by decide : (0 : ℤ) < 150)]
      norm_num
    exact hle.trans_eq heq_151
  exact ⟨hbdd, heq_k₂, hlt_k₂, hinf_lt, hex1_ge, hex1_le⟩

private lemma ex1_weightedTailSum_delta1_delta2 (d : IntNonzero → ℝ) (hd_pos : ∀ k, 0 < d k) :
    let p₁ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (1 : ℤ) 1
    let p₂ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (2 : ℤ) 1
    ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| =
      d ⟨2, by decide⟩ := by
  intro p₁ p₂
  let k₂ : IntNonzero := ⟨2, by decide⟩
  rw [tsum_eq_single k₂]
  · rw [weightedTailSum_apply, tailSumEntry_of_pos _ (by dsimp [k₂]; decide)]
    have hts : (∑' n : ℕ, reducedVecCLM (p₁ - p₂) ⟨k₂.1 + n, by dsimp [k₂]; omega⟩) = -1 := by
      rw [tsum_eq_single (0 : ℕ)]
      · dsimp only [k₂, p₁, p₂]
        rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply,
          show (⟨(2 : ℤ) + (0 : ℕ), by decide⟩ : IntNonzero).1 = 2 by decide,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 (by decide),
          lp.single_apply_self]
        norm_num
      · intro n hn
        dsimp only [k₂, p₁, p₂]
        have hne1 : (⟨2 + (n : ℤ), by omega⟩ : IntNonzero).1 ≠ 1 := by dsimp; omega
        have hne2 : (⟨2 + (n : ℤ), by omega⟩ : IntNonzero).1 ≠ 2 := by dsimp; omega
        rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hne1,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hne2, sub_zero]
    rw [hts, mul_neg_one, abs_neg, abs_of_pos (hd_pos k₂)]
  · intro k hk
    rw [weightedTailSum_apply, abs_mul, abs_of_pos (hd_pos k)]
    have hzero : tailSumEntry (reducedVecCLM (p₁ - p₂)) k = 0 := by
      by_cases hkpos : 1 ≤ k.1
      · rw [tailSumEntry_of_pos _ hkpos]
        by_cases hk1 : k.1 = 1
        · rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun n hn ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
            have hne1 : (⟨k.1 + (n : ℤ), by omega⟩ : IntNonzero).1 ≠ 1 := by dsimp; omega
            have hne2 : (⟨k.1 + (n : ℤ), by omega⟩ : IntNonzero).1 ≠ 2 := by dsimp; omega
            dsimp only [p₁, p₂]
            rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply,
              lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hne1,
              lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hne2, sub_zero]]
          rw [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
          dsimp only [p₁, p₂]
          simp_rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply]
          rw [lp.single_apply, lp.single_apply, lp.single_apply, lp.single_apply,
            Pi.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
          simp [hk1]
        · have hk_ge3 : 3 ≤ k.1 := by
            have hk2 : k.1 ≠ 2 := fun h ↦ hk (Subtype.ext h)
            omega
          refine (tsum_congr fun n ↦ ?_).trans tsum_zero
          have hne1 : (⟨k.1 + (n : ℤ), by omega⟩ : IntNonzero).1 ≠ 1 := by dsimp; omega
          have hne2 : (⟨k.1 + (n : ℤ), by omega⟩ : IntNonzero).1 ≠ 2 := by dsimp; omega
          dsimp only [p₁, p₂]
          rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply,
            lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hne1,
            lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hne2, sub_zero]
      · rw [tailSumEntry_of_neg _ (by have := k.2; omega), neg_eq_zero]
        refine (tsum_congr fun n ↦ ?_).trans tsum_zero
        have hne1 : (⟨k.1 - (n : ℤ), by have := k.2; omega⟩ : IntNonzero).1 ≠ 1 := by
          have := k.2; dsimp; omega
        have hne2 : (⟨k.1 - (n : ℤ), by have := k.2; omega⟩ : IntNonzero).1 ≠ 2 := by
          have := k.2; dsimp; omega
        dsimp only [p₁, p₂]
        rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hne1,
          lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hne2, sub_zero]
    rw [hzero, abs_zero, mul_zero]

/-- **Erratum check (`srzk_2021_10_15.tex:1212`)**: for `p₁ = e₁`, `p₂ = e₂`, and `d ≡ 1`
(so `d₀ := min (d negOne) (d posOne) = 1` and `∀ k, d₀ ≤ d k`), both the intermediate
inequality `∑_{k ≠ 0} (weightPrefixSum d k / d₀) |p₁ k - p₂ k| ≤ (1/d₀) ‖D(z₁ - z₂)‖₁` (`3 ≤ 1`)
and the bound `‖p₁ - p₂‖₁ ≤ (1/d₀) ‖D(z₁ - z₂)‖₁` (`2 ≤ 1`) fail. -/
theorem theorem2_intermediate_inequality_erratum :
    let p₁ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (1 : ℤ) 1
    let p₂ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (2 : ℤ) 1
    let d : IntNonzero → ℝ := fun _ ↦ 1
    let d₀ : ℝ := min (d negOne) (d posOne)
    IsProbVec p₁ ∧ IsProbVec p₂ ∧ d₀ = 1 ∧ (∀ k, d₀ ≤ d k) ∧
      ‖p₁ - p₂‖ = 2 ∧
      (∑' k : IntNonzero, (weightPrefixSum d k / d₀) * |p₁ k.1 - p₂ k.1|) = 3 ∧
      (1 / d₀) * ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| = 1 ∧
      ((1 / d₀) * ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| <
        ‖p₁ - p₂‖) ∧
      ((1 / d₀) * ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| <
        ∑' k : IntNonzero, (weightPrefixSum d k / d₀) * |p₁ k.1 - p₂ k.1|) := by
  intro p₁ p₂ d d₀
  have hd₀ : d₀ = 1 := by simp [d₀, d]
  have hnorm : ‖p₁ - p₂‖ = 2 := by
    rw [lpOne_norm_eq_tsum, tsum_eq_sum (s := ({1, 2} : Finset ℤ)) fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      dsimp only [p₁, p₂]
      rw [lp.coeFn_sub, Pi.sub_apply,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hi.1,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hi.2, sub_zero, abs_zero]]
    rw [Finset.sum_pair (by decide : (1 : ℤ) ≠ 2)]
    dsimp only [p₁, p₂]
    simp_rw [lp.coeFn_sub, Pi.sub_apply]
    rw [lp.single_apply_self, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 (by decide),
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 (by decide)]
    norm_num
  let k₂ : IntNonzero := ⟨2, by decide⟩
  have hmid : (∑' k : IntNonzero, (weightPrefixSum d k / d₀) * |p₁ k.1 - p₂ k.1|) = 3 := by
    rw [tsum_eq_sum (s := ({posOne, k₂} : Finset IntNonzero)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk1 : k.1 ≠ 1 := fun h ↦ hk.1 (Subtype.ext (h.trans posOne_val.symm))
      have hk2 : k.1 ≠ 2 := fun h ↦ hk.2 (Subtype.ext h)
      dsimp only [p₁, p₂]
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hk1,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hk2,
        sub_zero, abs_zero, mul_zero]]
    rw [Finset.sum_pair (by
      intro h; have hv := congrArg Subtype.val h; rw [posOne_val] at hv; simp [k₂] at hv)]
    have hw1 : weightPrefixSum d posOne = 1 := weightPrefixSum_posOne d
    have hw2 : weightPrefixSum d k₂ = 2 := by
      rw [weightPrefixSum_pos d (by dsimp [k₂]; decide)]
      dsimp [k₂, d]
      rw [show Finset.Icc (1 : ℤ) 2 = {1, 2} by decide, Finset.sum_pair (by decide)]
      norm_num
    rw [hw1, hw2, hd₀]
    dsimp only [p₁, p₂]
    rw [posOne_val, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 (by decide),
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 (by decide),
      lp.single_apply_self]
    norm_num
  have hrhs : (1 / d₀) * ∑' k : IntNonzero,
      |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| = 1 := by
    rw [ex1_weightedTailSum_delta1_delta2 d (fun _ ↦ zero_lt_one), hd₀]
    norm_num [d]
  refine ⟨isProbVec_single 1, isProbVec_single 2, hd₀, fun k ↦ by rw [hd₀],
    hnorm, hmid, hrhs, by linarith, by linarith⟩

/-- Infimum average prefix weight
`W = inf_{k ≥ 1} min ((∑_{j=-k}^{-1} d_j) / k, (∑_{j=1}^k d_j) / k)` from
`srzk_2021_10_15.tex:1225-1228`. -/
noncomputable def meanWeightInf (d : IntNonzero → ℝ) : ℝ :=
  ⨅ k : ℕ+,
    min (weightPrefixSum d ⟨-(k : ℤ), Int.neg_ne_zero.mpr (Nat.cast_ne_zero.mpr k.ne_zero)⟩ /
        (k : ℝ))
      (weightPrefixSum d ⟨(k : ℤ), Nat.cast_ne_zero.mpr k.ne_zero⟩ / (k : ℝ))

/-- Definitional unfolding of `meanWeightInf`. -/
theorem meanWeightInf_def (d : IntNonzero → ℝ) :
    meanWeightInf d =
      ⨅ k : ℕ+,
        min (weightPrefixSum d ⟨-(k : ℤ), Int.neg_ne_zero.mpr (Nat.cast_ne_zero.mpr k.ne_zero)⟩ /
            (k : ℝ))
          (weightPrefixSum d ⟨(k : ℤ), Nat.cast_ne_zero.mpr k.ne_zero⟩ / (k : ℝ)) := by rfl

private lemma meanWeightInf_const_one : meanWeightInf (fun _ ↦ 1) = 1 := by
  let d : IntNonzero → ℝ := fun _ ↦ 1
  have hterm : ∀ k : ℕ+,
      min (weightPrefixSum d ⟨-(k : ℤ), Int.neg_ne_zero.mpr (Nat.cast_ne_zero.mpr k.ne_zero)⟩ /
          (k : ℝ))
        (weightPrefixSum d ⟨(k : ℤ), Nat.cast_ne_zero.mpr k.ne_zero⟩ / (k : ℝ)) = 1 :=
      fun k ↦ by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    have hneg :
        weightPrefixSum d ⟨-(k : ℤ), Int.neg_ne_zero.mpr (Nat.cast_ne_zero.mpr k.ne_zero)⟩ =
          (k : ℝ) := by
      rw [weightPrefixSum_neg d (neg_lt_zero.mpr (Nat.cast_pos.mpr k.pos))]
      have heq : (∑ j ∈ Finset.Icc (-(k : ℤ)) (-1), if hj : j = 0 then (0 : ℝ) else 1) =
          ∑ _ ∈ Finset.Icc (-(k : ℤ)) (-1), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact dite_eq_right (by omega)
      rw [heq, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one,
        show (-1 : ℤ) + 1 - -(k : ℤ) = (k : ℕ) by ring, Int.toNat_natCast]
    have hpos : weightPrefixSum d ⟨(k : ℤ), Nat.cast_ne_zero.mpr k.ne_zero⟩ = (k : ℝ) := by
      rw [weightPrefixSum_pos d (Nat.one_le_cast.mpr k.pos)]
      have heq : (∑ j ∈ Finset.Icc (1 : ℤ) (k : ℤ), if hj : j = 0 then (0 : ℝ) else 1) =
          ∑ _ ∈ Finset.Icc (1 : ℤ) (k : ℤ), (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.mem_Icc] at hj
          exact dite_eq_right (by omega)
      rw [heq, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one,
        show (k : ℤ) + 1 - 1 = (k : ℕ) by ring, Int.toNat_natCast]
    rw [hneg, hpos, div_self hk_pos.ne', min_self]
  rw [meanWeightInf_def]
  exact (congrArg iInf (funext hterm)).trans ciInf_const

/-- **Erratum check (`srzk_2021_10_15.tex:1259`)**: for `p₁ = e₁`, `p₂ = e₂`, and `d ≡ 1`
(so `W := meanWeightInf d = 1`), both the intermediate inequality
`∑_{k ≠ 0} (weightPrefixSum d k / W) |p₁ k - p₂ k| ≤ (1 / W) ‖D(z₁ - z₂)‖₁` and the claimed
mean truncation bound `∑_{k ≠ 0} |k| |p₁ k - p₂ k| ≤ (1 / W) ‖D(z₁ - z₂)‖₁` fail (`3 > 1`). -/
theorem mean_truncation_intermediate_erratum :
    let p₁ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (1 : ℤ) 1
    let p₂ : lp (fun _ : ℤ ↦ ℝ) 1 := lp.single 1 (2 : ℤ) 1
    let d : IntNonzero → ℝ := fun _ ↦ 1
    let W : ℝ := meanWeightInf d
    IsProbVec p₁ ∧ IsProbVec p₂ ∧ W = 1 ∧
      (∑' k : IntNonzero, |(k.1 : ℝ)| * |p₁ k.1 - p₂ k.1|) = 3 ∧
      (∑' k : IntNonzero, (weightPrefixSum d k / W) * |p₁ k.1 - p₂ k.1|) = 3 ∧
      (1 / W) * ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| = 1 ∧
      ((1 / W) * ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| <
        ∑' k : IntNonzero, |(k.1 : ℝ)| * |p₁ k.1 - p₂ k.1|) ∧
      ((1 / W) * ∑' k : IntNonzero, |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| <
        ∑' k : IntNonzero, (weightPrefixSum d k / W) * |p₁ k.1 - p₂ k.1|) := by
  intro p₁ p₂ d W
  have hW : W = 1 := meanWeightInf_const_one
  have herr := theorem2_intermediate_inequality_erratum
  let k₂ : IntNonzero := ⟨2, by decide⟩
  have hmean : (∑' k : IntNonzero, |(k.1 : ℝ)| * |p₁ k.1 - p₂ k.1|) = 3 := by
    rw [tsum_eq_sum (s := ({posOne, k₂} : Finset IntNonzero)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk1 : k.1 ≠ 1 := fun h ↦ hk.1 (Subtype.ext (h.trans posOne_val.symm))
      have hk2 : k.1 ≠ 2 := fun h ↦ hk.2 (Subtype.ext h)
      dsimp only [p₁, p₂]
      rw [lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 hk1,
        lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 hk2,
        sub_zero, abs_zero, mul_zero]]
    rw [Finset.sum_pair (by
      intro h; have hv := congrArg Subtype.val h; rw [posOne_val] at hv; simp [k₂] at hv)]
    dsimp only [p₁, p₂]
    rw [posOne_val, lp.single_apply_self,
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (2 : ℤ) 1 (by decide),
      lp.single_apply_ne (E := fun _ : ℤ ↦ ℝ) 1 (1 : ℤ) 1 (by decide),
      lp.single_apply_self]
    norm_num [k₂]
  have hmid : (∑' k : IntNonzero, (weightPrefixSum d k / W) * |p₁ k.1 - p₂ k.1|) = 3 := by
    have h := herr.2.2.2.2.2.1
    dsimp only at h
    rw [herr.2.2.1] at h
    rwa [hW]
  have hrhs : (1 / W) * ∑' k : IntNonzero,
      |weightedTailSum d (reducedVecCLM (p₁ - p₂)) k| = 1 := by
    have h := herr.2.2.2.2.2.2.1
    dsimp only at h
    rw [herr.2.2.1] at h
    rwa [hW]
  refine ⟨isProbVec_single 1, isProbVec_single 2, hW, hmean, hmid, hrhs,
    by linarith, by linarith⟩

private lemma summable_inv_sq_add_one :
    Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
  have h2 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  exact ((_root_.summable_nat_add_iff 1).2 h2).congr fun n ↦ by push_cast; rfl

/-- **Erratum check (`srzk_2021_10_15.tex:1225-1260`)**: taking `d ≡ 1` gives
`meanWeightInf d = 1 > 0` (`W > 0`), yet there exist genuine probability distributions
`p, p* ∈ ℓ¹(ℤ)` with `∑' k ≠ 0, |weightedTailSum d (reducedVecCLM (p - p*)) k| = 1 < ∞` while
`∑' k ≠ 0, |k| |p k - p* k|` diverges (`¬ Summable`). -/
theorem mean_truncation_d_const_divergence_erratum :
    let d : IntNonzero → ℝ := fun _ ↦ 1
    ∃ p pStar : lp (fun _ : ℤ ↦ ℝ) 1,
      IsProbVec p ∧ IsProbVec pStar ∧
      0 < meanWeightInf d ∧ meanWeightInf d = 1 ∧
      Summable (fun k : IntNonzero ↦
        |weightedTailSum d (reducedVecCLM (p - pStar)) k|) ∧
      ∑' k : IntNonzero,
        |weightedTailSum d (reducedVecCLM (p - pStar)) k| = 1 ∧
      ¬ Summable (fun k : IntNonzero ↦ |(k.1 : ℝ)| * |p k.1 - pStar k.1|) := by
  intro d
  let S : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2
  have hS_ge1 : 1 ≤ S := by
    have h0 : (1 : ℝ) = 1 / (((0 : ℕ) : ℝ) + 1) ^ 2 := by norm_num
    exact h0.trans_le (summable_inv_sq_add_one.le_tsum 0 fun _ _ ↦ by positivity)
  have hS_pos : 0 < S := zero_lt_one.trans_le hS_ge1
  let a : ℕ → ℝ := fun n ↦ S⁻¹ * (1 / ((n : ℝ) + 1) ^ 2)
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by dsimp [a]; positivity
  have ha_sum : Summable a := summable_inv_sq_add_one.mul_left S⁻¹
  have ha_tsum : ∑' n : ℕ, a n = 1 := by
    dsimp only [a]; rw [tsum_mul_left, inv_mul_cancel₀ hS_pos.ne']
  let fEven : ℕ → IntNonzero := fun n ↦ ⟨2 * (n + 1 : ℤ), by omega⟩
  let fOdd : ℕ → IntNonzero := fun n ↦ ⟨2 * (n : ℤ) + 1, by omega⟩
  have hfEven_inj : Function.Injective (fun n : ℕ ↦ (fEven n).1) := fun _ _ h ↦ by
    dsimp [fEven] at h; omega
  have hfOdd_inj : Function.Injective (fun n : ℕ ↦ (fOdd n).1) := fun _ _ h ↦ by
    dsimp [fOdd] at h; omega
  let pFun : ℤ → ℝ := fun i ↦ if _ : 0 < i ∧ i % 2 = 0 then a (i.toNat / 2 - 1) else 0
  let pStarFun : ℤ → ℝ := fun i ↦ if _ : 0 < i ∧ i % 2 = 1 then a ((i.toNat - 1) / 2) else 0
  have hpFun_even : ∀ n : ℕ, pFun (fEven n).1 = a n := fun n ↦ by
    have hcond : 0 < (fEven n).1 ∧ (fEven n).1 % 2 = 0 := by dsimp [fEven]; omega
    dsimp only [pFun]
    rw [dite_eq_left hcond, show (fEven n).1.toNat / 2 - 1 = n by dsimp [fEven]; omega]
  have hpStarFun_odd : ∀ n : ℕ, pStarFun (fOdd n).1 = a n := fun n ↦ by
    have hcond : 0 < (fOdd n).1 ∧ (fOdd n).1 % 2 = 1 := by dsimp [fOdd]; omega
    dsimp only [pStarFun]
    rw [dite_eq_left hcond, show ((fOdd n).1.toNat - 1) / 2 = n by dsimp [fOdd]; omega]
  have hpFun_supp : Function.support pFun ⊆ Set.range (fun n : ℕ ↦ (fEven n).1) := by
    intro i hi
    by_contra hnot
    apply hi
    dsimp only [pFun]
    exact dite_eq_right fun ⟨hpos, hmod⟩ ↦ hnot ⟨i.toNat / 2 - 1, by dsimp [fEven]; omega⟩
  have hpStarFun_supp : Function.support pStarFun ⊆ Set.range (fun n : ℕ ↦ (fOdd n).1) := by
    intro i hi
    by_contra hnot
    apply hi
    dsimp only [pStarFun]
    exact dite_eq_right fun ⟨hpos, hmod⟩ ↦ hnot ⟨(i.toNat - 1) / 2, by dsimp [fOdd]; omega⟩
  have hpFun_sum : Summable pFun :=
    (hfEven_inj.summable_iff (Function.support_subset_iff'.mp hpFun_supp)).mp
      (ha_sum.congr fun n ↦ (hpFun_even n).symm)
  have hpStarFun_sum : Summable pStarFun :=
    (hfOdd_inj.summable_iff (Function.support_subset_iff'.mp hpStarFun_supp)).mp
      (ha_sum.congr fun n ↦ (hpStarFun_odd n).symm)
  have hpFun_nn : ∀ i : ℤ, 0 ≤ pFun i := fun i ↦ by
    dsimp only [pFun]; split_ifs; exacts [ha_nn _, le_rfl]
  have hpStarFun_nn : ∀ i : ℤ, 0 ≤ pStarFun i := fun i ↦ by
    dsimp only [pStarFun]; split_ifs; exacts [ha_nn _, le_rfl]
  have hp_mem : Memℓp pFun 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    exact hpFun_sum.congr fun i ↦ (abs_of_nonneg (hpFun_nn i)).symm
  have hpStar_mem : Memℓp pStarFun 1 := by
    refine memℓp_gen ?_
    simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
    exact hpStarFun_sum.congr fun i ↦ (abs_of_nonneg (hpStarFun_nn i)).symm
  let p : lp (fun _ : ℤ ↦ ℝ) 1 := ⟨pFun, hp_mem⟩
  let pStar : lp (fun _ : ℤ ↦ ℝ) 1 := ⟨pStarFun, hpStar_mem⟩
  have hp_prob : IsProbVec p := by
    rw [isProbVec_iff]
    refine ⟨hpFun_nn, ?_⟩
    change ∑' i : ℤ, pFun i = 1
    rw [← hfEven_inj.tsum_eq hpFun_supp]
    exact (tsum_congr hpFun_even).trans ha_tsum
  have hpStar_prob : IsProbVec pStar := by
    rw [isProbVec_iff]
    refine ⟨hpStarFun_nn, ?_⟩
    change ∑' i : ℤ, pStarFun i = 1
    rw [← hfOdd_inj.tsum_eq hpStarFun_supp]
    exact (tsum_congr hpStarFun_odd).trans ha_tsum
  have hW : meanWeightInf d = 1 := meanWeightInf_const_one
  let z : IntNonzero → ℝ := reducedVecCLM (p - pStar)
  have hz_tail : ∀ k : IntNonzero,
      weightedTailSum d z k = if 1 ≤ k.1 ∧ k.1 % 2 = 0 then a (k.1.toNat / 2 - 1) else 0 := by
    intro k
    rw [weightedTailSum_apply, show d k = 1 from rfl, one_mul]
    by_cases hkpos : 1 ≤ k.1
    · rw [tailSumEntry_of_pos z hkpos]
      have hp_k : Summable fun m : ℕ ↦ p (k.1 + m) :=
        hpFun_sum.comp_injective fun _ _ h ↦ by omega
      have hps_k : Summable fun m : ℕ ↦ pStar (k.1 + m) :=
        hpStarFun_sum.comp_injective fun _ _ h ↦ by omega
      have hsplit : (∑' m : ℕ, z ⟨k.1 + m, by omega⟩) =
          (∑' m : ℕ, p (k.1 + m)) - ∑' m : ℕ, pStar (k.1 + m) := by
        have heq : (fun m : ℕ ↦ z ⟨k.1 + m, by omega⟩) =
            fun m : ℕ ↦ p (k.1 + m) - pStar (k.1 + m) := by
          ext m; dsimp [z]; rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply]
        rw [heq, hp_k.tsum_sub hps_k]
      rw [hsplit]
      by_cases hmod : k.1 % 2 = 0
      · rw [ite_eq_left ⟨hkpos, hmod⟩]
        let n : ℕ := k.1.toNat / 2 - 1
        have hk_eq : k.1 = 2 * ((n : ℤ) + 1) := by dsimp [n]; omega
        let gE : ℕ → ℕ := fun r ↦ 2 * r
        let gO : ℕ → ℕ := fun r ↦ 2 * r + 1
        have hgE_inj : Function.Injective gE := fun _ _ h ↦ by dsimp [gE] at h; omega
        have hgO_inj : Function.Injective gO := fun _ _ h ↦ by dsimp [gO] at h; omega
        have hgE_supp : Function.support (fun m : ℕ ↦ p (k.1 + m)) ⊆ Set.range gE := by
          intro m hm
          by_contra hnot
          apply hm
          change pFun (k.1 + m) = 0
          dsimp only [pFun]
          exact dite_eq_right fun ⟨_, hm2⟩ ↦ hnot ⟨m / 2, by dsimp [gE]; omega⟩
        have hgO_supp : Function.support (fun m : ℕ ↦ pStar (k.1 + m)) ⊆ Set.range gO := by
          intro m hm
          by_contra hnot
          apply hm
          change pStarFun (k.1 + m) = 0
          dsimp only [pStarFun]
          exact dite_eq_right fun ⟨_, hm2⟩ ↦ hnot ⟨m / 2, by dsimp [gO]; omega⟩
        have hp_ts : (∑' m : ℕ, p (k.1 + m)) = ∑' r : ℕ, a (n + r) := by
          rw [← hgE_inj.tsum_eq hgE_supp]
          refine tsum_congr fun r ↦ ?_
          change pFun (k.1 + gE r) = a (n + r)
          rw [show k.1 + (gE r : ℤ) = (fEven (n + r)).1 by dsimp [fEven, gE]; omega]
          exact hpFun_even (n + r)
        have hps_ts : (∑' m : ℕ, pStar (k.1 + m)) = ∑' r : ℕ, a (n + 1 + r) := by
          rw [← hgO_inj.tsum_eq hgO_supp]
          refine tsum_congr fun r ↦ ?_
          change pStarFun (k.1 + gO r) = a (n + 1 + r)
          rw [show k.1 + (gO r : ℤ) = (fOdd (n + 1 + r)).1 by dsimp [fOdd, gO]; omega]
          exact hpStarFun_odd (n + 1 + r)
        have ha_shift : (∑' r : ℕ, a (n + r)) = a n + ∑' r : ℕ, a (n + 1 + r) := by
          have h := (ha_sum.comp_injective (add_right_injective n)).tsum_eq_zero_add
          simpa [add_assoc, add_comm, add_left_comm] using h
        rw [hp_ts, hps_ts, ha_shift, add_sub_cancel_right]
      · rw [ite_eq_right (fun h ↦ hmod h.2)]
        let n : ℕ := (k.1.toNat - 1) / 2
        have hk_eq : k.1 = 2 * (n : ℤ) + 1 := by dsimp [n]; omega
        let gE : ℕ → ℕ := fun r ↦ 2 * r + 1
        let gO : ℕ → ℕ := fun r ↦ 2 * r
        have hgE_inj : Function.Injective gE := fun _ _ h ↦ by dsimp [gE] at h; omega
        have hgO_inj : Function.Injective gO := fun _ _ h ↦ by dsimp [gO] at h; omega
        have hgE_supp : Function.support (fun m : ℕ ↦ p (k.1 + m)) ⊆ Set.range gE := by
          intro m hm
          by_contra hnot
          apply hm
          change pFun (k.1 + m) = 0
          dsimp only [pFun]
          exact dite_eq_right fun ⟨_, hm2⟩ ↦ hnot ⟨m / 2, by dsimp [gE]; omega⟩
        have hgO_supp : Function.support (fun m : ℕ ↦ pStar (k.1 + m)) ⊆ Set.range gO := by
          intro m hm
          by_contra hnot
          apply hm
          change pStarFun (k.1 + m) = 0
          dsimp only [pStarFun]
          exact dite_eq_right fun ⟨_, hm2⟩ ↦ hnot ⟨m / 2, by dsimp [gO]; omega⟩
        have hp_ts : (∑' m : ℕ, p (k.1 + m)) = ∑' r : ℕ, a (n + r) := by
          rw [← hgE_inj.tsum_eq hgE_supp]
          refine tsum_congr fun r ↦ ?_
          change pFun (k.1 + gE r) = a (n + r)
          rw [show k.1 + (gE r : ℤ) = (fEven (n + r)).1 by dsimp [fEven, gE]; omega]
          exact hpFun_even (n + r)
        have hps_ts : (∑' m : ℕ, pStar (k.1 + m)) = ∑' r : ℕ, a (n + r) := by
          rw [← hgO_inj.tsum_eq hgO_supp]
          refine tsum_congr fun r ↦ ?_
          change pStarFun (k.1 + gO r) = a (n + r)
          rw [show k.1 + (gO r : ℤ) = (fOdd (n + r)).1 by dsimp [fOdd, gO]; omega]
          exact hpStarFun_odd (n + r)
        rw [hp_ts, hps_ts, sub_self]
    · rw [tailSumEntry_of_neg z (by have := k.2; omega), ite_eq_right (fun h ↦ hkpos h.1),
        neg_eq_zero]
      refine (tsum_congr fun m ↦ ?_).trans tsum_zero
      have hlt : k.1 - (m : ℤ) < 0 := by have := k.2; omega
      dsimp only [z]
      rw [reducedVecCLM_apply, lp.coeFn_sub, Pi.sub_apply]
      change pFun (k.1 - m) - pStarFun (k.1 - m) = 0
      dsimp only [pFun, pStarFun]
      rw [dite_eq_right (fun h ↦ hlt.not_gt h.1),
        dite_eq_right (fun h ↦ hlt.not_gt h.1), sub_zero]
  have hfEven_nz_inj : Function.Injective fEven := fun a b h ↦ hfEven_inj (congrArg Subtype.val h)
  have hw_supp : Function.support (fun k : IntNonzero ↦ |weightedTailSum d z k|) ⊆
      Set.range fEven := by
    intro k hk
    by_contra hnot
    apply hk
    dsimp only
    rw [hz_tail k]
    by_cases hcond : 1 ≤ k.1 ∧ k.1 % 2 = 0
    · exfalso; exact hnot ⟨k.1.toNat / 2 - 1, Subtype.ext (by dsimp [fEven]; omega)⟩
    · rw [ite_eq_right hcond, abs_zero]
  have hw_even : ∀ n : ℕ, |weightedTailSum d z (fEven n)| = a n := fun n ↦ by
    rw [hz_tail (fEven n), ite_eq_left (by dsimp [fEven]; omega),
      show (fEven n).1.toNat / 2 - 1 = n by dsimp [fEven]; omega, abs_of_nonneg (ha_nn n)]
  have hw_sum : Summable fun k : IntNonzero ↦ |weightedTailSum d z k| :=
    (hfEven_nz_inj.summable_iff (Function.support_subset_iff'.mp hw_supp)).mp
      (ha_sum.congr fun n ↦ (hw_even n).symm)
  have hw_tsum : (∑' k : IntNonzero, |weightedTailSum d z k|) = 1 := by
    rw [← hfEven_nz_inj.tsum_eq hw_supp]
    exact (tsum_congr hw_even).trans ha_tsum
  have hdiv : ¬ Summable (fun k : IntNonzero ↦ |(k.1 : ℝ)| * |p k.1 - pStar k.1|) := by
    intro hsum
    have hcomp : Summable fun n : ℕ ↦
        |((fEven n).1 : ℝ)| * |p (fEven n).1 - pStar (fEven n).1| :=
      hsum.comp_injective hfEven_nz_inj
    have hmul : ∀ n : ℕ,
        |((fEven n).1 : ℝ)| * |p (fEven n).1 - pStar (fEven n).1| =
          (2 * S⁻¹) * (1 / ((n : ℝ) + 1)) := fun n ↦ by
      have hp_eq : p (fEven n).1 = a n := hpFun_even n
      have hps_eq : pStar (fEven n).1 = 0 := by
        change pStarFun (fEven n).1 = 0
        dsimp only [pStarFun]
        exact dite_eq_right (fun ⟨_, hmod⟩ ↦ by dsimp [fEven] at hmod; omega)
      have hev : (fEven n).1 = (2 * (n + 1 : ℤ)) := rfl
      rw [hp_eq, hps_eq, sub_zero, abs_of_nonneg (ha_nn n), hev]
      push_cast
      rw [abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) * ((n : ℝ) + 1))]
      dsimp only [a]
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hhar : Summable fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      have h2s := (hcomp.congr hmul).mul_left (S / 2)
      refine h2s.congr fun n ↦ ?_
      field_simp [hS_pos.ne']
    have hnat : Summable fun n : ℕ ↦ 1 / (n : ℝ) :=
      (_root_.summable_nat_add_iff 1).1 (hhar.congr fun n ↦ by push_cast; rfl)
    exact Real.not_summable_one_div_natCast hnat
  exact ⟨p, pStar, hp_prob, hpStar_prob, by linarith, hW, hw_sum, hw_tsum, hdiv⟩

end TruncationErrata

end Papers.arxiv_2110_02191
