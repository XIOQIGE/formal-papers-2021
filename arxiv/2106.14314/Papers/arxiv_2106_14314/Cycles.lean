module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Tillquist, Rafael M. Frongillo,
   and Manuel E. Lladser, "Truncated Metric Dimension for Finite Graphs", arXiv:2106.14314 (v1),
   https://arxiv.org/abs/2106.14314. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14314.CycleLowerBound

/-!
# Truncated Metric Dimension of Cycles

This module formalizes Corollary 3.2 of Richard C. Tillquist, Rafael M. Frongillo, and Manuel E.
Lladser, *Truncated Metric Dimension for Finite Graphs* (`arXiv:2106.14314v1`), building on the
cycle distance formulas in `Papers.arxiv_2106_14314.CycleDist` and the cyclic-gap lower bound
in `Papers.arxiv_2106_14314.CycleLowerBound`:

* **Truncated metric dimension of cycles
  (`Papers.arxiv_2106_14314.truncatedMetricDim_cycleGraph`)**: for $n > 2$ and $k > 0$,
  $\beta_k(C_n) = 2$ if $n \le 3k + 3$, and $\beta_k(C_n) = \beta_k(P_n)$ otherwise.

## Main declarations

* `Papers.arxiv_2106_14314.truncatedMetricDim_cycleGraph`.

## Source correspondence

* `arxiv.tex` (`arXiv:2106.14314v1`):
  * Corollary 3.2 (``):
    `Papers.arxiv_2106_14314.truncatedMetricDim_cycleGraph`.

## Formalization Notes

None (the subscript $\beta_i(C_n)$ in the display of Corollary 3.2 is a typographical slip for
$\beta_k(C_n)$).
-/

public section

namespace Papers.arxiv_2106_14314

open SimpleGraph

/-! ### Upper Bounds for $C_n$ -/

private lemma truncatedMetricDim_cycleGraph_le_two {n k : ℕ} (hn : 3 ≤ n) (hn_le : n ≤ 3 * k + 3)
    (hk : 0 < k) : truncatedMetricDim (cycleGraph n) k ≤ 2 := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  let v_val : ℕ := min (k + 1) ((n - 1) / 2)
  have hv_lt : v_val < n := by omega
  let r0 : Fin n := ⟨0, by omega⟩
  let rv : Fin n := ⟨v_val, hv_lt⟩
  let R : Finset (Fin n) := {r0, rv}
  refine (truncatedMetricDim_le_of_isTruncatedResolving (R := R) ?_).trans Finset.card_le_two
  rw [isTruncatedResolving_iff_dist hconn]
  refine ⟨⟨r0, by simp [R]⟩, fun x y heq ↦ ?_⟩
  have h0_eq : (⟨0, by omega⟩ : Fin n) = r0 := rfl
  have hv_eq : (⟨v_val, hv_lt⟩ : Fin n) = rv := rfl
  have h0x : (cycleGraph n).dist x r0 = min x.val (n - x.val) := by
    rw [← h0_eq, cycle_dist_eq_min_arc hn x 0 (by omega)]
    by_cases hx0 : x.val = 0
    · simp [hx0]
    · have hnot : ¬ x.val ≤ 0 := by omega
      simp [hnot]
  have h0y : (cycleGraph n).dist y r0 = min y.val (n - y.val) := by
    rw [← h0_eq, cycle_dist_eq_min_arc hn y 0 (by omega)]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · have hnot : ¬ y.val ≤ 0 := by omega
      simp [hnot]
  have h0 : min (min x.val (n - x.val)) (k + 1) = min (min y.val (n - y.val)) (k + 1) := by
    have := heq r0 (by simp [R])
    simp only [truncatedDist_def, h0x, h0y] at this
    exact this
  have hv : min ((cycleGraph n).dist x rv) (k + 1) =
      min ((cycleGraph n).dist y rv) (k + 1) := by
    simpa only [truncatedDist_def] using heq rv (by simp [R])
  rw [← hv_eq, cycle_dist_eq_min_arc hn x v_val hv_lt,
    cycle_dist_eq_min_arc hn y v_val hv_lt] at hv
  have hx := x.isLt; have hy := y.isLt
  have hv_le_k1 : v_val ≤ k + 1 := min_le_left _ _
  have hv_le_half : v_val ≤ (n - 1) / 2 := min_le_right _ _
  by_cases hdx0 : min x.val (n - x.val) ≤ k
  · have hdx_eq : min x.val (n - x.val) = min y.val (n - y.val) :=
      min_truncated_cycle_dist_eq_of_le _ _ k h0 hdx0
    rcases le_or_gt x.val (n - x.val) with hx_left | hx_right <;>
      rcases le_or_gt y.val (n - y.val) with hy_left | hy_right
    · have hx_min : min x.val (n - x.val) = x.val := min_eq_left hx_left
      have hy_min : min y.val (n - y.val) = y.val := min_eq_left hy_left
      rw [hx_min, hy_min] at hdx_eq; exact Fin.ext hdx_eq
    · have hx_min : min x.val (n - x.val) = x.val := min_eq_left hx_left
      have hy_min : min y.val (n - y.val) = n - y.val := min_eq_right hy_right.le
      rw [hx_min, hy_min] at hdx_eq
      have hx_pos : 1 ≤ x.val := by omega
      have hxv : (if x.val ≤ v_val then min (v_val - x.val) (x.val + n - v_val)
          else min (x.val - v_val) (v_val + n - x.val)) =
          if x.val ≤ v_val then v_val - x.val else x.val - v_val := by
        split_ifs
        · exact min_eq_left (by omega)
        · exact min_eq_left (by omega)
      have hxv_le : (if x.val ≤ v_val then v_val - x.val else x.val - v_val) ≤ k := by
        split_ifs <;> omega
      have hv_eq' := min_truncated_cycle_dist_eq_of_le _ _ k (hxv ▸ hv) hxv_le
      have hyv_not : ¬ y.val ≤ v_val := by omega
      simp only [hyv_not, ↓reduceIte] at hv_eq'
      rcases le_or_gt (y.val - v_val) (v_val + n - y.val) with h1 | h2
      · rw [min_eq_left h1] at hv_eq'
        by_cases hx_le : x.val ≤ v_val <;> simp only [hx_le, ↓reduceIte] at hv_eq' <;>
          exact Fin.ext (by omega)
      · rw [min_eq_right h2.le] at hv_eq'
        by_cases hx_le : x.val ≤ v_val <;> simp only [hx_le, ↓reduceIte] at hv_eq' <;>
          exact Fin.ext (by omega)
    · have hx_min : min x.val (n - x.val) = n - x.val := min_eq_right hx_right.le
      have hy_min : min y.val (n - y.val) = y.val := min_eq_left hy_left
      rw [hx_min, hy_min] at hdx_eq
      have hy_pos : 1 ≤ y.val := by omega
      have hyv : (if y.val ≤ v_val then min (v_val - y.val) (y.val + n - v_val)
          else min (y.val - v_val) (v_val + n - y.val)) =
          if y.val ≤ v_val then v_val - y.val else y.val - v_val := by
        split_ifs
        · exact min_eq_left (by omega)
        · exact min_eq_left (by omega)
      have hyv_le : (if y.val ≤ v_val then v_val - y.val else y.val - v_val) ≤ k := by
        split_ifs <;> omega
      have hv_eq' := (min_truncated_cycle_dist_eq_of_le _ _ k (hyv ▸ hv.symm) hyv_le).symm
      have hxv_not : ¬ x.val ≤ v_val := by omega
      simp only [hxv_not, ↓reduceIte] at hv_eq'
      rcases le_or_gt (x.val - v_val) (v_val + n - x.val) with h1 | h2
      · rw [min_eq_left h1] at hv_eq'
        by_cases hy_le : y.val ≤ v_val <;> simp only [hy_le, ↓reduceIte] at hv_eq' <;>
          exact Fin.ext (by omega)
      · rw [min_eq_right h2.le] at hv_eq'
        by_cases hy_le : y.val ≤ v_val <;> simp only [hy_le, ↓reduceIte] at hv_eq' <;>
          exact Fin.ext (by omega)
    · have hx_min : min x.val (n - x.val) = n - x.val := min_eq_right hx_right.le
      have hy_min : min y.val (n - y.val) = n - y.val := min_eq_right hy_right.le
      rw [hx_min, hy_min] at hdx_eq; exact Fin.ext (by omega)
  · have hdy0 : k + 1 ≤ min y.val (n - y.val) := by
      have h1 := min_eq_right (by omega : k + 1 ≤ min x.val (n - x.val))
      rw [h1] at h0
      rcases le_total (min y.val (n - y.val)) (k + 1) with hle | hge
      · rw [min_eq_left hle] at h0; omega
      · exact hge
    by_cases hsmall : n ≤ 2 * k + 2
    · exact Fin.ext (by omega)
    · have hv_eq_k : v_val = k + 1 := by simp [v_val]; omega
      have hdxv_eq : (if x.val ≤ v_val then min (v_val - x.val) (x.val + n - v_val)
          else min (x.val - v_val) (v_val + n - x.val)) = x.val - v_val := by
        have hx_ge : v_val ≤ x.val := by omega
        split_ifs with h
        · rw [min_eq_left (by omega)]; omega
        · exact min_eq_left (by omega)
      have hdyv_eq : (if y.val ≤ v_val then min (v_val - y.val) (y.val + n - v_val)
          else min (y.val - v_val) (v_val + n - y.val)) = y.val - v_val := by
        have hy_ge : v_val ≤ y.val := by omega
        split_ifs with h
        · rw [min_eq_left (by omega)]; omega
        · exact min_eq_left (by omega)
      rw [hdxv_eq, hdyv_eq, min_eq_left (by omega), min_eq_left (by omega)] at hv
      exact Fin.ext (by omega)

private lemma block_pair_resolves_cycle {n k b : ℕ} (hk : 0 < k) (hn : 3 * k + 3 < n)
    (hb : b < n / (3 * k + 2)) {u v : Fin n}
    (hu_lo : (3 * k + 2) * b ≤ u.val) (hu_hi : u.val < (3 * k + 2) * (b + 1))
    (heq : ∀ r ∈ pathBlockResolving n k,
      truncatedDist (cycleGraph n) k u r = truncatedDist (cycleGraph n) k v r) : u = v := by
  have hbp1 : (3 * k + 2) * (b + 1) ≤ (3 * k + 2) * (n / (3 * k + 2)) :=
    Nat.mul_le_mul_left _ hb
  have hm := Nat.mul_div_le n (3 * k + 2)
  have hmul : (3 * k + 2) * (b + 1) = (3 * k + 2) * b + (3 * k + 2) := by ring
  let cL := (3 * k + 2) * b + k
  let cR := (3 * k + 2) * b + 2 * k + 1
  have hcL : cL < n := by omega
  have hcR : cR < n := by omega
  let rL : Fin n := ⟨cL, hcL⟩
  let rR : Fin n := ⟨cR, hcR⟩
  have hL : min ((cycleGraph n).dist u rL) (k + 1) = min ((cycleGraph n).dist v rL) (k + 1) := by
    simpa only [truncatedDist_def] using heq rL (mem_pathBlockResolving_left hb)
  have hR : min ((cycleGraph n).dist u rR) (k + 1) = min ((cycleGraph n).dist v rR) (k + 1) := by
    simpa only [truncatedDist_def] using heq rR (mem_pathBlockResolving_right hb)
  rw [cycle_dist_eq_min_arc (by omega : 3 ≤ n) u cL hcL,
    cycle_dist_eq_min_arc (by omega : 3 ≤ n) v cL hcL] at hL
  rw [cycle_dist_eq_min_arc (by omega : 3 ≤ n) u cR hcR,
    cycle_dist_eq_min_arc (by omega : 3 ≤ n) v cR hcR] at hR
  have hu := u.isLt; have hv := v.isLt
  by_cases huL : u.val ≤ cL
  · have hduL_eq : (if u.val ≤ cL then min (cL - u.val) (u.val + n - cL)
        else min (u.val - cL) (cL + n - u.val)) = cL - u.val := by
      simp only [huL, ↓reduceIte]; exact min_eq_left (by omega)
    have hduL_le : cL - u.val ≤ k := by omega
    have hdvL_lt := (min_truncated_cycle_dist_eq_of_le _ _ k (hduL_eq ▸ hL) hduL_le).symm
    have hduR_ge : k + 1 ≤ (if u.val ≤ cR then min (cR - u.val) (u.val + n - cR)
        else min (u.val - cR) (cR + n - u.val)) := by
      have huR : u.val ≤ cR := by omega
      simp only [huR, ↓reduceIte]; exact le_min (by omega) (by omega)
    rw [min_eq_right hduR_ge] at hR
    have hdvR_ge : k + 1 ≤ (if v.val ≤ cR then min (cR - v.val) (v.val + n - cR)
        else min (v.val - cR) (cR + n - v.val)) := by
      rcases le_total (if v.val ≤ cR then min (cR - v.val) (v.val + n - cR)
          else min (v.val - cR) (cR + n - v.val)) (k + 1) with hv_le | hv_ge
      · rw [min_eq_left hv_le] at hR; omega
      · exact hv_ge
    by_cases hvL : v.val ≤ cL
    · simp only [hvL, ↓reduceIte] at hdvL_lt
      rcases le_or_gt (cL - v.val) (v.val + n - cL) with h1 | h2
      · rw [min_eq_left h1] at hdvL_lt; exact Fin.ext (by omega)
      · rw [min_eq_right h2.le] at hdvL_lt; exfalso; omega
    · simp only [hvL, ↓reduceIte] at hdvL_lt
      by_cases hvR : v.val ≤ cR
      · simp only [hvR, ↓reduceIte] at hdvR_ge
        rw [min_eq_left (by omega)] at hdvL_lt
        have hge2 : k + 1 ≤ cR - v.val := (min_le_left _ _).trans' hdvR_ge
        exfalso; omega
      · simp only [hvR, ↓reduceIte] at hdvR_ge
        rcases le_or_gt (v.val - cL) (cL + n - v.val) with h1 | h2
        · rw [min_eq_left h1] at hdvL_lt; exfalso; omega
        · rw [min_eq_right h2.le] at hdvL_lt; exfalso; omega
  · by_cases huR : u.val ≤ cR
    · have hduR_eq : (if u.val ≤ cR then min (cR - u.val) (u.val + n - cR)
          else min (u.val - cR) (cR + n - u.val)) = cR - u.val := by
        simp only [huR, ↓reduceIte]; exact min_eq_left (by omega)
      have hdvR_eq := (min_truncated_cycle_dist_eq_of_le _ _ k (hduR_eq ▸ hR) (by omega)).symm
      have hduL_eq : (if u.val ≤ cL then min (cL - u.val) (u.val + n - cL)
          else min (u.val - cL) (cL + n - u.val)) = u.val - cL := by
        simp only [huL, ↓reduceIte]; exact min_eq_left (by omega)
      have hdvL_eq : (if v.val ≤ cL then min (cL - v.val) (v.val + n - cL)
          else min (v.val - cL) (cL + n - v.val)) = u.val - cL := by
        have h1 := hduL_eq ▸ hL
        by_cases hu_k : u.val - cL ≤ k
        · exact (min_truncated_cycle_dist_eq_of_le _ _ k h1 hu_k).symm
        · have hu_eq : u.val - cL = k + 1 := by omega
          rw [hu_eq, min_self] at h1
          have hge : k + 1 ≤ (if v.val ≤ cL then min (cL - v.val) (v.val + n - cL)
              else min (v.val - cL) (cL + n - v.val)) := by
            rcases le_total (if v.val ≤ cL then min (cL - v.val) (v.val + n - cL)
                else min (v.val - cL) (cL + n - v.val)) (k + 1) with hv_le | hv_ge
            · rw [min_eq_left hv_le] at h1; omega
            · exact hv_ge
          have hv_is_cR : cR - u.val = 0 := by omega
          rw [hv_is_cR] at hdvR_eq
          by_cases hvR : v.val ≤ cR
          · simp only [hvR, ↓reduceIte] at hdvR_eq
            rcases le_or_gt (cR - v.val) (v.val + n - cR) with h1' | h2'
            · rw [min_eq_left h1'] at hdvR_eq
              have hvc : v.val = cR := by omega
              simp only [hvc, show ¬ cR ≤ cL by omega, ↓reduceIte]
              rw [min_eq_left (by omega)]; omega
            · rw [min_eq_right h2'.le] at hdvR_eq; omega
          · simp only [hvR, ↓reduceIte] at hdvR_eq
            rcases le_or_gt (v.val - cR) (cR + n - v.val) with h1' | h2'
            · rw [min_eq_left h1'] at hdvR_eq; omega
            · rw [min_eq_right h2'.le] at hdvR_eq; omega
      by_cases hvR : v.val ≤ cR
      · simp only [hvR, ↓reduceIte] at hdvR_eq
        rcases le_or_gt (cR - v.val) (v.val + n - cR) with h1 | h2
        · rw [min_eq_left h1] at hdvR_eq; exact Fin.ext (by omega)
        · rw [min_eq_right h2.le] at hdvR_eq; exfalso; omega
      · simp only [hvR, ↓reduceIte] at hdvR_eq
        by_cases hvL : v.val ≤ cL
        · exfalso; omega
        · simp only [hvL, ↓reduceIte] at hdvL_eq
          rcases le_or_gt (v.val - cL) (cL + n - v.val) with h1 | h2
          · rw [min_eq_left h1] at hdvL_eq; exact Fin.ext (by omega)
          · rw [min_eq_right h2.le] at hdvL_eq
            rcases le_or_gt (v.val - cR) (cR + n - v.val) with h3 | h4
            · rw [min_eq_left h3] at hdvR_eq; exfalso; omega
            · rw [min_eq_right h4.le] at hdvR_eq; exfalso; omega
    · have hduR_eq : (if u.val ≤ cR then min (cR - u.val) (u.val + n - cR)
          else min (u.val - cR) (cR + n - u.val)) = u.val - cR := by
        simp only [huR, ↓reduceIte]; exact min_eq_left (by omega)
      have hdvR_eq := (min_truncated_cycle_dist_eq_of_le _ _ k (hduR_eq ▸ hR) (by omega)).symm
      have hduL_ge : k + 1 ≤ (if u.val ≤ cL then min (cL - u.val) (u.val + n - cL)
          else min (u.val - cL) (cL + n - u.val)) := by
        simp only [huL, ↓reduceIte]; exact le_min (by omega) (by omega)
      rw [min_eq_right hduL_ge] at hL
      have hdvL_ge : k + 1 ≤ (if v.val ≤ cL then min (cL - v.val) (v.val + n - cL)
          else min (v.val - cL) (cL + n - v.val)) := by
        rcases le_total (if v.val ≤ cL then min (cL - v.val) (v.val + n - cL)
            else min (v.val - cL) (cL + n - v.val)) (k + 1) with hv_le | hv_ge
        · rw [min_eq_left hv_le] at hL; omega
        · exact hv_ge
      by_cases hvR : v.val ≤ cR
      · simp only [hvR, ↓reduceIte] at hdvR_eq
        rcases le_or_gt (cR - v.val) (v.val + n - cR) with h1 | h2
        · rw [min_eq_left h1] at hdvR_eq
          by_cases hvL : v.val ≤ cL
          · simp only [hvL, ↓reduceIte] at hdvL_ge; exfalso; omega
          · simp only [hvL, ↓reduceIte] at hdvL_ge
            have h1' : min (v.val - cL) (cL + n - v.val) = v.val - cL := min_eq_left (by omega)
            rw [h1'] at hdvL_ge
            exfalso; omega
        · rw [min_eq_right h2.le] at hdvR_eq; exfalso; omega
      · simp only [hvR, ↓reduceIte] at hdvR_eq
        rcases le_or_gt (v.val - cR) (cR + n - v.val) with h1 | h2
        · rw [min_eq_left h1] at hdvR_eq; exact Fin.ext (by omega)
        · rw [min_eq_right h2.le] at hdvR_eq
          by_cases hvL : v.val ≤ cL
          · exfalso; omega
          · simp only [hvL, ↓reduceIte] at hdvL_ge
            exfalso; omega

private lemma truncatedMetricDim_cycleGraph_le_pathGraph {n k : ℕ} (hk : 0 < k)
    (hn : 3 * k + 3 < n) :
    truncatedMetricDim (cycleGraph n) k ≤ pathTruncatedMetricDimFormula n k := by
  have : NeZero n := ⟨by omega⟩
  have hconn : (cycleGraph n).Connected := ⟨preconnected_cycleGraph⟩
  rw [pathTruncatedMetricDimFormula_def]
  simp only [show n ≠ 1 by omega, ↓reduceIte]
  set m := n / (3 * k + 2)
  set r := n % (3 * k + 2)
  have hdiv : n = (3 * k + 2) * m + r := (Nat.div_add_mod n (3 * k + 2)).symm
  have hr_lt : r < 3 * k + 2 := Nat.mod_lt n (by omega)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · simp [hm0] at hdiv; omega
    · exact hmp
  have hbm : 3 * k + 2 ≤ (3 * k + 2) * m := by nlinarith
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ↓reduceIte]
    refine (truncatedMetricDim_le_of_isTruncatedResolving
      (R := pathBlockResolving n k) ?_).trans_eq (card_pathBlockResolving hk)
    rw [isTruncatedResolving_iff_dist hconn]
    refine ⟨⟨_, Finset.mem_coe.mpr (mem_pathBlockResolving_left hm_pos)⟩, fun u v heq ↦ ?_⟩
    by_cases hu : u.val < (3 * k + 2) * m
    · exact block_pair_resolves_cycle hk hn (Nat.div_lt_of_lt_mul hu)
        (Nat.mul_div_le u.val (3 * k + 2)) (by
          have := Nat.lt_div_mul_add (a := u.val) (b := 3 * k + 2) (by omega); nlinarith)
        (fun w hw ↦ heq w (Finset.mem_coe.mpr hw))
    · by_cases hv : v.val < (3 * k + 2) * m
      · exact (block_pair_resolves_cycle hk hn (Nat.div_lt_of_lt_mul hv)
          (Nat.mul_div_le v.val (3 * k + 2)) (by
            have := Nat.lt_div_mul_add (a := v.val) (b := 3 * k + 2) (by omega); nlinarith)
          (fun w hw ↦ (heq w (Finset.mem_coe.mpr hw)).symm)).symm
      · exact Fin.ext (by omega)
  · simp only [hr1, ↓reduceIte]
    by_cases hr2 : r ≤ k + 2
    · simp only [hr2, ↓reduceIte]
      let p : Fin n := ⟨n - 1, by omega⟩
      let R : Finset (Fin n) := insert p (pathBlockResolving n k)
      have hcard : R.card ≤ 2 * m + 1 :=
        (Finset.card_insert_le p _).trans (by rw [card_pathBlockResolving hk])
      refine (truncatedMetricDim_le_of_isTruncatedResolving (R := R) ?_).trans hcard
      rw [isTruncatedResolving_iff_dist hconn]
      refine ⟨⟨p, by simp [R]⟩, fun u v heq ↦ ?_⟩
      by_cases hu : u.val < (3 * k + 2) * m
      · exact block_pair_resolves_cycle hk hn (Nat.div_lt_of_lt_mul hu)
          (Nat.mul_div_le u.val (3 * k + 2)) (by
            have := Nat.lt_div_mul_add (a := u.val) (b := 3 * k + 2) (by omega); nlinarith)
          (fun w hw ↦ heq w (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw)))
      · by_cases hv : v.val < (3 * k + 2) * m
        · exact (block_pair_resolves_cycle hk hn (Nat.div_lt_of_lt_mul hv)
            (Nat.mul_div_le v.val (3 * k + 2)) (by
              have := Nat.lt_div_mul_add (a := v.val) (b := 3 * k + 2) (by omega); nlinarith)
            (fun w hw ↦
              (heq w (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hw))).symm)).symm
        · have hp := heq p (by simp [R])
          have hpn : n - 1 < n := by omega
          have hp_eq : (⟨n - 1, hpn⟩ : Fin n) = p := rfl
          simp only [truncatedDist_def] at hp
          rw [← hp_eq, cycle_dist_eq_min_arc (by omega : 3 ≤ n) u (n - 1) hpn,
            cycle_dist_eq_min_arc (by omega : 3 ≤ n) v (n - 1) hpn] at hp
          have hu_lt := u.isLt; have hv_lt := v.isLt
          have hdu_eq : (if u.val ≤ n - 1 then min (n - 1 - u.val) (u.val + n - (n - 1))
              else min (u.val - (n - 1)) (n - 1 + n - u.val)) = n - 1 - u.val := by
            simp only [show u.val ≤ n - 1 by omega, ↓reduceIte]; exact min_eq_left (by omega)
          have hdv_eq : (if v.val ≤ n - 1 then min (n - 1 - v.val) (v.val + n - (n - 1))
              else min (v.val - (n - 1)) (n - 1 + n - v.val)) = n - 1 - v.val := by
            simp only [show v.val ≤ n - 1 by omega, ↓reduceIte]; exact min_eq_left (by omega)
          rw [hdu_eq, hdv_eq] at hp
          exact Fin.ext (by omega)
    · simp only [hr2, ↓reduceIte]
      let p₁ : Fin n := ⟨(3 * k + 2) * m + k, by omega⟩
      let p₂ : Fin n := ⟨min (n - 1) ((3 * k + 2) * m + 2 * k + 1), by omega⟩
      let R : Finset (Fin n) := insert p₁ (insert p₂ (pathBlockResolving n k))
      have hcard : R.card ≤ 2 * m + 2 := by
        calc R.card ≤ (insert p₂ (pathBlockResolving n k)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (pathBlockResolving n k).card + 1 + 1 := by
            have := Finset.card_insert_le p₂ (pathBlockResolving n k); omega
          _ = 2 * m + 2 := by rw [card_pathBlockResolving hk]
      refine (truncatedMetricDim_le_of_isTruncatedResolving (R := R) ?_).trans hcard
      rw [isTruncatedResolving_iff_dist hconn]
      refine ⟨⟨p₁, by simp [R]⟩, fun u v heq ↦ ?_⟩
      by_cases hu : u.val < (3 * k + 2) * m
      · exact block_pair_resolves_cycle hk hn (Nat.div_lt_of_lt_mul hu)
          (Nat.mul_div_le u.val (3 * k + 2)) (by
            have := Nat.lt_div_mul_add (a := u.val) (b := 3 * k + 2) (by omega); nlinarith)
          (fun w hw ↦ heq w (Finset.mem_coe.mpr
            (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))))
      · by_cases hv : v.val < (3 * k + 2) * m
        · exact (block_pair_resolves_cycle hk hn (Nat.div_lt_of_lt_mul hv)
            (Nat.mul_div_le v.val (3 * k + 2)) (by
              have := Nat.lt_div_mul_add (a := v.val) (b := 3 * k + 2) (by omega); nlinarith)
            (fun w hw ↦ (heq w (Finset.mem_coe.mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw)))).symm)).symm
        · let c1 := (3 * k + 2) * m + k
          let c2 := min (n - 1) ((3 * k + 2) * m + 2 * k + 1)
          have hc1 : c1 < n := by omega
          have hc2 : c2 < n := by omega
          have hp1 : min ((cycleGraph n).dist u p₁) (k + 1) =
              min ((cycleGraph n).dist v p₁) (k + 1) := by
            simpa only [truncatedDist_def] using heq p₁ (by simp [R])
          have hp2 : min ((cycleGraph n).dist u p₂) (k + 1) =
              min ((cycleGraph n).dist v p₂) (k + 1) := by
            simpa only [truncatedDist_def] using heq p₂ (by simp [R])
          have hp1_eq : (⟨c1, hc1⟩ : Fin n) = p₁ := rfl
          have hp2_eq : (⟨c2, hc2⟩ : Fin n) = p₂ := rfl
          rw [← hp1_eq, cycle_dist_eq_min_arc (by omega : 3 ≤ n) u c1 hc1,
            cycle_dist_eq_min_arc (by omega : 3 ≤ n) v c1 hc1] at hp1
          rw [← hp2_eq, cycle_dist_eq_min_arc (by omega : 3 ≤ n) u c2 hc2,
            cycle_dist_eq_min_arc (by omega : 3 ≤ n) v c2 hc2] at hp2
          have hu_lt := u.isLt; have hv_lt := v.isLt
          have hdu1 : (if u.val ≤ c1 then min (c1 - u.val) (u.val + n - c1)
              else min (u.val - c1) (c1 + n - u.val)) =
              if u.val ≤ c1 then c1 - u.val else u.val - c1 := by
            split_ifs
            · exact min_eq_left (by omega)
            · exact min_eq_left (by omega)
          have hdv1 : (if v.val ≤ c1 then min (c1 - v.val) (v.val + n - c1)
              else min (v.val - c1) (c1 + n - v.val)) =
              if v.val ≤ c1 then c1 - v.val else v.val - c1 := by
            split_ifs
            · exact min_eq_left (by omega)
            · exact min_eq_left (by omega)
          have hdu2 : (if u.val ≤ c2 then min (c2 - u.val) (u.val + n - c2)
              else min (u.val - c2) (c2 + n - u.val)) =
              if u.val ≤ c2 then c2 - u.val else u.val - c2 := by
            split_ifs
            · exact min_eq_left (by omega)
            · exact min_eq_left (by omega)
          have hdv2 : (if v.val ≤ c2 then min (c2 - v.val) (v.val + n - c2)
              else min (v.val - c2) (c2 + n - v.val)) =
              if v.val ≤ c2 then c2 - v.val else v.val - c2 := by
            split_ifs
            · exact min_eq_left (by omega)
            · exact min_eq_left (by omega)
          rw [hdu1, hdv1] at hp1
          rw [hdu2, hdv2] at hp2
          by_cases hu1 : u.val ≤ c1 <;> by_cases hv1 : v.val ≤ c1 <;>
            by_cases hu2 : u.val ≤ c2 <;> by_cases hv2 : v.val ≤ c2 <;>
            simp only [hu1, hv1, hu2, hv2, ↓reduceIte] at hp1 hp2
          all_goals exact Fin.ext (by omega)

/-- **Corollary 3.2 (``)**: for all $n > 2$ and $k > 0$, the $k$-truncated
metric dimension of the cycle graph $C_n$ (`cycleGraph n`) equals $2$ if $n \le 3k + 3$, and
equals the $k$-truncated metric dimension of the path graph $P_n$ (`pathGraph n`) otherwise. -/
theorem truncatedMetricDim_cycleGraph {n k : ℕ} (hn : 2 < n) (hk : 0 < k) :
    truncatedMetricDim (cycleGraph n) k =
      if n ≤ 3 * k + 3 then 2 else truncatedMetricDim (pathGraph n) k := by
  have : NeZero n := ⟨by omega⟩
  split_ifs with hle
  · exact le_antisymm (truncatedMetricDim_cycleGraph_le_two (by omega) hle hk)
      (two_le_truncatedMetricDim_cycleGraph (by omega) hk)
  · rw [truncatedMetricDim_pathGraph (by omega) hk]
    apply le_antisymm (truncatedMetricDim_cycleGraph_le_pathGraph hk (by omega))
    refine le_truncatedMetricDim_of_forall fun R hR ↦ ?_
    have hs : 0 < R.card :=
      Finset.card_pos.mpr (Finset.coe_nonempty.mp ((isTruncatedResolving_def _ _ _).mp hR).1)
    rw [pathTruncatedMetricDimFormula_le_iff hk hs]
    exact cycle_lower_bound_of_gt hk (by omega) hR

end Papers.arxiv_2106_14314
