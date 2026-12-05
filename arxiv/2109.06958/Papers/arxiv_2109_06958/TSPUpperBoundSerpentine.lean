module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPGridMean
public import Papers.arxiv_2109_06958.TSPUpperBoundOrderStats

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Serpentine 1-Strip-With-Swap Tour and Elementary Power-Exponential Bounds

This module defines the deterministic 1-strip-with-swap tour over `m` horizontal strips of
`[0, 1]²`, proves its deterministic serpentine chaining upper bound on `tspCostFin`, and provides
elementary two-sided exponential comparison inequalities for `(1 - t / s)^k`.

## Main definitions

- `stripRect`: `j`-th horizontal strip `[0, 1] × [j / m, (j + 1) / m]`.
- `stripLeftPt`, `stripRightPt`: left/right anchors `(0, j / m)` and `(1, j / m)`.
- `fourPtSaving`: local 4-point swap saving on four points `(a, b, c, d)`.
- `stripTourCost`: deterministic 1-strip-with-swap path cost for `k` points in `stripRect m j`.

## Main results

- `exp_neg_sub_sq_le_one_sub`, `one_sub_div_pow_le_exp`, `exp_le_one_sub_div_pow`: two-sided
  exponential bounds on `(1 - t / s)^k`.
- `stripTourCost_nonneg`, `stripTourCost_le`, `measurable_stripTourCost`: basic properties of
  `stripTourCost`.
- `tspCostFin_le_sum_stripTourCost`: deterministic serpentine bound
  `tspCostFin n x ≤ (∑ j : Fin m, stripTourCost ...) + 3`.
-/

open Filter MeasureTheory Topology

public section

namespace Papers.arxiv_2109_06958

section ElementaryExpBounds

/-- For `0 ≤ z ≤ 1 / 2`, `exp (-z - z^2) ≤ 1 - z`. -/
theorem exp_neg_sub_sq_le_one_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    Real.exp (-z - z ^ 2) ≤ 1 - z := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) * Real.exp (t + t ^ 2)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) z,
      HasDerivAt g (t * (1 - 2 * t) * Real.exp (t + t ^ 2)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
      simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
    have h2 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2) (1 + 2 * t) t := by
      convert (hasDerivAt_id' t).fun_add (hasDerivAt_pow 2 t) using 1
      ring
    convert h1.fun_mul h2.exp using 1
    ring
  have hdiff : g z - g 0 = ∫ t in (0 : ℝ)..z, t * (1 - 2 * t) * Real.exp (t + t ^ 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) _ _)).symm
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..z, t * (1 - 2 * t) * Real.exp (t + t ^ 2) :=
    intervalIntegral.integral_nonneg hz0 fun t ht ↦ by
      have h12 : 0 ≤ 1 - 2 * t := by linarith [ht.2]
      exact mul_nonneg (mul_nonneg ht.1 h12) (le_of_lt (Real.exp_pos _))
  have hg0 : g 0 = 1 := by simp [g]
  have hgz : 1 ≤ (1 - z) * Real.exp (z + z ^ 2) := by
    have : 1 ≤ g z := by linarith
    exact this
  have hmul : Real.exp (-z - z ^ 2) = (Real.exp (z + z ^ 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hmul, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith [hgz]

/-- Upper bound `(1 - t / s)^k ≤ exp (-k * t / s)` for `0 ≤ t ≤ s`, `0 < s`. -/
theorem one_sub_div_pow_le_exp (k : ℕ) {t s : ℝ} (hs : 0 < s) (hts : t ≤ s) :
    (1 - t / s) ^ k ≤ Real.exp (-(k : ℝ) * t / s) := by
  have hnn : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs).mpr hts)
  have h1 : 1 - t / s ≤ Real.exp (-(t / s)) := by
    linarith [Real.add_one_le_exp (-(t / s))]
  calc (1 - t / s) ^ k ≤ (Real.exp (-(t / s))) ^ k := pow_le_pow_left₀ hnn h1 k
    _ = Real.exp ((k : ℝ) * (-(t / s))) := (Real.exp_nat_mul _ k).symm
    _ = Real.exp (-(k : ℝ) * t / s) := by congr 1; ring

/-- Lower bound `exp (-k * t / s - k * t^2 / s^2) ≤ (1 - t / s)^k` for `0 ≤ t`, `2 * t ≤ s`. -/
theorem exp_le_one_sub_div_pow (k : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 < s) (h2t : 2 * t ≤ s) :
    Real.exp (-(k : ℝ) * t / s - (k : ℝ) * t ^ 2 / s ^ 2) ≤ (1 - t / s) ^ k := by
  have hz0 : 0 ≤ t / s := div_nonneg ht (le_of_lt hs)
  have hz1 : t / s ≤ 1 / 2 := by rw [div_le_div_iff₀ hs (by norm_num)]; linarith
  have h1 := exp_neg_sub_sq_le_one_sub hz0 hz1
  calc Real.exp (-(k : ℝ) * t / s - (k : ℝ) * t ^ 2 / s ^ 2)
      = Real.exp ((k : ℝ) * (-(t / s) - (t / s) ^ 2)) := by congr 1; ring
    _ = (Real.exp (-(t / s) - (t / s) ^ 2)) ^ k := Real.exp_nat_mul _ k
    _ ≤ (1 - t / s) ^ k := pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 k

end ElementaryExpBounds

section SerpentineStripTour

/-- The `j`-th horizontal strip `[0, 1] × [j / m, (j + 1) / m]` of `[0, 1]²`. -/
noncomputable def stripRect (m : ℕ) (j : Fin m) : Rect where
  x0 := 0
  w := 1
  y0 := (j.val : ℝ) / (m : ℝ)
  h := 1 / (m : ℝ)
  hw := zero_le_one
  hh := by positivity

theorem stripRect_x0 (m : ℕ) (j : Fin m) : (stripRect m j).x0 = 0 := by rw [stripRect]
theorem stripRect_w (m : ℕ) (j : Fin m) : (stripRect m j).w = 1 := by rw [stripRect]
theorem stripRect_y0 (m : ℕ) (j : Fin m) : (stripRect m j).y0 = (j.val : ℝ) / (m : ℝ) := by
  rw [stripRect]
theorem stripRect_h (m : ℕ) (j : Fin m) : (stripRect m j).h = 1 / (m : ℝ) := by rw [stripRect]

/-- Left anchor `(0, j / m)` of the `j`-th strip. -/
noncomputable def stripLeftPt (m : ℕ) (j : Fin m) : Plane :=
  !₂[(0 : ℝ), (j.val : ℝ) / (m : ℝ)]

/-- Right anchor `(1, j / m)` of the `j`-th strip. -/
noncomputable def stripRightPt (m : ℕ) (j : Fin m) : Plane :=
  !₂[(1 : ℝ), (j.val : ℝ) / (m : ℝ)]

theorem stripLeftPt_eq (m : ℕ) (j : Fin m) :
    stripLeftPt m j = !₂[(0 : ℝ), (j.val : ℝ) / (m : ℝ)] := by rw [stripLeftPt]

theorem stripRightPt_eq (m : ℕ) (j : Fin m) :
    stripRightPt m j = !₂[(1 : ℝ), (j.val : ℝ) / (m : ℝ)] := by rw [stripRightPt]

/-- Local 4-point swap saving on a 4-tuple of points `(a, b, c, d)`. -/
noncomputable def fourPtSaving (a b c d : Plane) : ℝ :=
  max 0 ((dist a b + dist c d) - (dist a c + dist b d))

theorem fourPtSaving_eq (a b c d : Plane) :
    fourPtSaving a b c d = max 0 ((dist a b + dist c d) - (dist a c + dist b d)) := by
  rw [fourPtSaving]

/-- Deterministic 1-strip-with-swap path cost for `k` points `pts : Fin k → Plane` in strip `j`. -/
noncomputable def stripTourCost (m : ℕ) (j : Fin m) {k : ℕ} (pts : Fin k → Plane) : ℝ :=
  if hk : 0 < k then
    let q : Fin k → Plane := fun i ↦ pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i)
    dist (stripLeftPt m j) (q ⟨0, hk⟩) +
      (∑ i : Fin (k - 1), dist (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩)) +
      dist (q ⟨k - 1, by omega⟩) (stripRightPt m j) -
      ∑ b : Fin ((k - 1) / 3),
        fourPtSaving (q ⟨3 * b.val, by omega⟩) (q ⟨3 * b.val + 1, by omega⟩)
          (q ⟨3 * b.val + 2, by omega⟩) (q ⟨3 * b.val + 3, by omega⟩)
  else 1

theorem stripTourCost_zero (m : ℕ) (j : Fin m) (pts : Fin 0 → Plane) :
    stripTourCost m j pts = 1 := by
  simp [stripTourCost]

theorem stripTourCost_eq_of_pos (m : ℕ) (j : Fin m) {k : ℕ} (hk : 0 < k) (pts : Fin k → Plane) :
    stripTourCost m j pts =
      let q : Fin k → Plane := fun i ↦ pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i)
      dist (stripLeftPt m j) (q ⟨0, hk⟩) +
        (∑ i : Fin (k - 1), dist (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩)) +
        dist (q ⟨k - 1, by omega⟩) (stripRightPt m j) -
        ∑ b : Fin ((k - 1) / 3),
          fourPtSaving (q ⟨3 * b.val, by omega⟩) (q ⟨3 * b.val + 1, by omega⟩)
            (q ⟨3 * b.val + 2, by omega⟩) (q ⟨3 * b.val + 3, by omega⟩) := by
  simp [stripTourCost, hk]

/-- Build the inner visit list of a strip starting at `q 0`, applying optimal 4-point swaps on the
first `r` disjoint 3-edge blocks (`3 * r ≤ k - 1`) and visiting the tail in `x`-order. -/
private noncomputable def stripInnerList {k : ℕ} (hk : 0 < k) (q : Fin k → Plane) :
    (r : ℕ) → 3 * r ≤ k - 1 → List Plane
  | 0, _ => (List.finRange k).map q
  | r + 1, hr =>
    let a := q ⟨3 * r, by omega⟩
    let b := q ⟨3 * r + 1, by omega⟩
    let c := q ⟨3 * r + 2, by omega⟩
    let d := q ⟨3 * r + 3, by omega⟩
    let blk : List Plane :=
      if dist a b + dist c d ≤ dist a c + dist b d then [b, c, d] else [c, b, d]
    (stripInnerList hk q r (by omega)).take (3 * r + 1) ++ blk ++
      ((List.finRange k).drop (3 * r + 4)).map q

private theorem stripInnerList_props {k : ℕ} (hk : 0 < k) (q : Fin k → Plane) :
    ∀ (r : ℕ) (hr : 3 * r ≤ k - 1),
      (stripInnerList hk q r hr).length = k ∧
      (∀ i : Fin k, q i ∈ stripInnerList hk q r hr) ∧
      (∃ mid : List Plane,
        stripInnerList hk q r hr = q ⟨0, hk⟩ :: mid ∧
        (q ⟨0, hk⟩ :: mid).getLast (List.cons_ne_nil _ _) = q ⟨k - 1, by omega⟩) ∧
      (∀ t : ℕ, 3 * r ≤ t → t < k →
        (stripInnerList hk q r hr).drop t = ((List.finRange k).drop t).map q) ∧
      pathCost (stripInnerList hk q r hr) =
        (∑ i : Fin (k - 1), dist (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩)) -
          ∑ b : Fin r,
            fourPtSaving (q ⟨3 * b.val, by omega⟩) (q ⟨3 * b.val + 1, by omega⟩)
              (q ⟨3 * b.val + 2, by omega⟩) (q ⟨3 * b.val + 3, by omega⟩) := by
  have hpath_tail : ∀ (t : ℕ) (ht : t < k),
      pathCost (((List.finRange k).drop t).map q) =
        ∑ i ∈ Finset.Ico t (k - 1),
          if h : i + 1 < k then dist (q ⟨i, by omega⟩) (q ⟨i + 1, h⟩) else 0 := by
    intro t
    induction hdiff : k - 1 - t generalizing t with
    | zero =>
      intro ht
      have htk : t = k - 1 := by omega
      subst htk
      have hdrop : (List.finRange k).drop (k - 1) = [⟨k - 1, ht⟩] := by
        apply List.ext_getElem
        · simp; omega
        · intro idx h1 h2
          simp only [List.length_singleton] at h2
          have hidx : idx = 0 := by omega
          subst hidx
          simp [List.getElem_drop, List.getElem_finRange]
      rw [hdrop, List.map_singleton, pathCost_singleton, Finset.Ico_self, Finset.sum_empty]
    | succ d ih =>
      intro ht
      have ht1 : t + 1 < k := by omega
      have hdrop : (List.finRange k).drop t =
          ⟨t, ht⟩ :: ⟨t + 1, ht1⟩ :: (List.finRange k).drop (t + 2) := by
        rw [List.drop_eq_getElem_cons (by simp [ht]),
          List.drop_eq_getElem_cons (by simp [ht1])]
        simp [List.getElem_finRange]
      have hdrop1 : (List.finRange k).drop (t + 1) =
          ⟨t + 1, ht1⟩ :: (List.finRange k).drop (t + 2) := by
        rw [List.drop_eq_getElem_cons (by simp [ht1])]
        simp [List.getElem_finRange]
      rw [hdrop, List.map_cons, List.map_cons, pathCost_cons_cons, ← List.map_cons, ← hdrop1,
        ih (t + 1) (by omega) ht1, Finset.sum_eq_sum_Ico_succ_bot (by omega : t < k - 1)]
      simp [ht1]
  intro r
  induction r with
  | zero =>
    intro _
    simp only [stripInnerList, List.length_map, List.length_finRange, true_and]
    refine ⟨fun i ↦ List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, ?_, ?_, ?_⟩
    · have hcons : (List.finRange k).map q =
          q ⟨0, hk⟩ :: ((List.finRange k).drop 1).map q := by
        rw [← List.map_cons, ← List.drop_zero (l := List.finRange k),
          List.drop_eq_getElem_cons (by simp [hk])]
        simp [List.getElem_finRange]
      refine ⟨((List.finRange k).drop 1).map q, hcons, ?_⟩
      rw [List.getLast_eq_getElem]
      simp only [← hcons, List.length_map, List.length_finRange, List.getElem_map,
        List.getElem_finRange]
      rfl
    · intro t _ _
      rw [List.map_drop]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      have h0 := hpath_tail 0 hk
      rw [List.drop_zero, Nat.Ico_zero_eq_range] at h0
      rw [h0]
      have hsum : ∑ i ∈ Finset.range (k - 1),
            (if h : i + 1 < k then dist (q ⟨i, by omega⟩) (q ⟨i + 1, h⟩) else 0) =
          ∑ i : Fin (k - 1), dist (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun i ↦ if h : i + 1 < k then dist (q ⟨i, by omega⟩) (q ⟨i + 1, h⟩) else 0) (k - 1)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [show i.val + 1 < k by omega]
      exact hsum
  | succ r ih =>
    intro hr
    obtain ⟨hlen, hmem, ⟨mid, hcons, hlast⟩, hdrop_ih, hcost_ih⟩ := ih (by omega)
    let L := stripInnerList hk q r (by omega)
    let a := q ⟨3 * r, by omega⟩
    let b := q ⟨3 * r + 1, by omega⟩
    let c := q ⟨3 * r + 2, by omega⟩
    let d := q ⟨3 * r + 3, by omega⟩
    let blk : List Plane :=
      if dist a b + dist c d ≤ dist a c + dist b d then [b, c, d] else [c, b, d]
    let tail : List Plane := ((List.finRange k).drop (3 * r + 4)).map q
    let L' := L.take (3 * r + 1) ++ blk ++ tail
    have hL'_def : stripInnerList hk q (r + 1) hr = L' := rfl
    rw [hL'_def]
    have hblk_len : blk.length = 3 := by dsimp only [blk]; split_ifs <;> rfl
    have htake_len : (L.take (3 * r + 1)).length = 3 * r + 1 := by
      rw [List.length_take, hlen]; omega
    have htail_len : tail.length = k - (3 * r + 4) := by simp [tail]
    have hlen' : L'.length = k := by
      simp only [L', List.length_append, htake_len, hblk_len, htail_len]; omega
    have hL_drop3r : L.drop (3 * r) = a :: b :: c :: d :: tail := by
      rw [hdrop_ih (3 * r) le_rfl (by omega)]
      have hd0 : (List.finRange k).drop (3 * r) =
          ⟨3 * r, by omega⟩ :: ⟨3 * r + 1, by omega⟩ :: ⟨3 * r + 2, by omega⟩ ::
            ⟨3 * r + 3, by omega⟩ :: (List.finRange k).drop (3 * r + 4) := by
        rw [List.drop_eq_getElem_cons (by simp; omega),
          List.drop_eq_getElem_cons (by simp; omega),
          List.drop_eq_getElem_cons (by simp; omega),
          List.drop_eq_getElem_cons (by simp; omega)]
        simp [List.getElem_finRange]
      rw [hd0]; rfl
    have hL_take3r1 : L.take (3 * r + 1) = L.take (3 * r) ++ [a] := by
      have hsplit : L = L.take (3 * r) ++ L.drop (3 * r) := (List.take_append_drop _ _).symm
      conv_lhs => rw [hsplit, hL_drop3r]
      rw [List.take_append]
      have hlen3r : (L.take (3 * r)).length = 3 * r := by rw [List.length_take, hlen]; omega
      simp [hlen3r]
    have hL_split : L = L.take (3 * r) ++ a :: b :: c :: d :: tail := by
      rw [← hL_drop3r, List.take_append_drop]
    have hL'_split : L' = L.take (3 * r) ++ a :: (blk ++ tail) := by
      simp only [L', hL_take3r1, List.append_assoc, List.singleton_append]
    refine ⟨hlen', ?_, ?_, ?_, ?_⟩
    · intro i
      have hiL : q i ∈ L := hmem i
      rw [hL_split] at hiL
      rw [hL'_split]
      simp only [List.mem_append, List.mem_cons] at hiL ⊢
      have hblk_mem : ∀ x, x ∈ blk ↔ x = b ∨ x = c ∨ x = d := fun x ↦ by
        dsimp only [blk]; split_ifs <;> simp [or_left_comm, or_comm]
      rcases hiL with h1 | h | h | h | h | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ((hblk_mem _).mpr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inl ((hblk_mem _).mpr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inl ((hblk_mem _).mpr (Or.inr (Or.inr h)))))
      · exact Or.inr (Or.inr (Or.inr h2))
    · have hL'0 : 0 < L'.length := by rw [hlen']; omega
      have hL'k : k - 1 < L'.length := by rw [hlen']; omega
      have hfirst : L'[0]'hL'0 = q ⟨0, hk⟩ := by
        have h1 : L'[0]'hL'0 = (L.take (3 * r + 1))[0]'(by rw [htake_len]; omega) := by
          simp only [L', List.append_assoc]
          exact List.getElem_append_left (by rw [htake_len]; omega)
        rw [h1, List.getElem_take]
        have hL0 : L[0]'(by rw [hlen]; omega) = q ⟨0, hk⟩ := by simp [L, hcons]
        exact hL0
      have hlast' : L'[k - 1]'hL'k = q ⟨k - 1, by omega⟩ := by
        by_cases htail_e : 3 * r + 4 < k
        · have hidx : (L.take (3 * r + 1) ++ blk).length ≤ k - 1 := by
            rw [List.length_append, htake_len, hblk_len]; omega
          simp only [L']
          rw [List.getElem_append_right hidx]
          simp only [tail, List.getElem_map, List.getElem_drop, List.getElem_finRange]
          congr 1; apply Fin.ext
          change 3 * r + 4 + (k - 1 - (L.take (3 * r + 1) ++ blk).length) = k - 1
          rw [List.length_append, htake_len, hblk_len]; omega
        · have hk_eq : k - 1 = 3 * r + 3 := by omega
          have htail_nil : tail = [] := by
            simp only [tail, List.map_eq_nil_iff, List.drop_eq_nil_iff, List.length_finRange]
            omega
          simp only [L', htail_nil, List.append_nil]
          rw [List.getElem_append_right (by rw [htake_len]; omega)]
          have hsub : k - 1 - (L.take (3 * r + 1)).length = 2 := by rw [htake_len]; omega
          simp only [hsub, blk]
          split_ifs <;> simp [d, hk_eq]
      cases hL' : L' with
      | nil =>
        have h0k : 0 = k := by rw [← hlen', hL']; rfl
        omega
      | cons x xs =>
        have hx : x = q ⟨0, hk⟩ := by simpa [hL'] using hfirst
        subst hx
        have hxs : xs.length = k - 1 := by
          have : (q ⟨0, hk⟩ :: xs).length = k := by rw [← hL', hlen']
          simp only [List.length_cons] at this; omega
        refine ⟨xs, rfl, ?_⟩
        rw [List.getLast_eq_getElem]
        simpa [hL', hxs] using hlast'
    · intro t ht1 ht2
      have hpre_len : (L.take (3 * r + 1) ++ blk).length = 3 * r + 4 := by
        rw [List.length_append, htake_len, hblk_len]
      by_cases ht3 : 3 * r + 4 ≤ t
      · simp only [L']
        rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hpre_len]
        simp only [tail, ← List.map_drop, List.drop_drop]
        congr 2; omega
      · have ht_eq : t = 3 * r + 3 := by omega
        subst ht_eq
        have hblk_drop : blk.drop 2 = [d] := by dsimp only [blk]; split_ifs <;> rfl
        simp only [L', List.append_assoc]
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [htake_len]; omega), List.nil_append,
          htake_len, show 3 * r + 3 - (3 * r + 1) = 2 by omega,
          List.drop_append, hblk_drop, hblk_len, show 2 - 3 = 0 by omega, List.drop_zero,
          List.singleton_append]
        have hdrop3 : (List.finRange k).drop (3 * r + 3) =
            ⟨3 * r + 3, by omega⟩ :: (List.finRange k).drop (3 * r + 4) := by
          rw [List.drop_eq_getElem_cons (by simp; omega)]
          simp [List.getElem_finRange]
        rw [hdrop3]; rfl
    · have hcost_L : pathCost L =
          pathCost (L.take (3 * r) ++ [a]) +
            (dist a b + dist b c + dist c d) + pathCost (d :: tail) := by
        conv_lhs => rw [hL_split]
        rw [pathCost_append_cons, pathCost_cons_cons, pathCost_cons_cons, pathCost_cons_cons]
        ring
      have hcost_L' : pathCost L' =
          pathCost (L.take (3 * r) ++ [a]) +
            (min (dist a b + dist b c + dist c d) (dist a c + dist c b + dist b d)) +
            pathCost (d :: tail) := by
        conv_lhs => rw [hL'_split]
        rw [pathCost_append_cons]
        dsimp only [blk]
        split_ifs with hle
        · rw [List.cons_append, List.cons_append, List.singleton_append,
            pathCost_cons_cons, pathCost_cons_cons, pathCost_cons_cons,
            min_eq_left (by rw [dist_comm c b]; linarith)]
          ring
        · rw [List.cons_append, List.cons_append, List.singleton_append,
            pathCost_cons_cons, pathCost_cons_cons, pathCost_cons_cons,
            min_eq_right (by rw [dist_comm c b]; linarith)]
          ring
      have hmin_eq : min (dist a b + dist b c + dist c d) (dist a c + dist c b + dist b d) =
          (dist a b + dist b c + dist c d) - fourPtSaving a b c d := by
        rw [fourPtSaving_eq, dist_comm c b]
        rcases le_total (dist a b + dist c d) (dist a c + dist b d) with hle | hge
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
        · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      rw [hcost_L', hmin_eq, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      dsimp only [L, a, b, c, d] at hcost_L ⊢
      linarith

/-- Deterministic covering path for strip `j` with exact cost `stripTourCost m j pts`. -/
private theorem exists_stripPath_cover (m : ℕ) (j : Fin m) {k : ℕ} (pts : Fin k → Plane) :
    ∃ mid : List Plane,
      (∀ i : Fin k, pts i ∈ (stripLeftPt m j :: mid ++ [stripRightPt m j])) ∧
      pathCost (stripLeftPt m j :: mid ++ [stripRightPt m j]) = stripTourCost m j pts := by
  by_cases hk : 0 < k
  · let q : Fin k → Plane := fun i ↦ pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i)
    obtain ⟨_, hmem, ⟨mid, hcons, hlast⟩, _, hcost⟩ :=
      stripInnerList_props hk q ((k - 1) / 3) (Nat.mul_div_le (k - 1) 3)
    refine ⟨q ⟨0, hk⟩ :: mid, ?_, ?_⟩
    · intro i
      have hqi := hmem ((Tuple.sort (fun t : Fin k ↦ pts t 0)).symm i)
      have hpt : q ((Tuple.sort (fun t : Fin k ↦ pts t 0)).symm i) = pts i := by simp [q]
      rw [hpt, hcons] at hqi
      simp only [List.mem_append, List.mem_cons] at hqi ⊢
      exact Or.inl (Or.inr hqi)
    · rw [List.cons_append, List.cons_append, pathCost_cons_cons, ← List.cons_append,
        pathCost_cons_append_singleton, hlast, ← hcons, hcost, stripTourCost_eq_of_pos m j hk]
      dsimp only [q]
      ring
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨[], fun i ↦ i.elim0, ?_⟩
    rw [stripTourCost_zero]
    simp only [List.cons_append, List.nil_append, pathCost_cons_cons,
      pathCost_singleton, add_zero, stripLeftPt_eq, stripRightPt_eq]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two]

/-- Nonnegativity of `stripTourCost`. -/
theorem stripTourCost_nonneg (m : ℕ) (j : Fin m) {k : ℕ} (pts : Fin k → Plane) :
    0 ≤ stripTourCost m j pts := by
  obtain ⟨mid, _, hcost⟩ := exists_stripPath_cover m j pts
  rw [← hcost]
  exact pathCost_nonneg _

/-- Deterministic upper bound `stripTourCost m j pts ≤ 1 + (k + 1) / m` for points in strip `j`. -/
theorem stripTourCost_le {m : ℕ} (hm : 1 ≤ m) (j : Fin m) {k : ℕ} {pts : Fin k → Plane}
    (hpts : ∀ i, pts i ∈ (stripRect m j).halfOpen) :
    stripTourCost m j pts ≤ 1 + ((k : ℝ) + 1) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  by_cases hk : 0 < k
  · rw [stripTourCost_eq_of_pos m j hk]
    let σ := Tuple.sort (fun t : Fin k ↦ pts t 0)
    let q : Fin k → Plane := fun i ↦ pts (σ i)
    have hq_mem : ∀ i : Fin k, q i ∈ (stripRect m j).halfOpen := fun i ↦ hpts (σ i)
    have hq_mono : ∀ {a b : Fin k}, a ≤ b → q a 0 ≤ q b 0 := fun hab ↦
      Tuple.monotone_sort (fun t : Fin k ↦ pts t 0) hab
    have hdy_q : ∀ i : Fin k, |q i 1 - (j.val : ℝ) / (m : ℝ)| ≤ 1 / (m : ℝ) := fun i ↦ by
      have hi := (Rect.mem_halfOpen_iff _).mp (hq_mem i)
      rw [stripRect_y0, stripRect_h] at hi
      have h1m : 0 ≤ 1 / (m : ℝ) := by positivity
      rw [abs_le]
      exact ⟨by linarith [hi.2.1], by linarith [hi.2.2]⟩
    have hdy_qq : ∀ a b : Fin k, |q a 1 - q b 1| ≤ 1 / (m : ℝ) := fun a b ↦ by
      have ha := (Rect.mem_halfOpen_iff _).mp (hq_mem a)
      have hb := (Rect.mem_halfOpen_iff _).mp (hq_mem b)
      rw [stripRect_y0, stripRect_h] at ha hb
      rw [abs_le]
      exact ⟨by linarith [ha.2.1, hb.2.2], by linarith [ha.2.2, hb.2.1]⟩
    have hleft : dist (stripLeftPt m j) (q ⟨0, hk⟩) ≤ q ⟨0, hk⟩ 0 + 1 / (m : ℝ) := by
      have h0 := (Rect.mem_halfOpen_iff _).mp (hq_mem ⟨0, hk⟩)
      rw [stripRect_x0, stripRect_w, zero_add] at h0
      have h1 := dist_plane_le_l1 (stripLeftPt m j) (q ⟨0, hk⟩)
      have hx : |(stripLeftPt m j) 0 - q ⟨0, hk⟩ 0| = q ⟨0, hk⟩ 0 := by
        rw [stripLeftPt_eq]; change |(0 : ℝ) - q ⟨0, hk⟩ 0| = _
        rw [zero_sub, abs_neg, abs_of_nonneg h0.1.1]
      have hy : |(stripLeftPt m j) 1 - q ⟨0, hk⟩ 1| ≤ 1 / (m : ℝ) := by
        rw [stripLeftPt_eq]; change |(j.val : ℝ) / (m : ℝ) - q ⟨0, hk⟩ 1| ≤ _
        rw [abs_sub_comm]; exact hdy_q ⟨0, hk⟩
      linarith
    have hright : dist (q ⟨k - 1, by omega⟩) (stripRightPt m j) ≤
        (1 - q ⟨k - 1, by omega⟩ 0) + 1 / (m : ℝ) := by
      have h0 := (Rect.mem_halfOpen_iff _).mp (hq_mem ⟨k - 1, by omega⟩)
      rw [stripRect_x0, stripRect_w, zero_add] at h0
      have h1 := dist_plane_le_l1 (q ⟨k - 1, by omega⟩) (stripRightPt m j)
      have hx : |q ⟨k - 1, by omega⟩ 0 - (stripRightPt m j) 0| = 1 - q ⟨k - 1, by omega⟩ 0 := by
        rw [stripRightPt_eq]; change |q ⟨k - 1, by omega⟩ 0 - 1| = _
        rw [abs_sub_comm, abs_of_nonneg (by linarith [h0.1.2])]
      have hy : |q ⟨k - 1, by omega⟩ 1 - (stripRightPt m j) 1| ≤ 1 / (m : ℝ) := by
        rw [stripRightPt_eq]; exact hdy_q _
      linarith
    have hmid : ∑ i : Fin (k - 1), dist (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩) ≤
        (q ⟨k - 1, by omega⟩ 0 - q ⟨0, hk⟩ 0) + ((k - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) := by
      have hterm : ∀ i : Fin (k - 1),
          dist (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩) ≤
            (q ⟨i.val + 1, by omega⟩ 0 - q ⟨i.val, by omega⟩ 0) + 1 / (m : ℝ) := fun i ↦ by
        have h1 := dist_plane_le_l1 (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩)
        have hle : q ⟨i.val, by omega⟩ 0 ≤ q ⟨i.val + 1, by omega⟩ 0 :=
          hq_mono (by simp [Fin.le_def])
        have hx : |q ⟨i.val, by omega⟩ 0 - q ⟨i.val + 1, by omega⟩ 0| =
            q ⟨i.val + 1, by omega⟩ 0 - q ⟨i.val, by omega⟩ 0 := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hdy_qq ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩]
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at hsum_le
      have htele : ∑ i : Fin (k - 1), (q ⟨i.val + 1, by omega⟩ 0 - q ⟨i.val, by omega⟩ 0) =
          q ⟨k - 1, by omega⟩ 0 - q ⟨0, hk⟩ 0 := by
        let f : ℕ → ℝ := fun t ↦ if h : t < k then q ⟨t, h⟩ 0 else 0
        have heq : ∑ i : Fin (k - 1), (q ⟨i.val + 1, by omega⟩ 0 - q ⟨i.val, by omega⟩ 0) =
            ∑ i ∈ Finset.range (k - 1), (f (i + 1) - f i) := by
          rw [← Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i) (k - 1)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [f, show i.val + 1 < k by omega, show i.val < k by omega]
        rw [heq, Finset.sum_range_sub f (k - 1)]
        simp [f, hk, show k - 1 < k by omega]
      linarith
    have hsav_nn : 0 ≤ ∑ b : Fin ((k - 1) / 3),
        fourPtSaving (q ⟨3 * b.val, by omega⟩) (q ⟨3 * b.val + 1, by omega⟩)
          (q ⟨3 * b.val + 2, by omega⟩) (q ⟨3 * b.val + 3, by omega⟩) :=
      Finset.sum_nonneg fun _ _ ↦ by rw [fourPtSaving_eq]; exact le_max_left _ _
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk]; simp
    have hcomb : 1 / (m : ℝ) + ((k - 1 : ℕ) : ℝ) * (1 / (m : ℝ)) + 1 / (m : ℝ) =
        ((k : ℝ) + 1) / (m : ℝ) := by
      rw [hk_cast]; ring
    dsimp only [q] at hleft hright hmid hsav_nn
    linarith
  · have hk0 : k = 0 := by omega
    subst hk0
    rw [stripTourCost_zero]
    have hpos : (0 : ℝ) ≤ ((0 : ℕ) + 1 : ℝ) / (m : ℝ) := by positivity
    linarith

/-- Measurability of `stripTourCost m j` on `Fin k → Plane`. -/
theorem measurable_stripTourCost (m : ℕ) (j : Fin m) (k : ℕ) :
    Measurable (stripTourCost m j (k := k)) := by
  by_cases hk : 0 < k
  · have hEq : stripTourCost m j (k := k) = fun pts : Fin k → Plane ↦
        let q : Fin k → Plane := fun i ↦ pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i)
        dist (stripLeftPt m j) (q ⟨0, hk⟩) +
          (∑ i : Fin (k - 1), dist (q ⟨i.val, by omega⟩) (q ⟨i.val + 1, by omega⟩)) +
          dist (q ⟨k - 1, by omega⟩) (stripRightPt m j) -
          ∑ b : Fin ((k - 1) / 3),
            fourPtSaving (q ⟨3 * b.val, by omega⟩) (q ⟨3 * b.val + 1, by omega⟩)
              (q ⟨3 * b.val + 2, by omega⟩) (q ⟨3 * b.val + 3, by omega⟩) :=
      funext fun pts ↦ stripTourCost_eq_of_pos m j hk pts
    rw [hEq]
    have hq_meas : ∀ i : Fin k, Measurable (fun pts : Fin k → Plane ↦
        pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i)) := fun i ↦ by
      have hcoord : ∀ a : Fin 2, Measurable (fun pts : Fin k → Plane ↦
          pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i) a) := fun a ↦ by
        let gx : (Fin k → Plane) → (Fin k → ℝ) := fun pts t ↦ pts t 0
        let gy : (Fin k → Plane) → (Fin k → ℝ) := fun pts t ↦ pts t a
        have hgx : Measurable gx :=
          measurable_pi_iff.mpr fun t ↦ (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable.comp
            (measurable_pi_apply t)
        have hgy : Measurable gy :=
          measurable_pi_iff.mpr fun t ↦ (EuclideanSpace.proj a).continuous.measurable.comp
            (measurable_pi_apply t)
        exact ((measurable_pi_apply i).comp (measurable_permuteBySort k)).comp (hgx.prodMk hgy)
      have heq : (fun pts : Fin k → Plane ↦ pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i)) =
          (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) ∘
            (fun pts a ↦ pts (Tuple.sort (fun t : Fin k ↦ pts t 0) i) a) := rfl
      rw [heq]
      exact (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable.comp (measurable_pi_iff.mpr hcoord)
    have hdist : ∀ f g : (Fin k → Plane) → Plane, Measurable f → Measurable g →
        Measurable (fun pts ↦ dist (f pts) (g pts)) := fun f g hf hg ↦
      continuous_dist.measurable.comp (hf.prodMk hg)
    refine (((hdist _ _ measurable_const (hq_meas _)).add
      (Finset.measurable_sum _ fun i _ ↦ hdist _ _ (hq_meas _) (hq_meas _))).add
      (hdist _ _ (hq_meas _) measurable_const)).sub
      (Finset.measurable_sum _ fun b _ ↦ ?_)
    simp_rw [fourPtSaving_eq]
    exact measurable_const.max
      (((hdist _ _ (hq_meas _) (hq_meas _)).add (hdist _ _ (hq_meas _) (hq_meas _))).sub
        ((hdist _ _ (hq_meas _) (hq_meas _)).add (hdist _ _ (hq_meas _) (hq_meas _))))
  · have hk0 : k = 0 := by omega
    subst hk0
    have hEq : stripTourCost m j (k := 0) = fun _ ↦ 1 := funext fun pts ↦ stripTourCost_zero m j pts
    rw [hEq]
    exact measurable_const

/-- Concatenation of the first `r ≤ m` strip lists. -/
private def stripChain {m : ℕ} (f : Fin m → List Plane) : (r : ℕ) → r ≤ m → List Plane
  | 0, _ => []
  | r + 1, hr => stripChain f r (by omega) ++ f ⟨r, hr⟩

/-- Deterministic serpentine chaining upper bound on `tspCostFin n x` from the `m` strip costs. -/
theorem tspCostFin_le_sum_stripTourCost {m n : ℕ} (hm : 1 ≤ m) (x : Fin n → Plane)
    (c : Fin n → Fin m) :
    tspCostFin n x ≤
      (∑ j : Fin m,
        let A := Finset.univ.filter fun t : Fin n ↦ c t = j
        stripTourCost m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1)) + 3 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hex : ∀ j : Fin m, ∃ mid : List Plane,
      (∀ t : Fin n, c t = j → x t ∈ (stripLeftPt m j :: mid ++ [stripRightPt m j])) ∧
      pathCost (stripLeftPt m j :: mid ++ [stripRightPt m j]) =
        let A := Finset.univ.filter fun t : Fin n ↦ c t = j
        stripTourCost m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1) := by
    intro j
    let A := Finset.univ.filter fun t : Fin n ↦ c t = j
    obtain ⟨mid, hcov, hcost⟩ :=
      exists_stripPath_cover m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1)
    refine ⟨mid, fun t ht ↦ ?_, hcost⟩
    have htA : t ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩
    simpa using hcov (A.equivFin ⟨t, htA⟩)
  choose mids hcov hcost using hex
  let stripL : Fin m → List Plane := fun j ↦
    if j.val % 2 = 0 then stripLeftPt m j :: mids j ++ [stripRightPt m j]
    else (stripLeftPt m j :: mids j ++ [stripRightPt m j]).reverse
  have hstripL_ne : ∀ j : Fin m, stripL j ≠ [] := fun j ↦ by
    dsimp only [stripL]; split_ifs <;> simp
  have hstripL_head : ∀ j : Fin m, (stripL j).head (hstripL_ne j) =
      if j.val % 2 = 0 then stripLeftPt m j else stripRightPt m j := fun j ↦ by
    dsimp only [stripL]
    split_ifs with hev
    · rfl
    · rw [List.head_reverse, List.getLast_append_singleton]
  have hstripL_last : ∀ j : Fin m, (stripL j).getLast (hstripL_ne j) =
      if j.val % 2 = 0 then stripRightPt m j else stripLeftPt m j := fun j ↦ by
    dsimp only [stripL]
    split_ifs with hev
    · exact List.getLast_append_singleton _
    · rw [List.getLast_reverse]; rfl
  have hstripL_cost : ∀ j : Fin m, pathCost (stripL j) =
      let A := Finset.univ.filter fun t : Fin n ↦ c t = j
      stripTourCost m j (fun i : Fin A.card ↦ x (A.equivFin.symm i).1) := fun j ↦ by
    dsimp only [stripL]
    split_ifs
    · exact hcost j
    · rw [pathCost_reverse]; exact hcost j
  have hchain_props : ∀ (r : ℕ) (hr : r ≤ m) (hr1 : 1 ≤ r),
      ∃ (hchain_ne : stripChain stripL r hr ≠ []),
        (stripChain stripL r hr).head hchain_ne = stripLeftPt m ⟨0, hm⟩ ∧
        (stripChain stripL r hr).getLast hchain_ne =
          (if (r - 1) % 2 = 0 then stripRightPt m ⟨r - 1, by omega⟩
           else stripLeftPt m ⟨r - 1, by omega⟩) ∧
        (∀ j : Fin m, j.val < r → ∀ p ∈ stripL j, p ∈ stripChain stripL r hr) ∧
        pathCost (stripChain stripL r hr) ≤
          (∑ j : Fin r, pathCost (stripL ⟨j.val, by omega⟩)) + ((r - 1 : ℕ) : ℝ) / (m : ℝ) := by
    intro r
    induction r with
    | zero => intro _ hr1; omega
    | succ r ih =>
      intro hr _
      by_cases hr0 : r = 0
      · subst hr0
        have hEq : stripChain stripL 1 hr = stripL ⟨0, hm⟩ := by simp [stripChain]
        refine ⟨by rw [hEq]; exact hstripL_ne ⟨0, hm⟩, ?_, ?_, ?_, ?_⟩
        · simpa [hEq] using hstripL_head ⟨0, hm⟩
        · simpa [hEq] using hstripL_last ⟨0, hm⟩
        · intro j hj p hp
          have hj0 : j = ⟨0, hm⟩ := Fin.ext (by change j.val = 0; omega)
          subst hj0; rwa [hEq]
        · simp [hEq]
      · obtain ⟨hne_r, hhd_r, hlt_r, hmem_r, hcost_r⟩ := ih (by omega) (by omega)
        have hne' : stripChain stripL (r + 1) hr ≠ [] := by simp [stripChain, hne_r]
        refine ⟨hne', ?_, ?_, ?_, ?_⟩
        · simp only [stripChain, List.head_append_of_ne_nil hne_r]; exact hhd_r
        · simp only [stripChain, List.getLast_append_of_ne_nil _ (hstripL_ne ⟨r, hr⟩)]
          simpa using hstripL_last ⟨r, hr⟩
        · intro j hj p hp
          simp only [stripChain, List.mem_append]
          by_cases hjr : j.val < r
          · exact Or.inl (hmem_r j hjr p hp)
          · have hjeq : j = ⟨r, hr⟩ := Fin.ext (by change j.val = r; omega)
            subst hjeq; exact Or.inr hp
        · have hjoin : pathCost (stripChain stripL r (by omega) ++ stripL ⟨r, hr⟩) =
              pathCost (stripChain stripL r (by omega)) +
                dist ((stripChain stripL r (by omega)).getLast hne_r)
                  ((stripL ⟨r, hr⟩).head (hstripL_ne ⟨r, hr⟩)) +
                pathCost (stripL ⟨r, hr⟩) := by
            let u := (stripChain stripL r (by omega)).dropLast
            let lu := (stripChain stripL r (by omega)).getLast hne_r
            have hu : stripChain stripL r (by omega) = u ++ [lu] :=
              (List.dropLast_append_getLast hne_r).symm
            obtain ⟨h2, t2, ht2⟩ := List.exists_cons_of_ne_nil (hstripL_ne ⟨r, hr⟩)
            have hhead_eq : (stripL ⟨r, hr⟩).head (hstripL_ne ⟨r, hr⟩) = h2 := by simp [ht2]
            change pathCost (stripChain stripL r (by omega) ++ stripL ⟨r, hr⟩) =
              pathCost (stripChain stripL r (by omega)) + dist lu
                ((stripL ⟨r, hr⟩).head (hstripL_ne ⟨r, hr⟩)) + pathCost (stripL ⟨r, hr⟩)
            rw [hhead_eq, hu, ht2, List.append_assoc, List.singleton_append,
              pathCost_append_cons, pathCost_cons_cons]
            ring
          have hstep_dist : dist ((stripChain stripL r (by omega)).getLast hne_r)
              ((stripL ⟨r, hr⟩).head (hstripL_ne ⟨r, hr⟩)) = 1 / (m : ℝ) := by
            rw [hlt_r, hstripL_head]
            have hdist_y : ∀ x0 : ℝ,
                dist (!₂[x0, ((r - 1 : ℕ) : ℝ) / (m : ℝ)] : Plane)
                  (!₂[x0, (r : ℝ) / (m : ℝ)] : Plane) = 1 / (m : ℝ) := fun x0 ↦ by
              rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
              simp only [Fin.sum_univ_two, PiLp.sub_apply, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_self, zero_pow
                (by norm_num : 2 ≠ 0), zero_add, Real.norm_eq_abs, sq_abs]
              have hsub : ((r - 1 : ℕ) : ℝ) / (m : ℝ) - (r : ℝ) / (m : ℝ) = -(1 / (m : ℝ)) := by
                have h1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
                  rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
                rw [h1]; ring
              rw [hsub, neg_sq, Real.sqrt_sq (by positivity)]
            by_cases hev : r % 2 = 0
            · have hodd : ¬ (r - 1) % 2 = 0 := by omega
              simp only [hev, hodd, ↓reduceIte, stripLeftPt_eq]
              exact hdist_y 0
            · have hev1 : (r - 1) % 2 = 0 := by omega
              simp only [hev, hev1, ↓reduceIte, stripRightPt_eq]
              exact hdist_y 1
          change pathCost (stripChain stripL r (by omega) ++ stripL ⟨r, hr⟩) ≤ _
          rw [hjoin, hstep_dist, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          have hr_cast : ((r : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
          have hdiv : ((r : ℕ) : ℝ) / (m : ℝ) =
              ((r - 1 : ℕ) : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
            rw [hr_cast, add_div]
          have h1 : (r + 1 - 1 : ℕ) = r := by omega
          rw [h1, hdiv]
          linarith
  obtain ⟨hne_m, hhd_m, hlt_m, hmem_m, hcost_m⟩ := hchain_props m le_rfl hm
  have hcov_all : ∀ p ∈ Finset.univ.image x, p ∈ stripChain stripL m le_rfl := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp
    refine hmem_m (c t) (c t).isLt (x t) ?_
    have h1 := hcov (c t) t rfl
    dsimp only [stripL]
    split_ifs
    · exact h1
    · rwa [List.mem_reverse]
  rw [tspCostFin_eq]
  have hle_cyc : tspCost (Finset.univ.image x) ≤ cycleCost (stripChain stripL m le_rfl) :=
    tspCost_le_cycleCost_of_subset hcov_all
  have hcyc_le : cycleCost (stripChain stripL m le_rfl) ≤
      pathCost (stripChain stripL m le_rfl) + 2 := by
    obtain ⟨a, as, ha⟩ := List.exists_cons_of_ne_nil hne_m
    have ha_eq : a = stripLeftPt m ⟨0, hm⟩ := by simpa [ha] using hhd_m
    cases as with
    | nil =>
      rw [ha, cycleCost_singleton, pathCost_singleton]; norm_num
    | cons b bs =>
      rw [ha, cycleCost_cons_cons, pathCost_cons_append_singleton]
      have hlast_eq : (a :: b :: bs).getLast (List.cons_ne_nil _ _) =
          (stripChain stripL m le_rfl).getLast hne_m := by simp [ha]
      rw [hlast_eq, hlt_m, ha_eq]
      have hdist_le2 : ∀ q : Plane, q 0 ∈ Set.Icc (0 : ℝ) 1 → q 1 ∈ Set.Icc (0 : ℝ) 1 →
          dist q (stripLeftPt m ⟨0, hm⟩) ≤ 2 := fun q hq0 hq1 ↦ by
        have h1 := dist_plane_le_l1 q (stripLeftPt m ⟨0, hm⟩)
        have hx : |q 0 - (stripLeftPt m ⟨0, hm⟩) 0| ≤ 1 := by
          rw [stripLeftPt_eq]
          simp only [Matrix.cons_val_zero, sub_zero]
          rw [abs_of_nonneg hq0.1]; exact hq0.2
        have hy : |q 1 - (stripLeftPt m ⟨0, hm⟩) 1| ≤ 1 := by
          rw [stripLeftPt_eq]
          simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Nat.cast_zero, zero_div,
            sub_zero]
          rw [abs_of_nonneg hq1.1]; exact hq1.2
        linarith
      have hlast_bd : dist (if (m - 1) % 2 = 0 then stripRightPt m ⟨m - 1, by omega⟩
          else stripLeftPt m ⟨m - 1, by omega⟩) (stripLeftPt m ⟨0, hm⟩) ≤ 2 := by
        have hm1 : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [div_le_one hm_pos]; exact_mod_cast Nat.sub_le m 1
        split_ifs
        · rw [stripRightPt_eq]
          refine hdist_le2 _ ?_ ?_
          · simp
          · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
            exact ⟨by positivity, hm1⟩
        · rw [stripLeftPt_eq]
          refine hdist_le2 _ ?_ ?_
          · simp
          · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Icc]
            exact ⟨by positivity, hm1⟩
      linarith
  have hm_frac : ((m - 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_pos]; exact_mod_cast Nat.sub_le m 1
  simp_rw [hstripL_cost] at hcost_m
  linarith

end SerpentineStripTour

end Papers.arxiv_2109_06958
