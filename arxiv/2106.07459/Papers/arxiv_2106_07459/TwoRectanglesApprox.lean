module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Dumitrescu, Josef Tkadlec, "Piercing
   All Translates of a Set of Axis-Parallel Rectangles", arXiv:2106.07459,
   https://arxiv.org/abs/2106.07459. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2106_07459.TwoRectangles

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Corollary 1: Constant-Time 1.086-Approximation for Two Rectangles

Formalization of Corollary 1 (`cor:two`, `main.tex:330-334, 553-563`) of *Piercing All Translates
of a Set of Axis-Parallel Rectangles* (`arXiv:2106.07459`) by Adrian Dumitrescu and Josef Tkadlec.

## Main definitions

- `Papers.arxiv_2106_07459.twoRectApproxAlg`: `O(1)`-time `TimeM`-instrumented approximation
  algorithm for any pair `{R₁, R₂}` of axis-parallel rectangles.

## Main results

- `Papers.arxiv_2106_07459.cor_two_ratio_bound`, `cor_two_ratio_attained`, `cor_two_const_lt`:
  exact worst-case approximation ratio `(5 - 2√2) / 2 < 1.086`, attained at `k = 2`,
  `x = y = √2 - 1`.
- `Papers.arxiv_2106_07459.corollary_two`: Corollary 1 (`cor:two`), proving that
  `twoRectApproxAlg R₁ R₂` runs in at most `4` steps and outputs an `{R₁, R₂}`-piercing lattice
  with density at most `(5 / 2 - √2) * π_T({R₁, R₂}) ≤ 1.086 * π_T({R₁, R₂})`.
-/

public section

open scoped ENNReal Pointwise
open Cslib.Algorithms.Lean

namespace Papers.arxiv_2106_07459

/-- Exact worst-case ratio bound for Corollary 1 (`main.tex:555-557`): for all `k ≥ 2` and
`x, y ∈ [0, 1)`, `(k + x y) / max(k, k + x y - ((k - 1)/k)(1 - x)(1 - y)) ≤ (5 - 2√2) / 2`. -/
public theorem cor_two_ratio_bound {k : ℝ} (hk : 2 ≤ k) {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    (k + x * y) / max k (k + x * y - (k - 1) / k * (1 - x) * (1 - y)) ≤
      (5 - 2 * Real.sqrt 2) / 2 := by
  have hkpos : 0 < k := by linarith
  have hmax_pos : 0 < max k (k + x * y - (k - 1) / k * (1 - x) * (1 - y)) :=
    lt_of_lt_of_le hkpos (le_max_left _ _)
  rw [div_le_iff₀ hmax_pos]
  let t : ℝ := Real.sqrt 2 - 1
  let α : ℝ := (5 - 2 * Real.sqrt 2) / 2
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht_pos : 0 < t := by
    dsimp only [t]
    nlinarith [Real.sqrt_nonneg 2]
  have hα_pos : 0 < α := by
    dsimp only [α]
    nlinarith [Real.sqrt_nonneg 2]
  have hα_sub : α - 1 = t ^ 2 / 2 := by
    dsimp only [α, t]
    nlinarith [hsq2]
  have h1t_sq : (1 - t) ^ 2 = 2 * t ^ 2 := by
    dsimp only [t]
    nlinarith [hsq2]
  by_cases hcase : x * y ≤ t ^ 2 / 2 * k
  · have h1 : k + x * y ≤ α * k := by nlinarith
    exact le_trans h1 (mul_le_mul_of_nonneg_left (le_max_left _ _) hα_pos.le)
  · push Not at hcase
    let u : ℝ := Real.sqrt (x * y)
    have hxy_nn : 0 ≤ x * y := mul_nonneg hx0 hy0
    have hu_sq : u ^ 2 = x * y := Real.sq_sqrt hxy_nn
    have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
    have hu_le1 : u ≤ 1 := by
      have : u ^ 2 ≤ 1 ^ 2 := by nlinarith
      nlinarith
    have hu_gt_t : t < u := by
      have ht2 : t ^ 2 < u ^ 2 := by nlinarith
      nlinarith
    have h1u_le : (1 - u) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith
    have hprod_le : (1 - x) * (1 - y) ≤ 2 * t ^ 2 := by
      have hamgm : 2 * u ≤ x + y := by
        have hsq : 0 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := sq_nonneg _
        have hmul_rt : Real.sqrt x * Real.sqrt y = u := (Real.sqrt_mul hx0 y).symm
        nlinarith [Real.sq_sqrt hx0, Real.sq_sqrt hy0]
      have h1 : (1 - x) * (1 - y) ≤ (1 - u) ^ 2 := by nlinarith [hu_sq]
      linarith
    have hk_ineq : (k - 1) / k * 2 ≤ k / 2 := by
      rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ hkpos (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    have hstep1 : α * ((k - 1) / k * (1 - x) * (1 - y)) ≤ α * (t ^ 2 / 2 * k) := by
      have hnonneg : 0 ≤ (k - 1) / k := div_nonneg (by linarith) hkpos.le
      have hmul1 : (k - 1) / k * (1 - x) * (1 - y) ≤ (k - 1) / k * (2 * t ^ 2) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hprod_le hnonneg
      have hmul2 : (k - 1) / k * (2 * t ^ 2) ≤ t ^ 2 / 2 * k := by
        have heq1 : (k - 1) / k * (2 * t ^ 2) = ((k - 1) / k * 2) * t ^ 2 := by ring
        have heq2 : t ^ 2 / 2 * k = (k / 2) * t ^ 2 := by ring
        rw [heq1, heq2]
        exact mul_le_mul_of_nonneg_right hk_ineq (sq_nonneg t)
      exact mul_le_mul_of_nonneg_left (le_trans hmul1 hmul2) hα_pos.le
    have hstep2 : α * (t ^ 2 / 2 * k) < (α - 1) * (k + x * y) := by
      have hkx : α * k < k + x * y := by
        rw [show α * k = k + (α - 1) * k by ring, hα_sub]
        linarith
      have hpos_sub : 0 < α - 1 := by
        rw [hα_sub]
        positivity
      rw [← hα_sub, show α * ((α - 1) * k) = (α - 1) * (α * k) by ring]
      exact mul_lt_mul_of_pos_left hkx hpos_sub
    have h2 : k + x * y ≤ α * (k + x * y - (k - 1) / k * (1 - x) * (1 - y)) := by
      linarith
    exact le_trans h2 (mul_le_mul_of_nonneg_left (le_max_right _ _) hα_pos.le)

/-- Sharpness of the Corollary 1 bound (`main.tex:560-561`): equality `(5 - 2√2) / 2` is attained
at `k = 2` and `x = y = √2 - 1`. -/
public theorem cor_two_ratio_attained :
    let x : ℝ := Real.sqrt 2 - 1
    (2 + x * x) / max (2 : ℝ) (2 + x * x - (2 - 1) / 2 * (1 - x) * (1 - x)) =
      (5 - 2 * Real.sqrt 2) / 2 := by
  intro x
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hxsq : x * x = 3 - 2 * Real.sqrt 2 := by
    dsimp only [x]
    nlinarith [hsq2]
  have h1xsq : (1 - x) * (1 - x) = 6 - 4 * Real.sqrt 2 := by
    dsimp only [x]
    nlinarith [hsq2]
  have hhalf : (2 - 1 : ℝ) / 2 = 1 / 2 := by norm_num
  have hval : 2 + x * x - (2 - 1) / 2 * (1 - x) * (1 - x) = 2 := by
    rw [hhalf, mul_assoc (1 / 2 : ℝ), h1xsq, hxsq]
    ring
  rw [hval, max_self, hxsq]
  ring

/-- Numerical bound `(5 / 2 - √2) < 1.086` (`main.tex:332-333, 557`). -/
public theorem cor_two_const_lt : (5 / 2 : ℝ) - Real.sqrt 2 < 1.086 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt : (1.414 : ℝ) < Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-- Explicit `O(1)`-time algorithm returning a piercing lattice for a normalized pair
`{R_{w × 1}, R_{1 × h}}` (`w, h ≥ 1`). -/
private noncomputable def normalizedPairLatticeAlg (w h : ℝ) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    TimeM ℕ LatticeBasis := by
  classical
  exact
    TimeM.tick 1 >>= fun _ ↦
    if hne : ⌊w⌋ ≠ ⌊h⌋ then
      TimeM.tick 1 >>= fun _ ↦
      if hlt : ⌊h⌋ < ⌊w⌋ then
        pure (lattice1 h hh)
      else
        let b := lattice1 w hw
        pure ⟨swapPlane b.u, swapPlane b.v, by
          simp only [swapPlane_zero, swapPlane_one]
          have hdet := b.det_ne_zero
          intro h0
          exact hdet (by linarith)⟩
    else
      TimeM.tick 1 >>= fun _ ↦
      let k : ℕ := Int.toNat ⌊w⌋
      have hk : 1 ≤ k := by
        have h1 : (1 : ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by exact_mod_cast hw)
        omega
      let b2 := lattice2 k hk
      let b3 := lattice3 k hk w h hw hh
      if b2.area ≥ b3.area then pure b2 else pure b3

private lemma normalizedPairLatticeAlg_time {w h : ℝ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    (normalizedPairLatticeAlg w h hw hh).time ≤ 2 := by
  classical
  dsimp only [normalizedPairLatticeAlg]
  split_ifs <;> simp [TimeM.time_bind, TimeM.time_tick]

private lemma normalizedPairLatticeAlg_spec {w h : ℝ} (hw : 1 ≤ w) (hh : 1 ≤ h) :
    let b := (normalizedPairLatticeAlg w h hw hh).ret
    IsPiercing {axisRectSet w 1, axisRectSet 1 h} b.toSet ∧
      lowerDensity b.toSet ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * pairPiercingDensity w h := by
  classical
  have hconst_ge1 : (1 : ℝ) ≤ 5 / 2 - Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hconst_pos : (0 : ℝ) < 5 / 2 - Real.sqrt 2 := by linarith
  dsimp only [normalizedPairLatticeAlg]
  split_ifs with hne hlt hcmp
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hab : (⌊h⌋ : ℝ) + 1 ≤ w := by
      have h1 : ⌊h⌋ + 1 ≤ ⌊w⌋ := Int.add_one_le_iff.mpr hlt
      have h1R : (⌊h⌋ : ℝ) + 1 ≤ ⌊w⌋ := by exact_mod_cast h1
      exact le_trans h1R (Int.floor_le w)
    have hpierce := lattice1_isPiercing hh hab
    refine ⟨hpierce, ?_⟩
    have harea := (theorem_two_part_i hw hh hne).1
    have hba : h ≤ w := le_trans (Int.lt_floor_add_one h).le hab
    rw [min_eq_right hba, pairPiercingArea_eq] at harea
    have hden_eq : pairPiercingDensity w h = ENNReal.ofReal h⁻¹ := by
      have hinv := congrArg Inv.inv harea
      rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (by linarith)] at hinv
      exact hinv
    rw [lowerDensity_latticeBasis, lattice1_area, hden_eq]
    calc
      ENNReal.ofReal h⁻¹ = 1 * ENNReal.ofReal h⁻¹ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * ENNReal.ofReal h⁻¹ :=
          mul_le_mul_left
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconst_ge1) _
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    have hlt' : ⌊w⌋ < ⌊h⌋ := lt_of_le_of_ne (not_lt.mp hlt) hne
    have hba : (⌊w⌋ : ℝ) + 1 ≤ h := by
      have h1 : ⌊w⌋ + 1 ≤ ⌊h⌋ := Int.add_one_le_iff.mpr hlt'
      have h1R : (⌊w⌋ : ℝ) + 1 ≤ ⌊h⌋ := by exact_mod_cast h1
      exact le_trans h1R (Int.floor_le h)
    have hwb : w ≤ h := le_trans (Int.lt_floor_add_one w).le hba
    let b0 := lattice1 w hw
    let b : LatticeBasis := ⟨swapPlane b0.u, swapPlane b0.v, by
      simp only [swapPlane_zero, swapPlane_one]
      intro h0; exact b0.det_ne_zero (by linarith)⟩
    have hb_set : b.toSet = swapPlane '' b0.toSet := by
      ext p
      rw [b.mem_toSet_iff]
      constructor
      · rintro ⟨m, n, rfl⟩
        refine ⟨m • b0.u + n • b0.v, (b0.mem_toSet_iff _).mpr ⟨m, n, rfl⟩, ?_⟩
        simp [b, map_add, map_zsmul]
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨m, n, rfl⟩ := (b0.mem_toSet_iff _).mp hq
        exact ⟨m, n, by simp [b, map_add, map_zsmul]⟩
    have hb_area : b.area = w := by
      rw [LatticeBasis.area_eq, LatticeBasis.det_eq]
      have hdet : b.u 0 * b.v 1 - b.u 1 * b.v 0 = -b0.det := by
        simp only [b, swapPlane_zero, swapPlane_one, LatticeBasis.det_eq]; ring
      rw [hdet, abs_neg, ← LatticeBasis.area_eq, lattice1_area]
    have hpierce : IsPiercing {axisRectSet w 1, axisRectSet 1 h} b.toSet := by
      rw [isPiercing_iff, hb_set]
      intro S hS x
      have h0 := isPiercing_iff.mp (lattice1_isPiercing hw hba)
      rcases hS with rfl | rfl
      · obtain ⟨p, hpL, hp⟩ := h0 (axisRectSet 1 w) (by simp) (swapPlane x)
        refine ⟨swapPlane p, ⟨p, hpL, rfl⟩, ?_⟩
        rw [mem_vadd_axisRectSet_iff] at hp ⊢
        simpa using And.symm hp
      · obtain ⟨p, hpL, hp⟩ := h0 (axisRectSet h 1) (by simp) (swapPlane x)
        refine ⟨swapPlane p, ⟨p, hpL, rfl⟩, ?_⟩
        rw [mem_vadd_axisRectSet_iff] at hp ⊢
        simpa using And.symm hp
    refine ⟨hpierce, ?_⟩
    have harea := (theorem_two_part_i hw hh hne).1
    rw [min_eq_left hwb, pairPiercingArea_eq] at harea
    have hden_eq : pairPiercingDensity w h = ENNReal.ofReal w⁻¹ := by
      have hinv := congrArg Inv.inv harea
      rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (by linarith)] at hinv
      exact hinv
    rw [lowerDensity_latticeBasis, hb_area, hden_eq]
    calc
      ENNReal.ofReal w⁻¹ = 1 * ENNReal.ofReal w⁻¹ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * ENNReal.ofReal w⁻¹ :=
          mul_le_mul_left
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconst_ge1) _
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    push Not at hne
    let k : ℕ := Int.toNat ⌊w⌋
    have hkw : ⌊w⌋ = (k : ℤ) := by
      have h1 : (0 : ℤ) ≤ ⌊w⌋ := Int.floor_nonneg.mpr (by linarith)
      exact (Int.toNat_of_nonneg h1).symm
    have hkh : ⌊h⌋ = (k : ℤ) := hne.symm.trans hkw
    have hk : 1 ≤ k := by
      have h1 : (1 : ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by exact_mod_cast hw)
      omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    let x : ℝ := w - (k : ℝ)
    let y : ℝ := h - (k : ℝ)
    have hx0 : 0 ≤ x := by
      have : (k : ℝ) ≤ w := by rw [← Int.cast_natCast, ← hkw]; exact Int.floor_le w
      dsimp only [x]; linarith
    have hx1 : x < 1 := by
      have : w < (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one w; rw [hkw] at this; exact_mod_cast this
      dsimp only [x]; linarith
    have hy0 : 0 ≤ y := by
      have : (k : ℝ) ≤ h := by rw [← Int.cast_natCast, ← hkh]; exact Int.floor_le h
      dsimp only [y]; linarith
    have hy1 : y < 1 := by
      have : h < (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one h; rw [hkh] at this; exact_mod_cast this
      dsimp only [y]; linarith
    have hpierce := lattice2_isPiercing hk (w := w) (h := h) (by dsimp only [x] at hx0; linarith)
      (by dsimp only [y] at hy0; linarith)
    refine ⟨hpierce, ?_⟩
    have hupper := (theorem_two hw hh).2 k hk hkw hkh
    have hden_lo : ENNReal.ofReal ((k : ℝ) + x * y)⁻¹ ≤ pairPiercingDensity w h := by
      have hkxy_pos : 0 < (k : ℝ) + x * y := by nlinarith
      have hinv := ENNReal.inv_le_inv.mpr hupper.2.2
      rw [pairPiercingArea_eq, inv_inv, ← ENNReal.ofReal_inv_of_pos hkxy_pos] at hinv
      exact hinv
    have hrat : ((k : ℝ) + x * y) / (k : ℝ) ≤ 5 / 2 - Real.sqrt 2 := by
      by_cases hk1 : k = 1
      · have harea3 : (lattice3 k hk w h hw hh).area = 1 + x * y := by
          rw [lattice3_area]; dsimp only [x, y]; rw [hk1]; simp only [Nat.cast_one, div_one]
        have harea2 : (lattice2 k hk).area = 1 := by rw [lattice2_area, hk1]; simp
        have hxy0 : x * y = 0 := by linarith [hcmp, harea3, harea2, mul_nonneg hx0 hy0]
        rw [hk1, hxy0]; norm_num; linarith
      · have hk2 : (2 : ℝ) ≤ k := by
          have : 2 ≤ k := by omega
          exact_mod_cast this
        have hmax_eq : max (k : ℝ) ((k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y)) =
            (k : ℝ) := by
          refine max_eq_left ?_
          have h2 : (lattice2 k hk).area = k := lattice2_area hk
          have h3 : (lattice3 k hk w h hw hh).area =
              (k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y) := by
            rw [lattice3_area]
            have hw' : w = (k : ℝ) + x := by dsimp only [x]; ring
            have hh' : h = (k : ℝ) + y := by dsimp only [y]; ring
            rw [hw', hh', lattice3_area_eq hk x y]
          linarith [hcmp]
        have hb := cor_two_ratio_bound hk2 hx0 hx1 hy0 hy1
        rw [hmax_eq] at hb
        linarith
    rw [lowerDensity_latticeBasis, lattice2_area]
    calc
      ENNReal.ofReal (k : ℝ)⁻¹
        ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * ENNReal.ofReal ((k : ℝ) + x * y)⁻¹ := by
          rw [← ENNReal.ofReal_mul hconst_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hkxy_pos : 0 < (k : ℝ) + x * y := by nlinarith
          have hkpos : (0 : ℝ) < k := by linarith
          rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hkpos hkxy_pos]
          have := (div_le_iff₀ hkpos).mp hrat
          nlinarith
      _ ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * pairPiercingDensity w h :=
          mul_le_mul_right hden_lo _
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
    push Not at hne hcmp
    let k : ℕ := Int.toNat ⌊w⌋
    have hkw : ⌊w⌋ = (k : ℤ) := by
      have h1 : (0 : ℤ) ≤ ⌊w⌋ := Int.floor_nonneg.mpr (by linarith)
      exact (Int.toNat_of_nonneg h1).symm
    have hkh : ⌊h⌋ = (k : ℤ) := hne.symm.trans hkw
    have hk : 1 ≤ k := by
      have h1 : (1 : ℤ) ≤ ⌊w⌋ := Int.le_floor.mpr (by exact_mod_cast hw)
      omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    let x : ℝ := w - (k : ℝ)
    let y : ℝ := h - (k : ℝ)
    have hx0 : 0 ≤ x := by
      have : (k : ℝ) ≤ w := by rw [← Int.cast_natCast, ← hkw]; exact Int.floor_le w
      dsimp only [x]; linarith
    have hx1 : x < 1 := by
      have : w < (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one w; rw [hkw] at this; exact_mod_cast this
      dsimp only [x]; linarith
    have hy0 : 0 ≤ y := by
      have : (k : ℝ) ≤ h := by rw [← Int.cast_natCast, ← hkh]; exact Int.floor_le h
      dsimp only [y]; linarith
    have hy1 : y < 1 := by
      have : h < (k : ℝ) + 1 := by
        have := Int.lt_floor_add_one h; rw [hkh] at this; exact_mod_cast this
      dsimp only [y]; linarith
    let b3 := lattice3 k hk w h hw hh
    have hpierce : IsPiercing {axisRectSet w 1, axisRectSet 1 h} b3.toSet :=
      lattice3_isPiercing hk (by dsimp only [x] at hx0; linarith)
        (by dsimp only [x] at hx1; linarith) (by dsimp only [y] at hy0; linarith)
        (by dsimp only [y] at hy1; linarith)
    refine ⟨hpierce, ?_⟩
    have hupper := (theorem_two hw hh).2 k hk hkw hkh
    have hden_lo : ENNReal.ofReal ((k : ℝ) + x * y)⁻¹ ≤ pairPiercingDensity w h := by
      have hkxy_pos : 0 < (k : ℝ) + x * y := by nlinarith
      have hinv := ENNReal.inv_le_inv.mpr hupper.2.2
      rw [pairPiercingArea_eq, inv_inv, ← ENNReal.ofReal_inv_of_pos hkxy_pos] at hinv
      exact hinv
    have hb3_area : b3.area = (k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y) := by
      dsimp only [b3]
      rw [lattice3_area]
      have hw' : w = (k : ℝ) + x := by dsimp only [x]; ring
      have hh' : h = (k : ℝ) + y := by dsimp only [y]; ring
      rw [hw', hh', lattice3_area_eq hk x y]
    have hrat : ((k : ℝ) + x * y) / b3.area ≤ 5 / 2 - Real.sqrt 2 := by
      by_cases hk1 : k = 1
      · have hEq : b3.area = (k : ℝ) + x * y := by
          rw [hb3_area, hk1]; simp
        rw [hEq, div_self (by nlinarith : (k : ℝ) + x * y ≠ 0)]
        exact hconst_ge1
      · have hk2 : (2 : ℝ) ≤ k := by
          have : 2 ≤ k := by omega
          exact_mod_cast this
        have hmax_eq : max (k : ℝ) ((k : ℝ) + x * y - ((k : ℝ) - 1) / k * (1 - x) * (1 - y)) =
            b3.area := by
          rw [← hb3_area]
          refine max_eq_right ?_
          have h2 : (lattice2 k hk).area = k := lattice2_area hk
          linarith [hcmp]
        have hb := cor_two_ratio_bound hk2 hx0 hx1 hy0 hy1
        rw [hmax_eq] at hb
        linarith
    rw [lowerDensity_latticeBasis]
    calc
      ENNReal.ofReal b3.area⁻¹
        ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * ENNReal.ofReal ((k : ℝ) + x * y)⁻¹ := by
          rw [← ENNReal.ofReal_mul hconst_pos.le]
          refine ENNReal.ofReal_le_ofReal ?_
          have hkxy_pos : 0 < (k : ℝ) + x * y := by nlinarith
          have hb3_pos : 0 < b3.area := b3.area_pos
          rw [inv_eq_one_div, ← div_eq_mul_inv, div_le_div_iff₀ hb3_pos hkxy_pos]
          have := (div_le_iff₀ hb3_pos).mp hrat
          nlinarith
      _ ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * pairPiercingDensity w h :=
          mul_le_mul_right hden_lo _

/-- `O(1)`-time `TimeM`-instrumented approximation algorithm for Corollary 1 (`cor:two`,
`main.tex:330-334`) taking any two axis-parallel rectangles `R₁, R₂` and outputting an explicit
`{R₁, R₂}`-piercing lattice basis. -/
public noncomputable def twoRectApproxAlg (R₁ R₂ : AxisRect) : TimeM ℕ LatticeBasis := by
  classical
  exact
    TimeM.tick 1 >>= fun _ ↦
    if h1 : R₁.width ≤ R₂.width ∧ R₁.height ≤ R₂.height then
      pure (rectLattice R₁.width R₁.height R₁.width_pos R₁.height_pos)
    else if h2 : R₂.width ≤ R₁.width ∧ R₂.height ≤ R₁.height then
      pure (rectLattice R₂.width R₂.height R₂.width_pos R₂.height_pos)
    else if h3 : R₂.width ≤ R₁.width ∧ R₁.height ≤ R₂.height then
      have hw : 1 ≤ R₁.width / R₂.width := (one_le_div R₂.width_pos).mpr h3.1
      have hh : 1 ≤ R₂.height / R₁.height := (one_le_div R₁.height_pos).mpr h3.2
      normalizedPairLatticeAlg (R₁.width / R₂.width) (R₂.height / R₁.height) hw hh >>= fun b ↦
      TimeM.tick 1 >>= fun _ ↦
      pure (b.scale R₂.width R₁.height R₂.width_pos.ne' R₁.height_pos.ne')
    else
      have h4 : R₁.width ≤ R₂.width ∧ R₂.height ≤ R₁.height := by
        constructor <;> by_contra hlt <;> push Not at hlt
        · exact h2 ⟨hlt.le, by by_contra h'; push Not at h'; exact h3 ⟨hlt.le, h'.le⟩⟩
        · exact h1 ⟨by by_contra h'; push Not at h'; exact h3 ⟨h'.le, hlt.le⟩, hlt.le⟩
      have hw : 1 ≤ R₂.width / R₁.width := (one_le_div R₁.width_pos).mpr h4.1
      have hh : 1 ≤ R₁.height / R₂.height := (one_le_div R₂.height_pos).mpr h4.2
      normalizedPairLatticeAlg (R₂.width / R₁.width) (R₁.height / R₂.height) hw hh >>= fun b ↦
      TimeM.tick 1 >>= fun _ ↦
      pure (b.scale R₁.width R₂.height R₁.width_pos.ne' R₂.height_pos.ne')

public theorem twoRectApproxAlg_time_le (R₁ R₂ : AxisRect) :
    (twoRectApproxAlg R₁ R₂).time ≤ 4 := by
  classical
  dsimp only [twoRectApproxAlg]
  split_ifs with h1 h2 h3
  · simp [TimeM.time_tick]
  · simp [TimeM.time_tick]
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have := normalizedPairLatticeAlg_time
      (w := R₁.width / R₂.width) (h := R₂.height / R₁.height)
      ((one_le_div R₂.width_pos).mpr h3.1) ((one_le_div R₁.height_pos).mpr h3.2)
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have h4 : R₁.width ≤ R₂.width ∧ R₂.height ≤ R₁.height := by
      constructor <;> by_contra hlt <;> push Not at hlt
      · exact h2 ⟨hlt.le, by by_contra h'; push Not at h'; exact h3 ⟨hlt.le, h'.le⟩⟩
      · exact h1 ⟨by by_contra h'; push Not at h'; exact h3 ⟨h'.le, hlt.le⟩, hlt.le⟩
    have := normalizedPairLatticeAlg_time
      (w := R₂.width / R₁.width) (h := R₁.height / R₂.height)
      ((one_le_div R₁.width_pos).mpr h4.1) ((one_le_div R₂.height_pos).mpr h4.2)
    omega

/-- Corollary 1 (`cor:two`, `main.tex:330-334`): given two axis-parallel rectangles `R₁, R₂`,
`twoRectApproxAlg R₁ R₂` runs in `O(1)` time (`≤ 4` steps) and outputs a `{R₁, R₂}`-piercing
lattice with density at most `(5 / 2 - √2) * π_T({R₁, R₂}) ≤ 1.086 * π_T({R₁, R₂})`. -/
public theorem corollary_two (R₁ R₂ : AxisRect) :
    let run := twoRectApproxAlg R₁ R₂
    let b := run.ret
    run.time ≤ 4 ∧
      IsLattice b.toSet ∧
      IsPiercing {R₁.toSet, R₂.toSet} b.toSet ∧
      piercingDensity {R₁.toSet, R₂.toSet} ≤ lowerDensity b.toSet ∧
      lowerDensity b.toSet ≤
        ENNReal.ofReal (5 / 2 - Real.sqrt 2) * piercingDensity {R₁.toSet, R₂.toSet} ∧
      lowerDensity b.toSet ≤
        ENNReal.ofReal 1.086 * piercingDensity {R₁.toSet, R₂.toSet} := by
  classical
  have hconst_ge1 : (1 : ℝ) ≤ 5 / 2 - Real.sqrt 2 := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have h1086 : ENNReal.ofReal (5 / 2 - Real.sqrt 2) ≤ ENNReal.ofReal 1.086 :=
    ENNReal.ofReal_le_ofReal cor_two_const_lt.le
  have htime := twoRectApproxAlg_time_le R₁ R₂
  have hmain : IsPiercing {R₁.toSet, R₂.toSet} (twoRectApproxAlg R₁ R₂).ret.toSet ∧
      lowerDensity (twoRectApproxAlg R₁ R₂).ret.toSet ≤
        ENNReal.ofReal (5 / 2 - Real.sqrt 2) * piercingDensity {R₁.toSet, R₂.toSet} := by
    have hscale_case : ∀ (A B : AxisRect) (hBA : B.width ≤ A.width) (hAB : A.height ≤ B.height),
        let hw : 1 ≤ A.width / B.width := (one_le_div B.width_pos).mpr hBA
        let hh : 1 ≤ B.height / A.height := (one_le_div A.height_pos).mpr hAB
        let b₀ := (normalizedPairLatticeAlg (A.width / B.width) (B.height / A.height) hw hh).ret
        let b := b₀.scale B.width A.height B.width_pos.ne' A.height_pos.ne'
        IsPiercing {A.toSet, B.toSet} b.toSet ∧
          lowerDensity b.toSet ≤
            ENNReal.ofReal (5 / 2 - Real.sqrt 2) * piercingDensity {A.toSet, B.toSet} := by
      intro A B hBA hAB hw hh b₀ b
      have hspec := normalizedPairLatticeAlg_spec hw hh
      have hpierce : IsPiercing {A.toSet, B.toSet} b.toSet := by
        rw [isPiercing_iff, LatticeBasis.toSet_scale]
        intro S hS x
        let x' := diagScale B.width⁻¹ A.height⁻¹ x
        have hxx' : diagScale B.width A.height x' = x := by
          apply pt_ext <;> simp [x', mul_inv_cancel_left₀ B.width_pos.ne',
            mul_inv_cancel_left₀ A.height_pos.ne']
        rcases hS with rfl | rfl
        · obtain ⟨p, hpL, hp⟩ := (isPiercing_iff.mp hspec.1)
            (axisRectSet (A.width / B.width) 1) (by simp) x'
          obtain ⟨s, hs, rfl⟩ := hp
          refine ⟨diagScale B.width A.height (x' +ᵥ s), ⟨x' +ᵥ s, hpL, rfl⟩,
            diagScale B.width A.height s, ?_, by simp [vadd_eq_add, map_add, hxx']⟩
          have himg := diagScale_image_axisRectSet B.width_pos A.height_pos
            (w := A.width / B.width) (h := 1)
          rw [mul_div_cancel₀ _ B.width_pos.ne', mul_one] at himg
          rw [AxisRect.toSet_eq, ← himg]
          exact ⟨s, hs, rfl⟩
        · obtain ⟨p, hpL, hp⟩ := (isPiercing_iff.mp hspec.1)
            (axisRectSet 1 (B.height / A.height)) (by simp) x'
          obtain ⟨s, hs, rfl⟩ := hp
          refine ⟨diagScale B.width A.height (x' +ᵥ s), ⟨x' +ᵥ s, hpL, rfl⟩,
            diagScale B.width A.height s, ?_, by simp [vadd_eq_add, map_add, hxx']⟩
          have himg := diagScale_image_axisRectSet B.width_pos A.height_pos
            (w := 1) (h := B.height / A.height)
          rw [mul_one, mul_div_cancel₀ _ A.height_pos.ne'] at himg
          rw [AxisRect.toSet_eq, ← himg]
          exact ⟨s, hs, rfl⟩
      refine ⟨hpierce, ?_⟩
      have hsc := piercingDensity_scale_pair A.width_pos A.height_pos B.width_pos B.height_pos
      rw [AxisRect.toSet_eq, AxisRect.toSet_eq, hsc, lowerDensity_latticeBasis,
        LatticeBasis.area_scale, abs_of_pos B.width_pos, abs_of_pos A.height_pos]
      have hden_b : ENNReal.ofReal (B.width * A.height * b₀.area)⁻¹ =
          ENNReal.ofReal (A.height * B.width)⁻¹ * lowerDensity b₀.toSet := by
        rw [lowerDensity_latticeBasis, ← ENNReal.ofReal_mul
          (inv_nonneg.mpr (mul_pos A.height_pos B.width_pos).le)]
        congr 1
        field_simp [A.height_pos.ne', B.width_pos.ne', b₀.area_pos.ne']
      rw [hden_b, mul_left_comm]
      exact mul_le_mul_right hspec.2 _
    dsimp only [twoRectApproxAlg]
    split_ifs with h1 h2 h3
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hdom := (piercingDensity_domination_pair R₁.width_pos R₁.height_pos h1.1 h1.2).1
      have hpierce : IsPiercing {R₁.toSet, R₂.toSet}
          (rectLattice R₁.width R₁.height R₁.width_pos R₁.height_pos).toSet := by
        rw [isPiercing_iff]
        intro S hS x
        rcases hS with rfl | rfl
        · rw [AxisRect.toSet_eq]
          exact (isPiercing_iff.mp (rectLattice_isPiercing R₁.width_pos R₁.height_pos)) _
            (Set.mem_singleton _) x
        · obtain ⟨p, hpL, hp⟩ :=
            (isPiercing_iff.mp (rectLattice_isPiercing R₁.width_pos R₁.height_pos)) _
              (Set.mem_singleton _) x
          refine ⟨p, hpL, ?_⟩
          rw [AxisRect.toSet_eq, mem_vadd_axisRectSet_iff]
          rw [mem_vadd_axisRectSet_iff] at hp
          exact ⟨⟨hp.1.1, by linarith [h1.1]⟩, ⟨hp.2.1, by linarith [h1.2]⟩⟩
      refine ⟨hpierce, ?_⟩
      rw [AxisRect.toSet_eq, AxisRect.toSet_eq, lowerDensity_latticeBasis, rectLattice_area, hdom]
      calc
        ENNReal.ofReal (R₁.width * R₁.height)⁻¹
          = 1 * ENNReal.ofReal (R₁.width * R₁.height)⁻¹ := (one_mul _).symm
        _ ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * ENNReal.ofReal (R₁.width * R₁.height)⁻¹ :=
            mul_le_mul_left
              (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconst_ge1) _
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      have hdom := (piercingDensity_domination_pair R₂.width_pos R₂.height_pos h2.1 h2.2).1
      have hpierce : IsPiercing {R₁.toSet, R₂.toSet}
          (rectLattice R₂.width R₂.height R₂.width_pos R₂.height_pos).toSet := by
        rw [isPiercing_iff]
        intro S hS x
        rcases hS with rfl | rfl
        · obtain ⟨p, hpL, hp⟩ :=
            (isPiercing_iff.mp (rectLattice_isPiercing R₂.width_pos R₂.height_pos)) _
              (Set.mem_singleton _) x
          refine ⟨p, hpL, ?_⟩
          rw [AxisRect.toSet_eq, mem_vadd_axisRectSet_iff]
          rw [mem_vadd_axisRectSet_iff] at hp
          exact ⟨⟨hp.1.1, by linarith [h2.1]⟩, ⟨hp.2.1, by linarith [h2.2]⟩⟩
        · rw [AxisRect.toSet_eq]
          exact (isPiercing_iff.mp (rectLattice_isPiercing R₂.width_pos R₂.height_pos)) _
            (Set.mem_singleton _) x
      refine ⟨hpierce, ?_⟩
      rw [AxisRect.toSet_eq, AxisRect.toSet_eq, Set.pair_comm, lowerDensity_latticeBasis,
        rectLattice_area, hdom]
      calc
        ENNReal.ofReal (R₂.width * R₂.height)⁻¹
          = 1 * ENNReal.ofReal (R₂.width * R₂.height)⁻¹ := (one_mul _).symm
        _ ≤ ENNReal.ofReal (5 / 2 - Real.sqrt 2) * ENNReal.ofReal (R₂.width * R₂.height)⁻¹ :=
            mul_le_mul_left
              (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hconst_ge1) _
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact hscale_case R₁ R₂ h3.1 h3.2
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      have h4 : R₁.width ≤ R₂.width ∧ R₂.height ≤ R₁.height := by
        constructor <;> by_contra hlt <;> push Not at hlt
        · exact h2 ⟨hlt.le, by by_contra h'; push Not at h'; exact h3 ⟨hlt.le, h'.le⟩⟩
        · exact h1 ⟨by by_contra h'; push Not at h'; exact h3 ⟨h'.le, hlt.le⟩, hlt.le⟩
      have h := hscale_case R₂ R₁ h4.1 h4.2
      rwa [Set.pair_comm] at h
  exact ⟨htime, (twoRectApproxAlg R₁ R₂).ret.isLattice, hmain.1,
    piercingDensity_le_lowerDensity hmain.1, hmain.2,
    le_trans hmain.2 (mul_le_mul_left h1086 _)⟩

/-- Non-vacuity witness for `corollary_two` on the concrete pair `{R_{2×3}, R_{3×2}}`. -/
public theorem corollary_two_nonvacuous :
    ∃ R₁ R₂ : AxisRect,
      R₁.width = 2 ∧ R₁.height = 3 ∧ R₂.width = 3 ∧ R₂.height = 2 ∧
      (twoRectApproxAlg R₁ R₂).time ≤ 4 ∧
      IsLattice (twoRectApproxAlg R₁ R₂).ret.toSet ∧
      IsPiercing {R₁.toSet, R₂.toSet} (twoRectApproxAlg R₁ R₂).ret.toSet ∧
      lowerDensity (twoRectApproxAlg R₁ R₂).ret.toSet ≤
        ENNReal.ofReal 1.086 * piercingDensity {R₁.toSet, R₂.toSet} := by
  let R₁ : AxisRect := ⟨2, 3, by norm_num, by norm_num⟩
  let R₂ : AxisRect := ⟨3, 2, by norm_num, by norm_num⟩
  have h := corollary_two R₁ R₂
  exact ⟨R₁, R₂, rfl, rfl, rfl, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

end Papers.arxiv_2106_07459
