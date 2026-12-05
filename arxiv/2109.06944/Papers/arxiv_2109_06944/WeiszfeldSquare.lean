module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler King, Michael Soltys, "Minimum Path
   Star Topology Algorithms for Weighted Regions and Obstacles", arXiv:2109.06944,
   https://arxiv.org/abs/2109.06944. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06944.Weiszfeld

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Square-Boundary Weiszfeld Convergence (Lemma 5.2 / Lemma B.1)

This module completes the proof of Lemma 5.2 / Lemma B.1 (`main.tex:297-302`, `593-610`) of
Tyler King and Michael Soltys, *Minimum Path Star Topology Algorithms for Weighted Regions and
Obstacles* (`arXiv:2109.06944`), establishing convergence of weighted Weiszfeld's algorithm on the
8 boundary grid nodes of any `AxisSquare` under the sharp `NotSupportedOnSingleEdge` condition
(handling both the non-collinear case via `Weiszfeld` and the collinear two-point opposite-pair
case directly).

## Main results

* `boundaryNodes_injective`: all 8 boundary grid nodes of an `AxisSquare` are pairwise distinct.
* `weiszfeld_square_tendsto_geometricMedian` (Lemma 5.2 / Lemma B.1 repaired): for any
  `AxisSquare`, any interior starting point `q₀ ∈ s.openInterior`, and any nonnegative weights
  `w : Fin 8 → ℝ` satisfying `NotSupportedOnSingleEdge s w`, the weighted Weiszfeld sequence
  converges to a geometric median `q ∈ s.closedSquare`.
-/

public section

namespace Papers.arxiv_2109_06944

open scoped Topology
open Filter Set

/-- Helper: among the 8 boundary nodes of `s`, any three distinct collinear nodes must lie on a
single edge of `s`. -/
private theorem square_collinear_triple_on_single_edge (s : AxisSquare) {i₁ i₂ i₃ : Fin 8}
    (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (hcol : (s.boundaryNodes i₁ 0 - s.boundaryNodes i₂ 0) *
              (s.boundaryNodes i₃ 1 - s.boundaryNodes i₁ 1) =
            (s.boundaryNodes i₁ 1 - s.boundaryNodes i₂ 1) *
              (s.boundaryNodes i₃ 0 - s.boundaryNodes i₁ 0)) :
    (s.boundaryNodes i₁ 0 = s.center 0 + s.halfSide ∧
      s.boundaryNodes i₂ 0 = s.center 0 + s.halfSide ∧
      s.boundaryNodes i₃ 0 = s.center 0 + s.halfSide) ∨
    (s.boundaryNodes i₁ 0 = s.center 0 - s.halfSide ∧
      s.boundaryNodes i₂ 0 = s.center 0 - s.halfSide ∧
      s.boundaryNodes i₃ 0 = s.center 0 - s.halfSide) ∨
    (s.boundaryNodes i₁ 1 = s.center 1 + s.halfSide ∧
      s.boundaryNodes i₂ 1 = s.center 1 + s.halfSide ∧
      s.boundaryNodes i₃ 1 = s.center 1 + s.halfSide) ∨
    (s.boundaryNodes i₁ 1 = s.center 1 - s.halfSide ∧
      s.boundaryNodes i₂ 1 = s.center 1 - s.halfSide ∧
      s.boundaryNodes i₃ 1 = s.center 1 - s.halfSide) := by
  have hr : 0 < s.halfSide := s.halfSide_pos
  have hr2 : s.halfSide ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hr)
  let x₁ : ℤ := (AxisSquare.boundaryOffsetInt i₁).1
  let y₁ : ℤ := (AxisSquare.boundaryOffsetInt i₁).2
  let x₂ : ℤ := (AxisSquare.boundaryOffsetInt i₂).1
  let y₂ : ℤ := (AxisSquare.boundaryOffsetInt i₂).2
  let x₃ : ℤ := (AxisSquare.boundaryOffsetInt i₃).1
  let y₃ : ℤ := (AxisSquare.boundaryOffsetInt i₃).2
  have hb1 := AxisSquare.boundaryOffsetInt_mem i₁
  have hb2 := AxisSquare.boundaryOffsetInt_mem i₂
  have hb3 := AxisSquare.boundaryOffsetInt_mem i₃
  have hne12 : (x₁, y₁) ≠ (x₂, y₂) := fun h ↦ h12 (AxisSquare.boundaryOffsetInt_injective h)
  have hne13 : (x₁, y₁) ≠ (x₃, y₃) := fun h ↦ h13 (AxisSquare.boundaryOffsetInt_injective h)
  have hne23 : (x₂, y₂) ≠ (x₃, y₃) := fun h ↦ h23 (AxisSquare.boundaryOffsetInt_injective h)
  have hcol_real : ((x₁ : ℝ) - x₂) * ((y₃ : ℝ) - y₁) = ((y₁ : ℝ) - y₂) * ((x₃ : ℝ) - x₁) := by
    rw [s.boundaryNodes_zero_coord, s.boundaryNodes_zero_coord, s.boundaryNodes_zero_coord,
      s.boundaryNodes_one_coord, s.boundaryNodes_one_coord, s.boundaryNodes_one_coord] at hcol
    apply mul_left_cancel₀ hr2
    linarith
  have hcol_int : (x₁ - x₂) * (y₃ - y₁) = (y₁ - y₂) * (x₃ - x₁) := by
    exact_mod_cast hcol_real
  have hedge_int :
      (x₁ = 1 ∧ x₂ = 1 ∧ x₃ = 1) ∨ (x₁ = -1 ∧ x₂ = -1 ∧ x₃ = -1) ∨
      (y₁ = 1 ∧ y₂ = 1 ∧ y₃ = 1) ∨ (y₁ = -1 ∧ y₂ = -1 ∧ y₃ = -1) := by
    by_cases hx12 : x₁ = x₂
    · have hy12 : y₁ ≠ y₂ := fun h ↦ hne12 (Prod.ext hx12 h)
      have hx13 : x₃ = x₁ := by
        have hmul : (y₁ - y₂) * (x₃ - x₁) = 0 := by nlinarith
        have : x₃ - x₁ = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy12)
        omega
      have hnot0 : x₁ ≠ 0 := by
        intro hx0
        have hy1_ne : y₁ ≠ 0 := fun h ↦ hb1.2.2.2.2 (Prod.ext (by omega) h)
        have hy2_ne : y₂ ≠ 0 := fun h ↦ hb2.2.2.2.2 (Prod.ext (by omega) h)
        have hy3_ne : y₃ ≠ 0 := fun h ↦ hb3.2.2.2.2 (Prod.ext (by omega) h)
        have hy13 : y₁ ≠ y₃ := fun h ↦ hne13 (Prod.ext (by omega) h)
        have hy23 : y₂ ≠ y₃ := fun h ↦ hne23 (Prod.ext (by omega) h)
        omega
      have : x₁ = 1 ∨ x₁ = -1 := by omega
      rcases this with h1 | hm1
      · left; exact ⟨h1, by omega, by omega⟩
      · right; left; exact ⟨hm1, by omega, by omega⟩
    · by_cases hy12 : y₁ = y₂
      · have hy13 : y₃ = y₁ := by
          have hmul : (x₁ - x₂) * (y₃ - y₁) = 0 := by nlinarith
          have : y₃ - y₁ = 0 := (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx12)
          omega
        have hnot0 : y₁ ≠ 0 := by
          intro hy0
          have hx1_ne : x₁ ≠ 0 := fun h ↦ hb1.2.2.2.2 (Prod.ext h (by omega))
          have hx2_ne : x₂ ≠ 0 := fun h ↦ hb2.2.2.2.2 (Prod.ext h (by omega))
          have hx3_ne : x₃ ≠ 0 := fun h ↦ hb3.2.2.2.2 (Prod.ext h (by omega))
          have hx13 : x₁ ≠ x₃ := fun h ↦ hne13 (Prod.ext h (by omega))
          have hx23 : x₂ ≠ x₃ := fun h ↦ hne23 (Prod.ext h (by omega))
          omega
        have : y₁ = 1 ∨ y₁ = -1 := by omega
        rcases this with h1 | hm1
        · right; right; left; exact ⟨h1, by omega, by omega⟩
        · right; right; right; exact ⟨hm1, by omega, by omega⟩
      · exfalso
        have hx13 : x₁ ≠ x₃ := by
          intro h
          have hmul : (x₁ - x₂) * (y₃ - y₁) = 0 := by nlinarith
          have hy13 : y₃ = y₁ :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx12))
          exact hne13 (Prod.ext h hy13.symm)
        have hx23 : x₂ ≠ x₃ := by
          intro h
          have hmul : (x₁ - x₂) * (y₃ - y₂) = 0 := by nlinarith
          have hy23 : y₃ = y₂ :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx12))
          exact hne23 (Prod.ext h hy23.symm)
        have hy13 : y₁ ≠ y₃ := by
          intro h
          have hmul : (y₁ - y₂) * (x₃ - x₁) = 0 := by nlinarith
          have hx' : x₃ = x₁ :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy12))
          exact hx13 hx'.symm
        have hy23 : y₂ ≠ y₃ := by
          intro h
          have hmul : (y₁ - y₂) * (x₃ - x₂) = 0 := by nlinarith
          have hx' : x₃ = x₂ :=
            sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hy12))
          exact hx23 hx'.symm
        have hnz1 : x₁ = 0 → y₁ ≠ 0 := fun h hy ↦ hb1.2.2.2.2 (Prod.ext h hy)
        have hnz2 : x₂ = 0 → y₂ ≠ 0 := fun h hy ↦ hb2.2.2.2.2 (Prod.ext h hy)
        have hnz3 : x₃ = 0 → y₃ ≠ 0 := fun h hy ↦ hb3.2.2.2.2 (Prod.ext h hy)
        have hcase : x₁ = 0 ∨ x₂ = 0 ∨ x₃ = 0 := by omega
        rcases hcase with h0 | h0 | h0
        · have hy0 := hnz1 h0
          have hsumx : x₂ + x₃ = 0 := by omega
          have hprod : x₂ * (y₂ + y₃ - 2 * y₁) = 0 := by nlinarith
          have hsumy : y₂ + y₃ - 2 * y₁ = 0 := (mul_eq_zero.mp hprod).resolve_left (by omega)
          omega
        · have hy0 := hnz2 h0
          have hsumx : x₁ + x₃ = 0 := by omega
          have hprod : x₁ * (y₁ + y₃ - 2 * y₂) = 0 := by nlinarith
          have hsumy : y₁ + y₃ - 2 * y₂ = 0 := (mul_eq_zero.mp hprod).resolve_left (by omega)
          omega
        · have hy0 := hnz3 h0
          have hsumx : x₁ + x₂ = 0 := by omega
          have hprod : x₁ * (y₁ + y₂ - 2 * y₃) = 0 := by nlinarith
          have hsumy : y₁ + y₂ - 2 * y₃ = 0 := (mul_eq_zero.mp hprod).resolve_left (by omega)
          omega
  rcases hedge_int with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left; simp [s.boundaryNodes_zero_coord, x₁, x₂, x₃, h1, h2, h3]
  · right; left; simp [s.boundaryNodes_zero_coord, x₁, x₂, x₃, h1, h2, h3, sub_eq_add_neg]
  · right; right; left; simp [s.boundaryNodes_one_coord, y₁, y₂, y₃, h1, h2, h3]
  · right; right; right; simp [s.boundaryNodes_one_coord, y₁, y₂, y₃, h1, h2, h3, sub_eq_add_neg]

/-- All 8 boundary nodes of an `AxisSquare` are pairwise distinct. -/
public theorem boundaryNodes_injective (s : AxisSquare) :
    Function.Injective s.boundaryNodes := by
  have hr : 0 < s.halfSide := s.halfSide_pos
  have hrne : s.halfSide ≠ 0 := ne_of_gt hr
  intro i j hij
  have h0 := congrArg (fun p : Plane ↦ p 0) hij
  have h1 := congrArg (fun p : Plane ↦ p 1) hij
  rw [s.boundaryNodes_zero_coord, s.boundaryNodes_zero_coord] at h0
  rw [s.boundaryNodes_one_coord, s.boundaryNodes_one_coord] at h1
  have hx : ((AxisSquare.boundaryOffsetInt i).1 : ℝ) = (AxisSquare.boundaryOffsetInt j).1 :=
    mul_left_cancel₀ hrne (add_left_cancel h0)
  have hy : ((AxisSquare.boundaryOffsetInt i).2 : ℝ) = (AxisSquare.boundaryOffsetInt j).2 :=
    mul_left_cancel₀ hrne (add_left_cancel h1)
  exact AxisSquare.boundaryOffsetInt_injective
    (Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy))

/-- Helper: Weiszfeld convergence when exactly two distinct anchors `c i₁ ≠ c i₂` carry positive
weights `w i₁, w i₂ > 0`. -/
private theorem weiszfeld_two_point_tendsto {m : ℕ} {c : Fin m → Plane} {w : Fin m → ℝ}
    (hw : ∀ i, 0 ≤ w i) {i₁ i₂ : Fin m} (hi12 : i₁ ≠ i₂)
    (hc12 : c i₁ ≠ c i₂) (hw1 : 0 < w i₁) (hw2 : 0 < w i₂)
    (hsupp : ∀ i, 0 < w i → i = i₁ ∨ i = i₂)
    {q₀ : Plane} (hq1 : q₀ ≠ c i₁) (hq2 : q₀ ≠ c i₂) :
    ∃ q ∈ segment ℝ (c i₁) (c i₂),
      IsGeometricMedian c w q ∧ Tendsto (weiszfeldSeq c w q₀) atTop (𝓝 q) := by
  have hzero : ∀ i, i ≠ i₁ → i ≠ i₂ → w i = 0 := fun i h1 h2 ↦
    le_antisymm (not_lt.mp fun hpos ↦ (hsupp i hpos).elim h1 h2) (hw i)
  have hpair_sum_R : ∀ (f : Fin m → ℝ), (∀ i, i ≠ i₁ → i ≠ i₂ → f i = 0) →
      ∑ i : Fin m, f i = f i₁ + f i₂ := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        hf i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    rw [hrest, add_zero]
  have hpair_sum_P : ∀ (f : Fin m → Plane), (∀ i, i ≠ i₁ → i ≠ i₂ → f i = 0) →
      ∑ i : Fin m, f i = f i₁ + f i₂ := by
    intro f hf
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi12.symm, Finset.mem_univ i₂⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase i₁).erase i₂, f i = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        hf i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    rw [hrest, add_zero]
  have hobj_eq : ∀ y : Plane,
      geometricMedianObj c w y = w i₁ * dist y (c i₁) + w i₂ * dist y (c i₂) := fun y ↦ by
    rw [geometricMedianObj_eq]
    exact hpair_sum_R _ fun i h1 h2 ↦ by simp [hzero i h1 h2]
  have hstep_eq : ∀ q : Plane, q ≠ c i₁ → q ≠ c i₂ →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧
        t = (w i₂ / dist q (c i₂)) / (w i₁ / dist q (c i₁) + w i₂ / dist q (c i₂)) ∧
        weiszfeldStep c w q = (1 - t) • c i₁ + t • c i₂ := by
    intro q h1 h2
    have hd1 : 0 < dist q (c i₁) := dist_pos.mpr h1
    have hd2 : 0 < dist q (c i₂) := dist_pos.mpr h2
    have hα1 : 0 < w i₁ / dist q (c i₁) := div_pos hw1 hd1
    have hα2 : 0 < w i₂ / dist q (c i₂) := div_pos hw2 hd2
    have hden : weiszfeldDenom c w q = w i₁ / dist q (c i₁) + w i₂ / dist q (c i₂) := by
      rw [weiszfeldDenom_eq]
      exact hpair_sum_R _ fun i hi1 hi2 ↦ by simp [hzero i hi1 hi2]
    have hnum : ∑ i : Fin m, (w i / dist q (c i)) • c i =
        (w i₁ / dist q (c i₁)) • c i₁ + (w i₂ / dist q (c i₂)) • c i₂ :=
      hpair_sum_P _ fun i hi1 hi2 ↦ by simp [hzero i hi1 hi2]
    let t : ℝ := (w i₂ / dist q (c i₂)) / (w i₁ / dist q (c i₁) + w i₂ / dist q (c i₂))
    have ht0 : 0 < t := div_pos hα2 (by linarith)
    have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    refine ⟨t, ht0, ht1, rfl, ?_⟩
    rw [weiszfeldStep_eq, hden, hnum, smul_add, smul_smul, smul_smul]
    have h1t : 1 - t =
        (w i₁ / dist q (c i₁) + w i₂ / dist q (c i₂))⁻¹ * (w i₁ / dist q (c i₁)) := by
      dsimp only [t]
      have hne : w i₁ / dist q (c i₁) + w i₂ / dist q (c i₂) ≠ 0 := by linarith
      field_simp [hne]
      ring
    have ht' : t =
        (w i₁ / dist q (c i₁) + w i₂ / dist q (c i₂))⁻¹ * (w i₂ / dist q (c i₂)) := by
      dsimp only [t]; ring
    rw [h1t, ht']
  obtain ⟨t₁, ht₁0, ht₁1, _, hq₁_eq⟩ := hstep_eq q₀ hq1 hq2
  have hline_dist : ∀ t : ℝ, 0 < t → t < 1 →
      dist ((1 - t) • c i₁ + t • c i₂) (c i₁) = t * dist (c i₁) (c i₂) ∧
      dist ((1 - t) • c i₁ + t • c i₂) (c i₂) = (1 - t) * dist (c i₁) (c i₂) := by
    intro t ht0 ht1
    constructor
    · rw [dist_eq_norm, dist_eq_norm]
      have : (1 - t) • c i₁ + t • c i₂ - c i₁ = t • (c i₂ - c i₁) := by module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht0, norm_sub_rev]
    · rw [dist_eq_norm, dist_eq_norm]
      have : (1 - t) • c i₁ + t • c i₂ - c i₂ = (1 - t) • (c i₁ - c i₂) := by module
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ht1)]
  let ρ : ℝ := w i₂ / w i₁
  let r₀ : ℝ := t₁ / (1 - t₁)
  let tSeq : ℕ → ℝ := fun k ↦ (r₀ * ρ ^ k) / (1 + r₀ * ρ ^ k)
  have hρ_pos : 0 < ρ := div_pos hw2 hw1
  have hr₀_pos : 0 < r₀ := div_pos ht₁0 (sub_pos.mpr ht₁1)
  have htSeq_01 : ∀ k, 0 < tSeq k ∧ tSeq k < 1 := fun k ↦ by
    have hp : 0 < r₀ * ρ ^ k := mul_pos hr₀_pos (pow_pos hρ_pos k)
    exact ⟨div_pos hp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hseq_formula : ∀ k : ℕ,
      weiszfeldSeq c w q₀ (k + 1) = (1 - tSeq k) • c i₁ + tSeq k • c i₂ := by
    intro k
    induction k with
    | zero =>
      have ht0 : tSeq 0 = t₁ := by
        dsimp only [tSeq, r₀]
        rw [pow_zero, mul_one]
        have hne : 1 - t₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht₁1)
        field_simp [hne]
        ring
      rw [ht0, weiszfeldSeq_succ, weiszfeldSeq_zero, hq₁_eq]
    | succ k ih =>
      rw [weiszfeldSeq_succ, ih]
      have htk0 := (htSeq_01 k).1
      have htk1 := (htSeq_01 k).2
      have hds := hline_dist (tSeq k) htk0 htk1
      have hd12 : 0 < dist (c i₁) (c i₂) := dist_pos.mpr hc12
      have hne1 : (1 - tSeq k) • c i₁ + tSeq k • c i₂ ≠ c i₁ :=
        dist_pos.mp (by rw [hds.1]; positivity)
      have hne2 : (1 - tSeq k) • c i₁ + tSeq k • c i₂ ≠ c i₂ :=
        dist_pos.mp (by rw [hds.2]; exact mul_pos (sub_pos.mpr htk1) hd12)
      obtain ⟨t', _, _, ht'_eq, hstep'⟩ := hstep_eq _ hne1 hne2
      rw [hstep']
      have ht'_is : t' = tSeq (k + 1) := by
        rw [ht'_eq, hds.1, hds.2]
        have hne_d : dist (c i₁) (c i₂) ≠ 0 := ne_of_gt hd12
        have hne_tk : tSeq k ≠ 0 := ne_of_gt htk0
        have hne_1tk : 1 - tSeq k ≠ 0 := ne_of_gt (sub_pos.mpr htk1)
        have hne_w1 : w i₁ ≠ 0 := ne_of_gt hw1
        have hratio : tSeq k / (1 - tSeq k) = r₀ * ρ ^ k := by
          dsimp only [tSeq]
          have h1 : 0 < 1 + r₀ * ρ ^ k := by positivity
          have hne1' : 1 + r₀ * ρ ^ k ≠ 0 := ne_of_gt h1
          field_simp [hne1']
          ring
        have h1 : (w i₂ / ((1 - tSeq k) * dist (c i₁) (c i₂))) /
            (w i₁ / (tSeq k * dist (c i₁) (c i₂)) +
              w i₂ / ((1 - tSeq k) * dist (c i₁) (c i₂))) =
            (ρ * (tSeq k / (1 - tSeq k))) / (1 + ρ * (tSeq k / (1 - tSeq k))) := by
          dsimp only [ρ]
          field_simp [hne_d, hne_tk, hne_1tk, hne_w1]
        rw [h1, hratio]
        dsimp only [tSeq]
        rw [pow_succ]
        ring
      rw [ht'_is]
  rcases lt_trichotomy (w i₂) (w i₁) with hlt | heq | hgt
  · have hρlt : ρ < 1 := (div_lt_one hw1).mpr hlt
    have hpow0 : Tendsto (fun k ↦ r₀ * ρ ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρlt).const_mul r₀
    have ht0 : Tendsto tSeq atTop (𝓝 0) := by
      have hdiv := hpow0.div (tendsto_const_nhds.add hpow0) (by norm_num : (1 : ℝ) + 0 ≠ 0)
      rw [add_zero, zero_div] at hdiv
      exact hdiv
    have hlim_shift : Tendsto (fun k ↦ weiszfeldSeq c w q₀ (k + 1)) atTop (𝓝 (c i₁)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).smul
        (tendsto_const_nhds (x := c i₁))).add (ht0.smul (tendsto_const_nhds (x := c i₂)))
      simp only [sub_zero, one_smul, zero_smul, add_zero] at h
      exact h.congr (fun k ↦ (hseq_formula k).symm)
    have hlim : Tendsto (weiszfeldSeq c w q₀) atTop (𝓝 (c i₁)) :=
      (tendsto_add_atTop_iff_nat 1).mp hlim_shift
    have hopt : IsGeometricMedian c w (c i₁) := by
      rw [isGeometricMedian_iff]
      intro y
      rw [hobj_eq, hobj_eq, dist_self, mul_zero, zero_add]
      have htri : dist (c i₁) (c i₂) ≤ dist y (c i₁) + dist y (c i₂) := by
        rw [dist_comm y (c i₁)]; exact dist_triangle _ _ _
      nlinarith [dist_nonneg (x := y) (y := c i₁)]
    exact ⟨c i₁, left_mem_segment ℝ (c i₁) (c i₂), hopt, hlim⟩
  · have hρ1 : ρ = 1 := (div_eq_one_iff_eq (ne_of_gt hw1)).mpr heq
    let q₁ : Plane := (1 - t₁) • c i₁ + t₁ • c i₂
    have hconst : ∀ k, weiszfeldSeq c w q₀ (k + 1) = q₁ := fun k ↦ by
      rw [hseq_formula k]
      have ht : tSeq k = t₁ := by
        dsimp only [tSeq, r₀]
        rw [hρ1, one_pow, mul_one]
        have hne : 1 - t₁ ≠ 0 := ne_of_gt (sub_pos.mpr ht₁1)
        field_simp [hne]; ring
      rw [ht]
    have hlim : Tendsto (weiszfeldSeq c w q₀) atTop (𝓝 q₁) :=
      (tendsto_add_atTop_iff_nat 1).mp (tendsto_const_nhds.congr fun k ↦ (hconst k).symm)
    have hopt : IsGeometricMedian c w q₁ := by
      rw [isGeometricMedian_iff]
      intro y
      rw [hobj_eq, hobj_eq, heq]
      have hds := hline_dist t₁ ht₁0 ht₁1
      have htri : dist (c i₁) (c i₂) ≤ dist y (c i₁) + dist y (c i₂) := by
        rw [dist_comm y (c i₁)]; exact dist_triangle _ _ _
      have hq1_sum : dist q₁ (c i₁) + dist q₁ (c i₂) = dist (c i₁) (c i₂) := by
        dsimp only [q₁]; rw [hds.1, hds.2]; ring
      nlinarith
    exact ⟨q₁, ⟨1 - t₁, t₁, sub_nonneg.mpr ht₁1.le, ht₁0.le, by ring, rfl⟩, hopt, hlim⟩
  · have hρgt : 1 < ρ := (one_lt_div hw1).mpr hgt
    have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρgt
    have hinv0 : Tendsto (fun k ↦ r₀⁻¹ * (ρ⁻¹) ^ k) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hρ_pos.le)
        hinv_lt).const_mul r₀⁻¹
    have ht1_lim : Tendsto tSeq atTop (𝓝 1) := by
      have hdiv : Tendsto (fun k ↦ (1 : ℝ) / (r₀⁻¹ * (ρ⁻¹) ^ k + 1)) atTop (𝓝 1) := by
        have h := (tendsto_const_nhds (x := (1 : ℝ))).div
          (hinv0.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num : (0 : ℝ) + 1 ≠ 0)
        rw [zero_add, div_one] at h
        exact h
      refine hdiv.congr fun k ↦ ?_
      dsimp only [tSeq]
      have hne_r : r₀ ≠ 0 := ne_of_gt hr₀_pos
      have hne_p : ρ ^ k ≠ 0 := pow_ne_zero k (ne_of_gt hρ_pos)
      rw [inv_pow]
      field_simp [hne_r, hne_p]
    have hlim_shift : Tendsto (fun k ↦ weiszfeldSeq c w q₀ (k + 1)) atTop (𝓝 (c i₂)) := by
      have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht1_lim).smul
        (tendsto_const_nhds (x := c i₁))).add (ht1_lim.smul (tendsto_const_nhds (x := c i₂)))
      simp only [sub_self, zero_smul, one_smul, zero_add] at h
      exact h.congr (fun k ↦ (hseq_formula k).symm)
    have hlim : Tendsto (weiszfeldSeq c w q₀) atTop (𝓝 (c i₂)) :=
      (tendsto_add_atTop_iff_nat 1).mp hlim_shift
    have hopt : IsGeometricMedian c w (c i₂) := by
      rw [isGeometricMedian_iff]
      intro y
      rw [hobj_eq, hobj_eq, dist_self, mul_zero, add_zero]
      have htri : dist (c i₁) (c i₂) ≤ dist y (c i₁) + dist y (c i₂) := by
        rw [dist_comm y (c i₁)]; exact dist_triangle _ _ _
      rw [dist_comm (c i₂) (c i₁)]
      nlinarith [dist_nonneg (x := y) (y := c i₂)]
    exact ⟨c i₂, right_mem_segment ℝ (c i₁) (c i₂), hopt, hlim⟩

/-- Lemma 5.2 / Lemma B.1 (`main.tex:297-302`, `593-610`, sharp square convergence theorem):
for any axis-aligned square `s`, any interior starting point `q₀ ∈ s.openInterior`, and any
nonnegative weights `w : Fin 8 → ℝ` whose positive-weight nodes are not all supported on a single
edge of `s`, the weighted Weiszfeld sequence `weiszfeldSeq s.boundaryNodes w q₀` stays strictly
inside `s.openInterior` (never hitting any boundary node) and converges to a geometric median
`q ∈ s.closedSquare`. -/
public theorem weiszfeld_square_tendsto_geometricMedian (s : AxisSquare) {w : Fin 8 → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hedge : NotSupportedOnSingleEdge s w) {q₀ : Plane}
    (hq₀ : q₀ ∈ s.openInterior) :
    ∃ q ∈ s.closedSquare,
      IsGeometricMedian s.boundaryNodes w q ∧
      Tendsto (weiszfeldSeq s.boundaryNodes w q₀) atTop (𝓝 q) := by
  obtain ⟨⟨iR, hwR, hxR⟩, ⟨iL, hwL, hxL⟩, ⟨iT, hwT, hyT⟩, ⟨iB, hwB, hyB⟩⟩ :=
    (notSupportedOnSingleEdge_iff s w).mp hedge
  have hpos : ∃ i, 0 < w i := ⟨iR, hwR⟩
  have hinj : ∀ i₁ i₂, 0 < w i₁ → 0 < w i₂ →
      s.boundaryNodes i₁ = s.boundaryNodes i₂ → i₁ = i₂ :=
    fun _ _ _ _ h ↦ boundaryNodes_injective s h
  have hne : ∀ k i, 0 < w i → weiszfeldSeq s.boundaryNodes w q₀ k ≠ s.boundaryNodes i :=
    fun k i _ ↦ s.ne_boundaryNodes_of_mem_openInterior
      (weiszfeldSeq_mem_openInterior hw hedge hq₀ k) i
  have hclosed_sq : IsClosed s.closedSquare := by
    have h0 : Continuous (fun p : Plane ↦ |p 0 - s.center 0|) :=
      continuous_abs.comp ((EuclideanSpace.proj 0).continuous.sub continuous_const)
    have h1 : Continuous (fun p : Plane ↦ |p 1 - s.center 1|) :=
      continuous_abs.comp ((EuclideanSpace.proj 1).continuous.sub continuous_const)
    have heq : s.closedSquare =
        {p | |p 0 - s.center 0| ≤ s.halfSide} ∩ {p | |p 1 - s.center 1| ≤ s.halfSide} := by
      ext p; exact s.mem_closedSquare_iff p
    rw [heq]
    exact (isClosed_le h0 continuous_const).inter (isClosed_le h1 continuous_const)
  by_cases hnc : NonCollinearSupport s.boundaryNodes w
  · obtain ⟨q, ⟨hqopt, hqtend⟩, _⟩ :=
      weiszfeld_tendsto_unique_geometricMedian hw hpos hinj hnc hne
    have hqmem : q ∈ s.closedSquare :=
      hclosed_sq.mem_of_tendsto hqtend
        (Filter.Eventually.of_forall fun k ↦
          s.openInterior_subset_closedSquare (weiszfeldSeq_mem_openInterior hw hedge hq₀ k))
    exact ⟨q, hqmem, hqopt, hqtend⟩
  · rw [nonCollinearSupport_iff] at hnc
    push Not at hnc
    obtain ⟨a, b, hab, hall_col⟩ := hnc
    have hex_two : ∃ i₁ i₂ : Fin 8, i₁ ≠ i₂ ∧ 0 < w i₁ ∧ 0 < w i₂ := by
      by_contra hnone
      push Not at hnone
      have heq1 : iR = iL := by
        by_contra hne'
        linarith [hnone iR iL hne' hwR]
      have heq2 : iR = iT := by
        by_contra hne'
        linarith [hnone iR iT hne' hwR]
      have heq3 : iR = iB := by
        by_contra hne'
        linarith [hnone iR iB hne' hwR]
      have hint : s.boundaryNodes iR ∈ s.openInterior := by
        rw [← heq1] at hxL
        rw [← heq2] at hyT
        rw [← heq3] at hyB
        rw [s.mem_openInterior_iff]
        exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
      exact s.boundaryNodes_not_mem_openInterior iR hint
    obtain ⟨i₁, i₂, hi12, hw1, hw2⟩ := hex_two
    have hsupp : ∀ i, 0 < w i → i = i₁ ∨ i = i₂ := by
      intro i hwi
      by_contra hnot
      push Not at hnot
      have hsame_line : ∀ k, 0 < w k →
          (s.boundaryNodes i₁ 0 - s.boundaryNodes i₂ 0) *
            (s.boundaryNodes k 1 - s.boundaryNodes i₁ 1) =
          (s.boundaryNodes i₁ 1 - s.boundaryNodes i₂ 1) *
            (s.boundaryNodes k 0 - s.boundaryNodes i₁ 0) := by
        intro k hwk
        have h1 := hall_col i₁ hw1
        have h2 := hall_col i₂ hw2
        have h3 := hall_col k hwk
        have hab01 : a 0 - b 0 ≠ 0 ∨ a 1 - b 1 ≠ 0 := by
          by_contra h0
          push Not at h0
          exact hab (plane_ext (sub_eq_zero.mp h0.1) (sub_eq_zero.mp h0.2))
        rcases hab01 with hdx | hdy
        · apply mul_left_cancel₀ hdx
          linear_combination (s.boundaryNodes k 0 - s.boundaryNodes i₁ 0) * (h2 - h1) -
            (s.boundaryNodes i₂ 0 - s.boundaryNodes i₁ 0) * (h3 - h1)
        · apply mul_left_cancel₀ hdy
          linear_combination (s.boundaryNodes k 1 - s.boundaryNodes i₁ 1) * (h2 - h1) -
            (s.boundaryNodes i₂ 1 - s.boundaryNodes i₁ 1) * (h3 - h1)
      have hedge3 := square_collinear_triple_on_single_edge s hi12 hnot.1.symm hnot.2.symm
        (hsame_line i hwi)
      have hne12_p : s.boundaryNodes i₁ ≠ s.boundaryNodes i₂ :=
        fun h ↦ hi12 (boundaryNodes_injective s h)
      rcases hedge3 with ⟨hx1, hx2, _⟩ | ⟨hx1, hx2, _⟩ | ⟨hy1, hy2, _⟩ | ⟨hy1, hy2, _⟩
      · have hyne : s.boundaryNodes i₁ 1 - s.boundaryNodes i₂ 1 ≠ 0 := fun hy0 ↦
          hne12_p (plane_ext (by linarith) (sub_eq_zero.mp hy0))
        have hR := hsame_line iR hwR
        rw [hx1, hx2, sub_self, zero_mul] at hR
        have hx0 : s.boundaryNodes iR 0 - (s.center 0 + s.halfSide) = 0 :=
          (mul_eq_zero.mp hR.symm).resolve_left hyne
        linarith
      · have hyne : s.boundaryNodes i₁ 1 - s.boundaryNodes i₂ 1 ≠ 0 := fun hy0 ↦
          hne12_p (plane_ext (by linarith) (sub_eq_zero.mp hy0))
        have hL := hsame_line iL hwL
        rw [hx1, hx2, sub_self, zero_mul] at hL
        have hx0 : s.boundaryNodes iL 0 - (s.center 0 - s.halfSide) = 0 :=
          (mul_eq_zero.mp hL.symm).resolve_left hyne
        linarith
      · have hxne : s.boundaryNodes i₁ 0 - s.boundaryNodes i₂ 0 ≠ 0 := fun hx0 ↦
          hne12_p (plane_ext (sub_eq_zero.mp hx0) (by linarith))
        have hT := hsame_line iT hwT
        rw [hy1, hy2, sub_self, zero_mul] at hT
        have hy0 : s.boundaryNodes iT 1 - (s.center 1 + s.halfSide) = 0 :=
          (mul_eq_zero.mp hT).resolve_left hxne
        linarith
      · have hxne : s.boundaryNodes i₁ 0 - s.boundaryNodes i₂ 0 ≠ 0 := fun hx0 ↦
          hne12_p (plane_ext (sub_eq_zero.mp hx0) (by linarith))
        have hB := hsame_line iB hwB
        rw [hy1, hy2, sub_self, zero_mul] at hB
        have hy0 : s.boundaryNodes iB 1 - (s.center 1 - s.halfSide) = 0 :=
          (mul_eq_zero.mp hB).resolve_left hxne
        linarith
    obtain ⟨q, _, hqopt, hqtend⟩ :=
      weiszfeld_two_point_tendsto hw hi12 (fun h ↦ hi12 (boundaryNodes_injective s h))
        hw1 hw2 hsupp (s.ne_boundaryNodes_of_mem_openInterior hq₀ i₁)
        (s.ne_boundaryNodes_of_mem_openInterior hq₀ i₂)
    have hqmem : q ∈ s.closedSquare :=
      hclosed_sq.mem_of_tendsto hqtend
        (Filter.Eventually.of_forall fun k ↦
          s.openInterior_subset_closedSquare (weiszfeldSeq_mem_openInterior hw hedge hq₀ k))
    exact ⟨q, hqmem, hqopt, hqtend⟩

end Papers.arxiv_2109_06944

end
