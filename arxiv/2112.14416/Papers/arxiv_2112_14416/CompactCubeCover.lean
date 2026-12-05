module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Barmpalias, Lu Liu, "Irreducibility
   of enumerable betting strategies", arXiv:2112.14416, https://arxiv.org/abs/2112.14416.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale
public import Papers.arxiv_2112_14416.RatBoxes

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Topology.Compactness.Compact
import TauCeti.Computability.RE

/-!
# Constructive `REPred` Compact Cube Covers

This module provides Tychonoff compactness of dyadically bounded supermartingale cubes together
with a computable finite endpoint-and-midpoint cell-decomposition cover test:

1. **Compact coordinatewise cubes (`compactCube`)**: `∏_{a : α} [0, bound a] ⊆ (α → ℝ)` is
   compact (`isCompact_compactCube`) and closed (`isClosed_compactCube`), and every tree
   supermartingale with `M [] ≤ c` lies in `compactCube (fun σ ↦ 2 ^ σ.length * c)`.
2. **Decidable rational open-box cover test (`coversCompactCube`)**: evaluates finite rational
   open-box families over finite Cartesian products of 1D endpoint-and-midpoint sample grids on
   active coordinates (`coversCompactCube_eq_true_iff`), without interval-merging combinatorics.
3. **Effective compactness (`rePred_compactCube_subset_biUnion`)**: uniform computability of
   `coversCompactCube` (`computable_coversCompactCube_param`, `computable_coversCompactCube`)
   yields `REPred` openness-cover decidability for arbitrary `REPred` rational box families.

## Main declarations

- `Papers.arxiv_2112_14416.compactCube`, `Papers.arxiv_2112_14416.isCompact_compactCube`,
  `Papers.arxiv_2112_14416.isClosed_compactCube`,
  `Papers.arxiv_2112_14416.mem_compactCube_of_isSupermartingale`,
  `Papers.arxiv_2112_14416.coversCompactCube`,
  `Papers.arxiv_2112_14416.coversCompactCube_eq_true_iff`,
  `Papers.arxiv_2112_14416.computable_coversCompactCube_param`,
  `Papers.arxiv_2112_14416.computable_coversCompactCube`,
  `Papers.arxiv_2112_14416.compactCube_subset_biUnion_iff_exists_coversCompactCube`,
  `Papers.arxiv_2112_14416.rePred_compactCube_subset_biUnion`.

## Source correspondence

Corresponds to `generalizebetting3combine.tex`:

- Footnote `\label{singfootnote0}` and Claim `\label{singeqgen1}` (lines 71–131, effective
  compactness of bounded supermartingale history cubes and c.e. search over finite rational
  open-box covers):
  `compactCube`, `isCompact_compactCube`, `mem_compactCube_of_isSupermartingale`,
  `coversCompactCube`, `coversCompactCube_eq_true_iff`,
  `computable_coversCompactCube_param`,
  `compactCube_subset_biUnion_iff_exists_coversCompactCube`,
  `rePred_compactCube_subset_biUnion`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_14416

open Computability
open scoped Topology

/-! ### 1. Compact rational cubes in `α → ℝ` -/

/-- The compact coordinatewise closed cube `∏_{a : α} [0, bound a]` inside `α → ℝ`. -/
def compactCube {α : Type*} (bound : α → ℚ) : Set (α → ℝ) :=
  {x : α → ℝ | ∀ a : α, 0 ≤ x a ∧ x a ≤ (bound a : ℝ)}

/-- Definitional unfolding of `compactCube`. -/
theorem compactCube_def {α : Type*} (bound : α → ℚ) :
    compactCube bound = {x : α → ℝ | ∀ a : α, 0 ≤ x a ∧ x a ≤ (bound a : ℝ)} := by rfl

@[grind =]
theorem mem_compactCube_iff {α : Type*} {bound : α → ℚ} {x : α → ℝ} :
    x ∈ compactCube bound ↔ ∀ a : α, 0 ≤ x a ∧ x a ≤ (bound a : ℝ) := by
  rw [compactCube_def, Set.mem_ofPred_eq]

theorem compactCube_eq_pi {α : Type*} (bound : α → ℚ) :
    compactCube bound = Set.pi Set.univ (fun a ↦ Set.Icc (0 : ℝ) (bound a : ℝ)) := by
  ext x
  simp only [compactCube_def, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
    forall_true_left]

/-- **Tychonoff compactness of `compactCube bound`** in the product topology on `α → ℝ`. -/
theorem isCompact_compactCube {α : Type*} (bound : α → ℚ) : IsCompact (compactCube bound) := by
  rw [compactCube_eq_pi]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- `compactCube bound` is closed in `α → ℝ`. -/
theorem isClosed_compactCube {α : Type*} (bound : α → ℚ) : IsClosed (compactCube bound) := by
  rw [compactCube_eq_pi]; exact isClosed_set_pi fun _ _ ↦ isClosed_Icc

/-- Whenever `0 ≤ bound a` for all `a`, `compactCube bound` is nonempty (witnessed by `0`). -/
theorem nonempty_compactCube_of_nonneg {α : Type*} {bound : α → ℚ}
    (hbound : ∀ a : α, 0 ≤ bound a) : (compactCube bound).Nonempty :=
  ⟨fun _ ↦ 0, fun a ↦ ⟨le_rfl, Rat.cast_nonneg.mpr (hbound a)⟩⟩

/-- Every tree supermartingale `M` with root capital `M [] ≤ c` (`c : ℚ`) lies in the
dyadically bounded compact cube `compactCube (fun σ ↦ 2 ^ σ.length * c)`. -/
theorem mem_compactCube_of_isSupermartingale {M : List Bool → ℝ} (hM : IsSupermartingale M)
    {c : ℚ} (hc : M [] ≤ (c : ℝ)) :
    M ∈ compactCube (fun σ : List Bool ↦ (2 : ℚ) ^ σ.length * c) := by
  intro σ; refine ⟨hM.nonneg σ, ?_⟩; push_cast
  exact (hM.le_two_pow_mul_nil σ).trans (mul_le_mul_of_nonneg_left hc (by positivity))

/-! ### 2. Sorted rational grid points, consecutive midpoints, and finite Cartesian grids -/

private def insertSortedRat (q : ℚ) (l : List ℚ) : List ℚ :=
  l.filter (fun x ↦ decide (x < q)) ++ [q] ++ l.filter (fun x ↦ decide (q < x))

private lemma mem_insertSortedRat {x q : ℚ} {l : List ℚ} :
    x ∈ insertSortedRat q l ↔ x = q ∨ x ∈ l := by
  simp only [insertSortedRat, List.append_assoc, List.singleton_append, List.mem_append,
    List.mem_filter, List.mem_cons, decide_eq_true_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hx, -⟩ | rfl | ⟨hx, -⟩
    · exact Or.inr hx
    · exact Or.inl rfl
    · exact Or.inr hx
  · rcases h with rfl | hx
    · exact Or.inr (Or.inl rfl)
    · rcases lt_trichotomy x q with hlt | rfl | hgt
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hx, hgt⟩)

private lemma pairwise_lt_insertSortedRat (q : ℚ) {l : List ℚ} (hl : l.Pairwise (· < ·)) :
    (insertSortedRat q l).Pairwise (· < ·) := by
  rw [insertSortedRat, List.append_assoc, List.pairwise_append]
  refine ⟨hl.filter _, ?_, ?_⟩
  · rw [List.singleton_append, List.pairwise_cons]
    exact ⟨fun z hz ↦ by simpa using (List.mem_filter.mp hz).2, hl.filter _⟩
  · intro x hx z hz
    have hxq : x < q := by simpa using (List.mem_filter.mp hx).2
    rw [List.singleton_append, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hxq
    · exact hxq.trans (by simpa using (List.mem_filter.mp hz).2)

private def sortUniqueRat (l : List ℚ) : List ℚ := l.foldr insertSortedRat []

private lemma mem_sortUniqueRat {x : ℚ} {l : List ℚ} : x ∈ sortUniqueRat l ↔ x ∈ l := by
  induction l with
  | nil => simp [sortUniqueRat]
  | cons q qs ih =>
    change x ∈ insertSortedRat q (sortUniqueRat qs) ↔ x ∈ q :: qs
    rw [mem_insertSortedRat, ih, List.mem_cons]

private lemma pairwise_lt_sortUniqueRat (l : List ℚ) : (sortUniqueRat l).Pairwise (· < ·) := by
  induction l with
  | nil => simp [sortUniqueRat]
  | cons q qs ih => exact pairwise_lt_insertSortedRat q ih

private def midpointsRat (l : List ℚ) : List ℚ :=
  (List.range (l.length - 1)).map fun i ↦ (l.getD i 0 + l.getD (i + 1) 0) / 2

private lemma mem_midpointsRat_iff {s : ℚ} {l : List ℚ} :
    s ∈ midpointsRat l ↔ ∃ (i : ℕ) (hi : i + 1 < l.length),
      s = (l[i]'(Nat.lt_of_succ_lt hi) + l[i + 1]'hi) / 2 := by
  simp only [midpointsRat, List.mem_map, List.mem_range]
  refine ⟨fun ⟨i, hi, hs⟩ ↦ ?_, fun ⟨i, hi, hs⟩ ↦ ⟨i, by omega, ?_⟩⟩
  · have hi' : i + 1 < l.length := by omega
    have hi₀ : i < l.length := Nat.lt_of_succ_lt hi'
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at hs
    exact ⟨i, hi', hs.symm⟩
  · have hi₀ : i < l.length := Nat.lt_of_succ_lt hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, hs]

private def gridPts1D (B : ℚ) (rawPts : List ℚ) : List ℚ :=
  sortUniqueRat (0 :: B :: rawPts.filter (fun q ↦ decide (0 < q ∧ q < B)))

private def samplePts1D (B : ℚ) (rawPts : List ℚ) : List ℚ :=
  gridPts1D B rawPts ++ midpointsRat (gridPts1D B rawPts)

private lemma zero_mem_gridPts1D (B : ℚ) (rawPts : List ℚ) : 0 ∈ gridPts1D B rawPts := by
  simp [gridPts1D, mem_sortUniqueRat]

private lemma bound_mem_gridPts1D (B : ℚ) (rawPts : List ℚ) : B ∈ gridPts1D B rawPts := by
  simp [gridPts1D, mem_sortUniqueRat]

private lemma nonneg_and_le_of_mem_gridPts1D {B q : ℚ} (hB : 0 ≤ B) {rawPts : List ℚ}
    (hq : q ∈ gridPts1D B rawPts) : 0 ≤ q ∧ q ≤ B := by
  simp only [gridPts1D, mem_sortUniqueRat, List.mem_cons, List.mem_filter,
    decide_eq_true_eq] at hq
  rcases hq with rfl | rfl | ⟨-, hpos, hlt⟩
  · exact ⟨le_rfl, hB⟩
  · exact ⟨hB, le_rfl⟩
  · exact ⟨hpos.le, hlt.le⟩

private lemma nonneg_and_le_of_mem_samplePts1D {B s : ℚ} (hB : 0 ≤ B) {rawPts : List ℚ}
    (hs : s ∈ samplePts1D B rawPts) : 0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ (B : ℝ) := by
  simp only [samplePts1D, List.mem_append] at hs
  rcases hs with hgrid | hmid
  · obtain ⟨h₀, h₁⟩ := nonneg_and_le_of_mem_gridPts1D hB hgrid
    exact ⟨Rat.cast_nonneg.mpr h₀, Rat.cast_le.mpr h₁⟩
  · obtain ⟨i, hi, rfl⟩ := mem_midpointsRat_iff.mp hmid
    have h₀ := nonneg_and_le_of_mem_gridPts1D hB (List.getElem_mem (Nat.lt_of_succ_lt hi))
    have h₁ := nonneg_and_le_of_mem_gridPts1D hB (List.getElem_mem hi)
    have hle : (0 : ℚ) ≤ ((gridPts1D B rawPts)[i] + (gridPts1D B rawPts)[i + 1]) / 2 ∧
        ((gridPts1D B rawPts)[i] + (gridPts1D B rawPts)[i + 1]) / 2 ≤ B :=
      ⟨by linarith, by linarith⟩
    exact ⟨Rat.cast_nonneg.mpr hle.1, Rat.cast_le.mpr hle.2⟩

private lemma exists_adj_lt_btwn {l : List ℚ} {r : ℝ} (hne : ∀ p ∈ l, r ≠ (p : ℝ))
    {i₀ j₀ : ℕ} (hij : i₀ < j₀) (hj : j₀ < l.length)
    (hlo : (l[i₀]'(lt_trans hij hj) : ℝ) < r) (hhi : r < (l[j₀]'hj : ℝ)) :
    ∃ (i : ℕ) (hi : i + 1 < l.length),
      (l[i]'(Nat.lt_of_succ_lt hi) : ℝ) < r ∧ r < (l[i + 1]'hi : ℝ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, j₀ - i₀ = d := ⟨j₀ - i₀, rfl⟩
  induction d generalizing i₀ with
  | zero => omega
  | succ d ih =>
    by_cases hstep : i₀ + 1 = j₀
    · subst hstep; exact ⟨i₀, hj, hlo, hhi⟩
    · have hi₁ : i₀ + 1 < j₀ := by omega
      have hi₁_len : i₀ + 1 < l.length := lt_trans hi₁ hj
      rcases lt_or_gt_of_ne (hne _ (List.getElem_mem hi₁_len)) with hlt | hgt
      · exact ⟨i₀, hi₁_len, hlo, hlt⟩
      · exact ih hi₁ hgt (by omega)

private lemma exists_mem_samplePts1D_iff_eq {B : ℚ} (hB : 0 ≤ B) (rawPts : List ℚ)
    {r : ℝ} (hr : 0 ≤ r ∧ r ≤ (B : ℝ)) :
    ∃ s ∈ samplePts1D B rawPts,
      (∀ q : ℚ, (0 < q ∧ q < B → q ∈ rawPts) → ((q : ℝ) < r ↔ (q : ℝ) < (s : ℝ))) ∧
        (∀ q : ℚ, (0 < q ∧ q < B → q ∈ rawPts) → (r < (q : ℝ) ↔ (s : ℝ) < (q : ℝ))) := by
  by_cases hhit : ∃ p ∈ gridPts1D B rawPts, r = (p : ℝ)
  · obtain ⟨p, hp, rfl⟩ := hhit
    exact ⟨p, List.mem_append_left _ hp, fun _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  · push Not at hhit
    have h0r : (0 : ℝ) < r :=
      lt_of_le_of_ne hr.1 fun h ↦ hhit 0 (zero_mem_gridPts1D B rawPts) (by simpa using h.symm)
    have hrB : r < (B : ℝ) := lt_of_le_of_ne hr.2 (hhit B (bound_mem_gridPts1D B rawPts))
    have hpw : (gridPts1D B rawPts).Pairwise (· < ·) := pairwise_lt_sortUniqueRat _
    obtain ⟨i₀, hi₀, hpts₀⟩ := List.mem_iff_getElem.mp (zero_mem_gridPts1D B rawPts)
    obtain ⟨j₀, hj₀, hptsB⟩ := List.mem_iff_getElem.mp (bound_mem_gridPts1D B rawPts)
    have hij : i₀ < j₀ := by
      by_contra hnot
      rcases eq_or_lt_of_le (not_lt.mp hnot) with rfl | hlt
      · have h0B : (0 : ℚ) = B := hpts₀.symm.trans hptsB
        have h0Br : (0 : ℝ) = (B : ℝ) := by exact_mod_cast h0B
        linarith
      · have hgt : (gridPts1D B rawPts)[j₀] < (gridPts1D B rawPts)[i₀] :=
          List.pairwise_iff_getElem.mp hpw j₀ i₀ hj₀ hi₀ hlt
        rw [hptsB, hpts₀] at hgt
        have hBr : (B : ℝ) < 0 := by exact_mod_cast hgt
        linarith
    obtain ⟨i, hi, hlo_r, hhi_r⟩ := exists_adj_lt_btwn hhit hij hj₀
      (by rw [hpts₀]; exact_mod_cast h0r) (by rw [hptsB]; exact hrB)
    let p₁ := (gridPts1D B rawPts)[i]'(Nat.lt_of_succ_lt hi)
    let p₂ := (gridPts1D B rawPts)[i + 1]'hi
    let s : ℚ := (p₁ + p₂) / 2
    have hs_mem : s ∈ samplePts1D B rawPts :=
      List.mem_append_right _ (mem_midpointsRat_iff.mpr ⟨i, hi, rfl⟩)
    have hp₁₂ : (p₁ : ℝ) < (p₂ : ℝ) := lt_trans hlo_r hhi_r
    have hp₁s : (p₁ : ℝ) < (s : ℝ) := by
      change (p₁ : ℝ) < (((p₁ + p₂) / 2 : ℚ) : ℝ); push_cast; linarith
    have hsp₂ : (s : ℝ) < (p₂ : ℝ) := by
      change (((p₁ + p₂) / 2 : ℚ) : ℝ) < (p₂ : ℝ); push_cast; linarith
    have hno_btwn : ∀ q : ℚ, (0 < q ∧ q < B → q ∈ rawPts) → q ≤ p₁ ∨ p₂ ≤ q := by
      intro q hqraw; by_contra hnot; push Not at hnot; obtain ⟨hp₁q, hqp₂⟩ := hnot
      have hp₁_b := nonneg_and_le_of_mem_gridPts1D hB (List.getElem_mem (Nat.lt_of_succ_lt hi))
      have hp₂_b := nonneg_and_le_of_mem_gridPts1D hB (List.getElem_mem hi)
      have hq_in : 0 < q ∧ q < B := ⟨lt_of_le_of_lt hp₁_b.1 hp₁q, lt_of_lt_of_le hqp₂ hp₂_b.2⟩
      have hq_pts : q ∈ gridPts1D B rawPts := by
        simp [gridPts1D, mem_sortUniqueRat, hqraw hq_in, hq_in]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq_pts
      rcases le_or_gt j i with hji | hij'
      · rcases eq_or_lt_of_le hji with rfl | hlt
        · exact lt_irrefl _ hp₁q
        · exact not_lt_of_gt
            (List.pairwise_iff_getElem.mp hpw j i hj (Nat.lt_of_succ_lt hi) hlt) hp₁q
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hij') with hEq | hlt
        · subst hEq; exact lt_irrefl _ hqp₂
        · exact not_lt_of_gt (List.pairwise_iff_getElem.mp hpw (i + 1) j hi hj hlt) hqp₂
    refine ⟨s, hs_mem, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rcases hno_btwn q hq with hle | hge
      · have hq₁ : (q : ℝ) ≤ (p₁ : ℝ) := Rat.cast_le.mpr hle
        exact ⟨fun _ ↦ lt_of_le_of_lt hq₁ hp₁s, fun _ ↦ lt_of_le_of_lt hq₁ hlo_r⟩
      · have h₂q : (p₂ : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hge
        exact ⟨fun h ↦ absurd (lt_of_lt_of_le hhi_r h₂q) (not_lt_of_gt h),
          fun h ↦ absurd (lt_of_lt_of_le hsp₂ h₂q) (not_lt_of_gt h)⟩
    · rcases hno_btwn q hq with hle | hge
      · have hq₁ : (q : ℝ) ≤ (p₁ : ℝ) := Rat.cast_le.mpr hle
        exact ⟨fun h ↦ absurd (lt_of_le_of_lt hq₁ hlo_r) (not_lt_of_gt h),
          fun h ↦ absurd (lt_of_le_of_lt hq₁ hp₁s) (not_lt_of_gt h)⟩
      · have h₂q : (p₂ : ℝ) ≤ (q : ℝ) := Rat.cast_le.mpr hge
        exact ⟨fun _ ↦ lt_of_lt_of_le hsp₂ h₂q, fun _ ↦ lt_of_lt_of_le hhi_r h₂q⟩

private def dedupCoords {α : Type*} [DecidableEq α] (l : List α) : List α :=
  l.foldr (fun a acc ↦ if a ∈ acc then acc else a :: acc) []

private lemma mem_dedupCoords {α : Type*} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedupCoords l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupCoords]
  | cons a as ih =>
    change x ∈ (if a ∈ dedupCoords as then dedupCoords as else a :: dedupCoords as) ↔
      x ∈ a :: as
    split_ifs with h
    · rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun hx ↦ hx.elim (fun hxa ↦ ih.mp (hxa ▸ h)) id⟩
    · rw [List.mem_cons, List.mem_cons, ih]

private def boxCoords {α : Type*} [DecidableEq α] (boxes : List (RatBox α)) : List α :=
  dedupCoords (boxes.flatten.map Prod.fst)

private lemma mem_boxCoords_of_mem {α : Type*} [DecidableEq α] {boxes : List (RatBox α)}
    {B : RatBox α} (hB : B ∈ boxes) {b : RatBound α} (hb : b ∈ B) :
    b.1 ∈ boxCoords boxes :=
  mem_dedupCoords.mpr (List.mem_map_of_mem (List.mem_flatten.mpr ⟨B, hB, hb⟩))

private def coordRawPts {α : Type*} [DecidableEq α] (boxes : List (RatBox α)) (a : α) :
    List ℚ :=
  boxes.flatten.flatMap fun b ↦ if b.1 = a then b.2.1.toList ++ b.2.2.toList else []

private lemma mem_coordRawPts_lo {α : Type*} [DecidableEq α] {boxes : List (RatBox α)}
    {B : RatBox α} (hB : B ∈ boxes) {b : RatBound α} (hb : b ∈ B) {q : ℚ} (hq : q ∈ b.2.1) :
    q ∈ coordRawPts boxes b.1 := by
  rw [coordRawPts, List.mem_flatMap]
  refine ⟨b, List.mem_flatten.mpr ⟨B, hB, hb⟩, ?_⟩
  cases hopt : b.2.1 with
  | none => simp [hopt] at hq
  | some r => simp only [hopt, Option.mem_def, Option.some.injEq] at hq; subst hq; simp

private lemma mem_coordRawPts_hi {α : Type*} [DecidableEq α] {boxes : List (RatBox α)}
    {B : RatBox α} (hB : B ∈ boxes) {b : RatBound α} (hb : b ∈ B) {q : ℚ} (hq : q ∈ b.2.2) :
    q ∈ coordRawPts boxes b.1 := by
  rw [coordRawPts, List.mem_flatMap]
  refine ⟨b, List.mem_flatten.mpr ⟨B, hB, hb⟩, ?_⟩
  cases hopt : b.2.2 with
  | none => simp [hopt] at hq
  | some r => simp only [hopt, Option.mem_def, Option.some.injEq] at hq; subst hq; simp

private def lookupRat {α : Type*} [DecidableEq α] (assign : List (α × ℚ)) (a : α) : ℚ :=
  assign.foldr (fun p acc ↦ if p.1 = a then p.2 else acc) 0

private lemma lookupRat_map_eq {α : Type*} [DecidableEq α] (s : α → ℚ) {cs : List α} {a : α}
    (ha : a ∈ cs) : lookupRat (cs.map fun c ↦ (c, s c)) a = s a := by
  induction cs with
  | nil => nomatch ha
  | cons c cs ih =>
    simp only [List.map_cons, lookupRat, List.foldr_cons]
    by_cases hca : c = a
    · simp [hca]
    · simp only [hca, ↓reduceIte]; exact ih ((List.mem_cons.mp ha).resolve_left (Ne.symm hca))

private lemma lookupRat_in_cube {α : Type*} [DecidableEq α] {bound : α → ℚ}
    (hbound : ∀ a : α, 0 ≤ bound a) {assign : List (α × ℚ)}
    (hassign : ∀ p ∈ assign, 0 ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ (bound p.1 : ℝ)) (a : α) :
    0 ≤ (lookupRat assign a : ℝ) ∧ (lookupRat assign a : ℝ) ≤ (bound a : ℝ) := by
  induction assign with
  | nil => simp [lookupRat, Rat.cast_nonneg.mpr (hbound a)]
  | cons p ps ih =>
    change 0 ≤ ((if p.1 = a then p.2 else lookupRat ps a : ℚ) : ℝ) ∧
      ((if p.1 = a then p.2 else lookupRat ps a : ℚ) : ℝ) ≤ (bound a : ℝ)
    by_cases hpa : p.1 = a
    · subst hpa; simpa using hassign p List.mem_cons_self
    · simp only [hpa, ↓reduceIte]; exact ih fun q hq ↦ hassign q (List.mem_cons_of_mem p hq)

private def evalRatBoundQ {α : Type*} [DecidableEq α] (assign : List (α × ℚ))
    (b : RatBound α) : Bool :=
  (b.2.1.all fun lo ↦ decide (lo < lookupRat assign b.1)) &&
    (b.2.2.all fun hi ↦ decide (lookupRat assign b.1 < hi))

private def evalRatBoxQ {α : Type*} [DecidableEq α] (assign : List (α × ℚ))
    (B : RatBox α) : Bool := B.all (evalRatBoundQ assign)

private lemma evalRatBoundQ_eq_true_iff {α : Type*} [DecidableEq α] (assign : List (α × ℚ))
    (b : RatBound α) :
    evalRatBoundQ assign b = true ↔ evalRatBound (fun a ↦ (lookupRat assign a : ℝ)) b := by
  simp [evalRatBoundQ, evalRatBound_iff, Option.all_eq_true, Rat.cast_lt]

private lemma evalRatBoxQ_eq_true_iff {α : Type*} [DecidableEq α] (assign : List (α × ℚ))
    (B : RatBox α) :
    evalRatBoxQ assign B = true ↔ evalRatBox (fun a ↦ (lookupRat assign a : ℝ)) B := by
  simp [evalRatBoxQ, evalRatBox_iff, List.all_eq_true, evalRatBoundQ_eq_true_iff]

private def sampleGridAux {α : Type*} (samplesFor : α → List ℚ) (cs : List α) :
    List (List (α × ℚ)) :=
  cs.foldr (fun a acc ↦
    (samplesFor a).flatMap fun q ↦ acc.map fun assign ↦ (a, q) :: assign) [[]]

private lemma map_mem_sampleGridAux {α : Type*} (samplesFor : α → List ℚ) (s : α → ℚ)
    {cs : List α} (hs : ∀ a ∈ cs, s a ∈ samplesFor a) :
    (cs.map fun a ↦ (a, s a)) ∈ sampleGridAux samplesFor cs := by
  induction cs with
  | nil => simp [sampleGridAux]
  | cons a cs ih =>
    change (a, s a) :: cs.map (fun c ↦ (c, s c)) ∈
      (samplesFor a).flatMap fun q ↦
        (sampleGridAux samplesFor cs).map fun assign ↦ (a, q) :: assign
    rw [List.mem_flatMap]
    exact ⟨s a, hs a List.mem_cons_self,
      List.mem_map.mpr ⟨cs.map fun c ↦ (c, s c),
        ih fun c hc ↦ hs c (List.mem_cons_of_mem a hc), rfl⟩⟩

private lemma forall_mem_of_mem_sampleGridAux {α : Type*} (samplesFor : α → List ℚ)
    {cs : List α} {assign : List (α × ℚ)} (hmem : assign ∈ sampleGridAux samplesFor cs) :
    ∀ p ∈ assign, p.2 ∈ samplesFor p.1 := by
  induction cs generalizing assign with
  | nil =>
    simp only [sampleGridAux, List.foldr_nil, List.mem_singleton] at hmem
    subst hmem; intro p hp; nomatch hp
  | cons a cs ih =>
    change assign ∈ (samplesFor a).flatMap
      (fun q ↦ (sampleGridAux samplesFor cs).map fun rest ↦ (a, q) :: rest) at hmem
    rw [List.mem_flatMap] at hmem
    obtain ⟨q, hq, hmap⟩ := hmem
    obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hmap
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact hq
    · exact ih hrest p hp'

/-- **Decidable finite rational box cover test**: tests whether the finite family `boxes` of
rational open boxes covers `compactCube bound` by evaluating `boxes.any` on every tuple in the
finite Cartesian product of 1D endpoint-and-midpoint sample grids over the active coordinates of
`boxes`. -/
def coversCompactCube {α : Type*} [DecidableEq α] (bound : α → ℚ)
    (boxes : List (RatBox α)) : Bool :=
  (sampleGridAux (fun a ↦ samplePts1D (bound a) (coordRawPts boxes a))
    (boxCoords boxes)).all fun assign ↦ boxes.any (evalRatBoxQ assign)

private lemma coversCompactCube_def {α : Type*} [DecidableEq α] (bound : α → ℚ)
    (boxes : List (RatBox α)) :
    coversCompactCube bound boxes =
      ((sampleGridAux (fun a ↦ samplePts1D (bound a) (coordRawPts boxes a))
        (boxCoords boxes)).all fun assign ↦ boxes.any (evalRatBoxQ assign)) := by rfl

@[simp]
theorem coversCompactCube_nil {α : Type*} [DecidableEq α] (bound : α → ℚ) :
    coversCompactCube bound ([] : List (RatBox α)) = false := by rfl

/-- **Soundness and completeness of `coversCompactCube`**: whenever `0 ≤ bound a` for all
`a : α`, `coversCompactCube bound boxes = true` holds if and only if `boxes` covers
`compactCube bound`. -/
theorem coversCompactCube_eq_true_iff {α : Type*} [DecidableEq α] {bound : α → ℚ}
    (hbound : ∀ a : α, 0 ≤ bound a) (boxes : List (RatBox α)) :
    coversCompactCube bound boxes = true ↔
      compactCube bound ⊆ ⋃ B ∈ boxes, {x : α → ℝ | evalRatBox x B} := by
  rw [coversCompactCube_def, List.all_eq_true]
  simp only [List.any_eq_true]
  refine ⟨fun hcov x hx ↦ ?_, fun hsub assign hassign ↦ ?_⟩
  · classical
    have hex : ∀ a : α, ∃ s ∈ samplePts1D (bound a) (coordRawPts boxes a),
        (∀ q : ℚ, (0 < q ∧ q < bound a → q ∈ coordRawPts boxes a) →
          ((q : ℝ) < x a ↔ (q : ℝ) < (s : ℝ))) ∧
        (∀ q : ℚ, (0 < q ∧ q < bound a → q ∈ coordRawPts boxes a) →
          (x a < (q : ℝ) ↔ (s : ℝ) < (q : ℝ))) :=
      fun a ↦ exists_mem_samplePts1D_iff_eq (hbound a) (coordRawPts boxes a) (hx a)
    let sOf (a : α) : ℚ := Classical.choose (hex a)
    have hs_spec (a : α) := Classical.choose_spec (hex a)
    let assign : List (α × ℚ) := (boxCoords boxes).map fun a ↦ (a, sOf a)
    have hmem_grid : assign ∈ sampleGridAux
        (fun a ↦ samplePts1D (bound a) (coordRawPts boxes a)) (boxCoords boxes) :=
      map_mem_sampleGridAux _ sOf fun a _ ↦ (hs_spec a).1
    obtain ⟨B, hB, hevalQ⟩ := hcov assign hmem_grid
    rw [evalRatBoxQ_eq_true_iff] at hevalQ
    refine Set.mem_iUnion₂.mpr ⟨B, hB, evalRatBox_iff.mpr fun b hb ↦ ?_⟩
    have hlook : lookupRat assign b.1 = sOf b.1 :=
      lookupRat_map_eq sOf (mem_boxCoords_of_mem hB hb)
    have hbQ := evalRatBox_iff.mp hevalQ b hb
    rw [evalRatBound_iff, hlook] at hbQ
    rw [evalRatBound_iff]
    exact ⟨fun lo hlo ↦ ((hs_spec b.1).2.1 lo (fun _ ↦ mem_coordRawPts_lo hB hb hlo)).mpr
        (hbQ.1 lo hlo),
      fun hi hhi ↦ ((hs_spec b.1).2.2 hi (fun _ ↦ mem_coordRawPts_hi hB hb hhi)).mpr
        (hbQ.2 hi hhi)⟩
  · have hpt : (fun a ↦ (lookupRat assign a : ℝ)) ∈ compactCube bound := fun a ↦
      lookupRat_in_cube hbound (fun p hp ↦ nonneg_and_le_of_mem_samplePts1D (hbound p.1)
        (forall_mem_of_mem_sampleGridAux _ hassign p hp)) a
    obtain ⟨B, hB, heval⟩ := Set.mem_iUnion₂.mp (hsub hpt)
    exact ⟨B, hB, (evalRatBoxQ_eq_true_iff assign B).mpr heval⟩

/-- Positive non-vacuity witness for `coversCompactCube`: `[(-1, 2)]` covers `[0, 1]` on
`Unit`. -/
theorem coversCompactCube_unit_singleton_true :
    coversCompactCube (fun _ : Unit ↦ (1 : ℚ))
      [[((), some (-1 : ℚ), some (2 : ℚ))]] = true := by
  rw [coversCompactCube_eq_true_iff (fun _ ↦ by norm_num)]
  intro x hx
  have hx0 := hx ()
  refine Set.mem_iUnion₂.mpr ⟨[((), some (-1 : ℚ), some (2 : ℚ))], by simp, ?_⟩
  simp only [evalRatBox_cons, evalRatBox_nil, and_true, evalRatBound_mk, Option.mem_def,
    Option.some.injEq]
  norm_num at hx0
  exact ⟨fun l hl ↦ by subst hl; norm_num; linarith, fun u hu ↦ by subst hu; norm_num; linarith⟩

/-- Negative non-tautology witness for `coversCompactCube`: `[(-1, 1/2)]` does not cover
`[0, 1]` on `Unit`. -/
theorem coversCompactCube_unit_half_false :
    coversCompactCube (fun _ : Unit ↦ (1 : ℚ))
      [[((), some (-1 : ℚ), some ((1 : ℚ) / 2))]] = false := by
  rw [Bool.eq_false_iff]; intro htrue
  have hsub := (coversCompactCube_eq_true_iff (fun _ : Unit ↦ by norm_num) _).mp htrue
  have hmem : (fun _ : Unit ↦ (1 : ℝ)) ∈ compactCube (fun _ : Unit ↦ (1 : ℚ)) := by
    intro _; norm_num
  obtain ⟨B, hB, heval⟩ := Set.mem_iUnion₂.mp (hsub hmem)
  rw [List.mem_singleton.mp hB] at heval
  have hu := (evalRatBound_iff.mp
    (evalRatBox_iff.mp heval ((), some (-1 : ℚ), some ((1 : ℚ) / 2)) List.mem_cons_self)).2
    ((1 : ℚ) / 2) rfl
  norm_num at hu

/-! ### 3. Computability of `coversCompactCube` and the `REPred` compact-cover theorem -/

private lemma computable_insertSortedRat :
    Computable fun p : ℚ × List ℚ ↦ insertSortedRat p.1 p.2 := by
  have hfl : Computable fun p : ℚ × List ℚ ↦ p.2.filter (fun x ↦ decide (x < p.1)) :=
    computable_list_filter Computable.snd
      (computable_rat_lt_bool Computable.snd (Computable.fst.comp Computable.fst))
  have hfr : Computable fun p : ℚ × List ℚ ↦ p.2.filter (fun x ↦ decide (p.1 < x)) :=
    computable_list_filter Computable.snd
      (computable_rat_lt_bool (Computable.fst.comp Computable.fst) Computable.snd)
  have hmid : Computable fun p : ℚ × List ℚ ↦ [p.1] :=
    Primrec.list_cons.to_comp.comp Computable.fst (Computable.const [])
  exact Primrec.list_append.to_comp.comp (Primrec.list_append.to_comp.comp hfl hmid) hfr

private lemma computable_sortUniqueRat : Computable sortUniqueRat :=
  computable_list_foldr Computable.id (Computable.const [])
    (computable_insertSortedRat.comp Computable.snd)

private lemma computable_midpointsRat : Computable midpointsRat := by
  have hrange : Computable fun l : List ℚ ↦ List.range (l.length - 1) :=
    Primrec.list_range.to_comp.comp
      (Primrec.nat_sub.to_comp.comp Primrec.list_length.to_comp (Computable.const 1))
  have hget₀ : Computable fun p : List ℚ × ℕ ↦ p.1.getD p.2 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.fst Computable.snd
  have hget₁ : Computable fun p : List ℚ × ℕ ↦ p.1.getD (p.2 + 1) 0 :=
    (Primrec.list_getD (0 : ℚ)).to_comp.comp Computable.fst
      (Primrec.succ.to_comp.comp Computable.snd)
  exact computable_list_map' hrange
    (computable_rat_div.comp (computable_rat_add.comp hget₀ hget₁) (Computable.const (2 : ℚ)))

private lemma computable_samplePts1D :
    Computable fun p : ℚ × List ℚ ↦ samplePts1D p.1 p.2 := by
  have hin : Computable fun z : (ℚ × List ℚ) × ℚ ↦ decide (0 < z.2 ∧ z.2 < z.1.1) :=
    (Primrec.and.to_comp.comp
      (computable_rat_lt_bool (Computable.const (0 : ℚ)) Computable.snd)
      (computable_rat_lt_bool Computable.snd (Computable.fst.comp Computable.fst))).of_eq
      fun _ ↦ by simp [Bool.decide_and]
  have hfilt : Computable fun p : ℚ × List ℚ ↦
      p.2.filter (fun q ↦ decide (0 < q ∧ q < p.1)) :=
    computable_list_filter Computable.snd hin
  have hgrid : Computable fun p : ℚ × List ℚ ↦ gridPts1D p.1 p.2 :=
    computable_sortUniqueRat.comp
      (Primrec.list_cons.to_comp.comp (Computable.const (0 : ℚ))
        (Primrec.list_cons.to_comp.comp Computable.fst hfilt))
  exact Primrec.list_append.to_comp.comp hgrid (computable_midpointsRat.comp hgrid)

private lemma computable_dedupCoords {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable (dedupCoords : List α → List α) := by
  have hacc : Computable fun q : List α × α × List α ↦ q.2.2 :=
    Computable.snd.comp Computable.snd
  have hfst : Computable fun z : (List α × α × List α) × α ↦ z.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.fst)
  have hsnd : Computable fun z : (List α × α × List α) × α ↦ z.2 := Computable.snd
  have heq0 := computable_eq_bool hfst hsnd
  have heq : Computable fun z : (List α × α × List α) × α ↦ decide (z.1.2.1 = z.2) :=
    heq0.of_eq fun _ ↦ rfl
  have hmem0 := computable_list_any hacc heq
  have hmem : Computable fun q : List α × α × List α ↦ decide (q.2.1 ∈ q.2.2) :=
    hmem0.of_eq fun ⟨_, a, acc⟩ ↦ Bool.eq_iff_iff.mpr <| by
      simp only [List.any_eq_true, decide_eq_true_eq]
      exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have hcons0 := Primrec.list_cons.to_comp.comp
    (Computable.fst.comp (Computable.snd (α := List α) (β := α × List α)))
    (Computable.snd.comp (Computable.snd (α := List α) (β := α × List α)))
  have hcons : Computable fun q : List α × α × List α ↦ q.2.1 :: q.2.2 :=
    hcons0.of_eq fun _ ↦ rfl
  have hstep0 := Computable.cond hmem hacc hcons
  have hstep : Computable fun q : List α × α × List α ↦
      if q.2.1 ∈ q.2.2 then q.2.2 else q.2.1 :: q.2.2 :=
    hstep0.of_eq fun ⟨_, a, acc⟩ ↦ by by_cases h : a ∈ acc <;> simp [h]
  exact computable_list_foldr Computable.id (Computable.const []) hstep

private lemma computable_coordRawPts {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable fun p : List (RatBox α) × α ↦ coordRawPts p.1 p.2 := by
  have hoptList : Computable (Option.toList : Option ℚ → List ℚ) :=
    (Computable.option_casesOn Computable.id (Computable.const [])
      (Primrec.list_cons.to_comp.comp Computable.snd (Computable.const [])).to₂).of_eq
      fun o ↦ by cases o <;> rfl
  have hflat : Computable fun p : List (RatBox α) × α ↦ p.1.flatten :=
    (computable_list_flatten.comp (Computable.fst (α := List (RatBox α)) (β := α))).of_eq
      fun _ ↦ rfl
  have hfstB : Computable fun z : (List (RatBox α) × α) × RatBound α ↦ z.2.1 :=
    Computable.fst.comp Computable.snd
  have hsndA : Computable fun z : (List (RatBox α) × α) × RatBound α ↦ z.1.2 :=
    Computable.snd.comp Computable.fst
  have heq : Computable fun z : (List (RatBox α) × α) × RatBound α ↦ decide (z.2.1 = z.1.2) :=
    (computable_eq_bool hfstB hsndA).of_eq fun _ ↦ rfl
  have hlo0 := hoptList.comp (Computable.fst.comp (Computable.snd.comp
    (Computable.snd (α := List (RatBox α) × α) (β := RatBound α))))
  have hlo : Computable fun z : (List (RatBox α) × α) × RatBound α ↦ z.2.2.1.toList :=
    hlo0.of_eq fun _ ↦ rfl
  have hhi0 := hoptList.comp (Computable.snd.comp (Computable.snd.comp
    (Computable.snd (α := List (RatBox α) × α) (β := RatBound α))))
  have hhi : Computable fun z : (List (RatBox α) × α) × RatBound α ↦ z.2.2.2.toList :=
    hhi0.of_eq fun _ ↦ rfl
  have hboth0 := Primrec.list_append.to_comp.comp hlo hhi
  have hboth : Computable fun z : (List (RatBox α) × α) × RatBound α ↦
      z.2.2.1.toList ++ z.2.2.2.toList :=
    hboth0.of_eq fun _ ↦ rfl
  have hitem0 := Computable.cond heq hboth (Computable.const ([] : List ℚ))
  have hitem : Computable fun z : (List (RatBox α) × α) × RatBound α ↦
      if z.2.1 = z.1.2 then z.2.2.1.toList ++ z.2.2.2.toList else [] :=
    hitem0.of_eq fun ⟨⟨_, a⟩, b⟩ ↦ by by_cases h : b.1 = a <;> simp [h]
  exact computable_list_flatMap hflat hitem

private lemma computable_evalRatBoxQ {α : Type*} [Primcodable α] [DecidableEq α] :
    Computable fun p : List (α × ℚ) × RatBox α ↦ evalRatBoxQ p.1 p.2 := by
  have hlook : Computable fun p : List (α × ℚ) × α ↦ lookupRat p.1 p.2 := by
    have hfstP : Computable fun q : (List (α × ℚ) × α) × (α × ℚ) × ℚ ↦ q.2.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.snd)
    have hsndA : Computable fun q : (List (α × ℚ) × α) × (α × ℚ) × ℚ ↦ q.1.2 :=
      Computable.snd.comp Computable.fst
    have heq0 := computable_eq_bool hfstP hsndA
    have heq : Computable fun q : (List (α × ℚ) × α) × (α × ℚ) × ℚ ↦
        decide (q.2.1.1 = q.1.2) :=
      heq0.of_eq fun _ ↦ rfl
    have ht : Computable fun q : (List (α × ℚ) × α) × (α × ℚ) × ℚ ↦ q.2.1.2 :=
      Computable.snd.comp (Computable.fst.comp Computable.snd)
    have hf : Computable fun q : (List (α × ℚ) × α) × (α × ℚ) × ℚ ↦ q.2.2 :=
      Computable.snd.comp Computable.snd
    have hstep0 := Computable.cond heq ht hf
    have hstep : Computable fun q : (List (α × ℚ) × α) × (α × ℚ) × ℚ ↦
        if q.2.1.1 = q.1.2 then q.2.1.2 else q.2.2 :=
      hstep0.of_eq fun ⟨⟨_, a⟩, p, _⟩ ↦ by by_cases h : p.1 = a <;> simp [h]
    have hlist : Computable fun p : List (α × ℚ) × α ↦ p.1 := Computable.fst
    have hres0 := computable_list_foldr hlist (Computable.const (0 : ℚ)) hstep
    exact hres0.of_eq fun _ ↦ rfl
  have hvalArg : Computable fun p : List (α × ℚ) × RatBound α ↦ (p.1, p.2.1) :=
    Computable.fst.pair (Computable.fst.comp Computable.snd)
  have hval0 := hlook.comp hvalArg
  have hval : Computable fun p : List (α × ℚ) × RatBound α ↦ lookupRat p.1 p.2.1 :=
    hval0.of_eq fun _ ↦ rfl
  have hval'0 := hval.comp (Computable.fst (α := List (α × ℚ) × RatBound α) (β := ℚ))
  have hval' : Computable fun z : (List (α × ℚ) × RatBound α) × ℚ ↦
      lookupRat z.1.1 z.1.2.1 :=
    hval'0.of_eq fun _ ↦ rfl
  have hsndQ : Computable fun z : (List (α × ℚ) × RatBound α) × ℚ ↦ z.2 := Computable.snd
  have hloOpt : Computable fun p : List (α × ℚ) × RatBound α ↦ p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hhiOpt : Computable fun p : List (α × ℚ) × RatBound α ↦ p.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have hloPred0 := computable_rat_lt_bool hsndQ hval'
  have hloPred : Computable fun z : (List (α × ℚ) × RatBound α) × ℚ ↦
      decide (z.2 < lookupRat z.1.1 z.1.2.1) :=
    hloPred0.of_eq fun _ ↦ rfl
  have hhiPred0 := computable_rat_lt_bool hval' hsndQ
  have hhiPred : Computable fun z : (List (α × ℚ) × RatBound α) × ℚ ↦
      decide (lookupRat z.1.1 z.1.2.1 < z.2) :=
    hhiPred0.of_eq fun _ ↦ rfl
  have hlo0 := computable_option_all hloOpt hloPred
  have hlo : Computable fun p : List (α × ℚ) × RatBound α ↦
      p.2.2.1.all fun lo ↦ decide (lo < lookupRat p.1 p.2.1) :=
    hlo0.of_eq fun _ ↦ rfl
  have hhi0 := computable_option_all hhiOpt hhiPred
  have hhi : Computable fun p : List (α × ℚ) × RatBound α ↦
      p.2.2.2.all fun hi ↦ decide (lookupRat p.1 p.2.1 < hi) :=
    hhi0.of_eq fun _ ↦ rfl
  have hbnd0 := Primrec.and.to_comp.comp hlo hhi
  have hbnd : Computable fun p : List (α × ℚ) × RatBound α ↦ evalRatBoundQ p.1 p.2 :=
    hbnd0.of_eq fun _ ↦ rfl
  have hbndPair : Computable fun q : (List (α × ℚ) × RatBox α) × RatBound α ↦ (q.1.1, q.2) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hbnd'0 := hbnd.comp hbndPair
  have hbnd' : Computable fun q : (List (α × ℚ) × RatBox α) × RatBound α ↦
      evalRatBoundQ q.1.1 q.2 :=
    hbnd'0.of_eq fun _ ↦ rfl
  have hbs : Computable fun p : List (α × ℚ) × RatBox α ↦ p.2 := Computable.snd
  have hall0 := computable_list_all hbs hbnd'
  exact hall0.of_eq fun _ ↦ rfl

/-- **Uniform computability of `coversCompactCube`**: for any computable bound family
`bound : Param → α → ℚ` on `[Primcodable Param] [Primcodable α] [DecidableEq α]`,
`(param, boxes) ↦ coversCompactCube (bound param) boxes` is computable. -/
theorem computable_coversCompactCube_param {Param α : Type*}
    [Primcodable Param] [Primcodable α] [DecidableEq α]
    {bound : Param → α → ℚ} (hbound : Computable₂ bound) :
    Computable fun p : Param × List (RatBox α) ↦ coversCompactCube (bound p.1) p.2 := by
  let S := Param × List (RatBox α)
  have hflat0 := computable_list_flatten.comp (Computable.snd (α := Param) (β := List (RatBox α)))
  have hflat : Computable fun s : S ↦ s.2.flatten := hflat0.of_eq fun _ ↦ rfl
  have hfstBnd : Computable fun z : S × RatBound α ↦ z.2.1 := Computable.fst.comp Computable.snd
  have hmapCoords0 := computable_list_map' hflat hfstBnd
  have hmapCoords : Computable fun s : S ↦ s.2.flatten.map Prod.fst :=
    hmapCoords0.of_eq fun _ ↦ rfl
  have hcoords0 := computable_dedupCoords.comp hmapCoords
  have hcoords : Computable fun s : S ↦ boxCoords s.2 := hcoords0.of_eq fun _ ↦ rfl
  have hboundArg : Computable fun sa : S × α ↦ (sa.1.1, sa.2) :=
    (Computable.fst.comp Computable.fst).pair Computable.snd
  have hbound1 : Computable fun p : Param × α ↦ bound p.1 p.2 := hbound
  have hboundVal0 := hbound1.comp hboundArg
  have hboundVal : Computable fun sa : S × α ↦ bound sa.1.1 sa.2 := hboundVal0.of_eq fun _ ↦ rfl
  have hrawArg : Computable fun sa : S × α ↦ (sa.1.2, sa.2) :=
    (Computable.snd.comp Computable.fst).pair Computable.snd
  have hrawVal0 := computable_coordRawPts.comp hrawArg
  have hrawVal : Computable fun sa : S × α ↦ coordRawPts sa.1.2 sa.2 :=
    hrawVal0.of_eq fun _ ↦ rfl
  have hsamples0 := computable_samplePts1D.comp (hboundVal.pair hrawVal)
  have hsamples : Computable fun sa : S × α ↦
      samplePts1D (bound sa.1.1 sa.2) (coordRawPts sa.1.2 sa.2) :=
    hsamples0.of_eq fun _ ↦ rfl
  have hgrid : Computable fun s : S ↦
      sampleGridAux (fun a ↦ samplePts1D (bound s.1 a) (coordRawPts s.2 a)) (boxCoords s.2) := by
    let P := S × α × List (List (α × ℚ))
    have hitemA : Computable fun z : (P × ℚ) × List (α × ℚ) ↦ z.1.1.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
    have hitemQ : Computable fun z : (P × ℚ) × List (α × ℚ) ↦ z.1.2 :=
      Computable.snd.comp Computable.fst
    have hitemRest : Computable fun z : (P × ℚ) × List (α × ℚ) ↦ z.2 := Computable.snd
    have hinnerMap0 := Primrec.list_cons.to_comp.comp (hitemA.pair hitemQ) hitemRest
    have hinnerMap : Computable fun z : (P × ℚ) × List (α × ℚ) ↦
        (z.1.1.2.1, z.1.2) :: z.2 :=
      hinnerMap0.of_eq fun _ ↦ rfl
    have haccP : Computable fun q : P × ℚ ↦ q.1.2.2 :=
      Computable.snd.comp (Computable.snd.comp Computable.fst)
    have hinner0 := computable_list_map' haccP hinnerMap
    have hinner : Computable fun q : P × ℚ ↦
        q.1.2.2.map fun assign ↦ (q.1.2.1, q.2) :: assign :=
      hinner0.of_eq fun _ ↦ rfl
    have hsamplesPArg : Computable fun p : P ↦ (p.1, p.2.1) :=
      Computable.fst.pair (Computable.fst.comp Computable.snd)
    have hsamplesP0 := hsamples.comp hsamplesPArg
    have hsamplesP : Computable fun p : P ↦
        samplePts1D (bound p.1.1 p.2.1) (coordRawPts p.1.2 p.2.1) :=
      hsamplesP0.of_eq fun _ ↦ rfl
    have hstep0 := computable_list_flatMap hsamplesP hinner
    have hstep : Computable fun p : P ↦
        (samplePts1D (bound p.1.1 p.2.1) (coordRawPts p.1.2 p.2.1)).flatMap fun r ↦
          p.2.2.map fun assign ↦ (p.2.1, r) :: assign :=
      hstep0.of_eq fun _ ↦ rfl
    have hinit : Computable fun _ : S ↦ ([[]] : List (List (α × ℚ))) := Computable.const [[]]
    have hgrid0 := computable_list_foldr hcoords hinit hstep
    exact hgrid0.of_eq fun _ ↦ rfl
  have hboxes : Computable fun sa : S × List (α × ℚ) ↦ sa.1.2 :=
    Computable.snd.comp Computable.fst
  have hevalArg : Computable fun sb : (S × List (α × ℚ)) × RatBox α ↦ (sb.1.2, sb.2) :=
    (Computable.snd.comp Computable.fst).pair Computable.snd
  have heval0 := computable_evalRatBoxQ.comp hevalArg
  have heval : Computable fun sb : (S × List (α × ℚ)) × RatBox α ↦
      evalRatBoxQ sb.1.2 sb.2 :=
    heval0.of_eq fun _ ↦ rfl
  have hany0 := computable_list_any hboxes heval
  have hany : Computable fun sa : S × List (α × ℚ) ↦ sa.1.2.any (evalRatBoxQ sa.2) :=
    hany0.of_eq fun _ ↦ rfl
  have hres0 := computable_list_all hgrid hany
  exact hres0.of_eq fun _ ↦ rfl

/-- Non-parametric computability of `coversCompactCube bound` whenever `bound : α → ℚ` is
computable. -/
theorem computable_coversCompactCube {α : Type*} [Primcodable α] [DecidableEq α]
    {bound : α → ℚ} (hbound : Computable bound) :
    Computable (coversCompactCube bound) := by
  have hb₂ : Computable₂ fun (_ : Unit) (a : α) ↦ bound a :=
    (hbound.comp (Computable.snd (α := Unit) (β := α))).to₂
  have hc := computable_coversCompactCube_param hb₂
  have hpair : Computable fun boxes : List (RatBox α) ↦ ((), boxes) :=
    (Computable.const ()).pair Computable.id
  exact (hc.comp hpair).of_eq fun _ ↦ rfl

/-- **Effective finite-subcover equivalence on `compactCube`**: an arbitrary indexed family of
rational open boxes `{B | P (param, B)}` covers `compactCube (bound param)` if and only if
there exists a finite list `boxes` of `P`-boxes satisfying
`coversCompactCube (bound param) boxes`. -/
theorem compactCube_subset_biUnion_iff_exists_coversCompactCube {Param α : Type*}
    [DecidableEq α] {P : Param × RatBox α → Prop} {bound : Param → α → ℚ}
    (hbound : ∀ (param : Param) (a : α), 0 ≤ bound param a) (param : Param) :
    (compactCube (bound param) ⊆
        ⋃ (B : RatBox α) (_ : P (param, B)), {x : α → ℝ | evalRatBox x B}) ↔
      ∃ boxes : List (RatBox α),
        (∀ B ∈ boxes, P (param, B)) ∧ coversCompactCube (bound param) boxes = true := by
  refine ⟨fun hcov ↦ ?_, fun ⟨boxes, hP, htrue⟩ ↦ ?_⟩
  · classical
    let ι := {B : RatBox α // P (param, B)}
    have hcov' : compactCube (bound param) ⊆ ⋃ i : ι, {x : α → ℝ | evalRatBox x i.1} := by
      intro x hx
      obtain ⟨B, hPB, hxB⟩ := Set.mem_iUnion₂.mp (hcov hx)
      exact Set.mem_iUnion.mpr ⟨⟨B, hPB⟩, hxB⟩
    obtain ⟨s, hs⟩ := (isCompact_compactCube (bound param)).elim_finite_subcover
      (fun i : ι ↦ {x : α → ℝ | evalRatBox x i.1})
      (fun i ↦ isOpen_setOf_evalRatBox i.1) hcov'
    let boxes : List (RatBox α) := s.toList.map Subtype.val
    refine ⟨boxes, ?_, (coversCompactCube_eq_true_iff (hbound param) boxes).mpr ?_⟩
    · intro B hB; obtain ⟨i, -, rfl⟩ := List.mem_map.mp hB; exact i.2
    · intro x hx
      obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hs hx)
      exact Set.mem_iUnion₂.mpr
        ⟨i.1, List.mem_map.mpr ⟨i, Finset.mem_toList.mpr his, rfl⟩, hxi⟩
  · refine ((coversCompactCube_eq_true_iff (hbound param) boxes).mp htrue).trans fun x hx ↦ ?_
    obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨B, hP B hB, hxB⟩

/-- `REPred` closure of the finite witness search
`∃ boxes, (∀ B ∈ boxes, P (param, B)) ∧ coversCompactCube (bound param) boxes = true`. -/
theorem rePred_exists_coversCompactCube {Param α : Type*}
    [Primcodable Param] [Primcodable α] [DecidableEq α]
    {P : Param × RatBox α → Prop} (hP : REPred P)
    {bound : Param → α → ℚ} (hbound_comp : Computable₂ bound) :
    REPred fun param : Param ↦
      ∃ boxes : List (RatBox α),
        (∀ B ∈ boxes, P (param, B)) ∧ coversCompactCube (bound param) boxes = true := by
  have hall : REPred fun p : Param × List (RatBox α) ↦ ∀ B ∈ p.2, P (p.1, B) :=
    rePred_forall_mem_list hP
  have hcov : ComputablePred fun p : Param × List (RatBox α) ↦
      coversCompactCube (bound p.1) p.2 = true :=
    computablePred_eq (computable_coversCompactCube_param hbound_comp) (Computable.const true)
  exact rePred_exists (rePred_and hall hcov.to_re)

/-- **Effective Compactness / `REPred` Open Cover Theorem**: if `P : Param × RatBox α → Prop`
is `REPred` and `bound : Param → α → ℚ` is binary computable with `0 ≤ bound param a`, then
the topological open-cover predicate
`compactCube (bound param) ⊆ ⋃ (B : RatBox α) (_ : P (param, B)), {x | evalRatBox x B}`
is recursively enumerable (`REPred`) in `param : Param`. -/
theorem rePred_compactCube_subset_biUnion {Param α : Type*}
    [Primcodable Param] [Primcodable α]
    {P : Param × RatBox α → Prop} (hP : REPred P)
    {bound : Param → α → ℚ} (hbound_comp : Computable₂ bound)
    (hbound_nonneg : ∀ (param : Param) (a : α), 0 ≤ bound param a) :
    REPred fun param : Param ↦
      compactCube (bound param) ⊆
        ⋃ (B : RatBox α) (_ : P (param, B)), {x : α → ℝ | evalRatBox x B} := by
  let _ := Classical.decEq α
  exact (rePred_exists_coversCompactCube hP hbound_comp).of_eq fun param ↦
    (compactCube_subset_biUnion_iff_exists_coversCompactCube hbound_nonneg param).symm

end Papers.arxiv_2112_14416
