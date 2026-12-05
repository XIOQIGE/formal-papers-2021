module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2112_02909.Bottlegraphs
public import PaperLib.Combinatorics.OrderedGraph.Basic
public import PaperLib.Combinatorics.OrderedGraph.Bottlegraph
public import PaperLib.Combinatorics.OrderedGraph.IntervalColoring
public import PaperLib.Combinatorics.OrderedGraph.Tiling

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flexible Interval Colorings of Ordered Graphs (Section 8)

Formalization of Section 8 (`\label{sec:usefulresults}`, lines 1072–1175 of
`main.tex`) of Andrea Freschi and Andrew Treglown,
*Dirac-type results for tilings and coverings in ordered graphs* (`arXiv:2112.02909`), proved
under standard Lean axioms:

1. **Flexible interval colorings**: `contractColor`, `contractColor_def`, `contractColor_val`,
   `monotone_contractColor`, `isIntervalColoring_contractColor_iff`, `IsFlexible`,
   `isFlexible_def`, `isFlexible_iff`, `isFlexible_iff_exists_split` (Definition 7.1),
   `isFlexible_of_intervalChromaticNumber_le_one`, and
   `isFlexible_reverseOrderedGraph_iff`.
2. **Flexible multipartite tilings and blow-ups**: canonical base part sizes `flexibleBaseSizes`
   of total size `2 * r * (r - 1) * h ^ 2` (`sum_flexibleBaseSizes`) with lower bound `r * h`
   (`le_flexibleBaseSizes`, `flexibleBaseSizes_pos`), balanced `ℤ`-perturbation tilings
   (`hasPerfectOrderedTiling_flexibleBaseSizes_add_int`,
   `hasPerfectOrderedTiling_flexibleBaseSizes_toNat`, `exists_flexible_partition_tiling`,
   Lemma 7.2 / `\label{flexibilitylemma1}`), and `t`-blow-up tilings with `ℓ * h` extra vertices
   (`hasPerfectOrderedTiling_flexibleBaseSizes`, `hasPerfectOrderedTiling_flexibleBaseSizes_mul`,
   `hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat`, `exists_flexible_blowup_tiling`,
   Corollary 7.3 / `\label{flexibilitycol1}`).
3. **Inflexibility and critical chromatic number**: fixed prefix cardinality across all minimum
   interval colorings of an inflexible graph (`exists_fixed_prefix_card_of_not_isFlexible`,
   Lemma 7.4 / `\label{flexibilitylemma2}`) and `IsFlexible.of_orderedCriticalChromaticNumber_lt`
   (Corollary 7.5 / `\label{flexibilitycol2}`).
4. **Concrete witnesses**: `not_isFlexible_orderedCompleteMultipartite`,
   `not_isFlexible_orderedCompleteMultipartite_22`, and `isFlexible_singleEdge_zero_two`.

## Main declarations

- `Papers.arxiv_2112_02909.contractColor`, `contractColor_def`, `contractColor_val`,
  `monotone_contractColor`, `isIntervalColoring_contractColor_iff`.
- `Papers.arxiv_2112_02909.IsFlexible`, `isFlexible_def`, `isFlexible_iff`,
  `isFlexible_iff_exists_split`, `isFlexible_of_intervalChromaticNumber_le_one`,
  `isFlexible_reverseOrderedGraph_iff`.
- `Papers.arxiv_2112_02909.flexibleBaseSizes`, `flexibleBaseSizes_def`,
  `le_flexibleBaseSizes`, `flexibleBaseSizes_pos`, `sum_flexibleBaseSizes`,
  `hasPerfectOrderedTiling_flexibleBaseSizes_add_int`,
  `hasPerfectOrderedTiling_flexibleBaseSizes_toNat`, `hasPerfectOrderedTiling_flexibleBaseSizes`,
  `hasPerfectOrderedTiling_flexibleBaseSizes_mul`,
  `hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat`, `exists_flexible_partition_tiling`,
  `exists_flexible_blowup_tiling`.
- `Papers.arxiv_2112_02909.exists_fixed_prefix_card_of_not_isFlexible`,
  `IsFlexible.of_orderedCriticalChromaticNumber_lt`.
- `Papers.arxiv_2112_02909.not_isFlexible_orderedCompleteMultipartite`,
  `not_isFlexible_orderedCompleteMultipartite_22`, `isFlexible_singleEdge_zero_two`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`, Section 8, lines 1072–1175):
- Definition 7.1 (`\label{flexibilitydef}`, lines 1075–1079): `IsFlexible`,
  `isFlexible_iff_exists_split`.
- Lemma 7.2 (`\label{flexibilitylemma1}`, lines 1083–1099): `flexibleBaseSizes`,
  `hasPerfectOrderedTiling_flexibleBaseSizes_add_int`, `exists_flexible_partition_tiling`.
- Corollary 7.3 (`\label{flexibilitycol1}`, lines 1116–1138):
  `hasPerfectOrderedTiling_flexibleBaseSizes_mul`,
  `hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat`, `exists_flexible_blowup_tiling`.
- Lemma 7.4 (`\label{flexibilitylemma2}`, lines 1143–1161):
  `exists_fixed_prefix_card_of_not_isFlexible`.
- Corollary 7.5 (`\label{flexibilitycol2}`, lines 1164–1173):
  `IsFlexible.of_orderedCriticalChromaticNumber_lt`,
  `not_isFlexible_orderedCompleteMultipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

private lemma filter_eq_singleton_iff {n : ℕ} {p : Fin n → Prop} [DecidablePred p] {v : Fin n} :
    (Finset.univ.filter p) = {v} ↔ ∀ u : Fin n, p u ↔ u = v := by
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]

/-! ### 1. Flexible interval colorings and `(r + 1)`-coloring splits -/

section Flexibility

/-- Contract adjacent colors `a.1` and `a.1 + 1` of `Fin (r + 1)` into color `a` of `Fin r`,
shifting all colors above `a.1 + 1` down by `1`. -/
def contractColor {r : ℕ} (a : Fin r) (k : Fin (r + 1)) : Fin r :=
  ⟨if k.1 ≤ a.1 then k.1 else k.1 - 1, by have := a.isLt; have := k.isLt; split_ifs <;> omega⟩

/-- Definitional expansion of `contractColor`. -/
theorem contractColor_def {r : ℕ} (a : Fin r) (k : Fin (r + 1)) :
    contractColor a k =
      ⟨if k.1 ≤ a.1 then k.1 else k.1 - 1,
        by have := a.isLt; have := k.isLt; split_ifs <;> omega⟩ := by rfl

/-- Value of `contractColor a k` as a natural number. -/
@[simp, grind =]
theorem contractColor_val {r : ℕ} (a : Fin r) (k : Fin (r + 1)) :
    (contractColor a k : ℕ) = if k.1 ≤ a.1 then k.1 else k.1 - 1 := by rfl

/-- `contractColor a` is monotone for every `a : Fin r`. -/
theorem monotone_contractColor {r : ℕ} (a : Fin r) : Monotone (contractColor a) := fun k₁ k₂ hk ↦ by
  have hk' : (k₁ : ℕ) ≤ (k₂ : ℕ) := hk
  rw [Fin.le_iff_val_le_val, contractColor_val, contractColor_val]; split_ifs <;> omega

private lemma contractColor_eq_iff {r : ℕ} (a : Fin r) (k₁ k₂ : Fin (r + 1)) :
    contractColor a k₁ = contractColor a k₂ ↔
      k₁ = k₂ ∨ (k₁.1 = a.1 ∧ k₂.1 = a.1 + 1) ∨ (k₁.1 = a.1 + 1 ∧ k₂.1 = a.1) := by
  rw [Fin.ext_iff, Fin.ext_iff, contractColor_val, contractColor_val]; split_ifs <;> omega

/-- Contracting colors `a.1` and `a.1 + 1` of an interval `(r + 1)`-coloring `c` preserves
`IsMonotoneIntervalColoring` iff no edge joins color class `a.1` to color class `a.1 + 1`. -/
theorem isIntervalColoring_contractColor_iff {W : Type*} [Preorder W] {H : SimpleGraph W} {r : ℕ}
    (a : Fin r) {c : W → Fin (r + 1)} (hc : H.IsMonotoneIntervalColoring c) :
    H.IsMonotoneIntervalColoring (contractColor a ∘ c) ↔
      ∀ u v : W, H.Adj u v → ¬ ((c u).1 = a.1 ∧ (c v).1 = a.1 + 1) := by
  rw [isMonotoneIntervalColoring_iff] at hc ⊢
  refine ⟨fun ⟨_, hprop⟩ u v hadj ⟨hu, hv⟩ ↦
      hprop hadj ((contractColor_eq_iff a (c u) (c v)).mpr (Or.inr (Or.inl ⟨hu, hv⟩))),
    fun hno ↦ ⟨(monotone_contractColor a).comp hc.1, fun u v hadj hEq ↦ ?_⟩⟩
  rcases (contractColor_eq_iff a (c u) (c v)).mp hEq with hsame | h₁ | h₂
  · exact hc.2 hadj hsame
  · exact hno u v hadj h₁
  · exact hno v u hadj.symm ⟨h₂.2, h₂.1⟩

/-- An ordered graph `H` on `Fin h` is *flexible* if for every
`i : Fin (H.intervalChromaticNumber - 1)` there exist two minimum interval colorings `cL` and `cR`
of `H` and a vertex `x` such that `cL` and `cR` agree off `x`, with `cL x = i` and `cR x = i + 1`.
-/
def IsFlexible {h : ℕ} (H : SimpleGraph (Fin h)) : Prop :=
  ∀ i : Fin (H.intervalChromaticNumber - 1),
    ∃ (cL cR : Fin h → Fin H.intervalChromaticNumber) (x : Fin h),
      H.IsMonotoneIntervalColoring cL ∧ H.IsMonotoneIntervalColoring cR ∧
      (∀ u : Fin h, u ≠ x → cL u = cR u) ∧
      cL x = ⟨i.1, by omega⟩ ∧ cR x = ⟨i.1 + 1, by omega⟩

/-- Definitional expansion of `IsFlexible`. -/
theorem isFlexible_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    IsFlexible H =
      ∀ i : Fin (H.intervalChromaticNumber - 1),
        ∃ (cL cR : Fin h → Fin H.intervalChromaticNumber) (x : Fin h),
          H.IsMonotoneIntervalColoring cL ∧ H.IsMonotoneIntervalColoring cR ∧
          (∀ u : Fin h, u ≠ x → cL u = cR u) ∧
          cL x = ⟨i.1, by omega⟩ ∧ cR x = ⟨i.1 + 1, by omega⟩ := by rfl

/-- Characterization of `IsFlexible`. -/
@[simp, grind =]
theorem isFlexible_iff {h : ℕ} {H : SimpleGraph (Fin h)} :
    IsFlexible H ↔
      ∀ i : Fin (H.intervalChromaticNumber - 1),
        ∃ (cL cR : Fin h → Fin H.intervalChromaticNumber) (x : Fin h),
          H.IsMonotoneIntervalColoring cL ∧ H.IsMonotoneIntervalColoring cR ∧
          (∀ u : Fin h, u ≠ x → cL u = cR u) ∧
          cL x = ⟨i.1, by omega⟩ ∧ cR x = ⟨i.1 + 1, by omega⟩ := by rfl

private lemma isFlexible_iff_of_eq {h r : ℕ} {H : SimpleGraph (Fin h)}
    (hr_eq : H.intervalChromaticNumber = r) :
    IsFlexible H ↔
      ∀ i : Fin (r - 1),
        ∃ (cL cR : Fin h → Fin r) (x : Fin h),
          H.IsMonotoneIntervalColoring cL ∧ H.IsMonotoneIntervalColoring cR ∧
          (∀ u : Fin h, u ≠ x → cL u = cR u) ∧
          cL x = ⟨i.1, by omega⟩ ∧ cR x = ⟨i.1 + 1, by omega⟩ := by
  subst hr_eq; exact isFlexible_iff

/-- Equivalence of `IsFlexible` with the `(r + 1)`-coloring split formulation
(`V_0 < ... < V_i < {x} < V_{i+1} < ... < V_{r-1}` where `x` has no neighbors in `V_i` or
`V_{i+1}`). -/
theorem isFlexible_iff_exists_split {h : ℕ} {H : SimpleGraph (Fin h)} :
    IsFlexible H ↔
      ∀ i : Fin (H.intervalChromaticNumber - 1),
        ∃ (c : Fin h → Fin (H.intervalChromaticNumber + 1)) (x : Fin h),
          H.IsMonotoneIntervalColoring c ∧
          (Finset.univ.filter fun u ↦ c u = ⟨i.1 + 1, by omega⟩) = {x} ∧
          ∀ u : Fin h, H.Adj x u →
            c u ≠ ⟨i.1, by omega⟩ ∧ c u ≠ ⟨i.1 + 2, by omega⟩ := by
  rw [isFlexible_iff]
  refine forall_congr' fun i ↦ ⟨?_, ?_⟩
  · rintro ⟨cL, cR, x, hcL, hcR, hoff, hxL, hxR⟩
    have hi := i.isLt
    rw [isMonotoneIntervalColoring_iff] at hcL hcR
    have hle_left : ∀ u : Fin h, u < x → (cL u : ℕ) ≤ i.1 := fun u hux ↦ by
      simpa [hxL] using Fin.le_iff_val_le_val.mp (hcL.1 hux.le)
    have hge_right : ∀ u : Fin h, x < u → i.1 + 1 ≤ (cL u : ℕ) := fun u hxu ↦ by
      rw [hoff u hxu.ne']; simpa [hxR] using Fin.le_iff_val_le_val.mp (hcR.1 hxu.le)
    let c : Fin h → Fin (H.intervalChromaticNumber + 1) := fun u ↦
      if u < x then ⟨(cL u).1, by have := (cL u).isLt; omega⟩
      else if u = x then ⟨i.1 + 1, by omega⟩
      else ⟨(cL u).1 + 1, by have := (cL u).isLt; omega⟩
    have hconL : contractColor ⟨i.1, by omega⟩ ∘ c = cL := by
      ext u; simp only [Function.comp_apply, contractColor_val, c]
      by_cases hux : u < x
      · rw [ite_eq_left hux]; dsimp only; exact ite_eq_left (hle_left u hux)
      · rw [ite_eq_right hux]
        by_cases hueq : u = x
        · subst hueq; simp [hxL]
        · have := hge_right u (lt_of_le_of_ne (le_of_not_gt hux) (Ne.symm hueq))
          rw [ite_eq_right hueq]; dsimp only; split_ifs <;> omega
    have hconR : contractColor ⟨i.1 + 1, by omega⟩ ∘ c = cR := by
      ext u; simp only [Function.comp_apply, contractColor_val, c]
      by_cases hux : u < x
      · have := hle_left u hux
        rw [ite_eq_left hux, ← hoff u hux.ne]; dsimp only; split_ifs <;> omega
      · rw [ite_eq_right hux]
        by_cases hueq : u = x
        · subst hueq; simp [hxR]
        · have := hge_right u (lt_of_le_of_ne (le_of_not_gt hux) (Ne.symm hueq))
          rw [ite_eq_right hueq, ← hoff u hueq]; dsimp only; split_ifs <;> omega
    have hc : H.IsMonotoneIntervalColoring c := by
      rw [isMonotoneIntervalColoring_iff]
      refine ⟨fun a b hab ↦ ?_, fun a b hadj hEq ↦ hcL.2 hadj ?_⟩
      · rw [Fin.le_iff_val_le_val]; dsimp only [c]
        by_cases hax : a < x <;> by_cases hbx : b < x
        · rw [ite_eq_left hax, ite_eq_left hbx]; exact hcL.1 hab
        · have := hle_left a hax; rw [ite_eq_left hax, ite_eq_right hbx]
          by_cases hbeq : b = x
          · rw [ite_eq_left hbeq]; dsimp only; omega
          · have := hge_right b (lt_of_le_of_ne (le_of_not_gt hbx) (Ne.symm hbeq))
            rw [ite_eq_right hbeq]; dsimp only; omega
        · exact absurd (lt_of_le_of_lt hab hbx) hax
        · rw [ite_eq_right hax, ite_eq_right hbx]
          by_cases haeq : a = x <;> by_cases hbeq : b = x
          · rw [ite_eq_left haeq, ite_eq_left hbeq]
          · have := hge_right b (lt_of_le_of_ne (le_of_not_gt hbx) (Ne.symm hbeq))
            rw [ite_eq_left haeq, ite_eq_right hbeq]; dsimp only; omega
          · exact absurd (le_antisymm (hbeq ▸ hab) (not_lt.mp hax)) haeq
          · rw [ite_eq_right haeq, ite_eq_right hbeq]
            have : (cL a : ℕ) ≤ (cL b : ℕ) := hcL.1 hab; dsimp only; omega
      · rw [← hconL]; exact congrArg (contractColor ⟨i.1, by omega⟩) hEq
    refine ⟨c, x, hc, filter_eq_singleton_iff.mpr fun u ↦ ?_, fun u hadj ↦ ⟨?_, ?_⟩⟩
    · dsimp only [c]
      by_cases hux : u < x
      · have := hle_left u hux; rw [ite_eq_left hux, Fin.ext_iff]
        dsimp only; exact ⟨fun h ↦ by omega, fun h ↦ absurd h hux.ne⟩
      · rw [ite_eq_right hux]
        by_cases hueq : u = x
        · rw [ite_eq_left hueq]; exact ⟨fun _ ↦ hueq, fun _ ↦ rfl⟩
        · have := hge_right u (lt_of_le_of_ne (le_of_not_gt hux) (Ne.symm hueq))
          rw [ite_eq_right hueq, Fin.ext_iff]
          dsimp only; exact ⟨fun h ↦ by omega, fun h ↦ absurd h hueq⟩
    · intro hcu; apply hcL.2 hadj; rw [← hconL, Function.comp_apply, Function.comp_apply, hcu]
      have hcx : c x = ⟨i.1 + 1, by omega⟩ := by simp [c]
      rw [hcx]; exact Fin.ext (by simp [contractColor_val])
    · intro hcu; apply hcR.2 hadj; rw [← hconR, Function.comp_apply, Function.comp_apply, hcu]
      have hcx : c x = ⟨i.1 + 1, by omega⟩ := by simp [c]
      rw [hcx]; exact Fin.ext (by simp [contractColor_val])
  · rintro ⟨c, x, hc, hx_set, hno⟩
    have hi := i.isLt
    have hx := filter_eq_singleton_iff.mp hx_set
    let iL : Fin H.intervalChromaticNumber := ⟨i.1, by omega⟩
    let iR : Fin H.intervalChromaticNumber := ⟨i.1 + 1, by omega⟩
    have hcx : c x = ⟨i.1 + 1, by omega⟩ := (hx x).mpr rfl
    refine ⟨contractColor iL ∘ c, contractColor iR ∘ c, x, ?_, ?_, fun u hux ↦ ?_,
      Fin.ext (by simp [hcx, iL, contractColor_val]),
      Fin.ext (by simp [hcx, iR, contractColor_val])⟩
    · rw [isIntervalColoring_contractColor_iff iL hc]
      rintro u v hadj ⟨hu, hv⟩
      exact (hno u (((hx v).mp (Fin.ext hv)) ▸ hadj.symm)).1 (Fin.ext hu)
    · rw [isIntervalColoring_contractColor_iff iR hc]
      rintro u v hadj ⟨hu, hv⟩
      exact (hno v (((hx u).mp (Fin.ext hu)) ▸ hadj)).2 (Fin.ext hv)
    · have hne : (c u : ℕ) ≠ i.1 + 1 := fun hval ↦ hux ((hx u).mp (Fin.ext hval))
      apply Fin.ext; simp only [Function.comp_apply, contractColor_val, iL, iR]; split_ifs <;> omega

/-- Every ordered graph with `intervalChromaticNumber ≤ 1` is vacuously flexible. -/
theorem isFlexible_of_intervalChromaticNumber_le_one {h : ℕ} {H : SimpleGraph (Fin h)}
    (hr : H.intervalChromaticNumber ≤ 1) : IsFlexible H :=
  fun ⟨_, hi⟩ ↦ by omega

private lemma isFlexible_reverseOrderedGraph {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) : IsFlexible (reverseOrderedGraph H) := by
  rw [isFlexible_iff_of_eq (intervalChromaticNumber_reverseOrderedGraph H)]
  intro i
  have hi := i.isLt
  obtain ⟨cL, cR, x, hcL, hcR, hoff, hxL, hxR⟩ := isFlexible_iff.mp hflex i.rev
  refine ⟨fun u ↦ (cR u.rev).rev, fun u ↦ (cL u.rev).rev, x.rev, hcR.reverse, hcL.reverse,
    fun u hux ↦ congrArg Fin.rev (hoff u.rev (Fin.rev_eq_iff.ne.mpr hux)).symm, ?_, ?_⟩
  · apply Fin.ext; have hval : (cR x : ℕ) = i.rev.1 + 1 := congrArg Fin.val hxR
    simp only [Fin.rev_rev, Fin.val_rev, hval]; omega
  · apply Fin.ext; have hval : (cL x : ℕ) = i.rev.1 := congrArg Fin.val hxL
    simp only [Fin.rev_rev, Fin.val_rev, hval]; omega

/-- Order reversal on `Fin h` preserves `IsFlexible`. -/
theorem isFlexible_reverseOrderedGraph_iff {h : ℕ} {H : SimpleGraph (Fin h)} :
    IsFlexible (reverseOrderedGraph H) ↔ IsFlexible H :=
  ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using
      isFlexible_reverseOrderedGraph h, isFlexible_reverseOrderedGraph⟩

end Flexibility

/-! ### 2. Flexible multipartite tilings and blow-ups -/

section FlexibleTilings

private lemma hasPerfectOrderedTiling_multipartite_congr {h k : ℕ} {H : SimpleGraph (Fin h)}
    {s₁ s₂ : Fin k → ℕ} (heq : ∀ i, s₁ i = s₂ i)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂) :=
  funext heq ▸ htil

private lemma hasPerfectOrderedTiling_multipartite_zero {h k : ℕ} (H : SimpleGraph (Fin h))
    {s : Fin k → ℕ} (hs : ∀ i, s i = 0) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite s) :=
  hasPerfectOrderedTiling_iff.mpr <| hasPerfectOrderedTilingOn_iff.mpr
    ⟨∅, isOrderedTiling_empty H _, by ext v; have hv := v.isLt; simp [hs] at hv⟩

private lemma hasPerfectOrderedTilingOn_image_of_strictMono {h k : ℕ} {H : SimpleGraph (Fin h)}
    {s s' : Fin k → ℕ} (emb : Fin (∑ i, s' i) → Fin (∑ i, s i)) (hmono : StrictMono emb)
    (hpart : ∀ u, intervalPart s (emb u) = intervalPart s' u)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s')) :
    H.HasPerfectOrderedTilingOn (orderedCompleteMultipartite s) (Finset.univ.image emb) := by
  rcases hasPerfectOrderedTilingOn_iff.mp (hasPerfectOrderedTiling_iff.mp htil) with ⟨ℳ, hℳ, hℳu⟩
  rw [isOrderedTiling_iff] at hℳ
  refine hasPerfectOrderedTilingOn_iff.mpr ⟨ℳ.image (Finset.image emb),
    isOrderedTiling_iff.mpr ⟨fun A hA B hB hne ↦ ?_, fun A hA ↦ ?_⟩, ?_⟩
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩; rcases mem_image.mp hB with ⟨T, hT, rfl⟩
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    rcases mem_image.mp hw₁ with ⟨a, ha, rfl⟩; rcases mem_image.mp hw₂ with ⟨b, hb, hEq⟩
    exact Finset.disjoint_left.mp (hℳ.1 hS hT fun hST ↦ hne (by subst hST; rfl))
      ha (hmono.injective hEq ▸ hb)
  · rcases mem_image.mp hA with ⟨S, hS, rfl⟩
    rcases spansOrderedCopy_iff.mp (hℳ.2 S hS) with ⟨f, hf⟩
    refine spansOrderedCopy_iff.mpr ⟨OrderedCopy.ofStrictMono (emb ∘ f) (hmono.comp f.strictMono)
      fun {u v} hadj ↦ ?_, ?_⟩
    · simp only [orderedCompleteMultipartite_adj, Function.comp_apply, hpart]
      exact (orderedCompleteMultipartite_adj s').mp (f.map_adj hadj)
    · ext w; simp only [Set.mem_range, Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨fun ⟨u, hu⟩ ↦ ⟨f u, Finset.mem_coe.mp (hf ▸ Set.mem_range_self u), hu⟩,
        fun ⟨x, hx, hxw⟩ ↦ let ⟨u, hu⟩ := hf.symm ▸ Finset.mem_coe.mpr hx
          ⟨u, by simpa [hu] using hxw⟩⟩
  · ext w; simp only [mem_biUnion, mem_image, id_eq, mem_univ, true_and]
    refine ⟨fun ⟨_, ⟨S, _, rfl⟩, hw⟩ ↦ let ⟨u, _, hu⟩ := mem_image.mp hw; ⟨u, hu⟩,
      fun ⟨u, hu⟩ ↦ ?_⟩
    rcases mem_biUnion.mp (hℳu.symm ▸ mem_univ u) with ⟨S, hS, huS⟩
    exact ⟨S.image emb, ⟨S, hS, rfl⟩, mem_image.mpr ⟨u, huS, hu⟩⟩

private lemma strictMono_block_offset {k : ℕ} (s s' off : Fin k → ℕ)
    (hbound : ∀ i a, a < s' i → off i + a < s i) :
    StrictMono (fun u : Fin (∑ i, s' i) ↦
      let p := (intervalSigmaEquiv s').symm u
      intervalSigmaEquiv s ⟨p.1, ⟨off p.1 + p.2.1, hbound p.1 p.2.1 p.2.isLt⟩⟩) := by
  intro u v huv
  have hpu := (intervalPart_eq_iff s' u (intervalPart s' u)).mp rfl
  have hpv := (intervalPart_eq_iff s' v (intervalPart s' v)).mp rfl
  rcases eq_or_lt_of_le (monotone_intervalPart s' huv.le) with hpart | hpart
  · rw [Fin.lt_def]; simp only [intervalSigmaEquiv_apply_val, intervalSigmaEquiv_symm_fst]
    have hu' : (u : ℕ) < (v : ℕ) := huv
    change intervalPrefixSum s (intervalPart s' u) +
        (off (intervalPart s' u) + (u.1 - intervalPrefixSum s' (intervalPart s' u))) <
      intervalPrefixSum s (intervalPart s' v) +
        (off (intervalPart s' v) + (v.1 - intervalPrefixSum s' (intervalPart s' v)))
    rw [hpart] at hpu ⊢; omega
  · exact lt_of_mem_intervalBlock s hpart
      ((mem_intervalBlock s _ _).mpr (intervalPart_intervalSigmaEquiv s _))
      ((mem_intervalBlock s _ _).mpr (intervalPart_intervalSigmaEquiv s _))

private lemma hasPerfectOrderedTiling_multipartite_add {h k : ℕ} {H : SimpleGraph (Fin h)}
    {s₁ s₂ : Fin k → ℕ}
    (h₁ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₁))
    (h₂ : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s₂)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ s₁ i + s₂ i)) := by
  set s : Fin k → ℕ := fun i ↦ s₁ i + s₂ i
  let emb₁ : Fin (∑ i, s₁ i) → Fin (∑ i, s i) := fun u ↦
    let p := (intervalSigmaEquiv s₁).symm u
    intervalSigmaEquiv s ⟨p.1, ⟨p.2.1, lt_of_lt_of_le p.2.isLt (Nat.le_add_right _ _)⟩⟩
  let emb₂ : Fin (∑ i, s₂ i) → Fin (∑ i, s i) := fun u ↦
    let p := (intervalSigmaEquiv s₂).symm u
    intervalSigmaEquiv s ⟨p.1, ⟨s₁ p.1 + p.2.1, Nat.add_lt_add_left p.2.isLt _⟩⟩
  have hemb₁_mono : StrictMono emb₁ := by
    simpa only [emb₁, zero_add] using
      strictMono_block_offset s s₁ (fun _ ↦ 0) (fun i a ha ↦ by simp [s]; omega)
  have hemb₂_mono : StrictMono emb₂ :=
    strictMono_block_offset s s₂ s₁ (fun i a ha ↦ Nat.add_lt_add_left ha _)
  have hdisj : Disjoint (Finset.univ.image emb₁) (Finset.univ.image emb₂) := by
    rw [Finset.disjoint_left]; intro w hw₁ hw₂
    rcases mem_image.mp hw₁ with ⟨u, -, rfl⟩; rcases mem_image.mp hw₂ with ⟨v, -, hEq⟩
    have hfst : intervalPart s₂ v = intervalPart s₁ u :=
      congrArg Sigma.fst ((intervalSigmaEquiv s).injective hEq)
    have hval := congrArg Fin.val hEq
    simp only [emb₁, emb₂, intervalSigmaEquiv_apply_val, intervalSigmaEquiv_symm_fst, hfst] at hval
    have hpu := (intervalPart_eq_iff s₁ u (intervalPart s₁ u)).mp rfl
    change intervalPrefixSum s (intervalPart s₁ u) +
        (s₁ (intervalPart s₁ u) + (v.1 - intervalPrefixSum s₂ (intervalPart s₂ v))) =
      intervalPrefixSum s (intervalPart s₁ u) + (u.1 - intervalPrefixSum s₁ (intervalPart s₁ u))
      at hval
    omega
  have hunion : Finset.univ.image emb₁ ∪ Finset.univ.image emb₂ = Finset.univ := by
    ext w; simp only [mem_union, mem_univ, iff_true, mem_image, true_and]
    set p := (intervalSigmaEquiv s).symm w
    by_cases hlt : p.2.1 < s₁ p.1
    · left; refine ⟨intervalSigmaEquiv s₁ ⟨p.1, ⟨p.2.1, hlt⟩⟩, ?_⟩
      dsimp only [emb₁]; rw [Equiv.symm_apply_apply]
      exact (intervalSigmaEquiv s).apply_symm_apply w
    · right
      have hsub : p.2.1 - s₁ p.1 < s₂ p.1 := by have hp := p.2.isLt; dsimp only [s] at hp; omega
      refine ⟨intervalSigmaEquiv s₂ ⟨p.1, ⟨p.2.1 - s₁ p.1, hsub⟩⟩, ?_⟩
      dsimp only [emb₂]; rw [Equiv.symm_apply_apply]
      rw [show (⟨p.1, ⟨s₁ p.1 + (p.2.1 - s₁ p.1), Nat.add_lt_add_left hsub _⟩⟩ :
          Σ i, Fin (s i)) = p from
        Sigma.ext rfl (heq_of_eq (Fin.ext (Nat.add_sub_of_le (not_lt.mp hlt))))]
      exact (intervalSigmaEquiv s).apply_symm_apply w
  rw [hasPerfectOrderedTiling_iff, ← hunion]
  exact (hasPerfectOrderedTilingOn_image_of_strictMono emb₁ hemb₁_mono
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₁).union
    (hasPerfectOrderedTilingOn_image_of_strictMono emb₂ hemb₂_mono
      (fun _ ↦ intervalPart_intervalSigmaEquiv s _) h₂) hdisj

private lemma hasPerfectOrderedTiling_multipartite_mul {h k : ℕ} {H : SimpleGraph (Fin h)}
    {s : Fin k → ℕ} (m : ℕ)
    (htil : H.HasPerfectOrderedTiling (orderedCompleteMultipartite s)) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ m * s i)) := by
  induction m with
  | zero => exact hasPerfectOrderedTiling_multipartite_zero H (fun _ ↦ zero_mul _)
  | succ m ih =>
    exact hasPerfectOrderedTiling_multipartite_congr (fun i ↦ by ring)
      (hasPerfectOrderedTiling_multipartite_add ih htil)

private lemma hasPerfectOrderedTiling_multipartite_sum {h k : ℕ} {ι : Type*}
    {H : SimpleGraph (Fin h)} (I : Finset ι) (f : ι → Fin k → ℕ)
    (hf : ∀ a ∈ I, H.HasPerfectOrderedTiling (orderedCompleteMultipartite (f a))) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (fun i ↦ ∑ a ∈ I, f a i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact hasPerfectOrderedTiling_multipartite_zero H (fun _ ↦ Finset.sum_empty)
  | @insert a t ha ih =>
    exact hasPerfectOrderedTiling_multipartite_congr (fun i ↦ (Finset.sum_insert ha).symm)
      (hasPerfectOrderedTiling_multipartite_add (hf a (mem_insert_self a t))
        (ih fun b hb ↦ hf b (mem_insert_of_mem hb)))

private lemma hasPerfectOrderedTiling_multipartite_of_isIntervalColoring {h r : ℕ}
    {H : SimpleGraph (Fin h)} {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c) :
    H.HasPerfectOrderedTiling
      (orderedCompleteMultipartite (fun i : Fin r ↦ #(Finset.univ.filter fun u : Fin h ↦ c u = i)))
    := by
  obtain ⟨f, hsurj⟩ := exists_surjective_orderedCopy_orderedCompleteMultipartite hc (fun _ ↦ rfl)
  exact hasPerfectOrderedTiling_iff.mpr <| HasPerfectOrderedTilingOn.of_spansOrderedCopy
    (spansOrderedCopy_iff.mpr ⟨f, by rw [Set.range_eq_univ.mpr hsurj, Finset.coe_univ]⟩)

private lemma sum_card_fiber_fin {h r : ℕ} (c : Fin h → Fin r) :
    ∑ k : Fin r, #(Finset.univ.filter fun u : Fin h ↦ c u = k) = h := by
  calc ∑ k : Fin r, #(Finset.univ.filter fun u : Fin h ↦ c u = k)
      = #(Finset.univ : Finset (Fin h)) :=
        (Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)).symm
    _ = h := by simp

private lemma card_filter_eq_erase_add {h r : ℕ} (f : Fin h → Fin r) (x₀ : Fin h) (k : Fin r) :
    #(Finset.univ.filter fun u : Fin h ↦ f u = k) =
      #((Finset.univ.erase x₀).filter fun u : Fin h ↦ f u = k) +
        if f x₀ = k then 1 else 0 := by
  conv_lhs => rw [← Finset.insert_erase (Finset.mem_univ x₀), Finset.filter_insert]
  split_ifs
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

private def pairFlexSizes {h r : ℕ} (cL cR : Fin (r - 1) → Fin h → Fin r) (k : Fin r) : ℕ :=
  r * h * ∑ i : Fin (r - 1),
    (#(Finset.univ.filter fun u : Fin h ↦ cL i u = k) +
     #(Finset.univ.filter fun u : Fin h ↦ cR i u = k))

private lemma sum_pairFlexSizes {h r : ℕ} (cL cR : Fin (r - 1) → Fin h → Fin r) :
    ∑ k : Fin r, pairFlexSizes cL cR k = 2 * r * (r - 1) * h ^ 2 := by
  simp only [pairFlexSizes, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ i : Fin (r - 1),
      (∑ k : Fin r, (#(Finset.univ.filter fun u : Fin h ↦ cL i u = k) +
        #(Finset.univ.filter fun u : Fin h ↦ cR i u = k))) = 2 * h := fun i ↦ by
    rw [Finset.sum_add_distrib, sum_card_fiber_fin (cL i), sum_card_fiber_fin (cR i)]; ring
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma le_pairFlexSizes {h r : ℕ} (hr : 2 ≤ r)
    {cL cR : Fin (r - 1) → Fin h → Fin r} {x : Fin (r - 1) → Fin h}
    (hxL : ∀ i, cL i (x i) = ⟨i.1, by omega⟩)
    (hxR : ∀ i, cR i (x i) = ⟨i.1 + 1, by omega⟩) (k : Fin r) :
    r * h ≤ pairFlexSizes cL cR k := by
  have hk_lt := k.isLt
  have hsum_pos : 1 ≤ ∑ i : Fin (r - 1),
      (#(Finset.univ.filter fun u : Fin h ↦ cL i u = k) +
       #(Finset.univ.filter fun u : Fin h ↦ cR i u = k)) := by
    by_cases hk0 : k.1 = 0
    · let i₀ : Fin (r - 1) := ⟨0, by omega⟩
      have h1 : 1 ≤ #(Finset.univ.filter fun u : Fin h ↦ cL i₀ u = k) :=
        Finset.card_pos.mpr ⟨x i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hxL i₀).trans (Fin.ext hk0.symm)⟩⟩
      exact le_trans (by omega) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
    · let i₀ : Fin (r - 1) := ⟨k.1 - 1, by omega⟩
      have h1 : 1 ≤ #(Finset.univ.filter fun u : Fin h ↦ cR i₀ u = k) :=
        Finset.card_pos.mpr ⟨x i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hxR i₀).trans (Fin.ext (by dsimp [i₀]; omega))⟩⟩
      exact le_trans (by omega) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
  rw [pairFlexSizes]; simpa only [mul_one] using Nat.mul_le_mul_left (r * h) hsum_pos

private lemma hasPerfectOrderedTiling_pairFlexSizes_signed {h r : ℕ} {H : SimpleGraph (Fin h)}
    {cL cR : Fin (r - 1) → Fin h → Fin r} {x : Fin (r - 1) → Fin h}
    (hcL : ∀ i, H.IsMonotoneIntervalColoring (cL i))
    (hcR : ∀ i, H.IsMonotoneIntervalColoring (cR i))
    (hoff : ∀ i u, u ≠ x i → cL i u = cR i u)
    (hxL : ∀ i, cL i (x i) = ⟨i.1, by omega⟩) (hxR : ∀ i, cR i (x i) = ⟨i.1 + 1, by omega⟩)
    {s : Fin r → ℤ} (hsum : ∑ k : Fin r, s k = 0) (habs : ∀ k : Fin r, |s k| ≤ (h : ℤ)) :
    ∃ G_sizes : Fin r → ℕ,
      (∀ k : Fin r, (G_sizes k : ℤ) = (pairFlexSizes cL cR k : ℤ) + s k) ∧
      H.HasPerfectOrderedTiling (orderedCompleteMultipartite G_sizes) := by
  let ℓ : Fin (r - 1) → Fin r → ℕ := fun i k ↦ #(Finset.univ.filter fun u ↦ cL i u = k)
  let ρ : Fin (r - 1) → Fin r → ℕ := fun i k ↦ #(Finset.univ.filter fun u ↦ cR i u = k)
  let t : Fin (r - 1) → ℤ := fun i ↦ ∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ m.1 ≤ i.1), s m
  have ht_abs : ∀ i : Fin (r - 1), |t i| ≤ (r * h : ℤ) := fun i ↦ by
    calc |t i|
        ≤ ∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ m.1 ≤ i.1), |s m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin r, |s m| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ ↦ abs_nonneg _)
      _ ≤ ∑ _m : Fin r, (h : ℤ) := Finset.sum_le_sum fun m _ ↦ habs m
      _ = (r * h : ℤ) := by simp
  let a : Fin (r - 1) → ℕ := fun i ↦ ((r * h : ℤ) + t i).toNat
  let b : Fin (r - 1) → ℕ := fun i ↦ ((r * h : ℤ) - t i).toNat
  have ha_cast : ∀ i, (a i : ℤ) = (r * h : ℤ) + t i :=
    fun i ↦ Int.toNat_of_nonneg (by linarith [(abs_le.mp (ht_abs i)).1])
  have hb_cast : ∀ i, (b i : ℤ) = (r * h : ℤ) - t i :=
    fun i ↦ Int.toNat_of_nonneg (by linarith [(abs_le.mp (ht_abs i)).2])
  let G_sizes : Fin r → ℕ := fun k ↦ ∑ i : Fin (r - 1), (a i * ℓ i k + b i * ρ i k)
  refine ⟨G_sizes, fun k ↦ ?_, hasPerfectOrderedTiling_multipartite_sum Finset.univ
    (fun i k ↦ a i * ℓ i k + b i * ρ i k) fun i _ ↦ hasPerfectOrderedTiling_multipartite_add
      (hasPerfectOrderedTiling_multipartite_mul (a i)
        (hasPerfectOrderedTiling_multipartite_of_isIntervalColoring (hcL i)))
      (hasPerfectOrderedTiling_multipartite_mul (b i)
        (hasPerfectOrderedTiling_multipartite_of_isIntervalColoring (hcR i)))⟩
  have hdiff : ∀ i : Fin (r - 1),
      (ℓ i k : ℤ) - (ρ i k : ℤ) =
        (if k.1 = i.1 then (1 : ℤ) else 0) - (if k.1 = i.1 + 1 then (1 : ℤ) else 0) := fun i ↦ by
    have herase : (Finset.univ.erase (x i)).filter (fun u ↦ cL i u = k) =
        (Finset.univ.erase (x i)).filter (fun u ↦ cR i u = k) :=
      Finset.filter_congr fun u hu ↦ by rw [hoff i u (Finset.mem_erase.mp hu).1]
    have hcond₁ : (cL i (x i) = k) ↔ k.1 = i.1 := by rw [hxL i, Fin.ext_iff, eq_comm]
    have hcond₂ : (cR i (x i) = k) ↔ k.1 = i.1 + 1 := by rw [hxR i, Fin.ext_iff, eq_comm]
    dsimp only [ℓ, ρ]
    rw [card_filter_eq_erase_add (cL i) (x i) k, card_filter_eq_erase_add (cR i) (x i) k, herase]
    simp only [hcond₁, hcond₂]; push_cast; ring
  have hterm : ∀ i : Fin (r - 1),
      ((a i * ℓ i k + b i * ρ i k : ℕ) : ℤ) =
        (r * h : ℤ) * ((ℓ i k + ρ i k : ℕ) : ℤ) +
          ((if k.1 = i.1 then t i else 0) - (if k.1 = i.1 + 1 then t i else 0)) := fun i ↦ by
    push_cast; rw [ha_cast i, hb_cast i]
    have hlin : ((r : ℤ) * (h : ℤ) + t i) * (ℓ i k : ℤ) +
        ((r : ℤ) * (h : ℤ) - t i) * (ρ i k : ℤ) =
        (r : ℤ) * (h : ℤ) * ((ℓ i k : ℤ) + (ρ i k : ℤ)) +
          t i * ((ℓ i k : ℤ) - (ρ i k : ℤ)) := by ring
    rw [hlin, hdiff i]; split_ifs <;> ring
  calc (G_sizes k : ℤ)
      = ∑ i : Fin (r - 1), ((a i * ℓ i k + b i * ρ i k : ℕ) : ℤ) := by simp [G_sizes]
    _ = ∑ i : Fin (r - 1), ((r * h : ℤ) * ((ℓ i k + ρ i k : ℕ) : ℤ) +
          ((if k.1 = i.1 then t i else 0) - (if k.1 = i.1 + 1 then t i else 0))) :=
        Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (pairFlexSizes cL cR k : ℤ) +
          ((∑ i : Fin (r - 1), if k.1 = i.1 then t i else 0) -
           (∑ i : Fin (r - 1), if k.1 = i.1 + 1 then t i else 0)) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp [pairFlexSizes, ℓ, ρ, mul_assoc]
    _ = (pairFlexSizes cL cR k : ℤ) + s k := by
        congr 1
        have hS₁ : (∑ i : Fin (r - 1), if k.1 = i.1 then t i else 0) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ m.1 ≤ k.1), s m := by
          by_cases hk : k.1 < r - 1
          · rw [show (fun i : Fin (r - 1) ↦ if k.1 = i.1 then t i else 0) =
                fun i ↦ if i = ⟨k.1, hk⟩ then t i else 0 from
                funext fun i ↦ by simp [Fin.ext_iff, eq_comm],
              Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
          · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by have := i.isLt; omega),
              show Finset.univ.filter (fun m : Fin r ↦ m.1 ≤ k.1) = Finset.univ by
                ext m; simp only [mem_filter, mem_univ, true_and, iff_true]
                have := m.isLt; have := k.isLt; omega, hsum]
        have hS₂ : (∑ i : Fin (r - 1), if k.1 = i.1 + 1 then t i else 0) =
            ∑ m ∈ Finset.univ.filter (fun m : Fin r ↦ m.1 < k.1), s m := by
          by_cases hk : 0 < k.1
          · have hk' : k.1 - 1 < r - 1 := by have := k.isLt; omega
            rw [show (fun i : Fin (r - 1) ↦ if k.1 = i.1 + 1 then t i else 0) =
                fun i ↦ if i = ⟨k.1 - 1, hk'⟩ then t i else 0 from
                funext fun i ↦ by by_cases hi : i.1 = k.1 - 1 <;> simp [Fin.ext_iff, hi] <;> omega,
              Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
            exact congrArg (fun S ↦ ∑ m ∈ S, s m)
              (by ext m; simp only [mem_filter, mem_univ, true_and]; omega)
          · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right (by omega),
              show Finset.univ.filter (fun m : Fin r ↦ m.1 < k.1) = ∅ by
                ext m; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega,
              Finset.sum_empty]
        have hins : Finset.univ.filter (fun m : Fin r ↦ m.1 ≤ k.1) =
            insert k (Finset.univ.filter (fun m : Fin r ↦ m.1 < k.1)) := by
          ext m; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
        rw [hS₁, hS₂, hins, Finset.sum_insert (by simp), add_sub_cancel_right]

/-- Canonical flexible base part sizes `F_k` of an ordered graph `H` on `Fin h` (`0` when
`¬ IsFlexible H`), used to absorb balanced zero-sum part-size perturbations. -/
noncomputable def flexibleBaseSizes {h : ℕ} (H : SimpleGraph (Fin h))
    (k : Fin H.intervalChromaticNumber) : ℕ :=
  @dite _ (IsFlexible H) (Classical.propDecidable _)
    (fun hflex ↦
      H.intervalChromaticNumber * h * ∑ i : Fin (H.intervalChromaticNumber - 1),
        (#(Finset.univ.filter fun u : Fin h ↦ (isFlexible_iff.mp hflex i).choose u = k) +
         #(Finset.univ.filter fun u : Fin h ↦
            (isFlexible_iff.mp hflex i).choose_spec.choose u = k)))
    (fun _ ↦ 0)

/-- Definitional expansion of `flexibleBaseSizes`. -/
theorem flexibleBaseSizes_def {h : ℕ} (H : SimpleGraph (Fin h))
    (k : Fin H.intervalChromaticNumber) :
    flexibleBaseSizes H k =
      @dite _ (IsFlexible H) (Classical.propDecidable _)
        (fun hflex ↦
          H.intervalChromaticNumber * h * ∑ i : Fin (H.intervalChromaticNumber - 1),
            (#(Finset.univ.filter fun u : Fin h ↦ (isFlexible_iff.mp hflex i).choose u = k) +
             #(Finset.univ.filter fun u : Fin h ↦
                (isFlexible_iff.mp hflex i).choose_spec.choose u = k)))
        (fun _ ↦ 0) := by rfl

private lemma flexibleBaseSizes_eq_pairFlexSizes {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) :
    flexibleBaseSizes H =
      pairFlexSizes (fun i ↦ (isFlexible_iff.mp hflex i).choose)
        (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose) := by
  ext k; rw [flexibleBaseSizes_def, dite_eq_left hflex]; rfl

/-- Lower bound `H.intervalChromaticNumber * h ≤ flexibleBaseSizes H k` when
`2 ≤ H.intervalChromaticNumber` and `IsFlexible H`. -/
theorem le_flexibleBaseSizes {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hflex : IsFlexible H)
    (k : Fin H.intervalChromaticNumber) :
    H.intervalChromaticNumber * h ≤ flexibleBaseSizes H k := by
  rw [flexibleBaseSizes_eq_pairFlexSizes hflex]
  exact le_pairFlexSizes hχ
    (x := fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose)
    (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose_spec.2.2.2.1)
    (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose_spec.2.2.2.2) k

/-- Every part of `flexibleBaseSizes H` is positive when `1 ≤ h`,
`2 ≤ H.intervalChromaticNumber`, and `IsFlexible H`. -/
theorem flexibleBaseSizes_pos {h : ℕ} (hh : 1 ≤ h) {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hflex : IsFlexible H)
    (k : Fin H.intervalChromaticNumber) :
    1 ≤ flexibleBaseSizes H k :=
  le_trans (show 1 ≤ H.intervalChromaticNumber * h from Nat.mul_pos (by omega) hh)
    (le_flexibleBaseSizes hχ hflex k)

/-- The total number of vertices across all parts of `flexibleBaseSizes H` is
`2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2`. -/
theorem sum_flexibleBaseSizes {h : ℕ} {H : SimpleGraph (Fin h)} (hflex : IsFlexible H) :
    ∑ k : Fin H.intervalChromaticNumber, flexibleBaseSizes H k =
      2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2 := by
  rw [flexibleBaseSizes_eq_pairFlexSizes hflex]; exact sum_pairFlexSizes _ _

private lemma exists_flexibleBaseSizes_signed {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) {s : Fin H.intervalChromaticNumber → ℤ}
    (hsum : ∑ k : Fin H.intervalChromaticNumber, s k = 0)
    (habs : ∀ k : Fin H.intervalChromaticNumber, |s k| ≤ (h : ℤ)) :
    ∃ G_sizes : Fin H.intervalChromaticNumber → ℕ,
      (∀ k, (G_sizes k : ℤ) = (flexibleBaseSizes H k : ℤ) + s k) ∧
      H.HasPerfectOrderedTiling (orderedCompleteMultipartite G_sizes) := by
  rw [flexibleBaseSizes_eq_pairFlexSizes hflex]
  exact hasPerfectOrderedTiling_pairFlexSizes_signed
    (cL := fun i ↦ (isFlexible_iff.mp hflex i).choose)
    (cR := fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose)
    (x := fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose)
    (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose_spec.1)
    (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose_spec.2.1)
    (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose_spec.2.2.1)
    (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose_spec.2.2.2.1)
    (fun i ↦ (isFlexible_iff.mp hflex i).choose_spec.choose_spec.choose_spec.2.2.2.2) hsum habs

/-- Any zero-sum integer perturbation of `flexibleBaseSizes H` bounded by `h` in each part
admits a perfect ordered `H`-tiling. -/
theorem hasPerfectOrderedTiling_flexibleBaseSizes_add_int {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) {s : Fin H.intervalChromaticNumber → ℤ}
    (hsum : ∑ k : Fin H.intervalChromaticNumber, s k = 0)
    (habs : ∀ k : Fin H.intervalChromaticNumber, |s k| ≤ (h : ℤ))
    {Fsizes' : Fin H.intervalChromaticNumber → ℕ}
    (hEq : ∀ k, (Fsizes' k : ℤ) = (flexibleBaseSizes H k : ℤ) + s k) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite Fsizes') := by
  obtain ⟨G_sizes, hG_eq, hG_til⟩ := exists_flexibleBaseSizes_signed hflex hsum habs
  exact hasPerfectOrderedTiling_multipartite_congr
    (fun k ↦ by exact_mod_cast (hG_eq k).trans (hEq k).symm) hG_til

/-- `Int.toNat` form of `hasPerfectOrderedTiling_flexibleBaseSizes_add_int`. -/
theorem hasPerfectOrderedTiling_flexibleBaseSizes_toNat {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) {s : Fin H.intervalChromaticNumber → ℤ}
    (hsum : ∑ k : Fin H.intervalChromaticNumber, s k = 0)
    (habs : ∀ k : Fin H.intervalChromaticNumber, |s k| ≤ (h : ℤ)) :
    (∀ k, 0 ≤ (flexibleBaseSizes H k : ℤ) + s k) ∧
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite
      (fun k ↦ ((flexibleBaseSizes H k : ℤ) + s k).toNat)) := by
  obtain ⟨G_sizes, hG_eq, hG_til⟩ := exists_flexibleBaseSizes_signed hflex hsum habs
  exact ⟨fun k ↦ hG_eq k ▸ Nat.cast_nonneg _, hasPerfectOrderedTiling_multipartite_congr
    (fun k ↦ by rw [← hG_eq k, Int.toNat_natCast]) hG_til⟩

/-- `orderedCompleteMultipartite (flexibleBaseSizes H)` admits a perfect ordered `H`-tiling. -/
theorem hasPerfectOrderedTiling_flexibleBaseSizes {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) :
    H.HasPerfectOrderedTiling (orderedCompleteMultipartite (flexibleBaseSizes H)) :=
  hasPerfectOrderedTiling_flexibleBaseSizes_add_int hflex (s := fun _ ↦ 0) (by simp)
    (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Every uniform `t`-blow-up `fun k ↦ t * flexibleBaseSizes H k` admits a perfect ordered
`H`-tiling whenever `IsFlexible H`. -/
theorem hasPerfectOrderedTiling_flexibleBaseSizes_mul {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) (t : ℕ) :
    H.HasPerfectOrderedTiling
      (orderedCompleteMultipartite (fun k ↦ t * flexibleBaseSizes H k)) :=
  hasPerfectOrderedTiling_multipartite_mul t (hasPerfectOrderedTiling_flexibleBaseSizes hflex)

private lemma exists_le_sum_eq {r : ℕ} {s : Fin r → ℕ} {a : ℕ} (ha : a ≤ ∑ k : Fin r, s k) :
    ∃ s' : Fin r → ℕ, (∀ k : Fin r, s' k ≤ s k) ∧ ∑ k : Fin r, s' k = a := by
  induction a with
  | zero => exact ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_le _, by simp⟩
  | succ a ih =>
    obtain ⟨s', hs'_le, hs'_sum⟩ := ih (Nat.le_of_succ_le ha)
    have hex : ∃ k₀ : Fin r, s' k₀ < s k₀ := by
      by_contra hno; push Not at hno
      have := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hno k; omega
    obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨fun k ↦ if k = k₀ then s' k + 1 else s' k, fun k ↦ ?_, ?_⟩
    · dsimp only; split_ifs with h <;> [exact h ▸ hk₀; exact hs'_le k]
    · have hEq : ∀ k : Fin r, (if k = k₀ then s' k + 1 else s' k) =
          s' k + (if k = k₀ then 1 else 0) := fun k ↦ by split_ifs <;> omega
      simp_rw [hEq]
      rw [Finset.sum_add_distrib, hs'_sum, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]

/-- Any `t`-blowup of `flexibleBaseSizes H` plus nonnegative part additions summing to `ℓ * h`
(`ℓ ≤ t`) admits a perfect ordered `H`-tiling. -/
theorem hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat {h : ℕ} {H : SimpleGraph (Fin h)}
    (hflex : IsFlexible H) {t ℓ : ℕ} {s : Fin H.intervalChromaticNumber → ℕ}
    (hℓ : ℓ ≤ t) (hs : ∑ k : Fin H.intervalChromaticNumber, s k = ℓ * h) :
    H.HasPerfectOrderedTiling
      (orderedCompleteMultipartite (fun k ↦ t * flexibleBaseSizes H k + s k)) := by
  have hone : ∀ s' : Fin H.intervalChromaticNumber → ℕ, ∑ k, s' k = h →
      H.HasPerfectOrderedTiling
        (orderedCompleteMultipartite (fun k ↦ flexibleBaseSizes H k + s' k)) := fun s' hs' ↦ by
    obtain ⟨c₀, hc₀⟩ := exists_isMonotoneIntervalColoring_intervalChromaticNumber H
    let q : Fin H.intervalChromaticNumber → ℕ :=
      fun k ↦ #(Finset.univ.filter fun u : Fin h ↦ c₀ u = k)
    have hq_sum : ∑ k, q k = h := sum_card_fiber_fin c₀
    let d : Fin H.intervalChromaticNumber → ℤ := fun k ↦ (s' k : ℤ) - (q k : ℤ)
    have hd_sum : ∑ k, d k = 0 := by
      simp only [d, Finset.sum_sub_distrib, ← Nat.cast_sum, hs', hq_sum, sub_self]
    have hd_abs : ∀ k, |d k| ≤ (h : ℤ) := fun k ↦ by
      rw [abs_le]
      have h1 : (q k : ℤ) ≤ (h : ℤ) := by
        exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)).trans_eq hq_sum
      have h2 : (s' k : ℤ) ≤ (h : ℤ) := by
        exact_mod_cast (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)).trans_eq hs'
      have h3 : (0 : ℤ) ≤ (s' k : ℤ) := Nat.cast_nonneg _
      have h4 : (0 : ℤ) ≤ (q k : ℤ) := Nat.cast_nonneg _
      dsimp only [d]; constructor <;> linarith
    obtain ⟨G_sizes, hG_eq, hG_til⟩ := exists_flexibleBaseSizes_signed hflex hd_sum hd_abs
    refine hasPerfectOrderedTiling_multipartite_congr (fun k ↦ ?_)
      (hasPerfectOrderedTiling_multipartite_add hG_til
        (hasPerfectOrderedTiling_multipartite_of_isIntervalColoring hc₀))
    have hcast :
        ((G_sizes k : ℤ) + (q k : ℤ)) = ((flexibleBaseSizes H k : ℤ) + (s' k : ℤ)) := by
      rw [hG_eq k]; dsimp only [d]; ring
    exact_mod_cast hcast
  induction ℓ generalizing t s with
  | zero =>
    have hs0 : ∀ k, s k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff.mp (by simpa using hs)) k (Finset.mem_univ k)
    exact hasPerfectOrderedTiling_multipartite_congr (fun k ↦ by simp [hs0 k])
      (hasPerfectOrderedTiling_flexibleBaseSizes_mul hflex t)
  | succ ℓ ih =>
    obtain ⟨s', hs'_le, hs'_sum⟩ := exists_le_sum_eq (s := s) (a := h) (by rw [hs]; simp [add_mul])
    let sRem : Fin H.intervalChromaticNumber → ℕ := fun k ↦ s k - s' k
    have hsRem_sum : ∑ k, sRem k = ℓ * h := by
      have hsplit : ∑ k, (sRem k + s' k) = ∑ k, s k :=
        Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hs'_le k)
      rw [Finset.sum_add_distrib, hs'_sum, hs, Nat.add_mul, one_mul] at hsplit; omega
    exact hasPerfectOrderedTiling_multipartite_congr
      (s₁ := fun k ↦ ((t - 1) * flexibleBaseSizes H k + sRem k) + (flexibleBaseSizes H k + s' k))
      (fun k ↦ by
        have ht1 : (t - 1) * flexibleBaseSizes H k + flexibleBaseSizes H k =
            t * flexibleBaseSizes H k := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ t)]
        have hs1 : sRem k + s' k = s k := Nat.sub_add_cancel (hs'_le k)
        omega)
      (hasPerfectOrderedTiling_multipartite_add
        (ih (t := t - 1) (s := sRem) (by omega) hsRem_sum) (hone s' hs'_sum))

/-- For any flexible ordered graph `H` (`1 ≤ h`, `2 ≤ χ_<(H)`), there exist positive base part
sizes summing to `2 * r * (r - 1) * h^2` such that all zero-sum perturbations bounded by `h` admit a
perfect ordered `H`-tiling. -/
theorem exists_flexible_partition_tiling {h : ℕ} (hh : 1 ≤ h) {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hflex : IsFlexible H) :
    ∃ Fsizes : Fin H.intervalChromaticNumber → ℕ,
      (∀ k, 1 ≤ Fsizes k) ∧
      (∑ k, Fsizes k =
        2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2) ∧
      H.HasPerfectOrderedTiling (orderedCompleteMultipartite Fsizes) ∧
      ∀ (s : Fin H.intervalChromaticNumber → ℤ),
        (∑ k, s k = 0) → (∀ k, |s k| ≤ (h : ℤ)) →
        ∀ (Fsizes' : Fin H.intervalChromaticNumber → ℕ),
          (∀ k, (Fsizes' k : ℤ) = (Fsizes k : ℤ) + s k) →
          H.HasPerfectOrderedTiling (orderedCompleteMultipartite Fsizes') :=
  ⟨flexibleBaseSizes H, flexibleBaseSizes_pos hh hχ hflex, sum_flexibleBaseSizes hflex,
    hasPerfectOrderedTiling_flexibleBaseSizes hflex,
    fun _ hsum habs _ hEq ↦ hasPerfectOrderedTiling_flexibleBaseSizes_add_int hflex hsum habs hEq⟩

/-- For any flexible ordered graph `H` (`1 ≤ h`, `2 ≤ χ_<(H)`), there exist positive base part
sizes summing to `2 * r * (r - 1) * h^2` whose `t`-blowups plus `ℓ * h` extra vertices (`ℓ ≤ t`)
admit a perfect ordered `H`-tiling. -/
theorem exists_flexible_blowup_tiling {h : ℕ} (hh : 1 ≤ h) {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hflex : IsFlexible H) :
    ∃ Fsizes : Fin H.intervalChromaticNumber → ℕ,
      (∀ k, 1 ≤ Fsizes k) ∧
      (∑ k, Fsizes k =
        2 * H.intervalChromaticNumber * (H.intervalChromaticNumber - 1) * h ^ 2) ∧
      (∀ t : ℕ, H.HasPerfectOrderedTiling
        (orderedCompleteMultipartite (fun k ↦ t * Fsizes k))) ∧
      ∀ (t ℓ : ℕ) (s : Fin H.intervalChromaticNumber → ℕ),
        ℓ ≤ t → (∑ k, s k = ℓ * h) →
        H.HasPerfectOrderedTiling
          (orderedCompleteMultipartite (fun k ↦ t * Fsizes k + s k)) :=
  ⟨flexibleBaseSizes H, flexibleBaseSizes_pos hh hχ hflex, sum_flexibleBaseSizes hflex,
    hasPerfectOrderedTiling_flexibleBaseSizes_mul hflex,
    fun _ _ _ hℓ hs ↦ hasPerfectOrderedTiling_flexibleBaseSizes_mul_add_nat hflex hℓ hs⟩

end FlexibleTilings

/-! ### 3. Inflexible ordered graphs and ordered critical chromatic number -/

section InflexibleAndBottlegraph

private lemma nonempty_fiber_of_eq_intervalChromaticNumber {h r : ℕ} {H : SimpleGraph (Fin h)}
    (hr_eq : H.intervalChromaticNumber = r) {c : Fin h → Fin r}
    (hc : H.IsMonotoneIntervalColoring c) (k : Fin r) :
    (Finset.univ.filter fun u : Fin h ↦ c u = k).Nonempty := by
  subst hr_eq; exact nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hc k

private lemma min_succ_fiber_eq_max_add_one {h r : ℕ} {H : SimpleGraph (Fin h)}
    {c : Fin h → Fin r} (hc : H.IsMonotoneIntervalColoring c) (i : Fin (r - 1))
    (hL : (Finset.univ.filter fun u : Fin h ↦ c u = ⟨i.1, by omega⟩).Nonempty)
    (hR : (Finset.univ.filter fun u : Fin h ↦ c u = ⟨i.1 + 1, by omega⟩).Nonempty) :
    (((Finset.univ.filter fun u : Fin h ↦ c u = ⟨i.1 + 1, by omega⟩).min' hR) : ℕ) =
      (((Finset.univ.filter fun u : Fin h ↦ c u = ⟨i.1, by omega⟩).max' hL) : ℕ) + 1 := by
  let U_left := Finset.univ.filter fun u : Fin h ↦ c u = ⟨i.1, by omega⟩
  let U_right := Finset.univ.filter fun u : Fin h ↦ c u = ⟨i.1 + 1, by omega⟩
  let y : Fin h := U_left.max' hL
  let z : Fin h := U_right.min' hR
  change z.1 = y.1 + 1
  have hcy : c y = ⟨i.1, by omega⟩ := (Finset.mem_filter.mp (Finset.max'_mem U_left hL)).2
  have hcz : c z = ⟨i.1 + 1, by omega⟩ := (Finset.mem_filter.mp (Finset.min'_mem U_right hR)).2
  have hyz_lt : y < z :=
    hc.lt_of_lt_color (by rw [hcy, hcz]; exact Fin.lt_def.mpr (Nat.lt_succ_self i.1))
  by_contra hneq
  have hgt : y.1 + 1 < z.1 := by have : y.1 < z.1 := hyz_lt; omega
  let m : Fin h := ⟨y.1 + 1, lt_trans hgt z.isLt⟩
  have hym : y < m := Fin.lt_def.mpr (Nat.lt_succ_self _)
  have hmz : m < z := Fin.lt_def.mpr hgt
  rw [isMonotoneIntervalColoring_iff] at hc
  have hlo : i.1 ≤ (c m).1 := by simpa [hcy] using Fin.le_iff_val_le_val.mp (hc.1 hym.le)
  have hhi : (c m).1 ≤ i.1 + 1 := by simpa [hcz] using Fin.le_iff_val_le_val.mp (hc.1 hmz.le)
  rcases eq_or_lt_of_le hlo with hEq | hlt
  · exact not_lt_of_ge (Finset.le_max' U_left m
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, Fin.ext hEq.symm⟩)) hym
  · exact not_lt_of_ge (Finset.min'_le U_right m
      (Finset.mem_filter.mpr ⟨Finset.mem_univ m, Fin.ext (by dsimp only; omega)⟩)) hmz

private lemma isIntervalColoring_three_way_splice {h m : ℕ} {H : SimpleGraph (Fin h)}
    (cut₁ cut₂ : Fin h) {c₁ c₂ : Fin h → Fin m} (mid : Fin m)
    (hm₁ : ∀ a b, a ≤ b → b ≤ cut₁ → c₁ a ≤ c₁ b)
    (hp₁ : ∀ a b, a ≤ cut₁ → b ≤ cut₁ → H.Adj a b → c₁ a ≠ c₁ b)
    (hm₂ : ∀ a b, cut₂ < a → a ≤ b → c₂ a ≤ c₂ b)
    (hp₂ : ∀ a b, cut₂ < a → cut₂ < b → H.Adj a b → c₂ a ≠ c₂ b)
    (hhi₁ : ∀ u, u ≤ cut₁ → c₁ u ≤ mid)
    (hlo₂ : ∀ u, cut₂ < u → mid < c₂ u)
    (hmid : ∀ u v, cut₁ < u → u ≤ cut₂ → cut₁ < v → v ≤ cut₂ → ¬ H.Adj u v)
    (hleft_mid : ∀ a b, a ≤ cut₁ → cut₁ < b → b ≤ cut₂ → H.Adj a b → c₁ a ≠ mid) :
    H.IsMonotoneIntervalColoring
      (fun u ↦ if u ≤ cut₁ then c₁ u else if u ≤ cut₂ then mid else c₂ u) := by
  rw [isMonotoneIntervalColoring_iff]
  refine ⟨fun a b hab ↦ ?_, fun a b hadj hEq ↦ ?_⟩
  · dsimp only
    by_cases ha₁ : a ≤ cut₁
    · rw [ite_eq_left ha₁]
      by_cases hb₁ : b ≤ cut₁
      · rw [ite_eq_left hb₁]; exact hm₁ a b hab hb₁
      · rw [ite_eq_right hb₁]; split_ifs with hb₂
        · exact hhi₁ a ha₁
        · exact (hhi₁ a ha₁).trans (hlo₂ b (lt_of_not_ge hb₂)).le
    · rw [ite_eq_right ha₁, ite_eq_right (fun h ↦ ha₁ (hab.trans h))]
      by_cases ha₂ : a ≤ cut₂
      · rw [ite_eq_left ha₂]; split_ifs with hb₂ <;>
          [exact le_rfl; exact (hlo₂ b (lt_of_not_ge hb₂)).le]
      · rw [ite_eq_right ha₂, ite_eq_right (fun h ↦ ha₂ (hab.trans h))]
        exact hm₂ a b (lt_of_not_ge ha₂) hab
  · by_cases ha₁ : a ≤ cut₁ <;> by_cases hb₁ : b ≤ cut₁
    · rw [ite_eq_left ha₁, ite_eq_left hb₁] at hEq; exact hp₁ a b ha₁ hb₁ hadj hEq
    · rw [ite_eq_left ha₁, ite_eq_right hb₁] at hEq
      by_cases hb₂ : b ≤ cut₂ <;> [rw [ite_eq_left hb₂] at hEq; rw [ite_eq_right hb₂] at hEq]
      · exact hleft_mid a b ha₁ (lt_of_not_ge hb₁) hb₂ hadj hEq
      · exact ((hhi₁ a ha₁).trans_lt (hlo₂ b (lt_of_not_ge hb₂))).ne hEq
    · rw [ite_eq_right ha₁, ite_eq_left hb₁] at hEq
      by_cases ha₂ : a ≤ cut₂ <;> [rw [ite_eq_left ha₂] at hEq; rw [ite_eq_right ha₂] at hEq]
      · exact hleft_mid b a hb₁ (lt_of_not_ge ha₁) ha₂ hadj.symm hEq.symm
      · exact ((hhi₁ b hb₁).trans_lt (hlo₂ a (lt_of_not_ge ha₂))).ne hEq.symm
    · rw [ite_eq_right ha₁, ite_eq_right hb₁] at hEq
      by_cases ha₂ : a ≤ cut₂ <;> by_cases hb₂ : b ≤ cut₂
      · exact hmid a b (lt_of_not_ge ha₁) ha₂ (lt_of_not_ge hb₁) hb₂ hadj
      · rw [ite_eq_left ha₂, ite_eq_right hb₂] at hEq; exact (hlo₂ b (lt_of_not_ge hb₂)).ne hEq
      · rw [ite_eq_right ha₂, ite_eq_left hb₂] at hEq; exact (hlo₂ a (lt_of_not_ge ha₂)).ne hEq.symm
      · rw [ite_eq_right ha₂, ite_eq_right hb₂] at hEq
        exact hp₂ a b (lt_of_not_ge ha₂) (lt_of_not_ge hb₂) hadj hEq

private lemma cut_lower_bound_of_not_flexible_at {h r : ℕ} {H : SimpleGraph (Fin h)}
    (hr_eq : H.intervalChromaticNumber = r) (i : Fin (r - 1))
    (hno : ¬ ∃ (cL cR : Fin h → Fin r) (x : Fin h),
      H.IsMonotoneIntervalColoring cL ∧ H.IsMonotoneIntervalColoring cR ∧
      (∀ u : Fin h, u ≠ x → cL u = cR u) ∧
      cL x = ⟨i.1, by omega⟩ ∧ cR x = ⟨i.1 + 1, by omega⟩)
    {uCol qCol : Fin h → Fin r}
    (hu : H.IsMonotoneIntervalColoring uCol) (hq : H.IsMonotoneIntervalColoring qCol)
    (hR_ne : (Finset.univ.filter fun u : Fin h ↦ uCol u = ⟨i.1 + 1, by omega⟩).Nonempty) :
    i.1 + 1 ≤ (qCol ((Finset.univ.filter fun u : Fin h ↦
      uCol u = ⟨i.1 + 1, by omega⟩).min' hR_ne)).1 := by
  classical
  have hi := i.isLt
  let iL : Fin r := ⟨i.1, by omega⟩
  let iR : Fin r := ⟨i.1 + 1, by omega⟩
  let U_left := Finset.univ.filter (fun w : Fin h ↦ uCol w = iL)
  let U_right := Finset.univ.filter (fun w : Fin h ↦ uCol w = iR)
  have hL_ne : U_left.Nonempty := nonempty_fiber_of_eq_intervalChromaticNumber hr_eq hu iL
  let y : Fin h := U_left.max' hL_ne
  let z : Fin h := U_right.min' hR_ne
  change i.1 + 1 ≤ (qCol z).1
  have huy : uCol y = iL := (Finset.mem_filter.mp (Finset.max'_mem U_left hL_ne)).2
  have huz : uCol z = iR := (Finset.mem_filter.mp (Finset.min'_mem U_right hR_ne)).2
  have hz_eq_succ : z.1 = y.1 + 1 := min_succ_fiber_eq_max_add_one hu i hL_ne hR_ne
  have hyz_lt : y < z := Fin.lt_def.mpr (by omega)
  have hu_pair := isMonotoneIntervalColoring_iff.mp hu
  have hq_pair := isMonotoneIntervalColoring_iff.mp hq
  have hu_le_y : ∀ w : Fin h, w ≤ y → (uCol w).1 ≤ i.1 := fun w hw ↦ by
    simpa [huy, iL] using Fin.le_iff_val_le_val.mp (hu_pair.1 hw)
  have hu_ge_z : ∀ w : Fin h, z ≤ w → i.1 + 1 ≤ (uCol w).1 := fun w hw ↦ by
    simpa [huz, iR] using Fin.le_iff_val_le_val.mp (hu_pair.1 hw)
  have hz_adj_left : (U_left.filter (H.Adj z)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    let cL : Fin h → Fin r := fun w ↦ if w ≤ y then uCol w else if w ≤ z then iL else uCol w
    have hcL : H.IsMonotoneIntervalColoring cL :=
      isIntervalColoring_three_way_splice y z iL
        (fun _ _ hab _ ↦ hu_pair.1 hab) (fun _ _ _ _ hadj ↦ hu_pair.2 hadj)
        (fun _ _ _ hab ↦ hu_pair.1 hab) (fun _ _ _ _ hadj ↦ hu_pair.2 hadj)
        (fun u hu' ↦ Fin.le_iff_val_le_val.mpr (hu_le_y u hu'))
        (fun u hu' ↦ Fin.lt_def.mpr (by have := hu_ge_z u hu'.le; dsimp [iL]; omega))
        (fun u v hu₁ hu₂ hv₁ hv₂ hadj ↦ by
          have huz' : u = z :=
            Fin.ext (by have : y.1 < u.1 := hu₁; have : u.1 ≤ z.1 := hu₂; omega)
          have hvz' : v = z :=
            Fin.ext (by have : y.1 < v.1 := hv₁; have : v.1 ≤ z.1 := hv₂; omega)
          exact hadj.ne (huz'.trans hvz'.symm))
        (fun a b _ hb₁ hb₂ hadj ha_col ↦ by
          have hbz : b = z :=
            Fin.ext (by have : y.1 < b.1 := hb₁; have : b.1 ≤ z.1 := hb₂; omega)
          have ha_mem : a ∈ U_left.filter (H.Adj z) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ a, ha_col⟩, hbz ▸ hadj.symm⟩
          rw [hemp] at ha_mem; exact Finset.notMem_empty a ha_mem)
    have hoff : ∀ u : Fin h, u ≠ z → cL u = uCol u := fun u huz' ↦ by
      dsimp only [cL]
      by_cases huy' : u ≤ y
      · rw [ite_eq_left huy']
      · have hgt : ¬ u ≤ z := fun hle ↦ huz' (Fin.ext (by
          have : y.1 < u.1 := lt_of_not_ge huy'; have : u.1 ≤ z.1 := hle; omega))
        rw [ite_eq_right huy', ite_eq_right hgt]
    exact hno ⟨cL, uCol, z, hcL, hu, hoff,
      by simp [cL, ite_eq_right (not_le_of_gt hyz_lt)]; rfl, huz⟩
  let z' : Fin h := (U_left.filter (H.Adj z)).max' hz_adj_left
  have hz'_mem := Finset.mem_filter.mp (Finset.max'_mem _ hz_adj_left)
  have huz' : uCol z' = iL := (Finset.mem_filter.mp hz'_mem.1).2
  have hzz'_adj : H.Adj z z' := hz'_mem.2
  have hz'_le_y : z' ≤ y := Finset.le_max' U_left z' hz'_mem.1
  have hz'_max : ∀ w : Fin h, uCol w = iL → z' < w → ¬ H.Adj z w := fun w hw hlt hadj ↦
    not_lt_of_ge (Finset.le_max' _ w
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ w, hw⟩, hadj⟩)) hlt
  have hmid_uCol : ∀ w : Fin h, z' < w → w ≤ y → uCol w = iL := fun w h1 h2 ↦
    le_antisymm (by rw [← huy]; exact hu_pair.1 h2) (by rw [← huz']; exact hu_pair.1 h1.le)
  let k : Fin r := qCol z'
  have hk_ge : i.1 ≤ k.1 := by
    by_contra hk_lt
    have hi_pos : 1 ≤ i.1 := by omega
    by_cases hsmall : k.1 + 1 < i.1 ∨ z' = y
    · let qLow : Fin h → Fin (r - 1) := fun w ↦
        if hw : w ≤ z' then ⟨(qCol w).1, by have : (qCol w).1 ≤ k.1 := hq_pair.1 hw; omega⟩
        else ⟨0, by omega⟩
      let uHigh : Fin h → Fin (r - 1) := fun w ↦ ⟨(uCol w).1 - 1, by have := (uCol w).isLt; omega⟩
      let midSmall : Fin (r - 1) := ⟨i.1 - 1, by omega⟩
      have hcSmall : H.IsMonotoneIntervalColoring
          (fun w ↦ if w ≤ z' then qLow w else if w ≤ y then midSmall else uHigh w) :=
        isIntervalColoring_three_way_splice z' y midSmall
          (fun a b hab hb ↦ by
            dsimp only [qLow]; rw [dite_eq_left (hab.trans hb), dite_eq_left hb]
            exact Fin.le_iff_val_le_val.mpr (hq_pair.1 hab))
          (fun a b ha hb hadj hEq ↦ hq_pair.2 hadj <| Fin.ext <| by
            have hv := congrArg Fin.val hEq
            simpa only [qLow, dite_eq_left ha, dite_eq_left hb] using hv)
          (fun a b _ hab ↦ Fin.le_iff_val_le_val.mpr (by
            have : (uCol a).1 ≤ (uCol b).1 := hu_pair.1 hab; dsimp [uHigh]; omega))
          (fun a b ha hb hadj hEq ↦ hu_pair.2 hadj <| Fin.ext <| by
            have hza : z ≤ a := Fin.le_iff_val_le_val.mpr (by have : y.1 < a.1 := ha; omega)
            have hzb : z ≤ b := Fin.le_iff_val_le_val.mpr (by have : y.1 < b.1 := hb; omega)
            have := hu_ge_z a hza; have := hu_ge_z b hzb
            have hv := congrArg Fin.val hEq; dsimp [uHigh] at hv; omega)
          (fun u hu' ↦ Fin.le_iff_val_le_val.mpr (by
            have : (qCol u).1 ≤ k.1 := hq_pair.1 hu'
            simp only [qLow, dite_eq_left hu', midSmall]; omega))
          (fun u hu' ↦ Fin.lt_def.mpr (by
            have hzu : z ≤ u := Fin.le_iff_val_le_val.mpr (by have : y.1 < u.1 := hu'; omega)
            have := hu_ge_z u hzu; dsimp [midSmall, uHigh]; omega))
          (fun a b ha₁ ha₂ hb₁ hb₂ hadj ↦
            hu_pair.2 hadj ((hmid_uCol a ha₁ ha₂).trans (hmid_uCol b hb₁ hb₂).symm))
          (fun a b ha hb₁ hb₂ _ hEq ↦ by
            have hzy : z' ≠ y := (hb₁.trans_le hb₂).ne
            have hk_strict : k.1 + 1 < i.1 := hsmall.resolve_right hzy
            have ha_le : (qCol a).1 ≤ k.1 := hq_pair.1 ha
            have hv := congrArg Fin.val hEq
            simp only [qLow, dite_eq_left ha, midSmall] at hv; omega)
      have hle : H.intervalChromaticNumber ≤ r - 1 :=
        intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring.mpr ⟨_, hcSmall⟩
      omega
    · push Not at hsmall
      have hz'_lt_y : z' < y := lt_of_le_of_ne hz'_le_y hsmall.2
      have hhi_q : ∀ w : Fin h, w ≤ z' → qCol w < iL := fun w hw ↦
        Fin.lt_def.mpr (by have : (qCol w).1 ≤ k.1 := hq_pair.1 hw; dsimp [iL]; omega)
      have hlo_u_y : ∀ w : Fin h, y < w → iL < uCol w := fun w hw ↦ by
        have hzw : z ≤ w := Fin.le_iff_val_le_val.mpr (by have : y.1 < w.1 := hw; omega)
        exact Fin.lt_def.mpr (by have := hu_ge_z w hzw; dsimp [iL]; omega)
      let cR : Fin h → Fin r := fun w ↦ if w ≤ z' then qCol w else if w ≤ y then iL else uCol w
      let cL : Fin h → Fin r := fun w ↦ if w ≤ z' then qCol w else if w ≤ z then iL else uCol w
      have hcR : H.IsMonotoneIntervalColoring cR :=
        isIntervalColoring_three_way_splice z' y iL
          (fun _ _ hab _ ↦ hq_pair.1 hab) (fun _ _ _ _ hadj ↦ hq_pair.2 hadj)
          (fun _ _ _ hab ↦ hu_pair.1 hab) (fun _ _ _ _ hadj ↦ hu_pair.2 hadj)
          (fun w hw ↦ (hhi_q w hw).le) hlo_u_y
          (fun a b ha₁ ha₂ hb₁ hb₂ hadj ↦
            hu_pair.2 hadj ((hmid_uCol a ha₁ ha₂).trans (hmid_uCol b hb₁ hb₂).symm))
          (fun a _ ha _ _ _ ↦ (hhi_q a ha).ne)
      have hcL : H.IsMonotoneIntervalColoring cL :=
        isIntervalColoring_three_way_splice z' z iL
          (fun _ _ hab _ ↦ hq_pair.1 hab) (fun _ _ _ _ hadj ↦ hq_pair.2 hadj)
          (fun _ _ _ hab ↦ hu_pair.1 hab) (fun _ _ _ _ hadj ↦ hu_pair.2 hadj)
          (fun w hw ↦ (hhi_q w hw).le) (fun w hw ↦ hlo_u_y w (hyz_lt.trans hw))
          (fun a b ha₁ ha₂ hb₁ hb₂ hadj ↦ by
            have hle_y : ∀ {u : Fin h}, u ≤ z → u ≠ z → u ≤ y := fun {u} huz huz_ne ↦
              Fin.le_iff_val_le_val.mpr
                (by have hlt : u < z := lt_of_le_of_ne huz huz_ne; have : u.1 < z.1 := hlt; omega)
            by_cases haz : a = z <;> by_cases hbz : b = z
            · subst haz hbz; exact hadj.ne rfl
            · subst haz; exact hz'_max b (hmid_uCol b hb₁ (hle_y hb₂ hbz)) hb₁ hadj
            · subst hbz; exact hz'_max a (hmid_uCol a ha₁ (hle_y ha₂ haz)) ha₁ hadj.symm
            · exact hu_pair.2 hadj
                ((hmid_uCol a ha₁ (hle_y ha₂ haz)).trans (hmid_uCol b hb₁ (hle_y hb₂ hbz)).symm))
          (fun a _ ha _ _ _ ↦ (hhi_q a ha).ne)
      have hoff : ∀ w : Fin h, w ≠ z → cL w = cR w := fun w hwz ↦ by
        dsimp only [cL, cR]
        have heq_cond : (w ≤ z) ↔ (w ≤ y) := by
          rw [Fin.le_iff_val_le_val, Fin.le_iff_val_le_val]
          have : w.1 ≠ z.1 := Fin.val_ne_of_ne hwz; omega
        simp only [heq_cond]
      have hzl : ¬ z ≤ z' := not_le_of_gt (lt_of_lt_of_le hz'_lt_y hyz_lt.le)
      exact hno ⟨cL, cR, z, hcL, hcR, hoff, by simp [cL, ite_eq_right hzl]; rfl,
        by simp [cR, ite_eq_right hzl, ite_eq_right (not_le_of_gt hyz_lt), huz]; rfl⟩
  have hz'_lt_z : z' < z := lt_of_le_of_lt hz'_le_y hyz_lt
  have hlt_col : (qCol z').1 < (qCol z).1 :=
    lt_of_le_of_ne (hq_pair.1 hz'_lt_z.le) (Fin.val_ne_of_ne (hq_pair.2 hzz'_adj.symm))
  have hk_val : (qCol z').1 = k.1 := rfl
  omega

/-- Non-flexibility obstruction: if `H` on `Fin h` (`2 ≤ H.intervalChromaticNumber`) is not
flexible, there exist `i : Fin (H.intervalChromaticNumber - 1)` and `y : ℕ` (`0 < y < h`) such
that every minimum interval coloring `c` of `H` assigns color `≤ i` to `y` vertices. -/
theorem exists_fixed_prefix_card_of_not_isFlexible {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber) (hnf : ¬ IsFlexible H) :
    ∃ (i : Fin (H.intervalChromaticNumber - 1)) (y : ℕ),
      0 < y ∧ y < h ∧
      ∀ (c : Fin h → Fin H.intervalChromaticNumber), H.IsMonotoneIntervalColoring c →
        #(Finset.univ.filter fun u : Fin h ↦ (c u : ℕ) ≤ i.1) = y := by
  classical
  have hr_pos : 0 < H.intervalChromaticNumber - 1 := Nat.sub_pos_of_lt hχ
  rw [isFlexible_iff] at hnf; push Not at hnf
  obtain ⟨i, hi_no_raw⟩ := hnf
  have hno : ¬ ∃ (cL cR : Fin h → Fin H.intervalChromaticNumber) (x : Fin h),
      H.IsMonotoneIntervalColoring cL ∧ H.IsMonotoneIntervalColoring cR ∧
      (∀ u : Fin h, u ≠ x → cL u = cR u) ∧
      cL x = ⟨i.1, by omega⟩ ∧ cR x = ⟨i.1 + 1, by omega⟩ :=
    fun ⟨cL, cR, x, hcL, hcR, hoff, hxL, hxR⟩ ↦ hi_no_raw cL cR x hcL hcR hoff hxL hxR
  have hi := i.isLt
  obtain ⟨uCol, hu⟩ := exists_isMonotoneIntervalColoring_intervalChromaticNumber H
  let iL : Fin H.intervalChromaticNumber := ⟨i.1, lt_of_lt_of_le hi (Nat.sub_le _ 1)⟩
  let iR : Fin H.intervalChromaticNumber := ⟨i.1 + 1, by have := hr_pos; omega⟩
  let U_left := Finset.univ.filter (fun w : Fin h ↦ uCol w = iL)
  let U_right := Finset.univ.filter (fun w : Fin h ↦ uCol w = iR)
  have hL_ne : U_left.Nonempty :=
    nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hu iL
  have hR_ne : U_right.Nonempty :=
    nonempty_fiber_of_isMonotoneIntervalColoring_intervalChromaticNumber hu iR
  let y : Fin h := U_left.max' hL_ne
  let z : Fin h := U_right.min' hR_ne
  have hz_eq_succ : z.1 = y.1 + 1 := min_succ_fiber_eq_max_add_one hu i hL_ne hR_ne
  have hr_rev : (reverseOrderedGraph H).intervalChromaticNumber = H.intervalChromaticNumber :=
    intervalChromaticNumber_reverseOrderedGraph H
  have hno_rev : ¬ ∃ (cL' cR' : Fin h → Fin H.intervalChromaticNumber) (x' : Fin h),
      (reverseOrderedGraph H).IsMonotoneIntervalColoring cL' ∧
      (reverseOrderedGraph H).IsMonotoneIntervalColoring cR' ∧
      (∀ u : Fin h, u ≠ x' → cL' u = cR' u) ∧
      cL' x' = ⟨i.rev.1, by omega⟩ ∧ cR' x' = ⟨i.rev.1 + 1, by omega⟩ := by
    rintro ⟨cL', cR', x', hcL', hcR', hoff', hxL', hxR'⟩
    refine hno ⟨fun u ↦ (cR' u.rev).rev, fun u ↦ (cL' u.rev).rev, x'.rev,
      by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hcR'.reverse,
      by simpa only [reverseOrderedGraph_reverseOrderedGraph] using hcL'.reverse,
      fun u hux ↦ congrArg Fin.rev (hoff' u.rev (Fin.rev_eq_iff.ne.mpr hux)).symm, ?_, ?_⟩
    · apply Fin.ext; have hval : (cR' x' : ℕ) = i.rev.1 + 1 := congrArg Fin.val hxR'
      simp only [Fin.rev_rev, Fin.val_rev, hval]; omega
    · apply Fin.ext; have hval : (cL' x' : ℕ) = i.rev.1 := congrArg Fin.val hxL'
      simp only [Fin.rev_rev, Fin.val_rev, hval]; omega
  refine ⟨i, y.1 + 1, Nat.succ_pos _, hz_eq_succ ▸ z.isLt, fun qCol hq ↦ ?_⟩
  have hqz : i.1 + 1 ≤ (qCol z).1 := cut_lower_bound_of_not_flexible_at rfl i hno hu hq hR_ne
  let uCol' : Fin h → Fin H.intervalChromaticNumber := fun w ↦ (uCol w.rev).rev
  let qCol' : Fin h → Fin H.intervalChromaticNumber := fun w ↦ (qCol w.rev).rev
  let U_right' := Finset.univ.filter (fun w : Fin h ↦ uCol' w = ⟨i.rev.1 + 1, by omega⟩)
  have hne' : U_right'.Nonempty :=
    nonempty_fiber_of_eq_intervalChromaticNumber hr_rev hu.reverse _
  have hcut_rev :=
    cut_lower_bound_of_not_flexible_at hr_rev i.rev hno_rev hu.reverse hq.reverse hne'
  have hmin_eq : U_right'.min' hne' = y.rev := by
    have hmem_iff : ∀ w : Fin h, w ∈ U_right' ↔ w.rev ∈ U_left := fun w ↦ by
      simp only [U_right', U_left, uCol', iL, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.ext_iff, Fin.val_rev]
      have := (uCol w.rev).isLt; omega
    refine le_antisymm (Finset.min'_le U_right' y.rev
      ((hmem_iff y.rev).mpr (by simpa using Finset.max'_mem U_left hL_ne))) ?_
    have hle := Finset.le_max' U_left _ ((hmem_iff _).mp (Finset.min'_mem U_right' hne'))
    simpa only [Fin.rev_rev] using Fin.rev_le_rev.mpr hle
  change i.rev.1 + 1 ≤ (qCol' (U_right'.min' hne')).1 at hcut_rev
  rw [hmin_eq] at hcut_rev
  have hqy : (qCol y).1 ≤ i.1 := by
    simp only [qCol', Fin.val_rev, Fin.rev_rev] at hcut_rev; have := (qCol y).isLt; omega
  have hq_mono := (isMonotoneIntervalColoring_iff.mp hq).1
  have hy1_le : y.1 + 1 ≤ h := by have := z.isLt; omega
  have hset_eq : (Finset.univ.filter fun w : Fin h ↦ (qCol w : ℕ) ≤ i.1) =
      Finset.univ.map ⟨fun k : Fin (y.1 + 1) ↦ ⟨k.1, lt_of_lt_of_le k.isLt hy1_le⟩,
        fun _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq)⟩ := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hle ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
    · have hwy : w ≤ y := by
        by_contra hgt
        have hwz : z ≤ w := Fin.le_iff_val_le_val.mpr
          (by have : y.1 < w.1 := lt_of_not_ge hgt; omega)
        have : (qCol z : ℕ) ≤ (qCol w : ℕ) := hq_mono hwz; omega
      exact ⟨⟨w.1, Nat.lt_succ_of_le hwy⟩, Fin.ext rfl⟩
    · have hwy : w ≤ y := Fin.le_iff_val_le_val.mpr (by
        rw [congrArg Fin.val hk.symm]; exact Nat.le_of_lt_succ k.isLt)
      have : (qCol w : ℕ) ≤ (qCol y : ℕ) := hq_mono hwy; omega
  rw [hset_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every ordered graph `H` on `Fin h` with `2 ≤ H.intervalChromaticNumber` and
`H.orderedCriticalChromaticNumber < H.intervalChromaticNumber` is flexible. -/
theorem IsFlexible.of_orderedCriticalChromaticNumber_lt {h : ℕ} {H : SimpleGraph (Fin h)}
    (hχ : 2 ≤ H.intervalChromaticNumber)
    (hlt : H.orderedCriticalChromaticNumber < (H.intervalChromaticNumber : ℝ)) :
    IsFlexible H := by
  by_contra hnot
  obtain ⟨i, y, -, hy_lt_h, hy_fixed⟩ := exists_fixed_prefix_card_of_not_isFlexible hχ hnot
  have hh1 : 1 ≤ h := by omega
  rw [orderedCriticalChromaticNumber_def] at hlt
  have hne_set : {c : ℝ | ∃ (k : ℕ) (sizes : Fin k → ℕ), H.IsBottlegraph sizes ∧
      c = (completeMultipartiteGraph (fun j : Fin k ↦ Fin (sizes j))).criticalChromaticNumber
      }.Nonempty :=
    ⟨_, h, fun _ ↦ 1, (isSimpleBottlegraph_const_one hh1 H).isBottlegraph, rfl⟩
  obtain ⟨c, ⟨k, sizes₀, hb₀, rfl⟩, hc_lt⟩ := exists_lt_of_csInf_lt hne_set hlt
  have hkr_le : H.intervalChromaticNumber ≤ k := hb₀.intervalChromaticNumber_le
  have hk_eq_r : k = H.intervalChromaticNumber := by
    by_contra hne
    have hgt : H.intervalChromaticNumber + 1 ≤ k := by omega
    have hχB := chromaticNumber_toNat_completeMultipartite sizes₀ hb₀.2.1
    have hcr_gt := chromaticNumber_sub_one_lt_criticalChromaticNumber
      (completeMultipartiteGraph (fun j : Fin k ↦ Fin (sizes₀ j))) (by omega)
    rw [hχB] at hcr_gt
    have hkr_cast : (H.intervalChromaticNumber : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    linarith
  subst hk_eq_r
  obtain ⟨sizes, m, i₀, hb, hcr_eq, hm_pos, hi₀_le, hrest⟩ :=
    exists_bottlegraph_canonical_shape hb₀
  rw [← hcr_eq] at hc_lt
  have hi₀_lt_m : sizes i₀ < m := by
    by_contra hge
    have hi₀_eq : sizes i₀ = m := le_antisymm hi₀_le (not_lt.mp hge)
    have hall : ∀ j : Fin H.intervalChromaticNumber, sizes j = m := fun j ↦
      if hj : j = i₀ then hj ▸ hi₀_eq else hrest j hj
    rw [criticalChromaticNumber_completeMultipartite_bottlegraph hχ i₀ sizes hm_pos (hb.2.1 i₀)
      hi₀_le hrest] at hc_lt
    have hsum_m : (∑ j : Fin H.intervalChromaticNumber, (sizes j : ℝ)) =
        (H.intervalChromaticNumber : ℝ) * (m : ℝ) := by simp [hall]
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
    rw [hsum_m, mul_div_cancel_right₀ _ hm_ne] at hc_lt
    exact lt_irrefl _ hc_lt
  let pref : Finset (Fin H.intervalChromaticNumber) :=
    Finset.univ.filter fun j : Fin H.intervalChromaticNumber ↦ j.1 ≤ i.1
  have hpref_inv : ∀ σ : Equiv.Perm (Fin H.intervalChromaticNumber),
      (∑ j ∈ pref, sizes (σ j)) * h =
        (∑ j : Fin H.intervalChromaticNumber, sizes j) * y := fun σ ↦ by
    obtain ⟨t, ht_pos, htil⟩ := (isBottlegraph_iff.mp hb).2.2 σ
    rcases hasPerfectOrderedTilingOn_iff.mp (hasPerfectOrderedTiling_iff.mp htil) with
      ⟨ℳ, hℳ, hℳu⟩
    let sσ : Fin H.intervalChromaticNumber → ℕ := fun j ↦ t * sizes (σ j)
    let P : Finset (Fin (∑ j, sσ j)) := Finset.univ.filter fun v ↦ (intervalPart sσ v).1 ≤ i.1
    have hP_blocks : #P = t * ∑ j ∈ pref, sizes (σ j) := by
      rw [show P = pref.biUnion (intervalBlock sσ) by ext v; simp [P, pref], Finset.card_biUnion
        (fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun v hva hvb ↦
          hab (((mem_intervalBlock sσ a v).mp hva).symm.trans ((mem_intervalBlock sσ b v).mp hvb)))]
      simp [sσ, Finset.mul_sum]
    have hP_tiles : #P = #ℳ * y := by
      have hEq : P = ℳ.biUnion (fun S ↦ S.filter fun v ↦ (intervalPart sσ v).1 ≤ i.1) := by
        ext v; simp only [P, mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun hv ↦ let ⟨S, hS, hvS⟩ := mem_biUnion.mp (hℳu.symm ▸ mem_univ v)
            ⟨S, hS, hvS, hv⟩, fun ⟨_, _, hv⟩ ↦ hv.2⟩
      have htile_card : ∀ S ∈ ℳ, #(S.filter fun v ↦ (intervalPart sσ v).1 ≤ i.1) = y :=
        fun S hS ↦ by
          rcases spansOrderedCopy_iff.mp ((isOrderedTiling_iff.mp hℳ).2 S hS) with ⟨f, hf⟩
          have hcS := (isMonotoneIntervalColoring_intervalPart sσ).comp_orderedCopy f
          have himg : (Finset.univ.filter fun w : Fin h ↦
              ((intervalPart sσ ∘ f) w : ℕ) ≤ i.1).image (f : Fin h → _) =
              S.filter fun v ↦ (intervalPart sσ v).1 ≤ i.1 := by
            ext v; simp only [mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
            exact ⟨fun ⟨w, hw, hfw⟩ ↦ ⟨hfw ▸ Finset.mem_coe.mp (hf ▸ Set.mem_range_self w),
                hfw ▸ hw⟩, fun ⟨hvS, hv⟩ ↦ let ⟨w, hw⟩ := hf.symm ▸ Finset.mem_coe.mpr hvS
                ⟨w, hw.symm ▸ hv, hw⟩⟩
          rw [← himg, Finset.card_image_of_injective _ f.injective, hy_fixed _ hcS]
      have hdisj : (ℳ : Set (Finset _)).PairwiseDisjoint
          (fun S ↦ S.filter fun v ↦ (intervalPart sσ v).1 ≤ i.1) :=
        fun A hA B hB hne ↦ Disjoint.mono (filter_subset _ _) (filter_subset _ _)
          ((isOrderedTiling_iff.mp hℳ).1 hA hB hne)
      rw [hEq, Finset.card_biUnion hdisj, Finset.sum_congr rfl htile_card, Finset.sum_const,
        smul_eq_mul]
    have htot : #ℳ * h = t * ∑ j : Fin H.intervalChromaticNumber, sizes j := by
      have h1 := hℳ.card_biUnion
      rw [hℳu, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
      have hperm : ∑ j, sizes (σ j) = ∑ j, sizes j := Fintype.sum_equiv σ _ _ (fun _ ↦ rfl)
      simp only [← Finset.mul_sum, hperm] at h1; exact h1.symm
    exact Nat.eq_of_mul_eq_mul_left ht_pos (by
      calc t * ((∑ j ∈ pref, sizes (σ j)) * h) = #P * h := by rw [hP_blocks]; ring
        _ = (#ℳ * h) * y := by rw [hP_tiles]; ring
        _ = t * ((∑ j : Fin H.intervalChromaticNumber, sizes j) * y) := by rw [htot]; ring)
  let j₀ : Fin H.intervalChromaticNumber := ⟨0, by omega⟩
  let jLast : Fin H.intervalChromaticNumber := ⟨H.intervalChromaticNumber - 1, by omega⟩
  let σ₁ : Equiv.Perm (Fin H.intervalChromaticNumber) := Equiv.swap j₀ i₀
  let σ₂ : Equiv.Perm (Fin H.intervalChromaticNumber) := Equiv.swap jLast i₀
  have hj₀_mem : j₀ ∈ pref := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩
  have hsum₂ : ∑ j ∈ pref, sizes (σ₂ j) = #pref * m := by
    have hcongr : ∀ j ∈ pref, sizes (σ₂ j) = m := fun j hj ↦ hrest _ fun hEq ↦ by
      have hj_eq : j = jLast := σ₂.injective (by simpa [σ₂] using hEq)
      have hj_le := (Finset.mem_filter.mp hj).2
      rw [hj_eq] at hj_le; dsimp [jLast] at hj_le; have := i.isLt; omega
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
  have hsum₁ : ∑ j ∈ pref, sizes (σ₁ j) < #pref * m := by
    have hrest₁ : ∀ j ∈ pref.erase j₀, sizes (σ₁ j) = m := fun j hj ↦ hrest _ fun hEq ↦
      (Finset.mem_erase.mp hj).1 (σ₁.injective (by simpa [σ₁] using hEq))
    have hsplit := (Finset.add_sum_erase pref (fun j ↦ sizes (σ₁ j)) hj₀_mem).symm
    rw [Finset.sum_congr rfl hrest₁, Finset.sum_const, Finset.card_erase_of_mem hj₀_mem,
      smul_eq_mul] at hsplit
    have hσ₁₀ : sizes (σ₁ j₀) = sizes i₀ := by simp [σ₁]
    have hpos_pref : 1 ≤ #pref := Finset.card_pos.mpr ⟨j₀, hj₀_mem⟩
    have hm_split : (#pref - 1) * m + m = #pref * m := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel hpos_pref]
    omega
  have heq : ∑ j ∈ pref, sizes (σ₁ j) = ∑ j ∈ pref, sizes (σ₂ j) :=
    Nat.eq_of_mul_eq_mul_right hh1 ((hpref_inv σ₁).trans (hpref_inv σ₂).symm)
  omega

end InflexibleAndBottlegraph

/-! ### 4. Concrete witnesses -/

section Witnesses

/-- Every ordered complete `r`-partite graph (`2 ≤ r`) with nonempty parts has a unique minimum
interval coloring (`intervalPart sizes`) and is therefore **not** flexible. -/
theorem not_isFlexible_orderedCompleteMultipartite {r : ℕ} (hr : 2 ≤ r) {sizes : Fin r → ℕ}
    (hpos : ∀ k : Fin r, 0 < sizes k) :
    ¬ IsFlexible (orderedCompleteMultipartite sizes) := by
  let H := orderedCompleteMultipartite sizes
  have huniq : ∀ c : Fin (∑ k : Fin r, sizes k) → Fin r,
      H.IsMonotoneIntervalColoring c → c = intervalPart sizes := fun c hc ↦ by
    rw [isMonotoneIntervalColoring_iff] at hc
    let rep : Fin r → Fin (∑ k : Fin r, sizes k) := fun k ↦
      intervalSigmaEquiv sizes ⟨k, ⟨0, hpos k⟩⟩
    have hrep_part : ∀ k : Fin r, intervalPart sizes (rep k) = k :=
      fun k ↦ intervalPart_intervalSigmaEquiv sizes _
    have hrep_mono : StrictMono (c ∘ rep) := fun a b hab ↦ by
      have hlt : rep a < rep b := lt_of_mem_intervalBlock sizes hab
        ((mem_intervalBlock sizes a _).mpr (hrep_part a))
        ((mem_intervalBlock sizes b _).mpr (hrep_part b))
      exact lt_of_le_of_ne (hc.1 hlt.le) (hc.2 (by
        rw [orderedCompleteMultipartite_adj, hrep_part, hrep_part]; exact hab.ne))
    have hrep_col : ∀ k : Fin r, c (rep k) = k := fun k ↦ Fin.ext (by
      have hlo := val_le_of_strictMono_fin hrep_mono k
      have hhi := sub_le_sub_of_strictMono_fin hrep_mono k
      have hk := k.isLt; have hck := (c (rep k)).isLt
      dsimp only [Function.comp_apply] at hlo hhi hck; omega)
    funext v; by_contra hne
    exact hc.2 (by rw [orderedCompleteMultipartite_adj, hrep_part]; exact Ne.symm hne)
      (hrep_col (c v)).symm
  rw [isFlexible_iff_of_eq (intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos)]
  intro hflex
  obtain ⟨cL, cR, x, hcL, hcR, -, hxL, hxR⟩ := hflex ⟨0, by omega⟩
  have hEq : cL x = cR x := by rw [huniq cL hcL, huniq cR hcR]
  have hval := congrArg Fin.val (hxL.symm.trans (hEq.trans hxR))
  simp at hval

/-- Concrete negative witness: `orderedCompleteMultipartite ![2, 2]` is not flexible. -/
theorem not_isFlexible_orderedCompleteMultipartite_22 :
    ¬ IsFlexible (orderedCompleteMultipartite (![2, 2] : Fin 2 → ℕ)) :=
  not_isFlexible_orderedCompleteMultipartite (by decide : 2 ≤ 2) (fun k ↦ by fin_cases k <;> decide)

/-- Concrete positive witness (`r = 2`): the ordered graph on `Fin 3` with single edge `0 ~ 2` and
isolated middle vertex `1` has interval chromatic number `2` and is flexible. -/
theorem isFlexible_singleEdge_zero_two :
    let H : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}
    H.intervalChromaticNumber = 2 ∧ IsFlexible H := by
  intro H
  have hcol : ∀ b : Fin 2, H.IsMonotoneIntervalColoring (![0, b, 1] : Fin 3 → Fin 2) := fun b ↦
    isMonotoneIntervalColoring_iff.mpr ⟨fun u v huv ↦ by
      fin_cases b <;> fin_cases u <;> fin_cases v <;> revert huv <;> decide,
      fun u v hadj ↦ by fin_cases u <;> fin_cases v <;> simp [H] at hadj ⊢⟩
  have hχ : H.intervalChromaticNumber = 2 := le_antisymm
    (intervalChromaticNumber_le_iff_exists_isMonotoneIntervalColoring.mpr ⟨![0, 0, 1], hcol 0⟩)
    (two_le_intervalChromaticNumber_iff.mpr ⟨0, 2, by simp [H]⟩)
  refine ⟨hχ, (isFlexible_iff_of_eq hχ).mpr fun i ↦
    ⟨![0, 0, 1], ![0, 1, 1], 1, hcol 0, hcol 1, fun u hu ↦ by fin_cases u <;> simp at hu ⊢,
      Fin.ext (by simp), Fin.ext (by simp)⟩⟩

end Witnesses

end Papers.arxiv_2112_02909
