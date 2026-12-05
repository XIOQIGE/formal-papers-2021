module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Andrea Freschi, Andrew Treglown, "Dirac-type results for tilings and coverings in ordered graphs",
arXiv:2112.02909, https://arxiv.org/abs/2112.02909 (Forum of Mathematics, Sigma, 2022,
https://doi.org/10.1017/fms.2022.92). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.OrderedGraph.Basic
public import PaperLib.Combinatorics.OrderedGraph.IntervalColoring

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Local Barriers in Ordered Graphs

Formalization of the local-barrier dichotomy invariant introduced by Freschi and Treglown for
ordered simple graphs `H` on `Fin h`:

1. **Local barriers**: `HasLocalBarrier`, `hasLocalBarrier_def`, `hasLocalBarrier_iff`,
   negation characterization `not_hasLocalBarrier_iff`, and order-reversal invariance
   `hasLocalBarrier_reverseOrderedGraph_iff`.
2. **Complete graphs vs. complete multipartite graphs**: `intervalChromaticNumber_top`, absence of
   local barriers in complete ordered graphs (`not_hasLocalBarrier_top`,
   `not_hasLocalBarrier_top_three`), and local barriers in ordered complete multipartite graphs
   whose parts all have size at least `2` (`hasLocalBarrier_orderedCompleteMultipartite`,
   `hasLocalBarrier_orderedCompleteMultipartite_22`).

## Main declarations

- `Papers.arxiv_2112_02909.HasLocalBarrier`, `hasLocalBarrier_def`, `hasLocalBarrier_iff`,
  `not_hasLocalBarrier_iff`, `hasLocalBarrier_reverseOrderedGraph_iff`.
- `Papers.arxiv_2112_02909.intervalChromaticNumber_top`, `not_hasLocalBarrier_top`,
  `hasLocalBarrier_orderedCompleteMultipartite`, `hasLocalBarrier_orderedCompleteMultipartite_22`,
  `not_hasLocalBarrier_top_three`.

## Source correspondence

Source file: `main.tex` (`arXiv:2112.02909`):
- Definition 1.6 (`\label{localbarrier}`, lines 236–244): `HasLocalBarrier`,
  `intervalChromaticNumber_top`, `not_hasLocalBarrier_top`,
  `hasLocalBarrier_orderedCompleteMultipartite`, `hasLocalBarrier_orderedCompleteMultipartite_22`,
  `not_hasLocalBarrier_top_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_02909

open Finset SimpleGraph

private lemma filter_eq_singleton_iff {n : ℕ} {p : Fin n → Prop} [DecidablePred p] {v : Fin n} :
    (Finset.univ.filter p) = {v} ↔ ∀ u : Fin n, p u ↔ u = v := by
  simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]

/-- An ordered graph `H` on `Fin h` has a *local barrier* if there exist distinct color indices
`i ≠ j` in `Fin (H.intervalChromaticNumber + 1)` such that in every interval
`(H.intervalChromaticNumber + 1)`-coloring `c` of `H` whose `i`-th color class is a singleton
`{v}`, the vertex `v` has a neighbor of color `j`. -/
def HasLocalBarrier {h : ℕ} (H : SimpleGraph (Fin h)) : Prop :=
  ∃ i j : Fin (H.intervalChromaticNumber + 1), i ≠ j ∧
    ∀ (c : Fin h → Fin (H.intervalChromaticNumber + 1)) (v : Fin h),
      H.IsMonotoneIntervalColoring c →
      (Finset.univ.filter fun u ↦ c u = i) = {v} →
      ∃ w : Fin h, c w = j ∧ H.Adj v w

/-- Definitional expansion of `HasLocalBarrier`. -/
theorem hasLocalBarrier_def {h : ℕ} (H : SimpleGraph (Fin h)) :
    HasLocalBarrier H =
      (∃ i j : Fin (H.intervalChromaticNumber + 1), i ≠ j ∧
        ∀ (c : Fin h → Fin (H.intervalChromaticNumber + 1)) (v : Fin h),
          H.IsMonotoneIntervalColoring c →
          (Finset.univ.filter fun u ↦ c u = i) = {v} →
          ∃ w : Fin h, c w = j ∧ H.Adj v w) := by rfl

@[simp, grind =]
theorem hasLocalBarrier_iff {h : ℕ} {H : SimpleGraph (Fin h)} :
    HasLocalBarrier H ↔
      ∃ i j : Fin (H.intervalChromaticNumber + 1), i ≠ j ∧
        ∀ (c : Fin h → Fin (H.intervalChromaticNumber + 1)) (v : Fin h),
          H.IsMonotoneIntervalColoring c →
          (Finset.univ.filter fun u ↦ c u = i) = {v} →
          ∃ w : Fin h, c w = j ∧ H.Adj v w := by rfl

private lemma hasLocalBarrier_iff_of_eq {h r : ℕ} {H : SimpleGraph (Fin h)}
    (hr_eq : H.intervalChromaticNumber = r) :
    HasLocalBarrier H ↔
      ∃ i j : Fin (r + 1), i ≠ j ∧
        ∀ (c : Fin h → Fin (r + 1)) (v : Fin h),
          H.IsMonotoneIntervalColoring c → (Finset.univ.filter fun u ↦ c u = i) = {v} →
          ∃ w : Fin h, c w = j ∧ H.Adj v w := by
  subst hr_eq; exact hasLocalBarrier_iff

/-- Characterization of `¬ HasLocalBarrier H`: for every `i ≠ j`, some interval `(r + 1)`-coloring
of `H` has singleton `i`-fiber `{v}` with no edge between `v` and the `j`-fiber. -/
theorem not_hasLocalBarrier_iff {h : ℕ} {H : SimpleGraph (Fin h)} :
    ¬ HasLocalBarrier H ↔
      ∀ i j : Fin (H.intervalChromaticNumber + 1), i ≠ j →
        ∃ (c : Fin h → Fin (H.intervalChromaticNumber + 1)) (v : Fin h),
          H.IsMonotoneIntervalColoring c ∧
          (Finset.univ.filter fun u ↦ c u = i) = {v} ∧
          ∀ w : Fin h, c w = j → ¬ H.Adj v w := by
  rw [hasLocalBarrier_iff]; push Not; rfl

private lemma hasLocalBarrier_reverseOrderedGraph {h : ℕ} {H : SimpleGraph (Fin h)}
    (hbar : HasLocalBarrier H) : HasLocalBarrier (reverseOrderedGraph H) := by
  rw [hasLocalBarrier_iff_of_eq (intervalChromaticNumber_reverseOrderedGraph H)]
  rcases hasLocalBarrier_iff.mp hbar with ⟨i, j, hij, hcond⟩
  refine ⟨i.rev, j.rev, Fin.rev_inj.ne.mpr hij, fun c v hc hv ↦ ?_⟩
  let c' : Fin h → Fin (H.intervalChromaticNumber + 1) := fun u ↦ (c u.rev).rev
  have hc' : H.IsMonotoneIntervalColoring c' := by
    simpa only [reverseOrderedGraph_reverseOrderedGraph, c'] using hc.reverse
  have hv' : (Finset.univ.filter fun u ↦ c' u = i) = {v.rev} := by
    rw [filter_eq_singleton_iff] at hv ⊢
    intro u; dsimp only [c']; rw [Fin.rev_eq_iff, hv u.rev, Fin.rev_eq_iff]
  obtain ⟨w, hw_col, hadj⟩ := hcond c' v.rev hc' hv'
  refine ⟨w.rev, ?_, by simpa only [reverseOrderedGraph_adj, Fin.rev_rev] using hadj⟩
  dsimp only [c'] at hw_col
  simpa only [Fin.rev_rev] using congrArg Fin.rev hw_col

/-- Order reversal on `Fin h` preserves `HasLocalBarrier`. -/
theorem hasLocalBarrier_reverseOrderedGraph_iff {h : ℕ} {H : SimpleGraph (Fin h)} :
    HasLocalBarrier (reverseOrderedGraph H) ↔ HasLocalBarrier H :=
  ⟨fun h ↦ by simpa only [reverseOrderedGraph_reverseOrderedGraph] using
      hasLocalBarrier_reverseOrderedGraph h, hasLocalBarrier_reverseOrderedGraph⟩

/-- The complete graph `⊤` on `Fin r` has interval chromatic number `r`. -/
@[scoped simp]
theorem intervalChromaticNumber_top (r : ℕ) :
    (⊤ : SimpleGraph (Fin r)).intervalChromaticNumber = r := by
  refine le_antisymm ((intervalChromaticNumber_le_card _).trans_eq (Fintype.card_fin r)) ?_
  rw [le_intervalChromaticNumber_iff]
  intro k hk
  obtain ⟨c, hc⟩ := intervalColorable_iff_exists_isMonotoneIntervalColoring.mp hk
  have hinj : Function.Injective c := fun u v hEq ↦ by
    by_contra hne; exact (isMonotoneIntervalColoring_iff.mp hc).2 hne hEq
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c hinj

/-- Complete ordered graphs on at least `2` vertices have no local barrier. -/
theorem not_hasLocalBarrier_top {r : ℕ} (hr : 2 ≤ r) :
    ¬ HasLocalBarrier (⊤ : SimpleGraph (Fin r)) := by
  rcases Nat.exists_eq_add_of_le hr with ⟨d, rfl⟩
  rw [hasLocalBarrier_iff_of_eq (intervalChromaticNumber_top (2 + d))]
  rintro ⟨i, j, hij, hcond⟩
  let c : Fin (2 + d) → Fin (2 + d + 1) := j.succAbove
  have hc : (⊤ : SimpleGraph (Fin (2 + d))).IsMonotoneIntervalColoring c :=
    isMonotoneIntervalColoring_iff.mpr ⟨(Fin.strictMono_succAbove j).monotone,
      fun _ _ hadj ↦ (Fin.strictMono_succAbove j).injective.ne hadj.ne⟩
  obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq hij
  have hv_set : (Finset.univ.filter fun u ↦ c u = i) = {v} :=
    filter_eq_singleton_iff.mpr fun u ↦ by
      dsimp only [c]; rw [← hv, (Fin.strictMono_succAbove j).injective.eq_iff]
  obtain ⟨w, hw, -⟩ := hcond c v hc hv_set
  exact Fin.succAbove_ne j w hw

/-- Every ordered complete `r`-partite graph (`2 ≤ r`) whose parts all have size at least `2` has a
local barrier, witnessed by `i = 0` and `j = Fin.last r`. -/
theorem hasLocalBarrier_orderedCompleteMultipartite {r : ℕ} (hr : 2 ≤ r) {sizes : Fin r → ℕ}
    (hge : ∀ k, 2 ≤ sizes k) :
    HasLocalBarrier (orderedCompleteMultipartite sizes) := by
  have hpos : ∀ k : Fin r, 0 < sizes k := fun k ↦ lt_of_lt_of_le (by decide : 0 < 2) (hge k)
  rw [hasLocalBarrier_iff_of_eq (intervalChromaticNumber_orderedCompleteMultipartite_of_pos hpos)]
  refine ⟨0, Fin.last r, fun hEq ↦ by
      have hval := congrArg Fin.val hEq
      rw [Fin.val_zero, Fin.val_last] at hval; omega,
    fun c v hc hv_set ↦ ?_⟩
  have hv := filter_eq_singleton_iff.mp hv_set
  rw [isMonotoneIntervalColoring_iff] at hc
  let k₀ : Fin r := ⟨0, by omega⟩
  let w₀ : Fin (∑ k : Fin r, sizes k) := intervalSigmaEquiv sizes ⟨k₀, ⟨0, hpos k₀⟩⟩
  have hw₀_val : (w₀ : ℕ) = 0 := by
    have hemp : Finset.univ.filter (· < k₀) = ∅ := by ext m; simp [k₀, Fin.lt_def]
    simp [w₀, intervalPrefixSum_def, hemp]
  have hcw₀ : c w₀ = 0 := by
    have hle : (c w₀ : ℕ) ≤ (c v : ℕ) := hc.1 (Fin.le_iff_val_le_val.mpr (by omega))
    have hcv : (c v : ℕ) = 0 := by rw [(hv v).mpr rfl]; rfl
    exact Fin.ext (by change (c w₀ : ℕ) = 0; omega)
  have hw₀_eq : w₀ = v := (hv w₀).mp hcw₀
  have hv_part : intervalPart sizes v = k₀ := hw₀_eq ▸ intervalPart_intervalSigmaEquiv sizes _
  let p : Fin r → Fin (∑ k : Fin r, sizes k) := fun k ↦
    intervalSigmaEquiv sizes ⟨k, if k.1 = 0 then ⟨1, hge k⟩ else ⟨0, hpos k⟩⟩
  have hp_part : ∀ k : Fin r, intervalPart sizes (p k) = k :=
    fun k ↦ intervalPart_intervalSigmaEquiv sizes _
  have hp_mono : StrictMono (c ∘ p) := fun a b hab ↦ by
    have hlt : p a < p b := lt_of_mem_intervalBlock sizes hab
      ((mem_intervalBlock sizes a _).mpr (hp_part a))
      ((mem_intervalBlock sizes b _).mpr (hp_part b))
    exact lt_of_le_of_ne (hc.1 hlt.le) (hc.2 (by
      rw [orderedCompleteMultipartite_adj, hp_part, hp_part]; exact hab.ne))
  have hp₀_ne : p k₀ ≠ v := fun hEq ↦ by
    have hval := congrArg Fin.val (hEq.trans hw₀_eq.symm)
    simp [p, k₀, hw₀_val, intervalPrefixSum_def] at hval
  have hp₀_pos : 1 ≤ (c (p k₀) : ℕ) := by
    have hne : (c (p k₀) : ℕ) ≠ 0 := fun h ↦ hp₀_ne ((hv (p k₀)).mp (Fin.ext h))
    omega
  let kLast : Fin r := ⟨r - 1, by omega⟩
  have hgap := strictMono_fin_add_sub_le hp_mono
    (x := k₀) (y := kLast) (Fin.le_iff_val_le_val.mpr (by dsimp only [k₀]; omega))
  dsimp only [Function.comp_apply] at hgap
  have hdiff : (kLast : ℕ) - (k₀ : ℕ) = r - 1 := rfl
  have hlt_top : (c (p kLast) : ℕ) < r + 1 := (c (p kLast)).isLt
  refine ⟨p kLast, Fin.ext (by rw [Fin.val_last]; omega), ?_⟩
  rw [orderedCompleteMultipartite_adj, hv_part, hp_part]
  intro hEq; have hval := congrArg Fin.val hEq; dsimp only [k₀, kLast] at hval; omega

/-- Concrete positive witness: `orderedCompleteMultipartite ![2, 2]` has a local barrier. -/
theorem hasLocalBarrier_orderedCompleteMultipartite_22 :
    HasLocalBarrier (orderedCompleteMultipartite (![2, 2] : Fin 2 → ℕ)) :=
  hasLocalBarrier_orderedCompleteMultipartite (by decide : 2 ≤ 2)
    (fun k ↦ match k with | 0 => by decide | 1 => by decide)

/-- Concrete negative witness: the complete ordered graph `⊤` on `Fin 3` has no local barrier. -/
theorem not_hasLocalBarrier_top_three : ¬ HasLocalBarrier (⊤ : SimpleGraph (Fin 3)) :=
  not_hasLocalBarrier_top (by decide : 2 ≤ 3)

end Papers.arxiv_2112_02909
