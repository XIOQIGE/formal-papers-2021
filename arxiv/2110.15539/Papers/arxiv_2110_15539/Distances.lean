module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Hansol Park, Seoyeon Yang,
   "Relaxation dynamics of SIR-flocks with random epidemic states", arXiv:2110.15539 (v1),
   https://arxiv.org/abs/2110.15539. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2110_15539.Defs

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset

/-!
# Ordered Pairwise Relative Distances and the `Λ` Threshold

Defines the ordered pairwise relative distances `D₁(x) ≤ D₂(x) ≤ ⋯ ≤ D_𝒬(x) = D(x)` (`𝒬 = N(N-1)/2`)
and the parameter functional `Λ` (`\eqref{B-7}`, `\eqref{EQ4.1}`) of Ha, Park, and Yang
(`arXiv:2110.15539v1`), together with their monotonicity, attainment, rank-counting, and continuity
properties.

## Main declarations

- `Papers.arxiv_2110_15539.numPairs`, `Papers.arxiv_2110_15539.upperPairs`
- `Papers.arxiv_2110_15539.distList`, `Papers.arxiv_2110_15539.orderedDist`,
  `Papers.arxiv_2110_15539.continuous_orderedDist`
- `Papers.arxiv_2110_15539.minDist`, `Papers.arxiv_2110_15539.maxDist`,
  `Papers.arxiv_2110_15539.continuous_minDist`, `Papers.arxiv_2110_15539.continuous_maxDist`
- `Papers.arxiv_2110_15539.card_filter_lt_orderedDist_le`,
  `Papers.arxiv_2110_15539.orderedDist_le_card_filter_le`
- `Papers.arxiv_2110_15539.lambdaConst`, `Papers.arxiv_2110_15539.lambdaConst_pos`
-/

public section

namespace Papers.arxiv_2110_15539

open Filter Set Topology
open scoped BigOperators

/-- Number of unordered pairs of distinct particles `𝒬 = N (N - 1) / 2` (`\eqref{B-7}`). -/
def numPairs (N : ℕ) : ℕ := N * (N - 1) / 2

/-- Definitional unfolding of `numPairs`. -/
lemma numPairs_def (N : ℕ) : numPairs N = N * (N - 1) / 2 := by rfl

lemma numPairs_pos {N : ℕ} (hN : 2 ≤ N) : 0 < numPairs N := by
  rw [numPairs_def]
  have h1 : 1 ≤ N - 1 := Nat.sub_le_sub_right hN 1
  have h2 : 2 ≤ N * (N - 1) := by nlinarith
  exact Nat.div_pos h2 zero_lt_two

/-- Finset of ordered upper-triangular index pairs `(i, j)` with `i < j`, in bijection with
unordered pairs of distinct indices and having cardinality `numPairs N`. -/
def upperPairs (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2

/-- Definitional unfolding of `upperPairs`. -/
lemma upperPairs_def (N : ℕ) :
    upperPairs N = Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2 := by rfl

@[simp, grind =]
lemma mem_upperPairs {N : ℕ} {p : Fin N × Fin N} : p ∈ upperPairs N ↔ p.1 < p.2 := by
  simp [upperPairs]

lemma card_upperPairs (N : ℕ) : (upperPairs N).card = numPairs N := by
  have h : upperPairs N = (Finset.univ : Finset (Fin N)).offDiag.filter fun p ↦ p.1 < p.2 := by
    ext ⟨a, b⟩
    simp only [upperPairs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_offDiag]
    exact ⟨fun hlt ↦ ⟨hlt.ne, hlt⟩, fun h1 ↦ h1.2⟩
  rw [h, numPairs]
  let A := (Finset.univ : Finset (Fin N)).offDiag.filter fun p ↦ p.1 < p.2
  have hpart : A.card * 2 = (Finset.univ : Finset (Fin N)).offDiag.card := by
    have hdisj : Disjoint A (A.map ⟨Prod.swap, Prod.swap_injective⟩) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [A, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_map,
        Function.Embedding.coeFn_mk] at h1 h2
      rcases h2 with ⟨⟨c, d⟩, hc, hswap⟩
      have ha : a = d := (congrArg Prod.fst hswap).symm
      have hb : b = c := (congrArg Prod.snd hswap).symm
      exact lt_asymm h1.2 (ha ▸ hb ▸ hc.2)
    have hunion : A ∪ A.map ⟨Prod.swap, Prod.swap_injective⟩ =
        (Finset.univ : Finset (Fin N)).offDiag := by
      ext ⟨a, b⟩
      simp only [A, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (⟨_, hlt⟩ | ⟨⟨c, d⟩, ⟨_, hc⟩, hswap⟩)
        · exact ⟨Finset.mem_univ _, Finset.mem_univ _, hlt.ne⟩
        · have ha : a = d := (congrArg Prod.fst hswap).symm
          have hb : b = c := (congrArg Prod.snd hswap).symm
          exact ⟨Finset.mem_univ _, Finset.mem_univ _, (ha ▸ hb ▸ hc).ne'⟩
      · rintro ⟨_, _, hab⟩
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact Or.inl ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩, hlt⟩
        · exact Or.inr ⟨⟨b, a⟩, ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hab.symm⟩, hgt⟩, rfl⟩
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_map] at hcard
    omega
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at hpart
  have hsub : N * N - N = N * (N - 1) := by
    cases N with
    | zero => simp
    | succ n => simp [Nat.mul_succ]
  rw [hsub] at hpart
  have hdiv : N * (N - 1) / 2 = A.card := Nat.div_eq_of_eq_mul_left zero_lt_two hpart.symm
  exact hdiv.symm

lemma upperPairs_nonempty {N : ℕ} (hN : 2 ≤ N) : (upperPairs N).Nonempty := by
  have hpos : 0 < N := by omega
  have h1 : 1 < N := by omega
  exact ⟨(⟨0, hpos⟩, ⟨1, h1⟩), by simp [upperPairs]⟩

/-- Sorted list of all `𝒬 = numPairs N` pairwise distances of `x`. -/
noncomputable def distList {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : List ℝ :=
  ((upperPairs N).val.map fun p ↦ ‖x p.1 - x p.2‖).sort (· ≤ ·)

/-- Definitional unfolding of `distList`. -/
lemma distList_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    distList x = ((upperPairs N).val.map fun p ↦ ‖x p.1 - x p.2‖).sort (· ≤ ·) := by rfl

/-- The `q`-th smallest pairwise distance `D_{q + 1}(x)` (`0 ≤ q < numPairs N`), indexed `0`-based
using the sorted multiset of all `𝒬 = numPairs N` pairwise distances so ties preserve
multiplicity, `orderedDist x 0 = minDist x`, and `orderedDist x (numPairs N - 1) = maxDist x`. -/
noncomputable def orderedDist {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (q : ℕ) : ℝ :=
  (distList x)[q]?.getD 0

/-- Definitional unfolding of `orderedDist`. -/
lemma orderedDist_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (q : ℕ) :
    orderedDist x q = (distList x)[q]?.getD 0 := by rfl

lemma distList_length {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (distList x).length = numPairs N := by
  rw [distList_def, Multiset.length_sort, Multiset.card_map]
  exact card_upperPairs N

lemma orderedDist_eq_getElem {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {q : ℕ} (hq : q < numPairs N) :
    orderedDist x q = (distList x)[q]'(by rw [distList_length]; exact hq) := by
  rw [orderedDist_def, getElem?_pos (distList x) q (by rw [distList_length]; exact hq)]
  rfl

private lemma distList_pairwise_le {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    (distList x).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ (· ≤ ·)

lemma orderedDist_monotone {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {p q : ℕ} (hpq : p ≤ q) (hq : q < numPairs N) :
    orderedDist x p ≤ orderedDist x q := by
  rw [orderedDist_eq_getElem x (hpq.trans_lt hq), orderedDist_eq_getElem x hq]
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.1 (distList_pairwise_le x) p q
      (by rw [distList_length]; exact hpq.trans_lt hq) (by rw [distList_length]; exact hq) hlt

lemma mem_distList_iff {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {r : ℝ} :
    r ∈ distList x ↔ ∃ p ∈ upperPairs N, ‖x p.1 - x p.2‖ = r := by
  rw [distList_def, Multiset.mem_sort, Multiset.mem_map]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩, fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h⟩⟩

lemma orderedDist_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (q : ℕ) :
    0 ≤ orderedDist x q := by
  by_cases hq : q < numPairs N
  · rw [orderedDist_eq_getElem x hq]
    have hmem : (distList x)[q]'(by rw [distList_length]; exact hq) ∈ distList x :=
      List.getElem_mem _
    obtain ⟨p, _, hp⟩ := (mem_distList_iff x).1 hmem
    rw [← hp]
    exact norm_nonneg _
  · rw [orderedDist_def, getElem?_neg (distList x) q (by rw [distList_length]; omega)]
    simp

/-- Minimal pairwise distance `D₁(x) = min_{i ≠ j} ‖x_i - x_j‖` (`\eqref{B-7}`). -/
noncomputable def minDist {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (upperPairs N).Nonempty then
    (upperPairs N).inf' h fun p ↦ ‖x p.1 - x p.2‖
  else 0

/-- Definitional unfolding of `minDist`. -/
lemma minDist_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    minDist x =
      if h : (upperPairs N).Nonempty then
        (upperPairs N).inf' h fun p ↦ ‖x p.1 - x p.2‖
      else 0 := by rfl

/-- Maximal pairwise distance `D(x) = D_𝒬(x) = max_{i ≠ j} ‖x_i - x_j‖` (`\eqref{EQ4.1}`). -/
noncomputable def maxDist {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  if h : (upperPairs N).Nonempty then
    (upperPairs N).sup' h fun p ↦ ‖x p.1 - x p.2‖
  else 0

/-- Definitional unfolding of `maxDist`. -/
lemma maxDist_def {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    maxDist x =
      if h : (upperPairs N).Nonempty then
        (upperPairs N).sup' h fun p ↦ ‖x p.1 - x p.2‖
      else 0 := by rfl

lemma minDist_eq_inf' {N d : ℕ} (hN : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    minDist x = (upperPairs N).inf' (upperPairs_nonempty hN) fun p ↦ ‖x p.1 - x p.2‖ := by
  simp [minDist, upperPairs_nonempty hN]

lemma maxDist_eq_sup' {N d : ℕ} (hN : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    maxDist x = (upperPairs N).sup' (upperPairs_nonempty hN) fun p ↦ ‖x p.1 - x p.2‖ := by
  simp [maxDist, upperPairs_nonempty hN]

lemma minDist_le_norm {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N}
    (hij : i ≠ j) : minDist x ≤ ‖x i - x j‖ := by
  rcases lt_or_gt_of_ne hij with h | h
  · have hm : (i, j) ∈ upperPairs N := mem_upperPairs.2 h
    have hne : (upperPairs N).Nonempty := ⟨(i, j), hm⟩
    simp only [minDist, hne, ↓reduceDIte]
    exact Finset.inf'_le (fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) hm
  · have hm : (j, i) ∈ upperPairs N := mem_upperPairs.2 h
    have hne : (upperPairs N).Nonempty := ⟨(j, i), hm⟩
    simp only [minDist, hne, ↓reduceDIte]
    rw [norm_sub_rev]
    exact Finset.inf'_le (fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) hm

lemma norm_le_maxDist {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    ‖x i - x j‖ ≤ maxDist x := by
  by_cases hij : i = j
  · subst hij; rw [sub_self, norm_zero]
    by_cases hne : (upperPairs N).Nonempty
    · simp only [maxDist, hne, ↓reduceDIte]
      obtain ⟨p, hp⟩ := hne
      exact (norm_nonneg _).trans
        (Finset.le_sup' (fun q : Fin N × Fin N ↦ ‖x q.1 - x q.2‖) hp)
    · simp [maxDist, hne]
  · rcases lt_or_gt_of_ne hij with h | h
    · have hm : (i, j) ∈ upperPairs N := mem_upperPairs.2 h
      have hne : (upperPairs N).Nonempty := ⟨(i, j), hm⟩
      simp only [maxDist, hne, ↓reduceDIte]
      exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) hm
    · have hm : (j, i) ∈ upperPairs N := mem_upperPairs.2 h
      have hne : (upperPairs N).Nonempty := ⟨(j, i), hm⟩
      simp only [maxDist, hne, ↓reduceDIte]
      rw [norm_sub_rev]
      exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) hm

lemma minDist_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ minDist x := by
  by_cases hne : (upperPairs N).Nonempty
  · simp only [minDist, hne, ↓reduceDIte, Finset.le_inf'_iff]
    intro p _; exact norm_nonneg _
  · simp [minDist, hne]

lemma minDist_le_maxDist {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    minDist x ≤ maxDist x := by
  by_cases hne : (upperPairs N).Nonempty
  · obtain ⟨p, hp⟩ := hne
    exact (minDist_le_norm x (mem_upperPairs.1 hp).ne).trans (norm_le_maxDist x p.1 p.2)
  · simp [minDist, maxDist, hne]

lemma maxDist_nonneg {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ maxDist x := by
  exact (minDist_nonneg x).trans (minDist_le_maxDist x)

lemma minDist_pos_iff {N d : ℕ} (hN : 2 ≤ N) {x : Fin N → EuclideanSpace ℝ (Fin d)} :
    0 < minDist x ↔ IsNoncollisional x := by
  rw [minDist_eq_inf' hN, Finset.lt_inf'_iff, isNoncollisional_iff]
  constructor
  · intro h i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hm : (i, j) ∈ upperPairs N := mem_upperPairs.2 hlt
      exact sub_ne_zero.1 (norm_pos_iff.1 (h (i, j) hm))
    · have hm : (j, i) ∈ upperPairs N := mem_upperPairs.2 hgt
      exact (sub_ne_zero.1 (norm_pos_iff.1 (h (j, i) hm))).symm
  · intro h p hp
    exact norm_pos_iff.2 (sub_ne_zero.2 (h p.1 p.2 (mem_upperPairs.1 hp).ne))

lemma exists_pair_eq_maxDist {N d : ℕ} (hN : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ i j : Fin N, i ≠ j ∧ ‖x i - x j‖ = maxDist x := by
  rw [maxDist_eq_sup' hN]
  obtain ⟨⟨i, j⟩, hij, heq⟩ :=
    Finset.exists_mem_eq_sup' (upperPairs_nonempty hN) fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖
  exact ⟨i, j, (mem_upperPairs.1 hij).ne, heq.symm⟩

lemma exists_pair_eq_minDist {N d : ℕ} (hN : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃ i j : Fin N, i ≠ j ∧ ‖x i - x j‖ = minDist x := by
  rw [minDist_eq_inf' hN]
  obtain ⟨⟨i, j⟩, hij, heq⟩ :=
    Finset.exists_mem_eq_inf' (upperPairs_nonempty hN) fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖
  exact ⟨i, j, (mem_upperPairs.1 hij).ne, heq.symm⟩

private lemma continuous_finset_inf'_fun {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : X ↦ s.inf' hs fun i ↦ g i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hfun : (fun x : X ↦ ({a} : Finset ι).inf' (Finset.singleton_nonempty a) fun i ↦ g i x) =
        g a := by
      ext x; exact Finset.inf'_singleton (f := fun i ↦ g i x)
    rw [hfun]
    exact hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x : X ↦ (Finset.cons a s ha).inf' (Finset.cons_nonempty ha) fun i ↦ g i x) =
        fun x ↦ min (g a x) (s.inf' hs fun i ↦ g i x) := by
      ext x; exact Finset.inf'_cons (H := hs) (f := fun i ↦ g i x)
    rw [hfun]
    exact (hg a (Finset.mem_cons_self a s)).min
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

private lemma continuous_finset_sup'_fun {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (hs : s.Nonempty) (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x : X ↦ s.sup' hs fun i ↦ g i x) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hfun : (fun x : X ↦ ({a} : Finset ι).sup' (Finset.singleton_nonempty a) fun i ↦ g i x) =
        g a := by
      ext x; exact Finset.sup'_singleton (f := fun i ↦ g i x)
    rw [hfun]
    exact hg a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hfun : (fun x : X ↦ (Finset.cons a s ha).sup' (Finset.cons_nonempty ha) fun i ↦ g i x) =
        fun x ↦ max (g a x) (s.sup' hs fun i ↦ g i x) := by
      ext x; exact Finset.sup'_cons (H := hs) (f := fun i ↦ g i x)
    rw [hfun]
    exact (hg a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

lemma continuous_minDist {N d : ℕ} :
    Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ minDist x) := by
  by_cases hne : (upperPairs N).Nonempty
  · have hfn : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ minDist x) =
        fun x ↦ (upperPairs N).inf' hne fun p ↦ ‖x p.1 - x p.2‖ := by
      ext x; simp only [minDist, hne, ↓reduceDIte]
    rw [hfn]
    exact continuous_finset_inf'_fun (upperPairs N) hne _ fun p _ ↦
      (((continuous_apply p.1).sub (continuous_apply p.2)).norm)
  · have hfn : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ minDist x) = fun _ ↦ 0 := by
      ext x; simp only [minDist, hne, ↓reduceDIte]
    rw [hfn]; exact continuous_const

lemma continuous_maxDist {N d : ℕ} :
    Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ maxDist x) := by
  by_cases hne : (upperPairs N).Nonempty
  · have hfn : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ maxDist x) =
        fun x ↦ (upperPairs N).sup' hne fun p ↦ ‖x p.1 - x p.2‖ := by
      ext x; simp only [maxDist, hne, ↓reduceDIte]
    rw [hfn]
    exact continuous_finset_sup'_fun (upperPairs N) hne _ fun p _ ↦
      (((continuous_apply p.1).sub (continuous_apply p.2)).norm)
  · have hfn : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ maxDist x) = fun _ ↦ 0 := by
      ext x; simp only [maxDist, hne, ↓reduceDIte]
    rw [hfn]; exact continuous_const

lemma orderedDist_zero {N d : ℕ} (hN : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    orderedDist x 0 = minDist x := by
  have hQ : 0 < numPairs N := numPairs_pos hN
  rw [orderedDist_eq_getElem x hQ]
  refine le_antisymm ?_ ?_
  · obtain ⟨i, j, hij, heq⟩ := exists_pair_eq_minDist hN x
    have hmem : minDist x ∈ distList x := by
      rw [← heq, mem_distList_iff]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(i, j), mem_upperPairs.2 hlt, rfl⟩
      · exact ⟨(j, i), mem_upperPairs.2 hgt, norm_sub_rev _ _⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hmem
    rw [← hkeq]
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | h0k
    · simp_rw [← h0]; exact le_rfl
    · exact List.pairwise_iff_getElem.1 (distList_pairwise_le x) 0 k
        (by rw [distList_length]; exact hQ) hk h0k
  · have hmem : (distList x)[0]'(by rw [distList_length]; exact hQ) ∈ distList x :=
      List.getElem_mem _
    obtain ⟨p, hp, hpeq⟩ := (mem_distList_iff x).1 hmem
    rw [← hpeq]
    exact minDist_le_norm x (mem_upperPairs.1 hp).ne

lemma orderedDist_last {N d : ℕ} (hN : 2 ≤ N) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    orderedDist x (numPairs N - 1) = maxDist x := by
  have hQ : 0 < numPairs N := numPairs_pos hN
  have hlast : numPairs N - 1 < numPairs N := Nat.sub_lt hQ zero_lt_one
  rw [orderedDist_eq_getElem x hlast]
  refine le_antisymm ?_ ?_
  · have hmem : (distList x)[numPairs N - 1]'(by rw [distList_length]; exact hlast) ∈ distList x :=
      List.getElem_mem _
    obtain ⟨p, _, hpeq⟩ := (mem_distList_iff x).1 hmem
    rw [← hpeq]
    exact norm_le_maxDist x p.1 p.2
  · obtain ⟨i, j, hij, heq⟩ := exists_pair_eq_maxDist hN x
    have hmem : maxDist x ∈ distList x := by
      rw [← heq, mem_distList_iff]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(i, j), mem_upperPairs.2 hlt, rfl⟩
      · exact ⟨(j, i), mem_upperPairs.2 hgt, norm_sub_rev _ _⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.1 hmem
    rw [← hkeq]
    have hk_le : k ≤ numPairs N - 1 := by
      rw [distList_length] at hk; omega
    rcases eq_or_lt_of_le hk_le with hlast_eq | hklt
    · simp_rw [hlast_eq]; exact le_rfl
    · exact List.pairwise_iff_getElem.1 (distList_pairwise_le x) k (numPairs N - 1)
        hk (by rw [distList_length]; exact hlast) hklt

lemma card_filter_lt_orderedDist_le {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {p : ℕ} (hp : p < numPairs N) :
    ((upperPairs N).filter fun e ↦ ‖x e.1 - x e.2‖ < orderedDist x p).card ≤ p := by
  let m : Multiset ℝ := (upperPairs N).val.map fun e ↦ ‖x e.1 - x e.2‖
  have hperm : ((distList x) : Multiset ℝ) = m := Multiset.sort_eq _ _
  have hcount : ((upperPairs N).filter fun e ↦ ‖x e.1 - x e.2‖ < orderedDist x p).card =
      (distList x).countP (fun r ↦ decide (r < orderedDist x p)) := by
    have h1 : ((upperPairs N).filter fun e ↦ ‖x e.1 - x e.2‖ < orderedDist x p).card =
        (m.filter fun r ↦ r < orderedDist x p).card := by
      rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1, ← hperm, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  rw [hcount]
  have hsplit := List.take_append_drop p (distList x)
  have hlen_le : p ≤ (distList x).length := by rw [distList_length]; exact hp.le
  have hdrop_zero : ((distList x).drop p).countP (fun r ↦ decide (r < orderedDist x p)) = 0 := by
    rw [List.countP_eq_zero]
    intro r hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
    rw [List.getElem_drop, decide_eq_true_eq, not_lt, orderedDist_eq_getElem x hp]
    rcases k with _ | k
    · simp
    · exact List.pairwise_iff_getElem.1 (distList_pairwise_le x) p (p + (k + 1))
        (by rw [distList_length]; exact hp)
        (by rw [List.length_drop] at hk; omega) (by omega)
  calc (distList x).countP (fun r ↦ decide (r < orderedDist x p))
      = ((distList x).take p ++ (distList x).drop p).countP
          (fun r ↦ decide (r < orderedDist x p)) := by rw [hsplit]
    _ = ((distList x).take p).countP (fun r ↦ decide (r < orderedDist x p)) +
          ((distList x).drop p).countP (fun r ↦ decide (r < orderedDist x p)) :=
          List.countP_append
    _ = ((distList x).take p).countP (fun r ↦ decide (r < orderedDist x p)) := by
          rw [hdrop_zero, add_zero]
    _ ≤ ((distList x).take p).length := List.countP_le_length
    _ = p := List.length_take_of_le hlen_le

lemma orderedDist_le_card_filter_le {N d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    {p : ℕ} (hp : p < numPairs N) :
    p + 1 ≤ ((upperPairs N).filter fun e ↦ ‖x e.1 - x e.2‖ ≤ orderedDist x p).card := by
  let m : Multiset ℝ := (upperPairs N).val.map fun e ↦ ‖x e.1 - x e.2‖
  have hperm : ((distList x) : Multiset ℝ) = m := Multiset.sort_eq _ _
  have hcount : ((upperPairs N).filter fun e ↦ ‖x e.1 - x e.2‖ ≤ orderedDist x p).card =
      (distList x).countP (fun r ↦ decide (r ≤ orderedDist x p)) := by
    have h1 : ((upperPairs N).filter fun e ↦ ‖x e.1 - x e.2‖ ≤ orderedDist x p).card =
        (m.filter fun r ↦ r ≤ orderedDist x p).card := by
      rw [Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
    rw [h1, ← hperm, Multiset.filter_coe, Multiset.coe_card, List.countP_eq_length_filter]
  rw [hcount]
  have hsplit := List.take_append_drop (p + 1) (distList x)
  have hlen_le : p + 1 ≤ (distList x).length := by rw [distList_length]; exact hp
  have htake_all :
      ((distList x).take (p + 1)).countP (fun r ↦ decide (r ≤ orderedDist x p)) = p + 1 := by
    have hlen_take : ((distList x).take (p + 1)).length = p + 1 := List.length_take_of_le hlen_le
    have hcp : ((distList x).take (p + 1)).countP (fun r ↦ decide (r ≤ orderedDist x p)) =
        ((distList x).take (p + 1)).length := by
      refine List.countP_eq_length.2 ?_
      intro r hr
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
      rw [List.getElem_take, decide_eq_true_eq, orderedDist_eq_getElem x hp]
      rw [hlen_take] at hk
      have hk_le : k ≤ p := Nat.lt_succ_iff.1 hk
      rcases eq_or_lt_of_le hk_le with hkp | hklt
      · simp_rw [hkp]; exact le_rfl
      · exact List.pairwise_iff_getElem.1 (distList_pairwise_le x) k p
          (by rw [distList_length]; exact hk_le.trans_lt hp)
          (by rw [distList_length]; exact hp) hklt
    exact hcp.trans hlen_take
  calc p + 1 = ((distList x).take (p + 1)).countP (fun r ↦ decide (r ≤ orderedDist x p)) :=
        htake_all.symm
    _ ≤ ((distList x).take (p + 1)).countP (fun r ↦ decide (r ≤ orderedDist x p)) +
          ((distList x).drop (p + 1)).countP (fun r ↦ decide (r ≤ orderedDist x p)) :=
        Nat.le_add_right _ _
    _ = ((distList x).take (p + 1) ++ (distList x).drop (p + 1)).countP
          (fun r ↦ decide (r ≤ orderedDist x p)) := List.countP_append.symm
    _ = (distList x).countP (fun r ↦ decide (r ≤ orderedDist x p)) := by rw [hsplit]

/-- Continuity of the `q`-th ordered pairwise distance `x ↦ orderedDist x q`. -/
lemma continuous_orderedDist {N d : ℕ} (q : ℕ) :
    Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ orderedDist x q) := by
  by_cases hq : q < numPairs N
  · have hcard : q + 1 ≤ (upperPairs N).card := by rw [card_upperPairs]; exact hq
    let ℱ : Finset (Finset (Fin N × Fin N)) := (upperPairs N).powersetCard (q + 1)
    have hℱ_ne : ℱ.Nonempty := Finset.powersetCard_nonempty.2 hcard
    let subNe : ∀ S : Finset (Fin N × Fin N), S ∈ ℱ → S.Nonempty := fun S hS ↦
      Finset.card_pos.1 (by rw [(Finset.mem_powersetCard.1 hS).2]; exact Nat.succ_pos q)
    let g : Finset (Fin N × Fin N) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun S x ↦
      if hS : S.Nonempty then S.sup' hS (fun p ↦ ‖x p.1 - x p.2‖) else 0
    have hminimax : ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
        orderedDist x q = ℱ.inf' hℱ_ne (fun S ↦ g S x) := fun x ↦ by
      refine le_antisymm ?_ ?_
      · rw [Finset.le_inf'_iff]
        intro S hS
        have hS_ne : S.Nonempty := subNe S hS
        simp only [g, hS_ne, ↓reduceDIte]
        by_contra! hlt
        have hsub : S ⊆ (upperPairs N).filter (fun e ↦ ‖x e.1 - x e.2‖ < orderedDist x q) := by
          intro e he
          rw [Finset.mem_filter]
          exact ⟨(Finset.mem_powersetCard.1 hS).1 he,
            (Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖x p.1 - x p.2‖) he).trans_lt hlt⟩
        have hle1 : S.card ≤
            ((upperPairs N).filter (fun e ↦ ‖x e.1 - x e.2‖ < orderedDist x q)).card :=
          Finset.card_le_card hsub
        have hle2 := card_filter_lt_orderedDist_le x hq
        have hScard := (Finset.mem_powersetCard.1 hS).2
        omega
      · have hle_card := orderedDist_le_card_filter_le x hq
        obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle_card
        have hS_mem : S ∈ ℱ := Finset.mem_powersetCard.2
          ⟨fun e he ↦ (Finset.mem_filter.1 (hS_sub he)).1, hS_card⟩
        have hS_ne : S.Nonempty := subNe S hS_mem
        calc ℱ.inf' hℱ_ne (fun T ↦ g T x)
            ≤ g S x := Finset.inf'_le (fun T ↦ g T x) hS_mem
          _ = S.sup' hS_ne (fun p ↦ ‖x p.1 - x p.2‖) := by simp only [g, hS_ne, ↓reduceDIte]
          _ ≤ orderedDist x q := by
              rw [Finset.sup'_le_iff]
              intro e he
              exact (Finset.mem_filter.1 (hS_sub he)).2
    have hfun : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ orderedDist x q) =
        fun x ↦ ℱ.inf' hℱ_ne (fun S ↦ g S x) := funext hminimax
    rw [hfun]
    refine continuous_finset_inf'_fun ℱ hℱ_ne g fun S hS ↦ ?_
    have hS_ne : S.Nonempty := subNe S hS
    have hgS : g S = fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦
        S.sup' hS_ne (fun p ↦ ‖x p.1 - x p.2‖) := by
      ext x; simp only [g, hS_ne, ↓reduceDIte]
    rw [hgS]
    exact continuous_finset_sup'_fun S hS_ne _ fun p _ ↦
      (((continuous_apply p.1).sub (continuous_apply p.2)).norm)
  · have hfn : (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ orderedDist x q) = fun _ ↦ 0 := by
      ext x
      rw [orderedDist_def, getElem?_neg (distList x) q (by rw [distList_length]; omega)]
      simp
    rw [hfn]; exact continuous_const

/-- The threshold constant `Λ` defined in `\eqref{B-7}` (Section 5, line 838) for the SIR-flock
system (with `m_r = ε_r`, `M_a = 1 + ε_a`, `M_r = 1 + ε_r`). -/
noncomputable def lambdaConst {N d : ℕ} (P : FlockInteraction N)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let Q : ℝ := numPairs N
  (1 / 2 : ℝ) ^ Q * (max (minDist x₀) 1) ^ Q *
    (max ((P.ε_r / (2 * P.Ma)) ^ (1 / (P.β - P.α))) 1) ^ Q *
    (P.ε_r / (2 * N * (P.Ma + P.Mr))) ^ (Q / (P.β - 1))

/-- Definitional unfolding of `lambdaConst`. -/
lemma lambdaConst_def {N d : ℕ} (P : FlockInteraction N)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) :
    lambdaConst P x₀ =
      (1 / 2 : ℝ) ^ (numPairs N : ℝ) * (max (minDist x₀) 1) ^ (numPairs N : ℝ) *
        (max ((P.ε_r / (2 * P.Ma)) ^ (1 / (P.β - P.α))) 1) ^ (numPairs N : ℝ) *
        (P.ε_r / (2 * N * (P.Ma + P.Mr))) ^ ((numPairs N : ℝ) / (P.β - 1)) := by
  rfl

lemma lambdaConst_pos {N d : ℕ} (P : FlockInteraction N)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) : 0 < lambdaConst P x₀ := by
  rw [lambdaConst_def]
  have h1 : 0 < (1 / 2 : ℝ) ^ (numPairs N : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : 0 < (max (minDist x₀) 1) ^ (numPairs N : ℝ) :=
    Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _
  have h3 : 0 < (max ((P.ε_r / (2 * P.Ma)) ^ (1 / (P.β - P.α))) 1) ^ (numPairs N : ℝ) :=
    Real.rpow_pos_of_pos (lt_max_of_lt_right one_pos) _
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two P.hN)
  have hMa : 0 < P.Ma := P.Ma_pos
  have hMr : 0 < P.Mr := P.Mr_pos
  have hbase : 0 < P.ε_r / (2 * N * (P.Ma + P.Mr)) :=
    div_pos P.hε_r (mul_pos (mul_pos two_pos hN_pos) (add_pos hMa hMr))
  have h4 : 0 < (P.ε_r / (2 * N * (P.Ma + P.Mr))) ^ ((numPairs N : ℝ) / (P.β - 1)) :=
    Real.rpow_pos_of_pos hbase _
  positivity

end Papers.arxiv_2110_15539
