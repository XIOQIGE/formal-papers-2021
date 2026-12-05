/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuke Zhang, Huiqiu Lin, "Perfect matching
   and distance spectral radius in graphs and bipartite graphs", arXiv:2101.04324,
   https://arxiv.org/abs/2101.04324. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2101_04324.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quotient Characteristic Polynomials and Spectral Comparisons (`arXiv:2101.04324v1`)

This module establishes the perfect-matching obstructions, quotient characteristic polynomials,
Wiener index formula, and distance spectral radius comparisons for the general-graph extremal
families in Zhang and Lin (`arXiv:2101.04324v1`):

1. Perfect-matching obstructions and non-isomorphism for $S_{n, n/2 - 1}$ and $G^*(n)$.
2. Exact distance spectral radius $\lambda_1(D(S_{n, n/2 - 1})) =
   \frac{3n - 4 + \sqrt{5n^2 + 8n}}{4}$ for even $n \ge 4$.
3. Unified three-part equitable partition for $K_s \vee (K_m \cup p K_1)$, quotient cubics
   `tildePoly` and `generalExtremalPoly`, $2W(G^*(n)) = n^2 + 3n - 10$, and
   $\lambda_1(D(G^*(n))) \ge n + 1$ for $n \ge 5$.
4. Spectral comparisons (Claims 3–5) and the $n = 10$ counterexample $G^*(10)$.

## Main declarations

- `Papers.arxiv_2101_04324.not_hasPerfectMatching_splitStarGraph_half_sub_one`,
  `Papers.arxiv_2101_04324.not_hasPerfectMatching_generalExtremalGraph`,
  `Papers.arxiv_2101_04324.not_nonempty_iso_generalExtremalGraph_ten_splitStarGraph_ten`,
  `Papers.arxiv_2101_04324.distanceSpecRadius_splitStarGraph_half_sub_one`,
  `Papers.arxiv_2101_04324.tildePoly`, `Papers.arxiv_2101_04324.isGreatest_isRoot_tildePoly`,
  `Papers.arxiv_2101_04324.generalExtremalPoly`,
  `Papers.arxiv_2101_04324.isGreatest_isRoot_generalExtremalPoly`,
  `Papers.arxiv_2101_04324.two_mul_wienerIndex_generalExtremalGraph`,
  `Papers.arxiv_2101_04324.add_one_le_distanceSpecRadius_generalExtremalGraph`,
  `Papers.arxiv_2101_04324.claim_pm_three_lt_of_two_le`,
  `Papers.arxiv_2101_04324.claim_pm_three`, `Papers.arxiv_2101_04324.claim_pm_four`,
  `Papers.arxiv_2101_04324.claim_pm_four_twelve`,
  `Papers.arxiv_2101_04324.distanceSpecRadius_splitStarGraph_four_one`,
  `Papers.arxiv_2101_04324.distanceSpecRadius_generalExtremalGraph_four`,
  `Papers.arxiv_2101_04324.claim_pm_five_lt`,
  `Papers.arxiv_2101_04324.claim_pm_five_repaired`,
  `Papers.arxiv_2101_04324.counterexample_theorem_pm_ten`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.04324v1`), Section 1
(lines 133–162) and Section 2 (lines 350–407, Claims 3–5 in the proof of Theorem 1.1 ``).

## Formalization notes

In `main.tex` line 388 (`arXiv:2101.04324v1`), $\lambda_1(D(S_{n, n/2 - 1}))$ is written with
$\sqrt{n^2 + 24n - 16}$; the exact root of the $2 \times 2$ quotient matrix is
$\frac{3n - 4 + \sqrt{5n^2 + 8n}}{4}$. At $n = 10$ this gives $\lambda_1(D(G^*(10))) <
\lambda_1(D(S_{10,4}))$, shifting the crossover to $4 \le n \le 8$ versus $n \ge 10$. See
`Papers/arxiv_2101_04324/README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix Polynomial
open SimpleGraph

namespace Papers.arxiv_2101_04324

/-! ### 1. Non-Existence of Perfect Matchings and Non-Isomorphism -/

/-- For every even integer $n \ge 4$, the split graph $S_{n, n/2 - 1}$ has no perfect matching. -/
theorem not_hasPerfectMatching_splitStarGraph_half_sub_one {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    ¬ ∃ M : (splitStarGraph n (n / 2 - 1)).Subgraph, M.IsPerfectMatching := by
  intro ⟨M, hM⟩
  let k := n / 2 - 1
  let S : Finset (Fin k ⊕ Fin (n - k)) := Finset.univ.image Sum.inl
  have hle : (splitStarGraph n k).oddComponentCount S ≤ S.card :=
    SimpleGraph.oddComponentCount_le_of_isPerfectMatching hM S
  have hScard : S.card = k := (Finset.card_image_of_injective _ Sum.inl_injective).trans (by simp)
  have hsub : ∀ j : Fin (n - k), ({Sum.inr j} : Finset (Fin k ⊕ Fin (n - k))) ∈
      ((splitStarGraph n k).vertexCompsOn (Finset.univ \ S)).filter (fun K ↦ Odd K.card) := by
    intro j
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩
    have hj_mem : Sum.inr j ∈ (Finset.univ : Finset (Fin k ⊕ Fin (n - k))) \ S := by simp [S]
    have heq : (splitStarGraph n k).reachComp (Finset.univ \ S) (Sum.inr j) = {Sum.inr j} := by
      ext x; simp only [SimpleGraph.mem_reachComp_iff, Finset.mem_singleton]
      refine ⟨fun ⟨_, _, ⟨p⟩⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨hj_mem, hj_mem, .refl _⟩⟩
      cases p with
      | nil => rfl
      | @cons a b c hab _ =>
        exfalso
        have hadj : (splitStarGraph n k).Adj (Sum.inr j) b.1 := hab
        rcases b with ⟨i | j', hb2⟩
        · exact (Finset.mem_sdiff.mp hb2).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        · simp at hadj
    exact SimpleGraph.mem_vertexCompsOn_iff.mpr ⟨Sum.inr j, hj_mem, heq⟩
  have hodd_ge : n - k ≤ (splitStarGraph n k).oddComponentCount S := by
    rw [SimpleGraph.oddComponentCount_def]
    have himg : (Finset.univ.image fun j : Fin (n - k) ↦
        ({Sum.inr j} : Finset (Fin k ⊕ Fin (n - k)))) ⊆
        ((splitStarGraph n k).vertexCompsOn (Finset.univ \ S)).filter (fun K ↦ Odd K.card) := by
      intro K hK; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hK; exact hsub j
    have hcard := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by simpa using Finset.singleton_inj.mp h,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hk_def : k = n / 2 - 1 := rfl
  obtain ⟨m, hm⟩ := heven; omega

/-- For every even integer $n \ge 4$, the graph $G^*(n) \cong K_1 \vee (K_{n-3} \cup 2K_1)$ has no
perfect matching. -/
theorem not_hasPerfectMatching_generalExtremalGraph {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    ¬ ∃ M : (generalExtremalGraph n).Subgraph, M.IsPerfectMatching := by
  intro ⟨M, hM⟩
  let S : Finset (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) := {.inl 0}
  have hle := SimpleGraph.oddComponentCount_le_of_isPerfectMatching hM S
  have hScard : S.card = 1 := Finset.card_singleton _
  let C₀ : Finset (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) :=
    Finset.univ.image fun i : Fin (n - 3) ↦ .inr (.inl i)
  let C₁ : Finset (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) := {.inr (.inr 0)}
  let C₂ : Finset (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) := {.inr (.inr 1)}
  have hC₀_odd : Odd C₀.card := by
    have hC₀_card : C₀.card = n - 3 :=
      (Finset.card_image_of_injective _ fun _ _ h ↦ by injection h with h'; injection h').trans
        (by simp)
    obtain ⟨m, hm⟩ := heven; rw [hC₀_card]; exact ⟨m - 2, by omega⟩
  have hC₀_comp : (generalExtremalGraph n).reachComp (Finset.univ \ S)
      (.inr (.inl ⟨0, by omega⟩)) = C₀ := by
    ext x
    simp only [SimpleGraph.mem_reachComp_iff, C₀, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, ⟨p⟩⟩
      let U : Set (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) := ↑(Finset.univ \ S)
      have hinv : ∀ {a b : U}, ((generalExtremalGraph n).induce U).Walk a b →
          (∃ i, a.1 = Sum.inr (Sum.inl i)) → ∃ i, b.1 = Sum.inr (Sum.inl i) := by
        intro a b q; induction q with
        | nil => exact id
        | @cons u v w huv _ ih =>
          rintro ⟨i, hi⟩
          have hadj : (generalExtremalGraph n).Adj u.1 v.1 := huv; rw [hi] at hadj
          rcases v with ⟨k | (j | l), hv2⟩
          · fin_cases k; exact absurd (Finset.mem_singleton_self _) (Finset.mem_sdiff.mp hv2).2
          · exact ih ⟨j, rfl⟩
          · simp at hadj
      obtain ⟨i, hi⟩ := hinv p ⟨⟨0, by omega⟩, rfl⟩; exact ⟨i, hi.symm⟩
    · rintro ⟨i, rfl⟩; refine ⟨by simp [S], by simp [S], ?_⟩
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; exact Reachable.refl _
      · exact Adj.reachable (show (generalExtremalGraph n).Adj (.inr (.inl ⟨0, by omega⟩))
          (.inr (.inl i)) by simp [Ne.symm hi])
  have hisol : ∀ t : Fin 2, (generalExtremalGraph n).reachComp (Finset.univ \ S) (.inr (.inr t)) =
      {.inr (.inr t)} := fun t ↦ by
    ext x; simp only [SimpleGraph.mem_reachComp_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, ⟨p⟩⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨by simp [S], by simp [S], .refl _⟩⟩
    cases p with
    | nil => rfl
    | @cons a b c hab _ =>
      exfalso; have hadj : (generalExtremalGraph n).Adj (.inr (.inr t)) b.1 := hab
      rcases b with ⟨k | (j | l), hb2⟩
      · fin_cases k; exact (Finset.mem_sdiff.mp hb2).2 (by simp [S])
      · simp at hadj
      · simp at hadj
  let odds := ((generalExtremalGraph n).vertexCompsOn (Finset.univ \ S)).filter fun K ↦ Odd K.card
  have hC₀_mem : C₀ ∈ odds := Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_vertexCompsOn_iff.mpr ⟨.inr (.inl ⟨0, by omega⟩), by simp [S], hC₀_comp⟩,
      hC₀_odd⟩
  have hC₁_mem : C₁ ∈ odds := Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_vertexCompsOn_iff.mpr ⟨.inr (.inr 0), by simp [S], hisol 0⟩, by simp [C₁]⟩
  have hC₂_mem : C₂ ∈ odds := Finset.mem_filter.mpr
    ⟨SimpleGraph.mem_vertexCompsOn_iff.mpr ⟨.inr (.inr 1), by simp [S], hisol 1⟩, by simp [C₂]⟩
  have h01 : C₀ ≠ C₁ := fun h ↦ by
    have : (.inr (.inr 0) : Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) ∈ C₀ :=
      h ▸ Finset.mem_singleton_self _; simp [C₀] at this
  have h02 : C₀ ≠ C₂ := fun h ↦ by
    have : (.inr (.inr 1) : Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) ∈ C₀ :=
      h ▸ Finset.mem_singleton_self _; simp [C₀] at this
  have h12 : C₁ ≠ C₂ := fun h ↦ by
    have : (.inr (.inr 1) : Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) ∈ C₁ :=
      h ▸ Finset.mem_singleton_self _; simp [C₁] at this
  have h3_le : 3 ≤ (generalExtremalGraph n).oddComponentCount S := by
    rw [SimpleGraph.oddComponentCount_def]
    have hsub3 : ({C₀, C₁, C₂} : Finset _) ⊆ odds := by
      intro K hK; simp only [Finset.mem_insert, Finset.mem_singleton] at hK
      rcases hK with rfl | rfl | rfl <;> assumption
    exact (show ({C₀, C₁, C₂} : Finset _).card = 3 by simp [h01, h02, h12]).symm.le.trans
      (Finset.card_le_card hsub3)
  omega

/-- At $n = 10$, $G^*(10)$ is not isomorphic to $S_{10,4}$: $G^*(10)$ has a vertex of degree $1$,
whereas every vertex of $S_{10,4}$ has degree at least $4$. -/
theorem not_nonempty_iso_generalExtremalGraph_ten_splitStarGraph_ten :
    ¬ Nonempty (generalExtremalGraph 10 ≃g splitStarGraph 10 4) := by
  classical
  rintro ⟨e⟩
  let v₀ : Fin 1 ⊕ (Fin (10 - 3) ⊕ Fin 2) := .inr (.inr 0)
  have hdeg1 : (generalExtremalGraph 10).degree v₀ = 1 := by
    have hneigh : (generalExtremalGraph 10).neighborFinset v₀ = {.inl 0} := by
      ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, v₀]
      rcases x with i | (j | k) <;> [fin_cases i; skip; skip] <;> simp
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hneigh, Finset.card_singleton]
  have hdeg_ge4 : 4 ≤ (splitStarGraph 10 4).degree (e v₀) := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    rcases e v₀ with i | j
    · have hsub : (Finset.univ.image (Sum.inr : Fin (10 - 4) → Fin 4 ⊕ Fin (10 - 4))) ⊆
          (splitStarGraph 10 4).neighborFinset (.inl i) := fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (splitStarGraph_adj_inl_inr i k)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inr_injective] at hcard
      simpa using le_trans (by decide : 4 ≤ 6) hcard
    · have hsub : (Finset.univ.image (Sum.inl : Fin 4 → Fin 4 ⊕ Fin (10 - 4))) ⊆
          (splitStarGraph 10 4).neighborFinset (.inr j) := fun x hx ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (splitStarGraph_adj_inr_inl j k)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ Sum.inl_injective] at hcard; simpa using hcard
  have hdeg_eq := e.degree_eq v₀; omega

/-! ### 2. Exact Distance Spectral Radius of $S_{n, n/2 - 1}$ -/

private lemma sum_fin_ite_eq {m : ℕ} (hm : 1 ≤ m) (x₀ : Fin m) (c : ℝ) :
    (∑ x : Fin m, if x₀ = x then (0 : ℝ) else c) = c * ((m : ℝ) - 1) := by
  have h1 : ∀ x : Fin m, (if x₀ = x then (0 : ℝ) else c) = if x = x₀ then 0 else c := fun x ↦ by
    by_cases h : x = x₀
    · subst h; simp
    · simp [h, Ne.symm h]
  simp_rw [h1]; rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, Finset.sum_const, zero_add, nsmul_eq_mul]
  have hsub : (Finset.univ.filter fun x : Fin m ↦ ¬ x = x₀) = Finset.univ.erase x₀ := by
    ext x; simp
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hm, Nat.cast_one]; ring

private def splitStarPart (n k : ℕ) (u : Fin k ⊕ Fin (n - k)) : Fin 2 :=
  match u with | .inl _ => 0 | .inr _ => 1

private noncomputable def splitStarQuotient (n k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![(k : ℝ) - 1, (n : ℝ) - (k : ℝ)], ![(k : ℝ), 2 * ((n : ℝ) - (k : ℝ) - 1)]]

private lemma splitStarGraph_dist_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (u v : Fin k ⊕ Fin (n - k)) :
    (splitStarGraph n k).dist u v =
      match u, v with
      | .inl a, .inl b => if a = b then 0 else 1
      | .inl _, .inr _ => 1 | .inr _, .inl _ => 1
      | .inr a, .inr b => if a = b then 0 else 2 := by
  have hconn := connected_splitStarGraph hk hkn
  rcases u with a | a <;> rcases v with b | b
  · by_cases hab : a = b
    · subst hab; simp
    · have hadj : (splitStarGraph n k).Adj (.inl a) (.inl b) := by simp [hab]
      simp [hab, dist_eq_one_iff_adj.mpr hadj]
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      have hne : (.inr a : Fin k ⊕ Fin (n - k)) ≠ .inr b := by simp [hab]
      have hgt1 := hconn.one_lt_dist_of_ne_of_not_adj hne (by simp)
      let hw : (splitStarGraph n k).Walk (.inr a) (.inr b) :=
        Walk.cons (by simp : (splitStarGraph n k).Adj (.inr a) (.inl ⟨0, by omega⟩))
          (Walk.cons (by simp) Walk.nil)
      have hle2 : (splitStarGraph n k).dist (.inr a) (.inr b) ≤ 2 := by
        simpa [hw] using SimpleGraph.dist_le hw
      omega

private lemma isEquitablePartition_splitStarGraph {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Matrix.IsEquitablePartition (splitStarPart n k) (splitStarQuotient n k)
      ((splitStarGraph n k).distanceMatrix ℝ) := by
  intro u b; rw [Finset.sum_filter, Fintype.sum_sum_type]
  have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  rcases u with a | a <;> rcases hb with rfl | rfl <;> dsimp only [splitStarPart, splitStarQuotient]
  · simp only [↓reduceIte, Fin.isValue, one_ne_zero, Finset.sum_const_zero, add_zero,
      distanceMatrix_apply, splitStarGraph_dist_eq hk hkn, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, sum_fin_ite_eq hk a 1, Matrix.cons_val_zero]; ring
  · simp only [↓reduceIte, Fin.isValue, zero_ne_one, Finset.sum_const_zero, zero_add,
      distanceMatrix_apply, splitStarGraph_dist_eq hk hkn, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hkn.le,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · simp only [↓reduceIte, Fin.isValue, one_ne_zero, Finset.sum_const_zero, add_zero,
      distanceMatrix_apply, splitStarGraph_dist_eq hk hkn, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; ring
  · simp only [↓reduceIte, Fin.isValue, zero_ne_one, Finset.sum_const_zero, zero_add,
      distanceMatrix_apply, splitStarGraph_dist_eq hk hkn, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_ofNat, sum_fin_ite_eq (by omega : 1 ≤ n - k) a 2, Nat.cast_sub hkn.le,
      Matrix.cons_val_one, Matrix.cons_val_zero]

/-- Exact distance spectral radius of $S_{n, n/2 - 1}$ for every even integer $n \ge 4$:
$\lambda_1(D(S_{n, n/2 - 1})) = \frac{3n - 4 + \sqrt{5n^2 + 8n}}{4}$. -/
theorem distanceSpecRadius_splitStarGraph_half_sub_one {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    (splitStarGraph n (n / 2 - 1)).distanceSpecRadius =
      (3 * (n : ℝ) - 4 + Real.sqrt (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ))) / 4 := by
  let k := n / 2 - 1
  have hk : 1 ≤ k := by omega
  have hkn : k < n := by omega
  have : Nonempty (Fin k ⊕ Fin (n - k)) := ⟨.inl ⟨0, by omega⟩⟩
  have hsurj : Function.Surjective (splitStarPart n k) := fun b ↦ by
    fin_cases b <;> [exact ⟨.inl ⟨0, by omega⟩, rfl⟩; exact ⟨.inr ⟨0, by omega⟩, rfl⟩]
  have hgreat := (splitStarGraph n k).isGreatest_isRoot_charpoly_distanceSpecRadius
    hsurj (isEquitablePartition_splitStarGraph hk hkn)
  have hchar : (splitStarQuotient n k).charpoly =
      Polynomial.X ^ 2 - Polynomial.C ((3 * (n : ℝ) - 4) / 2) * Polynomial.X +
        Polynomial.C (((n : ℝ) ^ 2 - 8 * (n : ℝ) + 4) / 4) := by
    rw [Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
    dsimp only [splitStarQuotient, Matrix.cons_val_zero, Matrix.cons_val_one]
    obtain ⟨m, rfl⟩ := heven
    rw [show (k : ℝ) = (m : ℝ) - 1 by
      rw [show k = m - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]]; push_cast
    rw [show (3 * ((m : ℝ) + (m : ℝ)) - 4) / 2 = 3 * (m : ℝ) - 2 by ring,
      show (((m : ℝ) + (m : ℝ)) ^ 2 - 8 * ((m : ℝ) + (m : ℝ)) + 4) / 4 =
        (m : ℝ) ^ 2 - 4 * (m : ℝ) + 1 by ring]
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]; ring
  let s := Real.sqrt (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ))
  let r₁ : ℝ := (3 * (n : ℝ) - 4 + s) / 4
  let r₂ : ℝ := (3 * (n : ℝ) - 4 - s) / 4
  have hs2 : s ^ 2 = 5 * (n : ℝ) ^ 2 + 8 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hfac : (splitStarQuotient n k).charpoly =
      (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) := by
    rw [hchar]
    have hprod : Polynomial.C r₁ * Polynomial.C r₂ =
        Polynomial.C (((n : ℝ) ^ 2 - 8 * (n : ℝ) + 4) / 4) := by
      rw [← map_mul]; congr 1; dsimp only [r₁, r₂]
      linarith [show ((3 * (n : ℝ) - 4 + s) / 4) * ((3 * (n : ℝ) - 4 - s) / 4) =
        ((3 * (n : ℝ) - 4) ^ 2 - s ^ 2) / 16 by ring]
    have hsum_r : Polynomial.C r₁ + Polynomial.C r₂ = Polynomial.C ((3 * (n : ℝ) - 4) / 2) := by
      rw [← map_add]; congr 1; dsimp only [r₁, r₂]; ring
    rw [← hsum_r, ← hprod]; ring
  have hr₁_root : (splitStarQuotient n k).charpoly.IsRoot r₁ := by
    rw [Polynomial.IsRoot.def, hfac, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul]
  have hroot : (splitStarQuotient n k).charpoly.IsRoot
      (splitStarGraph n k).distanceSpecRadius := hgreat.1
  rw [Polynomial.IsRoot.def, hfac, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
    sub_eq_zero, sub_eq_zero] at hroot
  refine le_antisymm ?_ (hgreat.2 hr₁_root)
  rcases hroot with h1 | h2
  · exact h1.le
  · rw [h2]; dsimp only [r₁, r₂]; linarith [Real.sqrt_nonneg (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ))]

/-! ### 3. Unified Three-Part Equitable Partition and Quotient Polynomials -/

private def splitCliqueSumPart (s m p : ℕ) (u : Fin s ⊕ (Fin m ⊕ Fin p)) : Fin 3 :=
  match u with | .inr (.inl _) => 0 | .inl _ => 1 | .inr (.inr _) => 2

private noncomputable def splitCliqueSumQuotient (s m p : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![(m : ℝ) - 1, (s : ℝ), 2 * (p : ℝ)],
    ![(m : ℝ), (s : ℝ) - 1, (p : ℝ)],
    ![2 * (m : ℝ), (s : ℝ), 2 * ((p : ℝ) - 1)]]

private lemma splitCliqueSumGraph_dist_inr_inr_of_not_adj {s m p : ℕ} (hs : 1 ≤ s)
    {x y : Fin m ⊕ Fin p} (hne : x ≠ y)
    (hnadj : ¬ (splitCliqueSumGraph s m p).Adj (.inr x) (.inr y)) :
    (splitCliqueSumGraph s m p).dist (.inr x) (.inr y) = 2 := by
  have hconn := connected_splitCliqueSumGraph (s := s) (a := m) (b := p) hs
  have hne' : (.inr x : Fin s ⊕ (Fin m ⊕ Fin p)) ≠ .inr y := by simp [hne]
  have hgt1 := hconn.one_lt_dist_of_ne_of_not_adj hne' hnadj
  let hw : (splitCliqueSumGraph s m p).Walk (.inr x) (.inr y) :=
    Walk.cons (by simp : (splitCliqueSumGraph s m p).Adj (.inr x) (.inl ⟨0, by omega⟩))
      (Walk.cons (by simp) Walk.nil)
  have hle2 : (splitCliqueSumGraph s m p).dist (.inr x) (.inr y) ≤ 2 := by
    simpa [hw] using SimpleGraph.dist_le hw
  omega

private lemma splitCliqueSumGraph_dist_eq {s m p : ℕ} (hs : 1 ≤ s)
    (u v : Fin s ⊕ (Fin m ⊕ Fin p)) :
    (splitCliqueSumGraph s m p).dist u v =
      match u, v with
      | .inl a, .inl b => if a = b then 0 else 1
      | .inl _, .inr _ => 1 | .inr _, .inl _ => 1
      | .inr (.inl a), .inr (.inl b) => if a = b then 0 else 1
      | .inr (.inl _), .inr (.inr _) => 2 | .inr (.inr _), .inr (.inl _) => 2
      | .inr (.inr a), .inr (.inr b) => if a = b then 0 else 2 := by
  rcases u with a | (a | a) <;> rcases v with b | (b | b)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]; exact dist_eq_one_iff_adj.mpr (by simp [hab])
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]; exact dist_eq_one_iff_adj.mpr (by simp [hab])
  · exact splitCliqueSumGraph_dist_inr_inr_of_not_adj hs (by simp) (by simp)
  · exact dist_eq_one_iff_adj.mpr (by simp)
  · exact splitCliqueSumGraph_dist_inr_inr_of_not_adj hs (by simp) (by simp)
  · by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, ↓reduceIte]
      exact splitCliqueSumGraph_dist_inr_inr_of_not_adj hs (by simp [hab]) (by simp)

private lemma isEquitablePartition_splitCliqueSumGraph {s m p : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    Matrix.IsEquitablePartition (splitCliqueSumPart s m p) (splitCliqueSumQuotient s m p)
      ((splitCliqueSumGraph s m p).distanceMatrix ℝ) := by
  intro u b; rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases u with i | (i | i) <;> rcases hb with rfl | rfl | rfl <;>
    dsimp only [splitCliqueSumPart, splitCliqueSumQuotient]
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, add_zero,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, sum_fin_ite_eq hs i 1, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, sum_fin_ite_eq hm i 1, Matrix.cons_val_zero]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, add_zero,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_ofNat, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add, add_zero,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_ofNat, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, add_zero,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_one,
      Matrix.cons_val_zero]; ring
  · simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, Finset.sum_const_zero, zero_add,
      distanceMatrix_apply, splitCliqueSumGraph_dist_eq hs, Nat.cast_ite, Nat.cast_zero,
      Nat.cast_ofNat, sum_fin_ite_eq hp i 2]
    rw [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]

private lemma isGreatest_isRoot_charpoly_splitCliqueSumQuotient {s m p : ℕ}
    (hs : 1 ≤ s) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    IsGreatest {μ : ℝ | (splitCliqueSumQuotient s m p).charpoly.IsRoot μ}
      (splitCliqueSumGraph s m p).distanceSpecRadius := by
  have : Nonempty (Fin s ⊕ (Fin m ⊕ Fin p)) := ⟨.inl ⟨0, by omega⟩⟩
  have hsurj : Function.Surjective (splitCliqueSumPart s m p) := fun b ↦ by
    fin_cases b
    · exact ⟨.inr (.inl ⟨0, by omega⟩), rfl⟩
    · exact ⟨.inl ⟨0, by omega⟩, rfl⟩
    · exact ⟨.inr (.inr ⟨0, by omega⟩), rfl⟩
  exact (splitCliqueSumGraph s m p).isGreatest_isRoot_charpoly_distanceSpecRadius
    hsurj (isEquitablePartition_splitCliqueSumGraph hs hm hp)

/-- The monic cubic quotient polynomial of $\widetilde{G}(n, s) \cong K_s \vee (K_{n - 2s - 1}
\cup (s + 1)K_1)$. -/
noncomputable def tildePoly (n s : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C ((s : ℝ) + (n : ℝ) - 3) * Polynomial.X ^ 2 -
    Polynomial.C (2 * (s : ℝ) * (n : ℝ) - 5 * (s : ℝ) ^ 2 + 5 * (n : ℝ) -
      6 * (s : ℝ) - 6) * Polynomial.X +
    Polynomial.C ((n : ℝ) * (s : ℝ) ^ 2 - 2 * (s : ℝ) ^ 3 - (s : ℝ) * (n : ℝ) +
      2 * (s : ℝ) ^ 2 - 4 * (n : ℝ) + 6 * (s : ℝ) + 4)

/-- Definitional expansion of `tildePoly`. -/
theorem tildePoly_def (n s : ℕ) :
    tildePoly n s =
      Polynomial.X ^ 3 - Polynomial.C ((s : ℝ) + (n : ℝ) - 3) * Polynomial.X ^ 2 -
        Polynomial.C (2 * (s : ℝ) * (n : ℝ) - 5 * (s : ℝ) ^ 2 + 5 * (n : ℝ) -
          6 * (s : ℝ) - 6) * Polynomial.X +
        Polynomial.C ((n : ℝ) * (s : ℝ) ^ 2 - 2 * (s : ℝ) ^ 3 - (s : ℝ) * (n : ℝ) +
          2 * (s : ℝ) ^ 2 - 4 * (n : ℝ) + 6 * (s : ℝ) + 4) := by rfl

/-- For every $s \ge 1$ and $n \ge 2s + 2$, $\lambda_1(D(\widetilde{G}(n, s)))$ is the greatest
real root of `tildePoly n s`. -/
theorem isGreatest_isRoot_tildePoly {n s : ℕ} (hs : 1 ≤ s) (hn : 2 * s + 2 ≤ n) :
    IsGreatest {μ : ℝ | (tildePoly n s).IsRoot μ} (tildeGraph n s).distanceSpecRadius := by
  rw [tildeGraph_def]
  have hgreat := isGreatest_isRoot_charpoly_splitCliqueSumQuotient
    (s := s) (m := n - 2 * s - 1) (p := s + 1) hs (by omega) (by omega)
  have hm_cast : ((n - 2 * s - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (s : ℝ) - 1 := by
    rw [show n - 2 * s - 1 = n - (2 * s + 1) by omega, Nat.cast_sub (by omega : 2 * s + 1 ≤ n)]
    push_cast; ring
  have hchar : (splitCliqueSumQuotient s (n - 2 * s - 1) (s + 1)).charpoly = tildePoly n s := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    dsimp only [splitCliqueSumQuotient, tildePoly]; rw [hm_cast]; push_cast
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one]; ring
  rwa [hchar] at hgreat

/-- The monic cubic quotient polynomial $q_n(x) = x^3 - (n - 2)x^2 - (7n - 17)x - (4n - 10)$
whose greatest real root is $\lambda_1(D(G^*(n)))$. -/
noncomputable def generalExtremalPoly (n : ℕ) : Polynomial ℝ :=
  Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 2) * Polynomial.X ^ 2 -
    Polynomial.C (7 * (n : ℝ) - 17) * Polynomial.X - Polynomial.C (4 * (n : ℝ) - 10)

/-- Definitional expansion of `generalExtremalPoly`. -/
theorem generalExtremalPoly_def (n : ℕ) :
    generalExtremalPoly n =
      Polynomial.X ^ 3 - Polynomial.C ((n : ℝ) - 2) * Polynomial.X ^ 2 -
        Polynomial.C (7 * (n : ℝ) - 17) * Polynomial.X -
        Polynomial.C (4 * (n : ℝ) - 10) := by rfl

/-- For every $n \ge 4$, $\lambda_1(D(G^*(n)))$ is the greatest real root of
`generalExtremalPoly n`. -/
theorem isGreatest_isRoot_generalExtremalPoly {n : ℕ} (hn : 4 ≤ n) :
    IsGreatest {μ : ℝ | (generalExtremalPoly n).IsRoot μ}
      (generalExtremalGraph n).distanceSpecRadius := by
  rw [generalExtremalGraph_def]
  have hgreat := isGreatest_isRoot_charpoly_splitCliqueSumQuotient
    (s := 1) (m := n - 3) (p := 2) (by omega) (by omega) (by omega)
  have hm_cast : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
  have hchar : (splitCliqueSumQuotient 1 (n - 3) 2).charpoly = generalExtremalPoly n := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq]
    dsimp only [splitCliqueSumQuotient, generalExtremalPoly]; rw [hm_cast]; push_cast
    simp only [map_sub, map_mul, map_ofNat, map_one]; ring
  rwa [hchar] at hgreat

/-- Twice the Wiener index of $G^*(n)$ equals $n^2 + 3n - 10$ for every $n \ge 4$. -/
theorem two_mul_wienerIndex_generalExtremalGraph {n : ℕ} (hn : 4 ≤ n) :
    2 * (wienerIndex (generalExtremalGraph n) : ℝ) = (n : ℝ) ^ 2 + 3 * (n : ℝ) - 10 := by
  have hcast := congrArg (Nat.cast (R := ℝ))
    (two_mul_wienerIndex_eq_sum_dist (generalExtremalGraph n))
  push_cast at hcast
  rw [hcast, generalExtremalGraph_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ x : Fin 1, (∑ v : Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2),
      ((splitCliqueSumGraph 1 (n - 3) 2).dist (.inl x) v : ℝ)) = (n : ℝ) - 1 := fun x ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [splitCliqueSumGraph_dist_eq (by omega : 1 ≤ 1), Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, sum_fin_ite_eq (by omega : 1 ≤ 1) x 1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]
    ring
  have h2 : ∀ x : Fin (n - 3), (∑ v : Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2),
      ((splitCliqueSumGraph 1 (n - 3) 2).dist (.inr (.inl x)) v : ℝ)) = (n : ℝ) + 1 := fun x ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [splitCliqueSumGraph_dist_eq (by omega : 1 ≤ 1), Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sum_fin_ite_eq (by omega : 1 ≤ n - 3) x 1, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 3 ≤ n)]; ring
  have h3 : ∀ x : Fin 2, (∑ v : Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2),
      ((splitCliqueSumGraph 1 (n - 3) 2).dist (.inr (.inr x)) v : ℝ)) =
      2 * (n : ℝ) - 3 := fun x ↦ by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [splitCliqueSumGraph_dist_eq (by omega : 1 ≤ 1), Nat.cast_ite, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sum_fin_ite_eq (by omega : 1 ≤ 2) x 2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 3 ≤ n)]; ring
  simp only [h1, h2, h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_one, Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_ofNat]; ring

/-- For every $n \ge 5$, $\lambda_1(D(G^*(n))) \ge n + 1$. -/
theorem add_one_le_distanceSpecRadius_generalExtremalGraph {n : ℕ} (hn : 5 ≤ n) :
    (n : ℝ) + 1 ≤ (generalExtremalGraph n).distanceSpecRadius := by
  have : Nonempty (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) := ⟨.inl 0⟩
  have hray := two_mul_wienerIndex_div_card_le_distanceSpecRadius (generalExtremalGraph n)
  have hcard : (Fintype.card (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) : ℝ) = (n : ℝ) := by
    exact_mod_cast (show Fintype.card (Fin 1 ⊕ (Fin (n - 3) ⊕ Fin 2)) = n by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  rw [two_mul_wienerIndex_generalExtremalGraph (by omega), hcard] at hray
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith) |>.trans hray

/-! ### 4. Spectral Comparisons and the $n = 10$ Counterexample -/

private lemma generalExtremalPoly_mul_pow_three_sub {n : ℕ} (x y : ℝ) :
    y ^ 3 * (generalExtremalPoly n).eval x - x ^ 3 * (generalExtremalPoly n).eval y =
      (x - y) * (((n : ℝ) - 2) * x ^ 2 * y ^ 2 + (7 * (n : ℝ) - 17) * x * y * (x + y) +
        (4 * (n : ℝ) - 10) * (x ^ 2 + x * y + y ^ 2)) := by
  simp only [generalExtremalPoly, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; ring

private lemma generalExtremalPoly_quotient_pos {n : ℕ} (hn : 4 ≤ n) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) :
    0 < ((n : ℝ) - 2) * x ^ 2 * y ^ 2 + (7 * (n : ℝ) - 17) * x * y * (x + y) +
      (4 * (n : ℝ) - 10) * (x ^ 2 + x * y + y ^ 2) := by
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) - 2 := by linarith
  have h2 : 0 < 7 * (n : ℝ) - 17 := by linarith
  have h3 : 0 < 4 * (n : ℝ) - 10 := by linarith
  positivity

private lemma lt_distanceSpecRadius_generalExtremalGraph_of_eval_neg {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : 0 < x) (heval : (generalExtremalPoly n).eval x < 0) :
    x < (generalExtremalGraph n).distanceSpecRadius := by
  let θ := (generalExtremalGraph n).distanceSpecRadius
  have hθ_pos : 0 < θ := (connected_generalExtremalGraph n).distanceSpecRadius_pos
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hid := generalExtremalPoly_mul_pow_three_sub (n := n) x θ
  rw [(isGreatest_isRoot_generalExtremalPoly hn).1, mul_zero, sub_zero] at hid
  have hpos_fac := generalExtremalPoly_quotient_pos hn hx hθ_pos
  have hneg_lhs : θ ^ 3 * (generalExtremalPoly n).eval x < 0 :=
    mul_neg_of_pos_of_neg (by positivity) heval
  rw [hid] at hneg_lhs; nlinarith

private lemma distanceSpecRadius_generalExtremalGraph_lt_of_eval_pos {n : ℕ} (hn : 4 ≤ n)
    {x : ℝ} (hx : 0 < x) (heval : 0 < (generalExtremalPoly n).eval x) :
    (generalExtremalGraph n).distanceSpecRadius < x := by
  let θ := (generalExtremalGraph n).distanceSpecRadius
  have hθ_pos : 0 < θ := (connected_generalExtremalGraph n).distanceSpecRadius_pos
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  have hid := generalExtremalPoly_mul_pow_three_sub (n := n) x θ
  rw [(isGreatest_isRoot_generalExtremalPoly hn).1, mul_zero, sub_zero] at hid
  have hpos_fac := generalExtremalPoly_quotient_pos hn hx hθ_pos
  have hpos_lhs : 0 < θ ^ 3 * (generalExtremalPoly n).eval x := by positivity
  rw [hid] at hpos_lhs; nlinarith

/-- For $s \ge 2$ and $n \ge 2s + 4$, $\lambda_1(D(G^*(n))) < \lambda_1(D(\widetilde{G}(n, s)))$. -/
theorem claim_pm_three_lt_of_two_le {n s : ℕ} (hs : 2 ≤ s) (hn : 2 * s + 4 ≤ n) :
    (generalExtremalGraph n).distanceSpecRadius <
      (tildeGraph n s).distanceSpecRadius := by
  let θ := (generalExtremalGraph n).distanceSpecRadius
  have hθ_ge : (n : ℝ) + 1 ≤ θ :=
    add_one_le_distanceSpecRadius_generalExtremalGraph (by omega)
  have hθ_root : (generalExtremalPoly n).eval θ = 0 :=
    (isGreatest_isRoot_generalExtremalPoly (by omega)).1
  have hdiff : (tildePoly n s).eval θ - (generalExtremalPoly n).eval θ =
      ((s : ℝ) - 1) * (-θ ^ 2 + (-2 * (n : ℝ) + 5 * (s : ℝ) + 11) * θ +
        (s : ℝ) * (n : ℝ) - 2 * (s : ℝ) ^ 2 + 6) := by
    simp only [tildePoly, generalExtremalPoly, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; ring
  have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hn_ge : 2 * (s : ℝ) + 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hh1_neg : -θ ^ 2 + (-2 * (n : ℝ) + 5 * (s : ℝ) + 11) * θ +
      (s : ℝ) * (n : ℝ) - 2 * (s : ℝ) ^ 2 + 6 < 0 := by
    let u := θ - ((n : ℝ) + 1); let v := (n : ℝ) - (2 * (s : ℝ) + 4)
    rw [show -θ ^ 2 + (-2 * (n : ℝ) + 5 * (s : ℝ) + 11) * θ +
        (s : ℝ) * (n : ℝ) - 2 * (s : ℝ) ^ 2 + 6 =
        -(2 * (s : ℝ) ^ 2 + 5 * (s : ℝ) + 4) - 3 * v ^ 2 - (6 * (s : ℝ) + 17) * v -
          u ^ 2 - (3 * (s : ℝ) + 7 + 4 * v) * u by dsimp only [u, v]; ring]
    have hu : 0 ≤ u := by linarith
    have hv : 0 ≤ v := by linarith
    nlinarith [sq_nonneg u, sq_nonneg v, sq_nonneg (s : ℝ)]
  have heval_θ : (tildePoly n s).eval θ < 0 := by
    have := mul_neg_of_pos_of_neg (by linarith : 0 < (s : ℝ) - 1) hh1_neg; linarith
  let a := (s : ℝ) + (n : ℝ) - 3
  let b := 2 * (s : ℝ) * (n : ℝ) - 5 * (s : ℝ) ^ 2 + 5 * (n : ℝ) - 6 * (s : ℝ) - 6
  let c := (n : ℝ) * (s : ℝ) ^ 2 - 2 * (s : ℝ) ^ 3 - (s : ℝ) * (n : ℝ) +
    2 * (s : ℝ) ^ 2 - 4 * (n : ℝ) + 6 * (s : ℝ) + 4
  let M := θ + |a| + |b| + |c| + 1
  have hM_ge_θ : θ ≤ M := by dsimp only [M]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
  have hM1 : 1 ≤ M := by linarith
  have ha_le : a * M ^ 2 ≤ |a| * M ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self a) (sq_nonneg M)
  have hb_le : b * M ≤ |b| * M ^ 2 := (mul_le_mul_of_nonneg_right (le_abs_self b)
    (by linarith)).trans (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg b))
  have hc_le : -c ≤ |c| * M ^ 2 := (by simpa using neg_le_abs c : -c ≤ |c| * 1).trans
    (mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c))
  have hsum_le : (|a| + |b| + |c|) * M ^ 2 ≤ M ^ 3 := by
    have hM_dom : |a| + |b| + |c| ≤ M := by dsimp only [M]; linarith
    exact (mul_le_mul_of_nonneg_right hM_dom (sq_nonneg M)).trans_eq (by ring)
  have heval_M : 0 ≤ (tildePoly n s).eval M := by
    rw [show (tildePoly n s).eval M = M ^ 3 - a * M ^ 2 - b * M + c by
      simp only [tildePoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, a, b, c]]
    linarith
  obtain ⟨r, ⟨hr_ge, _⟩, hr_zero⟩ := intermediate_value_Icc hM_ge_θ
    (tildePoly n s).continuous.continuousOn ⟨heval_θ.le, heval_M⟩
  have hr_gt : θ < r := lt_of_le_of_ne hr_ge fun h ↦ heval_θ.ne (h ▸ hr_zero)
  exact hr_gt.trans_le ((isGreatest_isRoot_tildePoly (by omega) (by omega)).2
    (Polynomial.IsRoot.def.mpr hr_zero))

/-- For every $s \ge 1$ and $n \ge 2s + 4$,
$\lambda_1(D(G^*(n))) \le \lambda_1(D(\widetilde{G}(n, s)))$, with equality if and only if
$\widetilde{G}(n, s) \simeq_g G^*(n)$. -/
theorem claim_pm_three {n s : ℕ} (hs : 1 ≤ s) (hn : 2 * s + 4 ≤ n) :
    (generalExtremalGraph n).distanceSpecRadius ≤
      (tildeGraph n s).distanceSpecRadius ∧
    ((tildeGraph n s).distanceSpecRadius =
      (generalExtremalGraph n).distanceSpecRadius ↔
      Nonempty (tildeGraph n s ≃g generalExtremalGraph n)) := by
  by_cases hs1 : s = 1
  · subst hs1
    obtain ⟨e⟩ := tildeGraph_one_iso_generalExtremalGraph n
    exact ⟨e.distanceSpecRadius_eq.symm.le, ⟨fun _ ↦ ⟨e⟩, fun _ ↦ e.distanceSpecRadius_eq⟩⟩
  · have hlt := claim_pm_three_lt_of_two_le (by omega) hn
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne', fun ⟨e⟩ ↦
      absurd e.distanceSpecRadius_eq hlt.ne'⟩⟩

private lemma eval_generalExtremalPoly_splitStarRadius {n : ℕ} (heven : Even n) (hn : 4 ≤ n) :
    (generalExtremalPoly n).eval ((splitStarGraph n (n / 2 - 1)).distanceSpecRadius) =
      (((n : ℝ) - 4) / 8) *
        (2 * (n : ℝ) ^ 2 - 24 * (n : ℝ) + 12 +
          ((n : ℝ) - 8) * Real.sqrt (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ))) := by
  let r := (splitStarGraph n (n / 2 - 1)).distanceSpecRadius
  let sq := Real.sqrt (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ))
  have hr : r = (3 * (n : ℝ) - 4 + sq) / 4 :=
    distanceSpecRadius_splitStarGraph_half_sub_one heven hn
  have hsq : sq ^ 2 = 5 * (n : ℝ) ^ 2 + 8 * (n : ℝ) := Real.sq_sqrt (by positivity)
  have h4r : 4 * r - (3 * (n : ℝ) - 4) = sq := by linarith [hr]
  have hid : (generalExtremalPoly n).eval r =
      ((r + (n : ℝ) / 2) / 16) *
        ((4 * r - (3 * (n : ℝ) - 4)) ^ 2 - (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ))) +
      (((n : ℝ) - 4) / 8) *
        (4 * ((n : ℝ) - 8) * r - ((n : ℝ) ^ 2 - 4 * (n : ℝ) + 20)) := by
    simp only [generalExtremalPoly, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]; ring
  change (generalExtremalPoly n).eval r = _
  rw [hid, h4r, hsq, sub_self, mul_zero, zero_add, hr]; ring

private lemma splitStarGraph_half_sub_one_distanceSpecRadius_pos {n : ℕ}
    (heven : Even n) (hn : 4 ≤ n) :
    0 < (splitStarGraph n (n / 2 - 1)).distanceSpecRadius := by
  rw [distanceSpecRadius_splitStarGraph_half_sub_one heven hn]
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith [Real.sqrt_nonneg (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ))]

/-- For every even integer $n \ge 10$,
$\lambda_1(D(G^*(n))) < \lambda_1(D(S_{n, n/2 - 1}))$. -/
theorem claim_pm_four {n : ℕ} (heven : Even n) (hn : 10 ≤ n) :
    (generalExtremalGraph n).distanceSpecRadius <
      (splitStarGraph n (n / 2 - 1)).distanceSpecRadius := by
  refine distanceSpecRadius_generalExtremalGraph_lt_of_eval_pos (by omega)
    (splitStarGraph_half_sub_one_distanceSpecRadius_pos heven (by omega)) ?_
  rw [eval_generalExtremalPoly_splitStarRadius heven (by omega)]
  by_cases hn12 : 12 ≤ n
  · have hn12' : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
    have hquad : 0 < 2 * (n : ℝ) ^ 2 - 24 * (n : ℝ) + 12 := by nlinarith
    have hprod_nn : 0 ≤ ((n : ℝ) - 8) * Real.sqrt (5 * (n : ℝ) ^ 2 + 8 * (n : ℝ)) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact mul_pos (by linarith) (by linarith)
  · obtain ⟨m, hm⟩ := heven
    have hn_eq : n = 10 := by omega
    subst hn_eq; push_cast
    rw [show (((10 : ℝ) - 4) / 8) * (2 * (10 : ℝ) ^ 2 - 24 * (10 : ℝ) + 12 +
          ((10 : ℝ) - 8) * Real.sqrt (5 * (10 : ℝ) ^ 2 + 8 * (10 : ℝ))) =
        (3 / 2) * (Real.sqrt 580 - 14) by
      rw [show (5 : ℝ) * 10 ^ 2 + 8 * 10 = 580 by norm_num]; ring]
    linarith [Real.lt_sqrt_of_sq_lt (show (14 : ℝ) ^ 2 < 580 by norm_num)]

/-- For every even integer $n \ge 12$,
$\lambda_1(D(G^*(n))) < \lambda_1(D(S_{n, n/2 - 1}))$. -/
theorem claim_pm_four_twelve {n : ℕ} (heven : Even n) (hn : 12 ≤ n) :
    (generalExtremalGraph n).distanceSpecRadius <
      (splitStarGraph n (n / 2 - 1)).distanceSpecRadius :=
  claim_pm_four heven (by omega)

/-- For $n = 4$, $\lambda_1(D(S_{4,1})) = 2 + \sqrt{7}$. -/
theorem distanceSpecRadius_splitStarGraph_four_one :
    (splitStarGraph 4 1).distanceSpecRadius = 2 + Real.sqrt 7 := by
  have h := distanceSpecRadius_splitStarGraph_half_sub_one (n := 4) ⟨2, rfl⟩ (by decide)
  norm_num at h
  rw [h, show (112 : ℝ) = 4 ^ 2 * 7 by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  ring

/-- For $n = 4$, $\lambda_1(D(G^*(4))) = \lambda_1(D(S_{4,1})) = 2 + \sqrt{7}$. -/
theorem distanceSpecRadius_generalExtremalGraph_four :
    (generalExtremalGraph 4).distanceSpecRadius = 2 + Real.sqrt 7 := by
  obtain ⟨e⟩ := splitStarGraph_four_one_iso_generalExtremalGraph_four
  rw [← e.distanceSpecRadius_eq]
  exact distanceSpecRadius_splitStarGraph_four_one

/-- For even $n \in \{6, 8\}$, $\lambda_1(D(S_{n, n/2 - 1})) < \lambda_1(D(G^*(n)))$. -/
theorem claim_pm_five_lt {n : ℕ} (heven : Even n) (hn6 : 6 ≤ n) (hn8 : n ≤ 8) :
    (splitStarGraph n (n / 2 - 1)).distanceSpecRadius <
      (generalExtremalGraph n).distanceSpecRadius := by
  obtain ⟨m, rfl⟩ := heven
  have hm_cases : m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl
  · refine lt_distanceSpecRadius_generalExtremalGraph_of_eval_neg (by decide)
      (splitStarGraph_half_sub_one_distanceSpecRadius_pos ⟨3, rfl⟩ (by decide)) ?_
    rw [eval_generalExtremalPoly_splitStarRadius ⟨3, rfl⟩ (by decide)]; push_cast
    rw [show (((6 : ℝ) - 4) / 8) * (2 * (6 : ℝ) ^ 2 - 24 * (6 : ℝ) + 12 +
          ((6 : ℝ) - 8) * Real.sqrt (5 * (6 : ℝ) ^ 2 + 8 * (6 : ℝ))) =
        -15 - (1 / 2) * Real.sqrt 228 by
      rw [show (5 : ℝ) * 6 ^ 2 + 8 * 6 = 228 by norm_num]; ring]
    linarith [Real.sqrt_nonneg 228]
  · refine lt_distanceSpecRadius_generalExtremalGraph_of_eval_neg (by decide)
      (splitStarGraph_half_sub_one_distanceSpecRadius_pos ⟨4, rfl⟩ (by decide)) ?_
    rw [eval_generalExtremalPoly_splitStarRadius ⟨4, rfl⟩ (by decide)]; norm_num

/-- For every even integer $4 \le n \le 8$,
$\lambda_1(D(S_{n, n/2 - 1})) \le \lambda_1(D(G^*(n)))$, with equality if and only if
$G^*(n) \simeq_g S_{n, n/2 - 1}$. -/
theorem claim_pm_five_repaired {n : ℕ} (heven : Even n) (hn4 : 4 ≤ n) (hn8 : n ≤ 8) :
    (splitStarGraph n (n / 2 - 1)).distanceSpecRadius ≤
      (generalExtremalGraph n).distanceSpecRadius ∧
    ((splitStarGraph n (n / 2 - 1)).distanceSpecRadius =
      (generalExtremalGraph n).distanceSpecRadius ↔
      Nonempty (generalExtremalGraph n ≃g splitStarGraph n (n / 2 - 1))) := by
  by_cases hn4_eq : n = 4
  · subst hn4_eq
    obtain ⟨e⟩ := splitStarGraph_four_one_iso_generalExtremalGraph_four
    exact ⟨e.distanceSpecRadius_eq.le,
      ⟨fun _ ↦ ⟨e.symm⟩, fun _ ↦ e.distanceSpecRadius_eq⟩⟩
  · have hn6 : 6 ≤ n := by obtain ⟨m, rfl⟩ := heven; omega
    have hlt := claim_pm_five_lt heven hn6 hn8
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun ⟨e⟩ ↦
      absurd e.symm.distanceSpecRadius_eq hlt.ne⟩⟩

/-- At $n = 10$, $G^*(10)$ is a connected $10$-vertex graph with no perfect matching satisfying
$\lambda_1(D(G^*(10))) < \lambda_1(D(S_{10,4}))$ and $G^*(10) \not\simeq_g S_{10,4}$. -/
theorem counterexample_theorem_pm_ten :
    (generalExtremalGraph 10).Connected ∧
    Fintype.card (Fin 1 ⊕ (Fin (10 - 3) ⊕ Fin 2)) = 10 ∧ Even 10 ∧
    (generalExtremalGraph 10).distanceSpecRadius <
      (splitStarGraph 10 (10 / 2 - 1)).distanceSpecRadius ∧
    (¬ ∃ M : (generalExtremalGraph 10).Subgraph, M.IsPerfectMatching) ∧
    ¬ Nonempty (generalExtremalGraph 10 ≃g splitStarGraph 10 (10 / 2 - 1)) :=
  ⟨connected_generalExtremalGraph 10, by decide, by decide, claim_pm_four (by decide) (by decide),
   not_hasPerfectMatching_generalExtremalGraph (by decide) (by decide),
   not_nonempty_iso_generalExtremalGraph_ten_splitStarGraph_ten⟩

end Papers.arxiv_2101_04324
