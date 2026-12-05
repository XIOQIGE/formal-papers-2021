module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Einollahzadeh, M. A. Nematollahi, "An
   improved lower bound for the Seidel energy of tree graphs", arXiv:2109.04826,
   https://arxiv.org/abs/2109.04826. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04826.ExamplesAndOddPairs
public import Papers.arxiv_2109_04826.OddSetTree
public import Papers.arxiv_2109_04826.TreeSpectralBound

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Seidel Energy Lower Bound for Tree Graphs

This module proves the main theorem of M. Einollahzadeh and M. A. Nematollahi, *"An improved lower
bound for the Seidel energy of tree graphs"* (`arXiv:2109.04826v1`), under standard Lean axioms:
for every finite tree `T` of order `n` with maximum adjacent-leaf count `D = maxAdjLeaves T`,
`2 n - 6 + √(2 (n - D)) ≤ T.seidelEnergy`.

## Main declarations

- `oddPairCount_tree_ge`: combines the odd-set graph edge lower bound (`OddSetTree`) with the
  per-edge odd-pair lower bound (`ExamplesAndOddPairs`) to prove
  `((n - 2)^2 (n - D(T))) / 2 ≤ s(T)` for every tree `T` of order `n ≥ 4` not isomorphic to
  `Sₙ`, `P₄`, `P₅`, or `P₆`.
- `seidelEnergy_tree_lower_bound`: proves `2 n - 6 + √(2 (n - D(T))) ≤ T.seidelEnergy` for every
  finite tree `T` of order `n`, combining:
  - exact/interlacing `2 n - 2` bounds for stars (including all `n ≤ 3`) and `P₄`, `P₅`, `P₆`;
  - the paper's odd-pair and quartic Seidel trace proof for `D_-(T) ≤ 2`;
  - the Weyl–Rayleigh rooted depth-mod-3 tree decomposition bound for `D_-(T) > 2`.
- Non-vacuity and strict-improvement witnesses on `pathGraph 7` and `pathGraph 10`.

## Source correspondence

Corresponds to Section 2 of
`An_improved_lower_bound_for_the_Seidel_energy_of_tree_graphs.tex`
(`arXiv:2109.04826v1`):
- Equation `\eqref{p6}` (lines 285–288): `oddPairCount_tree_ge`.
- Theorem 7 (``, lines 277–298): `seidelEnergy_tree_lower_bound`.

## Formalization Notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2109_04826

/-! ### 1. Odd-Pair Lower Bound for Non-Exceptional Trees -/

section OddPairTreeBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every tree `T` of order `n ≥ 4` not isomorphic to `Sₙ`, `P₄`, `P₅`, or `P₆`, the number
`s(T)` of ordered odd pairs satisfies `((n - 2)^2 (n - D(T))) / 2 ≤ s(T)`. -/
theorem oddPairCount_tree_ge (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 4 ≤ Fintype.card V)
    (hS : ¬ IsStarGraph T)
    (hP4 : ¬ Nonempty (T ≃g pathGraph 4))
    (hP5 : ¬ Nonempty (T ≃g pathGraph 5))
    (hP6 : ¬ Nonempty (T ≃g pathGraph 6)) :
    (((Fintype.card V : ℝ) - 2) ^ 2 * ((Fintype.card V : ℝ) - maxAdjLeaves T)) / 2 ≤
      (oddPairCount T : ℝ) := by
  have h1 := sq_sub_two_mul_sub_maxAdjLeaves_le_real T hT hn hS hP4 hP5 hP6
  have h2_nat := oddPairCount_ge_card_edgeFinset_mul_sub_three T
  have h2 : ((oddSetGraph T).edgeFinset.card : ℝ) * ((Fintype.card V : ℝ) - 3) ≤
      (oddPairCount T : ℝ) := by
    have hcast : (((oddSetGraph T).edgeFinset.card * (Fintype.card V - 3) : ℕ) : ℝ) ≤
        (oddPairCount T : ℝ) := Nat.cast_le.mpr h2_nat
    rwa [Nat.cast_mul, Nat.cast_sub (show 3 ≤ Fintype.card V by omega), Nat.cast_ofNat] at hcast
  exact h1.trans h2

end OddPairTreeBound

/-! ### 2. Small-Tree and Base-Case Reductions -/

section SmallCases

private lemma isStarGraph_of_card_le_three {V : Type*} [Fintype V]
    {T : SimpleGraph V} (hT : T.IsTree) (hn : Fintype.card V ≤ 3) :
    IsStarGraph T := by
  classical
  have : Nonempty V := hT.1.nonempty
  rcases Nat.lt_or_ge (Fintype.card V) 2 with h1 | h2
  · obtain ⟨r⟩ := ‹Nonempty V›
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    rw [isStarGraph_def]
    refine ⟨r, ?_⟩
    ext u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp
  · obtain ⟨r, -, hr⟩ := Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ T.degree v)
      Finset.univ_nonempty
    rw [isStarGraph_def]
    refine ⟨r, ?_⟩
    have hcard_e := hT.card_edgeFinset
    have hdeg_sum : ∑ v : V, T.degree v = 2 * (Fintype.card V - 1) := by
      rw [T.sum_degrees_eq_twice_card_edges]
      omega
    have hdeg_r : T.degree r = Fintype.card V - 1 := by
      have hle : T.degree r ≤ Fintype.card V - 1 := by
        have := T.degree_lt_card_verts r; omega
      have hge : Fintype.card V - 1 ≤ T.degree r := by
        by_contra hlt
        push Not at hlt
        have hall : ∀ v : V, T.degree v ≤ Fintype.card V - 2 := fun v ↦ by
          have := hr v (Finset.mem_univ v); omega
        have hsum_le : ∑ v : V, T.degree v ≤ Fintype.card V * (Fintype.card V - 2) := by
          calc ∑ v : V, T.degree v
              ≤ ∑ _v : V, (Fintype.card V - 2) := Finset.sum_le_sum fun v _ ↦ hall v
            _ = Fintype.card V * (Fintype.card V - 2) := by simp
        rcases (show Fintype.card V = 2 ∨ Fintype.card V = 3 by omega) with h23 | h23 <;>
          rw [h23] at hsum_le hdeg_sum <;> omega
      omega
    have hradj : ∀ v : V, v ≠ r → T.Adj r v := by
      have hsub : T.neighborFinset r ⊆ Finset.univ.erase r := fun v hv ↦ by
        rw [Finset.mem_erase]
        exact ⟨((mem_neighborFinset T r v).mp hv).ne', Finset.mem_univ v⟩
      have hcard : (T.neighborFinset r).card = (Finset.univ.erase r).card := by
        rw [T.card_neighborFinset_eq_degree, hdeg_r, Finset.card_erase_of_mem (Finset.mem_univ r),
          Finset.card_univ]
      have heq : T.neighborFinset r = Finset.univ.erase r := Finset.eq_of_subset_of_card_le hsub
        (le_of_eq hcard.symm)
      intro v hv
      have hmem : v ∈ T.neighborFinset r := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
      exact (mem_neighborFinset T r v).mp hmem
    obtain ⟨c⟩ := hT.isBipartite
    ext u v
    rw [starGraph_adj]
    constructor
    · intro huv
      refine ⟨huv.ne, ?_⟩
      by_contra hne
      push Not at hne
      have hcu : c r ≠ c u := c.valid (hradj u hne.1)
      have hcv : c r ≠ c v := c.valid (hradj v hne.2)
      have hcuv : c u ≠ c v := c.valid huv
      have : c u = c v := by omega
      exact hcuv this
    · rintro ⟨huv, rfl | rfl⟩
      · exact hradj v huv.symm
      · exact (hradj u huv).symm

private lemma lower_bound_of_ge_two_mul_sub_two {n D : ℕ} (hsub : n - D ≤ 5) (hD : D ≤ n)
    {E : ℝ} (hE : 2 * (n : ℝ) - 2 ≤ E) :
    2 * (n : ℝ) - 6 + Real.sqrt (2 * ((n : ℝ) - (D : ℝ))) ≤ E := by
  have h1 : 2 * ((n : ℝ) - (D : ℝ)) ≤ 10 := by
    have hnat : ((n - D : ℕ) : ℝ) ≤ 5 := by exact_mod_cast hsub
    rw [Nat.cast_sub hD] at hnat
    linarith
  have hsq : Real.sqrt (2 * ((n : ℝ) - (D : ℝ))) ≤ 4 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  linarith

end SmallCases

/-! ### 3. Main Theorem -/

section MainResult

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Improved Seidel energy lower bound for trees**: for every finite tree `T` of order `n` with
maximum adjacent-leaf count `D = maxAdjLeaves T`,
`2 n - 6 + √(2 (n - D)) ≤ T.seidelEnergy`. -/
theorem seidelEnergy_tree_lower_bound (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    2 * (Fintype.card V : ℝ) - 6 +
        Real.sqrt (2 * ((Fintype.card V : ℝ) - (maxAdjLeaves T : ℝ))) ≤
      T.seidelEnergy := by
  have : Nonempty V := hT.1.nonempty
  have hD_le : maxAdjLeaves T ≤ Fintype.card V := (maxAdjLeaves_lt_card T).le
  by_cases hS : IsStarGraph T
  · obtain ⟨r, rfl⟩ := (isStarGraph_def T).mp hS
    have hE : (starGraph r).seidelEnergy = 2 * (Fintype.card V : ℝ) - 2 :=
      seidelEnergy_starGraph r
    have hsub : Fintype.card V - maxAdjLeaves (starGraph r) ≤ 5 := by
      have hD_star : maxAdjLeaves (starGraph r) = Fintype.card V - 1 := by
        convert maxAdjLeaves_starGraph r
      omega
    exact lower_bound_of_ge_two_mul_sub_two hsub hD_le (le_of_eq hE.symm)
  · have hn4 : 4 ≤ Fintype.card V := by
      by_contra hlt
      exact hS (isStarGraph_of_card_le_three hT (by omega))
    by_cases hP4 : Nonempty (T ≃g pathGraph 4)
    · obtain ⟨e⟩ := hP4
      have hcard : Fintype.card V = 4 := by simpa using Fintype.card_congr e.toEquiv
      have hD : maxAdjLeaves T = 1 := by
        rw [maxAdjLeaves_of_iso e, maxAdjLeaves_pathGraph (Or.inr (by norm_num))]
      have hE : 2 * (Fintype.card V : ℝ) - 2 ≤ T.seidelEnergy := by
        rw [e.seidelEnergy_eq, hcard]; norm_num; exact seidelEnergy_pathGraph_four_ge
      exact lower_bound_of_ge_two_mul_sub_two (by omega) hD_le hE
    · by_cases hP5 : Nonempty (T ≃g pathGraph 5)
      · obtain ⟨e⟩ := hP5
        have hcard : Fintype.card V = 5 := by simpa using Fintype.card_congr e.toEquiv
        have hD : maxAdjLeaves T = 1 := by
          rw [maxAdjLeaves_of_iso e, maxAdjLeaves_pathGraph (Or.inr (by norm_num))]
        have hE : 2 * (Fintype.card V : ℝ) - 2 ≤ T.seidelEnergy := by
          rw [e.seidelEnergy_eq, hcard]; norm_num; exact seidelEnergy_pathGraph_five_ge
        exact lower_bound_of_ge_two_mul_sub_two (by omega) hD_le hE
      · by_cases hP6 : Nonempty (T ≃g pathGraph 6)
        · obtain ⟨e⟩ := hP6
          have hcard : Fintype.card V = 6 := by simpa using Fintype.card_congr e.toEquiv
          have hD : maxAdjLeaves T = 1 := by
            rw [maxAdjLeaves_of_iso e, maxAdjLeaves_pathGraph (Or.inr (by norm_num))]
          have hE : 2 * (Fintype.card V : ℝ) - 2 ≤ T.seidelEnergy := by
            rw [e.seidelEnergy_eq, hcard]; norm_num; exact seidelEnergy_pathGraph_six_ge
          exact lower_bound_of_ge_two_mul_sub_two (by omega) hD_le hE
        · by_cases hdef : seidelSmallDeficit T ≤ 2
          · set n : ℝ := (Fintype.card V : ℝ)
            set D : ℝ := (maxAdjLeaves T : ℝ)
            have hn_ge4 : (4 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn4
            have hD_nonneg : 0 ≤ D := Nat.cast_nonneg _
            have hD_le_n : D ≤ n := Nat.cast_le.mpr hD_le
            have hs : ((n - 2) ^ 2 * (n - D)) / 2 ≤ (oddPairCount T : ℝ) :=
              oddPairCount_tree_ge T hT hn4 hS hP4 hP5 hP6
            have hE : n - 4 + Real.sqrt (n ^ 2 - 2 * n + 4 + 4 * Real.sqrt (oddPairCount T : ℝ)) ≤
                T.seidelEnergy := seidelEnergy_ge_of_smallDeficit_le_two T hn4 hdef
            have hsqrt_s :
                2 * (n - 2) * Real.sqrt (2 * (n - D)) ≤ 4 * Real.sqrt (oddPairCount T : ℝ) := by
              have harg : (n - 2) ^ 2 * (2 * (n - D)) / 4 ≤ (oddPairCount T : ℝ) := by linarith
              have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              have hmul : 2 * (n - 2) * Real.sqrt (2 * (n - D)) =
                  4 * Real.sqrt (((n - 2) ^ 2 * (2 * (n - D))) / 4) := by
                have h2pos : (0 : ℝ) ≤ n - 2 := by linarith
                have hnd : (0 : ℝ) ≤ 2 * (n - D) := by linarith
                rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) hnd),
                  Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h2pos, hsqrt4]
                ring
              rw [hmul]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) (by norm_num)
            have hrad :
                ((n - 2) + Real.sqrt (2 * (n - D))) ^ 2 ≤
                  n ^ 2 - 2 * n + 4 + 4 * Real.sqrt (oddPairCount T : ℝ) := by
              have hsq : Real.sqrt (2 * (n - D)) ^ 2 = 2 * (n - D) :=
                Real.sq_sqrt (by linarith)
              nlinarith
            have hnn : 0 ≤ (n - 2) + Real.sqrt (2 * (n - D)) :=
              add_nonneg (by linarith) (Real.sqrt_nonneg _)
            have hrhs_nn : 0 ≤ n ^ 2 - 2 * n + 4 + 4 * Real.sqrt (oddPairCount T : ℝ) :=
              (sq_nonneg _).trans hrad
            have hroot :
                (n - 2) + Real.sqrt (2 * (n - D)) ≤
                  Real.sqrt (n ^ 2 - 2 * n + 4 + 4 * Real.sqrt (oddPairCount T : ℝ)) :=
              (Real.le_sqrt hnn hrhs_nn).mpr hrad
            linarith
          · exact seidelEnergy_ge_tree_spectral T hT (by omega)

end MainResult

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The path graph `P₇` is a non-star tree of order `7` outside `{S₇, P₄, P₅, P₆}` with
`maxAdjLeaves (pathGraph 7) = 1`. -/
theorem pathGraph_seven_intended_domain :
    (pathGraph 7).IsTree ∧ ¬ IsStarGraph (pathGraph 7) ∧
      ¬ Nonempty (pathGraph 7 ≃g pathGraph 4) ∧
      ¬ Nonempty (pathGraph 7 ≃g pathGraph 5) ∧
      ¬ Nonempty (pathGraph 7 ≃g pathGraph 6) ∧
      maxAdjLeaves (pathGraph 7) = 1 := by
  refine ⟨isTree_pathGraph.mpr (by decide), ?_, ?_, ?_, ?_,
    maxAdjLeaves_pathGraph (Or.inr (by norm_num))⟩
  · intro hS
    obtain ⟨r, hr⟩ := (isStarGraph_def _).mp hS
    have h01 : (starGraph r).Adj 0 1 := hr ▸ (by decide : (pathGraph 7).Adj 0 1)
    have h56 : (starGraph r).Adj 5 6 := hr ▸ (by decide : (pathGraph 7).Adj 5 6)
    rw [starGraph_adj] at h01 h56
    rcases h01.2 with rfl | rfl <;> rcases h56.2 with h | h <;> exact absurd h (by decide)
  · rintro ⟨e⟩; have := Fintype.card_congr e.toEquiv; simp at this
  · rintro ⟨e⟩; have := Fintype.card_congr e.toEquiv; simp at this
  · rintro ⟨e⟩; have := Fintype.card_congr e.toEquiv; simp at this

/-- Direct instantiation of the odd-set graph edge lower bound on `P₇`:
`21 ≤ |E(Λ(P₇))|`. -/
theorem card_edgeFinset_oddSetGraph_pathGraph_seven_ge :
    21 ≤ (oddSetGraph (pathGraph 7)).edgeFinset.card := by
  obtain ⟨hT, hS, h4, h5, h6, hD⟩ := pathGraph_seven_intended_domain
  have h := card_edgeFinset_oddSetGraph_ge (pathGraph 7) hT (by simp) hS h4 h5 h6
  rw [Fintype.card_fin, hD] at h
  omega

/-- Direct instantiation of the main theorem on `P₁₀`, strictly improving the general `2 n - 2 = 18`
lower bound: `18 < 14 + √18 ≤ (pathGraph 10).seidelEnergy`. -/
theorem seidelEnergy_pathGraph_ten_gt_haemers :
    (18 : ℝ) < 14 + Real.sqrt 18 ∧ 14 + Real.sqrt 18 ≤ (pathGraph 10).seidelEnergy := by
  have hmain := seidelEnergy_tree_lower_bound (pathGraph 10) (isTree_pathGraph.mpr (by decide))
  have hD : maxAdjLeaves (pathGraph 10) = 1 := maxAdjLeaves_pathGraph (Or.inr (by norm_num))
  rw [Fintype.card_fin, hD] at hmain
  constructor
  · have h4 : (4 : ℝ) < Real.sqrt 18 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  · have hsimp : (2 * ((10 : ℕ) : ℝ) - 6 + Real.sqrt (2 * (((10 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)))) =
        14 + Real.sqrt 18 := by norm_num
    linarith

end NonVacuityWitnesses

end Papers.arxiv_2109_04826
