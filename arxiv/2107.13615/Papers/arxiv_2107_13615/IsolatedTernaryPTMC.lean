module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Italo J. Dejter, Luis R. Fuentes, Carlos A.
   Martinez, "Multilattice graphs and perfect domination", arXiv:2107.13615,
   https://arxiv.org/abs/2107.13615. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2107_13615.HiveTwoPDS
public import Papers.arxiv_2107_13615.TernaryCompound

/-!
# Isolated $2$-PTMCs in $[[\emptyset]]$ and $\Gamma_2$, and Isolated $n$-PTMCs in $\Gamma_n$

This module formalizes Section 5 of Dejter, Fuentes, and Araujo / Martinez (`arXiv:2107.13615`,
`dm051022.tex`) in Lean under standard Lean axioms, developing the truncated graph metric on the
ternary cube compounds $\Gamma_n$ and the $2$-hive $[[\emptyset]]$, the $262{,}144$ isolated
$2$-PTMCs in $[[\emptyset]]$, the sphere-partition analysis and impossibility of strict
$t$-PTMCs with $Q_2^2$ components in $[[\emptyset]]$ and $\Gamma_2$, the uncountable family of
isolated $2$-PTMCs in $\Gamma_2$, and the resolution of the Section 5 conjecture on isolated
$n$-PTMCs in $\Gamma_n$ for all $n > 2$.

## Main declarations

- **Truncated metrics and PTMC predicates**: `ternaryTruncDist`, `hive2TruncDist`,
  `hive1Graph_dist_eq_triTree_dist`, `hive2TruncDist_eq_ternaryTruncDist`, `graphTruncSphere`,
  `IsGraphTPTMC`, `IsGraphIsolatedTPTMC`, `IsGraphTPTMCWithIso`.
- **The $262{,}144$ isolated $2$-PTMCs in $[[\emptyset]]$**: `otherFin3`, `hive1Sector`,
  `yellowCycle`, `novelIsolatedCode`, `novel`, `card_isolated_two_ptmc_hive2_ge`.
- **Yellow-cycle sphere partition and $Q_2^2$ impossibility**: `yellowCyclesUnion`,
  `yellowCycle_sphere_partition_hive2`, `not_isGraphTPTMC_yellowCyclesUnion`,
  `triTree_no_induced_C4`, `hive1Graph_no_induced_C4`, `no_strict_tptmc_with_c4_hive2`,
  `no_strict_tptmc_with_c4_gamma2`, `no_strict_tptmc_with_c4_gamma2_global`.
- **Infinite families in $\Gamma_2$ and resolution of the $\Gamma_n$ conjecture**:
  `TriCodeState`, `triState`, `triPerfectCode`, `isPerfectCode_triPerfectCode`,
  `pi_isGraphIsolatedTPTMC_of_isPerfectCode`, `two_ptmc_gamma2`, `conjecture_isolated_ptmc_gamma`.

## Source correspondence

- `dm051022.tex`:
  - Section 5 truncated metric and PTMC definitions: `ternaryTruncDist`, `hive2TruncDist`,
    `graphTruncSphere`, `IsGraphTPTMC`, `IsGraphIsolatedTPTMC`, `IsGraphTPTMCWithIso`.
  - Section 5 Theorem `novel` (lines 359–365): `yellowCycle`, `novelIsolatedCode`, `novel`.
  - Section 5 Corollary (lines 373–379) and Remark (line 392):
    `yellowCycle_sphere_partition_hive2`, `not_isGraphTPTMC_yellowCyclesUnion`,
    `no_strict_tptmc_with_c4_hive2`, `no_strict_tptmc_with_c4_gamma2`,
    `no_strict_tptmc_with_c4_gamma2_global`.
  - Section 5 Theorem `2PTMC` (lines 381–390): `triPerfectCode`,
    `isPerfectCode_triPerfectCode`, `pi_isGraphIsolatedTPTMC_of_isPerfectCode`, `two_ptmc_gamma2`.
  - Section 5 Conjecture (line 395, and Remark `ter` line 78): `conjecture_isolated_ptmc_gamma`.

## Formalization Notes

- Section 5 Corollary (lines 373–379 of `dm051022.tex`) claims that the nine external $4$-cycles
  (`yellowCyclesUnion`) form a `2-PTMC[Q_2^2]` in the $2$-hive $[[\emptyset]]$, and the Section 5
  Remark (line 392) likewise asserts the existence of `2-PTMC[H]` in $\Gamma_2$ for $H = Q_2^2$.
  While the truncated $2$-spheres of `yellowCyclesUnion` do partition $[[\emptyset]]$ into the nine
  corner tersquares (`yellowCycle_sphere_partition_hive2`), `not_isGraphTPTMC_yellowCyclesUnion`
  proves `yellowCyclesUnion` is not a $2$-PTMC in $[[\emptyset]]$, and more generally
  `no_strict_tptmc_with_c4_hive2` and `no_strict_tptmc_with_c4_gamma2_global` prove that for every
  $t \in \mathbb{N}$ neither $[[\emptyset]]$ nor $\Gamma_2$ admits any $t$-PTMC$[Q_2^2]$ (nor any
  $t$-PTMC having even one component isomorphic to $Q_2^2$).
-/

@[expose] public section

namespace Papers.arxiv_2107_13615

open SimpleGraph

/-! ### 1. Truncated Metric and Graph PTMC Predicates on $\Gamma_n$ and $[[\emptyset]]$ -/

section TruncatedMetricAndPredicates

/-- The truncated distance on $\Gamma_n$: equals `(ternaryCompoundGraph n).dist u v` when
`triTree.dist (u i) (v i) ≤ 1` for all `i : Fin n`, and `n + 1` otherwise. -/
noncomputable def ternaryTruncDist {n : ℕ} (u v : Fin n → TriVertex) : ℕ :=
  if ∀ i : Fin n, triTree.dist (u i) (v i) ≤ 1 then (ternaryCompoundGraph n).dist u v else n + 1

/-- Definitional unfolding of `ternaryTruncDist`. -/
lemma ternaryTruncDist_def {n : ℕ} (u v : Fin n → TriVertex) :
    ternaryTruncDist u v =
      if ∀ i : Fin n, triTree.dist (u i) (v i) ≤ 1 then (ternaryCompoundGraph n).dist u v
      else n + 1 := rfl

/-- Symmetry of `ternaryTruncDist`. -/
lemma ternaryTruncDist_comm {n : ℕ} (u v : Fin n → TriVertex) :
    ternaryTruncDist u v = ternaryTruncDist v u := by
  simp only [ternaryTruncDist_def, SimpleGraph.dist_comm]

/-- Reflexivity of `ternaryTruncDist`. -/
@[simp, grind =]
lemma ternaryTruncDist_self {n : ℕ} (u : Fin n → TriVertex) :
    ternaryTruncDist u u = 0 := by simp [ternaryTruncDist_def]

/-- When all coordinate distances in `triTree` are at most `1`, `ternaryTruncDist` equals the
graph distance in `ternaryCompoundGraph n`. -/
lemma ternaryTruncDist_of_dist_le_one {n : ℕ} {u v : Fin n → TriVertex}
    (h : ∀ i : Fin n, triTree.dist (u i) (v i) ≤ 1) :
    ternaryTruncDist u v = (ternaryCompoundGraph n).dist u v := by
  rw [ternaryTruncDist_def]; split_ifs; rfl

/-- When all coordinate distances in `triTree` are at most `1`, `ternaryTruncDist` equals the
Hamming distance (number of differing coordinates). -/
lemma ternaryTruncDist_eq_card_filter_of_dist_le_one {n : ℕ} {u v : Fin n → TriVertex}
    (h : ∀ i : Fin n, triTree.dist (u i) (v i) ≤ 1) :
    ternaryTruncDist u v = (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i).card := by
  rw [ternaryTruncDist_of_dist_le_one h, ternaryCompoundGraph_def, boxPower_def,
    dist_piBoxProd (fun _ ↦ connected_triTree), Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases heq : u i = v i
  · simp [heq]
  · have hpos : 0 < triTree.dist (u i) (v i) :=
      Nat.pos_iff_ne_zero.mpr fun h0 ↦ heq (connected_triTree.dist_eq_zero_iff.mp h0)
    have h1 : triTree.dist (u i) (v i) = 1 := by have := h i; omega
    simp [heq, h1]

/-- Every pair of vertices in $\Gamma_n$ has `ternaryTruncDist u v ≤ n + 1`. -/
lemma ternaryTruncDist_le_add_one {n : ℕ} (u v : Fin n → TriVertex) :
    ternaryTruncDist u v ≤ n + 1 := by
  by_cases h : ∀ i : Fin n, triTree.dist (u i) (v i) ≤ 1
  · rw [ternaryTruncDist_eq_card_filter_of_dist_le_one h]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · rw [ternaryTruncDist_def]; split_ifs; exact le_rfl

/-- `ternaryTruncDist u v = 0` if and only if `u = v`. -/
lemma ternaryTruncDist_eq_zero_iff {n : ℕ} {u v : Fin n → TriVertex} :
    ternaryTruncDist u v = 0 ↔ u = v := by
  by_cases h : ∀ i : Fin n, triTree.dist (u i) (v i) ≤ 1
  · rw [ternaryTruncDist_of_dist_le_one h, (connected_ternaryCompoundGraph n).dist_eq_zero_iff]
  · rw [ternaryTruncDist_def, ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')]
    refine ⟨fun h0 ↦ False.elim (Nat.succ_ne_zero n h0), fun heq ↦ ?_⟩
    subst heq; exact False.elim (h fun i ↦ by simp)

/-- `ternaryTruncDist u v ≤ 1` if and only if `u = v` or `u` and `v` are adjacent in $\Gamma_n$. -/
lemma ternaryTruncDist_le_one_iff {n : ℕ} {u v : Fin n → TriVertex} :
    ternaryTruncDist u v ≤ 1 ↔ u = v ∨ (ternaryCompoundGraph n).Adj u v := by
  constructor
  · intro hle
    by_cases h : ∀ i : Fin n, triTree.dist (u i) (v i) ≤ 1
    · rw [ternaryTruncDist_of_dist_le_one h] at hle
      obtain ⟨w, hw⟩ := (connected_ternaryCompoundGraph n).exists_walk_length_eq_dist u v
      cases w with
      | nil => exact Or.inl rfl
      | @cons _ _ _ hadj q => cases q with
        | nil => exact Or.inr hadj
        | cons _ _ => simp only [Walk.length_cons] at hw; omega
    · rw [ternaryTruncDist_def] at hle; split_ifs at hle
      rcases n with _ | n
      · exact False.elim (h fun i ↦ Fin.elim0 i)
      · omega
  · rintro (rfl | hadj)
    · simp
    · obtain ⟨i, hadji, heq⟩ := ternaryCompoundGraph_adj.mp hadj
      have hcoord : ∀ j : Fin n, triTree.dist (u j) (v j) ≤ 1 := fun j ↦ by
        by_cases hj : j = i
        · subst hj; exact dist_triTree_le_one_iff.mpr (Or.inr hadji)
        · rw [heq j hj]; simp
      rw [ternaryTruncDist_of_dist_le_one hcoord]
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le

/-- `ternaryTruncDist u v = 1` if and only if `u` and `v` are adjacent in $\Gamma_n$. -/
lemma ternaryTruncDist_eq_one_iff_adj {n : ℕ} {u v : Fin n → TriVertex} :
    ternaryTruncDist u v = 1 ↔ (ternaryCompoundGraph n).Adj u v := by
  constructor
  · intro h1; rcases ternaryTruncDist_le_one_iff.mp h1.le with rfl | hadj
    · simp at h1
    · exact hadj
  · intro hadj
    have hle := ternaryTruncDist_le_one_iff.mpr (Or.inr hadj)
    have hne : ternaryTruncDist u v ≠ 0 := mt ternaryTruncDist_eq_zero_iff.mp hadj.ne
    omega

/-- The truncated distance on the $2$-hive $[[\emptyset]]$ (`hive2Graph`). -/
noncomputable def hive2TruncDist (u v : Hive2Vertex) : ℕ :=
  if ∀ i : Fin 2, hive1Graph.dist (u i) (v i) ≤ 1 then hive2Graph.dist u v else 3

/-- Definitional unfolding of `hive2TruncDist`. -/
lemma hive2TruncDist_def (u v : Hive2Vertex) :
    hive2TruncDist u v =
      if ∀ i : Fin 2, hive1Graph.dist (u i) (v i) ≤ 1 then hive2Graph.dist u v else 3 := rfl

/-- Symmetry of `hive2TruncDist`. -/
lemma hive2TruncDist_comm (u v : Hive2Vertex) :
    hive2TruncDist u v = hive2TruncDist v u := by
  simp only [hive2TruncDist_def, SimpleGraph.dist_comm]

/-- Reflexivity of `hive2TruncDist`. -/
@[simp, grind =]
lemma hive2TruncDist_self (u : Hive2Vertex) : hive2TruncDist u u = 0 := by simp [hive2TruncDist_def]

private lemma isChain_drop {α : Type*} {R : α → α → Prop} :
    ∀ (k : ℕ) (l : List α), l.IsChain R → (l.drop k).IsChain R
  | 0, l, hl => by simpa using hl
  | k + 1, [], _ => by simp
  | k + 1, _ :: t, hl => by
    simpa [List.drop_succ_cons] using isChain_drop k t (by
      cases hl with | singleton _ => exact .nil | cons_cons _ ht => exact ht)

private lemma drop_len_sub_two_cons_of_two_le {α : Type*} (a : α) (t : List α) (ht : 2 ≤ t.length) :
    (a :: t).drop ((a :: t).length - 2) = t.drop (t.length - 2) := by
  have heq : (a :: t).length - 2 = (t.length - 2) + 1 := by rw [List.length_cons]; omega
  rw [heq, List.drop_succ_cons]

private def projHive1 (u : TriVertex) : Hive1Vertex :=
  ⟨⟨u.1.drop (u.1.length - 2),
    by have hp := List.length_pos_iff.mpr u.2.1
       rw [← List.length_pos_iff, List.length_drop]; omega,
    isChain_drop _ _ u.2.2⟩,
    by change (u.1.drop (u.1.length - 2)).length ≤ 2; rw [List.length_drop]; omega⟩

private lemma projHive1_coe (u : Hive1Vertex) : projHive1 u.1 = u := by
  apply Subtype.ext; apply Subtype.ext
  change u.1.1.drop (u.1.1.length - 2) = u.1.1
  have hle : u.1.1.length ≤ 2 := u.2
  rw [show u.1.1.length - 2 = 0 by omega, List.drop_zero]

private lemma projHive1_tail_eq {u : TriVertex} (hu : 3 ≤ u.1.length) :
    ∀ v : TriVertex, v.1 = u.1.tail → projHive1 u = projHive1 v := by
  intro v hv; rcases u with ⟨l, hlne, hlch⟩
  cases l with
  | nil => exact False.elim (hlne rfl)
  | cons a t =>
    simp only [List.length_cons] at hu
    apply Subtype.ext; apply Subtype.ext
    change (a :: t).drop ((a :: t).length - 2) = v.1.drop (v.1.length - 2)
    rw [drop_len_sub_two_cons_of_two_le a t (by omega), hv, List.tail_cons]

private lemma projHive1_eq_or_adj_of_adj {u v : TriVertex} (h : triTree.Adj u v) :
    projHive1 u = projHive1 v ∨ hive1Graph.Adj (projHive1 u) (projHive1 v) := by
  by_cases hle : u.1.length ≤ 2 ∧ v.1.length ≤ 2
  · right
    rw [projHive1_coe (⟨u, hle.1⟩ : Hive1Vertex), projHive1_coe (⟨v, hle.2⟩ : Hive1Vertex)]
    exact h
  · left
    rcases h with ⟨_, h1 | h2 | h3⟩
    · have hl1 := congrArg List.length h1; rw [List.length_tail, List.length_tail] at hl1
      have hpu := List.length_pos_iff.mpr u.2.1; have hpv := List.length_pos_iff.mpr v.2.1
      let w : TriVertex := ⟨u.1.tail, by rw [← List.length_pos_iff, List.length_tail]; omega,
        by simpa [List.drop_one] using isChain_drop 1 u.1 u.2.2⟩
      exact (projHive1_tail_eq (by omega) w rfl).trans (projHive1_tail_eq (by omega) w h1).symm
    · have hl2 := congrArg List.length h2; rw [List.length_tail] at hl2
      have hpu := List.length_pos_iff.mpr u.2.1
      exact projHive1_tail_eq (by omega) v h2.symm
    · have hl3 := congrArg List.length h3; rw [List.length_tail] at hl3
      have hpv := List.length_pos_iff.mpr v.2.1
      exact (projHive1_tail_eq (by omega) u h3).symm

private lemma exists_hive1Walk_le_of_triWalk :
    ∀ {u v : TriVertex} (p : triTree.Walk u v),
      ∃ q : hive1Graph.Walk (projHive1 u) (projHive1 v), q.length ≤ p.length
  | _, _, .nil => ⟨.nil, le_rfl⟩
  | _, _, .cons hadj r => by
    obtain ⟨q, hq⟩ := exists_hive1Walk_le_of_triWalk r
    rcases projHive1_eq_or_adj_of_adj hadj with heq | hadj'
    · exact ⟨q.copy heq.symm rfl, by simpa using Nat.le_succ_of_le hq⟩
    · exact ⟨.cons hadj' q, by simpa using Nat.succ_le_succ hq⟩

/-- Geodesic convexity of the $1$-hive in $T_1$: `hive1Graph.dist u v = triTree.dist u.1 v.1`. -/
theorem hive1Graph_dist_eq_triTree_dist (u v : Hive1Vertex) :
    hive1Graph.dist u v = triTree.dist u.1 v.1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp⟩ := connected_triTree.exists_walk_length_eq_dist u.1 v.1
    obtain ⟨q, hq⟩ := exists_hive1Walk_le_of_triWalk p
    let q' : hive1Graph.Walk u v := q.copy (projHive1_coe u) (projHive1_coe v)
    have hq' : q'.length ≤ p.length := by simpa [q'] using hq
    exact (SimpleGraph.dist_le q').trans (hq'.trans hp.le)
  · obtain ⟨q, hq⟩ := connected_hive1Graph.exists_walk_length_eq_dist u v
    let f : hive1Graph →g triTree := ⟨Subtype.val, fun h ↦ h⟩
    exact (SimpleGraph.dist_le (q.map f)).trans (by simpa using hq.le)

/-- `hive1Graph.dist u v ≤ 1` if and only if `triTree.dist u.1 v.1 ≤ 1`. -/
lemma hive1Graph_dist_le_one_iff (u v : Hive1Vertex) :
    hive1Graph.dist u v ≤ 1 ↔ triTree.dist u.1 v.1 ≤ 1 := by
  rw [hive1Graph_dist_eq_triTree_dist]

/-- Geodesic convexity of the $2$-hive $[[\emptyset]]$ in $\Gamma_2$: graph distance in `hive2Graph`
equals graph distance in `ternaryCompoundGraph 2`. -/
theorem hive2Graph_dist_eq_ternaryCompoundGraph_dist (u v : Hive2Vertex) :
    hive2Graph.dist u v = (ternaryCompoundGraph 2).dist (fun i ↦ (u i).1) (fun i ↦ (v i).1) := by
  change (SimpleGraph.boxPower 2 hive1Graph).dist u v =
    (SimpleGraph.boxPower 2 triTree).dist (fun i ↦ (u i).1) (fun i ↦ (v i).1)
  rw [boxPower_def, boxPower_def, dist_piBoxProd (fun _ ↦ connected_hive1Graph),
    dist_piBoxProd (fun _ ↦ connected_triTree)]
  exact Finset.sum_congr rfl fun i _ ↦ hive1Graph_dist_eq_triTree_dist (u i) (v i)

/-- The truncated distance `hive2TruncDist` on $[[\emptyset]]$ coincides with `ternaryTruncDist` on
$\Gamma_2$. -/
theorem hive2TruncDist_eq_ternaryTruncDist (u v : Hive2Vertex) :
    hive2TruncDist u v = ternaryTruncDist (fun i ↦ (u i).1) (fun i ↦ (v i).1) := by
  simp only [hive2TruncDist_def, ternaryTruncDist_def, hive1Graph_dist_le_one_iff,
    hive2Graph_dist_eq_ternaryCompoundGraph_dist]

/-- `hive2TruncDist u v = 0` if and only if `u = v`. -/
lemma hive2TruncDist_eq_zero_iff {u v : Hive2Vertex} :
    hive2TruncDist u v = 0 ↔ u = v := by
  rw [hive2TruncDist_eq_ternaryTruncDist, ternaryTruncDist_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ Subtype.ext (congrFun h i), fun h ↦ by subst h; rfl⟩

/-- Every pair of vertices in $[[\emptyset]]$ has `hive2TruncDist u v ≤ 3`. -/
lemma hive2TruncDist_le_three (u v : Hive2Vertex) : hive2TruncDist u v ≤ 3 := by
  rw [hive2TruncDist_eq_ternaryTruncDist]; exact ternaryTruncDist_le_add_one _ _

/-- `hive2TruncDist u v = 1` if and only if `u` and `v` are adjacent in `hive2Graph`. -/
lemma hive2TruncDist_eq_one_iff_adj {u v : Hive2Vertex} :
    hive2TruncDist u v = 1 ↔ hive2Graph.Adj u v := by
  rw [hive2TruncDist_eq_ternaryTruncDist, ternaryTruncDist_eq_one_iff_adj]
  exact hive2GraphIsoInduce.map_adj_iff (v := u) (w := v)

/-- The truncated $t$-sphere centered at a vertex subset `H` with respect to a distance function
`d : V → V → ℕ`. -/
def graphTruncSphere {V : Type*} (d : V → V → ℕ) (H : Set V) (t : ℕ) : Set V :=
  { u | ∃ h ∈ H, d u h ≤ t }

/-- Definitional unfolding of `graphTruncSphere`. -/
lemma graphTruncSphere_def {V : Type*} (d : V → V → ℕ) (H : Set V) (t : ℕ) :
    graphTruncSphere d H t = { u | ∃ h ∈ H, d u h ≤ t } := rfl

/-- Membership characterization of `graphTruncSphere`. -/
@[simp, grind =]
lemma mem_graphTruncSphere {V : Type*} {d : V → V → ℕ} {H : Set V} {t : ℕ} {u : V} :
    u ∈ graphTruncSphere d H t ↔ ∃ h ∈ H, d u h ≤ t := Iff.rfl

/-- A subset `S` of a graph `G` with truncated distance `d` is a **$t$-perfect truncated-metric
code ($t$-PTMC)** if `0 < t`, every vertex `u` has a unique `d`-closest vertex in `S`, and every
vertex `u` belongs to the truncated $t$-sphere of a unique connected component of `G[S]`. -/
def IsGraphTPTMC {V : Type*} (G : SimpleGraph V) (d : V → V → ℕ) (t : ℕ) (S : Set V) : Prop :=
  0 < t ∧ (∀ u : V, ∃! s : V, s ∈ S ∧ ∀ s' ∈ S, d u s ≤ d u s') ∧
  (∀ u : V, ∃! C : (G.induce S).ConnectedComponent,
    u ∈ graphTruncSphere d (inducedCompVerts S C) t)

/-- Definitional unfolding of `IsGraphTPTMC`. -/
lemma isGraphTPTMC_def {V : Type*} (G : SimpleGraph V) (d : V → V → ℕ) (t : ℕ) (S : Set V) :
    IsGraphTPTMC G d t S = (0 < t ∧ (∀ u : V, ∃! s : V, s ∈ S ∧ ∀ s' ∈ S, d u s ≤ d u s') ∧
      (∀ u : V, ∃! C : (G.induce S).ConnectedComponent,
        u ∈ graphTruncSphere d (inducedCompVerts S C) t)) := rfl

lemma IsGraphTPTMC.pos {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ} {t : ℕ} {S : Set V}
    (h : IsGraphTPTMC G d t S) : 0 < t := h.1

lemma IsGraphTPTMC.existsUnique_closest {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    {t : ℕ} {S : Set V} (h : IsGraphTPTMC G d t S) (u : V) :
    ∃! s : V, s ∈ S ∧ ∀ s' ∈ S, d u s ≤ d u s' := h.2.1 u

lemma IsGraphTPTMC.existsUnique_comp {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    {t : ℕ} {S : Set V} (h : IsGraphTPTMC G d t S) (u : V) :
    ∃! C : (G.induce S).ConnectedComponent,
      u ∈ graphTruncSphere d (inducedCompVerts S C) t := h.2.2 u

/-- A subset `S` is an **isolated $t$-PTMC** if it is an independent set and a $t$-PTMC. -/
def IsGraphIsolatedTPTMC {V : Type*} (G : SimpleGraph V) (d : V → V → ℕ) (t : ℕ)
    (S : Set V) : Prop :=
  G.IsIndepSet S ∧ IsGraphTPTMC G d t S

/-- Definitional unfolding of `IsGraphIsolatedTPTMC`. -/
lemma isGraphIsolatedTPTMC_def {V : Type*} (G : SimpleGraph V) (d : V → V → ℕ) (t : ℕ)
    (S : Set V) :
    IsGraphIsolatedTPTMC G d t S = (G.IsIndepSet S ∧ IsGraphTPTMC G d t S) := rfl

lemma IsGraphIsolatedTPTMC.isIndepSet {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    {t : ℕ} {S : Set V} (h : IsGraphIsolatedTPTMC G d t S) : G.IsIndepSet S := h.1

lemma IsGraphIsolatedTPTMC.isGraphTPTMC {V : Type*} {G : SimpleGraph V} {d : V → V → ℕ}
    {t : ℕ} {S : Set V} (h : IsGraphIsolatedTPTMC G d t S) : IsGraphTPTMC G d t S := h.2

/-- A subset `S` is a **$t$-PTMC$[H]$** if it is a $t$-PTMC and every connected component of
`G[S]` is isomorphic to `H`. -/
def IsGraphTPTMCWithIso {V W : Type*} (G : SimpleGraph V) (d : V → V → ℕ) (t : ℕ)
    (H : SimpleGraph W) (S : Set V) : Prop :=
  IsGraphTPTMC G d t S ∧
  ∀ C : (G.induce S).ConnectedComponent, Nonempty (H ≃g G.induce (inducedCompVerts S C))

/-- Definitional unfolding of `IsGraphTPTMCWithIso`. -/
lemma isGraphTPTMCWithIso_def {V W : Type*} (G : SimpleGraph V) (d : V → V → ℕ) (t : ℕ)
    (H : SimpleGraph W) (S : Set V) :
    IsGraphTPTMCWithIso G d t H S = (IsGraphTPTMC G d t S ∧
      ∀ C : (G.induce S).ConnectedComponent, Nonempty (H ≃g G.induce (inducedCompVerts S C))) :=
  rfl

private lemma isGraphIsolatedTPTMC_of_existsUnique_le {V : Type*} {G : SimpleGraph V}
    {d : V → V → ℕ} {t : ℕ} {S : Set V} (ht : 0 < t) (hind : G.IsIndepSet S)
    (huniq : ∀ u : V, ∃! s : V, s ∈ S ∧ d u s ≤ t) :
    IsGraphIsolatedTPTMC G d t S := by
  refine ⟨hind, ht, fun u ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨s, ⟨hsS, hds⟩, hsuniq⟩ := huniq u
    refine ⟨s, ⟨hsS, fun s' hs'S ↦ ?_⟩, fun s₁ ⟨hs₁S, hs₁min⟩ ↦
      hsuniq s₁ ⟨hs₁S, (hs₁min s hsS).trans hds⟩⟩
    by_cases heq : s' = s
    · subst heq; exact le_rfl
    · have hgt : ¬ (d u s' ≤ t) := fun hle ↦ heq (hsuniq s' ⟨hs'S, hle⟩); omega
  · obtain ⟨s, ⟨hsS, hds⟩, hsuniq⟩ := huniq u
    let C₀ : (G.induce S).ConnectedComponent := (G.induce S).connectedComponentMk ⟨s, hsS⟩
    refine ⟨C₀, mem_graphTruncSphere.mpr ⟨s, mem_inducedCompVerts.mpr ⟨hsS, rfl⟩, hds⟩,
      fun C hC ↦ ?_⟩
    obtain ⟨s', hs'C, hds'⟩ := mem_graphTruncSphere.mp hC
    obtain ⟨hs'S, hs'comp⟩ := mem_inducedCompVerts.mp hs'C
    have heq : s' = s := hsuniq s' ⟨hs'S, hds'⟩
    subst heq; exact hs'comp.symm

end TruncatedMetricAndPredicates

/-! ### 2. The $262{,}144$ Isolated $2$-PTMCs in $[[\emptyset]]$ (Theorem `novel`) -/

section NovelTwoPTMC

/-- The two elements of `Fin 3` distinct from `i`, strictly ordered
(`otherFin3 i 0 < otherFin3 i 1`). -/
def otherFin3 (i : Fin 3) : Fin 2 → Fin 3
  | 0 => if i = 0 then 1 else 0
  | 1 => if i = 2 then 1 else 2

lemma otherFin3_ne (i : Fin 3) (b : Fin 2) : otherFin3 i b ≠ i := by
  fin_cases i <;> fin_cases b <;> decide

lemma otherFin3_lt (i : Fin 3) : otherFin3 i 0 < otherFin3 i 1 := by
  fin_cases i <;> decide

lemma otherFin3_injective (i : Fin 3) : Function.Injective (otherFin3 i) := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact False.elim ((otherFin3_lt i).ne h) |
    exact False.elim ((otherFin3_lt i).ne' h)

lemma otherFin3_surj (i x : Fin 3) (hx : x ≠ i) : ∃ b : Fin 2, otherFin3 i b = x := by
  fin_cases i <;> fin_cases x <;> first | exact False.elim (hx rfl) | exact ⟨0, rfl⟩ |
    exact ⟨1, rfl⟩

/-- The branch sector of a vertex `u : Hive1Vertex` in `Fin 3`: maps `[c]` to `c` and
`[a, b]` to `b`. -/
def hive1Sector (u : Hive1Vertex) : Fin 3 := u.1.1.getLast u.1.2.1

/-- Definitional unfolding of `hive1Sector`. -/
lemma hive1Sector_def (u : Hive1Vertex) : hive1Sector u = u.1.1.getLast u.1.2.1 := rfl

@[simp, grind =]
lemma hive1Sector_center (c : Fin 3) : hive1Sector (hive1TriVertex .center c) = c := rfl

private lemma hive1TriVertex_branch_val (i x : Fin 3) :
    (hive1TriVertex (.branch i) x).1.1 = if x = i then [i] else [x, i] :=
  triVertex_singleton_val i x

@[simp, grind =]
lemma hive1Sector_branch (i x : Fin 3) : hive1Sector (hive1TriVertex (.branch i) x) = i := by
  by_cases hxi : x = i
  · subst hxi; simp
  · simp [hive1Sector, hive1TriVertex_branch_val, hxi]

/-- A vertex `u : Hive1Vertex` belongs to the branch triangle `.branch i` if and only if
`hive1Sector u = i`. -/
lemma mem_range_hive1TriVertex_branch_iff (i : Fin 3) (u : Hive1Vertex) :
    u ∈ Set.range (hive1TriVertex (.branch i)) ↔ hive1Sector u = i := by
  refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ hive1Sector_branch i x, fun hsec ↦ ?_⟩
  rcases u with ⟨⟨w, hwne, hwch⟩, hlen⟩
  cases w with
  | nil => exact False.elim (hwne rfl)
  | cons a t => cases t with
    | nil =>
      have ha : a = i := by simpa [hive1Sector] using hsec
      subst ha; refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
      rw [hive1TriVertex_branch_self]; rfl
    | cons b t' => cases t' with
      | nil =>
        have hb : b = i := by simpa [hive1Sector] using hsec
        subst hb; have hab : a ≠ b := List.isChain_pair.mp hwch
        exact ⟨a, Subtype.ext (Subtype.ext (by simp [hive1TriVertex_branch_val, hab]))⟩
      | cons _ _ => simp only [List.length_cons] at hlen; omega

/-- A leaf vertex `hive1TriVertex (.branch i) x` (`x ≠ i`) has `hive1Graph`-distance at most `1`
to `w : Hive1Vertex` if and only if `hive1Sector w = i`. -/
lemma hive1Graph_dist_branch_le_one_iff {i x : Fin 3} (hx : x ≠ i) (w : Hive1Vertex) :
    hive1Graph.dist (hive1TriVertex (.branch i) x) w ≤ 1 ↔ hive1Sector w = i := by
  rw [hive1Graph_dist_eq_triTree_dist, dist_triTree_le_one_iff]
  have hxw : (hive1TriVertex (.branch i) x).1.1 = [x, i] := by
    simp [hive1TriVertex_branch_val, hx]
  constructor
  · rintro (heq | hadj)
    · rw [Subtype.ext heq.symm, hive1Sector_branch]
    · rcases (triTree_adj.mp hadj).2 with h1 | h2 | h3
      · have htail : w.1.1.tail = [i] := by rw [← h1, hxw]; rfl
        rcases w with ⟨⟨l, hlne, _⟩, _⟩; cases l with
        | nil => exact False.elim (hlne rfl)
        | cons _ t => simp only [List.tail_cons] at htail; subst htail; rfl
      · have hweq : w.1.1 = [i] := by rw [← h2, hxw]; rfl
        simp [hive1Sector, hweq]
      · have hl := congrArg List.length h3; rw [hxw, List.length_tail] at hl
        have hlen := w.2; simp only [List.length_cons, List.length_nil] at hl; omega
  · intro hsec; obtain ⟨y, rfl⟩ := (mem_range_hive1TriVertex_branch_iff i w).mpr hsec
    by_cases hxy : x = y
    · subst hxy; exact Or.inl rfl
    · exact Or.inr ((triVertex_adj_iff (Hive1Tri.branch i).toTriNode).mpr hxy)

/-- The `(i, j)`-th external ("yellow-faced") $4$-cycle in the $2$-hive $[[\emptyset]]$. -/
def yellowCycle (i j : Fin 3) : Set Hive2Vertex :=
  { v | ∃ x y : Fin 3, x ≠ i ∧ y ≠ j ∧ v = tersquareVert (.branch i) (.branch j) x y }

/-- Definitional unfolding of `yellowCycle`. -/
lemma yellowCycle_def (i j : Fin 3) :
    yellowCycle i j =
      { v | ∃ x y : Fin 3, x ≠ i ∧ y ≠ j ∧ v = tersquareVert (.branch i) (.branch j) x y } := rfl

/-- Membership characterization of `yellowCycle`. -/
@[simp, grind =]
lemma mem_yellowCycle {i j : Fin 3} {v : Hive2Vertex} :
    v ∈ yellowCycle i j ↔
      ∃ x y : Fin 3, x ≠ i ∧ y ≠ j ∧ v = tersquareVert (.branch i) (.branch j) x y := Iff.rfl

/-- Truncated distance `hive2TruncDist w v ≤ 2` from a vertex `v ∈ yellowCycle i j` holds if and
only if `w` lies in the `(i, j)`-th corner tersquare (`hive1Sector (w 0) = i ∧
hive1Sector (w 1) = j`). -/
theorem hive2TruncDist_yellowCycle_le_two_iff {i j x y : Fin 3} (hx : x ≠ i) (hy : y ≠ j)
    (w : Hive2Vertex) :
    hive2TruncDist w (tersquareVert (.branch i) (.branch j) x y) ≤ 2 ↔
      hive1Sector (w 0) = i ∧ hive1Sector (w 1) = j := by
  constructor
  · intro hle; rw [hive2TruncDist_def] at hle; split_ifs at hle with hcoord
    · have h0 := hcoord 0; have h1 := hcoord 1
      rw [SimpleGraph.dist_comm, tersquareVert_zero] at h0
      rw [SimpleGraph.dist_comm, tersquareVert_one] at h1
      exact ⟨(hive1Graph_dist_branch_le_one_iff hx (w 0)).mp h0,
        (hive1Graph_dist_branch_le_one_iff hy (w 1)).mp h1⟩
    · omega
  · rintro ⟨hw0, hw1⟩
    have hcoord : ∀ k : Fin 2,
        hive1Graph.dist (w k) (tersquareVert (.branch i) (.branch j) x y k) ≤ 1 := fun k ↦ by
      fin_cases k
      · change hive1Graph.dist (w 0) (tersquareVert (.branch i) (.branch j) x y 0) ≤ 1
        rw [SimpleGraph.dist_comm, tersquareVert_zero]
        exact (hive1Graph_dist_branch_le_one_iff hx (w 0)).mpr hw0
      · change hive1Graph.dist (w 1) (tersquareVert (.branch i) (.branch j) x y 1) ≤ 1
        rw [SimpleGraph.dist_comm, tersquareVert_one]
        exact (hive1Graph_dist_branch_le_one_iff hy (w 1)).mpr hw1
    rw [hive2TruncDist_def]; split_ifs
    change (SimpleGraph.boxPower 2 hive1Graph).dist w _ ≤ 2
    rw [boxPower_def, dist_piBoxProd (fun _ ↦ connected_hive1Graph), Fin.sum_univ_two]
    have := hcoord 0; have := hcoord 1; omega

/-- Outside the `(i, j)`-th corner tersquare, every vertex has truncated distance `3` to any
vertex of `yellowCycle i j`. -/
lemma hive2TruncDist_yellowCycle_eq_three {i j x y : Fin 3} (hx : x ≠ i) (hy : y ≠ j)
    {w : Hive2Vertex} (hw : ¬ (hive1Sector (w 0) = i ∧ hive1Sector (w 1) = j)) :
    hive2TruncDist w (tersquareVert (.branch i) (.branch j) x y) = 3 := by
  have hnot := mt (hive2TruncDist_yellowCycle_le_two_iff hx hy w).mp hw
  have hle := hive2TruncDist_le_three w (tersquareVert (.branch i) (.branch j) x y)
  omega

/-- Every singleton `{v}` with `v ∈ yellowCycle i j` has truncated $2$-sphere equal to the
corner tersquare `[^{xy}_{ij}]`. -/
theorem graphTruncSphere_singleton_yellowCycle {i j x y : Fin 3} (hx : x ≠ i) (hy : y ≠ j) :
    graphTruncSphere hive2TruncDist {tersquareVert (.branch i) (.branch j) x y} 2 =
      tersquareSet (.branch i) (.branch j) := by
  ext w; simp only [mem_graphTruncSphere, Set.mem_singleton_iff, exists_eq_left,
    hive2TruncDist_yellowCycle_le_two_iff hx hy w, mem_tersquareSet]
  constructor
  · rintro ⟨hw0, hw1⟩
    obtain ⟨a, ha⟩ := (mem_range_hive1TriVertex_branch_iff i (w 0)).mpr hw0
    obtain ⟨b, hb⟩ := (mem_range_hive1TriVertex_branch_iff j (w 1)).mpr hw1
    exact ⟨a, b, funext fun k ↦ by fin_cases k <;> simp [ha, hb]⟩
  · rintro ⟨a, b, rfl⟩; simp

/-- The vertex chosen in `yellowCycle p.1 p.2` by choice map `c : Fin 3 × Fin 3 → Fin 2 × Fin 2`. -/
def novelChoiceVert (c : Fin 3 × Fin 3 → Fin 2 × Fin 2) (p : Fin 3 × Fin 3) : Hive2Vertex :=
  tersquareVert (.branch p.1) (.branch p.2) (otherFin3 p.1 (c p).1) (otherFin3 p.2 (c p).2)

/-- The $9$-vertex isolated $2$-PTMC in $[[\emptyset]]$ obtained by selecting one vertex from
each of the nine yellow $4$-cycles via `c`. -/
def novelIsolatedCode (c : Fin 3 × Fin 3 → Fin 2 × Fin 2) : Finset Hive2Vertex :=
  Finset.univ.image (novelChoiceVert c)

lemma novelChoiceVert_sector (c : Fin 3 × Fin 3 → Fin 2 × Fin 2) (p : Fin 3 × Fin 3) :
    hive1Sector (novelChoiceVert c p 0) = p.1 ∧ hive1Sector (novelChoiceVert c p 1) = p.2 := by
  simp [novelChoiceVert]

lemma novelChoiceVert_injective (c : Fin 3 × Fin 3 → Fin 2 × Fin 2) :
    Function.Injective (novelChoiceVert c) := fun p q h ↦ by
  simpa [novelChoiceVert] using
    congrArg (fun v : Hive2Vertex ↦ (hive1Sector (v 0), hive1Sector (v 1))) h

/-- Every choice function `c : Fin 3 × Fin 3 → Fin 2 × Fin 2` yields an isolated $2$-PTMC
`novelIsolatedCode c` in `hive2Graph` ($[[\emptyset]]$). -/
theorem isGraphIsolatedTPTMC_novelIsolatedCode (c : Fin 3 × Fin 3 → Fin 2 × Fin 2) :
    IsGraphIsolatedTPTMC hive2Graph hive2TruncDist 2 (novelIsolatedCode c : Set Hive2Vertex) := by
  refine isGraphIsolatedTPTMC_of_existsUnique_le (by decide) ?_ ?_
  · intro u hu v hv huv hadj
    rw [Finset.mem_coe, novelIsolatedCode, Finset.mem_image] at hu hv
    obtain ⟨p, -, rfl⟩ := hu; obtain ⟨q, -, rfl⟩ := hv
    have hpq : p ≠ q := fun h ↦ huv (congrArg (novelChoiceVert c) h)
    have hle2 : hive2TruncDist (novelChoiceVert c p) (novelChoiceVert c q) ≤ 2 :=
      (hive2TruncDist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
    dsimp only [novelChoiceVert] at hle2
    have hsec := (hive2TruncDist_yellowCycle_le_two_iff (otherFin3_ne q.1 (c q).1)
      (otherFin3_ne q.2 (c q).2) (novelChoiceVert c p)).mp hle2
    rw [(novelChoiceVert_sector c p).1, (novelChoiceVert_sector c p).2] at hsec
    exact hpq (Prod.ext hsec.1 hsec.2)
  · intro u; let p : Fin 3 × Fin 3 := (hive1Sector (u 0), hive1Sector (u 1))
    refine ⟨novelChoiceVert c p,
      ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ p)),
        (hive2TruncDist_yellowCycle_le_two_iff (otherFin3_ne p.1 (c p).1)
          (otherFin3_ne p.2 (c p).2) u).mpr ⟨rfl, rfl⟩⟩, fun s ⟨hs, hds⟩ ↦ ?_⟩
    rw [Finset.mem_coe, novelIsolatedCode, Finset.mem_image] at hs; obtain ⟨q, -, rfl⟩ := hs
    have hsec := (hive2TruncDist_yellowCycle_le_two_iff (otherFin3_ne q.1 (c q).1)
      (otherFin3_ne q.2 (c q).2) u).mp hds
    rw [show q = p from Prod.ext hsec.1.symm hsec.2.symm]

/-- Distinct choice functions `c₁ ≠ c₂` produce distinct isolated $2$-PTMCs in $[[\emptyset]]$. -/
theorem novelIsolatedCode_injective :
    Function.Injective (fun c ↦ (novelIsolatedCode c : Set Hive2Vertex)) := by
  intro c₁ c₂ hEq; funext p
  change (novelIsolatedCode c₁ : Set Hive2Vertex) = (novelIsolatedCode c₂ : Set Hive2Vertex) at hEq
  have hmem : novelChoiceVert c₁ p ∈ (novelIsolatedCode c₂ : Set Hive2Vertex) := by
    rw [← hEq]; exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  rw [Finset.mem_coe, novelIsolatedCode, Finset.mem_image] at hmem; obtain ⟨q, -, hq⟩ := hmem
  have hs := congrArg (fun v : Hive2Vertex ↦ (hive1Sector (v 0), hive1Sector (v 1))) hq
  simp only [novelChoiceVert, tersquareVert_zero, tersquareVert_one, hive1Sector_branch] at hs
  have hqp : q = p := Prod.ext (congrArg Prod.fst hs) (congrArg Prod.snd hs); subst hqp
  have hv0 := congrFun hq 0; have hv1 := congrFun hq 1
  simp only [novelChoiceVert, tersquareVert_zero, tersquareVert_one] at hv0 hv1
  exact Prod.ext
    (otherFin3_injective q.1 (hive1TriVertex_injective (.branch q.1) hv0)).symm
    (otherFin3_injective q.2 (hive1TriVertex_injective (.branch q.2) hv1)).symm

/-- There exist $4^9 = 262{,}144$ distinct isolated $2$-PTMCs in the $2$-hive
$[[\emptyset]] \subset \Gamma_2$. -/
theorem novel :
    ∃ F : Fin 262144 → Set Hive2Vertex,
      Function.Injective F ∧
      ∀ k : Fin 262144, IsGraphIsolatedTPTMC hive2Graph hive2TruncDist 2 (F k) := by
  have hcard : Fintype.card (Fin 3 × Fin 3 → Fin 2 × Fin 2) = 262144 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]; norm_num
  let e := (Fintype.equivFinOfCardEq hcard).symm
  exact ⟨fun k ↦ (novelIsolatedCode (e k) : Set Hive2Vertex),
    novelIsolatedCode_injective.comp e.injective, fun k ↦ isGraphIsolatedTPTMC_novelIsolatedCode _⟩

/-- Cardinality lower bound for isolated $2$-PTMCs in $[[\emptyset]]$: at least $262{,}144$
distinct codes exist. -/
theorem card_isolated_two_ptmc_hive2_ge :
    262144 ≤
      Nat.card { S : Set Hive2Vertex // IsGraphIsolatedTPTMC hive2Graph hive2TruncDist 2 S } := by
  obtain ⟨F, hF_inj, hF_ptmc⟩ := novel
  let f :
      Fin 262144 → { S : Set Hive2Vertex // IsGraphIsolatedTPTMC hive2Graph hive2TruncDist 2 S } :=
    fun k ↦ ⟨F k, hF_ptmc k⟩
  simpa using Nat.card_le_card_of_injective f fun _ _ h ↦ hF_inj (congrArg Subtype.val h)

end NovelTwoPTMC

/-! ### 3. Yellow-Cycle Sphere Partition and Impossibility of Strict $Q_2^2$-Components -/

section YellowCycleAndImpossibility

/-- Union of the nine external ("yellow-faced") $4$-cycles in the $2$-hive $[[\emptyset]]$. -/
def yellowCyclesUnion : Set Hive2Vertex :=
  ⋃ (i : Fin 3) (j : Fin 3), yellowCycle i j

/-- Definitional unfolding of `yellowCyclesUnion`. -/
lemma yellowCyclesUnion_def :
    yellowCyclesUnion = ⋃ (i : Fin 3) (j : Fin 3), yellowCycle i j := rfl

@[simp, grind =]
lemma mem_yellowCyclesUnion {v : Hive2Vertex} :
    v ∈ yellowCyclesUnion ↔ ∃ i j : Fin 3, v ∈ yellowCycle i j := by simp [yellowCyclesUnion_def]

private lemma yellowCycle_sector {i j : Fin 3} {v : Hive2Vertex} (hv : v ∈ yellowCycle i j) :
    hive1Sector (v 0) = i ∧ hive1Sector (v 1) = j := by obtain ⟨x, y, _, _, rfl⟩ := hv; simp

private lemma yellowCycle_adj_sector {i₁ j₁ i₂ j₂ : Fin 3} {u v : Hive2Vertex}
    (hu : u ∈ yellowCycle i₁ j₁) (hv : v ∈ yellowCycle i₂ j₂) (hadj : hive2Graph.Adj u v) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  obtain ⟨x, y, hx, hy, rfl⟩ := hv
  have hle2 : hive2TruncDist u (tersquareVert (.branch i₂) (.branch j₂) x y) ≤ 2 :=
    (hive2TruncDist_eq_one_iff_adj.mpr hadj).le.trans (by decide)
  have hsec := (hive2TruncDist_yellowCycle_le_two_iff hx hy u).mp hle2
  rw [(yellowCycle_sector hu).1, (yellowCycle_sector hu).2] at hsec; exact hsec

/-- Graph isomorphism between $Q_2^2$ (`hypercubeGraph 2`) and the `(i, j)`-th yellow $4$-cycle
induced in `hive2Graph`. -/
def yellowCycleIso (i j : Fin 3) :
    SimpleGraph.hypercubeGraph 2 ≃g hive2Graph.induce (yellowCycle i j) where
  toFun b := ⟨tersquareVert (.branch i) (.branch j)
      (otherFin3 i (if b 0 then 1 else 0)) (otherFin3 j (if b 1 then 1 else 0)),
    ⟨_, _, otherFin3_ne i _, otherFin3_ne j _, rfl⟩⟩
  invFun u k :=
    decide ((u.1 k).1.1.head (u.1 k).1.2.1 = otherFin3 (if k = 0 then i else j) 1)
  left_inv b := funext fun k ↦ by
    fin_cases k
    · change decide ((hive1TriVertex (.branch i) (otherFin3 i (if b 0 then 1 else 0))).1.1.head _ =
        otherFin3 i 1) = b 0
      rw [show (hive1TriVertex (.branch i) (otherFin3 i (if b 0 then 1 else 0))).1.1.head _ =
        otherFin3 i (if b 0 then 1 else 0) from triVertex_head (Hive1Tri.branch i).toTriNode _]
      cases b 0 <;> simp [(otherFin3_lt i).ne]
    · change decide ((hive1TriVertex (.branch j) (otherFin3 j (if b 1 then 1 else 0))).1.1.head _ =
        otherFin3 j 1) = b 1
      rw [show (hive1TriVertex (.branch j) (otherFin3 j (if b 1 then 1 else 0))).1.1.head _ =
        otherFin3 j (if b 1 then 1 else 0) from triVertex_head (Hive1Tri.branch j).toTriNode _]
      cases b 1 <;> simp [(otherFin3_lt j).ne]
  right_inv u := Subtype.ext <| by
    obtain ⟨x, y, hx, hy, hu⟩ := u.2
    obtain ⟨a, ha⟩ := otherFin3_surj i x hx; obtain ⟨b, hb⟩ := otherFin3_surj j y hy
    have hu0 : u.1 0 = hive1TriVertex (.branch i) (otherFin3 i a) := by
      rw [hu, tersquareVert_zero, ha]
    have hu1 : u.1 1 = hive1TriVertex (.branch j) (otherFin3 j b) := by
      rw [hu, tersquareVert_one, hb]
    have h0 : decide ((u.1 0).1.1.head (u.1 0).1.2.1 = otherFin3 i 1) = decide (a = 1) := by
      congr 1
      have hh : (hive1TriVertex (.branch i) (otherFin3 i a)).1.1.head
          (hive1TriVertex (.branch i) (otherFin3 i a)).1.2.1 = otherFin3 i a :=
        triVertex_head (Hive1Tri.branch i).toTriNode _
      simp only [hu0, hh]; exact propext (otherFin3_injective i).eq_iff
    have h1 : decide ((u.1 1).1.1.head (u.1 1).1.2.1 = otherFin3 j 1) = decide (b = 1) := by
      congr 1
      have hh : (hive1TriVertex (.branch j) (otherFin3 j b)).1.1.head
          (hive1TriVertex (.branch j) (otherFin3 j b)).1.2.1 = otherFin3 j b :=
        triVertex_head (Hive1Tri.branch j).toTriNode _
      simp only [hu1, hh]; exact propext (otherFin3_injective j).eq_iff
    refine funext fun k ↦ ?_; fin_cases k
    · change hive1TriVertex (.branch i) (otherFin3 i (if decide
        ((u.1 0).1.1.head (u.1 0).1.2.1 = otherFin3 i 1) then 1 else 0)) = u.1 0
      rw [h0, hu0]; fin_cases a <;> rfl
    · change hive1TriVertex (.branch j) (otherFin3 j (if decide
        ((u.1 1).1.1.head (u.1 1).1.2.1 = otherFin3 j 1) then 1 else 0)) = u.1 1
      rw [h1, hu1]; fin_cases b <;> rfl
  map_rel_iff' {b₁ b₂} := by
    change hive2Graph.Adj
        (tersquareVert (.branch i) (.branch j)
          (otherFin3 i (if b₁ 0 then 1 else 0)) (otherFin3 j (if b₁ 1 then 1 else 0)))
        (tersquareVert (.branch i) (.branch j)
          (otherFin3 i (if b₂ 0 then 1 else 0)) (otherFin3 j (if b₂ 1 then 1 else 0))) ↔
      (hypercubeGraph 2).Adj b₁ b₂
    have heq : ∀ m (u v : Bool),
        otherFin3 m (if u then 1 else 0) = otherFin3 m (if v then 1 else 0) ↔ u = v := by
      intro m u v; rw [(otherFin3_injective m).eq_iff]; cases u <;> cases v <;> decide
    simp only [hive2Graph_adj, hypercubeGraph_adj, Fin.exists_fin_two, Fin.forall_fin_two,
      tersquareVert_zero, tersquareVert_one, hive1TriVertex_adj_iff,
      (hive1TriVertex_injective (.branch i)).eq_iff,
      (hive1TriVertex_injective (.branch j)).eq_iff, ne_eq, heq i, heq j]

/-- Canonical representative of the `(p.1, p.2)`-th yellow $4$-cycle in `yellowCyclesUnion`. -/
def yellowRep (p : Fin 3 × Fin 3) : ↥yellowCyclesUnion :=
  ⟨tersquareVert (.branch p.1) (.branch p.2) (otherFin3 p.1 0) (otherFin3 p.2 0),
    mem_yellowCyclesUnion.mpr ⟨p.1, p.2, otherFin3 p.1 0, otherFin3 p.2 0,
      otherFin3_ne p.1 0, otherFin3_ne p.2 0, rfl⟩⟩

/-- Canonical bijection identifying the connected components of `hive2Graph[yellowCyclesUnion]`
with `Fin 3 × Fin 3`. -/
def yellowCompEquiv :
    (hive2Graph.induce yellowCyclesUnion).ConnectedComponent ≃ Fin 3 × Fin 3 where
  toFun := ConnectedComponent.lift (fun u ↦ (hive1Sector (u.1 0), hive1Sector (u.1 1)))
    fun u v p hp ↦ by
      clear hp; induction p with
      | nil => rfl
      | @cons x y z hxy q ih =>
        obtain ⟨ix, jx, hx⟩ := mem_yellowCyclesUnion.mp x.2
        obtain ⟨iy, jy, hy⟩ := mem_yellowCyclesUnion.mp y.2
        obtain ⟨rfl, rfl⟩ := yellowCycle_adj_sector hx hy hxy
        have hsx := yellowCycle_sector hx; have hsy := yellowCycle_sector hy
        exact (show (hive1Sector (x.1 0), hive1Sector (x.1 1)) =
          (hive1Sector (y.1 0), hive1Sector (y.1 1)) by rw [hsx.1, hsx.2, hsy.1, hsy.2]).trans ih
  invFun p := (hive2Graph.induce yellowCyclesUnion).connectedComponentMk (yellowRep p)
  left_inv C := by
    refine C.ind fun u ↦ ?_; obtain ⟨i, j, hu⟩ := mem_yellowCyclesUnion.mp u.2
    have hsec := yellowCycle_sector hu; dsimp only
    rw [ConnectedComponent.lift_mk, hsec.1, hsec.2, ConnectedComponent.eq]
    have hrep : (yellowRep (i, j)).1 ∈ yellowCycle i j :=
      ⟨otherFin3 i 0, otherFin3 j 0, otherFin3_ne i 0, otherFin3_ne j 0, rfl⟩
    let u' : ↥(yellowCycle i j) := ⟨u.1, hu⟩
    let r' : ↥(yellowCycle i j) := ⟨(yellowRep (i, j)).1, hrep⟩
    obtain ⟨p⟩ := (connected_hypercubeGraph 2) ((yellowCycleIso i j).symm r')
      ((yellowCycleIso i j).symm u')
    let f : SimpleGraph.hypercubeGraph 2 →g hive2Graph.induce yellowCyclesUnion :=
      { toFun := fun b ↦ ⟨((yellowCycleIso i j) b).1,
          mem_yellowCyclesUnion.mpr ⟨i, j, ((yellowCycleIso i j) b).2⟩⟩
        map_rel' := fun h ↦ ((yellowCycleIso i j).map_rel_iff).mpr h }
    have h1 : f ((yellowCycleIso i j).symm r') = yellowRep (i, j) := Subtype.ext <| by
      change ((yellowCycleIso i j) ((yellowCycleIso i j).symm r')).1 = (yellowRep (i, j)).1
      rw [(yellowCycleIso i j).apply_symm_apply r']
    have h2 : f ((yellowCycleIso i j).symm u') = u := Subtype.ext <| by
      change ((yellowCycleIso i j) ((yellowCycleIso i j).symm u')).1 = u.1
      rw [(yellowCycleIso i j).apply_symm_apply u']
    exact ⟨(p.map f).copy h1 h2⟩
  right_inv p := by dsimp only; rw [ConnectedComponent.lift_mk]; simp [yellowRep]

private lemma inducedCompVerts_yellowCyclesUnion (p : Fin 3 × Fin 3) :
    inducedCompVerts yellowCyclesUnion (yellowCompEquiv.symm p) = yellowCycle p.1 p.2 := by
  ext v; rw [mem_inducedCompVerts]; constructor
  · rintro ⟨hv, hC⟩
    have hEq := congrArg yellowCompEquiv hC; rw [yellowCompEquiv.apply_symm_apply] at hEq
    have hEq' : (hive1Sector (v 0), hive1Sector (v 1)) = p := hEq
    obtain ⟨i, j, hvij⟩ := mem_yellowCyclesUnion.mp hv; have hsec := yellowCycle_sector hvij
    rwa [← (hsec.1.symm.trans (congrArg Prod.fst hEq')),
      ← (hsec.2.symm.trans (congrArg Prod.snd hEq'))]
  · intro hv; refine ⟨mem_yellowCyclesUnion.mpr ⟨p.1, p.2, hv⟩, ?_⟩
    rw [← yellowCompEquiv.apply_eq_iff_eq, yellowCompEquiv.apply_symm_apply]
    have hsec := yellowCycle_sector hv; exact Prod.ext hsec.1 hsec.2

/-- **Sphere partition of the nine external $4$-cycles in $[[\emptyset]]$**: for the $36$-vertex
union `yellowCyclesUnion`:
1. Every connected component of `hive2Graph[yellowCyclesUnion]` is isomorphic to $Q_2^2$ and equals
   `yellowCycle i j` for a unique `(i, j) : Fin 3 × Fin 3`.
2. The truncated $2$-spheres of its components are the nine corner tersquares and partition
   `Hive2Vertex`. -/
theorem yellowCycle_sphere_partition_hive2 :
    (∀ C : (hive2Graph.induce yellowCyclesUnion).ConnectedComponent,
      Nonempty (SimpleGraph.hypercubeGraph 2 ≃g
        hive2Graph.induce (inducedCompVerts yellowCyclesUnion C)) ∧
      ∃! p : Fin 3 × Fin 3, inducedCompVerts yellowCyclesUnion C = yellowCycle p.1 p.2) ∧
    (∀ i j : Fin 3,
      graphTruncSphere hive2TruncDist
          (inducedCompVerts yellowCyclesUnion (yellowCompEquiv.symm (i, j))) 2 =
        tersquareSet (.branch i) (.branch j)) ∧
    (∀ u : Hive2Vertex,
      ∃! C : (hive2Graph.induce yellowCyclesUnion).ConnectedComponent,
        u ∈ graphTruncSphere hive2TruncDist
          (inducedCompVerts yellowCyclesUnion C) 2) := by
  refine ⟨fun C ↦ ?_, fun i j ↦ ?_, fun u ↦ ?_⟩
  · let p := yellowCompEquiv C
    have hC : C = yellowCompEquiv.symm p := (yellowCompEquiv.symm_apply_apply C).symm
    have hverts : inducedCompVerts yellowCyclesUnion C = yellowCycle p.1 p.2 := by
      rw [hC, inducedCompVerts_yellowCyclesUnion]
    refine ⟨⟨by rw [hverts]; exact yellowCycleIso p.1 p.2⟩, ⟨p, hverts, fun q hq ↦ ?_⟩⟩
    have hmem : (yellowRep q).1 ∈ yellowCycle q.1 q.2 :=
      ⟨otherFin3 q.1 0, otherFin3 q.2 0, otherFin3_ne q.1 0, otherFin3_ne q.2 0, rfl⟩
    rw [← hq, hverts] at hmem; have hsec := yellowCycle_sector hmem
    simp only [yellowRep, tersquareVert_zero, tersquareVert_one, hive1Sector_branch] at hsec
    exact Prod.ext hsec.1 hsec.2
  · rw [inducedCompVerts_yellowCyclesUnion]; ext w
    simp only [mem_graphTruncSphere, mem_yellowCycle, mem_tersquareSet]; constructor
    · rintro ⟨_, ⟨x, y, hx, hy, rfl⟩, hle⟩
      have hsec := (hive2TruncDist_yellowCycle_le_two_iff hx hy w).mp hle
      obtain ⟨a, ha⟩ := (mem_range_hive1TriVertex_branch_iff i (w 0)).mpr hsec.1
      obtain ⟨b, hb⟩ := (mem_range_hive1TriVertex_branch_iff j (w 1)).mpr hsec.2
      exact ⟨a, b, funext fun k ↦ by fin_cases k <;> simp [ha, hb]⟩
    · rintro ⟨a, b, rfl⟩
      refine ⟨tersquareVert (.branch i) (.branch j) (otherFin3 i 0) (otherFin3 j 0),
        ⟨otherFin3 i 0, otherFin3 j 0, otherFin3_ne i 0, otherFin3_ne j 0, rfl⟩,
        (hive2TruncDist_yellowCycle_le_two_iff (otherFin3_ne i 0) (otherFin3_ne j 0) _).mpr
          (by simp)⟩
  · let p : Fin 3 × Fin 3 := (hive1Sector (u 0), hive1Sector (u 1))
    refine ⟨yellowCompEquiv.symm p, ?_, fun C hC ↦ ?_⟩
    · dsimp only; rw [inducedCompVerts_yellowCyclesUnion, mem_graphTruncSphere]
      exact ⟨tersquareVert (.branch p.1) (.branch p.2) (otherFin3 p.1 0) (otherFin3 p.2 0),
        ⟨otherFin3 p.1 0, otherFin3 p.2 0, otherFin3_ne p.1 0, otherFin3_ne p.2 0, rfl⟩,
        (hive2TruncDist_yellowCycle_le_two_iff (otherFin3_ne p.1 0)
          (otherFin3_ne p.2 0) u).mpr ⟨rfl, rfl⟩⟩
    · let q := yellowCompEquiv C
      have hCq : C = yellowCompEquiv.symm q := (yellowCompEquiv.symm_apply_apply C).symm
      rw [hCq, inducedCompVerts_yellowCyclesUnion, mem_graphTruncSphere] at hC
      obtain ⟨v, ⟨x, y, hx, hy, rfl⟩, hle⟩ := hC
      have hsec := (hive2TruncDist_yellowCycle_le_two_iff hx hy u).mp hle
      rw [hCq, show q = p from Prod.ext hsec.1.symm hsec.2.symm]

private def IsStrictTriSuffix (b x : TriVertex) : Prop :=
  ∃ s : List (Fin 3), s ≠ [] ∧ s ++ b.1 = x.1

private lemma not_isStrictTriSuffix_of_length_le {b x : TriVertex} (h : x.1.length ≤ b.1.length) :
    ¬ IsStrictTriSuffix b x := by
  rintro ⟨s, hsne, hs⟩
  have hlen := congrArg List.length hs
  rw [List.length_append] at hlen
  have hpos := List.length_pos_iff.mpr hsne
  omega

private lemma isStrictTriSuffix_of_tail_eq {b x : TriVertex} (h : x.1.tail = b.1) :
    IsStrictTriSuffix b x := by
  rcases x with ⟨l, hlne, hlch⟩
  cases l with
  | nil => exact False.elim (hlne rfl)
  | cons c t => simp only [List.tail_cons] at h; exact ⟨[c], List.cons_ne_nil c [], by simp [h]⟩

private lemma isStrictTriSuffix_adj {b x y : TriVertex} (hx : IsStrictTriSuffix b x)
    (hadj : triTree.Adj x y) : y = b ∨ IsStrictTriSuffix b y := by
  obtain ⟨s, hsne, hs⟩ := hx
  cases s with
  | nil => exact False.elim (hsne rfl)
  | cons a s' =>
    have hxtail : x.1.tail = s' ++ b.1 := by
      have hx' : x.1 = a :: (s' ++ b.1) := by simpa using hs.symm
      rw [hx', List.tail_cons]
    rcases y with ⟨ly, hyne, _⟩; cases ly with
    | nil => exact False.elim (hyne rfl)
    | cons d ty =>
      rcases hadj with ⟨_, h1 | h2 | h3⟩
      · have hty : ty = s' ++ b.1 := by simpa [hxtail] using h1.symm
        exact Or.inr ⟨[d] ++ s', List.cons_ne_nil d s', by simp [hty]⟩
      · have hyeq : d :: ty = s' ++ b.1 := h2.symm.trans hxtail
        cases s' with
        | nil => exact Or.inl (Subtype.ext (by simpa using hyeq))
        | cons e s'' => exact Or.inr ⟨e :: s'', List.cons_ne_nil e s'', hyeq.symm⟩
      · have hty : ty = (a :: s') ++ b.1 := by simpa [hs] using h3.symm
        exact Or.inr ⟨d :: a :: s', List.cons_ne_nil d (a :: s'),
          by simpa using congrArg (d :: ·) hty.symm⟩

private lemma triTree_adj_length_le_of_tail_ne {b u : TriVertex} (h : triTree.Adj b u)
    (hne : u.1.tail ≠ b.1) : u.1.length ≤ b.1.length := by
  rcases h with ⟨_, h1 | h2 | h3⟩
  · have hl := congrArg List.length h1; rw [List.length_tail, List.length_tail] at hl
    have hpb := List.length_pos_iff.mpr b.2.1; have hpu := List.length_pos_iff.mpr u.2.1; omega
  · have hl := congrArg List.length h2; rw [List.length_tail] at hl
    have hpb := List.length_pos_iff.mpr b.2.1; omega
  · exact False.elim (hne h3.symm)

private lemma mem_triNodeParent_of_tail_ne {b u : TriVertex} (h : triTree.Adj b u)
    (hne : u.1.tail ≠ b.1) : u ∈ Set.range (triVertex (triNodeParent b)) := by
  rw [triVertex_mem_iff, triNodeParent_val]
  rcases h with ⟨_, h1 | h2 | h3⟩
  · exact Or.inr h1.symm
  · exact Or.inl h2.symm
  · exact False.elim (hne h3.symm)

private lemma triTree_wedge_tail_cases {a b c : TriVertex} (hab : triTree.Adj a b)
    (hbc : triTree.Adj b c) (hac_ne : a ≠ c) (hac_nadj : ¬ triTree.Adj a c) :
    (c.1.tail = b.1 ∧ a.1.length ≤ b.1.length) ∨ (a.1.tail = b.1 ∧ c.1.length ≤ b.1.length) := by
  by_cases hcb : c.1.tail = b.1
  · refine Or.inl ⟨hcb, triTree_adj_length_le_of_tail_ne hab.symm fun hab' ↦ ?_⟩
    obtain ⟨ca, hca⟩ := (triVertex_mem_iff (triNodeSelf b) a).mpr (Or.inr hab')
    obtain ⟨cc, hcc⟩ := (triVertex_mem_iff (triNodeSelf b) c).mpr (Or.inr hcb)
    exact hac_nadj (hca ▸ hcc ▸ ((triVertex_adj_iff (triNodeSelf b)).mpr
      fun h ↦ hac_ne (hca.symm.trans (h ▸ hcc))))
  · by_cases hab' : a.1.tail = b.1
    · exact Or.inr ⟨hab', triTree_adj_length_le_of_tail_ne hbc hcb⟩
    · exfalso
      obtain ⟨ca, hca⟩ := mem_triNodeParent_of_tail_ne hab.symm hab'
      obtain ⟨cc, hcc⟩ := mem_triNodeParent_of_tail_ne hbc hcb
      exact hac_nadj (hca ▸ hcc ▸ ((triVertex_adj_iff (triNodeParent b)).mpr
        fun h ↦ hac_ne (hca.symm.trans (h ▸ hcc))))

/-- `triTree` ($T_1$) contains no induced $4$-cycle. -/
theorem triTree_no_induced_C4 {a b c d : TriVertex} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : triTree.Adj a b) (hbc : triTree.Adj b c) (hcd : triTree.Adj c d)
    (hda : triTree.Adj d a) (hnac : ¬ triTree.Adj a c) (_ : ¬ triTree.Adj b d) : False := by
  rcases triTree_wedge_tail_cases hab hbc hac hnac with ⟨hcb, hal⟩ | ⟨hab', hcl⟩
  · have hsd := (isStrictTriSuffix_adj (isStrictTriSuffix_of_tail_eq hcb) hcd).resolve_left hbd.symm
    exact not_isStrictTriSuffix_of_length_le hal
      ((isStrictTriSuffix_adj hsd hda).resolve_left hab.ne)
  · have hsd :=
      (isStrictTriSuffix_adj (isStrictTriSuffix_of_tail_eq hab') hda.symm).resolve_left hbd.symm
    exact not_isStrictTriSuffix_of_length_le hcl
      ((isStrictTriSuffix_adj hsd hcd.symm).resolve_left hbc.ne')

/-- `hive1Graph` (the $1$-hive) contains no induced $4$-cycle. -/
theorem hive1Graph_no_induced_C4 {a b c d : Hive1Vertex} (hac : a ≠ c) (hbd : b ≠ d)
    (hab : hive1Graph.Adj a b) (hbc : hive1Graph.Adj b c) (hcd : hive1Graph.Adj c d)
    (hda : hive1Graph.Adj d a) (hnac : ¬ hive1Graph.Adj a c) (hnbd : ¬ hive1Graph.Adj b d) :
    False :=
  triTree_no_induced_C4 (fun h ↦ hac (Subtype.ext h)) (fun h ↦ hbd (Subtype.ext h))
    hab hbc hcd hda hnac hnbd

private lemma boxPower_two_adj_iff {W : Type*} {H : SimpleGraph W} {u v : Fin 2 → W} :
    (SimpleGraph.boxPower 2 H).Adj u v ↔
      (H.Adj (u 0) (v 0) ∧ u 1 = v 1) ∨ (H.Adj (u 1) (v 1) ∧ u 0 = v 0) := by
  rw [boxPower_def, piBoxProd_adj]; constructor
  · rintro ⟨i, hadj, heq⟩; fin_cases i
    · exact Or.inl ⟨hadj, heq 1 (by decide)⟩
    · exact Or.inr ⟨hadj, heq 0 (by decide)⟩
  · rintro (⟨hadj, heq⟩ | ⟨hadj, heq⟩)
    · exact ⟨0, hadj, fun j hj ↦ by fin_cases j <;> [exact False.elim (hj rfl); exact heq]⟩
    · exact ⟨1, hadj, fun j hj ↦ by fin_cases j <;> [exact heq; exact False.elim (hj rfl)]⟩

private lemma exists_coord_zero_edge_of_hypercube_emb {W : Type*} {H : SimpleGraph W}
    (hnoC4 : ∀ a b c d : W, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a →
      ¬ H.Adj a c → ¬ H.Adj b d → False)
    (e : SimpleGraph.hypercubeGraph 2 ↪g SimpleGraph.boxPower 2 H) :
    ∃ u ∈ Set.range e, ∃ v ∈ Set.range e, H.Adj (u 0) (v 0) ∧ u 1 = v 1 := by
  let q00 : Fin 2 → Bool := ![false, false]; let q10 : Fin 2 → Bool := ![true, false]
  let q11 : Fin 2 → Bool := ![true, true];  let q01 : Fin 2 → Bool := ![false, true]
  have h01 : (hypercubeGraph 2).Adj q00 q10 := ⟨0, by decide, fun j hj ↦ by
    fin_cases j <;> [exact False.elim (hj rfl); rfl]⟩
  have h12 : (hypercubeGraph 2).Adj q10 q11 := ⟨1, by decide, fun j hj ↦ by
    fin_cases j <;> [rfl; exact False.elim (hj rfl)]⟩
  have h23 : (hypercubeGraph 2).Adj q11 q01 := ⟨0, by decide, fun j hj ↦ by
    fin_cases j <;> [exact False.elim (hj rfl); rfl]⟩
  have h30 : (hypercubeGraph 2).Adj q01 q00 := ⟨1, by decide, fun j hj ↦ by
    fin_cases j <;> [rfl; exact False.elim (hj rfl)]⟩
  have hne02 : q00 ≠ q11 := fun h ↦ by simpa [q00, q11] using congrFun h 0
  have hne13 : q10 ≠ q01 := fun h ↦ by simpa [q10, q01] using congrFun h 0
  have hna02 : ¬ (hypercubeGraph 2).Adj q00 q11 := by
    rintro ⟨i, _, heq⟩; fin_cases i <;>
      [have := heq 1 (by decide); have := heq 0 (by decide)] <;> simp [q00, q11] at this
  have hna13 : ¬ (hypercubeGraph 2).Adj q10 q01 := by
    rintro ⟨i, _, heq⟩; fin_cases i <;>
      [have := heq 1 (by decide); have := heq 0 (by decide)] <;> simp [q10, q01] at this
  rcases boxPower_two_adj_iff.mp (e.map_adj_iff.mpr h01) with ⟨h0, h1⟩ | ⟨e01, c00⟩
  · exact ⟨e q00, ⟨q00, rfl⟩, e q10, ⟨q10, rfl⟩, h0, h1⟩
  · rcases boxPower_two_adj_iff.mp (e.map_adj_iff.mpr h12) with ⟨h0, h1⟩ | ⟨e12, c10⟩
    · exact ⟨e q10, ⟨q10, rfl⟩, e q11, ⟨q11, rfl⟩, h0, h1⟩
    · rcases boxPower_two_adj_iff.mp (e.map_adj_iff.mpr h23) with ⟨h0, h1⟩ | ⟨e23, c20⟩
      · exact ⟨e q11, ⟨q11, rfl⟩, e q01, ⟨q01, rfl⟩, h0, h1⟩
      · rcases boxPower_two_adj_iff.mp (e.map_adj_iff.mpr h30) with ⟨h0, h1⟩ | ⟨e30, _⟩
        · exact ⟨e q01, ⟨q01, rfl⟩, e q00, ⟨q00, rfl⟩, h0, h1⟩
        · exfalso
          have hp02_ne : (e q00) 1 ≠ (e q11) 1 := fun heq ↦ hne02 <| e.injective <|
            funext fun k ↦ by fin_cases k <;> [exact c00.trans c10; exact heq]
          have hp13_ne : (e q10) 1 ≠ (e q01) 1 := fun heq ↦ hne13 <| e.injective <|
            funext fun k ↦ by fin_cases k <;> [exact c10.trans c20; exact heq]
          have hp02_na : ¬ H.Adj ((e q00) 1) ((e q11) 1) := fun hadj ↦
            hna02 (e.map_adj_iff.mp (boxPower_two_adj_iff.mpr (Or.inr ⟨hadj, c00.trans c10⟩)))
          have hp13_na : ¬ H.Adj ((e q10) 1) ((e q01) 1) := fun hadj ↦
            hna13 (e.map_adj_iff.mp (boxPower_two_adj_iff.mpr (Or.inr ⟨hadj, c10.trans c20⟩)))
          exact hnoC4 _ _ _ _ hp02_ne hp13_ne e01 e12 e23 e30 hp02_na hp13_na

private lemma hypercubeGraph_two_triangle_free (a b c : Fin 2 → Bool)
    (hab : (hypercubeGraph 2).Adj a b) (hbc : (hypercubeGraph 2).Adj b c)
    (hca : (hypercubeGraph 2).Adj c a) : False := by
  obtain ⟨col⟩ := isBipartite_hypercubeGraph 2
  have h1v : (col a).1 ≠ (col b).1 := fun h ↦ col.valid hab (Fin.ext h)
  have h2v : (col b).1 ≠ (col c).1 := fun h ↦ col.valid hbc (Fin.ext h)
  have h3v : (col c).1 ≠ (col a).1 := fun h ↦ col.valid hca (Fin.ext h)
  have hc1 := (col a).isLt; have hc2 := (col b).isLt; have hc3 := (col c).isLt; omega

private lemma triTree_third_vertex_of_adj {x₀ x₁ : TriVertex} (h : triTree.Adj x₀ x₁) :
    ∃ x₂ : TriVertex, x₂ ≠ x₀ ∧ x₂ ≠ x₁ ∧ triTree.Adj x₀ x₂ ∧ triTree.Adj x₁ x₂ ∧
      x₂.1.length ≤ max x₀.1.length x₁.1.length := by
  obtain ⟨t, ⟨⟨c₀, hc₀⟩, ⟨c₁, hc₁⟩⟩, -⟩ := existsUnique_triNode_of_adj h
  have hc01 : c₀ ≠ c₁ := fun hEq ↦ h.ne (hc₀.symm.trans (hEq ▸ hc₁))
  let c₂ : Fin 3 := otherFin3 c₀ (if otherFin3 c₀ 0 = c₁ then 1 else 0)
  have hc20 : c₂ ≠ c₀ := otherFin3_ne c₀ _
  have hc21 : c₂ ≠ c₁ := by dsimp only [c₂]; fin_cases c₀ <;> fin_cases c₁ <;> decide
  let x₂ := triVertex t c₂
  have hlen_t : t.1.length + 1 ≤ max x₀.1.length x₁.1.length := by
    have hlen_of : ∀ {x : TriVertex} {c : Fin 3}, triVertex t c = x →
        x.1 = t.1 ∨ x.1.length = t.1.length + 1 := fun {x c} hx ↦
      ((triVertex_mem_iff t x).mp ⟨c, hx⟩).elim Or.inl fun ht ↦ Or.inr <| by
        have hl := congrArg List.length ht; have hp := List.length_pos_iff.mpr x.2.1
        rw [List.length_tail] at hl; omega
    rcases hlen_of hc₀ with hx₀ | hl₀ <;> rcases hlen_of hc₁ with hx₁ | hl₁
    · exact False.elim (h.ne (Subtype.ext (hx₀.trans hx₁.symm)))
    all_goals omega
  have hlen_x2 : x₂.1.length ≤ t.1.length + 1 := by
    rcases (triVertex_mem_iff t x₂).mp ⟨c₂, rfl⟩ with hx₂ | hx₂
    · rw [hx₂]; omega
    · have hl := congrArg List.length hx₂; have hp := List.length_pos_iff.mpr x₂.2.1
      rw [List.length_tail] at hl; omega
  refine ⟨x₂, fun hEq ↦ hc20 (triVertex_injective t (hEq.trans hc₀.symm)),
    fun hEq ↦ hc21 (triVertex_injective t (hEq.trans hc₁.symm)),
    hc₀ ▸ ((triVertex_adj_iff t).mpr hc20.symm), hc₁ ▸ ((triVertex_adj_iff t).mpr hc21.symm),
    hlen_x2.trans hlen_t⟩

private lemma no_c4_comp_in_tptmc_boxPower_two {W : Type*} {H : SimpleGraph W}
    (d : (Fin 2 → W) → (Fin 2 → W) → ℕ) (hd0 : ∀ u v, d u v = 0 ↔ u = v)
    (hd1 : ∀ u v, (SimpleGraph.boxPower 2 H).Adj u v → d u v = 1)
    (hnoC4 : ∀ a b c d : W, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → H.Adj d a →
      ¬ H.Adj a c → ¬ H.Adj b d → False)
    (hthird : ∀ x₀ x₁ : W, H.Adj x₀ x₁ → ∃ x₂ : W, x₂ ≠ x₀ ∧ x₂ ≠ x₁ ∧ H.Adj x₀ x₂ ∧ H.Adj x₁ x₂)
    {t : ℕ} {S : Set (Fin 2 → W)} (hS : IsGraphTPTMC (SimpleGraph.boxPower 2 H) d t S)
    (C : ((SimpleGraph.boxPower 2 H).induce S).ConnectedComponent)
    (hiso : Nonempty (SimpleGraph.hypercubeGraph 2 ≃g
      (SimpleGraph.boxPower 2 H).induce (inducedCompVerts S C))) : False := by
  obtain ⟨iso⟩ := hiso
  let e : SimpleGraph.hypercubeGraph 2 ↪g SimpleGraph.boxPower 2 H :=
    { toFun := fun b ↦ (iso b).1, inj' := fun _ _ h ↦ iso.injective (Subtype.ext h),
      map_rel_iff' := fun {b₁ b₂} ↦ by
        change (SimpleGraph.boxPower 2 H).Adj (iso b₁).1 (iso b₂).1 ↔ (hypercubeGraph 2).Adj b₁ b₂
        exact iso.map_adj_iff }
  obtain ⟨p₀, ⟨b₀, rfl⟩, p₁, ⟨b₁, rfl⟩, hadj₀, heq₁⟩ :=
    exists_coord_zero_edge_of_hypercube_emb hnoC4 e
  have hp₀C := (iso b₀).2; have hp₁C := (iso b₁).2
  have hp₀S := inducedCompVerts_subset S C hp₀C; have hp₁S := inducedCompVerts_subset S C hp₁C
  have hp₀₁_ne : e b₀ ≠ e b₁ := fun h ↦ hadj₀.ne (congrFun h 0)
  have hp₀₁_adj : (SimpleGraph.boxPower 2 H).Adj (e b₀) (e b₁) :=
    boxPower_two_adj_iff.mpr (Or.inl ⟨hadj₀, heq₁⟩)
  obtain ⟨x₂, _, _, hadj02, hadj12⟩ := hthird (e b₀ 0) (e b₁ 0) hadj₀
  let u : Fin 2 → W := ![x₂, e b₀ 1]
  have hu0_adj : (SimpleGraph.boxPower 2 H).Adj u (e b₀) :=
    boxPower_two_adj_iff.mpr (Or.inl ⟨hadj02.symm, rfl⟩)
  have hu1_adj : (SimpleGraph.boxPower 2 H).Adj u (e b₁) :=
    boxPower_two_adj_iff.mpr (Or.inl ⟨hadj12.symm, heq₁⟩)
  have hu_nmem : u ∉ S := by
    intro huS
    have huC : u ∈ inducedCompVerts S C := by
      obtain ⟨_, hmk⟩ := mem_inducedCompVerts.mp hp₀C
      have hu0_ind : ((SimpleGraph.boxPower 2 H).induce S).Adj ⟨u, huS⟩ ⟨e b₀, hp₀S⟩ := hu0_adj
      exact mem_inducedCompVerts.mpr
        ⟨huS, (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hu0_ind).trans hmk⟩
    let bu := iso.symm ⟨u, huC⟩
    have h0 : (iso bu).1 = u := congrArg Subtype.val (iso.apply_symm_apply ⟨u, huC⟩)
    have hbu0 : (hypercubeGraph 2).Adj bu b₀ := by
      rw [← iso.map_adj_iff]; change (SimpleGraph.boxPower 2 H).Adj (iso bu).1 (iso b₀).1
      rw [h0]; exact hu0_adj
    have hbu1 : (hypercubeGraph 2).Adj bu b₁ := by
      rw [← iso.map_adj_iff]; change (SimpleGraph.boxPower 2 H).Adj (iso bu).1 (iso b₁).1
      rw [h0]; exact hu1_adj
    exact hypercubeGraph_two_triangle_free bu b₀ b₁ hbu0 ((iso.map_adj_iff).mp hp₀₁_adj) hbu1.symm
  obtain ⟨s, -, hsuniq⟩ := hS.existsUnique_closest u
  have hmin : ∀ p ∈ S, (SimpleGraph.boxPower 2 H).Adj u p → ∀ s' ∈ S, d u p ≤ d u s' := by
    intro p _ hadj s' hs'; have h1 := hd1 u p hadj
    have hne0 : d u s' ≠ 0 := mt (hd0 u s').mp (fun hEq ↦ hu_nmem (hEq ▸ hs')); omega
  exact hp₀₁_ne ((hsuniq (e b₀) ⟨hp₀S, hmin (e b₀) hp₀S hu0_adj⟩).trans
    (hsuniq (e b₁) ⟨hp₁S, hmin (e b₁) hp₁S hu1_adj⟩).symm)

/-- For every $t \in \mathbb{N}$ and every $t$-PTMC $S$ in $\Gamma_2$, no connected component of
$\Gamma_2[S]$ is isomorphic to $Q_2^2$. -/
theorem no_strict_tptmc_with_c4_gamma2 (t : ℕ) (S : Set (Fin 2 → TriVertex))
    (hS : IsGraphTPTMC (ternaryCompoundGraph 2) ternaryTruncDist t S)
    (C : ((ternaryCompoundGraph 2).induce S).ConnectedComponent) :
    ¬ Nonempty (SimpleGraph.hypercubeGraph 2 ≃g
      (ternaryCompoundGraph 2).induce (inducedCompVerts S C)) :=
  no_c4_comp_in_tptmc_boxPower_two ternaryTruncDist (fun _ _ ↦ ternaryTruncDist_eq_zero_iff)
    (fun _ _ h ↦ ternaryTruncDist_eq_one_iff_adj.mpr h) (fun _ _ _ _ ↦ triTree_no_induced_C4)
    (fun _ _ h ↦ let ⟨x₂, h0, h1, h2, h3, _⟩ := triTree_third_vertex_of_adj h
      ⟨x₂, h0, h1, h2, h3⟩)
    (by simpa [ternaryCompoundGraph_def] using hS) C

/-- For every $t \in \mathbb{N}$ and every $t$-PTMC $S$ in $[[\emptyset]]$, no connected component
of `hive2Graph[S]` is isomorphic to $Q_2^2$. -/
theorem no_c4_comp_in_tptmc_hive2 (t : ℕ) (S : Set Hive2Vertex)
    (hS : IsGraphTPTMC hive2Graph hive2TruncDist t S)
    (C : (hive2Graph.induce S).ConnectedComponent) :
    ¬ Nonempty (SimpleGraph.hypercubeGraph 2 ≃g hive2Graph.induce (inducedCompVerts S C)) :=
  no_c4_comp_in_tptmc_boxPower_two hive2TruncDist (fun _ _ ↦ hive2TruncDist_eq_zero_iff)
    (fun _ _ h ↦ hive2TruncDist_eq_one_iff_adj.mpr h) (fun _ _ _ _ ↦ hive1Graph_no_induced_C4)
    (fun x₀ x₁ h ↦
      let ⟨x₂, h0, h1, h2, h3, hlen⟩ := triTree_third_vertex_of_adj (hive1Graph_adj.mp h)
      ⟨⟨x₂, hlen.trans (max_le x₀.2 x₁.2)⟩, fun he ↦ h0 (congrArg Subtype.val he),
        fun he ↦ h1 (congrArg Subtype.val he), h2, h3⟩)
    hS C

/-- For every $t \in \mathbb{N}$ and every subset $S \subseteq V([[\emptyset]])$, $S$ cannot be a
$t$-PTMC$[Q_2^2]$ in $[[\emptyset]]$. -/
theorem no_strict_tptmc_with_c4_hive2 (t : ℕ) (S : Set Hive2Vertex) :
    ¬ IsGraphTPTMCWithIso hive2Graph hive2TruncDist t (SimpleGraph.hypercubeGraph 2) S := by
  rintro ⟨hS, hC⟩; obtain ⟨u₀⟩ := connected_hive2Graph.nonempty
  obtain ⟨C, -, -⟩ := hS.existsUnique_comp u₀; exact no_c4_comp_in_tptmc_hive2 t S hS C (hC C)

/-- The $36$-vertex union `yellowCyclesUnion` of the nine external $4$-cycles is not a $2$-PTMC in
$[[\emptyset]]$. -/
theorem not_isGraphTPTMC_yellowCyclesUnion :
    ¬ IsGraphTPTMC hive2Graph hive2TruncDist 2 yellowCyclesUnion := by
  intro hS
  refine no_c4_comp_in_tptmc_hive2 2 yellowCyclesUnion hS (yellowCompEquiv.symm (0, 0)) ⟨?_⟩
  rw [inducedCompVerts_yellowCyclesUnion]; exact yellowCycleIso 0 0

/-- For every $t \in \mathbb{N}$ and every subset $S \subseteq V(\Gamma_2)$, $S$ cannot be a
$t$-PTMC$[Q_2^2]$ in $\Gamma_2$. -/
theorem no_strict_tptmc_with_c4_gamma2_global (t : ℕ) (S : Set (Fin 2 → TriVertex)) :
    ¬ IsGraphTPTMCWithIso (ternaryCompoundGraph 2) ternaryTruncDist t
      (SimpleGraph.hypercubeGraph 2) S := by
  rintro ⟨hS, hC⟩; obtain ⟨u₀⟩ := (connected_ternaryCompoundGraph 2).nonempty
  obtain ⟨C, -, -⟩ := hS.existsUnique_comp u₀
  exact no_strict_tptmc_with_c4_gamma2 t S hS C (hC C)

end YellowCycleAndImpossibility

/-! ### 4. Infinite Families of Isolated $n$-PTMCs in $\Gamma_n$ (Theorem `2PTMC` & Conjecture) -/

section InfiniteTernaryPTMC

/-- Four-state local automaton state assigned inductively along words of `TriVertex`. -/
inductive TriCodeState : Type
  | inCode | coveredByParent | coveredBySibling | needsChild
  deriving DecidableEq

private def triChildColor (p : TriVertex) (b : Bool) : Fin 3 :=
  otherFin3 (p.1.head p.2.1) (if b then 0 else 1)

private def triChild (p : TriVertex) (b : Bool) : TriVertex :=
  triVertex (triNodeSelf p) (triChildColor p b)

private lemma triChild_val (p : TriVertex) (b : Bool) :
    (triChild p b).1 = triChildColor p b :: p.1 := by
  rcases p with ⟨l, hlne, hlch⟩; cases l with
  | nil => exact False.elim (hlne rfl)
  | cons a w => exact triVertex_cons_ne hlch (otherFin3_ne a _)

private lemma triChild_adj (p : TriVertex) (b : Bool) : triTree.Adj p (triChild p b) := by
  refine ⟨fun h ↦ ?_, Or.inr (Or.inr ?_)⟩
  · have := congrArg (fun u : TriVertex ↦ u.1.length) h
    rw [triChild_val, List.length_cons] at this; omega
  · rw [triChild_val, List.tail_cons]

/-- The `TriCodeState` assigned to vertex `u : TriVertex` under choice map
`σ : TriVertex → Bool`. -/
def triState (σ : TriVertex → Bool) (u : TriVertex) : TriCodeState :=
  match hu : u.1 with
  | [] => False.elim (u.2.1 hu)
  | [_] => if u.1.head u.2.1 = 0 then .inCode else .coveredBySibling
  | c :: b :: rest =>
    let p : TriVertex :=
      ⟨b :: rest, List.cons_ne_nil _ _, (List.isChain_cons_cons.mp (hu ▸ u.2.2)).2⟩
    match triState σ p with
    | .inCode => .coveredByParent
    | .coveredByParent | .coveredBySibling => .needsChild
    | .needsChild => if c = otherFin3 b (if σ p then 0 else 1) then .inCode else .coveredBySibling
termination_by u.1.length
decreasing_by simp [hu]

private lemma triState_singleton (σ : TriVertex → Bool) (a : Fin 3) (ha) :
    triState σ ⟨[a], ha⟩ = if a = 0 then .inCode else .coveredBySibling := by rw [triState]; rfl

private lemma triState_cons (σ : TriVertex → Bool) (c : Fin 3) (p : TriVertex)
    (_ : c ≠ p.1.head p.2.1) {hu} :
    triState σ ⟨c :: p.1, hu⟩ =
      match triState σ p with
      | .inCode => .coveredByParent
      | .coveredByParent | .coveredBySibling => .needsChild
      | .needsChild => if c = triChildColor p (σ p) then .inCode else .coveredBySibling := by
  rcases p with ⟨l, hpne, _⟩; cases l with
  | nil => exact False.elim (hpne rfl)
  | cons _ _ =>
    conv_lhs => rw [triState]
    rfl

private lemma triState_triChild (σ : TriVertex → Bool) (p : TriVertex) (b : Bool) :
    triState σ (triChild p b) =
      match triState σ p with
      | .inCode => .coveredByParent
      | .coveredByParent | .coveredBySibling => .needsChild
      | .needsChild => if b = σ p then .inCode else .coveredBySibling := by
  have heq : triChild p b = ⟨triChildColor p b :: p.1,
      List.cons_ne_nil _ _, triChild_val p b ▸ (triChild p b).2.2⟩ := Subtype.ext (triChild_val p b)
  rw [heq, triState_cons σ (triChildColor p b) p (otherFin3_ne _ _)]
  cases triState σ p <;> simp only
  have hiff : triChildColor p b = triChildColor p (σ p) ↔ b = σ p := by
    simp only [triChildColor, (otherFin3_injective _).eq_iff]; cases b <;> cases σ p <;> decide
  by_cases hb : b = σ p <;> simp [hiff, hb]

/-- The perfect code on `triTree` ($T_1$) induced by binary choice map `σ : TriVertex → Bool`. -/
def triPerfectCode (σ : TriVertex → Bool) : Set TriVertex := { u | triState σ u = .inCode }

/-- Definitional unfolding of `triPerfectCode`. -/
lemma triPerfectCode_def (σ : TriVertex → Bool) :
    triPerfectCode σ = { u | triState σ u = .inCode } := rfl

@[simp, grind =]
lemma mem_triPerfectCode {σ : TriVertex → Bool} {u : TriVertex} :
    u ∈ triPerfectCode σ ↔ triState σ u = .inCode := Iff.rfl

private lemma mem_triPerfectCode_cons_iff {σ : TriVertex → Bool} {c : Fin 3} {p v : TriVertex}
    (hv : v.1 = c :: p.1) :
    v ∈ triPerfectCode σ ↔ triState σ p = .needsChild ∧ c = triChildColor p (σ p) := by
  have hv' : v = ⟨c :: p.1, List.cons_ne_nil _ _, hv ▸ v.2.2⟩ := Subtype.ext hv
  have hc : c ≠ p.1.head p.2.1 := by
    rcases p with ⟨l, hpne, _⟩; cases l with
    | nil => exact False.elim (hpne rfl)
    | cons _ _ => exact (List.isChain_cons_cons.mp (hv ▸ v.2.2)).1
  rw [hv', mem_triPerfectCode, triState_cons σ c p hc]
  cases triState σ p <;> simp

private lemma triTree_adj_singleton_cases {a : Fin 3} {ha} {v : TriVertex}
    (hv : triTree.Adj ⟨[a], ha⟩ v) :
    (∃ b : Fin 3, b ≠ a ∧ v.1 = [b]) ∨ (∃ d : Fin 3, d ≠ a ∧ v.1 = [d, a]) := by
  rcases v with ⟨lv, hvne, hvch⟩; cases lv with
  | nil => exact False.elim (hvne rfl)
  | cons d tv =>
    rcases hv with ⟨hne, h1 | h2 | h3⟩
    · subst h1; exact Or.inl ⟨d, fun h ↦ hne (Subtype.ext (by simp [h])), rfl⟩
    · exact False.elim (List.cons_ne_nil d tv h2.symm)
    · have htv : tv = [a] := h3.symm; subst htv
      exact Or.inr ⟨d, List.isChain_pair.mp hvch, rfl⟩

private lemma triTree_adj_cons_cases {c : Fin 3} {p v : TriVertex} {hu}
    (hv : triTree.Adj ⟨c :: p.1, hu⟩ v) :
    v = p ∨ (∃ c' : Fin 3, c' ≠ c ∧ v.1 = c' :: p.1) ∨ (∃ d : Fin 3, v.1 = d :: c :: p.1) := by
  rcases v with ⟨lv, hvne, _⟩; cases lv with
  | nil => exact False.elim (hvne rfl)
  | cons d tv =>
    rcases hv with ⟨hne, h1 | h2 | h3⟩
    · subst h1; exact Or.inr (Or.inl ⟨d, fun h ↦ hne (Subtype.ext (by simp [h])), rfl⟩)
    · exact Or.inl (Subtype.ext h2.symm)
    · subst h3; exact Or.inr (Or.inr ⟨d, rfl⟩)

/-- Every choice map `σ : TriVertex → Bool` produces a perfect code `triPerfectCode σ` in
`triTree` ($T_1$). -/
theorem isPerfectCode_triPerfectCode (σ : TriVertex → Bool) :
    triTree.IsPerfectCode (triPerfectCode σ) := by
  rw [SimpleGraph.isPerfectCode_iff_existsUnique_closedNeighborSet]; intro u
  rcases u with ⟨lu, hune, huch⟩; cases lu with
  | nil => exact False.elim (hune rfl)
  | cons c t => cases t with
    | nil =>
      let s₀ : TriVertex := ⟨[0], List.cons_ne_nil _ _, List.isChain_singleton 0⟩
      have hs₀_in : s₀ ∈ triPerfectCode σ := by rw [mem_triPerfectCode, triState_singleton]; rfl
      have huniq : ∀ s : TriVertex, s ∈ triPerfectCode σ →
          ⟨[c], hune, huch⟩ ∈ triTree.closedNeighborSet s → s = s₀ := by
        intro s hs hus; rcases (triTree.mem_closedNeighborSet s _).mp hus with rfl | hadj
        · rw [mem_triPerfectCode, triState_singleton] at hs
          have hc0 : c = 0 := by by_contra h; simp [h] at hs
          exact Subtype.ext (by simp [hc0, s₀])
        · rcases triTree_adj_singleton_cases hadj.symm with ⟨b, _, hs1⟩ | ⟨d, -, hs1⟩
          · have hs' : s = ⟨[b], List.cons_ne_nil _ _, List.isChain_singleton b⟩ := Subtype.ext hs1
            rw [hs', mem_triPerfectCode, triState_singleton] at hs
            have hb0 : b = 0 := by by_contra h; simp [h] at hs
            exact hs'.trans (Subtype.ext (by simp [hb0, s₀]))
          · exfalso; have hp := ((mem_triPerfectCode_cons_iff
              (p := (⟨[c], hune, huch⟩ : TriVertex)) hs1).mp hs).1
            rw [triState_singleton] at hp; split_ifs at hp
      by_cases hc0 : c = 0
      · subst hc0
        exact ⟨s₀, ⟨hs₀_in, triTree.self_mem_closedNeighborSet _⟩, fun s ⟨hs, hus⟩ ↦ huniq s hs hus⟩
      · exact ⟨s₀, ⟨hs₀_in, Or.inr ⟨fun h ↦ hc0 (congrArg (fun x : TriVertex ↦ x.1.head x.2.1)
            h).symm, Or.inl rfl⟩⟩, fun s ⟨hs, hus⟩ ↦ huniq s hs hus⟩
    | cons b rest =>
      let p : TriVertex := ⟨b :: rest, List.cons_ne_nil _ _, (List.isChain_cons_cons.mp huch).2⟩
      have hc : c ≠ p.1.head p.2.1 := (List.isChain_cons_cons.mp huch).1
      let u' : TriVertex := ⟨c :: p.1, hune, huch⟩
      have hchild_uniq : ∀ s : TriVertex, s ∈ triPerfectCode σ →
          u' ∈ triTree.closedNeighborSet s → triState σ p ≠ .inCode →
          triState σ p ≠ .needsChild → s = triChild u' (σ u') := by
        intro s hs hus hp1 hp2
        have hsu : triState σ u' = .needsChild := by
          rw [triState_cons σ c p hc]; cases hsp : triState σ p <;> simp_all
        rcases (triTree.mem_closedNeighborSet s u').mp hus with rfl | hadj
        · simp [mem_triPerfectCode, hsu] at hs
        · rcases triTree_adj_cons_cases hadj.symm with rfl | ⟨c', -, hs1⟩ | ⟨d, hs1⟩
          · exact False.elim (hp1 hs)
          · exact False.elim (hp2 ((mem_triPerfectCode_cons_iff hs1).mp hs).1)
          · have hdeq := ((mem_triPerfectCode_cons_iff (p := u') hs1).mp hs).2
            exact Subtype.ext (hs1.trans (by rw [triChild_val, hdeq]))
      change ∃! s : TriVertex, s ∈ triPerfectCode σ ∧ u' ∈ triTree.closedNeighborSet s
      cases hsp : triState σ p with
      | inCode =>
        have hup : triTree.Adj p u' := ⟨fun h ↦ by
            have := congrArg (fun x : TriVertex ↦ x.1.length) h; simp [u', p] at this,
          Or.inr (Or.inr rfl)⟩
        refine ⟨p, ⟨hsp, Or.inr hup⟩, fun s ⟨hs, hus⟩ ↦ ?_⟩
        rcases (triTree.mem_closedNeighborSet s u').mp hus with rfl | hadj
        · rw [mem_triPerfectCode, triState_cons σ c p hc, hsp] at hs; simp at hs
        · rcases triTree_adj_cons_cases hadj.symm with rfl | ⟨c', -, hs1⟩ | ⟨d, hs1⟩
          · rfl
          · have hbad := ((mem_triPerfectCode_cons_iff hs1).mp hs).1; simp [hsp] at hbad
          · have hbad := ((mem_triPerfectCode_cons_iff (p := u') hs1).mp hs).1
            rw [triState_cons σ c p hc, hsp] at hbad; simp at hbad
      | coveredByParent | coveredBySibling =>
        have hsu : triState σ u' = .needsChild := by rw [triState_cons σ c p hc, hsp]
        refine ⟨triChild u' (σ u'), ⟨?_, Or.inr (triChild_adj u' (σ u')).symm⟩,
          fun s ⟨hs, hus⟩ ↦ hchild_uniq s hs hus (by simp [hsp]) (by simp [hsp])⟩
        rw [mem_triPerfectCode, triState_triChild, hsu]; simp
      | needsChild =>
        by_cases hcch : c = triChildColor p (σ p)
        · have hsu : triState σ u' = .inCode := by rw [triState_cons σ c p hc, hsp]; simp [hcch]
          refine ⟨u', ⟨hsu, triTree.self_mem_closedNeighborSet _⟩, fun s ⟨hs, hus⟩ ↦ ?_⟩
          rcases (triTree.mem_closedNeighborSet s u').mp hus with rfl | hadj
          · rfl
          · exfalso; rcases triTree_adj_cons_cases hadj.symm with rfl | ⟨c', hc'c, hs1⟩ | ⟨d, hs1⟩
            · simp [mem_triPerfectCode, hsp] at hs
            · exact hc'c (((mem_triPerfectCode_cons_iff hs1).mp hs).2.trans hcch.symm)
            · have hbad := ((mem_triPerfectCode_cons_iff (p := u') hs1).mp hs).1; simp [hsu] at hbad
        · have hsu : triState σ u' = .coveredBySibling := by
            rw [triState_cons σ c p hc, hsp]; simp [hcch]
          have hadj_ch : triTree.Adj (triChild p (σ p)) u' := by
            refine ⟨fun h ↦ hcch ?_, Or.inl (by rw [triChild_val]; rfl)⟩
            have hval := congrArg Subtype.val h; rw [triChild_val] at hval
            exact (List.cons.inj hval).1.symm
          refine ⟨triChild p (σ p), ⟨?_, Or.inr hadj_ch⟩, fun s ⟨hs, hus⟩ ↦ ?_⟩
          · rw [mem_triPerfectCode, triState_triChild, hsp]; simp
          · rcases (triTree.mem_closedNeighborSet s u').mp hus with rfl | hadj
            · simp [mem_triPerfectCode, hsu] at hs
            · rcases triTree_adj_cons_cases hadj.symm with rfl | ⟨c', -, hs1⟩ | ⟨d, hs1⟩
              · simp [mem_triPerfectCode, hsp] at hs
              · have hc'eq := ((mem_triPerfectCode_cons_iff hs1).mp hs).2
                exact Subtype.ext (hs1.trans (by rw [triChild_val, hc'eq]))
              · have hbad := ((mem_triPerfectCode_cons_iff (p := u') hs1).mp hs).1
                simp [hsu] at hbad

/-- **Product construction on $\Gamma_n$**: if `0 < n` and each coordinate set `C i` is a perfect
code in `triTree` ($T_1$), then the Cartesian product `Set.pi Set.univ C` is an isolated $n$-PTMC
in $\Gamma_n$ (`ternaryCompoundGraph n`). -/
theorem pi_isGraphIsolatedTPTMC_of_isPerfectCode {n : ℕ} (hn : 0 < n)
    (C : Fin n → Set TriVertex) (hC : ∀ i : Fin n, triTree.IsPerfectCode (C i)) :
    IsGraphIsolatedTPTMC (ternaryCompoundGraph n) ternaryTruncDist n (Set.pi Set.univ C) := by
  refine isGraphIsolatedTPTMC_of_existsUnique_le hn ?_ ?_
  · intro u hu v hv _ hadj
    obtain ⟨i, hadji, -⟩ := ternaryCompoundGraph_adj.mp hadj
    exact (hC i).isIndepSet (hu i (Set.mem_univ i)) (hv i (Set.mem_univ i)) hadji.ne hadji
  · intro u; choose s hs using fun i ↦ (hC i).existsUnique_closedNeighborSet (u i)
    have hcoord : ∀ i : Fin n, triTree.dist (u i) (s i) ≤ 1 := fun i ↦
      dist_triTree_le_one_iff.mpr
        (((triTree.mem_closedNeighborSet (s i) (u i)).mp (hs i).1.2).elim Or.inl
          (fun h ↦ Or.inr h.symm))
    have hle : ternaryTruncDist u s ≤ n := by
      rw [ternaryTruncDist_eq_card_filter_of_dist_le_one hcoord]
      exact (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨s, ⟨fun i _ ↦ (hs i).1.1, hle⟩, fun s' ⟨hs'C, hs'le⟩ ↦ funext fun i ↦ ?_⟩
    have hcoord' : ∀ j : Fin n, triTree.dist (u j) (s' j) ≤ 1 := by
      by_contra hbad; rw [ternaryTruncDist_def] at hs'le; split_ifs at hs'le; omega
    have hmem' : u i ∈ triTree.closedNeighborSet (s' i) :=
      (triTree.mem_closedNeighborSet (s' i) (u i)).mpr
        ((dist_triTree_le_one_iff.mp (hcoord' i)).elim Or.inl (fun h ↦ Or.inr h.symm))
    exact (hs i).2 (s' i) ⟨hs'C i (Set.mem_univ i), hmem'⟩

private def spineStep (p : TriVertex) : TriVertex := triChild (triChild (triChild p true) true) true

private def spineVert : ℕ → TriVertex
  | 0 => ⟨[0, 1], List.cons_ne_nil _ _, List.isChain_pair.mpr (by decide)⟩
  | k + 1 => spineStep (spineVert k)

private def sideBranchTarget (k : ℕ) : TriVertex :=
  triChild (triChild (triChild (spineVert k) false) true) true

private def mkSigma (f : ℕ → Bool) (u : TriVertex) : Bool :=
  if u.1.length % 3 = 1 ∧ 4 ≤ u.1.length then f ((u.1.length - 4) / 3) else true

private lemma spineVert_length_and_state (f : ℕ → Bool) :
    ∀ k : ℕ, (spineVert k).1.length = 3 * k + 2 ∧ triState (mkSigma f) (spineVert k) = .needsChild
  | 0 => by
    let p₁ : TriVertex := ⟨[1], List.cons_ne_nil _ _, List.isChain_singleton 1⟩
    have hp₁ : triState (mkSigma f) p₁ = .coveredBySibling := by rw [triState_singleton]; decide
    have hs0 : triState (mkSigma f) (spineVert 0) = .needsChild := by
      change triState (mkSigma f) ⟨0 :: p₁.1, _⟩ = _
      rw [triState_cons (mkSigma f) 0 p₁ (by decide), hp₁]
    exact ⟨rfl, hs0⟩
  | k + 1 => by
    obtain ⟨hlen, hst⟩ := spineVert_length_and_state f k
    have hmk : mkSigma f (spineVert k) = true := by
      rw [mkSigma, hlen, ite_eq_right_iff]; intro h; omega
    have hs1 : triState (mkSigma f) (triChild (spineVert k) true) = .inCode := by
      rw [triState_triChild, hst, hmk]; rfl
    have hs2 : triState (mkSigma f) (triChild (triChild (spineVert k) true) true) =
        .coveredByParent := by rw [triState_triChild, hs1]
    have hs3 : triState (mkSigma f) (spineStep (spineVert k)) = .needsChild := by
      change triState (mkSigma f) (triChild (triChild (triChild (spineVert k) true) true) true) = _
      rw [triState_triChild, hs2]
    change (spineStep (spineVert k)).1.length = 3 * (k + 1) + 2 ∧ _
    exact ⟨by simp only [spineStep, triChild_val, List.length_cons, hlen]; omega, hs3⟩

private lemma sideBranchTarget_mem_iff (f : ℕ → Bool) (k : ℕ) :
    sideBranchTarget k ∈ triPerfectCode (mkSigma f) ↔ f k = true := by
  obtain ⟨hlen, hst⟩ := spineVert_length_and_state f k
  have hmk0 : mkSigma f (spineVert k) = true := by
    rw [mkSigma, hlen, ite_eq_right_iff]; intro h; omega
  have hs1 : triState (mkSigma f) (triChild (spineVert k) false) = .coveredBySibling := by
    rw [triState_triChild, hst, hmk0]; rfl
  have hs2 : triState (mkSigma f) (triChild (triChild (spineVert k) false) true) = .needsChild := by
    rw [triState_triChild, hs1]
  have hlen2 : (triChild (triChild (spineVert k) false) true).1.length = 3 * k + 4 := by
    simp only [triChild_val, List.length_cons, hlen]
  have hmk2 : mkSigma f (triChild (triChild (spineVert k) false) true) = f k := by
    rw [mkSigma, hlen2]; split_ifs with h
    · exact congrArg f (by omega)
    · exact False.elim (h ⟨by omega, by omega⟩)
  rw [mem_triPerfectCode, sideBranchTarget, triState_triChild, hs2, hmk2]; cases f k <;> decide

private lemma root_mem_triPerfectCode (σ : TriVertex → Bool) :
    (⟨[0], List.cons_ne_nil _ _, List.isChain_singleton 0⟩ : TriVertex) ∈ triPerfectCode σ := by
  rw [mem_triPerfectCode, triState_singleton]; rfl

private lemma injective_pi_triPerfectCode {n : ℕ} (hn : 0 < n) :
    ∃ F : (ℕ → Bool) → Set (Fin n → TriVertex), Function.Injective F ∧
      ∀ f : ℕ → Bool, IsGraphIsolatedTPTMC (ternaryCompoundGraph n) ternaryTruncDist n (F f) := by
  let idx0 : Fin n := ⟨0, hn⟩
  let root0 : TriVertex := ⟨[0], List.cons_ne_nil _ _, List.isChain_singleton 0⟩
  let F : (ℕ → Bool) → Set (Fin n → TriVertex) := fun f ↦ Set.pi Set.univ fun i : Fin n ↦
    if i = idx0 then triPerfectCode (mkSigma f) else triPerfectCode (mkSigma (fun _ ↦ true))
  refine ⟨F, fun f₁ f₂ hEq ↦ funext fun k ↦ ?_, fun f ↦ ?_⟩
  · let w : Fin n → TriVertex := fun i ↦ if i = idx0 then sideBranchTarget k else root0
    have hmem : ∀ g : ℕ → Bool, w ∈ F g ↔ g k = true := fun g ↦ by
      simp only [F, Set.mem_pi, Set.mem_univ, true_implies]
      refine ⟨fun hw ↦ (sideBranchTarget_mem_iff g k).mp (by simpa [w] using hw idx0),
        fun hk i ↦ ?_⟩
      by_cases hi : i = idx0
      · subst hi; simpa [w] using (sideBranchTarget_mem_iff g k).mpr hk
      · simpa [w, hi] using root_mem_triPerfectCode _
    have hmemEq : w ∈ F f₁ ↔ w ∈ F f₂ := by rw [hEq]
    have hiff : f₁ k = true ↔ f₂ k = true := (hmem f₁).symm.trans (hmemEq.trans (hmem f₂))
    cases h1 : f₁ k <;> cases h2 : f₂ k <;> simp_all
  · exact pi_isGraphIsolatedTPTMC_of_isPerfectCode hn _ fun i ↦ by
      split_ifs <;> exact isPerfectCode_triPerfectCode _

/-- $\Gamma_2$ admits infinitely many (indeed uncountably many, indexed injectively by `ℕ → Bool`)
isolated $2$-PTMCs. -/
theorem two_ptmc_gamma2 :
    (∃ F : (ℕ → Bool) → Set (Fin 2 → TriVertex), Function.Injective F ∧
      ∀ f : ℕ → Bool, IsGraphIsolatedTPTMC (ternaryCompoundGraph 2) ternaryTruncDist 2 (F f)) ∧
    Infinite { S : Set (Fin 2 → TriVertex) //
      IsGraphIsolatedTPTMC (ternaryCompoundGraph 2) ternaryTruncDist 2 S } := by
  obtain ⟨F, hFinj, hFptmc⟩ := injective_pi_triPerfectCode (n := 2) (by decide)
  exact ⟨⟨F, hFinj, hFptmc⟩,
    Infinite.of_injective (fun f ↦ ⟨F f, hFptmc f⟩) fun _ _ h ↦ hFinj (congrArg Subtype.val h)⟩

/-- For every $n > 2$, $\Gamma_n$ admits an isolated $n$-PTMC (in fact uncountably many). -/
theorem conjecture_isolated_ptmc_gamma (n : ℕ) (hn : 2 < n) :
    (∃ S : Set (Fin n → TriVertex),
      IsGraphIsolatedTPTMC (ternaryCompoundGraph n) ternaryTruncDist n S) ∧
    Infinite { S : Set (Fin n → TriVertex) //
      IsGraphIsolatedTPTMC (ternaryCompoundGraph n) ternaryTruncDist n S } := by
  obtain ⟨F, hFinj, hFptmc⟩ := injective_pi_triPerfectCode (by omega : 0 < n)
  exact ⟨⟨F (fun _ ↦ true), hFptmc _⟩,
    Infinite.of_injective (fun f ↦ ⟨F f, hFptmc f⟩) fun _ _ h ↦ hFinj (congrArg Subtype.val h)⟩

end InfiniteTernaryPTMC

end Papers.arxiv_2107_13615
