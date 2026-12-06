module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yosuke Mizutani, Annie Staker, Blair D.
   Sullivan, "Minimizing Congestion for Balanced Dominators", arXiv:2112.10973,
   https://arxiv.org/abs/2112.10973, DOI: https://doi.org/10.1145/3534678.3539371. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Minimizing Congestion for Balanced Dominators

Core mathematical definitions and foundational API for *Minimizing Congestion for Balanced
Dominators* (`arXiv:2112.10973`, Mizutani–Staker–Sullivan), covering:

- Section 2 (`main.tex:327-378`): closed `r`-neighborhoods `N^r[v]`, graph powers `G^r`,
  `r`-dominating sets, and `r`-perfect codes (bridged to `SimpleGraph.IsDominatingSet`).
- Section 3 (`main.tex:393-430`): `r`-congestion, average `r`-congestion, and minimum average
  `r`-congestion `mac`.
- Section 4 (`main.tex:612-815`): landmark sets, vertex-to-landmark distance, neighborhood
  partitionings (Definition at `main.tex:626-632`), piece-size square sum and population variance,
  and the neighborhood kernel digraph (`def:nbr-knl`, `main.tex:804-808`) together with its
  in-neighbor characterization of valid neighborhood partitionings.
- `Costed`: an instrumented value-and-step-count carrier for faithful RAM operation bounds.
-/

public section

namespace Papers.arxiv_2112_10973

open Finset SimpleGraph

section GraphPowerAndDomination

variable {V : Type*}

/-- The `r`-th power `G^r` of a simple graph `G`: distinct vertices are adjacent iff their distance
in `G` is at most `r` (`main.tex:340-341`). -/
def graphPower (G : SimpleGraph V) (r : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ G.edist u v ≤ r
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, SimpleGraph.edist_comm.trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency in `graphPower G r`. -/
theorem graphPower_adj_iff {G : SimpleGraph V} {r : ℕ} {u v : V} :
    (graphPower G r).Adj u v ↔ u ≠ v ∧ G.edist u v ≤ r :=
  Iff.rfl

/-- A vertex set `D` is an `r`-dominating set of `G` if every vertex lies within distance `r` of
some vertex in `D` (`main.tex:357-358`). -/
def IsRDominatingSet (G : SimpleGraph V) (r : ℕ) (D : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ D, G.edist v u ≤ r

/-- `IsRDominatingSet G 1 D` coincides with `SimpleGraph.IsDominatingSet` from `CslibFrontier`. -/
theorem isRDominatingSet_one_iff_isDominatingSet {G : SimpleGraph V} {D : Finset V} :
    IsRDominatingSet G 1 D ↔ G.IsDominatingSet (D : Set V) := by
  rw [IsRDominatingSet, SimpleGraph.isDominatingSet_iff]
  constructor
  · intro h v
    obtain ⟨u, huD, hu⟩ := h v
    rw [Nat.cast_one] at hu
    rcases eq_or_lt_of_le hu with h1 | hlt
    · exact Or.inr ⟨u, huD, SimpleGraph.edist_eq_one_iff_adj.mp h1⟩
    · have h0 : G.edist v u = 0 := by
        cases hd : G.edist v u with
        | top => simp [hd] at hlt
        | coe n =>
          rw [hd] at hlt
          have : n < 1 := by exact_mod_cast hlt
          have : n = 0 := by omega
          simp [this]
      exact Or.inl ((SimpleGraph.edist_eq_zero_iff.mp h0) ▸ huD)
  · intro h v
    rcases h v with hvD | ⟨u, huD, hadj⟩
    · exact ⟨v, hvD, by simp⟩
    · exact ⟨u, huD, by
        rw [Nat.cast_one]
        exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj)⟩

/-- Monotonicity of `IsRDominatingSet` in the vertex set. -/
theorem IsRDominatingSet.mono {G : SimpleGraph V} {r : ℕ} {D E : Finset V}
    (hD : IsRDominatingSet G r D) (hsub : D ⊆ E) : IsRDominatingSet G r E :=
  fun v ↦ let ⟨u, hu, hd⟩ := hD v; ⟨u, hsub hu, hd⟩

/-- `D` is an `r`-dominating set of `G` iff `D` is a `1`-dominating set of `G^r`. -/
theorem isRDominatingSet_iff_graphPower {G : SimpleGraph V} {r : ℕ} {D : Finset V} :
    IsRDominatingSet G r D ↔ IsRDominatingSet (graphPower G r) 1 D := by
  rw [isRDominatingSet_one_iff_isDominatingSet, SimpleGraph.isDominatingSet_iff, IsRDominatingSet]
  constructor
  · intro h v
    obtain ⟨u, huD, hu⟩ := h v
    by_cases hvu : v = u
    · exact Or.inl (hvu ▸ huD)
    · exact Or.inr ⟨u, huD, hvu, hu⟩
  · intro h v
    rcases h v with hvD | ⟨u, huD, -, hu⟩
    · exact ⟨v, hvD, by simp⟩
    · exact ⟨u, huD, hu⟩

end GraphPowerAndDomination

section GraphBallsAndCongestion

variable {V : Type*} [Fintype V]

/-- The closed `r`-neighborhood `N^r[v]` of a vertex `v` in `G`: all vertices at extended graph
distance at most `r` from `v` (`main.tex:338-339`). -/
noncomputable def closedBall (G : SimpleGraph V) (r : ℕ) (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ G.edist v u ≤ r) (Classical.decPred _) Finset.univ

/-- Membership in `closedBall G r v` holds iff `G.edist v u ≤ r`. -/
@[simp]
theorem mem_closedBall {G : SimpleGraph V} {r : ℕ} {v u : V} :
    u ∈ closedBall G r v ↔ G.edist v u ≤ r := by
  simp [closedBall]

/-- Every vertex belongs to its own closed `r`-neighborhood. -/
theorem self_mem_closedBall (G : SimpleGraph V) (r : ℕ) (v : V) : v ∈ closedBall G r v := by
  simp

/-- Every closed `r`-neighborhood is nonempty. -/
theorem closedBall_nonempty (G : SimpleGraph V) (r : ℕ) (v : V) : (closedBall G r v).Nonempty :=
  ⟨v, self_mem_closedBall G r v⟩

/-- Every closed `r`-neighborhood has positive cardinality. -/
theorem card_closedBall_pos (G : SimpleGraph V) (r : ℕ) (v : V) : 0 < (closedBall G r v).card :=
  (closedBall_nonempty G r v).card_pos

/-- Membership in closed `r`-neighborhoods is symmetric. -/
theorem mem_closedBall_comm {G : SimpleGraph V} {r : ℕ} {u v : V} :
    u ∈ closedBall G r v ↔ v ∈ closedBall G r u := by
  simp only [mem_closedBall, SimpleGraph.edist_comm]

/-- For `r = 0`, the closed `0`-neighborhood of `v` is `{v}`. -/
@[simp]
theorem closedBall_zero (G : SimpleGraph V) (v : V) : closedBall G 0 v = {v} := by
  ext u
  rw [mem_closedBall, Nat.cast_zero, nonpos_iff_eq_zero, SimpleGraph.edist_eq_zero_iff,
    Finset.mem_singleton, eq_comm]

/-- For `r = 1`, `u ∈ closedBall G 1 v` iff `u = v` or `G.Adj v u`. -/
theorem mem_closedBall_one_iff {G : SimpleGraph V} {v u : V} :
    u ∈ closedBall G 1 v ↔ u = v ∨ G.Adj v u := by
  rw [mem_closedBall, Nat.cast_one]
  constructor
  · intro h
    rcases eq_or_lt_of_le h with h1 | hlt
    · exact Or.inr (SimpleGraph.edist_eq_one_iff_adj.mp h1)
    · have h0 : G.edist v u = 0 := by
        cases hd : G.edist v u with
        | top => simp [hd] at hlt
        | coe n =>
          rw [hd] at hlt
          have : n < 1 := by exact_mod_cast hlt
          have : n = 0 := by omega
          simp [this]
      exact Or.inl (SimpleGraph.edist_eq_zero_iff.mp h0).symm
  · rintro (rfl | hadj)
    · simp
    · exact le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj)

/-- For `r = 1`, the cardinality of `closedBall G 1 v` equals `G.degree v + 1`. -/
theorem card_closedBall_one (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (closedBall G 1 v).card = G.degree v + 1 := by
  classical
  have hEq : closedBall G 1 v = insert v (G.neighborFinset v) := by
    ext u
    rw [mem_closedBall_one_iff, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
  rw [hEq, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self v),
    G.card_neighborFinset_eq_degree]

/-- The closed `1`-neighborhood in `G^r` equals the closed `r`-neighborhood in `G`. -/
theorem closedBall_one_graphPower (G : SimpleGraph V) (r : ℕ) (v : V) :
    closedBall (graphPower G r) 1 v = closedBall G r v := by
  ext u
  rw [mem_closedBall_one_iff, graphPower_adj_iff, mem_closedBall]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · simp
    · exact h
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ⟨Ne.symm huv, h⟩

/-- Characterization of `IsRDominatingSet` via closed `r`-neighborhoods. -/
theorem isRDominatingSet_iff {G : SimpleGraph V} {r : ℕ} {D : Finset V} :
    IsRDominatingSet G r D ↔ ∀ v : V, ∃ u ∈ D, u ∈ closedBall G r v := by
  simp only [IsRDominatingSet, mem_closedBall]

/-- `Finset.univ` is always an `r`-dominating set. -/
theorem isRDominatingSet_univ (G : SimpleGraph V) (r : ℕ) :
    IsRDominatingSet G r Finset.univ :=
  fun v ↦ ⟨v, Finset.mem_univ v, by simp⟩

/-- The `r`-congestion of `S` at vertex `v`: `|N^r[v] ∩ S|` (`main.tex:393-396`). -/
noncomputable def rCongestion [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (S : Finset V)
    (v : V) : ℕ :=
  (closedBall G r v ∩ S).card

/-- Formula for `rCongestion` as the cardinality of `closedBall G r v ∩ S`. -/
theorem rCongestion_eq_card_inter [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (S : Finset V)
    (v : V) : rCongestion G r S v = (closedBall G r v ∩ S).card := by
  rfl

/-- `r`-congestion is positive at `v` iff `v` is `r`-dominated by `S`. -/
theorem rCongestion_pos_iff [DecidableEq V] {G : SimpleGraph V} {r : ℕ} {S : Finset V} {v : V} :
    0 < rCongestion G r S v ↔ ∃ u ∈ S, u ∈ closedBall G r v := by
  rw [rCongestion, Finset.card_pos]
  constructor
  · rintro ⟨u, hu⟩
    rw [Finset.mem_inter] at hu
    exact ⟨u, hu.2, hu.1⟩
  · rintro ⟨u, huS, huB⟩
    exact ⟨u, Finset.mem_inter.mpr ⟨huB, huS⟩⟩

/-- `S` is an `r`-dominating set iff every vertex has `r`-congestion at least `1`. -/
theorem isRDominatingSet_iff_forall_one_le_rCongestion [DecidableEq V] {G : SimpleGraph V}
    {r : ℕ} {S : Finset V} :
    IsRDominatingSet G r S ↔ ∀ v : V, 1 ≤ rCongestion G r S v := by
  rw [isRDominatingSet_iff]
  simp only [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, rCongestion_pos_iff]

/-- An `r`-perfect code is a set `D` with `|N^r[v] ∩ D| = 1` for every vertex `v`
(`main.tex:364-365`). -/
def IsRPerfectCode [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (D : Finset V) : Prop :=
  ∀ v : V, rCongestion G r D v = 1

/-- Characterization of `IsRPerfectCode`. -/
theorem isRPerfectCode_iff [DecidableEq V] {G : SimpleGraph V} {r : ℕ} {D : Finset V} :
    IsRPerfectCode G r D ↔ ∀ v : V, rCongestion G r D v = 1 :=
  Iff.rfl

/-- Every `r`-perfect code is an `r`-dominating set. -/
theorem IsRPerfectCode.isRDominatingSet [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {D : Finset V} (hD : IsRPerfectCode G r D) : IsRDominatingSet G r D :=
  isRDominatingSet_iff_forall_one_le_rCongestion.mpr fun v ↦ le_of_eq (hD v).symm

/-- Total `r`-congestion of `S` in `G`: `∑ v ∈ V, |N^r[v] ∩ S|`. -/
noncomputable def totalRCongestion [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (S : Finset V) : ℕ :=
  ∑ v : V, rCongestion G r S v

/-- Sum formula for `totalRCongestion`. -/
theorem totalRCongestion_eq_sum [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    totalRCongestion G r S = ∑ v : V, rCongestion G r S v := by
  rfl

/-- Average `r`-congestion of `S` in `G`: `(1 / |V|) * ∑ v ∈ V, cong^r(S, v)`
(`main.tex:397-399`). -/
noncomputable def avgRCongestion [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    (S : Finset V) : ℝ :=
  (totalRCongestion G r S : ℝ) / (Fintype.card V : ℝ)

/-- Ratio formula for `avgRCongestion`. -/
theorem avgRCongestion_eq_div [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (S : Finset V) :
    avgRCongestion G r S = (totalRCongestion G r S : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- Minimum total `r`-congestion attainable by an `r`-dominating set of `G`. -/
noncomputable def minTotalRCongestion [DecidableEq V] (G : SimpleGraph V) (r : ℕ) : ℕ :=
  sInf { k : ℕ | ∃ D : Finset V, IsRDominatingSet G r D ∧ totalRCongestion G r D = k }

/-- Infimum characterization of `minTotalRCongestion`. -/
theorem minTotalRCongestion_eq_sInf [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    minTotalRCongestion G r =
      sInf { k : ℕ | ∃ D : Finset V, IsRDominatingSet G r D ∧ totalRCongestion G r D = k } := by
  rfl

/-- Minimum average `r`-congestion `mac^r(G)` attainable by any `r`-dominating set of `G`
(`main.tex:422-423`). -/
noncomputable def mac [DecidableEq V] (G : SimpleGraph V) (r : ℕ) : ℝ :=
  (minTotalRCongestion G r : ℝ) / (Fintype.card V : ℝ)

/-- Ratio formula for `mac`. -/
theorem mac_eq_div [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    mac G r = (minTotalRCongestion G r : ℝ) / (Fintype.card V : ℝ) := by
  rfl

/-- The set of total `r`-congestions of `r`-dominating sets is nonempty. -/
theorem totalRCongestion_set_nonempty [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    { k : ℕ | ∃ D : Finset V, IsRDominatingSet G r D ∧ totalRCongestion G r D = k }.Nonempty :=
  ⟨totalRCongestion G r Finset.univ, Finset.univ, isRDominatingSet_univ G r, rfl⟩

/-- `minTotalRCongestion G r` is attained by some `r`-dominating set. -/
theorem exists_isRDominatingSet_totalRCongestion_eq [DecidableEq V] (G : SimpleGraph V) (r : ℕ) :
    ∃ D : Finset V, IsRDominatingSet G r D ∧
      totalRCongestion G r D = minTotalRCongestion G r :=
  Nat.sInf_mem (totalRCongestion_set_nonempty G r)

/-- `minTotalRCongestion G r` is a lower bound on `totalRCongestion G r D` for every
`r`-dominating set `D`. -/
theorem minTotalRCongestion_le [DecidableEq V] {G : SimpleGraph V} {r : ℕ} {D : Finset V}
    (hD : IsRDominatingSet G r D) : minTotalRCongestion G r ≤ totalRCongestion G r D :=
  Nat.sInf_le ⟨D, hD, rfl⟩

/-- `mac G r` is attained by some `r`-dominating set. -/
theorem exists_isRDominatingSet_avgRCongestion_eq_mac [DecidableEq V] (G : SimpleGraph V)
    (r : ℕ) : ∃ D : Finset V, IsRDominatingSet G r D ∧ avgRCongestion G r D = mac G r := by
  obtain ⟨D, hD, hEq⟩ := exists_isRDominatingSet_totalRCongestion_eq G r
  exact ⟨D, hD, by simp only [avgRCongestion, mac, hEq]⟩

/-- `mac G r` is a lower bound on `avgRCongestion G r D` for every `r`-dominating set `D`. -/
theorem mac_le_avgRCongestion [DecidableEq V] {G : SimpleGraph V} {r : ℕ} {D : Finset V}
    (hD : IsRDominatingSet G r D) : mac G r ≤ avgRCongestion G r D := by
  unfold mac avgRCongestion
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (minTotalRCongestion_le hD))
    (Nat.cast_nonneg _)

/-- The maximum degree `Δ(G)` of a finite simple graph `G`. -/
def maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun v ↦ G.degree v

/-- Every vertex has degree at most `maxDegree G`. -/
theorem degree_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v ≤ maxDegree G :=
  Finset.le_sup (f := fun v ↦ G.degree v) (Finset.mem_univ v)

/-- `maxDegree G ≤ d` iff every vertex has degree at most `d`. -/
theorem maxDegree_le_iff {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} :
    maxDegree G ≤ d ↔ ∀ v : V, G.degree v ≤ d := by
  simp [maxDegree]

/-- The average degree `(1 / |V|) * ∑ v, deg_G(v)` of a finite simple graph `G`. -/
noncomputable def avgDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)

/-- Ratio formula for `avgDegree`. -/
theorem avgDegree_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgDegree G = (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) := by
  rfl

end GraphBallsAndCongestion

section LandmarkDistances

variable {V : Type*}

/-- A set of landmarks `L ⊆ V`: every vertex of `G` is reachable from at least one vertex in `L`
(`main.tex:613-616`). -/
def IsLandmarkSet (G : SimpleGraph V) (L : Finset V) : Prop :=
  ∀ v : V, ∃ u ∈ L, G.Reachable v u

/-- Characterization of `IsLandmarkSet`. -/
theorem isLandmarkSet_iff {G : SimpleGraph V} {L : Finset V} :
    IsLandmarkSet G L ↔ ∀ v : V, ∃ u ∈ L, G.Reachable v u :=
  Iff.rfl

/-- On a nonempty graph, any landmark set is nonempty. -/
theorem IsLandmarkSet.nonempty [Nonempty V] {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) : L.Nonempty := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨u, hu, -⟩ := hL v
  exact ⟨u, hu⟩

/-- Distance `d_G(v, L) = min_{u ∈ L} d_G(v, u)` in `ℕ∞` (`main.tex:335-336`). -/
noncomputable def distToLandmarks (G : SimpleGraph V) (L : Finset V) (v : V) : ℕ∞ :=
  L.inf fun u ↦ G.edist v u

/-- Distance to the empty landmark set is `⊤`. -/
@[simp]
theorem distToLandmarks_empty (G : SimpleGraph V) (v : V) : distToLandmarks G ∅ v = ⊤ := by
  simp [distToLandmarks]

/-- Distance to a singleton landmark set `{u}` equals `G.edist v u`. -/
@[simp]
theorem distToLandmarks_singleton (G : SimpleGraph V) (u v : V) :
    distToLandmarks G {u} v = G.edist v u := by
  simp [distToLandmarks]

/-- Distance to `L` is at most the distance to any element of `L`. -/
theorem distToLandmarks_le_edist {G : SimpleGraph V} {L : Finset V} {v u : V} (hu : u ∈ L) :
    distToLandmarks G L v ≤ G.edist v u :=
  Finset.inf_le hu

/-- If `L` is nonempty, `distToLandmarks G L v` is attained by some `u ∈ L`. -/
theorem exists_mem_distToLandmarks_eq {G : SimpleGraph V} {L : Finset V} (hL : L.Nonempty)
    (v : V) : ∃ u ∈ L, G.edist v u = distToLandmarks G L v := by
  obtain ⟨u, hu, heq⟩ := Finset.exists_mem_eq_inf L hL (fun u ↦ G.edist v u)
  exact ⟨u, hu, heq.symm⟩

/-- `distToLandmarks G L v = 0` iff `v ∈ L`. -/
theorem distToLandmarks_eq_zero_iff {G : SimpleGraph V} {L : Finset V} {v : V} :
    distToLandmarks G L v = 0 ↔ v ∈ L := by
  constructor
  · intro h
    by_cases hL : L.Nonempty
    · obtain ⟨u, hu, heq⟩ := exists_mem_distToLandmarks_eq hL v
      rw [h] at heq
      have hvu : v = u := SimpleGraph.edist_eq_zero_iff.mp heq
      exact hvu ▸ hu
    · rw [Finset.not_nonempty_iff_eq_empty.mp hL, distToLandmarks, Finset.inf_empty] at h
      exact absurd h ENat.top_ne_zero
  · intro hv
    exact le_antisymm ((distToLandmarks_le_edist hv).trans (by simp)) bot_le

/-- If `L` is a landmark set, `distToLandmarks G L v` is finite for every vertex `v`. -/
theorem distToLandmarks_ne_top {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (v : V) : distToLandmarks G L v ≠ ⊤ := by
  obtain ⟨u, hu, hreach⟩ := hL v
  exact ne_top_of_le_ne_top (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach)
    (distToLandmarks_le_edist hu)

/-- Natural-number distance from `v` to `L` (exact when `IsLandmarkSet G L`). -/
noncomputable def natDistToLandmarks (G : SimpleGraph V) (L : Finset V) (v : V) : ℕ :=
  (distToLandmarks G L v).toNat

/-- Under `IsLandmarkSet G L`, `(natDistToLandmarks G L v : ℕ∞) = distToLandmarks G L v`. -/
theorem coe_natDistToLandmarks {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    (v : V) : (natDistToLandmarks G L v : ℕ∞) = distToLandmarks G L v :=
  ENat.natCast_toNat (distToLandmarks_ne_top hL v)

/-- Under `IsLandmarkSet G L`, `natDistToLandmarks G L v = 0 ↔ v ∈ L`. -/
theorem natDistToLandmarks_eq_zero_iff {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) {v : V} : natDistToLandmarks G L v = 0 ↔ v ∈ L := by
  rw [← distToLandmarks_eq_zero_iff (G := G), ← coe_natDistToLandmarks hL v]
  exact (Nat.cast_eq_zero (R := ℕ∞)).symm

/-- Adjacent vertices have landmark distances differing by at most `1`. -/
theorem distToLandmarks_le_add_one_of_adj {G : SimpleGraph V} {L : Finset V} {u v : V}
    (hadj : G.Adj u v) : distToLandmarks G L u ≤ distToLandmarks G L v + 1 := by
  by_cases hL : L.Nonempty
  · obtain ⟨w, hw, heq⟩ := exists_mem_distToLandmarks_eq hL v
    calc distToLandmarks G L u ≤ G.edist u w := distToLandmarks_le_edist hw
      _ ≤ G.edist v w + 1 := hadj.edist_le_edist_add_one w
      _ = distToLandmarks G L v + 1 := by rw [heq]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hL]
    simp [distToLandmarks]

/-- The **neighborhood kernel** digraph `H` (`def:nbr-knl`, `main.tex:804-808`):
directed arc `(v, w)` exists iff `G.Adj v w` and `d_G(v, L) + 1 = d_G(w, L)`. -/
def neighborhoodKernelAdj (G : SimpleGraph V) (L : Finset V) (v w : V) : Prop :=
  G.Adj v w ∧ distToLandmarks G L v + 1 = distToLandmarks G L w

/-- Characterization of `neighborhoodKernelAdj`. -/
theorem neighborhoodKernelAdj_iff {G : SimpleGraph V} {L : Finset V} {v w : V} :
    neighborhoodKernelAdj G L v w ↔
      G.Adj v w ∧ distToLandmarks G L v + 1 = distToLandmarks G L w :=
  Iff.rfl

/-- Any arc `(v, w)` in the neighborhood kernel strictly increases `natDistToLandmarks`. -/
theorem neighborhoodKernelAdj_natDist {G : SimpleGraph V} {L : Finset V} (hL : IsLandmarkSet G L)
    {v w : V} (h : neighborhoodKernelAdj G L v w) :
    natDistToLandmarks G L v + 1 = natDistToLandmarks G L w := by
  have h1 := h.2
  rw [← coe_natDistToLandmarks hL v, ← coe_natDistToLandmarks hL w] at h1
  exact_mod_cast h1

/-- Every non-landmark vertex in a graph with landmark set `L` has an in-neighbor in the
neighborhood kernel `H`. -/
theorem exists_neighborhoodKernelAdj_of_notMem {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) {v : V} (hv : v ∉ L) :
    ∃ w : V, neighborhoodKernelAdj G L w v := by
  have hLv : L.Nonempty := let ⟨u, hu, _⟩ := hL v; ⟨u, hu⟩
  obtain ⟨u, hu, heq⟩ := exists_mem_distToLandmarks_eq hLv v
  have hd_pos : 0 < natDistToLandmarks G L v := by
    by_contra h0
    have hz : natDistToLandmarks G L v = 0 := by omega
    exact hv ((natDistToLandmarks_eq_zero_iff hL).mp hz)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
  have hed : G.edist u v = k + 1 := by
    rw [SimpleGraph.edist_comm, heq, ← coe_natDistToLandmarks hL v, hk]
    push_cast
    rfl
  obtain ⟨w, hwu, hdw⟩ := SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hed
  have hdwL : distToLandmarks G L w ≤ k := by
    calc distToLandmarks G L w ≤ G.edist w u := distToLandmarks_le_edist hu
      _ = G.edist u w := SimpleGraph.edist_comm
      _ = k := hdw
  have htri : distToLandmarks G L v ≤ distToLandmarks G L w + 1 :=
    distToLandmarks_le_add_one_of_adj hwu.symm
  have hdv : distToLandmarks G L v = (k : ℕ∞) + 1 := by
    rw [← coe_natDistToLandmarks hL v, hk]
    push_cast
    rfl
  refine ⟨w, hwu, ?_⟩
  have hwk : distToLandmarks G L w = k := by
    apply le_antisymm hdwL
    rw [hdv] at htri
    obtain ⟨m, hm⟩ : ∃ m : ℕ, distToLandmarks G L w = m :=
      ⟨natDistToLandmarks G L w, (coe_natDistToLandmarks hL w).symm⟩
    rw [hm] at htri ⊢
    exact_mod_cast Nat.succ_le_succ_iff.mp (by exact_mod_cast htri)
  rw [hwk, hdv]

end LandmarkDistances

section NeighborhoodPartitioning

variable {V : Type*} [Fintype V]

/-- Maximum distance from any vertex to `L`: `max_{v ∈ V} d_G(v, L)`. -/
noncomputable def maxDistToLandmarks (G : SimpleGraph V) (L : Finset V) : ℕ :=
  Finset.univ.sup (natDistToLandmarks G L)

/-- Every vertex has `natDistToLandmarks G L v ≤ maxDistToLandmarks G L`. -/
theorem natDistToLandmarks_le_maxDist (G : SimpleGraph V) (L : Finset V) (v : V) :
    natDistToLandmarks G L v ≤ maxDistToLandmarks G L :=
  Finset.le_sup (f := natDistToLandmarks G L) (Finset.mem_univ v)

/-- Under `IsLandmarkSet G L`, `maxDistToLandmarks G L ≤ r` iff `L` is an `r`-dominating set. -/
theorem maxDistToLandmarks_le_iff_isRDominatingSet {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) (r : ℕ) :
    maxDistToLandmarks G L ≤ r ↔ IsRDominatingSet G r L := by
  rw [maxDistToLandmarks, Finset.sup_le_iff]
  constructor
  · intro h v
    have hLv : L.Nonempty := let ⟨u, hu, _⟩ := hL v; ⟨u, hu⟩
    obtain ⟨u, hu, heq⟩ := exists_mem_distToLandmarks_eq hLv v
    refine ⟨u, hu, ?_⟩
    rw [heq, ← coe_natDistToLandmarks hL v]
    exact Nat.cast_le.mpr (h v (Finset.mem_univ v))
  · intro h v _
    obtain ⟨u, hu, hdist⟩ := h v
    have hle : (natDistToLandmarks G L v : ℕ∞) ≤ (r : ℕ∞) := by
      rw [coe_natDistToLandmarks hL v]
      exact (distToLandmarks_le_edist hu).trans hdist
    exact Nat.cast_le.mp hle

/-- The piece `A_u = {v ∈ V | assign v = u}` assigned to vertex `u`. -/
def piece [DecidableEq V] (assign : V → V) (u : V) : Finset V :=
  Finset.univ.filter fun v ↦ assign v = u

/-- Membership in `piece assign u`. -/
@[simp]
theorem mem_piece [DecidableEq V] {assign : V → V} {u v : V} :
    v ∈ piece assign u ↔ assign v = u := by
  simp [piece]

/-- The pieces over `L` sum to `|V|` whenever `assign` maps into `L`. -/
theorem sum_card_piece [DecidableEq V] {L : Finset V} {assign : V → V}
    (hmap : ∀ v, assign v ∈ L) :
    ∑ u ∈ L, (piece assign u).card = Fintype.card V := by
  have hpart := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := L) (f := assign)
    (fun v _ ↦ hmap v)
  simpa [piece] using hpart.symm

/-- A **neighborhood partitioning** of `G` with respect to landmarks `L` (`main.tex:626-632`):
`assign` partitions `V` into pieces `{A_u | u ∈ L}` such that for every `u ∈ L` and `v ∈ A_u`,
`u ∈ A_u` and `d_{G[A_u]}(v, u) = d_G(v, L)`. -/
def IsNeighborhoodPartition [DecidableEq V] (G : SimpleGraph V) (L : Finset V)
    (assign : V → V) : Prop :=
  (∀ v : V, assign v ∈ L) ∧
    ∀ u ∈ L, ∀ (v : V) (hv : v ∈ piece assign u),
      ∃ hu : u ∈ piece assign u,
        (G.induce (piece assign u : Set V)).edist ⟨v, hv⟩ ⟨u, hu⟩ = distToLandmarks G L v

/-- In any neighborhood partitioning, every vertex is assigned to a landmark in `L`. -/
theorem IsNeighborhoodPartition.assign_mem [DecidableEq V] {G : SimpleGraph V} {L : Finset V}
    {assign : V → V} (h : IsNeighborhoodPartition G L assign) (v : V) : assign v ∈ L :=
  h.1 v

/-- In any neighborhood partitioning, every landmark is assigned to itself (`main.tex:630`). -/
theorem IsNeighborhoodPartition.assign_self [DecidableEq V] {G : SimpleGraph V} {L : Finset V}
    {assign : V → V} (h : IsNeighborhoodPartition G L assign) {u : V} (hu : u ∈ L) :
    assign u = u := by
  have hwL : assign u ∈ L := h.1 u
  have huPiece : u ∈ piece assign (assign u) := mem_piece.mpr rfl
  obtain ⟨hwPiece, hdist⟩ := h.2 (assign u) hwL u huPiece
  rw [distToLandmarks_eq_zero_iff.mpr hu] at hdist
  have hEq := SimpleGraph.edist_eq_zero_iff.mp hdist
  exact (congrArg Subtype.val hEq).symm

/-- Square sum of piece sizes `∑_{u ∈ L} |A_u|^2` (`main.tex:659-662`). -/
def pieceSquareSum [DecidableEq V] (L : Finset V) (assign : V → V) : ℕ :=
  ∑ u ∈ L, (piece assign u).card ^ 2

/-- Sum formula for `pieceSquareSum`. -/
theorem pieceSquareSum_eq_sum [DecidableEq V] (L : Finset V) (assign : V → V) :
    pieceSquareSum L assign = ∑ u ∈ L, (piece assign u).card ^ 2 := by
  rfl

/-- Population variance of piece sizes `Var({|A_u| : u ∈ L})` (`main.tex:648-649`). -/
noncomputable def pieceVariance [DecidableEq V] (L : Finset V) (assign : V → V) : ℝ :=
  (∑ u ∈ L, (((piece assign u).card : ℝ) - (Fintype.card V : ℝ) / (L.card : ℝ)) ^ 2) /
    (L.card : ℝ)

/-- Sum formula for `pieceVariance`. -/
theorem pieceVariance_eq_div [DecidableEq V] (L : Finset V) (assign : V → V) :
    pieceVariance L assign =
      (∑ u ∈ L, (((piece assign u).card : ℝ) - (Fintype.card V : ℝ) / (L.card : ℝ)) ^ 2) /
        (L.card : ℝ) := by
  rfl

/-- An assignment is an optimal balanced neighborhood partitioning (BNP) if it is a valid
neighborhood partitioning minimizing `pieceVariance` (`main.tex:645-650`). -/
def IsOptimalBNP [DecidableEq V] (G : SimpleGraph V) (L : Finset V) (assign : V → V) : Prop :=
  IsNeighborhoodPartition G L assign ∧
    ∀ assign', IsNeighborhoodPartition G L assign' →
      pieceVariance L assign ≤ pieceVariance L assign'

/-- Characterization of `IsOptimalBNP`. -/
theorem isOptimalBNP_iff [DecidableEq V] {G : SimpleGraph V} {L : Finset V} {assign : V → V} :
    IsOptimalBNP G L assign ↔
      IsNeighborhoodPartition G L assign ∧
        ∀ assign', IsNeighborhoodPartition G L assign' →
          pieceVariance L assign ≤ pieceVariance L assign' :=
  Iff.rfl

/-- **Kernel characterization of neighborhood partitionings** (`main.tex:810-812`):
under `IsLandmarkSet G L`, `assign` is a neighborhood partitioning iff it maps into `L`, fixes `L`,
and assigns every non-landmark vertex the same landmark as some in-neighbor in the neighborhood
kernel `H`. -/
theorem isNeighborhoodPartition_iff_kernelInNeighbor [DecidableEq V] {G : SimpleGraph V}
    {L : Finset V} (hL : IsLandmarkSet G L) {assign : V → V} :
    IsNeighborhoodPartition G L assign ↔
      (∀ v, assign v ∈ L) ∧ (∀ u ∈ L, assign u = u) ∧
        ∀ v, v ∉ L → ∃ w, neighborhoodKernelAdj G L w v ∧ assign w = assign v := by
  constructor
  · intro h
    refine ⟨h.1, fun u hu ↦ h.assign_self hu, fun v hv ↦ ?_⟩
    set u := assign v
    have huL : u ∈ L := h.1 v
    have hvP : v ∈ piece assign u := mem_piece.mpr rfl
    obtain ⟨huP, hdist⟩ := h.2 u huL v hvP
    have hd_pos : 0 < natDistToLandmarks G L v := by
      by_contra h0
      exact hv ((natDistToLandmarks_eq_zero_iff hL).mp (by omega))
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos)
    have hind : (G.induce (piece assign u : Set V)).edist ⟨u, huP⟩ ⟨v, hvP⟩ = k + 1 := by
      rw [SimpleGraph.edist_comm, hdist, ← coe_natDistToLandmarks hL v, hk]
      push_cast
      rfl
    obtain ⟨⟨w, hwP⟩, hadj, hwdist⟩ :=
      SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one hind
    have hwu_G : G.edist w u ≤ k := by
      have hmap : G.edist w u ≤
          (G.induce (piece assign u : Set V)).edist ⟨w, hwP⟩ ⟨u, huP⟩ := by
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe
          (by rw [SimpleGraph.edist_comm]; exact hwdist)
        let hpG := p.map (SimpleGraph.Embedding.induce (piece assign u : Set V)).toHom
        calc G.edist w u ≤ (hpG.length : ℕ∞) := SimpleGraph.edist_le hpG
          _ = (k : ℕ∞) := by rw [SimpleGraph.Walk.length_map, hp]
          _ = (G.induce (piece assign u : Set V)).edist ⟨w, hwP⟩ ⟨u, huP⟩ := by
            rw [SimpleGraph.edist_comm, hwdist]
      exact hmap.trans (by rw [SimpleGraph.edist_comm, hwdist])
    have hwL_le : distToLandmarks G L w ≤ k := (distToLandmarks_le_edist huL).trans hwu_G
    have htri : distToLandmarks G L v ≤ distToLandmarks G L w + 1 :=
      distToLandmarks_le_add_one_of_adj (SimpleGraph.Adj.symm hadj)
    have hdv : distToLandmarks G L v = (k : ℕ∞) + 1 := by
      rw [← coe_natDistToLandmarks hL v, hk]
      push_cast
      rfl
    have hwk : distToLandmarks G L w = k := by
      apply le_antisymm hwL_le
      rw [hdv] at htri
      rw [← coe_natDistToLandmarks hL w] at htri ⊢
      exact_mod_cast Nat.succ_le_succ_iff.mp (by exact_mod_cast htri)
    exact ⟨w, ⟨hadj, by rw [hwk, hdv]⟩, mem_piece.mp hwP⟩
  · rintro ⟨hmap, hfix, hpred⟩
    refine ⟨hmap, fun u hu v hv ↦ ?_⟩
    have huP : u ∈ piece assign u := mem_piece.mpr (hfix u hu)
    refine ⟨huP, ?_⟩
    suffices haux : ∀ d : ℕ, ∀ (x : V) (hx : x ∈ piece assign u),
        natDistToLandmarks G L x = d →
        (G.induce (piece assign u : Set V)).edist ⟨x, hx⟩ ⟨u, huP⟩ = distToLandmarks G L x from
      haux (natDistToLandmarks G L v) v hv rfl
    intro d
    induction d with
    | zero =>
      intro x hx hdx
      have hxL : x ∈ L := (natDistToLandmarks_eq_zero_iff hL).mp hdx
      have hxu : x = u := by
        have h1 : assign x = u := mem_piece.mp hx
        have h2 : assign x = x := hfix x hxL
        exact h2.symm.trans h1
      subst hxu
      simp [distToLandmarks_eq_zero_iff.mpr hxL]
    | succ k ih =>
      intro x hx hdx
      have hx_notL : x ∉ L := by
        intro hxL
        have := (natDistToLandmarks_eq_zero_iff hL).mpr hxL
        omega
      obtain ⟨w, hkw, hw_eq⟩ := hpred x hx_notL
      have hwP : w ∈ piece assign u := mem_piece.mpr (hw_eq.trans (mem_piece.mp hx))
      have hdw : natDistToLandmarks G L w = k := by
        have := neighborhoodKernelAdj_natDist hL hkw
        omega
      have ihw := ih w hwP hdw
      have hle : (G.induce (piece assign u : Set V)).edist ⟨x, hx⟩ ⟨u, huP⟩ ≤
          distToLandmarks G L x := by
        have hadj_ind : (G.induce (piece assign u : Set V)).Adj ⟨x, hx⟩ ⟨w, hwP⟩ := hkw.1.symm
        calc (G.induce (piece assign u : Set V)).edist ⟨x, hx⟩ ⟨u, huP⟩
            ≤ (G.induce (piece assign u : Set V)).edist ⟨w, hwP⟩ ⟨u, huP⟩ + 1 :=
              hadj_ind.edist_le_edist_add_one ⟨u, huP⟩
          _ = distToLandmarks G L w + 1 := by rw [ihw]
          _ = distToLandmarks G L x := hkw.2
      have hge : distToLandmarks G L x ≤
          (G.induce (piece assign u : Set V)).edist ⟨x, hx⟩ ⟨u, huP⟩ := by
        have hne : (G.induce (piece assign u : Set V)).edist ⟨x, hx⟩ ⟨u, huP⟩ ≠ ⊤ :=
          ne_top_of_le_ne_top (distToLandmarks_ne_top hL x) hle
        obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
        let hpG := p.map (SimpleGraph.Embedding.induce (piece assign u : Set V)).toHom
        calc distToLandmarks G L x ≤ G.edist x u := distToLandmarks_le_edist hu
          _ ≤ (hpG.length : ℕ∞) := SimpleGraph.edist_le hpG
          _ = (G.induce (piece assign u : Set V)).edist ⟨x, hx⟩ ⟨u, huP⟩ := by
            rw [SimpleGraph.Walk.length_map, hp]
      exact le_antisymm hle hge

/-- Every graph with a landmark set admits at least one valid neighborhood partitioning
(constructed by induction on distance from `L`). -/
theorem exists_isNeighborhoodPartition [DecidableEq V] {G : SimpleGraph V} {L : Finset V}
    (hL : IsLandmarkSet G L) : ∃ assign : V → V, IsNeighborhoodPartition G L assign := by
  classical
  have hex : ∀ d : ℕ, ∃ f : {v : V // natDistToLandmarks G L v ≤ d} → V,
      (∀ x, f x ∈ L) ∧
      (∀ x (hx : x.1 ∈ L), f x = x.1) ∧
      (∀ x, x.1 ∉ L → ∃ (w : V) (hw : natDistToLandmarks G L w ≤ d),
        neighborhoodKernelAdj G L w x.1 ∧ f ⟨w, hw⟩ = f x) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun x ↦ x.1, fun x ↦ (natDistToLandmarks_eq_zero_iff hL).mp (Nat.le_zero.mp x.2),
        fun _ _ ↦ rfl, fun x hx ↦
          absurd ((natDistToLandmarks_eq_zero_iff hL).mp (Nat.le_zero.mp x.2)) hx⟩
    | succ d ih =>
      obtain ⟨f, hmap, hfix, hpred⟩ := ih
      let g : {v : V // natDistToLandmarks G L v ≤ d + 1} → V := fun x ↦
        if hxd : natDistToLandmarks G L x.1 ≤ d then f ⟨x.1, hxd⟩
        else
          have hx_notL : x.1 ∉ L := fun hxL ↦
            hxd ((natDistToLandmarks_eq_zero_iff hL).mpr hxL ▸ Nat.zero_le d)
          have hspec := Classical.choose_spec (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)
          have hwd : natDistToLandmarks G L
              (Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)) ≤ d := by
            have := neighborhoodKernelAdj_natDist hL hspec
            have := x.2
            omega
          f ⟨Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL), hwd⟩
      refine ⟨g, fun x ↦ ?_, fun x hxL ↦ ?_, fun x hx_notL ↦ ?_⟩
      · dsimp only [g]
        split_ifs <;> exact hmap _
      · have hx0 : natDistToLandmarks G L x.1 ≤ d :=
          (natDistToLandmarks_eq_zero_iff hL).mpr hxL ▸ Nat.zero_le d
        simp only [g, hx0, ↓reduceDIte]
        exact hfix ⟨x.1, hx0⟩ hxL
      · by_cases hxd : natDistToLandmarks G L x.1 ≤ d
        · obtain ⟨w, hwd, hkw, hfw⟩ := hpred ⟨x.1, hxd⟩ hx_notL
          refine ⟨w, Nat.le_succ_of_le hwd, hkw, ?_⟩
          simp only [g, hwd, hxd, ↓reduceDIte, hfw]
        · have hspec := Classical.choose_spec (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)
          have hwd : natDistToLandmarks G L
              (Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL)) ≤ d := by
            have := neighborhoodKernelAdj_natDist hL hspec
            have := x.2
            omega
          refine ⟨Classical.choose (exists_neighborhoodKernelAdj_of_notMem hL hx_notL),
            Nat.le_succ_of_le hwd, hspec, ?_⟩
          simp only [g, hwd, hxd, ↓reduceDIte]
  obtain ⟨f, hmap, hfix, hpred⟩ := hex (maxDistToLandmarks G L)
  refine ⟨fun v ↦ f ⟨v, natDistToLandmarks_le_maxDist G L v⟩,
    (isNeighborhoodPartition_iff_kernelInNeighbor hL).mpr
      ⟨fun v ↦ hmap ⟨v, _⟩, fun u hu ↦ hfix ⟨u, _⟩ hu, fun v hv ↦ ?_⟩⟩
  obtain ⟨w, hw, hkw, hfw⟩ := hpred ⟨v, natDistToLandmarks_le_maxDist G L v⟩ hv
  exact ⟨w, hkw, hfw⟩

end NeighborhoodPartitioning

section CostedExecution

/-- An execution output together with an explicit elementary-operation step count. -/
@[ext]
structure Costed (α : Type*) where
  /-- The computed value. -/
  val : α
  /-- The number of elementary operations performed. -/
  steps : ℕ

/-- Return a value with zero steps. -/
@[expose] def Costed.pure {α : Type*} (a : α) : Costed α := ⟨a, 0⟩

/-- Return a value charging `c` elementary steps. -/
@[expose] def Costed.tick {α : Type*} (c : ℕ) (a : α) : Costed α := ⟨a, c⟩

/-- Sequential composition accumulating elementary steps. -/
@[expose] def Costed.bind {α β : Type*} (x : Costed α) (f : α → Costed β) : Costed β :=
  let y := f x.val
  ⟨y.val, x.steps + y.steps⟩

@[simp]
theorem Costed.val_pure {α : Type*} (a : α) : (Costed.pure a).val = a := rfl

@[simp]
theorem Costed.steps_pure {α : Type*} (a : α) : (Costed.pure a).steps = 0 := rfl

@[simp]
theorem Costed.val_tick {α : Type*} (c : ℕ) (a : α) : (Costed.tick c a).val = a := rfl

@[simp]
theorem Costed.steps_tick {α : Type*} (c : ℕ) (a : α) : (Costed.tick c a).steps = c := rfl

@[simp]
theorem Costed.val_bind {α β : Type*} (x : Costed α) (f : α → Costed β) :
    (x.bind f).val = (f x.val).val := rfl

@[simp]
theorem Costed.steps_bind {α β : Type*} (x : Costed α) (f : α → Costed β) :
    (x.bind f).steps = x.steps + (f x.val).steps := rfl

end CostedExecution

end Papers.arxiv_2112_10973
