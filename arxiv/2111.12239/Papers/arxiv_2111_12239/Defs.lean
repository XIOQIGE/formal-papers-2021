module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Mari E. Ortega, Rolito G. Eballe,
   "Harmonic Centrality in Some Graph Families", arXiv:2111.12239 (v2),
   https://arxiv.org/abs/2111.12239, DOI: https://doi.org/10.5281/zenodo.6396942. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HarmonicCentrality
public import PaperLib.Combinatorics.SimpleGraph.SquareBook
public import PaperLib.Combinatorics.VertexSpan.Metric
public import PaperLib.Combinatorics.WeightedSpectrum.Graphs
public import Mathlib.NumberTheory.Harmonic.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions and Graph Families for Harmonic Centrality

This file establishes the foundational definitions, bridges to canonical `Mathlib` and
`PaperLib` graph carriers, the caterpillar benchmark graph, and the parameterized graph
families (`fanGraph`, `ladderGraph`, `prismGraph`, `helmGraph`, together with bridges to
`wheelGraph` and `squareBookGraph`) used throughout the formalization under standard Lean axioms.

## Main declarations

- **Harmonic centrality and harmonic numbers**: `rawHarmonic_eq_sum_inv_dist`,
  `harmonicCentrality_eq_rawHarmonic_div`, `harmonicReal`, `harmonicReal_def`,
  `harmonicReal_zero`, `harmonicReal_one`, `harmonicReal_succ`, `harmonicReal_eq_sum_range`,
  `harmonicReal_eq_sum_Icc`, `harmonicReal_nonneg`, `harmonicReal_pos`.
- **Caterpillar benchmark**: `caterpillarFig1`, `caterpillarFig1_adj`,
  `connected_caterpillarFig1`, `rawHarmonic_caterpillarFig1`,
  `harmonicCentrality_caterpillarFig1`.
- **Graph families and vertex/degree API**: `fanGraph`, `card_fanGraph_verts`,
  `degree_fanGraph_none`, `degree_fanGraph_some_zero`, `degree_fanGraph_some_last`,
  `degree_fanGraph_some_interior`, `ladderGraph`, `card_ladderGraph_verts`, `prismGraph`,
  `card_prismGraph_verts`, `squareBookGraph_eq_starGraph_boxProd_pathGraph_two`, `helmGraph`,
  `card_helmGraph_verts`, `degree_helmGraph_hub`, `degree_helmGraph_pendant`,
  `degree_helmGraph_rim`, `degree_wheelGraph_none`, `degree_wheelGraph_some`.

## Source correspondence

- Definition 2.1: bridged to `SimpleGraph.rawHarmonic` and `SimpleGraph.harmonicCentrality`
  from `PaperLib.Combinatorics.SimpleGraph.HarmonicCentrality` via
  `rawHarmonic_eq_sum_inv_dist` and `harmonicCentrality_eq_rawHarmonic_div`.
- Definition 2.2: `harmonicReal`, bridging the $n$-th harmonic number $H_n = \sum_{k=1}^n 1/k$
  in `ℝ` to `harmonic : ℕ → ℚ` from `Mathlib.NumberTheory.Harmonic.Defs`.
- Figure 1: `caterpillarFig1` on `Fin 10`, with `rawHarmonic_caterpillarFig1` ($6$) and
  `harmonicCentrality_caterpillarFig1` ($2 / 3$) at vertex `2`.
- Section 2: `fanGraph` ($F_m$, `card_fanGraph_verts`), `ladderGraph`
  ($L_m = P_m \square P_2$, `card_ladderGraph_verts`), `prismGraph`
  ($Y_m = C_m \square P_2$, `card_prismGraph_verts`),
  `squareBookGraph_eq_starGraph_boxProd_pathGraph_two` ($B_m = S_m \square P_2$), `helmGraph`
  ($H_m$, `card_helmGraph_verts`), and degree helpers for `wheelGraph` ($W_m$).
-/

public section

namespace Papers.arxiv_2111_12239

open SimpleGraph

/-! ### Harmonic Centrality and Harmonic Numbers -/

/-- Unnormalized harmonic centrality $\mathcal{R}_G(u) = \sum_{x \in V(G)} d(x, u)^{-1}$
(with $0^{-1} = 0$ when $x = u$ or $x$ is unreachable from $u$). -/
theorem rawHarmonic_eq_sum_inv_dist {V : Type*} (G : SimpleGraph V) [Fintype V] (u : V) :
    G.rawHarmonic u = ∑ x : V, ((G.dist x u : ℝ))⁻¹ :=
  G.rawHarmonic_def u

/-- Normalized harmonic centrality $\mathcal{H}_G(u) = \mathcal{R}_G(u) / (|V(G)| - 1)$. -/
theorem harmonicCentrality_eq_rawHarmonic_div {V : Type*} (G : SimpleGraph V) [Fintype V]
    (u : V) : G.harmonicCentrality u = G.rawHarmonic u / ((Fintype.card V : ℝ) - 1) :=
  G.harmonicCentrality_def u

/-- The $n$-th harmonic number $H_n = \sum_{k=1}^n \frac{1}{k}$ viewed in `ℝ`. -/
noncomputable def harmonicReal (n : ℕ) : ℝ :=
  (harmonic n : ℝ)

/-- Definitional unfolding of `harmonicReal`. -/
theorem harmonicReal_def (n : ℕ) : harmonicReal n = (harmonic n : ℝ) := by
  rfl

/-- The $0$-th harmonic number is `0`. -/
@[simp]
theorem harmonicReal_zero : harmonicReal 0 = 0 := by
  simp [harmonicReal_def, harmonic_zero]

/-- Recurrence $H_{n+1} = H_n + \frac{1}{n+1}$ for real harmonic numbers. -/
theorem harmonicReal_succ (n : ℕ) :
    harmonicReal (n + 1) = harmonicReal n + ((n + 1 : ℕ) : ℝ)⁻¹ := by
  rw [harmonicReal_def, harmonicReal_def, harmonic_succ]
  push_cast
  rfl

/-- The $1$-st harmonic number is `1`. -/
@[simp]
theorem harmonicReal_one : harmonicReal 1 = 1 := by
  simpa using harmonicReal_succ 0

/-- Expansion of $H_n$ as a sum over `Finset.range n`. -/
theorem harmonicReal_eq_sum_range (n : ℕ) :
    harmonicReal n = ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [harmonicReal_succ, Finset.sum_range_succ, ih]

/-- Expansion of $H_n$ as $\sum_{k=1}^n \frac{1}{k}$ over `Finset.Icc 1 n`. -/
theorem harmonicReal_eq_sum_Icc (n : ℕ) :
    harmonicReal n = ∑ k ∈ Finset.Icc 1 n, (k : ℝ)⁻¹ := by
  rw [harmonicReal_eq_sum_range]
  have hico : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := rfl
  rw [hico, Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : 1 + k = k + 1 := Nat.add_comm 1 k
  rw [hk]

/-- Every harmonic number is nonnegative. -/
theorem harmonicReal_nonneg (n : ℕ) : 0 ≤ harmonicReal n := by
  rw [harmonicReal_eq_sum_range]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- Every harmonic number $H_n$ with $1 \le n$ is strictly positive. -/
theorem harmonicReal_pos {n : ℕ} (hn : 1 ≤ n) : 0 < harmonicReal n := by
  have hn0 : n ≠ 0 := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  rw [harmonicReal_succ]
  have hm := harmonicReal_nonneg m
  positivity

/-! ### Benchmark Caterpillar Graph -/

/-- The $10$-vertex caterpillar tree benchmark on `Fin 10`, with spine `0 -- 1 -- 2 -- 3 -- 4`,
leaves `5, 6` at `1`, leaf `7` at `2`, and leaves `8, 9` at `3`. -/
def caterpillarFig1 : SimpleGraph (Fin 10) where
  Adj x y :=
    (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
    (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
    (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) ∨
    (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) ∨
    (x = 1 ∧ y = 6) ∨ (x = 6 ∧ y = 1) ∨
    (x = 2 ∧ y = 7) ∨ (x = 7 ∧ y = 2) ∨
    (x = 3 ∧ y = 8) ∨ (x = 8 ∧ y = 3) ∨
    (x = 3 ∧ y = 9) ∨ (x = 9 ∧ y = 3)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

/-- Adjacency characterization for `caterpillarFig1`. -/
theorem caterpillarFig1_adj (x y : Fin 10) :
    caterpillarFig1.Adj x y ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
      (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) ∨
      (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2) ∨
      (x = 3 ∧ y = 4) ∨ (x = 4 ∧ y = 3) ∨
      (x = 1 ∧ y = 5) ∨ (x = 5 ∧ y = 1) ∨
      (x = 1 ∧ y = 6) ∨ (x = 6 ∧ y = 1) ∨
      (x = 2 ∧ y = 7) ∨ (x = 7 ∧ y = 2) ∨
      (x = 3 ∧ y = 8) ∨ (x = 8 ∧ y = 3) ∨
      (x = 3 ∧ y = 9) ∨ (x = 9 ∧ y = 3) := by
  rfl

/-- Decidable adjacency for `caterpillarFig1`. -/
instance instDecidableRelCaterpillarFig1Adj : DecidableRel caterpillarFig1.Adj :=
  fun x y ↦ decidable_of_iff _ (caterpillarFig1_adj x y).symm

private theorem caterpillarFig1_dist_two_of_path {x y : Fin 10}
    (hne : x ≠ 2) (hnadj : ¬ caterpillarFig1.Adj x 2)
    (hxy : caterpillarFig1.Adj x y) (hy2 : caterpillarFig1.Adj y 2) :
    caterpillarFig1.dist x 2 = 2 := by
  have hle : caterpillarFig1.dist x 2 ≤ 2 := by
    simpa using dist_le (Walk.cons hxy (Walk.cons hy2 Walk.nil))
  have hgt : 1 < caterpillarFig1.dist x 2 :=
    (hxy.reachable.trans hy2.reachable).one_lt_dist_of_ne_of_not_adj hne hnadj
  omega

private theorem caterpillarFig1_dist_from_two (x : Fin 10) :
    caterpillarFig1.dist x 2 =
      match x.val with
      | 2 => 0
      | 1 | 3 | 7 => 1
      | _ => 2 := by
  fin_cases x
  · exact caterpillarFig1_dist_two_of_path (y := 1) (by decide) (by decide) (by decide) (by decide)
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact dist_self
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact caterpillarFig1_dist_two_of_path (y := 3) (by decide) (by decide) (by decide) (by decide)
  · exact caterpillarFig1_dist_two_of_path (y := 1) (by decide) (by decide) (by decide) (by decide)
  · exact caterpillarFig1_dist_two_of_path (y := 1) (by decide) (by decide) (by decide) (by decide)
  · exact dist_eq_one_iff_adj.mpr (by decide)
  · exact caterpillarFig1_dist_two_of_path (y := 3) (by decide) (by decide) (by decide) (by decide)
  · exact caterpillarFig1_dist_two_of_path (y := 3) (by decide) (by decide) (by decide) (by decide)

/-- The benchmark caterpillar tree on `Fin 10` is connected. -/
theorem connected_caterpillarFig1 : caterpillarFig1.Connected where
  preconnected x y := by
    have hreach (z : Fin 10) : caterpillarFig1.Reachable z 2 := by
      fin_cases z
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 0 1) |>.trans
          (Adj.reachable (by decide : caterpillarFig1.Adj 1 2))
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 1 2)
      · exact Reachable.refl 2
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 3 2)
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 4 3) |>.trans
          (Adj.reachable (by decide : caterpillarFig1.Adj 3 2))
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 5 1) |>.trans
          (Adj.reachable (by decide : caterpillarFig1.Adj 1 2))
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 6 1) |>.trans
          (Adj.reachable (by decide : caterpillarFig1.Adj 1 2))
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 7 2)
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 8 3) |>.trans
          (Adj.reachable (by decide : caterpillarFig1.Adj 3 2))
      · exact Adj.reachable (by decide : caterpillarFig1.Adj 9 3) |>.trans
          (Adj.reachable (by decide : caterpillarFig1.Adj 3 2))
    exact (hreach x).trans (hreach y).symm

/-- The unnormalized harmonic centrality of the central vertex `2` in `caterpillarFig1` is `6`. -/
theorem rawHarmonic_caterpillarFig1 : caterpillarFig1.rawHarmonic 2 = 6 := by
  rw [rawHarmonic_def]
  simp only [caterpillarFig1_dist_from_two, Fin.sum_univ_succ, Fin.sum_univ_zero]
  norm_num

/-- The normalized harmonic centrality of the central vertex `2` in `caterpillarFig1` is `2 / 3`. -/
theorem harmonicCentrality_caterpillarFig1 : caterpillarFig1.harmonicCentrality 2 = 2 / 3 := by
  rw [harmonicCentrality_def, rawHarmonic_caterpillarFig1]
  norm_num

/-! ### Fan Graph $F_m$ -/

/-- The fan graph $F_m$ on `Option (Fin m)` of order $m + 1$, obtained by adjoining a universal
hub vertex `none` ($u_0$) to every vertex `some i` ($u_{i+1}$) of `pathGraph m`. -/
def fanGraph (m : ℕ) : SimpleGraph (Option (Fin m)) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some i, some j => (pathGraph m).Adj i j
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | none => exact h
    | some i => exact (pathGraph m).loopless.irrefl i h⟩

/-- Definitional expansion of `fanGraph`. -/
theorem fanGraph_def (m : ℕ) :
    fanGraph m =
      { Adj := fun u v ↦
          match u, v with
          | none, none => False
          | none, some _ => True
          | some _, none => True
          | some i, some j => (pathGraph m).Adj i j
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨fun u h ↦ by
          cases u with
          | none => exact h
          | some i => exact (pathGraph m).loopless.irrefl i h⟩ } := by
  rfl

/-- The hub `none` of `fanGraph m` is not self-adjacent. -/
theorem not_fanGraph_adj_none_none (m : ℕ) : ¬ (fanGraph m).Adj none none := by
  exact id

/-- The hub `none` of `fanGraph m` is adjacent to every path vertex `some i`. -/
@[simp]
theorem fanGraph_adj_none_some (m : ℕ) (i : Fin m) : (fanGraph m).Adj none (some i) := by
  trivial

/-- Every path vertex `some i` of `fanGraph m` is adjacent to the hub `none`. -/
@[simp]
theorem fanGraph_adj_some_none (m : ℕ) (i : Fin m) : (fanGraph m).Adj (some i) none := by
  trivial

/-- Two path vertices `some i` and `some j` are adjacent in `fanGraph m` iff `i` and `j` are
adjacent in `pathGraph m`. -/
@[simp]
theorem fanGraph_adj_some_some (m : ℕ) (i j : Fin m) :
    (fanGraph m).Adj (some i) (some j) ↔ (pathGraph m).Adj i j := by
  rfl

/-- Decidable adjacency for `fanGraph`. -/
instance instDecidableRelFanGraphAdj (m : ℕ) : DecidableRel (fanGraph m).Adj
  | none, none => isFalse (not_fanGraph_adj_none_none m)
  | none, some i => isTrue (fanGraph_adj_none_some m i)
  | some i, none => isTrue (fanGraph_adj_some_none m i)
  | some i, some j => decidable_of_iff _ (fanGraph_adj_some_some m i j).symm

/-- The hub vertex `none` of `fanGraph m` is universal. -/
theorem isUniversal_fanGraph_none (m : ℕ) : (fanGraph m).IsUniversal none := fun v hv ↦ by
  cases v with
  | none => exact (hv rfl).elim
  | some i => exact fanGraph_adj_none_some m i

/-- Every fan graph `fanGraph m` is connected. -/
theorem connected_fanGraph (m : ℕ) : (fanGraph m).Connected :=
  Connected.of_isUniversal (isUniversal_fanGraph_none m)

/-- The fan graph `fanGraph m` has `m + 1` vertices. -/
theorem card_fanGraph_verts (m : ℕ) : Fintype.card (Option (Fin m)) = m + 1 := by
  simp

/-- The hub `none` of `fanGraph m` has degree `m`. -/
theorem degree_fanGraph_none (m : ℕ) : (fanGraph m).degree none = m := by
  have hset : (fanGraph m).neighborFinset none = Finset.univ.image some := by
    ext (_ | i) <;> simp
  rw [← card_neighborFinset_eq_degree, hset,
    Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ, Fintype.card_fin]

/-- For `2 ≤ m`, the first path endpoint `some ⟨0, _⟩` in `fanGraph m` has degree `2`. -/
theorem degree_fanGraph_some_zero {m : ℕ} (hm : 2 ≤ m) :
    (fanGraph m).degree (some ⟨0, by omega⟩) = 2 := by
  have hset : (fanGraph m).neighborFinset (some ⟨0, by omega⟩) =
      {none, some ⟨1, by omega⟩} := by
    ext (_ | j) <;> simp [pathGraph_adj, Fin.ext_iff, eq_comm]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair (by simp)]

/-- For `2 ≤ m`, the last path endpoint `some ⟨m - 1, _⟩` in `fanGraph m` has degree `2`. -/
theorem degree_fanGraph_some_last {m : ℕ} (hm : 2 ≤ m) :
    (fanGraph m).degree (some ⟨m - 1, by omega⟩) = 2 := by
  have hset : (fanGraph m).neighborFinset (some ⟨m - 1, by omega⟩) =
      {none, some ⟨m - 2, by omega⟩} := by
    ext (_ | j)
    · simp
    · simp only [mem_neighborFinset, fanGraph_adj_some_some, pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Option.some.injEq, Fin.ext_iff, false_or]
      have hj := j.isLt
      omega
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_pair (by simp)]

/-- Every interior path vertex `some i` (`0 < i` and `i + 1 < m`) in `fanGraph m` has degree `3`. -/
theorem degree_fanGraph_some_interior {m : ℕ} {i : Fin m} (h0 : 0 < i.val) (hm : i.val + 1 < m) :
    (fanGraph m).degree (some i) = 3 := by
  have hset : (fanGraph m).neighborFinset (some i) =
      {none, some ⟨i.val - 1, by omega⟩, some ⟨i.val + 1, by omega⟩} := by
    ext (_ | j)
    · simp
    · simp only [mem_neighborFinset, fanGraph_adj_some_some, pathGraph_adj, Finset.mem_insert,
        Finset.mem_singleton, reduceCtorEq, Option.some.injEq, Fin.ext_iff, false_or]
      have hj := j.isLt
      omega
  have hne1 : (none : Option (Fin m)) ∉
      ({some ⟨i.val - 1, by omega⟩, some ⟨i.val + 1, by omega⟩} : Finset (Option (Fin m))) := by
    simp
  have hne2 : (some ⟨i.val - 1, by omega⟩ : Option (Fin m)) ≠ some ⟨i.val + 1, by omega⟩ := by
    simp only [ne_eq, Option.some.injEq, Fin.ext_iff]
    omega
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hne1,
    Finset.card_pair hne2]

/-! ### Ladder Graph $L_m$, Prism Graph $Y_m$, and Book Graph $B_m$ -/

/-- The ladder graph $L_m = P_m \square P_2$ on `Fin m × Fin 2` of order $2m$. -/
def ladderGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) :=
  pathGraph m □ pathGraph 2

/-- Definitional expansion of `ladderGraph`. -/
theorem ladderGraph_def (m : ℕ) : ladderGraph m = pathGraph m □ pathGraph 2 := by
  rfl

/-- Adjacency characterization for `ladderGraph m`. -/
@[simp, grind =]
theorem ladderGraph_adj {m : ℕ} {x y : Fin m × Fin 2} :
    (ladderGraph m).Adj x y ↔
      ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2 = y.2) ∨
        (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  rw [ladderGraph_def, boxProd_adj, pathGraph_adj, pathGraph_two_eq_top, top_adj]

/-- Decidable adjacency for `ladderGraph`. -/
instance instDecidableRelLadderGraphAdj (m : ℕ) : DecidableRel (ladderGraph m).Adj :=
  fun _ _ ↦ decidable_of_iff _ ladderGraph_adj.symm

/-- Rewriting `ladderGraph m` using `pathGraph 2 = ⊤`. -/
theorem ladderGraph_eq_boxProd_top (m : ℕ) :
    ladderGraph m = pathGraph m □ (⊤ : SimpleGraph (Fin 2)) := by
  rw [ladderGraph_def, pathGraph_two_eq_top]

/-- For `1 ≤ m`, `ladderGraph m` is connected. -/
theorem connected_ladderGraph {m : ℕ} (hm : 1 ≤ m) : (ladderGraph m).Connected := by
  rw [ladderGraph_eq_boxProd_top]
  exact (connected_pathGraph.mpr (by omega)).boxProd connected_top

/-- The ladder graph `ladderGraph m` has `2 * m` vertices. -/
theorem card_ladderGraph_verts (m : ℕ) : Fintype.card (Fin m × Fin 2) = 2 * m := by
  simp [mul_comm]

/-- The prism graph $Y_m = C_m \square P_2$ on `Fin m × Fin 2` of order $2m$. -/
def prismGraph (m : ℕ) : SimpleGraph (Fin m × Fin 2) :=
  cycleGraph m □ pathGraph 2

/-- Definitional expansion of `prismGraph`. -/
theorem prismGraph_def (m : ℕ) : prismGraph m = cycleGraph m □ pathGraph 2 := by
  rfl

/-- Adjacency characterization for `prismGraph m`. -/
@[simp, grind =]
theorem prismGraph_adj {m : ℕ} {x y : Fin m × Fin 2} :
    (prismGraph m).Adj x y ↔
      ((cycleGraph m).Adj x.1 y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  rw [prismGraph_def, boxProd_adj, pathGraph_two_eq_top, top_adj]

/-- Decidable adjacency for `prismGraph`. -/
instance instDecidableRelPrismGraphAdj (m : ℕ) : DecidableRel (prismGraph m).Adj :=
  fun _ _ ↦ decidable_of_iff _ prismGraph_adj.symm

/-- Rewriting `prismGraph m` using `pathGraph 2 = ⊤`. -/
theorem prismGraph_eq_boxProd_top (m : ℕ) :
    prismGraph m = cycleGraph m □ (⊤ : SimpleGraph (Fin 2)) := by
  rw [prismGraph_def, pathGraph_two_eq_top]

/-- For `1 ≤ m`, `prismGraph m` is connected. -/
theorem connected_prismGraph {m : ℕ} (hm : 1 ≤ m) : (prismGraph m).Connected := by
  rw [prismGraph_eq_boxProd_top]
  exact (connected_cycleGraph hm).boxProd connected_top

/-- The prism graph `prismGraph m` has `2 * m` vertices. -/
theorem card_prismGraph_verts (m : ℕ) : Fintype.card (Fin m × Fin 2) = 2 * m := by
  simp [mul_comm]

/-- Rewriting canonical `SimpleGraph.squareBookGraph m` as the Cartesian product $S_m \square P_2$
of the star graph `starGraph (none : Option (Fin m))` with `pathGraph 2`. -/
theorem squareBookGraph_eq_starGraph_boxProd_pathGraph_two (m : ℕ) :
    squareBookGraph m = starGraph (none : Option (Fin m)) □ pathGraph 2 := by
  rw [squareBookGraph_def, pathGraph_two_eq_top]

/-! ### Helm Graph $H_m$ and Wheel Degree Helpers -/

/-- The helm graph $H_m$ on `Option (Fin m) ⊕ Fin m` of order $2m + 1$, obtained from the wheel
graph `wheelGraph m` on `.inl` by attaching a pendant leaf `.inr i` ($v_{i+1}$) to each rim
vertex `.inl (some i)` ($u_{i+1}$). -/
def helmGraph (m : ℕ) : SimpleGraph (Option (Fin m) ⊕ Fin m) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => (wheelGraph m).Adj x y
    | .inl (some i), .inr j => i = j
    | .inr i, .inl (some j) => i = j
    | _, _ => False
  symm := ⟨fun u v h ↦ by
    rcases u with (_ | i) | i <;> rcases v with (_ | j) | j <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun u h ↦ by
    rcases u with (_ | i) | i
    · exact h
    · exact (cycleGraph m).loopless.irrefl i h
    · exact h⟩

/-- Definitional expansion of `helmGraph`. -/
theorem helmGraph_def (m : ℕ) :
    helmGraph m =
      { Adj := fun u v ↦
          match u, v with
          | .inl x, .inl y => (wheelGraph m).Adj x y
          | .inl (some i), .inr j => i = j
          | .inr i, .inl (some j) => i = j
          | _, _ => False
        symm := ⟨fun u v h ↦ by
          rcases u with (_ | i) | i <;> rcases v with (_ | j) | j <;>
            simp_all [SimpleGraph.adj_comm]⟩
        loopless := ⟨fun u h ↦ by
          rcases u with (_ | i) | i
          · exact h
          · exact (cycleGraph m).loopless.irrefl i h
          · exact h⟩ } := by
  rfl

/-- Adjacency between two wheel vertices in `helmGraph m`. -/
@[simp]
theorem helmGraph_adj_inl_inl (m : ℕ) (x y : Option (Fin m)) :
    (helmGraph m).Adj (.inl x) (.inl y) ↔ (wheelGraph m).Adj x y := by
  rfl

/-- The wheel hub `.inl none` is never adjacent to a pendant vertex `.inr j` in `helmGraph m`. -/
@[simp]
theorem helmGraph_adj_inl_none_inr (m : ℕ) (j : Fin m) :
    ¬ (helmGraph m).Adj (.inl none) (.inr j) := by
  exact id

/-- A pendant vertex `.inr i` is never adjacent to the wheel hub `.inl none` in `helmGraph m`. -/
@[simp]
theorem helmGraph_adj_inr_inl_none (m : ℕ) (i : Fin m) :
    ¬ (helmGraph m).Adj (.inr i) (.inl none) := by
  exact id

/-- A rim vertex `.inl (some i)` is adjacent to a pendant vertex `.inr j` in `helmGraph m` iff
`i = j`. -/
@[simp]
theorem helmGraph_adj_inl_some_inr (m : ℕ) (i j : Fin m) :
    (helmGraph m).Adj (.inl (some i)) (.inr j) ↔ i = j := by
  rfl

/-- A pendant vertex `.inr i` is adjacent to a rim vertex `.inl (some j)` in `helmGraph m` iff
`i = j`. -/
@[simp]
theorem helmGraph_adj_inr_inl_some (m : ℕ) (i j : Fin m) :
    (helmGraph m).Adj (.inr i) (.inl (some j)) ↔ i = j := by
  rfl

/-- Two pendant vertices `.inr i` and `.inr j` are never adjacent in `helmGraph m`. -/
@[simp]
theorem helmGraph_adj_inr_inr (m : ℕ) (i j : Fin m) :
    ¬ (helmGraph m).Adj (.inr i) (.inr j) := by
  exact id

/-- Decidable adjacency for `helmGraph`. -/
instance instDecidableRelHelmGraphAdj (m : ℕ) : DecidableRel (helmGraph m).Adj
  | .inl x, .inl y => decidable_of_iff _ (helmGraph_adj_inl_inl m x y).symm
  | .inl none, .inr j => isFalse (helmGraph_adj_inl_none_inr m j)
  | .inl (some i), .inr j => decidable_of_iff _ (helmGraph_adj_inl_some_inr m i j).symm
  | .inr i, .inl none => isFalse (helmGraph_adj_inr_inl_none m i)
  | .inr i, .inl (some j) => decidable_of_iff _ (helmGraph_adj_inr_inl_some m i j).symm
  | .inr i, .inr j => isFalse (helmGraph_adj_inr_inr m i j)

/-- Every helm graph `helmGraph m` is connected. -/
theorem connected_helmGraph (m : ℕ) : (helmGraph m).Connected where
  preconnected u v := by
    have hhub (w : Option (Fin m) ⊕ Fin m) : (helmGraph m).Reachable w (.inl none) := by
      rcases w with x | i
      · exact ((connected_wheelGraph m).preconnected x none).map
          { toFun := Sum.inl, map_rel' := (helmGraph_adj_inl_inl m _ _).mpr }
      · exact (Adj.reachable ((helmGraph_adj_inr_inl_some m i i).mpr rfl)).trans
          (Adj.reachable (by simp))
    exact (hhub u).trans (hhub v).symm

/-- The helm graph `helmGraph m` has `2 * m + 1` vertices. -/
theorem card_helmGraph_verts (m : ℕ) : Fintype.card (Option (Fin m) ⊕ Fin m) = 2 * m + 1 := by
  simp
  omega

/-- The hub `.inl none` of `helmGraph m` has degree `m`. -/
theorem degree_helmGraph_hub (m : ℕ) : (helmGraph m).degree (.inl none) = m := by
  have hset : (helmGraph m).neighborFinset (.inl none) =
      Finset.univ.image fun i : Fin m ↦ .inl (some i) := by
    ext ((_ | i) | i) <;> simp
  have hinj : Function.Injective (fun i : Fin m ↦ (Sum.inl (some i) : Option (Fin m) ⊕ Fin m)) :=
    fun _ _ h ↦ Option.some.inj (Sum.inl.inj h)
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_image_of_injective _ hinj,
    Finset.card_univ, Fintype.card_fin]

/-- Every pendant vertex `.inr i` of `helmGraph m` has degree `1`. -/
theorem degree_helmGraph_pendant (m : ℕ) (i : Fin m) : (helmGraph m).degree (.inr i) = 1 := by
  have hset : (helmGraph m).neighborFinset (.inr i) = {.inl (some i)} := by
    ext ((_ | j) | j) <;> simp [eq_comm]
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]

/-- For `3 ≤ m`, every rim vertex `.inl (some i)` of `helmGraph m` has degree `4`. -/
theorem degree_helmGraph_rim {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (helmGraph m).degree (.inl (some i)) = 4 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hset : (helmGraph (k + 3)).neighborFinset (.inl (some i)) =
      insert (.inl none) (insert (.inr i)
        (((cycleGraph (k + 3)).neighborFinset i).image fun j ↦ .inl (some j))) := by
    ext ((_ | j) | j) <;> simp [eq_comm]
  have hne1 : (.inl none : Option (Fin (k + 3)) ⊕ Fin (k + 3)) ∉
      insert (.inr i) (((cycleGraph (k + 3)).neighborFinset i).image fun j ↦ .inl (some j)) := by
    simp
  have hne2 : (.inr i : Option (Fin (k + 3)) ⊕ Fin (k + 3)) ∉
      ((cycleGraph (k + 3)).neighborFinset i).image fun j ↦ .inl (some j) := by
    simp
  have hinj : Function.Injective
      (fun j : Fin (k + 3) ↦ (Sum.inl (some j) : Option (Fin (k + 3)) ⊕ Fin (k + 3))) :=
    fun _ _ h ↦ Option.some.inj (Sum.inl.inj h)
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hne1,
    Finset.card_insert_of_notMem hne2, Finset.card_image_of_injective _ hinj,
    card_neighborFinset_eq_degree, cycleGraph_degree_three_le]

/-- The hub `none` of `wheelGraph m` has degree `m`. -/
theorem degree_wheelGraph_none (m : ℕ) : (wheelGraph m).degree none = m := by
  have hset : (wheelGraph m).neighborFinset none = Finset.univ.image some := by
    ext (_ | i) <;> simp
  rw [← card_neighborFinset_eq_degree, hset,
    Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_univ, Fintype.card_fin]

/-- For `3 ≤ m`, every rim vertex `some i` of `wheelGraph m` has degree `3`. -/
theorem degree_wheelGraph_some {m : ℕ} (hm : 3 ≤ m) (i : Fin m) :
    (wheelGraph m).degree (some i) = 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  have hset : (wheelGraph (k + 3)).neighborFinset (some i) =
      insert none (((cycleGraph (k + 3)).neighborFinset i).image some) := by
    ext (_ | j) <;> simp
  have hne : (none : Option (Fin (k + 3))) ∉
      ((cycleGraph (k + 3)).neighborFinset i).image some := by
    simp
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hne,
    Finset.card_image_of_injective _ (Option.some_injective _), card_neighborFinset_eq_degree,
    cycleGraph_degree_three_le]

end Papers.arxiv_2111_12239
