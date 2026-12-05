module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Krzyziński, Paweł Rzążewski, Szymon
   Tur, "Coloring squares of planar graphs with small maximum degree", arXiv:2105.11235,
   https://arxiv.org/abs/2105.11235. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2105_11235.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Distance-2 Greedy Recoloring, Blocked-Color Bounds, and Cutvertex Gluing (`arXiv:2105.11235v1`)

Develops the reducible-configuration recoloring machinery and sharp blocked-color counting bounds
used in Section 3.1 (`forbidden_configurations.tex`) of `arXiv:2105.11235v1`:

1. **Proper distance-2 colorings** (`IsProperDistTwoColoring`) and equivalence with
   `(G.graphPower 2).Colorable k` (`colorable_graphPower_two_iff`).
2. **Single-vertex greedy extension** (`exists_colorable_of_blockedColors_lt` and
   `exists_colorable_of_punctured_graph`) extending a coloring on `{x : V // x ≠ v}` whenever
   fewer than `k` colors are blocked at `v`.
3. **Exact sphere-counting identity and sharp blocked-color upper bounds**
   (`card_distTwoSphere_add_savings`, `card_blocked_general`, `card_blocked_le_degree_mul`,
   `card_blocked_with_adj_pair`, `card_blocked_with_two_adj_pairs`,
   `card_blocked_with_four_cycle`, `card_blocked_with_two_four_cycles`).
4. **Two-vertex greedy recoloring after edge deletion** (`exists_colorable_of_deleteEdge_recolor`
   and `exists_colorable_of_deleteEdge_sphere_lt`).
5. **Cutvertex distance-2 coloring gluing** (`colorable_graphPower_two_of_cutvertex`) via color
   permutation matching the cutvertex color and separating neighbor color sets.

## Formalization notes

None.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2105_11235

/-! ### 1. Proper Distance-2 Colorings and `(G.graphPower 2).Colorable k` -/

section ProperDistTwoColoring

variable {V : Type*}

/-- A map `c : V → Fin k` is a proper distance-2 `k`-coloring of `G` if every pair of distinct
vertices at distance at most `2` in `G` receives distinct colors. -/
def IsProperDistTwoColoring (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → distLeTwo G u v → c u ≠ c v

/-- Definitional expansion of `IsProperDistTwoColoring`. -/
lemma isProperDistTwoColoring_def (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) :
    IsProperDistTwoColoring G k c = (∀ ⦃u v : V⦄, u ≠ v → distLeTwo G u v → c u ≠ c v) :=
  Eq.refl _

@[simp]
theorem isProperDistTwoColoring_iff (G : SimpleGraph V) (k : ℕ) (c : V → Fin k) :
    IsProperDistTwoColoring G k c ↔ ∀ ⦃u v : V⦄, u ≠ v → distLeTwo G u v → c u ≠ c v :=
  Iff.rfl

/-- Bundles an `IsProperDistTwoColoring` witness as a proper vertex coloring of `G.graphPower 2`. -/
def IsProperDistTwoColoring.toColoring {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsProperDistTwoColoring G k c) : (G.graphPower 2).Coloring (Fin k) :=
  Coloring.mk c fun hadj ↦
    let ⟨huv, hd⟩ := (graphPower_two_adj_iff_distLeTwo G _ _).mp hadj
    hc huv hd

@[simp]
theorem IsProperDistTwoColoring.toColoring_apply {G : SimpleGraph V} {k : ℕ} {c : V → Fin k}
    (hc : IsProperDistTwoColoring G k c) (v : V) : hc.toColoring v = c v :=
  Eq.refl _

/-- Every proper `Fin k`-coloring of `G.graphPower 2` satisfies `IsProperDistTwoColoring`. -/
theorem isProperDistTwoColoring_of_coloring {G : SimpleGraph V} {k : ℕ}
    (C : (G.graphPower 2).Coloring (Fin k)) : IsProperDistTwoColoring G k C :=
  fun _ _ huv hd ↦ C.valid ((graphPower_two_adj_iff_distLeTwo G _ _).mpr ⟨huv, hd⟩)

/-- `G.graphPower 2` is `k`-colorable if and only if `G` admits a proper distance-2 `k`-coloring. -/
theorem colorable_graphPower_two_iff (G : SimpleGraph V) (k : ℕ) :
    (G.graphPower 2).Colorable k ↔ ∃ c : V → Fin k, IsProperDistTwoColoring G k c :=
  ⟨fun ⟨C⟩ ↦ ⟨C, isProperDistTwoColoring_of_coloring C⟩, fun ⟨_, hc⟩ ↦ ⟨hc.toColoring⟩⟩

/-- If every distinct distance-at-most-`2` pair in `G` also has distance at most `2` in `H`, then
any `k`-coloring of `H.graphPower 2` transfers to `G.graphPower 2`. -/
theorem colorable_graphPower_two_of_distLeTwo_imp {G H : SimpleGraph V} {k : ℕ}
    (h : ∀ ⦃u v : V⦄, u ≠ v → distLeTwo G u v → distLeTwo H u v)
    (hH : (H.graphPower 2).Colorable k) : (G.graphPower 2).Colorable k := by
  rw [colorable_graphPower_two_iff] at hH ⊢
  exact let ⟨c, hc⟩ := hH; ⟨c, fun _ _ huv hd ↦ hc huv (h huv hd)⟩

end ProperDistTwoColoring

/-! ### 2. Punctured Distance-2 Sphere, Blocked Colors, and Single-Vertex Extension -/

section SingleVertexExtension

private lemma pair_subset {β : Type*} [DecidableEq β] {a b : β} {s : Finset β}
    (ha : a ∈ s) (hb : b ∈ s) : ({a, b} : Finset β) ⊆ s :=
  Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩

variable {V α : Type*} [Fintype V]

/-- When `G.degree v ≤ 1`, removing `v` without adding edges preserves distance at most `2` among
all distinct vertices in `{x : V // x ≠ v}`. -/
theorem distLeTwo_induce_compl_of_degree_le_one {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} (hdeg : G.degree v ≤ 1) ⦃x y : {x : V // x ≠ v}⦄ (hxy : x ≠ y)
    (hd : distLeTwo G x.1 y.1) : distLeTwo (G.induce {u : V | u ≠ v}) x y := by
  classical
  rw [distLeTwo_def] at hd ⊢
  rcases hd with hval | hadj | ⟨w, hxw, hwy⟩
  · exact Or.inl (Subtype.ext hval)
  · exact Or.inr (Or.inl hadj)
  · by_cases hw : w = v
    · subst hw
      have hsub := pair_subset ((G.mem_neighborFinset w x.1).mpr hxw.symm)
        ((G.mem_neighborFinset w y.1).mpr hwy)
      have hne : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
      have h2 : 2 ≤ G.degree w := by simpa [Finset.card_pair hne] using Finset.card_le_card hsub
      exact absurd (h2.trans hdeg) (by decide)
    · exact Or.inr (Or.inr ⟨⟨w, hw⟩, hxw, hwy⟩)

variable [DecidableEq V]

/-- Finite set of vertices distinct from `v` at graph distance at most `2` from `v` in `G`. -/
def distTwoSphere (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).biUnion fun w ↦ insert w ((G.neighborFinset w).erase v)

/-- Definitional expansion of `distTwoSphere`. -/
lemma distTwoSphere_def (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    distTwoSphere G v =
      (G.neighborFinset v).biUnion fun w ↦ insert w ((G.neighborFinset w).erase v) :=
  Eq.refl _

@[simp]
theorem mem_distTwoSphere (G : SimpleGraph V) [DecidableRel G.Adj] {v u : V} :
    u ∈ distTwoSphere G v ↔ u ≠ v ∧ distLeTwo G v u := by
  rw [distTwoSphere_def, Finset.mem_biUnion, distLeTwo_def]
  constructor
  · rintro ⟨w, hw, hu⟩
    have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨hvw.ne.symm, Or.inr (Or.inl hvw)⟩
    · obtain ⟨huv, hwu⟩ := Finset.mem_erase.mp hu'
      exact ⟨huv, Or.inr (Or.inr ⟨w, hvw, (G.mem_neighborFinset w u).mp hwu⟩)⟩
  · rintro ⟨huv, rfl | hvu | ⟨w, hvw, hwu⟩⟩
    · exact (huv rfl).elim
    · exact ⟨u, (G.mem_neighborFinset v u).mpr hvu, Finset.mem_insert_self _ _⟩
    · exact ⟨w, (G.mem_neighborFinset v w).mpr hvw,
        Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huv, (G.mem_neighborFinset w u).mpr hwu⟩)⟩

/-- Set of colors `c u` blocked for `v` by vertices `u ≠ v` at distance at most `2` from `v`. -/
def blockedColors [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → α) (v : V) : Finset α :=
  (distTwoSphere G v).image c

/-- Definitional expansion of `blockedColors`. -/
lemma blockedColors_def [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → α) (v : V) : blockedColors G c v = (distTwoSphere G v).image c :=
  Eq.refl _

@[simp]
theorem mem_blockedColors [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj]
    {c : V → α} {v : V} {color : α} :
    color ∈ blockedColors G c v ↔ ∃ u : V, u ≠ v ∧ distLeTwo G v u ∧ c u = color := by
  simp only [blockedColors_def, Finset.mem_image, mem_distTwoSphere, and_assoc]

/-- Set of colors blocked for `v` by a partial coloring `c : {x : V // x ≠ v} → α` on the
punctured vertex set. -/
def blockedColorsCompl [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (c : {x : V // x ≠ v} → α) : Finset α :=
  (distTwoSphere G v).attach.image fun u ↦ c ⟨u.1, ((mem_distTwoSphere G).mp u.2).1⟩

/-- Definitional expansion of `blockedColorsCompl`. -/
lemma blockedColorsCompl_def [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (c : {x : V // x ≠ v} → α) :
    blockedColorsCompl G c =
      (distTwoSphere G v).attach.image fun u ↦ c ⟨u.1, ((mem_distTwoSphere G).mp u.2).1⟩ :=
  Eq.refl _

@[simp]
theorem mem_blockedColorsCompl [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    {c : {x : V // x ≠ v} → α} {color : α} :
    color ∈ blockedColorsCompl G c ↔
      ∃ x : {x : V // x ≠ v}, distLeTwo G v x.1 ∧ c x = color := by
  rw [blockedColorsCompl_def, Finset.mem_image]
  exact ⟨fun ⟨⟨u, hu⟩, _, hcol⟩ ↦ ⟨⟨u, ((mem_distTwoSphere G).mp hu).1⟩,
      ((mem_distTwoSphere G).mp hu).2, hcol⟩,
    fun ⟨⟨u, huv⟩, hd, hcol⟩ ↦ ⟨⟨u, (mem_distTwoSphere G).mpr ⟨huv, hd⟩⟩,
      Finset.mem_attach _ _, hcol⟩⟩

theorem blockedColors_extend [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj] {v : V}
    (c : {x : V // x ≠ v} → α) (d : α) :
    blockedColors G (fun u ↦ if hu : u = v then d else c ⟨u, hu⟩) v = blockedColorsCompl G c := by
  ext color
  simp only [mem_blockedColors, mem_blockedColorsCompl]
  exact ⟨fun ⟨u, huv, hd, hcol⟩ ↦ ⟨⟨u, huv⟩, hd, by simpa [huv] using hcol⟩,
    fun ⟨⟨u, huv⟩, hd, hcol⟩ ↦ ⟨u, huv, hd, by simp [huv, hcol]⟩⟩

theorem card_blockedColors_le_distTwoSphere [DecidableEq α] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → α) (v : V) :
    (blockedColors G c v).card ≤ (distTwoSphere G v).card :=
  Finset.card_image_le

theorem card_blockedColorsCompl_le_distTwoSphere [DecidableEq α] (G : SimpleGraph V)
    [DecidableRel G.Adj] {v : V} (c : {x : V // x ≠ v} → α) :
    (blockedColorsCompl G c).card ≤ (distTwoSphere G v).card := by
  rw [blockedColorsCompl_def]; exact Finset.card_image_le.trans (by simp)

private theorem exists_color_notMem {k : ℕ} {B : Finset (Fin k)} (hB : B.card < k) :
    ∃ α : Fin k, α ∉ B := by
  obtain ⟨α, -, hα⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show B.card < (Finset.univ : Finset (Fin k)).card by simpa using hB)
  exact ⟨α, hα⟩

/-- Single-vertex greedy distance-2 color extension: if `c` colors `{x : V // x ≠ v}` without
distance-at-most-`2` conflicts in `G` and blocks fewer than `k` colors at `v`, then
`G.graphPower 2` is `k`-colorable. -/
theorem exists_colorable_of_blockedColors_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {k : ℕ} (c : {x : V // x ≠ v} → Fin k)
    (hc : ∀ ⦃x y : {x : V // x ≠ v}⦄, x ≠ y → distLeTwo G x.1 y.1 → c x ≠ c y)
    (hcard : (blockedColorsCompl G c).card < k) :
    (G.graphPower 2).Colorable k := by
  obtain ⟨α, hα⟩ := exists_color_notMem hcard
  rw [colorable_graphPower_two_iff]
  refine ⟨fun u ↦ if hu : u = v then α else c ⟨u, hu⟩, fun x y hxy hd ↦ ?_⟩
  by_cases hx : x = v
  · subst hx; have hy : y ≠ x := hxy.symm
    simp only [↓reduceDIte, hy]
    exact fun heq ↦ hα ((mem_blockedColorsCompl G).mpr ⟨⟨y, hy⟩, hd, heq.symm⟩)
  · by_cases hy : y = v
    · subst hy; simp only [hx, ↓reduceDIte]
      exact fun heq ↦ hα ((mem_blockedColorsCompl G).mpr ⟨⟨x, hx⟩, hd.symm, heq⟩)
    · simp only [hx, hy, ↓reduceDIte]
      exact hc (fun h ↦ hxy (congrArg Subtype.val h)) hd

/-- Single-vertex greedy reduction via a modified graph `G'` on `{x : V // x ≠ v}`: if
`G'.graphPower 2` is `k`-colorable, `G'` preserves distance-at-most-`2` among vertices distinct
from `v`, and `(distTwoSphere G v).card < k`, then `G.graphPower 2` is `k`-colorable. -/
theorem exists_colorable_of_punctured_graph {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {k : ℕ} (G' : SimpleGraph {x : V // x ≠ v})
    (hcol : (G'.graphPower 2).Colorable k)
    (hdist : ∀ ⦃x y : {x : V // x ≠ v}⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y)
    (hcard : (distTwoSphere G v).card < k) :
    (G.graphPower 2).Colorable k := by
  obtain ⟨c, hc⟩ := (colorable_graphPower_two_iff G' k).mp hcol
  exact exists_colorable_of_blockedColors_lt c (fun _ _ hxy hd ↦ hc hxy (hdist hxy hd))
    ((card_blockedColorsCompl_le_distTwoSphere G c).trans_lt hcard)

end SingleVertexExtension

/-! ### 3. Exact Sphere-Counting Identity and Sharp Blocked-Color Upper Bounds -/

section BlockedColorBounds

private theorem card_biUnion_add_multiplicity {ι β : Type*} [DecidableEq β]
    (S : Finset ι) (F : ι → Finset β) :
    (S.biUnion F).card + ∑ z ∈ S.biUnion F, ((S.filter fun x ↦ z ∈ F x).card - 1) =
      ∑ x ∈ S, (F x).card := by
  have hsum : ∑ x ∈ S, (F x).card = ∑ z ∈ S.biUnion F, (S.filter fun x ↦ z ∈ F x).card := by
    calc
      ∑ x ∈ S, (F x).card = ∑ x ∈ S, ∑ z ∈ S.biUnion F, if z ∈ F x then 1 else 0 :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem F hx),
            Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ z ∈ S.biUnion F, ∑ x ∈ S, if z ∈ F x then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ S.biUnion F, (S.filter fun x ↦ z ∈ F x).card :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.card_filter]
  rw [hsum, Finset.card_eq_sum_ones (S.biUnion F), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  obtain ⟨x, hx, hzx⟩ := Finset.mem_biUnion.mp hz
  have hpos : 1 ≤ (S.filter fun y ↦ z ∈ F y).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, hzx⟩⟩
  omega

variable {V α : Type*} [Fintype V] [DecidableEq V]

/-- Neighbors of `w` lying strictly outside `insert v (G.neighborFinset v)`. -/
def distTwoOutNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Finset V :=
  G.neighborFinset w \ insert v (G.neighborFinset v)

/-- Definitional expansion of `distTwoOutNeighbors`. -/
lemma distTwoOutNeighbors_def (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) :
    distTwoOutNeighbors G v w = G.neighborFinset w \ insert v (G.neighborFinset v) :=
  Eq.refl _

@[simp]
theorem mem_distTwoOutNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] {v w z : V} :
    z ∈ distTwoOutNeighbors G v w ↔ G.Adj w z ∧ z ≠ v ∧ ¬ G.Adj v z := by
  simp [distTwoOutNeighbors_def, SimpleGraph.mem_neighborFinset]

private theorem one_add_card_outNeighbors_add_inter (G : SimpleGraph V) [DecidableRel G.Adj]
    {v w : V} (hvw : w ∈ G.neighborFinset v) :
    1 + (distTwoOutNeighbors G v w).card + (G.neighborFinset w ∩ G.neighborFinset v).card =
      G.degree w := by
  have hvw_adj : G.Adj v w := (G.mem_neighborFinset v w).mp hvw
  have hpart : G.neighborFinset w ∩ insert v (G.neighborFinset v) =
      insert v (G.neighborFinset w ∩ G.neighborFinset v) := by
    ext z; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
    exact ⟨fun ⟨hwz, h⟩ ↦ h.elim Or.inl (fun hvz ↦ Or.inr ⟨hwz, hvz⟩),
      fun h ↦ h.elim (fun hzv ↦ by subst hzv; exact ⟨hvw_adj.symm, Or.inl rfl⟩)
        (fun ⟨hwz, hvz⟩ ↦ ⟨hwz, Or.inr hvz⟩)⟩
  have hv_notMem : v ∉ G.neighborFinset w ∩ G.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset w)
    (insert v (G.neighborFinset v))
  rw [← distTwoOutNeighbors_def, hpart, Finset.card_insert_of_notMem hv_notMem,
    G.card_neighborFinset_eq_degree] at hsdiff
  omega

/-- Exact identity decomposing `∑ u ∈ N(v), deg(u)` into `(distTwoSphere G v).card`, the internal
ordered edges in `G[N(v)]`, and the external shared-neighbor multiplicities outside
`insert v N(v)`. -/
theorem card_distTwoSphere_add_savings (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (distTwoSphere G v).card +
      (∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card) +
      (∑ z ∈ (G.neighborFinset v).biUnion (distTwoOutNeighbors G v),
        (((G.neighborFinset v).filter fun w ↦ z ∈ distTwoOutNeighbors G v w).card - 1)) =
      ∑ w ∈ G.neighborFinset v, G.degree w := by
  have hunion : distTwoSphere G v =
      G.neighborFinset v ∪ (G.neighborFinset v).biUnion (distTwoOutNeighbors G v) := by
    ext z; simp only [mem_distTwoSphere, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      Finset.mem_biUnion, mem_distTwoOutNeighbors, distLeTwo_def]
    exact ⟨fun ⟨hzv, h⟩ ↦ h.elim (fun h ↦ (hzv h.symm).elim) (fun h ↦ h.elim Or.inl
        fun ⟨w, hvw, hwz⟩ ↦ if hvz : G.Adj v z then Or.inl hvz else Or.inr ⟨w, hvw, hwz, hzv, hvz⟩),
      fun h ↦ h.elim (fun hvz ↦ ⟨hvz.ne.symm, Or.inr (Or.inl hvz)⟩)
        fun ⟨w, hvw, hwz, hzv, _⟩ ↦ ⟨hzv, Or.inr (Or.inr ⟨w, hvw, hwz⟩)⟩⟩
  have hdisj : Disjoint (G.neighborFinset v)
      ((G.neighborFinset v).biUnion (distTwoOutNeighbors G v)) :=
    Finset.disjoint_left.mpr fun z hz hbi ↦
      let ⟨_, _, hwz⟩ := Finset.mem_biUnion.mp hbi
      ((mem_distTwoOutNeighbors G).mp hwz).2.2 ((G.mem_neighborFinset v z).mp hz)
  have hcard : (distTwoSphere G v).card =
      (G.neighborFinset v).card +
        ((G.neighborFinset v).biUnion (distTwoOutNeighbors G v)).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hbi := card_biUnion_add_multiplicity (G.neighborFinset v) (distTwoOutNeighbors G v)
  have hdeg : ∑ w ∈ G.neighborFinset v, G.degree w =
      (G.neighborFinset v).card + (∑ w ∈ G.neighborFinset v, (distTwoOutNeighbors G v w).card) +
        (∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card) := by
    rw [Finset.sum_congr rfl fun w hw ↦ (one_add_card_outNeighbors_add_inter G hw).symm]
    simp [Finset.sum_add_distrib]
  omega

/-- General upper bound subtracting all ordered adjacent pairs inside `G.neighborFinset v`. -/
theorem card_distTwoSphere_add_sum_inter_le (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (distTwoSphere G v).card +
      ∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card ≤
      ∑ w ∈ G.neighborFinset v, G.degree w := by
  have h := card_distTwoSphere_add_savings G v; omega

/-- General punctured distance-2 sphere bound: at most `∑ u ∈ G.neighborFinset v, G.degree u`. -/
theorem card_distTwoSphere_le_sum_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (distTwoSphere G v).card ≤ ∑ u ∈ G.neighborFinset v, G.degree u := by
  have h := card_distTwoSphere_add_savings G v; omega

/-- General blocked-color upper bound at `v`: at most `∑ u ∈ G.neighborFinset v, G.degree u`. -/
theorem card_blocked_general [DecidableEq α] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → α) (v : V) :
    (blockedColors G c v).card ≤ ∑ u ∈ G.neighborFinset v, G.degree u :=
  (card_blockedColors_le_distTwoSphere G c v).trans (card_distTwoSphere_le_sum_degree G v)

/-- Maximum-degree sphere bound: `(distTwoSphere G v).card ≤ G.degree v * Δ` when
`G.maxDegree ≤ Δ`. -/
theorem card_distTwoSphere_le_degree_mul {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : G.maxDegree ≤ Δ) (v : V) :
    (distTwoSphere G v).card ≤ G.degree v * Δ := by
  refine (card_distTwoSphere_le_sum_degree G v).trans ?_
  simpa [G.card_neighborFinset_eq_degree] using
    Finset.sum_le_sum fun u (_ : u ∈ G.neighborFinset v) ↦ (G.degree_le_maxDegree u).trans hΔ

/-- Maximum-degree blocked-color bound: `(blockedColors G c v).card ≤ G.degree v * Δ` when
`G.maxDegree ≤ Δ`. -/
theorem card_blocked_le_degree_mul [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) (c : V → α) (v : V) :
    (blockedColors G c v).card ≤ G.degree v * Δ :=
  (card_blockedColors_le_distTwoSphere G c v).trans (card_distTwoSphere_le_degree_mul hΔ v)

/-- Triangle saving for `distTwoSphere`: an edge `v₁v₂` inside `N(v)` saves at least `2`. -/
theorem card_distTwoSphere_with_adj_pair {G : SimpleGraph V} [DecidableRel G.Adj]
    {v v₁ v₂ : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (h12 : G.Adj v₁ v₂) :
    (distTwoSphere G v).card ≤ (∑ u ∈ G.neighborFinset v, G.degree u) - 2 := by
  have hm₁ : v₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₁).mpr hv₁
  have hm₂ : v₂ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₂).mpr hv₂
  have hc₁ : 1 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨v₂, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ v₂).mpr h12, hm₂⟩⟩
  have hc₂ : 1 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨v₁, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v₂ v₁).mpr h12.symm, hm₁⟩⟩
  have hpair := Finset.sum_le_sum_of_subset (pair_subset hm₁ hm₂)
    (f := fun w ↦ (G.neighborFinset w ∩ G.neighborFinset v).card)
  rw [Finset.sum_pair h12.ne] at hpair
  have h := card_distTwoSphere_add_savings G v; omega

/-- Triangle saving for `blockedColors`: an edge `v₁v₂` between two neighbors of `v` saves at
least `2` colors. -/
theorem card_blocked_with_adj_pair [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → α) {v v₁ v₂ : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (h12 : G.Adj v₁ v₂) :
    (blockedColors G c v).card ≤ (∑ u ∈ G.neighborFinset v, G.degree u) - 2 :=
  (card_blockedColors_le_distTwoSphere G c v).trans (card_distTwoSphere_with_adj_pair hv₁ hv₂ h12)

/-- Two-triangle saving for `distTwoSphere`: two distinct edges `v₁v₂` and `v₁v₃` (`v₂ ≠ v₃`)
inside `N(v)` save at least `4`. -/
theorem card_distTwoSphere_with_two_adj_pairs {G : SimpleGraph V} [DecidableRel G.Adj]
    {v v₁ v₂ v₃ : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (hv₃ : G.Adj v v₃)
    (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃) (h23 : v₂ ≠ v₃) :
    (distTwoSphere G v).card ≤ (∑ u ∈ G.neighborFinset v, G.degree u) - 4 := by
  have hm₁ : v₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₁).mpr hv₁
  have hm₂ : v₂ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₂).mpr hv₂
  have hm₃ : v₃ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₃).mpr hv₃
  have hv₁_notMem : v₁ ∉ ({v₂, v₃} : Finset V) := by simp [h12.ne, h13.ne]
  have hsub : insert v₁ ({v₂, v₃} : Finset V) ⊆ G.neighborFinset v :=
    Finset.insert_subset_iff.mpr ⟨hm₁, pair_subset hm₂ hm₃⟩
  have hc₁ : 2 ≤ (G.neighborFinset v₁ ∩ G.neighborFinset v).card := by
    have hsub₁ := pair_subset
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ v₂).mpr h12, hm₂⟩)
      (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v₁ v₃).mpr h13, hm₃⟩)
    simpa [Finset.card_pair h23] using Finset.card_le_card hsub₁
  have hc₂ : 1 ≤ (G.neighborFinset v₂ ∩ G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨v₁, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v₂ v₁).mpr h12.symm, hm₁⟩⟩
  have hc₃ : 1 ≤ (G.neighborFinset v₃ ∩ G.neighborFinset v).card :=
    Finset.card_pos.mpr ⟨v₁, Finset.mem_inter.mpr
      ⟨(G.mem_neighborFinset v₃ v₁).mpr h13.symm, hm₁⟩⟩
  have hsum := Finset.sum_le_sum_of_subset hsub
    (f := fun w ↦ (G.neighborFinset w ∩ G.neighborFinset v).card)
  rw [Finset.sum_insert hv₁_notMem, Finset.sum_pair h23] at hsum
  have h := card_distTwoSphere_add_savings G v; omega

/-- Two-triangle saving for `blockedColors`: two triangles `{v, v₁, v₂}` and `{v, v₁, v₃}` with
`v₂ ≠ v₃` save at least `4` colors. -/
theorem card_blocked_with_two_adj_pairs [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → α) {v v₁ v₂ v₃ : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (hv₃ : G.Adj v v₃)
    (h12 : G.Adj v₁ v₂) (h13 : G.Adj v₁ v₃) (h23 : v₂ ≠ v₃) :
    (blockedColors G c v).card ≤ (∑ u ∈ G.neighborFinset v, G.degree u) - 4 :=
  (card_blockedColors_le_distTwoSphere G c v).trans
    (card_distTwoSphere_with_two_adj_pairs hv₁ hv₂ hv₃ h12 h13 h23)

private theorem one_le_outMultiplicity_of_shared {G : SimpleGraph V} [DecidableRel G.Adj]
    {v v₁ v₂ u : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (h12 : v₁ ≠ v₂)
    (hu₁ : G.Adj v₁ u) (hu₂ : G.Adj v₂ u) (huv : u ≠ v) (hun : ¬ G.Adj v u) :
    u ∈ (G.neighborFinset v).biUnion (distTwoOutNeighbors G v) ∧
      1 ≤ ((G.neighborFinset v).filter fun w ↦ u ∈ distTwoOutNeighbors G v w).card - 1 := by
  have hm₁ : v₁ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₁).mpr hv₁
  have hm₂ : v₂ ∈ G.neighborFinset v := (G.mem_neighborFinset v v₂).mpr hv₂
  have ho₁ : u ∈ distTwoOutNeighbors G v v₁ := (mem_distTwoOutNeighbors G).mpr ⟨hu₁, huv, hun⟩
  have ho₂ : u ∈ distTwoOutNeighbors G v v₂ := (mem_distTwoOutNeighbors G).mpr ⟨hu₂, huv, hun⟩
  have hsub : ({v₁, v₂} : Finset V) ⊆
      (G.neighborFinset v).filter fun w ↦ u ∈ distTwoOutNeighbors G v w :=
    pair_subset (Finset.mem_filter.mpr ⟨hm₁, ho₁⟩) (Finset.mem_filter.mpr ⟨hm₂, ho₂⟩)
  have hcard : 2 ≤ ((G.neighborFinset v).filter fun w ↦ u ∈ distTwoOutNeighbors G v w).card := by
    simpa [Finset.card_pair h12] using Finset.card_le_card hsub
  exact ⟨Finset.mem_biUnion.mpr ⟨v₁, hm₁, ho₁⟩, by omega⟩

/-- Combined triangle + shared-out-neighbor bound: any `u ≠ v` outside `N(v)` shared by two
distinct neighbors of `v` adds `1` to the internal-triangle saving. -/
theorem card_distTwoSphere_add_sum_inter_with_shared {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a b u : V} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hua : G.Adj a u) (hub : G.Adj b u) (huv : u ≠ v) (hun : ¬ G.Adj v u) :
    (distTwoSphere G v).card +
      (∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card) + 1 ≤
      ∑ w ∈ G.neighborFinset v, G.degree w := by
  obtain ⟨hu_mem, hu_mult⟩ := one_le_outMultiplicity_of_shared ha hb hab hua hub huv hun
  have hle := Finset.single_le_sum (f := fun z ↦
    (((G.neighborFinset v).filter fun w ↦ z ∈ distTwoOutNeighbors G v w).card - 1))
    (fun _ _ ↦ Nat.zero_le _) hu_mem
  have h := card_distTwoSphere_add_savings G v; omega

/-- 4-cycle / shared-neighbor saving for `distTwoSphere`: if distinct neighbors `v₁, v₂` of `v`
share a common neighbor `u ≠ v`, at least `1` vertex is saved. -/
theorem card_distTwoSphere_with_four_cycle {G : SimpleGraph V} [DecidableRel G.Adj]
    {v v₁ v₂ u : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (h12 : v₁ ≠ v₂)
    (hu₁ : G.Adj v₁ u) (hu₂ : G.Adj v₂ u) (huv : u ≠ v) :
    (distTwoSphere G v).card ≤ (∑ x ∈ G.neighborFinset v, G.degree x) - 1 := by
  by_cases hun : G.Adj v u
  · have h := card_distTwoSphere_with_adj_pair hv₁ hun hu₁; omega
  · have h := card_distTwoSphere_add_sum_inter_with_shared hv₁ hv₂ h12 hu₁ hu₂ huv hun; omega

/-- 4-cycle / shared-neighbor saving for `blockedColors`: if distinct neighbors `v₁, v₂` of `v`
share a common neighbor `u ≠ v`, at least `1` color is saved. -/
theorem card_blocked_with_four_cycle [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → α) {v v₁ v₂ u : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (h12 : v₁ ≠ v₂)
    (hu₁ : G.Adj v₁ u) (hu₂ : G.Adj v₂ u) (huv : u ≠ v) :
    (blockedColors G c v).card ≤ (∑ x ∈ G.neighborFinset v, G.degree x) - 1 :=
  (card_blockedColors_le_distTwoSphere G c v).trans
    (card_distTwoSphere_with_four_cycle hv₁ hv₂ h12 hu₁ hu₂ huv)

/-- Combined triangle + two-shared-out-neighbors bound: two distinct vertices `u ≠ w` outside
`insert v N(v)` each shared by a pair of distinct neighbors of `v` add `2` to the
internal-triangle saving. -/
theorem card_distTwoSphere_add_sum_inter_with_two_shared {G : SimpleGraph V} [DecidableRel G.Adj]
    {v a₁ b₁ a₂ b₂ u w : V}
    (ha₁ : G.Adj v a₁) (hb₁ : G.Adj v b₁) (hab₁ : a₁ ≠ b₁)
    (ha₂ : G.Adj v a₂) (hb₂ : G.Adj v b₂) (hab₂ : a₂ ≠ b₂)
    (hu₁ : G.Adj a₁ u) (hu₂ : G.Adj b₁ u) (huv : u ≠ v) (hun : ¬ G.Adj v u)
    (hw₁ : G.Adj a₂ w) (hw₂ : G.Adj b₂ w) (hwv : w ≠ v) (hwn : ¬ G.Adj v w)
    (huw : u ≠ w) :
    (distTwoSphere G v).card +
      (∑ x ∈ G.neighborFinset v, (G.neighborFinset x ∩ G.neighborFinset v).card) + 2 ≤
      ∑ x ∈ G.neighborFinset v, G.degree x := by
  obtain ⟨hu_mem, hu_mult⟩ := one_le_outMultiplicity_of_shared ha₁ hb₁ hab₁ hu₁ hu₂ huv hun
  obtain ⟨hw_mem, hw_mult⟩ := one_le_outMultiplicity_of_shared ha₂ hb₂ hab₂ hw₁ hw₂ hwv hwn
  have hsum := Finset.sum_le_sum_of_subset (pair_subset hu_mem hw_mem) (f := fun z ↦
    (((G.neighborFinset v).filter fun x ↦ z ∈ distTwoOutNeighbors G v x).card - 1))
  rw [Finset.sum_pair huw] at hsum
  have h := card_distTwoSphere_add_savings G v; omega

/-- Two-4-cycle saving for `distTwoSphere`: if `v₁, v₂, v₃ ∈ N(v)` (`v₁ ≠ v₂`, `v₂ ≠ v₃`) have
`v₁, v₂` sharing `u ≠ v` and `v₂, v₃` sharing `w ≠ v` with `u ≠ w`, at least `2` vertices are
saved. -/
theorem card_distTwoSphere_with_two_four_cycles {G : SimpleGraph V} [DecidableRel G.Adj]
    {v v₁ v₂ v₃ u w : V} (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (hv₃ : G.Adj v v₃)
    (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃)
    (hu₁ : G.Adj v₁ u) (hu₂ : G.Adj v₂ u) (huv : u ≠ v)
    (hw₂ : G.Adj v₂ w) (hw₃ : G.Adj v₃ w) (hwv : w ≠ v) (huw : u ≠ w) :
    (distTwoSphere G v).card ≤ (∑ x ∈ G.neighborFinset v, G.degree x) - 2 := by
  by_cases hun : G.Adj v u
  · exact card_distTwoSphere_with_adj_pair hv₁ hun hu₁
  · by_cases hwn : G.Adj v w
    · exact card_distTwoSphere_with_adj_pair hv₂ hwn hw₂
    · have h := card_distTwoSphere_add_sum_inter_with_two_shared
        hv₁ hv₂ h12 hv₂ hv₃ h23 hu₁ hu₂ huv hun hw₂ hw₃ hwv hwn huw
      omega

/-- Two-4-cycle saving for `blockedColors`: saves at least `2` colors. -/
theorem card_blocked_with_two_four_cycles [DecidableEq α] {G : SimpleGraph V} [DecidableRel G.Adj]
    (c : V → α) {v v₁ v₂ v₃ u w : V}
    (hv₁ : G.Adj v v₁) (hv₂ : G.Adj v v₂) (hv₃ : G.Adj v v₃)
    (h12 : v₁ ≠ v₂) (h23 : v₂ ≠ v₃)
    (hu₁ : G.Adj v₁ u) (hu₂ : G.Adj v₂ u) (huv : u ≠ v)
    (hw₂ : G.Adj v₂ w) (hw₃ : G.Adj v₃ w) (hwv : w ≠ v) (huw : u ≠ w) :
    (blockedColors G c v).card ≤ (∑ x ∈ G.neighborFinset v, G.degree x) - 2 :=
  (card_blockedColors_le_distTwoSphere G c v).trans
    (card_distTwoSphere_with_two_four_cycles hv₁ hv₂ hv₃ h12 h23 hu₁ hu₂ huv hw₂ hw₃ hwv huw)

end BlockedColorBounds

/-! ### 4. Two-Vertex Greedy Recoloring after Deleting an Edge -/

section DeleteEdgeRecolor

variable {V : Type*}

/-- Deleting a single edge `s(v₁, v₂)` preserves `distLeTwo` between all pairs of vertices in
`V \ {v₁, v₂}`. -/
theorem distLeTwo_deleteEdges_pair_of_ne {G : SimpleGraph V} {v₁ v₂ x y : V}
    (hx₁ : x ≠ v₁) (hx₂ : x ≠ v₂) (hy₁ : y ≠ v₁) (hy₂ : y ≠ v₂)
    (hd : distLeTwo G x y) :
    distLeTwo (G.deleteEdges ({s(v₁, v₂)} : Set (Sym2 V))) x y := by
  rw [distLeTwo_def] at hd ⊢
  rcases hd with rfl | hadj | ⟨w, hxw, hwy⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, by simp [hx₁, hx₂]⟩))
  · exact Or.inr (Or.inr ⟨w, SimpleGraph.deleteEdges_adj.mpr ⟨hxw, by simp [hx₁, hx₂]⟩,
      SimpleGraph.deleteEdges_adj.mpr ⟨hwy, by simp [hy₁, hy₂]⟩⟩)

/-- Sequential two-vertex greedy recoloring after deleting `s(v₁, v₂)`: given a proper distance-2
`k`-coloring `c` of `G.deleteEdges {s(v₁, v₂)}`, if fewer than `k` colors are blocked at `v₁`
among `V \ {v₁, v₂}` and for every color `α` unblocked at `v₁` fewer than `k` colors are blocked
at `v₂` under `Function.update c v₁ α`, then `G.graphPower 2` is `k`-colorable. -/
theorem exists_colorable_of_deleteEdge_recolor [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₁ v₂ : V} {k : ℕ} (c : V → Fin k)
    (hc : IsProperDistTwoColoring (G.deleteEdges ({s(v₁, v₂)} : Set (Sym2 V))) k c)
    (hv₁_lt : (((distTwoSphere G v₁).erase v₂).image c).card < k)
    (hv₂_lt : ∀ α : Fin k, α ∉ ((distTwoSphere G v₁).erase v₂).image c →
      (blockedColors G (Function.update c v₁ α) v₂).card < k) :
    (G.graphPower 2).Colorable k := by
  obtain ⟨α, hα⟩ := exists_color_notMem hv₁_lt
  obtain ⟨β, hβ⟩ := exists_color_notMem (hv₂_lt α hα)
  rw [colorable_graphPower_two_iff]
  refine ⟨Function.update (Function.update c v₁ α) v₂ β, fun x y hxy hd ↦ ?_⟩
  by_cases hx₂ : x = v₂
  · subst hx₂; have hy₂ : y ≠ x := hxy.symm
    rw [Function.update_self, Function.update_of_ne hy₂]
    exact fun heq ↦ hβ ((mem_blockedColors G).mpr ⟨y, hy₂, hd, heq.symm⟩)
  · by_cases hy₂ : y = v₂
    · subst hy₂; rw [Function.update_of_ne hx₂, Function.update_self]
      exact fun heq ↦ hβ ((mem_blockedColors G).mpr ⟨x, hx₂, hd.symm, heq⟩)
    · rw [Function.update_of_ne hx₂, Function.update_of_ne hy₂]
      by_cases hx₁ : x = v₁
      · subst hx₁; have hy₁ : y ≠ x := hxy.symm
        rw [Function.update_self, Function.update_of_ne hy₁]
        exact fun heq ↦ hα (Finset.mem_image.mpr
          ⟨y, Finset.mem_erase.mpr ⟨hy₂, (mem_distTwoSphere G).mpr ⟨hy₁, hd⟩⟩, heq.symm⟩)
      · by_cases hy₁ : y = v₁
        · subst hy₁; rw [Function.update_of_ne hx₁, Function.update_self]
          exact fun heq ↦ hα (Finset.mem_image.mpr
            ⟨x, Finset.mem_erase.mpr ⟨hx₂, (mem_distTwoSphere G).mpr ⟨hx₁, hd.symm⟩⟩, heq⟩)
        · rw [Function.update_of_ne hx₁, Function.update_of_ne hy₁]
          exact hc hxy (distLeTwo_deleteEdges_pair_of_ne hx₁ hx₂ hy₁ hy₂ hd)

/-- Sphere-cardinality specialization of `exists_colorable_of_deleteEdge_recolor`: when
`G.Adj v₁ v₂`, `v₂` belongs to `distTwoSphere G v₁`, so `(distTwoSphere G v₁).card - 1 < k` and
`(distTwoSphere G v₂).card < k` suffice to recolor `v₁` and `v₂`. -/
theorem exists_colorable_of_deleteEdge_sphere_lt [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v₁ v₂ : V} {k : ℕ} (h12 : G.Adj v₁ v₂)
    (hcol : ((G.deleteEdges ({s(v₁, v₂)} : Set (Sym2 V))).graphPower 2).Colorable k)
    (hv₁_lt : (distTwoSphere G v₁).card - 1 < k)
    (hv₂_lt : (distTwoSphere G v₂).card < k) :
    (G.graphPower 2).Colorable k := by
  obtain ⟨c, hc⟩ := (colorable_graphPower_two_iff _ k).mp hcol
  have hv₂_mem : v₂ ∈ distTwoSphere G v₁ :=
    (mem_distTwoSphere G).mpr ⟨h12.ne.symm, Or.inr (Or.inl h12)⟩
  refine exists_colorable_of_deleteEdge_recolor c hc ?_ fun _ _ ↦ ?_
  · exact Finset.card_image_le.trans_lt ((Finset.card_erase_of_mem hv₂_mem).trans_lt hv₁_lt)
  · exact (card_blockedColors_le_distTwoSphere G _ v₂).trans_lt hv₂_lt

end DeleteEdgeRecolor

/-! ### 5. Cutvertex Distance-2 Coloring Gluing -/

section CutvertexGluing

private theorem exists_perm_match_and_disjoint {k : ℕ} (a₀ b₀ : Fin k)
    {CA CB : Finset (Fin k)} (ha₀ : a₀ ∉ CA) (hb₀ : b₀ ∉ CB)
    (hcard : CA.card + CB.card + 1 ≤ k) :
    ∃ σ : Equiv.Perm (Fin k), σ b₀ = a₀ ∧ ∀ x ∈ CB, σ x ∉ CA := by
  have hCA_sub : CA ⊆ Finset.univ.erase a₀ :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, ha₀⟩
  have hCB_sub : CB ⊆ Finset.univ.erase b₀ :=
    Finset.subset_erase.mpr ⟨Finset.subset_univ _, hb₀⟩
  let R₁ : Finset (Fin k) := (Finset.univ.erase a₀) \ CA
  have hU₁ : (Finset.univ.erase a₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_fin]
  have hU₂ : (Finset.univ.erase b₀).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_fin]
  have hCB_le : CB.card ≤ R₁.card := by rw [Finset.card_sdiff_of_subset hCA_sub, hU₁]; omega
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hCB_le
  have hT_U₁ : T ⊆ Finset.univ.erase a₀ := hT_sub.trans Finset.sdiff_subset
  let D_rest : Finset (Fin k) := (Finset.univ.erase b₀) \ CB
  let C_rest : Finset (Fin k) := (Finset.univ.erase a₀) \ T
  have hrest : D_rest.card = C_rest.card := by
    rw [Finset.card_sdiff_of_subset hCB_sub, Finset.card_sdiff_of_subset hT_U₁, hU₁, hU₂, hT_card]
  let e₁ : CB ≃ T := Fintype.equivOfCardEq (by simp [hT_card])
  let e₂ : D_rest ≃ C_rest := Fintype.equivOfCardEq (by simp [hrest])
  have hmem_D : ∀ x : Fin k, x ≠ b₀ → x ∉ CB → x ∈ D_rest := fun x hxb hxCB ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxb, Finset.mem_univ x⟩, hxCB⟩
  let f : Fin k → Fin k := fun x ↦
    if hxb : x = b₀ then a₀ else if hxCB : x ∈ CB then (e₁ ⟨x, hxCB⟩).1
    else (e₂ ⟨x, hmem_D x hxb hxCB⟩).1
  have ha₀_T : a₀ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT_U₁ h)).1 rfl
  have ha₀_C : a₀ ∉ C_rest := fun h ↦ (Finset.mem_erase.mp (Finset.sdiff_subset h)).1 rfl
  have hf_inj : Function.Injective f := fun x y hxy ↦ by
    by_cases hxb : x = b₀ <;> by_cases hyb : y = b₀
    · rw [hxb, hyb]
    · by_cases hyCB : y ∈ CB <;> simp only [f, hxb, hyb, hyCB, ↓reduceDIte] at hxy
      · exact (ha₀_T (hxy ▸ (e₁ ⟨y, hyCB⟩).2)).elim
      · exact (ha₀_C (hxy ▸ (e₂ ⟨y, hmem_D y hyb hyCB⟩).2)).elim
    · by_cases hxCB : x ∈ CB <;> simp only [f, hxb, hyb, hxCB, ↓reduceDIte] at hxy
      · exact (ha₀_T (hxy.symm ▸ (e₁ ⟨x, hxCB⟩).2)).elim
      · exact (ha₀_C (hxy.symm ▸ (e₂ ⟨x, hmem_D x hxb hxCB⟩).2)).elim
    · by_cases hxCB : x ∈ CB <;> by_cases hyCB : y ∈ CB <;>
        simp only [f, hxb, hyb, hxCB, hyCB, ↓reduceDIte] at hxy
      · exact congrArg Subtype.val (e₁.injective (Subtype.ext hxy))
      · exact ((Finset.mem_sdiff.mp (hxy ▸ (e₂ ⟨y, hmem_D y hyb hyCB⟩).2)).2
          (e₁ ⟨x, hxCB⟩).2).elim
      · exact ((Finset.mem_sdiff.mp (hxy.symm ▸ (e₂ ⟨x, hmem_D x hxb hxCB⟩).2)).2
          (e₁ ⟨y, hyCB⟩).2).elim
      · exact congrArg Subtype.val (e₂.injective (Subtype.ext hxy))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), by simp [f],
    fun x hxCB ↦ ?_⟩
  have hxb : x ≠ b₀ := fun h ↦ by subst h; exact hb₀ hxCB
  change f x ∉ CA
  have hfx : f x = (e₁ ⟨x, hxCB⟩).1 := by simp [f, hxb, hxCB]
  rw [hfx]
  exact (Finset.mem_sdiff.mp (hT_sub (e₁ ⟨x, hxCB⟩).2)).2

private theorem distLeTwo_induce_of_cutvertex {V : Type*} {G : SimpleGraph V} {A B : Set V}
    {v : V} (hAB_union : A ∪ B = Set.univ) (hAB_inter : A ∩ B = {v})
    (hno_cross : ∀ ⦃a b : V⦄, a ∈ A \ {v} → b ∈ B \ {v} → ¬ G.Adj a b)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) (hd : distLeTwo G x y) :
    distLeTwo (G.induce A) ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hvA : v ∈ A := ((Set.ext_iff.mp hAB_inter v).mpr rfl).1
  rw [distLeTwo_def] at hd ⊢
  rcases hd with rfl | hadj | ⟨w, hxw, hwy⟩
  · exact (hxy rfl).elim
  · exact Or.inr (Or.inl hadj)
  · by_cases hwA : w ∈ A
    · exact Or.inr (Or.inr ⟨⟨w, hwA⟩, hxw, hwy⟩)
    · have hwB : w ∈ B := ((Set.mem_union w A B).mp (hAB_union.symm ▸ Set.mem_univ w)).resolve_left
        hwA
      have hwv : w ≠ v := fun h ↦ by subst h; exact hwA hvA
      have hxv : x = v := by by_contra hxv; exact hno_cross ⟨hx, hxv⟩ ⟨hwB, hwv⟩ hxw
      have hyv : y = v := by by_contra hyv; exact hno_cross ⟨hy, hyv⟩ ⟨hwB, hwv⟩ hwy.symm
      exact (hxy (hxv.trans hyv.symm)).elim

/-- Cutvertex distance-2 coloring gluing: if `V = A ∪ B` and `A ∩ B = {v}` with no edges of `G`
connecting `A \ {v}` to `B \ {v}`, `G.degree v + 1 ≤ k`, and both `(G.induce A).graphPower 2` and
`(G.induce B).graphPower 2` are `k`-colorable, then `(G.graphPower 2).Colorable k`. -/
theorem colorable_graphPower_two_of_cutvertex {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} {v : V} {k : ℕ}
    (hAB_union : A ∪ B = Set.univ) (hAB_inter : A ∩ B = {v})
    (hno_cross : ∀ ⦃a b : V⦄, a ∈ A \ {v} → b ∈ B \ {v} → ¬ G.Adj a b)
    (hdeg : G.degree v + 1 ≤ k)
    (hA : ((G.induce A).graphPower 2).Colorable k)
    (hB : ((G.induce B).graphPower 2).Colorable k) :
    (G.graphPower 2).Colorable k := by
  classical
  have hv_inter : v ∈ A ∩ B := hAB_inter ▸ Set.mem_singleton v
  have hvA : v ∈ A := hv_inter.1
  have hvB : v ∈ B := hv_inter.2
  have eq_v : ∀ {u : V}, u ∈ A → u ∈ B → u = v := fun huA huB ↦
    Set.mem_singleton_iff.mp (hAB_inter ▸ ⟨huA, huB⟩)
  have mem_B : ∀ {u : V}, u ∉ A → u ∈ B := fun {u} huA ↦
    ((Set.mem_union u A B).mp (hAB_union.symm ▸ Set.mem_univ u)).resolve_left huA
  obtain ⟨c₁, hc₁⟩ := (colorable_graphPower_two_iff (G.induce A) k).mp hA
  obtain ⟨c₂, hc₂⟩ := (colorable_graphPower_two_iff (G.induce B) k).mp hB
  let NA : Finset V := (G.neighborFinset v).filter (· ∈ A)
  let NB : Finset V := (G.neighborFinset v).filter (· ∈ B)
  have hdisj : Disjoint NA NB := Finset.disjoint_left.mpr fun u huA huB ↦
    ((G.mem_neighborFinset v u).mp (Finset.mem_filter.mp huA).1).ne
      (eq_v (Finset.mem_filter.mp huA).2 (Finset.mem_filter.mp huB).2).symm
  have hunion : NA ∪ NB = G.neighborFinset v := by
    ext u; simp only [NA, NB, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun huv ↦
      ((Set.mem_union u A B).mp (hAB_union.symm ▸ Set.mem_univ u)).imp
        (fun huA ↦ ⟨huv, huA⟩) (fun huB ↦ ⟨huv, huB⟩)⟩
  have hcard_NANB : NA.card + NB.card = G.degree v := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, G.card_neighborFinset_eq_degree]
  let CA : Finset (Fin k) := NA.attach.image fun u ↦ c₁ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
  let CB : Finset (Fin k) := NB.attach.image fun u ↦ c₂ ⟨u.1, (Finset.mem_filter.mp u.2).2⟩
  have hc₁v : c₁ ⟨v, hvA⟩ ∉ CA := by
    simp only [CA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    rintro ⟨u, huNA, heq⟩
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp huNA).1
    exact hc₁ (fun h ↦ hadj.ne.symm (congrArg Subtype.val h))
      (Or.inr (Or.inl (SimpleGraph.induce_adj.mpr hadj.symm))) heq
  have hc₂v : c₂ ⟨v, hvB⟩ ∉ CB := by
    simp only [CB, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    rintro ⟨u, huNB, heq⟩
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp (Finset.mem_filter.mp huNB).1
    exact hc₂ (fun h ↦ hadj.ne.symm (congrArg Subtype.val h))
      (Or.inr (Or.inl (SimpleGraph.induce_adj.mpr hadj.symm))) heq
  have hCA_le : CA.card ≤ NA.card := Finset.card_image_le.trans (by simp)
  have hCB_le : CB.card ≤ NB.card := Finset.card_image_le.trans (by simp)
  obtain ⟨σ, hσ_v, hσ_disj⟩ := exists_perm_match_and_disjoint (c₁ ⟨v, hvA⟩) (c₂ ⟨v, hvB⟩)
    hc₁v hc₂v (by omega)
  let c : V → Fin k := fun x ↦ if hx : x ∈ A then c₁ ⟨x, hx⟩ else σ (c₂ ⟨x, mem_B hx⟩)
  have hc_A : ∀ {x : V} (hx : x ∈ A), c x = c₁ ⟨x, hx⟩ := fun hx ↦ by simp [c, hx]
  have hc_B : ∀ {y : V} (hy : y ∈ B), c y = σ (c₂ ⟨y, hy⟩) := fun {y} hy ↦ by
    by_cases hyA : y ∈ A
    · obtain rfl := eq_v hyA hy; simp [c, hvA, hσ_v]
    · simp [c, hyA]
  have hc_BB : ∀ {x y : V}, x ∈ B → y ∈ B → x ≠ y → distLeTwo G x y → c x ≠ c y :=
    fun hxB hyB hxy hd ↦ by
      rw [hc_B hxB, hc_B hyB]
      exact σ.injective.ne (hc₂ (fun h ↦ hxy (congrArg Subtype.val h))
        (distLeTwo_induce_of_cutvertex (Set.union_comm A B ▸ hAB_union)
          (Set.inter_comm A B ▸ hAB_inter) (fun _ _ hb ha hadj ↦ hno_cross ha hb hadj.symm)
          hxB hyB hxy hd))
  have hc_sep : ∀ {a b : V}, a ∈ A \ {v} → b ∈ B \ {v} → distLeTwo G a b → c a ≠ c b := by
    intro a b ha hb hd
    rw [distLeTwo_def] at hd
    rcases hd with rfl | hadj | ⟨w, haw, hwb⟩
    · exact (ha.2 (eq_v ha.1 hb.1)).elim
    · exact (hno_cross ha hb hadj).elim
    · have hwv : w = v := by
        rcases (Set.mem_union w A B).mp (hAB_union.symm ▸ Set.mem_univ w) with hwA | hwB
        · by_contra hne; exact hno_cross ⟨hwA, hne⟩ hb hwb
        · by_contra hne; exact hno_cross ha ⟨hwB, hne⟩ haw
      subst hwv
      have ha_NA : a ∈ NA := Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset w a).mpr haw.symm, ha.1⟩
      have hb_NB : b ∈ NB := Finset.mem_filter.mpr
        ⟨(G.mem_neighborFinset w b).mpr hwb, hb.1⟩
      rw [hc_A ha.1, hc_B hb.1]
      intro heq
      refine hσ_disj (c₂ ⟨b, hb.1⟩)
        (Finset.mem_image.mpr ⟨⟨b, hb_NB⟩, Finset.mem_attach _ _, rfl⟩) ?_
      rw [← heq]
      exact Finset.mem_image.mpr ⟨⟨a, ha_NA⟩, Finset.mem_attach _ _, rfl⟩
  rw [colorable_graphPower_two_iff]
  refine ⟨c, fun x y hxy hd ↦ ?_⟩
  by_cases hxA : x ∈ A
  · by_cases hyA : y ∈ A
    · rw [hc_A hxA, hc_A hyA]
      exact hc₁ (fun h ↦ hxy (congrArg Subtype.val h))
        (distLeTwo_induce_of_cutvertex hAB_union hAB_inter hno_cross hxA hyA hxy hd)
    · by_cases hxv : x = v
      · subst hxv; exact hc_BB hvB (mem_B hyA) hxy hd
      · exact hc_sep ⟨hxA, hxv⟩ ⟨mem_B hyA, fun h ↦ hyA (h ▸ hvA)⟩ hd
  · by_cases hyB : y ∈ B
    · exact hc_BB (mem_B hxA) hyB hxy hd
    · have hyA : y ∈ A :=
        ((Set.mem_union y A B).mp (hAB_union.symm ▸ Set.mem_univ y)).resolve_right hyB
      exact (hc_sep ⟨hyA, fun h ↦ hyB (h ▸ hvB)⟩ ⟨mem_B hxA, fun h ↦ hxA (h ▸ hvA)⟩ hd.symm).symm

/-- `(3 * Δ + 4)`-coloring specialization of `colorable_graphPower_two_of_cutvertex` when
`G.maxDegree ≤ Δ`. -/
theorem colorable_graphPower_two_of_cutvertex_maxDegree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {A B : Set V} {v : V} {Δ : ℕ}
    (hΔ : G.maxDegree ≤ Δ)
    (hAB_union : A ∪ B = Set.univ) (hAB_inter : A ∩ B = {v})
    (hno_cross : ∀ ⦃a b : V⦄, a ∈ A \ {v} → b ∈ B \ {v} → ¬ G.Adj a b)
    (hA : ((G.induce A).graphPower 2).Colorable (3 * Δ + 4))
    (hB : ((G.induce B).graphPower 2).Colorable (3 * Δ + 4)) :
    (G.graphPower 2).Colorable (3 * Δ + 4) := by
  have hv := (G.degree_le_maxDegree v).trans hΔ
  exact colorable_graphPower_two_of_cutvertex hAB_union hAB_inter hno_cross (by omega) hA hB

end CutvertexGluing

end Papers.arxiv_2105_11235
