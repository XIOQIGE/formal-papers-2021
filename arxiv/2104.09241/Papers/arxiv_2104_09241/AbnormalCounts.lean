module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Mattiolo, Giuseppe Mazzuoccolo,
   Vahan Mkrtchyan, "On sublinear approximations for the Petersen coloring conjecture",
   arXiv:2104.09241 (v1), https://arxiv.org/abs/2104.09241. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09241.Basic

/-!
# Possible Numbers of Abnormal Edges in $5$-Edge-Colorings of Cubic Graphs

This module formalizes Section 3 (*Related problems*) of Mattiolo, Mazzuoccolo, and Mkrtchyan,
*On sublinear approximations for the Petersen coloring conjecture* (`arXiv:2104.09241v1`), under
standard Lean axioms on the canonical multigraph carrier `Graph α β`:

1. **Question on normal $5$-edge-colorability from at most two abnormal edges**:
   `TwoAbnormalEdgesImpliesNormalQuestion`, asking whether every finite loopless bridgeless cubic
   multigraph admitting a proper $5$-edge-coloring with at most $2$ abnormal edges admits a normal
   $5$-edge-coloring.
2. **Impossibility of a proper $5$-edge-coloring with exactly one abnormal edge**:
   the color-normalization permutation lemma for abnormal edges in cubic multigraphs, the bold
   $5$-cycle $C \subset P$ of the Petersen multigraph, the double-counting incidence parity identity
   for finite loopless multigraphs, and the theorem that no finite loopless cubic multigraph admits
   a proper $5$-edge-coloring with $|N_G(c)| = 1$ (`ncard_abnormalEdgeSet_ne_one`,
   `not_exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq_one`).
3. **The $2$-cut connection of two cubic multigraphs**:
   `twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂`, obtained from $G_1$ and $G_2$ by deleting prescribed
   edges $e_1 = x_1 y_1 \in E(G_1)$ and $e_2 = x_2 y_2 \in E(G_2)$ and adding two connecting edges
   joining $x_1$ to $x_2$ and $y_1$ to $y_2$, together with preservation of looplessness,
   finiteness, $k$-regularity, and compatible edge-colorings (`twoCutEdgeColoring`).
4. **The $3$-cube with two abnormal edges and existence of cubic graphs with $k \ge 2$ abnormal
   edges**:
   the $3$-cube multigraph `cubeMultigraph` and its explicit proper $5$-edge-coloring
   `cubeFiveColoring` having exactly $2$ abnormal edges (`ncard_abnormalEdgeSet_cubeFiveColoring`),
   the $K_4$ diamond $2$-cut extension increasing the number of abnormal edges by $1$, and the
   existence of a finite loopless cubic graph with a proper $5$-edge-coloring having exactly $k$
   abnormal edges for every $k \ge 2$ (`exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq`,
   `exists_nat_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq`).

## Main declarations

* `Papers.arxiv_2104_09241.TwoAbnormalEdgesImpliesNormalQuestion`,
  `Papers.arxiv_2104_09241.twoAbnormalEdgesImpliesNormalQuestion_def`: the open question on
  whether $|N_G(c)| \le 2$ implies normal $5$-edge-colorability for bridgeless cubic graphs.
* `Papers.arxiv_2104_09241.petersenBoldCycleSym2`,
  `Papers.arxiv_2104_09241.petersenBoldCycleEdges`: the bold $5$-cycle $C \subset P$ used in the
  parity obstruction for $|N_G(c)| = 1$.
* `Papers.arxiv_2104_09241.ncard_abnormalEdgeSet_ne_one`,
  `Papers.arxiv_2104_09241.not_exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq_one`:
  no finite loopless cubic multigraph has a proper $5$-edge-coloring with $|N_G(c)| = 1$.
* `Papers.arxiv_2104_09241.twoCutConnection`,
  `Papers.arxiv_2104_09241.isRegularOfDegree_twoCutConnection`,
  `Papers.arxiv_2104_09241.twoCutEdgeColoring`: the $2$-cut connection of two multigraphs and its
  regularity and edge-coloring extension properties.
* `Papers.arxiv_2104_09241.cubeSimpleGraph`, `Papers.arxiv_2104_09241.cubeMultigraph`,
  `Papers.arxiv_2104_09241.cubeFiveColoring`,
  `Papers.arxiv_2104_09241.ncard_abnormalEdgeSet_cubeFiveColoring`: the $3$-cube and its proper
  $5$-edge-coloring with exactly $2$ abnormal edges.
* `Papers.arxiv_2104_09241.exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq`,
  `Papers.arxiv_2104_09241.exists_nat_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq`:
  for every $k \ge 2$, there exists a finite loopless cubic graph with a proper $5$-edge-coloring
  having exactly $k$ abnormal edges.

## Source correspondence

Corresponds to Section 3 (``) of
`arXivversion.tex`:

* Question 1 (``, lines 502--504) — `TwoAbnormalEdgesImpliesNormalQuestion`,
  `twoAbnormalEdgesImpliesNormalQuestion_def`.
* Figure 2 (``, lines 510--514) and Proposition 3
  (lines 516--528) — `petersenBoldCycleSym2`, `petersenBoldCycleEdges`,
  `ncard_abnormalEdgeSet_ne_one`,
  `not_exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq_one`.
* Section 3, line 531 ($2$-cut connection of two cubic graphs) — `twoCutConnection`,
  `instLooplessTwoCutConnection`, `instFiniteVertexSetTwoCutConnection`,
  `isRegularOfDegree_twoCutConnection`, `twoCutEdgeColoring`.
* Figure 3 (``, lines 533--537) — `cubeSimpleGraph`, `cubeMultigraph`,
  `isRegularOfDegree_cubeMultigraph`, `cubeFiveColoring`,
  `ncard_abnormalEdgeSet_cubeFiveColoring`.
* Proposition 4 (lines 539--546) and Figure 4 (``, lines 548--552) —
  `diamondK4`, `diamondK4Coloring`, `exists_diamond_twoCut_abnormalEdgeSet_ncard_succ`,
  `exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq`,
  `exists_nat_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq`.

## Formalization Notes

None.
-/

public section

open scoped Graph

namespace Papers.arxiv_2104_09241

universe u v u₁ v₁ u₂ v₂ w

variable {α : Type u} {β : Type v} {α₁ : Type u₁} {β₁ : Type v₁} {α₂ : Type u₂} {β₂ : Type v₂}
variable {C : Type w}

/-! ### Part 1: Question on at most two abnormal edges -/

/-- Open question asking whether every finite loopless bridgeless cubic multigraph `G` admitting a
proper $5$-edge-coloring `c` with $|N_G(c)| \le 2$ admits a normal $5$-edge-coloring. -/
def TwoAbnormalEdgesImpliesNormalQuestion : Prop :=
  ∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
    G.IsRegularOfDegree 3 → IsBridgeless G →
    (∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ 2) →
    AdmitsNormalEdgeColoring G 5

/-- Definitional expansion of `TwoAbnormalEdgesImpliesNormalQuestion`. -/
theorem twoAbnormalEdgesImpliesNormalQuestion_def :
    TwoAbnormalEdgesImpliesNormalQuestion =
      (∀ ⦃α : Type⦄ ⦃β : Type⦄ (G : Graph α β) [G.Loopless] [Finite V(G)],
        G.IsRegularOfDegree 3 → IsBridgeless G →
        (∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard ≤ 2) →
        AdmitsNormalEdgeColoring G 5) := by rfl

/-! ### Part 2: Color normalization for an abnormal edge and impossibility of $|N_G(c)| = 1$ -/

/-- Finite kernel lemma: for any two $3$-element subsets `Su Sv : Finset (Fin 5)` with
`(Su ∪ Sv).card = 4` and any shared element `a₀ ∈ Su ∩ Sv`, there exist elements
`a₁ ∈ Su`, `a₂ ∈ Su`, `a₃ ∈ Sv`, and `a₄ : Fin 5` such that `Su = {a₀, a₁, a₂}`,
`Sv = {a₀, a₁, a₃}`, and `{a₀, a₁, a₂, a₃, a₄}` has cardinality $5$. -/
private theorem exists_five_colors_of_abnormal_finsets :
    ∀ (Su Sv : Finset (Fin 5)) (a₀ : Fin 5),
      Su.card = 3 → Sv.card = 3 → (Su ∪ Sv).card = 4 → a₀ ∈ Su → a₀ ∈ Sv →
      ∃ a₁ ∈ Su, ∃ a₂ ∈ Su, ∃ a₃ ∈ Sv, ∃ a₄ : Fin 5,
        Su = {a₀, a₁, a₂} ∧ Sv = {a₀, a₁, a₃} ∧
          ({a₀, a₁, a₂, a₃, a₄} : Finset (Fin 5)).card = 5 := by decide

/-- If `{a₀, a₁, a₂, a₃, a₄} : Finset (Fin 5)` has cardinality $5$, then the vector
`![a₀, a₁, a₂, a₃, a₄] : Fin 5 → Fin 5` is bijective. -/
private theorem bijective_vec_of_card_eq_five :
    ∀ a₀ a₁ a₂ a₃ a₄ : Fin 5,
      ({a₀, a₁, a₂, a₃, a₄} : Finset (Fin 5)).card = 5 →
      Function.Bijective (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → Fin 5) := by decide

/-- Given an abnormal edge `e₀` linking `u` and `v` in a cubic multigraph `G` under a proper
$5$-edge-coloring `c`, there exists a color permutation `σ : Equiv.Perm (Fin 5)` such that under
`c' := G.lineGraph.recolorOfEquiv σ c` we have `c' e₀ = 0`,
`incidentColorSet G c' u = {0, 1, 2}`, and `incidentColorSet G c' v = {0, 1, 3}`. -/
theorem exists_perm_of_isAbnormalEdge {G : Graph α β} (hG : G.IsRegularOfDegree 3)
    (c : G.EdgeColoring (Fin 5)) {e₀ : E(G)} {u v : α}
    (hlink : G.IsLink e₀.1 u v) (habn : IsAbnormalEdge G c e₀) :
    ∃ σ : Equiv.Perm (Fin 5),
      G.lineGraph.recolorOfEquiv σ c e₀ = 0 ∧
      incidentColorSet G (G.lineGraph.recolorOfEquiv σ c) u = {0, 1, 2} ∧
      incidentColorSet G (G.lineGraph.recolorOfEquiv σ c) v = {0, 1, 3} := by
  classical
  have hfin_u := Set.toFinite (incidentColorSet G c u)
  have hfin_v := Set.toFinite (incidentColorSet G c v)
  let Su : Finset (Fin 5) := hfin_u.toFinset
  let Sv : Finset (Fin 5) := hfin_v.toFinset
  have hSu : Su.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_u]
    exact ncard_incidentColorSet_of_cubic c hG hlink.left_mem
  have hSv : Sv.card = 3 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin_v]
    exact ncard_incidentColorSet_of_cubic c hG hlink.right_mem
  have hSuv : (Su ∪ Sv).card = 4 := by
    have h4 : (incidentColorSet G c u ∪ incidentColorSet G c v).ncard = 4 := by
      rw [← edgeColorUnion_eq_of_isLink c hlink]
      exact (isAbnormalEdge_iff_ncard_eq_four hG c e₀).mp habn
    have hfin_uv := hfin_u.union hfin_v
    rw [← Set.Finite.toFinset_union hfin_u hfin_v hfin_uv,
      ← Set.ncard_eq_toFinset_card _ hfin_uv]
    exact h4
  have haSu : c e₀ ∈ Su := (hfin_u.mem_toFinset).mpr (mem_incidentColorSet_of_inc c hlink.inc_left)
  have haSv : c e₀ ∈ Sv := (hfin_v.mem_toFinset).mpr (mem_incidentColorSet_of_inc c hlink.inc_right)
  obtain ⟨a₁, _, a₂, _, a₃, _, a₄, hSu_eq, hSv_eq, hcard5⟩ :=
    exists_five_colors_of_abnormal_finsets Su Sv (c e₀) hSu hSv hSuv haSu haSv
  let g : Equiv.Perm (Fin 5) :=
    Equiv.ofBijective ![c e₀, a₁, a₂, a₃, a₄]
      (bijective_vec_of_card_eq_five (c e₀) a₁ a₂ a₃ a₄ hcard5)
  let σ : Equiv.Perm (Fin 5) := g.symm
  have hg0 : σ (c e₀) = 0 := g.symm_apply_apply 0
  have hg1 : σ a₁ = 1 := g.symm_apply_apply 1
  have hg2 : σ a₂ = 2 := g.symm_apply_apply 2
  have hg3 : σ a₃ = 3 := g.symm_apply_apply 3
  have hSu_set : incidentColorSet G c u = {c e₀, a₁, a₂} := by
    rw [← hfin_u.coe_toFinset]; change (Su : Set (Fin 5)) = {c e₀, a₁, a₂}; rw [hSu_eq]; simp
  have hSv_set : incidentColorSet G c v = {c e₀, a₁, a₃} := by
    rw [← hfin_v.coe_toFinset]; change (Sv : Set (Fin 5)) = {c e₀, a₁, a₃}; rw [hSv_eq]; simp
  refine ⟨σ, hg0, ?_, ?_⟩
  · rw [incidentColorSet_recolorOfEquiv, hSu_set]; simp [Set.image_insert_eq, hg0, hg1, hg2]
  · rw [incidentColorSet_recolorOfEquiv, hSv_set]; simp [Set.image_insert_eq, hg0, hg1, hg3]

/-- The $5$ undirected edges of the bold $5$-cycle $C \subset P$ of the Petersen graph:
`s((0, false), (4, false))`, `s((0, false), (1, false))`, `s((1, false), (1, true))`,
`s((1, true), (4, true))`, and `s((4, true), (4, false))`. -/
def petersenBoldCycleSym2 : Finset (Sym2 (Fin 5 × Bool)) :=
  {s((0, false), (4, false)), s((0, false), (1, false)),
   s((1, false), (1, true)), s((1, true), (4, true)),
   s((4, true), (4, false))}

/-- The set of actual edges of `petersenMultigraph` forming the bold $5$-cycle $C \subset P$. -/
def petersenBoldCycleEdges : Set E(petersenMultigraph) :=
  {e : E(petersenMultigraph) | e.1 ∈ petersenBoldCycleSym2}

/-- Membership in `petersenBoldCycleEdges`. -/
@[simp, grind =]
theorem mem_petersenBoldCycleEdges {e : E(petersenMultigraph)} :
    e ∈ petersenBoldCycleEdges ↔ e.1 ∈ petersenBoldCycleSym2 := Iff.rfl

/-- Local computable formula `3 * (x.1 + y.1)` for the edge colors of `petersenMultigraph`. -/
private def petersenColorFormula (x y : Fin 5 × Bool) : Fin 5 := 3 * (x.1 + y.1)

/-- `petersenEdgeColorAux x y` agrees with `petersenColorFormula x y` on every adjacent pair of
vertices in `SimpleGraph.petersenGraph`. -/
private theorem petersenEdgeColorAux_eq_formula_of_adj :
    ∀ x y : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj x y →
      petersenEdgeColorAux x y = petersenColorFormula x y := by
  intro ⟨i, b₁⟩ ⟨j, b₂⟩ hadj
  cases b₁ <;> cases b₂
  · have hj : j = i + 1 ∨ i = j + 1 := by revert i j hadj; decide
    rcases hj with rfl | rfl
    · rw [petersenEdgeColorAux_outer]; revert i; decide
    · rw [petersenEdgeColorAux_symm, petersenEdgeColorAux_outer]; revert j; decide
  · have hij : j = i := by revert i j hadj; decide
    subst hij; rw [petersenEdgeColorAux_spoke]; revert j; decide
  · have hij : j = i := by revert i j hadj; decide
    subst hij; rw [petersenEdgeColorAux_symm, petersenEdgeColorAux_spoke]; revert j; decide
  · have hj : j = i + 2 ∨ i = j + 2 := by revert i j hadj; decide
    rcases hj with rfl | rfl
    · rw [petersenEdgeColorAux_inner]; revert i; decide
    · rw [petersenEdgeColorAux_symm, petersenEdgeColorAux_inner]; revert j; decide

/-- Local computable formula for the $3$-element color `Finset (Fin 5)` at a vertex `w` of
`petersenMultigraph`. -/
private def petersenColorFinsetLocal (w : Fin 5 × Bool) : Finset (Fin 5) :=
  Finset.univ.filter fun a ↦
    ∃ y : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj w y ∧ petersenColorFormula w y = a

/-- The coercion of `petersenColorFinsetLocal w` to `Set (Fin 5)` equals
`incidentColorSet petersenMultigraph petersenStdColoring w`. -/
private theorem coe_petersenColorFinsetLocal (w : Fin 5 × Bool) :
    (petersenColorFinsetLocal w : Set (Fin 5)) =
      incidentColorSet petersenMultigraph petersenStdColoring w := by
  ext a
  simp only [petersenColorFinsetLocal, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and, mem_incidentColorSet]
  refine ⟨fun ⟨y, hadj, hcol⟩ ↦ ?_, fun ⟨e, hinc, hcol⟩ ↦ ?_⟩
  · have hmem : s(w, y) ∈ E(petersenMultigraph) := by simpa using hadj
    refine ⟨⟨s(w, y), hmem⟩, petersenMultigraph_inc_iff.mpr ⟨y, rfl, hadj⟩, ?_⟩
    rw [petersenStdColoring_apply, petersenEdgeColorSym2_mk,
      petersenEdgeColorAux_eq_formula_of_adj w y hadj, hcol]
  · obtain ⟨y, he, hadj⟩ := petersenMultigraph_inc_iff.mp hinc
    refine ⟨y, hadj, ?_⟩
    rw [← hcol, petersenStdColoring_apply, he, petersenEdgeColorSym2_mk,
      petersenEdgeColorAux_eq_formula_of_adj w y hadj]

/-- For a vertex `w : Fin 5 × Bool` of `petersenMultigraph`, the `Finset (Fin 5)` of colors of
edges in `petersenBoldCycleEdges` incident to `w`. -/
private def petersenBoldCycleColorFinset (w : Fin 5 × Bool) : Finset (Fin 5) :=
  Finset.univ.filter fun a ↦
    ∃ y : Fin 5 × Bool, SimpleGraph.petersenGraph.Adj w y ∧
      s(w, y) ∈ petersenBoldCycleSym2 ∧ petersenColorFormula w y = a

/-- The coercion of `petersenBoldCycleColorFinset w` to `Set (Fin 5)` is the image under
`petersenStdColoring` of `incidentEdgeSet petersenMultigraph w ∩ petersenBoldCycleEdges`. -/
private theorem coe_petersenBoldCycleColorFinset (w : Fin 5 × Bool) :
    (petersenBoldCycleColorFinset w : Set (Fin 5)) =
      petersenStdColoring ''
        (incidentEdgeSet petersenMultigraph w ∩ petersenBoldCycleEdges) := by
  ext a
  simp only [petersenBoldCycleColorFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
    true_and, Set.mem_image, Set.mem_inter_iff, mem_incidentEdgeSet, mem_petersenBoldCycleEdges]
  refine ⟨fun ⟨y, hadj, hbold, hcol⟩ ↦ ?_, fun ⟨e, ⟨hinc, hbold⟩, hcol⟩ ↦ ?_⟩
  · have hmem : s(w, y) ∈ E(petersenMultigraph) := by simpa using hadj
    refine ⟨⟨s(w, y), hmem⟩, ⟨petersenMultigraph_inc_iff.mpr ⟨y, rfl, hadj⟩, hbold⟩, ?_⟩
    rw [petersenStdColoring_apply, petersenEdgeColorSym2_mk,
      petersenEdgeColorAux_eq_formula_of_adj w y hadj, hcol]
  · obtain ⟨y, he, hadj⟩ := petersenMultigraph_inc_iff.mp hinc
    refine ⟨y, hadj, he ▸ hbold, ?_⟩
    rw [← hcol, petersenStdColoring_apply, he, petersenEdgeColorSym2_mk,
      petersenEdgeColorAux_eq_formula_of_adj w y hadj]

/-- At every vertex `w : Fin 5 × Bool` of `petersenMultigraph`, the number of incident edges in
`petersenBoldCycleEdges` (equivalently `(petersenBoldCycleColorFinset w).card`) is even ($0$ or
$2$). -/
private theorem even_card_petersenBoldCycleColorFinset (w : Fin 5 × Bool) :
    Even (petersenBoldCycleColorFinset w).card := by revert w; decide

/-- The unique vertex of `petersenMultigraph` with color set `{0, 1, 2}` is `(1, true)`. -/
private theorem petersenVertexOfColorSet_zero_one_two :
    petersenVertexOfColorSet ({0, 1, 2} : Set (Fin 5)) = (1, true) := by
  have hcoe : (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) = ({0, 1, 2} : Set (Fin 5)) := by simp
  have hcard : ({0, 1, 2} : Set (Fin 5)).ncard = 3 := by rw [← hcoe, Set.ncard_coe_finset]; decide
  rw [petersenVertexOfColorSet_eq_iff hcard, ← coe_petersenColorFinsetLocal, ← hcoe]
  exact congrArg ((↑) : Finset (Fin 5) → Set (Fin 5))
    (by decide : petersenColorFinsetLocal (1, true) = {0, 1, 2})

/-- The unique vertex of `petersenMultigraph` with color set `{0, 1, 3}` is `(3, false)`. -/
private theorem petersenVertexOfColorSet_zero_one_three :
    petersenVertexOfColorSet ({0, 1, 3} : Set (Fin 5)) = (3, false) := by
  have hcoe : (({0, 1, 3} : Finset (Fin 5)) : Set (Fin 5)) = ({0, 1, 3} : Set (Fin 5)) := by simp
  have hcard : ({0, 1, 3} : Set (Fin 5)).ncard = 3 := by rw [← hcoe, Set.ncard_coe_finset]; decide
  rw [petersenVertexOfColorSet_eq_iff hcard, ← coe_petersenColorFinsetLocal, ← hcoe]
  exact congrArg ((↑) : Finset (Fin 5) → Set (Fin 5))
    (by decide : petersenColorFinsetLocal (3, false) = {0, 1, 3})

/-- At `(1, true)` (whose color set is `{0, 1, 2}`), the bold-cycle incident colors are `{0, 1}`. -/
private theorem petersenBoldCycleColorFinset_one_true :
    petersenBoldCycleColorFinset (1, true) = {0, 1} := by decide

/-- At `(3, false)` (whose color set is `{0, 1, 3}`), there are no incident bold-cycle edges. -/
private theorem petersenBoldCycleColorFinset_three_false :
    petersenBoldCycleColorFinset (3, false) = ∅ := by decide

/-- For any normal edge `e` incident to `x` in a cubic multigraph `G`,
`petersenPullbackMap G c e ∈ petersenBoldCycleEdges` if and only if
`c e ∈ petersenBoldCycleColorFinset (petersenVertexOfColorSet (incidentColorSet G c x))`. -/
private theorem petersenPullbackMap_mem_petersenBoldCycleEdges_iff {G : Graph α β}
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring (Fin 5)) {e : E(G)} {x : α}
    (hx : G.Inc e.1 x) (hnorm : IsPoorEdge G c e ∨ IsRichEdge G c e) :
    petersenPullbackMap G c e ∈ petersenBoldCycleEdges ↔
      c e ∈ (petersenBoldCycleColorFinset
        (petersenVertexOfColorSet (incidentColorSet G c x)) : Set (Fin 5)) := by
  let wx := petersenVertexOfColorSet (incidentColorSet G c x)
  obtain ⟨hcol, hinc⟩ := petersenPullbackMap_inc_of_inc hG c hx hnorm
  rw [coe_petersenBoldCycleColorFinset wx]
  refine ⟨fun hbold ↦ ⟨petersenPullbackMap G c e, ⟨hinc, hbold⟩, hcol⟩, ?_⟩
  rintro ⟨e', ⟨hinc', hbold'⟩, hcol'⟩
  have heq : petersenPullbackMap G c e = e' :=
    injOn_incidentEdgeSet petersenStdColoring wx hinc hinc' (hcol.trans hcol'.symm)
  rwa [heq]

/-- A finite sum of even natural numbers is even. -/
private theorem even_sum_of_even {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ x ∈ s, Even (f x)) : Even (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

/-- Double-counting incidence parity lemma: in any finite loopless multigraph `G` and any edge
subset `F : Set E(G)`, the sum of `(incidentEdgeSet G x ∩ F).ncard` over `x ∈ V(G)` equals
`2 * F.ncard` (and is therefore even). -/
private theorem sum_ncard_incidentEdgeSet_inter_eq_two_mul {G : Graph α β} [G.Loopless]
    [Finite V(G)] [Finite E(G)] (F : Set E(G)) :
    ∑ x ∈ (Set.toFinite V(G)).toFinset, (incidentEdgeSet G x ∩ F).ncard = 2 * F.ncard := by
  classical
  have hfinV := Set.toFinite V(G)
  have hfinF := Set.toFinite F
  let V_fin := hfinV.toFinset
  let F_fin := hfinF.toFinset
  have hV : (V_fin : Set α) = V(G) := hfinV.coe_toFinset
  have heach : ∀ x : α,
      (incidentEdgeSet G x ∩ F).ncard = (F_fin.filter fun e ↦ G.Inc e.1 x).card := by
    intro x; rw [← Set.ncard_coe_finset]; congr 1; ext e
    simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff,
      mem_incidentEdgeSet, and_comm, F_fin]
  rw [Finset.sum_congr rfl fun x _ ↦ heach x]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ e ∈ F_fin, (∑ x ∈ V_fin, if G.Inc e.1 x then 1 else 0) = 2 := by
    intro e _
    rw [← Finset.card_filter]
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hfilter : (V_fin.filter fun x ↦ G.Inc e.1 x) = {u, v} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨_, hinc⟩ ↦ hinc.eq_or_eq_of_isLink hlink, fun h ↦ ?_⟩
      rcases h with rfl | rfl
      · exact ⟨Finset.mem_coe.mp (hV.symm ▸ hlink.left_mem), hlink.inc_left⟩
      · exact ⟨Finset.mem_coe.mp (hV.symm ▸ hlink.right_mem), hlink.inc_right⟩
    rw [hfilter, Finset.card_pair hlink.ne]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_eq_toFinset_card F hfinF]

/-- In any finite loopless cubic multigraph `G`, no proper $5$-edge-coloring `c` has
`(abnormalEdgeSet G c).ncard = 1`. -/
theorem ncard_abnormalEdgeSet_ne_one {G : Graph α β} [G.Loopless] [Finite V(G)]
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring (Fin 5)) :
    (abnormalEdgeSet G c).ncard ≠ 1 := by
  classical
  have _ : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  intro hcard
  obtain ⟨e₀, he₀_set⟩ := Set.ncard_eq_one.mp hcard
  have he₀_abn : IsAbnormalEdge G c e₀ := by
    rw [← mem_abnormalEdgeSet, he₀_set]; exact Set.mem_singleton e₀
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet e₀.2
  obtain ⟨σ, hc₀, hcu, hcv⟩ := exists_perm_of_isAbnormalEdge hG c hlink he₀_abn
  let c' : G.EdgeColoring (Fin 5) := G.lineGraph.recolorOfEquiv σ c
  have habn_c' : abnormalEdgeSet G c' = {e₀} := by rw [abnormalEdgeSet_recolorOfEquiv, he₀_set]
  have hnorm_of_ne : ∀ {e : E(G)}, e ≠ e₀ → IsPoorEdge G c' e ∨ IsRichEdge G c' e := by
    intro e hne
    have hnot : e ∉ abnormalEdgeSet G c' := by rw [habn_c', Set.mem_singleton_iff]; exact hne
    rw [mem_abnormalEdgeSet, isAbnormalEdge_iff] at hnot; tauto
  let F : Set E(G) :=
    {e : E(G) | e ≠ e₀ ∧ petersenPullbackMap G c' e ∈ petersenBoldCycleEdges}
  have hcolor_img : ∀ x ∈ V(G),
      c' '' (incidentEdgeSet G x ∩ F) =
        c' '' (incidentEdgeSet G x \ {e₀}) ∩
          (petersenBoldCycleColorFinset
            (petersenVertexOfColorSet (incidentColorSet G c' x)) : Set (Fin 5)) := by
    intro x _; ext a
    simp only [F, Set.mem_image, Set.mem_inter_iff, mem_incidentEdgeSet, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨hinc, hne, hbold⟩, rfl⟩
      exact ⟨⟨e, ⟨hinc, hne⟩, rfl⟩,
        (petersenPullbackMap_mem_petersenBoldCycleEdges_iff hG c' hinc (hnorm_of_ne hne)).mp hbold⟩
    · rintro ⟨⟨e, ⟨hinc, hne⟩, rfl⟩, ha_bold⟩
      exact ⟨e, ⟨hinc, hne,
        (petersenPullbackMap_mem_petersenBoldCycleEdges_iff hG c' hinc (hnorm_of_ne hne)).mpr
          ha_bold⟩, rfl⟩
  have hdiff_color : ∀ x : α, G.Inc e₀.1 x →
      c' '' (incidentEdgeSet G x \ {e₀}) = incidentColorSet G c' x \ {c' e₀} := by
    intro x hinc₀; ext a
    simp only [Set.mem_image, Set.mem_sdiff, mem_incidentEdgeSet, Set.mem_singleton_iff,
      mem_incidentColorSet]
    refine ⟨?_, ?_⟩
    · rintro ⟨e, ⟨hinc, hne⟩, rfl⟩
      exact ⟨⟨e, hinc, rfl⟩, fun hcol ↦ hne (injOn_incidentEdgeSet c' x
        (mem_incidentEdgeSet.mpr hinc) (mem_incidentEdgeSet.mpr hinc₀) hcol)⟩
    · rintro ⟨⟨e, hinc, rfl⟩, hne_col⟩
      exact ⟨e, ⟨hinc, fun h ↦ hne_col (congrArg c' h)⟩, rfl⟩
  have hncard_img : ∀ x : α,
      (incidentEdgeSet G x ∩ F).ncard = (c' '' (incidentEdgeSet G x ∩ F)).ncard := fun x ↦
    ((injOn_incidentEdgeSet c' x).mono Set.inter_subset_left).ncard_image.symm
  have hu_odd : (incidentEdgeSet G u ∩ F).ncard = 1 := by
    rw [hncard_img u, hcolor_img u hlink.left_mem, hdiff_color u hlink.inc_left, hcu, hc₀,
      petersenVertexOfColorSet_zero_one_two, petersenBoldCycleColorFinset_one_true]
    have hset : (({0, 1, 2} : Set (Fin 5)) \ {0}) ∩ (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) =
        ({1} : Set (Fin 5)) := by ext a; fin_cases a <;> decide
    rw [hset, Set.ncard_singleton]
  have hv_even : Even (incidentEdgeSet G v ∩ F).ncard := by
    rw [hncard_img v, hcolor_img v hlink.right_mem, hcv, petersenVertexOfColorSet_zero_one_three,
      petersenBoldCycleColorFinset_three_false, Finset.coe_empty, Set.inter_empty, Set.ncard_empty]
    exact Even.zero
  have hother_even : ∀ x ∈ V(G), x ≠ u → Even (incidentEdgeSet G x ∩ F).ncard := by
    intro x hx hxu
    by_cases hxv : x = v
    · subst hxv; exact hv_even
    · have hnot_inc : e₀ ∉ incidentEdgeSet G x := by
        intro hinc
        rcases (mem_incidentEdgeSet.mp hinc).eq_or_eq_of_isLink hlink with rfl | rfl
        · exact hxu rfl
        · exact hxv rfl
      have hdiff_eq : incidentEdgeSet G x \ {e₀} = incidentEdgeSet G x :=
        Set.sdiff_singleton_eq_self hnot_inc
      let wx := petersenVertexOfColorSet (incidentColorSet G c' x)
      have hsub : (petersenBoldCycleColorFinset wx : Set (Fin 5)) ⊆ incidentColorSet G c' x := by
        have hwx : incidentColorSet petersenMultigraph petersenStdColoring wx =
            incidentColorSet G c' x :=
          incidentColorSet_petersenVertexOfColorSet (ncard_incidentColorSet_of_cubic c' hG hx)
        rw [← hwx, coe_petersenBoldCycleColorFinset wx, incidentColorSet_def]
        exact Set.image_mono Set.inter_subset_left
      rw [hncard_img x, hcolor_img x hx, hdiff_eq, ← incidentColorSet_def,
        Set.inter_eq_self_of_subset_right hsub, Set.ncard_coe_finset]
      exact even_card_petersenBoldCycleColorFinset wx
  have hfinV := Set.toFinite V(G)
  let V_fin := hfinV.toFinset
  have hu_mem : u ∈ V_fin := (hfinV.mem_toFinset).mpr hlink.left_mem
  have hsum_two := sum_ncard_incidentEdgeSet_inter_eq_two_mul (G := G) F
  rw [← Finset.add_sum_erase V_fin _ hu_mem, hu_odd] at hsum_two
  have heven_rest : Even (∑ x ∈ V_fin.erase u, (incidentEdgeSet G x ∩ F).ncard) := by
    refine even_sum_of_even (V_fin.erase u) _ fun x hx ↦ ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hx
    exact hother_even x (hfinV.mem_toFinset.mp hmem) hne
  obtain ⟨m, hm⟩ := heven_rest
  omega

/-- No finite loopless cubic multigraph admits a proper $5$-edge-coloring with exactly one abnormal
edge. -/
theorem not_exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq_one
    {G : Graph α β} [G.Loopless] [Finite V(G)] (hG : G.IsRegularOfDegree 3) :
    ¬ ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard = 1 :=
  fun ⟨c, hc⟩ ↦ ncard_abnormalEdgeSet_ne_one hG c hc

/-! ### Part 3: The $2$-cut connection of two multigraphs and compatible edge-colorings -/

/-- The **$2$-cut connection** of two multigraphs `G₁ : Graph α₁ β₁` and `G₂ : Graph α₂ β₂` with
prescribed edges `e₁ : β₁` (linking `x₁` and `y₁` in `G₁`) and `e₂ : β₂` (linking `x₂` and `y₂` in
`G₂`), obtained by taking the disjoint union of `G₁ - e₁` and `G₂ - e₂` and adding two connecting
edges `.inr false` (linking `.inl x₁` and `.inr x₂`) and `.inr true` (linking `.inl y₁` and
`.inr y₂`). -/
def twoCutConnection (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    (e₁ : β₁) (x₁ y₁ : α₁) (e₂ : β₂) (x₂ y₂ : α₂) :
    Graph (α₁ ⊕ α₂) ((β₁ ⊕ β₂) ⊕ Bool) where
  vertexSet := Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂)
  IsLink e u w := match e with
    | .inl (.inl d) => d ≠ e₁ ∧ ∃ x y, G₁.IsLink d x y ∧ u = .inl x ∧ w = .inl y
    | .inl (.inr d) => d ≠ e₂ ∧ ∃ x y, G₂.IsLink d x y ∧ u = .inr x ∧ w = .inr y
    | .inr false => x₁ ∈ V(G₁) ∧ x₂ ∈ V(G₂) ∧ s(u, w) = s(.inl x₁, .inr x₂)
    | .inr true => y₁ ∈ V(G₁) ∧ y₂ ∈ V(G₂) ∧ s(u, w) = s(.inl y₁, .inr y₂)
  isLink_symm e _ := ⟨fun u w h ↦ by
    rcases e with (d₁ | d₂) | (_ | _)
    · obtain ⟨hne, x, y, h, rfl, rfl⟩ := h; exact ⟨hne, y, x, h.symm, rfl, rfl⟩
    · obtain ⟨hne, x, y, h, rfl, rfl⟩ := h; exact ⟨hne, y, x, h.symm, rfl, rfl⟩
    · obtain ⟨hx₁, hx₂, h⟩ := h; exact ⟨hx₁, hx₂, Sym2.eq_swap.trans h⟩
    · obtain ⟨hy₁, hy₂, h⟩ := h; exact ⟨hy₁, hy₂, Sym2.eq_swap.trans h⟩⟩
  eq_or_eq_of_isLink_of_isLink e u w u' w' h h' := by
    rcases e with (d₁ | d₂) | (_ | _)
    · obtain ⟨_, x, y, h, rfl, rfl⟩ := h; obtain ⟨_, x', y', h', rfl, rfl⟩ := h'
      simpa using h.left_eq_or_eq h'
    · obtain ⟨_, x, y, h, rfl, rfl⟩ := h; obtain ⟨_, x', y', h', rfl, rfl⟩ := h'
      simpa using h.left_eq_or_eq h'
    · have hu : u ∈ s(u', w') := by rw [h'.2.2, ← h.2.2]; exact Sym2.mem_mk_left u w
      exact Sym2.mem_iff.mp hu
    · have hu : u ∈ s(u', w') := by rw [h'.2.2, ← h.2.2]; exact Sym2.mem_mk_left u w
      exact Sym2.mem_iff.mp hu
  left_mem_of_isLink e u w h := by
    rcases e with (d₁ | d₂) | (_ | _)
    · obtain ⟨_, x, _, h, rfl, _⟩ := h; exact Or.inl ⟨x, h.left_mem, rfl⟩
    · obtain ⟨_, x, _, h, rfl, _⟩ := h; exact Or.inr ⟨x, h.left_mem, rfl⟩
    · obtain ⟨hx₁, hx₂, h⟩ := h
      rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u w) with rfl | rfl
      · exact Or.inl ⟨x₁, hx₁, rfl⟩
      · exact Or.inr ⟨x₂, hx₂, rfl⟩
    · obtain ⟨hy₁, hy₂, h⟩ := h
      rcases Sym2.mem_iff.mp (h ▸ Sym2.mem_mk_left u w) with rfl | rfl
      · exact Or.inl ⟨y₁, hy₁, rfl⟩
      · exact Or.inr ⟨y₂, hy₂, rfl⟩

/-- The vertex set of `twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂`. -/
theorem vertexSet_twoCutConnection (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    (e₁ : β₁) (x₁ y₁ : α₁) (e₂ : β₂) (x₂ y₂ : α₂) :
    V(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂) = Sum.inl '' V(G₁) ∪ Sum.inr '' V(G₂) := by rfl

/-- `.inl x` lies in `V(twoCutConnection ...)` if and only if `x ∈ V(G₁)`. -/
@[simp]
theorem inl_mem_vertexSet_twoCutConnection {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂} {x : α₁} :
    .inl x ∈ V(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂) ↔ x ∈ V(G₁) := by
  simp [vertexSet_twoCutConnection]

/-- `.inr y` lies in `V(twoCutConnection ...)` if and only if `y ∈ V(G₂)`. -/
@[simp]
theorem inr_mem_vertexSet_twoCutConnection {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂} {y : α₂} :
    .inr y ∈ V(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂) ↔ y ∈ V(G₂) := by
  simp [vertexSet_twoCutConnection]

/-- If `G₁` and `G₂` are loopless, then their $2$-cut connection is loopless. -/
instance instLooplessTwoCutConnection (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    (e₁ : β₁) (x₁ y₁ : α₁) (e₂ : β₂) (x₂ y₂ : α₂) [G₁.Loopless] [G₂.Loopless] :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).Loopless where
  not_isLoopAt e z h := by
    rcases e with (d₁ | d₂) | (_ | _)
    · obtain ⟨_, x, y, h, hzx, hzy⟩ := h
      exact h.ne (Sum.inl_injective (hzx.symm.trans hzy))
    · obtain ⟨_, x, y, h, hzx, hzy⟩ := h
      exact h.ne (Sum.inr_injective (hzx.symm.trans hzy))
    · have h1 : (.inl x₁ : α₁ ⊕ α₂) ∈ s(z, z) := h.2.2.symm ▸ Sym2.mem_mk_left _ _
      have h2 : (.inr x₂ : α₁ ⊕ α₂) ∈ s(z, z) := h.2.2.symm ▸ Sym2.mem_mk_right _ _
      rw [Sym2.mem_iff, or_self] at h1 h2; exact Sum.inl_ne_inr (h1.trans h2.symm)
    · have h1 : (.inl y₁ : α₁ ⊕ α₂) ∈ s(z, z) := h.2.2.symm ▸ Sym2.mem_mk_left _ _
      have h2 : (.inr y₂ : α₁ ⊕ α₂) ∈ s(z, z) := h.2.2.symm ▸ Sym2.mem_mk_right _ _
      rw [Sym2.mem_iff, or_self] at h1 h2; exact Sum.inl_ne_inr (h1.trans h2.symm)

/-- If `V(G₁)` and `V(G₂)` are finite, then the vertex set of their $2$-cut connection is
finite. -/
instance instFiniteVertexSetTwoCutConnection (G₁ : Graph α₁ β₁) (G₂ : Graph α₂ β₂)
    (e₁ : β₁) (x₁ y₁ : α₁) (e₂ : β₂) (x₂ y₂ : α₂) [Finite V(G₁)] [Finite V(G₂)] :
    Finite V(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂) :=
  (((Set.toFinite V(G₁)).image Sum.inl).union ((Set.toFinite V(G₂)).image Sum.inr)).to_subtype

/-- Left incidence characterization in `twoCutConnection`. -/
private theorem twoCutConnection_inc_inl_iff {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    {e : (β₁ ⊕ β₂) ⊕ Bool} {x : α₁} :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).Inc e (.inl x) ↔
      match e with
      | .inl (.inl d) => d ≠ e₁ ∧ G₁.Inc d x
      | .inl (.inr _) => False
      | .inr false => x = x₁
      | .inr true => x = y₁ := by
  rcases e with (d₁ | d₂) | (_ | _)
  · simp only [Graph.Inc, twoCutConnection]
    refine ⟨fun ⟨_, hne, _, v, hlink, hux, _⟩ ↦ by cases hux; exact ⟨hne, v, hlink⟩,
      fun ⟨hne, v, hlink⟩ ↦ ⟨Sum.inl v, hne, x, v, hlink, rfl, rfl⟩⟩
  · simp [Graph.Inc, twoCutConnection]
  · simp only [Graph.Inc, twoCutConnection, h₁.left_mem, h₂.left_mem, true_and]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨Sum.inr x₂, by rw [h]⟩⟩
    rcases Sym2.mem_iff.mp (hw ▸ Sym2.mem_mk_left (Sum.inl x) w) with h | h
    · exact Sum.inl_injective h
    · exact False.elim (Sum.inl_ne_inr h)
  · simp only [Graph.Inc, twoCutConnection, h₁.right_mem, h₂.right_mem, true_and]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨Sum.inr y₂, by rw [h]⟩⟩
    rcases Sym2.mem_iff.mp (hw ▸ Sym2.mem_mk_left (Sum.inl x) w) with h | h
    · exact Sum.inl_injective h
    · exact False.elim (Sum.inl_ne_inr h)

/-- Right incidence characterization in `twoCutConnection`. -/
private theorem twoCutConnection_inc_inr_iff {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    {e : (β₁ ⊕ β₂) ⊕ Bool} {y : α₂} :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).Inc e (.inr y) ↔
      match e with
      | .inl (.inl _) => False
      | .inl (.inr d) => d ≠ e₂ ∧ G₂.Inc d y
      | .inr false => y = x₂
      | .inr true => y = y₂ := by
  rcases e with (d₁ | d₂) | (_ | _)
  · simp [Graph.Inc, twoCutConnection]
  · simp only [Graph.Inc, twoCutConnection]
    refine ⟨fun ⟨_, hne, _, v, hlink, huy, _⟩ ↦ by cases huy; exact ⟨hne, v, hlink⟩,
      fun ⟨hne, v, hlink⟩ ↦ ⟨Sum.inr v, hne, y, v, hlink, rfl, rfl⟩⟩
  · simp only [Graph.Inc, twoCutConnection, h₁.left_mem, h₂.left_mem, true_and]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨Sum.inl x₁, by rw [h, Sym2.eq_swap]⟩⟩
    rcases Sym2.mem_iff.mp (hw ▸ Sym2.mem_mk_left (Sum.inr y) w) with h | h
    · exact False.elim (Sum.inr_ne_inl h)
    · exact Sum.inr_injective h
  · simp only [Graph.Inc, twoCutConnection, h₁.right_mem, h₂.right_mem, true_and]
    refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun h ↦ ⟨Sum.inl y₁, by rw [h, Sym2.eq_swap]⟩⟩
    rcases Sym2.mem_iff.mp (hw ▸ Sym2.mem_mk_left (Sum.inr y) w) with h | h
    · exact False.elim (Sum.inr_ne_inl h)
    · exact Sum.inr_injective h

/-- Local edge-incidence transfer map from `G₁` at vertex `x : α₁` to
`twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂` at `.inl x`. -/
private noncomputable def twoCutIncMapLeft (e₁ : β₁) (x₁ : α₁) (x : α₁) (d : β₁) :
    (β₁ ⊕ β₂) ⊕ Bool := by
  classical
  exact if d = e₁ then (if x = x₁ then .inr false else .inr true) else .inl (.inl d)

/-- `twoCutIncMapLeft e₁ x₁ x` is injective on `β₁`. -/
private theorem twoCutIncMapLeft_injective (e₁ : β₁) (x₁ x : α₁) :
    Function.Injective (twoCutIncMapLeft (β₂ := β₂) e₁ x₁ x) := by
  classical
  intro d₁ d₂ h; dsimp [twoCutIncMapLeft] at h
  by_cases h1 : d₁ = e₁ <;> by_cases h2 : d₂ = e₁
  · exact h1.trans h2.symm
  · by_cases hx : x = x₁ <;> simp [h1, h2, hx] at h
  · by_cases hx : x = x₁ <;> simp [h1, h2, hx] at h
  · simpa [h1, h2] using h

/-- Local edge-incidence transfer map from `G₂` at vertex `y : α₂` to
`twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂` at `.inr y`. -/
private noncomputable def twoCutIncMapRight (e₂ : β₂) (x₂ : α₂) (y : α₂) (d : β₂) :
    (β₁ ⊕ β₂) ⊕ Bool := by
  classical
  exact if d = e₂ then (if y = x₂ then .inr false else .inr true) else .inl (.inr d)

/-- `twoCutIncMapRight e₂ x₂ y` is injective on `β₂`. -/
private theorem twoCutIncMapRight_injective (e₂ : β₂) (x₂ y : α₂) :
    Function.Injective (twoCutIncMapRight (β₁ := β₁) e₂ x₂ y) := by
  classical
  intro d₁ d₂ h; dsimp [twoCutIncMapRight] at h
  by_cases h1 : d₁ = e₂ <;> by_cases h2 : d₂ = e₂
  · exact h1.trans h2.symm
  · by_cases hy : y = x₂ <;> simp [h1, h2, hy] at h
  · by_cases hy : y = x₂ <;> simp [h1, h2, hy] at h
  · simpa [h1, h2] using h

/-- The incidence set of `.inl x` in `twoCutConnection` is the image of `G₁.incidenceSet x` under
`twoCutIncMapLeft e₁ x₁ x`. -/
private theorem incidenceSet_twoCutConnection_inl {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₁.Loopless] {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂) (x : α₁) :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inl x) =
      twoCutIncMapLeft e₁ x₁ x '' G₁.incidenceSet x := by
  classical
  ext e; simp only [Graph.mem_incidenceSet, twoCutConnection_inc_inl_iff h₁ h₂, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rcases e with (d₁ | d₂) | (_ | _)
    · rintro ⟨hne, hinc⟩; exact ⟨d₁, hinc, by simp [twoCutIncMapLeft, hne]⟩
    · rintro ⟨⟩
    · rintro rfl; exact ⟨e₁, h₁.inc_left, by simp [twoCutIncMapLeft]⟩
    · rintro rfl; exact ⟨e₁, h₁.inc_right, by simp [twoCutIncMapLeft, h₁.ne.symm]⟩
  · rintro ⟨d, hinc, rfl⟩; dsimp [twoCutIncMapLeft]; split_ifs with hd hx
    · subst hd hx; rfl
    · subst hd; rcases hinc.eq_or_eq_of_isLink h₁ with rfl | rfl <;> [exact (hx rfl).elim; rfl]
    · exact ⟨hd, hinc⟩

/-- The incidence set of `.inr y` in `twoCutConnection` is the image of `G₂.incidenceSet y` under
`twoCutIncMapRight e₂ x₂ y`. -/
private theorem incidenceSet_twoCutConnection_inr {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₂.Loopless] {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂) (y : α₂) :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inr y) =
      twoCutIncMapRight e₂ x₂ y '' G₂.incidenceSet y := by
  classical
  ext e; simp only [Graph.mem_incidenceSet, twoCutConnection_inc_inr_iff h₁ h₂, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rcases e with (d₁ | d₂) | (_ | _)
    · rintro ⟨⟩
    · rintro ⟨hne, hinc⟩; exact ⟨d₂, hinc, by simp [twoCutIncMapRight, hne]⟩
    · rintro rfl; exact ⟨e₂, h₂.inc_left, by simp [twoCutIncMapRight]⟩
    · rintro rfl; exact ⟨e₂, h₂.inc_right, by simp [twoCutIncMapRight, h₂.ne.symm]⟩
  · rintro ⟨d, hinc, rfl⟩; dsimp [twoCutIncMapRight]; split_ifs with hd hy
    · subst hd hy; rfl
    · subst hd; rcases hinc.eq_or_eq_of_isLink h₂ with rfl | rfl <;> [exact (hy rfl).elim; rfl]
    · exact ⟨hd, hinc⟩

/-- The $2$-cut connection of two loopless `k`-regular multigraphs along actual edges `e₁` and `e₂`
is `k`-regular. -/
theorem isRegularOfDegree_twoCutConnection {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₁.Loopless] [G₂.Loopless] {k : ℕ}
    (hG₁ : G₁.IsRegularOfDegree k) (hG₂ : G₂.IsRegularOfDegree k)
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂) :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).IsRegularOfDegree k := by
  rw [Graph.isRegularOfDegree_def]; rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
  · rw [incidenceSet_twoCutConnection_inl h₁ h₂ x,
      (twoCutIncMapLeft_injective e₁ x₁ x).injOn.encard_image,
      Graph.isRegularOfDegree_def.mp hG₁ x hx]
  · rw [incidenceSet_twoCutConnection_inr h₁ h₂ y,
      (twoCutIncMapRight_injective e₂ x₂ y).injOn.encard_image,
      Graph.isRegularOfDegree_def.mp hG₂ y hy]

/-- Characterization of edge membership for `.inl (.inl d)` in `twoCutConnection`. -/
private theorem inl_inl_mem_edgeSet_twoCutConnection {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂} {d : β₁} :
    .inl (.inl d) ∈ E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂) ↔ d ≠ e₁ ∧ d ∈ E(G₁) := by
  simp only [Graph.edge_mem_iff_exists_isLink, twoCutConnection]
  exact ⟨fun ⟨_, _, hne, x, y, h, _, _⟩ ↦ ⟨hne, x, y, h⟩,
    fun ⟨hne, x, y, h⟩ ↦ ⟨.inl x, .inl y, hne, x, y, h, rfl, rfl⟩⟩

/-- Characterization of edge membership for `.inl (.inr d)` in `twoCutConnection`. -/
private theorem inl_inr_mem_edgeSet_twoCutConnection {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂} {d : β₂} :
    .inl (.inr d) ∈ E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂) ↔ d ≠ e₂ ∧ d ∈ E(G₂) := by
  simp only [Graph.edge_mem_iff_exists_isLink, twoCutConnection]
  exact ⟨fun ⟨_, _, hne, x, y, h, _, _⟩ ↦ ⟨hne, x, y, h⟩,
    fun ⟨hne, x, y, h⟩ ↦ ⟨.inr x, .inr y, hne, x, y, h, rfl, rfl⟩⟩

/-- `.inr false` is an edge of `twoCutConnection` linking `.inl x₁` and `.inr x₂`. -/
private theorem isLink_inr_false_twoCutConnection {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂) :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).IsLink (.inr false) (.inl x₁) (.inr x₂) :=
  ⟨h₁.left_mem, h₂.left_mem, rfl⟩

/-- `.inr true` is an edge of `twoCutConnection` linking `.inl y₁` and `.inr y₂`. -/
private theorem isLink_inr_true_twoCutConnection {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂) :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).IsLink (.inr true) (.inl y₁) (.inr y₂) :=
  ⟨h₁.right_mem, h₂.right_mem, rfl⟩

/-- Raw color assignment on `E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)` combining `c₁`, `c₂`,
and the common color `a₀` on the two connecting edges `.inr false` and `.inr true`. -/
private def twoCutColorFun {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (e : E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) : C :=
  match h : e.1 with
  | .inl (.inl d) => c₁ ⟨d, (inl_inl_mem_edgeSet_twoCutConnection.mp (h ▸ e.2)).2⟩
  | .inl (.inr d) => c₂ ⟨d, (inl_inr_mem_edgeSet_twoCutConnection.mp (h ▸ e.2)).2⟩
  | .inr _ => a₀

/-- Evaluating `twoCutColorFun` along `twoCutIncMapLeft e₁ x₁ x d` recovers `c₁ ⟨d, hd⟩`. -/
private theorem twoCutColorFun_twoCutIncMapLeft {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₁ : c₁ ⟨e₁, h₁.edge_mem⟩ = a₀) (x : α₁) {d : β₁} (hd : d ∈ E(G₁))
    (hmem : twoCutIncMapLeft (β₂ := β₂) e₁ x₁ x d ∈
      E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) :
    twoCutColorFun c₁ c₂ a₀ ⟨twoCutIncMapLeft e₁ x₁ x d, hmem⟩ = c₁ ⟨d, hd⟩ := by
  classical
  by_cases hde : d = e₁
  · subst hde; by_cases hxx : x = x₁
    · have heq : (⟨twoCutIncMapLeft d x₁ x d, hmem⟩ :
          E(twoCutConnection G₁ G₂ d x₁ y₁ e₂ x₂ y₂)) =
        ⟨.inr false, by simpa [twoCutIncMapLeft, hxx] using hmem⟩ :=
        Subtype.ext (by simp [twoCutIncMapLeft, hxx])
      rw [heq]; exact hc₁.symm
    · have heq : (⟨twoCutIncMapLeft d x₁ x d, hmem⟩ :
          E(twoCutConnection G₁ G₂ d x₁ y₁ e₂ x₂ y₂)) =
        ⟨.inr true, by simpa [twoCutIncMapLeft, hxx] using hmem⟩ :=
        Subtype.ext (by simp [twoCutIncMapLeft, hxx])
      rw [heq]; exact hc₁.symm
  · have heq : (⟨twoCutIncMapLeft e₁ x₁ x d, hmem⟩ :
        E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) =
      ⟨.inl (.inl d), by simpa [twoCutIncMapLeft, hde] using hmem⟩ :=
      Subtype.ext (by simp [twoCutIncMapLeft, hde])
    rw [heq]; rfl

/-- Evaluating `twoCutColorFun` along `twoCutIncMapRight e₂ x₂ y d` recovers `c₂ ⟨d, hd⟩`. -/
private theorem twoCutColorFun_twoCutIncMapRight {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₂ : G₂.IsLink e₂ x₂ y₂) (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₂ : c₂ ⟨e₂, h₂.edge_mem⟩ = a₀) (y : α₂) {d : β₂} (hd : d ∈ E(G₂))
    (hmem : twoCutIncMapRight (β₁ := β₁) e₂ x₂ y d ∈
      E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) :
    twoCutColorFun c₁ c₂ a₀ ⟨twoCutIncMapRight e₂ x₂ y d, hmem⟩ = c₂ ⟨d, hd⟩ := by
  classical
  by_cases hde : d = e₂
  · subst hde; by_cases hyx : y = x₂
    · have heq : (⟨twoCutIncMapRight d x₂ y d, hmem⟩ :
          E(twoCutConnection G₁ G₂ e₁ x₁ y₁ d x₂ y₂)) =
        ⟨.inr false, by simpa [twoCutIncMapRight, hyx] using hmem⟩ :=
        Subtype.ext (by simp [twoCutIncMapRight, hyx])
      rw [heq]; exact hc₂.symm
    · have heq : (⟨twoCutIncMapRight d x₂ y d, hmem⟩ :
          E(twoCutConnection G₁ G₂ e₁ x₁ y₁ d x₂ y₂)) =
        ⟨.inr true, by simpa [twoCutIncMapRight, hyx] using hmem⟩ :=
        Subtype.ext (by simp [twoCutIncMapRight, hyx])
      rw [heq]; exact hc₂.symm
  · have heq : (⟨twoCutIncMapRight e₂ x₂ y d, hmem⟩ :
        E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) =
      ⟨.inl (.inr d), by simpa [twoCutIncMapRight, hde] using hmem⟩ :=
      Subtype.ext (by simp [twoCutIncMapRight, hde])
    rw [heq]; rfl

/-- Given proper edge-colorings `c₁` of `G₁` and `c₂` of `G₂` assigning the same color `a₀` to the
prescribed edges `e₁` and `e₂`, the combined edge-coloring on
`twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂` is a proper edge-coloring. -/
def twoCutEdgeColoring {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂} [G₁.Loopless] [G₂.Loopless]
    {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₁ : c₁ ⟨e₁, h₁.edge_mem⟩ = a₀) (hc₂ : c₂ ⟨e₂, h₂.edge_mem⟩ = a₀) :
    (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).EdgeColoring C :=
  Graph.EdgeColoring.mk (twoCutColorFun c₁ c₂ a₀) (by
    intro e f z hef he hf; cases z with
    | inl x =>
      have he_mem : e.1 ∈ (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inl x) := he
      have hf_mem : f.1 ∈ (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inl x) := hf
      rw [incidenceSet_twoCutConnection_inl h₁ h₂ x] at he_mem hf_mem
      rcases he_mem with ⟨d₁, hd₁_inc, hd₁_eq⟩; rcases hf_mem with ⟨d₂, hd₂_inc, hd₂_eq⟩
      have hd_ne : (⟨d₁, hd₁_inc.edge_mem⟩ : E(G₁)) ≠ ⟨d₂, hd₂_inc.edge_mem⟩ := fun h ↦
        hef (Subtype.ext (by
          rw [← hd₁_eq, ← hd₂_eq]
          exact congrArg (twoCutIncMapLeft e₁ x₁ x) (congrArg Subtype.val h)))
      have he_sub : e = ⟨twoCutIncMapLeft e₁ x₁ x d₁, hd₁_eq ▸ e.2⟩ := Subtype.ext hd₁_eq.symm
      have hf_sub : f = ⟨twoCutIncMapLeft e₁ x₁ x d₂, hd₂_eq ▸ f.2⟩ := Subtype.ext hd₂_eq.symm
      rw [he_sub, hf_sub,
        twoCutColorFun_twoCutIncMapLeft h₁ c₁ c₂ a₀ hc₁ x hd₁_inc.edge_mem,
        twoCutColorFun_twoCutIncMapLeft h₁ c₁ c₂ a₀ hc₁ x hd₂_inc.edge_mem]
      exact c₁.ne_of_inc hd_ne hd₁_inc hd₂_inc
    | inr y =>
      have he_mem : e.1 ∈ (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inr y) := he
      have hf_mem : f.1 ∈ (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inr y) := hf
      rw [incidenceSet_twoCutConnection_inr h₁ h₂ y] at he_mem hf_mem
      rcases he_mem with ⟨d₁, hd₁_inc, hd₁_eq⟩; rcases hf_mem with ⟨d₂, hd₂_inc, hd₂_eq⟩
      have hd_ne : (⟨d₁, hd₁_inc.edge_mem⟩ : E(G₂)) ≠ ⟨d₂, hd₂_inc.edge_mem⟩ := fun h ↦
        hef (Subtype.ext (by
          rw [← hd₁_eq, ← hd₂_eq]
          exact congrArg (twoCutIncMapRight e₂ x₂ y) (congrArg Subtype.val h)))
      have he_sub : e = ⟨twoCutIncMapRight e₂ x₂ y d₁, hd₁_eq ▸ e.2⟩ := Subtype.ext hd₁_eq.symm
      have hf_sub : f = ⟨twoCutIncMapRight e₂ x₂ y d₂, hd₂_eq ▸ f.2⟩ := Subtype.ext hd₂_eq.symm
      rw [he_sub, hf_sub,
        twoCutColorFun_twoCutIncMapRight h₂ c₁ c₂ a₀ hc₂ y hd₁_inc.edge_mem,
        twoCutColorFun_twoCutIncMapRight h₂ c₁ c₂ a₀ hc₂ y hd₂_inc.edge_mem]
      exact c₂.ne_of_inc hd_ne hd₁_inc hd₂_inc)

/-- Pointwise evaluation of `twoCutEdgeColoring`. -/
@[simp]
private theorem twoCutEdgeColoring_apply {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₁.Loopless] [G₂.Loopless] {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₁ : c₁ ⟨e₁, h₁.edge_mem⟩ = a₀) (hc₂ : c₂ ⟨e₂, h₂.edge_mem⟩ = a₀)
    (e : E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) :
    twoCutEdgeColoring h₁ h₂ c₁ c₂ a₀ hc₁ hc₂ e = twoCutColorFun c₁ c₂ a₀ e := by
  simp [twoCutEdgeColoring]

/-- `twoCutEdgeColoring` preserves the incident color set at every vertex `.inl x` of `G₁`. -/
@[simp]
theorem incidentColorSet_twoCutEdgeColoring_inl {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₁.Loopless] [G₂.Loopless] {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₁ : c₁ ⟨e₁, h₁.edge_mem⟩ = a₀) (hc₂ : c₂ ⟨e₂, h₂.edge_mem⟩ = a₀) (x : α₁) :
    incidentColorSet (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)
      (twoCutEdgeColoring h₁ h₂ c₁ c₂ a₀ hc₁ hc₂) (.inl x) = incidentColorSet G₁ c₁ x := by
  ext a; simp only [mem_incidentColorSet, twoCutEdgeColoring_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨e, hinc, rfl⟩
    have he_mem : e.1 ∈ (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inl x) := hinc
    rw [incidenceSet_twoCutConnection_inl h₁ h₂ x] at he_mem
    rcases he_mem with ⟨d, hd_inc, hd_eq⟩
    have he_sub : e = ⟨twoCutIncMapLeft e₁ x₁ x d, hd_eq ▸ e.2⟩ := Subtype.ext hd_eq.symm
    refine ⟨⟨d, hd_inc.edge_mem⟩, hd_inc, ?_⟩
    rw [he_sub, twoCutColorFun_twoCutIncMapLeft h₁ c₁ c₂ a₀ hc₁ x hd_inc.edge_mem]
  · rintro ⟨d, hd_inc, rfl⟩
    have hmem_inc : twoCutIncMapLeft (β₂ := β₂) e₁ x₁ x d.1 ∈
        (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inl x) := by
      rw [incidenceSet_twoCutConnection_inl h₁ h₂ x]; exact ⟨d.1, hd_inc, rfl⟩
    have hinc_K : (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).Inc
        (twoCutIncMapLeft e₁ x₁ x d.1) (.inl x) := hmem_inc
    exact ⟨⟨twoCutIncMapLeft e₁ x₁ x d.1, hinc_K.edge_mem⟩, hinc_K,
      twoCutColorFun_twoCutIncMapLeft h₁ c₁ c₂ a₀ hc₁ x d.2 hinc_K.edge_mem⟩

/-- `twoCutEdgeColoring` preserves the incident color set at every vertex `.inr y` of `G₂`. -/
@[simp]
theorem incidentColorSet_twoCutEdgeColoring_inr {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₁.Loopless] [G₂.Loopless] {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₁ : c₁ ⟨e₁, h₁.edge_mem⟩ = a₀) (hc₂ : c₂ ⟨e₂, h₂.edge_mem⟩ = a₀) (y : α₂) :
    incidentColorSet (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)
      (twoCutEdgeColoring h₁ h₂ c₁ c₂ a₀ hc₁ hc₂) (.inr y) = incidentColorSet G₂ c₂ y := by
  ext a; simp only [mem_incidentColorSet, twoCutEdgeColoring_apply]; refine ⟨?_, ?_⟩
  · rintro ⟨e, hinc, rfl⟩
    have he_mem : e.1 ∈ (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inr y) := hinc
    rw [incidenceSet_twoCutConnection_inr h₁ h₂ y] at he_mem
    rcases he_mem with ⟨d, hd_inc, hd_eq⟩
    have he_sub : e = ⟨twoCutIncMapRight e₂ x₂ y d, hd_eq ▸ e.2⟩ := Subtype.ext hd_eq.symm
    refine ⟨⟨d, hd_inc.edge_mem⟩, hd_inc, ?_⟩
    rw [he_sub, twoCutColorFun_twoCutIncMapRight h₂ c₁ c₂ a₀ hc₂ y hd_inc.edge_mem]
  · rintro ⟨d, hd_inc, rfl⟩
    have hmem_inc : twoCutIncMapRight (β₁ := β₁) e₂ x₂ y d.1 ∈
        (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).incidenceSet (.inr y) := by
      rw [incidenceSet_twoCutConnection_inr h₁ h₂ y]; exact ⟨d.1, hd_inc, rfl⟩
    have hinc_K : (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).Inc
        (twoCutIncMapRight e₂ x₂ y d.1) (.inr y) := hmem_inc
    exact ⟨⟨twoCutIncMapRight e₂ x₂ y d.1, hinc_K.edge_mem⟩, hinc_K,
      twoCutColorFun_twoCutIncMapRight h₂ c₁ c₂ a₀ hc₂ y d.2 hinc_K.edge_mem⟩

/-- For any edge `.inl (.inl d)` (`d ≠ e₁`) in `twoCutConnection`, its `edgeColorUnion` under
`twoCutEdgeColoring` equals `edgeColorUnion G₁ c₁ ⟨d, hd⟩`. -/
private theorem edgeColorUnion_twoCutEdgeColoring_inl_inl {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₁.Loopless] [G₂.Loopless] {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₁ : c₁ ⟨e₁, h₁.edge_mem⟩ = a₀) (hc₂ : c₂ ⟨e₂, h₂.edge_mem⟩ = a₀)
    {d : β₁} (hmem : .inl (.inl d) ∈ E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) :
    edgeColorUnion (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)
        (twoCutEdgeColoring h₁ h₂ c₁ c₂ a₀ hc₁ hc₂) ⟨.inl (.inl d), hmem⟩ =
      edgeColorUnion G₁ c₁ ⟨d, (inl_inl_mem_edgeSet_twoCutConnection.mp hmem).2⟩ := by
  obtain ⟨hne, hd_mem⟩ := inl_inl_mem_edgeSet_twoCutConnection.mp hmem
  obtain ⟨u, v, hlink⟩ := G₁.exists_isLink_of_mem_edgeSet hd_mem
  have hlink_K : (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).IsLink
      (.inl (.inl d)) (.inl u) (.inl v) := ⟨hne, u, v, hlink, rfl, rfl⟩
  rw [edgeColorUnion_eq_of_isLink _ hlink_K, edgeColorUnion_eq_of_isLink c₁ hlink,
    incidentColorSet_twoCutEdgeColoring_inl, incidentColorSet_twoCutEdgeColoring_inl]

/-- For any edge `.inl (.inr d)` (`d ≠ e₂`) in `twoCutConnection`, its `edgeColorUnion` under
`twoCutEdgeColoring` equals `edgeColorUnion G₂ c₂ ⟨d, hd⟩`. -/
private theorem edgeColorUnion_twoCutEdgeColoring_inl_inr {G₁ : Graph α₁ β₁} {G₂ : Graph α₂ β₂}
    [G₁.Loopless] [G₂.Loopless] {e₁ : β₁} {x₁ y₁ : α₁} {e₂ : β₂} {x₂ y₂ : α₂}
    (h₁ : G₁.IsLink e₁ x₁ y₁) (h₂ : G₂.IsLink e₂ x₂ y₂)
    (c₁ : G₁.EdgeColoring C) (c₂ : G₂.EdgeColoring C) (a₀ : C)
    (hc₁ : c₁ ⟨e₁, h₁.edge_mem⟩ = a₀) (hc₂ : c₂ ⟨e₂, h₂.edge_mem⟩ = a₀)
    {d : β₂} (hmem : .inl (.inr d) ∈ E(twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)) :
    edgeColorUnion (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂)
        (twoCutEdgeColoring h₁ h₂ c₁ c₂ a₀ hc₁ hc₂) ⟨.inl (.inr d), hmem⟩ =
      edgeColorUnion G₂ c₂ ⟨d, (inl_inr_mem_edgeSet_twoCutConnection.mp hmem).2⟩ := by
  obtain ⟨hne, hd_mem⟩ := inl_inr_mem_edgeSet_twoCutConnection.mp hmem
  obtain ⟨u, v, hlink⟩ := G₂.exists_isLink_of_mem_edgeSet hd_mem
  have hlink_K : (twoCutConnection G₁ G₂ e₁ x₁ y₁ e₂ x₂ y₂).IsLink
      (.inl (.inr d)) (.inr u) (.inr v) := ⟨hne, u, v, hlink, rfl, rfl⟩
  rw [edgeColorUnion_eq_of_isLink _ hlink_K, edgeColorUnion_eq_of_isLink c₂ hlink,
    incidentColorSet_twoCutEdgeColoring_inr, incidentColorSet_twoCutEdgeColoring_inr]

/-! ### Part 4: The $3$-cube with a proper $5$-edge-coloring having $2$ abnormal edges -/

/-- The $12$ undirected edges of the $3$-cube on `Fin 8` (outer square `0, 1, 2, 3`, inner square
`4, 5, 6, 7`, and spokes `i -- (i + 4)`). -/
def cubeEdgeFinset : Finset (Sym2 (Fin 8)) :=
  {s(0, 1), s(1, 2), s(2, 3), s(3, 0),
   s(4, 5), s(5, 6), s(6, 7), s(7, 4),
   s(0, 4), s(1, 5), s(2, 6), s(3, 7)}

/-- The $3$-cube as a `SimpleGraph (Fin 8)`. -/
def cubeSimpleGraph : SimpleGraph (Fin 8) where
  Adj u v := s(u, v) ∈ cubeEdgeFinset
  symm := ⟨fun _ _ h ↦ by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency on `cubeSimpleGraph`. -/
instance instDecidableRelCubeSimpleGraphAdj : DecidableRel cubeSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (s(u, v) ∈ cubeEdgeFinset))

/-- `cubeSimpleGraph` is $3$-regular. -/
theorem isRegularOfDegree_cubeSimpleGraph : cubeSimpleGraph.IsRegularOfDegree 3 := by
  intro v; revert v; decide

/-- The $3$-cube as a canonical multigraph `Graph (Fin 8) (Sym2 (Fin 8))`. -/
def cubeMultigraph : Graph (Fin 8) (Sym2 (Fin 8)) :=
  Graph.ofSimpleGraph cubeSimpleGraph

/-- `cubeMultigraph` is loopless. -/
instance instLooplessCubeMultigraph : cubeMultigraph.Loopless := by
  dsimp [cubeMultigraph]; infer_instance

/-- `V(cubeMultigraph)` is finite. -/
instance instFiniteVertexSetCubeMultigraph : Finite V(cubeMultigraph) :=
  Set.toFinite V(cubeMultigraph)

/-- `E(cubeMultigraph)` is finite. -/
instance instFiniteEdgeSetCubeMultigraph : Finite E(cubeMultigraph) :=
  Set.toFinite E(cubeMultigraph)

/-- `cubeMultigraph` is $3$-regular (`cubeMultigraph.IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_cubeMultigraph : cubeMultigraph.IsRegularOfDegree 3 :=
  Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr isRegularOfDegree_cubeSimpleGraph

/-- Explicit $5$-color assignment on `Sym2 (Fin 8)` for the edges of the $3$-cube (`0`-indexed
version of the colors in $\{1, 2, 3, 4, 5\}$):
- color `0` on `s(0, 1)`, `s(2, 3)`, and `s(4, 7)`,
- color `1` on `s(1, 2)`, `s(0, 4)`, and `s(3, 7)`,
- color `2` on `s(0, 3)`, `s(4, 5)`, and `s(6, 7)`,
- color `3` on `s(1, 5)` and `s(2, 6)`, and
- color `4` on `s(5, 6)`. -/
def cubeEdgeColorSym2 (e : Sym2 (Fin 8)) : Fin 5 :=
  if e = s(0, 1) ∨ e = s(2, 3) ∨ e = s(4, 7) then 0
  else if e = s(1, 2) ∨ e = s(0, 4) ∨ e = s(3, 7) then 1
  else if e = s(0, 3) ∨ e = s(4, 5) ∨ e = s(6, 7) then 2
  else if e = s(1, 5) ∨ e = s(2, 6) then 3
  else 4

/-- Distinct edges of `cubeSimpleGraph` incident to a common vertex receive distinct colors under
`cubeEdgeColorSym2`. -/
private theorem cubeEdgeColorSym2_ne_of_adj :
    ∀ x y z : Fin 8, y ≠ z →
      cubeSimpleGraph.Adj x y → cubeSimpleGraph.Adj x z →
      cubeEdgeColorSym2 s(x, y) ≠ cubeEdgeColorSym2 s(x, z) := by decide

/-- Characterization of `cubeMultigraph.Inc e x`. -/
private theorem cubeMultigraph_inc_iff {e : Sym2 (Fin 8)} {x : Fin 8} :
    cubeMultigraph.Inc e x ↔ ∃ y : Fin 8, e = s(x, y) ∧ cubeSimpleGraph.Adj x y := by
  simp only [Graph.Inc]
  refine exists_congr fun y ↦ ?_
  change (e = s(x, y) ∧ e ∈ cubeSimpleGraph.edgeSet) ↔ _
  refine and_congr_right fun h ↦ ?_; rw [h, SimpleGraph.mem_edgeSet]

/-- The explicit proper $5$-edge-coloring of `cubeMultigraph` having $2$ abnormal edges. -/
def cubeFiveColoring : cubeMultigraph.EdgeColoring (Fin 5) :=
  Graph.EdgeColoring.mk (fun e ↦ cubeEdgeColorSym2 e.1) (by
    intro e f x hef he hf
    obtain ⟨y, hey, hadjy⟩ := cubeMultigraph_inc_iff.mp he
    obtain ⟨z, hfz, hadjz⟩ := cubeMultigraph_inc_iff.mp hf
    have hyz : y ≠ z := fun h ↦ hef (Subtype.ext (by rw [hey, hfz, h]))
    rw [hey, hfz]; exact cubeEdgeColorSym2_ne_of_adj x y z hyz hadjy hadjz)

/-- Pointwise evaluation of `cubeFiveColoring`. -/
@[simp]
theorem cubeFiveColoring_apply (e : E(cubeMultigraph)) :
    cubeFiveColoring e = cubeEdgeColorSym2 e.1 := by simp [cubeFiveColoring]

/-- The `Finset (Fin 5)` of incident colors at vertex `x : Fin 8` of `cubeMultigraph` under
`cubeFiveColoring`. -/
def cubeColorFinset (x : Fin 8) : Finset (Fin 5) :=
  Finset.univ.filter fun a ↦
    ∃ y : Fin 8, cubeSimpleGraph.Adj x y ∧ cubeEdgeColorSym2 s(x, y) = a

/-- The coercion of `cubeColorFinset x` to `Set (Fin 5)` equals
`incidentColorSet cubeMultigraph cubeFiveColoring x`. -/
@[simp]
theorem coe_cubeColorFinset (x : Fin 8) :
    (cubeColorFinset x : Set (Fin 5)) =
      incidentColorSet cubeMultigraph cubeFiveColoring x := by
  ext a
  simp only [cubeColorFinset, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_incidentColorSet]
  refine ⟨fun ⟨y, hadj, hcol⟩ ↦ ?_, fun ⟨e, hinc, hcol⟩ ↦ ?_⟩
  · have hmem : s(x, y) ∈ E(cubeMultigraph) := by simpa [cubeMultigraph] using hadj
    exact ⟨⟨s(x, y), hmem⟩, cubeMultigraph_inc_iff.mpr ⟨y, rfl, hadj⟩, by simpa using hcol⟩
  · obtain ⟨y, he, hadj⟩ := cubeMultigraph_inc_iff.mp hinc
    exact ⟨y, hadj, by rw [← hcol, cubeFiveColoring_apply, he]⟩

/-- Finite kernel characterization of the abnormal edges of `cubeSimpleGraph` under
`cubeFiveColoring`: among adjacent pairs `(u, v)`,
`(cubeColorFinset u ∪ cubeColorFinset v).card = 4` if and only if `s(u, v) = s(0, 1)` or
`s(u, v) = s(2, 3)`. -/
private theorem cube_card_union_eq_four_iff :
    ∀ u v : Fin 8, cubeSimpleGraph.Adj u v →
      ((cubeColorFinset u ∪ cubeColorFinset v).card = 4 ↔
        s(u, v) = s(0, 1) ∨ s(u, v) = s(2, 3)) := by decide

/-- An edge `e : E(cubeMultigraph)` is abnormal under `cubeFiveColoring` if and only if
`e.1 = s(0, 1)` or `e.1 = s(2, 3)`. -/
theorem isAbnormalEdge_cubeFiveColoring_iff (e : E(cubeMultigraph)) :
    IsAbnormalEdge cubeMultigraph cubeFiveColoring e ↔
      e.1 = s(0, 1) ∨ e.1 = s(2, 3) := by
  obtain ⟨u, v, hlink⟩ := cubeMultigraph.exists_isLink_of_mem_edgeSet e.2
  have heq : e.1 = s(u, v) := hlink.1
  have hadj : cubeSimpleGraph.Adj u v := by
    have hmem : e.1 ∈ cubeSimpleGraph.edgeSet := e.2
    rw [heq] at hmem; exact hmem
  rw [isAbnormalEdge_iff_ncard_eq_four isRegularOfDegree_cubeMultigraph cubeFiveColoring e,
    edgeColorUnion_eq_of_isLink cubeFiveColoring hlink,
    ← coe_cubeColorFinset u, ← coe_cubeColorFinset v, ← Finset.coe_union, Set.ncard_coe_finset,
    heq]
  exact cube_card_union_eq_four_iff u v hadj

/-- The abnormal edge set of `cubeMultigraph` under `cubeFiveColoring` has cardinality $2$. -/
theorem ncard_abnormalEdgeSet_cubeFiveColoring :
    (abnormalEdgeSet cubeMultigraph cubeFiveColoring).ncard = 2 := by
  have h01 : s((0 : Fin 8), 1) ∈ E(cubeMultigraph) := by change cubeSimpleGraph.Adj 0 1; decide
  have h23 : s((2 : Fin 8), 3) ∈ E(cubeMultigraph) := by change cubeSimpleGraph.Adj 2 3; decide
  let e₀₁ : E(cubeMultigraph) := ⟨s(0, 1), h01⟩
  let e₂₃ : E(cubeMultigraph) := ⟨s(2, 3), h23⟩
  have hset : abnormalEdgeSet cubeMultigraph cubeFiveColoring = {e₀₁, e₂₃} := by
    ext e
    rw [mem_abnormalEdgeSet, isAbnormalEdge_cubeFiveColoring_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, Subtype.ext_iff]
  have hne : e₀₁ ≠ e₂₃ := fun h ↦ by
    have hval : s((0 : Fin 8), 1) = s(2, 3) := congrArg Subtype.val h
    revert hval; decide
  rw [hset, Set.ncard_pair hne]

/-! ### Part 5: The $K_4$ diamond $2$-cut extension and existence of cubic graphs with $k \ge 2$
abnormal edges -/

/-- The complete multigraph $K_4$ on `Fin 4`. -/
def diamondK4 : Graph (Fin 4) (Sym2 (Fin 4)) :=
  Graph.ofSimpleGraph (SimpleGraph.completeGraph (Fin 4))

/-- `diamondK4` is loopless. -/
instance instLooplessDiamondK4 : diamondK4.Loopless := by
  dsimp [diamondK4]; infer_instance

/-- `V(diamondK4)` is finite. -/
instance instFiniteVertexSetDiamondK4 : Finite V(diamondK4) :=
  Set.toFinite V(diamondK4)

/-- `(SimpleGraph.completeGraph (Fin 4))` is $3$-regular. -/
private theorem isRegularOfDegree_completeGraph_fin_four :
    (SimpleGraph.completeGraph (Fin 4)).IsRegularOfDegree 3 := by intro v; revert v; decide

/-- `diamondK4` is $3$-regular (`diamondK4.IsRegularOfDegree 3`). -/
theorem isRegularOfDegree_diamondK4 : diamondK4.IsRegularOfDegree 3 :=
  Graph.isRegularOfDegree_ofSimpleGraph_iff.mpr isRegularOfDegree_completeGraph_fin_four

/-- `s(0, 1)` links `0` and `1` in `diamondK4`. -/
theorem isLink_diamondK4_zero_one : diamondK4.IsLink s(0, 1) 0 1 :=
  ⟨rfl, by change (SimpleGraph.completeGraph (Fin 4)).Adj 0 1; decide⟩

/-- Explicit $1$-factorization of $K_4$ into colors `{0, 1, 4} ⊆ Fin 5`:
- color `0` on `s(0, 1)` and `s(2, 3)`,
- color `1` on `s(0, 2)` and `s(1, 3)`, and
- color `4` on `s(0, 3)` and `s(1, 2)`. -/
def diamondK4ColorSym2 (e : Sym2 (Fin 4)) : Fin 5 :=
  if e = s(0, 1) ∨ e = s(2, 3) then 0
  else if e = s(0, 2) ∨ e = s(1, 3) then 1
  else 4

/-- Distinct edges of `completeGraph (Fin 4)` incident to a common vertex receive distinct colors
under `diamondK4ColorSym2`. -/
private theorem diamondK4ColorSym2_ne_of_adj :
    ∀ x y z : Fin 4, y ≠ z →
      (SimpleGraph.completeGraph (Fin 4)).Adj x y →
      (SimpleGraph.completeGraph (Fin 4)).Adj x z →
      diamondK4ColorSym2 s(x, y) ≠ diamondK4ColorSym2 s(x, z) := by decide

/-- Characterization of `diamondK4.Inc e x`. -/
private theorem diamondK4_inc_iff {e : Sym2 (Fin 4)} {x : Fin 4} :
    diamondK4.Inc e x ↔
      ∃ y : Fin 4, e = s(x, y) ∧ (SimpleGraph.completeGraph (Fin 4)).Adj x y := by
  simp only [Graph.Inc]
  refine exists_congr fun y ↦ ?_
  change (e = s(x, y) ∧ e ∈ (SimpleGraph.completeGraph (Fin 4)).edgeSet) ↔ _
  refine and_congr_right fun h ↦ ?_; rw [h, SimpleGraph.mem_edgeSet]

/-- The proper $5$-edge-coloring of `diamondK4` using colors `{0, 1, 4}`. -/
def diamondK4Coloring : diamondK4.EdgeColoring (Fin 5) :=
  Graph.EdgeColoring.mk (fun e ↦ diamondK4ColorSym2 e.1) (by
    intro e f x hef he hf
    obtain ⟨y, hey, hadjy⟩ := diamondK4_inc_iff.mp he
    obtain ⟨z, hfz, hadjz⟩ := diamondK4_inc_iff.mp hf
    have hyz : y ≠ z := fun h ↦ hef (Subtype.ext (by rw [hey, hfz, h]))
    rw [hey, hfz]; exact diamondK4ColorSym2_ne_of_adj x y z hyz hadjy hadjz)

/-- Pointwise evaluation of `diamondK4Coloring`. -/
@[simp]
theorem diamondK4Coloring_apply (e : E(diamondK4)) :
    diamondK4Coloring e = diamondK4ColorSym2 e.1 := by simp [diamondK4Coloring]

/-- Under `diamondK4Coloring`, the edge `s(0, 1)` has color `0`. -/
theorem diamondK4Coloring_zero_one :
    diamondK4Coloring ⟨s(0, 1), isLink_diamondK4_zero_one.edge_mem⟩ = 0 := by
  rw [diamondK4Coloring_apply]; decide

/-- Every vertex `w : Fin 4` of `diamondK4` has incident color set `{0, 1, 4}` under
`diamondK4Coloring`. -/
theorem incidentColorSet_diamondK4Coloring (w : Fin 4) :
    incidentColorSet diamondK4 diamondK4Coloring w = {0, 1, 4} := by
  have hmem : ∀ a : Fin 5,
      (∃ y : Fin 4, (SimpleGraph.completeGraph (Fin 4)).Adj w y ∧
        diamondK4ColorSym2 s(w, y) = a) ↔
      (a = 0 ∨ a = 1 ∨ a = 4) := by revert w; decide
  ext a
  simp only [mem_incidentColorSet, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [← hmem a]
  refine ⟨fun ⟨e, hinc, hcol⟩ ↦ ?_, fun ⟨y, hadj, hcol⟩ ↦ ?_⟩
  · obtain ⟨y, he, hadj⟩ := diamondK4_inc_iff.mp hinc
    exact ⟨y, hadj, by rw [← hcol, diamondK4Coloring_apply, he]⟩
  · have hmem_e : s(w, y) ∈ E(diamondK4) := by simpa [diamondK4] using hadj
    exact ⟨⟨s(w, y), hmem_e⟩, diamondK4_inc_iff.mpr ⟨y, rfl, hadj⟩,
      by simpa [diamondK4Coloring_apply] using hcol⟩

/-- Every edge of `diamondK4` is poor (and hence not abnormal) under `diamondK4Coloring`. -/
theorem not_isAbnormalEdge_diamondK4Coloring (e : E(diamondK4)) :
    ¬ IsAbnormalEdge diamondK4 diamondK4Coloring e := by
  obtain ⟨u, v, hlink⟩ := diamondK4.exists_isLink_of_mem_edgeSet e.2
  have hpoor : IsPoorEdge diamondK4 diamondK4Coloring e := by
    rw [isPoorEdge_iff_incidentColorSet_eq isRegularOfDegree_diamondK4 diamondK4Coloring hlink,
      incidentColorSet_diamondK4Coloring u, incidentColorSet_diamondK4Coloring v]
  rw [isAbnormalEdge_iff]; exact fun h ↦ h.1 hpoor

/-- Given a finite loopless cubic multigraph `G` with a proper $5$-edge-coloring `c` having
`1 ≤ (abnormalEdgeSet G c).ncard`, applying the $2$-cut connection with `diamondK4` produces a
finite loopless cubic multigraph `H` on `α ⊕ Fin 4` and a proper $5$-edge-coloring `cH` with
`(abnormalEdgeSet H cH).ncard = (abnormalEdgeSet G c).ncard + 1`. -/
theorem exists_diamond_twoCut_abnormalEdgeSet_ncard_succ
    {G : Graph α β} [G.Loopless] [Finite V(G)]
    (hG : G.IsRegularOfDegree 3) (c : G.EdgeColoring (Fin 5))
    (hpos : 1 ≤ (abnormalEdgeSet G c).ncard) :
    ∃ (H : Graph (α ⊕ Fin 4) ((β ⊕ Sym2 (Fin 4)) ⊕ Bool))
      (_ : H.Loopless) (_ : Finite V(H)),
      H.IsRegularOfDegree 3 ∧
        ∃ cH : H.EdgeColoring (Fin 5),
          (abnormalEdgeSet H cH).ncard = (abnormalEdgeSet G c).ncard + 1 := by
  classical
  have _ : Finite E(G) := finite_edgeSet_of_isRegularOfDegree hG
  obtain ⟨e₀, he₀⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (abnormalEdgeSet G c).ncard ≠ 0)
  have he₀_abn : IsAbnormalEdge G c e₀ := mem_abnormalEdgeSet.mp he₀
  obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet e₀.2
  obtain ⟨σ, hc₀, hcu, hcv⟩ := exists_perm_of_isAbnormalEdge hG c hlink he₀_abn
  let c' : G.EdgeColoring (Fin 5) := G.lineGraph.recolorOfEquiv σ c
  have habn_c' : abnormalEdgeSet G c' = abnormalEdgeSet G c := abnormalEdgeSet_recolorOfEquiv σ c
  let H := twoCutConnection G diamondK4 e₀.1 u v s(0, 1) 0 1
  have hH_reg : H.IsRegularOfDegree 3 :=
    isRegularOfDegree_twoCutConnection hG isRegularOfDegree_diamondK4 hlink
      isLink_diamondK4_zero_one
  let cH : H.EdgeColoring (Fin 5) :=
    twoCutEdgeColoring hlink isLink_diamondK4_zero_one c' diamondK4Coloring 0 hc₀
      diamondK4Coloring_zero_one
  have _ : Finite E(H) := finite_edgeSet_of_isRegularOfDegree hH_reg
  refine ⟨H, inferInstance, inferInstance, hH_reg, cH, ?_⟩
  let e_false : E(H) :=
    ⟨.inr false, (isLink_inr_false_twoCutConnection hlink isLink_diamondK4_zero_one).edge_mem⟩
  let e_true : E(H) :=
    ⟨.inr true, (isLink_inr_true_twoCutConnection hlink isLink_diamondK4_zero_one).edge_mem⟩
  have habn_false : e_false ∈ abnormalEdgeSet H cH := by
    rw [mem_abnormalEdgeSet, isAbnormalEdge_iff_ncard_eq_four hH_reg cH e_false,
      edgeColorUnion_eq_of_isLink cH
        (isLink_inr_false_twoCutConnection hlink isLink_diamondK4_zero_one),
      incidentColorSet_twoCutEdgeColoring_inl, incidentColorSet_twoCutEdgeColoring_inr,
      hcu, incidentColorSet_diamondK4Coloring 0]
    have hcoe : ((({0, 1, 2} : Finset (Fin 5)) ∪ {0, 1, 4} : Finset (Fin 5)) : Set (Fin 5)) =
        ({0, 1, 2} : Set (Fin 5)) ∪ {0, 1, 4} := by rw [Finset.coe_union]; simp
    rw [← hcoe, Set.ncard_coe_finset]; decide
  have habn_true : e_true ∈ abnormalEdgeSet H cH := by
    rw [mem_abnormalEdgeSet, isAbnormalEdge_iff_ncard_eq_four hH_reg cH e_true,
      edgeColorUnion_eq_of_isLink cH
        (isLink_inr_true_twoCutConnection hlink isLink_diamondK4_zero_one),
      incidentColorSet_twoCutEdgeColoring_inl, incidentColorSet_twoCutEdgeColoring_inr,
      hcv, incidentColorSet_diamondK4Coloring 1]
    have hcoe : ((({0, 1, 3} : Finset (Fin 5)) ∪ {0, 1, 4} : Finset (Fin 5)) : Set (Fin 5)) =
        ({0, 1, 3} : Set (Fin 5)) ∪ {0, 1, 4} := by rw [Finset.coe_union]; simp
    rw [← hcoe, Set.ncard_coe_finset]; decide
  have habn_inl_inl : ∀ (d : β) (hmem : .inl (.inl d) ∈ E(H)),
      (⟨.inl (.inl d), hmem⟩ : E(H)) ∈ abnormalEdgeSet H cH ↔
        (⟨d, (inl_inl_mem_edgeSet_twoCutConnection.mp hmem).2⟩ : E(G)) ∈
          abnormalEdgeSet G c' \ {e₀} := by
    intro d hmem
    obtain ⟨hne, hd_mem⟩ := inl_inl_mem_edgeSet_twoCutConnection.mp hmem
    have hne_sub : (⟨d, hd_mem⟩ : E(G)) ≠ e₀ := fun h ↦ hne (congrArg Subtype.val h)
    simp only [mem_abnormalEdgeSet, Set.mem_sdiff, Set.mem_singleton_iff, hne_sub,
      not_false_eq_true, and_true, isAbnormalEdge_iff_ncard_eq_four hH_reg cH,
      isAbnormalEdge_iff_ncard_eq_four hG c']
    rw [edgeColorUnion_twoCutEdgeColoring_inl_inl]
  have habn_inl_inr : ∀ (d : Sym2 (Fin 4)) (hmem : .inl (.inr d) ∈ E(H)),
      (⟨.inl (.inr d), hmem⟩ : E(H)) ∉ abnormalEdgeSet H cH := by
    intro d hmem
    rw [mem_abnormalEdgeSet, isAbnormalEdge_iff_ncard_eq_four hH_reg cH,
      edgeColorUnion_twoCutEdgeColoring_inl_inr,
      ← isAbnormalEdge_iff_ncard_eq_four isRegularOfDegree_diamondK4 diamondK4Coloring]
    exact not_isAbnormalEdge_diamondK4Coloring
      ⟨d, (inl_inr_mem_edgeSet_twoCutConnection.mp hmem).2⟩
  let S₁ : Set E(H) :=
    {e : E(H) | ∃ d : E(G), d ∈ abnormalEdgeSet G c' \ {e₀} ∧ e.1 = .inl (.inl d.1)}
  let S₂ : Set E(H) := {e_false, e_true}
  have hunion : abnormalEdgeSet H cH = S₁ ∪ S₂ := by
    ext ⟨e, hmem⟩
    simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Subtype.ext_iff]
    rcases e with (d₁ | d₂) | (_ | _)
    · simp only [habn_inl_inl d₁ hmem, Sum.inl.injEq, reduceCtorEq, or_self, or_false]
      obtain ⟨_, hd₁_mem⟩ := inl_inl_mem_edgeSet_twoCutConnection.mp hmem
      refine ⟨fun h ↦ ⟨⟨d₁, hd₁_mem⟩, h, rfl⟩, ?_⟩
      rintro ⟨⟨_, _⟩, hmem', rfl⟩; exact hmem'
    · simp [habn_inl_inr d₂ hmem]
    · simp [e_false, habn_false]
    · simp [e_true, habn_true]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Set.disjoint_left]; rintro e ⟨_, _, he⟩ (rfl | rfl) <;> nomatch he
  let φ : E(G) → (β ⊕ Sym2 (Fin 4)) ⊕ Bool := fun d ↦ .inl (.inl d.1)
  have hφ_inj : Function.Injective φ := fun _ _ h ↦
    Subtype.ext (Sum.inl_injective (Sum.inl_injective h))
  have hS₁_img : Subtype.val '' S₁ = φ '' (abnormalEdgeSet G c' \ {e₀}) := by
    ext e
    simp only [S₁, φ, Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨eH, ⟨d, hd_mem, heH⟩, rfl⟩; exact ⟨d, hd_mem, heH.symm⟩
    · rintro ⟨d, hd_abn, rfl⟩
      have hne : d.1 ≠ e₀.1 := fun h ↦ hd_abn.2 (Subtype.ext h)
      have hmem_H : .inl (.inl d.1) ∈ E(H) :=
        inl_inl_mem_edgeSet_twoCutConnection.mpr ⟨hne, d.2⟩
      exact ⟨⟨.inl (.inl d.1), hmem_H⟩, ⟨d, hd_abn, rfl⟩, rfl⟩
  have hS₁_card : S₁.ncard = (abnormalEdgeSet G c).ncard - 1 := by
    have h1 : S₁.ncard = (Subtype.val '' S₁).ncard :=
      (Set.ncard_image_of_injective S₁ Subtype.val_injective).symm
    rw [h1, hS₁_img, Set.ncard_image_of_injective _ hφ_inj, habn_c']
    have hdiff := Set.ncard_sdiff_singleton_add_one he₀ (Set.toFinite (abnormalEdgeSet G c))
    omega
  have hS₂_card : S₂.ncard = 2 := by
    have hne : e_false ≠ e_true := fun h ↦ by
      have : (.inr false : (β ⊕ Sym2 (Fin 4)) ⊕ Bool) = .inr true := congrArg Subtype.val h
      nomatch this
    exact Set.ncard_pair hne
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite S₁) (Set.toFinite S₂), hS₁_card, hS₂_card]
  omega

/-- `Sym2 γ` is finite whenever `γ` is finite. -/
private local instance instFiniteSym2 {γ : Type*} [Finite γ] : Finite (Sym2 γ) :=
  Finite.of_surjective (fun p : γ × γ ↦ s(p.1, p.2)) fun z ↦
    Sym2.ind (fun a b ↦ ⟨(a, b), rfl⟩) z

/-- `γ₁ ⊕ γ₂` is finite whenever `γ₁` and `γ₂` are finite. -/
private local instance instFiniteSum {γ₁ γ₂ : Type*} [Finite γ₁] [Finite γ₂] :
    Finite (γ₁ ⊕ γ₂) := by
  cases nonempty_fintype γ₁; cases nonempty_fintype γ₂; infer_instance

/-- Auxiliary induction theorem producing a finite-carrier loopless cubic multigraph with a proper
$5$-edge-coloring having `m + 2` abnormal edges for every `m : ℕ`. -/
private theorem exists_finite_carrier_cubic_abnormalEdgeSet_ncard_add_two (m : ℕ) :
    ∃ (α : Type) (β : Type) (_ : Finite α) (_ : Finite β)
      (G : Graph α β) (_ : G.Loopless) (_ : Finite V(G)),
      G.IsRegularOfDegree 3 ∧
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard = m + 2 := by
  induction m with
  | zero =>
    exact ⟨Fin 8, Sym2 (Fin 8), inferInstance, inferInstance, cubeMultigraph, inferInstance,
      inferInstance, isRegularOfDegree_cubeMultigraph, cubeFiveColoring,
      ncard_abnormalEdgeSet_cubeFiveColoring⟩
  | succ m ih =>
    rcases ih with ⟨α, β, hα, hβ, G, hloop, hfinV, hG, c, hcard⟩
    have _ : Finite α := hα
    have _ : Finite β := hβ
    have hpos : 1 ≤ (abnormalEdgeSet G c).ncard := by omega
    obtain ⟨H, hH_loop, hH_finV, hH_reg, cH, hcard_H⟩ :=
      exists_diamond_twoCut_abnormalEdgeSet_ncard_succ hG c hpos
    exact ⟨α ⊕ Fin 4, (β ⊕ Sym2 (Fin 4)) ⊕ Bool, inferInstance, inferInstance,
      H, hH_loop, hH_finV, hH_reg, cH, by omega⟩

/-- For every integer $k \ge 2$, there exists a finite loopless cubic multigraph admitting a proper
$5$-edge-coloring with exactly $k$ abnormal edges. -/
theorem exists_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (α : Type) (β : Type) (G : Graph α β) (_ : G.Loopless) (_ : Finite V(G)),
      G.IsRegularOfDegree 3 ∧
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard = k := by
  obtain ⟨α, β, _, _, G, hloop, hfinV, hG, c, hcard⟩ :=
    exists_finite_carrier_cubic_abnormalEdgeSet_ncard_add_two (k - 2)
  exact ⟨α, β, G, hloop, hfinV, hG, c, by omega⟩

/-- Pushforward of a multigraph `G : Graph α β` along embeddings `fV : α ↪ α'` and `fE : β ↪ β'`. -/
private def mapEmbeddings {α' β' : Type*} (G : Graph α β) (fV : α ↪ α') (fE : β ↪ β') :
    Graph α' β' where
  vertexSet := fV '' V(G)
  IsLink e' u' v' := ∃ e u v, G.IsLink e u v ∧ e' = fE e ∧ u' = fV u ∧ v' = fV v
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    rcases h with ⟨e, u, v, h, rfl, rfl, rfl⟩
    exact ⟨e, v, u, h.symm, rfl, rfl, rfl⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁' h₂' := by
    rcases h₁' with ⟨e₁, u₁, v₁, h₁, he₁, rfl, rfl⟩
    rcases h₂' with ⟨e₂, u₂, v₂, h₂, he₂, rfl, rfl⟩
    cases fE.injective (he₁.symm.trans he₂)
    rcases h₁.left_eq_or_eq h₂ with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
  left_mem_of_isLink _ _ _ h := by rcases h with ⟨_, u, _, h, _, rfl, _⟩; exact ⟨u, h.left_mem, rfl⟩

/-- If `G` is loopless, then `mapEmbeddings G fV fE` is loopless. -/
private instance instLooplessMapEmbeddings {α' β' : Type*} (G : Graph α β) [G.Loopless]
    (fV : α ↪ α') (fE : β ↪ β') : (mapEmbeddings G fV fE).Loopless where
  not_isLoopAt _ _ h := by
    rcases h with ⟨_, u, v, h, _, hu, hv⟩
    exact h.ne (fV.injective (hu.symm.trans hv))

/-- If `V(G)` is finite, then `V(mapEmbeddings G fV fE)` is finite. -/
private instance instFiniteVertexSetMapEmbeddings {α' β' : Type*} (G : Graph α β) [Finite V(G)]
    (fV : α ↪ α') (fE : β ↪ β') : Finite V(mapEmbeddings G fV fE) := by
  change Finite (fV '' V(G)); exact ((Set.toFinite V(G)).image fV).to_subtype

/-- An edge `e'` belongs to `E(mapEmbeddings G fV fE)` if and only if `e' ∈ fE '' E(G)`. -/
private theorem mem_edgeSet_mapEmbeddings_iff {α' β' : Type*} {G : Graph α β}
    {fV : α ↪ α'} {fE : β ↪ β'} {e' : β'} :
    e' ∈ E(mapEmbeddings G fV fE) ↔ ∃ e ∈ E(G), fE e = e' := by
  simp only [Graph.edge_mem_iff_exists_isLink, mapEmbeddings]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, e, u, v, h, rfl, _, _⟩; exact ⟨e, ⟨u, v, h⟩, rfl⟩
  · rintro ⟨e, ⟨u, v, h⟩, rfl⟩; exact ⟨fV u, fV v, e, u, v, h, rfl, rfl, rfl⟩

/-- `mapEmbeddings G fV fE` preserves `k`-regularity. -/
private theorem isRegularOfDegree_mapEmbeddings {α' β' : Type*} {G : Graph α β} {k : ℕ}
    (hG : G.IsRegularOfDegree k) (fV : α ↪ α') (fE : β ↪ β') :
    (mapEmbeddings G fV fE).IsRegularOfDegree k := by
  rw [Graph.isRegularOfDegree_def]
  intro z hz; rcases hz with ⟨x, hx, rfl⟩
  have hset : (mapEmbeddings G fV fE).incidenceSet (fV x) = fE '' G.incidenceSet x := by
    ext e'
    simp only [Graph.mem_incidenceSet, Graph.Inc, mapEmbeddings, Set.mem_image]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, e, u, v, h, rfl, hu, _⟩; exact ⟨e, ⟨v, fV.injective hu ▸ h⟩, rfl⟩
    · rintro ⟨e, ⟨v, h⟩, rfl⟩; exact ⟨fV v, e, x, v, h, rfl, rfl, rfl⟩
  rw [hset, fE.injective.injOn.encard_image, Graph.isRegularOfDegree_def.mp hG x hx]

/-- Equivalence `E(G) ≃ E(mapEmbeddings G fV fE)` induced by `fE`. -/
private noncomputable def edgeEquivMapEmbeddings {α' β' : Type*} (G : Graph α β)
    (fV : α ↪ α') (fE : β ↪ β') : E(G) ≃ E(mapEmbeddings G fV fE) where
  toFun e := ⟨fE e.1, mem_edgeSet_mapEmbeddings_iff.mpr ⟨e.1, e.2, rfl⟩⟩
  invFun e' :=
    have h : ∃ e ∈ E(G), fE e = e'.1 := mem_edgeSet_mapEmbeddings_iff.mp e'.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  left_inv e := by
    ext; dsimp
    have h : ∃ d ∈ E(G), fE d = fE e.1 := ⟨e.1, e.2, rfl⟩
    exact fE.injective (Classical.choose_spec h).2
  right_inv e' := by
    ext; dsimp
    have h : ∃ d ∈ E(G), fE d = e'.1 := mem_edgeSet_mapEmbeddings_iff.mp e'.2
    exact (Classical.choose_spec h).2

/-- Pushforward of an edge-coloring `c : G.EdgeColoring C` to `mapEmbeddings G fV fE` preserving
`(abnormalEdgeSet · ·).ncard`. -/
private theorem exists_edgeColoring_mapEmbeddings {α' β' : Type*} {G : Graph α β}
    (fV : α ↪ α') (fE : β ↪ β') (c : G.EdgeColoring C) :
    ∃ c' : (mapEmbeddings G fV fE).EdgeColoring C,
      (abnormalEdgeSet (mapEmbeddings G fV fE) c').ncard = (abnormalEdgeSet G c).ncard := by
  let G' := mapEmbeddings G fV fE
  let eqE := edgeEquivMapEmbeddings G fV fE
  have hinc_iff : ∀ (e : E(G)) (u : α), G'.Inc (eqE e).1 (fV u) ↔ G.Inc e.1 u := by
    intro e u
    simp only [G', eqE, edgeEquivMapEmbeddings, Graph.Inc, mapEmbeddings]
    exact ⟨fun ⟨_, d, x, y, h, hd, hx, _⟩ ↦ ⟨y, fE.injective hd ▸ fV.injective hx ▸ h⟩,
      fun ⟨y, h⟩ ↦ ⟨fV y, e.1, u, y, h, rfl, rfl, rfl⟩⟩
  let c' : G'.EdgeColoring C :=
    Graph.EdgeColoring.mk (fun e' ↦ c (eqE.symm e')) (by
      intro e' f' v' hef he hf hcol
      rcases he with ⟨w', d, u, v, hlink, he', rfl, rfl⟩
      have he_G : G.Inc (eqE.symm e').1 u := by
        rw [← hinc_iff (eqE.symm e') u, eqE.apply_symm_apply]
        exact ⟨fV v, d, u, v, hlink, he', rfl, rfl⟩
      have hf_G : G.Inc (eqE.symm f').1 u := by
        rw [← hinc_iff (eqE.symm f') u, eqE.apply_symm_apply]; exact hf
      exact c.ne_of_inc (eqE.symm.injective.ne hef) he_G hf_G hcol)
  have hc'_apply : ∀ e' : E(G'), c' e' = c (eqE.symm e') := fun _ ↦ by simp [c']
  have hcol_set : ∀ u : α, incidentColorSet G' c' (fV u) = incidentColorSet G c u := by
    intro u; ext a
    simp only [mem_incidentColorSet, hc'_apply]
    refine ⟨fun ⟨e', he', h⟩ ↦ ⟨eqE.symm e', ?_, h⟩,
      fun ⟨e, he, h⟩ ↦ ⟨eqE e, (hinc_iff e u).mpr he, by rwa [eqE.symm_apply_apply]⟩⟩
    rwa [← hinc_iff (eqE.symm e') u, eqE.apply_symm_apply]
  have hunion : ∀ e : E(G), edgeColorUnion G' c' (eqE e) = edgeColorUnion G c e := by
    intro e
    obtain ⟨u, v, hlink⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hlink' : G'.IsLink (eqE e).1 (fV u) (fV v) := ⟨e.1, u, v, hlink, rfl, rfl, rfl⟩
    rw [edgeColorUnion_eq_of_isLink c' hlink', edgeColorUnion_eq_of_isLink c hlink,
      hcol_set u, hcol_set v]
  have habn : abnormalEdgeSet G' c' = eqE '' abnormalEdgeSet G c := by
    ext e'
    simp only [mem_abnormalEdgeSet, isAbnormalEdge_iff, isPoorEdge_iff, isRichEdge_iff,
      Set.mem_image]
    refine ⟨fun h ↦ ⟨eqE.symm e', ?_, eqE.apply_symm_apply e'⟩, ?_⟩
    · have heq := hunion (eqE.symm e')
      rw [eqE.apply_symm_apply] at heq; rwa [← heq]
    · rintro ⟨e, h, rfl⟩; rwa [hunion e]
  exact ⟨c', by rw [habn, Set.ncard_image_of_injective _ eqE.injective]⟩

/-- For every integer $k \ge 2$, there exists a finite loopless cubic multigraph `G : Graph ℕ ℕ` on
the fixed vertex and edge carrier `ℕ` admitting a proper $5$-edge-coloring with exactly $k$
abnormal edges. -/
theorem exists_nat_cubic_edgeColoring_five_ncard_abnormalEdgeSet_eq {k : ℕ} (hk : 2 ≤ k) :
    ∃ (G : Graph ℕ ℕ) (_ : G.Loopless) (_ : Finite V(G)),
      G.IsRegularOfDegree 3 ∧
        ∃ c : G.EdgeColoring (Fin 5), (abnormalEdgeSet G c).ncard = k := by
  obtain ⟨α, β, hα, hβ, G₀, hloop₀, hfinV₀, hG₀, c₀, hcard₀⟩ :=
    exists_finite_carrier_cubic_abnormalEdgeSet_ncard_add_two (k - 2)
  let fV : α ↪ ℕ := (@Finite.equivFin α hα).toEmbedding.trans Fin.valEmbedding
  let fE : β ↪ ℕ := (@Finite.equivFin β hβ).toEmbedding.trans Fin.valEmbedding
  obtain ⟨c, hcard⟩ := exists_edgeColoring_mapEmbeddings fV fE c₀
  exact ⟨mapEmbeddings G₀ fV fE, inferInstance, inferInstance,
    isRegularOfDegree_mapEmbeddings hG₀ fV fE, c, by omega⟩

end Papers.arxiv_2104_09241
