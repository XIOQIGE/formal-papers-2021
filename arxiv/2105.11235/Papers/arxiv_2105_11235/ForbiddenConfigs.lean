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

public import Papers.arxiv_2105_11235.Defs
public import Papers.arxiv_2105_11235.PlanarSurgery
public import Papers.arxiv_2105_11235.Recoloring

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Forbidden Configurations in Minimal Counterexamples (`arXiv:2105.11235v1`)

Establishes the structural properties and all 14 forbidden-configuration claims of Section 3.1
(`forbidden_configurations.tex`) of `arXiv:2105.11235v1` for a minimal counterexample `G` to
$\chi_2(G) \le 3\Delta + 4$.
-/

public section

open Equiv Equiv.Perm Finset SimpleGraph

namespace Papers.arxiv_2105_11235

/-! ### 1. Basic Bounds, Connectivity, and Minimum Degree (Claims 1.1–1.2) -/

section ConnectivityAndMinDegree

private theorem card_edgeFinset_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).edgeFinset.card ≤ G.edgeFinset.card := by
  classical
  rw [← Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
  refine Finset.card_le_card fun e he ↦ ?_
  rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
  induction e₀ with | h a b => simpa using he₀

private theorem maxDegree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableRel (G.induce S).Adj] :
    (G.induce S).maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun a ↦ ?_
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree,
    ← Finset.card_image_of_injective _ Subtype.val_injective]
  refine (Finset.card_le_card fun w hw ↦ ?_).trans
    ((G.card_neighborFinset_eq_degree a.1).le.trans (G.degree_le_maxDegree a.1))
  rcases Finset.mem_image.mp hw with ⟨b, hb, rfl⟩
  rw [SimpleGraph.mem_neighborFinset] at hb ⊢
  exact hb

private theorem card_add_edgeFinset_induce_lt_of_notMem {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Set V} {z : V} (hz : z ∉ S)
    [Fintype S] [DecidableRel (G.induce S).Adj] :
    Fintype.card S + (G.induce S).edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
  have hcard : Fintype.card S < Fintype.card V := by
    classical
    have hle : (Finset.univ.image (Subtype.val : S → V)).card ≤ (Finset.univ.erase z).card :=
      Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hz (h ▸ a.2), Finset.mem_univ a.1⟩
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at hle
    exact hle.trans_lt (by rw [← Finset.card_univ]; exact Finset.card_erase_lt_of_mem (mem_univ z))
  have hedge := card_edgeFinset_induce_le G S
  omega

/-- Single-vertex surgery contradiction for `IsMinimalCounterexample`: if a modified graph `G'` on
`({v}ᶜ : Set V)` is Wagner-planar, has `G'.maxDegree ≤ Δ`, strictly smaller `|V| + |E|`, and
preserves `distLeTwo` on `{v}ᶜ`, while `(distTwoSphere G v).card < 3 * Δ + 4`, we get `False`. -/
private theorem IsMinimalCounterexample.not_sphere_lt_of_punctured {Δ : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {v : V} (G' : SimpleGraph ({v}ᶜ : Set V))
    (hpl : G'.IsWagnerPlanar)
    (hmax : ∀ [Fintype ({v}ᶜ : Set V)] [DecidableRel G'.Adj], G'.maxDegree ≤ Δ)
    (hlt : ∀ [Fintype ({v}ᶜ : Set V)] [DecidableRel G'.Adj],
      Fintype.card ({v}ᶜ : Set V) + G'.edgeFinset.card < Fintype.card V + G.edgeFinset.card)
    (hdist : ∀ ⦃x y : ({v}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y)
    (hsphere : (distTwoSphere G v).card < 3 * Δ + 4) : False := by
  classical
  exact hG.2.2.1
    (exists_colorable_of_punctured_graph G' (hG.colorable_of_lt hpl hmax hlt) hdist hsphere)

/-- Deleting an existing edge `G.Adj u v` from a minimal counterexample produces a `(3 * Δ + 4)`-
distance-2 colorable graph. -/
private theorem IsMinimalCounterexample.colorable_deleteEdge {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) {u v : V}
    (huv : G.Adj u v) :
    ((G.deleteEdges ({s(u, v)} : Set (Sym2 V))).graphPower 2).Colorable (3 * Δ + 4) := by
  classical
  exact hG.colorable_of_lt (isWagnerPlanar_deleteEdges hG.1 _)
    ((maxDegree_deleteEdges_le G _).trans hG.2.1) (card_add_edgeFinset_deleteEdge_lt huv)

/-- A minimal counterexample has at least `4` vertices (`4 ≤ Fintype.card V`). -/
theorem IsMinimalCounterexample.four_le_card {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) :
    4 ≤ Fintype.card V := by
  by_contra hlt
  exact hG.2.2.1 ((G.graphPower 2).colorable_of_fintype.mono (by omega))

/-- A minimal counterexample to $\chi_2(G) \le 3\Delta + 4$ satisfies `4 ≤ Δ`. -/
theorem IsMinimalCounterexample.four_le_param {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) :
    4 ≤ Δ := by
  classical
  by_contra hlt
  have hle3 : Δ ≤ 3 := by omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by have := hG.four_le_card; omega)
  let v₀ : V := Classical.arbitrary V
  by_cases hdeg1 : ∃ v : V, G.degree v ≤ 1
  · obtain ⟨v, hv⟩ := hdeg1
    have hsphere : (distTwoSphere G v).card < 3 * Δ + 4 := by
      have hb := card_distTwoSphere_le_degree_mul hG.2.1 v
      have hmul := Nat.mul_le_mul_right Δ hv; omega
    exact hG.not_sphere_lt_of_punctured (G.induce ({v}ᶜ : Set V))
      (isWagnerPlanar_deleteVertex hG.1 v)
      ((maxDegree_deleteVertex_le G v).trans hG.2.1) (card_add_edgeFinset_deleteVertex_lt G v)
      (fun _ _ hxy hd ↦ distLeTwo_induce_compl_of_degree_le_one hv hxy hd) hsphere
  · push Not at hdeg1
    have hnot2 : ∀ w : V, G.degree w ≠ 2 := fun w hw2 ↦ by
      obtain ⟨u₁, hu₁_mem⟩ : (G.neighborFinset w).Nonempty := by
        rw [← Finset.card_pos, G.card_neighborFinset_eq_degree]; omega
      have hu₁ : G.Adj w u₁ := (G.mem_neighborFinset w u₁).mp hu₁_mem
      let Sw : Finset V := (G.neighborFinset w).erase u₁
      have hSw_sub : ∀ y ∈ Sw, G.Adj w y := fun y hy ↦
        (G.mem_neighborFinset w y).mp (Finset.mem_erase.mp hy).2
      have hSw_card : Sw.card = 1 := by
        rw [Finset.card_erase_of_mem hu₁_mem, G.card_neighborFinset_eq_degree, hw2]
      have hu₁_pos := hdeg1 u₁
      have hu₁_le := (G.degree_le_maxDegree u₁).trans hG.2.1
      have hsphere : (distTwoSphere G w).card < 3 * Δ + 4 := by
        have hb := card_distTwoSphere_le_degree_mul hG.2.1 w; rw [hw2] at hb; omega
      exact hG.not_sphere_lt_of_punctured (starAddEdgesGraph G w u₁ Sw)
        (isWagnerPlanar_starAddEdgesGraph hG.1 hu₁ hSw_sub)
        (maxDegree_starAddEdgesGraph_le hG.2.1 hu₁ hSw_sub (by omega))
        (card_add_edgeFinset_starAddEdgesGraph_lt G w u₁ Sw (by omega))
        (fun _ _ _ hd ↦ distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem hu₁
          (fun y hwy hyx ↦
            Or.inr (Finset.mem_erase.mpr ⟨hyx, (G.mem_neighborFinset w y).mpr hwy⟩)) hd)
        hsphere
    have hall3 : ∀ w : V, G.degree w = 3 := fun w ↦ by
      have := hdeg1 w; have := hnot2 w; have := (G.degree_le_maxDegree w).trans hG.2.1; omega
    have hΔ3 : Δ = 3 := by have := hall3 v₀; have := (G.degree_le_maxDegree v₀).trans hG.2.1; omega
    obtain ⟨v₁, hv₁_mem⟩ : (G.neighborFinset v₀).Nonempty := by
      rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hall3 v₀]; decide
    have hv₁ : G.Adj v₀ v₁ := (G.mem_neighborFinset v₀ v₁).mp hv₁_mem
    have hs₀ : (distTwoSphere G v₀).card ≤ 9 := by
      have hb := card_distTwoSphere_le_degree_mul hG.2.1 v₀; rwa [hall3 v₀, hΔ3] at hb
    have hs₁ : (distTwoSphere G v₁).card ≤ 9 := by
      have hb := card_distTwoSphere_le_degree_mul hG.2.1 v₁; rwa [hall3 v₁, hΔ3] at hb
    exact hG.2.2.1 (exists_colorable_of_deleteEdge_sphere_lt hv₁
      (hG.colorable_deleteEdge hv₁) (by omega) (by omega))

/-- Every minimal counterexample is connected. -/
theorem IsMinimalCounterexample.connected {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) :
    G.Connected := by
  classical
  rw [connected_iff]
  refine ⟨fun u v ↦ by_contra fun hnr ↦ ?_,
    Fintype.card_pos_iff.mp (by have := hG.four_le_card; omega)⟩
  let A : Set V := {x : V | G.Reachable u x}
  have hno_edge : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → ¬ G.Adj a b := fun _ _ ha hb hab ↦
    hb (ha.trans hab.reachable)
  have hcolA := hG.colorable_of_lt (hG.1.of_isMinor (G.isMinor_induce A))
    ((maxDegree_induce_le G A).trans hG.2.1) (card_add_edgeFinset_induce_lt_of_notMem G hnr)
  have hcolB := hG.colorable_of_lt (hG.1.of_isMinor (G.isMinor_induce Aᶜ))
    ((maxDegree_induce_le G Aᶜ).trans hG.2.1)
    (card_add_edgeFinset_induce_lt_of_notMem G (S := Aᶜ) (z := u)
      (fun h ↦ h (Reachable.refl u)))
  obtain ⟨cA, hcA⟩ := (colorable_graphPower_two_iff (G.induce A) (3 * Δ + 4)).mp hcolA
  obtain ⟨cB, hcB⟩ := (colorable_graphPower_two_iff (G.induce Aᶜ) (3 * Δ + 4)).mp hcolB
  rw [isProperDistTwoColoring_iff] at hcA hcB
  refine hG.2.2.1 ((colorable_graphPower_two_iff G (3 * Δ + 4)).mpr
    ⟨fun x ↦ if hx : x ∈ A then cA ⟨x, hx⟩ else cB ⟨x, hx⟩,
      (isProperDistTwoColoring_iff G (3 * Δ + 4) _).mpr fun x y hxy hd ↦ ?_⟩)
  have hsame : x ∈ A ↔ y ∈ A := by
    rcases hd with rfl | hadj | ⟨w, hxw, hwy⟩
    · exact Iff.rfl
    · exact ⟨fun hx ↦ by_contra fun hy ↦ hno_edge hx hy hadj,
        fun hy ↦ by_contra fun hx ↦ hno_edge hy hx hadj.symm⟩
    · exact ⟨fun hx ↦ by_contra fun hy ↦
        if hw : w ∈ A then hno_edge hw hy hwy else hno_edge hx hw hxw,
        fun hy ↦ by_contra fun hx ↦
          if hw : w ∈ A then hno_edge hw hx hxw.symm else hno_edge hy hw hwy.symm⟩
  by_cases hx : x ∈ A
  · have hy : y ∈ A := hsame.mp hx
    simp only [hx, hy, ↓reduceDIte]
    refine hcA (fun h ↦ hxy (congrArg Subtype.val h)) ?_
    rcases hd with rfl | hadj | ⟨w, hxw, hwy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr ⟨⟨w, by_contra fun hw ↦ hno_edge hx hw hxw⟩, hxw, hwy⟩)
  · have hy : y ∉ A := fun hy ↦ hx (hsame.mpr hy)
    simp only [hx, hy, ↓reduceDIte]
    refine hcB (fun h ↦ hxy (congrArg Subtype.val h)) ?_
    rcases hd with rfl | hadj | ⟨w, hxw, hwy⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hadj)
    · exact Or.inr (Or.inr ⟨⟨w, fun hwA ↦ hx (hwA.trans hxw.symm.reachable)⟩, hxw, hwy⟩)

/-- **Claim 1.1 (`clm:2connected`).** Every minimal counterexample `G` is `2`-vertex-connected. -/
theorem IsMinimalCounterexample.isVertexConnected_two {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) :
    G.IsVertexConnected 2 := by
  classical
  rw [isVertexConnected_two_iff]
  refine ⟨by rw [ENat.card_eq_coe_fintype_card]; have := hG.four_le_card; exact_mod_cast (by omega),
    hG.connected, fun v hcut ↦ ?_⟩
  obtain ⟨u, w, huv, hwv, _, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
  let Gv := G.induce ({v}ᶜ : Set V)
  let C : Set V := {x : V | ∃ hx : x ≠ v, Gv.Reachable ⟨u, huv⟩ ⟨x, hx⟩}
  let A : Set V := C ∪ {v}
  let B : Set V := Cᶜ
  have hwA : w ∉ A := by
    rintro (⟨_, hr⟩ | rfl)
    · obtain ⟨p, hp⟩ := reachable_induce_iff.mp hr; exact hp v (hall p) rfl
    · exact hwv rfl
  have huB : u ∉ B := fun h ↦ h ⟨huv, Reachable.refl _⟩
  have hAB_union : A ∪ B = Set.univ := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]
    exact if hx : x ∈ C then Or.inl (Or.inl hx) else Or.inr hx
  have hAB_inter : A ∩ B = {v} := by
    ext x; simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_compl_iff]
    refine ⟨fun ⟨hA, hnC⟩ ↦ hA.resolve_left hnC, fun hxv ↦ ?_⟩
    subst hxv; exact ⟨Or.inr rfl, fun ⟨hne, _⟩ ↦ hne rfl⟩
  have hno_cross : ∀ ⦃a b : V⦄, a ∈ A \ {v} → b ∈ B \ {v} → ¬ G.Adj a b := by
    rintro a b ⟨haA, hav⟩ ⟨hbB, hbv⟩ hab
    obtain ⟨_, hr⟩ := haA.resolve_right hav
    exact hbB ⟨hbv, hr.trans (SimpleGraph.Adj.reachable (G := Gv) hab)⟩
  have hcolA := hG.colorable_of_lt (hG.1.of_isMinor (G.isMinor_induce A))
    ((maxDegree_induce_le G A).trans hG.2.1) (card_add_edgeFinset_induce_lt_of_notMem G hwA)
  have hcolB := hG.colorable_of_lt (hG.1.of_isMinor (G.isMinor_induce B))
    ((maxDegree_induce_le G B).trans hG.2.1) (card_add_edgeFinset_induce_lt_of_notMem G huB)
  exact hG.2.2.1 (colorable_graphPower_two_of_cutvertex_maxDegree hG.2.1 hAB_union hAB_inter
    hno_cross hcolA hcolB)

/-- **Claim 1.2 (`delta3`).** Every vertex of a minimal counterexample `G` has degree at least `3`
($\delta(G) \ge 3$). -/
theorem IsMinimalCounterexample.three_le_degree {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) (v : V) :
    3 ≤ G.degree v := by
  classical
  obtain ⟨v₁, v₂, h12, hv₁, hv₂⟩ :=
    exists_two_adj_of_isVertexConnected_two hG.isVertexConnected_two v
  have hsub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset v :=
    Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset v v₁).mpr hv₁,
      Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v v₂).mpr hv₂)⟩
  have h2le : 2 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    simpa [Finset.card_pair h12] using Finset.card_le_card hsub
  by_contra hlt
  have hdeg2 : G.degree v = 2 := by omega
  have heq : G.neighborFinset v = {v₁, v₂} :=
    (Finset.eq_of_subset_of_card_le hsub
      (by rw [G.card_neighborFinset_eq_degree, hdeg2, Finset.card_pair h12])).symm
  have hb := card_distTwoSphere_le_degree_mul hG.2.1 v; rw [hdeg2] at hb
  exact hG.not_sphere_lt_of_punctured (starAddEdgesGraph G v v₁ {v₂})
    (isWagnerPlanar_deleteVertex_addEdge hG.1 hv₁ hv₂)
    (maxDegree_deleteVertex_addEdge_le hG.2.1 hv₁ hv₂)
    (card_add_edgeFinset_starAddEdgesGraph_lt G v v₁ {v₂} (by simp [hdeg2]))
    (fun _ _ _ hd ↦ distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem hv₁
      (fun y hvy hy₁ ↦ (Finset.mem_insert.mp (heq ▸ (G.mem_neighborFinset v y).mpr hvy)).elim
        (fun h ↦ (hy₁ h).elim) Or.inr) hd)
    (by omega)

end ConnectivityAndMinDegree

/-! ### 2. `3`-Vertices, `4`-Vertices, Weird Faces, and Fans (Claims 1.3–1.9) -/

section ThreeAndFourVertices

private theorem exists_eq_pair_of_card_two {α : Type*} [DecidableEq α] {s : Finset α}
    (hs : s.card = 2) : ∃ a b : α, a ≠ b ∧ s = {a, b} := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs; exact ⟨a, b, hab, rfl⟩

private theorem sum_degree_sdiff_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ} (hΔ : G.maxDegree ≤ Δ) {v : V}
    {T : Finset V} (hT : T ⊆ G.neighborFinset v) :
    ∑ x ∈ G.neighborFinset v, G.degree x ≤
      (∑ x ∈ T, G.degree x) + (G.degree v - T.card) * Δ := by
  classical
  have hsplit := (Finset.sum_sdiff hT (f := fun x ↦ G.degree x)).symm
  have hle : ∑ x ∈ G.neighborFinset v \ T, G.degree x ≤ (G.neighborFinset v \ T).card * Δ := by
    simpa using Finset.sum_le_sum fun x (_ : x ∈ G.neighborFinset v \ T) ↦
      (G.degree_le_maxDegree x).trans hΔ
  rw [Finset.card_sdiff_of_subset hT, G.card_neighborFinset_eq_degree] at hle; omega

/-- Boundary characterization of a `4`-face in a `2`-vertex-connected graph: the four vertices
`d.fst`, `(P.facePerm d).fst`, `(P.facePerm (P.facePerm d)).fst`, and `(P.facePerm⁻¹ d).fst` are
pairwise distinct and cyclically adjacent. -/
private theorem four_face_cycle {V : Type*} [Finite V] {G : SimpleGraph V}
    (P : PlanarRotation G) (h2 : G.IsVertexConnected 2) {d : G.Dart} (hd : IsFourFace P d) :
    let v₀ := d.fst
    let v₁ := (P.facePerm d).fst
    let v₂ := (P.facePerm (P.facePerm d)).fst
    let v₃ := (P.facePerm⁻¹ d).fst
    v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      G.Adj v₀ v₁ ∧ G.Adj v₁ v₂ ∧ G.Adj v₂ v₃ ∧ G.Adj v₃ v₀ ∧ v₃ = d.snd := by
  dsimp only
  have hper : Function.minimalPeriod P.facePerm d = 4 := by rw [← faceLen_def]; exact hd
  have hfix : (P.facePerm ^ 4) d = d := by
    simpa only [Perm.coe_pow] using
      (hper ▸ Function.iterate_minimalPeriod (f := P.facePerm) (x := d))
  have h3_eq : (P.facePerm ^ 3) d = P.facePerm⁻¹ d := P.facePerm.injective (by
    rw [← Perm.mul_apply, ← pow_succ', hfix, Perm.inv_def, P.facePerm.apply_symm_apply])
  have hinj := P.facePerm_pow_fst_injective h2 d
  let f : Fin 4 → V := fun i ↦ ((P.facePerm ^ i.1) d).fst
  have hf_inj : Function.Injective f := fun i j hij ↦
    Fin.ext (Fin.mk.inj (hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hij))
  have hf0 : f 0 = d.fst := by simp [f]
  have hf1 : f 1 = (P.facePerm d).fst := by simp [f]
  have hf2 : f 2 = (P.facePerm (P.facePerm d)).fst := by simp [f, pow_two, Perm.mul_apply]
  have hf3 : f 3 = (P.facePerm⁻¹ d).fst := congrArg (fun x : G.Dart ↦ x.fst) h3_eq
  have hadj23 : G.Adj (P.facePerm (P.facePerm d)).fst (P.facePerm⁻¹ d).fst := by
    have hstep : P.facePerm (P.facePerm (P.facePerm d)) = P.facePerm⁻¹ d := by
      simpa only [pow_succ', pow_zero, Perm.one_apply, Perm.mul_apply] using h3_eq
    have h := (P.facePerm (P.facePerm (P.facePerm d))).adj.symm
    rwa [P.facePerm_snd, hstep] at h
  have hsnd : (P.facePerm⁻¹ d).fst = d.snd := facePerm_inv_fst_eq_snd P d
  exact ⟨hf0 ▸ hf1 ▸ hf_inj.ne (by decide), hf0 ▸ hf2 ▸ hf_inj.ne (by decide),
    hf0 ▸ hf3 ▸ hf_inj.ne (by decide), hf1 ▸ hf2 ▸ hf_inj.ne (by decide),
    hf1 ▸ hf3 ▸ hf_inj.ne (by decide), hf2 ▸ hf3 ▸ hf_inj.ne (by decide),
    P.facePerm_snd d ▸ (P.facePerm d).adj.symm,
    P.facePerm_snd (P.facePerm d) ▸ (P.facePerm (P.facePerm d)).adj.symm,
    hadj23, hsnd ▸ d.adj.symm, hsnd⟩

/-- **Claim 1.3 (`adj_3v`).** A minimal counterexample `G` has no two adjacent `3`-vertices. -/
theorem IsMinimalCounterexample.not_adj_three_vertices {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) {u v : V}
    (hadj : G.Adj u v) (hu : G.degree u = 3) : G.degree v ≠ 3 := by
  classical
  intro hv
  have hΔ4 := hG.four_le_param
  have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hadj.symm
  let S : Finset V := (G.neighborFinset v).erase u
  have hS_card : S.card = 2 := by
    rw [Finset.card_erase_of_mem hu_mem, G.card_neighborFinset_eq_degree, hv]
  obtain ⟨v₁, v₂, _, hS_eq⟩ := exists_eq_pair_of_card_two hS_card
  have hv₁ : G.Adj v v₁ := (G.mem_neighborFinset v v₁).mp
    (Finset.mem_erase.mp (hS_eq ▸ Finset.mem_insert_self v₁ {v₂})).2
  have hv₂ : G.Adj v v₂ := (G.mem_neighborFinset v v₂).mp
    (Finset.mem_erase.mp (hS_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₂))).2
  have hle := sum_degree_sdiff_le hG.2.1 (Finset.singleton_subset_iff.mpr hu_mem)
  simp only [Finset.sum_singleton, Finset.card_singleton, hu, hv] at hle
  have hb := card_distTwoSphere_le_sum_degree G v
  exact hG.not_sphere_lt_of_punctured (starAddEdgesGraph G v u {v₁, v₂})
    (isWagnerPlanar_deleteVertex_addTwoEdges hG.1 hadj.symm hv₁ hv₂)
    (maxDegree_deleteVertex_addTwoEdges_le hG.2.1 hadj.symm hv₁ hv₂ (by omega))
    (card_add_edgeFinset_starAddEdgesGraph_lt G v u {v₁, v₂}
      (Finset.card_le_two.trans (by omega)))
    (fun _ _ _ hd ↦ distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem hadj.symm
      (fun y hvy hyu ↦ Or.inr (by
        have hyS : y ∈ S := Finset.mem_erase.mpr ⟨hyu, (G.mem_neighborFinset v y).mpr hvy⟩
        rwa [hS_eq] at hyS)) hd)
    (by omega)

/-- **Claim 1.4 (`3v_inc_3f`).** A minimal counterexample `G` has no `3`-vertex incident to a
`3`-face. -/
theorem IsMinimalCounterexample.not_three_vertex_incident_three_face {Δ : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {d : G.Dart} (h3 : IsThreeFace P d) : G.degree d.fst ≠ 3 := by
  classical
  intro hv
  have hΔ4 := hG.four_le_param
  obtain ⟨_, _, h12, hv₁, h12_adj, hv₂⟩ := three_face_triangle P h3
  set v := d.fst
  set v₁ := (P.facePerm d).fst
  set v₂ := (P.facePerm (P.facePerm d)).fst
  have hv_deg : G.degree v = 3 := hv
  have hpair_sub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset v :=
    Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset v v₁).mpr hv₁,
      Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v v₂).mpr hv₂)⟩
  have hrem_card : (G.neighborFinset v \ {v₁, v₂}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hpair_sub, G.card_neighborFinset_eq_degree, hv_deg,
      Finset.card_pair h12]
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hv₃ : G.Adj v v₃ := (G.mem_neighborFinset v v₃).mp
    (Finset.mem_sdiff.mp (hv₃_eq ▸ Finset.mem_singleton_self v₃)).1
  have hb := card_distTwoSphere_with_adj_pair hv₁ hv₂ h12_adj
  have hsum : ∑ x ∈ G.neighborFinset v, G.degree x ≤ 3 * Δ := by
    simpa [G.card_neighborFinset_eq_degree, hv_deg] using
      Finset.sum_le_sum fun x (_ : x ∈ G.neighborFinset v) ↦
        (G.degree_le_maxDegree x).trans hG.2.1
  exact hG.not_sphere_lt_of_punctured (starAddEdgesGraph G v v₁ {v₃})
    (isWagnerPlanar_deleteVertex_addEdge hG.1 hv₁ hv₃)
    (maxDegree_deleteVertex_addEdge_le hG.2.1 hv₁ hv₃)
    (card_add_edgeFinset_starAddEdgesGraph_lt G v v₁ {v₃} (by simp [hv_deg]))
    (fun _ _ _ hd ↦ distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem hv₁
      (fun y hvy hy₁ ↦ if hy₂ : y = v₂ then Or.inl (hy₂ ▸ h12_adj) else Or.inr (by
        have hy_rem : y ∈ G.neighborFinset v \ {v₁, v₂} :=
          Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset v y).mpr hvy, by simp [hy₁, hy₂]⟩
        rwa [hv₃_eq] at hy_rem)) hd)
    (by omega)

/-- **Claim 1.5 (`3v_inc_2_4f`).** A minimal counterexample `G` has no `3`-vertex incident to two
distinct `4`-faces. -/
theorem IsMinimalCounterexample.not_three_vertex_incident_two_four_faces {Δ : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v : V} {d₁ d₂ : G.Dart} (hd₁ : d₁.fst = v) (hd₂ : d₂.fst = v)
    (hne : ¬ P.facePerm.SameCycle d₁ d₂) (hf₁ : IsFourFace P d₁) (hf₂ : IsFourFace P d₂) :
    G.degree v ≠ 3 := by
  classical
  intro hv
  have h2 := hG.isVertexConnected_two
  have hΔ4 := hG.four_le_param
  have hd_ne : d₁ ≠ d₂ := fun h ↦ hne (h ▸ Perm.SameCycle.refl _ _)
  have key : ∀ {e₁ e₂ : G.Dart}, e₁.fst = v → e₂.fst = v → e₂ = P.rot e₁ →
      IsFourFace P e₁ → IsFourFace P e₂ → False := by
    intro e₁ e₂ he₁ he₂ hrot h4₁ h4₂
    obtain ⟨_, he₁_u, _, ha1_u, ha1_b, hu_b, hv_a1, ha1_u_adj, hu_b_adj, hb_v, hb_snd⟩ :=
      four_face_cycle P h2 h4₁
    obtain ⟨_, he₂_w, _, hc_w, hc_b2, hw_b2, hv_c, hc_w_adj, hw_b2_adj, _, hb2_snd⟩ :=
      four_face_cycle P h2 h4₂
    let v₁ := (P.facePerm⁻¹ e₁).fst
    let v₂ := (P.facePerm e₁).fst
    let u := (P.facePerm (P.facePerm e₁)).fst
    let v₃ := (P.facePerm e₂).fst
    let w := (P.facePerm (P.facePerm e₂)).fst
    have hv₂_eq : (P.facePerm⁻¹ e₂).fst = v₂ := by rw [hb2_snd, hrot]; rfl
    have hv_v₁ : G.Adj v v₁ := he₁ ▸ hb_v.symm
    have hv_v₂ : G.Adj v v₂ := he₁ ▸ hv_a1
    have hv_v₃ : G.Adj v v₃ := he₂ ▸ hv_c
    have hv₁_ne_v₂ : v₁ ≠ v₂ := ha1_b.symm
    have hv₂_ne_v₃ : v₂ ≠ v₃ := fun h ↦ hc_b2 (h.symm.trans hv₂_eq.symm)
    have hv₁_ne_v₃ : v₁ ≠ v₃ := by
      intro heq
      have hper3 : Function.minimalPeriod P.rot e₁ = 3 := by
        rw [minimalPeriod_rot_eq_degree, he₁, hv]
      have hd_eq : e₁ = (P.rot ^ 2) e₁ := Dart.ext _ _ (Prod.ext
        (by have h := P.fst_rot_zpow (2 : ℕ) e₁; rw [zpow_natCast] at h; exact h.symm)
        (hb_snd.symm.trans (heq.trans (by rw [pow_two, Perm.mul_apply, ← hrot]; rfl))))
      have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := P.rot) (x := e₁)
        (show 0 < Function.minimalPeriod P.rot e₁ by omega)
        (show 2 < Function.minimalPeriod P.rot e₁ by omega)
        (by simpa only [Function.iterate_zero, id_eq, Perm.coe_pow] using hd_eq)
      omega
    have hu_v : u ≠ v := he₁ ▸ he₁_u.symm
    have hw_v : w ≠ v := he₂ ▸ he₂_w.symm
    have hNv : G.neighborFinset v = {v₁, v₂, v₃} := by
      refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> rw [G.mem_neighborFinset] <;> assumption
      · rw [G.card_neighborFinset_eq_degree, hv,
          Finset.card_insert_of_notMem (by simp [hv₁_ne_v₂, hv₁_ne_v₃]),
          Finset.card_pair hv₂_ne_v₃]
    let G' := starAddEdgesGraph G v v₁ {v₃}
    have hv₂_w_adj : G.Adj v₂ w := by have h := hw_b2_adj.symm; rwa [hv₂_eq] at h
    have hv₁_u_adj : G.Adj v₁ u := hu_b_adj.symm
    have hdist : ∀ ⦃x y : ({v}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y := by
      intro x y _ hd
      refine distLeTwo_starAddEdgesGraph_of_neighbors (fun a b hab hva hvb ↦ ?_) hd
      let s₁ : ({v}ᶜ : Set V) := ⟨v₁, hv_v₁.ne.symm⟩
      let s₂ : ({v}ᶜ : Set V) := ⟨v₂, hv_v₂.ne.symm⟩
      let s₃ : ({v}ᶜ : Set V) := ⟨v₃, hv_v₃.ne.symm⟩
      have hadj13 : distLeTwo G' s₁ s₃ :=
        Or.inr (Or.inl ((starAddEdgesGraph_adj G v v₁ {v₃} _ _).mpr
          ⟨fun h ↦ hv₁_ne_v₃ (congrArg Subtype.val h),
            Or.inr (Or.inl ⟨rfl, Finset.mem_singleton_self v₃⟩)⟩))
      have hadj12 : distLeTwo G' s₁ s₂ := Or.inr (Or.inr ⟨⟨u, hu_v⟩,
        (starAddEdgesGraph_adj G v v₁ {v₃} _ _).mpr
          ⟨fun h ↦ hu_b.symm (congrArg Subtype.val h), Or.inl hv₁_u_adj⟩,
        (starAddEdgesGraph_adj G v v₁ {v₃} _ _).mpr
          ⟨fun h ↦ ha1_u (congrArg Subtype.val h).symm, Or.inl ha1_u_adj.symm⟩⟩)
      have hadj23 : distLeTwo G' s₂ s₃ := Or.inr (Or.inr ⟨⟨w, hw_v⟩,
        (starAddEdgesGraph_adj G v v₁ {v₃} _ _).mpr
          ⟨fun h ↦ hw_b2 ((congrArg Subtype.val h).symm.trans hv₂_eq.symm), Or.inl hv₂_w_adj⟩,
        (starAddEdgesGraph_adj G v v₁ {v₃} _ _).mpr
          ⟨fun h ↦ hc_w.symm (congrArg Subtype.val h), Or.inl hc_w_adj.symm⟩⟩)
      have ha_mem : a = s₁ ∨ a = s₂ ∨ a = s₃ := by
        have h := hNv ▸ (G.mem_neighborFinset v a.1).mpr hva
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.imp Subtype.ext fun h' ↦ h'.imp Subtype.ext Subtype.ext
      have hb_mem : b = s₁ ∨ b = s₂ ∨ b = s₃ := by
        have h := hNv ▸ (G.mem_neighborFinset v b.1).mpr hvb
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        exact h.imp Subtype.ext fun h' ↦ h'.imp Subtype.ext Subtype.ext
      rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl
      exacts [(hab rfl).elim, hadj12, hadj13, hadj12.symm, (hab rfl).elim, hadj23,
        hadj13.symm, hadj23.symm, (hab rfl).elim]
    have hsum : ∑ x ∈ G.neighborFinset v, G.degree x ≤ 3 * Δ := by
      simpa [G.card_neighborFinset_eq_degree, hv] using
        Finset.sum_le_sum fun x (_ : x ∈ G.neighborFinset v) ↦
          (G.degree_le_maxDegree x).trans hG.2.1
    have hsphere : (distTwoSphere G v).card < 3 * Δ + 4 := by
      by_cases huw : u = w
      · have hb := card_distTwoSphere_with_four_cycle hv_v₁ hv_v₂ hv₁_ne_v₂
          hv₁_u_adj ha1_u_adj hu_v
        omega
      · have hb := card_distTwoSphere_with_two_four_cycles hv_v₁ hv_v₂ hv_v₃
          hv₁_ne_v₂ hv₂_ne_v₃ hv₁_u_adj ha1_u_adj hu_v hv₂_w_adj hc_w_adj hw_v huw
        omega
    exact hG.not_sphere_lt_of_punctured G'
      (isWagnerPlanar_deleteVertex_addEdge hG.1 hv_v₁ hv_v₃)
      (maxDegree_deleteVertex_addEdge_le hG.2.1 hv_v₁ hv_v₃)
      (card_add_edgeFinset_starAddEdgesGraph_lt G v v₁ {v₃} (by simp [hv]))
      hdist hsphere
  have hper3 : Function.minimalPeriod P.rot d₁ = 3 := by
    rw [minimalPeriod_rot_eq_degree, hd₁, hv]
  obtain ⟨n, hn⟩ :=
    Perm.SameCycle.exists_nat_pow_eq (P.sameCycle_of_fst_eq d₁ d₂ (hd₁.trans hd₂.symm))
  have hmod : ((P.rot ^ (n % 3)) d₁) = d₂ := by
    have h := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := d₁) (n := n)
    rw [hper3] at h
    simpa only [Perm.coe_pow] using h.trans (by simpa only [Perm.coe_pow] using hn)
  have hlt3 : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases hr : n % 3
  · rw [pow_zero, Perm.one_apply] at hmod; exact hd_ne hmod
  · rw [pow_one] at hmod; exact key hd₁ hd₂ hmod.symm hf₁ hf₂
  · have hfix : (P.rot ^ 3) d₁ = d₁ := by
      simpa only [Perm.coe_pow] using
        (hper3 ▸ Function.iterate_minimalPeriod (f := P.rot) (x := d₁))
    exact key hd₂ hd₁ (by rw [← hmod, ← Perm.mul_apply, ← pow_succ', hfix]) hf₂ hf₁

/-- **Claim 1.6 (`4v_inc_3f_466`).** If a `4`-vertex of a minimal counterexample `G` (with `6 ≤ Δ`)
is incident to a `3`-face, then the other two vertices on that `3`-face are `6⁺`-vertices. -/
theorem IsMinimalCounterexample.four_vertex_three_face_six_plus {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G) (hΔ6 : 6 ≤ Δ)
    {P : PlanarRotation G} {d : G.Dart} (h3 : IsThreeFace P d) (hv : G.degree d.fst = 4) :
    6 ≤ G.degree (P.facePerm d).fst ∧ 6 ≤ G.degree (P.facePerm (P.facePerm d)).fst := by
  classical
  obtain ⟨_, _, _, hv₁, h12_adj, hv₂⟩ := three_face_triangle P h3
  have key : ∀ {a b : V}, G.Adj d.fst a → G.Adj d.fst b → G.Adj a b → 6 ≤ G.degree a := by
    intro a b hva hvb hab
    by_contra hlt
    have ha_le5 : G.degree a ≤ 5 := by omega
    have hpair : ({a, b} : Finset V) ⊆ G.neighborFinset d.fst :=
      Finset.insert_subset_iff.mpr ⟨(G.mem_neighborFinset _ _).mpr hva,
        Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hvb)⟩
    have hrem : (G.neighborFinset d.fst \ {a, b}).card = 2 := by
      rw [Finset.card_sdiff_of_subset hpair, G.card_neighborFinset_eq_degree, hv,
        Finset.card_pair hab.ne]
    obtain ⟨v₃, v₄, _, hrem_eq⟩ := exists_eq_pair_of_card_two hrem
    have hv₃ : G.Adj d.fst v₃ := (G.mem_neighborFinset _ _).mp
      (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_self v₃ {v₄})).1
    have hv₄ : G.Adj d.fst v₄ := (G.mem_neighborFinset _ _).mp
      (Finset.mem_sdiff.mp (hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₄))).1
    let G' := starAddEdgesGraph G d.fst a {v₃, v₄}
    have hdist : ∀ ⦃x y : ({d.fst}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y :=
      fun _ _ _ hd ↦ distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem hva
        (fun y hvy hya ↦ if hyb : y = b then Or.inl (hyb ▸ hab) else Or.inr (by
          have hy_rem : y ∈ G.neighborFinset d.fst \ {a, b} :=
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hvy, by simp [hya, hyb]⟩
          rwa [hrem_eq] at hy_rem)) hd
    have hle := sum_degree_sdiff_le hG.2.1
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hva))
    simp only [Finset.sum_singleton, Finset.card_singleton, hv] at hle
    have hb_sp := card_distTwoSphere_with_adj_pair hva hvb hab
    exact hG.not_sphere_lt_of_punctured G'
      (isWagnerPlanar_deleteVertex_addTwoEdges hG.1 hva hv₃ hv₄)
      (maxDegree_deleteVertex_addTwoEdges_le hG.2.1 hva hv₃ hv₄ (by omega))
      (card_add_edgeFinset_starAddEdgesGraph_lt G d.fst a {v₃, v₄}
        (Finset.card_le_two.trans (by omega)))
      hdist (by omega)
  exact ⟨key hv₁ hv₂ h12_adj, key hv₂ hv₁ h12_adj.symm⟩

/-- **Claim 1.7 (`4v_2_3f_8v`).** If two `3`-faces share an edge `uv` on their boundaries (`d` and
`d.symm` are both `3`-faces) and `G.degree d.fst = 4`, then `8 ≤ G.degree d.snd`. -/
theorem IsMinimalCounterexample.four_vertex_shared_three_face_eight_plus {Δ : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {d : G.Dart} (h3a : IsThreeFace P d) (h3b : IsThreeFace P d.symm)
    (hu : G.degree d.fst = 4) : 8 ≤ G.degree d.snd := by
  classical
  by_contra hlt
  let u := d.fst
  let v := d.snd
  have hu_deg : G.degree u = 4 := hu
  have hv_le7 : G.degree v ≤ 7 := by change G.degree d.snd ≤ 7; omega
  have huv : G.Adj u v := d.adj
  let v₁ := (P.facePerm d).fst
  let v₂ := (P.facePerm d.symm).fst
  obtain ⟨_, _, hv1_v, hu_v1, hv1_v_adj, _⟩ := three_face_triangle P h3a
  obtain ⟨_, _, _, hv_v2, hv2_u_adj, _⟩ := three_face_triangle P h3b
  have hsq_a : (P.facePerm (P.facePerm d)).fst = v := facePerm_sq_fst_eq_snd h3a
  have hsq_b : (P.facePerm (P.facePerm d.symm)).fst = u := facePerm_sq_fst_eq_snd h3b
  have hv_v₁ : G.Adj v v₁ := (hsq_a ▸ hv1_v_adj).symm
  have hu_v₂ : G.Adj u v₂ := (hsq_b ▸ hv2_u_adj).symm
  have hv₁_ne_v : v₁ ≠ v := hsq_a ▸ hv1_v
  have hv₂_ne_v : v₂ ≠ v := fun h ↦ hv_v2.ne h.symm
  have hv₁_ne_v₂ : v₁ ≠ v₂ := by
    intro heq
    have hd_prev : P.facePerm (P.facePerm d.symm) = P.rot⁻¹ d := P.rot.injective (by
      have hs := congrArg Dart.symm (facePerm_three_eq h3b)
      have hrot_b : P.rot (P.facePerm (P.facePerm d.symm)) = d := by
        simpa only [PlanarRotation.facePerm_apply, Dart.symm_symm] using hs
      rw [hrot_b, Perm.inv_def, P.rot.apply_symm_apply])
    have hv₂_snd : v₂ = (P.rot⁻¹ d).snd := by
      change (P.facePerm d.symm).fst = (P.rot⁻¹ d).snd
      rw [← P.facePerm_snd (P.facePerm d.symm), hd_prev]
    have h2pt : Function.IsPeriodicPt P.rot 2 (P.rot⁻¹ d) := by
      change P.rot (P.rot (P.rot⁻¹ d)) = P.rot⁻¹ d
      rw [Perm.inv_def, P.rot.apply_symm_apply, ← Perm.inv_def]
      exact Dart.ext _ _ (Prod.ext ((P.fst_rot d).trans (P.fst_rot_inv d).symm)
        (heq.trans hv₂_snd))
    have hper_le : Function.minimalPeriod P.rot (P.rot⁻¹ d) ≤ 2 := h2pt.minimalPeriod_le (by decide)
    rw [minimalPeriod_rot_eq_degree, P.fst_rot_inv] at hper_le
    omega
  have htri_sub : ({v, v₁, v₂} : Finset V) ⊆ G.neighborFinset u := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (G.mem_neighborFinset u v).mpr huv
    · exact (G.mem_neighborFinset u v₁).mpr hu_v1
    · exact (G.mem_neighborFinset u v₂).mpr hu_v₂
  have hrem_card : (G.neighborFinset u \ {v, v₁, v₂}).card = 1 := by
    rw [Finset.card_sdiff_of_subset htri_sub, G.card_neighborFinset_eq_degree, hu_deg,
      Finset.card_insert_of_notMem (by simp [hv₁_ne_v.symm, hv₂_ne_v.symm]),
      Finset.card_pair hv₁_ne_v₂]
  obtain ⟨v₃, hv₃_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hu_v₃ : G.Adj u v₃ := (G.mem_neighborFinset u v₃).mp
    (Finset.mem_sdiff.mp (hv₃_eq ▸ Finset.mem_singleton_self v₃)).1
  let G' := starAddEdgesGraph G u v {v₃}
  have hdist : ∀ ⦃x y : ({u}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y :=
    fun _ _ _ hd ↦ distLeTwo_starAddEdgesGraph_of_forall_adj_or_mem huv
      (fun y huy hyv ↦ if hy₁ : y = v₁ then Or.inl (hy₁ ▸ hv_v₁)
        else if hy₂ : y = v₂ then Or.inl (hy₂ ▸ hv_v2)
        else Or.inr (by
          have hy_rem : y ∈ G.neighborFinset u \ {v, v₁, v₂} :=
            Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u y).mpr huy, by simp [hyv, hy₁, hy₂]⟩
          rwa [hv₃_eq] at hy_rem)) hd
  have hle := sum_degree_sdiff_le hG.2.1
    (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u v).mpr huv))
  simp only [Finset.sum_singleton, Finset.card_singleton, hu_deg] at hle
  have hb := card_distTwoSphere_with_two_adj_pairs huv hu_v1 hu_v₂ hv_v₁ hv_v2 hv₁_ne_v₂
  exact hG.not_sphere_lt_of_punctured G'
    (isWagnerPlanar_deleteVertex_addEdge hG.1 huv hu_v₃)
    (maxDegree_deleteVertex_addEdge_le hG.2.1 huv hu_v₃)
    (card_add_edgeFinset_starAddEdgesGraph_lt G u v {v₃} (by simp [hu_deg]))
    hdist (by omega)

/-- **Claim 1.8 (`noweirdface`).** If `v` is a `7⁻`-vertex (`G.degree v ≠ 4`) of a minimal
counterexample `G` and all faces incident to `v` are `3`-faces, then `v` is not incident to any
weird `3`-face. -/
theorem IsMinimalCounterexample.no_weird_face_of_all_three_faces {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v : V} (hv4 : G.degree v ≠ 4) (hv : G.degree v ≤ 7)
    (hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d) {d : G.Dart} (hd : d.fst = v) :
    ¬ IsWeirdFace G P d := by
  rintro ⟨h3, hdeg⟩
  dsimp only at hdeg
  have no_adj_four : ∀ u : V, G.Adj v u → G.degree u ≠ 4 := fun u hvu hu4 ↦ by
    let d_vu : G.Dart := ⟨(v, u), hvu⟩
    have h3_uv : IsThreeFace P d_vu.symm := by
      change faceLen P d_vu.symm = 3
      rw [← show P.facePerm (P.rot⁻¹ d_vu) = d_vu.symm by
          rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply],
        faceLen_facePerm]
      exact hall (P.rot⁻¹ d_vu) (P.fst_rot_inv d_vu)
    have h8 := hG.four_vertex_shared_three_face_eight_plus h3_uv
      (by simpa [d_vu] using hall d_vu rfl) hu4
    change 8 ≤ G.degree v at h8; omega
  obtain ⟨_, _, _, hv₁, _, hv₂⟩ := three_face_triangle P h3
  rcases hdeg with ⟨hu4, _, _⟩ | ⟨_, hu4, _⟩ | ⟨_, _, hu4⟩
  exacts [hv4 (hd ▸ hu4), no_adj_four _ (hd ▸ hv₁) hu4, no_adj_four _ (hd ▸ hv₂) hu4]

/-- **Claim 1.9 (`weirdouter`).** Let `v` be a `7⁻`-vertex (`G.degree v ≠ 4`) of a minimal
counterexample `G` and let `f : Fan P v` be a fan centered at `v`. If `f` contains a weird
`3`-face dart `d ∈ f.darts`, then `d` is an outer dart of `f`
(`d ∈ {f.start, (P.rot ^ (f.len - 1)) f.start}`), and every `4`-vertex on the boundary of `d` is an
outer vertex of `f` (`u ∈ {f.start.snd, ((P.rot ^ f.len) f.start).snd}`). -/
theorem IsMinimalCounterexample.weird_face_outer_of_fan {Δ : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v : V} (hv4 : G.degree v ≠ 4) (hv : G.degree v ≤ 7)
    {f : Fan P v} {d : G.Dart} (hd : d ∈ f.darts) (hw : IsWeirdFace G P d) :
    d ∈ ({f.start, (P.rot ^ (f.len - 1)) f.start} : Finset G.Dart) ∧
      ∀ u : V, (u = d.fst ∨ u = (P.facePerm d).fst ∨ u = (P.facePerm (P.facePerm d)).fst) →
        G.degree u = 4 → u ∈ ({f.start.snd, ((P.rot ^ f.len) f.start).snd} : Finset V) := by
  obtain ⟨k, hk, rfl⟩ := (f.mem_darts d).mp hd
  have hfst : ∀ r : ℕ, ((P.rot ^ r) f.start).fst = v := fun r ↦ by
    have h := P.fst_rot_zpow (r : ℤ) f.start; rwa [zpow_natCast, f.start_fst] at h
  have hfp1 : (P.facePerm ((P.rot ^ k) f.start)).fst = ((P.rot ^ (k + 1)) f.start).snd := by
    rw [pow_succ', Perm.mul_apply]; rfl
  have hfp2 : (P.facePerm (P.facePerm ((P.rot ^ k) f.start))).fst = ((P.rot ^ k) f.start).snd :=
    facePerm_sq_fst_eq_snd hw.1
  have hno_int : ∀ {r : ℕ}, 0 < r → r < f.len → G.degree (((P.rot ^ r) f.start).snd) ≠ 4 := by
    intro r hr0 hrl h4
    let d_vu : G.Dart := (P.rot ^ r) f.start
    have hprev_eq : (P.rot ^ (r - 1)) f.start = P.rot⁻¹ d_vu := P.rot.injective (by
      rw [← Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hr0, Perm.inv_def,
        P.rot.apply_symm_apply])
    have h3_uv : IsThreeFace P d_vu.symm := by
      change faceLen P d_vu.symm = 3
      rw [← show P.facePerm (P.rot⁻¹ d_vu) = d_vu.symm by
          rw [PlanarRotation.facePerm_apply, Perm.inv_def, P.rot.apply_symm_apply],
        faceLen_facePerm]
      exact hprev_eq ▸ f.isThreeFace_rot_pow (r - 1) (by omega)
    have h8 := hG.four_vertex_shared_three_face_eight_plus h3_uv
      (by simpa [d_vu] using f.isThreeFace_rot_pow r hrl) h4
    have hsnd : d_vu.symm.snd = v := hfst r
    rw [hsnd] at h8; omega
  refine ⟨?_, fun u hu hu4 ↦ ?_⟩
  · obtain ⟨_, hdeg⟩ := hw; dsimp only at hdeg
    rcases hdeg with ⟨h4, _, _⟩ | ⟨⟨_, h4, _⟩ | ⟨_, _, h4⟩⟩
    · exact (hv4 (hfst k ▸ h4)).elim
    · rw [hfp1] at h4
      rw [show k = f.len - 1 from by_contra fun hne ↦ hno_int (Nat.succ_pos k) (by omega) h4]; simp
    · rw [hfp2] at h4
      rw [show k = 0 from by_contra fun hne ↦ hno_int (Nat.pos_of_ne_zero hne) hk h4]; simp
  · rcases hu with rfl | rfl | rfl
    · exact (hv4 (hfst k ▸ hu4)).elim
    · rw [hfp1] at hu4 ⊢
      rw [show k + 1 = f.len from by_contra fun hne ↦ hno_int (Nat.succ_pos k) (by omega) hu4]; simp
    · rw [hfp2] at hu4 ⊢
      rw [show k = 0 from by_contra fun hne ↦ hno_int (Nat.pos_of_ne_zero hne) hk hu4]; simp

end ThreeAndFourVertices

/-! ### 3. `5`-Vertices and Bad / Very Bad Neighbors (Claims 1.10–1.14) -/

section FiveVerticesAndBadNeighbors

/-- Every neighbor of `v` incident to two `3`-faces `d` and `P.rot⁻¹ d` at `v` has at least `2`
neighbors inside `G.neighborFinset v`. -/
private theorem two_le_inter_neighborFinset_of_two_threeFaces {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {P : PlanarRotation G}
    {v w : V} (hvw : G.Adj v w) (hdeg3 : 3 ≤ G.degree v)
    (h3_d : IsThreeFace P ⟨(v, w), hvw⟩) (h3_prev : IsThreeFace P (P.rot⁻¹ ⟨(v, w), hvw⟩)) :
    2 ≤ (G.neighborFinset w ∩ G.neighborFinset v).card := by
  let d : G.Dart := ⟨(v, w), hvw⟩
  have hprev_fst : (P.rot⁻¹ d).fst = v := P.fst_rot_inv d
  let a := (P.rot d).snd
  let b := (P.rot⁻¹ d).snd
  have hva : G.Adj v a := by
    have h := (P.rot d).adj
    rwa [P.fst_rot d] at h
  have hvb : G.Adj v b := hprev_fst ▸ (P.rot⁻¹ d).adj
  have hwa : G.Adj w a := adj_snd_rot_snd_of_isThreeFace h3_d
  have hbw : G.Adj b w := by
    have h := adj_snd_rot_snd_of_isThreeFace h3_prev
    rwa [Perm.inv_def, P.rot.apply_symm_apply] at h
  have hab : a ≠ b := by
    intro heq
    have hd_eq : Function.IsPeriodicPt P.rot 2 (P.rot⁻¹ d) := by
      change (P.rot (P.rot (P.rot⁻¹ d))) = P.rot⁻¹ d
      rw [Perm.inv_def, P.rot.apply_symm_apply]
      exact Dart.ext _ _ (Prod.ext ((P.fst_rot d).trans hprev_fst.symm) heq)
    have hper_le : Function.minimalPeriod P.rot (P.rot⁻¹ d) ≤ 2 :=
      hd_eq.minimalPeriod_le (by decide)
    rw [minimalPeriod_rot_eq_degree, hprev_fst] at hper_le
    omega
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset w ∩ G.neighborFinset v :=
    Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset w a).mpr hwa, (G.mem_neighborFinset v a).mpr hva⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset w b).mpr hbw.symm, (G.mem_neighborFinset v b).mpr hvb⟩)⟩
  simpa [Finset.card_pair hab] using Finset.card_le_card hsub

/-- When all faces incident to `v` (`3 ≤ deg(v)`) are `3`-faces, the internal triangle saving at `v`
is at least `2 * deg(v)`. -/
private theorem card_distTwoSphere_of_forall_isThreeFace {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : PlanarRotation G}
    {v : V} (hdeg3 : 3 ≤ G.degree v)
    (hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d) :
    (distTwoSphere G v).card + 2 * G.degree v ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
  have hsum_inter : 2 * G.degree v ≤
      ∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card := by
    calc 2 * G.degree v
        = ∑ _ ∈ G.neighborFinset v, 2 := by
          rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, mul_comm]
      _ ≤ ∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card :=
          Finset.sum_le_sum fun w hw ↦
            have hvw : G.Adj v w := (G.mem_neighborFinset v w).mp hw
            two_le_inter_neighborFinset_of_two_threeFaces hvw hdeg3
              (hall ⟨(v, w), hvw⟩ rfl) (hall (P.rot⁻¹ ⟨(v, w), hvw⟩) (P.fst_rot_inv _))
  have h := card_distTwoSphere_add_sum_inter_le G v
  omega

/-- Any two vertices on a `5`-cycle `cyc : ℕ → α` (`cyc (k + 5) = cyc k`, consecutive vertices
adjacent in `H`) are at distance at most `2` in `H`. -/
private theorem distLeTwo_of_fiveCycle {α : Type*} {H : SimpleGraph α} (cyc : ℕ → α)
    (hper : ∀ k : ℕ, cyc (k + 5) = cyc k) (hadj : ∀ k : ℕ, H.Adj (cyc k) (cyc (k + 1)))
    (i j : ℕ) : distLeTwo H (cyc i) (cyc j) := by
  have hmod : ∀ k : ℕ, cyc (k % 5) = cyc k := fun k ↦ by
    induction k using Nat.strongRecOn with | ind k ih =>
      exact if hk : k < 5 then congrArg cyc (Nat.mod_eq_of_lt hk)
        else (congrArg cyc (by omega : k % 5 = (k - 5) % 5)).trans
          ((ih (k - 5) (by omega)).trans ((hper (k - 5)).symm.trans (congrArg cyc (by omega))))
  let r := (j % 5 + 5 - i % 5) % 5
  have hj_eq : cyc (i + r) = cyc j :=
    (hmod (i + r)).symm.trans ((congrArg cyc (by omega : (i + r) % 5 = j % 5)).trans (hmod j))
  have hr_lt : r < 5 := Nat.mod_lt _ (by decide)
  interval_cases hr : r
  · rw [add_zero] at hj_eq; exact Or.inl hj_eq
  · exact hj_eq ▸ Or.inr (Or.inl (hadj i))
  · exact hj_eq ▸ Or.inr (Or.inr ⟨cyc (i + 1), hadj i, hadj (i + 1)⟩)
  · have hi_eq : cyc (j + 2) = cyc i :=
      (hmod (j + 2)).symm.trans ((congrArg cyc (by omega : (j + 2) % 5 = i % 5)).trans (hmod i))
    exact hi_eq ▸ distLeTwo.symm (Or.inr (Or.inr ⟨cyc (j + 1), hadj j, hadj (j + 1)⟩))
  · have hi_eq : cyc (j + 1) = cyc i :=
      (hmod (j + 1)).symm.trans ((congrArg cyc (by omega : (j + 1) % 5 = i % 5)).trans (hmod i))
    exact hi_eq ▸ distLeTwo.symm (Or.inr (Or.inl (hadj j)))

/-- Cyclic enumeration of the `5` neighbors around a `5`-vertex `w` whose incident faces are all
`3`-faces, starting from a dart `e₀` with `e₀.fst = w`. -/
private theorem five_vertex_all_threeFaces_cycle {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : PlanarRotation G} {w : V}
    (hw5 : G.degree w = 5) (hall : ∀ d : G.Dart, d.fst = w → IsThreeFace P d)
    (e₀ : G.Dart) (he₀ : e₀.fst = w) :
    ∃ cyc : ℕ → V, cyc 0 = e₀.snd ∧ (∀ k : ℕ, cyc (k + 5) = cyc k) ∧ (∀ k : ℕ, cyc k ≠ w) ∧
      (∀ k : ℕ, G.Adj (cyc k) (cyc (k + 1))) ∧ (∀ y : V, G.Adj w y → ∃ n < 5, cyc n = y) := by
  have hper5 : Function.minimalPeriod P.rot e₀ = 5 := by
    rw [minimalPeriod_rot_eq_degree, he₀, hw5]
  have hfix5 : (P.rot ^ 5) e₀ = e₀ := by
    simpa only [Perm.coe_pow] using (hper5 ▸ Function.iterate_minimalPeriod (f := P.rot) (x := e₀))
  have hfst : ∀ k : ℕ, ((P.rot ^ (k % 5)) e₀).fst = w := fun k ↦ by
    have h := P.fst_rot_zpow (k % 5 : ℕ) e₀; rwa [zpow_natCast, he₀] at h
  refine ⟨fun k ↦ ((P.rot ^ (k % 5)) e₀).snd, by simp,
    fun k ↦ by dsimp only; rw [Nat.add_mod_right],
    fun k ↦ hfst k ▸ ((P.rot ^ (k % 5)) e₀).adj.ne.symm, fun k ↦ ?_, fun y hwy ↦ ?_⟩
  · have hadj := adj_snd_rot_snd_of_isThreeFace (hall _ (hfst k))
    have hlt5 : k % 5 < 5 := Nat.mod_lt k (by decide)
    have hnext : ((P.rot ^ ((k + 1) % 5)) e₀) = P.rot ((P.rot ^ (k % 5)) e₀) := by
      by_cases hk4 : k % 5 < 4
      · rw [show (k + 1) % 5 = k % 5 + 1 by omega, pow_succ', Perm.mul_apply]
      · rw [show (k + 1) % 5 = 0 by omega, show k % 5 = 4 by omega,
          pow_zero, Perm.one_apply, ← Perm.mul_apply, ← pow_succ', hfix5]
    dsimp only; rwa [hnext]
  · obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq (P.sameCycle_of_fst_eq e₀ ⟨(w, y), hwy⟩ he₀)
    refine ⟨n % 5, Nat.mod_lt n (by decide), ?_⟩
    dsimp only; rw [Nat.mod_mod]
    have h := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := e₀) (n := n)
    rw [hper5] at h
    exact congrArg (fun x : G.Dart ↦ x.snd)
      (show (P.rot ^ (n % 5)) e₀ = ⟨(w, y), hwy⟩ by
        simpa only [Perm.coe_pow] using h.trans (by simpa only [Perm.coe_pow] using hn))

/-- Path enumeration `p : Fin 5 → V` of the `5` neighbors around a `5`-vertex `w` with one
non-`3`-face dart `d` (`d.fst = w`) and four `3`-faces. -/
private theorem five_vertex_one_fourPlus_path {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : PlanarRotation G}
    (h2 : G.IsVertexConnected 2) {w : V} (hw5 : G.degree w = 5) {d : G.Dart} (hd : d.fst = w)
    (hd_other : ∀ d' : G.Dart, d'.fst = w → ¬ P.facePerm.SameCycle d' d → IsThreeFace P d') :
    ∃ p : Fin 5 → V, p 0 = (P.facePerm d).fst ∧ p 4 = (P.facePerm⁻¹ d).fst ∧
      Function.Injective p ∧ (∀ i : Fin 5, G.Adj w (p i)) ∧
      (∀ i : Fin 4, G.Adj (p i.castSucc) (p i.succ)) ∧
      (∀ z : V, G.Adj w z → ∃ i : Fin 5, p i = z) := by
  let e₀ : G.Dart := P.rot d
  have he₀_fst : e₀.fst = w := (P.fst_rot d).trans hd
  have hper5 : Function.minimalPeriod P.rot e₀ = 5 := by
    rw [minimalPeriod_rot_eq_degree, he₀_fst, hw5]
  have hfix5 : (P.rot ^ 5) e₀ = e₀ := by
    simpa only [Perm.coe_pow] using (hper5 ▸ Function.iterate_minimalPeriod (f := P.rot) (x := e₀))
  have he4_eq_d : (P.rot ^ 4) e₀ = d := P.rot.injective (by
    rw [← Perm.mul_apply, ← pow_succ', hfix5])
  have hp_fst : ∀ i : Fin 5, ((P.rot ^ i.1) e₀).fst = w := fun i ↦ by
    have h := P.fst_rot_zpow (i.1 : ℕ) e₀; rwa [zpow_natCast, he₀_fst] at h
  refine ⟨fun i ↦ ((P.rot ^ i.1) e₀).snd, by simp [e₀, PlanarRotation.facePerm_apply],
    by change ((P.rot ^ 4) e₀).snd = _; rw [he4_eq_d, facePerm_inv_fst_eq_snd],
    fun i j hij ↦ Fin.ext (Function.iterate_injOn_Iio_minimalPeriod (f := P.rot) (x := e₀)
      (by rw [hper5]; exact i.2) (by rw [hper5]; exact j.2) (by
        simpa only [Perm.coe_pow] using
          Dart.ext _ _ (Prod.ext ((hp_fst i).trans (hp_fst j).symm) hij))),
    fun i ↦ hp_fst i ▸ ((P.rot ^ i.1) e₀).adj, fun i ↦ ?_, fun z hwz ↦ ?_⟩
  · have hne_d : (P.rot ^ i.1) e₀ ≠ d := by
      rw [← he4_eq_d]; intro heq
      have h := Function.iterate_injOn_Iio_minimalPeriod (f := P.rot) (x := e₀)
        (show i.1 < Function.minimalPeriod P.rot e₀ by
          rw [hper5]; exact Nat.lt_trans i.2 (by decide))
        (show 4 < Function.minimalPeriod P.rot e₀ by rw [hper5]; decide)
        (by simpa only [Perm.coe_pow] using heq)
      exact absurd h (Nat.ne_of_lt i.2)
    have h3i := hd_other _ (hp_fst i.castSucc)
      (fun hsc ↦ P.fst_ne_of_sameCycle_facePerm h2 hne_d hsc ((hp_fst i.castSucc).trans hd.symm))
    simpa only [Fin.val_castSucc, Fin.val_succ, pow_succ', Perm.mul_apply] using
      adj_snd_rot_snd_of_isThreeFace h3i
  · obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq
      (P.sameCycle_of_fst_eq e₀ ⟨(w, z), hwz⟩ he₀_fst)
    refine ⟨⟨n % 5, Nat.mod_lt n (by decide)⟩, ?_⟩
    have h := Function.iterate_mod_minimalPeriod_eq (f := P.rot) (x := e₀) (n := n)
    rw [hper5] at h
    exact congrArg (fun x : G.Dart ↦ x.snd)
      (show (P.rot ^ (n % 5)) e₀ = ⟨(w, z), hwz⟩ by
        simpa only [Perm.coe_pow] using h.trans (by simpa only [Perm.coe_pow] using hn))

/-- Internal-incidence lower bounds for a `5`-vertex `u` with one non-`3`-face `d` and four
`3`-faces: total saving is at least `8`, and removing any neighbor `w ∈ N(u)` leaves at least
`6`. -/
private theorem sum_inter_bounds_of_five_one_fourPlus {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : PlanarRotation G}
    (h2 : G.IsVertexConnected 2) {u : V} (hu5 : G.degree u = 5) {d : G.Dart} (hd : d.fst = u)
    (hd_other : ∀ d' : G.Dart, d'.fst = u → ¬ P.facePerm.SameCycle d' d → IsThreeFace P d') :
    8 ≤ ∑ x ∈ G.neighborFinset u, (G.neighborFinset x ∩ G.neighborFinset u).card ∧
      ∀ w : V, G.Adj u w →
        6 ≤ ∑ x ∈ G.neighborFinset u \ {w}, (G.neighborFinset x ∩ G.neighborFinset u).card := by
  obtain ⟨p, _, _, hp_inj, hp_u, hp_adj, hp_surj⟩ :=
    five_vertex_one_fourPlus_path h2 hu5 hd hd_other
  have hp_mem : ∀ i : Fin 5, p i ∈ G.neighborFinset u := fun i ↦
    (G.mem_neighborFinset u (p i)).mpr (hp_u i)
  have two_le_of_pair : ∀ {a x b : Fin 5}, a ≠ b → G.Adj (p x) (p a) → G.Adj (p x) (p b) →
      2 ≤ (G.neighborFinset (p x) ∩ G.neighborFinset u).card := fun {a x b} hab hxa hxb ↦ by
    have hc := Finset.card_le_card (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxa, hp_mem a⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxb, hp_mem b⟩)⟩)
    rwa [Finset.card_pair (hp_inj.ne hab)] at hc
  have hdeg_p : ∀ i : Fin 5,
      (if i = 0 ∨ i = 4 then 1 else 2) ≤ (G.neighborFinset (p i) ∩ G.neighborFinset u).card := by
    intro i; fin_cases i
    · exact Finset.card_pos.mpr ⟨p 1, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (hp_adj 0), hp_mem 1⟩⟩
    · exact two_le_of_pair (by decide) (hp_adj 0).symm (hp_adj 1)
    · exact two_le_of_pair (by decide) (hp_adj 1).symm (hp_adj 2)
    · exact two_le_of_pair (by decide) (hp_adj 2).symm (hp_adj 3)
    · exact Finset.card_pos.mpr ⟨p 3, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr (hp_adj 3).symm, hp_mem 3⟩⟩
  have himg : Finset.univ.image p = G.neighborFinset u :=
    Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hp_mem i)
      (by rw [Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin,
        G.card_neighborFinset_eq_degree, hu5])
  have htot : ∑ i : Fin 5, (if i = 0 ∨ i = 4 then 1 else 2) = 8 := by decide
  refine ⟨?_, fun w huw ↦ ?_⟩
  · have hs := Finset.sum_image (f := fun x ↦ (G.neighborFinset x ∩ G.neighborFinset u).card)
      (s := Finset.univ) (g := p) (fun a _ b _ hab ↦ hp_inj hab)
    rw [himg] at hs; rw [hs, ← htot]
    exact Finset.sum_le_sum fun i _ ↦ hdeg_p i
  · obtain ⟨iw, hiw⟩ := hp_surj w huw
    have hsdiff_eq : G.neighborFinset u \ {w} = (Finset.univ.erase iw).image p := by
      rw [← himg, ← hiw]; ext x
      simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.mem_erase]
      exact ⟨fun ⟨⟨i, hpi⟩, hne⟩ ↦ ⟨i, ⟨fun h ↦ hne (hpi.symm.trans (h ▸ rfl)), trivial⟩, hpi⟩,
        fun ⟨i, ⟨hne, _⟩, hpi⟩ ↦ ⟨⟨i, hpi⟩, fun hx ↦ hne (hp_inj (hpi.trans hx))⟩⟩
    rw [hsdiff_eq, Finset.sum_image (fun a _ b _ hab ↦ hp_inj hab)]
    have her := Finset.add_sum_erase Finset.univ
      (fun i : Fin 5 ↦ if i = 0 ∨ i = 4 then 1 else 2) (Finset.mem_univ iw)
    have hiw_le : (if iw = 0 ∨ iw = 4 then 1 else 2) ≤ 2 := by split_ifs <;> omega
    exact (by omega : 6 ≤ ∑ i ∈ Finset.univ.erase iw, (if i = 0 ∨ i = 4 then 1 else 2)).trans
      (Finset.sum_le_sum fun i _ ↦ hdeg_p i)

/-- **Claim 1.10 (`5v_inc_5_3f`).** If a `5`-vertex of a minimal counterexample `G` is incident to
five `3`-faces, then it has at least four `7⁺`-vertices as neighbors. -/
theorem IsMinimalCounterexample.five_vertex_five_three_faces_neighbors {Δ : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v : V} (hv : G.degree v = 5)
    (hall : ∀ d : G.Dart, d.fst = v → IsThreeFace P d) :
    4 ≤ (G.neighborFinset v |>.filter fun u ↦ 7 ≤ G.degree u).card := by
  classical
  by_contra hlt
  have hpart := Finset.card_filter_add_card_filter_not
    (s := G.neighborFinset v) (p := fun u ↦ 7 ≤ G.degree u)
  rw [G.card_neighborFinset_eq_degree, hv] at hpart
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (by omega :
    2 ≤ (G.neighborFinset v |>.filter fun u ↦ ¬ 7 ≤ G.degree u).card)
  have hT_sum : ∑ x ∈ T, G.degree x ≤ 12 :=
    (Finset.sum_le_sum (g := fun _ ↦ 6) fun x hx ↦ by
      have := (Finset.mem_filter.mp (hT_sub hx)).2; omega).trans
      (by rw [Finset.sum_const, hT_card]; rfl)
  have hle := sum_degree_sdiff_le hG.2.1 (hT_sub.trans (Finset.filter_subset _ _))
  rw [hv, hT_card] at hle
  have hsphere_save := card_distTwoSphere_of_forall_isThreeFace (by omega) hall
  let G' := G.induce ({v}ᶜ : Set V)
  have hdist : ∀ ⦃x y : ({v}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y := by
    intro x y hxy hd
    rcases hd with heq | hadj | ⟨w, hxw, hwy⟩
    · exact (hxy (Subtype.ext heq)).elim
    · exact Or.inr (Or.inl hadj)
    · by_cases hw : w = v
      · subst hw
        obtain ⟨c, hc0, hc_per, hc_ne, hc_adj, hc_surj⟩ :=
          five_vertex_all_threeFaces_cycle hv hall ⟨(w, x.1), hxw.symm⟩ rfl
        let cyc : ℕ → ({w}ᶜ : Set V) := fun k ↦ ⟨c k, hc_ne k⟩
        obtain ⟨n, _, hn⟩ := hc_surj y.1 hwy
        exact (Subtype.ext hc0 : cyc 0 = x) ▸ (Subtype.ext hn : cyc n = y) ▸
          distLeTwo_of_fiveCycle cyc (fun k ↦ Subtype.ext (hc_per k)) hc_adj 0 n
      · exact Or.inr (Or.inr ⟨⟨w, hw⟩, hxw, hwy⟩)
  exact hG.not_sphere_lt_of_punctured G' (isWagnerPlanar_deleteVertex hG.1 v)
    ((maxDegree_deleteVertex_le G v).trans hG.2.1) (card_add_edgeFinset_deleteVertex_lt G v)
    hdist (by omega)

/-- **Claim 1.11 (`obs_5v_inc_4_3f`).** Let `v` be a `5`-vertex of a minimal counterexample `G`
incident to a `4⁺`-face `d` (`d.fst = v`) and four `3`-faces, and let `v₁ = (P.facePerm d).fst` and
`v₂ = (P.facePerm⁻¹ d).fst` be the neighbors of `v` along `d`. Then either both `v₁` and `v₂` are
`6⁺`-vertices, or at least one of them is a `7⁺`-vertex. -/
theorem IsMinimalCounterexample.five_vertex_four_three_faces_neighbors {Δ : ℕ} {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v : V} (hv : G.degree v = 5) {d : G.Dart} (hd : d.fst = v)
    (h4 : IsFourPlusFace P d)
    (h3 : ∀ d' : G.Dart, d'.fst = v → ¬ P.facePerm.SameCycle d' d → IsThreeFace P d') :
    (6 ≤ G.degree (P.facePerm d).fst ∧ 6 ≤ G.degree (P.facePerm⁻¹ d).fst) ∨
      7 ≤ G.degree (P.facePerm d).fst ∨ 7 ≤ G.degree (P.facePerm⁻¹ d).fst := by
  classical
  have h2 := hG.isVertexConnected_two
  have hd_not3 : ¬ IsThreeFace P d := (isFourPlusFace_iff_not_isThreeFace P h2 d).mp h4
  have h3_ne : ∀ d' : G.Dart, d'.fst = v → d' ≠ d → IsThreeFace P d' := fun d' hd' hne ↦
    h3 d' hd' fun hsc ↦ hd_not3
      (P.fst_ne_of_sameCycle_facePerm h2 hne hsc (hd'.trans hd.symm)).elim
  by_contra hneg
  let v₁ := (P.facePerm d).fst
  let v₂ := (P.facePerm⁻¹ d).fst
  have hdeg_sum11 : G.degree v₁ + G.degree v₂ ≤ 11 := by
    change ¬ ((6 ≤ G.degree v₁ ∧ 6 ≤ G.degree v₂) ∨ 7 ≤ G.degree v₁ ∨ 7 ≤ G.degree v₂) at hneg
    omega
  obtain ⟨p, hp0, hp4, hp_inj, hp_v, hp_adj, hp_surj⟩ :=
    five_vertex_one_fourPlus_path h2 hv hd (fun d' hd' hsc ↦
      h3_ne d' hd' fun heq ↦ hsc (heq ▸ Perm.SameCycle.refl _ _))
  have hp0' : p 0 = v₁ := hp0
  have hp4' : p 4 = v₂ := hp4
  have hv_v₁ : G.Adj v v₁ := hp0' ▸ hp_v 0
  have hv_v₂ : G.Adj v v₂ := hp4' ▸ hp_v 4
  have hv₁_ne_v₂ : v₁ ≠ v₂ := hp0' ▸ hp4' ▸ hp_inj.ne (by decide)
  have hsave : 8 ≤ ∑ w ∈ G.neighborFinset v, (G.neighborFinset w ∩ G.neighborFinset v).card :=
    (sum_inter_bounds_of_five_one_fourPlus h2 hv hd h3).1
  have hpair_sub : ({v₁, v₂} : Finset V) ⊆ G.neighborFinset v :=
    Finset.insert_subset_iff.mpr
      ⟨(G.mem_neighborFinset v v₁).mpr hv_v₁,
        Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v v₂).mpr hv_v₂)⟩
  have hle := sum_degree_sdiff_le hG.2.1 hpair_sub
  rw [Finset.sum_pair hv₁_ne_v₂, Finset.card_pair hv₁_ne_v₂, hv] at hle
  have hb_sp := card_distTwoSphere_add_sum_inter_le G v
  let G' := starAddEdgesGraph G v v₁ {v₂}
  have hdist : ∀ ⦃x y : ({v}ᶜ : Set V)⦄, x ≠ y → distLeTwo G x.1 y.1 → distLeTwo G' x y := by
    intro x y _ hd_xy
    refine distLeTwo_starAddEdgesGraph_of_neighbors (fun a b _ hva hvb ↦ ?_) hd_xy
    let cyc : ℕ → ({v}ᶜ : Set V) := fun k ↦
      ⟨p ⟨k % 5, Nat.mod_lt k (by decide)⟩, (hp_v ⟨k % 5, Nat.mod_lt k (by decide)⟩).ne.symm⟩
    have hcyc_per : ∀ k : ℕ, cyc (k + 5) = cyc k := fun k ↦
      Subtype.ext (congrArg p (Fin.ext (Nat.add_mod_right k 5)))
    have hcyc_adj : ∀ k : ℕ, G'.Adj (cyc k) (cyc (k + 1)) := fun k ↦ by
      have hlt5 : k % 5 < 5 := Nat.mod_lt k (by decide)
      by_cases hk4 : k % 5 < 4
      · let idx : Fin 4 := ⟨k % 5, hk4⟩
        have hc_k : (cyc k).1 = p idx.castSucc := rfl
        have hc_k1 : (cyc (k + 1)).1 = p idx.succ :=
          congrArg p (Fin.ext (by dsimp [idx]; omega))
        have hadj_G : G.Adj (cyc k).1 (cyc (k + 1)).1 := by rw [hc_k, hc_k1]; exact hp_adj idx
        exact (starAddEdgesGraph_adj G v v₁ {v₂} _ _).mpr
          ⟨fun h ↦ hadj_G.ne (congrArg Subtype.val h), Or.inl hadj_G⟩
      · have h0_val : (cyc (k + 1)).1 = v₁ :=
          (congrArg p (Fin.ext (by change (k + 1) % 5 = 0; omega))).trans hp0'
        have h4_val : (cyc k).1 = v₂ :=
          (congrArg p (Fin.ext (by change k % 5 = 4; omega))).trans hp4'
        exact (starAddEdgesGraph_adj G v v₁ {v₂} _ _).mpr
          ⟨fun h ↦ hv₁_ne_v₂ (h0_val.symm.trans ((congrArg Subtype.val h).symm.trans h4_val)),
            Or.inr (Or.inr ⟨h0_val, h4_val ▸ Finset.mem_singleton_self v₂⟩)⟩
    obtain ⟨ia, hia⟩ := hp_surj a.1 hva
    obtain ⟨ib, hib⟩ := hp_surj b.1 hvb
    have ha_eq : cyc ia.1 = a := Subtype.ext
      ((congrArg p (Fin.ext (Nat.mod_eq_of_lt ia.2))).trans hia)
    have hb_eq : cyc ib.1 = b := Subtype.ext
      ((congrArg p (Fin.ext (Nat.mod_eq_of_lt ib.2))).trans hib)
    exact ha_eq ▸ hb_eq ▸ distLeTwo_of_fiveCycle cyc hcyc_per hcyc_adj ia.1 ib.1
  exact hG.not_sphere_lt_of_punctured G'
    (isWagnerPlanar_deleteVertex_addEdge hG.1 hv_v₁ hv_v₂)
    (maxDegree_deleteVertex_addEdge_le hG.2.1 hv_v₁ hv_v₂)
    (card_add_edgeFinset_starAddEdgesGraph_lt G v v₁ {v₂} (by simp [hv])) hdist (by omega)

/-- **Claim 1.12 (`5v_5f_adj`).** The very bad neighbors of any vertex in a minimal
counterexample `G`
are pairwise nonadjacent. -/
theorem IsMinimalCounterexample.very_bad_neighbors_nonadj {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v v₁ v₂ : V} (hv₁ : IsVeryBadNeighbor G P v v₁)
    (hv₂ : IsVeryBadNeighbor G P v v₂) : ¬ G.Adj v₁ v₂ := by
  classical
  intro h12
  let G' := G.deleteEdges ({s(v₁, v₂)} : Set (Sym2 V))
  have key_v : ∀ {a b y : V}, G.Adj a b → (∀ d : G.Dart, d.fst = b → IsThreeFace P d) →
      G.degree b = 5 → G.Adj b y →
      distLeTwo (G.deleteEdges ({s(a, b)} : Set (Sym2 V))) a y := by
    intro a b y hab hall_b hdeg_b hby
    obtain ⟨c, hc0, hc_per, hc_ne, hc_adj, hc_surj⟩ :=
      five_vertex_all_threeFaces_cycle hdeg_b hall_b ⟨(b, a), hab.symm⟩ rfl
    have hc0_eq : c 0 = a := hc0
    obtain ⟨n, _, hn⟩ := hc_surj y hby
    have hadj_del : ∀ k : ℕ,
        (G.deleteEdges ({s(a, b)} : Set (Sym2 V))).Adj (c k) (c (k + 1)) := fun k ↦
      SimpleGraph.deleteEdges_adj.mpr ⟨hc_adj k, by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨_, h2'⟩ | ⟨h1', _⟩)
        · exact hc_ne (k + 1) h2'
        · exact hc_ne k h1'⟩
    have hd_cyc := distLeTwo_of_fiveCycle c hc_per hadj_del 0 n
    rwa [hc0_eq, hn] at hd_cyc
  refine hG.2.2.1 (colorable_graphPower_two_of_distLeTwo_imp
    (H := G') (fun x y hxy hd ↦ ?_) (hG.colorable_deleteEdge h12))
  have symm_del : G.deleteEdges ({s(v₂, v₁)} : Set (Sym2 V)) = G' := by
    simp only [G', Sym2.eq_swap]
  rcases hd with rfl | hadj | ⟨w, hxw, hwy⟩
  · exact (hxy rfl).elim
  · by_cases heq_e : s(x, y) = s(v₁, v₂)
    · let d12 : G.Dart := ⟨(v₁, v₂), h12⟩
      have h3_12 : IsThreeFace P d12 := hv₁.2.2 d12 rfl
      obtain ⟨_, _, _, hv₁z, hzv₂, _⟩ := three_face_triangle P h3_12
      let z := (P.facePerm d12).fst
      have hsq : (P.facePerm (P.facePerm d12)).fst = v₂ := facePerm_sq_fst_eq_snd h3_12
      have hz_v₂ : G.Adj z v₂ := hsq ▸ hzv₂
      have hv₁z_del : G'.Adj v₁ z := SimpleGraph.deleteEdges_adj.mpr ⟨hv₁z, by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨_, hzv₂_eq⟩ | ⟨hv₁_eq, _⟩); exacts [hz_v₂.ne hzv₂_eq, h12.ne hv₁_eq]⟩
      have hzv₂_del : G'.Adj z v₂ := SimpleGraph.deleteEdges_adj.mpr ⟨hz_v₂, by
        rw [Set.mem_singleton_iff, Sym2.eq_iff]
        rintro (⟨hzv₁_eq, _⟩ | ⟨_, hv₂_eq⟩); exacts [hv₁z.ne hzv₁_eq.symm, h12.ne hv₂_eq.symm]⟩
      have hd12_G' : distLeTwo G' v₁ v₂ := Or.inr (Or.inr ⟨z, hv₁z_del, hzv₂_del⟩)
      rcases Sym2.eq_iff.mp heq_e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hd12_G', hd12_G'.symm]
    · exact Or.inr (Or.inl (SimpleGraph.deleteEdges_adj.mpr ⟨hadj, heq_e⟩))
  · by_cases he1 : s(x, w) = s(v₁, v₂)
    · rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact key_v h12 hv₂.2.2 hv₂.2.1 hwy
      · rw [← symm_del]; exact key_v h12.symm hv₁.2.2 hv₁.2.1 hwy
    · by_cases he2 : s(w, y) = s(v₁, v₂)
      · rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← symm_del]; exact (key_v h12.symm hv₁.2.2 hv₁.2.1 hxw.symm).symm
        · exact (key_v h12 hv₂.2.2 hv₂.2.1 hxw.symm).symm
      · exact Or.inr (Or.inr ⟨w, SimpleGraph.deleteEdges_adj.mpr ⟨hxw, he1⟩,
          SimpleGraph.deleteEdges_adj.mpr ⟨hwy, he2⟩⟩)

/-- Upper bound on `(distTwoSphere G u).card` when a neighbor `w ∈ N(u)` has all its extra
neighbors covered by `R ∪ ⋃_{x ∈ N(u) \ {w}} N(x)`. -/
private theorem card_distTwoSphere_le_of_extra_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u w : V} (R : Finset V)
    (hw_cov : ∀ z : V, G.Adj w z → z ≠ u → ¬ G.Adj u z →
      z ∈ R ∨ ∃ x : V, G.Adj u x ∧ x ≠ w ∧ G.Adj x z) :
    (distTwoSphere G u).card ≤ 1 + R.card +
      ∑ x ∈ G.neighborFinset u \ {w},
        (G.degree x - (G.neighborFinset x ∩ G.neighborFinset u).card) := by
  set S := G.neighborFinset u \ {w}
  let F : V → Finset V := fun x ↦ insert x (G.neighborFinset x \ insert u (G.neighborFinset u))
  have mem_F : ∀ {x z : V}, G.Adj u x → x ≠ w → G.Adj x z → z ≠ u → ¬ G.Adj u z →
      z ∈ S.biUnion F := fun {x z} hux hxw hxz hzu huz ↦
    Finset.mem_biUnion.mpr ⟨x, Finset.mem_sdiff.mpr
      ⟨(G.mem_neighborFinset u x).mpr hux, Finset.notMem_singleton.mpr hxw⟩,
      Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset x z).mpr hxz, by
          rw [Finset.mem_insert, G.mem_neighborFinset]; exact not_or.mpr ⟨hzu, huz⟩⟩)⟩
  have hsub : distTwoSphere G u ⊆ insert w (R ∪ S.biUnion F) := fun z hz ↦ by
    obtain ⟨hzu, hd⟩ := (mem_distTwoSphere G).mp hz
    by_cases hzw : z = w
    · subst hzw; exact Finset.mem_insert_self z _
    refine Finset.mem_insert_of_mem ?_
    by_cases huz : G.Adj u z
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset u z).mpr huz, Finset.notMem_singleton.mpr hzw⟩,
        Finset.mem_insert_self z _⟩)
    · rcases hd with rfl | hadj | ⟨x, hux, hxz⟩
      · exact (hzu rfl).elim
      · exact (huz hadj).elim
      · by_cases hxw : x = w
        · exact (hw_cov z (hxw ▸ hxz) hzu huz).elim (Finset.mem_union_left _)
            fun ⟨x', hux', hx'w, hx'z⟩ ↦ Finset.mem_union_right _ (mem_F hux' hx'w hx'z hzu huz)
        · exact Finset.mem_union_right _ (mem_F hux hxw hxz hzu huz)
  have hF_card : ∀ x ∈ S,
      (F x).card = G.degree x - (G.neighborFinset x ∩ G.neighborFinset u).card := fun x hx ↦ by
    have hux : G.Adj u x := (G.mem_neighborFinset u x).mp (Finset.mem_sdiff.mp hx).1
    have hx_not : x ∉ G.neighborFinset x \ insert u (G.neighborFinset u) := fun h ↦
      G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (Finset.mem_sdiff.mp h).1)
    have hinter : G.neighborFinset x ∩ insert u (G.neighborFinset u) =
        insert u (G.neighborFinset x ∩ G.neighborFinset u) := by
      ext y; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      exact ⟨fun ⟨hxy, h⟩ ↦ h.elim Or.inl (fun huy ↦ Or.inr ⟨hxy, huy⟩),
        fun h ↦ h.elim (fun hyu ↦ ⟨hyu ▸ hux.symm, Or.inl hyu⟩)
          fun ⟨hxy, huy⟩ ↦ ⟨hxy, Or.inr huy⟩⟩
    have hu_not : u ∉ G.neighborFinset x ∩ G.neighborFinset u := fun h ↦
      G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_inter.mp h).2)
    have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset x)
      (insert u (G.neighborFinset u))
    rw [hinter, Finset.card_insert_of_notMem hu_not, G.card_neighborFinset_eq_degree] at hsdiff
    dsimp only [F]; rw [Finset.card_insert_of_notMem hx_not]; omega
  have hc1 := Finset.card_le_card hsub
  have hc2 := Finset.card_insert_le w (R ∪ S.biUnion F)
  have hc3 := Finset.card_union_le R (S.biUnion F)
  have hc4 := Finset.card_biUnion_le (s := S) (t := F)
  rw [Finset.sum_congr rfl hF_card] at hc4; omega

/-- Structure of a `5`-vertex `w` with all `3`-faces around an edge `uw`: every neighbor `z ≠ u` of
`w` not adjacent to `u` is adjacent to some neighbor `x ∈ N(u) \ {w}`. -/
private theorem veryBad_five_neighbors_covered {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : PlanarRotation G} {u w : V}
    (huw : G.Adj u w) (hw5 : G.degree w = 5) (hall_w : ∀ d : G.Dart, d.fst = w → IsThreeFace P d) :
    ∀ z : V, G.Adj w z → z ≠ u → ¬ G.Adj u z →
      ∃ x : V, G.Adj u x ∧ x ≠ w ∧ G.Adj x z := by
  intro z hwz hzu hnuz
  obtain ⟨c, hc0, hc_per, hc_ne, hc_adj, hc_surj⟩ :=
    five_vertex_all_threeFaces_cycle hw5 hall_w ⟨(w, u), huw.symm⟩ rfl
  have hc0_u : c 0 = u := hc0
  have hc5_u : c 5 = u := (hc_per 0).trans hc0_u
  obtain ⟨r, hr_lt, hcycr⟩ := hc_surj z hwz
  interval_cases r
  · exact (hzu (hcycr.symm.trans hc0_u)).elim
  · exact (hnuz (hcycr ▸ (hc0_u ▸ hc_adj 0))).elim
  · exact ⟨c 1, hc0_u ▸ hc_adj 0, hc_ne 1, hcycr ▸ hc_adj 1⟩
  · exact ⟨c 4, hc5_u ▸ (hc_adj 4).symm, hc_ne 4, hcycr ▸ (hc_adj 3).symm⟩
  · exact (hnuz (hcycr ▸ (hc5_u ▸ (hc_adj 4).symm))).elim

/-- Structure of a bad neighbor `w` of `v` adjacent to another neighbor `u` of `v`: at most one
neighbor of `w` outside `{u} ∪ N(u)` fails to be adjacent to some vertex of `N(u) \ {w}`. -/
private theorem bad_five_neighbors_almost_covered {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {P : PlanarRotation G}
    (h2 : G.IsVertexConnected 2) {v u w : V} (hvu : G.Adj v u) (huw : G.Adj u w)
    (hw_bad : IsBadNeighbor G P v w) :
    ∃ R : Finset V, R.card ≤ 1 ∧
      ∀ z : V, G.Adj w z → z ≠ u → ¬ G.Adj u z →
        z ∈ R ∨ ∃ x : V, G.Adj u x ∧ x ≠ w ∧ G.Adj x z := by
  classical
  obtain ⟨hvw, hw5, d, hd, hconsec, _, hd_other⟩ := hw_bad
  obtain ⟨p, hp0, hp4, _, hp_w, hp_adj, hp_surj⟩ :=
    five_vertex_one_fourPlus_path h2 hw5 hd hd_other
  have hp_ne_w : ∀ i : Fin 5, p i ≠ w := fun i ↦ (hp_w i).ne.symm
  have hp0_or_p4 : p 0 = v ∨ p 4 = v :=
    hconsec.elim (fun h ↦ Or.inl (hp0.trans h)) (fun h ↦ Or.inr (hp4.trans h))
  obtain ⟨iu, hiu⟩ := hp_surj u huw.symm
  have h01 := hp_adj 0; have h12 := hp_adj 1; have h23 := hp_adj 2; have h34 := hp_adj 3
  fin_cases iu
  · have hp4v : p 4 = v := hp0_or_p4.resolve_left (fun h0 ↦ hvu.ne (h0.symm.trans hiu))
    refine ⟨∅, by simp, fun z hwz hzu hnuz ↦ Or.inr ?_⟩
    obtain ⟨iz, hiz⟩ := hp_surj z hwz; subst hiz; fin_cases iz
    exacts [(hzu hiu).elim, (hnuz (hiu ▸ h01)).elim, ⟨p 1, hiu ▸ h01, hp_ne_w 1, h12⟩,
      ⟨v, hvu.symm, hvw.ne, hp4v ▸ h34.symm⟩, (hnuz (hp4v.symm ▸ hvu.symm)).elim]
  · refine ⟨{p 4}, by simp, fun z hwz hzu hnuz ↦ ?_⟩
    obtain ⟨iz, hiz⟩ := hp_surj z hwz; subst hiz; fin_cases iz
    exacts [(hnuz (hiu ▸ h01.symm)).elim, (hzu hiu).elim, (hnuz (hiu ▸ h12)).elim,
      Or.inr ⟨p 2, hiu ▸ h12, hp_ne_w 2, h23⟩, Or.inl (Finset.mem_singleton_self _)]
  · refine ⟨∅, by simp, fun z hwz hzu hnuz ↦ Or.inr ?_⟩
    obtain ⟨iz, hiz⟩ := hp_surj z hwz; subst hiz; fin_cases iz
    exacts [⟨p 1, hiu ▸ h12.symm, hp_ne_w 1, h01.symm⟩, (hnuz (hiu ▸ h12.symm)).elim,
      (hzu hiu).elim, (hnuz (hiu ▸ h23)).elim, ⟨p 3, hiu ▸ h23, hp_ne_w 3, h34⟩]
  · refine ⟨{p 0}, by simp, fun z hwz hzu hnuz ↦ ?_⟩
    obtain ⟨iz, hiz⟩ := hp_surj z hwz; subst hiz; fin_cases iz
    exacts [Or.inl (Finset.mem_singleton_self _), Or.inr ⟨p 2, hiu ▸ h23.symm, hp_ne_w 2, h12.symm⟩,
      (hnuz (hiu ▸ h23.symm)).elim, (hzu hiu).elim, (hnuz (hiu ▸ h34)).elim]
  · have hp0v : p 0 = v := hp0_or_p4.resolve_right (fun h4 ↦ hvu.ne (h4.symm.trans hiu))
    refine ⟨∅, by simp, fun z hwz hzu hnuz ↦ Or.inr ?_⟩
    obtain ⟨iz, hiz⟩ := hp_surj z hwz; subst hiz; fin_cases iz
    exacts [(hnuz (hp0v.symm ▸ hvu.symm)).elim, ⟨v, hvu.symm, hvw.ne, hp0v ▸ h01⟩,
      ⟨p 3, hiu ▸ h34.symm, hp_ne_w 3, h23.symm⟩, (hnuz (hiu ▸ h34.symm)).elim, (hzu hiu).elim]

/-- Helper bounding `∑ x ∈ N(u) \ {w}, (deg(x) - |N(x) ∩ N(u)|)` when `deg(u) = 5`,
`v ∈ N(u) \ {w}`, and `∑ x ∈ N(u) \ {w}, |N(x) ∩ N(u)| ≥ k`. -/
private theorem sum_deg_sub_inter_le_of_five {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {Δ k : ℕ} (hΔ : G.maxDegree ≤ Δ)
    {u v w : V} (hu5 : G.degree u = 5) (huv : G.Adj u v) (huw : G.Adj u w) (hvw_ne : v ≠ w)
    (hsave : k ≤ ∑ x ∈ G.neighborFinset u \ {w}, (G.neighborFinset x ∩ G.neighborFinset u).card) :
    ∑ x ∈ G.neighborFinset u \ {w},
        (G.degree x - (G.neighborFinset x ∩ G.neighborFinset u).card) ≤
      G.degree v + 3 * Δ - k := by
  set S := G.neighborFinset u \ {w}
  have hS_card : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u w).mpr huw)),
      G.card_neighborFinset_eq_degree, hu5, Finset.card_singleton]
  have hvS : v ∈ S := Finset.mem_sdiff.mpr
    ⟨(G.mem_neighborFinset u v).mpr huv, Finset.notMem_singleton.mpr hvw_ne⟩
  have hle_each : ∀ x ∈ S, (G.neighborFinset x ∩ G.neighborFinset u).card ≤ G.degree x :=
    fun x _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans
      (G.card_neighborFinset_eq_degree x).le
  have hsub_add : ∑ x ∈ S, (G.degree x - (G.neighborFinset x ∩ G.neighborFinset u).card) +
      ∑ x ∈ S, (G.neighborFinset x ∩ G.neighborFinset u).card = ∑ x ∈ S, G.degree x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ Nat.sub_add_cancel (hle_each x hx)
  have her := Finset.add_sum_erase S (fun x ↦ G.degree x) hvS
  have hrem : ∑ x ∈ S.erase v, G.degree x ≤ (S.erase v).card * Δ := by
    simpa using Finset.sum_le_sum fun x (_ : x ∈ S.erase v) ↦ (G.degree_le_maxDegree x).trans hΔ
  rw [Finset.card_erase_of_mem hvS, hS_card] at hrem
  omega

/-- **Claim 1.13 (`5v_5f_4f_adj`).** If `v` is an `8⁻`-vertex of a minimal counterexample `G`,
`v₁` is
a very bad neighbor of `v`, and `v₂` is a bad neighbor of `v`, then `v₁` and `v₂` are
nonadjacent. -/
theorem IsMinimalCounterexample.very_bad_bad_neighbors_nonadj {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v v₁ v₂ : V} (hv : G.degree v ≤ 8)
    (hv₁ : IsVeryBadNeighbor G P v v₁) (hv₂ : IsBadNeighbor G P v v₂) : ¬ G.Adj v₁ v₂ := by
  classical
  intro h12
  have h2 := hG.isVertexConnected_two
  have hs1 : (distTwoSphere G v₁).card - 1 < 3 * Δ + 4 := by
    have hdeg1 : G.degree v₁ = 5 := hv₁.2.1
    have hsave := card_distTwoSphere_of_forall_isThreeFace (by omega) hv₁.2.2
    rw [hdeg1] at hsave
    have hv_ne_v₂ : v ≠ v₂ := hv₂.1.ne
    have hpair_sub : ({v, v₂} : Finset V) ⊆ G.neighborFinset v₁ :=
      Finset.insert_subset_iff.mpr
        ⟨(G.mem_neighborFinset v₁ v).mpr hv₁.1.symm,
          Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset v₁ v₂).mpr h12)⟩
    have hsum_deg := sum_degree_sdiff_le hG.2.1 hpair_sub
    rw [Finset.sum_pair hv_ne_v₂, Finset.card_pair hv_ne_v₂, hdeg1, hv₂.2.1] at hsum_deg
    omega
  have hs2 : (distTwoSphere G v₂).card < 3 * Δ + 4 := by
    obtain ⟨hvv₂, hv₂_deg, d, hd, _, _, hd_other⟩ := hv₂
    have hcov : ∀ z : V, G.Adj v₁ z → z ≠ v₂ → ¬ G.Adj v₂ z →
        z ∈ (∅ : Finset V) ∨ ∃ x : V, G.Adj v₂ x ∧ x ≠ v₁ ∧ G.Adj x z :=
      fun z h1z hz2 hn2z ↦
        Or.inr (veryBad_five_neighbors_covered h12.symm hv₁.2.1 hv₁.2.2 z h1z hz2 hn2z)
    have hsp := card_distTwoSphere_le_of_extra_neighbors ∅ hcov
    have hsave := (sum_inter_bounds_of_five_one_fourPlus h2 hv₂_deg hd hd_other).2 v₁ h12.symm
    have hsum := sum_deg_sub_inter_le_of_five hG.2.1 hv₂_deg hvv₂.symm h12.symm hv₁.1.ne hsave
    simp only [Finset.card_empty, add_zero] at hsp
    omega
  exact hG.2.2.1
    (exists_colorable_of_deleteEdge_sphere_lt h12 (hG.colorable_deleteEdge h12) hs1 hs2)

/-- **Claim 1.14 (`5v_4f_adj`).** If `v` is a `7`-vertex of a minimal counterexample `G` and
`v₁, v₂` are bad neighbors of `v`, then `v₁` and `v₂` are nonadjacent. -/
theorem IsMinimalCounterexample.bad_neighbors_nonadj_of_seven {Δ : ℕ} {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinimalCounterexample Δ G)
    {P : PlanarRotation G} {v v₁ v₂ : V} (hv : G.degree v = 7)
    (hv₁ : IsBadNeighbor G P v v₁) (hv₂ : IsBadNeighbor G P v v₂) : ¬ G.Adj v₁ v₂ := by
  classical
  intro h12
  have h2 := hG.isVertexConnected_two
  have bound_bad : ∀ {a b : V}, G.Adj a b → IsBadNeighbor G P v a → IsBadNeighbor G P v b →
      (distTwoSphere G a).card < 3 * Δ + 4 := by
    intro a b hab ha hb
    obtain ⟨R, hR_card, hR_cov⟩ := bad_five_neighbors_almost_covered h2 ha.1 hab hb
    have hsp := card_distTwoSphere_le_of_extra_neighbors R hR_cov
    obtain ⟨hva, ha5, d, hd, _, _, hd_other⟩ := ha
    have hsave := (sum_inter_bounds_of_five_one_fourPlus h2 ha5 hd hd_other).2 b hab
    have hsum := sum_deg_sub_inter_le_of_five hG.2.1 ha5 hva.symm hab hb.1.ne hsave
    omega
  have hs1 : (distTwoSphere G v₁).card - 1 < 3 * Δ + 4 := by
    have h := bound_bad h12 hv₁ hv₂; omega
  have hs2 : (distTwoSphere G v₂).card < 3 * Δ + 4 := bound_bad h12.symm hv₂ hv₁
  exact hG.2.2.1
    (exists_colorable_of_deleteEdge_sphere_lt h12 (hG.colorable_deleteEdge h12) hs1 hs2)

end FiveVerticesAndBadNeighbors

end Papers.arxiv_2105_11235
