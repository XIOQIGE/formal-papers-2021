module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2111_03933.GeometricGraph
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Order.Lattice.Nat
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Basic

/-!
# Strict Convex Position, Drawing Families `P(G)` / `P*(G)`, and Geometric Packability

This module formalizes strict convex position, the plane drawing families `P(G)` and `P*(G)`,
geometric subgraphs, geometric packing numbers `p(H, 𝒢)`, and asymptotic geometric packability
from Section 1 (``) and Section 1.1 (*Geometric Graphs*) of Cranston,
Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`):

- **Strict convex position and drawing families**: `InStrictlyConvexPosition`, `planeDrawings`
  (`P(G)`), and `planeConvexDrawings` (`P*(G)`).
- **Subgraphs, packings, and asymptotic geometric packability**: `GeometricSubgraph`,
  `IsGeometricPackingSize`, `geometricPackingNum` (`p(H, 𝒢)`), `AsymptoticallyPackedBy`, and
  `IsGeometricPackable`.

## Main declarations

- `Papers.arxiv_2111_03933.InStrictlyConvexPosition`,
  `Papers.arxiv_2111_03933.inStrictlyConvexPosition_of_fin_three`,
  `Papers.arxiv_2111_03933.planeDrawings`,
  `Papers.arxiv_2111_03933.planeConvexDrawings`.
- `Papers.arxiv_2111_03933.GeometricSubgraph`,
  `Papers.arxiv_2111_03933.IsGeometricPackingSize`,
  `Papers.arxiv_2111_03933.geometricPackingNum`,
  `Papers.arxiv_2111_03933.AsymptoticallyPackedBy`,
  `Papers.arxiv_2111_03933.IsGeometricPackable`,
  `Papers.arxiv_2111_03933.asymptoticallyPackedBy_of_uncovered_bound`,
  `Papers.arxiv_2111_03933.not_asymptoticallyPackedBy_of_le_const`,
  `Papers.arxiv_2111_03933.IsGeometricPackable.mono`.

## Source correspondence

- Section 1 (``) and Section 1.1 (*Geometric Graphs*) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

open Set Filter Topology

/-! ### Section 1: Strict Convex Position -/

section StrictConvexPosition

/-- An indexed family of planar points is in *strictly convex position* if it is in general
position and no point lies in the convex hull of the remaining points. -/
def InStrictlyConvexPosition {ι : Type*} (p : ι → EuclideanSpace ℝ (Fin 2)) : Prop :=
  EuclideanSpace.InGeneralPosition p ∧ ∀ i : ι, p i ∉ convexHull ℝ (p '' {j | j ≠ i})

/-- Direct isometries preserve strict convex position. -/
theorem IsDirectIsometry.inStrictlyConvexPosition {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)}
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) (hp : InStrictlyConvexPosition p) :
    InStrictlyConvexPosition (T ∘ p) := by
  refine ⟨hT.inGeneralPosition hp.1, fun i hmem ↦ ?_⟩
  rw [Set.image_comp, ← hT.image_convexHull] at hmem
  rcases hmem with ⟨q, hq, hTq⟩
  exact hp.2 i (hT.injective hTq ▸ hq)

/-- Strict convex position is invariant under direct isometries. -/
theorem IsDirectIsometry.inStrictlyConvexPosition_iff {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)}
    {T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hT : IsDirectIsometry T) :
    InStrictlyConvexPosition (T ∘ p) ↔ InStrictlyConvexPosition p := by
  refine ⟨fun h ↦ ?_, hT.inStrictlyConvexPosition⟩
  obtain ⟨S, hS, hST, _⟩ := hT.exists_inv
  have hcomp : S ∘ (T ∘ p) = p := funext fun i ↦ hST (p i)
  simpa [hcomp] using hS.inStrictlyConvexPosition h

/-- Strict convex position is preserved under precomposition with any injective map. -/
theorem InStrictlyConvexPosition.comp_injective {ι ι' : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 2)} (hp : InStrictlyConvexPosition p)
    {f : ι' → ι} (hf : Function.Injective f) :
    InStrictlyConvexPosition (p ∘ f) := by
  refine ⟨hp.1.comp_injective hf, fun i hmem ↦ hp.2 (f i) ?_⟩
  have hsub : (p ∘ f) '' {j | j ≠ i} ⊆ p '' {k | k ≠ f i} := by
    rintro _ ⟨j, hj, rfl⟩
    exact ⟨f j, fun h ↦ hj (hf h), rfl⟩
  exact convexHull_mono hsub hmem

/-- Any three planar points in general position are in strictly convex position. -/
theorem inStrictlyConvexPosition_of_fin_three {p : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hgp : EuclideanSpace.InGeneralPosition p) :
    InStrictlyConvexPosition p := by
  refine ⟨hgp, fun i hmem ↦ ?_⟩
  have haff : AffineIndependent ℝ p := hgp.affineIndependent_of_card_le (by simp)
  have hpair : ∀ (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c),
      (∀ l : Fin 3, l = a ∨ l = b ∨ l = c) →
      p a ∉ convexHull ℝ (p '' {l | l ≠ a}) := by
    intro a b c hab hac hbc hcov ha
    have himg : p '' {l | l ≠ a} = ({p b, p c} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨l, hla, rfl⟩
        rcases hcov l with rfl | rfl | rfl
        · exact absurd rfl hla
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨b, hab.symm, rfl⟩
        · exact ⟨c, hac.symm, rfl⟩
    rw [himg, convexHull_pair] at ha
    rcases ha with ⟨t₁, t₂, _, _, htsum, hp_eq⟩
    let w : Fin 3 → ℝ := fun l ↦ if l = a then 1 else if l = b then -t₁ else -t₂
    have huniv : (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
      ext l
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hcov l
    have ha_not : a ∉ ({b, c} : Finset (Fin 3)) := by simp [hab, hac]
    have hw_sum : Finset.univ.sum w = 0 := by
      rw [huniv, Finset.sum_insert ha_not, Finset.sum_pair hbc]
      simp [hab.symm, hac.symm, hbc.symm]
      linarith
    have hw_comb : ∑ l ∈ Finset.univ, w l • p l = 0 := by
      rw [huniv, Finset.sum_insert ha_not, Finset.sum_pair hbc]
      simp only [w, ↓reduceIte, hab.symm, hac.symm, hbc.symm, one_smul]
      calc p a + ((-t₁) • p b + (-t₂) • p c)
          = (t₁ • p b + t₂ • p c) + ((-t₁) • p b + (-t₂) • p c) := by rw [hp_eq]
        _ = 0 := by module
    have hwa := affineIndependent_iff.mp haff Finset.univ w hw_sum hw_comb a (Finset.mem_univ a)
    simp [w] at hwa
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · refine hpair 0 1 2 (by decide) (by decide) (by decide) (fun l ↦ ?_) hmem
    rcases l with ⟨_ | _ | _ | k, hk⟩
    · simp
    · simp
    · simp
    · omega
  · refine hpair 1 0 2 (by decide) (by decide) (by decide) (fun l ↦ ?_) hmem
    rcases l with ⟨_ | _ | _ | k, hk⟩
    · simp
    · simp
    · simp
    · omega
  · refine hpair 2 0 1 (by decide) (by decide) (by decide) (fun l ↦ ?_) hmem
    rcases l with ⟨_ | _ | _ | k, hk⟩
    · simp
    · simp
    · simp
    · omega
  · omega

/-- Congruence preserves strict convex position of geometric graphs. -/
theorem GeometricGraph.Congruent.inStrictlyConvexPosition_iff {m n : ℕ}
    {G₁ : GeometricGraph m} {G₂ : GeometricGraph n} (h : G₁.Congruent G₂) :
    InStrictlyConvexPosition G₁.pos ↔ InStrictlyConvexPosition G₂.pos := by
  rcases h with ⟨e, T, hT, hpos, _⟩
  have hcomp : G₂.pos ∘ e = T ∘ G₁.pos := funext hpos
  constructor
  · intro h1
    have h2 : InStrictlyConvexPosition (G₂.pos ∘ e) := by
      rw [hcomp]
      exact hT.inStrictlyConvexPosition h1
    simpa [Function.comp_def] using h2.comp_injective e.symm.injective
  · intro h2
    have h1 : InStrictlyConvexPosition (T ∘ G₁.pos) := by
      rw [← hcomp]
      exact h2.comp_injective e.injective
    exact hT.inStrictlyConvexPosition_iff.mp h1

end StrictConvexPosition

/-! ### Section 2: Plane Drawing Families `P(G)` and `P*(G)` -/

section DrawingFamilies

private lemma card_edgeFinset_eq_of_graphIso {V W : Type*} [Fintype V] [Fintype W]
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (iso : G₁ ≃g G₂) :
    G₁.edgeFinset.card = G₂.edgeFinset.card := by
  refine Finset.card_bij (fun e _ ↦ Sym2.map iso e) ?_ ?_ ?_
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    rcases e with ⟨u, v⟩
    exact iso.map_rel_iff.mpr he
  · intro e₁ _ e₂ _ h
    exact Sym2.map.injective iso.injective h
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    refine ⟨Sym2.map iso.symm e, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset]
      rcases e with ⟨u, v⟩
      exact iso.symm.map_rel_iff.mpr he
    · rcases e with ⟨u, v⟩
      simp

/-- The set `P(G)` of all plane geometric drawings of an abstract graph `G` on `Fin k`. -/
def planeDrawings {k : ℕ} (G : SimpleGraph (Fin k)) : Set (GeometricGraph k) :=
  { D | D.IsPlane ∧ Nonempty (D.graph ≃g G) }

theorem planeDrawings_def {k : ℕ} (G : SimpleGraph (Fin k)) :
    planeDrawings G = { D | D.IsPlane ∧ Nonempty (D.graph ≃g G) } :=
  rfl

theorem mem_planeDrawings {k : ℕ} {G : SimpleGraph (Fin k)} {D : GeometricGraph k} :
    D ∈ planeDrawings G ↔ D.IsPlane ∧ Nonempty (D.graph ≃g G) :=
  Iff.rfl

/-- The set `P*(G)` of all plane geometric drawings of `G` whose vertices are in strictly convex
position. -/
def planeConvexDrawings {k : ℕ} (G : SimpleGraph (Fin k)) : Set (GeometricGraph k) :=
  { D | D.IsPlane ∧ InStrictlyConvexPosition D.pos ∧ Nonempty (D.graph ≃g G) }

theorem planeConvexDrawings_def {k : ℕ} (G : SimpleGraph (Fin k)) :
    planeConvexDrawings G =
      { D | D.IsPlane ∧ InStrictlyConvexPosition D.pos ∧ Nonempty (D.graph ≃g G) } :=
  rfl

theorem mem_planeConvexDrawings {k : ℕ} {G : SimpleGraph (Fin k)} {D : GeometricGraph k} :
    D ∈ planeConvexDrawings G ↔
      D.IsPlane ∧ InStrictlyConvexPosition D.pos ∧ Nonempty (D.graph ≃g G) :=
  Iff.rfl

/-- Every plane convex drawing of `G` is a plane drawing of `G`: `P*(G) ⊆ P(G)`. -/
theorem planeConvexDrawings_subset_planeDrawings {k : ℕ} (G : SimpleGraph (Fin k)) :
    planeConvexDrawings G ⊆ planeDrawings G :=
  fun _ hD ↦ ⟨hD.1, hD.2.2⟩

/-- The family `P(G)` of plane drawings of `G` is closed under geometric congruence. -/
theorem mem_planeDrawings_of_congruent {k : ℕ} {G : SimpleGraph (Fin k)}
    {D₁ D₂ : GeometricGraph k} (hD₁ : D₁ ∈ planeDrawings G) (hcong : D₁.Congruent D₂) :
    D₂ ∈ planeDrawings G := by
  obtain ⟨iso₁⟩ := hD₁.2
  obtain ⟨iso₁₂⟩ := hcong.nonempty_iso
  exact ⟨hcong.isPlane_iff.mp hD₁.1, ⟨iso₁₂.symm.trans iso₁⟩⟩

/-- The family `P*(G)` of plane convex drawings of `G` is closed under geometric congruence. -/
theorem mem_planeConvexDrawings_of_congruent {k : ℕ} {G : SimpleGraph (Fin k)}
    {D₁ D₂ : GeometricGraph k} (hD₁ : D₁ ∈ planeConvexDrawings G) (hcong : D₁.Congruent D₂) :
    D₂ ∈ planeConvexDrawings G := by
  obtain ⟨iso₁⟩ := hD₁.2.2
  obtain ⟨iso₁₂⟩ := hcong.nonempty_iso
  exact ⟨hcong.isPlane_iff.mp hD₁.1, hcong.inStrictlyConvexPosition_iff.mp hD₁.2.1,
    ⟨iso₁₂.symm.trans iso₁⟩⟩

/-- Every plane drawing in `P(G)` has the same number of edges as `G`. -/
theorem edgeCount_eq_of_mem_planeDrawings {k : ℕ} {G : SimpleGraph (Fin k)}
    [DecidableRel G.Adj] {D : GeometricGraph k} (hD : D ∈ planeDrawings G) :
    D.edgeCount = G.edgeFinset.card := by
  classical
  obtain ⟨iso⟩ := hD.2
  rw [D.edgeCount_eq_card_edgeFinset]
  exact card_edgeFinset_eq_of_graphIso iso

/-- Every plane convex drawing in `P*(G)` has the same number of edges as `G`. -/
theorem edgeCount_eq_of_mem_planeConvexDrawings {k : ℕ} {G : SimpleGraph (Fin k)}
    [DecidableRel G.Adj] {D : GeometricGraph k} (hD : D ∈ planeConvexDrawings G) :
    D.edgeCount = G.edgeFinset.card :=
  edgeCount_eq_of_mem_planeDrawings (planeConvexDrawings_subset_planeDrawings G hD)

/-- Any two plane drawings in `P(G)` have the same edge count. -/
theorem edgeCount_eq_edgeCount_of_mem_planeDrawings {k : ℕ} {G : SimpleGraph (Fin k)}
    {D₁ D₂ : GeometricGraph k} (hD₁ : D₁ ∈ planeDrawings G) (hD₂ : D₂ ∈ planeDrawings G) :
    D₁.edgeCount = D₂.edgeCount := by
  classical
  rw [edgeCount_eq_of_mem_planeDrawings hD₁, edgeCount_eq_of_mem_planeDrawings hD₂]

/-- Any two plane convex drawings in `P*(G)` have the same edge count. -/
theorem edgeCount_eq_edgeCount_of_mem_planeConvexDrawings {k : ℕ} {G : SimpleGraph (Fin k)}
    {D₁ D₂ : GeometricGraph k}
    (hD₁ : D₁ ∈ planeConvexDrawings G) (hD₂ : D₂ ∈ planeConvexDrawings G) :
    D₁.edgeCount = D₂.edgeCount :=
  edgeCount_eq_edgeCount_of_mem_planeDrawings
    (planeConvexDrawings_subset_planeDrawings G hD₁)
    (planeConvexDrawings_subset_planeDrawings G hD₂)

end DrawingFamilies

/-! ### Section 3: Geometric Subgraphs, Packings, and Asymptotic Packability -/

section Packings

/-- A geometric subgraph of a host geometric graph `H` on `k` vertices, specified by an injective
vertex embedding `emb : Fin k ↪ Fin n` and a simple graph on `Fin k` whose edges are present in
`H`. -/
@[ext]
structure GeometricSubgraph {n : ℕ} (H : GeometricGraph n) (k : ℕ) where
  /-- Injection from the subgraph's vertices into the host vertices. -/
  emb : Fin k ↪ Fin n
  /-- The underlying simple graph on `Fin k`. -/
  graph : SimpleGraph (Fin k)
  /-- Every edge of the subgraph is an edge of the host graph `H`. -/
  adj_le : ∀ ⦃u v : Fin k⦄, graph.Adj u v → H.graph.Adj (emb u) (emb v)

/-- Realize a geometric subgraph of `H` as a standalone geometric graph on `k` vertices. -/
def GeometricSubgraph.toGeometricGraph {n k : ℕ} {H : GeometricGraph n}
    (S : GeometricSubgraph H k) : GeometricGraph k where
  pos := H.pos ∘ S.emb
  inGeneralPosition := H.inGeneralPosition.comp_injective S.emb.injective
  graph := S.graph

/-- The finite set of host edges in `Sym2 (Fin n)` belonging to the geometric subgraph `S`. -/
noncomputable def GeometricSubgraph.edgeFinset {n k : ℕ} {H : GeometricGraph n}
    (S : GeometricSubgraph H k) : Finset (Sym2 (Fin n)) := by
  classical exact S.graph.edgeFinset.image (Sym2.map S.emb)

theorem GeometricSubgraph.edgeFinset_def {n k : ℕ} {H : GeometricGraph n}
    (S : GeometricSubgraph H k) :
    S.edgeFinset = by classical exact S.graph.edgeFinset.image (Sym2.map S.emb) :=
  rfl

theorem GeometricSubgraph.mem_edgeFinset {n k : ℕ} {H : GeometricGraph n}
    (S : GeometricSubgraph H k) (e : Sym2 (Fin n)) :
    e ∈ S.edgeFinset ↔ ∃ u v : Fin k, S.graph.Adj u v ∧ e = s(S.emb u, S.emb v) := by
  classical
  rw [GeometricSubgraph.edgeFinset_def, Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ u v => exact ⟨u, v, he', rfl⟩
  · rintro ⟨u, v, hadj, rfl⟩
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩

/-- The cardinality of `S.edgeFinset` equals the edge count of `S.toGeometricGraph`. -/
theorem GeometricSubgraph.card_edgeFinset {n k : ℕ} {H : GeometricGraph n}
    (S : GeometricSubgraph H k) :
    S.edgeFinset.card = S.toGeometricGraph.edgeCount := by
  classical
  simp only [GeometricSubgraph.edgeFinset]
  rw [Finset.card_image_of_injective _ (Sym2.map.injective S.emb.injective),
    S.toGeometricGraph.edgeCount_eq_card_edgeFinset]
  rfl

/-- Every host edge in `S.edgeFinset` is an edge of the host graph `H`. -/
theorem GeometricSubgraph.edgeFinset_subset {n k : ℕ} {H : GeometricGraph n}
    (S : GeometricSubgraph H k) [DecidableRel H.graph.Adj] :
    S.edgeFinset ⊆ H.graph.edgeFinset := by
  classical
  intro e he
  simp only [GeometricSubgraph.edgeFinset, Finset.mem_image] at he
  rcases he with ⟨e', he', rfl⟩
  rw [SimpleGraph.mem_edgeFinset] at he' ⊢
  rcases e' with ⟨u, v⟩
  exact S.adj_le he'

/-- `H` admits a `𝒢`-packing of size `m`: a family of `m` pairwise edge-disjoint geometric
subgraphs of `H`, each congruent to some member of `𝒢`. -/
def IsGeometricPackingSize {n k : ℕ} (H : GeometricGraph n)
    (𝒢 : Set (GeometricGraph k)) (m : ℕ) : Prop :=
  ∃ (copies : Fin m → GeometricSubgraph H k),
    (∀ i, ∃ G' ∈ 𝒢, (copies i).toGeometricGraph.Congruent G') ∧
    Pairwise (fun i j ↦ Disjoint (copies i).edgeFinset (copies j).edgeFinset)

/-- Every geometric graph admits a packing of size `0`. -/
theorem isGeometricPackingSize_zero {n k : ℕ} (H : GeometricGraph n)
    (𝒢 : Set (GeometricGraph k)) :
    IsGeometricPackingSize H 𝒢 0 :=
  ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩

/-- Admitting a `𝒢`-packing of size `m` is monotone in the family `𝒢`. -/
theorem IsGeometricPackingSize.mono {n k m : ℕ} {H : GeometricGraph n}
    {𝒢₁ 𝒢₂ : Set (GeometricGraph k)} (hsub : 𝒢₁ ⊆ 𝒢₂)
    (hm : IsGeometricPackingSize H 𝒢₁ m) :
    IsGeometricPackingSize H 𝒢₂ m := by
  rcases hm with ⟨copies, hcong, hdisj⟩
  exact ⟨copies, fun i ↦ let ⟨G', hG', hc⟩ := hcong i; ⟨G', hsub hG', hc⟩, hdisj⟩

/-- The geometric packing number `p(H, 𝒢)`: the maximum cardinality of a `𝒢`-packing of `H`. -/
noncomputable def geometricPackingNum {n k : ℕ} (H : GeometricGraph n)
    (𝒢 : Set (GeometricGraph k)) : ℕ :=
  sSup { m | IsGeometricPackingSize H 𝒢 m }

/-- If every graph in `𝒢` has at least `e` edges and `H` has a `𝒢`-packing of size `m`, then
`m * e ≤ H.edgeCount`. -/
theorem mul_edgeCount_le_of_isGeometricPackingSize {n k e m : ℕ} {H : GeometricGraph n}
    {𝒢 : Set (GeometricGraph k)} (he : ∀ G' ∈ 𝒢, e ≤ G'.edgeCount)
    (hm : IsGeometricPackingSize H 𝒢 m) :
    m * e ≤ H.edgeCount := by
  classical
  rcases hm with ⟨copies, hcong, hdisj⟩
  have hsub : Finset.univ.biUnion (fun i : Fin m ↦ (copies i).edgeFinset) ⊆ H.graph.edgeFinset := by
    intro edge hedge
    rcases Finset.mem_biUnion.mp hedge with ⟨i, _, hi⟩
    exact (copies i).edgeFinset_subset hi
  have hcard_le : (Finset.univ.biUnion (fun i : Fin m ↦ (copies i).edgeFinset)).card ≤
      H.edgeCount := by
    rw [H.edgeCount_eq_card_edgeFinset]
    exact Finset.card_le_card hsub
  have hcard_eq : (Finset.univ.biUnion (fun i : Fin m ↦ (copies i).edgeFinset)).card =
      ∑ i : Fin m, (copies i).edgeFinset.card :=
    Finset.card_biUnion (fun i _ j _ hij ↦ hdisj hij)
  have hterm : ∀ i : Fin m, e ≤ (copies i).edgeFinset.card := by
    intro i
    rcases hcong i with ⟨G', hG', hc⟩
    rw [(copies i).card_edgeFinset, hc.edgeCount_eq]
    exact he G' hG'
  calc m * e = ∑ _ : Fin m, e := by simp
    _ ≤ ∑ i : Fin m, (copies i).edgeFinset.card := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (Finset.univ.biUnion (fun i : Fin m ↦ (copies i).edgeFinset)).card := hcard_eq.symm
    _ ≤ H.edgeCount := hcard_le

/-- If every graph in `𝒢` has at least one edge, the set of achievable `𝒢`-packing sizes in `H`
is bounded above by `H.edgeCount`. -/
theorem bddAbove_isGeometricPackingSize {n k : ℕ} (H : GeometricGraph n)
    {𝒢 : Set (GeometricGraph k)} (hpos : ∀ G' ∈ 𝒢, 0 < G'.edgeCount) :
    BddAbove { m | IsGeometricPackingSize H 𝒢 m } := by
  refine ⟨H.edgeCount, fun m hm ↦ ?_⟩
  simpa using mul_edgeCount_le_of_isGeometricPackingSize (e := 1) (fun G' hG' ↦ hpos G' hG') hm

/-- When every graph in `𝒢` has at least one edge, the supremum `geometricPackingNum H 𝒢` is
attained by an actual `𝒢`-packing of `H`. -/
theorem isGeometricPackingSize_geometricPackingNum {n k : ℕ} (H : GeometricGraph n)
    {𝒢 : Set (GeometricGraph k)} (hpos : ∀ G' ∈ 𝒢, 0 < G'.edgeCount) :
    IsGeometricPackingSize H 𝒢 (geometricPackingNum H 𝒢) :=
  Nat.sSup_mem ⟨0, isGeometricPackingSize_zero H 𝒢⟩ (bddAbove_isGeometricPackingSize H hpos)

/-- Any achievable `𝒢`-packing size `m` is at most `geometricPackingNum H 𝒢`. -/
theorem le_geometricPackingNum {n k m : ℕ} {H : GeometricGraph n}
    {𝒢 : Set (GeometricGraph k)} (hpos : ∀ G' ∈ 𝒢, 0 < G'.edgeCount)
    (hm : IsGeometricPackingSize H 𝒢 m) :
    m ≤ geometricPackingNum H 𝒢 :=
  le_csSup (bddAbove_isGeometricPackingSize H hpos) hm

/-- The total number of edges covered by a maximum `𝒢`-packing of `H` cannot exceed
`H.edgeCount`. -/
theorem geometricPackingNum_mul_le {n k e : ℕ} (H : GeometricGraph n)
    {𝒢 : Set (GeometricGraph k)} (he : ∀ G' ∈ 𝒢, e ≤ G'.edgeCount) (he0 : 0 < e) :
    geometricPackingNum H 𝒢 * e ≤ H.edgeCount :=
  mul_edgeCount_le_of_isGeometricPackingSize he
    (isGeometricPackingSize_geometricPackingNum H fun G' hG' ↦ lt_of_lt_of_le he0 (he G' hG'))

/-- The geometric packing number is monotone in the packed family `𝒢`. -/
theorem geometricPackingNum_mono {n k : ℕ} (H : GeometricGraph n)
    {𝒢₁ 𝒢₂ : Set (GeometricGraph k)} (hsub : 𝒢₁ ⊆ 𝒢₂)
    (hpos : ∀ G' ∈ 𝒢₂, 0 < G'.edgeCount) :
    geometricPackingNum H 𝒢₁ ≤ geometricPackingNum H 𝒢₂ :=
  csSup_le_csSup (bddAbove_isGeometricPackingSize H hpos)
    ⟨0, isGeometricPackingSize_zero H 𝒢₁⟩ (fun _ hm ↦ hm.mono hsub)

/-- The geometric packing number for an empty family is `0`. -/
theorem geometricPackingNum_eq_zero_of_empty {n k : ℕ} (H : GeometricGraph n) :
    geometricPackingNum H (∅ : Set (GeometricGraph k)) = 0 := by
  have hset : { m | IsGeometricPackingSize H (∅ : Set (GeometricGraph k)) m } = {0} := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨copies, hcong, _⟩
      by_contra hm
      rcases hcong ⟨0, Nat.pos_of_ne_zero hm⟩ with ⟨_, hmem, _⟩
      exact hmem
    · rintro rfl
      exact isGeometricPackingSize_zero H ∅
  rw [geometricPackingNum, hset, csSup_singleton]

/-- A sequence `H` of `n`-vertex geometric graphs is *asymptotically packed* by a family `𝒢` of
`e`-edge geometric graphs (`e > 0`) if the fraction of edges of `H n` covered by a maximum
`𝒢`-packing converges to `1` as `n → ∞`. -/
def AsymptoticallyPackedBy {k : ℕ} (H : (n : ℕ) → GeometricGraph n)
    (𝒢 : Set (GeometricGraph k)) (e : ℕ) : Prop :=
  (∀ G' ∈ 𝒢, G'.edgeCount = e) ∧ 0 < e ∧
    Tendsto
      (fun n : ℕ ↦ ((geometricPackingNum (H n) 𝒢 * e : ℕ) : ℝ) / ((H n).edgeCount : ℝ))
      atTop (nhds 1)

/-- A family `𝒢` of `e`-edge geometric graphs is *geometric-packable* if every sequence of complete
geometric graphs on `n` vertices can be asymptotically packed by `𝒢`. -/
def IsGeometricPackable {k : ℕ} (𝒢 : Set (GeometricGraph k)) (e : ℕ) : Prop :=
  ∀ (H : (n : ℕ) → GeometricGraph n), (∀ n, (H n).graph = ⊤) → AsymptoticallyPackedBy H 𝒢 e

/-- If the number of edges of `H n` left uncovered by a maximum `𝒢`-packing is bounded above by
`r n` with `r n / (H n).edgeCount → 0`, then `H` is asymptotically packed by `𝒢`. -/
theorem asymptoticallyPackedBy_of_uncovered_bound {k e : ℕ}
    {H : (n : ℕ) → GeometricGraph n} {𝒢 : Set (GeometricGraph k)} {r : ℕ → ℝ}
    (he : ∀ G' ∈ 𝒢, G'.edgeCount = e) (he0 : 0 < e)
    (hpos : ∀ᶠ n in atTop, 0 < (H n).edgeCount)
    (hr : ∀ᶠ n in atTop,
      ((H n).edgeCount : ℝ) - ((geometricPackingNum (H n) 𝒢 * e : ℕ) : ℝ) ≤ r n)
    (htend : Tendsto (fun n : ℕ ↦ r n / ((H n).edgeCount : ℝ)) atTop (nhds 0)) :
    AsymptoticallyPackedBy H 𝒢 e := by
  refine ⟨he, he0, ?_⟩
  have hlo : Tendsto (fun n : ℕ ↦ 1 - r n / ((H n).edgeCount : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub htend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos, hr] with n hn hnr
    have hn' : (0 : ℝ) < ((H n).edgeCount : ℝ) := Nat.cast_pos.mpr hn
    rw [show 1 - r n / ((H n).edgeCount : ℝ) =
        (((H n).edgeCount : ℝ) - r n) / ((H n).edgeCount : ℝ) by field_simp [hn'.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hn'.le
  · filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < ((H n).edgeCount : ℝ) := Nat.cast_pos.mpr hn
    have hmul : geometricPackingNum (H n) 𝒢 * e ≤ (H n).edgeCount :=
      geometricPackingNum_mul_le (H n) (fun G' hG' ↦ (he G' hG').ge) he0
    rw [div_le_one hn']
    exact_mod_cast hmul

/-- If the fraction of edges of `H n` covered by a maximum `𝒢`-packing is eventually bounded above
by a constant `c < 1`, then `H` is not asymptotically packed by `𝒢`. -/
theorem not_asymptoticallyPackedBy_of_le_const {k e : ℕ}
    {H : (n : ℕ) → GeometricGraph n} {𝒢 : Set (GeometricGraph k)} {c : ℝ}
    (hc : c < 1)
    (hbound : ∀ᶠ n in atTop,
      ((geometricPackingNum (H n) 𝒢 * e : ℕ) : ℝ) / ((H n).edgeCount : ℝ) ≤ c) :
    ¬ AsymptoticallyPackedBy H 𝒢 e := by
  rintro ⟨_, _, htend⟩
  have hle : (1 : ℝ) ≤ c := le_of_tendsto htend hbound
  linarith

/-- Geometric packability is monotone with respect to inclusion of uniform `e`-edge families. -/
theorem IsGeometricPackable.mono {k e : ℕ} {𝒢₁ 𝒢₂ : Set (GeometricGraph k)}
    (hpack : IsGeometricPackable 𝒢₁ e) (hsub : 𝒢₁ ⊆ 𝒢₂)
    (he : ∀ G' ∈ 𝒢₂, G'.edgeCount = e) :
    IsGeometricPackable 𝒢₂ e := by
  intro H htop
  rcases hpack H htop with ⟨_, he0, htend₁⟩
  refine ⟨he, he0, ?_⟩
  have hpos : ∀ᶠ n in atTop, 0 < (H n).edgeCount := by
    rw [eventually_atTop]
    refine ⟨2, fun n hn ↦ ?_⟩
    rw [(H n).edgeCount_eq_choose_two_of_graph_eq_top (htop n)]
    exact Nat.choose_pos hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend₁ tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < ((H n).edgeCount : ℝ) := Nat.cast_pos.mpr hn
    have hmono : geometricPackingNum (H n) 𝒢₁ ≤ geometricPackingNum (H n) 𝒢₂ :=
      geometricPackingNum_mono (H n) hsub (fun G' hG' ↦ by rw [he G' hG']; exact he0)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right e hmono) hn'.le
  · filter_upwards [hpos] with n hn
    have hn' : (0 : ℝ) < ((H n).edgeCount : ℝ) := Nat.cast_pos.mpr hn
    have hmul : geometricPackingNum (H n) 𝒢₂ * e ≤ (H n).edgeCount :=
      geometricPackingNum_mul_le (H n) (fun G' hG' ↦ (he G' hG').ge) he0
    rw [div_le_one hn']
    exact_mod_cast hmul

end Packings

end Papers.arxiv_2111_03933
