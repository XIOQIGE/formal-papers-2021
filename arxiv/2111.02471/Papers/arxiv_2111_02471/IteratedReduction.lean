module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauren L. Rose, Jeff Suzuki, "Generalized
   integer splines on arbitrary graphs", arXiv:2111.02471, https://arxiv.org/abs/2111.02471,
   DOI: https://doi.org/10.1016/j.disc.2022.113139. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02471.CollapseExamples
public import Papers.arxiv_2111_02471.ReductionHom

/-!
# Iterated Vertex-Collapse Homomorphisms and Reduction onto `K_2`

Formalizes the single-vertex and iterated vertex-collapse restriction homomorphisms between
generalized integer spline modules, surjectivity and kernel characterizations, reduction onto
`S_{K_2}`, and the `Y`-`Δ` reduction example (Section 3 of Lauren L. Rose and Jeff Suzuki,
*Generalized Integer Splines on Arbitrary Graphs*, `arXiv:2111.02471`,
`journal.tex`).

## Main declarations

* `Papers.arxiv_2111_02471.collapseVertexRestrict`,
  `Papers.arxiv_2111_02471.collapseVertexRestrict_apply`,
  `Papers.arxiv_2111_02471.collapseVertexRestrict_surjective`,
  `Papers.arxiv_2111_02471.mem_ker_collapseVertexRestrict_iff`: single-vertex collapse restriction
  homomorphism, surjectivity, and kernel characterization.
* `Papers.arxiv_2111_02471.vertexSet_collapseVertexList_subset`,
  `Papers.arxiv_2111_02471.collapseVertexList_finite_vertexSet`,
  `Papers.arxiv_2111_02471.collapseVertexList_append_graph_eq`,
  `Papers.arxiv_2111_02471.collapseVertexList_append_weight_eq`,
  `Papers.arxiv_2111_02471.collapseVertexListRestrict`,
  `Papers.arxiv_2111_02471.collapseVertexListRestrict_apply`,
  `Papers.arxiv_2111_02471.collapseVertexListRestrict_nil`,
  `Papers.arxiv_2111_02471.collapseVertexListRestrict_append`,
  `Papers.arxiv_2111_02471.collapseVertexListRestrict_append_singleton`,
  `Papers.arxiv_2111_02471.collapseVertexListRestrict_surjective`,
  `Papers.arxiv_2111_02471.collapseVertexListRestrict_surjective_of_simple`,
  `Papers.arxiv_2111_02471.mem_ker_collapseVertexListRestrict_iff`,
  `Papers.arxiv_2111_02471.ker_collapseVertexListRestrict_eq_flowUp`: iterated vertex-collapse
  restriction homomorphism, compatibility with empty and concatenated lists, surjectivity, and
  flow-up class kernel description.
* `Papers.arxiv_2111_02471.restrictToK2_surjective`: reduction of a finite connected multigraph
  onto `K_2` with surjective spline restriction and coordinate extension.
* `Papers.arxiv_2111_02471.yGraph_reduction_example`: explicit `Y`-`Δ` reduction surjectivity
  and rank-`1` kernel span on `yGraph` with edge weights `yGraphWeight a b c`.

## Source correspondence

Anchored strictly to `journal.tex` (Section 3, lines 391–489):

* Example 3.5 (lines 391–432): `yGraph_reduction_example`.
* Theorem `\label{theorem:reductionmap}` (lines 469–480): `collapseVertexRestrict`,
  `collapseVertexListRestrict`, `collapseVertexListRestrict_surjective`,
  `collapseVertexListRestrict_surjective_of_simple`, `mem_ker_collapseVertexListRestrict_iff`,
  `ker_collapseVertexListRestrict_eq_flowUp`.
* Corollary 3.9 (lines 482–489): `restrictToK2_surjective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2111_02471

open scoped Graph Sym2
open Graph

section VertexCollapseReduction

variable {α β : Type*}

private theorem collapseVertexRestrict_well (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (v : α) :
    ∀ g ∈ splineSubmodule G A,
      (fun x : V(collapseVertex G v) ↦ g ⟨x.1, Set.sdiff_subset x.2⟩) ∈
        splineSubmodule (collapseVertex G v) (collapseVertexWeight G A v) := by
  intro g hg
  have hE : Finite E(starClique G v) := starClique_finite_edgeSet_of_simple G v
  have hsc := (starCliqueRestrict G A v ⟨g, hg⟩).2
  have hsc_fun : (starCliqueRestrict G A v ⟨g, hg⟩).1 =
      fun x : V(starClique G v) ↦ g ⟨x.1, Set.sdiff_subset x.2⟩ :=
    funext fun x ↦ starCliqueRestrict_apply G A v ⟨g, hg⟩ x
  rw [hsc_fun, ← collapseMultiEdges_splineSubmodule_eq (starClique G v)
    (starCliqueWeight G A v)] at hsc
  change (fun x : V(collapseVertex G v) ↦ g ⟨x.1, Set.sdiff_subset x.2⟩) ∈
      splineSubmodule (collapseVertex G v)
        (collapseMultiEdgesWeight (starClique G v) (starCliqueWeight G A v)) at hsc
  rwa [collapseVertexWeight_def]

/-- Coordinate restriction `ℤ`-linear map from `splineSubmodule G A` to the spline module after
one combined vertex-collapse step `collapseVertex G v` on a finite simple multigraph `G`. -/
noncomputable def collapseVertexRestrict (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (v : α) :
    splineSubmodule G A →ₗ[ℤ]
      splineSubmodule (collapseVertex G v) (collapseVertexWeight G A v) :=
  splineRestrict Set.sdiff_subset (collapseVertexRestrict_well G A v)

@[simp↓]
theorem collapseVertexRestrict_apply (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (v : α) (g : splineSubmodule G A) (x : V(collapseVertex G v)) :
    (collapseVertexRestrict G A v g).1 x = g.1 ⟨x.1, Set.sdiff_subset x.2⟩ := by
  rfl

private theorem collapseVertexRestrict_eq_comp (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (v : α) :
    collapseVertexRestrict G A v =
      (@splineSubmoduleCongr _ _ (collapseMultiEdges (starClique G v)) (collapseVertex G v)
        (collapseMultiEdgesWeight (starClique G v) (starCliqueWeight G A v))
        (collapseVertexWeight G A v) rfl
        (fun e _ ↦ (congrFun (collapseVertexWeight_def G A v) e).symm)).toLinearMap.comp
        ((@collapseMultiEdgesEquiv _ _ (starClique G v)
          (starClique_finite_edgeSet_of_simple G v) (starCliqueWeight G A v)).toLinearMap.comp
          (starCliqueRestrict G A v)) := by
  ext g x
  have := starClique_finite_edgeSet_of_simple G v
  have h1 := splineSubmoduleCongr_apply
    (rfl : collapseMultiEdges (starClique G v) = collapseVertex G v)
    (fun e _ ↦ (congrFun (collapseVertexWeight_def G A v) e).symm)
    (collapseMultiEdgesEquiv (starClique G v) (starCliqueWeight G A v)
      (starCliqueRestrict G A v g)) x
  have h2 := collapseMultiEdgesEquiv_apply (starClique G v) (starCliqueWeight G A v)
    (starCliqueRestrict G A v g) ⟨x.1, x.2⟩
  have h3 := starCliqueRestrict_apply G A v g ⟨x.1, x.2⟩
  exact (collapseVertexRestrict_apply G A v g x).trans (h1.trans (h2.trans h3)).symm

/-- `collapseVertexRestrict` is surjective on any finite simple multigraph. -/
theorem collapseVertexRestrict_surjective (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (v : α) :
    Function.Surjective (collapseVertexRestrict G A v) := by
  rw [collapseVertexRestrict_eq_comp]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe]
  exact (LinearEquiv.surjective _).comp
    ((LinearEquiv.surjective _).comp (starCliqueRestrict_surjective_of_finite G A v))

/-- Coordinate characterization of the kernel of `collapseVertexRestrict`: a spline lies in the
kernel if and only if it vanishes at every actual vertex distinct from `v`. -/
theorem mem_ker_collapseVertexRestrict_iff (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (v : α) (g : splineSubmodule G A) :
    g ∈ LinearMap.ker (collapseVertexRestrict G A v) ↔ ∀ x : V(G), x.1 ≠ v → g.1 x = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, funext_iff]
  constructor
  · intro h x hx
    exact h ⟨x.1, x.2, hx⟩
  · intro h y
    exact h ⟨y.1, Set.sdiff_subset y.2⟩ y.2.2

/-- The actual vertices remaining after `collapseVertexList G A L` are a subset of `V(G)`. -/
theorem vertexSet_collapseVertexList_subset (G : Graph α β) (A : β → ℕ) (L : List α) :
    V((collapseVertexList G A L).1) ⊆ V(G) := by
  rw [vertexSet_collapseVertexList]
  exact Set.sdiff_subset

/-- Iterated vertex collapse preserves finiteness of the actual vertex set. -/
theorem collapseVertexList_finite_vertexSet (G : Graph α β) [Finite V(G)] (A : β → ℕ)
    (L : List α) :
    Finite V((collapseVertexList G A L).1) :=
  Set.Finite.to_subtype
    ((Set.finite_coe_iff.mp ‹Finite V(G)›).subset (vertexSet_collapseVertexList_subset G A L))

private theorem vertexSet_foldl_collapseStep_subset
    (p : Graph α (Sym2 α) × (Sym2 α → ℕ)) (L : List α) :
    V((L.foldl collapseStep p).1) ⊆ V(p.1) := by
  induction L generalizing p with
  | nil => exact Set.Subset.rfl
  | cons a L ih =>
    rw [List.foldl_cons]
    refine (ih (collapseStep p a)).trans ?_
    rw [collapseStep_def, vertexSet_collapseVertex]
    exact Set.sdiff_subset

private theorem foldl_collapseStep_well :
    ∀ (L : List α) (p : Graph α (Sym2 α) × (Sym2 α → ℕ)),
      p.1.Simple → Finite V(p.1) →
      ∀ g ∈ splineSubmodule p.1 p.2,
        (fun x : V((L.foldl collapseStep p).1) ↦
            g ⟨x.1, vertexSet_foldl_collapseStep_subset p L x.2⟩) ∈
          splineSubmodule (L.foldl collapseStep p).1 (L.foldl collapseStep p).2 := by
  intro L
  induction L with
  | nil =>
    intro p _ _ g hg
    exact hg
  | cons a L ih =>
    intro p hp hfin g hg
    have hfold : (a :: L).foldl collapseStep p = L.foldl collapseStep (collapseStep p a) :=
      List.foldl_cons
    have hstep_eq := collapseStep_def p a
    have ha_simple : (collapseStep p a).1.Simple := by
      rw [hstep_eq]
      exact collapseVertex_simple p.1 a
    have ha_fin : Finite V((collapseStep p a).1) := by
      rw [hstep_eq, vertexSet_collapseVertex]
      exact Set.Finite.to_subtype (Set.finite_coe_iff.mp hfin).sdiff
    have hg_step :
        (fun x : V((collapseStep p a).1) ↦
            g ⟨x.1, by
              have h1 : (collapseStep p a).1 = collapseVertex p.1 a := congrArg Prod.fst hstep_eq
              have hx : x.1 ∈ V(collapseVertex p.1 a) := h1 ▸ x.2
              exact hx.1⟩) ∈
          splineSubmodule (collapseStep p a).1 (collapseStep p a).2 := by
      let hg1 := @collapseVertexRestrict _ _ p.1 hp hfin p.2 a ⟨g, hg⟩
      have h1 : collapseVertex p.1 a = (collapseStep p a).1 := (congrArg Prod.fst hstep_eq).symm
      have h2 : ∀ e ∈ E(collapseVertex p.1 a),
          collapseVertexWeight p.1 p.2 a e = (collapseStep p a).2 e := fun e _ ↦
        congrFun (congrArg Prod.snd hstep_eq).symm e
      have hmem := (splineSubmoduleCongr h1 h2 hg1).2
      have heq : (splineSubmoduleCongr h1 h2 hg1).1 = fun x : V((collapseStep p a).1) ↦
          g ⟨x.1, (by rw [h1]; exact x.2 : x.1 ∈ V(collapseVertex p.1 a)).1⟩ := by
        ext x
        exact (splineSubmoduleCongr_apply h1 h2 hg1 x).trans
          (collapseVertexRestrict_apply p.1 p.2 a ⟨g, hg⟩
            ⟨x.1, (by rw [h1]; exact x.2 : x.1 ∈ V(collapseVertex p.1 a))⟩)
      rw [← heq]
      exact hmem
    have h_ih := ih (collapseStep p a) ha_simple ha_fin _ hg_step
    have hG : (L.foldl collapseStep (collapseStep p a)).1 = ((a :: L).foldl collapseStep p).1 :=
      congrArg Prod.fst hfold.symm
    have hA : ∀ e ∈ E((L.foldl collapseStep (collapseStep p a)).1),
        (L.foldl collapseStep (collapseStep p a)).2 e = ((a :: L).foldl collapseStep p).2 e :=
      fun e _ ↦ congrFun (congrArg Prod.snd hfold.symm) e
    exact (splineSubmoduleCongr hG hA ⟨_, h_ih⟩).2

private theorem collapseVertexListRestrict_well (G : Graph α β) [Finite V(G)]
    (A : β → ℕ) (L : List α) :
    ∀ g ∈ splineSubmodule G A,
      (fun x : V((collapseVertexList G A L).1) ↦
          g ⟨x.1, vertexSet_collapseVertexList_subset G A L x.2⟩) ∈
        splineSubmodule (collapseVertexList G A L).1 (collapseVertexList G A L).2 := by
  intro g hg
  have hg_cm := (collapseMultiEdgesRestrict G A ⟨g, hg⟩).2
  have hcm_fun : (collapseMultiEdgesRestrict G A ⟨g, hg⟩).1 =
      fun x : V(collapseMultiEdges G) ↦ g ⟨x.1, x.2⟩ :=
    funext fun x ↦ collapseMultiEdgesRestrict_apply G A ⟨g, hg⟩ x
  rw [hcm_fun] at hg_cm
  have hfin_cm : Finite V(collapseMultiEdges G) := by
    rw [vertexSet_collapseMultiEdges]
    infer_instance
  have h_fold := foldl_collapseStep_well L
    (collapseMultiEdges G, collapseMultiEdgesWeight G A)
    (collapseMultiEdges_simple G) hfin_cm _ hg_cm
  have hG_eq : (L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A)).1 =
      (collapseVertexList G A L).1 :=
    congrArg Prod.fst (collapseVertexList_def G A L).symm
  have hA_eq :
      ∀ e ∈ E((L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A)).1),
        (L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A)).2 e =
          (collapseVertexList G A L).2 e :=
    fun e _ ↦ congrFun (congrArg Prod.snd (collapseVertexList_def G A L).symm) e
  exact (splineSubmoduleCongr hG_eq hA_eq ⟨_, h_fold⟩).2

/-- Coordinate restriction `ℤ`-linear map from `splineSubmodule G A` to the spline module after
iterated vertex collapse along `L`, defined for any multigraph `G` with finitely many actual
vertices. -/
noncomputable def collapseVertexListRestrict (G : Graph α β) [Finite V(G)]
    (A : β → ℕ) (L : List α) :
    splineSubmodule G A →ₗ[ℤ]
      splineSubmodule (collapseVertexList G A L).1 (collapseVertexList G A L).2 :=
  splineRestrict (vertexSet_collapseVertexList_subset G A L)
    (collapseVertexListRestrict_well G A L)

@[simp]
theorem collapseVertexListRestrict_apply (G : Graph α β) [Finite V(G)] (A : β → ℕ)
    (L : List α) (g : splineSubmodule G A) (x : V((collapseVertexList G A L).1)) :
    (collapseVertexListRestrict G A L g).1 x =
      g.1 ⟨x.1, vertexSet_collapseVertexList_subset G A L x.2⟩ := by
  rfl

/-- For the empty vertex list, `collapseVertexListRestrict` agrees with
`collapseMultiEdgesRestrict` up to the canonical identification of `collapseVertexList G A []`
with `(collapseMultiEdges G, collapseMultiEdgesWeight G A)`. -/
theorem collapseVertexListRestrict_nil (G : Graph α β) [Finite V(G)] (A : β → ℕ) :
    collapseVertexListRestrict G A [] =
      (splineSubmoduleCongr
        (congrArg Prod.fst (collapseVertexList_nil G A)).symm
        (fun e _ ↦
          congrFun
            (congrArg Prod.snd (collapseVertexList_nil G A)).symm e)).toLinearMap.comp
        (collapseMultiEdgesRestrict G A) :=
  LinearMap.ext fun g ↦ Subtype.ext <| funext fun x ↦ by
    simp only [collapseVertexListRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      splineSubmoduleCongr_apply, collapseMultiEdgesRestrict_apply]
    rfl

private theorem collapseMultiEdges_eq_self_of_isLink_sym2 (H : Graph α (Sym2 α)) [H.Simple]
    (hlink : ∀ ⦃e x y⦄, H.IsLink e x y → e = s(x, y)) :
    collapseMultiEdges H = H := by
  refine Graph.ext rfl fun e x y ↦ ?_
  rw [collapseMultiEdges_isLink]
  refine ⟨fun ⟨_, heq, ⟨e', he'⟩⟩ ↦ ?_, fun h ↦ ⟨h.ne, hlink h, h.adj⟩⟩
  rw [heq, ← hlink he']
  exact he'

private theorem collapseMultiEdgesWeight_eqOn_of_isLink_sym2 (H : Graph α (Sym2 α)) [H.Simple]
    (hlink : ∀ ⦃e x y⦄, H.IsLink e x y → e = s(x, y)) (B : Sym2 α → ℕ) :
    ∀ e ∈ E(H), collapseMultiEdgesWeight H B e = B e := by
  intro e he
  obtain ⟨x, y, hxy⟩ := H.exists_isLink_of_mem_edgeSet he
  have h := collapseMultiEdgesWeight_of_simple B hxy
  rwa [← hlink hxy] at h

private theorem collapseVertexWeight_congr (H : Graph α (Sym2 α)) [H.Simple]
    {B₁ B₂ : Sym2 α → ℕ} (hB : ∀ e ∈ E(H), B₁ e = B₂ e) (v : α) :
    collapseVertexWeight H B₁ v = collapseVertexWeight H B₂ v := by
  rw [collapseVertexWeight_def, collapseVertexWeight_def]
  refine collapseMultiEdgesWeight_congr fun e he ↦ ?_
  obtain ⟨x, y, hxy⟩ := (starClique H v).exists_isLink_of_mem_edgeSet he
  cases e with
  | inl e₀ =>
    rw [starClique_isLink_inl] at hxy
    rw [starCliqueWeight_inl, starCliqueWeight_inl]
    exact hB e₀ hxy.1.edge_mem
  | inr p =>
    rw [starClique_isLink_inr] at hxy
    obtain ⟨_, rfl, ⟨e₁, he₁⟩, ⟨e₂, he₂⟩, _, _⟩ := hxy
    rw [starCliqueWeight_inr_of_isLink B₁ he₁ he₂, starCliqueWeight_inr_of_isLink B₂ he₁ he₂,
      hB e₁ he₁.edge_mem, hB e₂ he₂.edge_mem]

private theorem foldl_collapseStep_congr (L : List α) :
    ∀ (p₁ p₂ : Graph α (Sym2 α) × (Sym2 α → ℕ)),
      p₁.1.Simple → p₁.1 = p₂.1 → (∀ e ∈ E(p₁.1), p₁.2 e = p₂.2 e) →
      (L.foldl collapseStep p₁).1 = (L.foldl collapseStep p₂).1 ∧
        ∀ e ∈ E((L.foldl collapseStep p₁).1),
          (L.foldl collapseStep p₁).2 e = (L.foldl collapseStep p₂).2 e := by
  induction L with
  | nil =>
    intro p₁ p₂ _ hG hB
    exact ⟨hG, hB⟩
  | cons a L ih =>
    intro p₁ p₂ hp₁ hG hB
    rw [List.foldl_cons, List.foldl_cons]
    have hstep1 := collapseStep_def p₁ a
    have hstep2 := collapseStep_def p₂ a
    have hG_step : (collapseStep p₁ a).1 = (collapseStep p₂ a).1 := by
      rw [hstep1, hstep2, collapseVertex_def, collapseVertex_def]
      rcases p₁ with ⟨H₁, B₁⟩
      rcases p₂ with ⟨H₂, B₂⟩
      dsimp only at hG
      subst hG
      rfl
    have hB_step : (collapseStep p₁ a).2 = (collapseStep p₂ a).2 := by
      rw [hstep1, hstep2]
      rcases p₁ with ⟨H₁, B₁⟩
      rcases p₂ with ⟨H₂, B₂⟩
      dsimp only at hp₁ hG hB ⊢
      subst hG
      exact collapseVertexWeight_congr H₁ hB a
    have hsimple_step : (collapseStep p₁ a).1.Simple := by
      rw [hstep1]
      exact collapseVertex_simple p₁.1 a
    exact ih (collapseStep p₁ a) (collapseStep p₂ a) hsimple_step hG_step
      fun e _ ↦ congrFun hB_step e

/-- Collapsing `L₁` followed by collapsing the resulting graph along `L₂` produces the same
underlying graph as collapsing `L₁ ++ L₂` in one pass. -/
theorem collapseVertexList_append_graph_eq (G : Graph α β) (A : β → ℕ) (L₁ L₂ : List α) :
    (collapseVertexList (collapseVertexList G A L₁).1
        (collapseVertexList G A L₁).2 L₂).1 =
      (collapseVertexList G A (L₁ ++ L₂)).1 := by
  let p₁ := collapseVertexList G A L₁
  have hsimple₁ : p₁.1.Simple := collapseVertexList_simple G A L₁
  have hlink₁ : ∀ ⦃e x y⦄, p₁.1.IsLink e x y → e = s(x, y) :=
    fun _ _ _ h ↦ collapseVertexList_isLink_eq G A L₁ h
  have hcongr := foldl_collapseStep_congr L₂
    (collapseMultiEdges p₁.1, collapseMultiEdgesWeight p₁.1 p₁.2) p₁
    (collapseMultiEdges_simple p₁.1)
    (collapseMultiEdges_eq_self_of_isLink_sym2 p₁.1 hlink₁)
    (fun e he ↦ by
      have he' : e ∈ E(p₁.1) := by
        rwa [collapseMultiEdges_eq_self_of_isLink_sym2 p₁.1 hlink₁] at he
      exact collapseMultiEdgesWeight_eqOn_of_isLink_sym2 p₁.1 hlink₁ p₁.2 e he')
  rw [collapseVertexList_def, collapseVertexList_append G A L₁ L₂]
  exact hcongr.1

/-- The edge weights of the two-stage collapse along `L₁` then `L₂` agree on all actual edges
with the one-pass collapse along `L₁ ++ L₂`. -/
theorem collapseVertexList_append_weight_eq (G : Graph α β) (A : β → ℕ) (L₁ L₂ : List α) :
    ∀ e ∈ E((collapseVertexList (collapseVertexList G A L₁).1
        (collapseVertexList G A L₁).2 L₂).1),
      (collapseVertexList (collapseVertexList G A L₁).1
          (collapseVertexList G A L₁).2 L₂).2 e =
        (collapseVertexList G A (L₁ ++ L₂)).2 e := by
  let p₁ := collapseVertexList G A L₁
  have hsimple₁ : p₁.1.Simple := collapseVertexList_simple G A L₁
  have hlink₁ : ∀ ⦃e x y⦄, p₁.1.IsLink e x y → e = s(x, y) :=
    fun _ _ _ h ↦ collapseVertexList_isLink_eq G A L₁ h
  have hcongr := foldl_collapseStep_congr L₂
    (collapseMultiEdges p₁.1, collapseMultiEdgesWeight p₁.1 p₁.2) p₁
    (collapseMultiEdges_simple p₁.1)
    (collapseMultiEdges_eq_self_of_isLink_sym2 p₁.1 hlink₁)
    (fun e he ↦ by
      have he' : e ∈ E(p₁.1) := by
        rwa [collapseMultiEdges_eq_self_of_isLink_sym2 p₁.1 hlink₁] at he
      exact collapseMultiEdgesWeight_eqOn_of_isLink_sym2 p₁.1 hlink₁ p₁.2 e he')
  intro e he
  have hfst : collapseVertexList p₁.1 p₁.2 L₂ =
      L₂.foldl collapseStep (collapseMultiEdges p₁.1, collapseMultiEdgesWeight p₁.1 p₁.2) :=
    collapseVertexList_def p₁.1 p₁.2 L₂
  have hfst' : collapseVertexList G A (L₁ ++ L₂) = L₂.foldl collapseStep p₁ :=
    collapseVertexList_append G A L₁ L₂
  have he' : e ∈ E((L₂.foldl collapseStep
      (collapseMultiEdges p₁.1, collapseMultiEdgesWeight p₁.1 p₁.2)).1) := by
    rwa [← hfst]
  have hres := hcongr.2 e he'
  rwa [← hfst, ← hfst'] at hres

/-- Restriction along a concatenated list `L₁ ++ L₂` factors as restriction along `L₁` followed by
restriction along `L₂` (up to the canonical isomorphism identifying the resulting graph and edge
weights). -/
theorem collapseVertexListRestrict_append (G : Graph α β) [Finite V(G)] (A : β → ℕ)
    (L₁ L₂ : List α) :
    collapseVertexListRestrict G A (L₁ ++ L₂) =
      (splineSubmoduleCongr
        (collapseVertexList_append_graph_eq G A L₁ L₂)
        (collapseVertexList_append_weight_eq G A L₁ L₂)).toLinearMap.comp
        ((@collapseVertexListRestrict _ _ (collapseVertexList G A L₁).1
          (collapseVertexList_finite_vertexSet G A L₁)
          (collapseVertexList G A L₁).2 L₂).comp
          (collapseVertexListRestrict G A L₁)) :=
  LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl

/-- Appending a single vertex `v` to `L` composes `collapseVertexListRestrict G A L` with
`collapseVertexRestrict` at `v`. -/
theorem collapseVertexListRestrict_append_singleton (G : Graph α β) [Finite V(G)]
    (A : β → ℕ) (L : List α) (v : α) :
    collapseVertexListRestrict G A (L ++ [v]) =
      (splineSubmoduleCongr
        (by
          rw [collapseVertexList_append_singleton G A L v, collapseStep_def] :
          (collapseVertex (collapseVertexList G A L).1 v) =
            (collapseVertexList G A (L ++ [v])).1)
        (fun e _ ↦ by
          rw [collapseVertexList_append_singleton G A L v, collapseStep_def])).toLinearMap.comp
        ((@collapseVertexRestrict _ _ (collapseVertexList G A L).1
          (collapseVertexList_simple G A L)
          (collapseVertexList_finite_vertexSet G A L)
          (collapseVertexList G A L).2 v).comp
          (collapseVertexListRestrict G A L)) :=
  LinearMap.ext fun _ ↦ Subtype.ext <| funext fun _ ↦ rfl

private theorem foldl_collapseStep_surjective :
    ∀ (L : List α) (p : Graph α (Sym2 α) × (Sym2 α → ℕ)),
      p.1.Simple → Finite V(p.1) →
      ∀ g' ∈ splineSubmodule (L.foldl collapseStep p).1 (L.foldl collapseStep p).2,
        ∃ g ∈ splineSubmodule p.1 p.2,
          ∀ (x : α) (hx' : x ∈ V((L.foldl collapseStep p).1)) (hx : x ∈ V(p.1)),
            g' ⟨x, hx'⟩ = g ⟨x, hx⟩ := by
  intro L
  induction L with
  | nil =>
    intro p _ _ g' hg'
    exact ⟨g', hg', fun _ _ _ ↦ rfl⟩
  | cons a L ih =>
    intro p hp hfin g' hg'
    have hfold : (a :: L).foldl collapseStep p = L.foldl collapseStep (collapseStep p a) :=
      List.foldl_cons
    have hG_fold : ((a :: L).foldl collapseStep p).1 =
        (L.foldl collapseStep (collapseStep p a)).1 :=
      congrArg Prod.fst hfold
    have hA_fold : ∀ e ∈ E(((a :: L).foldl collapseStep p).1),
        ((a :: L).foldl collapseStep p).2 e = (L.foldl collapseStep (collapseStep p a)).2 e :=
      fun e _ ↦ congrFun (congrArg Prod.snd hfold) e
    let g'₀ := splineSubmoduleCongr hG_fold hA_fold ⟨g', hg'⟩
    have hstep := collapseStep_def p a
    have ha_simple : (collapseStep p a).1.Simple := by
      rw [hstep]
      exact collapseVertex_simple p.1 a
    have ha_fin : Finite V((collapseStep p a).1) := by
      rw [hstep, vertexSet_collapseVertex]
      exact Set.Finite.to_subtype (Set.finite_coe_iff.mp hfin).sdiff
    obtain ⟨g₁, hg₁, hg₁_eq⟩ := ih (collapseStep p a) ha_simple ha_fin g'₀.1 g'₀.2
    have h1 : (collapseStep p a).1 = collapseVertex p.1 a := congrArg Prod.fst hstep
    have h2 : ∀ e ∈ E((collapseStep p a).1),
        (collapseStep p a).2 e = collapseVertexWeight p.1 p.2 a e := fun e _ ↦
      congrFun (congrArg Prod.snd hstep) e
    let g₁' := splineSubmoduleCongr h1 h2 ⟨g₁, hg₁⟩
    obtain ⟨g, hg⟩ := @collapseVertexRestrict_surjective _ _ p.1 hp hfin p.2 a g₁'
    refine ⟨g.1, g.2, fun x hx' hx ↦ ?_⟩
    have hx_fold : x ∈ V((L.foldl collapseStep (collapseStep p a)).1) := hG_fold ▸ hx'
    have hx_step : x ∈ V((collapseStep p a).1) :=
      vertexSet_foldl_collapseStep_subset (collapseStep p a) L hx_fold
    have hcongr := congrArg (fun z ↦ z.1 ⟨x, h1 ▸ hx_step⟩) hg
    have hx_cv : x ∈ V(collapseVertex p.1 a) := h1 ▸ hx_step
    have hLHS : (@collapseVertexRestrict _ _ p.1 hp hfin p.2 a g).1 ⟨x, hx_cv⟩ =
        g.1 ⟨x, hx⟩ := rfl
    have hRHS : g₁'.1 ⟨x, hx_cv⟩ = g₁ ⟨x, hx_step⟩ := rfl
    have hg'_eq : g' ⟨x, hx'⟩ = g'₀.1 ⟨x, hx_fold⟩ := rfl
    rw [hg'_eq, hg₁_eq x hx_fold hx_step, ← hRHS, ← hcongr, hLHS]

/-- On any multigraph with finitely many actual vertices and edges,
`collapseVertexListRestrict` is surjective. -/
theorem collapseVertexListRestrict_surjective (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (A : β → ℕ) (L : List α) :
    Function.Surjective (collapseVertexListRestrict G A L) := by
  intro g'
  have hfin_cm : Finite V(collapseMultiEdges G) := by
    rw [vertexSet_collapseMultiEdges]
    infer_instance
  have h_eq := collapseVertexList_def G A L
  have h1 : (collapseVertexList G A L).1 =
      (L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A)).1 :=
    congrArg Prod.fst h_eq
  have h2 : ∀ e ∈ E((collapseVertexList G A L).1),
      (collapseVertexList G A L).2 e =
        (L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A)).2 e :=
    fun e _ ↦ congrFun (congrArg Prod.snd h_eq) e
  let g'' := splineSubmoduleCongr h1 h2 g'
  obtain ⟨g_cm, hg_cm, hcm_eq⟩ := foldl_collapseStep_surjective L
    (collapseMultiEdges G, collapseMultiEdgesWeight G A)
    (collapseMultiEdges_simple G) hfin_cm g''.1 g''.2
  obtain ⟨g, hg⟩ := (collapseMultiEdgesEquiv G A).surjective ⟨g_cm, hg_cm⟩
  refine ⟨g, ?_⟩
  ext x
  have hx' : x.1 ∈
      V((L.foldl collapseStep (collapseMultiEdges G, collapseMultiEdgesWeight G A)).1) := by
    rw [← h1]
    exact x.2
  have hx_cm : x.1 ∈ V(collapseMultiEdges G) :=
    vertexSet_collapseVertexList_subset G A L x.2
  have hcm_val : (collapseMultiEdgesEquiv G A g).1 ⟨x.1, hx_cm⟩ = g.1 ⟨x.1, hx_cm⟩ :=
    collapseMultiEdgesEquiv_apply G A g ⟨x.1, hx_cm⟩
  rw [collapseVertexListRestrict_apply, ← hcm_val, hg]
  exact (hcm_eq x.1 hx' hx_cm).symm

/-- On any finite simple multigraph, `collapseVertexListRestrict` is surjective. -/
theorem collapseVertexListRestrict_surjective_of_simple (G : Graph α β) [G.Simple] [Finite V(G)]
    (A : β → ℕ) (L : List α) :
    Function.Surjective (collapseVertexListRestrict G A L) := by
  have hE : Finite E(G) := finite_edgeSet_of_simple_of_finite G
  exact collapseVertexListRestrict_surjective G A L

/-- Coordinate characterization of the kernel of `collapseVertexListRestrict`: a spline lies in
the kernel if and only if it vanishes at every actual vertex not in `L`. -/
theorem mem_ker_collapseVertexListRestrict_iff (G : Graph α β) [Finite V(G)]
    (A : β → ℕ) (L : List α) (g : splineSubmodule G A) :
    g ∈ LinearMap.ker (collapseVertexListRestrict G A L) ↔
      ∀ x : V(G), x.1 ∉ L → g.1 x = 0 := by
  rw [LinearMap.mem_ker, Subtype.ext_iff, funext_iff]
  constructor
  · intro h x hxL
    have hx_sub : x.1 ∈ V((collapseVertexList G A L).1) := by
      rw [vertexSet_collapseVertexList]
      exact ⟨x.2, hxL⟩
    exact h ⟨x.1, hx_sub⟩
  · intro h y
    have hy : y.1 ∈ V(G) \ {z | z ∈ L} := by
      rw [← vertexSet_collapseVertexList]
      exact y.2
    exact h ⟨y.1, hy.1⟩ hy.2

/-- Relative to an ordering `v : Fin n ≃ V(G)` and a cutoff `r : ℕ`, if `L` consists of those
vertices indexed at or above `r`, then the kernel of `collapseVertexListRestrict G A L` is the
union of the flow-up classes `ℱ_i` for `r ≤ i < n` together with `ℱ_n = {0}`. -/
theorem ker_collapseVertexListRestrict_eq_flowUp (G : Graph α β) (A : β → ℕ)
    {n : ℕ} (v : Fin n ≃ V(G)) (r : ℕ) (L : List α)
    (hL : ∀ x : V(G), x.1 ∈ L ↔ r ≤ (v.symm x : ℕ)) :
    (LinearMap.ker (@collapseVertexListRestrict _ _ G (Finite.of_equiv _ v) A L) :
        Set (splineSubmodule G A)) =
      (⋃ i ∈ Set.Ico r n, flowUpClass G A v i) ∪ flowUpClass G A v n := by
  ext g
  simp only [SetLike.mem_coe, mem_ker_collapseVertexListRestrict_iff, Set.mem_union,
    Set.mem_iUnion, Set.mem_Ico]
  have hvanish :
      (∀ x : V(G), x.1 ∉ L → g.1 x = 0) ↔
        ∀ j : Fin n, (j : ℕ) < r → g.1 (v j) = 0 := by
    constructor
    · intro h j hj
      refine h (v j) fun hjL ↦ ?_
      have hle : r ≤ (v.symm (v j) : ℕ) := (hL (v j)).mp hjL
      rw [v.symm_apply_apply] at hle
      omega
    · intro h x hxL
      have hlt : (v.symm x : ℕ) < r := by
        by_contra hge
        exact hxL ((hL x).mpr (Nat.le_of_not_lt hge))
      simpa using h (v.symm x) hlt
  rw [hvanish]
  obtain ⟨k, ⟨hk_le, hk_mem⟩, hk_uniq⟩ := exists_unique_mem_flowUpClass G A v g
  constructor
  · intro h
    rcases lt_or_eq_of_le hk_le with hk_lt | rfl
    · left
      refine ⟨k, ⟨?_, hk_lt⟩, hk_mem⟩
      by_contra hk_lt_r
      have hlt_r : k < r := Nat.lt_of_not_le hk_lt_r
      have hne := ((mem_flowUpClass_lt_iff hk_lt).mp hk_mem).2
      exact hne (h ⟨k, hk_lt⟩ hlt_r)
    · right
      exact hk_mem
  · rintro (⟨i, ⟨hri, hin⟩, hi_mem⟩ | hn_mem)
    · intro j hj
      have hj_lt_i : (j : ℕ) < i := lt_of_lt_of_le hj hri
      exact ((mem_flowUpClass_lt_iff hin).mp hi_mem).1 j hj_lt_i
    · have hg0 : g = 0 := (mem_flowUpClass_le_iff le_rfl).mp hn_mem
      intro j _
      simp [hg0]

/-- Reduction map onto `S_{K_2}`: any connected multigraph `G` with finitely many actual vertices
and edges and distinct actual vertices `x` and `y` collapses onto a simple single-edge graph `G₂`
on `{x, y}` with surjective restriction homomorphism and explicit coordinate extension of every
spline on `G₂`. -/
theorem restrictToK2_surjective (G : Graph α β) [Finite V(G)] [Finite E(G)]
    (hConn : G.Connected) (A : β → ℕ) {x y : α} (hx : x ∈ V(G)) (hy : y ∈ V(G))
    (hxy : x ≠ y) :
    ∃ L : List α, L.Nodup ∧ (∀ z ∈ L, z ∈ V(G) ∧ z ≠ x ∧ z ≠ y) ∧
      let G₂ := (collapseVertexList G A L).1
      let A₂ := (collapseVertexList G A L).2
      V(G₂) = {x, y} ∧ G₂.Connected ∧ G₂.Adj x y ∧ E(G₂) = {s(x, y)} ∧ G₂.Simple ∧
        Function.Surjective (collapseVertexListRestrict G A L) ∧
        ∀ (g₂ : splineSubmodule G₂ A₂) (hx₂ : x ∈ V(G₂)) (hy₂ : y ∈ V(G₂)),
          ∃ g : splineSubmodule G A, g.1 ⟨x, hx⟩ = g₂.1 ⟨x, hx₂⟩ ∧ g.1 ⟨y, hy⟩ = g₂.1 ⟨y, hy₂⟩ := by
  obtain ⟨L, hNodup, hL, hV, hConn₂, hAdj, hE, hSimple₂⟩ :=
    exists_collapseVertexList_to_k2 G hConn A hx hy hxy
  have hsurj : Function.Surjective (collapseVertexListRestrict G A L) :=
    collapseVertexListRestrict_surjective G A L
  refine ⟨L, hNodup, hL, hV, hConn₂, hAdj, hE, hSimple₂, hsurj, fun g₂ hx₂ hy₂ ↦ ?_⟩
  obtain ⟨g, hg⟩ := hsurj g₂
  refine ⟨g, ?_, ?_⟩
  · have hgx := congrArg (fun z ↦ z.1 ⟨x, hx₂⟩) hg
    simpa only [collapseVertexListRestrict_apply] using hgx
  · have hgy := congrArg (fun z ↦ z.1 ⟨y, hy₂⟩) hg
    simpa only [collapseVertexListRestrict_apply] using hgy

end VertexCollapseReduction

section Examples

private lemma yGraph_lcm_mem_splineSubmodule (a b c : ℕ) :
    (fun x : V(yGraph) ↦ (![0, 0, 0, (Nat.lcm a (Nat.lcm b c) : ℤ)] : Fin 4 → ℤ) x.1) ∈
      splineSubmodule yGraph (yGraphWeight a b c) := by
  rw [mem_splineSubmodule_iff]
  intro e u v h
  rw [yGraph_isLink_iff] at h
  have hdvd_c : (c : ℤ) ∣ (Nat.lcm a (Nat.lcm b c) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_lcm_right b c) (Nat.dvd_lcm_right _ _))
  have hdvd_a : (a : ℤ) ∣ (Nat.lcm a (Nat.lcm b c) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (Nat.dvd_lcm_left a (Nat.lcm b c))
  have hdvd_b : (b : ℤ) ∣ (Nat.lcm a (Nat.lcm b c) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_trans (Nat.dvd_lcm_left b c) (Nat.dvd_lcm_right _ _))
  rcases h with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact Int.modEq_zero_iff_dvd.mpr hdvd_c
  · exact (Int.modEq_zero_iff_dvd.mpr hdvd_c).symm
  · exact Int.modEq_zero_iff_dvd.mpr hdvd_a
  · exact (Int.modEq_zero_iff_dvd.mpr hdvd_a).symm
  · exact Int.modEq_zero_iff_dvd.mpr hdvd_b
  · exact (Int.modEq_zero_iff_dvd.mpr hdvd_b).symm

/-- `Y`-`Δ` reduction homomorphism on `yGraph` with edge weights `yGraphWeight a b c`: restricting
away center vertex `3` is surjective, and its kernel is spanned by
`(0, 0, 0, Nat.lcm a (Nat.lcm b c))`. -/
theorem yGraph_reduction_example (a b c : ℕ) :
    let A := yGraphWeight a b c
    let φ := @starCliqueRestrict _ _ yGraph yGraph_simple A 3
    Function.Surjective φ ∧
      LinearMap.ker φ =
        Submodule.span ℤ
          {⟨fun x ↦ (![0, 0, 0, (Nat.lcm a (Nat.lcm b c) : ℤ)] : Fin 4 → ℤ) x.1,
            by
              rw [mem_splineSubmodule_iff]
              intro e u v h
              exact yGraph_lcm_mem_splineSubmodule a b c h⟩} := by
  intro A φ
  let k₀ : splineSubmodule yGraph A :=
    ⟨fun x ↦ (![0, 0, 0, (Nat.lcm a (Nat.lcm b c) : ℤ)] : Fin 4 → ℤ) x.1,
      yGraph_lcm_mem_splineSubmodule a b c⟩
  refine ⟨@starCliqueRestrict_surjective_of_finite _ _ yGraph yGraph_simple inferInstance A 3, ?_⟩
  apply le_antisymm
  · intro g hg
    have hvan : ∀ x : V(yGraph), x.1 ≠ 3 → g.1 x = 0 :=
      (@mem_ker_starCliqueRestrict_iff _ _ yGraph yGraph_simple A 3 g).mp hg
    have hz0 : g.1 ⟨0, trivial⟩ = 0 := hvan ⟨0, trivial⟩ (by decide)
    have hz1 : g.1 ⟨1, trivial⟩ = 0 := hvan ⟨1, trivial⟩ (by decide)
    have hz2 : g.1 ⟨2, trivial⟩ = 0 := hvan ⟨2, trivial⟩ (by decide)
    have h30 : yGraph.IsLink 0 3 0 := by simp [yGraph_isLink_iff]
    have h31 : yGraph.IsLink 1 3 1 := by simp [yGraph_isLink_iff]
    have h32 : yGraph.IsLink 2 3 2 := by simp [yGraph_isLink_iff]
    have hc : (c : ℤ) ∣ g.1 ⟨3, trivial⟩ := by
      have hm := g.2 h30
      rw [hz0] at hm
      exact Int.modEq_zero_iff_dvd.mp hm
    have ha : (a : ℤ) ∣ g.1 ⟨3, trivial⟩ := by
      have hm := g.2 h31
      rw [hz1] at hm
      exact Int.modEq_zero_iff_dvd.mp hm
    have hb : (b : ℤ) ∣ g.1 ⟨3, trivial⟩ := by
      have hm := g.2 h32
      rw [hz2] at hm
      exact Int.modEq_zero_iff_dvd.mp hm
    have hbc : (Nat.lcm b c : ℤ) ∣ g.1 ⟨3, trivial⟩ := by
      rw [Int.natCast_dvd] at hb hc ⊢
      exact Nat.lcm_dvd hb hc
    have habc : (Nat.lcm a (Nat.lcm b c) : ℤ) ∣ g.1 ⟨3, trivial⟩ := by
      rw [Int.natCast_dvd] at ha hbc ⊢
      exact Nat.lcm_dvd ha hbc
    obtain ⟨q, hq⟩ := habc
    refine Submodule.mem_span_singleton.mpr ⟨q, ?_⟩
    ext x
    rcases x with ⟨x, hx⟩
    fin_cases x
    · change q * 0 = g.1 ⟨0, trivial⟩
      rw [mul_zero, hz0]
    · change q * 0 = g.1 ⟨1, trivial⟩
      rw [mul_zero, hz1]
    · change q * 0 = g.1 ⟨2, trivial⟩
      rw [mul_zero, hz2]
    · change q * (Nat.lcm a (Nat.lcm b c) : ℤ) = g.1 ⟨3, trivial⟩
      rw [mul_comm, ← hq]
  · rw [Submodule.span_singleton_le_iff_mem]
    refine (@mem_ker_starCliqueRestrict_iff _ _ yGraph yGraph_simple A 3 k₀).mpr fun x hx ↦ ?_
    rcases x with ⟨x, hx'⟩
    fin_cases x
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hx

end Examples

end Papers.arxiv_2111_02471

end
