module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oksana Firman and Joachim Spoerhase, "Hypergraph Representation via Axis-Aligned Point-Subspace
Cover", arXiv:2111.13555 (v4), https://arxiv.org/abs/2111.13555 (DOI: 10.46298/dmtcs.11676).
Original paper copyright (c) 2021 Oksana Firman and Joachim Spoerhase, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2111_13555.Characterization
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Algorithmic Recognition, Representation Distinctness, and Complexity

Formalization of the infinitely-many-representations property, soundness of the candidate
distinctness check for computing a geometric representation, and deterministic polynomial-time
recognition for fixed `(d, ℓ)` (both with a fixed part labeling and under unknown part labeling)
from Oksana Firman and Joachim Spoerhase, *Hypergraph Representation via Axis-Aligned Point-Subspace
Cover* (`arXiv:2111.13555v4`, `dmtcs-poin-line-covering.tex`, Abstract, Sections 1–3).

## Main declarations

- **Translation invariance and infinitely many representations**:
  `pointSubspaceHypergraph.translateIso`, `infinite_representations_of_nonempty_edges`.
- **Soundness of representation-computation distinctness check**: `candSubspace`,
  `candSubspace_eq_of_mem_edge`, `isLabeledRepresentable_iff_candSubspace_injective`,
  `repPoint_injective_of_candSubspace_injective`, `candPartiteIso`.
- **Concrete incidence carrier and polynomial-time recognition for fixed `(d, ℓ)`**:
  `HypergraphIncidenceInstance`, `encodeHypergraphIncidence`, `encodeHypergraphIncidence_injective`,
  `coordSubsetEquivFin`, `IsValidPartiteInstance`, `toPartiteHypergraph`, `labeledRepLanguage`,
  `repLanguage`, `inP_labeledRepLanguage`, `inP_repLanguage`.
- **Non-vacuity witnesses**: `singleEdgeInstance31`, `nearTwinInstance31`,
  `singleEdgeInstance31_mem_labeled`, `singleEdgeInstance31CandPartiteIso`,
  `exists_labeledRepLanguage_witness`, `exists_repLanguage_witness`.

## Source correspondence

- Sec. 2, representation multiplicity and representation-computation distinctness check, & Sec. 3:
  `pointSubspaceHypergraph.translateIso`, `infinite_representations_of_nonempty_edges`,
  `candSubspace`, `candSubspace_eq_of_mem_edge`,
  `isLabeledRepresentable_iff_candSubspace_injective`,
  `repPoint_injective_of_candSubspace_injective`, `candPartiteIso`,
  `singleEdgeInstance31CandPartiteIso`.
- Abstract, Sec. 1, Sec. 2, & Sec. 3:
  `HypergraphIncidenceInstance`, `encodeHypergraphIncidence`, `IsValidPartiteInstance`,
  `toPartiteHypergraph`, `labeledRepLanguage`, `repLanguage`, `inP_labeledRepLanguage`,
  `inP_repLanguage`, `exists_labeledRepLanguage_witness`, `exists_repLanguage_witness`.
-/

@[expose] public section

open scoped Hypergraph

namespace Papers.arxiv_2111_13555

section InfiniteRepresentations

/-- Translation by `v : Fin d → ℝ` bundled as an affine equivalence of `Fin d → ℝ`. -/
def translateAffineEquiv {d : ℕ} (v : Fin d → ℝ) : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) where
  toFun p := p + v
  invFun p := p + (-v)
  left_inv p := by ext j; simp
  right_inv p := by ext j; simp
  linear := LinearEquiv.refl ℝ (Fin d → ℝ)
  map_vadd' p w := by ext j; simp; ring

private lemma axisAlignedSubspace_map_translateAffineEquiv {d : ℕ} (v : Fin d → ℝ)
    (I : Finset (Fin d)) (p : Fin d → ℝ) :
    (axisAlignedSubspace I p).map (translateAffineEquiv v).toAffineMap =
      axisAlignedSubspace I (p + v) := by
  have hmem : ∀ q : Fin d → ℝ,
      q + v ∈ axisAlignedSubspace I (p + v) ↔ q ∈ axisAlignedSubspace I p := fun q ↦ by
    simp only [mem_axisAlignedSubspace_iff, Pi.add_apply]
    exact forall₂_congr fun j _ ↦ add_left_inj (v j)
  ext q; simp only [AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap]
  exact ⟨fun ⟨r, hr, hrq⟩ ↦ hrq ▸ (hmem r).mpr hr,
    fun hq ↦ ⟨q + (-v), (hmem (q + (-v))).mp (by convert hq using 1; ext j; simp),
      by ext j; change (q + (-v)) j + v j = q j; simp⟩⟩

/-- Translating an affine subspace by `v` and then by `-v` recovers the original subspace. -/
theorem affineSubspace_map_translate_neg {d : ℕ} (v : Fin d → ℝ)
    (S : AffineSubspace ℝ (Fin d → ℝ)) :
    (S.map (translateAffineEquiv v).toAffineMap).map
      (translateAffineEquiv (-v)).toAffineMap = S := by
  rw [AffineSubspace.map_map]; convert S.map_id; ext x j; change (x + v) j + (-v) j = x j; simp

/-- Vertex-set bijection between `pointSubspaceHypergraph d ℓ P` and
`pointSubspaceHypergraph d ℓ (P.image (· + v))` induced by translating by `v`. -/
noncomputable def translateSubspaceVertexEquiv {d ℓ : ℕ} (P : Finset (Fin d → ℝ))
    (v : Fin d → ℝ) :
    V((pointSubspaceHypergraph d ℓ P).toHypergraph) ≃
      V((pointSubspaceHypergraph d ℓ (P.image (· + v))).toHypergraph) where
  toFun S := ⟨S.1.map (translateAffineEquiv v).toAffineMap, by
    obtain ⟨I, q, hq, hS⟩ := pointSubspaceHypergraph_mem_vertexSet_iff.mp S.2
    rw [hS, axisAlignedSubspace_map_translateAffineEquiv]
    exact pointSubspaceHypergraph_mem_vertexSet_iff.mpr
      ⟨I, q + v, Finset.mem_image_of_mem _ hq, rfl⟩⟩
  invFun T := ⟨T.1.map (translateAffineEquiv (-v)).toAffineMap, by
    obtain ⟨I, q, hq, hT⟩ := pointSubspaceHypergraph_mem_vertexSet_iff.mp T.2
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    rw [hT, axisAlignedSubspace_map_translateAffineEquiv]
    exact pointSubspaceHypergraph_mem_vertexSet_iff.mpr ⟨I, r, hr, by congr 1; ext j; simp⟩⟩
  left_inv S := Subtype.ext (affineSubspace_map_translate_neg v S.1)
  right_inv T := Subtype.ext (by simpa using affineSubspace_map_translate_neg (-v) T.1)

/-- Translating a finite point set `P` in `ℝ^d` by any vector `v : Fin d → ℝ` induces a
part-preserving isomorphism between `pointSubspaceHypergraph d ℓ P` and
`pointSubspaceHypergraph d ℓ (P.image (· + v))`. -/
noncomputable def pointSubspaceHypergraph.translateIso (d ℓ : ℕ) (P : Finset (Fin d → ℝ))
    (v : Fin d → ℝ) :
    (pointSubspaceHypergraph d ℓ P).PartiteIso
      (pointSubspaceHypergraph d ℓ (P.image (· + v))) := by
  have hmap : ∀ {p : Fin d → ℝ}, p ∈ P →
      Hypergraph.mapSet (translateSubspaceVertexEquiv (ℓ := ℓ) P v) (pointSubspaceEdge d ℓ p) =
        pointSubspaceEdge d ℓ (p + v) := fun {p} hp ↦ by
    ext T; rw [Hypergraph.mem_mapSet_iff]; constructor
    · rintro ⟨S, hS, rfl⟩; obtain ⟨I, hI⟩ := mem_pointSubspaceEdge_iff.mp hS
      exact ⟨I, by simp [translateSubspaceVertexEquiv, ← hI,
        axisAlignedSubspace_map_translateAffineEquiv]⟩
    · rintro ⟨I, rfl⟩
      exact ⟨⟨axisAlignedSubspace I.1 p,
        pointSubspaceHypergraph_mem_vertexSet_iff.mpr ⟨I, p, hp, rfl⟩⟩, ⟨I, rfl⟩,
        by simp [translateSubspaceVertexEquiv, axisAlignedSubspace_map_translateAffineEquiv]⟩
  refine ⟨Hypergraph.Iso.ofBijectiveEdges (translateSubspaceVertexEquiv (ℓ := ℓ) P v)
    (fun _ hedge ↦ by
      obtain ⟨p, hp, rfl⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp hedge
      rw [hmap hp]
      exact pointSubspaceHypergraph_mem_edgeSet_iff.mpr ⟨p + v, Finset.mem_image_of_mem _ hp, rfl⟩)
    (fun _ hedge ↦ by
      obtain ⟨q, hq, rfl⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp hedge
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rw [← hmap hp, Hypergraph.mapSet_symm_mapSet (translateSubspaceVertexEquiv (ℓ := ℓ) P v)
        ((pointSubspaceHypergraph d ℓ P).toHypergraph.subset_vertexSet_of_mem_edgeSet
          (pointSubspaceHypergraph_mem_edgeSet_iff.mpr ⟨p, hp, rfl⟩))]
      exact pointSubspaceHypergraph_mem_edgeSet_iff.mpr ⟨p, hp, rfl⟩),
    fun I S ↦ by
      change S.1 ∈ (pointSubspaceHypergraph d ℓ P).part I ↔
        S.1.map (translateAffineEquiv v).toAffineMap ∈
          (pointSubspaceHypergraph d ℓ (P.image (· + v))).part I
      simp only [pointSubspaceHypergraph_mem_part_iff]; constructor
      · rintro ⟨p, hp, hS⟩
        exact ⟨p + v, Finset.mem_image_of_mem _ hp,
          by rw [hS, axisAlignedSubspace_map_translateAffineEquiv]⟩
      · rintro ⟨q, hq, hS⟩; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
        refine ⟨p, hp, ?_⟩
        rw [← affineSubspace_map_translate_neg v S.1, hS,
          axisAlignedSubspace_map_translateAffineEquiv]; congr 1; ext j; simp⟩

/-- Every labeled `(d, ℓ)`-representable hypergraph with at least one hyperedge (for `1 ≤ d`)
admits infinitely many distinct finite point sets `P : Finset (Fin d → ℝ)` representing it. -/
theorem infinite_representations_of_nonempty_edges {d ℓ : ℕ} {V : Type*} (hd : 1 ≤ d)
    {H : PartiteHypergraph (CoordSubset d ℓ) V}
    (hrep : IsLabeledRepresentable d ℓ H) (hne : E(H.toHypergraph).Nonempty) :
    {P : Finset (Fin d → ℝ) |
      Nonempty (H.PartiteIso (pointSubspaceHypergraph d ℓ P))}.Infinite := by
  classical
  obtain ⟨P₀, ⟨φ⟩⟩ := (isLabeledRepresentable_def d ℓ H).mp hrep; obtain ⟨e, he⟩ := hne
  obtain ⟨p₀, hp₀, -⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp (φ.toIso.mapSet_mem_edgeSet he)
  let j₀ : Fin d := ⟨0, by omega⟩
  let f : ℕ → Finset (Fin d → ℝ) := fun c ↦ P₀.image (· + fun _ ↦ (c : ℝ))
  refine Set.infinite_of_injective_forall_mem (f := f) ?_ fun c ↦
    ⟨φ.trans (pointSubspaceHypergraph.translateIso d ℓ P₀ (fun _ ↦ (c : ℝ)))⟩
  intro c₁ c₂ hEq; have hsum := congrArg (fun Q ↦ ∑ q ∈ Q, q j₀) hEq
  have hcalc : ∀ c : ℕ, ∑ q ∈ f c, q j₀ = (∑ p ∈ P₀, p j₀) + (P₀.card : ℝ) * (c : ℝ) := fun c ↦ by
    rw [Finset.sum_image (fun a _ b _ hab ↦ add_left_injective (fun _ ↦ (c : ℝ)) hab)]
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  rw [hcalc c₁, hcalc c₂] at hsum
  exact Nat.cast_inj.mp (mul_left_cancel₀
    (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos ⟨p₀, hp₀⟩).ne') (add_left_cancel hsum))

end InfiniteRepresentations

section CandidateDistinctness
variable {d ℓ : ℕ} {V : Type*}

/-- Candidate axis-aligned `ℓ`-subspace assigned to a vertex `v : V(H.toHypergraph)` by taking
the free-coordinate set of `v`'s part and the fixed coordinates from `repPoint` on an incident
hyperedge. -/
noncomputable def candSubspace (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (v : V(H.toHypergraph)) : AffineSubspace ℝ (Fin d → ℝ) :=
  axisAlignedSubspace (H.partOf v.2).1
    (repPoint H (H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin)
      ⟨((hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v.1 v.2).choose,
        ((hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v.1 v.2).choose_spec.1⟩)

/-- `candSubspace H hfin hnoIso v` is independent of the choice of incident hyperedge `e`. -/
theorem candSubspace_eq_of_mem_edge (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (v : V(H.toHypergraph)) {e : E(H.toHypergraph)} (hve : v.1 ∈ e.1) :
    candSubspace H hfin hnoIso v =
      axisAlignedSubspace (H.partOf v.2).1
        (repPoint H (H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin) e) :=
  axisAlignedSubspace_eq_of_eq_on fun j hj ↦
    (repPoint_apply_eq_iff H (H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin) _ e j).mpr
      (H.auxGraph_reachable_of_mem_edge hj (H.partOf_mem v.2)
        ((hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v.1 v.2).choose_spec.2 hve)

/-- Soundness of the candidate distinctness check: a finite non-isolated
`CoordSubset d ℓ`-partite hypergraph `H` is labeled `(d, ℓ)`-representable if and only if the
candidate subspace map `candSubspace H hfin hnoIso` is injective. -/
theorem isLabeledRepresentable_iff_candSubspace_injective
    (H : PartiteHypergraph (CoordSubset d ℓ) V)
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph) :
    IsLabeledRepresentable d ℓ H ↔ Function.Injective (candSubspace H hfin hnoIso) := by
  rw [isLabeledRepresentable_iff H hfin hnoIso]
  let hE := H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin; constructor
  · intro hsep v v' heq; by_contra hne; obtain ⟨hI, hcoords⟩ := axisAlignedSubspace_eq_iff.mp heq
    let I := H.partOf v.2; have hvI := H.partOf_mem v.2
    have hv'I : v'.1 ∈ H.part I := (show I = H.partOf v'.2 from Subtype.ext hI) ▸ H.partOf_mem v'.2
    obtain ⟨j, hjI, hsepj⟩ := (PartiteHypergraph.isVertexSeparable_def H).mp hsep I v.1 v'.1
      hvI hv'I (Subtype.coe_ne_coe.mpr hne)
    let hvE := (hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v.1 v.2
    let hv'E := (hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v'.1 v'.2
    obtain ⟨L, hL, hdisj⟩ := (H.auxGraph_reachable_iff_exists_isVertexPath_disjoint hjI hvI hv'I
      hvE.choose_spec.2 hv'E.choose_spec.2).mp ((repPoint_apply_eq_iff H hE
      ⟨hvE.choose, hvE.choose_spec.1⟩ ⟨hv'E.choose, hv'E.choose_spec.1⟩ j).mp (hcoords j hjI))
    obtain ⟨w, hwL, hwCut⟩ := hsepj L hL; exact hdisj w hwL hwCut
  · intro hinj; rw [PartiteHypergraph.isVertexSeparable_def]; intro I u u' hu hu' hne
    let v : V(H.toHypergraph) := ⟨u, H.part_subset_vertexSet I hu⟩
    let v' : V(H.toHypergraph) := ⟨u', H.part_subset_vertexSet I hu'⟩
    have hvne := fun h ↦ hne (congrArg Subtype.val (hinj (a₁ := v) (a₂ := v') h))
    have hpartv := H.partOf_eq_of_mem_part v.2 hu; have hpartv' := H.partOf_eq_of_mem_part v'.2 hu'
    let hvE := (hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v.1 v.2
    let hv'E := (hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v'.1 v'.2
    have hnotAll : ¬ ∀ j ∉ I.1, repPoint H hE ⟨hvE.choose, hvE.choose_spec.1⟩ j =
        repPoint H hE ⟨hv'E.choose, hv'E.choose_spec.1⟩ j := fun hall ↦
      hvne (axisAlignedSubspace_eq_iff.mpr
        ⟨by rw [hpartv, hpartv'], fun j hj ↦ hall j (hpartv ▸ hj)⟩)
    push Not at hnotAll; obtain ⟨j, hjI, hnecoord⟩ := hnotAll
    refine (PartiteHypergraph.areVerticesSeparable_def H I u u').mpr ⟨j, hjI, fun L hL ↦ ?_⟩
    by_contra hnone; push Not at hnone
    exact hnecoord ((repPoint_apply_eq_iff H hE _ _ j).mpr
      ((H.auxGraph_reachable_iff_exists_isVertexPath_disjoint hjI hu hu'
        (e := ⟨hvE.choose, hvE.choose_spec.1⟩) (e' := ⟨hv'E.choose, hv'E.choose_spec.1⟩)
        hvE.choose_spec.2 hv'E.choose_spec.2).mpr ⟨L, hL, hnone⟩))

/-- Injectivity of `candSubspace` implies injectivity of `repPoint` on `E(H.toHypergraph)`. -/
theorem repPoint_injective_of_candSubspace_injective
    {H : PartiteHypergraph (CoordSubset d ℓ) V}
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (hinj : Function.Injective (candSubspace H hfin hnoIso)) :
    Function.Injective (repPoint H (H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin)) :=
  repPoint_injective (H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin)
    ((isLabeledRepresentable_iff H hfin hnoIso).mp
      ((isLabeledRepresentable_iff_candSubspace_injective H hfin hnoIso).mpr hinj))

/-- When the candidate subspace map `candSubspace H hfin hnoIso` is injective, it yields an
explicit part-preserving isomorphism from `H` to the point-subspace hypergraph of
`repPointSet H hE`. -/
noncomputable def candPartiteIso {H : PartiteHypergraph (CoordSubset d ℓ) V}
    (hfin : V(H.toHypergraph).Finite) (hnoIso : HasNoIsolatedVertices H.toHypergraph)
    (hinj : Function.Injective (candSubspace H hfin hnoIso)) :
    H.PartiteIso (pointSubspaceHypergraph d ℓ
      (repPointSet H (H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin))) := by
  let hE := H.toHypergraph.finite_edgeSet_of_finite_vertexSet hfin
  let Gp := pointSubspaceHypergraph d ℓ (repPointSet H hE)
  have hmemPart : ∀ (v : V(H.toHypergraph)) {I : CoordSubset d ℓ}, v.1 ∈ H.part I →
      candSubspace H hfin hnoIso v ∈ Gp.part I := fun v I hvI ↦
    pointSubspaceHypergraph_mem_part_iff.mpr
      ⟨repPoint H hE ⟨((hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v.1 v.2).choose,
          ((hasNoIsolatedVertices_def H.toHypergraph).mp hnoIso v.1 v.2).choose_spec.1⟩,
        mem_repPointSet_iff.mpr ⟨_, rfl⟩, by rw [candSubspace, H.partOf_eq_of_mem_part v.2 hvI]⟩
  let eqV : V(H.toHypergraph) ≃ V(Gp.toHypergraph) := Equiv.ofBijective
    (fun v ↦ ⟨candSubspace H hfin hnoIso v,
      Gp.part_subset_vertexSet _ (hmemPart v (H.partOf_mem v.2))⟩)
    ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun S ↦ by
      obtain ⟨I, p, hp, hS⟩ := pointSubspaceHypergraph_mem_vertexSet_iff.mp S.2
      obtain ⟨e, rfl⟩ := mem_repPointSet_iff.mp hp
      let v : V(H.toHypergraph) := ⟨H.edgeVert e.2 I, H.edgeVert_mem_vertexSet e.2 I⟩
      refine ⟨v, Subtype.ext ?_⟩; change candSubspace H hfin hnoIso v = S.1
      rw [candSubspace_eq_of_mem_edge H hfin hnoIso v (H.edgeVert_mem_edge e.2 I),
        H.partOf_eq_of_mem_part v.2 (H.edgeVert_mem_part e.2 I), hS]⟩
  have hmapEdge : ∀ e : E(H.toHypergraph),
      Hypergraph.mapSet eqV e.1 = pointSubspaceEdge d ℓ (repPoint H hE e) := fun e ↦ by
    ext S; rw [Hypergraph.mem_mapSet_iff, mem_pointSubspaceEdge_iff]; constructor
    · rintro ⟨v, hve, rfl⟩
      exact ⟨H.partOf v.2, (candSubspace_eq_of_mem_edge H hfin hnoIso v hve).symm⟩
    · rintro ⟨I, rfl⟩
      let v : V(H.toHypergraph) := ⟨H.edgeVert e.2 I, H.edgeVert_mem_vertexSet e.2 I⟩
      refine ⟨v, H.edgeVert_mem_edge e.2 I, ?_⟩
      change candSubspace H hfin hnoIso v = axisAlignedSubspace I.1 (repPoint H hE e)
      rw [candSubspace_eq_of_mem_edge H hfin hnoIso v (H.edgeVert_mem_edge e.2 I),
        H.partOf_eq_of_mem_part v.2 (H.edgeVert_mem_part e.2 I)]
  refine ⟨Hypergraph.Iso.ofBijectiveEdges eqV
    (fun e he ↦ by
      rw [hmapEdge ⟨e, he⟩]; exact pointSubspaceHypergraph_mem_edgeSet_iff.mpr
        ⟨repPoint H hE ⟨e, he⟩, mem_repPointSet_iff.mpr ⟨⟨e, he⟩, rfl⟩, rfl⟩)
    (fun S hS ↦ by
      obtain ⟨p, hp, rfl⟩ := pointSubspaceHypergraph_mem_edgeSet_iff.mp hS
      obtain ⟨e, rfl⟩ := mem_repPointSet_iff.mp hp
      rw [← hmapEdge e,
        Hypergraph.mapSet_symm_mapSet eqV (H.toHypergraph.subset_vertexSet_of_mem_edgeSet e.2)]
      exact e.2),
    fun I v ↦ ⟨fun hvI ↦ hmemPart v hvI, fun hmap ↦
      (by_contra fun hneI ↦ Set.disjoint_left.mp (Gp.pairwiseDisjoint hneI)
        (hmemPart v (H.partOf_mem v.2)) hmap : H.partOf v.2 = I) ▸ H.partOf_mem v.2⟩⟩

end CandidateDistinctness

section ConcreteCarrier

/-- Concrete finite incidence representation `((n, m), (partBits, incBits))` of a
prescribed-partition hypergraph on `Fin n` with `m` hyperedges: `partBits` stores the `n × k`
vertex-part membership matrix and `incBits` stores the `m × n` edge-vertex incidence matrix, both
in row-major order. -/
abbrev HypergraphIncidenceInstance : Type := (ℕ × ℕ) × (List Bool × List Bool)

/-- Finite-alphabet list encoding of `HypergraphIncidenceInstance` via nested disjoint-sum
product encodings with unary dimensions `n, m` and flat Boolean matrices `partBits, incBits`. -/
def encodeHypergraphIncidence :
    HypergraphIncidenceInstance → List ((Unit ⊕ Unit) ⊕ (Bool ⊕ Bool)) :=
  Computability.encodeProdList
    (Computability.encodeProdList Computability.unaryUnit Computability.unaryUnit)
    (Computability.encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))

@[simp] theorem length_encodeHypergraphIncidence (I : HypergraphIncidenceInstance) :
    (encodeHypergraphIncidence I).length = I.1.1 + I.1.2 + I.2.1.length + I.2.2.length := by
  simp only [encodeHypergraphIncidence, Computability.length_encodeProdList,
    Computability.length_unaryUnit, id_eq]; omega

/-- `encodeHypergraphIncidence` is injective on `HypergraphIncidenceInstance`. -/
theorem encodeHypergraphIncidence_injective : Function.Injective encodeHypergraphIncidence := by
  have hprod : ∀ {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ},
      Function.Injective ea → Function.Injective eb →
      Function.Injective (Computability.encodeProdList ea eb) := fun ha hb ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    have h1 := congrArg (List.filterMap fun | Sum.inl x => some x | Sum.inr _ => none) h
    have h2 := congrArg (List.filterMap fun | Sum.inl _ => none | Sum.inr y => some y) h
    simp only [Computability.encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def, List.filterMap_some, List.filterMap_none, List.append_nil,
      List.nil_append] at h1 h2
    exact Prod.ext (ha h1) (hb h2)
  exact hprod (hprod
      (fun _ _ h ↦ by simpa [Computability.length_unaryUnit] using congrArg List.length h)
      (fun _ _ h ↦ by simpa [Computability.length_unaryUnit] using congrArg List.length h))
    (hprod Function.injective_id Function.injective_id)

/-- Canonical bijection numbering `CoordSubset d ℓ` by `Fin (Nat.choose d ℓ)`. -/
noncomputable def coordSubsetEquivFin (d ℓ : ℕ) : CoordSubset d ℓ ≃ Fin (Nat.choose d ℓ) :=
  (Fintype.equivFin (CoordSubset d ℓ)).trans (finCongr (card_coordSubset d ℓ))

/-- Entry `(v, c)` of the row-major `n × Nat.choose d ℓ` vertex-part membership matrix of `I`. -/
def partBit (d ℓ : ℕ) (I : HypergraphIncidenceInstance) (v c : ℕ) : Bool :=
  I.2.1.getD (v * Nat.choose d ℓ + c) false

/-- Entry `(e, v)` of the row-major `m × n` edge-vertex incidence matrix of `I`. -/
def incBit (I : HypergraphIncidenceInstance) (e v : ℕ) : Bool :=
  I.2.2.getD (e * I.1.1 + v) false

/-- Validity predicate for a `HypergraphIncidenceInstance` representing a finite
`Nat.choose d ℓ`-partite, `Nat.choose d ℓ`-uniform hypergraph without isolated vertices. -/
def IsValidPartiteInstance (d ℓ : ℕ) (I : HypergraphIncidenceInstance) : Prop :=
  I.2.1.length = I.1.1 * Nat.choose d ℓ ∧ I.2.2.length = I.1.2 * I.1.1 ∧
  (∀ v < I.1.1, ∃! c, c < Nat.choose d ℓ ∧ partBit d ℓ I v c = true) ∧
  (∀ e < I.1.2, ∀ c < Nat.choose d ℓ,
    ∃! v, v < I.1.1 ∧ incBit I e v = true ∧ partBit d ℓ I v c = true) ∧
  (∀ v < I.1.1, ∃ e < I.1.2, incBit I e v = true)

/-- The `CoordSubset d ℓ`-partite hypergraph on `Fin I.1.1` decoded from a valid concrete
incidence instance `I`. -/
noncomputable def toPartiteHypergraphOfValid (d ℓ : ℕ) (I : HypergraphIncidenceInstance)
    (h : IsValidPartiteInstance d ℓ I) : PartiteHypergraph (CoordSubset d ℓ) (Fin I.1.1) where
  toHypergraph :=
    { vertexSet := Set.univ
      edgeSet := Set.range (fun e : Fin I.1.2 ↦ {v : Fin I.1.1 | incBit I e.1 v.1 = true})
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  part J := {v : Fin I.1.1 | partBit d ℓ I v.1 (coordSubsetEquivFin d ℓ J).1 = true}
  pairwiseDisjoint J₁ J₂ hne := Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    obtain ⟨_, -, huniq⟩ := h.2.2.1 v.1 v.2
    exact hne ((coordSubsetEquivFin d ℓ).injective (Fin.ext
      ((huniq _ ⟨(coordSubsetEquivFin d ℓ J₁).2, hv₁⟩).trans
        (huniq _ ⟨(coordSubsetEquivFin d ℓ J₂).2, hv₂⟩).symm)))
  iUnion_part := by
    ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨c, ⟨hc, hvc⟩, -⟩ := h.2.2.1 v.1 v.2
    exact ⟨(coordSubsetEquivFin d ℓ).symm ⟨c, hc⟩, by simpa using hvc⟩
  edge_unique_mem := by
    rintro _ ⟨e, rfl⟩ J; let c := coordSubsetEquivFin d ℓ J
    obtain ⟨v₀, ⟨hv₀lt, hv₀inc, hv₀part⟩, huniq⟩ := h.2.2.2.1 e.1 e.2 c.1 c.2
    exact ⟨⟨v₀, hv₀lt⟩, ⟨hv₀inc, hv₀part⟩, fun v ⟨h1, h2⟩ ↦ Fin.ext (huniq v.1 ⟨v.2, h1, h2⟩)⟩

/-- The `CoordSubset d ℓ`-partite hypergraph on `Fin I.1.1` decoded from a concrete incidence
instance `I` (defaulting to the empty hypergraph when `I` is invalid). -/
noncomputable def toPartiteHypergraph (d ℓ : ℕ) (I : HypergraphIncidenceInstance) :
    PartiteHypergraph (CoordSubset d ℓ) (Fin I.1.1) := by
  classical
  exact if h : IsValidPartiteInstance d ℓ I then toPartiteHypergraphOfValid d ℓ I h
    else ⟨⟨∅, ∅, fun _ he ↦ he.elim⟩, fun _ ↦ ∅, fun _ _ _ ↦ Set.disjoint_empty _, by simp,
      fun _ he _ ↦ he.elim⟩

private lemma toPartiteHypergraph_of_valid {d ℓ : ℕ} {I : HypergraphIncidenceInstance}
    (h : IsValidPartiteInstance d ℓ I) :
    toPartiteHypergraph d ℓ I = toPartiteHypergraphOfValid d ℓ I h := by
  classical simp [toPartiteHypergraph, h]

/-- For every incidence instance `I`, `toPartiteHypergraph d ℓ I` has a finite vertex set. -/
theorem toPartiteHypergraph_finite_vertexSet (d ℓ : ℕ) (I : HypergraphIncidenceInstance) :
    V((toPartiteHypergraph d ℓ I).toHypergraph).Finite := Set.toFinite _

/-- For every valid incidence instance `I`, `toPartiteHypergraph d ℓ I` has no isolated vertices. -/
theorem toPartiteHypergraph_noIsolatedVertices {d ℓ : ℕ} {I : HypergraphIncidenceInstance}
    (h : IsValidPartiteInstance d ℓ I) :
    HasNoIsolatedVertices (toPartiteHypergraph d ℓ I).toHypergraph := by
  rw [toPartiteHypergraph_of_valid h, hasNoIsolatedVertices_def]; intro v _
  obtain ⟨e, he, hve⟩ := h.2.2.2.2 v.1 v.2
  exact ⟨{w : Fin I.1.1 | incBit I e w.1 = true}, ⟨⟨e, he⟩, rfl⟩, hve⟩

private lemma toPartiteHypergraph_mem_part_iff {d ℓ : ℕ} {I : HypergraphIncidenceInstance}
    (h : IsValidPartiteInstance d ℓ I) (J : CoordSubset d ℓ) (v : Fin I.1.1) :
    v ∈ (toPartiteHypergraph d ℓ I).part J ↔
      partBit d ℓ I v.1 (coordSubsetEquivFin d ℓ J).1 = true := by
  rw [toPartiteHypergraph_of_valid h]; rfl

private lemma toPartiteHypergraph_adj_iff {d ℓ : ℕ} {I : HypergraphIncidenceInstance}
    (h : IsValidPartiteInstance d ℓ I) (u v : Fin I.1.1) :
    (toPartiteHypergraph d ℓ I).toHypergraph.Adj u v ↔
      ∃ e < I.1.2, incBit I e u.1 = true ∧ incBit I e v.1 = true := by
  rw [toPartiteHypergraph_of_valid h]
  exact ⟨fun ⟨_, ⟨⟨e, he⟩, rfl⟩, hu, hv⟩ ↦ ⟨e, he, hu, hv⟩,
    fun ⟨e, he, hu, hv⟩ ↦ ⟨_, ⟨⟨e, he⟩, rfl⟩, hu, hv⟩⟩

/-- Decision language of valid finite incidence instances that are labeled `(d, ℓ)`-representable
with respect to `coordSubsetEquivFin d ℓ`. -/
def labeledRepLanguage (d ℓ : ℕ) : Set HypergraphIncidenceInstance :=
  {I | IsValidPartiteInstance d ℓ I ∧ IsLabeledRepresentable d ℓ (toPartiteHypergraph d ℓ I)}

/-- Decision language of valid finite incidence instances that are `(d, ℓ)`-representable under
some permutation of the `Nat.choose d ℓ` parts. -/
def repLanguage (d ℓ : ℕ) : Set HypergraphIncidenceInstance :=
  {I | IsValidPartiteInstance d ℓ I ∧ IsRepresentable d ℓ (toPartiteHypergraph d ℓ I)}

end ConcreteCarrier

section PolynomialTimeRecognition
open Computability

private lemma getD_map_range {f : ℕ → Bool} {N i : ℕ} (hi : i < N) :
    ((List.range N).map f).getD i false = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl

private noncomputable def coordInPartBool (d ℓ : ℕ) (j c : ℕ) : Bool := by
  classical
  exact if hj : j < d then
    if hc : c < Nat.choose d ℓ then decide (⟨j, hj⟩ ∈ ((coordSubsetEquivFin d ℓ).symm ⟨c, hc⟩).1)
    else false
  else false

private noncomputable def inCoordCutBool (d ℓ : ℕ) (I : HypergraphIncidenceInstance) (j w : ℕ) :
    Bool :=
  (List.range (Nat.choose d ℓ)).any fun c ↦ coordInPartBool d ℓ j c && partBit d ℓ I w c

private def adjBool (I : HypergraphIncidenceInstance) (u v : ℕ) : Bool :=
  (List.range I.1.2).any fun e ↦ incBit I e u && incBit I e v

private noncomputable def reachInit (d ℓ : ℕ) (q : (HypergraphIncidenceInstance × ℕ) × ℕ) :
    List Bool :=
  (List.range q.1.1.1.1).map fun w ↦ decide (w = q.2) && !(inCoordCutBool d ℓ q.1.1 q.1.2 w)

private noncomputable def reachStep (d ℓ : ℕ)
    (p : (((HypergraphIncidenceInstance × ℕ) × ℕ) × ℕ) × List Bool) : List Bool :=
  (List.range p.1.1.1.1.1.1).map fun w' ↦
    p.2.getD w' false || (!(inCoordCutBool d ℓ p.1.1.1.1 p.1.1.1.2 w') &&
      (List.range p.1.1.1.1.1.1).any fun w ↦ p.2.getD w false && adjBool p.1.1.1.1 w w')

private noncomputable def reachVec (d ℓ : ℕ) (I : HypergraphIncidenceInstance) (j u : ℕ) :
    List Bool :=
  iterUnary (reachStep d ℓ) (reachInit d ℓ) ((I, j), u) I.1.1

private def validPartiteDec (d ℓ : ℕ) (I : HypergraphIncidenceInstance) : Bool :=
  decide (I.2.1.length = I.1.1 * Nat.choose d ℓ) && decide (I.2.2.length = I.1.2 * I.1.1) &&
  ((List.range I.1.1).all fun v ↦
    decide (((List.range (Nat.choose d ℓ)).filter fun c ↦ partBit d ℓ I v c).length = 1)) &&
  ((List.range I.1.2).all fun e ↦ (List.range (Nat.choose d ℓ)).all fun c ↦
    decide (((List.range I.1.1).filter fun v ↦ incBit I e v && partBit d ℓ I v c).length = 1)) &&
  ((List.range I.1.1).all fun v ↦ (List.range I.1.2).any fun e ↦ incBit I e v)

private noncomputable def vertexSepDec (d ℓ : ℕ) (I : HypergraphIncidenceInstance) : Bool :=
  (List.range (Nat.choose d ℓ)).all fun c ↦ (List.range I.1.1).all fun u ↦
    (List.range I.1.1).all fun v ↦
      !(partBit d ℓ I u c && partBit d ℓ I v c && !(decide (u = v))) ||
        ((List.range d).any fun j ↦
          !(coordInPartBool d ℓ j c) && !((reachVec d ℓ I j u).getD v false))

private lemma exists_isVertexPath_length_le {V : Type*} [Fintype V] {G : Hypergraph V}
    {S : Set V} {u w : V} (hex : ∃ L, IsVertexPath G u w L ∧ ∀ z ∈ L, z ∉ S) :
    ∃ L, IsVertexPath G u w L ∧ L.length ≤ Fintype.card V ∧ ∀ z ∈ L, z ∉ S := by
  classical
  have hsplit : ∀ {L : List V}, ¬ L.Nodup →
      ∃ L₁ x L₂ L₃, L = L₁ ++ x :: L₂ ++ x :: L₃ := fun {L} ↦ by
    induction L with
    | nil => exact fun h ↦ (h List.nodup_nil).elim
    | cons a t ih =>
      intro h; rw [List.nodup_cons] at h
      by_cases ha : a ∈ t
      · obtain ⟨L₂, L₃, rfl⟩ := List.append_of_mem ha; exact ⟨[], a, L₂, L₃, rfl⟩
      · obtain ⟨L₁, x, L₂, L₃, rfl⟩ := ih (fun ht ↦ h ⟨ha, ht⟩); exact ⟨a :: L₁, x, L₂, L₃, rfl⟩
  have hexk : ∃ k, ∃ L, L.length = k ∧ IsVertexPath G u w L ∧ ∀ z ∈ L, z ∉ S :=
    let ⟨L, hL, hdisj⟩ := hex; ⟨L.length, L, rfl, hL, hdisj⟩
  obtain ⟨L, hlen, hL, hdisj⟩ := Nat.find_spec hexk
  have hnodup : L.Nodup := by
    by_contra hnot; obtain ⟨L₁, x, L₂, L₃, rfl⟩ := hsplit hnot
    obtain ⟨_, hhead, hlast, huV, hwV, hchain⟩ := (isVertexPath_def G u w _).mp hL
    have hlast' : ((L₁ ++ x :: L₂) ++ (x :: L₃)).getLast (by simp) = w := by
      simpa [List.append_assoc] using hlast
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x L₃)] at hlast'
    have h1 : (L₁ ++ (x :: (L₂ ++ x :: L₃))).IsChain G.Adj := by
      simpa [List.append_assoc] using hchain
    have h2 : ((L₁ ++ x :: L₂) ++ (x :: L₃)).IsChain G.Adj := by
      simpa [List.append_assoc] using hchain
    have hL' : IsVertexPath G u w (L₁ ++ x :: L₃) := (isVertexPath_def G u w _).mpr
      ⟨by simp, by cases L₁ <;> simpa using hhead,
        by rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil x L₃)]; exact hlast', huV, hwV,
        h1.left_of_append.append h2.right_of_append fun y hy z hz ↦ by
          rw [← (by simpa using hz : x = z)]
          exact (List.isChain_append.mp h1).2.2 y hy x (by simp)⟩
    exact Nat.find_min hexk (by rw [← hlen]; simp) ⟨L₁ ++ x :: L₃, rfl, hL',
      fun z hz ↦ hdisj z (by simp only [List.mem_append, List.mem_cons] at hz ⊢; tauto)⟩
  exact ⟨L, hL, (List.toFinset_card_of_nodup hnodup) ▸ Finset.card_le_univ L.toFinset, hdisj⟩

private lemma reachVec_getD_eq_true_iff {d ℓ : ℕ} {I : HypergraphIncidenceInstance}
    (h : IsValidPartiteInstance d ℓ I) (j : Fin d) (u v : Fin I.1.1) :
    (reachVec d ℓ I j.1 u.1).getD v.1 false = true ↔
      ∃ L : List (Fin I.1.1), IsVertexPath (toPartiteHypergraph d ℓ I).toHypergraph u v L ∧
        ∀ z ∈ L, z ∉ (toPartiteHypergraph d ℓ I).coordCut j := by
  let H := toPartiteHypergraph d ℓ I
  have hcut : ∀ w : Fin I.1.1, inCoordCutBool d ℓ I j.1 w.1 = true ↔ w ∈ H.coordCut j := fun w ↦ by
    classical
    simp only [inCoordCutBool, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      PartiteHypergraph.mem_coordCut_iff]; constructor
    · rintro ⟨c, hc, hcj, hwc⟩; refine ⟨(coordSubsetEquivFin d ℓ).symm ⟨c, hc⟩, ?_, ?_⟩
      · simp only [coordInPartBool, j.2, hc, ↓reduceDIte, decide_eq_true_eq] at hcj; exact hcj
      · change w ∈ (toPartiteHypergraph d ℓ I).part _; rw [toPartiteHypergraph_mem_part_iff h]
        simpa using hwc
    · rintro ⟨J, hjJ, hwJ⟩; let c := coordSubsetEquivFin d ℓ J
      refine ⟨c.1, c.2, ?_, (toPartiteHypergraph_mem_part_iff h J w).mp hwJ⟩
      simp only [coordInPartBool, j.2, c.2, ↓reduceDIte, decide_eq_true_eq]; simpa [c] using hjJ
  have hwV : ∀ x : Fin I.1.1, x ∈ V(H.toHypergraph) := fun x ↦ by
    change x ∈ V((toPartiteHypergraph d ℓ I).toHypergraph); rw [toPartiteHypergraph_of_valid h]
    trivial
  have hadjIff : ∀ a b : Fin I.1.1, adjBool I a.1 b.1 = true ↔ H.toHypergraph.Adj a b := fun a b ↦
    by rw [toPartiteHypergraph_adj_iff h]; simp [adjBool]
  have hstep : ∀ (s : ℕ) (w : Fin I.1.1),
      (iterUnary (reachStep d ℓ) (reachInit d ℓ) ((I, j.1), u.1) s).getD w.1 false = true ↔
        ∃ L : List (Fin I.1.1),
        IsVertexPath H.toHypergraph u w L ∧ L.length ≤ s + 1 ∧ ∀ z ∈ L, z ∉ H.coordCut j := by
    intro s; induction s with
    | zero =>
      intro w; rw [iterUnary_zero, reachInit, getD_map_range w.2]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq, hcut w]; constructor
      · rintro ⟨hwu, hwNotCut⟩; obtain rfl : w = u := Fin.ext hwu
        exact ⟨[w], IsVertexPath.single (hwV w), le_rfl,
          fun z hz ↦ (List.mem_singleton.mp hz) ▸ hwNotCut⟩
      · rintro ⟨L, hL, hlen, hdisj⟩
        obtain ⟨hne, hhead, hlast, -, -, -⟩ := (isVertexPath_def H.toHypergraph u w L).mp hL
        cases L with
        | nil => exact (hne rfl).elim
        | cons a t => cases t with
          | nil =>
            have hau : a = u := hhead; have haw : a = w := hlast
            exact ⟨congrArg Fin.val (haw.symm.trans hau), haw ▸ hdisj a List.mem_cons_self⟩
          | cons _ _ => simp at hlen
    | succ s ih =>
      intro w; rw [iterUnary_succ, reachStep, getD_map_range w.2]
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
        List.mem_range, Bool.eq_false_iff, ne_eq, hcut w]; constructor
      · rintro (hprev | ⟨hwNotCut, x, hxlt, hxprev, hxadj⟩)
        · obtain ⟨L, hL, hlen, hdisj⟩ := (ih w).mp hprev; exact ⟨L, hL, by omega, hdisj⟩
        · obtain ⟨L, hL, hlen, hdisj⟩ := (ih ⟨x, hxlt⟩).mp hxprev
          have hadj := (hadjIff ⟨x, hxlt⟩ w).mp hxadj
          exact ⟨L ++ [w], by simpa using (hL.reverse.cons hadj.symm).reverse, by simp; omega,
            fun z hz ↦ (List.mem_append.mp hz).elim (hdisj z)
              fun hzw ↦ (List.mem_singleton.mp hzw) ▸ hwNotCut⟩
      · rintro ⟨L, hL, hlen, hdisj⟩
        by_cases hle : L.length ≤ s + 1
        · exact Or.inl ((ih w).mpr ⟨L, hL, hle, hdisj⟩)
        · right
          obtain ⟨hne, hhead, hlast, -, huV, hchain⟩ :=
            (isVertexPath_def _ w u L.reverse).mp hL.reverse
          have hwNotCut := hdisj w (List.mem_reverse.mp (hhead ▸ List.head_mem hne))
          cases hr : L.reverse with
          | nil => exact (hne hr).elim
          | cons a t => cases t with
            | nil =>
              have h1 : L.length = 1 := by
                have hlenR : L.reverse.length = 1 := by rw [hr]; rfl
                rwa [List.length_reverse] at hlenR
              omega
            | cons b t' =>
              have haw : a = w := by simpa [hr] using hhead
              have hlast' : (b :: t').getLast (List.cons_ne_nil b t') = u := by
                have h1 : (a :: b :: t').getLast (List.cons_ne_nil a (b :: t')) = u := by
                  simpa [hr] using hlast
                simpa [List.getLast_cons (List.cons_ne_nil b t')] using h1
              rw [hr] at hchain
              have hadjwb : H.toHypergraph.Adj w b := haw ▸ (List.isChain_cons_cons.mp hchain).1
              have hbt : IsVertexPath H.toHypergraph b u (b :: t') :=
                (isVertexPath_def _ b u (b :: t')).mpr ⟨List.cons_ne_nil b t', rfl, hlast',
                  hwV b, huV, (List.isChain_cons_cons.mp hchain).2⟩
              have hL'len : (b :: t').reverse.length ≤ s + 1 := by
                have hlenR : (a :: b :: t').length = L.length := by rw [← hr, List.length_reverse]
                simp only [List.length_reverse, List.length_cons] at hlenR ⊢; omega
              have hL'disj : ∀ z ∈ (b :: t').reverse, z ∉ H.coordCut j := fun z hz ↦ hdisj z (by
                rw [← List.mem_reverse, hr]; exact List.mem_cons_of_mem a (List.mem_reverse.mp hz))
              exact ⟨hwNotCut, b.1, b.2,
                (ih b).mpr ⟨(b :: t').reverse, hbt.reverse, hL'len, hL'disj⟩,
                (hadjIff b w).mpr hadjwb.symm⟩
  rw [reachVec, hstep I.1.1 v]
  refine ⟨fun ⟨L, hL, _, hdisj⟩ ↦ ⟨L, hL, hdisj⟩, fun hex ↦ ?_⟩
  obtain ⟨L, hL, hle, hdisj⟩ := exists_isVertexPath_length_le hex
  exact ⟨L, hL, by simp only [Fintype.card_fin] at hle; omega, hdisj⟩

private lemma validPartiteDec_eq_true_iff (d ℓ : ℕ) (I : HypergraphIncidenceInstance) :
    validPartiteDec d ℓ I = true ↔ IsValidPartiteInstance d ℓ I := by
  have h1 : ∀ (N : ℕ) (p : ℕ → Bool),
      ((List.range N).filter p).length = 1 ↔ ∃! x, x < N ∧ p x = true := fun N p ↦ by
    have hnodup := List.nodup_range (n := N) |>.filter p
    have hmem : ∀ x, x ∈ (List.range N).filter p ↔ x < N ∧ p x = true := fun x ↦ by
      simp [List.mem_filter, List.mem_range]
    constructor
    · intro hlen; obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨a, (hmem a).mp (by rw [ha]; simp),
        fun b hb ↦ List.mem_singleton.mp (by rw [← ha]; exact (hmem b).mpr hb)⟩
    · rintro ⟨a, ha, huniq⟩; have haL := (hmem a).mpr ha
      cases hL : (List.range N).filter p with
      | nil => rw [hL] at haL; simp at haL
      | cons x xs =>
        have hx : x = a := huniq x ((hmem x).mp (by rw [hL]; exact List.mem_cons_self)); subst hx
        cases xs with
        | nil => simp
        | cons y ys =>
          rw [hL, List.nodup_cons] at hnodup
          exact (hnodup.1 ((huniq y ((hmem y).mp (by rw [hL]; simp))) ▸ List.mem_cons_self)).elim
  simp only [validPartiteDec, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_range, h1, IsValidPartiteInstance]; tauto

private lemma vertexSepDec_eq_true_iff {d ℓ : ℕ} {I : HypergraphIncidenceInstance}
    (h : IsValidPartiteInstance d ℓ I) :
    vertexSepDec d ℓ I = true ↔ (toPartiteHypergraph d ℓ I).IsVertexSeparable := by
  classical
  simp only [vertexSepDec, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.any_eq_true,
    Bool.and_eq_true, PartiteHypergraph.isVertexSeparable_def,
    PartiteHypergraph.areVerticesSeparable_def]; constructor
  · intro hdec J u v hu hv hne; let c := coordSubsetEquivFin d ℓ J
    have hpu : partBit d ℓ I u.1 c.1 = true := (toPartiteHypergraph_mem_part_iff h J u).mp hu
    have hpv : partBit d ℓ I v.1 c.1 = true := (toPartiteHypergraph_mem_part_iff h J v).mp hv
    rcases hdec c.1 c.2 u.1 u.2 v.1 v.2 with ((h1 | h2) | h3) | ⟨j, hjlt, hjc, hreach⟩
    · exact absurd hpu (by simp [h1])
    · exact absurd hpv (by simp [h2])
    · exact absurd (Fin.ext h3) hne
    · refine ⟨⟨j, hjlt⟩, fun hjJ ↦ ?_, fun L hL ↦ ?_⟩
      · have htrue : coordInPartBool d ℓ j c.1 = true := by
          simp only [coordInPartBool, hjlt, c.2, ↓reduceDIte, decide_eq_true_eq]
          simpa [c] using hjJ
        simp [htrue] at hjc
      · by_contra hnone; push Not at hnone
        have htrue := (reachVec_getD_eq_true_iff h ⟨j, hjlt⟩ u v).mpr ⟨L, hL, hnone⟩
        exact absurd (htrue.symm.trans hreach) (by decide)
  · intro hsep c hc u hu v hv
    by_cases hcond : partBit d ℓ I u c = true ∧ partBit d ℓ I v c = true ∧ u ≠ v
    · right; let J := (coordSubsetEquivFin d ℓ).symm ⟨c, hc⟩
      have huJ : ⟨u, hu⟩ ∈ (toPartiteHypergraph d ℓ I).part J := by
        rw [toPartiteHypergraph_mem_part_iff h]; simpa [J] using hcond.1
      have hvJ : ⟨v, hv⟩ ∈ (toPartiteHypergraph d ℓ I).part J := by
        rw [toPartiteHypergraph_mem_part_iff h]; simpa [J] using hcond.2.1
      obtain ⟨j, hjJ, hsepj⟩ :=
        hsep J ⟨u, hu⟩ ⟨v, hv⟩ huJ hvJ (fun hEq ↦ hcond.2.2 (congrArg Fin.val hEq))
      refine ⟨j.1, j.2, ?_, ?_⟩
      · simp only [coordInPartBool, j.2, hc, ↓reduceDIte, decide_eq_false_iff_not]; exact hjJ
      · rw [Bool.eq_false_iff, ne_eq, reachVec_getD_eq_true_iff h j ⟨u, hu⟩ ⟨v, hv⟩]
        rintro ⟨L, hL, hdisj⟩; obtain ⟨w, hwL, hwCut⟩ := hsepj L hL; exact hdisj w hwL hwCut
    · left; by_cases h1 : partBit d ℓ I u c = true
      · by_cases h2 : partBit d ℓ I v c = true
        · right; by_contra hne; exact hcond ⟨h1, h2, hne⟩
        · left; right; exact Bool.eq_false_iff.mpr h2
      · left; left; exact Bool.eq_false_iff.mpr h1

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb
private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb
private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma pAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary
private lemma pMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary
private lemma pEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
private lemma pGetD {α αΓ : Type} {ea : α → List αΓ} {fL : α → List Bool} {fi : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) fL)
    (hi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (fL x).getD (fi x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma computableInPolyTime_of_bounded_nat {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} (b₀ : β) (A : ℕ) (g : ℕ → β) (hg : ∀ x, A ≤ x → g x = b₀) :
    ComputableInPolyTime unaryUnit eb g := by
  induction A generalizing g with
  | zero => exact (pconst b₀).of_eq fun x ↦ (hg x (Nat.zero_le x)).symm
  | succ A ih =>
    let g' : ℕ → β := fun x ↦ if x < A then g x else b₀
    have hg' := ih g' fun x hx ↦ by simp [g', Nat.not_lt.mpr hx]
    refine (ComputableInPolyTime.ite (pEq (computableInPolyTime_id unaryUnit) (pconst A))
      (pconst (g A)) hg').of_eq fun x ↦ ?_
    by_cases hxA : x = A
    · subst hxA; simp
    · by_cases hlt : x < A <;> [simp [hxA, g', hlt]; simp [hxA, g', hlt, hg x (by omega)]]

private lemma computableInPolyTime_coordInPartBool (d ℓ : ℕ) :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
      (fun p ↦ coordInPartBool d ℓ p.1 p.2) := by
  have hgen : ∀ (A : ℕ) (g : ℕ × ℕ → Bool),
      (∀ a b, A ≤ a ∨ Nat.choose d ℓ ≤ b → g (a, b) = false) →
      ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool g := fun A ↦ by
    induction A with
    | zero =>
      intro g hg; exact (pconst false).of_eq fun ⟨a, b⟩ ↦ (hg a b (Or.inl (Nat.zero_le a))).symm
    | succ A ih =>
      intro g hg
      have hslice : ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) encodeBool
          (fun p ↦ g (A, p.2)) :=
        psnd.comp (computableInPolyTime_of_bounded_nat false (Nat.choose d ℓ) (fun b ↦ g (A, b))
          fun b hb ↦ hg A b (Or.inr hb))
      let g' : ℕ × ℕ → Bool := fun p ↦ if p.1 < A then g p else false
      have hg' := ih g' fun a b hab ↦ hab.elim (fun ha ↦ by simp [g', Nat.not_lt.mpr ha])
        fun hb ↦ by by_cases hlt : a < A <;> simp [g', hlt, hg a b (Or.inr hb)]
      refine (ComputableInPolyTime.ite (pEq pfst (pconst A)) hslice hg').of_eq fun ⟨a, b⟩ ↦ ?_
      by_cases haA : a = A
      · subst haA; simp
      · by_cases hlt : a < A <;>
          [simp [haA, g', hlt]; simp [haA, g', hlt, hg a b (Or.inl (by omega))]]
  exact hgen d _ fun a b hab ↦ hab.elim (fun ha ↦ by simp [coordInPartBool, Nat.not_lt.mpr ha])
    fun hb ↦ by by_cases hlt : a < d <;> simp [coordInPartBool, hlt, Nat.not_lt.mpr hb]

private lemma pPartBit {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (d ℓ : ℕ)
    {fI : α → HypergraphIncidenceInstance} {fv fc : α → ℕ}
    (hI : ComputableInPolyTime ea encodeHypergraphIncidence fI)
    (hv : ComputableInPolyTime ea unaryUnit fv) (hc : ComputableInPolyTime ea unaryUnit fc) :
    ComputableInPolyTime ea encodeBool (fun x ↦ partBit d ℓ (fI x) (fv x) (fc x)) :=
  pGetD (hI.comp (psnd.comp pfst)) (pAdd (pMul hv (pconst (Nat.choose d ℓ))) hc)

private lemma pIncBit {α αΓ : Type} {ea : α → List αΓ}
    {fI : α → HypergraphIncidenceInstance} {fe fv : α → ℕ}
    (hI : ComputableInPolyTime ea encodeHypergraphIncidence fI)
    (he : ComputableInPolyTime ea unaryUnit fe) (hv : ComputableInPolyTime ea unaryUnit fv) :
    ComputableInPolyTime ea encodeBool (fun x ↦ incBit (fI x) (fe x) (fv x)) :=
  pGetD (hI.comp (psnd.comp psnd)) (pAdd (pMul he (hI.comp (pfst.comp pfst))) hv)

private lemma pInCoordCut {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (d ℓ : ℕ)
    {fI : α → HypergraphIncidenceInstance} {fj fw : α → ℕ}
    (hI : ComputableInPolyTime ea encodeHypergraphIncidence fI)
    (hj : ComputableInPolyTime ea unaryUnit fj) (hw : ComputableInPolyTime ea unaryUnit fw) :
    ComputableInPolyTime ea encodeBool (fun x ↦ inCoordCutBool d ℓ (fI x) (fj x) (fw x)) := by
  have _ : Fintype αΓ := Fintype.ofFinite αΓ
  exact (pconst (Nat.choose d ℓ)).exists_lt
    ((((pfst.comp hj).prodMk psnd).comp (computableInPolyTime_coordInPartBool d ℓ)).and
      (pPartBit d ℓ (pfst.comp hI) (pfst.comp hw) psnd))

/-- For every fixed `(d, ℓ)`, recognizing whether a finite incidence instance is valid and
labeled `(d, ℓ)`-representable belongs to deterministic polynomial time (`InP`). -/
theorem inP_labeledRepLanguage (d ℓ : ℕ) :
    Computability.InP encodeHypergraphIncidence (labeledRepLanguage d ℓ) := by
  let enc0 := encodeHypergraphIncidence
  have hN : ComputableInPolyTime enc0 unaryUnit (fun I ↦ I.1.1) := pfst.comp pfst
  have hM : ComputableInPolyTime enc0 unaryUnit (fun I ↦ I.1.2) := pfst.comp psnd
  have hvalidP : ComputableInPolyTime enc0 encodeBool (validPartiteDec d ℓ) :=
    ((((pEq ((psnd.comp pfst).comp (computableInPolyTime_length (id : List Bool → List Bool)))
            (pMul hN (pconst (Nat.choose d ℓ)))).and
        (pEq ((psnd.comp psnd).comp (computableInPolyTime_length (id : List Bool → List Bool)))
            (pMul hM hN))).and
      (hN.forall_lt (pEq ((pconst (Nat.choose d ℓ)).count_lt
        (pPartBit d ℓ (pfst.comp pfst) (pfst.comp psnd) psnd)) (pconst 1)))).and
      (hM.forall_lt ((pconst (Nat.choose d ℓ)).forall_lt
        (pEq (((pfst.comp pfst).comp hN).count_lt
          ((pIncBit (pfst.comp (pfst.comp pfst)) (pfst.comp (pfst.comp psnd)) psnd).and
            (pPartBit d ℓ (pfst.comp (pfst.comp pfst)) psnd (pfst.comp psnd))))
          (pconst 1))))).and
      (hN.forall_lt ((pfst.comp hM).exists_lt (pIncBit (pfst.comp pfst) psnd (pfst.comp psnd))))
  let encQ := encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit
  have hIq : ComputableInPolyTime encQ enc0 (fun q ↦ q.1.1) := pfst.comp pfst
  have hjq : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have huq : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.2) := psnd
  have hNq : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.1.1.1) := hIq.comp hN
  let encS := encodeProdList (encodeProdList encQ unaryUnit) (id : List Bool → List Bool)
  have hIs : ComputableInPolyTime encS enc0 (fun p ↦ p.1.1.1.1) := (pfst.comp pfst).comp hIq
  have hjs : ComputableInPolyTime encS unaryUnit (fun p ↦ p.1.1.1.2) := (pfst.comp pfst).comp hjq
  have hNs : ComputableInPolyTime encS unaryUnit (fun p ↦ p.1.1.1.1.1.1) :=
    (pfst.comp pfst).comp hNq
  have hst : ComputableInPolyTime encS (id : List Bool → List Bool) (fun p ↦ p.2) := psnd
  have hreachP : ComputableInPolyTime encQ (id : List Bool → List Bool)
      (fun q ↦ reachVec d ℓ q.1.1 q.1.2 q.2) :=
    hNq.iterate_unary
      (hNq.build_bool_list ((pEq psnd (pfst.comp huq)).and
        (pInCoordCut d ℓ (pfst.comp hIq) (pfst.comp hjq) psnd).not))
      (hNs.build_bool_list ((pGetD (pfst.comp hst) psnd).or
        ((pInCoordCut d ℓ (pfst.comp hIs) (pfst.comp hjs) psnd).not.and
          ((pfst.comp hNs).exists_lt ((pGetD (pfst.comp (pfst.comp hst)) psnd).and
            (((pfst.comp (pfst.comp hIs)).comp hM).exists_lt
              ((pIncBit (pfst.comp (pfst.comp (pfst.comp hIs))) psnd (pfst.comp psnd)).and
                (pIncBit (pfst.comp (pfst.comp (pfst.comp hIs))) psnd
                  (pfst.comp (pfst.comp psnd))))))))))
      Polynomial.X fun ⟨⟨I, j⟩, u⟩ s _ ↦ by
        have hle : I.1.1 ≤ (encQ ((I, j), u)).length := by
          simp only [encQ, enc0, length_encodeProdList, length_encodeHypergraphIncidence,
            length_unaryUnit]; omega
        cases s with
        | zero =>
          rw [iterUnary_zero]
          simpa only [reachInit, List.length_map, List.length_range, Polynomial.eval_X] using hle
        | succ s =>
          rw [iterUnary_succ]
          simpa only [reachStep, List.length_map, List.length_range, Polynomial.eval_X] using hle
  let enc3 := encodeProdList (encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit) unaryUnit
  have hI3 : ComputableInPolyTime enc3 enc0 (fun q ↦ q.1.1.1) := pfst.comp (pfst.comp pfst)
  have hc3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.1.2) := pfst.comp (pfst.comp psnd)
  have hu3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hv3 : ComputableInPolyTime enc3 unaryUnit (fun q ↦ q.2) := psnd
  have hsepP : ComputableInPolyTime enc0 encodeBool (vertexSepDec d ℓ) :=
    (pconst (Nat.choose d ℓ)).forall_lt ((pfst.comp hN).forall_lt
      ((pfst.comp (pfst.comp hN)).forall_lt
        ((((pPartBit d ℓ hI3 hu3 hc3).and (pPartBit d ℓ hI3 hv3 hc3)).and
            (pEq hu3 hv3).not).not.or
          ((pconst d).exists_lt
            (((psnd.prodMk (pfst.comp hc3)).comp
                (computableInPolyTime_coordInPartBool d ℓ)).not.and
              (pGetD ((((pfst.comp hI3).prodMk psnd).prodMk (pfst.comp hu3)).comp hreachP)
                (pfst.comp hv3)).not)))))
  have hset : labeledRepLanguage d ℓ =
      {I | (validPartiteDec d ℓ I && vertexSepDec d ℓ I) = true} := by
    ext I
    simp only [labeledRepLanguage, Set.mem_ofPred_eq, Bool.and_eq_true, validPartiteDec_eq_true_iff]
    refine and_congr_right fun hvalid ↦ ?_
    rw [vertexSepDec_eq_true_iff hvalid,
      isLabeledRepresentable_iff _ (toPartiteHypergraph_finite_vertexSet d ℓ I)
        (toPartiteHypergraph_noIsolatedVertices hvalid)]
  rw [hset]; exact Computability.InP.of_bool_computableInPolyTime _ (hvalidP.and hsepP)

private noncomputable def permCol (d ℓ : ℕ) (σ : Equiv.Perm (CoordSubset d ℓ)) (c : ℕ) : ℕ :=
  if hc : c < Nat.choose d ℓ then
    (coordSubsetEquivFin d ℓ (σ.symm ((coordSubsetEquivFin d ℓ).symm ⟨c, hc⟩))).1
  else 0

private noncomputable def permuteInstance (d ℓ : ℕ) (σ : Equiv.Perm (CoordSubset d ℓ))
    (I : HypergraphIncidenceInstance) : HypergraphIncidenceInstance :=
  (I.1,
    ((List.range I.2.1.length).map fun idx ↦
      I.2.1.getD
        ((idx / Nat.choose d ℓ) * Nat.choose d ℓ + permCol d ℓ σ (idx % Nat.choose d ℓ)) false,
     I.2.2))

private lemma permCol_lt {d ℓ : ℕ} (σ : Equiv.Perm (CoordSubset d ℓ)) {c : ℕ}
    (hc : c < Nat.choose d ℓ) : permCol d ℓ σ c < Nat.choose d ℓ := by
  simp only [permCol, hc, ↓reduceDIte]; exact (coordSubsetEquivFin d ℓ _).2

private lemma partBit_permuteInstance {d ℓ : ℕ} (σ : Equiv.Perm (CoordSubset d ℓ))
    {I : HypergraphIncidenceInstance} (hlen : I.2.1.length = I.1.1 * Nat.choose d ℓ)
    {v c : ℕ} (hv : v < I.1.1) (hc : c < Nat.choose d ℓ) :
    partBit d ℓ (permuteInstance d ℓ σ I) v c = partBit d ℓ I v (permCol d ℓ σ c) := by
  have hkpos : 0 < Nat.choose d ℓ := by omega
  have hlt : v * Nat.choose d ℓ + c < I.2.1.length := by
    rw [hlen]; have hmul := Nat.mul_le_mul_right (Nat.choose d ℓ) hv; rw [Nat.add_one_mul] at hmul
    omega
  simp only [partBit, permuteInstance]; rw [getD_map_range hlt,
    show (v * Nat.choose d ℓ + c) / Nat.choose d ℓ = v by
      rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt hc, Nat.add_zero],
    show (v * Nat.choose d ℓ + c) % Nat.choose d ℓ = c by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]]

private lemma isValidPartiteInstance_permuteInstance_of_valid {d ℓ : ℕ}
    (σ : Equiv.Perm (CoordSubset d ℓ)) {I : HypergraphIncidenceInstance}
    (h : IsValidPartiteInstance d ℓ I) :
    IsValidPartiteInstance d ℓ (permuteInstance d ℓ σ I) := by
  refine ⟨by simp [permuteInstance, h.1], h.2.1, fun v hv ↦ ?_, fun e he c hc ↦ ?_, h.2.2.2.2⟩
  · obtain ⟨c₀, ⟨hc₀, hvc₀⟩, huniq⟩ := h.2.2.1 v hv
    refine ⟨permCol d ℓ σ.symm c₀, ⟨permCol_lt σ.symm hc₀, ?_⟩, fun c ⟨hc, hvc⟩ ↦ ?_⟩
    · rw [partBit_permuteInstance σ h.1 hv (permCol_lt σ.symm hc₀),
        show permCol d ℓ σ (permCol d ℓ σ.symm c₀) = c₀ by simp [permCol, hc₀]]; exact hvc₀
    · rw [partBit_permuteInstance σ h.1 hv hc] at hvc
      rw [← huniq (permCol d ℓ σ c) ⟨permCol_lt σ hc, hvc⟩]; simp [permCol, hc]
  · obtain ⟨v₀, ⟨hv₀, hinc₀, hpart₀⟩, huniq⟩ :=
      h.2.2.2.1 e he (permCol d ℓ σ c) (permCol_lt σ hc)
    exact ⟨v₀, ⟨hv₀, hinc₀, by rw [partBit_permuteInstance σ h.1 hv₀ hc]; exact hpart₀⟩,
      fun v ⟨hv, hinc, hpart⟩ ↦
        huniq v ⟨hv, hinc, by rwa [partBit_permuteInstance σ h.1 hv hc] at hpart⟩⟩

/-- For every fixed `(d, ℓ)`, recognizing whether a finite incidence instance is valid and
`(d, ℓ)`-representable (over all permutations of the `Nat.choose d ℓ` parts) belongs to
deterministic polynomial time (`InP`). -/
theorem inP_repLanguage (d ℓ : ℕ) :
    Computability.InP encodeHypergraphIncidence (repLanguage d ℓ) := by
  have htoH : ∀ (σ : Equiv.Perm (CoordSubset d ℓ)) {I : HypergraphIncidenceInstance}
      (h : IsValidPartiteInstance d ℓ I),
      toPartiteHypergraph d ℓ (permuteInstance d ℓ σ I) = (toPartiteHypergraph d ℓ I).relabel σ :=
    fun σ I h ↦ by
      have h' := isValidPartiteInstance_permuteInstance_of_valid σ h
      apply PartiteHypergraph.ext
      · rw [toPartiteHypergraph_of_valid h', PartiteHypergraph.relabel_toHypergraph,
          toPartiteHypergraph_of_valid h]; rfl
      · funext J; ext v
        have h1 := toPartiteHypergraph_mem_part_iff h' J v
        have h2 : v ∈ ((toPartiteHypergraph d ℓ I).relabel σ).part J ↔
            partBit d ℓ I v.1 (coordSubsetEquivFin d ℓ (σ.symm J)).1 = true := by
          rw [PartiteHypergraph.relabel_part]; exact toPartiteHypergraph_mem_part_iff h (σ.symm J) v
        have h3 : partBit d ℓ (permuteInstance d ℓ σ I) v.1 (coordSubsetEquivFin d ℓ J).1 =
            partBit d ℓ I v.1 (coordSubsetEquivFin d ℓ (σ.symm J)).1 := by
          rw [partBit_permuteInstance σ h.1 v.2 (coordSubsetEquivFin d ℓ J).2]; simp [permCol]
        exact h1.trans (by rw [h3]; exact h2.symm)
  have hunion : repLanguage d ℓ =
      ⋃ σ ∈ (Finset.univ : Finset (Equiv.Perm (CoordSubset d ℓ))),
        (permuteInstance d ℓ σ) ⁻¹' (labeledRepLanguage d ℓ) := by
    ext I
    simp only [repLanguage, labeledRepLanguage, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_univ, Set.mem_preimage, isRepresentable_def, exists_prop, true_and]; constructor
    · rintro ⟨hvalid, σ, hrep⟩
      exact ⟨σ, isValidPartiteInstance_permuteInstance_of_valid σ hvalid, by rwa [htoH σ hvalid]⟩
    · rintro ⟨σ, hvalid', hrep'⟩
      have hlen : I.2.1.length = I.1.1 * Nat.choose d ℓ := by
        have h1 := hvalid'.1
        simp only [permuteInstance, List.length_map, List.length_range] at h1; exact h1
      have hsymm : permuteInstance d ℓ σ.symm (permuteInstance d ℓ σ I) = I := by
        rcases I with ⟨⟨n, m⟩, ⟨pb, ib⟩⟩
        simp only [permuteInstance, Prod.mk.injEq, true_and, and_true]
        refine List.ext_getElem (by simp) fun idx _ h2 ↦ ?_
        have hlen' : pb.length = n * Nat.choose d ℓ := hlen
        have hkpos : 0 < Nat.choose d ℓ := by
          by_contra hk0; push Not at hk0; rw [Nat.le_zero.mp hk0, Nat.mul_zero] at hlen'; omega
        have hv : idx / Nat.choose d ℓ < n := by rw [Nat.div_lt_iff_lt_mul hkpos]; omega
        have hc : idx % Nat.choose d ℓ < Nat.choose d ℓ := Nat.mod_lt idx hkpos
        have hlt2 : idx / Nat.choose d ℓ * Nat.choose d ℓ +
            permCol d ℓ σ.symm (idx % Nat.choose d ℓ) < pb.length := by
          have hmul := Nat.mul_le_mul_right (Nat.choose d ℓ) hv; rw [Nat.add_one_mul] at hmul
          have := permCol_lt σ.symm hc; omega
        simp only [List.getElem_map, List.getElem_range]; rw [getD_map_range hlt2,
          show (idx / Nat.choose d ℓ * Nat.choose d ℓ +
              permCol d ℓ σ.symm (idx % Nat.choose d ℓ)) / Nat.choose d ℓ = idx / Nat.choose d ℓ by
            rw [Nat.mul_comm, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (permCol_lt σ.symm hc),
              Nat.add_zero],
          show (idx / Nat.choose d ℓ * Nat.choose d ℓ +
              permCol d ℓ σ.symm (idx % Nat.choose d ℓ)) % Nat.choose d ℓ =
              permCol d ℓ σ.symm (idx % Nat.choose d ℓ) by
            rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (permCol_lt σ.symm hc)],
          show permCol d ℓ σ (permCol d ℓ σ.symm (idx % Nat.choose d ℓ)) = idx % Nat.choose d ℓ by
            simp [permCol, hc],
          Nat.div_add_mod' idx (Nat.choose d ℓ), List.getD_eq_getElem _ _ h2]
      have hvalid : IsValidPartiteInstance d ℓ I := by
        simpa only [hsymm] using isValidPartiteInstance_permuteInstance_of_valid σ.symm hvalid'
      exact ⟨hvalid, σ, by rwa [← htoH σ hvalid]⟩
  rw [hunion]; classical
  have hpermP : ∀ σ : Equiv.Perm (CoordSubset d ℓ),
      ComputableInPolyTime encodeHypergraphIncidence encodeHypergraphIncidence
        (permuteInstance d ℓ σ) := fun σ ↦ by
    have hperm : ComputableInPolyTime unaryUnit unaryUnit (permCol d ℓ σ) :=
      computableInPolyTime_of_bounded_nat 0 (Nat.choose d ℓ) (permCol d ℓ σ)
        fun c hc ↦ by simp [permCol, Nat.not_lt.mpr hc]
    have hpart : ComputableInPolyTime encodeHypergraphIncidence (id : List Bool → List Bool)
        (fun I ↦ (permuteInstance d ℓ σ I).2.1) :=
      ((psnd.comp pfst).comp (computableInPolyTime_length (id : List Bool → List Bool)))
        |>.build_bool_list (pGetD (pfst.comp (psnd.comp pfst))
          (pAdd (pMul ((psnd.prodMk (pconst (Nat.choose d ℓ))).comp computableInPolyTime_div_unary)
              (pconst (Nat.choose d ℓ)))
            (((psnd.prodMk (pconst (Nat.choose d ℓ))).comp computableInPolyTime_mod_unary).comp
              hperm)))
    exact pfst.prodMk (hpart.prodMk (psnd.comp psnd))
  have hbi : ∀ (s : Finset (Equiv.Perm (CoordSubset d ℓ))),
      Computability.InP encodeHypergraphIncidence
        (⋃ σ ∈ s, (permuteInstance d ℓ σ) ⁻¹' (labeledRepLanguage d ℓ)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using Computability.InP.empty encodeHypergraphIncidence
    | insert a s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact (Computability.InP.of_manyOneReducible
        (Computability.polyTimeManyOneReducible_iff.mpr
          ⟨permuteInstance d ℓ a, hpermP a, fun _ ↦ Iff.rfl⟩)
        (inP_labeledRepLanguage d ℓ)).union ih
  exact hbi Finset.univ

end PolynomialTimeRecognition

section Witnesses

/-- Concrete `1`-edge, `3`-vertex valid incidence instance for `(d, ℓ) = (3, 1)` belonging to
both `labeledRepLanguage 3 1` and `repLanguage 3 1`. -/
def singleEdgeInstance31 : HypergraphIncidenceInstance :=
  ((3, 1), ([true, false, false, false, true, false, false, false, true], [true, true, true]))

/-- Concrete `2`-edge, `4`-vertex valid incidence instance for `(d, ℓ) = (3, 1)` (two hyperedges
sharing two vertices) that is valid yet not `(3, 1)`-representable under any part labeling. -/
def nearTwinInstance31 : HypergraphIncidenceInstance :=
  ((4, 2),
    ([true, false, false, false, true, false, false, false, true, true, false, false],
     [true, true, true, false, false, true, true, true]))

/-- `singleEdgeInstance31` is a valid `(3, 1)` incidence instance in `labeledRepLanguage 3 1`. -/
theorem singleEdgeInstance31_mem_labeled : singleEdgeInstance31 ∈ labeledRepLanguage 3 1 := by
  have hvalid : IsValidPartiteInstance 3 1 singleEdgeInstance31 := by
    rw [← validPartiteDec_eq_true_iff]; decide
  refine ⟨hvalid, ?_⟩
  rw [isLabeledRepresentable_iff _ (toPartiteHypergraph_finite_vertexSet 3 1 _)
    (toPartiteHypergraph_noIsolatedVertices hvalid), PartiteHypergraph.isVertexSeparable_def]
  intro J u v hu hv hne; rw [toPartiteHypergraph_mem_part_iff hvalid] at hu hv
  have huniq : ∀ (a b c : Fin 3), partBit 3 1 singleEdgeInstance31 a.1 c.1 = true →
      partBit 3 1 singleEdgeInstance31 b.1 c.1 = true → a.1 = b.1 := by decide
  exact (hne (Fin.ext (huniq ⟨u.1, u.2⟩ ⟨v.1, v.2⟩ (coordSubsetEquivFin 3 1 J) hu hv))).elim

/-- Explicit part-preserving geometric representation of
`toPartiteHypergraph 3 1 singleEdgeInstance31` constructed via `candPartiteIso`. -/
noncomputable def singleEdgeInstance31CandPartiteIso :
    (toPartiteHypergraph 3 1 singleEdgeInstance31).PartiteIso
      (pointSubspaceHypergraph 3 1 (repPointSet (toPartiteHypergraph 3 1 singleEdgeInstance31)
        (Hypergraph.finite_edgeSet_of_finite_vertexSet
          (toPartiteHypergraph_finite_vertexSet 3 1 singleEdgeInstance31)))) :=
  candPartiteIso (toPartiteHypergraph_finite_vertexSet 3 1 singleEdgeInstance31)
    (toPartiteHypergraph_noIsolatedVertices singleEdgeInstance31_mem_labeled.1)
    ((isLabeledRepresentable_iff_candSubspace_injective _ _ _).mp
      singleEdgeInstance31_mem_labeled.2)

private lemma nearTwinInstance31_not_mem_rep : nearTwinInstance31 ∉ repLanguage 3 1 := by
  rintro ⟨hvalid, hrep⟩
  let eq3 : CoordSubset 3 1 ≃ Fin 3 := (coordSubsetEquivFin 3 1).trans (finCongr rfl)
  have hline :
      IsLineRepresentable 3 ((toPartiteHypergraph 3 1 nearTwinInstance31).relabel eq3) := by
    rw [isLineRepresentable_iff_isRepresentable]
    obtain ⟨σ, hσ⟩ := (isRepresentable_def 3 1 _).mp hrep
    refine ⟨eq3.symm.trans σ, ?_⟩; rw [PartiteHypergraph.relabel_relabel]
    have hcomp : eq3.trans (eq3.symm.trans σ) = σ := Equiv.ext fun x ↦ by simp
    rwa [hcomp]
  have hlin := ((isLineRepresentable_iff _ (toPartiteHypergraph_finite_vertexSet 3 1 _)
    (toPartiteHypergraph_noIsolatedVertices hvalid)).mp hline).isLineEdgeSeparable.isLinear
  let e0 : Set (Fin nearTwinInstance31.1.1) := {v | incBit nearTwinInstance31 0 v.1 = true}
  let e1 : Set (Fin nearTwinInstance31.1.1) := {v | incBit nearTwinInstance31 1 v.1 = true}
  have he0 : e0 ∈ E((toPartiteHypergraph 3 1 nearTwinInstance31).toHypergraph) := by
    rw [toPartiteHypergraph_of_valid hvalid]; exact ⟨⟨0, by decide⟩, rfl⟩
  have he1 : e1 ∈ E((toPartiteHypergraph 3 1 nearTwinInstance31).toHypergraph) := by
    rw [toPartiteHypergraph_of_valid hvalid]; exact ⟨⟨1, by decide⟩, rfl⟩
  have hne : e0 ≠ e1 := fun hEq ↦ by
    have hmem : (⟨0, by decide⟩ : Fin nearTwinInstance31.1.1) ∈ e0 := by decide
    rw [hEq] at hmem; exact absurd hmem (by decide)
  have hEq12 := Hypergraph.isLinear_def.mp hlin he0 he1 hne
    (show (⟨1, by decide⟩ : Fin nearTwinInstance31.1.1) ∈ e0 ∩ e1 from ⟨by decide, by decide⟩)
    (show (⟨2, by decide⟩ : Fin nearTwinInstance31.1.1) ∈ e0 ∩ e1 from ⟨by decide, by decide⟩)
  exact absurd (congrArg Fin.val hEq12) (by decide)

/-- Non-vacuity witness for `labeledRepLanguage 3 1`: there exist valid finite incidence instances
both inside and outside `labeledRepLanguage 3 1`. -/
theorem exists_labeledRepLanguage_witness :
    ∃ a b : HypergraphIncidenceInstance,
      IsValidPartiteInstance 3 1 a ∧ IsValidPartiteInstance 3 1 b ∧
      a ∈ labeledRepLanguage 3 1 ∧ b ∉ labeledRepLanguage 3 1 :=
  ⟨singleEdgeInstance31, nearTwinInstance31, singleEdgeInstance31_mem_labeled.1,
    by rw [← validPartiteDec_eq_true_iff]; decide,
    ⟨singleEdgeInstance31_mem_labeled.1, ⟨_, ⟨singleEdgeInstance31CandPartiteIso⟩⟩⟩,
    fun ⟨hvalid, hlab⟩ ↦ nearTwinInstance31_not_mem_rep ⟨hvalid, Equiv.refl _, by simpa using hlab⟩⟩

/-- Non-vacuity witness for `repLanguage 3 1`: there exist valid finite incidence instances both
inside and outside `repLanguage 3 1`. -/
theorem exists_repLanguage_witness :
    ∃ a b : HypergraphIncidenceInstance,
      IsValidPartiteInstance 3 1 a ∧ IsValidPartiteInstance 3 1 b ∧
      a ∈ repLanguage 3 1 ∧ b ∉ repLanguage 3 1 :=
  ⟨singleEdgeInstance31, nearTwinInstance31, singleEdgeInstance31_mem_labeled.1,
    by rw [← validPartiteDec_eq_true_iff]; decide,
    ⟨singleEdgeInstance31_mem_labeled.1, Equiv.refl _,
      by simpa using singleEdgeInstance31_mem_labeled.2⟩,
    nearTwinInstance31_not_mem_rep⟩

end Witnesses
end Papers.arxiv_2111_13555
