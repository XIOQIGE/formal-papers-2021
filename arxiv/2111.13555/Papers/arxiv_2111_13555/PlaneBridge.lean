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
public import Papers.arxiv_2111_13555.PlaneDirections

/-!
# Bridging Plane Many-Directions Representations and `(d, 1)`-Hypergraphs

Connects the planar `k`-directions hypergraphs and random-projection / direction-sensitivity
constructions of Section 4.2 in Oksana Firman and Joachim Spoerhase, *Hypergraph Representation
via Axis-Aligned Point-Subspace Cover* (`arXiv:2111.13555v4`, `dmtcs-poin-line-covering.tex`),
with the `PartiteHypergraph`,
`pointLineHypergraph`, `IsLineRepresentable`, and `IsLineVertexSeparable` framework.

## Main declarations

- `planeDirPartiteHypergraph`, `IsPlaneDirRepresentable`: `PartiteHypergraph (Fin k)` wrapper for
  `planeDirHypergraph` and `planeDirPart`, and planar `k`-directions representability.
- `coordLinePartiteHypergraph`, `direction_axisAlignedSubspace_singleton`,
  `mk'_coordLineDir_eq_axisAlignedSubspace`, `pointLineHypergraph_eq_coordLinePartiteHypergraph`,
  `pointLineHypergraph_partiteIso_coordLine`: exact identification between `pointLineHypergraph`
  and `coordLinePartiteHypergraph`.
- `exists_ae_planeDirPartiteIso_of_isLineRepresentable`,
  `isPlaneDirRepresentable_of_isLineRepresentable`: almost-sure random `[0, 1]^{2 × d}` matrix
  embedding showing every `(d, 1)`-hypergraph admits a planar `d`-directions representation.
- `fig6Vecs`, `fig6Dirs`, `fig6Points`, `fig6PartiteHypergraph`,
  `fig6PartiteHypergraph_not_isLineVertexSeparable`,
  `exists_isPlaneDirRepresentable_and_not_isLineRepresentable_three`: three-point,
  three-directions planar configuration that is not line vertex-separable, not
  `(3, 1)`-representable, and not line-representable in `ℝ^3`.
- `isPlaneDirRepresentable_k4Good`, `not_isPlaneDirRepresentable_k4BadDirs`,
  `not_exists_partiteIso_relabel_k4BadDirs`: `PartiteIso`-based direction sensitivity on `4`
  points and `6` directions (`k4GoodDirs` vs. `k4BadDirs`).

## Source correspondence

- `dmtcs-poin-line-covering.tex` (Section 4.2, "Plane Many-Directions Representations"):
  - Embedding `(d, 1)`-hypergraphs on the plane with `d` directions:
    `pointLineHypergraph_partiteIso_coordLine`,
    `exists_ae_planeDirPartiteIso_of_isLineRepresentable`,
    `isPlaneDirRepresentable_of_isLineRepresentable`.
  - Converse counterexample (`\label{fig:3-directions}`):
    `fig6PartiteHypergraph`, `fig6PartiteHypergraph_not_isLineVertexSeparable`,
    `exists_isPlaneDirRepresentable_and_not_isLineRepresentable_three`.
  - Direction sensitivity (`\label{fig:k4}`): `isPlaneDirRepresentable_k4Good`,
    `not_isPlaneDirRepresentable_k4BadDirs`, `not_exists_partiteIso_relabel_k4BadDirs`.
-/

@[expose] public section

open scoped Hypergraph

namespace Papers.arxiv_2111_13555

section PartitePlaneWrapper

private def partiteIsoOfMapSet {ι V₁ V₂ : Type*}
    {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂}
    (φ : H₁.toHypergraph.Iso H₂.toHypergraph)
    (hpart : ∀ i : ι, Hypergraph.mapSet φ.toEquiv (H₁.part i) = H₂.part i) :
    H₁.PartiteIso H₂ where
  toIso := φ
  mem_part_iff i v := by
    rw [← Hypergraph.val_mem_mapSet_iff φ.toEquiv (s := H₁.part i) v, hpart i]

private theorem hasNoIsolatedVertices_of_iso {V₁ V₂ : Type*} {G : Hypergraph V₁}
    {H : Hypergraph V₂} (φ : G.Iso H) (hG : HasNoIsolatedVertices G) :
    HasNoIsolatedVertices H := by
  rw [hasNoIsolatedVertices_def] at hG ⊢
  intro w hw
  let v := φ.toEquiv.symm ⟨w, hw⟩
  obtain ⟨e, he, hve⟩ := hG v.1 v.2
  refine ⟨Hypergraph.mapSet φ.toEquiv e, φ.map_edgeSet ▸ Set.mem_image_of_mem _ he, ?_⟩
  have hmem : (φ.toEquiv v : V₂) ∈ Hypergraph.mapSet φ.toEquiv e :=
    (Hypergraph.val_mem_mapSet_iff φ.toEquiv v).mpr hve
  have hvw : (φ.toEquiv v : V₂) = w := congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨w, hw⟩)
  exact hvw ▸ hmem

private def partiteTransportToUniv {ι α β : Type*} (H : PartiteHypergraph ι α)
    (e : V(H.toHypergraph) ≃ β) : PartiteHypergraph ι β where
  toHypergraph := H.toHypergraph.transportToUniv e
  part i := e '' (Subtype.val ⁻¹' H.part i : Set V(H.toHypergraph))
  pairwiseDisjoint i j hij := by
    rw [Function.onFun, Set.disjoint_left]
    rintro b ⟨v, hv, rfl⟩ ⟨w, hw, hvw⟩
    exact Set.disjoint_left.mp (H.pairwiseDisjoint hij) hv (e.injective hvw ▸ hw)
  iUnion_part := by
    rw [Hypergraph.transportToUniv_vertexSet]
    ext b
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage, Set.mem_univ, iff_true]
    exact ⟨H.partOf (e.symm b).2, e.symm b, H.partOf_mem (e.symm b).2, e.apply_symm_apply b⟩
  edge_unique_mem := by
    rw [Hypergraph.transportToUniv_edgeSet]
    rintro _ ⟨f, hf, rfl⟩ i
    let v : V(H.toHypergraph) := ⟨H.edgeVert hf i, H.edgeVert_mem_vertexSet hf i⟩
    refine ⟨e v, ⟨⟨v, H.edgeVert_mem_edge hf i, rfl⟩, ⟨v, H.edgeVert_mem_part hf i, rfl⟩⟩, ?_⟩
    rintro b ⟨⟨w, hw, rfl⟩, ⟨u, hu, huw⟩⟩
    have hweq : w.1 = H.edgeVert hf i :=
      (H.edgeVert_eq_of_mem hf hw (e.injective huw.symm ▸ hu)).symm
    exact congrArg e (Subtype.ext hweq)

private def partiteTransportToUnivIso {ι α β : Type*} (H : PartiteHypergraph ι α)
    (e : V(H.toHypergraph) ≃ β) : H.PartiteIso (partiteTransportToUniv H e) where
  toIso := H.toHypergraph.transportToUnivIso e
  mem_part_iff i v := by
    have hval : ((H.toHypergraph.transportToUnivIso e).toEquiv v : β) = e v := rfl
    change (v : α) ∈ H.part i ↔
      ((H.toHypergraph.transportToUnivIso e).toEquiv v : β) ∈
        e '' (Subtype.val ⁻¹' H.part i : Set V(H.toHypergraph))
    rw [hval, e.injective.mem_set_image]
    rfl

/-- Packages `planeDirHypergraph P dirs` and `planeDirPart P dirs` as a prescribed-partition
`Fin k`-partite hypergraph whenever `dirs` is injective. -/
def planeDirPartiteHypergraph {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs) :
    PartiteHypergraph (Fin k) (AffineSubspace ℝ (Fin 2 → ℝ)) where
  toHypergraph := planeDirHypergraph P dirs
  part := planeDirPart P dirs
  pairwiseDisjoint := pairwise_disjoint_planeDirPart P h_inj
  iUnion_part := iUnion_planeDirPart P dirs
  edge_unique_mem := by
    rw [planeDirHypergraph_edgeSet]
    rintro _ ⟨p, hp, rfl⟩ i
    refine ⟨AffineSubspace.mk' p (dirs i),
      ⟨(mem_planeDirEdge_iff dirs p _).mpr ⟨i, rfl⟩,
        (mem_planeDirPart_iff P dirs i _).mpr ⟨p, hp, rfl⟩⟩, ?_⟩
    rintro L ⟨hLe, hLp⟩
    obtain ⟨j, rfl⟩ := (mem_planeDirEdge_iff dirs p L).mp hLe
    obtain ⟨q, -, hLq⟩ := (mem_planeDirPart_iff P dirs i _).mp hLp
    rw [h_inj ((mk'_eq_mk'_iff p q (dirs j) (dirs i)).mp hLq).1]

@[simp] theorem planeDirPartiteHypergraph_toHypergraph {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs) :
    (planeDirPartiteHypergraph P h_inj).toHypergraph = planeDirHypergraph P dirs := rfl

@[simp] theorem planeDirPartiteHypergraph_part {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs) (i : Fin k) :
    (planeDirPartiteHypergraph P h_inj).part i = planeDirPart P dirs i := rfl

theorem planeDirPartiteHypergraph_mem_vertexSet_iff {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs)
    {L : AffineSubspace ℝ (Fin 2 → ℝ)} :
    L ∈ V((planeDirPartiteHypergraph P h_inj).toHypergraph) ↔
      ∃ p ∈ P, ∃ i : Fin k, L = AffineSubspace.mk' p (dirs i) := by
  simp [planeDirHypergraph_vertexSet, mem_planeDirEdge_iff]

theorem planeDirPartiteHypergraph_mem_edgeSet_iff {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs)
    {e : Set (AffineSubspace ℝ (Fin 2 → ℝ))} :
    e ∈ E((planeDirPartiteHypergraph P h_inj).toHypergraph) ↔
      ∃ p ∈ P, planeDirEdge dirs p = e := by
  simp [planeDirHypergraph_edgeSet]

/-- `planeDirPartiteHypergraph P h_inj` has a finite vertex set. -/
theorem planeDirPartiteHypergraph_finite_vertexSet {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs) :
    V((planeDirPartiteHypergraph P h_inj).toHypergraph).Finite := by
  rw [planeDirPartiteHypergraph_toHypergraph, planeDirHypergraph_vertexSet]
  refine P.finite_toSet.biUnion fun p _ ↦ ?_
  rw [planeDirEdge_def]
  exact Set.finite_range _

/-- `planeDirPartiteHypergraph P h_inj` has no isolated vertices. -/
theorem planeDirPartiteHypergraph_noIsolatedVertices {k : ℕ} (P : Finset (Fin 2 → ℝ))
    {dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)} (h_inj : Function.Injective dirs) :
    HasNoIsolatedVertices (planeDirPartiteHypergraph P h_inj).toHypergraph := by
  rw [hasNoIsolatedVertices_def]
  intro L hL
  obtain ⟨p, hp, i, rfl⟩ := (planeDirPartiteHypergraph_mem_vertexSet_iff P h_inj).mp hL
  exact ⟨planeDirEdge dirs p,
    (planeDirPartiteHypergraph_mem_edgeSet_iff P h_inj).mpr ⟨p, hp, rfl⟩,
    (mem_planeDirEdge_iff dirs p _).mpr ⟨i, rfl⟩⟩

/-- A `Fin k`-partite hypergraph `H` is *planar `k`-directions representable* if there exist `k`
pairwise distinct `1`-dimensional line directions in `ℝ^2` and a finite point set `P` such that
`H` is part-preservingly isomorphic to `planeDirPartiteHypergraph P h_inj`. -/
def IsPlaneDirRepresentable (k : ℕ) {V : Type*} (H : PartiteHypergraph (Fin k) V) : Prop :=
  ∃ (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) (h_inj : Function.Injective dirs),
    (∀ i, Module.finrank ℝ (dirs i) = 1) ∧
      ∃ P : Finset (Fin 2 → ℝ), Nonempty (H.PartiteIso (planeDirPartiteHypergraph P h_inj))

lemma isPlaneDirRepresentable_def (k : ℕ) {V : Type*} (H : PartiteHypergraph (Fin k) V) :
    IsPlaneDirRepresentable k H ↔
      ∃ (dirs : Fin k → Submodule ℝ (Fin 2 → ℝ)) (h_inj : Function.Injective dirs),
        (∀ i, Module.finrank ℝ (dirs i) = 1) ∧
          ∃ P : Finset (Fin 2 → ℝ),
            Nonempty (H.PartiteIso (planeDirPartiteHypergraph P h_inj)) := Iff.rfl

/-- Planar `k`-directions representability is invariant under part-preserving isomorphism. -/
theorem PartiteHypergraph.PartiteIso.isPlaneDirRepresentable_iff {k : ℕ} {V₁ V₂ : Type*}
    {H₁ : PartiteHypergraph (Fin k) V₁} {H₂ : PartiteHypergraph (Fin k) V₂}
    (φ : H₁.PartiteIso H₂) : IsPlaneDirRepresentable k H₁ ↔ IsPlaneDirRepresentable k H₂ := by
  refine ⟨fun ⟨dirs, h_inj, hdim, P, ⟨ψ⟩⟩ ↦ ⟨dirs, h_inj, hdim, P, ⟨φ.symm.trans ψ⟩⟩,
    fun ⟨dirs, h_inj, hdim, P, ⟨ψ⟩⟩ ↦ ⟨dirs, h_inj, hdim, P, ⟨φ.trans ψ⟩⟩⟩

end PartitePlaneWrapper

section PointLineAndProjectionBridge

/-- Packages `coordLineHypergraph P` and `coordLinePart P` as a prescribed-partition `Fin d`-partite
hypergraph. -/
def coordLinePartiteHypergraph {d : ℕ} (P : Finset (Fin d → ℝ)) :
    PartiteHypergraph (Fin d) (AffineSubspace ℝ (Fin d → ℝ)) where
  toHypergraph := coordLineHypergraph P
  part := coordLinePart P
  pairwiseDisjoint i j hij := by
    rw [Function.onFun, Set.disjoint_left]
    rintro L hLi hLj
    obtain ⟨p, -, rfl⟩ := (mem_coordLinePart_iff P i L).mp hLi
    obtain ⟨q, -, hLq⟩ := (mem_coordLinePart_iff P j _).mp hLj
    exact hij (coordLineDir_injective d ((mk'_eq_mk'_iff p q _ _).mp hLq).1)
  iUnion_part := by
    ext L
    simp only [Set.mem_iUnion, mem_coordLinePart_iff, coordLineHypergraph_vertexSet,
      Set.mem_iUnion, Finset.mem_coe, mem_coordLineEdge_iff]
    exact ⟨fun ⟨i, p, hp, hL⟩ ↦ ⟨p, hp, i, hL⟩, fun ⟨p, hp, i, hL⟩ ↦ ⟨i, p, hp, hL⟩⟩
  edge_unique_mem := by
    rw [coordLineHypergraph_edgeSet]
    rintro _ ⟨p, hp, rfl⟩ i
    refine ⟨AffineSubspace.mk' p (coordLineDir d i),
      ⟨(mem_coordLineEdge_iff p _).mpr ⟨i, rfl⟩,
        (mem_coordLinePart_iff P i _).mpr ⟨p, hp, rfl⟩⟩, ?_⟩
    rintro L ⟨hLe, hLp⟩
    obtain ⟨j, rfl⟩ := (mem_coordLineEdge_iff p L).mp hLe
    obtain ⟨q, -, hLq⟩ := (mem_coordLinePart_iff P i _).mp hLp
    rw [coordLineDir_injective d ((mk'_eq_mk'_iff p q _ _).mp hLq).1]

@[simp] theorem coordLinePartiteHypergraph_toHypergraph {d : ℕ} (P : Finset (Fin d → ℝ)) :
    (coordLinePartiteHypergraph P).toHypergraph = coordLineHypergraph P := rfl

@[simp] theorem coordLinePartiteHypergraph_part {d : ℕ} (P : Finset (Fin d → ℝ)) (i : Fin d) :
    (coordLinePartiteHypergraph P).part i = coordLinePart P i := rfl

/-- The direction submodule of `axisAlignedSubspace {i} p` equals `coordLineDir d i`. -/
theorem direction_axisAlignedSubspace_singleton {d : ℕ} (i : Fin d) (p : Fin d → ℝ) :
    (axisAlignedSubspace {i} p).direction = coordLineDir d i := by
  ext v
  rw [mem_direction_axisAlignedSubspace_iff, ← sub_zero v, sub_mem_coordLineDir_iff]
  simp [Finset.mem_singleton]

/-- The affine line `AffineSubspace.mk' p (coordLineDir d i)` equals
`axisAlignedSubspace {i} p`. -/
theorem mk'_coordLineDir_eq_axisAlignedSubspace {d : ℕ} (i : Fin d) (p : Fin d → ℝ) :
    AffineSubspace.mk' p (coordLineDir d i) = axisAlignedSubspace {i} p := by
  ext q
  rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_mem_coordLineDir_iff, mem_axisAlignedSubspace_iff]
  simp [Finset.mem_singleton]

/-- `coordLineEdge p` and `pointSubspaceEdge d 1 p` coincide as sets of affine lines in `ℝ^d`. -/
theorem coordLineEdge_eq_pointSubspaceEdge {d : ℕ} (p : Fin d → ℝ) :
    coordLineEdge p = pointSubspaceEdge d 1 p := by
  ext L
  rw [mem_coordLineEdge_iff, mem_pointSubspaceEdge_iff]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨coordSubsetOneEquiv d i, ?_⟩
    rw [coordSubsetOneEquiv_apply, mk'_coordLineDir_eq_axisAlignedSubspace]
  · rintro ⟨I, rfl⟩
    refine ⟨(coordSubsetOneEquiv d).symm I, ?_⟩
    have hI : I.1 = {(coordSubsetOneEquiv d).symm I} :=
      congrArg Subtype.val ((coordSubsetOneEquiv d).apply_symm_apply I).symm
    rw [mk'_coordLineDir_eq_axisAlignedSubspace, hI]

/-- `pointLineHypergraph d P` is identical to `coordLinePartiteHypergraph P`. -/
theorem pointLineHypergraph_eq_coordLinePartiteHypergraph (d : ℕ) (P : Finset (Fin d → ℝ)) :
    pointLineHypergraph d P = coordLinePartiteHypergraph P := by
  ext x
  · simp only [pointLineHypergraph_mem_vertexSet_iff, coordLinePartiteHypergraph_toHypergraph,
      coordLineHypergraph_vertexSet, Set.mem_iUnion, Finset.mem_coe, mem_coordLineEdge_iff]
    constructor
    · rintro ⟨i, p, hp, hL⟩
      exact ⟨p, hp, i, hL.trans (mk'_coordLineDir_eq_axisAlignedSubspace i p).symm⟩
    · rintro ⟨p, hp, i, hL⟩
      exact ⟨i, p, hp, hL.trans (mk'_coordLineDir_eq_axisAlignedSubspace i p)⟩
  · simp only [pointLineHypergraph_mem_edgeSet_iff, coordLinePartiteHypergraph_toHypergraph,
      coordLineHypergraph_edgeSet, Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, coordLineEdge_eq_pointSubspaceEdge p⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, coordLineEdge_eq_pointSubspaceEdge p⟩
  · simp only [pointLineHypergraph_mem_part_iff, coordLinePartiteHypergraph_part,
      mem_coordLinePart_iff]
    exact exists_congr fun p ↦ and_congr_right fun _ ↦
      by rw [mk'_coordLineDir_eq_axisAlignedSubspace]

/-- `pointLineHypergraph d P` admits a canonical part-preserving isomorphism to
`coordLinePartiteHypergraph P`. -/
theorem pointLineHypergraph_partiteIso_coordLine (d : ℕ) (P : Finset (Fin d → ℝ)) :
    Nonempty ((pointLineHypergraph d P).PartiteIso (coordLinePartiteHypergraph P)) := by
  rw [pointLineHypergraph_eq_coordLinePartiteHypergraph]
  exact ⟨PartiteHypergraph.PartiteIso.refl _⟩

/-- **Random planar projection theorem for `(d, 1)`-hypergraphs (almost-sure form).** If `H` is
line-representable in `ℝ^d`, then there is a finite representation `P ⊆ ℝ^d` such that under
`unitCubeMatrixMeasure d`, almost every matrix `M ∈ [0, 1]^{2 × d}` acts injectively on `P` and
induces a part-preserving isomorphism from `H` to `planeDirPartiteHypergraph (P.image M.mulVec)`
with `d` distinct `1`-dimensional directions. -/
theorem exists_ae_planeDirPartiteIso_of_isLineRepresentable {d : ℕ} {V : Type*}
    {H : PartiteHypergraph (Fin d) V} (h : IsLineRepresentable d H) :
    ∃ P : Finset (Fin d → ℝ), Nonempty (H.PartiteIso (pointLineHypergraph d P)) ∧
      ∀ᵐ M ∂unitCubeMatrixMeasure d,
        (∀ (a : Fin 2) (b : Fin d), M a b ∈ Set.Icc (0 : ℝ) 1) ∧
          Set.InjOn M.mulVec (P : Set (Fin d → ℝ)) ∧ (P.image M.mulVec).card = P.card ∧
          ∃ h_inj : Function.Injective (fun i : Fin d ↦ dirOfVec (M.mulVec (Pi.single i 1))),
            (∀ i : Fin d, Module.finrank ℝ (dirOfVec (M.mulVec (Pi.single i 1))) = 1) ∧
            Nonempty (H.PartiteIso (planeDirPartiteHypergraph (P.image M.mulVec) h_inj)) := by
  obtain ⟨P, ⟨φ₀⟩⟩ := (isLineRepresentable_def d H).mp h
  refine ⟨P, ⟨φ₀⟩, ?_⟩
  obtain ⟨φ₁⟩ := pointLineHypergraph_partiteIso_coordLine d P
  let φ01 : H.PartiteIso (coordLinePartiteHypergraph P) := φ₀.trans φ₁
  filter_upwards [unitCubeMatrixMeasure_ae_plane_representation P] with M hM
  obtain ⟨hcube, hinjP, hcard, hne, hdir_inj, -, ⟨ψ, hpart⟩⟩ := hM
  refine ⟨hcube, hinjP, hcard, hdir_inj, fun i ↦ finrank_dirOfVec (hne i), ?_⟩
  exact ⟨φ01.trans (partiteIsoOfMapSet ψ hpart)⟩

/-- Every line-representable `Fin d`-partite hypergraph is representable on the plane using `d`
distinct line directions. -/
theorem isPlaneDirRepresentable_of_isLineRepresentable {d : ℕ} {V : Type*}
    {H : PartiteHypergraph (Fin d) V} (h : IsLineRepresentable d H) :
    IsPlaneDirRepresentable d H := by
  obtain ⟨P, -, hae⟩ := exists_ae_planeDirPartiteIso_of_isLineRepresentable h
  have : MeasureTheory.IsProbabilityMeasure (unitCubeMatrixMeasure d) :=
    isProbabilityMeasure_unitCubeMatrixMeasure d
  obtain ⟨M, -, -, -, h_inj, hdim, ⟨φ⟩⟩ := hae.exists
  exact ⟨fun i ↦ dirOfVec (M.mulVec (Pi.single i 1)), h_inj, hdim, P.image M.mulVec, ⟨φ⟩⟩

end PointLineAndProjectionBridge

section ThreeDirectionsCounterexample

/-- The three direction vectors `(1, 0)`, `(0, 1)`, `(1, 1)` for the `3`-directions converse
counterexample. -/
def fig6Vecs : Fin 3 → Fin 2 → ℝ
  | 0 => ![1, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 1]

/-- The three `1`-dimensional line directions generated by `fig6Vecs`. -/
def fig6Dirs : Fin 3 → Submodule ℝ (Fin 2 → ℝ) := fun i ↦ dirOfVec (fig6Vecs i)

/-- Every direction vector in `fig6Vecs` is nonzero. -/
theorem fig6Vecs_ne_zero (i : Fin 3) : fig6Vecs i ≠ 0 := fun h ↦ by
  have h01 : (fig6Vecs i 0, fig6Vecs i 1) = (0, 0) := Prod.ext (congr_fun h 0) (congr_fun h 1)
  fin_cases i <;> norm_num [fig6Vecs] at h01

/-- The three directions in `fig6Dirs` are pairwise distinct. -/
theorem fig6Dirs_injective : Function.Injective fig6Dirs := fun i j hij ↦ by
  rw [fig6Dirs, fig6Dirs, dirOfVec_eq_iff (fig6Vecs_ne_zero i) (fig6Vecs_ne_zero j)] at hij
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [fig6Vecs] at hij)

/-- The `3`-point planar witness `{(0, 0), (1, 0), (1, 1)}` generating a non-separable
`3`-directions hypergraph. -/
noncomputable def fig6Points : Finset (Fin 2 → ℝ) := {![0, 0], ![1, 0], ![1, 1]}

/-- The `Fin 3`-partite planar `3`-directions hypergraph on `fig6Points` and `fig6Dirs`. -/
noncomputable def fig6PartiteHypergraph :
    PartiteHypergraph (Fin 3) (AffineSubspace ℝ (Fin 2 → ℝ)) :=
  planeDirPartiteHypergraph fig6Points fig6Dirs_injective

private lemma fig6_adj {p : Fin 2 → ℝ} (hp : p ∈ fig6Points) {L₁ L₂ : AffineSubspace ℝ (Fin 2 → ℝ)}
    (h1 : L₁ ∈ planeDirEdge fig6Dirs p) (h2 : L₂ ∈ planeDirEdge fig6Dirs p) :
    fig6PartiteHypergraph.toHypergraph.Adj L₁ L₂ :=
  ⟨planeDirEdge fig6Dirs p,
    (planeDirPartiteHypergraph_mem_edgeSet_iff fig6Points fig6Dirs_injective).mpr ⟨p, hp, rfl⟩,
    h1, h2⟩

/-- `fig6PartiteHypergraph` is not line vertex-separable (`x = 0` and `x = 1` in part `1` are
connected by paths avoiding part `0` and avoiding part `2`). -/
theorem fig6PartiteHypergraph_not_isLineVertexSeparable :
    ¬ fig6PartiteHypergraph.IsLineVertexSeparable := by
  intro hsep
  let p00 : Fin 2 → ℝ := ![0, 0]
  let p10 : Fin 2 → ℝ := ![1, 0]
  let p11 : Fin 2 → ℝ := ![1, 1]
  have hp00 : p00 ∈ fig6Points := by simp [fig6Points, p00]
  have hp10 : p10 ∈ fig6Points := by simp [fig6Points, p10]
  have hp11 : p11 ∈ fig6Points := by simp [fig6Points, p11]
  let v0 := AffineSubspace.mk' p00 (fig6Dirs 1)
  let v1 := AffineSubspace.mk' p10 (fig6Dirs 1)
  let h0 := AffineSubspace.mk' p00 (fig6Dirs 0)
  let d0 := AffineSubspace.mk' p00 (fig6Dirs 2)
  have hv0_part : v0 ∈ fig6PartiteHypergraph.part 1 :=
    (mem_planeDirPart_iff fig6Points fig6Dirs 1 v0).mpr ⟨p00, hp00, rfl⟩
  have hv1_part : v1 ∈ fig6PartiteHypergraph.part 1 :=
    (mem_planeDirPart_iff fig6Points fig6Dirs 1 v1).mpr ⟨p10, hp10, rfl⟩
  have hh0_part : h0 ∈ fig6PartiteHypergraph.part 0 :=
    (mem_planeDirPart_iff fig6Points fig6Dirs 0 h0).mpr ⟨p00, hp00, rfl⟩
  have hd0_part : d0 ∈ fig6PartiteHypergraph.part 2 :=
    (mem_planeDirPart_iff fig6Points fig6Dirs 2 d0).mpr ⟨p00, hp00, rfl⟩
  have hv_ne : v0 ≠ v1 := by
    intro heq
    have hmem : p10 - p00 ∈ dirOfVec (fig6Vecs 1) :=
      ((mk'_eq_mk'_iff p00 p10 (fig6Dirs 1) (fig6Dirs 1)).mp heq).2
    rw [sub_mem_dirOfVec_iff (fig6Vecs_ne_zero 1)] at hmem
    norm_num [p00, p10, fig6Vecs] at hmem
  have hh0_eq : h0 = AffineSubspace.mk' p10 (fig6Dirs 0) := by
    refine (mk'_eq_mk'_iff p00 p10 (fig6Dirs 0) (fig6Dirs 0)).mpr ⟨rfl, ?_⟩
    rw [fig6Dirs, sub_mem_dirOfVec_iff (fig6Vecs_ne_zero 0)]
    norm_num [p00, p10, fig6Vecs]
  have hv1_eq : v1 = AffineSubspace.mk' p11 (fig6Dirs 1) := by
    refine (mk'_eq_mk'_iff p10 p11 (fig6Dirs 1) (fig6Dirs 1)).mpr ⟨rfl, ?_⟩
    rw [fig6Dirs, sub_mem_dirOfVec_iff (fig6Vecs_ne_zero 1)]
    norm_num [p10, p11, fig6Vecs]
  have hd0_eq : d0 = AffineSubspace.mk' p11 (fig6Dirs 2) := by
    refine (mk'_eq_mk'_iff p00 p11 (fig6Dirs 2) (fig6Dirs 2)).mpr ⟨rfl, ?_⟩
    rw [fig6Dirs, sub_mem_dirOfVec_iff (fig6Vecs_ne_zero 2)]
    norm_num [p00, p11, fig6Vecs]
  have hv0V : v0 ∈ V(fig6PartiteHypergraph.toHypergraph) :=
    fig6PartiteHypergraph.part_subset_vertexSet 1 hv0_part
  have hv1V : v1 ∈ V(fig6PartiteHypergraph.toHypergraph) :=
    fig6PartiteHypergraph.part_subset_vertexSet 1 hv1_part
  obtain ⟨j, hj1, hj⟩ :=
    (PartiteHypergraph.isLineVertexSeparable_def fig6PartiteHypergraph).mp hsep 1 v0 v1
      hv0_part hv1_part hv_ne
  fin_cases j
  · have hadj1 := fig6_adj hp00 ((mem_planeDirEdge_iff fig6Dirs p00 _).mpr ⟨1, rfl⟩)
      ((mem_planeDirEdge_iff fig6Dirs p00 _).mpr ⟨2, rfl⟩)
    have hadj2 := fig6_adj hp11 ((mem_planeDirEdge_iff fig6Dirs p11 _).mpr ⟨2, hd0_eq⟩)
      ((mem_planeDirEdge_iff fig6Dirs p11 _).mpr ⟨1, hv1_eq⟩)
    obtain ⟨w, hwL, hw0⟩ := hj [v0, d0, v1] ⟨List.cons_ne_nil _ _, rfl, rfl, hv0V, hv1V,
      List.IsChain.cons_cons hadj1 (List.IsChain.cons_cons hadj2 (List.IsChain.singleton v1))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL
    rcases hwL with rfl | rfl | rfl
    · exact Set.disjoint_left.mp (fig6PartiteHypergraph.pairwiseDisjoint (by decide)) hv0_part hw0
    · exact Set.disjoint_left.mp (fig6PartiteHypergraph.pairwiseDisjoint (by decide)) hd0_part hw0
    · exact Set.disjoint_left.mp (fig6PartiteHypergraph.pairwiseDisjoint (by decide)) hv1_part hw0
  · exact hj1 rfl
  · have hadj1 := fig6_adj hp00 ((mem_planeDirEdge_iff fig6Dirs p00 _).mpr ⟨1, rfl⟩)
      ((mem_planeDirEdge_iff fig6Dirs p00 _).mpr ⟨0, rfl⟩)
    have hadj2 := fig6_adj hp10 ((mem_planeDirEdge_iff fig6Dirs p10 _).mpr ⟨0, hh0_eq⟩)
      ((mem_planeDirEdge_iff fig6Dirs p10 _).mpr ⟨1, rfl⟩)
    obtain ⟨w, hwL, hw2⟩ := hj [v0, h0, v1] ⟨List.cons_ne_nil _ _, rfl, rfl, hv0V, hv1V,
      List.IsChain.cons_cons hadj1 (List.IsChain.cons_cons hadj2 (List.IsChain.singleton v1))⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwL
    rcases hwL with rfl | rfl | rfl
    · exact Set.disjoint_left.mp (fig6PartiteHypergraph.pairwiseDisjoint (by decide)) hv0_part hw2
    · exact Set.disjoint_left.mp (fig6PartiteHypergraph.pairwiseDisjoint (by decide)) hh0_part hw2
    · exact Set.disjoint_left.mp (fig6PartiteHypergraph.pairwiseDisjoint (by decide)) hv1_part hw2

/-- **Converse counterexample (`3` planar directions vs. `3`D axis-parallel lines).** There exists
a finite `3`-partite hypergraph without isolated vertices that is representable on the plane with
`3` directions, yet is not line vertex-separable, not line-representable in `ℝ^3`, and not
`(3, 1)`-representable under any part relabeling. -/
theorem exists_isPlaneDirRepresentable_and_not_isLineRepresentable_three :
    ∃ (V : Type) (_ : Fintype V) (H : PartiteHypergraph (Fin 3) V),
      HasNoIsolatedVertices H.toHypergraph ∧ IsPlaneDirRepresentable 3 H ∧
        ¬ H.IsLineVertexSeparable ∧ ¬ IsLineRepresentable 3 H ∧ ¬ IsRepresentable 3 1 H := by
  have hfin : V(fig6PartiteHypergraph.toHypergraph).Finite :=
    planeDirPartiteHypergraph_finite_vertexSet fig6Points fig6Dirs_injective
  have hnoIso0 : HasNoIsolatedVertices fig6PartiteHypergraph.toHypergraph :=
    planeDirPartiteHypergraph_noIsolatedVertices fig6Points fig6Dirs_injective
  have hplane0 : IsPlaneDirRepresentable 3 fig6PartiteHypergraph :=
    ⟨fig6Dirs, fig6Dirs_injective, fun i ↦ finrank_dirOfVec (fig6Vecs_ne_zero i), fig6Points,
      ⟨PartiteHypergraph.PartiteIso.refl _⟩⟩
  let V := V(fig6PartiteHypergraph.toHypergraph)
  let H := partiteTransportToUniv fig6PartiteHypergraph (Equiv.refl V)
  let φ : fig6PartiteHypergraph.PartiteIso H :=
    partiteTransportToUnivIso fig6PartiteHypergraph (Equiv.refl V)
  have hnoIso : HasNoIsolatedVertices H.toHypergraph :=
    hasNoIsolatedVertices_of_iso φ.toIso hnoIso0
  have hnotSep : ¬ H.IsLineVertexSeparable :=
    fun h ↦ fig6PartiteHypergraph_not_isLineVertexSeparable (φ.isLineVertexSeparable_iff.mpr h)
  have hfinH : V(H.toHypergraph).Finite := by
    change V(fig6PartiteHypergraph.toHypergraph.transportToUniv (Equiv.refl V)).Finite
    rw [Hypergraph.transportToUniv_vertexSet]
    exact @Set.finite_univ V hfin.to_subtype
  have hnotLine : ¬ IsLineRepresentable 3 H := by
    rw [isLineRepresentable_iff H hfinH hnoIso]
    exact hnotSep
  refine ⟨V, @Fintype.ofFinite V hfin.to_subtype, H, hnoIso,
    φ.isPlaneDirRepresentable_iff.mp hplane0, hnotSep, hnotLine, ?_⟩
  rwa [← isLineRepresentable_iff_isRepresentable H]

end ThreeDirectionsCounterexample

section DirectionSensitivityPartite

/-- The `4`-point, `6`-directions witness hypergraph on `k4GoodPoints` and `k4GoodDirs` is
planar `6`-directions representable. -/
theorem isPlaneDirRepresentable_k4Good :
    IsPlaneDirRepresentable 6 (planeDirPartiteHypergraph k4GoodPoints k4GoodDirs_injective) :=
  ⟨k4GoodDirs, k4GoodDirs_injective, fun i ↦ finrank_dirOfVec (k4GoodVecs_ne_zero i),
    k4GoodPoints, ⟨PartiteHypergraph.PartiteIso.refl _⟩⟩

private theorem mapSet_part_of_relabel_partiteIso {ι V₁ V₂ : Type*}
    {H₁ : PartiteHypergraph ι V₁} {H₂ : PartiteHypergraph ι V₂} {σ : Equiv.Perm ι}
    (φ : (H₁.relabel σ).PartiteIso H₂) (i : ι) :
    Hypergraph.mapSet φ.toIso.toEquiv (H₁.part i) = H₂.part (σ i) := by
  ext w
  rw [Hypergraph.mem_mapSet_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hv' : (v : V₁) ∈ (H₁.relabel σ).part (σ i) := by
      rw [PartiteHypergraph.relabel_part, Equiv.symm_apply_apply]; exact hv
    exact (φ.mem_part_iff (σ i) v).mp hv'
  · intro hw
    let w' : V(H₂.toHypergraph) := ⟨w, H₂.part_subset_vertexSet (σ i) hw⟩
    let v := φ.toIso.toEquiv.symm w'
    have hvw : (φ.toIso.toEquiv v : V₂) = w :=
      congrArg Subtype.val (φ.toIso.toEquiv.apply_symm_apply w')
    have hv : (v : V₁) ∈ H₁.part i := by
      have hv' := (φ.mem_part_iff (σ i) v).mpr (hvw.symm ▸ hw)
      rwa [PartiteHypergraph.relabel_part, Equiv.symm_apply_apply] at hv'
    exact ⟨v, hv, hvw⟩

/-- **Direction sensitivity in the `PartiteHypergraph` formulation.** Under any permutation
`σ : Equiv.Perm (Fin 6)` of the `6` direction parts and any finite point set
`P' : Finset (Fin 2 → ℝ)`,
`(planeDirPartiteHypergraph k4GoodPoints k4GoodDirs_injective).relabel σ` is not
part-preservingly isomorphic to `planeDirPartiteHypergraph P' k4BadDirs_injective`. -/
theorem not_isPlaneDirRepresentable_k4BadDirs :
    ¬ ∃ (P' : Finset (Fin 2 → ℝ)) (σ : Equiv.Perm (Fin 6)),
      Nonempty (((planeDirPartiteHypergraph k4GoodPoints k4GoodDirs_injective).relabel
        σ).PartiteIso (planeDirPartiteHypergraph P' k4BadDirs_injective)) := by
  rintro ⟨P', σ, ⟨φ⟩⟩
  exact not_exists_partite_iso_k4BadDirs
    ⟨P', σ, φ.toIso, fun i ↦ mapSet_part_of_relabel_partiteIso φ i⟩

/-- Equivalent right-relabeled form of `not_isPlaneDirRepresentable_k4BadDirs`: for no
`P' : Finset (Fin 2 → ℝ)` and `σ : Equiv.Perm (Fin 6)` is
`planeDirPartiteHypergraph k4GoodPoints k4GoodDirs_injective` part-preservingly isomorphic to
`(planeDirPartiteHypergraph P' k4BadDirs_injective).relabel σ`. -/
theorem not_exists_partiteIso_relabel_k4BadDirs :
    ¬ ∃ (P' : Finset (Fin 2 → ℝ)) (σ : Equiv.Perm (Fin 6)),
      Nonempty ((planeDirPartiteHypergraph k4GoodPoints k4GoodDirs_injective).PartiteIso
        ((planeDirPartiteHypergraph P' k4BadDirs_injective).relabel σ)) := by
  rintro ⟨P', σ, ⟨φ⟩⟩
  refine not_isPlaneDirRepresentable_k4BadDirs ⟨P', σ.symm, ⟨?_⟩⟩
  have hψ := φ.relabel σ.symm
  rwa [PartiteHypergraph.relabel_symm_relabel] at hψ

end DirectionSensitivityPartite

end Papers.arxiv_2111_13555
