module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe,
   "Constructing Families of Cospectral Regular Graphs", arXiv:2110.04985 (v1),
   https://arxiv.org/abs/2110.04985, DOI: https://doi.org/10.1017/s096354832000019x.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04985.FamilyConstruction

/-!
# Cubic Graph Predicates (`NUS3`, `NUS3C`) and Constructed `NUS3` Families

Formalizes the graph-level predicates and family equivalences of Section 4 of Haythorpe &
Newcombe (`arXiv:2110.04985v1`, L189–252), under standard Lean axioms:

* Connected cubic graphs (`IsConnectedCubic`), parity and minimum-order bounds
  (`even_card_of_isRegularOfDegree_three`, `four_le_card_of_isConnectedCubic`), and
  self-replaceable vertices/edges in distinct automorphism orbits (``, L190–191).
* Non-uniquely-determined-by-spectrum cubic graphs (`IsNUS3`, ``, L192), proved
  equivalent to admitting a non-isomorphic cospectral connected cubic mate
  (`isNUS3_iff_exists_cubic_mate`), plus replaceable-with-another-`NUS3` predicates.
* Cyclic-edge-connectivity-bounded `NUS3` cubic graphs (`IsNUS3C`, `λ_c(G) ≤ 3`, ``,
  L231) and constructed `NUS3` cubic graphs (`IsVertexConstructedNUS3`, `IsEdgeConstructedNUS3`,
  `IsConstructedNUS3`), proved equivalent to the two-sided `Fin m × Fin n` family constructions
  of Section 3 (`isVertexConstructedNUS3_iff_family`, `isEdgeConstructedNUS3_iff_family`) and
  proved to satisfy `IsConstructedNUS3 G → IsNUS3C G → IsNUS3 G`.

## Main declarations

* `IsConnectedCubic`, `even_card_of_isRegularOfDegree_three`, `four_le_card_of_isConnectedCubic`.
* `HasNonOrbitSelfReplaceableVertex`, `HasNonOrbitSelfReplaceableEdge`.
* `IsNUS3`, `isNUS3_iff_exists_cubic_mate`, `HasReplaceableVertexWithNUS3`,
  `HasReplaceableEdgeWithNUS3`.
* `IsNUS3C`, `IsVertexConstructedNUS3`, `isVertexConstructedNUS3_iff_family`,
  `IsEdgeConstructedNUS3`, `isEdgeConstructedNUS3_iff_family`, `IsConstructedNUS3`,
  `IsConstructedNUS3.isNUS3C`, `IsConstructedNUS3.isNUS3`.

## Source correspondence

Corresponds to `CospecpaperCambridge_revised3.tex` (`v1`),
Section 4 (L189–252):
* L190–210 & ``: `IsConnectedCubic`, `HasNonOrbitSelfReplaceableVertex`,
  `HasNonOrbitSelfReplaceableEdge`.
* L192, L213–229 & ``: `IsNUS3`, `isNUS3_iff_exists_cubic_mate`,
  `HasReplaceableVertexWithNUS3`, `HasReplaceableEdgeWithNUS3`.
* L231–252 & ``: `IsNUS3C`, `IsVertexConstructedNUS3`, `IsEdgeConstructedNUS3`,
  `IsConstructedNUS3`, `IsConstructedNUS3.isNUS3C`.

## Formalization Notes

None in Section 4.
-/

public section

namespace Papers.arxiv_2110_04985

open SimpleGraph

/-! ### 1. Connected Cubic Graphs, Orbits, `NUS3`, and `NUS3C` -/

section CubicPredicates

variable {V W : Type*}

/-- A finite simple graph `G` is **connected cubic** if it is connected and `3`-regular
(Section 2 L50 & Section 4 L190). -/
def IsConnectedCubic [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧ G.IsRegularOfDegree 3

/-- Definitional expansion of `IsConnectedCubic`. -/
theorem isConnectedCubic_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsConnectedCubic G = (G.Connected ∧ G.IsRegularOfDegree 3) := by
  delta IsConnectedCubic; rfl

/-- Characterization of `IsConnectedCubic`. -/
@[simp, grind =]
theorem isConnectedCubic_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsConnectedCubic G ↔ G.Connected ∧ G.IsRegularOfDegree 3 := Iff.rfl

/-- Connectedness projection of `IsConnectedCubic`. -/
theorem IsConnectedCubic.connected [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsConnectedCubic G) : G.Connected := h.1

/-- `3`-regularity projection of `IsConnectedCubic`. -/
theorem IsConnectedCubic.isRegularOfDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsConnectedCubic G) : G.IsRegularOfDegree 3 := h.2

/-- Isomorphism invariance of `IsConnectedCubic`. -/
theorem iso_isConnectedCubic_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    IsConnectedCubic G ↔ IsConnectedCubic H := by
  refine ⟨fun ⟨hc, hr⟩ ↦ ⟨e.connected_iff.mp hc, fun w ↦ ?_⟩,
    fun ⟨hc, hr⟩ ↦ ⟨e.connected_iff.mpr hc, fun v ↦ ?_⟩⟩
  · rw [← e.symm.degree_eq w, hr.degree_eq]
  · rw [← e.degree_eq v, hr.degree_eq]

/-- Every finite `3`-regular graph has even order (`2 ∣ |V|`, Handshaking Lemma). -/
theorem even_card_of_isRegularOfDegree_three [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsRegularOfDegree 3) : Even (Fintype.card V) := by
  have hsum : 3 * Fintype.card V = 2 * G.edgeFinset.card := by
    calc
      3 * Fintype.card V = ∑ _v : V, 3 := by simp [mul_comm]
      _ = ∑ v : V, G.degree v := Finset.sum_congr rfl fun v _ ↦ (hG.degree_eq v).symm
      _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
  exact even_iff_two_dvd.mpr ⟨G.edgeFinset.card - Fintype.card V, by omega⟩

/-- Every connected cubic graph has at least `4` vertices. -/
theorem four_le_card_of_isConnectedCubic [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : IsConnectedCubic G) : 4 ≤ Fintype.card V := by
  obtain ⟨v₀⟩ := hG.connected.nonempty
  have hlt : G.degree v₀ < Fintype.card V := G.degree_lt_card_verts v₀
  rw [hG.isRegularOfDegree.degree_eq v₀] at hlt
  omega

/-- A graph `G` contains **self-replaceable vertices in different orbits** (``, L191)
if there exist replaceable vertices `u, v` of `G` such that no automorphism of `G` maps `u`
to `v`. -/
def HasNonOrbitSelfReplaceableVertex [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ u v : V, AreReplaceableVertices G G u v ∧ ∀ φ : G ≃g G, φ u ≠ v

/-- Definitional expansion of `HasNonOrbitSelfReplaceableVertex`. -/
theorem hasNonOrbitSelfReplaceableVertex_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasNonOrbitSelfReplaceableVertex G =
      ∃ u v : V, AreReplaceableVertices G G u v ∧ ∀ φ : G ≃g G, φ u ≠ v := by
  delta HasNonOrbitSelfReplaceableVertex; rfl

/-- Characterization of `HasNonOrbitSelfReplaceableVertex`. -/
@[simp, grind =]
theorem hasNonOrbitSelfReplaceableVertex_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasNonOrbitSelfReplaceableVertex G ↔
      ∃ u v : V, AreReplaceableVertices G G u v ∧ ∀ φ : G ≃g G, φ u ≠ v := Iff.rfl

private lemma iso_hasNonOrbitSelfReplaceableVertex_imp [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ψ : G ≃g H)
    (h : HasNonOrbitSelfReplaceableVertex G) : HasNonOrbitSelfReplaceableVertex H := by
  obtain ⟨u, v, hg, hno⟩ := h
  obtain ⟨g, hg⟩ := (areReplaceableVertices_iff G G u v).mp hg
  refine ⟨ψ u, ψ v, (areReplaceableVertices_iff H H (ψ u) (ψ v)).mpr
    ⟨_, ((iso_areReplaceableVerticesWith ψ u).symm.trans hg).trans
      (iso_areReplaceableVerticesWith ψ v)⟩, fun φ hφ ↦ ?_⟩
  exact hno ((ψ.trans φ).trans ψ.symm) (by simp [hφ])

/-- Isomorphism invariance of `HasNonOrbitSelfReplaceableVertex`. -/
theorem iso_hasNonOrbitSelfReplaceableVertex_iff [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    HasNonOrbitSelfReplaceableVertex G ↔ HasNonOrbitSelfReplaceableVertex H :=
  ⟨iso_hasNonOrbitSelfReplaceableVertex_imp e, iso_hasNonOrbitSelfReplaceableVertex_imp e.symm⟩

/-- A graph `G` contains **self-replaceable edges in different orbits** (``, L191)
if there exist replaceable edges `e₁, e₂` of `G` such that no automorphism of `G` maps `e₁`
to `e₂`. -/
def HasNonOrbitSelfReplaceableEdge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ e₁ e₂ : Sym2 V, AreReplaceableEdges G G e₁ e₂ ∧ ∀ φ : G ≃g G, Sym2.map φ e₁ ≠ e₂

/-- Definitional expansion of `HasNonOrbitSelfReplaceableEdge`. -/
theorem hasNonOrbitSelfReplaceableEdge_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasNonOrbitSelfReplaceableEdge G =
      ∃ e₁ e₂ : Sym2 V, AreReplaceableEdges G G e₁ e₂ ∧ ∀ φ : G ≃g G, Sym2.map φ e₁ ≠ e₂ := by
  delta HasNonOrbitSelfReplaceableEdge; rfl

/-- Characterization of `HasNonOrbitSelfReplaceableEdge`. -/
@[simp, grind =]
theorem hasNonOrbitSelfReplaceableEdge_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasNonOrbitSelfReplaceableEdge G ↔
      ∃ e₁ e₂ : Sym2 V, AreReplaceableEdges G G e₁ e₂ ∧ ∀ φ : G ≃g G, Sym2.map φ e₁ ≠ e₂ :=
  Iff.rfl

private lemma iso_hasNonOrbitSelfReplaceableEdge_imp [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (ψ : G ≃g H)
    (h : HasNonOrbitSelfReplaceableEdge G) : HasNonOrbitSelfReplaceableEdge H := by
  obtain ⟨e₁, e₂, hg, hno⟩ := h
  obtain ⟨g, hg⟩ := (areReplaceableEdges_iff G G e₁ e₂).mp hg
  refine ⟨Sym2.map ψ e₁, Sym2.map ψ e₂,
    (areReplaceableEdges_iff H H (Sym2.map ψ e₁) (Sym2.map ψ e₂)).mpr
      ⟨_, ((iso_areReplaceableEdgesWith ψ hg.mem_edgeSet_left).symm.trans hg).trans
        (iso_areReplaceableEdgesWith ψ hg.mem_edgeSet_right)⟩, fun φ hφ ↦ ?_⟩
  refine hno ((ψ.trans φ).trans ψ.symm) ?_
  have hmap : Sym2.map ψ.symm (Sym2.map φ (Sym2.map ψ e₁)) =
      Sym2.map ψ.symm (Sym2.map ψ e₂) := congrArg (Sym2.map ψ.symm) hφ
  simpa [Sym2.map_map] using hmap

/-- Isomorphism invariance of `HasNonOrbitSelfReplaceableEdge`. -/
theorem iso_hasNonOrbitSelfReplaceableEdge_iff [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    HasNonOrbitSelfReplaceableEdge G ↔ HasNonOrbitSelfReplaceableEdge H :=
  ⟨iso_hasNonOrbitSelfReplaceableEdge_imp e, iso_hasNonOrbitSelfReplaceableEdge_imp e.symm⟩

/-- A connected cubic graph `G` is **NUS3** (``, L192) if it is not uniquely
determined by its adjacency spectrum (`¬ G.IsDeterminedBySpectrum`). -/
def IsNUS3 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsConnectedCubic G ∧ ¬ G.IsDeterminedBySpectrum

/-- Definitional expansion of `IsNUS3`. -/
theorem isNUS3_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNUS3 G = (IsConnectedCubic G ∧ ¬ G.IsDeterminedBySpectrum) := by
  delta IsNUS3; rfl

/-- Characterization of `IsNUS3`. -/
@[simp, grind =]
theorem isNUS3_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNUS3 G ↔ IsConnectedCubic G ∧ ¬ G.IsDeterminedBySpectrum := Iff.rfl

/-- Connected-cubic projection of `IsNUS3`. -/
theorem IsNUS3.isConnectedCubic [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsNUS3 G) : IsConnectedCubic G := h.1

/-- Non-spectral-determination projection of `IsNUS3`. -/
theorem IsNUS3.not_isDeterminedBySpectrum [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsNUS3 G) : ¬ G.IsDeterminedBySpectrum := h.2

/-- Isomorphism invariance of `IsNUS3`. -/
theorem iso_isNUS3_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : IsNUS3 G ↔ IsNUS3 H :=
  and_congr (iso_isConnectedCubic_iff e) e.isDeterminedBySpectrum_iff.not

/-- Equivalence between `IsNUS3 G` and admitting a non-isomorphic cospectral connected cubic mate
of the same order (``, L192: since degree regularity and connectedness of regular
graphs are spectrally determined, any cospectral mate of a connected cubic graph is automatically
connected and cubic). -/
theorem isNUS3_iff_exists_cubic_mate [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    IsNUS3 G ↔
      IsConnectedCubic G ∧
        ∃ (H : SimpleGraph (Fin (Fintype.card V))) (_ : DecidableRel H.Adj),
          IsConnectedCubic H ∧ G.AreCospectral H ∧ IsEmpty (G ≃g H) := by
  refine and_congr_right fun hG ↦ ⟨fun hnot ↦ ?_, fun ⟨H, hdec, _, hcos, hemp⟩ hDS ↦ by
    let _ := hdec
    exact (hDS.nonempty_iso hcos).elim hemp.false⟩
  rw [isDeterminedBySpectrum_def] at hnot
  push Not at hnot
  obtain ⟨m, H, hdec, hcos, hniso⟩ := hnot
  have hm : Fintype.card V = m := by simpa using hcos.card_eq
  subst hm
  refine ⟨H, hdec, ⟨hcos.connected hG.connected hG.isRegularOfDegree,
    hcos.isRegularOfDegree hG.isRegularOfDegree⟩, hcos, hniso⟩

/-- Any connected cubic graph cospectral to a non-isomorphic graph `H` is `NUS3`. -/
theorem IsConnectedCubic.isNUS3_of_areCospectral_of_isEmpty [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : IsConnectedCubic G)
    (hcos : G.AreCospectral H) (hniso : IsEmpty (G ≃g H)) : IsNUS3 G :=
  ⟨hG, fun hDS ↦ (hDS.nonempty_iso hcos).elim hniso.false⟩

/-- A `NUS3` graph contains **replaceable vertices with another `NUS3` cubic graph**
(``, L216) if it shares a replaceable vertex pair with a non-isomorphic `NUS3` graph. -/
def HasReplaceableVertexWithNUS3 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  IsNUS3 G ∧
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (u : V) (v : Fin m),
      IsNUS3 H ∧ IsEmpty (G ≃g H) ∧ AreReplaceableVertices G H u v

/-- Definitional expansion of `HasReplaceableVertexWithNUS3`. -/
theorem hasReplaceableVertexWithNUS3_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasReplaceableVertexWithNUS3 G =
      (IsNUS3 G ∧
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (u : V) (v : Fin m),
          IsNUS3 H ∧ IsEmpty (G ≃g H) ∧ AreReplaceableVertices G H u v) := by
  delta HasReplaceableVertexWithNUS3; rfl

/-- Characterization of `HasReplaceableVertexWithNUS3`. -/
@[simp, grind =]
theorem hasReplaceableVertexWithNUS3_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasReplaceableVertexWithNUS3 G ↔
      IsNUS3 G ∧
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj) (u : V) (v : Fin m),
          IsNUS3 H ∧ IsEmpty (G ≃g H) ∧ AreReplaceableVertices G H u v := Iff.rfl

/-- A `NUS3` graph contains **replaceable edges with another `NUS3` cubic graph**
(``, L216) if it shares a replaceable edge pair with a non-isomorphic `NUS3` graph. -/
def HasReplaceableEdgeWithNUS3 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  IsNUS3 G ∧
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj)
      (e₁ : Sym2 V) (e₂ : Sym2 (Fin m)),
        IsNUS3 H ∧ IsEmpty (G ≃g H) ∧ AreReplaceableEdges G H e₁ e₂

/-- Definitional expansion of `HasReplaceableEdgeWithNUS3`. -/
theorem hasReplaceableEdgeWithNUS3_def [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasReplaceableEdgeWithNUS3 G =
      (IsNUS3 G ∧
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj)
          (e₁ : Sym2 V) (e₂ : Sym2 (Fin m)),
            IsNUS3 H ∧ IsEmpty (G ≃g H) ∧ AreReplaceableEdges G H e₁ e₂) := by
  delta HasReplaceableEdgeWithNUS3; rfl

/-- Characterization of `HasReplaceableEdgeWithNUS3`. -/
@[simp, grind =]
theorem hasReplaceableEdgeWithNUS3_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    HasReplaceableEdgeWithNUS3 G ↔
      IsNUS3 G ∧
        ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (_ : DecidableRel H.Adj)
          (e₁ : Sym2 V) (e₂ : Sym2 (Fin m)),
            IsNUS3 H ∧ IsEmpty (G ≃g H) ∧ AreReplaceableEdges G H e₁ e₂ := Iff.rfl

/-- A connected cubic graph `G` is **NUS3C** (``, L231 & L236) if it is `NUS3` and has
cyclic edge connectivity at most `3`. -/
def IsNUS3C [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsNUS3 G ∧ G.cyclicEdgeConnectivity ≤ 3

/-- Definitional expansion of `IsNUS3C`. -/
theorem isNUS3C_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNUS3C G = (IsNUS3 G ∧ G.cyclicEdgeConnectivity ≤ 3) := by
  delta IsNUS3C; rfl

/-- Characterization of `IsNUS3C`. -/
@[simp, grind =]
theorem isNUS3C_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsNUS3C G ↔ IsNUS3 G ∧ G.cyclicEdgeConnectivity ≤ 3 := Iff.rfl

/-- `NUS3` projection of `IsNUS3C`. -/
theorem IsNUS3C.isNUS3 [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsNUS3C G) : IsNUS3 G := h.1

/-- Cyclic edge-connectivity bound projection of `IsNUS3C`. -/
theorem IsNUS3C.cyclicEdgeConnectivity_le_three [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsNUS3C G) : G.cyclicEdgeConnectivity ≤ 3 := h.2

/-- Isomorphism invariance of `IsNUS3C`. -/
theorem iso_isNUS3C_iff [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) : IsNUS3C G ↔ IsNUS3C H := by
  rw [isNUS3C_iff, isNUS3C_iff, iso_isNUS3_iff e, e.cyclicEdgeConnectivity_eq]

end CubicPredicates

/-! ### 2. Constructed `NUS3` Cubic Graphs (`C^*_N`) -/

section ConstructedNUS3

variable {V W : Type*}

/-- Canonical isomorphism `vertexComp G H u v f₁ ≃g vertexComp G H u v f₂` along `f₁ = f₂`. -/
def vertexCompCongrIso {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (u : V₁) (v : V₂) {f₁ f₂ : G.neighborSet u ≃ H.neighborSet v} (hf : f₁ = f₂) :
    vertexComp G H u v f₁ ≃g vertexComp G H u v f₂ := by
  subst hf; exact Iso.refl

/-- Canonical isomorphism `edgeComp G H e₁ e₂ f₁ ≃g edgeComp G H e₁ e₂ f₂` along `f₁ = f₂`. -/
def edgeCompCongrIso {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (e₁ : Sym2 V₁) (e₂ : Sym2 V₂) {f₁ f₂ : (e₁ : Set V₁) ≃ (e₂ : Set V₂)} (hf : f₁ = f₂) :
    edgeComp G H e₁ e₂ f₁ ≃g edgeComp G H e₁ e₂ f₂ := by
  subst hf; exact Iso.refl

private def vertexCompCommIso {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (u : V₁) (v : V₂) (f : G.neighborSet u ≃ H.neighborSet v) :
    vertexComp G H u v f ≃g vertexComp H G v u f.symm :=
  RelIso.mk (Equiv.sumComm _ _) fun {a b} ↦ by
    rcases a with x | y <;> rcases b with x' | y'
    · simp
    · simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, vertexComp_adj_inr_inl,
        vertexComp_adj_inl_inr_iff_symm]
    · simp only [Equiv.sumComm_apply, Sum.swap_inr, Sum.swap_inl, vertexComp_adj_inl_inr,
        vertexComp_adj_inr_inl]
      exact (vertexComp_adj_inl_inr_iff_symm G H u v f x' y).symm
    · simp

private def edgeCompCommIso {V₁ V₂ : Type*} (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    (e₁ : Sym2 V₁) (e₂ : Sym2 V₂) (f : (e₁ : Set V₁) ≃ (e₂ : Set V₂)) :
    edgeComp G H e₁ e₂ f ≃g edgeComp H G e₂ e₁ f.symm :=
  RelIso.mk (Equiv.sumComm _ _) fun {a b} ↦ by
    rcases a with x | y <;> rcases b with x' | y'
    · simp
    · simp only [Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr, edgeComp_adj_inr_inl,
        edgeComp_adj_inl_inr_iff_symm]
    · simp only [Equiv.sumComm_apply, Sum.swap_inr, Sum.swap_inl, edgeComp_adj_inl_inr,
        edgeComp_adj_inr_inl]
      exact (edgeComp_adj_inl_inr_iff_symm G H e₁ e₂ f x' y).symm
    · simp

/-- A connected graph `G` is a **vertex-constructed `NUS3` cubic graph** (Section 3 L167 &
Section 4 L231, L252) if it arises up to isomorphism as `vertexComp G₁ H u₁ v f` for connected
cubic graphs `G₁, G₂` (possibly isomorphic, cf. L47 & ``) with replaceable vertices
`(u₁, u₂, g)` and a connected cubic graph `H`, such that the paired composition
`vertexComp G₂ H u₂ v (g.symm.trans f)` is non-isomorphic to `vertexComp G₁ H u₁ v f`. -/
def IsVertexConstructedNUS3 (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∃ (n₁ n₂ : ℕ) (G₁ G₂ : SimpleGraph (Fin n₁)) (_ : DecidableRel G₁.Adj)
      (_ : DecidableRel G₂.Adj) (H : SimpleGraph (Fin n₂)) (_ : DecidableRel H.Adj)
      (u₁ u₂ : Fin n₁) (g : G₁.neighborSet u₁ ≃ G₂.neighborSet u₂) (v : Fin n₂)
      (f : G₁.neighborSet u₁ ≃ H.neighborSet v),
        IsConnectedCubic G₁ ∧ IsConnectedCubic G₂ ∧ IsConnectedCubic H ∧
        AreReplaceableVerticesWith G₁ G₂ u₁ u₂ g ∧
        Nonempty (G ≃g vertexComp G₁ H u₁ v f) ∧
        IsEmpty (vertexComp G₁ H u₁ v f ≃g vertexComp G₂ H u₂ v (g.symm.trans f))

/-- Definitional expansion of `IsVertexConstructedNUS3`. -/
theorem isVertexConstructedNUS3_def (G : SimpleGraph V) :
    IsVertexConstructedNUS3 G =
      (G.Connected ∧
        ∃ (n₁ n₂ : ℕ) (G₁ G₂ : SimpleGraph (Fin n₁)) (_ : DecidableRel G₁.Adj)
          (_ : DecidableRel G₂.Adj) (H : SimpleGraph (Fin n₂)) (_ : DecidableRel H.Adj)
          (u₁ u₂ : Fin n₁) (g : G₁.neighborSet u₁ ≃ G₂.neighborSet u₂) (v : Fin n₂)
          (f : G₁.neighborSet u₁ ≃ H.neighborSet v),
            IsConnectedCubic G₁ ∧ IsConnectedCubic G₂ ∧ IsConnectedCubic H ∧
            AreReplaceableVerticesWith G₁ G₂ u₁ u₂ g ∧
            Nonempty (G ≃g vertexComp G₁ H u₁ v f) ∧
            IsEmpty (vertexComp G₁ H u₁ v f ≃g vertexComp G₂ H u₂ v (g.symm.trans f))) := by
  delta IsVertexConstructedNUS3; rfl

/-- Characterization of `IsVertexConstructedNUS3`. -/
@[simp, grind =]
theorem isVertexConstructedNUS3_iff (G : SimpleGraph V) :
    IsVertexConstructedNUS3 G ↔
      G.Connected ∧
        ∃ (n₁ n₂ : ℕ) (G₁ G₂ : SimpleGraph (Fin n₁)) (_ : DecidableRel G₁.Adj)
          (_ : DecidableRel G₂.Adj) (H : SimpleGraph (Fin n₂)) (_ : DecidableRel H.Adj)
          (u₁ u₂ : Fin n₁) (g : G₁.neighborSet u₁ ≃ G₂.neighborSet u₂) (v : Fin n₂)
          (f : G₁.neighborSet u₁ ≃ H.neighborSet v),
            IsConnectedCubic G₁ ∧ IsConnectedCubic G₂ ∧ IsConnectedCubic H ∧
            AreReplaceableVerticesWith G₁ G₂ u₁ u₂ g ∧
            Nonempty (G ≃g vertexComp G₁ H u₁ v f) ∧
            IsEmpty (vertexComp G₁ H u₁ v f ≃g vertexComp G₂ H u₂ v (g.symm.trans f)) := Iff.rfl

private lemma iso_isVertexConstructedNUS3_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) (h : IsVertexConstructedNUS3 G) : IsVertexConstructedNUS3 H := by
  obtain ⟨hc, n₁, n₂, G₁, G₂, d₁, d₂, H₀, dH, u₁, u₂, g, v, f,
    hG₁, hG₂, hH₀, hrep, ⟨isoG⟩, hemp⟩ := h
  exact ⟨ψ.connected_iff.mp hc, n₁, n₂, G₁, G₂, d₁, d₂, H₀, dH, u₁, u₂, g, v, f,
    hG₁, hG₂, hH₀, hrep, ⟨ψ.symm.trans isoG⟩, hemp⟩

/-- Isomorphism invariance of `IsVertexConstructedNUS3`. -/
theorem iso_isVertexConstructedNUS3_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsVertexConstructedNUS3 G ↔ IsVertexConstructedNUS3 H :=
  ⟨iso_isVertexConstructedNUS3_imp e, iso_isVertexConstructedNUS3_imp e.symm⟩

/-- Equivalence between `IsVertexConstructedNUS3 G` and arising as a member of a two-sided
`Fin m × Fin n` `vertexCompFamily` of replaceable connected cubic graphs containing at least one
non-isomorphic cospectral mate (Section 3 L167). -/
theorem isVertexConstructedNUS3_iff_family (G : SimpleGraph V) :
    IsVertexConstructedNUS3 G ↔
      G.Connected ∧
        ∃ (m n n₁ n₂ : ℕ) (i₀ i₁ i₂ : Fin m) (j₀ j₁ j₂ : Fin n)
          (G_fam : Fin m → SimpleGraph (Fin n₁)) (_ : ∀ i, DecidableRel (G_fam i).Adj)
          (u : Fin m → Fin n₁)
          (g : ∀ i, (G_fam i₀).neighborSet (u i₀) ≃ (G_fam i).neighborSet (u i))
          (H_fam : Fin n → SimpleGraph (Fin n₂)) (_ : ∀ j, DecidableRel (H_fam j).Adj)
          (v : Fin n → Fin n₂)
          (h : ∀ j, (H_fam j₀).neighborSet (v j₀) ≃ (H_fam j).neighborSet (v j))
          (f : (G_fam i₀).neighborSet (u i₀) ≃ (H_fam j₀).neighborSet (v j₀)),
            (∀ i, IsConnectedCubic (G_fam i)) ∧ (∀ j, IsConnectedCubic (H_fam j)) ∧
            (∀ i, AreReplaceableVerticesWith (G_fam i₀) (G_fam i) (u i₀) (u i) (g i)) ∧
            (∀ j, AreReplaceableVerticesWith (H_fam j₀) (H_fam j) (v j₀) (v j) (h j)) ∧
            Nonempty (G ≃g vertexCompFamily i₀ j₀ G_fam u g H_fam v h f (i₁, j₁)) ∧
            IsEmpty (vertexCompFamily i₀ j₀ G_fam u g H_fam v h f (i₁, j₁) ≃g
              vertexCompFamily i₀ j₀ G_fam u g H_fam v h f (i₂, j₂)) := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n₁, n₂, G₁, G₂, d₁, d₂, H₀, dH, u₁, u₂, g₀, v₀, f₀,
      hG₁, hG₂, hH₀, hrep, ⟨isoG⟩, hemp⟩
    let G_fam : Fin 2 → SimpleGraph (Fin n₁) := fun i ↦ if i = 0 then G₁ else G₂
    let dG : ∀ i : Fin 2, DecidableRel (G_fam i).Adj := fun i ↦
      if hi : i = 0 then hi ▸ d₁ else by dsimp [G_fam]; rw [ite_eq_right_iff.mpr hi.elim]; exact d₂
    let u : Fin 2 → Fin n₁ := fun i ↦ if i = 0 then u₁ else u₂
    let g : ∀ i : Fin 2, (G_fam 0).neighborSet (u 0) ≃ (G_fam i).neighborSet (u i) := fun i ↦
      if hi : i = 0 then hi ▸ Equiv.refl _
      else by
        dsimp [G_fam, u]
        rw [ite_eq_right_iff.mpr hi.elim, ite_eq_right_iff.mpr hi.elim]
        exact g₀
    let H_fam : Fin 1 → SimpleGraph (Fin n₂) := fun _ ↦ H₀
    let dHf : ∀ j : Fin 1, DecidableRel (H_fam j).Adj := fun _ ↦ dH
    let v : Fin 1 → Fin n₂ := fun _ ↦ v₀
    let h : ∀ j : Fin 1, (H_fam 0).neighborSet (v 0) ≃ (H_fam j).neighborSet (v j) :=
      fun _ ↦ Equiv.refl _
    have hcubG : ∀ i : Fin 2, @IsConnectedCubic _ _ (G_fam i) (dG i) := by
      intro i; fin_cases i
      · exact hG₁
      · exact hG₂
    have hrepG : ∀ i : Fin 2,
        @AreReplaceableVerticesWith _ _ _ _ _ _ (G_fam 0) (G_fam i) (dG 0) (dG i)
          (u 0) (u i) (g i) := by
      intro i; fin_cases i
      · exact @AreReplaceableVerticesWith.refl _ _ _ G₁ d₁ u₁
      · exact hrep
    have iso₀ : vertexComp G₁ H₀ u₁ v₀ f₀ ≃g
        vertexCompFamily 0 0 G_fam u g H_fam v h f₀ (0, 0) :=
      vertexCompCongrIso G₁ H₀ u₁ v₀ (by ext; rfl)
    have iso₁ : vertexCompFamily 0 0 G_fam u g H_fam v h f₀ (1, 0) ≃g
        vertexComp G₂ H₀ u₂ v₀ (g₀.symm.trans f₀) :=
      vertexCompCongrIso G₂ H₀ u₂ v₀ (by ext; rfl)
    exact ⟨2, 1, n₁, n₂, 0, 0, 1, 0, 0, 0, G_fam, dG, u, g, H_fam, dHf, v, h, f₀,
      hcubG, fun _ ↦ hH₀, hrepG, fun _ ↦ @AreReplaceableVerticesWith.refl _ _ _ H₀ dH v₀,
      ⟨isoG.trans iso₀⟩, ⟨fun e ↦ hemp.false (iso₀.trans (e.trans iso₁))⟩⟩
  · rintro ⟨m, n, n₁, n₂, i₀, i₁, i₂, j₀, j₁, j₂, G_fam, dG, u, g, H_fam, dH, v, h, f,
      hG_cub, hH_cub, hg_rep, hh_rep, ⟨isoG⟩, hemp⟩
    let f₁₁ := ((g i₁).symm.trans f).trans (h j₁)
    let g₁₂ := (g i₁).symm.trans (g i₂)
    let h₁₂ := (h j₁).symm.trans (h j₂)
    let C₁₁ := vertexComp (G_fam i₁) (H_fam j₁) (u i₁) (v j₁) f₁₁
    let C₂₁ := vertexComp (G_fam i₂) (H_fam j₁) (u i₂) (v j₁) (g₁₂.symm.trans f₁₁)
    let C₂₂ := vertexComp (G_fam i₂) (H_fam j₂) (u i₂) (v j₂) (((g i₂).symm.trans f).trans (h j₂))
    by_cases hmid : Nonempty (C₁₁ ≃g C₂₁)
    · obtain ⟨isoMid⟩ := hmid
      have hemp₂ : IsEmpty (C₂₁ ≃g C₂₂) := ⟨fun e ↦ hemp.false (isoMid.trans e)⟩
      let f' : (H_fam j₁).neighborSet (v j₁) ≃ (G_fam i₂).neighborSet (u i₂) :=
        (g₁₂.symm.trans f₁₁).symm
      have heq₂ : (h₁₂.symm.trans f') =
          (((g i₂).symm.trans f).trans (h j₂)).symm := by
        ext x; simp [f', g₁₂, h₁₂, f₁₁]
      refine ⟨n₂, n₁, H_fam j₁, H_fam j₂, dH j₁, dH j₂, G_fam i₂, dG i₂, v j₁, v j₂,
        h₁₂, u i₂, f', hH_cub j₁, hH_cub j₂, hG_cub i₂,
        (hh_rep j₁).symm.trans (hh_rep j₂),
        ⟨isoG.trans (isoMid.trans (vertexCompCommIso _ _ _ _ _))⟩, ⟨fun e ↦ hemp₂.false ?_⟩⟩
      have isoR : vertexComp (H_fam j₂) (G_fam i₂) (v j₂) (u i₂) (h₁₂.symm.trans f') ≃g C₂₂ :=
        (vertexCompCongrIso _ _ _ _ heq₂).trans (vertexCompCommIso _ _ _ _ _).symm
      exact (vertexCompCommIso _ _ _ _ _).trans (e.trans isoR)
    · exact ⟨n₁, n₂, G_fam i₁, G_fam i₂, dG i₁, dG i₂, H_fam j₁, dH j₁, u i₁, u i₂,
        g₁₂, v j₁, f₁₁, hG_cub i₁, hG_cub i₂, hH_cub j₁,
        (hg_rep i₁).symm.trans (hg_rep i₂), ⟨isoG⟩, not_nonempty_iff.mp hmid⟩

/-- A connected graph `G` is an **edge-constructed `NUS3` cubic graph** (edge-composition
cospectrality, Section 3 L167 & Section 4 L231, L252) if it arises up to isomorphism as
`edgeComp G₁ H e₁ eH f` for connected cubic graphs `G₁, G₂` with replaceable edges `(e₁, e₂, g)`
and a connected cubic graph `H` with `eH ∈ H.edgeSet`, such that
`edgeComp G₂ H e₂ eH (g.symm.trans f)` is non-isomorphic to `edgeComp G₁ H e₁ eH f`. -/
def IsEdgeConstructedNUS3 (G : SimpleGraph V) : Prop :=
  G.Connected ∧
    ∃ (n₁ n₂ : ℕ) (G₁ G₂ : SimpleGraph (Fin n₁)) (_ : DecidableRel G₁.Adj)
      (_ : DecidableRel G₂.Adj) (H : SimpleGraph (Fin n₂)) (_ : DecidableRel H.Adj)
      (e₁ e₂ : Sym2 (Fin n₁)) (g : (e₁ : Set (Fin n₁)) ≃ (e₂ : Set (Fin n₁)))
      (eH : Sym2 (Fin n₂)) (f : (e₁ : Set (Fin n₁)) ≃ (eH : Set (Fin n₂))),
        IsConnectedCubic G₁ ∧ IsConnectedCubic G₂ ∧ IsConnectedCubic H ∧
        AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g ∧ eH ∈ H.edgeSet ∧
        Nonempty (G ≃g edgeComp G₁ H e₁ eH f) ∧
        IsEmpty (edgeComp G₁ H e₁ eH f ≃g edgeComp G₂ H e₂ eH (g.symm.trans f))

/-- Definitional expansion of `IsEdgeConstructedNUS3`. -/
theorem isEdgeConstructedNUS3_def (G : SimpleGraph V) :
    IsEdgeConstructedNUS3 G =
      (G.Connected ∧
        ∃ (n₁ n₂ : ℕ) (G₁ G₂ : SimpleGraph (Fin n₁)) (_ : DecidableRel G₁.Adj)
          (_ : DecidableRel G₂.Adj) (H : SimpleGraph (Fin n₂)) (_ : DecidableRel H.Adj)
          (e₁ e₂ : Sym2 (Fin n₁)) (g : (e₁ : Set (Fin n₁)) ≃ (e₂ : Set (Fin n₁)))
          (eH : Sym2 (Fin n₂)) (f : (e₁ : Set (Fin n₁)) ≃ (eH : Set (Fin n₂))),
            IsConnectedCubic G₁ ∧ IsConnectedCubic G₂ ∧ IsConnectedCubic H ∧
            AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g ∧ eH ∈ H.edgeSet ∧
            Nonempty (G ≃g edgeComp G₁ H e₁ eH f) ∧
            IsEmpty (edgeComp G₁ H e₁ eH f ≃g edgeComp G₂ H e₂ eH (g.symm.trans f))) := by
  delta IsEdgeConstructedNUS3; rfl

/-- Characterization of `IsEdgeConstructedNUS3`. -/
@[simp, grind =]
theorem isEdgeConstructedNUS3_iff (G : SimpleGraph V) :
    IsEdgeConstructedNUS3 G ↔
      G.Connected ∧
        ∃ (n₁ n₂ : ℕ) (G₁ G₂ : SimpleGraph (Fin n₁)) (_ : DecidableRel G₁.Adj)
          (_ : DecidableRel G₂.Adj) (H : SimpleGraph (Fin n₂)) (_ : DecidableRel H.Adj)
          (e₁ e₂ : Sym2 (Fin n₁)) (g : (e₁ : Set (Fin n₁)) ≃ (e₂ : Set (Fin n₁)))
          (eH : Sym2 (Fin n₂)) (f : (e₁ : Set (Fin n₁)) ≃ (eH : Set (Fin n₂))),
            IsConnectedCubic G₁ ∧ IsConnectedCubic G₂ ∧ IsConnectedCubic H ∧
            AreReplaceableEdgesWith G₁ G₂ e₁ e₂ g ∧ eH ∈ H.edgeSet ∧
            Nonempty (G ≃g edgeComp G₁ H e₁ eH f) ∧
            IsEmpty (edgeComp G₁ H e₁ eH f ≃g edgeComp G₂ H e₂ eH (g.symm.trans f)) := Iff.rfl

private lemma iso_isEdgeConstructedNUS3_imp {G : SimpleGraph V} {H : SimpleGraph W}
    (ψ : G ≃g H) (h : IsEdgeConstructedNUS3 G) : IsEdgeConstructedNUS3 H := by
  obtain ⟨hc, n₁, n₂, G₁, G₂, d₁, d₂, H₀, dH, e₁, e₂, g, eH, f,
    hG₁, hG₂, hH₀, hrep, heH, ⟨isoG⟩, hemp⟩ := h
  exact ⟨ψ.connected_iff.mp hc, n₁, n₂, G₁, G₂, d₁, d₂, H₀, dH, e₁, e₂, g, eH, f,
    hG₁, hG₂, hH₀, hrep, heH, ⟨ψ.symm.trans isoG⟩, hemp⟩

/-- Isomorphism invariance of `IsEdgeConstructedNUS3`. -/
theorem iso_isEdgeConstructedNUS3_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsEdgeConstructedNUS3 G ↔ IsEdgeConstructedNUS3 H :=
  ⟨iso_isEdgeConstructedNUS3_imp e, iso_isEdgeConstructedNUS3_imp e.symm⟩

/-- Equivalence between `IsEdgeConstructedNUS3 G` and arising as a member of a two-sided
`Fin m × Fin n` `edgeCompFamily` of replaceable connected cubic graphs containing at least one
non-isomorphic cospectral mate (Section 3 L167). -/
theorem isEdgeConstructedNUS3_iff_family (G : SimpleGraph V) :
    IsEdgeConstructedNUS3 G ↔
      G.Connected ∧
        ∃ (m n n₁ n₂ : ℕ) (i₀ i₁ i₂ : Fin m) (j₀ j₁ j₂ : Fin n)
          (G_fam : Fin m → SimpleGraph (Fin n₁)) (_ : ∀ i, DecidableRel (G_fam i).Adj)
          (eG : Fin m → Sym2 (Fin n₁))
          (g : ∀ i, (eG i₀ : Set (Fin n₁)) ≃ (eG i : Set (Fin n₁)))
          (H_fam : Fin n → SimpleGraph (Fin n₂)) (_ : ∀ j, DecidableRel (H_fam j).Adj)
          (eH : Fin n → Sym2 (Fin n₂))
          (h : ∀ j, (eH j₀ : Set (Fin n₂)) ≃ (eH j : Set (Fin n₂)))
          (f : (eG i₀ : Set (Fin n₁)) ≃ (eH j₀ : Set (Fin n₂))),
            (∀ i, IsConnectedCubic (G_fam i)) ∧ (∀ j, IsConnectedCubic (H_fam j)) ∧
            (∀ i, AreReplaceableEdgesWith (G_fam i₀) (G_fam i) (eG i₀) (eG i) (g i)) ∧
            (∀ j, AreReplaceableEdgesWith (H_fam j₀) (H_fam j) (eH j₀) (eH j) (h j)) ∧
            Nonempty (G ≃g edgeCompFamily i₀ j₀ G_fam eG g H_fam eH h f (i₁, j₁)) ∧
            IsEmpty (edgeCompFamily i₀ j₀ G_fam eG g H_fam eH h f (i₁, j₁) ≃g
              edgeCompFamily i₀ j₀ G_fam eG g H_fam eH h f (i₂, j₂)) := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n₁, n₂, G₁, G₂, d₁, d₂, H₀, dH, e₁, e₂, g₀, eH₀, f₀,
      hG₁, hG₂, hH₀, hrep, heH₀, ⟨isoG⟩, hemp⟩
    let G_fam : Fin 2 → SimpleGraph (Fin n₁) := fun i ↦ if i = 0 then G₁ else G₂
    let dG : ∀ i : Fin 2, DecidableRel (G_fam i).Adj := fun i ↦
      if hi : i = 0 then hi ▸ d₁ else by dsimp [G_fam]; rw [ite_eq_right_iff.mpr hi.elim]; exact d₂
    let eG : Fin 2 → Sym2 (Fin n₁) := fun i ↦ if i = 0 then e₁ else e₂
    let g : ∀ i : Fin 2, (eG 0 : Set (Fin n₁)) ≃ (eG i : Set (Fin n₁)) := fun i ↦
      if hi : i = 0 then hi ▸ Equiv.refl _
      else by rw [show eG i = e₂ from ite_eq_right_iff.mpr hi.elim]; exact g₀
    let H_fam : Fin 1 → SimpleGraph (Fin n₂) := fun _ ↦ H₀
    let dHf : ∀ j : Fin 1, DecidableRel (H_fam j).Adj := fun _ ↦ dH
    let eH : Fin 1 → Sym2 (Fin n₂) := fun _ ↦ eH₀
    let h : ∀ j : Fin 1, (eH 0 : Set (Fin n₂)) ≃ (eH j : Set (Fin n₂)) := fun _ ↦ Equiv.refl _
    have hcubG : ∀ i : Fin 2, @IsConnectedCubic _ _ (G_fam i) (dG i) := by
      intro i; fin_cases i
      · exact hG₁
      · exact hG₂
    have hrepG : ∀ i : Fin 2,
        @AreReplaceableEdgesWith _ _ _ _ _ _ (G_fam 0) (G_fam i) (dG 0) (dG i)
          (eG 0) (eG i) (g i) := by
      intro i; fin_cases i
      · exact @AreReplaceableEdgesWith.refl _ _ _ G₁ d₁ e₁ hrep.mem_edgeSet_left
      · exact hrep
    have iso₀ : edgeComp G₁ H₀ e₁ eH₀ f₀ ≃g
        edgeCompFamily 0 0 G_fam eG g H_fam eH h f₀ (0, 0) :=
      edgeCompCongrIso G₁ H₀ e₁ eH₀ (by ext; rfl)
    have iso₁ : edgeCompFamily 0 0 G_fam eG g H_fam eH h f₀ (1, 0) ≃g
        edgeComp G₂ H₀ e₂ eH₀ (g₀.symm.trans f₀) :=
      edgeCompCongrIso G₂ H₀ e₂ eH₀ (by ext; rfl)
    exact ⟨2, 1, n₁, n₂, 0, 0, 1, 0, 0, 0, G_fam, dG, eG, g, H_fam, dHf, eH, h, f₀,
      hcubG, fun _ ↦ hH₀, hrepG, fun _ ↦ @AreReplaceableEdgesWith.refl _ _ _ H₀ dH eH₀ heH₀,
      ⟨isoG.trans iso₀⟩, ⟨fun e ↦ hemp.false (iso₀.trans (e.trans iso₁))⟩⟩
  · rintro ⟨m, n, n₁, n₂, i₀, i₁, i₂, j₀, j₁, j₂, G_fam, dG, eG, g, H_fam, dH, eH, h, f,
      hG_cub, hH_cub, hg_rep, hh_rep, ⟨isoG⟩, hemp⟩
    let f₁₁ := ((g i₁).symm.trans f).trans (h j₁)
    let g₁₂ := (g i₁).symm.trans (g i₂)
    let h₁₂ := (h j₁).symm.trans (h j₂)
    let C₁₁ := edgeComp (G_fam i₁) (H_fam j₁) (eG i₁) (eH j₁) f₁₁
    let C₂₁ := edgeComp (G_fam i₂) (H_fam j₁) (eG i₂) (eH j₁) (g₁₂.symm.trans f₁₁)
    let C₂₂ := edgeComp (G_fam i₂) (H_fam j₂) (eG i₂) (eH j₂)
      (((g i₂).symm.trans f).trans (h j₂))
    by_cases hmid : Nonempty (C₁₁ ≃g C₂₁)
    · obtain ⟨isoMid⟩ := hmid
      have hemp₂ : IsEmpty (C₂₁ ≃g C₂₂) := ⟨fun e ↦ hemp.false (isoMid.trans e)⟩
      let f' : (eH j₁ : Set (Fin n₂)) ≃ (eG i₂ : Set (Fin n₁)) := (g₁₂.symm.trans f₁₁).symm
      have heq₂ : (h₁₂.symm.trans f') =
          (((g i₂).symm.trans f).trans (h j₂)).symm := by
        ext x; simp [f', g₁₂, h₁₂, f₁₁]
      refine ⟨n₂, n₁, H_fam j₁, H_fam j₂, dH j₁, dH j₂, G_fam i₂, dG i₂, eH j₁, eH j₂,
        h₁₂, eG i₂, f', hH_cub j₁, hH_cub j₂, hG_cub i₂,
        (hh_rep j₁).symm.trans (hh_rep j₂), (hg_rep i₂).mem_edgeSet_right,
        ⟨isoG.trans (isoMid.trans (edgeCompCommIso _ _ _ _ _))⟩, ⟨fun e ↦ hemp₂.false ?_⟩⟩
      have isoR : edgeComp (H_fam j₂) (G_fam i₂) (eH j₂) (eG i₂) (h₁₂.symm.trans f') ≃g C₂₂ :=
        (edgeCompCongrIso _ _ _ _ heq₂).trans (edgeCompCommIso _ _ _ _ _).symm
      exact (edgeCompCommIso _ _ _ _ _).trans (e.trans isoR)
    · exact ⟨n₁, n₂, G_fam i₁, G_fam i₂, dG i₁, dG i₂, H_fam j₁, dH j₁, eG i₁, eG i₂,
        g₁₂, eH j₁, f₁₁, hG_cub i₁, hG_cub i₂, hH_cub j₁,
        (hg_rep i₁).symm.trans (hg_rep i₂), (hh_rep j₁).mem_edgeSet_right,
        ⟨isoG⟩, not_nonempty_iff.mp hmid⟩

/-- A connected graph `G` is a **constructed `NUS3` cubic graph** (`C^*_N`, L231, L236, L252)
if it is produced by either the vertex-composition or edge-composition construction. -/
def IsConstructedNUS3 (G : SimpleGraph V) : Prop :=
  IsVertexConstructedNUS3 G ∨ IsEdgeConstructedNUS3 G

/-- Definitional expansion of `IsConstructedNUS3`. -/
theorem isConstructedNUS3_def (G : SimpleGraph V) :
    IsConstructedNUS3 G = (IsVertexConstructedNUS3 G ∨ IsEdgeConstructedNUS3 G) := by
  delta IsConstructedNUS3; rfl

/-- Characterization of `IsConstructedNUS3`. -/
@[simp, grind =]
theorem isConstructedNUS3_iff (G : SimpleGraph V) :
    IsConstructedNUS3 G ↔ IsVertexConstructedNUS3 G ∨ IsEdgeConstructedNUS3 G := Iff.rfl

/-- Isomorphism invariance of `IsConstructedNUS3`. -/
theorem iso_isConstructedNUS3_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsConstructedNUS3 G ↔ IsConstructedNUS3 H :=
  or_congr (iso_isVertexConstructedNUS3_iff e) (iso_isEdgeConstructedNUS3_iff e)

/-- Every vertex-constructed `NUS3` graph is `NUS3C` (connected cubic, not determined by its
spectrum, and cyclic edge connectivity `≤ 3`, Section 4 L231). -/
theorem IsVertexConstructedNUS3.isNUS3C [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsVertexConstructedNUS3 G) : IsNUS3C G := by
  classical
  obtain ⟨hc, n₁, n₂, G₁, G₂, _, _, H, _, u₁, u₂, g, v, f,
    hG₁, _, hH, hrep, ⟨isoG⟩, hemp⟩ := h
  let C₁ := vertexComp G₁ H u₁ v f
  let C₂ := vertexComp G₂ H u₂ v (g.symm.trans f)
  have hregC₁ : C₁.IsRegularOfDegree 3 :=
    isRegularOfDegree_vertexComp hG₁.isRegularOfDegree hH.isRegularOfDegree u₁ v f
  have hcubC₁ : IsConnectedCubic C₁ := ⟨isoG.connected_iff.mp hc, hregC₁⟩
  have hcos : C₁.AreCospectral C₂ := hrep.vertexComp_areCospectral v f
  have hnusC₁ : IsNUS3 C₁ := hcubC₁.isNUS3_of_areCospectral_of_isEmpty hcos hemp
  have hcycC₁ : C₁.cyclicEdgeConnectivity ≤ 3 :=
    cyclicEdgeConnectivity_vertexComp_le u₁ v f le_rfl hG₁.isRegularOfDegree hH.isRegularOfDegree
  exact (iso_isNUS3C_iff isoG).mpr ⟨hnusC₁, hcycC₁⟩

/-- Every edge-constructed `NUS3` graph is `NUS3C` (connected cubic, not determined by its
spectrum, and cyclic edge connectivity `≤ 2 ≤ 3`, Section 4 L231). -/
theorem IsEdgeConstructedNUS3.isNUS3C [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsEdgeConstructedNUS3 G) : IsNUS3C G := by
  classical
  obtain ⟨hc, n₁, n₂, G₁, G₂, _, _, H, _, e₁, e₂, g, eH, f,
    hG₁, _, hH, hrep, heH, ⟨isoG⟩, hemp⟩ := h
  let C₁ := edgeComp G₁ H e₁ eH f
  let C₂ := edgeComp G₂ H e₂ eH (g.symm.trans f)
  have hregC₁ : C₁.IsRegularOfDegree 3 :=
    isRegularOfDegree_edgeComp hG₁.isRegularOfDegree hH.isRegularOfDegree
      hrep.mem_edgeSet_left heH f
  have hcubC₁ : IsConnectedCubic C₁ := ⟨isoG.connected_iff.mp hc, hregC₁⟩
  have hcos : C₁.AreCospectral C₂ := hrep.edgeComp_areCospectral eH f
  have hnusC₁ : IsNUS3 C₁ := hcubC₁.isNUS3_of_areCospectral_of_isEmpty hcos hemp
  have hcycC₁ : C₁.cyclicEdgeConnectivity ≤ 3 :=
    cyclicEdgeConnectivity_edgeComp_le hrep.mem_edgeSet_left heH f le_rfl
      hG₁.isRegularOfDegree hH.isRegularOfDegree
  exact (iso_isNUS3C_iff isoG).mpr ⟨hnusC₁, hcycC₁⟩

/-- Every constructed `NUS3` graph belongs to `NUS3C` (`C^*_N ⊆ NUS3C_N ⊆ C_N`, L231). -/
theorem IsConstructedNUS3.isNUS3C [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsConstructedNUS3 G) : IsNUS3C G :=
  h.elim IsVertexConstructedNUS3.isNUS3C IsEdgeConstructedNUS3.isNUS3C

/-- Every constructed `NUS3` graph is `NUS3` (`C^*_N ⊆ C_N`, L252). -/
theorem IsConstructedNUS3.isNUS3 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsConstructedNUS3 G) : IsNUS3 G :=
  h.isNUS3C.isNUS3

end ConstructedNUS3

end Papers.arxiv_2110_04985
