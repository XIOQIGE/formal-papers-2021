module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saeid Alikhani, Mohammad Hadi Shekarriz,
   "The number of distinguishing colorings of a Cartesian product graph", arXiv:2108.00635,
   https://arxiv.org/abs/2108.00635, DOI: https://doi.org/10.2989/16073606.2023.2274580.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistinguishingColoring.Basic
public import Papers.arxiv_2108_00635.CartesianPrime
public import Papers.arxiv_2108_00635.Defs

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Holographic Colorings and Distinguishing Characterization on Cartesian Products

Formalization under standard Lean axioms of holographic colorings on indexed Cartesian box
products `SimpleGraph.piBoxProd G`: total colorings and vertex/edge embeddings, quotient layer
liftings $\check{Q}_i^u$, cross-edge slice graphs $\overline{Q_i^e}$ and induced colorings
$\hat{\overline{Q_i^e}}$, directed and symmetric $\alpha$-equivalence, un-coordinated and
coordinated holographic equivalence, and the sufficiency and repaired two-sided characterization for
distinguishing total, vertex, and edge colorings (including $\mathrm{Aut}^F(Q_i)$). Necessity
counterexamples and concrete grid examples live in `Papers.arxiv_2108_00635.HolographicExamples`.

## Main declarations

In `Papers.arxiv_2108_00635`:
- `TotalColoring`, `TotalColoring.PreservedBy`, `TotalColoring.IsDistinguishing`,
  `TotalColoring.pullback`, `TotalColoring.IsoPreserves`, `TotalColoring.ofVertexColoring`,
  `TotalColoring.ofEdgeColoring`, `TotalColoring.isDistinguishing_ofVertexColoring_iff`,
  `TotalColoring.isDistinguishing_ofEdgeColoring_iff`.
- `quotientLayerLift`, `quotientLayerLiftBetween`, `inducedQuotientLayerColoring`,
  `crossEdgeOfQuotient`, `crossEdgeSliceSet`, `crossEdgeSliceGraph`, `crossEdgeSliceIso`,
  `crossEdgeSliceLift`, `crossEdgeSliceLiftBetween`, `inducedCrossEdgeColoring`.
- `IsDirectedAlphaEquivLayer`, `IsAlphaEquivLayer`, `IsDirectedAlphaEquivEdge`, `IsAlphaEquivEdge`,
  `AreHolographicEquiv`, `AreCoordinatedHolographicEquiv`.
- `factorQuotientAut`, `preservedBy_factorQuotientAut_iff`,
  `isDistinguishing_piBoxProd_of_holographic`,
  `isDistinguishing_piBoxProd_of_holographic_factorAut`,
  `isDistinguishing_piBoxProd_iff_coordinated`,
  `isDistinguishing_piBoxProd_iff_coordinated_factorAut`,
  `isDistinguishingVertexColoring_piBoxProd_iff_coordinated`,
  `isDistinguishingVertexColoring_piBoxProd_iff_coordinated_factorAut`,
  `isDistinguishingEdgeColoring_piBoxProd_iff_coordinated`.

## Source correspondence

Corresponds to `arXiv:2108.00635` (`main.tex`, Section 1 line 166
and Section 3 `\label{Lem-Sec}`, lines 239–279): total colorings and embeddings (lines 166, 243,
275), quotient layers/slices and $\alpha$- and holographic equivalence (lines 245–257), and Lemma
`\label{AUL2}` (lines 260–279).

## Formalization Notes

1. **Section 3, Lemma `\label{AUL2}` (lines 250, 254, 256, 260–273)**: Under literal symmetric
   $\alpha$-equivalence ($\alpha$ or $\alpha^{-1}$ per vertex/edge) and un-coordinated holographic
   equivalence (independent $\varphi_v$ per vertex/edge), sufficiency holds while necessity fails
   (counterexamples in `Papers.arxiv_2108_00635.HolographicExamples`). Directed
   $\alpha$-equivalence and coordinated holographic equivalence yield the two-sided
   characterization `isDistinguishing_piBoxProd_iff_coordinated`.
-/

@[expose] public section

open SimpleGraph

namespace Papers.arxiv_2108_00635

/-! ### 1. Total Colorings and Embeddings from Vertex and Edge Colorings -/

section TotalColorings

/-- A total coloring of `G` assigns a vertex color in `K_V` and an edge label in `K_E`. -/
@[ext]
structure TotalColoring {V : Type*} (G : SimpleGraph V) (K_V K_E : Type*) where
  /-- Color assigned to each vertex of `G`. -/
  vertColor : V → K_V
  /-- Color assigned to each edge of `G`. -/
  edgeColor : G.EdgeLabeling K_E

namespace TotalColoring

/-- An automorphism `φ : G ≃g G` preserves `f` if it preserves both vertex and edge colors. -/
def PreservedBy {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) (φ : G ≃g G) : Prop :=
  (∀ v : V, f.vertColor (φ v) = f.vertColor v) ∧ f.edgeColor.PreservedBy φ

lemma preservedBy_def {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) (φ : G ≃g G) : f.PreservedBy φ =
      ((∀ v : V, f.vertColor (φ v) = f.vertColor v) ∧ f.edgeColor.PreservedBy φ) := rfl

@[simp, grind =]
theorem preservedBy_iff {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) (φ : G ≃g G) : f.PreservedBy φ ↔
      (∀ v : V, f.vertColor (φ v) = f.vertColor v) ∧ f.edgeColor.PreservedBy φ := Iff.rfl

/-- The identity automorphism preserves every total coloring. -/
theorem PreservedBy.one {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) : f.PreservedBy 1 :=
  ⟨fun _ ↦ rfl, PaperLib.SimpleGraph.EdgeLabeling.PreservedBy.one f.edgeColor⟩

/-- If an automorphism preserves a total coloring, then so does its inverse. -/
theorem PreservedBy.symm {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    {f : TotalColoring G K_V K_E} {φ : G ≃g G} (h : f.PreservedBy φ) : f.PreservedBy φ.symm :=
  ⟨fun v ↦ by simpa using (h.1 (φ.symm v)).symm, h.2.symm⟩

/-- A total coloring `f` is distinguishing if `1` is the only automorphism preserving `f`. -/
def IsDistinguishing {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) : Prop := ∀ φ : G ≃g G, f.PreservedBy φ → φ = 1

lemma isDistinguishing_def {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) :
    f.IsDistinguishing = ∀ φ : G ≃g G, f.PreservedBy φ → φ = 1 := rfl

@[simp, grind =]
theorem isDistinguishing_iff {V : Type*} {G : SimpleGraph V} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) :
    f.IsDistinguishing ↔ ∀ φ : G ≃g G, f.PreservedBy φ → φ = 1 := Iff.rfl

/-- Pullback of a total coloring along a graph homomorphism `φ : G' →g G`. -/
def pullback {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'} {K_V K_E : Type*}
    (f : TotalColoring G K_V K_E) (φ : G' →g G) : TotalColoring G' K_V K_E where
  vertColor := f.vertColor ∘ φ; edgeColor := f.edgeColor.pullback φ

@[simp, grind =]
theorem pullback_vertColor {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {K_V K_E : Type*} (f : TotalColoring G K_V K_E) (φ : G' →g G) (v : V') :
    (f.pullback φ).vertColor v = f.vertColor (φ v) := rfl

@[simp, grind =]
theorem pullback_edgeColor {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {K_V K_E : Type*} (f : TotalColoring G K_V K_E) (φ : G' →g G) (e : G'.edgeSet) :
    (f.pullback φ).edgeColor e = f.edgeColor (φ.mapEdgeSet e) := rfl

/-- Graph isomorphisms preserve `TotalColoring.IsDistinguishing` via pullback. -/
theorem Iso.isDistinguishing_pullback_iff {V W K_V K_E : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (f : TotalColoring H K_V K_E) :
    (f.pullback e.toHom).IsDistinguishing ↔ f.IsDistinguishing := by
  refine ⟨fun hf ψ hψ ↦ ?_, fun hf φ hφ ↦ ?_⟩
  · let φ : G ≃g G := (e.trans ψ).trans e.symm
    have hφ : (f.pullback e.toHom).PreservedBy φ := by
      refine ⟨fun v ↦ by simpa [φ] using hψ.1 (e v), fun edge ↦ ?_⟩
      have hcomp : e.toHom.mapEdgeSet (φ.toHom.mapEdgeSet edge) =
          ψ.toHom.mapEdgeSet (e.toHom.mapEdgeSet edge) := by
        ext1; rcases edge with ⟨ed, _⟩
        induction ed using Sym2.inductionOn with | _ u v => simp [φ, Hom.mapEdgeSet]
      simpa [hcomp] using hψ.2 (e.toHom.mapEdgeSet edge)
    ext w; simpa [φ] using congrArg e (DFunLike.congr_fun (hf φ hφ) (e.symm w))
  · let ψ : H ≃g H := (e.symm.trans φ).trans e
    have hψ : f.PreservedBy ψ := by
      refine ⟨fun w ↦ by simpa [ψ] using hφ.1 (e.symm w), fun edge ↦ ?_⟩
      have hcomp : e.toHom.mapEdgeSet (φ.toHom.mapEdgeSet (e.symm.toHom.mapEdgeSet edge)) =
          ψ.toHom.mapEdgeSet edge := by
        ext1; rcases edge with ⟨ed, _⟩
        induction ed using Sym2.inductionOn with | _ u v => simp [ψ, Hom.mapEdgeSet]
      have h2 := hφ.2 (e.symm.toHom.mapEdgeSet edge)
      have heid : e.toHom.mapEdgeSet (e.symm.toHom.mapEdgeSet edge) = edge :=
        e.mapEdgeSet.apply_symm_apply edge
      rwa [pullback_edgeColor, pullback_edgeColor, hcomp, heid] at h2
    ext v; simpa [ψ] using congrArg e.symm (DFunLike.congr_fun (hf ψ hψ) (e v))

/-- A graph isomorphism `φ : H₁ ≃g H₂` preserves total colors from `f₁` to `f₂`. -/
def IsoPreserves {V₁ V₂ K_V K_E : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (f₁ : TotalColoring H₁ K_V K_E) (f₂ : TotalColoring H₂ K_V K_E) (φ : H₁ ≃g H₂) : Prop :=
  (∀ v : V₁, f₂.vertColor (φ v) = f₁.vertColor v) ∧
    (∀ e : H₁.edgeSet, f₂.edgeColor (φ.toHom.mapEdgeSet e) = f₁.edgeColor e)

lemma isoPreserves_def {V₁ V₂ K_V K_E : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (f₁ : TotalColoring H₁ K_V K_E) (f₂ : TotalColoring H₂ K_V K_E) (φ : H₁ ≃g H₂) :
    f₁.IsoPreserves f₂ φ = ((∀ v : V₁, f₂.vertColor (φ v) = f₁.vertColor v) ∧
      (∀ e : H₁.edgeSet, f₂.edgeColor (φ.toHom.mapEdgeSet e) = f₁.edgeColor e)) := rfl

@[simp, grind =]
theorem isoPreserves_iff {V₁ V₂ K_V K_E : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (f₁ : TotalColoring H₁ K_V K_E) (f₂ : TotalColoring H₂ K_V K_E) (φ : H₁ ≃g H₂) :
    f₁.IsoPreserves f₂ φ ↔ (∀ v : V₁, f₂.vertColor (φ v) = f₁.vertColor v) ∧
      (∀ e : H₁.edgeSet, f₂.edgeColor (φ.toHom.mapEdgeSet e) = f₁.edgeColor e) := Iff.rfl

/-- Symmetry of `TotalColoring.IsoPreserves`. -/
theorem IsoPreserves.symm {V₁ V₂ K_V K_E : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {f₁ : TotalColoring H₁ K_V K_E} {f₂ : TotalColoring H₂ K_V K_E} {φ : H₁ ≃g H₂}
    (h : f₁.IsoPreserves f₂ φ) : f₂.IsoPreserves f₁ φ.symm :=
  ⟨fun w ↦ by simpa using (h.1 (φ.symm w)).symm, fun e ↦
    (h.2 (φ.symm.toHom.mapEdgeSet e)).symm.trans
      (congrArg f₂.edgeColor (φ.mapEdgeSet.apply_symm_apply e))⟩

/-- Embeds a vertex coloring `c : V → K` as a total coloring with trivial `Unit` edge colors. -/
def ofVertexColoring {V : Type*} (G : SimpleGraph V) {K : Type*} (c : V → K) :
    TotalColoring G K Unit where vertColor := c; edgeColor _ := ()

@[simp, grind =] theorem ofVertexColoring_vertColor {V : Type*} (G : SimpleGraph V)
    {K : Type*} (c : V → K) (v : V) : (ofVertexColoring G c).vertColor v = c v := rfl
@[simp, grind =] theorem ofVertexColoring_edgeColor {V : Type*} (G : SimpleGraph V)
    {K : Type*} (c : V → K) (e : G.edgeSet) : (ofVertexColoring G c).edgeColor e = () := rfl
/-- `ofVertexColoring G c` is preserved by `φ` iff `c ∘ φ = c`. -/
theorem preservedBy_ofVertexColoring_iff {V K : Type*} {G : SimpleGraph V}
    (c : V → K) (φ : G ≃g G) : (ofVertexColoring G c).PreservedBy φ ↔ c ∘ φ = c :=
  ⟨fun ⟨hv, _⟩ ↦ funext hv, fun h ↦ ⟨fun v ↦ congrFun h v, fun _ ↦ rfl⟩⟩

/-- A vertex coloring is distinguishing as a total coloring iff it is vertex-distinguishing. -/
theorem isDistinguishing_ofVertexColoring_iff {V K : Type*} (G : SimpleGraph V)
    (c : V → K) : (ofVertexColoring G c).IsDistinguishing ↔ G.IsDistinguishingVertexColoring c := by
  simp only [isDistinguishing_iff, preservedBy_ofVertexColoring_iff,
    isDistinguishingVertexColoring_def]

/-- Embeds an edge labeling `c : G.EdgeLabeling K` as a total coloring with `Unit` vertices. -/
def ofEdgeColoring {V : Type*} {G : SimpleGraph V} {K : Type*} (c : G.EdgeLabeling K) :
    TotalColoring G Unit K where vertColor _ := (); edgeColor := c

@[simp, grind =] theorem ofEdgeColoring_vertColor {V : Type*} {G : SimpleGraph V}
    {K : Type*} (c : G.EdgeLabeling K) (v : V) : (ofEdgeColoring c).vertColor v = () := rfl
@[simp, grind =] theorem ofEdgeColoring_edgeColor {V : Type*} {G : SimpleGraph V}
    {K : Type*} (c : G.EdgeLabeling K) (e : G.edgeSet) :
    (ofEdgeColoring c).edgeColor e = c e := rfl

/-- `ofEdgeColoring c` is preserved by `φ` iff `c.PreservedBy φ`. -/
theorem preservedBy_ofEdgeColoring_iff {V K : Type*} {G : SimpleGraph V}
    (c : G.EdgeLabeling K) (φ : G ≃g G) :
    (ofEdgeColoring c).PreservedBy φ ↔ c.PreservedBy φ :=
  ⟨fun ⟨_, he⟩ ↦ he, fun h ↦ ⟨fun _ ↦ rfl, h⟩⟩

/-- An edge labeling is distinguishing as a total coloring iff it is edge-distinguishing. -/
theorem isDistinguishing_ofEdgeColoring_iff {V K : Type*} {G : SimpleGraph V}
    (c : G.EdgeLabeling K) : (ofEdgeColoring c).IsDistinguishing ↔ c.IsDistinguishing := by
  simp only [isDistinguishing_iff, preservedBy_ofEdgeColoring_iff,
    EdgeLabeling.isDistinguishing_def]

end TotalColoring

end TotalColorings

/-! ### 2. Quotient Layer Liftings, Cross-Edge Slices, and Induced Colorings -/

section QuotientSlices

variable {ι : Type*} {V : ι → Type*}

private lemma restrict_insertQuotientCoord {i : ι} (u : V i)
    (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (fun j : {j : ι // j ≠ i} ↦ insertQuotientCoord u y j.1) = y :=
  funext fun j ↦ insertQuotientCoord_ne u y j.2

/-- Lifting of a quotient automorphism `α` to `quotientLayer G i u ≃g quotientLayer G i u'`. -/
noncomputable def quotientLayerLift (G : ∀ i, SimpleGraph (V i)) (i : ι) (u u' : V i)
    (α : quotientGraph G i ≃g quotientGraph G i) : quotientLayer G i u ≃g quotientLayer G i u' :=
  ((quotientLayerIso G i u).symm.trans α).trans (quotientLayerIso G i u')

lemma quotientLayerLift_def (G : ∀ i, SimpleGraph (V i)) (i : ι) (u u' : V i)
    (α : quotientGraph G i ≃g quotientGraph G i) : quotientLayerLift G i u u' α =
      ((quotientLayerIso G i u).symm.trans α).trans (quotientLayerIso G i u') := rfl

/-- Evaluation of `quotientLayerLift` on an image of `quotientLayerIso`. -/
@[grind =] theorem quotientLayerLift_quotientLayerIso (G : ∀ i, SimpleGraph (V i))
    (i : ι) (u u' : V i) (α : quotientGraph G i ≃g quotientGraph G i)
    (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (quotientLayerLift G i u u' α (quotientLayerIso G i u y)).1 =
      insertQuotientCoord u' (α y) := by simp [quotientLayerLift_def]

@[simp, grind =] theorem quotientLayerLift_apply (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (u u' : V i) (α : quotientGraph G i ≃g quotientGraph G i) (x : quotientLayerSet i u) :
    (quotientLayerLift G i u u' α x).1 =
      insertQuotientCoord u' (α (fun j : {j : ι // j ≠ i} ↦ x.1 j.1)) := rfl

@[simp, grind =] theorem quotientLayerLift_symm_apply (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (u u' : V i) (α : quotientGraph G i ≃g quotientGraph G i) (x : quotientLayerSet i u') :
    ((quotientLayerLift G i u u' α).symm x).1 =
      insertQuotientCoord u (α.symm (fun j : {j : ι // j ≠ i} ↦ x.1 j.1)) := rfl

/-- Generalized lifting of `η : quotientGraph G i ≃g quotientGraph G j` between quotient layers
of distinct coordinates. -/
noncomputable def quotientLayerLiftBetween (G : ∀ i, SimpleGraph (V i)) {i j : ι}
    (u : V i) (u' : V j) (η : quotientGraph G i ≃g quotientGraph G j) :
    quotientLayer G i u ≃g quotientLayer G j u' :=
  ((quotientLayerIso G i u).symm.trans η).trans (quotientLayerIso G j u')

@[simp, grind =] theorem quotientLayerLiftBetween_apply (G : ∀ i, SimpleGraph (V i)) {i j : ι}
    (u : V i) (u' : V j) (η : quotientGraph G i ≃g quotientGraph G j)
    (x : quotientLayerSet i u) : (quotientLayerLiftBetween G u u' η x).1 =
      insertQuotientCoord u' (η (fun r : {r : ι // r ≠ i} ↦ x.1 r.1)) := rfl

/-- Total coloring $\check{Q}_i^u$ induced on `quotientLayer G i u` by pulling back `f`. -/
def inducedQuotientLayerColoring {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι) (u : V i) :
    TotalColoring (quotientLayer G i u) K_V K_E :=
  f.pullback (SimpleGraph.Embedding.induce (quotientLayerSet i u)).toHom

lemma inducedQuotientLayerColoring_def {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι) (u : V i) :
    inducedQuotientLayerColoring f i u =
      f.pullback (SimpleGraph.Embedding.induce (quotientLayerSet i u)).toHom := rfl

@[simp, grind =] theorem inducedQuotientLayerColoring_vertColor
    {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι) (u : V i)
    (x : quotientLayerSet i u) : (inducedQuotientLayerColoring f i u).vertColor x =
      f.vertColor x.1 := rfl

@[simp, grind =] theorem inducedQuotientLayerColoring_edgeColor
    {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι) (u : V i)
    (e : (quotientLayer G i u).edgeSet) : (inducedQuotientLayerColoring f i u).edgeColor e =
      f.edgeColor ((SimpleGraph.Embedding.induce (quotientLayerSet i u)).toHom.mapEdgeSet e) := rfl

/-- Cross-edge in `SimpleGraph.piBoxProd G` placing `y` off coordinate `i` and `e` at `i`. -/
noncomputable def crossEdgeOfQuotient (G : ∀ i, SimpleGraph (V i)) (i : ι) (e : (G i).edgeSet)
    (y : ∀ j : {j : ι // j ≠ i}, V j.1) : (SimpleGraph.piBoxProd G).edgeSet :=
  ⟨e.1.map (fun u ↦ insertQuotientCoord u y), by
    rcases e with ⟨ed, hed⟩
    induction ed using Sym2.inductionOn with
    | _ u v => exact ⟨i, by simpa using hed, fun j hj ↦ by simp [hj]⟩⟩

@[simp, grind =] theorem crossEdgeOfQuotient_coe (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (e : (G i).edgeSet) (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (crossEdgeOfQuotient G i e y).1 = e.1.map (fun u ↦ insertQuotientCoord u y) := rfl

@[simp] theorem crossEdgeOfQuotient_mk (G : ∀ i, SimpleGraph (V i)) (i : ι) {u v : V i}
    (huv : (G i).Adj u v) (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (crossEdgeOfQuotient G i ⟨s(u, v), huv⟩ y).1 =
      s(insertQuotientCoord u y, insertQuotientCoord v y) := rfl

/-- The cross-edge map `crossEdgeOfQuotient G i e` is injective in `y`. -/
theorem crossEdgeOfQuotient_injective (G : ∀ i, SimpleGraph (V i)) (i : ι) (e : (G i).edgeSet) :
    Function.Injective (crossEdgeOfQuotient G i e) := by
  rcases e with ⟨ed, hed⟩; revert hed
  induction ed using Sym2.inductionOn with
  | _ u v =>
    intro _ y₁ y₂ heq; have hsym := congrArg Subtype.val heq
    simp only [crossEdgeOfQuotient_coe, Sym2.map_mk, Sym2.eq_iff] at hsym
    rcases hsym with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (insertQuotientCoord_inj.mp h1).2

/-- Joint injectivity of `crossEdgeOfQuotient`. -/
theorem crossEdgeOfQuotient_eq_iff (G : ∀ i, SimpleGraph (V i)) (i : ι)
    {e₁ e₂ : (G i).edgeSet} {y₁ y₂ : ∀ j : {j : ι // j ≠ i}, V j.1} :
    crossEdgeOfQuotient G i e₁ y₁ = crossEdgeOfQuotient G i e₂ y₂ ↔ e₁ = e₂ ∧ y₁ = y₂ := by
  refine ⟨?_, fun ⟨he, hy⟩ ↦ by rw [he, hy]⟩
  rcases e₁ with ⟨ed₁, hed₁⟩; rcases e₂ with ⟨ed₂, hed₂⟩; revert hed₁ hed₂
  induction ed₁ using Sym2.inductionOn with
  | _ u₁ v₁ =>
    induction ed₂ using Sym2.inductionOn with
    | _ u₂ v₂ =>
      intro _ _ heq; have hsym := congrArg Subtype.val heq
      simp only [crossEdgeOfQuotient_coe, Sym2.map_mk, Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨hu, hy⟩ := insertQuotientCoord_inj.mp h1
        obtain ⟨hv, _⟩ := insertQuotientCoord_inj.mp h2
        exact ⟨Subtype.ext (Sym2.eq_iff.mpr (Or.inl ⟨hu, hv⟩)), hy⟩
      · obtain ⟨hu, hy⟩ := insertQuotientCoord_inj.mp h1
        obtain ⟨hv, _⟩ := insertQuotientCoord_inj.mp h2
        exact ⟨Subtype.ext (Sym2.eq_iff.mpr (Or.inr ⟨hu, hv⟩)), hy⟩

/-- Vertex set of the cross-edge slice graph $\overline{Q_i^e}$. -/
noncomputable def crossEdgeSliceSet (G : ∀ i, SimpleGraph (V i)) (i : ι) (e : (G i).edgeSet) :
    Set (SimpleGraph.piBoxProd G).edgeSet := Set.range (crossEdgeOfQuotient G i e)

lemma crossEdgeSliceSet_def (G : ∀ i, SimpleGraph (V i)) (i : ι) (e : (G i).edgeSet) :
    crossEdgeSliceSet G i e = Set.range (crossEdgeOfQuotient G i e) := rfl

@[simp, grind =] theorem mem_crossEdgeSliceSet_iff (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (e : (G i).edgeSet) (E : (SimpleGraph.piBoxProd G).edgeSet) :
    E ∈ crossEdgeSliceSet G i e ↔ ∃ y, crossEdgeOfQuotient G i e y = E := Iff.rfl

/-- Cross-edge slice graph $\overline{Q_i^e}$ on `crossEdgeSliceSet G i e`. -/
noncomputable def crossEdgeSliceGraph (G : ∀ i, SimpleGraph (V i)) (i : ι) (e : (G i).edgeSet) :
    SimpleGraph (crossEdgeSliceSet G i e) where
  Adj E₁ E₂ := ∃ y₁ y₂ : ∀ j : {j : ι // j ≠ i}, V j.1,
    crossEdgeOfQuotient G i e y₁ = E₁.1 ∧ crossEdgeOfQuotient G i e y₂ = E₂.1 ∧
      (quotientGraph G i).Adj y₁ y₂
  symm.symm _ _ := fun ⟨y₁, y₂, h1, h2, hadj⟩ ↦ ⟨y₂, y₁, h2, h1, hadj.symm⟩
  loopless.irrefl _ := fun ⟨y₁, _, h1, h2, hadj⟩ ↦ by
    obtain rfl := crossEdgeOfQuotient_injective G i e (h1.trans h2.symm)
    exact (quotientGraph G i).loopless.irrefl y₁ hadj

@[simp, grind =] theorem crossEdgeSliceGraph_adj (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (e : (G i).edgeSet) (E₁ E₂ : crossEdgeSliceSet G i e) :
    (crossEdgeSliceGraph G i e).Adj E₁ E₂ ↔
      ∃ y₁ y₂, crossEdgeOfQuotient G i e y₁ = E₁.1 ∧ crossEdgeOfQuotient G i e y₂ = E₂.1 ∧
        (quotientGraph G i).Adj y₁ y₂ := Iff.rfl

/-- Canonical isomorphism $Q_i \simeq_g \overline{Q_i^e}$. -/
noncomputable def crossEdgeSliceIso (G : ∀ i, SimpleGraph (V i)) (i : ι) (e : (G i).edgeSet) :
    quotientGraph G i ≃g crossEdgeSliceGraph G i e where
  toEquiv := Equiv.ofBijective (Set.rangeFactorization (crossEdgeOfQuotient G i e))
    ⟨fun _ _ h ↦ crossEdgeOfQuotient_injective G i e (congrArg Subtype.val h),
      Set.rangeFactorization_surjective⟩
  map_rel_iff' {y₁ y₂} := by
    refine ⟨fun ⟨z₁, z₂, h1, h2, hadj⟩ ↦ ?_, fun hadj ↦ ⟨y₁, y₂, rfl, rfl, hadj⟩⟩
    obtain rfl := crossEdgeOfQuotient_injective G i e h1
    obtain rfl := crossEdgeOfQuotient_injective G i e h2; exact hadj

@[simp, grind =] theorem crossEdgeSliceIso_apply (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (e : (G i).edgeSet) (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (crossEdgeSliceIso G i e y).1 = crossEdgeOfQuotient G i e y := rfl

/-- Lifting of `α : quotientGraph G i ≃g quotientGraph G i` between cross-edge slices. -/
noncomputable def crossEdgeSliceLift (G : ∀ i, SimpleGraph (V i)) (i : ι)
    (e e' : (G i).edgeSet) (α : quotientGraph G i ≃g quotientGraph G i) :
    crossEdgeSliceGraph G i e ≃g crossEdgeSliceGraph G i e' :=
  ((crossEdgeSliceIso G i e).symm.trans α).trans (crossEdgeSliceIso G i e')

lemma crossEdgeSliceLift_def (G : ∀ i, SimpleGraph (V i)) (i : ι) (e e' : (G i).edgeSet)
    (α : quotientGraph G i ≃g quotientGraph G i) : crossEdgeSliceLift G i e e' α =
      ((crossEdgeSliceIso G i e).symm.trans α).trans (crossEdgeSliceIso G i e') := rfl

@[simp, grind =] theorem crossEdgeSliceLift_crossEdgeSliceIso (G : ∀ i, SimpleGraph (V i))
    (i : ι) (e e' : (G i).edgeSet) (α : quotientGraph G i ≃g quotientGraph G i)
    (y : ∀ j : {j : ι // j ≠ i}, V j.1) :
    (crossEdgeSliceLift G i e e' α (crossEdgeSliceIso G i e y)).1 =
      crossEdgeOfQuotient G i e' (α y) := by simp [crossEdgeSliceLift_def]

/-- Generalized lifting of `η : quotientGraph G i ≃g quotientGraph G j` between cross-edge slices
of distinct factors. -/
noncomputable def crossEdgeSliceLiftBetween (G : ∀ i, SimpleGraph (V i)) {i j : ι}
    (e : (G i).edgeSet) (e' : (G j).edgeSet) (η : quotientGraph G i ≃g quotientGraph G j) :
    crossEdgeSliceGraph G i e ≃g crossEdgeSliceGraph G j e' :=
  ((crossEdgeSliceIso G i e).symm.trans η).trans (crossEdgeSliceIso G j e')

@[simp, grind =] theorem crossEdgeSliceLiftBetween_crossEdgeSliceIso (G : ∀ i, SimpleGraph (V i))
    {i j : ι} (e : (G i).edgeSet) (e' : (G j).edgeSet) (η : quotientGraph G i ≃g quotientGraph G j)
    (y : ∀ r : {r : ι // r ≠ i}, V r.1) :
    (crossEdgeSliceLiftBetween G e e' η (crossEdgeSliceIso G i e y)).1 =
      crossEdgeOfQuotient G j e' (η y) := by simp [crossEdgeSliceLiftBetween]

/-- Vertex coloring $\hat{\overline{Q_i^e}}$ induced on `crossEdgeSliceSet G i e` by
`f.edgeColor`. -/
def inducedCrossEdgeColoring {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι) (e : (G i).edgeSet) :
    crossEdgeSliceSet G i e → K_E := fun E ↦ f.edgeColor E.1

@[simp, grind =] theorem inducedCrossEdgeColoring_apply {G : ∀ i, SimpleGraph (V i)}
    {K_V K_E : Type*} (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (e : (G i).edgeSet) (E : crossEdgeSliceSet G i e) :
    inducedCrossEdgeColoring f i e E = f.edgeColor E.1 := rfl

end QuotientSlices

/-! ### 3. Alpha-Equivalence and Holographic Equivalences -/

section AlphaAndHolographicEquiv

variable {ι : Type*} {V : ι → Type*}

/-- Directed $\alpha$-equivalence on quotient layers: `quotientLayerLift G i u u' α` preserves the
induced total coloring. -/
def IsDirectedAlphaEquivLayer {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) : Prop :=
  (inducedQuotientLayerColoring f i u).IsoPreserves
    (inducedQuotientLayerColoring f i u') (quotientLayerLift G i u u' α)

lemma isDirectedAlphaEquivLayer_def {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) :
    IsDirectedAlphaEquivLayer f i α u u' = (inducedQuotientLayerColoring f i u).IsoPreserves
      (inducedQuotientLayerColoring f i u') (quotientLayerLift G i u u' α) := rfl

theorem isDirectedAlphaEquivLayer_iff {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) :
    IsDirectedAlphaEquivLayer f i α u u' ↔
      (∀ y : ∀ j : {j : ι // j ≠ i}, V j.1,
          f.vertColor (insertQuotientCoord u' (α y)) = f.vertColor (insertQuotientCoord u y)) ∧
        (∀ (e : (quotientLayer G i u).edgeSet),
          f.edgeColor ((SimpleGraph.Embedding.induce (quotientLayerSet i u')).toHom.mapEdgeSet
            ((quotientLayerLift G i u u' α).toHom.mapEdgeSet e)) =
          f.edgeColor ((SimpleGraph.Embedding.induce (quotientLayerSet i u)).toHom.mapEdgeSet
            e)) := by
  rw [isDirectedAlphaEquivLayer_def, TotalColoring.isoPreserves_iff]
  refine and_congr ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩ Iff.rfl
  · simpa [restrict_insertQuotientCoord] using h (quotientLayerIso G i u y)
  · have h1 := h (fun j ↦ x.1 j.1)
    have hx : insertQuotientCoord u (fun j : {j : ι // j ≠ i} ↦ x.1 j.1) = x.1 := by
      ext j; by_cases hj : j = i
      · subst hj; simp [mem_quotientLayerSet_iff.mp x.2]
      · simp [hj]
    simpa [hx] using h1

/-- Literal symmetric $\alpha$-equivalence on quotient layers: directed equivalence via `α` or
`α.symm`. -/
def IsAlphaEquivLayer {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) : Prop :=
  IsDirectedAlphaEquivLayer f i α u u' ∨ IsDirectedAlphaEquivLayer f i α.symm u u'

lemma isAlphaEquivLayer_def {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) : IsAlphaEquivLayer f i α u u' =
      (IsDirectedAlphaEquivLayer f i α u u' ∨ IsDirectedAlphaEquivLayer f i α.symm u u') := rfl

@[simp, grind =] theorem isAlphaEquivLayer_iff {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) : IsAlphaEquivLayer f i α u u' ↔
      IsDirectedAlphaEquivLayer f i α u u' ∨ IsDirectedAlphaEquivLayer f i α.symm u u' := Iff.rfl

/-- Directed $\alpha$-equivalence on cross-edge slices: `crossEdgeSliceLift G i e e' α` preserves
`inducedCrossEdgeColoring`. -/
def IsDirectedAlphaEquivEdge {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) : Prop :=
  ∀ E : crossEdgeSliceSet G i e, inducedCrossEdgeColoring f i e'
    (crossEdgeSliceLift G i e e' α E) = inducedCrossEdgeColoring f i e E

lemma isDirectedAlphaEquivEdge_def {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) :
    IsDirectedAlphaEquivEdge f i α e e' = (∀ E : crossEdgeSliceSet G i e,
      inducedCrossEdgeColoring f i e' (crossEdgeSliceLift G i e e' α E) =
        inducedCrossEdgeColoring f i e E) := rfl

theorem isDirectedAlphaEquivEdge_iff {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) :
    IsDirectedAlphaEquivEdge f i α e e' ↔ ∀ y : ∀ j : {j : ι // j ≠ i}, V j.1,
      f.edgeColor (crossEdgeOfQuotient G i e' (α y)) =
        f.edgeColor (crossEdgeOfQuotient G i e y) := by
  rw [isDirectedAlphaEquivEdge_def]
  refine ⟨fun h y ↦ by simpa using h (crossEdgeSliceIso G i e y), fun h E ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (crossEdgeSliceIso G i e).surjective E; simpa using h y

/-- Literal symmetric $\alpha$-equivalence on cross-edge slices: directed equivalence via `α` or
`α.symm`. -/
def IsAlphaEquivEdge {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) : Prop :=
  IsDirectedAlphaEquivEdge f i α e e' ∨ IsDirectedAlphaEquivEdge f i α.symm e e'

lemma isAlphaEquivEdge_def {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) :
    IsAlphaEquivEdge f i α e e' =
      (IsDirectedAlphaEquivEdge f i α e e' ∨ IsDirectedAlphaEquivEdge f i α.symm e e') := rfl

@[simp, grind =] theorem isAlphaEquivEdge_iff {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) :
    IsAlphaEquivEdge f i α e e' ↔
      IsDirectedAlphaEquivEdge f i α e e' ∨ IsDirectedAlphaEquivEdge f i α.symm e e' := Iff.rfl

/-- Un-coordinated holographic equivalence $G_i^f \simeq G_j^f$. -/
def AreHolographicEquiv {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i j : ι) : Prop :=
  ∃ β : G i ≃g G j,
    (∀ u : V i, ∃ φ : quotientLayer G i u ≃g quotientLayer G j (β u),
      (inducedQuotientLayerColoring f i u).IsoPreserves
        (inducedQuotientLayerColoring f j (β u)) φ) ∧
    (∀ e : (G i).edgeSet, ∃ ϑ : crossEdgeSliceGraph G i e ≃g
        crossEdgeSliceGraph G j (β.toHom.mapEdgeSet e),
      ∀ E : crossEdgeSliceSet G i e, inducedCrossEdgeColoring f j
        (β.toHom.mapEdgeSet e) (ϑ E) = inducedCrossEdgeColoring f i e E)

lemma areHolographicEquiv_def {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i j : ι) :
    AreHolographicEquiv f i j = (∃ β : G i ≃g G j,
      (∀ u : V i, ∃ φ : quotientLayer G i u ≃g quotientLayer G j (β u),
        (inducedQuotientLayerColoring f i u).IsoPreserves
          (inducedQuotientLayerColoring f j (β u)) φ) ∧
      (∀ e : (G i).edgeSet, ∃ ϑ : crossEdgeSliceGraph G i e ≃g
          crossEdgeSliceGraph G j (β.toHom.mapEdgeSet e),
        ∀ E : crossEdgeSliceSet G i e, inducedCrossEdgeColoring f j
          (β.toHom.mapEdgeSet e) (ϑ E) = inducedCrossEdgeColoring f i e E)) := rfl

/-- Coordinated holographic equivalence between factors `i` and `j` via a uniform quotient
isomorphism `η : quotientGraph G i ≃g quotientGraph G j`. -/
def AreCoordinatedHolographicEquiv {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i j : ι) : Prop :=
  ∃ (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j),
    (∀ u : V i, (inducedQuotientLayerColoring f i u).IsoPreserves
      (inducedQuotientLayerColoring f j (β u)) (quotientLayerLiftBetween G u (β u) η)) ∧
    (∀ e : (G i).edgeSet, ∀ E : crossEdgeSliceSet G i e, inducedCrossEdgeColoring f j
      (β.toHom.mapEdgeSet e) (crossEdgeSliceLiftBetween G e (β.toHom.mapEdgeSet e) η E) =
      inducedCrossEdgeColoring f i e E)

lemma areCoordinatedHolographicEquiv_def {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i j : ι) :
    AreCoordinatedHolographicEquiv f i j =
      (∃ (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j),
        (∀ u : V i, (inducedQuotientLayerColoring f i u).IsoPreserves
          (inducedQuotientLayerColoring f j (β u)) (quotientLayerLiftBetween G u (β u) η)) ∧
        (∀ e : (G i).edgeSet, ∀ E : crossEdgeSliceSet G i e, inducedCrossEdgeColoring f j
          (β.toHom.mapEdgeSet e) (crossEdgeSliceLiftBetween G e (β.toHom.mapEdgeSet e) η E) =
          inducedCrossEdgeColoring f i e E)) := rfl

/-- Coordinated holographic equivalence implies un-coordinated holographic equivalence. -/
theorem AreCoordinatedHolographicEquiv.areHolographicEquiv {G : ∀ i, SimpleGraph (V i)}
    {K_V K_E : Type*} {f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E} {i j : ι}
    (h : AreCoordinatedHolographicEquiv f i j) : AreHolographicEquiv f i j := by
  obtain ⟨β, η, hvert, hedge⟩ := h
  exact ⟨β, fun u ↦ ⟨quotientLayerLiftBetween G u (β u) η, hvert u⟩,
    fun e ↦ ⟨crossEdgeSliceLiftBetween G e (β.toHom.mapEdgeSet e) η, hedge e⟩⟩

end AlphaAndHolographicEquiv

/-! ### 4. Holographic Characterization of Distinguishing Colorings -/

section Characterization

/-- Automorphism of `SimpleGraph.piBoxProd G` induced by `β : G i ≃g G j` and
`η : quotientGraph G i ≃g quotientGraph G j`. -/
noncomputable def factorQuotientAut {ι : Type*} {V : ι → Type*}
    (G : ∀ r, SimpleGraph (V r)) {i j : ι} (β : G i ≃g G j)
    (η : quotientGraph G i ≃g quotientGraph G j) :
    SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G :=
  ((piBoxProdIsoFactorBoxQuotient G i).trans (Iso.boxProdCongr β η)).trans
    (piBoxProdIsoFactorBoxQuotient G j).symm

@[simp] theorem factorQuotientAut_insertQuotientCoord {ι : Type*} {V : ι → Type*}
    (G : ∀ r, SimpleGraph (V r)) {i j : ι} (β : G i ≃g G j)
    (η : quotientGraph G i ≃g quotientGraph G j) (u : V i) (y : ∀ r : {r : ι // r ≠ i}, V r.1) :
    factorQuotientAut G β η (insertQuotientCoord u y) = insertQuotientCoord (β u) (η y) := by
  simp [factorQuotientAut, piBoxProdIsoFactorBoxQuotient_apply,
    piBoxProdIsoFactorBoxQuotient_symm_apply, restrict_insertQuotientCoord]

theorem factorQuotientAut_apply {ι : Type*} {V : ι → Type*} (G : ∀ r, SimpleGraph (V r))
    {i j : ι} (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j) (x : ∀ r, V r) :
    factorQuotientAut G β η x =
      insertQuotientCoord (β (x i)) (η (fun r : {r : ι // r ≠ i} ↦ x r.1)) := by
  simp [factorQuotientAut, piBoxProdIsoFactorBoxQuotient_apply,
    piBoxProdIsoFactorBoxQuotient_symm_apply]

private lemma factorQuotientAut_mapEdgeSet_crossEdge {ι : Type*} {V : ι → Type*}
    (G : ∀ r, SimpleGraph (V r)) {i j : ι} (β : G i ≃g G j)
    (η : quotientGraph G i ≃g quotientGraph G j) (e : (G i).edgeSet)
    (y : ∀ r : {r : ι // r ≠ i}, V r.1) :
    (factorQuotientAut G β η).toHom.mapEdgeSet (crossEdgeOfQuotient G i e y) =
      crossEdgeOfQuotient G j (β.toHom.mapEdgeSet e) (η y) := by
  ext1; rcases e with ⟨ed, hed⟩; revert hed
  induction ed using Sym2.inductionOn with
  | _ u v => intro _; simp [Hom.mapEdgeSet, crossEdgeOfQuotient_coe]

private lemma piBoxProd_adj_cases {ι : Type*} {V : ι → Type*} {G : ∀ r, SimpleGraph (V r)}
    (i : ι) {x₁ x₂ : ∀ r, V r} (hadj : (SimpleGraph.piBoxProd G).Adj x₁ x₂) :
    (x₁ i = x₂ i ∧ (quotientGraph G i).Adj (fun r : {r : ι // r ≠ i} ↦ x₁ r.1)
      (fun r : {r : ι // r ≠ i} ↦ x₂ r.1)) ∨
    ((G i).Adj (x₁ i) (x₂ i) ∧ ∀ r : {r : ι // r ≠ i}, x₁ r.1 = x₂ r.1) := by
  rw [piBoxProd_adj] at hadj; rcases hadj with ⟨r, hr, heq⟩
  by_cases hri : r = i
  · subst hri; exact Or.inr ⟨hr, fun k ↦ heq k.1 k.2⟩
  · refine Or.inl ⟨heq i (Ne.symm hri), ?_⟩
    rw [quotientGraph_adj]; exact ⟨⟨r, hri⟩, hr, fun k hkr ↦ heq k.1 (fun h ↦ hkr (Subtype.ext h))⟩

private lemma factorQuotientAut_layer_eq {ι : Type*} {V : ι → Type*} (G : ∀ r, SimpleGraph (V r))
    {i j : ι} (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j) (u : V i)
    (x : quotientLayerSet i u) :
    factorQuotientAut G β η x.1 = (quotientLayerLiftBetween G u (β u) η x).1 := by
  rw [factorQuotientAut_apply, mem_quotientLayerSet_iff.mp x.2, quotientLayerLiftBetween_apply]

/-- An automorphism `factorQuotientAut G β η` preserves `f` iff `(β, η)` witnesses coordinated
preservation across all quotient layers and cross-edge slices of factor `i`. -/
theorem preservedBy_factorQuotientAut_iff {ι : Type*} {V : ι → Type*}
    {G : ∀ r, SimpleGraph (V r)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) {i j : ι}
    (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j) :
    f.PreservedBy (factorQuotientAut G β η) ↔
      (∀ u : V i, (inducedQuotientLayerColoring f i u).IsoPreserves
        (inducedQuotientLayerColoring f j (β u)) (quotientLayerLiftBetween G u (β u) η)) ∧
      (∀ e : (G i).edgeSet, ∀ E : crossEdgeSliceSet G i e, inducedCrossEdgeColoring f j
        (β.toHom.mapEdgeSet e) (crossEdgeSliceLiftBetween G e (β.toHom.mapEdgeSet e) η E) =
        inducedCrossEdgeColoring f i e E) := by
  constructor
  · intro ⟨hvert, hedge⟩
    refine ⟨fun u ↦ ⟨fun x ↦ ?_, fun edge ↦ ?_⟩, fun e E ↦ ?_⟩
    · simpa [factorQuotientAut_layer_eq] using hvert x.1
    · rcases edge with ⟨ed, hed⟩
      induction ed using Sym2.inductionOn with
      | _ x₁ x₂ =>
        have hcomp : (SimpleGraph.Embedding.induce (quotientLayerSet j (β u))).toHom.mapEdgeSet
            ((quotientLayerLiftBetween G u (β u) η).toHom.mapEdgeSet ⟨s(x₁, x₂), hed⟩) =
            (factorQuotientAut G β η).toHom.mapEdgeSet ((SimpleGraph.Embedding.induce
              (quotientLayerSet i u)).toHom.mapEdgeSet ⟨s(x₁, x₂), hed⟩) := by
          ext1; simp [Hom.mapEdgeSet, factorQuotientAut_layer_eq]
        rw [inducedQuotientLayerColoring_edgeColor, inducedQuotientLayerColoring_edgeColor, hcomp]
        exact hedge ((SimpleGraph.Embedding.induce (quotientLayerSet i u)).toHom.mapEdgeSet
          ⟨s(x₁, x₂), hed⟩)
    · obtain ⟨y, rfl⟩ := (crossEdgeSliceIso G i e).surjective E
      simpa [inducedCrossEdgeColoring_apply, factorQuotientAut_mapEdgeSet_crossEdge] using
        hedge (crossEdgeOfQuotient G i e y)
  · rintro ⟨hvert, hedge⟩
    refine ⟨fun x ↦ ?_, fun edge ↦ ?_⟩
    · have h1 := (hvert (x i)).1 ⟨x, rfl⟩
      simpa [factorQuotientAut_layer_eq G β η (x i) ⟨x, rfl⟩] using h1
    · rcases edge with ⟨ed, hed⟩
      induction ed using Sym2.inductionOn with
      | _ x₁ x₂ =>
        rcases piBoxProd_adj_cases i hed with ⟨hi_eq, _⟩ | ⟨hi_adj, hq_eq⟩
        · have hx₁ : x₁ ∈ quotientLayerSet i (x₁ i) := rfl
          have hx₂ : x₂ ∈ quotientLayerSet i (x₁ i) := hi_eq.symm
          let e₁ : (quotientLayer G i (x₁ i)).edgeSet := ⟨s(⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩), hed⟩
          have h2 := (hvert (x₁ i)).2 e₁
          rw [inducedQuotientLayerColoring_edgeColor, inducedQuotientLayerColoring_edgeColor] at h2
          have hL : (SimpleGraph.Embedding.induce
              (quotientLayerSet j (β (x₁ i)))).toHom.mapEdgeSet
              ((quotientLayerLiftBetween G (x₁ i) (β (x₁ i)) η).toHom.mapEdgeSet e₁) =
              (factorQuotientAut G β η).toHom.mapEdgeSet ⟨s(x₁, x₂), hed⟩ := by
            ext1; simp [e₁, Hom.mapEdgeSet, ← factorQuotientAut_layer_eq G β η (x₁ i) ⟨x₁, hx₁⟩,
              ← factorQuotientAut_layer_eq G β η (x₁ i) ⟨x₂, hx₂⟩]
          have hR : (SimpleGraph.Embedding.induce (quotientLayerSet i (x₁ i))).toHom.mapEdgeSet
              e₁ = ⟨s(x₁, x₂), hed⟩ := by ext1; simp [e₁, Hom.mapEdgeSet]
          rwa [hL, hR] at h2
        · let y : ∀ r : {r : ι // r ≠ i}, V r.1 := fun r ↦ x₁ r.1
          have hx₁ : x₁ = insertQuotientCoord (x₁ i) y := (insertQuotientCoord_restrict i x₁).symm
          have hx₂ : x₂ = insertQuotientCoord (x₂ i) y := by
            ext r; by_cases hr : r = i; · subst hr; simp
            · rw [insertQuotientCoord_ne _ _ hr]; exact (hq_eq ⟨r, hr⟩).symm
          have hcross : (⟨s(x₁, x₂), hed⟩ : (SimpleGraph.piBoxProd G).edgeSet) =
              crossEdgeOfQuotient G i ⟨s(x₁ i, x₂ i), hi_adj⟩ y := by
            ext1; simp only [crossEdgeOfQuotient_coe, Sym2.map_mk]; rw [← hx₁, ← hx₂]
          have h3 := hedge ⟨s(x₁ i, x₂ i), hi_adj⟩ (crossEdgeSliceIso G i _ y)
          simp only [inducedCrossEdgeColoring_apply, crossEdgeSliceLiftBetween_crossEdgeSliceIso,
            crossEdgeSliceIso_apply] at h3
          rw [hcross, factorQuotientAut_mapEdgeSet_crossEdge]; exact h3

/-- Specializing `preservedBy_factorQuotientAut_iff` to `j = i` gives directed
$\alpha$-equivalence for all vertices and edges. -/
theorem preservedBy_factorQuotientAut_self_iff {ι : Type*} {V : ι → Type*}
    {G : ∀ r, SimpleGraph (V r)} {K_V K_E : Type*}
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) (i : ι)
    (β : G i ≃g G i) (α : quotientGraph G i ≃g quotientGraph G i) :
    f.PreservedBy (factorQuotientAut G β α) ↔
      (∀ v : V i, IsDirectedAlphaEquivLayer f i α v (β v)) ∧
      (∀ e : (G i).edgeSet, IsDirectedAlphaEquivEdge f i α e (β.toHom.mapEdgeSet e)) := by
  rw [preservedBy_factorQuotientAut_iff]
  refine and_congr Iff.rfl (forall_congr' fun e ↦ ?_)
  rw [isDirectedAlphaEquivEdge_iff]
  refine ⟨fun h y ↦ by simpa using h (crossEdgeSliceIso G i e y), fun h E ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (crossEdgeSliceIso G i e).surjective E; simpa using h y

private theorem not_isDistinguishing_of_areCoordinatedHolographicEquiv
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    {f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E} (hpG : ∀ i, IsCartesianPrime (G i))
    {i j : Fin k} (hji : j ≠ i) (hcoord : AreCoordinatedHolographicEquiv f i j) :
    ¬ f.IsDistinguishing := by
  intro hf; obtain ⟨β, η, hvert, hedge⟩ := hcoord
  have hφ1 := hf _ ((preservedBy_factorQuotientAut_iff f β η).mpr ⟨hvert, hedge⟩)
  obtain ⟨u₁, u₂, hu⟩ := (hpG i).nontrivial
  let y : ∀ r : {r : Fin k // r ≠ i}, V r.1 := fun r ↦
    Classical.choice (hpG r.1).nontrivial.to_nonempty
  have hc₁ : (η y) ⟨i, hji.symm⟩ = u₁ := by
    simpa [insertQuotientCoord_ne _ _ hji.symm] using
      congr_fun (DFunLike.congr_fun hφ1 (insertQuotientCoord u₁ y)) i
  have hc₂ : (η y) ⟨i, hji.symm⟩ = u₂ := by
    simpa [insertQuotientCoord_ne _ _ hji.symm] using
      congr_fun (DFunLike.congr_fun hφ1 (insertQuotientCoord u₂ y)) i
  exact hu (hc₁.symm.trans hc₂)

private theorem not_isDistinguishing_of_directedAlphaEquiv
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    {f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E} (hpG : ∀ i, IsCartesianPrime (G i))
    {i : Fin k} {α : quotientGraph G i ≃g quotientGraph G i} {β : G i ≃g G i} (hβ : β ≠ 1)
    (hvert : ∀ v : V i, IsDirectedAlphaEquivLayer f i α v (β v))
    (hedge : ∀ e : (G i).edgeSet, IsDirectedAlphaEquivEdge f i α e (β.toHom.mapEdgeSet e)) :
    ¬ f.IsDistinguishing := by
  intro hf; have hφ1 := hf _ ((preservedBy_factorQuotientAut_self_iff f i β α).mpr ⟨hvert, hedge⟩)
  let y : ∀ r : {r : Fin k // r ≠ i}, V r.1 := fun r ↦
    Classical.choice (hpG r.1).nontrivial.to_nonempty
  apply hβ; ext u; simpa using congr_fun (DFunLike.congr_fun hφ1 (insertQuotientCoord u y)) i

private def castV {k : ℕ} {V : Fin k → Type*} {a b : Fin k} (h : a = b) (x : V a) : V b := h ▸ x

private lemma subtype_fun_castV {k : ℕ} {V : Fin k → Type*} {P : Fin k → Prop}
    (y : ∀ s : Subtype P, V s.1) {a : Fin k} (ha : P a) (r : Subtype P) (h : a = r.1) :
    castV h (y ⟨a, ha⟩) = y r := by subst h; rfl

private lemma right_inv_cast {k : ℕ} {V : Fin k → Type*} {G : ∀ r, SimpleGraph (V r)}
    (π : Equiv.Perm (Fin k)) (ψ : ∀ r : Fin k, G (π r) ≃g G r) {j : Fin k}
    (z : ∀ s : {s : Fin k // s ≠ j}, V s.1) (r r' : {s : Fin k // s ≠ j}) (hr : r' = r)
    (hπ : π r'.1 = π r.1) : ψ r.1 (castV hπ ((ψ r'.1).symm (z r'))) = z r := by
  cases hr; exact (ψ _).apply_symm_apply _

private lemma inv_sub_ne {k : ℕ} {π : Equiv.Perm (Fin k)} {i j : Fin k} (hij : π j = i)
    {r : Fin k} (hr : r ≠ i) : π.symm r ≠ j :=
  fun h ↦ hr ((π.apply_symm_apply r).symm.trans ((congrArg π h).trans hij))

private lemma fwd_sub_ne {k : ℕ} {π : Equiv.Perm (Fin k)} {i j : Fin k} (hij : π j = i)
    {r : Fin k} (hr : r ≠ j) : π r ≠ i :=
  fun h ↦ hr (π.injective (h.trans hij.symm))

private noncomputable def quotientIsoOfPiBoxProdPerm {k : ℕ} {V : Fin k → Type*}
    {G : ∀ r, SimpleGraph (V r)} (π : Equiv.Perm (Fin k))
    (ψ : ∀ r : Fin k, G (π r) ≃g G r) {i j : Fin k} (hij : π j = i) :
    quotientGraph G i ≃g quotientGraph G j where
  toFun y r := ψ r.1 (y ⟨π r.1, fwd_sub_ne hij r.2⟩)
  invFun z r :=
    castV (π.apply_symm_apply r.1) ((ψ (π.symm r.1)).symm (z ⟨π.symm r.1, inv_sub_ne hij r.2⟩))
  left_inv y := funext fun r ↦ by
    dsimp only; rw [(ψ (π.symm r.1)).symm_apply_apply]
    exact subtype_fun_castV y (fwd_sub_ne hij (inv_sub_ne hij r.2)) r (π.apply_symm_apply r.1)
  right_inv z := funext fun r ↦ right_inv_cast π ψ z r
    ⟨π.symm (π r.1), inv_sub_ne hij (fwd_sub_ne hij r.2)⟩
    (Subtype.ext (π.symm_apply_apply r.1)) (π.apply_symm_apply (π r.1))
  map_rel_iff' {y₁ y₂} := by
    simp only [quotientGraph_adj]; refine ⟨?_, ?_⟩
    · rintro ⟨r, hadj, heq⟩
      refine ⟨⟨π r.1, fwd_sub_ne hij r.2⟩, (ψ r.1).map_rel_iff.mp hadj, fun s hsr ↦ ?_⟩
      let s' : {t : Fin k // t ≠ j} := ⟨π.symm s.1, inv_sub_ne hij s.2⟩
      have hs'r : s' ≠ r := fun h ↦ hsr (Subtype.ext (by
        simpa [s'] using congrArg π (congrArg Subtype.val h)))
      have heqs := (ψ s'.1).injective (heq s' hs'r)
      have hy : ∀ a (ha : a ≠ i), a = s.1 → y₁ ⟨a, ha⟩ = y₂ ⟨a, ha⟩ → y₁ s = y₂ s := by
        intro a ha ha' h; cases (Subtype.ext ha' : ⟨a, ha⟩ = s); exact h
      exact hy (π s'.1) (fwd_sub_ne hij s'.2) (π.apply_symm_apply s.1) heqs
    · rintro ⟨s, hadj, heq⟩
      let s' : {t : Fin k // t ≠ j} := ⟨π.symm s.1, inv_sub_ne hij s.2⟩
      have hπs' : π s'.1 = s.1 := π.apply_symm_apply s.1
      have hadj' : (G (π s'.1)).Adj (y₁ ⟨π s'.1, fwd_sub_ne hij s'.2⟩)
          (y₂ ⟨π s'.1, fwd_sub_ne hij s'.2⟩) := by
        have hy : ∀ a (ha : a ≠ i), a = s.1 → (G s.1).Adj (y₁ s) (y₂ s) →
            (G a).Adj (y₁ ⟨a, ha⟩) (y₂ ⟨a, ha⟩) := by
          intro a ha ha' h; cases (Subtype.ext ha' : ⟨a, ha⟩ = s); exact h
        exact hy (π s'.1) (fwd_sub_ne hij s'.2) hπs' hadj
      refine ⟨s', (ψ s'.1).map_rel_iff.mpr hadj', fun r hrs' ↦ congrArg (ψ r.1)
        (heq ⟨π r.1, fwd_sub_ne hij r.2⟩ fun h ↦ hrs' (Subtype.ext ?_))⟩
      exact π.injective ((congrArg Subtype.val h).trans hπs'.symm)

private def factorIsoOfEq {k : ℕ} {V : Fin k → Type*} {G : ∀ r, SimpleGraph (V r)}
    (π : Equiv.Perm (Fin k)) (ψ : ∀ r : Fin k, G (π r) ≃g G r) {i j : Fin k} (hij : π j = i) :
    G i ≃g G j := hij ▸ ψ j

private lemma factorQuotientAut_of_piBoxProdPerm {k : ℕ} {V : Fin k → Type*}
    {G : ∀ r, SimpleGraph (V r)} (φ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G)
    (π : Equiv.Perm (Fin k)) (ψ : ∀ r : Fin k, G (π r) ≃g G r)
    (hφ : ∀ (x : ∀ r, V r) (r : Fin k), φ x r = ψ r (x (π r)))
    {i j : Fin k} (hij : π j = i) :
    factorQuotientAut G (factorIsoOfEq π ψ hij) (quotientIsoOfPiBoxProdPerm π ψ hij) = φ := by
  ext x r; rw [factorQuotientAut_apply, hφ x r]
  by_cases hrj : r = j
  · subst hrj; rw [insertQuotientCoord_self]; cases hij; rfl
  · rw [insertQuotientCoord_ne _ _ hrj]; rfl

private lemma aut_piBoxProd_of_perm_eq_one {k : ℕ} {V : Fin k → Type*}
    {G : ∀ r, SimpleGraph (V r)} (φ : SimpleGraph.piBoxProd G ≃g SimpleGraph.piBoxProd G)
    (π : Equiv.Perm (Fin k)) (ψ : ∀ r : Fin k, G (π r) ≃g G r)
    (hφ : ∀ x r, φ x r = ψ r (x (π r))) (hπ : π = 1) :
    ∃ ψ₀ : (∀ r : Fin k, G r ≃g G r), ∀ x r, φ x r = ψ₀ r (x r) := by
  subst hπ; refine ⟨fun r ↦ (Equiv.Perm.one_apply r) ▸ ψ r, fun x r ↦ ?_⟩
  rw [hφ x r]; have heq : (1 : Equiv.Perm (Fin k)) r = r := rfl; cases heq; rfl

/-- **Repaired two-sided holographic characterization (with $\mathrm{Aut}^F(Q_i)$ refinement)**. -/
theorem isDistinguishing_piBoxProd_iff_coordinated_factorAut
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) :
    f.IsDistinguishing ↔
      (∀ i j : Fin k, j ≠ i → ¬ AreCoordinatedHolographicEquiv f i j) ∧
      (∀ (i : Fin k) (α : quotientGraph G i ≃g quotientGraph G i),
        α ∈ factorAutSubgroup (fun j : {j : Fin k // j ≠ i} ↦ G j.1) →
        ∀ (β : G i ≃g G i), β ≠ 1 →
          (∃ v : V i, ¬ IsDirectedAlphaEquivLayer f i α v (β v)) ∨
          (∃ e : (G i).edgeSet, ¬ IsDirectedAlphaEquivEdge f i α e (β.toHom.mapEdgeSet e))) := by
  refine ⟨fun hf ↦ ⟨fun i j hji hc ↦ ?_, fun i α _ β hβ ↦ ?_⟩, fun ⟨h1, h2⟩ φ hφ ↦ ?_⟩
  · exact not_isDistinguishing_of_areCoordinatedHolographicEquiv hpG hji hc hf
  · by_contra hnot; push Not at hnot
    exact not_isDistinguishing_of_directedAlphaEquiv hpG hβ hnot.1 hnot.2 hf
  · obtain ⟨π, ψ, hψ⟩ := aut_piBoxProd_decomposition hG hpG φ
    have hπ1 : π = 1 := by
      by_contra hne
      have hex : ∃ j : Fin k, π j ≠ j := by
        by_contra hfix; push Not at hfix; exact hne (Equiv.ext hfix)
      obtain ⟨j, hj⟩ := hex
      have hφ' := factorQuotientAut_of_piBoxProdPerm φ π ψ hψ (rfl : π j = π j)
      exact h1 (π j) j hj.symm ⟨factorIsoOfEq π ψ rfl, quotientIsoOfPiBoxProdPerm π ψ rfl,
        (preservedBy_factorQuotientAut_iff f _ _).mp (hφ'.symm ▸ hφ)⟩
    obtain ⟨ψ₀, hψ₀⟩ := aut_piBoxProd_of_perm_eq_one φ π ψ hψ hπ1
    have hψ_one : ∀ r : Fin k, ψ₀ r = 1 := fun r ↦ by
      by_contra hr
      let ψ₁ : ∀ s : Fin k, G ((1 : Equiv.Perm (Fin k)) s) ≃g G s := ψ₀
      let α : quotientGraph G r ≃g quotientGraph G r :=
        quotientIsoOfPiBoxProdPerm 1 ψ₁ (i := r) (j := r) rfl
      have hα : α ∈ factorAutSubgroup (fun j : {j : Fin k // j ≠ r} ↦ G j.1) :=
        mem_factorAutSubgroup_iff_forall.mpr ⟨fun j ↦ ψ₀ j.1, fun _ _ ↦ rfl⟩
      have hφ' : factorQuotientAut G (ψ₀ r) α = φ :=
        factorQuotientAut_of_piBoxProdPerm φ 1 ψ₁ (fun x s ↦ hψ₀ x s) (i := r) (j := r) rfl
      obtain ⟨hvert, hedge⟩ := (preservedBy_factorQuotientAut_self_iff f r (ψ₀ r) α).mp
        (hφ'.symm ▸ hφ)
      rcases h2 r α hα (ψ₀ r) hr with ⟨v, hv⟩ | ⟨e, he⟩
      · exact hv (hvert v)
      · exact he (hedge e)
    ext x i; rw [hψ₀ x i, hψ_one i]; rfl

/-- **Repaired two-sided holographic characterization (full $\mathrm{Aut}(Q_i)$ form)**. -/
theorem isDistinguishing_piBoxProd_iff_coordinated
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E) :
    f.IsDistinguishing ↔
      (∀ i j : Fin k, j ≠ i → ¬ AreCoordinatedHolographicEquiv f i j) ∧
      (∀ (i : Fin k) (α : quotientGraph G i ≃g quotientGraph G i) (β : G i ≃g G i), β ≠ 1 →
        (∃ v : V i, ¬ IsDirectedAlphaEquivLayer f i α v (β v)) ∨
        (∃ e : (G i).edgeSet, ¬ IsDirectedAlphaEquivEdge f i α e (β.toHom.mapEdgeSet e))) := by
  rw [isDistinguishing_piBoxProd_iff_coordinated_factorAut hG hpG f]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i α β hβ ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun i α _ β hβ ↦ h2 i α β hβ⟩⟩
  by_contra hnot; push Not at hnot
  exact not_isDistinguishing_of_directedAlphaEquiv hpG hβ hnot.1 hnot.2
    ((isDistinguishing_piBoxProd_iff_coordinated_factorAut hG hpG f).mpr ⟨h1, h2⟩)

/-- **Literal sufficiency (with $\mathrm{Aut}^F(Q_i)$ refinement)**. -/
theorem isDistinguishing_piBoxProd_of_holographic_factorAut
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    {f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E}
    (h1 : ∀ i j : Fin k, j ≠ i → ¬ AreHolographicEquiv f i j)
    (h2 : ∀ (i : Fin k) (α : quotientGraph G i ≃g quotientGraph G i),
      α ∈ factorAutSubgroup (fun j : {j : Fin k // j ≠ i} ↦ G j.1) →
      ∀ (β : G i ≃g G i), β ≠ 1 →
        (∃ v : V i, ¬ IsAlphaEquivLayer f i α v (β v)) ∨
        (∃ e : (G i).edgeSet, ¬ IsAlphaEquivEdge f i α e (β.toHom.mapEdgeSet e))) :
    f.IsDistinguishing := by
  rw [isDistinguishing_piBoxProd_iff_coordinated_factorAut hG hpG f]
  refine ⟨fun i j hji hc ↦ h1 i j hji hc.areHolographicEquiv, fun i α hα β hβ ↦ ?_⟩
  rcases h2 i α hα β hβ with ⟨v, hv⟩ | ⟨e, he⟩
  · exact Or.inl ⟨v, fun hdir ↦ hv (Or.inl hdir)⟩
  · exact Or.inr ⟨e, fun hdir ↦ he (Or.inl hdir)⟩

/-- **Literal sufficiency (full $\mathrm{Aut}(Q_i)$ form)**. -/
theorem isDistinguishing_piBoxProd_of_holographic
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K_V K_E : Type*}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    {f : TotalColoring (SimpleGraph.piBoxProd G) K_V K_E}
    (h1 : ∀ i j : Fin k, j ≠ i → ¬ AreHolographicEquiv f i j)
    (h2 : ∀ (i : Fin k) (α : quotientGraph G i ≃g quotientGraph G i) (β : G i ≃g G i), β ≠ 1 →
      (∃ v : V i, ¬ IsAlphaEquivLayer f i α v (β v)) ∨
      (∃ e : (G i).edgeSet, ¬ IsAlphaEquivEdge f i α e (β.toHom.mapEdgeSet e))) :
    f.IsDistinguishing :=
  isDistinguishing_piBoxProd_of_holographic_factorAut hG hpG h1 fun i α _ β hβ ↦ h2 i α β hβ

/-! #### Vertex-Coloring and Edge-Coloring Specializations -/

@[simp] theorem isDirectedAlphaEquivEdge_ofVertexColoring {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {K : Type*} (c : (∀ i, V i) → K) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) :
    IsDirectedAlphaEquivEdge (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) c)
      i α e e' := fun _ ↦ rfl

/-- For any vertex coloring embedded via `ofVertexColoring`, all cross-edge slices are trivially
symmetric `α`-equivalent. -/
theorem isAlphaEquivEdge_ofVertexColoring {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {K : Type*} (c : (∀ i, V i) → K) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (e e' : (G i).edgeSet) :
    IsAlphaEquivEdge (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) c) i α e e' :=
  Or.inl fun _ ↦ rfl

@[simp] theorem isDirectedAlphaEquivLayer_ofVertexColoring_iff {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {K : Type*} (c : (∀ i, V i) → K) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) :
    IsDirectedAlphaEquivLayer (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) c)
        i α u u' ↔ ∀ y : ∀ j : {j : ι // j ≠ i}, V j.1,
      c (insertQuotientCoord u' (α y)) = c (insertQuotientCoord u y) := by
  rw [isDirectedAlphaEquivLayer_iff]
  simp only [TotalColoring.ofVertexColoring_vertColor, TotalColoring.ofVertexColoring_edgeColor,
    implies_true, and_true]

/-- Symmetric `α`-equivalence of quotient layers for an embedded vertex coloring. -/
theorem isAlphaEquivLayer_ofVertexColoring_iff {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {K : Type*} (c : (∀ i, V i) → K) (i : ι)
    (α : quotientGraph G i ≃g quotientGraph G i) (u u' : V i) :
    IsAlphaEquivLayer (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) c) i α u u' ↔
      (∀ y : ∀ j : {j : ι // j ≠ i}, V j.1,
          c (insertQuotientCoord u' (α y)) = c (insertQuotientCoord u y)) ∨
        (∀ y : ∀ j : {j : ι // j ≠ i}, V j.1,
          c (insertQuotientCoord u' (α.symm y)) = c (insertQuotientCoord u y)) := by
  simp only [isAlphaEquivLayer_iff, isDirectedAlphaEquivLayer_ofVertexColoring_iff]

@[simp] theorem areCoordinatedHolographicEquiv_ofVertexColoring_iff {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {K : Type*} (c : (∀ i, V i) → K) (i j : ι) :
    AreCoordinatedHolographicEquiv
        (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) c) i j ↔
      ∃ (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j),
        ∀ (u : V i) (y : ∀ r : {r : ι // r ≠ i}, V r.1),
          c (insertQuotientCoord (β u) (η y)) = c (insertQuotientCoord u y) := by
  rw [areCoordinatedHolographicEquiv_def]
  refine exists_congr fun β ↦ exists_congr fun η ↦ ⟨fun ⟨hv, _⟩ u y ↦ ?_, fun h ↦ ⟨fun u ↦ ?_, ?_⟩⟩
  · simpa [restrict_insertQuotientCoord] using (hv u).1 (quotientLayerIso G i u y)
  · refine ⟨fun x ↦ ?_, fun _ ↦ rfl⟩
    have hx : insertQuotientCoord u (fun r : {r : ι // r ≠ i} ↦ x.1 r.1) = x.1 := by
      ext r; by_cases hr : r = i
      · subst hr; simp [mem_quotientLayerSet_iff.mp x.2]
      · simp [hr]
    simpa [hx] using h u (fun r ↦ x.1 r.1)
  · intro _ _; rfl

@[simp] theorem areHolographicEquiv_ofVertexColoring_iff {ι : Type*} {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} {K : Type*} (c : (∀ i, V i) → K) (i j : ι) :
    AreHolographicEquiv (TotalColoring.ofVertexColoring (SimpleGraph.piBoxProd G) c) i j ↔
      ∃ β : G i ≃g G j, ∀ u : V i, ∃ φ : quotientLayer G i u ≃g quotientLayer G j (β u),
        ∀ x : quotientLayerSet i u, c (φ x).1 = c x.1 := by
  rw [areHolographicEquiv_def]
  refine exists_congr fun β ↦ ⟨fun ⟨hv, _⟩ u ↦ ?_, fun h ↦ ⟨fun u ↦ ?_, fun e ↦ ?_⟩⟩
  · obtain ⟨φ, hφ⟩ := hv u; exact ⟨φ, hφ.1⟩
  · obtain ⟨φ, hφ⟩ := h u; exact ⟨φ, hφ, fun _ ↦ rfl⟩
  · rcases e with ⟨ed, hed⟩; revert hed
    induction ed using Sym2.inductionOn with
    | _ u v =>
      intro huv; obtain ⟨φ, _⟩ := h u
      let η : quotientGraph G i ≃g quotientGraph G j :=
        ((quotientLayerIso G i u).trans φ).trans (quotientLayerIso G j (β u)).symm
      exact ⟨crossEdgeSliceLiftBetween G ⟨s(u, v), huv⟩
        (β.toHom.mapEdgeSet ⟨s(u, v), huv⟩) η, fun _ ↦ rfl⟩

/-- **Vertex-coloring characterization (repaired, full $\mathrm{Aut}(Q_i)$ form)**. -/
theorem isDistinguishingVertexColoring_piBoxProd_iff_coordinated
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K : Type*}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i)) (c : (∀ i, V i) → K) :
    (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring c ↔
      (∀ i j : Fin k, j ≠ i → ¬ ∃ (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j),
        ∀ (u : V i) (y : ∀ r : {r : Fin k // r ≠ i}, V r.1),
          c (insertQuotientCoord (β u) (η y)) = c (insertQuotientCoord u y)) ∧
      (∀ (i : Fin k) (α : quotientGraph G i ≃g quotientGraph G i) (β : G i ≃g G i), β ≠ 1 →
        ∃ (u : V i) (y : ∀ r : {r : Fin k // r ≠ i}, V r.1),
          c (insertQuotientCoord (β u) (α y)) ≠ c (insertQuotientCoord u y)) := by
  rw [← TotalColoring.isDistinguishing_ofVertexColoring_iff,
    isDistinguishing_piBoxProd_iff_coordinated hG hpG]; simp [ne_eq, not_forall]

/-- **Vertex-coloring characterization (repaired, $\mathrm{Aut}^F(Q_i)$ form)**. -/
theorem isDistinguishingVertexColoring_piBoxProd_iff_coordinated_factorAut
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K : Type*}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i)) (c : (∀ i, V i) → K) :
    (SimpleGraph.piBoxProd G).IsDistinguishingVertexColoring c ↔
      (∀ i j : Fin k, j ≠ i → ¬ ∃ (β : G i ≃g G j) (η : quotientGraph G i ≃g quotientGraph G j),
        ∀ (u : V i) (y : ∀ r : {r : Fin k // r ≠ i}, V r.1),
          c (insertQuotientCoord (β u) (η y)) = c (insertQuotientCoord u y)) ∧
      (∀ (i : Fin k) (α : quotientGraph G i ≃g quotientGraph G i),
        α ∈ factorAutSubgroup (fun j : {j : Fin k // j ≠ i} ↦ G j.1) →
        ∀ (β : G i ≃g G i), β ≠ 1 → ∃ (u : V i) (y : ∀ r : {r : Fin k // r ≠ i}, V r.1),
          c (insertQuotientCoord (β u) (α y)) ≠ c (insertQuotientCoord u y)) := by
  rw [← TotalColoring.isDistinguishing_ofVertexColoring_iff,
    isDistinguishing_piBoxProd_iff_coordinated_factorAut hG hpG]; simp [ne_eq, not_forall]

/-- **Edge-coloring characterization (repaired)**. -/
theorem isDistinguishingEdgeColoring_piBoxProd_iff_coordinated
    {k : ℕ} {V : Fin k → Type*} {G : ∀ i, SimpleGraph (V i)} {K : Type*}
    (hG : ∀ i, (G i).Connected) (hpG : ∀ i, IsCartesianPrime (G i))
    (c : (SimpleGraph.piBoxProd G).EdgeLabeling K) : c.IsDistinguishing ↔
      (∀ i j : Fin k, j ≠ i →
        ¬ AreCoordinatedHolographicEquiv (TotalColoring.ofEdgeColoring c) i j) ∧
      (∀ (i : Fin k) (α : quotientGraph G i ≃g quotientGraph G i) (β : G i ≃g G i), β ≠ 1 →
        (∃ v : V i, ¬ IsDirectedAlphaEquivLayer (TotalColoring.ofEdgeColoring c) i α v (β v)) ∨
        (∃ e : (G i).edgeSet, ¬ IsDirectedAlphaEquivEdge (TotalColoring.ofEdgeColoring c) i α e
          (β.toHom.mapEdgeSet e))) := by
  rw [← TotalColoring.isDistinguishing_ofEdgeColoring_iff,
    isDistinguishing_piBoxProd_iff_coordinated hG hpG]

end Characterization

end Papers.arxiv_2108_00635
