module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Goubault, Jérémy Ledent, Sergio
   Rajsbaum, "A Simplicial Model for $KB4_n$: Epistemic Logic with Agents that May Die",
   arXiv:2108.10293 (v3), https://arxiv.org/abs/2108.10293. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.NatIso
public import Papers.arxiv_2108_10293.FrameEquivalence
public import Papers.arxiv_2108_10293.KB4Logic
public import Papers.arxiv_2108_10293.Models

/-!
# Equivalence of Models, Truth Preservation, and Simplicial Completeness

Extension of $(\kappa, \sigma)$ to partial epistemic and simplicial models (unpointed and pointed),
equivalences between $\mathcal{SM}_{A,\mathsf{At}}$ and $\mathcal{PM}_{A,\mathsf{At}}$ (resp.
$\mathcal{SM}^*_{A,\mathsf{At}}$ and $\mathcal{PM}^*_{A,\mathsf{At}}$), truth preservation,
model completeness of $\mathbf{KB4_n}$, and soundness and completeness of
$\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$ with respect to simplicial models
(`conj:completeness`).

## Main declarations

- `kappaModel`, `kappaModelHom`, `kappaPointedModelHom`, `sigmaModel`, `sigmaModelHom`,
  `sigmaPointedModelHom`: raw $\kappa$ and $\sigma$ on models and morphisms.
- `kappaModelFunctor`, `sigmaModelFunctor`, `sigmaKappaModelIso`, `idIsoKappaSigmaModel`,
  `simplicialModelEquivProperPEModel`, `properPEModelEquivSimplicialModel`, and pointed analogs
  `kappaPointedModelFunctor`, `sigmaPointedModelFunctor`, `sigmaKappaPointedModelIso`,
  `idIsoKappaSigmaPointedModel`, `pointedSimplicialModelEquivPointedProperPEModel`,
  `pointedProperPEModelEquivPointedSimplicialModel`.
- `SimplicialModel.satisfies_kappaModel_iff`, `PartialEpistemicModel.satisfies_kappaModel_iff`,
  `PartialEpistemicModel.satisfies_sigmaModel_iff`: truth preservation under $\kappa, \sigma$.
- `mem_logicKB4_iff_validOnPartialEpistemicModels`, `soundness_logicKB4NESA_simplicialModel`,
  `simplicialModel_satisfies_axiomNE`, `simplicialModel_satisfies_axiomSA`,
  `mem_logicKB4NESA_iff_validOnSimplicialModels`.

## Source correspondence

- `stacs22-arxiv.tex` (`\label{def:partial-models}`,
  `\label{thm:equiv2}`, `\label{prop:truth}`, `\label{thm:completenessKB4}`, `\label{cor:35}`,
  `\label{conj:completeness}`, `arXiv:2108.10293v3`).

## Formalization notes

- Section 4.1 (`\label{def:partial-models}`, `\label{thm:equiv2}`): morphisms omit `IsLocal`,
  breaking compositionality; `IsLocal` gives `simplicialModelEquivProperPEModel` and
  `pointedSimplicialModelEquivPointedProperPEModel`, while raw `kappaModelHom`,
  `kappaPointedModelHom`, `sigmaModelHom`, `sigmaPointedModelHom` remain locality-free.
-/

public section

namespace Papers.arxiv_2108_10293

open CategoryTheory
open PartialEpistemicFrame (ProperPEFrame)

universe u v w

private abbrev peFrame {A : Type u} {P : Type w} {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper) : ProperPEFrame.{u, v} A :=
  ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩

/-! ### Raw $\kappa$ and $\sigma$ on Models and Morphisms -/

section RawModels
variable {A : Type u} {P : Type w}

/-- Alive agents at facet `X` in `kappaObj C` coincide with `facetColorSet C X`. -/
@[simp] theorem kappaObj_alive_eq_facetColorSet (C : ChromaticSimplicialComplex.{u, v} A)
    (X : C.Facet) : (kappaObj C).alive X = facetColorSet C X := by
  ext a; rw [mem_kappaObj_alive_iff, mem_facetColorSet_iff]

/-- The partial epistemic model $\kappa(\mathcal{C})$ associated with a simplicial model `C`. -/
@[expose] def kappaModel (C : SimplicialModel.{u, v, w} A P) :
    PartialEpistemicModel.{u, v, w} A P where
  frame := kappaObj C.complex
  label := C.label

@[simp] theorem kappaModel_frame (C : SimplicialModel.{u, v, w} A P) :
    (kappaModel C).frame = kappaObj C.complex := (rfl)
@[simp] theorem kappaModel_label (C : SimplicialModel.{u, v, w} A P) :
    (kappaModel C).label = C.label := (rfl)

/-- For every simplicial model `C`, `kappaModel C` is a proper partial epistemic model. -/
theorem kappaModel_isProper (C : SimplicialModel.{u, v, w} A P) : (kappaModel C).IsProper :=
  PartialEpistemicModel.isProper_iff.mpr (kappaObj_isProper C.complex)

/-- Alive-agent locality on `kappaModel C` is equivalent to alive-agent locality on `C`. -/
@[simp] theorem kappaModel_isLocal_iff (agentOf : P → A) (C : SimplicialModel.{u, v, w} A P) :
    (kappaModel C).IsLocal agentOf ↔ C.IsLocal agentOf := by
  rw [PartialEpistemicModel.isLocal_def, SimplicialModel.isLocal_def]
  exact forall_congr' fun _ ↦ ⟨fun h X Y hXY ↦ h hXY, fun h X Y hXY ↦ h X Y hXY⟩

/-- Action of $\kappa$ on a morphism of simplicial models `f : C → D` (without locality). -/
def kappaModelHom [Finite A] {agentOf : P → A} {C D : SimplicialModel.{u, v, w} A P}
    (f : SimplicialModel.Hom agentOf C D) :
    PartialEpistemicModel.Hom agentOf (kappaModel C) (kappaModel D) where
  frameHom := kappaMap f.map
  label_inter' X Y hXY :=
    (congrArg (fun S ↦ D.label Y ∩ atSet agentOf S = C.label X ∩ atSet agentOf S)
      (kappaObj_alive_eq_facetColorSet C.complex X)).mpr
      (f.label_inter X Y ((mem_kappaMap_toFun_iff f.map).mp hXY))

@[simp] theorem kappaModelHom_frameHom [Finite A] {agentOf : P → A}
    {C D : SimplicialModel.{u, v, w} A P} (f : SimplicialModel.Hom agentOf C D) :
    (kappaModelHom f).frameHom = kappaMap f.map := (rfl)

/-- Action of $\kappa$ on a morphism of pointed simplicial models `(C, X) → (D, Y)`. -/
def kappaPointedModelHom [Finite A] {agentOf : P → A}
    {C D : SimplicialModel.{u, v, w} A P} {X : C.complex.Facet} {Y : D.complex.Facet}
    (f : SimplicialModel.PointedHom agentOf C X D Y) :
    PartialEpistemicModel.PointedHom agentOf (kappaModel C) X (kappaModel D) Y where
  hom := kappaModelHom f.hom
  mem_point := (mem_kappaMap_toFun_iff f.hom.map).mpr f.map_point

@[simp] theorem kappaPointedModelHom_hom [Finite A] {agentOf : P → A}
    {C D : SimplicialModel.{u, v, w} A P} {X : C.complex.Facet} {Y : D.complex.Facet}
    (f : SimplicialModel.PointedHom agentOf C X D Y) :
    (kappaPointedModelHom f).hom = kappaModelHom f.hom := (rfl)

/-- The facet colour set of `worldFacet M w` in `sigmaObj M` equals `M.obj.alive w`. -/
@[simp] theorem facetColorSet_worldFacet [Finite A] (M : ProperPEFrame.{u, v} A)
    (w : M.obj.World) : facetColorSet (sigmaObj M) (worldFacet M w) = M.obj.alive w := by
  rw [← kappaObj_alive_eq_facetColorSet]; ext a; exact mem_alive_worldFacet_iff

/-- The simplicial model $\sigma(M)$ associated with a proper partial epistemic model `M`. -/
@[expose] noncomputable def sigmaModel [Finite A] {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper) : SimplicialModel.{u, max u v, w} A P where
  complex := sigmaObj ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩
  label X := M.label ((worldFacetEquiv ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩).symm X)

@[simp] theorem sigmaModel_complex [Finite A] {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper) : (sigmaModel hM).complex =
      sigmaObj ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩ := (rfl)

/-- The label of a facet `X` in `sigmaModel hM` comes from `worldFacetEquiv`. -/
theorem sigmaModel_label_apply [Finite A] {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper)
    (X : (sigmaObj ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩).Facet) :
    (sigmaModel hM).label X = M.label
      ((worldFacetEquiv ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩).symm X) := (rfl)

@[simp] theorem sigmaModel_label_worldFacet [Finite A] {M : PartialEpistemicModel.{u, v, w} A P}
    (hM : M.IsProper) (w : M.frame.World) :
    (sigmaModel hM).label (worldFacet ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩ w) =
      M.label w := by rw [sigmaModel_label_apply, worldFacetEquiv_symm_worldFacet]

/-- Alive-agent locality on `sigmaModel hM` is equivalent to alive-agent locality on `M`. -/
@[simp] theorem sigmaModel_isLocal_iff [Finite A] (agentOf : P → A)
    {M : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsProper) :
    (sigmaModel hM).IsLocal agentOf ↔ M.IsLocal agentOf := by
  rw [SimplicialModel.isLocal_def, PartialEpistemicModel.isLocal_def]
  let P_M := peFrame hM
  refine ⟨fun h a x y hxy ↦ ?_, fun h a X Y ⟨v, hvX, hvY, hcol⟩ ↦ ?_⟩
  · have hloc := h a (worldFacet P_M x) (worldFacet P_M y)
      ((mem_kappaObj_rel_iff (X := worldFacet P_M x) (Y := worldFacet P_M y)).mp
        (worldFacet_rel_iff.mpr hxy))
    rwa [sigmaModel_label_worldFacet, sigmaModel_label_worldFacet] at hloc
  · have hX := (worldFacet_worldFacetEquiv_symm P_M X).symm
    have hY := (worldFacet_worldFacetEquiv_symm P_M Y).symm
    have heq := h a ((worldFacet_rel_iff (M := P_M)).mp
      ((mem_kappaObj_rel_iff (X := worldFacet P_M _) (Y := worldFacet P_M _)).mpr
        ⟨v, hX ▸ hvX, hY ▸ hvY, hcol⟩))
    rwa [hX, hY, sigmaModel_label_worldFacet, sigmaModel_label_worldFacet]

/-- Action of $\sigma$ on a morphism of proper partial epistemic models `f : M → N` (without
requiring locality). -/
noncomputable def sigmaModelHom [Finite A] {agentOf : P → A}
    {M N : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsProper) (hN : N.IsProper)
    (f : PartialEpistemicModel.Hom agentOf M N) :
    SimplicialModel.Hom agentOf (sigmaModel hM) (sigmaModel hN) where
  map := sigmaMap (ObjectProperty.homMk f.frameHom : peFrame hM ⟶ peFrame hN)
  label_inter' X Y hXY := by
    let P_M := peFrame hM; let P_N := peFrame hN; let w := (worldFacetEquiv P_M).symm X
    have hX : X = worldFacet P_M w := (worldFacet_worldFacetEquiv_symm P_M X).symm
    have hw' := (mem_kappaMap_sigmaMap_worldFacet_iff
      (ObjectProperty.homMk f.frameHom : P_M ⟶ P_N) w Y).mp
      ((mem_kappaMap_toFun_iff _).mpr (hX ▸ hXY))
    change N.label ((worldFacetEquiv P_N).symm Y) ∩ atSet agentOf (facetColorSet (sigmaObj P_M) X) =
      M.label w ∩ atSet agentOf (facetColorSet (sigmaObj P_M) X)
    rw [hX, facetColorSet_worldFacet]; exact f.label_inter w hw'

@[simp] theorem sigmaModelHom_map [Finite A] {agentOf : P → A}
    {M N : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsProper) (hN : N.IsProper)
    (f : PartialEpistemicModel.Hom agentOf M N) : (sigmaModelHom hM hN f).map =
      sigmaMap (ObjectProperty.homMk f.frameHom :
        (⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩ : ProperPEFrame.{u, v} A) ⟶
          ⟨N.frame, PartialEpistemicModel.isProper_iff.mp hN⟩) := (rfl)

/-- Action of $\sigma$ on a morphism of pointed proper partial epistemic models `(M, x) → (N, y)`.
-/
noncomputable def sigmaPointedModelHom [Finite A] {agentOf : P → A}
    {M N : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsProper) (hN : N.IsProper)
    {x : M.frame.World} {y : N.frame.World}
    (f : PartialEpistemicModel.PointedHom agentOf M x N y) :
    SimplicialModel.PointedHom agentOf
      (sigmaModel hM) (worldFacet ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩ x)
      (sigmaModel hN) (worldFacet ⟨N.frame, PartialEpistemicModel.isProper_iff.mp hN⟩ y) where
  hom := sigmaModelHom hM hN f.hom
  map_point := (mem_kappaMap_toFun_iff _).mp <| by
    let P_M := peFrame hM; let P_N := peFrame hN
    change worldFacet P_N y ∈
      (kappaMap (sigmaMap (ObjectProperty.homMk f.hom.frameHom : P_M ⟶ P_N))).toFun
        (worldFacet P_M x)
    rw [mem_kappaMap_sigmaMap_worldFacet_iff, worldFacetEquiv_symm_worldFacet]; exact f.mem_point

@[simp] theorem sigmaPointedModelHom_hom [Finite A] {agentOf : P → A}
    {M N : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsProper) (hN : N.IsProper)
    {x : M.frame.World} {y : N.frame.World}
    (f : PartialEpistemicModel.PointedHom agentOf M x N y) :
    (sigmaPointedModelHom hM hN f).hom = sigmaModelHom hM hN f.hom := (rfl)
end RawModels

/-! ### Categorical Equivalences of Models and Pointed Models (`\label{thm:equiv2}`) -/

section ModelEquivalence
variable {A : Type u} {P : Type w}

private abbrev toProperPEFrame {agentOf : P → A}
    (M : ProperPEModel.{u, v, w} agentOf) : ProperPEFrame.{u, v} A := peFrame M.isProper

/-- The functor $\kappa : \mathcal{SM}_{A,\mathsf{At}} \to \mathcal{PM}_{A,\mathsf{At}}$. -/
@[expose] def kappaModelFunctor [Finite A] (agentOf : P → A) :
    SimplicialModelCat.{u, v, w} agentOf ⥤ ProperPEModel.{u, v, w} agentOf where
  obj C := { model := kappaModel C.model, isProper := kappaModel_isProper C.model,
             isLocal := (kappaModel_isLocal_iff agentOf C.model).mpr C.isLocal }
  map f := kappaModelHom f
  map_id C := PartialEpistemicModel.Hom.ext <| by
    rw [ProperPEModel.id_frameHom, kappaModelHom_frameHom, SimplicialModelCat.id_map,
      kappaMap_id]; rfl
  map_comp f g := PartialEpistemicModel.Hom.ext <| by
    rw [ProperPEModel.comp_frameHom, kappaModelHom_frameHom, kappaModelHom_frameHom,
      kappaModelHom_frameHom, SimplicialModelCat.comp_map, kappaMap_comp]; rfl

@[simp] theorem kappaModelFunctor_obj_model [Finite A] (agentOf : P → A)
    (C : SimplicialModelCat.{u, v, w} agentOf) :
    ((kappaModelFunctor agentOf).obj C).model = kappaModel C.model := (rfl)
@[simp] theorem kappaModelFunctor_map [Finite A] (agentOf : P → A)
    {C D : SimplicialModelCat.{u, v, w} agentOf} (f : C ⟶ D) :
    (kappaModelFunctor agentOf).map f = kappaModelHom f := (rfl)

/-- The functor $\sigma : \mathcal{PM}_{A,\mathsf{At}} \to \mathcal{SM}_{A,\mathsf{At}}$. -/
@[expose] noncomputable def sigmaModelFunctor [Finite A] (agentOf : P → A) :
    ProperPEModel.{u, max u v, w} agentOf ⥤ SimplicialModelCat.{u, max u v, w} agentOf where
  obj M := { model := sigmaModel M.isProper,
             isLocal := (sigmaModel_isLocal_iff agentOf M.isProper).mpr M.isLocal }
  map {M N} f := sigmaModelHom M.isProper N.isProper f
  map_id M := SimplicialModel.Hom.ext <| by
    rw [SimplicialModelCat.id_map, sigmaModelHom_map, ProperPEModel.id_frameHom]
    exact sigmaMap_id (toProperPEFrame M)
  map_comp {M N Q} f g := SimplicialModel.Hom.ext <| by
    rw [SimplicialModelCat.comp_map, sigmaModelHom_map, sigmaModelHom_map, sigmaModelHom_map,
      ProperPEModel.comp_frameHom]
    exact sigmaMap_comp (ObjectProperty.homMk f.frameHom : toProperPEFrame M ⟶ toProperPEFrame N)
      (ObjectProperty.homMk g.frameHom : toProperPEFrame N ⟶ toProperPEFrame Q)

@[simp] theorem sigmaModelFunctor_obj_model [Finite A] (agentOf : P → A)
    (M : ProperPEModel.{u, max u v, w} agentOf) :
    ((sigmaModelFunctor agentOf).obj M).model = sigmaModel M.isProper := (rfl)
@[simp] theorem sigmaModelFunctor_map [Finite A] (agentOf : P → A)
    {M N : ProperPEModel.{u, max u v, w} agentOf} (f : M ⟶ N) :
    (sigmaModelFunctor agentOf).map f = sigmaModelHom M.isProper N.isProper f := (rfl)

private theorem mem_sigmaKappaObjIso_hom_worldFacet [Finite A]
    (M : ProperPEFrame.{u, max u v} A) (w : M.obj.World) :
    w ∈ (sigmaKappaObjIso M).hom.hom.toFun (worldFacet M w) := by
  rw [sigmaKappaObjIso_hom_toFun, Set.mem_singleton_iff]
  exact (worldFacetEquiv_symm_worldFacet M w).symm

private noncomputable def sigmaKappaModelObjIso [Finite A] (agentOf : P → A)
    (M : ProperPEModel.{u, max u v, w} agentOf) :
    (kappaModelFunctor agentOf).obj ((sigmaModelFunctor agentOf).obj M) ≅ M :=
  let P_M := toProperPEFrame M; let e := sigmaKappaObjIso P_M
  { hom := { frameHom := e.hom.hom
             label_inter' := fun X _ hw' ↦ congrArg (· ∩ atSet agentOf _) <| congrArg M.model.label
               (Set.mem_singleton_iff.mp ((sigmaKappaObjIso_hom_toFun P_M X) ▸ hw')) }
    inv := { frameHom := e.inv.hom
             label_inter' := fun w X hX ↦ congrArg (· ∩ atSet agentOf _) <|
               (congrArg (fun Z ↦ M.model.label ((worldFacetEquiv P_M).symm Z))
                 (Set.mem_singleton_iff.mp ((sigmaKappaObjIso_inv_toFun P_M w) ▸ hX))).trans
                 (congrArg M.model.label (worldFacetEquiv_symm_worldFacet P_M w)) }
    hom_inv_id := PartialEpistemicModel.Hom.ext <| by
      rw [ProperPEModel.comp_frameHom, ProperPEModel.id_frameHom]
      exact congrArg (·.hom) e.hom_inv_id
    inv_hom_id := PartialEpistemicModel.Hom.ext <| by
      rw [ProperPEModel.comp_frameHom, ProperPEModel.id_frameHom]
      exact congrArg (·.hom) e.inv_hom_id }

/-- Natural isomorphism $\kappa \circ \sigma \cong \mathbf{1}_{\mathcal{PM}_{A,\mathsf{At}}}$. -/
noncomputable def sigmaKappaModelIso [Finite A] (agentOf : P → A) :
    sigmaModelFunctor.{u, v, w} agentOf ⋙ kappaModelFunctor.{u, max u v, w} agentOf ≅
      𝟭 (ProperPEModel.{u, max u v, w} agentOf) :=
  NatIso.ofComponents (sigmaKappaModelObjIso agentOf) fun {M N} f ↦
    PartialEpistemicModel.Hom.ext <| by
      rw [Functor.comp_map, Functor.id_map, ProperPEModel.comp_frameHom,
        ProperPEModel.comp_frameHom]
      apply PartialEpistemicFrame.hom_ext; funext X
      let P_M := toProperPEFrame M; let P_N := toProperPEFrame N
      let f' : P_M ⟶ P_N := ObjectProperty.homMk f.frameHom
      let w := (worldFacetEquiv P_M).symm X
      have hX : X = worldFacet P_M w := (worldFacet_worldFacetEquiv_symm P_M X).symm
      obtain ⟨x', hx'⟩ := f.frameHom.nonempty w
      have hZX : worldFacet P_N x' ∈ (kappaFunctor.map (sigmaFunctor.map f')).hom.toFun X := by
        change worldFacet P_N x' ∈ (kappaMap (sigmaMap f')).toFun X
        rw [hX, mem_kappaMap_sigmaMap_worldFacet_iff, worldFacetEquiv_symm_worldFacet P_N x']
        exact hx'
      change ((kappaFunctor.map (sigmaFunctor.map f')) ≫ (sigmaKappaObjIso P_N).hom).hom.toFun X =
        ((sigmaKappaObjIso P_M).hom ≫ f').hom.toFun X
      exact (PartialEpistemicFrame.properPEFrame_comp_toFun_eq_sat
        (kappaFunctor.map (sigmaFunctor.map f')) (sigmaKappaObjIso P_N).hom hZX
        (mem_sigmaKappaObjIso_hom_worldFacet P_N x')).trans
        (PartialEpistemicFrame.properPEFrame_comp_toFun_eq_sat
          (sigmaKappaObjIso P_M).hom f'
          (hX ▸ mem_sigmaKappaObjIso_hom_worldFacet P_M w) hx').symm

private noncomputable def idIsoKappaSigmaModelObj [Finite A] (agentOf : P → A)
    (C : SimplicialModelCat.{u, max u v, w} agentOf) :
    C ≅ (sigmaModelFunctor.{u, v, w} agentOf).obj
      ((kappaModelFunctor.{u, max u v, w} agentOf).obj C) :=
  let K := C.model.complex; let e := idIsoKappaSigmaObj K
  { hom :=
      { map := e.hom
        label_inter' := fun X Z' hXZ' ↦ congrArg (· ∩ atSet agentOf _) <| by
          let Y : K.Facet := (worldFacetEquiv (kappaProperObj K)).symm Z'
          have hZ' : Z' = worldFacet (kappaProperObj K) Y :=
            (worldFacet_worldFacetEquiv_symm (kappaProperObj K) Z').symm
          refine congrArg C.model.label
            (ChromaticSimplicialComplex.Facet.ext (X.eq_of_subset Y.mem fun u huX ↦ ?_))
          obtain ⟨v, hvX, hvY, hcol⟩ := (mem_kappaObj_rel_iff (X := X) (Y := Y)).mp
            ((mkSigmaVertex_mem_worldSimplex_iff (M := kappaProperObj K) (w := X) (w' := Y) _).mp
              ((worldFacet_val (kappaProperObj K) Y) ▸
                (idIsoKappaSigmaObj_hom_apply K X huX) ▸ (hZ' ▸ hXZ' u huX)))
          exact (K.eq_of_mem_of_color_eq X.mem hvX huX hcol) ▸ hvY }
    inv :=
      { map := e.inv
        label_inter' := fun Z' Y' hZ'Y' ↦ congrArg (· ∩ atSet agentOf _) <| by
          let X : K.Facet := (worldFacetEquiv (kappaProperObj K)).symm Z'
          have hZ' : Z' = worldFacet (kappaProperObj K) X :=
            (worldFacet_worldFacetEquiv_symm (kappaProperObj K) Z').symm
          refine congrArg C.model.label
            (ChromaticSimplicialComplex.Facet.ext (X.eq_of_subset Y'.mem fun u huX ↦ ?_))
          have ha : K.color u ∈ (kappaObj K).alive X :=
            (mem_kappaObj_alive_iff (X := X)).mpr ⟨u, huX, rfl⟩
          exact (K.vertexOfColor_eq X.mem (K.color u) _ huX rfl).symm ▸
            (idIsoKappaSigmaObj_inv_mkSigmaVertex K X (K.color u) ha) ▸ hZ'Y' _
              (hZ' ▸ (worldFacet_val (kappaProperObj K) X).symm ▸
                mkSigmaVertex_mem_worldSimplex (kappaProperObj K) X (K.color u) ha) }
    hom_inv_id := SimplicialModel.Hom.ext <| by
      rw [SimplicialModelCat.comp_map, SimplicialModelCat.id_map]; exact e.hom_inv_id
    inv_hom_id := SimplicialModel.Hom.ext <| by
      rw [SimplicialModelCat.comp_map, SimplicialModelCat.id_map]; exact e.inv_hom_id }

/-- Natural isomorphism $\mathbf{1}_{\mathcal{SM}_{A,\mathsf{At}}} \cong \sigma \circ \kappa$. -/
noncomputable def idIsoKappaSigmaModel [Finite A] (agentOf : P → A) :
    𝟭 (SimplicialModelCat.{u, max u v, w} agentOf) ≅
      kappaModelFunctor.{u, max u v, w} agentOf ⋙ sigmaModelFunctor.{u, v, w} agentOf :=
  NatIso.ofComponents (idIsoKappaSigmaModelObj.{u, v, w} agentOf) fun {C D} f ↦
    SimplicialModel.Hom.ext <| ChromaticSimplicialMap.hom_ext <| funext fun u ↦ by
      rw [Functor.id_map, Functor.comp_map, SimplicialModelCat.comp_map,
        SimplicialModelCat.comp_map, ChromaticSimplicialMap.hom_comp_toFun,
        ChromaticSimplicialMap.hom_comp_toFun]
      change (idIsoKappaSigmaObj D.model.complex).hom.toFun (f.map.toFun u) =
        (sigmaMap (ObjectProperty.homMk (kappaMap f.map))).toFun
          ((idIsoKappaSigmaObj C.model.complex).hom.toFun u)
      obtain ⟨Z, huZ⟩ := ChromaticSimplicialComplex.exists_facet_mem u
      obtain ⟨Y, hY⟩ := (kappaMap f.map).nonempty Z
      have hfuY : f.map.toFun u ∈ Y.1 := (mem_kappaMap_toFun_iff f.map).mp hY u huZ
      rw [idIsoKappaSigmaObj_hom_apply D.model.complex Y hfuY,
        idIsoKappaSigmaObj_hom_apply C.model.complex Z huZ]
      refine Eq.trans ?_ (sigmaMap_mkSigmaVertex (ObjectProperty.homMk (kappaMap f.map) :
        kappaProperObj C.model.complex ⟶ kappaProperObj D.model.complex) _ hY).symm
      exact (mkSigmaVertex_eq_iff' _ _).mpr ⟨ChromaticSimplicialMap.hom_color_apply f.map u,
        (mem_kappaObj_rel_iff (X := Y) (Y := Y)).mpr ⟨f.map.toFun u, hfuY, hfuY, rfl⟩⟩

/-- Equivalence between local simplicial models $\mathcal{SM}_{A,\mathsf{At}}$ and proper local
partial epistemic models $\mathcal{PM}_{A,\mathsf{At}}$ (`\label{thm:equiv2}`). -/
noncomputable def simplicialModelEquivProperPEModel [Finite A] (agentOf : P → A) :
    SimplicialModelCat.{u, max u v, w} agentOf ≌ ProperPEModel.{u, max u v, w} agentOf :=
  CategoryTheory.Equivalence.mk (kappaModelFunctor.{u, max u v, w} agentOf)
    (sigmaModelFunctor.{u, v, w} agentOf) (idIsoKappaSigmaModel agentOf)
    (sigmaKappaModelIso agentOf)

@[simp] theorem simplicialModelEquivProperPEModel_functor [Finite A] (agentOf : P → A) :
    (simplicialModelEquivProperPEModel.{u, v, w} agentOf).functor =
      kappaModelFunctor.{u, max u v, w} agentOf := (rfl)
@[simp] theorem simplicialModelEquivProperPEModel_inverse [Finite A] (agentOf : P → A) :
    (simplicialModelEquivProperPEModel.{u, v, w} agentOf).inverse =
      sigmaModelFunctor.{u, v, w} agentOf := (rfl)

/-- Equivalence between proper local partial epistemic models $\mathcal{PM}_{A,\mathsf{At}}$ and
local simplicial models $\mathcal{SM}_{A,\mathsf{At}}$ (`\label{thm:equiv2}`). -/
noncomputable def properPEModelEquivSimplicialModel [Finite A] (agentOf : P → A) :
    ProperPEModel.{u, max u v, w} agentOf ≌ SimplicialModelCat.{u, max u v, w} agentOf :=
  (simplicialModelEquivProperPEModel agentOf).symm

@[simp] theorem properPEModelEquivSimplicialModel_functor [Finite A] (agentOf : P → A) :
    (properPEModelEquivSimplicialModel.{u, v, w} agentOf).functor =
      sigmaModelFunctor.{u, v, w} agentOf := (rfl)
@[simp] theorem properPEModelEquivSimplicialModel_inverse [Finite A] (agentOf : P → A) :
    (properPEModelEquivSimplicialModel.{u, v, w} agentOf).inverse =
      kappaModelFunctor.{u, max u v, w} agentOf := (rfl)

/-- The pointed functor $\kappa : \mathcal{SM}^*_{A,\mathsf{At}} \to
\mathcal{PM}^*_{A,\mathsf{At}}$. -/
@[expose] def kappaPointedModelFunctor [Finite A] (agentOf : P → A) :
    PointedSimplicialModelCat.{u, v, w} agentOf ⥤ PointedProperPEModel.{u, v, w} agentOf where
  obj C := { toProper := (kappaModelFunctor agentOf).obj C.toModel, point := C.point }
  map f := kappaPointedModelHom f
  map_id C := PartialEpistemicModel.PointedHom.ext <| PartialEpistemicModel.Hom.ext <| by
    rw [kappaPointedModelHom_hom, kappaModelHom_frameHom, PointedSimplicialModelCat.id_hom,
      SimplicialModelCat.id_map, kappaMap_id, PointedProperPEModel.id_hom,
      ProperPEModel.id_frameHom]; rfl
  map_comp {C D E} f g := PartialEpistemicModel.PointedHom.ext <|
    PartialEpistemicModel.Hom.ext <| by
      let o (X : PointedSimplicialModelCat.{u, v, w} agentOf) :
          PointedProperPEModel.{u, v, w} agentOf :=
        { toProper := (kappaModelFunctor agentOf).obj X.toModel, point := X.point }
      let f' : o C ⟶ o D := kappaPointedModelHom f; let g' : o D ⟶ o E := kappaPointedModelHom g
      change (kappaPointedModelHom (f ≫ g)).hom.frameHom = (f' ≫ g').hom.frameHom
      rw [kappaPointedModelHom_hom, kappaModelHom_frameHom, PointedSimplicialModelCat.comp_hom,
        SimplicialModelCat.comp_map, kappaMap_comp, PointedProperPEModel.comp_hom f' g',
        ProperPEModel.comp_frameHom]; rfl

@[simp] theorem kappaPointedModelFunctor_obj_toProper [Finite A] (agentOf : P → A)
    (C : PointedSimplicialModelCat.{u, v, w} agentOf) :
    ((kappaPointedModelFunctor agentOf).obj C).toProper =
      (kappaModelFunctor agentOf).obj C.toModel := (rfl)
@[simp] theorem kappaPointedModelFunctor_map [Finite A] (agentOf : P → A)
    {C D : PointedSimplicialModelCat.{u, v, w} agentOf} (f : C ⟶ D) :
    (kappaPointedModelFunctor agentOf).map f = kappaPointedModelHom f := (rfl)

/-- The pointed functor $\sigma : \mathcal{PM}^*_{A,\mathsf{At}} \to
\mathcal{SM}^*_{A,\mathsf{At}}$. -/
@[expose] noncomputable def sigmaPointedModelFunctor [Finite A] (agentOf : P → A) :
    PointedProperPEModel.{u, max u v, w} agentOf ⥤
      PointedSimplicialModelCat.{u, max u v, w} agentOf where
  obj M :=
    { toModel := (sigmaModelFunctor agentOf).obj M.toProper
      point := worldFacet
        ⟨M.toProper.model.frame, PartialEpistemicModel.isProper_iff.mp M.toProper.isProper⟩
        M.point }
  map {M N} f := sigmaPointedModelHom M.toProper.isProper N.toProper.isProper f
  map_id M := SimplicialModel.PointedHom.ext <| SimplicialModel.Hom.ext <| by
    rw [sigmaPointedModelHom_hom, sigmaModelHom_map, PointedSimplicialModelCat.id_hom,
      SimplicialModelCat.id_map]
    refine Eq.trans (congrArg sigmaMap ?_) (sigmaMap_id (toProperPEFrame M.toProper))
    apply ObjectProperty.hom_ext; rw [PointedProperPEModel.id_hom, ProperPEModel.id_frameHom]; rfl
  map_comp {M N Q} f g := SimplicialModel.PointedHom.ext <| SimplicialModel.Hom.ext <| by
    let o (X : PointedProperPEModel.{u, max u v, w} agentOf) :
        PointedSimplicialModelCat.{u, max u v, w} agentOf :=
      { toModel := (sigmaModelFunctor agentOf).obj X.toProper
        point := worldFacet (toProperPEFrame X.toProper) X.point }
    let f' : o M ⟶ o N := sigmaPointedModelHom M.toProper.isProper N.toProper.isProper f
    let g' : o N ⟶ o Q := sigmaPointedModelHom N.toProper.isProper Q.toProper.isProper g
    change (sigmaPointedModelHom M.toProper.isProper Q.toProper.isProper (f ≫ g)).hom.map =
      (f' ≫ g').hom.map
    rw [sigmaPointedModelHom_hom, sigmaModelHom_map, PointedSimplicialModelCat.comp_hom f' g',
      SimplicialModelCat.comp_map]; dsimp only [f', g']
    rw [sigmaPointedModelHom_hom, sigmaPointedModelHom_hom, sigmaModelHom_map, sigmaModelHom_map]
    refine Eq.trans (congrArg sigmaMap ?_) (sigmaMap_comp _ _)
    apply ObjectProperty.hom_ext; rw [PointedProperPEModel.comp_hom, ProperPEModel.comp_frameHom]
    rfl

@[simp] theorem sigmaPointedModelFunctor_obj_toModel [Finite A] (agentOf : P → A)
    (M : PointedProperPEModel.{u, max u v, w} agentOf) :
    ((sigmaPointedModelFunctor agentOf).obj M).toModel =
      (sigmaModelFunctor agentOf).obj M.toProper := (rfl)
@[simp] theorem sigmaPointedModelFunctor_map [Finite A] (agentOf : P → A)
    {M N : PointedProperPEModel.{u, max u v, w} agentOf} (f : M ⟶ N) :
    (sigmaPointedModelFunctor agentOf).map f =
      sigmaPointedModelHom M.toProper.isProper N.toProper.isProper f := (rfl)

private noncomputable def sigmaKappaPointedModelObjIso [Finite A] (agentOf : P → A)
    (M : PointedProperPEModel.{u, max u v, w} agentOf) :
    (kappaPointedModelFunctor.{u, max u v, w} agentOf).obj
        ((sigmaPointedModelFunctor.{u, v, w} agentOf).obj M) ≅ M :=
  let P_M := toProperPEFrame M.toProper
  { hom := { hom := (sigmaKappaModelIso.{u, v, w} agentOf).hom.app M.toProper
             mem_point := mem_sigmaKappaObjIso_hom_worldFacet P_M M.point }
    inv := { hom := (sigmaKappaModelIso.{u, v, w} agentOf).inv.app M.toProper
             mem_point := by
               change worldFacet P_M M.point ∈ (sigmaKappaObjIso P_M).inv.hom.toFun M.point
               rw [sigmaKappaObjIso_inv_toFun]; exact Set.mem_singleton _ }
    hom_inv_id := PartialEpistemicModel.PointedHom.ext <| PartialEpistemicModel.Hom.ext <| by
      rw [PointedProperPEModel.comp_hom, PointedProperPEModel.id_hom]
      exact congrArg (·.frameHom) ((sigmaKappaModelIso.{u, v, w} agentOf).hom_inv_id_app M.toProper)
    inv_hom_id := PartialEpistemicModel.PointedHom.ext <| PartialEpistemicModel.Hom.ext <| by
      rw [PointedProperPEModel.comp_hom, PointedProperPEModel.id_hom]
      exact congrArg (·.frameHom)
        ((sigmaKappaModelIso.{u, v, w} agentOf).inv_hom_id_app M.toProper) }

/-- Natural isomorphism $\kappa \circ \sigma \cong \mathbf{1}_{\mathcal{PM}^*_{A,\mathsf{At}}}$. -/
noncomputable def sigmaKappaPointedModelIso [Finite A] (agentOf : P → A) :
    sigmaPointedModelFunctor.{u, v, w} agentOf ⋙
        kappaPointedModelFunctor.{u, max u v, w} agentOf ≅
      𝟭 (PointedProperPEModel.{u, max u v, w} agentOf) :=
  NatIso.ofComponents (sigmaKappaPointedModelObjIso.{u, v, w} agentOf) fun f ↦
    PartialEpistemicModel.PointedHom.ext <| PartialEpistemicModel.Hom.ext <| by
      rw [Functor.comp_map, Functor.id_map, PointedProperPEModel.comp_hom,
        PointedProperPEModel.comp_hom]
      exact congrArg (·.frameHom) ((sigmaKappaModelIso.{u, v, w} agentOf).hom.naturality f.hom)

private noncomputable def idIsoKappaSigmaPointedModelObj [Finite A] (agentOf : P → A)
    (C : PointedSimplicialModelCat.{u, max u v, w} agentOf) :
    C ≅ (sigmaPointedModelFunctor.{u, v, w} agentOf).obj
      ((kappaPointedModelFunctor.{u, max u v, w} agentOf).obj C) :=
  let K := C.toModel.model.complex
  { hom :=
      { hom := (idIsoKappaSigmaModel.{u, v, w} agentOf).hom.app C.toModel
        map_point := fun u hu ↦ by
          change (idIsoKappaSigmaObj K).hom.toFun u ∈ (worldFacet (kappaProperObj K) C.point).1
          exact (worldFacet_val (kappaProperObj K) C.point).symm ▸
            (idIsoKappaSigmaObj_hom_apply K C.point hu).symm ▸
              mkSigmaVertex_mem_worldSimplex (kappaProperObj K) C.point (K.color u) _ }
    inv :=
      { hom := (idIsoKappaSigmaModel.{u, v, w} agentOf).inv.app C.toModel
        map_point := fun v hv ↦ by
          change v ∈ (worldFacet (kappaProperObj K) C.point).1 at hv
          obtain ⟨a, ha, rfl⟩ := (mem_worldSimplex_iff (M := kappaProperObj K)).mp
            (worldFacet_val (kappaProperObj K) C.point ▸ hv)
          have ha' : a ∈ facetColorSet K C.point := (kappaObj_alive_eq_facetColorSet K C.point) ▸ ha
          change (idIsoKappaSigmaObj K).inv.toFun (mkSigmaVertex (kappaObj K) C.point a ha) ∈
            C.point.1
          exact (idIsoKappaSigmaObj_inv_mkSigmaVertex K C.point a ha) ▸
            (K.vertexOfColor_spec C.point.mem a (mem_facetColorSet_iff.mp ha')).1 }
    hom_inv_id := SimplicialModel.PointedHom.ext <| SimplicialModel.Hom.ext <| by
      rw [PointedSimplicialModelCat.comp_hom, PointedSimplicialModelCat.id_hom]
      exact congrArg (·.map) ((idIsoKappaSigmaModel.{u, v, w} agentOf).hom_inv_id_app C.toModel)
    inv_hom_id := SimplicialModel.PointedHom.ext <| SimplicialModel.Hom.ext <| by
      rw [PointedSimplicialModelCat.comp_hom, PointedSimplicialModelCat.id_hom]
      exact congrArg (·.map) ((idIsoKappaSigmaModel.{u, v, w} agentOf).inv_hom_id_app C.toModel) }

/-- Natural isomorphism $\mathbf{1}_{\mathcal{SM}^*_{A,\mathsf{At}}} \cong \sigma \circ \kappa$. -/
noncomputable def idIsoKappaSigmaPointedModel [Finite A] (agentOf : P → A) :
    𝟭 (PointedSimplicialModelCat.{u, max u v, w} agentOf) ≅
      kappaPointedModelFunctor.{u, max u v, w} agentOf ⋙
        sigmaPointedModelFunctor.{u, v, w} agentOf :=
  NatIso.ofComponents (idIsoKappaSigmaPointedModelObj.{u, v, w} agentOf) fun f ↦
    SimplicialModel.PointedHom.ext <| SimplicialModel.Hom.ext <| by
      rw [Functor.id_map, Functor.comp_map, PointedSimplicialModelCat.comp_hom,
        PointedSimplicialModelCat.comp_hom]
      exact congrArg (·.map) ((idIsoKappaSigmaModel.{u, v, w} agentOf).hom.naturality f.hom)

/-- Equivalence between pointed local simplicial models $\mathcal{SM}^*_{A,\mathsf{At}}$ and
pointed proper local partial epistemic models $\mathcal{PM}^*_{A,\mathsf{At}}$
(`\label{thm:equiv2}`). -/
noncomputable def pointedSimplicialModelEquivPointedProperPEModel [Finite A] (agentOf : P → A) :
    PointedSimplicialModelCat.{u, max u v, w} agentOf ≌
      PointedProperPEModel.{u, max u v, w} agentOf :=
  CategoryTheory.Equivalence.mk (kappaPointedModelFunctor.{u, max u v, w} agentOf)
    (sigmaPointedModelFunctor.{u, v, w} agentOf) (idIsoKappaSigmaPointedModel agentOf)
    (sigmaKappaPointedModelIso agentOf)

@[simp] theorem pointedSimplicialModelEquivPointedProperPEModel_functor [Finite A]
    (agentOf : P → A) :
    (pointedSimplicialModelEquivPointedProperPEModel.{u, v, w} agentOf).functor =
      kappaPointedModelFunctor.{u, max u v, w} agentOf := (rfl)
@[simp] theorem pointedSimplicialModelEquivPointedProperPEModel_inverse [Finite A]
    (agentOf : P → A) :
    (pointedSimplicialModelEquivPointedProperPEModel.{u, v, w} agentOf).inverse =
      sigmaPointedModelFunctor.{u, v, w} agentOf := (rfl)

/-- Equivalence between pointed proper local partial epistemic models
$\mathcal{PM}^*_{A,\mathsf{At}}$ and pointed local simplicial models
$\mathcal{SM}^*_{A,\mathsf{At}}$ (`\label{thm:equiv2}`). -/
noncomputable def pointedProperPEModelEquivPointedSimplicialModel [Finite A] (agentOf : P → A) :
    PointedProperPEModel.{u, max u v, w} agentOf ≌
      PointedSimplicialModelCat.{u, max u v, w} agentOf :=
  (pointedSimplicialModelEquivPointedProperPEModel agentOf).symm

@[simp] theorem pointedProperPEModelEquivPointedSimplicialModel_functor [Finite A]
    (agentOf : P → A) :
    (pointedProperPEModelEquivPointedSimplicialModel.{u, v, w} agentOf).functor =
      sigmaPointedModelFunctor.{u, v, w} agentOf := (rfl)
@[simp] theorem pointedProperPEModelEquivPointedSimplicialModel_inverse [Finite A]
    (agentOf : P → A) :
    (pointedProperPEModelEquivPointedSimplicialModel.{u, v, w} agentOf).inverse =
      kappaPointedModelFunctor.{u, max u v, w} agentOf := (rfl)
end ModelEquivalence

/-! ### Truth Preservation Under $\kappa$ and $\sigma$ (`\label{prop:truth}`) -/

section TruthPreservation

/-- Truth preservation under $\kappa$ (`\label{prop:truth}`):
`(C, X) ⊨ φ ↔ (kappaModel C, X) ⊨ φ`. -/
theorem SimplicialModel.satisfies_kappaModel_iff {A : Type u} {P : Type w}
    (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) (φ : MultiModal.Formula A P) :
    C.Satisfies X φ ↔ (kappaModel C).Satisfies X φ := by
  induction φ generalizing X with
  | bot => exact (C.satisfies_bot X).trans ((kappaModel C).satisfies_bot X).symm
  | var p => exact (C.satisfies_var X p).trans ((kappaModel C).satisfies_var X p).symm
  | neg φ ih =>
    exact (C.satisfies_neg X φ).trans
      ((not_congr (ih X)).trans ((kappaModel C).satisfies_neg X φ).symm)
  | and φ ψ ih₁ ih₂ =>
    exact (C.satisfies_and X φ ψ).trans
      ((and_congr (ih₁ X) (ih₂ X)).trans ((kappaModel C).satisfies_and X φ ψ).symm)
  | box a φ ih =>
    exact (C.satisfies_box X a φ).trans
      ((forall_congr' fun Y ↦ imp_congr_right fun _ ↦ ih Y).trans
        ((kappaModel C).satisfies_box X a φ).symm)

/-- Symmetric form of `SimplicialModel.satisfies_kappaModel_iff`. -/
theorem PartialEpistemicModel.satisfies_kappaModel_iff {A : Type u} {P : Type w}
    (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) (φ : MultiModal.Formula A P) :
    (kappaModel C).Satisfies X φ ↔ C.Satisfies X φ :=
  (SimplicialModel.satisfies_kappaModel_iff C X φ).symm

/-- Truth preservation under $\sigma$ (`\label{prop:truth}`):
`(M, w) ⊨ φ ↔ (sigmaModel hM, worldFacet ⟨M.frame, ...⟩ w) ⊨ φ`. -/
theorem PartialEpistemicModel.satisfies_sigmaModel_iff {A : Type u} {P : Type w} [Finite A]
    {M : PartialEpistemicModel.{u, v, w} A P} (hM : M.IsProper) (w : M.frame.World)
    (φ : MultiModal.Formula A P) : M.Satisfies w φ ↔
      (sigmaModel hM).Satisfies
        (worldFacet ⟨M.frame, PartialEpistemicModel.isProper_iff.mp hM⟩ w) φ := by
  let P_M := peFrame hM
  induction φ generalizing w with
  | bot => exact (M.satisfies_bot w).trans ((sigmaModel hM).satisfies_bot (worldFacet P_M w)).symm
  | var p =>
    have hvar := (sigmaModel hM).satisfies_var (worldFacet P_M w) p
    rw [sigmaModel_label_worldFacet] at hvar; exact (M.satisfies_var w p).trans hvar.symm
  | neg φ ih =>
    exact (M.satisfies_neg w φ).trans
      ((not_congr (ih w)).trans ((sigmaModel hM).satisfies_neg (worldFacet P_M w) φ).symm)
  | and φ ψ ih₁ ih₂ =>
    exact (M.satisfies_and w φ ψ).trans ((and_congr (ih₁ w) (ih₂ w)).trans
      ((sigmaModel hM).satisfies_and (worldFacet P_M w) φ ψ).symm)
  | box a φ ih =>
    refine (M.satisfies_box w a φ).trans
      (Iff.trans ?_ ((sigmaModel hM).satisfies_box (worldFacet P_M w) a φ).symm)
    refine ⟨fun h X hX ↦ ?_, fun h w' hrel ↦ (ih w').mpr (h (worldFacet P_M w') ?_)⟩
    · let w' := (worldFacetEquiv P_M).symm X
      have hX_eq : X = worldFacet P_M w' := (worldFacet_worldFacetEquiv_symm P_M X).symm
      exact hX_eq ▸ (ih w').mp (h w' ((worldFacet_rel_iff (M := P_M)).mp
        ((mem_kappaObj_rel_iff (X := worldFacet P_M w) (Y := worldFacet P_M w')).mpr
          (hX_eq ▸ hX))))
    · exact (mem_kappaObj_rel_iff (X := worldFacet P_M w) (Y := worldFacet P_M w')).mp
        (worldFacet_rel_iff.mpr hrel)
end TruthPreservation

/-! ### Model-Level Completeness and Simplicial Completeness (\label{conj:completeness}) -/

section SimplicialCompleteness

/-- Model-level soundness and completeness of $\mathbf{KB4_n}$ with respect to partial epistemic
models (`\label{thm:completenessKB4}`). -/
theorem mem_logicKB4_iff_validOnPartialEpistemicModels {A : Type u} {P : Type v}
    (φ : MultiModal.Formula A P) : φ ∈ logicKB4 A P ↔
      ∀ (M : PartialEpistemicModel.{u, max u v, v} A P) (w : M.frame.World), M.Satisfies w φ := by
  refine ⟨fun hφ M w ↦ PartialEpistemicModel.satisfies_iff_kripkeSatisfies.mpr
    (soundness_logicKB4_partialEpistemicFrame hφ M.frame M.valuation w), fun hall ↦ ?_⟩
  refine (mem_logicKB4_iff_validOnPartialEpistemicFrames φ).mpr fun F V w ↦ ?_
  let M : PartialEpistemicModel.{u, max u v, v} A P := ⟨F, fun x ↦ { p : P | x ∈ V p }⟩
  have hval : M.valuation = V :=
    funext fun _ ↦ Set.ext fun _ ↦ PartialEpistemicModel.mem_valuation_iff (M := M)
  simpa [PartialEpistemicModel.satisfies_iff_kripkeSatisfies, hval] using hall M w

/-- Soundness of $\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$ on simplicial models
(`\label{cor:35}`). -/
theorem soundness_logicKB4NESA_simplicialModel {A : Type u} {P : Type w} [Fintype A]
    {φ : MultiModal.Formula A P} (hφ : φ ∈ logicKB4NESA A P)
    (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) : C.Satisfies X φ :=
  (SimplicialModel.satisfies_kappaModel_iff C X φ).mpr <|
    PartialEpistemicModel.satisfies_iff_kripkeSatisfies.mpr <|
      soundness_logicKB4NESA_properPEFrame hφ (kappaProperObj C.complex) (kappaModel C).valuation X

/-- Every simplicial model satisfies the non-emptiness axiom $\mathbf{NE}$ at every facet. -/
theorem simplicialModel_satisfies_axiomNE {A : Type u} {P : Type w} [Fintype A]
    (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) : C.Satisfies X axiomNE :=
  soundness_logicKB4NESA_simplicialModel axiomNE_mem_logicKB4NESA C X

/-- Every simplicial model satisfies every instance of the single-agent axiom
$\mathbf{SA}_a(\varphi)$ at every facet. -/
theorem simplicialModel_satisfies_axiomSA {A : Type u} {P : Type w} [Fintype A]
    (C : SimplicialModel.{u, v, w} A P) (X : C.complex.Facet) (a : A)
    (φ : MultiModal.Formula A P) : C.Satisfies X (axiomSA a φ) :=
  soundness_logicKB4NESA_simplicialModel (axiomSA_mem_logicKB4NESA a φ) C X

/-- Soundness and completeness of $\mathbf{KB4_n} + \mathbf{NE} + (\mathbf{SA}_a)_{a \in A}$ with
respect to simplicial models. -/
theorem mem_logicKB4NESA_iff_validOnSimplicialModels {A : Type u} {P : Type v} [Fintype A]
    (φ : MultiModal.Formula A P) : φ ∈ logicKB4NESA A P ↔
      ∀ (C : SimplicialModel.{u, max u v, v} A P) (X : C.complex.Facet), C.Satisfies X φ := by
  refine ⟨fun hφ C X ↦ soundness_logicKB4NESA_simplicialModel hφ C X, fun hall ↦ ?_⟩
  refine (mem_logicKB4NESA_iff_validOnProperPEFrames φ).mpr fun M V w ↦ ?_
  let M_mod : PartialEpistemicModel.{u, max u v, v} A P := ⟨M.obj, fun x ↦ { p : P | x ∈ V p }⟩
  have hval : M_mod.valuation = V :=
    funext fun _ ↦ Set.ext fun _ ↦ PartialEpistemicModel.mem_valuation_iff (M := M_mod)
  have hsat := hall (sigmaModel (M := M_mod) (PartialEpistemicModel.isProper_iff.mpr M.property))
    (worldFacet ⟨M_mod.frame, M.property⟩ w)
  have hsat' := (PartialEpistemicModel.satisfies_sigmaModel_iff (M := M_mod)
    (PartialEpistemicModel.isProper_iff.mpr M.property) w φ).mpr hsat
  simpa [PartialEpistemicModel.satisfies_iff_kripkeSatisfies, hval] using hsat'

end SimplicialCompleteness

end Papers.arxiv_2108_10293
