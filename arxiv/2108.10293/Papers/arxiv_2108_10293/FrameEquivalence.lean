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
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence
public import Papers.arxiv_2108_10293.PartialEpistemic
public import Papers.arxiv_2108_10293.Simplicial

import Mathlib.Data.Set.Finite.Basic

/-!
# Equivalence Between Chromatic Simplicial Complexes and Proper Partial Epistemic Frames

This module constructs $\kappa : \mathsf{SimCpx}_A \to \mathsf{KPER}^{\mathrm{proper}}_A$ and
$\sigma : \mathsf{KPER}^{\mathrm{proper}}_A \to \mathsf{SimCpx}_A$ over a finite set of agents
`A`, proves that they form an equivalence of categories under standard Lean axioms, and deduces the
restricted equivalence between pure chromatic simplicial complexes $\mathsf{PureSimCpx}_A$ and
proper epistemic frames $\mathsf{EFrame}^{\mathrm{proper}}_A$.

## Main declarations

- `Papers.arxiv_2108_10293.kappaObj`, `Papers.arxiv_2108_10293.kappaProperObj`: the proper
  partial epistemic frame $\kappa(\mathcal{C})$ of facets of a chromatic simplicial complex.
- `Papers.arxiv_2108_10293.kappaMap`, `Papers.arxiv_2108_10293.kappaFunctor`: functorial action
  of $\kappa$ on chromatic simplicial maps.
- `Papers.arxiv_2108_10293.SigmaVertex`, `Papers.arxiv_2108_10293.worldSimplex`,
  `Papers.arxiv_2108_10293.sigmaObj`: the chromatic simplicial complex $\sigma(M)$ associated with
  a proper partial epistemic frame.
- `Papers.arxiv_2108_10293.worldFacetEquiv`: bijection between worlds of $M$ and facets of
  $\sigma(M)$.
- `Papers.arxiv_2108_10293.sigmaMap`, `Papers.arxiv_2108_10293.sigmaFunctor`: choice-independent
  action of $\sigma$ on morphisms of proper partial epistemic frames.
- `Papers.arxiv_2108_10293.sigmaKappaIso`, `Papers.arxiv_2108_10293.idIsoKappaSigma`,
  `Papers.arxiv_2108_10293.properPEFrameEquivSimCpx`,
  `Papers.arxiv_2108_10293.simCpxEquivProperPEFrame`: categorical equivalence between
  $\mathsf{KPER}^{\mathrm{proper}}_A$ and $\mathsf{SimCpx}_A$.
- `Papers.arxiv_2108_10293.pureSimCpxEquivProperEFrame`: restricted equivalence between
  $\mathsf{PureSimCpx}_A$ and $\mathsf{EFrame}^{\mathrm{proper}}_A$.

## Source correspondence

- `stacs22-arxiv.tex` (`\label{thm:gandalf}`, `\label{sec:equiv}`,
  `\label{def:adjF}`, `\label{lemma:proper}`, `\label{prop:mor}`, `\label{prop:kappafunctorial}`,
  `\label{def:adjG}`, `\label{lemma:facets}`, `\label{def:Gmor}`, `\label{prop:sigmafunctorial}`,
  `\label{thm:equiv}`, Remark 26, `arXiv:2108.10293v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2108_10293

open CategoryTheory
open PartialEpistemicFrame (ProperPEFrame properPEFrameProperty)

universe u v

/-! ### Functor $\kappa$ from Chromatic Simplicial Complexes to Proper Partial Epistemic Frames -/

section Kappa

variable {A : Type u}

/-- The partial epistemic frame $\kappa(\mathcal{C})$ associated with a chromatic simplicial complex
`C`: its worlds are the facets of `C`, and two facets are `a`-indistinguishable iff they share a
vertex of colour `a`. -/
@[expose] def kappaObj (C : ChromaticSimplicialComplex.{u, v} A) :
    PartialEpistemicFrame.{u, v} A where
  World := C.Facet
  rel a := { p : C.Facet × C.Facet | ∃ v : C.Vertex, v ∈ p.1.1 ∧ v ∈ p.2.1 ∧ C.color v = a }
  isSymm_rel _ := ⟨fun _ _ ⟨v, hv₁, hv₂, hcol⟩ ↦ ⟨v, hv₂, hv₁, hcol⟩⟩
  isTrans_rel _ := ⟨fun _ Y _ ⟨v₁, hv₁X, hv₁Y, hc₁⟩ ⟨v₂, hv₂Y, hv₂Z, hc₂⟩ ↦ by
    have heq : v₁ = v₂ := C.eq_of_mem_of_color_eq Y.mem hv₁Y hv₂Y (hc₁.trans hc₂.symm)
    exact ⟨v₁, hv₁X, heq ▸ hv₂Z, hc₁⟩⟩

@[simp]
theorem kappaObj_world (C : ChromaticSimplicialComplex.{u, v} A) :
    (kappaObj C).World = C.Facet := (rfl)

/-- Two facets `X` and `Y` of `C` are `a`-related in `kappaObj C` iff they share an `a`-coloured
vertex. -/
@[simp]
theorem mem_kappaObj_rel_iff {C : ChromaticSimplicialComplex.{u, v} A} {a : A}
    {X Y : C.Facet} :
    (X, Y) ∈ (kappaObj C).rel a ↔ ∃ v : C.Vertex, v ∈ X.1 ∧ v ∈ Y.1 ∧ C.color v = a :=
  Iff.rfl

/-- Agent `a` is alive in facet `X` of `kappaObj C` iff `X` contains a vertex of colour `a`. -/
theorem mem_kappaObj_alive_iff {C : ChromaticSimplicialComplex.{u, v} A} {X : C.Facet}
    {a : A} :
    a ∈ (kappaObj C).alive X ↔ ∃ v ∈ X.1, C.color v = a := by
  refine ((kappaObj C).mem_alive_iff (w := X) (a := a)).trans ?_
  exact ⟨fun ⟨v, hv, _, hc⟩ ↦ ⟨v, hv, hc⟩, fun ⟨v, hv, hc⟩ ↦ ⟨v, hv, hv, hc⟩⟩

/-- For every chromatic simplicial complex `C`, its associated partial epistemic frame `kappaObj C`
is proper. -/
theorem kappaObj_isProper (C : ChromaticSimplicialComplex.{u, v} A) :
    (kappaObj C).IsProper := by
  rw [PartialEpistemicFrame.isProper_def]
  intro X Y
  by_cases hXY : X = Y
  · obtain ⟨v, hv⟩ := X.nonempty
    exact ⟨C.color v, (mem_kappaObj_alive_iff (X := X)).mpr ⟨v, hv, rfl⟩,
      fun hne ↦ absurd hXY hne⟩
  · have hnot : ¬ (X.1 ⊆ Y.1) := X.not_subset_of_ne hXY
    obtain ⟨v, hvX, hvY⟩ := Finset.not_subset.mp hnot
    refine ⟨C.color v, (mem_kappaObj_alive_iff (X := X)).mpr ⟨v, hvX, rfl⟩, fun _ hrel ↦ ?_⟩
    obtain ⟨v', hv'X, hv'Y, hc'⟩ := (mem_kappaObj_rel_iff (X := X) (Y := Y)).mp hrel
    have heq : v = v' := C.eq_of_mem_of_color_eq X.mem hvX hv'X hc'.symm
    exact hvY (heq ▸ hv'Y)

/-- The object $\kappa(\mathcal{C})$ bundled in the category `ProperPEFrame A` of proper partial
epistemic frames. -/
@[expose] def kappaProperObj (C : ChromaticSimplicialComplex.{u, v} A) :
    ProperPEFrame.{u, v} A where
  obj := kappaObj C
  property := kappaObj_isProper C

@[simp]
theorem kappaProperObj_obj (C : ChromaticSimplicialComplex.{u, v} A) :
    (kappaProperObj C).obj = kappaObj C := (rfl)

/-- Action of $\kappa$ on a chromatic simplicial map `f : C ⟶ D`, sending each facet `X` of `C` to
the set of facets `Z` of `D` containing the image `f(X)`. -/
def kappaMap [Finite A] {C D : ChromaticSimplicialComplex.{u, v} A} (f : C ⟶ D) :
    kappaObj C ⟶ kappaObj D where
  toFun X := { Z : D.Facet | ∀ v ∈ X.1, f.toFun v ∈ Z.1 }
  map_rel' a X Y hXY _ _ hZ hT := by
    obtain ⟨v, hvX, hvY, hcol⟩ := (mem_kappaObj_rel_iff (X := X) (Y := Y)).mp hXY
    exact ⟨f.toFun v, hZ v hvX, hT v hvY, (ChromaticSimplicialMap.hom_color_apply f v).trans hcol⟩
  saturated' X := by
    obtain ⟨τ, hτ, hτ_coe⟩ := f.map_simplex' X.mem
    obtain ⟨Z, hτZ⟩ := ChromaticSimplicialComplex.exists_facet_superset hτ
    have hZX : ∀ v ∈ X.1, f.toFun v ∈ Z.1 := by
      intro v hvX
      have hmem : f.toFun v ∈ (τ : Set D.Vertex) := by
        rw [hτ_coe]
        exact Set.mem_image_of_mem f.toFun hvX
      exact hτZ hmem
    refine ⟨Z, hZX, ?_⟩
    ext Z'
    refine Iff.trans ?_ ((kappaObj D).mem_sat_iff (w := Z) (w' := Z')).symm
    constructor
    · intro hZ' a ha
      obtain ⟨v, hvX, hcol⟩ := (mem_kappaObj_alive_iff (X := X)).mp ha
      exact ⟨f.toFun v, hZX v hvX, hZ' v hvX,
        (ChromaticSimplicialMap.hom_color_apply f v).trans hcol⟩
    · intro hsat v hvX
      have ha : C.color v ∈ (kappaObj C).alive X :=
        (mem_kappaObj_alive_iff (X := X)).mpr ⟨v, hvX, rfl⟩
      obtain ⟨w, hwZ, hwZ', hwcol⟩ :=
        (mem_kappaObj_rel_iff (X := Z) (Y := Z')).mp (hsat (C.color v) ha)
      have heq : f.toFun v = w := D.eq_of_mem_of_color_eq Z.mem (hZX v hvX) hwZ
        ((ChromaticSimplicialMap.hom_color_apply f v).trans hwcol.symm)
      exact heq ▸ hwZ'

/-- A facet `Z` of `D` belongs to `(kappaMap f).toFun X` iff `f` maps every vertex of `X` into
`Z`. -/
@[simp]
theorem mem_kappaMap_toFun_iff [Finite A] {C D : ChromaticSimplicialComplex.{u, v} A}
    (f : C ⟶ D) {X : C.Facet} {Z : D.Facet} :
    Z ∈ (kappaMap f).toFun X ↔ ∀ v ∈ X.1, f.toFun v ∈ Z.1 :=
  Iff.rfl

/-- `kappaMap` preserves identity morphisms. -/
@[simp]
theorem kappaMap_id [Finite A] (C : ChromaticSimplicialComplex.{u, v} A) :
    kappaMap (𝟙 C) = 𝟙 (kappaObj C) := by
  apply PartialEpistemicFrame.hom_ext
  funext X
  ext Z
  change (∀ v ∈ X.1, (𝟙 C : C ⟶ C).toFun v ∈ Z.1) ↔
    Z ∈ (𝟙 (kappaObj C) : kappaObj C ⟶ kappaObj C).toFun X
  rw [PartialEpistemicFrame.hom_id_toFun,
    (kappaObj C).sat_alive_eq_singleton (kappaObj_isProper C) X, Set.mem_singleton_iff]
  refine ⟨fun hsub ↦ ?_, ?_⟩
  · have hsub' : X.1 ⊆ Z.1 := fun v hv ↦ by
      simpa only [ChromaticSimplicialMap.hom_id_toFun] using hsub v hv
    exact ChromaticSimplicialComplex.Facet.ext (X.eq_of_subset Z.mem hsub')
  · rintro rfl v hv
    simpa only [ChromaticSimplicialMap.hom_id_toFun] using hv

/-- `kappaMap` preserves composition of chromatic simplicial maps. -/
@[simp]
theorem kappaMap_comp [Finite A] {C D E : ChromaticSimplicialComplex.{u, v} A}
    (f : C ⟶ D) (g : D ⟶ E) :
    kappaMap (f ≫ g) = kappaMap f ≫ kappaMap g := by
  apply PartialEpistemicFrame.hom_ext
  funext X
  ext Z'
  obtain ⟨Y, hY⟩ := (kappaMap f).nonempty X
  obtain ⟨Z, hZ⟩ := (kappaMap g).nonempty Y
  rw [PartialEpistemicFrame.hom_comp_toFun_eq_sat (kappaMap f) (kappaMap g) hY hZ]
  refine Iff.trans ?_ ((kappaObj E).mem_sat_iff (w := Z) (w' := Z')).symm
  have hZX : ∀ v ∈ X.1, g.toFun (f.toFun v) ∈ Z.1 := fun v hvX ↦ hZ (f.toFun v) (hY v hvX)
  constructor
  · intro hZ' a ha
    obtain ⟨v, hvX, hcol⟩ := (mem_kappaObj_alive_iff (X := X)).mp ha
    have hvZ' : g.toFun (f.toFun v) ∈ Z'.1 := by
      simpa only [ChromaticSimplicialMap.hom_comp_toFun] using hZ' v hvX
    refine ⟨g.toFun (f.toFun v), hZX v hvX, hvZ', ?_⟩
    rw [ChromaticSimplicialMap.hom_color_apply, ChromaticSimplicialMap.hom_color_apply, hcol]
  · intro hsat v hvX
    have ha : C.color v ∈ (kappaObj C).alive X :=
      (mem_kappaObj_alive_iff (X := X)).mpr ⟨v, hvX, rfl⟩
    obtain ⟨w, hwZ, hwZ', hwcol⟩ :=
      (mem_kappaObj_rel_iff (X := Z) (Y := Z')).mp (hsat (C.color v) ha)
    have hcol : E.color (g.toFun (f.toFun v)) = E.color w := by
      rw [ChromaticSimplicialMap.hom_color_apply, ChromaticSimplicialMap.hom_color_apply, hwcol]
    have heq : g.toFun (f.toFun v) = w := E.eq_of_mem_of_color_eq Z.mem (hZX v hvX) hwZ hcol
    simpa [ChromaticSimplicialMap.hom_comp_toFun, heq] using hwZ'

/-- The functor $\kappa : \mathsf{SimCpx}_A \to \mathsf{KPER}^{\mathrm{proper}}_A$ from chromatic
simplicial complexes to proper partial epistemic frames. -/
@[expose] def kappaFunctor [Finite A] :
    ChromaticSimplicialComplex.{u, v} A ⥤ ProperPEFrame.{u, v} A where
  obj := kappaProperObj
  map f := ObjectProperty.homMk (kappaMap f)
  map_id C := ObjectProperty.hom_ext _ (kappaMap_id C)
  map_comp f g := ObjectProperty.hom_ext _ (kappaMap_comp f g)

@[simp]
theorem kappaFunctor_obj [Finite A] (C : ChromaticSimplicialComplex.{u, v} A) :
    kappaFunctor.obj C = kappaProperObj C := (rfl)

@[simp]
theorem kappaFunctor_map_hom [Finite A] {C D : ChromaticSimplicialComplex.{u, v} A}
    (f : C ⟶ D) :
    (kappaFunctor.map f).hom = kappaMap f := (rfl)

end Kappa

/-! ### Functor $\sigma$ from Proper Partial Epistemic Frames to Chromatic Simplicial Complexes -/

section Sigma

variable {A : Type u}

/-- Vertices of the simplicial complex $\sigma(M)$ associated with a partial epistemic frame `M`:
pairs `(a, [w]_a)` for worlds `w : M.World` and agents `a ∈ M.alive w`. -/
@[expose] def SigmaVertex (M : PartialEpistemicFrame.{u, v} A) : Type (max u v) :=
  { p : A × Set M.World // ∃ w : M.World, p.1 ∈ M.alive w ∧ p.2 = M.equivClass p.1 w }

/-- Construct the vertex $v^w_a = (a, [w]_a)$ of $\sigma(M)$ from a world `w` and an alive agent
`a ∈ M.alive w`. -/
@[expose] def mkSigmaVertex (M : PartialEpistemicFrame.{u, v} A) (w : M.World) (a : A)
    (ha : a ∈ M.alive w) : SigmaVertex M :=
  ⟨(a, M.equivClass a w), ⟨w, ha, rfl⟩⟩

@[simp]
theorem mkSigmaVertex_color (M : PartialEpistemicFrame.{u, v} A) (w : M.World) (a : A)
    (ha : a ∈ M.alive w) :
    (mkSigmaVertex M w a ha).1.1 = a := (rfl)

@[simp]
theorem mkSigmaVertex_equivClass (M : PartialEpistemicFrame.{u, v} A) (w : M.World) (a : A)
    (ha : a ∈ M.alive w) :
    (mkSigmaVertex M w a ha).1.2 = M.equivClass a w := (rfl)

/-- Every vertex `v : SigmaVertex M` is of the form `mkSigmaVertex M w a ha` for some world
`w` and alive agent `a`. -/
theorem exists_mkSigmaVertex_eq (M : PartialEpistemicFrame.{u, v} A) (v : SigmaVertex M) :
    ∃ (w : M.World) (a : A) (ha : a ∈ M.alive w), v = mkSigmaVertex M w a ha := by
  obtain ⟨w, ha, hcls⟩ := v.2
  exact ⟨w, v.1.1, ha, Subtype.ext (Prod.ext rfl hcls)⟩

/-- Two `a`-coloured vertices $v^w_a$ and $v^{w'}_a$ in `SigmaVertex M` are equal iff
`(w, w') ∈ M.rel a`. -/
@[simp]
theorem mkSigmaVertex_eq_iff {M : PartialEpistemicFrame.{u, v} A} {w w' : M.World} {a : A}
    (ha : a ∈ M.alive w) (ha' : a ∈ M.alive w') :
    mkSigmaVertex M w a ha = mkSigmaVertex M w' a ha' ↔ (w, w') ∈ M.rel a := by
  constructor
  · intro heq
    have hcls : M.equivClass a w = M.equivClass a w' :=
      congrArg (fun x : SigmaVertex M ↦ x.1.2) heq
    exact M.rel_of_mem_alive_of_equivClass_eq ha hcls
  · intro hrel
    exact Subtype.ext (Prod.ext rfl (M.equivClass_eq_of_rel hrel))

/-- General equality criterion for `mkSigmaVertex` with possibly distinct agent arguments. -/
theorem mkSigmaVertex_eq_iff' {M : PartialEpistemicFrame.{u, v} A} {w w' : M.World} {a b : A}
    (ha : a ∈ M.alive w) (hb : b ∈ M.alive w') :
    mkSigmaVertex M w a ha = mkSigmaVertex M w' b hb ↔ a = b ∧ (w, w') ∈ M.rel a := by
  constructor
  · intro heq
    have hab : a = b := congrArg (fun x : SigmaVertex M ↦ x.1.1) heq
    subst hab
    exact ⟨rfl, (mkSigmaVertex_eq_iff ha hb).mp heq⟩
  · rintro ⟨rfl, hrel⟩
    exact (mkSigmaVertex_eq_iff ha hb).mpr hrel

private theorem worldSimplexSet_finite [Finite A] (M : ProperPEFrame.{u, v} A) (w : M.obj.World) :
    { v : SigmaVertex M.obj |
      ∃ (a : A) (ha : a ∈ M.obj.alive w), v = mkSigmaVertex M.obj w a ha }.Finite := by
  refine (Set.finite_range
    (fun x : { a : A // a ∈ M.obj.alive w } ↦ mkSigmaVertex M.obj w x.1 x.2)).subset ?_
  rintro v ⟨a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

/-- The finite vertex set $X_w = \{ v^w_a \mid a \in \overline{w} \}$ associated with a world `w` of
a proper partial epistemic frame `M` over `[Finite A]`. -/
noncomputable def worldSimplex [Finite A] (M : ProperPEFrame.{u, v} A) (w : M.obj.World) :
    Finset (SigmaVertex M.obj) :=
  (worldSimplexSet_finite M w).toFinset

/-- Membership in `worldSimplex M w` characterizes vertices of the form $v^w_a$ with
`a ∈ M.obj.alive w`. -/
@[simp]
theorem mem_worldSimplex_iff [Finite A] {M : ProperPEFrame.{u, v} A} {w : M.obj.World}
    {v : SigmaVertex M.obj} :
    v ∈ worldSimplex M w ↔
      ∃ (a : A) (ha : a ∈ M.obj.alive w), v = mkSigmaVertex M.obj w a ha := by
  simp [worldSimplex]

/-- Each vertex $v^w_a$ belongs to its generating simplex `worldSimplex M w`. -/
theorem mkSigmaVertex_mem_worldSimplex [Finite A] (M : ProperPEFrame.{u, v} A) (w : M.obj.World)
    (a : A) (ha : a ∈ M.obj.alive w) :
    mkSigmaVertex M.obj w a ha ∈ worldSimplex M w :=
  mem_worldSimplex_iff.mpr ⟨a, ha, rfl⟩

/-- A vertex $v^w_a$ belongs to `worldSimplex M w'` iff `(w, w') ∈ M.obj.rel a`. -/
theorem mkSigmaVertex_mem_worldSimplex_iff [Finite A] {M : ProperPEFrame.{u, v} A}
    {w w' : M.obj.World} {a : A} (ha : a ∈ M.obj.alive w) :
    mkSigmaVertex M.obj w a ha ∈ worldSimplex M w' ↔ (w, w') ∈ M.obj.rel a := by
  rw [mem_worldSimplex_iff]
  constructor
  · rintro ⟨b, hb, heq⟩
    exact ((mkSigmaVertex_eq_iff' ha hb).mp heq).2
  · intro hrel
    exact ⟨a, M.obj.mem_alive_iff.mpr (M.obj.rel_refl_right hrel),
      (mkSigmaVertex_eq_iff ha _).mpr hrel⟩

/-- Every `worldSimplex M w` of a proper partial epistemic frame is nonempty. -/
theorem worldSimplex_nonempty [Finite A] (M : ProperPEFrame.{u, v} A) (w : M.obj.World) :
    (worldSimplex M w).Nonempty := by
  obtain ⟨a, ha⟩ := PartialEpistemicFrame.exists_alive_of_isProper M.property w
  exact ⟨mkSigmaVertex M.obj w a ha, mkSigmaVertex_mem_worldSimplex M w a ha⟩

/-- For a proper partial epistemic frame `M`, `worldSimplex M w ⊆ worldSimplex M w'` holds iff
`w = w'`. -/
@[simp]
theorem worldSimplex_subset_iff [Finite A] {M : ProperPEFrame.{u, v} A}
    {w w' : M.obj.World} :
    worldSimplex M w ⊆ worldSimplex M w' ↔ w = w' := by
  refine ⟨fun hsub ↦ ?_, fun h ↦ h ▸ Finset.Subset.rfl⟩
  by_contra hne
  have hprop : M.obj.IsProper := M.property
  rw [PartialEpistemicFrame.isProper_def] at hprop
  obtain ⟨a, ha, hdist⟩ := hprop w w'
  have hmem := hsub (mkSigmaVertex_mem_worldSimplex M w a ha)
  exact hdist hne ((mkSigmaVertex_mem_worldSimplex_iff ha).mp hmem)

/-- The chromatic simplicial complex $\sigma(M)$ associated with a proper partial epistemic frame
`M` over `[Finite A]`. -/
@[expose] noncomputable def sigmaObj [Finite A] (M : ProperPEFrame.{u, v} A) :
    ChromaticSimplicialComplex.{u, max u v} A where
  Vertex := SigmaVertex M.obj
  complex :=
    { faces := { Y : Finset (SigmaVertex M.obj) |
        Y.Nonempty ∧ ∃ w : M.obj.World, Y ⊆ worldSimplex M w }
      isRelLowerSet_faces := fun {_} ⟨hne, w, hYw⟩ ↦
        ⟨hne, fun _ hZY hZne ↦ ⟨hZne, w, hZY.trans hYw⟩⟩
      singleton_mem := fun v ↦ by
        obtain ⟨w, a, ha, rfl⟩ := exists_mkSigmaVertex_eq M.obj v
        exact ⟨Finset.singleton_nonempty _, w,
          Finset.singleton_subset_iff.mpr (mkSigmaVertex_mem_worldSimplex M w a ha)⟩ }
  color v := v.1.1
  color_injOn := fun _ ⟨_, w, hYw⟩ v₁ hv₁ v₂ hv₂ hcol ↦ by
    obtain ⟨a₁, ha₁, rfl⟩ := mem_worldSimplex_iff.mp (hYw hv₁)
    obtain ⟨a₂, ha₂, rfl⟩ := mem_worldSimplex_iff.mp (hYw hv₂)
    change a₁ = a₂ at hcol
    subst hcol
    rfl

@[simp]
theorem sigmaObj_vertex [Finite A] (M : ProperPEFrame.{u, v} A) :
    (sigmaObj M).Vertex = SigmaVertex M.obj := (rfl)

@[simp]
theorem sigmaObj_color [Finite A] (M : ProperPEFrame.{u, v} A) (v : SigmaVertex M.obj) :
    (sigmaObj M).color v = v.1.1 := (rfl)

/-- A finite vertex set `Y` is a simplex of `sigmaObj M` iff it is nonempty and contained in
`worldSimplex M w` for some world `w`. -/
@[simp]
theorem mem_sigmaObj_complex_iff [Finite A] {M : ProperPEFrame.{u, v} A}
    {Y : Finset (SigmaVertex M.obj)} :
    Y ∈ (sigmaObj M).complex ↔ Y.Nonempty ∧ ∃ w : M.obj.World, Y ⊆ worldSimplex M w :=
  Iff.rfl

/-- Each `worldSimplex M w` is a maximal simplex (facet) of `sigmaObj M`. -/
noncomputable def worldFacet [Finite A] (M : ProperPEFrame.{u, v} A) (w : M.obj.World) :
    (sigmaObj M).Facet :=
  ⟨worldSimplex M w,
    ⟨worldSimplex_nonempty M w, w, Finset.Subset.rfl⟩,
    fun _ ⟨_, w', hYw'⟩ hwY ↦ by
      have hww' : w = w' := worldSimplex_subset_iff.mp (hwY.trans hYw')
      exact hww' ▸ hYw'⟩

@[simp]
theorem worldFacet_val [Finite A] (M : ProperPEFrame.{u, v} A) (w : M.obj.World) :
    (worldFacet M w).1 = worldSimplex M w := (rfl)

private noncomputable def facetWorld [Finite A] (M : ProperPEFrame.{u, v} A)
    (X : (sigmaObj M).Facet) : M.obj.World :=
  Classical.choose (mem_sigmaObj_complex_iff.mp X.mem).2

private theorem worldFacet_facetWorld [Finite A] (M : ProperPEFrame.{u, v} A)
    (X : (sigmaObj M).Facet) :
    worldFacet M (facetWorld M X) = X := by
  have hsub : X.1 ⊆ worldSimplex M (facetWorld M X) :=
    Classical.choose_spec (mem_sigmaObj_complex_iff.mp X.mem).2
  exact ChromaticSimplicialComplex.Facet.ext
    (X.eq_of_subset (worldFacet M (facetWorld M X)).mem hsub)

/-- Bijection between the worlds of a proper partial epistemic frame `M` and the facets of its
associated chromatic simplicial complex `sigmaObj M`. -/
noncomputable def worldFacetEquiv [Finite A] (M : ProperPEFrame.{u, v} A) :
    M.obj.World ≃ (sigmaObj M).Facet where
  toFun := worldFacet M
  invFun := facetWorld M
  left_inv w := by
    have heq := congrArg Subtype.val (worldFacet_facetWorld M (worldFacet M w))
    exact worldSimplex_subset_iff.mp heq.le
  right_inv := worldFacet_facetWorld M

@[simp]
theorem worldFacetEquiv_apply [Finite A] (M : ProperPEFrame.{u, v} A) (w : M.obj.World) :
    worldFacetEquiv M w = worldFacet M w := (rfl)

@[simp]
theorem worldFacetEquiv_symm_worldFacet [Finite A] (M : ProperPEFrame.{u, v} A)
    (w : M.obj.World) :
    (worldFacetEquiv M).symm (worldFacet M w) = w :=
  (worldFacetEquiv M).symm_apply_apply w

@[simp]
theorem worldFacet_worldFacetEquiv_symm [Finite A] (M : ProperPEFrame.{u, v} A)
    (X : (sigmaObj M).Facet) :
    worldFacet M ((worldFacetEquiv M).symm X) = X :=
  (worldFacetEquiv M).apply_symm_apply X

/-- Two facets `worldFacet M w` and `worldFacet M w'` are `a`-indistinguishable in
`kappaObj (sigmaObj M)` iff `(w, w') ∈ M.obj.rel a`. -/
theorem worldFacet_rel_iff [Finite A] {M : ProperPEFrame.{u, v} A}
    {w w' : M.obj.World} {a : A} :
    (worldFacet M w, worldFacet M w') ∈ (kappaObj (sigmaObj M)).rel a ↔
      (w, w') ∈ M.obj.rel a := by
  rw [mem_kappaObj_rel_iff]
  constructor
  · rintro ⟨v, hvw, hvw', hcol⟩
    obtain ⟨b, hb, rfl⟩ := mem_worldSimplex_iff.mp hvw
    change b = a at hcol
    subst hcol
    exact (mkSigmaVertex_mem_worldSimplex_iff hb).mp hvw'
  · intro hrel
    have ha : a ∈ M.obj.alive w := M.obj.mem_alive_iff.mpr (M.obj.rel_refl_left hrel)
    exact ⟨mkSigmaVertex M.obj w a ha, mkSigmaVertex_mem_worldSimplex M w a ha,
      (mkSigmaVertex_mem_worldSimplex_iff ha).mpr hrel, rfl⟩

/-- Alive agents in `worldFacet M w` under `kappaObj (sigmaObj M)` coincide with `M.obj.alive w`. -/
theorem mem_alive_worldFacet_iff [Finite A] {M : ProperPEFrame.{u, v} A}
    {w : M.obj.World} {a : A} :
    a ∈ (kappaObj (sigmaObj M)).alive (worldFacet M w) ↔ a ∈ M.obj.alive w := by
  refine ((kappaObj (sigmaObj M)).mem_alive_iff (w := worldFacet M w) (a := a)).trans ?_
  exact worldFacet_rel_iff.trans M.obj.mem_alive_iff.symm

private noncomputable def sigmaMapFun {M N : ProperPEFrame.{u, v} A} (f : M ⟶ N)
    (v : SigmaVertex M.obj) : SigmaVertex N.obj :=
  let w₀ := Classical.choose v.2
  let hw₀ := Classical.choose_spec v.2
  let w' := Classical.choose (f.hom.nonempty w₀)
  let hw' := Classical.choose_spec (f.hom.nonempty w₀)
  mkSigmaVertex N.obj w' v.1.1 (f.hom.alive_subset hw' hw₀.1)

private theorem sigmaMapFun_mkSigmaVertex {M N : ProperPEFrame.{u, v} A} (f : M ⟶ N)
    {w : M.obj.World} {a : A} (ha : a ∈ M.obj.alive w)
    {u' : N.obj.World} (hu' : u' ∈ f.hom.toFun w) :
    sigmaMapFun f (mkSigmaVertex M.obj w a ha) =
      mkSigmaVertex N.obj u' a (f.hom.alive_subset hu' ha) := by
  let v := mkSigmaVertex M.obj w a ha
  let w₀ := Classical.choose v.2
  have hw₀ := Classical.choose_spec v.2
  let w' := Classical.choose (f.hom.nonempty w₀)
  have hw' := Classical.choose_spec (f.hom.nonempty w₀)
  have hrelM : (w, w₀) ∈ M.obj.rel a :=
    M.obj.rel_of_mem_alive_of_equivClass_eq ha hw₀.2
  have hrelN : (w', u') ∈ N.obj.rel a :=
    N.obj.rel_symm (f.hom.map_rel a hrelM hu' hw')
  exact (mkSigmaVertex_eq_iff (f.hom.alive_subset hw' hw₀.1) (f.hom.alive_subset hu' ha)).mpr hrelN

/-- Action of $\sigma$ on a morphism `f : M ⟶ N` of proper partial epistemic frames, sending each
vertex $v^w_a$ to $v^{w'}_a$ for any $w' \in f(w)$. -/
noncomputable def sigmaMap [Finite A] {M N : ProperPEFrame.{u, v} A} (f : M ⟶ N) :
    sigmaObj M ⟶ sigmaObj N where
  toFun := sigmaMapFun f
  map_simplex' Y hY := by
    obtain ⟨hYne, w, hYw⟩ := mem_sigmaObj_complex_iff.mp hY
    obtain ⟨w', hw'⟩ := f.hom.nonempty w
    let hfin := Y.finite_toSet.image (sigmaMapFun f)
    refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
    refine (mem_sigmaObj_complex_iff (M := N)).mpr ⟨?_, w', fun z hz ↦ ?_⟩
    · rw [← Finset.coe_nonempty, hfin.coe_toFinset]
      exact (Finset.coe_nonempty.mpr hYne).image _
    · rw [hfin.mem_toFinset] at hz
      obtain ⟨v, hvY, rfl⟩ := hz
      obtain ⟨a, ha, rfl⟩ := mem_worldSimplex_iff.mp (hYw hvY)
      rw [sigmaMapFun_mkSigmaVertex f ha hw']
      exact mkSigmaVertex_mem_worldSimplex N w' a (f.hom.alive_subset hw' ha)
  color_comp' _ := rfl

/-- Choice-independence of `sigmaMap`: for any representative world `w` with `a ∈ M.obj.alive w`
and any `w' ∈ f.hom.toFun w`, `sigmaMap f` maps $v^w_a$ to $v^{w'}_a$. -/
theorem sigmaMap_mkSigmaVertex [Finite A] {M N : ProperPEFrame.{u, v} A} (f : M ⟶ N)
    {w : M.obj.World} {a : A} (ha : a ∈ M.obj.alive w)
    {w' : N.obj.World} (hw' : w' ∈ f.hom.toFun w) :
    (sigmaMap f).toFun (mkSigmaVertex M.obj w a ha) =
      mkSigmaVertex N.obj w' a (f.hom.alive_subset hw' ha) :=
  sigmaMapFun_mkSigmaVertex f ha hw'

/-- `sigmaMap` preserves identity morphisms. -/
@[simp]
theorem sigmaMap_id [Finite A] (M : ProperPEFrame.{u, v} A) :
    sigmaMap (𝟙 M) = 𝟙 (sigmaObj M) := by
  apply ChromaticSimplicialMap.hom_ext
  funext v
  rw [ChromaticSimplicialMap.hom_id_toFun]
  obtain ⟨w, a, ha, rfl⟩ := exists_mkSigmaVertex_eq M.obj v
  have hw : w ∈ (𝟙 M : M ⟶ M).hom.toFun w := by
    rw [PartialEpistemicFrame.properPEFrame_id_toFun]
    exact Set.mem_singleton w
  exact sigmaMap_mkSigmaVertex (𝟙 M) ha hw

/-- `sigmaMap` preserves composition of morphisms in `ProperPEFrame A`. -/
@[simp]
theorem sigmaMap_comp [Finite A] {M N P : ProperPEFrame.{u, v} A} (f : M ⟶ N) (g : N ⟶ P) :
    sigmaMap (f ≫ g) = sigmaMap f ≫ sigmaMap g := by
  apply ChromaticSimplicialMap.hom_ext
  funext v
  rw [ChromaticSimplicialMap.hom_comp_toFun]
  obtain ⟨w, a, ha, rfl⟩ := exists_mkSigmaVertex_eq M.obj v
  obtain ⟨y', hy'⟩ := f.hom.nonempty w
  obtain ⟨y'', hy''⟩ := g.hom.nonempty y'
  have hy''_comp : y'' ∈ (f ≫ g).hom.toFun w := by
    rw [PartialEpistemicFrame.properPEFrame_comp_toFun_eq_sat f g hy' hy'', P.obj.mem_sat_iff]
    exact fun b hb ↦ P.obj.mem_alive_iff.mp
      (g.hom.alive_subset hy'' (f.hom.alive_subset hy' hb))
  rw [sigmaMap_mkSigmaVertex (f ≫ g) ha hy''_comp,
    sigmaMap_mkSigmaVertex f ha hy',
    sigmaMap_mkSigmaVertex g (f.hom.alive_subset hy' ha) hy'']

/-- The functor $\sigma : \mathsf{KPER}^{\mathrm{proper}}_A \to \mathsf{SimCpx}_A$ from proper
partial epistemic frames to chromatic simplicial complexes. -/
@[expose] noncomputable def sigmaFunctor [Finite A] :
    ProperPEFrame.{u, max u v} A ⥤ ChromaticSimplicialComplex.{u, max u v} A where
  obj := sigmaObj
  map := sigmaMap
  map_id := sigmaMap_id
  map_comp := sigmaMap_comp

@[simp]
theorem sigmaFunctor_obj [Finite A] (M : ProperPEFrame.{u, max u v} A) :
    sigmaFunctor.obj M = sigmaObj M := (rfl)

@[simp]
theorem sigmaFunctor_map [Finite A] {M N : ProperPEFrame.{u, max u v} A} (f : M ⟶ N) :
    sigmaFunctor.map f = sigmaMap f := (rfl)

end Sigma

/-! ### Equivalence Between $\mathsf{KPER}^{\mathrm{proper}}_A$ and $\mathsf{SimCpx}_A$ -/

section Equivalence

variable {A : Type u}

/-- Action of $\kappa(\sigma(f))$ on facets: a facet `Z` of `sigmaObj N` contains the image of
`worldFacet M w` under `sigmaMap f` iff the corresponding world `(worldFacetEquiv N).symm Z`
belongs to `f.hom.toFun w`. -/
theorem mem_kappaMap_sigmaMap_worldFacet_iff [Finite A] {M N : ProperPEFrame.{u, v} A}
    (f : M ⟶ N) (w : M.obj.World) (Z : (sigmaObj N).Facet) :
    Z ∈ (kappaMap (sigmaMap f)).toFun (worldFacet M w) ↔
      (worldFacetEquiv N).symm Z ∈ f.hom.toFun w := by
  let w' := (worldFacetEquiv N).symm Z
  have hZ : Z = worldFacet N w' := (worldFacet_worldFacetEquiv_symm N Z).symm
  change (∀ v ∈ (worldFacet M w).1, (sigmaMap f).toFun v ∈ Z.1) ↔ w' ∈ f.hom.toFun w
  rw [hZ, worldFacet_val, worldFacet_val]
  constructor
  · intro hsub
    obtain ⟨x', hx'⟩ := f.hom.nonempty w
    rw [f.hom.eq_sat_of_mem hx', PartialEpistemicFrame.mem_sat_iff]
    intro a ha
    have hv : (sigmaMap f).toFun (mkSigmaVertex M.obj w a ha) ∈ worldSimplex N w' :=
      hsub _ (mkSigmaVertex_mem_worldSimplex M w a ha)
    have hv' : mkSigmaVertex N.obj x' a (f.hom.alive_subset hx' ha) ∈ worldSimplex N w' :=
      sigmaMap_mkSigmaVertex f ha hx' ▸ hv
    exact (mkSigmaVertex_mem_worldSimplex_iff (f.hom.alive_subset hx' ha)).mp hv'
  · intro hw' v hv
    obtain ⟨a, ha, rfl⟩ := mem_worldSimplex_iff.mp hv
    rw [sigmaMap_mkSigmaVertex f ha hw']
    exact mkSigmaVertex_mem_worldSimplex N w' a (f.hom.alive_subset hw' ha)

/-- Component isomorphism $\kappa(\sigma(M)) \cong M$ in `ProperPEFrame A` induced by
`worldFacetEquiv`. -/
noncomputable def sigmaKappaObjIso [Finite A] (M : ProperPEFrame.{u, max u v} A) :
    kappaProperObj (sigmaObj M) ≅ M :=
  ObjectProperty.isoMk (properPEFrameProperty.{u, max u v} A)
    { hom :=
        { toFun := fun X ↦ {(worldFacetEquiv M).symm X}
          map_rel' := fun a X Y hXY u' v' hu' hv' ↦ by
            change u' = (worldFacetEquiv M).symm X at hu'
            change v' = (worldFacetEquiv M).symm Y at hv'
            subst hu' hv'
            let X' : (sigmaObj M).Facet := X
            let Y' : (sigmaObj M).Facet := Y
            have hXY' : (X', Y') ∈ (kappaObj (sigmaObj M)).rel a := hXY
            rw [← worldFacet_worldFacetEquiv_symm M X',
              ← worldFacet_worldFacetEquiv_symm M Y', worldFacet_rel_iff] at hXY'
            exact hXY'
          saturated' := fun X ↦ by
            let w := (worldFacetEquiv M).symm X
            refine ⟨w, Set.mem_singleton w, ?_⟩
            have halive : (kappaObj (sigmaObj M)).alive X = M.obj.alive w := by
              ext a
              have hX : X = worldFacet M w := (worldFacet_worldFacetEquiv_symm M X).symm
              exact hX ▸ mem_alive_worldFacet_iff
            change {w} = M.obj.sat ((kappaObj (sigmaObj M)).alive X) w
            exact (halive ▸ M.obj.sat_alive_eq_singleton M.property w).symm }
      inv :=
        { toFun := fun w ↦ {(worldFacet M w : (kappaProperObj (sigmaObj M)).obj.World)}
          map_rel' := fun a w₁ w₂ hw u' v' hu' hv' ↦ by
            change u' = worldFacet M w₁ at hu'
            change v' = worldFacet M w₂ at hv'
            subst hu' hv'
            exact worldFacet_rel_iff.mpr hw
          saturated' := fun w ↦ by
            refine ⟨(worldFacet M w : (kappaProperObj (sigmaObj M)).obj.World),
              Set.mem_singleton _, ?_⟩
            have halive : M.obj.alive w = (kappaObj (sigmaObj M)).alive (worldFacet M w) := by
              ext a
              exact mem_alive_worldFacet_iff.symm
            change ({worldFacet M w} : Set (kappaObj (sigmaObj M)).World) =
              (kappaObj (sigmaObj M)).sat (M.obj.alive w) (worldFacet M w)
            exact (halive ▸ (kappaObj (sigmaObj M)).sat_alive_eq_singleton
              (kappaObj_isProper (sigmaObj M)) (worldFacet M w)).symm }
      hom_inv_id := by
        apply PartialEpistemicFrame.hom_ext
        funext X
        ext Z
        let w := (worldFacetEquiv M).symm X
        have hw : w ∈ ({w} : Set M.obj.World) := Set.mem_singleton w
        have hX : X ∈ ({(worldFacet M w : (kappaProperObj (sigmaObj M)).obj.World)} :
            Set (kappaProperObj (sigmaObj M)).obj.World) :=
          (worldFacet_worldFacetEquiv_symm M X).symm
        let K := (kappaProperObj (sigmaObj M)).obj
        change Z ∈ (PartialEpistemicFrame.Hom.comp _ _) X ↔ Z ∈ (𝟙 K : K ⟶ K).toFun X
        rw [PartialEpistemicFrame.Hom.comp_eq_sat _ _ hw hX, PartialEpistemicFrame.hom_id_toFun]
      inv_hom_id := by
        apply PartialEpistemicFrame.hom_ext
        funext w
        ext w'
        have hX : (worldFacet M w : (kappaProperObj (sigmaObj M)).obj.World) ∈
            ({(worldFacet M w : (kappaProperObj (sigmaObj M)).obj.World)} : Set _) :=
          Set.mem_singleton _
        have hw : w ∈ ({(worldFacetEquiv M).symm (worldFacet M w)} : Set M.obj.World) :=
          (worldFacetEquiv_symm_worldFacet M w).symm
        change w' ∈ (PartialEpistemicFrame.Hom.comp _ _) w ↔
          w' ∈ (𝟙 M.obj : M.obj ⟶ M.obj).toFun w
        rw [PartialEpistemicFrame.Hom.comp_eq_sat _ _ hX hw, PartialEpistemicFrame.hom_id_toFun] }

@[simp]
theorem sigmaKappaObjIso_hom_toFun [Finite A] (M : ProperPEFrame.{u, max u v} A)
    (X : (sigmaObj M).Facet) :
    (sigmaKappaObjIso M).hom.hom.toFun X = {(worldFacetEquiv M).symm X} := (rfl)

@[simp]
theorem sigmaKappaObjIso_inv_toFun [Finite A] (M : ProperPEFrame.{u, max u v} A)
    (w : M.obj.World) :
    (sigmaKappaObjIso M).inv.hom.toFun w = {worldFacet M w} := (rfl)

/-- Natural isomorphism
$\kappa \circ \sigma \cong \mathbf{1}_{\mathsf{KPER}^{\mathrm{proper}}_A}$. -/
noncomputable def sigmaKappaIso [Finite A] :
    sigmaFunctor.{u, v} (A := A) ⋙ kappaFunctor.{u, max u v} (A := A) ≅
      𝟭 (ProperPEFrame.{u, max u v} A) :=
  NatIso.ofComponents sigmaKappaObjIso fun {M N} f ↦ by
    apply ObjectProperty.hom_ext
    apply PartialEpistemicFrame.hom_ext
    funext X
    ext u'
    let w := (worldFacetEquiv M).symm X
    have hX : X = worldFacet M w := (worldFacet_worldFacetEquiv_symm M X).symm
    obtain ⟨x', hx'⟩ := f.hom.nonempty w
    have hZX : worldFacet N x' ∈ (kappaMap (sigmaMap f)).toFun X := by
      rw [hX, mem_kappaMap_sigmaMap_worldFacet_iff, worldFacetEquiv_symm_worldFacet]
      exact hx'
    have hx'_mem : x' ∈ (sigmaKappaObjIso N).hom.hom.toFun (worldFacet N x') :=
      (worldFacetEquiv_symm_worldFacet N x').symm
    have hw_mem : w ∈ (sigmaKappaObjIso M).hom.hom.toFun X := rfl
    change u' ∈ ((kappaFunctor.map (sigmaFunctor.map f)) ≫ (sigmaKappaObjIso N).hom).hom.toFun X ↔
      u' ∈ ((sigmaKappaObjIso M).hom ≫ f).hom.toFun X
    rw [PartialEpistemicFrame.properPEFrame_comp_toFun_eq_sat
        (kappaFunctor.map (sigmaFunctor.map f)) (sigmaKappaObjIso N).hom hZX hx'_mem,
      PartialEpistemicFrame.properPEFrame_comp_toFun_eq_sat
        (sigmaKappaObjIso M).hom f hw_mem hx']
    rfl

private noncomputable def toKappaSigmaFun [Finite A]
    (C : ChromaticSimplicialComplex.{u, v} A) (u : C.Vertex) : SigmaVertex (kappaObj C) :=
  let Z₀ := Classical.choose (ChromaticSimplicialComplex.exists_facet_mem u)
  let huZ₀ := Classical.choose_spec (ChromaticSimplicialComplex.exists_facet_mem u)
  mkSigmaVertex (kappaObj C) Z₀ (C.color u)
    ((mem_kappaObj_alive_iff (X := Z₀)).mpr ⟨u, huZ₀, rfl⟩)

private theorem toKappaSigmaFun_eq [Finite A] (C : ChromaticSimplicialComplex.{u, v} A)
    {u : C.Vertex} (Z : C.Facet) (huZ : u ∈ Z.1) :
    toKappaSigmaFun C u =
      mkSigmaVertex (kappaObj C) Z (C.color u)
        ((mem_kappaObj_alive_iff (X := Z)).mpr ⟨u, huZ, rfl⟩) := by
  let Z₀ := Classical.choose (ChromaticSimplicialComplex.exists_facet_mem u)
  have huZ₀ := Classical.choose_spec (ChromaticSimplicialComplex.exists_facet_mem u)
  let ha₀ : C.color u ∈ (kappaObj C).alive Z₀ :=
    (mem_kappaObj_alive_iff (X := Z₀)).mpr ⟨u, huZ₀, rfl⟩
  let ha : C.color u ∈ (kappaObj C).alive Z :=
    (mem_kappaObj_alive_iff (X := Z)).mpr ⟨u, huZ, rfl⟩
  exact (mkSigmaVertex_eq_iff ha₀ ha).mpr
    ((mem_kappaObj_rel_iff (X := Z₀) (Y := Z)).mpr ⟨u, huZ₀, huZ, rfl⟩)

private noncomputable def fromKappaSigmaFun (C : ChromaticSimplicialComplex.{u, v} A)
    (v : SigmaVertex (kappaObj C)) : C.Vertex :=
  let Z₀ := Classical.choose v.2
  let hZ₀ := Classical.choose_spec v.2
  C.vertexOfColor Z₀.mem v.1.1 ((mem_kappaObj_alive_iff (X := Z₀)).mp hZ₀.1)

private theorem fromKappaSigmaFun_mkSigmaVertex (C : ChromaticSimplicialComplex.{u, v} A)
    (Z : C.Facet) (a : A) (ha : a ∈ (kappaObj C).alive Z) :
    fromKappaSigmaFun C (mkSigmaVertex (kappaObj C) Z a ha) =
      C.vertexOfColor Z.mem a ((mem_kappaObj_alive_iff (X := Z)).mp ha) := by
  let v := mkSigmaVertex (kappaObj C) Z a ha
  let Z₀ := Classical.choose v.2
  have hZ₀ := Classical.choose_spec v.2
  have hrel : (Z, Z₀) ∈ (kappaObj C).rel a :=
    (kappaObj C).rel_of_mem_alive_of_equivClass_eq ha hZ₀.2
  obtain ⟨w, hwZ, hwZ₀, hwcol⟩ := (mem_kappaObj_rel_iff (X := Z) (Y := Z₀)).mp hrel
  have h₁ := C.vertexOfColor_eq Z₀.mem a ((mem_kappaObj_alive_iff (X := Z₀)).mp hZ₀.1) hwZ₀ hwcol
  have h₂ := C.vertexOfColor_eq Z.mem a ((mem_kappaObj_alive_iff (X := Z)).mp ha) hwZ hwcol
  exact h₁.symm.trans h₂

private theorem fromKappaSigmaFun_color (C : ChromaticSimplicialComplex.{u, v} A)
    (v : SigmaVertex (kappaObj C)) :
    C.color (fromKappaSigmaFun C v) = v.1.1 := by
  let Z₀ := Classical.choose v.2
  have hZ₀ := Classical.choose_spec v.2
  exact (C.vertexOfColor_spec Z₀.mem v.1.1 ((mem_kappaObj_alive_iff (X := Z₀)).mp hZ₀.1)).2

/-- Component isomorphism $\mathcal{C} \cong \sigma(\kappa(\mathcal{C}))$ in
`ChromaticSimplicialComplex A`. -/
noncomputable def idIsoKappaSigmaObj [Finite A]
    (C : ChromaticSimplicialComplex.{u, max u v} A) :
    C ≅ sigmaObj (kappaProperObj C) where
  hom :=
    { toFun := toKappaSigmaFun C
      map_simplex' := fun Y hY ↦ by
        have hYne : Y.Nonempty := C.nonempty_of_mem hY
        obtain ⟨Z, hYZ⟩ := ChromaticSimplicialComplex.exists_facet_superset hY
        let hfin := Y.finite_toSet.image (toKappaSigmaFun C)
        have hτne : hfin.toFinset.Nonempty := by
          rw [← Finset.coe_nonempty, hfin.coe_toFinset]
          exact (Finset.coe_nonempty.mpr hYne).image _
        refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
        refine (mem_sigmaObj_complex_iff (M := kappaProperObj C)).mpr
          ⟨hτne, Z, fun z hz ↦ ?_⟩
        obtain ⟨u, huY, rfl⟩ := hfin.mem_toFinset.mp hz
        rw [toKappaSigmaFun_eq C Z (hYZ huY)]
        exact mkSigmaVertex_mem_worldSimplex (kappaProperObj C) Z (C.color u) _
      color_comp' := fun _ ↦ rfl }
  inv :=
    { toFun := fromKappaSigmaFun C
      map_simplex' := fun Y hY ↦ by
        obtain ⟨hYne, Z, hYZ⟩ := mem_sigmaObj_complex_iff.mp hY
        let hfin := Y.finite_toSet.image (fromKappaSigmaFun C)
        refine ⟨hfin.toFinset, ?_, hfin.coe_toFinset⟩
        have hτne : hfin.toFinset.Nonempty := by
          rw [← Finset.coe_nonempty, hfin.coe_toFinset]
          exact (Finset.coe_nonempty.mpr hYne).image _
        refine C.subset_mem Z.mem (fun u hu ↦ ?_) hτne
        obtain ⟨v, hvY, rfl⟩ := hfin.mem_toFinset.mp hu
        obtain ⟨a, ha, rfl⟩ := mem_worldSimplex_iff.mp (hYZ hvY)
        exact fromKappaSigmaFun_mkSigmaVertex C Z a ha ▸
          (C.vertexOfColor_spec Z.mem a ((mem_kappaObj_alive_iff (X := Z)).mp ha)).1
      color_comp' := fromKappaSigmaFun_color C }
  hom_inv_id := by
    apply ChromaticSimplicialMap.hom_ext
    funext u
    rw [ChromaticSimplicialMap.hom_comp_toFun, ChromaticSimplicialMap.hom_id_toFun]
    obtain ⟨Z, huZ⟩ := ChromaticSimplicialComplex.exists_facet_mem u
    change fromKappaSigmaFun C (toKappaSigmaFun C u) = u
    rw [toKappaSigmaFun_eq C Z huZ, fromKappaSigmaFun_mkSigmaVertex]
    exact (C.vertexOfColor_eq Z.mem (C.color u) _ huZ rfl).symm
  inv_hom_id := by
    apply ChromaticSimplicialMap.hom_ext
    funext v
    rw [ChromaticSimplicialMap.hom_comp_toFun, ChromaticSimplicialMap.hom_id_toFun]
    obtain ⟨Z, a, ha, rfl⟩ := exists_mkSigmaVertex_eq (kappaObj C) v
    change toKappaSigmaFun C (fromKappaSigmaFun C (mkSigmaVertex (kappaObj C) Z a ha)) =
      mkSigmaVertex (kappaObj C) Z a ha
    refine (congrArg (toKappaSigmaFun C) (fromKappaSigmaFun_mkSigmaVertex C Z a ha)).trans ?_
    have hspec := C.vertexOfColor_spec Z.mem a ((mem_kappaObj_alive_iff (X := Z)).mp ha)
    rw [toKappaSigmaFun_eq C Z hspec.1]
    exact (mkSigmaVertex_eq_iff' _ ha).mpr
      ⟨hspec.2, (mem_kappaObj_rel_iff (X := Z) (Y := Z)).mpr ⟨_, hspec.1, hspec.1, rfl⟩⟩

/-- For any facet `Z` containing `u`, the forward map of `idIsoKappaSigmaObj C` sends `u` to
$v^Z_{\chi(u)}$. -/
theorem idIsoKappaSigmaObj_hom_apply [Finite A]
    (C : ChromaticSimplicialComplex.{u, max u v} A) {u : C.Vertex} (Z : C.Facet)
    (huZ : u ∈ Z.1) :
    (idIsoKappaSigmaObj C).hom.toFun u =
      mkSigmaVertex (kappaObj C) Z (C.color u)
        ((mem_kappaObj_alive_iff (X := Z)).mpr ⟨u, huZ, rfl⟩) :=
  toKappaSigmaFun_eq C Z huZ

/-- The inverse map of `idIsoKappaSigmaObj C` sends $v^Z_a$ to the `a`-coloured vertex of `Z`. -/
@[simp]
theorem idIsoKappaSigmaObj_inv_mkSigmaVertex [Finite A]
    (C : ChromaticSimplicialComplex.{u, max u v} A) (Z : C.Facet) (a : A)
    (ha : a ∈ (kappaObj C).alive Z) :
    (idIsoKappaSigmaObj C).inv.toFun (mkSigmaVertex (kappaObj C) Z a ha) =
      C.vertexOfColor Z.mem a ((mem_kappaObj_alive_iff (X := Z)).mp ha) :=
  fromKappaSigmaFun_mkSigmaVertex C Z a ha

/-- Natural isomorphism $\mathbf{1}_{\mathsf{SimCpx}_A} \cong \sigma \circ \kappa$. -/
noncomputable def idIsoKappaSigma [Finite A] :
    𝟭 (ChromaticSimplicialComplex.{u, max u v} A) ≅
      kappaFunctor.{u, max u v} (A := A) ⋙ sigmaFunctor.{u, v} (A := A) :=
  NatIso.ofComponents idIsoKappaSigmaObj fun {C D} f ↦ by
    apply ChromaticSimplicialMap.hom_ext
    funext u
    rw [ChromaticSimplicialMap.hom_comp_toFun, ChromaticSimplicialMap.hom_comp_toFun]
    obtain ⟨Z, huZ⟩ := ChromaticSimplicialComplex.exists_facet_mem u
    obtain ⟨Y, hY⟩ := (kappaMap f).nonempty Z
    have hfuY : f.toFun u ∈ Y.1 := hY u huZ
    change (idIsoKappaSigmaObj D).hom.toFun (f.toFun u) =
      (sigmaMap (kappaFunctor.map f)).toFun ((idIsoKappaSigmaObj C).hom.toFun u)
    rw [idIsoKappaSigmaObj_hom_apply D Y hfuY, idIsoKappaSigmaObj_hom_apply C Z huZ]
    refine Eq.trans ?_ (sigmaMap_mkSigmaVertex (kappaFunctor.map f) _ hY).symm
    exact (mkSigmaVertex_eq_iff' _ _).mpr
      ⟨ChromaticSimplicialMap.hom_color_apply f u,
        (mem_kappaObj_rel_iff (X := Y) (Y := Y)).mpr ⟨f.toFun u, hfuY, hfuY, rfl⟩⟩

/-- Categorical equivalence between chromatic simplicial complexes $\mathsf{SimCpx}_A$ and proper
partial epistemic frames $\mathsf{KPER}^{\mathrm{proper}}_A$ via $\kappa$ and $\sigma$. -/
noncomputable def simCpxEquivProperPEFrame [Finite A] :
    ChromaticSimplicialComplex.{u, max u v} A ≌ ProperPEFrame.{u, max u v} A :=
  CategoryTheory.Equivalence.mk
    (kappaFunctor.{u, max u v} (A := A))
    (sigmaFunctor.{u, v} (A := A))
    idIsoKappaSigma
    sigmaKappaIso

@[simp]
theorem simCpxEquivProperPEFrame_functor [Finite A] :
    (simCpxEquivProperPEFrame.{u, v} (A := A)).functor =
      kappaFunctor.{u, max u v} (A := A) := (rfl)

@[simp]
theorem simCpxEquivProperPEFrame_inverse [Finite A] :
    (simCpxEquivProperPEFrame.{u, v} (A := A)).inverse =
      sigmaFunctor.{u, v} (A := A) := (rfl)

/-- Categorical equivalence between proper partial epistemic frames
$\mathsf{KPER}^{\mathrm{proper}}_A$ and chromatic simplicial complexes $\mathsf{SimCpx}_A$
via $\sigma$ and $\kappa$. -/
noncomputable def properPEFrameEquivSimCpx [Finite A] :
    ProperPEFrame.{u, max u v} A ≌ ChromaticSimplicialComplex.{u, max u v} A :=
  (simCpxEquivProperPEFrame.{u, v} (A := A)).symm

@[simp]
theorem properPEFrameEquivSimCpx_functor [Finite A] :
    (properPEFrameEquivSimCpx.{u, v} (A := A)).functor =
      sigmaFunctor.{u, v} (A := A) := (rfl)

@[simp]
theorem properPEFrameEquivSimCpx_inverse [Finite A] :
    (properPEFrameEquivSimCpx.{u, v} (A := A)).inverse =
      kappaFunctor.{u, max u v} (A := A) := (rfl)

end Equivalence

/-! ### Restriction to Pure Chromatic Simplicial Complexes and Proper Epistemic Frames -/

section PureEquivalence

variable {A : Type u}

/-- Over a finite nonempty agent type `A`, all agents are alive in every world of `kappaObj C` iff
`C` is a pure chromatic simplicial complex of dimension `Fintype.card A - 1`. -/
@[simp]
theorem kappaObj_isAllAlive_iff [Fintype A] [Nonempty A]
    {C : ChromaticSimplicialComplex.{u, v} A} :
    (kappaObj C).IsAllAlive ↔ IsPureChromatic A C := by
  rw [PartialEpistemicFrame.isAllAlive_def, isPureChromatic_iff_forall_facet_color]
  exact forall_congr' fun X ↦ forall_congr' fun a ↦ mem_kappaObj_alive_iff (X := X) (a := a)

/-- Over a finite nonempty agent type `A`, `sigmaObj M` is pure chromatic of full dimension iff
all agents are alive in every world of `M`. -/
@[simp]
theorem isPureChromatic_sigmaObj_iff [Fintype A] [Nonempty A]
    {M : ProperPEFrame.{u, v} A} :
    IsPureChromatic A (sigmaObj M) ↔ M.obj.IsAllAlive := by
  rw [isPureChromatic_iff_forall_facet_color, PartialEpistemicFrame.isAllAlive_def]
  constructor
  · intro hpure w a
    obtain ⟨v, hvw, hcol⟩ := hpure (worldFacet M w) a
    obtain ⟨b, hb, rfl⟩ := mem_worldSimplex_iff.mp hvw
    change b = a at hcol
    subst hcol
    exact hb
  · intro hall X a
    let w := (worldFacetEquiv M).symm X
    have hX : X = worldFacet M w := (worldFacet_worldFacetEquiv_symm M X).symm
    rw [hX]
    exact ⟨mkSigmaVertex M.obj w a (hall w a),
      mkSigmaVertex_mem_worldSimplex M w a (hall w a), rfl⟩

/-- If all agents are alive in every world of `M`, then `sigmaObj M` is a pure chromatic simplicial
complex of full dimension. -/
theorem isPureChromatic_sigmaObj_of_isAllAlive [Fintype A] [Nonempty A]
    {M : ProperPEFrame.{u, v} A} (hM : M.obj.IsAllAlive) :
    IsPureChromatic A (sigmaObj M) :=
  isPureChromatic_sigmaObj_iff.mpr hM

/-- `pureChromaticProperty A` is closed under isomorphisms in `ChromaticSimplicialComplex A`. -/
instance instIsClosedUnderIsomorphismsPureChromaticProperty [Fintype A] :
    (pureChromaticProperty.{u, v} A).IsClosedUnderIsomorphisms where
  of_iso {C D} e hC := by
    classical
    change IsPureChromatic A C at hC
    change IsPureChromatic A D
    rw [isPureChromatic_def, PreAbstractSimplicialComplex.isPure_iff] at hC ⊢
    intro τ hτ
    have hinv_hom : ∀ u : D.Vertex, e.hom.toFun (e.inv.toFun u) = u := fun u ↦ by
      have := congrArg (fun k : D ⟶ D ↦ k.toFun u) e.inv_hom_id
      simpa only [ChromaticSimplicialMap.hom_comp_toFun,
        ChromaticSimplicialMap.hom_id_toFun] using this
    obtain ⟨σ, hσ, hτσ, hcard⟩ := hC (τ.image e.inv.toFun) (e.inv.image_mem hτ)
    refine ⟨σ.image e.hom.toFun, e.hom.image_mem hσ, fun u hu ↦ ?_, ?_⟩
    · have hmem : e.inv.toFun u ∈ σ := hτσ (Finset.mem_image_of_mem e.inv.toFun hu)
      simpa [hinv_hom u] using Finset.mem_image_of_mem e.hom.toFun hmem
    · rw [Finset.card_image_of_injOn (ChromaticSimplicialMap.injOn_of_mem e.hom hσ), hcard]

/-- Restriction of `simCpxEquivProperPEFrame` to the full subcategories of pure chromatic simplicial
complexes and all-alive proper partial epistemic frames. -/
noncomputable def pureSimCpxEquivAllAlive [Fintype A] [Nonempty A] :
    PureSimCpx.{u, max u v} A ≌
      (PartialEpistemicFrame.allAliveProperty.{u, max u v} A).FullSubcategory :=
  (simCpxEquivProperPEFrame.{u, v} (A := A)).congrFullSubcategory <| by
    ext C
    exact kappaObj_isAllAlive_iff

@[simp]
theorem pureSimCpxEquivAllAlive_functor_obj_obj [Fintype A] [Nonempty A]
    (C : PureSimCpx.{u, max u v} A) :
    ((pureSimCpxEquivAllAlive.{u, v} (A := A)).functor.obj C).obj = kappaProperObj C.obj :=
  (rfl)

@[simp]
theorem pureSimCpxEquivAllAlive_inverse_obj_obj [Fintype A] [Nonempty A]
    (M : (PartialEpistemicFrame.allAliveProperty.{u, max u v} A).FullSubcategory) :
    ((pureSimCpxEquivAllAlive.{u, v} (A := A)).inverse.obj M).obj = sigmaObj M.obj :=
  (rfl)

/-- Categorical equivalence between pure chromatic simplicial complexes $\mathsf{PureSimCpx}_A$
and proper epistemic frames $\mathsf{EFrame}^{\mathrm{proper}}_A$ obtained by restricting the
partial-epistemic equivalence of $\kappa$ and $\sigma$. -/
noncomputable def pureSimCpxEquivProperEFrame [Fintype A] [Nonempty A] :
    PureSimCpx.{u, max u v} A ≌ ProperEFrame.{u, max u v} A :=
  (pureSimCpxEquivAllAlive.{u, v} (A := A)).trans
    (PartialEpistemicFrame.properEFrameEquivAllAlive.{u, max u v} (A := A)).symm

/-- Symmetric equivalence between proper epistemic frames $\mathsf{EFrame}^{\mathrm{proper}}_A$
and pure chromatic simplicial complexes $\mathsf{PureSimCpx}_A$. -/
noncomputable def properEFrameEquivPureSimCpx [Fintype A] [Nonempty A] :
    ProperEFrame.{u, max u v} A ≌ PureSimCpx.{u, max u v} A :=
  (pureSimCpxEquivProperEFrame.{u, v} (A := A)).symm

end PureEquivalence

end Papers.arxiv_2108_10293
