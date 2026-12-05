module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Kumar Paul, Debasis Sen, "Simplicial
   and combinatorial versions of higher symmetric topological complexity", arXiv:2104.03038,
   https://arxiv.org/abs/2104.03038. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_03038.RealizationProductBridge
public import Papers.arxiv_2104_03038.SimplicialContiguity

import TauCeti.Order.Chain

/-!
# Subcomplex Equivariance, Iterated Subdivision, and Subordinate Covers

This module develops subcomplex permutation-action restrictions, iterated barycentric subdivision
of subcomplexes, backward simplicial approximations across subdivision towers, and subordinate
subcomplex cover constructions needed for simplicial complexity in Section 3.3–3.4 of Amit Kumar
Paul and Debasis Sen, *Simplicial and combinatorial versions of higher symmetric topological
complexity* (`arXiv:2104.03038v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2104.03038».orderedPower_ofOrderComplex_eq`: identification of the $n$-fold
  ordered power of `ofOrderComplex P` with `ofOrderComplex (Fin n → P)`.
- `Papers.«arxiv-2104.03038».vertexSubAction`,
  `Papers.«arxiv-2104.03038».isSimplicialComplexAction_vertexSubAction`,
  `Papers.«arxiv-2104.03038».isEquivariantSimplicialMap_vertexComplexInclusion`: restricted
  simplicial group action on an invariant subcomplex.
- `Papers.«arxiv-2104.03038».subdivisionSubcomplex_cover`,
  `Papers.«arxiv-2104.03038».iterSubdivSubcomplex`, `Papers.«arxiv-2104.03038».subdivLift`:
  iterated barycentric subdivisions of subcomplexes and cover preservation.
- `Papers.«arxiv-2104.03038».subordSubcomplex`, `Papers.«arxiv-2104.03038».subordinateIncl`,
  `Papers.«arxiv-2104.03038».exists_subordSubcomplex_cover`,
  `Papers.«arxiv-2104.03038».exists_liftedCoverRestrict`: subordinate open-cover subcomplexes and
  jointly restricted simplicial approximations on finite complexes.

## Source correspondence

- `main.tex` (`arXiv:2104.03038v1`), Sections 3.3–3.4
  (Theorem `\ref{thm sym sc sym tc equal}` and Lemma 3.17 subdivision cover constructions).
-/

public section

open Set Finset Topology Filter TauCeti TauCeti.SetLike
open AbstractSimplicialComplex PreAbstractSimplicialComplex
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (barycentricSubdivisionMap coe_barycentricSubdivisionMap_apply
    barycentricSubdivisionMap_id barycentricSubdivisionMap_comp support_realizationMap)

namespace Papers.arxiv_2104_03038

local notation:25 K:26 " →ₛ " L:25 => PreAbstractSimplicialComplex.SimplicialMap
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex L)
local notation "sd(" K ")" => TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)
local notation "𝒳(" K ")" => TauCeti.SetLike.Face
  (AbstractSimplicialComplex.toPreAbstractSimplicialComplex K)

/-! ### 1. Order-Complex Power Bridge and Subcomplex Equivariance -/

section SubcomplexAndSubdiv

/-- Equality `(ofOrderComplex P).orderedPower n = ofOrderComplex (Fin n → P)`. -/
@[simp] theorem orderedPower_ofOrderComplex_eq (P : Type*) [PartialOrder P] (n : ℕ) :
    (OrderedSimplicialComplex.ofOrderComplex P).orderedPower n =
      OrderedSimplicialComplex.ofOrderComplex (Fin n → P) :=
  OrderedSimplicialComplex.ext (orderedPower_ofOrderComplex P n)

/-- Induced group action on `L.vertices` of a $G$-invariant subcomplex `L`. -/
def vertexSubAction {G V : Type*} [DecidableEq V] {act : G → V → V}
    {L : PreAbstractSimplicialComplex V}
    (hLinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ L → σ.image (act g) ∈ L) (g : G) (v : L.vertices) :
    L.vertices :=
  ⟨act g v.1, by simpa only [Finset.image_singleton, mem_vertices] using hLinv g v.2⟩

@[simp] theorem vertexSubAction_coe {G V : Type*} [DecidableEq V] {act : G → V → V}
    {L : PreAbstractSimplicialComplex V}
    (hLinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ L → σ.image (act g) ∈ L)
    (g : G) (v : L.vertices) : (vertexSubAction hLinv g v : V) = act g v.1 := by
  dsimp [vertexSubAction]

/-- Restriction of a simplicial $G$-action on `S` to a $G$-invariant subcomplex `L`. -/
theorem isSimplicialComplexAction_vertexSubAction {G V : Type*} [Group G] [DecidableEq V]
    {act : G → V → V} {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {L : PreAbstractSimplicialComplex V}
    (hLinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ L → σ.image (act g) ∈ L) :
    IsSimplicialComplexAction G (vertexSubAction hLinv) L.vertexComplex := by
  have ⟨h1, hmul, _⟩ := (isSimplicialComplexAction_def G act S).mp hact
  refine (isSimplicialComplexAction_iff_image _ _ _).mpr ⟨fun v ↦ Subtype.ext (h1 v.1),
    fun g₁ g₂ v ↦ Subtype.ext (hmul g₁ g₂ v.1), fun g σ hσ ↦ ?_⟩
  rw [mem_vertexComplex] at hσ ⊢; rw [Finset.image_image,
    show Subtype.val ∘ vertexSubAction hLinv g = act g ∘ Subtype.val from rfl,
    ← Finset.image_image]; exact hLinv g hσ

/-- The vertex-complex inclusion `L.vertexComplex →ₛ S` is $G$-equivariant. -/
theorem isEquivariantSimplicialMap_vertexComplexInclusion {G V : Type*} [DecidableEq V]
    {act : G → V → V} (S : AbstractSimplicialComplex V) {L : PreAbstractSimplicialComplex V}
    (hL : L ≤ S.toPreAbstractSimplicialComplex)
    (hLinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ L → σ.image (act g) ∈ L) :
    IsEquivariantSimplicialMap G (vertexSubAction hLinv) act (vertexComplexInclusion S hL) :=
  (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun _ _ ↦ rfl

/-- Action invariance of supports in a $G$-invariant subcomplex `L`. -/
theorem actionSimplicialMap_support_mem {G V : Type*} [Group G] [DecidableEq V]
    {act : G → V → V} {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {L : PreAbstractSimplicialComplex V}
    (hLinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ L → σ.image (act g) ∈ L) (g : G) {z : S.Realization}
    (hz : z.1.support ∈ L) : ((actionSimplicialMap hact g).realizationMap z).1.support ∈ L := by
  rw [support_realizationMap, show ⇑(actionSimplicialMap hact g) = act g from
    funext fun v ↦ actionSimplicialMap_apply hact g v]; exact hLinv g hz

/-- Commutation of `actionSimplicialMap` with `vertexComplexInclusion` on realizations. -/
theorem realizationMap_actionSimplicialMap_vertexComplexInclusion {G V : Type*} [Group G]
    [DecidableEq V] {act : G → V → V} {S : AbstractSimplicialComplex V}
    (hact : IsSimplicialComplexAction G act S) {L : PreAbstractSimplicialComplex V}
    (hL : L ≤ S.toPreAbstractSimplicialComplex)
    (hLinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ L → σ.image (act g) ∈ L) (g : G)
    (x : L.vertexComplex.Realization) :
    (actionSimplicialMap hact g).realizationMap ((vertexComplexInclusion S hL).realizationMap x) =
      (vertexComplexInclusion S hL).realizationMap ((actionSimplicialMap
        (isSimplicialComplexAction_vertexSubAction hact hLinv) g).realizationMap x) :=
  Subtype.ext <| by
    simp only [SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp]; congr 1; ext v; simp

/-- Equivariance of `(S.subcomplexPolyhedronHomeomorph hL).symm` under a $G$-invariant
subcomplex. -/
theorem subcomplexPolyhedronHomeomorph_symm_equivariant {G V : Type*} [Group G] [DecidableEq V]
    {act : G → V → V} {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {L : PreAbstractSimplicialComplex V} (hL : L ≤ S.toPreAbstractSimplicialComplex)
    (hLinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ L → σ.image (act g) ∈ L) (g : G)
    (z : {z : S.Realization // z.1.support ∈ L})
    (hm : ((actionSimplicialMap hact g).realizationMap z.1).1.support ∈ L) :
    (S.subcomplexPolyhedronHomeomorph hL).symm ⟨(actionSimplicialMap hact g).realizationMap z.1,
      hm⟩ = (actionSimplicialMap (isSimplicialComplexAction_vertexSubAction hact hLinv)
      g).realizationMap ((S.subcomplexPolyhedronHomeomorph hL).symm z) := by
  apply (S.subcomplexPolyhedronHomeomorph hL).injective; apply Subtype.ext
  rw [(S.subcomplexPolyhedronHomeomorph hL).apply_symm_apply,
    subcomplexPolyhedronHomeomorph_apply_val,
    ← realizationMap_actionSimplicialMap_vertexComplexInclusion hact hL hLinv,
    ← subcomplexPolyhedronHomeomorph_apply_val hL,
    (S.subcomplexPolyhedronHomeomorph hL).apply_symm_apply]

/-- Equivariance of `orderedPowerRealizationHomeomorph ∘ iterSubdivRealizationHomeomorph` under the
iterated permutation action. -/
theorem orderedPowerHomeomorph_equivariant {V : Type*} [Finite V] [PartialOrder V]
    [DecidableEq V] (K : OrderedSimplicialComplex V) (n r : ℕ) (g : Equiv.Perm (Fin n))
    (z : (iterSubdiv (K.orderedPower n).toComplex r).Realization) :
    orderedPowerRealizationHomeomorph K n (iterSubdivRealizationHomeomorph _ r
      ((actionSimplicialMap (iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K
        n).toSimplicial r).2 g).realizationMap z)) =
      permActTuple g (orderedPowerRealizationHomeomorph K n
        (iterSubdivRealizationHomeomorph _ r z)) := by
  rw [iterSubdivRealizationHomeomorph_actionSimplicialMap, orderedPowerRealizationHomeomorph_apply,
    orderedPowerRealizationMap_equivariant, ← orderedPowerRealizationHomeomorph_apply K n]

/-- Finiteness of the vertex type `IterSubdivVertex K r` when `V` is finite. -/
theorem finite_iterSubdivVertex {V : Type*} [Finite V] (K : AbstractSimplicialComplex V) :
    ∀ r : ℕ, Finite (IterSubdivVertex K r)
  | 0 => ‹Finite V›
  | r + 1 => have _ := finite_iterSubdivVertex K r; (inferInstance : Finite 𝒳(iterSubdiv K r))

/-- Ordering preservation for `S.subdivisionSubcomplex P ≤ sd(S)`. -/
theorem subdivisionSubcomplex_le {V : Type*} (S : AbstractSimplicialComplex V)
    (P : PreAbstractSimplicialComplex V) :
    S.subdivisionSubcomplex P ≤ sd(S).toPreAbstractSimplicialComplex :=
  fun _ hρ ↦ ((S.mem_subdivisionSubcomplex_iff P).mp hρ).1

/-- Covering subcomplexes of `S` remain covering after one barycentric subdivision. -/
theorem subdivisionSubcomplex_cover {V : Type*} (S : AbstractSimplicialComplex V) {m : ℕ}
    {L : Fin m → PreAbstractSimplicialComplex V} (hcov : ∀ σ ∈ S, ∃ i, σ ∈ L i) :
    ∀ ρ ∈ sd(S), ∃ i, ρ ∈ S.subdivisionSubcomplex (L i) := fun ρ hρ ↦ by
  have hρ' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ
  obtain ⟨σmax, _, hσmax⟩ :=
    hρ'.2.exists_isGreatest ρ.finite_toSet (Finset.coe_nonempty.mpr hρ'.1)
  obtain ⟨i, hi⟩ := hcov σmax.1 σmax.2
  exact ⟨i, (S.mem_subdivisionSubcomplex_iff (L i)).mpr ⟨hρ, fun τ hτ ↦
    (L i).isRelLowerSet_faces.mem_of_le hi (hσmax hτ) (S.isRelLowerSet_faces.prop_of_mem τ.2)⟩⟩

/-- Action invariance of `S.subdivisionSubcomplex P` for a $G$-invariant subcomplex `P`. -/
theorem subdivisionSubcomplex_invariant {G V : Type*} [Group G] [DecidableEq V]
    {act : G → V → V} {S : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act S)
    {P : PreAbstractSimplicialComplex V}
    (hPinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P) (g : G) ⦃ρ : Finset 𝒳(S)⦄
    (hρ : ρ ∈ S.subdivisionSubcomplex P) :
    ρ.image (facePermAct hact g) ∈ S.subdivisionSubcomplex P := by
  have hρ' := (S.mem_subdivisionSubcomplex_iff P).mp hρ
  refine (S.mem_subdivisionSubcomplex_iff P).mpr
    ⟨(isSimplicialComplexAction_barycentricSubdivision hact).image_mem g hρ'.1, fun τ hτ ↦ ?_⟩
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hτ
  change (facePermAct hact g (σ : 𝒳(S))).1 ∈ P; rw [facePermAct_coe]; exact hPinv g (hρ'.2 σ hσ)

/-- Iterated $r_0$-fold barycentric subdivision of `P` inside `iterSubdiv K r₀`. -/
noncomputable def iterSubdivSubcomplex {V : Type*} (K : AbstractSimplicialComplex V) :
    (r₀ : ℕ) → PreAbstractSimplicialComplex V →
      PreAbstractSimplicialComplex (IterSubdivVertex K r₀)
  | 0, P => P
  | r₀ + 1, P => (iterSubdiv K r₀).subdivisionSubcomplex (iterSubdivSubcomplex K r₀ P)

@[simp] theorem iterSubdivSubcomplex_zero {V : Type*} (K : AbstractSimplicialComplex V)
    (P : PreAbstractSimplicialComplex V) : iterSubdivSubcomplex K 0 P = P := by rfl

@[simp] theorem iterSubdivSubcomplex_succ {V : Type*} (K : AbstractSimplicialComplex V) (r₀ : ℕ)
    (P : PreAbstractSimplicialComplex V) : iterSubdivSubcomplex K (r₀ + 1) P =
      (iterSubdiv K r₀).subdivisionSubcomplex (iterSubdivSubcomplex K r₀ P) := by rfl

/-- Subcomplex relation `iterSubdivSubcomplex K r₀ P ≤ iterSubdiv K r₀` when `P ≤ K`. -/
theorem iterSubdivSubcomplex_le {V : Type*} (K : AbstractSimplicialComplex V)
    {P : PreAbstractSimplicialComplex V} (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    ∀ r₀ : ℕ, iterSubdivSubcomplex K r₀ P ≤ (iterSubdiv K r₀).toPreAbstractSimplicialComplex
  | 0 => hP | r₀ + 1 => subdivisionSubcomplex_le (iterSubdiv K r₀) (iterSubdivSubcomplex K r₀ P)

/-- Preservation of subcomplex coverings under `iterSubdivSubcomplex`. -/
theorem iterSubdivSubcomplex_cover {V : Type*} (K : AbstractSimplicialComplex V) {m : ℕ}
    {L : Fin m → PreAbstractSimplicialComplex V} (hcov : ∀ σ ∈ K, ∃ i, σ ∈ L i) :
    ∀ (r₀ : ℕ) (ρ : Finset (IterSubdivVertex K r₀)),
      ρ ∈ iterSubdiv K r₀ → ∃ i, ρ ∈ iterSubdivSubcomplex K r₀ (L i)
  | 0, σ, hσ => hcov σ hσ
  | r₀ + 1, ρ, hρ =>
    subdivisionSubcomplex_cover (iterSubdiv K r₀) (iterSubdivSubcomplex_cover K hcov r₀) ρ hρ

/-- Preservation of $G$-invariance under `iterSubdivSubcomplex`. -/
theorem iterSubdivSubcomplex_invariant {G V : Type*} [Group G] [DecidableEq V]
    {act : G → V → V} {K : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act K)
    {P : PreAbstractSimplicialComplex V}
    (hPinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P) :
    ∀ (r₀ : ℕ) (g : G) ⦃ρ : Finset (IterSubdivVertex K r₀)⦄, ρ ∈ iterSubdivSubcomplex K r₀ P →
      ρ.image ((iterSubdivAction hact r₀).1 g) ∈ iterSubdivSubcomplex K r₀ P
  | 0, g, σ, hσ => by rw [iterSubdivAction_zero_fst, iterSubdivSubcomplex_zero]; exact hPinv g hσ
  | r₀ + 1, g, ρ, hρ => by
    rw [iterSubdivSubcomplex_succ, iterSubdivAction_succ_fst]
    exact subdivisionSubcomplex_invariant (iterSubdivAction hact r₀).2
      (iterSubdivSubcomplex_invariant hact hPinv r₀) g hρ

/-- Iterated barycentric subdivision preserves ordered simplicial complex actions. -/
theorem iterSubdivAction_ordered {G W : Type*} [Group G] [PartialOrder W] {act : G → W → W}
    {O : OrderedSimplicialComplex W} (hact : IsOrderedSimplicialComplexAction G act O) :
    ∀ k : ℕ, IsOrderedSimplicialComplexAction G (iterSubdivAction hact.toSimplicial k).1
      (iterOrderedSubdiv O k)
  | 0 => by rw [isOrderedSimplicialComplexAction_def, iterSubdivAction_zero_fst]; exact
      (isOrderedSimplicialComplexAction_def _ _ _).mp hact
  | k + 1 => by
      rw [isOrderedSimplicialComplexAction_def, iterSubdivAction_succ_fst]
      exact (isOrderedSimplicialComplexAction_def _ _ _).mp
        (isOrderedSimplicialComplexAction_barycentricSubdivision
          (iterSubdivAction hact.toSimplicial k).2)

/-! ### 2. Subdivision Towers of Subcomplexes and Backward Simplicial Maps -/

private lemma realizationMap_barycentricSubdivisionRealizationHomeomorph_of_injective
    {α β : Type*} [DecidableEq β] {A : AbstractSimplicialComplex α}
    {B : AbstractSimplicialComplex β} (f : A →ₛ B) (hf : Function.Injective f)
    (x : sd(A).Realization) :
    f.realizationMap (barycentricSubdivisionRealizationHomeomorph A x) =
      barycentricSubdivisionRealizationHomeomorph B
        ((barycentricSubdivisionMap f).realizationMap x) := Subtype.ext <| by
  classical
  simp only [barycentricSubdivisionRealizationHomeomorph_apply, SimplicialMap.realizationMap_val,
    barycentricSubdivisionRealizationMap_val, barycentricSubdivisionLinearMap_eq_linearCombination]
  have hcomp := Finsupp.lmapDomain_linearCombination ℝ (barycentricSubdivisionMap f)
    (v := A.faceBarycenter) (v' := B.faceBarycenter) (Finsupp.lmapDomain ℝ ℝ f) fun σ ↦ by
      ext w; simp only [Finsupp.lmapDomain_apply, faceBarycenter_apply]
      by_cases hw : w ∈ Set.range f
      · obtain ⟨a, rfl⟩ := hw
        rw [Finsupp.mapDomain_apply_of_injective hf, coe_barycentricSubdivisionMap_apply,
          Finset.card_image_of_injective σ.1 hf]; simp [hf.eq_iff]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hw, coe_barycentricSubdivisionMap_apply]
        split_ifs with hm
        · exact False.elim (let ⟨a, _, ha⟩ := Finset.mem_image.mp hm; hw ⟨a, ha⟩)
        · rfl
  simpa only [LinearMap.comp_apply, Finsupp.lmapDomain_apply] using
    (congrArg (fun φ : (𝒳(A) →₀ ℝ) →ₗ[ℝ] (β →₀ ℝ) ↦ φ x.1) hcomp).symm

private lemma image_val_subtype {V : Type*} [DecidableEq V] (S : Finset V) (p : V → Prop)
    [DecidablePred p] (hp : ∀ v ∈ S, p v) : (S.subtype p).image Subtype.val = S := Finset.ext
  fun _ ↦ ⟨fun h ↦ let ⟨_, hu, hv⟩ := Finset.mem_image.mp h; hv ▸ Finset.mem_subtype.mp hu,
    fun hv ↦ Finset.mem_image.mpr ⟨⟨_, hp _ hv⟩, Finset.mem_subtype.mpr hv, rfl⟩⟩

private noncomputable def subdivStepBwd {V : Type*} [DecidableEq V]
    (A : AbstractSimplicialComplex V) (P : PreAbstractSimplicialComplex V) :
    (A.subdivisionSubcomplex P).vertexComplex →ₛ sd(P.vertexComplex) where
  toFun τ := ⟨let _ := Classical.decPred (· ∈ P.vertices); τ.1.1.subtype (· ∈ P.vertices), by
    classical
    change τ.1.1.subtype (· ∈ P.vertices) ∈ P.vertexComplex; rw [mem_vertexComplex]
    have hτP := ((A.mem_subdivisionSubcomplex_iff P).mp (mem_vertices.mp τ.2)).2 _
      (Finset.mem_singleton_self _)
    rwa [image_val_subtype _ _ fun _ hv ↦ mem_vertices_of_mem hτP hv]⟩
  map_face' ρ hρ := by
    classical
    have hρ' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
      ((A.mem_subdivisionSubcomplex_iff P).mp (mem_vertexComplex.mp hρ)).1
    refine TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mpr
      ⟨Finset.image_nonempty.mpr (Finset.image_nonempty.mp hρ'.1), fun _ hx _ hy _ ↦ ?_⟩
    obtain ⟨τ₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨τ₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact (hρ'.2.total (Finset.mem_image_of_mem _ ‹_›) (Finset.mem_image_of_mem _ ‹_›)).elim
      (fun h ↦ Or.inl fun _ hv ↦ Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hv)))
      (fun h ↦ Or.inr fun _ hv ↦ Finset.mem_subtype.mpr (h (Finset.mem_subtype.mp hv)))

private lemma subdivStepBwd_image_val {V : Type*} [DecidableEq V]
    (A : AbstractSimplicialComplex V) (P : PreAbstractSimplicialComplex V)
    (τ : (A.subdivisionSubcomplex P).vertices) :
    (subdivStepBwd A P τ).1.image Subtype.val = τ.1.1 :=
  let _ := Classical.decPred (· ∈ P.vertices)
  image_val_subtype _ _ fun _ hv ↦ mem_vertices_of_mem
    (((A.mem_subdivisionSubcomplex_iff P).mp (mem_vertices.mp τ.2)).2 _
      (Finset.mem_singleton_self _)) hv

private lemma subdivStepBwd_equivariant {G V : Type*} [Group G] [DecidableEq V] {act : G → V → V}
    {A : AbstractSimplicialComplex V} (hact : IsSimplicialComplexAction G act A)
    {P : PreAbstractSimplicialComplex V}
    (hPinv : ∀ (g : G) ⦃σ : Finset V⦄, σ ∈ P → σ.image (act g) ∈ P)
    (hsubInv : ∀ (g : G) ⦃ρ : Finset 𝒳(A)⦄, ρ ∈ A.subdivisionSubcomplex P →
      ρ.image (facePermAct hact g) ∈ A.subdivisionSubcomplex P) :
    IsEquivariantSimplicialMap G (vertexSubAction hsubInv) (facePermAct
      (isSimplicialComplexAction_vertexSubAction hact hPinv)) (subdivStepBwd A P) :=
  (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun g τ ↦ Subtype.ext <| Finset.ext fun v ↦ by
    have hτP := ((A.mem_subdivisionSubcomplex_iff P).mp (mem_vertices.mp τ.2)).2 _
      (Finset.mem_singleton_self _)
    simp only [subdivStepBwd, SimplicialMap.coe_mk, Finset.mem_subtype, vertexSubAction_coe,
      facePermAct_coe, Finset.mem_image]
    exact ⟨fun ⟨u, hu, huv⟩ ↦ ⟨⟨u, mem_vertices_of_mem hτP hu⟩, hu, Subtype.ext huv⟩,
      fun ⟨u, hu, huv⟩ ↦ ⟨u.1, hu, congrArg Subtype.val huv⟩⟩

section SubdivLiftHelpers
variable {V : Type*} (A : AbstractSimplicialComplex V) (r : ℕ)

/-- Iterated $d$-fold barycentric subdivision of a subcomplex `P` of `iterSubdiv A r`. -/
noncomputable def subdivLift (P : PreAbstractSimplicialComplex (IterSubdivVertex A r)) :
    (d : ℕ) → PreAbstractSimplicialComplex (IterSubdivVertex A (r + d))
  | 0 => P | d + 1 => (iterSubdiv A (r + d)).subdivisionSubcomplex (subdivLift P d)

@[simp] theorem subdivLift_zero (P : PreAbstractSimplicialComplex (IterSubdivVertex A r)) :
    subdivLift A r P 0 = P := by rfl

@[simp] theorem subdivLift_succ (P : PreAbstractSimplicialComplex (IterSubdivVertex A r)) (d : ℕ) :
    subdivLift A r P (d + 1) =
      (iterSubdiv A (r + d)).subdivisionSubcomplex (subdivLift A r P d) := by rfl

/-- Subcomplex inclusion `subdivLift A r P d ≤ iterSubdiv A (r + d)`. -/
theorem subdivLift_le {P : PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hP : P ≤ (iterSubdiv A r).toPreAbstractSimplicialComplex) :
    ∀ d : ℕ, subdivLift A r P d ≤ (iterSubdiv A (r + d)).toPreAbstractSimplicialComplex
  | 0 => hP | d + 1 => subdivisionSubcomplex_le (iterSubdiv A (r + d)) (subdivLift A r P d)

/-- Cover preservation for `subdivLift` across further barycentric subdivisions. -/
theorem subdivLift_cover {m : ℕ}
    {M : Fin m → PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hcov : ∀ σ ∈ iterSubdiv A r, ∃ i, σ ∈ M i) :
    ∀ (d : ℕ) (ρ : Finset (IterSubdivVertex A (r + d))),
      ρ ∈ iterSubdiv A (r + d) → ∃ i, ρ ∈ subdivLift A r (M i) d
  | 0, σ, hσ => hcov σ hσ
  | d + 1, ρ, hρ =>
    subdivisionSubcomplex_cover (iterSubdiv A (r + d)) (subdivLift_cover hcov d) ρ hρ

section Dec
variable [DecidableEq V]

/-- Preservation of $G$-invariance for `subdivLift` across further subdivisions. -/
theorem subdivLift_invariant {G : Type*} [Group G] {act : G → V → V}
    (hact : IsSimplicialComplexAction G act A)
    {P : PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hPinv : ∀ (g : G) ⦃σ⦄, σ ∈ P → σ.image ((iterSubdivAction hact r).1 g) ∈ P) :
    ∀ (d : ℕ) (g : G) ⦃ρ : Finset (IterSubdivVertex A (r + d))⦄, ρ ∈ subdivLift A r P d →
      ρ.image ((iterSubdivAction hact (r + d)).1 g) ∈ subdivLift A r P d
  | 0, _, _, hσ => hPinv _ hσ
  | d + 1, g, ρ, hρ => by
    change ρ.image ((iterSubdivAction hact ((r + d) + 1)).1 g) ∈
      (iterSubdiv A (r + d)).subdivisionSubcomplex (subdivLift A r P d)
    rw [iterSubdivAction_succ_fst]
    exact subdivisionSubcomplex_invariant (iterSubdivAction hact (r + d)).2
      (subdivLift_invariant hact hPinv d) g hρ

private noncomputable def liftBwd (P : PreAbstractSimplicialComplex (IterSubdivVertex A r))
    (_ : P ≤ (iterSubdiv A r).toPreAbstractSimplicialComplex) :
    (d : ℕ) → (subdivLift A r P d).vertexComplex →ₛ iterSubdiv P.vertexComplex d
  | 0 => SimplicialMap.id P.vertexComplex.toPreAbstractSimplicialComplex
  | d + 1 => (barycentricSubdivisionMap (liftBwd P ‹_› d)).comp
      (subdivStepBwd (iterSubdiv A (r + d)) (subdivLift A r P d))

private lemma liftBwd_zero_apply {P : PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hP : P ≤ (iterSubdiv A r).toPreAbstractSimplicialComplex)
    (w : (subdivLift A r P 0).vertices) : (liftBwd A r P hP 0 w).1 = w.1 := congrArg Subtype.val
  (SimplicialMap.id_apply (K := P.vertexComplex.toPreAbstractSimplicialComplex) w)

private lemma liftBwd_succ_apply {P : PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hP : P ≤ (iterSubdiv A r).toPreAbstractSimplicialComplex) (d : ℕ)
    (τ : (subdivLift A r P (d + 1)).vertices) : (liftBwd A r P hP (d + 1) τ).1 =
      (subdivStepBwd (iterSubdiv A (r + d)) (subdivLift A r P d) τ).1.image
        (liftBwd A r P hP d) := (congrArg Subtype.val (SimplicialMap.comp_apply _ _ τ)).trans
  (coe_barycentricSubdivisionMap_apply (liftBwd A r P hP d) _)

private lemma liftBwd_injective {P : PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hP : P ≤ (iterSubdiv A r).toPreAbstractSimplicialComplex) :
    ∀ d : ℕ, Function.Injective (liftBwd A r P hP d)
  | 0 => fun x₁ x₂ h ↦ Subtype.ext <| (liftBwd_zero_apply A r hP x₁).symm.trans
      ((congrArg Subtype.val h).trans (liftBwd_zero_apply A r hP x₂))
  | d + 1 => fun τ₁ τ₂ h ↦
      have ha : subdivStepBwd (iterSubdiv A (r + d)) (subdivLift A r P d) τ₁ =
          subdivStepBwd _ _ τ₂ := Subtype.ext <| Finset.image_injective
        (liftBwd_injective hP d) ((liftBwd_succ_apply A r hP d τ₁).symm.trans
          ((congrArg Subtype.val h).trans (liftBwd_succ_apply A r hP d τ₂)))
      Subtype.ext <| Subtype.ext <| (subdivStepBwd_image_val _ _ τ₁).symm.trans
        (ha ▸ subdivStepBwd_image_val _ _ τ₂)

private lemma vertexComplexInclusion_liftBwd
    {P : PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hP : P ≤ (iterSubdiv A r).toPreAbstractSimplicialComplex) :
    ∀ (d : ℕ) (y : (subdivLift A r P d).vertexComplex.Realization),
      iterSubdivRealizationHomeomorph A r ((vertexComplexInclusion (iterSubdiv A r) hP
          ).realizationMap (iterSubdivRealizationHomeomorph P.vertexComplex d
            ((liftBwd A r P hP d).realizationMap y))) =
        iterSubdivRealizationHomeomorph A (r + d) ((vertexComplexInclusion (iterSubdiv A (r + d))
          (subdivLift_le A r hP d)).realizationMap y)
  | 0, y => congrArg (iterSubdivRealizationHomeomorph A r) <| Subtype.ext <| by
      let y' : P.vertexComplex.Realization := y
      have h0 : ((iterSubdivRealizationHomeomorph P.vertexComplex 0
          ((liftBwd A r P hP 0).realizationMap y) : P.vertexComplex.Realization) :
            P.vertices →₀ ℝ) = y'.1 := by
        change (iterSubdivRealizationHomeomorph P.vertexComplex 0 ((SimplicialMap.id
          P.vertexComplex.toPreAbstractSimplicialComplex).realizationMap y')).1 = y'.1
        rw [iterSubdivRealizationHomeomorph_zero, SimplicialMap.realizationMap_val]
        exact (Finsupp.mapDomain_congr fun v _ ↦ SimplicialMap.id_apply
          (K := P.vertexComplex.toPreAbstractSimplicialComplex) v).trans Finsupp.mapDomain_id
      rw [SimplicialMap.realizationMap_val, h0, SimplicialMap.realizationMap_val]; rfl
  | d + 1, y => by
      let S₀ := iterSubdiv A (r + d); let P₀ := subdivLift A r P d
      let y' : (S₀.subdivisionSubcomplex P₀).vertexComplex.Realization := y
      have h1 : (liftBwd A r P hP (d + 1)).realizationMap y = (barycentricSubdivisionMap
          (liftBwd A r P hP d)).realizationMap ((subdivStepBwd S₀ P₀).realizationMap y') := by
        rw [← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]; rfl
      have hsub : (vertexComplexInclusion S₀ (subdivLift_le A r hP d)).realizationMap
            (barycentricSubdivisionRealizationHomeomorph P₀.vertexComplex
              ((subdivStepBwd S₀ P₀).realizationMap y')) =
          barycentricSubdivisionRealizationHomeomorph S₀ ((vertexComplexInclusion sd(S₀)
            (subdivisionSubcomplex_le S₀ P₀)).realizationMap y') := by
        rw [realizationMap_barycentricSubdivisionRealizationHomeomorph_of_injective
          (vertexComplexInclusion S₀ (subdivLift_le A r hP d)) Subtype.val_injective,
          ← ContinuousMap.comp_apply, ← SimplicialMap.realizationMap_comp]
        refine congrArg (barycentricSubdivisionRealizationHomeomorph S₀) <| congrArg (fun φ :
          (S₀.subdivisionSubcomplex P₀).vertexComplex →ₛ sd(S₀) ↦ φ.realizationMap y') <|
          DFunLike.ext _ _ fun τ ↦ Subtype.ext <| by
            simpa [SimplicialMap.comp_apply, coe_barycentricSubdivisionMap_apply] using
              subdivStepBwd_image_val S₀ P₀ τ
      have h_eq : (vertexComplexInclusion (iterSubdiv A (r + (d + 1)))
          (subdivLift_le A r hP (d + 1))).realizationMap y =
          (vertexComplexInclusion sd(S₀) (subdivisionSubcomplex_le S₀ P₀)).realizationMap y' :=
        Subtype.ext <| by
          simp only [SimplicialMap.realizationMap_val]; exact Finsupp.mapDomain_congr fun _ _ ↦ rfl
      rw [iterSubdivRealizationHomeomorph_succ, h1,
        ← realizationMap_barycentricSubdivisionRealizationHomeomorph_of_injective
          (liftBwd A r P hP d) (liftBwd_injective A r hP d),
        vertexComplexInclusion_liftBwd hP d, hsub, ← h_eq]
      exact (iterSubdivRealizationHomeomorph_succ A (r + d) _).symm

private lemma liftBwd_equivariant {G : Type*} [Group G] {act : G → V → V}
    (hact : IsSimplicialComplexAction G act A)
    {P : PreAbstractSimplicialComplex (IterSubdivVertex A r)}
    (hP : P ≤ (iterSubdiv A r).toPreAbstractSimplicialComplex)
    (hPinv : ∀ (g : G) ⦃σ⦄, σ ∈ P → σ.image ((iterSubdivAction hact r).1 g) ∈ P) :
    ∀ d : ℕ, IsEquivariantSimplicialMap G
      (vertexSubAction (subdivLift_invariant A r hact hPinv d))
      (iterSubdivAction (isSimplicialComplexAction_vertexSubAction
        (iterSubdivAction hact r).2 hPinv) d).1 (liftBwd A r P hP d)
  | 0 => (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun g v ↦ Subtype.ext <| by
      let v' : P.vertices := v
      have h0 : (liftBwd A r P hP 0 v).1 = v'.1 := liftBwd_zero_apply A r hP v
      rw [liftBwd_zero_apply, vertexSubAction_coe]
      change (iterSubdivAction hact r).1 g v'.1 = ((iterSubdivAction
        (isSimplicialComplexAction_vertexSubAction (iterSubdivAction hact r).2 hPinv) 0).1 g
        (liftBwd A r P hP 0 v)).1
      rw [iterSubdivAction_zero_fst]
      exact (congrArg ((iterSubdivAction hact r).1 g) h0.symm).trans
        (vertexSubAction_coe hPinv g (liftBwd A r P hP 0 v : P.vertices)).symm
  | d + 1 => (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun g τ ↦ by
      let S₀ := iterSubdiv A (r + d); let P₀ := subdivLift A r P d
      let hsubInv := subdivisionSubcomplex_invariant (iterSubdivAction hact (r + d)).2
        (subdivLift_invariant A r hact hPinv d)
      have hact_eq : vertexSubAction (subdivLift_invariant A r hact hPinv (d + 1)) g τ =
          vertexSubAction hsubInv g (τ : (S₀.subdivisionSubcomplex P₀).vertices) :=
        Subtype.ext <| congrFun (congrFun (iterSubdivAction_succ_fst hact (r + d)) g) τ.1
      have hs := (isEquivariantSimplicialMap_iff _ _ _ _).mp (subdivStepBwd_equivariant
        (iterSubdivAction hact (r + d)).2 (subdivLift_invariant A r hact hPinv d) hsubInv) g τ
      have hcoe (σ : IterSubdivVertex P.vertexComplex (d + 1)) :
          (show 𝒳(iterSubdiv P.vertexComplex d) from (iterSubdivAction
            (isSimplicialComplexAction_vertexSubAction (iterSubdivAction hact r).2 hPinv)
            (d + 1)).1 g σ).1 = (show 𝒳(iterSubdiv P.vertexComplex d) from σ).1.image
              ((iterSubdivAction (isSimplicialComplexAction_vertexSubAction
                (iterSubdivAction hact r).2 hPinv) d).1 g) :=
        (congrArg (fun x : 𝒳(iterSubdiv P.vertexComplex d) ↦ x.1) (congrFun (congrFun
          (iterSubdivAction_succ_fst _ d) g) σ)).trans (facePermAct_coe _ g _)
      refine Subtype.ext <| (liftBwd_succ_apply A r hP d _).trans ?_
      rw [hact_eq, hs, facePermAct_coe, Finset.image_image, hcoe, liftBwd_succ_apply,
        Finset.image_image]; exact Finset.image_congr fun v _ ↦
        (isEquivariantSimplicialMap_iff _ _ _ _).mp (liftBwd_equivariant hact hP hPinv d) g v

end Dec
end SubdivLiftHelpers

/-- Restriction of the canonical ordered approximation of the identity to a subdivision
subcomplex `M.toComplex.subdivisionSubcomplex P →ₛ P.vertexComplex`. -/
noncomputable def subdivSubcomplexApproxRestrict {W : Type*} [PartialOrder W]
    [DecidableEq W] (M : OrderedSimplicialComplex W) (P : PreAbstractSimplicialComplex W) :
    (M.toComplex.subdivisionSubcomplex P).vertexComplex →ₛ P.vertexComplex where
  toFun v := ⟨orderedApproxId M v.1, mem_vertices_of_mem
    (((M.toComplex.mem_subdivisionSubcomplex_iff P).mp (mem_vertices.mp v.2)).2 _
      (Finset.mem_singleton_self _)) (orderedApproxId_apply M v.1 ▸ orderedMaxVertex_mem M v.1)⟩
  map_face' ρ hρ := by
    have hρm := (M.toComplex.mem_subdivisionSubcomplex_iff P).mp (mem_vertexComplex.mp hρ)
    have hρ' := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρm.1
    obtain ⟨σmax, hσm, hσ⟩ := hρ'.2.exists_isGreatest (ρ.image Subtype.val).finite_toSet
      (Finset.coe_nonempty.mpr hρ'.1)
    change _ ∈ P.vertexComplex; rw [mem_vertexComplex]
    refine P.isRelLowerSet_faces.mem_of_le (hρm.2 σmax hσm) ?_
      (Finset.image_nonempty.mpr (Finset.image_nonempty.mpr (Finset.image_nonempty.mp hρ'.1)))
    rw [Finset.image_image, Finset.image_subset_iff]; intro v hv
    simpa only [Function.comp_apply, orderedApproxId_apply] using
      hσ (Finset.mem_image_of_mem Subtype.val hv) (orderedMaxVertex_mem M v.1)

@[simp] theorem subdivSubcomplexApproxRestrict_coe {W : Type*} [PartialOrder W] [DecidableEq W]
    (M : OrderedSimplicialComplex W) (P : PreAbstractSimplicialComplex W)
    (v : (M.toComplex.subdivisionSubcomplex P).vertices) :
    (subdivSubcomplexApproxRestrict M P v : W) = orderedApproxId M v.1 := by rfl

/-- Pointwise evaluation of `iterOrderedApproxId` at step `r + 1`. -/
theorem iterOrderedApproxId_succ_apply {W : Type*} [PartialOrder W] [DecidableEq W]
    (M : OrderedSimplicialComplex W) (r : ℕ) (σ : IterSubdivVertex M.toComplex (r + 1)) :
    iterOrderedApproxId M (r + 1) σ =
      iterOrderedApproxId M r (orderedApproxId (iterOrderedSubdiv M r) σ) :=
  (congrFun (congrArg DFunLike.coe (iterOrderedApproxId_succ M r)) σ).trans
    (SimplicialMap.comp_apply _ _ σ)

/-! ### 3. Subordinate Subcomplex Covers and Joint Restricted Approximations -/

private lemma openStarRealization_simplicialMap {α β : Type*} [DecidableEq β]
    {A : AbstractSimplicialComplex α} {B : AbstractSimplicialComplex β} (p : A →ₛ B) {w : α}
    {z : A.Realization} (hz : z ∈ A.openStarRealization w) :
    p.realizationMap z ∈ B.openStarRealization (p w) := by
  rw [AbstractSimplicialComplex.mem_openStarRealization_iff_mem_support] at hz ⊢
  rw [support_realizationMap]; exact Finset.mem_image_of_mem p hz

section SubordHelpers
variable {V : Type*} [Finite V] [PartialOrder V] (K : OrderedSimplicialComplex V) (n r : ℕ)

/-- Subcomplex of `iterSubdiv (K.orderedPower n).toComplex r` consisting of faces whose realized
closed simplices map into `U ⊆ |K|^n`. -/
noncomputable def subordSubcomplex (U : Set (Fin n → K.toComplex.Realization)) :
    PreAbstractSimplicialComplex (IterSubdivVertex (K.orderedPower n).toComplex r) where
  faces := {σ | σ ∈ iterSubdiv (K.orderedPower n).toComplex r ∧
    iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r ''
      {x : (iterSubdiv (K.orderedPower n).toComplex r).Realization | x.1.support ⊆ σ} ⊆
      orderedPowerRealizationHomeomorph K n ⁻¹' U}
  isRelLowerSet_faces := fun {_} ⟨hσS, hσU⟩ ↦
    ⟨((iterSubdiv (K.orderedPower n).toComplex r).isRelLowerSet_faces hσS).1, fun _ hτσ hτ ↦
      ⟨((iterSubdiv (K.orderedPower n).toComplex r).isRelLowerSet_faces hσS).2 hτσ hτ,
        Set.Subset.trans (Set.image_mono fun _ hx ↦ Finset.Subset.trans hx hτσ) hσU⟩⟩

/-- Ordering `subordSubcomplex K n r U ≤ iterSubdiv (K.orderedPower n).toComplex r`. -/
theorem subordSubcomplex_le (U : Set (Fin n → K.toComplex.Realization)) :
    subordSubcomplex K n r U ≤
      (iterSubdiv (K.orderedPower n).toComplex r).toPreAbstractSimplicialComplex :=
  fun _ hσ ↦ hσ.1

section Dec
variable [DecidableEq V]

/-- Continuous inclusion of `|(subordSubcomplex K n r U).vertexComplex|` into `U`. -/
noncomputable def subordinateIncl (U : Set (Fin n → K.toComplex.Realization)) :
    C((subordSubcomplex K n r U).vertexComplex.Realization, U) :=
  let S := iterSubdiv (K.orderedPower n).toComplex r
  let h_r := iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r
  let Φ := orderedPowerRealizationHomeomorph K n
  ⟨fun x ↦ ⟨Φ (h_r ((S.subcomplexPolyhedronHomeomorph (subordSubcomplex_le K n r U)) x).1),
      (S.subcomplexPolyhedronHomeomorph _ x).2.2
        ⟨(S.subcomplexPolyhedronHomeomorph _ x).1, Finset.Subset.rfl, rfl⟩⟩,
    (Φ.continuous.comp (h_r.continuous.comp (continuous_subtype_val.comp
      (S.subcomplexPolyhedronHomeomorph _).continuous))).subtype_mk _⟩

/-- $\Sigma_n$-invariance of `subordSubcomplex K n r U` when `U` is $\Sigma_n$-invariant. -/
theorem subordSubcomplex_invariant {U : Set (Fin n → K.toComplex.Realization)}
    (hUinv : IsActionInvariant (permActTuple (X := K.toComplex.Realization) (n := n)) U)
    (g : Equiv.Perm (Fin n)) ⦃σ⦄ (hσ : σ ∈ subordSubcomplex K n r U) :
    σ.image ((iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K n
      ).toSimplicial r).1 g) ∈ subordSubcomplex K n r U := by
  let hactR := iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r
  refine ⟨hactR.2.image_mem g hσ.1, ?_⟩; rintro _ ⟨x, hx, rfl⟩
  let x' := (actionSimplicialMap hactR.2 g⁻¹).realizationMap x
  have ⟨h1, hmul, _⟩ := (isSimplicialComplexAction_def _ _ _).mp hactR.2
  have hx' : x'.1.support ⊆ σ := by
    rw [support_realizationMap]; rintro v hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u, hu, huw⟩ := Finset.mem_image.mp (hx hw)
    rwa [show actionSimplicialMap hactR.2 g⁻¹ w = u by
      rw [actionSimplicialMap_apply, ← huw, ← hmul, inv_mul_cancel, h1]]
  have hact : x = (actionSimplicialMap hactR.2 g).realizationMap x' := Subtype.ext <| by
    dsimp only [x']
    simp only [SimplicialMap.realizationMap_val, ← Finsupp.mapDomain_comp,
      show ⇑(actionSimplicialMap hactR.2 g) ∘ ⇑(actionSimplicialMap hactR.2 g⁻¹) = id from
        funext fun v ↦ by simp [← hmul, h1], Finsupp.mapDomain_id]
  change orderedPowerRealizationHomeomorph K n
    (iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r x) ∈ U
  rw [hact, orderedPowerHomeomorph_equivariant]; exact hUinv g _ (hσ.2 ⟨x', hx', rfl⟩)

/-- Equivariance of `subordinateIncl K n r U` when `U` is $\Sigma_n$-invariant. -/
theorem subordinateIncl_equivariant {U : Set (Fin n → K.toComplex.Realization)}
    (hUinv : IsActionInvariant (permActTuple (X := K.toComplex.Realization) (n := n)) U)
    (g : Equiv.Perm (Fin n)) (x : (subordSubcomplex K n r U).vertexComplex.Realization) :
    subordinateIncl K n r U ((actionSimplicialMap (isSimplicialComplexAction_vertexSubAction
        (iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).2
        (subordSubcomplex_invariant K n r hUinv)) g).realizationMap x) =
      subsetPermAct hUinv g (subordinateIncl K n r U x) := Subtype.ext <| by
  let hactR := iterSubdivAction (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r
  dsimp only [subordinateIncl, ContinuousMap.coe_mk]
  rw [subcomplexPolyhedronHomeomorph_apply_val,
    ← realizationMap_actionSimplicialMap_vertexComplexInclusion hactR.2
      (subordSubcomplex_le K n r U) (subordSubcomplex_invariant K n r hUinv),
    ← subcomplexPolyhedronHomeomorph_apply_val (subordSubcomplex_le K n r U), subsetPermAct_coe]
  exact orderedPowerHomeomorph_equivariant K n r g _

/-- Transfer of `IsSimplicialApprox` along the coordinate projection composition with
`subordinateIncl`. -/
theorem isSimplicialApprox_subordinateIncl_proj (r₀ : ℕ)
    (U : Set (Fin n → K.toComplex.Realization))
    {φ : iterSubdiv (subordSubcomplex K n r U).vertexComplex r₀ →ₛ K.toComplex} {j : Fin n}
    (hφ : IsSimplicialApprox (iterSubdiv (subordSubcomplex K n r U).vertexComplex r₀) K.toComplex
      (((subsetProj U j).comp (subordinateIncl K n r U)) ∘
        iterSubdivRealizationHomeomorph _ r₀) φ) :
    IsSimplicialApprox (iterSubdiv (subordSubcomplex K n r U).vertexComplex r₀) K.toComplex
      (fun x ↦ (K.orderedPowerProj n j).realizationMap
        (iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r
          (((iterSubdiv (K.orderedPower n).toComplex r).subcomplexPolyhedronHomeomorph
            (subordSubcomplex_le K n r U) (iterSubdivRealizationHomeomorph _ r₀ x)).1))) φ := by
  rw [isSimplicialApprox_iff]; rintro v _ ⟨x, hx, rfl⟩
  have hs := (isSimplicialApprox_iff _ _ _ _).mp hφ v (Set.mem_image_of_mem _ hx)
  dsimp only [Function.comp_apply] at hs
  rw [ContinuousMap.comp_apply, subsetProj_apply] at hs
  dsimp only [subordinateIncl, ContinuousMap.coe_mk] at hs
  rwa [orderedPowerRealizationHomeomorph_apply_proj] at hs

end Dec
end SubordHelpers

/-- For any open cover of `|K|^n` ($K$ finite), there exists a subdivision stage `r` whose
subordinate subcomplexes cover `iterSubdiv (K.orderedPower n).toComplex r`. -/
theorem exists_subordSubcomplex_cover {V : Type*} [Finite V] [PartialOrder V]
    (K : OrderedSimplicialComplex V) {n m : ℕ}
    (U : Fin m → Set (Fin n → K.toComplex.Realization)) (hUopen : ∀ i, IsOpen (U i))
    (hUcov : (⋃ i, U i) = univ) :
    ∃ r : ℕ, ∀ σ ∈ iterSubdiv (K.orderedPower n).toComplex r,
      ∃ i, σ ∈ subordSubcomplex K n r (U i) := by
  let Φ := orderedPowerRealizationHomeomorph K n; let _ : Finite (Fin n → V) := inferInstance
  obtain ⟨r, hr⟩ := exists_iterSubdiv_subordinate_cover (K.orderedPower n).toComplex
    (fun i ↦ Φ ⁻¹' U i) (fun i ↦ (hUopen i).preimage Φ.continuous) (eq_univ_of_forall fun z ↦
      let ⟨i, hi⟩ := mem_iUnion.mp (hUcov ▸ mem_univ (Φ z) : Φ z ∈ ⋃ i, U i)
      mem_iUnion.mpr ⟨i, hi⟩)
  exact ⟨r, fun σ hσ ↦ let ⟨i, hi⟩ := (hr r le_rfl).1 σ hσ; ⟨i, hσ, hi⟩⟩

/-- Induced ordered simplicial complex structure on the vertex complex of a subcomplex of an
ordered simplicial complex. -/
noncomputable def subcomplexOrderedComplex {W : Type*} [PartialOrder W] [DecidableEq W]
    (M : OrderedSimplicialComplex W) {P : PreAbstractSimplicialComplex W}
    (hP : P ≤ M.toComplex.toPreAbstractSimplicialComplex) :
    OrderedSimplicialComplex P.vertices where
  toComplex := P.vertexComplex
  isChain_face _ hσ := fun _ ha _ hb hne ↦ M.isChain_face (hP (mem_vertexComplex.mp hσ))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hb)) (Subtype.coe_ne_coe.mpr hne)

section SubdivApproxDownHelpers
variable {W : Type*} [PartialOrder W] [DecidableEq W] (M : OrderedSimplicialComplex W) (a : ℕ)

private noncomputable def subdivApproxDown :
    (d : ℕ) → iterSubdiv M.toComplex (a + d) →ₛ iterSubdiv M.toComplex a
  | 0 => SimplicialMap.id _
  | d + 1 => (subdivApproxDown d).comp (orderedApproxId (iterOrderedSubdiv M (a + d)))

private lemma subdivApproxDown_zero_apply (v : IterSubdivVertex M.toComplex (a + 0)) :
    subdivApproxDown M a 0 v = v :=
  SimplicialMap.id_apply (K := (iterSubdiv M.toComplex a).toPreAbstractSimplicialComplex) v

private lemma subdivApproxDown_succ_apply (d : ℕ)
    (v : IterSubdivVertex M.toComplex (a + (d + 1))) :
    subdivApproxDown M a (d + 1) v =
      subdivApproxDown M a d (orderedApproxId (iterOrderedSubdiv M (a + d)) v) :=
  SimplicialMap.comp_apply _ _ v

private lemma subdivApproxDown_isSimplicialApprox :
    ∀ d : ℕ, IsSimplicialApprox (iterSubdiv M.toComplex (a + d)) (iterSubdiv M.toComplex a)
      ((iterSubdivRealizationHomeomorph M.toComplex a).symm ∘
        iterSubdivRealizationHomeomorph M.toComplex (a + d)) (subdivApproxDown M a d)
  | 0 => (isSimplicialApprox_iff _ _ _ _).mpr fun v _ ⟨x, hx, h⟩ ↦ h ▸ by
      change (iterSubdivRealizationHomeomorph M.toComplex a).symm
        (iterSubdivRealizationHomeomorph M.toComplex a x) ∈ _
      rwa [Homeomorph.symm_apply_apply, subdivApproxDown_zero_apply]
  | d + 1 => (isSimplicialApprox_iff _ _ _ _).mpr fun v _ ⟨x, hx, h⟩ ↦ h ▸ by
      let v' : 𝒳(iterSubdiv M.toComplex (a + d)) := v
      let x' : sd(iterSubdiv M.toComplex (a + d)).Realization := x
      have hs := (isSimplicialApprox_iff _ _ _ _).mp
        (isSimplicialApprox_orderedApproxId (iterOrderedSubdiv M (a + d))) v' ⟨x', hx, rfl⟩
      rw [Function.comp_apply, subdivApproxDown_succ_apply]
      change (iterSubdivRealizationHomeomorph M.toComplex a).symm
        (iterSubdivRealizationHomeomorph M.toComplex ((a + d) + 1) x') ∈ _
      rw [iterSubdivRealizationHomeomorph_succ]
      exact (isSimplicialApprox_iff _ _ _ _).mp (subdivApproxDown_isSimplicialApprox d)
        (orderedApproxId (iterOrderedSubdiv M (a + d)) v') ⟨_, hs, rfl⟩

private lemma subdivApproxDown_equivariant {G : Type*} [Group G] {act : G → W → W}
    (hact : IsOrderedSimplicialComplexAction G act M) :
    ∀ d : ℕ, IsEquivariantSimplicialMap G (iterSubdivAction hact.toSimplicial (a + d)).1
      (iterSubdivAction hact.toSimplicial a).1 (subdivApproxDown M a d)
  | 0 => (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun _ _ ↦ by
      rw [subdivApproxDown_zero_apply, subdivApproxDown_zero_apply]; rfl
  | d + 1 => (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun g v ↦ by
      let v' : 𝒳((iterOrderedSubdiv M (a + d)).toComplex) := v
      have hact1 : (iterSubdivAction hact.toSimplicial (a + (d + 1))).1 g v =
          facePermAct (iterSubdivAction_ordered hact (a + d)).toSimplicial g v' :=
        congrFun (congrFun (iterSubdivAction_succ_fst hact.toSimplicial (a + d)) g) v'
      rw [subdivApproxDown_succ_apply, subdivApproxDown_succ_apply, hact1,
        (isEquivariantSimplicialMap_iff _ _ _ _).mp
          (orderedApproxId_equivariant (iterSubdivAction_ordered hact (a + d))) g v']
      exact (isEquivariantSimplicialMap_iff _ _ _ _).mp (subdivApproxDown_equivariant hact d) g _

end SubdivApproxDownHelpers

/-- Given simplicial approximations `φ : Fin n → (iterSubdiv P.vertexComplex r₀i →ₛ K.toComplex)`
at stage `r₀i ≤ R₀`, produces an equivariant restriction
`rest : (subdivLift _ r P R₀).vertexComplex →ₛ iterSubdiv P.vertexComplex r₀i` such that
`(φ j).comp rest` is $1$-contiguous to the restricted simplicial projection at stage `r + R₀`. -/
theorem exists_liftedCoverRestrict {V : Type*} [PartialOrder V] [DecidableEq V]
    (K : OrderedSimplicialComplex V) (n r : ℕ)
    {P : PreAbstractSimplicialComplex (IterSubdivVertex (K.orderedPower n).toComplex r)}
    (hP : P ≤ (iterSubdiv (K.orderedPower n).toComplex r).toPreAbstractSimplicialComplex)
    {R₀ r₀i d : ℕ} (hd : r₀i + d = R₀) (φ : Fin n → (iterSubdiv P.vertexComplex r₀i →ₛ K.toComplex))
    (hφ : ∀ j : Fin n, IsSimplicialApprox (iterSubdiv P.vertexComplex r₀i) K.toComplex
      (fun x ↦ (K.orderedPowerProj n j).realizationMap
        (iterSubdivRealizationHomeomorph (K.orderedPower n).toComplex r
          (((iterSubdiv (K.orderedPower n).toComplex r).subcomplexPolyhedronHomeomorph hP
            (iterSubdivRealizationHomeomorph P.vertexComplex r₀i x)).1))) (φ j)) :
    ∃ rest : (subdivLift (K.orderedPower n).toComplex r P R₀).vertexComplex →ₛ
        iterSubdiv P.vertexComplex r₀i,
      (∀ (hPinv : ∀ (g : Equiv.Perm (Fin n)) ⦃σ⦄, σ ∈ P → σ.image ((iterSubdivAction
          (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).1 g) ∈ P),
        IsEquivariantSimplicialMap (Equiv.Perm (Fin n)) (vertexSubAction (subdivLift_invariant
            (K.orderedPower n).toComplex r (isOrderedSimplicialComplexAction_orderedPower K
              n).toSimplicial hPinv R₀))
          (iterSubdivAction (isSimplicialComplexAction_vertexSubAction (iterSubdivAction
            (isOrderedSimplicialComplexAction_orderedPower K n).toSimplicial r).2 hPinv) r₀i).1
          rest) ∧
      (∀ j : Fin n, AreContiguous ((φ j).comp rest)
        (((K.orderedPowerProj n j).comp (iterOrderedApproxId (K.orderedPower n) (r + R₀))).comp
          (vertexComplexInclusion (iterSubdiv (K.orderedPower n).toComplex (r + R₀))
            (subdivLift_le (K.orderedPower n).toComplex r hP R₀)))) := by
  subst hd; let KO := K.orderedPower n; let S := iterSubdiv KO.toComplex r
  let S_R := iterSubdiv KO.toComplex (r + (r₀i + d))
  let L'' := subdivLift KO.toComplex r P (r₀i + d)
  let hL'' := subdivLift_le KO.toComplex r hP (r₀i + d)
  let hP' : P ≤ (iterOrderedSubdiv KO r).toComplex.toPreAbstractSimplicialComplex :=
    iterOrderedSubdiv_toComplex KO r ▸ hP
  let O := subcomplexOrderedComplex (iterOrderedSubdiv KO r) hP'
  let rest : L''.vertexComplex →ₛ iterSubdiv P.vertexComplex r₀i :=
    (subdivApproxDown O r₀i d).comp (liftBwd KO.toComplex r P hP (r₀i + d))
  have hrest w : rest w = subdivApproxDown O r₀i d (liftBwd KO.toComplex r P hP (r₀i + d) w) :=
    SimplicialMap.comp_apply _ _ w
  refine ⟨rest, fun hPinv ↦ (isEquivariantSimplicialMap_iff _ _ _ _).mpr fun g v ↦ ?_,
      fun j ↦ ?_⟩
  · let hact0 := isOrderedSimplicialComplexAction_orderedPower K n
    let hactR := iterSubdivAction_ordered hact0 r
    let hO : IsOrderedSimplicialComplexAction _ (vertexSubAction hPinv) O :=
      (isOrderedSimplicialComplexAction_def _ _ _).mpr ⟨isSimplicialComplexAction_vertexSubAction
        hactR.toSimplicial hPinv, fun g _ hσ v hv w hw hvw ↦ ((isOrderedSimplicialComplexAction_def
        _ _ _).mp hactR).2 g (hP' (mem_vertexComplex.mp hσ)) v.1 (Finset.mem_image_of_mem _ hv) w.1
        (Finset.mem_image_of_mem _ hw) hvw⟩
    rw [hrest, hrest, (isEquivariantSimplicialMap_iff _ _ _ _).mp
      (liftBwd_equivariant KO.toComplex r hact0.toSimplicial hP hPinv (r₀i + d)) g v]
    exact (isEquivariantSimplicialMap_iff _ _ _ _).mp (subdivApproxDown_equivariant O r₀i hO d) g _
  · let h_tot := iterSubdivRealizationHomeomorph KO.toComplex (r + (r₀i + d))
    refine areContiguous_of_isSimplicialApprox (f := (K.orderedPowerProj n j).realizationMap.comp
      ((h_tot : C(_, _)).comp (vertexComplexInclusion S_R hL'').realizationMap)) ?_ ?_
    · rw [isSimplicialApprox_iff]; rintro v _ ⟨x, hx, rfl⟩
      let z := (iterSubdivRealizationHomeomorph P.vertexComplex r₀i).symm
        (iterSubdivRealizationHomeomorph P.vertexComplex (r₀i + d)
          ((liftBwd KO.toComplex r P hP (r₀i + d)).realizationMap x))
      have hz : z ∈ (iterSubdiv P.vertexComplex r₀i).openStarRealization (rest v) := by
        rw [hrest]; exact (isSimplicialApprox_iff _ _ _ _).mp
          (subdivApproxDown_isSimplicialApprox O r₀i d) _ (Set.mem_image_of_mem _
            (openStarRealization_simplicialMap (liftBwd KO.toComplex r P hP (r₀i + d)) hx))
      have hadd : iterSubdivRealizationHomeomorph KO.toComplex r (S.subcomplexPolyhedronHomeomorph
            hP (iterSubdivRealizationHomeomorph P.vertexComplex r₀i z)).1 =
          h_tot ((vertexComplexInclusion S_R hL'').realizationMap x) := by
        rw [(iterSubdivRealizationHomeomorph P.vertexComplex r₀i).apply_symm_apply,
          subcomplexPolyhedronHomeomorph_apply_val]
        exact vertexComplexInclusion_liftBwd KO.toComplex r hP (r₀i + d) x
      change (K.orderedPowerProj n j).realizationMap
          (h_tot ((vertexComplexInclusion S_R hL'').realizationMap x)) ∈ _
      rw [← hadd, SimplicialMap.comp_apply]
      exact (isSimplicialApprox_iff _ _ _ _).mp (hφ j) (rest v) (Set.mem_image_of_mem _ hz)
    · rw [isSimplicialApprox_iff]; rintro v _ ⟨x, hx, rfl⟩
      simpa [h_tot, SimplicialMap.comp_apply] using openStarRealization_simplicialMap
        (K.orderedPowerProj n j) ((isSimplicialApprox_iff _ _ _ _).mp
          (isSimplicialApprox_iterOrderedApproxId KO (r + (r₀i + d))) v.1
          (Set.mem_image_of_mem _ (openStarRealization_simplicialMap
            (vertexComplexInclusion S_R hL'') hx)))

end SubcomplexAndSubdiv

end Papers.arxiv_2104_03038
