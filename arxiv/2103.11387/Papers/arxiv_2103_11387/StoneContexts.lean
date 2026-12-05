module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prosenjit Howlader, Mohua Banerjee,
   "Topological Representation of Double Boolean Algebras", arXiv:2103.11387,
   https://arxiv.org/abs/2103.11387. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11387.Defs
public import Papers.arxiv_2103_11387.AlgebraicProperties
public import Papers.arxiv_2103_11387.TopologicalContexts
public import PaperLib.Order.DoubleBooleanAlgebra.PrimeIdeal
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Topology.Instances.CantorSet

import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.OrderClosed

/-!
# Stone Context Examples, Categories, and Evaluation Maps

Formalization of the concrete Stone context examples, the categories $\mathbf{Scxt}$,
$\mathbf{FCDBA}$, and $\mathbf{PDBA}$, the pure-subalgebra restriction functor $G$, the
evaluation maps $k_1, k_2$, and pullback injectivity for Stone contexts from Howlader–Banerjee,
*Topological Representation of Double Boolean Algebras* (`arXiv:2103.11387`, `2021-03-21`), under
standard Lean axioms.

## Main declarations

- `discreteTopContext`, `discreteTopContext_isCTSCR`, `discreteTopContext_isStoneContext`,
  `finiteDiscreteStoneContext`: finite contexts equipped with discrete topologies as Stone
  contexts.
- `constClopenTopContext_isStoneContext`, `constClopenStoneContext`: constant-clopen Stone
  contexts $\mathbb{K}_+^T$ on Stone spaces.
- `cantorTopContext`, `isStoneSpace_cantorSet`, `cantorTopContext_isCTSCR`,
  `cantorTopContext_isStoneContext`, `cantorStoneContext`: Stone context on the ternary Cantor
  set with incidence relation $y \le x$.
- `ScxtCat`, `FCDBACat`, `PDBACat`: the categories of Stone contexts (with CTSCR-homeomorphisms),
  fully contextual double Boolean algebras, and pure double Boolean algebras (with dBa
  isomorphisms), together with `mkIso` helpers.
- `pureFunctor`, `instPureFunctorFaithful`, `instPureFunctorFull`: the full and faithful
  covariant functor $G : \mathbf{FCDBA} \to \mathbf{PDBA}$ taking each algebra to its pure
  subalgebra.
- `evalPrimaryFilter`, `evalPrimaryIdeal`, `evalPrimaryFilter_complStandardRel_iff`,
  `evalPrimaryFilter_injective`, `evalPrimaryIdeal_injective`: evaluation maps $k_1, k_2$ from a
  CTSCR or Stone context into the primary filters and primary ideals of
  $\mathcal{S}^T(\mathbb{K}^T)$.
- `pullbackSemiIso_injective`: two CTSCR-homeomorphisms between Stone contexts coincide if they
  induce the same pullback isomorphism on clopen object-oriented semiconcepts.

## Source correspondence

- `main.tex` (`arXiv:2103.11387`, `2021-03-21`), Section 6:
  - §6.1: `discreteTopContext`, `discreteTopContext_isStoneContext`, `finiteDiscreteStoneContext`
    (finite discrete Stone context example); `constClopenTopContext_isStoneContext`,
    `constClopenStoneContext` (`Example \ref{example of stone context}`); `cantorTopContext`,
    `isStoneSpace_cantorSet`, `cantorTopContext_isCTSCR`, `cantorTopContext_isStoneContext`,
    `cantorStoneContext` (Cantor set Stone context example);
    `ScxtCat` (`Proposition \ref{catScxt}`).
  - §6.2.1: `FCDBACat`, `PDBACat` (category proposition); `pureFunctor`,
    `instPureFunctorFaithful`, `instPureFunctorFull` (functor $G$ and its full-faithfulness in
    `Theorem \ref{algebricdualty}`).
  - §6.2.2: `evalPrimaryFilter`, `evalPrimaryIdeal` (`Proposition \ref{dualitypro}`);
    `evalPrimaryFilter_complStandardRel_iff`, `evalPrimaryFilter_injective`,
    `evalPrimaryIdeal_injective` (injectivity and relation preservation of $(k_1, k_2)$ in
    `Theorem \ref{isom for boolean ctx}`); `pullbackSemiIso_injective`
    (`Proposition \ref{dBa-hom and ctx homeo}`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11387

open Set Function Concept Order CategoryTheory
open scoped Order.DoubleBooleanAlgebra

/-! ### Finite discrete Stone contexts -/

section FiniteDiscreteStoneContext

/-- A formal context `(X, Y, R)` equipped with the discrete topology `⊥` on both carriers. -/
def discreteTopContext (X Y : Type*) (R : X → Y → Prop) : TopContext where
  Obj := X
  PropCarrier := Y
  topObj := ⊥
  topProp := ⊥
  rel := R

@[simp, grind =] theorem discreteTopContext_obj (X Y : Type*) (R : X → Y → Prop) :
    (discreteTopContext X Y R).Obj = X := rfl

@[simp, grind =] theorem discreteTopContext_prop (X Y : Type*) (R : X → Y → Prop) :
    (discreteTopContext X Y R).PropCarrier = Y := rfl

@[simp, grind =] theorem discreteTopContext_rel {X Y : Type*} (R : X → Y → Prop) (x : X) (y : Y) :
    (discreteTopContext X Y R).rel x y ↔ R x y := Iff.rfl

/-- Every discrete topological context is a CTSCR. -/
theorem discreteTopContext_isCTSCR {X Y : Type*} (R : X → Y → Prop) :
    (discreteTopContext X Y R).IsCTSCR := by
  have _ : DiscreteTopology (discreteTopContext X Y R).Obj := ⟨rfl⟩
  have _ : DiscreteTopology (discreteTopContext X Y R).PropCarrier := ⟨rfl⟩
  rw [TopContext.isCTSCR_iff, isRelContinuous_iff_isOpen, isRelContinuous_swap_iff_isOpen]
  exact ⟨fun _ _ ↦ ⟨isOpen_discrete _, isOpen_discrete _⟩,
    fun _ _ ↦ ⟨isOpen_discrete _, isOpen_discrete _⟩⟩

private lemma isStoneSpace_of_finite_discrete (X : Type*) [TopologicalSpace X]
    [DiscreteTopology X] [Finite X] : IsStoneSpace X := by
  refine ⟨Finite.compactSpace, ?_⟩
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  exact ⟨{x}, isClopen_discrete {x}, mem_singleton x, fun hy ↦ hxy (mem_singleton_iff.mp hy).symm⟩

/-- Any context on finite discrete spaces is a Stone context. -/
theorem discreteTopContext_isStoneContext {X Y : Type*} [Finite X] [Finite Y]
    (R : X → Y → Prop) : (discreteTopContext X Y R).IsStoneContext := by
  have _ : DiscreteTopology (discreteTopContext X Y R).Obj := ⟨rfl⟩
  have _ : DiscreteTopology (discreteTopContext X Y R).PropCarrier := ⟨rfl⟩
  have _ : Finite (discreteTopContext X Y R).Obj := ‹Finite X›
  have _ : Finite (discreteTopContext X Y R).PropCarrier := ‹Finite Y›
  refine ⟨discreteTopContext_isCTSCR R,
    isStoneSpace_of_finite_discrete (discreteTopContext X Y R).Obj,
    isStoneSpace_of_finite_discrete (discreteTopContext X Y R).PropCarrier,
    fun g m hsep ↦ ?_⟩
  let c : ClopenOOSemiconcept (discreteTopContext X Y R) :=
    { toOOSemiconcept := ⟨propPos R {m}, {m}, Or.inr rfl⟩
      isClopen_extent := isClopen_discrete _
      isClopen_intent := isClopen_discrete _ }
  have hg : g ∈ propPos R {m} := hsep c (mem_singleton m)
  obtain ⟨y, hy, hgy⟩ := hg
  have hy' : y = m := hy
  exact hy' ▸ hgy

/-- Bundled Stone context associated to an arbitrary relation on finite discrete types. -/
def finiteDiscreteStoneContext (X Y : Type*) [Finite X] [Finite Y] (R : X → Y → Prop) :
    StoneContext :=
  StoneContext.ofIsStoneContext (discreteTopContext X Y R) (discreteTopContext_isStoneContext R)

end FiniteDiscreteStoneContext

/-! ### Constant-clopen Stone contexts -/

section ConstClopenStoneContext

/-- For any two Stone spaces `X`, `Y` and any clopen subset `C ⊆ Y`, the constant-clopen context
`constClopenTopContext X Y C` is a Stone context. -/
theorem constClopenTopContext_isStoneContext {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (hX : IsStoneSpace X) (hY : IsStoneSpace Y) {C : Set Y}
    (hC : IsClopen C) : (constClopenTopContext X Y C).IsStoneContext := by
  refine ⟨constClopenTopContext_isCTSCR hC, hX, hY, fun g m hsep ↦ ?_⟩
  by_contra hgm
  have hne : (∅ : Set X) ≠ univ := fun h ↦ by
    have : g ∈ (∅ : Set X) := h ▸ mem_univ g
    exact this
  let c : ClopenOOSemiconcept (constClopenTopContext X Y C) :=
    { toOOSemiconcept :=
        ⟨∅, Cᶜ, Or.inl (constClopenTopContext_objNec_of_ne_univ hne)⟩
      isClopen_extent := isClopen_empty
      isClopen_intent := hC.compl }
  exact hsep c hgm

/-- Bundled Stone context determined by a clopen subset `C ⊆ Y` of a Stone space `Y`. -/
def constClopenStoneContext (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsStoneSpace X) (hY : IsStoneSpace Y) (C : Set Y) (hC : IsClopen C) : StoneContext :=
  StoneContext.ofIsStoneContext (constClopenTopContext X Y C)
    (constClopenTopContext_isStoneContext hX hY hC)

end ConstClopenStoneContext

/-! ### Cantor set Stone context -/

section CantorStoneContext

/-- The topological context on the ternary Cantor set `cantorSet` with the subspace topology from
`ℝ` and incidence relation $x \mathrel{R} y \iff y \le x$ (so $R(x) = [0, x] \cap C$). -/
noncomputable def cantorTopContext : TopContext where
  Obj := cantorSet
  PropCarrier := cantorSet
  topObj := inferInstance
  topProp := inferInstance
  rel x y := (y : ℝ) ≤ (x : ℝ)

@[simp, grind =] theorem cantorTopContext_obj : cantorTopContext.Obj = cantorSet := rfl

@[simp, grind =] theorem cantorTopContext_prop : cantorTopContext.PropCarrier = cantorSet := rfl

@[simp, grind =] theorem cantorTopContext_rel (x y : cantorSet) :
    cantorTopContext.rel x y ↔ (y : ℝ) ≤ (x : ℝ) := Iff.rfl

/-- The ternary Cantor set with the subspace topology from `ℝ` is a Stone space. -/
theorem isStoneSpace_cantorSet : IsStoneSpace cantorSet := by
  refine ⟨isCompact_iff_compactSpace.mp isCompact_cantorSet, ?_⟩
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  have he : cantorSetHomeomorphNatToBool x ≠ cantorSetHomeomorphNatToBool y :=
    fun h ↦ hxy (cantorSetHomeomorphNatToBool.injective h)
  have hne : ∃ n : ℕ, cantorSetHomeomorphNatToBool x n ≠ cantorSetHomeomorphNatToBool y n := by
    by_contra hall
    push Not at hall
    exact he (funext hall)
  obtain ⟨n, hn⟩ := hne
  let U : Set cantorSet :=
    (fun z : cantorSet ↦ cantorSetHomeomorphNatToBool z n) ⁻¹'
      {cantorSetHomeomorphNatToBool x n}
  have hcont : Continuous (fun z : cantorSet ↦ cantorSetHomeomorphNatToBool z n) :=
    (continuous_apply n).comp cantorSetHomeomorphNatToBool.continuous
  refine ⟨U, (isClopen_discrete _).preimage hcont, rfl, fun hy ↦ hn hy.symm⟩

private lemma cantorTopContext_propPos_eq (O : Set cantorSet) :
    propPos (fun x y : cantorSet ↦ (y : ℝ) ≤ (x : ℝ)) O =
      O ∪ ⋃ y ∈ O, (Subtype.val : cantorSet → ℝ) ⁻¹' Set.Ioi (y : ℝ) := by
  ext z
  simp only [mem_propPos_iff, mem_union, mem_iUnion, mem_preimage, mem_Ioi, exists_prop]
  constructor
  · rintro ⟨y, hyO, hyz⟩
    rcases eq_or_lt_of_le hyz with heq | hlt
    · exact Or.inl (Subtype.ext heq ▸ hyO)
    · exact Or.inr ⟨y, hyO, hlt⟩
  · rintro (hzO | ⟨y, hyO, hlt⟩)
    · exact ⟨z, hzO, le_rfl⟩
    · exact ⟨y, hyO, le_of_lt hlt⟩

private lemma cantorTopContext_objPos_eq (O : Set cantorSet) :
    objPos (fun x y : cantorSet ↦ (y : ℝ) ≤ (x : ℝ)) O =
      O ∪ ⋃ x ∈ O, (Subtype.val : cantorSet → ℝ) ⁻¹' Set.Iio (x : ℝ) := by
  ext z
  simp only [mem_objPos_iff, mem_union, mem_iUnion, mem_preimage, mem_Iio, exists_prop]
  constructor
  · rintro ⟨x, hxO, hzx⟩
    rcases eq_or_lt_of_le hzx with heq | hlt
    · exact Or.inl (Subtype.ext heq.symm ▸ hxO)
    · exact Or.inr ⟨x, hxO, hlt⟩
  · rintro (hzO | ⟨x, hxO, hlt⟩)
    · exact ⟨z, hzO, le_rfl⟩
    · exact ⟨x, hxO, le_of_lt hlt⟩

private lemma exists_Ioo_subset_of_isOpen_cantorSet {O : Set cantorSet} (hO : IsOpen O)
    {z : cantorSet} (hz : z ∈ O) :
    ∃ a b : ℝ, a < (z : ℝ) ∧ (z : ℝ) < b ∧
      (Subtype.val : cantorSet → ℝ) ⁻¹' Set.Ioo a b ⊆ O := by
  rw [isOpen_induced_iff] at hO
  obtain ⟨U, hUopen, rfl⟩ := hO
  obtain ⟨a, b, hab, hsub⟩ :=
    (mem_nhds_iff_exists_Ioo_subset (a := (z : ℝ))).mp (hUopen.mem_nhds hz)
  exact ⟨a, b, hab.1, hab.2, fun _ hx ↦ hsub hx⟩

/-- The Cantor set topological context is a CTSCR. -/
theorem cantorTopContext_isCTSCR : cantorTopContext.IsCTSCR := by
  rw [TopContext.isCTSCR_iff, isRelContinuous_iff_isOpen, isRelContinuous_swap_iff_isOpen]
  refine ⟨fun (O : Set cantorSet) hO ↦ ⟨?_, ?_⟩, fun (O : Set cantorSet) hO ↦ ⟨?_, ?_⟩⟩
  · change IsOpen (propPos (fun x y : cantorSet ↦ (y : ℝ) ≤ (x : ℝ)) O)
    rw [cantorTopContext_propPos_eq]
    exact hO.union (isOpen_biUnion fun _ _ ↦ isOpen_Ioi.preimage continuous_subtype_val)
  · change IsOpen (propNec (fun x y : cantorSet ↦ (y : ℝ) ≤ (x : ℝ)) O)
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzO : z ∈ O := hz le_rfl
    obtain ⟨a, b, haz, hzb, hsub⟩ := exists_Ioo_subset_of_isOpen_cantorSet hO hzO
    refine Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨haz, hzb⟩) ?_
    intro x hx y hyx
    rcases le_or_gt (y : ℝ) (z : ℝ) with hyz | hzy
    · exact hz hyz
    · exact hsub ⟨lt_trans haz hzy, lt_of_le_of_lt hyx hx.2⟩
  · change IsOpen (objPos (fun x y : cantorSet ↦ (y : ℝ) ≤ (x : ℝ)) O)
    rw [cantorTopContext_objPos_eq]
    exact hO.union (isOpen_biUnion fun _ _ ↦ isOpen_Iio.preimage continuous_subtype_val)
  · change IsOpen (objNec (fun x y : cantorSet ↦ (y : ℝ) ≤ (x : ℝ)) O)
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hzO : z ∈ O := hz le_rfl
    obtain ⟨a, b, haz, hzb, hsub⟩ := exists_Ioo_subset_of_isOpen_cantorSet hO hzO
    refine Filter.mem_of_superset
      ((isOpen_Ioo.preimage continuous_subtype_val).mem_nhds ⟨haz, hzb⟩) ?_
    intro y hy x hyx
    rcases le_or_gt (z : ℝ) (x : ℝ) with hzx | hxz
    · exact hz hzx
    · exact hsub ⟨lt_of_lt_of_le hy.1 hyx, lt_trans hxz hzb⟩

private lemma exists_notMem_cantorSet_Ioo {g m : cantorSet} (hgm : (g : ℝ) < (m : ℝ)) :
    ∃ x ∈ Set.Ioo (g : ℝ) (m : ℝ), x ∉ cantorSet := by
  by_contra hall
  push Not at hall
  have hIcc : Set.Icc (g : ℝ) (m : ℝ) ⊆ cantorSet := by
    intro x ⟨hgx, hxm⟩
    rcases eq_or_lt_of_le hgx with rfl | hgx'
    · exact g.2
    · rcases eq_or_lt_of_le hxm with rfl | hxm'
      · exact m.2
      · exact hall x ⟨hgx', hxm'⟩
  have hne : g ≠ m := fun h ↦ ne_of_lt hgm (congrArg Subtype.val h)
  have _ : TotallySeparatedSpace cantorSet := isStoneSpace_cantorSet.2
  obtain ⟨U, hUcl, hgU, hmU⟩ := exists_isClopen_of_totally_separated hne
  obtain ⟨V₁, hV₁open, hV₁eq⟩ := isOpen_induced_iff.mp hUcl.isOpen
  obtain ⟨V₂, hV₂open, hV₂eq⟩ := isOpen_induced_iff.mp hUcl.compl.isOpen
  have hcover : Set.Icc (g : ℝ) (m : ℝ) ⊆ V₁ ∪ V₂ := by
    intro x hx
    have hxC : x ∈ cantorSet := hIcc hx
    by_cases hmem : (⟨x, hxC⟩ : cantorSet) ∈ U
    · exact Or.inl (by rw [← hV₁eq] at hmem; exact hmem)
    · have hmem' : (⟨x, hxC⟩ : cantorSet) ∈ Uᶜ := hmem
      rw [← hV₂eq] at hmem'
      exact Or.inr hmem'
  have hgV₁ : (g : ℝ) ∈ V₁ := by rw [← hV₁eq] at hgU; exact hgU
  have hmV₂ : (m : ℝ) ∈ V₂ := by
    have hmUc : m ∈ Uᶜ := hmU
    rw [← hV₂eq] at hmUc
    exact hmUc
  have hmeet : (Set.Icc (g : ℝ) (m : ℝ) ∩ (V₁ ∩ V₂)).Nonempty :=
    isPreconnected_Icc V₁ V₂ hV₁open hV₂open hcover
      ⟨(g : ℝ), ⟨le_rfl, le_of_lt hgm⟩, hgV₁⟩
      ⟨(m : ℝ), ⟨le_of_lt hgm, le_rfl⟩, hmV₂⟩
  obtain ⟨x, hxIcc, hxV₁, hxV₂⟩ := hmeet
  have hxU : (⟨x, hIcc hxIcc⟩ : cantorSet) ∈ U := by rw [← hV₁eq]; exact hxV₁
  have hxUc : (⟨x, hIcc hxIcc⟩ : cantorSet) ∈ Uᶜ := by rw [← hV₂eq]; exact hxV₂
  exact hxUc hxU

/-- The Cantor set topological context is a Stone context. -/
theorem cantorTopContext_isStoneContext : cantorTopContext.IsStoneContext := by
  refine ⟨cantorTopContext_isCTSCR, isStoneSpace_cantorSet, isStoneSpace_cantorSet,
    fun (g m : cantorSet) hsep ↦ ?_⟩
  by_contra hnot
  have hlt : (g : ℝ) < (m : ℝ) := lt_of_not_ge hnot
  obtain ⟨x, ⟨hgx, hxm⟩, hxnot⟩ := exists_notMem_cantorSet_Ioo hlt
  let O : Set cantorSet := (Subtype.val : cantorSet → ℝ) ⁻¹' Set.Ioi x
  have hO_eq_Ici : O = (Subtype.val : cantorSet → ℝ) ⁻¹' Set.Ici x := by
    ext y
    simp only [O, mem_preimage, mem_Ioi, mem_Ici]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle fun heq ↦ hxnot (heq ▸ y.2)⟩
  have hOcl : IsClopen O :=
    ⟨by rw [hO_eq_Ici]; exact isClosed_Ici.preimage continuous_subtype_val,
      isOpen_Ioi.preimage continuous_subtype_val⟩
  let c : ClopenOOSemiconcept cantorTopContext :=
    { toOOSemiconcept := ⟨propPos cantorTopContext.rel O, O, Or.inr rfl⟩
      isClopen_extent := cantorTopContext_isCTSCR.1.isClopen_propPos hOcl
      isClopen_intent := hOcl }
  have hg : g ∈ propPos cantorTopContext.rel O := hsep c hxm
  obtain ⟨y, hyO, hyg⟩ := hg
  exact not_lt_of_ge hyg (lt_trans hgx hyO)

/-- Bundled Stone context on the ternary Cantor set. -/
noncomputable def cantorStoneContext : StoneContext :=
  StoneContext.ofIsStoneContext cantorTopContext cantorTopContext_isStoneContext

end CantorStoneContext

/-! ### Categories `ScxtCat`, `FCDBACat`, and `PDBACat` -/

section Categories

universe u

/-- Objects of the category $\mathbf{Scxt}$ of Stone contexts. -/
structure ScxtCat.{v} where
  /-- The underlying bundled Stone context. -/
  carrier : StoneContext.{v, v}

namespace ScxtCat

/-- Construct an object of `ScxtCat` from a `StoneContext`. -/
def of (K : StoneContext.{u, u}) : ScxtCat.{u} := ⟨K⟩

/-- Category structure on `ScxtCat` with CTSCR-homeomorphisms as morphisms. -/
instance instCategory : Category.{u} ScxtCat.{u} where
  Hom K₁ K₂ := TopContextHomeo K₁.carrier.toTopContext K₂.carrier.toTopContext
  id K := TopContextHomeo.refl K.carrier.toTopContext
  comp f g := f.trans g
  id_comp _ := TopContextHomeo.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  comp_id _ := TopContextHomeo.ext (fun _ ↦ rfl) (fun _ ↦ rfl)
  assoc _ _ _ := TopContextHomeo.ext (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Identity morphisms in `ScxtCat` are identity CTSCR-homeomorphisms. -/
@[simp] theorem id_eq (K : ScxtCat.{u}) :
    𝟙 K = TopContextHomeo.refl K.carrier.toTopContext := rfl

/-- Composition in `ScxtCat` is composition of CTSCR-homeomorphisms. -/
@[simp] theorem comp_eq {K₁ K₂ K₃ : ScxtCat.{u}} (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃) :
    f ≫ g = f.trans g := rfl

/-- Extensionality for morphisms in `ScxtCat`. -/
@[ext] theorem hom_ext {K₁ K₂ : ScxtCat.{u}} {f₁ f₂ : K₁ ⟶ K₂}
    (h₁ : ∀ g, f₁.objHomeo g = f₂.objHomeo g)
    (h₂ : ∀ m, f₁.propHomeo m = f₂.propHomeo m) : f₁ = f₂ :=
  TopContextHomeo.ext h₁ h₂

/-- Promote a `TopContextHomeo` between Stone context carriers to an isomorphism in `ScxtCat`. -/
def mkIso {K₁ K₂ : ScxtCat.{u}}
    (f : TopContextHomeo K₁.carrier.toTopContext K₂.carrier.toTopContext) : K₁ ≅ K₂ where
  hom := f
  inv := f.symm
  hom_inv_id := TopContextHomeo.ext (fun g ↦ f.objHomeo.symm_apply_apply g)
    (fun m ↦ f.propHomeo.symm_apply_apply m)
  inv_hom_id := TopContextHomeo.ext (fun g ↦ f.objHomeo.apply_symm_apply g)
    (fun m ↦ f.propHomeo.apply_symm_apply m)

@[simp] theorem mkIso_hom {K₁ K₂ : ScxtCat.{u}}
    (f : TopContextHomeo K₁.carrier.toTopContext K₂.carrier.toTopContext) :
    (mkIso f).hom = f := rfl

@[simp] theorem mkIso_inv {K₁ K₂ : ScxtCat.{u}}
    (f : TopContextHomeo K₁.carrier.toTopContext K₂.carrier.toTopContext) :
    (mkIso f).inv = f.symm := rfl

end ScxtCat

/-- Objects of the category $\mathbf{FCDBA}$ of fully contextual double Boolean algebras. -/
structure FCDBACat.{v} where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- The double Boolean algebra structure on `carrier`. -/
  dba : DoubleBooleanAlgebra carrier
  /-- Full contextuality of `carrier`. -/
  fullyContextual : DoubleBooleanAlgebra.IsFullyContextual carrier

namespace FCDBACat

/-- Double Boolean algebra instance on the carrier of an `FCDBACat` object. -/
instance instDoubleBooleanAlgebra (A : FCDBACat.{u}) : DoubleBooleanAlgebra A.carrier := A.dba

/-- Full contextuality instance on the carrier of an `FCDBACat` object. -/
instance instIsFullyContextual (A : FCDBACat.{u}) :
    DoubleBooleanAlgebra.IsFullyContextual A.carrier := A.fullyContextual

/-- Construct an object of `FCDBACat` from a fully contextual double Boolean algebra. -/
def of (D : Type u) [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra.IsFullyContextual D] :
    FCDBACat.{u} := ⟨D, inferInstance, inferInstance⟩

/-- Category structure on `FCDBACat` with double Boolean algebra isomorphisms as morphisms. -/
instance instCategory : Category.{u} FCDBACat.{u} where
  Hom A B := DoubleBooleanIso A.carrier B.carrier
  id A := DoubleBooleanIso.refl A.carrier
  comp f g := f.trans g
  id_comp _ := DoubleBooleanIso.ext fun _ ↦ rfl
  comp_id _ := DoubleBooleanIso.ext fun _ ↦ rfl
  assoc _ _ _ := DoubleBooleanIso.ext fun _ ↦ rfl

/-- Identity morphisms in `FCDBACat` are identity double Boolean algebra isomorphisms. -/
@[simp] theorem id_eq (A : FCDBACat.{u}) : 𝟙 A = DoubleBooleanIso.refl A.carrier := rfl

/-- Composition in `FCDBACat` is composition of double Boolean algebra isomorphisms. -/
@[simp] theorem comp_eq {A B C : FCDBACat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    f ≫ g = f.trans g := rfl

/-- Extensionality for morphisms in `FCDBACat`. -/
@[ext] theorem hom_ext {A B : FCDBACat.{u}} {f₁ f₂ : A ⟶ B}
    (h : ∀ x : A.carrier,
      DoubleBooleanIso.toEquiv f₁ x = DoubleBooleanIso.toEquiv f₂ x) : f₁ = f₂ :=
  DoubleBooleanIso.ext h

/-- Promote a `DoubleBooleanIso` between carriers to an isomorphism in `FCDBACat`. -/
def mkIso {A B : FCDBACat.{u}} (f : DoubleBooleanIso A.carrier B.carrier) : A ≅ B where
  hom := f
  inv := f.symm
  hom_inv_id := DoubleBooleanIso.ext fun x ↦ f.symm_apply_apply x
  inv_hom_id := DoubleBooleanIso.ext fun y ↦ f.apply_symm_apply y

@[simp] theorem mkIso_hom {A B : FCDBACat.{u}} (f : DoubleBooleanIso A.carrier B.carrier) :
    (mkIso f).hom = f := rfl

@[simp] theorem mkIso_inv {A B : FCDBACat.{u}} (f : DoubleBooleanIso A.carrier B.carrier) :
    (mkIso f).inv = f.symm := rfl

end FCDBACat

/-- Objects of the category $\mathbf{PDBA}$ of pure double Boolean algebras. -/
structure PDBACat.{v} where
  /-- The underlying carrier type. -/
  carrier : Type v
  /-- The double Boolean algebra structure on `carrier`. -/
  dba : DoubleBooleanAlgebra carrier
  /-- Purity of `carrier`. -/
  pure : DoubleBooleanAlgebra.IsPure carrier

namespace PDBACat

/-- Double Boolean algebra instance on the carrier of a `PDBACat` object. -/
instance instDoubleBooleanAlgebra (A : PDBACat.{u}) : DoubleBooleanAlgebra A.carrier := A.dba

/-- Purity instance on the carrier of a `PDBACat` object. -/
instance instIsPure (A : PDBACat.{u}) : DoubleBooleanAlgebra.IsPure A.carrier := A.pure

/-- Construct an object of `PDBACat` from a pure double Boolean algebra. -/
def of (D : Type u) [DoubleBooleanAlgebra D] [DoubleBooleanAlgebra.IsPure D] :
    PDBACat.{u} := ⟨D, inferInstance, inferInstance⟩

/-- Category structure on `PDBACat` with double Boolean algebra isomorphisms as morphisms. -/
instance instCategory : Category.{u} PDBACat.{u} where
  Hom A B := DoubleBooleanIso A.carrier B.carrier
  id A := DoubleBooleanIso.refl A.carrier
  comp f g := f.trans g
  id_comp _ := DoubleBooleanIso.ext fun _ ↦ rfl
  comp_id _ := DoubleBooleanIso.ext fun _ ↦ rfl
  assoc _ _ _ := DoubleBooleanIso.ext fun _ ↦ rfl

/-- Identity morphisms in `PDBACat` are identity double Boolean algebra isomorphisms. -/
@[simp] theorem id_eq (A : PDBACat.{u}) : 𝟙 A = DoubleBooleanIso.refl A.carrier := rfl

/-- Composition in `PDBACat` is composition of double Boolean algebra isomorphisms. -/
@[simp] theorem comp_eq {A B C : PDBACat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    f ≫ g = f.trans g := rfl

/-- Extensionality for morphisms in `PDBACat`. -/
@[ext] theorem hom_ext {A B : PDBACat.{u}} {f₁ f₂ : A ⟶ B}
    (h : ∀ x : A.carrier,
      DoubleBooleanIso.toEquiv f₁ x = DoubleBooleanIso.toEquiv f₂ x) : f₁ = f₂ :=
  DoubleBooleanIso.ext h

/-- Promote a `DoubleBooleanIso` between carriers to an isomorphism in `PDBACat`. -/
def mkIso {A B : PDBACat.{u}} (f : DoubleBooleanIso A.carrier B.carrier) : A ≅ B where
  hom := f
  inv := f.symm
  hom_inv_id := DoubleBooleanIso.ext fun x ↦ f.symm_apply_apply x
  inv_hom_id := DoubleBooleanIso.ext fun y ↦ f.apply_symm_apply y

@[simp] theorem mkIso_hom {A B : PDBACat.{u}} (f : DoubleBooleanIso A.carrier B.carrier) :
    (mkIso f).hom = f := rfl

@[simp] theorem mkIso_inv {A B : PDBACat.{u}} (f : DoubleBooleanIso A.carrier B.carrier) :
    (mkIso f).inv = f.symm := rfl

end PDBACat

/-! ### The pure-subalgebra functor `pureFunctor : FCDBACat ⥤ PDBACat` -/

/-- Covariant functor $G : \mathbf{FCDBA} \to \mathbf{PDBA}$ sending each fully contextual double
Boolean algebra $\mathbf{D}$ to its pure subalgebra $\mathbf{D}_p$ and each dBa isomorphism to
its restriction on pure elements. -/
def pureFunctor : FCDBACat.{u} ⥤ PDBACat.{u} where
  obj A := ⟨DoubleBooleanAlgebra.PureSubalgebra A.carrier, inferInstance, inferInstance⟩
  map f := pureSubalgebraMap f
  map_id _ := DoubleBooleanIso.ext fun _ ↦ Subtype.ext rfl
  map_comp _ _ := DoubleBooleanIso.ext fun _ ↦ Subtype.ext rfl

@[simp] theorem pureFunctor_obj_carrier (A : FCDBACat.{u}) :
    (pureFunctor.obj A).carrier = DoubleBooleanAlgebra.PureSubalgebra A.carrier := rfl

@[simp] theorem pureFunctor_map {A B : FCDBACat.{u}} (f : A ⟶ B) :
    pureFunctor.map f = pureSubalgebraMap f := rfl

/-- The pure-subalgebra functor `pureFunctor` is faithful. -/
instance instPureFunctorFaithful : pureFunctor.{u}.Faithful where
  map_injective h := extendOfIsPure_unique h

/-- The pure-subalgebra functor `pureFunctor` is full. -/
instance instPureFunctorFull : pureFunctor.{u}.Full where
  map_surjective g := ⟨extendOfIsPure g, pureSubalgebraMap_extendOfIsPure g⟩

end Categories

/-! ### Evaluation maps $k_1, k_2$ into primary filters and primary ideals -/

section EvaluationMaps

/-- Underlying filter of clopen object-oriented semiconcepts whose extent omits $g$. -/
def evalFilter (K : CTSCR) (g : K.Obj) :
    DoubleBooleanAlgebra.Filter (ClopenOOSemiconcept K.toTopContext) where
  carrier := { c : ClopenOOSemiconcept K.toTopContext | g ∉ c.extent }
  nonempty' := ⟨(⊤ : ClopenOOSemiconcept K.toTopContext), by simp⟩
  inf_mem' := fun hx hy ↦ by
    simp only [mem_ofPred_eq, ClopenOOSemiconcept.inf_extent, mem_union, not_or]
    exact ⟨hx, hy⟩
  mem_of_dbaLE' := fun hxy hx hy ↦ hx (((ClopenOOSemiconcept.dbaLE_iff _ _).mp hxy).1 hy)

/-- Membership characterization for `evalFilter`. -/
@[simp, grind =] theorem mem_evalFilter (K : CTSCR) (g : K.Obj)
    (c : ClopenOOSemiconcept K.toTopContext) :
    c ∈ evalFilter K g ↔ g ∉ c.extent := Iff.rfl

/-- The evaluation primary filter $k_1(g) = \{(A, B) \in \mathfrak{S}^T(\mathbb{K}^T) \mid
g \notin A\}$ associated to an object $g$ of a CTSCR $\mathbb{K}^T$. -/
def evalPrimaryFilter (K : CTSCR) (g : K.Obj) :
    DoubleBooleanAlgebra.PrimaryFilter (ClopenOOSemiconcept K.toTopContext) where
  toFilter := evalFilter K g
  isPrimary :=
    @DoubleBooleanAlgebra.Filter.IsPrimary.mk _ _ (evalFilter K g)
      (DoubleBooleanAlgebra.Filter.isProper_of_notMem
        (x := (⊥ : ClopenOOSemiconcept K.toTopContext)) (by simp))
      (fun c ↦ by
        by_cases hg : g ∈ c.extent
        · exact Or.inr (by simp [hg])
        · exact Or.inl hg)

/-- Membership characterization for the evaluation primary filter $k_1(g)$. -/
@[simp, grind =] theorem mem_evalPrimaryFilter (K : CTSCR) (g : K.Obj)
    (c : ClopenOOSemiconcept K.toTopContext) :
    c ∈ evalPrimaryFilter K g ↔ g ∉ c.extent := Iff.rfl

/-- Preimage of a basic filter set $F_c$ under $k_1$ is the complement $c.\mathrm{extent}^c$. -/
@[simp] theorem preimage_evalPrimaryFilter_basicSet (K : CTSCR)
    (c : ClopenOOSemiconcept K.toTopContext) :
    evalPrimaryFilter K ⁻¹' DoubleBooleanAlgebra.PrimaryFilter.basicSet c = c.extentᶜ := by
  ext g
  simp [DoubleBooleanAlgebra.PrimaryFilter.mem_basicSet]

/-- Underlying ideal of clopen object-oriented semiconcepts whose intent contains $m$. -/
def evalIdeal (K : CTSCR) (m : K.PropCarrier) :
    DoubleBooleanAlgebra.Ideal (ClopenOOSemiconcept K.toTopContext) where
  carrier := { c : ClopenOOSemiconcept K.toTopContext | m ∈ c.intent }
  nonempty' := ⟨(⊥ : ClopenOOSemiconcept K.toTopContext), by simp⟩
  sup_mem' := fun hx hy ↦ ⟨hx, hy⟩
  mem_of_dbaLE' := fun hxy hy ↦ ((ClopenOOSemiconcept.dbaLE_iff _ _).mp hxy).2 hy

/-- Membership characterization for `evalIdeal`. -/
@[simp, grind =] theorem mem_evalIdeal (K : CTSCR) (m : K.PropCarrier)
    (c : ClopenOOSemiconcept K.toTopContext) :
    c ∈ evalIdeal K m ↔ m ∈ c.intent := Iff.rfl

/-- The evaluation primary ideal $k_2(m) = \{(A, B) \in \mathfrak{S}^T(\mathbb{K}^T) \mid
m \in B\}$ associated to a property $m$ of a CTSCR $\mathbb{K}^T$. -/
def evalPrimaryIdeal (K : CTSCR) (m : K.PropCarrier) :
    DoubleBooleanAlgebra.PrimaryIdeal (ClopenOOSemiconcept K.toTopContext) where
  toIdeal := evalIdeal K m
  isPrimary :=
    @DoubleBooleanAlgebra.Ideal.IsPrimary.mk _ _ (evalIdeal K m)
      (DoubleBooleanAlgebra.Ideal.isProper_of_notMem
        (x := (⊤ : ClopenOOSemiconcept K.toTopContext)) (by simp))
      (fun c ↦ by
        by_cases hm : m ∈ c.intent
        · exact Or.inl hm
        · exact Or.inr hm)

/-- Membership characterization for the evaluation primary ideal $k_2(m)$. -/
@[simp, grind =] theorem mem_evalPrimaryIdeal (K : CTSCR) (m : K.PropCarrier)
    (c : ClopenOOSemiconcept K.toTopContext) :
    c ∈ evalPrimaryIdeal K m ↔ m ∈ c.intent := Iff.rfl

/-- Preimage of a basic ideal set $I_c$ under $k_2$ is $c.\mathrm{intent}$. -/
@[simp] theorem preimage_evalPrimaryIdeal_basicSet (K : CTSCR)
    (c : ClopenOOSemiconcept K.toTopContext) :
    evalPrimaryIdeal K ⁻¹' DoubleBooleanAlgebra.PrimaryIdeal.basicSet c = c.intent := by
  ext m
  simp [DoubleBooleanAlgebra.PrimaryIdeal.mem_basicSet]

/-- In a Stone context $\mathbb{K}^T$, the evaluation pair $(k_1, k_2)$ preserves and reflects
the incidence relation with respect to $\nabla$:
$g \mathrel{R} m \iff k_1(g) \mathrel{\nabla} k_2(m)$. -/
theorem evalPrimaryFilter_complStandardRel_iff (K : StoneContext) (g : K.Obj)
    (m : K.PropCarrier) :
    K.rel g m ↔
      DoubleBooleanAlgebra.complStandardRel (evalPrimaryFilter K.toCTSCR g)
        (evalPrimaryIdeal K.toCTSCR m) := by
  rw [DoubleBooleanAlgebra.complStandardRel_def, Set.disjoint_left]
  constructor
  · intro hgm c hcg hcm
    have hcg' : g ∉ c.extent := (mem_evalPrimaryFilter K.toCTSCR g c).mp hcg
    have hcm' : m ∈ c.intent := (mem_evalPrimaryIdeal K.toCTSCR m c).mp hcm
    have hpos : g ∈ propPos K.rel c.intent := ⟨m, hcm', hgm⟩
    have heq : propPos K.rel (objNec K.rel c.extent) = propPos K.rel c.intent :=
      c.toOOSemiconcept.toProtoconcept.propPos_objNec_extent
    rw [← heq] at hpos
    exact hcg' (propPos_objNec_subset K.rel c.extent hpos)
  · intro hdisj
    refine K.rel_of_clopenOOSemiconcept g m fun c hcm ↦ ?_
    by_contra hcg
    exact hdisj ((mem_evalPrimaryFilter K.toCTSCR g c).mpr hcg)
      ((mem_evalPrimaryIdeal K.toCTSCR m c).mpr hcm)

/-- In a Stone context $\mathbb{K}^T$, the evaluation map $k_1$ on objects is injective. -/
theorem evalPrimaryFilter_injective (K : StoneContext) :
    Function.Injective (evalPrimaryFilter K.toCTSCR) := by
  intro g₁ g₂ h
  by_contra hne
  have _ : TotallySeparatedSpace K.Obj := K.totallySeparatedObj
  obtain ⟨A, hAcl, hg₁A, hg₂A⟩ := exists_isClopen_of_totally_separated hne
  let c : ClopenOOSemiconcept K.toTopContext :=
    { toOOSemiconcept := ⟨A, objNec K.rel A, Or.inl rfl⟩
      isClopen_extent := hAcl
      isClopen_intent := K.toCTSCR.isClopen_objNec hAcl }
  have hmem : c ∈ evalPrimaryFilter K.toCTSCR g₁ ↔ c ∈ evalPrimaryFilter K.toCTSCR g₂ := by
    rw [h]
  simp only [mem_evalPrimaryFilter] at hmem
  exact hmem.mpr hg₂A hg₁A

/-- In a Stone context $\mathbb{K}^T$, the evaluation map $k_2$ on properties is injective. -/
theorem evalPrimaryIdeal_injective (K : StoneContext) :
    Function.Injective (evalPrimaryIdeal K.toCTSCR) := by
  intro m₁ m₂ h
  by_contra hne
  have _ : TotallySeparatedSpace K.PropCarrier := K.totallySeparatedProp
  obtain ⟨B, hBcl, hm₁B, hm₂B⟩ := exists_isClopen_of_totally_separated hne
  let c : ClopenOOSemiconcept K.toTopContext :=
    { toOOSemiconcept := ⟨propPos K.rel B, B, Or.inr rfl⟩
      isClopen_extent := K.toCTSCR.isClopen_propPos hBcl
      isClopen_intent := hBcl }
  have hmem : c ∈ evalPrimaryIdeal K.toCTSCR m₁ ↔ c ∈ evalPrimaryIdeal K.toCTSCR m₂ := by
    rw [h]
  simp only [mem_evalPrimaryIdeal] at hmem
  exact hm₂B (hmem.mp hm₁B)

end EvaluationMaps

/-! ### Injectivity of the pullback isomorphism on clopen semiconcepts -/

section PullbackInjectivity

/-- Two CTSCR-homeomorphisms between Stone contexts coincide if they induce the same pullback
isomorphism on clopen object-oriented semiconcepts. -/
theorem pullbackSemiIso_injective {K₁ K₂ : StoneContext}
    {f₁ f₂ : TopContextHomeo K₁.toTopContext K₂.toTopContext}
    (h : pullbackSemiIso (K₁ := K₁.toCTSCR) (K₂ := K₂.toCTSCR) f₁ =
      pullbackSemiIso (K₁ := K₁.toCTSCR) (K₂ := K₂.toCTSCR) f₂) : f₁ = f₂ := by
  apply TopContextHomeo.ext
  · intro g
    by_contra hne
    have _ : TotallySeparatedSpace K₂.Obj := K₂.totallySeparatedObj
    obtain ⟨A, hAcl, h1A, h2A⟩ := exists_isClopen_of_totally_separated hne
    let c : ClopenOOSemiconcept K₂.toTopContext :=
      { toOOSemiconcept := ⟨A, objNec K₂.rel A, Or.inl rfl⟩
        isClopen_extent := hAcl
        isClopen_intent := K₂.toCTSCR.isClopen_objNec hAcl }
    have hext := congrArg (fun e ↦ (e c).extent) h
    simp only [pullbackSemiIso_extent] at hext
    change f₁.objHomeo ⁻¹' A = f₂.objHomeo ⁻¹' A at hext
    have hg1 : g ∈ f₁.objHomeo ⁻¹' A := h1A
    rw [hext] at hg1
    exact h2A hg1
  · intro m
    by_contra hne
    have _ : TotallySeparatedSpace K₂.PropCarrier := K₂.totallySeparatedProp
    obtain ⟨B, hBcl, h1B, h2B⟩ := exists_isClopen_of_totally_separated hne
    let c : ClopenOOSemiconcept K₂.toTopContext :=
      { toOOSemiconcept := ⟨propPos K₂.rel B, B, Or.inr rfl⟩
        isClopen_extent := K₂.toCTSCR.isClopen_propPos hBcl
        isClopen_intent := hBcl }
    have hint := congrArg (fun e ↦ (e c).intent) h
    simp only [pullbackSemiIso_intent] at hint
    change f₁.propHomeo ⁻¹' B = f₂.propHomeo ⁻¹' B at hint
    have hm1 : m ∈ f₁.propHomeo ⁻¹' B := h1B
    rw [hint] at hm1
    exact h2B hm1

end PullbackInjectivity

end Papers.arxiv_2103_11387
