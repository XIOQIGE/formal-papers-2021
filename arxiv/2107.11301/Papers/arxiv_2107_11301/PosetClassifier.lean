module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eduardo Ochs, "Each closure operator induces
a topology and vice-versa ("version for children")", arXiv:2107.11301v1,
https://arxiv.org/abs/2107.11301. Original paper copyright (c) 2021 Eduardo Ochs, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2107_11301.PosetTopos

/-!
# Poset Subobject Classifier $\Omega$, Truth $1_\top$, $\mathsf{CST}$, $\chi_f$, and Inclusions

This module formalizes Subsections 4.3–4.5 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`), together with the canonical inclusion structure on
`SubsetPresheaf.{u} Dᵒᵈ` matching `posetClassifier D`:

1. **Classifier $\Omega$ and truth $1_\top \hookrightarrow \Omega$ (Sections 4.3–4.4)**:
   constructs `posetClassifier D`, `posetTruthSubfunctor D`, and `posetTruthIsTerminal D`.
2. **Subterminal canonicalization $\mathsf{CST}$ and classifying map $\chi_f$ (Section 4.5)**:
   defines `cstLowerSet`, `cstSubfunctor`, `cstIso`, Ochs's formula `posetChi` /
   `posetChiNatTrans` via $\mathsf{CST}(A \cap {\downarrow}(b \in B(u)))$, and proves the pullback
   and uniqueness properties yielding `posetSubobjectClassifier D`.
3. **Poset-classifier `InclusionStructure` on `SubsetPresheaf.{u} Dᵒᵈ`**:
   packages `posetSubsetPresheafClassifier D` (with `Ω = ⟨posetClassifier D, ⊤⟩` and
   `Ω₀ = ⟨posetClassifier D, posetTruthSubfunctor D⟩`),
   `posetSubsetPresheafInclusionStructure D`, `SubsetObj`–`Subfunctor`–`LowerSet` order
   isomorphisms, and exact characteristic-map evaluation on subterminal subsets.

## Main declarations

- `Papers.arxiv_2107_11301.posetClassifier`,
  `Papers.arxiv_2107_11301.posetTruthSubfunctor`,
  `Papers.arxiv_2107_11301.posetTruthIsTerminal`,
  `Papers.arxiv_2107_11301.cstLowerSet`,
  `Papers.arxiv_2107_11301.cstSubfunctor`,
  `Papers.arxiv_2107_11301.cstIso`,
  `Papers.arxiv_2107_11301.posetChi`,
  `Papers.arxiv_2107_11301.posetChiNatTrans`,
  `Papers.arxiv_2107_11301.posetSubobjectClassifier`
- `Papers.arxiv_2107_11301.posetSubsetPresheafClassifier`,
  `Papers.arxiv_2107_11301.posetSubsetPresheafInclusionStructure`,
  `Papers.arxiv_2107_11301.posetTerminalSubsetObj`,
  `Papers.arxiv_2107_11301.posetTerminalSubsetOrderIsoLowerSet`,
  `Papers.arxiv_2107_11301.posetDownsetSubset`

## Source correspondence

- `2020clops-and-tops.tex` (`arXiv:2107.11301v1`):
  - §4.3–§4.5 (`\label{SetD-classifier}`, `\label{SetD-true}`, `\label{SetD-chi}`,
    lines 2950–3403): `posetClassifier`, `posetTruthSubfunctor`, `cstSubfunctor`, `cstIso`,
    `posetChi`, `posetChiNatTrans`, `posetSubobjectClassifier`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory ConcreteCategory Limits Opposite

universe w u

/-! ### 1. Explicit Classifier $\Omega$ and Truth Subfunctor $1_\top \hookrightarrow \Omega$ -/

section ClassifierAndTruth

variable (D : Type u) [Preorder D]

/-- Explicit subobject classifier functor $\Omega : \mathbf{D} \to \mathbf{Set}$ (`Dᵒᵈ ⥤ Type u`),
sending `u : D` to `Set.Iic (LowerSet.Iic u)` and `u → v` (`v ≤ u`) to
`S ↦ ⟨S.1 ⊓ LowerSet.Iic v, inf_le_right⟩` ($\mathcal{S} \mapsto \mathcal{S} \cap
{\downarrow}v$). -/
@[implicit_reducible]
def posetClassifier : Dᵒᵈ ⥤ Type u where
  obj U := Set.Iic (LowerSet.Iic (OrderDual.ofDual U))
  map {U V} _ := ↾fun (S : Set.Iic (LowerSet.Iic (OrderDual.ofDual U))) ↦
    ⟨S.1 ⊓ LowerSet.Iic (OrderDual.ofDual V), Set.mem_Iic.mpr inf_le_right⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun S ↦ Subtype.ext (inf_eq_left.mpr S.2)
  map_comp {U V W} _ g := ConcreteCategory.hom_ext _ _ fun S ↦ Subtype.ext <| by
    have hVW : LowerSet.Iic (OrderDual.ofDual V) ⊓ LowerSet.Iic (OrderDual.ofDual W) =
        LowerSet.Iic (OrderDual.ofDual W) := inf_eq_right.mpr fun _ hx ↦ hx.trans (leOfHom g)
    dsimp; rw [inf_assoc, hVW]

/-- Complete lattice structure on each classifier fiber `(posetClassifier D).obj U`. -/
instance instCompleteLatticePosetClassifierObj (U : Dᵒᵈ) :
    CompleteLattice ((posetClassifier D).obj U) :=
  inferInstanceAs (CompleteLattice (Set.Iic (LowerSet.Iic (OrderDual.ofDual U))))

theorem posetClassifier_obj (u : D) :
    (posetClassifier D).obj (OrderDual.toDual u) = Set.Iic (LowerSet.Iic u) := rfl

@[simp, grind =]
theorem posetClassifier_map_apply {u v : D} (f : OrderDual.toDual u ⟶ OrderDual.toDual v)
    (S : Set.Iic (LowerSet.Iic u)) :
    (posetClassifier D).map f S = ⟨S.1 ⊓ LowerSet.Iic v, Set.mem_Iic.mpr inf_le_right⟩ := rfl

@[simp]
theorem coe_posetClassifier_map_apply {u v : D} (f : OrderDual.toDual u ⟶ OrderDual.toDual v)
    (S : Set.Iic (LowerSet.Iic u)) :
    ((posetClassifier D).map f S).1 = S.1 ⊓ LowerSet.Iic v := rfl

/-- Canonical order isomorphism `(posetClassifier D).obj (toDual u) ≃o LowerSet (Set.Iic u)`. -/
def posetClassifierObjOrderIsoLowerSetIic (u : D) :
    (posetClassifier D).obj (OrderDual.toDual u) ≃o LowerSet (Set.Iic u) :=
  lowerSetIicOrderIsoLowerSetIic u

theorem posetClassifierObjOrderIsoLowerSetIic_def (u : D) :
    posetClassifierObjOrderIsoLowerSetIic D u = lowerSetIicOrderIsoLowerSetIic u := rfl

/-- Canonical order isomorphism `(posetClassifier D).obj (toDual u) ≃o Sieve u`. -/
def posetClassifierObjOrderIsoSieve (u : D) :
    (posetClassifier D).obj (OrderDual.toDual u) ≃o Sieve u :=
  (PosetSieve.orderIsoIicLowerSet u).symm

theorem posetClassifierObjOrderIsoSieve_def (u : D) :
    posetClassifierObjOrderIsoSieve D u = (PosetSieve.orderIsoIicLowerSet u).symm := rfl

/-- Restriction in `posetClassifier D` intertwines `PosetSieve.orderIsoIicLowerSet` with pullback.
-/
theorem posetClassifier_map_orderIsoIicLowerSet {u v : D} (hvu : v ≤ u) (S : Sieve u) :
    (posetClassifier D).map (homOfLE hvu : OrderDual.toDual u ⟶ OrderDual.toDual v)
      (PosetSieve.orderIsoIicLowerSet u S) =
        PosetSieve.orderIsoIicLowerSet v (S.pullback (homOfLE hvu)) :=
  Subtype.ext (PosetSieve.toLowerSet_pullback hvu S).symm

/-- Truth subfunctor $1_\top \subseteq \Omega$ with fiber `{↓u} ⊆ Ω(u)` at each `u : D`. -/
def posetTruthSubfunctor : Subfunctor (posetClassifier D) where
  obj U := { S : Set.Iic (LowerSet.Iic (OrderDual.ofDual U)) |
    S.1 = LowerSet.Iic (OrderDual.ofDual U) }
  map {U V} f S hS := by
    change S.1 ⊓ LowerSet.Iic (OrderDual.ofDual V) = LowerSet.Iic (OrderDual.ofDual V)
    rw [hS, inf_eq_right]; exact fun _ hx ↦ hx.trans (leOfHom f)

theorem posetTruthSubfunctor_def (u : D) :
    (posetTruthSubfunctor D).obj (OrderDual.toDual u) =
      { S : Set.Iic (LowerSet.Iic u) | S.1 = LowerSet.Iic u } := rfl

@[simp, grind =]
theorem mem_posetTruthSubfunctor_iff {u : D} {S : Set.Iic (LowerSet.Iic u)} :
    S ∈ (posetTruthSubfunctor D).obj (OrderDual.toDual u) ↔ S.1 = LowerSet.Iic u := Iff.rfl

/-- Equivalent characterization of membership in `posetTruthSubfunctor D`: `S ∈ 1_⊤(u)` iff
`S = ⊤`. -/
theorem mem_posetTruthSubfunctor_iff_eq_top {u : D} {S : Set.Iic (LowerSet.Iic u)} :
    S ∈ (posetTruthSubfunctor D).obj (OrderDual.toDual u) ↔ S = ⊤ :=
  ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- Canonical section ${\downarrow}u \in 1_\top(u)$ of `(posetTruthSubfunctor D).toFunctor`. -/
def posetTruthSection (u : D) : (posetTruthSubfunctor D).toFunctor.obj (OrderDual.toDual u) :=
  ⟨⟨LowerSet.Iic u, Set.mem_Iic.mpr le_rfl⟩, rfl⟩

@[simp, grind =]
theorem coe_posetTruthSection (u : D) :
    (posetTruthSection D u).1 = ⟨LowerSet.Iic u, Set.mem_Iic.mpr le_rfl⟩ := rfl

/-- Every fiber of `(posetTruthSubfunctor D).toFunctor` has unique inhabitant
`posetTruthSection`. -/
instance instUniquePosetTruthSubfunctorObj (U : Dᵒᵈ) :
    Unique ((posetTruthSubfunctor D).toFunctor.obj U) where
  default := posetTruthSection D (OrderDual.ofDual U)
  uniq x := Subtype.ext (Subtype.ext x.2)

/-- `(posetTruthSubfunctor D).toFunctor` ($1_\top$) is a terminal object of `Dᵒᵈ ⥤ Type u`. -/
def posetTruthIsTerminal : IsTerminal (posetTruthSubfunctor D).toFunctor :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun _ ↦ ↾fun _ ↦ default
               naturality := fun _ _ _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
                 Subsingleton.elim _ _ })
    fun _ _ ↦ by ext; exact Subsingleton.elim _ _

/-- Inclusion property `IncSC` for `(posetTruthSubfunctor D).ι : 1_⊤ ⟶ Ω`. -/
theorem posetTruthSubfunctor_ι_app (U : Dᵒᵈ) (x : (posetTruthSubfunctor D).toFunctor.obj U) :
    (posetTruthSubfunctor D).ι.app U x = x.1 := rfl

/-- Evaluating `(posetTruthSubfunctor D).ι` on any element of `1_⊤(u)` yields `LowerSet.Iic u`. -/
theorem coe_posetTruthSubfunctor_ι_app (u : D)
    (x : (posetTruthSubfunctor D).toFunctor.obj (OrderDual.toDual u)) :
    ((posetTruthSubfunctor D).ι.app (OrderDual.toDual u) x).1 = LowerSet.Iic u := x.2

end ClassifierAndTruth

/-! ### 2. Subterminal Canonicalization $\mathsf{CST}$, Classifying Map $\chi_f$, and Classifier -/

section ClassifyingMap

variable {D : Type u} [Preorder D]

/-- Lower set underlying $\mathsf{CST}(C)$ for `C : Dᵒᵈ ⥤ Type w`, consisting of all `u : D` with
`Nonempty (C.obj (OrderDual.toDual u))`. -/
def cstLowerSet (C : Dᵒᵈ ⥤ Type w) : LowerSet D where
  carrier := { u : D | Nonempty (C.obj (OrderDual.toDual u)) }
  lower' _ _ hvu := fun ⟨x⟩ ↦ ⟨C.map (homOfLE hvu) x⟩

theorem cstLowerSet_def (C : Dᵒᵈ ⥤ Type w) :
    cstLowerSet C = ⟨{ u : D | Nonempty (C.obj (OrderDual.toDual u)) },
      fun _ _ hvu ⟨x⟩ ↦ ⟨C.map (homOfLE hvu) x⟩⟩ := rfl

@[simp, grind =]
theorem mem_cstLowerSet_iff {C : Dᵒᵈ ⥤ Type w} {u : D} :
    u ∈ cstLowerSet C ↔ Nonempty (C.obj (OrderDual.toDual u)) := Iff.rfl

/-- Canonicalized subfunctor $\mathsf{CST}(C) \subseteq 1_{\mathbf{E}}$ associated to
`C : Dᵒᵈ ⥤ Type w`. -/
def cstSubfunctor (C : Dᵒᵈ ⥤ Type w) : Subfunctor (posetTerminal.{w} D) :=
  (subfunctorPosetTerminalOrderIsoLowerSet.{w} D).symm (cstLowerSet C)

theorem cstSubfunctor_def (C : Dᵒᵈ ⥤ Type w) :
    cstSubfunctor C = (subfunctorPosetTerminalOrderIsoLowerSet.{w} D).symm (cstLowerSet C) := rfl

@[simp, grind =]
theorem mem_cstSubfunctor_iff {C : Dᵒᵈ ⥤ Type w} {u : D} {x : PUnit.{w + 1}} :
    x ∈ (cstSubfunctor C).obj (OrderDual.toDual u) ↔ Nonempty (C.obj (OrderDual.toDual u)) :=
  Iff.rfl

@[simp]
theorem subfunctorPosetTerminalOrderIsoLowerSet_cstSubfunctor (C : Dᵒᵈ ⥤ Type w) :
    subfunctorPosetTerminalOrderIsoLowerSet.{w} D (cstSubfunctor C) = cstLowerSet C :=
  (subfunctorPosetTerminalOrderIsoLowerSet.{w} D).apply_symm_apply (cstLowerSet C)

/-- `cstSubfunctor C` equals `Subfunctor.range (toPosetTerminal C)`. -/
theorem cstSubfunctor_eq_range_toPosetTerminal (C : Dᵒᵈ ⥤ Type w) :
    cstSubfunctor C = Subfunctor.range (toPosetTerminal C) := by
  ext U ⟨⟩
  change OrderDual.ofDual U ∈ cstLowerSet C ↔ ∃ x : C.obj U, PUnit.unit = PUnit.unit
  simp [mem_cstLowerSet_iff]

/-- Whenever `!_C : C ⟶ posetTerminal D` is `Mono`, `C` is canonically isomorphic to
`(cstSubfunctor C).toFunctor` over `posetTerminal D`. -/
noncomputable def cstIso (C : Dᵒᵈ ⥤ Type w) [Mono (toPosetTerminal C)] :
    C ≅ (cstSubfunctor C).toFunctor :=
  (asIso (Subfunctor.toRange (toPosetTerminal C))).trans
    (eqToIso (congrArg Subfunctor.toFunctor (cstSubfunctor_eq_range_toPosetTerminal C).symm))

/-- `cstIso C` commutes with the canonical morphisms into `posetTerminal D`. -/
@[reassoc (attr := simp)]
theorem cstIso_hom_ι (C : Dᵒᵈ ⥤ Type w) [Mono (toPosetTerminal C)] :
    (cstIso C).hom ≫ (cstSubfunctor C).ι = toPosetTerminal C := by
  ext; exact PUnit.ext _ _

/-- Canonicalizing `(elemDownSubfunctor B u b).toFunctor` recovers `LowerSet.Iic u`. -/
@[simp]
theorem cstLowerSet_elemDownSubfunctor (B : Dᵒᵈ ⥤ Type w) (u : D)
    (b : B.obj (OrderDual.toDual u)) :
    cstLowerSet (elemDownSubfunctor B u b).toFunctor = LowerSet.Iic u :=
  SetLike.ext fun v ↦ by
    rw [mem_cstLowerSet_iff, Subfunctor.toFunctor_obj, Set.nonempty_coe_sort, Set.nonempty_def,
      LowerSet.mem_Iic_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ (mem_elemDownSubfunctor_iff.mp hx).1,
      fun hv ↦ ⟨B.map (homOfLE hv : OrderDual.toDual u ⟶ OrderDual.toDual v) b,
        mem_elemDownSubfunctor_iff.mpr ⟨hv, rfl⟩⟩⟩

/-- `cstLowerSet (A ⊓ elemDownSubfunctor B u b).toFunctor` is contained in `LowerSet.Iic u`. -/
theorem cstLowerSet_inf_elemDownSubfunctor_le_Iic {B : Dᵒᵈ ⥤ Type w} (A : Subfunctor B) (u : D)
    (b : B.obj (OrderDual.toDual u)) :
    cstLowerSet (A ⊓ elemDownSubfunctor B u b).toFunctor ≤ LowerSet.Iic u := by
  intro v hv
  obtain ⟨x, _, hv', _⟩ := Set.nonempty_coe_sort.mp (mem_cstLowerSet_iff.mp hv)
  exact hv'

/-- Ochs's classifying map formula
$(\chi_A)_u(b) = \mathsf{CST}(A \cap {\downarrow}(b \in B(u))) \in \Omega(u)$. -/
def posetChi {B : Dᵒᵈ ⥤ Type w} (A : Subfunctor B) (u : D)
    (b : B.obj (OrderDual.toDual u)) : Set.Iic (LowerSet.Iic u) :=
  ⟨cstLowerSet (A ⊓ elemDownSubfunctor B u b).toFunctor,
    Set.mem_Iic.mpr (cstLowerSet_inf_elemDownSubfunctor_le_Iic A u b)⟩

theorem posetChi_def {B : Dᵒᵈ ⥤ Type w} (A : Subfunctor B) (u : D)
    (b : B.obj (OrderDual.toDual u)) :
    posetChi A u b = ⟨cstLowerSet (A ⊓ elemDownSubfunctor B u b).toFunctor,
      Set.mem_Iic.mpr (cstLowerSet_inf_elemDownSubfunctor_le_Iic A u b)⟩ := rfl

/-- Underlying lower set of `posetChi A u b` expressed via `cstSubfunctor`. -/
theorem coe_posetChi_eq_cstSubfunctor {B : Dᵒᵈ ⥤ Type w} (A : Subfunctor B) (u : D)
    (b : B.obj (OrderDual.toDual u)) :
    (posetChi A u b).1 = subfunctorPosetTerminalOrderIsoLowerSet.{w} D
      (cstSubfunctor (A ⊓ elemDownSubfunctor B u b).toFunctor) := rfl

/-- Explicit membership in `(posetChi A u b).1`: `v ∈ (posetChi A u b).1` iff there is `hv : v ≤ u`
with `B.map (homOfLE hv) b ∈ A.obj (OrderDual.toDual v)`. -/
@[simp, grind =]
theorem mem_posetChi_iff {B : Dᵒᵈ ⥤ Type w} {A : Subfunctor B} {u v : D}
    {b : B.obj (OrderDual.toDual u)} :
    v ∈ (posetChi A u b).1 ↔
      ∃ hv : v ≤ u,
        B.map (homOfLE hv : OrderDual.toDual u ⟶ OrderDual.toDual v) b ∈
          A.obj (OrderDual.toDual v) := by
  change Nonempty ((A ⊓ elemDownSubfunctor B u b).toFunctor.obj (OrderDual.toDual v)) ↔ _
  rw [Subfunctor.toFunctor_obj, Set.nonempty_coe_sort, Set.nonempty_def]
  simp only [Subfunctor.min_obj, Set.mem_inter_iff, mem_elemDownSubfunctor_iff]
  exact ⟨fun ⟨_, hxA, hv, hmap⟩ ↦ ⟨hv, hmap ▸ hxA⟩, fun ⟨hv, hbA⟩ ↦ ⟨_, hbA, hv, rfl⟩⟩

/-- Naturality of `posetChi A` with respect to restriction maps `f` of `B`. -/
theorem posetChi_map {B : Dᵒᵈ ⥤ Type w} (A : Subfunctor B) {u v : D}
    (f : OrderDual.toDual u ⟶ OrderDual.toDual v) (b : B.obj (OrderDual.toDual u)) :
    posetChi A v (B.map f b) = (posetClassifier D).map f (posetChi A u b) := by
  have hf : v ≤ u := leOfHom f
  refine Subtype.ext (SetLike.ext fun w ↦ ?_)
  rw [mem_posetChi_iff, coe_posetClassifier_map_apply, LowerSet.mem_inf_iff, mem_posetChi_iff,
    LowerSet.mem_Iic_iff]
  refine ⟨fun ⟨hwv, hmem⟩ ↦ ⟨⟨hwv.trans hf, ?_⟩, hwv⟩, fun ⟨⟨hwu, hmem⟩, hwv⟩ ↦ ⟨hwv, ?_⟩⟩
  · have hcomp : (homOfLE (hwv.trans hf) : OrderDual.toDual u ⟶ OrderDual.toDual w) =
        f ≫ (homOfLE hwv : OrderDual.toDual v ⟶ OrderDual.toDual w) := Subsingleton.elim _ _
    rwa [hcomp, Functor.map_comp, ConcreteCategory.comp_apply]
  · have hcomp : f ≫ (homOfLE hwv : OrderDual.toDual v ⟶ OrderDual.toDual w) =
        (homOfLE hwu : OrderDual.toDual u ⟶ OrderDual.toDual w) := Subsingleton.elim _ _
    rwa [← ConcreteCategory.comp_apply, ← Functor.map_comp, hcomp]

/-- Pullback recovery formula: `b ∈ A.obj (OrderDual.toDual u)` iff
`(posetChi A u b).1 = LowerSet.Iic u`. -/
theorem mem_obj_iff_posetChi_eq_Iic {B : Dᵒᵈ ⥤ Type w} (A : Subfunctor B) (u : D)
    (b : B.obj (OrderDual.toDual u)) :
    b ∈ A.obj (OrderDual.toDual u) ↔ (posetChi A u b).1 = LowerSet.Iic u := by
  refine ⟨fun hb ↦ le_antisymm (posetChi A u b).2 ?_, fun h ↦ ?_⟩
  · rw [LowerSet.Iic_le, mem_posetChi_iff]
    refine ⟨le_rfl, ?_⟩
    rw [Subsingleton.elim (homOfLE (le_rfl : u ≤ u) : OrderDual.toDual u ⟶ OrderDual.toDual u)
      (𝟙 _)]
    simpa
  · obtain ⟨hu', hmem⟩ := mem_posetChi_iff.mp (h.symm ▸ LowerSet.mem_Iic_iff.mpr le_rfl)
    rw [Subsingleton.elim (homOfLE hu' : OrderDual.toDual u ⟶ OrderDual.toDual u) (𝟙 _)] at hmem
    simpa using hmem

/-- Natural transformation $\chi_A : B \longrightarrow \Omega$ (`B ⟶ posetClassifier D`)
classifying `A : Subfunctor B`. -/
def posetChiNatTrans {B : Dᵒᵈ ⥤ Type u} (A : Subfunctor B) : B ⟶ posetClassifier D where
  app U := ↾fun b ↦ posetChi A (OrderDual.ofDual U) b
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun b ↦ posetChi_map A f b

@[simp, grind =]
theorem posetChiNatTrans_app_apply {B : Dᵒᵈ ⥤ Type u} (A : Subfunctor B) (u : D)
    (b : B.obj (OrderDual.toDual u)) :
    (posetChiNatTrans A).app (OrderDual.toDual u) b = posetChi A u b := rfl

/-- Preimage of `posetTruthSubfunctor D` along `posetChiNatTrans A` recovers `A`. -/
@[simp]
theorem preimage_posetTruthSubfunctor_posetChiNatTrans {B : Dᵒᵈ ⥤ Type u} (A : Subfunctor B) :
    (posetTruthSubfunctor D).preimage (posetChiNatTrans A) = A := by
  ext U b; exact (mem_obj_iff_posetChi_eq_Iic A (OrderDual.ofDual U) b).symm

/-- Subterminal evaluation of `posetChi`: if `R ≤ S` in `Subfunctor (posetTerminal D)` and `S`
corresponds to `LowerSet.Iic u`, then classifying `R` inside `S.toFunctor` at `u` returns `R`. -/
theorem posetChi_preimage_subterminal {R S : Subfunctor (posetTerminal.{w} D)} (hRS : R ≤ S)
    {u : D} (hS : subfunctorPosetTerminalOrderIsoLowerSet.{w} D S = LowerSet.Iic u)
    (x : S.toFunctor.obj (OrderDual.toDual u)) :
    (posetChi (R.preimage S.ι) u x).1 = subfunctorPosetTerminalOrderIsoLowerSet.{w} D R := by
  have hRle : subfunctorPosetTerminalOrderIsoLowerSet.{w} D R ≤ LowerSet.Iic u :=
    hS ▸ (subfunctorPosetTerminalOrderIsoLowerSet.{w} D).monotone hRS
  refine SetLike.ext fun v ↦ ?_
  rw [mem_posetChi_iff, mem_subfunctorPosetTerminalOrderIsoLowerSet_iff]
  refine ⟨fun ⟨_, hvR⟩ ↦ ?_, fun hvR ↦ ⟨hRle hvR, ?_⟩⟩ <;> (rcases x with ⟨⟨⟩, _⟩; exact hvR)

variable (D) in
/-- Every monomorphism `m : U ⟶ X` in `Dᵒᵈ ⥤ Type u` fits into a pullback square with
`posetChiNatTrans (Subfunctor.range m)` and `(posetTruthSubfunctor D).ι`. -/
theorem isPullback_posetChiNatTrans_range {U X : Dᵒᵈ ⥤ Type u} (m : U ⟶ X) [Mono m] :
    IsPullback m ((posetTruthIsTerminal D).from U)
      (posetChiNatTrans (Subfunctor.range m)) (posetTruthSubfunctor D).ι where
  w := NatTrans.ext <| funext fun V ↦ ConcreteCategory.hom_ext _ _ fun y ↦ Subtype.ext <| by
    change (posetChi (Subfunctor.range m) (OrderDual.ofDual V) (m.app V y)).1 =
      (((posetTruthIsTerminal D).from U).app V y).1.1
    rw [(((posetTruthIsTerminal D).from U).app V y).2]
    exact (mem_obj_iff_posetChi_eq_Iic (Subfunctor.range m) (OrderDual.ofDual V) (m.app V y)).mp
      ⟨y, rfl⟩
  isLimit' :=
    have hfac : inv (Subfunctor.toRange m) ≫ m = (Subfunctor.range m).ι :=
      IsIso.inv_hom_id_assoc (Subfunctor.toRange m) (Subfunctor.range m).ι
    ⟨PullbackCone.IsLimit.mk _
      (fun s ↦
        have hle : Subfunctor.range s.fst ≤ Subfunctor.range m := fun V _ ⟨w, hw⟩ ↦ by
          subst hw
          refine (mem_obj_iff_posetChi_eq_Iic (Subfunctor.range m)
            (OrderDual.ofDual V) (s.fst.app V w)).mpr ?_
          have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition V) w
          exact (congrArg Subtype.val hcond).trans (s.snd.app V w).2
        Subfunctor.lift s.fst hle ≫ inv (Subfunctor.toRange m))
      (fun _ ↦ by rw [Category.assoc, hfac]; rfl)
      (fun _ ↦ (posetTruthIsTerminal D).hom_ext _ _)
      (fun _ l hl _ ↦ by rw [← cancel_mono m, hl, Category.assoc, hfac]; rfl)⟩

variable (D) in
/-- Uniqueness of the characteristic morphism into `posetClassifier D`: any pullback square along
`(posetTruthSubfunctor D).ι` forces `χ' = posetChiNatTrans (Subfunctor.range m)`. -/
theorem uniq_posetChiNatTrans_range {U X : Dᵒᵈ ⥤ Type u} (m : U ⟶ X)
    (χ' : X ⟶ posetClassifier D)
    (hχ' : IsPullback m ((posetTruthIsTerminal D).from U) χ' (posetTruthSubfunctor D).ι) :
    χ' = posetChiNatTrans (Subfunctor.range m) := by
  refine NatTrans.ext <| funext fun V ↦ ConcreteCategory.hom_ext _ _ fun b ↦ ?_
  let u : D := OrderDual.ofDual V
  refine Subtype.ext (SetLike.ext fun v ↦ ?_)
  change v ∈ (χ'.app V b).1 ↔ v ∈ (posetChi (Subfunctor.range m) u b).1
  by_cases hvu : v ≤ u
  · have hnat := congrArg Subtype.val
      (NatTrans.naturality_apply χ' (homOfLE hvu : V ⟶ OrderDual.toDual v) b)
    change (χ'.app (OrderDual.toDual v) (X.map (homOfLE hvu : V ⟶ OrderDual.toDual v) b)).1 =
      (χ'.app V b).1 ⊓ LowerSet.Iic v at hnat
    have hmem_iff : v ∈ (χ'.app V b).1 ↔
        (χ'.app (OrderDual.toDual v) (X.map (homOfLE hvu : V ⟶ OrderDual.toDual v) b)).1 =
          LowerSet.Iic v := by rw [hnat, inf_eq_right, LowerSet.Iic_le]
    rw [hmem_iff]
    refine Iff.trans ?_ (mem_posetChi_iff (A := Subfunctor.range m) (u := u) (v := v) (b := b)).symm
    refine ⟨fun htop ↦ ⟨hvu, ?_⟩, fun ⟨_, y, hy⟩ ↦ ?_⟩
    · let x : X.obj (OrderDual.toDual v) := X.map (homOfLE hvu : V ⟶ OrderDual.toDual v) b
      let E : Subfunctor X := elemDownSubfunctor X v x
      have hE : E.ι ≫ χ' =
          (posetTruthIsTerminal D).from E.toFunctor ≫ (posetTruthSubfunctor D).ι := by
        refine NatTrans.ext <| funext fun W ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
        obtain ⟨hwv, hmap⟩ := (mem_elemDownSubfunctor_iff (v := OrderDual.ofDual W)).mp z.2
        have hnatW := congrArg Subtype.val
          (NatTrans.naturality_apply χ' (homOfLE hwv : OrderDual.toDual v ⟶ W) x)
        have hvalW : (χ'.app W z.1).1 =
            (χ'.app (OrderDual.toDual v) x).1 ⊓ LowerSet.Iic (OrderDual.ofDual W) :=
          (congrArg (fun t ↦ (χ'.app W t).1)
            (hmap : X.map (homOfLE hwv : OrderDual.toDual v ⟶ W) x = z.1).symm).trans hnatW
        change (χ'.app W z.1).1 = LowerSet.Iic (OrderDual.ofDual W)
        rw [hvalW, htop, inf_eq_right]; exact fun _ h ↦ h.trans hwv
      let k : E.toFunctor ⟶ U := hχ'.lift E.ι ((posetTruthIsTerminal D).from E.toFunctor) hE
      have hk : k ≫ m = E.ι := hχ'.lift_fst E.ι ((posetTruthIsTerminal D).from E.toFunctor) hE
      have hself : x ∈ E.obj (OrderDual.toDual v) := self_mem_elemDownSubfunctor X v x
      exact ⟨k.app (OrderDual.toDual v) ⟨x, hself⟩,
        ConcreteCategory.congr_hom (NatTrans.congr_app hk (OrderDual.toDual v)) ⟨x, hself⟩⟩
    · have hy' : m.app (OrderDual.toDual v) y =
          X.map (homOfLE hvu : V ⟶ OrderDual.toDual v) b :=
        hy.trans (congrArg (fun g : V ⟶ OrderDual.toDual v ↦ X.map g b) (Subsingleton.elim _ _))
      rw [← hy']
      exact (congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app hχ'.w (OrderDual.toDual v)) y)).trans
        (((posetTruthIsTerminal D).from U).app (OrderDual.toDual v) y).2
  · exact iff_of_false (fun hv ↦ hvu ((χ'.app V b).2 hv))
      (fun hv ↦ hvu ((posetChi (Subfunctor.range m) u b).2 hv))

variable (D) in
/-- Explicit subobject classifier `Subobject.Classifier (Dᵒᵈ ⥤ Type u)` for
$\mathbf{Set}^{\mathbf{D}}$ with truth domain $1_\top$, classifier $\Omega$ (`posetClassifier D`),
truth inclusion `(posetTruthSubfunctor D).ι`, and characteristic map
`posetChiNatTrans (Subfunctor.range m)`. -/
noncomputable def posetSubobjectClassifier : Subobject.Classifier (Dᵒᵈ ⥤ Type u) :=
  Subobject.Classifier.mkOfTerminalΩ₀
    (posetTruthSubfunctor D).toFunctor (posetTruthIsTerminal D) (posetClassifier D)
    (posetTruthSubfunctor D).ι (fun m ↦ posetChiNatTrans (Subfunctor.range m))
    (fun m ↦ isPullback_posetChiNatTrans_range D m)
    (fun {_ _} m _ χ' hχ' ↦ uniq_posetChiNatTrans_range D m χ' hχ')

@[simp]
theorem posetSubobjectClassifier_Ω₀ :
    (posetSubobjectClassifier D).Ω₀ = (posetTruthSubfunctor D).toFunctor := rfl

@[simp]
theorem posetSubobjectClassifier_Ω : (posetSubobjectClassifier D).Ω = posetClassifier D := rfl

@[simp]
theorem posetSubobjectClassifier_truth :
    (posetSubobjectClassifier D).truth = (posetTruthSubfunctor D).ι := rfl

@[simp]
theorem posetSubobjectClassifier_χ {U X : Dᵒᵈ ⥤ Type u} (m : U ⟶ X) [Mono m] :
    (posetSubobjectClassifier D).χ m = posetChiNatTrans (Subfunctor.range m) := rfl

/-- On any subfunctor inclusion `A.ι : A.toFunctor ⟶ B`, `(posetSubobjectClassifier D).χ A.ι`
equals `posetChiNatTrans A`. -/
theorem posetSubobjectClassifier_χ_ι {B : Dᵒᵈ ⥤ Type u} (A : Subfunctor B) :
    (posetSubobjectClassifier D).χ A.ι = posetChiNatTrans A := by
  rw [posetSubobjectClassifier_χ, Subfunctor.range_ι]

end ClassifyingMap

/-! ### 3. Canonical Poset-Classifier `InclusionStructure` on `SubsetPresheaf.{u} Dᵒᵈ` -/

section PosetSubsetPresheafInclusions

variable (D : Type u) [Preorder D]

/-- Truth terminal object `1_⊤ = ⟨posetClassifier D, posetTruthSubfunctor D⟩` in
`SubsetPresheaf.{u} Dᵒᵈ`. -/
@[implicit_reducible]
def posetTruthTerminalObj : SubsetPresheaf.{u} Dᵒᵈ :=
  ⟨posetClassifier D, posetTruthSubfunctor D⟩

/-- Classifier object `Ω = ⟨posetClassifier D, ⊤⟩` in `SubsetPresheaf.{u} Dᵒᵈ`. -/
@[implicit_reducible]
def posetOmegaObj : SubsetPresheaf.{u} Dᵒᵈ :=
  ⟨posetClassifier D, ⊤⟩

/-- Literal truth inclusion `1_⊤ ⟶ Ω` in `SubsetPresheaf.{u} Dᵒᵈ`. -/
def posetTruthHom : posetTruthTerminalObj D ⟶ posetOmegaObj D := Subfunctor.homOfLe le_top

theorem isInclusion_posetTruthHom : SubsetPresheaf.isInclusion (posetTruthHom D) :=
  ⟨rfl, fun _ _ ↦ HEq.rfl⟩

/-- Canonical isomorphism `(posetOmegaObj D).toFunctor ≅ posetClassifier D` in `Dᵒᵈ ⥤ Type u`. -/
def posetOmegaObjIso : (posetOmegaObj D).toFunctor ≅ posetClassifier D where
  hom := { app _ := ↾Subtype.val }
  inv := { app _ := ↾fun x ↦ ⟨x, trivial⟩ }

section
variable {D}

theorem posetTruth_val_eq {U : Dᵒᵈ}
    (x y : (posetTruthSubfunctor D).toFunctor.obj U) : x = y :=
  Subtype.ext (Subtype.ext (x.2.trans y.2.symm))

end

/-- `posetTruthTerminalObj D` is a terminal object in `SubsetPresheaf.{u} Dᵒᵈ`. -/
def isTerminalPosetTruthTerminalObj : IsTerminal (posetTruthTerminalObj D) :=
  IsTerminal.ofUniqueHom
    (fun _ ↦ { app := fun U ↦ ↾fun _ ↦ posetTruthSection D (OrderDual.ofDual U)
               naturality := fun _ _ _ ↦ ConcreteCategory.ext <| TypeCat.Fun.ext <| funext
                 fun _ ↦ posetTruth_val_eq (D := D) _ _ })
    fun _ _ ↦ SubsetPresheaf.hom_ext fun _ _ ↦ posetTruth_val_eq (D := D) _ _

/-- Characteristic map into `posetOmegaObj D` for a monomorphism in `SubsetPresheaf.{u} Dᵒᵈ`. -/
def posetSubsetPresheafChi {U X : SubsetPresheaf.{u} Dᵒᵈ} (m : U ⟶ X) :
    X ⟶ posetOmegaObj D :=
  let m' : U.toFunctor ⟶ X.toFunctor := m
  (posetChiNatTrans (Subfunctor.range m') ≫ (posetOmegaObjIso D).inv :
    X.toFunctor ⟶ (posetOmegaObj D).toFunctor)

/-- Direct subobject classifier on `SubsetPresheaf.{u} Dᵒᵈ` whose `Ω = ⟨posetClassifier D, ⊤⟩`,
`Ω₀ = ⟨posetClassifier D, posetTruthSubfunctor D⟩`, `truth = posetTruthHom D`, and whose
characteristic map `χ m` evaluates directly via `posetChi (Subfunctor.range m)`. -/
noncomputable def posetSubsetPresheafClassifier :
    Subobject.Classifier (SubsetPresheaf.{u} Dᵒᵈ) :=
  Subobject.Classifier.mkOfTerminalΩ₀
    (posetTruthTerminalObj D) (isTerminalPosetTruthTerminalObj D) (posetOmegaObj D)
    (posetTruthHom D)
    (fun m ↦ posetSubsetPresheafChi D m)
    (fun {U X} m [Mono m] ↦ by
      let F := (SubsetPresheaf.equivalenceFunctor.{u} Dᵒᵈ).functor
      have _ : Mono (F.map m) := F.map_mono m
      have hw : m ≫ posetSubsetPresheafChi D m =
          (isTerminalPosetTruthTerminalObj D).from U ≫ posetTruthHom D := by
        ext V y; apply Subtype.ext; apply Subtype.ext
        dsimp [posetSubsetPresheafChi, posetOmegaObjIso, posetTruthHom, F]
        change (posetChi (Subfunctor.range (F.map m)) (OrderDual.ofDual V) (m.app V y)).1 =
          (((isTerminalPosetTruthTerminalObj D).from U).app V y).1.1
        rw [(((isTerminalPosetTruthTerminalObj D).from U).app V y).2]
        exact (mem_obj_iff_posetChi_eq_Iic (Subfunctor.range (F.map m))
          (OrderDual.ofDual V) (m.app V y)).mp ⟨y, rfl⟩
      refine IsPullback.of_map (F := F) hw ?_
      exact IsPullback.of_iso (isPullback_posetChiNatTrans_range D (F.map m))
        (Iso.refl (F.obj U)) (Iso.refl (F.obj X))
        (Iso.refl (posetTruthSubfunctor D).toFunctor) (posetOmegaObjIso D).symm
        (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
        (by ext _ _; exact posetTruth_val_eq _ _)
        (by ext _ _; rfl)
        (by ext; rfl))
    (fun {U X} m [Mono m] χ' hχ' ↦ by
      let F := (SubsetPresheaf.equivalenceFunctor.{u} Dᵒᵈ).functor
      have _ : Mono (F.map m) := F.map_mono m
      have hχF : IsPullback (F.map m) (F.map ((isTerminalPosetTruthTerminalObj D).from U))
          (F.map χ') (F.map (posetTruthHom D)) := F.map_isPullback hχ'
      have hpb : IsPullback (F.map m) ((posetTruthIsTerminal D).from U.toFunctor)
          (F.map χ' ≫ (posetOmegaObjIso D).hom) (posetTruthSubfunctor D).ι :=
        IsPullback.of_iso hχF (Iso.refl (F.obj U)) (Iso.refl (F.obj X))
          (Iso.refl (posetTruthSubfunctor D).toFunctor) (posetOmegaObjIso D)
          (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp])
          (by ext _ _; exact posetTruth_val_eq _ _)
          (by ext _ _; rfl)
          (by ext; rfl)
      have hu := uniq_posetChiNatTrans_range D (F.map m) (F.map χ' ≫ (posetOmegaObjIso D).hom) hpb
      ext V x; apply Subtype.ext
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hu V) x)

@[simp, grind =]
theorem posetSubsetPresheafClassifier_Ω :
    (posetSubsetPresheafClassifier D).Ω = posetOmegaObj D := rfl

@[simp, grind =]
theorem posetSubsetPresheafClassifier_Ω₀ :
    (posetSubsetPresheafClassifier D).Ω₀ = posetTruthTerminalObj D := rfl

@[simp, grind =]
theorem posetSubsetPresheafClassifier_truth :
    (posetSubsetPresheafClassifier D).truth = posetTruthHom D := rfl

theorem posetSubsetPresheafClassifier_χ_app {U X : SubsetPresheaf.{u} Dᵒᵈ} (m : U ⟶ X) [Mono m]
    (u : D) (x : X.subfunctor.obj (OrderDual.toDual u)) :
    (((posetSubsetPresheafClassifier D).χ m).app (OrderDual.toDual u) x).1 =
      posetChi (Subfunctor.range (m : U.toFunctor ⟶ X.toFunctor)) u x := rfl

/-- Canonical `InclusionStructure` on `SubsetPresheaf.{u} Dᵒᵈ` equipped with
`posetSubsetPresheafClassifier D`. -/
@[implicit_reducible]
noncomputable def posetSubsetPresheafInclusionStructure :
    InclusionStructure (SubsetPresheaf.{u} Dᵒᵈ) :=
  SubsetPresheaf.inclusionStructureOfClassifier
    (posetSubsetPresheafClassifier D) (isInclusion_posetTruthHom D)

/-- Canonical `ToposWithInclusions` structure on `SubsetPresheaf.{u} Dᵒᵈ` using
`posetClassifier D`. -/
noncomputable def posetSubsetPresheafToposWithInclusions :
    ToposWithInclusions (SubsetPresheaf.{u} Dᵒᵈ) :=
  ⟨posetSubsetPresheafInclusionStructure D⟩

/-- Default terminal object `1_E = ⟨posetTerminal.{u} D, ⊤⟩` in `SubsetPresheaf.{u} Dᵒᵈ`. -/
@[implicit_reducible]
def posetTerminalSubsetObj : SubsetPresheaf.{u} Dᵒᵈ :=
  ⟨posetTerminal.{u} D, ⊤⟩

variable {D}

/-- Convert a `Subfunctor F` into a `SubsetObj` of `⟨F, ⊤⟩` in `SubsetPresheaf.{u} Dᵒᵈ`. -/
def subfunctorToSubsetObj {F : Dᵒᵈ ⥤ Type u} (A : Subfunctor F) :
    SubsetObj (posetSubsetPresheafInclusionStructure D) ⟨F, ⊤⟩ :=
  ⟨⟨F, A⟩, Subfunctor.homOfLe le_top, rfl, fun _ _ ↦ HEq.rfl⟩

@[simp, grind =]
theorem subfunctorToSubsetObj_obj {F : Dᵒᵈ ⥤ Type u} (A : Subfunctor F) :
    (subfunctorToSubsetObj A).obj = ⟨F, A⟩ := rfl

@[simp, grind =]
theorem subfunctorToSubsetObj_inc {F : Dᵒᵈ ⥤ Type u} (A : Subfunctor F) :
    (subfunctorToSubsetObj A).inc = Subfunctor.homOfLe (le_top : A ≤ ⊤) :=
  ((posetSubsetPresheafInclusionStructure D).eq_inc_of_isInclusion
    (by exact ⟨rfl, fun _ _ ↦ HEq.rfl⟩) _).symm

/-- Extract the underlying `Subfunctor F` from any `S : SubsetObj` of `⟨F, ⊤⟩`. -/
noncomputable def subsetObjToSubfunctor {F : Dᵒᵈ ⥤ Type u}
    (S : SubsetObj (posetSubsetPresheafInclusionStructure D) ⟨F, ⊤⟩) : Subfunctor F :=
  Subfunctor.range ((posetSubsetPresheafInclusionStructure D).inc S.isSubset ≫
    (⊤ : Subfunctor F).ι)

theorem subsetObj_obj_eq_mk_subfunctor {F : Dᵒᵈ ⥤ Type u}
    (S : SubsetObj (posetSubsetPresheafInclusionStructure D) ⟨F, ⊤⟩) :
    S.obj = ⟨F, subsetObjToSubfunctor S⟩ := by
  have hi : SubsetPresheaf.isInclusion S.inc := S.isInclusion_inc
  have hGF : S.obj.ambient = F := hi.1
  rcases S with ⟨⟨G, A⟩, hS⟩
  dsimp at hGF; subst hGF
  let S' : SubsetObj (posetSubsetPresheafInclusionStructure D) ⟨G, ⊤⟩ := ⟨⟨G, A⟩, hS⟩
  refine SubsetPresheaf.ext_of_ambient_eq rfl fun u x ↦ ?_
  change x ∈ A.obj u ↔ x ∈ (Subfunctor.range (S'.inc ≫ (⊤ : Subfunctor G).ι)).obj u
  have himg := (SubsetPresheaf.isInclusion_mk_iff S'.inc).mp hi u
  refine ⟨fun hx ↦ ⟨⟨x, hx⟩, himg ⟨x, hx⟩⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  have hval : (S'.inc.app u a).1 = a.1 := himg a
  change (S'.inc.app u a).1 = x at ha
  rw [← ha, hval]; exact a.2

/-- Canonical order isomorphism `SubsetObj (posetSubsetPresheafInclusionStructure D) ⟨F, ⊤⟩ ≃o
Subfunctor F`. -/
noncomputable def subsetObjOrderIsoSubfunctor (F : Dᵒᵈ ⥤ Type u) :
    SubsetObj (posetSubsetPresheafInclusionStructure D) ⟨F, ⊤⟩ ≃o Subfunctor F where
  toFun := subsetObjToSubfunctor
  invFun := subfunctorToSubsetObj
  left_inv S := SubsetObj.ext (subsetObj_obj_eq_mk_subfunctor S).symm
  right_inv A := by
    ext u x
    change x ∈ (Subfunctor.range ((subfunctorToSubsetObj A).inc ≫ (⊤ : Subfunctor F).ι)).obj u ↔
      x ∈ A.obj u
    rw [subfunctorToSubsetObj_inc]
    exact ⟨fun ⟨⟨a, ha⟩, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  map_rel_iff' {S T} := by
    let e := fun (X : SubsetObj (posetSubsetPresheafInclusionStructure D) ⟨F, ⊤⟩) ↦
      subsetObj_obj_eq_mk_subfunctor X
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hi : SubsetPresheaf.isInclusion
          (Subfunctor.homOfLe h : ⟨F, subsetObjToSubfunctor S⟩ ⟶ ⟨F, subsetObjToSubfunctor T⟩) :=
        ⟨rfl, fun _ _ ↦ HEq.rfl⟩
      change (posetSubsetPresheafInclusionStructure D).IsSubset S.obj T.obj
      rw [e S, e T]; exact ⟨_, hi⟩
    · obtain ⟨i, hi⟩ := h
      have hinc : i ≫ T.inc = S.inc :=
        (posetSubsetPresheafInclusionStructure D).inc_ext
          ((posetSubsetPresheafInclusionStructure D).comp_isInclusion hi T.isInclusion_inc)
          S.isInclusion_inc
      intro u x ⟨a, ha⟩
      refine ⟨i.app u a, ?_⟩
      change ((i ≫ T.inc).app u a).1 = x
      rw [hinc]
      exact ha

variable (D)

/-- Order isomorphism identifying `SubsetObj` of `posetTerminalSubsetObj D` with `LowerSet D`. -/
noncomputable def posetTerminalSubsetOrderIsoLowerSet :
    SubsetObj (posetSubsetPresheafInclusionStructure D) (posetTerminalSubsetObj D) ≃o
      LowerSet D :=
  (subsetObjOrderIsoSubfunctor (posetTerminal.{u} D)).trans
    (subfunctorPosetTerminalOrderIsoLowerSet D)

variable {D}

/-- Subset object in `SubsetPresheaf.{u} Dᵒᵈ` over `posetTerminalSubsetObj D` representing
`S : LowerSet D`. -/
def posetDownsetSubset (S : LowerSet D) :
    SubsetObj (posetSubsetPresheafInclusionStructure D) (posetTerminalSubsetObj D) :=
  subfunctorToSubsetObj ((subfunctorPosetTerminalOrderIsoLowerSet.{u} D).symm S)

@[simp, grind =]
theorem posetDownsetSubset_apply_orderIso (S : LowerSet D) :
    posetTerminalSubsetOrderIsoLowerSet D (posetDownsetSubset S) = S := by
  change subfunctorPosetTerminalOrderIsoLowerSet D
    ((subsetObjOrderIsoSubfunctor (posetTerminal.{u} D))
      ((subsetObjOrderIsoSubfunctor (posetTerminal.{u} D)).symm
        ((subfunctorPosetTerminalOrderIsoLowerSet.{u} D).symm S))) = S
  rw [OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

end PosetSubsetPresheafInclusions

end Papers.arxiv_2107_11301
