module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaš Šemrl, "Domain Range Semigroups and
   Finite Representations", arXiv:2106.02709, https://arxiv.org/abs/2106.02709. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02709.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Quotient

/-!
# Finite Representation Property for `{D, R, ⌣, ;}`-Reducts (Proposition 1)

Formalization of Section 6 (`prop:simclass`, `main.tex:483-529`) of Jaš Šemrl, *Domain Range
Semigroups and Finite Representations* (`arXiv:2106.02709`): for every relation algebra reduct
signature `{D, R, ⌣, ;} ⊆ τ ⊆ {0, 1, D, R, ≤, 1', ⌣, ;}`, the representation class `R(τ)` has
the finite representation property.

## Main definitions

* `Papers.arxiv_2106_02709.RelOp`, `coreOps`: the eight relation algebra reduct operations
  `{0, 1, D, R, ≤, 1', ⌣, ;}` and the required core `{D, R, ⌣, ;}`.
* `Papers.arxiv_2106_02709.RelReductStruct`: an abstract `τ`-structure for any `τ : Set RelOp`.
* `Papers.arxiv_2106_02709.RelReductRep`, `RelReductRepresentable`,
  `RelReductFinitelyRepresentable`, `HasFRP`: representations and the finite representation
  property (`main.tex:89-91`).

## Main results

* `Papers.arxiv_2106_02709.exists_finite_reduct_rep`: any finite `τ`-structure admitting a
  representation over an arbitrary base `X : Type v` admits a finite representation over a finite
  base `Y : Type u`, using the Egrot–Hirsch closed-set representation `ρ` on `G` and (when
  `1 ∈ τ`) its finite Cartesian product across the equivalence classes of `ρ(1)`.
* `Papers.arxiv_2106_02709.hasFRP_of_coreOps_subset`: Proposition 1 (`prop:simclass`,
  `main.tex:515-526`).
-/

public section

namespace Papers.arxiv_2106_02709

open SetRel

universe u v

/-! ### Relation Algebra Reduct Signatures and Representations -/

/-- Operations and relation symbols in `{0, 1, D, R, ≤, 1', ⌣, ;}` (`main.tex:517`). -/
inductive RelOp : Type
  /-- Empty relation `0`. -/
  | zero
  /-- Universal relation `1`. -/
  | top
  /-- Domain operation `D`. -/
  | dom
  /-- Range operation `R`. -/
  | ran
  /-- Inclusion order `≤`. -/
  | le
  /-- Identity relation `1'`. -/
  | id
  /-- Relational converse `⌣`. -/
  | conv
  /-- Angelic relational composition `;`. -/
  | comp
  deriving DecidableEq

/-- The core signature `{D, R, ⌣, ;}` required by Proposition 1 (`main.tex:517`). -/
def coreOps : Set RelOp :=
  {.dom, .ran, .conv, .comp}

/-- A `τ`-structure on a carrier `S` for any reduct signature
`τ ⊆ {0, 1, D, R, ≤, 1', ⌣, ;}` (`main.tex:517`). -/
@[ext]
structure RelReductStruct (τ : Set RelOp) (S : Type u) where
  /-- Constant `0` (present when `0 ∈ τ`). -/
  zero : .zero ∈ τ → S
  /-- Constant `1` (present when `1 ∈ τ`). -/
  top : .top ∈ τ → S
  /-- Domain operation `D` (present when `D ∈ τ`). -/
  dom : .dom ∈ τ → S → S
  /-- Range operation `R` (present when `R ∈ τ`). -/
  ran : .ran ∈ τ → S → S
  /-- Binary relation `≤` (present when `≤ ∈ τ`). -/
  le : .le ∈ τ → S → S → Prop
  /-- Identity constant `1'` (present when `1' ∈ τ`). -/
  id : .id ∈ τ → S
  /-- Converse operation `⌣` (present when `⌣ ∈ τ`). -/
  conv : .conv ∈ τ → S → S
  /-- Composition operation `;` (present when `; ∈ τ`). -/
  comp : .comp ∈ τ → S → S → S

/-- A representation of a `τ`-structure `A` over a base set `X` (`main.tex:89-90`): an injective
map `θ : S → SetRel X X` preserving every operation in `τ` and preserving/reflecting `≤` when
`≤ ∈ τ`. -/
@[ext]
structure RelReductRep {τ : Set RelOp} {S : Type u} (A : RelReductStruct τ S) (X : Type v) where
  /-- Underlying map assigning binary relations on `X`. -/
  toFun : S → SetRel X X
  /-- Faithfulness (injectivity). -/
  injective : Function.Injective toFun
  /-- Preservation of `0`. -/
  map_zero (h : .zero ∈ τ) : toFun (A.zero h) = ∅
  /-- Preservation of `1`. -/
  map_top (h : .top ∈ τ) : toFun (A.top h) = Set.univ
  /-- Preservation of `D`. -/
  map_dom (h : .dom ∈ τ) (a : S) : toFun (A.dom h a) = relDom (toFun a)
  /-- Preservation of `R`. -/
  map_ran (h : .ran ∈ τ) (a : S) : toFun (A.ran h a) = relRan (toFun a)
  /-- Preservation and reflection of `≤`. -/
  map_le (h : .le ∈ τ) (a b : S) : A.le h a b ↔ toFun a ⊆ toFun b
  /-- Preservation of `1'`. -/
  map_id (h : .id ∈ τ) : toFun (A.id h) = SetRel.id
  /-- Preservation of `⌣`. -/
  map_conv (h : .conv ∈ τ) (a : S) : toFun (A.conv h a) = (toFun a).inv
  /-- Preservation of `;`. -/
  map_comp (h : .comp ∈ τ) (a b : S) : toFun (A.comp h a b) = (toFun a) ○ (toFun b)

instance {τ : Set RelOp} {S : Type u} {A : RelReductStruct τ S} {X : Type v} :
    FunLike (RelReductRep A X) S (SetRel X X) where
  coe := RelReductRep.toFun
  coe_injective _ _ h := RelReductRep.ext h

/-- Coercion injectivity for `RelReductRep`. -/
theorem RelReductRep.coe_injective {τ : Set RelOp} {S : Type u} {A : RelReductStruct τ S}
    {X : Type v} (θ : RelReductRep A X) : Function.Injective θ :=
  θ.injective

/-- Coercion preservation of `0` for `RelReductRep`. -/
theorem RelReductRep.coe_zero {τ : Set RelOp} {S : Type u} {A : RelReductStruct τ S}
    {X : Type v} (θ : RelReductRep A X) (h : .zero ∈ τ) : θ (A.zero h) = ∅ :=
  θ.map_zero h

/-- Coercion preservation of `1` for `RelReductRep`. -/
theorem RelReductRep.coe_top {τ : Set RelOp} {S : Type u} {A : RelReductStruct τ S}
    {X : Type v} (θ : RelReductRep A X) (h : .top ∈ τ) : θ (A.top h) = Set.univ :=
  θ.map_top h

/-- Coercion preservation of `1'` for `RelReductRep`. -/
theorem RelReductRep.coe_id {τ : Set RelOp} {S : Type u} {A : RelReductStruct τ S}
    {X : Type v} (θ : RelReductRep A X) (h : .id ∈ τ) : θ (A.id h) = SetRel.id :=
  θ.map_id h

/-- A `τ`-structure is representable (`A ∈ R(τ)`) if it admits a representation over some base. -/
def RelReductRepresentable {τ : Set RelOp} {S : Type u} (A : RelReductStruct τ S) : Prop :=
  ∃ X : Type u, Nonempty (RelReductRep A X)

/-- A `τ`-structure is finitely representable if it admits a representation over a finite base
(`main.tex:91`). -/
def RelReductFinitelyRepresentable {τ : Set RelOp} {S : Type u} (A : RelReductStruct τ S) : Prop :=
  ∃ X : Type u, Finite X ∧ Nonempty (RelReductRep A X)

/-- A signature `τ` has the finite representation property (FRP, `main.tex:91`) if every finite
representable `τ`-structure is finitely representable. -/
def HasFRP (τ : Set RelOp) : Prop :=
  ∀ (S : Type u) [Finite S] (A : RelReductStruct τ S),
    RelReductRepresentable A → RelReductFinitelyRepresentable A

/-! ### Binary Relation Auxiliary Identities -/

private theorem relComp_mono {X : Type v} {P₁ P₂ Q₁ Q₂ : SetRel X X}
    (hP : P₁ ⊆ P₂) (hQ : Q₁ ⊆ Q₂) : P₁ ○ Q₁ ⊆ P₂ ○ Q₂ := by
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
  exact ⟨y, hP hxy, hQ hyz⟩

private theorem relDom_comp_subset_left {X : Type v} (P Q : SetRel X X) :
    relDom (P ○ Q) ⊆ relDom P := by
  rintro ⟨x, y⟩ h
  rw [mem_relDom_iff] at h ⊢
  rcases h with ⟨rfl, z, w, hxw, _⟩
  exact ⟨rfl, w, hxw⟩

private theorem relRan_comp_subset_right {X : Type v} (P Q : SetRel X X) :
    relRan (P ○ Q) ⊆ relRan Q := by
  rintro ⟨x, y⟩ h
  rw [mem_relRan_iff] at h ⊢
  rcases h with ⟨rfl, z, w, _, hwx⟩
  exact ⟨rfl, w, hwx⟩

private theorem relRan_comp_eq_relRan_relRan_comp {X : Type v} (P Q : SetRel X X) :
    relRan (P ○ Q) = relRan (relRan P ○ Q) := by
  ext ⟨x, y⟩
  simp only [mem_relRan_iff, SetRel.mem_comp]
  constructor
  · rintro ⟨rfl, z, w, hzw, hwx⟩
    exact ⟨rfl, w, w, ⟨rfl, z, hzw⟩, hwx⟩
  · rintro ⟨rfl, z, w, ⟨rfl, u, huz⟩, hzx⟩
    exact ⟨rfl, u, z, huz, hzx⟩

private theorem relDom_subset_comp_inv {X : Type v} (P : SetRel X X) :
    relDom P ⊆ P ○ P.inv := by
  rintro ⟨x, y⟩ h
  rw [mem_relDom_iff] at h
  rcases h with ⟨rfl, z, hxz⟩
  exact ⟨z, hxz, hxz⟩

private theorem comp_subid_subset_left {X : Type v} {P Q : SetRel X X} (hQ : Q ⊆ SetRel.id) :
    P ○ Q ⊆ P := by
  rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩
  have heq : z = y := hQ hzy
  subst heq
  exact hxz

private theorem subid_comp_subset_right {X : Type v} {P Q : SetRel X X} (hP : P ⊆ SetRel.id) :
    P ○ Q ⊆ Q := by
  rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩
  have heq : x = z := hP hxz
  subst heq
  exact hzy

private theorem relComp_inv {X : Type v} (P Q : SetRel X X) :
    (P ○ Q).inv = Q.inv ○ P.inv := by
  ext ⟨x, z⟩
  simp only [SetRel.mem_inv, SetRel.mem_comp]
  constructor
  · rintro ⟨y, hzy, hyx⟩
    exact ⟨y, hyx, hzy⟩
  · rintro ⟨y, hxy, hyz⟩
    exact ⟨y, hyz, hxy⟩

private theorem relDom_eq_empty_iff {X : Type v} (P : SetRel X X) :
    relDom P = ∅ ↔ P = ∅ := by
  constructor
  · intro h
    ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxy
    have : (x, x) ∈ relDom P := mem_relDom_diag_iff.mpr ⟨y, hxy⟩
    rw [h] at this
    exact this
  · rintro rfl
    exact relDom_empty

private theorem relRan_eq_empty_iff {X : Type v} (P : SetRel X X) :
    relRan P = ∅ ↔ P = ∅ := by
  constructor
  · intro h
    ext ⟨x, y⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hxy
    have : (y, y) ∈ relRan P := mem_relRan_diag_iff.mpr ⟨x, hxy⟩
    rw [h] at this
    exact this
  · rintro rfl
    exact relRan_empty

/-! ### Egrot–Hirsch Closed-Set Construction for Proposition 1 (`prop:simclass`) -/

private theorem exists_finset_subid_prod {S : Type u} {X : Type v}
    (mul : S → S → S) (θ : S → SetRel X X)
    (hmul : ∀ a b, θ (mul a b) = θ a ○ θ b)
    {U : Finset S} (hU : U.Nonempty) (f : S → S) (hsub : ∀ s ∈ U, θ (f s) ⊆ SetRel.id) :
    ∃ d : S, θ d = ⋂ s ∈ U, θ (f s) := by
  classical
  revert hsub
  refine Finset.Nonempty.cons_induction ?_ ?_ hU
  · intro a _
    refine ⟨f a, ?_⟩
    ext p
    simp
  · intro a U' ha hne ih hsub
    have hsub' : ∀ s ∈ U', θ (f s) ⊆ SetRel.id := fun s hs ↦ hsub s (Finset.mem_cons_of_mem hs)
    obtain ⟨d', hd'⟩ := ih hsub'
    refine ⟨mul (f a) d', ?_⟩
    have hd'_sub : θ d' ⊆ SetRel.id := by
      rw [hd']
      obtain ⟨b, hb⟩ := hne
      exact (Set.biInter_subset_of_mem hb).trans (hsub' b hb)
    rw [hmul, comp_eq_inter_of_subset_id (hsub a (Finset.mem_cons_self a U')) hd'_sub, hd']
    ext p
    simp

/-- Main construction for Proposition 1 (`prop:simclass`, `main.tex:515-526`): any finite
`τ`-structure (with `{D, R, ⌣, ;} ⊆ τ`) admitting a representation over an arbitrary base `X`
admits a finite representation over a finite base `Y : Type u`. -/
theorem exists_finite_reduct_rep {τ : Set RelOp} (hτ : coreOps ⊆ τ)
    {S : Type u} [Finite S] (A : RelReductStruct τ S) {X : Type v} (θ : RelReductRep A X) :
    ∃ Y : Type u, Finite Y ∧ Nonempty (RelReductRep A Y) := by
  classical
  have : Fintype S := Fintype.ofFinite S
  have hDomMem : .dom ∈ τ := hτ (by simp [coreOps])
  have hRanMem : .ran ∈ τ := hτ (by simp [coreOps])
  have hConvMem : .conv ∈ τ := hτ (by simp [coreOps])
  have hCompMem : .comp ∈ τ := hτ (by simp [coreOps])
  let D : S → S := A.dom hDomMem
  let R : S → S := A.ran hRanMem
  let inv : S → S := A.conv hConvMem
  let mul : S → S → S := A.comp hCompMem
  have hD : ∀ a, θ (D a) = relDom (θ a) := θ.map_dom hDomMem
  have hR : ∀ a, θ (R a) = relRan (θ a) := θ.map_ran hRanMem
  have hInv : ∀ a, θ (inv a) = (θ a).inv := θ.map_conv hConvMem
  have hMul : ∀ a b, θ (mul a b) = θ a ○ θ b := θ.map_comp hCompMem
  -- Handle the degenerate empty-base case first (then `X` is already empty, so `PEmpty` works).
  by_cases hXempty : IsEmpty X
  · refine ⟨PEmpty.{u + 1}, inferInstance, ⟨{
      toFun := fun _ ↦ ∅
      injective := fun a b _ ↦ by
        apply θ.coe_injective
        ext ⟨x, _⟩
        exact (hXempty.false x).elim
      map_zero := fun _ ↦ rfl
      map_top := fun _ ↦ by ext ⟨x, _⟩; exact PEmpty.elim x
      map_dom := fun _ _ ↦ relDom_empty.symm
      map_ran := fun _ _ ↦ relRan_empty.symm
      map_le := fun h a b ↦ by
        rw [θ.map_le h a b]
        refine ⟨fun _ ↦ Set.Subset.rfl, fun _ ↦ ?_⟩
        rintro ⟨x, _⟩ _
        exact (hXempty.false x).elim
      map_id := fun _ ↦ by ext ⟨x, _⟩; exact PEmpty.elim x
      map_conv := fun _ _ ↦ rfl
      map_comp := fun _ _ _ ↦ by ext ⟨x, _⟩; exact PEmpty.elim x
    }⟩⟩
  -- Henceforth `X` is nonempty.
  rw [not_isEmpty_iff] at hXempty
  -- Domain and range intersections of a finite set `U : Finset S`.
  let domSet (U : Finset S) : SetRel X X := ⋂ s ∈ U, relDom (θ s)
  let ranSet (U : Finset S) : SetRel X X := ⋂ s ∈ U, relRan (θ s)
  have hdomSet_sub_id : ∀ {U : Finset S}, U.Nonempty → domSet U ⊆ SetRel.id := by
    intro U ⟨a, ha⟩
    exact (Set.biInter_subset_of_mem ha).trans (relDom_subset_id (θ a))
  have hranSet_sub_id : ∀ {U : Finset S}, U.Nonempty → ranSet U ⊆ SetRel.id := by
    intro U ⟨a, ha⟩
    exact (Set.biInter_subset_of_mem ha).trans (relRan_subset_id (θ a))
  have hex_domElem : ∀ {U : Finset S}, U.Nonempty → ∃ d : S, θ d = domSet U := by
    intro U hU
    obtain ⟨d, hd⟩ := exists_finset_subid_prod mul (fun a ↦ θ a) hMul hU D
      (fun s _ ↦ by rw [hD]; exact relDom_subset_id (θ s))
    refine ⟨d, ?_⟩
    rw [hd]
    simp only [domSet, hD]
  have hex_ranElem : ∀ {U : Finset S}, U.Nonempty → ∃ r : S, θ r = ranSet U := by
    intro U hU
    obtain ⟨r, hr⟩ := exists_finset_subid_prod mul (fun a ↦ θ a) hMul hU R
      (fun s _ ↦ by rw [hR]; exact relRan_subset_id (θ s))
    refine ⟨r, ?_⟩
    rw [hr]
    simp only [ranSet, hR]
  -- Closed sets `G` (`main.tex:523`): nonempty subsets of `S \ {0}` closed upward and under
  -- `s ↦ D(U) ; s ; R(U)`.
  let IsClosed (U : Finset S) : Prop :=
    U.Nonempty ∧
    (∀ s ∈ U, θ s ≠ ∅) ∧
    (∀ s ∈ U, ∀ t : S, θ s ⊆ θ t → t ∈ U) ∧
    (∀ s ∈ U, ∀ d r : S, θ d = domSet U → θ r = ranSet U → mul (mul d s) r ∈ U)
  let G : Type u := {U : Finset S // IsClosed U}
  have hG_fin : Finite G := inferInstance
  -- Key property of closed sets: `D(d ; s ; r) = domSet U` and `R(d ; s ; r) = ranSet U`.
  have hClosed_dr : ∀ (U : G) (s : S) (_ : s ∈ U.1) (d r : S),
      θ d = domSet U.1 → θ r = ranSet U.1 →
      relDom (θ (mul (mul d s) r)) = domSet U.1 ∧
      relRan (θ (mul (mul d s) r)) = ranSet U.1 := by
    intro U s hs d r hd hr
    have hmem : mul (mul d s) r ∈ U.1 := U.2.2.2.2 s hs d r hd hr
    constructor
    · apply Set.Subset.antisymm
      · rw [hMul, hMul, SetRel.comp_assoc, hd]
        exact (relDom_comp_subset_left _ _).trans (by
          rintro ⟨x, y⟩ h
          rw [mem_relDom_iff] at h
          rcases h with ⟨rfl, z, hxz⟩
          have heq : x = z := hdomSet_sub_id U.2.1 hxz
          subst heq; exact hxz)
      · exact Set.biInter_subset_of_mem hmem
    · apply Set.Subset.antisymm
      · rw [hMul, hMul, hr]
        exact (relRan_comp_subset_right _ _).trans (by
          rintro ⟨x, y⟩ h
          rw [mem_relRan_iff] at h
          rcases h with ⟨rfl, z, hzx⟩
          have heq : z = x := hranSet_sub_id U.2.1 hzx
          subst heq; exact hzx)
      · exact Set.biInter_subset_of_mem hmem
  -- Upward closure helper `upClosure W = {t | ∃ w ∈ W, θ w ⊆ θ t}`.
  let upClosure (W : Finset S) : Finset S :=
    Finset.univ.filter fun t ↦ ∃ w ∈ W, θ w ⊆ θ t
  have hmem_upClosure : ∀ {W : Finset S} {t : S},
      t ∈ upClosure W ↔ ∃ w ∈ W, θ w ⊆ θ t := by
    intro W t
    simp [upClosure]
  -- Helper: building a closed set from a single nonzero element `a : S`.
  have hup_singleton_closed : ∀ (a : S), θ a ≠ ∅ → IsClosed (upClosure {a}) := by
    intro a ha
    have hdom_eq : domSet (upClosure {a}) = relDom (θ a) := by
      apply Set.Subset.antisymm
      · exact Set.biInter_subset_of_mem
          (hmem_upClosure.mpr ⟨a, Finset.mem_singleton_self a, Set.Subset.rfl⟩)
      · refine Set.subset_iInter fun s ↦ Set.subset_iInter fun hs ↦ ?_
        obtain ⟨w, hw, hws⟩ := hmem_upClosure.mp hs
        rw [Finset.mem_singleton] at hw
        subst hw
        exact relDom_mono hws
    have hran_eq : ranSet (upClosure {a}) = relRan (θ a) := by
      apply Set.Subset.antisymm
      · exact Set.biInter_subset_of_mem
          (hmem_upClosure.mpr ⟨a, Finset.mem_singleton_self a, Set.Subset.rfl⟩)
      · refine Set.subset_iInter fun s ↦ Set.subset_iInter fun hs ↦ ?_
        obtain ⟨w, hw, hws⟩ := hmem_upClosure.mp hs
        rw [Finset.mem_singleton] at hw
        subst hw
        exact relRan_mono hws
    refine ⟨⟨a, hmem_upClosure.mpr ⟨a, Finset.mem_singleton_self a, Set.Subset.rfl⟩⟩, ?_, ?_, ?_⟩
    · intro s hs hzero
      obtain ⟨w, hw, hws⟩ := hmem_upClosure.mp hs
      rw [Finset.mem_singleton] at hw
      subst hw
      exact ha (Set.subset_empty_iff.mp (hzero ▸ hws))
    · intro s hs t hst
      obtain ⟨w, hw, hws⟩ := hmem_upClosure.mp hs
      exact hmem_upClosure.mpr ⟨w, hw, hws.trans hst⟩
    · intro s hs d r hd hr
      obtain ⟨w, hw, hws⟩ := hmem_upClosure.mp hs
      rw [Finset.mem_singleton] at hw
      rw [hw] at hws
      refine hmem_upClosure.mpr ⟨a, Finset.mem_singleton_self a, ?_⟩
      rw [hMul, hMul, hd, hr, hdom_eq, hran_eq]
      calc
        θ a = relDom (θ a) ○ θ a ○ relRan (θ a) := by
          rw [relDom_comp_self, comp_relRan_self]
        _ ⊆ relDom (θ a) ○ θ s ○ relRan (θ a) :=
          relComp_mono (relComp_mono Set.Subset.rfl hws) Set.Subset.rfl
  -- The Egrot–Hirsch representation `ρ : S → SetRel G G` (`main.tex:523`).
  let rho (a : S) : SetRel G G :=
    {(U, V) | (∀ s ∈ U.1, mul s a ∈ V.1) ∧ (∀ t ∈ V.1, mul t (inv a) ∈ U.1)}
  have hrho_mono : ∀ {a b : S}, θ a ⊆ θ b → rho a ⊆ rho b := by
    rintro a b hab ⟨U, V⟩ ⟨hUV, hVU⟩
    refine ⟨fun s hs ↦ V.2.2.2.1 _ (hUV s hs) _ ?_, fun t ht ↦ U.2.2.2.1 _ (hVU t ht) _ ?_⟩
    · rw [hMul, hMul]
      exact relComp_mono Set.Subset.rfl hab
    · rw [hMul, hMul, hInv, hInv]
      exact relComp_mono Set.Subset.rfl (SetRel.inv_mono hab)
  have hrho_reflect : ∀ {a b : S}, rho a ⊆ rho b → θ a ⊆ θ b := by
    intro a b hab
    by_contra hnot
    have ha_ne : θ a ≠ ∅ := fun h ↦ hnot (by rw [h]; exact Set.empty_subset _)
    have hDa_ne : θ (D a) ≠ ∅ := by
      rw [hD]
      intro h
      exact ha_ne ((relDom_eq_empty_iff (θ a)).mp h)
    let U : G := ⟨upClosure {D a}, hup_singleton_closed (D a) hDa_ne⟩
    let V : G := ⟨upClosure {a}, hup_singleton_closed a ha_ne⟩
    have hUV_a : (U, V) ∈ rho a := by
      constructor
      · intro s hs
        obtain ⟨w, hw, hws⟩ := hmem_upClosure.mp hs
        rw [Finset.mem_singleton] at hw; subst hw
        refine hmem_upClosure.mpr ⟨a, Finset.mem_singleton_self a, ?_⟩
        rw [hMul]
        calc
          θ a = relDom (θ a) ○ θ a := (relDom_comp_self (θ a)).symm
          _ = θ (D a) ○ θ a := by rw [hD]
          _ ⊆ θ s ○ θ a := relComp_mono hws Set.Subset.rfl
      · intro t ht
        obtain ⟨w, hw, hwt⟩ := hmem_upClosure.mp ht
        rw [Finset.mem_singleton] at hw
        rw [hw] at hwt
        refine hmem_upClosure.mpr ⟨D a, Finset.mem_singleton_self (D a), ?_⟩
        rw [hD, hMul, hInv]
        exact (relDom_subset_comp_inv (θ a)).trans (relComp_mono hwt Set.Subset.rfl)
    have hUV_b : (U, V) ∈ rho b := hab hUV_a
    have hDa_mem : D a ∈ U.1 :=
      hmem_upClosure.mpr ⟨D a, Finset.mem_singleton_self (D a), Set.Subset.rfl⟩
    have hDb_mem : mul (D a) b ∈ V.1 := hUV_b.1 (D a) hDa_mem
    obtain ⟨w, hw, hwa⟩ := hmem_upClosure.mp hDb_mem
    rw [Finset.mem_singleton] at hw
    rw [hw] at hwa
    rw [hMul, hD] at hwa
    exact hnot (hwa.trans (subid_comp_subset_right (relDom_subset_id (θ a))))
  have hrho_le_iff : ∀ a b : S, θ a ⊆ θ b ↔ rho a ⊆ rho b :=
    fun _ _ ↦ ⟨hrho_mono, hrho_reflect⟩
  have hrho_inj : Function.Injective rho := by
    intro a b hab
    apply θ.coe_injective
    exact Set.Subset.antisymm ((hrho_le_iff a b).mpr hab.subset)
      ((hrho_le_iff b a).mpr hab.symm.subset)
  have hrho_conv : ∀ a : S, rho (inv a) = (rho a).inv := by
    intro a
    have hinv_inv : inv (inv a) = a := θ.coe_injective (by rw [hInv, hInv, SetRel.inv_inv])
    ext ⟨U, V⟩
    simp only [SetRel.mem_inv, rho, Set.mem_ofPred_eq, hinv_inv, and_comm]
  -- Key lemma: `(U, V) ∈ rho a → domSet U.1 = domSet V.1` and `ranSet U.1 ⊆ relDom (θ a)`.
  have hrho_domSet_eq : ∀ {a : S} {U V : G}, (U, V) ∈ rho a → domSet U.1 = domSet V.1 := by
    intro a U V ⟨hUV, hVU⟩
    apply Set.Subset.antisymm
    · refine Set.subset_iInter fun t ↦ Set.subset_iInter fun ht ↦ ?_
      have ht' : mul t (inv a) ∈ U.1 := hVU t ht
      exact (Set.biInter_subset_of_mem ht').trans
        (by rw [hMul]; exact relDom_comp_subset_left _ _)
    · refine Set.subset_iInter fun s ↦ Set.subset_iInter fun hs ↦ ?_
      have hs' : mul s a ∈ V.1 := hUV s hs
      exact (Set.biInter_subset_of_mem hs').trans
        (by rw [hMul]; exact relDom_comp_subset_left _ _)
  have hrho_ranSet_sub_dom : ∀ {a : S} {U V : G}, (U, V) ∈ rho a → ranSet U.1 ⊆ relDom (θ a) := by
    intro a U V ⟨hUV, hVU⟩
    obtain ⟨s, hs⟩ := U.2.1
    have hmem : mul (mul s a) (inv a) ∈ U.1 := hVU _ (hUV s hs)
    exact (Set.biInter_subset_of_mem hmem).trans (by
      rw [hMul, hInv]
      exact (relRan_comp_subset_right _ _).trans (by rw [relRan_inv]))
  -- Domain preservation: `rho (D a) = relDom (rho a)`.
  have hrho_dom : ∀ a : S, rho (D a) = relDom (rho a) := by
    intro a
    have hinvD : inv (D a) = D a := θ.coe_injective (by rw [hInv, hD, relDom_inv_self])
    ext ⟨U, V⟩
    rw [mem_relDom_iff]
    constructor
    · rintro ⟨hUV, hVU⟩
      have hUV_eq : U = V := by
        apply Subtype.ext
        apply Finset.Subset.antisymm
        · intro s hs
          refine V.2.2.2.1 (mul s (D a)) (hUV s hs) s ?_
          rw [hMul, hD]
          exact comp_subid_subset_left (relDom_subset_id (θ a))
        · intro t ht
          refine U.2.2.2.1 (mul t (inv (D a))) (hVU t ht) t ?_
          rw [hinvD, hMul, hD]
          exact comp_subid_subset_left (relDom_subset_id (θ a))
      subst hUV_eq
      refine ⟨rfl, ?_⟩
      -- Construct witness `W = upClosure (U.1.image (mul · a))`.
      have hranU_sub : ranSet U.1 ⊆ relDom (θ a) := by
        obtain ⟨s, hs⟩ := U.2.1
        have hmem : mul s (D a) ∈ U.1 := hUV s hs
        exact (Set.biInter_subset_of_mem hmem).trans (by
          rw [hMul, hD]
          exact (relRan_comp_subset_right _ _).trans (by rw [relRan_relDom]))
      let W0 : Finset S := U.1.image (fun s ↦ mul s a)
      let W : Finset S := upClosure W0
      obtain ⟨dU, hdU⟩ := hex_domElem U.2.1
      obtain ⟨rU, hrU⟩ := hex_ranElem U.2.1
      have hdomW : domSet W = domSet U.1 := by
        apply Set.Subset.antisymm
        · refine Set.subset_iInter fun s ↦ Set.subset_iInter fun hs ↦ ?_
          have hmem : mul s a ∈ W :=
            hmem_upClosure.mpr ⟨mul s a, Finset.mem_image_of_mem _ hs, Set.Subset.rfl⟩
          exact (Set.biInter_subset_of_mem hmem).trans
            (by rw [hMul]; exact relDom_comp_subset_left _ _)
        · refine Set.subset_iInter fun w ↦ Set.subset_iInter fun hw ↦ ?_
          obtain ⟨u, hu, huw⟩ := hmem_upClosure.mp hw
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
          have hs' := hClosed_dr U s hs dU rU hdU hrU
          have hdom_sa : domSet U.1 ⊆ relDom (θ (mul s a)) := by
            rintro ⟨x, y⟩ hxy
            have hx_eq : x = y := hdomSet_sub_id U.2.1 hxy
            subst hx_eq
            rw [← hs'.1, mem_relDom_diag_iff] at hxy
            obtain ⟨z, hxz⟩ := hxy
            have hz_ran : (z, z) ∈ ranSet U.1 := by
              rw [← hs'.2, mem_relRan_diag_iff]
              exact ⟨x, hxz⟩
            obtain ⟨v, hzv⟩ := mem_relDom_diag_iff.mp (hranU_sub hz_ran)
            rw [hMul, mem_relDom_diag_iff]
            have hxz' : (x, z) ∈ θ s := by
              rw [hMul, hMul, hdU, hrU] at hxz
              exact subid_comp_subset_right (hdomSet_sub_id U.2.1)
                (comp_subid_subset_left (hranSet_sub_id U.2.1) hxz)
            exact ⟨v, z, hxz', hzv⟩
          exact hdom_sa.trans (relDom_mono huw)
      have hranW : ranSet W = relRan (ranSet U.1 ○ θ a) := by
        apply Set.Subset.antisymm
        · obtain ⟨s, hs⟩ := U.2.1
          let s' := mul (mul dU s) rU
          have hs' : s' ∈ U.1 := U.2.2.2.2 s hs dU rU hdU hrU
          have hs'_ran : relRan (θ s') = ranSet U.1 := (hClosed_dr U s hs dU rU hdU hrU).2
          have hmem : mul s' a ∈ W :=
            hmem_upClosure.mpr ⟨mul s' a, Finset.mem_image_of_mem _ hs', Set.Subset.rfl⟩
          exact (Set.biInter_subset_of_mem hmem).trans (by
            rw [hMul, relRan_comp_eq_relRan_relRan_comp, hs'_ran])
        · refine Set.subset_iInter fun w ↦ Set.subset_iInter fun hw ↦ ?_
          obtain ⟨u, hu, huw⟩ := hmem_upClosure.mp hw
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
          have hsub : ranSet U.1 ⊆ relRan (θ s) := Set.biInter_subset_of_mem hs
          calc
            relRan (ranSet U.1 ○ θ a) ⊆ relRan (relRan (θ s) ○ θ a) :=
              relRan_mono (relComp_mono hsub Set.Subset.rfl)
            _ = relRan (θ (mul s a)) := by rw [hMul, ← relRan_comp_eq_relRan_relRan_comp]
            _ ⊆ relRan (θ w) := relRan_mono huw
      have hW_closed : IsClosed W := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨s, hs⟩ := U.2.1
          exact ⟨mul s a,
            hmem_upClosure.mpr ⟨mul s a, Finset.mem_image_of_mem _ hs, Set.Subset.rfl⟩⟩
        · intro w hw hzero
          have hdom_empty : domSet W = ∅ :=
            Set.subset_empty_iff.mp ((Set.biInter_subset_of_mem hw).trans (by rw [hzero]; simp))
          rw [hdomW] at hdom_empty
          obtain ⟨s, hs⟩ := U.2.1
          have hs' := (hClosed_dr U s hs dU rU hdU hrU).1
          rw [hdom_empty, relDom_eq_empty_iff] at hs'
          exact U.2.2.1 _ (U.2.2.2.2 s hs dU rU hdU hrU) hs'
        · intro w hw t hwt
          obtain ⟨u, hu, huw⟩ := hmem_upClosure.mp hw
          exact hmem_upClosure.mpr ⟨u, hu, huw.trans hwt⟩
        · intro w hw dW rW hdW hrW
          obtain ⟨u, hu, huw⟩ := hmem_upClosure.mp hw
          obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
          let s' := mul (mul dU s) rU
          have hs' : s' ∈ U.1 := U.2.2.2.2 s hs dU rU hdU hrU
          refine hmem_upClosure.mpr ⟨mul s' a, Finset.mem_image_of_mem _ hs', ?_⟩
          rw [hMul (mul dW w), hMul dW, hdW, hrW, hdomW, hranW, hMul s']
          rintro ⟨x, y⟩ ⟨z, hxz, hzy⟩
          rw [hMul, hMul, hdU, hrU] at hxz
          rcases hxz with ⟨z₁, ⟨x₁, hxx₁, hx₁z₁⟩, hz₁z⟩
          have hx_eq : x = x₁ := hdomSet_sub_id U.2.1 hxx₁
          have hz_eq : z₁ = z := hranSet_sub_id U.2.1 hz₁z
          subst x₁; subst z₁
          have hxy_sa : (x, y) ∈ θ (mul s a) := by rw [hMul]; exact ⟨z, hx₁z₁, hzy⟩
          have hy_ran : (y, y) ∈ relRan (ranSet U.1 ○ θ a) :=
            mem_relRan_diag_iff.mpr ⟨z, z, hz₁z, hzy⟩
          exact ⟨y, ⟨x, hxx₁, huw hxy_sa⟩, hy_ran⟩
      refine ⟨⟨W, hW_closed⟩, ?_, ?_⟩
      · intro s hs
        exact hmem_upClosure.mpr ⟨mul s a, Finset.mem_image_of_mem _ hs, Set.Subset.rfl⟩
      · intro w hw
        obtain ⟨u, hu, huw⟩ := hmem_upClosure.mp hw
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu
        refine U.2.2.2.1 (mul s (D a)) (hUV s hs) (mul w (inv a)) ?_
        rw [hMul, hMul, hD, hInv]
        calc
          θ s ○ relDom (θ a) ⊆ θ s ○ (θ a ○ (θ a).inv) :=
            relComp_mono Set.Subset.rfl (relDom_subset_comp_inv (θ a))
          _ = (θ s ○ θ a) ○ (θ a).inv := (SetRel.comp_assoc _ _ _).symm
          _ = θ (mul s a) ○ (θ a).inv := by rw [hMul]
          _ ⊆ θ w ○ (θ a).inv := relComp_mono huw Set.Subset.rfl
    · rintro ⟨rfl, W, hUW⟩
      have hranU_sub : ranSet U.1 ⊆ relDom (θ a) := hrho_ranSet_sub_dom hUW
      obtain ⟨dU, hdU⟩ := hex_domElem U.2.1
      obtain ⟨rU, hrU⟩ := hex_ranElem U.2.1
      have hS : ∀ s ∈ U.1, mul s (D a) ∈ U.1 := by
        intro s hs
        refine U.2.2.2.1 (mul (mul dU s) rU) (U.2.2.2.2 s hs dU rU hdU hrU) (mul s (D a)) ?_
        rw [hMul, hMul, hMul, hdU, hrU, hD]
        calc
          domSet U.1 ○ θ s ○ ranSet U.1 ⊆ θ s ○ ranSet U.1 :=
            relComp_mono (subid_comp_subset_right (hdomSet_sub_id U.2.1)) Set.Subset.rfl
          _ ⊆ θ s ○ relDom (θ a) := relComp_mono Set.Subset.rfl hranU_sub
      exact ⟨hS, fun t ht ↦ by rw [hinvD]; exact hS t ht⟩
  -- Range preservation: `rho (R a) = relRan (rho a)` via `R a = D (inv a)`.
  have hrho_ran : ∀ a : S, rho (R a) = relRan (rho a) := by
    intro a
    have hRD : R a = D (inv a) := θ.coe_injective (by rw [hR, hD, hInv, relDom_inv])
    rw [hRD, hrho_dom, hrho_conv, relDom_inv]
  -- Composition preservation: `rho (mul a b) = rho a ○ rho b`.
  have hrho_comp : ∀ a b : S, rho (mul a b) = rho a ○ rho b := by
    intro a b
    have hinv_ab : inv (mul a b) = mul (inv b) (inv a) :=
      θ.coe_injective (by rw [hInv, hMul, hMul, hInv, hInv, relComp_inv])
    have hmul_assoc : ∀ x y z : S, mul (mul x y) z = mul x (mul y z) := fun x y z ↦
      θ.coe_injective (by rw [hMul, hMul, hMul, hMul, SetRel.comp_assoc])
    ext ⟨U, V⟩
    constructor
    · intro hUV
      -- Construct the closed intermediate witness `W` (`main.tex:525`).
      have hdUV : domSet U.1 = domSet V.1 := hrho_domSet_eq hUV
      obtain ⟨dU, hdU⟩ := hex_domElem U.2.1
      obtain ⟨rU, hrU⟩ := hex_ranElem U.2.1
      obtain ⟨rV, hrV⟩ := hex_ranElem V.2.1
      have hdV : θ dU = domSet V.1 := hdU.trans hdUV
      let W0 : Finset S := U.1.image (fun s ↦ mul s a) ∪ V.1.image (fun t ↦ mul t (inv b))
      have hW0_ne : W0.Nonempty := by
        obtain ⟨s, hs⟩ := U.2.1
        exact ⟨mul s a, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)⟩
      obtain ⟨rW0, hrW0⟩ := hex_ranElem hW0_ne
      have hrW0_eq : ranSet W0 = relRan (ranSet U.1 ○ θ a) ∩ relRan (ranSet V.1 ○ (θ b).inv) := by
        apply Set.Subset.antisymm
        · refine Set.subset_inter ?_ ?_
          · obtain ⟨s, hs⟩ := U.2.1
            let s' := mul (mul dU s) rU
            have hs' : s' ∈ U.1 := U.2.2.2.2 s hs dU rU hdU hrU
            have hs'_ran : relRan (θ s') = ranSet U.1 := (hClosed_dr U s hs dU rU hdU hrU).2
            have hmem : mul s' a ∈ W0 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs')
            exact (Set.biInter_subset_of_mem hmem).trans (by
              rw [hMul, relRan_comp_eq_relRan_relRan_comp, hs'_ran])
          · obtain ⟨t, ht⟩ := V.2.1
            let t' := mul (mul dU t) rV
            have ht' : t' ∈ V.1 := V.2.2.2.2 t ht dU rV hdV hrV
            have ht'_ran : relRan (θ t') = ranSet V.1 := (hClosed_dr V t ht dU rV hdV hrV).2
            have hmem : mul t' (inv b) ∈ W0 :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht')
            exact (Set.biInter_subset_of_mem hmem).trans (by
              rw [hMul, hInv, relRan_comp_eq_relRan_relRan_comp, ht'_ran])
        · refine Set.subset_iInter fun w ↦ Set.subset_iInter fun hw ↦ ?_
          rcases Finset.mem_union.mp hw with hwU | hwV
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwU
            have hsub : ranSet U.1 ⊆ relRan (θ s) := Set.biInter_subset_of_mem hs
            exact Set.inter_subset_left.trans
              ((relRan_mono (relComp_mono hsub Set.Subset.rfl)).trans
                (by rw [hMul, ← relRan_comp_eq_relRan_relRan_comp]))
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwV
            have hsub : ranSet V.1 ⊆ relRan (θ t) := Set.biInter_subset_of_mem ht
            exact Set.inter_subset_right.trans
              ((relRan_mono (relComp_mono hsub Set.Subset.rfl)).trans
                (by rw [hMul, hInv, ← relRan_comp_eq_relRan_relRan_comp]))
      let Wgen : Finset S := W0.image (fun w ↦ mul (mul dU w) rW0)
      let W : Finset S := upClosure Wgen
      -- Show every generator `dU ; w ; rW0` has domain `domSet U.1` and range `ranSet W0`.
      have hgen_dom : ∀ w ∈ W0, relDom (θ (mul (mul dU w) rW0)) = domSet U.1 := by
        intro w hw
        apply Set.Subset.antisymm
        · rw [hMul, hMul, SetRel.comp_assoc, hdU]
          exact (relDom_comp_subset_left _ _).trans (by
            rintro ⟨x, y⟩ h
            rw [mem_relDom_iff] at h
            rcases h with ⟨rfl, z, hxz⟩
            have heq : x = z := hdomSet_sub_id U.2.1 hxz
            subst heq; exact hxz)
        · rintro ⟨x, y⟩ hxy
          have hx_eq : x = y := hdomSet_sub_id U.2.1 hxy
          subst hx_eq
          rcases Finset.mem_union.mp hw with hwU | hwV
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwU
            let s' := mul (mul dU s) rU
            have hs' : s' ∈ U.1 := U.2.2.2.2 s hs dU rU hdU hrU
            have hs'_ab : mul s' (mul a b) ∈ V.1 := hUV.1 s' hs'
            have hdom_t := (hClosed_dr V _ hs'_ab dU rV hdV hrV).1
            have hx_t : (x, x) ∈ relDom (θ (mul (mul dU (mul s' (mul a b))) rV)) := by
              rw [hdom_t, ← hdUV]; exact hxy
            obtain ⟨z, hxz⟩ := mem_relDom_diag_iff.mp hx_t
            rw [hMul (mul dU _), hMul dU, hMul s', hMul a, hdU, hrV] at hxz
            rcases hxz with ⟨z₁, ⟨x₁, hxx₁, ⟨w₁, hx₁w₁, ⟨y₁, hw₁y₁, hy₁z₁⟩⟩⟩, hz₁z⟩
            have h1 : x = x₁ := hdomSet_sub_id U.2.1 hxx₁
            have h2 : z₁ = z := hranSet_sub_id V.2.1 hz₁z
            subst x₁; subst z₁
            have hw₁_ran : (w₁, w₁) ∈ ranSet U.1 := by
              rw [← (hClosed_dr U s hs dU rU hdU hrU).2, mem_relRan_diag_iff]
              exact ⟨x, hx₁w₁⟩
            have hy₁_r0 : (y₁, y₁) ∈ ranSet W0 := by
              rw [hrW0_eq]
              exact ⟨mem_relRan_diag_iff.mpr ⟨w₁, w₁, hw₁_ran, hw₁y₁⟩,
                mem_relRan_diag_iff.mpr ⟨z, z, hz₁z, hy₁z₁⟩⟩
            have hxw₁ : (x, w₁) ∈ θ s := by
              rw [hMul, hMul, hdU, hrU] at hx₁w₁
              exact subid_comp_subset_right (hdomSet_sub_id U.2.1)
                (comp_subid_subset_left (hranSet_sub_id U.2.1) hx₁w₁)
            rw [mem_relDom_diag_iff, hMul, hMul, hMul, hdU, hrW0]
            exact ⟨y₁, y₁, ⟨x, hxx₁, w₁, hxw₁, hw₁y₁⟩, hy₁_r0⟩
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwV
            let t' := mul (mul dU t) rV
            have ht' : t' ∈ V.1 := V.2.2.2.2 t ht dU rV hdV hrV
            have ht'_ab : mul t' (inv (mul a b)) ∈ U.1 := hUV.2 t' ht'
            have hdom_s := (hClosed_dr U _ ht'_ab dU rU hdU hrU).1
            have hx_s : (x, x) ∈ relDom (θ (mul (mul dU (mul t' (inv (mul a b)))) rU)) := by
              rw [hdom_s]; exact hxy
            obtain ⟨z, hxz⟩ := mem_relDom_diag_iff.mp hx_s
            rw [hinv_ab, hMul (mul dU _), hMul dU, hMul t', hMul (inv b), hInv, hInv, hdU,
              hrU] at hxz
            rcases hxz with ⟨z₁, ⟨x₁, hxx₁, ⟨w₁, hx₁w₁, ⟨y₁, hw₁y₁, hy₁z₁⟩⟩⟩, hz₁z⟩
            have h1 : x = x₁ := hdomSet_sub_id U.2.1 hxx₁
            have h2 : z₁ = z := hranSet_sub_id U.2.1 hz₁z
            subst x₁; subst z₁
            have hw₁_ran : (w₁, w₁) ∈ ranSet V.1 := by
              rw [← (hClosed_dr V t ht dU rV hdV hrV).2, mem_relRan_diag_iff]
              exact ⟨x, hx₁w₁⟩
            have hy₁_r0 : (y₁, y₁) ∈ ranSet W0 := by
              rw [hrW0_eq]
              exact ⟨mem_relRan_diag_iff.mpr ⟨z, z, hz₁z, hy₁z₁⟩,
                mem_relRan_diag_iff.mpr ⟨w₁, w₁, hw₁_ran, hw₁y₁⟩⟩
            have hxw₁ : (x, w₁) ∈ θ t := by
              rw [hMul, hMul, hdV, hrV] at hx₁w₁
              exact subid_comp_subset_right (hdomSet_sub_id V.2.1)
                (comp_subid_subset_left (hranSet_sub_id V.2.1) hx₁w₁)
            rw [mem_relDom_diag_iff, hMul, hMul, hMul, hInv, hdU, hrW0]
            exact ⟨y₁, y₁, ⟨x, hxx₁, w₁, hxw₁, hw₁y₁⟩, hy₁_r0⟩
      have hgen_ran : ∀ w ∈ W0, relRan (θ (mul (mul dU w) rW0)) = ranSet W0 := by
        intro w hw
        apply Set.Subset.antisymm
        · rw [hMul, hMul, hrW0]
          exact (relRan_comp_subset_right _ _).trans (by
            rintro ⟨x, y⟩ h
            rw [mem_relRan_iff] at h
            rcases h with ⟨rfl, z, hzx⟩
            have heq : z = x := hranSet_sub_id hW0_ne hzx
            subst heq; exact hzx)
        · rintro ⟨y, y'⟩ hyy'
          have hy_eq : y = y' := hranSet_sub_id hW0_ne hyy'
          subst hy_eq
          have hy_both := hyy'
          rw [hrW0_eq] at hy_both
          rcases Finset.mem_union.mp hw with hwU | hwV
          · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwU
            obtain ⟨v, v', hvv', hv'y⟩ := mem_relRan_diag_iff.mp hy_both.1
            have hv_eq : v = v' := hranSet_sub_id U.2.1 hvv'
            subst v'
            have hv_ran : (v, v) ∈ relRan (θ (mul (mul dU s) rU)) := by
              rw [(hClosed_dr U s hs dU rU hdU hrU).2]; exact hvv'
            obtain ⟨x, hxv⟩ := mem_relRan_diag_iff.mp hv_ran
            rw [hMul, hMul, hdU, hrU] at hxv
            rcases hxv with ⟨v₂, ⟨x₁, hxx₁, hx₁v₂⟩, hv₂v⟩
            have h1 : x = x₁ := hdomSet_sub_id U.2.1 hxx₁
            have h2 : v₂ = v := hranSet_sub_id U.2.1 hv₂v
            subst x₁; subst v₂
            rw [mem_relRan_diag_iff, hMul, hMul, hMul, hdU, hrW0]
            exact ⟨x, y, ⟨x, hxx₁, v, hx₁v₂, hv'y⟩, hyy'⟩
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwV
            obtain ⟨v, v', hvv', hv'y⟩ := mem_relRan_diag_iff.mp hy_both.2
            have hv_eq : v = v' := hranSet_sub_id V.2.1 hvv'
            subst v'
            have hv_ran : (v, v) ∈ relRan (θ (mul (mul dU t) rV)) := by
              rw [(hClosed_dr V t ht dU rV hdV hrV).2]; exact hvv'
            obtain ⟨x, hxv⟩ := mem_relRan_diag_iff.mp hv_ran
            rw [hMul, hMul, hdV, hrV] at hxv
            rcases hxv with ⟨v₂, ⟨x₁, hxx₁, hx₁v₂⟩, hv₂v⟩
            have h1 : x = x₁ := hdomSet_sub_id V.2.1 hxx₁
            have h2 : v₂ = v := hranSet_sub_id V.2.1 hv₂v
            subst x₁; subst v₂
            rw [mem_relRan_diag_iff, hMul, hMul, hMul, hInv, hdU, hrW0]
            exact ⟨x, y, ⟨x, hdUV ▸ hxx₁, v, hx₁v₂, hv'y⟩, hyy'⟩
      have hdomW : domSet W = domSet U.1 := by
        apply Set.Subset.antisymm
        · obtain ⟨w, hw⟩ := hW0_ne
          have hmem : mul (mul dU w) rW0 ∈ W :=
            hmem_upClosure.mpr ⟨_, Finset.mem_image_of_mem _ hw, Set.Subset.rfl⟩
          exact (Set.biInter_subset_of_mem hmem).trans (hgen_dom w hw).subset
        · refine Set.subset_iInter fun u ↦ Set.subset_iInter fun hu ↦ ?_
          obtain ⟨g, hg, hgu⟩ := hmem_upClosure.mp hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
          exact (hgen_dom w hw).symm.subset.trans (relDom_mono hgu)
      have hranW : ranSet W = ranSet W0 := by
        apply Set.Subset.antisymm
        · obtain ⟨w, hw⟩ := hW0_ne
          have hmem : mul (mul dU w) rW0 ∈ W :=
            hmem_upClosure.mpr ⟨_, Finset.mem_image_of_mem _ hw, Set.Subset.rfl⟩
          exact (Set.biInter_subset_of_mem hmem).trans (hgen_ran w hw).subset
        · refine Set.subset_iInter fun u ↦ Set.subset_iInter fun hu ↦ ?_
          obtain ⟨g, hg, hgu⟩ := hmem_upClosure.mp hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
          exact (hgen_ran w hw).symm.subset.trans (relRan_mono hgu)
      have hW_closed : IsClosed W := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · obtain ⟨w, hw⟩ := hW0_ne
          exact ⟨mul (mul dU w) rW0,
            hmem_upClosure.mpr ⟨_, Finset.mem_image_of_mem _ hw, Set.Subset.rfl⟩⟩
        · intro u hu hzero
          have hdom_empty : domSet W = ∅ :=
            Set.subset_empty_iff.mp ((Set.biInter_subset_of_mem hu).trans (by rw [hzero]; simp))
          rw [hdomW] at hdom_empty
          obtain ⟨s, hs⟩ := U.2.1
          have hs' := (hClosed_dr U s hs dU rU hdU hrU).1
          rw [hdom_empty, relDom_eq_empty_iff] at hs'
          exact U.2.2.1 _ (U.2.2.2.2 s hs dU rU hdU hrU) hs'
        · intro u hu t hut
          obtain ⟨g, hg, hgu⟩ := hmem_upClosure.mp hu
          exact hmem_upClosure.mpr ⟨g, hg, hgu.trans hut⟩
        · intro u hu dW rW hdW hrW
          obtain ⟨g, hg, hgu⟩ := hmem_upClosure.mp hu
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
          refine hmem_upClosure.mpr ⟨mul (mul dU w) rW0, Finset.mem_image_of_mem _ hw, ?_⟩
          rw [hMul (mul dW u), hMul dW, hdW, hrW, hdomW, hranW]
          have hidem : domSet U.1 ○ θ (mul (mul dU w) rW0) ○ ranSet W0 =
              θ (mul (mul dU w) rW0) := by
            rw [← hgen_dom w hw, relDom_comp_self, ← hgen_ran w hw, comp_relRan_self]
          rw [← hidem]
          exact relComp_mono (relComp_mono Set.Subset.rfl hgu) Set.Subset.rfl
      refine ⟨⟨W, hW_closed⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · -- `U ; a ⊆ W`
        intro s hs
        have hmem : mul s a ∈ W0 := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hs)
        refine hmem_upClosure.mpr ⟨mul (mul dU (mul s a)) rW0,
          Finset.mem_image_of_mem _ hmem, ?_⟩
        rw [hMul, hMul, hdU, hrW0]
        exact (comp_subid_subset_left (hranSet_sub_id hW0_ne)).trans
          (subid_comp_subset_right (hdomSet_sub_id U.2.1))
      · -- `W ; a⁻¹ ⊆ U`
        intro u hu
        obtain ⟨g, hg, hgu⟩ := hmem_upClosure.mp hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
        refine U.2.2.2.1 (mul (mul (mul dU w) rW0) (inv a)) ?_ (mul u (inv a))
          (by rw [hMul (mul (mul dU w) rW0), hMul u]; exact relComp_mono hgu Set.Subset.rfl)
        rcases Finset.mem_union.mp hw with hwU | hwV
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwU
          let s' := mul (mul dU s) rU
          have hs' : s' ∈ U.1 := U.2.2.2.2 s hs dU rU hdU hrU
          refine U.2.2.2.1 s' hs' _ ?_
          rintro ⟨x, v⟩ hxv
          rw [hMul, hMul, hdU, hrU] at hxv
          rcases hxv with ⟨v₁, ⟨x₁, hxx₁, hx₁v₁⟩, hv₁v⟩
          have h1 : x = x₁ := hdomSet_sub_id U.2.1 hxx₁
          have h2 : v₁ = v := hranSet_sub_id U.2.1 hv₁v
          subst x₁; subst v₁
          -- Obtain `(z, y)` witnessing `(v, v) ∈ ranSet U.1 ⊆ relRan (ranSet V.1 ○ b⁻¹ ○ a⁻¹)`.
          obtain ⟨t, ht⟩ := V.2.1
          let t' := mul (mul dU t) rV
          have ht' : t' ∈ V.1 := V.2.2.2.2 t ht dU rV hdV hrV
          have hv_sub : (v, v) ∈ relRan (θ (mul t' (inv (mul a b)))) :=
            Set.biInter_subset_of_mem (hUV.2 t' ht') hv₁v
          rw [hinv_ab, hMul t', hMul (inv b), hInv, hInv, relRan_comp_eq_relRan_relRan_comp,
            (hClosed_dr V t ht dU rV hdV hrV).2] at hv_sub
          obtain ⟨z, z₁, hz, ⟨y, hzy, hyv⟩⟩ := mem_relRan_diag_iff.mp hv_sub
          have hz_eq : z = z₁ := hranSet_sub_id V.2.1 hz
          subst z₁
          have hy_r0 : (y, y) ∈ ranSet W0 := by
            rw [hrW0_eq]
            exact ⟨mem_relRan_diag_iff.mpr ⟨v, v, hv₁v, hyv⟩,
              mem_relRan_diag_iff.mpr ⟨z, z, hz, hzy⟩⟩
          rw [hMul, hMul, hMul, hMul, hdU, hrW0, hInv]
          exact ⟨y, ⟨y, ⟨x, hxx₁, v, hx₁v₁, hyv⟩, hy_r0⟩, hyv⟩
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwV
          let t' := mul (mul dU t) rV
          have ht' : t' ∈ V.1 := V.2.2.2.2 t ht dU rV hdV hrV
          let s_mem := mul (mul dU (mul t' (inv (mul a b)))) rU
          have hs_mem : s_mem ∈ U.1 := U.2.2.2.2 _ (hUV.2 t' ht') dU rU hdU hrU
          refine U.2.2.2.1 s_mem hs_mem _ ?_
          rintro ⟨x, z⟩ hxz
          dsimp only [s_mem] at hxz
          rw [hinv_ab, hMul (mul dU _), hMul dU, hMul t', hMul (inv b), hInv, hInv, hdU, hrU] at hxz
          rcases hxz with ⟨z₁, ⟨x₁, hxx₁, ⟨v, hx₁v, ⟨y, hvy, hyz₁⟩⟩⟩, hz₁z⟩
          have h1 : x = x₁ := hdomSet_sub_id U.2.1 hxx₁
          have h2 : z₁ = z := hranSet_sub_id U.2.1 hz₁z
          subst x₁; subst z₁
          have hv_ran : (v, v) ∈ ranSet V.1 := by
            rw [← (hClosed_dr V t ht dU rV hdV hrV).2, mem_relRan_diag_iff]
            exact ⟨x, hx₁v⟩
          have hy_r0 : (y, y) ∈ ranSet W0 := by
            rw [hrW0_eq]
            exact ⟨mem_relRan_diag_iff.mpr ⟨z, z, hz₁z, hyz₁⟩,
              mem_relRan_diag_iff.mpr ⟨v, v, hv_ran, hvy⟩⟩
          have hxv : (x, v) ∈ θ t := by
            rw [hMul, hMul, hdV, hrV] at hx₁v
            exact subid_comp_subset_right (hdomSet_sub_id V.2.1)
              (comp_subid_subset_left (hranSet_sub_id V.2.1) hx₁v)
          rw [hMul, hMul, hMul, hMul, hInv, hInv, hdU, hrW0]
          exact ⟨y, ⟨y, ⟨x, hxx₁, v, hxv, hvy⟩, hy_r0⟩, hyz₁⟩
      · -- `W ; b ⊆ V` (symmetric to `W ; a⁻¹ ⊆ U`)
        intro u hu
        obtain ⟨g, hg, hgu⟩ := hmem_upClosure.mp hu
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hg
        refine V.2.2.2.1 (mul (mul (mul dU w) rW0) b) ?_ (mul u b)
          (by rw [hMul (mul (mul dU w) rW0), hMul u]; exact relComp_mono hgu Set.Subset.rfl)
        rcases Finset.mem_union.mp hw with hwU | hwV
        · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hwU
          let s' := mul (mul dU s) rU
          have hs' : s' ∈ U.1 := U.2.2.2.2 s hs dU rU hdU hrU
          let t_mem := mul (mul dU (mul s' (mul a b))) rV
          have ht_mem : t_mem ∈ V.1 := V.2.2.2.2 _ (hUV.1 s' hs') dU rV hdV hrV
          refine V.2.2.2.1 t_mem ht_mem _ ?_
          rintro ⟨x, z⟩ hxz
          dsimp only [t_mem] at hxz
          rw [hMul (mul dU _), hMul dU, hMul s', hMul a, hdV, hrV] at hxz
          rcases hxz with ⟨z₁, ⟨x₁, hxx₁, ⟨v, hx₁v, ⟨y, hvy, hyz₁⟩⟩⟩, hz₁z⟩
          have h1 : x = x₁ := hdomSet_sub_id V.2.1 hxx₁
          have h2 : z₁ = z := hranSet_sub_id V.2.1 hz₁z
          subst x₁; subst z₁
          have hv_ran : (v, v) ∈ ranSet U.1 := by
            rw [← (hClosed_dr U s hs dU rU hdU hrU).2, mem_relRan_diag_iff]
            exact ⟨x, hx₁v⟩
          have hy_r0 : (y, y) ∈ ranSet W0 := by
            rw [hrW0_eq]
            exact ⟨mem_relRan_diag_iff.mpr ⟨v, v, hv_ran, hvy⟩,
              mem_relRan_diag_iff.mpr ⟨z, z, hz₁z, hyz₁⟩⟩
          have hxv : (x, v) ∈ θ s := by
            rw [hMul, hMul, hdU, hrU] at hx₁v
            exact subid_comp_subset_right (hdomSet_sub_id U.2.1)
              (comp_subid_subset_left (hranSet_sub_id U.2.1) hx₁v)
          rw [hMul, hMul, hMul, hMul, hdU, hrW0]
          exact ⟨y, ⟨y, ⟨x, hdUV ▸ hxx₁, v, hxv, hvy⟩, hy_r0⟩, hyz₁⟩
        · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hwV
          let t' := mul (mul dU t) rV
          have ht' : t' ∈ V.1 := V.2.2.2.2 t ht dU rV hdV hrV
          refine V.2.2.2.1 t' ht' _ ?_
          rintro ⟨x, v⟩ hxv
          rw [hMul, hMul, hdV, hrV] at hxv
          rcases hxv with ⟨v₁, ⟨x₁, hxx₁, hx₁v₁⟩, hv₁v⟩
          have h1 : x = x₁ := hdomSet_sub_id V.2.1 hxx₁
          have h2 : v₁ = v := hranSet_sub_id V.2.1 hv₁v
          subst x₁; subst v₁
          obtain ⟨s, hs⟩ := U.2.1
          let s' := mul (mul dU s) rU
          have hs' : s' ∈ U.1 := U.2.2.2.2 s hs dU rU hdU hrU
          have hv_sub : (v, v) ∈ relRan (θ (mul s' (mul a b))) :=
            Set.biInter_subset_of_mem (hUV.1 s' hs') hv₁v
          rw [hMul s', hMul a, relRan_comp_eq_relRan_relRan_comp,
            (hClosed_dr U s hs dU rU hdU hrU).2] at hv_sub
          obtain ⟨z, z₁, hz, ⟨y, hzy, hyv⟩⟩ := mem_relRan_diag_iff.mp hv_sub
          have hz_eq : z = z₁ := hranSet_sub_id U.2.1 hz
          subst z₁
          have hy_r0 : (y, y) ∈ ranSet W0 := by
            rw [hrW0_eq]
            exact ⟨mem_relRan_diag_iff.mpr ⟨z, z, hz, hzy⟩,
              mem_relRan_diag_iff.mpr ⟨v, v, hv₁v, hyv⟩⟩
          rw [hMul, hMul, hMul, hMul, hdU, hrW0, hInv]
          exact ⟨y, ⟨y, ⟨x, hdUV ▸ hxx₁, v, hx₁v₁, hyv⟩, hy_r0⟩, hyv⟩
      · -- `V ; b⁻¹ ⊆ W`
        intro t ht
        have hmem : mul t (inv b) ∈ W0 := Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
        refine hmem_upClosure.mpr ⟨mul (mul dU (mul t (inv b))) rW0,
          Finset.mem_image_of_mem _ hmem, ?_⟩
        rw [hMul, hMul, hdU, hrW0]
        exact (comp_subid_subset_left (hranSet_sub_id hW0_ne)).trans
          (subid_comp_subset_right (hdomSet_sub_id U.2.1))
    · rintro ⟨W, ⟨hUW, hWU⟩, ⟨hWV, hVW⟩⟩
      refine ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩
      · rw [← hmul_assoc]
        exact hWV _ (hUW s hs)
      · rw [hinv_ab, ← hmul_assoc]
        exact hWU _ (hVW t ht)
  -- Preservation of optional `0` and `1'` on `rho`.
  have hrho_zero : ∀ h : .zero ∈ τ, rho (A.zero h) = ∅ := by
    intro h
    ext ⟨U, V⟩
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hUV, _⟩
    obtain ⟨s, hs⟩ := U.2.1
    have hmem := hUV s hs
    have hzero : θ (mul s (A.zero h)) = ∅ := by
      rw [hMul, θ.coe_zero h]
      ext ⟨x, y⟩
      simp
    exact V.2.2.1 _ hmem hzero
  have hrho_id : ∀ h : .id ∈ τ, rho (A.id h) = SetRel.id := by
    intro h
    have hmul_id : ∀ s : S, mul s (A.id h) = s := fun s ↦
      θ.coe_injective (by rw [hMul, θ.coe_id h, SetRel.comp_id])
    have hinv_id : inv (A.id h) = A.id h :=
      θ.coe_injective (by rw [hInv, θ.coe_id h, SetRel.inv_id])
    ext ⟨U, V⟩
    simp only [rho, Set.mem_ofPred_eq, SetRel.mem_id, hinv_id, hmul_id]
    constructor
    · rintro ⟨hUV, hVU⟩
      exact Subtype.ext (Finset.Subset.antisymm hUV hVU)
    · rintro rfl
      exact ⟨fun _ hs ↦ hs, fun _ ht ↦ ht⟩
  -- Branch on whether `1 ∈ τ` (`top` universal relation).
  by_cases hTopMem : .top ∈ τ
  · -- When `1 ∈ τ`, `rho (A.top hTopMem)` is an equivalence relation on `G` containing every
    -- `rho a`, and the finite Cartesian product over its equivalence classes yields a square
    -- finite representation (`1 ↦ Set.univ`).
    let one : S := A.top hTopMem
    have hone : θ one = Set.univ := θ.coe_top hTopMem
    have hone_ne : θ one ≠ ∅ := by
      rw [hone]
      intro h
      obtain ⟨x₀⟩ := hXempty
      have : (x₀, x₀) ∈ (Set.univ : SetRel X X) := trivial
      rw [h] at this
      exact this
    have hG_ne : Nonempty G := ⟨⟨upClosure {one}, hup_singleton_closed one hone_ne⟩⟩
    have hrho_sub_one : ∀ a : S, rho a ⊆ rho one := fun a ↦
      hrho_mono (by rw [hone]; exact Set.subset_univ _)
    have hone_refl : ∀ U : G, (U, U) ∈ rho one := by
      intro U
      have hinv1 : inv one = one := θ.coe_injective (by rw [hInv, hone, SetRel.inv_univ])
      have hU1 : ∀ s ∈ U.1, mul s one ∈ U.1 := by
        intro s hs
        refine U.2.2.2.1 s hs (mul s one) ?_
        rw [hMul, hone]
        intro ⟨x, y⟩ hxy
        exact ⟨y, hxy, trivial⟩
      exact ⟨hU1, fun s hs ↦ by rw [hinv1]; exact hU1 s hs⟩
    have hone_symm : ∀ {U V : G}, (U, V) ∈ rho one → (V, U) ∈ rho one := by
      intro U V h
      have hinv1 : inv one = one := θ.coe_injective (by rw [hInv, hone, SetRel.inv_univ])
      have h' : (U, V) ∈ (rho one).inv := by rw [← hrho_conv, hinv1]; exact h
      exact h'
    have hone_trans : ∀ {U V W : G}, (U, V) ∈ rho one → (V, W) ∈ rho one → (U, W) ∈ rho one := by
      intro U V W hUV hVW
      have h11 : mul one one = one := θ.coe_injective (by
        rw [hMul, hone]
        ext ⟨x, y⟩
        obtain ⟨z₀⟩ := hXempty
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨z₀, trivial, trivial⟩⟩)
      rw [← h11, hrho_comp]
      exact ⟨V, hUV, hVW⟩
    let setoid1 : Setoid G :=
      { r := fun U V ↦ (U, V) ∈ rho one
        iseqv := ⟨hone_refl, fun h ↦ hone_symm h, fun h₁ h₂ ↦ hone_trans h₁ h₂⟩ }
    let Q := Quotient setoid1
    have hQ_fin : Finite Q := inferInstance
    have hQ_ne : Nonempty Q := ⟨Quotient.mk setoid1 (Classical.arbitrary G)⟩
    let C (q : Q) : Type u := {U : G // Quotient.mk setoid1 U = q}
    let Y : Type u := ∀ q : Q, C q
    have hY_fin : Finite Y := by
      have : Fintype Q := Fintype.ofFinite Q
      have : ∀ q : Q, Fintype (C q) := fun _ ↦ Fintype.ofFinite _
      exact Finite.of_fintype Y
    let rhoProd (a : S) : SetRel Y Y :=
      {(f, g) | ∀ q : Q, ((f q).1, (g q).1) ∈ rho a}
    have hrhoProd_le_iff : ∀ a b : S, θ a ⊆ θ b ↔ rhoProd a ⊆ rhoProd b := by
      intro a b
      constructor
      · intro hab ⟨f, g⟩ hfg q
        exact hrho_mono hab (hfg q)
      · intro hsub
        by_contra hnot
        have ha_ne : θ a ≠ ∅ := fun h ↦ hnot (by rw [h]; exact Set.empty_subset _)
        have hnot_rho : ¬ (rho a ⊆ rho b) := fun h ↦ hnot (hrho_reflect h)
        have hex : ∃ U₀ V₀ : G, (U₀, V₀) ∈ rho a ∧ (U₀, V₀) ∉ rho b := by
          by_contra h
          push Not at h
          exact hnot_rho fun ⟨U, V⟩ hUV ↦ h U V hUV
        obtain ⟨U₀, V₀, hUV₀_a, hUV₀_nb⟩ := hex
        let q₀ : Q := Quotient.mk setoid1 U₀
        have hV₀_q : Quotient.mk setoid1 V₀ = q₀ :=
          Quotient.sound (hone_symm (hrho_sub_one a hUV₀_a))
        -- For every class `q : Q`, `1 ; a ; 1 = 1` ensures `rho a` is inhabited inside `C q`.
        have h1a1 : mul (mul one a) one = one := θ.coe_injective (by
          rw [hMul, hMul, hone]
          ext ⟨x, y⟩
          have ha_nonempty : (θ a).Nonempty := Set.nonempty_iff_ne_empty.mpr ha_ne
          obtain ⟨⟨u₀, v₀⟩, huv₀⟩ := ha_nonempty
          exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨v₀, ⟨u₀, trivial, huv₀⟩, trivial⟩⟩)
        have hclass_wit : ∀ q : Q, ∃ u v : C q, (u.1, v.1) ∈ rho a := by
          intro q
          obtain ⟨U, rfl⟩ := Quotient.exists_rep q
          have hUU : (U, U) ∈ rho (mul (mul one a) one) := by rw [h1a1]; exact hone_refl U
          rw [hrho_comp, hrho_comp] at hUU
          obtain ⟨V₁, ⟨U₁, hUU₁, hU₁V₁⟩, hV₁U⟩ := hUU
          have hU₁q : Quotient.mk setoid1 U₁ = Quotient.mk setoid1 U :=
            Quotient.sound (hone_symm hUU₁)
          have hV₁q : Quotient.mk setoid1 V₁ = Quotient.mk setoid1 U :=
            Quotient.sound hV₁U
          exact ⟨⟨U₁, hU₁q⟩, ⟨V₁, hV₁q⟩, hU₁V₁⟩
        let f : Y := fun q ↦
          if hq : q = q₀ then hq ▸ ⟨U₀, rfl⟩ else Classical.choose (hclass_wit q)
        let g : Y := fun q ↦
          if hq : q = q₀ then hq ▸ ⟨V₀, hV₀_q⟩ else
            Classical.choose (Classical.choose_spec (hclass_wit q))
        have hfg_a : (f, g) ∈ rhoProd a := by
          intro q
          dsimp only [f, g]
          by_cases hq : q = q₀
          · subst hq; simpa using hUV₀_a
          · simp only [hq, ↓reduceDIte]
            exact Classical.choose_spec (Classical.choose_spec (hclass_wit q))
        have hfg_b : (f, g) ∈ rhoProd b := hsub hfg_a
        have h0 := hfg_b q₀
        simp only [f, g, ↓reduceDIte] at h0
        exact hUV₀_nb h0
    refine ⟨Y, hY_fin, ⟨{
      toFun := rhoProd
      injective := fun a b hab ↦ θ.injective (Set.Subset.antisymm
        ((hrhoProd_le_iff a b).mpr hab.subset) ((hrhoProd_le_iff b a).mpr hab.symm.subset))
      map_zero := fun h ↦ by
        ext ⟨f, g⟩
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hfg
        obtain ⟨q₀⟩ := hQ_ne
        have h0 := hfg q₀
        rw [hrho_zero h] at h0
        exact h0
      map_top := fun h ↦ by
        ext ⟨f, g⟩
        simp only [Set.mem_univ, iff_true]
        intro q
        have hEq : Quotient.mk setoid1 (f q).1 = Quotient.mk setoid1 (g q).1 :=
          (f q).2.trans (g q).2.symm
        exact Quotient.exact hEq
      map_dom := fun h a ↦ by
        ext ⟨f, g⟩
        rw [mem_relDom_iff]
        constructor
        · intro hfg
          have hfg' : ∀ q : Q, (f q).1 = (g q).1 ∧ ∃ W : G, ((f q).1, W) ∈ rho a := by
            intro q
            have hq := hfg q
            change ((f q).1, (g q).1) ∈ rho (D a) at hq
            rw [hrho_dom a, mem_relDom_iff] at hq
            exact hq
          have heq : f = g := funext fun q ↦ Subtype.ext (hfg' q).1
          subst heq
          refine ⟨rfl, ?_⟩
          have hW : ∀ q : Q, ∃ W : C q, ((f q).1, W.1) ∈ rho a := by
            intro q
            obtain ⟨W, hW⟩ := (hfg' q).2
            have hWq : Quotient.mk setoid1 W = q :=
              (Quotient.sound (hone_symm (hrho_sub_one a hW))).trans (f q).2
            exact ⟨⟨W, hWq⟩, hW⟩
          exact ⟨fun q ↦ Classical.choose (hW q), fun q ↦ Classical.choose_spec (hW q)⟩
        · rintro ⟨rfl, h', hfh'⟩ q
          change ((f q).1, (f q).1) ∈ rho (D a)
          rw [hrho_dom a, mem_relDom_diag_iff]
          exact ⟨(h' q).1, hfh' q⟩
      map_ran := fun h a ↦ by
        ext ⟨f, g⟩
        rw [mem_relRan_iff]
        constructor
        · intro hfg
          have hfg' : ∀ q : Q, (f q).1 = (g q).1 ∧ ∃ W : G, (W, (g q).1) ∈ rho a := by
            intro q
            have hq := hfg q
            change ((f q).1, (g q).1) ∈ rho (R a) at hq
            rw [hrho_ran a, mem_relRan_iff] at hq
            exact hq
          have heq : f = g := funext fun q ↦ Subtype.ext (hfg' q).1
          subst heq
          refine ⟨rfl, ?_⟩
          have hW : ∀ q : Q, ∃ W : C q, (W.1, (f q).1) ∈ rho a := by
            intro q
            obtain ⟨W, hW⟩ := (hfg' q).2
            have hWq : Quotient.mk setoid1 W = q :=
              (Quotient.sound (hrho_sub_one a hW)).trans (f q).2
            exact ⟨⟨W, hWq⟩, hW⟩
          exact ⟨fun q ↦ Classical.choose (hW q), fun q ↦ Classical.choose_spec (hW q)⟩
        · rintro ⟨rfl, h', hh'f⟩ q
          change ((f q).1, (f q).1) ∈ rho (R a)
          rw [hrho_ran a, mem_relRan_diag_iff]
          exact ⟨(h' q).1, hh'f q⟩
      map_le := fun h a b ↦ (θ.map_le h a b).trans (hrhoProd_le_iff a b)
      map_id := fun h ↦ by
        ext ⟨f, g⟩
        simp only [rhoProd, Set.mem_ofPred_eq, hrho_id h, SetRel.mem_id]
        exact ⟨fun hfg ↦ funext fun q ↦ Subtype.ext (hfg q), fun hfg q ↦ by rw [hfg]⟩
      map_conv := fun h a ↦ by
        ext ⟨f, g⟩
        simp only [SetRel.mem_inv, rhoProd, Set.mem_ofPred_eq]
        refine forall_congr' fun q ↦ ?_
        change ((f q).1, (g q).1) ∈ rho (inv a) ↔ _
        rw [hrho_conv a, SetRel.mem_inv]
      map_comp := fun h a b ↦ by
        ext ⟨f, g⟩
        simp only [SetRel.mem_comp, rhoProd, Set.mem_ofPred_eq]
        constructor
        · intro hfg
          have hW : ∀ q : Q, ∃ W : C q, ((f q).1, W.1) ∈ rho a ∧ (W.1, (g q).1) ∈ rho b := by
            intro q
            have hq := hfg q
            change ((f q).1, (g q).1) ∈ rho (mul a b) at hq
            rw [hrho_comp a b] at hq
            obtain ⟨W, h1, h2⟩ := hq
            have hWq : Quotient.mk setoid1 W = q :=
              (Quotient.sound (hone_symm (hrho_sub_one a h1))).trans (f q).2
            exact ⟨⟨W, hWq⟩, h1, h2⟩
          exact ⟨fun q ↦ Classical.choose (hW q),
            fun q ↦ (Classical.choose_spec (hW q)).1,
            fun q ↦ (Classical.choose_spec (hW q)).2⟩
        · rintro ⟨h', h1, h2⟩ q
          change ((f q).1, (g q).1) ∈ rho (mul a b)
          rw [hrho_comp a b]
          exact ⟨(h' q).1, h1 q, h2 q⟩
    }⟩⟩
  · -- When `1 ∉ τ`, `rho` directly yields a finite representation on `G`.
    refine ⟨G, hG_fin, ⟨{
      toFun := rho
      injective := hrho_inj
      map_zero := hrho_zero
      map_top := fun h ↦ (hTopMem h).elim
      map_dom := fun _ a ↦ hrho_dom a
      map_ran := fun _ a ↦ hrho_ran a
      map_le := fun h a b ↦ (θ.map_le h a b).trans (hrho_le_iff a b)
      map_id := hrho_id
      map_conv := fun _ a ↦ hrho_conv a
      map_comp := fun _ a b ↦ hrho_comp a b
    }⟩⟩

/-- Proposition 1 (`prop:simclass`, `main.tex:515-526`): for every relation algebra reduct
signature `{D, R, ⌣, ;} ⊆ τ ⊆ {0, 1, D, R, ≤, 1', ⌣, ;}`, the representation class `R(τ)` has the
finite representation property. -/
theorem hasFRP_of_coreOps_subset {τ : Set RelOp} (hτ : coreOps ⊆ τ) : HasFRP.{u} τ := by
  intro S _ A hrep
  rcases hrep with ⟨X, ⟨θ⟩⟩
  exact exists_finite_reduct_rep hτ A θ

-- Non-degenerate witness for Proposition 1 (`hasFRP_of_coreOps_subset`): the full 16-element
-- relation algebra on `Fin 2` over the maximal signature `τ = Set.univ` satisfies
-- `coreOps ⊆ τ`, `Finite S`, `|S| ≥ 2`, `RelReductRepresentable`, and
-- `RelReductFinitelyRepresentable`.
example : ∃ (S : Type) (_ : Finite S) (A : RelReductStruct Set.univ S),
    (∃ a b : S, a ≠ b) ∧ coreOps ⊆ (Set.univ : Set RelOp) ∧
    RelReductRepresentable A ∧ RelReductFinitelyRepresentable A := by
  let A : RelReductStruct Set.univ (SetRel (Fin 2) (Fin 2)) :=
    { zero := fun _ ↦ ∅
      top := fun _ ↦ Set.univ
      dom := fun _ ↦ relDom
      ran := fun _ ↦ relRan
      le := fun _ ↦ (· ⊆ ·)
      id := fun _ ↦ SetRel.id
      conv := fun _ ↦ SetRel.inv
      comp := fun _ ↦ SetRel.comp }
  have hrep : RelReductRepresentable A :=
    ⟨Fin 2, ⟨{
      toFun := id
      injective := Function.injective_id
      map_zero := fun _ ↦ rfl
      map_top := fun _ ↦ rfl
      map_dom := fun _ _ ↦ rfl
      map_ran := fun _ _ ↦ rfl
      map_le := fun _ _ _ ↦ Iff.rfl
      map_id := fun _ ↦ rfl
      map_conv := fun _ _ ↦ rfl
      map_comp := fun _ _ _ ↦ rfl
    }⟩⟩
  classical
  have hfin : Finite (SetRel (Fin 2) (Fin 2)) :=
    @Finite.of_injective _ _ (Finite.of_fintype (Fin 2 → Fin 2 → Bool))
      (fun (R : SetRel (Fin 2) (Fin 2)) (i j : Fin 2) ↦ decide ((i, j) ∈ R))
      (fun R₁ R₂ h ↦ by
        ext ⟨i, j⟩
        simpa [decide_eq_decide] using congrFun (congrFun h i) j)
  have hsub : coreOps ⊆ (Set.univ : Set RelOp) := Set.subset_univ _
  refine ⟨SetRel (Fin 2) (Fin 2), hfin, A, ⟨∅, Set.univ, ?_⟩, hsub, hrep,
    @hasFRP_of_coreOps_subset Set.univ hsub (SetRel (Fin 2) (Fin 2)) hfin A hrep⟩
  intro h
  have : ((0 : Fin 2), (0 : Fin 2)) ∈ (∅ : SetRel (Fin 2) (Fin 2)) := h ▸ Set.mem_univ _
  exact this

end Papers.arxiv_2106_02709
