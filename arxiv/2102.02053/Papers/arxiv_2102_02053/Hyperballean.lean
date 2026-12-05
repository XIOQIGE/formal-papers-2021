module

public import PaperLib.Topology.Coarse.Hyperballean

import Mathlib.Order.Interval.Set.Infinite

/-!
# Hyperballean Helpers, Selectors, Discrete Coarse Spaces, and Large Asymorphisms

This module formalizes the Section 1 paper-specific notions and characterizations from Igor
Protasov,
*Selectors and orderings of coarse spaces* (`main.tex`,
arXiv:2102.02053), built directly on top of the canonical hyperballean, coarse-base, asymorphism,
and coarse-selector infrastructure (`CoarseSpace.Hyperballean`, `CoarseSpace.expRel`,
`CoarseSpace.IsBase`, `CoarseSpace.IsAsymorphism`, `CoarseSpace.IsSelector`,
`CoarseSpace.HasSelector`, `CoarseSpace.pairFamily`, `CoarseSpace.boundedFamily`) in
`PaperLib.Topology.Coarse.Hyperballean`.

## Main declarations

- **Hyperballean pair helper and reflexive-symmetric entourage characterization**:
  - `Papers.arxiv_2102_02053.pairSet`, `Papers.arxiv_2102_02053.pairSet_def`,
    `Papers.arxiv_2102_02053.coe_pairSet`, `Papers.arxiv_2102_02053.mem_pairSet_iff`,
    `Papers.arxiv_2102_02053.pairSet_comm`, `Papers.arxiv_2102_02053.pairSet_self`,
    `Papers.arxiv_2102_02053.map_pairSet`, `Papers.arxiv_2102_02053.pairSet_mem_pairFamily`.
  - `Papers.arxiv_2102_02053.isControlled_hyperballean_iff_refl_symm`: characterization of
    controlled relations on `CoarseSpace.Hyperballean X` via reflexive symmetric controlled
    entourages.
- **Selectors**:
  - `Papers.arxiv_2102_02053.isSelector_restrict`: restriction of `CoarseSpace.IsSelector` to
    subfamilies.
  - `Papers.arxiv_2102_02053.IsGlobalSelector`, `Papers.arxiv_2102_02053.AdmitsTwoSelector`,
    `Papers.arxiv_2102_02053.AdmitsBornologousSelector`,
    `Papers.arxiv_2102_02053.AdmitsGlobalSelector`,
    `Papers.arxiv_2102_02053.admitsGlobalSelector_iff_hasSelector_univ`, and the hierarchy
    implications (`AdmitsGlobalSelector.admitsBornologousSelector`,
    `AdmitsGlobalSelector.admitsTwoSelector`, `AdmitsBornologousSelector.admitsTwoSelector`).
- **Discrete coarse spaces and large asymorphic subspaces**:
  - `Papers.arxiv_2102_02053.IsDiscreteCoarse`,
    `Papers.arxiv_2102_02053.image_discreteEntourage`,
    `Papers.arxiv_2102_02053.isBase_ofBornology`,
    `Papers.arxiv_2102_02053.isDiscreteCoarse_ofBornology`,
    `Papers.arxiv_2102_02053.isDiscreteCoarse_iff_eq_ofBornology_toBornology`: characterization
    of discrete connected coarse spaces as bornological coarse spaces $X_{\mathcal{B}}$.
  - `Papers.arxiv_2102_02053.isCoarselyEquivalent_iff_exists_large_isAsymorphism`: equivalence
    of Roe's coarse equivalence with existence of coarsely dense asymorphic subspaces.
- **Witnesses on `ℕ`**:
  - `Papers.arxiv_2102_02053.isDiscreteCoarse_ofBornology_bot_nat`,
    `Papers.arxiv_2102_02053.not_isDiscreteCoarse_bot_nat`,
    `Papers.arxiv_2102_02053.not_isDiscreteCoarse_ofPseudoMetricSpace_nat`,
    `Papers.arxiv_2102_02053.isGlobalSelector_sInf_ofBornology_bot_nat`,
    `Papers.arxiv_2102_02053.admitsGlobalSelector_ofBornology_bot_nat`,
    `Papers.arxiv_2102_02053.admitsBornologousSelector_ofBornology_bot_nat`,
    `Papers.arxiv_2102_02053.admitsTwoSelector_ofBornology_bot_nat`,
    `Papers.arxiv_2102_02053.isAsymorphism_succ_range_nat`.

## Source correspondence

- Specification file: `main.tex` (Section 1,
  *Introduction and preliminaries*):
  - Large subspaces, asymorphisms, and coarse equivalence via large asymorphic subspaces:
    `Papers.arxiv_2102_02053.isCoarselyEquivalent_iff_exists_large_isAsymorphism` (on
    `CoarseSpace.IsAsymorphism`).
  - Hyperballean $(\exp X, \exp \mathcal{E})$ pair helper and reflexive-symmetric base:
    `Papers.arxiv_2102_02053.pairSet`,
    `Papers.arxiv_2102_02053.isControlled_hyperballean_iff_refl_symm` (on
    `CoarseSpace.Hyperballean` and `CoarseSpace.expRel`).
  - Selectors ($2$-selector, bornologous selector, global selector):
    `Papers.arxiv_2102_02053.isSelector_restrict`,
    `Papers.arxiv_2102_02053.IsGlobalSelector`, `Papers.arxiv_2102_02053.AdmitsTwoSelector`,
    `Papers.arxiv_2102_02053.AdmitsBornologousSelector`,
    `Papers.arxiv_2102_02053.AdmitsGlobalSelector`.
  - Discrete coarse spaces and bornological coarse spaces $X_{\mathcal{B}}$:
    `Papers.arxiv_2102_02053.IsDiscreteCoarse`,
    `Papers.arxiv_2102_02053.image_discreteEntourage`,
    `Papers.arxiv_2102_02053.isBase_ofBornology`,
    `Papers.arxiv_2102_02053.isDiscreteCoarse_ofBornology`,
    `Papers.arxiv_2102_02053.isDiscreteCoarse_iff_eq_ofBornology_toBornology`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_02053

open Set Function
open scoped SetRel
open CoarseSpace

section PairHelper

variable {X Y : Type*}

/-- The unordered pair `{x, y}` as an element of `Hyperballean X`. -/
@[expose] def pairSet (x y : X) : Hyperballean X :=
  ⟨{x, y}, Set.insert_nonempty x {y}⟩

/-- Definitional unfolding of `pairSet`. -/
theorem pairSet_def (x y : X) : pairSet x y = ⟨{x, y}, Set.insert_nonempty x {y}⟩ := rfl

@[simp, grind =] theorem coe_pairSet (x y : X) : (pairSet x y : Set X) = {x, y} := rfl

@[simp, grind =] theorem mem_pairSet_iff {x y z : X} : z ∈ pairSet x y ↔ z = x ∨ z = y :=
  Set.mem_insert_iff.trans (or_congr_right Set.mem_singleton_iff)

/-- Symmetry of `pairSet`. -/
theorem pairSet_comm (x y : X) : pairSet x y = pairSet y x := by
  ext z; simp [or_comm]

@[simp] theorem pairSet_self (x : X) : pairSet x x = Hyperballean.singleton x := by
  ext z; simp

@[simp] theorem map_pairSet (f : X → Y) (x y : X) :
    Hyperballean.map f (pairSet x y) = pairSet (f x) (f y) := by
  apply Hyperballean.coe_injective
  simp [Set.image_insert_eq]

/-- Every pair `{x, y}` with `x ≠ y` belongs to `CoarseSpace.pairFamily X`. -/
theorem pairSet_mem_pairFamily {x y : X} (hne : x ≠ y) : pairSet x y ∈ pairFamily X :=
  mem_pairFamily_iff.mpr (Set.encard_pair hne)

end PairHelper

section HyperballeanControlled

/-- Controlled relations on `Hyperballean X` are precisely those bounded by `expRel E` for some
reflexive, symmetric, controlled entourage `E` on `X`. -/
theorem isControlled_hyperballean_iff_refl_symm {X : Type*} [CoarseSpace X]
    {R : SetRel (Hyperballean X) (Hyperballean X)} :
    IsControlled R ↔ ∃ E : SetRel X X, IsControlled E ∧ E.IsRefl ∧ E.IsSymm ∧ R ⊆ expRel E :=
  ⟨fun hR ↦ by
    rcases isControlled_hyperballean_iff.mp hR with ⟨E₀, hE₀, hsub⟩
    refine ⟨SetRel.id ∪ E₀ ∪ E₀.inv, hE₀.symm_refl_superset, isRefl_id_union_inv E₀,
      isSymm_id_union_inv E₀, hsub.trans (expRel_mono ?_)⟩
    exact subset_union_right.trans subset_union_left,
    fun ⟨E, hE, _, _, hsub⟩ ↦ isControlled_hyperballean_iff.mpr ⟨E, hE, hsub⟩⟩

end HyperballeanControlled

section Selectors

variable {X : Type*} [CoarseSpace X]

/-- Restricting an `ℱ₂`-selector to a subfamily `ℱ₁ ⊆ ℱ₂` yields an `ℱ₁`-selector. -/
theorem isSelector_restrict {ℱ₁ ℱ₂ : Set (Hyperballean X)} {f : ℱ₂ → X}
    (hf : IsSelector ℱ₂ f) (hsub : ℱ₁ ⊆ ℱ₂) :
    IsSelector ℱ₁ (fun A : ℱ₁ ↦ f ⟨A.1, hsub A.2⟩) := by
  have hinc : IsBornologous (fun A : ℱ₁ ↦ (⟨A.1, hsub A.2⟩ : ℱ₂)) := fun R hR ↦ by
    rw [isControlled_subtype_iff] at hR ⊢
    rw [image_image]
    exact hR
  exact ⟨hf.isBornologous.comp hinc, fun A ↦ hf.mem ⟨A.1, hsub A.2⟩⟩

/-- A **global selector** on `X` is a bornologous map `f : Hyperballean X → X` with
`f A ∈ (A : Set X)` for every nonempty subset `A`. -/
def IsGlobalSelector (f : Hyperballean X → X) : Prop :=
  IsBornologous f ∧ ∀ A : Hyperballean X, f A ∈ (A : Set X)

/-- Definitional unfolding of `IsGlobalSelector`. -/
theorem isGlobalSelector_def (f : Hyperballean X → X) :
    IsGlobalSelector f ↔ IsBornologous f ∧ ∀ A : Hyperballean X, f A ∈ (A : Set X) := Iff.rfl

@[simp, grind =] theorem isGlobalSelector_iff {f : Hyperballean X → X} :
    IsGlobalSelector f ↔ IsBornologous f ∧ ∀ A : Hyperballean X, f A ∈ (A : Set X) := Iff.rfl

/-- Every global selector is bornologous. -/
theorem IsGlobalSelector.isBornologous {f : Hyperballean X → X} (hf : IsGlobalSelector f) :
    IsBornologous f := hf.1

/-- Every global selector picks an element of its input set. -/
theorem IsGlobalSelector.mem {f : Hyperballean X → X} (hf : IsGlobalSelector f)
    (A : Hyperballean X) : f A ∈ (A : Set X) := hf.2 A

/-- Restricting a global selector to any subfamily `ℱ ⊆ Hyperballean X` yields an `ℱ`-selector. -/
theorem IsGlobalSelector.isSelector {f : Hyperballean X → X} (hf : IsGlobalSelector f)
    (ℱ : Set (Hyperballean X)) : IsSelector ℱ (fun A : ℱ ↦ f A.1) :=
  ⟨hf.isBornologous.comp isBornologous_subtypeVal, fun A ↦ hf.mem A.1⟩

variable (X) in
/-- `X` **admits a 2-selector** if there exists a selector on `pairFamily X`. -/
abbrev AdmitsTwoSelector : Prop := HasSelector (pairFamily X)

variable (X) in
/-- `X` **admits a bornologous selector** if there exists a selector on `boundedFamily X`. -/
abbrev AdmitsBornologousSelector : Prop := HasSelector (boundedFamily X)

variable (X) in
/-- `X` **admits a global selector** if there exists a global selector `Hyperballean X → X`. -/
def AdmitsGlobalSelector : Prop := ∃ f : Hyperballean X → X, IsGlobalSelector f

/-- Definitional unfolding of `AdmitsGlobalSelector`. -/
theorem admitsGlobalSelector_def :
    AdmitsGlobalSelector X ↔ ∃ f : Hyperballean X → X, IsGlobalSelector f := Iff.rfl

@[simp, grind =] theorem admitsGlobalSelector_iff :
    AdmitsGlobalSelector X ↔ ∃ f : Hyperballean X → X, IsGlobalSelector f := Iff.rfl

/-- `X` admits a global selector iff `(Set.univ : Set (Hyperballean X))` admits a selector. -/
theorem admitsGlobalSelector_iff_hasSelector_univ :
    AdmitsGlobalSelector X ↔ HasSelector (Set.univ : Set (Hyperballean X)) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨fun A ↦ f A.1, hf.isSelector Set.univ⟩, fun ⟨g, hg⟩ ↦ ?_⟩
  let toUniv : Hyperballean X → ↥(Set.univ : Set (Hyperballean X)) := fun A ↦ ⟨A, mem_univ A⟩
  have htoUniv : IsBornologous toUniv := fun R hR ↦ by
    have heq : (fun p : Hyperballean X × Hyperballean X ↦
        Prod.map (Subtype.val : ↥(Set.univ : Set (Hyperballean X)) → Hyperballean X) Subtype.val
          (Prod.map toUniv toUniv p)) = id := by
      funext ⟨A, B⟩; rfl
    rw [isControlled_subtype_iff, image_image, heq, image_id]
    exact hR
  exact ⟨g ∘ toUniv, hg.isBornologous.comp htoUniv, fun A ↦ hg.mem (toUniv A)⟩

/-- Every space admitting a global selector admits a bornologous selector. -/
theorem AdmitsGlobalSelector.admitsBornologousSelector (h : AdmitsGlobalSelector X) :
    AdmitsBornologousSelector X :=
  let ⟨_, hf⟩ := h; ⟨_, hf.isSelector (boundedFamily X)⟩

/-- Every space admitting a bornologous selector admits a 2-selector. -/
theorem AdmitsBornologousSelector.admitsTwoSelector (h : AdmitsBornologousSelector X) :
    AdmitsTwoSelector X :=
  h.mono pairFamily_subset_boundedFamily

/-- Every space admitting a global selector admits a 2-selector. -/
theorem AdmitsGlobalSelector.admitsTwoSelector (h : AdmitsGlobalSelector X) :
    AdmitsTwoSelector X :=
  h.admitsBornologousSelector.admitsTwoSelector

end Selectors

section DiscreteCoarse

variable {X : Type*}

/-- A coarse space `X` is **discrete** if it is coarsely connected and every controlled relation
`E` acts within the diagonal outside some finitely coarsely bounded set `B`. -/
def IsDiscreteCoarse (X : Type*) [CoarseSpace X] : Prop :=
  IsConnected X ∧
    ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} ⊆ {x}

/-- Definitional unfolding of `IsDiscreteCoarse`. -/
theorem isDiscreteCoarse_def (X : Type*) [CoarseSpace X] :
    IsDiscreteCoarse X ↔
      IsConnected X ∧
        ∀ ⦃E : SetRel X X⦄, IsControlled E →
          ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} ⊆ {x} := Iff.rfl

@[simp, grind =] theorem isDiscreteCoarse_iff {X : Type*} [CoarseSpace X] :
    IsDiscreteCoarse X ↔
      IsConnected X ∧
        ∀ ⦃E : SetRel X X⦄, IsControlled E →
          ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} ⊆ {x} := Iff.rfl

/-- Every discrete coarse space is coarsely connected. -/
theorem IsDiscreteCoarse.isConnected [CoarseSpace X] (h : IsDiscreteCoarse X) : IsConnected X :=
  h.1

/-- In a discrete coarse space, every controlled relation is diagonal outside a bounded set. -/
theorem IsDiscreteCoarse.exists_isBounded_image_subset [CoarseSpace X] (h : IsDiscreteCoarse X)
    {E : SetRel X X} (hE : IsControlled E) :
    ∃ B : Set X, IsBounded B ∧ ∀ x ∉ B, E.image {x} ⊆ {x} := h.2 hE

/-- For the bornological entourage `E_B = SetRel.id ∪ B ×ˢ B`, the cross-section `E_B[{x}]` equals
`B` when `x ∈ B` and `{x}` when `x ∉ B`. -/
theorem image_discreteEntourage (B : Set X) (x : X) [Decidable (x ∈ B)] :
    (SetRel.id ∪ B ×ˢ B).image {x} = if x ∈ B then B else {x} := by
  ext y
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, Set.mem_union, SetRel.mem_id,
    Set.mem_prod]
  split_ifs with hx
  · exact ⟨fun h ↦ h.elim (fun hxy ↦ hxy ▸ hx) fun hB ↦ hB.2, fun hy ↦ Or.inr ⟨hx, hy⟩⟩
  · exact ⟨fun h ↦ h.elim Eq.symm fun hB ↦ absurd hB.1 hx, fun hxy ↦ Or.inl hxy.symm⟩

/-- For any bornology on `X`, the family `{SetRel.id ∪ B ×ˢ B | Bornology.IsBounded B}` is a
coarse base for `@ofBornology X ‹Bornology X›`. -/
theorem isBase_ofBornology (X : Type*) [Bornology X] :
    @IsBase X (ofBornology X)
      {E : SetRel X X | ∃ B : Set X, Bornology.IsBounded B ∧ E = SetRel.id ∪ B ×ˢ B} :=
  ⟨by
    rintro _ ⟨B, hB, rfl⟩
    exact (@isControlled_ofBornology_iff X _ _).mpr ⟨B, hB, Subset.rfl⟩,
   fun E hE ↦ by
    rcases (@isControlled_ofBornology_iff X _ E).mp hE with ⟨B, hB, hsub⟩
    exact ⟨SetRel.id ∪ B ×ˢ B, ⟨B, hB, rfl⟩, hsub⟩⟩

/-- A coarse space is discrete iff it equals the bornological coarse structure
`@ofBornology X (toBornology X)` associated to its covering bornology. -/
theorem isDiscreteCoarse_iff_eq_ofBornology_toBornology [CoarseSpace X] :
    IsDiscreteCoarse X ↔ ‹CoarseSpace X› = @ofBornology X (toBornology X) := by
  classical
  refine ⟨fun h ↦ CoarseSpace.ext fun E ↦ ⟨fun hE ↦ ?_, fun hE ↦ ?_⟩, fun heq ↦ ?_⟩
  · rcases h.exists_isBounded_image_subset (hE.union hE.inv) with ⟨B, hB, himg⟩
    refine (@isControlled_ofBornology_iff X (toBornology X) E).mpr
      ⟨B, isBounded_toBornology_iff.mpr hB, ?_⟩
    rintro ⟨x, y⟩ hxy
    by_cases hx : x ∈ B
    · by_cases hy : y ∈ B
      · exact Or.inr ⟨hx, hy⟩
      · have hx_img : x ∈ (E ∪ E.inv).image {y} := ⟨y, mem_singleton y, Or.inr hxy⟩
        exact Or.inl (SetRel.mem_id.mpr (mem_singleton_iff.mp (himg y hy hx_img)))
    · have hy_img : y ∈ (E ∪ E.inv).image {x} := ⟨x, mem_singleton x, Or.inl hxy⟩
      exact Or.inl (SetRel.mem_id.mpr (mem_singleton_iff.mp (himg x hx hy_img)).symm)
  · rcases (@isControlled_ofBornology_iff X (toBornology X) E).mp hE with ⟨B, hB, hsub⟩
    have hconn : IsConnected X := h.isConnected
    have hsmall : IsSmall B := isBounded_iff_isSmall.mp (isBounded_toBornology_iff.mp hB)
    exact (isControlled_id.union hsmall).mono hsub
  · refine ⟨?_, fun E hE ↦ ?_⟩
    · have hconn : @IsConnected X (@ofBornology X (toBornology X)) :=
        @isConnected_ofBornology X (toBornology X)
      rwa [← heq] at hconn
    · have hE' : @IsControlled X (@ofBornology X (toBornology X)) E := heq ▸ hE
      rcases (@isControlled_ofBornology_iff X (toBornology X) E).mp hE' with ⟨B, hB, hsub⟩
      refine ⟨B, isBounded_toBornology_iff.mp hB, fun x hx y hy ↦ ?_⟩
      rcases SetRel.mem_image.mp hy with ⟨z, hz, hzy⟩
      rw [mem_singleton_iff.mp hz] at hzy
      rcases hsub hzy with hid | ⟨hxB, _⟩
      · exact mem_singleton_iff.mpr (SetRel.mem_id.mp hid).symm
      · exact absurd hxB hx

/-- Every bornological coarse structure `ofBornology X` is discrete. -/
theorem isDiscreteCoarse_ofBornology (X : Type*) [Bornology X] :
    @IsDiscreteCoarse X (ofBornology X) :=
  (@isDiscreteCoarse_iff_eq_ofBornology_toBornology X (ofBornology X)).mpr
    (by rw [toBornology_ofBornology_eq])

end DiscreteCoarse

section Asymorphism

variable {X Y : Type*} [CoarseSpace X] [CoarseSpace Y]

/-- Two coarse spaces `X` and `Y` are coarsely equivalent iff they contain coarsely dense
(`IsCoarselyDense`) subspaces `A ⊆ X` and `B ⊆ Y` connected by an asymorphism `A ≃ B`. -/
theorem isCoarselyEquivalent_iff_exists_large_isAsymorphism :
    IsCoarselyEquivalent X Y ↔
      ∃ (A : Set X) (B : Set Y) (h : A ≃ B),
        IsCoarselyDense A ∧ IsCoarselyDense B ∧ IsAsymorphism h := by
  classical
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨A, B, h, hA, hB, hh⟩ ↦ ?_⟩
  · let B : Set Y := Set.range f
    let pick : B → X := fun b ↦ Classical.choose b.2
    have hpick : ∀ b : B, f (pick b) = b.1 := fun b ↦ Classical.choose_spec b.2
    let A : Set X := Set.range pick
    let toB : A → B := fun a ↦ ⟨f a.1, mem_range_self a.1⟩
    let toA : B → A := fun b ↦ ⟨pick b, mem_range_self b⟩
    have hleft : LeftInverse toA toB := fun a ↦ by
      rcases a.2 with ⟨b, hb⟩
      apply Subtype.ext
      have htoB : toB a = b := Subtype.ext (by simp only [toB, ← hb, hpick b])
      simp only [toA, htoB, hb]
    have hright : RightInverse toA toB := fun b ↦ Subtype.ext (hpick b)
    let h : A ≃ B := ⟨toB, toA, hleft, hright⟩
    have hA_dense : IsCoarselyDense A := by
      refine ⟨Prod.map f f ⁻¹' SetRel.id,
        hf.isCoarseEmbedding.preimage_isControlled isControlled_id, eq_univ_of_forall fun x ↦ ?_⟩
      let b : B := ⟨f x, mem_range_self x⟩
      exact ⟨pick b, mem_range_self b, hpick b⟩
    have hB_dense : IsCoarselyDense B := hf.isCoarselyDense_range
    have h_born : IsBornologous h := by
      intro R hR
      rw [isControlled_subtype_iff] at hR ⊢
      have h_eq : Prod.map (Subtype.val : B → Y) Subtype.val '' (Prod.map h h '' R) =
          Prod.map f f '' (Prod.map (Subtype.val : A → X) Subtype.val '' R) := by
        rw [image_image, image_image]
        rfl
      rw [h_eq]
      exact hf.isBornologous hR
    have hsymm_born : IsBornologous h.symm := by
      intro R hR
      rw [isControlled_subtype_iff] at hR ⊢
      have himg : Prod.map f f ''
          (Prod.map (Subtype.val : A → X) Subtype.val '' (Prod.map h.symm h.symm '' R)) =
          Prod.map (Subtype.val : B → Y) Subtype.val '' R := by
        rw [image_image, image_image]
        congr 1
        funext ⟨b₁, b₂⟩
        exact Prod.ext (hpick b₁) (hpick b₂)
      exact hf.isCoarseEmbedding.isControlled_image_iff.mp (himg ▸ hR)
    exact ⟨A, B, h, hA_dense, hB_dense, h_born, hsymm_born⟩
  · have hXA : IsCoarselyEquivalent X A :=
      (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hA).isCoarselyEquivalent.symm
    have hAB : IsCoarselyEquivalent A B := hh.isCoarseEquiv.isCoarselyEquivalent
    have hBY : IsCoarselyEquivalent B Y :=
      (isCoarseEquiv_subtypeVal_iff_isCoarselyDense.mpr hB).isCoarselyEquivalent
    exact (hXA.trans hAB).trans hBY

end Asymorphism

section Witnesses

/-- Positive witness: `(ℕ, @ofBornology ℕ ⊥)` is a discrete coarse space. -/
theorem isDiscreteCoarse_ofBornology_bot_nat : @IsDiscreteCoarse ℕ (@ofBornology ℕ ⊥) :=
  @isDiscreteCoarse_ofBornology ℕ ⊥

/-- Negative witness: `(ℕ, ⊥)` is not a discrete coarse space because it is disconnected. -/
theorem not_isDiscreteCoarse_bot_nat : ¬ @IsDiscreteCoarse ℕ ⊥ := fun h ↦
  @not_isConnected_bot ℕ _ (@IsDiscreteCoarse.isConnected ℕ ⊥ h)

/-- Negative witness: `(ℕ, ofPseudoMetricSpace ℕ)` is not a discrete coarse space. -/
theorem not_isDiscreteCoarse_ofPseudoMetricSpace_nat :
    ¬ @IsDiscreteCoarse ℕ (ofPseudoMetricSpace ℕ) := by
  intro h
  let E : SetRel ℕ ℕ := Set.range fun n : ℕ ↦ (n, n + 1)
  have hE : @IsControlled ℕ (ofPseudoMetricSpace ℕ) E :=
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, by
      rintro _ ⟨n, rfl⟩; simp [Nat.dist_eq]⟩
  rcases (@IsDiscreteCoarse.exists_isBounded_image_subset ℕ (ofPseudoMetricSpace ℕ) h E hE) with
    ⟨B, hB, himg⟩
  have hB_univ : B = Set.univ := eq_univ_of_forall fun n ↦ by
    by_contra hn
    have hmem : n + 1 ∈ E.image {n} := ⟨n, mem_singleton n, ⟨n, rfl⟩⟩
    exact Nat.succ_ne_self n (mem_singleton_iff.mp (himg n hn hmem))
  have hbdd : Bornology.IsBounded (Set.univ : Set ℕ) :=
    hB_univ ▸ isBounded_ofPseudoMetricSpace_iff.mp hB
  rcases (Metric.isBounded_iff_subset_closedBall (0 : ℕ)).mp hbdd with ⟨r, hr⟩
  obtain ⟨k, hk⟩ := exists_nat_gt r
  have hk_mem : k ∈ Metric.closedBall (0 : ℕ) r := hr (mem_univ k)
  rw [Metric.mem_closedBall, Nat.dist_eq, Nat.cast_zero, sub_zero,
    abs_of_nonneg (Nat.cast_nonneg k)] at hk_mem
  exact hk.not_ge hk_mem

/-- Positive witness: `A ↦ sInf (A : Set ℕ)` is a global selector on
`(ℕ, @ofBornology ℕ ⊥)`. -/
theorem isGlobalSelector_sInf_ofBornology_bot_nat :
    @IsGlobalSelector ℕ (@ofBornology ℕ ⊥) (fun A : Hyperballean ℕ ↦ sInf (A : Set ℕ)) := by
  classical
  let _ : CoarseSpace ℕ := @ofBornology ℕ ⊥
  let f : Hyperballean ℕ → ℕ := fun A ↦ sInf (A : Set ℕ)
  have hf_mem : ∀ A : Hyperballean ℕ, f A ∈ (A : Set ℕ) := fun A ↦ Nat.sInf_mem A.nonempty
  refine ⟨fun R hR ↦ ?_, hf_mem⟩
  rcases isControlled_hyperballean_iff.mp hR with ⟨E, hE, hRE⟩
  rcases (@isControlled_ofBornology_iff ℕ ⊥ E).mp hE with ⟨B, hB, hEsub⟩
  have hB_fin : B.Finite := (@Bornology.isBounded_bot_iff ℕ B).mp hB
  let B' : Set ℕ := ⋃ b ∈ B, Set.Iic b
  have hB'_fin : B'.Finite := hB_fin.biUnion fun b _ ↦ Set.finite_Iic b
  have hstep : ∀ {A₁ A₂ : Hyperballean ℕ},
      (A₁ : Set ℕ) ⊆ E.image (A₂ : Set ℕ) → f A₁ ∈ B → f A₂ ∈ B' := by
    intro A₁ A₂ hA₁₂ hf₁B
    rcases hA₁₂ (hf_mem A₁) with ⟨a₂, ha₂, ha₂f₁⟩
    have ha₂B : a₂ ∈ B := by
      rcases hEsub ha₂f₁ with hid | ⟨ha₂B, _⟩
      · exact (SetRel.mem_id.mp hid).symm ▸ hf₁B
      · exact ha₂B
    exact mem_biUnion ha₂B (Nat.sInf_le ha₂)
  refine (@isControlled_ofBornology_iff ℕ ⊥ _).mpr
    ⟨B', (@Bornology.isBounded_bot_iff ℕ B').mpr hB'_fin, ?_⟩
  rintro ⟨m₁, m₂⟩ ⟨⟨A₁, A₂⟩, hA₁₂, hm⟩
  simp only [Prod.map_apply, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, rfl⟩
  rcases mem_expRel_iff.mp (hRE hA₁₂) with ⟨h₁₂, h₂₁⟩
  by_cases hf₁ : f A₁ ∈ B
  · exact Or.inr ⟨mem_biUnion hf₁ (le_refl (f A₁)), hstep h₁₂ hf₁⟩
  · by_cases hf₂ : f A₂ ∈ B
    · exact Or.inr ⟨hstep h₂₁ hf₂, mem_biUnion hf₂ (le_refl (f A₂))⟩
    · rcases h₁₂ (hf_mem A₁) with ⟨a₂, ha₂, ha₂f₁⟩
      have ha₂_eq : a₂ = f A₁ := by
        rcases hEsub ha₂f₁ with hid | ⟨_, hf₁B⟩
        · exact SetRel.mem_id.mp hid
        · exact absurd hf₁B hf₁
      rcases h₂₁ (hf_mem A₂) with ⟨a₁, ha₁, ha₁f₂⟩
      have ha₁_eq : a₁ = f A₂ := by
        rcases hEsub ha₁f₂ with hid | ⟨_, hf₂B⟩
        · exact SetRel.mem_id.mp hid
        · exact absurd hf₂B hf₂
      have hmem₂₁ : f A₂ ∈ (A₁ : Set ℕ) := ha₁_eq ▸ ha₁
      have hmem₁₂ : f A₁ ∈ (A₂ : Set ℕ) := ha₂_eq ▸ ha₂
      exact Or.inl (SetRel.mem_id.mpr (le_antisymm (Nat.sInf_le hmem₂₁) (Nat.sInf_le hmem₁₂)))

/-- `(ℕ, @ofBornology ℕ ⊥)` admits a global selector. -/
theorem admitsGlobalSelector_ofBornology_bot_nat :
    @AdmitsGlobalSelector ℕ (@ofBornology ℕ ⊥) :=
  ⟨_, isGlobalSelector_sInf_ofBornology_bot_nat⟩

/-- `(ℕ, @ofBornology ℕ ⊥)` admits a bornologous selector. -/
theorem admitsBornologousSelector_ofBornology_bot_nat :
    @AdmitsBornologousSelector ℕ (@ofBornology ℕ ⊥) :=
  @AdmitsGlobalSelector.admitsBornologousSelector ℕ (@ofBornology ℕ ⊥)
    admitsGlobalSelector_ofBornology_bot_nat

/-- `(ℕ, @ofBornology ℕ ⊥)` admits a 2-selector. -/
theorem admitsTwoSelector_ofBornology_bot_nat :
    @AdmitsTwoSelector ℕ (@ofBornology ℕ ⊥) :=
  @AdmitsGlobalSelector.admitsTwoSelector ℕ (@ofBornology ℕ ⊥)
    admitsGlobalSelector_ofBornology_bot_nat

/-- Positive witness: `n ↦ n + 1` induces an asymorphism from `(ℕ, ofPseudoMetricSpace ℕ)` onto
the coarsely dense proper subspace `{n : ℕ | 1 ≤ n}`. -/
theorem isAsymorphism_succ_range_nat :
    @IsCoarselyDense ℕ (ofPseudoMetricSpace ℕ) {n : ℕ | 1 ≤ n} ∧
      @IsAsymorphism ℕ {n : ℕ | 1 ≤ n} (ofPseudoMetricSpace ℕ)
        (@Subtype.instCoarseSpace ℕ (ofPseudoMetricSpace ℕ) _)
        { toFun := fun n ↦ ⟨n + 1, Set.mem_ofPred_eq.mpr (Nat.succ_pos n)⟩
          invFun := fun m ↦ m.1 - 1
          left_inv := fun _ ↦ Nat.add_sub_cancel _ 1
          right_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel (Set.mem_ofPred_eq.mp m.2)) } := by
  let _ : CoarseSpace ℕ := ofPseudoMetricSpace ℕ
  let h : ℕ ≃ ({n : ℕ | 1 ≤ n} : Set ℕ) :=
    { toFun := fun n ↦ ⟨n + 1, Set.mem_ofPred_eq.mpr (Nat.succ_pos n)⟩
      invFun := fun m ↦ m.1 - 1
      left_inv := fun _ ↦ Nat.add_sub_cancel _ 1
      right_inv := fun m ↦ Subtype.ext (Nat.sub_add_cancel (Set.mem_ofPred_eq.mp m.2)) }
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{p : ℕ × ℕ | dist p.1 p.2 ≤ 1},
      isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hp ↦ hp⟩,
      eq_univ_of_forall fun n ↦ ?_⟩
    cases n with
    | zero => exact ⟨1, Set.mem_ofPred_eq.mpr le_rfl, by simp [Nat.dist_eq]⟩
    | succ k => exact ⟨k + 1, Set.mem_ofPred_eq.mpr (Nat.succ_pos k), by simp⟩
  · intro E hE
    rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
    rw [isControlled_subtype_iff, isControlled_ofPseudoMetricSpace_iff]
    refine ⟨R, hR₀, ?_⟩
    rintro _ ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩
    simpa [h, Nat.dist_eq] using hR (a, b) hab
  · intro E hE
    rw [isControlled_subtype_iff, isControlled_ofPseudoMetricSpace_iff] at hE
    rcases hE with ⟨R, hR₀, hR⟩
    refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, ?_⟩
    rintro _ ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, rfl⟩
    have hdist : dist a b ≤ R := hR (a, b) ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
    have ha' : 1 ≤ a := Set.mem_ofPred_eq.mp ha
    have hb' : 1 ≤ b := Set.mem_ofPred_eq.mp hb
    simpa [h, Nat.dist_eq, Nat.cast_sub ha', Nat.cast_sub hb'] using hdist

end Witnesses

end Papers.arxiv_2102_02053
