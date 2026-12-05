module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Coarse selectors of
   graphs", arXiv:2104.10654, https://arxiv.org/abs/2104.10654. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2104_10654.CoarseHyperballean

/-!
# Coarse Selectors, Compatible Linear Orders, and Witnesses on `ℕ`, `ℤ`, and `ℝ`

Coarse `ℱ`-selectors (`IsSelector`, `HasSelector`), global/bornologous/`2`-selectors
(`HasGlobalSelector`, `HasBornologousSelector`, `HasTwoSelector`), coarse-embedding pullback and
coarse-equivalence invariance, minimum selectors on `ℕ`, `ℤ`, and `ℝ`, coset-monodromy
non-existence of global selectors on `ℤ` and `ℝ`, coarse non-equivalence of `ℕ` and `ℤ`, and
compatible linear orders / interval coarse structures (`IsCompatibleLinearOrder`,
`AdmitsCompatibleLinearOrder`, `IsIntervalEntourage`, `IsIntervalCoarseSpace`) from Igor
Protasov, *Coarse selectors of graphs* (`arXiv:2104.10654`), Sections 1--2, formalized in Lean
with standard Lean axioms.

## Main declarations

- `Papers.arxiv_2104_10654.IsSelector`, `Papers.arxiv_2104_10654.HasSelector`,
  `Papers.arxiv_2104_10654.HasGlobalSelector`,
  `Papers.arxiv_2104_10654.HasBornologousSelector`,
  `Papers.arxiv_2104_10654.HasTwoSelector`,
  `Papers.arxiv_2104_10654.hasTwoSelector_iff_hasSelector_atMostTwo`,
  `Papers.arxiv_2104_10654.hasBornologousSelector_iff_of_isCoarselyEquivalent`,
  `Papers.arxiv_2104_10654.hasTwoSelector_iff_of_isCoarselyEquivalent`.
- `Papers.arxiv_2104_10654.hasGlobalSelector_ofPseudoMetricSpace_nat`,
  `Papers.arxiv_2104_10654.hasBornologousSelector_ofPseudoMetricSpace_int`,
  `Papers.arxiv_2104_10654.not_hasGlobalSelector_ofPseudoMetricSpace_int`,
  `Papers.arxiv_2104_10654.not_isCoarselyEquivalent_nat_int`.
- `Papers.arxiv_2104_10654.IsCompatibleLinearOrder`,
  `Papers.arxiv_2104_10654.AdmitsCompatibleLinearOrder`,
  `Papers.arxiv_2104_10654.IsIntervalEntourage`,
  `Papers.arxiv_2104_10654.IsIntervalCoarseSpace`,
  `Papers.arxiv_2104_10654.IsCompatibleLinearOrder.hasTwoSelector`,
  `Papers.arxiv_2104_10654.exists_not_isCompatibleLinearOrder_ofPseudoMetricSpace_int`.

## Source correspondence

- Paper: Igor Protasov, *Coarse selectors of graphs*, `arXiv:2104.10654` (`main.tex`).
- Section 1, selectors (`main.tex:161-174`): `IsSelector`, `HasSelector`, `globalFamily`,
  `HasGlobalSelector`, `bornologousFamily`, `HasBornologousSelector`, `pairFamily`,
  `atMostTwoFamily`, `HasTwoSelector`, permanence lemmas.
- Section 1, compatible linear orders and interval coarse spaces (`main.tex:212-235`):
  `IsCompatibleLinearOrder`, `AdmitsCompatibleLinearOrder`, `IsIntervalEntourage`,
  `IsIntervalCoarseSpace`, `IsIntervalCoarseSpace.isCompatibleLinearOrder`,
  `IsCompatibleLinearOrder.hasTwoSelector`, interval witnesses on `ℕ`, `ℤ`, and `ℝ`.
- Section 2, minimum selectors on `ℕ` and `ℤ` (`main.tex:262-265`):
  `hasGlobalSelector_ofPseudoMetricSpace_nat`, `hasBornologousSelector_ofPseudoMetricSpace_int`,
  `not_hasGlobalSelector_ofPseudoMetricSpace_int`, `not_isCoarselyEquivalent_nat_int`.
-/

@[expose] public section

namespace Papers.arxiv_2104_10654

open Function Set CoarseSpace
open scoped SetRel NNReal ENNReal

section Selectors

variable {X Y : Type*}

/-- A map `f : ℱ → X` on `ℱ : Set (NonemptySet X)` (carrying `Subtype.instCoarseSpace` from
`NonemptySet X`) is a **coarse `ℱ`-selector** if `f` is bornologous and `f A ∈ A.1` for all `A`. -/
def IsSelector [CoarseSpace X] (ℱ : Set (NonemptySet X)) (f : ℱ → X) : Prop :=
  IsBornologous f ∧ ∀ A : ℱ, f A ∈ (A.1 : Set X)

theorem isSelector_def [CoarseSpace X] (ℱ : Set (NonemptySet X)) (f : ℱ → X) :
    IsSelector ℱ f ↔ IsBornologous f ∧ ∀ A : ℱ, f A ∈ (A.1 : Set X) := .rfl

theorem isSelector_iff [CoarseSpace X] {ℱ : Set (NonemptySet X)} {f : ℱ → X} :
    IsSelector ℱ f ↔ IsBornologous f ∧ ∀ A : ℱ, f A ∈ (A.1 : Set X) := .rfl

/-- Every coarse `ℱ`-selector is bornologous. -/
theorem IsSelector.isBornologous [CoarseSpace X] {ℱ : Set (NonemptySet X)} {f : ℱ → X}
    (hf : IsSelector ℱ f) : IsBornologous f := hf.1

/-- Every coarse `ℱ`-selector chooses an element inside each `A : ℱ`. -/
theorem IsSelector.mem [CoarseSpace X] {ℱ : Set (NonemptySet X)} {f : ℱ → X}
    (hf : IsSelector ℱ f) (A : ℱ) : f A ∈ (A.1 : Set X) := hf.2 A

/-- A coarse space `X` **admits a coarse `ℱ`-selector** if `IsSelector ℱ f` holds for some `f`. -/
def HasSelector [CoarseSpace X] (ℱ : Set (NonemptySet X)) : Prop := ∃ f : ℱ → X, IsSelector ℱ f

theorem hasSelector_def [CoarseSpace X] (ℱ : Set (NonemptySet X)) :
    HasSelector ℱ ↔ ∃ f : ℱ → X, IsSelector ℱ f := .rfl

theorem hasSelector_iff [CoarseSpace X] {ℱ : Set (NonemptySet X)} :
    HasSelector ℱ ↔ ∃ f : ℱ → X, IsSelector ℱ f := .rfl

/-- Restriction of a coarse `ℱ`-selector along an inclusion `h : 𝒢 ⊆ ℱ` of subfamilies. -/
theorem IsSelector.restrict [CoarseSpace X] {ℱ 𝒢 : Set (NonemptySet X)} {f : ℱ → X}
    (hf : IsSelector ℱ f) (h : 𝒢 ⊆ ℱ) : IsSelector 𝒢 (f ∘ Set.inclusion h) := by
  have hincl : IsBornologous (Set.inclusion h) := fun E hE ↦
    isControlled_subtype_iff.mpr <| (isControlled_subtype_iff.mp hE).mono <| by
      rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  exact ⟨hf.isBornologous.comp hincl, fun A ↦ hf.mem (Set.inclusion h A)⟩

/-- Downward monotonicity of `HasSelector` with respect to subfamily inclusion. -/
theorem HasSelector.mono [CoarseSpace X] {ℱ 𝒢 : Set (NonemptySet X)} (hf : HasSelector ℱ)
    (h : 𝒢 ⊆ ℱ) : HasSelector 𝒢 := let ⟨f, hf'⟩ := hf; ⟨f ∘ Set.inclusion h, hf'.restrict h⟩

/-- The **global family** `Set.univ : Set (NonemptySet X)` of all nonempty subsets of `X`. -/
def globalFamily (X : Type*) : Set (NonemptySet X) := Set.univ

theorem globalFamily_def (X : Type*) : globalFamily X = Set.univ := rfl

@[simp] theorem mem_globalFamily (A : NonemptySet X) : A ∈ globalFamily X := trivial

/-- Predicate asserting that `CoarseSpace X` admits a **global selector** (on `globalFamily X`). -/
def HasGlobalSelector (X : Type*) [CoarseSpace X] : Prop := HasSelector (globalFamily X)

theorem hasGlobalSelector_def (X : Type*) [CoarseSpace X] :
    HasGlobalSelector X ↔ HasSelector (globalFamily X) := .rfl

/-- Unbundled characterization of `HasGlobalSelector` directly on `NonemptySet X → X`. -/
theorem hasGlobalSelector_iff [CoarseSpace X] :
    HasGlobalSelector X ↔ ∃ f : NonemptySet X → X, IsBornologous f ∧ ∀ A : NonemptySet X, f A ∈ A :=
  ⟨fun ⟨f, hfb, hfm⟩ ↦ ⟨fun A ↦ f ⟨A, trivial⟩, hfb.comp fun _ hE ↦
      isControlled_subtype_iff.mpr (hE.mono (by rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact hp)),
    fun A ↦ hfm ⟨A, trivial⟩⟩,
   fun ⟨f, hfb, hfm⟩ ↦ ⟨f ∘ Subtype.val, hfb.comp isBornologous_subtypeVal, fun A ↦ hfm A.1⟩⟩

/-- The **bornologous family** of nonempty finitely coarsely bounded subsets of `X`. -/
def bornologousFamily (X : Type*) [CoarseSpace X] : Set (NonemptySet X) :=
  { A : NonemptySet X | IsBounded (A : Set X) }

theorem bornologousFamily_def (X : Type*) [CoarseSpace X] :
    bornologousFamily X = { A : NonemptySet X | IsBounded (A : Set X) } := rfl

@[simp, grind =] theorem mem_bornologousFamily_iff [CoarseSpace X] {A : NonemptySet X} :
    A ∈ bornologousFamily X ↔ IsBounded (A : Set X) := .rfl

/-- Predicate asserting that `CoarseSpace X` admits a **bornologous selector**. -/
def HasBornologousSelector (X : Type*) [CoarseSpace X] : Prop := HasSelector (bornologousFamily X)

theorem hasBornologousSelector_def (X : Type*) [CoarseSpace X] :
    HasBornologousSelector X ↔ HasSelector (bornologousFamily X) := .rfl

/-- The **pair family** $[X]^2$ of $2$-element subsets of `X`. -/
def pairFamily (X : Type*) : Set (NonemptySet X) := { A : NonemptySet X | (A : Set X).ncard = 2 }

theorem pairFamily_def (X : Type*) :
    pairFamily X = { A : NonemptySet X | (A : Set X).ncard = 2 } := rfl

@[simp, grind =] theorem mem_pairFamily_iff {A : NonemptySet X} :
    A ∈ pairFamily X ↔ (A : Set X).ncard = 2 := .rfl

@[grind =] theorem pair_mem_pairFamily_iff {x y : X} :
    NonemptySet.pair x y ∈ pairFamily X ↔ x ≠ y := by
  rw [mem_pairFamily_iff, NonemptySet.coe_pair, Set.ncard_pair_eq_two_iff]

/-- The **at-most-two family** $[X]^{\le 2}$ of nonempty subsets of `X` of `Set.encard ≤ 2`. -/
def atMostTwoFamily (X : Type*) : Set (NonemptySet X) :=
  { A : NonemptySet X | (A : Set X).encard ≤ 2 }

theorem atMostTwoFamily_def (X : Type*) :
    atMostTwoFamily X = { A : NonemptySet X | (A : Set X).encard ≤ 2 } := rfl

@[simp, grind =] theorem mem_atMostTwoFamily_iff {A : NonemptySet X} :
    A ∈ atMostTwoFamily X ↔ (A : Set X).encard ≤ 2 := .rfl

/-- `A ∈ atMostTwoFamily X` holds iff `(A : Set X)` is finite and has `Set.ncard ≤ 2`. -/
theorem mem_atMostTwoFamily_iff_finite_ncard_le {A : NonemptySet X} :
    A ∈ atMostTwoFamily X ↔ (A : Set X).Finite ∧ (A : Set X).ncard ≤ 2 :=
  Set.encard_le_coe_iff_finite_ncard_le

/-- Every singleton belongs to `atMostTwoFamily X`. -/
@[grind .] theorem singleton_mem_atMostTwoFamily (x : X) :
    NonemptySet.singleton x ∈ atMostTwoFamily X := by
  rw [mem_atMostTwoFamily_iff, NonemptySet.coe_singleton, Set.encard_singleton]; exact one_le_two

/-- Every unordered pair belongs to `atMostTwoFamily X`. -/
@[grind .] theorem pair_mem_atMostTwoFamily (x y : X) :
    NonemptySet.pair x y ∈ atMostTwoFamily X := by
  rw [mem_atMostTwoFamily_iff_finite_ncard_le, NonemptySet.coe_pair]
  exact ⟨(finite_singleton y).insert x, (Set.ncard_insert_le x {y}).trans (by simp)⟩

/-- Predicate asserting that `CoarseSpace X` admits a **coarse $2$-selector** (`pairFamily X`). -/
def HasTwoSelector (X : Type*) [CoarseSpace X] : Prop := HasSelector (pairFamily X)

theorem hasTwoSelector_def (X : Type*) [CoarseSpace X] :
    HasTwoSelector X ↔ HasSelector (pairFamily X) := .rfl

private lemma eq_singleton_of_mem_atMostTwo_not_pair {A : NonemptySet X}
    (hA : A ∈ atMostTwoFamily X) (hnot : A ∉ pairFamily X) {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    x = y := by
  rcases mem_atMostTwoFamily_iff_finite_ncard_le.mp hA with ⟨hfin, hle⟩
  by_contra hne
  have h2 := Set.ncard_pair hne ▸ Set.ncard_le_ncard (pair_subset hx hy) hfin
  exact hnot (mem_pairFamily_iff.mpr (le_antisymm hle h2))

/-- A coarse space admits a $2$-selector iff it admits a selector on `atMostTwoFamily X`. -/
theorem hasTwoSelector_iff_hasSelector_atMostTwo [CoarseSpace X] :
    HasTwoSelector X ↔ HasSelector (atMostTwoFamily X) := by
  refine ⟨fun ⟨f, hfb, hfm⟩ ↦ ?_, fun h ↦ h.mono fun A hA ↦
    mem_atMostTwoFamily_iff_finite_ncard_le.mpr
      ⟨Set.finite_of_ncard_ne_zero (by rw [mem_pairFamily_iff.mp hA]; decide),
        (mem_pairFamily_iff.mp hA).le⟩⟩
  classical
  let g : atMostTwoFamily X → X := fun A ↦
    if hA : A.1 ∈ pairFamily X then f ⟨A.1, hA⟩ else Classical.choose A.1.nonempty
  have hgm : ∀ A : atMostTwoFamily X, g A ∈ (A.1 : Set X) := fun A ↦ by
    dsimp only [g]; split_ifs with hA
    exacts [hfm ⟨A.1, hA⟩, Classical.choose_spec A.1.nonempty]
  refine ⟨g, fun W hW ↦ ?_, hgm⟩
  rcases isControlled_nonemptySet_iff.mp (isControlled_subtype_iff.mp hW) with ⟨E, hE, hWE⟩
  let U₂ : SetRel (pairFamily X) (pairFamily X) := { q | (q.1.1, q.2.1) ∈ expRel E }
  have hU₂ : IsControlled U₂ :=
    isControlled_subtype_iff.mpr ⟨E, hE, by rintro _ ⟨q, hq, rfl⟩; exact hq⟩
  refine (((hfb hU₂).union hE).union hE.inv).mono ?_
  rintro _ ⟨⟨A, B⟩, hpW, rfl⟩
  have hexp : (A.1, B.1) ∈ expRel E := hWE ⟨(A, B), hpW, rfl⟩
  by_cases hA : A.1 ∈ pairFamily X
  · by_cases hB : B.1 ∈ pairFamily X
    · refine Or.inl (Or.inl ⟨(⟨A.1, hA⟩, ⟨B.1, hB⟩), hexp, ?_⟩)
      simp only [g, Prod.map_apply, hA, hB, ↓reduceDIte]
    · rcases hexp.1 (hgm A) with ⟨b, hbB, hbgA⟩
      have hb_eq : b = g B := eq_singleton_of_mem_atMostTwo_not_pair B.2 hB hbB (hgm B)
      refine Or.inr ?_; change (g B, g A) ∈ E; rwa [← hb_eq]
  · rcases hexp.2 (hgm B) with ⟨a, haA, hagB⟩
    have ha_eq : a = g A := eq_singleton_of_mem_atMostTwo_not_pair A.2 hA haA (hgm A)
    refine Or.inl (Or.inr ?_); change (g A, g B) ∈ E; rwa [← ha_eq]

/-- Every global selector restricts to a bornologous selector. -/
theorem HasGlobalSelector.hasBornologousSelector [CoarseSpace X] (h : HasGlobalSelector X) :
    HasBornologousSelector X := h.mono (subset_univ _)

/-- Every bornologous selector restricts to a coarse $2$-selector. -/
theorem HasBornologousSelector.hasTwoSelector [CoarseSpace X] (h : HasBornologousSelector X) :
    HasTwoSelector X :=
  h.mono fun _ hA ↦
    IsBounded.of_finite (Set.finite_of_ncard_ne_zero (by rw [mem_pairFamily_iff.mp hA]; decide))

/-- Every global selector restricts to a coarse $2$-selector. -/
theorem HasGlobalSelector.hasTwoSelector [CoarseSpace X] (h : HasGlobalSelector X) :
    HasTwoSelector X := h.hasBornologousSelector.hasTwoSelector

/-- Every coarsely connected coarse space with `IsBounded (Set.univ : Set X)` has a global
selector. -/
theorem hasGlobalSelector_of_isBounded_univ [CoarseSpace X] [IsConnected X]
    (h : IsBounded (Set.univ : Set X)) : HasGlobalSelector X := by
  classical
  have huniv : IsControlled ((Set.univ : Set X) ×ˢ Set.univ) := isBounded_iff_isSmall.mp h
  exact ⟨fun A ↦ Classical.choose A.1.nonempty, fun _ _ ↦ huniv.mono fun _ _ ↦ ⟨trivial, trivial⟩,
    fun A ↦ Classical.choose_spec A.1.nonempty⟩

/-- Every coarsely connected coarse space with bounded universe admits a bornologous selector. -/
theorem hasBornologousSelector_of_isBounded_univ [CoarseSpace X] [IsConnected X]
    (h : IsBounded (Set.univ : Set X)) : HasBornologousSelector X :=
  (hasGlobalSelector_of_isBounded_univ h).hasBornologousSelector

/-- Every coarsely connected coarse space with bounded universe admits a coarse $2$-selector. -/
theorem hasTwoSelector_of_isBounded_univ [CoarseSpace X] [IsConnected X]
    (h : IsBounded (Set.univ : Set X)) : HasTwoSelector X :=
  (hasBornologousSelector_of_isBounded_univ h).hasTwoSelector

/-- Pullback of coarse selectors along a coarse embedding `f : X → Y` when `NonemptySet.map f`
maps `ℱ` into `𝒢`. -/
theorem hasSelector_of_mapsTo_of_isCoarseEmbedding [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf : IsCoarseEmbedding f) {ℱ : Set (NonemptySet X)} {𝒢 : Set (NonemptySet Y)}
    (hmaps : Set.MapsTo (NonemptySet.map f) ℱ 𝒢) (h𝒢 : HasSelector 𝒢) : HasSelector ℱ := by
  classical
  rcases h𝒢 with ⟨sY, hsYb, hsYm⟩
  let push : ℱ → 𝒢 := fun A ↦ ⟨A.1.map f, hmaps A.2⟩
  have hpush_born : IsBornologous push := fun W hW ↦ by
    rw [isControlled_subtype_iff] at hW ⊢
    exact (isBornologous_nonemptySetMap hf.isBornologous hW).mono
      (by rintro _ ⟨_, ⟨⟨A, B⟩, hp, rfl⟩, rfl⟩; exact ⟨(A.1, B.1), ⟨(A, B), hp, rfl⟩, rfl⟩)
  have hex : ∀ A : ℱ, ∃ x ∈ (A.1 : Set X), f x = sY (push A) := fun A ↦ hsYm (push A)
  let sX : ℱ → X := fun A ↦ Classical.choose (hex A)
  have hsX_eq : ∀ A : ℱ, f (sX A) = sY (push A) := fun A ↦ (Classical.choose_spec (hex A)).2
  refine ⟨sX, fun W hW ↦ (hf.preimage_isControlled (hsYb (hpush_born hW))).mono ?_,
    fun A ↦ (Classical.choose_spec (hex A)).1⟩
  rintro _ ⟨⟨A, B⟩, hpW, rfl⟩
  exact ⟨(push A, push B), ⟨(A, B), hpW, rfl⟩, Prod.ext (hsX_eq A).symm (hsX_eq B).symm⟩

/-- Global selectors pull back along coarse embeddings. -/
theorem hasGlobalSelector_of_isCoarseEmbedding [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf : IsCoarseEmbedding f) (hY : HasGlobalSelector Y) : HasGlobalSelector X :=
  hasSelector_of_mapsTo_of_isCoarseEmbedding hf (fun _ _ ↦ trivial) hY

/-- Bornologous selectors pull back along coarse embeddings. -/
theorem hasBornologousSelector_of_isCoarseEmbedding [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf : IsCoarseEmbedding f) (hY : HasBornologousSelector Y) : HasBornologousSelector X :=
  hasSelector_of_mapsTo_of_isCoarseEmbedding hf (fun _ hA ↦ hf.isBornologous.isBounded_image hA) hY

/-- Coarse $2$-selectors pull back along coarse embeddings (even when `f` is not injective). -/
theorem hasTwoSelector_of_isCoarseEmbedding [CoarseSpace X] [CoarseSpace Y] {f : X → Y}
    (hf : IsCoarseEmbedding f) (hY : HasTwoSelector Y) : HasTwoSelector X :=
  hasTwoSelector_iff_hasSelector_atMostTwo.mpr <|
    hasSelector_of_mapsTo_of_isCoarseEmbedding hf (fun _ hA ↦ (Set.encard_image_le f _).trans hA)
      (hasTwoSelector_iff_hasSelector_atMostTwo.mp hY)

/-- Coarse-equivalence invariance of `HasGlobalSelector`. -/
theorem hasGlobalSelector_iff_of_isCoarselyEquivalent [CoarseSpace X] [CoarseSpace Y]
    (hXY : IsCoarselyEquivalent X Y) : HasGlobalSelector X ↔ HasGlobalSelector Y :=
  ⟨fun hX ↦ let ⟨_, hg⟩ := hXY.symm; hasGlobalSelector_of_isCoarseEmbedding hg.isCoarseEmbedding hX,
   fun hY ↦ let ⟨_, hf⟩ := hXY; hasGlobalSelector_of_isCoarseEmbedding hf.isCoarseEmbedding hY⟩

/-- Coarse-equivalence invariance of `HasBornologousSelector`. -/
theorem hasBornologousSelector_iff_of_isCoarselyEquivalent [CoarseSpace X] [CoarseSpace Y]
    (hXY : IsCoarselyEquivalent X Y) : HasBornologousSelector X ↔ HasBornologousSelector Y :=
  ⟨fun hX ↦ let ⟨_, hg⟩ := hXY.symm
     hasBornologousSelector_of_isCoarseEmbedding hg.isCoarseEmbedding hX,
   fun hY ↦ let ⟨_, hf⟩ := hXY
     hasBornologousSelector_of_isCoarseEmbedding hf.isCoarseEmbedding hY⟩

/-- Coarse-equivalence invariance of `HasTwoSelector`. -/
theorem hasTwoSelector_iff_of_isCoarselyEquivalent [CoarseSpace X] [CoarseSpace Y]
    (hXY : IsCoarselyEquivalent X Y) : HasTwoSelector X ↔ HasTwoSelector Y :=
  ⟨fun hX ↦ let ⟨_, hg⟩ := hXY.symm; hasTwoSelector_of_isCoarseEmbedding hg.isCoarseEmbedding hX,
   fun hY ↦ let ⟨_, hf⟩ := hXY; hasTwoSelector_of_isCoarseEmbedding hf.isCoarseEmbedding hY⟩

end Selectors

section SelectorWitnesses

/-- `(ℕ, ofPseudoMetricSpace ℕ)` admits a global selector given by `A ↦ sInf A`. -/
theorem hasGlobalSelector_ofPseudoMetricSpace_nat :
    @HasGlobalSelector ℕ (ofPseudoMetricSpace ℕ) := by
  refine (@hasGlobalSelector_iff ℕ (ofPseudoMetricSpace ℕ)).mpr
    ⟨fun A ↦ sInf (A : Set ℕ), fun U hU ↦ ?_, fun A ↦ Nat.sInf_mem A.nonempty⟩
  rcases isControlled_nonemptySet_ofPseudoMetricSpace_iff.mp hU with ⟨R, hR₀, hR⟩
  refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, ?_⟩
  rintro _ ⟨⟨A, B⟩, hpU, rfl⟩
  let a₀ : ℕ := sInf (A : Set ℕ); let b₀ : ℕ := sInf (B : Set ℕ)
  rcases (hR (A, B) hpU).1 a₀ (Nat.sInf_mem A.nonempty) with ⟨b, hbB, hab⟩
  rcases (hR (A, B) hpU).2 b₀ (Nat.sInf_mem B.nonempty) with ⟨a, haA, hba⟩
  have hle₁ : (b₀ : ℝ) ≤ (b : ℝ) := by exact_mod_cast Nat.sInf_le hbB
  have hle₂ : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast Nat.sInf_le haA
  change dist a₀ b₀ ≤ R; rw [Nat.dist_eq, abs_sub_le_iff] at hab hba ⊢; constructor <;> linarith

/-- `(ℕ, ofPseudoMetricSpace ℕ)` admits a bornologous selector. -/
theorem hasBornologousSelector_ofPseudoMetricSpace_nat :
    @HasBornologousSelector ℕ (ofPseudoMetricSpace ℕ) := by
  let _ := ofPseudoMetricSpace ℕ
  exact hasGlobalSelector_ofPseudoMetricSpace_nat.hasBornologousSelector

/-- `(ℕ, ofPseudoMetricSpace ℕ)` admits a coarse $2$-selector. -/
theorem hasTwoSelector_ofPseudoMetricSpace_nat : @HasTwoSelector ℕ (ofPseudoMetricSpace ℕ) := by
  let _ := ofPseudoMetricSpace ℕ; exact hasGlobalSelector_ofPseudoMetricSpace_nat.hasTwoSelector

private lemma bddBelow_of_isBounded_int {s : Set ℤ} (hs : Bornology.IsBounded s) : BddBelow s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact bddBelow_empty
  · obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp hs
    refine ⟨⌊(a₀ : ℝ) - C⌋, fun x hx ↦ Int.cast_le.mp ((Int.floor_le ((a₀ : ℝ) - C)).trans ?_)⟩
    have hd : |(x : ℝ) - (a₀ : ℝ)| ≤ C := by simpa only [Int.dist_eq] using hC hx ha₀
    linarith [abs_sub_le_iff.mp hd]

/-- `(ℤ, ofPseudoMetricSpace ℤ)` admits a bornologous selector (`A ↦ sInf A`). -/
theorem hasBornologousSelector_ofPseudoMetricSpace_int :
    @HasBornologousSelector ℤ (ofPseudoMetricSpace ℤ) := by
  let B := @bornologousFamily ℤ (ofPseudoMetricSpace ℤ)
  have hbdd : ∀ A : B, BddBelow (A.1 : Set ℤ) :=
    fun A ↦ bddBelow_of_isBounded_int (isBounded_ofPseudoMetricSpace_iff.mp A.2)
  have hmem : ∀ A : B, sInf (A.1 : Set ℤ) ∈ (A.1 : Set ℤ) :=
    fun A ↦ Int.csInf_mem A.1.nonempty (hbdd A)
  refine ⟨fun A : B ↦ sInf (A.1 : Set ℤ), fun W hW ↦ ?_, hmem⟩
  rcases isControlled_nonemptySet_ofPseudoMetricSpace_iff.mp ((@isControlled_subtype_iff _
    (@instCoarseSpaceNonemptySet ℤ (ofPseudoMetricSpace ℤ)) _ W).mp hW) with ⟨R, hR₀, hR⟩
  refine isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, ?_⟩
  rintro _ ⟨⟨A, C⟩, hpW, rfl⟩
  let a₀ : ℤ := sInf (A.1 : Set ℤ); let c₀ : ℤ := sInf (C.1 : Set ℤ)
  rcases hR (A.1, C.1) ⟨(A, C), hpW, rfl⟩ with ⟨hAC, hCA⟩
  rcases hAC a₀ (hmem A) with ⟨c, hcC, hac⟩; rcases hCA c₀ (hmem C) with ⟨a, haA, hca⟩
  have hle₁ : (c₀ : ℝ) ≤ (c : ℝ) := by exact_mod_cast csInf_le (hbdd C) hcC
  have hle₂ : (a₀ : ℝ) ≤ (a : ℝ) := by exact_mod_cast csInf_le (hbdd A) haA
  change dist a₀ c₀ ≤ R; rw [Int.dist_eq, abs_sub_le_iff] at hac hca ⊢; constructor <;> linarith

/-- `(ℤ, ofPseudoMetricSpace ℤ)` admits a coarse $2$-selector. -/
theorem hasTwoSelector_ofPseudoMetricSpace_int : @HasTwoSelector ℤ (ofPseudoMetricSpace ℤ) := by
  let _ := ofPseudoMetricSpace ℤ
  exact hasBornologousSelector_ofPseudoMetricSpace_int.hasTwoSelector

/-- `(ℝ, ofPseudoMetricSpace ℝ)` admits a bornologous selector (transferred along `ℤ ≃_c ℝ`). -/
theorem hasBornologousSelector_ofPseudoMetricSpace_real :
    @HasBornologousSelector ℝ (ofPseudoMetricSpace ℝ) := by
  let _ := ofPseudoMetricSpace ℤ; let _ := ofPseudoMetricSpace ℝ
  exact (hasBornologousSelector_iff_of_isCoarselyEquivalent isCoarselyEquivalent_int_real).mp
    hasBornologousSelector_ofPseudoMetricSpace_int

/-- `(ℝ, ofPseudoMetricSpace ℝ)` admits a coarse $2$-selector. -/
theorem hasTwoSelector_ofPseudoMetricSpace_real : @HasTwoSelector ℝ (ofPseudoMetricSpace ℝ) := by
  let _ := ofPseudoMetricSpace ℝ
  exact hasBornologousSelector_ofPseudoMetricSpace_real.hasTwoSelector

private def intCoset (M : ℕ) (j : ℤ) : NonemptySet ℤ :=
  ⟨{ k : ℤ | ∃ m : ℤ, k = m * (M : ℤ) + j }, ⟨j, 0, by ring⟩⟩

/-- `(ℤ, ofPseudoMetricSpace ℤ)` does **not** admit a global selector (coset monodromy). -/
theorem not_hasGlobalSelector_ofPseudoMetricSpace_int :
    ¬ @HasGlobalSelector ℤ (ofPseudoMetricSpace ℤ) := by
  intro hglob
  rcases (@hasGlobalSelector_iff ℤ (ofPseudoMetricSpace ℤ)).mp hglob with ⟨s, hsb, hsm⟩
  let E₁ : SetRel ℤ ℤ := { q : ℤ × ℤ | dist q.1 q.2 ≤ 1 }
  have hE₁ : @IsControlled ℤ (ofPseudoMetricSpace ℤ) E₁ :=
    isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hq ↦ hq⟩
  rcases isControlled_ofPseudoMetricSpace_iff.mp
    (hsb (@isControlled_expRel ℤ (ofPseudoMetricSpace ℤ) E₁ hE₁)) with ⟨R, _, hR⟩
  let S : ℕ := ⌈R⌉₊; let M : ℕ := S + 2
  have hstep_exp : ∀ j : ℤ, (intCoset M j, intCoset M (j + 1)) ∈ expRel E₁ := fun j ↦
    ⟨by rintro _ ⟨m, rfl⟩; refine ⟨m * (M : ℤ) + (j + 1), ⟨m, rfl⟩, ?_⟩
        change dist (m * (M : ℤ) + (j + 1)) (m * (M : ℤ) + j) ≤ 1
        rw [Int.dist_eq]; push_cast; norm_num,
     by rintro _ ⟨m, rfl⟩; refine ⟨m * (M : ℤ) + j, ⟨m, rfl⟩, ?_⟩
        change dist (m * (M : ℤ) + j) (m * (M : ℤ) + (j + 1)) ≤ 1
        rw [Int.dist_eq]; push_cast; norm_num⟩
  have hstep_eq : ∀ j : ℤ, s (intCoset M (j + 1)) = s (intCoset M j) + 1 := fun j ↦ by
    have hd : dist (s (intCoset M j)) (s (intCoset M (j + 1))) ≤ (S : ℝ) :=
      (hR _ ⟨(intCoset M j, intCoset M (j + 1)), hstep_exp j, rfl⟩).trans (Nat.le_ceil R)
    rw [Int.dist_eq, abs_sub_le_iff] at hd
    have hbd₁ : -(S : ℤ) ≤ s (intCoset M (j + 1)) - s (intCoset M j) := by
      exact_mod_cast (by linarith : -(S : ℝ) ≤ (s (intCoset M (j + 1)) : ℝ) - s (intCoset M j))
    have hbd₂ : s (intCoset M (j + 1)) - s (intCoset M j) ≤ (S : ℤ) := by
      exact_mod_cast (by linarith : (s (intCoset M (j + 1)) : ℝ) - s (intCoset M j) ≤ (S : ℝ))
    rcases hsm (intCoset M j) with ⟨m₁, hm₁⟩; rcases hsm (intCoset M (j + 1)) with ⟨m₂, hm₂⟩
    have hdiv : s (intCoset M (j + 1)) - s (intCoset M j) - 1 = (m₂ - m₁) * (M : ℤ) := by
      rw [hm₁, hm₂]; ring
    have hm_zero : m₂ - m₁ = 0 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m₂ - m₁) * (M : ℤ) ≤ -(M : ℤ) := by nlinarith
        omega
      · have : (M : ℤ) ≤ (m₂ - m₁) * (M : ℤ) := by nlinarith
        omega
    rw [hm_zero, zero_mul] at hdiv; omega
  have hiter : ∀ n : ℕ, s (intCoset M n) = s (intCoset M 0) + (n : ℤ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [hstep_eq n, ih, add_assoc]
  have hper : intCoset M (M : ℤ) = intCoset M 0 := by
    ext k; simp only [intCoset, NonemptySet.mem_mk, Set.mem_ofPred_eq, add_zero]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m + 1, by rw [hm]; ring⟩, fun ⟨m, hm⟩ ↦ ⟨m - 1, by rw [hm]; ring⟩⟩
  have hcontra := hiter M; rw [hper] at hcontra; omega

/-- `(ℝ, ofPseudoMetricSpace ℝ)` does **not** admit a global selector. -/
theorem not_hasGlobalSelector_ofPseudoMetricSpace_real :
    ¬ @HasGlobalSelector ℝ (ofPseudoMetricSpace ℝ) := fun h ↦ by
  let _ := ofPseudoMetricSpace ℤ; let _ := ofPseudoMetricSpace ℝ
  exact not_hasGlobalSelector_ofPseudoMetricSpace_int
    ((hasGlobalSelector_iff_of_isCoarselyEquivalent isCoarselyEquivalent_int_real).mpr h)

/-- No map `f : ℤ → ℕ` is a coarse embedding with respect to the metric coarse structures. -/
theorem not_isCoarseEmbedding_ofPseudoMetricSpace_int_nat (f : ℤ → ℕ) :
    ¬ @IsCoarseEmbedding ℤ ℕ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℕ) f := fun hf ↦ by
  let _ := ofPseudoMetricSpace ℤ; let _ := ofPseudoMetricSpace ℕ
  exact not_hasGlobalSelector_ofPseudoMetricSpace_int
    (hasGlobalSelector_of_isCoarseEmbedding hf hasGlobalSelector_ofPseudoMetricSpace_nat)

/-- `(ℤ, ofPseudoMetricSpace ℤ)` and `(ℕ, ofPseudoMetricSpace ℕ)` are not coarsely equivalent. -/
theorem not_isCoarselyEquivalent_int_nat :
    ¬ @IsCoarselyEquivalent ℤ ℕ (ofPseudoMetricSpace ℤ) (ofPseudoMetricSpace ℕ) := fun ⟨f, hf⟩ ↦ by
  let _ := ofPseudoMetricSpace ℤ; let _ := ofPseudoMetricSpace ℕ
  exact not_isCoarseEmbedding_ofPseudoMetricSpace_int_nat f hf.isCoarseEmbedding

/-- `(ℕ, ofPseudoMetricSpace ℕ)` and `(ℤ, ofPseudoMetricSpace ℤ)` are not coarsely equivalent. -/
theorem not_isCoarselyEquivalent_nat_int :
    ¬ @IsCoarselyEquivalent ℕ ℤ (ofPseudoMetricSpace ℕ) (ofPseudoMetricSpace ℤ) := fun h ↦ by
  let _ := ofPseudoMetricSpace ℕ; let _ := ofPseudoMetricSpace ℤ
  exact not_isCoarselyEquivalent_int_nat h.symm

end SelectorWitnesses

section CompatibleLinearOrder

variable {X : Type*}

/-- A `LinearOrder X` is **compatible** with `CoarseSpace X` if every controlled `E` is contained in
a controlled `F` such that whenever `y ∉ F.image {x}`, every `x' ∈ E.image {x}` stays on the same
side of `y` as `x` in `l`. -/
def IsCompatibleLinearOrder [CoarseSpace X] (l : LinearOrder X) : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X, IsControlled F ∧ E ⊆ F ∧
    ∀ x y : X, y ∉ F.image {x} →
      ((l.lt x y → ∀ x' ∈ E.image {x}, l.lt x' y) ∧ (l.lt y x → ∀ x' ∈ E.image {x}, l.lt y x'))

theorem isCompatibleLinearOrder_def [CoarseSpace X] (l : LinearOrder X) :
    IsCompatibleLinearOrder l ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X,
      IsControlled F ∧ E ⊆ F ∧ ∀ x y : X, y ∉ F.image {x} →
        ((l.lt x y → ∀ x' ∈ E.image {x}, l.lt x' y) ∧
          (l.lt y x → ∀ x' ∈ E.image {x}, l.lt y x')) := .rfl

theorem isCompatibleLinearOrder_iff [CoarseSpace X] {l : LinearOrder X} :
    IsCompatibleLinearOrder l ↔ ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X,
      IsControlled F ∧ E ⊆ F ∧ ∀ x y : X, y ∉ F.image {x} →
        ((l.lt x y → ∀ x' ∈ E.image {x}, l.lt x' y) ∧
          (l.lt y x → ∀ x' ∈ E.image {x}, l.lt y x')) := .rfl

/-- Predicate asserting that `CoarseSpace X` admits a coarse-compatible linear order. -/
def AdmitsCompatibleLinearOrder (X : Type*) [CoarseSpace X] : Prop :=
  ∃ l : LinearOrder X, IsCompatibleLinearOrder l

theorem admitsCompatibleLinearOrder_def (X : Type*) [CoarseSpace X] :
    AdmitsCompatibleLinearOrder X ↔ ∃ l : LinearOrder X, IsCompatibleLinearOrder l := .rfl

theorem admitsCompatibleLinearOrder_iff [CoarseSpace X] :
    AdmitsCompatibleLinearOrder X ↔ ∃ l : LinearOrder X, IsCompatibleLinearOrder l := .rfl

/-- Any compatible linear order on `X` witnesses `AdmitsCompatibleLinearOrder X`. -/
theorem IsCompatibleLinearOrder.admitsCompatibleLinearOrder [CoarseSpace X] {l : LinearOrder X}
    (hl : IsCompatibleLinearOrder l) : AdmitsCompatibleLinearOrder X := ⟨l, hl⟩

/-- `E : SetRel X X` is an **interval entourage** for `l` if `E` is controlled and every slice
`E.image {x}` is a closed order interval `[a, b]` containing `x`. -/
def IsIntervalEntourage [CoarseSpace X] (l : LinearOrder X) (E : SetRel X X) : Prop :=
  IsControlled E ∧
    ∀ x : X, ∃ a b : X, l.le a x ∧ l.le x b ∧ E.image {x} = @Set.Icc X l.toPreorder a b

theorem isIntervalEntourage_def [CoarseSpace X] (l : LinearOrder X) (E : SetRel X X) :
    IsIntervalEntourage l E ↔ IsControlled E ∧
      ∀ x : X, ∃ a b : X, l.le a x ∧ l.le x b ∧ E.image {x} = @Set.Icc X l.toPreorder a b := .rfl

theorem isIntervalEntourage_iff [CoarseSpace X] {l : LinearOrder X} {E : SetRel X X} :
    IsIntervalEntourage l E ↔ IsControlled E ∧
      ∀ x : X, ∃ a b : X, l.le a x ∧ l.le x b ∧ E.image {x} = @Set.Icc X l.toPreorder a b := .rfl

/-- `CoarseSpace X` is an **interval coarse space** for `l` if interval entourages are cofinal. -/
def IsIntervalCoarseSpace [CoarseSpace X] (l : LinearOrder X) : Prop :=
  ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X, IsIntervalEntourage l F ∧ E ⊆ F

theorem isIntervalCoarseSpace_def [CoarseSpace X] (l : LinearOrder X) : IsIntervalCoarseSpace l ↔
    ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X, IsIntervalEntourage l F ∧ E ⊆ F := .rfl

theorem isIntervalCoarseSpace_iff [CoarseSpace X] {l : LinearOrder X} : IsIntervalCoarseSpace l ↔
    ∀ ⦃E : SetRel X X⦄, IsControlled E → ∃ F : SetRel X X, IsIntervalEntourage l F ∧ E ⊆ F := .rfl

/-- Every interval coarse structure is compatible with its linear order `l`. -/
theorem IsIntervalCoarseSpace.isCompatibleLinearOrder [CoarseSpace X] {l : LinearOrder X}
    (h : IsIntervalCoarseSpace l) : IsCompatibleLinearOrder l := by
  intro E hE; rcases h hE with ⟨F, ⟨hF_ctrl, hF_int⟩, hEF⟩
  refine ⟨F, hF_ctrl, hEF, fun x y hy ↦ ?_⟩
  let _ : LinearOrder X := l
  rcases hF_int x with ⟨a, b, hax, hxb, hIcc⟩
  rw [hIcc, Set.mem_Icc, not_and] at hy
  exact ⟨fun hxy _ hx' ↦ lt_of_le_of_lt
      (Set.mem_Icc.mp (hIcc ▸ SetRel.image_subset_image_left hEF hx')).2
      (lt_of_not_ge (hy (lt_of_le_of_lt hax hxy).le)),
    fun hyx _ hx' ↦ lt_of_lt_of_le
      (lt_of_not_ge fun hay ↦ hy hay (lt_of_lt_of_le hyx hxb).le)
      (Set.mem_Icc.mp (hIcc ▸ SetRel.image_subset_image_left hEF hx')).1⟩

/-- Every interval coarse space admits a compatible linear order. -/
theorem IsIntervalCoarseSpace.admitsCompatibleLinearOrder [CoarseSpace X] {l : LinearOrder X}
    (h : IsIntervalCoarseSpace l) : AdmitsCompatibleLinearOrder X :=
  h.isCompatibleLinearOrder.admitsCompatibleLinearOrder

private lemma exists_min_of_mem_pairFamily (l : LinearOrder X) (A : pairFamily X) :
    ∃ m ∈ (A.1 : Set X), ∀ z ∈ (A.1 : Set X), l.le m z := by
  let _ : LinearOrder X := l
  rcases Set.ncard_eq_two.mp A.2 with ⟨x, y, _, hEq⟩
  rcases le_total x y with hxy | hyx
  · refine ⟨x, hEq ▸ mem_insert x {y}, fun z hz ↦ ?_⟩
    rcases mem_insert_iff.mp (hEq ▸ hz) with rfl | hzy
    exacts [le_rfl, mem_singleton_iff.mp hzy ▸ hxy]
  · refine ⟨y, hEq ▸ mem_insert_of_mem x (mem_singleton y), fun z hz ↦ ?_⟩
    rcases mem_insert_iff.mp (hEq ▸ hz) with rfl | hzy
    exacts [hyx, (mem_singleton_iff.mp hzy).ge]

/-- **Minimum $2$-Selector Theorem**: if `l : LinearOrder X` is compatible with `CoarseSpace X`,
then selecting the `l`-minimum of each $2$-element subset yields a coarse $2$-selector on `X`. -/
theorem IsCompatibleLinearOrder.hasTwoSelector [CoarseSpace X] {l : LinearOrder X}
    (hl : IsCompatibleLinearOrder l) : HasTwoSelector X := by
  classical
  let f : pairFamily X → X := fun A ↦ Classical.choose (exists_min_of_mem_pairFamily l A)
  have hfm : ∀ A : pairFamily X, f A ∈ (A.1 : Set X) :=
    fun A ↦ (Classical.choose_spec (exists_min_of_mem_pairFamily l A)).1
  have hfle : ∀ (A : pairFamily X), ∀ z ∈ (A.1 : Set X), l.le (f A) z :=
    fun A ↦ (Classical.choose_spec (exists_min_of_mem_pairFamily l A)).2
  refine ⟨f, fun W hW ↦ ?_, hfm⟩
  rcases isControlled_nonemptySet_iff.mp (isControlled_subtype_iff.mp hW) with ⟨E₀, hE₀, hWE₀⟩
  let E : SetRel X X := SetRel.id ∪ E₀ ∪ E₀.inv
  have hE_symm : E.IsSymm := isSymm_id_union_inv E₀
  have hE₀E : E₀ ⊆ E := subset_union_right.trans subset_union_left
  rcases hl hE₀.symm_refl_superset with ⟨F, hF, _, hcomp⟩
  refine hF.symm_refl_superset.mono ?_
  rintro _ ⟨⟨A, B⟩, hpW, rfl⟩; dsimp only [Prod.map_apply]
  have hexp : (A.1, B.1) ∈ expRel E := expRel_mono hE₀E (hWE₀ ⟨(A, B), hpW, rfl⟩)
  let _ : LinearOrder X := l
  rcases lt_trichotomy (f A) (f B) with hlt | hEq | hgt
  · refine Or.inl (Or.inr ?_); by_contra hnotF
    rcases hexp.1 (hfm A) with ⟨b, hbB, hbfA⟩
    exact not_le_of_gt ((hcomp (f A) (f B) fun ⟨z, hz, hzF⟩ ↦
      hnotF (by rwa [← mem_singleton_iff.mp hz])).1 hlt b
      ⟨f A, mem_singleton _, hE_symm.symm _ _ hbfA⟩) (hfle B b hbB)
  · exact Or.inl (Or.inl hEq)
  · refine Or.inr ?_; by_contra hnotFinv
    rcases hexp.2 (hfm B) with ⟨a, haA, hafB⟩
    exact not_le_of_gt ((hcomp (f B) (f A) fun ⟨z, hz, hzF⟩ ↦
      hnotFinv (by change (f B, f A) ∈ F; rwa [← mem_singleton_iff.mp hz])).1 hgt a
      ⟨f B, mem_singleton _, hE_symm.symm _ _ hafB⟩) (hfle A a haA)

/-- Every coarse space admitting a compatible linear order admits a coarse $2$-selector. -/
theorem AdmitsCompatibleLinearOrder.hasTwoSelector [CoarseSpace X]
    (h : AdmitsCompatibleLinearOrder X) : HasTwoSelector X := let ⟨_, hl⟩ := h; hl.hasTwoSelector

/-- Every interval coarse space admits a coarse $2$-selector. -/
theorem IsIntervalCoarseSpace.hasTwoSelector [CoarseSpace X] {l : LinearOrder X}
    (h : IsIntervalCoarseSpace l) : HasTwoSelector X := h.isCompatibleLinearOrder.hasTwoSelector

end CompatibleLinearOrder

section IntervalWitnesses

/-- `(ℝ, ofPseudoMetricSpace ℝ)` is an interval coarse space for its standard linear order. -/
theorem isIntervalCoarseSpace_ofPseudoMetricSpace_real :
    @IsIntervalCoarseSpace ℝ (ofPseudoMetricSpace ℝ) inferInstance := by
  intro E hE; rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, hR₀, hR⟩
  refine ⟨{ p : ℝ × ℝ | dist p.1 p.2 ≤ R },
    ⟨isControlled_ofPseudoMetricSpace_iff.mpr ⟨R, hR₀, fun _ hp ↦ hp⟩, fun x ↦ ?_⟩, fun p ↦ hR p⟩
  refine ⟨x - R, x + R, by linarith, by linarith, Set.ext fun y ↦ ?_⟩
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, Real.dist_eq,
    abs_sub_le_iff, Set.mem_Icc]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h₁, h₂⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- `(ℤ, ofPseudoMetricSpace ℤ)` is an interval coarse space for its standard linear order. -/
theorem isIntervalCoarseSpace_ofPseudoMetricSpace_int :
    @IsIntervalCoarseSpace ℤ (ofPseudoMetricSpace ℤ) inferInstance := by
  intro E hE; rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
  let N : ℕ := ⌈R⌉₊
  refine ⟨{ p : ℤ × ℤ | dist p.1 p.2 ≤ (N : ℝ) },
    ⟨isControlled_ofPseudoMetricSpace_iff.mpr ⟨N, Nat.cast_nonneg N, fun _ hp ↦ hp⟩, fun x ↦ ?_⟩,
    fun p hp ↦ (hR p hp).trans (Nat.le_ceil R)⟩
  refine ⟨x - (N : ℤ), x + (N : ℤ), by omega, by omega, Set.ext fun y ↦ ?_⟩
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, Int.dist_eq,
    abs_sub_le_iff, Set.mem_Icc]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by exact_mod_cast (by linarith : (x : ℝ) - (N : ℝ) ≤ (y : ℝ)),
      by exact_mod_cast (by linarith : (y : ℝ) ≤ (x : ℝ) + (N : ℝ))⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by linarith [show (x : ℝ) - (N : ℝ) ≤ (y : ℝ) by exact_mod_cast h₁],
      by linarith [show (y : ℝ) ≤ (x : ℝ) + (N : ℝ) by exact_mod_cast h₂]⟩⟩

/-- `(ℕ, ofPseudoMetricSpace ℕ)` is an interval coarse space for its standard linear order. -/
theorem isIntervalCoarseSpace_ofPseudoMetricSpace_nat :
    @IsIntervalCoarseSpace ℕ (ofPseudoMetricSpace ℕ) inferInstance := by
  intro E hE; rcases isControlled_ofPseudoMetricSpace_iff.mp hE with ⟨R, _, hR⟩
  let N : ℕ := ⌈R⌉₊
  refine ⟨{ p : ℕ × ℕ | dist p.1 p.2 ≤ (N : ℝ) },
    ⟨isControlled_ofPseudoMetricSpace_iff.mpr ⟨N, Nat.cast_nonneg N, fun _ hp ↦ hp⟩, fun x ↦ ?_⟩,
    fun p hp ↦ (hR p hp).trans (Nat.le_ceil R)⟩
  refine ⟨x - N, x + N, Nat.sub_le x N, Nat.le_add_right x N, Set.ext fun y ↦ ?_⟩
  simp only [SetRel.mem_image, mem_singleton_iff, exists_eq_left, Set.mem_ofPred_eq, Nat.dist_eq,
    abs_sub_le_iff, Set.mem_Icc]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, by exact_mod_cast (by linarith : (y : ℝ) ≤ (x : ℝ) + (N : ℝ))⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by linarith [show (x : ℝ) ≤ (y : ℝ) + (N : ℝ) by exact_mod_cast (by omega)],
      by linarith [show (y : ℝ) ≤ (x : ℝ) + (N : ℝ) by exact_mod_cast h₂]⟩⟩
  have hxle : x ≤ y + N := by exact_mod_cast (by linarith : (x : ℝ) ≤ (y : ℝ) + (N : ℝ))
  omega

/-- `(ℕ, ofPseudoMetricSpace ℕ)` admits a compatible linear order. -/
theorem admitsCompatibleLinearOrder_ofPseudoMetricSpace_nat :
    @AdmitsCompatibleLinearOrder ℕ (ofPseudoMetricSpace ℕ) := by
  let _ := ofPseudoMetricSpace ℕ
  exact isIntervalCoarseSpace_ofPseudoMetricSpace_nat.admitsCompatibleLinearOrder

/-- `(ℤ, ofPseudoMetricSpace ℤ)` admits a compatible linear order. -/
theorem admitsCompatibleLinearOrder_ofPseudoMetricSpace_int :
    @AdmitsCompatibleLinearOrder ℤ (ofPseudoMetricSpace ℤ) := by
  let _ := ofPseudoMetricSpace ℤ
  exact isIntervalCoarseSpace_ofPseudoMetricSpace_int.admitsCompatibleLinearOrder

/-- `(ℝ, ofPseudoMetricSpace ℝ)` admits a compatible linear order. -/
theorem admitsCompatibleLinearOrder_ofPseudoMetricSpace_real :
    @AdmitsCompatibleLinearOrder ℝ (ofPseudoMetricSpace ℝ) := by
  let _ := ofPseudoMetricSpace ℝ
  exact isIntervalCoarseSpace_ofPseudoMetricSpace_real.admitsCompatibleLinearOrder

private def zigZagCode (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

private lemma zigZagCode_injective : Function.Injective zigZagCode := by
  intro a b h; unfold zigZagCode at h; split_ifs at h <;> omega

@[instance_reducible] private def zigZagLinearOrder : LinearOrder ℤ where
  le a b := zigZagCode a ≤ zigZagCode b
  lt a b := zigZagCode a < zigZagCode b
  le_refl _ := le_rfl
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := zigZagCode_injective (Nat.le_antisymm h₁ h₂)
  le_total a b := Nat.le_total (zigZagCode a) (zigZagCode b)
  toDecidableLE a b := inferInstanceAs (Decidable (zigZagCode a ≤ zigZagCode b))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (zigZagCode a < zigZagCode b))
  min a b := if zigZagCode a ≤ zigZagCode b then a else b
  max a b := if zigZagCode a ≤ zigZagCode b then b else a
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare a b :=
    if zigZagCode a < zigZagCode b then .lt else if a = b then .eq else .gt
  compare_eq_compareOfLessAndEq _ _ := rfl

/-- Negative witness: there exists a `LinearOrder ℤ` not compatible with `ofPseudoMetricSpace ℤ`. -/
theorem exists_not_isCompatibleLinearOrder_ofPseudoMetricSpace_int :
    ∃ l : LinearOrder ℤ, ¬ @IsCompatibleLinearOrder ℤ (ofPseudoMetricSpace ℤ) l := by
  refine ⟨zigZagLinearOrder, fun hcomp ↦ ?_⟩
  let E : SetRel ℤ ℤ := { p : ℤ × ℤ | dist p.1 p.2 ≤ 1 }
  rcases hcomp (isControlled_ofPseudoMetricSpace_iff.mpr ⟨1, zero_le_one, fun _ hp ↦ hp⟩ :
    @IsControlled ℤ (ofPseudoMetricSpace ℤ) E) with ⟨F, hF, _, hord⟩
  rcases isControlled_ofPseudoMetricSpace_iff.mp hF with ⟨R, _, hR⟩
  let N : ℕ := ⌈R⌉₊ + 2
  let x : ℤ := (N : ℤ); let y : ℤ := -((N + 1 : ℕ) : ℤ); let x' : ℤ := ((N + 1 : ℕ) : ℤ)
  have hy_notMem : y ∉ F.image {x} := fun ⟨z, hz, hzy⟩ ↦ by
    have hd : dist x y ≤ R := hR (x, y) (mem_singleton_iff.mp hz ▸ hzy)
    have hval : (x : ℝ) - (y : ℝ) = 2 * (⌈R⌉₊ : ℝ) + 5 := by simp only [x, y, N]; push_cast; ring
    rw [Int.dist_eq, hval, abs_of_nonneg (by positivity)] at hd
    linarith [Nat.le_ceil R, Nat.cast_nonneg (α := ℝ) ⌈R⌉₊]
  have hxy_code : zigZagCode x < zigZagCode y := by
    simp only [zigZagCode, x, y, N]; split_ifs <;> omega
  have hx'_mem : x' ∈ E.image {x} := ⟨x, mem_singleton x, by
    change dist x x' ≤ 1; rw [Int.dist_eq]; simp only [x, x']; push_cast; norm_num⟩
  have hx'y_code : zigZagCode x' < zigZagCode y := (hord x y hy_notMem).1 hxy_code x' hx'_mem
  simp only [zigZagCode, x', y, N] at hx'y_code; split_ifs at hx'y_code <;> omega

end IntervalWitnesses

end Papers.arxiv_2104_10654
