module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingyuan Ye, "Syntax and Consequence
   Relations -- A Categorical Perspective", arXiv:2109.04291, https://arxiv.org/abs/2109.04291.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_04291.ConsequenceCategory
public import Papers.arxiv_2109_04291.PolynomialProjective

import Mathlib.Order.PrimeIdeal

/-!
# Projective Quotients and Categorical Algebraisation of Consequence Relations

This module formalizes the second half of Section 6 ("Projective Objects and Algebraisation",
lines 846–848 and 958–974 of `algebraisation.tex`) of Lingyuan Ye, *Syntax and Consequence
Relations — A Categorical Perspective* (`arXiv:2109.04291`), together with end-to-end integration
across the syntactic, algebraic, quotient-monad, and consequence-category developments, under
standard Lean axioms:

1. **Lifting quotient morphisms and faithful representations from projective sources**:
   Whenever `q₁.src` is projective in `Type u ⥤ SupLat.{u}`, every morphism `ρ : q₁.tgt ⟶ q₂.tgt`
   between quotient functors lifts along `q₂.hom` to a morphism `(τ, ρ) : q₁ ⟶ q₂` in `QuoCat.{u}`
   (`liftQuoHomOfProjective`, `exists_quoHom_of_projective`). Consequently, faithful
   representability out of a projective source reduces to the existence of a functorial injection
   (monomorphism) between closed-theory functors (`exists_isFaithfulRep_iff_exists_isFuncInjection`,
   `exists_isFaithfulConsequenceRep_iff_exists_isFuncInjection`).
2. **Quotient-isomorphism criterion for equivalence of consequence relations**:
   When both `q₁.src` and `q₂.src` are projective in `Type u ⥤ SupLat.{u}`, any natural isomorphism
   `ρ : q₁.tgt ≅ q₂.tgt` upgrades to a `QuoEquiv q₁ q₂` (`quoEquivOfTgtIso`), so
   `AreEquivalentQuo q₁ q₂ ↔ Nonempty (q₁.tgt ≅ q₂.tgt)` (`areEquivalentQuo_iff_nonempty_tgt_iso`)
   and `AreEquivalentConsequence C₁ C₂ ↔ Nonempty (closedTheoriesFunctor C₁ ≅
   closedTheoriesFunctor C₂)` (`areEquivalentConsequence_iff_closedTheories_iso`). Sharpness of the
   projectivity hypothesis is witnessed by `not_areEquivalentQuo_indiscrete_idObj`.
3. **Categorical Blok–Pigozzi–Galatos–Tsinakis algebraisation and inverse-substitution mates**:
   Combining projectivity of `powerFormulaFunctor S`, `powerEqFunctor S`, and
   `powerSequentFunctor S n m` yields unconditional closed-theory isomorphism criteria for
   algebraisability (`isAlgebraisableBy_iff_closedTheories_iso`,
   `isAlgebraisable_iff_exists_closedTheories_iso`) and `(n, m)`-sequent equivalence
   (`areEquivalentConsequence_powerSequent_iff_closedTheories_iso`). Via Galois-connection mate
   duality (`supLat_iso_comm_leftAdj_iff_comm_rightAdj`), natural isomorphisms
   `closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂` correspond bijectively to families of
   order isomorphisms `Th_⊢(X) ≃o Th_⊨(X)` commuting with inverse substitutions
   (`closedTheoriesNatIsoEquivOrderIsoCommInverseSubst`,
   `isAlgebraisableBy_iff_orderIso_comm_inverseSubst`,
   `isAlgebraisableBy_iff_orderIso_comm_preimage`).
4. **Integration with equational varieties, quotient monads, and Lindenbaum–Tarski algebras**:
   Algebraisability by an equational variety `IsAlgVariety 𝒦` is characterized through its quotient
   monad `varietyMonad 𝒦` and `MonadQuotient (syntacticMonad S)`
   (`isAlgebraisableBy_variety_iff_toVarietyMonad`,
   `exists_variety_isAlgebraisableBy_iff_exists_monadQuotient`), and theorems of an algebraised
   logic coincide with satisfaction in `lindenbaumTarskiModel (toVarietyMonad 𝒦) X`
   (`ConsequenceEquiv.entails_empty_iff_lindenbaumTarski`,
   `ConsequenceEquiv.toVarietyMonad_eq_iff_entails_empty`).
5. **Concrete propositional benchmark and non-isomorphism separation**:
   Using Boolean prime ideals, `algStructuralConsequenceRel boolAlgVariety` coincides with
   `algStructuralConsequenceRel {boolPropMonadAlg}`, yielding the natural isomorphism
   `boolPropClosedTheoriesIsoBoolAlgVariety : closedTheoriesFunctor boolPropConsequenceRel ≅
   closedTheoriesFunctor (algStructuralConsequenceRel boolAlgVariety)`, contrasted with explicit
   non-isomorphism witnesses (`isEmpty_closedTheories_iso_botRel_emptyAlgSignature`,
   `isEmpty_closedTheories_iso_boolProp_botRel`).

## Main declarations

- `Papers.arxiv_2109_04291.liftQuoHomOfProjective`,
  `Papers.arxiv_2109_04291.exists_quoHom_of_projective`,
  `Papers.arxiv_2109_04291.exists_isFaithfulRep_iff_exists_isFuncInjection`,
  `Papers.arxiv_2109_04291.exists_isFaithfulConsequenceRep_iff_exists_isFuncInjection`
- `Papers.arxiv_2109_04291.quoEquivOfTgtIso`,
  `Papers.arxiv_2109_04291.areEquivalentQuo_iff_nonempty_tgt_iso`,
  `Papers.arxiv_2109_04291.consequenceEquivOfClosedTheoriesIso`,
  `Papers.arxiv_2109_04291.areEquivalentConsequence_iff_closedTheories_iso`,
  `Papers.arxiv_2109_04291.not_areEquivalentQuo_indiscrete_idObj`
- `Papers.arxiv_2109_04291.isAlgebraisableBy_iff_closedTheories_iso`,
  `Papers.arxiv_2109_04291.isAlgebraisable_iff_exists_closedTheories_iso`,
  `Papers.arxiv_2109_04291.areEquivalentConsequence_powerSequent_iff_closedTheories_iso`,
  `Papers.arxiv_2109_04291.CommutesWithInverseSubst`,
  `Papers.arxiv_2109_04291.closedTheoriesNatIsoEquivOrderIsoCommInverseSubst`,
  `Papers.arxiv_2109_04291.isAlgebraisableBy_iff_orderIso_comm_inverseSubst`,
  `Papers.arxiv_2109_04291.isAlgebraisableBy_iff_orderIso_comm_preimage`
- `Papers.arxiv_2109_04291.IsAlgebraisableByMonadQuotient`,
  `Papers.arxiv_2109_04291.exists_variety_isAlgebraisableBy_iff_exists_monadQuotient`,
  `Papers.arxiv_2109_04291.ConsequenceEquiv.entails_empty_iff_lindenbaumTarski`,
  `Papers.arxiv_2109_04291.ConsequenceEquiv.toVarietyMonad_eq_iff_entails_empty`
- `Papers.arxiv_2109_04291.algStructuralConsequenceRel_boolAlgVariety_eq_singleton`,
  `Papers.arxiv_2109_04291.isAlgebraisableBy_boolPropConsequenceRel_boolAlgVariety`,
  `Papers.arxiv_2109_04291.boolPropClosedTheoriesIsoBoolAlgVariety`,
  `Papers.arxiv_2109_04291.isEmpty_closedTheories_iso_botRel_emptyAlgSignature`

## Source correspondence

- Lifting quotient morphisms from projective objects (`algebraisation.tex` lines 958–965):
  `liftQuoHomOfProjective`, `liftQuoHomOfProjective_ρ`, `exists_quoHom_of_projective`,
  `quoHom_ρ_surjective_of_projective`, `liftConsequenceTranslationOfProjective`,
  `exists_isFaithfulRep_iff_exists_isFuncInjection`,
  `exists_isFaithfulConsequenceRep_iff_exists_isFuncInjection`.
- Corollary 6.5 (`cor:isoalgebraisation`, lines 966–974): `quoEquivOfTgtIso`,
  `areEquivalentQuo_iff_nonempty_tgt_iso`, `consequenceEquivOfClosedTheoriesIso`,
  `areEquivalentConsequence_iff_closedTheories_iso`, `not_areEquivalentQuo_indiscrete_idObj`,
  `not_areEquivalentConsequence_indiscrete_botRel`.
- Blok–Pigozzi–Galatos–Tsinakis algebraisation and inverse-substitution commutation
  (lines 846–848, 929–930, 966–974): `consequenceEquivAlgOfClosedTheoriesIso`,
  `isAlgebraisableBy_iff_closedTheories_iso`, `isAlgebraisable_iff_exists_closedTheories_iso`,
  `areEquivalentConsequence_powerSequent_iff_closedTheories_iso`,
  `supLat_iso_comm_leftAdj_iff_comm_rightAdj`, `CommutesWithInverseSubst`,
  `closedTheoriesNatIsoEquivOrderIsoCommInverseSubst`,
  `isAlgebraisableBy_iff_orderIso_comm_inverseSubst`,
  `isAlgebraisableBy_iff_orderIso_comm_preimage`.
- Integration with Section 4 varieties, quotient monads, and Lindenbaum–Tarski algebras
  (lines 645–724 & 844): `isAlgebraisableBy_variety_iff_toVarietyMonad`,
  `IsAlgebraisableByMonadQuotient`, `exists_variety_isAlgebraisableBy_iff_exists_monadQuotient`,
  `algValid_iff_varietyLindenbaumTarski`, `ConsequenceEquiv.entails_empty_iff_lindenbaumTarski`,
  `ConsequenceEquiv.toVarietyMonad_eq_iff_entails_empty`,
  `algStructuralConsequenceRel_boolAlgVariety_eq_singleton`,
  `boolPropClosedTheoriesIsoBoolAlgVariety`,
  `isEmpty_closedTheories_iso_botRel_emptyAlgSignature`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_04291

open CategoryTheory Order Function Set

universe u v₁ u₁

/-! ### Part 1: Lifting Quotient Morphisms and Representations from Projective Sources -/

/-- Lift a morphism `ρ : q₁.tgt ⟶ q₂.tgt` between quotient functors to a morphism `q₁ ⟶ q₂` in
`QuoCat.{u}` whenever `q₁.src` is projective in `Type u ⥤ SupLat.{u}`, by factoring `q₁.hom ≫ ρ`
through the epimorphism `q₂.hom`. -/
noncomputable def liftQuoHomOfProjective {q₁ q₂ : QuoCat.{u}} [Projective q₁.src]
    (ρ : q₁.tgt ⟶ q₂.tgt) : q₁ ⟶ q₂ where
  τ := Projective.factorThru (q₁.hom ≫ ρ) q₂.hom
  ρ := ρ
  comm := by exact (Projective.factorThru_comp (q₁.hom ≫ ρ) q₂.hom).symm

/-- The codomain component of `liftQuoHomOfProjective ρ` is `ρ`. -/
@[simp, grind =] theorem liftQuoHomOfProjective_ρ {q₁ q₂ : QuoCat.{u}} [Projective q₁.src]
    (ρ : q₁.tgt ⟶ q₂.tgt) : (liftQuoHomOfProjective ρ).ρ = ρ := rfl

/-- Square commutativity `q₁.hom ≫ ρ = (liftQuoHomOfProjective ρ).τ ≫ q₂.hom`. -/
theorem liftQuoHomOfProjective_comm {q₁ q₂ : QuoCat.{u}} [Projective q₁.src]
    (ρ : q₁.tgt ⟶ q₂.tgt) : q₁.hom ≫ ρ = (liftQuoHomOfProjective ρ).τ ≫ q₂.hom :=
  (liftQuoHomOfProjective ρ).comm

/-- Whenever `q₁.src` is projective in `Type u ⥤ SupLat.{u}`, every morphism `ρ : q₁.tgt ⟶ q₂.tgt`
lifts along `q₂.hom` to a domain translation `τ : q₁.src ⟶ q₂.src` making `(τ, ρ) : q₁ ⟶ q₂` a
morphism in `QuoCat.{u}`. -/
theorem exists_quoHom_of_projective (q₁ q₂ : QuoCat.{u}) [Projective q₁.src]
    (ρ : q₁.tgt ⟶ q₂.tgt) : ∃ τ : q₁.src ⟶ q₂.src, q₁.hom ≫ ρ = τ ≫ q₂.hom :=
  ⟨(liftQuoHomOfProjective ρ).τ, (liftQuoHomOfProjective ρ).comm⟩

/-- When `q₁.src` is projective in `Type u ⥤ SupLat.{u}`, the codomain projection
`(q₁ ⟶ q₂) → (q₁.tgt ⟶ q₂.tgt)` in `QuoCat.{u}` is surjective. -/
theorem quoHom_ρ_surjective_of_projective (q₁ q₂ : QuoCat.{u}) [Projective q₁.src] :
    Function.Surjective (QuoCat.Hom.ρ : (q₁ ⟶ q₂) → (q₁.tgt ⟶ q₂.tgt)) :=
  fun ρ => ⟨liftQuoHomOfProjective ρ, rfl⟩

/-- Lift a closed-theory morphism `ρ : closedTheoriesFunctor C₁ ⟶ closedTheoriesFunctor C₂` to a
domain translation `𝒜₁ ⟶ 𝒜₂` when `𝒜₁` is projective in `Type u ⥤ SupLat.{u}`. -/
noncomputable def liftConsequenceTranslationOfProjective {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    [hProj : Projective 𝒜₁] {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    (ρ : closedTheoriesFunctor C₁ ⟶ closedTheoriesFunctor C₂) : 𝒜₁ ⟶ 𝒜₂ :=
  have _ : Projective C₁.toQuoObj.src := hProj
  (liftQuoHomOfProjective (q₁ := C₁.toQuoObj) (q₂ := C₂.toQuoObj) ρ).τ

/-- `liftConsequenceTranslationOfProjective ρ` intertwines `closedTheoriesNatTrans C₁` and
`closedTheoriesNatTrans C₂` with `ρ`. -/
theorem liftConsequenceTranslationOfProjective_comm {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    [hProj : Projective 𝒜₁] {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    (ρ : closedTheoriesFunctor C₁ ⟶ closedTheoriesFunctor C₂) :
    closedTheoriesNatTrans C₁ ≫ ρ =
      liftConsequenceTranslationOfProjective ρ ≫ closedTheoriesNatTrans C₂ :=
  have _ : Projective C₁.toQuoObj.src := hProj
  (liftQuoHomOfProjective (q₁ := C₁.toQuoObj) (q₂ := C₂.toQuoObj) ρ).comm

/-- `liftConsequenceTranslationOfProjective ρ` is a consequence translation from `C₁` to `C₂`. -/
theorem isConsequenceTranslation_liftOfProjective {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    [Projective 𝒜₁] {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    (ρ : closedTheoriesFunctor C₁ ⟶ closedTheoriesFunctor C₂) :
    IsConsequenceTranslation C₁ C₂ (liftConsequenceTranslationOfProjective ρ) := by
  refine (existsUnique_closedTheories_hom_iff_isConsequenceTranslation C₁ C₂ _).mp ?_
  exact ⟨ρ, liftConsequenceTranslationOfProjective_comm ρ, fun _ h' =>
    QuoCat.hom_ρ_unique (q₁ := C₁.toQuoObj) (q₂ := C₂.toQuoObj) h'
      (liftConsequenceTranslationOfProjective_comm ρ)⟩

/-- For projective `q₁.src`, `q₁` is faithfully represented in `q₂` along some morphism in
`QuoCat.{u}` iff there exists a functorial injection `ρ : q₁.tgt ⟶ q₂.tgt`. -/
theorem exists_isFaithfulRep_iff_exists_isFuncInjection (q₁ q₂ : QuoCat.{u}) [Projective q₁.src] :
    (∃ m : q₁ ⟶ q₂, m.IsFaithfulRep) ↔ ∃ ρ : q₁.tgt ⟶ q₂.tgt, IsFuncInjection ρ :=
  ⟨fun ⟨m, hm⟩ => ⟨m.ρ, m.isFaithfulRep_iff_isFuncInjection.mp hm⟩,
   fun ⟨ρ, hρ⟩ =>
     ⟨liftQuoHomOfProjective ρ,
      (liftQuoHomOfProjective ρ).isFaithfulRep_iff_isFuncInjection.mpr hρ⟩⟩

/-- Monomorphism phrasing of faithful representability out of a projective `QuoCat.{u}` source. -/
theorem exists_isFaithfulRep_iff_exists_mono (q₁ q₂ : QuoCat.{u}) [Projective q₁.src] :
    (∃ m : q₁ ⟶ q₂, m.IsFaithfulRep) ↔ ∃ ρ : q₁.tgt ⟶ q₂.tgt, Mono ρ :=
  (exists_isFaithfulRep_iff_exists_isFuncInjection q₁ q₂).trans
    (exists_congr fun ρ => isFuncInjection_iff_mono ρ)

/-- For projective `𝒜₁`, `C₁ : StructuralConsequenceRel 𝒜₁` admits a faithful consequence
representation into `C₂` iff `closedTheoriesFunctor C₁` embeds into `closedTheoriesFunctor C₂` via
a functorial injection. -/
theorem exists_isFaithfulConsequenceRep_iff_exists_isFuncInjection
    {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}} [hProj : Projective 𝒜₁]
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) :
    (∃ τ : 𝒜₁ ⟶ 𝒜₂, IsFaithfulConsequenceRep C₁ C₂ τ) ↔
      ∃ ρ : closedTheoriesFunctor C₁ ⟶ closedTheoriesFunctor C₂, IsFuncInjection ρ := by
  have _ : Projective C₁.toQuoObj.src := hProj
  constructor
  · rintro ⟨τ, hτ⟩
    have hImg := (isFaithfulConsequenceRep_iff_exhibitsFuncImage C₁ C₂ τ).mp hτ
    rcases hImg with ⟨_, ρ, hinj, _⟩
    exact ⟨ρ, hinj⟩
  · rintro ⟨ρ, hinj⟩
    obtain ⟨m, hm⟩ :=
      (exists_isFaithfulRep_iff_exists_isFuncInjection C₁.toQuoObj C₂.toQuoObj).mpr ⟨ρ, hinj⟩
    refine ⟨m.τ, fun X x y => ?_⟩
    have hxy := hm X x y
    dsimp only [StructuralConsequenceRel.toQuoObj_src] at hxy
    rwa [StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel,
      StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel] at hxy

/-- Monomorphism phrasing of `exists_isFaithfulConsequenceRep_iff_exists_isFuncInjection`. -/
theorem exists_isFaithfulConsequenceRep_iff_exists_mono
    {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}} [Projective 𝒜₁]
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) :
    (∃ τ : 𝒜₁ ⟶ 𝒜₂, IsFaithfulConsequenceRep C₁ C₂ τ) ↔
      ∃ ρ : closedTheoriesFunctor C₁ ⟶ closedTheoriesFunctor C₂, Mono ρ :=
  (exists_isFaithfulConsequenceRep_iff_exists_isFuncInjection C₁ C₂).trans
    (exists_congr fun ρ => isFuncInjection_iff_mono ρ)

/-! ### Part 2: Quotient Isomorphism Criterion for Equivalence of Consequence Relations -/

/-- Upgrade any natural isomorphism `ρ : q₁.tgt ≅ q₂.tgt` to a bundled `QuoEquiv q₁ q₂` when both
`q₁.src` and `q₂.src` are projective in `Type u ⥤ SupLat.{u}`. -/
noncomputable def quoEquivOfTgtIso {q₁ q₂ : QuoCat.{u}} [Projective q₁.src] [Projective q₂.src]
    (ρ : q₁.tgt ≅ q₂.tgt) : QuoEquiv q₁ q₂ where
  τ := (liftQuoHomOfProjective (q₁ := q₁) (q₂ := q₂) ρ.hom).τ
  δ := (liftQuoHomOfProjective (q₁ := q₂) (q₂ := q₁) ρ.inv).τ
  ρ := ρ
  comm_hom := by exact (liftQuoHomOfProjective (q₁ := q₁) (q₂ := q₂) ρ.hom).comm
  comm_inv := by exact (liftQuoHomOfProjective (q₁ := q₂) (q₂ := q₁) ρ.inv).comm

/-- The underlying target isomorphism of `quoEquivOfTgtIso ρ` is `ρ`. -/
@[simp, grind =] theorem quoEquivOfTgtIso_ρ {q₁ q₂ : QuoCat.{u}}
    [Projective q₁.src] [Projective q₂.src] (ρ : q₁.tgt ≅ q₂.tgt) :
    (quoEquivOfTgtIso ρ).ρ = ρ := rfl

/-- Two quotients `q₁, q₂ : QuoCat.{u}` of projective objects in `Type u ⥤ SupLat.{u}` are
equivalent as consequence relations if and only if their quotient functors `q₁.tgt` and `q₂.tgt`
are naturally isomorphic. -/
theorem areEquivalentQuo_iff_nonempty_tgt_iso (q₁ q₂ : QuoCat.{u})
    [Projective q₁.src] [Projective q₂.src] :
    AreEquivalentQuo q₁ q₂ ↔ Nonempty (q₁.tgt ≅ q₂.tgt) :=
  ⟨AreEquivalentQuo.nonempty_tgt_iso, fun ⟨ρ⟩ => ⟨quoEquivOfTgtIso ρ⟩⟩

/-- Upgrade any natural isomorphism `ρ : closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂` to a
bundled `ConsequenceEquiv C₁ C₂` when both `𝒜₁` and `𝒜₂` are projective in `Type u ⥤ SupLat.{u}`. -/
noncomputable def consequenceEquivOfClosedTheoriesIso {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    [h₁ : Projective 𝒜₁] [h₂ : Projective 𝒜₂]
    {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    (ρ : closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂) : ConsequenceEquiv C₁ C₂ :=
  have _ : Projective C₁.toQuoObj.src := h₁
  have _ : Projective C₂.toQuoObj.src := h₂
  quoEquivOfTgtIso (q₁ := C₁.toQuoObj) (q₂ := C₂.toQuoObj) ρ

/-- The underlying closed-theory functor isomorphism of `consequenceEquivOfClosedTheoriesIso ρ` is
`ρ`. -/
@[simp, grind =] theorem consequenceEquivOfClosedTheoriesIso_ρ {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    [Projective 𝒜₁] [Projective 𝒜₂]
    {C₁ : StructuralConsequenceRel 𝒜₁} {C₂ : StructuralConsequenceRel 𝒜₂}
    (ρ : closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂) :
    (consequenceEquivOfClosedTheoriesIso ρ).ρ = ρ := rfl

/-- Two structural consequence relations `C₁` on `𝒜₁` and `C₂` on `𝒜₂` over projective functors in
`Type u ⥤ SupLat.{u}` are equivalent if and only if `closedTheoriesFunctor C₁` and
`closedTheoriesFunctor C₂` are naturally isomorphic. -/
theorem areEquivalentConsequence_iff_closedTheories_iso {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    [h₁ : Projective 𝒜₁] [h₂ : Projective 𝒜₂]
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) :
    AreEquivalentConsequence C₁ C₂ ↔
      Nonempty (closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂) := by
  have _ : Projective C₁.toQuoObj.src := h₁
  have _ : Projective C₂.toQuoObj.src := h₂
  exact areEquivalentQuo_iff_nonempty_tgt_iso C₁.toQuoObj C₂.toQuoObj

private lemma projective_of_retract {𝒞 : Type u₁} [Category.{v₁} 𝒞] {P Q : 𝒞} [Projective P]
    {s : Q ⟶ P} {r : P ⟶ Q} (hsr : s ≫ r = 𝟙 Q) : Projective Q where
  factors {_ _} a q _ := by
    obtain ⟨l, hl⟩ := Projective.factors (r ≫ a) q
    refine ⟨s ≫ l, ?_⟩
    rw [Category.assoc, hl, ← Category.assoc, hsr, Category.id_comp]

/-- The free suplattice functor `freeSupLat.{u}` is projective in `Type u ⥤ SupLat.{u}`. -/
instance instProjectiveFreeSupLat : Projective freeSupLat.{u} := by
  have _ : Projective (𝟭 (Type u)) := isPolynomialFunctor_id.projective
  exact Projective.of_iso (Functor.leftUnitor freeSupLat.{u})
    (projective_comp_freeSupLat (𝟭 (Type u)))

/-- Sharpness of the projectivity hypothesis in `areEquivalentQuo_iff_nonempty_tgt_iso`:
`indiscreteFreeConsequenceRel.toQuoObj` (whose source `freeSupLat` is projective) and
`QuoCat.idObj (closedTheoriesFunctor indiscreteFreeConsequenceRel)` share the exact same quotient
functor `tgt`, yet they are not equivalent in `QuoCat.{u}` because `q₂.src` is not projective. -/
theorem not_areEquivalentQuo_indiscrete_idObj :
    Nonempty (indiscreteFreeConsequenceRel.{u}.toQuoObj.tgt ≅
        (QuoCat.idObj (closedTheoriesFunctor indiscreteFreeConsequenceRel.{u})).tgt) ∧
      ¬ AreEquivalentQuo indiscreteFreeConsequenceRel.{u}.toQuoObj
          (QuoCat.idObj (closedTheoriesFunctor indiscreteFreeConsequenceRel.{u})) := by
  let 𝒬 := closedTheoriesFunctor indiscreteFreeConsequenceRel.{u}
  refine ⟨⟨Iso.refl 𝒬⟩, fun ⟨e⟩ => not_projective_closedTheories_indiscrete.{u} ?_⟩
  let q₁ := indiscreteFreeConsequenceRel.{u}.toQuoObj
  let q₂ := QuoCat.idObj 𝒬
  let δm : 𝒬 ⟶ freeSupLat.{u} := e.δ
  let ρh : 𝒬 ⟶ 𝒬 := e.ρ.hom
  let ρi : 𝒬 ⟶ 𝒬 := e.ρ.inv
  have hinv : ρi = δm ≫ closedTheoriesNatTrans indiscreteFreeConsequenceRel.{u} := by
    have hc := e.comm_inv
    change 𝟙 𝒬 ≫ ρi = δm ≫ closedTheoriesNatTrans indiscreteFreeConsequenceRel.{u} at hc
    simpa using hc
  have hhomInv : ρh ≫ ρi = 𝟙 𝒬 := e.ρ.hom_inv_id
  have hsec : (ρh ≫ δm) ≫ closedTheoriesNatTrans indiscreteFreeConsequenceRel.{u} = 𝟙 𝒬 := by
    rw [Category.assoc, ← hinv, hhomInv]
  exact projective_of_retract hsec

/-- Consequence-level sharpness of projectivity in
`areEquivalentConsequence_iff_closedTheories_iso`:
`indiscreteFreeConsequenceRel` and `botRel (closedTheoriesFunctor indiscreteFreeConsequenceRel)`
have naturally isomorphic closed-theory functors yet are not equivalent consequence relations. -/
theorem not_areEquivalentConsequence_indiscrete_botRel :
    Nonempty (closedTheoriesFunctor indiscreteFreeConsequenceRel.{u} ≅
        closedTheoriesFunctor
          (StructuralConsequenceRel.botRel
            (closedTheoriesFunctor indiscreteFreeConsequenceRel.{u}))) ∧
      ¬ AreEquivalentConsequence indiscreteFreeConsequenceRel.{u}
          (StructuralConsequenceRel.botRel
            (closedTheoriesFunctor indiscreteFreeConsequenceRel.{u})) := by
  let q₁ := indiscreteFreeConsequenceRel.{u}.toQuoObj
  let q₂ := QuoCat.idObj (closedTheoriesFunctor indiscreteFreeConsequenceRel.{u})
  refine ⟨⟨q₂.quoEquivToQuoObj.ρ.trans
      (eqToIso (congrArg closedTheoriesFunctor (QuoCat.idObj_toStructuralConsequenceRel _)))⟩, ?_⟩
  intro hEqv
  have hEqv' : AreEquivalentConsequence q₁.toStructuralConsequenceRel
      q₂.toStructuralConsequenceRel := by
    rwa [StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel,
      QuoCat.idObj_toStructuralConsequenceRel]
  exact not_areEquivalentQuo_indiscrete_idObj.2
    ((areEquivalentQuo_iff_areEquivalentConsequence q₁ q₂).mpr hEqv')

/-! ### Part 3: Blok–Pigozzi–Galatos–Tsinakis Algebraisation & Inverse-Substitution Mates -/

/-- Unconditional equivalence characterization for syntactic formula consequence relations: two
structural consequence relations on `powerFormulaFunctor` are equivalent iff their closed-theory
functors are naturally isomorphic. -/
theorem areEquivalentConsequence_powerFormula_iff_closedTheories_iso {S₁ S₂ : AlgSignature.{u}}
    (C₁ : StructuralConsequenceRel (powerFormulaFunctor S₁))
    (C₂ : StructuralConsequenceRel (powerFormulaFunctor S₂)) :
    AreEquivalentConsequence C₁ C₂ ↔
      Nonempty (closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂) :=
  areEquivalentConsequence_iff_closedTheories_iso C₁ C₂

/-- Unconditional equivalence characterization for `(n, m)`-sequent consequence relations: for any
`C₁` on `powerSequentFunctor S n₁ m₁` and `C₂` on `powerSequentFunctor S n₂ m₂`, `C₁` and `C₂` are
equivalent iff their closed-theory functors are naturally isomorphic. -/
theorem areEquivalentConsequence_powerSequent_iff_closedTheories_iso {S : AlgSignature.{u}}
    {n₁ m₁ n₂ m₂ : ℕ} (C₁ : StructuralConsequenceRel (powerSequentFunctor S n₁ m₁))
    (C₂ : StructuralConsequenceRel (powerSequentFunctor S n₂ m₂)) :
    AreEquivalentConsequence C₁ C₂ ↔
      Nonempty (closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂) :=
  areEquivalentConsequence_iff_closedTheories_iso C₁ C₂

/-- Unconditional algebraisability criterion for `(n, m)`-sequent consequence relations relative to
a class `𝒦` of `(syntacticMonad S)`-algebras. -/
theorem areEquivalentConsequence_powerSequent_alg_iff_closedTheories_iso {S : AlgSignature.{u}}
    {n m : ℕ} (C : StructuralConsequenceRel (powerSequentFunctor S n m))
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    AreEquivalentConsequence C (algStructuralConsequenceRel 𝒦) ↔
      Nonempty (closedTheoriesFunctor C ≅
        closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)) :=
  areEquivalentConsequence_iff_closedTheories_iso C (algStructuralConsequenceRel 𝒦)

/-- Upgrade any natural isomorphism `closedTheoriesFunctor C ≅ closedTheoriesFunctor
(algStructuralConsequenceRel 𝒦)` unconditionally to a `ConsequenceEquiv` witnessing algebraisation
of `C` by `𝒦`. -/
noncomputable def consequenceEquivAlgOfClosedTheoriesIso {S : AlgSignature.{u}}
    {C : StructuralConsequenceRel (powerFormulaFunctor S)}
    {𝒦 : Set ((syntacticMonad S).Algebra)}
    (ρ : closedTheoriesFunctor C ≅ closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)) :
    ConsequenceEquiv C (algStructuralConsequenceRel 𝒦) :=
  consequenceEquivOfClosedTheoriesIso ρ

/-- **Categorical Blok–Pigozzi–Galatos–Tsinakis Algebraisation Theorem** (for a fixed class `𝒦`):
a structural consequence relation `C` on `powerFormulaFunctor S` is algebraised by a class of
syntactic algebras `𝒦` if and only if `closedTheoriesFunctor C` is naturally isomorphic to
`closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)` in `Type u ⥤ SupLat.{u}`. -/
theorem isAlgebraisableBy_iff_closedTheories_iso {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    IsAlgebraisableBy C 𝒦 ↔
      Nonempty (closedTheoriesFunctor C ≅
        closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)) :=
  areEquivalentConsequence_iff_closedTheories_iso C (algStructuralConsequenceRel 𝒦)

/-- **Existential Categorical Algebraisation Theorem**: `C` on `powerFormulaFunctor S` is
algebraisable if and only if `closedTheoriesFunctor C` is naturally isomorphic to
`closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)` for some class `𝒦` of `(syntacticMonad
S)`-algebras. -/
theorem isAlgebraisable_iff_exists_closedTheories_iso {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S)) :
    IsAlgebraisable C ↔
      ∃ 𝒦 : Set ((syntacticMonad S).Algebra),
        Nonempty (closedTheoriesFunctor C ≅
          closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)) :=
  exists_congr fun 𝒦 => isAlgebraisableBy_iff_closedTheories_iso C 𝒦

/-- Unconditional faithful-interpretability criterion into equational consequence `⊨_𝒦`: `C` admits
a faithful consequence representation into `algStructuralConsequenceRel 𝒦` iff
`closedTheoriesFunctor C` embeds into `closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)`. -/
theorem exists_isFaithfulConsequenceRep_alg_iff {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    (∃ τ : powerFormulaFunctor S ⟶ powerEqFunctor S,
        IsFaithfulConsequenceRep C (algStructuralConsequenceRel 𝒦) τ) ↔
      ∃ ρ : closedTheoriesFunctor C ⟶ closedTheoriesFunctor (algStructuralConsequenceRel 𝒦),
        IsFuncInjection ρ :=
  exists_isFaithfulConsequenceRep_iff_exists_isFuncInjection C (algStructuralConsequenceRel 𝒦)

/-- Galois-connection mate duality for order isomorphisms in `SupLat.{u}`: two suplattice morphisms
`l₁ : P₁ ⟶ Q₁` and `l₂ : P₂ ⟶ Q₂` commute with order isomorphisms `eP : P₁ ≃o P₂` and
`eQ : Q₁ ≃o Q₂` if and only if their right adjoints `SupLat.homRightAdj l₁` and
`SupLat.homRightAdj l₂` commute with `eP` and `eQ`. -/
theorem supLat_iso_comm_leftAdj_iff_comm_rightAdj {P₁ Q₁ P₂ Q₂ : SupLat.{u}}
    (l₁ : P₁ ⟶ Q₁) (l₂ : P₂ ⟶ Q₂) (eP : P₁ ≃o P₂) (eQ : Q₁ ≃o Q₂) :
    l₁ ≫ (SupLat.Iso.mk eQ).hom = (SupLat.Iso.mk eP).hom ≫ l₂ ↔
      ∀ y : Q₁, eP (SupLat.homRightAdj l₁ y) = SupLat.homRightAdj l₂ (eQ y) := by
  constructor
  · intro hcomm y
    have hiff : ∀ w : P₂, w ≤ eP (SupLat.homRightAdj l₁ y) ↔ w ≤ SupLat.homRightAdj l₂ (eQ y) :=
      fun w => by
        have hw : eQ (l₁ (eP.symm w)) = l₂ w := by
          have hc := ConcreteCategory.congr_hom hcomm (eP.symm w)
          change eQ (l₁ (eP.symm w)) = l₂ (eP (eP.symm w)) at hc
          rwa [eP.apply_symm_apply] at hc
        calc
          w ≤ eP (SupLat.homRightAdj l₁ y)
              ↔ eP.symm w ≤ SupLat.homRightAdj l₁ y := eP.symm_apply_le.symm
          _ ↔ l₁ (eP.symm w) ≤ y := (SupLat.galoisConnection_homRightAdj l₁ (eP.symm w) y).symm
          _ ↔ eQ (l₁ (eP.symm w)) ≤ eQ y := eQ.map_rel_iff.symm
          _ ↔ l₂ w ≤ eQ y := by rw [hw]
          _ ↔ w ≤ SupLat.homRightAdj l₂ (eQ y) := SupLat.galoisConnection_homRightAdj l₂ w (eQ y)
    exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)
  · intro hradj
    ext x
    change eQ (l₁ x) = l₂ (eP x)
    have hiff : ∀ z : Q₂, eQ (l₁ x) ≤ z ↔ l₂ (eP x) ≤ z := fun z => by
      calc
        eQ (l₁ x) ≤ z ↔ l₁ x ≤ eQ.symm z := (eQ.le_symm_apply).symm
        _ ↔ x ≤ SupLat.homRightAdj l₁ (eQ.symm z) :=
          SupLat.galoisConnection_homRightAdj l₁ x (eQ.symm z)
        _ ↔ eP x ≤ eP (SupLat.homRightAdj l₁ (eQ.symm z)) := eP.map_rel_iff.symm
        _ ↔ eP x ≤ SupLat.homRightAdj l₂ z := by rw [hradj (eQ.symm z), eQ.apply_symm_apply]
        _ ↔ l₂ (eP x) ≤ z := (SupLat.galoisConnection_homRightAdj l₂ (eP x) z).symm
    exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- A family of theory-lattice order isomorphisms `e : ∀ X, Th_{C₁}(X) ≃o Th_{C₂}(X)` commutes with
inverse substitutions when `e_X(f_*(T)) = f_*(e_Y(T))` for all `f : X ⟶ Y` and closed theories
`T ∈ Th_{C₁}(Y)`. -/
def CommutesWithInverseSubst {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (e : ∀ X : Type u, (closedTheoriesFunctor C₁).obj X ≃o (closedTheoriesFunctor C₂).obj X) :
    Prop :=
  ∀ {X Y : Type u} (f : X ⟶ Y) (T : (closedTheoriesFunctor C₁).obj Y),
    (e X ⟨SupLat.homRightAdj (𝒜₁.map f) T.1, C₁.isClosed_homRightAdj f T.2⟩).1 =
      SupLat.homRightAdj (𝒜₂.map f) (e Y T).1

/-- Definitional unfolding of `CommutesWithInverseSubst`. -/
theorem commutesWithInverseSubst_def {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (e : ∀ X : Type u, (closedTheoriesFunctor C₁).obj X ≃o (closedTheoriesFunctor C₂).obj X) :
    CommutesWithInverseSubst C₁ C₂ e ↔
      ∀ {X Y : Type u} (f : X ⟶ Y) (T : (closedTheoriesFunctor C₁).obj Y),
        (e X ⟨SupLat.homRightAdj (𝒜₁.map f) T.1, C₁.isClosed_homRightAdj f T.2⟩).1 =
          SupLat.homRightAdj (𝒜₂.map f) (e Y T).1 := Iff.rfl

/-- Naturality of `SupLat.Iso.mk (e X)` between `closedTheoriesFunctor C₁` and
`closedTheoriesFunctor C₂` in `Type u ⥤ SupLat.{u}` holds if and only if `e` commutes with inverse
substitutions on closed theories. -/
theorem closedTheories_naturality_iff_commutesWithInverseSubst {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂)
    (e : ∀ X : Type u, (closedTheoriesFunctor C₁).obj X ≃o (closedTheoriesFunctor C₂).obj X) :
    (∀ {X Y : Type u} (f : X ⟶ Y),
        (closedTheoriesFunctor C₁).map f ≫ (SupLat.Iso.mk (e Y)).hom =
          (SupLat.Iso.mk (e X)).hom ≫ (closedTheoriesFunctor C₂).map f) ↔
      CommutesWithInverseSubst C₁ C₂ e := by
  refine forall_congr' fun X => forall_congr' fun Y => forall_congr' fun f => ?_
  rw [supLat_iso_comm_leftAdj_iff_comm_rightAdj]
  refine forall_congr' fun T => ?_
  have hT₁ : SupLat.homRightAdj ((closedTheoriesFunctor C₁).map f) T =
      ⟨SupLat.homRightAdj (𝒜₁.map f) T.1, C₁.isClosed_homRightAdj f T.2⟩ :=
    Subtype.ext (homRightAdj_closedTheoriesFunctor_map_coe C₁ f T)
  have hT₂ : (SupLat.homRightAdj ((closedTheoriesFunctor C₂).map f) (e Y T)).1 =
      SupLat.homRightAdj (𝒜₂.map f) (e Y T).1 :=
    homRightAdj_closedTheoriesFunctor_map_coe C₂ f (e Y T)
  rw [hT₁]
  exact ⟨fun h => (congrArg Subtype.val h).trans hT₂,
    fun h => Subtype.ext (h.trans hT₂.symm)⟩

/-- Exact bijection between natural isomorphisms `closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor
C₂` in `Type u ⥤ SupLat.{u}` and families of theory-lattice order isomorphisms commuting with
inverse substitutions. -/
def closedTheoriesNatIsoEquivOrderIsoCommInverseSubst {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) :
    (closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂) ≃
      { e : ∀ X : Type u, (closedTheoriesFunctor C₁).obj X ≃o (closedTheoriesFunctor C₂).obj X //
        CommutesWithInverseSubst C₁ C₂ e } where
  toFun ρ :=
    ⟨fun X => SupLat.isoToOrderIso (ρ.app X),
     (closedTheories_naturality_iff_commutesWithInverseSubst C₁ C₂
        (fun X => SupLat.isoToOrderIso (ρ.app X))).mp (fun {X Y} f => by
          have hnat := ρ.hom.naturality f
          convert hnat using 2 <;> exact SupLat.hom_ext fun _ => rfl)⟩
  invFun e :=
    NatIso.ofComponents (fun X => SupLat.Iso.mk (e.1 X)) fun f =>
      (closedTheories_naturality_iff_commutesWithInverseSubst C₁ C₂ e.1).mpr e.2 f
  left_inv ρ := by
    apply Iso.ext; apply NatTrans.ext; funext X; apply SupLat.hom_ext; intro _; rfl
  right_inv e := by
    apply Subtype.ext; funext X
    exact RelIso.ext fun x => rfl

/-- Propositional existence form of `closedTheoriesNatIsoEquivOrderIsoCommInverseSubst`. -/
theorem nonempty_closedTheories_iso_iff_orderIso_comm_inverseSubst {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) :
    Nonempty (closedTheoriesFunctor C₁ ≅ closedTheoriesFunctor C₂) ↔
      ∃ e : ∀ X : Type u, (closedTheoriesFunctor C₁).obj X ≃o (closedTheoriesFunctor C₂).obj X,
        ∀ {X Y : Type u} (f : X ⟶ Y) (T : (closedTheoriesFunctor C₁).obj Y),
          (e X ⟨SupLat.homRightAdj (𝒜₁.map f) T.1, C₁.isClosed_homRightAdj f T.2⟩).1 =
            SupLat.homRightAdj (𝒜₂.map f) (e Y T).1 :=
  ⟨fun ⟨ρ⟩ => let ⟨e, he⟩ := closedTheoriesNatIsoEquivOrderIsoCommInverseSubst C₁ C₂ ρ; ⟨e, he⟩,
   fun ⟨e, he⟩ => ⟨(closedTheoriesNatIsoEquivOrderIsoCommInverseSubst C₁ C₂).symm ⟨e, he⟩⟩⟩

/-- Inverse-substitution characterization of consequence equivalence over projective sources. -/
theorem areEquivalentConsequence_iff_orderIso_comm_inverseSubst {𝒜₁ 𝒜₂ : Type u ⥤ SupLat.{u}}
    [Projective 𝒜₁] [Projective 𝒜₂]
    (C₁ : StructuralConsequenceRel 𝒜₁) (C₂ : StructuralConsequenceRel 𝒜₂) :
    AreEquivalentConsequence C₁ C₂ ↔
      ∃ e : ∀ X : Type u, (closedTheoriesFunctor C₁).obj X ≃o (closedTheoriesFunctor C₂).obj X,
        CommutesWithInverseSubst C₁ C₂ e :=
  (areEquivalentConsequence_iff_closedTheories_iso C₁ C₂).trans
    (nonempty_closedTheories_iso_iff_orderIso_comm_inverseSubst C₁ C₂)

/-- Explicit preimage formula for right-adjoint inverse substitution on `powerEqFunctor S`:
`SupLat.homRightAdj ((powerEqFunctor S).map f) E = substEqPair f ⁻¹' E`. -/
@[simp, grind =] theorem powerEq_homRightAdj_apply (S : AlgSignature.{u}) {X Y : Type u}
    (f : X ⟶ Y) (E : Set (Formula S Y × Formula S Y)) :
    (dsimp% SupLat.homRightAdj ((powerEqFunctor S).map f) E) = substEqPair f ⁻¹' E := by
  change ⋃₀ {D : Set (Formula S X × Formula S X) | substEqSet f D ⊆ E} = substEqPair f ⁻¹' E
  ext p
  simp only [Set.mem_sUnion, Set.mem_ofPred_eq, Set.mem_preimage]
  refine ⟨fun ⟨D, hD, hp⟩ => hD ⟨p, hp, rfl⟩, fun hp => ⟨{p}, ?_, Set.mem_singleton p⟩⟩
  rw [substEqSet_singleton, Set.singleton_subset_iff]
  exact hp

/-- **Blok–Pigozzi Inverse-Substitution Algebraisation Characterization**: a structural consequence
relation `C` on `powerFormulaFunctor S` is algebraised by `𝒦` if and only if there is a family of
order isomorphisms `e_X : Th_⊢(X) ≃o Th_{⊨_𝒦}(X)` commuting with inverse substitutions along all
variable maps `f : X → Y`. -/
theorem isAlgebraisableBy_iff_orderIso_comm_inverseSubst {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    IsAlgebraisableBy C 𝒦 ↔
      ∃ e : ∀ X : Type u,
          (closedTheoriesFunctor C).obj X ≃o
            (closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)).obj X,
        ∀ {X Y : Type u} (f : X → Y) (T : (closedTheoriesFunctor C).obj Y),
          (e X ⟨SupLat.homRightAdj ((powerFormulaFunctor S).map (TypeCat.ofHom f)) T.1,
            C.isClosed_homRightAdj (TypeCat.ofHom f) T.2⟩).1 =
            SupLat.homRightAdj ((powerEqFunctor S).map (TypeCat.ofHom f)) (e Y T).1 := by
  rw [isAlgebraisableBy_iff_closedTheories_iso,
    nonempty_closedTheories_iso_iff_orderIso_comm_inverseSubst]
  exact exists_congr fun e =>
    ⟨fun h {X Y} f T => h (TypeCat.ofHom f) T, fun h {X Y} f T => h (fun x => f x) T⟩

/-- Concrete set-preimage form of `isAlgebraisableBy_iff_orderIso_comm_inverseSubst`, expressing
inverse substitutions directly as `Formula.substMap f ⁻¹' T.1` and `substEqPair f ⁻¹' (e Y T).1`. -/
theorem isAlgebraisableBy_iff_orderIso_comm_preimage {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (𝒦 : Set ((syntacticMonad S).Algebra)) :
    IsAlgebraisableBy C 𝒦 ↔
      ∃ e : ∀ X : Type u,
          (closedTheoriesFunctor C).obj X ≃o
            (closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)).obj X,
        ∀ {X Y : Type u} (f : X → Y) (T : (closedTheoriesFunctor C).obj Y),
          (e X ⟨Formula.substMap f ⁻¹' (T.1 : Set (Formula S Y)), by
            have hc := C.isClosed_homRightAdj (TypeCat.ofHom f) T.2
            have hEq := powerFormula_homRightAdj_apply S (TypeCat.ofHom f)
              (T.1 : Set (Formula S Y))
            exact hEq ▸ hc⟩).1 =
            substEqPair f ⁻¹' (e Y T).1 := by
  rw [isAlgebraisableBy_iff_orderIso_comm_inverseSubst]
  refine exists_congr fun e => forall_congr' fun X => forall_congr' fun Y =>
    forall_congr' fun f => forall_congr' fun T => ?_
  let TS : Set (Formula S Y) := T.1
  let EY : Set (Formula S Y × Formula S Y) := (e Y T).1
  have hEq : (SupLat.homRightAdj ((powerFormulaFunctor S).map (TypeCat.ofHom f)) T.1 :
      Set (Formula S X)) = Formula.substMap f ⁻¹' TS :=
    powerFormula_homRightAdj_apply S (TypeCat.ofHom f) TS
  have hsub :
      (⟨SupLat.homRightAdj ((powerFormulaFunctor S).map (TypeCat.ofHom f)) T.1,
        C.isClosed_homRightAdj (TypeCat.ofHom f) T.2⟩ : (closedTheoriesFunctor C).obj X) =
      ⟨Formula.substMap f ⁻¹' TS, hEq ▸ C.isClosed_homRightAdj (TypeCat.ofHom f) T.2⟩ :=
    Subtype.ext hEq
  have hEq₂ : (SupLat.homRightAdj ((powerEqFunctor S).map (TypeCat.ofHom f)) (e Y T).1 :
      Set (Formula S X × Formula S X)) = substEqPair f ⁻¹' EY :=
    powerEq_homRightAdj_apply S (TypeCat.ofHom f) EY
  rw [hsub]
  exact ⟨fun h => h.trans hEq₂, fun h => h.trans hEq₂.symm⟩

/-! ### Part 4: Integration with Varieties, Quotient Monads, and Lindenbaum–Tarski Algebras -/

/-- Whenever `𝒦` is an equational variety (`IsAlgVariety 𝒦`), `C` is algebraised by `𝒦` iff `C` is
algebraised by the Eilenberg–Moore algebra image of its quotient monad `toVarietyMonad 𝒦`. -/
theorem isAlgebraisableBy_variety_iff_toVarietyMonad {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    {𝒦 : Set ((syntacticMonad S).Algebra)} (h𝒦 : IsAlgVariety 𝒦) :
    IsAlgebraisableBy C 𝒦 ↔
      IsAlgebraisableBy C (Set.range (Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)).obj) := by
  rw [range_algebraFunctorOfMonadHom_toVarietyMonad h𝒦]

/-- Closed-theory isomorphism characterization of algebraisability by an equational variety `𝒦` via
its quotient monad `varietyMonad 𝒦`. -/
theorem isAlgebraisableBy_variety_iff_closedTheories_iso_toVarietyMonad {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    {𝒦 : Set ((syntacticMonad S).Algebra)} (h𝒦 : IsAlgVariety 𝒦) :
    IsAlgebraisableBy C 𝒦 ↔
      Nonempty (closedTheoriesFunctor C ≅
        closedTheoriesFunctor (algStructuralConsequenceRel
          (Set.range (Monad.algebraFunctorOfMonadHom (toVarietyMonad 𝒦)).obj))) :=
  (isAlgebraisableBy_variety_iff_toVarietyMonad C h𝒦).trans
    (isAlgebraisableBy_iff_closedTheories_iso C _)

/-- Algebraisability of `C : StructuralConsequenceRel (powerFormulaFunctor S)` by the equational
variety cut out by a quotient monad `q : MonadQuotient (syntacticMonad S)`. -/
def IsAlgebraisableByMonadQuotient {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (q : MonadQuotient (syntacticMonad S)) : Prop :=
  IsAlgebraisableBy C (monadQuotientEquivAlgVariety S q).1

/-- Definitional unfolding of `IsAlgebraisableByMonadQuotient`. -/
theorem isAlgebraisableByMonadQuotient_def {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    (q : MonadQuotient (syntacticMonad S)) :
    IsAlgebraisableByMonadQuotient C q ↔
      IsAlgebraisableBy C (monadQuotientEquivAlgVariety S q).1 := Iff.rfl

/-- Evaluating `IsAlgebraisableByMonadQuotient` on the quotient monad `(monadQuotientEquivAlgVariety
S).symm ⟨𝒦, h𝒦⟩` recovers `IsAlgebraisableBy C 𝒦`. -/
@[simp, grind =] theorem isAlgebraisableByMonadQuotient_symm {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S))
    {𝒦 : Set ((syntacticMonad S).Algebra)} (h𝒦 : IsAlgVariety 𝒦) :
    IsAlgebraisableByMonadQuotient C ((monadQuotientEquivAlgVariety S).symm ⟨𝒦, h𝒦⟩) ↔
      IsAlgebraisableBy C 𝒦 := by
  rw [isAlgebraisableByMonadQuotient_def,
    congrArg Subtype.val ((monadQuotientEquivAlgVariety S).apply_symm_apply ⟨𝒦, h𝒦⟩)]

/-- Through `monadQuotientEquivAlgVariety`, algebraisability by an equational variety corresponds
bijectively to algebraisability by a quotient monad `q : MonadQuotient (syntacticMonad S)`. -/
theorem exists_variety_isAlgebraisableBy_iff_exists_monadQuotient {S : AlgSignature.{u}}
    (C : StructuralConsequenceRel (powerFormulaFunctor S)) :
    (∃ 𝒦 : Set ((syntacticMonad S).Algebra), IsAlgVariety 𝒦 ∧ IsAlgebraisableBy C 𝒦) ↔
      ∃ q : MonadQuotient (syntacticMonad S), IsAlgebraisableByMonadQuotient C q :=
  ⟨fun ⟨𝒦, h𝒦, hAlg⟩ =>
    ⟨(monadQuotientEquivAlgVariety S).symm ⟨𝒦, h𝒦⟩,
      (isAlgebraisableByMonadQuotient_symm C h𝒦).mpr hAlg⟩,
   fun ⟨q, hq⟩ =>
    ⟨(monadQuotientEquivAlgVariety S q).1, (monadQuotientEquivAlgVariety S q).2, hq⟩⟩

/-- Set-level Lindenbaum–Tarski completeness for arbitrary algebra classes `𝒦`: a set of equations
`F` is semantically valid across `𝒦` iff satisfied in `lindenbaumTarskiModel (toVarietyMonad 𝒦) X`.
-/
theorem algValid_iff_varietyLindenbaumTarski {S : AlgSignature.{u}}
    (𝒦 : Set ((syntacticMonad S).Algebra)) (X : Type u)
    (F : Set (Formula S X × Formula S X)) :
    AlgValid 𝒦 X F ↔ (lindenbaumTarskiModel (toVarietyMonad 𝒦) X).SatisfiesSet F := by
  refine ⟨fun h p hp => ?_, fun h => algValid_iff.mpr fun 𝔸 h𝔸 e p hp => ?_⟩
  · exact (algValidPair_iff_varietyLindenbaumTarski 𝒦 X p.1 p.2).mp
      (algValidPair_iff.mpr fun 𝔸 h𝔸 e => algValid_iff.mp h 𝔸 h𝔸 e p hp)
  · exact algValidPair_iff.mp
      ((algValidPair_iff_varietyLindenbaumTarski 𝒦 X p.1 p.2).mpr (h p hp)) 𝔸 h𝔸 e

/-- **Lindenbaum–Tarski Theorem for Algebraised Logics**: under any equivalence
`e : ConsequenceEquiv C (algStructuralConsequenceRel 𝒦)`, a formula set `Ψ` is provable from `∅` in
`C` if and only if its equational translation `(e.τ.app X) Ψ` is satisfied in the free
Lindenbaum–Tarski model `lindenbaumTarskiModel (toVarietyMonad 𝒦) X`. -/
theorem ConsequenceEquiv.entails_empty_iff_lindenbaumTarski {S : AlgSignature.{u}}
    {C : StructuralConsequenceRel (powerFormulaFunctor S)}
    {𝒦 : Set ((syntacticMonad S).Algebra)}
    (e : ConsequenceEquiv C (algStructuralConsequenceRel 𝒦))
    (X : Type u) (Ψ : Set (Formula S X)) :
    C.Entails X (formulaSet ∅) (formulaSet Ψ) ↔
      (lindenbaumTarskiModel (toVarietyMonad 𝒦) X).SatisfiesSet ((e.τ.app X) (formulaSet Ψ)) := by
  let EΨ : Set (Formula S X × Formula S X) := (e.τ.app X) (formulaSet Ψ)
  have hfaith : C.Entails X (formulaSet ∅) (formulaSet Ψ) ↔
      (algStructuralConsequenceRel 𝒦).Entails X ((e.τ.app X) (formulaSet ∅)) EΨ := by
    have h := e.isFaithfulRep_toHom X (formulaSet ∅) (formulaSet Ψ)
    simpa [QuoEquiv.toHom_τ, StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel] using h
  have hbot : (e.τ.app X) (formulaSet ∅) = (∅ : Set (Formula S X × Formula S X)) :=
    SupLat.hom_map_bot (e.τ.app X)
  have hAlg := algStructuralConsequenceRel_entails_iff 𝒦 X
    ((e.τ.app X) (formulaSet ∅)) EΨ
  have hfaith' : C.Entails X (formulaSet ∅) (formulaSet Ψ) ↔ AlgEntails 𝒦 X ∅ EΨ := by
    rw [hfaith, hAlg, hbot]
  have hEmp : AlgEntails 𝒦 X ∅ EΨ ↔ AlgValid 𝒦 X EΨ := by
    rw [algEntails_iff, algValid_iff]
    exact ⟨fun h 𝔸 h𝔸 u => h 𝔸 h𝔸 u fun _ hp => False.elim hp,
      fun h 𝔸 h𝔸 u _ => h 𝔸 h𝔸 u⟩
  exact hfaith'.trans (hEmp.trans (algValid_iff_varietyLindenbaumTarski 𝒦 X EΨ))

/-- **Syntactic Quotient Identification via Algebraisation**: under any equivalence
`e : ConsequenceEquiv C (algStructuralConsequenceRel 𝒦)`, two formulas `φ, ψ : Formula S X` map to
the same element of `(varietyMonad 𝒦).obj X` under `(toVarietyMonad 𝒦).app X` if and only if
`∅ ⊢_X (e.δ.app X) {(φ, ψ)}` holds in `C`. -/
theorem ConsequenceEquiv.toVarietyMonad_eq_iff_entails_empty {S : AlgSignature.{u}}
    {C : StructuralConsequenceRel (powerFormulaFunctor S)}
    {𝒦 : Set ((syntacticMonad S).Algebra)}
    (e : ConsequenceEquiv C (algStructuralConsequenceRel 𝒦))
    (X : Type u) (φ ψ : Formula S X) :
    (toVarietyMonad 𝒦).app X φ = (toVarietyMonad 𝒦).app X ψ ↔
      C.Entails X (formulaSet ∅) ((e.δ.app X)
        ({(φ, ψ)} : Set (Formula S X × Formula S X))) := by
  let E0 : Set (Formula S X × Formula S X) := ∅
  let E1 : Set (Formula S X × Formula S X) := {(φ, ψ)}
  have hfaith : (algStructuralConsequenceRel 𝒦).Entails X E0 E1 ↔
      C.Entails X ((e.δ.app X) E0) ((e.δ.app X) E1) := by
    have h := e.isFaithfulRep_toInv X E0 E1
    simpa [QuoEquiv.toInv_τ, StructuralConsequenceRel.toQuoObj_toStructuralConsequenceRel] using h
  have hbot : (e.δ.app X) E0 = formulaSet ∅ := SupLat.hom_map_bot (e.δ.app X)
  have hEmp : AlgValidPair 𝒦 X φ ψ ↔ AlgEntails 𝒦 X E0 E1 := by
    rw [algValidPair_iff, algEntails_iff]
    refine ⟨fun h 𝔸 h𝔸 u _ => ?_, fun h 𝔸 h𝔸 u => ?_⟩
    · intro p hp
      rw [Set.mem_singleton_iff.mp hp]
      exact h 𝔸 h𝔸 u
    · exact (h 𝔸 h𝔸 u fun _ hp => False.elim hp) (φ, ψ) rfl
  rw [toVarietyMonad_app_eq_iff, hEmp, ← algStructuralConsequenceRel_entails_iff 𝒦 X E0 E1,
    hfaith, hbot]

/-! ### Part 5: Concrete Propositional Benchmark (`boolAlgVariety`) & Negative Separation -/

private structure LocalBoolInterp {𝔸 : (syntacticMonad propSignature).Algebra}
    (h𝔸 : 𝔸 ∈ boolAlgVariety) where
  ba : BooleanAlgebra 𝔸.A
  bot_eq : @Bot.bot 𝔸.A ba.toBot = ((monadAlgToSigmaAlg propSignature).obj 𝔸).interp .bot Fin.elim0
  top_eq : @Top.top 𝔸.A ba.toTop = ((monadAlgToSigmaAlg propSignature).obj 𝔸).interp .top Fin.elim0
  compl_eq : ∀ x : 𝔸.A,
    @Compl.compl 𝔸.A ba.toCompl x =
      ((monadAlgToSigmaAlg propSignature).obj 𝔸).interp .neg (fun _ => x)
  inf_eq : ∀ x y : 𝔸.A,
    @Min.min 𝔸.A ba.toMin x y =
      ((monadAlgToSigmaAlg propSignature).obj 𝔸).interp .conj (fun i => if i.1 = 0 then x else y)
  sup_eq : ∀ x y : 𝔸.A,
    @Max.max 𝔸.A ba.toMax x y =
      ((monadAlgToSigmaAlg propSignature).obj 𝔸).interp .disj (fun i => if i.1 = 0 then x else y)
  himp_eq : ∀ x y : 𝔸.A,
    @HImp.himp 𝔸.A ba.toHImp x y =
      ((monadAlgToSigmaAlg propSignature).obj 𝔸).interp .imp (fun i => if i.1 = 0 then x else y)

private def mkLocalBoolInterp {𝔸 : (syntacticMonad propSignature).Algebra}
    (h𝔸 : 𝔸 ∈ boolAlgVariety) : LocalBoolInterp h𝔸 := by
  let A : SigmaAlg propSignature := (monadAlgToSigmaAlg propSignature).obj 𝔸
  let mk3 (x y z : A.Carrier) : Fin 3 → A.Carrier :=
    fun i => if i.1 = 0 then x else if i.1 = 1 then y else z
  let bBot : A.Carrier := A.interp .bot Fin.elim0
  let bTop : A.Carrier := A.interp .top Fin.elim0
  let bNeg (x : A.Carrier) : A.Carrier := A.interp .neg (fun _ => x)
  let bConj (x y : A.Carrier) : A.Carrier := A.interp .conj (fun i => if i.1 = 0 then x else y)
  let bDisj (x y : A.Carrier) : A.Carrier := A.interp .disj (fun i => if i.1 = 0 then x else y)
  let bImp (x y : A.Carrier) : A.Carrier := A.interp .imp (fun i => if i.1 = 0 then x else y)
  have hev (e : Fin 3 → A.Carrier) (ax : BoolAlgAxiom) :
      A.evalWith e ax.equation.1 = A.evalWith e ax.equation.2 :=
    ((AlgebraicModel.mk 𝔸 e).eval_eq_evalWith ax.equation.1).symm.trans
      ((h𝔸 ax e).trans ((AlgebraicModel.mk 𝔸 e).eval_eq_evalWith ax.equation.2))
  have hvar (e : Fin 3 → A.Carrier) (i : Fin 3) : A.evalWith e (Formula.var i) = e i := rfl
  have hbot (e : Fin 3 → A.Carrier) : A.evalWith e (propBot (Fin 3)) = bBot :=
    congrArg (A.interp .bot) (funext fun i => Fin.elim0 i)
  have htop (e : Fin 3 → A.Carrier) : A.evalWith e (propTop (Fin 3)) = bTop :=
    congrArg (A.interp .top) (funext fun i => Fin.elim0 i)
  have hneg (e : Fin 3 → A.Carrier) (φ) : A.evalWith e (propNeg φ) = bNeg (A.evalWith e φ) := rfl
  have hconj (e : Fin 3 → A.Carrier) (φ ψ) :
      A.evalWith e (propConj φ ψ) = bConj (A.evalWith e φ) (A.evalWith e ψ) :=
    congrArg (A.interp .conj) (funext fun i => by
      change A.eval ((if i.1 = 0 then φ else ψ).substMap e) = _; split_ifs <;> rfl)
  have hdisj (e : Fin 3 → A.Carrier) (φ ψ) :
      A.evalWith e (propDisj φ ψ) = bDisj (A.evalWith e φ) (A.evalWith e ψ) :=
    congrArg (A.interp .disj) (funext fun i => by
      change A.eval ((if i.1 = 0 then φ else ψ).substMap e) = _; split_ifs <;> rfl)
  have himp (e : Fin 3 → A.Carrier) (φ ψ) :
      A.evalWith e (propImp φ ψ) = bImp (A.evalWith e φ) (A.evalWith e ψ) :=
    congrArg (A.interp .imp) (funext fun i => by
      change A.eval ((if i.1 = 0 then φ else ψ).substMap e) = _; split_ifs <;> rfl)
  have hsc (x y) : bDisj x y = bDisj y x := by
    have h := hev (mk3 x y x) .disjComm
    change A.evalWith (mk3 x y x) (propDisj (Formula.var 0) (Formula.var 1)) =
      A.evalWith (mk3 x y x) (propDisj (Formula.var 1) (Formula.var 0)) at h
    simpa [hdisj, hvar, mk3] using h
  have hsa (x y z) : bDisj (bDisj x y) z = bDisj x (bDisj y z) := by
    have h := hev (mk3 x y z) .disjAssoc
    change A.evalWith (mk3 x y z) (propDisj (propDisj (Formula.var 0) (Formula.var 1))
        (Formula.var 2)) =
      A.evalWith (mk3 x y z) (propDisj (Formula.var 0) (propDisj (Formula.var 1)
        (Formula.var 2))) at h
    simpa [hdisj, hvar, mk3] using h
  have hic (x y) : bConj x y = bConj y x := by
    have h := hev (mk3 x y x) .conjComm
    change A.evalWith (mk3 x y x) (propConj (Formula.var 0) (Formula.var 1)) =
      A.evalWith (mk3 x y x) (propConj (Formula.var 1) (Formula.var 0)) at h
    simpa [hconj, hvar, mk3] using h
  have hia (x y z) : bConj (bConj x y) z = bConj x (bConj y z) := by
    have h := hev (mk3 x y z) .conjAssoc
    change A.evalWith (mk3 x y z) (propConj (propConj (Formula.var 0) (Formula.var 1))
        (Formula.var 2)) =
      A.evalWith (mk3 x y z) (propConj (Formula.var 0) (propConj (Formula.var 1)
        (Formula.var 2))) at h
    simpa [hconj, hvar, mk3] using h
  have hsi (x y) : bDisj x (bConj x y) = x := by
    have h := hev (mk3 x y x) .disjAbsorb
    change A.evalWith (mk3 x y x) (propDisj (Formula.var 0) (propConj (Formula.var 0)
        (Formula.var 1))) =
      A.evalWith (mk3 x y x) (Formula.var 0) at h
    simpa [hdisj, hconj, hvar, mk3] using h
  have his (x y) : bConj x (bDisj x y) = x := by
    have h := hev (mk3 x y x) .conjAbsorb
    change A.evalWith (mk3 x y x) (propConj (Formula.var 0) (propDisj (Formula.var 0)
        (Formula.var 1))) =
      A.evalWith (mk3 x y x) (Formula.var 0) at h
    simpa [hdisj, hconj, hvar, mk3] using h
  have hdd (x y z) : bDisj x (bConj y z) = bConj (bDisj x y) (bDisj x z) := by
    have h := hev (mk3 x y z) .disjDistrib
    change A.evalWith (mk3 x y z) (propDisj (Formula.var 0) (propConj (Formula.var 1)
        (Formula.var 2))) =
      A.evalWith (mk3 x y z) (propConj (propDisj (Formula.var 0) (Formula.var 1))
        (propDisj (Formula.var 0) (Formula.var 2))) at h
    simpa [hdisj, hconj, hvar, mk3] using h
  have hct (x) : bConj x bTop = x := by
    have h := hev (mk3 x x x) .conjTop
    change A.evalWith (mk3 x x x) (propConj (Formula.var 0) (propTop (Fin 3))) =
      A.evalWith (mk3 x x x) (Formula.var 0) at h
    simpa [hconj, htop, hvar, mk3] using h
  have hdb (x) : bDisj x bBot = x := by
    have h := hev (mk3 x x x) .disjBot
    change A.evalWith (mk3 x x x) (propDisj (Formula.var 0) (propBot (Fin 3))) =
      A.evalWith (mk3 x x x) (Formula.var 0) at h
    simpa [hdisj, hbot, hvar, mk3] using h
  have hcn (x) : bConj x (bNeg x) = bBot := by
    have h := hev (mk3 x x x) .conjNeg
    change A.evalWith (mk3 x x x) (propConj (Formula.var 0) (propNeg (Formula.var 0))) =
      A.evalWith (mk3 x x x) (propBot (Fin 3)) at h
    simpa [hconj, hneg, hbot, hvar, mk3] using h
  have hdn (x) : bDisj x (bNeg x) = bTop := by
    have h := hev (mk3 x x x) .disjNeg
    change A.evalWith (mk3 x x x) (propDisj (Formula.var 0) (propNeg (Formula.var 0))) =
      A.evalWith (mk3 x x x) (propTop (Fin 3)) at h
    simpa [hdisj, hneg, htop, hvar, mk3] using h
  have hid (x y) : bImp x y = bDisj (bNeg x) y := by
    have h := hev (mk3 x y x) .impDef
    change A.evalWith (mk3 x y x) (propImp (Formula.var 0) (Formula.var 1)) =
      A.evalWith (mk3 x y x) (propDisj (propNeg (Formula.var 0)) (Formula.var 1)) at h
    simpa [himp, hdisj, hneg, hvar, mk3] using h
  let _ : Max A.Carrier := ⟨bDisj⟩; let _ : Min A.Carrier := ⟨bConj⟩
  let lat : Lattice A.Carrier := Lattice.mk' hsc hsa hic hia hsi his
  refine ⟨{ lat with
    compl := bNeg, top := bTop, bot := bBot, sdiff := fun x y => bConj x (bNeg y), himp := bImp
    le_sup_inf := fun x y z => by let _ := lat; exact (hdd x y z).ge
    inf_compl_le_bot := fun x => by let _ := lat; exact (hcn x).le
    top_le_sup_compl := fun x => by let _ := lat; exact (hdn x).ge
    le_top := fun x => by let _ := lat; exact inf_eq_left.mp (hct x)
    bot_le := fun x => by let _ := lat; exact sup_eq_right.mp ((hsc bBot x).trans (hdb x))
    sdiff_eq := fun _ _ => rfl, himp_eq := fun x y => (hid x y).trans (hsc (bNeg x) y) },
    rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

private theorem exists_bool_hom_separating {B : Type} [BooleanAlgebra B] {a b : B} (hab : a ≠ b) :
    ∃ u : B → Bool, u ⊥ = false ∧ u ⊤ = true ∧
      (∀ x : B, u xᶜ = !(u x)) ∧ (∀ x y : B, u (x ⊓ y) = (u x && u y)) ∧
      (∀ x y : B, u (x ⊔ y) = (u x || u y)) ∧ (∀ x y : B, u (x ⇨ y) = (!(u x) || u y)) ∧
      u a ≠ u b := by
  classical
  let s : B := (a ⇨ b) ⊓ (b ⇨ a)
  have hs : s ≠ ⊤ := fun htop => hab <| le_antisymm
    (by
      have h₁ : a ⇨ b = ⊤ := top_unique (htop ▸ inf_le_left)
      calc
        a = a ⊓ ⊤ := (inf_top_eq a).symm
        _ = a ⊓ (b ⊔ aᶜ) := by rw [← h₁, himp_eq]
        _ = a ⊓ b ⊔ a ⊓ aᶜ := inf_sup_left a b aᶜ
        _ = a ⊓ b := by rw [inf_compl_eq_bot, sup_bot_eq]
        _ ≤ b := inf_le_right)
    (by
      have h₂ : b ⇨ a = ⊤ := top_unique (htop ▸ inf_le_right)
      calc
        b = b ⊓ ⊤ := (inf_top_eq b).symm
        _ = b ⊓ (a ⊔ bᶜ) := by rw [← h₂, himp_eq]
        _ = b ⊓ a ⊔ b ⊓ bᶜ := inf_sup_left b a bᶜ
        _ = b ⊓ a := by rw [inf_compl_eq_bot, sup_bot_eq]
        _ ≤ a := inf_le_right)
  have hprop : (Order.Ideal.principal s).IsProper := Order.Ideal.isProper_principal_iff.mpr hs
  obtain ⟨J, hsJ, hmax⟩ := hprop.exists_le_maximal
  have hprime : J.IsPrime := @Order.Ideal.IsMaximal.isPrime _ _ J hmax
  let u : B → Bool := fun x => decide (x ∉ J)
  have huBot : u ⊥ = false := decide_eq_false (not_not.mpr J.bot_mem)
  have huTop : u ⊤ = true := decide_eq_true hprime.toIsProper.top_notMem
  have huCompl : ∀ x : B, u xᶜ = !(u x) := fun x => by
    by_cases hx : x ∈ J
    · have hxc : xᶜ ∉ J := fun hxc => hprime.toIsProper.notMem_of_compl_mem hxc hx
      simp [u, hx, hxc]
    · have hxc : xᶜ ∈ J := hprime.compl_mem_of_notMem hx
      simp [u, hx, hxc]
  have huInf : ∀ x y : B, u (x ⊓ y) = (u x && u y) := fun x y => by
    by_cases hx : x ∈ J <;> by_cases hy : y ∈ J
    · have hxy : x ⊓ y ∈ J := J.lower inf_le_left hx; simp [u, hx, hy, hxy]
    · have hxy : x ⊓ y ∈ J := J.lower inf_le_left hx; simp [u, hx, hy, hxy]
    · have hxy : x ⊓ y ∈ J := J.lower inf_le_right hy; simp [u, hx, hy, hxy]
    · have hxy : x ⊓ y ∉ J := fun hxy => (hprime.mem_or_mem hxy).elim hx hy
      simp [u, hx, hy, hxy]
  have huSup : ∀ x y : B, u (x ⊔ y) = (u x || u y) := fun x y => by
    by_cases hx : x ∈ J <;> by_cases hy : y ∈ J
    · have hxy : x ⊔ y ∈ J := Order.Ideal.sup_mem_iff.mpr ⟨hx, hy⟩; simp [u, hx, hy, hxy]
    · have hxy : x ⊔ y ∉ J := fun h => hy (Order.Ideal.sup_mem_iff.mp h).2; simp [u, hx, hy, hxy]
    · have hxy : x ⊔ y ∉ J := fun h => hx (Order.Ideal.sup_mem_iff.mp h).1; simp [u, hx, hy, hxy]
    · have hxy : x ⊔ y ∉ J := fun h => hx (Order.Ideal.sup_mem_iff.mp h).1; simp [u, hx, hy, hxy]
  have huHimp : ∀ x y : B, u (x ⇨ y) = (!(u x) || u y) := fun x y => by
    rw [himp_eq, huSup, huCompl, Bool.or_comm]
  refine ⟨u, huBot, huTop, huCompl, huInf, huSup, huHimp, fun heq => ?_⟩
  have hsMem : s ∈ J := hsJ Order.Ideal.mem_principal_self
  have hus : u s = false := decide_eq_false (not_not.mpr hsMem)
  rw [show s = (a ⇨ b) ⊓ (b ⇨ a) from rfl, huInf, huHimp, huHimp, heq] at hus
  cases u b <;> simp at hus

/-- Prime-ideal quasi-variety completeness for Boolean algebras: the equational consequence
relation `algStructuralConsequenceRel boolAlgVariety` generated by the full variety of Boolean
algebras coincides with `algStructuralConsequenceRel {boolPropMonadAlg}` generated by the
two-element Boolean algebra. -/
theorem algStructuralConsequenceRel_boolAlgVariety_eq_singleton :
    algStructuralConsequenceRel boolAlgVariety =
      algStructuralConsequenceRel {boolPropMonadAlg} := by
  refine le_antisymm
    (algStructuralConsequenceRel_anti
      (Set.singleton_subset_iff.mpr boolPropMonadAlg_mem_boolAlgVariety))
    fun X E F hBool 𝔸 h𝔸 e hSatE p hp => ?_
  let pkg := mkLocalBoolInterp h𝔸
  let _ : BooleanAlgebra 𝔸.A := pkg.ba
  let A : SigmaAlg propSignature := (monadAlgToSigmaAlg propSignature).obj 𝔸
  let eA : X → A.Carrier := e
  rw [AlgebraicModel.satisfiesPair_iff, (AlgebraicModel.mk 𝔸 e).eval_eq_evalWith,
    (AlgebraicModel.mk 𝔸 e).eval_eq_evalWith]
  by_contra hab
  obtain ⟨u, hBot, hTop, hCompl, hInf, hSup, hHimp, huab⟩ := exists_bool_hom_separating hab
  let ue : X → Bool := fun x => u (e x)
  have heval : ∀ φ : Formula propSignature X,
      boolPropAlg.evalWith ue φ = u (A.evalWith eA φ) := fun φ => by
    induction φ with
    | var _ => rfl
    | app op φs ih =>
        cases op with
        | bot =>
            change false = u (A.interp .bot fun i => A.evalWith eA (φs i))
            rw [show (fun i => A.evalWith eA (φs i)) = Fin.elim0 from
                funext fun i => Fin.elim0 i, ← pkg.bot_eq, hBot]
        | top =>
            change true = u (A.interp .top fun i => A.evalWith eA (φs i))
            rw [show (fun i => A.evalWith eA (φs i)) = Fin.elim0 from
                funext fun i => Fin.elim0 i, ← pkg.top_eq, hTop]
        | neg =>
            have h0 : boolPropAlg.evalWith ue (φs ⟨0, Nat.zero_lt_one⟩) =
                u (A.evalWith eA (φs ⟨0, Nat.zero_lt_one⟩)) := ih ⟨0, Nat.zero_lt_one⟩
            have hfn : (fun i : Fin (propSignature.arity PropOp.neg) =>
                  A.evalWith eA (φs i)) =
                fun _ => A.evalWith eA (φs ⟨0, Nat.zero_lt_one⟩) :=
              funext fun ⟨i, hi⟩ => by cases Nat.lt_one_iff.mp hi; rfl
            have hL : boolPropAlg.evalWith ue (Formula.app PropOp.neg φs) =
                !(boolPropAlg.evalWith ue (φs ⟨0, Nat.zero_lt_one⟩)) := rfl
            have hR : u (A.evalWith eA (Formula.app PropOp.neg φs)) =
                u (A.interp .neg fun i => A.evalWith eA (φs i)) := rfl
            rw [hL, hR]
            exact (congrArg (fun b => !b) h0).trans
              ((hCompl _).symm.trans (congrArg u
                ((pkg.compl_eq _).trans (congrArg (A.interp .neg) hfn.symm))))
        | conj =>
            have h0 : boolPropAlg.evalWith ue (φs ⟨0, by decide⟩) =
                u (A.evalWith eA (φs ⟨0, by decide⟩)) := ih ⟨0, by decide⟩
            have h1 : boolPropAlg.evalWith ue (φs ⟨1, by decide⟩) =
                u (A.evalWith eA (φs ⟨1, by decide⟩)) := ih ⟨1, by decide⟩
            have hfn : (fun i : Fin (propSignature.arity PropOp.conj) =>
                  A.evalWith eA (φs i)) = fun i =>
                if i.1 = 0 then A.evalWith eA (φs ⟨0, by decide⟩)
                else A.evalWith eA (φs ⟨1, by decide⟩) :=
              funext fun ⟨i, hi⟩ => by
                rcases i with _ | n
                · rfl
                · have hn : n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hi)
                  subst hn; rfl
            change (boolPropAlg.evalWith ue (φs ⟨0, by decide⟩) &&
                boolPropAlg.evalWith ue (φs ⟨1, by decide⟩)) =
              u (A.interp .conj fun i => A.evalWith eA (φs i))
            rw [h0, h1, hfn]
            exact (hInf _ _).symm.trans (congrArg u (pkg.inf_eq _ _))
        | disj =>
            have h0 : boolPropAlg.evalWith ue (φs ⟨0, by decide⟩) =
                u (A.evalWith eA (φs ⟨0, by decide⟩)) := ih ⟨0, by decide⟩
            have h1 : boolPropAlg.evalWith ue (φs ⟨1, by decide⟩) =
                u (A.evalWith eA (φs ⟨1, by decide⟩)) := ih ⟨1, by decide⟩
            have hfn : (fun i : Fin (propSignature.arity PropOp.disj) =>
                  A.evalWith eA (φs i)) = fun i =>
                if i.1 = 0 then A.evalWith eA (φs ⟨0, by decide⟩)
                else A.evalWith eA (φs ⟨1, by decide⟩) :=
              funext fun ⟨i, hi⟩ => by
                rcases i with _ | n
                · rfl
                · have hn : n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hi)
                  subst hn; rfl
            change (boolPropAlg.evalWith ue (φs ⟨0, by decide⟩) ||
                boolPropAlg.evalWith ue (φs ⟨1, by decide⟩)) =
              u (A.interp .disj fun i => A.evalWith eA (φs i))
            rw [h0, h1, hfn]
            exact (hSup _ _).symm.trans (congrArg u (pkg.sup_eq _ _))
        | imp =>
            have h0 : boolPropAlg.evalWith ue (φs ⟨0, by decide⟩) =
                u (A.evalWith eA (φs ⟨0, by decide⟩)) := ih ⟨0, by decide⟩
            have h1 : boolPropAlg.evalWith ue (φs ⟨1, by decide⟩) =
                u (A.evalWith eA (φs ⟨1, by decide⟩)) := ih ⟨1, by decide⟩
            have hfn : (fun i : Fin (propSignature.arity PropOp.imp) =>
                  A.evalWith eA (φs i)) = fun i =>
                if i.1 = 0 then A.evalWith eA (φs ⟨0, by decide⟩)
                else A.evalWith eA (φs ⟨1, by decide⟩) :=
              funext fun ⟨i, hi⟩ => by
                rcases i with _ | n
                · rfl
                · have hn : n = 0 := Nat.lt_one_iff.mp (Nat.lt_of_succ_lt_succ hi)
                  subst hn; rfl
            change (!(boolPropAlg.evalWith ue (φs ⟨0, by decide⟩)) ||
                boolPropAlg.evalWith ue (φs ⟨1, by decide⟩)) =
              u (A.interp .imp fun i => A.evalWith eA (φs i))
            rw [h0, h1, hfn]
            exact (hHimp _ _).symm.trans (congrArg u (pkg.himp_eq _ _))
  have hSatBoolE : (AlgebraicModel.mk boolPropMonadAlg ue).SatisfiesSet E := fun q hq => by
    have hqE := hSatE q hq
    rw [AlgebraicModel.satisfiesPair_iff, (AlgebraicModel.mk 𝔸 e).eval_eq_evalWith,
      (AlgebraicModel.mk 𝔸 e).eval_eq_evalWith] at hqE
    change boolPropAlg.evalWith ue q.1 = boolPropAlg.evalWith ue q.2
    rw [heval q.1, heval q.2]
    exact congrArg u hqE
  have hSatBoolP := hBool boolPropMonadAlg (Set.mem_singleton _) ue hSatBoolE p hp
  change boolPropAlg.evalWith ue p.1 = boolPropAlg.evalWith ue p.2 at hSatBoolP
  rw [heval p.1, heval p.2] at hSatBoolP
  exact huab hSatBoolP

/-- `propToEqNatTrans` and `eqToPropNatTrans` induce an equivalence between classical propositional
consequence `boolPropConsequenceRel` and `algStructuralConsequenceRel boolAlgVariety`. -/
theorem inducesConsequenceEquiv_boolProp_boolAlgVariety :
    InducesConsequenceEquiv boolPropConsequenceRel
      (algStructuralConsequenceRel boolAlgVariety) propToEqNatTrans eqToPropNatTrans := by
  rw [algStructuralConsequenceRel_boolAlgVariety_eq_singleton]
  exact inducesConsequenceEquiv_boolProp_alg

/-- Classical propositional consequence `boolPropConsequenceRel` is algebraised by the equational
variety `boolAlgVariety` of all Boolean algebras. -/
theorem isAlgebraisableBy_boolPropConsequenceRel_boolAlgVariety :
    IsAlgebraisableBy boolPropConsequenceRel boolAlgVariety := by
  rw [isAlgebraisableBy_def, algStructuralConsequenceRel_boolAlgVariety_eq_singleton]
  exact isAlgebraisableBy_boolPropConsequenceRel

/-- Natural isomorphism `closedTheoriesFunctor boolPropConsequenceRel ≅ closedTheoriesFunctor
(algStructuralConsequenceRel boolAlgVariety)` extracted via
`isAlgebraisableBy_iff_closedTheories_iso`. -/
noncomputable def boolPropClosedTheoriesIsoBoolAlgVariety :
    closedTheoriesFunctor boolPropConsequenceRel ≅
      closedTheoriesFunctor (algStructuralConsequenceRel boolAlgVariety) :=
  ((isAlgebraisableBy_iff_closedTheories_iso boolPropConsequenceRel boolAlgVariety).mp
    isAlgebraisableBy_boolPropConsequenceRel_boolAlgVariety).some

/-- Propositional tautology completeness via the free Boolean Lindenbaum–Tarski model: a formula
`φ : Formula propSignature X` is provable from `∅` in `boolPropConsequenceRel` iff `(φ, ⊤)` holds
in `lindenbaumTarskiModel (toVarietyMonad boolAlgVariety) X` (i.e., `freeBoolLTModel X`). -/
theorem boolPropConsequenceRel_entails_empty_iff_freeBoolLTModel (X : Type)
    (φ : Formula propSignature X) :
    boolPropConsequenceRel.Entails X (formulaSet ∅) (formulaSet {φ}) ↔
      (lindenbaumTarskiModel (toVarietyMonad boolAlgVariety) X).SatisfiesPair (φ, propTop X) := by
  rcases inducesConsequenceEquiv_boolProp_boolAlgVariety with ⟨⟨ρ, h₁, h₂⟩⟩
  let e : ConsequenceEquiv boolPropConsequenceRel (algStructuralConsequenceRel boolAlgVariety) :=
    ⟨propToEqNatTrans, eqToPropNatTrans, ρ, h₁, h₂⟩
  have hlt := e.entails_empty_iff_lindenbaumTarski X {φ}
  have himg : (propToEqNatTrans.app X) (formulaSet {φ}) =
      ({(φ, propTop X)} : Set (Formula propSignature X × Formula propSignature X)) := by
    change (fun ψ : Formula propSignature X => (ψ, propTop X)) '' {φ} = _
    exact Set.image_singleton
  have hlt' : boolPropConsequenceRel.Entails X (formulaSet ∅) (formulaSet {φ}) ↔
      (lindenbaumTarskiModel (toVarietyMonad boolAlgVariety) X).SatisfiesSet
        ((propToEqNatTrans.app X) (formulaSet {φ})) := hlt
  rwa [himg, AlgebraicModel.satisfiesSet_singleton] at hlt'

/-- Two propositional formulas map to equal elements of `(varietyMonad boolAlgVariety).obj X` iff
their bi-implication `propBiImp φ ψ` is a theorem of `boolPropConsequenceRel`. -/
theorem toVarietyMonad_boolAlgVariety_eq_iff_boolPropConsequenceRel (X : Type)
    (φ ψ : Formula propSignature X) :
    (toVarietyMonad boolAlgVariety).app X φ = (toVarietyMonad boolAlgVariety).app X ψ ↔
      boolPropConsequenceRel.Entails X (formulaSet ∅) (formulaSet {propBiImp φ ψ}) := by
  rcases inducesConsequenceEquiv_boolProp_boolAlgVariety with ⟨⟨ρ, h₁, h₂⟩⟩
  let e : ConsequenceEquiv boolPropConsequenceRel (algStructuralConsequenceRel boolAlgVariety) :=
    ⟨propToEqNatTrans, eqToPropNatTrans, ρ, h₁, h₂⟩
  refine (e.toVarietyMonad_eq_iff_entails_empty X φ ψ).trans ?_
  have himg : (eqToPropNatTrans.app X)
      ({(φ, ψ)} : Set (Formula propSignature X × Formula propSignature X)) =
      formulaSet {propBiImp φ ψ} := Set.image_singleton
  change boolPropConsequenceRel.Entails X (formulaSet ∅) ((eqToPropNatTrans.app X)
      ({(φ, ψ)} : Set (Formula propSignature X × Formula propSignature X))) ↔ _
  rw [himg]

/-- Negative separation via `isAlgebraisable_iff_exists_closedTheories_iso`: over
`emptyAlgSignature`, `closedTheoriesFunctor (botRel (powerFormulaFunctor emptyAlgSignature))` is
not naturally isomorphic to `closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)` for any algebra
class `𝒦`. -/
theorem isEmpty_closedTheories_iso_botRel_emptyAlgSignature
    (𝒦 : Set ((syntacticMonad emptyAlgSignature.{u}).Algebra)) :
    IsEmpty (closedTheoriesFunctor
        (StructuralConsequenceRel.botRel (powerFormulaFunctor emptyAlgSignature.{u})) ≅
      closedTheoriesFunctor (algStructuralConsequenceRel 𝒦)) :=
  ⟨fun iso => not_isAlgebraisable_botRel_emptyAlgSignature.{u}
    ((isAlgebraisable_iff_exists_closedTheories_iso _).mpr ⟨𝒦, ⟨iso⟩⟩)⟩

/-- Negative separation on `propSignature`: `closedTheoriesFunctor boolPropConsequenceRel` is not
naturally isomorphic to `closedTheoriesFunctor (botRel (powerFormulaFunctor propSignature))`, and
hence `boolPropConsequenceRel` and `botRel` are inequivalent consequence relations. -/
theorem isEmpty_closedTheories_iso_boolProp_botRel :
    IsEmpty (closedTheoriesFunctor boolPropConsequenceRel ≅
      closedTheoriesFunctor
        (StructuralConsequenceRel.botRel (powerFormulaFunctor propSignature))) := by
  refine ⟨fun iso => ?_⟩
  let X := PEmpty
  let C₀ := StructuralConsequenceRel.botRel (powerFormulaFunctor propSignature)
  have hCl : ∀ S : (powerFormulaFunctor propSignature).obj X,
      (C₀.comp X).toClosureOperator.IsClosed S :=
    fun S => ((C₀.comp X).isClosed_iff_forall_entails_le S).mpr fun _ h => h
  let s₀ : (closedTheoriesFunctor C₀).obj X := ⟨formulaSet ∅, hCl _⟩
  let s₁ : (closedTheoriesFunctor C₀).obj X := ⟨formulaSet {propTop X}, hCl _⟩
  let s₂ : (closedTheoriesFunctor C₀).obj X := ⟨formulaSet Set.univ, hCl _⟩
  have h01 : s₀ < s₁ := lt_of_le_of_ne
    (Set.empty_subset ({propTop X} : Set (Formula propSignature X)))
    (fun h => by
      have hset : (∅ : Set (Formula propSignature X)) = {propTop X} := congrArg Subtype.val h
      exact Set.notMem_empty (propTop X) (hset.symm ▸ Set.mem_singleton (propTop X)))
  have h12 : s₁ < s₂ := lt_of_le_of_ne
    (Set.subset_univ ({propTop X} : Set (Formula propSignature X)))
    (fun h => by
      have hset : ({propTop X} : Set (Formula propSignature X)) = Set.univ := congrArg Subtype.val h
      have hmem : propBot X ∈ ({propTop X} : Set (Formula propSignature X)) :=
        hset.symm ▸ Set.mem_univ (propBot X)
      cases Set.mem_singleton_iff.mp hmem)
  let oe := (SupLat.isoToOrderIso (iso.app X)).symm
  have ht01 : oe s₀ < oe s₁ := oe.strictMono h01
  have ht12 : oe s₁ < oe s₂ := oe.strictMono h12
  let v₀ : X → Bool := PEmpty.elim
  have hvEq : ∀ v : X → Bool, v = v₀ := fun _ => funext fun x => x.elim
  have hDich : ∀ T : (closedTheoriesFunctor boolPropConsequenceRel).obj X,
      (T.1 : Set (Formula propSignature X)) =
          {ψ : Formula propSignature X | boolPropAlg.evalWith v₀ ψ = true} ∨
        (T.1 : Set (Formula propSignature X)) = Set.univ := fun T => by
    have hT := ((boolPropConsequenceRel.comp X).isClosed_iff_forall_entails_le T.1).mp T.2
    let TS : Set (Formula propSignature X) := T.1
    by_cases hAll : ∀ φ ∈ TS, boolPropAlg.evalWith v₀ φ = true
    · refine Or.inl (Set.Subset.antisymm (fun φ hφ => hAll φ hφ) ?_)
      have hSub : {ψ : Formula propSignature X | boolPropAlg.evalWith v₀ ψ = true} ⊆ TS :=
        hT {ψ | boolPropAlg.evalWith v₀ ψ = true} fun v _ ψ hψ => hvEq v ▸ hψ
      exact hSub
    · push Not at hAll
      rcases hAll with ⟨φ₀, hφ₀T, hφ₀F⟩
      refine Or.inr (Set.eq_univ_of_forall fun ψ => ?_)
      have hSub : (Set.univ : Set (Formula propSignature X)) ⊆ TS :=
        hT Set.univ (fun v hv _ _ => False.elim (hφ₀F (hvEq v ▸ hv φ₀ hφ₀T)))
      exact hSub trivial
  rcases hDich (oe s₀) with h0 | h0 <;> rcases hDich (oe s₁) with h1 | h1 <;>
    rcases hDich (oe s₂) with h2 | h2
  · exact ht01.ne (Subtype.ext (h0.trans h1.symm))
  · exact ht01.ne (Subtype.ext (h0.trans h1.symm))
  · have hle : (oe s₂).1 ≤ (oe s₁).1 :=
      show (oe s₂).1 ≤ (oe s₁).1 from
        Set.Subset.trans (Set.subset_univ _) (by rw [h1])
    exact not_le_of_gt ht12 hle
  · exact ht12.ne (Subtype.ext (h1.trans h2.symm))
  · have hle : (oe s₁).1 ≤ (oe s₀).1 :=
      show (oe s₁).1 ≤ (oe s₀).1 from
        Set.Subset.trans (Set.subset_univ _) (by rw [h0])
    exact not_le_of_gt ht01 hle
  · have hle : (oe s₁).1 ≤ (oe s₀).1 :=
      show (oe s₁).1 ≤ (oe s₀).1 from
        Set.Subset.trans (Set.subset_univ _) (by rw [h0])
    exact not_le_of_gt ht01 hle
  · exact ht01.ne (Subtype.ext (h0.trans h1.symm))
  · exact ht01.ne (Subtype.ext (h0.trans h1.symm))

end Papers.arxiv_2109_04291
