module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana Balan, Alexander Kurz, "An
   equational approach to enriched distributivity", arXiv:2112.13290,
   https://arxiv.org/abs/2112.13290. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompletePrime
public import Papers.arxiv_2112_13290.EnrichedCategoryExamples

/-!
# Completely Distributive `V`-Categories, Projectivity, Duality, and Boolean Case

Formalization of Section 3 (excluding subsections 3.1–3.2 and `A ⊗_{Sup} V` in `SupTensor`) of
Adriana Balan and Alexander Kurz, *"An equational approach to enriched distributivity"*
(`arXiv:2112.13290v1`).

## Main declarations

* `Papers.arxiv_2112_13290.IsCompletelyDistributive`: `sup_A : Downset V A → A` admits a left
  `V`-adjoint, with `isCompletelyDistributive_iff_supV_isEnrichedContinuous`.
* `Papers.arxiv_2112_13290.isCompletelyDistributive_downset`,
  `Papers.arxiv_2112_13290.isCompletelyDistributive_discretePower`,
  `Papers.arxiv_2112_13290.isCompletelyDistributive_self`,
  `Papers.arxiv_2112_13290.isCompletelyDistributive_terminalCat`,
  `Papers.arxiv_2112_13290.isCompletelyDistributive_unitCat_of_isIntegral`: canonical
  `V`-completely distributive categories (`D A`, `V^K`, `V`, `1_⊤`, and `1` when `V` is integral).
* `Papers.arxiv_2112_13290.isCompletelyDistributive_iff_isProjectiveInVSup`: Remark 3.4(1)
  equivalence between `V`-complete distributivity and projectivity in `V-Sup`.
* `Papers.arxiv_2112_13290.IsCompletelyCodistributive`,
  `Papers.arxiv_2112_13290.isCompletelyCodistributive_iff_isCompletelyDistributive_op`,
  `Papers.arxiv_2112_13290.heyting3_not_isCompletelyCodistributive`,
  `Papers.arxiv_2112_13290.IsGirardQuantale`,
  `Papers.arxiv_2112_13290.isCompletelyCodistributive_of_isGirardQuantale`,
  `Papers.arxiv_2112_13290.isCompletelyCodistributive_self_of_isGirardQuantale`,
  `forall_isCompletelyDistributive_imp_codistributive_iff_isGirardQuantale`:
  Remark 3.4(2) failure of self-duality on `Heyting3` vs Lai–Zhang characterization via Girard
  quantales (`Lukasiewicz3`).
* `Papers.arxiv_2112_13290.completelyDistribLattice_of_isCompletelyDistributive`,
  `Papers.arxiv_2112_13290.forall_isCompletelyDistributive_lattice_iff`: Remark 3.4(3) positive
  Lai–Zhang characterization.
* `Papers.arxiv_2112_13290.IsTotallyBelow`,
  `Papers.arxiv_2112_13290.totallyBelowDownset`,
  `Papers.arxiv_2112_13290.isCompletelyDistributive_boolQuantale_iff`: recovery of completely
  distributive lattices and the totally-below left adjoint over `BoolQuantale`.

## Source correspondence

* `main.tex` (`arXiv:2112.13290v1`):
  - Definition (L779–785): `IsCompletelyDistributive`.
  - L790 & L195 footnote: `IsTotallyBelow`, `totallyBelowDownset`,
    `isCompletelyDistributive_boolQuantale_iff`.
  - Remark (L794–800): `IsVCDHom`, `supV_isVCDHom`.
  - Example (L803–812): `D A`, `V^K`, `V`, `1_⊤`, and `1` (under `IsIntegral V`, cf. Erratum 2).
  - Remark 3.4(1) (L818): `isCompletelyDistributive_iff_isProjectiveInVSup`.
  - Remark 3.4(2) (L820–823): `IsCompletelyCodistributive`,
    `heyting3_not_isCompletelyCodistributive`, `IsGirardQuantale`,
    `isCompletelyCodistributive_of_isGirardQuantale`,
    `isCompletelyCodistributive_self_of_isGirardQuantale`,
    `forall_isCompletelyDistributive_imp_codistributive_iff_isGirardQuantale`.
  - Remark 3.4(3) (L824–831): `quantaleM3_self_cd_not_distrib`,
    `forall_isCompletelyDistributive_lattice_iff`.
-/

public section

namespace Papers.arxiv_2112_13290

universe v u u₁ u₂ u₃

open CategoryTheory Opposite
open CategoryTheory.QuantaleEnriched
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

section UniversePolyCompleteDistrib

/-- Universe-polymorphic complete distributivity law `(⨅ i, ⨆ j, f i j) = ⨆ g, ⨅ i, f i (g i)`
derived from `CompletelyDistribLattice.MinimalAxioms α` for arbitrary index universes. -/
theorem completelyDistrib_iInf_iSup_eq {α : Type v} [CompleteLattice α]
    (hcd : Nonempty (CompletelyDistribLattice.MinimalAxioms α))
    {ι : Type u₁} {κ : ι → Type u₂} (f : ∀ i, κ i → α) :
    (⨅ i, ⨆ j, f i j) = ⨆ g : (∀ i, κ i), ⨅ i, f i (g i) := by
  obtain ⟨minAx⟩ := hcd
  refine le_antisymm ?_ (iSup_le fun g ↦ le_iInf fun i ↦ (iInf_le _ i).trans (le_iSup _ (g i)))
  let S : Set (Set α) := Set.range (fun i : ι ↦ Set.range (f i))
  have h1 : (⨅ i : ι, ⨆ j : κ i, f i j) = ⨅ s : S, ⨆ x : s.1, x.1 := by
    simp_rw [iInf_subtype, iSup_subtype, S, iInf_range, iSup_range]
  have h2 : (⨅ s : S, ⨆ x : s.1, x.1) = ⨆ g : (∀ s : S, s.1), ⨅ s : S, (g s).1 :=
    minAx.iInf_iSup_eq (fun (s : S) (x : s.1) ↦ x.val)
  rw [h1, h2]
  refine iSup_le fun g ↦ ?_
  have hex : ∀ i : ι, ∃ j : κ i, f i j = (g ⟨Set.range (f i), i, rfl⟩).1 := fun i ↦
    (g ⟨Set.range (f i), i, rfl⟩).2
  choose h hh using hex
  refine le_trans ?_ (le_iSup (fun f' : (∀ i, κ i) ↦ ⨅ i, f i (f' i)) h)
  refine le_iInf fun i ↦ ?_
  rw [hh i]
  exact iInf_le (fun s : S ↦ (g s).1) ⟨Set.range (f i), i, rfl⟩

end UniversePolyCompleteDistrib

section CompletelyDistributiveDefinition

/-- **Section 3 Definition (`main.tex:779–785`)**: a cocomplete `V`-category `A` is *completely
distributive* (`V-CD`) if `sup_A : Downset V A → A` has a `V`-enriched left adjoint. -/
def IsCompletelyDistributive (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] : Prop :=
  ∃ L : EnrichedFunctor V A (Downset V A), IsEnrichedAdjunction L (supV V A)

/-- Unfolding lemma for `IsCompletelyDistributive`. -/
lemma isCompletelyDistributive_iff (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] :
    IsCompletelyDistributive V A ↔
      ∃ L : EnrichedFunctor V A (Downset V A), IsEnrichedAdjunction L (supV V A) :=
  Iff.rfl

/-- `A` is `V`-completely distributive iff `sup_A : Downset V A → A` is `V`-continuous (preserves
all weighted limits; `main.tex:953`). -/
theorem isCompletelyDistributive_iff_supV_isEnrichedContinuous (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (A : Type u) [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] :
    IsCompletelyDistributive V A ↔ IsEnrichedContinuous (supV V A) :=
  (isEnrichedContinuous_iff_exists_left_adjoint (supV V A)).symm

/-- If `L ⊣ sup_A` in a skeletal cocomplete `V`-category, then `sup_A (L a) = a`. -/
theorem supV_leftAdjoint_id {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) {L : EnrichedFunctor V A (Downset V A)}
    (hadj : IsEnrichedAdjunction L (supV V A)) (a : A) :
    (supV V A).obj (L.obj a) = a := by
  have h := (isEnrichedAdjunction_iff V L (supV V A)).mp hadj
  refine (skeletal_forgetEnrichment_iff A).mp hA _ _ ?_ ?_
  · have ha : 1 ≤ (a ⟶[V] (supV V A).obj ((yonedaV V A).obj a)) := by
      rw [supV_yonedaV V A hA a]; exact one_le_eHom_self V a
    rw [← h a ((yonedaV V A).obj a)] at ha
    rwa [← (isEnrichedAdjunction_iff V (supV V A) (yonedaV V A)).mp
      (supV_adj_yonedaV V A) (L.obj a) a] at ha
  · have hself := one_le_eHom_self V (L.obj a)
    rw [h a (L.obj a)] at hself
    exact hself

/-- Morphisms in `V-CD`: `V`-functors that are both cocontinuous and continuous (`L792–798`). -/
def IsVCDHom {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) : Prop :=
  IsEnrichedCocontinuous F ∧ IsEnrichedContinuous F

/-- Unfolding characterization of `IsVCDHom`. -/
lemma isVCDHom_iff {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) :
    IsVCDHom F ↔ IsEnrichedCocontinuous F ∧ IsEnrichedContinuous F :=
  Iff.rfl

/-- Constructor for `IsVCDHom`. -/
lemma IsVCDHom.mk {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F : EnrichedFunctor V A B} (h1 : IsEnrichedCocontinuous F) (h2 : IsEnrichedContinuous F) :
    IsVCDHom F :=
  ⟨h1, h2⟩

/-- A `V-CD` morphism is cocontinuous. -/
lemma IsVCDHom.isEnrichedCocontinuous {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F : EnrichedFunctor V A B} (hF : IsVCDHom F) : IsEnrichedCocontinuous F :=
  hF.1

/-- A `V-CD` morphism is continuous. -/
lemma IsVCDHom.isEnrichedContinuous {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {F : EnrichedFunctor V A B} (hF : IsVCDHom F) : IsEnrichedContinuous F :=
  hF.2

lemma IsVCDHom.id {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] : IsVCDHom (EnrichedFunctor.id V A) :=
  ⟨IsEnrichedCocontinuous.id A, IsEnrichedContinuous.id A⟩

lemma IsVCDHom.comp {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {C : Type u₃} [EnrichedCategory V C] {F : EnrichedFunctor V A B}
    {G : EnrichedFunctor V B C} (hF : IsVCDHom F) (hG : IsVCDHom G) :
    IsVCDHom (F.comp V G) :=
  ⟨hF.1.comp hG.1, hF.2.comp hG.2⟩

/-- For any `V`-CD category `A`, `sup_A : Downset V A → A` is a morphism in `V-CD` (`L1146`). -/
theorem supV_isVCDHom {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hcd : IsCompletelyDistributive V A) : IsVCDHom (supV V A) :=
  ⟨(supV_adj_yonedaV V A).isEnrichedCocontinuous,
    (isCompletelyDistributive_iff_supV_isEnrichedContinuous V A).mp hcd⟩

end CompletelyDistributiveDefinition

section CanonicalExamples

/-- **Section 3 Example (`L804`)**: `Downset V A` is `V`-CD with left adjoint `D y_A`. -/
theorem isCompletelyDistributive_downset (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (A : Type u) [EnrichedCategory V A] :
    IsCompletelyDistributive V (Downset V A) := by
  refine ⟨downsetMap (yonedaV V A), (isEnrichedAdjunction_iff _ _ _).mpr fun φ Φ ↦ ?_⟩
  rw [supV_downset_eq_downsetMul]
  exact (isEnrichedAdjunction_iff _ _ _).mp (downsetMap_yonedaV_adj_downsetMul V A) φ Φ

/-- Transport `IsCompletelyDistributive` across a `V`-hom-preserving equivalence `A ≃ B`. -/
theorem isCompletelyDistributive_of_homEquiv {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    {B : Type u₂} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (e : A ≃ B) (he : ∀ a₁ a₂ : A, (e a₁ ⟶[V] e a₂) = (a₁ ⟶[V] a₂))
    (hB : IsCompletelyDistributive V B) : IsCompletelyDistributive V A := by
  obtain ⟨LB, hadjB⟩ := hB
  let pull : Downset V A → Downset V B := fun φ ↦
    mkDownset V (fun b ↦ φ.obj (op (e.symm b))) fun b₁ b₂ ↦ by
      have h := he (e.symm b₁) (e.symm b₂)
      rw [e.apply_symm_apply, e.apply_symm_apply] at h
      rw [h]
      exact downset_map_le φ (e.symm b₁) (e.symm b₂)
  let LA : EnrichedFunctor V A (Downset V A) :=
    enrichedFunctorMk
      (fun a ↦ mkDownset V (fun a' ↦ (LB.obj (e a)).obj (op (e a'))) fun a₁ a₂ ↦ by
        rw [← he a₁ a₂]
        exact downset_map_le (LB.obj (e a)) (e a₁) (e a₂))
      fun a₁ a₂ ↦ by
        rw [downset_hom_eq_iInf]
        refine le_iInf fun a' ↦ ?_
        simp only [mkDownset_obj]
        have h1 : (a₁ ⟶[V] a₂) ≤ (LB.obj (e a₁) ⟶[V] LB.obj (e a₂)) := by
          rw [← he a₁ a₂]; exact eHom_le_map LB (e a₁) (e a₂)
        rw [downset_hom_eq_iInf] at h1
        exact h1.trans (iInf_le _ (e a'))
  refine ⟨LA, (isEnrichedAdjunction_iff _ _ _).mpr fun a φ ↦ ?_⟩
  have hsup_out : ∀ b : B, (e ((supV V A).obj φ) ⟶[V] b) = ((supV V B).obj (pull φ) ⟶[V] b) := by
    intro b
    have hsupA := (isEnrichedSup_iff _ _).mp (supV_spec V A φ) (e.symm b)
    have hsupB := (isEnrichedSup_iff _ _).mp (supV_spec V B (pull φ)) b
    have heA : (e ((supV V A).obj φ) ⟶[V] b) = ((supV V A).obj φ ⟶[V] e.symm b) := by
      have := he ((supV V A).obj φ) (e.symm b)
      rwa [e.apply_symm_apply] at this
    rw [heA, hsupA, hsupB, downset_hom_eq_iInf, downset_hom_eq_iInf]
    simp only [yonedaV_obj_obj, pull, mkDownset_obj]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun b' ↦ ?_
      have h := iInf_le (fun a' : A ↦ φ.obj (op a') ⇨ᵣ (a' ⟶[V] e.symm b)) (e.symm b')
      have hebb := he (e.symm b') (e.symm b)
      rw [e.apply_symm_apply, e.apply_symm_apply] at hebb
      rwa [← hebb] at h
    · refine le_iInf fun a' ↦ ?_
      have h := iInf_le (fun b' : B ↦ φ.obj (op (e.symm b')) ⇨ᵣ (b' ⟶[V] b)) (e a')
      rw [e.symm_apply_apply] at h
      have heab := he a' (e.symm b)
      rw [e.apply_symm_apply] at heab
      rwa [heab] at h
  have hs₁ : 1 ≤ ((supV V B).obj (pull φ) ⟶[V] e ((supV V A).obj φ)) :=
    (one_le_eHom_self V (e ((supV V A).obj φ))).trans_eq (hsup_out (e ((supV V A).obj φ)))
  have hs₂ : 1 ≤ (e ((supV V A).obj φ) ⟶[V] (supV V B).obj (pull φ)) :=
    (one_le_eHom_self V ((supV V B).obj (pull φ))).trans_eq
      (hsup_out ((supV V B).obj (pull φ))).symm
  have hA_eq_B : (a ⟶[V] (supV V A).obj φ) = (e a ⟶[V] (supV V B).obj (pull φ)) := by
    rw [← he a ((supV V A).obj φ)]
    refine le_antisymm ?_ ?_
    · calc
        (e a ⟶[V] e ((supV V A).obj φ))
            = (e a ⟶[V] e ((supV V A).obj φ)) * 1 := (mul_one _).symm
        _ ≤ (e a ⟶[V] e ((supV V A).obj φ)) *
              (e ((supV V A).obj φ) ⟶[V] (supV V B).obj (pull φ)) := mul_le_mul_right hs₂ _
        _ ≤ (e a ⟶[V] (supV V B).obj (pull φ)) := eHom_mul_eHom_le V _ _ _
    · calc
        (e a ⟶[V] (supV V B).obj (pull φ))
            = (e a ⟶[V] (supV V B).obj (pull φ)) * 1 := (mul_one _).symm
        _ ≤ (e a ⟶[V] (supV V B).obj (pull φ)) *
              ((supV V B).obj (pull φ) ⟶[V] e ((supV V A).obj φ)) := mul_le_mul_right hs₁ _
        _ ≤ (e a ⟶[V] e ((supV V A).obj φ)) := eHom_mul_eHom_le V _ _ _
  have hLA_eq_LB : (LA.obj a ⟶[V] φ) = (LB.obj (e a) ⟶[V] pull φ) := by
    rw [downset_hom_eq_iInf, downset_hom_eq_iInf]
    refine le_antisymm ?_ ?_
    · refine le_iInf fun b ↦ ?_
      have h := iInf_le (fun a' : A ↦ (LA.obj a).obj (op a') ⇨ᵣ φ.obj (op a')) (e.symm b)
      simp only [LA, enrichedFunctorMk_obj, mkDownset_obj, pull, e.apply_symm_apply] at h ⊢
      exact h
    · refine le_iInf fun a' ↦ ?_
      have h := iInf_le (fun b : B ↦ (LB.obj (e a)).obj (op b) ⇨ᵣ (pull φ).obj (op b)) (e a')
      simp only [LA, enrichedFunctorMk_obj, mkDownset_obj, pull, e.symm_apply_apply] at h ⊢
      exact h
  rw [hLA_eq_LB, hA_eq_B]
  exact ((isEnrichedAdjunction_iff V LB (supV V B)).mp hadjB) (e a) (pull φ)

/-- **Section 3 Example (`L806`)**: for any type `K`, the `V`-valued powerset
`V^K = EnrichedFunctor V (DiscreteV K) V` is `V`-completely distributive. -/
theorem isCompletelyDistributive_discretePower (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (K : Type u) :
    IsCompletelyDistributive V (EnrichedFunctor V (DiscreteV K) V) := by
  let e : EnrichedFunctor V (DiscreteV K) V ≃ Downset V (DiscreteV K) :=
    { toFun := fun f ↦ mkDownset V (fun x ↦ f.obj x) fun x y ↦ by
        by_cases h : x = y
        · subst h; rw [discreteV_hom_self, one_mul]
        · rw [discreteV_hom_ne h, Quantale.bot_mul]; exact bot_le
      invFun := fun φ ↦ enrichedFunctorMk (fun x ↦ φ.obj (op x)) fun x y ↦ by
        by_cases h : x = y
        · subst h; rw [discreteV_hom_self, self_hom_eq_rightMulResiduation]
          exact rightMulResiduation_self _
        · rw [discreteV_hom_ne h]; exact bot_le
      left_inv := fun _ ↦ enrichedFunctor_ext_obj fun _ ↦ by
        rw [enrichedFunctorMk_obj, mkDownset_obj]
      right_inv := fun _ ↦ enrichedFunctor_ext_obj fun ⟨_⟩ ↦ by
        rw [mkDownset_obj, enrichedFunctorMk_obj] }
  refine isCompletelyDistributive_of_homEquiv e (fun f g ↦ ?_)
    (isCompletelyDistributive_downset V (DiscreteV K))
  rw [downset_hom_eq_iInf, enrichedFunctor_hom_eq_iInf]
  refine iInf_congr fun x ↦ ?_
  simp only [e, Equiv.coe_fn_mk, mkDownset_obj, self_hom_eq_rightMulResiduation]

/-- **Section 3 Example (`L808`)**: the quantale `V` itself is `V`-completely distributive. -/
theorem isCompletelyDistributive_self (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] :
    let _ := MonoidalClosed.enrichedCategorySelf V
    IsCompletelyDistributive V V := by
  let _ := MonoidalClosed.enrichedCategorySelf V
  let L : EnrichedFunctor V V (Downset V V) :=
    enrichedFunctorMk
      (fun v ↦ mkDownset V (fun w ↦ (w ⇨ᵣ 1) * v) fun w₁ w₂ ↦ by
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ v
        rw [self_hom_eq_rightMulResiduation]
        exact rightMulResiduation_comp w₁ w₂ 1)
      fun v₁ v₂ ↦ by
        rw [downset_hom_eq_iInf]
        refine le_iInf fun w ↦ ?_
        simp only [mkDownset_obj]
        simp_rw [self_hom_eq_rightMulResiduation]
        rw [Quantale.le_rightMulResiduation_iff, mul_assoc]
        exact mul_le_mul_right (mul_rightMulResiduation_le v₁ v₂) _
  refine ⟨L, (isEnrichedAdjunction_iff _ _ _).mpr fun v Φ ↦ ?_⟩
  have hsup : (supV V V).obj Φ = Φ.obj (op 1) := by
    refine (supV_spec V V Φ).unique skeletal_forgetEnrichment_self
      ((isEnrichedSup_iff _ _).mpr fun w ↦ ?_)
    rw [downset_hom_eq_iInf]
    simp only [yonedaV_obj_obj, self_hom_eq_rightMulResiduation]
    apply le_antisymm
    · refine le_iInf fun u ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff, Quantale.le_rightMulResiduation_iff]
      have hdown := downset_map_le Φ 1 u
      rw [self_hom_eq_rightMulResiduation, Quantale.one_rightMulResiduation] at hdown
      calc
        u * (Φ.obj (op u) * (Φ.obj (op 1) ⇨ᵣ w))
            = (u * Φ.obj (op u)) * (Φ.obj (op 1) ⇨ᵣ w) := (mul_assoc _ _ _).symm
        _ ≤ Φ.obj (op 1) * (Φ.obj (op 1) ⇨ᵣ w) := mul_le_mul_left hdown _
        _ ≤ w := mul_rightMulResiduation_le _ _
    · calc
        (⨅ u : V, Φ.obj (op u) ⇨ᵣ (u ⇨ᵣ w)) ≤ Φ.obj (op 1) ⇨ᵣ (1 ⇨ᵣ w) := iInf_le _ 1
        _ = Φ.obj (op 1) ⇨ᵣ w := by rw [Quantale.one_rightMulResiduation]
  rw [hsup, downset_hom_eq_iInf, self_hom_eq_rightMulResiduation]
  simp only [L, enrichedFunctorMk_obj, mkDownset_obj]
  calc
    (⨅ w : V, ((w ⇨ᵣ 1) * v) ⇨ᵣ Φ.obj (op w))
        = ⨅ w : V, v ⇨ᵣ ((w ⇨ᵣ 1) ⇨ᵣ Φ.obj (op w)) := by
          refine iInf_congr fun w ↦ ?_
          exact (Quantale.rightMulResiduation_rightMulResiduation v (w ⇨ᵣ 1) (Φ.obj (op w))).symm
    _ = v ⇨ᵣ ⨅ w : V, (w ⇨ᵣ 1) ⇨ᵣ Φ.obj (op w) := (rightMulResiduation_iInf v _).symm
    _ = v ⇨ᵣ Φ.obj (op 1) := by
        congr 1
        apply le_antisymm
        · calc
            (⨅ w : V, (w ⇨ᵣ 1) ⇨ᵣ Φ.obj (op w))
                ≤ (1 ⇨ᵣ 1) ⇨ᵣ Φ.obj (op 1) := iInf_le _ 1
            _ = Φ.obj (op 1) := by
                rw [Quantale.one_rightMulResiduation, Quantale.one_rightMulResiduation]
        · refine le_iInf fun w ↦ ?_
          rw [Quantale.le_rightMulResiduation_iff]
          have hdown := downset_map_le Φ w 1
          rwa [self_hom_eq_rightMulResiduation] at hdown

/-- **Section 3 Example (`L810`)**: `TerminalCat V` (`1_⊤ = [d ∅, V]`) is `V`-CD. -/
theorem isCompletelyDistributive_terminalCat (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] : IsCompletelyDistributive V (TerminalCat V) :=
  isCompletelyDistributive_discretePower V PEmpty

/-- **Section 3 Example (`L811` + Erratum 2)**: when `V` is integral (`1 = ⊤`), `UnitCat V` is
cocomplete and `V`-completely distributive (failing whenever `¬ IsIntegral V`). -/
theorem isCompletelyDistributive_unitCat_of_isIntegral (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] [MultiplicativeLattice.IsIntegral V] :
    let _ : IsEnrichedCocomplete V (UnitCat V) :=
      Classical.choice ⟨(unitCat_isEnrichedCocomplete_iff_isIntegral V).mpr inferInstance⟩
    IsCompletelyDistributive V (UnitCat V) := by
  let _ : IsEnrichedCocomplete V (UnitCat V) :=
    Classical.choice ⟨(unitCat_isEnrichedCocomplete_iff_isIntegral V).mpr inferInstance⟩
  let L : EnrichedFunctor V (UnitCat V) (Downset V (UnitCat V)) :=
    enrichedFunctorMk
      (fun _ ↦ mkDownset V (fun _ ↦ (⊥ : V)) fun _ _ ↦ by rw [Quantale.mul_bot])
      fun _ _ ↦ by
        rw [downset_hom_eq_iInf]
        refine le_iInf fun _ ↦ ?_
        simp only [mkDownset_obj, Quantale.bot_rightMulResiduation, le_top]
  refine ⟨L, (isEnrichedAdjunction_iff _ _ _).mpr fun _ φ ↦ ?_⟩
  rw [downset_hom_eq_iInf, unitCat_hom_eq_one, MultiplicativeLattice.IsIntegral.one_eq_top]
  refine le_antisymm le_top (le_iInf fun x ↦ ?_)
  simp only [L, enrichedFunctorMk_obj, mkDownset_obj, Quantale.bot_rightMulResiduation, le_top]

end CanonicalExamples

section ProjectivityInVSup

private lemma downset_sSup_eq {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [EnrichedCategory V A] (S : Set (Downset V A)) :
    @sSup (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A) (downset_skeletal V A)).toSupSet S =
      sSup S := by
  refine (skeletal_forgetEnrichment_iff (Downset V A)).mp (downset_skeletal V A) _ _ ?_ ?_
  · change @LE.le (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A) (downset_skeletal V A)).toLE _ _
    refine @sSup_le (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A)
        (downset_skeletal V A)).toCompleteSemilatticeSup _ _
      fun ψ hψ ↦ ?_
    change 1 ≤ (ψ ⟶[V] sSup S)
    rw [← enrichedFunctorSelf_le_iff_one_le_hom]
    exact le_sSup hψ
  · rw [← enrichedFunctorSelf_le_iff_one_le_hom]
    refine sSup_le fun ψ hψ ↦ ?_
    rw [enrichedFunctorSelf_le_iff_one_le_hom]
    exact @le_sSup (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A)
        (downset_skeletal V A)).toCompleteSemilatticeSup _ _ hψ

private lemma downset_sInf_eq {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [EnrichedCategory V A] (S : Set (Downset V A)) :
    @sInf (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A) (downset_skeletal V A)).toInfSet S =
      sInf S := by
  refine (skeletal_forgetEnrichment_iff (Downset V A)).mp (downset_skeletal V A) _ _ ?_ ?_
  · rw [← enrichedFunctorSelf_le_iff_one_le_hom]
    refine le_sInf fun ψ hψ ↦ ?_
    rw [enrichedFunctorSelf_le_iff_one_le_hom]
    exact @sInf_le (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A)
        (downset_skeletal V A)).toCompleteSemilatticeInf _ _ hψ
  · change @LE.le (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A) (downset_skeletal V A)).toLE _ _
    refine @le_sInf (Downset V A)
      (completeLatticeOfEnrichedCocomplete V (Downset V A)
        (downset_skeletal V A)).toCompleteSemilatticeInf _ _
      fun ψ hψ ↦ ?_
    change 1 ≤ (sInf S ⟶[V] ψ)
    rw [← enrichedFunctorSelf_le_iff_one_le_hom]
    exact sInf_le hψ

/-- Universe-polymorphic lifting property: every skeletal `V`-completely distributive category `P`
lifts cocontinuous `V`-functors along object-surjective cocontinuous `V`-functors in any universes.
-/
theorem exists_lift_of_isCompletelyDistributive {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {P : Type u} [EnrichedCategory V P] [IsEnrichedCocomplete V P]
    (hP : Skeletal (ForgetEnrichment V P)) (hcd : IsCompletelyDistributive V P)
    {E : Type u₁} [EnrichedCategory V E] [IsEnrichedCocomplete V E]
    (hE : Skeletal (ForgetEnrichment V E))
    {B : Type u₂} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B))
    (e : EnrichedFunctor V E B) (he_cocont : IsEnrichedCocontinuous e)
    (he_surj : Function.Surjective e.obj)
    (f : EnrichedFunctor V P B) (hf_cocont : IsEnrichedCocontinuous f) :
    ∃ g : EnrichedFunctor V P E, IsEnrichedCocontinuous g ∧ g.comp V e = f := by
  obtain ⟨L, hadj⟩ := hcd
  obtain ⟨r, hadj_r⟩ := (isEnrichedCocontinuous_iff_exists_right_adjoint e).mp he_cocont
  have her : ∀ b : B, e.obj (r.obj b) = b := by
    intro b
    obtain ⟨x, rfl⟩ := he_surj b
    have hr := (isEnrichedAdjunction_iff V e r).mp hadj_r
    refine (skeletal_forgetEnrichment_iff B).mp hB _ _ ?_ ?_
    · have h1 := one_le_eHom_self V (r.obj (e.obj x))
      rw [← hr] at h1
      exact h1
    · have h1 := (one_le_eHom_self V x).trans (eHom_le_map e x x)
      exact (h1.trans_eq (hr x (e.obj x))).trans (eHom_le_map e _ _)
  let h : EnrichedFunctor V P E := f.comp V r
  let F : EnrichedFunctor V (Downset V P) E := freeCocontinuousLift h
  refine ⟨L.comp V F,
    hadj.isEnrichedCocontinuous.comp (freeCocontinuousLift_isEnrichedCocontinuous h), ?_⟩
  refine enrichedFunctor_ext_obj fun a ↦ ?_
  have hcomp : F.comp V e = (supV V P).comp V f := by
    refine (freeCocontinuousLift_unique hB (f := f) (B := B)
      ((freeCocontinuousLift_isEnrichedCocontinuous h).comp he_cocont) ?_).trans ?_
    · refine enrichedFunctor_ext_obj fun x ↦ ?_
      simp only [EnrichedFunctor.comp_obj, h]
      have hlift := congrArg (fun fn : EnrichedFunctor V P E ↦ fn.obj x)
        (freeCocontinuousLift_comp_yonedaV hE h)
      simp only [EnrichedFunctor.comp_obj] at hlift
      rw [hlift, EnrichedFunctor.comp_obj]
      exact her (f.obj x)
    · exact (freeCocontinuousLift_unique hB (f := f)
        ((supV_adj_yonedaV V P).isEnrichedCocontinuous.comp hf_cocont)
        (enrichedFunctor_ext_obj fun x ↦ by
          simp only [EnrichedFunctor.comp_obj, supV_yonedaV V P hP x])).symm
  have ha := congrArg (fun fn : EnrichedFunctor V (Downset V P) B ↦ fn.obj (L.obj a)) hcomp
  simp only [EnrichedFunctor.comp_obj] at ha ⊢
  rw [ha, supV_leftAdjoint_id hP hadj a]

/-- A skeletal cocomplete `V`-category `P` is *projective in `V-Sup`* (`main.tex:818`) if every
cocontinuous `V`-functor `f : P → B` lifts along every object-surjective cocontinuous `V`-functor
`e : E → B` between skeletal cocomplete `V`-categories. -/
def IsProjectiveInVSup (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (P : Type u) [EnrichedCategory V P] : Prop :=
  ∀ {E : Type max v u} [EnrichedCategory V E] [IsEnrichedCocomplete V E]
    (_ : Skeletal (ForgetEnrichment V E))
    {B : Type u} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (_ : Skeletal (ForgetEnrichment V B))
    (e : EnrichedFunctor V E B) (_ : IsEnrichedCocontinuous e) (_ : Function.Surjective e.obj)
    (f : EnrichedFunctor V P B) (_ : IsEnrichedCocontinuous f),
    ∃ g : EnrichedFunctor V P E, IsEnrichedCocontinuous g ∧ g.comp V e = f

/-- **Remark 3.4(1) (`main.tex:818`)**: a skeletal cocomplete `V`-category `A` is `V`-completely
distributive if and only if it is projective in `V-Sup`. -/
theorem isCompletelyDistributive_iff_isProjectiveInVSup (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (A : Type u) [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) :
    IsCompletelyDistributive V A ↔ IsProjectiveInVSup V A := by
  constructor
  · exact fun hcd _ _ _ hE _ _ _ hB e he_cocont he_surj f hf_cocont ↦
      exists_lift_of_isCompletelyDistributive hA hcd hE hB e he_cocont he_surj f hf_cocont
  · intro hproj
    have hsup_surj : Function.Surjective (supV V A).obj := fun a ↦
      ⟨(yonedaV V A).obj a, supV_yonedaV V A hA a⟩
    obtain ⟨L, hL_cocont, hL_sec⟩ := hproj (downset_skeletal V A) hA (supV V A)
      (supV_adj_yonedaV V A).isEnrichedCocontinuous hsup_surj (EnrichedFunctor.id V A)
      (IsEnrichedCocontinuous.id A)
    have hsec : ∀ a : A, (supV V A).obj (L.obj a) = a := fun a ↦
      congrArg (fun fn : EnrichedFunctor V A A ↦ fn.obj a) hL_sec
    refine ⟨L, (isEnrichedAdjunction_iff _ _ _).mpr fun a φ ↦ le_antisymm ?_ ?_⟩
    · calc
        (L.obj a ⟶[V] φ) ≤ ((supV V A).obj (L.obj a) ⟶[V] (supV V A).obj φ) :=
          eHom_le_map (supV V A) _ _
        _ = (a ⟶[V] (supV V A).obj φ) := by rw [hsec a]
    · have hLx_le : ∀ x b : A, (L.obj x).obj (op b) ≤ (b ⟶[V] x) := fun x b ↦ by
        rw [← yonedaV_hom_eq V b (L.obj x)]
        calc
          ((yonedaV V A).obj b ⟶[V] L.obj x)
              ≤ ((supV V A).obj ((yonedaV V A).obj b) ⟶[V] (supV V A).obj (L.obj x)) :=
                eHom_le_map (supV V A) _ _
          _ = (b ⟶[V] x) := by rw [supV_yonedaV V A hA b, hsec x]
      have hcounit : 1 ≤ (L.obj ((supV V A).obj φ) ⟶[V] φ) := by
        let _ := completeLatticeOfEnrichedCocomplete V A hA
        have hsup_eq := supV_eq_iSup_tensorV A hA φ
        have hmap_sSup := hL_cocont.map_sSup hA (downset_skeletal V A)
          (Set.range fun x : A ↦ tensorV V A (φ.obj (op x)) x)
        have hmap_tensor : ∀ x : A, L.obj (tensorV V A (φ.obj (op x)) x) =
            tensorV V (Downset V A) (φ.obj (op x)) (L.obj x) :=
          fun x ↦ hL_cocont.map_tensorV (downset_skeletal V A) (φ.obj (op x)) x
        have hten_down : ∀ (v : V) (ψ : Downset V A) (b : A),
            (tensorV V (Downset V A) v ψ).obj (op b) = v * ψ.obj (op b) := by
          intro v ψ b
          have h1 : IsEnrichedTensor V v ψ (tensorV V (Downset V A) v ψ) :=
            isEnrichedTensor_tensorV (Downset V A) v ψ
          have h2 : IsEnrichedTensor V v ψ ((quantaleModuleDownset V A).tensor v ψ) :=
            (isEnrichedTensor_iff v ψ ((quantaleModuleDownset V A).tensor v ψ)).mpr fun χ ↦ by
              rw [downset_hom_eq_iInf, downset_hom_eq_iInf, rightMulResiduation_iInf]
              refine iInf_congr fun z ↦ ?_
              rw [quantaleModuleDownset_tensor_obj,
                Quantale.rightMulResiduation_rightMulResiduation, mul_comm v (ψ.obj (op z))]
          have heq := (skeletal_forgetEnrichment_iff (Downset V A)).mp (downset_skeletal V A) _ _
            ((one_le_eHom_self V (tensorV V (Downset V A) v ψ)).trans_eq
              (((isEnrichedTensor_iff v ψ _).mp h1 _).trans
                ((isEnrichedTensor_iff v ψ _).mp h2 _).symm))
            ((one_le_eHom_self V ((quantaleModuleDownset V A).tensor v ψ)).trans_eq
              (((isEnrichedTensor_iff v ψ _).mp h2 _).trans
                ((isEnrichedTensor_iff v ψ _).mp h1 _).symm))
          rw [← heq, quantaleModuleDownset_tensor_obj]
        rw [downset_hom_eq_iInf, le_iInf_iff]
        intro b
        rw [one_le_rightMulResiduation_iff, hsup_eq, iSup, hmap_sSup, downset_sSup_eq,
          enrichedFunctorSelf_sSup_obj]
        refine iSup₂_le ?_
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        rw [hmap_tensor x, hten_down]
        calc
          φ.obj (op x) * (L.obj x).obj (op b)
              ≤ φ.obj (op x) * (b ⟶[V] x) := mul_le_mul_right (hLx_le x b) _
          _ = (b ⟶[V] x) * φ.obj (op x) := mul_comm _ _
          _ ≤ φ.obj (op b) := downset_map_le φ b x
      calc
        (a ⟶[V] (supV V A).obj φ) ≤ (L.obj a ⟶[V] L.obj ((supV V A).obj φ)) :=
          eHom_le_map L _ _
        _ = (L.obj a ⟶[V] L.obj ((supV V A).obj φ)) * 1 := (mul_one _).symm
        _ ≤ (L.obj a ⟶[V] L.obj ((supV V A).obj φ)) * (L.obj ((supV V A).obj φ) ⟶[V] φ) :=
          mul_le_mul_right hcounit _
        _ ≤ (L.obj a ⟶[V] φ) := eHom_mul_eHom_le V _ _ _

end ProjectivityInVSup

section DualityAndGirard

/-- A cocomplete (equivalently complete) `V`-category `A` is *completely co-distributive*
(`V-coCD`, `main.tex:820–823`) if `inf_A : Upset V A → A` has a `V`-enriched right adjoint. -/
def IsCompletelyCodistributive (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] : Prop :=
  ∃ R : EnrichedFunctor V A (Upset V A), IsEnrichedAdjunction (infV V A) R

private lemma isEnrichedCocompleteUpset (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (A : Type u) [EnrichedCategory V A] :
    IsEnrichedCocomplete V (Upset V A) :=
  ⟨fun Φ ↦ by
    let ψ : Upset V A := mkUpset V (fun a ↦ ⨅ χ : Upset V A, Φ.obj (op χ) ⇨ᵣ χ.unop.obj a)
      fun a₁ a₂ ↦ by
        refine le_iInf fun χ ↦ ?_
        rw [Quantale.le_rightMulResiduation_iff]
        calc
          Φ.obj (op χ) * ((a₁ ⟶[V] a₂) * ⨅ χ' : Upset V A, Φ.obj (op χ') ⇨ᵣ χ'.unop.obj a₁)
              = (a₁ ⟶[V] a₂) * (Φ.obj (op χ) *
                  ⨅ χ' : Upset V A, Φ.obj (op χ') ⇨ᵣ χ'.unop.obj a₁) := by ac_rfl
          _ ≤ (a₁ ⟶[V] a₂) * (Φ.obj (op χ) * (Φ.obj (op χ) ⇨ᵣ χ.unop.obj a₁)) :=
              mul_le_mul_right (mul_le_mul_right (iInf_le _ χ) _) _
          _ ≤ (a₁ ⟶[V] a₂) * χ.unop.obj a₁ :=
              mul_le_mul_right (mul_rightMulResiduation_le _ _) _
          _ ≤ χ.unop.obj a₂ := upset_map_le χ a₁ a₂
    refine ⟨ψ, (isEnrichedSup_iff _ _).mpr fun χ' ↦ ?_⟩
    rw [upset_hom_eq_iInf, downset_hom_eq_iInf]
    simp only [yonedaV_obj_obj, ψ, mkUpset_unop_obj]
    simp_rw [rightMulResiduation_iInf]
    rw [iInf_comm]
    refine iInf_congr fun χ ↦ ?_
    rw [upset_hom_eq_iInf, rightMulResiduation_iInf]
    refine iInf_congr fun a ↦ ?_
    rw [Quantale.rightMulResiduation_rightMulResiduation,
      Quantale.rightMulResiduation_rightMulResiduation, mul_comm]⟩

/-- `A` is `V`-completely co-distributive iff `inf_A : Upset V A → A` is cocontinuous. -/
theorem isCompletelyCodistributive_iff_infV_isEnrichedCocontinuous (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (A : Type u) [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] :
    IsCompletelyCodistributive V A ↔ IsEnrichedCocontinuous (infV V A) := by
  have _ : IsEnrichedCocomplete V (Upset V A) := isEnrichedCocompleteUpset V A
  exact (isEnrichedCocontinuous_iff_exists_right_adjoint (infV V A)).symm

/-- Opposite of a cocomplete `V`-category is cocomplete (`main.tex:604, 820`). -/
theorem isEnrichedCocompleteOp (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] [IsEnrichedCocomplete V A] :
    IsEnrichedCocomplete V Aᵒᵖ :=
  let _ : IsEnrichedComplete V A := (isEnrichedCocomplete_iff_isEnrichedComplete A).mp inferInstance
  ⟨fun φ ↦ by
    let ψ : Upset V A := mkUpset V (fun a ↦ φ.obj (op (op a))) fun a₁ a₂ ↦
      downset_map_le φ (op a₂) (op a₁)
    obtain ⟨t, ht⟩ := IsEnrichedComplete.exists_isEnrichedInf ψ
    refine ⟨op t, (isEnrichedSup_iff _ _).mpr fun x ↦ ?_⟩
    rw [downset_hom_eq_iInf]
    simp only [yonedaV_obj_obj]
    rw [← op_unop x]
    have htx := (isEnrichedInf_iff _ _).mp ht x.unop
    rw [upset_hom_eq_iInf] at htx
    simp only [coYonedaV_obj_unop_obj, ψ, mkUpset_unop_obj] at htx
    change (op t ⟶[V] op x.unop) = _
    change (x.unop ⟶[V] t) = _ at htx
    have hop : (op t ⟶[V] op x.unop) = (x.unop ⟶[V] t) := rfl
    rw [hop, htx]
    apply le_antisymm
    · refine le_iInf fun y ↦ ?_
      rw [← op_unop y]
      exact iInf_le (fun a : A ↦ φ.obj (op (op a)) ⇨ᵣ (op a ⟶[V] op x.unop)) y.unop
    · refine le_iInf fun a ↦ ?_
      exact iInf_le (fun y : Aᵒᵖ ↦ φ.obj (op y) ⇨ᵣ (y ⟶[V] op x.unop)) (op a)⟩

/-- **Duality (`main.tex:820`)**: `A` is `V`-completely co-distributive iff `Aᵒᵖ` is `V`-completely
distributive. -/
theorem isCompletelyCodistributive_iff_isCompletelyDistributive_op (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (A : Type u) [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] :
    IsCompletelyCodistributive V A ↔
      (let _ := isEnrichedCocompleteOp V A; IsCompletelyDistributive V Aᵒᵖ) := by
  let _ := isEnrichedCocompleteOp V A
  have hsup_inf : ∀ (φ : Downset V Aᵒᵖ) (a : A),
      (((supV V Aᵒᵖ).obj φ).unop ⟶[V] a) =
        ((infV V A).obj (mkUpset V (fun x ↦ φ.obj (op (op x))) fun x₁ x₂ ↦
          downset_map_le φ (op x₂) (op x₁)) ⟶[V] a) := by
    intro φ a
    let ψ : Upset V A := mkUpset V (fun x ↦ φ.obj (op (op x))) fun x₁ x₂ ↦
      downset_map_le φ (op x₂) (op x₁)
    have hpt : ∀ b : A, (b ⟶[V] ((supV V Aᵒᵖ).obj φ).unop) = (b ⟶[V] (infV V A).obj ψ) := by
      intro b
      have h1 := (isEnrichedSup_iff _ _).mp (supV_spec V Aᵒᵖ φ) (op b)
      rw [downset_hom_eq_iInf] at h1
      change (b ⟶[V] ((supV V Aᵒᵖ).obj φ).unop) = _ at h1
      rw [h1, (isEnrichedInf_iff _ _).mp (infV_spec V A ψ) b, upset_hom_eq_iInf]
      simp only [coYonedaV_obj_unop_obj, ψ, mkUpset_unop_obj, yonedaV_obj_obj]
      apply le_antisymm
      · refine le_iInf fun x ↦ ?_
        exact iInf_le (fun y : Aᵒᵖ ↦ φ.obj (op y) ⇨ᵣ (y ⟶[V] op b)) (op x)
      · refine le_iInf fun y ↦ ?_
        rw [← op_unop y]
        exact iInf_le (fun x : A ↦ φ.obj (op (op x)) ⇨ᵣ (b ⟶[V] x)) y.unop
    have hs₁ : 1 ≤ (((supV V Aᵒᵖ).obj φ).unop ⟶[V] (infV V A).obj ψ) :=
      (one_le_eHom_self V ((supV V Aᵒᵖ).obj φ).unop).trans_eq (hpt _)
    have hs₂ : 1 ≤ ((infV V A).obj ψ ⟶[V] ((supV V Aᵒᵖ).obj φ).unop) :=
      (one_le_eHom_self V ((infV V A).obj ψ)).trans_eq (hpt _).symm
    refine le_antisymm ?_ ?_
    · calc
        (((supV V Aᵒᵖ).obj φ).unop ⟶[V] a)
            = 1 * (((supV V Aᵒᵖ).obj φ).unop ⟶[V] a) := (one_mul _).symm
        _ ≤ ((infV V A).obj ψ ⟶[V] ((supV V Aᵒᵖ).obj φ).unop) *
              (((supV V Aᵒᵖ).obj φ).unop ⟶[V] a) := mul_le_mul_left hs₂ _
        _ ≤ ((infV V A).obj ψ ⟶[V] a) := eHom_mul_eHom_le V _ _ _
    · calc
        ((infV V A).obj ψ ⟶[V] a)
            = 1 * ((infV V A).obj ψ ⟶[V] a) := (one_mul _).symm
        _ ≤ (((supV V Aᵒᵖ).obj φ).unop ⟶[V] (infV V A).obj ψ) *
              ((infV V A).obj ψ ⟶[V] a) := mul_le_mul_left hs₁ _
        _ ≤ (((supV V Aᵒᵖ).obj φ).unop ⟶[V] a) := eHom_mul_eHom_le V _ _ _
  constructor
  · rintro ⟨R, hadjR⟩
    let L : EnrichedFunctor V Aᵒᵖ (Downset V Aᵒᵖ) :=
      enrichedFunctorMk
        (fun x ↦ mkDownset V (fun y ↦ (R.obj x.unop).unop.obj y.unop) fun y₁ y₂ ↦
          upset_map_le (R.obj x.unop) y₂.unop y₁.unop)
        fun x₁ x₂ ↦ by
          rw [downset_hom_eq_iInf]
          refine le_iInf fun y ↦ ?_
          simp only [mkDownset_obj]
          have h := eHom_le_map R x₂.unop x₁.unop
          rw [upset_hom_eq_iInf] at h
          exact h.trans (iInf_le _ y.unop)
    refine ⟨L, (isEnrichedAdjunction_iff _ _ _).mpr fun x φ ↦ ?_⟩
    let ψ : Upset V A := mkUpset V (fun a ↦ φ.obj (op (op a))) fun a₁ a₂ ↦
      downset_map_le φ (op a₂) (op a₁)
    have hL_eq : (L.obj x ⟶[V] φ) = (ψ ⟶[V] R.obj x.unop) := by
      rw [downset_hom_eq_iInf, upset_hom_eq_iInf]
      apply le_antisymm
      · refine le_iInf fun a ↦ ?_
        refine (iInf_le (fun y : Aᵒᵖ ↦ (L.obj x).obj (op y) ⇨ᵣ φ.obj (op y)) (op a)).trans_eq ?_
        congr 1
        · change (mkDownset V (fun y ↦ (R.obj x.unop).unop.obj y.unop) _).obj (op (op a)) = _
          rw [mkDownset_obj, unop_op]
        · change _ = (mkUpset V (fun a ↦ φ.obj (op (op a))) _).unop.obj a
          rw [mkUpset_unop_obj]
      · refine le_iInf fun y ↦ ?_
        rw [← op_unop y]
        refine (iInf_le (fun a : A ↦ (R.obj x.unop).unop.obj a ⇨ᵣ ψ.unop.obj a)
          y.unop).trans_eq ?_
        congr 1
        · change _ = (mkDownset V (fun z ↦ (R.obj x.unop).unop.obj z.unop) _).obj (op (op y.unop))
          rw [mkDownset_obj, unop_op]
        · change (mkUpset V (fun a ↦ φ.obj (op (op a))) _).unop.obj y.unop = _
          rw [mkUpset_unop_obj]
    rw [hL_eq, ← ((isEnrichedAdjunction_iff V (infV V A) R).mp hadjR) ψ x.unop]
    change ((infV V A).obj ψ ⟶[V] x.unop) = (((supV V Aᵒᵖ).obj φ).unop ⟶[V] x.unop)
    exact (hsup_inf φ x.unop).symm
  · rintro ⟨L, hadjL⟩
    let R : EnrichedFunctor V A (Upset V A) :=
      enrichedFunctorMk
        (fun a ↦ mkUpset V (fun b ↦ (L.obj (op a)).obj (op (op b))) fun b₁ b₂ ↦
          downset_map_le (L.obj (op a)) (op b₂) (op b₁))
        fun a₁ a₂ ↦ by
          rw [upset_hom_eq_iInf]
          refine le_iInf fun b ↦ ?_
          simp only [mkUpset_unop_obj]
          have h := eHom_le_map L (op a₂) (op a₁)
          rw [downset_hom_eq_iInf] at h
          exact h.trans (iInf_le _ (op b))
    refine ⟨R, (isEnrichedAdjunction_iff _ _ _).mpr fun ψ a ↦ ?_⟩
    let φ : Downset V Aᵒᵖ := mkDownset V (fun x ↦ ψ.unop.obj x.unop) fun x₁ x₂ ↦
      upset_map_le ψ x₂.unop x₁.unop
    have hR_eq : (ψ ⟶[V] R.obj a) = (L.obj (op a) ⟶[V] φ) := by
      rw [upset_hom_eq_iInf, downset_hom_eq_iInf]
      apply le_antisymm
      · refine le_iInf fun x ↦ ?_
        rw [← op_unop x]
        refine (iInf_le (fun b : A ↦ (R.obj a).unop.obj b ⇨ᵣ ψ.unop.obj b) x.unop).trans_eq ?_
        congr 1
        · change (mkUpset V (fun b ↦ (L.obj (op a)).obj (op (op b))) _).unop.obj x.unop = _
          rw [mkUpset_unop_obj]
        · change _ = (mkDownset V (fun z ↦ ψ.unop.obj z.unop) _).obj (op (op x.unop))
          rw [mkDownset_obj, unop_op]
      · refine le_iInf fun b ↦ ?_
        refine (iInf_le (fun x : Aᵒᵖ ↦ (L.obj (op a)).obj (op x) ⇨ᵣ φ.obj (op x))
          (op b)).trans_eq ?_
        congr 1
        · change _ = (mkUpset V (fun z ↦ (L.obj (op a)).obj (op (op z))) _).unop.obj b
          rw [mkUpset_unop_obj]
        · change (mkDownset V (fun x ↦ ψ.unop.obj x.unop) _).obj (op (op b)) = _
          rw [mkDownset_obj, unop_op]
    have hinf_eq : ((infV V A).obj ψ ⟶[V] a) = (op a ⟶[V] (supV V Aᵒᵖ).obj φ) := by
      change ((infV V A).obj ψ ⟶[V] a) = (((supV V Aᵒᵖ).obj φ).unop ⟶[V] a)
      have hp := hsup_inf φ a
      have hψ_eq : mkUpset V (fun x ↦ φ.obj (op (op x))) (fun x₁ x₂ ↦
          downset_map_le φ (op x₂) (op x₁)) = ψ := by
        refine unop_injective (enrichedFunctor_ext_obj fun x ↦ ?_)
        simp only [mkUpset_unop_obj, φ, mkDownset_obj]
      rw [hψ_eq] at hp
      exact hp.symm
    rw [hR_eq, hinf_eq]
    exact (((isEnrichedAdjunction_iff V L (supV V Aᵒᵖ)).mp hadjL) (op a) φ).symm

private lemma heyting3_le_iff {x y : Heyting3} :
    x ≤ y ↔ x.of ≤ y.of :=
  Iff.rfl

/-- **Remark 3.4(2) (`main.tex:820–823`)**: `Heyting3` is `Heyting3`-CD
(`isCompletelyDistributive_self`) yet is NOT `Heyting3`-completely co-distributive (hence
`Heyting3ᵒᵖ` is cocomplete and `Heyting3`-coCD yet not `Heyting3`-CD), refuting self-duality of
`V-CD`. -/
theorem heyting3_not_isCompletelyCodistributive :
    let _ := MonoidalClosed.enrichedCategorySelf Heyting3
    ¬ IsCompletelyCodistributive Heyting3 Heyting3 := by
  dsimp only
  rintro ⟨R, hadj⟩
  have h := (isEnrichedAdjunction_iff Heyting3 (infV Heyting3 Heyting3) R).mp hadj
  let e1 : Heyting3 := ⟨1⟩
  let ψ₁ : Upset Heyting3 Heyting3 := (coYonedaV Heyting3 Heyting3).obj e1
  let ψ₂ : Upset Heyting3 Heyting3 :=
    mkUpset Heyting3 (fun x ↦ e1 ⊔ x) fun a b ↦ by
      rw [self_hom_eq_rightMulResiduation, Quantale.mul_sup_distrib]
      refine sup_le ?_ ?_
      · calc
          (a ⇨ᵣ b) * e1 ≤ ⊤ * e1 := mul_le_mul_left le_top _
          _ = 1 * e1 := by
              rw [← (MultiplicativeLattice.IsIntegral.one_eq_top : (1 : Heyting3) = ⊤)]
          _ = e1 := one_mul e1
          _ ≤ e1 ⊔ b := le_sup_left
      · rw [mul_comm]
        exact (mul_rightMulResiduation_le a b).trans le_sup_right
  let ψ₁₂ : Upset Heyting3 Heyting3 :=
    mkUpset Heyting3 (fun x ↦ ψ₁.unop.obj x ⊓ ψ₂.unop.obj x) fun a b ↦
      le_inf ((mul_le_mul_right inf_le_left _).trans (upset_map_le ψ₁ a b))
        ((mul_le_mul_right inf_le_right _).trans (upset_map_le ψ₂ a b))
  have hinf1 : 1 ≤ EnrichedCategory.Hom (V := Heyting3) ((infV Heyting3 Heyting3).obj ψ₁) e1 := by
    rw [infV_coYonedaV Heyting3 Heyting3 skeletal_forgetEnrichment_self e1]
    exact one_le_eHom_self Heyting3 e1
  have hinf2 : 1 ≤ EnrichedCategory.Hom (V := Heyting3) ((infV Heyting3 Heyting3).obj ψ₂) e1 := by
    set t := (infV Heyting3 Heyting3).obj ψ₂
    have h1 : 1 ≤ EnrichedCategory.Hom (V := Heyting3) t t := one_le_eHom_self Heyting3 t
    rw [(isEnrichedInf_iff _ _).mp (infV_spec Heyting3 Heyting3 ψ₂) t, upset_hom_eq_iInf,
      le_iInf_iff] at h1
    have hbot := one_le_rightMulResiduation_iff.mp (h1 ⊥)
    simp only [coYonedaV_obj_unop_obj, ψ₂, mkUpset_unop_obj, sup_bot_eq,
      self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff] at hbot
    change 1 ≤ EnrichedCategory.Hom (V := Heyting3) t e1
    rw [self_hom_eq_rightMulResiduation, one_le_rightMulResiduation_iff, heyting3_le_iff]
    have hbot' : (t.of ⊓ 1 : Fin 3) ≤ 0 := by
      have h0 := congrArg MultiplicativeLattice.OfFrame.of (le_bot_iff.mp hbot)
      rw [MultiplicativeLattice.OfFrame.of_mul] at h0
      exact le_of_eq h0
    revert hbot'
    generalize t.of = k
    fin_cases k <;> decide
  rw [h ψ₁ e1, upset_hom_eq_iInf, le_iInf_iff] at hinf1
  rw [h ψ₂ e1, upset_hom_eq_iInf, le_iInf_iff] at hinf2
  have h12 : 1 ≤ (ψ₁₂ ⟶[Heyting3] R.obj e1) := by
    rw [upset_hom_eq_iInf, le_iInf_iff]
    intro x
    rw [one_le_rightMulResiduation_iff]
    simp only [ψ₁₂, mkUpset_unop_obj]
    exact le_inf (one_le_rightMulResiduation_iff.mp (hinf1 x))
      (one_le_rightMulResiduation_iff.mp (hinf2 x))
  rw [← h ψ₁₂ e1] at h12
  have hψ₁₂_eq : ψ₁₂ = (coYonedaV Heyting3 Heyting3).obj ⊤ := by
    refine unop_injective (enrichedFunctor_ext_obj fun x ↦ ?_)
    simp only [ψ₁₂, ψ₁, ψ₂, mkUpset_unop_obj, coYonedaV_obj_unop_obj,
      self_hom_eq_rightMulResiduation]
    rw [← (MultiplicativeLattice.IsIntegral.one_eq_top : (1 : Heyting3) = ⊤),
      Quantale.one_rightMulResiduation]
    by_cases hle : e1 ≤ x
    · have hres : e1 ⇨ᵣ x = ⊤ :=
        le_antisymm le_top (Quantale.le_rightMulResiduation_iff.mpr (by
          rw [← (MultiplicativeLattice.IsIntegral.one_eq_top : (1 : Heyting3) = ⊤), mul_one]
          exact hle))
      rw [hres, top_inf_eq, sup_eq_right.mpr hle]
    · have hx0 : x = ⊥ := by
        rw [heyting3_le_iff] at hle
        have hlt : x.of = 0 := by
          revert hle
          generalize x.of = k
          fin_cases k <;> decide
        exact MultiplicativeLattice.OfFrame.ext hlt
      subst hx0
      have hres : e1 ⇨ᵣ (⊥ : Heyting3) = ⊥ :=
        le_antisymm (sSup_le fun y (hy : e1 * y ≤ ⊥) ↦ by
          rw [heyting3_le_iff]
          have hy' : (1 ⊓ y.of : Fin 3) ≤ 0 := by
            have h0 := congrArg MultiplicativeLattice.OfFrame.of (le_bot_iff.mp hy)
            rw [MultiplicativeLattice.OfFrame.of_mul] at h0
            exact le_of_eq h0
          revert hy'
          generalize y.of = k
          fin_cases k <;> decide) bot_le
      rw [hres, bot_inf_eq]
  rw [hψ₁₂_eq, infV_coYonedaV Heyting3 Heyting3 skeletal_forgetEnrichment_self ⊤,
    self_hom_eq_rightMulResiduation,
    ← (MultiplicativeLattice.IsIntegral.one_eq_top : (1 : Heyting3) = ⊤),
    Quantale.one_rightMulResiduation] at h12
  have hbad := (MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)).monotone h12
  exact absurd hbad (by decide)

/-- A commutative unital quantale `V` is a **Girard quantale** (`main.tex:822`, Yetter 1990) if
there exists a dualizing element `d : V` such that `(v ⇨ᵣ d) ⇨ᵣ d = v` for all `v : V`. -/
def IsGirardQuantale (V : Type v) [CommMonoid V] [CompleteLattice V] : Prop :=
  ∃ d : V, ∀ v : V, (v ⇨ᵣ d) ⇨ᵣ d = v

private lemma girard_rightMulResiduation_flip {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {d : V} (hd : ∀ v : V, (v ⇨ᵣ d) ⇨ᵣ d = v) (u v : V) :
    u ⇨ᵣ v = (v ⇨ᵣ d) ⇨ᵣ (u ⇨ᵣ d) := by
  refine eq_of_forall_le_iff fun x ↦ ?_
  rw [Quantale.le_rightMulResiduation_iff, Quantale.le_rightMulResiduation_iff]
  constructor
  · intro h
    rw [Quantale.le_rightMulResiduation_iff]
    calc
      u * ((v ⇨ᵣ d) * x) = (v ⇨ᵣ d) * (u * x) := mul_left_comm _ _ _
      _ ≤ (v ⇨ᵣ d) * v := mul_le_mul_right h _
      _ = v * (v ⇨ᵣ d) := mul_comm _ _
      _ ≤ d := mul_rightMulResiduation_le _ _
  · intro h
    rw [← hd v, Quantale.le_rightMulResiduation_iff]
    calc
      (v ⇨ᵣ d) * (u * x) = u * ((v ⇨ᵣ d) * x) := mul_left_comm _ _ _
      _ ≤ u * (u ⇨ᵣ d) := mul_le_mul_right h _
      _ ≤ d := mul_rightMulResiduation_le _ _

private lemma skeletal_op {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [EnrichedCategory V A] (hA : Skeletal (ForgetEnrichment V A)) :
    Skeletal (ForgetEnrichment V Aᵒᵖ) :=
  (skeletal_forgetEnrichment_iff Aᵒᵖ).mpr fun x y hxy hyx ↦
    unop_injective ((skeletal_forgetEnrichment_iff A).mp hA x.unop y.unop hyx hxy)

private noncomputable def opEnrichedFunctor {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) : EnrichedFunctor V Cᵒᵖ Dᵒᵖ :=
  enrichedFunctorMk (fun c ↦ op (F.obj c.unop)) fun c₁ c₂ ↦ eHom_le_map F c₂.unop c₁.unop

private lemma opEnrichedFunctor_obj {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    (F : EnrichedFunctor V C D) (c : Cᵒᵖ) :
    (opEnrichedFunctor F).obj c = op (F.obj c.unop) :=
  enrichedFunctorMk_obj _ _ c

private lemma opEnrichedFunctor_adj {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (hadj : IsEnrichedAdjunction F G) :
    IsEnrichedAdjunction (opEnrichedFunctor G) (opEnrichedFunctor F) := by
  refine (isEnrichedAdjunction_iff V _ _).mpr fun d c ↦ ?_
  simp only [opEnrichedFunctor_obj]
  exact ((isEnrichedAdjunction_iff V F G).mp hadj c.unop d.unop).symm

private lemma downsetMap_adj_of_adj {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {C : Type u₁} [EnrichedCategory V C] {D : Type u₂} [EnrichedCategory V D]
    {L : EnrichedFunctor V C D} {R : EnrichedFunctor V D C} (hadj : IsEnrichedAdjunction L R) :
    IsEnrichedAdjunction (downsetMap L) (downsetMap R) := by
  have h := (isEnrichedAdjunction_iff V L R).mp hadj
  rw [isEnrichedAdjunction_iff]
  intro φ ψ
  have hDR : ∀ c : C, ((downsetMap R).obj ψ).obj (op c) = ψ.obj (op (L.obj c)) := fun c ↦ by
    rw [downsetMap_obj_obj]
    apply le_antisymm
    · refine iSup_le fun d ↦ ?_
      rw [← h c d]
      exact downset_map_le ψ (L.obj c) d
    · refine le_iSup_of_le (L.obj c) ?_
      calc
        ψ.obj (op (L.obj c)) = 1 * ψ.obj (op (L.obj c)) := (one_mul _).symm
        _ ≤ (c ⟶[V] R.obj (L.obj c)) * ψ.obj (op (L.obj c)) :=
          mul_le_mul_left ((one_le_eHom_self V (L.obj c)).trans_eq (h c (L.obj c))) _
  rw [downset_hom_eq_iInf, downset_hom_eq_iInf]
  simp_rw [hDR]
  conv_lhs => simp only [downsetMap_obj_obj, unop_op, iSup_rightMulResiduation]
  rw [iInf_comm]
  calc
    (⨅ c : C, ⨅ d : D, ((d ⟶[V] L.obj c) * φ.obj (op c)) ⇨ᵣ ψ.obj (op d))
        = ⨅ c : C, φ.obj (op c) ⇨ᵣ ⨅ d : D, (d ⟶[V] L.obj c) ⇨ᵣ ψ.obj (op d) := by
          refine iInf_congr fun c ↦ ?_
          rw [rightMulResiduation_iInf]
          exact iInf_congr fun d ↦ (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = ⨅ c : C, φ.obj (op c) ⇨ᵣ ψ.obj (op (L.obj c)) := by
        refine iInf_congr fun c ↦ congrArg (φ.obj (op c) ⇨ᵣ ·) ?_
        have hY := yonedaV_hom_eq V (L.obj c) ψ
        rw [downset_hom_eq_iInf] at hY
        simpa only [yonedaV_obj_obj] using hY

private lemma isCompletelyDistributive_downsetOp_of_isGirardQuantale {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (hG : IsGirardQuantale V) (A : Type u)
    [EnrichedCategory V A] :
    let _ := isEnrichedCocompleteOp V (Downset V A)
    IsCompletelyDistributive V (Downset V A)ᵒᵖ := by
  let _ := isEnrichedCocompleteOp V (Downset V A)
  obtain ⟨d, hd⟩ := hG
  have hres := girard_rightMulResiduation_flip hd
  let fwd : (Downset V A)ᵒᵖ → Downset V Aᵒᵖ := fun x ↦
    mkDownset V (fun y ↦ x.unop.obj (op y.unop) ⇨ᵣ d) fun y₁ y₂ ↦ by
      rw [Quantale.le_rightMulResiduation_iff]
      have hmap : (y₂.unop ⟶[V] y₁.unop) * x.unop.obj (op y₁.unop) ≤ x.unop.obj (op y₂.unop) :=
        downset_map_le x.unop y₂.unop y₁.unop
      change x.unop.obj (op y₁.unop) * ((y₂.unop ⟶[V] y₁.unop) * (x.unop.obj (op y₂.unop) ⇨ᵣ d))
        ≤ d
      calc
        _ = ((y₂.unop ⟶[V] y₁.unop) * x.unop.obj (op y₁.unop)) *
              (x.unop.obj (op y₂.unop) ⇨ᵣ d) := by ac_rfl
        _ ≤ x.unop.obj (op y₂.unop) * (x.unop.obj (op y₂.unop) ⇨ᵣ d) := mul_le_mul_left hmap _
        _ ≤ d := mul_rightMulResiduation_le _ _
  let bwd : Downset V Aᵒᵖ → (Downset V A)ᵒᵖ := fun χ ↦
    op (mkDownset V (fun a ↦ χ.obj (op (op a)) ⇨ᵣ d) fun a₁ a₂ ↦ by
      rw [Quantale.le_rightMulResiduation_iff]
      have hmap : ((op a₂ : Aᵒᵖ) ⟶[V] op a₁) * χ.obj (op (op a₁)) ≤ χ.obj (op (op a₂)) :=
        downset_map_le χ (op a₂) (op a₁)
      change χ.obj (op (op a₁)) * (((op a₂ : Aᵒᵖ) ⟶[V] op a₁) * (χ.obj (op (op a₂)) ⇨ᵣ d)) ≤ d
      calc
        _ = (((op a₂ : Aᵒᵖ) ⟶[V] op a₁) * χ.obj (op (op a₁))) *
              (χ.obj (op (op a₂)) ⇨ᵣ d) := by ac_rfl
        _ ≤ χ.obj (op (op a₂)) * (χ.obj (op (op a₂)) ⇨ᵣ d) := mul_le_mul_left hmap _
        _ ≤ d := mul_rightMulResiduation_le _ _)
  let e : (Downset V A)ᵒᵖ ≃ Downset V Aᵒᵖ :=
    { toFun := fwd
      invFun := bwd
      left_inv := fun x ↦ unop_injective (enrichedFunctor_ext_obj fun y ↦ by
        rw [← op_unop y]
        simp only [fwd, bwd, mkDownset_obj, hd])
      right_inv := fun χ ↦ enrichedFunctor_ext_obj fun y ↦ by
        rw [← op_unop y, ← op_unop y.unop]
        simp only [fwd, bwd, mkDownset_obj, hd] }
  refine isCompletelyDistributive_of_homEquiv e (fun x₁ x₂ ↦ ?_)
    (isCompletelyDistributive_downset V Aᵒᵖ)
  change (fwd x₁ ⟶[V] fwd x₂) = (x₂.unop ⟶[V] x₁.unop)
  rw [downset_hom_eq_iInf, downset_hom_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun a ↦ ?_
    refine (iInf_le (fun y : Aᵒᵖ ↦ (fwd x₁).obj (op y) ⇨ᵣ (fwd x₂).obj (op y)) (op a)).trans_eq ?_
    simp only [fwd, mkDownset_obj]
    exact (hres _ _).symm
  · refine le_iInf fun y ↦ ?_
    rw [← op_unop y]
    simp only [fwd, mkDownset_obj]
    rw [← hres]
    exact iInf_le (fun a : A ↦ x₂.unop.obj (op a) ⇨ᵣ x₁.unop.obj (op a)) y.unop

/-- **Remark 3.4(2) (`main.tex:820–823`, Lai–Zhang 2006)**: over any Girard quantale `V`
(even non-integral), every skeletal `V`-completely distributive category is `V`-completely
co-distributive. -/
theorem isCompletelyCodistributive_of_isGirardQuantale {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (hG : IsGirardQuantale V) {A : Type u}
    [EnrichedCategory V A] [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A))
    (hcd : IsCompletelyDistributive V A) : IsCompletelyCodistributive V A := by
  rw [isCompletelyCodistributive_iff_isCompletelyDistributive_op]
  let _ := isEnrichedCocompleteOp V A
  let _ := isEnrichedCocompleteOp V (Downset V A)
  obtain ⟨L, hadjL⟩ := hcd
  obtain ⟨LB, hadjLB⟩ := isCompletelyDistributive_downsetOp_of_isGirardQuantale hG A
  let J : EnrichedFunctor V Aᵒᵖ (Downset V A)ᵒᵖ := opEnrichedFunctor (yonedaV V A)
  let P : EnrichedFunctor V (Downset V A)ᵒᵖ Aᵒᵖ := opEnrichedFunctor (supV V A)
  let E : EnrichedFunctor V Aᵒᵖ (Downset V A)ᵒᵖ := opEnrichedFunctor L
  have hJP : IsEnrichedAdjunction J P := opEnrichedFunctor_adj (supV_adj_yonedaV V A)
  have hPE : IsEnrichedAdjunction P E := opEnrichedFunctor_adj hadjL
  have hPE_id : ∀ x : Aᵒᵖ, P.obj (E.obj x) = x := fun x ↦ by
    simp only [P, E, opEnrichedFunctor_obj, supV_leftAdjoint_id hA hadjL x.unop, op_unop]
  have hDP : IsEnrichedAdjunction (downsetMap P) (downsetMap E) := downsetMap_adj_of_adj hPE
  have hPE_down : ∀ φ : Downset V Aᵒᵖ, (downsetMap P).obj ((downsetMap E).obj φ) = φ := by
    intro φ
    refine enrichedFunctor_ext_obj fun x ↦ ?_
    rw [← op_unop x, downsetMap_obj_obj]
    apply le_antisymm
    · refine iSup_le fun b ↦ ?_
      rw [downsetMap_obj_obj, Quantale.mul_iSup_distrib]
      refine iSup_le fun y ↦ ?_
      rw [← mul_assoc]
      have hbe : (b ⟶[V] E.obj y) = (P.obj b ⟶[V] y) :=
        ((isEnrichedAdjunction_iff V P E).mp hPE b y).symm
      rw [hbe]
      calc
        ((x.unop ⟶[V] P.obj b) * (P.obj b ⟶[V] y)) * φ.obj (op y)
            ≤ (x.unop ⟶[V] y) * φ.obj (op y) :=
              mul_le_mul_left (eHom_mul_eHom_le V x.unop (P.obj b) y) _
        _ ≤ φ.obj (op x.unop) := downset_map_le φ x.unop y
    · refine le_iSup_of_le (E.obj x.unop) ?_
      rw [downsetMap_obj_obj]
      refine le_trans ?_ (mul_le_mul_right (le_iSup _ x.unop) _)
      have h1 : (1 : V) ≤ (x.unop ⟶[V] P.obj (E.obj x.unop)) := by
        rw [hPE_id x.unop]; exact one_le_eHom_self V x.unop
      have h2 : (1 : V) ≤ (E.obj x.unop ⟶[V] E.obj x.unop) := one_le_eHom_self V (E.obj x.unop)
      calc
        φ.obj (op x.unop) = 1 * (1 * φ.obj (op x.unop)) := by rw [one_mul, one_mul]
        _ ≤ (x.unop ⟶[V] P.obj (E.obj x.unop)) * ((E.obj x.unop ⟶[V] E.obj x.unop) *
              φ.obj (op x.unop)) := mul_le_mul' h1 (mul_le_mul_left h2 _)
  have hP_sup : ∀ φ : Downset V Aᵒᵖ,
      P.obj ((supV V (Downset V A)ᵒᵖ).obj ((downsetMap E).obj φ)) = (supV V Aᵒᵖ).obj φ := by
    intro φ
    exact (hPE.isEnrichedCocontinuous.map_supV (skeletal_op hA) _).trans (congrArg _ (hPE_down φ))
  refine ⟨J.comp V (LB.comp V (downsetMap P)), (isEnrichedAdjunction_iff _ _ _).mpr fun x φ ↦ ?_⟩
  change ((downsetMap P).obj (LB.obj (J.obj x)) ⟶[V] φ) = (x ⟶[V] (supV V Aᵒᵖ).obj φ)
  rw [((isEnrichedAdjunction_iff _ _ _).mp hDP) (LB.obj (J.obj x)) φ,
    ((isEnrichedAdjunction_iff _ _ _).mp hadjLB) (J.obj x) ((downsetMap E).obj φ),
    ((isEnrichedAdjunction_iff _ _ _).mp hJP) x ((supV V (Downset V A)ᵒᵖ).obj
      ((downsetMap E).obj φ)),
    hP_sup φ]

/-- Over any Girard quantale `V` (even non-integral), `V` itself is `V`-completely
co-distributive (`main.tex:822`). -/
theorem isCompletelyCodistributive_self_of_isGirardQuantale (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] (hG : IsGirardQuantale V) :
    let _ := MonoidalClosed.enrichedCategorySelf V
    IsCompletelyCodistributive V V := by
  let _ := MonoidalClosed.enrichedCategorySelf V
  exact isCompletelyCodistributive_of_isGirardQuantale hG skeletal_forgetEnrichment_self
    (isCompletelyDistributive_self V)

/-- **Remark 3.4(2) (`main.tex:822`, Lai–Zhang 2006)**: for an integral quantale `V`, every
skeletal `V`-completely distributive category is `V`-completely co-distributive if and only if
`V` is a Girard quantale. -/
theorem forall_isCompletelyDistributive_imp_codistributive_iff_isGirardQuantale (V : Type v)
    [CommMonoid V] [CompleteLattice V] [IsQuantale V] [MultiplicativeLattice.IsIntegral V] :
    (∀ (A : Type v) [EnrichedCategory V A] [IsEnrichedCocomplete V A],
      Skeletal (ForgetEnrichment V A) →
        IsCompletelyDistributive V A → IsCompletelyCodistributive V A) ↔
      IsGirardQuantale V := by
  refine ⟨fun h ↦ ?_,
    fun hG A _ _ hA hcd ↦ isCompletelyCodistributive_of_isGirardQuantale hG hA hcd⟩
  let _ := MonoidalClosed.enrichedCategorySelf V
  let _ := isEnrichedCocompleteUpset V V
  have hcoc : IsEnrichedCocontinuous (infV V V) :=
    (isCompletelyCodistributive_iff_infV_isEnrichedCocontinuous V V).mp
      (h V skeletal_forgetEnrichment_self (isCompletelyDistributive_self V))
  have hup_skeletal : Skeletal (ForgetEnrichment V (Upset V V)) :=
    skeletal_op (skeletal_forgetEnrichment_enrichedFunctor (V := V) skeletal_forgetEnrichment_self)
  let constUpset : V → Upset V V := fun c ↦
    mkUpset V (fun _ ↦ c) fun x₁ x₂ ↦ by
      calc
        EnrichedCategory.Hom (V := V) x₁ x₂ * c ≤ ⊤ * c := mul_le_mul_left le_top _
        _ = 1 * c := by rw [MultiplicativeLattice.IsIntegral.one_eq_top]
        _ = c := one_mul c
  have htensor_self : ∀ v w : V, tensorV V V v w = v * w := fun v w ↦ by
    apply le_antisymm
    · refine (one_le_self_hom_iff V (tensorV V V v w) (v * w)).mp ?_
      rw [tensorV_hom_eq, self_hom_eq_rightMulResiduation,
        Quantale.rightMulResiduation_rightMulResiduation, mul_comm w v]
      exact rightMulResiduation_self (v * w)
    · have h1 := one_le_eHom_self V (tensorV V V v w)
      rw [tensorV_hom_eq, self_hom_eq_rightMulResiduation,
        Quantale.rightMulResiduation_rightMulResiduation, mul_comm w v,
        one_le_rightMulResiduation_iff] at h1
      exact h1
  have htensor_upset : ∀ v : V,
      tensorV V (Upset V V) v (constUpset ⊥) = constUpset (v ⇨ᵣ ⊥) := fun v ↦ by
    refine (skeletal_forgetEnrichment_iff (Upset V V)).mp hup_skeletal _ _ ?_ ?_
    · rw [tensorV_hom_eq, one_le_rightMulResiduation_iff, upset_hom_eq_iInf]
      refine le_iInf fun x ↦ ?_
      simp only [constUpset, mkUpset_unop_obj]
      rw [Quantale.le_rightMulResiduation_iff, mul_comm]
      exact mul_rightMulResiduation_le _ _
    · rw [upset_hom_eq_iInf, le_iInf_iff]
      intro x
      rw [one_le_rightMulResiduation_iff]
      have h1 : 1 ≤ (tensorV V (Upset V V) v (constUpset ⊥) ⟶[V]
          tensorV V (Upset V V) v (constUpset ⊥)) := one_le_eHom_self V _
      rw [tensorV_hom_eq, one_le_rightMulResiduation_iff, upset_hom_eq_iInf, le_iInf_iff] at h1
      have hx := h1 x
      simp only [constUpset, mkUpset_unop_obj] at hx ⊢
      rw [Quantale.le_rightMulResiduation_iff] at hx ⊢
      rwa [mul_comm]
  have hinf_const : ∀ c : V, (infV V V).obj (constUpset c) = c ⇨ᵣ ⊥ := fun c ↦ by
    refine (infV_spec V V (constUpset c)).unique skeletal_forgetEnrichment_self
      ((isEnrichedInf_iff _ _).mpr fun y ↦ ?_)
    rw [upset_hom_eq_iInf]
    simp only [coYonedaV_obj_unop_obj, constUpset, mkUpset_unop_obj,
      self_hom_eq_rightMulResiduation]
    apply le_antisymm
    · refine le_iInf fun x ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff, Quantale.le_rightMulResiduation_iff]
      calc
        y * (c * (y ⇨ᵣ (c ⇨ᵣ ⊥))) = c * (y * (y ⇨ᵣ (c ⇨ᵣ ⊥))) := by ac_rfl
        _ ≤ c * (c ⇨ᵣ ⊥) := mul_le_mul_right (mul_rightMulResiduation_le _ _) _
        _ ≤ ⊥ := mul_rightMulResiduation_le _ _
        _ ≤ x := bot_le
    · rw [Quantale.le_rightMulResiduation_iff]
      have h0 : (⨅ x : V, c ⇨ᵣ (y ⇨ᵣ x)) ≤ c ⇨ᵣ (y ⇨ᵣ ⊥) := iInf_le _ ⊥
      calc
        y * ⨅ x : V, c ⇨ᵣ (y ⇨ᵣ x) ≤ y * (c ⇨ᵣ (y ⇨ᵣ ⊥)) := mul_le_mul_right h0 _
        _ ≤ (c ⇨ᵣ ⊥) := by
          rw [Quantale.le_rightMulResiduation_iff]
          calc
            c * (y * (c ⇨ᵣ (y ⇨ᵣ ⊥))) = y * (c * (c ⇨ᵣ (y ⇨ᵣ ⊥))) := by ac_rfl
            _ ≤ y * (y ⇨ᵣ ⊥) := mul_le_mul_right (mul_rightMulResiduation_le _ _) _
            _ ≤ ⊥ := mul_rightMulResiduation_le _ _
  refine ⟨⊥, fun v ↦ ?_⟩
  have hmap := hcoc.map_tensorV skeletal_forgetEnrichment_self v (constUpset ⊥)
  rw [htensor_upset v, hinf_const (v ⇨ᵣ ⊥), hinf_const ⊥, Quantale.bot_rightMulResiduation,
    htensor_self v ⊤, ← MultiplicativeLattice.IsIntegral.one_eq_top, mul_one] at hmap
  exact hmap

/-- `Lukasiewicz3` is a Girard quantale (with dualizing element `0`). -/
theorem lukasiewicz3_isGirardQuantale : IsGirardQuantale Lukasiewicz3 :=
  ⟨⟨0⟩, fun ⟨v⟩ ↦ by
    rw [Lukasiewicz3.rightMulResiduation_eq, Lukasiewicz3.rightMulResiduation_eq]
    ext; revert v; decide⟩

/-- `Lukasiewicz3` itself is `Lukasiewicz3`-completely co-distributive. -/
theorem lukasiewicz3_isCompletelyCodistributive :
    let _ := MonoidalClosed.enrichedCategorySelf Lukasiewicz3
    IsCompletelyCodistributive Lukasiewicz3 Lukasiewicz3 :=
  isCompletelyCodistributive_self_of_isGirardQuantale Lukasiewicz3 lukasiewicz3_isGirardQuantale

/-- `Heyting3` is NOT a Girard quantale. -/
theorem heyting3_not_isGirardQuantale : ¬ IsGirardQuantale Heyting3 := by
  rintro ⟨d, hd⟩
  have hbot : d = ⊥ := by
    have h0 := hd ⊥
    rwa [Quantale.bot_rightMulResiduation,
      ← (MultiplicativeLattice.IsIntegral.one_eq_top : (1 : Heyting3) = ⊤),
      Quantale.one_rightMulResiduation] at h0
  subst hbot
  let e1 : Heyting3 := ⟨1⟩
  have h1 := hd e1
  have hle : (e1 ⇨ᵣ (⊥ : Heyting3)) ≤ ⊥ := sSup_le fun x (hx : e1 * x ≤ ⊥) ↦ by
    rw [heyting3_le_iff]
    have hx' : (1 ⊓ x.of : Fin 3) ≤ 0 := by
      have h0 := congrArg MultiplicativeLattice.OfFrame.of (le_bot_iff.mp hx)
      rw [MultiplicativeLattice.OfFrame.of_mul] at h0
      exact le_of_eq h0
    revert hx'
    generalize x.of = k
    fin_cases k <;> decide
  rw [le_bot_iff.mp hle, Quantale.bot_rightMulResiduation] at h1
  have heq := (MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)).congr_arg h1
  exact absurd heq (by decide)

end DualityAndGirard

section LaiZhangPositive

/-- **Remark 3.4(3) (`main.tex:824–826`)**: `QuantaleM3` (and `QuantaleN5`) is `V`-CD over
itself while failing lattice distributivity. -/
theorem quantaleM3_self_cd_not_distrib :
    (let _ := MonoidalClosed.enrichedCategorySelf QuantaleM3
     IsCompletelyDistributive QuantaleM3 QuantaleM3) ∧ ¬ IsDistribLattice QuantaleM3 :=
  ⟨isCompletelyDistributive_self QuantaleM3, QuantaleM3.not_isDistribLattice⟩

theorem quantaleN5_self_cd_not_distrib :
    (let _ := MonoidalClosed.enrichedCategorySelf QuantaleN5
     IsCompletelyDistributive QuantaleN5 QuantaleN5) ∧ ¬ IsDistribLattice QuantaleN5 :=
  ⟨isCompletelyDistributive_self QuantaleN5, QuantaleN5.not_isDistribLattice⟩

/-- **Remark 3.4(3) positive theorem (`main.tex:828`, Lai–Zhang 2006)**: whenever `V` is a
completely distributive lattice, every skeletal `V`-completely distributive category `A` is
completely distributive as a lattice. -/
theorem completelyDistribLattice_of_isCompletelyDistributive {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V]
    (hcdV : Nonempty (CompletelyDistribLattice.MinimalAxioms V))
    {A : Type u} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (hcdA : IsCompletelyDistributive V A) :
    Nonempty (@CompletelyDistribLattice.MinimalAxioms A
      (completeLatticeOfEnrichedCocomplete V A hA)) := by
  let clD : CompleteLattice (Downset V A) := instCompleteLatticeEnrichedFunctorSelf Aᵒᵖ
  let minAxD : @CompletelyDistribLattice.MinimalAxioms (Downset V A) clD :=
    { iInf_iSup_eq := fun {ι κ} f ↦ enrichedFunctor_ext_obj fun x ↦ by
        simp only [enrichedFunctorSelf_iInf_obj, enrichedFunctorSelf_iSup_obj]
        exact completelyDistrib_iInf_iSup_eq hcdV (fun i j ↦ (f i j).obj x) }
  let cdlD : CompletelyDistribLattice (Downset V A) :=
    @CompletelyDistribLattice.ofMinimalAxioms (Downset V A) clD minAxD
  let clA : CompleteLattice A := completeLatticeOfEnrichedCocomplete V A hA
  let supHom : @CompleteLatticeHom (Downset V A) A clD clA :=
    { toFun := (supV V A).obj
      map_sSup' := fun S ↦ by
        rw [← downset_sSup_eq S]
        exact (supV_adj_yonedaV V A).isEnrichedCocontinuous.map_sSup (downset_skeletal V A) hA S
      map_sInf' := fun S ↦ by
        rw [← downset_sInf_eq S]
        exact ((isCompletelyDistributive_iff_supV_isEnrichedContinuous V A).mp hcdA).map_sInf
          (downset_skeletal V A) hA S }
  have hsurj : Function.Surjective supHom := fun a ↦
    ⟨(yonedaV V A).obj a, supV_yonedaV V A hA a⟩
  exact ⟨@CompletelyDistribLattice.minimalAxioms_of_completeLatticeHom_surjective (Downset V A) A
    cdlD clA supHom hsurj⟩

private theorem minimalAxioms_of_le_iff {α : Type v} (cl₁ cl₂ : CompleteLattice α)
    (hle : ∀ a b : α, cl₁.le a b ↔ cl₂.le a b)
    (hmin : @CompletelyDistribLattice.MinimalAxioms α cl₁) :
    @CompletelyDistribLattice.MinimalAxioms α cl₂ := by
  have hSup : ∀ s : Set α, id (@sSup α cl₂.toSupSet s) =
      @iSup α _ cl₁.toSupSet fun a ↦ @iSup α _ cl₁.toSupSet fun _ : a ∈ s ↦ id a := by
    intro s
    change @sSup α cl₂.toSupSet s = @iSup α _ cl₁.toSupSet fun a ↦
      @iSup α _ cl₁.toSupSet fun _ : a ∈ s ↦ a
    rw [← @sSup_eq_iSup α cl₁ s]
    refine @le_antisymm α cl₂.toPartialOrder _ _ ?_ ?_
    · refine @sSup_le α cl₂.toCompleteSemilatticeSup s _ fun a ha ↦ ?_
      exact (hle a _).mp (@le_sSup α cl₁.toCompleteSemilatticeSup s a ha)
    · rw [← hle]
      refine @sSup_le α cl₁.toCompleteSemilatticeSup s _ fun a ha ↦ ?_
      exact (hle a _).mpr (@le_sSup α cl₂.toCompleteSemilatticeSup s a ha)
  have hInf : ∀ s : Set α, id (@sInf α cl₂.toInfSet s) =
      @iInf α _ cl₁.toInfSet fun a ↦ @iInf α _ cl₁.toInfSet fun _ : a ∈ s ↦ id a := by
    intro s
    change @sInf α cl₂.toInfSet s = @iInf α _ cl₁.toInfSet fun a ↦
      @iInf α _ cl₁.toInfSet fun _ : a ∈ s ↦ a
    rw [← @sInf_eq_iInf α cl₁ s]
    refine @le_antisymm α cl₂.toPartialOrder _ _ ?_ ?_
    · rw [← hle]
      refine @le_sInf α cl₁.toCompleteSemilatticeInf s _ fun a ha ↦ ?_
      exact (hle _ a).mpr (@sInf_le α cl₂.toCompleteSemilatticeInf s a ha)
    · refine @le_sInf α cl₂.toCompleteSemilatticeInf s _ fun a ha ↦ ?_
      exact (hle _ a).mp (@sInf_le α cl₁.toCompleteSemilatticeInf s a ha)
  exact @Function.Injective.completelyDistribLatticeMinimalAxioms α α
    cl₂ cl₁ hmin id Function.injective_id hSup hInf

/-- **Remark 3.4(3) (`main.tex:828`, Lai–Zhang 2006)**: every `V`-completely distributive
category is completely distributive as a lattice iff `V` itself is a completely distributive
lattice. -/
theorem forall_isCompletelyDistributive_lattice_iff (V : Type v) [CommMonoid V]
    [instCL : CompleteLattice V] [IsQuantale V] :
    (∀ (A : Type v) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
        (hA : Skeletal (ForgetEnrichment V A)),
      IsCompletelyDistributive V A →
        Nonempty (@CompletelyDistribLattice.MinimalAxioms A
          (completeLatticeOfEnrichedCocomplete V A hA))) ↔
      Nonempty (@CompletelyDistribLattice.MinimalAxioms V instCL) := by
  constructor
  · intro hall
    let _ := MonoidalClosed.enrichedCategorySelf V
    obtain ⟨minAx⟩ := hall V skeletal_forgetEnrichment_self (isCompletelyDistributive_self V)
    exact ⟨minimalAxioms_of_le_iff
      (completeLatticeOfEnrichedCocomplete V V skeletal_forgetEnrichment_self) instCL
      (fun a b ↦ (completeLatticeOfEnrichedCocomplete_le_iff V V
        skeletal_forgetEnrichment_self a b).trans (one_le_self_hom_iff V a b)) minAx⟩
  · intro hcdV A _ _ hA hcdA
    exact completelyDistribLattice_of_isCompletelyDistributive hcdV hA hcdA

end LaiZhangPositive

section BooleanTotallyBelow

/-- Totally-below relation `a ≪ b` in a complete lattice (`main.tex:195` footnote): for every
`S : Set A` with `b ≤ sSup S`, there exists `x ∈ S` with `a ≤ x`. -/
def IsTotallyBelow {A : Type u} [CompleteLattice A] (a b : A) : Prop :=
  ∀ S : Set A, b ≤ sSup S → ∃ x ∈ S, a ≤ x

lemma isTotallyBelow_le_of {A : Type u} [CompleteLattice A] {a b : A} (h : IsTotallyBelow a b) :
    a ≤ b := by
  obtain ⟨x, hx, hax⟩ := h {b} (le_sSup rfl)
  rw [Set.mem_singleton_iff] at hx
  exact hx ▸ hax

private lemma isTotallyBelow_mono_left {A : Type u} [CompleteLattice A] {a₁ a₂ b : A}
    (ha : a₁ ≤ a₂) (h : IsTotallyBelow a₂ b) : IsTotallyBelow a₁ b := fun S hS ↦
  let ⟨x, hx, ha₂x⟩ := h S hS
  ⟨x, hx, ha.trans ha₂x⟩

private lemma isTotallyBelow_mono_right {A : Type u} [CompleteLattice A] {a b₁ b₂ : A}
    (h : IsTotallyBelow a b₁) (hb : b₁ ≤ b₂) : IsTotallyBelow a b₂ := fun S hS ↦
  h S (hb.trans hS)

/-- In any completely distributive lattice, every element is the join of elements totally below it.
-/
theorem eq_sSup_isTotallyBelow_of_completelyDistrib {A : Type u} [CompleteLattice A]
    (hcd : Nonempty (CompletelyDistribLattice.MinimalAxioms A)) (a : A) :
    a = sSup {b : A | IsTotallyBelow b a} := by
  refine le_antisymm ?_ (sSup_le fun _ hb ↦ isTotallyBelow_le_of hb)
  let ℬ : Set (Set A) := {S : Set A | a ≤ sSup S}
  have hS_eq : ∀ S : ℬ, sSup S.1 = ⨆ x : S.1, x.1 := fun S ↦
    le_antisymm (sSup_le fun x hx ↦ le_iSup (fun y : S.1 ↦ y.1) ⟨x, hx⟩)
      (iSup_le fun y ↦ le_sSup y.2)
  have hinf : a = ⨅ S : ℬ, ⨆ x : S.1, x.1 := by
    refine le_antisymm ?_ ?_
    · refine le_iInf fun S ↦ ?_
      rw [← hS_eq S]
      exact S.2
    · have haB : ({a} : Set A) ∈ ℬ := le_sSup rfl
      refine (iInf_le (fun S : ℬ ↦ ⨆ x : S.1, x.1) ⟨{a}, haB⟩).trans ?_
      rw [← hS_eq ⟨{a}, haB⟩, sSup_singleton]
  have htb : ∀ f : (∀ S : ℬ, S.1), IsTotallyBelow (⨅ S : ℬ, (f S).1) a := fun f S hS ↦
    ⟨(f ⟨S, hS⟩).1, (f ⟨S, hS⟩).2, iInf_le (fun T : ℬ ↦ (f T).1) ⟨S, hS⟩⟩
  conv_lhs => rw [hinf, completelyDistrib_iInf_iSup_eq hcd (fun (S : ℬ) (x : S.1) ↦ x.val)]
  exact iSup_le fun f ↦ le_sSup (htb f)

/-- Canonical `BoolQuantale`-functor `a ↦ {b | IsTotallyBelow b a}` (`L790`). -/
noncomputable def totallyBelowDownset (A : Type u) [EnrichedCategory BoolQuantale A]
    [IsEnrichedCocomplete BoolQuantale A] (hA : Skeletal (ForgetEnrichment BoolQuantale A)) :
    EnrichedFunctor BoolQuantale A (Downset BoolQuantale A) :=
  let _ := completeLatticeOfEnrichedCocomplete BoolQuantale A hA
  let _ := Classical.propDecidable
  enrichedFunctorMk
    (fun a ↦ mkDownset BoolQuantale
      (fun b ↦ if IsTotallyBelow b a then (⊤ : BoolQuantale) else ⊥) fun b₁ b₂ ↦ by
        rcases boolQuantale_eq_top_or_bot (b₁ ⟶[BoolQuantale] b₂) with htop | hbot
        · have hb₁₂ : b₁ ≤ b₂ := (boolQuantale_one_le_iff _).mpr htop
          by_cases hb₂ : IsTotallyBelow b₂ a
          · simp only [hb₂, isTotallyBelow_mono_left hb₁₂ hb₂, ↓reduceIte]; exact le_top
          · simp only [hb₂, ↓reduceIte, htop, Quantale.mul_bot, bot_le]
        · rw [hbot, Quantale.bot_mul]; exact bot_le)
    fun a₁ a₂ ↦ by
      rw [downset_hom_eq_iInf]
      refine le_iInf fun b ↦ ?_
      simp only [mkDownset_obj]
      rcases boolQuantale_eq_top_or_bot (a₁ ⟶[BoolQuantale] a₂) with htop | hbot
      · have ha₁₂ : a₁ ≤ a₂ := (boolQuantale_one_le_iff _).mpr htop
        by_cases hb₁ : IsTotallyBelow b a₁
        · simp only [hb₁, isTotallyBelow_mono_right hb₁ ha₁₂, ↓reduceIte,
            Quantale.rightMulResiduation_top, le_top]
        · simp only [hb₁, ↓reduceIte, Quantale.bot_rightMulResiduation, le_top]
      · rw [hbot]; exact bot_le

/-- Whenever every element of `A` is the join of elements totally below it, `totallyBelowDownset`
is left `BoolQuantale`-adjoint to `supV BoolQuantale A` (`L790`). -/
theorem totallyBelowDownset_adj_supV (A : Type u) [EnrichedCategory BoolQuantale A]
    [IsEnrichedCocomplete BoolQuantale A] (hA : Skeletal (ForgetEnrichment BoolQuantale A))
    (hsSup : let _ := completeLatticeOfEnrichedCocomplete BoolQuantale A hA
      ∀ a : A, a = sSup {b : A | IsTotallyBelow b a}) :
    IsEnrichedAdjunction (totallyBelowDownset A hA) (supV BoolQuantale A) := by
  let _ := completeLatticeOfEnrichedCocomplete BoolQuantale A hA
  let _ := Classical.propDecidable
  have hsup_eq : ∀ φ : Downset BoolQuantale A,
      (supV BoolQuantale A).obj φ = sSup {b : A | φ.obj (op b) = ⊤} := by
    intro φ
    refine le_antisymm ?_ ?_
    · change 1 ≤ ((supV BoolQuantale A).obj φ ⟶[BoolQuantale] sSup {b : A | φ.obj (op b) = ⊤})
      rw [(isEnrichedSup_iff _ _).mp (supV_spec BoolQuantale A φ), downset_hom_eq_iInf,
        le_iInf_iff]
      intro b
      rw [yonedaV_obj_obj, unop_op, one_le_rightMulResiduation_iff]
      rcases boolQuantale_eq_top_or_bot (φ.obj (op b)) with htop | hbot
      · have hle : b ≤ sSup {x : A | φ.obj (op x) = ⊤} := le_sSup htop
        change 1 ≤ (b ⟶[BoolQuantale] sSup {x : A | φ.obj (op x) = ⊤}) at hle
        rw [htop, ← (MultiplicativeLattice.IsIntegral.one_eq_top : (1 : BoolQuantale) = ⊤)]
        exact hle
      · rw [hbot]; exact bot_le
    · refine sSup_le fun b hb ↦ ?_
      change 1 ≤ (b ⟶[BoolQuantale] (supV BoolQuantale A).obj φ)
      have h1 : 1 ≤ ((supV BoolQuantale A).obj φ ⟶[BoolQuantale] (supV BoolQuantale A).obj φ) :=
        one_le_eHom_self BoolQuantale _
      rw [(isEnrichedSup_iff _ _).mp (supV_spec BoolQuantale A φ), downset_hom_eq_iInf,
        le_iInf_iff] at h1
      have hle := one_le_rightMulResiduation_iff.mp (h1 b)
      rw [yonedaV_obj_obj] at hle
      change 1 ≤ (b ⟶[BoolQuantale] (supV BoolQuantale A).obj φ)
      have hb' : φ.obj (op b) = ⊤ := hb
      rw [hb', ← (MultiplicativeLattice.IsIntegral.one_eq_top : (1 : BoolQuantale) = ⊤)] at hle
      exact hle
  rw [isEnrichedAdjunction_iff]
  intro a φ
  have hiff : 1 ≤ ((totallyBelowDownset A hA).obj a ⟶[BoolQuantale] φ) ↔
      1 ≤ (a ⟶[BoolQuantale] (supV BoolQuantale A).obj φ) := by
    rw [downset_hom_eq_iInf, le_iInf_iff]
    change (∀ b : A, 1 ≤ ((totallyBelowDownset A hA).obj a).obj (op b) ⇨ᵣ φ.obj (op b)) ↔
      a ≤ (supV BoolQuantale A).obj φ
    simp only [one_le_rightMulResiduation_iff, totallyBelowDownset, enrichedFunctorMk_obj,
      mkDownset_obj, hsup_eq]
    constructor
    · intro h
      rw [hsSup a]
      refine sSup_le fun b hb ↦ le_sSup ?_
      have hle := h b
      split_ifs at hle with hb'
      · exact le_antisymm le_top hle
      · exact False.elim (hb' hb)
    · intro ha b
      split_ifs with hb
      · obtain ⟨x, hx, hbx⟩ := hb {x : A | φ.obj (op x) = ⊤} ha
        have hx' : φ.obj (op x) = ⊤ := hx
        have hdown := downset_map_le φ b x
        have hbxt : (b ⟶[BoolQuantale] x) = ⊤ := (boolQuantale_one_le_iff _).mp hbx
        rw [hbxt, hx', boolQuantale_mul_eq_inf, top_inf_eq] at hdown
        exact hdown
      · exact bot_le
  rcases boolQuantale_eq_top_or_bot ((totallyBelowDownset A hA).obj a ⟶[BoolQuantale] φ) with
    hL | hL <;>
    rcases boolQuantale_eq_top_or_bot (a ⟶[BoolQuantale] (supV BoolQuantale A).obj φ) with
      hR | hR
  · exact hL.trans hR.symm
  · exfalso
    have h1 := hiff.mp (hL ▸ le_top)
    rw [hR, boolQuantale_one_le_iff] at h1
    have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) h1
    cases this
  · exfalso
    have h1 := hiff.mpr (hR ▸ le_top)
    rw [hL, boolQuantale_one_le_iff] at h1
    have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) h1
    cases this
  · exact hL.trans hR.symm

/-- **L195 / L790**: over `BoolQuantale`, a skeletal cocomplete `2`-category `A` is
`BoolQuantale`-completely distributive iff its underlying complete lattice is completely
distributive. -/
theorem isCompletelyDistributive_boolQuantale_iff {A : Type u} [EnrichedCategory BoolQuantale A]
    [IsEnrichedCocomplete BoolQuantale A] (hA : Skeletal (ForgetEnrichment BoolQuantale A)) :
    IsCompletelyDistributive BoolQuantale A ↔
      Nonempty (@CompletelyDistribLattice.MinimalAxioms A
        (completeLatticeOfEnrichedCocomplete BoolQuantale A hA)) :=
  ⟨fun hcdA ↦ completelyDistribLattice_of_isCompletelyDistributive
      boolQuantale_completelyDistrib hA hcdA,
    fun hcd ↦ ⟨totallyBelowDownset A hA,
      totallyBelowDownset_adj_supV A hA
        (let _ := completeLatticeOfEnrichedCocomplete BoolQuantale A hA
         eq_sSup_isTotallyBelow_of_completelyDistrib hcd)⟩⟩

end BooleanTotallyBelow

end Papers.arxiv_2112_13290
