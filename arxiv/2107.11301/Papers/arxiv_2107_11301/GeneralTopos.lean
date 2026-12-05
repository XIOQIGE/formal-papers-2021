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

public import Papers.arxiv_2107_11301.Inclusions
public import Papers.arxiv_2107_11301.MonoClosure

import PaperLib.CategoryTheory.Logic.ElementaryTopos

/-!
# General-Topos Lawvere–Tierney Bijection and `MonoOver` Lifting (`Section 3`)

This module formalizes Section 3 of Eduardo Ochs,
*Each closure operator induces a topology and vice-versa ("version for children")*
(`arXiv:2107.11301v1`), lifting closure operators, dense/closed factorizations, and the
closure–topology bijection to arbitrary elementary toposes without canonical inclusions:

1. **Classifier product projections**: product-truth monomorphisms `ClassifierOps.truthProdId`
   (`⊤ × id`) and `ClassifierOps.idProdTruth` (`id × ⊤`) classifying `Limits.prod.fst` and
   `Limits.prod.snd`.
2. **Lawvere–Tierney correspondence on `MonoClosureOperator`**: `ofLawvereTierney` and
   `toLawvereTierney` with mutual-inverse theorems (`toLawvereTierney_ofLawvereTierney`,
   `equiv_ofLawvereTierney_toLawvereTierney`).
3. **`MonoOver`-level lifting**: `ModalityOps.clMonoOver`, characterization of `C1`–`C5` up to
   `MonoOverOps.Equiv`, and `UniversalClosureOps` dense/closed monomorphisms and dense–closed
   factorization `d = m ≫ d̄`.
4. **Sierpiński separation witnesses**: strict chain `⊥ < doubleNeg < ⊤` on
   `Presheaf.classifier (Fin 2)` and dense/closed/iso separation on `⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)`.

## Main declarations

- `Papers.arxiv_2107_11301.ClassifierOps.χ_truth`,
  `Papers.arxiv_2107_11301.ClassifierOps.truthProdId`,
  `Papers.arxiv_2107_11301.ClassifierOps.idProdTruth`,
  `Papers.arxiv_2107_11301.ClassifierOps.χ_truthProdId`,
  `Papers.arxiv_2107_11301.ClassifierOps.χ_idProdTruth`,
  `Papers.arxiv_2107_11301.ClassifierOps.prod_lift_χ_truthProdId_idProdTruth`
- `Papers.arxiv_2107_11301.MonoClosureOperator.ofLawvereTierney`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.toLawvereTierney`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.χ_clHom_eq_comp`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.toLawvereTierney_ofLawvereTierney`,
  `Papers.arxiv_2107_11301.MonoClosureOperator.equiv_ofLawvereTierney_toLawvereTierney`
- `Papers.arxiv_2107_11301.ModalityOps.clMonoOver`,
  `Papers.arxiv_2107_11301.ModalityOps.contained_clMonoOver`,
  `Papers.arxiv_2107_11301.ModalityOps.clMonoOver_idem_equiv`,
  `Papers.arxiv_2107_11301.ModalityOps.clMonoOver_inf_equiv`,
  `Papers.arxiv_2107_11301.ModalityOps.clMonoOver_pullback_equiv`,
  `Papers.arxiv_2107_11301.UniversalClosureOps.IsDenseMono`,
  `Papers.arxiv_2107_11301.UniversalClosureOps.IsClosedMono`,
  `Papers.arxiv_2107_11301.UniversalClosureOps.isIso_of_isDenseMono_of_isClosedMono`,
  `Papers.arxiv_2107_11301.UniversalClosureOps.exists_dense_closed_factorization`
- `Papers.arxiv_2107_11301.sierpinskiDoubleNegClosure`,
  `Papers.arxiv_2107_11301.bot_lt_doubleNeg_sierpinski`,
  `Papers.arxiv_2107_11301.doubleNeg_lt_top_sierpinski`

## Source correspondence

- `2020clops-and-tops.tex` (`\label{without-inclusions}`, §3,
  lines 2317–2535):
  - `\diag{LT3-last-construction}` (lines 2116–2163): `ClassifierOps.truthProdId`,
    `ClassifierOps.idProdTruth`, `ClassifierOps.χ_truthProdId`, `ClassifierOps.χ_idProdTruth`,
    `ClassifierOps.prod_lift_χ_truthProdId_idProdTruth`.
  - `\label{thm:top-to-clop}`, `\label{thm:clop-to-top-1}`, `\label{thm:clop-to-top-2}`, &
    `\label{clop-top-bij}` (general topos): `MonoClosureOperator.ofLawvereTierney`,
    `MonoClosureOperator.toLawvereTierney`, `MonoClosureOperator.χ_clHom_eq_comp`,
    `MonoClosureOperator.toLawvereTierney_ofLawvereTierney`,
    `MonoClosureOperator.equiv_ofLawvereTierney_toLawvereTierney`,
    `MonoClosureOperator.toUniversalSubobjectClosure_ofLawvereTierney`,
    `MonoClosureOperator.toLawvereTierney_eq_orderIsoUniversalClosure_symm`.
  - Section 3 lifting (`\label{without-inclusions}`): `ModalityOps.clMonoOver`,
    `ModalityOps.contained_clMonoOver`, `ModalityOps.clMonoOver_idem_equiv`,
    `ModalityOps.clMonoOver_inf_equiv`, `ModalityOps.clMonoOver_pullback_equiv`,
    `UniversalClosureOps.IsDenseMono`, `UniversalClosureOps.IsClosedMono`,
    `UniversalClosureOps.isIso_of_isDenseMono_of_isClosedMono`,
    `UniversalClosureOps.exists_dense_closed_factorization`.
-/

@[expose] public section

namespace Papers.arxiv_2107_11301

open CategoryTheory Category Limits

universe v u

/-! ### 1. Classifier Product Projections (`⊤ × id` and `id × ⊤`) -/

namespace ClassifierOps
section ClassifierHelpers
variable {E : Type u} [Category.{v} E]

/-- The characteristic morphism of `𝒞.truth : 𝒞.Ω₀ ⟶ 𝒞.Ω` is `𝟙 𝒞.Ω`. -/
theorem χ_truth (𝒞 : Subobject.Classifier E) : 𝒞.χ 𝒞.truth = 𝟙 𝒞.Ω :=
  (𝒞.uniq 𝒞.truth (IsPullback.of_id_snd (f := 𝒞.truth))).symm

private lemma isPullback_of_mono_to_truth (𝒞 : Subobject.Classifier E) {P X : E} (i : P ⟶ X)
    [Mono i] (proj : X ⟶ 𝒞.Ω) (hw : i ≫ proj = 𝒞.χ₀ P ≫ 𝒞.truth)
    (liftFn : ∀ s : PullbackCone proj 𝒞.truth, s.pt ⟶ P)
    (hfst : ∀ s : PullbackCone proj 𝒞.truth, liftFn s ≫ i = s.fst) :
    IsPullback i (𝒞.χ₀ P) proj 𝒞.truth :=
  ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ liftFn hfst (fun _ ↦ Subsingleton.elim _ _)
    (fun s _ hk _ ↦ (cancel_mono i).mp (hk.trans (hfst s).symm))⟩⟩

section Pullbacks
variable [HasPullbacks E]

/-- Two monomorphisms into `X` have equal characteristic morphisms iff they are `MonoEquiv`. -/
theorem χ_eq_χ_iff_monoEquiv (𝒞 : Subobject.Classifier E) {A B X : E} (f : A ⟶ X) (g : B ⟶ X)
    [Mono f] [Mono g] : 𝒞.χ f = 𝒞.χ g ↔ MonoEquiv f g := by
  rw [← (𝒞.predEquiv X).apply_eq_iff_eq, 𝒞.predEquiv_χ, 𝒞.predEquiv_χ,
    subobject_mk_eq_mk_iff_monoEquiv]

/-- Contravariant naturality of `𝒞.χ` under pullback along any morphism `f : B ⟶ X`. -/
theorem χ_pullback_fst (𝒞 : Subobject.Classifier E) {B D X : E} (f : B ⟶ X) (d : D ⟶ X) [Mono d] :
    𝒞.χ (Limits.pullback.fst f d) = f ≫ 𝒞.χ d :=
  (𝒞.uniq (Limits.pullback.fst f d)
    ((IsPullback.of_hasPullback f d).paste_vert (𝒞.isPullback d))).symm

end Pullbacks

section FiniteLimits
variable [HasFiniteLimits E]

/-- `𝒞.χ (interPullbackHom c d)` equals `Limits.prod.lift (𝒞.χ c) (𝒞.χ d) ≫ 𝒞.conjHom`. -/
@[simp, grind =]
theorem χ_interPullbackHom (𝒞 : Subobject.Classifier E) {C₁ C₂ X : E} (c : C₁ ⟶ X) (d : C₂ ⟶ X)
    [Mono c] [Mono d] :
    𝒞.χ (interPullbackHom c d) = Limits.prod.lift (𝒞.χ c) (𝒞.χ d) ≫ 𝒞.conjHom :=
  (𝒞.predEquiv X).injective <| by
    rw [𝒞.predEquiv_χ, subobject_mk_interPullbackHom, 𝒞.predEquiv_conjHom, 𝒞.predEquiv_χ,
      𝒞.predEquiv_χ]

/-- The product monomorphism `⊤ × id := Limits.prod.map 𝒞.truth (𝟙 𝒞.Ω)` classifying `prod.fst`. -/
noncomputable def truthProdId (𝒞 : Subobject.Classifier E) :
    Limits.prod 𝒞.Ω₀ 𝒞.Ω ⟶ Limits.prod 𝒞.Ω 𝒞.Ω :=
  Limits.prod.map 𝒞.truth (𝟙 𝒞.Ω)

theorem truthProdId_def (𝒞 : Subobject.Classifier E) :
    truthProdId 𝒞 = Limits.prod.map 𝒞.truth (𝟙 𝒞.Ω) := rfl

/-- Monicity of `truthProdId 𝒞 : 𝒞.Ω₀ ⨯ 𝒞.Ω ⟶ 𝒞.Ω ⨯ 𝒞.Ω`. -/
instance mono_truthProdId (𝒞 : Subobject.Classifier E) : Mono (truthProdId 𝒞) where
  right_cancellation _ _ huv := Limits.prod.hom_ext
    ((cancel_mono 𝒞.truth).mp (by simpa [truthProdId_def] using huv =≫ Limits.prod.fst))
    (by simpa [truthProdId_def] using huv =≫ Limits.prod.snd)

/-- The product monomorphism `id × ⊤ := Limits.prod.map (𝟙 𝒞.Ω) 𝒞.truth` classifying `prod.snd`. -/
noncomputable def idProdTruth (𝒞 : Subobject.Classifier E) :
    Limits.prod 𝒞.Ω 𝒞.Ω₀ ⟶ Limits.prod 𝒞.Ω 𝒞.Ω :=
  Limits.prod.map (𝟙 𝒞.Ω) 𝒞.truth

theorem idProdTruth_def (𝒞 : Subobject.Classifier E) :
    idProdTruth 𝒞 = Limits.prod.map (𝟙 𝒞.Ω) 𝒞.truth := rfl

/-- Monicity of `idProdTruth 𝒞 : 𝒞.Ω ⨯ 𝒞.Ω₀ ⟶ 𝒞.Ω ⨯ 𝒞.Ω`. -/
instance mono_idProdTruth (𝒞 : Subobject.Classifier E) : Mono (idProdTruth 𝒞) where
  right_cancellation _ _ huv := Limits.prod.hom_ext
    (by simpa [idProdTruth_def] using huv =≫ Limits.prod.fst)
    ((cancel_mono 𝒞.truth).mp (by simpa [idProdTruth_def] using huv =≫ Limits.prod.snd))

/-- `truthProdId 𝒞` is the pullback of `𝒞.truth` along `Limits.prod.fst`. -/
theorem isPullback_truthProdId (𝒞 : Subobject.Classifier E) :
    IsPullback (truthProdId 𝒞) (𝒞.χ₀ (Limits.prod 𝒞.Ω₀ 𝒞.Ω)) Limits.prod.fst 𝒞.truth :=
  isPullback_of_mono_to_truth 𝒞 (truthProdId 𝒞) Limits.prod.fst
    (by rw [truthProdId_def, Limits.prod.map_fst,
          Subsingleton.elim (Limits.prod.fst : Limits.prod 𝒞.Ω₀ 𝒞.Ω ⟶ 𝒞.Ω₀) (𝒞.χ₀ _)])
    (fun s ↦ Limits.prod.lift s.snd (s.fst ≫ Limits.prod.snd))
    (fun s ↦ Limits.prod.hom_ext (by simpa [truthProdId_def] using s.condition.symm)
      (by simp [truthProdId_def]))

/-- `idProdTruth 𝒞` is the pullback of `𝒞.truth` along `Limits.prod.snd`. -/
theorem isPullback_idProdTruth (𝒞 : Subobject.Classifier E) :
    IsPullback (idProdTruth 𝒞) (𝒞.χ₀ (Limits.prod 𝒞.Ω 𝒞.Ω₀)) Limits.prod.snd 𝒞.truth :=
  isPullback_of_mono_to_truth 𝒞 (idProdTruth 𝒞) Limits.prod.snd
    (by rw [idProdTruth_def, Limits.prod.map_snd,
          Subsingleton.elim (Limits.prod.snd : Limits.prod 𝒞.Ω 𝒞.Ω₀ ⟶ 𝒞.Ω₀) (𝒞.χ₀ _)])
    (fun s ↦ Limits.prod.lift (s.fst ≫ Limits.prod.fst) s.snd)
    (fun s ↦ Limits.prod.hom_ext (by simp [idProdTruth_def])
      (by simpa [idProdTruth_def] using s.condition.symm))

/-- The characteristic morphism of `truthProdId 𝒞` (`⊤ × id`) is `Limits.prod.fst`. -/
@[simp, grind =]
theorem χ_truthProdId (𝒞 : Subobject.Classifier E) : 𝒞.χ (truthProdId 𝒞) = Limits.prod.fst :=
  (𝒞.uniq (truthProdId 𝒞) (isPullback_truthProdId 𝒞)).symm

/-- The characteristic morphism of `idProdTruth 𝒞` (`id × ⊤`) is `Limits.prod.snd`. -/
@[simp, grind =]
theorem χ_idProdTruth (𝒞 : Subobject.Classifier E) : 𝒞.χ (idProdTruth 𝒞) = Limits.prod.snd :=
  (𝒞.uniq (idProdTruth 𝒞) (isPullback_idProdTruth 𝒞)).symm

/-- Pairing `𝒞.χ (truthProdId 𝒞)` and `𝒞.χ (idProdTruth 𝒞)` yields `𝟙 (Limits.prod 𝒞.Ω 𝒞.Ω)`. -/
theorem prod_lift_χ_truthProdId_idProdTruth (𝒞 : Subobject.Classifier E) :
    Limits.prod.lift (𝒞.χ (truthProdId 𝒞)) (𝒞.χ (idProdTruth 𝒞)) =
      𝟙 (Limits.prod 𝒞.Ω 𝒞.Ω) := by
  apply Limits.prod.hom_ext <;> simp

end FiniteLimits
end ClassifierHelpers
end ClassifierOps

/-! ### 2. General-Topos Correspondence Between Lawvere–Tierney Modalities and Mono-Closures -/

namespace MonoClosureOperator
section LawvereTierneyCorrespondence
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

/-- Construct a `MonoClosureOperator E` directly from `j : Subobject.LawvereTierneyModality 𝒞` by
pulling back `𝒞.truth` along `𝒞.χ d ≫ j.hom`. -/
noncomputable def ofLawvereTierney (𝒞 : Subobject.Classifier E)
    (j : Subobject.LawvereTierneyModality 𝒞) : MonoClosureOperator E := by
  have hχ : ∀ {D X : E} (d : D ⟶ X) [Mono d],
      𝒞.χ (Limits.pullback.fst (𝒞.χ d ≫ j.hom) 𝒞.truth) = 𝒞.χ d ≫ j.hom := fun d _ ↦
    (𝒞.uniq _ (IsPullback.of_hasPullback (𝒞.χ d ≫ j.hom) 𝒞.truth)).symm
  have hcomm : ∀ {D X : E} (d : D ⟶ X) [Mono d],
      d ≫ (𝒞.χ d ≫ j.hom) = 𝒞.χ₀ D ≫ 𝒞.truth := fun {D _} d _ ↦ by
    rw [← Category.assoc, (𝒞.isPullback d).w, Category.assoc, j.truth_comp]
  have hmc4 : ∀ {C₁ C₂ D : E} (c : C₁ ⟶ D) (d : C₂ ⟶ D) [Mono c] [Mono d],
      MonoEquiv (Limits.pullback.fst (𝒞.χ (interPullbackHom c d) ≫ j.hom) 𝒞.truth)
        (interPullbackHom (Limits.pullback.fst (𝒞.χ c ≫ j.hom) 𝒞.truth)
          (Limits.pullback.fst (𝒞.χ d ≫ j.hom) 𝒞.truth)) := fun c d _ _ ↦
    (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mp <| by
      rw [hχ, ClassifierOps.χ_interPullbackHom, Category.assoc, j.prod_lift_conjHom_comp,
        ClassifierOps.χ_interPullbackHom, hχ, hχ]
  exact
    { clObj := fun d _ ↦ Limits.pullback (𝒞.χ d ≫ j.hom) 𝒞.truth
      clHom := fun d _ ↦ Limits.pullback.fst (𝒞.χ d ≫ j.hom) 𝒞.truth
      toCl := fun d _ ↦ Limits.pullback.lift d (𝒞.χ₀ _) (hcomm d)
      toCl_comp_clHom := fun d _ ↦ Limits.pullback.lift_fst d (𝒞.χ₀ _) (hcomm d)
      clHom_idem := fun d _ ↦ (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mp <| by
        rw [hχ, hχ, Category.assoc, j.idem]
      clHom_mono := fun {C₁ C₂ D c d} _ _ hcd ↦ by
        have hc_eq := (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 c (interPullbackHom c d)).mpr
          (monoEquiv_interPullbackHom_of_monoLe hcd)
        have hcl_eq : MonoEquiv (Limits.pullback.fst (𝒞.χ c ≫ j.hom) 𝒞.truth)
            (Limits.pullback.fst (𝒞.χ (interPullbackHom c d) ≫ j.hom) 𝒞.truth) :=
          (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mp (by rw [hχ, hχ, hc_eq])
        exact (monoLe_iff_monoEquiv_interPullbackHom _ _).mpr (hcl_eq.trans (hmc4 c d))
      clHom_inter := fun c d _ _ ↦ hmc4 c d
      clHom_pullback := fun f d _ ↦ (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mp <| by
        rw [hχ, ClassifierOps.χ_pullback_fst, ClassifierOps.χ_pullback_fst, hχ, Category.assoc] }

theorem ofLawvereTierney_clObj (𝒞 : Subobject.Classifier E)
    (j : Subobject.LawvereTierneyModality 𝒞) {D X : E} (d : D ⟶ X) [Mono d] :
    (ofLawvereTierney 𝒞 j).clObj d = Limits.pullback (𝒞.χ d ≫ j.hom) 𝒞.truth := rfl

theorem ofLawvereTierney_clHom (𝒞 : Subobject.Classifier E)
    (j : Subobject.LawvereTierneyModality 𝒞) {D X : E} (d : D ⟶ X) [Mono d] :
    (ofLawvereTierney 𝒞 j).clHom d = Limits.pullback.fst (𝒞.χ d ≫ j.hom) 𝒞.truth := rfl

@[simp, grind =]
theorem χ_ofLawvereTierney_clHom (𝒞 : Subobject.Classifier E)
    (j : Subobject.LawvereTierneyModality 𝒞) {D X : E} (d : D ⟶ X) [Mono d] :
    𝒞.χ ((ofLawvereTierney 𝒞 j).clHom d) = 𝒞.χ d ≫ j.hom :=
  (𝒞.uniq _ (IsPullback.of_hasPullback (𝒞.χ d ≫ j.hom) 𝒞.truth)).symm

/-- For any `cl : MonoClosureOperator E` and `d : D ⟶ X`, `𝒞.χ (cl.clHom d)` factors as
`𝒞.χ d ≫ 𝒞.χ (cl.clHom 𝒞.truth)`. -/
theorem χ_clHom_eq_comp_χ_clHom_truth (cl : MonoClosureOperator E) (𝒞 : Subobject.Classifier E)
    {D X : E} (d : D ⟶ X) [Mono d] :
    𝒞.χ (cl.clHom d) = 𝒞.χ d ≫ 𝒞.χ (cl.clHom 𝒞.truth) := by
  have hd_eq : MonoEquiv d (Limits.pullback.fst (𝒞.χ d) 𝒞.truth) :=
    (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mp
      (by rw [ClassifierOps.χ_pullback_fst, ClassifierOps.χ_truth, Category.comp_id])
  have hcl_eq := (cl.clHom_congr hd_eq).trans (cl.clHom_pullback (𝒞.χ d) 𝒞.truth)
  rw [(ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mpr hcl_eq, ClassifierOps.χ_pullback_fst]

/-- Construct the Lawvere–Tierney modality `cl.toLawvereTierney 𝒞` induced by a
`MonoClosureOperator E`, with underlying endomorphism `𝒞.χ (cl.clHom 𝒞.truth) : 𝒞.Ω ⟶ 𝒞.Ω`. -/
noncomputable def toLawvereTierney (cl : MonoClosureOperator E) (𝒞 : Subobject.Classifier E) :
    Subobject.LawvereTierneyModality 𝒞 where
  hom := 𝒞.χ (cl.clHom 𝒞.truth)
  truth_comp := by
    have hid := cl.χ_clHom_eq_comp_χ_clHom_truth 𝒞 (𝟙 𝒞.Ω₀)
    rwa [(ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mpr (cl.clHom_id 𝒞.Ω₀), 𝒞.χ_id,
      𝒞.trueConst_Ω₀, eq_comm] at hid
  idem := by
    have h := cl.χ_clHom_eq_comp_χ_clHom_truth 𝒞 (cl.clHom 𝒞.truth)
    rwa [(ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mpr (cl.clHom_idem 𝒞.truth), eq_comm] at h
  conjHom_comp := by
    let jhom : 𝒞.Ω ⟶ 𝒞.Ω := 𝒞.χ (cl.clHom 𝒞.truth)
    have hpair : ∀ {C₁ C₂ X : E} (c : C₁ ⟶ X) (d : C₂ ⟶ X) [Mono c] [Mono d],
        Limits.prod.lift (𝒞.χ c) (𝒞.χ d) ≫ (𝒞.conjHom ≫ jhom) =
          Limits.prod.lift (𝒞.χ c) (𝒞.χ d) ≫ (Limits.prod.map jhom jhom ≫ 𝒞.conjHom) :=
      fun c d _ _ ↦ by
        have h := (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mpr (cl.clHom_inter c d)
        rwa [cl.χ_clHom_eq_comp_χ_clHom_truth 𝒞, ClassifierOps.χ_interPullbackHom, Category.assoc,
          ClassifierOps.χ_interPullbackHom, cl.χ_clHom_eq_comp_χ_clHom_truth 𝒞 c,
          cl.χ_clHom_eq_comp_χ_clHom_truth 𝒞 d, ← Limits.prod.lift_map_assoc] at h
    have hspec := hpair (ClassifierOps.truthProdId 𝒞) (ClassifierOps.idProdTruth 𝒞)
    rwa [ClassifierOps.prod_lift_χ_truthProdId_idProdTruth, Category.id_comp,
      Category.id_comp] at hspec

@[simp, grind =]
theorem toLawvereTierney_hom (cl : MonoClosureOperator E) (𝒞 : Subobject.Classifier E) :
    (cl.toLawvereTierney 𝒞).hom = 𝒞.χ (cl.clHom 𝒞.truth) := rfl

/-- Characteristic morphism of `cl.clHom d` equals `𝒞.χ d ≫ (cl.toLawvereTierney 𝒞).hom`. -/
theorem χ_clHom_eq_comp (cl : MonoClosureOperator E) (𝒞 : Subobject.Classifier E)
    {D X : E} (d : D ⟶ X) [Mono d] :
    𝒞.χ (cl.clHom d) = 𝒞.χ d ≫ (cl.toLawvereTierney 𝒞).hom :=
  cl.χ_clHom_eq_comp_χ_clHom_truth 𝒞 d

/-- **Topology-to-closure-to-topology inverse**: `(ofLawvereTierney 𝒞 j).toLawvereTierney 𝒞 = j`. -/
@[simp, grind =]
theorem toLawvereTierney_ofLawvereTierney (𝒞 : Subobject.Classifier E)
    (j : Subobject.LawvereTierneyModality 𝒞) :
    (ofLawvereTierney 𝒞 j).toLawvereTierney 𝒞 = j :=
  Subobject.LawvereTierneyModality.ext <| by
    rw [toLawvereTierney_hom, χ_ofLawvereTierney_clHom, ClassifierOps.χ_truth, Category.id_comp]

/-- **Closure-to-topology-to-closure inverse**: `ofLawvereTierney 𝒞 (cl.toLawvereTierney 𝒞)` is
`MonoClosureOperator.Equiv` to `cl`. -/
theorem equiv_ofLawvereTierney_toLawvereTierney (cl : MonoClosureOperator E)
    (𝒞 : Subobject.Classifier E) :
    Equiv (ofLawvereTierney 𝒞 (cl.toLawvereTierney 𝒞)) cl :=
  fun _ _ d _ ↦ (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mp <| by
    rw [χ_ofLawvereTierney_clHom, cl.χ_clHom_eq_comp 𝒞 d]

/-- Two `MonoClosureOperator`s are `Equiv` iff they induce the same Lawvere–Tierney modality. -/
theorem equiv_iff_toLawvereTierney_eq (𝒞 : Subobject.Classifier E)
    {c₁ c₂ : MonoClosureOperator E} :
    Equiv c₁ c₂ ↔ c₁.toLawvereTierney 𝒞 = c₂.toLawvereTierney 𝒞 := by
  refine ⟨fun h ↦ Subobject.LawvereTierneyModality.ext <|
    (ClassifierOps.χ_eq_χ_iff_monoEquiv 𝒞 _ _).mpr (h 𝒞.truth), fun h ↦ ?_⟩
  have h₁ := c₁.equiv_ofLawvereTierney_toLawvereTierney 𝒞
  rw [h] at h₁
  exact h₁.symm.trans (c₂.equiv_ofLawvereTierney_toLawvereTierney 𝒞)

/-- Compatibility of `ofLawvereTierney 𝒞` with
`LawvereTierneyModality.orderIsoUniversalClosure 𝒞`. -/
@[simp, grind =]
theorem toUniversalSubobjectClosure_ofLawvereTierney (𝒞 : Subobject.Classifier E)
    (j : Subobject.LawvereTierneyModality 𝒞) :
    (ofLawvereTierney 𝒞 j).toUniversalSubobjectClosure =
      Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞 j := by
  refine Subobject.UniversalSubobjectClosure.ext fun X P ↦ ?_
  induction P using Subobject.ind with | _ d =>
  rw [toUniversalSubobjectClosure_cl_mk,
    Subobject.LawvereTierneyModality.orderIsoUniversalClosure_apply,
    Subobject.LawvereTierneyModality.toUniversalClosure_cl_apply,
    ← 𝒞.predEquiv_χ d, Subobject.LawvereTierneyModality.eval_predEquiv,
    ← χ_ofLawvereTierney_clHom, 𝒞.predEquiv_χ]

/-- Compatibility of `toLawvereTierney 𝒞` with
`(LawvereTierneyModality.orderIsoUniversalClosure 𝒞).symm`. -/
theorem toLawvereTierney_eq_orderIsoUniversalClosure_symm (cl : MonoClosureOperator E)
    (𝒞 : Subobject.Classifier E) :
    cl.toLawvereTierney 𝒞 =
      (Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞).symm
        cl.toUniversalSubobjectClosure := by
  apply (Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞).injective
  rw [OrderIso.apply_symm_apply, ← toUniversalSubobjectClosure_ofLawvereTierney]
  exact equiv_iff_toUniversalSubobjectClosure_eq.mp (cl.equiv_ofLawvereTierney_toLawvereTierney 𝒞)

@[simp, grind =]
theorem toLawvereTierney_ofUniversalSubobjectClosure (𝒞 : Subobject.Classifier E)
    (u : Subobject.UniversalSubobjectClosure E) :
    (ofUniversalSubobjectClosure u).toLawvereTierney 𝒞 =
      (Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞).symm u := by
  rw [toLawvereTierney_eq_orderIsoUniversalClosure_symm,
    toUniversalSubobjectClosure_ofUniversalSubobjectClosure]

end LawvereTierneyCorrespondence
end MonoClosureOperator

/-! ### 3. Lifting to `MonoOver` and `UniversalSubobjectClosure` (`Section 3`) -/

namespace ModalityOps
section WithoutInclusions
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E] {𝒞 : Subobject.Classifier E}

/-- **Section 3 (`\label{without-inclusions}`)**: in any category `E` with finite limits and a
subobject classifier `𝒞` (without canonical inclusions), a Lawvere–Tierney topology `j` acts
directly on `MonoOver D` by `d ↦ σ(χ_d ≫ j) = (χ_d ≫ j)⁻¹(⊤)`. -/
noncomputable def clMonoOver (j : Subobject.LawvereTierneyModality 𝒞) {D : E} (d : MonoOver D) :
    MonoOver D :=
  ClassifierOps.sigmaMonoOver 𝒞 (𝒞.χ d.arrow ≫ j.hom)

theorem clMonoOver_def (j : Subobject.LawvereTierneyModality 𝒞) {D : E} (d : MonoOver D) :
    clMonoOver j d = ClassifierOps.sigmaMonoOver 𝒞 (𝒞.χ d.arrow ≫ j.hom) := rfl

/-- Passing from `clMonoOver j d` to `Subobject D` agrees with `j.eval D` on
`Subobject.mk d.arrow`. -/
@[simp, grind =]
theorem subobject_mk_clMonoOver_arrow (j : Subobject.LawvereTierneyModality 𝒞) {D : E}
    (d : MonoOver D) : Subobject.mk (clMonoOver j d).arrow = j.eval D (Subobject.mk d.arrow) := by
  have hsymm : (𝒞.predEquiv D).symm (Subobject.mk d.arrow) = 𝒞.χ d.arrow :=
    (𝒞.predEquiv D).injective (by simp)
  rw [clMonoOver_def, ClassifierOps.subobject_mk_sigmaMonoOver_arrow,
    Subobject.LawvereTierneyModality.eval_def, hsymm]

/-- `clMonoOver j` respects equivalence `≡` of monomorphisms: `c ≡ d → c̄ ≡ d̄`. -/
theorem clMonoOver_congr {j : Subobject.LawvereTierneyModality 𝒞} {D : E} {c d : MonoOver D}
    (h : MonoOverOps.Equiv c d) : MonoOverOps.Equiv (clMonoOver j c) (clMonoOver j d) := by
  rw [MonoOverOps.equiv_iff_subobject_eq] at h ⊢
  rw [subobject_mk_clMonoOver_arrow, subobject_mk_clMonoOver_arrow, h]

/-- **Lifted `C1`**: `d ⊆ clMonoOver j d` in `MonoOver D`. -/
theorem contained_clMonoOver (j : Subobject.LawvereTierneyModality 𝒞) {D : E} (d : MonoOver D) :
    MonoOverOps.Contained d (clMonoOver j d) := by
  rw [MonoOverOps.contained_iff_subobject_le, subobject_mk_clMonoOver_arrow]
  exact j.le_eval D (Subobject.mk d.arrow)

/-- **Lifted `C2` (`d̄ ≡ d̿`)**: `clMonoOver j (clMonoOver j d)` is equivalent (`≡`) to
`clMonoOver j d`. -/
theorem clMonoOver_idem_equiv (j : Subobject.LawvereTierneyModality 𝒞) {D : E} (d : MonoOver D) :
    MonoOverOps.Equiv (clMonoOver j (clMonoOver j d)) (clMonoOver j d) := by
  rw [MonoOverOps.equiv_iff_subobject_eq, subobject_mk_clMonoOver_arrow,
    subobject_mk_clMonoOver_arrow, j.eval_idem]

/-- **Lifted `C3`**: `c ⊆ d → clMonoOver j c ⊆ clMonoOver j d`. -/
theorem clMonoOver_mono (j : Subobject.LawvereTierneyModality 𝒞) {D : E} {c d : MonoOver D}
    (h : MonoOverOps.Contained c d) :
    MonoOverOps.Contained (clMonoOver j c) (clMonoOver j d) := by
  rw [MonoOverOps.contained_iff_subobject_le] at h ⊢
  rw [subobject_mk_clMonoOver_arrow, subobject_mk_clMonoOver_arrow]
  exact j.monotone_eval D h

/-- **Lifted `C4` (`\ovl{c ∩ d} ≡ \ovl{c} ∩ \ovl{d}`)**: `clMonoOver` preserves `MonoOver.inf` up
to equivalence `≡`. -/
theorem clMonoOver_inf_equiv (j : Subobject.LawvereTierneyModality 𝒞) {D : E}
    (c d : MonoOver D) :
    MonoOverOps.Equiv (clMonoOver j ((MonoOver.inf.obj c).obj d))
      ((MonoOver.inf.obj (clMonoOver j c)).obj (clMonoOver j d)) := by
  rw [MonoOverOps.equiv_iff_subobject_eq, subobject_mk_clMonoOver_arrow]
  have hinf : ∀ x y : MonoOver D,
      Subobject.mk ((MonoOver.inf.obj x).obj y).arrow =
        Subobject.mk x.arrow ⊓ Subobject.mk y.arrow := fun x y ↦ by
    change Subobject.mk (pullback.snd y.arrow x.arrow ≫ x.arrow) = _
    rw [← Subobject.map_mk (pullback.snd y.arrow x.arrow) x.arrow,
      (Subobject.pullback_obj_mk (IsPullback.of_hasPullback y.arrow x.arrow)).symm]
    exact (Subobject.inf_eq_map_pullback' x (Subobject.mk y.arrow)).symm
  rw [hinf, hinf, subobject_mk_clMonoOver_arrow, subobject_mk_clMonoOver_arrow, j.eval_inf]

/-- **Lifted `C5` (`\ovl{f⁻¹(d)} ≡ f⁻¹(\ovl{d})`)**: `clMonoOver` commutes with
`MonoOver.pullback f` up to equivalence `≡`. -/
theorem clMonoOver_pullback_equiv (j : Subobject.LawvereTierneyModality 𝒞) {B D : E} (f : B ⟶ D)
    (d : MonoOver D) :
    MonoOverOps.Equiv (clMonoOver j ((MonoOver.pullback f).obj d))
      ((MonoOver.pullback f).obj (clMonoOver j d)) := by
  rw [MonoOverOps.equiv_iff_subobject_eq, subobject_mk_clMonoOver_arrow]
  have hpb : ∀ x : MonoOver D,
      Subobject.mk ((MonoOver.pullback f).obj x).arrow =
        (Subobject.pullback f).obj (Subobject.mk x.arrow) := fun x ↦
    (Subobject.pullback_obj_mk (IsPullback.of_hasPullback x.arrow f)).symm
  rw [hpb, hpb, subobject_mk_clMonoOver_arrow, j.pullback_eval]

end WithoutInclusions
end ModalityOps

namespace UniversalClosureOps
section DenseClosedWithoutInclusions
variable {E : Type u} [Category.{v} E] [HasFiniteLimits E]

/-- **Section 3 (dense monomorphism without inclusions)**: a monomorphism `a : A ⟶ B` is *dense*
with respect to `c : UniversalSubobjectClosure E` if `c.cl B (Subobject.mk a) = ⊤` (`ā ≡ id_B`). -/
def IsDenseMono (c : Subobject.UniversalSubobjectClosure E) {A B : E} (a : A ⟶ B)
    [Mono a] : Prop :=
  c.cl B (Subobject.mk a) = ⊤

theorem isDenseMono_def (c : Subobject.UniversalSubobjectClosure E) {A B : E} (a : A ⟶ B)
    [Mono a] : IsDenseMono c a ↔ c.cl B (Subobject.mk a) = ⊤ := Iff.rfl

/-- Equivalent characterization `IsDenseMono c a ↔ MonoOverOps.Equiv (MonoOver.mk
(c.cl B (Subobject.mk a)).arrow) (MonoOver.mk (𝟙 B))`. -/
theorem isDenseMono_iff_equiv_id (c : Subobject.UniversalSubobjectClosure E) {A B : E}
    (a : A ⟶ B) [Mono a] :
    IsDenseMono c a ↔
      MonoOverOps.Equiv (MonoOver.mk (c.cl B (Subobject.mk a)).arrow) (MonoOver.mk (𝟙 B)) := by
  rw [isDenseMono_def, MonoOverOps.equiv_iff_subobject_eq]
  change c.cl B (Subobject.mk a) = ⊤ ↔
    Subobject.mk (c.cl B (Subobject.mk a)).arrow = Subobject.mk (𝟙 B)
  rw [Subobject.mk_arrow, ← Subobject.top_eq_id]

/-- **Section 3 (closed monomorphism without inclusions)**: a monomorphism `d : D ⟶ X` is *closed*
with respect to `c : UniversalSubobjectClosure E` if `c.cl X (Subobject.mk d) = Subobject.mk d`
(`d̄ ≡ d`). -/
def IsClosedMono (c : Subobject.UniversalSubobjectClosure E) {D X : E} (d : D ⟶ X)
    [Mono d] : Prop :=
  c.cl X (Subobject.mk d) = Subobject.mk d

theorem isClosedMono_def (c : Subobject.UniversalSubobjectClosure E) {D X : E} (d : D ⟶ X)
    [Mono d] : IsClosedMono c d ↔ c.cl X (Subobject.mk d) = Subobject.mk d := Iff.rfl

/-- **Lifted Theorem 2.4.1 (Section 3, `a ≡ id_B` = `IsIso a`)**: in any category with finite
limits, a monomorphism `a : A ⟶ B` that is both dense and closed is an isomorphism. -/
theorem isIso_of_isDenseMono_of_isClosedMono (c : Subobject.UniversalSubobjectClosure E) {A B : E}
    (a : A ⟶ B) [Mono a] (hd : IsDenseMono c a) (hc : IsClosedMono c a) : IsIso a :=
  (Subobject.isIso_iff_mk_eq_top a).mpr (hc.symm.trans hd)

/-- **Lifted Theorem 2.4.2 (Section 3, dense–closed factorization without inclusions)**: every
monomorphism `d : D ⟶ X` factors as `d = m ≫ d̄` where `m` is `c`-dense and `d̄` is `c`-closed. -/
theorem exists_dense_closed_factorization (c : Subobject.UniversalSubobjectClosure E) {D X : E}
    (d : D ⟶ X) [Mono d] :
    ∃ (clD : E) (m : D ⟶ clD) (dBar : clD ⟶ X) (_ : Mono m) (_ : Mono dBar),
      m ≫ dBar = d ∧ IsDenseMono c m ∧ IsClosedMono c dBar := by
  let Pbar : Subobject X := c.cl X (Subobject.mk d)
  have hle : Subobject.mk d ≤ Pbar := (c.cl X).le_closure (Subobject.mk d)
  let m : (Subobject.mk d : E) ⟶ (Pbar : E) := Subobject.ofLE (Subobject.mk d) Pbar hle
  let eD : D ≅ (Subobject.mk d : E) := (Subobject.underlyingIso d).symm
  let m' : D ⟶ (Pbar : E) := eD.hom ≫ m
  have hm_comp : m' ≫ Pbar.arrow = d := by
    dsimp [m', m, eD]
    rw [assoc, Subobject.ofLE_arrow, Iso.inv_comp_eq]
    exact (Subobject.underlyingIso_hom_comp_eq_mk d).symm
  let hm : Mono m' := MonoOverOps.mono_mediating m' hm_comp
  refine ⟨(Pbar : E), m', Pbar.arrow, hm, inferInstance, hm_comp, ?_, ?_⟩
  · rw [isDenseMono_def]
    have hpb : IsPullback m' (𝟙 D) Pbar.arrow d :=
      { w := by rw [id_comp, hm_comp]
        isLimit' := ⟨PullbackCone.IsLimit.mk _
          (fun s ↦ s.snd)
          (fun s ↦ (cancel_mono Pbar.arrow).mp <| by rw [assoc, hm_comp, s.condition])
          (fun _ ↦ comp_id _)
          (fun _ _ _ h₂ ↦ by simpa using h₂)⟩ }
    have hmk : Subobject.mk m' = (Subobject.pullback Pbar.arrow).obj (Subobject.mk d) :=
      (Subobject.pullback_obj_mk hpb.flip).symm
    rw [hmk, ← c.pullback_cl Pbar.arrow (Subobject.mk d)]
    change (Subobject.pullback Pbar.arrow).obj Pbar = ⊤
    have hself : IsPullback (𝟙 (Pbar : E)) (𝟙 (Pbar : E)) Pbar.arrow Pbar.arrow :=
      { w := rfl
        isLimit' := ⟨PullbackCone.IsLimit.mk _
          (fun s ↦ s.fst)
          (fun _ ↦ comp_id _)
          (fun s ↦ (cancel_mono Pbar.arrow).mp (by simpa using s.condition))
          (fun _ _ h₁ _ ↦ by simpa using h₁)⟩ }
    have htop : (Subobject.pullback Pbar.arrow).obj (Subobject.mk Pbar.arrow) = ⊤ := by
      rw [Subobject.pullback_obj_mk hself, Subobject.top_eq_id]
    rwa [Subobject.mk_arrow] at htop
  · rw [isClosedMono_def, Subobject.mk_arrow]
    exact (c.cl X).idempotent (Subobject.mk d)

end DenseClosedWithoutInclusions
end UniversalClosureOps

/-! ### 4. Non-Boolean Instantiation on the Sierpiński Presheaf Elementary Topos -/

section SierpinskiSanity

/-- The double-negation `MonoClosureOperator` on the Sierpiński presheaf elementary topos
`(Fin 2)ᵒᵖ ⥤ Type 0`, induced by `doubleNeg (Presheaf.classifier (Fin 2))`. -/
noncomputable def sierpinskiDoubleNegClosure : MonoClosureOperator ((Fin 2)ᵒᵖ ⥤ Type 0) :=
  MonoClosureOperator.ofLawvereTierney (Presheaf.classifier (Fin 2))
    (Subobject.LawvereTierneyModality.doubleNeg (Presheaf.classifier (Fin 2)))

theorem sierpinskiDoubleNegClosure_def :
    sierpinskiDoubleNegClosure =
      MonoClosureOperator.ofLawvereTierney (Presheaf.classifier (Fin 2))
        (Subobject.LawvereTierneyModality.doubleNeg (Presheaf.classifier (Fin 2))) := rfl

private lemma sierpinski_subobjectCompl_mid :
    (Presheaf.classifier (Fin 2)).subobjectCompl (subobjectTerminalSierpinskiOrderIsoFin3.symm 1) =
      ⊥ := by
  let e := subobjectTerminalSierpinskiOrderIsoFin3
  refine le_bot_iff.mp ((e.map_rel_iff.symm.trans (by rw [map_bot, le_bot_iff])).mpr ?_)
  by_contra hne
  have hle : e.symm 1 ≤ (Presheaf.classifier (Fin 2)).subobjectCompl (e.symm 1) :=
    e.symm_apply_le.mpr (Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hne))
  have hbot : e.symm 1 = ⊥ := by
    simpa only [inf_idem] using
      ((Presheaf.classifier (Fin 2)).le_subobjectCompl_iff (e.symm 1) (e.symm 1)).mp hle
  have h10 : (1 : Fin 3) = ⊥ := by simpa only [e.apply_symm_apply, map_bot] using congrArg e hbot
  exact absurd h10 (by decide)

/-- Unlike `Type u` (where `doubleNeg = ⊥`), in `(Fin 2)ᵒᵖ ⥤ Type 0` we have `⊥ < doubleNeg`. -/
theorem bot_lt_doubleNeg_sierpinski :
    (⊥ : Subobject.LawvereTierneyModality (Presheaf.classifier (Fin 2))) <
      Subobject.LawvereTierneyModality.doubleNeg (Presheaf.classifier (Fin 2)) := by
  refine lt_of_le_of_ne bot_le fun h ↦ ?_
  let 𝒞₀ := Presheaf.classifier (Fin 2); let e := subobjectTerminalSierpinskiOrderIsoFin3
  have hcl := congrArg (fun j ↦ (Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞₀ j).cl
    (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) (e.symm 1)) h
  rw [map_bot, Subobject.UniversalSubobjectClosure.bot_cl_apply,
    Subobject.LawvereTierneyModality.orderIsoUniversalClosure_doubleNeg_cl_apply,
    sierpinski_subobjectCompl_mid, Subobject.LawvereTierneyModality.subobjectCompl_bot] at hcl
  have h12 : (1 : Fin 3) = ⊤ := by simpa only [e.apply_symm_apply, map_top] using congrArg e hcl
  exact absurd h12 (by decide)

/-- In `(Fin 2)ᵒᵖ ⥤ Type 0`, `doubleNeg < ⊤`, witnessing `⊥ < doubleNeg < ⊤`. -/
theorem doubleNeg_lt_top_sierpinski :
    Subobject.LawvereTierneyModality.doubleNeg (Presheaf.classifier (Fin 2)) <
      (⊤ : Subobject.LawvereTierneyModality (Presheaf.classifier (Fin 2))) := by
  refine lt_of_le_of_ne le_top fun h ↦ ?_
  let 𝒞₀ := Presheaf.classifier (Fin 2); let e := subobjectTerminalSierpinskiOrderIsoFin3
  have hcl := congrArg (fun j ↦ (Subobject.LawvereTierneyModality.orderIsoUniversalClosure 𝒞₀ j).cl
    (⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) ⊥) h
  rw [map_top, Subobject.UniversalSubobjectClosure.top_cl_apply,
    Subobject.LawvereTierneyModality.orderIsoUniversalClosure_doubleNeg_cl_apply,
    Subobject.LawvereTierneyModality.subobjectCompl_bot,
    Subobject.LawvereTierneyModality.subobjectCompl_top] at hcl
  have h02 : (⊥ : Fin 3) = ⊤ := by simpa only [map_bot, map_top] using congrArg e hcl
  exact absurd h02 (by decide)

/-- Nontriviality witness for `Subobject.LawvereTierneyModality (Presheaf.classifier (Fin 2))`. -/
theorem nontrivial_lawvereTierneyModality_sierpinski :
    Nontrivial (Subobject.LawvereTierneyModality (Presheaf.classifier (Fin 2))) :=
  ⟨⟨⊥, ⊤, (bot_lt_doubleNeg_sierpinski.trans doubleNeg_lt_top_sierpinski).ne⟩⟩

/-- **Hypothesis-sharpness witness on `(Fin 2)ᵒᵖ ⥤ Type 0`**: there exist monomorphisms into
`⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)` separating `IsDenseMono`, `IsClosedMono`, and `IsIso`. -/
theorem exists_dense_not_closed_and_closed_not_dense_sierpinski :
    (∃ (A : (Fin 2)ᵒᵖ ⥤ Type 0) (a : A ⟶ ⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) (_ : Mono a),
      sierpinskiDoubleNegClosure.IsDenseMono a ∧
        ¬ sierpinskiDoubleNegClosure.IsClosedMono a ∧ ¬ IsIso a) ∧
    (∃ (B : (Fin 2)ᵒᵖ ⥤ Type 0) (b : B ⟶ ⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)) (_ : Mono b),
      sierpinskiDoubleNegClosure.IsClosedMono b ∧
        ¬ sierpinskiDoubleNegClosure.IsDenseMono b ∧ ¬ IsIso b) := by
  let T : (Fin 2)ᵒᵖ ⥤ Type 0 := ⊤_ ((Fin 2)ᵒᵖ ⥤ Type 0)
  let e := subobjectTerminalSierpinskiOrderIsoFin3
  let M : Subobject T := e.symm 1; let Z : Subobject T := ⊥
  have hM_not_iso : ¬ IsIso M.arrow := fun _ ↦ absurd (show (1 : Fin 3) = ⊤ by
    simpa only [M, e.apply_symm_apply, map_top] using
      congrArg e ((Subobject.isIso_arrow_iff_eq_top M).mp inferInstance)) (by decide)
  have hZ_not_iso : ¬ IsIso Z.arrow := fun _ ↦ absurd (show (⊥ : Fin 3) = ⊤ by
    simpa only [Z, map_bot, map_top] using
      congrArg e ((Subobject.isIso_arrow_iff_eq_top Z).mp inferInstance)) (by decide)
  have hM_dense : sierpinskiDoubleNegClosure.IsDenseMono M.arrow := by
    rw [MonoClosureOperator.isDenseMono_iff_subobject_cl_eq_top, Subobject.mk_arrow,
      sierpinskiDoubleNegClosure_def,
      MonoClosureOperator.toUniversalSubobjectClosure_ofLawvereTierney,
      Subobject.LawvereTierneyModality.orderIsoUniversalClosure_doubleNeg_cl_apply,
      sierpinski_subobjectCompl_mid, Subobject.LawvereTierneyModality.subobjectCompl_bot]
  have hZ_closed : sierpinskiDoubleNegClosure.IsClosedMono Z.arrow := by
    rw [MonoClosureOperator.isClosedMono_iff_subobject_cl_eq_self, Subobject.mk_arrow,
      sierpinskiDoubleNegClosure_def,
      MonoClosureOperator.toUniversalSubobjectClosure_ofLawvereTierney,
      Subobject.LawvereTierneyModality.orderIsoUniversalClosure_doubleNeg_cl_apply,
      Subobject.LawvereTierneyModality.subobjectCompl_bot,
      Subobject.LawvereTierneyModality.subobjectCompl_top]
  exact ⟨⟨M, M.arrow, inferInstance, hM_dense,
      fun hc ↦ hM_not_iso (sierpinskiDoubleNegClosure.isIso_of_isDenseMono_of_isClosedMono
        hM_dense hc), hM_not_iso⟩,
    ⟨Z, Z.arrow, inferInstance, hZ_closed,
      fun hd ↦ hZ_not_iso (sierpinskiDoubleNegClosure.isIso_of_isDenseMono_of_isClosedMono
        hd hZ_closed), hZ_not_iso⟩⟩

end SierpinskiSanity

end Papers.arxiv_2107_11301
