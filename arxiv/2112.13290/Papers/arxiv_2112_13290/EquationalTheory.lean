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

public import Papers.arxiv_2112_13290.SupTensor

/-!
# Equational Theory of Completely Distributive `V`-Categories

Formalization of Sections 3.1–3.2 (through Remark 3.10) of Adriana Balan and Alexander Kurz,
*"An equational approach to enriched distributivity"* (`arXiv:2112.13290v1`), including the free
`V`-CD category `D U (d A)`, Lemma 3.5, Assumptions (1)–(2) and Remark 3.6, the main equational
theorem (Theorem 3.7 and Eqs. (13)–(17)), Remark 3.8, Corollary 3.9, and Remark 3.10.

## Main declarations

* `Papers.arxiv_2112_13290.FreeVCD`, `Papers.arxiv_2112_13290.freeVCDLift`,
  `Papers.arxiv_2112_13290.freeVCDLift_unique`: free `V`-CD category `D U (d A)` (`L848–850`).
* `Papers.arxiv_2112_13290.tensor_rightMulResiduation_le_cotensor`,
  `Papers.arxiv_2112_13290.iInf_rightMulResiduation_tensor_le_iInf_cotensor`: Lemma 3.5 (`L856`).
* `Papers.arxiv_2112_13290.bot_rightMulResiduation_empty_join_iff_subsingleton`,
  `Papers.arxiv_2112_13290.rightMulResiduation_bot_eq_bot_iff_no_zero_divisors`, and
  `boolQuantale_assumptions`, `lawvereQuantale_assumptions`, `heyting3_assumptions`,
  `sugihara3_assumptions`, `lukasiewicz3_assumptions`: Remark 3.6(1)–(2) (`L900–929`).
* `Papers.arxiv_2112_13290.equationalCD_of_quantaleModule`,
  `Papers.arxiv_2112_13290.equationalCD_of_isCompletelyDistributive`: Theorem 3.7 (`thm:main`,
  Eq. `(13)` and intermediate Eqs. `(14)`–`(17)`).
* `Papers.arxiv_2112_13290.completeDistrib_choice_of_equationalCD`,
  `Papers.arxiv_2112_13290.isVCD_retract_of_downset`,
  `Papers.arxiv_2112_13290.downsetInclDiscrete_isVCDHom`: Remark 3.8(1)–(2) (`L1117–1156`).
* `Papers.arxiv_2112_13290.equationalCD_iff_completelyDistrib_and_cotensor_iSup`: Corollary 3.9.
* `Papers.arxiv_2112_13290.subsingleton_of_rightMulResiduation_mul`: Remark 3.10 (`L1198–1216`).

## Source correspondence

* `main.tex` (`arXiv:2112.13290v1`), Sections 3.1–3.2
  (`L843–1216`).
-/

public section

namespace Papers.arxiv_2112_13290

universe v u u₁ u₂ u₃

open CategoryTheory Opposite
open CategoryTheory.QuantaleEnriched
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale

section FreeVCDCategory

/-- Functoriality of `downsetMap` preserves `V`-enriched adjunctions: `L ⊣ R → D L ⊣ D R`. -/
theorem downsetMap_isEnrichedAdjunction {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    {L : EnrichedFunctor V A B} {R : EnrichedFunctor V B A}
    (hadj : IsEnrichedAdjunction L R) :
    IsEnrichedAdjunction (downsetMap L) (downsetMap R) := by
  have h := (isEnrichedAdjunction_iff V L R).mp hadj
  rw [isEnrichedAdjunction_iff]
  intro φ ψ
  have hDR : ∀ a : A, ((downsetMap R).obj ψ).obj (op a) = ψ.obj (op (L.obj a)) := fun a ↦ by
    rw [downsetMap_obj_obj]
    apply le_antisymm
    · refine iSup_le fun b ↦ ?_
      rw [← h a b]
      exact downset_map_le ψ (L.obj a) b
    · refine le_iSup_of_le (L.obj a) ?_
      calc
        ψ.obj (op (L.obj a)) = 1 * ψ.obj (op (L.obj a)) := (one_mul _).symm
        _ ≤ (a ⟶[V] R.obj (L.obj a)) * ψ.obj (op (L.obj a)) :=
            mul_le_mul_left ((one_le_eHom_self V (L.obj a)).trans_eq (h a (L.obj a))) _
  rw [downset_hom_eq_iInf, downset_hom_eq_iInf]
  simp_rw [hDR]
  conv_lhs => simp only [downsetMap_obj_obj, unop_op, iSup_rightMulResiduation]
  rw [iInf_comm]
  calc
    (⨅ a : A, ⨅ b : B, ((b ⟶[V] L.obj a) * φ.obj (op a)) ⇨ᵣ ψ.obj (op b))
        = ⨅ a : A, φ.obj (op a) ⇨ᵣ ⨅ b : B, (b ⟶[V] L.obj a) ⇨ᵣ ψ.obj (op b) := by
          refine iInf_congr fun a ↦ ?_
          rw [rightMulResiduation_iInf]
          exact iInf_congr fun b ↦ (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ ψ.obj (op (L.obj a)) := by
        refine iInf_congr fun a ↦ congrArg (φ.obj (op a) ⇨ᵣ ·) ?_
        have hY := yonedaV_hom_eq V (L.obj a) ψ
        rw [downset_hom_eq_iInf] at hY
        simpa only [yonedaV_obj_obj] using hY

/-- **Section 3.1 (`L848–850`)**: the free completely distributive `V`-category `D U (d A)` over
a type `A`. -/
abbrev FreeVCD (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V] (A : Type u) :
    Type (max v u) :=
  Downset V (Upset V (DiscreteV A))

/-- `FreeVCD V A` is always `V`-completely distributive. -/
theorem isCompletelyDistributive_freeVCD (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (A : Type u) :
    IsCompletelyDistributive V (FreeVCD V A) :=
  isCompletelyDistributive_downset V (Upset V (DiscreteV A))

/-- Universal embedding `A → D U (d A)` sending `a` to `y_{U(d A)} (y'_{d A} a)` (`L848`). -/
noncomputable def freeVCDUnit (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) (a : A) : FreeVCD V A :=
  (yonedaV V (Upset V (DiscreteV A))).obj ((coYonedaV V (DiscreteV A)).obj ⟨a⟩)

private noncomputable def upsetDiscreteLim {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (f : A → B) :
    EnrichedFunctor V (Upset V (DiscreteV A)) B :=
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  enrichedFunctorMk
    (fun ψ ↦ ⨅ a : A, cotensorV V B (ψ.unop.obj ⟨a⟩) (f a))
    fun ψ₁ ψ₂ ↦ by
      have heq := completeLattice_eHom_sInf_eq_iInf (V := V) (A := B) (fun _ _ ↦ Iff.rfl)
        (fun w x ↦ ⟨tensorV V B w x, isEnrichedTensor_tensorV B w x⟩)
        (Set.range fun a : A ↦ cotensorV V B (ψ₂.unop.obj ⟨a⟩) (f a))
        (⨅ a : A, cotensorV V B (ψ₁.unop.obj ⟨a⟩) (f a))
      rw [show (⨅ a : A, cotensorV V B (ψ₂.unop.obj ⟨a⟩) (f a)) =
          sInf (Set.range fun a : A ↦ cotensorV V B (ψ₂.unop.obj ⟨a⟩) (f a)) from sInf_range.symm,
        heq]
      refine le_iInf₂ ?_
      rintro _ ⟨a, rfl⟩
      rw [hom_cotensorV_eq, upset_hom_eq_iInf]
      have hψ : (⨅ x : DiscreteV A, ψ₂.unop.obj x ⇨ᵣ ψ₁.unop.obj x) ≤
          ψ₂.unop.obj ⟨a⟩ ⇨ᵣ ψ₁.unop.obj ⟨a⟩ :=
        iInf_le (fun x : DiscreteV A ↦ ψ₂.unop.obj x ⇨ᵣ ψ₁.unop.obj x) ⟨a⟩
      have h1 : ψ₁.unop.obj ⟨a⟩ ≤ ((⨅ x : A, cotensorV V B (ψ₁.unop.obj ⟨x⟩) (f x)) ⟶[V]
          f a) := by
        rw [← one_le_rightMulResiduation_iff, ← hom_cotensorV_eq]
        change (⨅ x : A, cotensorV V B (ψ₁.unop.obj ⟨x⟩) (f x)) ≤
          cotensorV V B (ψ₁.unop.obj ⟨a⟩) (f a)
        exact iInf_le _ a
      exact hψ.trans (rightMulResiduation_mono_right _ h1)

private lemma upsetDiscreteLim_obj {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (f : A → B) (ψ : Upset V (DiscreteV A)) :
    let _ := completeLatticeOfEnrichedCocomplete V B hB
    (upsetDiscreteLim hB f).obj ψ = ⨅ a : A, cotensorV V B (ψ.unop.obj ⟨a⟩) (f a) := by
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  rw [upsetDiscreteLim, enrichedFunctorMk_obj]

private lemma upsetDiscreteLim_isWeightedLimit {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (f : A → B) (ψ : Upset V (DiscreteV A)) :
    IsWeightedLimit ψ.unop (discreteToFunctor (V := V) f) ((upsetDiscreteLim hB f).obj ψ) := by
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  rw [isWeightedLimit_iff]
  intro b
  rw [upsetDiscreteLim_obj]
  have heq := completeLattice_eHom_sInf_eq_iInf (V := V) (A := B) (fun _ _ ↦ Iff.rfl)
    (fun w x ↦ ⟨tensorV V B w x, isEnrichedTensor_tensorV B w x⟩)
    (Set.range fun a : A ↦ cotensorV V B (ψ.unop.obj ⟨a⟩) (f a)) b
  rw [iInf, heq]
  apply le_antisymm
  · refine le_iInf fun x ↦ ?_
    rw [discreteToFunctor_obj, ← hom_cotensorV_eq]
    exact iInf₂_le (cotensorV V B (ψ.unop.obj ⟨x.of⟩) (f x.of)) ⟨x.of, rfl⟩
  · refine le_iInf₂ ?_
    rintro _ ⟨a, rfl⟩
    rw [hom_cotensorV_eq]
    simp_rw [discreteToFunctor_obj]
    exact iInf_le (fun x : DiscreteV A ↦ ψ.unop.obj x ⇨ᵣ (b ⟶[V] f x.of)) ⟨a⟩

private lemma upsetDiscreteLim_coYonedaV {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (f : A → B) (a : A) :
    (upsetDiscreteLim hB f).obj ((coYonedaV V (DiscreteV A)).obj ⟨a⟩) = f a := by
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  refine (skeletal_forgetEnrichment_iff B).mp hB _ _ ?_ ?_
  · have h1 : 1 ≤ (cotensorV V B 1 (f a) ⟶[V] f a) := by
      have h0 : 1 ≤ (cotensorV V B 1 (f a) ⟶[V] cotensorV V B 1 (f a)) :=
        one_le_eHom_self V _
      rw [hom_cotensorV_eq, Quantale.one_rightMulResiduation] at h0
      exact h0
    have hle : 1 ≤ ((upsetDiscreteLim hB f).obj ((coYonedaV V (DiscreteV A)).obj ⟨a⟩) ⟶[V]
        cotensorV V B 1 (f a)) := by
      change (upsetDiscreteLim hB f).obj ((coYonedaV V (DiscreteV A)).obj ⟨a⟩) ≤
        cotensorV V B 1 (f a)
      rw [upsetDiscreteLim_obj]
      have hk := iInf_le (fun a' : A ↦
        cotensorV V B (((coYonedaV V (DiscreteV A)).obj ⟨a⟩).unop.obj ⟨a'⟩) (f a')) a
      simpa only [coYonedaV_obj_unop_obj, discreteV_hom_self] using hk
    exact hle.trans ((mul_one _).symm.trans_le
      ((mul_le_mul_right h1 _).trans (eHom_mul_eHom_le V _ _ _)))
  · have hlim := (isWeightedLimit_iff _ _ _).mp
      (upsetDiscreteLim_isWeightedLimit hB f ((coYonedaV V (DiscreteV A)).obj ⟨a⟩)) (f a)
    change 1 ≤ (f a ⟶[V] (upsetDiscreteLim hB f).obj ((coYonedaV V (DiscreteV A)).obj ⟨a⟩))
    rw [hlim, le_iInf_iff]
    intro x
    simp only [coYonedaV_obj_unop_obj, discreteToFunctor_obj]
    by_cases hax : a = x.of
    · have hx : (⟨a⟩ : DiscreteV A) = x := DiscreteV.ext hax
      rw [hx, discreteV_hom_self, Quantale.one_rightMulResiduation, hax]
      exact one_le_eHom_self V (f x.of)
    · have hne : (⟨a⟩ : DiscreteV A) ≠ x := fun h ↦ hax (congrArg DiscreteV.of h)
      rw [discreteV_hom_ne (V := V) hne, Quantale.bot_rightMulResiduation]
      exact le_top

private lemma upsetDiscreteLim_has_left_adjoint {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (f : A → B) :
    ∃ Lf : EnrichedFunctor V B (Upset V (DiscreteV A)),
      IsEnrichedAdjunction Lf (upsetDiscreteLim hB f) := by
  let _ := completeLatticeOfEnrichedCocomplete V B hB
  let Lf : EnrichedFunctor V B (Upset V (DiscreteV A)) :=
    enrichedFunctorMk
      (fun b ↦ mkUpset V (fun x : DiscreteV A ↦ (b ⟶[V] f x.of)) fun x y ↦ by
        by_cases hxy : x = y
        · subst hxy; rw [discreteV_hom_self, one_mul]
        · rw [discreteV_hom_ne hxy, Quantale.bot_mul]; exact bot_le)
      fun b₁ b₂ ↦ by
        rw [upset_hom_eq_iInf]
        refine le_iInf fun x ↦ ?_
        simp only [mkUpset_unop_obj]
        rw [Quantale.le_rightMulResiduation_iff, mul_comm]
        exact eHom_mul_eHom_le V b₁ b₂ (f x.of)
  refine ⟨Lf, (isEnrichedAdjunction_iff V Lf (upsetDiscreteLim hB f)).mpr fun b ψ ↦ ?_⟩
  rw [upset_hom_eq_iInf,
    (isWeightedLimit_iff _ _ _).mp (upsetDiscreteLim_isWeightedLimit hB f ψ) b]
  refine iInf_congr fun x ↦ ?_
  simp only [Lf, enrichedFunctorMk_obj, mkUpset_unop_obj, discreteToFunctor_obj]

/-- Canonical extension of `f : A → B` into a `V`-CD morphism `D U (d A) → B` (`L848–850`). -/
noncomputable def freeVCDLift {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (_hcdB : IsCompletelyDistributive V B) (f : A → B) :
    EnrichedFunctor V (FreeVCD V A) B :=
  freeCocontinuousLift (upsetDiscreteLim hB f)

/-- `freeVCDLift hB hcdB f` is both continuous and cocontinuous (`IsVCDHom`). -/
theorem freeVCDLift_isVCDHom {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (hcdB : IsCompletelyDistributive V B) (f : A → B) :
    IsVCDHom (freeVCDLift hB hcdB f) := by
  refine IsVCDHom.mk (freeCocontinuousLift_isEnrichedCocontinuous (upsetDiscreteLim hB f)) ?_
  rw [isCompletelyDistributive_iff] at hcdB
  obtain ⟨LB, hadjB⟩ := hcdB
  obtain ⟨Lf, hadj_f⟩ := upsetDiscreteLim_has_left_adjoint hB f
  have hadj_all := IsEnrichedAdjunction.comp V hadjB (downsetMap_isEnrichedAdjunction hadj_f)
  have heq : (downsetMap (upsetDiscreteLim hB f)).comp V (supV V B) = freeVCDLift hB hcdB f :=
    enrichedFunctor_ext_obj fun φ ↦ (freeCocontinuousLift_obj _ φ).symm
  rw [heq] at hadj_all
  exact hadj_all.isEnrichedContinuous

/-- `freeVCDLift hB hcdB f` extends `f` along `freeVCDUnit V A`. -/
@[simp]
theorem freeVCDLift_unit {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (hcdB : IsCompletelyDistributive V B) (f : A → B)
    (a : A) :
    (freeVCDLift hB hcdB f).obj (freeVCDUnit V A a) = f a := by
  have hc := congrArg (fun fn : EnrichedFunctor V (Upset V (DiscreteV A)) B ↦
    fn.obj ((coYonedaV V (DiscreteV A)).obj ⟨a⟩))
    (freeCocontinuousLift_comp_yonedaV hB (upsetDiscreteLim hB f))
  simp only [EnrichedFunctor.comp_obj] at hc
  exact hc.trans (upsetDiscreteLim_coYonedaV hB f a)

/-- Uniqueness of the `V`-CD extension `D U (d A) → B` of `f : A → B` (`L848–850`). -/
theorem freeVCDLift_unique {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} {B : Type u₁} [EnrichedCategory V B] [IsEnrichedCocomplete V B]
    (hB : Skeletal (ForgetEnrichment V B)) (hcdB : IsCompletelyDistributive V B) {f : A → B}
    {H : EnrichedFunctor V (FreeVCD V A) B} (hH : IsVCDHom H)
    (hunit : ∀ a : A, H.obj (freeVCDUnit V A a) = f a) :
    H = freeVCDLift hB hcdB f := by
  refine freeCocontinuousLift_unique hB hH.isEnrichedCocontinuous
    (enrichedFunctor_ext_obj fun ψ ↦ ?_)
  have hlim_U : IsWeightedLimit ψ.unop (coYonedaV V (DiscreteV A)) ψ :=
    (isWeightedLimit_iff _ _ _).mpr fun χ ↦ by
      rw [upset_hom_eq_iInf]
      refine iInf_congr fun x ↦ congrArg (ψ.unop.obj x ⇨ᵣ ·) ?_
      symm
      rw [upset_hom_eq_iInf]
      simp only [coYonedaV_obj_unop_obj]
      apply le_antisymm
      · calc
          (⨅ y : DiscreteV A, (x ⟶[V] y) ⇨ᵣ χ.unop.obj y)
              ≤ (x ⟶[V] x) ⇨ᵣ χ.unop.obj x := iInf_le _ x
          _ ≤ 1 ⇨ᵣ χ.unop.obj x := rightMulResiduation_mono_left (discreteV_hom_self x).ge _
          _ = χ.unop.obj x := Quantale.one_rightMulResiduation _
      · refine le_iInf fun y ↦ ?_
        rw [Quantale.le_rightMulResiduation_iff]
        exact upset_map_le χ x y
  have hlim_D : IsWeightedLimit ψ.unop
      ((coYonedaV V (DiscreteV A)).comp V (yonedaV V (Upset V (DiscreteV A))))
      ((yonedaV V (Upset V (DiscreteV A))).obj ψ) := by
    rw [isWeightedLimit_downset_iff]
    intro χ
    simp only [yonedaV_obj_obj, EnrichedFunctor.comp_obj]
    exact (isWeightedLimit_iff _ _ _).mp hlim_U χ
  have hlim_H : IsWeightedLimit ψ.unop
      (((coYonedaV V (DiscreteV A)).comp V (yonedaV V (Upset V (DiscreteV A)))).comp V H)
      (H.obj ((yonedaV V (Upset V (DiscreteV A))).obj ψ)) :=
    hH.isEnrichedContinuous.preserves_isWeightedLimit ψ.unop _ _ hlim_D
  have hcomp_eq :
      ((coYonedaV V (DiscreteV A)).comp V (yonedaV V (Upset V (DiscreteV A)))).comp V H =
        discreteToFunctor (V := V) f :=
    enrichedFunctor_ext_obj fun ⟨a⟩ ↦ by
      simp only [EnrichedFunctor.comp_obj, discreteToFunctor_obj]
      exact hunit a
  rw [hcomp_eq] at hlim_H
  exact hlim_H.unique hB (upsetDiscreteLim_isWeightedLimit hB f ψ)

end FreeVCDCategory

section Lemma35AndAssumptions

/-- **Lemma 3.5 (part 1, `lemma:rhdstar`, `main.tex:856–880`)**:
`[v, w] * a ≤ v ▷ (w * a)` in any `QuantaleModule V A`. -/
theorem tensor_rightMulResiduation_le_cotensor {V : Type v} {A : Type u} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] [CompleteLattice A] [QuantaleModule V A]
    (v w : V) (a : A) :
    QuantaleModule.tensor (v ⇨ᵣ w) a ≤ QuantaleModule.cotensor V v (QuantaleModule.tensor w a) := by
  rw [← QuantaleModule.tensor_le_iff_le_cotensor, ← QuantaleModule.mul_tensor]
  exact QuantaleModule.tensor_mono_left (mul_rightMulResiduation_le v w) a

/-- **Lemma 3.5 (part 2, `lemma:rhdstar`, `main.tex:863–866`)**:
`(⨅ i, [v i, w i]) * a ≤ ⨅ i, v i ▷ (w i * a)` in any `QuantaleModule V A`. -/
theorem iInf_rightMulResiduation_tensor_le_iInf_cotensor {V : Type v} {A : Type u} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] [CompleteLattice A] [QuantaleModule V A] {ι : Sort*}
    (v w : ι → V) (a : A) :
    QuantaleModule.tensor (⨅ i, v i ⇨ᵣ w i) a ≤
      ⨅ i, QuantaleModule.cotensor V (v i) (QuantaleModule.tensor (w i) a) :=
  le_iInf fun i ↦
    (QuantaleModule.tensor_mono_left (iInf_le (fun j ↦ v j ⇨ᵣ w j) i) a).trans
      (tensor_rightMulResiduation_le_cotensor (v i) (w i) a)

/-- Indexed nonempty-join preservation derived from set-based Assumption (2). -/
theorem rightMulResiduation_iSup_of_nonempty {V : Type v} [CommMonoid V] [CompleteLattice V]
    (hcotV : ∀ (v : V) (S : Set V), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w)
    {ι : Sort*} [Nonempty ι] (v : V) (w : ι → V) :
    v ⇨ᵣ (⨆ i, w i) = ⨆ i, v ⇨ᵣ w i := by
  rw [iSup, hcotV v (Set.range w) (Set.range_nonempty w)]
  apply le_antisymm
  · refine iSup₂_le ?_; rintro _ ⟨i, rfl⟩; exact le_iSup (fun j ↦ v ⇨ᵣ w j) i
  · exact iSup_le fun i ↦ le_iSup₂_of_le (w i) ⟨i, rfl⟩ le_rfl

/-- **Remark 3.6(1) (`main.tex:905–908`)**: `[⊥, v] = ⊤` for all `v`, and `[⊥, -]` preserves
all joins (including the empty join) iff `V` is trivial (`Subsingleton V`). -/
theorem bot_rightMulResiduation_empty_join_iff_subsingleton (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] :
    (∀ v : V, (⊥ : V) ⇨ᵣ v = ⊤) ∧
      ((∀ S : Set V, (⊥ : V) ⇨ᵣ sSup S = ⨆ w ∈ S, (⊥ : V) ⇨ᵣ w) ↔ Subsingleton V) := by
  refine ⟨fun v ↦ Quantale.bot_rightMulResiduation v, fun hpres ↦ ?_,
    fun _ S ↦ Subsingleton.elim _ _⟩
  have he := hpres ∅
  rw [sSup_empty, Quantale.bot_rightMulResiduation] at he
  have hbot : (⊤ : V) = ⊥ := he.trans (le_bot_iff.mp (iSup₂_le fun _ h ↦ False.elim h))
  exact ⟨fun x y ↦ le_antisymm ((le_top (a := x)).trans (hbot ▸ bot_le))
    ((le_top (a := y)).trans (hbot ▸ bot_le))⟩

/-- **Remark 3.6(1) (`main.tex:909–915`)**: `[v, ⊥] = ⊥` for all `v ≠ ⊥` iff `V` has no
zero divisors (`v * w = ⊥ → v = ⊥ ∨ w = ⊥`). -/
theorem rightMulResiduation_bot_eq_bot_iff_no_zero_divisors (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] :
    (∀ v : V, v ≠ ⊥ → v ⇨ᵣ (⊥ : V) = ⊥) ↔ (∀ v w : V, v * w = ⊥ → v = ⊥ ∨ w = ⊥) := by
  constructor
  · intro h v w hvw
    by_cases hv : v = ⊥
    · exact Or.inl hv
    · right
      have hle : w ≤ v ⇨ᵣ ⊥ := Quantale.le_rightMulResiduation_iff.mpr (le_of_eq hvw)
      rw [h v hv] at hle
      exact le_bot_iff.mp hle
  · intro h v hv
    refine le_bot_iff.mp (sSup_le fun w (hw : v * w ≤ ⊥) ↦ ?_)
    rcases h v w (le_bot_iff.mp hw) with h0 | h0
    · exact absurd h0 hv
    · exact le_of_eq h0

private lemma finite_total_sSup_mem {α : Type*} [CompleteLattice α] [Finite α]
    (htot : ∀ x y : α, x ≤ y ∨ y ≤ x) {S : Set α} (hS : S.Nonempty) : sSup S ∈ S := by
  let _ := Classical.propDecidable
  let _ : Fintype α := Fintype.ofFinite α
  have hne : S.toFinset.Nonempty := Set.toFinset_nonempty.mpr hS
  have hex : ∀ s : Finset α, s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
    intro s hs
    induction s using Finset.induction with
    | empty => exact absurd hs (Finset.not_nonempty_empty)
    | @insert a s has ih =>
      by_cases hse : s.Nonempty
      · obtain ⟨m, hm, hmax⟩ := ih hse
        rcases htot a m with ham | hma
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact ham
          · exact hmax x hxs
        · refine ⟨a, Finset.mem_insert_self a s, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact le_rfl
          · exact (hmax x hxs).trans hma
      · rw [Finset.not_nonempty_iff_eq_empty] at hse
        subst hse
        exact ⟨a, Finset.mem_insert_self a ∅, fun x hx ↦ by
          rw [Finset.mem_singleton.mp hx]⟩
  obtain ⟨m, hm_fin, hmax⟩ := hex S.toFinset hne
  have hmS : m ∈ S := Set.mem_toFinset.mp hm_fin
  have hsup : sSup S = m := le_antisymm
    (sSup_le fun x hx ↦ hmax x (Set.mem_toFinset.mpr hx)) (le_sSup hmS)
  rwa [hsup]

private lemma finite_total_rightMulResiduation_sSup {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [Finite V] (htot : ∀ x y : V, x ≤ y ∨ y ≤ x) (v : V) (S : Set V)
    (hS : S.Nonempty) : v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w :=
  le_antisymm
    (le_iSup₂_of_le (sSup S) (finite_total_sSup_mem htot hS) le_rfl)
    (iSup₂_le fun _ hw ↦ rightMulResiduation_mono_right v (le_sSup hw))

/-- **Remark 3.6(2) (`main.tex:923–926`)**: `BoolQuantale` satisfies Assumptions (1) and (2). -/
theorem boolQuantale_assumptions :
    Nonempty (CompletelyDistribLattice.MinimalAxioms BoolQuantale) ∧
      ∀ (v : BoolQuantale) (S : Set BoolQuantale), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w :=
  let _ : Finite BoolQuantale :=
    Finite.of_equiv Bool (MultiplicativeLattice.OfFrame.orderIso (L := Bool)).symm.toEquiv
  ⟨boolQuantale_completelyDistrib, finite_total_rightMulResiduation_sSup fun x y ↦ by
    rcases boolQuantale_eq_top_or_bot x with rfl | rfl
    · exact Or.inr le_top
    · exact Or.inl bot_le⟩

/-- **Remark 3.6(2) (`main.tex:923–926`)**: `LawvereQuantale` satisfies Assumptions (1) and (2). -/
theorem lawvereQuantale_assumptions :
    Nonempty (CompletelyDistribLattice.MinimalAxioms LawvereQuantale) ∧
      ∀ (v : LawvereQuantale) (S : Set LawvereQuantale), S.Nonempty →
        v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w := by
  refine ⟨LawvereQuantale.completelyDistrib, fun v S hS ↦ ?_⟩
  refine le_antisymm ?_ (iSup₂_le fun w hw ↦ rightMulResiduation_mono_right v (le_sSup hw))
  rw [LawvereQuantale.le_iff, LawvereQuantale.rightMulResiduation_eq,
    LawvereQuantale.sSup_toENNReal]
  have hiInf : (⨆ w ∈ S, v ⇨ᵣ w).toENNReal = ⨅ w ∈ S, (w.toENNReal - v.toENNReal) := by
    apply le_antisymm
    · refine le_iInf₂ fun w hw ↦ ?_
      have hle : (v ⇨ᵣ w) ≤ ⨆ w' ∈ S, v ⇨ᵣ w' := le_iSup₂_of_le w hw le_rfl
      have he := LawvereQuantale.le_iff.mp hle
      rwa [LawvereQuantale.rightMulResiduation_eq] at he
    · refine LawvereQuantale.le_iff.mp (iSup₂_le fun w hw ↦ LawvereQuantale.le_iff.mpr ?_)
      rw [LawvereQuantale.rightMulResiduation_eq]
      exact iInf₂_le w hw
  rw [hiInf]
  set m := ⨅ w ∈ S, (w.toENNReal - v.toENNReal)
  by_cases hm0 : m = 0
  · rw [hm0]; exact bot_le
  · have hmpos : 0 < m := pos_iff_ne_zero.mpr hm0
    obtain ⟨w₀, hw₀⟩ := hS
    have hvne : v.toENNReal ≠ ⊤ := by
      have hwpos0 : 0 < w₀.toENNReal - v.toENNReal := hmpos.trans_le (iInf₂_le w₀ hw₀)
      exact (tsub_pos_iff_lt.mp hwpos0).trans_le le_top |>.ne
    refine ENNReal.le_sub_of_add_le_right hvne (le_iInf₂ fun w hw ↦ ?_)
    have hwm : m ≤ w.toENNReal - v.toENNReal := iInf₂_le w hw
    have hwpos : 0 < w.toENNReal - v.toENNReal := hmpos.trans_le hwm
    have hvlt : v.toENNReal < w.toENNReal := tsub_pos_iff_lt.mp hwpos
    calc
      m + v.toENNReal ≤ (w.toENNReal - v.toENNReal) + v.toENNReal := add_le_add hwm le_rfl
      _ = w.toENNReal := tsub_add_cancel_of_le hvlt.le

/-- **Remark 3.6(2) (`main.tex:923–926`)**: `Heyting3` satisfies Assumptions (1) and (2). -/
theorem heyting3_assumptions :
    Nonempty (CompletelyDistribLattice.MinimalAxioms Heyting3) ∧
      ∀ (v : Heyting3) (S : Set Heyting3), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w :=
  let _ : Finite Heyting3 :=
    Finite.of_equiv (Fin 3) (MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)).symm.toEquiv
  ⟨heyting3_completelyDistrib, finite_total_rightMulResiduation_sSup fun x y ↦ by
    have h := le_total ((MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)) x)
      ((MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)) y)
    rwa [← (MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)).le_iff_le,
      ← (MultiplicativeLattice.OfFrame.orderIso (L := Fin 3)).le_iff_le]⟩

/-- **Remark 3.6(2) (`main.tex:923–926`)**: `Sugihara3` satisfies Assumptions (1) and (2). -/
theorem sugihara3_assumptions :
    Nonempty (CompletelyDistribLattice.MinimalAxioms Sugihara3) ∧
      ∀ (v : Sugihara3) (S : Set Sugihara3), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w :=
  ⟨Sugihara3.completelyDistrib, finite_total_rightMulResiduation_sSup le_total⟩

/-- **Remark 3.6(2) (`main.tex:923–926`)**: `Lukasiewicz3` satisfies Assumptions (1) and (2). -/
theorem lukasiewicz3_assumptions :
    Nonempty (CompletelyDistribLattice.MinimalAxioms Lukasiewicz3) ∧
      ∀ (v : Lukasiewicz3) (S : Set Lukasiewicz3), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w :=
  ⟨Lukasiewicz3.completelyDistrib, finite_total_rightMulResiduation_sSup le_total⟩

end Lemma35AndAssumptions

section MainEquationalTheorem

private lemma quantaleModule_supV_obj {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    (φ : @Downset V _ _ _ A (QuantaleModule.toEnrichedCategory V A)) :
    let _ := QuantaleModule.toEnrichedCategory V A
    let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V) (A := A)
    (supV V A).obj φ = ⨆ a : A, QuantaleModule.tensor (φ.obj (op a)) a := by
  let _ := QuantaleModule.toEnrichedCategory V A
  let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V) (A := A)
  exact (supV_spec V A φ).unique (QuantaleModule.toEnrichedCategory_skeletal (V := V) (A := A))
    (QuantaleModule.toEnrichedCategory_isEnrichedSup φ)

private lemma quantaleModule_isWeightedLimit_discrete {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    {K : Type u₁} (ψ : K → V) (H : K → A) :
    let _ := QuantaleModule.toEnrichedCategory V A
    IsWeightedLimit (discreteToFunctor (V := V) ψ) (discreteToFunctor (V := V) H)
      (⨅ k : K, QuantaleModule.cotensor V (ψ k) (H k)) := by
  let _ := QuantaleModule.toEnrichedCategory V A
  rw [isWeightedLimit_iff]
  intro b
  apply eq_of_forall_le_iff
  intro v
  simp only [QuantaleModule.toEnrichedCategory_hom, discreteToFunctor_obj]
  simp only [QuantaleModule.le_hom_iff, le_iInf_iff, QuantaleModule.tensor_le_iff_le_cotensor,
    QuantaleModule.cotensor_cotensor, Quantale.le_rightMulResiduation_iff]
  constructor
  · intro h x
    rw [mul_comm]
    exact h x.of
  · intro h k
    rw [mul_comm]
    exact h ⟨k⟩

/-- **Intermediate Eq. `(14)` (`eq:vccd-cond`, `main.tex:962–968`)**: for a skeletal `V`-CD
category `A` and discrete family `(ψ, G)`, `sup_A (lim_ψ G) = lim_ψ (sup_A ∘ G)`. -/
theorem eq_vccd_cond_of_isCompletelyDistributive {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    (hcd : let _ := QuantaleModule.toEnrichedCategory V A
      let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V) (A := A)
      IsCompletelyDistributive V A)
    {K : Type u₁} (ψ : K → V)
    (G : K → @Downset V _ _ _ A (QuantaleModule.toEnrichedCategory V A)) :
    let _ := QuantaleModule.toEnrichedCategory V A
    (⨆ a : A, QuantaleModule.tensor (⨅ k : K, ψ k ⇨ᵣ (G k).obj (op a)) a) =
      ⨅ k : K, QuantaleModule.cotensor V (ψ k)
        (⨆ a : A, QuantaleModule.tensor ((G k).obj (op a)) a) := by
  let _ := QuantaleModule.toEnrichedCategory V A
  let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V) (A := A)
  have hcont : IsEnrichedContinuous (supV V A) :=
    (isCompletelyDistributive_iff_supV_isEnrichedContinuous V A).mp hcd
  let limD : Downset V A :=
    mkDownset V (fun a ↦ ⨅ k : K, ψ k ⇨ᵣ (G k).obj (op a)) fun a₁ a₂ ↦ by
      refine le_iInf fun k ↦ ?_
      rw [Quantale.le_rightMulResiduation_iff]
      calc
        ψ k * ((a₁ ⟶[V] a₂) * ⨅ j : K, ψ j ⇨ᵣ (G j).obj (op a₂))
            ≤ ψ k * ((a₁ ⟶[V] a₂) * (ψ k ⇨ᵣ (G k).obj (op a₂))) :=
              mul_le_mul_right (mul_le_mul_right (iInf_le _ k) _) _
        _ = (a₁ ⟶[V] a₂) * (ψ k * (ψ k ⇨ᵣ (G k).obj (op a₂))) := by ac_rfl
        _ ≤ (a₁ ⟶[V] a₂) * (G k).obj (op a₂) :=
            mul_le_mul_right (mul_rightMulResiduation_le _ _) _
        _ ≤ (G k).obj (op a₁) := downset_map_le (G k) a₁ a₂
  have hlimD : IsWeightedLimit (discreteToFunctor (V := V) ψ) (discreteToFunctor (V := V) G)
      limD := by
    rw [isWeightedLimit_downset_iff]
    intro a
    rw [← (DiscreteV.equiv K).symm.iInf_comp
      (g := fun x : DiscreteV K ↦
        (discreteToFunctor (V := V) ψ).obj x ⇨ᵣ
          ((discreteToFunctor (V := V) G).obj x).obj (op a))]
    simp only [limD, mkDownset_obj, discreteToFunctor_obj, DiscreteV.equiv_symm_apply]
  have hlimA := hcont.preserves_isWeightedLimit (discreteToFunctor (V := V) ψ)
    (discreteToFunctor (V := V) G) limD hlimD
  have hcomp : (discreteToFunctor (V := V) G).comp V (supV V A) =
      discreteToFunctor (V := V) (fun k ↦ (supV V A).obj (G k)) :=
    enrichedFunctor_ext_obj fun ⟨_⟩ ↦ by
      simp only [EnrichedFunctor.comp_obj, discreteToFunctor_obj]
  rw [hcomp] at hlimA
  have hlimA' := quantaleModule_isWeightedLimit_discrete ψ (fun k ↦ (supV V A).obj (G k))
  have heq := hlimA.unique (QuantaleModule.toEnrichedCategory_skeletal (V := V) (A := A)) hlimA'
  rw [quantaleModule_supV_obj limD] at heq
  simp only [limD, mkDownset_obj] at heq
  refine heq.trans (iInf_congr fun k ↦ ?_)
  rw [quantaleModule_supV_obj (G k)]

/-- Supremum of an enriched down-closure equals the supremum of the `V`-subset (`L984–1009`):
`⨆ a, g^↓(a) * a = ⨆ b, g(b) * b`. -/
theorem iSup_downClosure_tensor_eq {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [CompleteLattice A] [QuantaleModule V A] (g : A → V) :
    let _ := QuantaleModule.toEnrichedCategory V A
    (⨆ a : A, QuantaleModule.tensor ((downClosure V g).obj (op a)) a) =
      ⨆ b : A, QuantaleModule.tensor (g b) b := by
  let _ := QuantaleModule.toEnrichedCategory V A
  calc
    (⨆ a : A, QuantaleModule.tensor ((downClosure V g).obj (op a)) a)
        = ⨆ a : A, QuantaleModule.tensor (⨆ b : A, g b * QuantaleModule.hom V a b) a := by
          refine iSup_congr fun a ↦ ?_
          rw [downClosure_obj, unop_op]
          rfl
    _ = ⨆ a : A, ⨆ b : A,
          QuantaleModule.tensor (g b) (QuantaleModule.tensor (QuantaleModule.hom V a b) a) := by
          refine iSup_congr fun a ↦ ?_
          rw [QuantaleModule.iSup_tensor]
          refine iSup_congr fun b ↦ ?_
          rw [QuantaleModule.mul_tensor]
    _ = ⨆ b : A, ⨆ a : A,
          QuantaleModule.tensor (g b) (QuantaleModule.tensor (QuantaleModule.hom V a b) a) :=
          iSup_comm
    _ = ⨆ b : A, QuantaleModule.tensor (g b)
          (⨆ a : A, QuantaleModule.tensor (QuantaleModule.hom V a b) a) := by
          refine iSup_congr fun b ↦ ?_
          rw [← QuantaleModule.tensor_iSup]
    _ = ⨆ b : A, QuantaleModule.tensor (g b) b := by
          refine iSup_congr fun b ↦ ?_
          rw [QuantaleModule.iSup_hom_tensor_eq_self b]

/-- **Intermediate Eqs. `(15)`–`(16)` (`eq:eq-ccd1`, `eq:eq-ccd2`, `main.tex:977–1018`)**:
down-closure form of `V`-complete distributivity holding without Assumptions (1)–(2). -/
theorem eq_ccd1_and_eq_ccd2_of_isCompletelyDistributive {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    (hcd : let _ := QuantaleModule.toEnrichedCategory V A
      let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V) (A := A)
      IsCompletelyDistributive V A)
    {K : Type u₁} (ψ : K → V) (G : K → A → V) :
    let _ := QuantaleModule.toEnrichedCategory V A
    ((⨆ a : A, QuantaleModule.tensor (⨅ k : K, ψ k ⇨ᵣ (downClosure V (G k)).obj (op a)) a) =
        ⨅ k : K, QuantaleModule.cotensor V (ψ k)
          (⨆ a : A, QuantaleModule.tensor ((downClosure V (G k)).obj (op a)) a)) ∧
      ((⨆ a : A, QuantaleModule.tensor (⨅ k : K, ψ k ⇨ᵣ ⨆ b : A, G k b * (a ⟶[V] b)) a) =
        ⨅ k : K, QuantaleModule.cotensor V (ψ k)
          (⨆ a : A, QuantaleModule.tensor (G k a) a)) := by
  let _ := QuantaleModule.toEnrichedCategory V A
  have h15 := eq_vccd_cond_of_isCompletelyDistributive hcd ψ (fun k ↦ downClosure V (G k))
  refine ⟨h15, ?_⟩
  have h16 := h15
  conv_lhs at h16 => simp only [downClosure_obj]
  rw [h16]
  refine iInf_congr fun k ↦ ?_
  rw [iSup_downClosure_tensor_eq (A := A) (G k)]

/-- **Eq. `(17)` (`eq:trivial-ineq`, `main.tex:1105–1109`)**: unconditional inequality
`⨆ f, ⨅ k, ψ(k) ▷ (G(k)(f k) * f k) ≤ ⨅ k, ψ(k) ▷ (⨆ a, G(k)(a) * a)`. -/
theorem iSup_choice_le_iInf_cotensor {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [CompleteLattice A] [QuantaleModule V A] {K : Type u₁} (ψ : K → V)
    (G : K → A → V) :
    (⨆ f : K → A, ⨅ k : K,
        QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k))) ≤
      ⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a) :=
  iSup_le fun f ↦ le_iInf fun k ↦
    (iInf_le (fun j ↦ QuantaleModule.cotensor V (ψ j) (QuantaleModule.tensor (G j (f j)) (f j)))
        k).trans
      (QuantaleModule.cotensor_mono_right (ψ k)
        (le_iSup (fun a : A ↦ QuantaleModule.tensor (G k a) a) (f k)))

/-- **Theorem 3.7 (`thm:main`, `main.tex:936–1111`)**: under Assumptions (1)–(2) on `V`, every
completely distributive `QuantaleModule V A` satisfies the choice-function equational law `(13)`. -/
theorem equationalCD_of_quantaleModule {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (hcdV : Nonempty (CompletelyDistribLattice.MinimalAxioms V))
    (hcotV : ∀ (v : V) (S : Set V), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w)
    {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    (hcd : let _ := QuantaleModule.toEnrichedCategory V A
      let _ := QuantaleModule.toEnrichedCategory_isEnrichedCocomplete (V := V) (A := A)
      IsCompletelyDistributive V A)
    {K : Type u₁} (ψ : K → V) (G : K → A → V) :
    (⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
      ⨆ f : K → A, ⨅ k : K,
        QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k)) := by
  let _ := QuantaleModule.toEnrichedCategory V A
  refine le_antisymm ?_ (iSup_choice_le_iInf_cotensor ψ G)
  have h16 := (eq_ccd1_and_eq_ccd2_of_isCompletelyDistributive hcd ψ G).2
  rw [← h16]
  refine iSup_le fun a ↦ ?_
  have hstep1 : (⨅ k : K, ψ k ⇨ᵣ ⨆ b : A, G k b * (a ⟶[V] b)) =
      ⨅ k : K, ⨆ b : A, ψ k ⇨ᵣ (G k b * (a ⟶[V] b)) := by
    refine iInf_congr fun k ↦ ?_
    exact rightMulResiduation_iSup_of_nonempty hcotV (ψ k) fun b ↦ G k b * (a ⟶[V] b)
  have hstep2 : (⨅ k : K, ⨆ b : A, ψ k ⇨ᵣ (G k b * (a ⟶[V] b))) =
      ⨆ f : K → A, ⨅ k : K, ψ k ⇨ᵣ (G k (f k) * (a ⟶[V] f k)) :=
    completelyDistrib_iInf_iSup_eq hcdV fun k b ↦ ψ k ⇨ᵣ (G k b * (a ⟶[V] b))
  rw [hstep1, hstep2, QuantaleModule.iSup_tensor]
  refine iSup_le fun f ↦ le_iSup_of_le f ?_
  calc
    QuantaleModule.tensor (⨅ k : K, ψ k ⇨ᵣ (G k (f k) * (a ⟶[V] f k))) a
        ≤ ⨅ k : K, QuantaleModule.cotensor V (ψ k)
            (QuantaleModule.tensor (G k (f k) * (a ⟶[V] f k)) a) :=
          iInf_rightMulResiduation_tensor_le_iInf_cotensor ψ (fun k ↦ G k (f k) * (a ⟶[V] f k)) a
    _ = ⨅ k : K, QuantaleModule.cotensor V (ψ k)
          (QuantaleModule.tensor (G k (f k))
            (QuantaleModule.tensor (QuantaleModule.hom V a (f k)) a)) := by
          refine iInf_congr fun k ↦ ?_
          rw [QuantaleModule.mul_tensor]; rfl
    _ ≤ ⨅ k : K, QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k)) := by
          refine iInf_mono fun k ↦ ?_
          refine QuantaleModule.cotensor_mono_right (ψ k) (QuantaleModule.tensor_mono_right _ ?_)
          exact (le_iSup (fun x : A ↦ QuantaleModule.tensor (QuantaleModule.hom V x (f k)) x)
            a).trans_eq (QuantaleModule.iSup_hom_tensor_eq_self (f k))

/-- **Theorem 3.7 (`thm:main`) on an arbitrary skeletal cocomplete `V`-category**: stated directly
on `[EnrichedCategory V A] [IsEnrichedCocomplete V A] (hA : Skeletal ...)` via `tensorV` and
`cotensorV`. -/
theorem equationalCD_of_isCompletelyDistributive {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (hcdV : Nonempty (CompletelyDistribLattice.MinimalAxioms V))
    (hcotV : ∀ (v : V) (S : Set V), S.Nonempty → v ⇨ᵣ sSup S = ⨆ w ∈ S, v ⇨ᵣ w)
    {A : Type u} [instEC : EnrichedCategory V A] [instCC : IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (hcdA : IsCompletelyDistributive V A)
    {K : Type u₁} (ψ : K → V) (G : K → A → V) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    (⨅ k : K, cotensorV V A (ψ k) (⨆ a : A, tensorV V A (G k a) a)) =
      ⨆ f : K → A, ⨅ k : K, cotensorV V A (ψ k) (tensorV V A (G k (f k)) (f k)) := by
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  let qm := IsEnrichedCocomplete.toQuantaleModule A hA
  have hhom : ∀ a b : A,
      @QuantaleModule.hom V _ _ _ A _ qm a b = (a ⟶[V] b) := fun a b ↦
    eq_of_forall_le_iff fun w ↦ by
      rw [@QuantaleModule.le_hom_iff V _ _ _ A _ qm]
      change 1 ≤ (tensorV V A w a ⟶[V] b) ↔ w ≤ (a ⟶[V] b)
      rw [tensorV_hom_eq, one_le_rightMulResiduation_iff]
  have hcd_qm :
      let _ := @QuantaleModule.toEnrichedCategory V _ _ _ A _ qm
      let _ := @QuantaleModule.toEnrichedCategory_isEnrichedCocomplete V _ _ _ A _ qm
      IsCompletelyDistributive V A :=
    @isCompletelyDistributive_of_homEquiv V _ _ _ A
      (@QuantaleModule.toEnrichedCategory V _ _ _ A _ qm)
      (@QuantaleModule.toEnrichedCategory_isEnrichedCocomplete V _ _ _ A _ qm)
      A instEC instCC (Equiv.refl A)
      (fun a₁ a₂ ↦ (hhom a₁ a₂).symm.trans
        (@QuantaleModule.toEnrichedCategory_hom V _ _ _ A _ qm a₁ a₂).symm)
      hcdA
  have hcot_eq : ∀ (v : V) (a : A),
      @QuantaleModule.cotensor V _ _ _ A _ qm v a = cotensorV V A v a := fun v a ↦ by
    refine eq_of_forall_le_iff fun b ↦ ?_
    rw [← @QuantaleModule.tensor_le_iff_le_cotensor V _ _ _ A _ qm]
    change 1 ≤ (tensorV V A v b ⟶[V] a) ↔ 1 ≤ (b ⟶[V] cotensorV V A v a)
    exact tensorV_le_iff_le_cotensorV v b a
  have hres := @equationalCD_of_quantaleModule V _ _ _ hcdV hcotV A _ qm hcd_qm K ψ G
  simp only [hcot_eq] at hres
  exact hres

end MainEquationalTheorem

section RemarksAndCorollary

/-- **Remark 3.8(1) (`rem:vccd=>ccd`, `main.tex:1120–1139`)**: Eq. `(13)` recovers the usual
choice-function complete distributivity law of Lai–Zhang (2006) on `A`. -/
theorem completeDistrib_choice_of_equationalCD {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} [CompleteLattice A] [QuantaleModule V A] {K : Type u₁}
    (heq : ∀ (ψ : K → V) (G : K → A → V),
      (⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
        ⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k)))
    (S : K → Set A) :
    (⨅ k : K, sSup (S k)) =
      ⨆ f : {f : K → A // ∀ k : K, f k ∈ S k}, ⨅ k : K, f.1 k := by
  let _ := Classical.propDecidable
  by_cases hne : ∀ k : K, (S k).Nonempty
  · let G : K → A → V := fun k a ↦ if a ∈ S k then 1 else ⊥
    have h1 := heq (fun _ ↦ 1) G
    have hL :
        (⨅ k : K, QuantaleModule.cotensor V (1 : V) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
          ⨅ k : K, sSup (S k) := by
      refine iInf_congr fun k ↦ ?_
      rw [QuantaleModule.one_cotensor]
      apply le_antisymm
      · refine iSup_le fun a ↦ ?_
        by_cases ha : a ∈ S k
        · simp only [G, ha, ↓reduceIte, QuantaleModule.one_tensor]
          exact le_sSup ha
        · simp only [G, ha, ↓reduceIte, QuantaleModule.bot_tensor, bot_le]
      · refine sSup_le fun a ha ↦ le_iSup_of_le a ?_
        simp only [G, ha, ↓reduceIte, QuantaleModule.one_tensor, le_rfl]
    have hR : (⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (1 : V) (QuantaleModule.tensor (G k (f k)) (f k))) =
        ⨆ f : {f : K → A // ∀ k : K, f k ∈ S k}, ⨅ k : K, f.1 k := by
      simp_rw [QuantaleModule.one_cotensor]
      apply le_antisymm
      · refine iSup_le fun f ↦ ?_
        by_cases hf : ∀ k : K, f k ∈ S k
        · refine le_iSup_of_le ⟨f, hf⟩ ?_
          refine iInf_mono fun k ↦ ?_
          simp only [G, hf k, ↓reduceIte, QuantaleModule.one_tensor, le_rfl]
        · rw [not_forall] at hf
          obtain ⟨k₀, hk₀⟩ := hf
          have hbot : (⨅ k : K, QuantaleModule.tensor (G k (f k)) (f k)) = ⊥ := by
            refine le_bot_iff.mp ((iInf_le _ k₀).trans ?_)
            simp only [G, hk₀, ↓reduceIte, QuantaleModule.bot_tensor, le_rfl]
          rw [hbot]; exact bot_le
      · refine iSup_le fun f ↦ le_iSup_of_le f.1 ?_
        refine iInf_mono fun k ↦ ?_
        simp only [G, f.2 k, ↓reduceIte, QuantaleModule.one_tensor, le_rfl]
    exact hL.symm.trans (h1.trans hR)
  · rw [not_forall] at hne
    obtain ⟨k₀, hk₀⟩ := hne
    rw [Set.not_nonempty_iff_eq_empty] at hk₀
    have hempty : IsEmpty {f : K → A // ∀ k : K, f k ∈ S k} :=
      ⟨fun f ↦ by have h := f.2 k₀; rw [hk₀] at h; exact h⟩
    have hLbot : (⨅ k : K, sSup (S k)) = ⊥ :=
      le_bot_iff.mp ((iInf_le (fun k ↦ sSup (S k)) k₀).trans (by rw [hk₀, sSup_empty]))
    rw [hLbot, iSup_of_empty]

private theorem minimalAxioms_of_choice_law {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    (heq : ∀ {K : Type u} (ψ : K → V) (G : K → A → V),
      (⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
        ⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k))) :
    Nonempty (CompletelyDistribLattice.MinimalAxioms A) := by
  refine ⟨⟨fun {ι} {κ} f ↦ ?_⟩⟩
  refine le_antisymm ?_ (iSup_le fun g ↦ le_iInf fun i ↦ (iInf_le _ i).trans (le_iSup _ (g i)))
  have hc :=
    completeDistrib_choice_of_equationalCD (K := ι) (heq (K := ι)) (fun i ↦ Set.range (f i))
  have hL : (⨅ i : ι, ⨆ j : κ i, f i j) = ⨅ i : ι, sSup (Set.range (f i)) := by
    refine iInf_congr fun i ↦ ?_; rw [iSup]
  rw [hL, hc]
  refine iSup_le fun g ↦ ?_
  have hex : ∀ i : ι, ∃ j : κ i, f i j = g.1 i := fun i ↦ g.2 i
  choose h hh using hex
  refine le_trans ?_ (le_iSup (fun f' : (∀ i, κ i) ↦ ⨅ i, f i (f' i)) h)
  refine iInf_mono fun i ↦ ?_
  rw [hh i]

/-- **Remark 3.8(2) (`rem:V-gen`, part 1, `main.tex:1146`)**: any skeletal `V`-CD category `A` is
a retract in `V-CD` of `Downset V A` via `sup_A : Downset V A → A`. -/
theorem isVCD_retract_of_downset {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) (hcd : IsCompletelyDistributive V A) :
    ∃ L : EnrichedFunctor V A (Downset V A),
      IsVCDHom (supV V A) ∧ L.comp V (supV V A) = EnrichedFunctor.id V A := by
  have hcd' := hcd
  rw [isCompletelyDistributive_iff] at hcd'
  obtain ⟨L, hadj⟩ := hcd'
  exact ⟨L, supV_isVCDHom A hcd,
    enrichedFunctor_ext_obj fun a ↦ supV_leftAdjoint_id hA hadj a⟩

/-- Canonical inclusion `D A → V^A` sending a `V`-downset `φ : Aᵒᵖ → V` to its underlying map
on `DiscreteV A` (`main.tex:1148`). -/
noncomputable def downsetInclDiscrete (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] :
    EnrichedFunctor V (Downset V A) (EnrichedFunctor V (DiscreteV A) V) :=
  enrichedFunctorMk
    (fun φ ↦ discreteToFunctor (V := V) (fun a ↦ φ.obj (op a)))
    fun φ ψ ↦ by
      rw [downset_hom_eq_iInf, enrichedFunctor_hom_eq_iInf]
      refine le_iInf fun x ↦ ?_
      simp only [discreteToFunctor_obj, self_hom_eq_rightMulResiduation]
      exact iInf_le _ x.of

/-- `downsetInclDiscrete V A` is fully faithful (and injective on objects). -/
theorem downsetInclDiscrete_hom {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] (φ ψ : Downset V A) :
    ((downsetInclDiscrete V A).obj φ ⟶[V] (downsetInclDiscrete V A).obj ψ) = (φ ⟶[V] ψ) := by
  rw [downset_hom_eq_iInf, enrichedFunctor_hom_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun a ↦ ?_
    exact (iInf_le _ (⟨a⟩ : DiscreteV A)).trans_eq (by
      simp only [downsetInclDiscrete, enrichedFunctorMk_obj, discreteToFunctor_obj,
        self_hom_eq_rightMulResiduation])
  · refine le_iInf fun x ↦ ?_
    exact (iInf_le _ x.of).trans_eq (by
      simp only [downsetInclDiscrete, enrichedFunctorMk_obj, discreteToFunctor_obj,
        self_hom_eq_rightMulResiduation])

/-- **Remark 3.8(2) (`rem:V-gen`, part 2, `main.tex:1148`)**: the inclusion `D A → V^A` is both
cocontinuous (left adjoint: `downClosure`) and continuous (right adjoint: right Kan extension),
hence a morphism in `V-CD`. -/
theorem downsetInclDiscrete_isVCDHom (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] :
    IsVCDHom (downsetInclDiscrete V A) := by
  let L : EnrichedFunctor V (EnrichedFunctor V (DiscreteV A) V) (Downset V A) :=
    enrichedFunctorMk
      (fun F ↦ downClosure V (fun a ↦ F.obj ⟨a⟩))
      fun F G ↦ by
        rw [downset_hom_eq_iInf, enrichedFunctor_hom_eq_iInf]
        refine le_iInf fun x ↦ ?_
        simp only [downClosure_obj, iSup_rightMulResiduation]
        refine le_iInf fun a ↦ ?_
        rw [mul_comm (F.obj ⟨a⟩) _, ← Quantale.rightMulResiduation_rightMulResiduation]
        have hFG : (⨅ y : DiscreteV A, EnrichedCategory.Hom (V := V) (F.obj y) (G.obj y)) ≤
            F.obj ⟨a⟩ ⇨ᵣ G.obj ⟨a⟩ := by
          have h :=
            iInf_le (fun y : DiscreteV A ↦ EnrichedCategory.Hom (V := V) (F.obj y) (G.obj y)) ⟨a⟩
          rwa [self_hom_eq_rightMulResiduation] at h
        refine hFG.trans (rightMulResiduation_mono_right _ ?_)
        rw [Quantale.le_rightMulResiduation_iff]
        calc
          (x ⟶[V] a) * G.obj ⟨a⟩ = G.obj ⟨a⟩ * (x ⟶[V] a) := mul_comm _ _
          _ ≤ ⨆ b : A, G.obj ⟨b⟩ * (x ⟶[V] b) := le_iSup (fun b : A ↦ G.obj ⟨b⟩ * (x ⟶[V] b)) a
  let R : EnrichedFunctor V (EnrichedFunctor V (DiscreteV A) V) (Downset V A) :=
    enrichedFunctorMk
      (fun F ↦ mkDownset V (fun x ↦ ⨅ a : A, (a ⟶[V] x) ⇨ᵣ F.obj ⟨a⟩) fun x₁ x₂ ↦ by
        refine le_iInf fun a ↦ ?_
        rw [Quantale.le_rightMulResiduation_iff]
        calc
          (a ⟶[V] x₁) * ((x₁ ⟶[V] x₂) * ⨅ b : A, (b ⟶[V] x₂) ⇨ᵣ F.obj ⟨b⟩)
              ≤ (a ⟶[V] x₁) * ((x₁ ⟶[V] x₂) * ((a ⟶[V] x₂) ⇨ᵣ F.obj ⟨a⟩)) :=
                mul_le_mul_right (mul_le_mul_right (iInf_le _ a) _) _
          _ = ((a ⟶[V] x₁) * (x₁ ⟶[V] x₂)) * ((a ⟶[V] x₂) ⇨ᵣ F.obj ⟨a⟩) :=
                (mul_assoc _ _ _).symm
          _ ≤ (a ⟶[V] x₂) * ((a ⟶[V] x₂) ⇨ᵣ F.obj ⟨a⟩) :=
                mul_le_mul_left (eHom_mul_eHom_le V a x₁ x₂) _
          _ ≤ F.obj ⟨a⟩ := mul_rightMulResiduation_le _ _)
      fun F G ↦ by
        rw [downset_hom_eq_iInf, enrichedFunctor_hom_eq_iInf]
        refine le_iInf fun x ↦ ?_
        simp only [mkDownset_obj, rightMulResiduation_iInf]
        refine le_iInf fun a ↦ ?_
        rw [Quantale.le_rightMulResiduation_iff]
        have hFG : (⨅ y : DiscreteV A, EnrichedCategory.Hom (V := V) (F.obj y) (G.obj y)) ≤
            F.obj ⟨a⟩ ⇨ᵣ G.obj ⟨a⟩ := by
          have h :=
            iInf_le (fun y : DiscreteV A ↦ EnrichedCategory.Hom (V := V) (F.obj y) (G.obj y)) ⟨a⟩
          rwa [self_hom_eq_rightMulResiduation] at h
        calc
          (⨅ b : A, (b ⟶[V] x) ⇨ᵣ F.obj ⟨b⟩) *
                (⨅ y : DiscreteV A, EnrichedCategory.Hom (V := V) (F.obj y) (G.obj y))
              ≤ ((a ⟶[V] x) ⇨ᵣ F.obj ⟨a⟩) * (F.obj ⟨a⟩ ⇨ᵣ G.obj ⟨a⟩) :=
                mul_le_mul' (iInf_le _ a) hFG
          _ ≤ (a ⟶[V] x) ⇨ᵣ G.obj ⟨a⟩ := rightMulResiduation_comp _ _ _
  have hadjL : IsEnrichedAdjunction L (downsetInclDiscrete V A) := by
    rw [isEnrichedAdjunction_iff]
    intro F φ
    rw [downset_hom_eq_iInf, enrichedFunctor_hom_eq_iInf,
      ← (DiscreteV.equiv A).symm.iInf_comp
        (g := fun y : DiscreteV A ↦
          EnrichedCategory.Hom (V := V) (F.obj y) (((downsetInclDiscrete V A).obj φ).obj y))]
    simp only [L, enrichedFunctorMk_obj, downClosure_obj, iSup_rightMulResiduation,
      downsetInclDiscrete, discreteToFunctor_obj, DiscreteV.equiv_symm_apply,
      self_hom_eq_rightMulResiduation]
    rw [iInf_comm]
    refine iInf_congr fun a ↦ ?_
    have hY : (⨅ x : A, (x ⟶[V] a) ⇨ᵣ φ.obj (op x)) = φ.obj (op a) := by
      have hy := yonedaV_hom_eq V a φ
      rw [downset_hom_eq_iInf] at hy
      simpa only [yonedaV_obj_obj] using hy
    calc
      (⨅ x : A, (F.obj ⟨a⟩ * (x ⟶[V] a)) ⇨ᵣ φ.obj (op x))
          = ⨅ x : A, F.obj ⟨a⟩ ⇨ᵣ ((x ⟶[V] a) ⇨ᵣ φ.obj (op x)) := by
            refine iInf_congr fun x ↦ ?_
            rw [mul_comm, ← Quantale.rightMulResiduation_rightMulResiduation]
      _ = F.obj ⟨a⟩ ⇨ᵣ ⨅ x : A, (x ⟶[V] a) ⇨ᵣ φ.obj (op x) :=
            (rightMulResiduation_iInf _ _).symm
      _ = F.obj ⟨a⟩ ⇨ᵣ φ.obj (op a) := by rw [hY]
  have hadjR : IsEnrichedAdjunction (downsetInclDiscrete V A) R := by
    rw [isEnrichedAdjunction_iff]
    intro φ F
    rw [downset_hom_eq_iInf, enrichedFunctor_hom_eq_iInf,
      ← (DiscreteV.equiv A).symm.iInf_comp
        (g := fun y : DiscreteV A ↦
          EnrichedCategory.Hom (V := V) (((downsetInclDiscrete V A).obj φ).obj y) (F.obj y))]
    simp only [R, enrichedFunctorMk_obj, mkDownset_obj, downsetInclDiscrete, discreteToFunctor_obj,
      DiscreteV.equiv_symm_apply, self_hom_eq_rightMulResiduation]
    apply le_antisymm
    · refine le_iInf fun x ↦ ?_
      rw [rightMulResiduation_iInf]
      refine le_iInf fun a ↦ ?_
      calc
        (⨅ b : A, φ.obj (op b) ⇨ᵣ F.obj ⟨b⟩) ≤ φ.obj (op a) ⇨ᵣ F.obj ⟨a⟩ := iInf_le _ a
        _ ≤ ((a ⟶[V] x) * φ.obj (op x)) ⇨ᵣ F.obj ⟨a⟩ :=
            rightMulResiduation_mono_left (downset_map_le φ a x) _
        _ = φ.obj (op x) ⇨ᵣ ((a ⟶[V] x) ⇨ᵣ F.obj ⟨a⟩) :=
            (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
    · refine le_iInf fun a ↦ ?_
      calc
        (⨅ x : A, φ.obj (op x) ⇨ᵣ ⨅ b : A, (b ⟶[V] x) ⇨ᵣ F.obj ⟨b⟩)
            ≤ φ.obj (op a) ⇨ᵣ ⨅ b : A, (b ⟶[V] a) ⇨ᵣ F.obj ⟨b⟩ := iInf_le _ a
        _ ≤ φ.obj (op a) ⇨ᵣ ((a ⟶[V] a) ⇨ᵣ F.obj ⟨a⟩) :=
            rightMulResiduation_mono_right _ (iInf_le _ a)
        _ ≤ φ.obj (op a) ⇨ᵣ (1 ⇨ᵣ F.obj ⟨a⟩) :=
            rightMulResiduation_mono_right _
              (rightMulResiduation_mono_left (one_le_eHom_self V a) _)
        _ = φ.obj (op a) ⇨ᵣ F.obj ⟨a⟩ := by rw [Quantale.one_rightMulResiduation]
  exact IsVCDHom.mk hadjR.isEnrichedCocontinuous hadjL.isEnrichedContinuous

/-- **Remark 3.8(2) (`rem:V-gen`, part 3, `main.tex:1150–1152`)**: every `V-CD` morphism
preserves the full symmetric signature `(sSup, sInf, tensorV, cotensorV)`. -/
theorem IsVCDHom.preserves_operations {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] [IsEnrichedCocomplete V A]
    (hA : Skeletal (ForgetEnrichment V A)) {B : Type u₂} [EnrichedCategory V B]
    [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    {F : EnrichedFunctor V A B} (hF : IsVCDHom F) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    let _ := completeLatticeOfEnrichedCocomplete V B hB
    (∀ S : Set A, F.obj (sSup S) = sSup (F.obj '' S)) ∧
      (∀ S : Set A, F.obj (sInf S) = sInf (F.obj '' S)) ∧
      (∀ (v : V) (a : A), F.obj (tensorV V A v a) = tensorV V B v (F.obj a)) ∧
      (∀ (v : V) (a : A), F.obj (cotensorV V A v a) = cotensorV V B v (F.obj a)) :=
  ⟨hF.isEnrichedCocontinuous.map_sSup hA hB, hF.isEnrichedContinuous.map_sInf hA hB,
    hF.isEnrichedCocontinuous.map_tensorV hB, hF.isEnrichedContinuous.map_cotensorV hB⟩

/-- Sufficient direction of **Corollary 3.9 (`cor:easy-vccd`, `main.tex:1173–1190`)** in
arbitrary index universes: if `A` is a completely distributive lattice and cotensors preserve
nonempty joins, then `A` satisfies Eq. `(13)`. -/
theorem equationalCD_of_completelyDistrib_and_cotensor_sSup {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u} [CompleteLattice A] [QuantaleModule V A]
    (hcdA : Nonempty (CompletelyDistribLattice.MinimalAxioms A))
    (hcotA : ∀ (v : V) (S : Set A), S.Nonempty →
      QuantaleModule.cotensor V v (sSup S) = ⨆ a ∈ S, QuantaleModule.cotensor V v a)
    {K : Type u₁} (ψ : K → V) (G : K → A → V) :
    (⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
      ⨆ f : K → A, ⨅ k : K,
        QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k)) := by
  have hcot_iSup : ∀ (k : K),
      QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a) =
        ⨆ a : A, QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k a) a) := fun k ↦ by
    rw [iSup, hcotA (ψ k) _ (Set.range_nonempty _)]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le ?_
      rintro _ ⟨a, rfl⟩
      exact le_iSup (fun b : A ↦ QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k b) b))
        a
    · refine iSup_le fun a ↦ ?_
      exact le_iSup₂_of_le (QuantaleModule.tensor (G k a) a) ⟨a, rfl⟩ le_rfl
  calc
    (⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a))
        = ⨅ k : K, ⨆ a : A,
            QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k a) a) :=
          iInf_congr hcot_iSup
    _ = ⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k)) :=
        completelyDistrib_iInf_iSup_eq hcdA
          (fun k a ↦ QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k a) a))

/-- **Corollary 3.9 (`cor:easy-vccd`, `main.tex:1162–1190`)** for a `QuantaleModule`: `A`
satisfies Eq. `(13)` iff `A` is completely distributive as a lattice and cotensors preserve
nonempty joins (`v ▷ sSup S = ⨆ a ∈ S, v ▷ a` for `S.Nonempty`). -/
theorem equationalCD_iff_completelyDistrib_and_cotensor_sSup {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u} [CompleteLattice A] [QuantaleModule V A] :
    (∀ {K : Type u} (ψ : K → V) (G : K → A → V),
      (⨅ k : K, QuantaleModule.cotensor V (ψ k) (⨆ a : A, QuantaleModule.tensor (G k a) a)) =
        ⨆ f : K → A, ⨅ k : K,
          QuantaleModule.cotensor V (ψ k) (QuantaleModule.tensor (G k (f k)) (f k))) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms A) ∧
        ∀ (v : V) (S : Set A), S.Nonempty →
          QuantaleModule.cotensor V v (sSup S) = ⨆ a ∈ S, QuantaleModule.cotensor V v a := by
  let _ := Classical.propDecidable
  constructor
  · intro heq
    refine ⟨minimalAxioms_of_choice_law heq, fun v S hS ↦ ?_⟩
    let G : ULift.{u} Unit → A → V := fun _ a ↦ if a ∈ S then 1 else ⊥
    have h1 := heq (K := ULift.{u} Unit) (fun _ ↦ v) G
    have hsup : (⨆ a : A, QuantaleModule.tensor (G ⟨()⟩ a) a) = sSup S := by
      apply le_antisymm
      · refine iSup_le fun a ↦ ?_
        by_cases ha : a ∈ S
        · simp only [G, ha, ↓reduceIte, QuantaleModule.one_tensor]
          exact le_sSup ha
        · simp only [G, ha, ↓reduceIte, QuantaleModule.bot_tensor, bot_le]
      · refine sSup_le fun a ha ↦ le_iSup_of_le a ?_
        simp only [G, ha, ↓reduceIte, QuantaleModule.one_tensor, le_rfl]
    have hsup' : (⨆ a : A, QuantaleModule.tensor (G default a) a) = sSup S := hsup
    simp only [iInf_unique] at h1
    change QuantaleModule.cotensor V v (⨆ a : A, QuantaleModule.tensor (G default a) a) = _ at h1
    rw [hsup'] at h1
    rw [h1]
    apply le_antisymm
    · refine iSup_le fun f ↦ ?_
      by_cases hf : f default ∈ S
      · refine le_iSup₂_of_le (f default) hf ?_
        simp only [G, hf, ↓reduceIte, QuantaleModule.one_tensor, le_rfl]
      · obtain ⟨a₀, ha₀⟩ := hS
        refine le_iSup₂_of_le a₀ ha₀ ?_
        simp only [G, hf, ↓reduceIte, QuantaleModule.bot_tensor]
        exact QuantaleModule.cotensor_mono_right v bot_le
    · refine iSup₂_le fun a ha ↦ ?_
      refine le_iSup_of_le (fun _ ↦ a) ?_
      simp only [G, ha, ↓reduceIte, QuantaleModule.one_tensor, le_rfl]
  · rintro ⟨hcdA, hcotA⟩ K ψ G
    exact equationalCD_of_completelyDistrib_and_cotensor_sSup hcdA hcotA ψ G

/-- Indexed-join formulation of **Corollary 3.9** directly on a cocomplete skeletal `V`-category
`A` (`main.tex:1162–1167`). -/
theorem equationalCD_iff_completelyDistrib_and_cotensor_iSup {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u} [EnrichedCategory V A]
    [IsEnrichedCocomplete V A] (hA : Skeletal (ForgetEnrichment V A)) :
    let _ := completeLatticeOfEnrichedCocomplete V A hA
    (∀ {K : Type u} (ψ : K → V) (G : K → A → V),
      (⨅ k : K, cotensorV V A (ψ k) (⨆ a : A, tensorV V A (G k a) a)) =
        ⨆ f : K → A, ⨅ k : K, cotensorV V A (ψ k) (tensorV V A (G k (f k)) (f k))) ↔
      Nonempty (@CompletelyDistribLattice.MinimalAxioms A
          (completeLatticeOfEnrichedCocomplete V A hA)) ∧
        ∀ (v : V) {ι : Type u} [Nonempty ι] (a : ι → A),
          cotensorV V A v (⨆ i, a i) = ⨆ i, cotensorV V A v (a i) := by
  dsimp only
  let _ := completeLatticeOfEnrichedCocomplete V A hA
  let qm := IsEnrichedCocomplete.toQuantaleModule A hA
  have hcot_eq : ∀ (v : V) (a : A),
      @QuantaleModule.cotensor V _ _ _ A _ qm v a = cotensorV V A v a := fun v a ↦ by
    refine eq_of_forall_le_iff fun b ↦ ?_
    rw [← @QuantaleModule.tensor_le_iff_le_cotensor V _ _ _ A _ qm]
    change 1 ≤ (tensorV V A v b ⟶[V] a) ↔ 1 ≤ (b ⟶[V] cotensorV V A v a)
    exact tensorV_le_iff_le_cotensorV v b a
  have hcore := @equationalCD_iff_completelyDistrib_and_cotensor_sSup V _ _ _ A _ qm
  simp_rw [hcot_eq] at hcore
  change (∀ {K : Type u} (ψ : K → V) (G : K → A → V),
      (⨅ k : K, cotensorV V A (ψ k) (⨆ a : A, tensorV V A (G k a) a)) =
        ⨆ f : K → A, ⨅ k : K, cotensorV V A (ψ k) (tensorV V A (G k (f k)) (f k))) ↔
      Nonempty (CompletelyDistribLattice.MinimalAxioms A) ∧
        ∀ (v : V) (S : Set A), S.Nonempty → cotensorV V A v (sSup S) = ⨆ a ∈ S, cotensorV V A v a
    at hcore
  rw [hcore]
  refine and_congr Iff.rfl ⟨fun hS v ι _ a ↦ ?_, fun hI v S hS ↦ ?_⟩
  · rw [iSup, hS v (Set.range a) (Set.range_nonempty a)]
    apply le_antisymm
    · refine iSup₂_le ?_; rintro _ ⟨i, rfl⟩; exact le_iSup (fun j ↦ cotensorV V A v (a j)) i
    · exact iSup_le fun i ↦ le_iSup₂_of_le (a i) ⟨i, rfl⟩ le_rfl
  · have : Nonempty S := hS.to_subtype
    have h := hI v (fun x : S ↦ x.1)
    have hL : (⨆ x : S, x.1) = sSup S :=
      le_antisymm (iSup_le fun x ↦ le_sSup x.2)
        (sSup_le fun a ha ↦ le_iSup (fun x : S ↦ x.1) ⟨a, ha⟩)
    have hR : (⨆ x : S, cotensorV V A v x.1) = ⨆ a ∈ S, cotensorV V A v a :=
      le_antisymm (iSup_le fun x ↦ le_iSup₂_of_le x.1 x.2 le_rfl)
        (iSup₂_le fun a ha ↦ le_iSup (fun x : S ↦ cotensorV V A v x.1) ⟨a, ha⟩)
    rwa [hL, hR] at h

private lemma iSup_eq_of_le_iff {α : Type*} {ι : Sort*} (cl₁ cl₂ : CompleteLattice α)
    (hle : ∀ a b : α, cl₁.le a b ↔ cl₂.le a b) (f : ι → α) :
    @iSup α _ cl₁.toSupSet f = @iSup α _ cl₂.toSupSet f := by
  refine @le_antisymm α cl₂.toPartialOrder _ _ ?_ ?_
  · rw [← hle]
    exact @iSup_le α ι cl₁ _ _ fun i ↦ (hle _ _).mpr (@le_iSup α ι cl₂ f i)
  · exact @iSup_le α ι cl₂ _ _ fun i ↦ (hle _ _).mp (@le_iSup α ι cl₁ f i)

private lemma iInf_eq_of_le_iff {α : Type*} {ι : Sort*} (cl₁ cl₂ : CompleteLattice α)
    (hle : ∀ a b : α, cl₁.le a b ↔ cl₂.le a b) (f : ι → α) :
    @iInf α _ cl₁.toInfSet f = @iInf α _ cl₂.toInfSet f := by
  refine @le_antisymm α cl₂.toPartialOrder _ _ ?_ ?_
  · exact @le_iInf α ι cl₂ _ _ fun i ↦ (hle _ _).mp (@iInf_le α ι cl₁ f i)
  · rw [← hle]
    exact @le_iInf α ι cl₁ _ _ fun i ↦ (hle _ _).mpr (@iInf_le α ι cl₂ f i)

/-- **Remark 3.8(2) equational generation (`main.tex:1152`)**: every skeletal `V`-CD category
satisfies Eq. `(13)` if and only if `V` itself satisfies Eq. `(13)` (equivalently, `V` satisfies
Assumptions (1)–(2)). -/
theorem forall_isCompletelyDistributive_equationalCD_iff (V : Type v) [CommMonoid V]
    [instCL : CompleteLattice V] [IsQuantale V] :
    (∀ (A : Type v) [EnrichedCategory V A] [IsEnrichedCocomplete V A]
        (hA : Skeletal (ForgetEnrichment V A)),
      IsCompletelyDistributive V A →
        let _ := completeLatticeOfEnrichedCocomplete V A hA
        ∀ {K : Type v} (ψ : K → V) (G : K → A → V),
          (⨅ k : K, cotensorV V A (ψ k) (⨆ a : A, tensorV V A (G k a) a)) =
            ⨆ f : K → A, ⨅ k : K,
              cotensorV V A (ψ k) (tensorV V A (G k (f k)) (f k))) ↔
      (∀ {K : Type v} (ψ : K → V) (G : K → V → V),
        (⨅ k : K, ψ k ⇨ᵣ (⨆ a : V, G k a * a)) =
          ⨆ f : K → V, ⨅ k : K, ψ k ⇨ᵣ (G k (f k) * f k)) := by
  constructor
  · intro hall K ψ G
    let _ := MonoidalClosed.enrichedCategorySelf V
    let _ : IsEnrichedCocomplete V V := instIsEnrichedCocompleteSelf
    have hV := hall V skeletal_forgetEnrichment_self (isCompletelyDistributive_self V) ψ G
    have hle_iff : ∀ a b : V,
        (completeLatticeOfEnrichedCocomplete V V skeletal_forgetEnrichment_self).le a b ↔
          instCL.le a b := fun a b ↦
      (completeLatticeOfEnrichedCocomplete_le_iff V V skeletal_forgetEnrichment_self a b).trans
        (one_le_self_hom_iff V a b)
    have hten : ∀ w x : V, tensorV V V w x = w * x := fun w x ↦ by
      refine (skeletal_forgetEnrichment_iff V).mp skeletal_forgetEnrichment_self _ _ ?_ ?_
      · rw [tensorV_hom_eq, self_hom_eq_rightMulResiduation, one_le_rightMulResiduation_iff,
          Quantale.le_rightMulResiduation_iff]
        exact (mul_comm x w).le
      · have h1 := one_le_eHom_self V (tensorV V V w x)
        rw [tensorV_hom_eq, self_hom_eq_rightMulResiduation, one_le_rightMulResiduation_iff,
          Quantale.le_rightMulResiduation_iff, mul_comm x w] at h1
        exact (one_le_self_hom_iff V (w * x) (tensorV V V w x)).mpr h1
    have hcot : ∀ w x : V, cotensorV V V w x = w ⇨ᵣ x := fun w x ↦ by
      refine (skeletal_forgetEnrichment_iff V).mp skeletal_forgetEnrichment_self _ _ ?_ ?_
      · have h1 := one_le_eHom_self V (cotensorV V V w x)
        rw [hom_cotensorV_eq, self_hom_eq_rightMulResiduation, one_le_rightMulResiduation_iff,
          Quantale.le_rightMulResiduation_iff, mul_comm] at h1
        exact (one_le_self_hom_iff V _ _).mpr (Quantale.le_rightMulResiduation_iff.mpr h1)
      · rw [hom_cotensorV_eq, self_hom_eq_rightMulResiduation, one_le_rightMulResiduation_iff,
          Quantale.le_rightMulResiduation_iff, mul_comm]
        exact mul_rightMulResiduation_le w x
    simp_rw [hten, hcot] at hV
    rw [iInf_eq_of_le_iff (completeLatticeOfEnrichedCocomplete V V skeletal_forgetEnrichment_self)
      instCL hle_iff] at hV
    rw [iSup_eq_of_le_iff (completeLatticeOfEnrichedCocomplete V V skeletal_forgetEnrichment_self)
      instCL hle_iff] at hV
    simp_rw [iInf_eq_of_le_iff
      (completeLatticeOfEnrichedCocomplete V V skeletal_forgetEnrichment_self) instCL hle_iff] at hV
    simp_rw [iSup_eq_of_le_iff
      (completeLatticeOfEnrichedCocomplete V V skeletal_forgetEnrichment_self) instCL hle_iff] at hV
    exact hV
  · intro hV A _ _ hA hcdA _ K ψ G
    have hass := @equationalCD_iff_completelyDistrib_and_cotensor_sSup V _ _ _ V _
      (quantaleModuleSelf V)
    simp only [quantaleModuleSelf_cotensor, quantaleModuleSelf_tensor] at hass
    obtain ⟨hcdV, hcotV⟩ := hass.mp hV
    exact equationalCD_of_isCompletelyDistributive hcdV hcotV hA hcdA ψ G

/-- **Remark 3.10 (`main.tex:1206–1213`)**: assuming the stronger distributive law
`[v, w * u] = [v, w] * u` in a commutative unital quantale `V` forces `V` to be an ordered
abelian group and hence trivial (`Subsingleton V`). -/
theorem subsingleton_of_rightMulResiduation_mul (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (h : ∀ v w u : V, v ⇨ᵣ (w * u) = (v ⇨ᵣ w) * u) : Subsingleton V := by
  have hinv : ∀ v : V, (v ⇨ᵣ (1 : V)) * v = 1 := fun v ↦ by
    apply le_antisymm
    · rw [mul_comm]; exact mul_rightMulResiduation_le v 1
    · calc
        (1 : V) ≤ v ⇨ᵣ v := rightMulResiduation_self v
        _ = v ⇨ᵣ (1 * v) := by rw [one_mul]
        _ = (v ⇨ᵣ 1) * v := h v 1 v
  let _ : CommGroup V :=
    { (inferInstance : CommMonoid V) with
      inv := fun v ↦ v ⇨ᵣ 1
      inv_mul_cancel := hinv }
  have htop_le_one : (⊤ : V) ≤ 1 := by
    have h1 : (1 : V) ≤ ⊤ ⇨ᵣ 1 := by
      calc
        (1 : V) = (⊥ ⇨ᵣ 1) * ⊥ := (hinv ⊥).symm
        _ ≤ (⊥ ⇨ᵣ 1) * (⊥ * (⊤ ⇨ᵣ 1)) := mul_le_mul_right bot_le _
        _ = ((⊥ ⇨ᵣ 1) * ⊥) * (⊤ ⇨ᵣ 1) := (mul_assoc _ _ _).symm
        _ = 1 * (⊤ ⇨ᵣ 1) := by rw [hinv ⊥]
        _ = ⊤ ⇨ᵣ 1 := one_mul _
    calc
      (⊤ : V) = 1 * ⊤ := (one_mul ⊤).symm
      _ ≤ (⊤ ⇨ᵣ 1) * ⊤ := mul_le_mul_left h1 _
      _ = 1 := hinv ⊤
  have hone_le_bot : (1 : V) ≤ ⊥ := by
    have h1 : (⊥ ⇨ᵣ (1 : V)) ≤ 1 := by
      calc
        (⊥ ⇨ᵣ (1 : V)) = (⊥ ⇨ᵣ 1) * 1 := (mul_one _).symm
        _ = (⊥ ⇨ᵣ 1) * ((⊤ ⇨ᵣ 1) * ⊤) := by rw [hinv ⊤]
        _ = ((⊥ ⇨ᵣ 1) * ⊤) * (⊤ ⇨ᵣ 1) := by ac_rfl
        _ ≤ ⊤ * (⊤ ⇨ᵣ 1) := mul_le_mul_left le_top _
        _ = (⊤ ⇨ᵣ 1) * ⊤ := mul_comm _ _
        _ = 1 := hinv ⊤
    calc
      (1 : V) = (⊥ ⇨ᵣ 1) * ⊥ := (hinv ⊥).symm
      _ ≤ 1 * ⊥ := mul_le_mul_left h1 _
      _ = ⊥ := one_mul _
  have htop_bot : (⊤ : V) = ⊥ := le_antisymm (htop_le_one.trans hone_le_bot) bot_le
  exact ⟨fun x y ↦ le_antisymm (le_top.trans (htop_bot.trans_le bot_le))
    (le_top.trans (htop_bot.trans_le bot_le))⟩

/-- **Remark 3.10 (`main.tex:1206`)** for a `QuantaleModule`: the identity
`v ▷ (w * a) = [v, w] * a` collapses `A` to a subsingleton even over nontrivial `V`. -/
theorem subsingleton_of_cotensor_tensor {V : Type v} {A : Type u} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] [CompleteLattice A] [QuantaleModule V A]
    (h : ∀ (v w : V) (a : A),
      QuantaleModule.cotensor V v (QuantaleModule.tensor w a) =
        QuantaleModule.tensor (v ⇨ᵣ w) a) :
    Subsingleton A := by
  have htop_bot : (⊤ : A) = ⊥ := by
    calc
      (⊤ : A) = QuantaleModule.cotensor V (⊥ : V) (QuantaleModule.tensor (1 : V) (⊥ : A)) :=
        (QuantaleModule.bot_cotensor _).symm
      _ = QuantaleModule.tensor ((⊥ : V) ⇨ᵣ 1) (⊥ : A) := h ⊥ 1 ⊥
      _ = ⊥ := QuantaleModule.tensor_bot _
  exact ⟨fun x y ↦ le_antisymm (le_top.trans (htop_bot.trans_le bot_le))
    (le_top.trans (htop_bot.trans_le bot_le))⟩

end RemarksAndCorollary

end Papers.arxiv_2112_13290
