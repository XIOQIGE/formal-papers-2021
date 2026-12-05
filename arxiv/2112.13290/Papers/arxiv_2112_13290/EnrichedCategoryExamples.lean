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

public import Papers.arxiv_2112_13290.QuantaleExamples

/-!
# Quantale-Enriched Category Examples, Downsets, Colimits, and Isbell Completion

Formalization of Sections 2.1–2.4 of Adriana Balan and Alexander Kurz, *"An equational approach to
enriched distributivity"* (`arXiv:2112.13290v1`).

## Main declarations

* `Papers.arxiv_2112_13290.boolEnrichedToPreorder`,
  `Papers.arxiv_2112_13290.boolEnrichedCategoryEquivPreorderRelation`,
  `Papers.arxiv_2112_13290.boolEnrichedFunctorEquivOrderHom`: `BoolQuantale`-enriched
  categories and functors as preorders and monotone maps (`ex:lawvere`).
* `Papers.arxiv_2112_13290.lawvereCategoryEquivGenMetric`,
  `Papers.arxiv_2112_13290.lawvereFunctorEquivNonexpanding`: `LawvereQuantale`-enriched
  categories and functors as generalized metric spaces and non-expanding maps (`ex:vcats`(4)).
* `Papers.arxiv_2112_13290.lukasiewiczSingleton`,
  `Papers.arxiv_2112_13290.lukasiewiczSingleton_downClosure_table`: Example 2.3 Łukasiewicz
  enriched down-closure computation.
* `Papers.arxiv_2112_13290.UnitCat`, `Papers.arxiv_2112_13290.TerminalCat`,
  `Papers.arxiv_2112_13290.unitCat_isEnrichedTensor_iff`,
  `Papers.arxiv_2112_13290.unitCat_isEnrichedCocomplete_iff_isIntegral`,
  `Papers.arxiv_2112_13290.terminalCat_isEnrichedCocomplete`: weighted tensors, unit
  category `1` vs terminal category `1_⊤`, and `Sugihara3` counterexample.
* `Papers.arxiv_2112_13290.eq8_literal_typo_counterexample` and
  `Papers.arxiv_2112_13290.eq8_repaired_isQuantaleModule`: Eq. `(8)` (`eq:vinf`) misprint
  counterexample and repaired cotensor-join law.
* `Papers.arxiv_2112_13290.freeCocontinuousLift`,
  `Papers.arxiv_2112_13290.freeCocontinuousLift_unique`: universal property of `Downset V A`
  as the free cocompletion.
* `Papers.arxiv_2112_13290.isbellCompletion_lawvere_iff`: tight-span fixed-point equation for
  `IsbellCompletion LawvereQuantale A`.

## Source correspondence

* `main.tex` (`arXiv:2112.13290v1`):
  - Example 2.2 (`ex:vcats`, L391–428), Eq. `(2)` (`eq:order`, L434–442).
  - Section 2.2 (L452–520): downsets, Kock–Zöberlein chain, Eq. `(3)` (`eq:down-closure`),
    Example 2.3 (`lukasiewiczSingleton_downClosure_table`).
  - Section 2.3 (L525–612): Example 2.4 (`unitCat_isEnrichedTensor_iff`, conical colimits),
    Remark 2.5 (`isWeightedColimit_iff_discrete`).
  - Section 2.4 (L618–767): Eq. `(7)` (`eq:vsup`), Eq. `(8)` (`eq:vinf`, with Erratum 1),
    Eqs. `(9)`–`(12)`, Example 2.8 (self, `1` vs `1_⊤` with Erratum 2, `Downset V A` free
    cocompletion, Isbell tight span).
-/

public section

namespace Papers.arxiv_2112_13290

universe v u u₁ u₂

open CategoryTheory Opposite
open CategoryTheory.QuantaleEnriched
open scoped CategoryTheory.QuantaleEnriched CategoryTheory.EnrichedFunctor MonoidalClosed Quantale
  ENNReal

section EnrichedCategoryExamples

/-- Example 2.2(1) (`ex:V as a V-category`, L438): the induced preorder on `V` from self-enrichment
coincides with the quantale lattice order, and `ForgetEnrichment V V` is skeletal. -/
theorem selfEnriched_order_and_skeletal (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] :
    let _ := MonoidalClosed.enrichedCategorySelf V
    (∀ v w : V, @LE.le V (inducedPreorder V V).toLE v w ↔ v ≤ w) ∧
      Skeletal (ForgetEnrichment V V) := by
  let _ := MonoidalClosed.enrichedCategorySelf V
  exact ⟨fun v w ↦ one_le_self_hom_iff V v w, skeletal_forgetEnrichment_self⟩

/-- Example 2.2(2) (`ex:discr-vcat`): `DiscreteV A` is skeletal whenever `1 ≠ (⊥ : V)` (in
particular for any nontrivial integral quantale). -/
theorem discreteV_skeletal_of_one_ne_bot (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (hne : (1 : V) ≠ ⊥) (A : Type u) :
    Skeletal (ForgetEnrichment V (DiscreteV A)) := by
  rw [skeletal_forgetEnrichment_iff]
  intro a b hab _
  by_contra hne_ab
  rw [discreteV_hom_ne hne_ab] at hab
  exact hne (le_antisymm (hab.trans bot_le) bot_le)

/-- Example 2.2(3) (`ex:lawvere`): underlying preorder on a `BoolQuantale`-enriched category. -/
@[expose, implicit_reducible]
noncomputable def boolEnrichedToPreorder (A : Type u) [EnrichedCategory BoolQuantale A] :
    Preorder A :=
  inducedPreorder BoolQuantale A

/-- Example 2.2(3) (`ex:lawvere`): a `BoolQuantale`-category structure on any preordered type. -/
@[expose, implicit_reducible]
noncomputable def preorderToBoolEnriched (A : Type u) [Preorder A] :
    EnrichedCategory BoolQuantale A :=
  let _ := Classical.decRel ((· ≤ ·) : A → A → Prop)
  ofQuantaleHom (fun a b : A ↦ if a ≤ b then (⊤ : BoolQuantale) else ⊥)
    (fun a ↦ by simp only [le_rfl, ↓reduceIte]; exact le_top)
    (fun a b c ↦ by
      by_cases hab : a ≤ b <;> by_cases hbc : b ≤ c
      · simp only [hab, hbc, hab.trans hbc, ↓reduceIte, boolQuantale_mul_eq_inf, top_inf_eq,
          le_rfl]
      · simp only [hbc, ↓reduceIte, boolQuantale_mul_eq_inf, inf_bot_eq]; exact bot_le
      · simp only [hab, ↓reduceIte, boolQuantale_mul_eq_inf, bot_inf_eq]; exact bot_le
      · simp only [hab, ↓reduceIte, boolQuantale_mul_eq_inf, bot_inf_eq]; exact bot_le)

/-- Characterization of `1 ≤ h` in `BoolQuantale`: iff `h = ⊤`. -/
lemma boolQuantale_one_le_iff (h : BoolQuantale) : 1 ≤ h ↔ h = ⊤ :=
  ⟨fun hle ↦ le_antisymm le_top hle, fun heq ↦ heq ▸ le_rfl⟩

/-- `BoolQuantale` takes only the two values `⊥` and `⊤`. -/
lemma boolQuantale_eq_top_or_bot (h : BoolQuantale) : h = ⊤ ∨ h = ⊥ := by
  cases hb : MultiplicativeLattice.OfFrame.orderIso (L := Bool) h
  · right
    have h0 : h = (MultiplicativeLattice.OfFrame.orderIso (L := Bool)).symm false :=
      (MultiplicativeLattice.OfFrame.orderIso (L := Bool)).injective (by simp [hb])
    exact h0
  · left
    have h1 : h = (MultiplicativeLattice.OfFrame.orderIso (L := Bool)).symm true :=
      (MultiplicativeLattice.OfFrame.orderIso (L := Bool)).injective (by simp [hb])
    exact h1

private lemma enrichedCategory_eq_of_hom {V : Type v} [Category V] [MonoidalCategory V] {A : Type u}
    (hV : ∀ (v w : V), Subsingleton (v ⟶ w))
    {c₁ c₂ : EnrichedCategory V A}
    (h : ∀ a b : A, c₁.Hom a b = c₂.Hom a b) : c₁ = c₂ := by
  rcases c₁ with ⟨H₁, i₁, comp₁, ic₁, ci₁, a₁⟩
  rcases c₂ with ⟨H₂, i₂, comp₂, ic₂, ci₂, a₂⟩
  have hH : H₁ = H₂ := funext fun a ↦ funext fun b ↦ h a b
  subst hH
  congr 1
  · funext a; exact (hV _ _).elim _ _
  · funext a b c; exact (hV _ _).elim _ _

/-- Bijection between `BoolQuantale`-enriched category structures on `A` and preorders (reflexive
and transitive relations) on `A`. -/
noncomputable def boolEnrichedCategoryEquivPreorderRelation (A : Type u) :
    EnrichedCategory BoolQuantale A ≃
      { r : A → A → Prop // (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) } where
  toFun inst :=
    let _ := inst
    ⟨fun a b ↦ 1 ≤ (a ⟶[BoolQuantale] b),
      ⟨fun a ↦ one_le_eHom_self BoolQuantale a,
        fun a b c hab hbc ↦ by
          have h1 : (1 : BoolQuantale) = 1 * 1 := (one_mul 1).symm
          exact h1.trans_le ((mul_le_mul' hab hbc).trans (eHom_mul_eHom_le BoolQuantale a b c))⟩⟩
  invFun r :=
    let _ := Classical.decRel r.1
    ofQuantaleHom (fun a b ↦ if r.1 a b then (⊤ : BoolQuantale) else ⊥)
      (fun a ↦ by simp only [r.2.1 a, ↓reduceIte]; exact le_top)
      (fun a b c ↦ by
        by_cases hab : r.1 a b <;> by_cases hbc : r.1 b c
        · simp only [hab, hbc, r.2.2 a b c hab hbc, ↓reduceIte, boolQuantale_mul_eq_inf,
            top_inf_eq, le_rfl]
        · simp only [hbc, ↓reduceIte, boolQuantale_mul_eq_inf, inf_bot_eq]; exact bot_le
        · simp only [hab, ↓reduceIte, boolQuantale_mul_eq_inf, bot_inf_eq]; exact bot_le
        · simp only [hab, ↓reduceIte, boolQuantale_mul_eq_inf, bot_inf_eq]; exact bot_le)
  left_inv inst := by
    let _ := inst
    refine enrichedCategory_eq_of_hom (fun _ _ ↦ inferInstance) fun a b ↦ ?_
    change @ite BoolQuantale (1 ≤ (a ⟶[BoolQuantale] b)) (Classical.propDecidable _) ⊤ ⊥ =
      (a ⟶[BoolQuantale] b)
    rcases boolQuantale_eq_top_or_bot (a ⟶[BoolQuantale] b) with htop | hbot
    · simp only [htop, le_top, ↓reduceIte]
    · have hnot : ¬ (1 : BoolQuantale) ≤ (a ⟶[BoolQuantale] b) := by
        rw [hbot]
        intro hle
        rw [MultiplicativeLattice.IsIntegral.one_eq_top] at hle
        have htb : (⊤ : BoolQuantale) = ⊥ := le_antisymm hle bot_le
        have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) htb
        cases this
      rw [hbot]
      split_ifs with h1
      · exact False.elim (hnot (hbot ▸ h1))
      · rfl
  right_inv r := by
    ext a b
    classical
    change (1 : BoolQuantale) ≤ (if r.1 a b then (⊤ : BoolQuantale) else ⊥) ↔ r.1 a b
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ le_top⟩
    · rw [boolQuantale_one_le_iff]
      refine ⟨fun hbot ↦ ?_, False.elim ∘ h⟩
      have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) hbot
      cases this

/-- `BoolQuantale`-categories are skeletal iff the induced relation is antisymmetric. -/
theorem boolEnriched_skeletal_iff (A : Type u) [EnrichedCategory BoolQuantale A] :
    Skeletal (ForgetEnrichment BoolQuantale A) ↔
      @Std.Antisymm A (inducedPreorder BoolQuantale A).le := by
  rw [skeletal_forgetEnrichment_iff]
  exact ⟨fun h ↦ ⟨h⟩, fun ⟨h⟩ ↦ h⟩

/-- Example 2.2(3): `BoolQuantale`-functors between preorders coincide with monotone maps. -/
noncomputable def boolEnrichedFunctorEquivOrderHom (A : Type u₁) (B : Type u₂)
    [Preorder A] [Preorder B] :
    @EnrichedFunctor BoolQuantale _ _ A (preorderToBoolEnriched A)
      B (preorderToBoolEnriched B) ≃ (A →o B) where
  toFun F :=
    let _ := preorderToBoolEnriched A
    let _ := preorderToBoolEnriched B
    ⟨F.obj, fun a b hab ↦ by
      have hm := eHom_le_map F a b
      change (@ite BoolQuantale (a ≤ b) (Classical.dec _) (⊤ : BoolQuantale) ⊥) ≤
        (@ite BoolQuantale (F.obj a ≤ F.obj b) (Classical.dec _) (⊤ : BoolQuantale) ⊥) at hm
      simp only [hab, ↓reduceIte] at hm
      by_contra hnot
      simp only [hnot, ↓reduceIte] at hm
      have htb : (⊤ : BoolQuantale) = ⊥ := le_antisymm hm bot_le
      have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) htb
      cases this⟩
  invFun f :=
    let _ := preorderToBoolEnriched A
    let _ := preorderToBoolEnriched B
    enrichedFunctorMk f fun a b ↦ by
      change (@ite BoolQuantale (a ≤ b) (Classical.dec _) (⊤ : BoolQuantale) ⊥) ≤
        (@ite BoolQuantale (f a ≤ f b) (Classical.dec _) (⊤ : BoolQuantale) ⊥)
      by_cases hab : a ≤ b
      · simp only [hab, f.monotone hab, ↓reduceIte, le_rfl]
      · simp only [hab, ↓reduceIte]; exact bot_le
  left_inv F := by
    let _ := preorderToBoolEnriched A
    let _ := preorderToBoolEnriched B
    exact enrichedFunctor_ext_obj fun _ ↦ rfl
  right_inv _ := rfl

/-- Example 2.2(4): bijection between `LawvereQuantale`-enriched category structures on `A` and
generalized metric spaces `d : A → A → ℝ≥0∞` satisfying `d(a, a) = 0` and
`d(a, c) ≤ d(a, b) + d(b, c)` (`L415-417`). -/
noncomputable def lawvereCategoryEquivGenMetric (A : Type u) :
    EnrichedCategory LawvereQuantale A ≃
      { d : A → A → ℝ≥0∞ // (∀ a, d a a = 0) ∧ (∀ a b c, d a c ≤ d a b + d b c) } where
  toFun inst :=
    let _ := inst
    ⟨fun a b ↦ (a ⟶[LawvereQuantale] b).toENNReal,
      ⟨fun a ↦ by
        have h : (1 : LawvereQuantale) ≤ (a ⟶[LawvereQuantale] a) :=
          one_le_eHom_self LawvereQuantale a
        exact le_antisymm (LawvereQuantale.le_iff.mp h) zero_le,
        fun a b c ↦ LawvereQuantale.le_iff.mp (eHom_mul_eHom_le LawvereQuantale a b c)⟩⟩
  invFun d :=
    ofQuantaleHom (fun a b ↦ ⟨d.1 a b⟩)
      (fun a ↦ LawvereQuantale.le_iff.mpr (le_of_eq (d.2.1 a)))
      (fun a b c ↦ LawvereQuantale.le_iff.mpr (d.2.2 a b c))
  left_inv inst :=
    enrichedCategory_eq_of_hom (fun _ _ ↦ inferInstance) fun _ _ ↦ rfl
  right_inv _ := rfl

/-- Example 2.2(4): `LawvereQuantale`-functors coincide with non-expanding maps (`L426`). -/
noncomputable def lawvereFunctorEquivNonexpanding (A : Type u₁) (B : Type u₂)
    [EnrichedCategory LawvereQuantale A] [EnrichedCategory LawvereQuantale B] :
    EnrichedFunctor LawvereQuantale A B ≃
      { f : A → B // ∀ a₁ a₂ : A, (f a₁ ⟶[LawvereQuantale] f a₂).toENNReal ≤
        (a₁ ⟶[LawvereQuantale] a₂).toENNReal } where
  toFun F := ⟨F.obj, fun a₁ a₂ ↦ LawvereQuantale.le_iff.mp (eHom_le_map F a₁ a₂)⟩
  invFun f := enrichedFunctorMk f.1 fun a₁ a₂ ↦ LawvereQuantale.le_iff.mpr (f.2 a₁ a₂)
  left_inv _ := enrichedFunctor_ext_obj fun _ ↦ rfl
  right_inv _ := rfl

end EnrichedCategoryExamples

section DownsetsAndLukasiewiczExample

/-- Section 2.2 (`L463`): `Downset V A` is skeletal. -/
theorem downset_skeletal (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] :
    Skeletal (ForgetEnrichment V (Downset V A)) :=
  skeletal_forgetEnrichment_enrichedFunctor (V := V) skeletal_forgetEnrichment_self

/-- Section 2.2 (`L459`): for `V = BoolQuantale`, every enriched downset defines a lower set
with respect to `inducedPreorder BoolQuantale A`. -/
theorem downset_bool_isLowerSet {A : Type u} [EnrichedCategory BoolQuantale A]
    (φ : Downset BoolQuantale A) :
    @IsLowerSet A (inducedPreorder BoolQuantale A).toLE { a : A | φ.obj (op a) = ⊤ } := by
  intro b a hab hb
  have hle := downset_map_le φ a b
  have h1 : (1 : BoolQuantale) ≤ a ⟶[BoolQuantale] b := hab
  have h2 : φ.obj (op b) = ⊤ := hb
  rw [h2, (boolQuantale_one_le_iff _).mp h1, boolQuantale_mul_eq_inf, top_inf_eq] at hle
  exact le_antisymm le_top hle

/-- Section 2.2 (`L459`): for `V = BoolQuantale`, `Downset BoolQuantale A` is equivalent to
ordinary lower sets with respect to `inducedPreorder BoolQuantale A`. -/
noncomputable def downsetBoolEquivLowerSet (A : Type u) [EnrichedCategory BoolQuantale A] :
    Downset BoolQuantale A ≃
      { S : Set A // @IsLowerSet A (inducedPreorder BoolQuantale A).toLE S } where
  toFun φ := ⟨{ a : A | φ.obj (op a) = ⊤ }, downset_bool_isLowerSet φ⟩
  invFun S :=
    let _ := Classical.decPred (· ∈ S.1)
    mkDownset BoolQuantale (fun a ↦ if a ∈ S.1 then ⊤ else ⊥) fun a b ↦ by
      by_cases hb : b ∈ S.1
      · simp only [hb, ↓reduceIte]
        rcases boolQuantale_eq_top_or_bot (a ⟶[BoolQuantale] b) with htop | hbot
        · have hab : @LE.le A (inducedPreorder BoolQuantale A).toLE a b :=
            (boolQuantale_one_le_iff _).mpr htop
          have ha : a ∈ S.1 := S.2 hab hb
          simp only [ha, ↓reduceIte]
          exact le_top
        · rw [hbot, Quantale.bot_mul]; exact bot_le
      · simp only [hb, ↓reduceIte, Quantale.mul_bot, bot_le]
  left_inv φ := enrichedFunctor_ext_obj fun x ↦ by
    rw [← op_unop x, mkDownset_obj]
    change (@ite BoolQuantale (φ.obj (op x.unop) = ⊤) (Classical.dec _) ⊤ ⊥) = φ.obj (op x.unop)
    rcases boolQuantale_eq_top_or_bot (φ.obj (op x.unop)) with htop | hbot
    · simp only [htop, ↓reduceIte]
    · split_ifs with h
      · exact False.elim (by
          have htb := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool))
            (h.symm.trans hbot)
          cases htb)
      · exact hbot.symm
  right_inv S := Subtype.ext (Set.ext fun a ↦ by
    change (mkDownset BoolQuantale (fun x ↦ @ite BoolQuantale (x ∈ S.1)
      (Classical.decPred (· ∈ S.1) x) ⊤ ⊥) _).obj (op a) = ⊤ ↔ a ∈ S.1
    rw [mkDownset_obj]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · refine ⟨fun htb ↦ ?_, False.elim ∘ h⟩
      have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) htb
      cases this)

/-- Section 2.2 (`L474`): Kock–Zöberlein adjunction chain `D y_A ⊣ μ_A ⊣ y_{D A}`. -/
theorem kockZoberlein_chain (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (A : Type u) [EnrichedCategory V A] :
    IsEnrichedAdjunction (downsetMap (yonedaV V A)) (downsetMul V A) ∧
      IsEnrichedAdjunction (downsetMul V A) (yonedaV V (Downset V A)) :=
  ⟨downsetMap_yonedaV_adj_downsetMul V A, downsetMul_adj_yonedaV V A⟩

/-- Section 2.2 (`L494`): over `BoolQuantale`, `downClosure` computes the ordinary down-closure of
the subset `{a | f a = ⊤}`. -/
theorem downClosure_bool_iff {A : Type u} [EnrichedCategory BoolQuantale A]
    (f : A → BoolQuantale) (x : A) :
    (downClosure BoolQuantale f).obj (op x) = ⊤ ↔
      ∃ a : A, @LE.le A (inducedPreorder BoolQuantale A).toLE x a ∧ f a = ⊤ := by
  rw [downClosure_obj, unop_op]
  constructor
  · intro h
    by_contra hno
    have hbot : (⨆ a : A, f a * (x ⟶[BoolQuantale] a)) ≤ ⊥ := by
      refine iSup_le fun a ↦ ?_
      rcases boolQuantale_eq_top_or_bot (f a) with hfa | hfa
      · have hxa_ne : (x ⟶[BoolQuantale] a) ≠ ⊤ := by
          intro htop
          exact hno ⟨a, (boolQuantale_one_le_iff _).mpr htop, hfa⟩
        rcases boolQuantale_eq_top_or_bot (x ⟶[BoolQuantale] a) with hxa | hxa
        · exact absurd hxa hxa_ne
        · rw [hxa, boolQuantale_mul_eq_inf, inf_bot_eq]
      · rw [hfa, boolQuantale_mul_eq_inf, bot_inf_eq]
    have htb : (⊤ : BoolQuantale) = ⊥ := le_antisymm (h.symm.trans_le hbot) bot_le
    have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) htb
    cases this
  · rintro ⟨a, hxa, hfa⟩
    refine le_antisymm le_top (le_iSup_of_le a ?_)
    have hxat : (x ⟶[BoolQuantale] a) = ⊤ := (boolQuantale_one_le_iff _).mp hxa
    rw [hfa, hxat, boolQuantale_mul_eq_inf, top_inf_eq]

/-- Characteristic `V`-subset of `{1/2}` in `Lukasiewicz3` (Example 2.3, L500–501). -/
def lukasiewiczSingleton (x : Lukasiewicz3) : Lukasiewicz3 :=
  if x.val = 1 then ⟨2⟩ else ⟨0⟩

/-- Example 2.3 (L508–515): exact evaluation table of `lukasiewiczSingleton^↓` on
`Lukasiewicz3`: `(0 ↦ 1, 1/2 ↦ 1, 1 ↦ 1/2)`, contrasting with ordinary down-closure `{0, 1/2}`
which vanishes at `1`. -/
theorem lukasiewiczSingleton_downClosure_table :
    let _ := MonoidalClosed.enrichedCategorySelf Lukasiewicz3
    let φ := downClosure Lukasiewicz3 lukasiewiczSingleton
    φ.obj (op ⟨0⟩) = ⟨2⟩ ∧ φ.obj (op ⟨1⟩) = ⟨2⟩ ∧ φ.obj (op ⟨2⟩) = ⟨1⟩ := by
  let _ := MonoidalClosed.enrichedCategorySelf Lukasiewicz3
  have htable : ∀ x : Lukasiewicz3,
      (downClosure Lukasiewicz3 lukasiewiczSingleton).obj (op x) = x ⇨ᵣ ⟨1⟩ := by
    intro x
    rw [downClosure_obj, unop_op]
    simp_rw [self_hom_eq_rightMulResiduation]
    apply le_antisymm
    · refine iSup_le fun a ↦ ?_
      rcases a with ⟨a⟩
      fin_cases a
      · change lukasiewiczSingleton ⟨0⟩ * (x ⇨ᵣ (⟨0⟩ : Lukasiewicz3)) ≤ x ⇨ᵣ ⟨1⟩
        simp only [lukasiewiczSingleton, show ¬ ((0 : Fin 3) = 1) by decide, ↓reduceIte,
          show (⟨0⟩ : Lukasiewicz3) = ⊥ from rfl, Quantale.bot_mul]
        exact bot_le
      · change lukasiewiczSingleton ⟨1⟩ * (x ⇨ᵣ (⟨1⟩ : Lukasiewicz3)) ≤ x ⇨ᵣ ⟨1⟩
        simp only [lukasiewiczSingleton, ↓reduceIte, show (⟨2⟩ : Lukasiewicz3) = 1 from rfl,
          one_mul, le_rfl]
      · change lukasiewiczSingleton ⟨2⟩ * (x ⇨ᵣ (⟨2⟩ : Lukasiewicz3)) ≤ x ⇨ᵣ ⟨1⟩
        simp only [lukasiewiczSingleton, show ¬ ((2 : Fin 3) = 1) by decide, ↓reduceIte,
          show (⟨0⟩ : Lukasiewicz3) = ⊥ from rfl, Quantale.bot_mul]
        exact bot_le
    · refine le_iSup_of_le ⟨1⟩ ?_
      change x ⇨ᵣ ⟨1⟩ ≤ lukasiewiczSingleton ⟨1⟩ * (x ⇨ᵣ (⟨1⟩ : Lukasiewicz3))
      simp only [lukasiewiczSingleton, ↓reduceIte, show (⟨2⟩ : Lukasiewicz3) = 1 from rfl,
        one_mul, le_rfl]
  refine ⟨?_, ?_, ?_⟩
  · rw [htable, Lukasiewicz3.rightMulResiduation_eq]; ext; decide
  · rw [htable, Lukasiewicz3.rightMulResiduation_eq]; ext; decide
  · rw [htable, Lukasiewicz3.rightMulResiduation_eq]; ext; decide

end DownsetsAndLukasiewiczExample

section WeightedColimitsUnitTerminalAndEq8

/-- The unit `V`-category `1` (`main.tex:556–559`) with a single object and `Hom () () = 1`. -/
inductive UnitCat (V : Type v) : Type
  /-- Unique object of `UnitCat V`. -/
  | unit : UnitCat V

instance (V : Type v) : DecidableEq (UnitCat V)
  | .unit, .unit => isTrue rfl

instance (V : Type v) : Unique (UnitCat V) where
  default := .unit
  uniq := fun .unit ↦ rfl

/-- `V`-category structure on `UnitCat V` with `Hom _ _ = 1`. -/
@[expose, instance_reducible]
def instEnrichedCategoryUnitCat (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V] :
    EnrichedCategory V (UnitCat V) :=
  ofQuantaleHom (fun _ _ ↦ (1 : V)) (fun _ ↦ le_rfl) fun _ _ _ ↦ (one_mul (1 : V)).le

attribute [scoped instance] instEnrichedCategoryUnitCat

@[simp]
lemma unitCat_hom_eq_one {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (x y : UnitCat V) : (x ⟶[V] y) = (1 : V) := by rfl

/-- Weight `UnitCat Vᵒᵖ → V` constantly equal to `v : V` (Example 2.4(1), L559). -/
def unitWeight {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V] (v : V) :
    EnrichedFunctor V (UnitCat V)ᵒᵖ V :=
  enrichedFunctorMk (fun _ ↦ v) fun x y ↦ by
    rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff]
    change v * (y.unop ⟶[V] x.unop) ≤ v
    rw [unitCat_hom_eq_one, mul_one]

@[simp]
lemma unitWeight_obj {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V] (v : V)
    (x : (UnitCat V)ᵒᵖ) : (unitWeight v).obj x = v := by rfl

/-- Diagram `UnitCat V → A` picking out an object `a : A` (Example 2.4(1), L559). -/
def unitDiagram {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V] {A : Type u}
    [EnrichedCategory V A] (a : A) : EnrichedFunctor V (UnitCat V) A :=
  enrichedFunctorMk (fun _ ↦ a) fun _ _ ↦ by
    rw [unitCat_hom_eq_one]; exact one_le_eHom_self V a

@[simp]
lemma unitDiagram_obj {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V] {A : Type u}
    [EnrichedCategory V A] (a : A) (x : UnitCat V) : (unitDiagram (V := V) a).obj x = a := by rfl

/-- Example 2.4(1) (`L556–563`): weighted colimits over `UnitCat V` coincide with enriched
tensors `v * a`. -/
theorem unitCat_isEnrichedTensor_iff {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u} [EnrichedCategory V A] (v : V) (a c : A) :
    IsWeightedColimit (unitWeight v) (unitDiagram (V := V) a) c ↔ IsEnrichedTensor V v a c := by
  rw [isWeightedColimit_iff, isEnrichedTensor_iff]
  refine forall_congr' fun b ↦ ?_
  simp only [unitWeight_obj, unitDiagram_obj, iInf_unique]

/-- Constant conical weight `(DiscreteV K)ᵒᵖ → V` taking value `1` unconditionally for any
quantale `V` (Example 2.4(2) and Remark 2.5). -/
noncomputable def conicalDiscreteWeight (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] (K : Type u) : EnrichedFunctor V (DiscreteV K)ᵒᵖ V :=
  enrichedFunctorMk (fun _ ↦ (1 : V)) fun x y ↦ by
    rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, one_mul]
    by_cases h : y.unop = x.unop
    · rcases x with ⟨x⟩; rcases y with ⟨y⟩
      dsimp only [unop_op] at h
      subst h
      change (y ⟶[V] y) ≤ 1
      rw [discreteV_hom_self]
    · change (y.unop ⟶[V] x.unop) ≤ 1
      rw [discreteV_hom_ne h]
      exact bot_le

@[simp]
lemma conicalDiscreteWeight_obj (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (K : Type u) (x : (DiscreteV K)ᵒᵖ) : (conicalDiscreteWeight V K).obj x = 1 := by rfl

/-- Constant conical weight `Kᵒᵖ → V` taking value `1` whenever `(x ⟶[V] y) ≤ 1` (e.g.
integral quantales or discrete `V`-categories). -/
def conicalWeight (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (K : Type u) [EnrichedCategory V K] (hK : ∀ x y : K, (x ⟶[V] y) ≤ 1) :
    EnrichedFunctor V Kᵒᵖ V :=
  enrichedFunctorMk (fun _ ↦ (1 : V)) fun x y ↦ by
    rw [self_hom_eq_rightMulResiduation, Quantale.le_rightMulResiduation_iff, one_mul]
    exact hK y.unop x.unop

@[simp]
lemma conicalWeight_obj (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (K : Type u) [EnrichedCategory V K] (hK : ∀ x y : K, (x ⟶[V] y) ≤ 1) (x : Kᵒᵖ) :
    (conicalWeight V K hK).obj x = 1 := by rfl

/-- Example 2.4(2) (`L566–570`): a conical colimit of `f : K → A` (weighted by `φ` constantly `1`)
satisfies `(c ⟶[V] a) = ⨅ k, (f k ⟶[V] a)` and is a least upper bound of `Set.range f.obj` in
`inducedPreorder V A`. -/
theorem conical_colimit_char {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {K : Type u₁} [EnrichedCategory V K] {A : Type u₂} [EnrichedCategory V A]
    {φ : EnrichedFunctor V Kᵒᵖ V} (hφ : ∀ k : K, φ.obj (op k) = 1)
    (f : EnrichedFunctor V K A) (c : A) :
    (IsWeightedColimit φ f c ↔
        ∀ a : A, (c ⟶[V] a) = ⨅ k : K, (f.obj k ⟶[V] a)) ∧
      (IsWeightedColimit φ f c →
        @IsLUB A (inducedPreorder V A).toLE (Set.range f.obj) c) := by
  refine ⟨?_, fun hc ↦ hc.conical_isLUB hφ⟩
  rw [isWeightedColimit_iff]
  refine forall_congr' fun a ↦ ?_
  simp_rw [hφ, Quantale.one_rightMulResiduation]

/-- **Repaired Eq. `(8)` (`eq:vinf`, `main.tex:668`)**: for any `QuantaleModule V A` (any skeletal
cocomplete `V`-category), `(⨆ i, v i) ▷ a = ⨅ i, (v i ▷ a)`. -/
theorem eq8_repaired_isQuantaleModule {V : Type v} {A : Type u} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] [CompleteLattice A] [QuantaleModule V A] {ι : Sort*} (v : ι → V) (a : A) :
    QuantaleModule.cotensor V (⨆ i, v i) a = ⨅ i, QuantaleModule.cotensor V (v i) a :=
  QuantaleModule.iSup_cotensor v a

/-- **Counterexample to literal Eq. `(8)` (`main.tex:668`)**: the source prints
`(⋁_i v_i) * a = ⋀_i (v_i ▷ a)` with tensor `*` instead of cotensor `▷` on the LHS; over
`BoolQuantale` (`I = Unit`, `v _ = ⊥`, `a = ⊤`), LHS is `⊥` while RHS is `⊤`. -/
theorem eq8_literal_typo_counterexample :
    let _ := quantaleModuleSelf BoolQuantale
    QuantaleModule.tensor (⨆ _ : Unit, (⊥ : BoolQuantale)) (⊤ : BoolQuantale) ≠
      ⨅ _ : Unit, QuantaleModule.cotensor BoolQuantale (⊥ : BoolQuantale) (⊤ : BoolQuantale) := by
  intro _ h
  have hL : QuantaleModule.tensor (⨆ _ : Unit, (⊥ : BoolQuantale)) (⊤ : BoolQuantale) = ⊥ := by
    rw [iSup_const, quantaleModuleSelf_tensor, Quantale.bot_mul]
  have hR : (⨅ _ : Unit, QuantaleModule.cotensor BoolQuantale (⊥ : BoolQuantale)
      (⊤ : BoolQuantale)) = ⊤ := by
    rw [iInf_const, quantaleModuleSelf_cotensor, Quantale.bot_rightMulResiduation]
  have hbot_top : (⊥ : BoolQuantale) = ⊤ := hL.symm.trans (h.trans hR)
  have := congrArg (MultiplicativeLattice.OfFrame.orderIso (L := Bool)) hbot_top
  cases this

/-- **Erratum 2 (`main.tex:556–559, 713, 811`)**: `UnitCat V` (`Hom () () = 1`) is cocomplete
if and only if `V` is integral (`1 = ⊤`). -/
theorem unitCat_isEnrichedCocomplete_iff_isIntegral (V : Type v) [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] :
    IsEnrichedCocomplete V (UnitCat V) ↔ MultiplicativeLattice.IsIntegral V := by
  constructor
  · intro ⟨hsup⟩
    let φ : Downset V (UnitCat V) :=
      mkDownset V (fun _ ↦ (⊤ : V)) fun _ _ ↦ by
        rw [unitCat_hom_eq_one, one_mul]
    rcases hsup φ with ⟨_, hs⟩
    rw [isEnrichedSup_iff] at hs
    have h0 := hs default
    rw [unitCat_hom_eq_one, downset_hom_eq_iInf, iInf_unique] at h0
    simp only [yonedaV_obj_obj, unitCat_hom_eq_one] at h0
    change (1 : V) = (mkDownset V (fun _ ↦ (⊤ : V)) _).obj (op default) ⇨ᵣ 1 at h0
    rw [mkDownset_obj] at h0
    have htop_le : (⊤ : V) ≤ 1 :=
      one_le_rightMulResiduation_iff.mp (le_of_eq h0)
    exact ⟨le_antisymm le_top htop_le⟩
  · intro ⟨h1⟩
    refine ⟨fun φ ↦ ⟨.unit, ?_⟩⟩
    rw [isEnrichedSup_iff]
    intro _
    rw [unitCat_hom_eq_one, downset_hom_eq_iInf, iInf_unique]
    simp only [yonedaV_obj_obj, unitCat_hom_eq_one]
    rw [h1, Quantale.rightMulResiduation_top]

/-- Concrete witness for Erratum 2: over `Sugihara3` (which is non-integral since `1 = 1/2 ≠ ⊤`),
`UnitCat Sugihara3` is NOT cocomplete. -/
theorem unitCat_sugihara3_not_cocomplete : ¬ IsEnrichedCocomplete Sugihara3 (UnitCat Sugihara3) :=
  fun h ↦ Sugihara3.not_isIntegral
    ((unitCat_isEnrichedCocomplete_iff_isIntegral Sugihara3).mp h)

/-- The terminal `V`-category `1_⊤ = [d ∅, V]` (`main.tex:718`) with one object and
`Hom _ _ = ⊤`. -/
abbrev TerminalCat (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V] : Type v :=
  EnrichedFunctor V (DiscreteV PEmpty) V

/-- `TerminalCat V` has a unique object. -/
theorem terminalCat_unique (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] : Nonempty (Unique (TerminalCat V)) :=
  ⟨{ default := enrichedFunctorMk (fun x ↦ PEmpty.elim x.of) fun x _ ↦ PEmpty.elim x.of
     uniq _ := enrichedFunctor_ext_obj fun x ↦ PEmpty.elim x.of }⟩

/-- In `TerminalCat V`, the unique hom-object equals `⊤`. -/
theorem terminalCat_hom_eq_top (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    (x y : TerminalCat V) : (x ⟶[V] y) = ⊤ := by
  have : IsEmpty (DiscreteV PEmpty) := ⟨fun x ↦ PEmpty.elim x.of⟩
  rw [enrichedFunctor_hom_eq_iInf]
  exact iInf_of_empty fun z : DiscreteV PEmpty ↦ EnrichedCategory.Hom (x.obj z) (y.obj z)

/-- Example 2.8 footnote (`L718`): `TerminalCat V` (`1_⊤`) is always cocomplete (and skeletal). -/
theorem terminalCat_isEnrichedCocomplete (V : Type v) [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] : IsEnrichedCocomplete V (TerminalCat V) :=
  instIsEnrichedCocompleteEnrichedFunctorSelf

/-- `TerminalCat V` is always skeletal. -/
theorem terminalCat_skeletal (V : Type v) [CommMonoid V] [CompleteLattice V] [IsQuantale V] :
    Skeletal (ForgetEnrichment V (TerminalCat V)) :=
  skeletal_forgetEnrichment_enrichedFunctor (V := V) skeletal_forgetEnrichment_self

end WeightedColimitsUnitTerminalAndEq8

section FreeCocompletionAndIsbellTightSpan

/-- Example 2.8(2) (`L716`): canonical cocontinuous extension `f_! : Downset V A → B` along
`yonedaV V A` of a `V`-functor `f : A → B` into a cocomplete `V`-category `B`. -/
noncomputable def freeCocontinuousLift {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    [IsEnrichedCocomplete V B] (f : EnrichedFunctor V A B) :
    EnrichedFunctor V (Downset V A) B :=
  (downsetMap f).comp V (supV V B)

@[simp]
lemma freeCocontinuousLift_obj {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    [IsEnrichedCocomplete V B] (f : EnrichedFunctor V A B) (φ : Downset V A) :
    (freeCocontinuousLift f).obj φ = (supV V B).obj ((downsetMap f).obj φ) := by rfl

/-- Universal property (`L716`): `freeCocontinuousLift f` extends `f` along `y_A` when `B` is
skeletal. -/
theorem freeCocontinuousLift_comp_yonedaV {V : Type v} [CommMonoid V] [CompleteLattice V]
    [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    (f : EnrichedFunctor V A B) :
    (yonedaV V A).comp V (freeCocontinuousLift f) = f := by
  refine enrichedFunctor_ext_obj fun a ↦ ?_
  simp only [EnrichedFunctor.comp_obj, freeCocontinuousLift_obj]
  have hsup : IsEnrichedSup V ((downsetMap f).obj ((yonedaV V A).obj a)) (f.obj a) := by
    have hdown : (downsetMap f).obj ((yonedaV V A).obj a) = (yonedaV V B).obj (f.obj a) := by
      refine enrichedFunctor_ext_obj fun b ↦ ?_
      simp only [downsetMap_obj_obj, yonedaV_obj_obj]
      apply le_antisymm
      · refine iSup_le fun x ↦ ?_
        exact (mul_le_mul_right (eHom_le_map f x a) _).trans
          (eHom_mul_eHom_le V b.unop (f.obj x) (f.obj a))
      · refine le_iSup_of_le a ?_
        calc
          (b.unop ⟶[V] f.obj a) = (b.unop ⟶[V] f.obj a) * 1 := (mul_one _).symm
          _ ≤ (b.unop ⟶[V] f.obj a) * (a ⟶[V] a) :=
            mul_le_mul_right (one_le_eHom_self V a) _
    rw [hdown, isEnrichedSup_iff]
    intro y
    rw [yonedaV_hom_yonedaV_eq]
  exact (supV_spec V B _).unique hB hsup

/-- `freeCocontinuousLift f` has right adjoint `b ↦ (a ↦ (f a ⟶[V] b))` and is therefore
cocontinuous (`L716`). -/
theorem freeCocontinuousLift_isEnrichedCocontinuous {V : Type v} [CommMonoid V]
    [CompleteLattice V] [IsQuantale V] {A : Type u₁} [EnrichedCategory V A] {B : Type u₂}
    [EnrichedCategory V B] [IsEnrichedCocomplete V B] (f : EnrichedFunctor V A B) :
    IsEnrichedCocontinuous (freeCocontinuousLift f) := by
  let R : EnrichedFunctor V B (Downset V A) :=
    enrichedFunctorMk
      (fun b ↦ mkDownset V (fun a ↦ f.obj a ⟶[V] b) fun a₁ a₂ ↦
        (mul_le_mul_left (eHom_le_map f a₁ a₂) _).trans
          (eHom_mul_eHom_le V (f.obj a₁) (f.obj a₂) b))
      fun b₁ b₂ ↦ by
        rw [downset_hom_eq_iInf]
        refine le_iInf fun a ↦ ?_
        simp only [mkDownset_obj]
        rw [Quantale.le_rightMulResiduation_iff]
        exact eHom_mul_eHom_le V (f.obj a) b₁ b₂
  have hadj : IsEnrichedAdjunction (freeCocontinuousLift f) R := by
    rw [isEnrichedAdjunction_iff]
    intro φ b
    have hs := (isEnrichedSup_iff _ _).mp (supV_spec V B ((downsetMap f).obj φ)) b
    rw [freeCocontinuousLift_obj, hs, downset_hom_eq_iInf]
    simp only [downsetMap_obj_obj, yonedaV_obj_obj]
    calc
      (⨅ y : B, (⨆ a : A, (y ⟶[V] f.obj a) * φ.obj (op a)) ⇨ᵣ (y ⟶[V] b))
          = ⨅ y : B, ⨅ a : A, ((y ⟶[V] f.obj a) * φ.obj (op a)) ⇨ᵣ (y ⟶[V] b) := by
            simp_rw [iSup_rightMulResiduation]
      _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ (⨅ y : B, (y ⟶[V] f.obj a) ⇨ᵣ (y ⟶[V] b)) := by
            rw [iInf_comm]
            refine iInf_congr fun a ↦ ?_
            rw [rightMulResiduation_iInf]
            refine iInf_congr fun y ↦ ?_
            exact (Quantale.rightMulResiduation_rightMulResiduation _ _ _).symm
      _ = ⨅ a : A, φ.obj (op a) ⇨ᵣ (f.obj a ⟶[V] b) := by
            refine iInf_congr fun a ↦ congrArg (φ.obj (op a) ⇨ᵣ ·) (le_antisymm ?_ ?_)
            · calc
                (⨅ y : B, (y ⟶[V] f.obj a) ⇨ᵣ (y ⟶[V] b))
                    ≤ (f.obj a ⟶[V] f.obj a) ⇨ᵣ (f.obj a ⟶[V] b) := iInf_le _ (f.obj a)
                _ ≤ 1 ⇨ᵣ (f.obj a ⟶[V] b) :=
                    rightMulResiduation_mono_left (one_le_eHom_self V (f.obj a)) _
                _ = (f.obj a ⟶[V] b) := Quantale.one_rightMulResiduation _
            · refine le_iInf fun y ↦ ?_
              rw [Quantale.le_rightMulResiduation_iff]
              exact eHom_mul_eHom_le V y (f.obj a) b
      _ = (φ ⟶[V] R.obj b) := by
            rw [downset_hom_eq_iInf]
            simp only [R, enrichedFunctorMk_obj, mkDownset_obj]
  exact hadj.isEnrichedCocontinuous

/-- Uniqueness of the cocontinuous extension `Downset V A → B` along `yonedaV V A` (`L716`). -/
theorem freeCocontinuousLift_unique {V : Type v} [CommMonoid V] [CompleteLattice V] [IsQuantale V]
    {A : Type u₁} [EnrichedCategory V A] {B : Type u₂} [EnrichedCategory V B]
    [IsEnrichedCocomplete V B] (hB : Skeletal (ForgetEnrichment V B))
    {f : EnrichedFunctor V A B} {F : EnrichedFunctor V (Downset V A) B}
    (hF : IsEnrichedCocontinuous F) (hcomp : (yonedaV V A).comp V F = f) :
    F = freeCocontinuousLift f := by
  refine enrichedFunctor_ext_obj fun φ ↦ ?_
  have h1 : IsEnrichedSup V ((downsetMap (yonedaV V A)).obj φ) φ := by
    rw [isEnrichedSup_iff]
    intro ψ
    rw [(isEnrichedAdjunction_iff V (downsetMap (yonedaV V A)) (downsetMul V A)).mp
        (downsetMap_yonedaV_adj_downsetMul V A) φ ((yonedaV V (Downset V A)).obj ψ),
      ← supV_downset_eq_downsetMul, supV_yonedaV V (Downset V A) (downset_skeletal V A) ψ]
  have hsup_eq : (supV V (Downset V A)).obj ((downsetMap (yonedaV V A)).obj φ) = φ :=
    (supV_spec V (Downset V A) _).unique (downset_skeletal V A) h1
  have hcomp_obj :
      (downsetMap F).obj ((downsetMap (yonedaV V A)).obj φ) =
        (downsetMap ((yonedaV V A).comp V F)).obj φ := by
    rw [downsetMap_comp]; rfl
  calc
    F.obj φ = F.obj ((supV V (Downset V A)).obj ((downsetMap (yonedaV V A)).obj φ)) := by
        rw [hsup_eq]
    _ = (supV V B).obj ((downsetMap F).obj ((downsetMap (yonedaV V A)).obj φ)) :=
        hF.map_supV hB _
    _ = (supV V B).obj ((downsetMap ((yonedaV V A).comp V F)).obj φ) := by
        rw [hcomp_obj]
    _ = (freeCocontinuousLift f).obj φ := by
        rw [hcomp, freeCocontinuousLift_obj]

/-- Example 2.8(3) (`L762`): over `LawvereQuantale`, a `V`-downset `φ` belongs to the Isbell
completion (tight span) iff its distance values satisfy the extremal fixed-point identity
`φ(a) = sup_{b} (d(a, b) - sup_{c} (d(c, b) - φ(c)))`. -/
theorem isbellCompletion_lawvere_iff {A : Type u} [EnrichedCategory LawvereQuantale A]
    (φ : Downset LawvereQuantale A) :
    (isbellLower LawvereQuantale A).obj ((isbellUpper LawvereQuantale A).obj φ) = φ ↔
      ∀ a : A, (φ.obj (op a)).toENNReal =
        ⨆ b : A, (a ⟶[LawvereQuantale] b).toENNReal -
          ⨆ c : A, (c ⟶[LawvereQuantale] b).toENNReal - (φ.obj (op c)).toENNReal := by
  constructor
  · intro h a
    have ha := congrArg (fun ψ : Downset LawvereQuantale A ↦ (ψ.obj (op a)).toENNReal) h
    simp only [isbellLower_obj_obj, isbellUpper_obj_unop_obj,
      LawvereQuantale.rightMulResiduation_eq, LawvereQuantale.iInf_toENNReal] at ha
    exact ha.symm
  · intro h
    refine enrichedFunctor_ext_obj fun x ↦ LawvereQuantale.ext ?_
    rw [← op_unop x, isbellLower_obj_obj]
    simp only [isbellUpper_obj_unop_obj, LawvereQuantale.rightMulResiduation_eq,
      LawvereQuantale.iInf_toENNReal]
    exact (h x.unop).symm

end FreeCocompletionAndIsbellTightSpan

end Papers.arxiv_2112_13290
