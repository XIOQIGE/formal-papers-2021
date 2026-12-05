module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Protasov, "Linearly ordered coarse
   spaces", arXiv:2110.01377 (v1), https://arxiv.org/abs/2110.01377. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_01377.Defs

/-!
# Linearly Ordered Coarse Spaces: Ends and Coarse Selectors

This module formalizes, under standard Lean axioms, right and left `E`-ends, Theorem 3, Example 5,
and the counterexamples to the literal `A \ E[x]` definition from Section 4 of Igor Protasov,
*Linearly ordered coarse spaces* (`arXiv:2110.01377v1`).

Given a coarse space `X` equipped with a linear order, we define right and left `E`-ends
(`Papers.arxiv_2110_01377.IsRightEnd`, `Papers.arxiv_2110_01377.IsLeftEnd`), prove that
greatest and least elements are always `E`-ends for reflexive relations
(`isRightEnd_of_isGreatest`, `isLeftEnd_of_isLeast`), establish Theorem 3
(`isSelector_of_forall_isRightEnd`, `hasSelector_of_forall_exists_isRightEnd`) together with its
left-end dual (`isSelector_of_forall_isLeftEnd`, `hasSelector_of_forall_exists_isLeftEnd`),
formalize Example 5 on the minimal locally convex discrete coarse space `minLocallyConvexCoarse`
(`isRightEnd_id_union_prod_iff_isGreatest`,
`hasRightEnd_id_union_prod_iff_minLocallyConvexCoarse`,
`not_hasRightEnd_Ioo_real_minLocallyConvexCoarse`, `example5_sharpness_Ioo_subset_Icc`), and prove
counterexamples to the literal `A \ E[x]` definition (`IsRightEndLiteral`,
`example5_fails_isRightEndLiteral`, `theorem3_proof_fails_isRightEndLiteral`).

## Main declarations

- `Papers.arxiv_2110_01377.IsRightEnd`, `Papers.arxiv_2110_01377.IsLeftEnd`,
  `Papers.arxiv_2110_01377.HasRightEnd`, `Papers.arxiv_2110_01377.HasLeftEnd`,
  `Papers.arxiv_2110_01377.isRightEnd_of_isGreatest`,
  `Papers.arxiv_2110_01377.isLeftEnd_of_isLeast`.
- `Papers.arxiv_2110_01377.isSelector_of_forall_isRightEnd`,
  `Papers.arxiv_2110_01377.isSelector_of_forall_isLeftEnd`,
  `Papers.arxiv_2110_01377.hasSelector_of_forall_exists_isRightEnd`,
  `Papers.arxiv_2110_01377.hasSelector_of_forall_exists_isLeftEnd`.
- `Papers.arxiv_2110_01377.isRightEnd_id_union_prod_iff_isGreatest`,
  `Papers.arxiv_2110_01377.hasRightEnd_id_union_prod_iff_minLocallyConvexCoarse`,
  `Papers.arxiv_2110_01377.not_hasRightEnd_Ioo_real_minLocallyConvexCoarse`,
  `Papers.arxiv_2110_01377.example5_sharpness_Ioo_subset_Icc`.
- `Papers.arxiv_2110_01377.IsRightEndLiteral`,
  `Papers.arxiv_2110_01377.isRightEndLiteral_of_isRefl`,
  `Papers.arxiv_2110_01377.example5_fails_isRightEndLiteral`,
  `Papers.arxiv_2110_01377.theorem3_proof_fails_isRightEndLiteral`.

## Source correspondence

- Section 4, right and left `E`-ends (`arXiv:2110.01377v1`, `main.tex`, lines 396–399):
  `IsRightEnd`, `IsLeftEnd`, `HasRightEnd`, `HasLeftEnd`, `isRightEnd_of_isGreatest`,
  `isLeftEnd_of_isLeast`, `hasRightEnd_of_exists_isGreatest`, `hasLeftEnd_of_exists_isLeast`.
- Section 4, Example 5 (`arXiv:2110.01377v1`, `main.tex`, lines 415–419):
  `isRightEnd_id_union_prod_iff_isGreatest`,
  `hasRightEnd_id_union_prod_iff_minLocallyConvexCoarse`,
  `not_hasRightEnd_Ioo_real_minLocallyConvexCoarse`, `example5_sharpness_Ioo_subset_Icc`.
- Section 4, Theorem 3 (`arXiv:2110.01377v1`, `main.tex`, lines 422–441):
  `isSelector_of_forall_isRightEnd`, `isSelector_of_forall_isLeftEnd`,
  `hasSelector_of_forall_exists_isRightEnd`, `hasSelector_of_forall_exists_isLeftEnd`.

## Formalization Notes

- Section 4 (`arXiv:2110.01377v1`, `main.tex`, line 398) defines a right `E`-end `a ∈ A` by the
  condition `x < a` for all `x ∈ A \ E[x]` rather than `x ∈ A \ E[a]`. Under the literal reading
  (`IsRightEndLiteral`), every `a ∈ A` satisfies the condition vacuously whenever `E` is reflexive
  (`isRightEndLiteral_of_isRefl`), refuting both Example 5 (`example5_fails_isRightEndLiteral`)
  and the selector construction in the proof of Theorem 3
  (`theorem3_proof_fails_isRightEndLiteral`).
-/

public section

namespace Papers.arxiv_2110_01377

open CoarseSpace Set
open scoped SetRel

private lemma mem_image_singleton_iff {X : Type*} {E : SetRel X X} {x y : X} :
    y ∈ E.image {x} ↔ (x, y) ∈ E := by
  simp [SetRel.mem_image]

/-! ### 1. Right and Left `E`-Ends -/

section Ends

/-- An element `a ∈ A` is a **right `E`-end** of `A` if every `x ∈ A` outside the `E`-ball
`E.image {a}` satisfies `x < a` (equivalently, every `x ∈ A` with `a ≤ x` belongs to
`E.image {a}`). -/
def IsRightEnd {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {a} → x < a

/-- Definitional unfolding of `IsRightEnd`. -/
theorem isRightEnd_def {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) (a : X) :
    IsRightEnd E A a ↔ a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {a} → x < a :=
  .rfl

/-- Characterization of `IsRightEnd`. -/
@[simp] theorem isRightEnd_iff {X : Type*} [LinearOrder X] {E : SetRel X X} {A : Set X}
    {a : X} :
    IsRightEnd E A a ↔ a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {a} → x < a :=
  .rfl

/-- An element `a ∈ A` is a **left `E`-end** of `A` if every `x ∈ A` outside the `E`-ball
`E.image {a}` satisfies `a < x`. -/
def IsLeftEnd {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {a} → a < x

/-- Definitional unfolding of `IsLeftEnd`. -/
theorem isLeftEnd_def {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) (a : X) :
    IsLeftEnd E A a ↔ a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {a} → a < x :=
  .rfl

/-- Characterization of `IsLeftEnd`. -/
@[simp] theorem isLeftEnd_iff {X : Type*} [LinearOrder X] {E : SetRel X X} {A : Set X}
    {a : X} :
    IsLeftEnd E A a ↔ a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {a} → a < x :=
  .rfl

/-- Predicate asserting that `A` admits a right `E`-end. -/
def HasRightEnd {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) : Prop :=
  ∃ a : X, IsRightEnd E A a

/-- Definitional unfolding of `HasRightEnd`. -/
theorem hasRightEnd_def {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) :
    HasRightEnd E A ↔ ∃ a : X, IsRightEnd E A a :=
  .rfl

/-- Characterization of `HasRightEnd`. -/
@[simp] theorem hasRightEnd_iff {X : Type*} [LinearOrder X] {E : SetRel X X} {A : Set X} :
    HasRightEnd E A ↔ ∃ a : X, IsRightEnd E A a :=
  .rfl

/-- Predicate asserting that `A` admits a left `E`-end. -/
def HasLeftEnd {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) : Prop :=
  ∃ a : X, IsLeftEnd E A a

/-- Definitional unfolding of `HasLeftEnd`. -/
theorem hasLeftEnd_def {X : Type*} [LinearOrder X] (E : SetRel X X) (A : Set X) :
    HasLeftEnd E A ↔ ∃ a : X, IsLeftEnd E A a :=
  .rfl

/-- Characterization of `HasLeftEnd`. -/
@[simp] theorem hasLeftEnd_iff {X : Type*} [LinearOrder X] {E : SetRel X X} {A : Set X} :
    HasLeftEnd E A ↔ ∃ a : X, IsLeftEnd E A a :=
  .rfl

/-- Every right `E`-end `a` satisfies `(a, a) ∈ E`. -/
theorem IsRightEnd.refl_mem {X : Type*} [LinearOrder X] {E : SetRel X X} {A : Set X} {a : X}
    (ha : IsRightEnd E A a) : (a, a) ∈ E := by
  by_contra h
  exact (ha.2 a ha.1 fun hmem ↦ h (mem_image_singleton_iff.mp hmem)).false

/-- Every left `E`-end `a` satisfies `(a, a) ∈ E`. -/
theorem IsLeftEnd.refl_mem {X : Type*} [LinearOrder X] {E : SetRel X X} {A : Set X} {a : X}
    (ha : IsLeftEnd E A a) : (a, a) ∈ E := by
  by_contra h
  exact (ha.2 a ha.1 fun hmem ↦ h (mem_image_singleton_iff.mp hmem)).false

/-- If `a` is the greatest element of `A` and `E` is reflexive, then `a` is a right `E`-end of
`A`. -/
theorem isRightEnd_of_isGreatest {X : Type*} [LinearOrder X] {E : SetRel X X} [E.IsRefl]
    {A : Set X} {a : X} (ha : IsGreatest A a) : IsRightEnd E A a :=
  ⟨ha.1, fun x hx hxE ↦ lt_of_le_of_ne (ha.2 hx) fun hxa ↦ by
    subst hxa
    exact hxE (mem_image_singleton_iff.mpr (E.refl x))⟩

/-- If `a` is the least element of `A` and `E` is reflexive, then `a` is a left `E`-end of `A`. -/
theorem isLeftEnd_of_isLeast {X : Type*} [LinearOrder X] {E : SetRel X X} [E.IsRefl]
    {A : Set X} {a : X} (ha : IsLeast A a) : IsLeftEnd E A a :=
  ⟨ha.1, fun x hx hxE ↦ lt_of_le_of_ne (ha.2 hx) fun hax ↦ by
    subst hax
    exact hxE (mem_image_singleton_iff.mpr (E.refl a))⟩

/-- Any set admitting a greatest element has a right `E`-end for every reflexive relation `E`. -/
theorem hasRightEnd_of_exists_isGreatest {X : Type*} [LinearOrder X] {E : SetRel X X} [E.IsRefl]
    {A : Set X} (h : ∃ a : X, IsGreatest A a) : HasRightEnd E A :=
  let ⟨a, ha⟩ := h
  ⟨a, isRightEnd_of_isGreatest ha⟩

/-- Any set admitting a least element has a left `E`-end for every reflexive relation `E`. -/
theorem hasLeftEnd_of_exists_isLeast {X : Type*} [LinearOrder X] {E : SetRel X X} [E.IsRefl]
    {A : Set X} (h : ∃ a : X, IsLeast A a) : HasLeftEnd E A :=
  let ⟨a, ha⟩ := h
  ⟨a, isLeftEnd_of_isLeast ha⟩

end Ends

/-! ### 2. Coarse Selectors from Uniform `E`-Ends -/

section CoarseSelectors

/-- In an order-compatible linearly ordered coarse space `X`, if `E` is controlled and `f : ℱ → X`
chooses a right `E`-end of each `A ∈ ℱ`, then `f` is a coarse selector on `ℱ`. -/
theorem isSelector_of_forall_isRightEnd {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] {E : SetRel X X} (hE : IsControlled E) {ℱ : Set (Hyperballean X)}
    {f : ℱ → X} (hf_end : ∀ A : ℱ, IsRightEnd E (A.1 : Set X) (f A)) : IsSelector ℱ f := by
  refine isSelector_iff_forall_controlled.mpr ⟨fun K hK ↦ ?_, fun A ↦ (hf_end A).1⟩
  obtain ⟨H, hH_ctrl, hKH, hH_refl, hH_symm, hH_ord⟩ :=
    IsOrderCompatible.exists_symm_refl_ordConnected hK
  have hbound : IsControlled (H ∪ (E ○ H) ∪ (E ○ H).inv) :=
    (hH_ctrl.union (hE.comp hH_ctrl)).union (hE.comp hH_ctrl).inv
  refine hbound.mono ?_
  have step : ∀ U V : ℱ, (U.1, V.1) ∈ expRel H → f U ≤ f V →
      (f U, f V) ∈ H ∪ (E ○ H) := by
    intro U V hUV hle
    obtain ⟨y, hyU, hyV⟩ := (mem_expRel_iff.mp hUV).2 (hf_end V).1
    rcases lt_or_ge y (f U) with hy_lt | hfy_le
    · have hy_ball : y ∈ H.image {f V} :=
        mem_image_singleton_iff.mpr (hH_symm.symm y (f V) hyV)
      have hfV_ball : f V ∈ H.image {f V} := mem_image_singleton_iff.mpr (hH_refl.refl (f V))
      have hfU_ball : f U ∈ H.image {f V} :=
        (hH_ord (f V)).out hy_ball hfV_ball ⟨hy_lt.le, hle⟩
      exact Or.inl (hH_symm.symm (f V) (f U) (mem_image_singleton_iff.mp hfU_ball))
    · have hyE : y ∈ E.image {f U} := by
        by_contra hy_not
        exact ((hf_end U).2 y hyU hy_not).not_ge hfy_le
      exact Or.inr ⟨y, mem_image_singleton_iff.mp hyE, hyV⟩
  rintro _ ⟨⟨Y, Z⟩, hYZ, rfl⟩
  have hYZ_H : (Y.1, Z.1) ∈ expRel H := expRel_mono hKH hYZ
  dsimp only [Prod.map_apply]
  rcases le_total (f Y) (f Z) with hle | hle
  · rcases step Y Z hYZ_H hle with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  · have hZY_H : (Z.1, Y.1) ∈ expRel H := (isSymm_expRel H).symm Y.1 Z.1 hYZ_H
    rcases step Z Y hZY_H hle with h | h
    · exact Or.inl (Or.inl (hH_symm.symm (f Z) (f Y) h))
    · exact Or.inr h

/-- In an order-compatible linearly ordered coarse space `X`, if `E` is controlled and every
`A ∈ ℱ` admits a right `E`-end, then `ℱ` admits a coarse selector. -/
theorem hasSelector_of_forall_exists_isRightEnd {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] {E : SetRel X X} (hE : IsControlled E) {ℱ : Set (Hyperballean X)}
    (hEnd : ∀ A ∈ ℱ, ∃ a : X, IsRightEnd E (A : Set X) a) : HasSelector ℱ := by
  classical
  exact ⟨fun A ↦ (hEnd A.1 A.2).choose,
    isSelector_of_forall_isRightEnd hE fun A ↦ (hEnd A.1 A.2).choose_spec⟩

/-- In an order-compatible linearly ordered coarse space `X`, if `E` is controlled and `f : ℱ → X`
chooses a left `E`-end of each `A ∈ ℱ`, then `f` is a coarse selector on `ℱ`. -/
theorem isSelector_of_forall_isLeftEnd {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] {E : SetRel X X} (hE : IsControlled E) {ℱ : Set (Hyperballean X)}
    {f : ℱ → X} (hf_end : ∀ A : ℱ, IsLeftEnd E (A.1 : Set X) (f A)) : IsSelector ℱ f := by
  refine isSelector_iff_forall_controlled.mpr ⟨fun K hK ↦ ?_, fun A ↦ (hf_end A).1⟩
  obtain ⟨H, hH_ctrl, hKH, hH_refl, hH_symm, hH_ord⟩ :=
    IsOrderCompatible.exists_symm_refl_ordConnected hK
  have hbound : IsControlled (H ∪ (E ○ H) ∪ (E ○ H).inv) :=
    (hH_ctrl.union (hE.comp hH_ctrl)).union (hE.comp hH_ctrl).inv
  refine hbound.mono ?_
  have step : ∀ U V : ℱ, (U.1, V.1) ∈ expRel H → f U ≤ f V →
      (f U, f V) ∈ H ∪ (E ○ H).inv := by
    intro U V hUV hle
    obtain ⟨v, hvV, hvU⟩ := (mem_expRel_iff.mp hUV).1 (hf_end U).1
    rcases lt_or_ge (f V) v with hfV_lt | hv_le
    · have hfU_ball : f U ∈ H.image {f U} := mem_image_singleton_iff.mpr (hH_refl.refl (f U))
      have hv_ball : v ∈ H.image {f U} :=
        mem_image_singleton_iff.mpr (hH_symm.symm v (f U) hvU)
      have hfV_in : f V ∈ H.image {f U} :=
        (hH_ord (f U)).out hfU_ball hv_ball ⟨hle, hfV_lt.le⟩
      exact Or.inl (mem_image_singleton_iff.mp hfV_in)
    · have hvE : v ∈ E.image {f V} := by
        by_contra hv_not
        exact ((hf_end V).2 v hvV hv_not).not_ge hv_le
      exact Or.inr ⟨v, mem_image_singleton_iff.mp hvE, hvU⟩
  rintro _ ⟨⟨Y, Z⟩, hYZ, rfl⟩
  have hYZ_H : (Y.1, Z.1) ∈ expRel H := expRel_mono hKH hYZ
  dsimp only [Prod.map_apply]
  rcases le_total (f Y) (f Z) with hle | hle
  · rcases step Y Z hYZ_H hle with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · have hZY_H : (Z.1, Y.1) ∈ expRel H := (isSymm_expRel H).symm Y.1 Z.1 hYZ_H
    rcases step Z Y hZY_H hle with h | h
    · exact Or.inl (Or.inl (hH_symm.symm (f Z) (f Y) h))
    · exact Or.inl (Or.inr h)

/-- In an order-compatible linearly ordered coarse space `X`, if `E` is controlled and every
`A ∈ ℱ` admits a left `E`-end, then `ℱ` admits a coarse selector. -/
theorem hasSelector_of_forall_exists_isLeftEnd {X : Type*} [CoarseSpace X] [LinearOrder X]
    [IsOrderCompatible X] {E : SetRel X X} (hE : IsControlled E) {ℱ : Set (Hyperballean X)}
    (hEnd : ∀ A ∈ ℱ, ∃ a : X, IsLeftEnd E (A : Set X) a) : HasSelector ℱ := by
  classical
  exact ⟨fun A ↦ (hEnd A.1 A.2).choose,
    isSelector_of_forall_isLeftEnd hE fun A ↦ (hEnd A.1 A.2).choose_spec⟩

end CoarseSelectors

/-! ### 3. Ends in the Minimal Locally Convex Coarse Space -/

section MinLocallyConvexEnds

/-- If `A` contains an element strictly above every element of `B`, then `A` admits a right
`(SetRel.id ∪ B ×ˢ B)`-end if and only if `A` has a greatest element. -/
theorem isRightEnd_id_union_prod_iff_isGreatest {X : Type*} [LinearOrder X] {B A : Set X}
    (ha : ∃ a ∈ A, ∀ b ∈ B, b < a) :
    (∃ m : X, IsRightEnd (SetRel.id ∪ B ×ˢ B) A m) ↔ ∃ m : X, IsGreatest A m := by
  refine ⟨fun ⟨m, hmA, hm_end⟩ ↦ ⟨m, hmA, fun x hxA ↦ ?_⟩, fun ⟨m, hm⟩ ↦ ?_⟩
  · by_cases hmB : m ∈ B
    · obtain ⟨a, haA, hba⟩ := ha
      have hma : m < a := hba m hmB
      have ha_not_ball : a ∉ (SetRel.id ∪ B ×ˢ B).image {m} := by
        rw [mem_image_singleton_iff]
        rintro (h_id | ⟨_, haB⟩)
        · exact hma.ne (SetRel.mem_id.mp h_id)
        · exact (hba a haB).false
      exact False.elim ((hma.trans (hm_end a haA ha_not_ball)).false)
    · by_cases hxm : x = m
      · exact hxm.le
      · have hx_not_ball : x ∉ (SetRel.id ∪ B ×ˢ B).image {m} := by
          rw [mem_image_singleton_iff]
          rintro (h_id | ⟨hm_mem, _⟩)
          · exact hxm (SetRel.mem_id.mp h_id).symm
          · exact hmB hm_mem
        exact (hm_end x hxA hx_not_ball).le
  · have _ : (SetRel.id ∪ B ×ˢ B).IsRefl := ⟨fun _ ↦ Or.inl rfl⟩
    exact ⟨m, isRightEnd_of_isGreatest hm⟩

/-- In `(X, minLocallyConvexCoarse X)`, for every order-bounded set `B`, the entourage
`SetRel.id ∪ B ×ˢ B` is controlled, and whenever `A` contains an element strictly above all of
`B`, `A` admits a right `(SetRel.id ∪ B ×ˢ B)`-end if and only if `A` has a greatest element. -/
theorem hasRightEnd_id_union_prod_iff_minLocallyConvexCoarse {X : Type*} [LinearOrder X]
    [Nonempty X] {B A : Set X} (hB : @Bornology.IsBounded X (@orderBornology X _ _) B)
    (ha : ∃ a ∈ A, ∀ b ∈ B, b < a) :
    @IsControlled X (minLocallyConvexCoarse X) (SetRel.id ∪ B ×ˢ B) ∧
      ((∃ m : X, IsRightEnd (SetRel.id ∪ B ×ˢ B) A m) ↔ ∃ m : X, IsGreatest A m) := by
  rw [orderBornology_isBounded] at hB
  exact ⟨isControlled_minLocallyConvexCoarse_iff.mpr ⟨B, hB.1, hB.2, Subset.rfl⟩,
    isRightEnd_id_union_prod_iff_isGreatest ha⟩

/-- On `(ℝ, minLocallyConvexCoarse ℝ)`, `B = {0}` is order-bounded, `1 / 2 ∈ Set.Ioo 0 1` lies
strictly above `B`, and `Set.Ioo 0 1` has no right `(SetRel.id ∪ B ×ˢ B)`-end because it has no
greatest element. -/
theorem not_hasRightEnd_Ioo_real_minLocallyConvexCoarse :
    ¬ ∃ m : ℝ, IsRightEnd (SetRel.id ∪ ({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ))
      (Set.Ioo (0 : ℝ) 1) m := by
  have ha : ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ b ∈ ({(0 : ℝ)} : Set ℝ), b < a :=
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun b hb ↦ by rw [mem_singleton_iff.mp hb]; norm_num⟩
  rw [isRightEnd_id_union_prod_iff_isGreatest ha]
  rintro ⟨m, ⟨hm0, hm1⟩, hm_max⟩
  linarith [hm_max ⟨by linarith, by linarith⟩ (a := (m + 1) / 2)]

/-- Dropping the assumption `∃ a ∈ A, ∀ b ∈ B, b < a` breaks the greatest-element
characterization of right `(SetRel.id ∪ B ×ˢ B)`-ends: for `B = Set.Icc (0 : ℝ) 1` and
`A = Set.Ioo (0 : ℝ) 1`, `A` admits the right end `1 / 2` despite having no greatest element. -/
theorem example5_sharpness_Ioo_subset_Icc :
    (∃ m : ℝ, IsRightEnd (SetRel.id ∪ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      (Set.Ioo (0 : ℝ) 1) m) ∧
      ¬ ∃ m : ℝ, IsGreatest (Set.Ioo (0 : ℝ) 1) m := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun x hx hx_not ↦ False.elim (hx_not ?_)⟩, ?_⟩
  · exact mem_image_singleton_iff.mpr
      (Or.inr ⟨⟨by norm_num, by norm_num⟩, ⟨hx.1.le, hx.2.le⟩⟩)
  · rintro ⟨m, ⟨hm0, hm1⟩, hm_max⟩
    linarith [hm_max ⟨by linarith, by linarith⟩ (a := (m + 1) / 2)]

end MinLocallyConvexEnds

/-! ### 4. Self-Indexed Right-End Variant Counterexamples -/

section LiteralRightEndErratum

/-- Variant right-end predicate testing `x ∉ E.image {x}` in place of `x ∉ E.image {a}`. -/
def IsRightEndLiteral (X : Type*) [LinearOrder X] (E : SetRel X X) (A : Set X) (a : X) : Prop :=
  a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {x} → x < a

/-- Definitional unfolding of `IsRightEndLiteral`. -/
theorem isRightEndLiteral_def (X : Type*) [LinearOrder X] (E : SetRel X X) (A : Set X)
    (a : X) :
    IsRightEndLiteral X E A a ↔ a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {x} → x < a :=
  .rfl

/-- Characterization of `IsRightEndLiteral`. -/
@[simp] theorem isRightEndLiteral_iff {X : Type*} [LinearOrder X] {E : SetRel X X} {A : Set X}
    {a : X} :
    IsRightEndLiteral X E A a ↔ a ∈ A ∧ ∀ x ∈ A, x ∉ E.image {x} → x < a :=
  .rfl

/-- Under `IsRightEndLiteral`, every element `a ∈ A` satisfies the predicate whenever `E` is
reflexive. -/
theorem isRightEndLiteral_of_isRefl {X : Type*} [LinearOrder X] {E : SetRel X X} [E.IsRefl]
    {A : Set X} {a : X} (ha : a ∈ A) : IsRightEndLiteral X E A a :=
  ⟨ha, fun x _ hx ↦ False.elim (hx (mem_image_singleton_iff.mpr (E.refl x)))⟩

/-- On `(ℝ, minLocallyConvexCoarse ℝ)` with `B = {0}` and `A = Set.Ioo 0 1`, `A` contains an
element strictly above `B` and admits an element satisfying `IsRightEndLiteral` for
`SetRel.id ∪ B ×ˢ B`, yet `A` has no greatest element. -/
theorem example5_fails_isRightEndLiteral :
    let B : Set ℝ := {(0 : ℝ)}
    let A : Set ℝ := Set.Ioo (0 : ℝ) 1
    @Bornology.IsBounded ℝ (@orderBornology ℝ _ _) B ∧
      @IsControlled ℝ (minLocallyConvexCoarse ℝ) (SetRel.id ∪ B ×ˢ B) ∧
      (∃ a ∈ A, ∀ b ∈ B, b < a) ∧
      (∃ m : ℝ, IsRightEndLiteral ℝ (SetRel.id ∪ B ×ˢ B) A m) ∧
      ¬ ∃ m : ℝ, IsGreatest A m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [orderBornology_isBounded]
    exact ⟨bddBelow_singleton, bddAbove_singleton⟩
  · exact isControlled_minLocallyConvexCoarse_iff.mpr
      ⟨{(0 : ℝ)}, bddBelow_singleton, bddAbove_singleton, Subset.rfl⟩
  · exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
      fun b hb ↦ by rw [mem_singleton_iff.mp hb]; norm_num⟩
  · have _ : (SetRel.id ∪ ({(0 : ℝ)} : Set ℝ) ×ˢ ({(0 : ℝ)} : Set ℝ)).IsRefl :=
      ⟨fun _ ↦ Or.inl rfl⟩
    exact ⟨1 / 2, isRightEndLiteral_of_isRefl ⟨by norm_num, by norm_num⟩⟩
  · rintro ⟨m, ⟨hm0, hm1⟩, hm_max⟩
    linarith [hm_max ⟨by linarith, by linarith⟩ (a := (m + 1) / 2)]

/-- On `(ℝ, ofPseudoMetricSpace ℝ)` with `E = SetRel.id`, `badSelectorReal` satisfies
`IsRightEndLiteral` on every `A ∈ boundedFamily ℝ`, yet `badSelectorReal` is not a coarse
selector. -/
theorem theorem3_proof_fails_isRightEndLiteral :
    @IsControlled ℝ (ofPseudoMetricSpace ℝ) SetRel.id ∧
      (∀ A : @boundedFamily ℝ (ofPseudoMetricSpace ℝ),
        IsRightEndLiteral ℝ SetRel.id (A.1 : Set ℝ) (badSelectorReal A)) ∧
      ¬ @IsSelector ℝ (ofPseudoMetricSpace ℝ) (@boundedFamily ℝ (ofPseudoMetricSpace ℝ))
        badSelectorReal := by
  have _ : (SetRel.id : SetRel ℝ ℝ).IsRefl := ⟨fun _ ↦ rfl⟩
  exact ⟨@isControlled_id ℝ (ofPseudoMetricSpace ℝ),
    fun A ↦ isRightEndLiteral_of_isRefl (badSelectorReal_mem A),
    not_isSelector_badSelectorReal⟩

end LiteralRightEndErratum

end Papers.arxiv_2110_01377
