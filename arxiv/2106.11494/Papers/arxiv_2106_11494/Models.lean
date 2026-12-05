module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Bjorndahl and Joseph Y. Halpern, "Language-based Decisions", arXiv:2106.11494 (v1),
https://arxiv.org/abs/2106.11494 (EPTCS 335, 2021, pp. 55-67, DOI: 10.4204/EPTCS.335.5).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_11494.Defs

/-!
# Semantic Properties, Language-Based Orders, and Core Selection Lemmas (`arXiv:2106.11494v1`)

Semantic properties of basic models, selection functions induced by well-orders, language-based
well-orders and quotient orders, basic properties of language-based SEU representations, Lemma
1, support-centering, and Lemma 2 from Adam Bjorndahl and
Joseph Y. Halpern, *Language-based Decisions*
(`language-based_decisions.tex`, `arXiv:2106.11494v1`).
-/

public section

universe u v

namespace Papers.arxiv_2106_11494

open PropositionalLogic Order ProbabilityTheory

section BasicModelLemmas

variable {Φ Ω : Type*}

namespace BasicModel

@[simp, grind =] lemma truthSet_imp (M : BasicModel Φ Ω) (φ ψ : PropFormula Φ) :
    M.truthSet (imp φ ψ) = (M.truthSet φ)ᶜ ∪ M.truthSet ψ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_imp M.val φ ψ

@[simp, grind =] lemma truthSet_iff (M : BasicModel Φ Ω) (φ ψ : PropFormula Φ) :
    M.truthSet (iff φ ψ) =
      ((M.truthSet φ)ᶜ ∪ M.truthSet ψ) ∩ ((M.truthSet ψ)ᶜ ∪ M.truthSet φ) := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_iff M.val φ ψ

@[simp, grind =] lemma truthSet_conjList (M : BasicModel Φ Ω) (l : List (PropFormula Φ)) :
    M.truthSet (conjList l) = ⋂ φ ∈ l, M.truthSet φ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_conjList M.val l

@[simp, grind =] lemma truthSet_disjList (M : BasicModel Φ Ω) (l : List (PropFormula Φ)) :
    M.truthSet (disjList l) = ⋃ φ ∈ l, M.truthSet φ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_disjList M.val l

@[simp, grind =] lemma truthSet_conjFinset (M : BasicModel Φ Ω) (s : Finset (PropFormula Φ)) :
    M.truthSet (conjFinset s) = ⋂ φ ∈ s, M.truthSet φ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_conjFinset M.val s

@[simp, grind =] lemma truthSet_disjFinset (M : BasicModel Φ Ω) (s : Finset (PropFormula Φ)) :
    M.truthSet (disjFinset s) = ⋃ φ ∈ s, M.truthSet φ := by
  simp only [truthSet_def]; exact PropositionalLogic.truthSet_disjFinset M.val s

/-- Truth set of a `Fin`-indexed disjunction of formulas. -/
lemma truthSet_disjList_ofFn (M : BasicModel Φ Ω) {n : ℕ} (φs : Fin n → PropFormula Φ) :
    M.truthSet (disjList (List.ofFn φs)) = ⋃ i : Fin n, M.truthSet (φs i) := by
  rw [truthSet_disjList]; ext ω; simp [List.mem_ofFn]

/-- Semantic entailment yields truth-set inclusion in every basic model. -/
theorem truthSet_subset_of_entails (M : BasicModel Φ Ω) {φ ψ : PropFormula Φ}
    (h : Entails φ ψ) : M.truthSet φ ⊆ M.truthSet ψ := by
  rw [truthSet_def, truthSet_def]; exact h.truthSet_subset M.val

/-- Semantic equivalence yields equality of truth sets in every basic model. -/
theorem truthSet_eq_of_semEquiv (M : BasicModel Φ Ω) {φ ψ : PropFormula Φ}
    (h : SemEquiv φ ψ) : M.truthSet φ = M.truthSet ψ := by
  rw [truthSet_def, truthSet_def]; exact h.truthSet_eq M.val

/-- A formula is a classical tautology iff it is valid in every basic model at universe `u`. -/
theorem isTautology_iff_forall_isValidIn {φ : PropFormula Φ} :
    IsTautology φ ↔ ∀ (Ω : Type u) (M : BasicModel Φ Ω), M.IsValidIn φ := by
  rw [isTautology_iff_forall_truthSet_eq_univ.{_, u}]
  refine ⟨fun h Ω M ↦ ?_, fun h Ω hne V ↦ ?_⟩
  · let _ : Nonempty Ω := M.nonempty
    rw [isValidIn_iff, truthSet_def]; exact h Ω M.val
  · have hval := h Ω ⟨hne, V⟩; rwa [isValidIn_iff, truthSet_def] at hval

/-- Two states are theory-equivalent in `M` iff they have the same theory. -/
theorem theoryEquiv_iff_theory_eq (M : BasicModel Φ Ω) {ω₁ ω₂ : Ω} :
    M.TheoryEquiv ω₁ ω₂ ↔ M.theory ω₁ = M.theory ω₂ := by
  rw [theoryEquiv_def, theory_def, theory_def]; rfl

/-- Two states are theory-equivalent in `M` iff they satisfy the same formulas. -/
theorem theoryEquiv_iff_forall_truthSet (M : BasicModel Φ Ω) {ω₁ ω₂ : Ω} :
    M.TheoryEquiv ω₁ ω₂ ↔ ∀ φ : PropFormula Φ, ω₁ ∈ M.truthSet φ ↔ ω₂ ∈ M.truthSet φ := by
  rw [theoryEquiv_iff_theory_eq, Set.ext_iff]; simp only [mem_theory_iff]

/-- Two states are theory-equivalent in `M` iff they agree on all primitive propositions. -/
theorem theoryEquiv_iff_forall_var (M : BasicModel Φ Ω) {ω₁ ω₂ : Ω} :
    M.TheoryEquiv ω₁ ω₂ ↔ ∀ p : Φ, ω₁ ∈ M.val p ↔ ω₂ ∈ M.val p := by
  rw [theoryEquiv_def]; exact PropositionalLogic.theoryEquiv_iff_forall_var

/-- Theory equivalence in `M` is an equivalence relation on `Ω`. -/
theorem theoryEquiv_equivalence (M : BasicModel Φ Ω) : Equivalence M.TheoryEquiv := by
  have h : M.TheoryEquiv = PropositionalLogic.TheoryEquiv M.val :=
    funext fun a ↦ funext fun b ↦ theoryEquiv_def M a b
  rw [h]; exact PropositionalLogic.theoryEquiv_equivalence M.val

/-- Any two states satisfying the same atom `atomFormula X` are theory-equivalent in `M`. -/
theorem theoryEquiv_of_mem_truthSet_atomFormula [Fintype Φ] (M : BasicModel Φ Ω)
    {ω₁ ω₂ : Ω} {X : Finset Φ}
    (h₁ : ω₁ ∈ M.truthSet (atomFormula X)) (h₂ : ω₂ ∈ M.truthSet (atomFormula X)) :
    M.TheoryEquiv ω₁ ω₂ := by
  rw [theoryEquiv_def]; rw [truthSet_def] at h₁ h₂
  exact PropositionalLogic.theoryEquiv_of_mem_truthSet_atomFormula h₁ h₂

end BasicModel

end BasicModelLemmas

section SelectionAndOrders

variable {Φ Ω : Type*}

/-- Every basic model admitting a selection function for `F` is `$F$-rich`. -/
theorem SelectionFunction.isRich {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) : M.IsRich F := by
  rw [BasicModel.isRich_iff]; obtain ⟨ω⟩ := M.nonempty
  exact fun φ hφ ↦ ⟨c.select ω ⟨φ, hφ⟩, c.success ω ⟨φ, hφ⟩⟩

namespace IsWellOrderRel

variable {α : Type*} {r : α → α → Prop}

lemma isLinearOrder (hr : IsWellOrderRel r) : IsLinearOrder α r :=
  ((isWellOrderRel_def r).mp hr).1

lemma refl (hr : IsWellOrderRel r) (x : α) : r x x :=
  let _ := hr.isLinearOrder; Std.Refl.refl x

lemma trans (hr : IsWellOrderRel r) {x y z : α} (hxy : r x y) (hyz : r y z) : r x z :=
  let _ := hr.isLinearOrder; IsTrans.trans x y z hxy hyz

lemma antisymm (hr : IsWellOrderRel r) {x y : α} (hxy : r x y) (hyx : r y x) : x = y :=
  let _ := hr.isLinearOrder; Std.Antisymm.antisymm x y hxy hyx

lemma total (hr : IsWellOrderRel r) (x y : α) : r x y ∨ r y x :=
  let _ := hr.isLinearOrder; Std.Total.total x y

/-- Every nonempty subset `T` admits an `r`-least element under a well-order `r`. -/
theorem exists_least (hr : IsWellOrderRel r) {T : Set α} (hT : T.Nonempty) :
    ∃ m ∈ T, ∀ y ∈ T, r m y :=
  ((isWellOrderRel_def r).mp hr).2 T hT

/-- Any two `r`-least elements of a subset `T` coincide under a well-order `r`. -/
theorem eq_of_isLeast (hr : IsWellOrderRel r) {T : Set α} {m₁ m₂ : α}
    (hm₁ : m₁ ∈ T) (hmin₁ : ∀ y ∈ T, r m₁ y)
    (hm₂ : m₂ ∈ T) (hmin₂ : ∀ y ∈ T, r m₂ y) : m₁ = m₂ :=
  hr.antisymm (hmin₁ m₂ hm₂) (hmin₂ m₁ hm₁)

/-- Every nonempty subset `T` has a unique `r`-least element under a well-order `r`. -/
theorem existsUnique_least (hr : IsWellOrderRel r) {T : Set α} (hT : T.Nonempty) :
    ∃! m, m ∈ T ∧ ∀ y ∈ T, r m y := by
  obtain ⟨m, hm, hmin⟩ := hr.exists_least hT
  exact ⟨m, ⟨hm, hmin⟩, fun m' ⟨hm', hmin'⟩ ↦ hr.eq_of_isLeast hm' hmin' hm hmin⟩

end IsWellOrderRel

namespace SelectionFunction.InducedBy

variable {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
  {c : SelectionFunction M F} {le : Ω → Ω → Ω → Prop}

lemma isWellOrderRel (hc : c.InducedBy le) (ω : Ω) : IsWellOrderRel (le ω) :=
  ((SelectionFunction.inducedBy_def c le).mp hc).1 ω

lemma select_le (hc : c.InducedBy le) (ω : Ω) (φ : F) {ω' : Ω}
    (hω' : ω' ∈ M.truthSet φ.1) : le ω (c.select ω φ) ω' :=
  ((SelectionFunction.inducedBy_def c le).mp hc).2 ω φ ω' hω'

/-- If `c` is induced by `le`, then `c(ω, φ)` equals any `le ω`-least element of `⟦φ⟧_M`. -/
theorem select_eq_of_isLeast (hc : c.InducedBy le) (ω : Ω) (φ : F) {m : Ω}
    (hm : m ∈ M.truthSet φ.1) (hmin : ∀ y ∈ M.truthSet φ.1, le ω m y) :
    c.select ω φ = m :=
  (hc.isWellOrderRel ω).eq_of_isLeast (c.success ω φ) (fun _ hy ↦ hc.select_le ω φ hy) hm hmin

/-- At most one selection function is induced by a given family of well-orders `le`. -/
theorem unique {c₁ c₂ : SelectionFunction M F}
    (hc₁ : c₁.InducedBy le) (hc₂ : c₂.InducedBy le) : c₁ = c₂ := by
  ext ω φ
  exact hc₁.select_eq_of_isLeast ω φ (c₂.success ω φ) (fun _ hy ↦ hc₂.select_le ω φ hy)

end SelectionFunction.InducedBy

/-- The unique selection function induced by a family of well-orders on an `$F$-rich` model. -/
noncomputable def SelectionFunction.ofWellOrders (M : BasicModel Φ Ω)
    (F : Finset (PropFormula Φ)) (le : Ω → Ω → Ω → Prop)
    (hwo : ∀ ω, IsWellOrderRel (le ω)) (hrich : M.IsRich F) : SelectionFunction M F where
  select ω φ :=
    Classical.choose ((hwo ω).exists_least ((BasicModel.isRich_iff.mp hrich) φ.1 φ.2))
  success ω φ :=
    (Classical.choose_spec ((hwo ω).exists_least ((BasicModel.isRich_iff.mp hrich) φ.1 φ.2))).1

/-- `SelectionFunction.ofWellOrders` is induced by the given family of well-orders. -/
theorem SelectionFunction.ofWellOrders_inducedBy (M : BasicModel Φ Ω)
    (F : Finset (PropFormula Φ)) (le : Ω → Ω → Ω → Prop)
    (hwo : ∀ ω, IsWellOrderRel (le ω)) (hrich : M.IsRich F) :
    (SelectionFunction.ofWellOrders M F le hwo hrich).InducedBy le := by
  rw [SelectionFunction.inducedBy_def]
  exact ⟨hwo, fun ω φ ω' hω' ↦
    (Classical.choose_spec ((hwo ω).exists_least ((BasicModel.isRich_iff.mp hrich) φ.1 φ.2))).2
      ω' hω'⟩

/-- Any selection function induced by a centered family of well-orders is centered. -/
theorem SelectionFunction.InducedBy.isCentered_of_isCenteredOrder {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} {c : SelectionFunction M F} {le : Ω → Ω → Ω → Prop}
    (hc : c.InducedBy le) (hcent : IsCenteredOrder le) : c.IsCentered := by
  rw [SelectionFunction.isCentered_iff]; rw [isCenteredOrder_def] at hcent
  intro ω φ hω
  exact (hc.isWellOrderRel ω).antisymm (hc.select_le ω φ hω) (hcent ω (c.select ω φ))

private lemma le_iff_of_convex {M : BasicModel Φ Ω} {le : Ω → Ω → Ω → Prop}
    (hwo : ∀ ω, IsWellOrderRel (le ω))
    (hconv : ∀ ω ω₁ ω₂ ω₃,
      M.TheoryEquiv ω₁ ω₂ → le ω ω₁ ω₃ → le ω ω₃ ω₂ → M.TheoryEquiv ω₃ ω₁)
    (ω : Ω) {x x' y y' : Ω}
    (hx : M.TheoryEquiv x x') (hy : M.TheoryEquiv y y') (hxy : ¬ M.TheoryEquiv x y) :
    le ω x y ↔ le ω x' y' := by
  have heqv := M.theoryEquiv_equivalence
  have stepL : ∀ {a a' b : Ω}, M.TheoryEquiv a a' → ¬ M.TheoryEquiv a b → le ω a b → le ω a' b :=
    fun ha hab hlab ↦ ((hwo ω).total _ _).resolve_right fun h ↦
      hab (heqv.symm (hconv ω _ _ _ ha hlab h))
  have stepR : ∀ {a b b' : Ω}, M.TheoryEquiv b b' → ¬ M.TheoryEquiv a b → le ω a b → le ω a b' :=
    fun hb hab hlab ↦ ((hwo ω).total _ _).resolve_right fun h ↦
      hab (heqv.trans (hconv ω _ _ _ (heqv.symm hb) h hlab) (heqv.symm hb))
  have hx'y : ¬ M.TheoryEquiv x' y := fun h ↦ hxy (heqv.trans hx h)
  have hx'y' : ¬ M.TheoryEquiv x' y' := fun h ↦ hx'y (heqv.trans h (heqv.symm hy))
  exact ⟨fun h ↦ stepR hy hx'y (stepL hx hxy h), fun h ↦
    stepR (heqv.symm hy) (fun h' ↦ hx'y' (heqv.trans (heqv.symm hx) h'))
      (stepL (heqv.symm hx) hx'y' h)⟩

private lemma quotientRel_respects {M : BasicModel Φ Ω} {le : Ω → Ω → Ω → Prop}
    (hwo : ∀ ω, IsWellOrderRel (le ω))
    (hconv : ∀ ω ω₁ ω₂ ω₃,
      M.TheoryEquiv ω₁ ω₂ → le ω ω₁ ω₃ → le ω ω₃ ω₂ → M.TheoryEquiv ω₃ ω₁)
    (ω : Ω) {a₁ b₁ a₂ b₂ : Ω}
    (ha : M.TheoryEquiv a₁ a₂) (hb : M.TheoryEquiv b₁ b₂) :
    (M.TheoryEquiv a₁ b₁ ∨ le ω a₁ b₁) = (M.TheoryEquiv a₂ b₂ ∨ le ω a₂ b₂) := by
  have heqv := M.theoryEquiv_equivalence
  apply propext
  by_cases hab : M.TheoryEquiv a₁ b₁
  · exact ⟨fun _ ↦ Or.inl (heqv.trans (heqv.symm ha) (heqv.trans hab hb)), fun _ ↦ Or.inl hab⟩
  · have ha2b2 : ¬ M.TheoryEquiv a₂ b₂ :=
      fun h ↦ hab (heqv.trans ha (heqv.trans h (heqv.symm hb)))
    simp only [hab, ha2b2, false_or]; exact le_iff_of_convex hwo hconv ω ha hb hab

/-- Element-level characterization of `IsLanguageBased`: each `le ω` is a well-order whose
theory-equivalence classes are convex intervals and whose ordering between distinct classes depends
only on the theory-equivalence class of `ω`. -/
theorem isLanguageBased_iff {M : BasicModel Φ Ω} {le : Ω → Ω → Ω → Prop} :
    IsLanguageBased M le ↔
      (∀ ω, IsWellOrderRel (le ω)) ∧
      (∀ ω ω₁ ω₂ ω₃, M.TheoryEquiv ω₁ ω₂ → le ω ω₁ ω₃ → le ω ω₃ ω₂ → M.TheoryEquiv ω₃ ω₁) ∧
      (∀ ω ω' ω₁ ω₂, M.TheoryEquiv ω ω' → ¬ M.TheoryEquiv ω₁ ω₂ →
        (le ω ω₁ ω₂ ↔ le ω' ω₁ ω₂)) := by
  rw [isLanguageBased_def]
  have heqv := M.theoryEquiv_equivalence
  let mk := Quotient.mk M.theoryEquivSetoid
  refine ⟨?_, ?_⟩
  · rintro ⟨hwo, qle, hqwo, hqiff, hqinv⟩
    refine ⟨hwo, fun ω ω₁ ω₂ ω₃ h12 h13 h32 ↦ ?_, fun ω ω' ω₁ ω₂ hω h12 ↦ ?_⟩
    · by_contra h31
      have hq13 : qle ω (mk ω₁) (mk ω₃) := (hqiff ω ω₁ ω₃ (fun h ↦ h31 (heqv.symm h))).mpr h13
      have hq32 : qle ω (mk ω₃) (mk ω₂) :=
        (hqiff ω ω₃ ω₂ (fun h ↦ h31 (heqv.trans h (heqv.symm h12)))).mpr h32
      have hq12 : mk ω₁ = mk ω₂ := Quotient.sound ((M.theoryEquivSetoid_r _ _).mpr h12)
      rw [← hq12] at hq32
      exact h31 ((M.theoryEquivSetoid_r _ _).mp (Quotient.exact ((hqwo ω).antisymm hq32 hq13)))
    · rw [← hqiff ω ω₁ ω₂ h12, hqinv ω ω' hω, hqiff ω' ω₁ ω₂ h12]
  · rintro ⟨hwo, hconv, hinv⟩
    let r : Ω → Ω → Ω → Prop := fun ω a b ↦ M.TheoryEquiv a b ∨ le ω a b
    let qle : Ω → Quotient M.theoryEquivSetoid → Quotient M.theoryEquivSetoid → Prop :=
      fun ω ↦ Quotient.lift₂ (r ω) (fun a₁ b₁ a₂ b₂ ha hb ↦
        quotientRel_respects hwo hconv ω
          ((M.theoryEquivSetoid_r _ _).mp ha) ((M.theoryEquivSetoid_r _ _).mp hb))
    refine ⟨hwo, qle, fun ω ↦ ?_, fun ω ω₁ ω₂ h12 ↦ ?_, fun ω ω' hω ↦ ?_⟩
    · rw [isWellOrderRel_def]
      refine ⟨{
        refl := fun q ↦ Quotient.inductionOn q fun a ↦ Or.inl (heqv.refl a)
        trans := fun q₁ q₂ q₃ h₁₂ h₂₃ ↦
          Quotient.inductionOn₃ q₁ q₂ q₃ (fun a b c (hab : r ω a b) (hbc : r ω b c) ↦ by
            change r ω a c
            rcases hab with hab | hab <;> rcases hbc with hbc | hbc
            · exact Or.inl (heqv.trans hab hbc)
            · by_cases hbc_eq : M.TheoryEquiv b c
              · exact Or.inl (heqv.trans hab hbc_eq)
              · exact Or.inr ((le_iff_of_convex hwo hconv ω (heqv.symm hab)
                  (heqv.refl c) hbc_eq).mp hbc)
            · by_cases hab_eq : M.TheoryEquiv a b
              · exact Or.inl (heqv.trans hab_eq hbc)
              · exact Or.inr ((le_iff_of_convex hwo hconv ω (heqv.refl a) hbc hab_eq).mp hab)
            · exact Or.inr ((hwo ω).trans hab hbc)) h₁₂ h₂₃
        antisymm := fun q₁ q₂ h₁₂ h₂₁ ↦
          Quotient.inductionOn₂ q₁ q₂ (fun a b (hab : r ω a b) (hba : r ω b a) ↦ by
            by_cases hab_eq : M.TheoryEquiv a b
            · exact Quotient.sound ((M.theoryEquivSetoid_r _ _).mpr hab_eq)
            · exact congrArg mk ((hwo ω).antisymm
                (hab.resolve_left hab_eq)
                (hba.resolve_left fun h ↦ hab_eq (heqv.symm h)))) h₁₂ h₂₁
        total := fun q₁ q₂ ↦
          Quotient.inductionOn₂ q₁ q₂ (fun a b ↦ ((hwo ω).total a b).imp Or.inr Or.inr)
      }, fun S hS ↦ ?_⟩
      obtain ⟨q₀, hq₀⟩ := hS; obtain ⟨ω₀, rfl⟩ := Quotient.exists_rep q₀
      obtain ⟨m, hmT, hm_min⟩ := (hwo ω).exists_least (⟨ω₀, hq₀⟩ : {ω' | mk ω' ∈ S}.Nonempty)
      refine ⟨mk m, hmT, fun q hq ↦ ?_⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep q; exact Or.inr (hm_min y hq)
    · change (M.TheoryEquiv ω₁ ω₂ ∨ le ω ω₁ ω₂) ↔ le ω ω₁ ω₂; simp [h12]
    · funext q₁ q₂
      refine Quotient.inductionOn₂ q₁ q₂ (fun a b ↦ propext ?_)
      change (M.TheoryEquiv a b ∨ le ω a b) ↔ (M.TheoryEquiv a b ∨ le ω' a b)
      by_cases hab : M.TheoryEquiv a b
      · simp [hab]
      · simp [hab, hinv ω ω' a b hω hab]

/-- Sufficient convexity and class-invariance criterion for `IsLanguageBased`. -/
theorem isLanguageBased_of_convex {M : BasicModel Φ Ω} {le : Ω → Ω → Ω → Prop}
    (hwo : ∀ ω, IsWellOrderRel (le ω))
    (hconv : ∀ ω ω₁ ω₂ ω₃,
      M.TheoryEquiv ω₁ ω₂ → le ω ω₁ ω₃ → le ω ω₃ ω₂ → M.TheoryEquiv ω₃ ω₁)
    (hinv : ∀ ω ω' ω₁ ω₂,
      M.TheoryEquiv ω ω' → ¬ M.TheoryEquiv ω₁ ω₂ → (le ω ω₁ ω₂ ↔ le ω' ω₁ ω₂)) :
    IsLanguageBased M le :=
  isLanguageBased_iff.mpr ⟨hwo, hconv, hinv⟩

/-- Characterization of `IsLanguageBased` via monotone quotient well-orders on `Ω / ≡`. -/
theorem isLanguageBased_iff_monotone_quotient {M : BasicModel Φ Ω} {le : Ω → Ω → Ω → Prop} :
    IsLanguageBased M le ↔
      (∀ ω, IsWellOrderRel (le ω)) ∧
      ∃ qle : Ω → Quotient M.theoryEquivSetoid → Quotient M.theoryEquivSetoid → Prop,
        (∀ ω, IsWellOrderRel (qle ω)) ∧
        (∀ ω ω₁ ω₂, le ω ω₁ ω₂ →
          qle ω (Quotient.mk M.theoryEquivSetoid ω₁) (Quotient.mk M.theoryEquivSetoid ω₂)) ∧
        (∀ ω ω', M.TheoryEquiv ω ω' → qle ω = qle ω') := by
  rw [isLanguageBased_def]
  refine ⟨?_, ?_⟩
  · rintro ⟨hwo, qle, hqwo, hqiff, hqinv⟩
    refine ⟨hwo, qle, hqwo, fun ω ω₁ ω₂ h12 ↦ ?_, hqinv⟩
    by_cases heq : M.TheoryEquiv ω₁ ω₂
    · rw [Quotient.sound (s := M.theoryEquivSetoid) ((M.theoryEquivSetoid_r _ _).mpr heq)]
      exact (hqwo ω).refl _
    · exact (hqiff ω ω₁ ω₂ heq).mpr h12
  · rintro ⟨hwo, qle, hqwo, hqmono, hqinv⟩
    refine ⟨hwo, qle, hqwo, fun ω ω₁ ω₂ h12 ↦ ⟨fun hq ↦ ?_, hqmono ω ω₁ ω₂⟩, hqinv⟩
    rcases (hwo ω).total ω₁ ω₂ with hle | hge
    · exact hle
    · exfalso
      exact h12 ((M.theoryEquivSetoid_r _ _).mp
        (Quotient.exact ((hqwo ω).antisymm hq (hqmono ω ω₂ ω₁ hge))))

/-- Canonical quotient well-order `≦_ω` on `Ω / ≡` induced by a language-based family `le`. -/
noncomputable def quotientWellOrder {M : BasicModel Φ Ω} {le : Ω → Ω → Ω → Prop}
    (hle : IsLanguageBased M le) (ω : Ω) :
    Quotient M.theoryEquivSetoid → Quotient M.theoryEquivSetoid → Prop :=
  (Classical.choose ((isLanguageBased_def M le).mp hle).2) ω

/-- Specification of `quotientWellOrder`. -/
theorem quotientWellOrder_spec {M : BasicModel Φ Ω} {le : Ω → Ω → Ω → Prop}
    (hle : IsLanguageBased M le) :
    (∀ ω, IsWellOrderRel (quotientWellOrder hle ω)) ∧
    (∀ ω ω₁ ω₂, ¬ M.TheoryEquiv ω₁ ω₂ →
      (quotientWellOrder hle ω (Quotient.mk M.theoryEquivSetoid ω₁)
        (Quotient.mk M.theoryEquivSetoid ω₂) ↔ le ω ω₁ ω₂)) ∧
    (∀ ω ω', M.TheoryEquiv ω ω' → quotientWellOrder hle ω = quotientWellOrder hle ω') :=
  Classical.choose_spec ((isLanguageBased_def M le).mp hle).2

/-- Distinct theory-equivalent states forbid all-pairs invariance of any linear order on `Ω`. -/
theorem not_all_pairs_congr_of_theoryEquiv_ne {M : BasicModel Φ Ω} {ω₁ ω₂ : Ω}
    (hne : ω₁ ≠ ω₂) (heqv : M.TheoryEquiv ω₁ ω₂) {r : Ω → Ω → Prop} (hr : IsLinearOrder Ω r) :
    ¬ (∀ a a' b b', M.TheoryEquiv a a' → M.TheoryEquiv b b' → (r a b ↔ r a' b')) := by
  intro hcongr; let _ := hr
  have hrefl : r ω₁ ω₁ := Std.Refl.refl ω₁
  exact hne (Std.Antisymm.antisymm ω₁ ω₂
    ((hcongr ω₁ ω₁ ω₁ ω₂ (M.theoryEquiv_equivalence.refl ω₁) heqv).mp hrefl)
    ((hcongr ω₁ ω₂ ω₁ ω₁ heqv (M.theoryEquiv_equivalence.refl ω₁)).mp hrefl))

/-- Whenever distinct theory-equivalent states exist, no relation on `Ω / ≡` can match a
linear order `r` across all pairs `(ω₁, ω₂)` (including identical equivalence classes). -/
theorem not_exists_quotientRel_iff_of_theoryEquiv_ne {M : BasicModel Φ Ω} {ω₁ ω₂ : Ω}
    (hne : ω₁ ≠ ω₂) (heqv : M.TheoryEquiv ω₁ ω₂) {r : Ω → Ω → Prop} (hr : IsLinearOrder Ω r) :
    ¬ ∃ q : Quotient M.theoryEquivSetoid → Quotient M.theoryEquivSetoid → Prop,
      ∀ a b : Ω, q (Quotient.mk M.theoryEquivSetoid a) (Quotient.mk M.theoryEquivSetoid b) ↔
        r a b := by
  rintro ⟨q, hq⟩
  refine not_all_pairs_congr_of_theoryEquiv_ne hne heqv hr fun a a' b b' ha hb ↦ ?_
  rw [← hq a b, ← hq a' b', Quotient.sound ((M.theoryEquivSetoid_r _ _).mpr ha),
    Quotient.sound ((M.theoryEquivSetoid_r _ _).mpr hb)]

/-- If `c` is induced by a language-based family of well-orders, then
`ω ≡ ω' → c(ω, φ) ≡ c(ω', φ)`. -/
theorem SelectionFunction.InducedBy.theoryEquiv_select {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} {c : SelectionFunction M F} {le : Ω → Ω → Ω → Prop}
    (hc : c.InducedBy le) (hle : IsLanguageBased M le) {ω ω' : Ω}
    (hω : M.TheoryEquiv ω ω') (φ : F) :
    M.TheoryEquiv (c.select ω φ) (c.select ω' φ) := by
  have hinv := (isLanguageBased_iff.mp hle).2.2
  by_contra hne
  have hle1 : le ω (c.select ω φ) (c.select ω' φ) := hc.select_le ω φ (c.success ω' φ)
  have hle2 : le ω (c.select ω' φ) (c.select ω φ) :=
    (hinv ω ω' _ _ hω fun h ↦ hne (M.theoryEquiv_equivalence.symm h)).mpr
      (hc.select_le ω' φ (c.success ω φ))
  have heq : c.select ω φ = c.select ω' φ := (hc.isWellOrderRel ω).antisymm hle1 hle2
  exact hne (heq ▸ M.theoryEquiv_equivalence.refl _)

end SelectionAndOrders

section ActionInterpretationAndSEU

variable {Φ Ω : Type*}

/-- Branch evaluation of `evalAction` on `ifThenElse` with an arbitrary `Decidable` instance. -/
lemma evalAction_ifThenElse {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (ψ : PropFormula Φ) (α β : Action F)
    (ω : Ω) [Decidable (ω ∈ M.truthSet ψ)] :
    evalAction c (.ifThenElse ψ α β) ω =
      if ω ∈ M.truthSet ψ then evalAction c α ω else evalAction c β ω := by
  by_cases h : ω ∈ M.truthSet ψ
  · rw [evalAction_ifThenElse_of_mem c α β h]; simp [h]
  · rw [evalAction_ifThenElse_of_not_mem c α β h]; simp [h]

/-- Branch evaluation of `evalAction` on `Action.ifThen`. -/
lemma evalAction_ifThen {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (hTop : (.top : PropFormula Φ) ∈ F)
    (ψ : PropFormula Φ) (α : Action F) (ω : Ω) [Decidable (ω ∈ M.truthSet ψ)] :
    evalAction c (Action.ifThen hTop ψ α) ω =
      if ω ∈ M.truthSet ψ then evalAction c α ω else c.select ω ⟨.top, hTop⟩ := by
  rw [Action.ifThen_def, evalAction_ifThenElse, evalAction_doAct]

/-- Every action preserves theory equivalence when `c` is induced by a language-based family. -/
theorem evalAction_theoryEquiv {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    {c : SelectionFunction M F} {le : Ω → Ω → Ω → Prop}
    (hc : c.InducedBy le) (hle : IsLanguageBased M le)
    (α : Action F) {ω ω' : Ω} (hω : M.TheoryEquiv ω ω') :
    M.TheoryEquiv (evalAction c α ω) (evalAction c α ω') := by
  induction α with
  | doAct φ => rw [evalAction_doAct, evalAction_doAct]; exact hc.theoryEquiv_select hle hω φ
  | ifThenElse ψ α β ihα ihβ =>
    have hψ : ω ∈ M.truthSet ψ ↔ ω' ∈ M.truthSet ψ :=
      (M.theoryEquiv_iff_forall_truthSet.mp hω) ψ
    by_cases hmem : ω ∈ M.truthSet ψ
    · rw [evalAction_ifThenElse_of_mem c α β hmem,
        evalAction_ifThenElse_of_mem c α β (hψ.mp hmem)]; exact ihα
    · rw [evalAction_ifThenElse_of_not_mem c α β hmem,
        evalAction_ifThenElse_of_not_mem c α β (mt hψ.mpr hmem)]; exact ihβ

/-- Actions with identical interpretations in `(M, c)` have identical expected utilities. -/
theorem expectedUtility_congr_evalAction {Ω : Type*} [Fintype Ω] {M : BasicModel Φ Ω}
    {F : Finset (PropFormula Φ)} {c : SelectionFunction M F} {π u : Ω → ℝ}
    {α β : Action F} (h : evalAction c α = evalAction c β) :
    expectedUtility c π u α = expectedUtility c π u β := by
  simp only [expectedUtility_def, h]

namespace IsLanguageBasedSEURep

section Basic

variable {Ω : Type*} [Fintype Ω] {F : Finset (PropFormula Φ)}
  {R : Action F → Action F → Prop} {M : BasicModel Φ Ω} {c : SelectionFunction M F}
  {π u : Ω → ℝ}

/-- Any relation with a language-based SEU representation is complete (`Std.Total`). -/
theorem total (hrep : IsLanguageBasedSEURep R M c π u) : Std.Total R where
  total α β := by
    have hiff := ((isLanguageBasedSEURep_def R M c π u).mp hrep).2
    rw [hiff α β, hiff β α]; exact le_total _ _

/-- Any relation with a language-based SEU representation is reflexive. -/
theorem refl (hrep : IsLanguageBasedSEURep R M c π u) (α : Action F) : R α α :=
  (((isLanguageBasedSEURep_def R M c π u).mp hrep).2 α α).mpr le_rfl

/-- Any relation with a language-based SEU representation is transitive. -/
theorem trans (hrep : IsLanguageBasedSEURep R M c π u) {α β γ : Action F}
    (h₁ : R α β) (h₂ : R β γ) : R α γ := by
  have hiff := ((isLanguageBasedSEURep_def R M c π u).mp hrep).2
  rw [hiff α γ]; exact ((hiff β γ).mp h₂).trans ((hiff α β).mp h₁)

/-- Characterization of indifference in a language-based SEU representation. -/
theorem indiff_iff (hrep : IsLanguageBasedSEURep R M c π u) {α β : Action F} :
    Indiff R α β ↔ expectedUtility c π u α = expectedUtility c π u β := by
  have hiff := ((isLanguageBasedSEURep_def R M c π u).mp hrep).2
  rw [_root_.Papers.arxiv_2106_11494.indiff_iff, hiff α β, hiff β α]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ le_antisymm h₂ h₁, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Characterization of strict preference in a language-based SEU representation. -/
theorem strictPref_iff (hrep : IsLanguageBasedSEURep R M c π u) {α β : Action F} :
    StrictPref R α β ↔ expectedUtility c π u α > expectedUtility c π u β := by
  have hiff := ((isLanguageBasedSEURep_def R M c π u).mp hrep).2
  rw [_root_.Papers.arxiv_2106_11494.strictPref_iff, hiff α β, hiff β α]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ lt_of_le_not_ge h₁ h₂, fun h ↦ ⟨h.le, not_le_of_gt h⟩⟩

/-- Actions with equal interpretations in `(M, c)` are indifferent under `R`. -/
theorem indiff_of_evalAction_eq (hrep : IsLanguageBasedSEURep R M c π u)
    {α β : Action F} (h : evalAction c α = evalAction c β) : Indiff R α β :=
  hrep.indiff_iff.mpr (expectedUtility_congr_evalAction h)

end Basic

/-- Any finite language-based SEU representation over an arbitrary universe yields
`HasLanguageBasedSEURep R` in the universe of `Φ`. -/
theorem hasLanguageBasedSEURep {Φ : Type v} {Ω : Type*} [Fintype Ω]
    {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    {M : BasicModel Φ Ω} {c : SelectionFunction M F} {π u : Ω → ℝ}
    (hrep : IsLanguageBasedSEURep R M c π u) :
    HasLanguageBasedSEURep R := by
  let e : Ω ≃ ULift.{v} (Fin (Fintype.card Ω)) :=
    (Fintype.equivFin Ω).trans Equiv.ulift.symm
  let _ : Nonempty Ω := M.nonempty
  let M' : BasicModel Φ (ULift.{v} (Fin (Fintype.card Ω))) :=
    { nonempty := ⟨e (Classical.arbitrary Ω)⟩, val := fun p ↦ e '' M.val p }
  have htruth : ∀ (φ : PropFormula Φ) (ω : Ω),
      e ω ∈ M'.truthSet φ ↔ ω ∈ M.truthSet φ := by
    intro φ ω
    induction φ with
    | var p => simp [M']
    | top | bot => simp
    | neg ψ ih => simp [ih]
    | and ψ χ ihψ ihχ | or ψ χ ihψ ihχ => simp [ihψ, ihχ]
  let c' : SelectionFunction M' F :=
    { select := fun ω' φ ↦ e (c.select (e.symm ω') φ)
      success := fun ω' φ ↦ (htruth φ.1 _).mpr (c.success (e.symm ω') φ) }
  have heval : ∀ (α : Action F) (ω : Ω),
      evalAction c' α (e ω) = e (evalAction c α ω) := by
    intro α ω
    induction α with
    | doAct φ => simp [c']
    | ifThenElse ψ α β ihα ihβ =>
      by_cases hmem : ω ∈ M.truthSet ψ
      · rw [evalAction_ifThenElse_of_mem c' α β ((htruth ψ ω).mpr hmem),
          evalAction_ifThenElse_of_mem c α β hmem, ihα]
      · rw [evalAction_ifThenElse_of_not_mem c' α β (mt (htruth ψ ω).mp hmem),
          evalAction_ifThenElse_of_not_mem c α β hmem, ihβ]
  obtain ⟨hprob, hiff⟩ := (isLanguageBasedSEURep_def R M c π u).mp hrep
  rw [hasLanguageBasedSEURep_def]
  refine ⟨ULift.{v} (Fin (Fintype.card Ω)), inferInstance, M', c',
    π ∘ e.symm, fun ω' ↦ u (e.symm ω'), ?_⟩
  rw [isLanguageBasedSEURep_def]
  refine ⟨hprob.comp_equiv e.symm, fun α β ↦ ?_⟩
  have hEU : ∀ γ : Action F,
      expectedUtility c' (π ∘ e.symm) (fun ω' ↦ u (e.symm ω')) γ =
        expectedUtility c π u γ := by
    intro γ; simp only [expectedUtility_def, Function.comp_apply]
    refine Fintype.sum_equiv e.symm _ _ fun ω' ↦ ?_
    have hω : ω' = e (e.symm ω') := (e.apply_symm_apply ω').symm
    rw [hω, heval γ (e.symm ω'), e.symm_apply_apply, e.symm_apply_apply]
  rw [hEU α, hEU β]; exact hiff α β

end IsLanguageBasedSEURep

end ActionInterpretationAndSEU

section SelectionLemmas

variable {Φ Ω : Type*}

/-- Under any centered selection function `c` with `⊤ ∈ F`, `do(⊤)` interprets as `id`. -/
theorem evalAction_doTop_eq_id {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (hc : c.IsCentered) (hTop : (.top : PropFormula Φ) ∈ F) :
    evalAction c (.doAct ⟨.top, hTop⟩) = id := by
  funext ω; rw [evalAction_doAct]
  exact (SelectionFunction.isCentered_iff.mp hc) ω ⟨.top, hTop⟩ (by simp)

/-- Under any centered selection function `c` with `⊤, φ ∈ F`, if `ψ` entails `φ`, then
`if ψ then do(φ)` interprets as `id`. -/
theorem evalAction_ifThen_do_eq_id {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (hc : c.IsCentered) (hTop : (.top : PropFormula Φ) ∈ F)
    {ψ φ : PropFormula Φ} (hφ : φ ∈ F) (hent : Entails ψ φ) :
    evalAction c (Action.ifThen hTop ψ (.doAct ⟨φ, hφ⟩)) = id := by
  have hc' := SelectionFunction.isCentered_iff.mp hc
  funext ω
  by_cases hω : ω ∈ M.truthSet ψ
  · rw [evalAction_ifThen_of_mem c hTop _ hω, evalAction_doAct]
    exact hc' ω ⟨φ, hφ⟩ (M.truthSet_subset_of_entails hent hω)
  · rw [evalAction_ifThen_of_not_mem c hTop _ hω]
    exact hc' ω ⟨.top, hTop⟩ (by simp)

/-- Lemma 1: if `(M, c)` is a selection model with `c` centered and `ψ`
entails `φ`, then both `if ψ then do(φ)` and `do(⊤)` interpret as the identity on `Ω`. -/
theorem evalAction_ifThen_do_eq_id_and_doTop {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)}
    (c : SelectionFunction M F) (hc : c.IsCentered) (hTop : (.top : PropFormula Φ) ∈ F)
    {ψ φ : PropFormula Φ} (hφ : φ ∈ F) (hent : Entails ψ φ) :
    evalAction c (Action.ifThen hTop ψ (.doAct ⟨φ, hφ⟩)) = id ∧
      evalAction c (.doAct ⟨.top, hTop⟩) = id :=
  ⟨evalAction_ifThen_do_eq_id c hc hTop hφ hent, evalAction_doTop_eq_id c hc hTop⟩

/-- In any language-based SEU representation whose selection function is centered, if `ψ` entails
`φ`, then `if ψ then do(φ)` and `do(⊤)` are indifferent. -/
theorem IsLanguageBasedSEURep.indiff_ifThen_do_doTop {Ω : Type*} [Fintype Ω]
    {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    {M : BasicModel Φ Ω} {c : SelectionFunction M F} {π u : Ω → ℝ}
    (hrep : IsLanguageBasedSEURep R M c π u) (hc : c.IsCentered)
    (hTop : (.top : PropFormula Φ) ∈ F) {ψ φ : PropFormula Φ} (hφ : φ ∈ F)
    (hent : Entails ψ φ) :
    Indiff R (Action.ifThen hTop ψ (.doAct ⟨φ, hφ⟩)) (.doAct ⟨.top, hTop⟩) := by
  have h := evalAction_ifThen_do_eq_id_and_doTop c hc hTop hφ hent
  exact hrep.indiff_of_evalAction_eq (h.1.trans h.2.symm)

/-- Any language-based SEU representation with a centered selection function satisfies `(Cent)`. -/
theorem IsLanguageBasedSEURep.satisfiesCent {Ω : Type*} [Fintype Ω]
    {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    {M : BasicModel Φ Ω} {c : SelectionFunction M F} {π u : Ω → ℝ}
    (hrep : IsLanguageBasedSEURep R M c π u) (hc : c.IsCentered)
    (hTop : (.top : PropFormula Φ) ∈ F) :
    SatisfiesCent hTop R := by
  rw [satisfiesCent_iff]
  exact fun ψ φ hent ↦ hrep.indiff_ifThen_do_doTop hc hTop φ.2 hent

/-- Any language-based SEU representation whose selection function is centered on the positive
support `{ω | 0 < π ω}` satisfies `(Cent)`. -/
theorem IsLanguageBasedSEURep.satisfiesCent_of_support {Ω : Type*} [Fintype Ω]
    {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    {M : BasicModel Φ Ω} {c : SelectionFunction M F} {π u : Ω → ℝ}
    (hrep : IsLanguageBasedSEURep R M c π u)
    (hsupp : ∀ (ω : Ω) (φ : F), 0 < π ω → ω ∈ M.truthSet φ.1 → c.select ω φ = ω)
    (hTop : (.top : PropFormula Φ) ∈ F) :
    SatisfiesCent hTop R := by
  have hprob : IsProbDist π := ((isLanguageBasedSEURep_def R M c π u).mp hrep).1
  rw [satisfiesCent_iff]; intro ψ φ hent
  refine hrep.indiff_iff.mpr ?_
  simp only [expectedUtility_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hpos : 0 < π ω
  · have h1 : evalAction c (Action.ifThen hTop ψ (.doAct φ)) ω = ω := by
      by_cases hω : ω ∈ M.truthSet ψ
      · rw [evalAction_ifThen_of_mem c hTop _ hω, evalAction_doAct]
        exact hsupp ω φ hpos (M.truthSet_subset_of_entails hent hω)
      · rw [evalAction_ifThen_of_not_mem c hTop _ hω]
        exact hsupp ω ⟨.top, hTop⟩ hpos (by simp)
    rw [h1, evalAction_doAct, hsupp ω ⟨.top, hTop⟩ hpos (by simp)]
  · simp [le_antisymm (not_lt.mp hpos) (hprob.nonneg ω)]

/-- Lemma 2: if `c` is induced by a language-based family of well-orders `le`
and `φ` is semantically equivalent to `φ₀ ∨ ... ∨ φ_n`, then for every atom `X : Finset Φ` there
is an index `i : Fin (n + 1)` such that for all `ψ ∈ F` sandwiched between `φs i` and `φ`,
`do(ψ)` and `do(φs i)` agree on every state in `⟦atomFormula X⟧_M`. -/
theorem exists_index_evalAction_do_eq_of_semEquiv_disjList [Fintype Φ]
    {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)} (c : SelectionFunction M F)
    {le : Ω → Ω → Ω → Prop} (hc : c.InducedBy le) (hle : IsLanguageBased M le)
    {φ : F} {n : ℕ} {φs : Fin (n + 1) → F}
    (hEq : SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1))) (X : Finset Φ) :
    ∃ i : Fin (n + 1), ∀ (ψ : F), Entails (φs i).1 ψ.1 → Entails ψ.1 φ.1 →
      ∀ ω ∈ M.truthSet (atomFormula X),
        evalAction c (.doAct ψ) ω = evalAction c (.doAct (φs i)) ω := by
  have htruth_eq : M.truthSet φ.1 = ⋃ i : Fin (n + 1), M.truthSet (φs i).1 := by
    rw [M.truthSet_eq_of_semEquiv hEq, M.truthSet_disjList_ofFn]
  by_cases hX : (M.truthSet (atomFormula X)).Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hX
    rcases Set.mem_iUnion.mp (htruth_eq ▸ c.success ω₀ φ) with ⟨i, hi⟩
    refine ⟨i, fun ψ h₁ h₂ ω hω ↦ ?_⟩
    have heqv_sel : M.TheoryEquiv (c.select ω φ) (c.select ω₀ φ) :=
      hc.theoryEquiv_select hle (M.theoryEquiv_of_mem_truthSet_atomFormula hω hω₀) φ
    have hsel_i : c.select ω φ ∈ M.truthSet (φs i).1 :=
      ((M.theoryEquiv_iff_forall_truthSet.mp heqv_sel) (φs i).1).mpr hi
    have h_eq_ψ : c.select ω ψ = c.select ω φ :=
      hc.select_eq_of_isLeast ω ψ (M.truthSet_subset_of_entails h₁ hsel_i)
        fun y hy ↦ hc.select_le ω φ (M.truthSet_subset_of_entails h₂ hy)
    have h_eq_i : c.select ω (φs i) = c.select ω φ :=
      hc.select_eq_of_isLeast ω (φs i) hsel_i fun y hy ↦
        hc.select_le ω φ ((M.truthSet_subset_of_entails h₁).trans
          (M.truthSet_subset_of_entails h₂) hy)
    simp only [evalAction_doAct, h_eq_ψ, h_eq_i]
  · exact ⟨0, fun _ _ _ ω hω ↦ absurd ⟨ω, hω⟩ hX⟩

/-- Action-level conditional consequence of `exists_index_evalAction_do_eq_of_semEquiv_disjList`. -/
theorem exists_index_evalAction_ifThen_atom_do_eq [Fintype Φ]
    {M : BasicModel Φ Ω} {F : Finset (PropFormula Φ)} (c : SelectionFunction M F)
    {le : Ω → Ω → Ω → Prop} (hc : c.InducedBy le) (hle : IsLanguageBased M le)
    (hTop : (.top : PropFormula Φ) ∈ F) {φ : F} {n : ℕ} {φs : Fin (n + 1) → F}
    (hEq : SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1))) (X : Finset Φ) :
    ∃ i : Fin (n + 1), ∀ (ψ : F), Entails (φs i).1 ψ.1 → Entails ψ.1 φ.1 →
      evalAction c (Action.ifThen hTop (atomFormula X) (.doAct ψ)) =
        evalAction c (Action.ifThen hTop (atomFormula X) (.doAct (φs i))) := by
  obtain ⟨i, hi⟩ := exists_index_evalAction_do_eq_of_semEquiv_disjList c hc hle hEq X
  refine ⟨i, fun ψ h₁ h₂ ↦ ?_⟩; funext ω
  by_cases hω : ω ∈ M.truthSet (atomFormula X)
  · rw [evalAction_ifThen_of_mem c hTop _ hω, evalAction_ifThen_of_mem c hTop _ hω]
    exact hi ψ h₁ h₂ ω hω
  · rw [evalAction_ifThen_of_not_mem c hTop _ hω, evalAction_ifThen_of_not_mem c hTop _ hω]

/-- Conditional indifference consequence of Lemma 2. -/
theorem IsLanguageBasedSEURep.exists_index_indiff_ifThen_atom_do [Fintype Φ]
    {Ω : Type*} [Fintype Ω] {F : Finset (PropFormula Φ)}
    {R : Action F → Action F → Prop} {M : BasicModel Φ Ω} {c : SelectionFunction M F}
    {π u : Ω → ℝ} (hrep : IsLanguageBasedSEURep R M c π u)
    {le : Ω → Ω → Ω → Prop} (hc : c.InducedBy le) (hle : IsLanguageBased M le)
    (hTop : (.top : PropFormula Φ) ∈ F) {φ : F} {n : ℕ} {φs : Fin (n + 1) → F}
    (hEq : SemEquiv φ.1 (disjList (List.ofFn fun i ↦ (φs i).1))) (X : Finset Φ) :
    ∃ i : Fin (n + 1), ∀ (ψ : F), Entails (φs i).1 ψ.1 → Entails ψ.1 φ.1 →
      Indiff R (Action.ifThen hTop (atomFormula X) (.doAct ψ))
        (Action.ifThen hTop (atomFormula X) (.doAct (φs i))) := by
  obtain ⟨i, hi⟩ := exists_index_evalAction_ifThen_atom_do_eq c hc hle hTop hEq X
  exact ⟨i, fun ψ h₁ h₂ ↦ hrep.indiff_of_evalAction_eq (hi ψ h₁ h₂)⟩

/-- Any language-based SEU representation induced by a language-based family of well-orders
satisfies `(SSC)`. -/
theorem IsLanguageBasedSEURep.satisfiesSSC [Fintype Φ] {Ω : Type*} [Fintype Ω]
    {F : Finset (PropFormula Φ)} {R : Action F → Action F → Prop}
    {M : BasicModel Φ Ω} {c : SelectionFunction M F} {π u : Ω → ℝ}
    (hrep : IsLanguageBasedSEURep R M c π u)
    {le : Ω → Ω → Ω → Prop} (hc : c.InducedBy le) (hle : IsLanguageBased M le)
    (hTop : (.top : PropFormula Φ) ∈ F) :
    SatisfiesSSC hTop R := by
  rw [satisfiesSSC_iff]; intro φ n φs hEq X
  obtain ⟨i, hi⟩ := hrep.exists_index_indiff_ifThen_atom_do hc hle hTop hEq X
  exact ⟨i, fun ψ h₁ h₂ ↦ condIndiff_iff.mpr (hi ψ h₁ h₂)⟩

end SelectionLemmas

end Papers.arxiv_2106_11494
