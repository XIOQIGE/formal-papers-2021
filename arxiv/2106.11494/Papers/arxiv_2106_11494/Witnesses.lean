module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adam Bjorndahl and Joseph Y. Halpern, "Language-based Decisions", arXiv:2106.11494 (v1),
https://arxiv.org/abs/2106.11494 (EPTCS 335, 2021, pp. 55-67, DOI: 10.4204/EPTCS.335.5).
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2106_11494.Representation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Papers.arxiv_2106_11494.Models

/-!
# Witness Theorems and Non-Singleton Counterexamples (`arXiv:2106.11494v1`)

Concrete, standard-Lean-axioms-only witness constructions for Adam Bjorndahl and Joseph Y.
Halpern, *Language-based Decisions*
(`language-based_decisions.tex`, `arXiv:2106.11494v1`):

1. `witness_nonSingleton_languageBasedSEURep`: nontrivial 5-state language-based SEU
   representation with two distinct theory-equivalent states demonstrating the Case-1 quotient-order
   counterexample.
2. `witness_joint_nonvacuity_representation`: unconditional joint-hypothesis witness for
   `exists_languageBasedSEURep`, `exists_languageBasedSEURep_with_languageBasedOrder`, and
   `canonicalSEURep_of_axioms`.
3. `witness_isWellOrderRel_not_isLanguageBased`: centered family of well-orders on the 5-state
   model failing `IsLanguageBased`.
-/

public section

namespace Papers.arxiv_2106_11494

open PropositionalLogic Order ProbabilityTheory

private def rankOrder {α : Type*} (rk : α → ℕ) (ω x y : α) : Prop :=
  x = ω ∨ (y ≠ ω ∧ rk x ≤ rk y)

private lemma rankOrder_isLinearOrder {α : Type*} {rk : α → ℕ}
    (hrk : Function.Injective rk) (ω : α) : IsLinearOrder α (rankOrder rk ω) where
  refl x := (em (x = ω)).elim Or.inl fun hx ↦ Or.inr ⟨hx, le_rfl⟩
  trans x y z hxy hyz := by
    rcases hxy with rfl | ⟨hy, hxy⟩
    · exact Or.inl rfl
    · rcases hyz with rfl | ⟨hz, hyz⟩
      · exact absurd rfl hy
      · exact Or.inr ⟨hz, hxy.trans hyz⟩
  antisymm x y hxy hyx := by
    rcases hxy with rfl | ⟨hy, hxy⟩
    · rcases hyx with h | ⟨hx, _⟩
      · exact h.symm
      · exact absurd rfl hx
    · rcases hyx with rfl | ⟨_, hyx⟩
      · exact absurd rfl hy
      · exact hrk (le_antisymm hxy hyx)
  total x y := by
    by_cases hx : x = ω
    · exact Or.inl (Or.inl hx)
    · by_cases hy : y = ω
      · exact Or.inr (Or.inl hy)
      · rcases le_total (rk x) (rk y) with h | h
        · exact Or.inl (Or.inr ⟨hy, h⟩)
        · exact Or.inr (Or.inr ⟨hx, h⟩)

private lemma rankOrder_isWellOrderRel {α : Type*} [Finite α] {rk : α → ℕ}
    (hrk : Function.Injective rk) (ω : α) : IsWellOrderRel (rankOrder rk ω) :=
  isWellOrderRel_of_finite (rankOrder_isLinearOrder hrk ω)

private lemma rankOrder_isCenteredOrder {α : Type*} (rk : α → ℕ) :
    IsCenteredOrder (rankOrder rk) := by
  rw [isCenteredOrder_def]; intro ω _; exact Or.inl rfl

private noncomputable def richFin2 : Finset (PropFormula (Fin 2)) :=
  {.top, .var 0, .var 1} ∪ (Finset.univ : Finset (Finset (Fin 2))).image atomFormula ∪
    ((Finset.univ : Finset (Finset (Fin 2))) ×ˢ (Finset.univ : Finset (Finset (Fin 2)))).image
      fun p ↦ .or (atomFormula p.1) (atomFormula p.2)

private lemma mem_richFin2_facts :
    (.top : PropFormula (Fin 2)) ∈ richFin2 ∧ (.var (0 : Fin 2) : PropFormula (Fin 2)) ∈ richFin2 ∧
    (.var (1 : Fin 2) : PropFormula (Fin 2)) ∈ richFin2 ∧
    (∀ X : Finset (Fin 2), atomFormula X ∈ richFin2) ∧
    (∀ X Y : Finset (Fin 2), .or (atomFormula X) (atomFormula Y) ∈ richFin2) := by
  refine ⟨by simp [richFin2], by simp [richFin2], by simp [richFin2], ?_, ?_⟩ <;>
    intro <;> simp [richFin2]

private def model5 : BasicModel (Fin 2) (Fin 5) where
  nonempty := ⟨0⟩
  val p := if p = 0 then {2, 4} else {3, 4}

private def atomState5 (X : Finset (Fin 2)) : Fin 5 :=
  if (0 : Fin 2) ∈ X then (if (1 : Fin 2) ∈ X then 4 else 2)
  else (if (1 : Fin 2) ∈ X then 3 else 0)

private lemma atomState5_mem (X : Finset (Fin 2)) :
    atomState5 X ∈ model5.truthSet (atomFormula X) := by
  rw [BasicModel.truthSet_def, mem_truthSet_atomFormula_iff]; intro p
  fin_cases p <;> by_cases h0 : (0 : Fin 2) ∈ X <;> by_cases h1 : (1 : Fin 2) ∈ X <;>
    simp [atomState5, model5, h0, h1]

private lemma model5_isRich : model5.IsRich richFin2 := by
  rw [BasicModel.isRich_iff]; intro φ hφ
  simp only [richFin2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists] at hφ
  rcases hφ with ((rfl | rfl | rfl) | ⟨X, rfl⟩) | ⟨X, Y, rfl⟩
  · exact ⟨0, by simp⟩
  · exact ⟨2, by simp [model5]⟩
  · exact ⟨3, by simp [model5]⟩
  · exact ⟨atomState5 X, atomState5_mem X⟩
  · exact ⟨atomState5 X, by simp [atomState5_mem X]⟩

private lemma model5_theoryEquiv_iff (a b : Fin 5) :
    model5.TheoryEquiv a b ↔ a = b ∨ (a.val ≤ 1 ∧ b.val ≤ 1) := by
  rw [BasicModel.theoryEquiv_iff_forall_var]
  fin_cases a <;> fin_cases b <;> simp [model5]

private lemma model5_le_isLanguageBased : IsLanguageBased model5 (rankOrder Fin.val) := by
  refine isLanguageBased_of_convex (rankOrder_isWellOrderRel Fin.val_injective) ?_ ?_
  · intro ω ω₁ ω₂ ω₃ h12 h13 h32
    rw [model5_theoryEquiv_iff] at h12 ⊢
    rcases h12 with rfl | ⟨h1, h2⟩
    · exact Or.inl ((rankOrder_isLinearOrder Fin.val_injective ω).antisymm ω₃ ω₁ h32 h13)
    · rcases h13 with rfl | ⟨h3ne, h13le⟩ <;> rcases h32 with h32eq | ⟨_, h32le⟩
      · exact Or.inl h32eq
      · exact Or.inr ⟨by omega, h1⟩
      · exact absurd h32eq h3ne
      · exact Or.inr ⟨by omega, h1⟩
  · intro ω ω' ω₁ ω₂ hω h12
    rw [model5_theoryEquiv_iff] at hω h12
    rcases hω with rfl | ⟨h0ω, h0ω'⟩
    · exact Iff.rfl
    · have hnot : ¬ (ω₁.val ≤ 1 ∧ ω₂.val ≤ 1) := fun h ↦ h12 (Or.inr h)
      have hne : ω₁ ≠ ω₂ := fun h ↦ h12 (Or.inl h)
      simp only [rankOrder, Fin.ext_iff]; omega

private lemma model5_truthSet_atom_pos {X : Finset (Fin 2)}
    (hne : (0 : Fin 2) ∈ X ∨ (1 : Fin 2) ∈ X) {ω : Fin 5}
    (hω : ω ∈ model5.truthSet (atomFormula X)) : ω = atomState5 X := by
  rw [BasicModel.truthSet_def, mem_truthSet_atomFormula_iff] at hω
  have h0 := hω 0; have h1 := hω 1
  fin_cases ω <;> by_cases h0X : (0 : Fin 2) ∈ X <;> by_cases h1X : (1 : Fin 2) ∈ X <;>
    simp_all [atomState5, model5]

theorem witness_nonSingleton_languageBasedSEURep :
    ∃ (M : BasicModel (Fin 2) (Fin 5)) (F : Finset (PropFormula (Fin 2)))
      (le : Fin 5 → Fin 5 → Fin 5 → Prop) (c : SelectionFunction M F)
      (π u : Fin 5 → ℝ) (R : Action F → Action F → Prop),
      ((.top : PropFormula (Fin 2)) ∈ F ∧ (.var (0 : Fin 2) : PropFormula (Fin 2)) ∈ F ∧
        (.var (1 : Fin 2) : PropFormula (Fin 2)) ∈ F ∧
        (∀ X : Finset (Fin 2), atomFormula X ∈ F) ∧
        (∀ X Y : Finset (Fin 2), .or (atomFormula X) (atomFormula Y) ∈ F) ∧ M.IsRich F) ∧
      ((0 : Fin 5) ≠ 1 ∧ M.TheoryEquiv 0 1) ∧
      (c.InducedBy le ∧ c.IsCentered ∧ IsLanguageBased M le) ∧
      IsLanguageBasedSEURep R M c π u ∧ (∃ α β : Action F, StrictPref R α β) ∧
      (¬ ∃ q : Quotient M.theoryEquivSetoid → Quotient M.theoryEquivSetoid → Prop,
        ∀ a b : Fin 5,
          q (Quotient.mk M.theoryEquivSetoid a) (Quotient.mk M.theoryEquivSetoid b) ↔
            le 0 a b) ∧
      (¬ ∀ a a' b b' : Fin 5,
        M.TheoryEquiv a a' → M.TheoryEquiv b b' → (le 0 a b ↔ le 0 a' b')) := by
  let le : Fin 5 → Fin 5 → Fin 5 → Prop := rankOrder Fin.val
  have hwo : ∀ ω, IsWellOrderRel (le ω) := rankOrder_isWellOrderRel Fin.val_injective
  let c : SelectionFunction model5 richFin2 :=
    SelectionFunction.ofWellOrders model5 richFin2 le hwo model5_isRich
  have hc_ind : c.InducedBy le :=
    SelectionFunction.ofWellOrders_inducedBy model5 richFin2 le hwo model5_isRich
  have hc_cent : c.IsCentered :=
    hc_ind.isCentered_of_isCenteredOrder (rankOrder_isCenteredOrder _)
  let π : Fin 5 → ℝ := fun _ ↦ (1 : ℝ) / 5
  let u : Fin 5 → ℝ := fun ω ↦ (ω.val : ℝ)
  let R : Action richFin2 → Action richFin2 → Prop :=
    fun α β ↦ expectedUtility c π u α ≥ expectedUtility c π u β
  have hprob : IsProbDist π := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num⟩
  have hrep : IsLanguageBasedSEURep R model5 c π u :=
    (isLanguageBasedSEURep_def R model5 c π u).mpr ⟨hprob, fun _ _ ↦ Iff.rfl⟩
  have h01 : model5.TheoryEquiv 0 1 :=
    (model5_theoryEquiv_iff 0 1).mpr (Or.inr ⟨by decide, by decide⟩)
  have hmemF := mem_richFin2_facts
  refine ⟨model5, richFin2, le, c, π, u, R,
    ⟨hmemF.1, hmemF.2.1, hmemF.2.2.1, hmemF.2.2.2.1, hmemF.2.2.2.2, model5_isRich⟩,
    ⟨by decide, h01⟩, ⟨hc_ind, hc_cent, model5_le_isLanguageBased⟩, hrep, ?_,
    not_exists_quotientRel_iff_of_theoryEquiv_ne (by decide : (0 : Fin 5) ≠ 1) h01
      (hwo 0).isLinearOrder,
    not_all_pairs_congr_of_theoryEquiv_ne (by decide : (0 : Fin 5) ≠ 1) h01
      (hwo 0).isLinearOrder⟩
  let φ₁ : richFin2 := ⟨atomFormula ({0, 1} : Finset (Fin 2)), hmemF.2.2.2.1 _⟩
  let φ₂ : richFin2 := ⟨atomFormula ({0} : Finset (Fin 2)), hmemF.2.2.2.1 _⟩
  refine ⟨.doAct φ₁, .doAct φ₂, hrep.strictPref_iff.mpr ?_⟩
  have hα : ∀ ω : Fin 5, evalAction c (.doAct φ₁) ω = 4 := fun ω ↦ by
    rw [evalAction_doAct]
    exact model5_truthSet_atom_pos (Or.inl (by decide)) (c.success ω φ₁)
  have hβ : ∀ ω : Fin 5, evalAction c (.doAct φ₂) ω = 2 := fun ω ↦ by
    rw [evalAction_doAct]
    exact model5_truthSet_atom_pos (Or.inl (by decide)) (c.success ω φ₂)
  simp only [expectedUtility_def, hα, hβ, u, π]; norm_num

private def atomCode (X : Finset (Fin 2)) : ℕ :=
  (if (0 : Fin 2) ∈ X then 1 else 0) + (if (1 : Fin 2) ∈ X then 2 else 0)

private lemma atomCode_injective : Function.Injective atomCode := by
  intro X Y h; ext p
  fin_cases p <;> by_cases h0X : (0 : Fin 2) ∈ X <;> by_cases h1X : (1 : Fin 2) ∈ X <;>
    by_cases h0Y : (0 : Fin 2) ∈ Y <;> by_cases h1Y : (1 : Fin 2) ∈ Y <;> simp_all [atomCode]

private def model2 : BasicModel (Fin 2) (Finset (Fin 2)) where
  nonempty := ⟨∅⟩
  val p := {X : Finset (Fin 2) | p ∈ X}

private lemma model2_truthSet_atomFormula (X Y : Finset (Fin 2)) :
    Y ∈ model2.truthSet (atomFormula X) ↔ Y = X := by
  rw [BasicModel.truthSet_def, mem_truthSet_atomFormula_iff]
  simp only [model2, Set.mem_ofPred_eq, Finset.ext_iff]

private lemma model2_isRich : model2.IsRich richFin2 := by
  rw [BasicModel.isRich_iff]; intro φ hφ
  simp only [richFin2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists] at hφ
  rcases hφ with ((rfl | rfl | rfl) | ⟨X, rfl⟩) | ⟨X, Y, rfl⟩
  · exact ⟨∅, by simp⟩
  · exact ⟨{0}, by simp [model2]⟩
  · exact ⟨{1}, by simp [model2]⟩
  · exact ⟨X, (model2_truthSet_atomFormula X X).mpr rfl⟩
  · exact ⟨X, by simp [(model2_truthSet_atomFormula X X).mpr rfl]⟩

private lemma richFin2_satisfiable : ∀ φ ∈ richFin2, IsSatisfiable φ := by
  intro φ hφ
  obtain ⟨X, hX⟩ := (BasicModel.isRich_iff.mp model2_isRich) φ hφ
  rw [BasicModel.truthSet_def, mem_truthSet_iff_eval] at hX
  exact ⟨valAt model2.val X, hX⟩

private lemma model2_le_isLanguageBased : IsLanguageBased model2 (rankOrder atomCode) := by
  refine isLanguageBased_of_convex (rankOrder_isWellOrderRel atomCode_injective) ?_ ?_ <;>
    intro ω
  · intro ω₁ ω₂ ω₃ h12 h13 h32
    rw [BasicModel.theoryEquiv_iff_forall_var] at h12 ⊢
    simp only [model2, Set.mem_ofPred_eq, ← Finset.ext_iff] at h12 ⊢
    subst h12; exact (rankOrder_isLinearOrder atomCode_injective ω).antisymm ω₃ ω₁ h32 h13
  · intro ω' ω₁ ω₂ hω _
    rw [BasicModel.theoryEquiv_iff_forall_var] at hω
    simp only [model2, Set.mem_ofPred_eq, ← Finset.ext_iff] at hω
    subst hω; exact Iff.rfl

theorem witness_joint_nonvacuity_representation :
    ∃ (F : Finset (PropFormula (Fin 2))) (_ : ∀ φ ∈ F, PropositionalLogic.IsSatisfiable φ)
      (hTop : (.top : PropFormula (Fin 2)) ∈ F)
      (hAtoms : ∀ X : Finset (Fin 2), PropositionalLogic.atomFormula X ∈ F)
      (hDisj : ∀ X Y : Finset (Fin 2),
        .or (PropositionalLogic.atomFormula X) (PropositionalLogic.atomFormula Y) ∈ F)
      (R : Action F → Action F → Prop),
      (∀ α β : Action F, R α β ∨ R β α) ∧ SatisfiesCanc R ∧ SatisfiesCent hTop R ∧
      SatisfiesSSC hTop R ∧ SatisfiesTrans hTop hAtoms hDisj R ∧
      (∃ α β : Action F, StrictPref R α β) ∧
      (∃ W X Y : Finset (Fin 2),
        Order.StrictPart (atomPreorder hTop hAtoms hDisj R W) X Y) := by
  let hmemF := mem_richFin2_facts
  let hTop : (.top : PropFormula (Fin 2)) ∈ richFin2 := hmemF.1
  let hAtoms : ∀ X : Finset (Fin 2), atomFormula X ∈ richFin2 := hmemF.2.2.2.1
  let hDisj : ∀ X Y : Finset (Fin 2), .or (atomFormula X) (atomFormula Y) ∈ richFin2 :=
    hmemF.2.2.2.2
  let le : Finset (Fin 2) → Finset (Fin 2) → Finset (Fin 2) → Prop := rankOrder atomCode
  have hwo : ∀ W, IsWellOrderRel (le W) := rankOrder_isWellOrderRel atomCode_injective
  let c : SelectionFunction model2 richFin2 :=
    SelectionFunction.ofWellOrders model2 richFin2 le hwo model2_isRich
  have hc_ind : c.InducedBy le :=
    SelectionFunction.ofWellOrders_inducedBy model2 richFin2 le hwo model2_isRich
  have hc_cent : c.IsCentered :=
    hc_ind.isCentered_of_isCenteredOrder (rankOrder_isCenteredOrder atomCode)
  let π : Finset (Fin 2) → ℝ := fun _ ↦ (1 : ℝ) / 4
  let u : Finset (Fin 2) → ℝ := fun X ↦ (atomCode X : ℝ)
  let R : Action richFin2 → Action richFin2 → Prop :=
    fun α β ↦ expectedUtility c π u α ≥ expectedUtility c π u β
  have hcard : (Finset.univ : Finset (Finset (Fin 2))).card = 4 := by decide
  have hprob : IsProbDist π := isProbDist_iff.mpr ⟨fun _ ↦ by norm_num, by
    simp only [π, Finset.sum_const, hcard, nsmul_eq_mul]; norm_num⟩
  have hrep : IsLanguageBasedSEURep R model2 c π u :=
    (isLanguageBasedSEURep_def R model2 c π u).mpr ⟨hprob, fun _ _ ↦ Iff.rfl⟩
  have hpre_iff : ∀ W X Y : Finset (Fin 2), atomPreorder hTop hAtoms hDisj R W X Y ↔ le W X Y := by
    intro W X Y
    let φor : richFin2 := ⟨.or (atomFormula X) (atomFormula Y), hDisj X Y⟩
    let φX : richFin2 := ⟨atomFormula X, hAtoms X⟩
    let α : Action richFin2 := Action.ifThen hTop (atomFormula W) (.doAct φor)
    let β : Action richFin2 := Action.ifThen hTop (atomFormula W) (.doAct φX)
    have hselX : c.select W φX = X := (model2_truthSet_atomFormula X _).mp (c.success W φX)
    have heval_ne : ∀ Z : Finset (Fin 2), Z ≠ W → evalAction c α Z = evalAction c β Z :=
      fun Z hZW ↦ by
        have hnot : Z ∉ model2.truthSet (atomFormula W) := by
          rw [model2_truthSet_atomFormula]; exact hZW
        rw [evalAction_ifThen_of_not_mem c hTop _ hnot, evalAction_ifThen_of_not_mem c hTop _ hnot]
    rw [atomPreorder_iff, condIndiff_iff, hrep.indiff_iff]
    refine ⟨fun heq ↦ ?_, fun hle ↦ ?_⟩
    · rw [expectedUtility_def, expectedUtility_def] at heq
      have hsplit : ∀ γ : Action richFin2,
          π W * u (evalAction c γ W) + ∑ Z ∈ Finset.univ.erase W, π Z * u (evalAction c γ Z) =
            ∑ Z : Finset (Fin 2), π Z * u (evalAction c γ Z) := fun γ ↦
        Finset.add_sum_erase Finset.univ (fun Z ↦ π Z * u (evalAction c γ Z)) (Finset.mem_univ W)
      have herase : ∑ Z ∈ Finset.univ.erase W, π Z * u (evalAction c α Z) =
          ∑ Z ∈ Finset.univ.erase W, π Z * u (evalAction c β Z) :=
        Finset.sum_congr rfl fun Z hZ ↦ by rw [heval_ne Z (Finset.mem_erase.mp hZ).1]
      have hW_eq : π W * u (evalAction c α W) = π W * u (evalAction c β W) := by
        have h1 := hsplit α; have h2 := hsplit β; linarith
      have hsel_eq : evalAction c α W = evalAction c β W :=
        atomCode_injective (Nat.cast_injective (R := ℝ)
          (mul_left_cancel₀ (by simp only [π]; norm_num) hW_eq))
      have hWmem : W ∈ model2.truthSet (atomFormula W) := (model2_truthSet_atomFormula W W).mpr rfl
      rw [evalAction_ifThen_of_mem c hTop _ hWmem, evalAction_doAct,
        evalAction_ifThen_of_mem c hTop _ hWmem, evalAction_doAct, hselX] at hsel_eq
      have hYmem : Y ∈ model2.truthSet φor.1 := by
        simp [φor, (model2_truthSet_atomFormula Y Y).mpr rfl]
      simpa [hsel_eq] using hc_ind.select_le W φor hYmem
    · refine expectedUtility_congr_evalAction (funext fun Z ↦ ?_)
      by_cases hZW : Z = W
      · subst hZW
        have hZmem : Z ∈ model2.truthSet (atomFormula Z) :=
          (model2_truthSet_atomFormula Z Z).mpr rfl
        rw [evalAction_ifThen_of_mem c hTop _ hZmem, evalAction_doAct,
          evalAction_ifThen_of_mem c hTop _ hZmem, evalAction_doAct, hselX]
        refine hc_ind.select_eq_of_isLeast Z φor
          (by simp [φor, (model2_truthSet_atomFormula X X).mpr rfl]) fun U hU ↦ ?_
        simp only [φor, BasicModel.truthSet_or, Set.mem_union, model2_truthSet_atomFormula] at hU
        rcases hU with hUX | hUY
        · rw [hUX]; exact (hwo Z).refl X
        · rw [hUY]; exact hle
      · exact heval_ne Z hZW
  refine ⟨richFin2, richFin2_satisfiable, hTop, hAtoms, hDisj, R,
    fun α β ↦ hrep.total.total α β, hrep.satisfiesCanc, hrep.satisfiesCent hc_cent hTop,
    hrep.satisfiesSSC hc_ind model2_le_isLanguageBased hTop, ?_, ?_, ?_⟩
  · rw [satisfiesTrans_iff]; intro W X Y Z hXY hYZ
    rw [hpre_iff] at hXY hYZ ⊢; exact (hwo W).trans hXY hYZ
  · let φ₁ : richFin2 := ⟨atomFormula ({0, 1} : Finset (Fin 2)), hAtoms _⟩
    let φ₀ : richFin2 := ⟨atomFormula (∅ : Finset (Fin 2)), hAtoms _⟩
    refine ⟨.doAct φ₁, .doAct φ₀, hrep.strictPref_iff.mpr ?_⟩
    have hα : ∀ Z : Finset (Fin 2), evalAction c (.doAct φ₁) Z = {0, 1} := fun Z ↦ by
      rw [evalAction_doAct]; exact (model2_truthSet_atomFormula {0, 1} _).mp (c.success Z φ₁)
    have hβ : ∀ Z : Finset (Fin 2), evalAction c (.doAct φ₀) Z = ∅ := fun Z ↦ by
      rw [evalAction_doAct]; exact (model2_truthSet_atomFormula ∅ _).mp (c.success Z φ₀)
    have hcode1 : atomCode ({0, 1} : Finset (Fin 2)) = 3 := by decide
    have hcode0 : atomCode (∅ : Finset (Fin 2)) = 0 := by decide
    simp only [expectedUtility_def, hα, hβ, u, π, hcode1, hcode0, Finset.sum_const, hcard,
      nsmul_eq_mul]; norm_num
  · refine ⟨∅, ∅, {0}, ?_⟩
    rw [Order.strictPart_iff, hpre_iff, hpre_iff]
    refine ⟨Or.inl rfl, fun h ↦ ?_⟩
    rcases h with h0 | ⟨_, hle⟩
    · exact (by decide : ({0} : Finset (Fin 2)) ≠ ∅) h0
    · have hc0 : atomCode (∅ : Finset (Fin 2)) = 0 := by decide
      have hc1 : atomCode ({0} : Finset (Fin 2)) = 1 := by decide
      omega

private def badRank : Fin 5 → ℕ
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4

private lemma badRank_injective : Function.Injective badRank := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [badRank]

theorem witness_isWellOrderRel_not_isLanguageBased :
    ∃ (M : BasicModel (Fin 2) (Fin 5)) (leBad : Fin 5 → Fin 5 → Fin 5 → Prop),
      (0 : Fin 5) ≠ 1 ∧ M.TheoryEquiv 0 1 ∧
      (∀ ω, IsWellOrderRel (leBad ω)) ∧ IsCenteredOrder leBad ∧ ¬ IsLanguageBased M leBad := by
  let leBad : Fin 5 → Fin 5 → Fin 5 → Prop := rankOrder badRank
  refine ⟨model5, leBad, by decide, (model5_theoryEquiv_iff 0 1).mpr (Or.inr ⟨by decide,
    by decide⟩),
    rankOrder_isWellOrderRel badRank_injective, rankOrder_isCenteredOrder badRank, fun hlang ↦ ?_⟩
  have hconv := (isLanguageBased_iff.mp hlang).2.1 0 0 1 2
    ((model5_theoryEquiv_iff 0 1).mpr (Or.inr ⟨by decide, by decide⟩))
    (Or.inl rfl) (Or.inr ⟨by decide, by decide⟩)
  rw [model5_theoryEquiv_iff] at hconv
  rcases hconv with h | ⟨h2, _⟩
  · exact (by decide : (2 : Fin 5) ≠ 0) h
  · exact (by decide : ¬ (2 : Fin 5).val ≤ 1) h2

end Papers.arxiv_2106_11494
