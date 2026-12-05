module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Singleton, "A Logic of Expertise",
   arXiv:2107.10832, https://arxiv.org/abs/2107.10832. Original paper copyright (c) 2021 Joseph
   Singleton, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Setoid.Basic
public import Papers.arxiv_2107_10832.Axiomatisation

import Mathlib.Data.Quot
import Mathlib.Order.Zorn
import Mathlib.Tactic.Tauto

/-!
# Completeness of the Logic of Expertise

Formalizes the completeness half of Section 4 (`sec:axiomatisation`) of Joseph Singleton,
*"A Logic of Expertise"* (`arXiv:2107.10832`):
- augmented expertise frames and models `(X, P, R_A, v)` with `R_P ⊆ R_A` and `⊨^aug`,
- `L_{SA}`-consistency, maximally consistent sets (MCS), and Lindenbaum's Lemma (via Zorn's Lemma),
- the canonical augmented model `(X, P, R_A, v)` and Truth Lemma,
- Lemma 3 (`lemma:completeness_augmented`): completeness of `L_{SA}` with respect to augmented
  frames,
- generated sub-frames and sub-models,
- Lemma 4 (`lemma:completeness_lsa`): completeness of `L_{SA}` with respect to expertise frames,
- Theorem 2 (`thm:axiomatisation`): soundness and completeness of `L` with respect to expertise
  frames.

## Main definitions

- `AugmentedFrame` and `AugmentedModel`: augmented expertise frames and models.
- `AugmentedModel.Satisfies` and `ValidAug`: augmented satisfaction `⊨^aug` and validity.
- `DerivesSA`, `Consistent`, `IsMCS`, and `MCS`: syntactic consistency and maximally consistent
  sets for `L_{SA}`.
- `canonicalAugmentedFrame` and `canonicalAugmentedModel`: canonical augmented model over `MCS`.
- `AugmentedFrame.generatedSubframe` and `AugmentedModel.generatedSubmodel`: generated submodel on
  an `R_A`-equivalence class.

## Main results

- `exists_mcs_superset`: Lindenbaum's Lemma for `L_{SA}`.
- `canonical_truth_lemma`: Truth Lemma `N, Δ ⊨^aug φ ↔ φ ∈ Δ`.
- `lemma_completeness_augmented`: Lemma 3 (`lemma:completeness_augmented`).
- `generatedSubmodel_satisfies_iff`: preservation of `⊨^aug` in generated submodels (Footnote 6).
- `lemma_completeness_lsa`: Lemma 4 (`lemma:completeness_lsa`).
- `completeness_L` and `thm_axiomatisation`: Theorem 2 (`thm:axiomatisation`).
-/

public section

namespace Papers.arxiv_2107_10832

universe u v

/-! ### Augmented Expertise Frames and Models -/

/-- An *augmented expertise frame* `(X, P, R_A)` consists of an expertise frame `(X, P)` together
with an equivalence relation `R_A` on `X` satisfying `R_P ⊆ R_A` (Section 4). -/
@[ext]
structure AugmentedFrame (X : Type u) : Type u where
  /-- The underlying expertise set `P`. -/
  expertise : ExpertiseSet X
  /-- The equivalence relation `R_A` interpreting `A`. -/
  relA : Setoid X
  /-- Inclusion condition `R_P ⊆ R_A`. -/
  rel_le : expertise.toSetoid ≤ relA

/-- An *augmented expertise model* `N = (X, P, R_A, v)` equips an augmented expertise frame with
a propositional valuation `v : Atom → Set X`. -/
@[ext]
structure AugmentedModel (X : Type u) (Atom : Type v) : Type (max u v) where
  /-- The underlying augmented expertise frame. -/
  frame : AugmentedFrame X
  /-- Propositional valuation. -/
  val : Atom → Set X

namespace AugmentedModel

variable {X : Type u} {Atom : Type v}

/-- Augmented satisfaction `N, x ⊨^aug φ` for `ℒ_{SA}` formulas (Section 4), where `A φ` is
interpreted relationally via `R_A`. -/
def Satisfies (N : AugmentedModel X Atom) : X → FormulaSA Atom → Prop
  | x, .atom p => x ∈ N.val p
  | x, .neg φ => ¬ N.Satisfies x φ
  | x, .and φ ψ => N.Satisfies x φ ∧ N.Satisfies x ψ
  | x, .sound φ => ∀ A ∈ N.frame.expertise, {y | N.Satisfies y φ} ⊆ A → x ∈ A
  | x, .univ φ => ∀ y : X, N.frame.relA x y → N.Satisfies y φ

/-- Truth set `‖φ‖_N^aug` in an augmented model. -/
def truthSet (N : AugmentedModel X Atom) (φ : FormulaSA Atom) : Set X :=
  {x | N.Satisfies x φ}

/-- Membership in `AugmentedModel.truthSet`. -/
@[simp]
theorem mem_truthSet (N : AugmentedModel X Atom) (x : X) (φ : FormulaSA Atom) :
    x ∈ N.truthSet φ ↔ N.Satisfies x φ :=
  Iff.rfl

/-- Augmented satisfaction of an atom. -/
@[simp]
theorem satisfies_atom (N : AugmentedModel X Atom) (x : X) (p : Atom) :
    N.Satisfies x (.atom p) ↔ x ∈ N.val p :=
  Iff.rfl

/-- Augmented satisfaction of negation. -/
@[simp]
theorem satisfies_neg (N : AugmentedModel X Atom) (x : X) (φ : FormulaSA Atom) :
    N.Satisfies x (.neg φ) ↔ ¬ N.Satisfies x φ :=
  Iff.rfl

/-- Augmented satisfaction of conjunction. -/
@[simp]
theorem satisfies_and (N : AugmentedModel X Atom) (x : X) (φ ψ : FormulaSA Atom) :
    N.Satisfies x (.and φ ψ) ↔ N.Satisfies x φ ∧ N.Satisfies x ψ :=
  Iff.rfl

/-- Augmented satisfaction of soundness `S φ`. -/
@[simp]
theorem satisfies_sound (N : AugmentedModel X Atom) (x : X) (φ : FormulaSA Atom) :
    N.Satisfies x (.sound φ) ↔ ∀ A ∈ N.frame.expertise, N.truthSet φ ⊆ A → x ∈ A :=
  Iff.rfl

/-- Augmented satisfaction of `A φ` via `R_A`. -/
@[simp]
theorem satisfies_univ (N : AugmentedModel X Atom) (x : X) (φ : FormulaSA Atom) :
    N.Satisfies x (.univ φ) ↔ ∀ y : X, N.frame.relA x y → N.Satisfies y φ :=
  Iff.rfl

/-- Relational characterization of `S φ` in an augmented model via `R_P`. -/
theorem satisfies_sound_iff_exists (N : AugmentedModel X Atom) (x : X) (φ : FormulaSA Atom) :
    N.Satisfies x (.sound φ) ↔ ∃ y : X, N.Satisfies y φ ∧ N.frame.expertise.toSetoid x y := by
  rw [satisfies_sound, N.frame.expertise.forall_superset_mem_iff_exists_toSetoid]
  rfl

/-- Augmented model validity `N ⊨^aug φ`. -/
def Valid (N : AugmentedModel X Atom) (φ : FormulaSA Atom) : Prop :=
  ∀ x : X, N.Satisfies x φ

/-- Characterization of `AugmentedModel.Valid`. -/
theorem valid_iff (N : AugmentedModel X Atom) (φ : FormulaSA Atom) :
    N.Valid φ ↔ ∀ x : X, N.Satisfies x φ :=
  Iff.rfl

end AugmentedModel

/-- Global validity `⊨^aug φ` across all augmented expertise frames. -/
def ValidAug {Atom : Type u} (φ : FormulaSA Atom) : Prop :=
  ∀ (X : Type u) (N : AugmentedModel X Atom), N.Valid φ

/-- Characterization of `ValidAug`. -/
theorem validAug_iff {Atom : Type u} (φ : FormulaSA Atom) :
    ValidAug φ ↔ ∀ (X : Type u) (N : AugmentedModel X Atom) (x : X), N.Satisfies x φ :=
  Iff.rfl

/-! ### Syntactic Derivability, Consistency, and Maximally Consistent Sets for `L_{SA}` -/

/-- Iterated material implication `α₁ → (α₂ → ⋯ → (αₙ → φ))` in `ℒ_{SA}`. -/
@[expose] def FormulaSA.impList {Atom : Type u} (L : List (FormulaSA Atom)) (φ : FormulaSA Atom) :
    FormulaSA Atom :=
  L.foldr FormulaSA.imp φ

/-- Propositional evaluation of `FormulaSA.impList`. -/
theorem FormulaSA.evalProp_impList_eq_true {Atom : Type u} (v : FormulaSA Atom → Bool)
    (L : List (FormulaSA Atom)) (φ : FormulaSA Atom) :
    (FormulaSA.impList L φ).evalProp v = true ↔
      ((∀ a ∈ L, a.evalProp v = true) → φ.evalProp v = true) := by
  induction L with
  | nil =>
    simp [FormulaSA.impList]
  | cons a L ih =>
    simp only [FormulaSA.impList, List.foldr_cons, FormulaSA.evalProp_imp, Bool.or_eq_true,
      Bool.not_eq_true', List.mem_cons, forall_eq_or_imp]
    rw [← FormulaSA.impList, ih]
    cases a.evalProp v <;> simp

private theorem provableLSA_impList_mono {Atom : Type u} {L₁ L₂ : List (FormulaSA Atom)}
    (hsub : ∀ a ∈ L₁, a ∈ L₂) (φ : FormulaSA Atom) :
    ProvableLSA ((FormulaSA.impList L₁ φ).imp (FormulaSA.impList L₂ φ)) := by
  apply provableLSA_of_evalProp
  intro v
  rw [FormulaSA.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
  by_cases h1 : (FormulaSA.impList L₁ φ).evalProp v = true
  · right
    rw [FormulaSA.evalProp_impList_eq_true] at h1 ⊢
    intro h2
    exact h1 (fun a ha ↦ h2 a (hsub a ha))
  · left
    exact Bool.eq_false_iff.mpr h1

/-- Finitary derivability `Γ ⊢_{L_{SA}} φ`: there is a finite list `L ⊆ Γ` with
`⊢_{L_{SA}} L → φ`. -/
@[expose] def DerivesSA {Atom : Type u} (Γ : Set (FormulaSA Atom))
    (φ : FormulaSA Atom) : Prop :=
  ∃ L : List (FormulaSA Atom), (∀ a ∈ L, a ∈ Γ) ∧ ProvableLSA (FormulaSA.impList L φ)

/-- Characterization of `DerivesSA`. -/
theorem derivesSA_iff {Atom : Type u} (Γ : Set (FormulaSA Atom)) (φ : FormulaSA Atom) :
    DerivesSA Γ φ ↔
      ∃ L : List (FormulaSA Atom), (∀ a ∈ L, a ∈ Γ) ∧ ProvableLSA (FormulaSA.impList L φ) :=
  Iff.rfl

/-- A set `Γ` of `ℒ_{SA}` formulas is `L_{SA}`-consistent if it does not derive every formula. -/
@[expose] def Consistent {Atom : Type u} (Γ : Set (FormulaSA Atom)) : Prop :=
  ¬ ∀ φ : FormulaSA Atom, DerivesSA Γ φ

/-- Characterization of `Consistent`. -/
theorem consistent_iff {Atom : Type u} (Γ : Set (FormulaSA Atom)) :
    Consistent Γ ↔ ¬ ∀ φ : FormulaSA Atom, DerivesSA Γ φ :=
  Iff.rfl

/-- A set `Δ` of `ℒ_{SA}` formulas is a maximally `L_{SA}`-consistent set (MCS) iff it is
maximal among consistent sets under inclusion. -/
def IsMCS {Atom : Type u} (Δ : Set (FormulaSA Atom)) : Prop :=
  Maximal Consistent Δ

/-- Characterization of `IsMCS`. -/
theorem isMCS_iff {Atom : Type u} (Δ : Set (FormulaSA Atom)) :
    IsMCS Δ ↔ Consistent Δ ∧ ∀ Γ : Set (FormulaSA Atom), Consistent Γ → Δ ⊆ Γ → Γ ⊆ Δ := by
  constructor
  · intro h
    exact ⟨h.prop, fun Γ hΓ hSub ↦ h.le_of_ge hΓ hSub⟩
  · rintro ⟨hCon, hMax⟩
    refine ⟨hCon, ?_⟩
    intro Γ hΓ hSub
    exact hMax Γ hΓ hSub

/-- The carrier type of all maximally `L_{SA}`-consistent sets (the state space of the
canonical model). -/
abbrev MCS (Atom : Type u) : Type u :=
  {Δ : Set (FormulaSA Atom) // IsMCS Δ}

/-- Every `L_{SA}`-theorem is derivable from any set `Γ`. -/
theorem derivesSA_of_provable {Atom : Type u} (Γ : Set (FormulaSA Atom))
    {φ : FormulaSA Atom} (h : ProvableLSA φ) : DerivesSA Γ φ :=
  ⟨[], fun _ ha ↦ False.elim (List.not_mem_nil ha), h⟩

/-- Every member of `Γ` is derivable from `Γ`. -/
theorem derivesSA_of_mem {Atom : Type u} {Γ : Set (FormulaSA Atom)} {φ : FormulaSA Atom}
    (h : φ ∈ Γ) : DerivesSA Γ φ := by
  refine ⟨[φ], fun a ha ↦ (List.mem_singleton.mp ha) ▸ h, ?_⟩
  apply provableLSA_of_evalProp
  intro v
  simp [FormulaSA.impList]

/-- Monotonicity of `DerivesSA` with respect to set inclusion. -/
theorem derivesSA_mono {Atom : Type u} {Γ Δ : Set (FormulaSA Atom)} (hsub : Γ ⊆ Δ)
    {φ : FormulaSA Atom} (h : DerivesSA Γ φ) : DerivesSA Δ φ := by
  rcases h with ⟨L, hL, hP⟩
  exact ⟨L, fun a ha ↦ hsub (hL a ha), hP⟩

/-- Modus ponens for `DerivesSA`. -/
theorem derivesSA_mp {Atom : Type u} {Γ : Set (FormulaSA Atom)} {φ ψ : FormulaSA Atom}
    (h₁ : DerivesSA Γ (φ.imp ψ)) (h₂ : DerivesSA Γ φ) : DerivesSA Γ ψ := by
  rcases h₁ with ⟨L₁, hL₁, hP₁⟩
  rcases h₂ with ⟨L₂, hL₂, hP₂⟩
  refine ⟨L₁ ++ L₂, ?_, ?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with h1 | h2
    · exact hL₁ a h1
    · exact hL₂ a h2
  · have hTaut : ProvableLSA ((FormulaSA.impList L₁ (φ.imp ψ)).imp
        ((FormulaSA.impList L₂ φ).imp (FormulaSA.impList (L₁ ++ L₂) ψ))) := by
      apply provableLSA_of_evalProp
      intro v
      simp only [FormulaSA.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
      by_cases h1 : (FormulaSA.impList L₁ (φ.imp ψ)).evalProp v = true
      · right
        by_cases h2 : (FormulaSA.impList L₂ φ).evalProp v = true
        · right
          rw [FormulaSA.evalProp_impList_eq_true] at h1 h2 ⊢
          intro h12
          have hp := h1 (fun a ha ↦ h12 a (List.mem_append_left _ ha))
          have hq := h2 (fun a ha ↦ h12 a (List.mem_append_right _ ha))
          simp only [FormulaSA.evalProp_imp, hq, Bool.not_true, Bool.false_or] at hp
          exact hp
        · left
          exact Bool.eq_false_iff.mpr h2
      · left
        exact Bool.eq_false_iff.mpr h1
    exact ProvableLSA.mp (ProvableLSA.mp hTaut hP₁) hP₂

/-- Deduction theorem for `DerivesSA`: `insert α Γ ⊢ φ ↔ Γ ⊢ α → φ`. -/
theorem derivesSA_insert_iff {Atom : Type u} (Γ : Set (FormulaSA Atom))
    (α φ : FormulaSA Atom) :
    DerivesSA (insert α Γ) φ ↔ DerivesSA Γ (α.imp φ) := by
  classical
  constructor
  · rintro ⟨L, hL, hP⟩
    let L' := L.filter (fun a ↦ decide (a ≠ α))
    refine ⟨L', ?_, ?_⟩
    · intro a ha
      have ha' := List.mem_filter.mp ha
      rcases hL a ha'.1 with rfl | hmem
      · simp at ha'
      · exact hmem
    · have hMono : ProvableLSA ((FormulaSA.impList L φ).imp (FormulaSA.impList (α :: L') φ)) := by
        apply provableLSA_impList_mono
        intro a ha
        by_cases hEq : a = α
        · simp [hEq]
        · exact List.mem_cons_of_mem α (List.mem_filter.mpr ⟨ha, by simp [hEq]⟩)
      have hPerm : ProvableLSA
          ((FormulaSA.impList (α :: L') φ).imp (FormulaSA.impList L' (α.imp φ))) := by
        apply provableLSA_of_evalProp
        intro v
        rw [FormulaSA.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
        by_cases h1 : (FormulaSA.impList (α :: L') φ).evalProp v = true
        · right
          rw [FormulaSA.evalProp_impList_eq_true] at h1 ⊢
          intro hL'
          rw [FormulaSA.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
          by_cases hα : α.evalProp v = true
          · right
            exact h1 (fun a ha ↦ by
              rcases List.mem_cons.mp ha with rfl | hb
              · exact hα
              · exact hL' a hb)
          · left
            exact Bool.eq_false_iff.mpr hα
        · left
          exact Bool.eq_false_iff.mpr h1
      exact ProvableLSA.mp hPerm (ProvableLSA.mp hMono hP)
  · rintro ⟨L, hL, hP⟩
    refine ⟨α :: L, ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | hb
      · exact Set.mem_insert a Γ
      · exact Set.mem_insert_of_mem α (hL a hb)
    · have hPerm : ProvableLSA
          ((FormulaSA.impList L (α.imp φ)).imp (FormulaSA.impList (α :: L) φ)) := by
        apply provableLSA_of_evalProp
        intro v
        rw [FormulaSA.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
        by_cases h1 : (FormulaSA.impList L (α.imp φ)).evalProp v = true
        · right
          rw [FormulaSA.evalProp_impList_eq_true] at h1 ⊢
          intro hαL
          have hp := h1 (fun a ha ↦ hαL a (List.mem_cons_of_mem α ha))
          have hα := hαL α (List.mem_cons_self ..)
          simp only [FormulaSA.evalProp_imp, hα, Bool.not_true, Bool.false_or] at hp
          exact hp
        · left
          exact Bool.eq_false_iff.mpr h1
      exact ProvableLSA.mp hPerm hP

/-- Explosion: deriving both `φ` and `¬φ` implies deriving every formula `ψ`. -/
theorem derivesSA_of_contradiction {Atom : Type u} {Γ : Set (FormulaSA Atom)}
    {φ : FormulaSA Atom} (h₁ : DerivesSA Γ φ) (h₂ : DerivesSA Γ (.neg φ))
    (ψ : FormulaSA Atom) : DerivesSA Γ ψ := by
  have hEFQ : DerivesSA Γ (φ.imp ((FormulaSA.neg φ).imp ψ)) := by
    apply derivesSA_of_provable
    apply provableLSA_of_evalProp
    intro v
    simp only [FormulaSA.evalProp_imp, FormulaSA.evalProp_neg]
    cases φ.evalProp v <;> cases ψ.evalProp v <;> rfl
  exact derivesSA_mp (derivesSA_mp hEFQ h₁) h₂

/-- If `φ` is not a theorem of `L_{SA}`, then `{¬φ}` is `L_{SA}`-consistent. -/
theorem consistent_singleton_neg_of_not_provable {Atom : Type u} {φ : FormulaSA Atom}
    (h : ¬ ProvableLSA φ) : Consistent ({FormulaSA.neg φ} : Set (FormulaSA Atom)) := by
  intro hIncon
  have hDer : DerivesSA (insert (.neg φ) (∅ : Set (FormulaSA Atom))) φ := by
    have hEq : ({FormulaSA.neg φ} : Set (FormulaSA Atom)) = insert (.neg φ) ∅ := by
      ext x; simp
    rw [← hEq]
    exact hIncon φ
  have hEmpty : DerivesSA (∅ : Set (FormulaSA Atom)) ((FormulaSA.neg φ).imp φ) :=
    (derivesSA_insert_iff ∅ (.neg φ) φ).mp hDer
  rcases hEmpty with ⟨L, hL, hP⟩
  cases L with
  | nil =>
    have hDNE : ProvableLSA (((FormulaSA.neg φ).imp φ).imp φ) := by
      apply provableLSA_of_evalProp
      intro v
      simp only [FormulaSA.evalProp_imp, FormulaSA.evalProp_neg]
      cases φ.evalProp v <;> rfl
    exact h (ProvableLSA.mp hDNE hP)
  | cons a _ =>
    exact False.elim (hL a (List.mem_cons_self ..))

/-- Any finite list drawn from the union of a nonempty inclusion-chain lies in a single member of
the chain. -/
private theorem exists_mem_chain_of_list_subset_sUnion {α : Type u} {c : Set (Set α)}
    (hc : IsChain (· ⊆ ·) c) (hne : c.Nonempty) (L : List α) (hL : ∀ a ∈ L, a ∈ ⋃₀ c) :
    ∃ S ∈ c, ∀ a ∈ L, a ∈ S := by
  induction L with
  | nil =>
    rcases hne with ⟨S, hSc⟩
    exact ⟨S, hSc, fun _ ha ↦ False.elim (List.not_mem_nil ha)⟩
  | cons a L ih =>
    rcases Set.mem_sUnion.mp (hL a (List.mem_cons_self ..)) with ⟨S₁, hS₁c, haS₁⟩
    rcases ih (fun b hb ↦ hL b (List.mem_cons_of_mem a hb)) with ⟨S₂, hS₂c, hLS₂⟩
    rcases hc.total hS₁c hS₂c with h12 | h21
    · refine ⟨S₂, hS₂c, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbL
      · exact h12 haS₁
      · exact hLS₂ b hbL
    · refine ⟨S₁, hS₁c, fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hbL
      · exact haS₁
      · exact h21 (hLS₂ b hbL)

/-- Lindenbaum's Lemma for `L_{SA}`: every `L_{SA}`-consistent set extends to a maximally
`L_{SA}`-consistent set (proved via Zorn's Lemma). -/
theorem exists_mcs_superset {Atom : Type u} {Γ : Set (FormulaSA Atom)} (hΓ : Consistent Γ) :
    ∃ Δ : MCS Atom, Γ ⊆ Δ.1 := by
  have hZorn := zorn_subset_nonempty {S : Set (FormulaSA Atom) | Consistent S} (by
    intro c hcSub hcChain hcNe
    refine ⟨⋃₀ c, ?_, fun S hSc ↦ Set.subset_sUnion_of_mem hSc⟩
    intro hIncon
    rcases hcNe with ⟨S₀, hS₀c⟩
    have hS₀Con : Consistent S₀ := hcSub hS₀c
    have ⟨φ₀, _⟩ : ∃ φ₀ : FormulaSA Atom, ¬ DerivesSA S₀ φ₀ := by
      simpa [Consistent] using hS₀Con
    rcases hIncon φ₀ with ⟨L₁, hL₁, hP₁⟩
    rcases hIncon (.neg φ₀) with ⟨L₂, hL₂, hP₂⟩
    have hL12 : ∀ a ∈ L₁ ++ L₂, a ∈ ⋃₀ c := by
      intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact hL₁ a h1
      · exact hL₂ a h2
    rcases exists_mem_chain_of_list_subset_sUnion hcChain ⟨S₀, hS₀c⟩ (L₁ ++ L₂) hL12 with
      ⟨S, hSc, hLS⟩
    have hSCon : Consistent S := hcSub hSc
    have hDer1 : DerivesSA S φ₀ :=
      ⟨L₁, fun a ha ↦ hLS a (List.mem_append_left _ ha), hP₁⟩
    have hDer2 : DerivesSA S (.neg φ₀) :=
      ⟨L₂, fun a ha ↦ hLS a (List.mem_append_right _ ha), hP₂⟩
    exact hSCon (derivesSA_of_contradiction hDer1 hDer2)) Γ hΓ
  rcases hZorn with ⟨Δ, hsub, hMax⟩
  exact ⟨⟨Δ, hMax⟩, hsub⟩

namespace MCS

variable {Atom : Type u}

/-- Every MCS is consistent. -/
theorem consistent (Δ : MCS Atom) : Consistent Δ.1 :=
  Δ.2.prop

/-- Deductive closure of an MCS: `Δ ⊢ φ ↔ φ ∈ Δ`. -/
theorem derives_iff_mem (Δ : MCS Atom) (φ : FormulaSA Atom) :
    DerivesSA Δ.1 φ ↔ φ ∈ Δ.1 := by
  constructor
  · intro hDer
    have hCon : Consistent (insert φ Δ.1) := by
      intro hIncon
      apply Δ.consistent
      intro ψ
      have hImp : DerivesSA Δ.1 (φ.imp ψ) := (derivesSA_insert_iff Δ.1 φ ψ).mp (hIncon ψ)
      exact derivesSA_mp hImp hDer
    have hLe : insert φ Δ.1 ⊆ Δ.1 := Δ.2.le_of_ge hCon (Set.subset_insert φ Δ.1)
    exact hLe (Set.mem_insert φ Δ.1)
  · exact derivesSA_of_mem

/-- Every `L_{SA}`-theorem belongs to every MCS. -/
theorem mem_of_provable (Δ : MCS Atom) {φ : FormulaSA Atom} (h : ProvableLSA φ) :
    φ ∈ Δ.1 :=
  (Δ.derives_iff_mem φ).mp (derivesSA_of_provable Δ.1 h)

/-- Closure of an MCS under modus ponens. -/
theorem mp (Δ : MCS Atom) {φ ψ : FormulaSA Atom} (h₁ : φ.imp ψ ∈ Δ.1) (h₂ : φ ∈ Δ.1) :
    ψ ∈ Δ.1 :=
  (Δ.derives_iff_mem ψ).mp (derivesSA_mp (derivesSA_of_mem h₁) (derivesSA_of_mem h₂))

/-- Negation completeness and consistency of an MCS: `¬φ ∈ Δ ↔ φ ∉ Δ`. -/
theorem neg_mem_iff (Δ : MCS Atom) (φ : FormulaSA Atom) :
    FormulaSA.neg φ ∈ Δ.1 ↔ φ ∉ Δ.1 := by
  constructor
  · intro hNeg hPos
    exact Δ.consistent (derivesSA_of_contradiction (derivesSA_of_mem hPos) (derivesSA_of_mem hNeg))
  · intro hNotPos
    have hNotDer : ¬ DerivesSA Δ.1 φ := fun h ↦ hNotPos ((Δ.derives_iff_mem φ).mp h)
    have hCon : Consistent (insert (.neg φ) Δ.1) := by
      intro hIncon
      have hImp : DerivesSA Δ.1 ((FormulaSA.neg φ).imp φ) :=
        (derivesSA_insert_iff Δ.1 (.neg φ) φ).mp (hIncon φ)
      have hDNE : DerivesSA Δ.1 (((FormulaSA.neg φ).imp φ).imp φ) := by
        apply derivesSA_of_provable
        apply provableLSA_of_evalProp
        intro v
        simp only [FormulaSA.evalProp_imp, FormulaSA.evalProp_neg]
        cases φ.evalProp v <;> rfl
      exact hNotDer (derivesSA_mp hDNE hImp)
    have hLe : insert (.neg φ) Δ.1 ⊆ Δ.1 := Δ.2.le_of_ge hCon (Set.subset_insert (.neg φ) Δ.1)
    exact hLe (Set.mem_insert (.neg φ) Δ.1)

/-- Conjunction in an MCS: `φ ∧ ψ ∈ Δ ↔ φ ∈ Δ ∧ ψ ∈ Δ`. -/
theorem and_mem_iff (Δ : MCS Atom) (φ ψ : FormulaSA Atom) :
    φ.and ψ ∈ Δ.1 ↔ φ ∈ Δ.1 ∧ ψ ∈ Δ.1 := by
  constructor
  · intro h
    exact ⟨Δ.mp (Δ.mem_of_provable (ProvableLSA.propAndL φ ψ)) h,
      Δ.mp (Δ.mem_of_provable (ProvableLSA.propAndR φ ψ)) h⟩
  · rintro ⟨hφ, hψ⟩
    exact Δ.mp (Δ.mp (Δ.mem_of_provable (ProvableLSA.propAndI φ ψ)) hφ) hψ

/-- Implication in an MCS: `(φ → ψ) ∈ Δ ↔ (φ ∈ Δ → ψ ∈ Δ)`. -/
theorem imp_mem_iff (Δ : MCS Atom) (φ ψ : FormulaSA Atom) :
    φ.imp ψ ∈ Δ.1 ↔ (φ ∈ Δ.1 → ψ ∈ Δ.1) := by
  change FormulaSA.neg (φ.and (.neg ψ)) ∈ Δ.1 ↔ _
  rw [Δ.neg_mem_iff, Δ.and_mem_iff, Δ.neg_mem_iff]
  tauto

end MCS

/-! ### Canonical Accessibility Relations, Existence Lemma, and Truth Lemma -/

private theorem provableLSA_box_impList {Atom : Type u}
    (box : FormulaSA Atom → FormulaSA Atom)
    (hK : ∀ φ ψ, ProvableLSA ((box (φ.imp ψ)).imp ((box φ).imp (box ψ))))
    (hNec : ∀ {φ}, ProvableLSA φ → ProvableLSA (box φ))
    (L : List (FormulaSA Atom)) (φ : FormulaSA Atom) (h : ProvableLSA (FormulaSA.impList L φ)) :
    ProvableLSA (FormulaSA.impList (L.map box) (box φ)) := by
  have hDist : ProvableLSA ((box (FormulaSA.impList L φ)).imp
      (FormulaSA.impList (L.map box) (box φ))) := by
    clear h
    induction L with
    | nil =>
      apply provableLSA_of_evalProp
      intro v
      simp [FormulaSA.impList]
    | cons a L ih =>
      simp only [FormulaSA.impList, List.foldr_cons, List.map_cons]
      have hStep := hK a (FormulaSA.impList L φ)
      have hLift : ProvableLSA
          (((box (a.imp (FormulaSA.impList L φ))).imp
            ((box a).imp (box (FormulaSA.impList L φ)))).imp
          (((box (FormulaSA.impList L φ)).imp (FormulaSA.impList (L.map box) (box φ))).imp
          ((box (a.imp (FormulaSA.impList L φ))).imp
            ((box a).imp (FormulaSA.impList (L.map box) (box φ)))))) := by
        apply provableLSA_of_evalProp
        intro v
        simp only [FormulaSA.evalProp_imp]
        cases (box (a.imp (FormulaSA.impList L φ))).evalProp v <;>
          cases (box a).evalProp v <;>
          cases (box (FormulaSA.impList L φ)).evalProp v <;>
          cases (FormulaSA.impList (L.map box) (box φ)).evalProp v <;> rfl
      exact ProvableLSA.mp (ProvableLSA.mp hLift hStep) ih
  exact ProvableLSA.mp hDist (hNec h)

private theorem mcs_box_iff_forall {Atom : Type u}
    (box : FormulaSA Atom → FormulaSA Atom)
    (hK : ∀ φ ψ, ProvableLSA ((box (φ.imp ψ)).imp ((box φ).imp (box ψ))))
    (hNec : ∀ {φ}, ProvableLSA φ → ProvableLSA (box φ))
    (Δ : MCS Atom) (φ : FormulaSA Atom) :
    box φ ∈ Δ.1 ↔ ∀ Γ : MCS Atom, (∀ ψ, box ψ ∈ Δ.1 → ψ ∈ Γ.1) → φ ∈ Γ.1 := by
  classical
  constructor
  · intro hBox Γ hR
    exact hR φ hBox
  · intro hAll
    by_contra hNotBox
    let S : Set (FormulaSA Atom) := insert (.neg φ) {ψ | box ψ ∈ Δ.1}
    have hCon : Consistent S := by
      intro hIncon
      have hDer : DerivesSA {ψ | box ψ ∈ Δ.1} ((FormulaSA.neg φ).imp φ) :=
        (derivesSA_insert_iff {ψ | box ψ ∈ Δ.1} (.neg φ) φ).mp (hIncon φ)
      rcases hDer with ⟨L, hL, hP⟩
      have hToPhi : ProvableLSA
          ((FormulaSA.impList L ((FormulaSA.neg φ).imp φ)).imp (FormulaSA.impList L φ)) := by
        apply provableLSA_of_evalProp
        intro v
        rw [FormulaSA.evalProp_imp, Bool.or_eq_true, Bool.not_eq_true']
        by_cases h1 : (FormulaSA.impList L ((FormulaSA.neg φ).imp φ)).evalProp v = true
        · right
          rw [FormulaSA.evalProp_impList_eq_true] at h1 ⊢
          intro hLv
          have hp := h1 hLv
          simp only [FormulaSA.evalProp_imp, FormulaSA.evalProp_neg] at hp
          cases hφ : φ.evalProp v
          · simp [hφ] at hp
          · rfl
        · left
          exact Bool.eq_false_iff.mpr h1
      have hLPhi : ProvableLSA (FormulaSA.impList L φ) := ProvableLSA.mp hToPhi hP
      have hBoxL : ProvableLSA (FormulaSA.impList (L.map box) (box φ)) :=
        provableLSA_box_impList box hK hNec L φ hLPhi
      have hDerBox : DerivesSA Δ.1 (box φ) := by
        refine ⟨L.map box, ?_, hBoxL⟩
        intro a ha
        rcases List.mem_map.mp ha with ⟨b, hbL, rfl⟩
        exact hL b hbL
      exact hNotBox ((Δ.derives_iff_mem (box φ)).mp hDerBox)
    rcases exists_mcs_superset hCon with ⟨Γ, hSub⟩
    have hR : ∀ ψ, box ψ ∈ Δ.1 → ψ ∈ Γ.1 := fun ψ hψ ↦ hSub (Set.mem_insert_of_mem _ hψ)
    have hPhi : φ ∈ Γ.1 := hAll Γ hR
    have hNegPhi : FormulaSA.neg φ ∈ Γ.1 := hSub (Set.mem_insert _ _)
    exact (Γ.neg_mem_iff φ).mp hNegPhi hPhi

private theorem canonicalRel_equivalence {Atom : Type u}
    (box : FormulaSA Atom → FormulaSA Atom)
    (hT : ∀ φ, ProvableLSA ((box φ).imp φ))
    (h5 : ∀ φ, ProvableLSA ((FormulaSA.neg (box φ)).imp (box (.neg (box φ))))) :
    Equivalence (fun Δ Γ : MCS Atom ↦ ∀ φ, box φ ∈ Δ.1 → φ ∈ Γ.1) := by
  have hRefl : ∀ Δ : MCS Atom, ∀ φ, box φ ∈ Δ.1 → φ ∈ Δ.1 :=
    fun Δ φ h ↦ Δ.mp (Δ.mem_of_provable (hT φ)) h
  have hEucl : ∀ {Δ Γ Θ : MCS Atom},
      (∀ φ, box φ ∈ Δ.1 → φ ∈ Γ.1) →
      (∀ φ, box φ ∈ Δ.1 → φ ∈ Θ.1) →
      (∀ φ, box φ ∈ Γ.1 → φ ∈ Θ.1) := by
    intro Δ Γ Θ hDG hDT φ hBoxG
    have hBoxD : box φ ∈ Δ.1 := by
      by_contra hNotD
      have hNegD : FormulaSA.neg (box φ) ∈ Δ.1 := (Δ.neg_mem_iff (box φ)).mpr hNotD
      have hBoxNegD : box (.neg (box φ)) ∈ Δ.1 := Δ.mp (Δ.mem_of_provable (h5 φ)) hNegD
      have hNegG : FormulaSA.neg (box φ) ∈ Γ.1 := hDG _ hBoxNegD
      exact (Γ.neg_mem_iff (box φ)).mp hNegG hBoxG
    exact hDT φ hBoxD
  have hSymm : ∀ {Δ Γ : MCS Atom},
      (∀ φ, box φ ∈ Δ.1 → φ ∈ Γ.1) → (∀ φ, box φ ∈ Γ.1 → φ ∈ Δ.1) :=
    fun {Δ _} hDG ↦ hEucl hDG (hRefl Δ)
  exact ⟨hRefl, hSymm, fun h1 h2 ↦ hEucl (hSymm h1) h2⟩

/-- The canonical accessibility equivalence relation `R_{Ŝ}` on `MCS Atom`. -/
def canonicalRelS (Atom : Type u) : Setoid (MCS Atom) where
  r Δ Γ := ∀ φ : FormulaSA Atom, FormulaSA.dualSound φ ∈ Δ.1 → φ ∈ Γ.1
  iseqv := canonicalRel_equivalence FormulaSA.dualSound
    provableLSA_T_dualSound provableLSA_5_dualSound

/-- The canonical accessibility equivalence relation `R_A` on `MCS Atom`. -/
def canonicalRelA (Atom : Type u) : Setoid (MCS Atom) where
  r Δ Γ := ∀ φ : FormulaSA Atom, FormulaSA.univ φ ∈ Δ.1 → φ ∈ Γ.1
  iseqv := canonicalRel_equivalence FormulaSA.univ ProvableLSA.axTA ProvableLSA.ax5A

/-- Axiom `(Inc)` implies `R_{Ŝ} ⊆ R_A` in the canonical model. -/
theorem canonicalRelS_le_canonicalRelA (Atom : Type u) :
    canonicalRelS Atom ≤ canonicalRelA Atom := by
  intro Δ Γ hS φ hA
  exact hS φ (Δ.mp (Δ.mem_of_provable (ProvableLSA.axInc φ)) hA)

/-- The canonical augmented expertise frame `(X, P, R_A)` built from `MCS Atom`, where
`P = expertiseSetOfSetoid R_{Ŝ}` satisfies `R_P = R_{Ŝ} ⊆ R_A`. -/
def canonicalAugmentedFrame (Atom : Type u) : AugmentedFrame (MCS Atom) where
  expertise := expertiseSetOfSetoid (canonicalRelS Atom)
  relA := canonicalRelA Atom
  rel_le := by
    rw [toSetoid_expertiseSetOfSetoid]
    exact canonicalRelS_le_canonicalRelA Atom

/-- The canonical augmented expertise model `N = (X, P, R_A, v)` for `L_{SA}`. -/
def canonicalAugmentedModel (Atom : Type u) : AugmentedModel (MCS Atom) Atom where
  frame := canonicalAugmentedFrame Atom
  val p := {Δ : MCS Atom | FormulaSA.atom p ∈ Δ.1}

/-- Truth Lemma for the canonical augmented model (Section 4):
`N, Δ ⊨^aug φ ↔ φ ∈ Δ` for every MCS `Δ` and `φ ∈ ℒ_{SA}`. -/
theorem canonical_truth_lemma {Atom : Type u} (φ : FormulaSA Atom) (Δ : MCS Atom) :
    (canonicalAugmentedModel Atom).Satisfies Δ φ ↔ φ ∈ Δ.1 := by
  induction φ generalizing Δ with
  | atom p =>
    simp [canonicalAugmentedModel]
  | neg φ ih =>
    simp only [AugmentedModel.satisfies_neg, ih Δ, Δ.neg_mem_iff]
  | and φ ψ ihφ ihψ =>
    simp only [AugmentedModel.satisfies_and, ihφ Δ, ihψ Δ, Δ.and_mem_iff]
  | univ φ ih =>
    simp only [AugmentedModel.satisfies_univ]
    have hEx := mcs_box_iff_forall FormulaSA.univ ProvableLSA.axKA
      (fun h ↦ ProvableLSA.necA h) Δ φ
    rw [hEx]
    exact forall_congr' (fun Γ ↦ imp_congr_right (fun _ ↦ ih Γ))
  | sound φ ih =>
    rw [AugmentedModel.satisfies_sound_iff_exists]
    change (∃ Γ : MCS Atom, (canonicalAugmentedModel Atom).Satisfies Γ φ ∧
      (expertiseSetOfSetoid (canonicalRelS Atom)).toSetoid Δ Γ) ↔ _
    rw [toSetoid_expertiseSetOfSetoid]
    have hEx := mcs_box_iff_forall FormulaSA.dualSound provableLSA_K_dualSound
      (fun h ↦ provableLSA_nec_dualSound h) Δ (.neg φ)
    have hDN : ProvableLSA ((FormulaSA.sound (.neg (.neg φ))).iff (.sound φ)) := by
      apply ProvableLSA.regS
      apply provableLSA_of_evalProp
      intro v
      simp only [FormulaSA.evalProp_iff, FormulaSA.evalProp_neg]
      cases φ.evalProp v <;> rfl
    have hSdn : FormulaSA.sound (.neg (.neg φ)) ∈ Δ.1 ↔ FormulaSA.sound φ ∈ Δ.1 := by
      have h1 := Δ.mem_of_provable (ProvableLSA.mp (ProvableLSA.propAndL _ _) hDN)
      have h2 := Δ.mem_of_provable (ProvableLSA.mp (ProvableLSA.propAndR _ _) hDN)
      exact ⟨Δ.mp h1, Δ.mp h2⟩
    calc
      (∃ Γ : MCS Atom, (canonicalAugmentedModel Atom).Satisfies Γ φ ∧
          canonicalRelS Atom Δ Γ)
          ↔ ∃ Γ : MCS Atom, φ ∈ Γ.1 ∧ canonicalRelS Atom Δ Γ := by
            exact exists_congr (fun Γ ↦ and_congr_left (fun _ ↦ ih Γ))
      _ ↔ ¬ ∀ Γ : MCS Atom, canonicalRelS Atom Δ Γ → FormulaSA.neg φ ∈ Γ.1 := by
            push Not
            exact exists_congr (fun Γ ↦ by
              rw [Γ.neg_mem_iff]
              tauto)
      _ ↔ ¬ (FormulaSA.dualSound (.neg φ) ∈ Δ.1) := by
            exact not_congr hEx.symm
      _ ↔ FormulaSA.sound (.neg (.neg φ)) ∈ Δ.1 := by
            change ¬ (FormulaSA.neg (.sound (.neg (.neg φ))) ∈ Δ.1) ↔ _
            rw [Δ.neg_mem_iff]
            tauto
      _ ↔ FormulaSA.sound φ ∈ Δ.1 := hSdn

/-- Lemma 3 (`lemma:completeness_augmented`): `L_{SA}` is complete for `ℒ_{SA}` with respect to
augmented expertise frames. -/
theorem lemma_completeness_augmented {Atom : Type u} {φ : FormulaSA Atom}
    (hValid : ValidAug φ) : ProvableLSA φ := by
  by_contra hNotProv
  have hCon : Consistent ({FormulaSA.neg φ} : Set (FormulaSA Atom)) :=
    consistent_singleton_neg_of_not_provable hNotProv
  rcases exists_mcs_superset hCon with ⟨Δ, hSub⟩
  have hNegMem : FormulaSA.neg φ ∈ Δ.1 := hSub (Set.mem_singleton (FormulaSA.neg φ))
  have hNotMem : φ ∉ Δ.1 := (Δ.neg_mem_iff φ).mp hNegMem
  have hSat : (canonicalAugmentedModel Atom).Satisfies Δ φ :=
    (validAug_iff φ).mp hValid (MCS Atom) (canonicalAugmentedModel Atom) Δ
  exact hNotMem ((canonical_truth_lemma φ Δ).mp hSat)

/-! ### Generated Submodels and Lemma 4 (`lemma:completeness_lsa`) -/

/-- Footnote 6 of Lemma 4: in an augmented frame `(X, P, R_A)`, each `R_A`-equivalence class
`X' = [x]_{R_A}` belongs to `P`, since `R_P ⊆ R_A`. -/
theorem relA_class_mem_expertise {X : Type u} (F : AugmentedFrame X) (x : X) :
    {y : X | F.relA x y} ∈ F.expertise := by
  rw [F.expertise.mem_iff_saturated]
  intro y hy z hyz
  exact F.relA.trans hy (F.rel_le hyz)

/-- Restriction of an expertise set `P` to a subset `X' ⊆ X`: `P' = {A ∩ X' | A ∈ P}` (modeled
via preimages along `Subtype.val : {y : X // y ∈ X'} → X`). -/
def ExpertiseSet.restrict {X : Type u} (P : ExpertiseSet X) (S : Set X) :
    ExpertiseSet {y : X // y ∈ S} where
  carrier := {B | ∃ A ∈ P, B = Subtype.val ⁻¹' A}
  univ_mem' := ⟨Set.univ, P.univ_mem, by ext y; simp⟩
  compl_mem' := by
    rintro B ⟨A, hAP, rfl⟩
    exact ⟨Aᶜ, P.compl_mem hAP, by ext y; simp⟩
  sInter_mem' := by
    intro T hT
    classical
    refine ⟨⋂₀ {A : Set X | A ∈ P ∧ Subtype.val ⁻¹' A ∈ T},
      P.sInter_mem (fun _ hA ↦ hA.1), ?_⟩
    ext y
    simp only [Set.mem_sInter, Set.mem_preimage, Set.mem_ofPred_eq, and_imp]
    constructor
    · intro hy A hAP hAT
      exact hy _ hAT
    · intro hy B hBT
      rcases hT hBT with ⟨A, hAP, rfl⟩
      exact hy A hAP hBT

/-- Generated sub-frame `F' = (X', P', R'_A)` of an augmented frame `F` generated by `x ∈ X`,
where `X' = [x]_{R_A}` (Lemma 4). -/
def AugmentedFrame.generatedSubframe {X : Type u} (F : AugmentedFrame X) (x : X) :
    AugmentedFrame {y : X // F.relA x y} where
  expertise := F.expertise.restrict {y : X | F.relA x y}
  relA := F.relA.comap Subtype.val
  rel_le := by
    intro y z _
    exact F.relA.trans (F.relA.symm y.2) z.2

/-- In the generated sub-frame on `X' = [x]_{R_A}`, the restricted relation `R'_A` is the
universal relation on `X'`. -/
theorem AugmentedFrame.generatedSubframe_relA_univ {X : Type u} (F : AugmentedFrame X) (x : X)
    (y z : {y : X // F.relA x y}) :
    (F.generatedSubframe x).relA y z :=
  F.relA.trans (F.relA.symm y.2) z.2

/-- Generated sub-model `N' = (X', P', R'_A, v')` of an augmented model `N` at state `x`. -/
def AugmentedModel.generatedSubmodel {X : Type u} {Atom : Type v}
    (N : AugmentedModel X Atom) (x : X) :
    AugmentedModel {y : X // N.frame.relA x y} Atom where
  frame := N.frame.generatedSubframe x
  val p := Subtype.val ⁻¹' (N.val p)

/-- Non-augmented expertise model obtained from the generated sub-model `N'` by dropping `R'_A`. -/
def AugmentedModel.generatedExpertiseModel {X : Type u} {Atom : Type v}
    (N : AugmentedModel X Atom) (x : X) :
    ExpertiseModel {y : X // N.frame.relA x y} Atom where
  frame := (N.generatedSubmodel x).frame.expertise
  val := (N.generatedSubmodel x).val

/-- Footnote 6 of Lemma 4: satisfaction of all `ℒ_{SA}` formulas is invariant between an
augmented model `N` and its generated sub-model `N'` at states `y ∈ [x]_{R_A}`. -/
theorem generatedSubmodel_satisfies_iff {X : Type u} {Atom : Type v}
    (N : AugmentedModel X Atom) (x : X) (y : {y : X // N.frame.relA x y})
    (ψ : FormulaSA Atom) :
    N.Satisfies y.1 ψ ↔ (N.generatedSubmodel x).Satisfies y ψ := by
  induction ψ generalizing y with
  | atom p =>
    simp [AugmentedModel.generatedSubmodel]
  | neg ψ ih =>
    simp only [AugmentedModel.satisfies_neg, ih y]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [AugmentedModel.satisfies_and, ih₁ y, ih₂ y]
  | univ ψ ih =>
    simp only [AugmentedModel.satisfies_univ]
    constructor
    · intro h z _
      exact (ih z).mp (h z.1 (N.frame.relA.trans (N.frame.relA.symm y.2) z.2))
    · intro h z hyz
      have hxz : N.frame.relA x z := N.frame.relA.trans y.2 hyz
      exact (ih ⟨z, hxz⟩).mpr (h ⟨z, hxz⟩ (N.frame.generatedSubframe_relA_univ x y ⟨z, hxz⟩))
  | sound ψ ih =>
    simp only [AugmentedModel.satisfies_sound]
    constructor
    · intro h B hB hSub
      rcases hB with ⟨A, hAP, rfl⟩
      have hX'P : {z : X | N.frame.relA x z} ∈ N.frame.expertise :=
        relA_class_mem_expertise N.frame x
      let A' : Set X := A ∪ {z : X | N.frame.relA x z}ᶜ
      have hA'P : A' ∈ N.frame.expertise :=
        N.frame.expertise.union_mem hAP (N.frame.expertise.compl_mem hX'P)
      have hSub' : N.truthSet ψ ⊆ A' := by
        intro z hz
        classical
        by_cases hxz : N.frame.relA x z
        · left
          have hz' : (⟨z, hxz⟩ : {w : X // N.frame.relA x w}) ∈
              (N.generatedSubmodel x).truthSet ψ :=
            (ih ⟨z, hxz⟩).mp ((N.mem_truthSet z ψ).mp hz)
          exact hSub hz'
        · exact Or.inr hxz
      have hyA' : y.1 ∈ A' := h A' hA'P hSub'
      exact hyA'.resolve_right (fun hNot ↦ hNot y.2)
    · intro h A hAP hSub
      have hBMem : Subtype.val ⁻¹' A ∈ (N.generatedSubmodel x).frame.expertise :=
        ⟨A, hAP, rfl⟩
      have hSub' : (N.generatedSubmodel x).truthSet ψ ⊆ Subtype.val ⁻¹' A := by
        intro z hz
        exact hSub ((N.mem_truthSet z.1 ψ).mpr ((ih z).mpr hz))
      exact h (Subtype.val ⁻¹' A) hBMem hSub'

/-- Because `R'_A` is universal on `X' = [x]_{R_A}`, augmented satisfaction in `N'` coincides
with expertise-model satisfaction in the non-augmented model `M` obtained by dropping `R'_A`. -/
theorem generatedExpertiseModel_satisfiesSA_iff {X : Type u} {Atom : Type v}
    (N : AugmentedModel X Atom) (x : X) (y : {y : X // N.frame.relA x y})
    (ψ : FormulaSA Atom) :
    (N.generatedExpertiseModel x).SatisfiesSA y ψ ↔ (N.generatedSubmodel x).Satisfies y ψ := by
  induction ψ generalizing y with
  | atom p =>
    simp [AugmentedModel.generatedExpertiseModel]
  | neg ψ ih =>
    simp only [ExpertiseModel.satisfiesSA_neg, AugmentedModel.satisfies_neg, ih y]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [ExpertiseModel.satisfiesSA_and, AugmentedModel.satisfies_and, ih₁ y, ih₂ y]
  | sound ψ ih =>
    simp only [ExpertiseModel.satisfiesSA_sound, AugmentedModel.satisfies_sound]
    have hEq : (N.generatedExpertiseModel x).truthSetSA ψ =
        (N.generatedSubmodel x).truthSet ψ := by
      ext z
      simp only [ExpertiseModel.mem_truthSetSA, AugmentedModel.mem_truthSet]
      exact ih z
    rw [hEq]
    rfl
  | univ ψ ih =>
    simp only [ExpertiseModel.satisfiesSA_univ, AugmentedModel.satisfies_univ]
    constructor
    · intro h z _
      exact (ih z).mp (h z)
    · intro h z
      exact (ih z).mpr (h z (N.frame.generatedSubframe_relA_univ x y z))

/-- Lemma 4 (`lemma:completeness_lsa`): `L_{SA}` is complete for `ℒ_{SA}` with respect to
(non-augmented) expertise frames. -/
theorem lemma_completeness_lsa {Atom : Type u} {φ : FormulaSA Atom}
    (hValid : ValidSA φ) : ProvableLSA φ := by
  apply lemma_completeness_augmented
  rw [validAug_iff]
  intro X N x
  have hM := (validSA_iff φ).mp hValid {y : X // N.frame.relA x y}
    (N.generatedExpertiseModel x) ⟨x, N.frame.relA.refl x⟩
  exact (generatedSubmodel_satisfies_iff N x ⟨x, N.frame.relA.refl x⟩ φ).mpr
    ((generatedExpertiseModel_satisfiesSA_iff N x ⟨x, N.frame.relA.refl x⟩ φ).mp hM)

/-! ### Theorem 2 (`thm:axiomatisation`): Soundness and Completeness of `L` -/

/-- Completeness half of Theorem 2 (`thm:axiomatisation`): every valid formula of `ℒ` is
provable in `L`. -/
theorem completeness_L {Atom : Type u} {φ : Formula Atom} (hValid : Valid φ) :
    ProvableL φ := by
  have hValidSA : ValidSA (embedSA φ) := by
    rw [validSA_iff]
    intro X M x
    exact (satisfies_iff_embedSA M x φ).mp ((valid_iff φ).mp hValid X M x)
  have hProvSA : ProvableLSA (embedSA φ) := lemma_completeness_lsa hValidSA
  have hProvEmb : ProvableL (includeSA (embedSA φ)) := provableL_of_provableLSA hProvSA
  have hIff : ProvableL (φ.iff (includeSA (embedSA φ))) := provableL_iff_embedSA φ
  have hBack : ProvableL ((includeSA (embedSA φ)).imp φ) :=
    ProvableL.mp (ProvableL.propAndR _ _) hIff
  exact ProvableL.mp hBack hProvEmb

/-- Theorem 2 (`thm:axiomatisation`): the logic `L` is sound and complete with respect to
expertise frames (`⊢_L φ ↔ ⊨ φ`). -/
theorem thm_axiomatisation {Atom : Type u} (φ : Formula Atom) :
    ProvableL φ ↔ Valid φ :=
  ⟨soundness_L, completeness_L⟩

/-! ### Non-Degenerate Intended-Domain Witness for Augmented Frames -/

/-- Non-degenerate augmented expertise frame on the 4-state space `EconomistState` whose
`R_P` has two 2-element classes `{a, c}` and `{b, d}` while `R_A` is the universal relation,
strictly containing `R_P`. -/
def economistAugmentedFrame : AugmentedFrame EconomistState where
  expertise := economistExpertiseSet
  relA := ⟨fun _ _ ↦ True, ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩⟩
  rel_le _ _ _ := trivial

/-- Joint non-vacuity witness showing that `economistAugmentedFrame` is strictly non-degenerate:
`R_P` distinguishes `a` and `b`, while `R_A` relates them, and `a ≠ c` are `R_P`-equivalent. -/
theorem economistAugmentedFrame_nontrivial :
    ¬ economistAugmentedFrame.expertise.toSetoid .a .b ∧
    economistAugmentedFrame.relA .a .b ∧
    economistAugmentedFrame.expertise.toSetoid .a .c := by
  refine ⟨?_, trivial, ?_⟩
  · rw [ExpertiseSet.toSetoid_iff_forall_mem]
    intro h
    have hmem : ({EconomistState.a, EconomistState.c} : Set EconomistState) ∈
        economistAugmentedFrame.expertise :=
      (mem_economistExpertiseSet_iff _).mpr (Or.inr (Or.inl rfl))
    have hb := (h _ hmem).mp (Or.inl rfl)
    simp at hb
  · rw [ExpertiseSet.toSetoid_iff_forall_mem]
    intro A hA
    rcases (mem_economistExpertiseSet_iff A).mp hA with rfl | rfl | rfl | rfl <;> simp

end Papers.arxiv_2107_10832

end
