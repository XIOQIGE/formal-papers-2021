module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sravanthi Chede, Anil Shukla, "Extending
   Merge Resolution to a Family of Proof Systems", arXiv:2112.11044,
   https://arxiv.org/abs/2112.11044. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_11044.Defs
public import CslibFrontier.Logics.Propositional.Frege
public import CslibFrontier.Logics.Propositional.Frege.Resolution
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith

/-!
# Extended Frege (`eFrege`) and Quantified Extended Frege with Universal Reduction (`eFrege+∀red`)

This module formalizes the propositional and quantified Extended Frege proof systems used in
Section 5.3 of `arXiv:2112.11044` (`samplepaper.tex:302-322, 794-913`):

- Formula utilities (`propIff`, `eval_neg_bool`, `propVars`, `substVar`, `liftClauseFormula`) and
  natural-deduction combinators (`derivTop`, `derivDeduct`, `derivCut1`, `derivCaseSplit`, etc.)
  built over `Cslib.Logic.PL.Frege`.
- Propositional completeness of `Cslib.Logic.PL.Frege` (`frege_complete_tautology`).
- Propositional Extended Frege (`EFrege`), its soundness (`EFrege.sound`), and polynomial
  boundedness (`PropositionalEFregePolyBounded`).
- Quantified Extended Frege with universal reduction (`EFregeAllRed`, i.e., `eFrege+∀red`),
  with prefix-ordered extension variables and universal reduction `u ↦ ⊥/⊤`, and its soundness
  (`EFregeAllRed.sound`).

## Main definitions

- `Papers.arxiv_2112_11044.EFrege.ExtDef`, `Papers.arxiv_2112_11044.EFrege.ValidExts`,
  `Papers.arxiv_2112_11044.EFrege.RefutableInSize`: propositional Extended Frege.
- `Papers.arxiv_2112_11044.PropositionalEFregePolyBounded`: polynomial boundedness of
  propositional Extended Frege on unsatisfiable CNFs.
- `Papers.arxiv_2112_11044.EFregeAllRed.QExtDef`,
  `Papers.arxiv_2112_11044.EFregeAllRed.IsProof`,
  `Papers.arxiv_2112_11044.EFregeAllRed.RefutableInSize`: `eFrege+∀red`.

## Main results

- `Papers.arxiv_2112_11044.frege_complete_tautology`: semantic completeness of `Frege`.
- `Papers.arxiv_2112_11044.EFrege.sound`, `Papers.arxiv_2112_11044.EFregeAllRed.sound`:
  soundness of `eFrege` and `eFrege+∀red`.
-/

public section

namespace Papers.arxiv_2112_11044

open Cslib.Logic.PL Cslib.Logic.PL.Frege Cslib.Logic.PL.Frege.Formula

universe u v

/-! ### Formula utilities: biconditional, variables, substitution -/

section FormulaUtils

variable {W W' : Type*}

/-- Propositional biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def propIff (φ ψ : Formula W) : Formula W :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Expansion of `propIff` into conjunction of implications. -/
theorem propIff_eq_and (φ ψ : Formula W) :
    propIff φ ψ = .and (.imp φ ψ) (.imp ψ φ) := rfl

/-- Boolean semantics of `propIff`. -/
@[simp] theorem eval_propIff (σ : W → Bool) (φ ψ : Formula W) :
    (propIff φ ψ).eval σ = decide (φ.eval σ = ψ.eval σ) := by
  simp only [propIff, Proposition.eval_and_bool, Proposition.eval_imp_bool]
  cases φ.eval σ <;> cases ψ.eval σ <;> rfl

/-- Boolean semantics of `⊤ : Formula W`. -/
@[simp] theorem eval_top_bool (σ : W → Bool) : (⊤ : Formula W).eval σ = true := rfl

/-- Boolean semantics of `Proposition.neg`. -/
theorem eval_neg_bool (σ : W → Bool) (φ : Formula W) :
    (Proposition.neg φ).eval σ = !φ.eval σ := by
  simp [Proposition.neg]

/-- Finite set of atoms occurring in a propositional formula. -/
@[expose] def propVars [DecidableEq W] : Formula W → Finset W
  | .atom x => {x}
  | .falsum => ∅
  | .and a b => propVars a ∪ propVars b
  | .or a b => propVars a ∪ propVars b
  | .imp a b => propVars a ∪ propVars b

/-- `propVars` of an atom is the singleton `{x}`. -/
@[simp] theorem propVars_atom [DecidableEq W] (x : W) :
    propVars (Proposition.atom x) = {x} := rfl

/-- `propVars` of `falsum` is empty. -/
@[simp] theorem propVars_falsum [DecidableEq W] :
    propVars (Proposition.falsum : Formula W) = ∅ := rfl

/-- `propVars` of `⊥` is empty. -/
@[simp] theorem propVars_bot [DecidableEq W] :
    propVars (⊥ : Formula W) = ∅ := rfl

/-- `propVars` of `⊤` is empty. -/
@[simp] theorem propVars_top [DecidableEq W] :
    propVars (⊤ : Formula W) = ∅ := rfl

/-- `propVars` of a conjunction is the union of its subformula atoms. -/
@[simp] theorem propVars_and [DecidableEq W] (a b : Formula W) :
    propVars (.and a b) = propVars a ∪ propVars b := rfl

/-- `propVars` of a disjunction is the union of its subformula atoms. -/
@[simp] theorem propVars_or [DecidableEq W] (a b : Formula W) :
    propVars (.or a b) = propVars a ∪ propVars b := rfl

/-- `propVars` of an implication is the union of its subformula atoms. -/
@[simp] theorem propVars_imp [DecidableEq W] (a b : Formula W) :
    propVars (.imp a b) = propVars a ∪ propVars b := rfl

/-- `propVars` of a negation equals the atoms of the negated formula. -/
theorem propVars_neg [DecidableEq W] (a : Formula W) :
    propVars (Proposition.neg a) = propVars a := by
  simp [Proposition.neg]

/-- `propVars` of `propIff` is the union of the atoms of both sides. -/
@[simp] theorem propVars_propIff [DecidableEq W] (a b : Formula W) :
    propVars (propIff a b) = propVars a ∪ propVars b := by
  ext x; simp [propIff]

/-- Formula evaluation depends only on the atoms in `propVars`. -/
theorem eval_congr_propVars [DecidableEq W] {φ : Formula W} {σ₁ σ₂ : W → Bool}
    (h : ∀ x ∈ propVars φ, σ₁ x = σ₂ x) : φ.eval σ₁ = φ.eval σ₂ := by
  induction φ with
  | atom x => exact h x (by simp [propVars])
  | falsum => rfl
  | and a b iha ihb =>
    simp only [Proposition.eval_and_bool,
      iha fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihb fun x hx ↦ h x (Finset.mem_union_right _ hx)]
  | or a b iha ihb =>
    simp only [Proposition.eval_or_bool,
      iha fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihb fun x hx ↦ h x (Finset.mem_union_right _ hx)]
  | imp a b iha ihb =>
    simp only [Proposition.eval_imp_bool,
      iha fun x hx ↦ h x (Finset.mem_union_left _ hx),
      ihb fun x hx ↦ h x (Finset.mem_union_right _ hx)]

/-- Variables of `imps Δ φ`. -/
theorem propVars_imps [DecidableEq W] (Δ : List (Formula W)) (φ : Formula W) :
    ∀ x, x ∈ propVars (imps Δ φ) ↔ (∃ δ ∈ Δ, x ∈ propVars δ) ∨ x ∈ propVars φ := by
  induction Δ with
  | nil => simp [imps]
  | cons a Δ ih =>
    intro x
    simp only [imps_cons, propVars, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨δ, hδ, hx⟩ | hφ)
      · exact Or.inl ⟨a, Or.inl rfl, ha⟩
      · exact Or.inl ⟨δ, Or.inr hδ, hx⟩
      · exact Or.inr hφ
    · rintro (⟨δ, rfl | hδ, hx⟩ | hφ)
      · exact Or.inl hx
      · exact Or.inr (Or.inl ⟨δ, hδ, hx⟩)
      · exact Or.inr (Or.inr hφ)

/-- Variables of `Literal.negFormula`. -/
theorem propVars_negFormula [DecidableEq W] (l : Literal W) :
    propVars l.negFormula = {l.1} := by
  rcases l with ⟨w, b⟩
  cases b <;> simp [Literal.negFormula, Proposition.neg, propVars]

/-- Variables of `Clause.toFormula`. -/
theorem mem_propVars_toFormula [DecidableEq W] {c : Clause W} {x : W} :
    x ∈ propVars c.toFormula → ∃ b : Bool, (x, b) ∈ c := by
  intro hx
  rw [Clause.toFormula, propVars_imps] at hx
  rcases hx with ⟨δ, hδ, hxδ⟩ | hxbot
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hδ
    rw [propVars_negFormula, Finset.mem_singleton] at hxδ
    exact ⟨l.2, hxδ ▸ List.mem_dedup.1 hl⟩
  · simp [propVars] at hxbot

/-- Structural simp rules for `Proposition.subst` on explicit constructors. -/
@[simp] theorem subst_atom (f : W → Formula W') (x : W) :
    (Proposition.atom x).subst f = f x := rfl

@[simp] theorem subst_falsum (f : W → Formula W') :
    (Proposition.falsum : Formula W).subst f = .falsum := rfl

@[simp] theorem subst_and (f : W → Formula W') (a b : Formula W) :
    (Proposition.and a b).subst f = .and (a.subst f) (b.subst f) := rfl

@[simp] theorem subst_or (f : W → Formula W') (a b : Formula W) :
    (Proposition.or a b).subst f = .or (a.subst f) (b.subst f) := rfl

@[simp] theorem subst_imp (f : W → Formula W') (a b : Formula W) :
    (Proposition.imp a b).subst f = .imp (a.subst f) (b.subst f) := rfl

/-- Evaluation commutes with `Proposition.subst`. -/
theorem eval_subst (f : W → Formula W') (σ : W' → Bool) (φ : Formula W) :
    (φ.subst f).eval σ = φ.eval (fun x ↦ (f x).eval σ) := by
  induction φ with
  | atom x => rfl
  | falsum => rfl
  | and a b iha ihb => simp [iha, ihb]
  | or a b iha ihb => simp [iha, ihb]
  | imp a b iha ihb => simp [iha, ihb]

/-- `Proposition.subst` distributes over `imps`. -/
theorem subst_imps (f : W → Formula W') (Δ : List (Formula W)) (φ : Formula W) :
    (imps Δ φ).subst f = imps (Δ.map (·.subst f)) (φ.subst f) := by
  induction Δ with
  | nil => rfl
  | cons a Δ ih => simp [imps_cons, ih]

/-- `Proposition.subst` distributes over `propIff`. -/
theorem subst_propIff (f : W → Formula W') (φ ψ : Formula W) :
    (propIff φ ψ).subst f = propIff (φ.subst f) (ψ.subst f) := rfl

/-- `Proposition.subst` preserves `Frege.IsAxiom`. -/
theorem isAxiom_subst {φ : Formula W} (h : IsAxiom φ) (f : W → Formula W') :
    IsAxiom (φ.subst f) := by
  cases h with
  | k a b => exact .k (a.subst f) (b.subst f)
  | s a b c => exact .s (a.subst f) (b.subst f) (c.subst f)
  | dne a => exact .dne (a.subst f)
  | andElimL a b => exact .andElimL (a.subst f) (b.subst f)
  | andElimR a b => exact .andElimR (a.subst f) (b.subst f)
  | andIntro a b => exact .andIntro (a.subst f) (b.subst f)
  | orIntroL a b => exact .orIntroL (a.subst f) (b.subst f)
  | orIntroR a b => exact .orIntroR (a.subst f) (b.subst f)
  | orElim a b c => exact .orElim (a.subst f) (b.subst f) (c.subst f)

/-- `Proposition.subst` preserves `Frege.IsProof`. -/
theorem isProof_subst {Γ L : List (Formula W)} (h : IsProof Γ L) (f : W → Formula W') :
    IsProof (Γ.map (·.subst f)) (L.map (·.subst f)) := by
  induction h with
  | nil => exact .nil
  | hyp _ hγ ih => exact ih.hyp (List.mem_map_of_mem hγ)
  | ax _ hax ih => exact ih.ax (isAxiom_subst hax f)
  | mp _ h1 h2 ih => exact ih.mp (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)

/-- `Proposition.subst` preserves `DerivableInSize`. -/
theorem derivSubst {Γ : List (Formula W)} {φ : Formula W} {n : ℕ}
    (h : DerivableInSize Γ φ n) (f : W → Formula W') :
    DerivableInSize (Γ.map (·.subst f)) (φ.subst f) n := by
  obtain ⟨L, hL, hφ, hlen⟩ := h
  exact ⟨L.map (·.subst f), isProof_subst hL f, List.mem_map_of_mem hφ, by simpa using hlen⟩

/-- Substitute a single atom `w` by a formula `ψ`. -/
@[expose] def substVar [DecidableEq W] (w : W) (ψ φ : Formula W) : Formula W :=
  φ.subst fun x ↦ if x = w then ψ else .atom x

/-- `substVar` on an atom. -/
@[simp] theorem substVar_atom [DecidableEq W] (w : W) (ψ : Formula W) (x : W) :
    substVar w ψ (.atom x) = if x = w then ψ else .atom x := rfl

/-- `substVar` on `falsum`. -/
@[simp] theorem substVar_falsum [DecidableEq W] (w : W) (ψ : Formula W) :
    substVar w ψ .falsum = .falsum := rfl

/-- `substVar` on `⊥`. -/
@[simp] theorem substVar_bot [DecidableEq W] (w : W) (ψ : Formula W) :
    substVar w ψ ⊥ = ⊥ := rfl

/-- `substVar` on `⊤`. -/
@[simp] theorem substVar_top [DecidableEq W] (w : W) (ψ : Formula W) :
    substVar w ψ ⊤ = ⊤ := rfl

/-- `substVar` on a conjunction. -/
@[simp] theorem substVar_and [DecidableEq W] (w : W) (ψ a b : Formula W) :
    substVar w ψ (.and a b) = .and (substVar w ψ a) (substVar w ψ b) := rfl

/-- `substVar` on a disjunction. -/
@[simp] theorem substVar_or [DecidableEq W] (w : W) (ψ a b : Formula W) :
    substVar w ψ (.or a b) = .or (substVar w ψ a) (substVar w ψ b) := rfl

/-- `substVar` on an implication. -/
@[simp] theorem substVar_imp [DecidableEq W] (w : W) (ψ a b : Formula W) :
    substVar w ψ (.imp a b) = .imp (substVar w ψ a) (substVar w ψ b) := rfl

/-- `substVar` on `propIff`. -/
@[simp] theorem substVar_propIff [DecidableEq W] (w : W) (ψ a b : Formula W) :
    substVar w ψ (propIff a b) = propIff (substVar w ψ a) (substVar w ψ b) := rfl

/-- `substVar` expressed as a uniform `Proposition.subst`. -/
theorem substVar_eq_subst [DecidableEq W] (w : W) (ψ φ : Formula W) :
    substVar w ψ φ = φ.subst (fun x ↦ if x = w then ψ else .atom x) := rfl

/-- Evaluation of `substVar`. -/
theorem eval_substVar [DecidableEq W] (w : W) (ψ φ : Formula W) (σ : W → Bool) :
    (substVar w ψ φ).eval σ = φ.eval (Function.update σ w (ψ.eval σ)) := by
  rw [substVar, eval_subst]
  congr 1
  funext x
  by_cases hxw : x = w
  · subst hxw; simp
  · simp [hxw]

/-- Atoms occurring in `substVar w ψ φ` when `ψ` has no atoms (`⊥` or `⊤`). -/
theorem propVars_substVar_subset [DecidableEq W] (w : W) {ψ : Formula W}
    (hψ : propVars ψ = ∅) (φ : Formula W) :
    propVars (substVar w ψ φ) ⊆ (propVars φ).erase w := by
  induction φ with
  | atom x =>
    intro y hy
    by_cases hxw : x = w
    · subst hxw; simp [substVar, hψ] at hy
    · simp only [substVar, subst_atom, hxw, ↓reduceIte, propVars, Finset.mem_singleton] at hy
      subst hy
      exact Finset.mem_erase.2 ⟨hxw, Finset.mem_singleton_self _⟩
  | falsum => simp [substVar, propVars]
  | and a b iha ihb =>
    intro y hy
    simp only [substVar, subst_and, propVars, Finset.mem_union] at hy
    rcases hy with ha | hb
    · have h1 := iha ha
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_left _ (Finset.mem_erase.1 h1).2⟩
    · have h1 := ihb hb
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_right _ (Finset.mem_erase.1 h1).2⟩
  | or a b iha ihb =>
    intro y hy
    simp only [substVar, subst_or, propVars, Finset.mem_union] at hy
    rcases hy with ha | hb
    · have h1 := iha ha
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_left _ (Finset.mem_erase.1 h1).2⟩
    · have h1 := ihb hb
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_right _ (Finset.mem_erase.1 h1).2⟩
  | imp a b iha ihb =>
    intro y hy
    simp only [substVar, subst_imp, propVars, Finset.mem_union] at hy
    rcases hy with ha | hb
    · have h1 := iha ha
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_left _ (Finset.mem_erase.1 h1).2⟩
    · have h1 := ihb hb
      exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 h1).1,
        Finset.mem_union_right _ (Finset.mem_erase.1 h1).2⟩

/-- Lift a clause formula over `W` into `Formula (W ⊕ ℕ)` via `Sum.inl`. -/
@[expose] def liftClauseFormula [DecidableEq W] (c : Clause W) : Formula (W ⊕ ℕ) :=
  c.toFormula.subst fun x ↦ .atom (Sum.inl x)

/-- Expansion of `liftClauseFormula` in terms of `Clause.toFormula`. -/
theorem liftClauseFormula_eq_subst [DecidableEq W] (c : Clause W) :
    liftClauseFormula c = c.toFormula.subst (fun x ↦ .atom (Sum.inl x)) := rfl

/-- `liftClauseFormula` on the empty clause is `⊥`. -/
@[simp] theorem liftClauseFormula_nil [DecidableEq W] :
    liftClauseFormula ([] : Clause W) = ⊥ := rfl

/-- `liftClauseFormula` is invariant under `List.dedup`. -/
theorem liftClauseFormula_dedup [DecidableEq W] (c : Clause W) :
    liftClauseFormula c.dedup = liftClauseFormula c := by
  have hded : c.dedup.dedup = c.dedup := List.Nodup.dedup (List.nodup_dedup c)
  simp [liftClauseFormula, Clause.toFormula, hded]

/-- `liftClauseFormula` on a positive unit clause `[(x, true)]` is `¬x → ⊥`. -/
@[simp] theorem liftClauseFormula_singleton_true [DecidableEq W] (x : W) :
    liftClauseFormula [(x, true)] = .imp (Proposition.neg (.atom (Sum.inl x))) ⊥ := rfl

/-- `liftClauseFormula` on a negative unit clause `[(x, false)]` is `x → ⊥`. -/
@[simp] theorem liftClauseFormula_singleton_false [DecidableEq W] (x : W) :
    liftClauseFormula [(x, false)] = .imp (.atom (Sum.inl x)) ⊥ := rfl

/-- Evaluation of `liftClauseFormula`. -/
theorem eval_liftClauseFormula [DecidableEq W] (c : Clause W) (σ : W ⊕ ℕ → Bool) :
    (liftClauseFormula c).eval σ = c.eval (fun x ↦ σ (Sum.inl x)) := by
  rw [liftClauseFormula, eval_subst]
  simpa using Clause.eval_toFormula (fun x ↦ σ (Sum.inl x)) c

/-- Variables of `liftClauseFormula` are all of the form `Sum.inl x` with `x ∈ vars(c)`. -/
theorem mem_propVars_liftClauseFormula [DecidableEq W] {c : Clause W} {w : W ⊕ ℕ} :
    w ∈ propVars (liftClauseFormula c) → ∃ x b, w = Sum.inl x ∧ (x, b) ∈ c := by
  have hsub : ∀ (φ : Formula W) (z : W ⊕ ℕ),
      z ∈ propVars (φ.subst fun x ↦ .atom (Sum.inl x)) →
      ∃ x, z = Sum.inl x ∧ x ∈ propVars φ := by
    intro φ
    induction φ with
    | atom x =>
      intro z hz
      simp only [subst_atom, propVars, Finset.mem_singleton] at hz
      exact ⟨x, hz, Finset.mem_singleton_self x⟩
    | falsum => intro z hz; simp at hz
    | and a b iha ihb =>
      intro z hz
      simp only [subst_and, propVars, Finset.mem_union] at hz
      rcases hz with ha | hb
      · obtain ⟨x, rfl, hx⟩ := iha _ ha
        exact ⟨x, rfl, Finset.mem_union_left _ hx⟩
      · obtain ⟨x, rfl, hx⟩ := ihb _ hb
        exact ⟨x, rfl, Finset.mem_union_right _ hx⟩
    | or a b iha ihb =>
      intro z hz
      simp only [subst_or, propVars, Finset.mem_union] at hz
      rcases hz with ha | hb
      · obtain ⟨x, rfl, hx⟩ := iha _ ha
        exact ⟨x, rfl, Finset.mem_union_left _ hx⟩
      · obtain ⟨x, rfl, hx⟩ := ihb _ hb
        exact ⟨x, rfl, Finset.mem_union_right _ hx⟩
    | imp a b iha ihb =>
      intro z hz
      simp only [subst_imp, propVars, Finset.mem_union] at hz
      rcases hz with ha | hb
      · obtain ⟨x, rfl, hx⟩ := iha _ ha
        exact ⟨x, rfl, Finset.mem_union_left _ hx⟩
      · obtain ⟨x, rfl, hx⟩ := ihb _ hb
        exact ⟨x, rfl, Finset.mem_union_right _ hx⟩
  intro hw
  obtain ⟨x, rfl, hx⟩ := hsub c.toFormula w hw
  obtain ⟨b, hb⟩ := mem_propVars_toFormula hx
  exact ⟨x, b, rfl, hb⟩

end FormulaUtils

/-! ### Natural-deduction combinators for `Cslib.Logic.PL.Frege` -/

section FregeCombinators

variable {W : Type*}

/-- Monotonicity of `DerivableInSize` in hypotheses. -/
theorem derivMonoHyp {Γ Γ' : List (Formula W)} {φ : Formula W} {n : ℕ}
    (h : DerivableInSize Γ φ n) (hsub : Γ ⊆ Γ') : DerivableInSize Γ' φ n := by
  obtain ⟨L, hL, hφ, hlen⟩ := h
  exact ⟨L, hL.mono hsub, hφ, hlen⟩

/-- Single-hypothesis deduction theorem (`20 * n` lines). -/
theorem derivDeduct {Γ : List (Formula W)} {a b : Formula W} {n : ℕ}
    (h : DerivableInSize (Γ ++ [a]) b n) : DerivableInSize Γ (.imp a b) (20 * n) := by
  obtain ⟨M, hM, hb, hlen⟩ := h
  obtain ⟨L', g, hmem⟩ := hM.deduction (L := []) .nil
  refine ⟨L', g.proof, hmem b hb, ?_⟩
  have h1 := g.length_of_nil
  simp only [List.length_cons, List.length_nil] at h1
  omega

/-- Multi-hypothesis deduction theorem (`10 * (|Δ| + 1) * n` lines). -/
theorem derivDeductList {Γ Δ : List (Formula W)} {b : Formula W} {n : ℕ}
    (h : DerivableInSize (Γ ++ Δ) b n) :
    DerivableInSize Γ (imps Δ b) (10 * (Δ.length + 1) * n) := by
  obtain ⟨M, hM, hb, hlen⟩ := h
  obtain ⟨L', g, hmem⟩ := hM.deduction (L := []) .nil
  exact ⟨L', g.proof, hmem b hb, g.length_of_nil.trans (Nat.mul_le_mul_left _ hlen)⟩

/-- Cut for `DerivableInSize`: derive `ψ` using an intermediate lemma `φ`. -/
theorem derivCut1 {Γ : List (Formula W)} {φ ψ : Formula W} {m n : ℕ}
    (hφ : DerivableInSize Γ φ m) (hψ : DerivableInSize (Γ ++ [φ]) ψ n) :
    DerivableInSize Γ ψ (m + n) := by
  obtain ⟨L, hL, hφL, hLlen⟩ := hφ
  obtain ⟨M, hM, hψM, hMlen⟩ := hψ
  obtain ⟨M', hM', hM'len, hmem⟩ := hM.cut hL fun δ hδ ↦ by
    simp only [List.mem_singleton] at hδ; subst hδ; exact hφL
  exact ⟨M' ++ L, hM', hmem ψ hψM, by simp; omega⟩

/-- Proof by contradiction (`¬φ ⊢ ⊥` gives `⊢ φ`). -/
theorem derivByContra {Γ : List (Formula W)} {φ : Formula W} {n : ℕ}
    (h : DerivableInSize (Γ ++ [Proposition.neg φ]) ⊥ n) :
    DerivableInSize Γ φ (20 * n + 2) :=
  ((DerivableInSize.ax (.dne φ)).mp (derivDeduct h)).mono (by omega)

/-- Principle of explosion (`⊥ → φ` in 7 lines). -/
theorem derivEfq (Γ : List (Formula W)) (φ : Formula W) :
    DerivableInSize Γ (.imp ⊥ φ) 7 :=
  ((DerivableInSize.ax (.k ⊥ (Proposition.neg φ))).trans (.ax (.dne φ))).mono (by omega)

/-- Derive any formula from `⊥`. -/
theorem derivExFalso {Γ : List (Formula W)} {n : ℕ} (φ : Formula W)
    (h : DerivableInSize Γ ⊥ n) : DerivableInSize Γ φ (n + 8) :=
  ((derivEfq Γ φ).mp h).mono (by omega)

/-- `⊤` is derivable in 5 lines. -/
theorem derivTop (Γ : List (Formula W)) : DerivableInSize Γ ⊤ 5 :=
  DerivableInSize.id ⊥

/-- Conjunction introduction. -/
theorem derivAndI {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (ha : DerivableInSize Γ a m) (hb : DerivableInSize Γ b n) :
    DerivableInSize Γ (.and a b) (m + n + 3) :=
  (((DerivableInSize.ax (.andIntro a b)).mp ha).mp hb).mono (by omega)

/-- Conjunction left elimination. -/
theorem derivAndEL {Γ : List (Formula W)} {a b : Formula W} {n : ℕ}
    (h : DerivableInSize Γ (.and a b) n) : DerivableInSize Γ a (n + 2) :=
  ((DerivableInSize.ax (.andElimL a b)).mp h).mono (by omega)

/-- Conjunction right elimination. -/
theorem derivAndER {Γ : List (Formula W)} {a b : Formula W} {n : ℕ}
    (h : DerivableInSize Γ (.and a b) n) : DerivableInSize Γ b (n + 2) :=
  ((DerivableInSize.ax (.andElimR a b)).mp h).mono (by omega)

/-- Disjunction left introduction. -/
theorem derivOrIL {Γ : List (Formula W)} {a : Formula W} (b : Formula W) {n : ℕ}
    (ha : DerivableInSize Γ a n) : DerivableInSize Γ (.or a b) (n + 2) :=
  ((DerivableInSize.ax (.orIntroL a b)).mp ha).mono (by omega)

/-- Disjunction right introduction. -/
theorem derivOrIR {Γ : List (Formula W)} (a : Formula W) {b : Formula W} {n : ℕ}
    (hb : DerivableInSize Γ b n) : DerivableInSize Γ (.or a b) (n + 2) :=
  ((DerivableInSize.ax (.orIntroR a b)).mp hb).mono (by omega)

/-- Disjunction elimination (`a ∨ b` together with sub-proofs under `a` and `b`). -/
theorem derivOrE {Γ : List (Formula W)} {a b c : Formula W} {k m n : ℕ}
    (hab : DerivableInSize Γ (.or a b) k)
    (ha : DerivableInSize (Γ ++ [a]) c m) (hb : DerivableInSize (Γ ++ [b]) c n) :
    DerivableInSize Γ c (20 * m + 20 * n + k + 4) :=
  ((((DerivableInSize.ax (.orElim a b c)).mp (derivDeduct ha)).mp
    (derivDeduct hb)).mp hab).mono (by omega)

/-- Biconditional introduction. -/
theorem derivIffI {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (h1 : DerivableInSize (Γ ++ [a]) b m) (h2 : DerivableInSize (Γ ++ [b]) a n) :
    DerivableInSize Γ (propIff a b) (20 * m + 20 * n + 3) :=
  (derivAndI (derivDeduct h1) (derivDeduct h2)).mono (by omega)

/-- Biconditional left-to-right elimination. -/
theorem derivIffMP {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (h : DerivableInSize Γ (propIff a b) m) (ha : DerivableInSize Γ a n) :
    DerivableInSize Γ b (m + n + 3) :=
  ((derivAndEL h).mp ha).mono (by omega)

/-- Biconditional right-to-left elimination. -/
theorem derivIffMPR {Γ : List (Formula W)} {a b : Formula W} {m n : ℕ}
    (h : DerivableInSize Γ (propIff a b) m) (hb : DerivableInSize Γ b n) :
    DerivableInSize Γ a (m + n + 3) :=
  ((derivAndER h).mp hb).mono (by omega)

/-- Law of excluded middle `φ ∨ ¬φ` in constant size (`2100` lines). -/
theorem derivLem (Γ : List (Formula W)) (φ : Formula W) :
    DerivableInSize Γ (.or φ (Proposition.neg φ)) 2100 := by
  have h1 : DerivableInSize ((Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ++ [φ]) ⊥ 5 := by
    have hneg : DerivableInSize ((Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ++ [φ])
        (Proposition.neg (.or φ (Proposition.neg φ))) 1 := .hyp (by simp)
    have hφ : DerivableInSize ((Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ++ [φ]) φ 1 :=
      .hyp (by simp)
    exact (hneg.mp (derivOrIL (Proposition.neg φ) hφ)).mono (by omega)
  have h2 : DerivableInSize (Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))]) ⊥ 104 := by
    have hneg : DerivableInSize (Γ ++ [Proposition.neg (.or φ (Proposition.neg φ))])
        (Proposition.neg (.or φ (Proposition.neg φ))) 1 := .hyp (by simp)
    exact (hneg.mp (derivOrIR φ (derivDeduct h1))).mono (by omega)
  exact (derivByContra h2).mono (by omega)

/-- Classical case split on `p`: from `Γ, p ⊢ c` and `Γ, ¬p ⊢ c`, derive `Γ ⊢ c`. -/
theorem derivCaseSplit {Γ : List (Formula W)} {p c : Formula W} {m n : ℕ}
    (hp : DerivableInSize (Γ ++ [p]) c m) (hnp : DerivableInSize (Γ ++ [Proposition.neg p]) c n) :
    DerivableInSize Γ c (20 * m + 20 * n + 2104) :=
  (derivOrE (derivLem Γ p) hp hnp).mono (by omega)

/-- Detach a list of antecedents `Δ` from `imps Δ φ` when every `δ ∈ Δ` is derivable. -/
theorem derivImpsElim {Γ : List (Formula W)} {Δ : List (Formula W)} {φ : Formula W}
    {m k : ℕ} (h : DerivableInSize Γ (imps Δ φ) m)
    (hΔ : ∀ δ ∈ Δ, DerivableInSize Γ δ k) :
    DerivableInSize Γ φ (m + Δ.length * (k + 1)) := by
  induction Δ generalizing m with
  | nil => simpa using h
  | cons a Δ ih =>
    have ha := hΔ a List.mem_cons_self
    have hstep := h.mp ha
    have hrec := ih hstep (fun δ hδ ↦ hΔ δ (List.mem_cons_of_mem _ hδ))
    exact hrec.mono (by simp only [List.length_cons]; nlinarith)

end FregeCombinators

/-! ### Propositional Extended Frege (`EFrege`) and Polynomial Boundedness -/

namespace EFrege

/-- An extension definition introducing fresh atom `Sum.inr idx` equivalent to `rhs`. -/
@[ext]
structure ExtDef (W : Type v) where
  /-- Index of the fresh extension variable `Sum.inr idx`. -/
  idx : ℕ
  /-- Defining formula over original variables and earlier extension variables. -/
  rhs : Formula (W ⊕ ℕ)

/-- The defining biconditional axiom `e_idx ↔ rhs`. -/
@[expose] def ExtDef.formula {W : Type v} (d : ExtDef W) : Formula (W ⊕ ℕ) :=
  propIff (.atom (Sum.inr d.idx)) d.rhs

/-- Expansion of `ExtDef.formula` as `propIff`. -/
theorem ExtDef.formula_eq_propIff {W : Type v} (d : ExtDef W) :
    d.formula = propIff (.atom (Sum.inr d.idx)) d.rhs := rfl

/-- Boolean evaluation of `ExtDef.formula`. -/
@[simp] theorem ExtDef.eval_formula {W : Type v} (d : ExtDef W) (σ : W ⊕ ℕ → Bool) :
    d.formula.eval σ = decide (σ (Sum.inr d.idx) = d.rhs.eval σ) := by
  rw [ExtDef.formula, eval_propIff]; rfl

/-- Substitution into `ExtDef.formula`. -/
@[simp] theorem ExtDef.subst_formula {W : Type v} {W' : Type*} (d : ExtDef W)
    (f : W ⊕ ℕ → Formula W') :
    d.formula.subst f = propIff (f (Sum.inr d.idx)) (d.rhs.subst f) := rfl

/-- Acyclic list of extension definitions (newest first): each `d.idx` is fresh and `d.rhs`
mentions only original variables `Sum.inl _` and previously defined extension variables in `ds`. -/
inductive ValidExts {W : Type v} [DecidableEq W] : List (ExtDef W) → Prop where
  /-- Empty extension list. -/
  | nil : ValidExts []
  /-- Prepending a fresh extension definition referencing only earlier extensions. -/
  | cons {d : ExtDef W} {ds : List (ExtDef W)} :
      ValidExts ds →
      (∀ d' ∈ ds, d.idx ≠ d'.idx) →
      (∀ k, Sum.inr k ∈ propVars d.rhs → ∃ d' ∈ ds, d'.idx = k) →
      ValidExts (d :: ds)

/-- Every extension variable occurring in an earlier definition's `rhs` is also in the tail. -/
theorem ValidExts.rhs_closed {W : Type v} [DecidableEq W] {ds : List (ExtDef W)}
    (h : ValidExts ds) :
    ∀ d ∈ ds, ∀ k, Sum.inr k ∈ propVars d.rhs → ∃ d' ∈ ds, d'.idx = k := by
  induction h with
  | nil => intro d hd; cases hd
  | @cons d ds hds _ hclosed ih =>
    intro d₀ hd₀ k hk
    rcases List.mem_cons.1 hd₀ with rfl | hmem
    · obtain ⟨d', hd', rfl⟩ := hclosed k hk
      exact ⟨d', List.mem_cons_of_mem _ hd', rfl⟩
    · obtain ⟨d', hd', rfl⟩ := ih d₀ hmem k hk
      exact ⟨d', List.mem_cons_of_mem _ hd', rfl⟩

/-- Extend any original assignment `σ : W → Bool` to `W ⊕ ℕ → Bool` satisfying all extension
axioms in `ds`. -/
theorem ValidExts.exists_assign {W : Type v} [DecidableEq W] {ds : List (ExtDef W)}
    (h : ValidExts ds) (σ : W → Bool) :
    ∃ σ' : W ⊕ ℕ → Bool,
      (∀ x : W, σ' (Sum.inl x) = σ x) ∧
      (∀ d ∈ ds, d.formula.eval σ' = true) := by
  induction h with
  | nil => exact ⟨Sum.elim σ (fun _ ↦ false), fun _ ↦ rfl, fun _ h ↦ by cases h⟩
  | @cons d ds hds hfresh hclosed ih =>
    obtain ⟨σ₁, hbase, hsat⟩ := ih
    let σ' : W ⊕ ℕ → Bool := Function.update σ₁ (Sum.inr d.idx) (d.rhs.eval σ₁)
    refine ⟨σ', fun x ↦ by simp [σ', hbase], fun d₀ hd₀ ↦ ?_⟩
    rcases List.mem_cons.1 hd₀ with rfl | hmem
    · have hrhs : Proposition.eval σ' d₀.rhs = Proposition.eval σ₁ d₀.rhs := by
        apply eval_congr_propVars
        intro w hw
        cases w with
        | inl x => simp [σ']
        | inr k =>
          obtain ⟨d', hd', rfl⟩ := hclosed k hw
          have hne : (Sum.inr d'.idx : W ⊕ ℕ) ≠ Sum.inr d₀.idx :=
            fun heq ↦ hfresh d' hd' (Sum.inr.inj heq).symm
          simp [σ', hne]
      simp [ExtDef.formula, σ', hrhs]
    · have hEq : d₀.formula.eval σ' = d₀.formula.eval σ₁ := by
        apply eval_congr_propVars
        intro w hw
        cases w with
        | inl x => simp [σ']
        | inr k =>
          have hne : k ≠ d.idx := by
            simp only [ExtDef.formula, propIff, propVars, Finset.mem_union,
              Finset.mem_singleton] at hw
            rcases hw with (h1 | h1) | (h1 | h1)
            · cases h1; exact (hfresh d₀ hmem).symm
            · obtain ⟨d', hd', rfl⟩ := hds.rhs_closed d₀ hmem k h1
              exact (hfresh d' hd').symm
            · obtain ⟨d', hd', rfl⟩ := hds.rhs_closed d₀ hmem k h1
              exact (hfresh d' hd').symm
            · cases h1; exact (hfresh d₀ hmem).symm
          simp [σ', hne]
      rw [hEq]
      exact hsat d₀ hmem

/-- A propositional `eFrege` refutation of a CNF `φ` of size at most `s` (`|exts| + |L| ≤ s`). -/
@[expose] def RefutableInSize {W : Type v} [DecidableEq W] (φ : CNF W) (s : ℕ) : Prop :=
  ∃ (exts : List (ExtDef W)) (L : List (Formula (W ⊕ ℕ))),
    ValidExts exts ∧
    Frege.IsProof (φ.map liftClauseFormula ++ exts.map ExtDef.formula) L ∧
    (⊥ : Formula (W ⊕ ℕ)) ∈ L ∧
    exts.length + L.length ≤ s

/-- Monotonicity of `EFrege.RefutableInSize` in the size bound. -/
theorem RefutableInSize.mono {W : Type v} [DecidableEq W] {φ : CNF W} {s t : ℕ}
    (h : RefutableInSize φ s) (hst : s ≤ t) : RefutableInSize φ t := by
  obtain ⟨exts, L, hv, hp, hbot, hlen⟩ := h
  exact ⟨exts, L, hv, hp, hbot, hlen.trans hst⟩

/-- Soundness of propositional Extended Frege. -/
theorem sound {W : Type v} [DecidableEq W] {φ : CNF W} {s : ℕ}
    (h : RefutableInSize φ s) : ¬ φ.Satisfiable := by
  obtain ⟨exts, L, hv, hp, hbot, -⟩ := h
  rintro ⟨σ, hσ⟩
  obtain ⟨σ', hbase, hsat⟩ := hv.exists_assign σ
  have hΓ : ∀ γ ∈ φ.map liftClauseFormula ++ exts.map ExtDef.formula, γ.eval σ' = true := by
    intro γ hγ
    rcases List.mem_append.1 hγ with hc | hd
    · obtain ⟨c, hcMem, rfl⟩ := List.mem_map.1 hc
      rw [eval_liftClauseFormula]
      have heq : (fun x ↦ σ' (Sum.inl x)) = σ := funext hbase
      rw [heq]
      exact List.all_eq_true.1 hσ c hcMem
    · obtain ⟨d, hdMem, rfl⟩ := List.mem_map.1 hd
      exact hsat d hdMem
  have := hp.eval hΓ ⊥ hbot
  simp at this

end EFrege

/-- Syntactic size of a CNF formula (total literal occurrences plus clause count plus 1). -/
@[expose] def cnfSize {W : Type v} (φ : CNF W) : ℕ :=
  (φ.map List.length).sum + φ.length + 1

/-- Expansion of `cnfSize` in terms of clause lengths and count. -/
theorem cnfSize_eq_sum_add {W : Type v} (φ : CNF W) :
    cnfSize φ = (φ.map List.length).sum + φ.length + 1 := rfl

/-- `cnfSize` of the empty CNF is `1`. -/
@[simp] theorem cnfSize_nil {W : Type v} : cnfSize ([] : CNF W) = 1 := rfl

/-- `cnfSize` is always positive. -/
theorem cnfSize_pos {W : Type v} (φ : CNF W) : 0 < cnfSize φ :=
  Nat.succ_pos _

/-- Clause count is strictly bounded by `cnfSize`. -/
theorem length_lt_cnfSize {W : Type v} (φ : CNF W) : φ.length < cnfSize φ := by
  simp only [cnfSize]; omega

/-- `cnfSize` on a concatenated CNF. -/
theorem cnfSize_append {W : Type v} (φ₁ φ₂ : CNF W) :
    cnfSize (φ₁ ++ φ₂) = cnfSize φ₁ + cnfSize φ₂ - 1 := by
  simp only [cnfSize, List.map_append, List.sum_append, List.length_append]
  omega

/-- `cnfSize` is invariant under bijective variable relabeling of literals. -/
theorem cnfSize_map_map {W W' : Type*} (φ : CNF W) (f : Literal W → Literal W') :
    cnfSize (φ.map (List.map f)) = cnfSize φ := by
  simp [cnfSize, List.map_map, Function.comp_def]

/-- **Polynomial boundedness of propositional Extended Frege** (an open complexity-theoretic
hypothesis; by Cook–Reckhow, equivalent to `eFrege` being polynomially bounded, which implies
`NP = coNP`). -/
@[expose] def PropositionalEFregePolyBounded : Prop :=
  ∃ c k : ℕ, ∀ (n : ℕ) (φ : CNF (Fin n)),
    ¬ φ.Satisfiable → EFrege.RefutableInSize φ (c * (n + cnfSize φ) ^ k)

/-! ### Quantified Extended Frege with Universal Reduction (`eFrege+∀red`) -/

namespace EFregeAllRed

/-- A QBF extension definition `e_idx ↔ rhs` placed immediately left of quantifier prefix position
`level` (so `e_idx` is strictly left of every universal `u` with `level ≤ Φ.varIndex u`). -/
@[ext]
structure QExtDef (W : Type v) where
  /-- Index of the fresh existential extension variable `Sum.inr idx`. -/
  idx : ℕ
  /-- Quantifier-prefix insertion position (`≤ Φ.prefixList.length`). -/
  level : ℕ
  /-- Defining formula over variables with strictly smaller prefix position or earlier extensions
  at level `≤ level`. -/
  rhs : Formula (W ⊕ ℕ)

/-- The defining biconditional axiom `e_idx ↔ rhs`. -/
@[expose] def QExtDef.formula {W : Type v} (d : QExtDef W) : Formula (W ⊕ ℕ) :=
  propIff (.atom (Sum.inr d.idx)) d.rhs

/-- Expansion of `QExtDef.formula` as `propIff`. -/
theorem QExtDef.formula_eq_propIff {W : Type v} (d : QExtDef W) :
    d.formula = propIff (.atom (Sum.inr d.idx)) d.rhs := rfl

/-- Boolean evaluation of `QExtDef.formula`. -/
@[simp] theorem QExtDef.eval_formula {W : Type v} (d : QExtDef W) (σ : W ⊕ ℕ → Bool) :
    d.formula.eval σ = decide (σ (Sum.inr d.idx) = d.rhs.eval σ) := by
  rw [QExtDef.formula, eval_propIff]; rfl

/-- Substitution into `QExtDef.formula`. -/
@[simp] theorem QExtDef.subst_formula {W : Type v} {W' : Type*} (d : QExtDef W)
    (f : W ⊕ ℕ → Formula W') :
    d.formula.subst f = propIff (f (Sum.inr d.idx)) (d.rhs.subst f) := rfl

/-- Valid prefix-respecting extension list (newest first) for a prenex QBF `Φ`. -/
inductive ValidQExts {W : Type v} [DecidableEq W] (Φ : PCNF W) : List (QExtDef W) → Prop where
  /-- Empty extension list. -/
  | nil : ValidQExts Φ []
  /-- Prepending a fresh extension definition at prefix position `d.level`. -/
  | cons {d : QExtDef W} {ds : List (QExtDef W)} :
      ValidQExts Φ ds →
      d.level ≤ Φ.prefixList.length →
      (∀ d' ∈ ds, d.idx ≠ d'.idx) →
      (∀ v, Sum.inl v ∈ propVars d.rhs → v ∈ Φ.prefixVars ∧ Φ.varIndex v < d.level) →
      (∀ k, Sum.inr k ∈ propVars d.rhs → ∃ d' ∈ ds, d'.idx = k ∧ d'.level ≤ d.level) →
      ValidQExts Φ (d :: ds)

/-- Every variable in every defining `rhs` respects the prefix level ordering. -/
theorem ValidQExts.closed {W : Type v} [DecidableEq W] {Φ : PCNF W} {ds : List (QExtDef W)}
    (h : ValidQExts Φ ds) :
    ∀ d ∈ ds,
      (∀ v, Sum.inl v ∈ propVars d.rhs → v ∈ Φ.prefixVars ∧ Φ.varIndex v < d.level) ∧
      (∀ k, Sum.inr k ∈ propVars d.rhs → ∃ d' ∈ ds, d'.idx = k ∧ d'.level ≤ d.level) := by
  induction h with
  | nil => intro d hd; cases hd
  | @cons d ds hds _ _ hOrig hExt ih =>
    intro d₀ hd₀
    rcases List.mem_cons.1 hd₀ with rfl | hmem
    · refine ⟨hOrig, fun k hk ↦ ?_⟩
      obtain ⟨d', hd', rfl, hle⟩ := hExt k hk
      exact ⟨d', List.mem_cons_of_mem _ hd', rfl, hle⟩
    · obtain ⟨h1, h2⟩ := ih d₀ hmem
      refine ⟨h1, fun k hk ↦ ?_⟩
      obtain ⟨d', hd', rfl, hle⟩ := h2 k hk
      exact ⟨d', List.mem_cons_of_mem _ hd', rfl, hle⟩

/-- Side condition for universal reduction `∀red` on universal variable `u` in `φ`:
no original or extension variable occurring in `φ` lies strictly to the right of `u` in `Φ`. -/
@[expose] def AllRedSideCond {W : Type v} [DecidableEq W] (Φ : PCNF W)
    (exts : List (QExtDef W)) (u : W) (φ : Formula (W ⊕ ℕ)) : Prop :=
  Φ.isUniversal u ∧
  (∀ v, Sum.inl v ∈ propVars φ → v ∈ Φ.prefixVars ∧ Φ.varIndex v ≤ Φ.varIndex u) ∧
  (∀ k, Sum.inr k ∈ propVars φ → ∃ d ∈ exts, d.idx = k ∧ d.level ≤ Φ.varIndex u)

/-- An `eFrege+∀red` derivation from `Φ` with extension definitions `exts` (newest line first):
matrix clauses, extension axioms, Frege axioms, modus ponens, and universal reduction `u ↦ ⊥/⊤`. -/
inductive IsProof {W : Type v} [DecidableEq W] (Φ : PCNF W) (exts : List (QExtDef W)) :
    List (Formula (W ⊕ ℕ)) → Prop where
  /-- Empty derivation. -/
  | nil : IsProof Φ exts []
  /-- Matrix clause hypothesis. -/
  | mat {L : List (Formula (W ⊕ ℕ))} {c : Clause W} :
      IsProof Φ exts L → c ∈ Φ.matrix → IsProof Φ exts (liftClauseFormula c :: L)
  /-- Extension axiom hypothesis. -/
  | ext {L : List (Formula (W ⊕ ℕ))} {d : QExtDef W} :
      IsProof Φ exts L → d ∈ exts → IsProof Φ exts (d.formula :: L)
  /-- Frege axiom instance. -/
  | ax {L : List (Formula (W ⊕ ℕ))} {φ : Formula (W ⊕ ℕ)} :
      IsProof Φ exts L → Frege.IsAxiom φ → IsProof Φ exts (φ :: L)
  /-- Modus ponens. -/
  | mp {L : List (Formula (W ⊕ ℕ))} {φ ψ : Formula (W ⊕ ℕ)} :
      IsProof Φ exts L → φ ∈ L → .imp φ ψ ∈ L → IsProof Φ exts (ψ :: L)
  /-- Universal reduction `∀red`: substitute `u ↦ ⊥` (`b = false`) or `u ↦ ⊤` (`b = true`). -/
  | allRed {L : List (Formula (W ⊕ ℕ))} {φ : Formula (W ⊕ ℕ)} {u : W} (b : Bool) :
      IsProof Φ exts L → φ ∈ L → AllRedSideCond Φ exts u φ →
      IsProof Φ exts (substVar (Sum.inl u) (if b then ⊤ else ⊥) φ :: L)

/-- Every propositional Frege proof from matrix clauses and extension axioms is an `EFregeAllRed`
proof. -/
theorem IsProof.ofFrege {W : Type v} [DecidableEq W] {Φ : PCNF W} {exts : List (QExtDef W)}
    {L : List (Formula (W ⊕ ℕ))}
    (h : Frege.IsProof (Φ.matrix.map liftClauseFormula ++ exts.map QExtDef.formula) L) :
    IsProof Φ exts L := by
  induction h with
  | nil => exact .nil
  | hyp _ hmem ih =>
    rcases List.mem_append.1 hmem with hm | he
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      exact ih.mat hc
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
      exact ih.ext hd
  | ax _ hax ih => exact ih.ax hax
  | mp _ h1 h2 ih => exact ih.mp h1 h2

/-- Stacking a propositional Frege derivation from hypotheses already proved in `L` on top of an
`EFregeAllRed` proof `L` adds at most `M.length` lines. -/
theorem IsProof.appendFrege {W : Type v} [DecidableEq W] {Φ : PCNF W} {exts : List (QExtDef W)}
    {L M : List (Formula (W ⊕ ℕ))} (hL : IsProof Φ exts L)
    (hM : Frege.IsProof
      ((Φ.matrix.map liftClauseFormula ++ exts.map QExtDef.formula) ++ L) M) :
    ∃ M' : List (Formula (W ⊕ ℕ)),
      IsProof Φ exts (M' ++ L) ∧ M'.length ≤ M.length ∧ ∀ φ ∈ M, φ ∈ M' ++ L := by
  induction hM with
  | nil => exact ⟨[], hL, le_rfl, fun _ h ↦ by cases h⟩
  | @hyp M₀ φ _ hmem ih =>
    obtain ⟨M', hP', hlen, hsub⟩ := ih
    rcases List.mem_append.1 hmem with hbase | hInL
    · rcases List.mem_append.1 hbase with hm | he
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
        refine ⟨liftClauseFormula c :: M', hP'.mat hc, by simp; omega, fun ψ hψ ↦ ?_⟩
        rcases List.mem_cons.1 hψ with rfl | hψ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub ψ hψ')
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 he
        refine ⟨d.formula :: M', hP'.ext hd, by simp; omega, fun ψ hψ ↦ ?_⟩
        rcases List.mem_cons.1 hψ with rfl | hψ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub ψ hψ')
    · refine ⟨M', hP', by simp; omega, fun ψ hψ ↦ ?_⟩
      rcases List.mem_cons.1 hψ with rfl | hψ'
      · exact List.mem_append_right _ hInL
      · exact hsub ψ hψ'
  | @ax M₀ φ _ hax ih =>
    obtain ⟨M', hP', hlen, hsub⟩ := ih
    refine ⟨φ :: M', hP'.ax hax, by simp; omega, fun ψ hψ ↦ ?_⟩
    rcases List.mem_cons.1 hψ with rfl | hψ'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub ψ hψ')
  | @mp M₀ φ ψ _ h1 h2 ih =>
    obtain ⟨M', hP', hlen, hsub⟩ := ih
    refine ⟨ψ :: M', hP'.mp (hsub φ h1) (hsub (.imp φ ψ) h2), by simp; omega, fun χ hχ ↦ ?_⟩
    rcases List.mem_cons.1 hχ with rfl | hχ'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hsub χ hχ')

/-- An `eFrege+∀red` refutation of `Φ` of size at most `s` (`|exts| + |L| ≤ s`). -/
@[expose] def RefutableInSize {W : Type v} [DecidableEq W] (Φ : PCNF W) (s : ℕ) : Prop :=
  ∃ (exts : List (QExtDef W)) (L : List (Formula (W ⊕ ℕ))),
    ValidQExts Φ exts ∧ IsProof Φ exts L ∧ (⊥ : Formula (W ⊕ ℕ)) ∈ L ∧
    exts.length + L.length ≤ s

/-- Monotonicity of `EFregeAllRed.RefutableInSize` in size. -/
theorem RefutableInSize.mono {W : Type v} [DecidableEq W] {Φ : PCNF W} {s t : ℕ}
    (h : RefutableInSize Φ s) (hst : s ≤ t) : RefutableInSize Φ t := by
  obtain ⟨exts, L, hv, hp, hbot, hlen⟩ := h
  exact ⟨exts, L, hv, hp, hbot, hlen.trans hst⟩

/-- Helper: extracting an existential winning strategy (Skolem functions) from a true QBF prefix. -/
private theorem exists_skolem_of_eval_quantify_true {W : Type v} [DecidableEq W]
    {qs : List (W × Bool)} (hnd : (qs.map Prod.fst).Nodup) {φ : CNF W} {σ : W → Bool}
    (htrue : (PCNF.quantify qs (QBF.ofCNF φ)).eval σ = true) :
    ∃ S : (W → Bool) → (W → Bool),
      (∀ γ x, x ∉ qs.map Prod.fst → S γ x = σ x) ∧
      (∀ γ u, (u, false) ∈ qs → S γ u = γ u) ∧
      (∀ (k : ℕ) (hk : k < qs.length) γ₁ γ₂,
        (∀ (j : ℕ) (hj : j < qs.length), j ≤ k → (qs[j]'hj).2 = false →
          γ₁ (qs[j]'hj).1 = γ₂ (qs[j]'hj).1) →
        S γ₁ (qs[k]'hk).1 = S γ₂ (qs[k]'hk).1) ∧
      (∀ γ, φ.eval (S γ) = true) := by
  induction qs generalizing σ with
  | nil =>
    refine ⟨fun _ ↦ σ, fun _ _ _ ↦ rfl, fun _ _ h ↦ (by cases h), fun _ hk ↦ (by cases hk),
      fun _ ↦ ?_⟩
    simpa [PCNF.quantify_nil, QBF.eval_ofCNF] using htrue
  | cons q qs ih =>
    rcases q with ⟨v, isEx⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases isEx
    · -- Universal `∀ v`: both `v = false` and `v = true` are true
      simp only [PCNF.quantify_cons_false, QBF.eval_all, Bool.and_eq_true] at htrue
      obtain ⟨S₀, hout₀, hun₀, hdep₀, hsat₀⟩ := ih hnd.2 htrue.1
      obtain ⟨S₁, hout₁, hun₁, hdep₁, hsat₁⟩ := ih hnd.2 htrue.2
      refine ⟨fun γ ↦ if γ v then S₁ γ else S₀ γ, ?_, ?_, ?_, ?_⟩
      · intro γ x hx
        have hxv : x ≠ v := fun h ↦ hx (by simp [h])
        have hxqs : x ∉ qs.map Prod.fst := fun h ↦ hx (by simp [h])
        dsimp only
        split_ifs
        · rw [hout₁ γ x hxqs, Function.update_of_ne hxv]
        · rw [hout₀ γ x hxqs, Function.update_of_ne hxv]
      · intro γ u hu
        rcases List.mem_cons.1 hu with hEq | hu'
        · have huv : u = v := congrArg Prod.fst hEq
          subst huv
          cases hγu : γ u
          · simp only [hγu, Bool.false_eq_true, ↓reduceIte]; rw [hout₀ γ u hnd.1]; simp
          · simp only [hγu, ↓reduceIte]; rw [hout₁ γ u hnd.1]; simp
        · dsimp only
          split_ifs
          · exact hun₁ γ u hu'
          · exact hun₀ γ u hu'
      · intro k hk γ₁ γ₂ hagree
        have hγv : γ₁ v = γ₂ v := hagree 0 (Nat.zero_lt_succ _) (Nat.zero_le k) rfl
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero, hγv]
          split_ifs
          · rw [hout₁ γ₁ v hnd.1, hout₁ γ₂ v hnd.1]
          · rw [hout₀ γ₁ v hnd.1, hout₀ γ₂ v hnd.1]
        | succ k =>
          simp only [List.getElem_cons_succ, hγv]
          split_ifs
          · exact hdep₁ k (Nat.lt_of_succ_lt_succ hk) γ₁ γ₂ fun j hj hjk hfl ↦
              hagree (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hjk) hfl
          · exact hdep₀ k (Nat.lt_of_succ_lt_succ hk) γ₁ γ₂ fun j hj hjk hfl ↦
              hagree (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hjk) hfl
      · intro γ; dsimp only; split_ifs <;> [exact hsat₁ γ; exact hsat₀ γ]
    · -- Existential `∃ v`: pick witnessing `b : Bool`
      simp only [PCNF.quantify_cons_true, QBF.eval_ex, Bool.or_eq_true] at htrue
      have ⟨b, hb⟩ : ∃ b : Bool,
          (PCNF.quantify qs (QBF.ofCNF φ)).eval (Function.update σ v b) = true :=
        htrue.elim (fun h ↦ ⟨false, h⟩) (fun h ↦ ⟨true, h⟩)
      obtain ⟨S, hout, hun, hdep, hsat⟩ := ih hnd.2 hb
      refine ⟨S, ?_, ?_, ?_, hsat⟩
      · intro γ x hx
        have hxv : x ≠ v := fun h ↦ hx (by simp [h])
        have hxqs : x ∉ qs.map Prod.fst := fun h ↦ hx (by simp [h])
        rw [hout γ x hxqs, Function.update_of_ne hxv]
      · intro γ u hu
        rcases List.mem_cons.1 hu with hEq | hu'
        · cases hEq
        · exact hun γ u hu'
      · intro k hk γ₁ γ₂ hagree
        cases k with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [hout γ₁ v hnd.1, hout γ₂ v hnd.1]
        | succ k =>
          exact hdep k (Nat.lt_of_succ_lt_succ hk) γ₁ γ₂ fun j hj hjk hfl ↦
            hagree (j + 1) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hjk) hfl

/-- Extending a family of Skolem assignments along a `ValidQExts` list while preserving prefix
dependencies. -/
private theorem ValidQExts.exists_skolem_ext {W : Type v} [DecidableEq W] {Φ : PCNF W}
    {ds : List (QExtDef W)} (hds : ValidQExts Φ ds)
    (S : (W → Bool) → (W → Bool))
    (hSdep : ∀ (v : W), v ∈ Φ.prefixVars → ∀ γ₁ γ₂ : W → Bool,
      (∀ u, Φ.isUniversal u → Φ.varIndex u ≤ Φ.varIndex v → γ₁ u = γ₂ u) →
      S γ₁ v = S γ₂ v) :
    ∃ Sext : (W → Bool) → (W ⊕ ℕ → Bool),
      (∀ γ x, Sext γ (Sum.inl x) = S γ x) ∧
      (∀ γ (d : QExtDef W), d ∈ ds → d.formula.eval (Sext γ) = true) ∧
      (∀ (d : QExtDef W), d ∈ ds → ∀ γ₁ γ₂ : W → Bool,
        (∀ u, Φ.isUniversal u → Φ.varIndex u < d.level → γ₁ u = γ₂ u) →
        Sext γ₁ (Sum.inr d.idx) = Sext γ₂ (Sum.inr d.idx)) := by
  induction hds with
  | nil =>
    exact ⟨fun γ ↦ Sum.elim (S γ) (fun _ ↦ false), fun _ _ ↦ rfl,
      fun _ _ h ↦ (by cases h), fun _ h ↦ (by cases h)⟩
  | @cons d ds hds _ hfresh hOrig hExt ih =>
    obtain ⟨S₁, hbase, hsat, hdep₁⟩ := ih
    let Sext : (W → Bool) → (W ⊕ ℕ → Bool) := fun γ ↦
      Function.update (S₁ γ) (Sum.inr d.idx) (Proposition.eval (S₁ γ) d.rhs)
    have hnotSelf : Sum.inr d.idx ∉ propVars d.rhs := fun hmem ↦ by
      obtain ⟨d', hd', heq, -⟩ := hExt d.idx hmem
      exact hfresh d' hd' heq.symm
    refine ⟨Sext, fun γ x ↦ by simp [Sext, hbase], fun γ d₀ hd₀ ↦ ?_, fun d₀ hd₀ γ₁ γ₂ hagree ↦ ?_⟩
    · rcases List.mem_cons.1 hd₀ with rfl | hmem
      · have hrhs : Proposition.eval (Sext γ) d₀.rhs = Proposition.eval (S₁ γ) d₀.rhs := by
          apply eval_congr_propVars
          intro w hw
          have hne : w ≠ Sum.inr d₀.idx := fun heq ↦ hnotSelf (heq ▸ hw)
          simp [Sext, hne]
        simp [QExtDef.formula, Sext, hrhs]
      · have hEq : Proposition.eval (Sext γ) d₀.formula = Proposition.eval (S₁ γ) d₀.formula := by
          apply eval_congr_propVars
          intro w hw
          cases w with
          | inl x => simp [Sext]
          | inr k =>
            have hne : k ≠ d.idx := by
              simp only [QExtDef.formula, propIff, propVars, Finset.mem_union,
                Finset.mem_singleton] at hw
              rcases hw with (h1 | h1) | (h1 | h1)
              · cases h1; exact (hfresh d₀ hmem).symm
              · obtain ⟨d', hd', rfl, -⟩ := (hds.closed d₀ hmem).2 k h1
                exact (hfresh d' hd').symm
              · obtain ⟨d', hd', rfl, -⟩ := (hds.closed d₀ hmem).2 k h1
                exact (hfresh d' hd').symm
              · cases h1; exact (hfresh d₀ hmem).symm
            simp [Sext, hne]
        rw [hEq]; exact hsat γ d₀ hmem
    · rcases List.mem_cons.1 hd₀ with rfl | hmem
      · simp only [Sext, Function.update_self]
        apply eval_congr_propVars
        intro w hw
        cases w with
        | inl v =>
          rw [hbase γ₁ v, hbase γ₂ v]
          obtain ⟨hvMem, hvLt⟩ := hOrig v hw
          exact hSdep v hvMem γ₁ γ₂ fun u hu hle ↦ hagree u hu (Nat.lt_of_le_of_lt hle hvLt)
        | inr k =>
          obtain ⟨d', hd', rfl, hle⟩ := hExt k hw
          exact hdep₁ d' hd' γ₁ γ₂ fun u hu hlt ↦ hagree u hu (Nat.lt_of_lt_of_le hlt hle)
      · have hne : (Sum.inr d₀.idx : W ⊕ ℕ) ≠ Sum.inr d.idx :=
          fun heq ↦ hfresh d₀ hmem (Sum.inr.inj heq).symm
        simp only [Sext, Function.update_of_ne hne]
        exact hdep₁ d₀ hmem γ₁ γ₂ hagree

/-- **Soundness of `eFrege+∀red`**: any well-formed QBF admitting an `EFregeAllRed` refutation
is false. -/
theorem sound {W : Type v} [DecidableEq W] {Φ : PCNF W} (hΦ : Φ.WellFormed) {s : ℕ}
    (h : RefutableInSize Φ s) : Φ.IsFalse := by
  obtain ⟨exts, L, hv, hp, hbot, -⟩ := h
  rw [PCNF.isFalse_iff_eval, Bool.eq_false_iff]
  intro htrue
  obtain ⟨S, -, hun, hdepS, hsat⟩ := exists_skolem_of_eval_quantify_true hΦ.nodup_prefix htrue
  have hSdep : ∀ v, v ∈ Φ.prefixVars → ∀ γ₁ γ₂ : W → Bool,
      (∀ u, Φ.isUniversal u → Φ.varIndex u ≤ Φ.varIndex v → γ₁ u = γ₂ u) →
      S γ₁ v = S γ₂ v := by
    intro v hvMem γ₁ γ₂ hagree
    have hk : Φ.varIndex v < Φ.prefixList.length := PCNF.varIndex_lt_length hvMem
    have hfst : (Φ.prefixList[Φ.varIndex v]'hk).1 = v := PCNF.getElem_varIndex_fst hvMem
    rw [← hfst]
    refine hdepS (Φ.varIndex v) hk γ₁ γ₂ fun j hj hjk hfl ↦ ?_
    have hu : Φ.isUniversal (Φ.prefixList[j]'hj).1 := by
      have hmem := List.getElem_mem hj
      rcases hpair : Φ.prefixList[j]'hj with ⟨u, pol⟩
      rw [hpair] at hfl hmem; simp only at hfl; subst hfl; exact hmem
    have hidx : Φ.varIndex (Φ.prefixList[j]'hj).1 = j := hΦ.varIndex_getElem hj
    exact hagree _ hu (hidx.symm ▸ hjk)
  obtain ⟨Sext, hbase, hsatExt, hdepExt⟩ := hv.exists_skolem_ext S hSdep
  have hEval : ∀ L', IsProof Φ exts L' →
      ∀ φ ∈ L', ∀ γ : W → Bool, Proposition.eval (Sext γ) φ = true := by
    intro L' hL'
    induction hL' with
    | nil => intro _ h; cases h
    | mat _ hc ih =>
      intro φ hφ γ
      rcases List.mem_cons.1 hφ with rfl | hmem
      · rw [eval_liftClauseFormula]
        have heq : (fun x ↦ Sext γ (Sum.inl x)) = S γ := funext (hbase γ)
        rw [heq]
        exact List.all_eq_true.1 (hsat γ) _ hc
      · exact ih φ hmem γ
    | ext _ hd ih =>
      intro φ hφ γ
      rcases List.mem_cons.1 hφ with rfl | hmem
      · exact hsatExt γ _ hd
      · exact ih φ hmem γ
    | ax _ hax ih =>
      intro φ hφ γ
      rcases List.mem_cons.1 hφ with rfl | hmem
      · exact hax.eval (Sext γ)
      · exact ih φ hmem γ
    | mp _ h1 h2 ih =>
      intro φ hφ γ
      rcases List.mem_cons.1 hφ with rfl | hmem
      · have e1 := ih _ h1 γ
        have e2 := ih _ h2 γ
        simpa [Proposition.eval_imp_bool, e1] using e2
      · exact ih φ hmem γ
    | @allRed L₀ ψ u b _ hψ hside ih =>
      intro φ hφ γ
      rcases List.mem_cons.1 hφ with rfl | hmem
      · rw [eval_substVar]
        have hval : Proposition.eval (Sext γ) (if b then (⊤ : Formula (W ⊕ ℕ)) else ⊥) = b := by
          cases b <;> rfl
        rw [hval]
        let γ' : W → Bool := Function.update γ u b
        have hEq : Proposition.eval (Function.update (Sext γ) (Sum.inl u) b) ψ =
            Proposition.eval (Sext γ') ψ := by
          apply eval_congr_propVars
          intro w hw
          cases w with
          | inl v =>
            by_cases hvu : v = u
            · subst hvu; simp [γ', hbase, hun _ _ hside.1]
            · have hne : (Sum.inl v : W ⊕ ℕ) ≠ Sum.inl u := fun h ↦ hvu (Sum.inl.inj h)
              simp only [Function.update_of_ne hne, hbase]
              obtain ⟨hvMem, hvLe⟩ := hside.2.1 v hw
              have hvLt : Φ.varIndex v < Φ.varIndex u := by
                have hneIdx : Φ.varIndex v ≠ Φ.varIndex u := fun heq ↦ by
                  have h1 := PCNF.getElem_varIndex_fst hvMem
                  have h2 := PCNF.getElem_varIndex_fst
                    (PCNF.mem_prefixVars_iff.2 (Or.inr hside.1))
                  exact hvu (by rw [← h1, ← h2]; simp [heq])
                omega
              exact hSdep v hvMem γ γ' fun u' _ hle ↦ by
                have hu'ne : u' ≠ u := fun heq ↦ by rw [heq] at hle; omega
                simp [γ', hu'ne]
          | inr k =>
            have hne : (Sum.inr k : W ⊕ ℕ) ≠ Sum.inl u := Sum.inr_ne_inl
            simp only [Function.update_of_ne hne]
            obtain ⟨d, hd, rfl, hle⟩ := hside.2.2 k hw
            exact hdepExt d hd γ γ' fun u' _ hlt ↦ by
              have hu'ne : u' ≠ u := fun heq ↦ by rw [heq] at hlt; omega
              simp [γ', hu'ne]
        rw [hEq]
        exact ih ψ hψ γ'
      · exact ih φ hmem γ
  have := hEval L hp ⊥ hbot (fun _ ↦ false)
  simp at this

end EFregeAllRed

/-- Propositional completeness of `Cslib.Logic.PL.Frege`: every tautology over any atom type
is derivable in `Frege` (from no hypotheses). -/
theorem frege_complete_tautology {W : Type*} (φ : Formula W)
    (htaut : ∀ σ : W → Bool, φ.eval σ = true) :
    ∃ n : ℕ, DerivableInSize ([] : List (Formula W)) φ n := by
  classical
  have hGround : ∀ ψ : Formula W, propVars ψ = ∅ →
      (ψ.eval (fun _ ↦ false) = true → ∃ n, DerivableInSize [] ψ n) ∧
      (ψ.eval (fun _ ↦ false) = false → ∃ n, DerivableInSize [] (Proposition.neg ψ) n) := by
    intro ψ
    induction ψ with
    | atom x => intro h; simp [propVars] at h
    | falsum => intro _; exact ⟨fun h ↦ (by cases h), fun _ ↦ ⟨5, DerivableInSize.id ⊥⟩⟩
    | and a b iha ihb =>
      intro h
      simp only [propVars, Finset.union_eq_empty] at h
      obtain ⟨haT, haF⟩ := iha h.1
      obtain ⟨hbT, hbF⟩ := ihb h.2
      constructor
      · intro hev
        simp only [Proposition.eval_and_bool, Bool.and_eq_true] at hev
        obtain ⟨na, hda⟩ := haT hev.1
        obtain ⟨nb, hdb⟩ := hbT hev.2
        exact ⟨_, derivAndI hda hdb⟩
      · intro hev
        simp only [Proposition.eval_and_bool, Bool.and_eq_false_iff] at hev
        rcases hev with ha | hb
        · obtain ⟨na, hda⟩ := haF ha
          have hhyp : DerivableInSize ([] ++ [.and a b]) (.and a b) 1 := .hyp (by simp)
          have h1 : DerivableInSize ([] ++ [.and a b]) ⊥ _ :=
            (derivMonoHyp hda (List.nil_subset _)).mp (derivAndEL hhyp)
          exact ⟨_, derivDeduct h1⟩
        · obtain ⟨nb, hdb⟩ := hbF hb
          have hhyp : DerivableInSize ([] ++ [.and a b]) (.and a b) 1 := .hyp (by simp)
          have h1 : DerivableInSize ([] ++ [.and a b]) ⊥ _ :=
            (derivMonoHyp hdb (List.nil_subset _)).mp (derivAndER hhyp)
          exact ⟨_, derivDeduct h1⟩
    | or a b iha ihb =>
      intro h
      simp only [propVars, Finset.union_eq_empty] at h
      obtain ⟨haT, haF⟩ := iha h.1
      obtain ⟨hbT, hbF⟩ := ihb h.2
      constructor
      · intro hev
        simp only [Proposition.eval_or_bool, Bool.or_eq_true] at hev
        rcases hev with ha | hb
        · obtain ⟨na, hda⟩ := haT ha; exact ⟨_, derivOrIL b hda⟩
        · obtain ⟨nb, hdb⟩ := hbT hb; exact ⟨_, derivOrIR a hdb⟩
      · intro hev
        simp only [Proposition.eval_or_bool, Bool.or_eq_false_iff] at hev
        obtain ⟨na, hda⟩ := haF hev.1
        obtain ⟨nb, hdb⟩ := hbF hev.2
        have h1 : DerivableInSize (([] ++ [.or a b]) ++ [a]) ⊥ _ :=
          (derivMonoHyp hda (List.nil_subset _)).mp (.hyp (by simp))
        have h2 : DerivableInSize (([] ++ [.or a b]) ++ [b]) ⊥ _ :=
          (derivMonoHyp hdb (List.nil_subset _)).mp (.hyp (by simp))
        have hhyp : DerivableInSize ([] ++ [.or a b]) (.or a b) 1 := .hyp (by simp)
        exact ⟨_, derivDeduct (derivOrE hhyp h1 h2)⟩
    | imp a b iha ihb =>
      intro h
      simp only [propVars, Finset.union_eq_empty] at h
      obtain ⟨haT, haF⟩ := iha h.1
      obtain ⟨hbT, hbF⟩ := ihb h.2
      constructor
      · intro hev
        simp only [Proposition.eval_imp_bool, Bool.or_eq_true, Bool.not_eq_true'] at hev
        rcases hev with ha | hb
        · obtain ⟨na, hda⟩ := haF ha
          have h1 : DerivableInSize ([] ++ [a]) b _ :=
            derivExFalso b ((derivMonoHyp hda (List.nil_subset _)).mp (.hyp (by simp)))
          exact ⟨_, derivDeduct h1⟩
        · obtain ⟨nb, hdb⟩ := hbT hb
          exact ⟨_, hdb.lift a⟩
      · intro hev
        simp only [Proposition.eval_imp_bool, Bool.or_eq_false_iff, Bool.not_eq_false'] at hev
        obtain ⟨na, hda⟩ := haT hev.1
        obtain ⟨nb, hdb⟩ := hbF hev.2
        have hstep : DerivableInSize ([] ++ [.imp a b]) ⊥ _ :=
          (derivMonoHyp hdb (List.nil_subset _)).mp
            ((DerivableInSize.hyp (by simp)).mp (derivMonoHyp hda (List.nil_subset _)))
        exact ⟨_, derivDeduct hstep⟩
  have hSubstEquiv : ∀ (x : W) (b : Bool) (ψ : Formula W) (Γ : List (Formula W)),
      ((if b then .atom x else Proposition.neg (.atom x)) ∈ Γ) →
      ∃ n, DerivableInSize Γ (propIff ψ (substVar x (if b then ⊤ else ⊥) ψ)) n := by
    intro x b ψ
    induction ψ with
    | atom y =>
      intro Γ hmem
      by_cases hyx : y = x
      · subst hyx
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, substVar, subst_atom] at hmem ⊢
          exact ⟨_, derivIffI
            ((DerivableInSize.hyp (List.mem_append_left _ hmem)).mp (.hyp (by simp)))
            ((derivEfq _ _).mp (.hyp (by simp)))⟩
        · simp only [↓reduceIte, substVar, subst_atom] at hmem ⊢
          exact ⟨_, derivIffI (derivTop _) (.hyp (List.mem_append_left _ hmem))⟩
      · simp only [substVar, subst_atom, hyx, ↓reduceIte]
        exact ⟨_, derivIffI (.hyp (by simp)) (.hyp (by simp))⟩
    | falsum =>
      intro Γ _; simp only [substVar, subst_falsum]
      exact ⟨_, derivIffI (.hyp (by simp)) (.hyp (by simp))⟩
    | and a c iha ihc =>
      intro Γ hmem
      obtain ⟨na, ha⟩ := iha Γ hmem
      obtain ⟨nc, hc⟩ := ihc Γ hmem
      simp only [substVar, subst_and]
      have hhyp1 : DerivableInSize (Γ ++ [.and a c]) (.and a c) 1 := .hyp (by simp)
      have hhyp2 : DerivableInSize
          (Γ ++ [.and (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)])
          (.and (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)) 1 :=
        .hyp (by simp)
      have h1 := derivAndI
        (derivIffMP (derivMonoHyp ha (List.subset_append_left _ _)) (derivAndEL hhyp1))
        (derivIffMP (derivMonoHyp hc (List.subset_append_left _ _)) (derivAndER hhyp1))
      have h2 := derivAndI
        (derivIffMPR (derivMonoHyp ha (List.subset_append_left _ _)) (derivAndEL hhyp2))
        (derivIffMPR (derivMonoHyp hc (List.subset_append_left _ _)) (derivAndER hhyp2))
      exact ⟨_, derivIffI h1 h2⟩
    | or a c iha ihc =>
      intro Γ hmem
      obtain ⟨na, ha⟩ := iha Γ hmem
      obtain ⟨nc, hc⟩ := ihc Γ hmem
      simp only [substVar, subst_or]
      have hsub2 : ∀ {L₁ L₂ L₃ : List (Formula W)}, L₁ ⊆ (L₁ ++ L₂) ++ L₃ :=
        fun {_ _ _} ↦ List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
      have hhyp1 : DerivableInSize (Γ ++ [.or a c]) (.or a c) 1 := .hyp (by simp)
      have hhyp2 : DerivableInSize
          (Γ ++ [.or (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)])
          (.or (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)) 1 :=
        .hyp (by simp)
      have h1 := derivOrE hhyp1
        (derivOrIL (substVar x (if b then ⊤ else ⊥) c)
          (derivIffMP (derivMonoHyp ha hsub2) (.hyp (by simp))))
        (derivOrIR (substVar x (if b then ⊤ else ⊥) a)
          (derivIffMP (derivMonoHyp hc hsub2) (.hyp (by simp))))
      have h2 := derivOrE hhyp2
        (derivOrIL c (derivIffMPR (derivMonoHyp ha hsub2) (.hyp (by simp))))
        (derivOrIR a (derivIffMPR (derivMonoHyp hc hsub2) (.hyp (by simp))))
      exact ⟨_, derivIffI h1 h2⟩
    | imp a c iha ihc =>
      intro Γ hmem
      obtain ⟨na, ha⟩ := iha Γ hmem
      obtain ⟨nc, hc⟩ := ihc Γ hmem
      simp only [substVar, subst_imp]
      have hsub2 : ∀ {L₁ L₂ L₃ : List (Formula W)}, L₁ ⊆ (L₁ ++ L₂) ++ L₃ :=
        fun {_ _ _} ↦ List.Subset.trans (List.subset_append_left _ _) (List.subset_append_left _ _)
      have h1 : ∃ n, DerivableInSize (Γ ++ [.imp a c])
          (.imp (substVar x (if b then ⊤ else ⊥) a) (substVar x (if b then ⊤ else ⊥) c)) n := by
        have hsub := derivIffMP (derivMonoHyp hc hsub2)
          ((DerivableInSize.hyp (by simp) :
              DerivableInSize ((Γ ++ [.imp a c]) ++ [substVar x (if b then ⊤ else ⊥) a])
                (.imp a c) 1).mp
            (derivIffMPR (derivMonoHyp ha hsub2) (.hyp (by simp))))
        exact ⟨_, derivDeduct hsub⟩
      have h2 : ∃ n, DerivableInSize (Γ ++ [.imp (substVar x (if b then ⊤ else ⊥) a)
          (substVar x (if b then ⊤ else ⊥) c)]) (.imp a c) n := by
        have hsub := derivIffMPR (derivMonoHyp hc hsub2)
          ((DerivableInSize.hyp (by simp) :
              DerivableInSize ((Γ ++ [.imp (substVar x (if b then ⊤ else ⊥) a)
                (substVar x (if b then ⊤ else ⊥) c)]) ++ [a])
                (.imp (substVar x (if b then ⊤ else ⊥) a)
                  (substVar x (if b then ⊤ else ⊥) c)) 1).mp
            (derivIffMP (derivMonoHyp ha hsub2) (.hyp (by simp))))
        exact ⟨_, derivDeduct hsub⟩
      obtain ⟨_, h1'⟩ := h1
      obtain ⟨_, h2'⟩ := h2
      exact ⟨_, derivIffI h1' h2'⟩
  suffices ∀ m (φ : Formula W), (propVars φ).card ≤ m →
      (∀ σ : W → Bool, φ.eval σ = true) → ∃ n, DerivableInSize [] φ n from
    this (propVars φ).card φ le_rfl htaut
  intro m
  induction m with
  | zero =>
    intro φ hcard ht
    have hemp : propVars φ = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    exact (hGround φ hemp).1 (ht _)
  | succ m ih =>
    intro φ hcard ht
    by_cases hemp : propVars φ = ∅
    · exact (hGround φ hemp).1 (ht _)
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have hcardT : (propVars (substVar x ⊤ φ)).card ≤ m := by
        have hsub := propVars_substVar_subset x (ψ := ⊤) (by simp [propVars]) φ
        have hle := Finset.card_le_card hsub
        have he := Finset.card_erase_of_mem hx
        omega
      have hcardF : (propVars (substVar x ⊥ φ)).card ≤ m := by
        have hsub := propVars_substVar_subset x (ψ := ⊥) (by simp [propVars]) φ
        have hle := Finset.card_le_card hsub
        have he := Finset.card_erase_of_mem hx
        omega
      obtain ⟨nT, hT⟩ := ih (substVar x ⊤ φ) hcardT fun σ ↦ by
        rw [eval_substVar]; exact ht _
      obtain ⟨nF, hF⟩ := ih (substVar x ⊥ φ) hcardF fun σ ↦ by
        rw [eval_substVar]; exact ht _
      obtain ⟨neT, heT⟩ := hSubstEquiv x true φ ([.atom x]) (by simp)
      obtain ⟨neF, heF⟩ := hSubstEquiv x false φ ([Proposition.neg (.atom x)]) (by simp)
      have hPos : DerivableInSize ([] ++ [.atom x]) φ _ :=
        derivIffMPR heT (derivMonoHyp hT (List.nil_subset _))
      have hNeg : DerivableInSize ([] ++ [Proposition.neg (.atom x)]) φ _ :=
        derivIffMPR heF (derivMonoHyp hF (List.nil_subset _))
      exact ⟨_, derivCaseSplit hPos hNeg⟩

end Papers.arxiv_2112_11044
