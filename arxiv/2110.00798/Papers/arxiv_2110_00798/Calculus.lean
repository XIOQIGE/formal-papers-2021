module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "A Framework for
   Intuitionistic Grammar Logics", arXiv:2110.00798, https://arxiv.org/abs/2110.00798
   (2021). Original paper copyright (c) 2021 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Papers.arxiv_2110_00798.Defs

import Mathlib.Data.Finset.Basic
import Mathlib.Order.Zorn

/-!
# Hilbert Calculus, Derivability, Consistency, and Lindenbaum Saturation

Section 2–3 proof-theoretic foundations for Tim S. Lyon, *A Framework for Intuitionistic
Grammar Logics* (`arXiv:2110.00798`, `body-1.tex` and
`body-2.tex`):

- Hilbert calculus $\mathsf{HIK_m}(\Sigma, \mathcal{A})$ (`GrammarFormula.Theorem`), combining
  intuitionistic propositional logic (`A0`), multi-modal axioms `A1`–`A9`, necessitation `nec`,
  modus ponens `mp`, and extension schemas $\mathcal{A}$ (`axExt`), with base logic
  $\mathsf{HIK_m}(\Sigma) = \mathsf{HIK_m}(\Sigma, \emptyset)$ (`GrammarFormula.Theorem.of_empty`).
- Embedding of intuitionistic propositional logic (`IntProvable.toGrammarTheorem`,
  `GrammarFormula.Theorem.of_intProvable`), direct propositional helpers, uniform substitution
  and extension monotonicity (`Theorem.bind`, `Theorem.map`, `Theorem.mono`), finite
  conjunction/disjunction Hilbert equivalences (`conjList_imp_of_mem`, `imp_conjList_of_forall`,
  `disjList_imp_of_forall`, `imp_disjList_of_mem`, `conjFinset_imp_of_mem`,
  `imp_conjFinset_of_forall`, `disjFinset_imp_of_forall`, `imp_disjFinset_of_mem`,
  `conjList_append`, `disjList_append`), and derived modal laws (`box_imp_box`, `dia_imp_dia`,
  `box_conjList`, `dia_disjList`, `box_disjList_of_disjList_box`, `box_top`).
- Syntactic derivability $\Gamma \vdash_{\mathcal{A}}^\Sigma A$ (`GrammarFormula.Derives`)
  and the local deduction theorem (`GrammarFormula.derives_insert_iff`).
- Consistent pairs (`GrammarFormula.ConsistentPair`), saturated pairs
  (`GrammarFormula.SaturatedPair`), and Lindenbaum's saturation extension lemma
  (`GrammarFormula.ConsistentPair.exists_saturatedPair_superset`) proved via Zorn's lemma
  (`zorn_le_nonempty₀`) without countability assumptions.

## Main declarations

- `GrammarFormula.Theorem`, `IntProvable.toGrammarTheorem`, `GrammarFormula.Theorem.of_intProvable`,
  `GrammarFormula.Theorem.mono`, `GrammarFormula.Theorem.bind`, `GrammarFormula.Theorem.map`,
  `GrammarFormula.Theorem.of_empty`.
- `GrammarFormula.Derives`, `GrammarFormula.derives_iff_exists_finset`,
  `GrammarFormula.derives_of_theorem`, `GrammarFormula.derives_hyp`,
  `GrammarFormula.derives_mono`, `GrammarFormula.derives_mono_ext`,
  `GrammarFormula.derives_of_empty`, `GrammarFormula.derives_mp`, `GrammarFormula.derives_cut`,
  `GrammarFormula.derives_insert_iff`.
- `GrammarFormula.ConsistentPair`, `GrammarFormula.consistentPair_iff_forall_list`,
  `GrammarFormula.ConsistentPair.mono`, `GrammarFormula.ConsistentPair.not_derives_iff`,
  `GrammarFormula.ConsistentPair.insert_left_or_insert_right`.
- `GrammarFormula.SaturatedPair`, `GrammarFormula.SaturatedPair.consistent`,
  `GrammarFormula.SaturatedPair.deduct_closed`, `GrammarFormula.SaturatedPair.disj_property`,
  `GrammarFormula.SaturatedPair.disjoint`, `GrammarFormula.SaturatedPair.union_univ`,
  `GrammarFormula.SaturatedPair.and_mem_iff`, `GrammarFormula.SaturatedPair.not_bot_mem`,
  `GrammarFormula.SaturatedPair.theorem_mem`.
- `GrammarFormula.ConsistentPair.exists_saturatedPair_superset`.

## Source correspondence

- `body-1.tex` (Definition `Axiomatization`, lines 95–126):
  `GrammarFormula.Theorem`, `IntProvable.toGrammarTheorem`, `GrammarFormula.Theorem.bind`.
- `body-1.tex` (Definition `Terminology for Extensions`,
  lines 164–168; Remark 1, line 170): `GrammarFormula.Derives`, `GrammarFormula.Theorem.of_empty`,
  `GrammarFormula.derives_of_empty`.
- `body-2.tex` (`\label{def:consistent}`, lines 20–22):
  `GrammarFormula.ConsistentPair`.
- `body-2.tex` (`\label{def:saturated}`, lines 26–40):
  `GrammarFormula.SaturatedPair`.
- `body-2.tex` (`\label{lem:lindenbaum}`, lines 44–53):
  `GrammarFormula.ConsistentPair.exists_saturatedPair_superset`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2110_00798

namespace GrammarFormula

/-! ### Hilbert Calculus -/

/-- Hilbert calculus $\mathsf{HIK_m}(\Sigma, \mathcal{A})$ for intuitionistic grammar logic
over character alphabet `α` with involutive converse, atom type `P`, and extension schema set
`𝒜 : Set (GrammarAxiom α)`. -/
inductive Theorem {α : Type u} [Converse α] {P : Type v} (𝒜 : Set (GrammarAxiom α)) :
    GrammarFormula α P → Prop where
  /-- Modus ponens: from `φ ⊃ ψ` and `φ`, derive `ψ`. -/
  | mp {φ ψ : GrammarFormula α P} : Theorem 𝒜 (φ.imp ψ) → Theorem 𝒜 φ → Theorem 𝒜 ψ
  /-- Necessitation rule `(nec)`: from `φ`, derive `[x]φ`. -/
  | nec (x : α) {φ : GrammarFormula α P} : Theorem 𝒜 φ → Theorem 𝒜 (.box x φ)
  /-- Intuitionistic implication axiom `(I1)`: `φ ⊃ (ψ ⊃ φ)`. -/
  | axI1 (φ ψ : GrammarFormula α P) : Theorem 𝒜 (φ.imp (ψ.imp φ))
  /-- Intuitionistic distribution axiom `(I2)`: `(φ ⊃ (ψ ⊃ χ)) ⊃ ((φ ⊃ ψ) ⊃ (φ ⊃ χ))`. -/
  | axI2 (φ ψ χ : GrammarFormula α P) :
      Theorem 𝒜 ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Conjunction left elimination `(C1)`: `(φ ∧ ψ) ⊃ φ`. -/
  | axC1 (φ ψ : GrammarFormula α P) : Theorem 𝒜 ((φ.and ψ).imp φ)
  /-- Conjunction right elimination `(C2)`: `(φ ∧ ψ) ⊃ ψ`. -/
  | axC2 (φ ψ : GrammarFormula α P) : Theorem 𝒜 ((φ.and ψ).imp ψ)
  /-- Conjunction introduction `(C3)`: `φ ⊃ (ψ ⊃ (φ ∧ ψ))`. -/
  | axC3 (φ ψ : GrammarFormula α P) : Theorem 𝒜 (φ.imp (ψ.imp (φ.and ψ)))
  /-- Disjunction left introduction `(D1)`: `φ ⊃ (φ ∨ ψ)`. -/
  | axD1 (φ ψ : GrammarFormula α P) : Theorem 𝒜 (φ.imp (φ.or ψ))
  /-- Disjunction right introduction `(D2)`: `ψ ⊃ (φ ∨ ψ)`. -/
  | axD2 (φ ψ : GrammarFormula α P) : Theorem 𝒜 (ψ.imp (φ.or ψ))
  /-- Disjunction elimination `(D3)`: `(φ ⊃ χ) ⊃ ((ψ ⊃ χ) ⊃ ((φ ∨ ψ) ⊃ χ))`. -/
  | axD3 (φ ψ χ : GrammarFormula α P) :
      Theorem 𝒜 ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Ex falso quodlibet `(EFQ)`: `⊥ ⊃ φ`. -/
  | axEFQ (φ : GrammarFormula α P) : Theorem 𝒜 (bot.imp φ)
  /-- Modal normality axiom `(A1)`: `[x](φ ⊃ ψ) ⊃ ([x]φ ⊃ [x]ψ)`. -/
  | axA1 (x : α) (φ ψ : GrammarFormula α P) :
      Theorem 𝒜 ((box x (φ.imp ψ)).imp ((box x φ).imp (box x ψ)))
  /-- Box-conjunction distribution axiom `(A2)`: `[x](φ ∧ ψ) ⊃⊂ ([x]φ ∧ [x]ψ)`. -/
  | axA2 (x : α) (φ ψ : GrammarFormula α P) :
      Theorem 𝒜 ((box x (φ.and ψ)).biimp ((box x φ).and (box x ψ)))
  /-- Diamond-disjunction distribution axiom `(A3)`: `⟨x⟩(φ ∨ ψ) ⊃⊂ (⟨x⟩φ ∨ ⟨x⟩ψ)`. -/
  | axA3 (x : α) (φ ψ : GrammarFormula α P) :
      Theorem 𝒜 ((dia x (φ.or ψ)).biimp ((dia x φ).or (dia x ψ)))
  /-- Box-to-diamond monotonicity axiom `(A4)`: `[x](φ ⊃ ψ) ⊃ (⟨x⟩φ ⊃ ⟨x⟩ψ)`. -/
  | axA4 (x : α) (φ ψ : GrammarFormula α P) :
      Theorem 𝒜 ((box x (φ.imp ψ)).imp ((dia x φ).imp (dia x ψ)))
  /-- Box-diamond interaction axiom `(A5)`: `([x]φ ∧ ⟨x⟩ψ) ⊃ ⟨x⟩(φ ∧ ψ)`. -/
  | axA5 (x : α) (φ ψ : GrammarFormula α P) :
      Theorem 𝒜 (((box x φ).and (dia x ψ)).imp (dia x (φ.and ψ)))
  /-- Diamond-falsum axiom `(A6)`: `~⟨x⟩⊥`. -/
  | axA6 (x : α) : Theorem 𝒜 ((dia x bot).neg)
  /-- Converse Galois connection axiom `(A7)`: `(φ ⊃ [x]⟨x̄⟩φ) ∧ (⟨x⟩[x̄]φ ⊃ φ)`. -/
  | axA7 (x : α) (φ : GrammarFormula α P) :
      Theorem 𝒜 ((φ.imp (box x (dia (Converse.conv x) φ))).and
        ((dia x (box (Converse.conv x) φ)).imp φ))
  /-- Diamond-to-box implication axiom `(A8)`: `(⟨x⟩φ ⊃ [x]ψ) ⊃ [x](φ ⊃ ψ)`. -/
  | axA8 (x : α) (φ ψ : GrammarFormula α P) :
      Theorem 𝒜 (((dia x φ).imp (box x ψ)).imp (box x (φ.imp ψ)))
  /-- Diamond-implication distribution axiom `(A9)`: `⟨x⟩(φ ⊃ ψ) ⊃ ([x]φ ⊃ ⟨x⟩ψ)`. -/
  | axA9 (x : α) (φ ψ : GrammarFormula α P) :
      Theorem 𝒜 ((dia x (φ.imp ψ)).imp ((box x φ).imp (dia x ψ)))
  /-- Extension axiom rule: any schema `ax ∈ 𝒜` instantiated at any formula `φ`. -/
  | axExt {ax : GrammarAxiom α} (hax : ax ∈ 𝒜) (φ : GrammarFormula α P) :
      Theorem 𝒜 (ax.formula φ)

end GrammarFormula

/-! ### Embedding Intuitionistic Propositional Logic -/

/-- Every theorem of intuitionistic propositional logic (`IntProvable ∅ θ`) lifts to a theorem
of `GrammarFormula.Theorem 𝒜` under any atom interpretation `σ : Q → GrammarFormula α P`. -/
theorem IntProvable.toGrammarTheorem {α : Type u} [Converse α] {P : Type v} {Q : Type w}
    {𝒜 : Set (GrammarAxiom α)} (σ : Q → GrammarFormula α P) {θ : IntFormula Q}
    (h : IntProvable ∅ θ) : GrammarFormula.Theorem 𝒜 (GrammarFormula.liftInt σ θ) := by
  induction h with
  | hyp hmem => exact False.elim hmem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 _ _ => exact .axI1 _ _
  | axI2 _ _ _ => exact .axI2 _ _ _
  | axC1 _ _ => exact .axC1 _ _
  | axC2 _ _ => exact .axC2 _ _
  | axC3 _ _ => exact .axC3 _ _
  | axD1 _ _ => exact .axD1 _ _
  | axD2 _ _ => exact .axD2 _ _
  | axD3 _ _ _ => exact .axD3 _ _ _
  | axEFQ _ => exact .axEFQ _

namespace GrammarFormula

namespace Theorem

section Basic
variable {α : Type u} [Converse α] {P : Type v} {𝒜 ℬ : Set (GrammarAxiom α)}
variable {φ ψ χ : GrammarFormula α P}

/-- Lifting of intuitionistic propositional theorems into `GrammarFormula.Theorem`. -/
theorem of_intProvable {Q : Type w} (σ : Q → GrammarFormula α P) {θ : IntFormula Q}
    (h : IntProvable ∅ θ) : Theorem 𝒜 (liftInt σ θ) :=
  IntProvable.toGrammarTheorem σ h

/-- Monotonicity of `Theorem` under extension axiom inclusion `𝒜 ⊆ ℬ`. -/
theorem mono (hsub : 𝒜 ⊆ ℬ) (h : Theorem 𝒜 φ) : Theorem ℬ φ := by
  induction h with
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec x _ ih => exact .nec x ih
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a
  | axA1 x a b => exact .axA1 x a b
  | axA2 x a b => exact .axA2 x a b
  | axA3 x a b => exact .axA3 x a b
  | axA4 x a b => exact .axA4 x a b
  | axA5 x a b => exact .axA5 x a b
  | axA6 x => exact .axA6 x
  | axA7 x a => exact .axA7 x a
  | axA8 x a b => exact .axA8 x a b
  | axA9 x a b => exact .axA9 x a b
  | axExt hax a => exact .axExt (hsub hax) a

/-- The base logic `Theorem ∅` embeds into every extension `Theorem 𝒜`. -/
theorem of_empty (h : Theorem (∅ : Set (GrammarAxiom α)) φ) : Theorem 𝒜 φ :=
  h.mono (Set.empty_subset 𝒜)

/-- Closure of `Theorem 𝒜` under uniform substitution `σ : P → GrammarFormula α Q`. -/
theorem bind {Q : Type w} (σ : P → GrammarFormula α Q) (h : Theorem 𝒜 φ) :
    Theorem 𝒜 (φ.bind σ) := by
  induction h with
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec x _ ih => exact .nec x ih
  | axI1 a b => exact .axI1 (a.bind σ) (b.bind σ)
  | axI2 a b c => exact .axI2 (a.bind σ) (b.bind σ) (c.bind σ)
  | axC1 a b => exact .axC1 (a.bind σ) (b.bind σ)
  | axC2 a b => exact .axC2 (a.bind σ) (b.bind σ)
  | axC3 a b => exact .axC3 (a.bind σ) (b.bind σ)
  | axD1 a b => exact .axD1 (a.bind σ) (b.bind σ)
  | axD2 a b => exact .axD2 (a.bind σ) (b.bind σ)
  | axD3 a b c => exact .axD3 (a.bind σ) (b.bind σ) (c.bind σ)
  | axEFQ a => exact .axEFQ (a.bind σ)
  | axA1 x a b => exact .axA1 x (a.bind σ) (b.bind σ)
  | axA2 x a b => exact .axA2 x (a.bind σ) (b.bind σ)
  | axA3 x a b => exact .axA3 x (a.bind σ) (b.bind σ)
  | axA4 x a b => exact .axA4 x (a.bind σ) (b.bind σ)
  | axA5 x a b => exact .axA5 x (a.bind σ) (b.bind σ)
  | axA6 x => exact .axA6 x
  | axA7 x a => exact .axA7 x (a.bind σ)
  | axA8 x a b => exact .axA8 x (a.bind σ) (b.bind σ)
  | axA9 x a b => exact .axA9 x (a.bind σ) (b.bind σ)
  | axExt hax a =>
      rw [GrammarAxiom.bind_formula]
      exact .axExt hax (a.bind σ)

/-- Closure of `Theorem 𝒜` under propositional atom renaming `f : P → Q`. -/
theorem map {Q : Type w} (f : P → Q) (h : Theorem 𝒜 φ) : Theorem 𝒜 (φ.map f) := by
  rw [map_eq_bind]
  exact h.bind (var ∘ f)

/-! ### Direct Intuitionistic Propositional Helpers -/

/-- Reflexivity of implication `⊢ φ ⊃ φ`. -/
theorem imp_refl (φ : GrammarFormula α P) : Theorem 𝒜 (φ.imp φ) :=
  .mp (.mp (.axI2 φ (φ.imp φ) φ) (.axI1 φ (φ.imp φ))) (.axI1 φ φ)

/-- Transitivity of provable implication. -/
theorem imp_trans (h₁ : Theorem 𝒜 (φ.imp ψ)) (h₂ : Theorem 𝒜 (ψ.imp χ)) :
    Theorem 𝒜 (φ.imp χ) :=
  .mp (.mp (.axI2 φ ψ χ) (.mp (.axI1 (ψ.imp χ) φ) h₂)) h₁

/-- Verum is a theorem: `⊢ ⊤`. -/
theorem top : Theorem 𝒜 (top : GrammarFormula α P) :=
  imp_refl bot

/-- Conjunction introduction in `Theorem 𝒜`. -/
theorem and_intro (h₁ : Theorem 𝒜 φ) (h₂ : Theorem 𝒜 ψ) : Theorem 𝒜 (φ.and ψ) :=
  .mp (.mp (.axC3 φ ψ) h₁) h₂

/-- Conjunction left elimination in `Theorem 𝒜`. -/
theorem and_elim_left (h : Theorem 𝒜 (φ.and ψ)) : Theorem 𝒜 φ :=
  .mp (.axC1 φ ψ) h

/-- Conjunction right elimination in `Theorem 𝒜`. -/
theorem and_elim_right (h : Theorem 𝒜 (φ.and ψ)) : Theorem 𝒜 ψ :=
  .mp (.axC2 φ ψ) h

/-- Disjunction left introduction in `Theorem 𝒜`. -/
theorem or_intro_left (h : Theorem 𝒜 φ) : Theorem 𝒜 (φ.or ψ) :=
  .mp (.axD1 φ ψ) h

/-- Disjunction right introduction in `Theorem 𝒜`. -/
theorem or_intro_right (h : Theorem 𝒜 ψ) : Theorem 𝒜 (φ.or ψ) :=
  .mp (.axD2 φ ψ) h

/-- Disjunction elimination in `Theorem 𝒜`. -/
theorem or_elim (h₁ : Theorem 𝒜 (φ.imp χ)) (h₂ : Theorem 𝒜 (ψ.imp χ))
    (h₃ : Theorem 𝒜 (φ.or ψ)) : Theorem 𝒜 χ :=
  .mp (.mp (.mp (.axD3 φ ψ χ) h₁) h₂) h₃

/-- Greatest-lower-bound universal property of conjunction in `Theorem 𝒜`. -/
theorem imp_and_iff :
    Theorem 𝒜 (χ.imp (φ.and ψ)) ↔ Theorem 𝒜 (χ.imp φ) ∧ Theorem 𝒜 (χ.imp ψ) :=
  ⟨fun h ↦ ⟨imp_trans h (.axC1 φ ψ), imp_trans h (.axC2 φ ψ)⟩,
    fun ⟨h₁, h₂⟩ ↦ .mp (.mp (.axI2 χ ψ (φ.and ψ)) (imp_trans h₁ (.axC3 φ ψ))) h₂⟩

/-- Least-upper-bound universal property of disjunction in `Theorem 𝒜`. -/
theorem or_imp_iff :
    Theorem 𝒜 ((φ.or ψ).imp χ) ↔ Theorem 𝒜 (φ.imp χ) ∧ Theorem 𝒜 (ψ.imp χ) :=
  ⟨fun h ↦ ⟨imp_trans (.axD1 φ ψ) h, imp_trans (.axD2 φ ψ) h⟩,
    fun ⟨h₁, h₂⟩ ↦ .mp (.mp (.axD3 φ ψ χ) h₁) h₂⟩

/-- Residuation adjunction `(χ ∧ φ) ⊃ ψ ↔ χ ⊃ (φ ⊃ ψ)` in `Theorem 𝒜`. -/
theorem and_imp_iff : Theorem 𝒜 ((χ.and φ).imp ψ) ↔ Theorem 𝒜 (χ.imp (φ.imp ψ)) := by
  let σ : Fin 3 → GrammarFormula α P
    | 0 => χ
    | 1 => φ
    | 2 => ψ
  let a : IntFormula (Fin 3) := .var 0
  let b : IntFormula (Fin 3) := .var 1
  let c : IntFormula (Fin 3) := .var 2
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hint : IntProvable ∅ (((a.and b).imp c).imp (a.imp (b.imp c))) :=
      IntProvable.insert_iff.mp (IntProvable.and_imp_iff.mp (.hyp (Set.mem_insert _ ∅)))
    exact .mp (of_intProvable σ hint) h
  · have hint : IntProvable ∅ ((a.imp (b.imp c)).imp ((a.and b).imp c)) :=
      IntProvable.insert_iff.mp (IntProvable.and_imp_iff.mpr (.hyp (Set.mem_insert _ ∅)))
    exact .mp (of_intProvable σ hint) h

private lemma biimp_refl (φ : GrammarFormula α P) : Theorem 𝒜 (φ.biimp φ) :=
  and_intro (imp_refl φ) (imp_refl φ)

private lemma biimp_trans (h₁ : Theorem 𝒜 (φ.biimp ψ)) (h₂ : Theorem 𝒜 (ψ.biimp χ)) :
    Theorem 𝒜 (φ.biimp χ) :=
  and_intro (imp_trans (and_elim_left h₁) (and_elim_left h₂))
    (imp_trans (and_elim_right h₂) (and_elim_right h₁))

private lemma and_congr_right {φ₁ φ₂ : GrammarFormula α P}
    (h : Theorem 𝒜 (φ₁.biimp φ₂)) : Theorem 𝒜 ((χ.and φ₁).biimp (χ.and φ₂)) :=
  and_intro
    (imp_and_iff.mpr ⟨.axC1 χ φ₁, imp_trans (.axC2 χ φ₁) (and_elim_left h)⟩)
    (imp_and_iff.mpr ⟨.axC1 χ φ₂, imp_trans (.axC2 χ φ₂) (and_elim_right h)⟩)

private lemma or_congr_right {φ₁ φ₂ : GrammarFormula α P}
    (h : Theorem 𝒜 (φ₁.biimp φ₂)) : Theorem 𝒜 ((χ.or φ₁).biimp (χ.or φ₂)) :=
  and_intro
    (or_imp_iff.mpr ⟨.axD1 χ φ₂, imp_trans (and_elim_left h) (.axD2 χ φ₂)⟩)
    (or_imp_iff.mpr ⟨.axD1 χ φ₁, imp_trans (and_elim_right h) (.axD2 χ φ₁)⟩)

/-! ### List and Finset Conjunction / Disjunction Hilbert Equivalences -/

private lemma conjList_cons_imp (φ : GrammarFormula α P) (L : List (GrammarFormula α P)) :
    Theorem 𝒜 ((conjList (φ :: L)).imp (φ.and (conjList L))) := by
  cases L with
  | nil => exact imp_and_iff.mpr ⟨imp_refl φ, .mp (.axI1 GrammarFormula.top φ) top⟩
  | cons ψ rest => exact imp_refl _

private lemma imp_conjList_cons (φ : GrammarFormula α P) (L : List (GrammarFormula α P)) :
    Theorem 𝒜 ((φ.and (conjList L)).imp (conjList (φ :: L))) := by
  cases L with
  | nil => exact .axC1 φ GrammarFormula.top
  | cons ψ rest => exact imp_refl _

private lemma disjList_cons_imp (φ : GrammarFormula α P) (L : List (GrammarFormula α P)) :
    Theorem 𝒜 ((disjList (φ :: L)).imp (φ.or (disjList L))) := by
  cases L with
  | nil => exact .axD1 φ bot
  | cons ψ rest => exact imp_refl _

private lemma imp_disjList_cons (φ : GrammarFormula α P) (L : List (GrammarFormula α P)) :
    Theorem 𝒜 ((φ.or (disjList L)).imp (disjList (φ :: L))) := by
  cases L with
  | nil => exact or_imp_iff.mpr ⟨imp_refl φ, .axEFQ φ⟩
  | cons ψ rest => exact imp_refl _

/-- Any member of `L` is implied by the conjunction `conjList L`. -/
theorem conjList_imp_of_mem {L : List (GrammarFormula α P)} {φ : GrammarFormula α P}
    (h : φ ∈ L) : Theorem 𝒜 ((conjList L).imp φ) := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons ψ rest ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact imp_trans (conjList_cons_imp φ rest) (.axC1 φ _)
      · exact imp_trans (conjList_cons_imp ψ rest) (imp_trans (.axC2 ψ _) (ih hmem))

/-- A formula `φ` implies `conjList L` whenever it implies every member of `L`. -/
theorem imp_conjList_of_forall {φ : GrammarFormula α P} {L : List (GrammarFormula α P)}
    (h : ∀ ψ ∈ L, Theorem 𝒜 (φ.imp ψ)) : Theorem 𝒜 (φ.imp (conjList L)) := by
  induction L with
  | nil => exact .mp (.axI1 GrammarFormula.top φ) top
  | cons ψ rest ih =>
      have hψ : Theorem 𝒜 (φ.imp ψ) := h ψ List.mem_cons_self
      have hrest : Theorem 𝒜 (φ.imp (conjList rest)) :=
        ih fun χ hχ ↦ h χ (List.mem_cons_of_mem ψ hχ)
      exact imp_trans (imp_and_iff.mpr ⟨hψ, hrest⟩) (imp_conjList_cons ψ rest)

/-- The disjunction `disjList L` implies `ψ` whenever every member of `L` implies `ψ`. -/
theorem disjList_imp_of_forall {L : List (GrammarFormula α P)} {ψ : GrammarFormula α P}
    (h : ∀ φ ∈ L, Theorem 𝒜 (φ.imp ψ)) : Theorem 𝒜 ((disjList L).imp ψ) := by
  induction L with
  | nil => exact .axEFQ ψ
  | cons φ rest ih =>
      have hφ : Theorem 𝒜 (φ.imp ψ) := h φ List.mem_cons_self
      have hrest : Theorem 𝒜 ((disjList rest).imp ψ) :=
        ih fun χ hχ ↦ h χ (List.mem_cons_of_mem φ hχ)
      exact imp_trans (disjList_cons_imp φ rest) (or_imp_iff.mpr ⟨hφ, hrest⟩)

/-- Every member of `L` implies the disjunction `disjList L`. -/
theorem imp_disjList_of_mem {φ : GrammarFormula α P} {L : List (GrammarFormula α P)}
    (h : φ ∈ L) : Theorem 𝒜 (φ.imp (disjList L)) := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons ψ rest ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact imp_trans (.axD1 φ _) (imp_disjList_cons φ rest)
      · exact imp_trans (ih hmem) (imp_trans (.axD2 ψ _) (imp_disjList_cons ψ rest))

/-- Any member of a finset `s` is implied by `conjFinset s`. -/
theorem conjFinset_imp_of_mem {s : Finset (GrammarFormula α P)} {φ : GrammarFormula α P}
    (h : φ ∈ s) : Theorem 𝒜 ((conjFinset s).imp φ) := by
  rw [conjFinset_def]
  exact conjList_imp_of_mem (Finset.mem_toList.mpr h)

/-- A formula `φ` implies `conjFinset s` whenever it implies every member of `s`. -/
theorem imp_conjFinset_of_forall {φ : GrammarFormula α P} {s : Finset (GrammarFormula α P)}
    (h : ∀ ψ ∈ s, Theorem 𝒜 (φ.imp ψ)) : Theorem 𝒜 (φ.imp (conjFinset s)) := by
  rw [conjFinset_def]
  exact imp_conjList_of_forall fun ψ hψ ↦ h ψ (Finset.mem_toList.mp hψ)

/-- The disjunction `disjFinset s` implies `ψ` whenever every member of `s` implies `ψ`. -/
theorem disjFinset_imp_of_forall {s : Finset (GrammarFormula α P)} {ψ : GrammarFormula α P}
    (h : ∀ φ ∈ s, Theorem 𝒜 (φ.imp ψ)) : Theorem 𝒜 ((disjFinset s).imp ψ) := by
  rw [disjFinset_def]
  exact disjList_imp_of_forall fun φ hφ ↦ h φ (Finset.mem_toList.mp hφ)

/-- Every member of `s` implies `disjFinset s`. -/
theorem imp_disjFinset_of_mem {φ : GrammarFormula α P} {s : Finset (GrammarFormula α P)}
    (h : φ ∈ s) : Theorem 𝒜 (φ.imp (disjFinset s)) := by
  rw [disjFinset_def]
  exact imp_disjList_of_mem (Finset.mem_toList.mpr h)

/-- List conjunction respects append up to provable bi-implication. -/
theorem conjList_append (L₁ L₂ : List (GrammarFormula α P)) :
    Theorem 𝒜 ((conjList (L₁ ++ L₂)).biimp ((conjList L₁).and (conjList L₂))) := by
  refine and_intro ?_ ?_
  · exact imp_and_iff.mpr
      ⟨imp_conjList_of_forall fun ψ hψ ↦ conjList_imp_of_mem (List.mem_append_left L₂ hψ),
       imp_conjList_of_forall fun ψ hψ ↦ conjList_imp_of_mem (List.mem_append_right L₁ hψ)⟩
  · refine imp_conjList_of_forall fun ψ hψ ↦ ?_
    rcases List.mem_append.mp hψ with h₁ | h₂
    · exact imp_trans (.axC1 _ _) (conjList_imp_of_mem h₁)
    · exact imp_trans (.axC2 _ _) (conjList_imp_of_mem h₂)

/-- List disjunction respects append up to provable bi-implication. -/
theorem disjList_append (L₁ L₂ : List (GrammarFormula α P)) :
    Theorem 𝒜 ((disjList (L₁ ++ L₂)).biimp ((disjList L₁).or (disjList L₂))) := by
  refine and_intro ?_ ?_
  · refine disjList_imp_of_forall fun φ hφ ↦ ?_
    rcases List.mem_append.mp hφ with h₁ | h₂
    · exact imp_trans (imp_disjList_of_mem h₁) (.axD1 _ _)
    · exact imp_trans (imp_disjList_of_mem h₂) (.axD2 _ _)
  · exact or_imp_iff.mpr
      ⟨disjList_imp_of_forall fun φ hφ ↦ imp_disjList_of_mem (List.mem_append_left L₂ hφ),
       disjList_imp_of_forall fun φ hφ ↦ imp_disjList_of_mem (List.mem_append_right L₁ hφ)⟩

/-! ### Derived Modal Laws -/

/-- Monotonicity of `[x]` from provable implication. -/
theorem box_imp_box (x : α) (h : Theorem 𝒜 (φ.imp ψ)) :
    Theorem 𝒜 ((box x φ).imp (box x ψ)) :=
  .mp (.axA1 x φ ψ) (.nec x h)

/-- Monotonicity of `⟨x⟩` from provable implication. -/
theorem dia_imp_dia (x : α) (h : Theorem 𝒜 (φ.imp ψ)) :
    Theorem 𝒜 ((dia x φ).imp (dia x ψ)) :=
  .mp (.axA4 x φ ψ) (.nec x h)

/-- Necessitation of verum: `⊢ [x]⊤`. -/
theorem box_top (x : α) : Theorem 𝒜 (box x (GrammarFormula.top : GrammarFormula α P)) :=
  .nec x top

/-- `[x]` distributes over `conjList` up to provable bi-implication. -/
theorem box_conjList (x : α) (L : List (GrammarFormula α P)) :
    Theorem 𝒜 ((box x (conjList L)).biimp (conjList (L.map (box x)))) := by
  induction L with
  | nil =>
      exact and_intro (.mp (.axI1 GrammarFormula.top _) top)
        (.mp (.axI1 (box x GrammarFormula.top) _) (box_top x))
  | cons φ rest ih =>
      cases rest with
      | nil => exact biimp_refl (box x φ)
      | cons ψ tl =>
          exact biimp_trans (.axA2 x φ (conjList (ψ :: tl))) (and_congr_right ih)

/-- `⟨x⟩` distributes over `disjList` up to provable bi-implication. -/
theorem dia_disjList (x : α) (L : List (GrammarFormula α P)) :
    Theorem 𝒜 ((dia x (disjList L)).biimp (disjList (L.map (dia x)))) := by
  induction L with
  | nil =>
      have hbot : Theorem 𝒜 ((dia x (bot : GrammarFormula α P)).imp bot) := by
        simpa [neg_def] using (.axA6 x : Theorem 𝒜 ((dia x (bot : GrammarFormula α P)).neg))
      exact and_intro hbot (.axEFQ (dia x bot))
  | cons φ rest ih =>
      cases rest with
      | nil => exact biimp_refl (dia x φ)
      | cons ψ tl =>
          exact biimp_trans (.axA3 x φ (disjList (ψ :: tl))) (or_congr_right ih)

/-- Disjunction of boxed formulas implies the box of the disjunction. -/
theorem box_disjList_of_disjList_box (x : α) (L : List (GrammarFormula α P)) :
    Theorem 𝒜 ((disjList (L.map (box x))).imp (box x (disjList L))) := by
  apply disjList_imp_of_forall
  intro χ hχ
  rcases List.mem_map.mp hχ with ⟨φ, hφ, rfl⟩
  exact box_imp_box x (imp_disjList_of_mem hφ)

end Basic

end Theorem

/-! ### Syntactic Derivability -/

section Derives
variable {α : Type u} [Converse α] {P : Type v}
variable {𝒜 ℬ : Set (GrammarAxiom α)} {Γ Δ : Set (GrammarFormula α P)}
variable {φ ψ : GrammarFormula α P}

/-- Syntactic derivability `Γ ⊢_𝒜^Σ φ`: there is a finite list `L` of formulas in `Γ` such
that `(conjList L) ⊃ φ` is a theorem of `Theorem 𝒜`. -/
def Derives (𝒜 : Set (GrammarAxiom α)) (Γ : Set (GrammarFormula α P))
    (φ : GrammarFormula α P) : Prop :=
  ∃ L : List (GrammarFormula α P), (∀ ψ ∈ L, ψ ∈ Γ) ∧ Theorem 𝒜 ((conjList L).imp φ)

/-- Definitional unfolding of `GrammarFormula.Derives`. -/
lemma derives_def (𝒜 : Set (GrammarAxiom α)) (Γ : Set (GrammarFormula α P))
    (φ : GrammarFormula α P) :
    Derives 𝒜 Γ φ =
      ∃ L : List (GrammarFormula α P), (∀ ψ ∈ L, ψ ∈ Γ) ∧ Theorem 𝒜 ((conjList L).imp φ) := rfl

/-- Characterization of `Derives 𝒜 Γ φ` in terms of a finite subset `Γ₀ ⊆ Γ`. -/
theorem derives_iff_exists_finset :
    Derives 𝒜 Γ φ ↔
      ∃ Γ₀ : Finset (GrammarFormula α P),
        (↑Γ₀ : Set (GrammarFormula α P)) ⊆ Γ ∧ Theorem 𝒜 ((conjFinset Γ₀).imp φ) := by
  classical
  refine ⟨fun ⟨L, hL, hthm⟩ ↦ ?_, fun ⟨Γ₀, hsub, hthm⟩ ↦ ?_⟩
  · refine ⟨L.toFinset, fun ψ hψ ↦ hL ψ (List.mem_toFinset.mp (Finset.mem_coe.mp hψ)), ?_⟩
    refine Theorem.imp_trans (Theorem.imp_conjList_of_forall fun ψ hψ ↦ ?_) hthm
    exact Theorem.conjFinset_imp_of_mem (List.mem_toFinset.mpr hψ)
  · refine ⟨Γ₀.toList, fun ψ hψ ↦ hsub (Finset.mem_coe.mpr (Finset.mem_toList.mp hψ)), ?_⟩
    simpa only [conjFinset_def] using hthm

/-- Every theorem is derivable from any assumption set `Γ`. -/
theorem derives_of_theorem (h : Theorem 𝒜 φ) : Derives 𝒜 Γ φ :=
  ⟨[], fun _ hmem ↦ False.elim (List.not_mem_nil hmem), .mp (.axI1 φ top) h⟩

/-- Every assumption `φ ∈ Γ` is derivable from `Γ`. -/
theorem derives_hyp (h : φ ∈ Γ) : Derives 𝒜 Γ φ :=
  ⟨[φ], by simpa using h, Theorem.imp_refl φ⟩

/-- Monotonicity of `Derives` in the assumption set `Γ ⊆ Δ`. -/
theorem derives_mono (hsub : Γ ⊆ Δ) (h : Derives 𝒜 Γ φ) : Derives 𝒜 Δ φ :=
  let ⟨L, hL, hthm⟩ := h
  ⟨L, fun ψ hψ ↦ hsub (hL ψ hψ), hthm⟩

/-- Monotonicity of `Derives` in the extension axiom set `𝒜 ⊆ ℬ`. -/
theorem derives_mono_ext (hsub : 𝒜 ⊆ ℬ) (h : Derives 𝒜 Γ φ) : Derives ℬ Γ φ :=
  let ⟨L, hL, hthm⟩ := h
  ⟨L, hL, hthm.mono hsub⟩

/-- Base-logic derivability embeds into every extension `Derives 𝒜`. -/
theorem derives_of_empty (h : Derives (∅ : Set (GrammarAxiom α)) Γ φ) : Derives 𝒜 Γ φ :=
  derives_mono_ext (Set.empty_subset 𝒜) h

/-- Modus ponens for `Derives`. -/
theorem derives_mp (h₁ : Derives 𝒜 Γ (φ.imp ψ)) (h₂ : Derives 𝒜 Γ φ) : Derives 𝒜 Γ ψ := by
  rcases h₁ with ⟨L₁, hL₁, ht₁⟩
  rcases h₂ with ⟨L₂, hL₂, ht₂⟩
  refine ⟨L₁ ++ L₂, fun χ hχ ↦ (List.mem_append.mp hχ).elim (hL₁ χ) (hL₂ χ), ?_⟩
  have hL : Theorem 𝒜 ((conjList (L₁ ++ L₂)).imp ((conjList L₁).and (conjList L₂))) :=
    (Theorem.conjList_append L₁ L₂).and_elim_left
  have hp₁ : Theorem 𝒜 ((conjList (L₁ ++ L₂)).imp (φ.imp ψ)) :=
    Theorem.imp_trans hL (Theorem.imp_trans (.axC1 _ _) ht₁)
  have hp₂ : Theorem 𝒜 ((conjList (L₁ ++ L₂)).imp φ) :=
    Theorem.imp_trans hL (Theorem.imp_trans (.axC2 _ _) ht₂)
  exact .mp (.mp (.axI2 _ φ ψ) hp₁) hp₂

/-- Cut rule (transitivity) for `Derives`. -/
theorem derives_cut (hΔ : Derives 𝒜 Δ φ) (hΓ : ∀ ψ ∈ Δ, Derives 𝒜 Γ ψ) : Derives 𝒜 Γ φ := by
  rcases hΔ with ⟨L, hL, hthm⟩
  have hconj : ∀ M : List (GrammarFormula α P),
      (∀ ψ ∈ M, Derives 𝒜 Γ ψ) → Derives 𝒜 Γ (conjList M) := by
    intro M hM
    induction M with
    | nil => exact derives_of_theorem Theorem.top
    | cons a rest ih =>
        have ha : Derives 𝒜 Γ a := hM a List.mem_cons_self
        have hrest : Derives 𝒜 Γ (conjList rest) :=
          ih fun χ hχ ↦ hM χ (List.mem_cons_of_mem a hχ)
        cases rest with
        | nil => exact ha
        | cons b tl =>
            exact derives_mp (derives_mp (derives_of_theorem (.axC3 a _)) ha) hrest
  exact derives_mp (derives_of_theorem hthm) (hconj L fun ψ hψ ↦ hΓ ψ (hL ψ hψ))

/-- Local deduction theorem: `insert φ Γ ⊢_𝒜^Σ ψ` if and only if `Γ ⊢_𝒜^Σ φ ⊃ ψ`. -/
theorem derives_insert_iff : Derives 𝒜 (insert φ Γ) ψ ↔ Derives 𝒜 Γ (φ.imp ψ) := by
  classical
  refine ⟨fun ⟨L, hL, hthm⟩ ↦ ?_, fun h ↦
    derives_mp (derives_mono (Set.subset_insert φ Γ) h) (derives_hyp (Set.mem_insert φ Γ))⟩
  let L' := L.filter (· ≠ φ)
  refine ⟨L', fun χ hχ ↦ ?_, Theorem.and_imp_iff.mp (Theorem.imp_trans ?_ hthm)⟩
  · obtain ⟨hmem, hne⟩ := List.mem_filter.mp hχ
    exact (Set.mem_insert_iff.mp (hL χ hmem)).resolve_left (by simpa using hne)
  · refine Theorem.imp_conjList_of_forall fun χ hχ ↦ ?_
    by_cases heq : χ = φ
    · subst heq; exact .axC2 _ _
    · have hmem' : χ ∈ L' := List.mem_filter.mpr ⟨hχ, by simpa using heq⟩
      exact Theorem.imp_trans (.axC1 _ _) (Theorem.conjList_imp_of_mem hmem')

end Derives

/-! ### Consistent Pairs, Saturated Pairs, and Lindenbaum Saturation -/

section Consistency
variable {α : Type u} [Converse α] {P : Type v}

/-- A pair `(Γ, Δ)` of formula sets is consistent if no finite conjunction of formulas from `Γ`
provably implies a finite disjunction of formulas from `Δ`. -/
def ConsistentPair (𝒜 : Set (GrammarAxiom α)) (Γ Δ : Set (GrammarFormula α P)) : Prop :=
  ∀ (A₀ B₀ : Finset (GrammarFormula α P)),
    (↑A₀ : Set (GrammarFormula α P)) ⊆ Γ →
    (↑B₀ : Set (GrammarFormula α P)) ⊆ Δ →
    ¬ Theorem 𝒜 ((conjFinset A₀).imp (disjFinset B₀))

/-- Definitional unfolding of `GrammarFormula.ConsistentPair`. -/
lemma consistentPair_def (𝒜 : Set (GrammarAxiom α)) (Γ Δ : Set (GrammarFormula α P)) :
    ConsistentPair 𝒜 Γ Δ =
      ∀ (A₀ B₀ : Finset (GrammarFormula α P)),
        (↑A₀ : Set (GrammarFormula α P)) ⊆ Γ →
        (↑B₀ : Set (GrammarFormula α P)) ⊆ Δ →
        ¬ Theorem 𝒜 ((conjFinset A₀).imp (disjFinset B₀)) := rfl

/-- Characterization of `ConsistentPair` using lists instead of finsets. -/
theorem consistentPair_iff_forall_list {𝒜 : Set (GrammarAxiom α)}
    {Γ Δ : Set (GrammarFormula α P)} :
    ConsistentPair 𝒜 Γ Δ ↔
      ∀ (L₁ L₂ : List (GrammarFormula α P)),
        (∀ φ ∈ L₁, φ ∈ Γ) → (∀ ψ ∈ L₂, ψ ∈ Δ) →
        ¬ Theorem 𝒜 ((conjList L₁).imp (disjList L₂)) := by
  classical
  refine ⟨fun hcons L₁ L₂ hL₁ hL₂ hthm ↦ ?_, fun hlist A₀ B₀ hA₀ hB₀ hthm ↦ ?_⟩
  · refine hcons L₁.toFinset L₂.toFinset
      (fun φ hφ ↦ hL₁ φ (List.mem_toFinset.mp (Finset.mem_coe.mp hφ)))
      (fun ψ hψ ↦ hL₂ ψ (List.mem_toFinset.mp (Finset.mem_coe.mp hψ))) ?_
    have hA : Theorem 𝒜 ((conjFinset L₁.toFinset).imp (conjList L₁)) :=
      Theorem.imp_conjList_of_forall fun φ hφ ↦
        Theorem.conjFinset_imp_of_mem (List.mem_toFinset.mpr hφ)
    have hB : Theorem 𝒜 ((disjList L₂).imp (disjFinset L₂.toFinset)) :=
      Theorem.disjList_imp_of_forall fun ψ hψ ↦
        Theorem.imp_disjFinset_of_mem (List.mem_toFinset.mpr hψ)
    exact Theorem.imp_trans hA (Theorem.imp_trans hthm hB)
  · refine hlist A₀.toList B₀.toList
      (fun φ hφ ↦ hA₀ (Finset.mem_coe.mpr (Finset.mem_toList.mp hφ)))
      (fun ψ hψ ↦ hB₀ (Finset.mem_coe.mpr (Finset.mem_toList.mp hψ))) ?_
    simpa only [← conjFinset_def, ← disjFinset_def] using hthm

namespace ConsistentPair

variable {𝒜 : Set (GrammarAxiom α)} {Γ Γ' Δ Δ' : Set (GrammarFormula α P)}

/-- Consistency of a pair is downward monotone in both components. -/
theorem mono (h : ConsistentPair 𝒜 Γ' Δ') (hΓ : Γ ⊆ Γ') (hΔ : Δ ⊆ Δ') :
    ConsistentPair 𝒜 Γ Δ :=
  fun A₀ B₀ hA hB ↦ h A₀ B₀ (hA.trans hΓ) (hB.trans hΔ)

/-- Non-derivability of `φ` from `Γ` is equivalent to consistency of `(Γ, {φ})`. -/
theorem not_derives_iff {φ : GrammarFormula α P} :
    ¬ Derives 𝒜 Γ φ ↔ ConsistentPair 𝒜 Γ {φ} := by
  refine ⟨fun hnder A₀ B₀ hA hB hthm ↦ hnder ?_, fun hcons hder ↦ ?_⟩
  · refine derives_iff_exists_finset.mpr ⟨A₀, hA, Theorem.imp_trans hthm ?_⟩
    exact Theorem.disjFinset_imp_of_forall fun ψ hψ ↦ by
      rw [Set.mem_singleton_iff.mp (hB hψ)]
      exact Theorem.imp_refl φ
  · rcases hder with ⟨L, hL, hthm⟩
    exact (consistentPair_iff_forall_list.mp hcons) L [φ] hL
      (fun ψ hψ ↦ Set.mem_singleton_iff.mpr (List.mem_singleton.mp hψ)) hthm

/-- Any consistent pair `(Γ, Δ)` remains consistent after inserting a formula `φ` on the left
or on the right. -/
theorem insert_left_or_insert_right (h : ConsistentPair 𝒜 Γ Δ) (φ : GrammarFormula α P) :
    ConsistentPair 𝒜 (insert φ Γ) Δ ∨ ConsistentPair 𝒜 Γ (insert φ Δ) := by
  classical
  by_contra hneither
  rw [not_or, consistentPair_def, consistentPair_def] at hneither
  push Not at hneither
  rcases hneither with ⟨⟨A₁, B₁, hA₁, hB₁, hthm₁⟩, ⟨A₂, B₂, hA₂, hB₂, hthm₂⟩⟩
  let A₁' := A₁.erase φ
  let B₂' := B₂.erase φ
  have hconj₁ : Theorem 𝒜 (((conjFinset A₁').and φ).imp (conjFinset A₁)) := by
    refine Theorem.imp_conjFinset_of_forall fun ψ hψ ↦ ?_
    by_cases hψφ : ψ = φ
    · subst hψφ; exact .axC2 _ _
    · exact Theorem.imp_trans (.axC1 _ _)
        (Theorem.conjFinset_imp_of_mem (Finset.mem_erase.mpr ⟨hψφ, hψ⟩))
  have himp₁ : Theorem 𝒜 ((conjFinset A₁').imp (φ.imp (disjFinset B₁))) :=
    Theorem.and_imp_iff.mp (Theorem.imp_trans hconj₁ hthm₁)
  have hdisj₂ : Theorem 𝒜 ((disjFinset B₂).imp (φ.or (disjFinset B₂'))) := by
    refine Theorem.disjFinset_imp_of_forall fun χ hχ ↦ ?_
    by_cases hχφ : χ = φ
    · subst hχφ; exact .axD1 _ _
    · exact Theorem.imp_trans
        (Theorem.imp_disjFinset_of_mem (Finset.mem_erase.mpr ⟨hχφ, hχ⟩)) (.axD2 _ _)
  have himp₂ : Theorem 𝒜 ((conjFinset A₂).imp (φ.or (disjFinset B₂'))) :=
    Theorem.imp_trans hthm₂ hdisj₂
  let A₀ := A₁' ∪ A₂
  let B₀ := B₁ ∪ B₂'
  have hA₀ : (↑A₀ : Set (GrammarFormula α P)) ⊆ Γ := by
    intro ψ hψ
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hψ) with hmem | hmem
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hmem
      exact (Set.mem_insert_iff.mp (hA₁ (Finset.mem_coe.mpr hm))).resolve_left hne
    · exact hA₂ (Finset.mem_coe.mpr hmem)
  have hB₀ : (↑B₀ : Set (GrammarFormula α P)) ⊆ Δ := by
    intro χ hχ
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hχ) with hmem | hmem
    · exact hB₁ (Finset.mem_coe.mpr hmem)
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hmem
      exact (Set.mem_insert_iff.mp (hB₂ (Finset.mem_coe.mpr hm))).resolve_left hne
  have hleft₁ : Theorem 𝒜 ((conjFinset A₀).imp (conjFinset A₁')) :=
    Theorem.imp_conjFinset_of_forall fun ψ hψ ↦
      Theorem.conjFinset_imp_of_mem (Finset.mem_union_left A₂ hψ)
  have hleft₂ : Theorem 𝒜 ((conjFinset A₀).imp (conjFinset A₂)) :=
    Theorem.imp_conjFinset_of_forall fun ψ hψ ↦
      Theorem.conjFinset_imp_of_mem (Finset.mem_union_right A₁' hψ)
  have hright₁ : Theorem 𝒜 ((disjFinset B₁).imp (disjFinset B₀)) :=
    Theorem.disjFinset_imp_of_forall fun χ hχ ↦
      Theorem.imp_disjFinset_of_mem (Finset.mem_union_left B₂' hχ)
  have hright₂ : Theorem 𝒜 ((disjFinset B₂').imp (disjFinset B₀)) :=
    Theorem.disjFinset_imp_of_forall fun χ hχ ↦
      Theorem.imp_disjFinset_of_mem (Finset.mem_union_right B₁ hχ)
  have hcut₁ : Theorem 𝒜 ((conjFinset A₀).imp (φ.imp (disjFinset B₀))) := by
    have hshift : Theorem 𝒜 ((φ.imp (disjFinset B₁)).imp (φ.imp (disjFinset B₀))) :=
      .mp (.axI2 φ (disjFinset B₁) (disjFinset B₀)) (.mp (.axI1 _ φ) hright₁)
    exact Theorem.imp_trans hleft₁ (Theorem.imp_trans himp₁ hshift)
  have hcut₂ : Theorem 𝒜 ((conjFinset A₀).imp (φ.or (disjFinset B₀))) :=
    Theorem.imp_trans hleft₂ (Theorem.imp_trans himp₂ (Theorem.or_imp_iff.mpr
      ⟨.axD1 φ (disjFinset B₀), Theorem.imp_trans hright₂ (.axD2 φ (disjFinset B₀))⟩))
  have hcombInt : IntProvable (∅ : Set (IntFormula (Fin 2)))
      (((IntFormula.var 0).imp (IntFormula.var 1)).imp
        (((IntFormula.var 0).or (IntFormula.var 1)).imp (IntFormula.var 1))) :=
    IntProvable.insert_iff.mp <| IntProvable.insert_iff.mp <|
      IntProvable.or_elim (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ ∅)))
        (IntProvable.imp_refl _) (.hyp (Set.mem_insert _ _))
  have hcomb : Theorem 𝒜 ((φ.imp (disjFinset B₀)).imp
      ((φ.or (disjFinset B₀)).imp (disjFinset B₀))) :=
    Theorem.of_intProvable (fun | 0 => φ | 1 => disjFinset B₀) hcombInt
  exact h A₀ B₀ hA₀ hB₀
    (.mp (.mp (.axI2 (conjFinset A₀) _ _) (Theorem.imp_trans hcut₁ hcomb)) hcut₂)

end ConsistentPair

/-- A pair `(Γ, Δ)` of formula sets is saturated if it is consistent, `Γ` is closed under
derivability, `Γ` satisfies the disjunction property, `Γ` and `Δ` are disjoint, and
`Γ ∪ Δ = Set.univ`. -/
def SaturatedPair (𝒜 : Set (GrammarAxiom α)) (Γ Δ : Set (GrammarFormula α P)) : Prop :=
  ConsistentPair 𝒜 Γ Δ ∧
  (∀ φ : GrammarFormula α P, Derives 𝒜 Γ φ → φ ∈ Γ) ∧
  (∀ φ ψ : GrammarFormula α P, Derives 𝒜 Γ (φ.or ψ) → φ ∈ Γ ∨ ψ ∈ Γ) ∧
  Disjoint Γ Δ ∧
  Γ ∪ Δ = Set.univ

/-- Definitional unfolding of `GrammarFormula.SaturatedPair`. -/
lemma saturatedPair_def (𝒜 : Set (GrammarAxiom α)) (Γ Δ : Set (GrammarFormula α P)) :
    SaturatedPair 𝒜 Γ Δ =
      (ConsistentPair 𝒜 Γ Δ ∧
       (∀ φ : GrammarFormula α P, Derives 𝒜 Γ φ → φ ∈ Γ) ∧
       (∀ φ ψ : GrammarFormula α P, Derives 𝒜 Γ (φ.or ψ) → φ ∈ Γ ∨ ψ ∈ Γ) ∧
       Disjoint Γ Δ ∧
       Γ ∪ Δ = Set.univ) := rfl

namespace SaturatedPair

variable {𝒜 : Set (GrammarAxiom α)} {Γ Δ : Set (GrammarFormula α P)}

/-- A saturated pair is consistent. -/
theorem consistent (h : SaturatedPair 𝒜 Γ Δ) : ConsistentPair 𝒜 Γ Δ := h.1

/-- The left component of a saturated pair is deductively closed. -/
theorem deduct_closed (h : SaturatedPair 𝒜 Γ Δ) {φ : GrammarFormula α P}
    (hder : Derives 𝒜 Γ φ) : φ ∈ Γ :=
  h.2.1 φ hder

/-- The left component of a saturated pair satisfies the disjunction property. -/
theorem disj_property (h : SaturatedPair 𝒜 Γ Δ) {φ ψ : GrammarFormula α P}
    (hder : Derives 𝒜 Γ (φ.or ψ)) : φ ∈ Γ ∨ ψ ∈ Γ :=
  h.2.2.1 φ ψ hder

/-- The two components of a saturated pair are disjoint. -/
theorem disjoint (h : SaturatedPair 𝒜 Γ Δ) : Disjoint Γ Δ := h.2.2.2.1

/-- The union of the two components of a saturated pair is the full formula set. -/
theorem union_univ (h : SaturatedPair 𝒜 Γ Δ) : Γ ∪ Δ = Set.univ := h.2.2.2.2

/-- The intersection of the two components of a saturated pair is empty. -/
theorem inter_eq_empty (h : SaturatedPair 𝒜 Γ Δ) : Γ ∩ Δ = ∅ :=
  Set.disjoint_iff_inter_eq_empty.mp h.disjoint

/-- Every formula belongs to either `Γ` or `Δ` in a saturated pair `(Γ, Δ)`. -/
theorem mem_or_mem (h : SaturatedPair 𝒜 Γ Δ) (φ : GrammarFormula α P) : φ ∈ Γ ∨ φ ∈ Δ := by
  have hmem : φ ∈ Γ ∪ Δ := h.union_univ ▸ Set.mem_univ φ
  exact hmem

/-- In a saturated pair `(Γ, Δ)`, membership in `Γ` is equivalent to non-membership in `Δ`. -/
theorem mem_left_iff_not_mem_right (h : SaturatedPair 𝒜 Γ Δ) {φ : GrammarFormula α P} :
    φ ∈ Γ ↔ φ ∉ Δ :=
  ⟨fun hΓ hΔ ↦ Set.disjoint_left.mp h.disjoint hΓ hΔ,
   fun hnΔ ↦ (h.mem_or_mem φ).resolve_right hnΔ⟩

/-- A saturated pair contains every theorem of `Theorem 𝒜` in its left component. -/
theorem theorem_mem (h : SaturatedPair 𝒜 Γ Δ) {φ : GrammarFormula α P} (hthm : Theorem 𝒜 φ) :
    φ ∈ Γ :=
  h.deduct_closed (derives_of_theorem hthm)

/-- Conjunction membership in the left component of a saturated pair. -/
theorem and_mem_iff (h : SaturatedPair 𝒜 Γ Δ) {φ ψ : GrammarFormula α P} :
    φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hφ, hψ⟩ ↦ ?_⟩
  · have hder : Derives 𝒜 Γ (φ.and ψ) := derives_hyp hmem
    exact ⟨h.deduct_closed (derives_mp (derives_of_theorem (.axC1 φ ψ)) hder),
      h.deduct_closed (derives_mp (derives_of_theorem (.axC2 φ ψ)) hder)⟩
  · exact h.deduct_closed (derives_mp (derives_mp (derives_of_theorem (.axC3 φ ψ))
      (derives_hyp hφ)) (derives_hyp hψ))

/-- Disjunction membership in the left component of a saturated pair. -/
theorem or_mem_iff (h : SaturatedPair 𝒜 Γ Δ) {φ ψ : GrammarFormula α P} :
    φ.or ψ ∈ Γ ↔ φ ∈ Γ ∨ ψ ∈ Γ :=
  ⟨fun hmem ↦ h.disj_property (derives_hyp hmem),
   fun hmem ↦ hmem.elim
     (fun hφ ↦ h.deduct_closed (derives_mp (derives_of_theorem (.axD1 φ ψ)) (derives_hyp hφ)))
     (fun hψ ↦ h.deduct_closed (derives_mp (derives_of_theorem (.axD2 φ ψ)) (derives_hyp hψ)))⟩

/-- Falsum `bot` cannot belong to the left component of a saturated pair. -/
theorem not_bot_mem (h : SaturatedPair 𝒜 Γ Δ) : (bot : GrammarFormula α P) ∉ Γ := by
  intro hbot
  have hthm : Theorem 𝒜
      ((conjFinset ({bot} : Finset (GrammarFormula α P))).imp (disjFinset ∅)) := by
    rw [disjFinset_empty]
    exact Theorem.conjFinset_imp_of_mem (Finset.mem_singleton_self bot)
  exact h.consistent {bot} ∅ (by simpa using hbot) (by simp) hthm

end SaturatedPair

private lemma chain_finset_subset_sUnion_fst {X : Type*}
    {c : Set (Set X × Set X)} (hc : IsChain (· ≤ ·) c) {y : Set X × Set X} (hy : y ∈ c)
    {s : Finset X} (hs : (↑s : Set X) ⊆ ⋃₀ (Prod.fst '' c)) :
    ∃ p ∈ c, (↑s : Set X) ⊆ p.1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y, hy, by simp⟩
  | @insert a s _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      obtain ⟨p, hp, hps⟩ := ih hs.2
      rcases hs.1 with ⟨_, ⟨q, hq, rfl⟩, haq⟩
      rw [Finset.coe_insert]
      rcases hc.total hp hq with hpq | hqp
      · exact ⟨q, hq, Set.insert_subset haq (hps.trans hpq.1)⟩
      · exact ⟨p, hp, Set.insert_subset (hqp.1 haq) hps⟩

private lemma chain_finset_subset_sUnion_snd {X : Type*}
    {c : Set (Set X × Set X)} (hc : IsChain (· ≤ ·) c) {y : Set X × Set X} (hy : y ∈ c)
    {s : Finset X} (hs : (↑s : Set X) ⊆ ⋃₀ (Prod.snd '' c)) :
    ∃ p ∈ c, (↑s : Set X) ⊆ p.2 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y, hy, by simp⟩
  | @insert a s _ ih =>
      rw [Finset.coe_insert, Set.insert_subset_iff] at hs
      obtain ⟨p, hp, hps⟩ := ih hs.2
      rcases hs.1 with ⟨_, ⟨q, hq, rfl⟩, haq⟩
      rw [Finset.coe_insert]
      rcases hc.total hp hq with hpq | hqp
      · exact ⟨q, hq, Set.insert_subset haq (hps.trans hpq.2)⟩
      · exact ⟨p, hp, Set.insert_subset (hqp.2 haq) hps⟩

/-- Lindenbaum's saturation lemma: every consistent pair `(Γ, Δ)` extends to a saturated
pair `(Γ', Δ')` with `Γ ⊆ Γ'` and `Δ ⊆ Δ'`, proved via Zorn's lemma for arbitrary `α` and `P`. -/
theorem ConsistentPair.exists_saturatedPair_superset {𝒜 : Set (GrammarAxiom α)}
    {Γ Δ : Set (GrammarFormula α P)} (hcons : ConsistentPair 𝒜 Γ Δ) :
    ∃ Γ' Δ', Γ ⊆ Γ' ∧ Δ ⊆ Δ' ∧ SaturatedPair 𝒜 Γ' Δ' := by
  let S : Set (Set (GrammarFormula α P) × Set (GrammarFormula α P)) :=
    {p | ConsistentPair 𝒜 p.1 p.2}
  have hzorn := zorn_le_nonempty₀ S (fun c hcs hc y hy ↦ by
    let ub : Set (GrammarFormula α P) × Set (GrammarFormula α P) :=
      (⋃₀ (Prod.fst '' c), ⋃₀ (Prod.snd '' c))
    refine ⟨ub, ?_, fun z hz ↦ ⟨Set.subset_sUnion_of_mem ⟨z, hz, rfl⟩,
      Set.subset_sUnion_of_mem ⟨z, hz, rfl⟩⟩⟩
    intro A₀ B₀ hA₀ hB₀ hthm
    obtain ⟨p, hp, hAp⟩ := chain_finset_subset_sUnion_fst hc hy hA₀
    obtain ⟨q, hq, hBq⟩ := chain_finset_subset_sUnion_snd hc hy hB₀
    rcases hc.total hp hq with hpq | hqp
    · exact hcs hq A₀ B₀ (hAp.trans hpq.1) hBq hthm
    · exact hcs hp A₀ B₀ hAp (hBq.trans hqp.2) hthm) (Γ, Δ) hcons
  rcases hzorn with ⟨⟨Γ', Δ'⟩, ⟨hΓ, hΔ⟩, hM⟩
  have hm : ConsistentPair 𝒜 Γ' Δ' := hM.prop
  have huniv : Γ' ∪ Δ' = Set.univ := by
    ext φ
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    rcases hm.insert_left_or_insert_right φ with hL | hR
    · have hL' : (insert φ Γ', Δ') ∈ S := hL
      have hle := hM.le_of_ge hL' ⟨Set.subset_insert φ Γ', Set.Subset.rfl⟩
      exact Or.inl (hle.1 (Set.mem_insert φ Γ'))
    · have hR' : (Γ', insert φ Δ') ∈ S := hR
      have hle := hM.le_of_ge hR' ⟨Set.Subset.rfl, Set.subset_insert φ Δ'⟩
      exact Or.inr (hle.2 (Set.mem_insert φ Δ'))
  have hdisj : Disjoint Γ' Δ' := by
    rw [Set.disjoint_left]
    intro φ hφΓ hφΔ
    have hthm : Theorem 𝒜 ((conjFinset ({φ} : Finset (GrammarFormula α P))).imp
        (disjFinset ({φ} : Finset (GrammarFormula α P)))) :=
      Theorem.imp_trans (Theorem.conjFinset_imp_of_mem (Finset.mem_singleton_self φ))
        (Theorem.imp_disjFinset_of_mem (Finset.mem_singleton_self φ))
    exact hm {φ} {φ} (by simpa using hφΓ) (by simpa using hφΔ) hthm
  have hded : ∀ φ : GrammarFormula α P, Derives 𝒜 Γ' φ → φ ∈ Γ' := by
    intro φ hder
    have hmem : φ ∈ Γ' ∪ Δ' := huniv ▸ Set.mem_univ φ
    refine hmem.resolve_right fun hφΔ ↦ ?_
    exact (ConsistentPair.not_derives_iff.mpr
      (hm.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hφΔ))) hder
  have hdisj_prop : ∀ φ ψ : GrammarFormula α P, Derives 𝒜 Γ' (φ.or ψ) → φ ∈ Γ' ∨ ψ ∈ Γ' := by
    classical
    intro φ ψ hder
    have hφ_or : φ ∈ Γ' ∪ Δ' := huniv ▸ Set.mem_univ φ
    have hψ_or : ψ ∈ Γ' ∪ Δ' := huniv ▸ Set.mem_univ ψ
    rcases hφ_or with hφ | hφΔ
    · exact Or.inl hφ
    · rcases hψ_or with hψ | hψΔ
      · exact Or.inr hψ
      · exfalso
        obtain ⟨A₀, hA₀, hthm⟩ := derives_iff_exists_finset.mp hder
        have hB₀ : (↑({φ, ψ} : Finset (GrammarFormula α P)) :
            Set (GrammarFormula α P)) ⊆ Δ' := by
          intro χ hχ
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hχ) with rfl | hχ'
          · exact hφΔ
          · rw [Finset.mem_singleton.mp hχ']
            exact hψΔ
        have hdisjB : Theorem 𝒜 ((φ.or ψ).imp
            (disjFinset ({φ, ψ} : Finset (GrammarFormula α P)))) :=
          Theorem.or_imp_iff.mpr
            ⟨Theorem.imp_disjFinset_of_mem (Finset.mem_insert_self φ {ψ}),
             Theorem.imp_disjFinset_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self ψ))⟩
        exact hm A₀ {φ, ψ} hA₀ hB₀ (Theorem.imp_trans hthm hdisjB)
  exact ⟨Γ', Δ', hΓ, hΔ, hm, hded, hdisj_prop, hdisj, huniv⟩

end Consistency

end GrammarFormula

end Papers.arxiv_2110_00798
