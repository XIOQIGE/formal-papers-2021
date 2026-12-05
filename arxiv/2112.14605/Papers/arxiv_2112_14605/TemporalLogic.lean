/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Zhang, "On the Relational Translation
   Method for Propositional Modal Logics", arXiv:2112.14605, https://arxiv.org/abs/2112.14605.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Syntax
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Satisfiability
public import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Fin.VecNotation

/-!
# Section 4: Satisfying Propositional Temporal Logic (LTL) Formulas

This module formalizes Section 4 (`main.tex:265-279`) of Jian Zhang, "On the Relational
Translation Method for Propositional Modal Logics" (`arXiv:2112.14605`):

1. Propositional Linear-Time Temporal Logic (`LTLFormula`) with `next` (`○`), `until` (`U`),
   and derived `eventually` (`◇`) and `always` (`□`) over natural-number traces `ℕ → Atom → Prop`.
2. Full **Finite Model Property (Periodic Lasso Theorem)** for propositional LTL
   (`ltl_finite_model_property`): every satisfiable LTL formula has a finite-state lasso model
   whose unrolled `ℕ`-trace satisfies the formula.
3. The first-order `(R, S)`-translation into `ltlFOLanguage Atom` with unary successor function `S`,
   reflexive-transitive relation `R`, and axiom `∀ x, R(x, S(x))` (`axLTL`): soundness on `ℕ`
   (`ltl_fo_translation_sound`), exact orbit-unrolling criterion (`ltl_fo_model_unroll_iff`),
   and an explicit non-standard finite model of `axLTL` demonstrating why generated FO models must
   be checked for LTL translatability (`ltl_fo_nonstandard_model_warning`).
4. The concrete Section 4 comparison for `○^[k] □p` (`k = 2`: `○○□p`): `(k + 1)`-state tableau
   lasso model (`ltl_nextIter_always_tableau_model`) versus `1`-state FO translation model
   (`ltl_nextIter_always_one_state_model`).

## Main definitions

* `Papers.arxiv_2112_14605.LTLFormula`, `LTLSatisfies`, `FiniteLTLModel`: propositional LTL
  syntax, `ℕ`-trace semantics, and finite-state transition models.
* `Papers.arxiv_2112_14605.ltlFOLanguage`, `ltlFOTranslation`, `axLTL`: first-order
  `(R, S)`-translation and axioms for the `○`/`□`/`◇` fragment.

## Main results

* `Papers.arxiv_2112_14605.ltl_finite_model_property`: full propositional LTL has the finite
  model property via periodic lasso contraction.
* `Papers.arxiv_2112_14605.ltl_fo_translation_sound`, `ltl_fo_model_unroll_iff`,
  `ltl_fo_nonstandard_model_warning`: soundness and unrolling theory of the `(R, S)`-translation.
* `Papers.arxiv_2112_14605.ltl_nextIter_always_tableau_model`,
  `Papers.arxiv_2112_14605.ltl_nextIter_always_one_state_model`: the `○^[k] □p` example
  (including `○○□p` at `k = 2`).
-/

public section

namespace Papers.arxiv_2112_14605

open FirstOrder Language
open scoped FirstOrder

universe u v

/-! ### Propositional Linear-Time Temporal Logic (`LTL`) -/

/-- Formulas of propositional linear-time temporal logic (LTL) with `next` (`○`) and `until` (`U`),
from which `◇` (`eventually`) and `□` (`always`) are defined. -/
inductive LTLFormula (Atom : Type u) : Type u
  /-- Propositional atom. -/
  | atom (p : Atom)
  /-- Logical falsehood. -/
  | false
  /-- Negation. -/
  | not (φ : LTLFormula Atom)
  /-- Disjunction. -/
  | or (φ₁ φ₂ : LTLFormula Atom)
  /-- Next-time operator `○φ`. -/
  | next (φ : LTLFormula Atom)
  /-- Until operator `φ₁ U φ₂`. -/
  | until (φ₁ φ₂ : LTLFormula Atom)
  deriving DecidableEq

namespace LTLFormula

/-- Logical truth `⊤ := ¬⊥`. -/
def true {Atom : Type u} : LTLFormula Atom := .not .false

/-- Conjunction `φ₁ ∧ φ₂ := ¬(¬φ₁ ∨ ¬φ₂)`. -/
def and {Atom : Type u} (φ₁ φ₂ : LTLFormula Atom) : LTLFormula Atom :=
  .not (.or (.not φ₁) (.not φ₂))

/-- Implication `φ₁ → φ₂ := ¬φ₁ ∨ φ₂`. -/
def imp {Atom : Type u} (φ₁ φ₂ : LTLFormula Atom) : LTLFormula Atom :=
  .or (.not φ₁) φ₂

/-- Eventually operator `◇φ := ⊤ U φ`. -/
def eventually {Atom : Type u} (φ : LTLFormula Atom) : LTLFormula Atom :=
  .until .true φ

/-- Always operator `□φ := ¬◇¬φ`. -/
def always {Atom : Type u} (φ : LTLFormula Atom) : LTLFormula Atom :=
  .not (.eventually (.not φ))

/-- `k`-fold next-time operator `○^[k] φ`. -/
def nextIter {Atom : Type u} : ℕ → LTLFormula Atom → LTLFormula Atom
  | 0, φ => φ
  | k + 1, φ => .next (nextIter k φ)

end LTLFormula

/-- Standard `ℕ`-trace semantics for propositional LTL: `LTLSatisfies σ i φ` asserts `σ, i ⊨ φ`. -/
def LTLSatisfies {Atom : Type u} (σ : ℕ → Atom → Prop) : ℕ → LTLFormula Atom → Prop
  | i, .atom p => σ i p
  | _, .false => False
  | i, .not φ => ¬ LTLSatisfies σ i φ
  | i, .or φ₁ φ₂ => LTLSatisfies σ i φ₁ ∨ LTLSatisfies σ i φ₂
  | i, .next φ => LTLSatisfies σ (i + 1) φ
  | i, .until φ₁ φ₂ =>
    ∃ j ≥ i, LTLSatisfies σ j φ₂ ∧ ∀ k, i ≤ k → k < j → LTLSatisfies σ k φ₁

/-- Semantics of `LTLFormula.true`. -/
theorem ltlSatisfies_true {Atom : Type u} (σ : ℕ → Atom → Prop) (i : ℕ) :
    LTLSatisfies σ i .true ↔ True := by
  simp [LTLFormula.true, LTLSatisfies]

/-- Semantics of `LTLFormula.eventually` (`◇φ`). -/
theorem ltlSatisfies_eventually {Atom : Type u} (σ : ℕ → Atom → Prop) (i : ℕ)
    (φ : LTLFormula Atom) :
    LTLSatisfies σ i (.eventually φ) ↔ ∃ j ≥ i, LTLSatisfies σ j φ := by
  simp [LTLFormula.eventually, LTLSatisfies, LTLFormula.true]

/-- Semantics of `LTLFormula.always` (`□φ`). -/
theorem ltlSatisfies_always {Atom : Type u} (σ : ℕ → Atom → Prop) (i : ℕ)
    (φ : LTLFormula Atom) :
    LTLSatisfies σ i (.always φ) ↔ ∀ j ≥ i, LTLSatisfies σ j φ := by
  simp [LTLFormula.always, ltlSatisfies_eventually, LTLSatisfies]

/-- Semantics of `k`-fold next-time `○^[k] φ`. -/
theorem ltlSatisfies_nextIter {Atom : Type u} (σ : ℕ → Atom → Prop) :
    ∀ (k i : ℕ) (φ : LTLFormula Atom),
      LTLSatisfies σ i (.nextIter k φ) ↔ LTLSatisfies σ (i + k) φ
  | 0, i, φ => by simp [LTLFormula.nextIter]
  | k + 1, i, φ => by
    simp only [LTLFormula.nextIter, LTLSatisfies, ltlSatisfies_nextIter σ k (i + 1) φ]
    rw [show i + 1 + k = i + (k + 1) by omega]

/-! ### Finite-State LTL Models and the Finite Model Property (Periodic Lasso Theorem) -/

/-- A finite-state deterministic transition model for propositional LTL: a finite set of states
`State`, initial state `init`, successor map `succ`, and atomic valuation `val`. -/
structure FiniteLTLModel (Atom : Type u) where
  /-- State space. -/
  State : Type
  /-- Finiteness of the state space. -/
  [finite : Finite State]
  /-- Initial state `s₀`. -/
  init : State
  /-- Unary successor transition `S`. -/
  succ : State → State
  /-- Atomic valuation (set of atoms true at each state). -/
  val : State → Set Atom

/-- The `ℕ`-trace obtained by unrolling a `FiniteLTLModel` from `init` via `succ`. -/
def FiniteLTLModel.unroll {Atom : Type u} (M : FiniteLTLModel Atom) : ℕ → Atom → Prop :=
  fun i p => p ∈ M.val (M.succ^[i] M.init)

/-- Finite set of subformulas of an LTL formula. -/
private def ltlSubformulas {Atom : Type u} [DecidableEq Atom] :
    LTLFormula Atom → Finset (LTLFormula Atom)
  | .atom p => {.atom p}
  | .false => {.false}
  | .not φ => insert (.not φ) (ltlSubformulas φ)
  | .or φ₁ φ₂ => insert (.or φ₁ φ₂) (ltlSubformulas φ₁ ∪ ltlSubformulas φ₂)
  | .next φ => insert (.next φ) (ltlSubformulas φ)
  | .until φ₁ φ₂ => insert (.until φ₁ φ₂) (ltlSubformulas φ₁ ∪ ltlSubformulas φ₂)

private theorem mem_ltlSubformulas_self {Atom : Type u} [DecidableEq Atom]
    (φ : LTLFormula Atom) : φ ∈ ltlSubformulas φ := by
  cases φ <;> simp [ltlSubformulas]

private theorem ltlSubformulas_subset_of_mem {Atom : Type u} [DecidableEq Atom] :
    ∀ {φ ψ : LTLFormula Atom}, ψ ∈ ltlSubformulas φ → ltlSubformulas ψ ⊆ ltlSubformulas φ
  | .atom _, ψ, h => by
    simp only [ltlSubformulas, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | .false, ψ, h => by
    simp only [ltlSubformulas, Finset.mem_singleton] at h; subst h; exact Finset.Subset.rfl
  | .not φ, ψ, h => by
    simp only [ltlSubformulas, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact (ltlSubformulas_subset_of_mem hmem).trans (Finset.subset_insert _ _)
  | .or φ₁ φ₂, ψ, h => by
    simp only [ltlSubformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h1 | h2
    · exact Finset.Subset.rfl
    · exact (ltlSubformulas_subset_of_mem h1).trans
        (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ltlSubformulas_subset_of_mem h2).trans
        (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | .next φ, ψ, h => by
    simp only [ltlSubformulas, Finset.mem_insert] at h
    rcases h with rfl | hmem
    · exact Finset.Subset.rfl
    · exact (ltlSubformulas_subset_of_mem hmem).trans (Finset.subset_insert _ _)
  | .until φ₁ φ₂, ψ, h => by
    simp only [ltlSubformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h1 | h2
    · exact Finset.Subset.rfl
    · exact (ltlSubformulas_subset_of_mem h1).trans
        (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ltlSubformulas_subset_of_mem h2).trans
        (Finset.subset_union_right.trans (Finset.subset_insert _ _))

private def lassoFold (t₀ t₁ k : ℕ) : ℕ :=
  if k < t₀ then k else t₀ + (k - t₀) % (t₁ - t₀)

private theorem lassoFold_step {t₀ t₁ : ℕ} (hlt : t₀ < t₁) (k : ℕ) :
    lassoFold t₀ t₁ (k + 1) =
      if lassoFold t₀ t₁ k + 1 = t₁ then t₀ else lassoFold t₀ t₁ k + 1 := by
  dsimp only [lassoFold]
  by_cases hk : k < t₀
  · have hlt1 : k + 1 < t₁ := by omega
    by_cases hk1 : k + 1 < t₀
    · simp only [hk, hk1, ↓reduceIte, show k + 1 ≠ t₁ by omega]
    · have heq : k + 1 = t₀ := by omega
      simp only [hk, heq, lt_irrefl, Nat.sub_self, Nat.zero_mod, Nat.add_zero, ↓reduceIte,
        show t₀ ≠ t₁ by omega]
  · have hnk1 : ¬(k + 1 < t₀) := by omega
    simp only [hk, hnk1, ↓reduceIte]
    set L := t₁ - t₀
    have hL : 0 < L := by omega
    have hmod_lt : (k - t₀) % L < L := Nat.mod_lt _ hL
    have hsub : k + 1 - t₀ = (k - t₀) + 1 := by omega
    rw [hsub]
    by_cases hwrap : t₀ + (k - t₀) % L + 1 = t₁
    · simp only [hwrap, ↓reduceIte]
      have hrem : (k - t₀) % L + 1 = L := by omega
      have hdiv : ((k - t₀) + 1) % L = 0 := by
        rw [Nat.add_mod]
        by_cases h1 : L = 1
        · rw [h1]; simp [Nat.mod_one]
        · rw [Nat.mod_eq_of_lt (by omega : 1 < L), hrem, Nat.mod_self]
      rw [hdiv, Nat.add_zero]
    · simp only [hwrap, ↓reduceIte]
      have hlt' : (k - t₀) % L + 1 < L := by omega
      have hadd : ((k - t₀) + 1) % L = (k - t₀) % L + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega), Nat.mod_eq_of_lt hlt']
      rw [hadd]; omega

private theorem lassoFold_lt {t₀ t₁ : ℕ} (hlt : t₀ < t₁) (k : ℕ) :
    lassoFold t₀ t₁ k < t₁ := by
  dsimp only [lassoFold]
  split_ifs with hk
  · omega
  · have hL : 0 < t₁ - t₀ := by omega
    have := Nat.mod_lt (k - t₀) hL
    omega

private theorem lassoFold_eq_self {t₀ t₁ : ℕ} (hlt : t₀ < t₁) {k : ℕ} (hk : k < t₁) :
    lassoFold t₀ t₁ k = k := by
  dsimp only [lassoFold]
  split_ifs with h
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem lassoFold_add_of_lt {t₀ t₁ : ℕ} (hlt : t₀ < t₁) :
    ∀ {k r : ℕ}, lassoFold t₀ t₁ k + r < t₁ → lassoFold t₀ t₁ (k + r) = lassoFold t₀ t₁ k + r := by
  intro k r hr
  induction r with
  | zero => simp
  | succ r ih =>
    have hr' : lassoFold t₀ t₁ k + r < t₁ := by omega
    have hprev := ih hr'
    rw [show k + (r + 1) = (k + r) + 1 by omega, lassoFold_step hlt (k + r), hprev]
    simp only [show lassoFold t₀ t₁ k + r + 1 ≠ t₁ by omega, ↓reduceIte]
    omega

private theorem lassoFold_add_period {t₀ t₁ : ℕ} {k : ℕ} (hk : t₀ ≤ k) :
    lassoFold t₀ t₁ (k + (t₁ - t₀)) = lassoFold t₀ t₁ k := by
  dsimp only [lassoFold]
  have h1 : ¬(k < t₀) := by omega
  have h2 : ¬(k + (t₁ - t₀) < t₀) := by omega
  simp only [h1, h2, ↓reduceIte]
  rw [show k + (t₁ - t₀) - t₀ = (k - t₀) + (t₁ - t₀) by omega, Nat.add_mod_right]

/-- **Finite Model Property of Propositional LTL (`main.tex:270`)**:
a propositional LTL formula `φ` (with `○`, `□`, `◇`, and full `U`) is satisfiable on an `ℕ`-trace
if and only if it is satisfied by the unrolling of a finite-state lasso model `FiniteLTLModel`. -/
theorem ltl_finite_model_property {Atom : Type u} (φ : LTLFormula Atom) :
    (∃ σ : ℕ → Atom → Prop, LTLSatisfies σ 0 φ) ↔
      ∃ M : FiniteLTLModel Atom, LTLSatisfies M.unroll 0 φ := by
  constructor
  · rintro ⟨σ, hφ⟩
    classical
    let Sub := ltlSubformulas φ
    let typeOf : ℕ → (Sub → Bool) := fun t ψ => decide (LTLSatisfies σ t ψ.1)
    have hfin_noninf : ∃ N₀ : ℕ, ∀ t ≥ N₀, ∀ N : ℕ, ∃ t' ≥ N, typeOf t' = typeOf t := by
      let bad : Finset (Sub → Bool) :=
        Finset.univ.filter fun τ => ¬ ∀ N : ℕ, ∃ t ≥ N, typeOf t = τ
      have hbound : ∀ τ ∈ bad, ∃ B : ℕ, ∀ t ≥ B, typeOf t ≠ τ := by
        intro τ hτ
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
        push Not at hτ
        exact hτ
      let boundOf : (Sub → Bool) → ℕ := fun τ =>
        if h : τ ∈ bad then Classical.choose (hbound τ h) else 0
      refine ⟨bad.sup boundOf, fun t ht N => ?_⟩
      by_contra hnot
      have hmem : typeOf t ∈ bad := by
        simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
        exact fun hall => hnot (hall N)
      have hle : boundOf (typeOf t) ≤ bad.sup boundOf := Finset.le_sup hmem
      have hspec := Classical.choose_spec (hbound (typeOf t) hmem)
      have hlt_bound : Classical.choose (hbound (typeOf t) hmem) ≤ t := by
        have hdef : boundOf (typeOf t) = Classical.choose (hbound (typeOf t) hmem) := by
          dsimp only [boundOf]; simp only [hmem, ↓reduceDIte]
        omega
      exact hspec t hlt_bound rfl
    obtain ⟨t₀, ht₀_inf⟩ := hfin_noninf
    let witOf : LTLFormula Atom → ℕ := fun ψ =>
      match ψ with
      | .until α β =>
        if h : ∃ j ≥ t₀, LTLSatisfies σ j β ∧ ∀ r, t₀ ≤ r → r < j → LTLSatisfies σ r α
        then Classical.choose h
        else 0
      | _ => 0
    let Mbound := max t₀ (Sub.sup witOf) + 1
    obtain ⟨t₁, ht₁_ge, ht₁_type⟩ := ht₀_inf t₀ le_rfl Mbound
    have hlt : t₀ < t₁ := by omega
    let L := t₁ - t₀
    let σ' : ℕ → Atom → Prop := fun k p => σ (lassoFold t₀ t₁ k) p
    have htype_eq : ∀ ψ ∈ Sub, (LTLSatisfies σ t₁ ψ ↔ LTLSatisfies σ t₀ ψ) := by
      intro ψ hψ
      have := congrFun ht₁_type ⟨ψ, hψ⟩
      simpa [typeOf] using this
    have hstep_type : ∀ k, ∀ ψ ∈ Sub,
        (LTLSatisfies σ (lassoFold t₀ t₁ (k + 1)) ψ ↔
          LTLSatisfies σ (lassoFold t₀ t₁ k + 1) ψ) := by
      intro k ψ hψ
      rw [lassoFold_step hlt k]
      split_ifs with hwrap
      · rw [hwrap]; exact (htype_eq ψ hψ).symm
      · exact Iff.rfl
    have hshift : ∀ ψ ∈ Sub, ∀ k : ℕ,
        LTLSatisfies σ' k ψ ↔ LTLSatisfies σ (lassoFold t₀ t₁ k) ψ := by
      intro ψ
      induction ψ with
      | atom p =>
        intro _ k; exact Iff.rfl
      | false =>
        intro _ k; exact Iff.rfl
      | not α ih =>
        intro hmem k
        have hα : α ∈ Sub := ltlSubformulas_subset_of_mem hmem
          (Finset.mem_insert_of_mem (mem_ltlSubformulas_self α))
        simp only [LTLSatisfies, ih hα k]
      | or α β ih1 ih2 =>
        intro hmem k
        have hα : α ∈ Sub := ltlSubformulas_subset_of_mem hmem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_ltlSubformulas_self α)))
        have hβ : β ∈ Sub := ltlSubformulas_subset_of_mem hmem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_ltlSubformulas_self β)))
        simp only [LTLSatisfies, ih1 hα k, ih2 hβ k]
      | next α ih =>
        intro hmem k
        have hα : α ∈ Sub := ltlSubformulas_subset_of_mem hmem
          (Finset.mem_insert_of_mem (mem_ltlSubformulas_self α))
        simp only [LTLSatisfies]
        rw [ih hα (k + 1), hstep_type k α hα]
      | «until» α β ih1 ih2 =>
        intro hmem k
        have hα : α ∈ Sub := ltlSubformulas_subset_of_mem hmem
          (Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_ltlSubformulas_self α)))
        have hβ : β ∈ Sub := ltlSubformulas_subset_of_mem hmem
          (Finset.mem_insert_of_mem (Finset.mem_union_right _ (mem_ltlSubformulas_self β)))
        have hu_lt : lassoFold t₀ t₁ k < t₁ := lassoFold_lt hlt k
        constructor
        · rintro ⟨j', hj'_ge, hj'β, hj'α⟩
          let d := j' - k
          have hj'_eq : k + d = j' := by omega
          by_cases hnowrap : lassoFold t₀ t₁ k + d < t₁
          · refine ⟨lassoFold t₀ t₁ k + d, by omega, ?_, ?_⟩
            · have hfj : lassoFold t₀ t₁ (k + d) = lassoFold t₀ t₁ k + d :=
                lassoFold_add_of_lt hlt hnowrap
              rw [← hfj, hj'_eq]
              exact (ih2 hβ j').mp hj'β
            · intro r hru hrd
              have hfr : lassoFold t₀ t₁ (k + (r - lassoFold t₀ t₁ k)) = r := by
                have h := lassoFold_add_of_lt hlt (k := k) (r := r - lassoFold t₀ t₁ k) (by omega)
                omega
              rw [← hfr]
              exact (ih1 hα _).mp (hj'α (k + (r - lassoFold t₀ t₁ k)) (by omega) (by omega))
          · have hα_seg : ∀ r, lassoFold t₀ t₁ k ≤ r → r < t₁ → LTLSatisfies σ r α := by
              intro r hru hrt
              have hfr : lassoFold t₀ t₁ (k + (r - lassoFold t₀ t₁ k)) = r := by
                have h := lassoFold_add_of_lt hlt (k := k) (r := r - lassoFold t₀ t₁ k) (by omega)
                omega
              rw [← hfr]
              exact (ih1 hα _).mp (hj'α (k + (r - lassoFold t₀ t₁ k)) (by omega) (by omega))
            let k' := k + (t₁ - lassoFold t₀ t₁ k)
            have hk'_le : k' ≤ j' := by omega
            have hfk' : lassoFold t₀ t₁ k' = t₀ := by
              have hprev : lassoFold t₀ t₁ (k + (t₁ - lassoFold t₀ t₁ k - 1)) = t₁ - 1 := by
                have h := lassoFold_add_of_lt hlt (k := k) (r := t₁ - lassoFold t₀ t₁ k - 1)
                  (by omega)
                omega
              rw [show k' = (k + (t₁ - lassoFold t₀ t₁ k - 1)) + 1 by omega,
                lassoFold_step hlt, hprev]
              simp [show t₁ - 1 + 1 = t₁ by omega]
            have hk'_ge : t₀ ≤ k' := by
              by_contra hlt'
              have : lassoFold t₀ t₁ k' = k' := by
                dsimp only [lassoFold]; simp [show k' < t₀ by omega]
              omega
            have hex_d' : ∃ s : ℕ, LTLSatisfies σ' (k' + s) β ∧
                ∀ r < s, LTLSatisfies σ' (k' + r) α :=
              ⟨j' - k', by rw [show k' + (j' - k') = j' by omega]; exact hj'β,
                fun r hr => hj'α (k' + r) (by omega) (by omega)⟩
            let d' := Nat.find hex_d'
            have hd'_spec := Nat.find_spec hex_d'
            have hd'_lt : d' < L := by
              by_contra hge
              have hlt_d' : d' - L < d' := by omega
              have hper : ∀ m, lassoFold t₀ t₁ (k' + L + m) = lassoFold t₀ t₁ (k' + m) :=
                fun m => by
                  rw [show k' + L + m = (k' + m) + (t₁ - t₀) by omega]
                  exact lassoFold_add_period (by omega)
              have hβ' : LTLSatisfies σ' (k' + (d' - L)) β := by
                rw [ih2 hβ, ← hper (d' - L), show k' + L + (d' - L) = k' + d' by omega]
                exact (ih2 hβ _).mp hd'_spec.1
              have hα' : ∀ r < d' - L, LTLSatisfies σ' (k' + r) α :=
                fun r hr => hd'_spec.2 r (by omega)
              exact Nat.find_min hex_d' hlt_d' ⟨hβ', hα'⟩
            have ht0_until : LTLSatisfies σ t₀ (.until α β) := by
              refine ⟨t₀ + d', by omega, ?_, ?_⟩
              · have hf : lassoFold t₀ t₁ (k' + d') = t₀ + d' := by
                  have h := lassoFold_add_of_lt hlt (k := k') (r := d') (by omega)
                  omega
                rw [← hf]
                exact (ih2 hβ _).mp hd'_spec.1
              · intro r hrt0 hrd'
                have hf : lassoFold t₀ t₁ (k' + (r - t₀)) = r := by
                  have h := lassoFold_add_of_lt hlt (k := k') (r := r - t₀) (by omega)
                  omega
                rw [← hf]
                exact (ih1 hα _).mp (hd'_spec.2 (r - t₀) (by omega))
            have ht1_until : LTLSatisfies σ t₁ (.until α β) := (htype_eq _ hmem).mpr ht0_until
            obtain ⟨j₁, hj₁_ge, hj₁β, hj₁α⟩ := ht1_until
            refine ⟨j₁, by omega, hj₁β, fun r hru hrj => ?_⟩
            by_cases hrt1 : r < t₁
            · exact hα_seg r hru hrt1
            · exact hj₁α r (by omega) hrj
        · rintro ⟨j, hj_ge, hjβ, hjα⟩
          by_cases hjt1 : j < t₁
          · let d := j - lassoFold t₀ t₁ k
            refine ⟨k + d, by omega, ?_, ?_⟩
            · rw [ih2 hβ]
              have hf : lassoFold t₀ t₁ (k + d) = j := by
                have h := lassoFold_add_of_lt hlt (k := k) (r := d) (by omega)
                omega
              rwa [hf]
            · intro m hkm hmd
              rw [ih1 hα]
              have hf : lassoFold t₀ t₁ (k + (m - k)) = lassoFold t₀ t₁ k + (m - k) :=
                lassoFold_add_of_lt hlt (by omega)
              rw [show m = k + (m - k) by omega, hf]
              exact hjα (lassoFold t₀ t₁ k + (m - k)) (by omega) (by omega)
          · have ht1_until : LTLSatisfies σ t₁ (.until α β) :=
              ⟨j, by omega, hjβ, fun r hr1 hrj => hjα r (by omega) hrj⟩
            have ht0_until : ∃ j ≥ t₀, LTLSatisfies σ j β ∧
                ∀ r, t₀ ≤ r → r < j → LTLSatisfies σ r α := (htype_eq _ hmem).mp ht1_until
            let j₀ := Classical.choose ht0_until
            have hj₀_spec := Classical.choose_spec ht0_until
            have hj₀_le : j₀ ≤ Sub.sup witOf := by
              have hle := Finset.le_sup (f := witOf) hmem
              have hdef : witOf (.until α β) = j₀ := by
                dsimp only [witOf]; simp only [ht0_until, ↓reduceDIte]; rfl
              omega
            have hj₀_lt : j₀ < t₁ := by omega
            let k' := k + (t₁ - lassoFold t₀ t₁ k)
            have hfk' : lassoFold t₀ t₁ k' = t₀ := by
              have hprev : lassoFold t₀ t₁ (k + (t₁ - lassoFold t₀ t₁ k - 1)) = t₁ - 1 := by
                have h := lassoFold_add_of_lt hlt (k := k) (r := t₁ - lassoFold t₀ t₁ k - 1)
                  (by omega)
                omega
              rw [show k' = (k + (t₁ - lassoFold t₀ t₁ k - 1)) + 1 by omega,
                lassoFold_step hlt, hprev]
              simp [show t₁ - 1 + 1 = t₁ by omega]
            refine ⟨k' + (j₀ - t₀), by omega, ?_, ?_⟩
            · rw [ih2 hβ]
              have hf : lassoFold t₀ t₁ (k' + (j₀ - t₀)) = j₀ := by
                have h := lassoFold_add_of_lt hlt (k := k') (r := j₀ - t₀) (by omega)
                omega
              rw [hf]
              exact hj₀_spec.2.1
            · intro m hkm hmj
              rw [ih1 hα]
              by_cases hmk' : m < k'
              · have hf : lassoFold t₀ t₁ (k + (m - k)) = lassoFold t₀ t₁ k + (m - k) :=
                  lassoFold_add_of_lt hlt (by omega)
                rw [show m = k + (m - k) by omega, hf]
                exact hjα (lassoFold t₀ t₁ k + (m - k)) (by omega) (by omega)
              · have hf : lassoFold t₀ t₁ (k' + (m - k')) = t₀ + (m - k') := by
                  have h := lassoFold_add_of_lt hlt (k := k') (r := m - k') (by omega)
                  omega
                rw [show m = k' + (m - k') by omega, hf]
                exact hj₀_spec.2.2 (t₀ + (m - k')) (by omega) (by omega)
    let M : FiniteLTLModel Atom :=
      { State := Fin t₁
        init := ⟨0, by omega⟩
        succ := fun s => if h : s.1 + 1 < t₁ then ⟨s.1 + 1, h⟩ else ⟨t₀, hlt⟩
        val := fun s => {p | σ s.1 p} }
    have hiter : ∀ k : ℕ, (M.succ^[k] M.init).1 = lassoFold t₀ t₁ k := by
      intro k
      induction k with
      | zero =>
        simp only [Function.iterate_zero, id_eq, M]
        have h0 : lassoFold t₀ t₁ 0 = 0 := lassoFold_eq_self hlt (by omega)
        exact h0.symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', lassoFold_step hlt k]
        dsimp only [M] at ih ⊢
        rw [ih]
        have hlt_f : lassoFold t₀ t₁ k < t₁ := lassoFold_lt hlt k
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl
        · omega
    have hunroll : M.unroll = σ' := by
      funext k p
      dsimp only [FiniteLTLModel.unroll, σ', M]
      rw [hiter k]
      rfl
    refine ⟨M, ?_⟩
    rw [hunroll, hshift φ (mem_ltlSubformulas_self φ) 0, lassoFold_eq_self hlt (by omega)]
    exact hφ
  · rintro ⟨M, hM⟩
    exact ⟨M.unroll, hM⟩

/-! ### First-Order `(R, S)`-Translation of LTL (`main.tex:270-279`) -/

/-- Relation symbols for the first-order LTL correspondence language: binary accessibility `R`
and unary propositional predicates `P_a`. -/
inductive LTLRel (Atom : Type u) : ℕ → Type u
  /-- Binary reachability relation `R`. -/
  | reach : LTLRel Atom 2
  /-- Unary propositional predicate `P_a`. -/
  | prop (a : Atom) : LTLRel Atom 1

/-- Function symbols for the first-order LTL correspondence language: unary successor `S`. -/
inductive LTLFunc : ℕ → Type
  /-- Unary next-time successor function `S`. -/
  | succ : LTLFunc 1

/-- The first-order `(R, S)`-language for propositional LTL (`main.tex:272`). -/
@[expose]
def ltlFOLanguage (Atom : Type u) : Language.{0, u} where
  Functions := LTLFunc
  Relations := LTLRel Atom

/-- Predicate identifying the `○`/`□`/`◇` LTL fragment translated directly by `(R, S)`. -/
inductive LTLModalFragment {Atom : Type u} : LTLFormula Atom → Prop
  | atom (p : Atom) : LTLModalFragment (.atom p)
  | false : LTLModalFragment .false
  | not {φ} : LTLModalFragment φ → LTLModalFragment (.not φ)
  | or {φ₁ φ₂} : LTLModalFragment φ₁ → LTLModalFragment φ₂ → LTLModalFragment (.or φ₁ φ₂)
  | next {φ} : LTLModalFragment φ → LTLModalFragment (.next φ)
  | eventually {φ} : LTLModalFragment φ → LTLModalFragment (.eventually φ)

/-- Application of the unary successor term `S(t)` in `ltlFOLanguage Atom`. -/
def ltlSuccTerm {Atom : Type u} {n : ℕ} (t : (ltlFOLanguage Atom).Term (Empty ⊕ Fin n)) :
    (ltlFOLanguage Atom).Term (Empty ⊕ Fin n) :=
  Term.func LTLFunc.succ ![t]

/-- Atomic reachability formula `R(t₁, t₂)` in `ltlFOLanguage Atom`. -/
def ltlReachAtom {Atom : Type u} {n : ℕ}
    (t₁ t₂ : (ltlFOLanguage Atom).Term (Empty ⊕ Fin n)) :
    (ltlFOLanguage Atom).BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := ltlFOLanguage Atom) LTLRel.reach t₁ t₂

/-- Atomic predicate formula `P_a(t)` in `ltlFOLanguage Atom`. -/
def ltlPropAtom {Atom : Type u} {n : ℕ} (a : Atom)
    (t : (ltlFOLanguage Atom).Term (Empty ⊕ Fin n)) :
    (ltlFOLanguage Atom).BoundedFormula Empty n :=
  Relations.boundedFormula₁ (L := ltlFOLanguage Atom) (LTLRel.prop a) t

/-- First-order `(R, S)`-translation of the `○`/`□`/`◇` LTL fragment (`main.tex:272`). -/
def ltlFOTranslation {Atom : Type u} {n : ℕ} :
    (φ : LTLFormula Atom) → (ltlFOLanguage Atom).Term (Empty ⊕ Fin n) →
      (ltlFOLanguage Atom).BoundedFormula Empty n
  | .atom p, t => ltlPropAtom p t
  | .false, _ => ⊥
  | .not φ, t => ∼(ltlFOTranslation φ t)
  | .or φ₁ φ₂, t => (ltlFOTranslation φ₁ t) ⊔ (ltlFOTranslation φ₂ t)
  | .next φ, t => ltlFOTranslation φ (ltlSuccTerm t)
  | .until (.not .false) φ, t =>
    ∃' (ltlReachAtom (Term.relabel (Sum.map id Fin.castSucc) t) &(Fin.last n) ⊓
      ltlFOTranslation φ &(Fin.last n))
  | .until _ _, _ => ⊥

/-- First-order axiom `∀ x, R(x, x)` (reflexivity of `R`). -/
def axLTLRefl (Atom : Type u) : (ltlFOLanguage Atom).Sentence :=
  ∀' ltlReachAtom &0 &0

/-- First-order axiom `∀ x y z, R(x, y) ∧ R(y, z) → R(x, z)` (transitivity of `R`). -/
def axLTLTrans (Atom : Type u) : (ltlFOLanguage Atom).Sentence :=
  ∀' ∀' ∀' ((ltlReachAtom &0 &1 ⊓ ltlReachAtom &1 &2) ⟹ ltlReachAtom &0 &2)

/-- First-order axiom `∀ x, R(x, S(x))` (`main.tex:272`). -/
def axLTLSucc (Atom : Type u) : (ltlFOLanguage Atom).Sentence :=
  ∀' ltlReachAtom &0 (ltlSuccTerm &0)

/-- The first-order `(R, S)`-axiom theory `{R refl, R trans, ∀ x, R(x, S(x))}` (`main.tex:272`). -/
def axLTL (Atom : Type u) : (ltlFOLanguage Atom).Theory :=
  {axLTLRefl Atom, axLTLTrans Atom, axLTLSucc Atom}

/-- Construct an `ltlFOLanguage Atom`-structure from `(S, R, val)`. -/
@[instance_reducible]
def mkLTLStructure {M : Type v} {Atom : Type u}
    (S : M → M) (R : M → M → Prop) (val : M → Atom → Prop) :
    (ltlFOLanguage Atom).Structure M where
  funMap
    | .succ, v => S (v 0)
  RelMap
    | .reach, v => R (v 0) (v 1)
    | .prop a, v => val (v 0) a

/-- Helper verifying when `mkLTLStructure S R val` models `axLTL Atom`. -/
theorem mkLTLStructure_models_axLTL {M : Type v} {Atom : Type u}
    (S : M → M) (R : M → M → Prop) (val : M → Atom → Prop)
    (hrefl : ∀ x, R x x) (htrans : ∀ x y z, R x y → R y z → R x z)
    (hsucc : ∀ x, R x (S x)) :
    let _ : (ltlFOLanguage Atom).Structure M := mkLTLStructure S R val
    M ⊨ axLTL Atom := by
  intro _
  rw [Theory.model_iff]
  intro φ hφ
  simp only [axLTL, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl
  · simp only [axLTLRefl, ltlReachAtom, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all]
    intro a
    exact hrefl a
  · simp only [axLTLTrans, ltlReachAtom, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf]
    intro a b c ⟨h1, h2⟩
    exact htrans a b c h1 h2
  · simp only [axLTLSucc, ltlReachAtom, ltlSuccTerm, Sentence.Realize, Formula.Realize,
      BoundedFormula.realize_all]
    intro a
    exact hsucc a

/-- **Orbit-Unrolling Correspondence (`main.tex:270`)**: in any `(R, S)`-structure where `R` agrees
with reachability along `S` on the orbit of `s₀`, first-order satisfaction of `ltlFOTranslation φ`
coincides with LTL satisfaction on the unrolled `ℕ`-trace `i ↦ val (S^[i] s₀)`. -/
theorem ltl_fo_model_unroll_iff {M : Type v} {Atom : Type u}
    (S : M → M) (R : M → M → Prop) (val : M → Atom → Prop) (s₀ : M)
    (horbit : ∀ (i : ℕ) (y : M), R (S^[i] s₀) y ↔ ∃ k : ℕ, S^[i + k] s₀ = y)
    {φ : LTLFormula Atom} (hfrag : LTLModalFragment φ) :
    let _ : (ltlFOLanguage Atom).Structure M := mkLTLStructure S R val
    ∀ {n : ℕ} (t : (ltlFOLanguage Atom).Term (Empty ⊕ Fin n)) (xs : Fin n → M) (i : ℕ),
      t.realize (Sum.elim Empty.elim xs) = S^[i] s₀ →
      ((ltlFOTranslation φ t).Realize Empty.elim xs ↔
        LTLSatisfies (fun j a => val (S^[j] s₀) a) i φ) := by
  intro _
  induction hfrag with
  | atom p =>
    intro n t xs i ht
    change val (t.realize (Sum.elim Empty.elim xs)) p ↔ val (S^[i] s₀) p
    rw [ht]
  | false =>
    intro n t xs i _
    simp [ltlFOTranslation, LTLSatisfies]
  | not _ ih =>
    intro n t xs i ht
    simp only [ltlFOTranslation, BoundedFormula.realize_not, LTLSatisfies, ih t xs i ht]
  | or _ _ ih1 ih2 =>
    intro n t xs i ht
    simp only [ltlFOTranslation, BoundedFormula.realize_sup, LTLSatisfies,
      ih1 t xs i ht, ih2 t xs i ht]
  | next _ ih =>
    intro n t xs i ht
    simp only [ltlFOTranslation, LTLSatisfies]
    refine ih (ltlSuccTerm t) xs (i + 1) ?_
    simp only [ltlSuccTerm, Function.iterate_succ_apply']
    change S (t.realize (Sum.elim Empty.elim xs)) = S (S^[i] s₀)
    rw [ht]
  | eventually _ ih =>
    intro n t xs i ht
    rw [ltlSatisfies_eventually]
    simp only [LTLFormula.eventually, LTLFormula.true, ltlFOTranslation, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, ltlReachAtom]
    have hrelabel : ∀ y : M,
        Term.realize (Sum.elim Empty.elim (Fin.snoc xs y))
          (Term.relabel (Sum.map id Fin.castSucc) t) =
          Term.realize (Sum.elim Empty.elim xs) t := fun y => by
      rw [Term.realize_relabel]
      congr 1; funext x; cases x with | inl e => exact e.elim | inr j => simp
    constructor
    · rintro ⟨y, hRy, hyφ⟩
      have hRy' : R (S^[i] s₀) y := by
        change R (Term.realize (Sum.elim Empty.elim (Fin.snoc xs y))
          (Term.relabel (Sum.map id Fin.castSucc) t))
          (Fin.snoc (α := fun _ => M) xs y (Fin.last n)) at hRy
        rwa [hrelabel y, ht, Fin.snoc_last] at hRy
      obtain ⟨k, rfl⟩ := (horbit i y).mp hRy'
      refine ⟨i + k, by omega, ?_⟩
      exact (ih &(Fin.last n) (Fin.snoc xs (S^[i + k] s₀)) (i + k) (by simp)).mp hyφ
    · rintro ⟨j, hji, hjφ⟩
      refine ⟨S^[j] s₀, ?_, ?_⟩
      · have hR : R (S^[i] s₀) (S^[j] s₀) := (horbit i _).mpr ⟨j - i, by
          rw [show i + (j - i) = j by omega]⟩
        change R (Term.realize (Sum.elim Empty.elim (Fin.snoc xs (S^[j] s₀)))
          (Term.relabel (Sum.map id Fin.castSucc) t))
          (Fin.snoc (α := fun _ => M) xs (S^[j] s₀) (Fin.last n))
        rwa [hrelabel (S^[j] s₀), ht, Fin.snoc_last]
      · exact (ih &(Fin.last n) (Fin.snoc xs (S^[j] s₀)) j (by simp)).mpr hjφ

/-- **Soundness of the `(R, S)`-Translation on `ℕ` (`main.tex:272`)**: the canonical `ℕ` structure
`(S = · + 1, R = · ≤ ·)` models `axLTL` and realizes `ltlFOTranslation φ` iff `LTLSatisfies σ`. -/
theorem ltl_fo_translation_sound {Atom : Type u} (σ : ℕ → Atom → Prop)
    {φ : LTLFormula Atom} (hfrag : LTLModalFragment φ) :
    let _ : (ltlFOLanguage Atom).Structure ℕ := mkLTLStructure (· + 1) (· ≤ ·) σ
    (ℕ ⊨ axLTL Atom) ∧
    ∀ i : ℕ, ((ltlFOTranslation φ (&0 : (ltlFOLanguage Atom).Term (Empty ⊕ Fin 1))).Realize
      Empty.elim ![i] ↔ LTLSatisfies σ i φ) := by
  intro _
  refine ⟨mkLTLStructure_models_axLTL _ _ _ (fun _ => le_rfl) (fun _ _ _ => le_trans)
    (fun x => by omega), fun i => ?_⟩
  have horb : ∀ (j y : ℕ), ((· + 1)^[j] 0) ≤ y ↔ ∃ k, ((· + 1)^[j + k] 0) = y := by
    intro j y
    have hiter : ∀ n, ((· + 1)^[n] 0) = n := fun n => by
      induction n with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
    simp only [hiter]
    exact ⟨fun h => ⟨y - j, by omega⟩, fun ⟨k, hk⟩ => by omega⟩
  have h := ltl_fo_model_unroll_iff (· + 1) (· ≤ ·) σ 0 horb hfrag
    (&0 : (ltlFOLanguage Atom).Term (Empty ⊕ Fin 1)) ![i] i (by
      have hiter : ((· + 1)^[i] 0) = i := by
        induction i with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
      simp [hiter])
  have htr : (fun j a => σ ((· + 1)^[j] 0) a) = σ := by
    funext j a
    have hiter : ((· + 1)^[j] 0) = j := by
      induction j with | zero => rfl | succ n ih => simp [Function.iterate_succ_apply', ih]
    rw [hiter]
  rwa [htr] at h

/-- **Why FO Models Must Be Checked for LTL Translatability (`main.tex:270`)**:
there exists a 2-state FO model of `axLTL` satisfying `ltlFOTranslation (◇p)` at state `0` whose
unrolled `S`-orbit `(S^[i] 0 = 0)` falsifies `◇p`. -/
theorem ltl_fo_nonstandard_model_warning {Atom : Type u} (p : Atom) :
    let S : Fin 2 → Fin 2 := id
    let R : Fin 2 → Fin 2 → Prop := fun _ _ => True
    let val : Fin 2 → Atom → Prop := fun s _ => s = 1
    let _ : (ltlFOLanguage Atom).Structure (Fin 2) := mkLTLStructure S R val
    (Fin 2 ⊨ axLTL Atom) ∧
    ((ltlFOTranslation (.eventually (.atom p))
      (&0 : (ltlFOLanguage Atom).Term (Empty ⊕ Fin 1))).Realize Empty.elim ![(0 : Fin 2)]) ∧
    ¬ LTLSatisfies (fun i a => val (S^[i] 0) a) 0 (.eventually (.atom p)) := by
  intro S R val _
  refine ⟨mkLTLStructure_models_axLTL S R val (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ => trivial), ?_, ?_⟩
  · simp only [LTLFormula.eventually, LTLFormula.true, ltlFOTranslation, BoundedFormula.realize_ex,
      BoundedFormula.realize_inf, ltlReachAtom, ltlPropAtom]
    exact ⟨1, trivial, rfl⟩
  · rw [ltlSatisfies_eventually]
    rintro ⟨j, _, hj⟩
    simp only [LTLSatisfies, S, Function.iterate_id, id_eq, val] at hj
    exact absurd hj (by decide)

/-! ### Section 4 Example: `○^[k] □p` (`○○□p` for `k = 2`), Tableau vs. Translation Models -/

private theorem ltlModalFragment_always {Atom : Type u} {φ : LTLFormula Atom}
    (h : LTLModalFragment φ) : LTLModalFragment (.always φ) :=
  .not (.eventually (.not h))

private theorem ltlModalFragment_nextIter {Atom : Type u} {φ : LTLFormula Atom}
    (h : LTLModalFragment φ) : ∀ k : ℕ, LTLModalFragment (.nextIter k φ)
  | 0 => h
  | k + 1 => .next (ltlModalFragment_nextIter h k)

/-- **Section 4 Tableau Model for `○^[k] □p` (`main.tex:274-276`)**:
for every `k : ℕ` (including `k = 2` for `○○□p`), the `(k + 1)`-state tableau lasso model
`{0, ..., k}` with `S(i) = min (i + 1) k`, `R(i, j) ↔ i ≤ j`, and any valuation making `p` true
at state `k` models `axLTL`, satisfies the orbit-unrolling condition, and satisfies `○^[k] □p`
(both in FO translation and in its unrolled `ℕ`-trace). -/
theorem ltl_nextIter_always_tableau_model {Atom : Type u} (p : Atom) (k : ℕ)
    (val : Fin (k + 1) → Atom → Prop) (hpk : val ⟨k, Nat.lt_succ_self k⟩ p) :
    let S : Fin (k + 1) → Fin (k + 1) := fun s =>
      if h : s.1 + 1 < k + 1 then ⟨s.1 + 1, h⟩ else ⟨k, Nat.lt_succ_self k⟩
    let R : Fin (k + 1) → Fin (k + 1) → Prop := fun s t => s.1 ≤ t.1
    let _ : (ltlFOLanguage Atom).Structure (Fin (k + 1)) := mkLTLStructure S R val
    (Fin (k + 1) ⊨ axLTL Atom) ∧
    (∀ (i : ℕ) (y : Fin (k + 1)), R (S^[i] ⟨0, Nat.zero_lt_succ k⟩) y ↔
      ∃ m : ℕ, S^[i + m] ⟨0, Nat.zero_lt_succ k⟩ = y) ∧
    ((ltlFOTranslation (.nextIter k (.always (.atom p)))
      (&0 : (ltlFOLanguage Atom).Term (Empty ⊕ Fin 1))).Realize
      Empty.elim ![(⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))]) ∧
    LTLSatisfies (fun i a => val (S^[i] ⟨0, Nat.zero_lt_succ k⟩) a) 0
      (.nextIter k (.always (.atom p))) := by
  intro S R _
  have hS_val : ∀ (n : ℕ), (S^[n] ⟨0, Nat.zero_lt_succ k⟩).1 = min n k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      dsimp only [S]
      rw [ih]
      split_ifs with h
      · dsimp only; omega
      · dsimp only; omega
  have hax : Fin (k + 1) ⊨ axLTL Atom := by
    refine mkLTLStructure_models_axLTL S R val (fun _ => le_rfl) (fun _ _ _ => le_trans) fun s => ?_
    dsimp only [R, S]
    split_ifs with h
    · dsimp only; omega
    · dsimp only; omega
  have horb : ∀ (i : ℕ) (y : Fin (k + 1)), R (S^[i] ⟨0, Nat.zero_lt_succ k⟩) y ↔
      ∃ m : ℕ, S^[i + m] ⟨0, Nat.zero_lt_succ k⟩ = y := by
    intro i y
    dsimp only [R]
    rw [hS_val i]
    constructor
    · intro hle
      refine ⟨y.1 - min i k, Fin.ext ?_⟩
      rw [hS_val]
      omega
    · rintro ⟨m, rfl⟩
      rw [hS_val]
      omega
  have hltl : LTLSatisfies (fun i a => val (S^[i] ⟨0, Nat.zero_lt_succ k⟩) a) 0
      (.nextIter k (.always (.atom p))) := by
    rw [ltlSatisfies_nextIter, zero_add, ltlSatisfies_always]
    intro j hjk
    have heq : S^[j] ⟨0, Nat.zero_lt_succ k⟩ = ⟨k, Nat.lt_succ_self k⟩ :=
      Fin.ext (by rw [hS_val j]; dsimp only; omega)
    dsimp only [LTLSatisfies]
    rw [heq]
    exact hpk
  have hfrag : LTLModalFragment (.nextIter k (.always (.atom p))) :=
    ltlModalFragment_nextIter (ltlModalFragment_always (.atom p)) k
  have hfo := (ltl_fo_model_unroll_iff S R val ⟨0, Nat.zero_lt_succ k⟩ horb hfrag
    (&0 : (ltlFOLanguage Atom).Term (Empty ⊕ Fin 1))
    ![(⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1))] 0 rfl).mpr hltl
  exact ⟨hax, horb, hfo, hltl⟩

/-- **Section 4 1-State FO Translation Model for `○^[k] □p` (`main.tex:277-278`)**:
for every `k : ℕ` (including `k = 2` for `○○□p`), the translation method produces a `1`-state
model `{s₀}` with `S(s₀) = s₀`, `R(s₀, s₀) = True`, and `p(s₀) = True`, which models `axLTL`,
satisfies the orbit-unrolling condition, and satisfies `○^[k] □p`. -/
theorem ltl_nextIter_always_one_state_model {Atom : Type u} (p : Atom) (k : ℕ) :
    let S : Unit → Unit := fun _ => ()
    let R : Unit → Unit → Prop := fun _ _ => True
    let val : Unit → Atom → Prop := fun _ _ => True
    let _ : (ltlFOLanguage Atom).Structure Unit := mkLTLStructure S R val
    (Unit ⊨ axLTL Atom) ∧
    (∀ (i : ℕ) (y : Unit), R (S^[i] ()) y ↔ ∃ m : ℕ, S^[i + m] () = y) ∧
    ((ltlFOTranslation (.nextIter k (.always (.atom p)))
      (&0 : (ltlFOLanguage Atom).Term (Empty ⊕ Fin 1))).Realize Empty.elim ![()]) ∧
    LTLSatisfies (fun i a => val (S^[i] ()) a) 0 (.nextIter k (.always (.atom p))) := by
  intro S R val _
  have hax : Unit ⊨ axLTL Atom :=
    mkLTLStructure_models_axLTL S R val (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun _ => trivial)
  have horb : ∀ (i : ℕ) (y : Unit), R (S^[i] ()) y ↔ ∃ m : ℕ, S^[i + m] () = y := by
    intro i y; cases y; exact ⟨fun _ => ⟨0, rfl⟩, fun _ => trivial⟩
  have hltl : LTLSatisfies (fun i a => val (S^[i] ()) a) 0 (.nextIter k (.always (.atom p))) := by
    rw [ltlSatisfies_nextIter, zero_add, ltlSatisfies_always]
    intro _ _; trivial
  have hfrag : LTLModalFragment (.nextIter k (.always (.atom p))) :=
    ltlModalFragment_nextIter (ltlModalFragment_always (.atom p)) k
  have hfo := (ltl_fo_model_unroll_iff S R val () horb hfrag
    (&0 : (ltlFOLanguage Atom).Term (Empty ⊕ Fin 1)) ![()] 0 rfl).mpr hltl
  exact ⟨hax, horb, hfo, hltl⟩

/-- Specialization of the Section 4 comparison to `○○□p` (`k = 2`, `main.tex:274-278`):
3-state tableau model vs. 1-state FO translation model. -/
theorem ltl_next_next_always_three_vs_one {Atom : Type u} (p : Atom) :
    (∃ M : FiniteLTLModel Atom,
      M.State = Fin 3 ∧ LTLSatisfies M.unroll 0 (.next (.next (.always (.atom p))))) ∧
    (∃ M : FiniteLTLModel Atom,
      M.State = Unit ∧ LTLSatisfies M.unroll 0 (.next (.next (.always (.atom p))))) := by
  constructor
  · have h3 := ltl_nextIter_always_tableau_model p 2 (fun s _ => s = 2) rfl
    refine ⟨{
      State := Fin 3
      init := ⟨0, by omega⟩
      succ := fun s => if h : s.1 + 1 < 3 then ⟨s.1 + 1, h⟩ else ⟨2, by omega⟩
      val := fun s => {_a | s = 2} }, rfl, h3.2.2.2⟩
  · have h1 := ltl_nextIter_always_one_state_model p 2
    refine ⟨{
      State := Unit
      init := ()
      succ := fun _ => ()
      val := fun _ => Set.univ }, rfl, h1.2.2.2⟩

end Papers.arxiv_2112_14605
