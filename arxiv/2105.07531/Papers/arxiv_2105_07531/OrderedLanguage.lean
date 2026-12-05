module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Part, Neil Thapen, Iddo Tzameret,
   "First-Order Reasoning and Efficient Semi-Algebraic Proofs", arXiv:2105.07531,
   https://arxiv.org/abs/2105.07531, DOI: https://doi.org/10.1016/j.apal.2024.103496. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07531.TranslationEquivalence

/-!
# Ordered Two-Sorted Language $\mathcal{L}_\ge$, Formula Class $\Phi_\ge$ & Semantics (§9.1)

This module formalizes the ordered two-sorted first-order language $\mathcal{L}_\ge$, its
syntactic embedding `embedFormula` from $\mathcal{L}_=^{\mathbb{R}}$, the inductive formula class
$\Phi_\ge$ (`FormulaGe.IsIndSoS`), and standard ordered semantics `SatisfiesStdGe` /
`TrueInBackgroundGe` from Section 9.1 (`sec:tsos_strong`, lines 3180--3207 of
`BA-SoS-full-version.tex`) of `arXiv:2105.07531`. All results are proved under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_2105_07531.FormulaGe`: formulas of $\mathcal{L}_\ge$.
* `Papers.arxiv_2105_07531.FormulaGe.IsIndSoS`: inductive formula class $\Phi_\ge$.
* `Papers.arxiv_2105_07531.embedFormula`: syntactic embedding $\mathcal{L}_=^{\mathbb{R}}
  \hookrightarrow \mathcal{L}_\ge$.
* `Papers.arxiv_2105_07531.SatisfiesStdGe`, `Papers.arxiv_2105_07531.TrueInBackgroundGe`:
  standard ordered semantics and background truth in $\mathcal{L}_\ge$.

## Main results

* `Papers.arxiv_2105_07531.satisfiesStdGe_embedFormula`: compatibility of `embedFormula` with
  standard semantics.
* `Papers.arxiv_2105_07531.satisfiesGeAt_openInd`,
  `Papers.arxiv_2105_07531.satisfiesGeAt_openRing`,
  `Papers.arxiv_2105_07531.satisfiesGeAt_closeInd`,
  `Papers.arxiv_2105_07531.satisfiesGeAt_closeRing`: locally nameless semantic substitution
  lemmas for $\mathcal{L}_\ge$.
-/

public section

namespace Papers.arxiv_2105_07531

/-! ### 1. Language $\mathcal{L}_\ge$, Embedding `embedFormula`, Semantics & $\Phi_\ge$ -/

/-- Formulas of the two-sorted language $\mathcal{L}_\ge$ obtained from $\mathcal{L}_=^{\mathbb{R}}$
by adding the binary ring-ordering relation symbol $\ge$ (`BA-SoS-full-version.tex:3180-3182`). -/
inductive FormulaGe : Type where
  | eqInd (s₁ s₂ : IndTerm) : FormulaGe
  | eqRing (t₁ t₂ : RingTerm ℝ) : FormulaGe
  | geRing (t₁ t₂ : RingTerm ℝ) : FormulaGe
  | not (φ : FormulaGe) : FormulaGe
  | or (φ ψ : FormulaGe) : FormulaGe
  | and (φ ψ : FormulaGe) : FormulaGe
  | forallInd (v_hint : ℕ) (body : FormulaGe) : FormulaGe
  | existsInd (v_hint : ℕ) (body : FormulaGe) : FormulaGe
  | forallRing (y_hint : ℕ) (body : FormulaGe) : FormulaGe
  | existsRing (y_hint : ℕ) (body : FormulaGe) : FormulaGe

namespace FormulaGe

/-- Material implication `φ ⊃ ψ` (`(¬φ) ∨ ψ`) in $\mathcal{L}_\ge$. -/
@[expose] def imp (φ ψ : FormulaGe) : FormulaGe :=
  φ.not.or ψ

/-- Bi-implication `φ ↔ ψ` in $\mathcal{L}_\ge$. -/
@[expose] def iff (φ ψ : FormulaGe) : FormulaGe :=
  (φ.imp ψ).and (ψ.imp φ)

/-- Index strict inequality `s₁ < s₂` in $\mathcal{L}_\ge$. -/
@[expose] def ltInd (s₁ s₂ : IndTerm) : FormulaGe :=
  .eqInd (.ltChar s₁ s₂) .one

/-- Index non-strict inequality `s₁ ≤ s₂` in $\mathcal{L}_\ge$. -/
@[expose] def leInd (s₁ s₂ : IndTerm) : FormulaGe :=
  ltInd s₁ (.succ s₂)

/-- Logical truth `0 =_ind 0` in $\mathcal{L}_\ge$. -/
@[expose] def verum : FormulaGe :=
  .eqInd .zero .zero

/-- Logical falsehood `¬(0 =_ind 0)` in $\mathcal{L}_\ge$. -/
@[expose] def falsum : FormulaGe :=
  verum.not

/-- Iterated implication from a context list `Γ` (`Γ = [ψ₁, …, ψₖ]` folds to
`ψₖ ⊃ … ⊃ ψ₁ ⊃ φ`, matching `Formula.ctxImp`). -/
@[expose] def ctxImp : List FormulaGe → FormulaGe → FormulaGe
  | [], φ => φ
  | ψ :: Γ, φ => ctxImp Γ (ψ.imp φ)

/-- Local closure of an $\mathcal{L}_\ge$ formula below depths `(di, dr)`. -/
@[expose] def IsLCAt (di dr : ℕ) : FormulaGe → Prop
  | .eqInd s₁ s₂ => s₁.IsLCAt di ∧ s₂.IsLCAt di
  | .eqRing t₁ t₂ | .geRing t₁ t₂ => t₁.IsLCAt di dr ∧ t₂.IsLCAt di dr
  | .not φ => φ.IsLCAt di dr
  | .or φ ψ | .and φ ψ => φ.IsLCAt di dr ∧ ψ.IsLCAt di dr
  | .forallInd _ body | .existsInd _ body => body.IsLCAt (di + 1) dr
  | .forallRing _ body | .existsRing _ body => body.IsLCAt di (dr + 1)

/-- Locally closed $\mathcal{L}_\ge$ formula (`IsLCAt 0 0`). -/
abbrev IsLC (φ : FormulaGe) : Prop :=
  φ.IsLCAt 0 0

/-- Open bound index variable `k` with `u` in a `FormulaGe`. -/
@[expose] def openInd : FormulaGe → ℕ → IndTerm → FormulaGe
  | .eqInd s₁ s₂, k, u => .eqInd (s₁.openInd k u) (s₂.openInd k u)
  | .eqRing t₁ t₂, k, u => .eqRing (t₁.openInd k u) (t₂.openInd k u)
  | .geRing t₁ t₂, k, u => .geRing (t₁.openInd k u) (t₂.openInd k u)
  | .not φ, k, u => .not (φ.openInd k u)
  | .or φ ψ, k, u => .or (φ.openInd k u) (ψ.openInd k u)
  | .and φ ψ, k, u => .and (φ.openInd k u) (ψ.openInd k u)
  | .forallInd v body, k, u => .forallInd v (body.openInd (k + 1) u)
  | .existsInd v body, k, u => .existsInd v (body.openInd (k + 1) u)
  | .forallRing y body, k, u => .forallRing y (body.openInd k u)
  | .existsRing y body, k, u => .existsRing y (body.openInd k u)

/-- Open bound ring variable `k` with `r` in a `FormulaGe`. -/
@[expose] def openRing : FormulaGe → ℕ → RingTerm ℝ → FormulaGe
  | .eqInd s₁ s₂, _, _ => .eqInd s₁ s₂
  | .eqRing t₁ t₂, k, r => .eqRing (t₁.openRing k r) (t₂.openRing k r)
  | .geRing t₁ t₂, k, r => .geRing (t₁.openRing k r) (t₂.openRing k r)
  | .not φ, k, r => .not (φ.openRing k r)
  | .or φ ψ, k, r => .or (φ.openRing k r) (ψ.openRing k r)
  | .and φ ψ, k, r => .and (φ.openRing k r) (ψ.openRing k r)
  | .forallInd v body, k, r => .forallInd v (body.openRing k r)
  | .existsInd v body, k, r => .existsInd v (body.openRing k r)
  | .forallRing y body, k, r => .forallRing y (body.openRing (k + 1) r)
  | .existsRing y body, k, r => .existsRing y (body.openRing (k + 1) r)

/-- Close free index variable `i` to bound index `k` in a `FormulaGe`. -/
@[expose] def closeInd (k i : ℕ) : FormulaGe → FormulaGe
  | .eqInd s₁ s₂ => .eqInd (s₁.closeInd k i) (s₂.closeInd k i)
  | .eqRing t₁ t₂ => .eqRing (t₁.closeInd k i) (t₂.closeInd k i)
  | .geRing t₁ t₂ => .geRing (t₁.closeInd k i) (t₂.closeInd k i)
  | .not φ => .not (φ.closeInd k i)
  | .or φ ψ => .or (φ.closeInd k i) (ψ.closeInd k i)
  | .and φ ψ => .and (φ.closeInd k i) (ψ.closeInd k i)
  | .forallInd v body => .forallInd v (body.closeInd (k + 1) i)
  | .existsInd v body => .existsInd v (body.closeInd (k + 1) i)
  | .forallRing y body => .forallRing y (body.closeInd k i)
  | .existsRing y body => .existsRing y (body.closeInd k i)

/-- Close free ring variable `y` to bound ring index `k` in a `FormulaGe`. -/
@[expose] def closeRing (k y : ℕ) : FormulaGe → FormulaGe
  | .eqInd s₁ s₂ => .eqInd s₁ s₂
  | .eqRing t₁ t₂ => .eqRing (t₁.closeRing k y) (t₂.closeRing k y)
  | .geRing t₁ t₂ => .geRing (t₁.closeRing k y) (t₂.closeRing k y)
  | .not φ => .not (φ.closeRing k y)
  | .or φ ψ => .or (φ.closeRing k y) (ψ.closeRing k y)
  | .and φ ψ => .and (φ.closeRing k y) (ψ.closeRing k y)
  | .forallInd v body => .forallInd v (body.closeRing k y)
  | .existsInd v body => .existsInd v (body.closeRing k y)
  | .forallRing z body => .forallRing z (body.closeRing (k + 1) y)
  | .existsRing z body => .existsRing z (body.closeRing (k + 1) y)

/-- Simultaneous substitution on free variables of a `FormulaGe`. -/
@[expose] def psubst (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) : FormulaGe → FormulaGe
  | .eqInd s₁ s₂ => .eqInd (s₁.psubst σ_i) (s₂.psubst σ_i)
  | .eqRing t₁ t₂ => .eqRing (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r)
  | .geRing t₁ t₂ => .geRing (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r)
  | .not φ => .not (φ.psubst σ_i σ_r)
  | .or φ ψ => .or (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r)
  | .and φ ψ => .and (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r)
  | .forallInd v body => .forallInd v (body.psubst σ_i σ_r)
  | .existsInd v body => .existsInd v (body.psubst σ_i σ_r)
  | .forallRing y body => .forallRing y (body.psubst σ_i σ_r)
  | .existsRing y body => .existsRing y (body.psubst σ_i σ_r)

/-- Single-variable index substitution `φ[i := u]` in `FormulaGe`. -/
@[expose] def substInd (φ : FormulaGe) (i : ℕ) (u : IndTerm) : FormulaGe :=
  φ.psubst (Function.update IndTerm.fvar i u) RingTerm.fvar

/-- Universal closure over free index variable `i` (`∀ i, φ`). -/
@[expose] def mkForallInd (i : ℕ) (φ : FormulaGe) : FormulaGe :=
  .forallInd i (φ.closeInd 0 i)

/-- Universal closure over free ring variable `y` (`∀ y, φ`). -/
@[expose] def mkForallRing (y : ℕ) (φ : FormulaGe) : FormulaGe :=
  .forallRing y (φ.closeRing 0 y)

/-- Free index variables of a `FormulaGe`. -/
@[expose] def freeIndVars : FormulaGe → Finset ℕ
  | .eqInd s₁ s₂ => s₁.freeIndVars ∪ s₂.freeIndVars
  | .eqRing t₁ t₂ | .geRing t₁ t₂ => t₁.freeIndVars ∪ t₂.freeIndVars
  | .not φ | .forallInd _ φ | .existsInd _ φ | .forallRing _ φ | .existsRing _ φ => φ.freeIndVars
  | .or φ ψ | .and φ ψ => φ.freeIndVars ∪ ψ.freeIndVars

/-- Free ring variables of a `FormulaGe`. -/
@[expose] def freeRingVars : FormulaGe → Finset ℕ
  | .eqInd _ _ => ∅
  | .eqRing t₁ t₂ | .geRing t₁ t₂ => t₁.freeRingVars ∪ t₂.freeRingVars
  | .not φ | .forallInd _ φ | .existsInd _ φ | .forallRing _ φ | .existsRing _ φ => φ.freeRingVars
  | .or φ ψ | .and φ ψ => φ.freeRingVars ∪ ψ.freeRingVars

/-- Boolean check that an $\mathcal{L}_\ge$ formula mentions neither the oracle symbol `X` nor any
ring variable (`BA-SoS-full-version.tex:3203-3205`). -/
@[expose] def isPureIndex : FormulaGe → Bool
  | .eqInd _ _ => true
  | .eqRing t₁ t₂ | .geRing t₁ t₂ => t₁.isPureIndex && t₂.isPureIndex
  | .not φ | .forallInd _ φ | .existsInd _ φ => φ.isPureIndex
  | .or φ ψ | .and φ ψ => φ.isPureIndex && ψ.isPureIndex
  | .forallRing _ _ | .existsRing _ _ => false

/-- Locally-nameless induction-step body `(body(i') ⊃ body(i' + 1))` closed at `i'`. -/
@[expose] def indStepBody (i' : ℕ) (body : FormulaGe) : FormulaGe :=
  ((body.openInd 0 (.fvar i')).imp (body.openInd 0 (.succ (.fvar i')))).closeInd 0 i'

/-- Inductive formula class $\Phi_\ge$ (`BA-SoS-full-version.tex:3183-3186`): defined identically
to $\Phi_=^{\mathbb{R}}$ except that atomic ring inequalities $s \ge t$ are also allowed wherever
ring equalities $s =_{\mathrm{ring}} t$ are allowed. -/
inductive IsIndSoS : FormulaGe → Prop
  | eqInd (s₁ s₂ : IndTerm) : IsIndSoS (.eqInd s₁ s₂)
  | eqRing (t₁ t₂ : RingTerm ℝ) : IsIndSoS (.eqRing t₁ t₂)
  | geRing (t₁ t₂ : RingTerm ℝ) : IsIndSoS (.geRing t₁ t₂)
  | pure {φ : FormulaGe} (hpure : φ.isPureIndex = true) : IsIndSoS φ
  | or {φ₁ φ₂ : FormulaGe} (h₁ : IsIndSoS φ₁) (h₂ : IsIndSoS φ₂) : IsIndSoS (.or φ₁ φ₂)
  | and {φ₁ φ₂ : FormulaGe} (h₁ : IsIndSoS φ₁) (h₂ : IsIndSoS φ₂) : IsIndSoS (.and φ₁ φ₂)
  | forallInd (v : ℕ) {body : FormulaGe} (h : IsIndSoS body) : IsIndSoS (.forallInd v body)
  | forallRing (y : ℕ) {body : FormulaGe} (h : IsIndSoS body) : IsIndSoS (.forallRing y body)

theorem verum_isLC : verum.IsLC := ⟨IndTerm.zero_isLC, IndTerm.zero_isLC⟩
theorem falsum_isLC : falsum.IsLC := verum_isLC

theorem ltInd_isLC {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) : (ltInd s₁ s₂).IsLC :=
  ⟨IndTerm.ltChar_isLC h₁ h₂, IndTerm.one_isLC⟩

theorem leInd_isLC {s₁ s₂ : IndTerm} (h₁ : s₁.IsLC) (h₂ : s₂.IsLC) : (leInd s₁ s₂).IsLC :=
  ltInd_isLC h₁ (IndTerm.succ_isLC h₂)

theorem isLCAt_mono {φ : FormulaGe} {di₁ di₂ dr₁ dr₂ : ℕ}
    (h : φ.IsLCAt di₁ dr₁) (hi : di₁ ≤ di₂) (hr : dr₁ ≤ dr₂) : φ.IsLCAt di₂ dr₂ := by
  induction φ generalizing di₁ di₂ dr₁ dr₂ with
  | eqInd _ _ => exact ⟨h.1.isLCAt_mono hi, h.2.isLCAt_mono hi⟩
  | eqRing _ _ | geRing _ _ => exact ⟨h.1.isLCAt_mono hi hr, h.2.isLCAt_mono hi hr⟩
  | not _ ih => exact ih h hi hr
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hi hr, ih₂ h.2 hi hr⟩
  | forallInd _ _ ih | existsInd _ _ ih => exact ih h (Nat.add_le_add_right hi 1) hr
  | forallRing _ _ ih | existsRing _ _ ih => exact ih h hi (Nat.add_le_add_right hr 1)

theorem closeInd_isLCAt {φ : FormulaGe} {di dr : ℕ} (i : ℕ) (h : φ.IsLCAt di dr) :
    (φ.closeInd di i).IsLCAt (di + 1) dr := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact ⟨h.1.closeInd_isLCAt i, h.2.closeInd_isLCAt i⟩
  | eqRing _ _ | geRing _ _ => exact ⟨h.1.closeInd_isLCAt i, h.2.closeInd_isLCAt i⟩
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem closeRing_isLCAt {φ : FormulaGe} {di dr : ℕ} (y : ℕ) (h : φ.IsLCAt di dr) :
    (φ.closeRing dr y).IsLCAt di (dr + 1) := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact h
  | eqRing _ _ | geRing _ _ => exact ⟨h.1.closeRing_isLCAt y, h.2.closeRing_isLCAt y⟩
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih h
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩

theorem openInd_isLCAt {φ : FormulaGe} {u : IndTerm} {di dr : ℕ}
    (hφ : φ.IsLCAt (di + 1) dr) (hu : u.IsLCAt di) : (φ.openInd di u).IsLCAt di dr := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact ⟨hφ.1.openInd_isLCAt hu, hφ.2.openInd_isLCAt hu⟩
  | eqRing _ _ | geRing _ _ => exact ⟨hφ.1.openInd_isLCAt hu, hφ.2.openInd_isLCAt hu⟩
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih hφ hu
  | forallInd _ _ ih | existsInd _ _ ih => exact ih hφ (hu.isLCAt_mono (Nat.le_succ di))
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1 hu, ih₂ hφ.2 hu⟩

theorem openRing_isLCAt {φ : FormulaGe} {r : RingTerm ℝ} {di dr : ℕ}
    (hφ : φ.IsLCAt di (dr + 1)) (hr : r.IsLCAt di dr) : (φ.openRing dr r).IsLCAt di dr := by
  induction φ generalizing di dr with
  | eqInd _ _ => exact hφ
  | eqRing _ _ | geRing _ _ => exact ⟨hφ.1.openRing_isLCAt hr, hφ.2.openRing_isLCAt hr⟩
  | not _ ih => exact ih hφ hr
  | forallInd _ _ ih | existsInd _ _ ih => exact ih hφ (hr.isLCAt_mono (Nat.le_succ di) le_rfl)
  | forallRing _ _ ih | existsRing _ _ ih => exact ih hφ (hr.isLCAt_mono le_rfl (Nat.le_succ dr))
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact ⟨ih₁ hφ.1 hr, ih₂ hφ.2 hr⟩

theorem openInd_of_isLCAt {φ : FormulaGe} {di dr : ℕ} (h : φ.IsLCAt di dr) {k : ℕ} (hk : di ≤ k)
    (u : IndTerm) : φ.openInd k u = φ := by
  induction φ generalizing di dr k with
  | eqInd _ _ => simp [openInd, h.1.openInd_of_isLCAt hk, h.2.openInd_of_isLCAt hk]
  | eqRing _ _ | geRing _ _ => simp [openInd, h.1.openInd_of_isLCAt hk, h.2.openInd_of_isLCAt hk]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => simp [openInd, ih h hk]
  | forallInd _ _ ih | existsInd _ _ ih => simp [openInd, ih h (Nat.add_le_add_right hk 1)]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [openInd, ih₁ h.1 hk, ih₂ h.2 hk]

theorem psubst_openInd {φ : FormulaGe} {u : IndTerm} (k : ℕ)
    {σ_i : ℕ → IndTerm} {σ_r : ℕ → RingTerm ℝ}
    (hσi : ∀ v, (σ_i v).IsLC) (hσr : ∀ y, (σ_r y).IsLC) :
    (φ.openInd k u).psubst σ_i σ_r = (φ.psubst σ_i σ_r).openInd k (u.psubst σ_i) := by
  induction φ generalizing k with
  | eqInd s₁ s₂ => simp [openInd, psubst, s₁.psubst_openInd k hσi, s₂.psubst_openInd k hσi]
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [openInd, psubst, t₁.psubst_openInd k hσi hσr, t₂.psubst_openInd k hσi hσr]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => simp [openInd, psubst, ih k]
  | forallInd _ _ ih | existsInd _ _ ih => simp [openInd, psubst, ih (k + 1)]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [openInd, psubst, ih₁ k, ih₂ k]

theorem psubst_congr {φ : FormulaGe} {σ₁ σ₂ : ℕ → IndTerm} {τ₁ τ₂ : ℕ → RingTerm ℝ}
    (hi : ∀ v ∈ φ.freeIndVars, σ₁ v = σ₂ v) (hr : ∀ y ∈ φ.freeRingVars, τ₁ y = τ₂ y) :
    φ.psubst σ₁ τ₁ = φ.psubst σ₂ τ₂ := by
  induction φ with
  | eqInd s₁ s₂ =>
    simp [psubst, s₁.psubst_congr fun v hv ↦ hi v (Finset.mem_union_left _ hv),
      s₂.psubst_congr fun v hv ↦ hi v (Finset.mem_union_right _ hv)]
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [psubst,
      t₁.psubst_congr (fun v hv ↦ hi v (Finset.mem_union_left _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_left _ hy)),
      t₂.psubst_congr (fun v hv ↦ hi v (Finset.mem_union_right _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_right _ hy))]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    simp [psubst, ih hi hr]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [psubst,
      ih₁ (fun v hv ↦ hi v (Finset.mem_union_left _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_left _ hy)),
      ih₂ (fun v hv ↦ hi v (Finset.mem_union_right _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_right _ hy))]

theorem psubst_id (φ : FormulaGe) : φ.psubst IndTerm.fvar RingTerm.fvar = φ := by
  induction φ with
  | eqInd _ _ => simp [psubst, IndTerm.psubst_id]
  | eqRing _ _ | geRing _ _ => simp [psubst, RingTerm.psubst_id]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    simp [psubst, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [psubst, ih₁, ih₂]

theorem substInd_openInd_fvar {φ : FormulaGe} (k : ℕ) {i' : ℕ}
    (hi' : i' ∉ φ.freeIndVars) {u : IndTerm} (hu : u.IsLC) :
    (φ.openInd k (.fvar i')).substInd i' u = φ.openInd k u := by
  rw [substInd, psubst_openInd (σ_i := Function.update IndTerm.fvar i' u)
    (σ_r := RingTerm.fvar (R := ℝ)) k (fun v ↦ by
      by_cases h : v = i'
      · subst h; simpa using hu
      · rw [Function.update_of_ne h]; trivial) (fun _ ↦ trivial)]
  have hφ_eq : φ.psubst (Function.update IndTerm.fvar i' u) RingTerm.fvar = φ := by
    refine (φ.psubst_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)).trans φ.psubst_id
    have hne : v ≠ i' := fun h ↦ hi' (h ▸ hv)
    exact Function.update_of_ne hne u IndTerm.fvar
  rw [hφ_eq]; simp [IndTerm.psubst_fvar]

theorem openInd_closeInd {φ : FormulaGe} {di dr : ℕ}
    (hφ : φ.IsLCAt di dr) (i : ℕ) (u : IndTerm) :
    (φ.closeInd di i).openInd di u = φ.substInd i u := by
  have hind : ∀ {s : IndTerm} {d : ℕ}, s.IsLCAt d →
      (s.closeInd d i).openInd d u = s.substInd i u := by
    intro s d hs
    induction s with
    | fvar j =>
      by_cases hji : j = i <;>
        simp [IndTerm.closeInd_fvar, IndTerm.openInd_fvar, IndTerm.openInd_bvar,
          IndTerm.substInd_eq_psubst, IndTerm.psubst_fvar, hji]
    | bvar m =>
      have hm : m ≠ d := Nat.ne_of_lt hs
      simp [IndTerm.closeInd_bvar, IndTerm.openInd_bvar, IndTerm.substInd_eq_psubst,
        IndTerm.psubst_bvar, hm]
    | app _ _ _ ih =>
      simp only [IndTerm.closeInd_app, IndTerm.openInd_app, IndTerm.substInd_eq_psubst,
        IndTerm.psubst_app]
      congr 1; funext j; exact ih j (hs j)
  induction φ generalizing di dr with
  | eqInd _ _ =>
    simp [closeInd, openInd, substInd, psubst, hind hφ.1, hind hφ.2, IndTerm.substInd_eq_psubst]
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [closeInd, openInd, substInd, psubst, t₁.openInd_closeInd hφ.1 i u,
      t₂.openInd_closeInd hφ.2 i u, RingTerm.substInd_eq_psubst]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    simp [closeInd, openInd, substInd, psubst, ih hφ]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [closeInd, openInd, substInd, psubst, ih₁ hφ.1, ih₂ hφ.2]

theorem indStepBody_isLCAt (i' : ℕ) {body : FormulaGe} (hLC : body.IsLCAt 1 0) :
    (indStepBody i' body).IsLCAt 1 0 :=
  closeInd_isLCAt i' ⟨openInd_isLCAt hLC trivial, openInd_isLCAt hLC (IndTerm.succ_isLC trivial)⟩

theorem openInd_indStepBody {i' : ℕ} {body : FormulaGe}
    (hLC : body.IsLCAt 1 0) (hi' : i' ∉ body.freeIndVars) {u : IndTerm} (hu : u.IsLC) :
    (indStepBody i' body).openInd 0 u = (body.openInd 0 u).imp (body.openInd 0 (.succ u)) := by
  have hψ : ((body.openInd 0 (.fvar i')).imp (body.openInd 0 (.succ (.fvar i')))).IsLC :=
    ⟨openInd_isLCAt hLC trivial, openInd_isLCAt hLC (IndTerm.succ_isLC trivial)⟩
  rw [indStepBody, openInd_closeInd hψ i' u]
  have hleft : (body.openInd 0 (.fvar i')).substInd i' u = body.openInd 0 u :=
    substInd_openInd_fvar 0 hi' hu
  have hright : (body.openInd 0 (.succ (.fvar i'))).substInd i' u = body.openInd 0 (.succ u) := by
    rw [substInd, psubst_openInd (σ_i := Function.update IndTerm.fvar i' u)
      (σ_r := RingTerm.fvar (R := ℝ)) 0 (fun v ↦ by
        by_cases hv : v = i'
        · subst hv; simpa using hu
        · rw [Function.update_of_ne hv]; trivial) (fun _ ↦ trivial)]
    have hbody_eq : body.psubst (Function.update IndTerm.fvar i' u) RingTerm.fvar = body := by
      refine (body.psubst_congr (fun v hv ↦ ?_) (fun _ _ ↦ rfl)).trans body.psubst_id
      have hne : v ≠ i' := fun h ↦ hi' (h ▸ hv)
      exact Function.update_of_ne hne u IndTerm.fvar
    have hsucc_eq :
        (IndTerm.succ (.fvar i')).psubst (Function.update IndTerm.fvar i' u) = .succ u := by
      simp only [IndTerm.succ_eq_add_one, IndTerm.add_eq_binApp, IndTerm.binApp_eq_app,
        IndTerm.psubst_app]
      congr 1; funext j
      by_cases hj : j.val = 0
      · simp [hj, IndTerm.psubst_fvar]
      · simp only [hj, ↓reduceIte, IndTerm.one_eq_const, IndTerm.const_eq_app,
        IndTerm.psubst_app]
        congr 1; funext x; exact Fin.elim0 x
    rw [hbody_eq, hsucc_eq]
  change (((body.openInd 0 (.fvar i')).substInd i' u).imp
      ((body.openInd 0 (.succ (.fvar i'))).substInd i' u)) = _
  rw [hleft, hright]

@[simp]
theorem isPureIndex_openInd (φ : FormulaGe) (k : ℕ) (u : IndTerm) :
    (φ.openInd k u).isPureIndex = φ.isPureIndex := by
  induction φ generalizing k with
  | eqInd _ _ | forallRing _ _ | existsRing _ _ => rfl
  | eqRing _ _ | geRing _ _ => simp [openInd, isPureIndex]
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => simp [openInd, isPureIndex, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [openInd, isPureIndex, ih₁, ih₂]

theorem IsIndSoS.openInd {φ : FormulaGe} (h : φ.IsIndSoS) (k : ℕ) (u : IndTerm) :
    (φ.openInd k u).IsIndSoS := by
  induction h generalizing k with
  | eqInd _ _ => exact .eqInd _ _
  | eqRing _ _ => exact .eqRing _ _
  | geRing _ _ => exact .geRing _ _
  | pure hpure => exact .pure (by simpa using hpure)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ k) (ih₂ k)
  | and _ _ ih₁ ih₂ => exact .and (ih₁ k) (ih₂ k)
  | forallInd v _ ih => exact .forallInd v (ih (k + 1))
  | forallRing y _ ih => exact .forallRing y (ih k)

theorem freeIndVars_closeInd_subset (φ : FormulaGe) (k i : ℕ) :
    (φ.closeInd k i).freeIndVars ⊆ φ.freeIndVars.erase i := by
  have hind : ∀ (s : IndTerm) (d : ℕ), (s.closeInd d i).freeIndVars ⊆ s.freeIndVars.erase i := by
    intro s
    induction s with
    | fvar j =>
      intro d v hv
      by_cases hji : j = i
      · simp [IndTerm.closeInd_fvar, hji, IndTerm.freeIndVars_bvar] at hv
      · simp only [IndTerm.closeInd_fvar, hji, ↓reduceIte, IndTerm.freeIndVars_fvar,
        Finset.mem_singleton] at hv
        subst hv
        exact Finset.mem_erase.mpr ⟨hji, Finset.mem_singleton_self _⟩
    | bvar _ => intro _; simp [IndTerm.closeInd_bvar, IndTerm.freeIndVars_bvar]
    | app _ _ _ ih =>
      intro d v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (ih j d hj)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hm⟩⟩
  have hrt : ∀ (t : RingTerm ℝ) (d : ℕ),
      (t.closeInd d i).freeIndVars ⊆ t.freeIndVars.erase i := by
    intro t
    induction t with
    | fvar _ | bvar _ => intro _; simp [RingTerm.closeInd_fvar, RingTerm.closeInd_bvar,
      RingTerm.freeIndVars_fvar, RingTerm.freeIndVars_bvar]
    | oracle s => intro d; exact hind s d
    | app _ _ args =>
      intro d v hv
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
      obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hind (args j) d hj)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hm⟩⟩
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d v hv
      rcases Finset.mem_union.mp hv with h₁ | h₂
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (ih₁ d h₁)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hm⟩
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (ih₂ d h₂)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hm⟩
    | neg _ ih => intro d; exact ih d
    | bigSum _ bound _ ih =>
      intro d v hv
      rcases Finset.mem_union.mp hv with h₁ | h₂
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hind bound d h₁)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hm⟩
      · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (ih (d + 1) h₂)
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hm⟩
  induction φ generalizing k with
  | eqInd s₁ s₂ =>
    intro v hv
    rcases Finset.mem_union.mp hv with h₁ | h₂
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hind s₁ k h₁)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hm⟩
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hind s₂ k h₂)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hm⟩
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    intro v hv
    rcases Finset.mem_union.mp hv with h₁ | h₂
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hrt t₁ k h₁)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hm⟩
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (hrt t₂ k h₂)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hm⟩
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    intro v hv
    rcases Finset.mem_union.mp hv with h₁ | h₂
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (ih₁ k h₁)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_left _ hm⟩
    · obtain ⟨hne, hm⟩ := Finset.mem_erase.mp (ih₂ k h₂)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_union_right _ hm⟩

@[simp]
theorem freeRingVars_closeInd_eq (φ : FormulaGe) (k i : ℕ) :
    (φ.closeInd k i).freeRingVars = φ.freeRingVars := by
  have hrt : ∀ (t : RingTerm ℝ) (d : ℕ), (t.closeInd d i).freeRingVars = t.freeRingVars := by
    intro t
    induction t with
    | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d; simp [RingTerm.closeInd_add, RingTerm.closeInd_mul, RingTerm.freeRingVars_add,
        RingTerm.freeRingVars_mul, ih₁ d, ih₂ d]
    | neg _ ih => intro d; exact ih d
    | bigSum _ _ _ ih => intro d; exact ih (d + 1)
  induction φ generalizing k with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ | geRing t₁ t₂ => simp [closeInd, freeRingVars, hrt t₁ k, hrt t₂ k]
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [closeInd, freeRingVars, ih₁ k, ih₂ k]

@[simp]
theorem isPureIndex_closeInd (φ : FormulaGe) (k i : ℕ) :
    (φ.closeInd k i).isPureIndex = φ.isPureIndex := by
  have hrt : ∀ (t : RingTerm ℝ) (d : ℕ), (t.closeInd d i).isPureIndex = t.isPureIndex := by
    intro t
    induction t with
    | fvar _ | bvar _ | oracle _ | app _ _ _ => intro _; rfl
    | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ =>
      intro d; simp [RingTerm.closeInd_add, RingTerm.closeInd_mul, RingTerm.isPureIndex_add,
        RingTerm.isPureIndex_mul, ih₁ d, ih₂ d]
    | neg _ ih => intro d; exact ih d
    | bigSum _ _ _ ih => intro d; exact ih (d + 1)
  induction φ generalizing k with
  | eqInd _ _ | forallRing _ _ | existsRing _ _ => rfl
  | eqRing t₁ t₂ | geRing t₁ t₂ => simp [closeInd, isPureIndex, hrt t₁ k, hrt t₂ k]
  | not _ ih => exact ih k
  | forallInd _ _ ih | existsInd _ _ ih => exact ih (k + 1)
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [closeInd, isPureIndex, ih₁ k, ih₂ k]


/-- Syntactic representation of `FormulaGe.imp` as `(¬φ) ∨ ψ`. -/
theorem imp_eq_not_or (φ ψ : FormulaGe) : φ.imp ψ = φ.not.or ψ := rfl

/-- Syntactic representation of `FormulaGe.ltInd` via `IndTerm.ltChar`. -/
theorem ltInd_eq_eqInd (s₁ s₂ : IndTerm) : ltInd s₁ s₂ = .eqInd (.ltChar s₁ s₂) .one := rfl

/-- Syntactic representation of `FormulaGe.verum` as `0 =_ind 0`. -/
theorem verum_eq_eqInd : verum = .eqInd .zero .zero := rfl

/-- Syntactic representation of `FormulaGe.mkForallInd` via `closeInd`. -/
theorem mkForallInd_eq_forallInd (i : ℕ) (φ : FormulaGe) :
    mkForallInd i φ = .forallInd i (φ.closeInd 0 i) := rfl

/-- Single-variable index substitution `FormulaGe.substInd` expressed via `psubst`. -/
theorem substInd_eq_psubst (φ : FormulaGe) (i : ℕ) (u : IndTerm) :
    φ.substInd i u = φ.psubst (Function.update IndTerm.fvar i u) RingTerm.fvar := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.eqInd`. -/
theorem openInd_eqInd (s₁ s₂ : IndTerm) (k : ℕ) (u : IndTerm) :
    (eqInd s₁ s₂).openInd k u = eqInd (s₁.openInd k u) (s₂.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.eqRing`. -/
theorem openInd_eqRing (t₁ t₂ : RingTerm ℝ) (k : ℕ) (u : IndTerm) :
    (eqRing t₁ t₂).openInd k u = eqRing (t₁.openInd k u) (t₂.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.geRing`. -/
theorem openInd_geRing (t₁ t₂ : RingTerm ℝ) (k : ℕ) (u : IndTerm) :
    (geRing t₁ t₂).openInd k u = geRing (t₁.openInd k u) (t₂.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.not`. -/
theorem openInd_not (φ : FormulaGe) (k : ℕ) (u : IndTerm) :
    (FormulaGe.not φ).openInd k u = FormulaGe.not (φ.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.or`. -/
theorem openInd_or (φ ψ : FormulaGe) (k : ℕ) (u : IndTerm) :
    (FormulaGe.or φ ψ).openInd k u = FormulaGe.or (φ.openInd k u) (ψ.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.and`. -/
theorem openInd_and (φ ψ : FormulaGe) (k : ℕ) (u : IndTerm) :
    (FormulaGe.and φ ψ).openInd k u = FormulaGe.and (φ.openInd k u) (ψ.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.forallInd`. -/
theorem openInd_forallInd (v : ℕ) (b : FormulaGe) (k : ℕ) (u : IndTerm) :
    (forallInd v b).openInd k u = forallInd v (b.openInd (k + 1) u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.existsInd`. -/
theorem openInd_existsInd (v : ℕ) (b : FormulaGe) (k : ℕ) (u : IndTerm) :
    (existsInd v b).openInd k u = existsInd v (b.openInd (k + 1) u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.forallRing`. -/
theorem openInd_forallRing (y : ℕ) (b : FormulaGe) (k : ℕ) (u : IndTerm) :
    (forallRing y b).openInd k u = forallRing y (b.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.openInd` on `.existsRing`. -/
theorem openInd_existsRing (y : ℕ) (b : FormulaGe) (k : ℕ) (u : IndTerm) :
    (existsRing y b).openInd k u = existsRing y (b.openInd k u) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.eqInd`. -/
theorem psubst_eqInd (s₁ s₂ : IndTerm) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (eqInd s₁ s₂).psubst σ_i σ_r = eqInd (s₁.psubst σ_i) (s₂.psubst σ_i) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.eqRing`. -/
theorem psubst_eqRing (t₁ t₂ : RingTerm ℝ) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (eqRing t₁ t₂).psubst σ_i σ_r = eqRing (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.geRing`. -/
theorem psubst_geRing (t₁ t₂ : RingTerm ℝ) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (geRing t₁ t₂).psubst σ_i σ_r = geRing (t₁.psubst σ_i σ_r) (t₂.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.not`. -/
theorem psubst_not (φ : FormulaGe) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (FormulaGe.not φ).psubst σ_i σ_r = FormulaGe.not (φ.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.or`. -/
theorem psubst_or (φ ψ : FormulaGe) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (FormulaGe.or φ ψ).psubst σ_i σ_r = FormulaGe.or (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.and`. -/
theorem psubst_and (φ ψ : FormulaGe) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (FormulaGe.and φ ψ).psubst σ_i σ_r = FormulaGe.and (φ.psubst σ_i σ_r) (ψ.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.forallInd`. -/
theorem psubst_forallInd (v : ℕ) (b : FormulaGe) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (forallInd v b).psubst σ_i σ_r = forallInd v (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.existsInd`. -/
theorem psubst_existsInd (v : ℕ) (b : FormulaGe) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (existsInd v b).psubst σ_i σ_r = existsInd v (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.forallRing`. -/
theorem psubst_forallRing (y : ℕ) (b : FormulaGe) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (forallRing y b).psubst σ_i σ_r = forallRing y (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.psubst` on `.existsRing`. -/
theorem psubst_existsRing (y : ℕ) (b : FormulaGe) (σ_i : ℕ → IndTerm) (σ_r : ℕ → RingTerm ℝ) :
    (existsRing y b).psubst σ_i σ_r = existsRing y (b.psubst σ_i σ_r) := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.eqInd`. -/
theorem freeIndVars_eqInd (s₁ s₂ : IndTerm) :
    (eqInd s₁ s₂).freeIndVars = s₁.freeIndVars ∪ s₂.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.eqRing`. -/
theorem freeIndVars_eqRing (t₁ t₂ : RingTerm ℝ) :
    (eqRing t₁ t₂).freeIndVars = t₁.freeIndVars ∪ t₂.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.geRing`. -/
theorem freeIndVars_geRing (t₁ t₂ : RingTerm ℝ) :
    (geRing t₁ t₂).freeIndVars = t₁.freeIndVars ∪ t₂.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.not`. -/
theorem freeIndVars_not (φ : FormulaGe) :
    (FormulaGe.not φ).freeIndVars = φ.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.or`. -/
theorem freeIndVars_or (φ ψ : FormulaGe) :
    (FormulaGe.or φ ψ).freeIndVars = φ.freeIndVars ∪ ψ.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.and`. -/
theorem freeIndVars_and (φ ψ : FormulaGe) :
    (FormulaGe.and φ ψ).freeIndVars = φ.freeIndVars ∪ ψ.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.forallInd`. -/
theorem freeIndVars_forallInd (v : ℕ) (b : FormulaGe) :
    (forallInd v b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.existsInd`. -/
theorem freeIndVars_existsInd (v : ℕ) (b : FormulaGe) :
    (existsInd v b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.forallRing`. -/
theorem freeIndVars_forallRing (y : ℕ) (b : FormulaGe) :
    (forallRing y b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeIndVars` on `.existsRing`. -/
theorem freeIndVars_existsRing (y : ℕ) (b : FormulaGe) :
    (existsRing y b).freeIndVars = b.freeIndVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.eqInd`. -/
theorem freeRingVars_eqInd (s₁ s₂ : IndTerm) :
    (eqInd s₁ s₂).freeRingVars = ∅ := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.eqRing`. -/
theorem freeRingVars_eqRing (t₁ t₂ : RingTerm ℝ) :
    (eqRing t₁ t₂).freeRingVars = t₁.freeRingVars ∪ t₂.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.geRing`. -/
theorem freeRingVars_geRing (t₁ t₂ : RingTerm ℝ) :
    (geRing t₁ t₂).freeRingVars = t₁.freeRingVars ∪ t₂.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.not`. -/
theorem freeRingVars_not (φ : FormulaGe) :
    (FormulaGe.not φ).freeRingVars = φ.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.or`. -/
theorem freeRingVars_or (φ ψ : FormulaGe) :
    (FormulaGe.or φ ψ).freeRingVars = φ.freeRingVars ∪ ψ.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.and`. -/
theorem freeRingVars_and (φ ψ : FormulaGe) :
    (FormulaGe.and φ ψ).freeRingVars = φ.freeRingVars ∪ ψ.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.forallInd`. -/
theorem freeRingVars_forallInd (v : ℕ) (b : FormulaGe) :
    (forallInd v b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.existsInd`. -/
theorem freeRingVars_existsInd (v : ℕ) (b : FormulaGe) :
    (existsInd v b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.forallRing`. -/
theorem freeRingVars_forallRing (y : ℕ) (b : FormulaGe) :
    (forallRing y b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.freeRingVars` on `.existsRing`. -/
theorem freeRingVars_existsRing (y : ℕ) (b : FormulaGe) :
    (existsRing y b).freeRingVars = b.freeRingVars := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.eqInd`. -/
theorem isPureIndex_eqInd (s₁ s₂ : IndTerm) :
    (eqInd s₁ s₂).isPureIndex = true := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.eqRing`. -/
theorem isPureIndex_eqRing (t₁ t₂ : RingTerm ℝ) :
    (eqRing t₁ t₂).isPureIndex = (t₁.isPureIndex && t₂.isPureIndex) := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.geRing`. -/
theorem isPureIndex_geRing (t₁ t₂ : RingTerm ℝ) :
    (geRing t₁ t₂).isPureIndex = (t₁.isPureIndex && t₂.isPureIndex) := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.not`. -/
theorem isPureIndex_not (φ : FormulaGe) :
    (FormulaGe.not φ).isPureIndex = φ.isPureIndex := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.or`. -/
theorem isPureIndex_or (φ ψ : FormulaGe) :
    (FormulaGe.or φ ψ).isPureIndex = (φ.isPureIndex && ψ.isPureIndex) := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.and`. -/
theorem isPureIndex_and (φ ψ : FormulaGe) :
    (FormulaGe.and φ ψ).isPureIndex = (φ.isPureIndex && ψ.isPureIndex) := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.forallInd`. -/
theorem isPureIndex_forallInd (v : ℕ) (b : FormulaGe) :
    (forallInd v b).isPureIndex = b.isPureIndex := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.existsInd`. -/
theorem isPureIndex_existsInd (v : ℕ) (b : FormulaGe) :
    (existsInd v b).isPureIndex = b.isPureIndex := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.forallRing`. -/
theorem isPureIndex_forallRing (y : ℕ) (b : FormulaGe) :
    (forallRing y b).isPureIndex = false := rfl

/-- Constructor equation for `FormulaGe.isPureIndex` on `.existsRing`. -/
theorem isPureIndex_existsRing (y : ℕ) (b : FormulaGe) :
    (existsRing y b).isPureIndex = false := rfl

end FormulaGe

/-- Syntactic embedding $\mathcal{L}_=^{\mathbb{R}} \hookrightarrow \mathcal{L}_\ge$
(`BA-SoS-full-version.tex:3181-3182`). -/
@[expose] def embedFormula : Formula ℝ → FormulaGe
  | .eqInd s₁ s₂ => .eqInd s₁ s₂
  | .eqRing t₁ t₂ => .eqRing t₁ t₂
  | .not φ => .not (embedFormula φ)
  | .or φ ψ => .or (embedFormula φ) (embedFormula ψ)
  | .and φ ψ => .and (embedFormula φ) (embedFormula ψ)
  | .forallInd v body => .forallInd v (embedFormula body)
  | .existsInd v body => .existsInd v (embedFormula body)
  | .forallRing y body => .forallRing y (embedFormula body)
  | .existsRing y body => .existsRing y (embedFormula body)

@[simp] theorem embedFormula_imp (φ ψ : Formula ℝ) :
    embedFormula (φ.imp ψ) = (embedFormula φ).imp (embedFormula ψ) := rfl

@[simp] theorem embedFormula_ltInd (s₁ s₂ : IndTerm) :
    embedFormula (.ltInd s₁ s₂) = .ltInd s₁ s₂ := rfl

@[simp] theorem embedFormula_leInd (s₁ s₂ : IndTerm) :
    embedFormula (.leInd ℝ s₁ s₂) = .leInd s₁ s₂ := rfl

@[simp] theorem embedFormula_verum : embedFormula (.verum ℝ) = .verum := rfl
@[simp] theorem embedFormula_falsum : embedFormula (.falsum ℝ) = .falsum := rfl

@[simp] theorem embedFormula_openInd (φ : Formula ℝ) (k : ℕ) (u : IndTerm) :
    embedFormula (φ.openInd k u) = (embedFormula φ).openInd k u := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih => simp [Formula.openInd_not,
    Formula.openInd_forallRing, Formula.openInd_existsRing, FormulaGe.openInd, embedFormula,
    ih]
  | forallInd _ _ ih | existsInd _ _ ih =>
    simp [Formula.openInd_forallInd, Formula.openInd_existsInd, FormulaGe.openInd,
      embedFormula, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openInd_or, Formula.openInd_and, FormulaGe.openInd, embedFormula, ih₁, ih₂]

@[simp] theorem embedFormula_openRing (φ : Formula ℝ) (k : ℕ) (r : RingTerm ℝ) :
    embedFormula (φ.openRing k r) = (embedFormula φ).openRing k r := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih =>
    simp [Formula.openRing_not, Formula.openRing_forallInd, Formula.openRing_existsInd,
      FormulaGe.openRing, embedFormula, ih]
  | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.openRing_forallRing, Formula.openRing_existsRing, FormulaGe.openRing,
      embedFormula, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.openRing_or, Formula.openRing_and, FormulaGe.openRing, embedFormula, ih₁,
      ih₂]

@[simp] theorem embedFormula_closeInd (φ : Formula ℝ) (k i : ℕ) :
    embedFormula (φ.closeInd k i) = (embedFormula φ).closeInd k i := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.closeInd_not, Formula.closeInd_forallRing, Formula.closeInd_existsRing,
      FormulaGe.closeInd, embedFormula, ih]
  | forallInd _ _ ih | existsInd _ _ ih =>
    simp [Formula.closeInd_forallInd, Formula.closeInd_existsInd, FormulaGe.closeInd,
      embedFormula, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeInd_or, Formula.closeInd_and, FormulaGe.closeInd, embedFormula, ih₁,
      ih₂]

@[simp] theorem embedFormula_closeRing (φ : Formula ℝ) (k y : ℕ) :
    embedFormula (φ.closeRing k y) = (embedFormula φ).closeRing k y := by
  induction φ generalizing k with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih =>
    simp [Formula.closeRing_not, Formula.closeRing_forallInd, Formula.closeRing_existsInd,
      FormulaGe.closeRing, embedFormula, ih]
  | forallRing _ _ ih | existsRing _ _ ih =>
    simp [Formula.closeRing_forallRing, Formula.closeRing_existsRing, FormulaGe.closeRing,
      embedFormula, ih]
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ =>
    simp [Formula.closeRing_or, Formula.closeRing_and, FormulaGe.closeRing, embedFormula, ih₁,
      ih₂]

@[simp] theorem embedFormula_mkForallInd (i : ℕ) (φ : Formula ℝ) :
    embedFormula (.mkForallInd i φ) = .mkForallInd i (embedFormula φ) := by
  simp [Formula.mkForallInd_eq_forallInd, FormulaGe.mkForallInd, embedFormula]

@[simp] theorem embedFormula_mkForallRing (y : ℕ) (φ : Formula ℝ) :
    embedFormula (.mkForallRing y φ) = .mkForallRing y (embedFormula φ) := by
  simp [Formula.mkForallRing_eq_forallRing, FormulaGe.mkForallRing, embedFormula]

@[simp] theorem embedFormula_ctxImp (Γ : List (Formula ℝ)) (φ : Formula ℝ) :
    embedFormula (Formula.ctxImp Γ φ) = FormulaGe.ctxImp (Γ.map embedFormula) (embedFormula φ) := by
  induction Γ generalizing φ with
  | nil => rfl
  | cons ψ Γ ih => exact ih (ψ.imp φ)

@[simp] theorem embedFormula_isLCAt (φ : Formula ℝ) (di dr : ℕ) :
    (embedFormula φ).IsLCAt di dr ↔ φ.IsLCAt di dr := by
  induction φ generalizing di dr with
  | eqInd _ _ | eqRing _ _ => exact Iff.rfl
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih _ _
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => exact and_congr (ih₁ _ _) (ih₂ _ _)

@[simp] theorem embedFormula_freeIndVars (φ : Formula ℝ) :
    (embedFormula φ).freeIndVars = φ.freeIndVars := by
  induction φ with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [embedFormula, Formula.freeIndVars_or,
    Formula.freeIndVars_and, FormulaGe.freeIndVars, ih₁, ih₂]

@[simp] theorem embedFormula_freeRingVars (φ : Formula ℝ) :
    (embedFormula φ).freeRingVars = φ.freeRingVars := by
  induction φ with
  | eqInd _ _ | eqRing _ _ => rfl
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih | forallRing _ _ ih | existsRing _ _ ih =>
    exact ih
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [embedFormula, Formula.freeRingVars_or,
    Formula.freeRingVars_and, FormulaGe.freeRingVars, ih₁, ih₂]

@[simp] theorem embedFormula_isPureIndex (φ : Formula ℝ) :
    (embedFormula φ).isPureIndex = φ.isPureIndex := by
  induction φ with
  | eqInd _ _ | eqRing _ _ | forallRing _ _ | existsRing _ _ => rfl
  | not _ ih | forallInd _ _ ih | existsInd _ _ ih => exact ih
  | or _ _ ih₁ ih₂ | and _ _ ih₁ ih₂ => simp [embedFormula, Formula.isPureIndex_or,
    Formula.isPureIndex_and, FormulaGe.isPureIndex, ih₁, ih₂]

theorem embedFormula_isIndSoS {φ : Formula ℝ} (h : φ.IsIndPC) : (embedFormula φ).IsIndSoS := by
  induction h with
  | eqInd _ _ => exact .eqInd _ _
  | eqRing _ _ => exact .eqRing _ _
  | pure hpure => exact .pure (by simpa using hpure)
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | forallInd v _ ih => exact .forallInd v ih
  | forallRing y _ ih => exact .forallRing y ih

/-- Satisfaction of an $\mathcal{L}_\ge$ formula in the standard ordered model
$\langle \mathbb{N}, \mathbb{R}, \ge, A \rangle$ at bound-variable environments `(bi, br)`
(`BA-SoS-full-version.tex:3181-3182`, `3203-3205`). -/
@[expose] def SatisfiesGeAt (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ) :
    FormulaGe → Prop
  | .eqInd s₁ s₂ => evalIndTermAt α.ind bi s₁ = evalIndTermAt α.ind bi s₂
  | .eqRing t₁ t₂ => evalAlgRingAt A α bi br t₁ = evalAlgRingAt A α bi br t₂
  | .geRing t₁ t₂ => evalAlgRingAt A α bi br t₂ ≤ evalAlgRingAt A α bi br t₁
  | .not φ => ¬ SatisfiesGeAt A α bi br φ
  | .or φ ψ => SatisfiesGeAt A α bi br φ ∨ SatisfiesGeAt A α bi br ψ
  | .and φ ψ => SatisfiesGeAt A α bi br φ ∧ SatisfiesGeAt A α bi br ψ
  | .forallInd _ body => ∀ m : ℕ, SatisfiesGeAt A α (m :: bi) br body
  | .existsInd _ body => ∃ m : ℕ, SatisfiesGeAt A α (m :: bi) br body
  | .forallRing _ body => ∀ a : ℝ, SatisfiesGeAt A α bi (a :: br) body
  | .existsRing _ body => ∃ a : ℝ, SatisfiesGeAt A α bi (a :: br) body

/-- Top-level satisfaction in the standard ordered model
$\langle \mathbb{N}, \mathbb{R}, \ge, A \rangle$. -/
@[expose] def SatisfiesStdGe (A : ℕ → ℝ) (α : Assignment ℝ) (φ : FormulaGe) : Prop :=
  SatisfiesGeAt A α [] [] φ

/-- Constructor equation for `embedFormula` on `.eqInd`. -/
theorem embedFormula_eqInd (s₁ s₂ : IndTerm) : embedFormula (.eqInd s₁ s₂) = .eqInd s₁ s₂ := rfl

/-- Constructor equation for `embedFormula` on `.eqRing`. -/
theorem embedFormula_eqRing (t₁ t₂ : RingTerm ℝ) :
    embedFormula (.eqRing t₁ t₂) = .eqRing t₁ t₂ := rfl

/-- Constructor equation for `embedFormula` on `.not`. -/
theorem embedFormula_not (φ : Formula ℝ) : embedFormula (.not φ) = .not (embedFormula φ) := rfl

/-- Constructor equation for `embedFormula` on `.or`. -/
theorem embedFormula_or (φ ψ : Formula ℝ) :
    embedFormula (.or φ ψ) = .or (embedFormula φ) (embedFormula ψ) := rfl

/-- Constructor equation for `embedFormula` on `.and`. -/
theorem embedFormula_and (φ ψ : Formula ℝ) :
    embedFormula (.and φ ψ) = .and (embedFormula φ) (embedFormula ψ) := rfl

/-- Constructor equation for `embedFormula` on `.forallInd`. -/
theorem embedFormula_forallInd (v : ℕ) (b : Formula ℝ) :
    embedFormula (.forallInd v b) = .forallInd v (embedFormula b) := rfl

/-- Constructor equation for `embedFormula` on `.existsInd`. -/
theorem embedFormula_existsInd (v : ℕ) (b : Formula ℝ) :
    embedFormula (.existsInd v b) = .existsInd v (embedFormula b) := rfl

/-- Constructor equation for `embedFormula` on `.forallRing`. -/
theorem embedFormula_forallRing (y : ℕ) (b : Formula ℝ) :
    embedFormula (.forallRing y b) = .forallRing y (embedFormula b) := rfl

/-- Constructor equation for `embedFormula` on `.existsRing`. -/
theorem embedFormula_existsRing (y : ℕ) (b : Formula ℝ) :
    embedFormula (.existsRing y b) = .existsRing y (embedFormula b) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.eqInd`. -/
theorem satisfiesGeAt_eqInd (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (s₁ s₂ : IndTerm) :
    SatisfiesGeAt A α bi br (.eqInd s₁ s₂) =
      (evalIndTermAt α.ind bi s₁ = evalIndTermAt α.ind bi s₂) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.eqRing`. -/
theorem satisfiesGeAt_eqRing (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (t₁ t₂ : RingTerm ℝ) :
    SatisfiesGeAt A α bi br (.eqRing t₁ t₂) =
      (evalAlgRingAt A α bi br t₁ = evalAlgRingAt A α bi br t₂) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.geRing`. -/
theorem satisfiesGeAt_geRing (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (t₁ t₂ : RingTerm ℝ) :
    SatisfiesGeAt A α bi br (.geRing t₁ t₂) =
      (evalAlgRingAt A α bi br t₂ ≤ evalAlgRingAt A α bi br t₁) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.not`. -/
theorem satisfiesGeAt_not (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (φ : FormulaGe) :
    SatisfiesGeAt A α bi br (.not φ) = (¬ SatisfiesGeAt A α bi br φ) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.or`. -/
theorem satisfiesGeAt_or (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (φ ψ : FormulaGe) :
    SatisfiesGeAt A α bi br (.or φ ψ) =
      (SatisfiesGeAt A α bi br φ ∨ SatisfiesGeAt A α bi br ψ) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.and`. -/
theorem satisfiesGeAt_and (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (φ ψ : FormulaGe) :
    SatisfiesGeAt A α bi br (.and φ ψ) =
      (SatisfiesGeAt A α bi br φ ∧ SatisfiesGeAt A α bi br ψ) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.forallInd`. -/
theorem satisfiesGeAt_forallInd (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (v : ℕ) (b : FormulaGe) :
    SatisfiesGeAt A α bi br (.forallInd v b) =
      (∀ m : ℕ, SatisfiesGeAt A α (m :: bi) br b) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.existsInd`. -/
theorem satisfiesGeAt_existsInd (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (v : ℕ) (b : FormulaGe) :
    SatisfiesGeAt A α bi br (.existsInd v b) =
      (∃ m : ℕ, SatisfiesGeAt A α (m :: bi) br b) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.forallRing`. -/
theorem satisfiesGeAt_forallRing (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (y : ℕ) (b : FormulaGe) :
    SatisfiesGeAt A α bi br (.forallRing y b) =
      (∀ a : ℝ, SatisfiesGeAt A α bi (a :: br) b) := rfl

/-- Constructor equation for `SatisfiesGeAt` on `.existsRing`. -/
theorem satisfiesGeAt_existsRing (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (y : ℕ) (b : FormulaGe) :
    SatisfiesGeAt A α bi br (.existsRing y b) =
      (∃ a : ℝ, SatisfiesGeAt A α bi (a :: br) b) := rfl

/-- Characterization of `SatisfiesStdGe` at empty bound stacks. -/
theorem satisfiesStdGe_eq_at_nil (A : ℕ → ℝ) (α : Assignment ℝ) (φ : FormulaGe) :
    SatisfiesStdGe A α φ = SatisfiesGeAt A α [] [] φ := rfl

/-- Background-truth sentences in $\mathcal{L}_\ge$: locally closed sentences not mentioning the
oracle symbol `X` or any ring variable that hold in the standard model
(`BA-SoS-full-version.tex:3203-3205`). -/
@[expose] def TrueInBackgroundGe (φ : FormulaGe) : Prop :=
  φ.IsLC ∧ φ.isPureIndex = true ∧ φ.freeIndVars = ∅ ∧ φ.freeRingVars = ∅ ∧
    ∀ (A : ℕ → ℝ) (α : Assignment ℝ), SatisfiesStdGe A α φ

@[simp] theorem satisfiesGeAt_embedFormula (A : ℕ → ℝ) (α : Assignment ℝ)
    (bi : List ℕ) (br : List ℝ) (φ : Formula ℝ) :
    SatisfiesGeAt A α bi br (embedFormula φ) ↔ SatisfiesAlgAt A α bi br φ := by
  induction φ generalizing bi br with
  | eqInd _ _ | eqRing _ _ => exact Iff.rfl
  | not _ ih => exact not_congr (ih bi br)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ bi br) (ih₂ bi br)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ bi br) (ih₂ bi br)
  | forallInd _ _ ih => exact forall_congr' fun m ↦ ih (m :: bi) br
  | existsInd _ _ ih => exact exists_congr fun m ↦ ih (m :: bi) br
  | forallRing _ _ ih => exact forall_congr' fun a ↦ ih bi (a :: br)
  | existsRing _ _ ih => exact exists_congr fun a ↦ ih bi (a :: br)

@[simp] theorem satisfiesStdGe_embedFormula (A : ℕ → ℝ) (α : Assignment ℝ) (φ : Formula ℝ) :
    SatisfiesStdGe A α (embedFormula φ) ↔ SatisfiesStd A α φ :=
  satisfiesGeAt_embedFormula A α [] [] φ

theorem satisfiesGeAt_congr (A : ℕ → ℝ) (bi : List ℕ) (br : List ℝ)
    {α₁ α₂ : Assignment ℝ} {φ : FormulaGe}
    (hi : ∀ v ∈ φ.freeIndVars, α₁.ind v = α₂.ind v)
    (hr : ∀ y ∈ φ.freeRingVars, α₁.ring y = α₂.ring y) :
    SatisfiesGeAt A α₁ bi br φ ↔ SatisfiesGeAt A α₂ bi br φ := by
  have hind : ∀ (bi' : List ℕ) {s : IndTerm},
      (∀ v ∈ s.freeIndVars, α₁.ind v = α₂.ind v) →
      evalIndTermAt α₁.ind bi' s = evalIndTermAt α₂.ind bi' s := by
    intro bi' s hs
    induction s with
    | fvar v => exact hs v (Finset.mem_singleton_self v)
    | bvar _ => rfl
    | app _ _ _ ih =>
      simp [evalIndTermAt_app,
        fun j ↦ ih j fun v hv ↦ hs v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)]
  have hrt : ∀ (bi' : List ℕ) (br' : List ℝ) {t : RingTerm ℝ},
      (∀ v ∈ t.freeIndVars, α₁.ind v = α₂.ind v) →
      (∀ y ∈ t.freeRingVars, α₁.ring y = α₂.ring y) →
      evalAlgRingAt A α₁ bi' br' t = evalAlgRingAt A α₂ bi' br' t := by
    intro bi' br' t hti htr
    induction t generalizing bi' with
    | fvar y => exact htr y (Finset.mem_singleton_self y)
    | bvar _ => rfl
    | oracle s => simp [evalAlgRingAt_oracle, hind bi' hti]
    | app _ _ _ =>
      simp [evalAlgRingAt_app,
        fun j ↦ hind bi' fun v hv ↦ hti v (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩)]
    | add _ _ ih₁ ih₂ =>
      simp [evalAlgRingAt_add,
        ih₁ bi' (fun v hv ↦ hti v (Finset.mem_union_left _ hv))
          (fun y hy ↦ htr y (Finset.mem_union_left _ hy)),
        ih₂ bi' (fun v hv ↦ hti v (Finset.mem_union_right _ hv))
          (fun y hy ↦ htr y (Finset.mem_union_right _ hy))]
    | neg _ ih => simp [evalAlgRingAt_neg, ih bi' hti htr]
    | mul _ _ ih₁ ih₂ =>
      simp [evalAlgRingAt_mul,
        ih₁ bi' (fun v hv ↦ hti v (Finset.mem_union_left _ hv))
          (fun y hy ↦ htr y (Finset.mem_union_left _ hy)),
        ih₂ bi' (fun v hv ↦ hti v (Finset.mem_union_right _ hv))
          (fun y hy ↦ htr y (Finset.mem_union_right _ hy))]
    | bigSum _ bound _ ih =>
      simp only [evalAlgRingAt_bigSum, hind bi' fun v hv ↦ hti v (Finset.mem_union_left _ hv)]
      exact Finset.sum_congr rfl fun m _ ↦
        ih (m :: bi') (fun v hv ↦ hti v (Finset.mem_union_right _ hv)) htr
  induction φ generalizing bi br with
  | eqInd s₁ s₂ =>
    simp [SatisfiesGeAt, hind bi fun v hv ↦ hi v (Finset.mem_union_left _ hv),
      hind bi fun v hv ↦ hi v (Finset.mem_union_right _ hv)]
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [SatisfiesGeAt,
      hrt bi br (fun v hv ↦ hi v (Finset.mem_union_left _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_left _ hy)),
      hrt bi br (fun v hv ↦ hi v (Finset.mem_union_right _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_right _ hy))]
  | not _ ih => exact not_congr (ih bi br hi hr)
  | or _ _ ih₁ ih₂ =>
    exact or_congr
      (ih₁ bi br (fun v hv ↦ hi v (Finset.mem_union_left _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_left _ hy)))
      (ih₂ bi br (fun v hv ↦ hi v (Finset.mem_union_right _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_right _ hy)))
  | and _ _ ih₁ ih₂ =>
    exact and_congr
      (ih₁ bi br (fun v hv ↦ hi v (Finset.mem_union_left _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_left _ hy)))
      (ih₂ bi br (fun v hv ↦ hi v (Finset.mem_union_right _ hv))
        (fun y hy ↦ hr y (Finset.mem_union_right _ hy)))
  | forallInd _ _ ih => exact forall_congr' fun m ↦ ih (m :: bi) br hi hr
  | existsInd _ _ ih => exact exists_congr fun m ↦ ih (m :: bi) br hi hr
  | forallRing _ _ ih => exact forall_congr' fun a ↦ ih bi (a :: br) hi hr
  | existsRing _ _ ih => exact exists_congr fun a ↦ ih bi (a :: br) hi hr

theorem satisfiesGeAt_of_isPureIndex (A₁ A₂ : ℕ → ℝ) (α₁ α₂ : Assignment ℝ)
    (h_ind : α₁.ind = α₂.ind) (bi : List ℕ) (br : List ℝ) {φ : FormulaGe}
    (hpure : φ.isPureIndex = true) :
    SatisfiesGeAt A₁ α₁ bi br φ ↔ SatisfiesGeAt A₂ α₂ bi br φ := by
  have hrt : ∀ (bi' : List ℕ) {t : RingTerm ℝ}, t.isPureIndex = true →
      evalAlgRingAt A₁ α₁ bi' br t = evalAlgRingAt A₂ α₂ bi' br t := by
    intro bi' t ht
    induction t generalizing bi' with
    | fvar _ | bvar _ | oracle _ => simp [RingTerm.isPureIndex_fvar,
      RingTerm.isPureIndex_bvar, RingTerm.isPureIndex_oracle] at ht
    | app _ _ _ => simp [evalAlgRingAt_app, h_ind]
    | add _ _ ih₁ ih₂ =>
      simp only [RingTerm.isPureIndex_add, Bool.and_eq_true] at ht
      simp [evalAlgRingAt_add, ih₁ bi' ht.1, ih₂ bi' ht.2]
    | neg _ ih => simp [evalAlgRingAt_neg, ih bi' ht]
    | mul _ _ ih₁ ih₂ =>
      simp only [RingTerm.isPureIndex_mul, Bool.and_eq_true] at ht
      simp [evalAlgRingAt_mul, ih₁ bi' ht.1, ih₂ bi' ht.2]
    | bigSum _ _ _ ih =>
      simp only [evalAlgRingAt_bigSum, h_ind]
      exact Finset.sum_congr rfl fun m _ ↦ ih (m :: bi') ht
  induction φ generalizing bi with
  | eqInd _ _ => simp [SatisfiesGeAt, h_ind]
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp only [FormulaGe.isPureIndex, Bool.and_eq_true] at hpure
    simp [SatisfiesGeAt, hrt bi hpure.1, hrt bi hpure.2]
  | not _ ih => exact not_congr (ih bi hpure)
  | or _ _ ih₁ ih₂ =>
    simp only [FormulaGe.isPureIndex, Bool.and_eq_true] at hpure
    exact or_congr (ih₁ bi hpure.1) (ih₂ bi hpure.2)
  | and _ _ ih₁ ih₂ =>
    simp only [FormulaGe.isPureIndex, Bool.and_eq_true] at hpure
    exact and_congr (ih₁ bi hpure.1) (ih₂ bi hpure.2)
  | forallInd _ _ ih => exact forall_congr' fun m ↦ ih (m :: bi) hpure
  | existsInd _ _ ih => exact exists_congr fun m ↦ ih (m :: bi) hpure
  | forallRing _ _ | existsRing _ _ => simp [FormulaGe.isPureIndex] at hpure

theorem satisfiesGeAt_openInd (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    {u : IndTerm} {φ : FormulaGe} (hu : u.IsLC) (hφ : φ.IsLCAt (bi.length + 1) br.length) :
    SatisfiesGeAt A α bi br (φ.openInd bi.length u) ↔
      SatisfiesGeAt A α (bi ++ [evalIndTerm α.ind u]) br φ := by
  induction φ generalizing bi br with
  | eqInd s₁ s₂ =>
    simp [FormulaGe.openInd, SatisfiesGeAt, evalIndTermAt_openInd α.ind bi hu hφ.1,
      evalIndTermAt_openInd α.ind bi hu hφ.2]
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [FormulaGe.openInd, SatisfiesGeAt, evalAlgRingAt_openInd A α bi br hu hφ.1,
      evalAlgRingAt_openInd A α bi br hu hφ.2]
  | not _ ih => simp [FormulaGe.openInd, SatisfiesGeAt, ih bi br hφ]
  | or _ _ ih₁ ih₂ => simp [FormulaGe.openInd, SatisfiesGeAt, ih₁ bi br hφ.1, ih₂ bi br hφ.2]
  | and _ _ ih₁ ih₂ => simp [FormulaGe.openInd, SatisfiesGeAt, ih₁ bi br hφ.1, ih₂ bi br hφ.2]
  | forallInd _ _ ih =>
    simp only [FormulaGe.openInd, SatisfiesGeAt]
    exact forall_congr' fun m ↦ by
      simpa [List.cons_append] using ih (m :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsInd _ _ ih =>
    simp only [FormulaGe.openInd, SatisfiesGeAt]
    exact exists_congr fun m ↦ by
      simpa [List.cons_append] using ih (m :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | forallRing _ _ ih =>
    simp only [FormulaGe.openInd, SatisfiesGeAt]
    exact forall_congr' fun a ↦ ih bi (a :: br) (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsRing _ _ ih =>
    simp only [FormulaGe.openInd, SatisfiesGeAt]
    exact exists_congr fun a ↦ ih bi (a :: br) (by simpa [FormulaGe.IsLCAt] using hφ)

theorem satisfiesGeAt_openRing (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    {r : RingTerm ℝ} {φ : FormulaGe} (hr : r.IsLC) (hφ : φ.IsLCAt bi.length (br.length + 1)) :
    SatisfiesGeAt A α bi br (φ.openRing br.length r) ↔
      SatisfiesGeAt A α bi (br ++ [evalAlgRing A α r]) φ := by
  induction φ generalizing bi br with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [FormulaGe.openRing, SatisfiesGeAt, evalAlgRingAt_openRing A α bi br hr hφ.1,
      evalAlgRingAt_openRing A α bi br hr hφ.2]
  | not _ ih => simp [FormulaGe.openRing, SatisfiesGeAt, ih bi br hφ]
  | or _ _ ih₁ ih₂ => simp [FormulaGe.openRing, SatisfiesGeAt, ih₁ bi br hφ.1, ih₂ bi br hφ.2]
  | and _ _ ih₁ ih₂ => simp [FormulaGe.openRing, SatisfiesGeAt, ih₁ bi br hφ.1, ih₂ bi br hφ.2]
  | forallInd _ _ ih =>
    simp only [FormulaGe.openRing, SatisfiesGeAt]
    exact forall_congr' fun m ↦ ih (m :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsInd _ _ ih =>
    simp only [FormulaGe.openRing, SatisfiesGeAt]
    exact exists_congr fun m ↦ ih (m :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | forallRing _ _ ih =>
    simp only [FormulaGe.openRing, SatisfiesGeAt]
    exact forall_congr' fun a ↦ by
      simpa [List.cons_append] using ih bi (a :: br) (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsRing _ _ ih =>
    simp only [FormulaGe.openRing, SatisfiesGeAt]
    exact exists_congr fun a ↦ by
      simpa [List.cons_append] using ih bi (a :: br) (by simpa [FormulaGe.IsLCAt] using hφ)

theorem satisfiesGeAt_closeInd (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (i m : ℕ) {φ : FormulaGe} (hφ : φ.IsLCAt bi.length br.length) :
    SatisfiesGeAt A α (bi ++ [m]) br (φ.closeInd bi.length i) ↔
      SatisfiesGeAt A (α.updateInd i m) bi br φ := by
  have hind : ∀ (bi' : List ℕ) {s : IndTerm}, s.IsLCAt bi'.length →
      evalIndTermAt α.ind (bi' ++ [m]) (s.closeInd bi'.length i) =
        evalIndTermAt (α.updateInd i m).ind bi' s := by
    intro bi' s hs
    induction s with
    | fvar j => by_cases hji : j =
      i <;> simp [IndTerm.closeInd_fvar, evalIndTermAt_fvar, evalIndTermAt_bvar, hji]
    | bvar k => simp [IndTerm.closeInd_bvar, evalIndTermAt_bvar, List.getElem?_append_left hs]
    | app _ _ _ ih => simp [IndTerm.closeInd_app, evalIndTermAt_app, fun j ↦ ih j (hs j)]
  have hrt : ∀ (bi' : List ℕ) (br' : List ℝ) {t : RingTerm ℝ}, t.IsLCAt bi'.length br'.length →
      evalAlgRingAt A α (bi' ++ [m]) br' (t.closeInd bi'.length i) =
        evalAlgRingAt A (α.updateInd i m) bi' br' t := by
    intro bi' br' t ht
    induction t generalizing bi' with
    | fvar _ | bvar _ => rfl
    | oracle s => simp [RingTerm.closeInd_oracle, evalAlgRingAt_oracle, hind bi' ht]
    | app _ _ _ => simp [RingTerm.closeInd_app, evalAlgRingAt_app, fun j ↦ hind bi' (ht j)]
    | add _ _ ih₁ ih₂ => simp [RingTerm.closeInd_add, evalAlgRingAt_add, ih₁ bi' ht.1,
      ih₂ bi' ht.2]
    | neg _ ih => simp [RingTerm.closeInd_neg, evalAlgRingAt_neg, ih bi' ht]
    | mul _ _ ih₁ ih₂ => simp [RingTerm.closeInd_mul, evalAlgRingAt_mul, ih₁ bi' ht.1,
      ih₂ bi' ht.2]
    | bigSum _ _ _ ih =>
      simp only [RingTerm.closeInd_bigSum, evalAlgRingAt_bigSum, hind bi' ht.1]
      exact Finset.sum_congr rfl fun n _ ↦ by
        simpa [List.cons_append] using ih (n :: bi') (by simpa [RingTerm.isLCAt_fvar,
          RingTerm.isLCAt_bvar, RingTerm.isLCAt_oracle, RingTerm.isLCAt_app, RingTerm.isLCAt_add,
          RingTerm.isLCAt_neg, RingTerm.isLCAt_mul, RingTerm.isLCAt_bigSum] using ht.2)
  induction φ generalizing bi br with
  | eqInd s₁ s₂ =>
    simp [FormulaGe.closeInd, SatisfiesGeAt, hind bi hφ.1, hind bi hφ.2]
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [FormulaGe.closeInd, SatisfiesGeAt, hrt bi br hφ.1, hrt bi br hφ.2]
  | not _ ih => exact not_congr (ih bi br hφ)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ bi br hφ.1) (ih₂ bi br hφ.2)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ bi br hφ.1) (ih₂ bi br hφ.2)
  | forallInd _ _ ih =>
    simp only [FormulaGe.closeInd, SatisfiesGeAt]
    exact forall_congr' fun n ↦ by
      simpa [List.cons_append] using ih (n :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsInd _ _ ih =>
    simp only [FormulaGe.closeInd, SatisfiesGeAt]
    exact exists_congr fun n ↦ by
      simpa [List.cons_append] using ih (n :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | forallRing _ _ ih =>
    simp only [FormulaGe.closeInd, SatisfiesGeAt]
    exact forall_congr' fun a ↦ ih bi (a :: br) (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsRing _ _ ih =>
    simp only [FormulaGe.closeInd, SatisfiesGeAt]
    exact exists_congr fun a ↦ ih bi (a :: br) (by simpa [FormulaGe.IsLCAt] using hφ)

theorem satisfiesGeAt_closeRing (A : ℕ → ℝ) (α : Assignment ℝ) (bi : List ℕ) (br : List ℝ)
    (y : ℕ) (a : ℝ) {φ : FormulaGe} (hφ : φ.IsLCAt bi.length br.length) :
    SatisfiesGeAt A α bi (br ++ [a]) (φ.closeRing br.length y) ↔
      SatisfiesGeAt A (α.updateRing y a) bi br φ := by
  have hrt : ∀ (bi' : List ℕ) (br' : List ℝ) {t : RingTerm ℝ}, t.IsLCAt bi'.length br'.length →
      evalAlgRingAt A α bi' (br' ++ [a]) (t.closeRing br'.length y) =
        evalAlgRingAt A (α.updateRing y a) bi' br' t := by
    intro bi' br' t ht
    induction t generalizing bi' with
    | fvar z => by_cases hzy : z =
      y <;> simp [RingTerm.closeRing_fvar, evalAlgRingAt_fvar, evalAlgRingAt_bvar, hzy]
    | bvar k => simp [RingTerm.closeRing_bvar, evalAlgRingAt_bvar,
      List.getElem?_append_left ht]
    | oracle _ | app _ _ _ => rfl
    | add _ _ ih₁ ih₂ => simp [RingTerm.closeRing_add, evalAlgRingAt_add, ih₁ bi' ht.1,
      ih₂ bi' ht.2]
    | neg _ ih => simp [RingTerm.closeRing_neg, evalAlgRingAt_neg, ih bi' ht]
    | mul _ _ ih₁ ih₂ => simp [RingTerm.closeRing_mul, evalAlgRingAt_mul, ih₁ bi' ht.1,
      ih₂ bi' ht.2]
    | bigSum _ _ _ ih =>
      simp only [RingTerm.closeRing_bigSum, evalAlgRingAt_bigSum]
      exact Finset.sum_congr rfl fun n _ ↦ ih (n :: bi') (by simpa [RingTerm.isLCAt_fvar,
        RingTerm.isLCAt_bvar, RingTerm.isLCAt_oracle, RingTerm.isLCAt_app, RingTerm.isLCAt_add,
        RingTerm.isLCAt_neg, RingTerm.isLCAt_mul, RingTerm.isLCAt_bigSum] using ht.2)
  induction φ generalizing bi br with
  | eqInd _ _ => rfl
  | eqRing t₁ t₂ | geRing t₁ t₂ =>
    simp [FormulaGe.closeRing, SatisfiesGeAt, hrt bi br hφ.1, hrt bi br hφ.2]
  | not _ ih => exact not_congr (ih bi br hφ)
  | or _ _ ih₁ ih₂ => exact or_congr (ih₁ bi br hφ.1) (ih₂ bi br hφ.2)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ bi br hφ.1) (ih₂ bi br hφ.2)
  | forallInd _ _ ih =>
    simp only [FormulaGe.closeRing, SatisfiesGeAt]
    exact forall_congr' fun n ↦ ih (n :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsInd _ _ ih =>
    simp only [FormulaGe.closeRing, SatisfiesGeAt]
    exact exists_congr fun n ↦ ih (n :: bi) br (by simpa [FormulaGe.IsLCAt] using hφ)
  | forallRing _ _ ih =>
    simp only [FormulaGe.closeRing, SatisfiesGeAt]
    exact forall_congr' fun b ↦ by
      simpa [List.cons_append] using ih bi (b :: br) (by simpa [FormulaGe.IsLCAt] using hφ)
  | existsRing _ _ ih =>
    simp only [FormulaGe.closeRing, SatisfiesGeAt]
    exact exists_congr fun b ↦ by
      simpa [List.cons_append] using ih bi (b :: br) (by simpa [FormulaGe.IsLCAt] using hφ)

end Papers.arxiv_2105_07531
