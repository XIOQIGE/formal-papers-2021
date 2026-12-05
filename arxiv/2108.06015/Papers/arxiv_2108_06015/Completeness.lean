module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alrubyli, Yazeed, "Natural Deduction
   Calculus for First-Order Logic", arXiv:2108.06015 (v1), https://arxiv.org/abs/2108.06015.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06015.Soundness
public import Papers.arxiv_2108_06015.HenkinTower
public import Mathlib.ModelTheory.Encoding

import Mathlib.Order.Zorn

/-!
# Natural Deduction Calculus for First-Order Logic: Canonical Model and Completeness

This module formalizes the second half of Section 3.2 (Completeness) of Yazeed Alrubyli,
*Natural Deduction Calculus for First-Order Logic* (`arXiv:2108.06015v1`), establishing
Lindenbaum's Lemma, the canonical closed-term quotient model $\mathfrak{A} = A / {\sim}$, the Model
Existence Lemma, the cardinality bound (Lemma 3.2), and Gödel's Completeness Theorem for
First-Order Natural Deduction:

## Main declarations

- **Lemma 3.5 (Lindenbaum)**: every consistent theory is contained in a maximally consistent
  theory (`IsMaximallyConsistentTheory`, `lindenbaum_lemma`), together with deductive closure and
  connective/negation reflection laws for maximally consistent theories.
- **Lemma 3.6**: an extension of a Henkin theory in the same language is again a Henkin theory
  (`IsHenkinTheory.of_extension`).
- **Lemma 3.7 (Model Existence Lemma)**: the canonical closed-term quotient model
  $\mathfrak{A} = A / {\sim}$ (`ClosedTerm`, `closedTermEquiv`, `closedTermSetoid`,
  `closedTermEquiv_rel_congr`, `closedTermEquiv_func_congr`, `CanonicalTermModel`,
  `canonicalTermModelStructure`), the Truth Lemma (`canonicalTermModel_realize_formula_iff`,
  `canonicalTermModel_models_iff`), the Model Existence Lemma (`model_existence_lemma`), and the
  syntactic consistency–satisfiability equivalence (`isConsistent_iff_isSatisfiable`).
- **Lemma 3.2 (Cardinality Bound)**: if language $L$ has cardinality $\kappa = \max(\aleph_0,
  |L.\mathrm{Symbols}|)$ (`languageCard L`) and $\Gamma$ is a consistent set of sentences, then
  the canonical closed-term model yields a model of $\Gamma$ of cardinality $\le \kappa$
  (`card_stageConst_le`, `card_omegaConst_le`, `card_canonicalTermModel_omega_le`,
  `exists_model_card_le`, `exists_model_card_le_of_le`, `exists_model_card_le_card`).
- **Theorem 3.8 (Completeness)**: $\Gamma \models \varphi \to \Gamma \vdash \varphi$ both for
  sentences (`NDSentenceProvable.completeness`, `ndSentenceProvable_iff_models`) and for arbitrary
  $n$-variable bounded formulas (`NDProvable.completeness`, `ndProvable_iff_semanticallyEntails`),
  reducing $n$-variable formulas to sentences by freezing free variables to fresh constants and
  unfreezing the resulting natural deduction derivation via `ConstToVarMap`.

## Source correspondence

- `10593301.tex` (`arXiv:2108.06015v1`):
  - Section 3.2, Lemma 3.2 (lines 868–871): `languageCard`, `card_stageConst_le`,
    `card_omegaConst_le`, `card_canonicalTermModel_omega_le`, `exists_model_card_le`,
    `exists_model_card_le_of_le`, `exists_model_card_le_card`.
  - Section 3.2, Lemma 3.5 (Lindenbaum, lines 906–916): `IsMaximallyConsistentTheory`,
    `lindenbaum_lemma`, `IsMaximallyConsistentTheory.isDeductivelyClosedTheory`,
    `IsMaximallyConsistentTheory.ndProvable_not_iff`, `NDProvable.and_iff`,
    `IsMaximallyConsistentTheory.mem_and_iff`,
    `IsMaximallyConsistentTheory.ndProvable_imp_iff`.
  - Section 3.2, Lemma 3.6 (lines 918–920): `IsHenkinTheory.of_extension`.
  - Section 3.2, Lemma 3.7 (`\label{lem:mel}`, Model Existence Lemma, lines 922–957):
    `ClosedTerm`, `closedTermEquiv`, `closedTermEquiv_refl`, `closedTermEquiv_symm`,
    `closedTermEquiv_trans`, `closedTermSetoid`, `closedTermEquiv_rel_congr`,
    `closedTermEquiv_func_congr`, `CanonicalTermModel`, `canonicalTermModelStructure`,
    `canonicalTermModel_funMap_mk`, `canonicalTermModel_relMap_mk`,
    `canonicalTermModel_realize_formula_iff`, `canonicalTermModel_models_iff`,
    `canonicalTermModel_models_theory`, `model_existence_lemma`,
    `isConsistent_iff_isSatisfiable`.
  - Section 3.2, Theorem 3.8 (`\label{thm:completeness}`, Completeness, lines 961–966):
    `NDSentenceProvable.completeness`, `ndSentenceProvable_iff_models`,
    `NDProvable.completeness`, `ndProvable_iff_semanticallyEntails`.
-/

@[expose] public section

universe u v

namespace Papers.arxiv_2108_06015

open FirstOrder FirstOrder.Language

private lemma empty_default_eq_elim {α : Type*} :
    (default : Empty → α) = Empty.elim :=
  funext fun e ↦ e.elim

/-! ### 1. Lemma 3.5 (Lindenbaum's Lemma) and Lemma 3.6 (Extensions of Henkin Theories) -/

section Lemma3_5_and_3_6

variable {L : Language.{u, v}}

/-- **Lemma 3.5 (Maximally consistent theory)**: A theory $T_m$ is maximally consistent if it is
consistent and has no proper consistent extension $T' \supseteq T_m$. -/
def IsMaximallyConsistentTheory (T_m : L.Theory) : Prop :=
  IsConsistent T_m ∧ ∀ T' : L.Theory, T_m ⊆ T' → IsConsistent T' → T' = T_m

/-- Definitional unfolding of `IsMaximallyConsistentTheory`. -/
theorem isMaximallyConsistentTheory_def (T_m : L.Theory) :
    IsMaximallyConsistentTheory T_m =
      (IsConsistent T_m ∧ ∀ T' : L.Theory, T_m ⊆ T' → IsConsistent T' → T' = T_m) := rfl

/-- **Lemma 3.5 (Lindenbaum's Lemma)**: Each consistent theory $T$ is contained in a maximally
consistent theory $T_m$. -/
theorem lindenbaum_lemma (T : L.Theory) (hcons : IsConsistent T) :
    ∃ T_m : L.Theory, T ⊆ T_m ∧ IsMaximallyConsistentTheory T_m := by
  let A : Set L.Theory := { T' : L.Theory | T ⊆ T' ∧ IsConsistent T' }
  have hchain : ∀ c ⊆ A, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ A, ∀ T' ∈ c, T' ⊆ ub := by
    intro c hcA hc hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun T' hT' ↦ Set.subset_sUnion_of_mem hT'⟩
    · obtain ⟨T₀, hT₀⟩ := hne
      exact (hcA hT₀).1.trans (Set.subset_sUnion_of_mem hT₀)
    · intro hbot
      obtain ⟨F, hFsub, hFbot⟩ := NDProvable.exists_finset hbot
      have hFmem : ∀ H : Finset L.Sentence, (H : L.Theory) ⊆ ⋃₀ c →
          ∃ U ∈ c, (H : L.Theory) ⊆ U := by
        classical
        intro H; induction H using Finset.induction_on with
        | empty => intro _; obtain ⟨U₀, hU₀⟩ := hne; exact ⟨U₀, hU₀, by simp⟩
        | @insert a H _ ih =>
          intro hH
          obtain ⟨U₁, hU₁, hHU₁⟩ := ih ((Finset.coe_subset.2 (Finset.subset_insert a H)).trans hH)
          obtain ⟨U₂, hU₂, haU₂⟩ :=
            Set.mem_sUnion.1 (hH (Finset.mem_coe.2 (Finset.mem_insert_self a H)))
          rcases hc.total hU₁ hU₂ with h12 | h21
          · exact ⟨U₂, hU₂, by simp [Set.insert_subset_iff, haU₂, hHU₁.trans h12]⟩
          · exact ⟨U₁, hU₁, by simp [Set.insert_subset_iff, h21 haU₂, hHU₁]⟩
      obtain ⟨U, hUc, hFU⟩ := hFmem F hFsub
      exact (hcA hUc).2 (hFbot.mono hFU)
  obtain ⟨T_m, hTT_m, hmax⟩ := zorn_subset_nonempty A hchain T ⟨Set.Subset.rfl, hcons⟩
  refine ⟨T_m, hTT_m, hmax.prop.2, fun T' hsub hT'cons ↦ ?_⟩
  exact (hmax.eq_of_subset ⟨hTT_m.trans hsub, hT'cons⟩ hsub).symm

/-- For a maximally consistent theory $T_m$ and any sentence $\varphi$, either $\varphi \in T_m$
or $\lnot\varphi$ is derivable from $T_m$. -/
theorem IsMaximallyConsistentTheory.mem_or_ndProvable_not {T_m : L.Theory}
    (h : IsMaximallyConsistentTheory T_m) (φ : L.Sentence) :
    φ ∈ T_m ∨ NDProvable T_m φ.not := by
  by_cases hcons : IsConsistent (insert φ T_m)
  · have heq := h.2 (insert φ T_m) (Set.subset_insert φ T_m) hcons
    exact .inl (heq ▸ Set.mem_insert φ T_m)
  · rw [isConsistent_def, Classical.not_not] at hcons
    exact .inr (.notIntro hcons)

/-- Every maximally consistent theory is deductively closed. -/
theorem IsMaximallyConsistentTheory.isDeductivelyClosedTheory {T_m : L.Theory}
    (h : IsMaximallyConsistentTheory T_m) :
    IsDeductivelyClosedTheory T_m := by
  intro φ hφ
  rcases h.mem_or_ndProvable_not φ with hmem | hnot
  · exact hmem
  · exact (h.1 (.botIntro hφ hnot)).elim

/-- For a maximally consistent theory $T_m$,
$\varphi \in T_m \leftrightarrow T_m \vdash \varphi$. -/
theorem IsMaximallyConsistentTheory.mem_iff_ndProvable {T_m : L.Theory}
    (h : IsMaximallyConsistentTheory T_m) (φ : L.Sentence) :
    φ ∈ T_m ↔ NDProvable T_m φ :=
  h.isDeductivelyClosedTheory.mem_iff_ndProvable φ

/-- For a maximally consistent theory $T_m$ and any sentence $\varphi$, either
$T_m \vdash \varphi$ or $T_m \vdash \lnot\varphi$. -/
theorem IsMaximallyConsistentTheory.ndProvable_or_not {T_m : L.Theory}
    (h : IsMaximallyConsistentTheory T_m) (φ : L.Sentence) :
    NDProvable T_m φ ∨ NDProvable T_m φ.not :=
  (h.mem_or_ndProvable_not φ).imp (fun hmem ↦ .premise hmem) id

/-- For a maximally consistent theory $T_m$, $T_m \vdash \lnot\varphi \leftrightarrow
T_m \nvdash \varphi$. -/
theorem IsMaximallyConsistentTheory.ndProvable_not_iff {T_m : L.Theory}
    (h : IsMaximallyConsistentTheory T_m) (φ : L.Sentence) :
    NDProvable T_m φ.not ↔ ¬ NDProvable T_m φ := by
  refine ⟨fun hnot hφ ↦ h.1 (.botIntro hφ hnot), fun hnot ↦ ?_⟩
  rcases h.ndProvable_or_not φ with hφ | hφnot
  · exact (hnot hφ).elim
  · exact hφnot

/-- For any context $\Gamma$,
$\Gamma \vdash \delta \land \tau \leftrightarrow
(\Gamma \vdash \delta \land \Gamma \vdash \tau)$. -/
theorem NDProvable.and_iff {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    (δ τ : L.BoundedFormula Empty n) :
    NDProvable Γ (δ ⊓ τ) ↔ (NDProvable Γ δ ∧ NDProvable Γ τ) :=
  ⟨fun hand ↦ ⟨.andElimLeft hand, .andElimRight hand⟩, fun ⟨hδ, hτ⟩ ↦ .andIntro hδ hτ⟩

/-- For a maximally consistent theory $T_m$,
$(\delta \land \tau) \in T_m \leftrightarrow (\delta \in T_m \land \tau \in T_m)$. -/
theorem IsMaximallyConsistentTheory.mem_and_iff {T_m : L.Theory}
    (h : IsMaximallyConsistentTheory T_m) (δ τ : L.Sentence) :
    (δ ⊓ τ) ∈ T_m ↔ (δ ∈ T_m ∧ τ ∈ T_m) := by
  simp only [h.mem_iff_ndProvable]
  exact NDProvable.and_iff δ τ

/-- For a maximally consistent theory $T_m$,
$T_m \vdash \delta \to \tau \leftrightarrow (T_m \vdash \delta \to T_m \vdash \tau)$. -/
theorem IsMaximallyConsistentTheory.ndProvable_imp_iff {T_m : L.Theory}
    (h : IsMaximallyConsistentTheory T_m) (δ τ : L.Sentence) :
    NDProvable T_m (δ ⟹ τ) ↔ (NDProvable T_m δ → NDProvable T_m τ) := by
  refine ⟨fun himp hδ ↦ .impElim himp hδ, fun himp ↦ ?_⟩
  rcases h.ndProvable_or_not δ with hδ | hnotδ
  · exact .impIntro (NDProvable.reiterateSubproof δ (himp hδ))
  · refine .impIntro (NDProvable.exFalso ?_)
    exact .botIntro (.premise (Set.mem_insert δ T_m)) (NDProvable.reiterateSubproof δ hnotδ)

/-- **Lemma 3.6**: An extension of a Henkin theory with the same language is again a Henkin
theory. -/
theorem IsHenkinTheory.of_extension {T T' : L.Theory} (hT : IsHenkinTheory T)
    (hext : IsTheoryExtension T T') : IsHenkinTheory T' :=
  fun φ ↦ let ⟨c, hc⟩ := hT φ; ⟨c, hext hc⟩

end Lemma3_5_and_3_6

/-! ### 2. Lemma 3.7 (Model Existence Lemma) and the Canonical Closed-Term Model -/

section Lemma3_7

variable {L : Language.{u, v}}

/-- The set $A = \{t \in L_m \mid t\text{ is closed}\}$ of closed terms of a language $L$. -/
abbrev ClosedTerm (L : Language.{u, v}) : Type u :=
  L.Term Empty

/-- A closed term $t \in L.\mathrm{Term}\ \mathrm{Empty}$ viewed as a term at bound-variable level
$0$. -/
def closedTermToTerm0 (t : ClosedTerm L) : L.Term (Empty ⊕ Fin 0) :=
  t.relabel Sum.inl

/-- Definitional unfolding of `closedTermToTerm0`. -/
theorem closedTermToTerm0_def (t : ClosedTerm L) :
    closedTermToTerm0 t = t.relabel Sum.inl := rfl

/-- The provable-equality relation $t \sim s \leftrightarrow T_m \vdash t = s$ on closed terms
$t, s \in A$. -/
def closedTermEquiv (T_m : L.Theory) (t s : ClosedTerm L) : Prop :=
  NDProvable T_m ((closedTermToTerm0 t).bdEqual (closedTermToTerm0 s))

/-- Definitional unfolding of `closedTermEquiv`. -/
theorem closedTermEquiv_def (T_m : L.Theory) (t s : ClosedTerm L) :
    closedTermEquiv T_m t s =
      NDProvable T_m ((closedTermToTerm0 t).bdEqual (closedTermToTerm0 s)) := rfl

/-- **Lemma 3.7, Assertion (a) (Reflexivity)**: $t \sim t$ for every closed term $t$. -/
theorem closedTermEquiv_refl (T_m : L.Theory) (t : ClosedTerm L) :
    closedTermEquiv T_m t t :=
  .eqRefl (closedTermToTerm0 t)

/-- **Lemma 3.7, Assertion (a) (Symmetry)**: $t \sim s \to s \sim t$. -/
theorem closedTermEquiv_symm {T_m : L.Theory} {t s : ClosedTerm L}
    (h : closedTermEquiv T_m t s) : closedTermEquiv T_m s t :=
  .impElim (.eqSymm (closedTermToTerm0 t) (closedTermToTerm0 s)) h

/-- **Lemma 3.7, Assertion (a) (Transitivity)**: $t \sim s \to s \sim u \to t \sim u$. -/
theorem closedTermEquiv_trans {T_m : L.Theory} {t s u : ClosedTerm L}
    (h₁ : closedTermEquiv T_m t s) (h₂ : closedTermEquiv T_m s u) :
    closedTermEquiv T_m t u :=
  .impElim (.impElim (.eqTrans (closedTermToTerm0 t) (closedTermToTerm0 s) (closedTermToTerm0 u))
    h₁) h₂

/-- **Lemma 3.7, Assertion (a)**: The relation $t \sim s$ defined by $T_m \vdash t = s$ on closed
terms $A$ is an equivalence relation. -/
def closedTermSetoid (T_m : L.Theory) : Setoid (ClosedTerm L) where
  r := closedTermEquiv T_m
  iseqv :=
    { refl := closedTermEquiv_refl T_m
      symm := closedTermEquiv_symm
      trans := closedTermEquiv_trans }

private lemma ndProvable_foldr_imp_elim {T_m : L.Theory} {l : List L.Sentence} {ψ : L.Sentence}
    (h : NDProvable T_m (l.foldr BoundedFormula.imp ψ))
    (hl : ∀ φ ∈ l, NDProvable T_m φ) : NDProvable T_m ψ := by
  induction l with
  | nil => exact h
  | cons a t ih =>
    exact ih (.impElim h (hl a (List.mem_cons_self ..)))
      fun φ hφ ↦ hl φ (List.mem_cons_of_mem a hφ)

/-- **Lemma 3.7, Assertion (b) (Relation congruence)**: If $t_i \sim s_i$ for all $i \le p$ and
$\langle t_1, \dots, t_p \rangle \in \hat{P}$ (i.e. $T_m \vdash P(t_1, \dots, t_p)$), then
$\langle s_1, \dots, s_p \rangle \in \hat{P}$ (i.e. $T_m \vdash P(s_1, \dots, s_p)$). -/
theorem closedTermEquiv_rel_congr {T_m : L.Theory} {p : ℕ} (P : L.Relations p)
    {ts ss : Fin p → ClosedTerm L} (heq : ∀ i, closedTermEquiv T_m (ts i) (ss i))
    (hP : NDProvable T_m (BoundedFormula.rel P fun i ↦ closedTermToTerm0 (ts i))) :
    NDProvable T_m (BoundedFormula.rel P fun i ↦ closedTermToTerm0 (ss i)) := by
  refine .impElim (ndProvable_foldr_imp_elim
    (.relCong P (fun i ↦ closedTermToTerm0 (ts i)) (fun i ↦ closedTermToTerm0 (ss i))) ?_) hP
  intro φ hφ
  rw [List.mem_ofFn] at hφ
  obtain ⟨i, rfl⟩ := hφ
  exact heq i

/-- **Lemma 3.7, Assertion (b) (Function congruence)**: If $t_i \sim s_i$ for all $i \le k$, then
$\hat{f}(t_1, \dots, t_k) \sim \hat{f}(s_1, \dots, s_k)$. -/
theorem closedTermEquiv_func_congr {T_m : L.Theory} {k : ℕ} (f : L.Functions k)
    {ts ss : Fin k → ClosedTerm L} (heq : ∀ i, closedTermEquiv T_m (ts i) (ss i)) :
    closedTermEquiv T_m (Term.func f ts) (Term.func f ss) := by
  change NDProvable T_m
    ((Term.func f fun i ↦ closedTermToTerm0 (ts i)).bdEqual
      (Term.func f fun i ↦ closedTermToTerm0 (ss i)))
  refine ndProvable_foldr_imp_elim
    (.funcCong f (fun i ↦ closedTermToTerm0 (ts i)) (fun i ↦ closedTermToTerm0 (ss i))) ?_
  intro φ hφ
  rw [List.mem_ofFn] at hφ
  obtain ⟨i, rfl⟩ := hφ
  exact heq i

/-- **Lemma 3.7 (Canonical / Closed-Term Quotient Model $\mathfrak{A} = A / {\sim}$)**:
The carrier of the canonical term model associated to a theory $T_m$. -/
abbrev CanonicalTermModel (T_m : L.Theory) : Type u :=
  Quotient (closedTermSetoid T_m)

/-- The first-order `L.Structure` on `CanonicalTermModel T_m` with operations
$\tilde{f}([t_1], \dots, [t_k]) = [f(t_1, \dots, t_k)]$,
$\tilde{P}([t_1], \dots, [t_p]) \leftrightarrow T_m \vdash P(t_1, \dots, t_p)$, and
$\tilde{c} = [c]$. -/
@[instance_reducible]
noncomputable instance canonicalTermModelStructure (T_m : L.Theory) :
    L.Structure (CanonicalTermModel T_m) where
  funMap f xs := Quotient.mk (closedTermSetoid T_m) (Term.func f fun i ↦ Quotient.out (xs i))
  RelMap P xs :=
    NDProvable T_m (BoundedFormula.rel P fun i ↦ closedTermToTerm0 (Quotient.out (xs i)))

/-- In `CanonicalTermModel T_m`, $\tilde{f}([t_1], \dots, [t_k]) = [f(t_1, \dots, t_k)]$. -/
@[simp]
theorem canonicalTermModel_funMap_mk (T_m : L.Theory) {k : ℕ} (f : L.Functions k)
    (ts : Fin k → ClosedTerm L) :
    Structure.funMap f (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts i)) =
      Quotient.mk (closedTermSetoid T_m) (Term.func f ts) := by
  apply Quotient.sound
  exact closedTermEquiv_func_congr f fun i ↦
    Quotient.exact (Quotient.out_eq (Quotient.mk (closedTermSetoid T_m) (ts i)))

/-- In `CanonicalTermModel T_m`, $\langle [t_1], \dots, [t_p] \rangle \in \tilde{P} \leftrightarrow
T_m \vdash P(t_1, \dots, t_p)$. -/
@[simp]
theorem canonicalTermModel_relMap_mk (T_m : L.Theory) {p : ℕ} (P : L.Relations p)
    (ts : Fin p → ClosedTerm L) :
    Structure.RelMap P (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts i)) ↔
      NDProvable T_m (BoundedFormula.rel P fun i ↦ closedTermToTerm0 (ts i)) := by
  constructor
  · intro h
    exact closedTermEquiv_rel_congr P
      (fun i ↦ Quotient.exact (Quotient.out_eq (Quotient.mk (closedTermSetoid T_m) (ts i)))) h
  · intro h
    exact closedTermEquiv_rel_congr P
      (fun i ↦ closedTermEquiv_symm
        (Quotient.exact (Quotient.out_eq (Quotient.mk (closedTermSetoid T_m) (ts i))))) h

/-- Any Henkin theory $T_m$ has at least one constant symbol (a witness for $\exists x\,\bot$), so
its canonical term model `CanonicalTermModel T_m` is nonempty. -/
theorem IsHenkinTheory.nonempty_canonicalTermModel {T_m : L.Theory} (h : IsHenkinTheory T_m) :
    Nonempty (CanonicalTermModel T_m) := by
  obtain ⟨c, _⟩ := h ⊥
  exact ⟨Quotient.mk (closedTermSetoid T_m) (Term.func (l := 0) c ![])⟩

/-! #### Simultaneous substitution of closed terms into bounded formulas for the Truth Lemma -/

/-- Variable substitution map replacing the first $n$ bound variables by closed terms
$t_1, \dots, t_n$ and shifting the remaining $d$ bound variables down by $n$. -/
def substClosedVar {n d : ℕ} (ts : Fin n → ClosedTerm L) :
    Empty ⊕ Fin (n + d) → L.Term (Empty ⊕ Fin d)
  | .inl e => e.elim
  | .inr i =>
    if h : i.val < n then (ts ⟨i.val, h⟩).relabel Sum.inl
    else Term.var (.inr ⟨i.val - n, by omega⟩)

/-- Simultaneous substitution of closed terms $t_1, \dots, t_n$ for the first $n$ bound variables
of a term in `L.Term (Empty ⊕ Fin (n + d))`. -/
def substClosedTerm {n d : ℕ} (ts : Fin n → ClosedTerm L)
    (t : L.Term (Empty ⊕ Fin (n + d))) : L.Term (Empty ⊕ Fin d) :=
  t.subst (substClosedVar ts)

/-- Simultaneous substitution $\alpha(t_1, \dots, t_n)$ of closed terms $t_1, \dots, t_n$ for the
first $n$ bound variables of a formula $\alpha \in L.\mathrm{BoundedFormula}\ \mathrm{Empty}\
(n + d)$. -/
def substClosedFormula {n : ℕ} (ts : Fin n → ClosedTerm L) :
    ∀ {d : ℕ}, L.BoundedFormula Empty (n + d) → L.BoundedFormula Empty d
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (substClosedTerm ts t₁) (substClosedTerm ts t₂)
  | _, .rel R us => .rel R fun i ↦ substClosedTerm ts (us i)
  | _, .imp φ₁ φ₂ => (substClosedFormula ts φ₁).imp (substClosedFormula ts φ₂)
  | _, .all φ => (substClosedFormula ts φ).all

private lemma substIdxTerm_relabel_inl {k n : ℕ} (hk : k ≤ n)
    (u : L.Term (Empty ⊕ Fin k)) (w : ClosedTerm L) :
    (w.relabel (Sum.inl : Empty → Empty ⊕ Fin (n + 1))).substIdx hk u =
      w.relabel (Sum.inl : Empty → Empty ⊕ Fin n) := by
  induction w with
  | var e => exact e.elim
  | func f ws ih => simp only [Term.relabel, Term.substIdx_func, ih]

private lemma substClosedTerm_snoc {n d : ℕ}
    (ts : Fin n → ClosedTerm L) (u : ClosedTerm L)
    (t : L.Term (Empty ⊕ Fin (n + 1 + d))) :
    (substClosedTerm (n := n) (d := d + 1) ts
      (t.relabel (Sum.map id (Fin.castLE (by omega))))).substIdx (Nat.zero_le d)
        (closedTermToTerm0 u) =
      substClosedTerm (n := n + 1) (d := d) (Fin.snoc ts u) t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [Term.relabel, Sum.map_inr, substClosedTerm, Term.subst, substClosedVar,
      Fin.val_castLE]
    by_cases hlt : i.val < n
    · have hlt' : i.val < n + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      rw [substIdxTerm_relabel_inl]
      have hi : (⟨i.val, hlt'⟩ : Fin (n + 1)) = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
      rw [hi, Fin.snoc_castSucc]
    · by_cases hlt' : i.val < n + 1
      · simp only [hlt, hlt', ↓reduceDIte]
        have hi : (⟨i.val, hlt'⟩ : Fin (n + 1)) = Fin.last n := Fin.ext (by simp; omega)
        rw [hi, Fin.snoc_last]
        simp only [Term.substIdx_var_inr, Nat.not_lt_zero, ↓reduceDIte]
        have h0 : i.val - n = 0 := by omega
        simp only [h0, ↓reduceDIte, closedTermToTerm0, Term.relabel_relabel]
        rfl
      · simp only [hlt, hlt', ↓reduceDIte, Term.substIdx_var_inr,
          Nat.not_lt_zero, ↓reduceDIte]
        have hne : i.val - n ≠ 0 := by omega
        simp only [hne, ↓reduceDIte]
        congr 2
  | func f us ih =>
    simp only [Term.relabel, substClosedTerm, Term.subst, Term.substIdx_func]
    congr 1; ext i; exact ih i

private lemma substClosedFormula_snoc_zero {n : ℕ}
    (ts : Fin n → ClosedTerm L) (u : ClosedTerm L)
    (φ : L.BoundedFormula Empty (n + 1)) :
    (substClosedFormula (d := 1) ts φ).substIdxLast (closedTermToTerm0 u) =
      substClosedFormula (d := 0) (Fin.snoc ts u) φ := by
  have hgen : ∀ (m : ℕ) (ψ : L.BoundedFormula Empty m) (d : ℕ) (hm : m = n + 1 + d),
      (substClosedFormula (n := n) (d := d + 1) ts ((hm ▸ ψ).castLE (by omega))).substIdx
        (Nat.zero_le d) (closedTermToTerm0 u) =
        substClosedFormula (n := n + 1) (d := d) (Fin.snoc ts u) (hm ▸ ψ) := by
    intro m ψ; induction ψ with
    | falsum => intro d hm; subst hm; simp [substClosedFormula]
    | equal t₁ t₂ =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substClosedFormula, BoundedFormula.substIdx_equal,
        substClosedTerm_snoc]
    | rel R us =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substClosedFormula, BoundedFormula.substIdx_rel,
        Function.comp_apply, substClosedTerm_snoc]
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substClosedFormula, BoundedFormula.substIdx_imp]
      exact congrArg₂ BoundedFormula.imp (ih₁ d rfl) (ih₂ d rfl)
    | all ψ ih =>
      intro d hm; subst hm
      simp only [BoundedFormula.castLE, substClosedFormula, BoundedFormula.substIdx_all]
      exact congrArg BoundedFormula.all (ih (d + 1) rfl)
  simpa [BoundedFormula.substIdxLast_def] using hgen (n + 1) φ 0 rfl

@[simp]
theorem substClosedFormula_zero (σ : L.Sentence) :
    substClosedFormula (n := 0) (d := 0) (default : Fin 0 → ClosedTerm L) σ = σ := by
  have hterm : ∀ (d : ℕ) (t : L.Term (Empty ⊕ Fin (0 + d))),
      substClosedTerm (n := 0) (d := d) (default : Fin 0 → ClosedTerm L) t =
        t.relabel (Sum.map id (Fin.castLE (Nat.zero_add d).le)) := by
    intro d t; induction t with
    | var x =>
      rcases x with e | i; · exact e.elim
      simp only [substClosedTerm, Term.subst, substClosedVar, Nat.not_lt_zero, ↓reduceDIte,
        Nat.sub_zero, Term.relabel, Sum.map_inr]
      rfl
    | func f us ih =>
      simp only [substClosedTerm, Term.subst, Term.relabel]; congr 1; ext i; exact ih i
  have hgen : ∀ (m : ℕ) (ψ : L.BoundedFormula Empty m) (d : ℕ) (hm : m = 0 + d),
      substClosedFormula (n := 0) (d := d) (default : Fin 0 → ClosedTerm L) (hm ▸ ψ) =
        (hm ▸ ψ).castLE (Nat.zero_add d).le := by
    intro m ψ; induction ψ with
    | falsum => intro d hm; subst hm; simp [substClosedFormula]
    | equal t₁ t₂ =>
      intro d hm; subst hm; simp only [substClosedFormula, BoundedFormula.castLE, hterm]
    | rel R us =>
      intro d hm; subst hm
      simp only [substClosedFormula, BoundedFormula.castLE]
      congr 1; funext i; exact hterm d (us i)
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro d hm; subst hm
      simp only [substClosedFormula, BoundedFormula.castLE, ih₁ d rfl, ih₂ d rfl]
    | all ψ ih =>
      intro d hm; subst hm
      simp only [substClosedFormula, BoundedFormula.castLE, ih (d + 1) rfl]
  simpa using hgen 0 σ 0 rfl

private lemma canonicalTermModel_realize_term (T_m : L.Theory) {n : ℕ}
    (ts : Fin n → ClosedTerm L) (t : L.Term (Empty ⊕ Fin n)) :
    Term.realize (Sum.elim Empty.elim fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts i)) t =
      Quotient.mk (closedTermSetoid T_m) (t.subst (Sum.elim Empty.elim ts)) := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rfl
  | func f us ih =>
    simp only [Term.realize_func, Term.subst, ih]
    exact canonicalTermModel_funMap_mk T_m f fun i ↦ (us i).subst (Sum.elim Empty.elim ts)

private lemma closedTermToTerm0_subst_eq_substClosedTerm {n : ℕ}
    (ts : Fin n → ClosedTerm L) (t : L.Term (Empty ⊕ Fin n)) :
    closedTermToTerm0 (t.subst (Sum.elim Empty.elim ts)) = substClosedTerm (d := 0) ts t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp [closedTermToTerm0, substClosedTerm, substClosedVar, i.isLt]
  | func f us ih =>
    simp only [closedTermToTerm0, Term.subst, Term.relabel, substClosedTerm]
    congr 1; ext i; exact ih i

private lemma ndProvable_all_of_henkinWitness {T_m : L.Theory} {ψ : L.BoundedFormula Empty 1}
    {c : L.Constants} (hwit : NDProvable T_m (henkinWitnessSentence ψ.not c))
    (hψc : NDProvable T_m (ψ.substIdxLast (constTerm0 c))) :
    NDProvable T_m ψ.all := by
  have hsub_not : ψ.not.substIdxLast (constTerm0 c) = (ψ.substIdxLast (constTerm0 c)).not := by
    change (ψ.imp .falsum).substIdx le_rfl (constTerm0 c) =
      (ψ.substIdx le_rfl (constTerm0 c)).imp .falsum
    rw [BoundedFormula.substIdx_imp, BoundedFormula.substIdx_falsum]
  rw [henkinWitnessSentence_def, hsub_not] at hwit
  have hnotex : NDProvable T_m ψ.not.ex.not := by
    refine .notIntro ?_
    have h1 : NDProvable (insert ψ.not.ex T_m) (ψ.substIdxLast (constTerm0 c)).not :=
      .impElim (NDProvable.reiterateSubproof ψ.not.ex hwit) (.premise (Set.mem_insert _ _))
    exact .botIntro (NDProvable.reiterateSubproof ψ.not.ex hψc) h1
  simp only [BoundedFormula.ex] at hnotex
  have hall_nn : NDProvable T_m ψ.not.not.all := .notElim hnotex
  have hlift : NDProvable (BoundedFormula.liftAt 1 0 '' T_m) (ψ.not.not.all.liftAt 1 0) :=
    .liftAt hall_nn
  have hall_eq : ψ.not.not.all.liftAt 1 0 = (ψ.not.not.liftAt 1 0).all := by
    simp [BoundedFormula.liftAt, BoundedFormula.mapTermRel]
  rw [hall_eq] at hlift
  have helim := NDProvable.allElim (Term.var (.inr (Fin.last 0))) hlift
  rw [substLast_liftAt0 ψ.not.not] at helim
  exact .allIntro (.notElim helim)

/-- **Lemma 3.7 (Truth Lemma for Formulas in the Canonical Term Model $\mathfrak{A}$)**:
For any maximally consistent Henkin theory $T_m$, an $n$-variable formula $\alpha$ is realized at
$([t_1], \dots, [t_n])$ in $\mathfrak{A} = \mathrm{CanonicalTermModel}(T_m)$ if and only if
$T_m \vdash \alpha(t_1, \dots, t_n)$. -/
theorem canonicalTermModel_realize_formula_iff {T_m : L.Theory}
    (hmax : IsMaximallyConsistentTheory T_m) (hhenkin : IsHenkinTheory T_m) :
    ∀ {n : ℕ} (α : L.BoundedFormula Empty n) (ts : Fin n → ClosedTerm L),
      α.Realize Empty.elim (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts i)) ↔
        NDProvable T_m (substClosedFormula (d := 0) ts α) := by
  intro n α; induction α with
  | falsum =>
    intro ts
    exact ⟨False.elim, fun h ↦ by simp only [substClosedFormula] at h; exact hmax.1 h⟩
  | equal t₁ t₂ =>
    intro ts
    simp only [BoundedFormula.Realize, substClosedFormula, canonicalTermModel_realize_term,
      Quotient.eq]
    change NDProvable T_m (BoundedFormula.equal (closedTermToTerm0 _) (closedTermToTerm0 _)) ↔ _
    rw [closedTermToTerm0_subst_eq_substClosedTerm, closedTermToTerm0_subst_eq_substClosedTerm]
  | rel P us =>
    intro ts
    simp only [BoundedFormula.Realize, substClosedFormula, canonicalTermModel_realize_term]
    rw [canonicalTermModel_relMap_mk]
    simp only [closedTermToTerm0_subst_eq_substClosedTerm]
  | imp α₁ α₂ ih₁ ih₂ =>
    intro ts
    simp only [BoundedFormula.realize_imp, substClosedFormula, ih₁, ih₂, hmax.ndProvable_imp_iff]
  | @all n α ih =>
    intro ts
    simp only [BoundedFormula.realize_all, substClosedFormula]
    let ψ : L.BoundedFormula Empty 1 := substClosedFormula (d := 1) ts α
    constructor
    · intro hall
      obtain ⟨c, hc⟩ := hhenkin ψ.not
      let cClosed : ClosedTerm L := Term.func (l := 0) c ![]
      let ts' : Fin (n + 1) → ClosedTerm L := Fin.snoc ts cClosed
      have hinst : α.Realize Empty.elim (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts' i)) := by
        have heq : (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts' i)) =
            Fin.snoc (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts i))
              (Quotient.mk (closedTermSetoid T_m) cClosed) := by
          ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [ts']
        rw [heq]
        exact hall (Quotient.mk (closedTermSetoid T_m) cClosed)
      have hprov : NDProvable T_m (substClosedFormula (d := 0) ts' α) := (ih ts').1 hinst
      rw [← substClosedFormula_snoc_zero ts cClosed α] at hprov
      have hconst : closedTermToTerm0 cClosed = constTerm0 c :=
        congrArg (Term.func c) (Subsingleton.elim _ _)
      rw [hconst] at hprov
      exact ndProvable_all_of_henkinWitness (.premise hc) hprov
    · intro hall a
      obtain ⟨u, rfl⟩ := Quotient.exists_rep a
      let ts' : Fin (n + 1) → ClosedTerm L := Fin.snoc ts u
      have heq : Fin.snoc (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts i))
          (Quotient.mk (closedTermSetoid T_m) u) =
          (fun i ↦ Quotient.mk (closedTermSetoid T_m) (ts' i)) := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [ts']
      rw [heq, ih ts', ← substClosedFormula_snoc_zero ts u α]
      exact .allElim (closedTermToTerm0 u) hall

/-- **Lemma 3.7 (Truth Lemma for Sentences in $\mathfrak{A}$)**:
For any maximally consistent Henkin theory $T_m$ and sentence $\alpha$,
$\mathfrak{A} \models \alpha \leftrightarrow T_m \vdash \alpha$. -/
theorem canonicalTermModel_models_iff {T_m : L.Theory}
    (hmax : IsMaximallyConsistentTheory T_m) (hhenkin : IsHenkinTheory T_m) (α : L.Sentence) :
    CanonicalTermModel T_m ⊨ α ↔ NDProvable T_m α := by
  let d0 : Fin 0 → ClosedTerm L := default
  have ht := canonicalTermModel_realize_formula_iff hmax hhenkin α d0
  rw [substClosedFormula_zero] at ht
  have hxs : (default : Fin 0 → CanonicalTermModel T_m) =
      (fun i ↦ Quotient.mk (closedTermSetoid T_m) (d0 i)) := funext fun i ↦ i.elim0
  simpa only [Sentence.Realize, Formula.Realize, empty_default_eq_elim, hxs] using ht

/-- The canonical closed-term model $\mathfrak{A} = \mathrm{CanonicalTermModel}(T_m)$ of a
maximally consistent Henkin theory $T_m$ is a model of $T_m$. -/
theorem canonicalTermModel_models_theory {T_m : L.Theory}
    (hmax : IsMaximallyConsistentTheory T_m) (hhenkin : IsHenkinTheory T_m) :
    CanonicalTermModel T_m ⊨ T_m := by
  rw [Theory.model_iff]
  intro α hα
  exact (canonicalTermModel_models_iff hmax hhenkin α).2 (.premise hα)

private theorem exists_canonicalTermModel_omega (Γ : L.Theory) (hcons : IsConsistent Γ) :
    ∃ T_m : (OmegaLanguage L).Theory,
      Nonempty (CanonicalTermModel T_m) ∧
      CanonicalTermModel T_m ⊨ (baseToOmegaLHom L).onTheory Γ := by
  let T : L.Theory := deductiveClosure Γ
  have hTcons : IsConsistent T := (isConsistent_deductiveClosure_iff Γ).2 hcons
  have hωcons : IsConsistent (omegaTheory T) :=
    (isConservativeExtension_omegaTheory T).isConsistent_iff.2 hTcons
  obtain ⟨T_m, hωT_m, hT_m_max⟩ := lindenbaum_lemma (omegaTheory T) hωcons
  have hT_m_henkin : IsHenkinTheory T_m :=
    (isHenkinTheory_omegaTheory T).of_extension hωT_m
  have hne : Nonempty (CanonicalTermModel T_m) := hT_m_henkin.nonempty_canonicalTermModel
  have hmod_Tm : CanonicalTermModel T_m ⊨ T_m :=
    canonicalTermModel_models_theory hT_m_max hT_m_henkin
  have hsub : (baseToOmegaLHom L).onTheory Γ ⊆ T_m :=
    ((Set.image_mono (subset_deductiveClosure Γ)).trans
      (isLanguageExtension_omegaTheory T)).trans hωT_m
  exact ⟨T_m, hne, Theory.Model.mono hmod_Tm hsub⟩

/-- **Lemma 3.7 (Model Existence Lemma)**: If $\Gamma$ is a consistent set of sentences, then
$\Gamma$ has a model (`Γ.IsSatisfiable`). -/
theorem model_existence_lemma (Γ : L.Theory) (hcons : IsConsistent Γ) :
    Γ.IsSatisfiable := by
  obtain ⟨T_m, _, _⟩ := exists_canonicalTermModel_omega Γ hcons
  exact Theory.isSatisfiable_of_isSatisfiable_onTheory (baseToOmegaLHom L)
    (Theory.Model.isSatisfiable (CanonicalTermModel T_m))

/-- Syntactic consistency in natural deduction is equivalent to semantic satisfiability
(combining Soundness Theorem 3.1 and the Model Existence Lemma 3.7). -/
theorem isConsistent_iff_isSatisfiable (Γ : L.Theory) :
    IsConsistent Γ ↔ Γ.IsSatisfiable := by
  refine ⟨model_existence_lemma Γ, ?_⟩
  rintro ⟨M⟩ hbot
  exact (NDSentenceProvable.soundness hbot).realize_sentence M

end Lemma3_7

/-! ### 3. Lemma 3.2: Cardinality Bound for the Canonical Closed-Term Model -/

section Lemma3_2

open Cardinal

variable {L : Language.{u, v}}

/-- The cardinality $\kappa = \max(\aleph_0, |L.\mathrm{Symbols}|)$ of a first-order language $L$
(counting its $\aleph_0$ logical symbols and variables together with its non-logical symbols). -/
noncomputable def languageCard (L : Language.{u, v}) : Cardinal.{max u v} :=
  max ℵ₀ L.card

/-- Definitional unfolding of `languageCard`. -/
theorem languageCard_def (L : Language.{u, v}) :
    languageCard L = max ℵ₀ L.card := rfl

theorem aleph0_le_languageCard (L : Language.{u, v}) :
    ℵ₀ ≤ languageCard L :=
  le_max_left _ _

theorem card_le_languageCard (L : Language.{u, v}) :
    L.card ≤ languageCard L :=
  le_max_right _ _

theorem languageCard_eq_of_aleph0_le (L : Language.{u, v}) (h : ℵ₀ ≤ L.card) :
    languageCard L = L.card :=
  max_eq_right h

private theorem card_withConstants_same_univ (L : Language.{u, v}) (α : Type (max u v)) :
    L[[α]].card = L.card + #α := by
  simp only [withConstants, card_sum, card_constantsOn, Cardinal.lift_id]

private theorem card_boundedFormula_one_le (L' : Language.{max u v, v})
    (hL' : L'.card ≤ languageCard L) :
    #(L'.BoundedFormula Empty 1) ≤ languageCard L := by
  have hinj : Function.Injective
      (fun φ : L'.BoundedFormula Empty 1 ↦ (⟨1, φ⟩ : Σ m, L'.BoundedFormula Empty m)) := by
    intro φ₁ φ₂ h; cases h; rfl
  refine (Cardinal.mk_le_of_injective hinj).trans (BoundedFormula.card_le.trans ?_)
  refine max_le (aleph0_le_languageCard L) ?_
  have hemp : Cardinal.lift.{max u v} (#Empty : Cardinal.{0}) = 0 := by simp
  rw [hemp, zero_add, Cardinal.lift_uzero]
  exact hL'

/-- At every finite stage $n$ of the iterated Henkin tower, the set of added witness constants
`StageConst L n` has cardinality at most `languageCard L`. -/
theorem card_stageConst_le (L : Language.{u, v}) :
    ∀ n : ℕ, #(StageConst L n) ≤ languageCard L
  | 0 => by
    change #(PEmpty.{max u v + 1}) ≤ languageCard L
    simp
  | n + 1 => by
    have ih := card_stageConst_le L n
    have hstage_card : (StageLanguage L n).card ≤ languageCard L := by
      rw [card_withConstants_same_univ]
      exact Cardinal.add_le_of_le (aleph0_le_languageCard L) (card_le_languageCard L) ih
    have hform : #((StageLanguage L n).BoundedFormula Empty 1) ≤ languageCard L :=
      card_boundedFormula_one_le (StageLanguage L n) hstage_card
    change #(StageConst L n ⊕ (StageLanguage L n).BoundedFormula Empty 1) ≤ languageCard L
    rw [Cardinal.mk_sum]
    simp only [Cardinal.lift_id]
    exact Cardinal.add_le_of_le (aleph0_le_languageCard L) ih hform

/-- The full collection of witness constants `OmegaConst L` in the limit language $L_\omega$ has
cardinality at most `languageCard L`. -/
theorem card_omegaConst_le (L : Language.{u, v}) :
    #(OmegaConst L) ≤ languageCard L := by
  change #(Σ n : ℕ, (StageLanguage L n).BoundedFormula Empty 1) ≤ languageCard L
  rw [Cardinal.mk_sigma]
  have hterm : ∀ n : ℕ, #((StageLanguage L n).BoundedFormula Empty 1) ≤ languageCard L := by
    intro n
    have hstage_card : (StageLanguage L n).card ≤ languageCard L := by
      rw [card_withConstants_same_univ]
      exact Cardinal.add_le_of_le (aleph0_le_languageCard L)
        (card_le_languageCard L) (card_stageConst_le L n)
    exact card_boundedFormula_one_le (StageLanguage L n) hstage_card
  refine (Cardinal.sum_le_sum _ (fun _ ↦ languageCard L) hterm).trans ?_
  rw [Cardinal.sum_const, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero]
  exact Cardinal.mul_le_of_le (aleph0_le_languageCard L) (aleph0_le_languageCard L) le_rfl

/-- The canonical closed-term quotient model `CanonicalTermModel T_m` over $L_\omega$ has
cardinality at most `languageCard L`. -/
theorem card_canonicalTermModel_omega_le (T_m : (OmegaLanguage L).Theory) :
    #(CanonicalTermModel T_m) ≤ languageCard L := by
  refine Cardinal.mk_quotient_le.trans ?_
  refine (Term.card_le (L := OmegaLanguage L) (α := Empty)).trans ?_
  refine max_le (aleph0_le_languageCard L) ?_
  have hfunc : #(Empty ⊕ Σ i, (OmegaLanguage L).Functions i) ≤ (OmegaLanguage L).card := by
    rw [Cardinal.mk_sum, Cardinal.mk_empty, Cardinal.lift_zero, zero_add, Cardinal.lift_uzero]
    exact Cardinal.mk_le_of_injective
      (f := (Sum.inl : (Σ i, (OmegaLanguage L).Functions i) → (OmegaLanguage L).Symbols))
      Sum.inl_injective
  have hωcard : (OmegaLanguage L).card ≤ languageCard L := by
    rw [card_withConstants_same_univ]
    exact Cardinal.add_le_of_le (aleph0_le_languageCard L)
      (card_le_languageCard L) (card_omegaConst_le L)
  exact hfunc.trans hωcard

/-- **Lemma 3.2**: Let language $L$ have cardinality
$\kappa = \max(\aleph_0, |L.\mathrm{Symbols}|)$. If $\Gamma$ is a consistent set of sentences,
then $\Gamma$ has a model of cardinality $\le \kappa$. -/
theorem exists_model_card_le (Γ : L.Theory) (hcons : IsConsistent Γ) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M),
      M ⊨ Γ ∧ #M ≤ languageCard L := by
  obtain ⟨T_m, hne, hmod⟩ := exists_canonicalTermModel_omega Γ hcons
  let _ : L.Structure (CanonicalTermModel T_m) :=
    (baseToOmegaLHom L).reduct (CanonicalTermModel T_m)
  have hmodL : CanonicalTermModel T_m ⊨ Γ :=
    (LHom.onTheory_model (baseToOmegaLHom L) Γ).1 hmod
  exact ⟨CanonicalTermModel T_m, inferInstance, hne, hmodL,
    card_canonicalTermModel_omega_le T_m⟩

/-- **Lemma 3.2 (Arbitrary Cardinal Bound $\kappa \ge \mathrm{languageCard}\ L$)**: If $\Gamma$ is
a consistent set of sentences in a language $L$ with $\mathrm{languageCard}\ L \le \kappa$, then
$\Gamma$ has a model of cardinality $\le \kappa$. -/
theorem exists_model_card_le_of_le (Γ : L.Theory) (κ : Cardinal.{max u v})
    (hκ : languageCard L ≤ κ) (hcons : IsConsistent Γ) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M),
      M ⊨ Γ ∧ #M ≤ κ := by
  obtain ⟨M, hS, hne, hmod, hcard⟩ := exists_model_card_le Γ hcons
  exact ⟨M, hS, hne, hmod, hcard.trans hκ⟩

/-- **Lemma 3.2 (Infinite Language Specialization)**: If $\aleph_0 \le L.\mathrm{card}$ and
$\Gamma$ is a consistent set of sentences, then $\Gamma$ has a model of cardinality
$\le L.\mathrm{card}$. -/
theorem exists_model_card_le_card (Γ : L.Theory) (hL : ℵ₀ ≤ L.card) (hcons : IsConsistent Γ) :
    ∃ (M : Type (max u v)) (_ : L.Structure M) (_ : Nonempty M),
      M ⊨ Γ ∧ #M ≤ L.card := by
  rw [← languageCard_eq_of_aleph0_le L hL]
  exact exists_model_card_le Γ hcons

end Lemma3_2

/-! ### 4. Theorem 3.8: Gödel's Completeness Theorem for First-Order Natural Deduction -/

section Theorem3_8

variable {L : Language.{u, v}}

/-- **Theorem 3.8 (Sentence-Level Completeness)**: For any set of sentences $\Gamma$ and sentence
$\varphi$ in a first-order language $L$, if $\Gamma \models \varphi$, then $\Gamma \vdash \varphi$
in the natural deduction calculus. -/
theorem NDSentenceProvable.completeness {Γ : L.Theory} {φ : L.Sentence} (h : Γ ⊨ᵇ φ) :
    NDSentenceProvable Γ φ := by
  rw [Theory.models_iff_not_satisfiable, Set.union_singleton] at h
  have hnotcons : ¬ IsConsistent (insert φ.not Γ) := fun hcons ↦ h (model_existence_lemma _ hcons)
  rw [isConsistent_def, Classical.not_not] at hnotcons
  exact NDProvable.byContra hnotcons

/-- Soundness and Completeness equivalence for sentences: $\Gamma \vdash \varphi \leftrightarrow
\Gamma \models \varphi$. -/
theorem ndSentenceProvable_iff_models (Γ : L.Theory) (φ : L.Sentence) :
    NDSentenceProvable Γ φ ↔ Γ ⊨ᵇ φ :=
  ⟨NDSentenceProvable.soundness, NDSentenceProvable.completeness⟩

private def freshConstTerms (L : Language.{u, v}) (n : ℕ) :
    Fin n → ClosedTerm (L[[Fin n]]) :=
  fun i ↦ Term.func (l := 0) (Sum.inr i) ![]

private def freezeTerm {n d : ℕ} (t : L.Term (Empty ⊕ Fin (n + d))) :
    L[[Fin n]].Term (Empty ⊕ Fin d) :=
  substClosedTerm (L := L[[Fin n]]) (freshConstTerms L n)
    ((L.lhomWithConstants (Fin n)).onTerm t)

private def freezeFormula {n : ℕ} :
    ∀ {d : ℕ}, L.BoundedFormula Empty (n + d) → L[[Fin n]].BoundedFormula Empty d
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (freezeTerm (n := n) t₁) (freezeTerm (n := n) t₂)
  | _, .rel R ts =>
      .rel ((L.lhomWithConstants (Fin n)).onRelation R) fun i ↦ freezeTerm (n := n) (ts i)
  | _, .imp ψ₁ ψ₂ => (freezeFormula (n := n) ψ₁).imp (freezeFormula (n := n) ψ₂)
  | d, .all ψ => (freezeFormula (n := n) (d := d + 1) ψ).all

private def unfreezeMap (L : Language.{u, v}) (n : ℕ) : ConstToVarMap (L[[Fin n]]) L n where
  onConst
    | .inl c => Term.func (l := 0) c ![]
    | .inr i => Term.var (.inr i)
  onFunc
    | .inl f => f
    | .inr e => PEmpty.elim e
  onRel
    | .inl R => R
    | .inr e => Empty.elim e

private lemma unfreezeMap_onTerm_freezeTerm {n d : ℕ} (t : L.Term (Empty ⊕ Fin (n + d))) :
    (unfreezeMap L n).onTerm (freezeTerm t) = t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [freezeTerm, LHom.onTerm, substClosedTerm, Term.subst, substClosedVar]
    by_cases hlt : i.val < n
    · simp only [hlt, ↓reduceDIte, freshConstTerms, Term.relabel]
      change Term.var (Sum.inr (Fin.castAdd d ⟨i.val, hlt⟩)) = Term.var (Sum.inr i)
      congr 2
    · simp only [hlt, ↓reduceDIte, ConstToVarMap.onTerm_var_inr]
      congr 2; exact Fin.ext (by simp; omega)
  | func f ts ih =>
    rename_i l
    cases l with
    | zero =>
      change Term.func f _ = Term.func f ts
      congr 1; funext i; exact i.elim0
    | succ l =>
      change Term.func f (fun i ↦ (unfreezeMap L n).onTerm (freezeTerm (ts i))) = Term.func f ts
      congr 1; funext i; exact ih i

private lemma unfreezeMap_onFormula_freezeFormula {n : ℕ} :
    ∀ {d : ℕ} (ψ : L.BoundedFormula Empty (n + d)),
      (unfreezeMap L n).onFormula (freezeFormula (n := n) ψ) = ψ
  | _, .falsum => by simp [freezeFormula, ConstToVarMap.onFormula]
  | _, .equal t₁ t₂ => by
      simp only [freezeFormula, ConstToVarMap.onFormula, unfreezeMap_onTerm_freezeTerm]
  | _, .rel R ts => by
      simp only [freezeFormula, ConstToVarMap.onFormula, unfreezeMap_onTerm_freezeTerm]
      rfl
  | _, .imp ψ₁ ψ₂ => by
      simp only [freezeFormula, ConstToVarMap.onFormula,
        unfreezeMap_onFormula_freezeFormula ψ₁, unfreezeMap_onFormula_freezeFormula ψ₂]
  | d, .all ψ => by
      simp only [freezeFormula, ConstToVarMap.onFormula,
        unfreezeMap_onFormula_freezeFormula (d := d + 1) ψ]

private def appendVec {M : Type*} {n d : ℕ} (cs : Fin n → M) (vs : Fin d → M) :
    Fin (n + d) → M :=
  fun i ↦ if h : i.val < n then cs ⟨i.val, h⟩ else vs ⟨i.val - n, by omega⟩

private lemma appendVec_snoc {M : Type*} {n d : ℕ} (cs : Fin n → M) (vs : Fin d → M) (a : M) :
    Fin.snoc (appendVec cs vs) a = appendVec cs (Fin.snoc vs a) := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · rw [Fin.snoc_last]
    dsimp only [appendVec]
    split_ifs with hlt
    · exfalso
      simp only [Fin.val_last] at hlt
      exact Nat.not_lt.2 (Nat.le_add_right n d) hlt
    · have hsub : (Fin.last (n.add d)).val - n = d := by
        rw [Fin.val_last]; exact Nat.add_sub_cancel_left n d
      have hj : (⟨(Fin.last (n.add d)).val - n, hsub.trans_lt (Nat.lt_succ_self d)⟩ : Fin (d + 1)) =
          Fin.last d := Fin.ext hsub
      rw [hj, Fin.snoc_last]
  · rw [Fin.snoc_castSucc]
    simp only [appendVec, Fin.val_castSucc]
    split_ifs with hlt
    · rfl
    · have hj : (⟨j.val - n, by omega⟩ : Fin (d + 1)) = Fin.castSucc ⟨j.val - n, by omega⟩ :=
        Fin.ext rfl
      rw [hj, Fin.snoc_castSucc]

private lemma realize_freezeTerm {n d : ℕ} {M : Type*} [L[[Fin n]].Structure M]
    (vs : Fin d → M) (t : L.Term (Empty ⊕ Fin (n + d))) :
    @Term.realize _ M _ _ (Sum.elim Empty.elim vs) (freezeTerm t) =
      @Term.realize _ M ((L.lhomWithConstants (Fin n)).reduct M) _
        (Sum.elim Empty.elim (appendVec (fun i : Fin n ↦ (L.con i : M)) vs)) t := by
  let _ : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    simp only [freezeTerm, LHom.onTerm, substClosedTerm, Term.subst, substClosedVar,
      Term.realize_var, Sum.elim_inr, appendVec]
    by_cases hlt : i.val < n
    · simp only [hlt, ↓reduceDIte, freshConstTerms, Term.relabel]
      change Structure.funMap (L.con (⟨i.val, hlt⟩ : Fin n)) _ =
        Structure.funMap (L.con (⟨i.val, hlt⟩ : Fin n)) ![]
      congr 1; funext j; exact j.elim0
    · simp only [hlt, ↓reduceDIte, Term.realize_var, Sum.elim_inr]
  | func f ts ih =>
    change Structure.funMap ((L.lhomWithConstants (Fin n)).onFunction f)
        (fun i ↦ Term.realize (Sum.elim Empty.elim vs) (freezeTerm (ts i))) =
      Structure.funMap f
        (fun i ↦ Term.realize (Sum.elim Empty.elim (appendVec (fun j : Fin n ↦ (L.con j : M)) vs))
          (ts i))
    have hfun : ∀ us : Fin _ → M,
        @Structure.funMap (L[[Fin n]]) M _ _ ((L.lhomWithConstants (Fin n)).onFunction f) us =
          @Structure.funMap L M ((L.lhomWithConstants (Fin n)).reduct M) _ f us := fun _ ↦ rfl
    rw [hfun]
    congr 1; funext i; exact ih i

private lemma realize_freezeFormula {n : ℕ} {M : Type*} [L[[Fin n]].Structure M] :
    ∀ {d : ℕ} (vs : Fin d → M) (ψ : L.BoundedFormula Empty (n + d)),
      @BoundedFormula.Realize _ M _ _ _ (freezeFormula (n := n) ψ) Empty.elim vs ↔
        @BoundedFormula.Realize _ M ((L.lhomWithConstants (Fin n)).reduct M) _ _ ψ Empty.elim
          (appendVec (fun i : Fin n ↦ (L.con i : M)) vs)
  | _, _, .falsum => by simp [freezeFormula, BoundedFormula.Realize]
  | _, vs, .equal t₁ t₂ => by
      let _ : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
      simp only [freezeFormula, BoundedFormula.Realize]
      exact (congrArg₂ Eq (realize_freezeTerm vs t₁) (realize_freezeTerm vs t₂)).to_iff
  | _, vs, .rel R ts => by
      let _ : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
      simp only [freezeFormula, BoundedFormula.Realize]
      have hrel : ∀ us : Fin _ → M,
          @Structure.RelMap (L[[Fin n]]) M _ _ ((L.lhomWithConstants (Fin n)).onRelation R) us =
            @Structure.RelMap L M ((L.lhomWithConstants (Fin n)).reduct M) _ R us := fun _ ↦ rfl
      rw [hrel]
      have hts : (fun i ↦ @Term.realize _ M _ _ (Sum.elim Empty.elim vs)
            (freezeTerm (n := n) (ts i))) =
          (fun i ↦ @Term.realize _ M ((L.lhomWithConstants (Fin n)).reduct M) _
            (Sum.elim Empty.elim (appendVec (fun j : Fin n ↦ (L.con j : M)) vs)) (ts i)) := by
        funext i; exact realize_freezeTerm vs (ts i)
      exact (congrArg _ hts).to_iff
  | _, vs, .imp ψ₁ ψ₂ => by
      let _ : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
      simp only [freezeFormula, BoundedFormula.realize_imp]
      exact imp_congr (realize_freezeFormula vs ψ₁) (realize_freezeFormula vs ψ₂)
  | d, vs, .all ψ => by
      let _ : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
      simp only [freezeFormula, BoundedFormula.realize_all]
      refine forall_congr' fun a ↦ ?_
      rw [appendVec_snoc]
      exact realize_freezeFormula (d := d + 1) (Fin.snoc vs a) ψ

/-- **Theorem 3.8 (Completeness Theorem)**: Let $\varphi$ be any formula and $\Gamma$ a set of
formulas in a first-order language $L$. If $\Gamma \models \varphi$, then $\Gamma \vdash \varphi$
in the natural deduction calculus. -/
theorem NDProvable.completeness {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty n} (h : SemanticallyEntails Γ φ) :
    NDProvable Γ φ := by
  have hmod : (freezeFormula (d := 0) '' Γ : L[[Fin n]].Theory) ⊨ᵇ freezeFormula (d := 0) φ := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ : L.Structure M := (L.lhomWithConstants (Fin n)).reduct M
    have hreal : ∀ ψ : L.BoundedFormula Empty n,
        M ⊨ freezeFormula (d := 0) ψ ↔
          ψ.Realize Empty.elim (fun i : Fin n ↦ (L.con i : M)) := by
      intro ψ
      have hr := realize_freezeFormula (M := M) (d := 0) default ψ
      have happ : appendVec (fun i : Fin n ↦ (L.con i : M)) (default : Fin 0 → M) =
          (fun i : Fin n ↦ (L.con i : M)) := by
        ext i; simp [appendVec]
      rw [happ] at hr
      simpa only [Sentence.Realize, Formula.Realize, empty_default_eq_elim] using hr
    rw [hreal]
    refine h (fun i : Fin n ↦ (L.con i : M)) fun ψ hψ ↦ ?_
    exact (hreal ψ).1
      (Theory.realize_sentence_of_mem (freezeFormula (d := 0) '' Γ) ⟨ψ, hψ, rfl⟩)
  have hprov_sent : NDProvable (freezeFormula (d := 0) '' Γ) (freezeFormula (d := 0) φ) :=
    NDSentenceProvable.completeness hmod
  have hprov_unfrozen := NDProvable.mapConstToVar (unfreezeMap L n) hprov_sent
  rw [unfreezeMap_onFormula_freezeFormula] at hprov_unfrozen
  refine hprov_unfrozen.mono ?_
  rintro _ ⟨_, ⟨ψ, hψ, rfl⟩, rfl⟩
  rwa [unfreezeMap_onFormula_freezeFormula]

/-- **Soundness and Completeness of First-Order Natural Deduction (Theorems 3.1 and 3.8)**:
For any set of $n$-variable formulas $\Gamma$ and formula $\varphi$ in a first-order language $L$,
$\Gamma \vdash \varphi \leftrightarrow \Gamma \models \varphi$. -/
theorem ndProvable_iff_semanticallyEntails {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (φ : L.BoundedFormula Empty n) :
    NDProvable Γ φ ↔ SemanticallyEntails Γ φ :=
  ⟨NDProvable.soundness, NDProvable.completeness⟩

end Theorem3_8

end Papers.arxiv_2108_06015
