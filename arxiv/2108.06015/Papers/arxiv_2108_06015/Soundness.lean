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

public import Papers.arxiv_2108_06015.NaturalDeduction

/-!
# Natural Deduction Calculus for First-Order Logic: Soundness

This module formalizes semantic entailment $\Gamma \models \varphi$, the semantic evaluation laws
for logical connectives and quantifiers (Tables 1 and 2), the 15 individual inductive cases of
the soundness proof, and **Theorem 3.1 (Soundness)** from Sections 2.1–2.2 and 3.1 of Yazeed
Alrubyli, *Natural Deduction Calculus for First-Order Logic* (`arXiv:2108.06015v1`).

## Main declarations

- `Papers.arxiv_2108_06015.SemanticallyEntails`: semantic consequence $\Gamma \models \varphi$
  for sets of bounded formulas `Γ : Set (L.BoundedFormula Empty n)` over arbitrary nonempty
  `L`-structures, agreeing with `Γ ⊨ᵇ φ` on sentences ($n = 0$), together with connective and
  quantifier semantic evaluation laws (`semanticallyEntails_top`, `semanticallyEntails_bot_iff`,
  `semanticallyEntails_not_iff`, `semanticallyEntails_and_iff`, `semanticallyEntails_imp_iff`,
  `semanticallyEntails_iff_iff`, `semanticallyEntails_all_iff`).
- `Papers.arxiv_2108_06015.soundness_base` through
  `Papers.arxiv_2108_06015.soundness_case15_reiterate`: the individual semantic soundness lemmas
  for the base case and each of the 15 inference-rule cases in the paper's inductive proof.
- `Papers.arxiv_2108_06015.NDProvable.realize_of_all`,
  `Papers.arxiv_2108_06015.NDProvable.soundness`,
  `Papers.arxiv_2108_06015.NDSentenceProvable.soundness`: **Theorem 3.1 (Soundness)**
  ($\Gamma \vdash \varphi \to \Gamma \models \varphi$).

## Source correspondence

- `10593301.tex` (`arXiv:2108.06015v1`):
  - Section 2.1–2.2, Table 1 (`\label{tbl:connectives}`, lines 121–138) and Table 2
    (`\label{tbl:quantifiers}`, lines 141–153): `semanticallyEntails_top`,
    `semanticallyEntails_bot_iff`, `semanticallyEntails_not_iff`, `semanticallyEntails_and_iff`,
    `semanticallyEntails_imp_iff`, `semanticallyEntails_iff_iff`, `semanticallyEntails_all_iff`.
  - Section 3.1, Theorem 3.1 (`\label{thm:soundenss}`, lines 415–835): `SemanticallyEntails`,
    `soundness_base`, `soundness_case1_notIntro`, `soundness_case2_notElim`,
    `soundness_case3_andIntro`, `soundness_case4_andElimLeft`, `soundness_case4_andElimRight`,
    `soundness_case5_orIntroLeft`, `soundness_case5_orIntroRight`, `soundness_case6_orElim`,
    `soundness_case7_impIntro`, `soundness_case8_impElim`, `soundness_case9_iffIntro`,
    `soundness_case10_iffElimLeft`, `soundness_case10_iffElimRight`, `soundness_case11_allIntro`,
    `soundness_case12_allElim`, `soundness_case13_exIntro`, `soundness_case14_exElim`,
    `soundness_case15_reiterate`, `NDProvable.realize_of_all`, `NDProvable.soundness`,
    `NDSentenceProvable.soundness`.

## Formalization Notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2108_06015

open FirstOrder FirstOrder.Language

section Soundness

variable {L : Language.{u, v}}

/-- Semantic entailment $\Gamma \models \varphi$ for a set of bounded formulas
`Γ : Set (L.BoundedFormula Empty n)` and a bounded formula `φ : L.BoundedFormula Empty n`: in every
nonempty `L`-structure $M$ and under every variable assignment `xs : Fin n → M`, if all formulas in
$\Gamma$ hold at `xs`, then $\varphi$ holds at `xs`. -/
def SemanticallyEntails {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (φ : L.BoundedFormula Empty n) : Prop :=
  ∀ {M : Type (max u v)} [Nonempty M] [L.Structure M] (xs : Fin n → M),
    (∀ ψ ∈ Γ, ψ.Realize Empty.elim xs) → φ.Realize Empty.elim xs

/-- Definitional unfolding of `SemanticallyEntails`. -/
theorem semanticallyEntails_def {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (φ : L.BoundedFormula Empty n) :
    SemanticallyEntails Γ φ =
      (∀ {M : Type (max u v)} [Nonempty M] [L.Structure M] (xs : Fin n → M),
        (∀ ψ ∈ Γ, ψ.Realize Empty.elim xs) → φ.Realize Empty.elim xs) := rfl

/-- On sentences ($n = 0$), `SemanticallyEntails Γ φ` coincides with Mathlib's `Γ ⊨ᵇ φ`. -/
@[simp, grind =]
theorem semanticallyEntails_zero_iff (Γ : L.Theory) (φ : L.Sentence) :
    SemanticallyEntails Γ φ ↔ Γ ⊨ᵇ φ := by
  constructor
  · intro h M v xs
    have hv : v = Empty.elim := funext fun e ↦ e.elim
    subst hv
    refine h (M := M) xs fun ψ hψ ↦ ?_
    have hxs : xs = default := funext fun i ↦ i.elim0
    have hv₀ : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hmod := Theory.realize_sentence_of_mem Γ hψ (M := M)
    simpa only [Sentence.Realize, Formula.Realize, hv₀, hxs] using hmod
  · intro h M _ _ xs hΓ
    have hM : M ⊨ Γ := by
      rw [Theory.model_iff]
      intro ψ hψ
      have hxs : (default : Fin 0 → M) = xs := funext fun i ↦ i.elim0
      have hv₀ : (default : Empty → M) = Empty.elim := funext fun e ↦ e.elim
      simpa only [Sentence.Realize, Formula.Realize, hv₀, hxs] using hΓ ψ hψ
    exact h (Theory.ModelType.of Γ M) Empty.elim xs

/-- Truth $\top$ is semantically entailed by every set of formulas $\Gamma$. -/
@[simp]
theorem semanticallyEntails_top {n : ℕ} (Γ : Set (L.BoundedFormula Empty n)) :
    SemanticallyEntails Γ ⊤ :=
  fun _ _ ↦ by simp

/-- Falsehood $\bot$ is semantically entailed by $\Gamma$ if and only if no nonempty `L`-structure
and variable assignment simultaneously satisfy all formulas of $\Gamma$. -/
theorem semanticallyEntails_bot_iff {n : ℕ} (Γ : Set (L.BoundedFormula Empty n)) :
    SemanticallyEntails Γ ⊥ ↔
      ∀ {M : Type (max u v)} [Nonempty M] [L.Structure M] (xs : Fin n → M),
        ¬ (∀ ψ ∈ Γ, ψ.Realize Empty.elim xs) :=
  Iff.rfl

/-- Negation $\lnot\alpha$ is semantically entailed by $\Gamma$ if and only if
$\Gamma \cup \{\alpha\}$ semantically entails $\bot$. -/
@[simp, grind =]
theorem semanticallyEntails_not_iff {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (α : L.BoundedFormula Empty n) :
    SemanticallyEntails Γ α.not ↔ SemanticallyEntails (insert α Γ) ⊥ := by
  constructor
  · intro h M _ _ xs hΓ
    exact (BoundedFormula.realize_not.1 (h xs fun ψ hψ ↦ hΓ ψ (Set.mem_insert_of_mem α hψ)))
      (hΓ α (Set.mem_insert α Γ))
  · intro h M _ _ xs hΓ
    rw [BoundedFormula.realize_not]
    intro hα
    refine h xs ?_
    rintro ψ (rfl | hψ)
    · exact hα
    · exact hΓ ψ hψ

/-- Conjunction $\alpha \land \phi$ is semantically entailed by $\Gamma$ if and only if both
$\alpha$ and $\phi$ are semantically entailed by $\Gamma$. -/
@[simp, grind =]
theorem semanticallyEntails_and_iff {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (α φ : L.BoundedFormula Empty n) :
    SemanticallyEntails Γ (α ⊓ φ) ↔ SemanticallyEntails Γ α ∧ SemanticallyEntails Γ φ := by
  constructor
  · intro h
    exact ⟨fun xs hΓ ↦ (BoundedFormula.realize_inf.1 (h xs hΓ)).1,
      fun xs hΓ ↦ (BoundedFormula.realize_inf.1 (h xs hΓ)).2⟩
  · rintro ⟨h₁, h₂⟩ M _ _ xs hΓ
    exact BoundedFormula.realize_inf.2 ⟨h₁ xs hΓ, h₂ xs hΓ⟩

/-- Conditional $\alpha \to \phi$ is semantically entailed by $\Gamma$ if and only if
$\Gamma \cup \{\alpha\}$ semantically entails $\phi$. -/
@[simp, grind =]
theorem semanticallyEntails_imp_iff {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (α φ : L.BoundedFormula Empty n) :
    SemanticallyEntails Γ (α ⟹ φ) ↔ SemanticallyEntails (insert α Γ) φ := by
  constructor
  · intro h M _ _ xs hΓ
    exact (BoundedFormula.realize_imp.1 (h xs fun ψ hψ ↦ hΓ ψ (Set.mem_insert_of_mem α hψ)))
      (hΓ α (Set.mem_insert α Γ))
  · intro h M _ _ xs hΓ
    rw [BoundedFormula.realize_imp]
    intro hα
    refine h xs ?_
    rintro ψ (rfl | hψ)
    · exact hα
    · exact hΓ ψ hψ

/-- Biconditional $\alpha \leftrightarrow \phi$ is semantically entailed by $\Gamma$ if and only if
both $\alpha \to \phi$ and $\phi \to \alpha$ are semantically entailed by $\Gamma$. -/
@[simp, grind =]
theorem semanticallyEntails_iff_iff {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (α φ : L.BoundedFormula Empty n) :
    SemanticallyEntails Γ (α.iff φ) ↔
      SemanticallyEntails Γ (α ⟹ φ) ∧ SemanticallyEntails Γ (φ ⟹ α) := by
  rw [BoundedFormula.iff, semanticallyEntails_and_iff]

/-- Universal quantification $\forall x\,\varphi(x)$ is semantically entailed by $\Gamma$ if and
only if $\varphi(x)$ is semantically entailed by the lifted context
`BoundedFormula.liftAt 1 n '' Γ`. -/
@[simp, grind =]
theorem semanticallyEntails_all_iff {n : ℕ} (Γ : Set (L.BoundedFormula Empty n))
    (φ : L.BoundedFormula Empty (n + 1)) :
    SemanticallyEntails Γ φ.all ↔ SemanticallyEntails (BoundedFormula.liftAt 1 n '' Γ) φ := by
  constructor
  · intro h M _ _ xs hΓ
    have hinit : xs = Fin.snoc (xs ∘ Fin.castSucc) (xs (Fin.last n)) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    rw [hinit]
    refine BoundedFormula.realize_all.1 (h (xs ∘ Fin.castSucc) fun ψ hψ ↦ ?_) (xs (Fin.last n))
    simpa only [BoundedFormula.realize_liftAt_one_self] using hΓ (ψ.liftAt 1 n) ⟨ψ, hψ, rfl⟩
  · intro h M _ _ xs hΓ
    rw [BoundedFormula.realize_all]
    intro a
    refine h (Fin.snoc xs a) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [BoundedFormula.realize_liftAt_one_self]
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
    rw [hcomp]
    exact hΓ ψ hψ

/-- Base case of the Soundness Theorem: every formula $\varphi_1 \in \Gamma$ is semantically
entailed by $\Gamma$ (and in particular $\{\varphi_1\} \models \varphi_1$). -/
theorem soundness_base {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ₁ : L.BoundedFormula Empty n} (h : φ₁ ∈ Γ) :
    SemanticallyEntails Γ φ₁ :=
  fun _ hΓ ↦ hΓ φ₁ h

/-- Soundness — Case 1 (Negation Introduction, $\lnot\mathrm{I}$): if
$\Gamma \cup \{\alpha\} \models \bot$, then $\Gamma \models \lnot\alpha$. -/
theorem soundness_case1_notIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α : L.BoundedFormula Empty n} (h : SemanticallyEntails (insert α Γ) ⊥) :
    SemanticallyEntails Γ α.not := by
  intro M _ _ xs hΓ
  simp only [BoundedFormula.realize_not]
  intro hα
  refine h xs ?_
  rintro ψ (rfl | hψ)
  · exact hα
  · exact hΓ ψ hψ

/-- Soundness — Case 2 (Negation Elimination, $\lnot\mathrm{E}$): if
$\Gamma \models \lnot\lnot\alpha$, then $\Gamma \models \alpha$. -/
theorem soundness_case2_notElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α : L.BoundedFormula Empty n} (h : SemanticallyEntails Γ α.not.not) :
    SemanticallyEntails Γ α := by
  intro M _ _ xs hΓ
  have hnn := h xs hΓ
  simpa using hnn

/-- Soundness — Case 3 (Conjunction Introduction, $\land\mathrm{I}$): if $\Gamma \models \alpha$ and
$\Gamma \models \phi$, then $\Gamma \models \alpha \land \phi$. -/
theorem soundness_case3_andIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h₁ : SemanticallyEntails Γ α)
    (h₂ : SemanticallyEntails Γ φ) :
    SemanticallyEntails Γ (α ⊓ φ) :=
  fun xs hΓ ↦ BoundedFormula.realize_inf.2 ⟨h₁ xs hΓ, h₂ xs hΓ⟩

/-- Soundness — Case 4a (Left Conjunction Elimination, $\land\mathrm{E}$): if
$\Gamma \models \alpha \land \phi$, then $\Gamma \models \alpha$. -/
theorem soundness_case4_andElimLeft {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h : SemanticallyEntails Γ (α ⊓ φ)) :
    SemanticallyEntails Γ α :=
  fun xs hΓ ↦ (BoundedFormula.realize_inf.1 (h xs hΓ)).1

/-- Soundness — Case 4b (Right Conjunction Elimination, $\land\mathrm{E}$): if
$\Gamma \models \alpha \land \phi$, then $\Gamma \models \phi$. -/
theorem soundness_case4_andElimRight {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h : SemanticallyEntails Γ (α ⊓ φ)) :
    SemanticallyEntails Γ φ :=
  fun xs hΓ ↦ (BoundedFormula.realize_inf.1 (h xs hΓ)).2

/-- Soundness — Case 5a (Left Disjunction Introduction, $\lor\mathrm{I}$): if
$\Gamma \models \alpha$, then $\Gamma \models \alpha \lor \phi$. -/
theorem soundness_case5_orIntroLeft {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h : SemanticallyEntails Γ α) :
    SemanticallyEntails Γ (α ⊔ φ) :=
  fun xs hΓ ↦ BoundedFormula.realize_sup.2 (.inl (h xs hΓ))

/-- Soundness — Case 5b (Right Disjunction Introduction, $\lor\mathrm{I}$): if
$\Gamma \models \phi$, then $\Gamma \models \alpha \lor \phi$. -/
theorem soundness_case5_orIntroRight {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h : SemanticallyEntails Γ φ) :
    SemanticallyEntails Γ (α ⊔ φ) :=
  fun xs hΓ ↦ BoundedFormula.realize_sup.2 (.inr (h xs hΓ))

/-- Soundness — Case 6 (Disjunction Elimination, $\lor\mathrm{E}$): if
$\Gamma \models \alpha \lor \phi$, $\Gamma \models \alpha \to \psi$, and
$\Gamma \models \phi \to \psi$, then $\Gamma \models \psi$. -/
theorem soundness_case6_orElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ ψ : L.BoundedFormula Empty n} (h₁ : SemanticallyEntails Γ (α ⊔ φ))
    (h₂ : SemanticallyEntails Γ (α ⟹ ψ)) (h₃ : SemanticallyEntails Γ (φ ⟹ ψ)) :
    SemanticallyEntails Γ ψ := by
  intro M _ _ xs hΓ
  rcases BoundedFormula.realize_sup.1 (h₁ xs hΓ) with hα | hφ
  · exact (BoundedFormula.realize_imp.1 (h₂ xs hΓ)) hα
  · exact (BoundedFormula.realize_imp.1 (h₃ xs hΓ)) hφ

/-- Soundness — Case 7 (Conditional Introduction, $\to\mathrm{I}$): if
$\Gamma \cup \{\alpha\} \models \phi$, then $\Gamma \models \alpha \to \phi$. -/
theorem soundness_case7_impIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h : SemanticallyEntails (insert α Γ) φ) :
    SemanticallyEntails Γ (α ⟹ φ) := by
  intro M _ _ xs hΓ
  rw [BoundedFormula.realize_imp]
  intro hα
  refine h xs ?_
  rintro ψ (rfl | hψ)
  · exact hα
  · exact hΓ ψ hψ

/-- Soundness — Case 8 (Conditional Elimination, $\to\mathrm{E}$): if
$\Gamma \models \alpha \to \phi$ and $\Gamma \models \alpha$, then $\Gamma \models \phi$. -/
theorem soundness_case8_impElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h₁ : SemanticallyEntails Γ (α ⟹ φ))
    (h₂ : SemanticallyEntails Γ α) :
    SemanticallyEntails Γ φ :=
  fun xs hΓ ↦ (BoundedFormula.realize_imp.1 (h₁ xs hΓ)) (h₂ xs hΓ)

/-- Soundness — Case 9 (Biconditional Introduction, $\leftrightarrow\mathrm{I}$): if
$\Gamma \models \alpha \to \phi$ and $\Gamma \models \phi \to \alpha$, then
$\Gamma \models \alpha \leftrightarrow \phi$. -/
theorem soundness_case9_iffIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h₁ : SemanticallyEntails Γ (α ⟹ φ))
    (h₂ : SemanticallyEntails Γ (φ ⟹ α)) :
    SemanticallyEntails Γ (α.iff φ) :=
  fun xs hΓ ↦ BoundedFormula.realize_iff.2
    ⟨BoundedFormula.realize_imp.1 (h₁ xs hΓ), BoundedFormula.realize_imp.1 (h₂ xs hΓ)⟩

/-- Soundness — Case 10a (Forward Biconditional Elimination, $\leftrightarrow\mathrm{E}$): if
$\Gamma \models \alpha \leftrightarrow \phi$ and $\Gamma \models \alpha$, then
$\Gamma \models \phi$. -/
theorem soundness_case10_iffElimLeft {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h₁ : SemanticallyEntails Γ (α.iff φ))
    (h₂ : SemanticallyEntails Γ α) :
    SemanticallyEntails Γ φ :=
  fun xs hΓ ↦ (BoundedFormula.realize_iff.1 (h₁ xs hΓ)).1 (h₂ xs hΓ)

/-- Soundness — Case 10b (Backward Biconditional Elimination, $\leftrightarrow\mathrm{E}$): if
$\Gamma \models \alpha \leftrightarrow \phi$ and $\Gamma \models \phi$, then
$\Gamma \models \alpha$. -/
theorem soundness_case10_iffElimRight {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {α φ : L.BoundedFormula Empty n} (h₁ : SemanticallyEntails Γ (α.iff φ))
    (h₂ : SemanticallyEntails Γ φ) :
    SemanticallyEntails Γ α :=
  fun xs hΓ ↦ (BoundedFormula.realize_iff.1 (h₁ xs hΓ)).2 (h₂ xs hΓ)

/-- Soundness — Case 11 (Universal Introduction, $\forall\mathrm{I}$): if $\phi(x)$ is semantically
entailed by $\Gamma$ with $x$ not free in $\Gamma$, then $\Gamma \models \forall x\,\phi(x)$. -/
theorem soundness_case11_allIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty (n + 1)}
    (h : SemanticallyEntails (BoundedFormula.liftAt 1 n '' Γ) φ) :
    SemanticallyEntails Γ φ.all := by
  intro M _ _ xs hΓ
  rw [BoundedFormula.realize_all]
  intro a
  refine h (Fin.snoc xs a) ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  rw [BoundedFormula.realize_liftAt_one_self]
  have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
  rw [hcomp]
  exact hΓ ψ hψ

/-- Soundness — Case 12 (Universal Elimination, $\forall\mathrm{E}$): if
$\Gamma \models \forall x\,\phi(x)$, then $\Gamma \models \phi[t/x]$. -/
theorem soundness_case12_allElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty (n + 1)} (t : L.Term (Empty ⊕ Fin n))
    (h : SemanticallyEntails Γ φ.all) :
    SemanticallyEntails Γ (φ.substIdxLast t) := by
  intro M _ _ xs hΓ
  rw [BoundedFormula.realize_substIdxLast]
  exact (BoundedFormula.realize_all.1 (h xs hΓ)) (t.realize (Sum.elim Empty.elim xs))

/-- Soundness — Case 13 (Existential Introduction, $\exists\mathrm{I}$): if
$\Gamma \models \phi[t/x]$, then $\Gamma \models \exists x\,\phi(x)$. -/
theorem soundness_case13_exIntro {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty (n + 1)} (t : L.Term (Empty ⊕ Fin n))
    (h : SemanticallyEntails Γ (φ.substIdxLast t)) :
    SemanticallyEntails Γ φ.ex := by
  intro M _ _ xs hΓ
  rw [BoundedFormula.realize_ex]
  exact ⟨t.realize (Sum.elim Empty.elim xs),
    (BoundedFormula.realize_substIdxLast φ t xs).1 (h xs hΓ)⟩

/-- Soundness — Case 14 (Existential Elimination, $\exists\mathrm{E}$): if
$\Gamma \models \exists x\,\phi(x)$ and $\Gamma \cup \{\phi(x)\} \models \psi$ with $x$ not free in
$\Gamma$ or $\psi$, then $\Gamma \models \psi$. -/
theorem soundness_case14_exElim {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty (n + 1)} {ψ : L.BoundedFormula Empty n}
    (h₁ : SemanticallyEntails Γ φ.ex)
    (h₂ : SemanticallyEntails (insert φ (BoundedFormula.liftAt 1 n '' Γ)) (ψ.liftAt 1 n)) :
    SemanticallyEntails Γ ψ := by
  intro M _ _ xs hΓ
  obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.1 (h₁ xs hΓ)
  have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
  have hψ : (ψ.liftAt 1 n).Realize Empty.elim (Fin.snoc xs a) := by
    refine h₂ (Fin.snoc xs a) ?_
    rintro χ (rfl | ⟨θ, hθ, rfl⟩)
    · exact ha
    · rw [BoundedFormula.realize_liftAt_one_self, hcomp]
      exact hΓ θ hθ
  rwa [BoundedFormula.realize_liftAt_one_self, hcomp] at hψ

/-- Soundness — Case 15 (Reiteration, $\mathrm{Re}$): if $\Gamma \models \alpha$ and
$\Gamma \subseteq \Gamma'$, then $\Gamma' \models \alpha$. -/
theorem soundness_case15_reiterate {n : ℕ} {Γ Γ' : Set (L.BoundedFormula Empty n)}
    {α : L.BoundedFormula Empty n} (hsub : Γ ⊆ Γ') (h : SemanticallyEntails Γ α) :
    SemanticallyEntails Γ' α :=
  fun xs hΓ' ↦ h xs fun ψ hψ ↦ hΓ' ψ (hsub hψ)

/-- Universe-polymorphic Soundness Theorem for the Natural Deduction Calculus: if
$\Gamma \vdash \varphi$, then in every nonempty `L`-structure `M : Type w` and variable assignment
`xs : Fin n → M` satisfying all formulas in $\Gamma$, $\varphi$ is satisfied at `xs`. -/
theorem NDProvable.realize_of_all {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty n} (h : NDProvable Γ φ)
    {M : Type w} [Nonempty M] [L.Structure M] :
    ∀ (xs : Fin n → M), (∀ ψ ∈ Γ, ψ.Realize Empty.elim xs) → φ.Realize Empty.elim xs := by
  induction h with
  | premise hmem => intro xs hΓ; exact hΓ _ hmem
  | notIntro _ ih =>
    intro xs hΓ
    simp only [BoundedFormula.realize_not]
    intro hα
    refine ih xs ?_
    rintro ψ (rfl | hψ)
    · exact hα
    · exact hΓ ψ hψ
  | notElim _ ih =>
    intro xs hΓ
    have hnn := ih xs hΓ
    simpa using hnn
  | andIntro _ _ ih₁ ih₂ =>
    intro xs hΓ; exact BoundedFormula.realize_inf.2 ⟨ih₁ xs hΓ, ih₂ xs hΓ⟩
  | andElimLeft _ ih =>
    intro xs hΓ; exact (BoundedFormula.realize_inf.1 (ih xs hΓ)).1
  | andElimRight _ ih =>
    intro xs hΓ; exact (BoundedFormula.realize_inf.1 (ih xs hΓ)).2
  | orIntroLeft _ _ ih =>
    intro xs hΓ; exact BoundedFormula.realize_sup.2 (.inl (ih xs hΓ))
  | orIntroRight _ _ ih =>
    intro xs hΓ; exact BoundedFormula.realize_sup.2 (.inr (ih xs hΓ))
  | orElim _ _ _ ih₁ ih₂ ih₃ =>
    intro xs hΓ
    rcases BoundedFormula.realize_sup.1 (ih₁ xs hΓ) with hα | hφ
    · exact (BoundedFormula.realize_imp.1 (ih₂ xs hΓ)) hα
    · exact (BoundedFormula.realize_imp.1 (ih₃ xs hΓ)) hφ
  | impIntro _ ih =>
    intro xs hΓ
    rw [BoundedFormula.realize_imp]
    intro hα
    refine ih xs ?_
    rintro ψ (rfl | hψ)
    · exact hα
    · exact hΓ ψ hψ
  | impElim _ _ ih₁ ih₂ =>
    intro xs hΓ; exact (BoundedFormula.realize_imp.1 (ih₁ xs hΓ)) (ih₂ xs hΓ)
  | iffIntro _ _ ih₁ ih₂ =>
    intro xs hΓ
    exact BoundedFormula.realize_iff.2
      ⟨BoundedFormula.realize_imp.1 (ih₁ xs hΓ), BoundedFormula.realize_imp.1 (ih₂ xs hΓ)⟩
  | iffElimLeft _ _ ih₁ ih₂ =>
    intro xs hΓ; exact (BoundedFormula.realize_iff.1 (ih₁ xs hΓ)).1 (ih₂ xs hΓ)
  | iffElimRight _ _ ih₁ ih₂ =>
    intro xs hΓ; exact (BoundedFormula.realize_iff.1 (ih₁ xs hΓ)).2 (ih₂ xs hΓ)
  | allIntro _ ih =>
    intro xs hΓ
    rw [BoundedFormula.realize_all]
    intro a
    refine ih (Fin.snoc xs a) ?_
    rintro _ ⟨ψ, hψ, rfl⟩
    rw [BoundedFormula.realize_liftAt_one_self]
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
    rw [hcomp]
    exact hΓ ψ hψ
  | allElim t _ ih =>
    intro xs hΓ
    rw [BoundedFormula.realize_substIdxLast]
    exact (BoundedFormula.realize_all.1 (ih xs hΓ)) (t.realize (Sum.elim Empty.elim xs))
  | allNonempty _ ih =>
    intro xs hΓ
    obtain ⟨a⟩ := (inferInstance : Nonempty M)
    have hall := BoundedFormula.realize_all.1 (ih xs hΓ) a
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
    rwa [BoundedFormula.realize_liftAt_one_self, hcomp] at hall
  | exIntro t _ ih =>
    intro xs hΓ
    rw [BoundedFormula.realize_ex]
    exact ⟨t.realize (Sum.elim Empty.elim xs),
      (BoundedFormula.realize_substIdxLast _ t xs).1 (ih xs hΓ)⟩
  | @exElim m Δ θ ψ _ _ ih₁ ih₂ =>
    intro xs hΓ
    obtain ⟨a, ha⟩ := BoundedFormula.realize_ex.1 (ih₁ xs hΓ)
    have hcomp : Fin.snoc xs a ∘ Fin.castSucc = xs := funext fun i ↦ by simp
    have hψ : (ψ.liftAt 1 m).Realize Empty.elim (Fin.snoc xs a) := by
      refine ih₂ (Fin.snoc xs a) ?_
      rintro χ (rfl | ⟨ξ, hξ, rfl⟩)
      · exact ha
      · rw [BoundedFormula.realize_liftAt_one_self, hcomp]
        exact hΓ ξ hξ
    rwa [BoundedFormula.realize_liftAt_one_self, hcomp] at hψ
  | reiterate hsub _ ih =>
    intro xs hΓ; exact ih xs fun ψ hψ ↦ hΓ ψ (hsub hψ)
  | @liftAt m Δ _ _ ih =>
    intro xs hΓ
    rw [BoundedFormula.realize_liftAt_one_self]
    refine ih (xs ∘ Fin.castSucc) fun ψ hψ ↦ ?_
    have hmem : ψ.liftAt 1 m ∈ BoundedFormula.liftAt 1 m '' Δ := ⟨ψ, hψ, rfl⟩
    simpa only [BoundedFormula.realize_liftAt_one_self] using hΓ (ψ.liftAt 1 m) hmem
  | eqRefl _ => intro _ _; simp
  | eqSymm _ _ => intro _ _; simp [eq_comm]
  | eqTrans _ _ _ =>
    intro _ _
    simp only [BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual]
    exact Eq.trans
  | funcCong f ts₁ ts₂ =>
    intro xs _
    rw [BoundedFormula.realize_foldr_imp]
    intro heq
    simp only [BoundedFormula.realize_bdEqual, Term.realize_func]
    congr 1; ext i
    simpa only [BoundedFormula.realize_bdEqual] using
      heq ((ts₁ i).bdEqual (ts₂ i)) (List.mem_ofFn.2 ⟨i, rfl⟩)
  | relCong R ts₁ ts₂ =>
    intro xs _
    rw [BoundedFormula.realize_foldr_imp]
    intro heq
    simp only [BoundedFormula.Realize]
    have hts : (fun i ↦ (ts₁ i).realize (Sum.elim Empty.elim xs)) =
        (fun i ↦ (ts₂ i).realize (Sum.elim Empty.elim xs)) := funext fun i ↦ by
      simpa only [BoundedFormula.realize_bdEqual] using
        heq ((ts₁ i).bdEqual (ts₂ i)) (List.mem_ofFn.2 ⟨i, rfl⟩)
    rw [hts]; exact id

/-- **Theorem 3.1 (Soundness)** for first-order natural deduction: for any formula $\varphi$ and
set of formulas $\Gamma$ in a first-order language $L$, if $\Gamma \vdash \varphi$, then
$\Gamma \models \varphi$. -/
theorem NDProvable.soundness {n : ℕ} {Γ : Set (L.BoundedFormula Empty n)}
    {φ : L.BoundedFormula Empty n} (h : NDProvable Γ φ) : SemanticallyEntails Γ φ :=
  fun xs hΓ ↦ h.realize_of_all xs hΓ

/-- Sentence-level Soundness Theorem: for any first-order theory $\Gamma$ and sentence $\varphi$,
if $\Gamma \vdash \varphi$ in the natural deduction calculus, then $\Gamma \models \varphi$. -/
theorem NDSentenceProvable.soundness {Γ : L.Theory} {φ : L.Sentence}
    (h : NDSentenceProvable Γ φ) : Γ ⊨ᵇ φ :=
  (semanticallyEntails_zero_iff Γ φ).1 (NDProvable.soundness h)

end Soundness

end Papers.arxiv_2108_06015
