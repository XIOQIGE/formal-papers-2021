module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovani, Alberto Momigliano,
   "Towards Substructural Property-Based Testing", arXiv:2108.01610,
   https://arxiv.org/abs/2108.01610. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Data.Multiset.Defs
public import Mathlib.Data.Set.Defs

import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Set.Basic

/-!
# Lolli Uniform Proofs and Input/Output Resource-Management System

This module formalizes the fragment of linear Hereditary Harrop formulae (Lolli) presented in
Section 2.1 (`main.tex`, lines 477–618, Figure 2) of
*Towards Substructural Property-Based Testing* (`arXiv:2108.01610`).

Following Hodas–Miller (1994) and the paper's Prolog implementation (`main.tex:597–604`), IO
contexts are represented as slot-aligned lists of items (`lin a`, `bang a`, or consumed
placeholder `hole` = `□`) so that the linear implication rule tracks consumption of the newly
pushed assumption at the head slot while `init` may consume any linear slot.

## Main definitions

- `Papers.arxiv_2108_01610.Goal`: Lolli goal formulae
  $G ::= A \mid \top \mid \mathbf{1} \mid A \multimap G \mid {!}G \mid G_1 \otimes G_2
  \mid G_1 \mathbin{\&} G_2$.
- `Papers.arxiv_2108_01610.Clause`, `Papers.arxiv_2108_01610.Program`: grounded logic
  program clauses $A \leftarrow G$.
- `Papers.arxiv_2108_01610.CtxItem`, `Papers.arxiv_2108_01610.IOContext`: IO context items
  (linear $A$, intuitionistic ${!}A$, or consumed placeholder $\square$) and slot-aligned contexts.
- `Papers.arxiv_2108_01610.ContextDiff`, `Papers.arxiv_2108_01610.SubCtx`: Hodas–Miller
  context difference modulo $\square$ and subcontext relation $\Delta_I \supseteq \Delta_O$.
- `Papers.arxiv_2108_01610.UniformProof`: uniform proof system $\Gamma; \Delta \Rightarrow G$.
- `Papers.arxiv_2108_01610.IOProof`: uncertified IO system $\Delta_I \setminus \Delta_O \vdash G$
  (with the repaired intuitionistic `init!` rule).
- `Papers.arxiv_2108_01610.IOProofLiteral`: the literal Figure 2 (`main.tex:531`) variant whose
  `init!` rule leaves $\Delta_O$ unconstrained.

## Main results

- `Papers.arxiv_2108_01610.ioProof_sound`: every IO derivation yields a context difference and
  uniform proof.
- `Papers.arxiv_2108_01610.ioProof_complete`: every uniform proof over a context difference
  lifts to an IO derivation.
- `Papers.arxiv_2108_01610.ioProof_iff_uniformProof`: Hodas–Miller soundness and completeness
  ($\Delta_I \setminus \Delta_O \vdash G \iff \Delta_I - \Delta_O \Rightarrow G$,
  `main.tex:601–603`).
- `Papers.arxiv_2108_01610.uniformProof_with_comm`: commutativity of additive conjunction
  `&` (`main.tex:967`).
- `Papers.arxiv_2108_01610.io_literal_unsound_counterexample`: refutes soundness for the
  literal Figure 2 (`main.tex:531`) `init!` rule.
-/

public section

namespace Papers.arxiv_2108_01610

universe u

/-- Lolli goal formulae (`main.tex:557–558`):
`G ::= A | ⊤ | 1 | A ⊸ G | !G | G₁ ⊗ G₂ | G₁ & G₂`. -/
inductive Goal (Atom : Type u) : Type u where
  /-- Atomic goal `A`. -/
  | atom (a : Atom)
  /-- Additive truth `⊤` (`erase`), disposing of arbitrary linear resources. -/
  | top
  /-- Multiplicative unit `1` (`true`), requiring an empty linear context. -/
  | one
  /-- Linear implication `A ⊸ G` with atomic premise. -/
  | lolli (a : Atom) (g : Goal Atom)
  /-- Exponential modality `!G`, requiring an empty linear context. -/
  | bang (g : Goal Atom)
  /-- Multiplicative conjunction (tensor) `G₁ ⊗ G₂`. -/
  | tensor (g₁ g₂ : Goal Atom)
  /-- Additive conjunction `G₁ & G₂`. -/
  | with_ (g₁ g₂ : Goal Atom)
  deriving DecidableEq

/-- A grounded definite clause `A ← G` (`main.tex:559, 676`). -/
@[ext]
structure Clause (Atom : Type u) : Type u where
  /-- Head atom `A` of the clause. -/
  head : Atom
  /-- Body goal `G` of the clause. -/
  body : Goal Atom
  deriving DecidableEq

/-- A grounded logic program `grnd(P)` represented as a set of clauses (`main.tex:560`). -/
abbrev Program (Atom : Type u) : Type u := Set (Clause Atom)

/-- Entries of an IO context (`main.tex:561, 598–599`): a linear assumption `A`, an unrestricted
assumption `!A`, or a consumed resource placeholder `□`. -/
inductive CtxItem (Atom : Type u) : Type u where
  /-- Linear assumption `A`. -/
  | lin (a : Atom)
  /-- Intuitionistic (unrestricted) assumption `!A`. -/
  | bang (a : Atom)
  /-- Placeholder `□` marking a consumed linear resource. -/
  | hole
  deriving DecidableEq

/-- A slot-aligned IO context of linear assumptions, unrestricted assumptions, and `□`
placeholders (`main.tex:597–604`). -/
abbrev IOContext (Atom : Type u) : Type u := List (CtxItem Atom)

/-- The set of intuitionistic (`!A`) atoms present in an IO context `Δ`. -/
def bangSet {Atom : Type u} (Δ : IOContext Atom) : Set Atom :=
  {a | CtxItem.bang a ∈ Δ}

/-- Membership characterization for `bangSet`. -/
theorem mem_bangSet {Atom : Type u} {Δ : IOContext Atom} {a : Atom} :
    a ∈ bangSet Δ ↔ CtxItem.bang a ∈ Δ :=
  Iff.rfl

/-- `bangSet` of the empty context is empty. -/
@[simp]
theorem bangSet_nil {Atom : Type u} : bangSet ([] : IOContext Atom) = ∅ := by
  ext a
  simp [bangSet]

/-- Adding a linear assumption does not change `bangSet`. -/
@[simp]
theorem bangSet_cons_lin {Atom : Type u} (a : Atom) (Δ : IOContext Atom) :
    bangSet (CtxItem.lin a :: Δ) = bangSet Δ := by
  ext x
  simp [bangSet]

/-- Adding a placeholder `□` does not change `bangSet`. -/
@[simp]
theorem bangSet_cons_hole {Atom : Type u} (Δ : IOContext Atom) :
    bangSet (CtxItem.hole :: Δ) = bangSet Δ := by
  ext x
  simp [bangSet]

/-- Adding an unrestricted assumption `!a` inserts `a` into `bangSet`. -/
@[simp]
theorem bangSet_cons_bang {Atom : Type u} (a : Atom) (Δ : IOContext Atom) :
    bangSet (CtxItem.bang a :: Δ) = insert a (bangSet Δ) := by
  ext x
  simp only [bangSet, Set.mem_ofPred_eq, List.mem_cons, CtxItem.bang.injEq]
  rfl

/-- `ContextDiff Δ_I Δ_O c` holds when `Δ_O` is obtained slot-by-slot from `Δ_I` by replacing
the multiset `c` of linear assumptions with `□` placeholders, leaving all other slots unchanged
(Hodas–Miller context difference `Δ_I - Δ_O = c` modulo `□`, `main.tex:602–604`). -/
inductive ContextDiff {Atom : Type u} :
    IOContext Atom → IOContext Atom → Multiset Atom → Prop where
  /-- Empty contexts have empty difference. -/
  | nil : ContextDiff [] [] 0
  /-- Preserving a slot contributes nothing to the consumed multiset. -/
  | keep {x Δ_I Δ_O c} :
      ContextDiff Δ_I Δ_O c → ContextDiff (x :: Δ_I) (x :: Δ_O) c
  /-- Consuming a linear slot `lin a` into `hole` records `a` in the consumed multiset. -/
  | consume {a Δ_I Δ_O c} :
      ContextDiff Δ_I Δ_O c → ContextDiff (CtxItem.lin a :: Δ_I) (CtxItem.hole :: Δ_O) (a ::ₘ c)

/-- `SubCtx Δ_O Δ_I` expresses `Δ_I ⊇ Δ_O` modulo `□` (`main.tex:503`): `Δ_O` arises from `Δ_I`
by consuming some multiset of linear slots into `□` placeholders. -/
def SubCtx {Atom : Type u} (Δ_O Δ_I : IOContext Atom) : Prop :=
  ∃ c : Multiset Atom, ContextDiff Δ_I Δ_O c

/-- Characterization of `SubCtx` in terms of `ContextDiff`. -/
theorem subCtx_iff {Atom : Type u} {Δ_O Δ_I : IOContext Atom} :
    SubCtx Δ_O Δ_I ↔ ∃ c : Multiset Atom, ContextDiff Δ_I Δ_O c :=
  Iff.rfl

/-- `ContextDiff` holds with empty consumed multiset for identical contexts. -/
theorem ContextDiff.refl {Atom : Type u} (Δ : IOContext Atom) : ContextDiff Δ Δ 0 := by
  induction Δ with
  | nil => exact .nil
  | cons x xs ih => exact .keep ih

/-- `SubCtx` is reflexive. -/
theorem SubCtx.refl {Atom : Type u} (Δ : IOContext Atom) : SubCtx Δ Δ :=
  ⟨0, ContextDiff.refl Δ⟩

/-- If `ContextDiff Δ_I Δ_O 0` then `Δ_I = Δ_O`. -/
theorem ContextDiff.eq_of_zero {Atom : Type u} {Δ_I Δ_O : IOContext Atom}
    (h : ContextDiff Δ_I Δ_O 0) : Δ_I = Δ_O := by
  generalize hc : (0 : Multiset Atom) = c at h
  induction h with
  | nil => rfl
  | keep _ ih => exact congrArg (_ :: ·) (ih hc)
  | consume _ => exact absurd hc.symm (fun h => Multiset.cons_ne_zero h)

/-- Appending two `ContextDiff` derivations adds their consumed multisets. -/
theorem ContextDiff.append {Atom : Type u} {Δ₁ Δ₁' Δ₂ Δ₂' : IOContext Atom}
    {c₁ c₂ : Multiset Atom} (h₁ : ContextDiff Δ₁ Δ₁' c₁) (h₂ : ContextDiff Δ₂ Δ₂' c₂) :
    ContextDiff (Δ₁ ++ Δ₂) (Δ₁' ++ Δ₂') (c₁ + c₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | keep _ ih => exact .keep ih
  | @consume a _ _ c _ ih =>
    simpa [Multiset.cons_add] using ContextDiff.consume (a := a) ih

/-- Consuming a single linear slot `lin a` inside a context `Δ₁ ++ lin a :: Δ₂`. -/
theorem ContextDiff.singleton_at {Atom : Type u} (Δ₁ Δ₂ : IOContext Atom) (a : Atom) :
    ContextDiff (Δ₁ ++ CtxItem.lin a :: Δ₂) (Δ₁ ++ CtxItem.hole :: Δ₂) {a} := by
  have h1 := ContextDiff.refl Δ₁
  have h2 : ContextDiff (CtxItem.lin a :: Δ₂) (CtxItem.hole :: Δ₂) {a} :=
    ContextDiff.consume (ContextDiff.refl Δ₂)
  simpa using h1.append h2

/-- If `ContextDiff Δ_I Δ_O {a}`, then `Δ_I` and `Δ_O` differ at a single slot where `lin a`
becomes `hole`. -/
theorem ContextDiff.exists_singleton_at {Atom : Type u} {Δ_I Δ_O : IOContext Atom} {a : Atom}
    (h : ContextDiff Δ_I Δ_O {a}) :
    ∃ Δ₁ Δ₂ : IOContext Atom,
      Δ_I = Δ₁ ++ CtxItem.lin a :: Δ₂ ∧ Δ_O = Δ₁ ++ CtxItem.hole :: Δ₂ := by
  generalize hc : ({a} : Multiset Atom) = c at h
  induction h with
  | nil => exact absurd hc (Multiset.singleton_ne_zero a)
  | @keep x _ _ _ _ ih =>
    rcases ih hc with ⟨Δ₁, Δ₂, rfl, rfl⟩
    exact ⟨x :: Δ₁, Δ₂, rfl, rfl⟩
  | @consume b Δ_I' Δ_O' c' h' _ =>
    have hcons : b ::ₘ c' = a ::ₘ 0 := hc.symm
    have hmem : b ∈ (a ::ₘ 0 : Multiset Atom) := hcons ▸ Multiset.mem_cons_self b c'
    have hba : b = a := by simpa using hmem
    subst hba
    have hc0 : c' = 0 := (Multiset.cons_inj_right b).mp hcons
    subst hc0
    have heq : Δ_I' = Δ_O' := h'.eq_of_zero
    subst heq
    exact ⟨[], Δ_I', rfl, rfl⟩

/-- Transitivity of `ContextDiff`: sequential consumption adds consumed multisets. -/
theorem ContextDiff.trans {Atom : Type u} {Δ₁ Δ₂ Δ₃ : IOContext Atom} {c₁ c₂ : Multiset Atom}
    (h₁ : ContextDiff Δ₁ Δ₂ c₁) (h₂ : ContextDiff Δ₂ Δ₃ c₂) :
    ContextDiff Δ₁ Δ₃ (c₁ + c₂) := by
  induction h₁ generalizing Δ₃ c₂ with
  | nil =>
    cases h₂
    simpa using ContextDiff.nil
  | keep _ ih =>
    cases h₂ with
    | keep h₂' => exact .keep (ih h₂')
    | consume h₂' =>
      simpa [Multiset.add_cons] using ContextDiff.consume (ih h₂')
  | @consume a _ _ _ _ ih =>
    cases h₂ with
    | keep h₂' =>
      simpa [Multiset.cons_add] using ContextDiff.consume (a := a) (ih h₂')

/-- `SubCtx` is transitive. -/
theorem SubCtx.trans {Atom : Type u} {Δ₁ Δ₂ Δ₃ : IOContext Atom}
    (h₁ : SubCtx Δ₃ Δ₂) (h₂ : SubCtx Δ₂ Δ₁) : SubCtx Δ₃ Δ₁ := by
  rcases h₁ with ⟨c₂, hc₂⟩
  rcases h₂ with ⟨c₁, hc₁⟩
  exact ⟨c₁ + c₂, hc₁.trans hc₂⟩

/-- Uniqueness of the consumed multiset in `ContextDiff`. -/
theorem ContextDiff.unique {Atom : Type u} {Δ_I Δ_O : IOContext Atom} {c₁ c₂ : Multiset Atom}
    (h₁ : ContextDiff Δ_I Δ_O c₁) (h₂ : ContextDiff Δ_I Δ_O c₂) : c₁ = c₂ := by
  induction h₁ generalizing c₂ with
  | nil =>
    cases h₂
    rfl
  | keep _ ih =>
    cases h₂ with
    | keep h₂' => exact ih h₂'
  | consume _ ih =>
    cases h₂ with
    | consume h₂' => exact congrArg (_ ::ₘ ·) (ih h₂')

/-- `ContextDiff` preserves the set of unrestricted (`!A`) assumptions. -/
theorem ContextDiff.bangSet_eq {Atom : Type u} {Δ_I Δ_O : IOContext Atom} {c : Multiset Atom}
    (h : ContextDiff Δ_I Δ_O c) : bangSet Δ_I = bangSet Δ_O := by
  induction h with
  | nil => rfl
  | @keep x _ _ _ _ ih =>
    cases x with
    | lin a => simp [ih]
    | bang a => simp [ih]
    | hole => simp [ih]
  | consume _ ih => simp [ih]

/-- Removing a paired head `(lin a, hole)` from `ContextDiff` removes `a` from the consumed
multiset. -/
theorem ContextDiff.of_cons_lin_hole {Atom : Type u} {Δ_I Δ_O : IOContext Atom}
    {c : Multiset Atom} {a : Atom}
    (h : ContextDiff (CtxItem.lin a :: Δ_I) (CtxItem.hole :: Δ_O) c) :
    ∃ c' : Multiset Atom, c = a ::ₘ c' ∧ ContextDiff Δ_I Δ_O c' := by
  cases h with
  | consume h' => exact ⟨_, rfl, h'⟩

/-- Splitting a `ContextDiff` across a sum `c₁ + c₂` yields an intermediate context `Δ_M`. -/
theorem ContextDiff.split {Atom : Type u} {Δ_I Δ_O : IOContext Atom} {c₁ c₂ : Multiset Atom}
    (h : ContextDiff Δ_I Δ_O (c₁ + c₂)) :
    ∃ Δ_M : IOContext Atom, ContextDiff Δ_I Δ_M c₁ ∧ ContextDiff Δ_M Δ_O c₂ := by
  classical
  generalize hc : c₁ + c₂ = c at h
  induction h generalizing c₁ c₂ with
  | nil =>
    have hc1 : c₁ = 0 := by
      have hcard := congrArg Multiset.card hc
      rw [Multiset.card_add, Multiset.card_zero] at hcard
      exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_right hcard)
    have hc2 : c₂ = 0 := by
      have hcard := congrArg Multiset.card hc
      rw [Multiset.card_add, Multiset.card_zero] at hcard
      exact Multiset.card_eq_zero.mp (Nat.eq_zero_of_add_eq_zero_left hcard)
    subst hc1; subst hc2
    exact ⟨[], .nil, .nil⟩
  | @keep x _ _ _ _ ih =>
    rcases ih hc with ⟨Δ_M, h₁, h₂⟩
    exact ⟨x :: Δ_M, .keep h₁, .keep h₂⟩
  | @consume a _ _ c' _ ih =>
    have hmem : a ∈ c₁ + c₂ := by
      rw [hc]
      exact Multiset.mem_cons_self a c'
    rcases Multiset.mem_add.mp hmem with ha₁ | ha₂
    · have hc1 : c₁ = a ::ₘ c₁.erase a := (Multiset.cons_erase ha₁).symm
      have hc' : c₁.erase a + c₂ = c' := by
        have hsum : a ::ₘ (c₁.erase a + c₂) = a ::ₘ c' := by
          rw [← Multiset.cons_add, ← hc1, hc]
        exact (Multiset.cons_inj_right a).mp hsum
      rcases ih hc' with ⟨Δ_M, h₁, h₂⟩
      refine ⟨CtxItem.hole :: Δ_M, ?_, .keep h₂⟩
      rw [hc1]
      exact .consume h₁
    · have hc2 : c₂ = a ::ₘ c₂.erase a := (Multiset.cons_erase ha₂).symm
      have hc' : c₁ + c₂.erase a = c' := by
        have hsum : a ::ₘ (c₁ + c₂.erase a) = a ::ₘ c' := by
          rw [← Multiset.add_cons, ← hc2, hc]
        exact (Multiset.cons_inj_right a).mp hsum
      rcases ih hc' with ⟨Δ_M, h₁, h₂⟩
      refine ⟨CtxItem.lin a :: Δ_M, .keep h₁, ?_⟩
      rw [hc2]
      exact .consume h₂

/-- Uniform proof system `Γ; Δ ⇒ G` for the Lolli fragment (`main.tex:568–574, 601–610`).
Here `Γ : Set Atom` holds the unrestricted (`!A`) assumptions and `Δ : Multiset Atom` holds the
linear assumptions. -/
inductive UniformProof {Atom : Type u} (P : Program Atom) :
    Set Atom → Multiset Atom → Goal Atom → Prop where
  /-- Additive conjunction right rule (`&`). -/
  | with_ {Γ Δ G₁ G₂} :
      UniformProof P Γ Δ G₁ → UniformProof P Γ Δ G₂ → UniformProof P Γ Δ (.with_ G₁ G₂)
  /-- Multiplicative unit right rule (`1`): requires empty linear context. -/
  | one {Γ} : UniformProof P Γ 0 .one
  /-- Multiplicative conjunction right rule (`⊗`): splits the linear context. -/
  | tensor {Γ Δ₁ Δ₂ G₁ G₂} :
      UniformProof P Γ Δ₁ G₁ → UniformProof P Γ Δ₂ G₂ →
      UniformProof P Γ (Δ₁ + Δ₂) (.tensor G₁ G₂)
  /-- Additive truth right rule (`⊤`): consumes any linear context. -/
  | top {Γ Δ} : UniformProof P Γ Δ .top
  /-- Linear implication right rule (`A ⊸ G`). -/
  | lolli {Γ Δ a G} :
      UniformProof P Γ (a ::ₘ Δ) G → UniformProof P Γ Δ (.lolli a G)
  /-- Exponential right rule (`!G`): requires empty linear context. -/
  | bang {Γ G} : UniformProof P Γ 0 G → UniformProof P Γ 0 (.bang G)
  /-- Linear initial rule: linear context is the singleton `{A}`. -/
  | init {Γ a} : UniformProof P Γ {a} (.atom a)
  /-- Intuitionistic initial rule: `A ∈ Γ` and linear context is empty. -/
  | initBang {Γ a} : a ∈ Γ → UniformProof P Γ 0 (.atom a)
  /-- Backchaining (unfold) on a program clause `(A ← G) ∈ P`. -/
  | unfold {Γ Δ a G} :
      Clause.mk a G ∈ P → UniformProof P Γ Δ G → UniformProof P Γ Δ (.atom a)

/-- Additive conjunction `&` is commutative in uniform proofs (`main.tex:967`). -/
theorem uniformProof_with_comm {Atom : Type u} {P : Program Atom}
    {Γ : Set Atom} {Δ : Multiset Atom} {G₁ G₂ : Goal Atom} :
    UniformProof P Γ Δ (.with_ G₁ G₂) ↔ UniformProof P Γ Δ (.with_ G₂ G₁) := by
  constructor <;> intro h <;> cases h with
  | with_ h₁ h₂ => exact .with_ h₂ h₁

/-- Uncertified IO proof system `Δ_I \ Δ_O ⊢ G` (`main.tex:485–543, 601–610`), with the repaired
intuitionistic `init!` rule `Δ_I, !A \ Δ_I, !A ⊢ A`. -/
inductive IOProof {Atom : Type u} (P : Program Atom) :
    IOContext Atom → IOContext Atom → Goal Atom → Prop where
  /-- Additive conjunction rule: duplicates input/output contexts. -/
  | with_ {Δ_I Δ_O G₁ G₂} :
      IOProof P Δ_I Δ_O G₁ → IOProof P Δ_I Δ_O G₂ → IOProof P Δ_I Δ_O (.with_ G₁ G₂)
  /-- Multiplicative unit rule: input context equals output context. -/
  | one {Δ_I} : IOProof P Δ_I Δ_I .one
  /-- Tensor rule: lazy context splitting through intermediate context `Δ_M`. -/
  | tensor {Δ_I Δ_M Δ_O G₁ G₂} :
      IOProof P Δ_I Δ_M G₁ → IOProof P Δ_M Δ_O G₂ → IOProof P Δ_I Δ_O (.tensor G₁ G₂)
  /-- Additive truth rule (`⊤`): succeeds for any `Δ_O ⊆ Δ_I` modulo `□`. -/
  | top {Δ_I Δ_O} : SubCtx Δ_O Δ_I → IOProof P Δ_I Δ_O .top
  /-- Linear implication rule: pushes `A` on input and demands `□` in that slot on output. -/
  | lolli {Δ_I Δ_O a G} :
      IOProof P (CtxItem.lin a :: Δ_I) (CtxItem.hole :: Δ_O) G →
      IOProof P Δ_I Δ_O (.lolli a G)
  /-- Exponential rule (`!G`): consumes no linear resources. -/
  | bang {Δ_I G} : IOProof P Δ_I Δ_I G → IOProof P Δ_I Δ_I (.bang G)
  /-- Linear initial rule: consumes one `lin a` slot into `hole`. -/
  | init {Δ₁ Δ₂ a} :
      IOProof P (Δ₁ ++ CtxItem.lin a :: Δ₂) (Δ₁ ++ CtxItem.hole :: Δ₂) (.atom a)
  /-- Intuitionistic initial rule (repaired): `!a` is present and not consumed. -/
  | initBang {Δ_I a} :
      CtxItem.bang a ∈ Δ_I → IOProof P Δ_I Δ_I (.atom a)
  /-- Unfold (backchaining) on a grounded program clause `(A ← G) ∈ P`. -/
  | unfold {Δ_I Δ_O a G} :
      Clause.mk a G ∈ P → IOProof P Δ_I Δ_O G → IOProof P Δ_I Δ_O (.atom a)

/-- Soundness of the IO system w.r.t. uniform proofs (`main.tex:601–603`, Hodas–Miller 1994). -/
theorem ioProof_sound {Atom : Type u} {P : Program Atom}
    {Δ_I Δ_O : IOContext Atom} {G : Goal Atom} (h : IOProof P Δ_I Δ_O G) :
    ∃ c : Multiset Atom, ContextDiff Δ_I Δ_O c ∧ UniformProof P (bangSet Δ_I) c G := by
  induction h with
  | with_ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hd₁, hp₁⟩
    rcases ih₂ with ⟨c₂, hd₂, hp₂⟩
    have hc : c₁ = c₂ := hd₁.unique hd₂
    subst hc
    exact ⟨c₁, hd₁, .with_ hp₁ hp₂⟩
  | one =>
    exact ⟨0, ContextDiff.refl _, .one⟩
  | tensor _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hd₁, hp₁⟩
    rcases ih₂ with ⟨c₂, hd₂, hp₂⟩
    rw [← hd₁.bangSet_eq] at hp₂
    exact ⟨c₁ + c₂, hd₁.trans hd₂, .tensor hp₁ hp₂⟩
  | top hsub =>
    rcases hsub with ⟨c, hd⟩
    exact ⟨c, hd, .top⟩
  | lolli _ ih =>
    rcases ih with ⟨c, hd, hp⟩
    rcases hd.of_cons_lin_hole with ⟨c', rfl, hd'⟩
    simp only [bangSet_cons_lin] at hp
    exact ⟨c', hd', .lolli hp⟩
  | bang _ ih =>
    rcases ih with ⟨c, hd, hp⟩
    have hc : c = 0 := hd.unique (ContextDiff.refl _)
    subst hc
    exact ⟨0, ContextDiff.refl _, .bang hp⟩
  | init =>
    exact ⟨{ _ }, ContextDiff.singleton_at _ _ _, .init⟩
  | initBang hmem =>
    exact ⟨0, ContextDiff.refl _, .initBang hmem⟩
  | unfold hcl _ ih =>
    rcases ih with ⟨c, hd, hp⟩
    exact ⟨c, hd, .unfold hcl hp⟩

/-- Completeness of the IO system w.r.t. uniform proofs (`main.tex:601–603`, Hodas–Miller 1994). -/
theorem ioProof_complete {Atom : Type u} {P : Program Atom}
    {Δ_I Δ_O : IOContext Atom} {c : Multiset Atom} {G : Goal Atom}
    (hd : ContextDiff Δ_I Δ_O c) (hp : UniformProof P (bangSet Δ_I) c G) :
    IOProof P Δ_I Δ_O G := by
  generalize hΓ : bangSet Δ_I = Γ at hp
  induction hp generalizing Δ_I Δ_O with
  | with_ _ _ ih₁ ih₂ =>
    exact .with_ (ih₁ hd hΓ) (ih₂ hd hΓ)
  | one =>
    have heq : Δ_I = Δ_O := hd.eq_of_zero
    subst heq
    exact .one
  | tensor _ _ ih₁ ih₂ =>
    rcases hd.split with ⟨Δ_M, hd₁, hd₂⟩
    have hΓM : bangSet Δ_M = Γ := by rw [← hd₁.bangSet_eq, hΓ]
    exact .tensor (ih₁ hd₁ hΓ) (ih₂ hd₂ hΓM)
  | top =>
    exact .top ⟨_, hd⟩
  | lolli _ ih =>
    exact .lolli (ih (.consume hd) (by simpa using hΓ))
  | bang _ ih =>
    have heq : Δ_I = Δ_O := hd.eq_of_zero
    subst heq
    exact .bang (ih (ContextDiff.refl Δ_I) hΓ)
  | init =>
    rcases hd.exists_singleton_at with ⟨Δ₁, Δ₂, rfl, rfl⟩
    exact .init
  | initBang hmem =>
    have heq : Δ_I = Δ_O := hd.eq_of_zero
    subst heq
    rw [← hΓ] at hmem
    exact .initBang hmem
  | unfold hcl _ ih =>
    exact .unfold hcl (ih hd hΓ)

/-- Hodas–Miller soundness and completeness of the IO system (`main.tex:601–603`):
`Δ_I \ Δ_O ⊢ G` iff there exists a context difference `Δ_I - Δ_O = c` with
`bangSet Δ_I; c ⇒ G`. -/
theorem ioProof_iff_uniformProof {Atom : Type u} {P : Program Atom}
    {Δ_I Δ_O : IOContext Atom} {G : Goal Atom} :
    IOProof P Δ_I Δ_O G ↔
      ∃ c : Multiset Atom, ContextDiff Δ_I Δ_O c ∧ UniformProof P (bangSet Δ_I) c G :=
  ⟨ioProof_sound, fun ⟨_, hd, hp⟩ => ioProof_complete hd hp⟩

/-- Literal Figure 2 (`main.tex:531`) variant of the IO system, where the intuitionistic
`init!` rule leaves the output context `Δ_O` unconstrained (`Δ_I, !A \ Δ_O, !A ⊢ A`). -/
inductive IOProofLiteral {Atom : Type u} (P : Program Atom) :
    IOContext Atom → IOContext Atom → Goal Atom → Prop where
  /-- Additive conjunction rule. -/
  | with_ {Δ_I Δ_O G₁ G₂} :
      IOProofLiteral P Δ_I Δ_O G₁ → IOProofLiteral P Δ_I Δ_O G₂ →
      IOProofLiteral P Δ_I Δ_O (.with_ G₁ G₂)
  /-- Multiplicative unit rule. -/
  | one {Δ_I} : IOProofLiteral P Δ_I Δ_I .one
  /-- Tensor rule. -/
  | tensor {Δ_I Δ_M Δ_O G₁ G₂} :
      IOProofLiteral P Δ_I Δ_M G₁ → IOProofLiteral P Δ_M Δ_O G₂ →
      IOProofLiteral P Δ_I Δ_O (.tensor G₁ G₂)
  /-- Additive truth rule (`⊤`). -/
  | top {Δ_I Δ_O} : SubCtx Δ_O Δ_I → IOProofLiteral P Δ_I Δ_O .top
  /-- Linear implication rule. -/
  | lolli {Δ_I Δ_O a G} :
      IOProofLiteral P (CtxItem.lin a :: Δ_I) (CtxItem.hole :: Δ_O) G →
      IOProofLiteral P Δ_I Δ_O (.lolli a G)
  /-- Exponential rule (`!G`). -/
  | bang {Δ_I G} : IOProofLiteral P Δ_I Δ_I G → IOProofLiteral P Δ_I Δ_I (.bang G)
  /-- Linear initial rule. -/
  | init {Δ₁ Δ₂ a} :
      IOProofLiteral P (Δ₁ ++ CtxItem.lin a :: Δ₂) (Δ₁ ++ CtxItem.hole :: Δ₂) (.atom a)
  /-- Literal Figure 2 (`main.tex:531`) intuitionistic initial rule with unconstrained `Δ_O`:
  `Δ_I, !a \ Δ_O, !a ⊢ a`. -/
  | initBangLiteral {Δ_I Δ_O a} :
      IOProofLiteral P (CtxItem.bang a :: Δ_I) (CtxItem.bang a :: Δ_O) (.atom a)
  /-- Unfold rule. -/
  | unfold {Δ_I Δ_O a G} :
      Clause.mk a G ∈ P → IOProofLiteral P Δ_I Δ_O G → IOProofLiteral P Δ_I Δ_O (.atom a)

/-- Counterexample refuting soundness of the literal Figure 2 (`main.tex:531`) `init!` rule:
for distinct atoms `a ≠ b` and the empty program, `[!a, lin b] \ [!a, hole] ⊢ a` is derivable
in `IOProofLiteral` with valid context difference `{b}`, yet `{a}; {b} ⇏ a` in uniform
provability because the linear resource `b` is never consumed. -/
theorem io_literal_unsound_counterexample {Atom : Type u} {a b : Atom} (hab : a ≠ b) :
    let Δ_I : IOContext Atom := [CtxItem.bang a, CtxItem.lin b]
    let Δ_O : IOContext Atom := [CtxItem.bang a, CtxItem.hole]
    ContextDiff Δ_I Δ_O {b} ∧
      IOProofLiteral (∅ : Program Atom) Δ_I Δ_O (.atom a) ∧
      ¬ UniformProof (∅ : Program Atom) (bangSet Δ_I) {b} (.atom a) := by
  refine ⟨.keep (.consume .nil), .initBangLiteral, ?_⟩
  intro h
  generalize hΔ : ({b} : Multiset Atom) = Δ at h
  cases h with
  | init =>
    have hmem : a ∈ ({b} : Multiset Atom) := hΔ ▸ Multiset.mem_singleton_self a
    exact hab (Multiset.mem_singleton.mp hmem)
  | initBang =>
    exact Multiset.singleton_ne_zero b hΔ
  | unfold hcl =>
    exact hcl

/-- Non-vacuity witness for `ioProof_iff_uniformProof` on a nontrivial multi-atom program
combining linear implication, tensor, additive conjunction, and backchaining. -/
theorem ioProof_nonvacuity :
    let P : Program ℕ := {Clause.mk 2 (.tensor (.atom 0) (.atom 1))}
    let Δ_I : IOContext ℕ := [CtxItem.bang 0, CtxItem.lin 1]
    let Δ_O : IOContext ℕ := [CtxItem.bang 0, CtxItem.hole]
    IOProof P Δ_I Δ_O (.atom 2) ∧ UniformProof P (bangSet Δ_I) {1} (.atom 2) := by
  have hU : UniformProof {Clause.mk 2 (.tensor (.atom 0) (.atom 1))}
      (bangSet ([CtxItem.bang 0, CtxItem.lin 1] : IOContext ℕ)) {1} (.atom 2) := by
    apply UniformProof.unfold (G := .tensor (.atom 0) (.atom 1)) rfl
    have h0 : (0 : ℕ) ∈ bangSet ([CtxItem.bang 0, CtxItem.lin 1] : IOContext ℕ) :=
      List.Mem.head _
    simpa using UniformProof.tensor (Δ₁ := 0) (Δ₂ := {1})
      (UniformProof.initBang h0) UniformProof.init
  have hDiff : ContextDiff ([CtxItem.bang 0, CtxItem.lin 1] : IOContext ℕ)
      [CtxItem.bang 0, CtxItem.hole] {1} := .keep (.consume .nil)
  exact ⟨ioProof_complete hDiff hU, hU⟩

end Papers.arxiv_2108_01610
