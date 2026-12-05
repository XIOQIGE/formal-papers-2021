module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tamar Datuashvili and Tunçar Şahan, "Actions and semi-direct products in categories of groups
with action", arXiv:2111.13542, https://arxiv.org/abs/2111.13542 (published in Hacettepe Journal
of Mathematics and Statistics, 52(1), 103-113, 2023, DOI: 10.15672/hujms.1028848). Original paper
copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.GroupTheory.GroupAction.GroupWithAction.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.TFAE

/-!
# General Actions, Derived Actions, and Semidirect Products in $\mathbf{Gr}^\bullet$

This module formalizes Section 2 and Section 3 of Tamar Datuashvili and Tunçar Şahan,
*Actions and semi-direct products in categories of groups with action*
(`arXiv:2111.13542v1`), developing general triples of
actions, split extensions, derived actions, and semidirect products in the full category
$\mathbf{Gr}^\bullet$ of groups with action on itself (`GroupWithAction` from
`PaperLib.GroupTheory.GroupAction.GroupWithAction.Basic`).

## Main declarations

- **Ideal equivalence (Section 2)**:
  - `Papers.arxiv_2111_13542.act_sub_self_mem_iff`: equivalence between $-g + g^a \in I$ and
    $g^a - g \in I$ for an additive subgroup $I$ of a group with action $G$.
  - `Papers.arxiv_2111_13542.act_sub_self_mem`: every ideal $I$ satisfies $g^a - g \in I$.
- **Action triples, split extensions, and derived actions in $\mathbf{Gr}^\bullet$ (Section 3)**:
  - `Papers.arxiv_2111_13542.ActionTriple`: a triple of action mappings
    $(\beta_+, \beta_\ast, \beta_{\ast^\circ}) = ((\cdot), (-)^{(-)}, (-)^{(-)})$ of $B$ on $A$.
  - `Papers.arxiv_2111_13542.GeneralSplitExtension`: a split short exact sequence
    $0 \to A \xrightarrow{i} E \underset{j}{\overset{p}{\rightleftarrows}} B \to 0$ in
    $\mathbf{Gr}^\bullet$.
  - `Papers.arxiv_2111_13542.GeneralSplitExtension.derivedTriple`: the derived action triple
    induced by a split extension in $\mathbf{Gr}^\bullet$.
  - `Papers.arxiv_2111_13542.ActionTriple.IsDerived`,
    `Papers.arxiv_2111_13542.ActionTriple.SatisfiesDerivedConds`.
  - `Papers.arxiv_2111_13542.ActionTriple.zero_aAct_of_add_aAct`,
    `Papers.arxiv_2111_13542.ActionTriple.zero_bAct_of_add_bAct`,
    `Papers.arxiv_2111_13542.ActionTriple.bAct_zero_of_bAct_add`.
  - `Papers.arxiv_2111_13542.ActionTriple.derivedTriple_satisfiesDerivedConds` and
    `Papers.arxiv_2111_13542.ActionTriple.derivedTriple_zero_laws` (Proposition 3.1).
- **Semidirect product $B \ltimes A$ and characterization theorem (Section 3)**:
  - `Papers.arxiv_2111_13542.ActionTriple.SemidirectProd`,
    `Papers.arxiv_2111_13542.ActionTriple.SemidirectProd.semiAct`,
    `Papers.arxiv_2111_13542.ActionTriple.IsSemidirectGwa`.
  - `Papers.arxiv_2111_13542.ActionTriple.IsSemidirectGwa.toSplitExtension` and
    `Papers.arxiv_2111_13542.ActionTriple.IsSemidirectGwa.derivedTriple_toSplitExtension_eq_iff`.
  - `Papers.arxiv_2111_13542.ActionTriple.isDerived_iff_satisfiesDerivedConds`,
    `Papers.arxiv_2111_13542.ActionTriple.SatisfiesDerivedConds.isSemidirectGwa`,
    `Papers.arxiv_2111_13542.ActionTriple.isDerived_tfae` (Theorem 3.2; see
    `README.md#formalization-notes` for the zero-preservation hypothesis in `(3) → (1)`).
- **Counterexamples to the unguarded implication `(3) → (1)`**:
  - `Papers.arxiv_2111_13542.ActionTriple.counterexampleZMod2Triple`,
    `Papers.arxiv_2111_13542.ActionTriple.counterexampleIntTriple`.

## Source correspondence

- `arXiv:2111.13542v1`:
  - Section 2, Definition 2.1 (items (1)–(3)) and following remark: `GroupWithActionIdeal` and
    `Papers.arxiv_2111_13542.act_sub_self_mem_iff`.
  - Section 3, split extensions Eq. (3.1), derived actions Eqs. (3.2)–(3.4):
    `Papers.arxiv_2111_13542.ActionTriple`, `Papers.arxiv_2111_13542.GeneralSplitExtension`,
    `Papers.arxiv_2111_13542.GeneralSplitExtension.derivedTriple`,
    `Papers.arxiv_2111_13542.ActionTriple.IsDerived`.
  - Section 3, Proposition 3.1 (parts (a)–(b), conditions `(1_A)`–`(4_A)` and `(1_B)`–`(4_B)`):
    `Papers.arxiv_2111_13542.ActionTriple.derivedTriple_satisfiesDerivedConds`,
    `Papers.arxiv_2111_13542.ActionTriple.derivedTriple_zero_laws`,
    `Papers.arxiv_2111_13542.ActionTriple.zero_aAct_of_add_aAct`,
    `Papers.arxiv_2111_13542.ActionTriple.zero_bAct_of_add_bAct`,
    `Papers.arxiv_2111_13542.ActionTriple.bAct_zero_of_bAct_add`.
  - Section 3, semidirect product Eqs. (3.5)–(3.6) and Theorem 3.2:
    `Papers.arxiv_2111_13542.ActionTriple.SemidirectProd`,
    `Papers.arxiv_2111_13542.ActionTriple.IsSemidirectGwa`,
    `Papers.arxiv_2111_13542.ActionTriple.isDerived_iff_satisfiesDerivedConds`,
    `Papers.arxiv_2111_13542.ActionTriple.SatisfiesDerivedConds.isSemidirectGwa`,
    `Papers.arxiv_2111_13542.ActionTriple.isDerived_tfae`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2111_13542

open PaperLib
open GroupWithAction

/-- For an additive subgroup `I` of a group with action `G`, the condition `-g + g^a ∈ I` for all
`a ∈ I` and `g ∈ G` is equivalent to `g^a - g ∈ I` for all `a ∈ I` and `g ∈ G`. -/
theorem act_sub_self_mem_iff {G : Type*} [AddGroup G] [GroupWithAction G] (I : AddSubgroup G) :
    (∀ a ∈ I, ∀ g : G, -g + GroupWithAction.act g a ∈ I) ↔
      (∀ a ∈ I, ∀ g : G, GroupWithAction.act g a - g ∈ I) := by
  constructor
  · intro h a ha g
    have hneg := h a ha (-g)
    rw [neg_neg, GroupWithAction.neg_act] at hneg
    have hneg' := I.neg_mem hneg
    rw [neg_add_rev, neg_neg, ← sub_eq_add_neg] at hneg'
    exact hneg'
  · intro h a ha g
    have hneg := h a ha (-g)
    rw [GroupWithAction.neg_act, sub_neg_eq_add] at hneg
    have hneg' := I.neg_mem hneg
    rw [neg_add_rev, neg_neg] at hneg'
    exact hneg'

/-- Every ideal `I : GroupWithActionIdeal G` satisfies `g^a - g ∈ I` for all `a ∈ I` and
`g ∈ G`. -/
lemma act_sub_self_mem {G : Type*} [AddGroup G] [GroupWithAction G]
    (I : GroupWithActionIdeal G) (g : G) {a : G} (ha : a ∈ I) :
    GroupWithAction.act g a - g ∈ I :=
  (act_sub_self_mem_iff I.toAddSubgroup).mp (fun _ hm x ↦ I.neg_add_act_mem x hm) a ha g

/-! ### 1. Triples of Actions and Split Extensions in $\mathbf{Gr}^\bullet$ -/

/-- A triple of actions `β = (β_+, β_*, β_{*°})` of `B` on `A` in $\mathbf{Gr}^\bullet$, consisting
of maps `smul : B → A → A` (`b · a`), `aAct : A → B → A` (`a^b`), and `bAct : B → A → A` (`b^a`). -/
@[ext]
structure ActionTriple (B A : Type*) where
  /-- The left action map `β_+(b, a) = b · a`. -/
  smul : B → A → A
  /-- The right action map `β_*(b, a) = a * b = a^b`. -/
  aAct : A → B → A
  /-- The dual cross-action map `β_{*°}(b, a) = a *° b = b^a`. -/
  bAct : B → A → A

/-- A split extension `0 → A → E ⇄ B → 0` of `B` by `A` in the full category $\mathbf{Gr}^\bullet$,
consisting of `E ∈ Gr^•` and homomorphisms `i : A → E`, `p : E → B`, `j : B → E` such that
`p ∘ j = id_B` (hence `p` is surjective) and `i` is a kernel of `p` (`i` is injective with image
`ker p`). -/
structure GeneralSplitExtension (B A : Type u) [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A] where
  /-- The middle extension object `E` in `GrpWithActionCat`. -/
  extObj : GrpWithActionCat.{u}
  /-- The kernel inclusion homomorphism `i : A → E`. -/
  inl : GroupWithActionHom A extObj
  /-- The surjective projection homomorphism `p : E → B`. -/
  proj : GroupWithActionHom extObj B
  /-- The splitting homomorphism `j : B → E`. -/
  sectionHom : GroupWithActionHom B extObj
  /-- Exactness composition `p ∘ i = 0`. -/
  proj_comp_inl : proj.comp inl = 0
  /-- Injectivity of the kernel morphism `i`. -/
  inl_injective : Function.Injective inl
  /-- Exactness at `E`: every element of `ker p` lies in the image of `i`. -/
  exact_ker (e : extObj) : proj e = 0 → ∃ a : A, inl a = e
  /-- Splitting identity `p ∘ j = id_B`. -/
  proj_comp_sectionHom : proj.comp sectionHom = GroupWithActionHom.id B

namespace GeneralSplitExtension

section Basic

variable {B A : Type u} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]

@[simp, grind =]
lemma proj_inl_apply (S : GeneralSplitExtension B A) (a : A) : S.proj (S.inl a) = 0 :=
  DFunLike.congr_fun S.proj_comp_inl a

@[simp, grind =]
lemma proj_sectionHom_apply (S : GeneralSplitExtension B A) (b : B) :
    S.proj (S.sectionHom b) = b :=
  DFunLike.congr_fun S.proj_comp_sectionHom b

/-- The projection `p : E → B` of a split extension is surjective. -/
lemma proj_surjective (S : GeneralSplitExtension B A) : Function.Surjective S.proj :=
  fun b ↦ ⟨S.sectionHom b, S.proj_sectionHom_apply b⟩

lemma proj_conj_eq_zero (S : GeneralSplitExtension B A) (b : B) (a : A) :
    S.proj (S.sectionHom b + S.inl a - S.sectionHom b) = 0 := by
  rw [map_sub, map_add, S.proj_sectionHom_apply, S.proj_inl_apply, add_zero, sub_self]

lemma proj_act_sub_eq_zero (S : GeneralSplitExtension B A) (b : B) (a : A) :
    S.proj (act (S.sectionHom b) (S.inl a) - S.sectionHom b) = 0 := by
  rw [map_sub, map_groupWithAction_act, S.proj_sectionHom_apply, S.proj_inl_apply, act_zero,
    sub_self]

lemma proj_act_inl_eq_zero (S : GeneralSplitExtension B A) (a : A) (b : B) :
    S.proj (act (S.inl a) (S.sectionHom b)) = 0 := by
  rw [map_groupWithAction_act, S.proj_inl_apply, zero_act]

/-- The triple of derived actions `(b · a, a^b, b^a)` induced by a split extension `S` in
$\mathbf{Gr}^\bullet$ via `i(b · a) = j(b) + i(a) - j(b)`, `i(a^b) = i(a)^{j(b)}`, and
`i(b^a) = j(b)^{i(a)} - j(b)`. -/
noncomputable def derivedTriple (S : GeneralSplitExtension B A) : ActionTriple B A where
  smul b a := (S.exact_ker _ (S.proj_conj_eq_zero b a)).choose
  aAct a b := (S.exact_ker _ (S.proj_act_inl_eq_zero a b)).choose
  bAct b a := (S.exact_ker _ (S.proj_act_sub_eq_zero b a)).choose

/-- Specification of the derived additive action `b · a` via `i(b · a) = j(b) + i(a) - j(b)`. -/
@[simp, grind =]
lemma inl_derivedTriple_smul (S : GeneralSplitExtension B A) (b : B) (a : A) :
    S.inl (S.derivedTriple.smul b a) = S.sectionHom b + S.inl a - S.sectionHom b :=
  (S.exact_ker _ (S.proj_conj_eq_zero b a)).choose_spec

/-- Specification of the derived action `a^b` via `i(a^b) = i(a)^{j(b)}`. -/
@[simp, grind =]
lemma inl_derivedTriple_aAct (S : GeneralSplitExtension B A) (a : A) (b : B) :
    S.inl (S.derivedTriple.aAct a b) = act (S.inl a) (S.sectionHom b) :=
  (S.exact_ker _ (S.proj_act_inl_eq_zero a b)).choose_spec

/-- Specification of the derived dual action `b^a` via `i(b^a) = j(b)^{i(a)} - j(b)`. -/
@[simp, grind =]
lemma inl_derivedTriple_bAct (S : GeneralSplitExtension B A) (b : B) (a : A) :
    S.inl (S.derivedTriple.bAct b a) = act (S.sectionHom b) (S.inl a) - S.sectionHom b :=
  (S.exact_ker _ (S.proj_act_sub_eq_zero b a)).choose_spec

/-- Additive rearrangement `j(b)^{i(a)} = i(b^a) + j(b)` of the derived dual action identity. -/
lemma act_sectionHom_inl (S : GeneralSplitExtension B A) (b : B) (a : A) :
    act (S.sectionHom b) (S.inl a) = S.inl (S.derivedTriple.bAct b a) + S.sectionHom b := by
  rw [S.inl_derivedTriple_bAct, sub_add_cancel]

/-- Uniqueness characterization of `S.derivedTriple` by its three defining identities under `i`. -/
theorem eq_derivedTriple_of_inl_eq (S : GeneralSplitExtension B A) {β : ActionTriple B A}
    (hsmul : ∀ (b : B) (a : A), S.inl (β.smul b a) = S.sectionHom b + S.inl a - S.sectionHom b)
    (haAct : ∀ (a : A) (b : B), S.inl (β.aAct a b) = act (S.inl a) (S.sectionHom b))
    (hbAct : ∀ (b : B) (a : A),
      S.inl (β.bAct b a) = act (S.sectionHom b) (S.inl a) - S.sectionHom b) :
    β = S.derivedTriple :=
  ActionTriple.ext
    (funext₂ fun b a ↦ S.inl_injective ((hsmul b a).trans (S.inl_derivedTriple_smul b a).symm))
    (funext₂ fun a b ↦ S.inl_injective ((haAct a b).trans (S.inl_derivedTriple_aAct a b).symm))
    (funext₂ fun b a ↦ S.inl_injective ((hbAct b a).trans (S.inl_derivedTriple_bAct b a).symm))

end Basic

end GeneralSplitExtension

namespace ActionTriple

/-! ### 2. Derived Action Conditions and Proposition 3.1 -/

/-- Predicate asserting that `β : ActionTriple B A` is a triple of derived actions of `B` on `A` in
$\mathbf{Gr}^\bullet$, i.e., induced by some split extension `S : GeneralSplitExtension B A`. -/
def IsDerived {B A : Type u} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]
    (β : ActionTriple B A) : Prop :=
  ∃ S : GeneralSplitExtension B A, S.derivedTriple = β

/-- Definitional characterization of `ActionTriple.IsDerived`. -/
lemma isDerived_iff {B A : Type u} [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A] (β : ActionTriple B A) :
    β.IsDerived ↔ ∃ S : GeneralSplitExtension B A, S.derivedTriple = β := Iff.rfl

/-- The derived action conditions in $\mathbf{Gr}^\bullet$: the three group action laws for `β_+`,
the eight compatibility laws `(1_A)`–`(4_A)` and `(1_B)`–`(4_B)`, and right unitality
`a^{0_B} = a`. -/
structure SatisfiesDerivedConds {B A : Type*} [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A] (β : ActionTriple B A) : Prop where
  /-- Left additive distributivity: `b · (a₁ + a₂) = b · a₁ + b · a₂`. -/
  smul_add (b : B) (a₁ a₂ : A) : β.smul b (a₁ + a₂) = β.smul b a₁ + β.smul b a₂
  /-- Left additive associativity: `(b₁ + b₂) · a = b₁ · (b₂ · a)`. -/
  add_smul (b₁ b₂ : B) (a : A) : β.smul (b₁ + b₂) a = β.smul b₁ (β.smul b₂ a)
  /-- Left additive unitality: `0 · a = a`. -/
  zero_smul (a : A) : β.smul 0 a = a
  /-- Condition `(1_A)`: `(a + a')^b = a^b + (a')^b`. -/
  add_aAct (a a' : A) (b : B) : β.aAct (a + a') b = β.aAct a b + β.aAct a' b
  /-- Condition `(2_A)`: `(b + b')^a = b^a + b · ((b')^a)`. -/
  add_bAct (b b' : B) (a : A) : β.bAct (b + b') a = β.bAct b a + β.smul b (β.bAct b' a)
  /-- Condition `(3_A)`: `(b · a)^{a'} + b^{a'} = b^{a'} + b · (a^{a'})`. -/
  act_smul_add_bAct (b : B) (a a' : A) :
    act (β.smul b a) a' + β.bAct b a' = β.bAct b a' + β.smul b (act a a')
  /-- Condition `(4_A)`: `(b · a)^{b'} = (b^{b'}) · (a^{b'})`. -/
  aAct_smul (b : B) (a : A) (b' : B) :
    β.aAct (β.smul b a) b' = β.smul (act b b') (β.aAct a b')
  /-- Condition `(1_B)`: `b^{a + a'} = (b^a)^{a'} + b^{a'}`. -/
  bAct_add (b : B) (a a' : A) : β.bAct b (a + a') = act (β.bAct b a) a' + β.bAct b a'
  /-- Condition `(2_B)`: `a^{b + b'} = (a^b)^{b'}`. -/
  aAct_add (a : A) (b b' : B) : β.aAct a (b + b') = β.aAct (β.aAct a b) b'
  /-- Condition `(3_B)`: `(a^{b · a'})^b = (a^b)^{a'}`. -/
  aAct_act_smul (a : A) (b : B) (a' : A) :
    β.aAct (act a (β.smul b a')) b = act (β.aAct a b) a'
  /-- Condition `(4_B)`: `(b^{b' · a})^{b'} = (b^{b'})^a`. -/
  aAct_bAct_smul (b b' : B) (a : A) :
    β.aAct (β.bAct b (β.smul b' a)) b' = β.bAct (act b b') a
  /-- Right unitality: `a^{0_B} = a`. -/
  aAct_zero (a : A) : β.aAct a 0 = a

section DerivedCondsZeroLemmas

/-- From `(1_A)` alone follows `0_A^b = 0_A` for all `b : B`. -/
theorem zero_aAct_of_add_aAct {B A : Type*} [AddGroup A] {β : ActionTriple B A}
    (h1A : ∀ (a a' : A) (b : B), β.aAct (a + a') b = β.aAct a b + β.aAct a' b) (b : B) :
    β.aAct 0 b = 0 :=
  add_left_cancel (a := β.aAct 0 b) (by rw [← h1A, zero_add, add_zero])

/-- From `(2_A)` and `0 · a = a` follows `0_B^a = 0_A` for all `a : A`. -/
theorem zero_bAct_of_add_bAct {B A : Type*} [AddGroup B] [AddGroup A] {β : ActionTriple B A}
    (h0 : ∀ a : A, β.smul 0 a = a)
    (h2A : ∀ (b b' : B) (a : A), β.bAct (b + b') a = β.bAct b a + β.smul b (β.bAct b' a))
    (a : A) : β.bAct 0 a = 0 :=
  add_left_cancel (a := β.bAct 0 a) (by
    have h := h2A 0 0 a
    rw [zero_add, h0] at h
    exact h.symm.trans (add_zero _).symm)

/-- From `(1_B)` alone follows `b^{0_A} = 0_A` for all `b : B`. -/
theorem bAct_zero_of_bAct_add {B A : Type*} [AddGroup A] [GroupWithAction A] {β : ActionTriple B A}
    (h1B : ∀ (b : B) (a a' : A), β.bAct b (a + a') = act (β.bAct b a) a' + β.bAct b a')
    (b : B) : β.bAct b 0 = 0 :=
  add_left_cancel (a := β.bAct b 0) (by
    have h := h1B b 0 0
    rw [zero_add, act_zero] at h
    exact h.symm.trans (add_zero _).symm)

end DerivedCondsZeroLemmas

section DerivedCondsLemmas

variable {B A : Type*} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]

/-- Under `SatisfiesDerivedConds`, `b · 0 = 0` for all `b : B`. -/
lemma SatisfiesDerivedConds.smul_zero {β : ActionTriple B A} (h : β.SatisfiesDerivedConds)
    (b : B) : β.smul b 0 = 0 :=
  add_left_cancel (a := β.smul b 0) (by rw [← h.smul_add, zero_add, add_zero])

/-- Under `SatisfiesDerivedConds`, `b · (-a) = -(b · a)` for all `b : B, a : A`. -/
lemma SatisfiesDerivedConds.smul_neg {β : ActionTriple B A} (h : β.SatisfiesDerivedConds)
    (b : B) (a : A) : β.smul b (-a) = -β.smul b a :=
  eq_neg_of_add_eq_zero_left (by rw [← h.smul_add, neg_add_cancel, h.smul_zero])

/-- Under `SatisfiesDerivedConds`, `0_A^b = 0_A` for all `b : B`. -/
theorem SatisfiesDerivedConds.zero_aAct {β : ActionTriple B A} (h : β.SatisfiesDerivedConds)
    (b : B) : β.aAct 0 b = 0 :=
  zero_aAct_of_add_aAct h.add_aAct b

/-- Under `SatisfiesDerivedConds`, `0_B^a = 0_A` for all `a : A`. -/
theorem SatisfiesDerivedConds.zero_bAct {β : ActionTriple B A} (h : β.SatisfiesDerivedConds)
    (a : A) : β.bAct 0 a = 0 :=
  zero_bAct_of_add_bAct h.zero_smul h.add_bAct a

/-- Under `SatisfiesDerivedConds`, `b^{0_A} = 0_A` for all `b : B`. -/
theorem SatisfiesDerivedConds.bAct_zero {β : ActionTriple B A} (h : β.SatisfiesDerivedConds)
    (b : B) : β.bAct b 0 = 0 :=
  bAct_zero_of_bAct_add h.bAct_add b

end DerivedCondsLemmas

section PropActCond

variable {B A : Type u} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]

/-- The triple of derived actions of `B` on `A` induced by any split extension `S` in
$\mathbf{Gr}^\bullet$ satisfies all group action laws for `β_+`, conditions `(1_A)`–`(4_A)` and
`(1_B)`–`(4_B)`, and `a^{0_B} = a`. -/
theorem derivedTriple_satisfiesDerivedConds (S : GeneralSplitExtension B A) :
    S.derivedTriple.SatisfiesDerivedConds where
  smul_add b a₁ a₂ := S.inl_injective <| by
    rw [S.inl_derivedTriple_smul, map_add, map_add, S.inl_derivedTriple_smul,
      S.inl_derivedTriple_smul]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]
  add_smul b₁ b₂ a := S.inl_injective <| by
    rw [S.inl_derivedTriple_smul, map_add, S.inl_derivedTriple_smul, S.inl_derivedTriple_smul]
    simp only [sub_eq_add_neg, neg_add_rev, add_assoc]
  zero_smul a := S.inl_injective <| by
    rw [S.inl_derivedTriple_smul, map_zero, zero_add, sub_zero]
  add_aAct a a' b := S.inl_injective <| by
    rw [S.inl_derivedTriple_aAct, map_add, add_act, map_add, S.inl_derivedTriple_aAct,
      S.inl_derivedTriple_aAct]
  add_bAct b b' a := S.inl_injective <| by
    rw [S.inl_derivedTriple_bAct, map_add S.sectionHom, map_add S.inl, S.inl_derivedTriple_bAct,
      S.inl_derivedTriple_smul, S.inl_derivedTriple_bAct, add_act]
    simp only [sub_eq_add_neg, neg_add_rev, add_assoc, neg_add_cancel_left]
  act_smul_add_bAct b a a' := S.inl_injective <| by
    rw [map_add, map_groupWithAction_act, S.inl_derivedTriple_smul, S.inl_derivedTriple_bAct,
      map_add, S.inl_derivedTriple_bAct, S.inl_derivedTriple_smul, map_groupWithAction_act,
      sub_act, add_act]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]
  aAct_smul b a b' := S.inl_injective <| by
    rw [S.inl_derivedTriple_aAct, S.inl_derivedTriple_smul, sub_act, add_act,
      ← map_groupWithAction_act S.sectionHom, ← S.inl_derivedTriple_aAct, S.inl_derivedTriple_smul]
  bAct_add b a a' := S.inl_injective <| by
    rw [S.inl_derivedTriple_bAct, map_add S.inl, map_add S.inl, map_groupWithAction_act,
      S.inl_derivedTriple_bAct, S.inl_derivedTriple_bAct, act_add, sub_act]
    simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]
  aAct_add a b b' := S.inl_injective <| by
    rw [S.inl_derivedTriple_aAct, map_add, act_add, ← S.inl_derivedTriple_aAct,
      ← S.inl_derivedTriple_aAct]
  aAct_act_smul a b a' := S.inl_injective <| by
    rw [S.inl_derivedTriple_aAct, map_groupWithAction_act, S.inl_derivedTriple_smul,
      sub_eq_add_neg, act_add, act_add, neg_act_cancel, map_groupWithAction_act,
      S.inl_derivedTriple_aAct]
  aAct_bAct_smul b b' a := S.inl_injective <| by
    rw [S.inl_derivedTriple_aAct, S.inl_derivedTriple_bAct, sub_act,
      S.inl_derivedTriple_smul, sub_eq_add_neg (S.sectionHom b' + S.inl a), act_add, act_add,
      neg_act_cancel, ← map_groupWithAction_act S.sectionHom, S.inl_derivedTriple_bAct]
  aAct_zero a := S.inl_injective <| by
    rw [S.inl_derivedTriple_aAct, map_zero, act_zero]

/-- Explicit statement of the four zero identities for derived action triples in
$\mathbf{Gr}^\bullet$: `0_A^b = 0_A`, `0_B^a = 0_A`, `b^{0_A} = 0_A`, and `a^{0_B} = a`. -/
theorem derivedTriple_zero_laws (S : GeneralSplitExtension B A) :
    (∀ b : B, S.derivedTriple.aAct 0 b = 0) ∧
    (∀ a : A, S.derivedTriple.bAct 0 a = 0) ∧
    (∀ b : B, S.derivedTriple.bAct b 0 = 0) ∧
    (∀ a : A, S.derivedTriple.aAct a 0 = a) := by
  have h := derivedTriple_satisfiesDerivedConds S
  exact ⟨h.zero_aAct, h.zero_bAct, h.bAct_zero, h.aAct_zero⟩

end PropActCond

/-! ### 3. Semidirect Product $B \ltimes A$ and Characterization in $\mathbf{Gr}^\bullet$ -/

/-- Underlying universal algebra carrier $B \ltimes A = B \times A$ associated to a triple of
actions `β : ActionTriple B A`, carrying the semidirect operations
`(b, a) + (b', a') = (b + b', a + b · a')` and
`(b, a)^{(b', a')} = (b^{b'}, (a^{a'})^{b'} + (b^{a'})^{b'})`. -/
@[ext]
structure SemidirectProd {B A : Type*} (β : ActionTriple B A) where
  /-- First coordinate in `B`. -/
  fst : B
  /-- Second coordinate in `A`. -/
  snd : A

namespace SemidirectProd

section AddOps

variable {B A : Type*} [AddGroup B] [AddGroup A] (β : ActionTriple B A)

/-- Coordinatewise zero `(0_B, 0_A)` on `SemidirectProd β`. -/
instance instZero : Zero (SemidirectProd β) := ⟨⟨0, 0⟩⟩

/-- Semidirect addition `(b, a) + (b', a') = (b + b', a + b · a')` on `SemidirectProd β`. -/
instance instAdd : Add (SemidirectProd β) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + β.smul x.fst y.snd⟩⟩

@[simp, grind =] lemma zero_fst : (0 : SemidirectProd β).fst = 0 := rfl
@[simp, grind =] lemma zero_snd : (0 : SemidirectProd β).snd = 0 := rfl
@[simp, grind =] lemma add_fst (x y : SemidirectProd β) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] lemma add_snd (x y : SemidirectProd β) :
    (x + y).snd = x.snd + β.smul x.fst y.snd := rfl

end AddOps

section ActOps

variable {B A : Type*} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]
  (β : ActionTriple B A)

/-- Semidirect binary action operation
`(b, a)^{(b', a')} = (b^{b'}, (a^{a'})^{b'} + (b^{a'})^{b'})` on `SemidirectProd β`. -/
def semiAct (x y : SemidirectProd β) : SemidirectProd β :=
  ⟨act x.fst y.fst, β.aAct (act x.snd y.snd) y.fst + β.aAct (β.bAct x.fst y.snd) y.fst⟩

@[simp, grind =] lemma semiAct_fst (x y : SemidirectProd β) :
    (semiAct β x y).fst = act x.fst y.fst := rfl
@[simp, grind =] lemma semiAct_snd (x y : SemidirectProd β) :
    (semiAct β x y).snd = β.aAct (act x.snd y.snd) y.fst + β.aAct (β.bAct x.fst y.snd) y.fst := rfl

end ActOps

end SemidirectProd

/-- Predicate asserting that the universal algebra `(B × A, +, semiAct)` is an object of
$\mathbf{Gr}^\bullet$: the semidirect addition is a group operation with identity `(0_B, 0_A)` and
the semidirect action `semiAct` satisfies the three group-with-action laws. -/
structure IsSemidirectGwa {B A : Type*} [AddGroup B] [GroupWithAction B]
    [AddGroup A] [GroupWithAction A] (β : ActionTriple B A) : Prop where
  /-- Associativity of semidirect addition. -/
  add_assoc (x y z : SemidirectProd β) : (x + y) + z = x + (y + z)
  /-- Left identity `(0_B, 0_A) + x = x`. -/
  zero_add (x : SemidirectProd β) : 0 + x = x
  /-- Right identity `x + (0_B, 0_A) = x`. -/
  add_zero (x : SemidirectProd β) : x + 0 = x
  /-- Existence of left inverses for semidirect addition. -/
  exists_neg (x : SemidirectProd β) : ∃ y : SemidirectProd β, y + x = 0
  /-- Action law (a): `x^{y + z} = (x^y)^z`. -/
  act_add (x y z : SemidirectProd β) :
    SemidirectProd.semiAct β x (y + z) =
      SemidirectProd.semiAct β (SemidirectProd.semiAct β x y) z
  /-- Action law (b): `(x + y)^z = x^z + y^z`. -/
  add_act (x y z : SemidirectProd β) :
    SemidirectProd.semiAct β (x + y) z =
      SemidirectProd.semiAct β x z + SemidirectProd.semiAct β y z
  /-- Action law (c): `x^{(0_B, 0_A)} = x`. -/
  act_zero (x : SemidirectProd β) : SemidirectProd.semiAct β x 0 = x

namespace IsSemidirectGwa

section ConstructGwa

variable {B A : Type*} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]

/-- Package a witness `h : β.IsSemidirectGwa` as an `AddGroup` structure on `SemidirectProd β`
whose addition and zero are definitionally the semidirect operations. -/
@[instance_reducible]
noncomputable def toAddGroup {β : ActionTriple B A} (h : β.IsSemidirectGwa) :
    AddGroup (SemidirectProd β) :=
  let _ : Neg (SemidirectProd β) := ⟨fun x ↦ (h.exists_neg x).choose⟩
  { add := (· + ·)
    zero := 0
    neg := fun x ↦ (h.exists_neg x).choose
    add_assoc := h.add_assoc
    zero_add := h.zero_add
    add_zero := h.add_zero
    neg_add_cancel := fun x ↦ (h.exists_neg x).choose_spec
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Package a witness `h : β.IsSemidirectGwa` as a `GroupWithAction` structure on
`SemidirectProd β` (with respect to `h.toAddGroup`) whose self-action is definitionally
`SemidirectProd.semiAct β`. -/
@[instance_reducible]
noncomputable def toGroupWithAction {β : ActionTriple B A} (h : β.IsSemidirectGwa) :
    @GroupWithAction (SemidirectProd β) h.toAddGroup :=
  let _ : AddGroup (SemidirectProd β) := h.toAddGroup
  { act := SemidirectProd.semiAct β
    add_act := h.add_act
    act_add := h.act_add
    act_zero := h.act_zero }

/-- From `h : β.IsSemidirectGwa`, recover `β.smul b 0 = 0` from right unitality `x + 0 = x`. -/
lemma smul_zero {β : ActionTriple B A} (h : β.IsSemidirectGwa) (b : B) : β.smul b 0 = 0 := by
  have hx := congrArg SemidirectProd.snd (h.add_zero ⟨b, 0⟩)
  simpa using hx

/-- From `h : β.IsSemidirectGwa`, recover `β.smul 0 a = a` from left unitality `0 + x = x`. -/
lemma zero_smul {β : ActionTriple B A} (h : β.IsSemidirectGwa) (a : A) : β.smul 0 a = a := by
  have hx := congrArg SemidirectProd.snd (h.zero_add ⟨0, a⟩)
  simpa using hx

/-- From `h : β.IsSemidirectGwa`, `0^{(b', a')} = 0` in `B ⋊ A` yields
`0_A^{b'} + (0_B^{a'})^{b'} = 0_A` for all `b' : B` and `a' : A`. -/
lemma zero_aAct_add_zero_bAct {β : ActionTriple B A} (h : β.IsSemidirectGwa) (b' : B) (a' : A) :
    β.aAct 0 b' + β.aAct (β.bAct 0 a') b' = 0 := by
  let _ : AddGroup (SemidirectProd β) := h.toAddGroup
  let _ : GroupWithAction (SemidirectProd β) := h.toGroupWithAction
  have hz : SemidirectProd.semiAct β 0 ⟨b', a'⟩ = 0 :=
    @GroupWithAction.zero_act (SemidirectProd β) h.toAddGroup h.toGroupWithAction ⟨b', a'⟩
  have hsnd := congrArg SemidirectProd.snd hz
  simpa only [SemidirectProd.semiAct_snd, SemidirectProd.zero_fst, SemidirectProd.zero_snd,
    zero_act] using hsnd

/-- From `h : β.IsSemidirectGwa`, `a^{0_B} = a + 0_A^{0_B}` for every `a : A`. -/
lemma aAct_zero_eq_add {β : ActionTriple B A} (h : β.IsSemidirectGwa) (a : A) :
    β.aAct a 0 = a + β.aAct 0 0 := by
  have h1 : β.aAct a 0 + β.aAct (β.bAct 0 0) 0 = a := by
    have hx := congrArg SemidirectProd.snd (h.act_zero ⟨0, a⟩)
    simpa [act_zero] using hx
  have h0 : β.aAct (β.bAct 0 0) 0 = -β.aAct 0 0 :=
    eq_neg_of_add_eq_zero_right (h.zero_aAct_add_zero_bAct 0 0)
  rw [h0] at h1
  exact eq_add_of_add_neg_eq h1

/-- From `h : β.IsSemidirectGwa`, `b^{0_A} = 0_B^{0_A}` for every `b : B`. -/
lemma bAct_zero_eq_zero_bAct_zero {β : ActionTriple B A} (h : β.IsSemidirectGwa) (b : B) :
    β.bAct b 0 = β.bAct 0 0 := by
  have hb : β.aAct 0 0 + β.aAct (β.bAct b 0) 0 = 0 := by
    have hx := congrArg SemidirectProd.snd (h.act_zero ⟨b, 0⟩)
    simpa [zero_act] using hx
  have h0 : β.aAct 0 0 + β.aAct (β.bAct 0 0) 0 = 0 := h.zero_aAct_add_zero_bAct 0 0
  have heq : β.aAct (β.bAct b 0) 0 = β.aAct (β.bAct 0 0) 0 := add_left_cancel (hb.trans h0.symm)
  rw [h.aAct_zero_eq_add (β.bAct b 0), h.aAct_zero_eq_add (β.bAct 0 0)] at heq
  exact add_right_cancel heq

end ConstructGwa

section SplitExtFromSemidirect

variable {B A : Type u} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]

/-- The concrete `GrpWithActionCat` object realized by `B ⋊ A` from `h : β.IsSemidirectGwa`. -/
noncomputable def toGrpWithActionCat {β : ActionTriple B A} (h : β.IsSemidirectGwa) :
    GrpWithActionCat.{u} :=
  @GrpWithActionCat.of (SemidirectProd β) h.toAddGroup h.toGroupWithAction

/-- Every witness `h : β.IsSemidirectGwa` canonically produces a split extension
`0 → A → B ⋊ A ⇄ B → 0` in $\mathbf{Gr}^\bullet$ with `i(a) = (0, a)`, `p(b, a) = b`, and
`j(b) = (b, 0)` (even without assuming `0_A^b = 0_A`). -/
noncomputable def toSplitExtension {β : ActionTriple B A} (h : β.IsSemidirectGwa) :
    GeneralSplitExtension B A :=
  let _ : AddGroup (SemidirectProd β) := h.toAddGroup
  let _ : GroupWithAction (SemidirectProd β) := h.toGroupWithAction
  { extObj := h.toGrpWithActionCat
    inl :=
      { toFun := fun a ↦ (⟨0, a⟩ : SemidirectProd β)
        map_zero' := rfl
        map_add' := fun a₁ a₂ ↦ SemidirectProd.ext (_root_.add_zero (0 : B)).symm (by
          change a₁ + a₂ = a₁ + β.smul 0 a₂
          rw [h.zero_smul])
        map_act' := fun a₁ a₂ ↦ SemidirectProd.ext (zero_act (0 : B)).symm (by
          change act a₁ a₂ = β.aAct (act a₁ a₂) 0 + β.aAct (β.bAct 0 a₂) 0
          have h0 : β.aAct (β.bAct 0 a₂) 0 = -β.aAct 0 0 :=
            eq_neg_of_add_eq_zero_right (h.zero_aAct_add_zero_bAct 0 a₂)
          rw [h.aAct_zero_eq_add, h0, add_neg_cancel_right]) }
    proj :=
      { toFun := fun (x : SemidirectProd β) ↦ x.fst
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl
        map_act' := fun _ _ ↦ rfl }
    sectionHom :=
      { toFun := fun b ↦ (⟨b, 0⟩ : SemidirectProd β)
        map_zero' := rfl
        map_add' := fun b₁ b₂ ↦ SemidirectProd.ext rfl (by
          change (0 : A) = 0 + β.smul b₁ 0
          rw [h.smul_zero, _root_.add_zero])
        map_act' := fun b₁ b₂ ↦ SemidirectProd.ext rfl (by
          change (0 : A) = β.aAct (act 0 0) b₂ + β.aAct (β.bAct b₁ 0) b₂
          rw [zero_act, h.bAct_zero_eq_zero_bAct_zero b₁, h.zero_aAct_add_zero_bAct b₂ 0]) }
    proj_comp_inl := GroupWithActionHom.ext fun _ ↦ rfl
    inl_injective := fun _ _ hxy ↦ congrArg SemidirectProd.snd hxy
    exact_ker := fun (x : SemidirectProd β) hx ↦ ⟨x.snd, SemidirectProd.ext hx.symm rfl⟩
    proj_comp_sectionHom := GroupWithActionHom.ext fun _ ↦ rfl }

/-- Exact formulas for the derived action triple of `h.toSplitExtension` in terms of `β`:
`b ·_S a = b · a`, `a^{b}_S = a^b - 0_A^b`, and `b^{a}_S = 0_A^{0_B} + b^a + 0_A^{0_B}`. -/
theorem derivedTriple_toSplitExtension_formulas {β : ActionTriple B A} (h : β.IsSemidirectGwa) :
    (∀ (b : B) (a : A), h.toSplitExtension.derivedTriple.smul b a = β.smul b a) ∧
    (∀ (a : A) (b : B), h.toSplitExtension.derivedTriple.aAct a b = β.aAct a b - β.aAct 0 b) ∧
    (∀ (b : B) (a : A),
      h.toSplitExtension.derivedTriple.bAct b a = β.aAct 0 0 + β.bAct b a + β.aAct 0 0) := by
  let _ : AddGroup (SemidirectProd β) := h.toAddGroup
  let _ : GroupWithAction (SemidirectProd β) := h.toGroupWithAction
  have h1 : ∀ (b : B) (a : A), h.toSplitExtension.derivedTriple.smul b a = β.smul b a := by
    intro b a
    apply h.toSplitExtension.inl_injective
    rw [h.toSplitExtension.inl_derivedTriple_smul]
    apply sub_eq_of_eq_add
    exact SemidirectProd.ext
      (by change b + 0 = 0 + b; rw [_root_.add_zero, _root_.zero_add])
      (by change 0 + β.smul b a = β.smul b a + β.smul 0 0
          rw [h.zero_smul, _root_.zero_add, _root_.add_zero])
  have h2 : ∀ (a : A) (b : B),
      h.toSplitExtension.derivedTriple.aAct a b = β.aAct a b - β.aAct 0 b := by
    intro a b
    apply h.toSplitExtension.inl_injective
    rw [h.toSplitExtension.inl_derivedTriple_aAct]
    exact SemidirectProd.ext
      (by change act (0 : B) b = 0; exact zero_act b)
      (by change β.aAct (act a 0) b + β.aAct (β.bAct 0 0) b = β.aAct a b - β.aAct 0 b
          have h0 : β.aAct (β.bAct 0 0) b = -β.aAct 0 b :=
            eq_neg_of_add_eq_zero_right (h.zero_aAct_add_zero_bAct b 0)
          rw [GroupWithAction.act_zero, h0, sub_eq_add_neg])
  have h3 : ∀ (b : B) (a : A),
      h.toSplitExtension.derivedTriple.bAct b a = β.aAct 0 0 + β.bAct b a + β.aAct 0 0 := by
    intro b a
    apply h.toSplitExtension.inl_injective
    rw [h.toSplitExtension.inl_derivedTriple_bAct]
    apply sub_eq_of_eq_add
    exact SemidirectProd.ext
      (by change act b 0 = 0 + b; rw [GroupWithAction.act_zero, _root_.zero_add])
      (by change β.aAct (act 0 a) 0 + β.aAct (β.bAct b a) 0 =
            (β.aAct 0 0 + β.bAct b a + β.aAct 0 0) + β.smul 0 0
          rw [GroupWithAction.zero_act, h.aAct_zero_eq_add (β.bAct b a), h.zero_smul,
            _root_.add_zero, _root_.add_assoc])
  exact ⟨h1, h2, h3⟩

/-- The canonical split extension `h.toSplitExtension` recovers `β` as its derived action triple
if and only if `0_A^b = 0_A` for all `b : B`. -/
theorem derivedTriple_toSplitExtension_eq_iff {β : ActionTriple B A} (h : β.IsSemidirectGwa) :
    h.toSplitExtension.derivedTriple = β ↔ ∀ b : B, β.aAct 0 b = 0 := by
  obtain ⟨h1, h2, h3⟩ := h.derivedTriple_toSplitExtension_formulas
  constructor
  · intro heq b
    have hder := derivedTriple_satisfiesDerivedConds h.toSplitExtension
    rw [heq] at hder
    exact hder.zero_aAct b
  · intro h0
    ext b a
    · exact h1 b a
    · rw [h2 b a, h0 a, sub_zero]
    · rw [h3 b a, h0 0, _root_.zero_add, _root_.add_zero]

end SplitExtFromSemidirect

end IsSemidirectGwa

section MainTheoremGwa

variable {B A : Type u} [AddGroup B] [GroupWithAction B] [AddGroup A] [GroupWithAction A]

/-- Direction `(2) → (3)` of Theorem 3.2: if `β` satisfies the derived
action conditions, then the semidirect product `B ⋊ A` is an object of $\mathbf{Gr}^\bullet$. -/
theorem SatisfiesDerivedConds.isSemidirectGwa {β : ActionTriple B A}
    (h : β.SatisfiesDerivedConds) : β.IsSemidirectGwa where
  add_assoc x y z := SemidirectProd.ext (add_assoc x.fst y.fst z.fst) (by
    simp only [SemidirectProd.add_fst, SemidirectProd.add_snd, h.smul_add, h.add_smul, add_assoc])
  zero_add x := SemidirectProd.ext (zero_add x.fst) (by
    simp only [SemidirectProd.add_snd, SemidirectProd.zero_fst, SemidirectProd.zero_snd,
      h.zero_smul, zero_add])
  add_zero x := SemidirectProd.ext (add_zero x.fst) (by
    simp only [SemidirectProd.add_snd, SemidirectProd.zero_snd, h.smul_zero, add_zero])
  exists_neg x := ⟨⟨-x.fst, β.smul (-x.fst) (-x.snd)⟩, SemidirectProd.ext (neg_add_cancel x.fst) (by
    simp only [SemidirectProd.add_snd, SemidirectProd.zero_snd, ← h.smul_add, neg_add_cancel,
      h.smul_zero])⟩
  act_add x y z := SemidirectProd.ext (act_add x.fst y.fst z.fst) (by
    simp only [SemidirectProd.semiAct_fst, SemidirectProd.semiAct_snd, SemidirectProd.add_fst,
      SemidirectProd.add_snd]
    rw [act_add x.snd y.snd (β.smul y.fst z.snd), h.bAct_add x.fst y.snd (β.smul y.fst z.snd),
      h.aAct_add _ y.fst z.fst, h.aAct_add _ y.fst z.fst, h.add_aAct _ _ y.fst,
      h.add_aAct _ _ z.fst, h.aAct_act_smul (act x.snd y.snd) y.fst z.snd,
      h.aAct_act_smul (β.bAct x.fst y.snd) y.fst z.snd, h.aAct_bAct_smul x.fst y.fst z.snd,
      add_act, h.add_aAct _ _ z.fst, add_assoc])
  add_act x y z := SemidirectProd.ext (add_act x.fst y.fst z.fst) (by
    simp only [SemidirectProd.semiAct_fst, SemidirectProd.semiAct_snd, SemidirectProd.add_fst,
      SemidirectProd.add_snd]
    rw [add_act, h.add_aAct, h.add_bAct, h.add_aAct, h.smul_add,
      add_assoc (β.aAct (act x.snd z.snd) z.fst),
      ← add_assoc (β.aAct (act (β.smul x.fst y.snd) z.snd) z.fst),
      ← h.add_aAct (act (β.smul x.fst y.snd) z.snd) (β.bAct x.fst z.snd) z.fst,
      h.act_smul_add_bAct x.fst y.snd z.snd, h.add_aAct, h.aAct_smul, h.aAct_smul,
      add_assoc, add_assoc])
  act_zero x := SemidirectProd.ext (act_zero x.fst) (by
    simp only [SemidirectProd.semiAct_snd, SemidirectProd.zero_fst, SemidirectProd.zero_snd,
      act_zero, h.aAct_zero, h.bAct_zero, add_zero])

/-- Direction `(1) ↔ (2)` of Theorem 3.2: a triple of actions
`β` of `B` on `A` is a derived action triple in $\mathbf{Gr}^\bullet$ if and only if it satisfies
`SatisfiesDerivedConds`. -/
theorem isDerived_iff_satisfiesDerivedConds (β : ActionTriple B A) :
    β.IsDerived ↔ β.SatisfiesDerivedConds := by
  constructor
  · rintro ⟨S, rfl⟩
    exact derivedTriple_satisfiesDerivedConds S
  · intro h
    refine ⟨h.isSemidirectGwa.toSplitExtension, ?_⟩
    exact (h.isSemidirectGwa.derivedTriple_toSplitExtension_eq_iff).mpr h.zero_aAct

/-- Amended Theorem 3.2 in $\mathbf{Gr}^\bullet$: for any
`A, B ∈ Gr^•` and action triple `β : ActionTriple B A`, the following are equivalent:
1. `β` is a triple of derived actions of `B` on `A` in $\mathbf{Gr}^\bullet$;
2. `β` satisfies `SatisfiesDerivedConds` (group action laws for `β_+`, `(1_A)`–`(4_A)`,
   `(1_B)`–`(4_B)`, and `a^{0_B} = a`);
3. the semidirect product `B ⋊ A` is an object of $\mathbf{Gr}^\bullet$ and `0_A^b = 0_A` for all
   `b : B`. -/
theorem isDerived_tfae (β : ActionTriple B A) :
    [β.IsDerived, β.SatisfiesDerivedConds,
      β.IsSemidirectGwa ∧ ∀ b : B, β.aAct 0 b = 0].TFAE := by
  tfae_have 1 → 2 := (isDerived_iff_satisfiesDerivedConds β).mp
  tfae_have 2 → 3 := fun h ↦ ⟨h.isSemidirectGwa, h.zero_aAct⟩
  tfae_have 3 → 1 := fun ⟨h, h0⟩ ↦
    ⟨h.toSplitExtension, (h.derivedTriple_toSplitExtension_eq_iff).mpr h0⟩
  tfae_finish

end MainTheoremGwa

/-! ### 4. Counterexamples to the Unguarded `(3) → (1)` Implication -/

section Counterexamples

/-- Counterexample triple on `A = B = WithTrivialSelfAct (ZMod 2)` with `b · a = a`,
`a^b = a + b`, and `b^a = 0`. Its semidirect product `B ⋊ A` is `ZMod 2 × ZMod 2` with the trivial
self-action (an object of $\mathbf{rGr}^\bullet \subseteq \mathbf{Gr}^\bullet$), and it even
satisfies `a^{0_B} = a`, `0_B^a = 0_A`, and `b^{0_A} = 0_A`, yet it fails `0_A^b = 0_A` and `(1_A)`
and is not a derived action. -/
def counterexampleZMod2Triple :
    ActionTriple (WithTrivialSelfAct (ZMod 2)) (WithTrivialSelfAct (ZMod 2)) where
  smul _ a := a
  aAct a b := a + b
  bAct _ _ := 0

@[simp]
lemma counterexampleZMod2Triple_smul (b a : WithTrivialSelfAct (ZMod 2)) :
    counterexampleZMod2Triple.smul b a = a := rfl

@[simp]
lemma counterexampleZMod2Triple_aAct (a b : WithTrivialSelfAct (ZMod 2)) :
    counterexampleZMod2Triple.aAct a b = a + b := rfl

@[simp]
lemma counterexampleZMod2Triple_bAct (b a : WithTrivialSelfAct (ZMod 2)) :
    counterexampleZMod2Triple.bAct b a = 0 := rfl

/-- The semidirect action for `counterexampleZMod2Triple` is the trivial self-action on
`ZMod 2 × ZMod 2`. -/
lemma counterexampleZMod2Triple_semiAct
    (x y : SemidirectProd counterexampleZMod2Triple) :
    SemidirectProd.semiAct counterexampleZMod2Triple x y = x := by
  ext
  · rfl
  · change (x.snd + y.fst) + (0 + y.fst) = x.snd
    rw [zero_add, add_assoc]
    have h2 : y.fst + y.fst = 0 := by
      have hz : ∀ z : ZMod 2, z + z = 0 := by decide
      exact WithTrivialSelfAct.ofTrivial.symm.injective
        (hz (WithTrivialSelfAct.ofTrivial.symm y.fst))
    rw [h2, add_zero]

/-- `counterexampleZMod2Triple` satisfies condition `(3)`: its semidirect product is in
$\mathbf{Gr}^\bullet$. -/
theorem counterexampleZMod2Triple_isSemidirectGwa :
    counterexampleZMod2Triple.IsSemidirectGwa where
  add_assoc x y z := SemidirectProd.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := SemidirectProd.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := SemidirectProd.ext (add_zero x.fst) (add_zero x.snd)
  exists_neg x := ⟨⟨-x.fst, -x.snd⟩,
    SemidirectProd.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)⟩
  act_add x y z := by
    rw [counterexampleZMod2Triple_semiAct, counterexampleZMod2Triple_semiAct,
      counterexampleZMod2Triple_semiAct]
  add_act x y z := by
    rw [counterexampleZMod2Triple_semiAct, counterexampleZMod2Triple_semiAct,
      counterexampleZMod2Triple_semiAct]
  act_zero x := counterexampleZMod2Triple_semiAct x 0

/-- `counterexampleZMod2Triple` satisfies `a^{0_B} = a`, `0_B^a = 0_A`, and `b^{0_A} = 0_A`, yet
fails `0_A^b = 0_A` at `b = 1` and is neither derived nor satisfies `SatisfiesDerivedConds`. -/
theorem counterexampleZMod2Triple_not_isDerived :
    (∀ a, counterexampleZMod2Triple.aAct a 0 = a) ∧
    (∀ a, counterexampleZMod2Triple.bAct 0 a = 0) ∧
    (∀ b, counterexampleZMod2Triple.bAct b 0 = 0) ∧
    ¬ counterexampleZMod2Triple.SatisfiesDerivedConds ∧
    ¬ counterexampleZMod2Triple.IsDerived := by
  have hnot : ¬ counterexampleZMod2Triple.SatisfiesDerivedConds := by
    intro h
    have h0 := h.zero_aAct (WithTrivialSelfAct.ofTrivial (1 : ZMod 2))
    have h1 : (0 : ZMod 2) + 1 = 0 := congrArg WithTrivialSelfAct.ofTrivial.symm h0
    exact (by decide : (0 : ZMod 2) + 1 ≠ 0) h1
  exact ⟨fun a ↦ add_zero a, fun _ ↦ rfl, fun _ ↦ rfl, hnot,
    fun hd ↦ hnot ((isDerived_iff_satisfiesDerivedConds _).mp hd)⟩

/-- Characteristic-zero counterexample triple on `A = B = WithTrivialSelfAct ℤ` with
`b · a = a`, `a^b = a + 1`, and `b^a = -2`. Its semidirect product is `ℤ × ℤ` with the trivial
self-action, yet all four zero laws fail and it is not a derived action. -/
def counterexampleIntTriple :
    ActionTriple (WithTrivialSelfAct ℤ) (WithTrivialSelfAct ℤ) where
  smul _ a := a
  aAct a _ := a + WithTrivialSelfAct.ofTrivial (1 : ℤ)
  bAct _ _ := WithTrivialSelfAct.ofTrivial (-2 : ℤ)

/-- The semidirect action for `counterexampleIntTriple` is the trivial self-action on `ℤ × ℤ`. -/
lemma counterexampleIntTriple_semiAct (x y : SemidirectProd counterexampleIntTriple) :
    SemidirectProd.semiAct counterexampleIntTriple x y = x := by
  ext
  · rfl
  · apply WithTrivialSelfAct.ofTrivial.symm.injective
    let s : ℤ := WithTrivialSelfAct.ofTrivial.symm x.snd
    change (s + 1) + (-2 + 1) = s
    omega

/-- `counterexampleIntTriple` satisfies condition `(3)` (`B ⋊ A ∈ Gr^•`). -/
theorem counterexampleIntTriple_isSemidirectGwa :
    counterexampleIntTriple.IsSemidirectGwa where
  add_assoc x y z := SemidirectProd.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := SemidirectProd.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := SemidirectProd.ext (add_zero x.fst) (add_zero x.snd)
  exists_neg x := ⟨⟨-x.fst, -x.snd⟩,
    SemidirectProd.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)⟩
  act_add x y z := by
    rw [counterexampleIntTriple_semiAct, counterexampleIntTriple_semiAct,
      counterexampleIntTriple_semiAct]
  add_act x y z := by
    rw [counterexampleIntTriple_semiAct, counterexampleIntTriple_semiAct,
      counterexampleIntTriple_semiAct]
  act_zero x := counterexampleIntTriple_semiAct x 0

/-- `counterexampleIntTriple` is not a derived action and fails `SatisfiesDerivedConds`. -/
theorem counterexampleIntTriple_not_isDerived :
    ¬ counterexampleIntTriple.SatisfiesDerivedConds ∧ ¬ counterexampleIntTriple.IsDerived := by
  have hnot : ¬ counterexampleIntTriple.SatisfiesDerivedConds := by
    intro h
    have h0 := h.aAct_zero (0 : WithTrivialSelfAct ℤ)
    have h1 : (0 : ℤ) + 1 = 0 := congrArg WithTrivialSelfAct.ofTrivial.symm h0
    omega
  exact ⟨hnot, fun hd ↦ hnot ((isDerived_iff_satisfiesDerivedConds _).mp hd)⟩

end Counterexamples

end ActionTriple

end Papers.arxiv_2111_13542
