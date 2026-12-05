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

public import Papers.arxiv_2111_13542.ReducedActions
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Self-Actions, Ideal Actions, Non-Examples, and Concrete Witnesses

This module formalizes the concluding results and remarks of Section 4 of Tamar Datuashvili and
Tunçar Şahan, *Actions and semi-direct products in categories of groups with action*
(`arXiv:2111.13542v1`), namely Lemma 4.3
(derived self-action of $A$ on itself), the remark on the naive non-derived self-action
($a^{\circ a'} = a^{a'}$), Corollary 4.4 (derived action of $A$ on an ideal
$I \subseteq A$), and concrete nontrivial witnesses in both
$\mathbf{Gr}^\bullet$ and $\mathbf{rGr}^\bullet$.

## Main declarations

- **Self-action of $A$ on itself (Lemma 4.3)**:
  - `Papers.arxiv_2111_13542.ActionTriple.selfAction`: the triple $a \cdot a' = a + a' - a$,
    $(a')^{\triangleright a} = (a')^a$, $a^{\circ a'} = a^{a'} - a$.
  - `Papers.arxiv_2111_13542.ActionTriple.selfAction_satisfiesDerivedConds`,
    `Papers.arxiv_2111_13542.ActionTriple.selfAction_isDerived`: `selfAction A` is a derived action
    in $\mathbf{Gr}^\bullet$.
  - `Papers.arxiv_2111_13542.ActionTriple.selfAction_satisfiesReducedDerivedConds`,
    `Papers.arxiv_2111_13542.ActionTriple.selfAction_isReducedDerived`: when
    $A \in \mathbf{rGr}^\bullet$, `selfAction A` is a derived action in $\mathbf{rGr}^\bullet$.
- **Non-example remark after Lemma 4.3**:
  - `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction`: the triple $a \cdot a' = a + a' - a$,
    $(a')^{\triangleright a} = (a')^a$, $a^{\circ a'} = a^{a'}$.
  - `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_cond2A_of_noncomm`,
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_cond1B`,
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_isDerived`,
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_isReducedDerived`: whenever $A$ is
    nontrivial, `naiveSelfAction A` violates $(1_B)$ (and $(2_A)$ when non-abelian) and is not a
    derived action in $\mathbf{Gr}^\bullet$ (nor in $\mathbf{rGr}^\bullet$).
- **Action of $A$ on an ideal $I \subseteq A$ (Corollary 4.4)**:
  - `Papers.arxiv_2111_13542.ActionTriple.idealAction`: the triple $a \cdot i = a + i - a$,
    $i^{\triangleright a} = i^a$, $a^{\circ i} = a^i - a$ of $A$ on an ideal `I`.
  - `Papers.arxiv_2111_13542.ActionTriple.idealAction_satisfiesDerivedConds`,
    `Papers.arxiv_2111_13542.ActionTriple.idealAction_isDerived`: `idealAction I` is a derived
    action in $\mathbf{Gr}^\bullet$.
  - `Papers.arxiv_2111_13542.ActionTriple.idealAction_satisfiesReducedDerivedConds`,
    `Papers.arxiv_2111_13542.ActionTriple.idealAction_isReducedDerived`: when
    $A \in \mathbf{rGr}^\bullet$, `idealAction I` is a derived action in $\mathbf{rGr}^\bullet$.
- **Concrete nontrivial witnesses**:
  - `Papers.arxiv_2111_13542.ActionTriple.witness_nonabelian_selfAction_perm_fin3`: nontrivial
    non-abelian derived self-action on `WithConjSelfAct (Additive (Equiv.Perm (Fin 3)))` in
    $\mathbf{Gr}^\bullet \setminus \mathbf{rGr}^\bullet$.
  - `Papers.arxiv_2111_13542.ActionTriple.witness_reduced_selfAction_and_idealAction_signZMod3x2`:
    nontrivial reduced derived actions on `SignZMod3x2` and on its proper nonzero stabilizer ideal
    in $\mathbf{rGr}^\bullet$.

## Source correspondence

- `arXiv:2111.13542v1`:
  - Section 4, Lemma 4.3:
    `Papers.arxiv_2111_13542.ActionTriple.selfAction`,
    `Papers.arxiv_2111_13542.ActionTriple.selfAction_isDerived`,
    `Papers.arxiv_2111_13542.ActionTriple.selfAction_isReducedDerived`.
  - Section 4, remark following Lemma 4.3 (on the non-derived self-action):
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction`,
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_cond2A_of_noncomm`,
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_cond1B`,
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_isDerived`,
    `Papers.arxiv_2111_13542.ActionTriple.naiveSelfAction_not_isReducedDerived`.
  - Section 4, Corollary 4.4:
    `Papers.arxiv_2111_13542.ActionTriple.idealAction`,
    `Papers.arxiv_2111_13542.ActionTriple.idealAction_isDerived`,
    `Papers.arxiv_2111_13542.ActionTriple.idealAction_isReducedDerived`.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2111_13542

open PaperLib
open GroupWithAction

namespace ActionTriple

/-! ### 1. Self-Action of $A$ on Itself (Lemma 4.3) -/

section SelfAction

variable (A : Type u) [AddGroup A] [GroupWithAction A]

/-- The canonical action triple of `A ∈ Gr^•` on itself given by
`a · a' = a + a' - a`, `(a')^{▷ a} = (a')^a`, and `a^{∘ a'} = a^{a'} - a`. -/
def selfAction : ActionTriple A A where
  smul a a' := a + a' - a
  aAct a' a := act a' a
  bAct a a' := act a a' - a

@[simp, grind =] lemma selfAction_smul (a a' : A) : (selfAction A).smul a a' = a + a' - a := rfl
@[simp, grind =] lemma selfAction_aAct (a' a : A) : (selfAction A).aAct a' a = act a' a := rfl
@[simp, grind =] lemma selfAction_bAct (a a' : A) : (selfAction A).bAct a a' = act a a' - a := rfl

/-- `selfAction A` satisfies `SatisfiesDerivedConds` for every `A ∈ Gr^•`. -/
theorem selfAction_satisfiesDerivedConds : (selfAction A).SatisfiesDerivedConds where
  smul_add b a₁ a₂ := by
    simp only [selfAction_smul, sub_eq_add_neg, add_assoc, neg_add_cancel_left]
  add_smul b₁ b₂ a := by
    simp only [selfAction_smul, sub_eq_add_neg, neg_add_rev, add_assoc]
  zero_smul a := by
    simp only [selfAction_smul, zero_add, sub_zero]
  add_aAct a a' b := add_act a a' b
  add_bAct b b' a := by
    simp only [selfAction_bAct, selfAction_smul, add_act, sub_eq_add_neg, neg_add_rev, add_assoc,
      neg_add_cancel_left]
  act_smul_add_bAct b a a' := by
    simp only [selfAction_smul, selfAction_bAct, sub_eq_add_neg, add_act, neg_act, add_assoc,
      neg_add_cancel_left]
  aAct_smul b a b' := by
    simp only [selfAction_aAct, selfAction_smul, sub_act, add_act]
  bAct_add b a a' := by
    simp only [selfAction_bAct, sub_eq_add_neg, act_add, add_act, neg_act, add_assoc,
      neg_add_cancel_left]
  aAct_add a b b' := act_add a b b'
  aAct_act_smul a b a' := by
    simp only [selfAction_aAct, selfAction_smul, sub_eq_add_neg, act_add, neg_act_cancel]
  aAct_bAct_smul b b' a := by
    simp only [selfAction_aAct, selfAction_bAct, selfAction_smul, sub_eq_add_neg, add_act, neg_act,
      act_add, neg_act_cancel]
  aAct_zero a := act_zero a

/-- Lemma 4.3 in $\mathbf{Gr}^\bullet$: for every `A ∈ Gr^•`, `selfAction A` is a
derived action in $\mathbf{Gr}^\bullet$. -/
theorem selfAction_isDerived : (selfAction A).IsDerived :=
  (isDerived_iff_satisfiesDerivedConds (selfAction A)).mpr (selfAction_satisfiesDerivedConds A)

/-- For every reduced group with action `A ∈ rGr^•`, `selfAction A` satisfies
`SatisfiesReducedDerivedConds`. -/
theorem selfAction_satisfiesReducedDerivedConds [IsReducedGroupWithAction A] :
    (selfAction A).SatisfiesReducedDerivedConds where
  derived := selfAction_satisfiesDerivedConds A
  reduced :=
    { smul_act := fun b a a' ↦ by
        simp only [selfAction_smul]
        rw [IsReducedGroupWithAction.add_comm b (act a a'), add_sub_cancel_right]
      smul_aAct := fun b a b' ↦ by
        simp only [selfAction_smul, selfAction_aAct]
        rw [IsReducedGroupWithAction.add_comm b (act a b'), add_sub_cancel_right]
      act_smul := fun b b' a ↦ by
        simp only [selfAction_smul]
        rw [IsReducedGroupWithAction.add_comm (act b b') a, add_sub_cancel_right]
      bAct_act_right := fun b a a' ↦ by simp only [selfAction_bAct, act_act_self]
      aAct_act_right := fun a b b' ↦ by simp only [selfAction_aAct, act_act_self]
      aAct_add_comm := fun a b a' ↦ IsReducedGroupWithAction.add_comm (act a b) a'
      act_aAct_right := fun a a' b ↦ by simp only [selfAction_aAct, act_act_self]
      act_bAct_right := fun a b a' ↦ by
        simp only [selfAction_bAct, sub_eq_add_neg, act_add, act_act_self, act_neg_cancel]
      bAct_bAct_right := fun b b' a ↦ by
        simp only [selfAction_bAct, sub_eq_add_neg, act_add, act_act_self, act_neg_cancel,
          add_neg_cancel]
      bAct_aAct_right := fun b a b' ↦ by
        simp only [selfAction_bAct, selfAction_aAct, act_act_self] }

/-- Lemma 4.3 in $\mathbf{rGr}^\bullet$: for every `A ∈ rGr^•`, `selfAction A` is
a derived action in $\mathbf{rGr}^\bullet$. -/
theorem selfAction_isReducedDerived [IsReducedGroupWithAction A] :
    (selfAction A).IsReducedDerived :=
  (isReducedDerived_iff_satisfiesReducedDerivedConds (selfAction A)).mpr
    (selfAction_satisfiesReducedDerivedConds A)

end SelfAction

/-! ### 2. Non-Example Remark: Naive Self-Action `a^{∘ a'} = a^{a'}` -/

section NaiveSelfAction

variable (A : Type u) [AddGroup A] [GroupWithAction A]

/-- The naive self-action triple of `A` on itself with `a · a' = a + a' - a`,
`(a')^{▷ a} = (a')^a`, and unmodified dual action `a^{∘ a'} = a^{a'}`. -/
def naiveSelfAction : ActionTriple A A where
  smul a a' := a + a' - a
  aAct a' a := act a' a
  bAct a a' := act a a'

@[simp, grind =] lemma naiveSelfAction_smul (a a' : A) :
    (naiveSelfAction A).smul a a' = a + a' - a := rfl
@[simp, grind =] lemma naiveSelfAction_aAct (a' a : A) :
    (naiveSelfAction A).aAct a' a = act a' a := rfl
@[simp, grind =] lemma naiveSelfAction_bAct (a a' : A) :
    (naiveSelfAction A).bAct a a' = act a a' := rfl

/-- On any nontrivial `A ∈ Gr^•`, `naiveSelfAction A` fails condition `(1_B)`
(`b^{a + a'} = (b^a)^{a'} + b^{a'}`). -/
theorem naiveSelfAction_not_cond1B [Nontrivial A] :
    ¬ (∀ b a a' : A, (naiveSelfAction A).bAct b (a + a') =
      act ((naiveSelfAction A).bAct b a) a' + (naiveSelfAction A).bAct b a') := by
  intro h1B
  obtain ⟨b, hb⟩ := exists_ne (0 : A)
  have h := h1B b 0 0
  simp only [naiveSelfAction_bAct, add_zero, act_zero] at h
  exact hb (add_left_cancel (a := b) (h.symm.trans (add_zero b).symm))

/-- On any non-abelian `A ∈ Gr^•` with elements `b, b', a` such that `b` does not commute with
`(b')^a`, `naiveSelfAction A` also fails condition `(2_A)`. -/
theorem naiveSelfAction_not_cond2A_of_noncomm {b b' a : A}
    (hnc : b + act b' a ≠ act b' a + b) :
    ¬ (∀ x y z : A, (naiveSelfAction A).bAct (x + y) z =
      (naiveSelfAction A).bAct x z +
        (naiveSelfAction A).smul x ((naiveSelfAction A).bAct y z)) := by
  intro h2A
  have h := h2A b b' a
  simp only [naiveSelfAction_bAct, naiveSelfAction_smul, add_act] at h
  have hcancel : act b' a = b + act b' a - b := add_left_cancel h
  exact hnc (eq_add_of_sub_eq hcancel.symm)

/-- On any nontrivial `A ∈ Gr^•`, `naiveSelfAction A` is not a derived action in
$\mathbf{Gr}^\bullet$. -/
theorem naiveSelfAction_not_isDerived [Nontrivial A] : ¬ (naiveSelfAction A).IsDerived := by
  intro h
  exact naiveSelfAction_not_cond1B A ((isDerived_iff_satisfiesDerivedConds _).mp h).bAct_add

/-- On any nontrivial `A ∈ rGr^•`, `naiveSelfAction A` is not a derived action in
$\mathbf{rGr}^\bullet$. -/
theorem naiveSelfAction_not_isReducedDerived [IsReducedGroupWithAction A] [Nontrivial A] :
    ¬ (naiveSelfAction A).IsReducedDerived := by
  intro h
  exact naiveSelfAction_not_cond1B A
    ((isReducedDerived_iff_satisfiesReducedDerivedConds _).mp h).derived.bAct_add

end NaiveSelfAction

/-! ### 3. Action of $A$ on an Ideal $I \subseteq A$ (Corollary 4.4) -/

section IdealAction

variable {A : Type u} [AddGroup A] [GroupWithAction A]

/-- Inherited `GroupWithAction` structure on the subtype `↥I` of an ideal
`I : GroupWithActionIdeal A`. -/
instance instGroupWithActionIdealSubtype (I : GroupWithActionIdeal A) :
    GroupWithAction ↥I where
  act x y := ⟨act x.1 y.1, I.act_mem y.1 x.2⟩
  add_act x y z := Subtype.ext (add_act x.1 y.1 z.1)
  act_add x y z := Subtype.ext (act_add x.1 y.1 z.1)
  act_zero x := Subtype.ext (act_zero x.1)

@[simp, norm_cast, grind =]
lemma coe_ideal_act (I : GroupWithActionIdeal A) (x y : ↥I) :
    ((act x y : ↥I) : A) = act (x : A) (y : A) := rfl

/-- Every ideal of a reduced group with action is itself a reduced group with action. -/
instance instIsReducedGroupWithActionIdealSubtype [IsReducedGroupWithAction A]
    (I : GroupWithActionIdeal A) : IsReducedGroupWithAction ↥I where
  act_add_comm_of_ne_zero _ x z :=
    Subtype.ext (IsReducedGroupWithAction.add_comm (act x.1 _) z.1)
  act_act_self x y z := Subtype.ext (act_act_self x.1 y.1 z.1)

/-- The canonical action triple of `A ∈ Gr^•` on an ideal `I : GroupWithActionIdeal A` given by
`a · i = a + i - a`, `i^{▷ a} = i^a`, and `a^{∘ i} = a^i - a`. -/
def idealAction (I : GroupWithActionIdeal A) : ActionTriple A ↥I where
  smul a i := ⟨a + i.1 - a, by
    rw [sub_eq_add_neg]
    exact I.normal'.conj_mem i.1 i.2 a⟩
  aAct i a := ⟨act i.1 a, I.act_mem a i.2⟩
  bAct a i := ⟨act a i.1 - a, act_sub_self_mem I a i.2⟩

@[simp, norm_cast, grind =]
lemma idealAction_smul_coe (I : GroupWithActionIdeal A) (a : A) (i : ↥I) :
    (((idealAction I).smul a i : ↥I) : A) = a + (i : A) - a := rfl

@[simp, norm_cast, grind =]
lemma idealAction_aAct_coe (I : GroupWithActionIdeal A) (i : ↥I) (a : A) :
    (((idealAction I).aAct i a : ↥I) : A) = act (i : A) a := rfl

@[simp, norm_cast, grind =]
lemma idealAction_bAct_coe (I : GroupWithActionIdeal A) (a : A) (i : ↥I) :
    (((idealAction I).bAct a i : ↥I) : A) = act a (i : A) - a := rfl

/-- `idealAction I` satisfies `SatisfiesDerivedConds` for every ideal `I` of `A ∈ Gr^•`. -/
theorem idealAction_satisfiesDerivedConds (I : GroupWithActionIdeal A) :
    (idealAction I).SatisfiesDerivedConds := by
  have hself := selfAction_satisfiesDerivedConds A
  exact
    { smul_add := fun b a₁ a₂ ↦ Subtype.ext (hself.smul_add b a₁.1 a₂.1)
      add_smul := fun b₁ b₂ a ↦ Subtype.ext (hself.add_smul b₁ b₂ a.1)
      zero_smul := fun a ↦ Subtype.ext (hself.zero_smul a.1)
      add_aAct := fun a a' b ↦ Subtype.ext (hself.add_aAct a.1 a'.1 b)
      add_bAct := fun b b' a ↦ Subtype.ext (hself.add_bAct b b' a.1)
      act_smul_add_bAct := fun b a a' ↦ Subtype.ext (hself.act_smul_add_bAct b a.1 a'.1)
      aAct_smul := fun b a b' ↦ Subtype.ext (hself.aAct_smul b a.1 b')
      bAct_add := fun b a a' ↦ Subtype.ext (hself.bAct_add b a.1 a'.1)
      aAct_add := fun a b b' ↦ Subtype.ext (hself.aAct_add a.1 b b')
      aAct_act_smul := fun a b a' ↦ Subtype.ext (hself.aAct_act_smul a.1 b a'.1)
      aAct_bAct_smul := fun b b' a ↦ Subtype.ext (hself.aAct_bAct_smul b b' a.1)
      aAct_zero := fun a ↦ Subtype.ext (hself.aAct_zero a.1) }

/-- Corollary 4.4 in $\mathbf{Gr}^\bullet$: for every `A ∈ Gr^•` and every ideal
`I` of `A`, `idealAction I` is a derived action in $\mathbf{Gr}^\bullet$. -/
theorem idealAction_isDerived (I : GroupWithActionIdeal A) : (idealAction I).IsDerived :=
  (isDerived_iff_satisfiesDerivedConds (idealAction I)).mpr (idealAction_satisfiesDerivedConds I)

/-- For every ideal `I` of a reduced group with action `A ∈ rGr^•`, `idealAction I` satisfies
`SatisfiesReducedDerivedConds`. -/
theorem idealAction_satisfiesReducedDerivedConds [IsReducedGroupWithAction A]
    (I : GroupWithActionIdeal A) : (idealAction I).SatisfiesReducedDerivedConds := by
  have hself := selfAction_satisfiesReducedDerivedConds A
  refine ⟨idealAction_satisfiesDerivedConds I, ?_⟩
  exact
    { smul_act := fun b a a' ↦ Subtype.ext (hself.reduced.smul_act b a.1 a'.1)
      smul_aAct := fun b a b' ↦ Subtype.ext (hself.reduced.smul_aAct b a.1 b')
      act_smul := fun b b' a ↦ Subtype.ext (hself.reduced.act_smul b b' a.1)
      bAct_act_right := fun b a a' ↦ Subtype.ext (hself.reduced.bAct_act_right b a.1 a'.1)
      aAct_act_right := fun a b b' ↦ Subtype.ext (hself.reduced.aAct_act_right a.1 b b')
      aAct_add_comm := fun a b a' ↦ Subtype.ext (hself.reduced.aAct_add_comm a.1 b a'.1)
      act_aAct_right := fun a a' b ↦ Subtype.ext (hself.reduced.act_aAct_right a.1 a'.1 b)
      act_bAct_right := fun a b a' ↦ Subtype.ext (hself.reduced.act_bAct_right a.1 b a'.1)
      bAct_bAct_right := fun b b' a ↦ Subtype.ext (hself.reduced.bAct_bAct_right b b' a.1)
      bAct_aAct_right := fun b a b' ↦ Subtype.ext (hself.reduced.bAct_aAct_right b a.1 b') }

/-- Corollary 4.4 in $\mathbf{rGr}^\bullet$: for every `A ∈ rGr^•` and every
ideal `I` of `A`, `idealAction I` is a derived action in $\mathbf{rGr}^\bullet$. -/
theorem idealAction_isReducedDerived [IsReducedGroupWithAction A] (I : GroupWithActionIdeal A) :
    (idealAction I).IsReducedDerived :=
  (isReducedDerived_iff_satisfiesReducedDerivedConds (idealAction I)).mpr
    (idealAction_satisfiesReducedDerivedConds I)

end IdealAction

/-! ### 4. Concrete Non-Degenerate Intended-Domain Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-abelian witness in $\mathbf{Gr}^\bullet \setminus \mathbf{rGr}^\bullet$:
on `S₃` equipped with right conjugation (`WithConjSelfAct (Additive (Equiv.Perm (Fin 3)))`),
`selfAction` is a derived action in $\mathbf{Gr}^\bullet$ with nontrivial additive action
`b · a ≠ a`, nontrivial right action `a^b ≠ a`, and nontrivial dual action `b^a ≠ 0`, whereas
`naiveSelfAction` fails both `(2_A)` and `(1_B)`. -/
theorem witness_nonabelian_selfAction_perm_fin3 :
    let G := WithConjSelfAct (Additive (Equiv.Perm (Fin 3)))
    (selfAction G).IsDerived ∧
    ¬ IsReducedGroupWithAction G ∧
    (∃ b a : G, (selfAction G).smul b a ≠ a) ∧
    (∃ a b : G, (selfAction G).aAct a b ≠ a) ∧
    (∃ b a : G, (selfAction G).bAct b a ≠ 0) ∧
    ¬ (∀ x y z : G, (naiveSelfAction G).bAct (x + y) z =
      (naiveSelfAction G).bAct x z +
        (naiveSelfAction G).smul x ((naiveSelfAction G).bAct y z)) ∧
    ¬ (naiveSelfAction G).IsDerived := by
  dsimp only
  set G := WithConjSelfAct (Additive (Equiv.Perm (Fin 3)))
  let σ : G := WithConjSelfAct.ofConj (Additive.ofMul (Equiv.swap (0 : Fin 3) 1))
  let τ : G := WithConjSelfAct.ofConj (Additive.ofMul (Equiv.swap (1 : Fin 3) 2))
  have hnc_add : σ + τ ≠ τ + σ := by
    intro h
    have hperm : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 =
        Equiv.swap 1 2 * Equiv.swap 0 1 := h
    have h0 := Equiv.congr_fun hperm 0
    simp only [Equiv.Perm.mul_apply] at h0
    exact (by decide : Equiv.swap (0 : Fin 3) 1 (Equiv.swap 1 2 0) ≠
      Equiv.swap 1 2 (Equiv.swap 0 1 0)) h0
  have hsmul : (selfAction G).smul σ τ ≠ τ := by
    intro h
    exact hnc_add (eq_add_of_sub_eq h)
  have haAct : (selfAction G).aAct τ σ ≠ τ := by
    intro h
    have hconj : -σ + τ + σ = τ := h
    have hadd : τ + σ = σ + τ := by
      have h1 := congrArg (σ + ·) hconj
      simpa only [← add_assoc, add_neg_cancel, zero_add] using h1
    exact hnc_add hadd.symm
  have hbAct : (selfAction G).bAct τ σ ≠ 0 := by
    intro h
    exact haAct (sub_eq_zero.mp h)
  have hnc_act : σ + act τ (0 : G) ≠ act τ (0 : G) + σ := by
    rw [act_zero]
    exact hnc_add
  have hnt : Nontrivial G := ⟨⟨σ, 0, by
    intro h
    have h0 : Equiv.swap (0 : Fin 3) 1 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      Equiv.congr_fun h 0
    simp at h0⟩⟩
  exact ⟨selfAction_isDerived G,
    not_isReducedGroupWithAction_withConjSelfAct_perm_fin3,
    ⟨σ, τ, hsmul⟩, ⟨τ, σ, haAct⟩, ⟨τ, σ, hbAct⟩,
    naiveSelfAction_not_cond2A_of_noncomm G hnc_act,
    @naiveSelfAction_not_isDerived G _ _ hnt⟩

/-- Concrete non-degenerate reduced witness in $\mathbf{rGr}^\bullet$: on `SignZMod3x2`
($\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$ with sign-inversion action), `selfAction`
is a derived action in $\mathbf{rGr}^\bullet$ with nontrivial right action `a^b ≠ a` and nontrivial
dual action `b^a ≠ 0`, and `idealAction (stabilizer SignZMod3x2)` is a derived action of
`SignZMod3x2` on its proper nonzero stabilizer ideal in $\mathbf{rGr}^\bullet$ with nontrivial
right action `i^b ≠ i`. -/
theorem witness_reduced_selfAction_and_idealAction_signZMod3x2 :
    (selfAction SignZMod3x2).IsReducedDerived ∧
    (idealAction (stabilizer SignZMod3x2)).IsReducedDerived ∧
    (∃ a b : SignZMod3x2, (selfAction SignZMod3x2).aAct a b ≠ a) ∧
    (∃ b a : SignZMod3x2, (selfAction SignZMod3x2).bAct b a ≠ 0) ∧
    (∃ (i : ↥(stabilizer SignZMod3x2)) (b : SignZMod3x2),
      (idealAction (stabilizer SignZMod3x2)).aAct i b ≠ i) := by
  let a : SignZMod3x2 := ⟨1, 0⟩
  let b : SignZMod3x2 := ⟨0, 1⟩
  have hact : act a b ≠ a := by
    intro h
    have h1 : -(1 : ZMod 3) = 1 := congrArg SignZMod3x2.fst h
    exact (by decide : -(1 : ZMod 3) ≠ 1) h1
  have ha_stab : a ∈ stabilizer SignZMod3x2 :=
    SignZMod3x2.mem_stabilizer_iff.mpr rfl
  refine ⟨selfAction_isReducedDerived SignZMod3x2,
    idealAction_isReducedDerived (stabilizer SignZMod3x2),
    ⟨a, b, hact⟩, ⟨a, b, sub_ne_zero.mpr hact⟩,
    ⟨⟨a, ha_stab⟩, b, fun h ↦ hact (congrArg Subtype.val h)⟩⟩

end NonVacuityWitnesses

end ActionTriple

end Papers.arxiv_2111_13542
