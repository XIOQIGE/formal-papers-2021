module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi, Cosimo Perini Brogi, "A formal proof of modal completeness for provability logic",
arXiv:2102.05945, https://arxiv.org/abs/2102.05945. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2102_05945.HilbertCalculus
public import Mathlib.Logic.Relation
import Mathlib.Data.List.Nodup

/-!
# Maximal Consistent Lists for Provability Logic $\mathbb{GL}$

This module formalizes the first part of Sections 3.1–3.2 (`compl`, `sec:max`) of Marco Maggesi and
Cosimo Perini Brogi, *A formal proof of modal completeness for provability logic*
(`arXiv:2102.05945`, `glpaper.tex`): finite list conjunctions,
subformulas, $\mathbb{GL}$-consistent lists, and maximal consistent lists.

## Main declarations

- `Papers.arxiv_2102_05945.conjList`: finite conjunction of a list of formulas (`CONJLIST`),
  with `Papers.arxiv_2102_05945.conjList_map_box`
  ($\mathbb{GL} \vdash \Box \bigwedge X \leftrightarrow \bigwedge \Box X$).
- `Papers.arxiv_2102_05945.Subformula`: reflexive transitive closure of immediate subformula
  relation (`SUBFORMULA`), together with a finite enumeration
  `Papers.arxiv_2102_05945.subformulaList` and closure lemmas.
- `Papers.arxiv_2102_05945.IsConsistent`: consistency of a list of formulas (`CONSISTENT`), with
  `Papers.arxiv_2102_05945.consistent_lemma`, `Papers.arxiv_2102_05945.consistent_nc`,
  `Papers.arxiv_2102_05945.false_imp_not_consistent`, and
  `Papers.arxiv_2102_05945.consistent_em`.
- `Papers.arxiv_2102_05945.IsMaximalConsistent`: maximal consistent repetition-free lists with
  respect to a formula `p` (`MAXIMAL_CONSISTENT`), with
  `Papers.arxiv_2102_05945.maximalConsistent_lemma`,
  `Papers.arxiv_2102_05945.maximalConsistent_mem_not`, and
  `Papers.arxiv_2102_05945.maximalConsistent_mem_cases`.

## Source correspondence

From `glpaper.tex` (Section 3.1–3.2, ``,
``):
- `Papers.arxiv_2102_05945.conjList` (`CONJLIST`),
  `Papers.arxiv_2102_05945.conjList_map_box` (`CONJLIST_MAP_BOX`).
- `Papers.arxiv_2102_05945.IsConsistent` (`CONSISTENT`),
  `Papers.arxiv_2102_05945.consistent_lemma` (`CONSISTENT_LEMMA`),
  `Papers.arxiv_2102_05945.consistent_nc` (`CONSISTENT_NC`),
  `Papers.arxiv_2102_05945.false_imp_not_consistent` (`FALSE_IMP_NOT_CONSISTENT`),
  `Papers.arxiv_2102_05945.consistent_em` (`CONSISTENT_EM`).
- `Papers.arxiv_2102_05945.Subformula` (`SUBFORMULA`),
  `Papers.arxiv_2102_05945.IsMaximalConsistent` (`MAXIMAL_CONSISTENT`),
  `Papers.arxiv_2102_05945.maximalConsistent_lemma` (`MAXIMAL_CONSISTENT_LEMMA`),
  `Papers.arxiv_2102_05945.maximalConsistent_mem_not` (`MAXIMAL_CONSISTENT_MEM_NOT`),
  `Papers.arxiv_2102_05945.maximalConsistent_mem_cases` (`MAXIMAL_CONSISTENT_MEM_CASES`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05945

/-! ### Finite conjunction of lists (`CONJLIST`) -/

/-- Finite conjunction of a list of formulas (`CONJLIST`): `[] ↦ ⊤`, `[p] ↦ p`,
`p :: X ↦ p ∧ conjList X` when `X ≠ []`. -/
def conjList : List Form → Form
  | [] => .top
  | [p] => p
  | p :: q :: l => .and p (conjList (q :: l))

/-- Definitional expansion of `Papers.arxiv_2102_05945.conjList`. -/
lemma conjList_def (l : List Form) :
    conjList l = match l with
      | [] => .top
      | p :: X => if X = [] then p else .and p (conjList X) := by
  cases l with
  | nil => rfl
  | cons p X => cases X <;> rfl

/-- `conjList [] = .top`. -/
@[simp, grind =]
theorem conjList_nil : conjList [] = .top := rfl

/-- `conjList [p] = p`. -/
@[simp, grind =]
theorem conjList_singleton (p : Form) : conjList [p] = p := rfl

/-- `conjList (p :: q :: l) = .and p (conjList (q :: l))`. -/
@[simp, grind =]
theorem conjList_cons_cons (p q : Form) (l : List Form) :
    conjList (p :: q :: l) = .and p (conjList (q :: l)) := rfl

/-- `conjList (p :: l)` is $\mathbb{GL}$-equivalent to `p ∧ conjList l`. -/
theorem gl_conjList_cons_iff (p : Form) (l : List Form) :
    GLProves (.iff (conjList (p :: l)) (.and p (conjList l))) := by
  cases l with
  | nil =>
    exact gl_imp_iff (gl_and_intro (gl_imp_refl p) (gl_add_assum p gl_truth))
      (gl_and_left_th p .top)
  | cons q tl => exact gl_iff_refl _

/-- Head projection: $\mathbb{GL} \vdash \bigwedge (p :: l) \to p$. -/
theorem gl_conjList_cons_head (p : Form) (l : List Form) :
    GLProves (.imp (conjList (p :: l)) p) :=
  gl_imp_trans (gl_iff_imp1 (gl_conjList_cons_iff p l)) (gl_and_left_th p (conjList l))

/-- Tail projection: $\mathbb{GL} \vdash \bigwedge (p :: l) \to \bigwedge l$. -/
theorem gl_conjList_cons_tail (p : Form) (l : List Form) :
    GLProves (.imp (conjList (p :: l)) (conjList l)) :=
  gl_imp_trans (gl_iff_imp1 (gl_conjList_cons_iff p l)) (gl_and_right_th p (conjList l))

/-- Membership projection: if `q ∈ l`, then $\mathbb{GL} \vdash \bigwedge l \to q$. -/
theorem gl_conjList_mem {l : List Form} {q : Form} (hq : q ∈ l) :
    GLProves (.imp (conjList l) q) := by
  induction l with
  | nil => cases hq
  | cons p tl ih =>
    rw [List.mem_cons] at hq
    rcases hq with rfl | htl
    · exact gl_conjList_cons_head q tl
    · exact gl_imp_trans (gl_conjList_cons_tail p tl) (ih htl)

/-- List conjunction introduction: if $\mathbb{GL} \vdash r \to q$ for every `q ∈ l`, then
$\mathbb{GL} \vdash r \to \bigwedge l$. -/
theorem gl_imp_conjList {r : Form} {l : List Form} (h : ∀ q ∈ l, GLProves (.imp r q)) :
    GLProves (.imp r (conjList l)) := by
  induction l with
  | nil => exact gl_add_assum r gl_truth
  | cons p tl ih =>
    have hp : GLProves (.imp r p) := h p (by simp)
    have htl : GLProves (.imp r (conjList tl)) := ih fun q hq ↦ h q (by simp [hq])
    exact gl_imp_trans (gl_and_intro hp htl) (gl_iff_imp2 (gl_conjList_cons_iff p tl))

/-- Monotonicity of `conjList` under list inclusion: if every element of `A` lies in `B`, then
$\mathbb{GL} \vdash \bigwedge B \to \bigwedge A$. -/
theorem gl_conjList_mono {A B : List Form} (h : ∀ q ∈ A, q ∈ B) :
    GLProves (.imp (conjList B) (conjList A)) :=
  gl_imp_conjList fun q hq ↦ gl_conjList_mem (h q hq)

/-- Append equivalence: $\mathbb{GL} \vdash \bigwedge (l_1 ++ l_2) \leftrightarrow
\bigwedge l_1 \land \bigwedge l_2$. -/
theorem gl_conjList_append_iff (l₁ l₂ : List Form) :
    GLProves (.iff (conjList (l₁ ++ l₂)) (.and (conjList l₁) (conjList l₂))) := by
  have h1 : GLProves (.imp (conjList (l₁ ++ l₂)) (.and (conjList l₁) (conjList l₂))) :=
    gl_and_intro (gl_conjList_mono fun q hq ↦ List.mem_append_left l₂ hq)
      (gl_conjList_mono fun q hq ↦ List.mem_append_right l₁ hq)
  have h2 : GLProves (.imp (.and (conjList l₁) (conjList l₂)) (conjList (l₁ ++ l₂))) :=
    gl_imp_conjList fun q hq ↦ by
      rw [List.mem_append] at hq
      rcases hq with hq₁ | hq₂
      · exact gl_imp_trans (gl_and_left_th _ _) (gl_conjList_mem hq₁)
      · exact gl_imp_trans (gl_and_right_th _ _) (gl_conjList_mem hq₂)
  exact gl_imp_iff h1 h2

/-- Modal distribution over finite conjunctions (`CONJLIST_MAP_BOX`):
$\mathbb{GL} \vdash \Box \bigwedge X \leftrightarrow \bigwedge (\mathrm{map}\;\Box\;X)$. -/
theorem conjList_map_box (X : List Form) :
    GLProves (.iff (.box (conjList X)) (conjList (X.map .box))) := by
  induction X with
  | nil =>
    exact gl_imp_iff (gl_add_assum (.box .top) gl_truth) (gl_add_assum .top gl_box_truth)
  | cons p tl ih =>
    have h1 : GLProves (.iff (.box (conjList (p :: tl))) (.box (.and p (conjList tl)))) :=
      gl_iff_box (gl_conjList_cons_iff p tl)
    have h2 : GLProves (.iff (.box (.and p (conjList tl))) (.and (.box p) (.box (conjList tl)))) :=
      gl_box_and_iff p (conjList tl)
    have h3 : GLProves (.iff (.and (.box p) (.box (conjList tl)))
        (.and (.box p) (conjList (tl.map .box)))) :=
      gl_iff_and (gl_iff_refl (.box p)) ih
    have h4 : GLProves (.iff (.and (.box p) (conjList (tl.map .box)))
        (conjList (.box p :: tl.map .box))) :=
      gl_iff_symm (gl_conjList_cons_iff (.box p) (tl.map .box))
    exact gl_iff_trans h1 (gl_iff_trans h2 (gl_iff_trans h3 h4))

/-! ### Subformula relation and finite subformula enumeration -/

/-- Immediate subformula relation: `ImmediateSubform q p` holds when `q` is a direct argument
of the outermost connective of `p`. -/
inductive ImmediateSubform : Form → Form → Prop
  /-- Immediate subformula of negation. -/
  | not (p : Form) : ImmediateSubform p (.not p)
  /-- Left immediate subformula of conjunction. -/
  | andLeft (p q : Form) : ImmediateSubform p (.and p q)
  /-- Right immediate subformula of conjunction. -/
  | andRight (p q : Form) : ImmediateSubform q (.and p q)
  /-- Left immediate subformula of disjunction. -/
  | orLeft (p q : Form) : ImmediateSubform p (.or p q)
  /-- Right immediate subformula of disjunction. -/
  | orRight (p q : Form) : ImmediateSubform q (.or p q)
  /-- Antecedent of implication. -/
  | impLeft (p q : Form) : ImmediateSubform p (.imp p q)
  /-- Consequent of implication. -/
  | impRight (p q : Form) : ImmediateSubform q (.imp p q)
  /-- Left immediate subformula of biconditional. -/
  | iffLeft (p q : Form) : ImmediateSubform p (.iff p q)
  /-- Right immediate subformula of biconditional. -/
  | iffRight (p q : Form) : ImmediateSubform q (.iff p q)
  /-- Immediate subformula of necessity. -/
  | box (p : Form) : ImmediateSubform p (.box p)

/-- Subformula relation `Subformula q p` (`q SUBFORMULA p`), defined as the reflexive transitive
closure of `ImmediateSubform`. -/
def Subformula (q p : Form) : Prop :=
  Relation.ReflTransGen ImmediateSubform q p

/-- Definitional expansion of `Papers.arxiv_2102_05945.Subformula`. -/
lemma subformula_def (q p : Form) :
    Subformula q p = Relation.ReflTransGen ImmediateSubform q p := rfl

/-- Reflexivity of `Subformula`. -/
theorem subformula_refl (p : Form) : Subformula p p :=
  Relation.ReflTransGen.refl

/-- Transitivity of `Subformula`. -/
theorem subformula_trans {p q r : Form} (h1 : Subformula p q) (h2 : Subformula q r) :
    Subformula p r :=
  Relation.ReflTransGen.trans h1 h2

/-- Every immediate subformula is a subformula. -/
theorem subformula_of_immediate {q p : Form} (h : ImmediateSubform q p) : Subformula q p :=
  Relation.ReflTransGen.single h

/-- Explicit recursive enumeration of all subformulas of a formula `p`. -/
def subformulaList : Form → List Form
  | .bot => [.bot]
  | .top => [.top]
  | .atom s => [.atom s]
  | .not p => .not p :: subformulaList p
  | .and p q => .and p q :: (subformulaList p ++ subformulaList q)
  | .or p q => .or p q :: (subformulaList p ++ subformulaList q)
  | .imp p q => .imp p q :: (subformulaList p ++ subformulaList q)
  | .iff p q => .iff p q :: (subformulaList p ++ subformulaList q)
  | .box p => .box p :: subformulaList p

/-- Definitional expansion of `Papers.arxiv_2102_05945.subformulaList`. -/
lemma subformulaList_def (p : Form) :
    subformulaList p = match p with
      | .bot => [.bot]
      | .top => [.top]
      | .atom s => [.atom s]
      | .not q => .not q :: subformulaList q
      | .and q r => .and q r :: (subformulaList q ++ subformulaList r)
      | .or q r => .or q r :: (subformulaList q ++ subformulaList r)
      | .imp q r => .imp q r :: (subformulaList q ++ subformulaList r)
      | .iff q r => .iff q r :: (subformulaList q ++ subformulaList r)
      | .box q => .box q :: subformulaList q := by
  cases p <;> rfl

/-- Every formula belongs to its own `subformulaList`. -/
theorem self_mem_subformulaList (p : Form) : p ∈ subformulaList p := by
  cases p <;> simp [subformulaList]

private lemma mem_subformulaList_of_immediate {q p : Form} (h : ImmediateSubform q p) :
    ∀ r ∈ subformulaList q, r ∈ subformulaList p := by
  cases h <;> intro r hr <;> simp [subformulaList, hr]

/-- Membership in `subformulaList p` characterizes `Subformula q p`. -/
@[simp, grind =]
theorem mem_subformulaList_iff {q p : Form} : q ∈ subformulaList p ↔ Subformula q p := by
  constructor
  · intro hmem
    induction p with
    | bot =>
      simp only [subformulaList, List.mem_singleton] at hmem; subst hmem; exact subformula_refl _
    | top =>
      simp only [subformulaList, List.mem_singleton] at hmem; subst hmem; exact subformula_refl _
    | atom s =>
      simp only [subformulaList, List.mem_singleton] at hmem; subst hmem; exact subformula_refl _
    | not r ihr =>
      simp only [subformulaList, List.mem_cons] at hmem
      rcases hmem with rfl | h
      · exact subformula_refl _
      · exact subformula_trans (ihr h) (subformula_of_immediate (.not r))
    | and r s ihr ihs =>
      simp only [subformulaList, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | h | h
      · exact subformula_refl _
      · exact subformula_trans (ihr h) (subformula_of_immediate (.andLeft r s))
      · exact subformula_trans (ihs h) (subformula_of_immediate (.andRight r s))
    | or r s ihr ihs =>
      simp only [subformulaList, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | h | h
      · exact subformula_refl _
      · exact subformula_trans (ihr h) (subformula_of_immediate (.orLeft r s))
      · exact subformula_trans (ihs h) (subformula_of_immediate (.orRight r s))
    | imp r s ihr ihs =>
      simp only [subformulaList, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | h | h
      · exact subformula_refl _
      · exact subformula_trans (ihr h) (subformula_of_immediate (.impLeft r s))
      · exact subformula_trans (ihs h) (subformula_of_immediate (.impRight r s))
    | iff r s ihr ihs =>
      simp only [subformulaList, List.mem_cons, List.mem_append] at hmem
      rcases hmem with rfl | h | h
      · exact subformula_refl _
      · exact subformula_trans (ihr h) (subformula_of_immediate (.iffLeft r s))
      · exact subformula_trans (ihs h) (subformula_of_immediate (.iffRight r s))
    | box r ihr =>
      simp only [subformulaList, List.mem_cons] at hmem
      rcases hmem with rfl | h
      · exact subformula_refl _
      · exact subformula_trans (ihr h) (subformula_of_immediate (.box r))
  · intro hsub
    induction hsub with
    | refl => exact self_mem_subformulaList q
    | tail _ hstep ih => exact mem_subformulaList_of_immediate hstep q ih

/-- `SubformOrNeg p q` holds when `q` is either a subformula of `p` or the negation of a
subformula of `p`. -/
def SubformOrNeg (p : Form) (q : Form) : Prop :=
  Subformula q p ∨ ∃ q' : Form, q = .not q' ∧ Subformula q' p

/-- Definitional expansion of `Papers.arxiv_2102_05945.SubformOrNeg`. -/
lemma subformOrNeg_def (p q : Form) :
    SubformOrNeg p q = (Subformula q p ∨ ∃ q' : Form, q = .not q' ∧ Subformula q' p) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.SubformOrNeg`. -/
@[simp, grind =]
theorem subformOrNeg_iff {p q : Form} :
    SubformOrNeg p q ↔ Subformula q p ∨ ∃ q' : Form, q = .not q' ∧ Subformula q' p := Iff.rfl

/-- Explicit finite list enumerating all elements satisfying `SubformOrNeg p`. -/
def signedSubformulaList (p : Form) : List Form :=
  (subformulaList p ++ (subformulaList p).map Form.not).dedup

/-- Membership in `signedSubformulaList p` characterizes `SubformOrNeg p`. -/
@[simp, grind =]
theorem mem_signedSubformulaList_iff {p q : Form} :
    q ∈ signedSubformulaList p ↔ SubformOrNeg p q := by
  simp only [signedSubformulaList, List.mem_dedup, List.mem_append, List.mem_map,
    mem_subformulaList_iff, subformOrNeg_iff]
  constructor
  · rintro (h | ⟨q', hq', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q', rfl, hq'⟩
  · rintro (h | ⟨q', rfl, hq'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q', hq', rfl⟩

/-! ### Consistency of lists of formulas (`CONSISTENT`) -/

/-- A list of formulas `l` is *$\mathbb{GL}$-consistent* (`CONSISTENT`) if
$\mathbb{GL} \not\vdash \neg \bigwedge l$. -/
def IsConsistent (l : List Form) : Prop :=
  ¬ GLProves (.not (conjList l))

/-- Definitional expansion of `Papers.arxiv_2102_05945.IsConsistent`. -/
lemma isConsistent_def (l : List Form) :
    IsConsistent l = ¬ GLProves (.not (conjList l)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.IsConsistent`. -/
@[simp, grind =]
theorem isConsistent_iff {l : List Form} :
    IsConsistent l ↔ ¬ GLProves (.not (conjList l)) := Iff.rfl

/-- A list is inconsistent iff $\mathbb{GL} \vdash \bigwedge l \to \bot$. -/
theorem not_isConsistent_iff_imp_bot (l : List Form) :
    ¬ IsConsistent l ↔ GLProves (.imp (conjList l) .bot) := by
  simp only [isConsistent_iff, Classical.not_not]
  exact ⟨fun h ↦ .mp (gl_not_elim (conjList l)) h, fun h ↦ .mp (gl_not_intro (conjList l)) h⟩

/-- Monotonicity of consistency under list inclusion: if every element of `A` lies in `B` and `B`
is consistent, then `A` is consistent. -/
theorem isConsistent_mono {A B : List Form} (hSub : ∀ q ∈ A, q ∈ B) (hB : IsConsistent B) :
    IsConsistent A := by
  intro hA
  exact hB (.mp (gl_contra (gl_conjList_mono hSub)) hA)

/-- Consistency criterion (`CONSISTENT_LEMMA`): if `l` is consistent and $\mathbb{GL} \vdash
\bigwedge l \to \neg p$, then `p ∉ l`. -/
theorem consistent_lemma {l : List Form} {p : Form} (hCons : IsConsistent l)
    (hImp : GLProves (.imp (conjList l) (.not p))) : p ∉ l := by
  intro hp
  have hBot : GLProves (.imp (conjList l) .bot) :=
    gl_imp_mp (gl_imp_trans hImp (gl_not_elim p)) (gl_conjList_mem hp)
  exact (not_isConsistent_iff_imp_bot l).mpr hBot hCons

/-- Non-contradiction for consistent lists (`CONSISTENT_NC`): a consistent list cannot contain
both `p` and `¬p`. -/
theorem consistent_nc {l : List Form} {p : Form} (hCons : IsConsistent l)
    (hp : p ∈ l) (hnp : .not p ∈ l) : False :=
  consistent_lemma hCons (gl_conjList_mem hnp) hp

/-- No consistent list contains $\bot$ (`FALSE_IMP_NOT_CONSISTENT`). -/
theorem false_imp_not_consistent {l : List Form} (hBot : .bot ∈ l) : ¬ IsConsistent l :=
  (not_isConsistent_iff_imp_bot l).mpr (gl_conjList_mem hBot)

/-- Excluded middle for extending consistent lists (`CONSISTENT_EM`): for any consistent list `X`
and formula `p`, either `p :: X` is consistent or `¬p :: X` is consistent. -/
theorem consistent_em {X : List Form} (hCons : IsConsistent X) (p : Form) :
    IsConsistent (p :: X) ∨ IsConsistent (.not p :: X) := by
  by_contra hBoth
  push Not at hBoth
  obtain ⟨h1, h2⟩ := hBoth
  rw [not_isConsistent_iff_imp_bot] at h1 h2
  have h1' : GLProves (.imp (.and p (conjList X)) .bot) :=
    gl_imp_trans (gl_iff_imp2 (gl_conjList_cons_iff p X)) h1
  have h2' : GLProves (.imp (.and (.not p) (conjList X)) .bot) :=
    gl_imp_trans (gl_iff_imp2 (gl_conjList_cons_iff (.not p) X)) h2
  have hp : GLProves (.imp p (.imp (conjList X) .bot)) := gl_and_curry h1'
  have hnp : GLProves (.imp (.not p) (.imp (conjList X) .bot)) := gl_and_curry h2'
  exact (not_isConsistent_iff_imp_bot X).mpr (gl_by_cases hp hnp) hCons

/-- Equivalent append form of `CONSISTENT_EM`: either `X ++ [p]` or `X ++ [¬p]` is consistent. -/
theorem consistent_em_append {X : List Form} (hCons : IsConsistent X) (p : Form) :
    IsConsistent (X ++ [p]) ∨ IsConsistent (X ++ [.not p]) := by
  rcases consistent_em hCons p with h1 | h2
  · exact Or.inl (isConsistent_mono (fun q hq ↦ by simp at hq ⊢; tauto) h1)
  · exact Or.inr (isConsistent_mono (fun q hq ↦ by simp at hq ⊢; tauto) h2)

/-- A singleton `[p]` is consistent iff $\mathbb{GL} \not\vdash \neg p$. -/
theorem isConsistent_singleton_iff (p : Form) :
    IsConsistent [p] ↔ ¬ GLProves (.not p) := Iff.rfl

/-- If $\mathbb{GL} \not\vdash p$, then `[¬p]` is consistent. -/
theorem isConsistent_singleton_not {p : Form} (hp : ¬ GLProves p) :
    IsConsistent [.not p] := by
  intro hNotNot
  exact hp (.mp (gl_not_not_elim p) hNotNot)

/-! ### Maximal consistent lists (`MAXIMAL_CONSISTENT`) -/

/-- A list `X` is *maximal consistent with respect to `p`* (`MAXIMAL_CONSISTENT`) if `X` is
consistent, has no duplicate entries (`X.Nodup`), and contains `q` or `¬q` for every subformula
`q` of `p`. -/
def IsMaximalConsistent (p : Form) (X : List Form) : Prop :=
  IsConsistent X ∧ X.Nodup ∧ ∀ q : Form, Subformula q p → q ∈ X ∨ .not q ∈ X

/-- Definitional expansion of `Papers.arxiv_2102_05945.IsMaximalConsistent`. -/
lemma isMaximalConsistent_def (p : Form) (X : List Form) :
    IsMaximalConsistent p X =
      (IsConsistent X ∧ X.Nodup ∧ ∀ q : Form, Subformula q p → q ∈ X ∨ .not q ∈ X) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.IsMaximalConsistent`. -/
@[simp, grind =]
theorem isMaximalConsistent_iff {p : Form} {X : List Form} :
    IsMaximalConsistent p X ↔
      IsConsistent X ∧ X.Nodup ∧ ∀ q : Form, Subformula q p → q ∈ X ∨ .not q ∈ X := Iff.rfl

/-- Deductive closure of maximal consistent lists (`MAXIMAL_CONSISTENT_LEMMA`): if `X` is maximal
consistent for `p`, every element of `A` lies in `X`, `b` is a subformula of `p`, and
$\mathbb{GL} \vdash \bigwedge A \to b$, then `b ∈ X`. -/
theorem maximalConsistent_lemma {p : Form} {X A : List Form} {b : Form}
    (hMax : IsMaximalConsistent p X) (hSub : ∀ q ∈ A, q ∈ X) (hb : Subformula b p)
    (hProv : GLProves (.imp (conjList A) b)) : b ∈ X := by
  rcases hMax.2.2 b hb with hbX | hnbX
  · exact hbX
  · exfalso
    have hXb : GLProves (.imp (conjList X) b) := gl_imp_trans (gl_conjList_mono hSub) hProv
    have hXnb : GLProves (.imp (conjList X) (.not b)) := gl_conjList_mem hnbX
    have hBot : GLProves (.imp (conjList X) .bot) :=
      gl_imp_mp (gl_imp_trans hXnb (gl_not_elim b)) hXb
    exact (not_isConsistent_iff_imp_bot X).mpr hBot hMax.1

/-- Negation membership characterization in a maximal consistent list
(`MAXIMAL_CONSISTENT_MEM_NOT`): for any subformula `q` of `p`, `¬q ∈ X ↔ q ∉ X`. -/
theorem maximalConsistent_mem_not {p : Form} {X : List Form} {q : Form}
    (hMax : IsMaximalConsistent p X) (hq : Subformula q p) :
    .not q ∈ X ↔ q ∉ X := by
  constructor
  · intro hnq hqX
    exact consistent_nc hMax.1 hqX hnq
  · intro hqNot
    rcases hMax.2.2 q hq with hqX | hnqX
    · exact False.elim (hqNot hqX)
    · exact hnqX

/-- Bivalent truth-table behavior of classical connectives inside a maximal consistent list
(`MAXIMAL_CONSISTENT_MEM_CASES`). -/
theorem maximalConsistent_mem_cases {p : Form} {X : List Form} (hMax : IsMaximalConsistent p X) :
    (.bot ∉ X) ∧
      (Subformula .top p → .top ∈ X) ∧
      (∀ q : Form, Subformula (.not q) p → (.not q ∈ X ↔ q ∉ X)) ∧
      (∀ q r : Form, Subformula (.and q r) p → (.and q r ∈ X ↔ q ∈ X ∧ r ∈ X)) ∧
      (∀ q r : Form, Subformula (.or q r) p → (.or q r ∈ X ↔ q ∈ X ∨ r ∈ X)) ∧
      (∀ q r : Form, Subformula (.imp q r) p → (.imp q r ∈ X ↔ (q ∈ X → r ∈ X))) ∧
      (∀ q r : Form, Subformula (.iff q r) p → (.iff q r ∈ X ↔ (q ∈ X ↔ r ∈ X))) := by
  refine ⟨fun hBot ↦ false_imp_not_consistent hBot hMax.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hTop
    exact maximalConsistent_lemma hMax (A := []) (fun _ h ↦ by cases h) hTop
      (gl_add_assum .top gl_truth)
  · intro q hnq
    exact maximalConsistent_mem_not hMax (subformula_trans (subformula_of_immediate (.not q)) hnq)
  · intro q r hand
    have hqSub : Subformula q p := subformula_trans (subformula_of_immediate (.andLeft q r)) hand
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.andRight q r)) hand
    constructor
    · intro hmem
      exact ⟨maximalConsistent_lemma hMax (A := [.and q r]) (by simp [hmem]) hqSub
          (gl_and_left_th q r),
        maximalConsistent_lemma hMax (A := [.and q r]) (by simp [hmem]) hrSub
          (gl_and_right_th q r)⟩
    · rintro ⟨hqX, hrX⟩
      exact maximalConsistent_lemma hMax (A := [q, r]) (by simp [hqX, hrX]) hand
        (gl_imp_refl (.and q r))
  · intro q r hor
    have hqSub : Subformula q p := subformula_trans (subformula_of_immediate (.orLeft q r)) hor
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.orRight q r)) hor
    constructor
    · intro hmem
      by_contra hNeither
      push Not at hNeither
      obtain ⟨hqNot, hrNot⟩ := hNeither
      have hnqX : .not q ∈ X := (maximalConsistent_mem_not hMax hqSub).mpr hqNot
      have hnrX : .not r ∈ X := (maximalConsistent_mem_not hMax hrSub).mpr hrNot
      have hProv : GLProves (.imp (conjList [.or q r, .not q, .not r]) .bot) := by
        have hLeft : GLProves (.imp (.or q r) (.imp (.and (.not q) (.not r)) .bot)) :=
          gl_imp_trans (gl_iff_imp1 (.ax (.orDef q r))) (gl_not_elim (.and (.not q) (.not r)))
        exact gl_and_uncurry hLeft
      exact (not_isConsistent_iff_imp_bot X).mpr
        (gl_imp_trans (gl_conjList_mono (A := [.or q r, .not q, .not r]) (by
          simp [hmem, hnqX, hnrX])) hProv) hMax.1
    · rintro (hqX | hrX)
      · exact maximalConsistent_lemma hMax (A := [q]) (by simp [hqX]) hor (gl_or_left_th q r)
      · exact maximalConsistent_lemma hMax (A := [r]) (by simp [hrX]) hor (gl_or_right_th q r)
  · intro q r himp
    have hqSub : Subformula q p := subformula_trans (subformula_of_immediate (.impLeft q r)) himp
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.impRight q r)) himp
    constructor
    · intro hmem hqX
      exact maximalConsistent_lemma hMax (A := [.imp q r, q]) (by simp [hmem, hqX]) hrSub
        (gl_modusponens_th q r)
    · intro hqr
      by_cases hqX : q ∈ X
      · exact maximalConsistent_lemma hMax (A := [r]) (by simp [hqr hqX]) himp (.ax (.addimp r q))
      · have hnqX : .not q ∈ X := (maximalConsistent_mem_not hMax hqSub).mpr hqX
        exact maximalConsistent_lemma hMax (A := [.not q]) (by simp [hnqX]) himp
          (gl_imp_of_not q r)
  · intro q r hiff
    have hqSub : Subformula q p := subformula_trans (subformula_of_immediate (.iffLeft q r)) hiff
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.iffRight q r)) hiff
    constructor
    · intro hmem
      constructor
      · intro hqX
        exact maximalConsistent_lemma hMax (A := [.iff q r, q]) (by simp [hmem, hqX]) hrSub
          (gl_and_uncurry (.ax (.iffimp1 q r)))
      · intro hrX
        exact maximalConsistent_lemma hMax (A := [.iff q r, r]) (by simp [hmem, hrX]) hqSub
          (gl_and_uncurry (.ax (.iffimp2 q r)))
    · intro hqr
      by_cases hqX : q ∈ X
      · have hrX : r ∈ X := hqr.mp hqX
        have hProv : GLProves (.imp (.and q r) (.iff q r)) :=
          gl_imp_mp (gl_imp_trans (gl_imp_trans (gl_and_right_th q r) (.ax (.addimp r q)))
            (.ax (.impiff q r))) (gl_imp_trans (gl_and_left_th q r) (.ax (.addimp q r)))
        exact maximalConsistent_lemma hMax (A := [q, r]) (by simp [hqX, hrX]) hiff hProv
      · have hnqX : .not q ∈ X := (maximalConsistent_mem_not hMax hqSub).mpr hqX
        have hnrX : .not r ∈ X :=
          (maximalConsistent_mem_not hMax hrSub).mpr (fun hr ↦ hqX (hqr.mpr hr))
        have hProv : GLProves (.imp (.and (.not q) (.not r)) (.iff q r)) :=
          gl_imp_mp (gl_imp_trans (gl_imp_trans (gl_and_left_th (.not q) (.not r))
            (gl_imp_of_not q r)) (.ax (.impiff q r)))
            (gl_imp_trans (gl_and_right_th (.not q) (.not r)) (gl_imp_of_not r q))
        exact maximalConsistent_lemma hMax (A := [.not q, .not r]) (by simp [hnqX, hnrX]) hiff hProv

end Papers.arxiv_2102_05945
