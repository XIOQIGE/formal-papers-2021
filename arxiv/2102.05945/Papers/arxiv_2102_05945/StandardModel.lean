module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi, Cosimo Perini Brogi, "A formal proof of modal completeness for provability logic",
arXiv:2102.05945, https://arxiv.org/abs/2102.05945. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2102_05945.MaximalConsistent
import Mathlib.Data.List.Nodup

/-!
# Standard Frame, Standard Model, and Lindenbaum Extension for $\mathbb{GL}$

This module formalizes the second part of Sections 3.1–3.2 (`compl`, `sec:max`) of Marco Maggesi
and Cosimo Perini Brogi, *A formal proof of modal completeness for provability logic*
(`arXiv:2102.05945`, `glpaper.tex`): the canonical standard frame
and standard model definitions, Lindenbaum-style maximal consistent extension, finiteness and
irreflexive transitivity of the canonical frame, and the box-witness accessibility lemma.

## Main declarations

- `Papers.arxiv_2102_05945.standardWorldSet`: canonical world set of maximal consistent lists of
  subformulas or negated subformulas of `p`.
- `Papers.arxiv_2102_05945.IsStandardFrame`, `Papers.arxiv_2102_05945.IsStandardModel`,
  `Papers.arxiv_2102_05945.standardRel`: standard frame, standard model, and canonical
  irreflexive transitive accessibility relation (`GL_STANDARD_FRAME`, `GL_STANDARD_MODEL`,
  `GL_STANDARD_REL`).
- `Papers.arxiv_2102_05945.extend_maximalConsistent`: Lindenbaum-style extension of a consistent
  list of subformulas/negated subformulas to a maximal consistent list
  (`EXTEND_MAXIMAL_CONSISTENT`).
- `Papers.arxiv_2102_05945.nonempty_maximalConsistent`: existence of a maximal consistent list
  containing $\neg p$ whenever $\mathbb{GL} \not\vdash p$ (`NONEMPTY_MAXIMAL_CONSISTENT`).
- `Papers.arxiv_2102_05945.itf_maximalConsistent`: the standard frame belongs to `IsITF`
  (`ITF_MAXIMAL_CONSISTENT`).
- `Papers.arxiv_2102_05945.accessibility_lemma`: box-witness accessibility lemma for
  `standardRel` (`ACCESSIBILITY_LEMMA`).
- `Papers.arxiv_2102_05945.isStandardFrame_standardRel`: verification that the canonical frame
  is a standard frame whenever $\mathbb{GL} \not\vdash p$.

## Source correspondence

From `glpaper.tex` (Section 3.1–3.2, ``,
``):
- `Papers.arxiv_2102_05945.IsStandardFrame` (`GL_STANDARD_FRAME`),
  `Papers.arxiv_2102_05945.IsStandardModel` (`GL_STANDARD_MODEL`),
  `Papers.arxiv_2102_05945.extend_maximalConsistent` (`EXTEND_MAXIMAL_CONSISTENT`),
  `Papers.arxiv_2102_05945.nonempty_maximalConsistent` (`NONEMPTY_MAXIMAL_CONSISTENT`),
  `Papers.arxiv_2102_05945.standardRel` (`GL_STANDARD_REL`),
  `Papers.arxiv_2102_05945.itf_maximalConsistent` (`ITF_MAXIMAL_CONSISTENT`),
  `Papers.arxiv_2102_05945.accessibility_lemma` (`ACCESSIBILITY_LEMMA`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05945

/-! ### Standard frame, standard model, and maximal extension -/

/-- The canonical world domain of maximal consistent lists of subformulas (or negated subformulas)
of `p`. -/
def standardWorldSet (p : Form) : Set (List Form) :=
  {w : List Form | IsMaximalConsistent p w ∧ ∀ q ∈ w, SubformOrNeg p q}

/-- Definitional expansion of `Papers.arxiv_2102_05945.standardWorldSet`. -/
lemma standardWorldSet_def (p : Form) :
    standardWorldSet p = {w : List Form | IsMaximalConsistent p w ∧ ∀ q ∈ w, SubformOrNeg p q} :=
  rfl

/-- Unfolding characterization of membership in `Papers.arxiv_2102_05945.standardWorldSet`. -/
@[simp, grind =]
theorem mem_standardWorldSet_iff {p : Form} {w : List Form} :
    w ∈ standardWorldSet p ↔ IsMaximalConsistent p w ∧ ∀ q ∈ w, SubformOrNeg p q := Iff.rfl

/-- A frame `(W, R)` on `List Form` is a *standard frame* for `p` (`GL_STANDARD_FRAME`) if `W` is
`standardWorldSet p`, `(W, R)` is a finite irreflexive transitive frame (`IsITF`), and for every
subformula $\Box q$ of `p` and world `w ∈ W`, $\Box q \in w \iff \forall x, R\,w\,x \to q \in x$.
-/
def IsStandardFrame (p : Form) (WR : Set (List Form) × (List Form → List Form → Prop)) : Prop :=
  WR.1 = standardWorldSet p ∧
    IsITF WR ∧
    ∀ q : Form, ∀ w : List Form, Subformula (.box q) p → w ∈ WR.1 →
      (.box q ∈ w ↔ ∀ x : List Form, WR.2 w x → q ∈ x)

/-- Definitional expansion of `Papers.arxiv_2102_05945.IsStandardFrame`. -/
lemma isStandardFrame_def (p : Form) (WR : Set (List Form) × (List Form → List Form → Prop)) :
    IsStandardFrame p WR =
      (WR.1 = standardWorldSet p ∧
        IsITF WR ∧
        ∀ q : Form, ∀ w : List Form, Subformula (.box q) p → w ∈ WR.1 →
          (.box q ∈ w ↔ ∀ x : List Form, WR.2 w x → q ∈ x)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.IsStandardFrame`. -/
@[simp, grind =]
theorem isStandardFrame_iff {p : Form} {W : Set (List Form)}
    {R : List Form → List Form → Prop} :
    IsStandardFrame p (W, R) ↔
      W = standardWorldSet p ∧
        IsITF (W, R) ∧
        ∀ q : Form, ∀ w : List Form, Subformula (.box q) p → w ∈ W →
          (.box q ∈ w ↔ ∀ x : List Form, R w x → q ∈ x) := Iff.rfl

/-- A model `((W, R), V)` on `List Form` is a *standard model* for `p` (`GL_STANDARD_MODEL`) if
`(W, R)` is a standard frame for `p` and for every atom `a` and world `w ∈ W`,
`V a w ↔ Atom a ∈ w ∧ Subformula (Atom a) p`. -/
def IsStandardModel (p : Form) (WR : Set (List Form) × (List Form → List Form → Prop))
    (V : String → List Form → Prop) : Prop :=
  IsStandardFrame p WR ∧
    ∀ (a : String) (w : List Form), w ∈ WR.1 →
      (V a w ↔ .atom a ∈ w ∧ Subformula (.atom a) p)

/-- Definitional expansion of `Papers.arxiv_2102_05945.IsStandardModel`. -/
lemma isStandardModel_def (p : Form) (WR : Set (List Form) × (List Form → List Form → Prop))
    (V : String → List Form → Prop) :
    IsStandardModel p WR V =
      (IsStandardFrame p WR ∧
        ∀ (a : String) (w : List Form), w ∈ WR.1 →
          (V a w ↔ .atom a ∈ w ∧ Subformula (.atom a) p)) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.IsStandardModel`. -/
@[simp, grind =]
theorem isStandardModel_iff {p : Form} {W : Set (List Form)}
    {R : List Form → List Form → Prop} {V : String → List Form → Prop} :
    IsStandardModel p (W, R) V ↔
      IsStandardFrame p (W, R) ∧
        ∀ (a : String) (w : List Form), w ∈ W →
          (V a w ↔ .atom a ∈ w ∧ Subformula (.atom a) p) := Iff.rfl

/-- Step-by-step Lindenbaum extension over a list `todo` of formulas, preserving consistency,
`Nodup`, and membership of existing elements. -/
private theorem extend_along_list {p : Form} (todo : List Form)
    (hTodo : ∀ q ∈ todo, Subformula q p) :
    ∀ X : List Form, IsConsistent X → X.Nodup → (∀ q ∈ X, SubformOrNeg p q) →
      ∃ M : List Form, IsConsistent M ∧ M.Nodup ∧ (∀ q ∈ M, SubformOrNeg p q) ∧
        (∀ q ∈ X, q ∈ M) ∧ (∀ q ∈ todo, q ∈ M ∨ .not q ∈ M) := by
  induction todo with
  | nil =>
    intro X hCons hNd hSub
    exact ⟨X, hCons, hNd, hSub, fun _ h ↦ h, fun _ h ↦ by cases h⟩
  | cons a tl ih =>
    intro X hCons hNd hSub
    have haSub : Subformula a p := hTodo a (by simp)
    have hTlSub : ∀ q ∈ tl, Subformula q p := fun q hq ↦ hTodo q (by simp [hq])
    rcases consistent_em hCons a with hConsA | hConsNotA
    · let X' : List Form := if a ∈ X then X else a :: X
      have hX'Cons : IsConsistent X' := by
        dsimp [X']; split_ifs with h
        · exact hCons
        · exact hConsA
      have hX'Nd : X'.Nodup := by
        dsimp [X']; split_ifs with h
        · exact hNd
        · exact List.nodup_cons.mpr ⟨h, hNd⟩
      have hX'Sub : ∀ q ∈ X', SubformOrNeg p q := by
        intro q hq; dsimp [X'] at hq; split_ifs at hq with h
        · exact hSub q hq
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hqX
          · exact Or.inl haSub
          · exact hSub q hqX
      have hXSubX' : ∀ q ∈ X, q ∈ X' := by
        intro q hq; dsimp [X']; split_ifs with h
        · exact hq
        · exact List.mem_cons_of_mem a hq
      have haX' : a ∈ X' := by
        dsimp [X']; split_ifs with h
        · exact h
        · exact List.mem_cons_self
      obtain ⟨M, hMCons, hMNd, hMSub, hX'M, hTlM⟩ := ih hTlSub X' hX'Cons hX'Nd hX'Sub
      refine ⟨M, hMCons, hMNd, hMSub, fun q hq ↦ hX'M q (hXSubX' q hq), fun q hq ↦ ?_⟩
      rw [List.mem_cons] at hq
      rcases hq with rfl | hqTl
      · exact Or.inl (hX'M q haX')
      · exact hTlM q hqTl
    · let X' : List Form := if .not a ∈ X then X else .not a :: X
      have hX'Cons : IsConsistent X' := by
        dsimp [X']; split_ifs with h
        · exact hCons
        · exact hConsNotA
      have hX'Nd : X'.Nodup := by
        dsimp [X']; split_ifs with h
        · exact hNd
        · exact List.nodup_cons.mpr ⟨h, hNd⟩
      have hX'Sub : ∀ q ∈ X', SubformOrNeg p q := by
        intro q hq; dsimp [X'] at hq; split_ifs at hq with h
        · exact hSub q hq
        · rw [List.mem_cons] at hq
          rcases hq with rfl | hqX
          · exact Or.inr ⟨a, rfl, haSub⟩
          · exact hSub q hqX
      have hXSubX' : ∀ q ∈ X, q ∈ X' := by
        intro q hq; dsimp [X']; split_ifs with h
        · exact hq
        · exact List.mem_cons_of_mem (.not a) hq
      have hnaX' : .not a ∈ X' := by
        dsimp [X']; split_ifs with h
        · exact h
        · exact List.mem_cons_self
      obtain ⟨M, hMCons, hMNd, hMSub, hX'M, hTlM⟩ := ih hTlSub X' hX'Cons hX'Nd hX'Sub
      refine ⟨M, hMCons, hMNd, hMSub, fun q hq ↦ hX'M q (hXSubX' q hq), fun q hq ↦ ?_⟩
      rw [List.mem_cons] at hq
      rcases hq with rfl | hqTl
      · exact Or.inr (hX'M (.not q) hnaX')
      · exact hTlM q hqTl

/-- Lindenbaum-style maximal consistent extension (`EXTEND_MAXIMAL_CONSISTENT`): every consistent
list `X` of subformulas or negated subformulas of `p` extends to a repetition-free maximal
consistent list `M` of subformulas or negated subformulas of `p` containing every element of `X`.
-/
theorem extend_maximalConsistent (p : Form) (X : List Form) (hCons : IsConsistent X)
    (hSub : ∀ q ∈ X, SubformOrNeg p q) :
    ∃ M : List Form, IsMaximalConsistent p M ∧ (∀ q ∈ M, SubformOrNeg p q) ∧
      ∀ q ∈ X, q ∈ M := by
  have hDedupCons : IsConsistent X.dedup :=
    isConsistent_mono (fun q hq ↦ List.mem_dedup.mp hq) hCons
  have hDedupSub : ∀ q ∈ X.dedup, SubformOrNeg p q :=
    fun q hq ↦ hSub q (List.mem_dedup.mp hq)
  obtain ⟨M, hMCons, hMNd, hMSub, hXM, hCover⟩ :=
    extend_along_list (subformulaList p) (fun q hq ↦ mem_subformulaList_iff.mp hq)
      X.dedup hDedupCons (List.nodup_dedup X) hDedupSub
  refine ⟨M, ⟨hMCons, hMNd, fun q hq ↦ hCover q (mem_subformulaList_iff.mpr hq)⟩, hMSub,
    fun q hq ↦ hXM q (List.mem_dedup.mpr hq)⟩

/-- Nonemptiness of the standard world set (`NONEMPTY_MAXIMAL_CONSISTENT`): if
$\mathbb{GL} \not\vdash p$, there exists a maximal consistent list `M` of subformulas or negated
subformulas of `p` containing $\neg p$. -/
theorem nonempty_maximalConsistent (p : Form) (hp : ¬ GLProves p) :
    ∃ M : List Form, IsMaximalConsistent p M ∧ .not p ∈ M ∧ ∀ q ∈ M, SubformOrNeg p q := by
  have hCons : IsConsistent [.not p] := isConsistent_singleton_not hp
  have hSub : ∀ q ∈ [.not p], SubformOrNeg p q := by
    intro q hq
    simp only [List.mem_singleton] at hq
    subst hq
    exact Or.inr ⟨p, rfl, subformula_refl p⟩
  obtain ⟨M, hMax, hMSub, hMem⟩ := extend_maximalConsistent p [.not p] hCons hSub
  exact ⟨M, hMax, hMem (.not p) (by simp), hMSub⟩

/-! ### Canonical accessibility relation (`GL_STANDARD_REL`) and `ITF` verification -/

/-- Canonical accessibility relation `standardRel p w x` (`GL_STANDARD_REL`) on `List Form`:
both `w` and `x` belong to `standardWorldSet p`, every $\Box B \in w$ satisfies both
$\Box B \in x$ and $B \in x$, and there exists a witness $E$ with $\Box E \in x$ and
$\neg \Box E \in w$. -/
def standardRel (p : Form) (w x : List Form) : Prop :=
  IsMaximalConsistent p w ∧
    (∀ q ∈ w, SubformOrNeg p q) ∧
    IsMaximalConsistent p x ∧
    (∀ q ∈ x, SubformOrNeg p q) ∧
    (∀ B : Form, .box B ∈ w → .box B ∈ x ∧ B ∈ x) ∧
    ∃ E : Form, .box E ∈ x ∧ .not (.box E) ∈ w

/-- Definitional expansion of `Papers.arxiv_2102_05945.standardRel`. -/
lemma standardRel_def (p : Form) (w x : List Form) :
    standardRel p w x =
      (IsMaximalConsistent p w ∧
        (∀ q ∈ w, SubformOrNeg p q) ∧
        IsMaximalConsistent p x ∧
        (∀ q ∈ x, SubformOrNeg p q) ∧
        (∀ B : Form, .box B ∈ w → .box B ∈ x ∧ B ∈ x) ∧
        ∃ E : Form, .box E ∈ x ∧ .not (.box E) ∈ w) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.standardRel`. -/
@[simp, grind =]
theorem standardRel_iff {p : Form} {w x : List Form} :
    standardRel p w x ↔
      IsMaximalConsistent p w ∧
        (∀ q ∈ w, SubformOrNeg p q) ∧
        IsMaximalConsistent p x ∧
        (∀ q ∈ x, SubformOrNeg p q) ∧
        (∀ B : Form, .box B ∈ w → .box B ∈ x ∧ B ∈ x) ∧
        ∃ E : Form, .box E ∈ x ∧ .not (.box E) ∈ w := Iff.rfl

/-- Explicit finite list of all lists of length `≤ n` with entries in `L`. -/
private def boundedLists {α : Type*} (L : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: (L.flatMap fun a ↦ (boundedLists L n).map (a :: ·))

private lemma mem_boundedLists {α : Type*} (L : List α) :
    ∀ (n : ℕ) (w : List α), w.length ≤ n → (∀ q ∈ w, q ∈ L) → w ∈ boundedLists L n := by
  intro n
  induction n with
  | zero =>
    intro w hLen _
    cases w with
    | nil => simp [boundedLists]
    | cons _ _ => simp at hLen
  | succ k ih =>
    intro w hLen hMem
    cases w with
    | nil => simp [boundedLists]
    | cons a tl =>
      simp only [boundedLists, List.mem_cons, List.mem_flatMap, List.mem_map]
      right
      refine ⟨a, hMem a (by simp), tl, ?_, rfl⟩
      exact ih tl (by simp at hLen; omega) (fun q hq ↦ hMem q (by simp [hq]))

/-- Every `Nodup` list whose elements belong to a finite list `L` lies in the finite set of
bounded-length lists over `L`; in particular `standardWorldSet p` is finite. -/
private lemma finite_nodup_subset_list {α : Type*} (L : List α) :
    {w : List α | w.Nodup ∧ ∀ q ∈ w, q ∈ L}.Finite := by
  classical
  have hLen : ∀ w : List α, w.Nodup → (∀ q ∈ w, q ∈ L) → w.length ≤ L.length := by
    intro w hNd hSub
    have hWCard : w.length = w.toFinset.card := (List.toFinset_card_of_nodup hNd).symm
    have hCard : w.toFinset.card ≤ L.toFinset.card :=
      Finset.card_le_card fun x hx ↦ List.mem_toFinset.mpr (hSub x (List.mem_toFinset.mp hx))
    have hL : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    omega
  exact (List.finite_toSet (boundedLists L L.length)).subset fun w ⟨hNd, hSub⟩ ↦
    mem_boundedLists L L.length w (hLen w hNd hSub) hSub

/-- The set `standardWorldSet p` is finite for every formula `p`. -/
theorem finite_standardWorldSet (p : Form) : (standardWorldSet p).Finite :=
  (finite_nodup_subset_list (signedSubformulaList p)).subset fun _ ⟨hMax, hSub⟩ ↦
    ⟨hMax.2.1, fun q hq ↦ mem_signedSubformulaList_iff.mpr (hSub q hq)⟩

/-- The canonical frame `(standardWorldSet p, standardRel p)` is finite, irreflexive, and
transitive whenever $\mathbb{GL} \not\vdash p$ (`ITF_MAXIMAL_CONSISTENT`). -/
theorem itf_maximalConsistent (p : Form) (hp : ¬ GLProves p) :
    IsITF (standardWorldSet p, standardRel p) := by
  refine ⟨?_, ?_, finite_standardWorldSet p, ?_, ?_⟩
  · obtain ⟨M, hMax, _, hSub⟩ := nonempty_maximalConsistent p hp
    exact Set.Nonempty.ne_empty ⟨M, hMax, hSub⟩
  · intro w x hRel
    exact ⟨⟨hRel.1, hRel.2.1⟩, ⟨hRel.2.2.1, hRel.2.2.2.1⟩⟩
  · intro w _ hRefl
    obtain ⟨E, hBoxE, hNotBoxE⟩ := hRefl.2.2.2.2.2
    exact consistent_nc hRefl.1.1 hBoxE hNotBoxE
  · intro w x y ⟨_, _, _, hwx, hxy⟩
    refine ⟨hwx.1, hwx.2.1, hxy.2.2.1, hxy.2.2.2.1, ?_, ?_⟩
    · intro B hBw
      have hBx : .box B ∈ x := (hwx.2.2.2.2.1 B hBw).1
      exact hxy.2.2.2.2.1 B hBx
    · obtain ⟨E, hBoxEx, hNotBoxEw⟩ := hwx.2.2.2.2.2
      exact ⟨E, (hxy.2.2.2.2.1 E hBoxEx).1, hNotBoxEw⟩

/-- Extract the list of unboxed bodies `B` for which `.box B ∈ w`. -/
private def unboxList (w : List Form) : List Form :=
  w.filterMap fun f ↦ match f with
    | .box B => some B
    | _ => none

private lemma mem_unboxList_iff {w : List Form} {B : Form} :
    B ∈ unboxList w ↔ .box B ∈ w := by
  simp only [unboxList, List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, hEq⟩
    cases f with
    | box C =>
      simp only [Option.some.injEq] at hEq
      subst hEq
      exact hf
    | _ => cases hEq
  · intro hBox
    exact ⟨.box B, hBox, rfl⟩

/-- Box-witness accessibility lemma (`ACCESSIBILITY_LEMMA`, generalized by omitting the unused
auxiliary world `M` and `¬ GLProves p` hypotheses): if `w ∈ standardWorldSet p`, $\Box q$ is a
subformula of `p`, and every `x` with `standardRel p w x` contains `q`, then $\Box q \in w$. -/
theorem accessibility_lemma {p q : Form} {w : List Form}
    (hMaxW : IsMaximalConsistent p w) (hSubW : ∀ r ∈ w, SubformOrNeg p r)
    (hBoxSub : Subformula (.box q) p)
    (hAcc : ∀ x : List Form, standardRel p w x → q ∈ x) :
    .box q ∈ w := by
  by_contra hNotBoxW
  have hNotBoxMemW : .not (.box q) ∈ w := (maximalConsistent_mem_not hMaxW hBoxSub).mpr hNotBoxW
  let Blist : List Form := unboxList w
  let Y : List Form := .not q :: .box q :: (Blist ++ Blist.map Form.box)
  have hYSub : ∀ r ∈ Y, SubformOrNeg p r := by
    intro r hr
    simp only [Y, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with rfl | rfl | hrB | ⟨B, hB, rfl⟩
    · exact Or.inr ⟨q, rfl, subformula_trans (subformula_of_immediate (.box q)) hBoxSub⟩
    · exact Or.inl hBoxSub
    · have hBoxBMem : .box r ∈ w := mem_unboxList_iff.mp hrB
      rcases hSubW (.box r) hBoxBMem with hSubBox | ⟨q', hEq, _⟩
      · exact Or.inl (subformula_trans (subformula_of_immediate (.box r)) hSubBox)
      · cases hEq
    · exact hSubW (.box B) (mem_unboxList_iff.mp hB)
  have hYCons : IsConsistent Y := by
    intro hIncons
    have hImpBot : GLProves (.imp (conjList Y) .bot) :=
      (not_isConsistent_iff_imp_bot Y).mp (fun h ↦ h hIncons)
    let C : Form := conjList (Blist ++ Blist.map Form.box)
    have hYToAnd : GLProves (.imp (.and (.not q) (.and (.box q) C)) (conjList Y)) := by
      have h1 : GLProves (.imp (.and (.box q) C)
          (conjList (.box q :: (Blist ++ Blist.map Form.box)))) :=
        gl_iff_imp2 (gl_conjList_cons_iff (.box q) (Blist ++ Blist.map Form.box))
      have h2 : GLProves (.imp (.and (.not q)
          (conjList (.box q :: (Blist ++ Blist.map Form.box)))) (conjList Y)) :=
        gl_iff_imp2 (gl_conjList_cons_iff (.not q) (.box q :: (Blist ++ Blist.map Form.box)))
      exact gl_imp_trans (gl_and_mono (gl_imp_refl (.not q)) h1) h2
    have hAndBot : GLProves (.imp (.and (.not q) (.and (.box q) C)) .bot) :=
      gl_imp_trans hYToAnd hImpBot
    have hBoxCToQ : GLProves (.imp (.and (.box q) C) q) := by
      have h1 : GLProves (.imp (.and (.box q) C) (.imp (.not q) .bot)) :=
        gl_imp_swap (gl_and_curry hAndBot)
      exact gl_imp_trans (gl_imp_trans h1 (gl_not_intro (.not q))) (gl_not_not_elim q)
    have hCToBoxQImpQ : GLProves (.imp C (.imp (.box q) q)) :=
      gl_imp_swap (gl_and_curry hBoxCToQ)
    have hBoxCToBoxBoxQImpQ : GLProves (.imp (.box C) (.box (.imp (.box q) q))) :=
      gl_imp_box hCToBoxQImpQ
    have hBoxCToBoxQ : GLProves (.imp (.box C) (.box q)) :=
      gl_imp_trans hBoxCToBoxBoxQImpQ (.ax (.lob q))
    have hWToBoxC : GLProves (.imp (conjList w) (.box C)) := by
      have hWToEach : GLProves (.imp (conjList w)
          (conjList ((Blist ++ Blist.map Form.box).map Form.box))) := by
        refine gl_imp_conjList fun r hr ↦ ?_
        simp only [List.mem_map, List.mem_append] at hr
        rcases hr with ⟨B, hB | ⟨B', hB', rfl⟩, rfl⟩
        · exact gl_conjList_mem (mem_unboxList_iff.mp hB)
        · exact gl_imp_trans (gl_conjList_mem (mem_unboxList_iff.mp hB')) (gl_box_trans B')
      exact gl_imp_trans hWToEach (gl_iff_imp2 (conjList_map_box (Blist ++ Blist.map Form.box)))
    have hWToBoxQ : GLProves (.imp (conjList w) (.box q)) := gl_imp_trans hWToBoxC hBoxCToBoxQ
    exact consistent_lemma hMaxW.1
      (gl_imp_trans hWToBoxQ (gl_not_not_intro (.box q))) hNotBoxMemW
  obtain ⟨x, hMaxX, hSubX, hYX⟩ := extend_maximalConsistent p Y hYCons hYSub
  have hRel : standardRel p w x := by
    refine ⟨hMaxW, hSubW, hMaxX, hSubX, ?_, ?_⟩
    · intro B hBw
      have hBMem : B ∈ Blist := mem_unboxList_iff.mpr hBw
      refine ⟨hYX (.box B) ?_, hYX B ?_⟩
      · simp [Y, hBMem]
      · simp [Y, hBMem]
    · exact ⟨q, hYX (.box q) (by simp [Y]), hNotBoxMemW⟩
  have hqX : q ∈ x := hAcc x hRel
  have hnqX : .not q ∈ x := hYX (.not q) (by simp [Y])
  exact consistent_nc hMaxX.1 hqX hnqX

/-- The canonical pair `(standardWorldSet p, standardRel p)` is a standard frame for `p` whenever
$\mathbb{GL} \not\vdash p$. -/
theorem isStandardFrame_standardRel (p : Form) (hp : ¬ GLProves p) :
    IsStandardFrame p (standardWorldSet p, standardRel p) := by
  refine ⟨rfl, itf_maximalConsistent p hp, ?_⟩
  intro q w hBoxSub hw
  constructor
  · intro hBoxW x hRel
    exact (hRel.2.2.2.2.1 q hBoxW).2
  · intro hAcc
    exact accessibility_lemma hw.1 hw.2 hBoxSub hAcc

end Papers.arxiv_2102_05945
