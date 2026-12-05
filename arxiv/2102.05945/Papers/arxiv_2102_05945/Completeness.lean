module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Maggesi, Cosimo Perini Brogi, "A formal proof of modal completeness for provability logic",
arXiv:2102.05945, https://arxiv.org/abs/2102.05945. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2102_05945.StandardModel
public import PaperLib.Logic.Modal.Bisimulation
import Mathlib.Data.Fintype.Defs

/-!
# Truth Lemma, Completeness, and Bisimulation Generalization for $\mathbb{GL}$

This module formalizes Sections 3.3–3.4 (`compl`, `sec:bisim`) and the main completeness
theorem from the Introduction of Marco Maggesi and Cosimo Perini Brogi,
*A formal proof of modal completeness for provability logic* (`arXiv:2102.05945`,
`glpaper.tex`).

## Main declarations

- `Papers.arxiv_2102_05945.gl_truth_lemma`: truth lemma for any standard model of a formula
  `p` (`GL_truth_lemma`).
- `Papers.arxiv_2102_05945.completeness_theorem`: modal completeness of $\mathbb{GL}$ for
  finite irreflexive transitive frames on `List Form` (`COMPLETENESS_THEOREM`).
- `Papers.arxiv_2102_05945.IsBisimulation`, `Papers.arxiv_2102_05945.Bisimilar`: Kripke
  bisimulations and bisimilarity between relational models over arbitrary carrier types
  (`BISIMIMULATION`, `BISIMILAR`), with canonical bridge
  `Papers.arxiv_2102_05945.isBisimulation_to_setRel` to `PaperLib.Logic.Modal.Bisimulation`.
- `Papers.arxiv_2102_05945.bisimilar_holds`, `Papers.arxiv_2102_05945.bisimilar_holdsIn`,
  `Papers.arxiv_2102_05945.bisimilar_valid`: invariance of forcing, frame validity, and class
  validity under bisimilarity (`BISIMILAR_HOLDS`, `BISIMILAR_HOLDS_IN`, `BISIMILAR_VALID`).
- `Papers.arxiv_2102_05945.completeness_theorem_gen`: modal completeness of $\mathbb{GL}$ for
  finite irreflexive transitive frames on any infinite type `α` (`COMPLETENESS_THEOREM_GEN`).
- `Papers.arxiv_2102_05945.gl_iff_valid_itf`,
  `Papers.arxiv_2102_05945.gl_iff_valid_transNT`: full soundness-and-completeness
  characterizations of $\mathbb{GL}$ on any infinite world carrier type.

## Source correspondence

From `glpaper.tex`:
- Introduction Theorem 1: `Papers.arxiv_2102_05945.gl_iff_valid_itf`,
  `Papers.arxiv_2102_05945.gl_iff_valid_transNT`.
- Section 3.3 (Truth Lemma and Completeness):
  `Papers.arxiv_2102_05945.gl_truth_lemma` (`GL_truth_lemma`),
  `Papers.arxiv_2102_05945.completeness_theorem` (`COMPLETENESS_THEOREM`).
- Section 3.4 (``): `Papers.arxiv_2102_05945.IsBisimulation`
  (`BISIMIMULATION`), `Papers.arxiv_2102_05945.Bisimilar` (`BISIMILAR`),
  `Papers.arxiv_2102_05945.bisimilar_holds` (`BISIMILAR_HOLDS`),
  `Papers.arxiv_2102_05945.bisimilar_holdsIn` (`BISIMILAR_HOLDS_IN`),
  `Papers.arxiv_2102_05945.bisimilar_valid` (`BISIMILAR_VALID`),
  `Papers.arxiv_2102_05945.completeness_theorem_gen` (`COMPLETENESS_THEOREM_GEN`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05945

/-! ### Truth lemma and completeness on `List Form` -/

/-- Truth lemma for a standard model of `p` (`GL_truth_lemma`, generalized by omitting the unused
`¬ GLProves p` hypothesis): for every subformula `q` of `p` and world `w ∈ W`,
`q ∈ w ↔ holds (W, R) V q w`. -/
theorem gl_truth_lemma {W : Set (List Form)} {R : List Form → List Form → Prop}
    {p : Form} {V : String → List Form → Prop} {q : Form}
    (hMod : IsStandardModel p (W, R) V) (hq : Subformula q p) :
    ∀ w ∈ W, (q ∈ w ↔ holds (W, R) V q w) := by
  obtain ⟨⟨hWEq, hITF, hBox⟩, hVal⟩ := hMod
  change W = standardWorldSet p at hWEq
  have hMaxOf : ∀ w ∈ W, IsMaximalConsistent p w := fun w hw ↦ by
    rw [hWEq] at hw; exact hw.1
  induction q with
  | bot =>
    intro w hw
    simp only [holds_bot, iff_false]
    exact (maximalConsistent_mem_cases (hMaxOf w hw)).1
  | top =>
    intro w hw
    simp only [holds_top, iff_true]
    exact (maximalConsistent_mem_cases (hMaxOf w hw)).2.1 hq
  | atom s =>
    intro w hw
    simp only [holds_atom, hVal s w hw]
    exact ⟨fun h ↦ ⟨h, hq⟩, fun h ↦ h.1⟩
  | not r ihr =>
    intro w hw
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.not r)) hq
    simp only [holds_not, ← ihr hrSub w hw]
    exact (maximalConsistent_mem_cases (hMaxOf w hw)).2.2.1 r hq
  | and r s ihr ihs =>
    intro w hw
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.andLeft r s)) hq
    have hsSub : Subformula s p := subformula_trans (subformula_of_immediate (.andRight r s)) hq
    simp only [holds_and, ← ihr hrSub w hw, ← ihs hsSub w hw]
    exact (maximalConsistent_mem_cases (hMaxOf w hw)).2.2.2.1 r s hq
  | or r s ihr ihs =>
    intro w hw
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.orLeft r s)) hq
    have hsSub : Subformula s p := subformula_trans (subformula_of_immediate (.orRight r s)) hq
    simp only [holds_or, ← ihr hrSub w hw, ← ihs hsSub w hw]
    exact (maximalConsistent_mem_cases (hMaxOf w hw)).2.2.2.2.1 r s hq
  | imp r s ihr ihs =>
    intro w hw
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.impLeft r s)) hq
    have hsSub : Subformula s p := subformula_trans (subformula_of_immediate (.impRight r s)) hq
    simp only [holds_imp, ← ihr hrSub w hw, ← ihs hsSub w hw]
    exact (maximalConsistent_mem_cases (hMaxOf w hw)).2.2.2.2.2.1 r s hq
  | iff r s ihr ihs =>
    intro w hw
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.iffLeft r s)) hq
    have hsSub : Subformula s p := subformula_trans (subformula_of_immediate (.iffRight r s)) hq
    simp only [holds_iff, ← ihr hrSub w hw, ← ihs hsSub w hw]
    exact (maximalConsistent_mem_cases (hMaxOf w hw)).2.2.2.2.2.2 r s hq
  | box r ihr =>
    intro w hw
    have hrSub : Subformula r p := subformula_trans (subformula_of_immediate (.box r)) hq
    rw [hBox r w hq hw]
    simp only [holds_box]
    constructor
    · intro hAll u huW hwu
      exact (ihr hrSub u huW).mp (hAll u hwu)
    · intro hAll u hwu
      have huW : u ∈ W := (hITF.2.1 w u hwu).2
      exact (ihr hrSub u huW).mpr (hAll u huW hwu)

/-- Modal completeness of $\mathbb{GL}$ on `List Form` (`COMPLETENESS_THEOREM`): every formula `p`
valid on all finite irreflexive transitive frames over `List Form` is provable in $\mathbb{GL}$.
-/
theorem completeness_theorem (p : Form)
    (hValid : Valid (IsITF (α := List Form)) p) : GLProves p := by
  by_contra hNotProv
  obtain ⟨M, hMaxM, hNotPM, hSubM⟩ := nonempty_maximalConsistent p hNotProv
  have hFrame : IsStandardFrame p (standardWorldSet p, standardRel p) :=
    isStandardFrame_standardRel p hNotProv
  let V : String → List Form → Prop := fun a w ↦ .atom a ∈ w ∧ Subformula (.atom a) p
  have hMod : IsStandardModel p (standardWorldSet p, standardRel p) V :=
    ⟨hFrame, fun _ _ _ ↦ Iff.rfl⟩
  have hMW : M ∈ standardWorldSet p := ⟨hMaxM, hSubM⟩
  have hHolds : holds (standardWorldSet p, standardRel p) V p M :=
    hValid (standardWorldSet p, standardRel p) hFrame.2.1 V M hMW
  have hpM : p ∈ M := (gl_truth_lemma hMod (subformula_refl p) M hMW).mpr hHolds
  exact consistent_nc hMaxM.1 hpM hNotPM

/-! ### Bisimulations and generalization to arbitrary infinite types -/

section Bisimulation

universe w₁ w₂

/-- A binary relation `Z : α → β → Prop` is a *Kripke bisimulation* (`BISIMIMULATION`) between
models `(W₁, R₁, V₁)` and `(W₂, R₂, V₂)` if every `Z`-related pair `(w₁, w₂)` lies in `W₁ × W₂`,
agrees on all propositional atoms, and satisfies the forth and back conditions. -/
def IsBisimulation {α : Type w₁} {β : Type w₂}
    (M₁ : Set α × (α → α → Prop) × (String → α → Prop))
    (M₂ : Set β × (β → β → Prop) × (String → β → Prop))
    (Z : α → β → Prop) : Prop :=
  ∀ (w₁ : α) (w₂ : β), Z w₁ w₂ →
    w₁ ∈ M₁.1 ∧ w₂ ∈ M₂.1 ∧
      (∀ a : String, M₁.2.2 a w₁ ↔ M₂.2.2 a w₂) ∧
      (∀ w₁' : α, M₁.2.1 w₁ w₁' → ∃ w₂' : β, w₂' ∈ M₂.1 ∧ Z w₁' w₂' ∧ M₂.2.1 w₂ w₂') ∧
      (∀ w₂' : β, M₂.2.1 w₂ w₂' → ∃ w₁' : α, w₁' ∈ M₁.1 ∧ Z w₁' w₂' ∧ M₁.2.1 w₁ w₁')

/-- Definitional expansion of `Papers.arxiv_2102_05945.IsBisimulation`. -/
lemma isBisimulation_def {α : Type w₁} {β : Type w₂}
    (M₁ : Set α × (α → α → Prop) × (String → α → Prop))
    (M₂ : Set β × (β → β → Prop) × (String → β → Prop))
    (Z : α → β → Prop) :
    IsBisimulation M₁ M₂ Z =
      (∀ (w₁ : α) (w₂ : β), Z w₁ w₂ →
        w₁ ∈ M₁.1 ∧ w₂ ∈ M₂.1 ∧
          (∀ a : String, M₁.2.2 a w₁ ↔ M₂.2.2 a w₂) ∧
          (∀ w₁' : α, M₁.2.1 w₁ w₁' → ∃ w₂' : β, w₂' ∈ M₂.1 ∧ Z w₁' w₂' ∧ M₂.2.1 w₂ w₂') ∧
          (∀ w₂' : β, M₂.2.1 w₂ w₂' → ∃ w₁' : α, w₁' ∈ M₁.1 ∧ Z w₁' w₂' ∧ M₁.2.1 w₁ w₁')) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.IsBisimulation`. -/
@[simp, grind =]
theorem isBisimulation_iff {α : Type w₁} {β : Type w₂}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop}
    {Z : α → β → Prop} :
    IsBisimulation (W₁, R₁, V₁) (W₂, R₂, V₂) Z ↔
      ∀ (w₁ : α) (w₂ : β), Z w₁ w₂ →
        w₁ ∈ W₁ ∧ w₂ ∈ W₂ ∧
          (∀ a : String, V₁ a w₁ ↔ V₂ a w₂) ∧
          (∀ w₁' : α, R₁ w₁ w₁' → ∃ w₂' : β, w₂' ∈ W₂ ∧ Z w₁' w₂' ∧ R₂ w₂ w₂') ∧
          (∀ w₂' : β, R₂ w₂ w₂' → ∃ w₁' : α, w₁' ∈ W₁ ∧ Z w₁' w₂' ∧ R₁ w₁ w₁') := Iff.rfl

/-- Bridge to `PaperLib`'s `SetRel.IsBisimulationBetween`: restricting a bisimulation `Z` to
`W₁ × W₂` yields a `SetRel.IsBisimulationBetween` between the induced `SetRel` models. -/
theorem isBisimulation_to_setRel {α : Type w₁} {β : Type w₂}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop}
    {Z : α → β → Prop}
    (hZ : IsBisimulation (W₁, R₁, V₁) (W₂, R₂, V₂) Z) :
    SetRel.IsBisimulationBetween (frameRel W₁ R₁) (fun s ↦ {u : W₁ | V₁ s u.1})
      (frameRel W₂ R₂) (fun s ↦ {u : W₂ | V₂ s u.1}) {p : W₁ × W₂ | Z p.1.1 p.2.1} := by
  intro w₁ w₂ hw
  obtain ⟨_, _, hVal, hZig, hZag⟩ := hZ w₁.1 w₂.1 hw
  refine ⟨hVal, ?_, ?_⟩
  · intro w₁' hw₁'
    obtain ⟨w₂', hw₂'W, hZw', hw₂w₂'⟩ := hZig w₁'.1 hw₁'
    exact ⟨⟨w₂', hw₂'W⟩, hw₂w₂', hZw'⟩
  · intro w₂' hw₂'
    obtain ⟨w₁', hw₁'W, hZw', hw₁w₁'⟩ := hZag w₂'.1 hw₂'
    exact ⟨⟨w₁', hw₁'W⟩, hw₁w₁', hZw'⟩

/-- Two worlds `w₁` and `w₂` are *bisimilar* (`BISIMILAR`) between models `(W₁, R₁, V₁)` and
`(W₂, R₂, V₂)` if there exists a bisimulation relating them. -/
def Bisimilar {α : Type w₁} {β : Type w₂}
    (M₁ : Set α × (α → α → Prop) × (String → α → Prop))
    (M₂ : Set β × (β → β → Prop) × (String → β → Prop))
    (w₁ : α) (w₂ : β) : Prop :=
  ∃ Z : α → β → Prop, IsBisimulation M₁ M₂ Z ∧ Z w₁ w₂

/-- Definitional expansion of `Papers.arxiv_2102_05945.Bisimilar`. -/
lemma bisimilar_def {α : Type w₁} {β : Type w₂}
    (M₁ : Set α × (α → α → Prop) × (String → α → Prop))
    (M₂ : Set β × (β → β → Prop) × (String → β → Prop))
    (w₁ : α) (w₂ : β) :
    Bisimilar M₁ M₂ w₁ w₂ = (∃ Z : α → β → Prop, IsBisimulation M₁ M₂ Z ∧ Z w₁ w₂) := rfl

/-- Unfolding characterization of `Papers.arxiv_2102_05945.Bisimilar`. -/
@[simp, grind =]
theorem bisimilar_iff {α : Type w₁} {β : Type w₂}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop}
    {w₁ : α} {w₂ : β} :
    Bisimilar (W₁, R₁, V₁) (W₂, R₂, V₂) w₁ w₂ ↔
      ∃ Z : α → β → Prop, IsBisimulation (W₁, R₁, V₁) (W₂, R₂, V₂) Z ∧ Z w₁ w₂ := Iff.rfl

/-- Bisimilar worlds satisfy the exact same modal formulas (`BISIMILAR_HOLDS`), proved via
`PaperLib`'s `SetRel.IsBisimulationBetween.satisfies_iff`. -/
theorem bisimilar_holds {α : Type w₁} {β : Type w₂}
    {W₁ : Set α} {R₁ : α → α → Prop} {V₁ : String → α → Prop}
    {W₂ : Set β} {R₂ : β → β → Prop} {V₂ : String → β → Prop}
    {w₁ : α} {w₂ : β}
    (hBis : Bisimilar (W₁, R₁, V₁) (W₂, R₂, V₂) w₁ w₂) :
    ∀ p : Form, holds (W₁, R₁) V₁ p w₁ ↔ holds (W₂, R₂) V₂ p w₂ := by
  obtain ⟨Z, hZ, hZw⟩ := hBis
  have hw₁W : w₁ ∈ W₁ := (hZ w₁ w₂ hZw).1
  have hw₂W : w₂ ∈ W₂ := (hZ w₁ w₂ hZw).2.1
  intro p
  rw [holds_iff_satisfies_toModalFormula W₁ R₁ V₁ p ⟨w₁, hw₁W⟩,
    holds_iff_satisfies_toModalFormula W₂ R₂ V₂ p ⟨w₂, hw₂W⟩]
  exact (isBisimulation_to_setRel hZ).satisfies_iff hZw p.toModalFormula

/-- Frame validity is preserved backwards along surjective bisimilarity (`BISIMILAR_HOLDS_IN`). -/
theorem bisimilar_holdsIn {α : Type w₁} {β : Type w₂}
    {W₁ : Set α} {R₁ : α → α → Prop} {W₂ : Set β} {R₂ : β → β → Prop}
    (hCover : ∀ (V₁ : String → α → Prop) (w₁ : α),
      ∃ (V₂ : String → β → Prop) (w₂ : β), Bisimilar (W₁, R₁, V₁) (W₂, R₂, V₂) w₁ w₂) :
    ∀ p : Form, holdsIn (W₂, R₂) p → holdsIn (W₁, R₁) p := by
  intro p hp V₁ w₁ _
  obtain ⟨V₂, w₂, hBis⟩ := hCover V₁ w₁
  obtain ⟨Z, hZ, hZw⟩ := hBis
  have hw₂W : w₂ ∈ W₂ := (hZ w₁ w₂ hZw).2.1
  exact (bisimilar_holds ⟨Z, hZ, hZw⟩ p).mpr (hp V₂ w₂ hw₂W)

/-- Validity over classes of frames transfers along bisimilarity (`BISIMILAR_VALID`). -/
theorem bisimilar_valid {α : Type w₁} {β : Type w₂}
    {L₁ : Set α × (α → α → Prop) → Prop} {L₂ : Set β × (β → β → Prop) → Prop}
    (hCover : ∀ (W₁ : Set α) (R₁ : α → α → Prop) (V₁ : String → α → Prop) (w₁ : α),
      L₁ (W₁, R₁) → w₁ ∈ W₁ →
        ∃ (W₂ : Set β) (R₂ : β → β → Prop) (V₂ : String → β → Prop) (w₂ : β),
          L₂ (W₂, R₂) ∧ Bisimilar (W₁, R₁, V₁) (W₂, R₂, V₂) w₁ w₂) :
    ∀ p : Form, Valid L₂ p → Valid L₁ p := by
  intro p hp ⟨W₁, R₁⟩ hL₁ V₁ w₁ hw₁W
  obtain ⟨W₂, R₂, V₂, w₂, hL₂, hBis⟩ := hCover W₁ R₁ V₁ w₁ hL₁ hw₁W
  obtain ⟨Z, hZ, hZw⟩ := hBis
  have hw₂W : w₂ ∈ W₂ := (hZ w₁ w₂ hZw).2.1
  exact (bisimilar_holds ⟨Z, hZ, hZw⟩ p).mpr (hp (W₂, R₂) hL₂ V₂ w₂ hw₂W)

/-- Every finite subset of a type `α` embeds injectively into any infinite type `β`. -/
private lemma exists_injOn_of_finite_infinite {α : Type w₁} {β : Type w₂}
    {W : Set α} (hFin : W.Finite) (hInf : Infinite β) :
    ∃ f : α → β, Set.InjOn f W := by
  classical
  have _ : Finite W := hFin.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  let g : ℕ ↪ β := Infinite.natEmbedding β
  let b₀ : β := g 0
  refine ⟨fun x ↦ if hx : x ∈ W then g (e ⟨x, hx⟩).1 else b₀, fun x hx y hy hEq ↦ ?_⟩
  simp only [hx, hy, ↓reduceDIte] at hEq
  have hVal : (e ⟨x, hx⟩).1 = (e ⟨y, hy⟩).1 := g.injective hEq
  have hFinEq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext hVal
  exact congrArg Subtype.val (e.injective hFinEq)

/-- Generalized modal completeness of $\mathbb{GL}$ (`COMPLETENESS_THEOREM_GEN`): for any infinite
type `α`, every formula `p` valid on all finite irreflexive transitive frames over `α` is provable
in $\mathbb{GL}$. -/
theorem completeness_theorem_gen {α : Type w₁} [Infinite α] (p : Form)
    (hValid : Valid (IsITF (α := α)) p) : GLProves p := by
  apply completeness_theorem p
  refine bisimilar_valid (L₁ := IsITF (α := List Form)) (L₂ := IsITF (α := α)) ?_ p hValid
  intro W₁ R₁ V₁ w₁ hITF₁ hw₁W₁
  obtain ⟨hNe₁, hSupp₁, hFin₁, hIrrefl₁, hTrans₁⟩ := hITF₁
  obtain ⟨f, hfInj⟩ := exists_injOn_of_finite_infinite hFin₁ (inferInstance : Infinite α)
  let W₂ : Set α := f '' W₁
  let R₂ : α → α → Prop := fun y₁ y₂ ↦ ∃ x₁ ∈ W₁, ∃ x₂ ∈ W₁, f x₁ = y₁ ∧ f x₂ = y₂ ∧ R₁ x₁ x₂
  let V₂ : String → α → Prop := fun a y ↦ ∃ x ∈ W₁, f x = y ∧ V₁ a x
  refine ⟨W₂, R₂, V₂, f w₁, ?_, ?_⟩
  · refine ⟨?_, ?_, hFin₁.image f, ?_, ?_⟩
    · exact Set.Nonempty.ne_empty ⟨f w₁, w₁, hw₁W₁, rfl⟩
    · rintro y₁ y₂ ⟨x₁, hx₁, x₂, hx₂, rfl, rfl, _⟩
      exact ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    · rintro y _ ⟨x₁, hx₁, x₂, hx₂, hEq₁, hEq₂, hRel⟩
      have hxEq : x₁ = x₂ := hfInj hx₁ hx₂ (hEq₁.trans hEq₂.symm)
      subst hxEq
      exact hIrrefl₁ x₁ hx₁ hRel
    · rintro y₁ y₂ y₃ ⟨_, _, _, ⟨x₁, hx₁, x₂, hx₂, rfl, hEq₂, h12⟩,
        ⟨x₂', hx₂', x₃, hx₃, hEq₂', rfl, h23⟩⟩
      have hxEq : x₂ = x₂' := hfInj hx₂ hx₂' (hEq₂.trans hEq₂'.symm)
      subst hxEq
      exact ⟨x₁, hx₁, x₃, hx₃, rfl, rfl, hTrans₁ x₁ x₂ x₃ ⟨hx₁, hx₂, hx₃, h12, h23⟩⟩
  · refine ⟨fun x y ↦ x ∈ W₁ ∧ f x = y, ?_, hw₁W₁, rfl⟩
    rintro x y ⟨hxW₁, rfl⟩
    refine ⟨hxW₁, ⟨x, hxW₁, rfl⟩, ?_, ?_, ?_⟩
    · intro a
      constructor
      · intro hV₁
        exact ⟨x, hxW₁, rfl, hV₁⟩
      · rintro ⟨x', hx'W₁, hEq, hV₁⟩
        have hxEq : x' = x := hfInj hx'W₁ hxW₁ hEq
        subst hxEq
        exact hV₁
    · intro x' hxx'
      have hx'W₁ : x' ∈ W₁ := (hSupp₁ x x' hxx').2
      exact ⟨f x', ⟨x', hx'W₁, rfl⟩, ⟨hx'W₁, rfl⟩, x, hxW₁, x', hx'W₁, rfl, rfl, hxx'⟩
    · rintro y' ⟨x₁, hx₁, x₂, hx₂, hEq₁, rfl, h12⟩
      have hxEq : x₁ = x := hfInj hx₁ hxW₁ hEq₁
      subst hxEq
      exact ⟨x₂, hx₂, ⟨hx₂, rfl⟩, h12⟩

/-- Full soundness and completeness of $\mathbb{GL}$ with respect to finite irreflexive transitive
frames on any infinite carrier type `α`:
$\mathbb{GL} \vdash p$ iff $p$ is valid in all `IsITF` frames on `α`. -/
theorem gl_iff_valid_itf {α : Type w₁} [Infinite α] (p : Form) :
    GLProves p ↔ Valid (IsITF (α := α)) p :=
  ⟨gl_itf_valid p, completeness_theorem_gen p⟩

/-- Full soundness and completeness of $\mathbb{GL}$ with respect to transitive Noetherian
(conversely well-founded) frames on any infinite carrier type `α`:
$\mathbb{GL} \vdash p$ iff $p$ is valid in all `IsTransNT` frames on `α`. -/
theorem gl_iff_valid_transNT {α : Type w₁} [Infinite α] (p : Form) :
    GLProves p ↔ Valid (IsTransNT (α := α)) p :=
  ⟨gl_transNT_valid p, fun h ↦
    completeness_theorem_gen p fun ⟨W, R⟩ hITF ↦ h (W, R) (itf_nt W R hITF)⟩

end Bisimulation

end Papers.arxiv_2102_05945
