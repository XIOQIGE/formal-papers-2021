module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacques Peyrière, "Moore machines duality", arXiv:2106.13124 (v1, 2021-06-24),
https://arxiv.org/abs/2106.13124. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, examples, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import PaperLib.Computability.Automata.Substitution
public import PaperLib.Computability.AutomaticSequence.Basic
public import Mathlib.Algebra.FreeMonoid.Basic

/-!
# Moore Machine Actions, Equivalence, and Isomorphism

Foundational word and function actions for Moore machines modeled directly on
`TauCeti.DFAO α Q Δ` (`TauCeti.Computability.DFAO`) and words in `FreeMonoid α`:

- Mirror image of a word `mirror : FreeMonoid α → FreeMonoid α`.
- Right and left word actions on states (`rightAct`, `leftAct`) and machine outputs
  (`rightOutput`, `leftOutput`), with `w · M = M · mirror w`.
- Reachability (`IsRightReachable`, `IsLeftReachable`), bridged to `TauCeti.DFAO.reachable`.
- Behavioral equivalence (`MooreEquiv`), pointed machine isomorphism (`MooreIso`), and the
  unpointed isomorphism relation (`UnpointedMooreIso`).
- Left and right word actions on state functions (`funcLeftAct`, `funcRightAct`) and their
  associativity laws `(vw) · f = v · (w · f)` and `f · (vw) = (f · v) · w`.

## Main declarations

- `Papers.arxiv_2106_13124.mirror`, `Papers.arxiv_2106_13124.rightAct`,
  `Papers.arxiv_2106_13124.leftAct`, `Papers.arxiv_2106_13124.rightOutput`,
  `Papers.arxiv_2106_13124.leftOutput`.
- `Papers.arxiv_2106_13124.IsRightReachable`, `Papers.arxiv_2106_13124.IsLeftReachable`,
  `Papers.arxiv_2106_13124.MooreEquiv`, `Papers.arxiv_2106_13124.MooreIso`,
  `Papers.arxiv_2106_13124.UnpointedMooreIso`.
- `Papers.arxiv_2106_13124.funcLeftAct`, `Papers.arxiv_2106_13124.funcRightAct`.

## Source correspondence

- `MooreMachines.tex` (lines 72–159, `arXiv:2106.13124v1`):
  - Definition 1 (`TauCeti.DFAO α Q Δ` with finite typeclasses where required).
  - Subsection 2.1 (`rightAct`, `leftAct`).
  - Subsection 2.2 (`rightOutput`, `leftOutput`, `mirror`, `IsRightReachable`,
    `isRightReachable_restrictReachable`, `mooreEquiv_restrictReachable`, `MooreEquiv`,
    `MooreIso`, `UnpointedMooreIso`).
  - Subsection 2.3 actions of words on functions (`funcLeftAct`, `funcRightAct`).

## Formalization Notes

- At line 127 of `MooreMachines.tex`, `G = {i · w : w ∈ Σ^*}` is a typographical slip for `Q`.
- At lines 138–142 of `MooreMachines.tex`, the isomorphism definition omits `ξ(init) = init'`.
  Both pointed (`MooreIso`) and unpointed (`UnpointedMooreIso`) versions are formalized cleanly.
-/

public section

namespace Papers.arxiv_2106_13124

open TauCeti

section WordMirror

variable {α : Type*}

/-- The mirror word `mirror w` obtained by reversing the letter sequence of `w : FreeMonoid α`. -/
def mirror (w : FreeMonoid α) : FreeMonoid α :=
  FreeMonoid.ofList w.toList.reverse

/-- Definitional unfolding of `mirror`. -/
theorem mirror_def (w : FreeMonoid α) : mirror w = FreeMonoid.ofList w.toList.reverse :=
  by rfl

/-- Unfolding `mirror` at the level of underlying lists. -/
@[simp, grind =]
theorem toList_mirror (w : FreeMonoid α) : (mirror w).toList = w.toList.reverse :=
  by rfl

/-- Mirroring preserves word length. -/
@[grind =]
theorem length_mirror (w : FreeMonoid α) : (mirror w).toList.length = w.toList.length := by
  simp

/-- The mirror of the empty word is the empty word. -/
@[simp, grind =]
theorem mirror_one : mirror (1 : FreeMonoid α) = 1 :=
  by rfl

/-- The mirror of a single-letter word is itself. -/
@[simp, grind =]
theorem mirror_of (j : α) : mirror (FreeMonoid.of j) = FreeMonoid.of j :=
  by rfl

/-- Mirroring reverses word concatenation: `mirror (u * v) = mirror v * mirror u`. -/
@[simp, grind =]
theorem mirror_mul (u v : FreeMonoid α) : mirror (u * v) = mirror v * mirror u := by
  ext1
  simp

/-- Mirroring is an involution on `FreeMonoid α`. -/
@[simp, grind =]
theorem mirror_mirror (w : FreeMonoid α) : mirror (mirror w) = w := by
  ext1
  simp

/-- Mirroring is a bijection from `FreeMonoid α` to itself. -/
theorem mirror_bijective : Function.Bijective (@mirror α) :=
  Function.Involutive.bijective mirror_mirror

end WordMirror

section StateActions

variable {α Q Δ : Type*} (M : DFAO α Q Δ)

/-- Right action of `w : FreeMonoid α` on state `a : Q` via `M.evalFrom a w.toList`. -/
def rightAct (a : Q) (w : FreeMonoid α) : Q :=
  M.evalFrom a w.toList

/-- Definitional unfolding of `rightAct`. -/
theorem rightAct_def (a : Q) (w : FreeMonoid α) : rightAct M a w = M.evalFrom a w.toList :=
  by rfl

/-- Left action of `w : FreeMonoid α` on state `a : Q`, reading letters of `w` from right to
left. -/
def leftAct (w : FreeMonoid α) (a : Q) : Q :=
  M.evalFrom a w.toList.reverse

/-- Definitional unfolding of `leftAct`. -/
theorem leftAct_def (w : FreeMonoid α) (a : Q) : leftAct M w a = M.evalFrom a w.toList.reverse :=
  by rfl

/-- The empty word acts trivially on the right. -/
@[simp, grind =]
theorem rightAct_one (a : Q) : rightAct M a 1 = a :=
  M.evalFrom_nil a

/-- Single-letter right action is the transition function `M.step`. -/
@[simp, grind =]
theorem rightAct_of (a : Q) (j : α) : rightAct M a (FreeMonoid.of j) = M.step a j := by
  rw [rightAct_def, FreeMonoid.toList_of, M.evalFrom_singleton]

/-- Right action satisfies `a · (u * v) = (a · u) · v`. -/
@[simp, grind =]
theorem rightAct_mul (a : Q) (u v : FreeMonoid α) :
    rightAct M a (u * v) = rightAct M (rightAct M a u) v := by
  simp [rightAct_def]

/-- Right action single-letter step `a · (w * j) = (a · w) · j`. -/
theorem rightAct_mul_of (a : Q) (w : FreeMonoid α) (j : α) :
    rightAct M a (w * FreeMonoid.of j) = M.step (rightAct M a w) j := by
  simp

/-- Right action on `FreeMonoid.ofList l` coincides with `M.evalFrom`. -/
@[simp, grind =]
theorem rightAct_ofList (a : Q) (l : List α) :
    rightAct M a (FreeMonoid.ofList l) = M.evalFrom a l :=
  by rfl

/-- The empty word acts trivially on the left. -/
@[simp, grind =]
theorem leftAct_one (a : Q) : leftAct M 1 a = a :=
  M.evalFrom_nil a

/-- Single-letter left action is the transition function `M.step`. -/
@[simp, grind =]
theorem leftAct_of (j : α) (a : Q) : leftAct M (FreeMonoid.of j) a = M.step a j := by
  rw [leftAct_def, FreeMonoid.toList_of, List.reverse_singleton, M.evalFrom_singleton]

/-- Left action satisfies `(u * v) · a = u · (v · a)`. -/
@[simp, grind =]
theorem leftAct_mul (u v : FreeMonoid α) (a : Q) :
    leftAct M (u * v) a = leftAct M u (leftAct M v a) := by
  simp [leftAct_def]

/-- Left action single-letter step `(j * w) · a = j · (w · a)`. -/
theorem leftAct_of_mul (j : α) (w : FreeMonoid α) (a : Q) :
    leftAct M (FreeMonoid.of j * w) a = M.step (leftAct M w a) j := by
  simp

/-- Left action on `w` equals right action on `mirror w`. -/
theorem leftAct_eq_rightAct_mirror (w : FreeMonoid α) (a : Q) :
    leftAct M w a = rightAct M a (mirror w) :=
  by rfl

/-- Right action on `w` equals left action on `mirror w`. -/
theorem rightAct_eq_leftAct_mirror (a : Q) (w : FreeMonoid α) :
    rightAct M a w = leftAct M (mirror w) a := by
  simp [leftAct_def, rightAct_def]

/-- Left action on `FreeMonoid.ofList l` coincides with `M.evalFrom` on `l.reverse`. -/
theorem leftAct_ofList (l : List α) (a : Q) :
    leftAct M (FreeMonoid.ofList l) a = M.evalFrom a l.reverse :=
  by rfl

/-- Output of `M` when fed `w` on the right (`M · w = λ(i · w)`). -/
def rightOutput (w : FreeMonoid α) : Δ :=
  M.output (rightAct M M.start w)

/-- Definitional unfolding of `rightOutput`. -/
theorem rightOutput_def (w : FreeMonoid α) :
    rightOutput M w = M.output (rightAct M M.start w) :=
  by rfl

/-- Right machine output coincides with `TauCeti.DFAO.compute` on `w.toList`. -/
theorem rightOutput_eq_compute (w : FreeMonoid α) :
    rightOutput M w = M.compute w.toList := by
  rw [rightOutput_def, rightAct_def, DFAO.compute_def, DFAO.eval_eq_evalFrom]

/-- Output of `M` on the empty word fed on the right is `M.output M.start`. -/
@[simp, grind =]
theorem rightOutput_one : rightOutput M 1 = M.output M.start := by
  rw [rightOutput_def, rightAct_one]

/-- Output of `M` when fed `w` on the left (`w · M = λ(w · i)`). -/
def leftOutput (w : FreeMonoid α) : Δ :=
  M.output (leftAct M w M.start)

/-- Definitional unfolding of `leftOutput`. -/
theorem leftOutput_def (w : FreeMonoid α) :
    leftOutput M w = M.output (leftAct M w M.start) :=
  by rfl

/-- Output of `M` on the empty word fed on the left is `M.output M.start`. -/
@[simp, grind =]
theorem leftOutput_one : leftOutput M 1 = M.output M.start := by
  rw [leftOutput_def, leftAct_one]

/-- Feeding `w` on the left yields the same output as feeding `mirror w` on the right. -/
theorem leftOutput_eq_rightOutput_mirror (w : FreeMonoid α) :
    leftOutput M w = rightOutput M (mirror w) :=
  by rfl

/-- Feeding `w` on the right yields the same output as feeding `mirror w` on the left. -/
theorem rightOutput_eq_leftOutput_mirror (w : FreeMonoid α) :
    rightOutput M w = leftOutput M (mirror w) := by
  simp [leftOutput_def, rightOutput_def, rightAct_eq_leftAct_mirror]

end StateActions

section ReachabilityAndEquiv

variable {α Q Δ Q₁ Q₂ Q₃ : Type*}

/-- Every state of `M` is reachable from `M.start` under the right action. -/
def IsRightReachable (M : DFAO α Q Δ) : Prop :=
  ∀ q : Q, ∃ w : FreeMonoid α, rightAct M M.start w = q

/-- Definitional unfolding of `IsRightReachable`. -/
theorem isRightReachable_def (M : DFAO α Q Δ) :
    IsRightReachable M = (∀ q : Q, ∃ w : FreeMonoid α, rightAct M M.start w = q) :=
  by rfl

/-- Extract a witnessing word reaching `q` under `IsRightReachable M`. -/
theorem IsRightReachable.exists_rightAct {M : DFAO α Q Δ} (h : IsRightReachable M) (q : Q) :
    ∃ w : FreeMonoid α, rightAct M M.start w = q :=
  h q

/-- Characterization of `IsRightReachable` in terms of `TauCeti.DFAO.reachable`. -/
theorem isRightReachable_iff_reachable_eq_univ (M : DFAO α Q Δ) :
    IsRightReachable M ↔ M.reachable = Set.univ := by
  simp only [isRightReachable_def, Set.eq_univ_iff_forall, DFAO.mem_reachable_iff,
    rightAct_def, DFAO.eval_eq_evalFrom]
  constructor
  · intro h q
    obtain ⟨w, rfl⟩ := h q
    exact ⟨w.toList, rfl⟩
  · intro h q
    obtain ⟨l, rfl⟩ := h q
    exact ⟨FreeMonoid.ofList l, rfl⟩

/-- Every state of `M` is reachable from `M.start` under the left action. -/
def IsLeftReachable (M : DFAO α Q Δ) : Prop :=
  ∀ q : Q, ∃ w : FreeMonoid α, leftAct M w M.start = q

/-- Definitional unfolding of `IsLeftReachable`. -/
theorem isLeftReachable_def (M : DFAO α Q Δ) :
    IsLeftReachable M = (∀ q : Q, ∃ w : FreeMonoid α, leftAct M w M.start = q) :=
  by rfl

/-- Extract a witnessing word reaching `q` under `IsLeftReachable M`. -/
theorem IsLeftReachable.exists_leftAct {M : DFAO α Q Δ} (h : IsLeftReachable M) (q : Q) :
    ∃ w : FreeMonoid α, leftAct M w M.start = q :=
  h q

/-- Left reachability and right reachability are equivalent via `mirror`. -/
theorem isLeftReachable_iff_isRightReachable (M : DFAO α Q Δ) :
    IsLeftReachable M ↔ IsRightReachable M := by
  constructor
  · intro h q
    obtain ⟨w, hw⟩ := h q
    exact ⟨mirror w, by simpa [rightAct_eq_leftAct_mirror] using hw⟩
  · intro h q
    obtain ⟨w, hw⟩ := h q
    exact ⟨mirror w, by simpa [leftAct_eq_rightAct_mirror] using hw⟩

/-- Restricting a Moore machine to its reachable states yields a right-reachable machine. -/
theorem isRightReachable_restrictReachable (M : DFAO α Q Δ) :
    IsRightReachable M.restrictReachable := by
  rw [isRightReachable_iff_reachable_eq_univ]
  ext q
  simp only [Set.mem_univ, iff_true, DFAO.mem_reachable_iff]
  obtain ⟨l, hl⟩ := M.mem_reachable_iff.mp q.2
  exact ⟨l, Subtype.ext (by simpa [DFAO.coe_eval_restrictReachable] using hl)⟩

/-- Two Moore machines over the same input and output alphabets are equivalent if they produce
identical outputs on all input words. -/
def MooreEquiv (M₁ : DFAO α Q₁ Δ) (M₂ : DFAO α Q₂ Δ) : Prop :=
  ∀ w : FreeMonoid α, rightOutput M₁ w = rightOutput M₂ w

/-- Definitional unfolding of `MooreEquiv`. -/
theorem mooreEquiv_def (M₁ : DFAO α Q₁ Δ) (M₂ : DFAO α Q₂ Δ) :
    MooreEquiv M₁ M₂ = (∀ w : FreeMonoid α, rightOutput M₁ w = rightOutput M₂ w) :=
  by rfl

/-- Characterization of `MooreEquiv`. -/
theorem mooreEquiv_iff {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} :
    MooreEquiv M₁ M₂ ↔ ∀ w : FreeMonoid α, rightOutput M₁ w = rightOutput M₂ w :=
  Iff.rfl

/-- Applying behavioral equivalence to a word `w`. -/
theorem MooreEquiv.apply {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (h : MooreEquiv M₁ M₂) (w : FreeMonoid α) : rightOutput M₁ w = rightOutput M₂ w :=
  h w

/-- Characterization of `MooreEquiv` in terms of `TauCeti.DFAO.compute`. -/
theorem mooreEquiv_iff_compute {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} :
    MooreEquiv M₁ M₂ ↔ ∀ l : List α, M₁.compute l = M₂.compute l := by
  constructor
  · intro h l
    simpa [rightOutput_eq_compute] using h (FreeMonoid.ofList l)
  · intro h w
    simpa [rightOutput_eq_compute] using h w.toList

/-- Restricting a Moore machine to its reachable states preserves behavioral equivalence. -/
theorem mooreEquiv_restrictReachable (M : DFAO α Q Δ) :
    MooreEquiv M.restrictReachable M := by
  rw [mooreEquiv_iff_compute]
  intro l
  rw [DFAO.compute_def, DFAO.compute_def, DFAO.output_eval_restrictReachable]

/-- Reflexivity of `MooreEquiv`. -/
theorem MooreEquiv.refl (M : DFAO α Q Δ) : MooreEquiv M M :=
  fun _ ↦ rfl

/-- Symmetry of `MooreEquiv`. -/
theorem MooreEquiv.symm {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (h : MooreEquiv M₁ M₂) :
    MooreEquiv M₂ M₁ :=
  fun w ↦ (h w).symm

/-- Transitivity of `MooreEquiv`. -/
theorem MooreEquiv.trans {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} {M₃ : DFAO α Q₃ Δ}
    (h₁₂ : MooreEquiv M₁ M₂) (h₂₃ : MooreEquiv M₂ M₃) : MooreEquiv M₁ M₃ :=
  fun w ↦ (h₁₂ w).trans (h₂₃ w)

/-- Equivalent Moore machines also agree on all left-action outputs. -/
theorem MooreEquiv.leftOutput_eq {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (h : MooreEquiv M₁ M₂) (w : FreeMonoid α) :
    leftOutput M₁ w = leftOutput M₂ w := by
  simpa [leftOutput_eq_rightOutput_mirror] using h (mirror w)

/-- Left-output equivalence is equivalent to right-output equivalence `MooreEquiv`. -/
theorem mooreEquiv_iff_leftOutput {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} :
    MooreEquiv M₁ M₂ ↔ ∀ w : FreeMonoid α, leftOutput M₁ w = leftOutput M₂ w := by
  refine ⟨fun h w ↦ h.leftOutput_eq w, fun h w ↦ ?_⟩
  simpa [rightOutput_eq_leftOutput_mirror] using h (mirror w)

end ReachabilityAndEquiv

section Isomorphisms

variable {α Q₁ Q₂ Q₃ Δ : Type*}

/-- Pointed isomorphism between two Moore machines `M₁` and `M₂`: a state bijection preserving
transitions, the initial state, and outputs. -/
@[ext]
structure MooreIso (M₁ : DFAO α Q₁ Δ) (M₂ : DFAO α Q₂ Δ) where
  /-- The underlying bijection between state types. -/
  equiv : Q₁ ≃ Q₂
  /-- Compatibility with transitions. -/
  map_step : ∀ (a : Q₁) (j : α), equiv (M₁.step a j) = M₂.step (equiv a) j
  /-- Preservation of the initial state. -/
  map_start : equiv M₁.start = M₂.start
  /-- Preservation of state outputs. -/
  map_output : ∀ a : Q₁, M₂.output (equiv a) = M₁.output a

/-- Unpointed isomorphism between two Moore machines matching the transition-and-output condition
in Section 2.2 (omitting the initial-state compatibility `ξ(init) = init'`). -/
@[ext]
structure UnpointedMooreIso (M₁ : DFAO α Q₁ Δ) (M₂ : DFAO α Q₂ Δ) where
  /-- The underlying bijection between state types. -/
  equiv : Q₁ ≃ Q₂
  /-- Compatibility with transitions. -/
  map_step : ∀ (a : Q₁) (j : α), equiv (M₁.step a j) = M₂.step (equiv a) j
  /-- Preservation of state outputs. -/
  map_output : ∀ a : Q₁, M₂.output (equiv a) = M₁.output a

namespace MooreIso

/-- Every pointed isomorphism forgets to an unpointed isomorphism. -/
def toUnpointed {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂) :
    UnpointedMooreIso M₁ M₂ where
  equiv := e.equiv
  map_step := e.map_step
  map_output := e.map_output

/-- Identity pointed isomorphism. -/
def refl (M : DFAO α Q₁ Δ) : MooreIso M M where
  equiv := Equiv.refl Q₁
  map_step _ _ := rfl
  map_start := rfl
  map_output _ := rfl

/-- Inverse of a pointed isomorphism. -/
def symm {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂) : MooreIso M₂ M₁ where
  equiv := e.equiv.symm
  map_step a j := by
    apply e.equiv.injective
    simp [e.map_step]
  map_start := by
    apply e.equiv.injective
    simp [e.map_start]
  map_output a := by
    simpa using (e.map_output (e.equiv.symm a)).symm

/-- Composition of pointed isomorphisms. -/
def trans {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} {M₃ : DFAO α Q₃ Δ}
    (e₁₂ : MooreIso M₁ M₂) (e₂₃ : MooreIso M₂ M₃) : MooreIso M₁ M₃ where
  equiv := e₁₂.equiv.trans e₂₃.equiv
  map_step a j := by
    simp [e₁₂.map_step, e₂₃.map_step]
  map_start := by
    simp [e₁₂.map_start, e₂₃.map_start]
  map_output a := by
    simp [e₁₂.map_output, e₂₃.map_output]

/-- Pointed isomorphism preserves `rightAct` from any state. -/
theorem map_rightAct {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂)
    (a : Q₁) (w : FreeMonoid α) :
    e.equiv (rightAct M₁ a w) = rightAct M₂ (e.equiv a) w := by
  induction w using FreeMonoid.inductionOn generalizing a with
  | one => simp
  | of j => simp [e.map_step]
  | mul u v ihu ihv => simp [ihu, ihv]

/-- Pointed isomorphism preserves `leftAct` from any state. -/
theorem map_leftAct {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂)
    (w : FreeMonoid α) (a : Q₁) :
    e.equiv (leftAct M₁ w a) = leftAct M₂ w (e.equiv a) := by
  rw [leftAct_eq_rightAct_mirror, e.map_rightAct, ← leftAct_eq_rightAct_mirror]

/-- Pointed isomorphic Moore machines are behaviorally equivalent. -/
theorem mooreEquiv {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂) :
    MooreEquiv M₁ M₂ := fun w ↦ by
  rw [rightOutput_def, rightOutput_def, ← e.map_output, e.map_rightAct, e.map_start]

/-- Pointed isomorphism preserves `IsRightReachable`. -/
theorem isRightReachable_iff {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂) :
    IsRightReachable M₁ ↔ IsRightReachable M₂ := by
  constructor
  · intro h q₂
    obtain ⟨w, hw⟩ := h (e.equiv.symm q₂)
    refine ⟨w, ?_⟩
    calc
      rightAct M₂ M₂.start w = rightAct M₂ (e.equiv M₁.start) w := by rw [e.map_start]
      _ = e.equiv (rightAct M₁ M₁.start w) := (e.map_rightAct M₁.start w).symm
      _ = e.equiv (e.equiv.symm q₂) := congrArg e.equiv hw
      _ = q₂ := e.equiv.apply_symm_apply q₂
  · intro h q₁
    obtain ⟨w, hw⟩ := h (e.equiv q₁)
    refine ⟨w, e.equiv.injective ?_⟩
    calc
      e.equiv (rightAct M₁ M₁.start w) = rightAct M₂ (e.equiv M₁.start) w := e.map_rightAct _ _
      _ = rightAct M₂ M₂.start w := by rw [e.map_start]
      _ = e.equiv q₁ := hw

/-- Pointed isomorphic Moore machines also agree on left-action outputs. -/
theorem map_leftOutput {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂)
    (w : FreeMonoid α) : leftOutput M₁ w = leftOutput M₂ w :=
  e.mooreEquiv.leftOutput_eq w

/-- Pointed isomorphic Moore machines have the same number of states. -/
theorem card_eq {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : MooreIso M₁ M₂) :
    Nat.card Q₁ = Nat.card Q₂ :=
  Nat.card_congr e.equiv

/-- Relation to `TauCeti.DFAO.reindex`: reindexing along `g : Q₁ ≃ Q₂` produces a canonical
pointed isomorphism `MooreIso M (DFAO.reindex g M)`. -/
def ofReindex (M : DFAO α Q₁ Δ) (g : Q₁ ≃ Q₂) : MooreIso M (DFAO.reindex g M) where
  equiv := g
  map_step a j := by simp
  map_start := by simp
  map_output a := by simp

end MooreIso

namespace UnpointedMooreIso

/-- Unpointed isomorphism preserves `rightAct` from any state. -/
theorem map_rightAct {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (e : UnpointedMooreIso M₁ M₂)
    (a : Q₁) (w : FreeMonoid α) :
    e.equiv (rightAct M₁ a w) = rightAct M₂ (e.equiv a) w := by
  induction w using FreeMonoid.inductionOn generalizing a with
  | one => simp
  | of j => simp [e.map_step]
  | mul u v ihu ihv => simp [ihu, ihv]

/-- Without initial-state compatibility, unpointed isomorphism does not force equivalence, even
when both Moore machines are right-reachable. -/
theorem exists_unpointedMooreIso_not_mooreEquiv :
    ∃ (M₁ M₂ : DFAO Unit Bool Bool),
      IsRightReachable M₁ ∧ IsRightReachable M₂ ∧
      Nonempty (UnpointedMooreIso M₁ M₂) ∧ ¬ MooreEquiv M₁ M₂ := by
  let M₁ : DFAO Unit Bool Bool := ⟨fun a _ ↦ !a, false, id⟩
  let M₂ : DFAO Unit Bool Bool := ⟨fun a _ ↦ !a, true, id⟩
  have hreach₁ : IsRightReachable M₁ := fun q ↦ by
    cases q
    · exact ⟨1, by simp [M₁]⟩
    · exact ⟨FreeMonoid.of (), by simp [M₁]⟩
  have hreach₂ : IsRightReachable M₂ := fun q ↦ by
    cases q
    · exact ⟨FreeMonoid.of (), by simp [M₂]⟩
    · exact ⟨1, by simp [M₂]⟩
  refine ⟨M₁, M₂, hreach₁, hreach₂, ⟨⟨Equiv.refl Bool, fun _ _ ↦ rfl, fun _ ↦ rfl⟩⟩, fun heq ↦ ?_⟩
  have h1 := heq 1
  simp [M₁, M₂, rightOutput_one] at h1

end UnpointedMooreIso

end Isomorphisms

section FunctionActions

variable {α Q Δ R : Type*} (M : DFAO α Q Δ)

/-- Left action of `w : FreeMonoid α` on a state function `f : Q → R`, given by
`(w · f)(a) = f(a · w)`. -/
def funcLeftAct (w : FreeMonoid α) (f : Q → R) : Q → R :=
  fun a ↦ f (rightAct M a w)

/-- Definitional unfolding of `funcLeftAct`. -/
theorem funcLeftAct_def (w : FreeMonoid α) (f : Q → R) :
    funcLeftAct M w f = fun a ↦ f (rightAct M a w) :=
  by rfl

/-- Pointwise evaluation of `funcLeftAct`. -/
@[simp, grind =]
theorem funcLeftAct_apply (w : FreeMonoid α) (f : Q → R) (a : Q) :
    funcLeftAct M w f a = f (rightAct M a w) :=
  by rfl

/-- The empty word acts trivially on the left of state functions. -/
@[simp, grind =]
theorem funcLeftAct_one (f : Q → R) : funcLeftAct M 1 f = f := by
  ext a
  simp

/-- Left word action on state functions satisfies `(v * w) · f = v · (w · f)`. -/
@[simp, grind =]
theorem funcLeftAct_mul (v w : FreeMonoid α) (f : Q → R) :
    funcLeftAct M (v * w) f = funcLeftAct M v (funcLeftAct M w f) := by
  ext a
  simp

/-- Right action of `w : FreeMonoid α` on a state function `f : Q → R`, given by
`(f · w)(a) = f(w · a)`. -/
def funcRightAct (f : Q → R) (w : FreeMonoid α) : Q → R :=
  fun a ↦ f (leftAct M w a)

/-- Definitional unfolding of `funcRightAct`. -/
theorem funcRightAct_def (f : Q → R) (w : FreeMonoid α) :
    funcRightAct M f w = fun a ↦ f (leftAct M w a) :=
  by rfl

/-- Pointwise evaluation of `funcRightAct`. -/
@[simp, grind =]
theorem funcRightAct_apply (f : Q → R) (w : FreeMonoid α) (a : Q) :
    funcRightAct M f w a = f (leftAct M w a) :=
  by rfl

/-- The empty word acts trivially on the right of state functions. -/
@[simp, grind =]
theorem funcRightAct_one (f : Q → R) : funcRightAct M f 1 = f := by
  ext a
  simp

/-- Right word action on state functions satisfies `f · (v * w) = (f · v) · w`. -/
@[simp, grind =]
theorem funcRightAct_mul (f : Q → R) (v w : FreeMonoid α) :
    funcRightAct M f (v * w) = funcRightAct M (funcRightAct M f v) w := by
  ext a
  simp

/-- Left word action of `w` on `f` agrees with right word action of `mirror w` on `f`. -/
theorem funcLeftAct_eq_funcRightAct_mirror (w : FreeMonoid α) (f : Q → R) :
    funcLeftAct M w f = funcRightAct M f (mirror w) := by
  ext a
  simp [rightAct_eq_leftAct_mirror]

/-- Right word action of `w` on `f` agrees with left word action of `mirror w` on `f`. -/
theorem funcRightAct_eq_funcLeftAct_mirror (f : Q → R) (w : FreeMonoid α) :
    funcRightAct M f w = funcLeftAct M (mirror w) f := by
  ext a
  simp [leftAct_eq_rightAct_mirror]

end FunctionActions

end Papers.arxiv_2106_13124
