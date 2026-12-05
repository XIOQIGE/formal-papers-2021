module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jacques Peyrière, "Moore machines duality", arXiv:2106.13124 (v1, 2021-06-24),
https://arxiv.org/abs/2106.13124. Original paper copyright (c) 2021 the author, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, examples, and proofs translated and formalized in Lean 4; no endorsement
by the original author is implied. See README.md. -/

public import Papers.arxiv_2106_13124.Duality

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Nodup

/-!
# Stack Algorithm, Worked Example, and Minimal Moore Machine

Formalization of Sections 2.5 and 3 of Jacques Peyrière, "Moore machines duality"
(`arXiv:2106.13124v1`, `MooreMachines.tex`, lines 248–383):
stack closure algorithm (`stackDualMachine`, `stackDualIsoRightDual`, `stackBidualMachine`,
`stackBidualIsoBidual`), worked 3-, 4-, and 2-state example (`exampleM`, `exampleDual`,
`exampleBidual`, tables, trace, `exampleRightDualIso`, `exampleBidualIso`), product machine
(`prodMachine`), `B₁ = B₂` uniqueness (`mooreIso_of_mooreEquiv_of_iso_bidual`,
`mooreIso_of_mooreEquiv_of_unpointedIso_bidual`), global minimality (`minimal_card_le`,
`minimal_card_eq_iff`), and non-vacuity checks.

## Main declarations

- Stack algorithm: `IsHappy`, `stackStep`, `runDualStack`, `stackDualMachine`,
  `stackDualIsoRightDual`, `stackLeftDualMachine`, `stackLeftDualIsoLeftDual`,
  `stackBidualMachine`, `stackBidualIsoBidual`.
- Worked example: `exampleM`, `exampleDual`, `exampleBidual`, `exampleM_dual_table`,
  `exampleM_stack_trace`, `exampleRightDualIso`, `exampleM_bidual_table`, `exampleBidualIso`,
  `example_bidual_u_w_const`, `example_bidual_strictly_smaller`, `exampleM_isRightReachable`.
- Product & minimality: `prodMachine`, `prodMachine_fst_eq_snd`,
  `mooreIso_of_unpointedMooreIso_bidual`, `mooreIso_of_mooreEquiv_of_iso_bidual`,
  `mooreIso_of_mooreEquiv_of_unpointedIso_bidual`, `bidual_mooreIso_of_mooreEquiv`,
  `bidual_exists_minimal_equivalent`, `minimal_card_le`, `minimal_card_eq_iff`,
  `example_section3_nonvacuity`.

## Source correspondence

- `MooreMachines.tex` (lines 248–383, `arXiv:2106.13124v1`):
  - Subsection 2.5 (`algo`, `proDual.pdf`, `dual.pdf`, `bidual.pdf` worked example and stack
    algorithm).
  - Subsection 3.1 (`prodMachine`), Subsection 3.2 (`prodMachine_fst_eq_snd`, uniqueness &
    minimality).

## Formalization Notes

- At line 357 of `MooreMachines.tex`, `p₁, p₂` are described as projections of `Q₁ × Q₂` onto
  `Q₁` and `Q₂`, whereas lines 359 and 364 use them as projections `Δ₁ × Δ₂ → Δ` (`Prod.fst`
  and `Prod.snd` on `Δ × Δ`). Line 369 prints `λ_y` for `λ_k`.
-/

public section

namespace Papers.arxiv_2106_13124

open TauCeti

section StackAlgorithm

variable {α Q Δ : Type*}

/-- An element `f : Q → Δ` is happy relative to `stack` if `j · f ∈ stack` for every `j : α`. -/
def IsHappy (M : DFAO α Q Δ) (stack : List (Q → Δ)) (f : Q → Δ) : Prop :=
  ∀ j : α, funcLeftAct M (FreeMonoid.of j) f ∈ stack
/-- Definitional unfolding of `IsHappy`. -/
theorem isHappy_def (M : DFAO α Q Δ) (stack : List (Q → Δ)) (f : Q → Δ) :
    IsHappy M stack f = (∀ j : α, funcLeftAct M (FreeMonoid.of j) f ∈ stack) := by rfl
/-- Characterization of `IsHappy`. -/
theorem isHappy_iff {M : DFAO α Q Δ} {stack : List (Q → Δ)} {f : Q → Δ} :
    IsHappy M stack f ↔ ∀ j : α, funcLeftAct M (FreeMonoid.of j) f ∈ stack := by rfl
instance instDecidablePredIsHappy [Fintype α] [DecidableEq (Q → Δ)]
    (M : DFAO α Q Δ) (stack : List (Q → Δ)) : DecidablePred (IsHappy M stack) :=
  fun _ ↦ decidable_of_iff (∀ j : α, funcLeftAct M (FreeMonoid.of j) _ ∈ stack) isHappy_iff.symm

private def pushChildren (M : DFAO α Q Δ) [DecidableEq (Q → Δ)]
    (letters : List α) (x : Q → Δ) (stack : List (Q → Δ)) : List (Q → Δ) :=
  letters.foldl (fun acc j ↦
    let c := funcLeftAct M (FreeMonoid.of j) x; if c ∈ acc then acc else acc ++ [c]) stack
private theorem subset_pushChildren (M : DFAO α Q Δ) [DecidableEq (Q → Δ)]
    (letters : List α) (x : Q → Δ) (stack : List (Q → Δ)) :
    stack ⊆ pushChildren M letters x stack := by
  induction letters generalizing stack with
  | nil => exact List.Subset.refl _
  | cons _ _ ih =>
    intro y hy; apply ih; dsimp only; split_ifs; exacts [hy, List.mem_append_left _ hy]
private theorem pushChildren_nodup (M : DFAO α Q Δ) [DecidableEq (Q → Δ)]
    (letters : List α) (x : Q → Δ) {stack : List (Q → Δ)} (h : stack.Nodup) :
    (pushChildren M letters x stack).Nodup := by
  induction letters generalizing stack with
  | nil => exact h
  | cons _ _ ih =>
    apply ih; dsimp only; split_ifs with hmem
    · exact h
    · exact List.nodup_append.mpr ⟨h, List.nodup_singleton _, fun _ hy _ hz ↦ by
        simp only [List.mem_singleton] at hz; rintro rfl; exact hmem (hz ▸ hy)⟩
private theorem pushChildren_sound (M : DFAO α Q Δ) [DecidableEq (Q → Δ)]
    (letters : List α) {x : Q → Δ} (hx : ∃ w : FreeMonoid α, funcLeftAct M w M.output = x)
    {stack : List (Q → Δ)} (hs : ∀ f ∈ stack, ∃ w : FreeMonoid α, funcLeftAct M w M.output = f) :
    ∀ f ∈ pushChildren M letters x stack, ∃ w : FreeMonoid α, funcLeftAct M w M.output = f := by
  induction letters generalizing stack with
  | nil => exact hs
  | cons j _ ih =>
    apply ih; intro f hf; dsimp only at hf; split_ifs at hf
    · exact hs f hf
    · rcases List.mem_append.mp hf with hf1 | hf2
      · exact hs f hf1
      · rw [List.mem_singleton] at hf2; subst hf2; obtain ⟨w, rfl⟩ := hx
        exact ⟨FreeMonoid.of j * w, funcLeftAct_mul M (FreeMonoid.of j) w M.output⟩
private theorem pushChildren_length_le (M : DFAO α Q Δ) [DecidableEq (Q → Δ)]
    (letters : List α) (x : Q → Δ) (stack : List (Q → Δ)) :
    stack.length ≤ (pushChildren M letters x stack).length := by
  induction letters generalizing stack with
  | nil => exact le_rfl
  | cons _ _ ih => refine le_trans ?_ (ih _); dsimp only; split_ifs <;> simp
private theorem pushChildren_length_lt (M : DFAO α Q Δ) [DecidableEq (Q → Δ)]
    {letters : List α} {x : Q → Δ} {stack : List (Q → Δ)} {j : α} (hj : j ∈ letters)
    (hnot : funcLeftAct M (FreeMonoid.of j) x ∉ stack) :
    stack.length < (pushChildren M letters x stack).length := by
  induction letters generalizing stack with
  | nil => cases hj
  | cons _ _ ih =>
    dsimp only [pushChildren, List.foldl_cons]; split_ifs with hmem
    · rcases List.mem_cons.mp hj with rfl | hks
      · exact (hnot hmem).elim
      · exact ih hks hnot
    · exact lt_of_lt_of_le (by simp) (pushChildren_length_le M _ x _)

/-- Single step of the stack closure algorithm: finds the first unhappy element `x` from the
bottom of `stack` and appends all distinct `j · x` (`j ∈ letters`) not yet in `stack`. -/
def stackStep (M : DFAO α Q Δ) [Fintype α] [DecidableEq (Q → Δ)]
    (letters : List α) (stack : List (Q → Δ)) : List (Q → Δ) :=
  match stack.find? (fun f ↦ !decide (IsHappy M stack f)) with
  | none => stack | some x => pushChildren M letters x stack
/-- Definitional unfolding of `stackStep`. -/
theorem stackStep_def (M : DFAO α Q Δ) [Fintype α] [DecidableEq (Q → Δ)]
    (letters : List α) (stack : List (Q → Δ)) :
    stackStep M letters stack =
      match stack.find? (fun f ↦ !decide (IsHappy M stack f)) with
      | none => stack | some x => letters.foldl (fun acc j ↦
          let c := funcLeftAct M (FreeMonoid.of j) x
          if c ∈ acc then acc else acc ++ [c]) stack := by rfl
/-- `stackStep` preserves `List.Nodup`. -/
theorem stackStep_nodup (M : DFAO α Q Δ) [Fintype α] [DecidableEq (Q → Δ)]
    (letters : List α) {stack : List (Q → Δ)} (h : stack.Nodup) :
    (stackStep M letters stack).Nodup := by
  rw [stackStep]; cases stack.find? (fun f ↦ !decide (IsHappy M stack f)) with
  | none => exact h | some x => exact pushChildren_nodup M letters x h
/-- Every element of `stack` remains in `stackStep M letters stack`. -/
theorem subset_stackStep (M : DFAO α Q Δ) [Fintype α] [DecidableEq (Q → Δ)]
    (letters : List α) (stack : List (Q → Δ)) : stack ⊆ stackStep M letters stack := by
  rw [stackStep]; cases stack.find? (fun f ↦ !decide (IsHappy M stack f)) with
  | none => exact List.Subset.refl _ | some x => exact subset_pushChildren M letters x stack
/-- `stackStep` preserves the invariant that every element has the form `w · M.output`. -/
theorem stackStep_sound (M : DFAO α Q Δ) [Fintype α] [DecidableEq (Q → Δ)]
    (letters : List α) {stack : List (Q → Δ)}
    (hs : ∀ f ∈ stack, ∃ w : FreeMonoid α, funcLeftAct M w M.output = f) :
    ∀ f ∈ stackStep M letters stack, ∃ w : FreeMonoid α, funcLeftAct M w M.output = f := by
  rw [stackStep]; cases hfind : stack.find? (fun f ↦ !decide (IsHappy M stack f)) with
  | none => exact hs
  | some x => exact pushChildren_sound M letters (hs x (List.mem_of_find?_eq_some hfind)) hs
/-- Whenever `stack` has an unhappy element and `letters` covers `α`, `stackStep` grows strictly. -/
theorem stackStep_length_lt (M : DFAO α Q Δ) [Fintype α] [DecidableEq (Q → Δ)]
    {letters : List α} (hletters : ∀ j : α, j ∈ letters) {stack : List (Q → Δ)}
    (hunhappy : ∃ f ∈ stack, ¬ IsHappy M stack f) :
    stack.length < (stackStep M letters stack).length := by
  rw [stackStep]; cases hfind : stack.find? (fun f ↦ !decide (IsHappy M stack f)) with
  | none =>
    obtain ⟨f, hfm, hfn⟩ := hunhappy
    exact (hfn (by simpa using List.find?_eq_none.mp hfind f hfm)).elim
  | some x =>
    have hx : ¬ IsHappy M stack x := by
      simpa using List.find?_some (p := fun f ↦ !decide (IsHappy M stack f)) hfind
    rw [isHappy_iff] at hx; push Not at hx
    obtain ⟨j, hj⟩ := hx; exact pushChildren_length_lt M (hletters j) hj
/-- If every element in `stack` is happy, `stackStep` leaves `stack` unchanged. -/
theorem stackStep_eq_self_of_forall_isHappy (M : DFAO α Q Δ) [Fintype α] [DecidableEq (Q → Δ)]
    (letters : List α) {stack : List (Q → Δ)} (hhappy : ∀ f ∈ stack, IsHappy M stack f) :
    stackStep M letters stack = stack := by
  rw [stackStep, List.find?_eq_none.mpr fun f hf ↦ by simp [hhappy f hf]]
private def runDualStackLoop (M : DFAO α Q Δ) [Fintype α] [Fintype (Q → Δ)]
    [DecidableEq (Q → Δ)] (letters : List α) (hletters : ∀ j : α, j ∈ letters)
    (stack : List (Q → Δ)) (hnodup : stack.Nodup) : List (Q → Δ) :=
  if h : (stack.find? (fun f ↦ !decide (IsHappy M stack f))).isSome then
    runDualStackLoop M letters hletters
      (pushChildren M letters ((stack.find? (fun f ↦ !decide (IsHappy M stack f))).get h) stack)
      (pushChildren_nodup M letters _ hnodup)
  else stack
termination_by Fintype.card (Q → Δ) - stack.length
decreasing_by
  have hfind : stack.find? (fun f ↦ !decide (IsHappy M stack f)) =
      some ((stack.find? (fun f ↦ !decide (IsHappy M stack f))).get h) := (Option.some_get h).symm
  have hx : ¬ IsHappy M stack ((stack.find? (fun f ↦ !decide (IsHappy M stack f))).get h) := by
    simpa using List.find?_some (p := fun f ↦ !decide (IsHappy M stack f)) hfind
  rw [isHappy_iff] at hx; push Not at hx; obtain ⟨j, hj⟩ := hx
  have hlt := pushChildren_length_lt M (hletters j) hj
  have hle := (pushChildren_nodup M letters
    ((stack.find? (fun f ↦ !decide (IsHappy M stack f))).get h) hnodup).length_le_card
  omega
private theorem runDualStackLoop_spec (M : DFAO α Q Δ) [Fintype α] [Fintype (Q → Δ)]
    [DecidableEq (Q → Δ)] (letters : List α) (hletters : ∀ j : α, j ∈ letters)
    (stack : List (Q → Δ)) (hnodup : stack.Nodup) :
    let res := runDualStackLoop M letters hletters stack hnodup
    res.Nodup ∧ stack ⊆ res ∧ (∀ f ∈ res, IsHappy M res f) ∧
      ((∀ f ∈ stack, ∃ w : FreeMonoid α, funcLeftAct M w M.output = f) →
        ∀ f ∈ res, ∃ w : FreeMonoid α, funcLeftAct M w M.output = f) := by
  fun_induction runDualStackLoop with
  | case1 s _ h ih =>
    have hfind : s.find? (fun f ↦ !decide (IsHappy M s f)) =
        some ((s.find? (fun f ↦ !decide (IsHappy M s f))).get h) := (Option.some_get h).symm
    refine ⟨ih.1, List.Subset.trans (subset_pushChildren M letters _ s) ih.2.1, ih.2.2.1,
      fun hs ↦ ih.2.2.2 (pushChildren_sound M letters
        (hs _ (List.mem_of_find?_eq_some hfind)) hs)⟩
  | case2 s hn h =>
    have hnone : s.find? (fun f ↦ !decide (IsHappy M s f)) = none := by
      cases hq : s.find? (fun f ↦ !decide (IsHappy M s f)) <;> simp_all
    exact ⟨hn, List.Subset.refl _, fun f hf ↦ by simpa using List.find?_eq_none.mp hnone f hf, id⟩
private theorem funcLeftAct_mem_of_happy_list (M : DFAO α Q Δ) (res : List (Q → Δ))
    (h0 : M.output ∈ res) (hh : ∀ f ∈ res, IsHappy M res f) (w : FreeMonoid α) :
    funcLeftAct M w M.output ∈ res := by
  have hlist : ∀ l : List α, funcLeftAct M (FreeMonoid.ofList l) M.output ∈ res := fun l ↦ by
    induction l with
    | nil => simpa using h0
    | cons j js ih =>
      have hmul : FreeMonoid.ofList (j :: js) = FreeMonoid.of j * FreeMonoid.ofList js := rfl
      rw [hmul, funcLeftAct_mul]; exact (hh _ ih) j
  simpa [FreeMonoid.ofList_toList] using hlist w.toList
/-- Pointed isomorphism functoriality for `rightDual`. -/
def rightDualIsoOfMooreIso {Q₁ Q₂ : Type*} {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (e : MooreIso M₁ M₂) : MooreIso (rightDual M₁) (rightDual M₂) where
  equiv :=
    { toFun := fun f ↦ ⟨f.val ∘ e.equiv.symm, let ⟨w, hw⟩ := f.prop; ⟨w, by
        ext b
        have ha : rightAct M₂ b w = e.equiv (rightAct M₁ (e.equiv.symm b) w) := by
          simp [e.map_rightAct]
        rw [funcLeftAct_apply, ha, e.map_output, ← funcLeftAct_apply M₁ w M₁.output, hw]; rfl⟩⟩
      invFun := fun g ↦ ⟨g.val ∘ e.equiv, let ⟨w, hw⟩ := g.prop; ⟨w, by
        ext a; rw [funcLeftAct_apply, ← e.map_output, e.map_rightAct, Function.comp_apply,
          ← funcLeftAct_apply M₂ w M₂.output, hw]⟩⟩
      left_inv := fun _ ↦ RightDualState.ext (by ext _; simp)
      right_inv := fun _ ↦ RightDualState.ext (by ext _; simp) }
  map_step f j := by
    apply RightDualState.ext; ext b
    simp [e.equiv.injective (by simp [e.map_step] : e.equiv (M₁.step (e.equiv.symm b) j) =
      e.equiv (e.equiv.symm (M₂.step b j)))]
  map_start := by apply RightDualState.ext; ext b; simpa using (e.map_output (e.equiv.symm b)).symm
  map_output f := by
    simp [e.equiv.injective (by simp [e.map_start] : e.equiv (e.equiv.symm M₂.start) =
      e.equiv M₁.start)]
/-- Pointed isomorphism functoriality for `leftDual`. -/
def leftDualIsoOfMooreIso {Q₁ Q₂ : Type*} {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (e : MooreIso M₁ M₂) : MooreIso (leftDual M₁) (leftDual M₂) :=
  (rightDual_iso_leftDual M₁).symm.trans
    ((rightDualIsoOfMooreIso e).trans (rightDual_iso_leftDual M₂))
/-- Pointed isomorphism functoriality for `bidual`. -/
def bidualIsoOfMooreIso {Q₁ Q₂ : Type*} {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (e : MooreIso M₁ M₂) : MooreIso (bidual M₁) (bidual M₂) :=
  (bidual_def M₁).symm ▸ (bidual_def M₂).symm ▸ leftDualIsoOfMooreIso (rightDualIsoOfMooreIso e)
/-- Left-happiness predicate relative to `stack`: `f · j ∈ stack` for all `j : α`. -/
def IsLeftHappy (M : DFAO α Q Δ) (stack : List (Q → Δ)) (f : Q → Δ) : Prop :=
  ∀ j : α, funcRightAct M f (FreeMonoid.of j) ∈ stack
/-- Definitional unfolding of `IsLeftHappy`. -/
theorem isLeftHappy_def (M : DFAO α Q Δ) (stack : List (Q → Δ)) (f : Q → Δ) :
    IsLeftHappy M stack f = (∀ j : α, funcRightAct M f (FreeMonoid.of j) ∈ stack) := by rfl
/-- Characterization of `IsLeftHappy`. -/
theorem isLeftHappy_iff {M : DFAO α Q Δ} {stack : List (Q → Δ)} {f : Q → Δ} :
    IsLeftHappy M stack f ↔ ∀ j : α, funcRightAct M f (FreeMonoid.of j) ∈ stack := by rfl
/-- Single-letter left and right actions coincide, so `IsLeftHappy` coincides with `IsHappy`. -/
theorem isLeftHappy_iff_isHappy (M : DFAO α Q Δ) (stack : List (Q → Δ)) (f : Q → Δ) :
    IsLeftHappy M stack f ↔ IsHappy M stack f := by
  have heq : ∀ j : α, funcRightAct M f (FreeMonoid.of j) = funcLeftAct M (FreeMonoid.of j) f :=
    fun j ↦ by ext a; simp
  simp [isLeftHappy_def, isHappy_def, heq]
instance instDecidablePredIsLeftHappy [Fintype α] [DecidableEq (Q → Δ)]
    (M : DFAO α Q Δ) (stack : List (Q → Δ)) : DecidablePred (IsLeftHappy M stack) :=
  fun _ ↦ decidable_of_iff (∀ j : α, funcRightAct M _ (FreeMonoid.of j) ∈ stack)
    isLeftHappy_iff.symm

section FiniteMachine
variable [Fintype α] [Fintype Q] [DecidableEq Q] [Fintype Δ] [DecidableEq Δ]
/-- Stack closure list for `rightDual M` over any finite machine `M`. -/
noncomputable def runDualStack (M : DFAO α Q Δ) : List (Q → Δ) :=
  runDualStackLoop M Finset.univ.toList (fun j ↦ Finset.mem_toList.mpr (Finset.mem_univ j))
    [M.output] (List.nodup_singleton M.output)
/-- `runDualStack M` has no duplicates. -/
theorem runDualStack_nodup (M : DFAO α Q Δ) : (runDualStack M).Nodup :=
  (runDualStackLoop_spec M _ _ _ _).1
/-- `M.output` belongs to `runDualStack M`. -/
theorem output_mem_runDualStack (M : DFAO α Q Δ) : M.output ∈ runDualStack M :=
  (runDualStackLoop_spec M _ _ _ _).2.1 (List.mem_singleton.mpr rfl)
/-- Every element of `runDualStack M` is happy. -/
theorem isHappy_runDualStack (M : DFAO α Q Δ) :
    ∀ f ∈ runDualStack M, IsHappy M (runDualStack M) f :=
  (runDualStackLoop_spec M _ _ _ _).2.2.1
/-- Membership in `runDualStack M` is equivalent to reachability in `rightDual M`. -/
theorem mem_runDualStack_iff (M : DFAO α Q Δ) (f : Q → Δ) :
    f ∈ runDualStack M ↔ ∃ w : FreeMonoid α, funcLeftAct M w M.output = f := by
  refine ⟨fun hf ↦ (runDualStackLoop_spec M _ _ _ _).2.2.2 (fun g hg ↦ ?_) f hf, ?_⟩
  · rw [List.mem_singleton] at hg; subst hg; exact ⟨1, funcLeftAct_one M M.output⟩
  · rintro ⟨w, rfl⟩
    exact funcLeftAct_mem_of_happy_list M _ (output_mem_runDualStack M) (isHappy_runDualStack M) w
/-- The right-dual Moore machine built from the closed stack `runDualStack M`. -/
noncomputable def stackDualMachine (M : DFAO α Q Δ) :
    DFAO α {f : Q → Δ // f ∈ runDualStack M} Δ where
  step f j :=
    ⟨funcLeftAct M (FreeMonoid.of j) f.1, (isHappy_iff.mp (isHappy_runDualStack M f.1 f.2)) j⟩
  start := ⟨M.output, output_mem_runDualStack M⟩
  output f := f.1 M.start
/-- Definitional unfolding of `stackDualMachine`. -/
theorem stackDualMachine_def (M : DFAO α Q Δ) : stackDualMachine M =
    { step := fun f j ↦ ⟨funcLeftAct M (FreeMonoid.of j) f.1,
        (isHappy_iff.mp (isHappy_runDualStack M f.1 f.2)) j⟩
      start := ⟨M.output, output_mem_runDualStack M⟩, output := fun f ↦ f.1 M.start } := by rfl
/-- Underlying function of one transition step of `stackDualMachine M`. -/
@[simp, grind =] theorem stackDualMachine_step_val (M : DFAO α Q Δ)
    (f : {f : Q → Δ // f ∈ runDualStack M}) (j : α) :
    ((stackDualMachine M).step f j).1 = funcLeftAct M (FreeMonoid.of j) f.1 := by rfl
/-- Underlying function of the start state of `stackDualMachine M`. -/
@[simp, grind =] theorem stackDualMachine_start_val (M : DFAO α Q Δ) :
    (stackDualMachine M).start.1 = M.output := by rfl
/-- Output function of `stackDualMachine M`. -/
@[simp, grind =] theorem stackDualMachine_output (M : DFAO α Q Δ)
    (f : {f : Q → Δ // f ∈ runDualStack M}) : (stackDualMachine M).output f = f.1 M.start := by rfl
/-- Explicit pointed isomorphism between `stackDualMachine M` and `rightDual M`. -/
noncomputable def stackDualIsoRightDual (M : DFAO α Q Δ) :
    MooreIso (stackDualMachine M) (rightDual M) where
  equiv :=
    { toFun := fun f ↦ ⟨f.1, (mem_runDualStack_iff M f.1).mp f.2⟩
      invFun := fun g ↦ ⟨g.val, (mem_runDualStack_iff M g.val).mpr g.prop⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_step _ _ := by apply RightDualState.ext; ext _; simp
  map_start := by apply RightDualState.ext; ext _; simp
  map_output _ := by simp
/-- `stackDualMachine M` is pointed-isomorphic to `rightDual M`. -/
theorem nonempty_mooreIso_stackDualMachine_rightDual (M : DFAO α Q Δ) :
    Nonempty (MooreIso (stackDualMachine M) (rightDual M)) := ⟨stackDualIsoRightDual M⟩
/-- Stack closure list for `leftDual M`. -/
noncomputable def runLeftDualStack (M : DFAO α Q Δ) : List (Q → Δ) := runDualStack M
/-- Definitional unfolding of `runLeftDualStack`. -/
theorem runLeftDualStack_def (M : DFAO α Q Δ) : runLeftDualStack M = runDualStack M := by rfl
/-- Membership in `runLeftDualStack M` is equivalent to reachability in `leftDual M`. -/
theorem mem_runLeftDualStack_iff (M : DFAO α Q Δ) (f : Q → Δ) :
    f ∈ runLeftDualStack M ↔ ∃ w : FreeMonoid α, funcRightAct M M.output w = f :=
  (runLeftDualStack_def M ▸ mem_runDualStack_iff M f).trans
    (mem_leftDualState_iff_mem_rightDualState M f).symm
/-- Every element of `runLeftDualStack M` is left-happy. -/
theorem isLeftHappy_runLeftDualStack (M : DFAO α Q Δ) :
    ∀ f ∈ runLeftDualStack M, IsLeftHappy M (runLeftDualStack M) f := fun f hf ↦ by
  rw [runLeftDualStack_def] at hf ⊢
  exact (isLeftHappy_iff_isHappy M (runDualStack M) f).mpr (isHappy_runDualStack M f hf)
/-- The left-dual Moore machine built from `runLeftDualStack M`. -/
noncomputable def stackLeftDualMachine (M : DFAO α Q Δ) :
    DFAO α {f : Q → Δ // f ∈ runLeftDualStack M} Δ where
  step f j :=
    ⟨funcRightAct M f.1 (FreeMonoid.of j),
      (isLeftHappy_iff.mp (isLeftHappy_runLeftDualStack M f.1 f.2)) j⟩
  start := ⟨M.output, runLeftDualStack_def M ▸ output_mem_runDualStack M⟩
  output f := f.1 M.start
/-- Definitional unfolding of `stackLeftDualMachine`. -/
theorem stackLeftDualMachine_def (M : DFAO α Q Δ) : stackLeftDualMachine M =
    { step := fun f j ↦ ⟨funcRightAct M f.1 (FreeMonoid.of j),
        (isLeftHappy_iff.mp (isLeftHappy_runLeftDualStack M f.1 f.2)) j⟩
      start := ⟨M.output, runLeftDualStack_def M ▸ output_mem_runDualStack M⟩
      output := fun f ↦ f.1 M.start } := by rfl
/-- Explicit pointed isomorphism between `stackLeftDualMachine M` and `leftDual M`. -/
noncomputable def stackLeftDualIsoLeftDual (M : DFAO α Q Δ) :
    MooreIso (stackLeftDualMachine M) (leftDual M) where
  equiv :=
    { toFun := fun f ↦ ⟨f.1, (mem_runLeftDualStack_iff M f.1).mp f.2⟩
      invFun := fun g ↦ ⟨g.val, (mem_runLeftDualStack_iff M g.val).mpr g.prop⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_step _ _ := by apply LeftDualState.ext; ext _; rw [leftDual_step_val]; rfl
  map_start := by apply LeftDualState.ext; ext _; rw [leftDual_start_val]; rfl
  map_output _ := by rw [leftDual_output]; rfl
/-- The bidual Moore machine constructed by composing the dual stack algorithms. -/
noncomputable def stackBidualMachine (M : DFAO α Q Δ) :
    DFAO α {g : {f : Q → Δ // f ∈ runDualStack M} → Δ //
      g ∈ runLeftDualStack (stackDualMachine M)} Δ :=
  stackLeftDualMachine (stackDualMachine M)
/-- Definitional unfolding of `stackBidualMachine`. -/
theorem stackBidualMachine_def (M : DFAO α Q Δ) :
    stackBidualMachine M = stackLeftDualMachine (stackDualMachine M) := by rfl
/-- Explicit pointed isomorphism between `stackBidualMachine M` and `bidual M`. -/
noncomputable def stackBidualIsoBidual (M : DFAO α Q Δ) :
    MooreIso (stackBidualMachine M) (bidual M) :=
  (bidual_def M).symm ▸ (stackLeftDualIsoLeftDual (stackDualMachine M)).trans
    (leftDualIsoOfMooreIso (stackDualIsoRightDual M))
/-- `stackBidualMachine M` is pointed-isomorphic to `bidual M`. -/
theorem nonempty_mooreIso_stackBidualMachine_bidual (M : DFAO α Q Δ) :
    Nonempty (MooreIso (stackBidualMachine M) (bidual M)) := ⟨stackBidualIsoBidual M⟩
end FiniteMachine

end StackAlgorithm

section WorkedExample

/-- The 3-state example machine from Section 2.5 (`0 = i`, `1 = a`, `2 = b`). -/
def exampleM : DFAO (Fin 2) (Fin 3) (Fin 2) where
  step q j := if q = 0 then (if j = 0 then 0 else 1)
    else if q = 1 then (if j = 0 then 2 else 0) else (if j = 0 then 2 else 1)
  start := 0
  output q := if q = 1 then 1 else 0
/-- Definitional unfolding of `exampleM`. -/
theorem exampleM_def : exampleM =
    { step := fun q j ↦ if q = 0 then (if j = 0 then 0 else 1)
        else if q = 1 then (if j = 0 then 2 else 0) else (if j = 0 then 2 else 1)
      start := 0, output := fun q ↦ if q = 1 then 1 else 0 } := by rfl
/-- The 4-state right dual machine from Section 2.5 (`0 = t`, `1 = u`, `2 = v`, `3 = w`). -/
def exampleDual : DFAO (Fin 2) (Fin 4) (Fin 2) where
  step q j := if q = 0 then (if j = 0 then 1 else 2)
    else if q = 1 then 1 else if q = 2 then (if j = 0 then 3 else 0) else 3
  start := 0
  output q := if q = 0 ∨ q = 1 then 0 else 1
/-- Definitional unfolding of `exampleDual`. -/
theorem exampleDual_def : exampleDual =
    { step := fun q j ↦ if q = 0 then (if j = 0 then 1 else 2)
        else if q = 1 then 1 else if q = 2 then (if j = 0 then 3 else 0) else 3
      start := 0, output := fun q ↦ if q = 0 ∨ q = 1 then 0 else 1 } := by rfl
/-- The 2-state bidual machine from Section 2.5 (`0 = x`, `1 = y`). -/
def exampleBidual : DFAO (Fin 2) (Fin 2) (Fin 2) where
  step q j := if q = 0 then (if j = 0 then 0 else 1) else 0
  start := 0
  output q := if q = 0 then 0 else 1
/-- Definitional unfolding of `exampleBidual`. -/
theorem exampleBidual_def : exampleBidual =
    { step := fun q j ↦ if q = 0 then (if j = 0 then 0 else 1) else 0
      start := 0, output := fun q ↦ if q = 0 then 0 else 1 } := by rfl
private def tVec : Fin 3 → Fin 2 := fun q ↦ if q = 1 then 1 else 0
private def uVec : Fin 3 → Fin 2 := fun _ ↦ 0
private def vVec : Fin 3 → Fin 2 := fun q ↦ if q = 1 then 0 else 1
private def wVec : Fin 3 → Fin 2 := fun _ ↦ 1
private theorem exampleM_output_eq_tVec : exampleM.output = tVec := by
  ext q; fin_cases q <;> simp [exampleM, tVec]
private theorem exampleM_step_vec :
    (funcLeftAct exampleM (FreeMonoid.of 0) tVec = uVec ∧
      funcLeftAct exampleM (FreeMonoid.of 1) tVec = vVec) ∧
    (funcLeftAct exampleM (FreeMonoid.of 0) uVec = uVec ∧
      funcLeftAct exampleM (FreeMonoid.of 1) uVec = uVec) ∧
    (funcLeftAct exampleM (FreeMonoid.of 0) vVec = wVec ∧
      funcLeftAct exampleM (FreeMonoid.of 1) vVec = tVec) ∧
    (funcLeftAct exampleM (FreeMonoid.of 0) wVec = wVec ∧
      funcLeftAct exampleM (FreeMonoid.of 1) wVec = wVec) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ext q <;> fin_cases q <;>
    simp [exampleM, tVec, uVec, vVec, wVec, rightAct_def]
/-- Verification of the 9-column stack table in Section 2.5 (`λ`, `0·λ`, `1·λ`, `00·λ`, `10·λ`,
`01·λ`, `11·λ`, `001·λ`, `101·λ`). -/
theorem exampleM_dual_table :
    let col (w : FreeMonoid (Fin 2)) : Fin 2 × Fin 2 × Fin 2 :=
      let f := funcLeftAct exampleM w exampleM.output; (f 0, f 1, f 2)
    col 1 = (0, 1, 0) ∧ col (FreeMonoid.of 0) = (0, 0, 0) ∧ col (FreeMonoid.of 1) = (1, 0, 1) ∧
    col (FreeMonoid.ofList [0, 0]) = (0, 0, 0) ∧ col (FreeMonoid.ofList [1, 0]) = (0, 0, 0) ∧
    col (FreeMonoid.ofList [0, 1]) = (1, 1, 1) ∧ col (FreeMonoid.ofList [1, 1]) = (0, 1, 0) ∧
    col (FreeMonoid.ofList [0, 0, 1]) = (1, 1, 1) ∧
    col (FreeMonoid.ofList [1, 0, 1]) = (1, 1, 1) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [exampleM, rightAct_def]
/-- Explicit 3-step stack trace for `exampleM` with input order `[0, 1]`. -/
theorem exampleM_stack_trace :
    let s₁ := stackStep exampleM [0, 1] [exampleM.output]
    let s₂ := stackStep exampleM [0, 1] s₁
    let s₃ := stackStep exampleM [0, 1] s₂
    s₁.length = 3 ∧ s₂.length = 4 ∧ s₃ = s₂ ∧
      s₂.map (fun f ↦ (f 0, f 1, f 2)) = [(0, 1, 0), (0, 0, 0), (1, 0, 1), (1, 1, 1)] := by
  have hne : uVec ≠ tVec ∧ vVec ≠ tVec ∧ vVec ≠ uVec ∧ wVec ≠ tVec ∧ wVec ≠ uVec ∧
      wVec ≠ vVec := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      (have h0 := congrFun h 0; have h1 := congrFun h 1; simp [tVec, uVec, vVec, wVec] at h0 h1)
  have h1 : stackStep exampleM [0, 1] [tVec] = [tVec, uVec, vVec] := by
    simp [stackStep_def, isHappy_iff, Fin.forall_fin_two, exampleM_step_vec, hne]
  have h2 : stackStep exampleM [0, 1] [tVec, uVec, vVec] = [tVec, uVec, vVec, wVec] := by
    simp [stackStep_def, isHappy_iff, Fin.forall_fin_two, exampleM_step_vec, hne]
  have h3 : stackStep exampleM [0, 1] [tVec, uVec, vVec, wVec] = [tVec, uVec, vVec, wVec] :=
    stackStep_eq_self_of_forall_isHappy exampleM [0, 1] fun f hf ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;>
        simp [isHappy_iff, Fin.forall_fin_two, exampleM_step_vec]
  refine ⟨by simp [exampleM_output_eq_tVec, h1], by simp [exampleM_output_eq_tVec, h1, h2],
    by simp [exampleM_output_eq_tVec, h1, h2, h3], ?_⟩
  simp [exampleM_output_eq_tVec, h1, h2, tVec, uVec, vVec, wVec]
private theorem exampleM_dual_mem (f : RightDualState exampleM) :
    f.val = tVec ∨ f.val = uVec ∨ f.val = vVec ∨ f.val = wVec := by
  have hlist : ∀ l : List (Fin 2),
      let g := funcLeftAct exampleM (FreeMonoid.ofList l) exampleM.output
      g = tVec ∨ g = uVec ∨ g = vVec ∨ g = wVec := fun l ↦ by
    induction l with
    | nil => left; simp [exampleM_output_eq_tVec]
    | cons j js ih =>
      have hmul : FreeMonoid.ofList (j :: js) = FreeMonoid.of j * FreeMonoid.ofList js := rfl
      dsimp only at ih ⊢; rw [hmul, funcLeftAct_mul]
      rcases ih with h | h | h | h <;> rw [h] <;> fin_cases j <;> simp [exampleM_step_vec]
  obtain ⟨w, hw⟩ := f.prop; rw [← hw, ← FreeMonoid.ofList_toList w]; exact hlist w.toList
private def toExampleDualIdx (f : Fin 3 → Fin 2) : Fin 4 :=
  if f 0 = 0 then (if f 1 = 1 then 0 else 1) else (if f 1 = 0 then 2 else 3)
private def fromExampleDualState : Fin 4 → RightDualState exampleM
  | 0 => ⟨tVec, 1, by simp [exampleM_output_eq_tVec]⟩
  | 1 => ⟨uVec, FreeMonoid.of 0, by rw [exampleM_output_eq_tVec, exampleM_step_vec.1.1]⟩
  | 2 => ⟨vVec, FreeMonoid.of 1, by rw [exampleM_output_eq_tVec, exampleM_step_vec.1.2]⟩
  | 3 => ⟨wVec, FreeMonoid.ofList [0, 1], by
      have hm : FreeMonoid.ofList ([0, 1] : List (Fin 2)) = FreeMonoid.of 0 * FreeMonoid.of 1 := rfl
      rw [hm, funcLeftAct_mul, exampleM_output_eq_tVec, exampleM_step_vec.1.2,
        exampleM_step_vec.2.2.1.1]⟩
/-- Explicit pointed isomorphism between `rightDual exampleM` and `exampleDual`. -/
def exampleRightDualIso : MooreIso (rightDual exampleM) exampleDual where
  equiv :=
    { toFun := fun f ↦ toExampleDualIdx f.val, invFun := fromExampleDualState
      left_inv := fun f ↦ by
        rcases exampleM_dual_mem f with h | h | h | h <;>
          (apply RightDualState.ext
           simp [toExampleDualIdx, fromExampleDualState, h, tVec, uVec, vVec, wVec])
      right_inv := fun i ↦ by
        fin_cases i <;> simp [toExampleDualIdx, fromExampleDualState, tVec, uVec, vVec, wVec] }
  map_step f j := by
    change toExampleDualIdx ((rightDual exampleM).step f j).val =
      exampleDual.step (toExampleDualIdx f.val) j
    rw [rightDual_step_val]
    rcases exampleM_dual_mem f with h | h | h | h <;> rw [h] <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      (simp only [exampleM_step_vec]; simp [toExampleDualIdx, exampleDual, tVec, uVec, vVec, wVec])
  map_start := by
    change toExampleDualIdx (rightDual exampleM).start.val = exampleDual.start
    rw [rightDual_start_val, exampleM_output_eq_tVec]
    simp [toExampleDualIdx, exampleDual, tVec]
  map_output f := by
    change exampleDual.output (toExampleDualIdx f.val) = (rightDual exampleM).output f
    rw [rightDual_output]
    rcases exampleM_dual_mem f with h | h | h | h <;> rw [h] <;>
      simp [toExampleDualIdx, exampleDual, exampleM, tVec, uVec, vVec, wVec]
private def xVec : Fin 4 → Fin 2 := fun q ↦ if q.val < 2 then 0 else 1
private def yVec : Fin 4 → Fin 2 := fun q ↦ if q = 0 ∨ q = 3 then 1 else 0
private theorem exampleDual_output_eq_xVec : exampleDual.output = xVec := by
  ext q; fin_cases q <;> simp [exampleDual, xVec]
private theorem exampleDual_step_vec :
    (funcRightAct exampleDual xVec (FreeMonoid.of 0) = xVec ∧
      funcRightAct exampleDual xVec (FreeMonoid.of 1) = yVec) ∧
    (funcRightAct exampleDual yVec (FreeMonoid.of 0) = xVec ∧
      funcRightAct exampleDual yVec (FreeMonoid.of 1) = xVec) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> ext q <;> fin_cases q <;>
    simp [exampleDual, xVec, yVec, leftAct_def]
/-- Verification of the 5-column bidual table in Section 2.5 (`λ_⋆`, `λ_⋆·0`, `λ_⋆·1`,
`λ_⋆·10`, `λ_⋆·11`) on the informative states `t = 0` and `v = 2`. -/
theorem exampleM_bidual_table :
    let row (w : FreeMonoid (Fin 2)) : Fin 2 × Fin 2 :=
      let g := funcRightAct exampleDual exampleDual.output w; (g 0, g 2)
    row 1 = (0, 1) ∧ row (FreeMonoid.of 0) = (0, 1) ∧ row (FreeMonoid.of 1) = (1, 0) ∧
    row (FreeMonoid.ofList [1, 0]) = (0, 1) ∧ row (FreeMonoid.ofList [1, 1]) = (0, 1) := by
  dsimp only; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [exampleDual, leftAct_def]
private theorem exampleDual_leftDual_mem (g : LeftDualState exampleDual) :
    g.val = xVec ∨ g.val = yVec := by
  have hlist : ∀ l : List (Fin 2),
      let h := funcRightAct exampleDual exampleDual.output (FreeMonoid.ofList l)
      h = xVec ∨ h = yVec := fun l ↦ by
    induction l using List.reverseRecOn with
    | nil => left; simp [exampleDual_output_eq_xVec]
    | append_singleton js j ih =>
      have hmul : FreeMonoid.ofList (js ++ [j]) = FreeMonoid.ofList js * FreeMonoid.of j := by simp
      dsimp only at ih ⊢; rw [hmul, funcRightAct_mul]
      rcases ih with h | h <;> rw [h] <;> fin_cases j <;> simp [exampleDual_step_vec]
  obtain ⟨w, hw⟩ := g.prop; rw [← hw, ← FreeMonoid.ofList_toList w]; exact hlist w.toList
private def toExampleBidualIdx (g : Fin 4 → Fin 2) : Fin 2 := if g 0 = 0 then 0 else 1
private def exampleLeftDualDualIso : MooreIso (leftDual exampleDual) exampleBidual where
  equiv :=
    { toFun := fun g ↦ toExampleBidualIdx g.val
      invFun := fun
        | 0 => ⟨xVec, 1, by simp [exampleDual_output_eq_xVec]⟩
        | 1 => ⟨yVec, FreeMonoid.of 1, by rw [exampleDual_output_eq_xVec, exampleDual_step_vec.1.2]⟩
      left_inv := fun g ↦ by
        rcases exampleDual_leftDual_mem g with h | h <;>
          (apply LeftDualState.ext; simp [toExampleBidualIdx, h, xVec, yVec])
      right_inv := fun i ↦ by fin_cases i <;> simp [toExampleBidualIdx, xVec, yVec] }
  map_step g j := by
    change toExampleBidualIdx ((leftDual exampleDual).step g j).val =
      exampleBidual.step (toExampleBidualIdx g.val) j
    rw [leftDual_step_val]
    rcases exampleDual_leftDual_mem g with h | h <;> rw [h] <;>
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl <;>
      (simp only [exampleDual_step_vec]; simp [toExampleBidualIdx, exampleBidual, xVec, yVec])
  map_start := by
    change toExampleBidualIdx (leftDual exampleDual).start.val = exampleBidual.start
    rw [leftDual_start_val, exampleDual_output_eq_xVec]
    simp [toExampleBidualIdx, exampleBidual, xVec]
  map_output g := by
    change exampleBidual.output (toExampleBidualIdx g.val) = (leftDual exampleDual).output g
    rw [leftDual_output]
    rcases exampleDual_leftDual_mem g with h | h <;> rw [h] <;>
      simp [toExampleBidualIdx, exampleBidual, exampleDual, xVec, yVec]
/-- Explicit pointed isomorphism between `bidual exampleM` and `exampleBidual`. -/
def exampleBidualIso : MooreIso (bidual exampleM) exampleBidual :=
  (bidual_def exampleM).symm ▸
    (leftDualIsoOfMooreIso exampleRightDualIso).trans exampleLeftDualDualIso
/-- States `u` and `w` carry no distinguishing information (`0` on `u`, `1` on `w`). -/
theorem example_bidual_u_w_const (g : BidualState exampleM) :
    g.val (exampleRightDualIso.equiv.symm 1) = 0 ∧
    g.val (exampleRightDualIso.equiv.symm 3) = 1 := by
  obtain ⟨a, ha⟩ := tauMap_surjective exampleM g
  have hu : (exampleRightDualIso.equiv.symm 1).val = uVec := rfl
  have hw : (exampleRightDualIso.equiv.symm 3).val = wVec := rfl
  rw [← ha, tauMap_apply, tauMap_apply, hu, hw]; fin_cases a <;> simp [uVec, wVec]
/-- The bidual of `exampleM` has 2 states, strictly fewer than the 3 states of `exampleM`. -/
theorem example_bidual_strictly_smaller :
    Nat.card (BidualState exampleM) = 2 ∧ Nat.card (BidualState exampleM) < Nat.card (Fin 3) := by
  have hcard : Nat.card (BidualState exampleM) = 2 := by
    simpa [Nat.card_fin] using exampleBidualIso.card_eq
  exact ⟨hcard, by simp [hcard]⟩

end WorkedExample

section ProductAndMinimalMachine

variable {α Q₁ Q₂ Q Δ₁ Δ₂ Δ : Type*}

/-- Reachable product Moore machine `M₁ ⊗_γ M₂` via `TauCeti.DFAO.prod`, `restrictReachable`,
and `mapOutput`. -/
def prodMachine (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂) (γ : Δ₁ × Δ₂ → Δ) :
    DFAO α (M₁.prod M₂).reachable Δ := (M₁.prod M₂).restrictReachable.mapOutput γ
/-- Definitional unfolding of `prodMachine`. -/
theorem prodMachine_def (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂) (γ : Δ₁ × Δ₂ → Δ) :
    prodMachine M₁ M₂ γ = (M₁.prod M₂).restrictReachable.mapOutput γ := by rfl
/-- Every state of `prodMachine M₁ M₂ γ` is right-reachable from its start state. -/
theorem prodMachine_isRightReachable (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂)
    (γ : Δ₁ × Δ₂ → Δ) : IsRightReachable (prodMachine M₁ M₂ γ) := by
  rw [isRightReachable_def]; intro q
  obtain ⟨w, hw⟩ := (isRightReachable_restrictReachable (M₁.prod M₂)).exists_rightAct q
  exact ⟨w, by simpa [prodMachine_def, rightAct_def, DFAO.evalFrom_mapOutput] using hw⟩
/-- Right action in `prodMachine M₁ M₂ γ` tracks componentwise right actions in `M₁` and `M₂`. -/
theorem prodMachine_rightAct (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂) (γ : Δ₁ × Δ₂ → Δ)
    (q : (M₁.prod M₂).reachable) (w : FreeMonoid α) :
    (rightAct (prodMachine M₁ M₂ γ) q w).1 = (rightAct M₁ q.1.1 w, rightAct M₂ q.1.2 w) := by
  simp [prodMachine_def, rightAct_def]
/-- Transition step of `prodMachine M₁ M₂ γ`. -/
@[simp, grind =] theorem prodMachine_step_val (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂)
    (γ : Δ₁ × Δ₂ → Δ) (q : (M₁.prod M₂).reachable) (j : α) :
    ((prodMachine M₁ M₂ γ).step q j).1 = (M₁.step q.1.1 j, M₂.step q.1.2 j) := by
  simp [prodMachine_def]
/-- Output function of `prodMachine M₁ M₂ γ`. -/
@[simp, grind =] theorem prodMachine_output (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂)
    (γ : Δ₁ × Δ₂ → Δ) (q : (M₁.prod M₂).reachable) :
    (prodMachine M₁ M₂ γ).output q = γ (M₁.output q.1.1, M₂.output q.1.2) := by
  simp [prodMachine_def]
/-- Characterization of the reachable state space of `prodMachine M₁ M₂ γ`. -/
theorem prodMachine_mem_states_iff (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂) (p : Q₁ × Q₂) :
    p ∈ (M₁.prod M₂).reachable ↔
      ∃ w : FreeMonoid α, (rightAct M₁ M₁.start w, rightAct M₂ M₂.start w) = p := by
  rw [DFAO.mem_reachable_iff]
  exact ⟨fun ⟨l, hl⟩ ↦
      ⟨FreeMonoid.ofList l, by simpa [rightAct_def, DFAO.eval_eq_evalFrom] using hl⟩,
    fun ⟨w, hw⟩ ↦ ⟨w.toList, by simpa [rightAct_def, DFAO.eval_eq_evalFrom] using hw⟩⟩
/-- Pointed isomorphism between `prodMachine M₁ M₂ γ` and
`((M₁.prod M₂).mapOutput γ).restrictReachable`. -/
def prodMachine_mooreIso_mapOutput_restrictReachable (M₁ : DFAO α Q₁ Δ₁)
    (M₂ : DFAO α Q₂ Δ₂) (γ : Δ₁ × Δ₂ → Δ) :
    MooreIso (prodMachine M₁ M₂ γ) (((M₁.prod M₂).mapOutput γ).restrictReachable) where
  equiv := { toFun := fun q ↦ ⟨q.1, by simpa [DFAO.reachable_def] using q.2⟩
             invFun := fun q ↦ ⟨q.1, by simpa [DFAO.reachable_def] using q.2⟩
             left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  map_step _ _ := by apply Subtype.ext; simp [prodMachine_def]
  map_start := by apply Subtype.ext; simp [prodMachine_def]
  map_output _ := by simp [prodMachine_def]
/-- Section 3.2 action identity on `M₁.prod M₂` for the first projection `Prod.fst`. -/
theorem funcLeftAct_prod_fst (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂)
    (w : FreeMonoid α) (a₁ : Q₁) (a₂ : Q₂) :
    funcLeftAct (M₁.prod M₂) w (Prod.fst ∘ (M₁.prod M₂).output) (a₁, a₂) =
      funcLeftAct M₁ w M₁.output a₁ := by simp [funcLeftAct_apply, rightAct_def]
/-- Section 3.2 action identity on `M₁.prod M₂` for the second projection `Prod.snd`. -/
theorem funcLeftAct_prod_snd (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂)
    (w : FreeMonoid α) (a₁ : Q₁) (a₂ : Q₂) :
    funcLeftAct (M₁.prod M₂) w (Prod.snd ∘ (M₁.prod M₂).output) (a₁, a₂) =
      funcLeftAct M₂ w M₂.output a₂ := by simp [funcLeftAct_apply, rightAct_def]
/-- Section 3.2 action identity on `prodMachine M₁ M₂ Prod.fst`. -/
theorem funcLeftAct_prodMachine_fst (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂)
    (w : FreeMonoid α) (q : (M₁.prod M₂).reachable) :
    funcLeftAct (prodMachine M₁ M₂ Prod.fst) w (prodMachine M₁ M₂ Prod.fst).output q =
      funcLeftAct M₁ w M₁.output q.1.1 := by simp [funcLeftAct_apply, prodMachine_rightAct]
/-- Section 3.2 action identity on `prodMachine M₁ M₂ Prod.snd`. -/
theorem funcLeftAct_prodMachine_snd (M₁ : DFAO α Q₁ Δ₁) (M₂ : DFAO α Q₂ Δ₂)
    (w : FreeMonoid α) (q : (M₁.prod M₂).reachable) :
    funcLeftAct (prodMachine M₁ M₂ Prod.snd) w (prodMachine M₁ M₂ Prod.snd).output q =
      funcLeftAct M₂ w M₂.output q.1.2 := by simp [funcLeftAct_apply, prodMachine_rightAct]

private noncomputable def rightDual_prodProj_iso
    {M₁ : DFAO α Q₁ Δ₁} {M₂ : DFAO α Q₂ Δ₂} {M : DFAO α Q Δ}
    (γ : Δ₁ × Δ₂ → Δ) (π : Q₁ × Q₂ → Q)
    (hstep : ∀ p j, π (M₁.step p.1 j, M₂.step p.2 j) = M.step (π p) j)
    (hstart : π (M₁.start, M₂.start) = M.start)
    (hout : ∀ p, γ (M₁.output p.1, M₂.output p.2) = M.output (π p))
    (hreach : IsRightReachable M) : MooreIso (rightDual (prodMachine M₁ M₂ γ)) (rightDual M) :=
  have hact : ∀ p w, π (rightAct M₁ p.1 w, rightAct M₂ p.2 w) = rightAct M (π p) w := fun p w ↦ by
    induction w using FreeMonoid.inductionOn generalizing p with
    | one => simp | of j => simp [hstep]
    | mul u v ihu ihv =>
      rw [rightAct_mul, rightAct_mul, rightAct_mul,
        ihv (rightAct M₁ p.1 u, rightAct M₂ p.2 u), ihu]
  have hfunc : ∀ w q, funcLeftAct (prodMachine M₁ M₂ γ) w (prodMachine M₁ M₂ γ).output q =
      funcLeftAct M w M.output (π q.1) := fun w q ↦ by
    rw [funcLeftAct_apply, prodMachine_output, funcLeftAct_apply, prodMachine_rightAct, hout, hact]
  let B := prodMachine M₁ M₂ γ
  have hs : B.start.1 = (M₁.start, M₂.start) := by simp [B, prodMachine_def]
  let φ : RightDualState M → RightDualState B := fun g ↦
    ⟨fun q ↦ g.val (π q.1), let ⟨w, hw⟩ := g.prop; ⟨w, by ext q; rw [hfunc, hw]⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun g₁ g₂ heq ↦ RightDualState.ext (funext fun a ↦ ?_), fun f ↦ ?_⟩
    · obtain ⟨u, hu⟩ := hreach.exists_rightAct a
      let q : (M₁.prod M₂).reachable := rightAct B B.start u
      have hq1 : q.1 = (rightAct M₁ M₁.start u, rightAct M₂ M₂.start u) := by
        simpa [hs] using prodMachine_rightAct M₁ M₂ γ B.start u
      have hq : π q.1 = a := by rw [hq1, hact (M₁.start, M₂.start) u, hstart, hu]
      simpa [φ, hq] using congrFun (congrArg RightDualState.val heq) q
    · obtain ⟨w, hw⟩ := f.prop
      exact ⟨⟨funcLeftAct M w M.output, w, rfl⟩,
        RightDualState.ext (funext fun q ↦ by dsimp only [φ]; rw [← hfunc w q, hw])⟩
  ( { equiv := Equiv.ofBijective φ hbij
      map_step := fun g j ↦ RightDualState.ext <| funext fun q ↦ by
        simp only [Equiv.ofBijective_apply]
        dsimp only [φ, B]
        rw [rightDual_step_val, rightDual_step_val, funcLeftAct_apply, funcLeftAct_apply,
          rightAct_of, rightAct_of]
        dsimp only
        rw [prodMachine_step_val, hstep]
      map_start := RightDualState.ext <| funext fun q ↦ by
        simp only [Equiv.ofBijective_apply]
        dsimp only [φ, B]
        rw [rightDual_start_val, rightDual_start_val, prodMachine_output, hout]
      map_output := fun g ↦ by
        simp only [Equiv.ofBijective_apply, rightDual_output]; dsimp only [φ]
        rw [hs, hstart] } :
      MooreIso (rightDual M) (rightDual B)).symm

/-- Under `IsRightReachable M₁`, `rightDual (prodMachine M₁ M₂ Prod.fst) ≃ rightDual M₁`. -/
noncomputable def rightDual_prodMachine_fst_iso {M₁ : DFAO α Q₁ Δ₁} (M₂ : DFAO α Q₂ Δ₂)
    (hreach : IsRightReachable M₁) :
    MooreIso (rightDual (prodMachine M₁ M₂ Prod.fst)) (rightDual M₁) :=
  rightDual_prodProj_iso Prod.fst Prod.fst (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl) hreach
/-- Under `IsRightReachable M₂`, `rightDual (prodMachine M₁ M₂ Prod.snd) ≃ rightDual M₂`. -/
noncomputable def rightDual_prodMachine_snd_iso (M₁ : DFAO α Q₁ Δ₁) {M₂ : DFAO α Q₂ Δ₂}
    (hreach : IsRightReachable M₂) :
    MooreIso (rightDual (prodMachine M₁ M₂ Prod.snd)) (rightDual M₂) :=
  rightDual_prodProj_iso Prod.snd Prod.snd (fun _ _ ↦ rfl) rfl (fun _ ↦ rfl) hreach
/-- When `M₁` and `M₂` are behaviorally equivalent, `B₁ = B₂`. -/
theorem prodMachine_fst_eq_snd {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ} (heq : MooreEquiv M₁ M₂) :
    prodMachine M₁ M₂ Prod.fst = prodMachine M₁ M₂ Prod.snd := by
  apply DFAO.ext
  · simp [prodMachine_def]
  · simp [prodMachine_def]
  · funext q
    simp only [prodMachine_output]
    obtain ⟨w, hw⟩ := (prodMachine_mem_states_iff M₁ M₂ q.1).mp q.2
    have h := heq.apply w; rw [rightOutput_def, rightOutput_def] at h
    rwa [← (Prod.ext_iff.mp hw).1, ← (Prod.ext_iff.mp hw).2]
/-- Any unpointed isomorphism `M ≃ bidual M` automatically preserves the initial state, hence
upgrades to a pointed `MooreIso M (bidual M)`. -/
def mooreIso_of_unpointedMooreIso_bidual {M : DFAO α Q Δ}
    (e : UnpointedMooreIso M (bidual M)) : MooreIso M (bidual M) where
  equiv := e.equiv
  map_step := e.map_step
  map_start := by
    have htau : tauMap (bidual M) (e.equiv M.start) = tauMap (bidual M) (bidual M).start := by
      rw [tauMap_eq_iff]
      intro w
      have hleft : (bidual M).output (rightAct (bidual M) (e.equiv M.start) w) =
          rightOutput M w := by
        rw [← e.map_rightAct, e.map_output, rightOutput_def]
      exact (hleft.trans ((mooreEquiv_bidual M).apply w).symm).trans
        (rightOutput_def (bidual M) w)
    exact ((mooreIso_bidual_iff (bidual M)).mp ⟨bidual_iso_bidual_bidual M⟩).2 htau
  map_output := e.map_output
/-- Section 3.2 uniqueness: equivalent self-bidual Moore machines are pointed-isomorphic. -/
theorem mooreIso_of_mooreEquiv_of_iso_bidual {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (heq : MooreEquiv M₁ M₂) (h₁ : Nonempty (MooreIso M₁ (bidual M₁)))
    (h₂ : Nonempty (MooreIso M₂ (bidual M₂))) : Nonempty (MooreIso M₁ M₂) := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  have hb₁ : MooreIso (bidual (prodMachine M₁ M₂ Prod.fst)) (bidual M₁) :=
    (bidual_def _).symm ▸ (bidual_def _).symm ▸ leftDualIsoOfMooreIso
      (rightDual_prodMachine_fst_iso M₂ ((mooreIso_bidual_iff M₁).mp ⟨e₁⟩).1)
  have hb₂ : MooreIso (bidual (prodMachine M₁ M₂ Prod.snd)) (bidual M₂) :=
    (bidual_def _).symm ▸ (bidual_def _).symm ▸ leftDualIsoOfMooreIso
      (rightDual_prodMachine_snd_iso M₁ ((mooreIso_bidual_iff M₂).mp ⟨e₂⟩).1)
  rw [prodMachine_fst_eq_snd heq] at hb₁
  exact ⟨e₁.trans (hb₁.symm.trans (hb₂.trans e₂.symm))⟩
/-- Section 3.2 uniqueness assuming only unpointed isomorphisms `M_k ≃ bidual M_k`. -/
theorem mooreIso_of_mooreEquiv_of_unpointedIso_bidual {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (heq : MooreEquiv M₁ M₂) (h₁ : Nonempty (UnpointedMooreIso M₁ (bidual M₁)))
    (h₂ : Nonempty (UnpointedMooreIso M₂ (bidual M₂))) : Nonempty (MooreIso M₁ M₂) :=
  let ⟨e₁⟩ := h₁; let ⟨e₂⟩ := h₂
  mooreIso_of_mooreEquiv_of_iso_bidual heq
    ⟨mooreIso_of_unpointedMooreIso_bidual e₁⟩ ⟨mooreIso_of_unpointedMooreIso_bidual e₂⟩
/-- Section 3.2 uniqueness in unpointed form. -/
theorem unpointedMooreIso_of_mooreEquiv_of_iso_bidual {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (heq : MooreEquiv M₁ M₂) (h₁ : Nonempty (MooreIso M₁ (bidual M₁)))
    (h₂ : Nonempty (MooreIso M₂ (bidual M₂))) : Nonempty (UnpointedMooreIso M₁ M₂) :=
  let ⟨e⟩ := mooreIso_of_mooreEquiv_of_iso_bidual heq h₁ h₂; ⟨e.toUnpointed⟩
/-- General behavioral invariance: equivalent Moore machines have pointed-isomorphic biduals. -/
theorem bidual_mooreIso_of_mooreEquiv {M₁ : DFAO α Q₁ Δ} {M₂ : DFAO α Q₂ Δ}
    (heq : MooreEquiv M₁ M₂) : Nonempty (MooreIso (bidual M₁) (bidual M₂)) :=
  mooreIso_of_mooreEquiv_of_iso_bidual
    ((mooreEquiv_bidual M₁).trans (heq.trans (mooreEquiv_bidual M₂).symm))
    ⟨bidual_iso_bidual_bidual M₁⟩ ⟨bidual_iso_bidual_bidual M₂⟩
/-- Existence of a reachable self-bidual machine equivalent to `M`. -/
theorem bidual_exists_minimal_equivalent (M : DFAO α Q Δ) :
    MooreEquiv (bidual M) M ∧ IsRightReachable (bidual M) ∧
      Nonempty (MooreIso (bidual M) (bidual (bidual M))) :=
  ⟨mooreEquiv_bidual M, bidual_isRightReachable M, ⟨bidual_iso_bidual_bidual M⟩⟩
/-- Global minimality: `bidual M` has at most as many states as any equivalent finite machine. -/
theorem minimal_card_le {Q' : Type*} [Finite Q'] {M : DFAO α Q Δ} {M' : DFAO α Q' Δ}
    (heq : MooreEquiv M' M) : Nat.card (BidualState M) ≤ Nat.card Q' := by
  obtain ⟨e⟩ := bidual_mooreIso_of_mooreEquiv heq; rw [← e.card_eq]; exact bidual_card_le
/-- Equality in the state-count bound holds iff `M'` is pointed-isomorphic to `bidual M`. -/
theorem minimal_card_eq_iff {Q' : Type*} [Finite Q'] {M : DFAO α Q Δ} {M' : DFAO α Q' Δ}
    (heq : MooreEquiv M' M) :
    Nat.card (BidualState M) = Nat.card Q' ↔ Nonempty (MooreIso M' (bidual M)) := by
  refine ⟨fun hcard ↦ ?_, fun ⟨e⟩ ↦ e.card_eq.symm⟩
  obtain ⟨e⟩ := bidual_mooreIso_of_mooreEquiv heq
  have hcard' : Nat.card (BidualState M') = Nat.card Q' := e.card_eq.trans hcard
  have hsub_bij : Function.Bijective (Subtype.val : M'.reachable → Q') :=
    Subtype.val_injective.bijective_of_nat_card_le
      (le_antisymm (Finite.card_subtype_le _) (hcard' ▸ bidual_card_le_reachable M')).ge
  have hreach' : IsRightReachable M' :=
    (isRightReachable_iff_reachable_eq_univ M').mpr <| Set.eq_univ_iff_forall.mpr fun a ↦
      let ⟨q, hq⟩ := hsub_bij.2 a; hq ▸ q.2
  let toBidual : Q' → BidualState M' := fun a ↦
    have ha : a ∈ M'.reachable := (isRightReachable_iff_reachable_eq_univ M').mp hreach' ▸ trivial
    ⟨tauMap M' a, (exists_BidualState_of_mem_reachable M' ha).choose_spec ▸
      (exists_BidualState_of_mem_reachable M' ha).choose.prop⟩
  have hsurj : Function.Surjective toBidual := fun g ↦
    let ⟨a, ha⟩ := tauMap_surjective M' g; ⟨a, LeftDualState.ext ha⟩
  have hfinB : Finite (BidualState M') := Finite.of_surjective toBidual hsurj
  exact ⟨(tauMooreIsoBidual hreach' fun a b hab ↦
    (hsurj.bijective_of_nat_card_le hcard'.ge).1 (LeftDualState.ext hab)).trans e⟩
/-- The Section 2.5 worked example `exampleM` is right-reachable. -/
theorem exampleM_isRightReachable : IsRightReachable exampleM := by
  rw [isRightReachable_def]
  intro q; fin_cases q
  · exact ⟨1, by simp [exampleM]⟩
  · exact ⟨FreeMonoid.of 1, by simp [exampleM]⟩
  · exact ⟨FreeMonoid.of 1 * FreeMonoid.of 0, by simp [exampleM]⟩
/-- Non-vacuity: `exampleBidual` is behaviorally equivalent to `exampleM`. -/
theorem exampleBidual_mooreEquiv_exampleM : MooreEquiv exampleBidual exampleM :=
  exampleBidualIso.symm.mooreEquiv.trans (mooreEquiv_bidual exampleM)
/-- Non-vacuity: `exampleBidual` is pointed-isomorphic to its own bidual. -/
theorem exampleBidual_iso_bidual : Nonempty (MooreIso exampleBidual (bidual exampleBidual)) :=
  ⟨exampleBidualIso.symm.trans
    ((bidual_iso_bidual_bidual exampleM).trans (bidualIsoOfMooreIso exampleBidualIso))⟩
/-- Non-vacuity check witnessing Section 3.2 uniqueness on `bidual exampleM` and `exampleBidual`. -/
theorem example_section3_nonvacuity :
    MooreEquiv (bidual exampleM) exampleBidual ∧
    Nonempty (MooreIso (bidual exampleM) (bidual (bidual exampleM))) ∧
    Nonempty (MooreIso exampleBidual (bidual exampleBidual)) ∧
    Nat.card (BidualState exampleM) = Nat.card (Fin 2) ∧
    Nat.card (BidualState exampleM) < Nat.card (Fin 3) :=
  ⟨exampleBidualIso.mooreEquiv, ⟨bidual_iso_bidual_bidual exampleM⟩, exampleBidual_iso_bidual,
    example_bidual_strictly_smaller.1.trans (Nat.card_fin 2).symm,
    example_bidual_strictly_smaller.2⟩

end ProductAndMinimalMachine

end Papers.arxiv_2106_13124
