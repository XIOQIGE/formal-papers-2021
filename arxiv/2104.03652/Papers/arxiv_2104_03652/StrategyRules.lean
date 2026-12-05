module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlie Vanaret, "Interval constraint
   programming for globally solving catalog-based categorical optimization", arXiv:2104.03652
   (arXiv:2104.03652v5), https://arxiv.org/abs/2104.03652, DOI:
   https://doi.org/10.1007/s10898-023-01362-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2104_03652.Defs

/-!
# Strategy Specifications, Midpoint Upper Bounding, and Spatial Bisection Rules

Mathematical specifications for the pluggable strategies of the mixed categorical spatial
branch-and-bound framework, canonical depth-first, midpoint, and coordinate-bisection instances,
and a concrete `Fin 1` / `Fin 2` joint strategy witness (`arXiv:2104.03652v5`, Section 3).

## Main declarations

- `IsQueueExtractor`, `dfsExtract`, `isQueueExtractor_dfsExtract`, `IsChildInserter`,
  `dfsInsertChildren`, `isChildInserter_dfsInsertChildren`.
- `IsLowerBoundRule`, `isLowerBoundRule_const_bot`, `isLowerBoundRule_of_forall_mem`,
  `IsDynamicFilterRule`, `isDynamicFilterRule_const_id`,
  `isDynamicFilterRule_of_constraint_and_cutoff`, `IsUpperBoundRule`, `midpointUpperBound`,
  `isUpperBoundRule_midpointUpperBound`.
- `IsBranchRule`, `bisectContinuousCoord`, `isBranchRule_bisectContinuousCoord`,
  `bisectPropertyCoord`, `isBranchRule_bisectPropertyCoord`,
  `mixedCategoricalProblem_fin1_fin2_witness`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`):

- `\label{sec:icp-framework}`, `\label{alg:framework}` (Sections 3.1--3.5): `IsQueueExtractor`,
  `dfsExtract`, `isQueueExtractor_dfsExtract`, `IsChildInserter`, `dfsInsertChildren`,
  `isChildInserter_dfsInsertChildren`, `IsLowerBoundRule`, `IsDynamicFilterRule`,
  `IsUpperBoundRule`, `midpointUpperBound`, `isUpperBoundRule_midpointUpperBound`, `IsBranchRule`,
  `bisectContinuousCoord`, `isBranchRule_bisectContinuousCoord`, `bisectPropertyCoord`,
  `isBranchRule_bisectPropertyCoord`, `mixedCategoricalProblem_fin1_fin2_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-! ### Strategy mathematical specifications and canonical instances -/

section StrategySpecs

/-- Queue extraction specification: `extract L = none` holds if and only if `L = []`, and
`extract L = some (item, rest)` partitions membership of `L` into `item` and `rest`. -/
def IsQueueExtractor {α : Type*} (extract : List α → Option (α × List α)) : Prop :=
  (∀ L, extract L = none ↔ L = []) ∧
    (∀ L item rest, extract L = some (item, rest) → ∀ x, x ∈ L ↔ x = item ∨ x ∈ rest)
/-- Unfolded definition of `IsQueueExtractor`. -/
theorem isQueueExtractor_def {α : Type*} (extract : List α → Option (α × List α)) :
    IsQueueExtractor extract =
      ((∀ L, extract L = none ↔ L = []) ∧
        (∀ L item rest, extract L = some (item, rest) → ∀ x, x ∈ L ↔ x = item ∨ x ∈ rest)) := rfl
@[simp, grind =] theorem isQueueExtractor_iff {α : Type*} {extract : List α → Option (α × List α)} :
    IsQueueExtractor extract ↔
      (∀ L, extract L = none ↔ L = []) ∧
        (∀ L item rest, extract L = some (item, rest) →
          ∀ x, x ∈ L ↔ x = item ∨ x ∈ rest) := Iff.rfl
/-- Emptiness characterization for a queue extractor. -/
theorem IsQueueExtractor.eq_none_iff {α : Type*} {extract : List α → Option (α × List α)}
    (h : IsQueueExtractor extract) (L : List α) : extract L = none ↔ L = [] := h.1 L
/-- Set-membership preservation for a queue extractor on `some (item, rest)`. -/
theorem IsQueueExtractor.mem_iff_of_eq_some {α : Type*} {extract : List α → Option (α × List α)}
    (h : IsQueueExtractor extract) {L : List α} {item : α} {rest : List α}
    (hsome : extract L = some (item, rest)) (x : α) : x ∈ L ↔ x = item ∨ x ∈ rest :=
  h.2 L item rest hsome x

/-- Under `IsQueueExtractor ops.extract`, `frameworkStep` fixes any state with an empty queue. -/
theorem frameworkStep_of_queue_nil {ιₓ ιᵧ κ : Type*} (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (ε : ℝ) {ops : FrameworkStrategies ιₓ ιᵧ} (hext : IsQueueExtractor ops.extract)
    {st : FrameworkState ιₓ ιᵧ} (hnil : st.queue = []) : frameworkStep P ε ops st = st :=
  frameworkStep_of_extract_eq_none P ε ops ((hext.eq_none_iff st.queue).2 hnil)

/-- Depth-first list head extractor returning `none` on `[]` and `some (x, xs)` on `x :: xs`. -/
def dfsExtract {α : Type*} : List α → Option (α × List α)
  | [] => none
  | x :: xs => some (x, xs)
@[simp] theorem dfsExtract_nil {α : Type*} : dfsExtract ([] : List α) = none := rfl
@[simp] theorem dfsExtract_cons {α : Type*} (x : α) (xs : List α) :
    dfsExtract (x :: xs) = some (x, xs) := rfl
/-- `dfsExtract` satisfies `IsQueueExtractor`. -/
theorem isQueueExtractor_dfsExtract {α : Type*} : IsQueueExtractor (@dfsExtract α) := by
  refine ⟨fun L ↦ by cases L <;> simp [dfsExtract], fun L item rest h x ↦ ?_⟩
  cases L with
  | nil => simp [dfsExtract] at h
  | cons hd tl =>
    simp only [dfsExtract_cons, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact List.mem_cons

/-- Child insertion specification: `insertChildren rest c₁ c₂` has exact set membership
`{c₁, c₂} ∪ {x | x ∈ rest}`. -/
def IsChildInserter {α : Type*} (insertChildren : List α → α → α → List α) : Prop :=
  ∀ rest c₁ c₂ x, x ∈ insertChildren rest c₁ c₂ ↔ x = c₁ ∨ x = c₂ ∨ x ∈ rest
/-- Unfolded definition of `IsChildInserter`. -/
theorem isChildInserter_def {α : Type*} (insertChildren : List α → α → α → List α) :
    IsChildInserter insertChildren =
      (∀ rest c₁ c₂ x, x ∈ insertChildren rest c₁ c₂ ↔ x = c₁ ∨ x = c₂ ∨ x ∈ rest) := rfl
@[simp, grind =] theorem isChildInserter_iff {α : Type*}
    {insertChildren : List α → α → α → List α} :
    IsChildInserter insertChildren ↔
      ∀ rest c₁ c₂ x, x ∈ insertChildren rest c₁ c₂ ↔ x = c₁ ∨ x = c₂ ∨ x ∈ rest := Iff.rfl
/-- First child membership in `insertChildren rest c₁ c₂`. -/
theorem IsChildInserter.mem_left {α : Type*} {insertChildren : List α → α → α → List α}
    (h : IsChildInserter insertChildren) (rest : List α) (c₁ c₂ : α) :
    c₁ ∈ insertChildren rest c₁ c₂ := (h rest c₁ c₂ c₁).2 (Or.inl rfl)
/-- Second child membership in `insertChildren rest c₁ c₂`. -/
theorem IsChildInserter.mem_right {α : Type*} {insertChildren : List α → α → α → List α}
    (h : IsChildInserter insertChildren) (rest : List α) (c₁ c₂ : α) :
    c₂ ∈ insertChildren rest c₁ c₂ := (h rest c₁ c₂ c₂).2 (Or.inr (Or.inl rfl))
/-- Residual queue preservation under `insertChildren rest c₁ c₂`. -/
theorem IsChildInserter.mem_of_mem_rest {α : Type*} {insertChildren : List α → α → α → List α}
    (h : IsChildInserter insertChildren) {rest : List α} (c₁ c₂ : α) {x : α} (hx : x ∈ rest) :
    x ∈ insertChildren rest c₁ c₂ := (h rest c₁ c₂ x).2 (Or.inr (Or.inr hx))

/-- Depth-first child insertion prepending `c₁` and `c₂` onto `rest`. -/
def dfsInsertChildren {α : Type*} (rest : List α) (c₁ c₂ : α) : List α := c₁ :: c₂ :: rest
/-- Unfolded list-cons definition of `dfsInsertChildren`. -/
theorem dfsInsertChildren_def {α : Type*} (rest : List α) (c₁ c₂ : α) :
    dfsInsertChildren rest c₁ c₂ = c₁ :: c₂ :: rest := rfl
@[simp, grind =] theorem mem_dfsInsertChildren_iff {α : Type*} {rest : List α} {c₁ c₂ x : α} :
    x ∈ dfsInsertChildren rest c₁ c₂ ↔ x = c₁ ∨ x = c₂ ∨ x ∈ rest := by simp [dfsInsertChildren_def]
/-- `dfsInsertChildren` satisfies `IsChildInserter`. -/
theorem isChildInserter_dfsInsertChildren {α : Type*} : IsChildInserter (@dfsInsertChildren α) :=
  fun _ _ _ _ ↦ mem_dfsInsertChildren_iff

section ProblemSpecs
variable {ιₓ ιᵧ κ : Type*}

/-- Soundness specification for a local lower-bounding strategy: on every box `B`, `lowerBound B`
underestimates `(P.obj z.1 z.2 : EReal)` for every feasible `z ∈ B`. -/
def IsLowerBoundRule (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (lowerBound : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal) : Prop :=
  ∀ B z, z ∈ B → z ∈ P.feasibleSet → lowerBound B ≤ (P.obj z.1 z.2 : EReal)
/-- Unfolded definition of `IsLowerBoundRule`. -/
theorem isLowerBoundRule_def (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (lowerBound : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal) :
    IsLowerBoundRule P lowerBound =
      (∀ B z, z ∈ B → z ∈ P.feasibleSet → lowerBound B ≤ (P.obj z.1 z.2 : EReal)) := rfl
@[simp, grind =] theorem isLowerBoundRule_iff {P : MixedCategoricalProblem ιₓ ιᵧ κ}
    {lowerBound : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal} :
    IsLowerBoundRule P lowerBound ↔
      ∀ B z, z ∈ B → z ∈ P.feasibleSet → lowerBound B ≤ (P.obj z.1 z.2 : EReal) := Iff.rfl
/-- Constant `⊥` is a valid (vacuous) lower-bounding rule for every problem `P`. -/
theorem isLowerBoundRule_const_bot (P : MixedCategoricalProblem ιₓ ιᵧ κ) :
    IsLowerBoundRule P (fun _ ↦ ⊥) := fun _ _ _ _ ↦ bot_le
/-- Any unconstrained box range underestimator of `P.obj` satisfies `IsLowerBoundRule P`. -/
theorem isLowerBoundRule_of_forall_mem (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    {lowerBound : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal}
    (h : ∀ B z, z ∈ B → lowerBound B ≤ (P.obj z.1 z.2 : EReal)) :
    IsLowerBoundRule P lowerBound := fun B z hzB _ ↦ h B z hzB

/-- Dynamic filtering specification: for every incumbent `ub : EReal`, `filter ub` is a
Chabert--Jaulin contractor for `P.constraintSet ∩ P.cutoffSet ub ε`. -/
def IsDynamicFilterRule (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (filter : EReal → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Prop :=
  ∀ ub, IsContractor (P.constraintSet ∩ P.cutoffSet ub ε) (filter ub)
/-- Unfolded definition of `IsDynamicFilterRule`. -/
theorem isDynamicFilterRule_def (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    (filter : EReal → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    IsDynamicFilterRule P ε filter =
      (∀ ub, IsContractor (P.constraintSet ∩ P.cutoffSet ub ε) (filter ub)) := rfl
@[simp, grind =] theorem isDynamicFilterRule_iff {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {filter : EReal → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} :
    IsDynamicFilterRule P ε filter ↔
      ∀ ub, IsContractor (P.constraintSet ∩ P.cutoffSet ub ε) (filter ub) := Iff.rfl
/-- The identity filter `fun _ ↦ id` satisfies `IsDynamicFilterRule` for every `P` and `ε`. -/
theorem isDynamicFilterRule_const_id (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ) :
    IsDynamicFilterRule P ε (fun _ ↦ id) := fun _ ↦ isContractor_id _
/-- Sequential composition of two dynamic filters preserves `IsDynamicFilterRule`. -/
theorem IsDynamicFilterRule.comp {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {filter₁ filter₂ :
      EReal → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    (h₁ : IsDynamicFilterRule P ε filter₁) (h₂ : IsDynamicFilterRule P ε filter₂) :
    IsDynamicFilterRule P ε (fun ub ↦ filter₁ ub ∘ filter₂ ub) :=
  fun ub ↦ (h₁ ub).comp (h₂ ub)
/-- Combining a static constraint contractor `C` with a dynamic cutoff contractor `D ub` yields a
valid `IsDynamicFilterRule`. -/
theorem isDynamicFilterRule_of_constraint_and_cutoff {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
    {C : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    {D : EReal → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    (hC : IsContractor P.constraintSet C) (hD : ∀ ub, IsContractor (P.cutoffSet ub ε) (D ub)) :
    IsDynamicFilterRule P ε (fun ub ↦ D ub ∘ C) :=
  fun ub ↦ ((hD ub).mono_set inter_subset_right).comp (hC.mono_set inter_subset_left)

/-- Soundness specification for an incumbent upper-bounding strategy: `upperBound ub s ≤ ub` always
holds, and any strict improvement `upperBound ub s < ub` is realized by the objective value of an
actual feasible point `z ∈ P.feasibleSet`. -/
def IsUpperBoundRule (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (upperBound : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal) : Prop :=
  (∀ ub s, upperBound ub s ≤ ub) ∧
    (∀ ub s, upperBound ub s < ub →
      ∃ z ∈ P.feasibleSet, (P.obj z.1 z.2 : EReal) = upperBound ub s)
/-- Unfolded definition of `IsUpperBoundRule`. -/
theorem isUpperBoundRule_def (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (upperBound : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal) :
    IsUpperBoundRule P upperBound =
      ((∀ ub s, upperBound ub s ≤ ub) ∧
        (∀ ub s, upperBound ub s < ub →
          ∃ z ∈ P.feasibleSet, (P.obj z.1 z.2 : EReal) = upperBound ub s)) := rfl
@[simp, grind =] theorem isUpperBoundRule_iff {P : MixedCategoricalProblem ιₓ ιᵧ κ}
    {upperBound : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → EReal} :
    IsUpperBoundRule P upperBound ↔
      (∀ ub s, upperBound ub s ≤ ub) ∧
        (∀ ub s, upperBound ub s < ub →
          ∃ z ∈ P.feasibleSet, (P.obj z.1 z.2 : EReal) = upperBound ub s) := Iff.rfl
/-- Leaving the incumbent `ub` unchanged satisfies `IsUpperBoundRule P`. -/
theorem isUpperBoundRule_const (P : MixedCategoricalProblem ιₓ ιᵧ κ) :
    IsUpperBoundRule P (fun ub _ ↦ ub) :=
  ⟨fun _ _ ↦ le_rfl, fun _ _ hlt ↦ absurd hlt (lt_irrefl _)⟩

/-- Midpoint upper-bounding strategy: tests whether the coordinatewise midpoint of `s` is feasible
for `P`, and if so updates `ub` to `min ub (P.obj midX midY : EReal)`. -/
noncomputable def midpointUpperBound (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ub : EReal)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : EReal :=
  let midX := (⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩ : NonemptyInterval (ιₓ → ℝ)).boxMidpoint
  let midY := (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval (ιᵧ → ℝ)).boxMidpoint
  by classical exact if P.IsFeasible midX midY then min ub (P.obj midX midY : EReal) else ub
/-- Unfolded conditional definition of `midpointUpperBound`. -/
theorem midpointUpperBound_def (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ub : EReal)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    [Decidable (P.IsFeasible
      (⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩ : NonemptyInterval (ιₓ → ℝ)).boxMidpoint
      (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval (ιᵧ → ℝ)).boxMidpoint)] :
    midpointUpperBound P ub s =
      let midX := (⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩ : NonemptyInterval (ιₓ → ℝ)).boxMidpoint
      let midY := (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval (ιᵧ → ℝ)).boxMidpoint
      if P.IsFeasible midX midY then min ub (P.obj midX midY : EReal) else ub := by
  unfold midpointUpperBound; dsimp only; congr!

/-- `midpointUpperBound P` satisfies `IsUpperBoundRule P`. -/
theorem isUpperBoundRule_midpointUpperBound (P : MixedCategoricalProblem ιₓ ιᵧ κ) :
    IsUpperBoundRule P (midpointUpperBound P) := by
  classical
  refine ⟨fun ub s ↦ ?_, fun ub s hlt ↦ ?_⟩
  · rw [midpointUpperBound_def]; dsimp only; split_ifs; exacts [min_le_left _ _, le_rfl]
  · rw [midpointUpperBound_def] at hlt ⊢; dsimp only at hlt ⊢
    split_ifs at hlt ⊢ with hfeas
    · rcases le_total ub (P.obj _ _ : EReal) with hle | hle
      · rw [min_eq_left hle] at hlt; exact absurd hlt (lt_irrefl ub)
      · exact ⟨(_, _), hfeas, (min_eq_right hle).symm⟩
    · exact absurd hlt (lt_irrefl ub)

end ProblemSpecs

section BranchSpecs
variable {ιₓ ιᵧ : Type*}

/-- Exhaustive sub-box branching specification: both child boxes lie inside `s`, and their union
covers `s`. -/
def IsBranchRule
    (branch :
      NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) →
        Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Prop :=
  ∀ s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)),
    (branch s).1 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∧
      (branch s).2 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∧
      (s : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ⊆
        ((branch s).1 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∪
          ((branch s).2 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))
/-- Unfolded definition of `IsBranchRule`. -/
theorem isBranchRule_def
    (branch :
      NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) →
        Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    IsBranchRule branch =
      (∀ s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)),
        (branch s).1 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∧
          (branch s).2 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∧
          (s : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ⊆
            ((branch s).1 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∪
              ((branch s).2 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))) := rfl

section BranchElim
variable
  {branch :
    NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) →
      Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}

@[simp, grind =] theorem isBranchRule_iff :
    IsBranchRule branch ↔
      ∀ s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)),
        (branch s).1 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∧
          (branch s).2 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∧
          (s : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ⊆
            ((branch s).1 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∪
              ((branch s).2 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) := Iff.rfl
/-- First child inclusion for a branching rule. -/
theorem IsBranchRule.fst_le (h : IsBranchRule branch)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    (branch s).1 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) := (h s).1
/-- Second child inclusion for a branching rule. -/
theorem IsBranchRule.snd_le (h : IsBranchRule branch)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    (branch s).2 ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) := (h s).2.1
/-- Covering inclusion `(s : Set _) ⊆ (branch s).1 ∪ (branch s).2` for a branching rule. -/
theorem IsBranchRule.subset_union (h : IsBranchRule branch)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    (s : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ⊆
      ((branch s).1 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∪
        ((branch s).2 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) := (h s).2.2
/-- Exact set-partition identity `(branch s).1 ∪ (branch s).2 = s` for any `IsBranchRule`. -/
theorem IsBranchRule.coe_union_eq (h : IsBranchRule branch)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    ((branch s).1 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∪
        ((branch s).2 : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) =
      (s : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) :=
  Subset.antisymm
    (union_subset (Interval.coe_subset_coe.2 (h.fst_le s))
      (Interval.coe_subset_coe.2 (h.snd_le s)))
    (h.subset_union s)

end BranchElim

/-- Spatial bisection of a nonempty joint box along continuous variable coordinate `i : ιₓ`. -/
noncomputable def bisectContinuousCoord [DecidableEq ιₓ] (i : ιₓ)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
  let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
  (((sX.bisectCoord i).1 : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ)),
    ((sX.bisectCoord i).2 : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ)))
/-- Unfolded definition of `bisectContinuousCoord`. -/
theorem bisectContinuousCoord_def [DecidableEq ιₓ] (i : ιₓ)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    bisectContinuousCoord i s =
      let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
      let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
      (((sX.bisectCoord i).1 : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ)),
        ((sX.bisectCoord i).2 : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ))) := rfl

/-- `bisectContinuousCoord i` satisfies `IsBranchRule`. -/
theorem isBranchRule_bisectContinuousCoord [DecidableEq ιₓ] (i : ιₓ) :
    IsBranchRule (bisectContinuousCoord (ιᵧ := ιᵧ) i) := by
  intro s
  let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
  let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
  have hsprod : (sX : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ)) = s := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [bisectContinuousCoord_def, ← hsprod]; dsimp only
    exact Interval.prod_mono (Interval.coe_le_coe.2 (sX.bisectCoord_fst_le i)) le_rfl
  · rw [bisectContinuousCoord_def, ← hsprod]; dsimp only
    exact Interval.prod_mono (Interval.coe_le_coe.2 (sX.bisectCoord_snd_le i)) le_rfl
  · intro z hz
    have hzX : z.1 ∈ (sX : Set (ιₓ → ℝ)) := ⟨hz.1.1, hz.2.1⟩
    have hzY : z.2 ∈ (sY : Set (ιᵧ → ℝ)) := ⟨hz.1.2, hz.2.2⟩
    rw [← sX.coe_bisectCoord_union i] at hzX
    rw [bisectContinuousCoord_def]; dsimp only; rw [Interval.coe_prod, Interval.coe_prod]
    exact hzX.elim (fun h₁ ↦ Or.inl ⟨h₁, hzY⟩) (fun h₂ ↦ Or.inr ⟨h₂, hzY⟩)

/-- Spatial bisection of a nonempty joint box along categorical property coordinate `j : ιᵧ`. -/
noncomputable def bisectPropertyCoord [DecidableEq ιᵧ] (j : ιᵧ)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
  let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
  ((sX : Interval (ιₓ → ℝ)).prod ((sY.bisectCoord j).1 : Interval (ιᵧ → ℝ)),
    (sX : Interval (ιₓ → ℝ)).prod ((sY.bisectCoord j).2 : Interval (ιᵧ → ℝ)))
/-- Unfolded definition of `bisectPropertyCoord`. -/
theorem bisectPropertyCoord_def [DecidableEq ιᵧ] (j : ιᵧ)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    bisectPropertyCoord j s =
      let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
      let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
      ((sX : Interval (ιₓ → ℝ)).prod ((sY.bisectCoord j).1 : Interval (ιᵧ → ℝ)),
        (sX : Interval (ιₓ → ℝ)).prod ((sY.bisectCoord j).2 : Interval (ιᵧ → ℝ))) := rfl

/-- `bisectPropertyCoord j` satisfies `IsBranchRule`. -/
theorem isBranchRule_bisectPropertyCoord [DecidableEq ιᵧ] (j : ιᵧ) :
    IsBranchRule (bisectPropertyCoord (ιₓ := ιₓ) j) := by
  intro s
  let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
  let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
  have hsprod : (sX : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ)) = s := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [bisectPropertyCoord_def, ← hsprod]; dsimp only
    exact Interval.prod_mono le_rfl (Interval.coe_le_coe.2 (sY.bisectCoord_fst_le j))
  · rw [bisectPropertyCoord_def, ← hsprod]; dsimp only
    exact Interval.prod_mono le_rfl (Interval.coe_le_coe.2 (sY.bisectCoord_snd_le j))
  · intro z hz
    have hzX : z.1 ∈ (sX : Set (ιₓ → ℝ)) := ⟨hz.1.1, hz.2.1⟩
    have hzY : z.2 ∈ (sY : Set (ιᵧ → ℝ)) := ⟨hz.1.2, hz.2.2⟩
    rw [← sY.coe_bisectCoord_union j] at hzY
    rw [bisectPropertyCoord_def]; dsimp only; rw [Interval.coe_prod, Interval.coe_prod]
    exact hzY.elim (fun h₁ ↦ Or.inl ⟨hzX, h₁⟩) (fun h₂ ↦ Or.inr ⟨hzX, h₂⟩)

end BranchSpecs
end StrategySpecs

/-! ### Part 4: Concrete `Fin 1` / `Fin 2` non-vacuity and joint strategy witness -/

section NonVacuity

private def samplePropMap : Fin 2 → (Fin 2 → ℝ)
  | 0 => fun j ↦ if j = 0 then 1 else -1
  | 1 => fun j ↦ if j = 0 then 3 else 2

private def sampleDiscreteProblem : DiscreteCatalogProblem (Fin 1) (Fin 2) (Fin 1) (Fin 2) where
  boxX := ⟨⟨fun _ ↦ 0, fun _ ↦ 16⟩, fun _ ↦ by norm_num⟩
  boxY := ⟨⟨fun j ↦ if j = 0 then 0 else -10, fun j ↦ if j = 0 then 20 else 10⟩,
    fun j ↦ by fin_cases j <;> norm_num⟩
  obj := fun _ y ↦ y 0
  constr := fun x y _ ↦ x 0 - y 1 ^ 2 - 2 * y 0
  cLo := fun _ ↦ 0
  cHi := fun _ ↦ 0
  items := Finset.univ
  propMap := samplePropMap

private noncomputable def sampleStrategies (P : MixedCategoricalProblem (Fin 1) (Fin 2) (Fin 1)) :
    FrameworkStrategies (Fin 1) (Fin 2) where
  extract := dfsExtract
  lowerBound := Interval.recBotCoe ⊤ fun s ↦ (s.fst.2 0 : EReal)
  filter := fun _ ↦ id
  upperBound := midpointUpperBound P
  branch := bisectPropertyCoord 0
  insertChildren := dfsInsertChildren

private lemma sample_isDiscreteFeasible_zero :
    sampleDiscreteProblem.IsDiscreteFeasible (fun _ ↦ 3) 0 :=
  ⟨⟨fun _ ↦ by norm_num [sampleDiscreteProblem], fun _ ↦ by norm_num [sampleDiscreteProblem]⟩,
   ⟨fun j ↦ by fin_cases j <;> norm_num [sampleDiscreteProblem, samplePropMap],
    fun j ↦ by fin_cases j <;> norm_num [sampleDiscreteProblem, samplePropMap]⟩,
   fun _ ↦ by norm_num [sampleDiscreteProblem, samplePropMap], Finset.mem_univ 0⟩

private lemma sample_isGlobalMin_zero :
    sampleDiscreteProblem.toMixedProblem.IsGlobalMin (fun _ ↦ 3)
      (sampleDiscreteProblem.propMap 0) := by
  refine ⟨sampleDiscreteProblem.isDiscreteFeasible_imp_isFeasible sample_isDiscreteFeasible_zero,
    fun _ y' hy' ↦ ?_⟩
  obtain ⟨u, _, rfl⟩ := sampleDiscreteProblem.exists_isDiscreteFeasible_iff_isFeasible.2 hy'
  fin_cases u <;> norm_num [sampleDiscreteProblem, samplePropMap]

/-- Concrete `Fin 1` / `Fin 2` joint non-vacuity sanity check: `sampleDiscreteProblem` induces a
`MixedCategoricalProblem (Fin 1) (Fin 2) (Fin 1)` with achieved global minimum value `1`, strict
`clutch` contraction on `boxY`, and a concrete `FrameworkStrategies (Fin 1) (Fin 2)` bundle
simultaneously satisfying all six strategy specifications. -/
theorem mixedCategoricalProblem_fin1_fin2_witness :
    ∃ (D : DiscreteCatalogProblem (Fin 1) (Fin 2) (Fin 1) (Fin 2))
      (ops : FrameworkStrategies (Fin 1) (Fin 2))
      (xStar : Fin 1 → ℝ) (uStar : Fin 2),
      let P := D.toMixedProblem
      D.IsDiscreteFeasible xStar uStar ∧
      P.IsGlobalMin xStar (D.propMap uStar) ∧
      P.globalMinVal = ((1 : ℝ) : EReal) ∧
      clutch P.catalog P.boxY < (P.boxY : Interval (Fin 2 → ℝ)) ∧
      IsQueueExtractor ops.extract ∧
      IsChildInserter ops.insertChildren ∧
      IsLowerBoundRule P ops.lowerBound ∧
      IsDynamicFilterRule P (1 / 2) ops.filter ∧
      IsUpperBoundRule P ops.upperBound ∧
      IsBranchRule ops.branch := by
  classical
  let D := sampleDiscreteProblem
  let P := D.toMixedProblem
  refine ⟨D, sampleStrategies P, fun _ ↦ 3, 0, sample_isDiscreteFeasible_zero,
    sample_isGlobalMin_zero, ?_, ?_, isQueueExtractor_dfsExtract,
    isChildInserter_dfsInsertChildren, ?_, isDynamicFilterRule_const_id P (1 / 2),
    isUpperBoundRule_midpointUpperBound P, isBranchRule_bisectPropertyCoord 0⟩
  · rw [P.globalMinVal_eq_coe_of_isGlobalMin sample_isGlobalMin_zero]
    norm_num [P, D, sampleDiscreteProblem, samplePropMap]
  · rw [← Interval.coe_sSubset_coe, ssubset_iff_subset_ne]
    refine ⟨Interval.coe_subset_coe.2 (clutch_le P.catalog P.boxY), fun heq ↦ ?_⟩
    have hzero_mem : (0 : Fin 2 → ℝ) ∈ (P.boxY : Set (Fin 2 → ℝ)) :=
      ⟨fun j ↦ by fin_cases j <;> norm_num [P, D, sampleDiscreteProblem],
       fun j ↦ by fin_cases j <;> norm_num [P, D, sampleDiscreteProblem]⟩
    have hzero_clutch : (0 : Fin 2 → ℝ) ∈ (clutch P.catalog P.boxY : Set (Fin 2 → ℝ)) := by
      rwa [heq]
    have hle_tight : clutch P.catalog P.boxY ≤
        ((⟨⟨fun j ↦ if j = 0 then 1 else -10, fun j ↦ if j = 0 then 20 else 10⟩,
          fun j ↦ by fin_cases j <;> norm_num⟩ : NonemptyInterval (Fin 2 → ℝ)) :
          Interval (Fin 2 → ℝ)) := by
      refine finsetHullContractor_le_of_inter_subset fun y ⟨hyB, hyC⟩ ↦ ?_
      change y ∈ P.catalog at hyC
      rw [D.toMixedProblem_catalog, Finset.mem_image] at hyC
      obtain ⟨u, _, rfl⟩ := hyC
      refine ⟨fun j ↦ ?_, hyB.2⟩
      fin_cases u <;> fin_cases j <;> norm_num [D, sampleDiscreteProblem, samplePropMap]
    have h01 := (Interval.coe_subset_coe.2 hle_tight hzero_clutch).1 0
    norm_num at h01
  · refine isLowerBoundRule_of_forall_mem P fun B z hzB ↦ ?_
    cases B with
    | bot => cases hzB
    | coe _ => exact EReal.coe_le_coe_iff.2 (hzB.1.2 0)

end NonVacuity



end Papers.arxiv_2104_03652
