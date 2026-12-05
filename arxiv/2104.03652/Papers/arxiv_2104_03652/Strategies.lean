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

public import PaperLib.Optimization.IntervalContractor.Propagation
public import Papers.arxiv_2104_03652.StrategyRules

/-!
# Generic Strategies for Mixed Categorical Spatial Branch-and-Bound

Sum-indexed box equivalence (`intervalToSumBox`, `sumBoxToInterval`) and concrete strategy
realizations for exploration, lower bounding, incumbent upper bounding, and spatial branching
(`arXiv:2104.03652v5`, Section 3: `\label{sec:icp-framework}`,
Sections 3.1–3.4):

1. **Box bridge & exploration**: joint/sum box bijection (`intervalToSumBox`, `sumBoxToInterval`),
   contractor transfer (`isContractor_conj_sumBox`), BFS insertion (`bfsInsertChildren`), and
   priority extraction (`priorityExtract`).
2. **Lower bounding**: convex-relaxation / RLT (`convexRelaxationLowerBound`) and interval-expr
   (`intervalExprLowerBound`) bounds, with `intervalExprLowerBound_le_unconstrained_sInf` and
   `unconstrained_sInf_le_constrained_sInf`.
3. **Upper bounding and branching**: midpoint (`midpointUpperBound_pure_of_isFeasible`), candidate
   (`candidateUpperBound`), threshold (`thresholdUpperBound`), and catalog-instantiation
   (`catalogInstantiationBox`, `catalogMidpointUpperBound`) upper bounding; joint bisection
   (`bisectJointCoord`), round-robin (`roundRobinBranch`), largest-width (`largestWidthBranch`),
   Kearfott smear (`smearBranch`), and relaxation-error (`relaxationErrorBranch`) branching.

## Main declarations

- `nonemptyIntervalToSumBox`, `sumBoxToNonemptyInterval`, `intervalToSumBox`, `sumBoxToInterval`,
  `isContractor_conj_sumBox`, `bfsInsertChildren`, `isChildInserter_bfsInsertChildren`,
  `priorityExtract`, `isQueueExtractor_priorityExtract`, `convexRelaxationLowerBound`,
  `isLowerBoundRule_convexRelaxationLowerBound`, `intervalExprLowerBound`,
  `intervalExprLowerBound_le_unconstrained_sInf`, `unconstrained_sInf_le_constrained_sInf`,
  `isLowerBoundRule_intervalExprLowerBound`, `midpointUpperBound_pure_of_isFeasible`,
  `candidateUpperBound`, `isUpperBoundRule_candidateUpperBound`, `thresholdUpperBound`,
  `isUpperBoundRule_thresholdUpperBound`, `catalogInstantiationBox`, `catalogInstantiationBox_le`,
  `catalogInstantiationBox_catalog_feasible`, `catalogInstantiationBox_feasible_preservation`,
  `catalogMidpointUpperBound`, `isUpperBoundRule_catalogMidpointUpperBound`, `bisectJointCoord`,
  `roundRobinCoord`, `roundRobinCoord_add_right`, `exists_lt_roundRobinCoord_eq`,
  `roundRobinBranch`, `isBranchRule_roundRobinBranch`, `largestWidthCoord`, `largestWidthBranch`,
  `isBranchRule_largestWidthBranch`, `smearCoord`, `smearBranch`, `isBranchRule_smearBranch`,
  `relaxationErrorCoord`, `relaxationErrorCoord_le`, `relaxationErrorBranch`,
  `isBranchRule_relaxationErrorBranch`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`),
`\label{alg:framework}` (Sections 3.1–3.4): Section 3.1 (`bfsInsertChildren`, `priorityExtract`),
Algorithm 2 & Section 3.2 (`midpointUpperBound_pure_of_isFeasible`, `candidateUpperBound`,
`thresholdUpperBound`, `catalogInstantiationBox`, `catalogMidpointUpperBound`), Section 3.3
(`bisectJointCoord`, `roundRobinBranch`, `largestWidthBranch`, `smearBranch`,
`relaxationErrorCoord`, `relaxationErrorBranch`), Section 3.4 (`intervalToSumBox`,
`sumBoxToInterval`, `convexRelaxationLowerBound`, `intervalExprLowerBound`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

/-! ### Part 1: Bridge between product boxes `(ιₓ → ℝ) × (ιᵧ → ℝ)` and sum-indexed boxes -/

section SumBoxBridge
variable {ιₓ ιᵧ : Type*}

/-- Translates a nonempty joint box `s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))` into a nonempty
sum-indexed box in `NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)`. -/
def nonemptyIntervalToSumBox (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ) :=
  ⟨⟨Sum.elim s.fst.1 s.fst.2, Sum.elim s.snd.1 s.snd.2⟩,
    fun k ↦ match k with | Sum.inl i => s.fst_le_snd.1 i | Sum.inr j => s.fst_le_snd.2 j⟩

/-- Unfolded endpoint construction of `nonemptyIntervalToSumBox`. -/
theorem nonemptyIntervalToSumBox_def (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    nonemptyIntervalToSumBox s =
      ⟨⟨Sum.elim s.fst.1 s.fst.2, Sum.elim s.snd.1 s.snd.2⟩,
        fun k ↦ match k with | Sum.inl i => s.fst_le_snd.1 i | Sum.inr j => s.fst_le_snd.2 j⟩ :=
  rfl

@[simp] theorem fst_nonemptyIntervalToSumBox (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    (nonemptyIntervalToSumBox s).fst = Sum.elim s.fst.1 s.fst.2 := rfl
@[simp] theorem snd_nonemptyIntervalToSumBox (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    (nonemptyIntervalToSumBox s).snd = Sum.elim s.snd.1 s.snd.2 := rfl

/-- Translates a nonempty sum-indexed box `s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)` back into a
nonempty joint product box in `NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))`. -/
def sumBoxToNonemptyInterval (s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)) :
    NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  ⟨⟨(fun i ↦ s.fst (Sum.inl i), fun j ↦ s.fst (Sum.inr j)),
      (fun i ↦ s.snd (Sum.inl i), fun j ↦ s.snd (Sum.inr j))⟩,
    ⟨fun i ↦ s.fst_le_snd (Sum.inl i), fun j ↦ s.fst_le_snd (Sum.inr j)⟩⟩

/-- Unfolded endpoint construction of `sumBoxToNonemptyInterval`. -/
theorem sumBoxToNonemptyInterval_def (s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)) :
    sumBoxToNonemptyInterval s =
      ⟨⟨(fun i ↦ s.fst (Sum.inl i), fun j ↦ s.fst (Sum.inr j)),
          (fun i ↦ s.snd (Sum.inl i), fun j ↦ s.snd (Sum.inr j))⟩,
        ⟨fun i ↦ s.fst_le_snd (Sum.inl i), fun j ↦ s.fst_le_snd (Sum.inr j)⟩⟩ :=
  rfl

@[simp] theorem fst_sumBoxToNonemptyInterval (s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)) :
    (sumBoxToNonemptyInterval s).fst =
      (fun i ↦ s.fst (Sum.inl i), fun j ↦ s.fst (Sum.inr j)) := rfl
@[simp] theorem snd_sumBoxToNonemptyInterval (s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)) :
    (sumBoxToNonemptyInterval s).snd =
      (fun i ↦ s.snd (Sum.inl i), fun j ↦ s.snd (Sum.inr j)) := rfl
@[simp] theorem sumBoxToNonemptyInterval_nonemptyIntervalToSumBox
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    sumBoxToNonemptyInterval (nonemptyIntervalToSumBox s) = s := by ext <;> rfl
@[simp] theorem nonemptyIntervalToSumBox_sumBoxToNonemptyInterval
    (s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)) :
    nonemptyIntervalToSumBox (sumBoxToNonemptyInterval s) = s := by
  ext k
  · cases k <;> rfl
  · cases k <;> rfl

@[simp, grind =] theorem mem_nonemptyIntervalToSumBox_iff
    {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {w : ιₓ ⊕ ιᵧ → ℝ} :
    w ∈ nonemptyIntervalToSumBox s ↔ (fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr j)) ∈ s := by
  refine ⟨fun ⟨hl, hu⟩ ↦ ⟨⟨fun i ↦ hl (Sum.inl i), fun j ↦ hl (Sum.inr j)⟩,
      ⟨fun i ↦ hu (Sum.inl i), fun j ↦ hu (Sum.inr j)⟩⟩, fun ⟨hl, hu⟩ ↦ ⟨?_, ?_⟩⟩
  · intro k; cases k with | inl i => exact hl.1 i | inr j => exact hl.2 j
  · intro k; cases k with | inl i => exact hu.1 i | inr j => exact hu.2 j

@[simp, grind =] theorem mem_sumBoxToNonemptyInterval_iff
    {s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)} {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} :
    z ∈ sumBoxToNonemptyInterval s ↔ Sum.elim z.1 z.2 ∈ s := by
  refine ⟨fun ⟨hl, hu⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨hl, hu⟩ ↦ ⟨⟨fun i ↦ hl (Sum.inl i), fun j ↦ hl (Sum.inr j)⟩,
        ⟨fun i ↦ hu (Sum.inl i), fun j ↦ hu (Sum.inr j)⟩⟩⟩
  · intro k; cases k with | inl i => exact hl.1 i | inr j => exact hl.2 j
  · intro k; cases k with | inl i => exact hu.1 i | inr j => exact hu.2 j

/-- Translates a joint interval box `B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))` into an interval box on
sum-indexed variables `ιₓ ⊕ ιᵧ → ℝ`. -/
def intervalToSumBox (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Interval (ιₓ ⊕ ιᵧ → ℝ) :=
  Interval.recBotCoe ⊥ (fun s ↦ (nonemptyIntervalToSumBox s : Interval (ιₓ ⊕ ιᵧ → ℝ))) B

/-- Unfolded `Interval.recBotCoe` definition of `intervalToSumBox`. -/
theorem intervalToSumBox_def (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    intervalToSumBox B =
      Interval.recBotCoe ⊥ (fun s ↦ (nonemptyIntervalToSumBox s : Interval (ιₓ ⊕ ιᵧ → ℝ))) B :=
  rfl

@[simp] theorem intervalToSumBox_bot :
    intervalToSumBox (⊥ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) = ⊥ := rfl
@[simp] theorem intervalToSumBox_coe (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    intervalToSumBox (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) =
      (nonemptyIntervalToSumBox s : Interval (ιₓ ⊕ ιᵧ → ℝ)) := rfl

/-- Translates a sum-indexed interval box `B : Interval (ιₓ ⊕ ιᵧ → ℝ)` back into a joint product
box in `Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))`. -/
def sumBoxToInterval (B : Interval (ιₓ ⊕ ιᵧ → ℝ)) : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  Interval.recBotCoe ⊥ (fun s ↦ (sumBoxToNonemptyInterval s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))) B

/-- Unfolded `Interval.recBotCoe` definition of `sumBoxToInterval`. -/
theorem sumBoxToInterval_def (B : Interval (ιₓ ⊕ ιᵧ → ℝ)) :
    sumBoxToInterval B =
      Interval.recBotCoe ⊥
        (fun s ↦ (sumBoxToNonemptyInterval s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))) B := rfl

@[simp] theorem sumBoxToInterval_bot :
    sumBoxToInterval (⊥ : Interval (ιₓ ⊕ ιᵧ → ℝ)) = ⊥ := rfl
@[simp] theorem sumBoxToInterval_coe (s : NonemptyInterval (ιₓ ⊕ ιᵧ → ℝ)) :
    sumBoxToInterval (s : Interval (ιₓ ⊕ ιᵧ → ℝ)) =
      (sumBoxToNonemptyInterval s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) := rfl
@[simp] theorem sumBoxToInterval_intervalToSumBox (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    sumBoxToInterval (intervalToSumBox B) = B := by cases B with | bot => rfl | coe s => simp
@[simp] theorem intervalToSumBox_sumBoxToInterval (B : Interval (ιₓ ⊕ ιᵧ → ℝ)) :
    intervalToSumBox (sumBoxToInterval B) = B := by cases B with | bot => rfl | coe s => simp
@[simp] theorem intervalToSumBox_eq_bot_iff {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} :
    intervalToSumBox B = ⊥ ↔ B = ⊥ := by
  cases B with | bot => simp | coe s => exact iff_of_false WithBot.coe_ne_bot WithBot.coe_ne_bot
@[simp] theorem sumBoxToInterval_eq_bot_iff {B : Interval (ιₓ ⊕ ιᵧ → ℝ)} :
    sumBoxToInterval B = ⊥ ↔ B = ⊥ := by
  cases B with | bot => simp | coe s => exact iff_of_false WithBot.coe_ne_bot WithBot.coe_ne_bot

/-- Order-preservation equivalence for `intervalToSumBox`. -/
theorem intervalToSumBox_le_iff {B₁ B₂ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} :
    intervalToSumBox B₁ ≤ intervalToSumBox B₂ ↔ B₁ ≤ B₂ := by
  cases B₁ with
  | bot => simp
  | coe s₁ => cases B₂ with
    | bot => exact iff_of_false (WithBot.not_coe_le_bot _) (WithBot.not_coe_le_bot _)
    | coe s₂ =>
      simp only [intervalToSumBox_coe, Interval.coe_le_coe]
      refine ⟨fun ⟨hl, hu⟩ ↦ ⟨⟨fun i ↦ hl (Sum.inl i), fun j ↦ hl (Sum.inr j)⟩,
          ⟨fun i ↦ hu (Sum.inl i), fun j ↦ hu (Sum.inr j)⟩⟩, fun ⟨hl, hu⟩ ↦ ⟨?_, ?_⟩⟩
      · intro k; cases k with | inl i => exact hl.1 i | inr j => exact hl.2 j
      · intro k; cases k with | inl i => exact hu.1 i | inr j => exact hu.2 j

/-- Galois-adjoint order correspondence between `sumBoxToInterval` and `intervalToSumBox`. -/
theorem sumBoxToInterval_le_iff_le_intervalToSumBox {B₁ : Interval (ιₓ ⊕ ιᵧ → ℝ)}
    {B₂ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} :
    sumBoxToInterval B₁ ≤ B₂ ↔ B₁ ≤ intervalToSumBox B₂ := by
  rw [← intervalToSumBox_le_iff, intervalToSumBox_sumBoxToInterval]

/-- Membership equivalence for `intervalToSumBox`. -/
theorem mem_intervalToSumBox_iff {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {w : ιₓ ⊕ ιᵧ → ℝ} :
    w ∈ intervalToSumBox B ↔ (fun i ↦ w (Sum.inl i), fun j ↦ w (Sum.inr j)) ∈ B := by
  cases B with | bot => rfl | coe s => exact mem_nonemptyIntervalToSumBox_iff

@[simp, grind =] theorem sum_elim_mem_intervalToSumBox_iff {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    {x : ιₓ → ℝ} {y : ιᵧ → ℝ} : Sum.elim x y ∈ intervalToSumBox B ↔ (x, y) ∈ B := by
  rw [mem_intervalToSumBox_iff]; rfl

@[simp, grind =] theorem mem_sumBoxToInterval_iff {B : Interval (ιₓ ⊕ ιᵧ → ℝ)}
    {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} : z ∈ sumBoxToInterval B ↔ Sum.elim z.1 z.2 ∈ B := by
  cases B with | bot => rfl | coe s => exact mem_sumBoxToNonemptyInterval_iff

/-- Conjugating a contractor `C` on `ιₓ ⊕ ιᵧ → ℝ` by `intervalToSumBox` and `sumBoxToInterval`
yields a contractor on `(ιₓ → ℝ) × (ιᵧ → ℝ)` for `{z | Sum.elim z.1 z.2 ∈ S}`. -/
theorem isContractor_conj_sumBox {S : Set (ιₓ ⊕ ιᵧ → ℝ)}
    {C : Interval (ιₓ ⊕ ιᵧ → ℝ) → Interval (ιₓ ⊕ ιᵧ → ℝ)} (hC : IsContractor S C) :
    IsContractor {z : (ιₓ → ℝ) × (ιᵧ → ℝ) | Sum.elim z.1 z.2 ∈ S}
      (fun B ↦ sumBoxToInterval (C (intervalToSumBox B))) := by
  refine ⟨fun B ↦ sumBoxToInterval_le_iff_le_intervalToSumBox.2 (hC.le _), fun B z hz ↦ ?_⟩
  rw [SetLike.mem_coe, mem_sumBoxToInterval_iff]
  exact hC.mem_of_mem (sum_elim_mem_intervalToSumBox_iff.2 hz.1) hz.2

end SumBoxBridge

/-! ### Part 2: Concrete generic strategies -/

section Exploration

/-- Breadth-first child insertion appending `[c₁, c₂]` to the back of the residual queue `rest`. -/
def bfsInsertChildren {α : Type*} (rest : List α) (c₁ c₂ : α) : List α := rest ++ [c₁, c₂]

/-- Unfolded append definition of `bfsInsertChildren`. -/
theorem bfsInsertChildren_def {α : Type*} (rest : List α) (c₁ c₂ : α) :
    bfsInsertChildren rest c₁ c₂ = rest ++ [c₁, c₂] := rfl

@[simp, grind =] theorem mem_bfsInsertChildren_iff {α : Type*} {rest : List α} {c₁ c₂ x : α} :
    x ∈ bfsInsertChildren rest c₁ c₂ ↔ x = c₁ ∨ x = c₂ ∨ x ∈ rest := by
  simp only [bfsInsertChildren_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  tauto

/-- `bfsInsertChildren` satisfies `IsChildInserter`. -/
theorem isChildInserter_bfsInsertChildren {α : Type*} :
    IsChildInserter (@bfsInsertChildren α) := fun _ _ _ _ ↦ mem_bfsInsertChildren_iff

/-- Priority-queue root extraction: returns `none` on `[]`, and on a nonempty list `L` selects an
element `item` maximizing `prio : α → ℝ` and removes one occurrence (`L.erase item`). Applicable to
best-first (`-lb`), DFS, BFS, MaxDist, and binary-heap root extraction. -/
noncomputable def priorityExtract {α : Type*} (prio : α → ℝ) (L : List α) :
    Option (α × List α) := by
  classical
  exact match L.argmax prio with
  | none => none
  | some item => some (item, L.erase item)

@[simp] theorem priorityExtract_nil {α : Type*} (prio : α → ℝ) :
    priorityExtract prio [] = none := by classical simp [priorityExtract]

@[simp] theorem priorityExtract_eq_none_iff {α : Type*} (prio : α → ℝ) (L : List α) :
    priorityExtract prio L = none ↔ L = [] := by
  classical
  unfold priorityExtract
  cases h : L.argmax prio with
  | none => simp [List.argmax_eq_none.1 h]
  | some item => simp [List.ne_nil_of_mem (List.argmax_mem (Option.mem_def.2 h))]

private lemma priorityExtract_eq_some_aux {α : Type*} {prio : α → ℝ} {L : List α} {item : α}
    {rest : List α} (h : priorityExtract prio L = some (item, rest)) :
    item ∈ L ∧ (∀ x ∈ L, prio x ≤ prio item) ∧
      rest = (let _ := Classical.decEq α; L.erase item) := by
  classical
  unfold priorityExtract at h
  rcases harg : L.argmax prio with _ | m
  · rw [harg] at h; cases h
  · rw [harg] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.argmax_mem (Option.mem_def.2 harg),
      fun x hx ↦ List.le_of_mem_argmax hx (Option.mem_def.2 harg), rfl⟩

/-- Any extracted element `item` of `priorityExtract prio L` belongs to `L`. -/
theorem priorityExtract_mem_of_eq_some {α : Type*} {prio : α → ℝ} {L : List α} {item : α}
    {rest : List α} (h : priorityExtract prio L = some (item, rest)) : item ∈ L :=
  (priorityExtract_eq_some_aux h).1

/-- Maximum-priority guarantee: every element `x ∈ L` satisfies `prio x ≤ prio item` for the
element `item` extracted by `priorityExtract prio L`. -/
theorem le_prio_of_priorityExtract_eq_some {α : Type*} {prio : α → ℝ} {L : List α} {item : α}
    {rest : List α} (h : priorityExtract prio L = some (item, rest)) {x : α} (hx : x ∈ L) :
    prio x ≤ prio item :=
  (priorityExtract_eq_some_aux h).2.1 x hx

/-- The residual list returned by `priorityExtract prio L = some (item, rest)` equals
`L.erase item`. -/
theorem priorityExtract_rest_eq_erase {α : Type*} [DecidableEq α] {prio : α → ℝ} {L : List α}
    {item : α} {rest : List α} (h : priorityExtract prio L = some (item, rest)) :
    rest = L.erase item := by
  rw [(priorityExtract_eq_some_aux h).2.2]
  exact congrArg (fun d ↦ @List.erase α (@instBEqOfDecidableEq α d) L item)
    (Subsingleton.elim _ _)

/-- Permutation conservation for `priorityExtract prio L = some (item, rest)`:
`L.Perm (item :: rest)`. -/
theorem priorityExtract_perm_of_eq_some {α : Type*} {prio : α → ℝ} {L : List α} {item : α}
    {rest : List α} (h : priorityExtract prio L = some (item, rest)) : L.Perm (item :: rest) := by
  classical
  rw [priorityExtract_rest_eq_erase h]
  exact List.perm_cons_erase (priorityExtract_mem_of_eq_some h)

/-- `priorityExtract prio` satisfies `IsQueueExtractor` for every `prio : α → ℝ`. -/
theorem isQueueExtractor_priorityExtract {α : Type*} (prio : α → ℝ) :
    IsQueueExtractor (priorityExtract prio) := by
  refine ⟨priorityExtract_eq_none_iff prio,
    fun _ _ _ h _ ↦ (priorityExtract_perm_of_eq_some h).mem_iff.trans List.mem_cons⟩

end Exploration

section LowerBounding
variable {ιₓ ιᵧ κ : Type*}

/-- Convex-relaxation / RLT lower-bounding rule returning `sInf` of `(fRel z.1 z.2 : EReal)`
over a relaxation domain `R B`. -/
noncomputable def convexRelaxationLowerBound
    (R : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    (fRel : (ιₓ → ℝ) → (ιᵧ → ℝ) → ℝ) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : EReal :=
  sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ (fRel z.1 z.2 : EReal)) '' R B)

/-- Unfolded `sInf` definition of `convexRelaxationLowerBound`. -/
theorem convexRelaxationLowerBound_def
    (R : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    (fRel : (ιₓ → ℝ) → (ιᵧ → ℝ) → ℝ) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    convexRelaxationLowerBound R fRel B =
      sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ (fRel z.1 z.2 : EReal)) '' R B) := rfl

/-- When the relaxation domain `R B` is empty, `convexRelaxationLowerBound R fRel B = ⊤`. -/
theorem convexRelaxationLowerBound_of_eq_empty
    {R : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    (fRel : (ιₓ → ℝ) → (ιᵧ → ℝ) → ℝ) {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} (hemp : R B = ∅) :
    convexRelaxationLowerBound R fRel B = ⊤ := by
  rw [convexRelaxationLowerBound_def, hemp, image_empty, sInf_empty]

/-- Soundness of `convexRelaxationLowerBound`: if `R B` outer-approximates
`(B : Set _) ∩ P.feasibleSet` and `fRel` underestimates `P.obj` on `(B : Set _) ∩ P.feasibleSet`,
then `convexRelaxationLowerBound R fRel` satisfies `IsLowerBoundRule P`. -/
theorem isLowerBoundRule_convexRelaxationLowerBound (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    {R : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    {fRel : (ιₓ → ℝ) → (ιᵧ → ℝ) → ℝ}
    (hR : ∀ B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)),
      (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet ⊆ R B)
    (hf : ∀ B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)),
      ∀ z ∈ (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet, fRel z.1 z.2 ≤ P.obj z.1 z.2) :
    IsLowerBoundRule P (convexRelaxationLowerBound R fRel) := by
  intro B z hzB hzF
  have hzmem : z ∈ (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet := ⟨hzB, hzF⟩
  have hle : convexRelaxationLowerBound R fRel B ≤ (fRel z.1 z.2 : EReal) :=
    sInf_le ⟨z, hR B hzmem, rfl⟩
  exact hle.trans (EReal.coe_le_coe_iff.2 (hf B z hzmem))

/-- Interval-arithmetic objective lower bound evaluating `eObj.evalInterval` over `B` (`⊤` on
`⊥`, `↑I.fst` when `eObj.evalInterval ... = ↑I`, and `⊥` if the interval evaluation returns `⊥`). -/
noncomputable def intervalExprLowerBound (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : EReal :=
  Interval.recBotCoe ⊤
    (fun s ↦ Interval.recBotCoe ⊥ (fun I ↦ (I.fst : EReal))
      (eObj.evalInterval (intervalToSumBox (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))).coord))
    B

/-- Unfolded `Interval.recBotCoe` definition of `intervalExprLowerBound`. -/
theorem intervalExprLowerBound_def (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    intervalExprLowerBound eObj B = Interval.recBotCoe ⊤
      (fun s ↦ Interval.recBotCoe ⊥ (fun I ↦ (I.fst : EReal))
        (eObj.evalInterval (intervalToSumBox (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))).coord))
      B := rfl

@[simp] theorem intervalExprLowerBound_bot (eObj : IntervalExpr (ιₓ ⊕ ιᵧ)) :
    intervalExprLowerBound eObj (⊥ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) = ⊤ := rfl

/-- Evaluation of `intervalExprLowerBound` on a coerced nonempty box `s`. -/
theorem intervalExprLowerBound_coe (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    intervalExprLowerBound eObj (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) =
      Interval.recBotCoe ⊥ (fun I ↦ (I.fst : EReal))
        (eObj.evalInterval (intervalToSumBox (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))).coord) := rfl

/-- Fundamental enclosure bound: for every `z ∈ B`, `intervalExprLowerBound eObj B` underestimates
`(eObj.eval (Sum.elim z.1 z.2) : EReal)`. -/
theorem intervalExprLowerBound_le_eval_of_mem (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    {B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} (hz : z ∈ B) :
    intervalExprLowerBound eObj B ≤ (eObj.eval (Sum.elim z.1 z.2) : EReal) := by
  cases B with
  | bot => cases hz
  | coe s =>
    have hcoord : ∀ v, Sum.elim z.1 z.2 v ∈
        (intervalToSumBox (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))).coord v :=
      fun v ↦ Interval.mem_coord_of_mem (sum_elim_mem_intervalToSumBox_iff.2 hz) v
    have hev := eObj.mem_evalInterval hcoord
    rw [intervalExprLowerBound_coe]
    cases heval : eObj.evalInterval
        (intervalToSumBox (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))).coord with
    | bot => exact bot_le
    | coe I => rw [heval] at hev; exact EReal.coe_le_coe_iff.2 hev.1

/-- Comparison between unconstrained interval objective evaluation and unconstrained box infimum:
whenever `eObj` represents `P.obj`, `intervalExprLowerBound eObj B` is at most the unconstrained
extended-real infimum of `P.obj` over `(B : Set _)`. -/
theorem intervalExprLowerBound_le_unconstrained_sInf (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    {eObj : IntervalExpr (ιₓ ⊕ ιᵧ)} (heObj : ∀ x y, eObj.eval (Sum.elim x y) = P.obj x y)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    intervalExprLowerBound eObj B ≤
      sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ (P.obj z.1 z.2 : EReal)) ''
        (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))) := by
  refine le_sInf ?_
  rintro _ ⟨z, hz, rfl⟩
  dsimp only; rw [← heObj z.1 z.2]
  exact intervalExprLowerBound_le_eval_of_mem eObj hz

/-- The unconstrained box infimum of `P.obj` over `B` always underestimates the constrained box
infimum over `(B : Set _) ∩ P.feasibleSet`. -/
theorem unconstrained_sInf_le_constrained_sInf (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ (P.obj z.1 z.2 : EReal)) ''
        (B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))) ≤
      sInf ((fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ (P.obj z.1 z.2 : EReal)) ''
        ((B : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet)) :=
  sInf_le_sInf (image_mono inter_subset_left)

/-- Soundness of `intervalExprLowerBound`: whenever `eObj` represents `P.obj`,
`intervalExprLowerBound eObj` satisfies `IsLowerBoundRule P`. -/
theorem isLowerBoundRule_intervalExprLowerBound (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    {eObj : IntervalExpr (ιₓ ⊕ ιᵧ)} (heObj : ∀ x y, eObj.eval (Sum.elim x y) = P.obj x y) :
    IsLowerBoundRule P (intervalExprLowerBound eObj) :=
  isLowerBoundRule_of_forall_mem P fun _ z hz ↦ by
    rw [← heObj z.1 z.2]; exact intervalExprLowerBound_le_eval_of_mem eObj hz

end LowerBounding


section UpperBoundingAndBranching
variable {ιₓ ιᵧ κ : Type*}

/-- On a feasible singleton box `NonemptyInterval.pure z`, `midpointUpperBound P ub` evaluates to
`min ub (P.obj z.1 z.2 : EReal)`. -/
theorem midpointUpperBound_pure_of_isFeasible (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (ub : EReal) {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} (hz : P.IsFeasible z.1 z.2) :
    midpointUpperBound P ub (NonemptyInterval.pure z) = min ub (P.obj z.1 z.2 : EReal) := by
  classical
  rw [midpointUpperBound_def]
  have hmidX : (⟨⟨(NonemptyInterval.pure z).fst.1, (NonemptyInterval.pure z).snd.1⟩,
      (NonemptyInterval.pure z).fst_le_snd.1⟩ : NonemptyInterval (ιₓ → ℝ)).boxMidpoint = z.1 :=
    NonemptyInterval.boxMidpoint_pure z.1
  have hmidY : (⟨⟨(NonemptyInterval.pure z).fst.2, (NonemptyInterval.pure z).snd.2⟩,
      (NonemptyInterval.pure z).fst_le_snd.2⟩ : NonemptyInterval (ιᵧ → ℝ)).boxMidpoint = z.2 :=
    NonemptyInterval.boxMidpoint_pure z.2
  dsimp only; rw [hmidX, hmidY]; exact ite_eq_left hz

/-- Candidate-point upper-bounding rule (covering integrated local-search or heuristic candidate
evaluators): checks whether `cand s ∈ P.feasibleSet`, and if so tightens `ub` to
`min ub (P.obj (cand s).1 (cand s).2 : EReal)`. -/
noncomputable def candidateUpperBound (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ))
    (ub : EReal) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : EReal := by
  classical
  let z := cand s
  exact if z ∈ P.feasibleSet then min ub (P.obj z.1 z.2 : EReal) else ub

/-- Unfolded conditional definition of `candidateUpperBound`. -/
theorem candidateUpperBound_def (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ))
    (ub : EReal) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    [Decidable (cand s ∈ P.feasibleSet)] :
    candidateUpperBound P cand ub s =
      if cand s ∈ P.feasibleSet then min ub (P.obj (cand s).1 (cand s).2 : EReal) else ub := by
  unfold candidateUpperBound; dsimp only; congr!

/-- When `cand s ∈ P.feasibleSet`, `candidateUpperBound P cand ub s` evaluates to
`min ub (P.obj (cand s).1 (cand s).2 : EReal)`. -/
theorem candidateUpperBound_of_mem {P : MixedCategoricalProblem ιₓ ιᵧ κ}
    {cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ)}
    (ub : EReal) {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))} (hz : cand s ∈ P.feasibleSet) :
    candidateUpperBound P cand ub s = min ub (P.obj (cand s).1 (cand s).2 : EReal) := by
  classical rw [candidateUpperBound_def, ite_eq_left hz]

/-- When `cand s ∉ P.feasibleSet`, `candidateUpperBound P cand ub s` leaves `ub` unchanged. -/
theorem candidateUpperBound_of_notMem {P : MixedCategoricalProblem ιₓ ιᵧ κ}
    {cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ)}
    (ub : EReal) {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))} (hz : cand s ∉ P.feasibleSet) :
    candidateUpperBound P cand ub s = ub := by
  classical rw [candidateUpperBound_def, ite_eq_right hz]

/-- `candidateUpperBound P cand` satisfies `IsUpperBoundRule P` for every candidate map `cand`. -/
theorem isUpperBoundRule_candidateUpperBound (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    (cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ)) :
    IsUpperBoundRule P (candidateUpperBound P cand) := by
  refine ⟨fun ub s ↦ ?_, fun ub s hlt ↦ ?_⟩
  · by_cases hz : cand s ∈ P.feasibleSet
    · rw [candidateUpperBound_of_mem ub hz]; exact min_le_left _ _
    · rw [candidateUpperBound_of_notMem ub hz]
  · by_cases hz : cand s ∈ P.feasibleSet
    · rw [candidateUpperBound_of_mem ub hz] at hlt ⊢
      rcases le_total ub (P.obj (cand s).1 (cand s).2 : EReal) with hle | hle
      · rw [min_eq_left hle] at hlt; exact absurd hlt (lt_irrefl ub)
      · exact ⟨cand s, hz, (min_eq_right hle).symm⟩
    · rw [candidateUpperBound_of_notMem ub hz] at hlt; exact absurd hlt (lt_irrefl ub)

/-- Spatial bisection of a nonempty joint box `s` along a combined continuous-or-property
coordinate `j : ιₓ ⊕ ιᵧ`. -/
noncomputable def bisectJointCoord [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (j : ιₓ ⊕ ιᵧ) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  Sum.elim (fun i ↦ bisectContinuousCoord i s) (fun k ↦ bisectPropertyCoord k s) j

/-- Unfolded sum-elimination definition of `bisectJointCoord`. -/
theorem bisectJointCoord_def [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (j : ιₓ ⊕ ιᵧ) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    bisectJointCoord j s =
      Sum.elim (fun i ↦ bisectContinuousCoord i s) (fun k ↦ bisectPropertyCoord k s) j := rfl

/-- `bisectJointCoord j` satisfies `IsBranchRule` for every combined coordinate `j : ιₓ ⊕ ιᵧ`. -/
theorem isBranchRule_bisectJointCoord [DecidableEq ιₓ] [DecidableEq ιᵧ] (j : ιₓ ⊕ ιᵧ) :
    IsBranchRule (bisectJointCoord (ιₓ := ιₓ) (ιᵧ := ιᵧ) j) := by
  cases j with
  | inl i => exact isBranchRule_bisectContinuousCoord i
  | inr k => exact isBranchRule_bisectPropertyCoord k

/-- Round-robin coordinate selection cycling modulo `n` along a variable ordering
`order : Fin n → ιₓ ⊕ ιᵧ` at step `step : ℕ`. -/
def roundRobinCoord {n : ℕ} [NeZero n] (order : Fin n → ιₓ ⊕ ιᵧ) (step : ℕ) : ιₓ ⊕ ιᵧ :=
  order ⟨step % n, Nat.mod_lt step (NeZero.pos n)⟩

/-- Unfolded modular-index definition of `roundRobinCoord`. -/
theorem roundRobinCoord_def {n : ℕ} [NeZero n] (order : Fin n → ιₓ ⊕ ιᵧ) (step : ℕ) :
    roundRobinCoord order step = order ⟨step % n, Nat.mod_lt step (NeZero.pos n)⟩ := rfl

/-- Periodicity of `roundRobinCoord` with period `n`. -/
@[simp] theorem roundRobinCoord_add_right {n : ℕ} [NeZero n] (order : Fin n → ιₓ ⊕ ιᵧ)
    (step : ℕ) : roundRobinCoord order (step + n) = roundRobinCoord order step := by
  simp [roundRobinCoord_def, Nat.add_mod_right]

/-- Window exhaustiveness of round-robin selection: for any surjective schedule
`order : Fin n → ιₓ ⊕ ιᵧ` and starting index `base`, every coordinate `j : ιₓ ⊕ ιᵧ` is selected
within the next `n` steps. -/
theorem exists_lt_roundRobinCoord_eq {n : ℕ} [NeZero n] {order : Fin n → ιₓ ⊕ ιᵧ}
    (hsurj : Surjective order) (base : ℕ) (j : ιₓ ⊕ ιᵧ) :
    ∃ k < n, roundRobinCoord order (base + k) = j := by
  obtain ⟨i, rfl⟩ := hsurj j
  have hn : 0 < n := NeZero.pos n
  have hmod : base % n < n := Nat.mod_lt base hn
  let k : ℕ := (i.1 + n - base % n) % n
  refine ⟨k, Nat.mod_lt _ hn, ?_⟩
  rw [roundRobinCoord_def]; congr 1; ext
  dsimp only [k]
  have hsum : (base + (i.1 + n - base % n) % n) % n = i.1 := by
    have hmod_eq :
        (base + (i.1 + n - base % n) % n) % n = (base % n + (i.1 + n - base % n)) % n := by
      simp [Nat.add_mod]
    rw [hmod_eq, show base % n + (i.1 + n - base % n) = i.1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  exact hsum

/-- Round-robin spatial coordinate bisection rule at step `step : ℕ`. -/
noncomputable def roundRobinBranch {n : ℕ} [NeZero n] [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (order : Fin n → ιₓ ⊕ ιᵧ) (step : ℕ) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  bisectJointCoord (roundRobinCoord order step) s

/-- Unfolded `bisectJointCoord` definition of `roundRobinBranch`. -/
theorem roundRobinBranch_def {n : ℕ} [NeZero n] [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (order : Fin n → ιₓ ⊕ ιᵧ) (step : ℕ) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    roundRobinBranch order step s = bisectJointCoord (roundRobinCoord order step) s := rfl

/-- `roundRobinBranch order step` satisfies `IsBranchRule` at every step `step : ℕ`. -/
theorem isBranchRule_roundRobinBranch {n : ℕ} [NeZero n] [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (order : Fin n → ιₓ ⊕ ιᵧ) (step : ℕ) :
    IsBranchRule (roundRobinBranch order step) :=
  isBranchRule_bisectJointCoord (roundRobinCoord order step)

section AdaptiveBranching
variable [Fintype ιₓ] [Fintype ιᵧ] [Nonempty (ιₓ ⊕ ιᵧ)]

/-- Selects a coordinate `j : ιₓ ⊕ ιᵧ` maximizing `coordWidth` on `nonemptyIntervalToSumBox s`. -/
noncomputable def largestWidthCoord (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : ιₓ ⊕ ιᵧ :=
  (Finset.exists_max_image (Finset.univ : Finset (ιₓ ⊕ ιᵧ))
    (nonemptyIntervalToSumBox s).coordWidth Finset.univ_nonempty).choose

/-- Maximality guarantee for `largestWidthCoord s`. -/
theorem coordWidth_le_largestWidthCoord (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    (j : ιₓ ⊕ ιᵧ) :
    (nonemptyIntervalToSumBox s).coordWidth j ≤
      (nonemptyIntervalToSumBox s).coordWidth (largestWidthCoord s) :=
  (Finset.exists_max_image (Finset.univ : Finset (ιₓ ⊕ ιᵧ))
    (nonemptyIntervalToSumBox s).coordWidth Finset.univ_nonempty).choose_spec.2 j
    (Finset.mem_univ j)

/-- Largest-width coordinate bisection rule on `NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))`. -/
noncomputable def largestWidthBranch [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  bisectJointCoord (largestWidthCoord s) s

/-- Unfolded coordinate-bisection definition of `largestWidthBranch`. -/
theorem largestWidthBranch_def [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    largestWidthBranch s = bisectJointCoord (largestWidthCoord s) s := rfl

/-- `largestWidthBranch` satisfies `IsBranchRule`. -/
theorem isBranchRule_largestWidthBranch [DecidableEq ιₓ] [DecidableEq ιᵧ] :
    IsBranchRule (largestWidthBranch (ιₓ := ιₓ) (ιᵧ := ιᵧ)) :=
  fun s ↦ isBranchRule_bisectJointCoord (largestWidthCoord s) s

/-- Selects a coordinate `j : ιₓ ⊕ ιᵧ` maximizing Kearfott's `smearImpact gradMag` on
`nonemptyIntervalToSumBox s`. -/
noncomputable def smearCoord (gradMag : ιₓ ⊕ ιᵧ → ℝ)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : ιₓ ⊕ ιᵧ :=
  (Finset.exists_max_image (Finset.univ : Finset (ιₓ ⊕ ιᵧ))
    ((nonemptyIntervalToSumBox s).smearImpact gradMag) Finset.univ_nonempty).choose

/-- Maximality guarantee for `smearCoord gradMag s`. -/
theorem smearImpact_le_smearCoord (gradMag : ιₓ ⊕ ιᵧ → ℝ)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) (j : ιₓ ⊕ ιᵧ) :
    (nonemptyIntervalToSumBox s).smearImpact gradMag j ≤
      (nonemptyIntervalToSumBox s).smearImpact gradMag (smearCoord gradMag s) :=
  (Finset.exists_max_image (Finset.univ : Finset (ιₓ ⊕ ιᵧ))
    ((nonemptyIntervalToSumBox s).smearImpact gradMag) Finset.univ_nonempty).choose_spec.2 j
    (Finset.mem_univ j)

/-- Kearfott smear-impact coordinate bisection rule on `NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))`. -/
noncomputable def smearBranch [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (gradMag : ιₓ ⊕ ιᵧ → ℝ) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  bisectJointCoord (smearCoord gradMag s) s

/-- Unfolded coordinate-bisection definition of `smearBranch`. -/
theorem smearBranch_def [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (gradMag : ιₓ ⊕ ιᵧ → ℝ) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    smearBranch gradMag s = bisectJointCoord (smearCoord gradMag s) s := rfl

/-- `smearBranch gradMag` satisfies `IsBranchRule`. -/
theorem isBranchRule_smearBranch [DecidableEq ιₓ] [DecidableEq ιᵧ] (gradMag : ιₓ ⊕ ιᵧ → ℝ) :
    IsBranchRule (smearBranch (ιₓ := ιₓ) (ιᵧ := ιᵧ) gradMag) :=
  fun s ↦ isBranchRule_bisectJointCoord (smearCoord gradMag s) s

section RelaxationError
variable (errScore : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → ιₓ ⊕ ιᵧ → ℝ)
/-- Selects a coordinate `j : ιₓ ⊕ ιᵧ` maximizing a relaxation-error score `errScore s`. -/
noncomputable def relaxationErrorCoord (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : ιₓ ⊕ ιᵧ :=
  (Finset.exists_max_image (Finset.univ : Finset (ιₓ ⊕ ιᵧ))
    (errScore s) Finset.univ_nonempty).choose
/-- Maximality guarantee for `relaxationErrorCoord errScore s`. -/
theorem relaxationErrorCoord_le (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) (j : ιₓ ⊕ ιᵧ) :
    errScore s j ≤ errScore s (relaxationErrorCoord errScore s) :=
  (Finset.exists_max_image (Finset.univ : Finset (ιₓ ⊕ ιᵧ))
    (errScore s) Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)
/-- Nonlinear relaxation-error coordinate bisection rule. -/
noncomputable def relaxationErrorBranch [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) × Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  bisectJointCoord (relaxationErrorCoord errScore s) s
/-- Unfolded coordinate-bisection definition of `relaxationErrorBranch`. -/
theorem relaxationErrorBranch_def [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    relaxationErrorBranch errScore s = bisectJointCoord (relaxationErrorCoord errScore s) s := rfl
/-- `relaxationErrorBranch errScore` satisfies `IsBranchRule`. -/
theorem isBranchRule_relaxationErrorBranch [DecidableEq ιₓ] [DecidableEq ιᵧ] :
    IsBranchRule (relaxationErrorBranch (ιₓ := ιₓ) (ιᵧ := ιᵧ) errScore) :=
  fun s ↦ isBranchRule_bisectJointCoord (relaxationErrorCoord errScore s) s
end RelaxationError
end AdaptiveBranching

section ThresholdUpperBound
variable (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
  (cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ))
/-- Tolerance-threshold upper-bounding rule updating `ub` when `cand s` improves `ub` past `ε`. -/
noncomputable def thresholdUpperBound (ub : EReal)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : EReal := by
  classical exact if cand s ∈ P.feasibleSet ∧
      ((P.obj (cand s).1 (cand s).2 + ε : ℝ) : EReal) < ub then
    (P.obj (cand s).1 (cand s).2 : EReal) else ub
/-- Unfolded conditional definition of `thresholdUpperBound`. -/
theorem thresholdUpperBound_def (ub : EReal) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    [Decidable (cand s ∈ P.feasibleSet ∧ ((P.obj (cand s).1 (cand s).2 + ε : ℝ) : EReal) < ub)] :
    thresholdUpperBound P ε cand ub s = if cand s ∈ P.feasibleSet ∧
        ((P.obj (cand s).1 (cand s).2 + ε : ℝ) : EReal) < ub then
      (P.obj (cand s).1 (cand s).2 : EReal) else ub := by unfold thresholdUpperBound; congr!
end ThresholdUpperBound
section ThresholdUpperBoundProps
variable {P : MixedCategoricalProblem ιₓ ιᵧ κ} {ε : ℝ}
  {cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ)}
  {ub : EReal} {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
/-- Evaluation of `thresholdUpperBound` when `cand s` is feasible and improves `ub` past `ε`. -/
theorem thresholdUpperBound_of_mem_lt (hz : cand s ∈ P.feasibleSet)
    (hlt : ((P.obj (cand s).1 (cand s).2 + ε : ℝ) : EReal) < ub) :
    thresholdUpperBound P ε cand ub s = (P.obj (cand s).1 (cand s).2 : EReal) := by
  classical
  rw [thresholdUpperBound_def]
  exact ite_eq_left_iff.2 fun h ↦ absurd ⟨hz, hlt⟩ h
/-- Evaluation of `thresholdUpperBound` when `cand s` fails feasibility or the `ε` test. -/
theorem thresholdUpperBound_of_not
    (h : ¬(cand s ∈ P.feasibleSet ∧ ((P.obj (cand s).1 (cand s).2 + ε : ℝ) : EReal) < ub)) :
    thresholdUpperBound P ε cand ub s = ub := by
  classical
  rw [thresholdUpperBound_def]
  exact ite_eq_right_iff.2 fun h' ↦ absurd h' h
end ThresholdUpperBoundProps
/-- For `0 ≤ ε`, `thresholdUpperBound P ε cand` satisfies `IsUpperBoundRule P`. -/
theorem isUpperBoundRule_thresholdUpperBound (P : MixedCategoricalProblem ιₓ ιᵧ κ) {ε : ℝ}
    (hε : 0 ≤ ε) (cand : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → (ιₓ → ℝ) × (ιᵧ → ℝ)) :
    IsUpperBoundRule P (thresholdUpperBound P ε cand) := by
  refine ⟨fun ub s ↦ ?_, fun ub s hlt ↦ ?_⟩
  · by_cases h : cand s ∈ P.feasibleSet ∧ ((P.obj (cand s).1 (cand s).2 + ε : ℝ) : EReal) < ub
    · rw [thresholdUpperBound_of_mem_lt h.1 h.2]
      exact le_trans (EReal.coe_le_coe_iff.2 (le_add_of_nonneg_right hε)) h.2.le
    · rw [thresholdUpperBound_of_not h]
  · by_cases h : cand s ∈ P.feasibleSet ∧ ((P.obj (cand s).1 (cand s).2 + ε : ℝ) : EReal) < ub
    · rw [thresholdUpperBound_of_mem_lt h.1 h.2]; exact ⟨cand s, h.1, rfl⟩
    · rw [thresholdUpperBound_of_not h] at hlt; exact absurd hlt (lt_irrefl ub)

section CatalogInstantiation
variable (P : MixedCategoricalProblem ιₓ ιᵧ κ)
  (K : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)))
/-- Instantiates a catalog item in `s` (or `⊥` if none) and contracts the slice with `K`. -/
noncomputable def catalogInstantiationBox (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) := by
  classical
  let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩
  let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩
  exact if h : ∃ y ∈ P.catalog, y ∈ sY then
    K ((sX : Interval (ιₓ → ℝ)).prod (Interval.pure h.choose)) else ⊥
/-- Unfolded conditional definition of `catalogInstantiationBox`. -/
theorem catalogInstantiationBox_def (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    [Decidable (∃ y ∈ P.catalog,
      y ∈ (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval (ιᵧ → ℝ)))] :
    catalogInstantiationBox P K s =
      if h : ∃ y ∈ P.catalog,
          y ∈ (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval (ιᵧ → ℝ)) then
        K (((⟨⟨s.fst.1, s.snd.1⟩, s.fst_le_snd.1⟩ : NonemptyInterval (ιₓ → ℝ)) :
          Interval (ιₓ → ℝ)).prod (Interval.pure h.choose))
      else ⊥ := by
  unfold catalogInstantiationBox; dsimp only; congr!
/-- Evaluates `midpointUpperBound P ub` on `catalogInstantiationBox P K s`, or keeps `ub`. -/
noncomputable def catalogMidpointUpperBound (ub : EReal)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : EReal :=
  Interval.recBotCoe ub (fun t ↦ midpointUpperBound P ub t) (catalogInstantiationBox P K s)
/-- Unfolded `Interval.recBotCoe` definition of `catalogMidpointUpperBound`. -/
theorem catalogMidpointUpperBound_def (ub : EReal) (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    catalogMidpointUpperBound P K ub s = Interval.recBotCoe ub (midpointUpperBound P ub)
      (catalogInstantiationBox P K s) := rfl
/-- `catalogMidpointUpperBound P K` satisfies `IsUpperBoundRule P` for every `K`. -/
theorem isUpperBoundRule_catalogMidpointUpperBound :
    IsUpperBoundRule P (catalogMidpointUpperBound P K) := by
  refine ⟨fun ub s ↦ ?_, fun ub s hlt ↦ ?_⟩
  · rw [catalogMidpointUpperBound_def]; cases catalogInstantiationBox P K s with
    | bot => exact le_rfl | coe t => exact (isUpperBoundRule_midpointUpperBound P).1 ub t
  · rw [catalogMidpointUpperBound_def] at hlt ⊢; cases hbox : catalogInstantiationBox P K s with
    | bot => rw [hbox] at hlt; exact absurd hlt (lt_irrefl ub)
    | coe t => rw [hbox] at hlt; exact (isUpperBoundRule_midpointUpperBound P).2 ub t hlt
end CatalogInstantiation
section CatalogInstantiationProps
variable (P : MixedCategoricalProblem ιₓ ιᵧ κ)
  {K : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
/-- Whenever `K` is contractive (`∀ B, K B ≤ B`), `catalogInstantiationBox P K s ≤ s`. -/
theorem catalogInstantiationBox_le (hK : ∀ B, K B ≤ B)
    (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    catalogInstantiationBox P K s ≤ (s : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) := by
  classical
  rw [catalogInstantiationBox_def]; split_ifs with h
  · refine (hK _).trans (Interval.coe_subset_coe.1 fun z hz ↦ ?_)
    obtain ⟨h1, h2⟩ := Interval.mem_prod_iff.1 (SetLike.mem_coe.1 hz)
    have hzy := Interval.mem_pure.1 h2
    exact ⟨⟨h1.1, hzy.symm ▸ h.choose_spec.2.1⟩, ⟨h1.2, hzy.symm ▸ h.choose_spec.2.2⟩⟩
  · exact bot_le
/-- Contractive `K` ensures `z ∈ catalogInstantiationBox P K s → z ∈ s ∧ z.2 ∈ P.catalog`. -/
theorem catalogInstantiationBox_catalog_feasible (hK : ∀ B, K B ≤ B)
    {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {z : (ιₓ → ℝ) × (ιᵧ → ℝ)}
    (hz : z ∈ catalogInstantiationBox P K s) : z ∈ s ∧ z.2 ∈ P.catalog := by
  classical
  refine ⟨Interval.coe_subset_coe.2 (catalogInstantiationBox_le P hK s) hz, ?_⟩
  rw [catalogInstantiationBox_def] at hz; split_ifs at hz with h
  · exact (Interval.mem_pure.1 (Interval.mem_prod_iff.1 (SetLike.mem_coe.1
      (Interval.coe_subset_coe.2 (hK _) hz))).2).symm ▸ h.choose_spec.1
  · cases hz
/-- A constraint contractor `K` preserves slice feasibility and catalog membership. -/
theorem catalogInstantiationBox_feasible_preservation (hK : IsContractor P.constraintSet K)
    {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))} (h : ∃ y ∈ P.catalog,
      y ∈ (⟨⟨s.fst.2, s.snd.2⟩, s.fst_le_snd.2⟩ : NonemptyInterval (ιᵧ → ℝ))) :
    (∀ x, (x, h.choose) ∈ s → (x, h.choose) ∈ P.constraintSet →
        (x, h.choose) ∈ catalogInstantiationBox P K s) ∧
      (∀ z ∈ catalogInstantiationBox P K s, z.2 ∈ P.catalog) := by
  classical
  refine ⟨fun x hxs hxc ↦ ?_, fun z hz ↦ (catalogInstantiationBox_catalog_feasible P hK.le hz).2⟩
  rw [catalogInstantiationBox_def, dite_eq_left h]
  exact hK.mem_of_mem
    (Interval.mem_prod_iff.2 ⟨⟨hxs.1.1, hxs.2.1⟩, Interval.mem_pure_self _⟩) hxc
end CatalogInstantiationProps
end UpperBoundingAndBranching
end Papers.arxiv_2104_03652
