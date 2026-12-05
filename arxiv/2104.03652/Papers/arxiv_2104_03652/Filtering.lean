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

public import Papers.arxiv_2104_03652.Clutch
public import Papers.arxiv_2104_03652.Reformulation
public import Papers.arxiv_2104_03652.Strategies

/-!
# Constraint Filtering, Coupled `HC4Revise` + `CLUTCH` Propagation, and OBBT

Dynamic constraint/cutoff filtering, single- and multi-categorical coupled `HC4Revise` +
cylindrical `CLUTCH` awake-set fixed-point propagation, and `OBBT` dynamic filtering for mixed
categorical optimization (`arXiv:2104.03652v5`, Section 2 `\label{sec:clutch}`, Section 3.5
`\label{sec:filtering}`):

1. **`HC4Revise` inequality and cutoff filtering**: `hc4ConstraintsContractor`,
   `hc4CutoffContractor`, and `hc4ProblemFilter` (`isDynamicFilterRule_hc4ProblemFilter`).
2. **Coupled `HC4Revise` + `CLUTCH` propagation**: single-catalog (`hc4ClutchScope`,
   `hc4ClutchContractor`, `hc4Clutch_awakeReachable_feasibleSet_subset`,
   `hc4Clutch_awakeReachable_fixedPoint_of_awake_eq_empty`,
   `exists_hc4Clutch_awakeReachable_fixedPoint_of_closed`) and multi-categorical per-variable
   `CLUTCH` extension (`multiClutch_inter_eq_multiCatalog`, `hc4MultiClutchScope`,
   `hc4MultiClutchContractor`, `hc4MultiClutch_awakeReachable_feasibleSet_subset`,
   `hc4MultiClutch_awakeReachable_fixedPoint_of_awake_eq_empty`,
   `exists_hc4MultiClutch_awakeReachable_fixedPoint_of_closed`).
3. **`OBBT` dynamic filtering**: `obbtDynamicFilter` (`isDynamicFilterRule_obbtDynamicFilter`).

## Main declarations

- `hc4ConstraintsContractor`, `isContractor_hc4ConstraintsContractor`, `hc4CutoffContractor`,
  `isContractor_hc4CutoffContractor`, `hc4ProblemFilter`, `isDynamicFilterRule_hc4ProblemFilter`.
- `hc4ClutchScope`, `hc4ClutchContractor`, `hc4ClutchTargetSet`, `hc4ClutchContractor_le`,
  `isScopeLocal_hc4ClutchContractor`, `isContractor_hc4ClutchContractor`,
  `hc4Clutch_awakeReachable_box_le`, `hc4Clutch_awakeReachable_feasibleSet_subset`,
  `hc4Clutch_awakeReachable_fixedPoint_of_awake_eq_empty`,
  `exists_hc4Clutch_awakeReachable_fixedPoint_of_closed`.
- `multiClutch_inter_eq_multiCatalog`, `hc4MultiClutchScope`, `hc4MultiClutchContractor`,
  `hc4MultiClutchTargetSet`, `hc4MultiClutchContractor_le`,
  `isScopeLocal_hc4MultiClutchContractor`, `isContractor_hc4MultiClutchContractor`,
  `hc4MultiClutch_awakeReachable_feasibleSet_subset`,
  `hc4MultiClutch_awakeReachable_fixedPoint_of_awake_eq_empty`,
  `exists_hc4MultiClutch_awakeReachable_fixedPoint_of_closed`.
- `obbtDynamicFilter`, `obbtDynamicFilter_of_eq_empty`, `isDynamicFilterRule_obbtDynamicFilter`.

## Source correspondence

Anchored to `Vanaret.tex` (`arXiv:2104.03652v5`), Section 2 and Section 3.5: covers all
`HC4Revise` filtering, coupled
single- and multi-categorical `HC4Revise` + `CLUTCH` awake-set fixed-point propagation, and `OBBT`
dynamic filtering declarations listed above.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_03652

open Function Set Optimization

section Filtering
variable {ιₓ ιᵧ κ : Type*}

/-- Sequential `HC4Revise` constraint contractor applying `hc4ReviseIcc` across all pairs
`(k, e_k) ∈ constraints` via `intervalToSumBox` and `sumBoxToInterval`. -/
noncomputable def hc4ConstraintsContractor [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ)))
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  sumBoxToInterval
    (constraints.foldl (fun acc p ↦ hc4ReviseIcc p.2 (P.cLo p.1) (P.cHi p.1) acc)
      (intervalToSumBox B))

/-- Unfolded `List.foldl` definition of `hc4ConstraintsContractor`. -/
theorem hc4ConstraintsContractor_def [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ)))
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    hc4ConstraintsContractor P constraints B = sumBoxToInterval
      (constraints.foldl (fun acc p ↦ hc4ReviseIcc p.2 (P.cLo p.1) (P.cHi p.1) acc)
        (intervalToSumBox B)) := rfl

private lemma foldl_hc4ReviseIcc_le [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ)))
    (B₀ : Interval (ιₓ ⊕ ιᵧ → ℝ)) :
    constraints.foldl (fun acc p ↦ hc4ReviseIcc p.2 (P.cLo p.1) (P.cHi p.1) acc) B₀ ≤ B₀ := by
  induction constraints generalizing B₀ with
  | nil => exact le_rfl
  | cons p tl ih =>
    rw [List.foldl_cons]
    exact (ih _).trans ((isContractor_hc4ReviseIcc p.2 (P.cLo p.1) (P.cHi p.1)).le B₀)

private lemma mem_foldl_hc4ReviseIcc [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ)))
    (hcon : ∀ p ∈ constraints, ∀ x y, p.2.eval (Sum.elim x y) = P.constr x y p.1)
    {z : (ιₓ → ℝ) × (ιᵧ → ℝ)} (hzC : z ∈ P.constraintSet)
    {B₀ : Interval (ιₓ ⊕ ιᵧ → ℝ)} (hzB : Sum.elim z.1 z.2 ∈ B₀) :
    Sum.elim z.1 z.2 ∈
      constraints.foldl (fun acc p ↦ hc4ReviseIcc p.2 (P.cLo p.1) (P.cHi p.1) acc) B₀ := by
  induction constraints generalizing B₀ with
  | nil => exact hzB
  | cons p tl ih =>
    rw [List.foldl_cons]
    have htl : ∀ q ∈ tl, ∀ x y, q.2.eval (Sum.elim x y) = P.constr x y q.1 :=
      fun q hq ↦ hcon q (List.mem_cons_of_mem p hq)
    have hconstr_p := (P.isConstraintFeasible_iff.1 (P.mem_constraintSet_iff.1 hzC)) p.1
    rw [← hcon p (by simp) z.1 z.2] at hconstr_p
    exact ih htl ((isContractor_hc4ReviseIcc p.2 (P.cLo p.1) (P.cHi p.1)).mem_of_mem hzB hconstr_p)

/-- `hc4ConstraintsContractor P constraints` is a Chabert--Jaulin contractor for
`P.constraintSet` whenever every `(k, e_k) ∈ constraints` represents `P.constr x y k`. -/
theorem isContractor_hc4ConstraintsContractor [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) {constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ))}
    (hcon : ∀ p ∈ constraints, ∀ x y, p.2.eval (Sum.elim x y) = P.constr x y p.1) :
    IsContractor P.constraintSet (hc4ConstraintsContractor P constraints) := by
  refine ⟨fun B ↦ sumBoxToInterval_le_iff_le_intervalToSumBox.2
      (foldl_hc4ReviseIcc_le P constraints (intervalToSumBox B)), fun B z hz ↦ ?_⟩
  rw [hc4ConstraintsContractor_def, SetLike.mem_coe, mem_sumBoxToInterval_iff]
  exact mem_foldl_hc4ReviseIcc P constraints hcon hz.2 (sum_elim_mem_intervalToSumBox_iff.2 hz.1)

/-- Dynamic `HC4Revise` objective-cutoff contractor enforcing `eObj ≤ r - ε` when `ub = (r : ℝ)`,
leaving boxes unchanged when `ub = ⊤`, and returning `⊥` when `ub = ⊥`. -/
noncomputable def hc4CutoffContractor [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ)) (ub : EReal)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  match ub with
  | ⊤ => B
  | ⊥ => ⊥
  | (r : ℝ) => sumBoxToInterval (hc4ReviseLe eObj (r - ε) (intervalToSumBox B))

/-- Unfolded match definition of `hc4CutoffContractor`. -/
theorem hc4CutoffContractor_def [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ)) (ub : EReal)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    hc4CutoffContractor ε eObj ub B = match ub with
      | ⊤ => B
      | ⊥ => ⊥
      | (r : ℝ) => sumBoxToInterval (hc4ReviseLe eObj (r - ε) (intervalToSumBox B)) := rfl

@[simp] theorem hc4CutoffContractor_top [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ)) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    hc4CutoffContractor ε eObj ⊤ B = B := rfl
@[simp] theorem hc4CutoffContractor_bot [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ)) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    hc4CutoffContractor ε eObj ⊥ B = ⊥ := rfl

/-- `hc4CutoffContractor ε eObj ub` is a Chabert--Jaulin contractor for `P.cutoffSet ub ε`
whenever `eObj` represents `P.obj`. -/
theorem isContractor_hc4CutoffContractor [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    {eObj : IntervalExpr (ιₓ ⊕ ιᵧ)} (heObj : ∀ x y, eObj.eval (Sum.elim x y) = P.obj x y)
    (ub : EReal) : IsContractor (P.cutoffSet ub ε) (hc4CutoffContractor ε eObj ub) := by
  cases ub with
  | top => rw [P.cutoffSet_top]; exact ⟨fun B ↦ by simp, fun B z hz ↦ by simpa using hz.1⟩
  | bot => rw [P.cutoffSet_bot]; exact ⟨fun B ↦ by simp, fun B z hz ↦ by cases hz.2⟩
  | coe r =>
    have hset : P.cutoffSet (r : EReal) ε =
        {z : (ιₓ → ℝ) × (ιᵧ → ℝ) | Sum.elim z.1 z.2 ∈ {w | eObj.eval w ≤ r - ε}} := by
      ext ⟨x, y⟩; simp [P.mem_cutoffSet_coe, heObj x y]
    rw [hset]
    exact isContractor_conj_sumBox (isContractor_hc4ReviseLe eObj (r - ε))

/-- Combined `HC4Revise` constraint and dynamic objective-cutoff filter for `P`. -/
noncomputable def hc4ProblemFilter [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ))) (ub : EReal)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  hc4CutoffContractor ε eObj ub (hc4ConstraintsContractor P constraints B)

/-- Unfolded composition definition of `hc4ProblemFilter`. -/
theorem hc4ProblemFilter_def [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ) (eObj : IntervalExpr (ιₓ ⊕ ιᵧ))
    (constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ))) (ub : EReal)
    (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    hc4ProblemFilter P ε eObj constraints ub B =
      hc4CutoffContractor ε eObj ub (hc4ConstraintsContractor P constraints B) := rfl

/-- Soundness of `hc4ProblemFilter`: satisfies `IsDynamicFilterRule P ε` whenever `eObj` represents
`P.obj` and every `(k, e_k) ∈ constraints` represents `P.constr x y k`. -/
theorem isDynamicFilterRule_hc4ProblemFilter [DecidableEq ιₓ] [DecidableEq ιᵧ]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    {eObj : IntervalExpr (ιₓ ⊕ ιᵧ)} (heObj : ∀ x y, eObj.eval (Sum.elim x y) = P.obj x y)
    {constraints : List (κ × IntervalExpr (ιₓ ⊕ ιᵧ))}
    (hcon : ∀ p ∈ constraints, ∀ x y, p.2.eval (Sum.elim x y) = P.constr x y p.1) :
    IsDynamicFilterRule P ε (hc4ProblemFilter P ε eObj constraints) :=
  isDynamicFilterRule_of_constraint_and_cutoff
    (isContractor_hc4ConstraintsContractor P hcon) (isContractor_hc4CutoffContractor P ε heObj)

/-! #### Coupled `HC4Revise` + `CLUTCH` awake-set fixed-point propagation -/

section CoupledAwakePropagation

/-- Variable-scope assignment for coupled `HC4Revise` + `CLUTCH` awake-set propagation over
`ιₓ ⊕ ιᵧ`: `none` is `Set.range Sum.inr`, `some (Sum.inl i)` is `(eqs i).1.vars ∪ (eqs i).2.vars`,
and `some (Sum.inr j)` is `(ineqs j).1.vars`. -/
def hc4ClutchScope {ι₁ ι₂ : Type*}
    (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) : Option (ι₁ ⊕ ι₂) → Set (ιₓ ⊕ ιᵧ)
  | none => Set.range (Sum.inr : ιᵧ → ιₓ ⊕ ιᵧ)
  | some (Sum.inl i) => (eqs i).1.vars ∪ (eqs i).2.vars
  | some (Sum.inr j) => (ineqs j).1.vars

/-- Unfolded match definition of `hc4ClutchScope`. -/
theorem hc4ClutchScope_def {ι₁ ι₂ : Type*}
    (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) (idx : Option (ι₁ ⊕ ι₂)) :
    hc4ClutchScope eqs ineqs idx = match idx with
      | none => Set.range (Sum.inr : ιᵧ → ιₓ ⊕ ιᵧ)
      | some (Sum.inl i) => (eqs i).1.vars ∪ (eqs i).2.vars
      | some (Sum.inr j) => (ineqs j).1.vars := by
  cases idx with | none => rfl | some s => cases s <;> rfl

/-- Coupled contractor family on `Interval (ιₓ ⊕ ιᵧ → ℝ)` combining cylindrical `CLUTCH`
(`none`), `hc4ReviseEq` (`some (Sum.inl i)`), and `hc4ReviseIcc` (`some (Sum.inr j)`). -/
noncomputable def hc4ClutchContractor [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    (C : Finset (ιᵧ → ℝ))
    (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) :
    Option (ι₁ ⊕ ι₂) → Interval (ιₓ ⊕ ιᵧ → ℝ) → Interval (ιₓ ⊕ ιᵧ → ℝ)
  | none => cylindricalContractor (Sum.inr : ιᵧ → ιₓ ⊕ ιᵧ) (clutch C)
  | some (Sum.inl i) => hc4ReviseEq (eqs i).1 (eqs i).2
  | some (Sum.inr j) => hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2

@[simp] theorem hc4ClutchContractor_none [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) :
    hc4ClutchContractor C eqs ineqs none =
      cylindricalContractor (Sum.inr : ιᵧ → ιₓ ⊕ ιᵧ) (clutch C) := rfl
@[simp] theorem hc4ClutchContractor_inl [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) (i : ι₁) :
    hc4ClutchContractor C eqs ineqs (some (Sum.inl i)) = hc4ReviseEq (eqs i).1 (eqs i).2 := rfl
@[simp] theorem hc4ClutchContractor_inr [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) (j : ι₂) :
    hc4ClutchContractor C eqs ineqs (some (Sum.inr j)) =
      hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2 := rfl

/-- Target constraint set associated to index `idx : Option (ι₁ ⊕ ι₂)` of `hc4ClutchContractor`. -/
def hc4ClutchTargetSet {ι₁ ι₂ : Type*} (C : Finset (ιᵧ → ℝ))
    (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) : Option (ι₁ ⊕ ι₂) → Set (ιₓ ⊕ ιᵧ → ℝ)
  | none => {w | (fun y ↦ w (Sum.inr y)) ∈ (C : Set (ιᵧ → ℝ))}
  | some (Sum.inl i) => {w | (eqs i).1.eval w = (eqs i).2.eval w}
  | some (Sum.inr j) =>
    {w | (ineqs j).2.1 ≤ (ineqs j).1.eval w ∧ (ineqs j).1.eval w ≤ (ineqs j).2.2}

/-- Every component of `hc4ClutchContractor` is contractive. -/
theorem hc4ClutchContractor_le [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ)
    (idx : Option (ι₁ ⊕ ι₂)) (B : Interval (ιₓ ⊕ ιᵧ → ℝ)) :
    hc4ClutchContractor C eqs ineqs idx B ≤ B := by
  cases idx with
  | none =>
    exact (isContractor_cylindricalContractor Sum.inr_injective (isContractor_clutch C)).le B
  | some s => cases s with
    | inl i => exact (isContractor_hc4ReviseEq _ _).le B
    | inr j => exact (isContractor_hc4ReviseIcc _ _ _).le B

/-- Every component of `hc4ClutchContractor` is scope-local to `hc4ClutchScope`. -/
theorem isScopeLocal_hc4ClutchContractor [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) (idx : Option (ι₁ ⊕ ι₂)) :
    IsScopeLocal (hc4ClutchScope eqs ineqs idx) (hc4ClutchContractor C eqs ineqs idx) := by
  cases idx with
  | none => exact isScopeLocal_cylindricalContractor Sum.inr Subset.rfl (clutch C)
  | some s => cases s with
    | inl i => exact isScopeLocal_hc4ReviseEq subset_union_left subset_union_right
    | inr j => exact isScopeLocal_hc4ReviseIcc _ _ Subset.rfl

/-- Every component of `hc4ClutchContractor` is a contractor for `hc4ClutchTargetSet`. -/
theorem isContractor_hc4ClutchContractor [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ) (idx : Option (ι₁ ⊕ ι₂)) :
    IsContractor (hc4ClutchTargetSet C eqs ineqs idx) (hc4ClutchContractor C eqs ineqs idx) := by
  cases idx with
  | none => exact isContractor_cylindricalContractor Sum.inr_injective (isContractor_clutch C)
  | some s => cases s with
    | inl i => exact isContractor_hc4ReviseEq _ _
    | inr j => exact isContractor_hc4ReviseIcc _ _ _

/-- Contractance of coupled `HC4Revise` + `CLUTCH` awake-set propagation: every reachable state
box refines the initial box `B₀`. -/
theorem hc4Clutch_awakeReachable_box_le [DecidableEq ιₓ] [DecidableEq ιᵧ] {ι₁ ι₂ : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ)
    {B₀ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {st : AwakeState (ιₓ ⊕ ιᵧ → ℝ) (Option (ι₁ ⊕ ι₂))}
    (hr : AwakeReachable (hc4ClutchContractor C eqs ineqs) (hc4ClutchScope eqs ineqs)
      (intervalToSumBox B₀) st) :
    sumBoxToInterval st.box ≤ B₀ :=
  sumBoxToInterval_le_iff_le_intervalToSumBox.2 (hr.box_le (hc4ClutchContractor_le C eqs ineqs))

/-- Preservation of `P.feasibleSet` along coupled `HC4Revise` + `CLUTCH` awake-set propagation:
whenever `eqs` and `ineqs` are sound for `P.IsConstraintFeasible`, every reachable box encloses
`(B₀ : Set _) ∩ P.feasibleSet`. -/
theorem hc4Clutch_awakeReachable_feasibleSet_subset [DecidableEq ιₓ] [DecidableEq ιᵧ]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (P : MixedCategoricalProblem ιₓ ιᵧ κ)
    {eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ)}
    {ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ}
    (heqs : ∀ i x y, P.IsConstraintFeasible x y →
      (eqs i).1.eval (Sum.elim x y) = (eqs i).2.eval (Sum.elim x y))
    (hineqs : ∀ j x y, P.IsConstraintFeasible x y →
      (ineqs j).2.1 ≤ (ineqs j).1.eval (Sum.elim x y) ∧
        (ineqs j).1.eval (Sum.elim x y) ≤ (ineqs j).2.2)
    {B₀ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {st : AwakeState (ιₓ ⊕ ιᵧ → ℝ) (Option (ι₁ ⊕ ι₂))}
    (hr : AwakeReachable (hc4ClutchContractor P.catalog eqs ineqs) (hc4ClutchScope eqs ineqs)
      (intervalToSumBox B₀) st) :
    (B₀ : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.feasibleSet ⊆
      (sumBoxToInterval st.box : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) := by
  intro z ⟨hzB, hzF⟩
  have hfeas := P.isFeasible_iff.1 (P.mem_feasibleSet_iff.1 hzF)
  have hmem_all : Sum.elim z.1 z.2 ∈ ⋂ idx, hc4ClutchTargetSet P.catalog eqs ineqs idx := by
    rw [mem_iInter]; intro idx
    cases idx with
    | none => exact hfeas.2.2.2
    | some s => cases s with
      | inl i => exact heqs i z.1 z.2 hfeas.2.2.1
      | inr j => exact hineqs j z.1 z.2 hfeas.2.2.1
  exact mem_sumBoxToInterval_iff.2 (hr.inter_iInter_subset
    (isContractor_hc4ClutchContractor P.catalog eqs ineqs)
    ⟨sum_elim_mem_intervalToSumBox_iff.2 hzB, hmem_all⟩)

private lemma clutchProd_sumBoxToInterval_eq_self {C : Finset (ιᵧ → ℝ)}
    {B : Interval (ιₓ ⊕ ιᵧ → ℝ)}
    (hfix : cylindricalContractor (Sum.inr : ιᵧ → ιₓ ⊕ ιᵧ) (clutch C) B = B) :
    clutchProd C (sumBoxToInterval B) = sumBoxToInterval B := by
  cases B with
  | bot => simp
  | coe s =>
    classical
    let sP := sumBoxToNonemptyInterval s
    let sX : NonemptyInterval (ιₓ → ℝ) := ⟨⟨sP.fst.1, sP.snd.1⟩, sP.fst_le_snd.1⟩
    let sY : NonemptyInterval (ιᵧ → ℝ) := ⟨⟨sP.fst.2, sP.snd.2⟩, sP.fst_le_snd.2⟩
    have hsprod : (sX : Interval (ιₓ → ℝ)).prod (sY : Interval (ιᵧ → ℝ)) =
        sumBoxToInterval (s : Interval (ιₓ ⊕ ιᵧ → ℝ)) := rfl
    rw [← hsprod, clutchProd_prod]; congr 1
    rw [cylindricalContractor_def] at hfix; dsimp only at hfix
    have hsubY : (⟨⟨fun w ↦ s.fst (Sum.inr w), fun w ↦ s.snd (Sum.inr w)⟩,
        fun w ↦ s.fst_le_snd (Sum.inr w)⟩ : NonemptyInterval (ιᵧ → ℝ)) = sY := rfl
    rw [hsubY] at hfix
    have hne : clutch C (sY : Interval (ιᵧ → ℝ)) ≠ ⊥ := fun hbot ↦ by
      rw [ite_eq_left hbot] at hfix; exact WithBot.bot_ne_coe hfix
    rw [ite_eq_right hne] at hfix
    have hcoord_ne : ∀ v : ιₓ ⊕ ιᵧ,
        (if h : ∃ w : ιᵧ, Sum.inr w = v then (clutch C sY).coord h.choose
          else (s : Interval (ιₓ ⊕ ιᵧ → ℝ)).coord v) ≠ ⊥ := fun v ↦ by
      split_ifs; exacts [mt Interval.coord_eq_bot_iff.1 hne, WithBot.coe_ne_bot]
    by_cases hYempty : IsEmpty ιᵧ
    · lift clutch C (sY : Interval (ιᵧ → ℝ)) to NonemptyInterval (ιᵧ → ℝ) using hne with tY htY
      rw [Interval.coe_inj]; exact Subsingleton.elim _ _
    · have hneY : Nonempty ιᵧ := not_isEmpty_iff.1 hYempty
      have hcoord_eq :
          (clutch C (sY : Interval (ιᵧ → ℝ))).coord = (sY : Interval (ιᵧ → ℝ)).coord := by
        ext y
        have hcy := congrArg (fun B' ↦ Interval.coord B' (Sum.inr y)) hfix
        rw [Interval.coord_pi_of_forall_ne_bot hcoord_ne] at hcy
        have hex : ∃ w : ιᵧ, (Sum.inr w : ιₓ ⊕ ιᵧ) = Sum.inr y := ⟨y, rfl⟩
        rw [dite_eq_left hex, Sum.inr.inj hex.choose_spec] at hcy
        exact hcy
      rw [← Interval.pi_coord (clutch C (sY : Interval (ιᵧ → ℝ))), hcoord_eq, Interval.pi_coord]

/-- Simultaneous fixed-point stationarity upon termination (`st.awake = ∅`) of coupled
`HC4Revise` + `CLUTCH` awake-set propagation: `CLUTCH` (both cylindrically and on
`sumBoxToInterval`) and every `hc4ReviseEq` and `hc4ReviseIcc` contractor fix `st.box`. -/
theorem hc4Clutch_awakeReachable_fixedPoint_of_awake_eq_empty [DecidableEq ιₓ] [DecidableEq ιᵧ]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ)
    {B₀ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))} {st : AwakeState (ιₓ ⊕ ιᵧ → ℝ) (Option (ι₁ ⊕ ι₂))}
    (hr : AwakeReachable (hc4ClutchContractor C eqs ineqs) (hc4ClutchScope eqs ineqs)
      (intervalToSumBox B₀) st)
    (hemp : st.awake = ∅) :
    cylindricalContractor (Sum.inr : ιᵧ → ιₓ ⊕ ιᵧ) (clutch C) st.box = st.box ∧
      clutchProd C (sumBoxToInterval st.box) = sumBoxToInterval st.box ∧
      (∀ i, hc4ReviseEq (eqs i).1 (eqs i).2 st.box = st.box) ∧
      (∀ j, hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2 st.box = st.box) := by
  have hfix := hr.forall_fixedPoint_of_awake_eq_empty (hc4ClutchContractor_le C eqs ineqs)
    (isScopeLocal_hc4ClutchContractor C eqs ineqs) hemp
  exact ⟨hfix none, clutchProd_sumBoxToInterval_eq_self (hfix none),
    fun i ↦ hfix (some (Sum.inl i)), fun j ↦ hfix (some (Sum.inr j))⟩

/-- Finite-family termination guarantee for coupled `HC4Revise` + `CLUTCH` awake-set propagation:
over any finite box family `R` containing `intervalToSumBox B₀` and closed under `CLUTCH` and all
`HC4Revise` steps, there exists a reachable state with `st.awake = ∅` that simultaneously fixes
`CLUTCH` and every `HC4Revise` contractor. -/
theorem exists_hc4Clutch_awakeReachable_fixedPoint_of_closed [DecidableEq ιₓ] [DecidableEq ιᵧ]
    {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    (C : Finset (ιᵧ → ℝ)) (eqs : ι₁ → IntervalExpr (ιₓ ⊕ ιᵧ) × IntervalExpr (ιₓ ⊕ ιᵧ))
    (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ ιᵧ) × ℝ × ℝ)
    {R : Finset (Interval (ιₓ ⊕ ιᵧ → ℝ))} {B₀ : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    (hB₀ : intervalToSumBox B₀ ∈ R)
    (hclosed : ∀ idx, ∀ B ∈ R, hc4ClutchContractor C eqs ineqs idx B ∈ R) :
    ∃ st : AwakeState (ιₓ ⊕ ιᵧ → ℝ) (Option (ι₁ ⊕ ι₂)),
      AwakeReachable (hc4ClutchContractor C eqs ineqs) (hc4ClutchScope eqs ineqs)
        (intervalToSumBox B₀) st ∧ st.awake = ∅ ∧
      cylindricalContractor (Sum.inr : ιᵧ → ιₓ ⊕ ιᵧ) (clutch C) st.box = st.box ∧
      clutchProd C (sumBoxToInterval st.box) = sumBoxToInterval st.box ∧
      (∀ i, hc4ReviseEq (eqs i).1 (eqs i).2 st.box = st.box) ∧
      (∀ j, hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2 st.box = st.box) := by
  obtain ⟨st, hr, hemp, _⟩ := exists_awakeReachable_fixedPoint_of_closed
    (hc4ClutchContractor_le C eqs ineqs) (isScopeLocal_hc4ClutchContractor C eqs ineqs)
    hB₀ hclosed
  exact ⟨st, hr, hemp, hc4Clutch_awakeReachable_fixedPoint_of_awake_eq_empty C eqs ineqs hr hemp⟩

end CoupledAwakePropagation

/-! #### Multi-categorical coupled `HC4Revise` + `CLUTCH` awake-set fixed-point propagation -/

section MultiCatalogAwakePropagation

/-- Intersection of per-variable cylindrical catalog constraints equals `multiCatalog C`. -/
theorem multiClutch_inter_eq_multiCatalog {m ιᵧ : Type*} [Fintype m] [DecidableEq m]
    (C : m → Finset (ιᵧ → ℝ)) :
    (⋂ a : m, {y : m × ιᵧ → ℝ | (fun j ↦ y (a, j)) ∈ (C a : Set (ιᵧ → ℝ))}) =
      (multiCatalog C : Set (m × ιᵧ → ℝ)) := by
  ext y; simp [mem_multiCatalog_iff]

section MultiOps
variable {m ι₁ ι₂ : Type*} (C : m → Finset (ιᵧ → ℝ))
variable (eqs : ι₁ → IntervalExpr (ιₓ ⊕ m × ιᵧ) × IntervalExpr (ιₓ ⊕ m × ιᵧ))
variable (ineqs : ι₂ → IntervalExpr (ιₓ ⊕ m × ιᵧ) × ℝ × ℝ)

/-- Variable-scope assignment for multi-categorical coupled `HC4Revise` + per-variable `CLUTCH`
propagation over `ιₓ ⊕ m × ιᵧ`. -/
def hc4MultiClutchScope : m ⊕ ι₁ ⊕ ι₂ → Set (ιₓ ⊕ m × ιᵧ)
  | Sum.inl a => Set.range (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ))
  | Sum.inr (Sum.inl i) => (eqs i).1.vars ∪ (eqs i).2.vars
  | Sum.inr (Sum.inr j) => (ineqs j).1.vars
/-- Unfolded match definition of `hc4MultiClutchScope`. -/
theorem hc4MultiClutchScope_def (idx : m ⊕ ι₁ ⊕ ι₂) :
    hc4MultiClutchScope eqs ineqs idx = match idx with
      | Sum.inl a => Set.range (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ))
      | Sum.inr (Sum.inl i) => (eqs i).1.vars ∪ (eqs i).2.vars
      | Sum.inr (Sum.inr j) => (ineqs j).1.vars := by
  cases idx with | inl _ => rfl | inr s => cases s <;> rfl
@[simp] theorem hc4MultiClutchScope_inl (a : m) :
    hc4MultiClutchScope eqs ineqs (Sum.inl a) =
      Set.range (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ)) := rfl
@[simp] theorem hc4MultiClutchScope_inr_inl (i : ι₁) :
    hc4MultiClutchScope eqs ineqs (Sum.inr (Sum.inl i)) = (eqs i).1.vars ∪ (eqs i).2.vars := rfl
@[simp] theorem hc4MultiClutchScope_inr_inr (j : ι₂) :
    hc4MultiClutchScope eqs ineqs (Sum.inr (Sum.inr j)) = (ineqs j).1.vars := rfl

/-- Target constraint set associated to `idx : m ⊕ ι₁ ⊕ ι₂` of `hc4MultiClutchContractor`. -/
def hc4MultiClutchTargetSet : m ⊕ ι₁ ⊕ ι₂ → Set (ιₓ ⊕ m × ιᵧ → ℝ)
  | Sum.inl a => {w | (fun j : ιᵧ ↦ w (Sum.inr (a, j))) ∈ (C a : Set (ιᵧ → ℝ))}
  | Sum.inr (Sum.inl i) => {w | (eqs i).1.eval w = (eqs i).2.eval w}
  | Sum.inr (Sum.inr j) =>
    {w | (ineqs j).2.1 ≤ (ineqs j).1.eval w ∧ (ineqs j).1.eval w ≤ (ineqs j).2.2}

section MultiContractor
variable [DecidableEq ιₓ] [DecidableEq ιᵧ] [DecidableEq m]

/-- Multi-categorical coupled contractor family attaching cylindrical `CLUTCH` to each `a : m`
alongside `hc4ReviseEq` and `hc4ReviseIcc`. -/
noncomputable def hc4MultiClutchContractor :
    m ⊕ ι₁ ⊕ ι₂ → Interval (ιₓ ⊕ m × ιᵧ → ℝ) → Interval (ιₓ ⊕ m × ιᵧ → ℝ)
  | Sum.inl a => cylindricalContractor (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ)) (clutch (C a))
  | Sum.inr (Sum.inl i) => hc4ReviseEq (eqs i).1 (eqs i).2
  | Sum.inr (Sum.inr j) => hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2
@[simp] theorem hc4MultiClutchContractor_inl (a : m) :
    hc4MultiClutchContractor C eqs ineqs (Sum.inl a) =
      cylindricalContractor (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ)) (clutch (C a)) := rfl
@[simp] theorem hc4MultiClutchContractor_inr_inl (i : ι₁) :
    hc4MultiClutchContractor C eqs ineqs (Sum.inr (Sum.inl i)) =
      hc4ReviseEq (eqs i).1 (eqs i).2 := rfl
@[simp] theorem hc4MultiClutchContractor_inr_inr (j : ι₂) :
    hc4MultiClutchContractor C eqs ineqs (Sum.inr (Sum.inr j)) =
      hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2 := rfl

/-- Every component of `hc4MultiClutchContractor` is a contractor for `hc4MultiClutchTargetSet`. -/
theorem isContractor_hc4MultiClutchContractor (idx : m ⊕ ι₁ ⊕ ι₂) :
    IsContractor (hc4MultiClutchTargetSet C eqs ineqs idx)
      (hc4MultiClutchContractor C eqs ineqs idx) := by
  rcases idx with a | i | j
  · exact isContractor_cylindricalContractor
      (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2) (isContractor_clutch (C a))
  · exact isContractor_hc4ReviseEq _ _
  · exact isContractor_hc4ReviseIcc _ _ _
/-- Every component of `hc4MultiClutchContractor` is contractive. -/
theorem hc4MultiClutchContractor_le (idx : m ⊕ ι₁ ⊕ ι₂) (B : Interval (ιₓ ⊕ m × ιᵧ → ℝ)) :
    hc4MultiClutchContractor C eqs ineqs idx B ≤ B :=
  (isContractor_hc4MultiClutchContractor C eqs ineqs idx).le B
/-- Every component of `hc4MultiClutchContractor` is scope-local to `hc4MultiClutchScope`. -/
theorem isScopeLocal_hc4MultiClutchContractor (idx : m ⊕ ι₁ ⊕ ι₂) :
    IsScopeLocal (hc4MultiClutchScope eqs ineqs idx)
      (hc4MultiClutchContractor C eqs ineqs idx) := by
  rcases idx with a | i | j
  · exact isScopeLocal_cylindricalContractor
      (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ)) Subset.rfl (clutch (C a))
  · exact isScopeLocal_hc4ReviseEq subset_union_left subset_union_right
  · exact isScopeLocal_hc4ReviseIcc _ _ Subset.rfl

section MultiAwake
variable [Fintype m] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Simultaneous fixed-point stationarity upon termination (`st.awake = ∅`) of multi-categorical
coupled `HC4Revise` + per-variable `CLUTCH` awake-set propagation. -/
theorem hc4MultiClutch_awakeReachable_fixedPoint_of_awake_eq_empty
    {B₀ : Interval ((ιₓ → ℝ) × (m × ιᵧ → ℝ))} {st : AwakeState (ιₓ ⊕ m × ιᵧ → ℝ) (m ⊕ ι₁ ⊕ ι₂)}
    (hr : AwakeReachable (hc4MultiClutchContractor C eqs ineqs) (hc4MultiClutchScope eqs ineqs)
      (intervalToSumBox B₀) st) (hemp : st.awake = ∅) :
    (∀ a : m, cylindricalContractor (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ))
        (clutch (C a)) st.box = st.box) ∧
      (∀ i, hc4ReviseEq (eqs i).1 (eqs i).2 st.box = st.box) ∧
      (∀ j, hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2 st.box = st.box) := by
  have hfix := hr.forall_fixedPoint_of_awake_eq_empty (hc4MultiClutchContractor_le C eqs ineqs)
    (isScopeLocal_hc4MultiClutchContractor C eqs ineqs) hemp
  exact ⟨fun a ↦ hfix (Sum.inl a), fun i ↦ hfix (Sum.inr (Sum.inl i)),
    fun j ↦ hfix (Sum.inr (Sum.inr j))⟩

/-- Finite-family termination guarantee for multi-categorical coupled `HC4Revise` + per-variable
`CLUTCH` awake-set propagation over any closed finite box family `R`. -/
theorem exists_hc4MultiClutch_awakeReachable_fixedPoint_of_closed
    {R : Finset (Interval (ιₓ ⊕ m × ιᵧ → ℝ))} {B₀ : Interval ((ιₓ → ℝ) × (m × ιᵧ → ℝ))}
    (hB₀ : intervalToSumBox B₀ ∈ R)
    (hclosed : ∀ idx, ∀ B ∈ R, hc4MultiClutchContractor C eqs ineqs idx B ∈ R) :
    ∃ st : AwakeState (ιₓ ⊕ m × ιᵧ → ℝ) (m ⊕ ι₁ ⊕ ι₂),
      AwakeReachable (hc4MultiClutchContractor C eqs ineqs) (hc4MultiClutchScope eqs ineqs)
        (intervalToSumBox B₀) st ∧ st.awake = ∅ ∧
      (∀ a : m, cylindricalContractor (fun j : ιᵧ ↦ (Sum.inr (a, j) : ιₓ ⊕ m × ιᵧ))
          (clutch (C a)) st.box = st.box) ∧
      (∀ i, hc4ReviseEq (eqs i).1 (eqs i).2 st.box = st.box) ∧
      (∀ j, hc4ReviseIcc (ineqs j).1 (ineqs j).2.1 (ineqs j).2.2 st.box = st.box) := by
  obtain ⟨st, hr, hemp, _⟩ := exists_awakeReachable_fixedPoint_of_closed
    (hc4MultiClutchContractor_le C eqs ineqs)
    (isScopeLocal_hc4MultiClutchContractor C eqs ineqs) hB₀ hclosed
  exact ⟨st, hr, hemp,
    hc4MultiClutch_awakeReachable_fixedPoint_of_awake_eq_empty C eqs ineqs hr hemp⟩
end MultiAwake
end MultiContractor
end MultiOps

/-- Preservation of `(multiCategoricalProblem boxX boxY obj constr cLo cHi C).feasibleSet` along
multi-categorical coupled `HC4Revise` + per-variable `CLUTCH` awake-set propagation. -/
theorem hc4MultiClutch_awakeReachable_feasibleSet_subset [DecidableEq ιₓ] [DecidableEq ιᵧ]
    {m ι₁ ι₂ : Type*} [Fintype m] [DecidableEq m] [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂]
    (boxX : NonemptyInterval (ιₓ → ℝ)) (boxY : m → NonemptyInterval (ιᵧ → ℝ))
    (obj : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → ℝ) (constr : (ιₓ → ℝ) → (m → ιᵧ → ℝ) → (κ → ℝ))
    (cLo cHi : κ → ℝ) (C : m → Finset (ιᵧ → ℝ))
    {eqs : ι₁ → IntervalExpr (ιₓ ⊕ m × ιᵧ) × IntervalExpr (ιₓ ⊕ m × ιᵧ)}
    {ineqs : ι₂ → IntervalExpr (ιₓ ⊕ m × ιᵧ) × ℝ × ℝ}
    (heqs : ∀ i x y,
      (multiCategoricalProblem boxX boxY obj constr cLo cHi C).IsConstraintFeasible x y →
        (eqs i).1.eval (Sum.elim x y) = (eqs i).2.eval (Sum.elim x y))
    (hineqs : ∀ j x y,
      (multiCategoricalProblem boxX boxY obj constr cLo cHi C).IsConstraintFeasible x y →
        (ineqs j).2.1 ≤ (ineqs j).1.eval (Sum.elim x y) ∧
          (ineqs j).1.eval (Sum.elim x y) ≤ (ineqs j).2.2)
    {B₀ : Interval ((ιₓ → ℝ) × (m × ιᵧ → ℝ))} {st : AwakeState (ιₓ ⊕ m × ιᵧ → ℝ) (m ⊕ ι₁ ⊕ ι₂)}
    (hr : AwakeReachable (hc4MultiClutchContractor C eqs ineqs) (hc4MultiClutchScope eqs ineqs)
      (intervalToSumBox B₀) st) :
    (B₀ : Set ((ιₓ → ℝ) × (m × ιᵧ → ℝ))) ∩
        (multiCategoricalProblem boxX boxY obj constr cLo cHi C).feasibleSet ⊆
      (sumBoxToInterval st.box : Set ((ιₓ → ℝ) × (m × ιᵧ → ℝ))) := by
  intro z ⟨hzB, hzF⟩
  have hfeas := (multiCategoricalProblem boxX boxY obj constr cLo cHi C).isFeasible_iff.1
    ((multiCategoricalProblem boxX boxY obj constr cLo cHi C).mem_feasibleSet_iff.1 hzF)
  have hcat : z.2 ∈ ⋂ a : m, {y : m × ιᵧ → ℝ | (fun j ↦ y (a, j)) ∈ (C a : Set (ιᵧ → ℝ))} :=
    (multiClutch_inter_eq_multiCatalog C).symm ▸ hfeas.2.2.2
  have hmem_all : Sum.elim z.1 z.2 ∈ ⋂ idx, hc4MultiClutchTargetSet C eqs ineqs idx := by
    rw [mem_iInter]; rintro (a | i | j)
    exacts [mem_iInter.1 hcat a, heqs i z.1 z.2 hfeas.2.2.1, hineqs j z.1 z.2 hfeas.2.2.1]
  exact mem_sumBoxToInterval_iff.2 (hr.inter_iInter_subset
    (isContractor_hc4MultiClutchContractor C eqs ineqs)
    ⟨sum_elim_mem_intervalToSumBox_iff.2 hzB, hmem_all⟩)

end MultiCatalogAwakePropagation

/-! #### OBBT dynamic filter -/

/-- Optimization-Based Bound Tightening (OBBT) dynamic filter lifted to `(ιₓ → ℝ) × (ιᵧ → ℝ)`,
tightening each continuous and categorical property coordinate via `obbtContractor`. -/
noncomputable def obbtDynamicFilter
    (R : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    (ub : EReal) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ)) :=
  sumBoxToInterval (obbtContractor
    (fun sSum ↦ (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ Sum.elim z.1 z.2) ''
      R ub (sumBoxToNonemptyInterval sSum)) (intervalToSumBox B))

/-- Unfolded bridge definition of `obbtDynamicFilter`. -/
theorem obbtDynamicFilter_def
    (R : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    (ub : EReal) (B : Interval ((ιₓ → ℝ) × (ιᵧ → ℝ))) :
    obbtDynamicFilter R ub B = sumBoxToInterval (obbtContractor
      (fun sSum ↦ (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ Sum.elim z.1 z.2) ''
        R ub (sumBoxToNonemptyInterval sSum)) (intervalToSumBox B)) := rfl

@[simp] theorem obbtDynamicFilter_bot
    (R : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))
    (ub : EReal) : obbtDynamicFilter R ub ⊥ = ⊥ := by
  rw [obbtDynamicFilter_def, intervalToSumBox_bot, obbtContractor_bot, sumBoxToInterval_bot]

/-- When the local outer relaxation `R ub s` is empty, `obbtDynamicFilter R ub s` prunes `s` to
`⊥`. -/
theorem obbtDynamicFilter_of_eq_empty
    {R : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    {ub : EReal} {s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))} (hemp : R ub s = ∅) :
    obbtDynamicFilter R ub s = ⊥ := by
  rw [obbtDynamicFilter_def, intervalToSumBox_coe]
  have hempSum : (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ Sum.elim z.1 z.2) ''
      R ub (sumBoxToNonemptyInterval (nonemptyIntervalToSumBox s)) = ∅ := by
    rw [sumBoxToNonemptyInterval_nonemptyIntervalToSumBox, hemp, image_empty]
  rw [obbtContractor_of_eq_empty hempSum, sumBoxToInterval_bot]

/-- Soundness of `obbtDynamicFilter`: whenever `R ub s` sandwiches
`(s : Set _) ∩ P.constraintSet ∩ P.cutoffSet ub ε` inside `(s : Set _)`, `obbtDynamicFilter R`
satisfies `IsDynamicFilterRule P ε`. -/
theorem isDynamicFilterRule_obbtDynamicFilter (P : MixedCategoricalProblem ιₓ ιᵧ κ) (ε : ℝ)
    {R : EReal → NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ)) → Set ((ιₓ → ℝ) × (ιᵧ → ℝ))}
    (hR : ∀ ub (s : NonemptyInterval ((ιₓ → ℝ) × (ιᵧ → ℝ))),
      (s : Set ((ιₓ → ℝ) × (ιᵧ → ℝ))) ∩ P.constraintSet ∩ P.cutoffSet ub ε ⊆ R ub s ∧
        R ub s ⊆ (s : Set ((ιₓ → ℝ) × (ιᵧ → ℝ)))) :
    IsDynamicFilterRule P ε (obbtDynamicFilter R) := by
  intro ub
  let S₀ : Set (ιₓ ⊕ ιᵧ → ℝ) :=
    (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ Sum.elim z.1 z.2) '' (P.constraintSet ∩ P.cutoffSet ub ε)
  have hS₀ : P.constraintSet ∩ P.cutoffSet ub ε =
      {z : (ιₓ → ℝ) × (ιᵧ → ℝ) | Sum.elim z.1 z.2 ∈ S₀} := by
    ext ⟨x, y⟩
    refine ⟨fun h ↦ ⟨(x, y), h, rfl⟩, fun ⟨z, hz, heq⟩ ↦ ?_⟩
    have hz_eq : z = (x, y) := Prod.ext (by ext i; exact congrFun heq (Sum.inl i))
      (by ext j; exact congrFun heq (Sum.inr j))
    exact hz_eq ▸ hz
  have hObbt : IsContractor S₀ (obbtContractor fun sSum ↦
      (fun z : (ιₓ → ℝ) × (ιᵧ → ℝ) ↦ Sum.elim z.1 z.2) '' R ub (sumBoxToNonemptyInterval sSum)) :=
    isContractor_obbtContractor fun sSum ↦
      ⟨by rintro _ ⟨hs, z, hzS, rfl⟩
          exact ⟨z, (hR ub _).1 ⟨⟨mem_sumBoxToNonemptyInterval_iff.2 hs, hzS.1⟩, hzS.2⟩, rfl⟩,
       by rintro _ ⟨z, hzR, rfl⟩; exact mem_sumBoxToNonemptyInterval_iff.1 ((hR ub _).2 hzR)⟩
  rw [hS₀]; exact isContractor_conj_sumBox hObbt

end Filtering


end Papers.arxiv_2104_03652
