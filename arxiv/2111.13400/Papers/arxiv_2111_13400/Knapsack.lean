module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Leitner, Ivana Ljubić, Michele
   Monaci, Markus Sinnl, Kübra Tanınmış, "An Exact Method for Fortification Games",
   arXiv:2111.13400, https://arxiv.org/abs/2111.13400, DOI:
   https://doi.org/10.1016/j.ejor.2022.10.038. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13400.Separation
public import Papers.arxiv_2111_13400.Strengthening

import Papers.arxiv_2111_13400.Algorithms

/-!
# Three-Level 0-1 Fortification Games: Knapsack Fortification Game

Canonical formulation of the Knapsack Fortification Game (KFG), duality with the minimization
game model via down-monotonicity, single-level maximization fortification-cut reformulation,
and LP-relaxation and capacity-pruning dual bounds for enumerative cut strengthening from
Sections 4.1 and 5.1.1 of Markus Leitner, Ivana Ljubić, Michele Monaci, Markus Sinnl, and
Kübra Tanınmış, *An Exact Method for Fortification Games* (`arXiv:2111.13400v2`,
`main_v2.tex`).

## Main declarations

- **Canonical KFG carrier and feasible sets**: `FortificationGame.KnapsackFortificationGame`,
  `KnapsackFortificationGame.knapsackRecourseSet`,
  `KnapsackFortificationGame.kfgProhibitedRecourseSet`, `KnapsackFortificationGame.kfgFortSet`,
  `KnapsackFortificationGame.kfgInterdictSet`, `KnapsackFortificationGame.kfgInterdictSetAt`,
  `KnapsackFortificationGame.kfgRecourseVal`, `KnapsackFortificationGame.kfgFortVal`,
  `KnapsackFortificationGame.kfgOptVal`, `knapsackRecourseSet_nonempty`,
  `isBinaryVec_of_mem_knapsackRecourseSet`, `knapsackRecourseSet_downMonotone`.
- **Duality bridge to `FortificationGame`**: `KnapsackFortificationGame.toFortificationGame`,
  `KnapsackFortificationGame.kfgRecourseVal_eq_neg_interdictVal`,
  `KnapsackFortificationGame.kfgFortVal_eq_neg_fortVal`,
  `KnapsackFortificationGame.kfgOptVal_eq_neg_optVal`,
  `KnapsackFortificationGame.kfg_extremePointsRecourse_eq`,
  `KnapsackFortificationGame.kfg_sepOptVal_eq_neg_kfgFortVal`.
- **Maximization single-level fortification-cut reformulation**:
  `KnapsackFortificationGame.kfgFortCutRHS`, `KnapsackFortificationGame.IsKfgFortCutFeasible`,
  `KnapsackFortificationGame.kfgFortCutReformOptVal`,
  `KnapsackFortificationGame.isKfgFortCutFeasible_iff_neg_isFortCutFeasible`,
  `KnapsackFortificationGame.kfgFortCut_valid`,
  `KnapsackFortificationGame.kfgFortVal_eq_sInf_kfgFortCutRHS`,
  `KnapsackFortificationGame.isKfgFortCutFeasible_iff`,
  `KnapsackFortificationGame.kfgOptVal_eq_kfgFortCutReformOptVal`,
  `KnapsackFortificationGame.exists_isMaxOn_kfgFortCutReform`.
- **LP relaxation dual bound and capacity pruning**: `KnapsackFortificationGame.kfgLPRelaxSet`,
  `KnapsackFortificationGame.kfgLPRelaxVal`, `KnapsackFortificationGame.kfgPenaltyLPRelaxSet`,
  `KnapsackFortificationGame.kfgPenaltyLPRelaxVal`,
  `KnapsackFortificationGame.kfgRecourseVal_le_kfgLPRelaxVal`,
  `KnapsackFortificationGame.kfgPenaltyLPRelaxVal_eq_neg_kfgLPRelaxVal`,
  `KnapsackFortificationGame.neg_kfgLPRelaxVal_le_interdictVal`,
  `KnapsackFortificationGame.isEnumStrengtheningCoeff_of_kfgLPRelaxVal`,
  `KnapsackFortificationGame.not_exists_mem_knapsackRecourseSet_of_capacity_lt_sum`,
  `KnapsackFortificationGame.isEnumCoeffCond_of_sum_weight_le_capacity`.
- **Intended-domain witness**: `KnapsackFortificationGame.threeItemKnapsack` and
  `KnapsackFortificationGame.threeItemKnapsack_spec`.

## Source correspondence

Covers `main_v2.tex`:
- Section 4.1 (`\label{section:KIF}`, lines 923–957): `KnapsackFortificationGame`, the
  max–min–max knapsack formulation (lines 944–949), `\eqref{eq:KFG_interdiction}`, penalty
  duality via down-monotonicity (line 950), and the single-level maximization fortification-cut
  reformulation (lines 951–954).
- Section 5.1.1 (lines 1017–1042, in particular lines 1038–1041): separation bridge (`(SEP)`),
  LP relaxation dual bound for enumerative cut strengthening, and capacity-based subset pruning.

-/

@[expose] public section

namespace Papers.arxiv_2111_13400

namespace FortificationGame

/-- A three-level 0-1 knapsack fortification game over item index type `N`, storing item
profits `d`, item weights `a`, knapsack capacity `b`, fortification costs `f`, interdiction
costs `g`, fortification budget `B_F`, and interdiction budget `B_I`. -/
@[ext]
structure KnapsackFortificationGame (N : Type*) where
  /-- Item profit `d_i` for each `i ∈ N`. -/
  profit : N → ℝ
  /-- Item weight `a_i` for each `i ∈ N`. -/
  weight : N → ℝ
  /-- Knapsack capacity `b`. -/
  capacity : ℝ
  /-- Fortification cost `f_i` for each `i ∈ N`. -/
  fortCost : N → ℝ
  /-- Interdiction cost `g_i` for each `i ∈ N`. -/
  interdictCost : N → ℝ
  /-- Fortification budget `B_F`. -/
  fortBudget : ℝ
  /-- Interdiction budget `B_I`. -/
  interdictBudget : ℝ

namespace KnapsackFortificationGame

/-! ### Canonical KFG feasible sets and value functions -/

section Definitions

variable {N : Type*} [Fintype N]

/-- Nominal 0-1 knapsack recourse feasible set `Y = {y ∈ {0, 1}^N : a ⬝ᵥ y ≤ b}`. -/
def knapsackRecourseSet (K : KnapsackFortificationGame N) : Set (N → ℝ) :=
  {y | Optimization.IsBinaryVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity}
lemma knapsackRecourseSet_def (K : KnapsackFortificationGame N) : K.knapsackRecourseSet =
    {y | Optimization.IsBinaryVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity} := rfl
@[simp, grind =] lemma mem_knapsackRecourseSet_iff (K : KnapsackFortificationGame N)
    {y : N → ℝ} : y ∈ K.knapsackRecourseSet ↔
      Optimization.IsBinaryVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity := Iff.rfl

/-- Prohibited knapsack recourse set `Y(x) = {y ∈ Y : ∀ i, y i ≤ 1 - x i}`. -/
def kfgProhibitedRecourseSet (K : KnapsackFortificationGame N) (x : N → ℝ) : Set (N → ℝ) :=
  {y ∈ K.knapsackRecourseSet | ∀ i, y i ≤ 1 - x i}
lemma kfgProhibitedRecourseSet_def (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.kfgProhibitedRecourseSet x = {y ∈ K.knapsackRecourseSet | ∀ i, y i ≤ 1 - x i} := rfl
@[simp, grind =] lemma mem_kfgProhibitedRecourseSet_iff (K : KnapsackFortificationGame N)
    {x y : N → ℝ} :
    y ∈ K.kfgProhibitedRecourseSet x ↔ y ∈ K.knapsackRecourseSet ∧ ∀ i, y i ≤ 1 - x i := Iff.rfl

/-- Set `W` of feasible binary fortification strategies `w : N → ℝ` with `f ⬝ᵥ w ≤ B_F`. -/
def kfgFortSet (K : KnapsackFortificationGame N) : Set (N → ℝ) :=
  {w | Optimization.IsBinaryVec w ∧ K.fortCost ⬝ᵥ w ≤ K.fortBudget}
lemma kfgFortSet_def (K : KnapsackFortificationGame N) :
    K.kfgFortSet = {w | Optimization.IsBinaryVec w ∧ K.fortCost ⬝ᵥ w ≤ K.fortBudget} := rfl
@[simp, grind =] lemma mem_kfgFortSet_iff (K : KnapsackFortificationGame N) {w : N → ℝ} :
    w ∈ K.kfgFortSet ↔ Optimization.IsBinaryVec w ∧ K.fortCost ⬝ᵥ w ≤ K.fortBudget := Iff.rfl

/-- Set `X` of feasible binary interdiction strategies `x : N → ℝ` with `g ⬝ᵥ x ≤ B_I`. -/
def kfgInterdictSet (K : KnapsackFortificationGame N) : Set (N → ℝ) :=
  {x | Optimization.IsBinaryVec x ∧ K.interdictCost ⬝ᵥ x ≤ K.interdictBudget}
lemma kfgInterdictSet_def (K : KnapsackFortificationGame N) : K.kfgInterdictSet =
    {x | Optimization.IsBinaryVec x ∧ K.interdictCost ⬝ᵥ x ≤ K.interdictBudget} := rfl
@[simp, grind =] lemma mem_kfgInterdictSet_iff (K : KnapsackFortificationGame N) {x : N → ℝ} :
    x ∈ K.kfgInterdictSet ↔
      Optimization.IsBinaryVec x ∧ K.interdictCost ⬝ᵥ x ≤ K.interdictBudget := Iff.rfl

/-- Set `X(w)` of interdiction strategies `x ∈ X` respecting fortification `w` via `x ≤ 1 - w`. -/
def kfgInterdictSetAt (K : KnapsackFortificationGame N) (w : N → ℝ) : Set (N → ℝ) :=
  {x ∈ K.kfgInterdictSet | ∀ i, x i ≤ 1 - w i}
lemma kfgInterdictSetAt_def (K : KnapsackFortificationGame N) (w : N → ℝ) :
    K.kfgInterdictSetAt w = {x ∈ K.kfgInterdictSet | ∀ i, x i ≤ 1 - w i} := rfl
@[simp, grind =] lemma mem_kfgInterdictSetAt_iff (K : KnapsackFortificationGame N)
    {w x : N → ℝ} :
    x ∈ K.kfgInterdictSetAt w ↔ x ∈ K.kfgInterdictSet ∧ ∀ i, x i ≤ 1 - w i := Iff.rfl

/-- Third-level KFG maximization recourse value `sup_{y ∈ Y(x)} d ⬝ᵥ y`. -/
noncomputable def kfgRecourseVal (K : KnapsackFortificationGame N) (x : N → ℝ) : ℝ :=
  sSup ((fun y ↦ K.profit ⬝ᵥ y) '' K.kfgProhibitedRecourseSet x)
lemma kfgRecourseVal_def (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.kfgRecourseVal x = sSup ((fun y ↦ K.profit ⬝ᵥ y) '' K.kfgProhibitedRecourseSet x) := rfl
@[simp, grind =] lemma kfgRecourseVal_apply (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.kfgRecourseVal x = sSup ((fun y ↦ K.profit ⬝ᵥ y) '' K.kfgProhibitedRecourseSet x) := rfl

/-- Second-level KFG fortification value `inf_{x ∈ X(w)} kfgRecourseVal K x`. -/
noncomputable def kfgFortVal (K : KnapsackFortificationGame N) (w : N → ℝ) : ℝ :=
  sInf (K.kfgRecourseVal '' K.kfgInterdictSetAt w)
lemma kfgFortVal_def (K : KnapsackFortificationGame N) (w : N → ℝ) :
    K.kfgFortVal w = sInf (K.kfgRecourseVal '' K.kfgInterdictSetAt w) := rfl
@[simp, grind =] lemma kfgFortVal_apply (K : KnapsackFortificationGame N) (w : N → ℝ) :
    K.kfgFortVal w = sInf (K.kfgRecourseVal '' K.kfgInterdictSetAt w) := rfl

/-- Optimal three-level KFG objective value `sup_{w ∈ W} kfgFortVal K w`. -/
noncomputable def kfgOptVal (K : KnapsackFortificationGame N) : ℝ :=
  sSup (K.kfgFortVal '' K.kfgFortSet)
lemma kfgOptVal_def (K : KnapsackFortificationGame N) :
    K.kfgOptVal = sSup (K.kfgFortVal '' K.kfgFortSet) := rfl
@[simp, grind =] lemma kfgOptVal_apply (K : KnapsackFortificationGame N) :
    K.kfgOptVal = sSup (K.kfgFortVal '' K.kfgFortSet) := rfl

end Definitions

/-! ### Structural properties of knapsack feasible sets -/

section StructuralProperties

variable {N : Type*} [Fintype N] (K : KnapsackFortificationGame N)

/-- Every vector in `K.knapsackRecourseSet` is binary. -/
theorem isBinaryVec_of_mem_knapsackRecourseSet :
    ∀ y ∈ K.knapsackRecourseSet, Optimization.IsBinaryVec y := fun _ hy ↦ hy.1

/-- When `0 ≤ K.capacity`, `0 ∈ K.knapsackRecourseSet`, so `K.knapsackRecourseSet` is nonempty. -/
theorem knapsackRecourseSet_nonempty (hb : 0 ≤ K.capacity) : K.knapsackRecourseSet.Nonempty :=
  ⟨0, Optimization.isBinaryVec_zero, by simpa using hb⟩

/-- When item weights are nonnegative, `K.knapsackRecourseSet` is down-monotone over binary
vectors. -/
theorem knapsackRecourseSet_downMonotone (ha : ∀ i, 0 ≤ K.weight i) :
    ∀ y ∈ K.knapsackRecourseSet, ∀ y',
      Optimization.IsBinaryVec y' → y' ≤ y → y' ∈ K.knapsackRecourseSet := by
  intro y hy y' hy' hle
  rw [mem_knapsackRecourseSet_iff] at hy ⊢
  exact ⟨hy', le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (ha i)) hy.2⟩

/-- The knapsack recourse feasible set `K.knapsackRecourseSet` is finite. -/
theorem finite_knapsackRecourseSet : K.knapsackRecourseSet.Finite :=
  finite_setOf_isBinaryVec.subset K.isBinaryVec_of_mem_knapsackRecourseSet
/-- The prohibited knapsack recourse set `K.kfgProhibitedRecourseSet x` is finite. -/
theorem finite_kfgProhibitedRecourseSet (x : N → ℝ) : (K.kfgProhibitedRecourseSet x).Finite :=
  K.finite_knapsackRecourseSet.subset fun _ hy ↦ hy.1
/-- The KFG fortification feasible set `K.kfgFortSet` is finite. -/
theorem finite_kfgFortSet : K.kfgFortSet.Finite :=
  finite_setOf_isBinaryVec.subset fun _ hw ↦ hw.1
/-- The KFG interdiction feasible set `K.kfgInterdictSet` is finite. -/
theorem finite_kfgInterdictSet : K.kfgInterdictSet.Finite :=
  finite_setOf_isBinaryVec.subset fun _ hx ↦ hx.1
/-- For any fortification `w`, `K.kfgInterdictSetAt w` is finite. -/
theorem finite_kfgInterdictSetAt (w : N → ℝ) : (K.kfgInterdictSetAt w).Finite :=
  K.finite_kfgInterdictSet.subset fun _ hx ↦ hx.1

/-- For `y ∈ K.kfgProhibitedRecourseSet x`, `K.profit ⬝ᵥ y ≤ K.kfgRecourseVal x`. -/
theorem dotProduct_le_kfgRecourseVal {x y : N → ℝ} (hy : y ∈ K.kfgProhibitedRecourseSet x) :
    K.profit ⬝ᵥ y ≤ K.kfgRecourseVal x :=
  le_csSup ((K.finite_kfgProhibitedRecourseSet x).image _).bddAbove ⟨y, hy, rfl⟩
/-- Upper-bound principle for `K.kfgRecourseVal`. -/
theorem kfgRecourseVal_le {x : N → ℝ} (hne : (K.kfgProhibitedRecourseSet x).Nonempty) {a : ℝ}
    (h : ∀ y ∈ K.kfgProhibitedRecourseSet x, K.profit ⬝ᵥ y ≤ a) : K.kfgRecourseVal x ≤ a :=
  csSup_le (hne.image _) fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ h y hy
/-- For any `x ∈ K.kfgInterdictSetAt w`, `K.kfgFortVal w ≤ K.kfgRecourseVal x`. -/
theorem kfgFortVal_le_kfgRecourseVal {w x : N → ℝ} (hx : x ∈ K.kfgInterdictSetAt w) :
    K.kfgFortVal w ≤ K.kfgRecourseVal x :=
  csInf_le ((K.finite_kfgInterdictSetAt w).image _).bddBelow ⟨x, hx, rfl⟩
/-- Lower-bound principle for `K.kfgFortVal`. -/
theorem le_kfgFortVal {w : N → ℝ} (hne : (K.kfgInterdictSetAt w).Nonempty) {a : ℝ}
    (h : ∀ x ∈ K.kfgInterdictSetAt w, a ≤ K.kfgRecourseVal x) : a ≤ K.kfgFortVal w :=
  le_csInf (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx
/-- For any `w ∈ K.kfgFortSet`, `K.kfgFortVal w ≤ K.kfgOptVal`. -/
theorem kfgFortVal_le_kfgOptVal {w : N → ℝ} (hw : w ∈ K.kfgFortSet) :
    K.kfgFortVal w ≤ K.kfgOptVal :=
  le_csSup (K.finite_kfgFortSet.image _).bddAbove ⟨w, hw, rfl⟩
/-- Upper-bound principle for `K.kfgOptVal`. -/
theorem kfgOptVal_le (hne : K.kfgFortSet.Nonempty) {a : ℝ}
    (h : ∀ w ∈ K.kfgFortSet, K.kfgFortVal w ≤ a) : K.kfgOptVal ≤ a :=
  csSup_le (hne.image _) fun _ ⟨w, hw, hEq⟩ ↦ hEq ▸ h w hw

end StructuralProperties

/-! ### Duality bridge to `FortificationGame` -/

section Bridge

variable {N : Type*} [Fintype N]

/-- Canonical minimization `FortificationGame N` corresponding to a knapsack fortification game
`K` by negating profits (`recourseCost := -K.profit`, `deprecCost := K.profit`). -/
def toFortificationGame (K : KnapsackFortificationGame N) : FortificationGame N where
  fortCost := K.fortCost
  interdictCost := K.interdictCost
  deprecCost := K.profit
  recourseCost := -K.profit
  fortBudget := K.fortBudget
  interdictBudget := K.interdictBudget
  recourseSet := K.knapsackRecourseSet

lemma toFortificationGame_def (K : KnapsackFortificationGame N) :
    K.toFortificationGame = FortificationGame.mk K.fortCost K.interdictCost K.profit (-K.profit)
      K.fortBudget K.interdictBudget K.knapsackRecourseSet := rfl

@[simp, grind =] lemma toFortificationGame_fortCost (K : KnapsackFortificationGame N) :
    K.toFortificationGame.fortCost = K.fortCost := rfl
@[simp, grind =] lemma toFortificationGame_interdictCost (K : KnapsackFortificationGame N) :
    K.toFortificationGame.interdictCost = K.interdictCost := rfl
@[simp, grind =] lemma toFortificationGame_deprecCost (K : KnapsackFortificationGame N) :
    K.toFortificationGame.deprecCost = K.profit := rfl
@[simp, grind =] lemma toFortificationGame_recourseCost (K : KnapsackFortificationGame N) :
    K.toFortificationGame.recourseCost = -K.profit := rfl
@[simp, grind =] lemma toFortificationGame_fortBudget (K : KnapsackFortificationGame N) :
    K.toFortificationGame.fortBudget = K.fortBudget := rfl
@[simp, grind =] lemma toFortificationGame_interdictBudget (K : KnapsackFortificationGame N) :
    K.toFortificationGame.interdictBudget = K.interdictBudget := rfl
@[simp, grind =] lemma toFortificationGame_recourseSet (K : KnapsackFortificationGame N) :
    K.toFortificationGame.recourseSet = K.knapsackRecourseSet := rfl

@[simp, grind =] theorem toFortificationGame_fortSet (K : KnapsackFortificationGame N) :
    K.toFortificationGame.fortSet = K.kfgFortSet := by
  ext w; simp only [FortificationGame.mem_fortSet_iff, mem_kfgFortSet_iff,
    toFortificationGame_fortCost, toFortificationGame_fortBudget]
@[simp, grind =] theorem toFortificationGame_interdictSet (K : KnapsackFortificationGame N) :
    K.toFortificationGame.interdictSet = K.kfgInterdictSet := by
  ext x; simp only [FortificationGame.mem_interdictSet_iff, mem_kfgInterdictSet_iff,
    toFortificationGame_interdictCost, toFortificationGame_interdictBudget]
@[simp, grind =] theorem toFortificationGame_interdictSetAt (K : KnapsackFortificationGame N)
    (w : N → ℝ) : K.toFortificationGame.interdictSetAt w = K.kfgInterdictSetAt w := by
  ext x; simp only [FortificationGame.mem_interdictSetAt_iff, mem_kfgInterdictSetAt_iff,
    toFortificationGame_interdictSet]
@[simp, grind =] theorem toFortificationGame_prohibitedRecourseSet
    (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.toFortificationGame.prohibitedRecourseSet x = K.kfgProhibitedRecourseSet x := by
  ext y; simp only [FortificationGame.mem_prohibitedRecourseSet_iff,
    mem_kfgProhibitedRecourseSet_iff, toFortificationGame_recourseSet]

private lemma sSup_eq_neg_sInf_neg_image {α : Type*} (f : α → ℝ) (s : Set α)
    (hbdd : BddAbove (f '' s)) : sSup (f '' s) = -sInf ((fun a ↦ -f a) '' s) := by
  by_cases hne : s.Nonempty
  · have hbdd_neg : BddBelow ((fun a ↦ -f a) '' s) := by
      obtain ⟨b, hb⟩ := hbdd
      exact ⟨-b, by rintro _ ⟨a, ha, rfl⟩; exact neg_le_neg (hb ⟨a, ha, rfl⟩)⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hne.image f) ?_
      rintro _ ⟨a, ha, rfl⟩; exact le_neg.mp (csInf_le hbdd_neg ⟨a, ha, rfl⟩)
    · refine neg_le.mp (le_csInf (hne.image _) ?_)
      rintro _ ⟨a, ha, rfl⟩; exact neg_le_neg (le_csSup hbdd ⟨a, ha, rfl⟩)
  · have hemp : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Set.image_empty, Set.image_empty, Real.sSup_empty, Real.sInf_empty, neg_zero]

private lemma sInf_eq_neg_sSup_neg_image {α : Type*} (f : α → ℝ) (s : Set α)
    (hbdd : BddBelow (f '' s)) : sInf (f '' s) = -sSup ((fun a ↦ -f a) '' s) := by
  by_cases hne : s.Nonempty
  · have hbdd_neg : BddAbove ((fun a ↦ -f a) '' s) := by
      obtain ⟨b, hb⟩ := hbdd
      exact ⟨-b, by rintro _ ⟨a, ha, rfl⟩; exact neg_le_neg (hb ⟨a, ha, rfl⟩)⟩
    refine le_antisymm ?_ ?_
    · refine le_neg.mp (csSup_le (hne.image _) ?_)
      rintro _ ⟨a, ha, rfl⟩; exact neg_le_neg (csInf_le hbdd ⟨a, ha, rfl⟩)
    · refine le_csInf (hne.image f) ?_
      rintro _ ⟨a, ha, rfl⟩; exact neg_le.mp (le_csSup hbdd_neg ⟨a, ha, rfl⟩)
  · have hemp : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Set.image_empty, Set.image_empty, Real.sInf_empty, Real.sSup_empty, neg_zero]

private lemma toFortificationGame_prohibitedGame_eq (K : KnapsackFortificationGame N) :
    K.toFortificationGame.prohibitedGame (-K.toFortificationGame.recourseCost) =
      K.toFortificationGame := by
  ext i <;> simp only [prohibitedGame_fortCost, prohibitedGame_interdictCost,
    prohibitedGame_deprecCost, prohibitedGame_recourseCost, prohibitedGame_fortBudget,
    prohibitedGame_interdictBudget, prohibitedGame_recourseSet, toFortificationGame_deprecCost,
    toFortificationGame_recourseCost, neg_neg]

/-- Negation duality at the prohibited-recourse level: `K.kfgRecourseVal x` equals
`-K.toFortificationGame.prohibitedRecourseVal x`. -/
theorem kfgRecourseVal_eq_neg_prohibitedRecourseVal (K : KnapsackFortificationGame N)
    (x : N → ℝ) : K.kfgRecourseVal x = -K.toFortificationGame.prohibitedRecourseVal x := by
  rw [kfgRecourseVal_apply, prohibitedRecourseVal_apply, toFortificationGame_prohibitedRecourseSet,
    sSup_eq_neg_sInf_neg_image (fun y ↦ K.profit ⬝ᵥ y) (K.kfgProhibitedRecourseSet x)
      ((K.finite_kfgProhibitedRecourseSet x).image _).bddAbove]
  exact congrArg (fun r ↦ -sInf r) (Set.image_congr fun y _ ↦ by
    simp [toFortificationGame_recourseCost])

/-- Negation duality at the prohibited-fortification level: `K.kfgFortVal w` equals
`-K.toFortificationGame.prohibitedFortVal w`. -/
theorem kfgFortVal_eq_neg_prohibitedFortVal (K : KnapsackFortificationGame N) (w : N → ℝ) :
    K.kfgFortVal w = -K.toFortificationGame.prohibitedFortVal w := by
  rw [kfgFortVal_apply, prohibitedFortVal_apply, toFortificationGame_interdictSetAt,
    sInf_eq_neg_sSup_neg_image K.kfgRecourseVal (K.kfgInterdictSetAt w)
      ((K.finite_kfgInterdictSetAt w).image _).bddBelow]
  exact congrArg (fun r ↦ -sSup r) (Set.image_congr fun x _ ↦ by
    rw [K.kfgRecourseVal_eq_neg_prohibitedRecourseVal x, neg_neg])

/-- Negation duality for the prohibited game objective: `K.kfgOptVal` equals
`-K.toFortificationGame.prohibitedOptVal`. -/
theorem kfgOptVal_eq_neg_prohibitedOptVal (K : KnapsackFortificationGame N) :
    K.kfgOptVal = -K.toFortificationGame.prohibitedOptVal := by
  rw [kfgOptVal_apply, prohibitedOptVal_apply, toFortificationGame_fortSet,
    sSup_eq_neg_sInf_neg_image K.kfgFortVal K.kfgFortSet
      (K.finite_kfgFortSet.image _).bddAbove]
  exact congrArg (fun r ↦ -sInf r) (Set.image_congr fun w _ ↦ by
    rw [K.kfgFortVal_eq_neg_prohibitedFortVal w, neg_neg])

/-- Exact recourse-level negation duality via down-monotonicity: when `0 ≤ K.weight` and `x` is
binary, `K.kfgRecourseVal x = -K.toFortificationGame.interdictVal x`. -/
theorem kfgRecourseVal_eq_neg_interdictVal (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) {x : N → ℝ} (hx : Optimization.IsBinaryVec x) :
    K.kfgRecourseVal x = -K.toFortificationGame.interdictVal x := by
  rw [K.kfgRecourseVal_eq_neg_prohibitedRecourseVal x]
  have hpen := K.toFortificationGame.prohibitedRecourseVal_eq_interdictVal_of_downMonotone
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_downMonotone ha) hx
  rw [K.toFortificationGame_prohibitedGame_eq] at hpen; rw [hpen]

/-- Exact fortification-level negation duality via down-monotonicity: when `0 ≤ K.weight`,
`K.kfgFortVal w = -K.toFortificationGame.fortVal w` for every `w : N → ℝ`. -/
theorem kfgFortVal_eq_neg_fortVal (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) (w : N → ℝ) :
    K.kfgFortVal w = -K.toFortificationGame.fortVal w := by
  rw [K.kfgFortVal_eq_neg_prohibitedFortVal w]
  have hpen := K.toFortificationGame.prohibitedFortVal_eq_fortVal_of_downMonotone
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_downMonotone ha) w
  rw [K.toFortificationGame_prohibitedGame_eq] at hpen; rw [hpen]

/-- Exact optimal-value negation duality via down-monotonicity: when `0 ≤ K.weight`,
`K.kfgOptVal = -K.toFortificationGame.optVal`. -/
theorem kfgOptVal_eq_neg_optVal (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) : K.kfgOptVal = -K.toFortificationGame.optVal := by
  rw [K.kfgOptVal_eq_neg_prohibitedOptVal]
  have hpen := K.toFortificationGame.prohibitedOptVal_eq_optVal_of_downMonotone
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_downMonotone ha)
  rw [K.toFortificationGame_prohibitedGame_eq] at hpen; rw [hpen]

/-- The extreme points of the convex hull of `K.toFortificationGame.recourseSet` coincide with
`K.knapsackRecourseSet`. -/
theorem kfg_extremePointsRecourse_eq (K : KnapsackFortificationGame N) :
    K.toFortificationGame.extremePointsRecourse = K.knapsackRecourseSet := by
  rw [K.toFortificationGame.extremePointsRecourse_eq
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet),
    toFortificationGame_recourseSet]

/-- The separation problem `(SEP)` for `K.toFortificationGame` evaluates to `-K.kfgFortVal w`
whenever `0 ≤ K.interdictBudget`, `0 ≤ K.weight`, `0 ≤ K.capacity`, and `∀ i, w i ≤ 1`. -/
theorem kfg_sepOptVal_eq_neg_kfgFortVal (K : KnapsackFortificationGame N)
    (hBi : 0 ≤ K.interdictBudget) (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity)
    {w : N → ℝ} (hw : ∀ i, w i ≤ 1) :
    K.toFortificationGame.sepOptVal w = -K.kfgFortVal w := by
  rw [K.toFortificationGame.sepOptVal_eq_fortVal_of_le_one
    (K.toFortificationGame_interdictBudget.symm ▸ hBi)
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_nonempty hb) hw,
    K.kfgFortVal_eq_neg_fortVal ha w, neg_neg]

end Bridge

/-! ### Maximization single-level fortification-cut reformulation -/

section SingleLevelReformulation

variable {N : Type*} [Fintype N]

/-- Right-hand side `kfgRecourseVal K x + ∑ i, d_i * x_i * w_i` of the maximization
fortification cut in the single-level KFG reformulation. -/
noncomputable def kfgFortCutRHS (K : KnapsackFortificationGame N) (x w : N → ℝ) : ℝ :=
  K.kfgRecourseVal x + ∑ i, K.profit i * x i * w i
lemma kfgFortCutRHS_def (K : KnapsackFortificationGame N) (x w : N → ℝ) :
    K.kfgFortCutRHS x w = K.kfgRecourseVal x + ∑ i, K.profit i * x i * w i := rfl
@[simp, grind =] lemma kfgFortCutRHS_apply (K : KnapsackFortificationGame N) (x w : N → ℝ) :
    K.kfgFortCutRHS x w = K.kfgRecourseVal x + ∑ i, K.profit i * x i * w i := rfl

/-- Feasibility of `(w, θ)` in the maximization single-level KFG fortification-cut
reformulation: `w ∈ K.kfgFortSet` and `θ ≤ K.kfgFortCutRHS x w` for all `x ∈ K.kfgInterdictSet`. -/
def IsKfgFortCutFeasible (K : KnapsackFortificationGame N) (w : N → ℝ) (θ : ℝ) : Prop :=
  w ∈ K.kfgFortSet ∧ ∀ x ∈ K.kfgInterdictSet, θ ≤ K.kfgFortCutRHS x w
lemma isKfgFortCutFeasible_def (K : KnapsackFortificationGame N) (w : N → ℝ) (θ : ℝ) :
    K.IsKfgFortCutFeasible w θ =
      (w ∈ K.kfgFortSet ∧ ∀ x ∈ K.kfgInterdictSet, θ ≤ K.kfgFortCutRHS x w) := rfl
@[simp, grind =] lemma isKfgFortCutFeasible_iff_forall (K : KnapsackFortificationGame N)
    (w : N → ℝ) (θ : ℝ) : K.IsKfgFortCutFeasible w θ ↔
      w ∈ K.kfgFortSet ∧ ∀ x ∈ K.kfgInterdictSet, θ ≤ K.kfgFortCutRHS x w := Iff.rfl

/-- Optimal objective value `sSup {θ : ℝ | ∃ w, K.IsKfgFortCutFeasible w θ}` of the single-level
KFG fortification-cut reformulation. -/
noncomputable def kfgFortCutReformOptVal (K : KnapsackFortificationGame N) : ℝ :=
  sSup {θ : ℝ | ∃ w, K.IsKfgFortCutFeasible w θ}
lemma kfgFortCutReformOptVal_def (K : KnapsackFortificationGame N) :
    K.kfgFortCutReformOptVal = sSup {θ : ℝ | ∃ w, K.IsKfgFortCutFeasible w θ} := rfl
@[simp, grind =] lemma kfgFortCutReformOptVal_apply (K : KnapsackFortificationGame N) :
    K.kfgFortCutReformOptVal = sSup {θ : ℝ | ∃ w, K.IsKfgFortCutFeasible w θ} := rfl

/-- Negation identity for fortification-cut right-hand sides: when `0 ≤ K.weight` and `x` is
binary, `K.kfgFortCutRHS x w = -K.toFortificationGame.fortCutRHS x w`. -/
theorem kfgFortCutRHS_eq_neg_fortCutRHS (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) {x : N → ℝ} (hx : Optimization.IsBinaryVec x) (w : N → ℝ) :
    K.kfgFortCutRHS x w = -K.toFortificationGame.fortCutRHS x w := by
  rw [kfgFortCutRHS_apply, fortCutRHS_apply, toFortificationGame_deprecCost,
    K.kfgRecourseVal_eq_neg_interdictVal ha hx]
  ring

/-- Equivalence between maximization single-level KFG cut feasibility at `(w, θ)` and
minimization fortification-cut feasibility for `K.toFortificationGame` at `(w, -θ)`. -/
theorem isKfgFortCutFeasible_iff_neg_isFortCutFeasible (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) (w : N → ℝ) (θ : ℝ) :
    K.IsKfgFortCutFeasible w θ ↔ K.toFortificationGame.IsFortCutFeasible w (-θ) := by
  rw [isKfgFortCutFeasible_iff_forall, FortificationGame.isFortCutFeasible_iff,
    toFortificationGame_fortSet, toFortificationGame_interdictSet]
  refine and_congr_right fun _ ↦ forall₂_congr fun x hx ↦ ?_
  rw [K.kfgFortCutRHS_eq_neg_fortCutRHS ha ((K.mem_kfgInterdictSet_iff).mp hx).1 w]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Pointwise KFG fortification-cut bound `K.kfgFortVal w ≤ K.kfgFortCutRHS x w` for every
`x ∈ K.kfgInterdictSet` and binary `w`. -/
theorem kfgFortVal_le_kfgFortCutRHS (K : KnapsackFortificationGame N)
    (hg : ∀ i, 0 ≤ K.interdictCost i) (hd : ∀ i, 0 ≤ K.profit i) (ha : ∀ i, 0 ≤ K.weight i)
    (hb : 0 ≤ K.capacity) {x w : N → ℝ} (hx : x ∈ K.kfgInterdictSet)
    (hw : Optimization.IsBinaryVec w) : K.kfgFortVal w ≤ K.kfgFortCutRHS x w := by
  have hxBin : Optimization.IsBinaryVec x := ((K.mem_kfgInterdictSet_iff).mp hx).1
  have hle := K.toFortificationGame.fortCutRHS_le_fortVal
    (K.toFortificationGame_interdictCost.symm ▸ hg)
    (K.toFortificationGame_deprecCost.symm ▸ hd)
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_nonempty hb)
    (K.toFortificationGame_interdictSet.symm ▸ hx) hw
  rw [K.kfgFortVal_eq_neg_fortVal ha w, K.kfgFortCutRHS_eq_neg_fortCutRHS ha hxBin w]
  linarith

/-- Validity of maximization KFG fortification cuts: if `w ∈ K.kfgFortSet` and
`θ ≤ K.kfgFortVal w`, then `θ ≤ K.kfgFortCutRHS x w` for every `x ∈ K.kfgInterdictSet`. -/
theorem kfgFortCut_valid (K : KnapsackFortificationGame N)
    (hg : ∀ i, 0 ≤ K.interdictCost i) (hd : ∀ i, 0 ≤ K.profit i) (ha : ∀ i, 0 ≤ K.weight i)
    (hb : 0 ≤ K.capacity) {w : N → ℝ} {θ : ℝ} (hw : w ∈ K.kfgFortSet)
    (hθ : θ ≤ K.kfgFortVal w) : ∀ x ∈ K.kfgInterdictSet, θ ≤ K.kfgFortCutRHS x w :=
  fun _ hx ↦
    hθ.trans (K.kfgFortVal_le_kfgFortCutRHS hg hd ha hb hx ((K.mem_kfgFortSet_iff).mp hw).1)

/-- Value-function identity for maximization KFG fortification cuts: `K.kfgFortVal w` equals
`sInf ((fun x ↦ K.kfgFortCutRHS x w) '' K.kfgInterdictSet)` for every binary `w`. -/
theorem kfgFortVal_eq_sInf_kfgFortCutRHS (K : KnapsackFortificationGame N)
    (hBi : 0 ≤ K.interdictBudget) (hg : ∀ i, 0 ≤ K.interdictCost i) (hd : ∀ i, 0 ≤ K.profit i)
    (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity) {w : N → ℝ}
    (hw : Optimization.IsBinaryVec w) :
    K.kfgFortVal w = sInf ((fun x ↦ K.kfgFortCutRHS x w) '' K.kfgInterdictSet) := by
  rw [K.kfgFortVal_eq_neg_fortVal ha w, K.toFortificationGame.fortVal_eq_sSup_fortCutRHS
    (K.toFortificationGame_interdictBudget.symm ▸ hBi)
    (K.toFortificationGame_interdictCost.symm ▸ hg)
    (K.toFortificationGame_deprecCost.symm ▸ hd)
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_nonempty hb) hw,
    toFortificationGame_interdictSet, sSup_eq_neg_sInf_neg_image (fun x ↦
      K.toFortificationGame.fortCutRHS x w) K.kfgInterdictSet
      (K.finite_kfgInterdictSet.image _).bddAbove, neg_neg]
  exact congrArg sInf (Set.image_congr fun x hx ↦
    (K.kfgFortCutRHS_eq_neg_fortCutRHS ha ((K.mem_kfgInterdictSet_iff).mp hx).1 w).symm)

/-- Necessary and sufficient characterization of KFG fortification-cut feasibility: `(w, θ)` is
cut-feasible if and only if `w ∈ K.kfgFortSet` and `θ ≤ K.kfgFortVal w`. -/
theorem isKfgFortCutFeasible_iff (K : KnapsackFortificationGame N)
    (hBi : 0 ≤ K.interdictBudget) (hg : ∀ i, 0 ≤ K.interdictCost i) (hd : ∀ i, 0 ≤ K.profit i)
    (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity) {w : N → ℝ} {θ : ℝ} :
    K.IsKfgFortCutFeasible w θ ↔ w ∈ K.kfgFortSet ∧ θ ≤ K.kfgFortVal w := by
  rw [K.isKfgFortCutFeasible_iff_neg_isFortCutFeasible ha w θ,
    K.toFortificationGame.isFortCutFeasible_iff_isValueFuncFeasible
      (K.toFortificationGame_interdictBudget.symm ▸ hBi)
      (K.toFortificationGame_interdictCost.symm ▸ hg)
      (K.toFortificationGame_deprecCost.symm ▸ hd)
      (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
      (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_nonempty hb),
    FortificationGame.isValueFuncFeasible_iff, toFortificationGame_fortSet,
    K.kfgFortVal_eq_neg_fortVal ha w]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exactness of the maximization single-level KFG fortification-cut reformulation. -/
theorem kfgOptVal_eq_kfgFortCutReformOptVal (K : KnapsackFortificationGame N)
    (hBi : 0 ≤ K.interdictBudget) (hg : ∀ i, 0 ≤ K.interdictCost i) (hd : ∀ i, 0 ≤ K.profit i)
    (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity) :
    K.kfgOptVal = K.kfgFortCutReformOptVal := by
  by_cases hne : K.kfgFortSet.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne
    have hSne : {θ : ℝ | ∃ w, K.IsKfgFortCutFeasible w θ}.Nonempty :=
      ⟨K.kfgFortVal w₀, w₀, (K.isKfgFortCutFeasible_iff hBi hg hd ha hb).mpr ⟨hw₀, le_rfl⟩⟩
    have hSbdd : BddAbove {θ : ℝ | ∃ w, K.IsKfgFortCutFeasible w θ} :=
      ⟨K.kfgOptVal, fun _ ⟨w, hf⟩ ↦
        let h := (K.isKfgFortCutFeasible_iff hBi hg hd ha hb).mp hf
        h.2.trans (K.kfgFortVal_le_kfgOptVal h.1)⟩
    refine le_antisymm
      (K.kfgOptVal_le ⟨w₀, hw₀⟩ fun w hw ↦ by
        rw [kfgFortCutReformOptVal_apply]
        exact le_csSup hSbdd ⟨w, (K.isKfgFortCutFeasible_iff hBi hg hd ha hb).mpr ⟨hw, le_rfl⟩⟩)
      (by
        rw [kfgFortCutReformOptVal_apply]
        exact csSup_le hSne fun _ ⟨w, hf⟩ ↦
          let h := (K.isKfgFortCutFeasible_iff hBi hg hd ha hb).mp hf
          h.2.trans (K.kfgFortVal_le_kfgOptVal h.1))
  · have hempW : K.kfgFortSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hempS : {θ : ℝ | ∃ w, K.IsKfgFortCutFeasible w θ} = ∅ := by
      ext θ; simp [isKfgFortCutFeasible_iff_forall, hempW]
    rw [kfgOptVal_apply, kfgFortCutReformOptVal_apply, hempW, Set.image_empty, hempS]

/-- Existence and attainment of an optimal solution `(w, θ)` in the maximization KFG
fortification-cut single-level reformulation matching `K.kfgOptVal`. -/
theorem exists_isMaxOn_kfgFortCutReform (K : KnapsackFortificationGame N)
    (hBf : 0 ≤ K.fortBudget) (hBi : 0 ≤ K.interdictBudget) (hg : ∀ i, 0 ≤ K.interdictCost i)
    (hd : ∀ i, 0 ≤ K.profit i) (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity) :
    ∃ w θ, K.IsKfgFortCutFeasible w θ ∧ θ = K.kfgOptVal ∧
      ∀ w' θ', K.IsKfgFortCutFeasible w' θ' → θ' ≤ θ := by
  obtain ⟨w, θ, hfeas, hopt, hmin⟩ := K.toFortificationGame.exists_isMinOn_fortCutReform
    (K.toFortificationGame_fortBudget.symm ▸ hBf)
    (K.toFortificationGame_interdictBudget.symm ▸ hBi)
    (K.toFortificationGame_interdictCost.symm ▸ hg)
    (K.toFortificationGame_deprecCost.symm ▸ hd)
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_nonempty hb)
  refine ⟨w, -θ, (K.isKfgFortCutFeasible_iff_neg_isFortCutFeasible ha w (-θ)).mpr
    (by simpa using hfeas), ?_, ?_⟩
  · rw [K.kfgOptVal_eq_neg_optVal ha, hopt]
  · intro w' θ' hfeas'
    linarith [hmin w' (-θ') ((K.isKfgFortCutFeasible_iff_neg_isFortCutFeasible ha w' θ').mp hfeas')]

end SingleLevelReformulation

/-! ### Section 5.1.1 LP relaxation dual bound and capacity pruning -/

section LPRelaxationAndPruning

variable {N : Type*} [Fintype N]

/-- Feasible region of the LP relaxation of the KFG recourse subproblem at interdiction `x`:
`y ∈ [0, 1]^N`, `a ⬝ᵥ y ≤ b`, and `y i ≤ 1 - x i` for all `i`. -/
def kfgLPRelaxSet (K : KnapsackFortificationGame N) (x : N → ℝ) : Set (N → ℝ) :=
  {y | Optimization.IsUnitIntervalVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity ∧ ∀ i, y i ≤ 1 - x i}
lemma kfgLPRelaxSet_def (K : KnapsackFortificationGame N) (x : N → ℝ) : K.kfgLPRelaxSet x =
    {y | Optimization.IsUnitIntervalVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity ∧
      ∀ i, y i ≤ 1 - x i} := rfl
@[simp, grind =] lemma mem_kfgLPRelaxSet_iff (K : KnapsackFortificationGame N) {x y : N → ℝ} :
    y ∈ K.kfgLPRelaxSet x ↔ Optimization.IsUnitIntervalVec y ∧
      K.weight ⬝ᵥ y ≤ K.capacity ∧ ∀ i, y i ≤ 1 - x i := Iff.rfl

/-- LP relaxation recourse value `sup_{y ∈ kfgLPRelaxSet K x} d ⬝ᵥ y`. -/
noncomputable def kfgLPRelaxVal (K : KnapsackFortificationGame N) (x : N → ℝ) : ℝ :=
  sSup ((fun y ↦ K.profit ⬝ᵥ y) '' K.kfgLPRelaxSet x)
lemma kfgLPRelaxVal_def (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.kfgLPRelaxVal x = sSup ((fun y ↦ K.profit ⬝ᵥ y) '' K.kfgLPRelaxSet x) := rfl
@[simp, grind =] lemma kfgLPRelaxVal_apply (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.kfgLPRelaxVal x = sSup ((fun y ↦ K.profit ⬝ᵥ y) '' K.kfgLPRelaxSet x) := rfl

/-- Feasible region of the LP relaxation of the penalized minimization recourse problem:
`y ∈ [0, 1]^N` and `a ⬝ᵥ y ≤ b`. -/
def kfgPenaltyLPRelaxSet (K : KnapsackFortificationGame N) : Set (N → ℝ) :=
  {y | Optimization.IsUnitIntervalVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity}
lemma kfgPenaltyLPRelaxSet_def (K : KnapsackFortificationGame N) : K.kfgPenaltyLPRelaxSet =
    {y | Optimization.IsUnitIntervalVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity} := rfl
@[simp, grind =] lemma mem_kfgPenaltyLPRelaxSet_iff (K : KnapsackFortificationGame N)
    {y : N → ℝ} : y ∈ K.kfgPenaltyLPRelaxSet ↔
      Optimization.IsUnitIntervalVec y ∧ K.weight ⬝ᵥ y ≤ K.capacity := Iff.rfl

/-- LP relaxation value `inf_{y ∈ kfgPenaltyLPRelaxSet K} recourseObj K.toFortificationGame x y`
of the penalized minimization recourse problem. -/
noncomputable def kfgPenaltyLPRelaxVal (K : KnapsackFortificationGame N) (x : N → ℝ) : ℝ :=
  sInf (K.toFortificationGame.recourseObj x '' K.kfgPenaltyLPRelaxSet)
lemma kfgPenaltyLPRelaxVal_def (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.kfgPenaltyLPRelaxVal x =
      sInf (K.toFortificationGame.recourseObj x '' K.kfgPenaltyLPRelaxSet) := rfl
@[simp, grind =] lemma kfgPenaltyLPRelaxVal_apply (K : KnapsackFortificationGame N) (x : N → ℝ) :
    K.kfgPenaltyLPRelaxVal x =
      sInf (K.toFortificationGame.recourseObj x '' K.kfgPenaltyLPRelaxSet) := rfl

/-- When `0 ≤ K.capacity`, `K.kfgPenaltyLPRelaxSet` contains `0` and is therefore nonempty. -/
theorem kfgPenaltyLPRelaxSet_nonempty (K : KnapsackFortificationGame N) (hb : 0 ≤ K.capacity) :
    K.kfgPenaltyLPRelaxSet.Nonempty :=
  ⟨0, Optimization.isBinaryVec_zero.isUnitIntervalVec, by simpa using hb⟩
/-- When `0 ≤ K.capacity` and `∀ i, x i ≤ 1`, `K.kfgLPRelaxSet x` contains `0` and is therefore
nonempty. -/
theorem kfgLPRelaxSet_nonempty (K : KnapsackFortificationGame N) (hb : 0 ≤ K.capacity)
    {x : N → ℝ} (hx : ∀ i, x i ≤ 1) : (K.kfgLPRelaxSet x).Nonempty :=
  ⟨0, Optimization.isBinaryVec_zero.isUnitIntervalVec, by simpa using hb,
    fun i ↦ by simpa using hx i⟩
/-- Every prohibited binary knapsack vector lies in the LP relaxation feasible set. -/
theorem kfgProhibitedRecourseSet_subset_kfgLPRelaxSet (K : KnapsackFortificationGame N)
    (x : N → ℝ) : K.kfgProhibitedRecourseSet x ⊆ K.kfgLPRelaxSet x :=
  fun _ hy ↦ ⟨hy.1.1.isUnitIntervalVec, hy.1.2, hy.2⟩
/-- Every binary knapsack vector lies in the penalized LP relaxation feasible set. -/
theorem knapsackRecourseSet_subset_kfgPenaltyLPRelaxSet (K : KnapsackFortificationGame N) :
    K.knapsackRecourseSet ⊆ K.kfgPenaltyLPRelaxSet :=
  fun _ hy ↦ ⟨hy.1.isUnitIntervalVec, hy.2⟩
/-- The LP relaxation recourse image `(fun y ↦ K.profit ⬝ᵥ y) '' K.kfgLPRelaxSet x` is bounded
above. -/
theorem bddAbove_kfgLPRelax_image (K : KnapsackFortificationGame N) (x : N → ℝ) :
    BddAbove ((fun y ↦ K.profit ⬝ᵥ y) '' K.kfgLPRelaxSet x) := by
  refine ⟨∑ i : N, |K.profit i|, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_le_sum fun i _ ↦
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hy.1 i).1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hy.1 i).2)
/-- The penalized LP relaxation recourse image is bounded below. -/
theorem bddBelow_kfgPenaltyLPRelax_image (K : KnapsackFortificationGame N) (x : N → ℝ) :
    BddBelow (K.toFortificationGame.recourseObj x '' K.kfgPenaltyLPRelaxSet) := by
  refine ⟨-(∑ i : N, (|K.profit i| + |K.profit i * x i|)), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [recourseObj_apply, toFortificationGame_recourseCost, toFortificationGame_deprecCost]
  have hneg : (-K.profit) ⬝ᵥ y + ∑ i, K.profit i * x i * y i =
      ∑ i, (-(K.profit i * y i) + K.profit i * x i * y i) := by
    simp [dotProduct, Finset.sum_add_distrib]
  rw [hneg, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 : K.profit i * y i ≤ |K.profit i| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (hy.1 i).1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hy.1 i).2)
  have h2 : -(K.profit i * x i) * y i ≤ |K.profit i * x i| :=
    (mul_le_mul_of_nonneg_right (neg_le_abs _) (hy.1 i).1).trans
      (mul_le_of_le_one_right (abs_nonneg _) (hy.1 i).2)
  linarith
/-- For any `y ∈ K.kfgLPRelaxSet x`, `K.profit ⬝ᵥ y ≤ K.kfgLPRelaxVal x`. -/
theorem dotProduct_le_kfgLPRelaxVal (K : KnapsackFortificationGame N) {x y : N → ℝ}
    (hy : y ∈ K.kfgLPRelaxSet x) : K.profit ⬝ᵥ y ≤ K.kfgLPRelaxVal x :=
  le_csSup (K.bddAbove_kfgLPRelax_image x) ⟨y, hy, rfl⟩
/-- Upper-bound principle for `K.kfgLPRelaxVal`. -/
theorem kfgLPRelaxVal_le (K : KnapsackFortificationGame N) {x : N → ℝ}
    (hne : (K.kfgLPRelaxSet x).Nonempty) {a : ℝ}
    (h : ∀ y ∈ K.kfgLPRelaxSet x, K.profit ⬝ᵥ y ≤ a) : K.kfgLPRelaxVal x ≤ a :=
  csSup_le (hne.image _) fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸ h y hy

/-- The integer knapsack recourse value is upper-bounded by its LP relaxation for every `x`. -/
theorem kfgRecourseVal_le_kfgLPRelaxVal (K : KnapsackFortificationGame N) (hb : 0 ≤ K.capacity)
    (x : N → ℝ) : K.kfgRecourseVal x ≤ K.kfgLPRelaxVal x := by
  by_cases hx : ∀ i, x i ≤ 1
  · have hneP : (K.kfgProhibitedRecourseSet x).Nonempty :=
      ⟨0, ⟨Optimization.isBinaryVec_zero, by simpa using hb⟩, fun i ↦ by simpa using hx i⟩
    rw [kfgRecourseVal_apply, kfgLPRelaxVal_apply]
    exact csSup_le_csSup (K.bddAbove_kfgLPRelax_image x) (hneP.image _)
      (Set.image_mono (K.kfgProhibitedRecourseSet_subset_kfgLPRelaxSet x))
  · push Not at hx
    obtain ⟨i₀, hi₀⟩ := hx
    have hempP : K.kfgProhibitedRecourseSet x = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy
      linarith [(hy.1.1 i₀).nonneg, hy.2 i₀]
    have hempLP : K.kfgLPRelaxSet x = ∅ := by
      ext y; simp only [Set.mem_empty_iff_false, iff_false]; intro hy
      linarith [(hy.1 i₀).1, hy.2.2 i₀]
    rw [kfgRecourseVal_apply, kfgLPRelaxVal_apply, hempP, hempLP, Set.image_empty]

/-- The penalized LP relaxation value is a lower bound on `K.toFortificationGame.interdictVal x`
for every `x : N → ℝ` when `0 ≤ K.capacity`. -/
theorem kfgPenaltyLPRelaxVal_le_interdictVal (K : KnapsackFortificationGame N)
    (hb : 0 ≤ K.capacity) (x : N → ℝ) :
    K.kfgPenaltyLPRelaxVal x ≤ K.toFortificationGame.interdictVal x := by
  rw [kfgPenaltyLPRelaxVal_apply, interdictVal_apply, toFortificationGame_recourseSet]
  exact csInf_le_csInf (K.bddBelow_kfgPenaltyLPRelax_image x)
    ((K.knapsackRecourseSet_nonempty hb).image _)
    (Set.image_mono K.knapsackRecourseSet_subset_kfgPenaltyLPRelaxSet)

/-- Exact duality between the penalized minimization LP relaxation and the negated prohibited
maximization LP relaxation when `0 ≤ K.weight` and `x` is binary. -/
theorem kfgPenaltyLPRelaxVal_eq_neg_kfgLPRelaxVal (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) {x : N → ℝ} (hx : Optimization.IsBinaryVec x) :
    K.kfgPenaltyLPRelaxVal x = -K.kfgLPRelaxVal x := by
  have himg : K.toFortificationGame.recourseObj x '' K.kfgPenaltyLPRelaxSet =
      (fun y ↦ -(K.profit ⬝ᵥ y)) '' K.kfgLPRelaxSet x := by
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      let y' : N → ℝ := residualInterdict y x
      have hy'unit : Optimization.IsUnitIntervalVec y' := fun i ↦
        ⟨mul_nonneg (hy.1 i).1 (sub_nonneg.mpr (hx i).le_one),
          (mul_le_of_le_one_left (sub_nonneg.mpr (hx i).le_one) (hy.1 i).2).trans
            (sub_le_self 1 (hx i).nonneg)⟩
      have hy'wt : K.weight ⬝ᵥ y' ≤ K.capacity :=
        le_trans (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (residualInterdict_le_left (fun j ↦ (hy.1 j).1) (fun j ↦ (hx j).nonneg) i) (ha i))
          hy.2
      refine ⟨y', ⟨hy'unit, hy'wt,
        residualInterdict_le_one_sub (fun j ↦ (hy.1 j).2) (fun j ↦ (hx j).le_one)⟩, ?_⟩
      rw [recourseObj_apply, toFortificationGame_recourseCost, toFortificationGame_deprecCost]
      simp only [dotProduct, Pi.neg_apply, residualInterdict_apply, y']
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, ⟨hy.1, hy.2.1⟩, ?_⟩
      rw [recourseObj_apply, toFortificationGame_recourseCost, toFortificationGame_deprecCost]
      have hzero : ∑ i, K.profit i * x i * y i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          rcases (Optimization.isBinary_iff (x i)).mp (hx i) with hx0 | hx1
          · simp [hx0]
          · simp [le_antisymm (by linarith [hy.2.2 i]) (hy.1 i).1]
      simp [dotProduct, hzero]
  rw [kfgPenaltyLPRelaxVal_apply, himg, kfgLPRelaxVal_apply]
  linarith [sSup_eq_neg_sInf_neg_image (fun y ↦ K.profit ⬝ᵥ y) (K.kfgLPRelaxSet x)
    (K.bddAbove_kfgLPRelax_image x)]

/-- Negated KFG LP-relaxation dual lower bound on `K.toFortificationGame.interdictVal x'` for
every binary `x'`. -/
theorem neg_kfgLPRelaxVal_le_interdictVal (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity) {x' : N → ℝ}
    (hx' : Optimization.IsBinaryVec x') :
    -K.kfgLPRelaxVal x' ≤ K.toFortificationGame.interdictVal x' := by
  rw [← K.kfgPenaltyLPRelaxVal_eq_neg_kfgLPRelaxVal ha hx']
  exact K.kfgPenaltyLPRelaxVal_le_interdictVal hb x'

/-- Enumerative cut strengthening using the KFG LP relaxation value `K.kfgLPRelaxVal` as the
dual bound, plugged directly into `FortificationGame.isEnumStrengtheningCoeff_of_lowerBound`. -/
theorem isEnumStrengtheningCoeff_of_kfgLPRelaxVal (K : KnapsackFortificationGame N)
    (hd : ∀ i, 0 ≤ K.profit i) (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity)
    {xHat dTilde : N → ℝ} (hxHat : Optimization.IsBinaryVec xHat)
    (hd1 : ∀ i, dTilde i ≤ K.profit i)
    (hcond : ∀ P ⊆ support xHat, (∃ w ∈ K.kfgFortSet, ∀ i ∈ P, w i = 1) →
      min (K.kfgLPRelaxVal (fortDrop xHat P) - K.kfgRecourseVal xHat)
        (∑ i ∈ P, K.profit i) ≤ ∑ i ∈ P, dTilde i) :
    K.toFortificationGame.IsEnumStrengtheningCoeff xHat dTilde := by
  refine K.toFortificationGame.isEnumStrengtheningCoeff_of_lowerBound
    (K.toFortificationGame_deprecCost.symm ▸ hd)
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_nonempty hb)
    (phiLow := K.kfgPenaltyLPRelaxVal) (fun x ↦ K.kfgPenaltyLPRelaxVal_le_interdictVal hb x)
    (K.toFortificationGame_deprecCost.symm ▸ hd1) ?_
  intro P hP hw
  rw [toFortificationGame_fortSet] at hw
  have hpen := K.kfgPenaltyLPRelaxVal_eq_neg_kfgLPRelaxVal ha (isBinaryVec_fortDrop hxHat P)
  have hval := K.kfgRecourseVal_eq_neg_interdictVal ha hxHat
  have hdiff : K.toFortificationGame.interdictVal xHat -
      K.kfgPenaltyLPRelaxVal (fortDrop xHat P) =
      K.kfgLPRelaxVal (fortDrop xHat P) - K.kfgRecourseVal xHat := by linarith
  have hgoal := hcond P hP hw
  rw [← hdiff] at hgoal
  simpa only [toFortificationGame_deprecCost] using hgoal

/-- Capacity pruning criterion: if item weights are nonnegative and
`K.capacity < ∑ i ∈ P, K.weight i`, then no feasible knapsack recourse solution `y` can select
every item in `P`. -/
theorem not_exists_mem_knapsackRecourseSet_of_capacity_lt_sum (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) {P : Finset N} (hcap : K.capacity < ∑ i ∈ P, K.weight i) :
    ¬ ∃ y ∈ K.knapsackRecourseSet, ∀ i ∈ P, y i = 1 := by
  rintro ⟨y, hy, hyP⟩
  rw [mem_knapsackRecourseSet_iff] at hy
  have hle : ∑ i ∈ P, K.weight i ≤ K.weight ⬝ᵥ y :=
    calc ∑ i ∈ P, K.weight i = ∑ i ∈ P, K.weight i * y i :=
          Finset.sum_congr rfl fun i hi ↦ by rw [hyP i hi, mul_one]
      _ ≤ ∑ i : N, K.weight i * y i := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ P) fun i _ _ ↦ mul_nonneg (ha i) (hy.1 i).nonneg
      _ = K.weight ⬝ᵥ y := rfl
  linarith [hy.2]

/-- Capacity-pruned enumerative strengthening for KFG: when weights and `dTilde` are nonnegative
and `0 ≤ K.capacity`, verifying `Δ_P ≤ ∑ i ∈ P, dTilde i` on fortifiable subsets
`P ⊆ support xHat` satisfying `∑ i ∈ P, K.weight i ≤ K.capacity` suffices for
`K.toFortificationGame.IsEnumCoeffCond xHat dTilde`. -/
theorem isEnumCoeffCond_of_sum_weight_le_capacity (K : KnapsackFortificationGame N)
    (ha : ∀ i, 0 ≤ K.weight i) (hb : 0 ≤ K.capacity) {xHat dTilde : N → ℝ}
    (hd0 : ∀ i, 0 ≤ dTilde i)
    (hcond : ∀ P ⊆ support xHat, (∃ w ∈ K.kfgFortSet, ∀ i ∈ P, w i = 1) →
      ∑ i ∈ P, K.weight i ≤ K.capacity →
      K.toFortificationGame.interdictVal xHat -
        K.toFortificationGame.interdictVal (fortDrop xHat P) ≤ ∑ i ∈ P, dTilde i) :
    K.toFortificationGame.IsEnumCoeffCond xHat dTilde := by
  refine K.toFortificationGame.isEnumCoeffCond_of_exists_recourse
    (K.toFortificationGame_recourseSet.symm ▸ K.isBinaryVec_of_mem_knapsackRecourseSet)
    (K.toFortificationGame_recourseSet.symm ▸ K.knapsackRecourseSet_nonempty hb) hd0
    fun P hP hw ⟨y, hy, hyP⟩ ↦ hcond P hP (toFortificationGame_fortSet K ▸ hw) ?_
  by_contra! hlt
  exact K.not_exists_mem_knapsackRecourseSet_of_capacity_lt_sum ha hlt ⟨y, hy, hyP⟩

end LPRelaxationAndPruning

/-! ### Non-degenerate three-item intended-domain witness -/

section Witness

/-- Concrete non-degenerate three-item knapsack fortification game with weights `![2, 3, 4]`,
capacity `5`, profits `![4, 5, 6]`, unit fortification and interdiction costs, and budgets
`B_F = B_I = 1`. -/
noncomputable def threeItemKnapsack : KnapsackFortificationGame (Fin 3) where
  profit := ![4, 5, 6]
  weight := ![2, 3, 4]
  capacity := 5
  fortCost := fun _ ↦ 1
  interdictCost := fun _ ↦ 1
  fortBudget := 1
  interdictBudget := 1

lemma threeItemKnapsack_def :
    threeItemKnapsack =
      { profit := ![4, 5, 6]
        weight := ![2, 3, 4]
        capacity := 5
        fortCost := fun _ ↦ 1
        interdictCost := fun _ ↦ 1
        fortBudget := 1
        interdictBudget := 1 } := rfl

@[simp, grind =] lemma threeItemKnapsack_profit :
    threeItemKnapsack.profit = ![4, 5, 6] := rfl
@[simp, grind =] lemma threeItemKnapsack_weight :
    threeItemKnapsack.weight = ![2, 3, 4] := rfl
@[simp, grind =] lemma threeItemKnapsack_capacity :
    threeItemKnapsack.capacity = 5 := rfl
@[simp, grind =] lemma threeItemKnapsack_fortCost :
    threeItemKnapsack.fortCost = fun _ ↦ 1 := rfl
@[simp, grind =] lemma threeItemKnapsack_interdictCost :
    threeItemKnapsack.interdictCost = fun _ ↦ 1 := rfl
@[simp, grind =] lemma threeItemKnapsack_fortBudget :
    threeItemKnapsack.fortBudget = 1 := rfl
@[simp, grind =] lemma threeItemKnapsack_interdictBudget :
    threeItemKnapsack.interdictBudget = 1 := rfl

private lemma threeItem_dot_weight (y : Fin 3 → ℝ) :
    threeItemKnapsack.weight ⬝ᵥ y = 2 * y 0 + 3 * y 1 + 4 * y 2 := by
  simp [threeItemKnapsack, dotProduct, Fin.sum_univ_three]
private lemma threeItem_dot_profit (y : Fin 3 → ℝ) :
    threeItemKnapsack.profit ⬝ᵥ y = 4 * y 0 + 5 * y 1 + 6 * y 2 := by
  simp [threeItemKnapsack, dotProduct, Fin.sum_univ_three]
private lemma threeItem_profit_le_nine {y : Fin 3 → ℝ}
    (hy : y ∈ threeItemKnapsack.knapsackRecourseSet) : threeItemKnapsack.profit ⬝ᵥ y ≤ 9 := by
  rw [mem_knapsackRecourseSet_iff, threeItem_dot_weight] at hy; rw [threeItem_dot_profit]
  rcases (Optimization.isBinary_iff (y 0)).mp (hy.1 0) with h0 | h0 <;>
    rcases (Optimization.isBinary_iff (y 1)).mp (hy.1 1) with h1 | h1 <;>
    rcases (Optimization.isBinary_iff (y 2)).mp (hy.1 2) with h2 | h2 <;>
    simp [threeItemKnapsack, h0, h1, h2] at hy ⊢ <;> linarith
private lemma threeItem_profit_le_six_of {y : Fin 3 → ℝ}
    (hy : y ∈ threeItemKnapsack.knapsackRecourseSet) (h01 : y 0 = 0 ∨ y 1 = 0) :
    threeItemKnapsack.profit ⬝ᵥ y ≤ 6 := by
  rw [mem_knapsackRecourseSet_iff, threeItem_dot_weight] at hy; rw [threeItem_dot_profit]
  rcases (Optimization.isBinary_iff (y 0)).mp (hy.1 0) with h0 | h0 <;>
    rcases (Optimization.isBinary_iff (y 1)).mp (hy.1 1) with h1 | h1 <;>
    rcases (Optimization.isBinary_iff (y 2)).mp (hy.1 2) with h2 | h2 <;>
    simp [threeItemKnapsack, h0, h1, h2] at hy h01 ⊢ <;> linarith
private lemma threeItem_recourseVal_eq_nine {x : Fin 3 → ℝ} (hx0 : x 0 ≤ 0) (hx1 : x 1 ≤ 0)
    (hx2 : x 2 ≤ 1) : threeItemKnapsack.kfgRecourseVal x = 9 := by
  have h01 : (![1, 1, 0] : Fin 3 → ℝ) ∈ threeItemKnapsack.kfgProhibitedRecourseSet x :=
    ⟨⟨fun i ↦ by fin_cases i <;> simp, by rw [threeItem_dot_weight]; norm_num [threeItemKnapsack]⟩,
      fun i ↦ by fin_cases i <;> simp <;> linarith⟩
  exact le_antisymm
    (threeItemKnapsack.kfgRecourseVal_le ⟨_, h01⟩ fun _ hy ↦ threeItem_profit_le_nine hy.1)
    (le_trans (by rw [threeItem_dot_profit]; norm_num)
      (threeItemKnapsack.dotProduct_le_kfgRecourseVal h01))
private lemma threeItem_recourseVal_eq_six_of {x : Fin 3 → ℝ} (hx2 : x 2 ≤ 0)
    (h01 : (1 ≤ x 0 ∧ x 0 ≤ 1) ∨ (1 ≤ x 1 ∧ x 1 ≤ 1)) (hx0 : x 0 ≤ 1) (hx1 : x 1 ≤ 1) :
    threeItemKnapsack.kfgRecourseVal x = 6 := by
  have h2 : (![0, 0, 1] : Fin 3 → ℝ) ∈ threeItemKnapsack.kfgProhibitedRecourseSet x :=
    ⟨⟨fun i ↦ by fin_cases i <;> simp, by rw [threeItem_dot_weight]; norm_num [threeItemKnapsack]⟩,
      fun i ↦ by fin_cases i <;> simp <;> linarith⟩
  refine le_antisymm (threeItemKnapsack.kfgRecourseVal_le ⟨_, h2⟩ fun y hy ↦ ?_)
    (le_trans (by rw [threeItem_dot_profit]; norm_num)
      (threeItemKnapsack.dotProduct_le_kfgRecourseVal h2))
  refine threeItem_profit_le_six_of hy.1 ?_
  rcases h01 with ⟨ha, _⟩ | ⟨ha, _⟩
  · exact Or.inl (le_antisymm (by linarith [hy.2 0]) (hy.1.1 0).nonneg)
  · exact Or.inr (le_antisymm (by linarith [hy.2 1]) (hy.1.1 1).nonneg)
private lemma threeItem_recourseVal_zero : threeItemKnapsack.kfgRecourseVal 0 = 9 :=
  threeItem_recourseVal_eq_nine (by norm_num) (by norm_num) (by norm_num)
private lemma threeItem_recourseVal_e0 : threeItemKnapsack.kfgRecourseVal ![1, 0, 0] = 6 :=
  threeItem_recourseVal_eq_six_of (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num)
private lemma threeItem_recourseVal_e1 : threeItemKnapsack.kfgRecourseVal ![0, 1, 0] = 6 :=
  threeItem_recourseVal_eq_six_of (by norm_num) (Or.inr ⟨by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num)
private lemma threeItem_recourseVal_e2 : threeItemKnapsack.kfgRecourseVal ![0, 0, 1] = 9 :=
  threeItem_recourseVal_eq_nine (by norm_num) (by norm_num) (by norm_num)
private lemma threeItem_interdict_cases {x : Fin 3 → ℝ}
    (hx : x ∈ threeItemKnapsack.kfgInterdictSet) :
    x = 0 ∨ x = ![1, 0, 0] ∨ x = ![0, 1, 0] ∨ x = ![0, 0, 1] := by
  rw [mem_kfgInterdictSet_iff] at hx
  have hsum : x 0 + x 1 + x 2 ≤ 1 := by
    simpa [threeItemKnapsack, dotProduct, Fin.sum_univ_three, add_assoc] using hx.2
  rcases (Optimization.isBinary_iff (x 0)).mp (hx.1 0) with h0 | h0 <;>
    rcases (Optimization.isBinary_iff (x 1)).mp (hx.1 1) with h1 | h1 <;>
    rcases (Optimization.isBinary_iff (x 2)).mp (hx.1 2) with h2 | h2
  · left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1, h2]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  · exfalso; linarith
  · right; left; ext i; fin_cases i <;> simp [h0, h1, h2]
  all_goals exfalso; linarith
private lemma threeItem_kfgFortVal_eq_six {w : Fin 3 → ℝ} (hw : w ∈ threeItemKnapsack.kfgFortSet) :
    threeItemKnapsack.kfgFortVal w = 6 := by
  have he0 : (![1, 0, 0] : Fin 3 → ℝ) ∈ threeItemKnapsack.kfgInterdictSet :=
    ⟨fun i ↦ by fin_cases i <;> simp, by simp [threeItemKnapsack, dotProduct, Fin.sum_univ_three]⟩
  have he1 : (![0, 1, 0] : Fin 3 → ℝ) ∈ threeItemKnapsack.kfgInterdictSet :=
    ⟨fun i ↦ by fin_cases i <;> simp, by simp [threeItemKnapsack, dotProduct, Fin.sum_univ_three]⟩
  have hge : 6 ≤ threeItemKnapsack.kfgFortVal w := by
    refine threeItemKnapsack.le_kfgFortVal
      ⟨0, ⟨Optimization.isBinaryVec_zero, by simp [threeItemKnapsack]⟩,
        fun i ↦ by simpa using (hw.1 i).le_one⟩ fun x hx ↦ ?_
    rcases threeItem_interdict_cases hx.1 with rfl | rfl | rfl | rfl
    · rw [threeItem_recourseVal_zero]; norm_num
    · rw [threeItem_recourseVal_e0]
    · rw [threeItem_recourseVal_e1]
    · rw [threeItem_recourseVal_e2]; norm_num
  have hle : threeItemKnapsack.kfgFortVal w ≤ 6 := by
    rcases threeItem_interdict_cases ((threeItemKnapsack.mem_kfgInterdictSet_iff).mpr
        ⟨hw.1, by simpa [threeItemKnapsack] using hw.2⟩) with rfl | rfl | rfl | rfl
    · exact (threeItemKnapsack.kfgFortVal_le_kfgRecourseVal
        ⟨he0, fun i ↦ by fin_cases i <;> norm_num⟩).trans_eq threeItem_recourseVal_e0
    · exact (threeItemKnapsack.kfgFortVal_le_kfgRecourseVal
        ⟨he1, fun i ↦ by fin_cases i <;> norm_num⟩).trans_eq threeItem_recourseVal_e1
    · exact (threeItemKnapsack.kfgFortVal_le_kfgRecourseVal
        ⟨he0, fun i ↦ by fin_cases i <;> norm_num⟩).trans_eq threeItem_recourseVal_e0
    · exact (threeItemKnapsack.kfgFortVal_le_kfgRecourseVal
        ⟨he0, fun i ↦ by fin_cases i <;> norm_num⟩).trans_eq threeItem_recourseVal_e0
  exact le_antisymm hle hge
private lemma threeItem_lpRelaxVal_zero : threeItemKnapsack.kfgLPRelaxVal 0 = 9 := by
  have h01 : (![1, 1, 0] : Fin 3 → ℝ) ∈ threeItemKnapsack.kfgLPRelaxSet 0 :=
    ⟨fun i ↦ by fin_cases i <;> norm_num,
      by rw [threeItem_dot_weight]; norm_num [threeItemKnapsack],
      fun i ↦ by fin_cases i <;> norm_num⟩
  refine le_antisymm (threeItemKnapsack.kfgLPRelaxVal_le ⟨_, h01⟩ fun y hy ↦ ?_)
    (le_trans (by rw [threeItem_dot_profit]; norm_num)
      (threeItemKnapsack.dotProduct_le_kfgLPRelaxVal h01))
  have hy0 := (hy.1 0).2; have hy2 := (hy.1 2).1
  have hwt : 2 * y 0 + 3 * y 1 + 4 * y 2 ≤ 5 := by rw [← threeItem_dot_weight]; exact hy.2.1
  rw [threeItem_dot_profit]; linarith
private lemma threeItem_lpRelaxVal_e0 : threeItemKnapsack.kfgLPRelaxVal ![1, 0, 0] = 8 := by
  let yLP : Fin 3 → ℝ := ![0, 1, 1 / 2]
  have hyLP : yLP ∈ threeItemKnapsack.kfgLPRelaxSet ![1, 0, 0] :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [yLP],
      by rw [threeItem_dot_weight]; norm_num [yLP, threeItemKnapsack],
      fun i ↦ by fin_cases i <;> norm_num [yLP]⟩
  refine le_antisymm (threeItemKnapsack.kfgLPRelaxVal_le ⟨yLP, hyLP⟩ fun y hy ↦ ?_)
    (le_trans (by rw [threeItem_dot_profit]; norm_num [yLP])
      (threeItemKnapsack.dotProduct_le_kfgLPRelaxVal hyLP))
  have hy0 : y 0 = 0 := le_antisymm (by simpa using hy.2.2 0) (hy.1 0).1
  have hy1 := (hy.1 1).2; have hwt := hy.2.1; have hcap : threeItemKnapsack.capacity = 5 := rfl
  rw [threeItem_dot_weight, hy0, hcap] at hwt; rw [threeItem_dot_profit, hy0]; linarith
private lemma threeItem_lpRelaxVal_e1 : threeItemKnapsack.kfgLPRelaxVal ![0, 1, 0] = 17 / 2 := by
  let yLP : Fin 3 → ℝ := ![1, 0, 3 / 4]
  have hyLP : yLP ∈ threeItemKnapsack.kfgLPRelaxSet ![0, 1, 0] :=
    ⟨fun i ↦ by fin_cases i <;> norm_num [yLP],
      by rw [threeItem_dot_weight]; norm_num [yLP, threeItemKnapsack],
      fun i ↦ by fin_cases i <;> norm_num [yLP]⟩
  refine le_antisymm (threeItemKnapsack.kfgLPRelaxVal_le ⟨yLP, hyLP⟩ fun y hy ↦ ?_)
    (le_trans (by rw [threeItem_dot_profit]; norm_num [yLP])
      (threeItemKnapsack.dotProduct_le_kfgLPRelaxVal hyLP))
  have hy1 : y 1 = 0 := le_antisymm (by simpa using hy.2.2 1) (hy.1 1).1
  have hy0 := (hy.1 0).2; have hwt := hy.2.1; have hcap : threeItemKnapsack.capacity = 5 := rfl
  rw [threeItem_dot_weight, hy1, hcap] at hwt; rw [threeItem_dot_profit, hy1]; linarith

/-- Verification of all standing assumptions, exact values, LP relaxation gaps, LP-based
enumerative strengthening, and capacity pruning on `threeItemKnapsack`:
1. All costs, weights, profits, capacity, and budgets are nonnegative, and `kfgFortSet` and
   `knapsackRecourseSet` are nonempty.
2. `threeItemKnapsack.kfgOptVal = 6` and `threeItemKnapsack.kfgFortCutReformOptVal = 6`, with
   dual game values `toFortificationGame.optVal = -6` and `toFortificationGame.sepOptVal 0 = -6`.
3. At `x = 0`, both `kfgRecourseVal 0` and `kfgLPRelaxVal 0` equal `9`; strict LP relaxation gaps
   occur at `x₁ = ![1, 0, 0]` (`6 < 8`) and `x₂ = ![0, 1, 0]` (`6 < 17 / 2`).
4. Using `kfgLPRelaxVal` in `isEnumStrengtheningCoeff_of_kfgLPRelaxVal` strictly strengthens the
   cut coefficient at `x₁ = ![1, 0, 0]` from `4` down to `3` (`dTilde = ![3, 5, 6]`).
5. Capacity pruning eliminates `P = {1, 2}` since `5 < 3 + 4`, so no feasible recourse solution
   uses both items `1` and `2`. -/
theorem threeItemKnapsack_spec :
    let x1 : Fin 3 → ℝ := ![1, 0, 0]
    let x2 : Fin 3 → ℝ := ![0, 1, 0]
    let dTilde : Fin 3 → ℝ := ![3, 5, 6]
    let P : Finset (Fin 3) := {1, 2}
    (∀ i, 0 ≤ threeItemKnapsack.profit i) ∧ (∀ i, 0 ≤ threeItemKnapsack.weight i) ∧
    0 ≤ threeItemKnapsack.capacity ∧ (∀ i, 0 ≤ threeItemKnapsack.fortCost i) ∧
    (∀ i, 0 ≤ threeItemKnapsack.interdictCost i) ∧ 0 ≤ threeItemKnapsack.fortBudget ∧
    0 ≤ threeItemKnapsack.interdictBudget ∧ threeItemKnapsack.kfgFortSet.Nonempty ∧
    threeItemKnapsack.knapsackRecourseSet.Nonempty ∧ threeItemKnapsack.kfgOptVal = 6 ∧
    threeItemKnapsack.kfgFortCutReformOptVal = 6 ∧
    threeItemKnapsack.toFortificationGame.optVal = -6 ∧
    threeItemKnapsack.toFortificationGame.sepOptVal 0 = -6 ∧
    threeItemKnapsack.kfgRecourseVal 0 = 9 ∧ threeItemKnapsack.kfgLPRelaxVal 0 = 9 ∧
    threeItemKnapsack.kfgRecourseVal x1 = 6 ∧ threeItemKnapsack.kfgLPRelaxVal x1 = 8 ∧
    threeItemKnapsack.kfgRecourseVal x1 < threeItemKnapsack.kfgLPRelaxVal x1 ∧
    threeItemKnapsack.kfgRecourseVal x2 = 6 ∧ threeItemKnapsack.kfgLPRelaxVal x2 = 17 / 2 ∧
    threeItemKnapsack.kfgRecourseVal x2 < threeItemKnapsack.kfgLPRelaxVal x2 ∧
    threeItemKnapsack.toFortificationGame.IsEnumStrengtheningCoeff x1 dTilde ∧
    threeItemKnapsack.capacity < ∑ i ∈ P, threeItemKnapsack.weight i ∧
    ¬ ∃ y ∈ threeItemKnapsack.knapsackRecourseSet, ∀ i ∈ P, y i = 1 := by
  intro x1 x2 dTilde P
  have hd : ∀ i, 0 ≤ threeItemKnapsack.profit i := fun i ↦ by
    fin_cases i <;> norm_num [threeItemKnapsack]
  have ha : ∀ i, 0 ≤ threeItemKnapsack.weight i := fun i ↦ by
    fin_cases i <;> norm_num [threeItemKnapsack]
  have hb : 0 ≤ threeItemKnapsack.capacity := by norm_num [threeItemKnapsack]
  have hf : ∀ i, 0 ≤ threeItemKnapsack.fortCost i := fun _ ↦ by norm_num [threeItemKnapsack]
  have hg : ∀ i, 0 ≤ threeItemKnapsack.interdictCost i := fun _ ↦ by norm_num [threeItemKnapsack]
  have hBf : 0 ≤ threeItemKnapsack.fortBudget := by norm_num [threeItemKnapsack]
  have hBi : 0 ≤ threeItemKnapsack.interdictBudget := by norm_num [threeItemKnapsack]
  have h0W : (0 : Fin 3 → ℝ) ∈ threeItemKnapsack.kfgFortSet :=
    ⟨Optimization.isBinaryVec_zero, by simp⟩
  have hWne : threeItemKnapsack.kfgFortSet.Nonempty := ⟨0, h0W⟩
  have hopt : threeItemKnapsack.kfgOptVal = 6 := le_antisymm
    (threeItemKnapsack.kfgOptVal_le hWne fun _ hw ↦ (threeItem_kfgFortVal_eq_six hw).le)
    ((threeItem_kfgFortVal_eq_six h0W) ▸ threeItemKnapsack.kfgFortVal_le_kfgOptVal h0W)
  have hreform : threeItemKnapsack.kfgFortCutReformOptVal = 6 := by
    rw [← threeItemKnapsack.kfgOptVal_eq_kfgFortCutReformOptVal hBi hg hd ha hb, hopt]
  have hdual : threeItemKnapsack.toFortificationGame.optVal = -6 := by
    linarith [threeItemKnapsack.kfgOptVal_eq_neg_optVal ha]
  have hsep : threeItemKnapsack.toFortificationGame.sepOptVal 0 = -6 := by
    rw [threeItemKnapsack.kfg_sepOptVal_eq_neg_kfgFortVal hBi ha hb (fun _ ↦ by norm_num),
      threeItem_kfgFortVal_eq_six h0W]
  have hstr : threeItemKnapsack.toFortificationGame.IsEnumStrengtheningCoeff x1 dTilde := by
    classical
    refine threeItemKnapsack.isEnumStrengtheningCoeff_of_kfgLPRelaxVal hd ha hb
      (fun i ↦ by fin_cases i <;> simp [x1])
      (fun i ↦ by fin_cases i <;> norm_num [dTilde, threeItemKnapsack]) ?_
    intro Q hQ _
    have hsub : Q ⊆ ({0} : Finset (Fin 3)) := fun i hi ↦ by
      have hm := mem_support_iff.mp (hQ hi)
      fin_cases i <;> simp [x1] at hm ⊢
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl
    · have hdrop : fortDrop x1 (∅ : Finset (Fin 3)) = x1 := by ext i; simp
      rw [hdrop, Finset.sum_empty, threeItem_recourseVal_e0, threeItem_lpRelaxVal_e0]; norm_num
    · have hdrop : fortDrop x1 ({0} : Finset (Fin 3)) = 0 := by ext i; fin_cases i <;> simp [x1]
      rw [hdrop, Finset.sum_singleton, threeItem_recourseVal_e0, threeItem_lpRelaxVal_zero]
      norm_num [dTilde, threeItemKnapsack]
  have hcap : threeItemKnapsack.capacity < ∑ i ∈ P, threeItemKnapsack.weight i := by
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [P, Finset.sum_pair h12, threeItemKnapsack]; norm_num
  exact ⟨hd, ha, hb, hf, hg, hBf, hBi, hWne, threeItemKnapsack.knapsackRecourseSet_nonempty hb,
    hopt, hreform, hdual, hsep, threeItem_recourseVal_zero, threeItem_lpRelaxVal_zero,
    threeItem_recourseVal_e0, threeItem_lpRelaxVal_e0,
    by rw [threeItem_recourseVal_e0, threeItem_lpRelaxVal_e0]; norm_num,
    threeItem_recourseVal_e1, threeItem_lpRelaxVal_e1,
    by rw [threeItem_recourseVal_e1, threeItem_lpRelaxVal_e1]; norm_num,
    hstr, hcap, threeItemKnapsack.not_exists_mem_knapsackRecourseSet_of_capacity_lt_sum ha hcap⟩

end Witness

end KnapsackFortificationGame

end FortificationGame

end Papers.arxiv_2111_13400
