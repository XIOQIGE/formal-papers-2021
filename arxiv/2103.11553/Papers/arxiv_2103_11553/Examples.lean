module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wang, "Two Metrics on Rooted Unordered
   Trees with Labels", arXiv:2103.11553, https://arxiv.org/abs/2103.11553, DOI:
   https://doi.org/10.1186/s13015-022-00220-0. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11553.LeftRegularMetric
public import Papers.arxiv_2103_11553.PartiallyOrderedSemimetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Worked Examples, Figures, Table 1, and Developmental Tree Appendix

This module formalizes every concrete tree example, table entry, counterexample, and worked
appendix calculation in Yue Wang, *Two Metrics on Rooted Unordered Trees with Labels*
(`arXiv:2103.11553`).

## Main declarations

- `Papers.arxiv_2103_11553.Label3`, `Papers.arxiv_2103_11553.discreteMetricSpace`:
  three-label alphabet `{X, Y, Z}` with null label `none` (`N`), discrete label metric, and
  total order `Z < Y < X < N`.
- `Papers.arxiv_2103_11553.figEqui₁` .. `figEqui₄`,
  `Papers.arxiv_2103_11553.figEqui_equivClass`, `Papers.arxiv_2103_11553.figEqui_nodup`:
  exact four-element equivalence class of Fig. 5.
- `Papers.arxiv_2103_11553.treeT1` .. `treeT11`: trees from Figs. 6–8
  and verified `\mathrm{D_{BM}}` and `\mathrm{D_{LR}}` distances for all 16 pairs in Table 1.
- `Papers.arxiv_2103_11553.treeT12`, `Papers.arxiv_2103_11553.treeT13`: completions and
  `\mathrm{D_{OT}}`, `\mathrm{D_{BM}}`, `\mathrm{D_{LR}}` calculations from Figs. 9–11, plus
  `dLR_depends_on_linearOrder`.
- `Papers.arxiv_2103_11553.treeT14Star`, `treeT15Star`, `treeT16Star`: locked trees of Fig. 12
  witnessing non-transitivity of `\approx`, `\mathrm{D_{BM}^*}(T_{14}^*, T_{15}^*) =
  \mathrm{D_{BM}^*}(T_{14}^*, T_{16}^*) = 0`, `\mathrm{D_{BM}^*}(T_{15}^*, T_{16}^*) = 6`, and
  failure of the triangle inequality.
- `Papers.arxiv_2103_11553.DevLabel`, `treeTA`, `treeTS`: developmental trees of
  *Arabidopsis thaliana* (Fig. 2) and sea urchin (Fig. 4), their label strings, intermediate
  `\mathrm{D_{BM}}` steps, left-regularized forms (Fig. 13), and `\mathrm{D_{BM}}(T_{\mathrm{A}},
  T_{\mathrm{S}}) = \mathrm{D_{LR}}(T_{\mathrm{A}}, T_{\mathrm{S}}) = 8` (Appendix).

## Source correspondence

- `Two_metrics_on_trees.tex`:
  - Fig. 5 (lines 177–190): `figEqui₁`..`figEqui₄`, `figEqui_equivClass`.
  - Figs. 6–8 & Table 1 (lines 213–301): `treeT1`..`treeT11`,
    `table1_T1_T2`..`table1_T10_T11`.
  - Figs. 9–11 (lines 314–344, 372, 379, 456–471, 482, 532):
    `treeT12`, `treeT13`, `dOT_T12_T13_level2`, `dOT_T12_T13_level3`, `dBM_T12_T13`,
    `labelString_T12_level2`, `isLeftRegular_T13_level2`, `dLR_T12_T13`,
    `dLR_depends_on_linearOrder`.
  - Fig. 12 (lines 546–578): `treeT14Star`, `treeT15Star`, `treeT16Star`,
    `semiEquiv_T14_T15`, `semiEquiv_T14_T16`, `not_semiEquiv_T15_T16`,
    `not_lockedEquiv_T14_T15`, `dBMStar_T14_T15`, `dBMStar_T14_T16`, `dBMStar_T15_T16`,
    `dBMStar_triangle_counterexample`.
  - Appendix & Figs. 2, 4, 13 (lines 96–107, 162–173, 656–818):
    `DevLabel`, `treeTA`, `treeTS`, `labelString_treeTA`, `labelString_treeTS`,
    `appendix_step2_1`..`appendix_step2_4`, `dBM_treeTA_treeTS`,
    `labelString_leftRegularize_treeTA`, `labelString_leftRegularize_treeTS`,
    `dLR_treeTA_treeTS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_11553

/-! ### 1. Discrete Label Metric, Computable Rank Order, and Exact Evaluators -/

section DiscreteEvaluators

/-- Discrete metric on any type with decidable equality: distinct labels have distance `1`. -/
@[expose, instance_reducible]
def discreteMetricSpace (β : Type*) [DecidableEq β] : MetricSpace β where
  dist x y := if x = y then 0 else 1
  dist_self x := by simp
  dist_comm x y := by by_cases h : x = y <;> simp [h, eq_comm]
  dist_triangle x y z := by
    by_cases hxy : x = y <;> by_cases hyz : y = z <;> by_cases hxz : x = z <;> simp_all
  eq_of_dist_eq_zero {x y} h := by
    by_contra hne
    simp [hne] at h

/-- Computable `LinearOrder` induced by an injective rank function `f : β → ℕ`. -/
@[expose, instance_reducible]
def linearOrderOfRank {β : Type*} [DecidableEq β] (f : β → ℕ)
    (hf : Function.Injective f) : LinearOrder β where
  le x y := f x ≤ f y
  lt x y := f x < f y
  le_refl _ := le_rfl
  le_trans _ _ _ := Nat.le_trans
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  le_antisymm _ _ h₁ h₂ := hf (Nat.le_antisymm h₁ h₂)
  le_total _ _ := Nat.le_total _ _
  toDecidableLE x y := inferInstanceAs (Decidable (f x ≤ f y))
  toDecidableLT x y := inferInstanceAs (Decidable (f x < f y))
  toDecidableEq := inferInstance

/-- Natural-number evaluator for `\mathrm{D_{OT}}` with unit weights and the discrete metric. -/
@[expose] def natOrderedDist {β : Type*} [DecidableEq β] :
    ∀ {m : ℕ}, CompleteBinaryTree β m → CompleteBinaryTree β m → ℕ
  | 0, .leaf x, .leaf y => if x = y then 0 else 1
  | _ + 1, .node x l₁ r₁, .node y l₂ r₂ =>
      (if x = y then 0 else 1) + natOrderedDist l₁ l₂ + natOrderedDist r₁ r₂

/-- Natural-number evaluator for `\mathrm{D_{BM}}` with unit weights and the discrete metric. -/
@[expose] def natBmDP {β : Type*} [DecidableEq β] :
    ∀ {m : ℕ}, CompleteBinaryTree β m → CompleteBinaryTree β m → ℕ
  | 0, .leaf x, .leaf y => if x = y then 0 else 1
  | _ + 1, .node x l₁ r₁, .node y l₂ r₂ =>
      (if x = y then 0 else 1) +
        min (natBmDP l₁ l₂ + natBmDP r₁ r₂) (natBmDP l₁ r₂ + natBmDP r₁ l₂)

/-- Natural-number evaluator for `\mathrm{D_{BM}^*}` with unit weights and the discrete metric. -/
@[expose] def natBsmDP {β : Type*} [DecidableEq β] :
    ∀ {m : ℕ}, LockedCompleteTree β m → LockedCompleteTree β m → ℕ
  | 0, .leaf x, .leaf y => if x = y then 0 else 1
  | _ + 1, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂ =>
      (if x = y then 0 else 1) +
        if lck₁ && lck₂ then natBsmDP l₁ l₂ + natBsmDP r₁ r₂
        else min (natBsmDP l₁ l₂ + natBsmDP r₁ r₂) (natBsmDP l₁ r₂ + natBsmDP r₁ l₂)

theorem orderedDist_unitWeight_eq_natOrderedDist {β : Type*} [DecidableEq β] [Dist β]
    (hdist : ∀ x y : β, dist x y = if x = y then 0 else 1) :
    ∀ {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m),
      orderedDist unitWeight t₁ t₂ = (natOrderedDist t₁ t₂ : ℝ)
  | 0, .leaf x, .leaf y => by
    simp only [orderedDist_leaf, unitWeight, one_mul, hdist, natOrderedDist]
    split_ifs <;> simp
  | _ + 1, .node x l₁ r₁, .node y l₂ r₂ => by
    simp only [orderedDist_node, unitWeight, one_mul, hdist, natOrderedDist]
    have hshift : (fun _ : ℕ ↦ (1 : ℝ)) = unitWeight := rfl
    rw [hshift, orderedDist_unitWeight_eq_natOrderedDist hdist l₁ l₂,
      orderedDist_unitWeight_eq_natOrderedDist hdist r₁ r₂]
    split_ifs <;> push_cast <;> ring

theorem bmDP_unitWeight_eq_natBmDP {β : Type*} [DecidableEq β] [Dist β]
    (hdist : ∀ x y : β, dist x y = if x = y then 0 else 1) :
    ∀ {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m),
      bmDP unitWeight t₁ t₂ = (natBmDP t₁ t₂ : ℝ)
  | 0, .leaf x, .leaf y => by
    simp only [bmDP_leaf, unitWeight, one_mul, hdist, natBmDP]
    split_ifs <;> simp
  | _ + 1, .node x l₁ r₁, .node y l₂ r₂ => by
    simp only [bmDP_node, unitWeight, one_mul, hdist, natBmDP]
    have hshift : (fun _ : ℕ ↦ (1 : ℝ)) = unitWeight := rfl
    rw [hshift, bmDP_unitWeight_eq_natBmDP hdist l₁ l₂, bmDP_unitWeight_eq_natBmDP hdist r₁ r₂,
      bmDP_unitWeight_eq_natBmDP hdist l₁ r₂, bmDP_unitWeight_eq_natBmDP hdist r₁ l₂]
    split_ifs <;> push_cast <;> rfl

theorem bsmDP_unitWeight_eq_natBsmDP {β : Type*} [DecidableEq β] [Dist β]
    (hdist : ∀ x y : β, dist x y = if x = y then 0 else 1) :
    ∀ {m : ℕ} (t₁ t₂ : LockedCompleteTree β m),
      bsmDP unitWeight t₁ t₂ = (natBsmDP t₁ t₂ : ℝ)
  | 0, .leaf x, .leaf y => by
    simp only [bsmDP_leaf, unitWeight, one_mul, hdist, natBsmDP]
    split_ifs <;> simp
  | _ + 1, .node x lck₁ l₁ r₁, .node y lck₂ l₂ r₂ => by
    simp only [bsmDP_node, unitWeight, one_mul, hdist, natBsmDP]
    have hshift : (fun _ : ℕ ↦ (1 : ℝ)) = unitWeight := rfl
    rw [hshift, bsmDP_unitWeight_eq_natBsmDP hdist l₁ l₂, bsmDP_unitWeight_eq_natBsmDP hdist r₁ r₂,
      bsmDP_unitWeight_eq_natBsmDP hdist l₁ r₂, bsmDP_unitWeight_eq_natBsmDP hdist r₁ l₂]
    cases lck₁ && lck₂ <;> split_ifs <;> push_cast <;> rfl

end DiscreteEvaluators

/-! ### 2. Three-Label Alphabet {X, Y, Z} with Null Label N -/

section ThreeLabelExamples

/-- Three-element label alphabet `\mathcal{L} = \{X, Y, Z\}`. -/
inductive Label3 : Type where
  | Z : Label3
  | Y : Label3
  | X : Label3
  deriving DecidableEq, Repr

/-- Rank implementing the total order `Z < Y < X < N` (`N = none`) on `\bar{\mathcal{L}}`. -/
@[expose] def optionLabel3Rank : Option Label3 → ℕ
  | some .Z => 0
  | some .Y => 1
  | some .X => 2
  | none => 3

theorem optionLabel3Rank_injective : Function.Injective optionLabel3Rank := by
  intro a b h
  cases a with
  | none => cases b with
    | none => rfl
    | some b => cases b <;> cases h
  | some a => cases b with
    | none => cases a <;> cases h
    | some b => cases a <;> cases b <;> first | rfl | cases h

/-- Total order `Z < Y < X < N` on `\bar{\mathcal{L}} = \{X, Y, Z, N\}`. -/
@[expose, instance_reducible]
def optionLabel3LinearOrder : LinearOrder (Option Label3) :=
  linearOrderOfRank optionLabel3Rank optionLabel3Rank_injective

/-- Alternative rank `Y < Z < X < N` used to witness order-dependence of `\mathrm{D_{LR}}`. -/
@[expose] def optionLabel3AltRank : Option Label3 → ℕ
  | some .Y => 0
  | some .Z => 1
  | some .X => 2
  | none => 3

theorem optionLabel3AltRank_injective : Function.Injective optionLabel3AltRank := by
  intro a b h
  cases a with
  | none => cases b with
    | none => rfl
    | some b => cases b <;> cases h
  | some a => cases b with
    | none => cases a <;> cases h
    | some b => cases a <;> cases b <;> first | rfl | cases h

/-- Alternative total order `Y < Z < X < N` on `\bar{\mathcal{L}}`. -/
@[expose, instance_reducible]
def optionLabel3AltLinearOrder : LinearOrder (Option Label3) :=
  linearOrderOfRank optionLabel3AltRank optionLabel3AltRank_injective

/-- Discrete `MetricSpace` on `\bar{\mathcal{L}} = Option Label3`. -/
@[expose, instance_reducible]
def optionLabel3MetricSpace : MetricSpace (Option Label3) :=
  discreteMetricSpace (Option Label3)

private lemma optionLabel3_dist_eq (x y : Option Label3) :
    @dist _ optionLabel3MetricSpace.toDist x y = if x = y then 0 else 1 := rfl

/-! #### Four-Element Equivalence Class -/

/-- Completed level-2 ordered tree `X(Y(N, N), Z(X, Y))`. -/
@[expose] def figEqui₁ : CompleteBinaryTree (Option Label3) 2 :=
  .node (some .X)
    (.node (some .Y) (.leaf none) (.leaf none))
    (.node (some .Z) (.leaf (some .X)) (.leaf (some .Y)))

/-- Completed level-2 ordered tree `X(Y(N, N), Z(Y, X))`. -/
@[expose] def figEqui₂ : CompleteBinaryTree (Option Label3) 2 :=
  .node (some .X)
    (.node (some .Y) (.leaf none) (.leaf none))
    (.node (some .Z) (.leaf (some .Y)) (.leaf (some .X)))

/-- Completed level-2 ordered tree `X(Z(X, Y), Y(N, N))`. -/
@[expose] def figEqui₃ : CompleteBinaryTree (Option Label3) 2 :=
  .node (some .X)
    (.node (some .Z) (.leaf (some .X)) (.leaf (some .Y)))
    (.node (some .Y) (.leaf none) (.leaf none))

/-- Completed level-2 ordered tree `X(Z(Y, X), Y(N, N))`. -/
@[expose] def figEqui₄ : CompleteBinaryTree (Option Label3) 2 :=
  .node (some .X)
    (.node (some .Z) (.leaf (some .Y)) (.leaf (some .X)))
    (.node (some .Y) (.leaf none) (.leaf none))

/-- The four trees `figEqui₁`, `figEqui₂`, `figEqui₃`, `figEqui₄` form the exact unordered
equivalence class of `figEqui₁`. -/
theorem figEqui_equivClass (t : CompleteBinaryTree (Option Label3) 2) :
    TreeEquiv figEqui₁ t ↔ t ∈ [figEqui₁, figEqui₂, figEqui₃, figEqui₄] := by
  rw [← mem_equivTrees_iff]
  constructor
  · intro ht
    have hsub : ∀ u ∈ equivTrees figEqui₁, u ∈ [figEqui₁, figEqui₂, figEqui₃, figEqui₄] := by
      decide
    exact hsub t ht
  · intro ht
    have hsub : ∀ u ∈ [figEqui₁, figEqui₂, figEqui₃, figEqui₄], u ∈ equivTrees figEqui₁ := by
      decide
    exact hsub t ht

theorem figEqui_nodup : [figEqui₁, figEqui₂, figEqui₃, figEqui₄].Nodup := by decide

/-! #### Completion, Best-Match, and Left-Regular Calculations on `T_12` and `T_13` -/

/-- Binary tree `T_{12} = X(Y, Z(Y, Z))`. -/
@[expose] def treeT12 : BinaryTree Label3 :=
  .node .X (.node .Y .nil .nil) (.node .Z (.node .Y .nil .nil) (.node .Z .nil .nil))

/-- Binary tree `T_{13} = Y(Y)`. -/
@[expose] def treeT13 : BinaryTree Label3 :=
  .node .Y (.node .Y .nil .nil) .nil

theorem edgeDepth_treeT12 : edgeDepth treeT12 = 2 := rfl

theorem edgeDepth_treeT13 : edgeDepth treeT13 = 1 := rfl

/-- Ordered distance `\mathrm{D_{OT}}(\bar{T}_{12}(2), \bar{T}_{13}(2)) = 4`. -/
theorem dOT_T12_T13_level2 :
    @dOT _ optionLabel3MetricSpace.toDist unitWeight 2 treeT12 treeT13 = 4 := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  rw [dOT_def]
  rw [orderedDist_unitWeight_eq_natOrderedDist optionLabel3_dist_eq]
  have hval : natOrderedDist (completeTree treeT12 2) (completeTree treeT13 2) = 4 := by decide
  rw [hval]
  norm_num

/-- Ordered distance `\mathrm{D_{OT}}(\bar{T}_{12}(3), \bar{T}_{13}(3)) = 4`. -/
theorem dOT_T12_T13_level3 :
    @dOT _ optionLabel3MetricSpace.toDist unitWeight 3 treeT12 treeT13 = 4 := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  rw [dOT_def]
  rw [orderedDist_unitWeight_eq_natOrderedDist optionLabel3_dist_eq]
  have hval : natOrderedDist (completeTree treeT12 3) (completeTree treeT13 3) = 4 := by decide
  rw [hval]
  norm_num

/-- Best-match distance `\mathrm{D_{BM}}(T_{12}, T_{13}) = 4`. -/
theorem dBM_T12_T13 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 2
      (completeTree treeT12 2) (completeTree treeT13 2) = 4 := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  rw [dBM_eq_bmDP, bmDP_unitWeight_eq_natBmDP optionLabel3_dist_eq]
  have hval : natBmDP (completeTree treeT12 2) (completeTree treeT13 2) = 4 := by decide
  rw [hval]
  norm_num

/-- The breadth-first label string of `\bar{T}_{12}(2)` is `XYZNNYZ`. -/
theorem labelString_T12_level2 :
    labelString (completeTree treeT12 2) =
      [some .X, some .Y, some .Z, none, none, some .Y, some .Z] := rfl

/-- Left-regularized `\bar{T}_{12}(2)` under `Z < Y < X < N` has label string `XZYZYNN`. -/
theorem labelString_leftRegularize_T12_level2 :
    labelString (@leftRegularize _ optionLabel3LinearOrder 2 (completeTree treeT12 2)) =
      [some .X, some .Z, some .Y, some .Z, some .Y, none, none] := by
  decide

/-- The completed tree `\bar{T}_{13}(2)` is already left-regularized under `Z < Y < X < N`. -/
theorem isLeftRegular_T13_level2 :
    @IsLeftRegular _ optionLabel3LinearOrder 2 (completeTree treeT13 2) := by
  refine ⟨⟨trivial, trivial, by decide⟩, ⟨trivial, trivial, by decide⟩, by decide⟩

/-- Left-regular distance `\mathrm{D_{LR}}(T_{12}, T_{13}) = 5` under `Z < Y < X < N`. -/
theorem dLR_T12_T13 :
    @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
      (completeTree treeT12 2) (completeTree treeT13 2) = 5 := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  let : LinearOrder (Option Label3) := optionLabel3LinearOrder
  rw [dLR_def]
  rw [orderedDist_unitWeight_eq_natOrderedDist optionLabel3_dist_eq]
  have hval :
      natOrderedDist (@leftRegularize _ optionLabel3LinearOrder 2 (completeTree treeT12 2))
        (@leftRegularize _ optionLabel3LinearOrder 2 (completeTree treeT13 2)) = 5 := by
    decide
  rw [hval]
  norm_num

/-- The left-regular distance `\mathrm{D_{LR}}` depends on the choice of total order on
`\bar{\mathcal{L}}`: changing `Z < Y < X < N` to `Y < Z < X < N` changes
`\mathrm{D_{LR}}(T_{12}, T_{13})` from `5` to `4`. -/
theorem dLR_depends_on_linearOrder :
    @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT12 2) (completeTree treeT13 2) ≠
      @dLR _ optionLabel3AltLinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT12 2) (completeTree treeT13 2) := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  let : LinearOrder (Option Label3) := optionLabel3AltLinearOrder
  rw [dLR_T12_T13]
  rw [dLR_def]
  rw [orderedDist_unitWeight_eq_natOrderedDist optionLabel3_dist_eq]
  have hval :
      natOrderedDist (@leftRegularize _ optionLabel3AltLinearOrder 2 (completeTree treeT12 2))
        (@leftRegularize _ optionLabel3AltLinearOrder 2 (completeTree treeT13 2)) = 4 := by
    decide
  rw [hval]
  norm_num

/-! #### Benchmark Trees `T_1`–`T_11` and All 16 Distance Pairs -/

/-- Benchmark tree `T_1 = X(X(X, Y), X(X, Y))`. -/
@[expose] def treeT1 : BinaryTree Label3 :=
  .node .X (.node .X (.node .X .nil .nil) (.node .Y .nil .nil))
    (.node .X (.node .X .nil .nil) (.node .Y .nil .nil))

/-- Benchmark tree `T_2 = Y(Y(X, Y), Y(X, Y))`. -/
@[expose] def treeT2 : BinaryTree Label3 :=
  .node .Y (.node .Y (.node .X .nil .nil) (.node .Y .nil .nil))
    (.node .Y (.node .X .nil .nil) (.node .Y .nil .nil))

/-- Benchmark tree `T_3 = Z(Z(X, X), Z(Y, Y))`. -/
@[expose] def treeT3 : BinaryTree Label3 :=
  .node .Z (.node .Z (.node .X .nil .nil) (.node .X .nil .nil))
    (.node .Z (.node .Y .nil .nil) (.node .Y .nil .nil))

/-- Benchmark tree `T_4 = X(X(X))`. -/
@[expose] def treeT4 : BinaryTree Label3 :=
  .node .X (.node .X (.node .X .nil .nil) .nil) .nil

/-- Benchmark tree `T_5 = X(Y(Y))`. -/
@[expose] def treeT5 : BinaryTree Label3 :=
  .node .X (.node .Y (.node .Y .nil .nil) .nil) .nil

/-- Benchmark tree `T_6 = X(Z(Z, Z), Z(Z, Z))`. -/
@[expose] def treeT6 : BinaryTree Label3 :=
  .node .X (.node .Z (.node .Z .nil .nil) (.node .Z .nil .nil))
    (.node .Z (.node .Z .nil .nil) (.node .Z .nil .nil))

/-- Benchmark tree `T_7 = Z(X, Y(Z(X, Y)))`. -/
@[expose] def treeT7 : BinaryTree Label3 :=
  .node .Z (.node .X .nil .nil)
    (.node .Y (.node .Z (.node .X .nil .nil) (.node .Y .nil .nil)) .nil)

/-- Benchmark tree `T_8 = Z(X, Y(Z(X, Z)))`. -/
@[expose] def treeT8 : BinaryTree Label3 :=
  .node .Z (.node .X .nil .nil)
    (.node .Y (.node .Z (.node .X .nil .nil) (.node .Z .nil .nil)) .nil)

/-- Benchmark tree `T_9 = X(Y, Z(X(X, X)))`. -/
@[expose] def treeT9 : BinaryTree Label3 :=
  .node .X (.node .Y .nil .nil)
    (.node .Z (.node .X (.node .X .nil .nil) (.node .X .nil .nil)) .nil)

/-- Benchmark tree `T_{10} = Z(Z, Y(Z(X, Y)))`. -/
@[expose] def treeT10 : BinaryTree Label3 :=
  .node .Z (.node .Z .nil .nil)
    (.node .Y (.node .Z (.node .X .nil .nil) (.node .Y .nil .nil)) .nil)

/-- Benchmark tree `T_{11} = X(T_7)`. -/
@[expose] def treeT11 : BinaryTree Label3 :=
  .node .X treeT7 .nil

private theorem table1_eval (m : ℕ) (t₁ t₂ : BinaryTree Label3) (kBM kLR : ℕ)
    (hBM : natBmDP (completeTree t₁ m) (completeTree t₂ m) = kBM)
    (hLR : natOrderedDist
      (@leftRegularize _ optionLabel3LinearOrder m (completeTree t₁ m))
      (@leftRegularize _ optionLabel3LinearOrder m (completeTree t₂ m)) = kLR) :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight m (completeTree t₁ m) (completeTree t₂ m) =
        (kBM : ℝ) ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight m
        (completeTree t₁ m) (completeTree t₂ m) = (kLR : ℝ) := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  let : LinearOrder (Option Label3) := optionLabel3LinearOrder
  constructor
  · rw [dBM_eq_bmDP, bmDP_unitWeight_eq_natBmDP optionLabel3_dist_eq, hBM]
  · rw [dLR_def, orderedDist_unitWeight_eq_natOrderedDist optionLabel3_dist_eq, hLR]

theorem table1_T1_T2 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT1 2) (completeTree treeT2 2) = 3 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT1 2) (completeTree treeT2 2) = 3 :=
  table1_eval 2 treeT1 treeT2 3 3 (by decide) (by decide)

theorem table1_T1_T3 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT1 2) (completeTree treeT3 2) = 5 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT1 2) (completeTree treeT3 2) = 5 :=
  table1_eval 2 treeT1 treeT3 5 5 (by decide) (by decide)

theorem table1_T2_T3 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT2 2) (completeTree treeT3 2) = 5 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT2 2) (completeTree treeT3 2) = 5 :=
  table1_eval 2 treeT2 treeT3 5 5 (by decide) (by decide)

theorem table1_T4_T5 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT4 2) (completeTree treeT5 2) = 2 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT4 2) (completeTree treeT5 2) = 2 :=
  table1_eval 2 treeT4 treeT5 2 2 (by decide) (by decide)

theorem table1_T4_T6 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT4 2) (completeTree treeT6 2) = 6 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT4 2) (completeTree treeT6 2) = 6 :=
  table1_eval 2 treeT4 treeT6 6 6 (by decide) (by decide)

theorem table1_T5_T6 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT5 2) (completeTree treeT6 2) = 6 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 2
        (completeTree treeT5 2) (completeTree treeT6 2) = 6 :=
  table1_eval 2 treeT5 treeT6 6 6 (by decide) (by decide)

theorem table1_T7_T8 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT7 3) (completeTree treeT8 3) = 1 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT7 3) (completeTree treeT8 3) = 1 := by
  simpa using table1_eval 3 treeT7 treeT8 1 1 (by decide) (by decide)

theorem table1_T7_T9 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT7 3) (completeTree treeT9 3) = 5 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT7 3) (completeTree treeT9 3) = 5 :=
  table1_eval 3 treeT7 treeT9 5 5 (by decide) (by decide)

theorem table1_T7_T10 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT7 3) (completeTree treeT10 3) = 1 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT7 3) (completeTree treeT10 3) = 8 := by
  simpa using table1_eval 3 treeT7 treeT10 1 8 (by decide) (by decide)

theorem table1_T7_T11 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT7 4) (completeTree treeT11 4) = 9 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT7 4) (completeTree treeT11 4) = 9 :=
  table1_eval 4 treeT7 treeT11 9 9 (by decide) (by decide)

theorem table1_T8_T9 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT8 3) (completeTree treeT9 3) = 5 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT8 3) (completeTree treeT9 3) = 5 :=
  table1_eval 3 treeT8 treeT9 5 5 (by decide) (by decide)

theorem table1_T8_T10 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT8 3) (completeTree treeT10 3) = 2 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT8 3) (completeTree treeT10 3) = 8 :=
  table1_eval 3 treeT8 treeT10 2 8 (by decide) (by decide)

theorem table1_T8_T11 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT8 4) (completeTree treeT11 4) = 8 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT8 4) (completeTree treeT11 4) = 8 :=
  table1_eval 4 treeT8 treeT11 8 8 (by decide) (by decide)

theorem table1_T9_T10 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT9 3) (completeTree treeT10 3) = 5 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 3
        (completeTree treeT9 3) (completeTree treeT10 3) = 7 :=
  table1_eval 3 treeT9 treeT10 5 7 (by decide) (by decide)

theorem table1_T9_T11 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT9 4) (completeTree treeT11 4) = 7 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT9 4) (completeTree treeT11 4) = 7 :=
  table1_eval 4 treeT9 treeT11 7 7 (by decide) (by decide)

theorem table1_T10_T11 :
    @dBM _ optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT10 4) (completeTree treeT11 4) = 9 ∧
      @dLR _ optionLabel3LinearOrder optionLabel3MetricSpace.toDist unitWeight 4
        (completeTree treeT10 4) (completeTree treeT11 4) = 10 :=
  table1_eval 4 treeT10 treeT11 9 10 (by decide) (by decide)

/-! #### Partially Ordered Trees `T_14^*`, `T_15^*`, `T_16^*` -/

/-- Partially ordered tree `T_{14}^*` with no lock marks: `X(Y(N, N), Z(X, Y))`. -/
@[expose] def treeT14Star : LockedCompleteTree (Option Label3) 2 :=
  .node (some .X) false
    (.node (some .Y) false (.leaf none) (.leaf none))
    (.node (some .Z) false (.leaf (some .X)) (.leaf (some .Y)))

/-- Partially ordered tree `T_{15}^*` with locked `X` and `Z`, and children `(Y, X)` under `Z`. -/
@[expose] def treeT15Star : LockedCompleteTree (Option Label3) 2 :=
  .node (some .X) true
    (.node (some .Y) false (.leaf none) (.leaf none))
    (.node (some .Z) true (.leaf (some .Y)) (.leaf (some .X)))

/-- Partially ordered tree `T_{16}^*` with locked `X` and `Z`, placing `Z(X, Y)` on the left. -/
@[expose] def treeT16Star : LockedCompleteTree (Option Label3) 2 :=
  .node (some .X) true
    (.node (some .Z) true (.leaf (some .X)) (.leaf (some .Y)))
    (.node (some .Y) false (.leaf none) (.leaf none))

theorem semiEquiv_T14_T15 : SemiEquiv treeT14Star treeT15Star :=
  ⟨treeT15Star.eraseLocks,
    ⟨rfl, Or.inl ⟨⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩⟩,
    reducesTo_eraseLocks treeT15Star⟩

theorem semiEquiv_T14_T16 : SemiEquiv treeT14Star treeT16Star :=
  ⟨treeT16Star.eraseLocks,
    ⟨rfl, Or.inr ⟨rfl, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩, ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩⟩⟩,
    reducesTo_eraseLocks treeT16Star⟩

theorem not_lockedEquiv_T14_T15 : ¬ LockedEquiv treeT14Star treeT15Star := by
  intro h
  rcases h with ⟨_, hbool, _⟩
  cases hbool

theorem dBMStar_T14_T15 :
    @dBMStar _ optionLabel3MetricSpace.toDist unitWeight 2 treeT14Star treeT15Star = 0 := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  rw [dBMStar_eq_bsmDP, bsmDP_unitWeight_eq_natBsmDP optionLabel3_dist_eq]
  have hval : natBsmDP treeT14Star treeT15Star = 0 := by decide
  rw [hval]
  norm_num

theorem dBMStar_T14_T16 :
    @dBMStar _ optionLabel3MetricSpace.toDist unitWeight 2 treeT14Star treeT16Star = 0 := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  rw [dBMStar_eq_bsmDP, bsmDP_unitWeight_eq_natBsmDP optionLabel3_dist_eq]
  have hval : natBsmDP treeT14Star treeT16Star = 0 := by decide
  rw [hval]
  norm_num

theorem dBMStar_T15_T16 :
    @dBMStar _ optionLabel3MetricSpace.toDist unitWeight 2 treeT15Star treeT16Star = 6 := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  rw [dBMStar_eq_bsmDP, bsmDP_unitWeight_eq_natBsmDP optionLabel3_dist_eq]
  have hval : natBsmDP treeT15Star treeT16Star = 6 := by decide
  rw [hval]
  norm_num

theorem not_semiEquiv_T15_T16 : ¬ SemiEquiv treeT15Star treeT16Star := by
  let : MetricSpace (Option Label3) := optionLabel3MetricSpace
  intro h
  have hzero :
      @bsmDP _ optionLabel3MetricSpace.toDist unitWeight 2 treeT15Star treeT16Star = 0 :=
    (@bsmDP_eq_zero_iff_semiEquiv _ optionLabel3MetricSpace 2 unitWeight
      isPosWeight_unitWeight treeT15Star treeT16Star).mpr h
  have hsix := dBMStar_T15_T16
  rw [dBMStar_eq_bsmDP] at hsix
  linarith

/-- The locked trees `T_{14}^*`, `T_{15}^*`, and `T_{16}^*` violate the triangle inequality for
`\mathrm{D_{BM}^*}` (`0 + 0 < 6`). -/
theorem dBMStar_triangle_counterexample :
    @dBMStar _ optionLabel3MetricSpace.toDist unitWeight 2 treeT14Star treeT15Star +
      @dBMStar _ optionLabel3MetricSpace.toDist unitWeight 2 treeT14Star treeT16Star <
      @dBMStar _ optionLabel3MetricSpace.toDist unitWeight 2 treeT15Star treeT16Star := by
  rw [dBMStar_T14_T15, dBMStar_T14_T16, dBMStar_T15_T16]
  norm_num

end ThreeLabelExamples

/-! ### 3. Developmental Trees of Arabidopsis thaliana and Sea Urchin -/

section DevelopmentalTrees

/-- Cell-event label alphabet `{Z, X, W, S}` ordered by `Z < X < W < S`. -/
inductive DevLabel : Type where
  | Z : DevLabel
  | X : DevLabel
  | W : DevLabel
  | S : DevLabel
  deriving DecidableEq, Repr

/-- Rank implementing `Z < X < W < S`. -/
@[expose] def devLabelRank : DevLabel → ℕ
  | .Z => 0
  | .X => 1
  | .W => 2
  | .S => 3

theorem devLabelRank_injective : Function.Injective devLabelRank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | cases h

instance instLinearOrderDevLabel : LinearOrder DevLabel :=
  linearOrderOfRank devLabelRank devLabelRank_injective

instance instMetricSpaceDevLabel : MetricSpace DevLabel :=
  discreteMetricSpace DevLabel

private lemma devLabel_dist_eq (x y : DevLabel) :
    dist x y = if x = y then 0 else 1 := rfl

/-- Left level-1 subtree of `T_{\mathrm{A}}`: `XWWWWWW`. -/
@[expose] def treeTALeft : CompleteBinaryTree DevLabel 2 :=
  .node .X
    (.node .W (.leaf .W) (.leaf .W))
    (.node .W (.leaf .W) (.leaf .W))

/-- Right level-1 subtree of `T_{\mathrm{A}}`: `ZZZSSZZ`. -/
@[expose] def treeTARight : CompleteBinaryTree DevLabel 2 :=
  .node .Z
    (.node .Z (.leaf .S) (.leaf .S))
    (.node .Z (.leaf .Z) (.leaf .Z))

/-- Developmental tree `T_{\mathrm{A}}` of *Arabidopsis thaliana*. -/
@[expose] def treeTA : CompleteBinaryTree DevLabel 3 :=
  .node .W treeTALeft treeTARight

/-- Left level-1 subtree of `T_{\mathrm{S}}`: `XWWXXXX`. -/
@[expose] def treeTSLeft : CompleteBinaryTree DevLabel 2 :=
  .node .X
    (.node .W (.leaf .X) (.leaf .X))
    (.node .W (.leaf .X) (.leaf .X))

/-- Right level-1 subtree of `T_{\mathrm{S}}`: `XWWWWWW`. -/
@[expose] def treeTSRight : CompleteBinaryTree DevLabel 2 :=
  .node .X
    (.node .W (.leaf .W) (.leaf .W))
    (.node .W (.leaf .W) (.leaf .W))

/-- Developmental tree `T_{\mathrm{S}}` of sea urchin. -/
@[expose] def treeTS : CompleteBinaryTree DevLabel 3 :=
  .node .X treeTSLeft treeTSRight

/-- The breadth-first label string of `T_{\mathrm{A}}` is `WXZWWZZWWWWSSZZ`. -/
theorem labelString_treeTA :
    labelString treeTA =
      [.W, .X, .Z, .W, .W, .Z, .Z, .W, .W, .W, .W, .S, .S, .Z, .Z] := rfl

/-- The breadth-first label string of `T_{\mathrm{S}}` is `XXXWWWWXXXXWWWW`. -/
theorem labelString_treeTS :
    labelString treeTS =
      [.X, .X, .X, .W, .W, .W, .W, .X, .X, .X, .X, .W, .W, .W, .W] := rfl

/-- Best-match distance between left level-1 subtrees:
`\mathrm{D_{BM}}(XWWWWWW, XWWXXXX) = 4`. -/
theorem appendix_step2_1 : dBM unitWeight treeTALeft treeTSLeft = 4 := by
  rw [dBM_eq_bmDP, bmDP_unitWeight_eq_natBmDP devLabel_dist_eq]
  have h : natBmDP treeTALeft treeTSLeft = 4 := by decide
  rw [h]; norm_num

/-- Best-match distance between right level-1 subtrees:
`\mathrm{D_{BM}}(ZZZSSZZ, XWWWWWW) = 7`. -/
theorem appendix_step2_2 : dBM unitWeight treeTARight treeTSRight = 7 := by
  rw [dBM_eq_bmDP, bmDP_unitWeight_eq_natBmDP devLabel_dist_eq]
  have h : natBmDP treeTARight treeTSRight = 7 := by decide
  rw [h]; norm_num

/-- Best-match distance between `treeTALeft` and `treeTSRight`:
`\mathrm{D_{BM}}(XWWWWWW, XWWWWWW) = 0`. -/
theorem appendix_step2_3 : dBM unitWeight treeTALeft treeTSRight = 0 := by
  rw [dBM_eq_bmDP, bmDP_unitWeight_eq_natBmDP devLabel_dist_eq]
  have h : natBmDP treeTALeft treeTSRight = 0 := by decide
  rw [h]; norm_num

/-- Best-match distance between `treeTARight` and `treeTSLeft`:
`\mathrm{D_{BM}}(ZZZSSZZ, XWWXXXX) = 7`. -/
theorem appendix_step2_4 : dBM unitWeight treeTARight treeTSLeft = 7 := by
  rw [dBM_eq_bmDP, bmDP_unitWeight_eq_natBmDP devLabel_dist_eq]
  have h : natBmDP treeTARight treeTSLeft = 7 := by decide
  rw [h]; norm_num

/-- Best-match distance between the developmental trees:
`\mathrm{D_{BM}}(T_{\mathrm{A}}, T_{\mathrm{S}}) = 8`. -/
theorem dBM_treeTA_treeTS : dBM unitWeight treeTA treeTS = 8 := by
  rw [dBM_eq_bmDP, bmDP_unitWeight_eq_natBmDP devLabel_dist_eq]
  have h : natBmDP treeTA treeTS = 8 := by decide
  rw [h]; norm_num

/-- The breadth-first label string of left-regularized `\tilde{T}_{\mathrm{A}}` is
`WZXZZWWZZSSWWWW`. -/
theorem labelString_leftRegularize_treeTA :
    labelString (leftRegularize treeTA) =
      [.W, .Z, .X, .Z, .Z, .W, .W, .Z, .Z, .S, .S, .W, .W, .W, .W] := by
  decide

/-- The developmental tree `T_{\mathrm{S}}` is already left-regularized under `Z < X < W < S`. -/
theorem labelString_leftRegularize_treeTS :
    labelString (leftRegularize treeTS) =
      [.X, .X, .X, .W, .W, .W, .W, .X, .X, .X, .X, .W, .W, .W, .W] := by
  decide

/-- Left-regular distance between the developmental trees:
`\mathrm{D_{LR}}(T_{\mathrm{A}}, T_{\mathrm{S}}) = 8`. -/
theorem dLR_treeTA_treeTS : dLR unitWeight treeTA treeTS = 8 := by
  rw [dLR_def]
  rw [orderedDist_unitWeight_eq_natOrderedDist devLabel_dist_eq]
  have h : natOrderedDist (leftRegularize treeTA) (leftRegularize treeTS) = 8 := by decide
  rw [h]; norm_num

end DevelopmentalTrees

attribute [nolint defsWithUnderscore]
  devLabelRank
  discreteMetricSpace
  figEqui₁
  figEqui₂
  figEqui₃
  figEqui₄
  instDecidableEqDevLabel
  instDecidableEqLabel3
  instLinearOrderDevLabel
  instMetricSpaceDevLabel
  instReprDevLabel
  instReprDevLabel.repr
  instReprLabel3
  instReprLabel3.repr
  linearOrderOfRank
  natBmDP
  natBsmDP
  natOrderedDist
  optionLabel3AltLinearOrder
  optionLabel3AltRank
  optionLabel3LinearOrder
  optionLabel3MetricSpace
  optionLabel3Rank
  treeT1
  treeT10
  treeT11
  treeT12
  treeT13
  treeT14Star
  treeT15Star
  treeT16Star
  treeT2
  treeT3
  treeT4
  treeT5
  treeT6
  treeT7
  treeT8
  treeT9
  treeTA
  treeTALeft
  treeTARight
  treeTS
  treeTSLeft
  treeTSRight

end Papers.arxiv_2103_11553
