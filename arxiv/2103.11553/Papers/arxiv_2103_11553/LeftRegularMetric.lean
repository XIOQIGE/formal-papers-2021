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

public import Papers.arxiv_2103_11553.BestMatchMetric
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.List.Lex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Left-Regular Metric on Rooted Unordered Trees

This module formalizes Section 5 ("Left-Regular Metric on Unordered Trees") of Yue Wang,
*Two Metrics on Rooted Unordered Trees with Labels* (`arXiv:2103.11553`).

## Main declarations

- `Papers.arxiv_2103_11553.levelLabels`, `Papers.arxiv_2103_11553.labelString`:
  breadth-first (root-to-leaf, left-to-right) label string of a completed `m`-level tree,
  together with `length_labelString` and reconstruction injectivity `labelString_injective`.
- `Papers.arxiv_2103_11553.lexLtBool`, `Papers.arxiv_2103_11553.lexLtBool_eq_true_iff_lex`:
  computable lexicographic comparison on equal-length label lists induced by a total order
  `[LinearOrder β]` on `\bar{\mathcal{L}}`, bridged to Mathlib's canonical `List.Lex (· < ·)`.
- `Papers.arxiv_2103_11553.leftRegularize`, `Papers.arxiv_2103_11553.IsLeftRegular`:
  bottom-up left-regularization procedure (Algorithm 2) producing a unique canonical representative
  `\tilde{T}` in each unordered tree equivalence class (`isLeftRegular_leftRegularize`,
  `treeEquiv_leftRegularize`, `eq_of_treeEquiv_of_isLeftRegular`,
  `treeEquiv_iff_leftRegularize_eq`).
- `Papers.arxiv_2103_11553.dLR`, `Papers.arxiv_2103_11553.UnorderedCompleteTree.dLR`,
  `Papers.arxiv_2103_11553.UnorderedCompleteTree.leftRegularMetricSpace`,
  `Papers.arxiv_2103_11553.dLR_complete_eq_of_ge`,
  `Papers.arxiv_2103_11553.UnorderedTree.dLR`,
  `Papers.arxiv_2103_11553.UnorderedTree.leftRegularMetricSpace`: the left-regular metric
  `\mathrm{D_{LR}}(T_1, T_2) = \mathrm{D_{OT}}(\tilde{T}_1, \tilde{T}_2)` satisfying metric
  criteria (A1)–(A3), completion-depth invariance, and the depth-independent quotient space.
- `Papers.arxiv_2103_11553.bmDP_le_dLR`: proof that `\mathrm{D_{LR}}(T_1, T_2) \ge
  \mathrm{D_{BM}}(T_1, T_2)` for all unordered trees `T_1, T_2`.
- `Papers.arxiv_2103_11553.leftRegularizeSteps_le`,
  `Papers.arxiv_2103_11553.leftRegWorstCaseSteps`,
  `Papers.arxiv_2103_11553.leftRegTotalWorstCaseSteps_eq`,
  `Papers.arxiv_2103_11553.leftRegTotalWorstCaseSteps_isBigO`,
  `Papers.arxiv_2103_11553.leftRegSpace_isBigO`,
  `Papers.arxiv_2103_11553.expectedUniformLexSteps_lt`,
  `Papers.arxiv_2103_11553.dLR_expectedSteps_le`,
  `Papers.arxiv_2103_11553.leftRegExpectedTotalSteps_isBigO`,
  `Papers.arxiv_2103_11553.karyLeftRegWorstCaseSteps_isBigO`,
  `Papers.arxiv_2103_11553.karyLeftRegExpectedSteps_isBigO`: worst-case `\mathcal{O}(n \log n)`
  time, `\mathcal{O}(n)` space, and `\mathcal{O}(n)` expected-time bounds for binary and `k`-ary
  left-regularization.

## Source correspondence

- `Two_metrics_on_trees.tex`:
  - Section 5.1 (lines 453–478): `levelLabels`, `labelString`, `labelString_injective`,
    `lexLtBool`, `lexLtBool_eq_true_iff_lex`, `leftRegularize`, `IsLeftRegular`,
    `isLeftRegular_leftRegularize`, `treeEquiv_leftRegularize`,
    `eq_of_treeEquiv_of_isLeftRegular`, `treeEquiv_iff_leftRegularize_eq`.
  - Section 5.2, Algorithm 2 (lines 479–537): `dLR`, `dLR_comm`, `dLR_nonneg`,
    `dLR_eq_zero_iff`, `dLR_triangle`, `dLR_congr`,
    `UnorderedCompleteTree.leftRegularMetricSpace`, `dLR_complete_eq_of_ge`,
    `UnorderedTree.leftRegularMetricSpace`, `bmDP_le_dLR`, `leftRegularizeSteps_le`,
    `leftRegWorstCaseSteps_le`, `leftRegTotalWorstCaseSteps_eq`,
    `leftRegTotalWorstCaseSteps_isBigO`, `leftRegSpace_isBigO`, `expectedUniformLexSteps_lt`,
    `dLR_expectedSteps_le`, `leftRegExpectedTotalSteps_isBigO`,
    `karyLeftRegWorstCaseSteps_isBigO`, `karyLeftRegExpectedSteps_isBigO`.

## Formalization Notes

The paper states the `\mathcal{O}(n)` expected-time claim for `\mathrm{D_{LR}}` on randomly
generated trees informally without fixing a generative distribution on trees. We formalize both the
uniform random-string constant comparison bound (`expectedUniformLexSteps_lt`) and the
linearity-of-expectation `\mathcal{O}(n)` bound (`dLR_expectedSteps_le`,
`leftRegExpectedTotalSteps_isBigO`, `karyLeftRegExpectedSteps_isBigO`). See `README.md`.
-/

public section

namespace Papers.arxiv_2103_11553

universe u

/-! ### 1. Up-Down Left-Right Label Strings and Tree Reconstruction -/

section LabelString

variable {β : Type u}

/-- Labels at level `k` (`0 ≤ k ≤ m`) listed from left to right. -/
@[expose] def levelLabels : (k : ℕ) → ∀ {m : ℕ}, CompleteBinaryTree β m → List β
  | 0, 0, .leaf x => [x]
  | 0, _ + 1, .node x _ _ => [x]
  | _ + 1, 0, .leaf _ => []
  | k + 1, _ + 1, .node _ l r => levelLabels k l ++ levelLabels k r

@[simp, grind =]
theorem levelLabels_zero_leaf (x : β) :
    levelLabels 0 (CompleteBinaryTree.leaf x) = [x] := rfl

@[simp, grind =]
theorem levelLabels_zero_node {m : ℕ} (x : β) (l r : CompleteBinaryTree β m) :
    levelLabels 0 (CompleteBinaryTree.node x l r) = [x] := rfl

@[simp, grind =]
theorem levelLabels_succ_node {k m : ℕ} (x : β) (l r : CompleteBinaryTree β m) :
    levelLabels (k + 1) (CompleteBinaryTree.node x l r) =
      levelLabels k l ++ levelLabels k r := rfl

theorem length_levelLabels :
    ∀ {k m : ℕ} (_hk : k ≤ m) (t : CompleteBinaryTree β m),
      (levelLabels k t).length = 2 ^ k
  | 0, 0, _, .leaf _ => rfl
  | 0, _ + 1, _, .node _ _ _ => rfl
  | k + 1, m + 1, hk, .node _ l r => by
    have hk' : k ≤ m := Nat.succ_le_succ_iff.mp hk
    simp only [levelLabels_succ_node, List.length_append,
      length_levelLabels hk' l, length_levelLabels hk' r]
    ring

theorem levelLabels_injective :
    ∀ {m : ℕ} {t₁ t₂ : CompleteBinaryTree β m},
      (∀ k ≤ m, levelLabels k t₁ = levelLabels k t₂) → t₁ = t₂
  | 0, .leaf x, .leaf y, h => by
    have h0 := h 0 le_rfl
    simp only [levelLabels_zero_leaf, List.cons.injEq, and_true] at h0
    rw [h0]
  | m + 1, .node x l₁ r₁, .node y l₂ r₂, h => by
    have h0 := h 0 (Nat.zero_le _)
    simp only [levelLabels_zero_node, List.cons.injEq, and_true] at h0
    have hsub : ∀ k ≤ m, levelLabels k l₁ = levelLabels k l₂ ∧
        levelLabels k r₁ = levelLabels k r₂ := by
      intro k hk
      have hk1 := h (k + 1) (Nat.succ_le_succ hk)
      simp only [levelLabels_succ_node] at hk1
      have hlen : (levelLabels k l₁).length = (levelLabels k l₂).length := by
        rw [length_levelLabels hk l₁, length_levelLabels hk l₂]
      exact (List.append_inj hk1 hlen)
    rw [h0, levelLabels_injective (fun k hk ↦ (hsub k hk).1),
      levelLabels_injective (fun k hk ↦ (hsub k hk).2)]

/-- Breadth-first (root-to-leaf, left-to-right) label string of a completed `m`-level tree. -/
@[expose] def labelString {m : ℕ} (t : CompleteBinaryTree β m) : List β :=
  (List.range (m + 1)).flatMap fun k ↦ levelLabels k t

theorem length_labelString {m : ℕ} (t : CompleteBinaryTree β m) :
    (labelString t).length = 2 ^ (m + 1) - 1 := by
  unfold labelString
  have hprefix : ∀ k ≤ m,
      ((List.range (k + 1)).flatMap fun j ↦ levelLabels j t).length = 2 ^ (k + 1) - 1 := by
    intro k hk
    induction k with
    | zero =>
      simp [List.range_succ, length_levelLabels (Nat.zero_le m) t]
    | succ k ih =>
      rw [List.range_succ (n := k + 1), List.flatMap_append, List.length_append,
        ih (Nat.le_of_succ_le hk)]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [length_levelLabels hk t]
      have hp1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      have hp2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
      omega
  exact hprefix m le_rfl

private theorem flatMap_range_eq_imp {f g : ℕ → List β} :
    ∀ (m : ℕ), (∀ k ≤ m, (f k).length = (g k).length) →
      (List.range (m + 1)).flatMap f = (List.range (m + 1)).flatMap g →
      ∀ k ≤ m, f k = g k
  | 0, _, heq, k, hk => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    simpa [List.range_succ] using heq
  | m + 1, hlen, heq, k, hk => by
    rw [List.range_succ (n := m + 1), List.flatMap_append, List.flatMap_append] at heq
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at heq
    have hlen_top : (f (m + 1)).length = (g (m + 1)).length := hlen (m + 1) le_rfl
    have hlen_prefix :
        ((List.range (m + 1)).flatMap f).length = ((List.range (m + 1)).flatMap g).length := by
      have htot := congrArg List.length heq
      simp only [List.length_append, hlen_top] at htot
      omega
    obtain ⟨hpref, hlast⟩ := List.append_inj heq hlen_prefix
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · exact flatMap_range_eq_imp m (fun j hj ↦ hlen j (Nat.le_succ_of_le hj)) hpref k
        (Nat.lt_succ_iff.mp hlt)
    · exact hlast

/-- Reconstruction theorem: a completed `m`-level tree is uniquely determined by its label
string. -/
theorem labelString_injective {m : ℕ} {t₁ t₂ : CompleteBinaryTree β m}
    (h : labelString t₁ = labelString t₂) : t₁ = t₂ := by
  apply levelLabels_injective
  refine flatMap_range_eq_imp m ?_ h
  intro k hk
  rw [length_levelLabels hk t₁, length_levelLabels hk t₂]

end LabelString

/-! ### 2. Lexicographic Order and Bottom-Up Left-Regularization (Algorithm 2) -/

section LeftRegularization

variable {β : Type u} [LinearOrder β]

/-- Computable strict lexicographic comparison `s₁ <ₗₑₓ s₂` on label strings. -/
@[expose] def lexLtBool : List β → List β → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a < b then true else if b < a then false else lexLtBool as bs

@[simp]
theorem lexLtBool_self : ∀ (s : List β), lexLtBool s s = false
  | [] => rfl
  | a :: as => by
    simp only [lexLtBool, lt_irrefl, ↓reduceIte]
    exact lexLtBool_self as

theorem lexLtBool_asymm : ∀ {s₁ s₂ : List β}, lexLtBool s₁ s₂ = true → lexLtBool s₂ s₁ = false
  | [], _ => by simp [lexLtBool]
  | _ :: _, [] => by simp [lexLtBool]
  | a :: as, b :: bs => by
    by_cases hab : a < b
    · intro _
      simp [lexLtBool, hab, not_lt_of_gt hab]
    · by_cases hba : b < a
      · simp [lexLtBool, hab, hba]
      · simp only [lexLtBool, hab, hba, ↓reduceIte]
        exact lexLtBool_asymm

theorem lexLtBool_trichotomy :
    ∀ {s₁ s₂ : List β}, s₁.length = s₂.length →
      lexLtBool s₁ s₂ = false → lexLtBool s₂ s₁ = false → s₁ = s₂
  | [], [], _, _, _ => rfl
  | a :: as, b :: bs, hlen, h1, h2 => by
    simp only [lexLtBool] at h1 h2
    split_ifs at h1 h2 with hab hba
    have heq : a = b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rw [heq, lexLtBool_trichotomy hlen h1 h2]

/-- On equal-length label strings, `lexLtBool` agrees with Mathlib's canonical lexicographic
order `List.Lex (· < ·)`. -/
theorem lexLtBool_eq_true_iff_lex :
    ∀ {s₁ s₂ : List β}, s₁.length = s₂.length →
      (lexLtBool s₁ s₂ = true ↔ List.Lex (· < ·) s₁ s₂)
  | [], [], _ => by simp [lexLtBool]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [lexLtBool]
    split_ifs with hab hba
    · exact ⟨fun _ ↦ List.Lex.rel hab, fun _ ↦ rfl⟩
    · constructor
      · intro h; cases h
      · intro h
        cases h with
        | rel hlt => exact absurd hlt hab
        | cons _ => exact absurd hba (lt_irrefl a)
    · have heq : a = b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      subst heq
      rw [lexLtBool_eq_true_iff_lex hlen]
      constructor
      · exact List.Lex.cons
      · intro h
        cases h with
        | rel hlt => exact absurd hlt (lt_irrefl a)
        | cons htail => exact htail

/-- Bottom-up left-regularization `\tilde{T}` (Algorithm 2): recursively left-regularizes both
subtrees and switches them whenever the right subtree's label string is strictly smaller
lexicographically than the left subtree's label string. -/
@[expose] def leftRegularize : ∀ {m : ℕ}, CompleteBinaryTree β m → CompleteBinaryTree β m
  | 0, .leaf x => .leaf x
  | _ + 1, .node x l r =>
      let l' := leftRegularize l
      let r' := leftRegularize r
      if lexLtBool (labelString r') (labelString l') then
        .node x r' l'
      else
        .node x l' r'

/-- Predicate characterizing fully left-regularized trees: at every internal vertex, the left
subtree's label string is lexicographically no larger than the right subtree's label string. -/
@[expose] def IsLeftRegular : ∀ {m : ℕ}, CompleteBinaryTree β m → Prop
  | 0, .leaf _ => True
  | _ + 1, .node _ l r =>
      IsLeftRegular l ∧ IsLeftRegular r ∧ lexLtBool (labelString r) (labelString l) = false

@[simp]
theorem isLeftRegular_leaf (x : β) : IsLeftRegular (CompleteBinaryTree.leaf x) := trivial

@[simp, grind =]
theorem isLeftRegular_node {m : ℕ} (x : β) (l r : CompleteBinaryTree β m) :
    IsLeftRegular (CompleteBinaryTree.node x l r) ↔
      IsLeftRegular l ∧ IsLeftRegular r ∧ lexLtBool (labelString r) (labelString l) = false :=
  Iff.rfl

/-- Every tree produced by `leftRegularize` is fully left-regularized. -/
theorem isLeftRegular_leftRegularize :
    ∀ {m : ℕ} (t : CompleteBinaryTree β m), IsLeftRegular (leftRegularize t)
  | 0, .leaf _ => trivial
  | _ + 1, .node x l r => by
    simp only [leftRegularize]
    split_ifs with hlt
    · exact ⟨isLeftRegular_leftRegularize r, isLeftRegular_leftRegularize l,
        lexLtBool_asymm hlt⟩
    · simp only [Bool.not_eq_true] at hlt
      exact ⟨isLeftRegular_leftRegularize l, isLeftRegular_leftRegularize r, hlt⟩

/-- Left-regularizing `t` produces an unordered-equivalent tree `\tilde{T} \sim T`. -/
theorem treeEquiv_leftRegularize :
    ∀ {m : ℕ} (t : CompleteBinaryTree β m), TreeEquiv (leftRegularize t) t
  | 0, .leaf _ => rfl
  | _ + 1, .node x l r => by
    simp only [leftRegularize]
    split_ifs with hlt
    · exact ⟨rfl, Or.inr ⟨treeEquiv_leftRegularize r, treeEquiv_leftRegularize l⟩⟩
    · exact ⟨rfl, Or.inl ⟨treeEquiv_leftRegularize l, treeEquiv_leftRegularize r⟩⟩

/-- Uniqueness of the left-regular representative in each equivalence class: any two equivalent
left-regular trees are identical. -/
theorem eq_of_treeEquiv_of_isLeftRegular :
    ∀ {m : ℕ} {t₁ t₂ : CompleteBinaryTree β m},
      TreeEquiv t₁ t₂ → IsLeftRegular t₁ → IsLeftRegular t₂ → t₁ = t₂
  | 0, .leaf x, .leaf y, h, _, _ => by
    simp only [treeEquiv_leaf] at h
    rw [h]
  | _ + 1, .node x l₁ r₁, .node y l₂ r₂, heq, hreg₁, hreg₂ => by
    simp only [treeEquiv_node] at heq
    rcases heq with ⟨rfl, ⟨hl, hr⟩ | ⟨hlr, hrl⟩⟩
    · rw [eq_of_treeEquiv_of_isLeftRegular hl hreg₁.1 hreg₂.1,
        eq_of_treeEquiv_of_isLeftRegular hr hreg₁.2.1 hreg₂.2.1]
    · have hl_eq_r₂ : l₁ = r₂ := eq_of_treeEquiv_of_isLeftRegular hlr hreg₁.1 hreg₂.2.1
      have hr_eq_l₂ : r₁ = l₂ := eq_of_treeEquiv_of_isLeftRegular hrl hreg₁.2.1 hreg₂.1
      subst hl_eq_r₂; subst hr_eq_l₂
      have hlen : (labelString l₁).length = (labelString r₁).length := by
        rw [length_labelString l₁, length_labelString r₁]
      have hlr_eq : labelString l₁ = labelString r₁ :=
        lexLtBool_trichotomy hlen hreg₂.2.2 hreg₁.2.2
      have hlr_tree : l₁ = r₁ := labelString_injective hlr_eq
      rw [hlr_tree]

/-- Equivalent trees have identical left-regularizations. -/
theorem leftRegularize_eq_of_treeEquiv {m : ℕ} {t₁ t₂ : CompleteBinaryTree β m}
    (h : TreeEquiv t₁ t₂) :
    leftRegularize t₁ = leftRegularize t₂ := by
  apply eq_of_treeEquiv_of_isLeftRegular
  · exact treeEquiv_trans (treeEquiv_leftRegularize t₁)
      (treeEquiv_trans h (treeEquiv_symm (treeEquiv_leftRegularize t₂)))
  · exact isLeftRegular_leftRegularize t₁
  · exact isLeftRegular_leftRegularize t₂

/-- Two completed trees are unordered-equivalent if and only if their left-regularizations are
equal. -/
theorem treeEquiv_iff_leftRegularize_eq {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) :
    TreeEquiv t₁ t₂ ↔ leftRegularize t₁ = leftRegularize t₂ := by
  constructor
  · exact leftRegularize_eq_of_treeEquiv
  · intro heq
    have h₁ := treeEquiv_symm (treeEquiv_leftRegularize t₁)
    have h₂ := treeEquiv_leftRegularize t₂
    rw [heq] at h₁
    exact treeEquiv_trans h₁ h₂

end LeftRegularization

/-! ### 3. Left-Regular Metric D_LR and Comparison with D_BM -/

section LeftRegularMetric

variable {β : Type u} [LinearOrder β]

/-- Left-regular distance `\mathrm{D_{LR}}(T_1, T_2) = \mathrm{D_{OT}}(\tilde{T}_1, \tilde{T}_2)`
between completed `m`-level trees. -/
@[expose] def dLR [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) : ℝ :=
  orderedDist w (leftRegularize t₁) (leftRegularize t₂)

theorem dLR_def [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) :
    dLR w t₁ t₂ = orderedDist w (leftRegularize t₁) (leftRegularize t₂) := rfl

theorem dLR_self [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} (t : CompleteBinaryTree β m) :
    dLR w t t = 0 :=
  orderedDist_self w _

/-- Criterion (A1) for `\mathrm{D_{LR}}`: symmetry. -/
theorem dLR_comm [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) :
    dLR w t₁ t₂ = dLR w t₂ t₁ :=
  orderedDist_comm w _ _

/-- Criterion (A2a) for `\mathrm{D_{LR}}`: non-negativity. -/
theorem dLR_nonneg [PseudoMetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₂ : CompleteBinaryTree β m) :
    0 ≤ dLR w t₁ t₂ :=
  orderedDist_nonneg hw _ _

/-- Invariance of `\mathrm{D_{LR}}` under unordered tree equivalence `T_1 \sim T_1'` and
`T_2 \sim T_2'`. -/
theorem dLR_congr [Dist β] (w : ℕ → ℝ) {m : ℕ} {t₁ t₁' t₂ t₂' : CompleteBinaryTree β m}
    (h₁ : TreeEquiv t₁ t₁') (h₂ : TreeEquiv t₂ t₂') :
    dLR w t₁ t₂ = dLR w t₁' t₂' := by
  unfold dLR
  rw [leftRegularize_eq_of_treeEquiv h₁, leftRegularize_eq_of_treeEquiv h₂]

/-- Criterion (A2b) for `\mathrm{D_{LR}}`: `\mathrm{D_{LR}}(T_1, T_2) = 0 \iff T_1 \sim T_2`. -/
theorem dLR_eq_zero_iff [MetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₂ : CompleteBinaryTree β m) :
    dLR w t₁ t₂ = 0 ↔ TreeEquiv t₁ t₂ := by
  unfold dLR
  rw [orderedDist_eq_zero_iff hw, ← treeEquiv_iff_leftRegularize_eq]

/-- Criterion (A3) for `\mathrm{D_{LR}}`: triangle inequality. -/
theorem dLR_triangle [PseudoMetricSpace β] {m : ℕ} {w : ℕ → ℝ} (hw : IsPosWeight w)
    (t₁ t₂ t₃ : CompleteBinaryTree β m) :
    dLR w t₁ t₃ ≤ dLR w t₁ t₂ + dLR w t₂ t₃ :=
  orderedDist_triangle hw _ _ _

/-- The left-regular distance `\mathrm{D_{LR}}(T_1, T_2)` is always an upper bound on the
best-match distance `\mathrm{D_{BM}}(T_1, T_2)` for any two completed trees `T_1, T_2`. -/
theorem bmDP_le_dLR [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) :
    bmDP w t₁ t₂ ≤ dLR w t₁ t₂ :=
  bmDP_le_orderedDist_of_treeEquiv w
    (treeEquiv_symm (treeEquiv_leftRegularize t₁))
    (treeEquiv_symm (treeEquiv_leftRegularize t₂))

namespace UnorderedCompleteTree

/-- Left-regular metric `\mathrm{D_{LR}}` descended to the quotient space `\mathcal{T}` of
unordered trees. -/
@[expose] def dLR [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} :
    UnorderedCompleteTree β m → UnorderedCompleteTree β m → ℝ :=
  Quotient.lift₂ (Papers.arxiv_2103_11553.dLR w)
    (fun _ _ _ _ h₁ h₂ ↦ dLR_congr w h₁ h₂)

@[simp, grind =]
theorem dLR_mk [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) :
    dLR w (Quotient.mk (treeEquivSetoid β m) t₁) (Quotient.mk (treeEquivSetoid β m) t₂) =
      Papers.arxiv_2103_11553.dLR w t₁ t₂ := rfl

/-- Left-regular distance with positive weights defines a `MetricSpace` on the space `\mathcal{T}`
of rooted unordered trees. -/
@[instance_reducible]
def leftRegularMetricSpace [MetricSpace β] {w : ℕ → ℝ} (hw : IsPosWeight w) (m : ℕ) :
    MetricSpace (UnorderedCompleteTree β m) where
  dist := dLR w
  dist_self := Quotient.ind fun t ↦ dLR_self w t
  dist_comm := Quotient.ind₂ fun t₁ t₂ ↦ dLR_comm w t₁ t₂
  dist_triangle := by
    intro q₁ q₂ q₃
    refine Quotient.inductionOn₃ q₁ q₂ q₃ fun t₁ t₂ t₃ ↦ ?_
    exact dLR_triangle hw t₁ t₂ t₃
  eq_of_dist_eq_zero := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ h ↦ ?_
    exact Quotient.sound ((dLR_eq_zero_iff hw t₁ t₂).mp h)

end UnorderedCompleteTree

end LeftRegularMetric

/-! #### Completion-Depth Invariance and Depth-Independent Quotient for D_LR -/

section CompletionInvariance

theorem levelLabels_padComplete {α : Type u} :
    ∀ {k m : ℕ}, k ≤ m → ∀ (t : CompleteBinaryTree (Option α) m),
      levelLabels k (padComplete t) = levelLabels k t
  | 0, 0, _, .leaf x => rfl
  | 0, _ + 1, _, .node x _ _ => rfl
  | k + 1, _ + 1, hk, .node _ l r => by
    have hk' : k ≤ _ := Nat.le_of_succ_le_succ hk
    simp only [padComplete_node, levelLabels_succ_node]
    rw [levelLabels_padComplete hk' l, levelLabels_padComplete hk' r]

theorem levelLabels_succ_padComplete {α : Type u} :
    ∀ {m : ℕ} (t : CompleteBinaryTree (Option α) m),
      levelLabels (m + 1) (padComplete t) = List.replicate (2 ^ (m + 1)) none
  | 0, .leaf x => by simp [padComplete]
  | m + 1, .node _ l r => by
    simp only [padComplete_node, levelLabels_succ_node]
    rw [levelLabels_succ_padComplete l, levelLabels_succ_padComplete r,
      ← List.replicate_add]
    congr 1
    ring

theorem labelString_padComplete {α : Type u} {m : ℕ} (t : CompleteBinaryTree (Option α) m) :
    labelString (padComplete t) = labelString t ++ List.replicate (2 ^ (m + 1)) none := by
  unfold labelString
  rw [List.range_succ (n := m + 1), List.flatMap_append]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    levelLabels_succ_padComplete]
  congr 1
  refine List.flatMap_congr fun k hk ↦ ?_
  exact levelLabels_padComplete (Nat.lt_succ_iff.mp (List.mem_range.mp hk)) t

theorem lexLtBool_append_right {β : Type u} [LinearOrder β] :
    ∀ {s₁ s₂ : List β} (r : List β), s₁.length = s₂.length →
      lexLtBool (s₁ ++ r) (s₂ ++ r) = lexLtBool s₁ s₂
  | [], [], r, _ => by simp [lexLtBool]
  | a :: as, b :: bs, r, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [List.cons_append, lexLtBool]
    split_ifs with hab hba
    · rfl
    · rfl
    · exact lexLtBool_append_right r hlen

theorem leftRegularize_padComplete {α : Type u} [LinearOrder (Option α)] :
    ∀ {m : ℕ} (t : CompleteBinaryTree (Option α) m),
      leftRegularize (padComplete t) = padComplete (leftRegularize t)
  | 0, .leaf x => by
    simp [padComplete, leftRegularize, labelString, levelLabels]
  | m + 1, .node x l r => by
    simp only [padComplete_node, leftRegularize]
    rw [leftRegularize_padComplete l, leftRegularize_padComplete r,
      labelString_padComplete (leftRegularize r), labelString_padComplete (leftRegularize l),
      lexLtBool_append_right _ (by rw [length_labelString, length_labelString])]
    split_ifs <;> rfl

/-- Completing two trees of edge depth `≤ m` to level `m + 1` instead of level `m` leaves
`\mathrm{D_{LR}}` unchanged. -/
theorem dLR_complete_succ {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    (w : ℕ → ℝ) {m : ℕ} {t₁ t₂ : BinaryTree α}
    (h₁ : edgeDepth t₁ ≤ m) (h₂ : edgeDepth t₂ ≤ m) :
    dLR w (completeTree t₁ (m + 1)) (completeTree t₂ (m + 1)) =
      dLR w (completeTree t₁ m) (completeTree t₂ m) := by
  simp only [dLR, completeTree_succ_eq_padComplete h₁, completeTree_succ_eq_padComplete h₂,
    leftRegularize_padComplete, orderedDist_padComplete]

/-- Independence of `\mathrm{D_{LR}}(T_1, T_2)` from the completion depth
`m ≥ max (edgeDepth T_1) (edgeDepth T_2)`. -/
theorem dLR_complete_eq_of_ge {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    (w : ℕ → ℝ) {t₁ t₂ : BinaryTree α} {m₁ m₂ : ℕ}
    (hm₁ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m₁)
    (hm₂ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m₂) :
    dLR w (completeTree t₁ m₁) (completeTree t₂ m₁) =
      dLR w (completeTree t₁ m₂) (completeTree t₂ m₂) := by
  have aux : ∀ {m k : ℕ}, edgeDepth t₁ ≤ m → edgeDepth t₂ ≤ m →
      dLR w (completeTree t₁ (m + k)) (completeTree t₂ (m + k)) =
        dLR w (completeTree t₁ m) (completeTree t₂ m) := by
    intro m k h₁ h₂
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc,
        dLR_complete_succ w (le_trans h₁ (Nat.le_add_right m k))
          (le_trans h₂ (Nat.le_add_right m k))]
      exact ih
  let m₀ := max (edgeDepth t₁) (edgeDepth t₂)
  have h₁ : edgeDepth t₁ ≤ m₀ := Nat.le_max_left _ _
  have h₂ : edgeDepth t₂ ≤ m₀ := Nat.le_max_right _ _
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_add_of_le hm₁
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_add_of_le hm₂
  rw [aux h₁ h₂, aux h₁ h₂]

/-- Depth-independent left-regular distance `\mathrm{D_{LR}}(T_1, T_2)` between uncompleted
binary trees, evaluated at canonical completion depth `max (edgeDepth T_1) (edgeDepth T_2)`. -/
def dLRUnordered {α : Type u} [LinearOrder (Option α)] [Dist (Option α)]
    (w : ℕ → ℝ) (t₁ t₂ : BinaryTree α) : ℝ :=
  dLR w (completeTree t₁ (max (edgeDepth t₁) (edgeDepth t₂)))
    (completeTree t₂ (max (edgeDepth t₁) (edgeDepth t₂)))

theorem dLRUnordered_eq_dLR {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    (w : ℕ → ℝ) {t₁ t₂ : BinaryTree α} {m : ℕ} (hm : max (edgeDepth t₁) (edgeDepth t₂) ≤ m) :
    dLRUnordered w t₁ t₂ = dLR w (completeTree t₁ m) (completeTree t₂ m) :=
  dLR_complete_eq_of_ge w le_rfl hm

theorem dLRUnordered_comm {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    (w : ℕ → ℝ) (t₁ t₂ : BinaryTree α) : dLRUnordered w t₁ t₂ = dLRUnordered w t₂ t₁ := by
  unfold dLRUnordered
  rw [max_comm (edgeDepth t₁) (edgeDepth t₂)]
  exact dLR_comm w _ _

theorem dLRUnordered_congr {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    (w : ℕ → ℝ) {t₁ t₁' t₂ t₂' : BinaryTree α}
    (h₁ : OrderedTreeEquiv t₁ t₁') (h₂ : OrderedTreeEquiv t₂ t₂') :
    dLRUnordered w t₁ t₂ = dLRUnordered w t₁' t₂' := by
  let m := max (max (edgeDepth t₁) (edgeDepth t₂)) (max (edgeDepth t₁') (edgeDepth t₂'))
  have hm₁ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m := le_max_left _ _
  have hm₂ : max (edgeDepth t₁') (edgeDepth t₂') ≤ m := le_max_right _ _
  rw [dLRUnordered_eq_dLR w hm₁, dLRUnordered_eq_dLR w hm₂]
  have he₁ : TreeEquiv (completeTree t₁ m) (completeTree t₁' m) :=
    (orderedTreeEquiv_iff_treeEquiv_complete
      (le_trans (le_max_left _ _) hm₁) (le_trans (le_max_left _ _) hm₂)).mp h₁
  have he₂ : TreeEquiv (completeTree t₂ m) (completeTree t₂' m) :=
    (orderedTreeEquiv_iff_treeEquiv_complete
      (le_trans (le_max_right _ _) hm₁) (le_trans (le_max_right _ _) hm₂)).mp h₂
  exact dLR_congr w he₁ he₂

theorem dLRUnordered_triangle {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    {w : ℕ → ℝ} (hw : IsPosWeight w) (t₁ t₂ t₃ : BinaryTree α) :
    dLRUnordered w t₁ t₃ ≤ dLRUnordered w t₁ t₂ + dLRUnordered w t₂ t₃ := by
  let m := max (edgeDepth t₁) (max (edgeDepth t₂) (edgeDepth t₃))
  have hm₁₂ : max (edgeDepth t₁) (edgeDepth t₂) ≤ m :=
    max_le (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hm₂₃ : max (edgeDepth t₂) (edgeDepth t₃) ≤ m :=
    max_le (le_trans (le_max_left _ _) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm₁₃ : max (edgeDepth t₁) (edgeDepth t₃) ≤ m :=
    max_le (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  rw [dLRUnordered_eq_dLR w hm₁₃, dLRUnordered_eq_dLR w hm₁₂, dLRUnordered_eq_dLR w hm₂₃]
  exact dLR_triangle hw _ _ _

theorem dLRUnordered_eq_zero_iff {α : Type u} [LinearOrder (Option α)] [MetricSpace (Option α)]
    {w : ℕ → ℝ} (hw : IsPosWeight w) (t₁ t₂ : BinaryTree α) :
    dLRUnordered w t₁ t₂ = 0 ↔ OrderedTreeEquiv t₁ t₂ := by
  rw [dLRUnordered, dLR_eq_zero_iff hw]
  exact (orderedTreeEquiv_iff_treeEquiv_complete (le_max_left _ _) (le_max_right _ _)).symm

end CompletionInvariance

namespace UnorderedTree

/-- Left-regular metric `\mathrm{D_{LR}}` on the depth-independent quotient space `\mathcal{T}` of
all rooted unordered binary trees. -/
@[expose] def dLR {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)] (w : ℕ → ℝ) :
    UnorderedTree α → UnorderedTree α → ℝ :=
  Quotient.lift₂ (dLRUnordered w) (fun _ _ _ _ h₁ h₂ ↦ dLRUnordered_congr w h₁ h₂)

@[simp, grind =]
theorem dLR_mk {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    (w : ℕ → ℝ) (t₁ t₂ : BinaryTree α) :
    dLR w (Quotient.mk (orderedTreeEquivSetoid α) t₁)
        (Quotient.mk (orderedTreeEquivSetoid α) t₂) =
      dLRUnordered w t₁ t₂ := rfl

/-- Left-regular distance with positive weights defines a `MetricSpace` on the depth-independent
space `\mathcal{T}` of rooted unordered trees. -/
@[instance_reducible]
def leftRegularMetricSpace {α : Type u} [LinearOrder (Option α)] [MetricSpace (Option α)]
    {w : ℕ → ℝ} (hw : IsPosWeight w) :
    MetricSpace (UnorderedTree α) where
  dist := dLR w
  dist_self := Quotient.ind fun t ↦ (dLRUnordered_eq_zero_iff hw t t).mpr (orderedTreeEquiv_refl t)
  dist_comm := Quotient.ind₂ fun t₁ t₂ ↦ dLRUnordered_comm w t₁ t₂
  dist_triangle := by
    intro q₁ q₂ q₃
    refine Quotient.inductionOn₃ q₁ q₂ q₃ fun t₁ t₂ t₃ ↦ ?_
    exact dLRUnordered_triangle hw t₁ t₂ t₃
  eq_of_dist_eq_zero := by
    intro q₁ q₂
    refine Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ h ↦ ?_
    exact Quotient.sound ((dLRUnordered_eq_zero_iff hw t₁ t₂).mp h)

/-- On the depth-independent space `\mathcal{T}`, `\mathrm{D_{BM}}(T_1, T_2) \le
\mathrm{D_{LR}}(T_1, T_2)`. -/
theorem dBM_le_dLR {α : Type u} [LinearOrder (Option α)] [PseudoMetricSpace (Option α)]
    (w : ℕ → ℝ) (q₁ q₂ : UnorderedTree α) : dBM w q₁ q₂ ≤ dLR w q₁ q₂ :=
  Quotient.inductionOn₂ q₁ q₂ fun t₁ t₂ ↦ by
    rw [dBM_mk, dLR_mk, dBMUnordered_eq_bmDP w le_rfl, dLRUnordered_eq_dLR w le_rfl]
    exact bmDP_le_dLR w _ _

end UnorderedTree

/-! ### 4. Worst-Case, Space, and Expected-Time Complexity for D_LR (Section 5.2) -/

section LeftRegularComplexity

/-- Number of label comparisons made by `lexLtBool` until the first differing label (or end of
string). -/
@[expose] def lexComparisonSteps {β : Type u} [DecidableEq β] : List β → List β → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | a :: as, b :: bs => 1 + if a = b then lexComparisonSteps as bs else 0

theorem lexComparisonSteps_le {β : Type u} [DecidableEq β] :
    ∀ (s₁ s₂ : List β), lexComparisonSteps s₁ s₂ ≤ min s₁.length s₂.length
  | [], _ => by simp [lexComparisonSteps]
  | _ :: _, [] => by simp [lexComparisonSteps]
  | a :: as, b :: bs => by
    simp only [lexComparisonSteps, List.length_cons]
    have h := lexComparisonSteps_le as bs
    split_ifs <;> omega

/-- Total number of label comparisons executed by `leftRegularize t` across all internal vertices
of `t`. -/
@[expose] def leftRegularizeSteps {β : Type u} [LinearOrder β] :
    ∀ {m : ℕ}, CompleteBinaryTree β m → ℕ
  | 0, .leaf _ => 0
  | _ + 1, .node _ l r =>
      leftRegularizeSteps l + leftRegularizeSteps r +
        lexComparisonSteps (labelString (leftRegularize r)) (labelString (leftRegularize l))

/-- List of per-vertex label comparison counts performed during `leftRegularize t`, one entry per
internal vertex of `t`. -/
@[expose] def leftRegularizeNodeCosts {β : Type u} [LinearOrder β] :
    ∀ {m : ℕ}, CompleteBinaryTree β m → List ℕ
  | 0, .leaf _ => []
  | _ + 1, .node _ l r =>
      lexComparisonSteps (labelString (leftRegularize r)) (labelString (leftRegularize l)) ::
        (leftRegularizeNodeCosts l ++ leftRegularizeNodeCosts r)

theorem length_leftRegularizeNodeCosts {β : Type u} [LinearOrder β] :
    ∀ {m : ℕ} (t : CompleteBinaryTree β m),
      (leftRegularizeNodeCosts t).length = 2 ^ m - 1
  | 0, .leaf _ => rfl
  | m + 1, .node _ l r => by
    simp only [leftRegularizeNodeCosts, List.length_cons, List.length_append,
      length_leftRegularizeNodeCosts l, length_leftRegularizeNodeCosts r]
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

theorem sum_leftRegularizeNodeCosts {β : Type u} [LinearOrder β] :
    ∀ {m : ℕ} (t : CompleteBinaryTree β m),
      (leftRegularizeNodeCosts t).sum = leftRegularizeSteps t
  | 0, .leaf _ => rfl
  | _ + 1, .node _ l r => by
    simp only [leftRegularizeNodeCosts, List.sum_cons, List.sum_append, leftRegularizeSteps,
      sum_leftRegularizeNodeCosts l, sum_leftRegularizeNodeCosts r]
    omega

/-- Worst-case number of label comparisons across levels `0, ..., m - 1` during left-regularization
of an `m`-level binary tree: each of the `2^l` vertices at level `l` compares two subtree label
strings of length `2^(m - l) - 1`, totaling `\sum_{l=0}^{m-1} 2^l (2^{m - l} - 1)`. -/
@[expose] def leftRegWorstCaseSteps (m : ℕ) : ℕ :=
  ∑ l ∈ Finset.range m, 2 ^ l * (2 ^ (m - l) - 1)

theorem leftRegWorstCaseSteps_succ (m : ℕ) :
    leftRegWorstCaseSteps (m + 1) = 2 * leftRegWorstCaseSteps m + (2 ^ (m + 1) - 1) := by
  unfold leftRegWorstCaseSteps
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.one_mul, Nat.sub_zero]
  have hsum : ∑ l ∈ Finset.range m, 2 ^ (l + 1) * (2 ^ (m + 1 - (l + 1)) - 1) =
      2 * ∑ l ∈ Finset.range m, 2 ^ l * (2 ^ (m - l) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Nat.add_sub_add_right, pow_succ']
    ring
  rw [hsum, add_comm]

/-- Every completed `m`-level binary tree incurs at most `leftRegWorstCaseSteps m` comparisons in
`leftRegularize`. -/
theorem leftRegularizeSteps_le {β : Type u} [LinearOrder β] :
    ∀ {m : ℕ} (t : CompleteBinaryTree β m),
      leftRegularizeSteps t ≤ leftRegWorstCaseSteps m
  | 0, .leaf _ => by simp [leftRegularizeSteps, leftRegWorstCaseSteps]
  | m + 1, .node _ l r => by
    have hl := leftRegularizeSteps_le l
    have hr := leftRegularizeSteps_le r
    have hlex : lexComparisonSteps (labelString (leftRegularize r))
        (labelString (leftRegularize l)) ≤ 2 ^ (m + 1) - 1 := by
      have h := lexComparisonSteps_le (labelString (leftRegularize r))
        (labelString (leftRegularize l))
      rw [length_labelString, length_labelString, min_self] at h
      exact h
    rw [leftRegularizeSteps, leftRegWorstCaseSteps_succ]
    omega

/-- At each level `l < m`, the left-regularization comparisons across all `2^l` vertices require
at most `2^m` steps. -/
theorem leftRegLevelSteps_le {m l : ℕ} (hl : l < m) :
    2 ^ l * (2 ^ (m - l) - 1) ≤ 2 ^ m := by
  calc 2 ^ l * (2 ^ (m - l) - 1)
      ≤ 2 ^ l * 2 ^ (m - l) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 ^ (l + (m - l)) := (pow_add 2 l (m - l)).symm
    _ = 2 ^ m := by rw [Nat.add_sub_of_le (le_of_lt hl)]

/-- Total worst-case steps `(m + 1) * 2^m` combining left-regularization and `\mathrm{D_{OT}}`. -/
@[expose] def leftRegTotalWorstCaseSteps (m : ℕ) : ℕ :=
  leftRegWorstCaseSteps m + completeTreeSize m

/-- Exact closed form: left-regularization comparisons plus the `2^(m+1) - 1` comparisons of
`\mathrm{D_{OT}}` equal `(m + 1) * 2^m`. -/
theorem leftRegTotalWorstCaseSteps_eq (m : ℕ) :
    leftRegWorstCaseSteps m + (2 ^ (m + 1) - 1) = (m + 1) * 2 ^ m := by
  have hgeom : ∑ l ∈ Finset.range m, 2 ^ l = 2 ^ m - 1 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      omega
  unfold leftRegWorstCaseSteps
  have hterm : ∀ l ∈ Finset.range m,
      2 ^ l * (2 ^ (m - l) - 1) + 2 ^ l = 2 ^ m := by
    intro l hl
    have hlt : l < m := Finset.mem_range.mp hl
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hle : 2 ^ l ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_of_lt hlt)
    exact Nat.sub_add_cancel hle
  have hsum_add :
      (∑ l ∈ Finset.range m, 2 ^ l * (2 ^ (m - l) - 1)) + ∑ l ∈ Finset.range m, 2 ^ l =
        m * 2 ^ m := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_range, smul_eq_mul]
  rw [hgeom] at hsum_add
  have hm1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hmul : (m + 1) * 2 ^ m = m * 2 ^ m + 2 ^ m := by ring
  omega

/-- Worst-case comparison count for left-regularizing an `m`-level tree is bounded by
`m * 2^m ≤ (m + 1) * 2^m = \mathcal{O}(n \log n)`. -/
theorem leftRegWorstCaseSteps_le (m : ℕ) :
    leftRegWorstCaseSteps m ≤ (m + 1) * 2 ^ m := by
  have h := leftRegTotalWorstCaseSteps_eq m
  omega

/-- Asymptotic `\mathcal{O}(n \log n)` worst-case time complexity for `\mathrm{D_{LR}}` on
`m`-level binary trees with `n = 2^(m + 1) - 1`. -/
theorem leftRegTotalWorstCaseSteps_isBigO :
    (fun m : ℕ ↦ (leftRegTotalWorstCaseSteps m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ) * Real.log (completeTreeSize m : ℝ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine Asymptotics.IsBigO.of_bound (2 / Real.log 2) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
  have h2m_nat : 2 ^ m ≤ completeTreeSize m := by
    unfold completeTreeSize
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  have h2m_real : (2 : ℝ) ^ m ≤ (completeTreeSize m : ℝ) := by
    exact_mod_cast h2m_nat
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hn_pos : (0 : ℝ) < (completeTreeSize m : ℝ) := lt_of_lt_of_le h2m_pos h2m_real
  have hlog_le : (m : ℝ) * Real.log 2 ≤ Real.log (completeTreeSize m : ℝ) := by
    rw [← Real.log_pow]
    exact Real.log_le_log h2m_pos h2m_real
  have hlog_nonneg : 0 ≤ Real.log (completeTreeSize m : ℝ) :=
    le_trans (by positivity) hlog_le
  have h1 : 0 ≤ (leftRegTotalWorstCaseSteps m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (completeTreeSize m : ℝ) * Real.log (completeTreeSize m : ℝ) :=
    mul_nonneg (le_of_lt hn_pos) hlog_nonneg
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have heq : (leftRegTotalWorstCaseSteps m : ℝ) = ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m := by
    have hnat : leftRegTotalWorstCaseSteps m = (m + 1) * 2 ^ m :=
      leftRegTotalWorstCaseSteps_eq m
    exact_mod_cast hnat
  rw [heq]
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    push_cast
    linarith
  have hm_le_log : (m : ℝ) ≤ Real.log (completeTreeSize m : ℝ) / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_le
  calc ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ m
      ≤ (2 * (m : ℝ)) * (completeTreeSize m : ℝ) := by
        exact mul_le_mul hm1_le h2m_real (by positivity) (by positivity)
    _ ≤ (2 * (Real.log (completeTreeSize m : ℝ) / Real.log 2)) * (completeTreeSize m : ℝ) := by
        gcongr
    _ = (2 / Real.log 2) * ((completeTreeSize m : ℝ) * Real.log (completeTreeSize m : ℝ)) := by
        ring

theorem leftRegWorstCaseSteps_isBigO :
    (fun m : ℕ ↦ (leftRegWorstCaseSteps m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ) * Real.log (completeTreeSize m : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ leftRegTotalWorstCaseSteps_isBigO
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (leftRegWorstCaseSteps m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (leftRegTotalWorstCaseSteps m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul]
  have hnat : leftRegWorstCaseSteps m ≤ leftRegTotalWorstCaseSteps m := Nat.le_add_right _ _
  exact_mod_cast hnat

/-- Asymptotic `\mathcal{O}(n \log n)` worst-case time complexity directly for the
left-regularization step counter `leftRegularizeSteps` on any family of `m`-level trees. -/
theorem leftRegularizeSteps_isBigO {β : Type u} [LinearOrder β]
    (t : ∀ m : ℕ, CompleteBinaryTree β m) :
    (fun m : ℕ ↦ (leftRegularizeSteps (t m) : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ) * Real.log (completeTreeSize m : ℝ)) := by
  refine Asymptotics.IsBigO.trans ?_ leftRegWorstCaseSteps_isBigO
  refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (leftRegularizeSteps (t m) : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (leftRegWorstCaseSteps m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2, one_mul]
  exact_mod_cast leftRegularizeSteps_le (t m)

/-- Total space `4n + (m + 1)` for `\mathrm{D_{LR}}` (completed trees, label strings, and
recursion stack of depth `m + 1`). -/
@[expose] def leftRegSpace (m : ℕ) : ℕ := 4 * completeTreeSize m + (m + 1)

/-- Asymptotic `\mathcal{O}(n)` space complexity for `\mathrm{D_{LR}}`. -/
theorem leftRegSpace_isBigO :
    (fun m : ℕ ↦ (leftRegSpace m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 5 (Filter.Eventually.of_forall fun m ↦ ?_)
  have h1 : 0 ≤ (leftRegSpace m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (completeTreeSize m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hnat : m + 1 ≤ completeTreeSize m := by
    have hle : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
    unfold completeTreeSize
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    omega
  have htot : leftRegSpace m ≤ 5 * completeTreeSize m := by
    unfold leftRegSpace
    omega
  exact_mod_cast htot

/-! #### Expected Linear Time Complexity on Randomly Generated Trees (Section 5.2) -/

private def finFunSuccEquiv (β : Type*) (L : ℕ) : (Fin (L + 1) → β) ≃ β × (Fin L → β) where
  toFun f := (f 0, Fin.tail f)
  invFun p := Fin.cons p.1 p.2
  left_inv f := Fin.cons_self_tail f
  right_inv p := by
    ext i
    · rfl
    · simp

/-- Uniform probability mass function on any nonempty finite type `γ`. -/
noncomputable def uniformFintypePMF (γ : Type*) [Fintype γ] [Nonempty γ] : PMF γ :=
  PMF.ofFintype (fun _ ↦ (Fintype.card γ : ENNReal)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (ENNReal.natCast_ne_top _)])

/-- Expected number of lexicographic character comparisons between two independent uniformly random
label strings of length `L` over a finite alphabet `β`. -/
noncomputable def expectedUniformLexSteps (β : Type*) [Fintype β] [DecidableEq β]
    [Nonempty β] (L : ℕ) : ℝ :=
  ∑ p : (Fin L → β) × (Fin L → β),
    (uniformFintypePMF ((Fin L → β) × (Fin L → β)) p).toReal *
      (lexComparisonSteps (List.ofFn p.1) (List.ofFn p.2) : ℝ)

/-- Exact formula `\sum_{i=0}^{L-1} |\beta|^{-i}` for the expected number of comparisons between
two independent uniform random label strings of length `L`. -/
theorem expectedUniformLexSteps_eq (β : Type*) [Fintype β] [DecidableEq β] [Nonempty β]
    (L : ℕ) :
    expectedUniformLexSteps β L =
      ∑ i ∈ Finset.range L, (1 / (Fintype.card β : ℝ)) ^ i := by
  let s : ℝ := (Fintype.card β : ℝ)
  have hs_pos : 0 < s := Nat.cast_pos.mpr Fintype.card_pos
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  let S : ℕ → ℝ := fun n ↦
    ∑ p : (Fin n → β) × (Fin n → β),
      (lexComparisonSteps (List.ofFn p.1) (List.ofFn p.2) : ℝ)
  have hE_eq : ∀ n : ℕ, expectedUniformLexSteps β n = S n / (s ^ (2 * n)) := by
    intro n
    unfold expectedUniformLexSteps uniformFintypePMF S
    have hcard : (Fintype.card ((Fin n → β) × (Fin n → β)) : ℝ) = s ^ (2 * n) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_pow, s]
      rw [← pow_add, two_mul]
    simp only [PMF.ofFintype_apply]
    rw [← Finset.mul_sum, mul_comm, div_eq_mul_inv]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
  have hS_succ : ∀ n : ℕ, S (n + 1) = s ^ (2 * (n + 1)) + s * S n := by
    intro n
    let e : ((Fin (n + 1) → β) × (Fin (n + 1) → β)) ≃
        ((β × (Fin n → β)) × (β × (Fin n → β))) :=
      (finFunSuccEquiv β n).prodCongr (finFunSuccEquiv β n)
    have hsum : S (n + 1) =
        ∑ q : (β × (Fin n → β)) × (β × (Fin n → β)),
          (1 + if q.1.1 = q.2.1 then
            (lexComparisonSteps (List.ofFn q.1.2) (List.ofFn q.2.2) : ℝ) else 0) := by
      unfold S
      refine Fintype.sum_equiv e _ _ fun p ↦ ?_
      have hp1 : List.ofFn p.1 = p.1 0 :: List.ofFn (Fin.tail p.1) := List.ofFn_succ
      have hp2 : List.ofFn p.2 = p.2 0 :: List.ofFn (Fin.tail p.2) := List.ofFn_succ
      have he1 : (e p).1.1 = p.1 0 := rfl
      have he2 : (e p).2.1 = p.2 0 := rfl
      have he1' : (e p).1.2 = Fin.tail p.1 := rfl
      have he2' : (e p).2.2 = Fin.tail p.2 := rfl
      change (lexComparisonSteps (List.ofFn p.1) (List.ofFn p.2) : ℝ) = _
      rw [hp1, hp2, he1, he2, he1', he2']
      simp only [lexComparisonSteps, Nat.cast_add, Nat.cast_one]
      split_ifs <;> simp
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hconst :
        ((Fintype.card (β × (Fin n → β)) : ℝ) * (Fintype.card (β × (Fin n → β)) : ℝ)) =
          s ^ (2 * (n + 1)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_pow, s]
      rw [show 2 * (n + 1) = 1 + n + (1 + n) by omega]
      simp only [pow_add, pow_one]
    have htail :
        (∑ a : β, ∑ u : Fin n → β, ∑ b : β, ∑ v : Fin n → β,
          if a = b then (lexComparisonSteps (List.ofFn u) (List.ofFn v) : ℝ) else 0) =
          s * S n := by
      have hinner : ∀ (a : β) (u : Fin n → β),
          (∑ b : β, ∑ v : Fin n → β,
            if a = b then (lexComparisonSteps (List.ofFn u) (List.ofFn v) : ℝ) else 0) =
            ∑ v : Fin n → β, (lexComparisonSteps (List.ofFn u) (List.ofFn v) : ℝ) := by
        intro a u
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      unfold S
      rw [Fintype.sum_prod_type]
    rw [hconst, htail]
  rw [hE_eq L]
  induction L with
  | zero =>
    simp [S, lexComparisonSteps]
  | succ n ih =>
    rw [hS_succ n, Finset.sum_range_succ']
    have hpow : s ^ (2 * (n + 1)) = s ^ 2 * s ^ (2 * n) := by
      rw [mul_add, mul_one, pow_add]
      ring
    rw [hpow, add_div, div_self (by positivity)]
    have hmul : s * S n / (s ^ 2 * s ^ (2 * n)) = (1 / s) * (S n / s ^ (2 * n)) := by
      field_simp
    rw [hmul, ih, Finset.mul_sum, pow_zero, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']

/-- Constant upper bound `< |\beta| / (|\beta| - 1)` on the expected number of comparisons
between two independent uniform random label strings of arbitrary length `L` over any finite
alphabet `β` with `|\beta| ≥ 2`. -/
theorem expectedUniformLexSteps_lt (β : Type*) [Fintype β] [DecidableEq β] [Nonempty β]
    (hcard : 2 ≤ Fintype.card β) (L : ℕ) :
    expectedUniformLexSteps β L < (Fintype.card β : ℝ) / ((Fintype.card β : ℝ) - 1) := by
  rw [expectedUniformLexSteps_eq]
  have hs2 : (2 : ℝ) ≤ (Fintype.card β : ℝ) := Nat.cast_le.mpr hcard
  let r : ℝ := 1 / (Fintype.card β : ℝ)
  have hr_pos : 0 < r := by unfold r; positivity
  have hr_lt : r < 1 := by
    unfold r
    rw [div_lt_one (by linarith)]
    linarith
  have hgeom_eq : (1 - r) * ∑ i ∈ Finset.range L, r ^ i = 1 - r ^ L := by
    induction L with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h1r_pos : 0 < 1 - r := by linarith
  have hsum_eq : ∑ i ∈ Finset.range L, r ^ i = (1 - r ^ L) / (1 - r) := by
    rw [eq_div_iff (ne_of_gt h1r_pos), mul_comm]
    exact hgeom_eq
  have hrL_pos : 0 < r ^ L := pow_pos hr_pos L
  have hlt1 : ∑ i ∈ Finset.range L, r ^ i < 1 / (1 - r) := by
    rw [hsum_eq]
    exact div_lt_div_of_pos_right (by linarith) h1r_pos
  have hdiv : 1 / (1 - r) = (Fintype.card β : ℝ) / ((Fintype.card β : ℝ) - 1) := by
    have hne : (Fintype.card β : ℝ) ≠ 0 := by linarith
    have hne1 : (Fintype.card β : ℝ) - 1 ≠ 0 := by linarith
    unfold r
    field_simp
  linarith

private theorem sum_fin_getD (l : List ℕ) :
    ∀ {n : ℕ}, l.length = n → (∑ i : Fin n, l.getD i 0) = l.sum := by
  induction l with
  | nil =>
    intro n hn
    cases hn
    simp
  | cons a as ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ m =>
      simp only [List.length_cons, Nat.succ.injEq] at hn
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
        List.sum_cons]
      rw [ih hn]

/-- Expected linear-time left-regularization bound via linearity of expectation: on any
measure space `(Ω, μ)` (in particular any probability space), if each of the `2^m - 1` internal
vertices of random tree `T` has expected comparison cost at most `C`, then
`E[leftRegularizeSteps (T)] ≤ C * 2^m`. -/
theorem leftRegularize_expectedSteps_le {β : Type u} [LinearOrder β]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    {m : ℕ} (T : Ω → CompleteBinaryTree β m) (C : ℝ) (hC : 0 ≤ C)
    (hint : ∀ i : Fin (2 ^ m - 1),
      MeasureTheory.Integrable (fun ω ↦ ((leftRegularizeNodeCosts (T ω)).getD i 0 : ℝ)) μ)
    (hbound : ∀ i : Fin (2 ^ m - 1),
      ∫ ω, ((leftRegularizeNodeCosts (T ω)).getD i 0 : ℝ) ∂μ ≤ C) :
    ∫ ω, (leftRegularizeSteps (T ω) : ℝ) ∂μ ≤ C * (2 : ℝ) ^ m := by
  have hpt : (fun ω ↦ (leftRegularizeSteps (T ω) : ℝ)) =
      fun ω ↦ ∑ i : Fin (2 ^ m - 1), ((leftRegularizeNodeCosts (T ω)).getD i 0 : ℝ) := by
    ext ω
    have hsum := sum_fin_getD (leftRegularizeNodeCosts (T ω))
      (length_leftRegularizeNodeCosts (T ω))
    rw [← sum_leftRegularizeNodeCosts (T ω), ← hsum, Nat.cast_sum]
  rw [hpt, MeasureTheory.integral_finsetSum _ (fun i _ ↦ hint i)]
  calc ∑ i : Fin (2 ^ m - 1), ∫ ω, ((leftRegularizeNodeCosts (T ω)).getD i 0 : ℝ) ∂μ
      ≤ ∑ _i : Fin (2 ^ m - 1), C := Finset.sum_le_sum fun i _ ↦ hbound i
    _ = ((2 ^ m - 1 : ℕ) : ℝ) * C := by simp
    _ ≤ (2 : ℝ) ^ m * C := by
      have hle : ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ m := by
        have hnat : 2 ^ m - 1 ≤ 2 ^ m := Nat.sub_le _ _
        exact_mod_cast hnat
      exact mul_le_mul_of_nonneg_right hle hC
    _ = C * (2 : ℝ) ^ m := mul_comm _ _

/-- Expected total comparison bound `≤ C * 2^(m + 1) + (2^(m + 1) - 1)` for computing
`\mathrm{D_{LR}}` on two random `m`-level trees whose per-vertex expected comparison costs are
bounded by `C`. -/
theorem dLR_expectedSteps_le {β : Type u} [LinearOrder β]
    {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ]
    {m : ℕ} (T₁ T₂ : Ω → CompleteBinaryTree β m) (C : ℝ) (hC : 0 ≤ C)
    (hint₁ : ∀ i : Fin (2 ^ m - 1),
      MeasureTheory.Integrable (fun ω ↦ ((leftRegularizeNodeCosts (T₁ ω)).getD i 0 : ℝ)) μ)
    (hint₂ : ∀ i : Fin (2 ^ m - 1),
      MeasureTheory.Integrable (fun ω ↦ ((leftRegularizeNodeCosts (T₂ ω)).getD i 0 : ℝ)) μ)
    (hbound₁ : ∀ i : Fin (2 ^ m - 1),
      ∫ ω, ((leftRegularizeNodeCosts (T₁ ω)).getD i 0 : ℝ) ∂μ ≤ C)
    (hbound₂ : ∀ i : Fin (2 ^ m - 1),
      ∫ ω, ((leftRegularizeNodeCosts (T₂ ω)).getD i 0 : ℝ) ∂μ ≤ C) :
    ∫ ω, ((leftRegularizeSteps (T₁ ω) : ℝ) + (leftRegularizeSteps (T₂ ω) : ℝ) +
        (completeTreeSize m : ℝ)) ∂μ ≤
      C * (2 : ℝ) ^ (m + 1) + (completeTreeSize m : ℝ) := by
  let f₁ : Ω → ℝ := fun ω ↦ (leftRegularizeSteps (T₁ ω) : ℝ)
  let f₂ : Ω → ℝ := fun ω ↦ (leftRegularizeSteps (T₂ ω) : ℝ)
  let f₃ : Ω → ℝ := fun _ ↦ (completeTreeSize m : ℝ)
  have hintSum₁ : MeasureTheory.Integrable f₁ μ := by
    have hpt : f₁ = fun ω ↦ ∑ i : Fin (2 ^ m - 1),
        ((leftRegularizeNodeCosts (T₁ ω)).getD i 0 : ℝ) := by
      ext ω
      have hsum := sum_fin_getD (leftRegularizeNodeCosts (T₁ ω))
        (length_leftRegularizeNodeCosts (T₁ ω))
      change (leftRegularizeSteps (T₁ ω) : ℝ) = _
      rw [← sum_leftRegularizeNodeCosts (T₁ ω), ← hsum, Nat.cast_sum]
    rw [hpt]
    exact MeasureTheory.integrable_finsetSum _ (fun i _ ↦ hint₁ i)
  have hintSum₂ : MeasureTheory.Integrable f₂ μ := by
    have hpt : f₂ = fun ω ↦ ∑ i : Fin (2 ^ m - 1),
        ((leftRegularizeNodeCosts (T₂ ω)).getD i 0 : ℝ) := by
      ext ω
      have hsum := sum_fin_getD (leftRegularizeNodeCosts (T₂ ω))
        (length_leftRegularizeNodeCosts (T₂ ω))
      change (leftRegularizeSteps (T₂ ω) : ℝ) = _
      rw [← sum_leftRegularizeNodeCosts (T₂ ω), ← hsum, Nat.cast_sum]
    rw [hpt]
    exact MeasureTheory.integrable_finsetSum _ (fun i _ ↦ hint₂ i)
  have hfn1 : (fun ω ↦ (leftRegularizeSteps (T₁ ω) : ℝ) + (leftRegularizeSteps (T₂ ω) : ℝ) +
      (completeTreeSize m : ℝ)) = fun ω ↦ (f₁ + f₂) ω + f₃ ω := rfl
  have hfn2 : (fun ω ↦ (f₁ + f₂) ω) = fun ω ↦ f₁ ω + f₂ ω := rfl
  rw [hfn1, MeasureTheory.integral_add (hintSum₁.add hintSum₂) (MeasureTheory.integrable_const _),
    hfn2, MeasureTheory.integral_add hintSum₁ hintSum₂, MeasureTheory.integral_const]
  simp only [MeasureTheory.probReal_univ, smul_eq_mul, one_mul]
  have h1 := leftRegularize_expectedSteps_le μ T₁ C hC hint₁ hbound₁
  have h2 := leftRegularize_expectedSteps_le μ T₂ C hC hint₂ hbound₂
  have hpow : C * (2 : ℝ) ^ m + C * (2 : ℝ) ^ m = C * (2 : ℝ) ^ (m + 1) := by ring
  change (∫ ω, f₁ ω ∂μ) + (∫ ω, f₂ ω ∂μ) + (completeTreeSize m : ℝ) ≤ _
  linarith

/-- Asymptotic `\mathcal{O}(n)` expected time complexity for `\mathrm{D_{LR}}` in terms of tree
size `n = 2^(m + 1) - 1`. -/
theorem leftRegExpectedTotalSteps_isBigO {C : ℝ} (hC : 0 ≤ C) :
    (fun m : ℕ ↦ C * (2 : ℝ) ^ (m + 1) + (completeTreeSize m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (completeTreeSize m : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound (2 * C + 1) ?_
  refine Filter.eventually_atTop.mpr ⟨0, fun m _ ↦ ?_⟩
  have h2m_nat : 2 ^ m ≤ completeTreeSize m := by
    unfold completeTreeSize
    have hp : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  have h2m_real : (2 : ℝ) ^ m ≤ (completeTreeSize m : ℝ) := by exact_mod_cast h2m_nat
  have h1 : 0 ≤ C * (2 : ℝ) ^ (m + 1) + (completeTreeSize m : ℝ) := by positivity
  have h2 : 0 ≤ (completeTreeSize m : ℝ) := Nat.cast_nonneg _
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hpow : C * (2 : ℝ) ^ (m + 1) = (2 * C) * (2 : ℝ) ^ m := by ring
  nlinarith

/-- Concrete non-vacuity witness for `dLR_expectedSteps_le` on a nontrivial `Bool` probability
space with level-2 trees and varying comparison costs (`3` vs `1`, expected cost `2`). -/
private example :
    let _ : MeasurableSpace Bool := ⊤
    let μ : MeasureTheory.Measure Bool := (uniformFintypePMF Bool).toMeasure
    let T₁ : Bool → CompleteBinaryTree Bool 2 := fun b ↦
      if b then
        .node true (.node false (.leaf false) (.leaf true))
          (.node false (.leaf false) (.leaf false))
      else
        .node false (.node true (.leaf true) (.leaf false))
          (.node false (.leaf true) (.leaf true))
    let T₂ : Bool → CompleteBinaryTree Bool 2 := fun b ↦
      if b then
        .node false (.node false (.leaf false) (.leaf true))
          (.node true (.leaf false) (.leaf true))
      else
        .node true (.node true (.leaf true) (.leaf false))
          (.node false (.leaf true) (.leaf false))
    ∫ ω, ((leftRegularizeSteps (T₁ ω) : ℝ) + (leftRegularizeSteps (T₂ ω) : ℝ) +
        (completeTreeSize 2 : ℝ)) ∂μ ≤
      2 * (2 : ℝ) ^ (2 + 1) + (completeTreeSize 2 : ℝ) := by
  intro _ μ T₁ T₂
  have : MeasurableSingletonClass Bool := ⟨fun _ ↦ trivial⟩
  have hμ : ∀ b : Bool, (uniformFintypePMF Bool b).toReal = 1 / 2 := fun _ ↦ by
    simp [uniformFintypePMF]
  refine dLR_expectedSteps_le μ T₁ T₂ 2 (by norm_num)
    (fun _ ↦ MeasureTheory.Integrable.of_finite)
    (fun _ ↦ MeasureTheory.Integrable.of_finite)
    (fun i ↦ ?_) (fun i ↦ ?_)
  · rw [PMF.integral_eq_sum]
    fin_cases i
    · have ht : (leftRegularizeNodeCosts (T₁ true))[0]?.getD 0 = 3 := by decide
      have hf : (leftRegularizeNodeCosts (T₁ false))[0]?.getD 0 = 1 := by decide
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, hμ, List.getD_eq_getElem?_getD,
        ht, hf]
      norm_num
    · have ht : (leftRegularizeNodeCosts (T₁ true))[1]?.getD 0 = 1 := by decide
      have hf : (leftRegularizeNodeCosts (T₁ false))[1]?.getD 0 = 1 := by decide
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, hμ, List.getD_eq_getElem?_getD,
        ht, hf]
      norm_num
    · have ht : (leftRegularizeNodeCosts (T₁ true))[2]?.getD 0 = 1 := by decide
      have hf : (leftRegularizeNodeCosts (T₁ false))[2]?.getD 0 = 1 := by decide
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, hμ, List.getD_eq_getElem?_getD,
        ht, hf]
      norm_num
  · rw [PMF.integral_eq_sum]
    fin_cases i
    · have ht : (leftRegularizeNodeCosts (T₂ true))[0]?.getD 0 = 1 := by decide
      have hf : (leftRegularizeNodeCosts (T₂ false))[0]?.getD 0 = 1 := by decide
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, hμ, List.getD_eq_getElem?_getD,
        ht, hf]
      norm_num
    · have ht : (leftRegularizeNodeCosts (T₂ true))[1]?.getD 0 = 1 := by decide
      have hf : (leftRegularizeNodeCosts (T₂ false))[1]?.getD 0 = 1 := by decide
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, hμ, List.getD_eq_getElem?_getD,
        ht, hf]
      norm_num
    · have ht : (leftRegularizeNodeCosts (T₂ true))[2]?.getD 0 = 1 := by decide
      have hf : (leftRegularizeNodeCosts (T₂ false))[2]?.getD 0 = 1 := by decide
      simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, hμ, List.getD_eq_getElem?_getD,
        ht, hf]
      norm_num

/-- Worst-case step sum for `k`-ary `\mathrm{D_{LR}}` (`k ≥ 2`): each of the `k^l` internal
vertices at level `l < m` performs at most `k^2` string comparisons of length
`karyTreeSize k (m - l - 1)`, plus `karyTreeSize k m` comparisons for `\mathrm{D_{OT}}`. -/
@[expose] def karyLeftRegWorstCaseSteps (k m : ℕ) : ℕ :=
  ∑ l ∈ Finset.range m, k ^ l * (k ^ 2 * karyTreeSize k (m - l - 1)) + karyTreeSize k m

theorem karyLeftRegWorstCaseSteps_le {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    (karyLeftRegWorstCaseSteps k m : ℝ) ≤
      ((k : ℝ) ^ 2 + 2) * ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ m := by
  unfold karyLeftRegWorstCaseSteps
  have hsum_nat :
      ∑ l ∈ Finset.range m, k ^ l * (k ^ 2 * karyTreeSize k (m - l - 1)) ≤ m * (k ^ 2 * k ^ m) := by
    calc ∑ l ∈ Finset.range m, k ^ l * (k ^ 2 * karyTreeSize k (m - l - 1))
        ≤ ∑ _l ∈ Finset.range m, (k ^ 2 * k ^ m) := by
          refine Finset.sum_le_sum fun l hl ↦ ?_
          have hlt : l < m := Finset.mem_range.mp hl
          have hsz : karyTreeSize k (m - l - 1) ≤ k ^ (m - l) := by
            have h1 := karyTreeSize_le_pow_succ hk (m - l - 1)
            rwa [show m - l - 1 + 1 = m - l by omega] at h1
          calc k ^ l * (k ^ 2 * karyTreeSize k (m - l - 1))
              ≤ k ^ l * (k ^ 2 * k ^ (m - l)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsz)
            _ = k ^ 2 * (k ^ l * k ^ (m - l)) := by ring
            _ = k ^ 2 * k ^ (l + (m - l)) := by rw [← pow_add]
            _ = k ^ 2 * k ^ m := by rw [Nat.add_sub_of_le (le_of_lt hlt)]
      _ = m * (k ^ 2 * k ^ m) := by simp
  have hsz_m : (karyTreeSize k m : ℝ) ≤ 2 * (k : ℝ) ^ m := by
    rw [karyTreeSize_cast_eq hk m]
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hk_sub_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    rw [div_le_iff₀ (by linarith)]
    have hpow : (k : ℝ) ^ (m + 1) = (k : ℝ) * (k : ℝ) ^ m := by ring
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ)) m]
  have hsum_real :
      ((∑ l ∈ Finset.range m, k ^ l * (k ^ 2 * karyTreeSize k (m - l - 1)) : ℕ) : ℝ) ≤
        (m : ℝ) * ((k : ℝ) ^ 2 * (k : ℝ) ^ m) := by
    exact_mod_cast hsum_nat
  rw [Nat.cast_add]
  have hkm_nonneg : 0 ≤ (k : ℝ) ^ m := by positivity
  have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hsum_tot := add_le_add hsum_real hsz_m
  refine le_trans hsum_tot ?_
  push_cast
  nlinarith [sq_nonneg (k : ℝ)]

/-- Asymptotic `\mathcal{O}(n \log n)` worst-case time complexity for `k`-ary `\mathrm{D_{LR}}`
(`k ≥ 2`) in terms of `n = (k^{m + 1} - 1) / (k - 1)`. -/
theorem karyLeftRegWorstCaseSteps_isBigO {k : ℕ} (hk : 2 ≤ k) :
    (fun m : ℕ ↦ (karyLeftRegWorstCaseSteps k m : ℝ)) =O[Filter.atTop]
      (fun m : ℕ ↦ (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) *
        Real.log (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1))) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by linarith
  have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  refine Asymptotics.IsBigO.of_bound (2 * ((k : ℝ) ^ 2 + 2) / Real.log (k : ℝ)) ?_
  refine Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩
  have hkm_pos : (0 : ℝ) < (k : ℝ) ^ m := pow_pos (by linarith) m
  have h1_le_km : (1 : ℝ) ≤ (k : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hkm_le_n : (k : ℝ) ^ m ≤ ((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1) := by
    rw [le_div_iff₀ hk_sub_pos]
    have hpow : (k : ℝ) ^ (m + 1) = (k : ℝ) * (k : ℝ) ^ m := by ring
    nlinarith
  have hn_pos : 0 < ((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1) := lt_of_lt_of_le hkm_pos hkm_le_n
  have hlog_le : (m : ℝ) * Real.log (k : ℝ) ≤
      Real.log (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log hkm_pos hkm_le_n
  have hlog_nonneg : 0 ≤ Real.log (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) :=
    le_trans (by positivity) hlog_le
  have h1 : 0 ≤ (karyLeftRegWorstCaseSteps k m : ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) *
      Real.log (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) :=
    mul_nonneg (le_of_lt hn_pos) hlog_nonneg
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
  have hm1_le : ((m + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    push_cast
    linarith
  have hm_le_log : (m : ℝ) ≤
      Real.log (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) / Real.log (k : ℝ) :=
    (le_div_iff₀ hlogk).mpr hlog_le
  calc (karyLeftRegWorstCaseSteps k m : ℝ)
      ≤ ((k : ℝ) ^ 2 + 2) * ((m + 1 : ℕ) : ℝ) * (k : ℝ) ^ m :=
        karyLeftRegWorstCaseSteps_le hk m
    _ ≤ ((k : ℝ) ^ 2 + 2) * (2 * (m : ℝ)) * (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) := by
        have hpos1 : 0 ≤ (k : ℝ) ^ 2 + 2 := by positivity
        have hmul1 : ((k : ℝ) ^ 2 + 2) * ((m + 1 : ℕ) : ℝ) ≤
            ((k : ℝ) ^ 2 + 2) * (2 * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hm1_le hpos1
        exact mul_le_mul hmul1 hkm_le_n (le_of_lt hkm_pos) (by positivity)
    _ ≤ ((k : ℝ) ^ 2 + 2) * (2 * (Real.log (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) /
          Real.log (k : ℝ))) * (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) := by
        gcongr
    _ = (2 * ((k : ℝ) ^ 2 + 2) / Real.log (k : ℝ)) *
          ((((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) *
            Real.log (((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1))) := by
        ring

/-- Expected step bound across all `2 * \sum_{l < m} k^l` internal vertices of two `k`-ary
`m`-level trees when each string comparison has expected cost `≤ C`, plus `n_k` steps for
`\mathrm{D_{OT}}`. -/
@[expose] def karyLeftRegExpectedSteps (k m : ℕ) (C : ℝ) : ℝ :=
  2 * (∑ l ∈ Finset.range m, (k : ℝ) ^ l) * ((k : ℝ) ^ 2 * C) + (karyTreeSize k m : ℝ)

/-- Asymptotic `\mathcal{O}(n)` expected time complexity for `k`-ary `\mathrm{D_{LR}}` (`k ≥ 2`)
when per-vertex expected comparison cost is bounded by `C`. -/
theorem karyLeftRegExpectedSteps_isBigO {k : ℕ} (hk : 2 ≤ k) {C : ℝ} (hC : 0 ≤ C) :
    (fun m : ℕ ↦ karyLeftRegExpectedSteps k m C) =O[Filter.atTop]
      (fun m : ℕ ↦ ((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1)) := by
  refine Asymptotics.IsBigO.of_bound (2 * (k : ℝ) ^ 2 * C + 1)
    (Filter.Eventually.of_forall fun m ↦ ?_)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hk_sub_pos : 0 < (k : ℝ) - 1 := by linarith
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) ^ (m + 1) := one_le_pow₀ (by linarith)
  have hsum_le : ∑ l ∈ Finset.range m, (k : ℝ) ^ l ≤ (karyTreeSize k m : ℝ) := by
    rw [karyTreeSize_def, Nat.cast_sum]
    push_cast
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
      fun _ _ _ ↦ by positivity
  have hn_eq : (karyTreeSize k m : ℝ) = ((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1) :=
    karyTreeSize_cast_eq hk m
  have hn_nonneg : 0 ≤ ((k : ℝ) ^ (m + 1) - 1) / ((k : ℝ) - 1) := by positivity
  have h1 : 0 ≤ karyLeftRegExpectedSteps k m C := by
    unfold karyLeftRegExpectedSteps
    have hsum_nonneg : 0 ≤ ∑ l ∈ Finset.range m, (k : ℝ) ^ l :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    positivity
  rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg hn_nonneg]
  unfold karyLeftRegExpectedSteps
  rw [← hn_eq]
  have hmul : 2 * (∑ l ∈ Finset.range m, (k : ℝ) ^ l) * ((k : ℝ) ^ 2 * C) ≤
      2 * (karyTreeSize k m : ℝ) * ((k : ℝ) ^ 2 * C) := by
    have hcoeff : 0 ≤ 2 * ((k : ℝ) ^ 2 * C) := by positivity
    nlinarith
  linarith

end LeftRegularComplexity

attribute [nolint defsWithUnderscore]
  IsLeftRegular
  UnorderedCompleteTree.dLR
  UnorderedCompleteTree.leftRegularMetricSpace
  UnorderedTree.dLR
  UnorderedTree.leftRegularMetricSpace
  dLR
  dLRUnordered
  expectedUniformLexSteps
  karyLeftRegExpectedSteps
  karyLeftRegWorstCaseSteps
  labelString
  leftRegSpace
  leftRegTotalWorstCaseSteps
  leftRegWorstCaseSteps
  leftRegularize
  leftRegularizeNodeCosts
  leftRegularizeSteps
  levelLabels
  lexComparisonSteps
  lexLtBool
  uniformFintypePMF

end Papers.arxiv_2103_11553
