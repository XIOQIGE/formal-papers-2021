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
public import Mathlib.Data.List.Lex
import Mathlib.Tactic.Linarith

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
  `Papers.arxiv_2103_11553.UnorderedCompleteTree.leftRegularMetricSpace`: the left-regular
  metric `\mathrm{D_{LR}}(T_1, T_2) = \mathrm{D_{OT}}(\tilde{T}_1, \tilde{T}_2)` satisfying
  metric criteria (A1)–(A3).
- `Papers.arxiv_2103_11553.bmDP_le_dLR`: proof that `\mathrm{D_{LR}}(T_1, T_2) \ge
  \mathrm{D_{BM}}(T_1, T_2)` for all unordered trees `T_1, T_2`.
- `Papers.arxiv_2103_11553.leftRegWorstCaseSteps`,
  `Papers.arxiv_2103_11553.leftRegWorstCaseSteps_le`,
  `Papers.arxiv_2103_11553.leftRegTotalWorstCaseSteps_eq`: worst-case `\mathcal{O}(n \log n)`
  step sum `\sum_{l=0}^{m-1} 2^l (2^{m-l} - 1) \le m 2^m \le (m + 1) 2^m` for left-regularization.

## Source correspondence

- `Two_metrics_on_trees.tex`:
  - Section 5.1 (lines 453–478): `levelLabels`, `labelString`, `labelString_injective`,
    `lexLtBool`, `lexLtBool_eq_true_iff_lex`, `leftRegularize`, `IsLeftRegular`,
    `isLeftRegular_leftRegularize`, `treeEquiv_leftRegularize`,
    `eq_of_treeEquiv_of_isLeftRegular`, `treeEquiv_iff_leftRegularize_eq`.
  - Section 5.2, Algorithm `\ref{lr}` (lines 479–537): `dLR`, `dLR_comm`, `dLR_nonneg`,
    `dLR_eq_zero_iff`, `dLR_triangle`, `dLR_congr`,
    `UnorderedCompleteTree.leftRegularMetricSpace`, `bmDP_le_dLR`,
    `leftRegWorstCaseSteps_le`, `leftRegTotalWorstCaseSteps_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2103_11553

universe u

/-! ### 1. Up-Down Left-Right Label Strings and Tree Reconstruction -/

section LabelString

variable {β : Type u}

/-- Labels at level `k` (`0 ≤ k ≤ m`) listed from left to right. -/
def levelLabels : (k : ℕ) → ∀ {m : ℕ}, CompleteBinaryTree β m → List β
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
def labelString {m : ℕ} (t : CompleteBinaryTree β m) : List β :=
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
def lexLtBool : List β → List β → Bool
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
def leftRegularize : ∀ {m : ℕ}, CompleteBinaryTree β m → CompleteBinaryTree β m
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
def IsLeftRegular : ∀ {m : ℕ}, CompleteBinaryTree β m → Prop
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
def dLR [Dist β] (w : ℕ → ℝ) {m : ℕ} (t₁ t₂ : CompleteBinaryTree β m) : ℝ :=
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
def dLR [PseudoMetricSpace β] (w : ℕ → ℝ) {m : ℕ} :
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

/-! ### 4. Worst-Case Step Bound for Left-Regularization (Section 5.2) -/

section LeftRegularComplexity

/-- Worst-case number of label comparisons across levels `0, ..., m - 1` during left-regularization
of an `m`-level binary tree: each of the `2^l` vertices at level `l` compares two subtree label
strings of length `2^(m - l) - 1`, totaling `\sum_{l=0}^{m-1} 2^l (2^{m - l} - 1)`. -/
def leftRegWorstCaseSteps (m : ℕ) : ℕ :=
  ∑ l ∈ Finset.range m, 2 ^ l * (2 ^ (m - l) - 1)

/-- At each level `l < m`, the left-regularization comparisons across all `2^l` vertices require
at most `2^m` steps. -/
theorem leftRegLevelSteps_le {m l : ℕ} (hl : l < m) :
    2 ^ l * (2 ^ (m - l) - 1) ≤ 2 ^ m := by
  calc 2 ^ l * (2 ^ (m - l) - 1)
      ≤ 2 ^ l * 2 ^ (m - l) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = 2 ^ (l + (m - l)) := (pow_add 2 l (m - l)).symm
    _ = 2 ^ m := by rw [Nat.add_sub_of_le (le_of_lt hl)]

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

end LeftRegularComplexity

end Papers.arxiv_2103_11553
