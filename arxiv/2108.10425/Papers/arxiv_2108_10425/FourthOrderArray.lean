module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanshen Xiao, Beining Zhou, Guoqiang Xiao,
   "On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and Array
   Configuration", arXiv:2108.10425 (v1), https://arxiv.org/abs/2108.10425. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_10425.Defs
public import Papers.arxiv_2108_10425.ShiftedArrays

import Mathlib.Tactic

/-!
# Fourth-Order Shifted Co-Array Construction and Minimal Spacing

This module formalizes Section 6.1 and the fourth-order verification of Section 8.2 (together
with the fourth-order row of Table 1) from `arXiv:2108.10425v1` (*On the Foundation of Sparse
Sensing (Part II): Diophantine Sampling and Array Configuration* by Hanshen Xiao, Beining Zhou,
and Guoqiang Xiao):

- **Counterexamples to literal Section 6.1 hypotheses and equality**: under the literal
  inequalities `M₁ ≤ N₁ * N₂` and `M₂ ≤ N₃ * N₄`, `(3, 4, 1, 1)` with `(M₁, M₂) = (10, 1)`
  yields `fourthOrderMaxLag 10 1 = 24` yet omits lag `7`; moreover, even under balanced
  parameters `(2, 2, 2, 2)` with `(M₁, M₂) = (4, 3)`, `57 ∈ symDiffSet 2 ...` while
  `fourthOrderMaxLag 4 3 = 27`, disproving literal equality.
- **Repaired consecutive-lag coverage (`fourthOrderShiftedArray_covers`)**: under
  `1 ≤ M₁`, `1 ≤ M₂`, `Nat.Coprime M₁ M₂`, `M₂ ≤ N₁ * N₂`, and `M₁ ≤ N₃ * N₄`, the fourth-order
  symmetric difference set covers `[-fourthOrderMaxLag M₁ M₂, fourthOrderMaxLag M₁ M₂]` (and
  its `scaleReal d` physical counterpart), with `fourthOrderMaxLag M₁ M₂ ≤ (5 * (N₁ * N₂ * N₃ *
  N₄)) / 2`.
- **Symmetric specialization and quadratic minimal spacing**: for `Nᵢ = k`, `M₁ = k ^ 2`,
  `M₂ = k ^ 2 - 1` (`2 ≤ k`), we prove `Nat.Coprime (k ^ 2) (k ^ 2 - 1)`, sharp minimal spacing
  `HasMinSpacing ... (k ^ 2 / 2)` (disproving Table 1's `2 * k ^ 2` spacing formula), exact
  sensor count `4 * k + 2` for `3 ≤ k`, and the concrete `k = 5` analysis (`22` sensors, spacing
  `12`, exact maximal consecutive interval `[-1698, 1698]` = `3397` DoF with `1699 ∉ symDiffSet
  2`, plus the Fig. 5 `-13` shift achieving `3445` DoF = `[-1722, 1722]`).

## Source correspondence

- `Coprime.tex` (`arXiv:2108.10425v1`):
  - Sec. 6.1 (`Coprime.tex:614-670`): `fourthOrderShiftedArray_literal_hyp_counterexample`,
    `fourthOrderShiftedArray_eq_counterexample`, `fourthOrderShiftedArray_covers`,
    `scaleReal_fourthOrderShiftedArray_covers`, `fourthOrderMaxLag_le`.
  - Sec. 1 Table 1 (`Coprime.tex:131`) & Sec. 8.2 (`Coprime.tex:894`):
    `coprime_sq_sub_one`, `fourthOrderShiftedArray_symm_covers`,
    `fourthOrderShiftedArray_symm_hasMinSpacing`, `fourthOrderShiftedArray_symm_spacing_sharp`,
    `fourthOrderShiftedArray_symm_not_two_sq_spacing`, `card_fourthOrderShiftedArrayFinset_symm`,
    `card_fourthOrderShiftedArray_5`, `hasMinSpacing_fourthOrderShiftedArray_5`,
    `fourthOrderShiftedArray_5_covers_Icc`, `fourthOrderShiftedArray_5_covers_3397`,
    `not_mem_1699_fourthOrderShiftedArray_5`, `fourthOrderShiftedArrayFig5_5_covers_3445`.
-/

public section

namespace Papers.arxiv_2108_10425

open scoped Pointwise

/-! ### Finite sensor-set representation -/

/-- Explicit finite sensor set of the fourth-order shifted array
`fourthOrderShiftedArray N₁ N₂ N₃ N₄ M₁ M₂`. -/
def fourthOrderShiftedArrayFinset (N₁ N₂ N₃ N₄ : ℕ) (M₁ M₂ : ℤ) : Finset ℤ :=
  ((Finset.range (N₁ + 1)).image fun n₁ : ℕ ↦ M₁ * ((n₁ : ℤ) * (N₂ : ℤ) + M₂)) ∪
  ((Finset.range (N₂ + 1)).image fun n₂ : ℕ ↦ M₁ * ((n₂ : ℤ) + M₂ / 2)) ∪
  ((Finset.range (N₃ + 1)).image fun n₃ : ℕ ↦ M₂ * ((n₃ : ℤ) * (N₄ : ℤ) + -(M₁ / 2))) ∪
  ((Finset.range (N₄ + 1)).image fun n₄ : ℕ ↦ M₂ * ((n₄ : ℤ) + -(M₁ / 2)))

theorem fourthOrderShiftedArrayFinset_def (N₁ N₂ N₃ N₄ : ℕ) (M₁ M₂ : ℤ) :
    fourthOrderShiftedArrayFinset N₁ N₂ N₃ N₄ M₁ M₂ =
      ((Finset.range (N₁ + 1)).image fun n₁ : ℕ ↦ M₁ * ((n₁ : ℤ) * (N₂ : ℤ) + M₂)) ∪
      ((Finset.range (N₂ + 1)).image fun n₂ : ℕ ↦ M₁ * ((n₂ : ℤ) + M₂ / 2)) ∪
      ((Finset.range (N₃ + 1)).image fun n₃ : ℕ ↦ M₂ * ((n₃ : ℤ) * (N₄ : ℤ) + -(M₁ / 2))) ∪
      ((Finset.range (N₄ + 1)).image fun n₄ : ℕ ↦ M₂ * ((n₄ : ℤ) + -(M₁ / 2))) := by
  rfl

/-- Coercing `fourthOrderShiftedArrayFinset` to `Set ℤ` yields `fourthOrderShiftedArray`. -/
@[simp]
theorem coe_fourthOrderShiftedArrayFinset (N₁ N₂ N₃ N₄ : ℕ) (M₁ M₂ : ℤ) :
    (fourthOrderShiftedArrayFinset N₁ N₂ N₃ N₄ M₁ M₂ : Set ℤ) =
      fourthOrderShiftedArray N₁ N₂ N₃ N₄ M₁ M₂ := by
  ext x
  rw [Finset.mem_coe, fourthOrderShiftedArrayFinset_def, fourthOrderShiftedArray_def,
    fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def, fourthOrderSubarray₂₁_def,
    fourthOrderSubarray₂₂_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
    Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
    mem_shiftedNestedSubarray₂_iff]
  constructor
  · rintro (((⟨n₁, hn₁, rfl⟩ | ⟨n₂, hn₂, rfl⟩) | ⟨n₃, hn₃, rfl⟩) | ⟨n₄, hn₄, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨_, ⟨n₁, hn₁, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨_, ⟨n₂, hn₂, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨_, ⟨n₃, hn₃, rfl⟩, rfl⟩)
    · exact Or.inr ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩
  · rintro (((⟨_, ⟨n₁, hn₁, rfl⟩, rfl⟩ | ⟨_, ⟨n₂, hn₂, rfl⟩, rfl⟩) |
        ⟨_, ⟨n₃, hn₃, rfl⟩, rfl⟩) | ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨n₁, hn₁, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨n₂, hn₂, rfl⟩))
    · exact Or.inl (Or.inr ⟨n₃, hn₃, rfl⟩)
    · exact Or.inr ⟨n₄, hn₄, rfl⟩

/-- Membership in `fourthOrderShiftedArrayFinset` agrees with membership in
`fourthOrderShiftedArray`. -/
@[simp]
theorem mem_fourthOrderShiftedArrayFinset_iff {N₁ N₂ N₃ N₄ : ℕ} {M₁ M₂ x : ℤ} :
    x ∈ fourthOrderShiftedArrayFinset N₁ N₂ N₃ N₄ M₁ M₂ ↔
      x ∈ fourthOrderShiftedArray N₁ N₂ N₃ N₄ M₁ M₂ := by
  rw [← Finset.mem_coe, coe_fourthOrderShiftedArrayFinset]

private lemma mem_fourthOrderShiftedArray_cases {N₁ N₂ N₃ N₄ : ℕ} {M₁ M₂ x : ℤ}
    (hx : x ∈ fourthOrderShiftedArray N₁ N₂ N₃ N₄ M₁ M₂) :
    (∃ n₁ : ℕ, n₁ ≤ N₁ ∧ x = M₁ * ((n₁ : ℤ) * (N₂ : ℤ) + M₂)) ∨
    (∃ n₂ : ℕ, n₂ ≤ N₂ ∧ x = M₁ * ((n₂ : ℤ) + M₂ / 2)) ∨
    (∃ n₃ : ℕ, n₃ ≤ N₃ ∧ x = M₂ * ((n₃ : ℤ) * (N₄ : ℤ) + -(M₁ / 2))) ∨
    (∃ n₄ : ℕ, n₄ ≤ N₄ ∧ x = M₂ * ((n₄ : ℤ) + -(M₁ / 2))) := by
  rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def,
    fourthOrderSubarray₂₁_def, fourthOrderSubarray₂₂_def] at hx
  simp only [Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
    mem_shiftedNestedSubarray₂_iff] at hx
  rcases hx with (((⟨_, ⟨n₁, hn₁, rfl⟩, rfl⟩ | ⟨_, ⟨n₂, hn₂, rfl⟩, rfl⟩) |
      ⟨_, ⟨n₃, hn₃, rfl⟩, rfl⟩) | ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩)
  · exact Or.inl ⟨n₁, hn₁, rfl⟩
  · exact Or.inr (Or.inl ⟨n₂, hn₂, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨n₃, hn₃, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨n₄, hn₄, rfl⟩))

/-! ### Case-1 counterexamples to literal Section 6.1 hypotheses and equality -/

private lemma mem_fourthOrder_3_4_1_1_cases {z : ℤ}
    (hz : z ∈ fourthOrderShiftedArray 3 4 1 1 10 1) :
    z = -5 ∨ z = -4 ∨ (0 ≤ z ∧ z % 10 = 0) := by
  rcases mem_fourthOrderShiftedArray_cases hz with
    ⟨n₁, _, rfl⟩ | ⟨n₂, _, rfl⟩ | ⟨n₃, hn₃, rfl⟩ | ⟨n₄, hn₄, rfl⟩
  · right; right; constructor <;> omega
  · right; right; constructor <;> omega
  · interval_cases n₃ <;> norm_num
  · interval_cases n₄ <;> norm_num

private lemma mod10_diff_seven_cases {s₁ s₂ s₃ s₄ : ℤ}
    (hs₁ : s₁ = 0 ∨ s₁ = 5 ∨ s₁ = 6) (hs₂ : s₂ = 0 ∨ s₂ = 5 ∨ s₂ = 6)
    (hs₃ : s₃ = 0 ∨ s₃ = 5 ∨ s₃ = 6) (hs₄ : s₄ = 0 ∨ s₄ = 5 ∨ s₄ = 6)
    (hmod : (s₁ + s₂ - (s₃ + s₄)) % 10 = 7) :
    s₁ = 6 ∧ s₂ = 6 ∧ ((s₃ = 5 ∧ s₄ = 0) ∨ (s₃ = 0 ∧ s₄ = 5)) := by
  rcases hs₁ with rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl <;>
    rcases hs₃ with rfl | rfl | rfl <;> rcases hs₄ with rfl | rfl | rfl <;>
    omega

/-- Counterexample under the literal parameter condition `M₁ ≤ N₁ * N₂` and `M₂ ≤ N₃ * N₄`
(`Coprime.tex:616`): for `(N₁, N₂, N₃, N₄) = (3, 4, 1, 1)` and `(M₁, M₂) = (10, 1)`, all literal
hypotheses hold and `fourthOrderMaxLag 10 1 = 24`, yet lag `7` is absent from `symDiffSet 2`. -/
theorem fourthOrderShiftedArray_literal_hyp_counterexample :
    Nat.Coprime 10 1 ∧ 10 ≤ 3 * 4 ∧ 1 ≤ 1 * 1 ∧
      fourthOrderMaxLag 10 1 = 24 ∧
      (7 : ℤ) ∉ symDiffSet 2 (fourthOrderShiftedArray 3 4 1 1 10 1) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · rw [fourthOrderMaxLag_def]; norm_num
  · rw [mem_symDiffSet_iff]
    rintro ⟨a, b, ha, hb, hsum⟩
    have ha0 := mem_fourthOrder_3_4_1_1_cases (ha 0)
    have ha1 := mem_fourthOrder_3_4_1_1_cases (ha 1)
    have hb0 := mem_fourthOrder_3_4_1_1_cases (hb 0)
    have hb1 := mem_fourthOrder_3_4_1_1_cases (hb 1)
    have hmod_elt : ∀ z : ℤ, z = -5 ∨ z = -4 ∨ (0 ≤ z ∧ z % 10 = 0) →
        z % 10 = 0 ∨ z % 10 = 5 ∨ z % 10 = 6 := by
      intro z hz
      rcases hz with rfl | rfl | ⟨_, h0⟩ <;> omega
    have hmod7 : (a 0 % 10 + a 1 % 10 - (b 0 % 10 + b 1 % 10)) % 10 = 7 := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
      omega
    have h6 := mod10_diff_seven_cases (hmod_elt _ ha0) (hmod_elt _ ha1)
      (hmod_elt _ hb0) (hmod_elt _ hb1) hmod7
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
    omega

/-- Literal interval containment fails under the literal Section 6.1 hypotheses for `(3, 4, 1, 1)`
and `(M₁, M₂) = (10, 1)`. -/
theorem fourthOrderShiftedArray_literal_hyp_not_subset :
    ¬ ({μ : ℤ | -fourthOrderMaxLag 10 1 ≤ μ ∧ μ ≤ fourthOrderMaxLag 10 1} ⊆
        symDiffSet 2 (fourthOrderShiftedArray 3 4 1 1 10 1)) := by
  intro hsub
  obtain ⟨_, _, _, hmax, h7⟩ := fourthOrderShiftedArray_literal_hyp_counterexample
  apply h7
  exact hsub ⟨by rw [hmax]; norm_num, by rw [hmax]; norm_num⟩

/-- Counterexample showing literal set equality `=` fails (`Coprime.tex:626`) even under balanced
conditions `M₁, M₂ ≤ N₁ * N₂` and `M₁, M₂ ≤ N₃ * N₄`: for `(2, 2, 2, 2)` and `(M₁, M₂) = (4, 3)`,
`fourthOrderMaxLag 4 3 = 27`, yet `57 ∈ symDiffSet 2 (fourthOrderShiftedArray 2 2 2 2 4 3)`. -/
theorem fourthOrderShiftedArray_eq_counterexample :
    Nat.Coprime 4 3 ∧ 4 ≤ 2 * 2 ∧ 3 ≤ 2 * 2 ∧
      fourthOrderMaxLag 4 3 = 27 ∧
      (57 : ℤ) ∈ symDiffSet 2 (fourthOrderShiftedArray 2 2 2 2 4 3) ∧
      symDiffSet 2 (fourthOrderShiftedArray 2 2 2 2 4 3) ≠
        {μ : ℤ | -fourthOrderMaxLag 4 3 ≤ μ ∧ μ ≤ fourthOrderMaxLag 4 3} := by
  have hmax : fourthOrderMaxLag 4 3 = 27 := by rw [fourthOrderMaxLag_def]; norm_num
  have hmem : ∀ z : ℤ, z ∈ ({28, 20, -6, -3} : Finset ℤ) →
      z ∈ fourthOrderShiftedArray 2 2 2 2 4 3 := by
    intro z hz
    rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def,
      fourthOrderSubarray₂₁_def, fourthOrderSubarray₂₂_def]
    simp only [Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
      mem_shiftedNestedSubarray₂_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl ⟨7, ⟨2, by norm_num, by norm_num⟩, by norm_num⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨5, ⟨1, by norm_num, by norm_num⟩, by norm_num⟩))
    · exact Or.inl (Or.inr ⟨-2, ⟨0, by norm_num, by norm_num⟩, by norm_num⟩)
    · exact Or.inr ⟨-1, ⟨1, by norm_num, by norm_num⟩, by norm_num⟩
  have h57 : (57 : ℤ) ∈ symDiffSet 2 (fourthOrderShiftedArray 2 2 2 2 4 3) := by
    rw [mem_symDiffSet_iff]
    refine ⟨fun i ↦ if i = 0 then 28 else 20, fun i ↦ if i = 0 then -6 else -3,
      fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> exact hmem _ (by decide)
    · fin_cases i <;> exact hmem _ (by decide)
    · simp [Fin.sum_univ_two]
  refine ⟨by decide, by decide, by decide, hmax, h57, ?_⟩
  intro heq
  rw [heq] at h57
  simp only [Set.mem_ofPred_eq] at h57
  omega

/-! ### Sharp repaired fourth-order shifted array theorem -/

private lemma fourthOrder_sub1_mem {N₁ N₂ : ℕ} {M₁ M₂ : ℕ}
    (hMN : M₂ ≤ N₁ * N₂) {x : ℤ} (hxlo : -((M₂ : ℤ) / 2) ≤ x) (hxhi : x ≤ (M₂ : ℤ) / 2) :
    ∃ a ∈ fourthOrderSubarray₁₁ N₁ N₂ (M₁ : ℤ) (M₂ : ℤ),
      ∃ b ∈ fourthOrderSubarray₁₂ N₂ (M₁ : ℤ) (M₂ : ℤ),
      a - b = (x + (M₂ : ℤ)) * (M₁ : ℤ) := by
  have hdiff : x + (M₂ : ℤ) ∈ shiftedNestedSubarray₁ N₁ N₂ (M₂ : ℤ) -
      shiftedNestedSubarray₂ N₂ ((M₂ : ℤ) / 2) := by
    rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
    have hMNz : (M₂ : ℤ) ≤ (N₁ : ℤ) * (N₂ : ℤ) := by exact_mod_cast hMN
    exact ⟨by omega, by omega⟩
  have hs : (x + (M₂ : ℤ)) * (M₁ : ℤ) ∈
      fourthOrderSubarray₁₁ N₁ N₂ (M₁ : ℤ) (M₂ : ℤ) -
        fourthOrderSubarray₁₂ N₂ (M₁ : ℤ) (M₂ : ℤ) := by
    rw [fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def, ← scaleInt_sub, mem_scaleInt_iff]
    exact ⟨x + (M₂ : ℤ), hdiff, mul_comm _ _⟩
  exact hs

private lemma fourthOrder_add1_mem {N₁ N₂ : ℕ} {M₁ M₂ : ℕ}
    (hMN : M₂ ≤ N₁ * N₂) {x : ℤ} (hxlo : -((M₂ : ℤ) / 2) ≤ x) (hxhi : x ≤ (M₂ : ℤ) / 2) :
    ∃ a ∈ fourthOrderSubarray₁₁ N₁ N₂ (M₁ : ℤ) (M₂ : ℤ),
      ∃ b ∈ fourthOrderSubarray₁₂ N₂ (M₁ : ℤ) (M₂ : ℤ),
      a + b = (x + 2 * (M₂ : ℤ)) * (M₁ : ℤ) := by
  have hsum : x + 2 * (M₂ : ℤ) ∈ shiftedNestedSubarray₁ N₁ N₂ (M₂ : ℤ) +
      shiftedNestedSubarray₂ N₂ ((M₂ : ℤ) / 2) := by
    rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
    have hMNz : (M₂ : ℤ) ≤ (N₁ : ℤ) * (N₂ : ℤ) := by exact_mod_cast hMN
    exact ⟨by omega, by omega⟩
  have hs : (x + 2 * (M₂ : ℤ)) * (M₁ : ℤ) ∈
      fourthOrderSubarray₁₁ N₁ N₂ (M₁ : ℤ) (M₂ : ℤ) +
        fourthOrderSubarray₁₂ N₂ (M₁ : ℤ) (M₂ : ℤ) := by
    rw [fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def, ← scaleInt_add, mem_scaleInt_iff]
    exact ⟨x + 2 * (M₂ : ℤ), hsum, mul_comm _ _⟩
  exact hs

private lemma fourthOrder_sub2_mem_nonpos {N₃ N₄ : ℕ} {M₁ M₂ : ℕ}
    (hMN : M₁ ≤ N₃ * N₄) {z : ℤ} (hzlo : -(M₁ : ℤ) ≤ z) (hzhi : z ≤ 0) :
    ∃ a ∈ fourthOrderSubarray₂₂ N₄ (M₁ : ℤ) (M₂ : ℤ),
      ∃ b ∈ fourthOrderSubarray₂₁ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ), a - b = z * (M₂ : ℤ) := by
  have hdiff : z ∈ shiftedNestedSubarray₂ N₄ (-((M₁ : ℤ) / 2)) -
      shiftedNestedSubarray₁ N₃ N₄ (-((M₁ : ℤ) / 2)) := by
    rw [shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁, neg_mul]
    have hMNz : (M₁ : ℤ) ≤ (N₃ : ℤ) * (N₄ : ℤ) := by exact_mod_cast hMN
    exact ⟨by omega, by omega⟩
  have hs : z * (M₂ : ℤ) ∈
      fourthOrderSubarray₂₂ N₄ (M₁ : ℤ) (M₂ : ℤ) -
        fourthOrderSubarray₂₁ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ) := by
    rw [fourthOrderSubarray₂₂_def, fourthOrderSubarray₂₁_def, ← scaleInt_sub, mem_scaleInt_iff]
    exact ⟨z, hdiff, mul_comm _ _⟩
  exact hs

private lemma fourthOrder_sub2_mem_nonneg {N₃ N₄ : ℕ} {M₁ M₂ : ℕ}
    (hMN : M₁ ≤ N₃ * N₄) {z : ℤ} (hzlo : 0 ≤ z) (hzhi : z ≤ (M₁ : ℤ)) :
    ∃ a ∈ fourthOrderSubarray₂₁ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ),
      ∃ b ∈ fourthOrderSubarray₂₂ N₄ (M₁ : ℤ) (M₂ : ℤ), a - b = z * (M₂ : ℤ) := by
  have hdiff : z ∈ shiftedNestedSubarray₁ N₃ N₄ (-((M₁ : ℤ) / 2)) -
      shiftedNestedSubarray₂ N₄ (-((M₁ : ℤ) / 2)) := by
    rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
    have hMNz : (M₁ : ℤ) ≤ (N₃ : ℤ) * (N₄ : ℤ) := by exact_mod_cast hMN
    exact ⟨by omega, by omega⟩
  have hs : z * (M₂ : ℤ) ∈
      fourthOrderSubarray₂₁ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ) -
        fourthOrderSubarray₂₂ N₄ (M₁ : ℤ) (M₂ : ℤ) := by
    rw [fourthOrderSubarray₂₁_def, fourthOrderSubarray₂₂_def, ← scaleInt_sub, mem_scaleInt_iff]
    exact ⟨z, hdiff, mul_comm _ _⟩
  exact hs

private lemma fourthOrder_add2_mem {N₃ N₄ : ℕ} {M₁ M₂ : ℕ}
    (hMN : M₁ ≤ N₃ * N₄) {z : ℤ} (hzlo : 0 ≤ z) (hzhi : z ≤ 2 * ((M₁ : ℤ) / 2)) :
    ∃ a ∈ fourthOrderSubarray₂₁ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ),
      ∃ b ∈ fourthOrderSubarray₂₂ N₄ (M₁ : ℤ) (M₂ : ℤ), -(a + b) = z * (M₂ : ℤ) := by
  have hsum : -z ∈ shiftedNestedSubarray₁ N₃ N₄ (-((M₁ : ℤ) / 2)) +
      shiftedNestedSubarray₂ N₄ (-((M₁ : ℤ) / 2)) := by
    rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
    have hMNz : (M₁ : ℤ) ≤ (N₃ : ℤ) * (N₄ : ℤ) := by exact_mod_cast hMN
    exact ⟨by omega, by omega⟩
  have hs : -z * (M₂ : ℤ) ∈
      fourthOrderSubarray₂₁ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ) +
        fourthOrderSubarray₂₂ N₄ (M₁ : ℤ) (M₂ : ℤ) := by
    rw [fourthOrderSubarray₂₁_def, fourthOrderSubarray₂₂_def, ← scaleInt_add, mem_scaleInt_iff]
    exact ⟨-z, hsum, mul_comm _ _⟩
  rcases hs with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, ha, b, hb, by linear_combination -hab⟩

private lemma fourthOrder_rect_mem {N₁ N₂ N₃ N₄ M₁ M₂ : ℕ}
    (hMN₁₂ : M₂ ≤ N₁ * N₂) (hMN₃₄ : M₁ ≤ N₃ * N₄) {x y : ℤ}
    (hxlo : -((M₂ : ℤ) / 2) ≤ x) (hxhi : x ≤ (M₂ : ℤ) / 2)
    (hylo : 0 ≤ y) (hyhi : y ≤ 2 * (M₁ : ℤ) + 2 * ((M₁ : ℤ) / 2)) :
    x * (M₁ : ℤ) + y * (M₂ : ℤ) ∈
      symDiffSet 2 (fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ)) := by
  have hm₁₁ : ∀ a ∈ fourthOrderSubarray₁₁ N₁ N₂ (M₁ : ℤ) (M₂ : ℤ),
      a ∈ fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ) := fun a ha ↦ by
    rw [fourthOrderShiftedArray_def]; exact Or.inl (Or.inl (Or.inl ha))
  have hm₁₂ : ∀ a ∈ fourthOrderSubarray₁₂ N₂ (M₁ : ℤ) (M₂ : ℤ),
      a ∈ fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ) := fun a ha ↦ by
    rw [fourthOrderShiftedArray_def]; exact Or.inl (Or.inl (Or.inr ha))
  have hm₂₁ : ∀ a ∈ fourthOrderSubarray₂₁ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ),
      a ∈ fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ) := fun a ha ↦ by
    rw [fourthOrderShiftedArray_def]; exact Or.inl (Or.inr ha)
  have hm₂₂ : ∀ a ∈ fourthOrderSubarray₂₂ N₄ (M₁ : ℤ) (M₂ : ℤ),
      a ∈ fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ) := fun a ha ↦ by
    rw [fourthOrderShiftedArray_def]; exact Or.inr ha
  rw [mem_symDiffSet_iff]
  by_cases hy1 : y ≤ (M₁ : ℤ)
  · obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := fourthOrder_sub1_mem (M₁ := M₁) hMN₁₂ hxlo hxhi
    obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ :=
      fourthOrder_sub2_mem_nonpos (M₂ := M₂) (z := y - (M₁ : ℤ)) hMN₃₄ (by omega) (by omega)
    refine ⟨fun i ↦ if i = 0 then a₁ else a₂, fun i ↦ if i = 0 then b₁ else b₂,
      fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · fin_cases i <;> [exact hm₁₁ a₁ ha₁; exact hm₂₂ a₂ ha₂]
    · fin_cases i <;> [exact hm₁₂ b₁ hb₁; exact hm₂₁ b₂ hb₂]
    · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      linear_combination -h1 - h2
  · by_cases hy2 : y ≤ 2 * (M₁ : ℤ)
    · obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := fourthOrder_sub1_mem (M₁ := M₁) hMN₁₂ hxlo hxhi
      obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ :=
        fourthOrder_sub2_mem_nonneg (M₂ := M₂) (z := y - (M₁ : ℤ)) hMN₃₄ (by omega) (by omega)
      refine ⟨fun i ↦ if i = 0 then a₁ else a₂, fun i ↦ if i = 0 then b₁ else b₂,
        fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> [exact hm₁₁ a₁ ha₁; exact hm₂₁ a₂ ha₂]
      · fin_cases i <;> [exact hm₁₂ b₁ hb₁; exact hm₂₂ b₂ hb₂]
      · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        linear_combination -h1 - h2
    · obtain ⟨a₁, ha₁, a₂, ha₂, h1⟩ := fourthOrder_add1_mem (M₁ := M₁) hMN₁₂ hxlo hxhi
      obtain ⟨b₁, hb₁, b₂, hb₂, h2⟩ :=
        fourthOrder_add2_mem (M₂ := M₂) (z := y - 2 * (M₁ : ℤ)) hMN₃₄ (by omega) (by omega)
      refine ⟨fun i ↦ if i = 0 then a₁ else a₂, fun i ↦ if i = 0 then b₁ else b₂,
        fun i ↦ ?_, fun i ↦ ?_, ?_⟩
      · fin_cases i <;> [exact hm₁₁ a₁ ha₁; exact hm₁₂ a₂ ha₂]
      · fin_cases i <;> [exact hm₂₁ b₁ hb₁; exact hm₂₂ b₂ hb₂]
      · simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        linear_combination -h1 - h2

private lemma fourthOrderMaxLag_le_rect_bound {M₁ M₂ : ℕ} (hM₁ : 1 ≤ M₁) :
    fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤
      (((2 * M₁ + 2 * (M₁ / 2) : ℕ) : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ) -
        (if M₂ % 2 = 0 then 0 else 1) := by
  rw [fourthOrderMaxLag_def]
  set a : ℤ := (M₁ : ℤ) / 2
  set b : ℤ := (M₂ : ℤ) / 2
  have ha_hi : (M₁ : ℤ) ≤ 2 * a + 1 := by omega
  have hM₁_pos : (1 : ℤ) ≤ M₁ := by exact_mod_cast hM₁
  have hb_nonneg : 0 ≤ b := by omega
  have hcastY : ((2 * M₁ + 2 * (M₁ / 2) : ℕ) : ℤ) = 2 * (M₁ : ℤ) + 2 * a := by
    push_cast; rfl
  rw [hcastY]
  by_cases heven : M₂ % 2 = 0
  · have hmod2 : (M₂ : ℤ) % 2 = 0 := by omega
    have hM₂_eq : (M₂ : ℤ) = 2 * b := by omega
    simp only [heven, hmod2, ↓reduceIte, sub_zero]
    have hmul : 5 * (M₁ : ℤ) * (M₂ : ℤ) = 2 * (5 * (M₁ : ℤ) * b) := by
      rw [hM₂_eq]; ring
    have hdiv : (5 * (M₁ : ℤ) * (M₂ : ℤ)) / 2 = 5 * (M₁ : ℤ) * b := by
      rw [hmul]; omega
    rw [hdiv, hM₂_eq]
    nlinarith [ha_hi, hb_nonneg]
  · have hmod2 : (M₂ : ℤ) % 2 ≠ 0 := by omega
    have hM₂_eq : (M₂ : ℤ) = 2 * b + 1 := by omega
    simp only [heven, hmod2, ↓reduceIte]
    have hmul : 5 * (M₁ : ℤ) * (M₂ : ℤ) ≤
        2 * (((2 * (M₁ : ℤ) + 2 * a + 1) * (M₂ : ℤ) - b * (M₁ : ℤ) - 1) + (M₂ : ℤ)) := by
      rw [hM₂_eq]
      nlinarith [ha_hi, hM₁_pos, hb_nonneg]
    omega

/-- Product bound `fourthOrderMaxLag M₁ M₂ ≤ ⌊(5 / 2) N₁ N₂ N₃ N₄⌋` whenever
`M₁ * M₂ ≤ N₁ * N₂ * N₃ * N₄` (`Coprime.tex:630`). -/
theorem fourthOrderMaxLag_le_of_mul_le {N₁ N₂ N₃ N₄ M₁ M₂ : ℕ}
    (hmul : M₁ * M₂ ≤ N₁ * N₂ * N₃ * N₄) :
    fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ (5 * ((N₁ : ℤ) * N₂ * N₃ * N₄)) / 2 := by
  rw [fourthOrderMaxLag_def]
  have hmulz : (M₁ : ℤ) * (M₂ : ℤ) ≤ (N₁ : ℤ) * N₂ * N₃ * N₄ := by exact_mod_cast hmul
  have h5 : 5 * (M₁ : ℤ) * (M₂ : ℤ) ≤ 5 * ((N₁ : ℤ) * N₂ * N₃ * N₄) := by linarith
  have hdiv : (5 * (M₁ : ℤ) * (M₂ : ℤ)) / 2 ≤ (5 * ((N₁ : ℤ) * N₂ * N₃ * N₄)) / 2 :=
    Int.ediv_le_ediv (by decide) h5
  split_ifs <;> omega

/-- Under the repaired parameter inequalities `M₂ ≤ N₁ * N₂` and `M₁ ≤ N₃ * N₄`,
`fourthOrderMaxLag M₁ M₂ ≤ ⌊(5 / 2) N₁ N₂ N₃ N₄⌋`. -/
theorem fourthOrderMaxLag_le {N₁ N₂ N₃ N₄ M₁ M₂ : ℕ}
    (hMN₁₂ : M₂ ≤ N₁ * N₂) (hMN₃₄ : M₁ ≤ N₃ * N₄) :
    fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ (5 * ((N₁ : ℤ) * N₂ * N₃ * N₄)) / 2 :=
  fourthOrderMaxLag_le_of_mul_le (by
    calc M₁ * M₂ = M₂ * M₁ := Nat.mul_comm _ _
      _ ≤ (N₁ * N₂) * (N₃ * N₄) := Nat.mul_le_mul hMN₁₂ hMN₃₄
      _ = N₁ * N₂ * N₃ * N₄ := by ring)

/-- Repaired consecutive-lag coverage theorem for the fourth-order shifted array
(`Coprime.tex:616-668`): under `1 ≤ M₁`, `1 ≤ M₂`, `Nat.Coprime M₁ M₂`, `M₂ ≤ N₁ * N₂`, and
`M₁ ≤ N₃ * N₄`, every integer lag `μ ∈ [-fourthOrderMaxLag M₁ M₂, fourthOrderMaxLag M₁ M₂]`
belongs to `symDiffSet 2 (fourthOrderShiftedArray N₁ N₂ N₃ N₄ M₁ M₂)`. -/
theorem fourthOrderShiftedArray_covers {N₁ N₂ N₃ N₄ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hcop : Nat.Coprime M₁ M₂)
    (hMN₁₂ : M₂ ≤ N₁ * N₂) (hMN₃₄ : M₁ ≤ N₃ * N₄) :
    ∀ μ : ℤ, -fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ μ →
      μ ≤ fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) →
      μ ∈ symDiffSet 2 (fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ)) := by
  intro μ hlo hhi
  have hY : M₁ ≤ 2 * M₁ + 2 * (M₁ / 2) + 1 := by omega
  have hbound : |μ| ≤ (((2 * M₁ + 2 * (M₁ / 2) : ℕ) : ℤ) + 1) * (M₂ : ℤ) -
      ((M₂ : ℤ) / 2) * (M₁ : ℤ) - (if M₂ % 2 = 0 then 0 else 1) := by
    have hmax := fourthOrderMaxLag_le_rect_bound (M₂ := M₂) hM₁
    have habs : |μ| ≤ fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) := abs_le.mpr ⟨hlo, hhi⟩
    exact le_trans habs hmax
  refine coprime_rect_cover_sharp hM₁ hM₂ hcop hY _ (fun z hz ↦ neg_mem_symDiffSet_iff.mpr hz)
    (fun x y hxlo hxhi hylo hyhi ↦ fourthOrder_rect_mem hMN₁₂ hMN₃₄ hxlo hxhi hylo ?_) μ hbound
  push_cast at hyhi
  exact hyhi

/-- Interval-inclusion form of `fourthOrderShiftedArray_covers`. -/
theorem fourthOrderShiftedArray_Icc_subset {N₁ N₂ N₃ N₄ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hcop : Nat.Coprime M₁ M₂)
    (hMN₁₂ : M₂ ≤ N₁ * N₂) (hMN₃₄ : M₁ ≤ N₃ * N₄) :
    {μ : ℤ | -fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ μ ∧
        μ ≤ fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ)} ⊆
      symDiffSet 2 (fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ)) :=
  fun μ ⟨hlo, hhi⟩ ↦ fourthOrderShiftedArray_covers hM₁ hM₂ hcop hMN₁₂ hMN₃₄ μ hlo hhi

/-- Physical-unit (`d : ℝ`) version of `fourthOrderShiftedArray_covers`. -/
theorem scaleReal_fourthOrderShiftedArray_covers (d : ℝ) {N₁ N₂ N₃ N₄ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hcop : Nat.Coprime M₁ M₂)
    (hMN₁₂ : M₂ ≤ N₁ * N₂) (hMN₃₄ : M₁ ≤ N₃ * N₄) :
    scaleReal d {μ : ℤ | -fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ μ ∧
        μ ≤ fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ)} ⊆
      symDiffSet 2 (scaleReal d (fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ))) := by
  rw [← scaleReal_symDiffSet]
  exact scaleReal_mono (fourthOrderShiftedArray_Icc_subset hM₁ hM₂ hcop hMN₁₂ hMN₃₄)

/-- Pointwise physical-unit (`d : ℝ`) lag coverage for the fourth-order shifted array. -/
theorem scaleReal_fourthOrderShiftedArray_covers_pt (d : ℝ) {N₁ N₂ N₃ N₄ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hcop : Nat.Coprime M₁ M₂)
    (hMN₁₂ : M₂ ≤ N₁ * N₂) (hMN₃₄ : M₁ ≤ N₃ * N₄) (μ : ℤ)
    (hlo : -fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ μ)
    (hhi : μ ≤ fourthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ)) :
    (μ : ℝ) * d ∈
      symDiffSet 2 (scaleReal d (fourthOrderShiftedArray N₁ N₂ N₃ N₄ (M₁ : ℤ) (M₂ : ℤ))) :=
  scaleReal_fourthOrderShiftedArray_covers d hM₁ hM₂ hcop hMN₁₂ hMN₃₄
    (cast_mul_mem_scaleReal ⟨hlo, hhi⟩)

/-! ### Symmetric specialization `Nᵢ = k`, `M₁ = k ^ 2`, `M₂ = k ^ 2 - 1` -/

/-- `k ^ 2` and `k ^ 2 - 1` are coprime for every `k ≥ 1`. -/
theorem coprime_sq_sub_one {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime (k ^ 2) (k ^ 2 - 1) := by
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  rw [show k ^ 2 = (k ^ 2 - 1) + 1 by omega]
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)

/-- Symmetric fourth-order shifted array (`Nᵢ = k`, `M₁ = k ^ 2`, `M₂ = k ^ 2 - 1`) covers all
lags up to `fourthOrderMaxLag (k ^ 2) (k ^ 2 - 1)` for every `k ≥ 2`. -/
theorem fourthOrderShiftedArray_symm_covers {k : ℕ} (hk : 2 ≤ k) :
    ∀ μ : ℤ, -fourthOrderMaxLag (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) ≤ μ →
      μ ≤ fourthOrderMaxLag (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) →
      μ ∈ symDiffSet 2 (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ)) := by
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  have h1 : 1 ≤ k ^ 2 := by omega
  have h2 : 1 ≤ k ^ 2 - 1 := by omega
  have hm₂ : k ^ 2 - 1 ≤ k * k := by rw [← sq]; exact Nat.sub_le _ _
  have hm₁ : k ^ 2 ≤ k * k := by nlinarith
  simpa only [Nat.cast_pow] using fourthOrderShiftedArray_covers (N₁ := k) (N₂ := k)
    (N₃ := k) (N₄ := k) (M₁ := k ^ 2) (M₂ := k ^ 2 - 1) h1 h2
    (coprime_sq_sub_one (by omega)) hm₂ hm₁

private lemma symm_fourthOrder_cases {k : ℕ} (hk : 2 ≤ k) {x : ℤ}
    (hx : x ∈ fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ)) :
    (∃ m : ℤ, ((k ^ 2 - 1 : ℕ) : ℤ) / 2 ≤ m ∧ x = m * (k : ℤ) ^ 2) ∨
    (∃ r : ℤ, r ≤ ((k : ℤ) - 1) * (k : ℤ) - (k : ℤ) ^ 2 / 2 ∧
      x = r * ((k ^ 2 - 1 : ℕ) : ℤ)) ∨
    x = ((k : ℤ) ^ 2 - (k : ℤ) ^ 2 / 2) * ((k ^ 2 - 1 : ℕ) : ℤ) := by
  have hk2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hsub1 : ((k ^ 2 - 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hk2, Nat.cast_pow, Nat.cast_one]
  rcases mem_fourthOrderShiftedArray_cases hx with
    ⟨n₁, _, rfl⟩ | ⟨n₂, _, rfl⟩ | ⟨n₃, hn₃, rfl⟩ | ⟨n₄, hn₄, rfl⟩
  · refine Or.inl ⟨(n₁ : ℤ) * k + ((k ^ 2 - 1 : ℕ) : ℤ), ?_, by ring⟩
    have hprod : 0 ≤ (n₁ : ℤ) * k := mul_nonneg (Nat.cast_nonneg n₁) (Nat.cast_nonneg k)
    omega
  · refine Or.inl ⟨(n₂ : ℤ) + ((k ^ 2 - 1 : ℕ) : ℤ) / 2, by omega, by ring⟩
  · by_cases hn₃k : n₃ = k
    · subst hn₃k; right; right; ring
    · have hn₃_le : (n₃ : ℤ) ≤ (k : ℤ) - 1 := by omega
      have hmul : (n₃ : ℤ) * k ≤ ((k : ℤ) - 1) * k :=
        mul_le_mul_of_nonneg_right hn₃_le (Nat.cast_nonneg k)
      refine Or.inr (Or.inl ⟨(n₃ : ℤ) * k + -((k : ℤ) ^ 2 / 2), by omega, by ring⟩)
  · have hkl : (k : ℤ) ≤ ((k : ℤ) - 1) * (k : ℤ) := by
      have hk2z : (2 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
    refine Or.inr (Or.inl ⟨(n₄ : ℤ) + -((k : ℤ) ^ 2 / 2), by omega, by ring⟩)

private lemma symm_type1_sub_type2_ge {k : ℕ} (hk : 2 ≤ k) {m r : ℤ}
    (hm : ((k ^ 2 - 1 : ℕ) : ℤ) / 2 ≤ m)
    (hr : r ≤ ((k : ℤ) - 1) * (k : ℤ) - (k : ℤ) ^ 2 / 2) :
    ((k ^ 2 / 2 : ℕ) : ℤ) ≤ m * (k : ℤ) ^ 2 - r * ((k ^ 2 - 1 : ℕ) : ℤ) := by
  set h : ℤ := (k : ℤ) ^ 2 / 2
  have hk2_nat : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hk2z : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hk2 : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
  have hh2 : (2 : ℤ) ≤ h := by omega
  have hcast : ((k ^ 2 / 2 : ℕ) : ℤ) = h := by push_cast; rfl
  have hsub1 : ((k ^ 2 - 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hk2_nat, Nat.cast_pow, Nat.cast_one]
  have hsplit : (k : ℤ) ^ 2 = 2 * h + (k : ℤ) ^ 2 % 2 := by omega
  have hmod : (k : ℤ) ^ 2 % 2 = 0 ∨ (k : ℤ) ^ 2 % 2 = 1 := by omega
  rw [hcast, hsub1]
  rw [hsub1] at hm
  have hm_mul : ((k : ℤ) ^ 2 - 1) / 2 * (k : ℤ) ^ 2 ≤ m * (k : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right hm (by positivity)
  have hr_mul : r * ((k : ℤ) ^ 2 - 1) ≤ (((k : ℤ) - 1) * k - h) * ((k : ℤ) ^ 2 - 1) :=
    mul_le_mul_of_nonneg_right hr (by omega)
  rcases hmod with h0 | h1
  · have hhalf : ((k : ℤ) ^ 2 - 1) / 2 = h - 1 := by omega
    rw [hhalf] at hm_mul
    nlinarith [hsplit, h0, hk2z, hh2, hm_mul, hr_mul]
  · have hhalf : ((k : ℤ) ^ 2 - 1) / 2 = h := by omega
    rw [hhalf] at hm_mul
    nlinarith [hsplit, h1, hk2z, hh2, hm_mul, hr_mul]

private lemma symm_type1_abs_sub_type3_ge {k : ℕ} (hk : 2 ≤ k) (m : ℤ) :
    ((k ^ 2 / 2 : ℕ) : ℤ) ≤
      |m * (k : ℤ) ^ 2 - ((k : ℤ) ^ 2 - (k : ℤ) ^ 2 / 2) * ((k ^ 2 - 1 : ℕ) : ℤ)| := by
  set h : ℤ := (k : ℤ) ^ 2 / 2
  have hk2_nat : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hk2z : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have hk2 : (4 : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith
  have hh2 : (2 : ℤ) ≤ h := by omega
  have hcast : ((k ^ 2 / 2 : ℕ) : ℤ) = h := by push_cast; rfl
  have hsub1 : ((k ^ 2 - 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hk2_nat, Nat.cast_pow, Nat.cast_one]
  have hmod : (k : ℤ) ^ 2 % 2 = 0 ∨ (k : ℤ) ^ 2 % 2 = 1 := by omega
  rw [hcast, hsub1]
  rcases hmod with h0 | h1
  · have hsq : (k : ℤ) ^ 2 = 2 * h := by omega
    have hfac : m * (k : ℤ) ^ 2 - ((k : ℤ) ^ 2 - h) * ((k : ℤ) ^ 2 - 1) =
        h * (2 * m - 2 * h + 1) := by rw [hsq]; ring
    rw [hfac, abs_mul, abs_of_nonneg (by omega : 0 ≤ h)]
    have habs1 : 1 ≤ |2 * m - 2 * h + 1| := Int.one_le_abs (by omega)
    nlinarith
  · have hsq : (k : ℤ) ^ 2 = 2 * h + 1 := by omega
    have hfac : m * (k : ℤ) ^ 2 - ((k : ℤ) ^ 2 - h) * ((k : ℤ) ^ 2 - 1) =
        m * (2 * h + 1) - (h + 1) * (2 * h) := by rw [hsq]; ring
    rw [hfac]
    by_cases hm : m ≤ h
    · have hm_mul : m * (2 * h + 1) ≤ h * (2 * h + 1) :=
        mul_le_mul_of_nonneg_right hm (by omega)
      have hneg : m * (2 * h + 1) - (h + 1) * (2 * h) ≤ -h := by linarith
      exact le_trans (by omega) (neg_le_abs _)
    · have hm_mul : (h + 1) * (2 * h + 1) ≤ m * (2 * h + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      have hpos : h ≤ m * (2 * h + 1) - (h + 1) * (2 * h) := by linarith
      exact le_trans hpos (le_abs_self _)

private lemma min_le_abs_mul_diff {δ c d₁ d₂ : ℤ} (hδ : δ ≤ c) (hc : 0 ≤ c) (hne : d₁ ≠ d₂) :
    δ ≤ |d₁ * c - d₂ * c| := by
  have h1 : 1 ≤ |d₁ - d₂| := Int.one_le_abs (sub_ne_zero.mpr hne)
  rw [← sub_mul, abs_mul, abs_of_nonneg hc]
  nlinarith

/-- For every `k ≥ 2`, the symmetric fourth-order shifted array (`Nᵢ = k`, `M₁ = k ^ 2`,
`M₂ = k ^ 2 - 1`) achieves quadratic minimal sensor spacing `k ^ 2 / 2` (`Coprime.tex:131, 894`).
-/
theorem fourthOrderShiftedArray_symm_hasMinSpacing {k : ℕ} (hk : 2 ≤ k) :
    HasMinSpacing (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ))
      (k ^ 2 / 2) := by
  rw [hasMinSpacing_iff]
  intro x hx y hy hxy
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  have hle₁ : ((k ^ 2 / 2 : ℕ) : ℤ) ≤ (k : ℤ) ^ 2 := by
    have : k ^ 2 / 2 ≤ k ^ 2 := Nat.div_le_self _ _
    exact_mod_cast this
  have hle₂ : ((k ^ 2 / 2 : ℕ) : ℤ) ≤ ((k ^ 2 - 1 : ℕ) : ℤ) := by
    have : k ^ 2 / 2 ≤ k ^ 2 - 1 := by omega
    exact_mod_cast this
  rcases symm_fourthOrder_cases hk hx with ⟨m₁, hm₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩ | rfl <;>
    rcases symm_fourthOrder_cases hk hy with ⟨m₂, hm₂, rfl⟩ | ⟨r₂, hr₂, rfl⟩ | rfl
  · exact min_le_abs_mul_diff hle₁ (by positivity) (fun h ↦ hxy (by rw [h]))
  · exact le_trans (symm_type1_sub_type2_ge hk hm₁ hr₂) (le_abs_self _)
  · exact symm_type1_abs_sub_type3_ge hk m₁
  · rw [abs_sub_comm]
    exact le_trans (symm_type1_sub_type2_ge hk hm₂ hr₁) (le_abs_self _)
  · exact min_le_abs_mul_diff hle₂ (Nat.cast_nonneg _) (fun h ↦ hxy (by rw [h]))
  · exact min_le_abs_mul_diff hle₂ (Nat.cast_nonneg _) (fun h ↦ hxy (by rw [h]))
  · rw [abs_sub_comm]
    exact symm_type1_abs_sub_type3_ge hk m₂
  · exact min_le_abs_mul_diff hle₂ (Nat.cast_nonneg _) (fun h ↦ hxy (by rw [h]))
  · exact absurd rfl hxy

/-- Physical-unit (`d : ℝ`) minimal sensor spacing for the symmetric fourth-order shifted array.
-/
theorem scaleReal_fourthOrderShiftedArray_symm_spacing {k : ℕ} (hk : 2 ≤ k) (d : ℝ) {x y : ℝ}
    (hx : x ∈ scaleReal d (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ)))
    (hy : y ∈ scaleReal d (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ)))
    (hxy : x ≠ y) :
    ((k ^ 2 / 2 : ℕ) : ℝ) * |d| ≤ |x - y| := by
  rw [mem_scaleReal_iff] at hx hy
  rcases hx with ⟨a, ha, rfl⟩; rcases hy with ⟨b, hb, rfl⟩
  have hmin := hasMinSpacing_iff.mp (fourthOrderShiftedArray_symm_hasMinSpacing hk) a ha b hb
    (fun h ↦ hxy (by rw [h]))
  have hcast : (((k ^ 2 / 2 : ℕ) : ℤ) : ℝ) ≤ (|a - b| : ℝ) := by exact_mod_cast hmin
  calc ((k ^ 2 / 2 : ℕ) : ℝ) * |d| ≤ |(a : ℝ) - (b : ℝ)| * |d| :=
        mul_le_mul_of_nonneg_right hcast (abs_nonneg d)
    _ = |(a : ℝ) * d - (b : ℝ) * d| := by rw [← abs_mul]; congr 1; ring

/-- Sharpness of `k ^ 2 / 2` minimal spacing (and refutation of Table 1's `2(N/4 - 1/2)^2` claim,
`Coprime.tex:131`): the `n₂ = 0` sensor in `M₁₂` and `n₃ = k` sensor in `M₂₁` differ by
`k ^ 2 / 2`. -/
theorem fourthOrderShiftedArray_symm_spacing_sharp {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasMinSpacing (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ))
        (k ^ 2 / 2 + 1) := by
  intro hsp
  have hmem₁ : (((k ^ 2 - 1 : ℕ) : ℤ) / 2) * (k : ℤ) ^ 2 ∈
      fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) := by
    rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₂_def]
    refine Or.inl (Or.inl (Or.inr (mem_scaleInt_iff.mpr
      ⟨((k ^ 2 - 1 : ℕ) : ℤ) / 2, mem_shiftedNestedSubarray₂_iff.mpr
        ⟨0, Nat.zero_le k, by simp⟩, by ring⟩)))
  have hmem₂ : ((k : ℤ) ^ 2 - (k : ℤ) ^ 2 / 2) * ((k ^ 2 - 1 : ℕ) : ℤ) ∈
      fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ) := by
    rw [fourthOrderShiftedArray_def, fourthOrderSubarray₂₁_def]
    refine Or.inl (Or.inr (mem_scaleInt_iff.mpr
      ⟨(k : ℤ) ^ 2 - (k : ℤ) ^ 2 / 2, mem_shiftedNestedSubarray₁_iff.mpr
        ⟨k, le_rfl, by ring⟩, by ring⟩))
  have hk2_nat : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hsub1 : ((k ^ 2 - 1 : ℕ) : ℤ) = (k : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hk2_nat, Nat.cast_pow, Nat.cast_one]
  set h : ℤ := (k : ℤ) ^ 2 / 2
  have hcast : ((k ^ 2 / 2 : ℕ) : ℤ) = h := by push_cast; rfl
  have hdiff : ((k : ℤ) ^ 2 - h) * ((k ^ 2 - 1 : ℕ) : ℤ) -
      (((k ^ 2 - 1 : ℕ) : ℤ) / 2) * (k : ℤ) ^ 2 = ((k ^ 2 / 2 : ℕ) : ℤ) := by
    have hmod : (k : ℤ) ^ 2 % 2 = 0 ∨ (k : ℤ) ^ 2 % 2 = 1 := by omega
    rw [hcast, hsub1]
    rcases hmod with h0 | h1
    · have hsq : (k : ℤ) ^ 2 = 2 * h := by omega
      have hhalf : (2 * h - 1) / 2 = h - 1 := by omega
      rw [hsq, hhalf]; ring
    · have hsq : (k : ℤ) ^ 2 = 2 * h + 1 := by omega
      have hhalf : (2 * h + 1 - 1) / 2 = h := by omega
      rw [hsq, hhalf]; ring
  have hne : ((k : ℤ) ^ 2 - h) * ((k ^ 2 - 1 : ℕ) : ℤ) ≠
      (((k ^ 2 - 1 : ℕ) : ℤ) / 2) * (k : ℤ) ^ 2 := by
    intro heq
    rw [heq, sub_self] at hdiff
    have hk4 : 4 ≤ k ^ 2 := by nlinarith
    omega
  have hle := hasMinSpacing_iff.mp hsp _ hmem₂ _ hmem₁ hne
  rw [hdiff, abs_of_nonneg (Nat.cast_nonneg _)] at hle
  omega

/-- Table 1 (`Coprime.tex:131`) lists `2(N/4 - 1/2)^2` (`2 * k ^ 2`) as the minimal spacing, which
overstates the actual spacing `k ^ 2 / 2` for every `k ≥ 2`. -/
theorem fourthOrderShiftedArray_symm_not_two_sq_spacing {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasMinSpacing (fourthOrderShiftedArray k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ))
        (2 * k ^ 2) := by
  intro hsp
  apply fourthOrderShiftedArray_symm_spacing_sharp hk
  rw [hasMinSpacing_iff] at hsp ⊢
  intro x hx y hy hxy
  have hdiv : k ^ 2 / 2 ≤ k ^ 2 := Nat.div_le_self _ _
  have hk4 : 4 ≤ k ^ 2 := by nlinarith
  have hle : ((k ^ 2 / 2 + 1 : ℕ) : ℤ) ≤ ((2 * k ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : k ^ 2 / 2 + 1 ≤ 2 * k ^ 2)
  exact le_trans hle (hsp x hx y hy hxy)

/-- Exact sensor count `4 * k + 2` for the symmetric fourth-order shifted array when `k ≥ 3`. -/
theorem card_fourthOrderShiftedArrayFinset_symm {k : ℕ} (hk : 3 ≤ k) :
    (fourthOrderShiftedArrayFinset k k k k (k ^ 2 : ℤ) ((k ^ 2 - 1 : ℕ) : ℤ)).card =
      4 * k + 2 := by
  set M₁ : ℤ := (k : ℤ) ^ 2
  set M₂ : ℤ := ((k ^ 2 - 1 : ℕ) : ℤ)
  have hk2_nat : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
  have hk3 : (3 : ℤ) ≤ k := by exact_mod_cast hk
  have hM₁_pos : 0 < M₁ := by positivity
  have hM₂_eq : M₂ = (k : ℤ) ^ 2 - 1 := by
    dsimp [M₂]; rw [Nat.cast_sub hk2_nat, Nat.cast_pow, Nat.cast_one]
  have hM₂_pos : 0 < M₂ := by rw [hM₂_eq]; nlinarith
  let A₁ := (Finset.range (k + 1)).image fun n₁ : ℕ ↦ M₁ * ((n₁ : ℤ) * (k : ℤ) + M₂)
  let A₂ := (Finset.range (k + 1)).image fun n₂ : ℕ ↦ M₁ * ((n₂ : ℤ) + M₂ / 2)
  let B₁ := (Finset.range (k + 1)).image fun n₃ : ℕ ↦ M₂ * ((n₃ : ℤ) * (k : ℤ) + -(M₁ / 2))
  let B₂ := (Finset.range (k + 1)).image fun n₄ : ℕ ↦ M₂ * ((n₄ : ℤ) + -(M₁ / 2))
  have hcA₁ : A₁.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := mul_left_cancel₀ hM₁_pos.ne' h
      have : (a : ℤ) * (k : ℤ) = (b : ℤ) * (k : ℤ) := by linarith
      exact_mod_cast mul_right_cancel₀ (by positivity : (k : ℤ) ≠ 0) this), Finset.card_range]
  have hcA₂ : A₂.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := mul_left_cancel₀ hM₁_pos.ne' h
      omega), Finset.card_range]
  have hcB₁ : B₁.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := mul_left_cancel₀ hM₂_pos.ne' h
      have : (a : ℤ) * (k : ℤ) = (b : ℤ) * (k : ℤ) := by linarith
      exact_mod_cast mul_right_cancel₀ (by positivity : (k : ℤ) ≠ 0) this), Finset.card_range]
  have hcB₂ : B₂.card = k + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by
      have := mul_left_cancel₀ hM₂_pos.ne' h
      omega), Finset.card_range]
  have hdisjA : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    rintro _ ha₁ ha₂
    rcases Finset.mem_image.mp ha₁ with ⟨n₁, _, rfl⟩
    rcases Finset.mem_image.mp ha₂ with ⟨n₂, hn₂, heq⟩
    have h := mul_left_cancel₀ hM₁_pos.ne' heq
    rw [Finset.mem_range] at hn₂
    have hhalf : 2 * (M₂ / 2) ≤ M₂ := by omega
    nlinarith [hM₂_eq, show 0 ≤ (n₁ : ℤ) * (k : ℤ) from by positivity, hhalf]
  have hinterB : B₁ ∩ B₂ = {M₂ * (-(M₁ / 2)), M₂ * ((k : ℤ) + -(M₁ / 2))} := by
    ext z
    simp only [B₁, B₂, Finset.mem_inter, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨n₃, _, rfl⟩, ⟨n₄, hn₄, heq⟩⟩
      have h := mul_left_cancel₀ hM₂_pos.ne' heq
      have hmul : (n₃ : ℤ) * (k : ℤ) = (n₄ : ℤ) := by linarith
      rcases le_or_gt n₃ 1 with hn₃1 | hn₃2
      · interval_cases n₃
        · left; simp
        · right; simp
      · have hgt : (n₄ : ℤ) < (n₃ : ℤ) * (k : ℤ) := by nlinarith
        omega
    · rintro (rfl | rfl)
      · exact ⟨⟨0, Nat.zero_le k, by simp⟩, ⟨0, Nat.zero_le k, by simp⟩⟩
      · exact ⟨⟨1, by omega, by simp⟩, ⟨k, le_rfl, by simp⟩⟩
  have hcard_interB : (B₁ ∩ B₂).card = 2 := by
    rw [hinterB, Finset.card_pair]
    intro h
    have := mul_left_cancel₀ hM₂_pos.ne' h
    omega
  have hcB : (B₁ ∪ B₂).card = 2 * k := by
    have h := Finset.card_union_add_card_inter B₁ B₂
    rw [hcB₁, hcB₂, hcard_interB] at h
    omega
  have hdisjAB : Disjoint (A₁ ∪ A₂) (B₁ ∪ B₂) := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    have htype1 : ∃ m : ℤ, ((k ^ 2 - 1 : ℕ) : ℤ) / 2 ≤ m ∧ z = m * (k : ℤ) ^ 2 := by
      rcases Finset.mem_union.mp hza with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨n₁, _, rfl⟩
        refine ⟨(n₁ : ℤ) * k + M₂, ?_, by dsimp [M₁]; ring⟩
        have : (0 : ℤ) ≤ (n₁ : ℤ) * k := by positivity
        dsimp [M₂]; omega
      · rcases Finset.mem_image.mp h2 with ⟨n₂, _, rfl⟩
        exact ⟨(n₂ : ℤ) + M₂ / 2, by dsimp [M₂]; omega, by dsimp [M₁]; ring⟩
    have htype23 :
        (∃ r : ℤ, r ≤ ((k : ℤ) - 1) * (k : ℤ) - (k : ℤ) ^ 2 / 2 ∧
          z = r * ((k ^ 2 - 1 : ℕ) : ℤ)) ∨
        z = ((k : ℤ) ^ 2 - (k : ℤ) ^ 2 / 2) * ((k ^ 2 - 1 : ℕ) : ℤ) := by
      rcases Finset.mem_union.mp hzb with hb1 | hb2
      · rcases Finset.mem_image.mp hb1 with ⟨n₃, hn₃, rfl⟩
        rw [Finset.mem_range, Nat.lt_succ_iff] at hn₃
        by_cases hn₃k : n₃ = k
        · subst hn₃k; right; dsimp [M₁, M₂]; ring
        · left
          have hle : (n₃ : ℤ) ≤ (k : ℤ) - 1 := by omega
          have hmul : (n₃ : ℤ) * k ≤ ((k : ℤ) - 1) * k :=
            mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg k)
          exact ⟨(n₃ : ℤ) * k + -(M₁ / 2), by dsimp [M₁]; omega, by dsimp [M₂]; ring⟩
      · rcases Finset.mem_image.mp hb2 with ⟨n₄, hn₄, rfl⟩
        rw [Finset.mem_range, Nat.lt_succ_iff] at hn₄
        left
        have hkl : (k : ℤ) ≤ ((k : ℤ) - 1) * (k : ℤ) := by nlinarith
        exact ⟨(n₄ : ℤ) + -(M₁ / 2), by dsimp [M₁]; omega, by dsimp [M₂]; ring⟩
    have hgap : ((k ^ 2 / 2 : ℕ) : ℤ) ≤ 0 := by
      rcases htype1 with ⟨m, hm, hzm⟩
      rcases htype23 with ⟨r, hr, hzr⟩ | hzr
      · have hle := symm_type1_sub_type2_ge (by omega : 2 ≤ k) hm hr
        linarith
      · have hle := symm_type1_abs_sub_type3_ge (by omega : 2 ≤ k) m
        rw [← hzm, ← hzr, sub_self, abs_zero] at hle
        exact hle
    have hk9 : 9 ≤ k ^ 2 := by nlinarith
    have hpos : (1 : ℕ) ≤ k ^ 2 / 2 := by omega
    omega
  rw [fourthOrderShiftedArrayFinset_def]
  change (A₁ ∪ A₂ ∪ B₁ ∪ B₂).card = 4 * k + 2
  rw [Finset.union_assoc (A₁ ∪ A₂) B₁ B₂, Finset.card_union_of_disjoint hdisjAB,
    Finset.card_union_of_disjoint hdisjA, hcA₁, hcA₂, hcB]
  omega

/-- Concrete `k = 5` verification (`Coprime.tex:894`): `22` sensors. -/
theorem card_fourthOrderShiftedArray_5 :
    (fourthOrderShiftedArrayFinset 5 5 5 5 25 24).card = 22 := by
  simpa using card_fourthOrderShiftedArrayFinset_symm (k := 5) (by omega)

/-- Concrete `k = 5` verification (`Coprime.tex:894`): minimal sensor spacing is `12`. -/
theorem hasMinSpacing_fourthOrderShiftedArray_5 :
    HasMinSpacing (fourthOrderShiftedArray 5 5 5 5 25 24) 12 := by
  simpa using fourthOrderShiftedArray_symm_hasMinSpacing (k := 5) (by omega)

/-- Concrete `k = 5` refutation of Table 1's `2(N/4 - 1/2)^2 = 50` minimal spacing entry
(`Coprime.tex:131`). -/
theorem not_hasMinSpacing_fourthOrderShiftedArray_5_table1 :
    ¬ HasMinSpacing (fourthOrderShiftedArray 5 5 5 5 25 24) (2 * 5 ^ 2) := by
  simpa using fourthOrderShiftedArray_symm_not_two_sq_spacing (k := 5) (by omega)

/-- Concrete `k = 5` verification: consecutive lags `[-1500, 1500]` (`3001` DoF) are covered. -/
theorem fourthOrderShiftedArray_5_covers_Icc :
    ∀ μ ∈ Finset.Icc (-1500 : ℤ) 1500,
      μ ∈ symDiffSet 2 (fourthOrderShiftedArray 5 5 5 5 25 24) := by
  intro μ hμ
  rw [Finset.mem_Icc] at hμ
  have hmax : fourthOrderMaxLag (((5 : ℕ) : ℤ) ^ 2) ((5 ^ 2 - 1 : ℕ) : ℤ) = 1500 := by
    rw [fourthOrderMaxLag_def]
    norm_num
  have hcov := fourthOrderShiftedArray_symm_covers (k := 5) (by omega) μ
    (by rw [hmax]; exact hμ.1) (by rw [hmax]; exact hμ.2)
  have hnorm : ((5 : ℕ) : ℤ) ^ 2 = 25 ∧ ((5 ^ 2 - 1 : ℕ) : ℤ) = 24 := by norm_num
  rw [hnorm.1, hnorm.2] at hcov
  exact hcov

/-- The guaranteed consecutive lag interval `[-1500, 1500]` for `k = 5` has `3001` lags. -/
theorem card_Icc_neg_1500_1500 : (Finset.Icc (-1500 : ℤ) 1500).card = 3001 := by
  rw [Int.card_Icc]
  norm_num

/-- Exact maximal consecutive symmetric lag interval `[-1698, 1698]` (`3397` DoF) covered by
the literal Section 6.1 `k = 5` (`M₁ = 25, M₂ = 24`) fourth-order shifted array. -/
theorem fourthOrderShiftedArray_5_covers_3397 :
    (Finset.Icc (-1698 : ℤ) 1698).card = 3397 ∧
      ∀ μ ∈ Finset.Icc (-1698 : ℤ) 1698,
        μ ∈ symDiffSet 2 (fourthOrderShiftedArray 5 5 5 5 25 24) := by
  have hpos : ∀ μ : ℤ, 0 ≤ μ → μ ≤ 1698 →
      μ ∈ symDiffSet 2 (fourthOrderShiftedArray 5 5 5 5 25 24) := by
    intro μ h0 hhi
    by_cases h1500 : μ ≤ 1500
    · exact fourthOrderShiftedArray_5_covers_Icc μ (Finset.mem_Icc.mpr ⟨by omega, h1500⟩)
    · let y : ℤ := (-μ) % 25
      let x : ℤ := (μ - 24 * y) / 25
      have hy_lo : 0 ≤ y := Int.emod_nonneg (-μ) (by norm_num)
      have hy_hi : y ≤ 24 := by
        have hlt := Int.emod_lt_of_pos (-μ) (by norm_num : (0 : ℤ) < 25)
        omega
      have hdvd : (25 : ℤ) ∣ μ - 24 * y := ⟨-((-μ) / 25) - y, by
        have hdiv := Int.mul_ediv_add_emod (-μ) 25
        dsimp [y] at hdiv ⊢
        linarith⟩
      have hxy : 25 * x + 24 * y = μ := by
        have hm := Int.mul_ediv_cancel' hdvd
        dsimp [x]
        linarith
      have hx_lo : 36 ≤ x := by omega
      have hx_hi : x ≤ 67 := by omega
      by_cases hx66 : x ≤ 66
      · have hA : x ∈ shiftedNestedSubarray₁ 5 5 24 +
            shiftedNestedSubarray₂ 5 ((24 : ℤ) / 2) := by
          rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
          exact ⟨by omega, by omega⟩
        have hB : -y ∈ shiftedNestedSubarray₁ 5 5 (-((25 : ℤ) / 2)) +
            shiftedNestedSubarray₂ 5 (-((25 : ℤ) / 2)) := by
          rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
          exact ⟨by omega, by omega⟩
        rcases hA with ⟨u₁, hu₁, u₂, hu₂, hux⟩
        rcases hB with ⟨v₁, hv₁, v₂, hv₂, hvy⟩
        have ha₁ : 25 * u₁ ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₁_def]
          exact Or.inl (Or.inl (Or.inl (mem_scaleInt_iff.mpr ⟨u₁, hu₁, rfl⟩)))
        have ha₂ : 25 * u₂ ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₂_def]
          exact Or.inl (Or.inl (Or.inr (mem_scaleInt_iff.mpr ⟨u₂, hu₂, rfl⟩)))
        have hb₁ : 24 * v₁ ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₂₁_def]
          exact Or.inl (Or.inr (mem_scaleInt_iff.mpr ⟨v₁, hv₁, rfl⟩))
        have hb₂ : 24 * v₂ ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₂₂_def]
          exact Or.inr (mem_scaleInt_iff.mpr ⟨v₂, hv₂, rfl⟩)
        rw [mem_symDiffSet_iff]
        refine ⟨fun i ↦ if i = 0 then 25 * u₁ else 25 * u₂,
          fun i ↦ if i = 0 then 24 * v₁ else 24 * v₂,
          fun i ↦ by fin_cases i <;> [exact ha₁; exact ha₂],
          fun i ↦ by fin_cases i <;> [exact hb₁; exact hb₂], ?_⟩
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        dsimp at hux hvy
        linarith
      · have hx67 : x = 67 := by omega
        have hy0 : y = 0 := by omega
        have hμ1675 : μ = 1675 := by omega
        have h1100 : (1100 : ℤ) ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₁_def]
          exact Or.inl (Or.inl (Or.inl (mem_scaleInt_iff.mpr
            ⟨44, mem_shiftedNestedSubarray₁_iff.mpr ⟨4, by omega, by norm_num⟩, by norm_num⟩)))
        have h1225 : (1225 : ℤ) ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₁_def]
          exact Or.inl (Or.inl (Or.inl (mem_scaleInt_iff.mpr
            ⟨49, mem_shiftedNestedSubarray₁_iff.mpr ⟨5, le_rfl, by norm_num⟩, by norm_num⟩)))
        have h300 : (300 : ℤ) ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₂_def]
          exact Or.inl (Or.inl (Or.inr (mem_scaleInt_iff.mpr
            ⟨12, mem_shiftedNestedSubarray₂_iff.mpr ⟨0, by omega, by norm_num⟩, by norm_num⟩)))
        have h350 : (350 : ℤ) ∈ fourthOrderShiftedArray 5 5 5 5 25 24 := by
          rw [fourthOrderShiftedArray_def, fourthOrderSubarray₁₂_def]
          exact Or.inl (Or.inl (Or.inr (mem_scaleInt_iff.mpr
            ⟨14, mem_shiftedNestedSubarray₂_iff.mpr ⟨2, by omega, by norm_num⟩, by norm_num⟩)))
        rw [mem_symDiffSet_iff]
        refine ⟨fun i ↦ if i = 0 then 1100 else 1225,
          fun i ↦ if i = 0 then 300 else 350,
          fun i ↦ by fin_cases i <;> [exact h1100; exact h1225],
          fun i ↦ by fin_cases i <;> [exact h300; exact h350], ?_⟩
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        omega
  refine ⟨by rw [Int.card_Icc]; norm_num, fun μ hμ ↦ ?_⟩
  rw [Finset.mem_Icc] at hμ
  by_cases hμ0 : 0 ≤ μ
  · exact hpos μ hμ0 hμ.2
  · rw [← neg_mem_symDiffSet_iff]; exact hpos (-μ) (by omega) (by omega)

private def IsFourthOrder5GroupA (z : ℤ) : Prop :=
  ∃ x : ℤ, z = 25 * x ∧
    ((12 ≤ x ∧ x ≤ 17) ∨ x = 24 ∨ x = 29 ∨ x = 34 ∨ x = 39 ∨ x = 44 ∨ x = 49)

private def IsFourthOrder5GroupB (z : ℤ) : Prop :=
  ∃ y : ℤ, z = 24 * y ∧ ((-12 ≤ y ∧ y ≤ -7) ∨ y = -2 ∨ y = 3 ∨ y = 8 ∨ y = 13)

private lemma mem_fourthOrder_5_classify {z : ℤ}
    (hz : z ∈ fourthOrderShiftedArray 5 5 5 5 25 24) :
    IsFourthOrder5GroupA z ∨ IsFourthOrder5GroupB z := by
  rcases mem_fourthOrderShiftedArray_cases hz with
    ⟨n₁, hn₁, rfl⟩ | ⟨n₂, hn₂, rfl⟩ | ⟨n₃, hn₃, rfl⟩ | ⟨n₄, hn₄, rfl⟩
  · refine Or.inl ⟨(n₁ : ℤ) * 5 + 24, by ring, ?_⟩
    interval_cases n₁ <;> omega
  · refine Or.inl ⟨(n₂ : ℤ) + 12, by norm_num, Or.inl ⟨by omega, by omega⟩⟩
  · refine Or.inr ⟨(n₃ : ℤ) * 5 + -12, by norm_num, ?_⟩
    interval_cases n₃ <;> omega
  · refine Or.inr ⟨(n₄ : ℤ) + -12, by norm_num, Or.inl ⟨by omega, by omega⟩⟩

private lemma groupA_props {z : ℤ} (hz : IsFourthOrder5GroupA z) :
    z % 25 = 0 ∧ 300 ≤ z ∧ z ≤ 1225 ∧ z % 24 ≠ 19 ∧
      (z % 24 = 0 ∨ z % 24 = 1 ∨ z % 24 = 5 ∨ z % 24 = 10 ∨ z % 24 = 12 ∨ z % 24 = 13 ∨
        z % 24 = 14 ∨ z % 24 = 15 ∨ z % 24 = 16 ∨ z % 24 = 17 ∨ z % 24 = 20) ∧
      (z % 24 = 5 → z = 725) ∧ (z % 24 = 14 → z = 350) := by
  rcases hz with ⟨x, rfl, hx⟩
  rcases hx with ⟨hlo, hhi⟩ | rfl | rfl | rfl | rfl | rfl | rfl
  · interval_cases x <;> omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

private lemma groupB_props {z : ℤ} (hz : IsFourthOrder5GroupB z) :
    z % 24 = 0 ∧ -288 ≤ z ∧ z ≤ 312 ∧ z % 25 ≠ 1 := by
  rcases hz with ⟨y, rfl, hy⟩
  rcases hy with ⟨hlo, hhi⟩ | rfl | rfl | rfl | rfl
  · interval_cases y <;> omega
  · omega
  · omega
  · omega
  · omega

private lemma groupA_pair_mod24 {a b : ℤ} (ha : IsFourthOrder5GroupA a)
    (hb : IsFourthOrder5GroupA b) (hmod : (a + b) % 24 = 19) :
    a + b = 1075 := by
  obtain ⟨_, _, _, _, ha_r, ha5, ha14⟩ := groupA_props ha
  obtain ⟨_, _, _, _, hb_r, hb5, hb14⟩ := groupA_props hb
  rcases ha_r with h | h | h | h | h | h | h | h | h | h | h
  · have : b % 24 = 19 := by omega
    omega
  · have : b % 24 = 18 := by omega
    omega
  · have : b % 24 = 14 := by omega
    rw [ha5 h, hb14 this]; norm_num
  · have : b % 24 = 9 := by omega
    omega
  · have : b % 24 = 7 := by omega
    omega
  · have : b % 24 = 6 := by omega
    omega
  · have : b % 24 = 5 := by omega
    rw [ha14 h, hb5 this]; norm_num
  · have : b % 24 = 4 := by omega
    omega
  · have : b % 24 = 3 := by omega
    omega
  · have : b % 24 = 2 := by omega
    omega
  · have : b % 24 = 23 := by omega
    omega

private lemma group_bounds {z : ℤ}
    (hz : IsFourthOrder5GroupA z ∨ IsFourthOrder5GroupB z) : -288 ≤ z ∧ z ≤ 1225 := by
  rcases hz with ha | hb
  · obtain ⟨_, h1, h2, _⟩ := groupA_props ha; omega
  · obtain ⟨_, h1, h2, _⟩ := groupB_props hb; omega

private lemma mixed_pos_not_1699 {x y b₀ b₁ : ℤ} (hx : IsFourthOrder5GroupA x)
    (hy : IsFourthOrder5GroupB y) (hb₀ : IsFourthOrder5GroupA b₀ ∨ IsFourthOrder5GroupB b₀)
    (hb₁ : IsFourthOrder5GroupA b₁ ∨ IsFourthOrder5GroupB b₁)
    (heq : x + y - (b₀ + b₁) = 1699) : False := by
  obtain ⟨_, _, hxhi, hx19, _⟩ := groupA_props hx
  obtain ⟨hy24, _, hyhi, _⟩ := groupB_props hy
  rcases hb₀ with hA₀ | hB₀ <;> rcases hb₁ with hA₁ | hB₁
  · obtain ⟨_, h0lo, _⟩ := groupA_props hA₀
    obtain ⟨_, h1lo, _⟩ := groupA_props hA₁
    omega
  · obtain ⟨_, h0lo, _⟩ := groupA_props hA₀
    obtain ⟨_, h1lo, _⟩ := groupB_props hB₁
    omega
  · obtain ⟨_, h0lo, _⟩ := groupB_props hB₀
    obtain ⟨_, h1lo, _⟩ := groupA_props hA₁
    omega
  · obtain ⟨h024, _⟩ := groupB_props hB₀
    obtain ⟨h124, _⟩ := groupB_props hB₁
    omega

/-- Counterexample showing `3445` consecutive DoF (`[-1722, 1722]`) fails for the literal
Section 6.1 `k = 5` array (`Coprime.tex:894`): `1699 ∉ symDiffSet 2 ...`, so `3397`
(`[-1698, 1698]`) is its exact maximal consecutive symmetric lag range. -/
theorem not_mem_1699_fourthOrderShiftedArray_5 :
    (1699 : ℤ) ∉ symDiffSet 2 (fourthOrderShiftedArray 5 5 5 5 25 24) := by
  rw [mem_symDiffSet_iff]
  rintro ⟨a, b, ha, hb, hsum⟩
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hsum
  have ha0 := mem_fourthOrder_5_classify (ha 0)
  have ha1 := mem_fourthOrder_5_classify (ha 1)
  have hb0 := mem_fourthOrder_5_classify (hb 0)
  have hb1 := mem_fourthOrder_5_classify (hb 1)
  rcases ha0 with hA₀ | hB₀ <;> rcases ha1 with hA₁ | hB₁
  · rcases hb0 with hbA₀ | hbB₀ <;> rcases hb1 with hbA₁ | hbB₁
    · obtain ⟨ha₀25, _⟩ := groupA_props hA₀
      obtain ⟨ha₁25, _⟩ := groupA_props hA₁
      obtain ⟨hb₀25, _⟩ := groupA_props hbA₀
      obtain ⟨hb₁25, _⟩ := groupA_props hbA₁
      omega
    · obtain ⟨ha₀25, _⟩ := groupA_props hA₀
      obtain ⟨ha₁25, _⟩ := groupA_props hA₁
      obtain ⟨hb₀25, _⟩ := groupA_props hbA₀
      obtain ⟨_, _, _, hb₁_ne⟩ := groupB_props hbB₁
      omega
    · obtain ⟨ha₀25, _⟩ := groupA_props hA₀
      obtain ⟨ha₁25, _⟩ := groupA_props hA₁
      obtain ⟨_, _, _, hb₀_ne⟩ := groupB_props hbB₀
      obtain ⟨hb₁25, _⟩ := groupA_props hbA₁
      omega
    · obtain ⟨hb₀24, hb₀lo, _⟩ := groupB_props hbB₀
      obtain ⟨hb₁24, hb₁lo, _⟩ := groupB_props hbB₁
      have hsum_a := groupA_pair_mod24 hA₀ hA₁ (by omega)
      omega
  · exact mixed_pos_not_1699 hA₀ hB₁ hb0 hb1 hsum.symm
  · exact mixed_pos_not_1699 hA₁ hB₀ hb0 hb1 (by linarith)
  · obtain ⟨_, _, h0hi, _⟩ := groupB_props hB₀
    obtain ⟨_, _, h1hi, _⟩ := groupB_props hB₁
    obtain ⟨hb₀lo, _⟩ := group_bounds hb0
    obtain ⟨hb₁lo, _⟩ := group_bounds hb1
    omega

/-- Fig. 5 (`4_order_con.eps`, `4_order_tau.eps`) variant of the `k = 5` (`M₁ = 25, M₂ = 24`)
fourth-order shifted array using `-13 = -⌈M₁ / 2⌉` in `M₂₁, M₂₂` (equivalently shifting
`M₂₁, M₂₂` by `-24` relative to `fourthOrderShiftedArray 5 5 5 5 25 24`), realizing `22`
sensors, minimal spacing `12`, and `3445` consecutive DoF (`[-1722, 1722]`). -/
def fourthOrderShiftedArrayFig5_5 : Set ℤ :=
  fourthOrderSubarray₁₁ 5 5 25 24 ∪ fourthOrderSubarray₁₂ 5 25 24 ∪
    scaleInt 24 (shiftedNestedSubarray₁ 5 5 (-13)) ∪
    scaleInt 24 (shiftedNestedSubarray₂ 5 (-13))

/-- Finite sensor set realizing `fourthOrderShiftedArrayFig5_5`. -/
def fourthOrderShiftedFinsetFig5_5 : Finset ℤ :=
  ((Finset.range 6).image fun n₁ : ℕ ↦ (25 : ℤ) * ((n₁ : ℤ) * 5 + 24)) ∪
  ((Finset.range 6).image fun n₂ : ℕ ↦ (25 : ℤ) * ((n₂ : ℤ) + 12)) ∪
  ((Finset.range 6).image fun n₃ : ℕ ↦ (24 : ℤ) * ((n₃ : ℤ) * 5 - 13)) ∪
  ((Finset.range 6).image fun n₄ : ℕ ↦ (24 : ℤ) * ((n₄ : ℤ) - 13))

/-- Coercing `fourthOrderShiftedFinsetFig5_5` to `Set ℤ` yields `fourthOrderShiftedArrayFig5_5`. -/
@[simp]
theorem coe_fourthOrderShiftedFinsetFig5_5 :
    (fourthOrderShiftedFinsetFig5_5 : Set ℤ) = fourthOrderShiftedArrayFig5_5 := by
  ext x
  rw [Finset.mem_coe, fourthOrderShiftedFinsetFig5_5, fourthOrderShiftedArrayFig5_5,
    fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
    Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
    mem_shiftedNestedSubarray₂_iff]
  constructor
  · rintro (((⟨n₁, hn₁, rfl⟩ | ⟨n₂, hn₂, rfl⟩) | ⟨n₃, hn₃, rfl⟩) | ⟨n₄, hn₄, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨(n₁ : ℤ) * 5 + 24, ⟨n₁, hn₁, rfl⟩, by ring⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨(n₂ : ℤ) + 12, ⟨n₂, hn₂, by norm_num⟩, by ring⟩))
    · exact Or.inl (Or.inr ⟨(n₃ : ℤ) * 5 + -13, ⟨n₃, hn₃, rfl⟩, by ring⟩)
    · exact Or.inr ⟨(n₄ : ℤ) + -13, ⟨n₄, hn₄, rfl⟩, by ring⟩
  · rintro (((⟨_, ⟨n₁, hn₁, rfl⟩, rfl⟩ | ⟨_, ⟨n₂, hn₂, rfl⟩, rfl⟩) |
        ⟨_, ⟨n₃, hn₃, rfl⟩, rfl⟩) | ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨n₁, hn₁, by ring⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨n₂, hn₂, by norm_num⟩))
    · exact Or.inl (Or.inr ⟨n₃, hn₃, by ring⟩)
    · exact Or.inr ⟨n₄, hn₄, by ring⟩

/-- Exact sensor count `22` of the Fig. 5 `k = 5` ceiling-shift array. -/
theorem card_fourthOrderShiftedFinsetFig5_5 :
    fourthOrderShiftedFinsetFig5_5.card = 22 := by
  let A₁ := (Finset.range 6).image fun n₁ : ℕ ↦ (25 : ℤ) * ((n₁ : ℤ) * 5 + 24)
  let A₂ := (Finset.range 6).image fun n₂ : ℕ ↦ (25 : ℤ) * ((n₂ : ℤ) + 12)
  let B₁ := (Finset.range 6).image fun n₃ : ℕ ↦ (24 : ℤ) * ((n₃ : ℤ) * 5 - 13)
  let B₂ := (Finset.range 6).image fun n₄ : ℕ ↦ (24 : ℤ) * ((n₄ : ℤ) - 13)
  have hcA₁ : A₁.card = 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hcA₂ : A₂.card = 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hcB₁ : B₁.card = 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hcB₂ : B₂.card = 6 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]
  have hdisjA : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases Finset.mem_image.mp h1 with ⟨n₁, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨n₂, hn₂, heq⟩
    rw [Finset.mem_range] at hn₂
    omega
  have hinterB : B₁ ∩ B₂ = {-312, -192} := by
    ext z
    simp only [B₁, B₂, Finset.mem_inter, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨n₃, _, rfl⟩, ⟨n₄, hn₄, heq⟩⟩
      rcases le_or_gt n₃ 1 with hn | hn
      · interval_cases n₃ <;> [left; right] <;> omega
      · omega
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega, by norm_num⟩, ⟨0, by omega, by norm_num⟩⟩
      · exact ⟨⟨1, by omega, by norm_num⟩, ⟨5, by omega, by norm_num⟩⟩
  have hcard_interB : (B₁ ∩ B₂).card = 2 := by
    rw [hinterB, Finset.card_pair (by norm_num)]
  have hcB : (B₁ ∪ B₂).card = 10 := by
    have h := Finset.card_union_add_card_inter B₁ B₂
    rw [hcB₁, hcB₂, hcard_interB] at h
    omega
  have hdisjAB : Disjoint (A₁ ∪ A₂) (B₁ ∪ B₂) := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    have hzA : 300 ≤ z := by
      rcases Finset.mem_union.mp hza with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨n₁, _, rfl⟩; omega
      · rcases Finset.mem_image.mp h2 with ⟨n₂, _, rfl⟩; omega
    have hzB : z ≤ 288 := by
      rcases Finset.mem_union.mp hzb with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨n₃, hn₃, rfl⟩
        rw [Finset.mem_range] at hn₃; omega
      · rcases Finset.mem_image.mp h2 with ⟨n₄, hn₄, rfl⟩
        rw [Finset.mem_range] at hn₄; omega
    omega
  change (A₁ ∪ A₂ ∪ B₁ ∪ B₂).card = 22
  rw [Finset.union_assoc (A₁ ∪ A₂) B₁ B₂, Finset.card_union_of_disjoint hdisjAB,
    Finset.card_union_of_disjoint hdisjA, hcA₁, hcA₂, hcB]

private lemma mem_fig5_5_cases {z : ℤ} (hz : z ∈ fourthOrderShiftedArrayFig5_5) :
    ((∃ x : ℤ, z = 25 * x) ∧ 300 ≤ z) ∨ ((∃ y : ℤ, z = 24 * y) ∧ z ≤ 288) := by
  rw [fourthOrderShiftedArrayFig5_5, fourthOrderSubarray₁₁_def, fourthOrderSubarray₁₂_def] at hz
  simp only [Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
    mem_shiftedNestedSubarray₂_iff] at hz
  rcases hz with (((⟨_, ⟨n₁, _, rfl⟩, rfl⟩ | ⟨_, ⟨n₂, _, rfl⟩, rfl⟩) |
      ⟨_, ⟨n₃, hn₃, rfl⟩, rfl⟩) | ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩)
  · exact Or.inl ⟨⟨(n₁ : ℤ) * 5 + 24, by ring⟩, by omega⟩
  · exact Or.inl ⟨⟨(n₂ : ℤ) + (24 : ℤ) / 2, by ring⟩, by omega⟩
  · exact Or.inr ⟨⟨(n₃ : ℤ) * 5 + -13, by ring⟩, by omega⟩
  · exact Or.inr ⟨⟨(n₄ : ℤ) + -13, by ring⟩, by omega⟩

/-- Minimal sensor spacing `12` of the Fig. 5 `k = 5` ceiling-shift array (`300 - 288 = 12`). -/
theorem hasMinSpacing_fourthOrderShiftedArrayFig5_5 :
    HasMinSpacing fourthOrderShiftedArrayFig5_5 12 := by
  rw [hasMinSpacing_iff]
  intro x hx y hy hne
  rcases mem_fig5_5_cases hx with ⟨⟨mx, rfl⟩, hxlo⟩ | ⟨⟨mx, rfl⟩, hxhi⟩ <;>
    rcases mem_fig5_5_cases hy with ⟨⟨my, rfl⟩, hylo⟩ | ⟨⟨my, rfl⟩, hyhi⟩
  · have hne' : mx ≠ my := fun h ↦ hne (by rw [h])
    have h1 : 1 ≤ |mx - my| := Int.one_le_abs (sub_ne_zero.mpr hne')
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 25)]
    push_cast
    nlinarith
  · rw [abs_of_nonneg (by omega)]
    push_cast
    omega
  · rw [abs_of_neg (by omega)]
    push_cast
    omega
  · have hne' : mx ≠ my := fun h ↦ hne (by rw [h])
    have h1 : 1 ≤ |mx - my| := Int.one_le_abs (sub_ne_zero.mpr hne')
    rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 24)]
    push_cast
    nlinarith

/-- Exact `3445` consecutive DoF (`[-1722, 1722]`) achieved by the Fig. 5 `k = 5` ceiling-shift
array (`Coprime.tex:894`, Fig. 5 `4_order_{con,tau}.eps.png`). -/
theorem fourthOrderShiftedArrayFig5_5_covers_3445 :
    (Finset.Icc (-1722 : ℤ) 1722).card = 3445 ∧
      ∀ μ ∈ Finset.Icc (-1722 : ℤ) 1722,
        μ ∈ symDiffSet 2 fourthOrderShiftedArrayFig5_5 := by
  have hm₁₁ : ∀ a ∈ fourthOrderSubarray₁₁ 5 5 25 24, a ∈ fourthOrderShiftedArrayFig5_5 :=
    fun a ha ↦ Or.inl (Or.inl (Or.inl ha))
  have hm₁₂ : ∀ a ∈ fourthOrderSubarray₁₂ 5 25 24, a ∈ fourthOrderShiftedArrayFig5_5 :=
    fun a ha ↦ Or.inl (Or.inl (Or.inr ha))
  have hm₂₁ : ∀ a ∈ scaleInt 24 (shiftedNestedSubarray₁ 5 5 (-13)),
      a ∈ fourthOrderShiftedArrayFig5_5 := fun a ha ↦ Or.inl (Or.inr ha)
  have hm₂₂ : ∀ a ∈ scaleInt 24 (shiftedNestedSubarray₂ 5 (-13)),
      a ∈ fourthOrderShiftedArrayFig5_5 := fun a ha ↦ Or.inr ha
  have hrect : ∀ x y : ℤ, -12 ≤ x → x ≤ 12 → 0 ≤ y → y ≤ 76 →
      x * 25 + y * 24 ∈ symDiffSet 2 fourthOrderShiftedArrayFig5_5 := by
    intro x y hxlo hxhi hylo hyhi
    rw [mem_symDiffSet_iff]
    by_cases hy1 : y ≤ 25
    · have hA : x + 24 ∈ shiftedNestedSubarray₁ 5 5 24 -
          shiftedNestedSubarray₂ 5 ((24 : ℤ) / 2) := by
        rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]; exact ⟨by omega, by omega⟩
      have hB : y - 25 ∈ shiftedNestedSubarray₂ 5 (-13) - shiftedNestedSubarray₁ 5 5 (-13) := by
        rw [shiftedNestedSubarray₂_sub_shiftedNestedSubarray₁]; exact ⟨by omega, by omega⟩
      rcases hA with ⟨u₁, hu₁, u₂, hu₂, hux⟩
      rcases hB with ⟨v₁, hv₁, v₂, hv₂, hvy⟩
      refine ⟨fun i ↦ if i = 0 then 25 * u₁ else 24 * v₁,
        fun i ↦ if i = 0 then 25 * u₂ else 24 * v₂,
        fun i ↦ by
          fin_cases i
          · exact hm₁₁ _ (by rw [fourthOrderSubarray₁₁_def, mem_scaleInt_iff]; exact ⟨u₁, hu₁, rfl⟩)
          · exact hm₂₂ _ (mem_scaleInt_iff.mpr ⟨v₁, hv₁, rfl⟩),
        fun i ↦ by
          fin_cases i
          · exact hm₁₂ _ (by rw [fourthOrderSubarray₁₂_def, mem_scaleInt_iff]; exact ⟨u₂, hu₂, rfl⟩)
          · exact hm₂₁ _ (mem_scaleInt_iff.mpr ⟨v₂, hv₂, rfl⟩), ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      dsimp at hux hvy
      linarith
    · by_cases hy2 : y ≤ 50
      · have hA : x + 24 ∈ shiftedNestedSubarray₁ 5 5 24 -
            shiftedNestedSubarray₂ 5 ((24 : ℤ) / 2) := by
          rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]; exact ⟨by omega, by omega⟩
        have hB : y - 25 ∈ shiftedNestedSubarray₁ 5 5 (-13) -
            shiftedNestedSubarray₂ 5 (-13) := by
          rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]; exact ⟨by omega, by omega⟩
        rcases hA with ⟨u₁, hu₁, u₂, hu₂, hux⟩
        rcases hB with ⟨v₁, hv₁, v₂, hv₂, hvy⟩
        refine ⟨fun i ↦ if i = 0 then 25 * u₁ else 24 * v₁,
          fun i ↦ if i = 0 then 25 * u₂ else 24 * v₂,
          fun i ↦ by
            fin_cases i
            · exact hm₁₁ _
                (by rw [fourthOrderSubarray₁₁_def, mem_scaleInt_iff]; exact ⟨u₁, hu₁, rfl⟩)
            · exact hm₂₁ _ (mem_scaleInt_iff.mpr ⟨v₁, hv₁, rfl⟩),
          fun i ↦ by
            fin_cases i
            · exact hm₁₂ _
                (by rw [fourthOrderSubarray₁₂_def, mem_scaleInt_iff]; exact ⟨u₂, hu₂, rfl⟩)
            · exact hm₂₂ _ (mem_scaleInt_iff.mpr ⟨v₂, hv₂, rfl⟩), ?_⟩
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        dsimp at hux hvy
        linarith
      · have hA : x + 48 ∈ shiftedNestedSubarray₁ 5 5 24 +
            shiftedNestedSubarray₂ 5 ((24 : ℤ) / 2) := by
          rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]; exact ⟨by omega, by omega⟩
        have hB : 50 - y ∈ shiftedNestedSubarray₁ 5 5 (-13) +
            shiftedNestedSubarray₂ 5 (-13) := by
          rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]; exact ⟨by omega, by omega⟩
        rcases hA with ⟨u₁, hu₁, u₂, hu₂, hux⟩
        rcases hB with ⟨v₁, hv₁, v₂, hv₂, hvy⟩
        refine ⟨fun i ↦ if i = 0 then 25 * u₁ else 25 * u₂,
          fun i ↦ if i = 0 then 24 * v₁ else 24 * v₂,
          fun i ↦ by
            fin_cases i
            · exact hm₁₁ _
                (by rw [fourthOrderSubarray₁₁_def, mem_scaleInt_iff]; exact ⟨u₁, hu₁, rfl⟩)
            · exact hm₁₂ _
                (by rw [fourthOrderSubarray₁₂_def, mem_scaleInt_iff]; exact ⟨u₂, hu₂, rfl⟩),
          fun i ↦ by
            fin_cases i
            · exact hm₂₁ _ (mem_scaleInt_iff.mpr ⟨v₁, hv₁, rfl⟩)
            · exact hm₂₂ _ (mem_scaleInt_iff.mpr ⟨v₂, hv₂, rfl⟩), ?_⟩
        simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
        dsimp at hux hvy
        linarith
  have hpos : ∀ μ : ℤ, 0 ≤ μ → μ ≤ 1722 → μ ∈ symDiffSet 2 fourthOrderShiftedArrayFig5_5 := by
    intro μ h0 hhi
    by_cases h1548 : μ ≤ 1548
    · exact coprime_rect_cover_of_even (M₁ := 25) (M₂ := 24) (Y := 76)
        (by norm_num) (by norm_num) (by decide) (by norm_num) (by norm_num)
        (symDiffSet 2 fourthOrderShiftedArrayFig5_5)
        (fun z hz ↦ neg_mem_symDiffSet_iff.mpr hz)
        (fun x y hxlo hxhi hylo hyhi ↦ hrect x y hxlo hxhi hylo (by exact_mod_cast hyhi))
        μ (by rw [abs_of_nonneg h0]; omega)
    · let y₀ : ℤ := (-μ) % 25
      let x₀ : ℤ := (μ - 24 * y₀) / 25
      have hy₀_lo : 0 ≤ y₀ := Int.emod_nonneg (-μ) (by norm_num)
      have hy₀_hi : y₀ ≤ 24 := by
        have hlt := Int.emod_lt_of_pos (-μ) (by norm_num : (0 : ℤ) < 25)
        omega
      have hdvd : (25 : ℤ) ∣ μ - 24 * y₀ := ⟨-((-μ) / 25) - y₀, by
        have hdiv := Int.mul_ediv_add_emod (-μ) 25
        dsimp [y₀] at hdiv ⊢
        linarith⟩
      have hxy₀ : 25 * x₀ + 24 * y₀ = μ := by
        have hm := Int.mul_ediv_cancel' hdvd
        dsimp [x₀]
        linarith
      let X : ℤ := if x₀ ≤ 66 then x₀ else x₀ - 24
      let Y : ℤ := if x₀ ≤ 66 then y₀ else y₀ + 25
      have hXY : 25 * X + 24 * Y = μ := by
        dsimp [X, Y]; split_ifs <;> linear_combination hxy₀
      have hX_lo : 36 ≤ X := by dsimp [X]; split_ifs <;> omega
      have hX_hi : X ≤ 66 := by dsimp [X]; split_ifs <;> omega
      have hY_lo : -4 ≤ Y := by dsimp [Y]; split_ifs <;> omega
      have hY_hi : Y ≤ 26 := by dsimp [Y]; split_ifs <;> omega
      have hA : X ∈ shiftedNestedSubarray₁ 5 5 24 +
          shiftedNestedSubarray₂ 5 ((24 : ℤ) / 2) := by
        rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]; exact ⟨hX_lo, hX_hi⟩
      have hB : -Y ∈ shiftedNestedSubarray₁ 5 5 (-13) + shiftedNestedSubarray₂ 5 (-13) := by
        rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]; exact ⟨by omega, by omega⟩
      rcases hA with ⟨u₁, hu₁, u₂, hu₂, hux⟩
      rcases hB with ⟨v₁, hv₁, v₂, hv₂, hvy⟩
      rw [mem_symDiffSet_iff]
      refine ⟨fun i ↦ if i = 0 then 25 * u₁ else 25 * u₂,
        fun i ↦ if i = 0 then 24 * v₁ else 24 * v₂,
        fun i ↦ by
          fin_cases i
          · exact hm₁₁ _
              (by rw [fourthOrderSubarray₁₁_def, mem_scaleInt_iff]; exact ⟨u₁, hu₁, rfl⟩)
          · exact hm₁₂ _
              (by rw [fourthOrderSubarray₁₂_def, mem_scaleInt_iff]; exact ⟨u₂, hu₂, rfl⟩),
        fun i ↦ by
          fin_cases i
          · exact hm₂₁ _ (mem_scaleInt_iff.mpr ⟨v₁, hv₁, rfl⟩)
          · exact hm₂₂ _ (mem_scaleInt_iff.mpr ⟨v₂, hv₂, rfl⟩), ?_⟩
      simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      dsimp at hux hvy
      linarith
  refine ⟨by rw [Int.card_Icc]; norm_num, fun μ hμ ↦ ?_⟩
  rw [Finset.mem_Icc] at hμ
  by_cases hμ0 : 0 ≤ μ
  · exact hpos μ hμ0 hμ.2
  · rw [← neg_mem_symDiffSet_iff]; exact hpos (-μ) (by omega) (by omega)

end Papers.arxiv_2108_10425
