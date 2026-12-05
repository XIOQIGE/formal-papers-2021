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
# Sixth-Order Shifted Co-Array Construction and Coverage

Formalization of Section 6.2 and the sixth-order array evaluations of Section 8.2 and Table 1 from
`arXiv:2108.10425v1` (*On the Foundation of Sparse Sensing (Part II): Diophantine Sampling and
Array Configuration* by Hanshen Xiao, Beining Zhou, and Guoqiang Xiao):

- `sixthOrderShiftedFinset`, `coe_sixthOrderShiftedFinset`: finite sensor set.
- `sixthOrderShiftedArray_literal_counterexample` (`(2, 3, 4, 1, 1, 2)`, misses `173`),
  `sixthOrderShiftedArray_literal_counterexample_137` (`(2, 3, 4, 2, 1, 1)`, misses `137`), and
  `sixthOrderShiftedArray_eq_counterexample` (`(2, 2, 2, 2, 2, 2)`, `51 < 121`): counterexamples
  to the literal hypotheses and set equality.
- `sixthOrderShiftedArray_rect_cover`, `sixthOrderShiftedArray_covers_Icc`,
  `scaleReal_sixthOrderShiftedArray_covers_Icc`, `sixthOrderMaxLag_le_prod_bound`: sharp repaired
  sixth-order lag coverage over `[-sixthOrderMaxLag M₁ M₂, sixthOrderMaxLag M₁ M₂]`.
- `coprime_cube_pred`, `sixthOrderShiftedArray_symm_hasMinSpacing`,
  `sixthOrderShiftedArray_symm_spacing_sharp`, `sixthOrderShiftedArray_symm_covers`,
  `card_sixthOrderShiftedFinset_symm`, and `k = 5` (`36` sensors, spacing `124`, `263501` and
  extended `271497` DoF).

## Source correspondence & discrepancies (`Coprime.tex`)

- Table 1 (`Coprime.tex:132`), Sec. 6.2 (`Coprime.tex:671-778`), Sec. 8.2 (`Coprime.tex:894`).
- `Coprime.tex:673` swaps `M₁ ≤ N₁ N₂ N₃` and `M₂ < N₄ N₅ N₆`; repaired bounds `M₂ ≤ N₁ N₂ N₃`
  and `M₁ ≤ N₄ N₅ N₆` yield `⊇` coverage. `Coprime.tex:723, 733` assume even parities; odd
  parities shift by `1` while still covering the bands. `Coprime.tex:132` lists minimal spacing
  `(N / 6 - 1)^3` vs exact `(N / 6 - 1)^3 - 1 = k^3 - 1`.
-/

public section

namespace Papers.arxiv_2108_10425

open scoped Pointwise

/-! ### Finite sensor set and signed combination helpers -/

/-- Finite sensor set of the sixth-order shifted array. -/
def sixthOrderShiftedFinset (N₁ N₂ N₃ N₄ N₅ N₆ : ℕ) (M₁ M₂ : ℤ) : Finset ℤ :=
  ((Finset.range (N₁ + 1)).image fun n₁ : ℕ ↦ M₁ * ((n₁ : ℤ) * ((N₂ : ℤ) * (N₃ : ℤ)))) ∪
    ((Finset.range (N₂ + 1)).image fun n₂ : ℕ ↦ M₁ * ((n₂ : ℤ) * (N₃ : ℤ) + M₂)) ∪
    ((Finset.range (N₃ + 1)).image fun n₃ : ℕ ↦ M₁ * ((n₃ : ℤ) + (3 * M₂) / 2)) ∪
    ((Finset.range (N₄ + 1)).image fun n₄ : ℕ ↦
      M₂ * ((n₄ : ℤ) * ((N₅ : ℤ) * (N₆ : ℤ)) - (5 * M₁) / 2)) ∪
    ((Finset.range (N₅ + 1)).image fun n₅ : ℕ ↦ M₂ * ((n₅ : ℤ) * (N₆ : ℤ) - (7 * M₁) / 2)) ∪
    ((Finset.range (N₆ + 1)).image fun n₆ : ℕ ↦ M₂ * ((n₆ : ℤ) - 5 * M₁))

/-- Definitional unfolding lemma for `sixthOrderShiftedFinset`. -/
theorem sixthOrderShiftedFinset_def (N₁ N₂ N₃ N₄ N₅ N₆ : ℕ) (M₁ M₂ : ℤ) :
    sixthOrderShiftedFinset N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ =
      ((Finset.range (N₁ + 1)).image fun n₁ : ℕ ↦ M₁ * ((n₁ : ℤ) * ((N₂ : ℤ) * (N₃ : ℤ)))) ∪
        ((Finset.range (N₂ + 1)).image fun n₂ : ℕ ↦ M₁ * ((n₂ : ℤ) * (N₃ : ℤ) + M₂)) ∪
        ((Finset.range (N₃ + 1)).image fun n₃ : ℕ ↦ M₁ * ((n₃ : ℤ) + (3 * M₂) / 2)) ∪
        ((Finset.range (N₄ + 1)).image fun n₄ : ℕ ↦
          M₂ * ((n₄ : ℤ) * ((N₅ : ℤ) * (N₆ : ℤ)) - (5 * M₁) / 2)) ∪
        ((Finset.range (N₅ + 1)).image fun n₅ : ℕ ↦
          M₂ * ((n₅ : ℤ) * (N₆ : ℤ) - (7 * M₁) / 2)) ∪
        ((Finset.range (N₆ + 1)).image fun n₆ : ℕ ↦ M₂ * ((n₆ : ℤ) - 5 * M₁)) := by
  rfl

/-- Membership characterization for `sixthOrderShiftedFinset`. -/
@[simp]
theorem mem_sixthOrderShiftedFinset_iff {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {M₁ M₂ x : ℤ} :
    x ∈ sixthOrderShiftedFinset N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ ↔
      (∃ n₁ : ℕ, n₁ ≤ N₁ ∧ M₁ * ((n₁ : ℤ) * ((N₂ : ℤ) * (N₃ : ℤ))) = x) ∨
      (∃ n₂ : ℕ, n₂ ≤ N₂ ∧ M₁ * ((n₂ : ℤ) * (N₃ : ℤ) + M₂) = x) ∨
      (∃ n₃ : ℕ, n₃ ≤ N₃ ∧ M₁ * ((n₃ : ℤ) + (3 * M₂) / 2) = x) ∨
      (∃ n₄ : ℕ, n₄ ≤ N₄ ∧ M₂ * ((n₄ : ℤ) * ((N₅ : ℤ) * (N₆ : ℤ)) - (5 * M₁) / 2) = x) ∨
      (∃ n₅ : ℕ, n₅ ≤ N₅ ∧ M₂ * ((n₅ : ℤ) * (N₆ : ℤ) - (7 * M₁) / 2) = x) ∨
      (∃ n₆ : ℕ, n₆ ≤ N₆ ∧ M₂ * ((n₆ : ℤ) - 5 * M₁) = x) := by
  simp [sixthOrderShiftedFinset_def]

/-- Coercion of `sixthOrderShiftedFinset` to `Set ℤ` equals `sixthOrderShiftedArray`. -/
@[simp]
theorem coe_sixthOrderShiftedFinset (N₁ N₂ N₃ N₄ N₅ N₆ : ℕ) (M₁ M₂ : ℤ) :
    (sixthOrderShiftedFinset N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ : Set ℤ) =
      sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ := by
  ext x
  rw [Finset.mem_coe, mem_sixthOrderShiftedFinset_iff, sixthOrderShiftedArray_def,
    sixthOrderSubarray₁₁_def, sixthOrderSubarray₁₂_def, sixthOrderSubarray₁₃_def,
    sixthOrderSubarray₂₁_def, sixthOrderSubarray₂₂_def, sixthOrderSubarray₂₃_def]
  simp only [Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
    mem_shiftedNestedSubarray₂_iff, Nat.cast_mul, add_zero, sub_eq_add_neg, or_assoc]
  constructor
  · rintro (h | h | h | h | h | h) <;> rcases h with ⟨n, hn, rfl⟩
    · exact Or.inl ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨_, ⟨n, hn, rfl⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, ⟨n, hn, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ⟨n, hn, rfl⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, ⟨n, hn, rfl⟩, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, ⟨n, hn, rfl⟩, rfl⟩))))
  · rintro (h | h | h | h | h | h) <;> rcases h with ⟨_, ⟨n, hn, rfl⟩, rfl⟩
    · exact Or.inl ⟨n, hn, rfl⟩
    · exact Or.inr (Or.inl ⟨n, hn, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨n, hn, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨n, hn, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, hn, rfl⟩))))

private lemma Icc_set_eq {a b c d : ℤ} (hac : a = c) (hbd : b = d) :
    {z : ℤ | a ≤ z ∧ z ≤ b} = {z : ℤ | c ≤ z ∧ z ≤ d} := by
  rw [hac, hbd]

private lemma neg_Icc_set {a b c d : ℤ} (hac : -b = c) (hbd : -a = d) :
    -{z : ℤ | a ≤ z ∧ z ≤ b} = {z : ℤ | c ≤ z ∧ z ≤ d} := by
  ext z; simp only [Set.mem_neg, Set.mem_ofPred_eq]; omega

private lemma mem_symDiffSet3_of_signed {S : Set ℤ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℤ}
    (ha₀ : a₀ ∈ S) (ha₁ : a₁ ∈ S) (ha₂ : a₂ ∈ S)
    (hb₀ : b₀ ∈ S) (hb₁ : b₁ ∈ S) (hb₂ : b₂ ∈ S) :
    (a₀ + a₁ + a₂) - (b₀ + b₁ + b₂) ∈ symDiffSet 3 S := by
  rw [mem_symDiffSet_iff]
  refine ⟨![a₀, a₁, a₂], ![b₀, b₁, b₂], fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · fin_cases i <;> assumption
  · fin_cases i <;> assumption
  · simp [Fin.sum_univ_three]

private lemma mem_symDiffSet3_of_parts {S : Set ℤ} {u v : ℤ}
    (hu : ∃ a₁ ∈ S, ∃ a₂ ∈ S, ∃ b₁ ∈ S, a₁ + a₂ - b₁ = u)
    (hv : ∃ a₃ ∈ S, ∃ b₂ ∈ S, ∃ b₃ ∈ S, a₃ - b₂ - b₃ = v) :
    u + v ∈ symDiffSet 3 S := by
  rcases hu with ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, rfl⟩
  rcases hv with ⟨a₃, ha₃, b₂, hb₂, b₃, hb₃, rfl⟩
  rw [show (a₁ + a₂ - b₁) + (a₃ - b₂ - b₃) = (a₁ + a₂ + a₃) - (b₁ + b₂ + b₃) by ring]
  exact mem_symDiffSet3_of_signed ha₁ ha₂ ha₃ hb₁ hb₂ hb₃

private lemma mem_sixthOrder_sub₁₁ {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {M₁ M₂ u : ℤ}
    (hu : u ∈ shiftedNestedSubarray₁ N₁ (N₂ * N₃) 0) :
    M₁ * u ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₁₁_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inl <| mul_mem_scaleInt hu

private lemma mem_sixthOrder_sub₁₂ {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {M₁ M₂ u : ℤ}
    (hu : u ∈ shiftedNestedSubarray₁ N₂ N₃ M₂) :
    M₁ * u ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₁₂_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inl <| Or.inr <| mul_mem_scaleInt hu

private lemma mem_sixthOrder_sub₁₃ {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {M₁ M₂ u : ℤ}
    (hu : u ∈ shiftedNestedSubarray₂ N₃ ((3 * M₂) / 2)) :
    M₁ * u ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₁₃_def]
  exact Or.inl <| Or.inl <| Or.inl <| Or.inr <| mul_mem_scaleInt hu

private lemma mem_sixthOrder_sub₂₁ {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {M₁ M₂ u : ℤ}
    (hu : u ∈ shiftedNestedSubarray₁ N₄ (N₅ * N₆) (-((5 * M₁) / 2))) :
    M₂ * u ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₂₁_def]
  exact Or.inl <| Or.inl <| Or.inr <| mul_mem_scaleInt hu

private lemma mem_sixthOrder_sub₂₂ {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {M₁ M₂ u : ℤ}
    (hu : u ∈ shiftedNestedSubarray₁ N₅ N₆ (-((7 * M₁) / 2))) :
    M₂ * u ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₂₂_def]
  exact Or.inl <| Or.inr <| mul_mem_scaleInt hu

private lemma mem_sixthOrder_sub₂₃ {N₁ N₂ N₃ N₄ N₅ N₆ : ℕ} {M₁ M₂ u : ℤ}
    (hu : u ∈ shiftedNestedSubarray₂ N₆ (-(5 * M₁))) :
    M₂ * u ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₂₃_def]
  exact Or.inr <| mul_mem_scaleInt hu

/-! ### Case-1 counterexamples under literal stated hypotheses -/

private lemma sixthOrder_2_3_4_classify {N₄ N₅ N₆ : ℕ} {x : ℤ}
    (hx : x ∈ sixthOrderShiftedArray 2 3 4 N₄ N₅ N₆ 24 1) :
    (∃ k : ℤ, x = 24 * k ∧ 0 ≤ k) ∨ x ∈ sixthOrderSubarray₂₁ N₄ N₅ N₆ 24 1 ∨
      x ∈ sixthOrderSubarray₂₂ N₅ N₆ 24 1 ∨ x ∈ sixthOrderSubarray₂₃ N₆ 24 1 := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₁₁_def, sixthOrderSubarray₁₂_def,
    sixthOrderSubarray₁₃_def] at hx
  rcases hx with (((((h | h) | h) | h) | h) | h)
  · simp only [mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff] at h
    rcases h with ⟨_, ⟨n₁, _, rfl⟩, rfl⟩; exact Or.inl ⟨_, rfl, by omega⟩
  · simp only [mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff] at h
    rcases h with ⟨_, ⟨n₂, _, rfl⟩, rfl⟩; exact Or.inl ⟨_, rfl, by omega⟩
  · simp only [mem_scaleInt_iff, mem_shiftedNestedSubarray₂_iff] at h
    rcases h with ⟨_, ⟨n₃, _, rfl⟩, rfl⟩; exact Or.inl ⟨_, rfl, by omega⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma sum3_sub_sum3_mod12 {a₀ a₁ a₂ b₀ b₁ b₂ t : ℤ}
    (ha₀ : 0 ≤ a₀ % 12 ∧ a₀ % 12 ≤ 2) (ha₁ : 0 ≤ a₁ % 12 ∧ a₁ % 12 ≤ 2)
    (ha₂ : 0 ≤ a₂ % 12 ∧ a₂ % 12 ≤ 2) (hb₀ : 0 ≤ b₀ % 12 ∧ b₀ % 12 ≤ 2)
    (hb₁ : 0 ≤ b₁ % 12 ∧ b₁ % 12 ≤ 2) (hb₂ : 0 ≤ b₂ % 12 ∧ b₂ % 12 ≤ 2)
    (ht : t % 12 = 5) (heq : a₀ + a₁ + a₂ - (b₀ + b₁ + b₂) = t) :
    a₀ % 12 + a₁ % 12 + a₂ % 12 = 5 ∨ a₀ % 12 + a₁ % 12 + a₂ % 12 = 6 := by
  have hm : ((a₀ % 12 + a₁ % 12 + a₂ % 12) - (b₀ % 12 + b₁ % 12 + b₂ % 12) - 5) % 12 = 0 := by
    have h0 := Int.mul_ediv_add_emod a₀ 12
    have h1 := Int.mul_ediv_add_emod a₁ 12
    have h2 := Int.mul_ediv_add_emod a₂ 12
    have g0 := Int.mul_ediv_add_emod b₀ 12
    have g1 := Int.mul_ediv_add_emod b₁ 12
    have g2 := Int.mul_ediv_add_emod b₂ 12
    have ht0 := Int.mul_ediv_add_emod t 12
    have hd : (a₀ % 12 + a₁ % 12 + a₂ % 12) - (b₀ % 12 + b₁ % 12 + b₂ % 12) - 5 =
        12 * (t / 12 - a₀ / 12 - a₁ / 12 - a₂ / 12 + b₀ / 12 + b₁ / 12 + b₂ / 12) := by linarith
    rw [hd, Int.mul_emod_right]
  set sa := a₀ % 12 + a₁ % 12 + a₂ % 12; set sb := b₀ % 12 + b₁ % 12 + b₂ % 12
  omega

private lemma sixthOrder_2_3_4_1_1_2_props {x : ℤ}
    (hx : x ∈ sixthOrderShiftedArray 2 3 4 1 1 2 24 1) :
    -120 ≤ x ∧ (0 ≤ x % 12 ∧ x % 12 ≤ 2) ∧ (x % 12 = 1 → x = -119) ∧
      (x % 12 = 2 → x = -58 ∨ x ≤ -82) ∧ (x ≤ -107 → x ≤ -118) := by
  rcases sixthOrder_2_3_4_classify hx with ⟨k, rfl, hk⟩ | h2
  · have h12 : (24 * k) % 12 = 0 := by omega
    exact ⟨by omega, ⟨by omega, by omega⟩, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have hfin : x = -120 ∨ x = -119 ∨ x = -118 ∨ x = -84 ∨ x = -82 ∨ x = -60 ∨ x = -58 := by
      rw [sixthOrderSubarray₂₁_def, sixthOrderSubarray₂₂_def, sixthOrderSubarray₂₃_def] at h2
      simp only [mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff, mem_shiftedNestedSubarray₂_iff]
        at h2
      rcases h2 with ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩ | ⟨_, ⟨n₅, hn₅, rfl⟩, rfl⟩ |
          ⟨_, ⟨n₆, hn₆, rfl⟩, rfl⟩ <;> interval_cases ‹ℕ› <;> omega
    rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Counterexample under the literal stated hypotheses `Nat.Coprime M₁ M₂`, `M₁ ≤ N₁ N₂ N₃`, and
`M₂ < N₄ N₅ N₆`: at `(2, 3, 4, 1, 1, 2)` with `M₁ = 24, M₂ = 1`, `sixthOrderMaxLag 24 1 = 204`,
yet `173` (which lies in `[-204, 204]`) is not in `symDiffSet 3`. (Note `137` does lie in
`symDiffSet 3` for `(2, 3, 4, 1, 1, 2)` via `(-82) + (-82) + (-58) - (-119 - 120 - 120)`.) -/
theorem sixthOrderShiftedArray_literal_counterexample :
    Nat.Coprime 24 1 ∧ 24 ≤ 2 * 3 * 4 ∧ 1 < 1 * 1 * 2 ∧ sixthOrderMaxLag 24 1 = 204 ∧
      (173 : ℤ) ∉ symDiffSet 3 (sixthOrderShiftedArray 2 3 4 1 1 2 24 1) := by
  refine ⟨by decide, by decide, by decide, by rw [sixthOrderMaxLag_def]; norm_num, ?_⟩
  rw [mem_symDiffSet_iff]
  rintro ⟨a, b, ha, hb, heq⟩
  simp only [Fin.sum_univ_three] at heq
  obtain ⟨ha0_lo, ha0_m, ha0_1, ha0_2, _⟩ := sixthOrder_2_3_4_1_1_2_props (ha 0)
  obtain ⟨ha1_lo, ha1_m, ha1_1, ha1_2, _⟩ := sixthOrder_2_3_4_1_1_2_props (ha 1)
  obtain ⟨ha2_lo, ha2_m, ha2_1, ha2_2, _⟩ := sixthOrder_2_3_4_1_1_2_props (ha 2)
  obtain ⟨hb0_lo, hb0_m, _, _, hb0_hi⟩ := sixthOrder_2_3_4_1_1_2_props (hb 0)
  obtain ⟨hb1_lo, hb1_m, _, _, hb1_hi⟩ := sixthOrder_2_3_4_1_1_2_props (hb 1)
  obtain ⟨hb2_lo, hb2_m, _, _, hb2_hi⟩ := sixthOrder_2_3_4_1_1_2_props (hb 2)
  have hle58 : ∀ {y : ℤ}, y = -58 ∨ y ≤ -82 → y ≤ -58 := by rintro y (rfl | h) <;> omega
  rcases sum3_sub_sum3_mod12 ha0_m ha1_m ha2_m hb0_m hb1_m hb2_m
      (by norm_num) heq.symm with h5 | h6
  · set r₀ := a 0 % 12; set r₁ := a 1 % 12; set r₂ := a 2 % 12
    have hsplit : (r₀ = 1 ∧ r₁ = 2 ∧ r₂ = 2) ∨ (r₀ = 2 ∧ r₁ = 1 ∧ r₂ = 2) ∨
        (r₀ = 2 ∧ r₁ = 2 ∧ r₂ = 1) := by omega
    rcases hsplit with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
    · have := ha0_1 r0; have := hle58 (ha1_2 r1); have := hle58 (ha2_2 r2); linarith
    · have := ha1_1 r1; have := hle58 (ha0_2 r0); have := hle58 (ha2_2 r2); linarith
    · have := ha2_1 r2; have := hle58 (ha0_2 r0); have := hle58 (ha1_2 r1); linarith
  · set r₀ := a 0 % 12; set r₁ := a 1 % 12; set r₂ := a 2 % 12
    have hr : r₀ = 2 ∧ r₁ = 2 ∧ r₂ = 2 := by omega
    rcases ha0_2 hr.1 with ha0e | ha0b <;> rcases ha1_2 hr.2.1 with ha1e | ha1b <;>
      rcases ha2_2 hr.2.2 with ha2e | ha2b
    · have := hb0_hi (by linarith); have := hb1_hi (by linarith); have := hb2_hi (by linarith)
      linarith
    all_goals linarith

private lemma sixthOrder_2_3_4_2_1_1_props {x : ℤ}
    (hx : x ∈ sixthOrderShiftedArray 2 3 4 2 1 1 24 1) :
    -120 ≤ x ∧ (0 ≤ x % 12 ∧ x % 12 ≤ 2) ∧ (x % 12 = 2 → x = -58) ∧
      (x % 12 = 1 → x = -119 ∨ x = -83 ∨ x = -59) ∧
      (x ≤ -71 → 0 ≤ (x + 120) % 36 ∧ (x + 120) % 36 ≤ 1) := by
  rcases sixthOrder_2_3_4_classify hx with ⟨k, rfl, hk⟩ | h2
  · have h12 : (24 * k) % 12 = 0 := by omega
    exact ⟨by omega, ⟨by omega, by omega⟩, fun h ↦ by omega, fun h ↦ by omega, fun h ↦ by omega⟩
  · have hfin : x = -120 ∨ x = -119 ∨ x = -84 ∨ x = -83 ∨ x = -60 ∨ x = -59 ∨ x = -58 := by
      rw [sixthOrderSubarray₂₁_def, sixthOrderSubarray₂₂_def, sixthOrderSubarray₂₃_def] at h2
      simp only [mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff, mem_shiftedNestedSubarray₂_iff]
        at h2
      rcases h2 with ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩ | ⟨_, ⟨n₅, hn₅, rfl⟩, rfl⟩ |
          ⟨_, ⟨n₆, hn₆, rfl⟩, rfl⟩ <;> interval_cases ‹ℕ› <;> omega
    rcases hfin with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma mod36_sum3_contradiction {b₀ b₁ b₂ s : ℤ}
    (hb₀ : 0 ≤ (b₀ + 120) % 36 ∧ (b₀ + 120) % 36 ≤ 1)
    (hb₁ : 0 ≤ (b₁ + 120) % 36 ∧ (b₁ + 120) % 36 ≤ 1)
    (hb₂ : 0 ≤ (b₂ + 120) % 36 ∧ (b₂ + 120) % 36 ≤ 1)
    (hs : s = -336 ∨ s = -312 ∨ s = -311) (hsum : b₀ + b₁ + b₂ = s) : False := by
  have h0 := Int.mul_ediv_add_emod (b₀ + 120) 36
  have h1 := Int.mul_ediv_add_emod (b₁ + 120) 36
  have h2 := Int.mul_ediv_add_emod (b₂ + 120) 36
  set t₀ := (b₀ + 120) % 36; set t₁ := (b₁ + 120) % 36; set t₂ := (b₂ + 120) % 36
  set q := (b₀ + 120) / 36 + (b₁ + 120) / 36 + (b₂ + 120) / 36
  have hq : s + 360 = 36 * q + (t₀ + t₁ + t₂) := by linarith
  rcases hs with rfl | rfl | rfl <;> omega

/-- Variant literal-hypothesis counterexample at `(2, 3, 4, 2, 1, 1)` with `M₁ = 24, M₂ = 1`,
showing lag `137` is missed from `symDiffSet 3`. -/
theorem sixthOrderShiftedArray_literal_counterexample_137 :
    Nat.Coprime 24 1 ∧ 24 ≤ 2 * 3 * 4 ∧ 1 < 2 * 1 * 1 ∧ sixthOrderMaxLag 24 1 = 204 ∧
      (137 : ℤ) ∉ symDiffSet 3 (sixthOrderShiftedArray 2 3 4 2 1 1 24 1) := by
  refine ⟨by decide, by decide, by decide, by rw [sixthOrderMaxLag_def]; norm_num, ?_⟩
  rw [mem_symDiffSet_iff]
  rintro ⟨a, b, ha, hb, heq⟩
  simp only [Fin.sum_univ_three] at heq
  obtain ⟨_, ha0_m, ha0_2, ha0_1, _⟩ := sixthOrder_2_3_4_2_1_1_props (ha 0)
  obtain ⟨_, ha1_m, ha1_2, ha1_1, _⟩ := sixthOrder_2_3_4_2_1_1_props (ha 1)
  obtain ⟨_, ha2_m, ha2_2, ha2_1, _⟩ := sixthOrder_2_3_4_2_1_1_props (ha 2)
  obtain ⟨hb0_lo, hb0_m, _, _, hb0_hi⟩ := sixthOrder_2_3_4_2_1_1_props (hb 0)
  obtain ⟨hb1_lo, hb1_m, _, _, hb1_hi⟩ := sixthOrder_2_3_4_2_1_1_props (hb 1)
  obtain ⟨hb2_lo, hb2_m, _, _, hb2_hi⟩ := sixthOrder_2_3_4_2_1_1_props (hb 2)
  have hsum_b : b 0 + b 1 + b 2 = -336 ∨ b 0 + b 1 + b 2 = -312 ∨ b 0 + b 1 + b 2 = -311 := by
    rcases sum3_sub_sum3_mod12 ha0_m ha1_m ha2_m hb0_m hb1_m hb2_m
        (by norm_num) heq.symm with h5 | h6
    · set r₀ := a 0 % 12; set r₁ := a 1 % 12; set r₂ := a 2 % 12
      have hsplit : (r₀ = 1 ∧ r₁ = 2 ∧ r₂ = 2) ∨ (r₀ = 2 ∧ r₁ = 1 ∧ r₂ = 2) ∨
          (r₀ = 2 ∧ r₁ = 2 ∧ r₂ = 1) := by omega
      rcases hsplit with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
      · have := ha1_2 r1; have := ha2_2 r2
        rcases ha0_1 r0 with h | h | h <;> [linarith; exact Or.inl (by linarith);
          exact Or.inr (Or.inl (by linarith))]
      · have := ha0_2 r0; have := ha2_2 r2
        rcases ha1_1 r1 with h | h | h <;> [linarith; exact Or.inl (by linarith);
          exact Or.inr (Or.inl (by linarith))]
      · have := ha0_2 r0; have := ha1_2 r1
        rcases ha2_1 r2 with h | h | h <;> [linarith; exact Or.inl (by linarith);
          exact Or.inr (Or.inl (by linarith))]
    · set r₀ := a 0 % 12; set r₁ := a 1 % 12; set r₂ := a 2 % 12
      have hr : r₀ = 2 ∧ r₁ = 2 ∧ r₂ = 2 := by omega
      have := ha0_2 hr.1; have := ha1_2 hr.2.1; have := ha2_2 hr.2.2
      exact Or.inr (Or.inr (by linarith))
  have hble : b 0 ≤ -71 ∧ b 1 ≤ -71 ∧ b 2 ≤ -71 := by
    rcases hsum_b with h | h | h <;> exact ⟨by linarith, by linarith, by linarith⟩
  exact mod36_sum3_contradiction (hb0_hi hble.1) (hb1_hi hble.2.1) (hb2_hi hble.2.2)
    hsum_b rfl

/-- Counterexample refuting literal set equality `=`: at `(2, 2, 2, 2, 2, 2)` with
`M₁ = 3, M₂ = 2`, `sixthOrderMaxLag 3 2 = 51`, while `121` lies in `symDiffSet 3`. -/
theorem sixthOrderShiftedArray_eq_counterexample :
    Nat.Coprime 3 2 ∧ 2 ≤ 2 * 2 * 2 ∧ 3 ≤ 2 * 2 * 2 ∧ sixthOrderMaxLag 3 2 = 51 ∧
      (121 : ℤ) ∈ symDiffSet 3 (sixthOrderShiftedArray 2 2 2 2 2 2 3 2) ∧
      symDiffSet 3 (sixthOrderShiftedArray 2 2 2 2 2 2 3 2) ≠
        {μ : ℤ | -sixthOrderMaxLag 3 2 ≤ μ ∧ μ ≤ sixthOrderMaxLag 3 2} := by
  have h121 : (121 : ℤ) ∈ symDiffSet 3 (sixthOrderShiftedArray 2 2 2 2 2 2 3 2) := by
    have hmem : ∀ s ∈ ({24, 18, 15, -14, -20, -30} : Finset ℤ),
        s ∈ sixthOrderShiftedArray 2 2 2 2 2 2 3 2 := fun s hs ↦ by
      rw [← coe_sixthOrderShiftedFinset, Finset.mem_coe, mem_sixthOrderShiftedFinset_iff]
      revert s hs; decide
    rw [show (121 : ℤ) = (24 + 18 + 15) - (-14 + -20 + -30) by norm_num]
    exact mem_symDiffSet3_of_signed
      (hmem 24 (by decide)) (hmem 18 (by decide)) (hmem 15 (by decide))
      (hmem (-14) (by decide)) (hmem (-20) (by decide)) (hmem (-30) (by decide))
  refine ⟨by decide, by decide, by decide, by rw [sixthOrderMaxLag_def]; norm_num, h121, ?_⟩
  intro heq; rw [heq] at h121; simp only [Set.mem_ofPred_eq, sixthOrderMaxLag_def] at h121; omega

/-! ### Intermediate signed subarray intervals and rectangle covering -/

private lemma group1_signed_mem {N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ : ℕ}
    (hA : M₂ ≤ N₁ * N₂ * N₃) {x : ℤ} (hxlo : -((M₂ : ℤ) / 2) ≤ x) (hxhi : x ≤ (M₂ : ℤ) / 2) :
    (∃ a₁ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ a₂ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₁ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          a₁ + a₂ - b₁ = x * (M₁ : ℤ)) ∧
    (∃ a₁ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ a₂ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₁ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          a₁ + a₂ - b₁ = (x + (M₂ : ℤ)) * (M₁ : ℤ)) ∧
    (∃ a₁ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ a₂ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₁ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          a₁ + a₂ - b₁ = (x + 2 * (M₂ : ℤ)) * (M₁ : ℤ)) := by
  let A₁₁ := shiftedNestedSubarray₁ N₁ (N₂ * N₃) 0
  let A₁₂ := shiftedNestedSubarray₁ N₂ N₃ (M₂ : ℤ)
  let A₁₃ := shiftedNestedSubarray₂ N₃ ((3 * (M₂ : ℤ)) / 2)
  have hA_int : (M₂ : ℤ) ≤ (N₁ : ℤ) * ((N₂ : ℤ) * (N₃ : ℤ)) := by
    exact_mod_cast (by simpa [mul_assoc] using hA : M₂ ≤ N₁ * (N₂ * N₃))
  have hK₁_pos : (0 : ℤ) ≤ (N₂ : ℤ) * (N₃ : ℤ) := by positivity
  have h12_sub : A₁₂ - A₁₃ =
      {μ : ℤ | -(N₃ : ℤ) - (M₂ : ℤ) / 2 ≤ μ ∧ μ ≤ (N₂ : ℤ) * (N₃ : ℤ) - (M₂ : ℤ) / 2} := by
    dsimp [A₁₂, A₁₃]; rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
    exact Icc_set_eq (by omega) (by omega)
  have h12_add : A₁₂ + A₁₃ = {μ : ℤ | (5 * (M₂ : ℤ)) / 2 ≤ μ ∧
      μ ≤ (N₂ : ℤ) * (N₃ : ℤ) + (N₃ : ℤ) + (5 * (M₂ : ℤ)) / 2} := by
    dsimp [A₁₂, A₁₃]; rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
    exact Icc_set_eq (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · have hxz : x ∈ A₁₁ + (A₁₂ - A₁₃) := by
      dsimp [A₁₁]; rw [h12_sub, shiftedNestedSubarray₁_add_int_Icc _ _ _ _ _
        (by rw [Nat.cast_mul]; omega), Nat.cast_mul]
      exact ⟨by omega, by omega⟩
    rcases hxz with ⟨u₁, hu₁, v, ⟨u₂, hu₂, u₃, hu₃, rfl⟩, heqv⟩
    exact ⟨(M₁ : ℤ) * u₁, mem_sixthOrder_sub₁₁ hu₁, (M₁ : ℤ) * u₂, mem_sixthOrder_sub₁₂ hu₂,
      (M₁ : ℤ) * u₃, mem_sixthOrder_sub₁₃ hu₃, by linear_combination (M₁ : ℤ) * heqv⟩
  · have hneg : -(A₁₂ - A₁₃) = {ν : ℤ | -((N₂ : ℤ) * (N₃ : ℤ)) + (M₂ : ℤ) / 2 ≤ ν ∧
        ν ≤ (N₃ : ℤ) + (M₂ : ℤ) / 2} := h12_sub ▸ neg_Icc_set (by omega) (by omega)
    have hxz : x + (M₂ : ℤ) ∈ A₁₁ + (-(A₁₂ - A₁₃)) := by
      dsimp [A₁₁]; rw [hneg, shiftedNestedSubarray₁_add_int_Icc _ _ _ _ _
        (by rw [Nat.cast_mul]; omega), Nat.cast_mul]
      exact ⟨by omega, by omega⟩
    rcases hxz with ⟨u₁, hu₁, v, hv, heqv⟩
    rw [Set.mem_neg] at hv; rcases hv with ⟨u₂, hu₂, u₃, hu₃, hvu⟩
    exact ⟨(M₁ : ℤ) * u₁, mem_sixthOrder_sub₁₁ hu₁, (M₁ : ℤ) * u₃, mem_sixthOrder_sub₁₃ hu₃,
      (M₁ : ℤ) * u₂, mem_sixthOrder_sub₁₂ hu₂,
      by linear_combination (M₁ : ℤ) * heqv - (M₁ : ℤ) * hvu⟩
  · have hneg : -(A₁₂ + A₁₃) = {ν : ℤ | -((N₂ : ℤ) * (N₃ : ℤ) + (N₃ : ℤ) +
        (5 * (M₂ : ℤ)) / 2) ≤ ν ∧ ν ≤ -((5 * (M₂ : ℤ)) / 2)} :=
      h12_add ▸ neg_Icc_set (by omega) (by omega)
    have hxz : -(x + 2 * (M₂ : ℤ)) ∈ A₁₁ + (-(A₁₂ + A₁₃)) := by
      dsimp [A₁₁]; rw [hneg, shiftedNestedSubarray₁_add_int_Icc _ _ _ _ _
        (by rw [Nat.cast_mul]; omega), Nat.cast_mul]
      exact ⟨by omega, by omega⟩
    rcases hxz with ⟨u₁, hu₁, v, hv, heqv⟩
    rw [Set.mem_neg] at hv; rcases hv with ⟨u₂, hu₂, u₃, hu₃, hvu⟩
    exact ⟨(M₁ : ℤ) * u₂, mem_sixthOrder_sub₁₂ hu₂, (M₁ : ℤ) * u₃, mem_sixthOrder_sub₁₃ hu₃,
      (M₁ : ℤ) * u₁, mem_sixthOrder_sub₁₁ hu₁,
      by linear_combination (M₁ : ℤ) * hvu - (M₁ : ℤ) * heqv⟩

private lemma group2_signed_mem {N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hB : M₁ ≤ N₄ * N₅ * N₆) :
    (∀ y : ℤ, 0 ≤ y → y ≤ (M₁ : ℤ) →
      ∃ a₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₂ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          a₃ - b₂ - b₃ = y * (M₂ : ℤ)) ∧
    (∀ y : ℤ, 3 * (M₁ : ℤ) ≤ y → y ≤ 4 * (M₁ : ℤ) →
      ∃ a₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₂ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          a₃ - b₂ - b₃ = y * (M₂ : ℤ)) ∧
    (∀ y : ℤ, 6 * (M₁ : ℤ) ≤ y → y ≤ 7 * (M₁ : ℤ) →
      ∃ a₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₂ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
        ∃ b₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          a₃ - b₂ - b₃ = y * (M₂ : ℤ)) := by
  have hN₆_pos : 1 ≤ N₆ := by
    by_contra h; have h0 : N₆ = 0 := by omega
    rw [h0, mul_zero] at hB; omega
  let A₂₁ := shiftedNestedSubarray₁ N₄ (N₅ * N₆) (-((5 * (M₁ : ℤ)) / 2))
  let A₂₂ := shiftedNestedSubarray₁ N₅ N₆ (-((7 * (M₁ : ℤ)) / 2))
  let A₂₃ := shiftedNestedSubarray₂ N₆ (-(5 * (M₁ : ℤ)))
  have hB_int : (M₁ : ℤ) ≤ (N₄ : ℤ) * ((N₅ : ℤ) * (N₆ : ℤ)) := by
    exact_mod_cast (by simpa [mul_assoc] using hB : M₁ ≤ N₄ * (N₅ * N₆))
  have hK₂_pos : (0 : ℤ) ≤ (N₅ : ℤ) * (N₆ : ℤ) := by positivity
  have hN₆ : (1 : ℤ) ≤ (N₆ : ℤ) := Nat.cast_le.mpr hN₆_pos
  have h23_sub : A₂₂ - A₂₃ =
      {μ : ℤ | -(N₆ : ℤ) - (7 * (M₁ : ℤ)) / 2 + 5 * (M₁ : ℤ) ≤ μ ∧
        μ ≤ (N₅ : ℤ) * (N₆ : ℤ) - (7 * (M₁ : ℤ)) / 2 + 5 * (M₁ : ℤ)} := by
    dsimp [A₂₂, A₂₃]; rw [shiftedNestedSubarray₁_sub_shiftedNestedSubarray₂]
    exact Icc_set_eq (by omega) (by omega)
  have h23_add : A₂₂ + A₂₃ = {μ : ℤ | -((7 * (M₁ : ℤ)) / 2) - 5 * (M₁ : ℤ) ≤ μ ∧
      μ ≤ (N₅ : ℤ) * (N₆ : ℤ) + (N₆ : ℤ) - (7 * (M₁ : ℤ)) / 2 - 5 * (M₁ : ℤ)} := by
    dsimp [A₂₂, A₂₃]; rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
    exact Icc_set_eq (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro y hy0 hy1
    have hyz : -y ∈ A₂₁ + (A₂₂ - A₂₃) := by
      dsimp [A₂₁]; rw [h23_sub, shiftedNestedSubarray₁_add_int_Icc _ _ _ _ _
        (by rw [Nat.cast_mul]; omega), Nat.cast_mul]
      exact ⟨by omega, by omega⟩
    rcases hyz with ⟨u₁, hu₁, v, ⟨u₂, hu₂, u₃, hu₃, rfl⟩, heqv⟩
    exact ⟨(M₂ : ℤ) * u₃, mem_sixthOrder_sub₂₃ hu₃, (M₂ : ℤ) * u₁, mem_sixthOrder_sub₂₁ hu₁,
      (M₂ : ℤ) * u₂, mem_sixthOrder_sub₂₂ hu₂, by linear_combination -(M₂ : ℤ) * heqv⟩
  · intro y hy3 hy4
    have hneg : -(A₂₂ - A₂₃) = {ν : ℤ | -((N₅ : ℤ) * (N₆ : ℤ)) + (7 * (M₁ : ℤ)) / 2 -
        5 * (M₁ : ℤ) ≤ ν ∧ ν ≤ (N₆ : ℤ) + (7 * (M₁ : ℤ)) / 2 - 5 * (M₁ : ℤ)} :=
      h23_sub ▸ neg_Icc_set (by omega) (by omega)
    have hyz : -y ∈ A₂₁ + (-(A₂₂ - A₂₃)) := by
      dsimp [A₂₁]; rw [hneg, shiftedNestedSubarray₁_add_int_Icc _ _ _ _ _
        (by rw [Nat.cast_mul]; omega), Nat.cast_mul]
      exact ⟨by omega, by omega⟩
    rcases hyz with ⟨u₁, hu₁, v, hv, heqv⟩
    rw [Set.mem_neg] at hv; rcases hv with ⟨u₂, hu₂, u₃, hu₃, hvu⟩
    exact ⟨(M₂ : ℤ) * u₂, mem_sixthOrder_sub₂₂ hu₂, (M₂ : ℤ) * u₁, mem_sixthOrder_sub₂₁ hu₁,
      (M₂ : ℤ) * u₃, mem_sixthOrder_sub₂₃ hu₃,
      by linear_combination (M₂ : ℤ) * hvu - (M₂ : ℤ) * heqv⟩
  · intro y hy6 hy7
    have hneg : -(A₂₂ + A₂₃) = {ν : ℤ | -((N₅ : ℤ) * (N₆ : ℤ)) - (N₆ : ℤ) +
        (7 * (M₁ : ℤ)) / 2 + 5 * (M₁ : ℤ) ≤ ν ∧ ν ≤ (7 * (M₁ : ℤ)) / 2 + 5 * (M₁ : ℤ)} :=
      h23_add ▸ neg_Icc_set (by omega) (by omega)
    have hyz : y ∈ A₂₁ + (-(A₂₂ + A₂₃)) := by
      dsimp [A₂₁]; rw [hneg, shiftedNestedSubarray₁_add_int_Icc _ _ _ _ _
        (by rw [Nat.cast_mul]; omega), Nat.cast_mul]
      exact ⟨by omega, by omega⟩
    rcases hyz with ⟨u₁, hu₁, v, hv, heqv⟩
    rw [Set.mem_neg] at hv; rcases hv with ⟨u₂, hu₂, u₃, hu₃, hvu⟩
    exact ⟨(M₂ : ℤ) * u₁, mem_sixthOrder_sub₂₁ hu₁, (M₂ : ℤ) * u₂, mem_sixthOrder_sub₂₂ hu₂,
      (M₂ : ℤ) * u₃, mem_sixthOrder_sub₂₃ hu₃,
      by linear_combination (M₂ : ℤ) * heqv - (M₂ : ℤ) * hvu⟩

/-- Under `1 ≤ M₁`, `M₂ ≤ N₁ * N₂ * N₃`, and `M₁ ≤ N₄ * N₅ * N₆`, the nine combinations `Sᵢ - Sⱼ`
cover every integer linear combination `x * M₁ + y * M₂` in the rectangle
`[-(M₂ / 2), M₂ / 2] × [0, 9 * M₁]`. -/
theorem sixthOrderShiftedArray_rect_cover {N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hA : M₂ ≤ N₁ * N₂ * N₃) (hB : M₁ ≤ N₄ * N₅ * N₆)
    (x y : ℤ) (hxlo : -((M₂ : ℤ) / 2) ≤ x) (hxhi : x ≤ (M₂ : ℤ) / 2)
    (hylo : 0 ≤ y) (hyhi : y ≤ 9 * (M₁ : ℤ)) :
    x * (M₁ : ℤ) + y * (M₂ : ℤ) ∈
      symDiffSet 3 (sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ)) := by
  obtain ⟨hg1₀, hg1₁, hg1₂⟩ := group1_signed_mem (N₄ := N₄) (N₅ := N₅) (N₆ := N₆)
    (M₁ := M₁) hA hxlo hxhi
  obtain ⟨hg2₀, hg2₁, hg2₂⟩ := group2_signed_mem (N₁ := N₁) (N₂ := N₂) (N₃ := N₃) hM₁ hB
  have hstrip : ∀ {j : ℤ}, j * (M₁ : ℤ) ≤ y → y ≤ (j + 3) * (M₁ : ℤ) →
      (∀ z : ℤ, j * (M₁ : ℤ) ≤ z → z ≤ (j + 1) * (M₁ : ℤ) →
        ∃ a₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          ∃ b₂ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
          ∃ b₃ ∈ sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ),
            a₃ - b₂ - b₃ = z * (M₂ : ℤ)) →
      x * (M₁ : ℤ) + y * (M₂ : ℤ) ∈
        symDiffSet 3 (sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ)) := by
    intro j hjlo hjhi hband
    by_cases h1 : y ≤ (j + 1) * (M₁ : ℤ)
    · exact mem_symDiffSet3_of_parts hg1₀ (hband y hjlo h1)
    · by_cases h2 : y ≤ (j + 2) * (M₁ : ℤ)
      · rw [show x * (M₁ : ℤ) + y * (M₂ : ℤ) =
          (x + (M₂ : ℤ)) * (M₁ : ℤ) + (y - (M₁ : ℤ)) * (M₂ : ℤ) by ring]
        exact mem_symDiffSet3_of_parts hg1₁ (hband (y - (M₁ : ℤ)) (by nlinarith) (by nlinarith))
      · rw [show x * (M₁ : ℤ) + y * (M₂ : ℤ) =
          (x + 2 * (M₂ : ℤ)) * (M₁ : ℤ) + (y - 2 * (M₁ : ℤ)) * (M₂ : ℤ) by ring]
        exact mem_symDiffSet3_of_parts hg1₂
          (hband (y - 2 * (M₁ : ℤ)) (by nlinarith) (by nlinarith))
  by_cases hy3 : y ≤ 3 * (M₁ : ℤ)
  · exact hstrip (j := 0) (by simpa using hylo) (by simpa using hy3)
      (fun z h1 h2 ↦ hg2₀ z (by simpa using h1) (by simpa using h2))
  · by_cases hy6 : y ≤ 6 * (M₁ : ℤ)
    · exact hstrip (j := 3) (by omega) (by simpa using hy6)
        (fun z h1 h2 ↦ hg2₁ z h1 (by simpa using h2))
    · exact hstrip (j := 6) (by omega) (by linarith)
        (fun z h1 h2 ↦ hg2₂ z h1 (by simpa using h2))

/-! ### Sharp repaired sixth-order lag coverage theorems -/

/-- Sharp repaired sixth-order consecutive lag coverage theorem: under `1 ≤ M₁, M₂`,
`Nat.Coprime M₁ M₂`, `M₂ ≤ N₁ * N₂ * N₃`, and `M₁ ≤ N₄ * N₅ * N₆`, every lag in
`[-sixthOrderMaxLag M₁ M₂, sixthOrderMaxLag M₁ M₂]` lies in `symDiffSet 3`. -/
theorem sixthOrderShiftedArray_covers_Icc {N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hcop : Nat.Coprime M₁ M₂)
    (hA : M₂ ≤ N₁ * N₂ * N₃) (hB : M₁ ≤ N₄ * N₅ * N₆) :
    ∀ μ : ℤ, -sixthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ μ →
      μ ≤ sixthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) →
      μ ∈ symDiffSet 3 (sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ)) := by
  intro μ hlo hhi
  have hbound : sixthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤
      (((9 * M₁ : ℕ) : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ) - 1 := by
    rw [sixthOrderMaxLag_def]
    have hM₁Z : (1 : ℤ) ≤ (M₁ : ℤ) := Nat.cast_le.mpr hM₁
    have hM₂Z : (1 : ℤ) ≤ (M₂ : ℤ) := Nat.cast_le.mpr hM₂
    have hmul : 2 * (((M₂ : ℤ) / 2) * (M₁ : ℤ)) ≤ (M₂ : ℤ) * (M₁ : ℤ) := by
      nlinarith [show 2 * ((M₂ : ℤ) / 2) ≤ M₂ by omega]
    have h2 : 17 * ((M₁ : ℤ) * (M₂ : ℤ)) ≤
        2 * ((((9 * M₁ : ℕ) : ℤ) + 1) * (M₂ : ℤ) - ((M₂ : ℤ) / 2) * (M₁ : ℤ) - 1) := by
      push_cast; nlinarith
    rw [show (17 * (M₁ : ℤ) * (M₂ : ℤ)) / 2 = (17 * ((M₁ : ℤ) * (M₂ : ℤ))) / 2 by ring_nf]
    omega
  exact coprime_rect_cover hM₁ hM₂ hcop (Y := 9 * M₁) (by omega)
    (symDiffSet 3 (sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ)))
    (fun z hz ↦ neg_mem_symDiffSet_iff.mpr hz)
    (fun x y hxlo hxhi hylo hyhi ↦
      sixthOrderShiftedArray_rect_cover hM₁ hA hB x y hxlo hxhi hylo hyhi)
    μ (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Physical-coordinate (`d : ℝ`) lag coverage of the repaired sixth-order shifted array. -/
theorem scaleReal_sixthOrderShiftedArray_covers_Icc {N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ : ℕ}
    (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂) (hcop : Nat.Coprime M₁ M₂)
    (hA : M₂ ≤ N₁ * N₂ * N₃) (hB : M₁ ≤ N₄ * N₅ * N₆) (d : ℝ) :
    ∀ μ : ℤ, -sixthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤ μ →
      μ ≤ sixthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) →
      (μ : ℝ) * d ∈ symDiffSet 3
        (scaleReal d (sixthOrderShiftedArray N₁ N₂ N₃ N₄ N₅ N₆ (M₁ : ℤ) (M₂ : ℤ))) := by
  intro μ hlo hhi
  rw [← scaleReal_symDiffSet]
  exact cast_mul_mem_scaleReal (sixthOrderShiftedArray_covers_Icc hM₁ hM₂ hcop hA hB μ hlo hhi)

/-- Upper bound `sixthOrderMaxLag M₁ M₂ ≤ ⌊17/2 * N₁ N₂ N₃ N₄ N₅ N₆⌋` under the repaired
parameters `M₂ ≤ N₁ * N₂ * N₃` and `M₁ ≤ N₄ * N₅ * N₆`. -/
theorem sixthOrderMaxLag_le_prod_bound {N₁ N₂ N₃ N₄ N₅ N₆ M₁ M₂ : ℕ}
    (hA : M₂ ≤ N₁ * N₂ * N₃) (hB : M₁ ≤ N₄ * N₅ * N₆) :
    sixthOrderMaxLag (M₁ : ℤ) (M₂ : ℤ) ≤
      (17 * ((N₁ * N₂ * N₃ * N₄ * N₅ * N₆ : ℕ) : ℤ)) / 2 := by
  rw [sixthOrderMaxLag_def]
  have hprod : M₁ * M₂ ≤ N₁ * N₂ * N₃ * N₄ * N₅ * N₆ :=
    (Nat.mul_le_mul hB hA).trans_eq (by ring)
  have hprodZ : 17 * (M₁ : ℤ) * (M₂ : ℤ) ≤
      17 * ((N₁ * N₂ * N₃ * N₄ * N₅ * N₆ : ℕ) : ℤ) := by
    have h : ((M₁ * M₂ : ℕ) : ℤ) ≤ ((N₁ * N₂ * N₃ * N₄ * N₅ * N₆ : ℕ) : ℤ) :=
      Nat.cast_le.mpr hprod
    push_cast at h ⊢; nlinarith
  exact Int.ediv_le_ediv (by norm_num) hprodZ

/-! ### Symmetric specialization (`Nᵢ = k, M₁ = k^3, M₂ = k^3 - 1`) and `k = 5` check -/

/-- Adjacent integers `k ^ 3` and `k ^ 3 - 1` are coprime for all `1 ≤ k`. -/
theorem coprime_cube_pred {k : ℕ} (hk : 1 ≤ k) : Nat.Coprime (k ^ 3) (k ^ 3 - 1) := by
  have h1 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
  have hd : Nat.gcd (k ^ 3) (k ^ 3 - 1) ∣ k ^ 3 - (k ^ 3 - 1) :=
    Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  rw [show k ^ 3 - (k ^ 3 - 1) = 1 by omega] at hd
  exact Nat.coprime_iff_gcd_eq_one.mpr (Nat.dvd_one.mp hd)

private lemma symm_mem_classify {k : ℕ} (hk : 2 ≤ k) {z : ℤ}
    (hz : z ∈ sixthOrderShiftedArray k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ)) :
    (∃ m : ℤ, 0 ≤ m ∧ z = (k : ℤ) ^ 3 * m) ∨
      (∃ m : ℤ, m ≤ -1 ∧ z = ((k ^ 3 - 1 : ℕ) : ℤ) * m) := by
  rw [sixthOrderShiftedArray_def, sixthOrderSubarray₁₁_def, sixthOrderSubarray₁₂_def,
    sixthOrderSubarray₁₃_def, sixthOrderSubarray₂₁_def, sixthOrderSubarray₂₂_def,
    sixthOrderSubarray₂₃_def] at hz
  simp only [Set.mem_union, mem_scaleInt_iff, mem_shiftedNestedSubarray₁_iff,
    mem_shiftedNestedSubarray₂_iff] at hz
  have hk3 : (8 : ℤ) ≤ (k : ℤ) ^ 3 := by
    exact_mod_cast le_trans (by norm_num) (Nat.pow_le_pow_left hk 3)
  have hkZ : (2 : ℤ) ≤ (k : ℤ) := Nat.cast_le.mpr hk
  have hk2_le : (k : ℤ) * (k : ℤ) ≤ (k : ℤ) ^ 3 := by
    rw [show (k : ℤ) ^ 3 = (k : ℤ) * (k : ℤ) * (k : ℤ) by ring]; nlinarith
  have hk_le : (k : ℤ) ≤ (k : ℤ) ^ 3 := by nlinarith
  rcases hz with (((((⟨_, ⟨n₁, _, rfl⟩, rfl⟩ | ⟨_, ⟨n₂, _, rfl⟩, rfl⟩) |
      ⟨_, ⟨n₃, _, rfl⟩, rfl⟩) | ⟨_, ⟨n₄, hn₄, rfl⟩, rfl⟩) |
      ⟨_, ⟨n₅, hn₅, rfl⟩, rfl⟩) | ⟨_, ⟨n₆, hn₆, rfl⟩, rfl⟩)
  · exact Or.inl ⟨(n₁ : ℤ) * ((k * k : ℕ) : ℤ), by positivity, by ring⟩
  · exact Or.inl ⟨(n₂ : ℤ) * (k : ℤ) + ((k ^ 3 - 1 : ℕ) : ℤ), by positivity, by ring⟩
  · exact Or.inl ⟨(n₃ : ℤ) + (3 * ((k ^ 3 - 1 : ℕ) : ℤ)) / 2, by omega, by ring⟩
  · have hn₄Z : (n₄ : ℤ) ≤ (k : ℤ) := Nat.cast_le.mpr hn₄
    have hmul : (n₄ : ℤ) * ((k * k : ℕ) : ℤ) ≤ (k : ℤ) ^ 3 := by push_cast; nlinarith
    exact Or.inr ⟨(n₄ : ℤ) * ((k * k : ℕ) : ℤ) - (5 * (k : ℤ) ^ 3) / 2, by omega,
      by push_cast; ring⟩
  · have hn₅Z : (n₅ : ℤ) ≤ (k : ℤ) := Nat.cast_le.mpr hn₅
    have hmul : (n₅ : ℤ) * (k : ℤ) ≤ (k : ℤ) ^ 3 := le_trans (by nlinarith) hk2_le
    exact Or.inr ⟨(n₅ : ℤ) * (k : ℤ) - (7 * (k : ℤ) ^ 3) / 2, by omega, by ring⟩
  · have hn₆Z : (n₆ : ℤ) ≤ (k : ℤ) := Nat.cast_le.mpr hn₆
    exact Or.inr ⟨(n₆ : ℤ) - 5 * (k : ℤ) ^ 3, by omega, by ring⟩

/-- Minimal sensor spacing `k ^ 3 - 1` of the symmetric sixth-order shifted array for `2 ≤ k`,
proved by separating nonnegative multiples of `k ^ 3` from negative multiples of `k ^ 3 - 1`. -/
theorem sixthOrderShiftedArray_symm_hasMinSpacing {k : ℕ} (hk : 2 ≤ k) :
    HasMinSpacing (sixthOrderShiftedArray k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ))
      (k ^ 3 - 1) := by
  rw [hasMinSpacing_iff]
  have hk3N : 8 ≤ k ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 3)
  have hM₂_cast : ((k ^ 3 - 1 : ℕ) : ℤ) = (k : ℤ) ^ 3 - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hM₂_pos : (0 : ℤ) < ((k ^ 3 - 1 : ℕ) : ℤ) := by omega
  have hM₁_ge : ((k ^ 3 - 1 : ℕ) : ℤ) ≤ (k : ℤ) ^ 3 := by omega
  intro x hx y hy hne
  rcases symm_mem_classify hk hx with ⟨mx, hmx, rfl⟩ | ⟨mx, hmx, rfl⟩ <;>
    rcases symm_mem_classify hk hy with ⟨my, hmy, rfl⟩ | ⟨my, hmy, rfl⟩
  · have hdiff : 1 ≤ |mx - my| := Int.one_le_abs (sub_ne_zero.mpr (fun h ↦ hne (by rw [h])))
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
    exact hM₁_ge.trans (by simpa using mul_le_mul_of_nonneg_left hdiff (by positivity))
  · have hx0 : 0 ≤ (k : ℤ) ^ 3 * mx := mul_nonneg (by positivity) hmx
    have hy0 : ((k ^ 3 - 1 : ℕ) : ℤ) * my ≤ -((k ^ 3 - 1 : ℕ) : ℤ) := by nlinarith
    exact (show ((k ^ 3 - 1 : ℕ) : ℤ) ≤ (k : ℤ) ^ 3 * mx - ((k ^ 3 - 1 : ℕ) : ℤ) * my by
      omega).trans (le_abs_self _)
  · have hy0 : 0 ≤ (k : ℤ) ^ 3 * my := mul_nonneg (by positivity) hmy
    have hx0 : ((k ^ 3 - 1 : ℕ) : ℤ) * mx ≤ -((k ^ 3 - 1 : ℕ) : ℤ) := by nlinarith
    exact (show ((k ^ 3 - 1 : ℕ) : ℤ) ≤ -(((k ^ 3 - 1 : ℕ) : ℤ) * mx - (k : ℤ) ^ 3 * my) by
      omega).trans (neg_le_abs _)
  · have hdiff : 1 ≤ |mx - my| := Int.one_le_abs (sub_ne_zero.mpr (fun h ↦ hne (by rw [h])))
    rw [← mul_sub, abs_mul, abs_of_pos hM₂_pos]
    simpa using mul_le_mul_of_nonneg_left hdiff hM₂_pos.le

/-- Minimal spacing `k ^ 3 - 1` is sharp for `2 ≤ k`, refuting Table 1's `(N / 6 - 1) ^ 3`
formula (`Coprime.tex:132`): adjacent sensors in `M₂₃` (`n₆ = 0, 1`) differ by `k ^ 3 - 1`. -/
theorem sixthOrderShiftedArray_symm_spacing_sharp {k : ℕ} (hk : 2 ≤ k) :
    ¬ HasMinSpacing (sixthOrderShiftedArray k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ))
        (k ^ 3) := by
  intro hsp
  have hk3N : 8 ≤ k ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 3)
  let M₁ : ℤ := (k : ℤ) ^ 3
  let M₂ : ℤ := ((k ^ 3 - 1 : ℕ) : ℤ)
  have hm0 : M₂ * (0 - 5 * M₁) ∈ sixthOrderShiftedArray k k k k k k M₁ M₂ :=
    mem_sixthOrder_sub₂₃ (mem_shiftedNestedSubarray₂_iff.mpr ⟨0, Nat.zero_le k, by ring⟩)
  have hm1 : M₂ * (1 - 5 * M₁) ∈ sixthOrderShiftedArray k k k k k k M₁ M₂ :=
    mem_sixthOrder_sub₂₃ (mem_shiftedNestedSubarray₂_iff.mpr ⟨1, by omega, by ring⟩)
  have hM₂ : M₂ = (k : ℤ) ^ 3 - 1 := by
    dsimp [M₂]; rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hne : M₂ * (1 - 5 * M₁) ≠ M₂ * (0 - 5 * M₁) := fun h ↦ by
    have := mul_left_cancel₀ (by omega : M₂ ≠ 0) h; omega
  have hle := hasMinSpacing_iff.mp hsp _ hm1 _ hm0 hne
  rw [show M₂ * (1 - 5 * M₁) - M₂ * (0 - 5 * M₁) = M₂ by ring, abs_of_pos (by omega)] at hle
  omega

/-- Consecutive lag coverage of the symmetric sixth-order shifted array for `2 ≤ k`. -/
theorem sixthOrderShiftedArray_symm_covers {k : ℕ} (hk : 2 ≤ k) :
    ∀ μ : ℤ, -sixthOrderMaxLag (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ) ≤ μ →
      μ ≤ sixthOrderMaxLag (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ) →
      μ ∈ symDiffSet 3
        (sixthOrderShiftedArray k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ)) := by
  have hk3 : 8 ≤ k ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 3)
  have hA : k ^ 3 - 1 ≤ k * k * k := by rw [show k * k * k = k ^ 3 by ring]; omega
  have hB : k ^ 3 ≤ k * k * k := by rw [show k * k * k = k ^ 3 by ring]
  simpa only [Nat.cast_pow] using
    sixthOrderShiftedArray_covers_Icc (N₁ := k) (N₂ := k) (N₃ := k)
      (N₄ := k) (N₅ := k) (N₆ := k) (by omega) (by omega) (coprime_cube_pred (by omega)) hA hB

private lemma disjoint_of_lt_bound {S₁ S₂ : Finset ℤ} {B : ℤ}
    (h₁ : ∀ x ∈ S₁, x < B) (h₂ : ∀ x ∈ S₂, B ≤ x) : Disjoint S₁ S₂ :=
  Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ absurd (h₁ x hx₁) (not_lt_of_ge (h₂ x hx₂))

/-- Exact sensor count `6 * k + 6` of the symmetric sixth-order shifted array for `3 ≤ k`. -/
theorem card_sixthOrderShiftedFinset_symm {k : ℕ} (hk : 3 ≤ k) :
    (sixthOrderShiftedFinset k k k k k k (k ^ 3 : ℤ) ((k ^ 3 - 1 : ℕ) : ℤ)).card =
      6 * k + 6 := by
  let M₁ : ℤ := (k : ℤ) ^ 3
  let M₂ : ℤ := ((k ^ 3 - 1 : ℕ) : ℤ)
  let F₁₁ := (Finset.range (k + 1)).image fun n₁ : ℕ ↦ M₁ * ((n₁ : ℤ) * ((k : ℤ) * (k : ℤ)))
  let F₁₂ := (Finset.range (k + 1)).image fun n₂ : ℕ ↦ M₁ * ((n₂ : ℤ) * (k : ℤ) + M₂)
  let F₁₃ := (Finset.range (k + 1)).image fun n₃ : ℕ ↦ M₁ * ((n₃ : ℤ) + (3 * M₂) / 2)
  let F₂₁ := (Finset.range (k + 1)).image fun n₄ : ℕ ↦
    M₂ * ((n₄ : ℤ) * ((k : ℤ) * (k : ℤ)) - (5 * M₁) / 2)
  let F₂₂ := (Finset.range (k + 1)).image fun n₅ : ℕ ↦ M₂ * ((n₅ : ℤ) * (k : ℤ) - (7 * M₁) / 2)
  let F₂₃ := (Finset.range (k + 1)).image fun n₆ : ℕ ↦ M₂ * ((n₆ : ℤ) - 5 * M₁)
  have hk3N : 27 ≤ k ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hk 3)
  have hkZ : (3 : ℤ) ≤ (k : ℤ) := Nat.cast_le.mpr hk
  have hk3 : (27 : ℤ) ≤ M₁ := by dsimp [M₁]; exact_mod_cast hk3N
  have hM₂_eq : M₂ = M₁ - 1 := by
    dsimp [M₁, M₂]; rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
  have hM₁_pos : (0 : ℤ) < M₁ := by omega
  have hM₂_pos : (0 : ℤ) < M₂ := by omega
  have hk_le : (k : ℤ) ≤ M₁ := by
    dsimp [M₁]; rw [show (k : ℤ) ^ 3 = (k : ℤ) * (k : ℤ) * (k : ℤ) by ring]; nlinarith
  have hk2_lt : 2 * (k : ℤ) ^ 2 + 3 ≤ M₁ := by
    dsimp [M₁]; rw [show (k : ℤ) ^ 3 = (k : ℤ) * (k : ℤ) * (k : ℤ) by ring]; nlinarith
  have hcard : ∀ {f : ℕ → ℤ}, (∀ m n : ℕ, f m = f n → m = n) →
      ((Finset.range (k + 1)).image f).card = k + 1 :=
    fun hinj ↦ (Finset.card_image_of_injective _ hinj).trans (Finset.card_range _)
  have hc11 : F₁₁.card = k + 1 := hcard fun m n h ↦
    Nat.cast_injective (mul_right_cancel₀ (by positivity) (mul_left_cancel₀ hM₁_pos.ne' h))
  have hc12 : F₁₂.card = k + 1 := hcard fun m n h ↦ Nat.cast_injective <|
    mul_right_cancel₀ (by positivity) (add_right_cancel (mul_left_cancel₀ hM₁_pos.ne' h))
  have hc13 : F₁₃.card = k + 1 := hcard fun m n h ↦
    Nat.cast_injective (add_right_cancel (mul_left_cancel₀ hM₁_pos.ne' h))
  have hc21 : F₂₁.card = k + 1 := hcard fun m n h ↦ Nat.cast_injective <|
    mul_right_cancel₀ (by positivity) (sub_left_inj.mp (mul_left_cancel₀ hM₂_pos.ne' h))
  have hc22 : F₂₂.card = k + 1 := hcard fun m n h ↦ Nat.cast_injective <|
    mul_right_cancel₀ (by positivity) (sub_left_inj.mp (mul_left_cancel₀ hM₂_pos.ne' h))
  have hc23 : F₂₃.card = k + 1 := hcard fun m n h ↦
    Nat.cast_injective (sub_left_inj.mp (mul_left_cancel₀ hM₂_pos.ne' h))
  have hdisj11_12 : Disjoint F₁₁ F₁₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    rcases Finset.mem_image.mp hx₁ with ⟨n₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨n₂, _, h⟩
    have heq := mul_left_cancel₀ hM₁_pos.ne' h
    rw [hM₂_eq] at heq; dsimp [M₁] at heq
    have hdvd : (k : ℤ) ∣ 1 :=
      ⟨(k : ℤ) ^ 2 + (n₂ : ℤ) - (n₁ : ℤ) * (k : ℤ), by linear_combination -heq⟩
    have := Int.le_of_dvd (by norm_num) hdvd; omega
  have hbound : ∀ {n : ℕ}, n ∈ Finset.range (k + 1) → (n : ℤ) ≤ (k : ℤ) := fun hn ↦
    Nat.cast_le.mpr (by simpa [Finset.mem_range] using hn)
  have hnk2 : ∀ {n : ℕ}, n ∈ Finset.range (k + 1) → (n : ℤ) * (k : ℤ) ≤ (k : ℤ) ^ 2 :=
    fun hn ↦ by have := hbound hn; nlinarith
  have hnk3 : ∀ {n : ℕ}, n ∈ Finset.range (k + 1) →
      (n : ℤ) * ((k : ℤ) * (k : ℤ)) ≤ M₁ := fun hn ↦ by
    have := hbound hn; dsimp [M₁]
    rw [show (k : ℤ) ^ 3 = (k : ℤ) * (k : ℤ) * (k : ℤ) by ring]; nlinarith
  have hf13_bot : ∀ x ∈ F₁₃, M₁ * ((3 * M₂) / 2) ≤ x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n₃, _, rfl⟩
    exact mul_le_mul_of_nonneg_left (by omega) hM₁_pos.le
  have hdisj13 : Disjoint (F₁₁ ∪ F₁₂) F₁₃ := disjoint_of_lt_bound (B := M₁ * ((3 * M₂) / 2))
    (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with h | h <;> rcases Finset.mem_image.mp h with ⟨n, hn, rfl⟩
      · have := hnk3 hn; exact mul_lt_mul_of_pos_left (by omega) hM₁_pos
      · have := hnk2 hn; exact mul_lt_mul_of_pos_left (by omega) hM₁_pos) hf13_bot
  have hf21_lo : ∀ x ∈ F₂₁, M₂ * (-((5 * M₁) / 2)) ≤ x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n₄, _, rfl⟩
    have : 0 ≤ (n₄ : ℤ) * ((k : ℤ) * (k : ℤ)) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hM₂_pos.le
  have hf22_lo : ∀ x ∈ F₂₂, M₂ * (-((7 * M₁) / 2)) ≤ x := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨n₅, _, rfl⟩
    have : 0 ≤ (n₅ : ℤ) * (k : ℤ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hM₂_pos.le
  have hdisj21_22 : Disjoint F₂₁ F₂₂ :=
    (disjoint_of_lt_bound (B := M₂ * (-((5 * M₁) / 2))) (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨n₅, hn₅, rfl⟩
      have := hnk2 hn₅; exact mul_lt_mul_of_pos_left (by omega) hM₂_pos) hf21_lo).symm
  have hdisj23 : Disjoint (F₂₁ ∪ F₂₂) F₂₃ :=
    (disjoint_of_lt_bound (B := M₂ * (-((7 * M₁) / 2)))
      (fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨n₆, hn₆, rfl⟩
        have := hbound hn₆; exact mul_lt_mul_of_pos_left (by omega) hM₂_pos)
      (fun x hx ↦ by
        rcases Finset.mem_union.mp hx with h | h
        · exact le_trans (mul_le_mul_of_nonneg_left (by omega) hM₂_pos.le) (hf21_lo x h)
        · exact hf22_lo x h)).symm
  have hdisj12 : Disjoint (F₁₁ ∪ F₁₂ ∪ F₁₃) (F₂₁ ∪ F₂₂ ∪ F₂₃) :=
    (disjoint_of_lt_bound (B := 0) (fun x hx ↦ by
      rcases Finset.mem_union.mp hx with hx | hx
      · rcases Finset.mem_union.mp hx with hx | hx <;>
          rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
        · have := hnk3 hn; exact mul_neg_of_pos_of_neg hM₂_pos (by omega)
        · have := hnk2 hn; exact mul_neg_of_pos_of_neg hM₂_pos (by omega)
      · rcases Finset.mem_image.mp hx with ⟨n, hn, rfl⟩
        have := hbound hn; exact mul_neg_of_pos_of_neg hM₂_pos (by omega))
      (fun x hx ↦ by
        rcases Finset.mem_union.mp hx with hx | hx
        · rcases Finset.mem_union.mp hx with hx | hx <;>
            rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
          · positivity
          · exact mul_nonneg hM₁_pos.le (by positivity)
        · exact le_trans (mul_nonneg hM₁_pos.le (by omega)) (hf13_bot x hx))).symm
  have hF_eq : sixthOrderShiftedFinset k k k k k k (k ^ 3 : ℤ) M₂ =
      (F₁₁ ∪ F₁₂ ∪ F₁₃) ∪ (F₂₁ ∪ F₂₂ ∪ F₂₃) := by
    rw [sixthOrderShiftedFinset_def]; simp only [Finset.union_assoc]; rfl
  rw [hF_eq, Finset.card_union_of_disjoint hdisj12, Finset.card_union_of_disjoint hdisj13,
    Finset.card_union_of_disjoint hdisj11_12, Finset.card_union_of_disjoint hdisj23,
    Finset.card_union_of_disjoint hdisj21_22, hc11, hc12, hc13, hc21, hc22, hc23]
  omega

/-- The `k = 5` (`M₁ = 125, M₂ = 124`) sixth-order shifted array has `36` sensors. -/
theorem card_sixthOrderShiftedFinset_5 :
    (sixthOrderShiftedFinset 5 5 5 5 5 5 125 124).card = 36 := by
  simpa using card_sixthOrderShiftedFinset_symm (k := 5) (by omega)

/-- The `k = 5` (`M₁ = 125, M₂ = 124`) sixth-order shifted array has minimal spacing `124`. -/
theorem hasMinSpacing_sixthOrderShiftedArray_5 :
    HasMinSpacing (sixthOrderShiftedArray 5 5 5 5 5 5 125 124) 124 := by
  simpa using sixthOrderShiftedArray_symm_hasMinSpacing (k := 5) (by omega)

/-- The `k = 5` (`M₁ = 125, M₂ = 124`) sixth-order shifted array covers `[-131750, 131750]`
(`263501` consecutive lags) via the general theorem `sixthOrderMaxLag 125 124 = 131750`. -/
theorem sixthOrderShiftedArray_5_covers_Icc :
    (Finset.Icc (-131750 : ℤ) 131750).card = 263501 ∧
      ∀ μ ∈ Finset.Icc (-131750 : ℤ) 131750,
        μ ∈ symDiffSet 3 (sixthOrderShiftedArray 5 5 5 5 5 5 125 124) := by
  refine ⟨by rw [Int.card_Icc]; norm_num, fun μ hμ ↦ ?_⟩
  rw [Finset.mem_Icc] at hμ
  have hmax : sixthOrderMaxLag 125 124 = 131750 := by rw [sixthOrderMaxLag_def]; norm_num
  have h := sixthOrderShiftedArray_symm_covers (k := 5) (by omega) μ
  rw [show ((5 : ℕ) ^ 3 : ℤ) = 125 by norm_num,
    show (((5 : ℕ) ^ 3 - 1 : ℕ) : ℤ) = 124 by norm_num, hmax] at h
  exact h hμ.1 hμ.2

/-- For `k = 5` (`M₁ = 125, M₂ = 124`), the actual sixth-order symmetric difference set covers the
extended consecutive interval `[-135748, 135748]` (`271497` DoF). -/
theorem sixthOrderShiftedArray_5_covers_271497 :
    (Finset.Icc (-135748 : ℤ) 135748).card = 271497 ∧
      ∀ μ ∈ Finset.Icc (-135748 : ℤ) 135748,
        μ ∈ symDiffSet 3 (sixthOrderShiftedArray 5 5 5 5 5 5 125 124) := by
  have hpos : ∀ ν : ℤ, 0 ≤ ν → ν ≤ 135748 →
      ν ∈ symDiffSet 3 (sixthOrderShiftedArray 5 5 5 5 5 5 125 124) := by
    intro ν _ hνhi
    by_cases hle : ν ≤ 131750
    · exact (sixthOrderShiftedArray_5_covers_Icc).2 ν (Finset.mem_Icc.mpr ⟨by omega, hle⟩)
    · let x : ℤ := (ν + 31) % 124 - 31
      let y : ℤ := (ν - 125 * x) / 124
      have hxlo : -31 ≤ x := by dsimp [x]; omega
      have hxhi : x ≤ 92 := by dsimp [x]; omega
      have hdvd : (124 : ℤ) ∣ ν - 125 * x := ⟨(ν + 31) / 124 - x, by
        have hdiv := Int.mul_ediv_add_emod (ν + 31) 124
        dsimp [x] at hdiv ⊢; linear_combination -hdiv⟩
      have hxy : x * 125 + y * 124 = ν := by
        have hm := Int.mul_ediv_cancel' hdvd; dsimp [y]; linear_combination hm
      have hylo : 970 ≤ y := by omega
      have hyhi : y ≤ 1125 := by omega
      have hS1 : ∃ a₁ ∈ sixthOrderShiftedArray 5 5 5 5 5 5 125 124,
          ∃ a₂ ∈ sixthOrderShiftedArray 5 5 5 5 5 5 125 124,
          ∃ b₁ ∈ sixthOrderShiftedArray 5 5 5 5 5 5 125 124,
            a₁ + a₂ - b₁ = (x + 2 * 124) * 125 := by
        let A₁₂ := shiftedNestedSubarray₁ 5 5 (124 : ℤ)
        let A₁₃ := shiftedNestedSubarray₂ 5 ((3 * (124 : ℤ)) / 2)
        have h12 : -(A₁₂ + A₁₃) = {ν : ℤ | -340 ≤ ν ∧ ν ≤ -310} := by
          dsimp [A₁₂, A₁₃]; rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
          exact neg_Icc_set (by norm_num) (by norm_num)
        have hmem : -(x + 2 * 124) ∈ shiftedNestedSubarray₁ 5 25 0 + (-(A₁₂ + A₁₃)) := by
          rw [h12, shiftedNestedSubarray₁_add_int_Icc 5 25 0 (-340) (-310) (by norm_num)]
          simp only [Set.mem_ofPred_eq]; omega
        rcases hmem with ⟨u₁, hu₁, v, hv, heqv⟩
        rw [Set.mem_neg] at hv; rcases hv with ⟨u₂, hu₂, u₃, hu₃, hvu⟩
        exact ⟨125 * u₂, mem_sixthOrder_sub₁₂ hu₂, 125 * u₃, mem_sixthOrder_sub₁₃ hu₃,
          125 * u₁, mem_sixthOrder_sub₁₁ hu₁, by linear_combination 125 * hvu - 125 * heqv⟩
      have hS4 : ∃ a₃ ∈ sixthOrderShiftedArray 5 5 5 5 5 5 125 124,
          ∃ b₂ ∈ sixthOrderShiftedArray 5 5 5 5 5 5 125 124,
          ∃ b₃ ∈ sixthOrderShiftedArray 5 5 5 5 5 5 125 124,
            a₃ - b₂ - b₃ = (y - 2 * 125) * 124 := by
        let A₂₂ := shiftedNestedSubarray₁ 5 5 (-((7 * (125 : ℤ)) / 2))
        let A₂₃ := shiftedNestedSubarray₂ 5 (-(5 * (125 : ℤ)))
        have h23 : -(A₂₂ + A₂₃) = {ν : ℤ | 1032 ≤ ν ∧ ν ≤ 1062} := by
          dsimp [A₂₂, A₂₃]; rw [shiftedNestedSubarray₁_add_shiftedNestedSubarray₂]
          exact neg_Icc_set (by norm_num) (by norm_num)
        have hmem : y - 2 * 125 ∈
            shiftedNestedSubarray₁ 5 25 (-((5 * (125 : ℤ)) / 2)) + (-(A₂₂ + A₂₃)) := by
          rw [h23, shiftedNestedSubarray₁_add_int_Icc 5 25 (-((5 * (125 : ℤ)) / 2)) 1032 1062
            (by norm_num)]
          simp only [Set.mem_ofPred_eq]; omega
        rcases hmem with ⟨u₁, hu₁, v, hv, heqv⟩
        rw [Set.mem_neg] at hv; rcases hv with ⟨u₂, hu₂, u₃, hu₃, hvu⟩
        exact ⟨124 * u₁, mem_sixthOrder_sub₂₁ hu₁, 124 * u₂, mem_sixthOrder_sub₂₂ hu₂,
          124 * u₃, mem_sixthOrder_sub₂₃ hu₃, by linear_combination 124 * heqv - 124 * hvu⟩
      rw [← hxy, show x * 125 + y * 124 = (x + 2 * 124) * 125 + (y - 2 * 125) * 124 by ring]
      exact mem_symDiffSet3_of_parts hS1 hS4
  refine ⟨by rw [Int.card_Icc]; norm_num, fun μ hμ ↦ ?_⟩
  rw [Finset.mem_Icc] at hμ
  by_cases hμ0 : 0 ≤ μ
  · exact hpos μ hμ0 hμ.2
  · rw [← neg_mem_symDiffSet_iff]; exact hpos (-μ) (by omega) (by omega)

end Papers.arxiv_2108_10425
