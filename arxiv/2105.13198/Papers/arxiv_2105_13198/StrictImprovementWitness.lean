module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ljubisa Stankovic, "On the Sparsity Bound
   for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem",
   arXiv:2105.13198 (v1), https://arxiv.org/abs/2105.13198. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_13198.ImprovedBound

/-!
# Strict Improvement Witness for the Row-Wise Gershgorin Sparsity Bound

Explicit real underdetermined (`13 × 14`) energy-normalized measurement matrix
`strictImprovementMatrix` demonstrating strict separation of the Section 6 sparsity bounds in
Stankovic (2021), *On the Sparsity Bound for the Existence of a Unique Solution in Compressive
Sensing by the Gershgorin Theorem* (`arXiv:2105.13198v1`):

1. `strictImprovementMatrix` has `13` rows (`Fin 2 ⊕ Fin 11`) and `14` unit-norm columns
   (`Fin 2 ⊕ Option (Fin 11)`).
2. Its coherence indices are `colCoherence = 3 / 5`, `globalTopAvgCoherence · 3 = 98 / 195`, and
   `rowTopAvgCoherence · 3 = 4 / 13` (plus `rowTopAvgCoherence · 1 = 3 / 5` and
   `secondRowTopAvgCoherence · 2 = 3 / 10`).
3. At sparsity `K = 2`, the row-wise Gershgorin bound `(2 * K - 1) * β_A(3) = 12 / 13 < 1` holds
   and certifies unique `2`-sparse recovery via `eq_of_isSparse_of_improved_coherence_lt_one`,
   whereas both the classical coherence bound and the global top-`3` bound fail, and Eq.
   `\eqref{Un2}` (`17 / 8`) strictly exceeds Eq. `\eqref{Un4}` (`16 / 9`).

## Main declarations

- `strictImprovementMatrix`, `isEnergyNormalized_strictImprovementMatrix`,
  `strictImprovementMatrix_underdetermined_normalized`.
- `colCoherence_strictImprovementMatrix`, `globalTopAvgCoherence_strictImprovementMatrix_three`,
  `rowTopAvgCoherence_strictImprovementMatrix_three`,
  `rowTopAvgCoherence_strictImprovementMatrix_one`,
  `secondRowTopAvgCoherence_strictImprovementMatrix_two`.
- `strictImprovementMatrix_bounds_strict_separation`, `strictImprovementMatrix_two_sparse_unique`,
  `strictImprovementMatrix_un2_gt_un4`.

## Source correspondence

- `Coherence_gersh_T.tex` (`arXiv:2105.13198v1`), Section 6
  (`Improved Bound`, Eqs. `\eqref{Un1}`–`\eqref{Un4}`).

## Formalization Notes

None in Section 6. All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_13198

open scoped InnerProductSpace Matrix

/-! ### Helper lemmas for order-statistic evaluations -/

private lemma sum_take_le_sum_of_nonneg {l : List ℝ} (h : ∀ x ∈ l, 0 ≤ x) (p : ℕ) :
    (l.take p).sum ≤ l.sum := by
  have hdrop : 0 ≤ (l.drop p).sum := List.sum_nonneg fun x hx ↦ h x (List.mem_of_mem_drop hx)
  have hsplit : (l.take p).sum + (l.drop p).sum = l.sum := by
    rw [← List.sum_append, List.take_append_drop]
  linarith

private lemma sum_take_le_mul_of_le {l : List ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ l, x ≤ C) :
    ∀ p : ℕ, (l.take p).sum ≤ (p : ℝ) * C
  | 0 => by simp
  | p + 1 => by
    cases l with
    | nil =>
      simp only [List.take_nil, List.sum_nil]
      positivity
    | cons x xs =>
      have hx : x ≤ C := h x (by simp)
      have hxs : (xs.take p).sum ≤ (p : ℝ) * C :=
        sum_take_le_mul_of_le hC (fun y hy ↦ h y (List.mem_cons_of_mem x hy)) p
      simp only [List.take_succ_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
      linarith

private lemma sortedRowOffDiagCoherence_le_one {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) (i : n) :
    ∀ x ∈ sortedRowOffDiagCoherence A i, x ≤ 1 := by
  intro x hx
  have hmem : x ∈ (sortedRowOffDiagCoherence A i : Multiset ℝ) := hx
  rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
  obtain ⟨j, -, rfl⟩ := hmem
  exact normPairCoherence_le_one A i j

private lemma bddAbove_rowTopAvgSet {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) :
    BddAbove (insert (0 : ℝ) {c : ℝ | ∃ i : n,
      c = ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ)}) := by
  refine ⟨1, ?_⟩
  rintro c (rfl | ⟨i, rfl⟩)
  · exact zero_le_one
  · rw [div_le_one (Nat.cast_pos.mpr hp)]
    have hsum := sum_take_le_mul_of_le zero_le_one (sortedRowOffDiagCoherence_le_one A i) p
    simpa only [mul_one] using hsum

private lemma rowTopAvgCoherence_le_of_forall {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : n, ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ) ≤ C) :
    rowTopAvgCoherence A p ≤ C := by
  rw [rowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro c (rfl | ⟨i, rfl⟩)
  exacts [hC, hrow i]

private lemma le_rowTopAvgCoherence_of_exists {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) (i : n) :
    ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ) ≤ rowTopAvgCoherence A p := by
  rw [rowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  exact le_csSup (bddAbove_rowTopAvgSet A hp) (Set.mem_insert_of_mem 0 ⟨i, rfl⟩)

private lemma secondRowTopAvgCoherence_le_of_forall {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ i₁ i₂ : n, i₁ ≠ i₂ →
      min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
          (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ)) ≤ C) :
    secondRowTopAvgCoherence A p ≤ C := by
  rw [secondRowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  refine csSup_le (Set.insert_nonempty 0 _) ?_
  rintro c (rfl | ⟨i₁, i₂, hij, rfl⟩)
  exacts [hC, hpair i₁ i₂ hij]

private lemma le_secondRowTopAvgCoherence_of_exists {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n 𝕜) {p : ℕ} (hp : 0 < p) {i₁ i₂ : n}
    (hij : i₁ ≠ i₂) :
    min (((sortedRowOffDiagCoherence A i₁).take p).sum / (p : ℝ))
        (((sortedRowOffDiagCoherence A i₂).take p).sum / (p : ℝ)) ≤
      secondRowTopAvgCoherence A p := by
  rw [secondRowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp.ne']
  exact le_csSup (bddAbove_secondRowTopAvgCoherence_set A p)
    (Set.mem_insert_of_mem 0 ⟨i₁, i₂, hij, rfl⟩)

private lemma real_inner_frameCol {I J : Type*} [Fintype I] (A : Matrix I J ℝ) (j₁ j₂ : J) :
    ⟪A.frameCol j₁, A.frameCol j₂⟫_ℝ = ∑ i : I, A i j₁ * A i j₂ := by
  simp [PiLp.inner_apply, mul_comm]

private lemma sum_rowOffDiag_eq {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n 𝕜) (i : n) :
    (sortedRowOffDiagCoherence A i).sum = ∑ j ∈ Finset.univ.erase i, normPairCoherence A i j := by
  have hcoe : ((sortedRowOffDiagCoherence A i : Multiset ℝ).sum) =
      (sortedRowOffDiagCoherence A i).sum := Multiset.sum_coe _
  rw [← hcoe, sortedRowOffDiagCoherence_perm]
  rfl

private lemma forall_fin_two {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ b : Fin 2, P b := by
  intro b
  fin_cases b
  · exact h0
  · exact h1

/-! ### Section 1: Strict improvement `13 × 14` witness (`K = 2`) -/

private noncomputable def tailWeight (k : Fin 11) : ℝ :=
  if k = 0 then 3 / 13 else 4 / 13

private lemma tailWeight_eq (k : Fin 11) :
    (if k = 0 then (3 / 13 : ℝ) else 4 / 13) = tailWeight k := rfl

private lemma tailWeight_nonneg (k : Fin 11) : 0 ≤ tailWeight k := by
  unfold tailWeight
  split_ifs <;> norm_num

private lemma tailWeight_le (k : Fin 11) : tailWeight k ≤ 4 / 13 := by
  unfold tailWeight
  split_ifs <;> norm_num

private lemma sum_tailWeight_sq : ∑ k : Fin 11, (tailWeight k) ^ 2 = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 11))]
  have hcongr : ∑ k ∈ Finset.univ.erase (0 : Fin 11), (tailWeight k) ^ 2 =
      ∑ _k ∈ Finset.univ.erase (0 : Fin 11), (4 / 13 : ℝ) ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
    simp [tailWeight, hk0]
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_fin]
  simp only [tailWeight, ↓reduceIte, nsmul_eq_mul]
  norm_num

/-- An explicit `13 × 14` real underdetermined energy-normalized measurement matrix on
`Fin 2 ⊕ Fin 11` by `Fin 2 ⊕ Option (Fin 11)` separating the row-wise Gershgorin coherence bound
from both the global top-`3` coherence bound and the classical coherence bound at sparsity `2`. -/
noncomputable def strictImprovementMatrix :
    Matrix (Fin 2 ⊕ Fin 11) (Fin 2 ⊕ Option (Fin 11)) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl 0, Sum.inl 0 => 1
    | Sum.inl 1, Sum.inl 0 => 0
    | Sum.inl 0, Sum.inl 1 => 3 / 5
    | Sum.inl 1, Sum.inl 1 => 4 / 5
    | Sum.inr k, Sum.inr none => if k = 0 then 3 / 13 else 4 / 13
    | Sum.inr k, Sum.inr (some k₀) => if k = k₀ then 1 else 0
    | _, _ => 0

/-- Definitional characterization of `strictImprovementMatrix`. -/
theorem strictImprovementMatrix_def :
    strictImprovementMatrix = Matrix.of fun i j ↦
      match i, j with
      | Sum.inl 0, Sum.inl 0 => 1
      | Sum.inl 1, Sum.inl 0 => 0
      | Sum.inl 0, Sum.inl 1 => 3 / 5
      | Sum.inl 1, Sum.inl 1 => 4 / 5
      | Sum.inr k, Sum.inr none => if k = 0 then 3 / 13 else 4 / 13
      | Sum.inr k, Sum.inr (some k₀) => if k = k₀ then 1 else 0
      | _, _ => 0 := by rfl

@[simp]
theorem strictImprovementMatrix_apply (i : Fin 2 ⊕ Fin 11) (j : Fin 2 ⊕ Option (Fin 11)) :
    strictImprovementMatrix i j =
      match i, j with
      | Sum.inl 0, Sum.inl 0 => 1
      | Sum.inl 1, Sum.inl 0 => 0
      | Sum.inl 0, Sum.inl 1 => 3 / 5
      | Sum.inl 1, Sum.inl 1 => 4 / 5
      | Sum.inr k, Sum.inr none => if k = 0 then 3 / 13 else 4 / 13
      | Sum.inr k, Sum.inr (some k₀) => if k = k₀ then 1 else 0
      | _, _ => 0 := by rfl

private lemma strictImprovementMatrix_inner (j₁ j₂ : Fin 2 ⊕ Option (Fin 11)) :
    ⟪strictImprovementMatrix.frameCol j₁, strictImprovementMatrix.frameCol j₂⟫_ℝ =
      match j₁, j₂ with
      | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 1 else 3 / 5
      | Sum.inr none, Sum.inr none => 1
      | Sum.inr none, Sum.inr (some k) => tailWeight k
      | Sum.inr (some k), Sum.inr none => tailWeight k
      | Sum.inr (some k₁), Sum.inr (some k₂) => if k₁ = k₂ then 1 else 0
      | _, _ => 0 := by
  rw [real_inner_frameCol, Fintype.sum_sum_type, Fin.sum_univ_two]
  rcases j₁ with b₁ | o₁ <;> rcases j₂ with b₂ | o₂
  · revert b₁ b₂
    refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_) <;>
      simp [strictImprovementMatrix_apply] ; norm_num
  · cases o₂ <;> revert b₁ <;> refine forall_fin_two ?_ ?_ <;>
      simp [strictImprovementMatrix_apply]
  · cases o₁ <;> revert b₂ <;> refine forall_fin_two ?_ ?_ <;>
      simp [strictImprovementMatrix_apply]
  · rcases o₁ with _ | k₁ <;> rcases o₂ with _ | k₂
    · simp only [strictImprovementMatrix_apply, mul_zero, add_zero, zero_add, tailWeight_eq]
      simp only [← sq]
      exact sum_tailWeight_sq
    · simp only [strictImprovementMatrix_apply, zero_mul, add_zero, zero_add]
      rw [Finset.sum_eq_single k₂]
      · simp [tailWeight]
      · intro k _ hk; simp [hk]
      · simp
    · simp only [strictImprovementMatrix_apply, zero_mul, add_zero, zero_add]
      rw [Finset.sum_eq_single k₁]
      · simp [tailWeight]
      · intro k _ hk; simp [hk]
      · simp
    · simp only [strictImprovementMatrix_apply, zero_mul, add_zero, zero_add]
      rw [Finset.sum_eq_single k₁]
      · by_cases h : k₁ = k₂ <;> simp [h]
      · intro k _ hk; simp [hk]
      · simp

/-- Every column of `strictImprovementMatrix` has unit Euclidean norm. -/
theorem isEnergyNormalized_strictImprovementMatrix :
    IsEnergyNormalized strictImprovementMatrix := by
  rw [isEnergyNormalized_iff]
  intro j
  have hsq : ‖strictImprovementMatrix.frameCol j‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, strictImprovementMatrix_inner]
    rcases j with b | o
    · simp
    · cases o <;> simp
  nlinarith [norm_nonneg (strictImprovementMatrix.frameCol j)]

/-- `strictImprovementMatrix` is a genuinely underdetermined `13 × 14` energy-normalized
measurement matrix. -/
theorem strictImprovementMatrix_underdetermined_normalized :
    Fintype.card (Fin 2 ⊕ Fin 11) = 13 ∧
      Fintype.card (Fin 2 ⊕ Option (Fin 11)) = 14 ∧
      Fintype.card (Fin 2 ⊕ Fin 11) < Fintype.card (Fin 2 ⊕ Option (Fin 11)) ∧
      IsEnergyNormalized strictImprovementMatrix :=
  ⟨by decide, by decide, by decide, isEnergyNormalized_strictImprovementMatrix⟩

private lemma normPairCoherence_strictImprovementMatrix (j₁ j₂ : Fin 2 ⊕ Option (Fin 11)) :
    normPairCoherence strictImprovementMatrix j₁ j₂ =
      match j₁, j₂ with
      | Sum.inl b₁, Sum.inl b₂ => if b₁ = b₂ then 1 else 3 / 5
      | Sum.inr none, Sum.inr none => 1
      | Sum.inr none, Sum.inr (some k) => tailWeight k
      | Sum.inr (some k), Sum.inr none => tailWeight k
      | Sum.inr (some k₁), Sum.inr (some k₂) => if k₁ = k₂ then 1 else 0
      | _, _ => 0 := by
  rw [normPairCoherence_eq_norm_inner_of_isEnergyNormalized
    isEnergyNormalized_strictImprovementMatrix, strictImprovementMatrix_inner, Real.norm_eq_abs]
  rcases j₁ with b₁ | o₁ <;> rcases j₂ with b₂ | o₂
  · dsimp only; split_ifs <;> norm_num
  · cases o₂ <;> norm_num
  · cases o₁ <;> norm_num
  · rcases o₁ with _ | k₁ <;> rcases o₂ with _ | k₂
    · norm_num
    · exact abs_of_nonneg (tailWeight_nonneg k₂)
    · exact abs_of_nonneg (tailWeight_nonneg k₁)
    · dsimp only; split_ifs <;> norm_num

private lemma normPairCoherence_strictImprovement_ne_le_four_div_13
    {j₁ j₂ : Fin 2 ⊕ Option (Fin 11)} (hne : j₁ ≠ j₂)
    (hnot1 : (j₁, j₂) ≠ (Sum.inl 0, Sum.inl 1))
    (hnot2 : (j₁, j₂) ≠ (Sum.inl 1, Sum.inl 0)) :
    normPairCoherence strictImprovementMatrix j₁ j₂ ≤ 4 / 13 := by
  rw [normPairCoherence_strictImprovementMatrix]
  rcases j₁ with b₁ | o₁ <;> rcases j₂ with b₂ | o₂
  · revert b₁ b₂ hne hnot1 hnot2
    refine forall_fin_two (forall_fin_two ?_ ?_) (forall_fin_two ?_ ?_)
    · intro h _ _; exact absurd rfl h
    · intro _ h _; exact absurd rfl h
    · intro _ _ h; exact absurd rfl h
    · intro h _ _; exact absurd rfl h
  · cases o₂ <;> norm_num
  · cases o₁ <;> norm_num
  · rcases o₁ with _ | k₁ <;> rcases o₂ with _ | k₂
    · exact absurd rfl hne
    · exact tailWeight_le k₂
    · exact tailWeight_le k₁
    · have hk : k₁ ≠ k₂ := fun h ↦ hne (congrArg (Sum.inr ∘ some) h)
      dsimp only
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      norm_num

private lemma normPairCoherence_strictImprovement_ne_le_three_fifths
    {j₁ j₂ : Fin 2 ⊕ Option (Fin 11)} (hne : j₁ ≠ j₂) :
    normPairCoherence strictImprovementMatrix j₁ j₂ ≤ 3 / 5 := by
  by_cases h1 : (j₁, j₂) = (Sum.inl 0, Sum.inl 1)
  · cases h1
    rw [normPairCoherence_strictImprovementMatrix]
    norm_num
  · by_cases h2 : (j₁, j₂) = (Sum.inl 1, Sum.inl 0)
    · cases h2
      rw [normPairCoherence_strictImprovementMatrix]
      norm_num
    · exact (normPairCoherence_strictImprovement_ne_le_four_div_13 hne h1 h2).trans
        (by norm_num)

/-- The classical coherence index of `strictImprovementMatrix` is `3 / 5`. -/
theorem colCoherence_strictImprovementMatrix :
    colCoherence strictImprovementMatrix = 3 / 5 := by
  refine le_antisymm ?_ ?_
  · rw [colCoherence_le_iff _ (by norm_num)]
    intro j₁ j₂ hne
    exact normPairCoherence_strictImprovement_ne_le_three_fifths hne
  · have hle := normPairCoherence_le_colCoherence strictImprovementMatrix
      (i := Sum.inl 0) (j := Sum.inl 1) (by decide)
    rw [normPairCoherence_strictImprovementMatrix] at hle
    simpa using hle

/-- The global top-`3` off-diagonal coherence average of `strictImprovementMatrix` is
`98 / 195`. -/
theorem globalTopAvgCoherence_strictImprovementMatrix_three :
    globalTopAvgCoherence strictImprovementMatrix 3 = 98 / 195 := by
  rw [globalTopAvgCoherence_def, ite_eq_right_iff.mpr (by norm_num)]
  set L := sortedGlobalOffDiagCoherence strictImprovementMatrix
  have hlower : (98 / 65 : ℝ) ≤ (L.take 3).sum := by
    let p₁ : (Fin 2 ⊕ Option (Fin 11)) × (Fin 2 ⊕ Option (Fin 11)) := (Sum.inl 0, Sum.inl 1)
    let p₂ : (Fin 2 ⊕ Option (Fin 11)) × (Fin 2 ⊕ Option (Fin 11)) := (Sum.inl 1, Sum.inl 0)
    let p₃ : (Fin 2 ⊕ Option (Fin 11)) × (Fin 2 ⊕ Option (Fin 11)) :=
      (Sum.inr none, Sum.inr (some 1))
    let S : Finset ((Fin 2 ⊕ Option (Fin 11)) × (Fin 2 ⊕ Option (Fin 11))) := {p₁, p₂, p₃}
    have hSsub : S ⊆ Finset.univ.offDiag := by
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton, S] at hq
      rcases hq with rfl | rfl | rfl <;> simp [p₁, p₂, p₃]
    have hScard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [p₂, p₃]
      · simp [p₁, p₂, p₃]
    have hM : S.val.map (fun q ↦ normPairCoherence strictImprovementMatrix q.1 q.2) ≤
        (L : Multiset ℝ) := by
      rw [sortedGlobalOffDiagCoherence_perm]
      exact Multiset.map_le_map (Finset.val_le_iff.mpr hSsub)
    have hle := multiset_sum_le_take_sum_of_le
      (sortedGlobalOffDiagCoherence_pairwise strictImprovementMatrix)
      (sortedGlobalOffDiagCoherence_nonneg strictImprovementMatrix) hM (by simpa using hScard.le)
    have hSsum : (S.val.map (fun q ↦ normPairCoherence strictImprovementMatrix q.1 q.2)).sum =
        98 / 65 := by
      have h12 : p₁ ∉ ({p₂, p₃} : Finset _) := by simp [p₁, p₂, p₃]
      have h23 : p₂ ∉ ({p₃} : Finset _) := by simp [p₂, p₃]
      change ∑ q ∈ S, normPairCoherence strictImprovementMatrix q.1 q.2 = 98 / 65
      simp only [S, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton]
      simp only [p₁, p₂, p₃, normPairCoherence_strictImprovementMatrix, tailWeight]
      norm_num
    linarith
  have hupper : (L.take 3).sum ≤ 98 / 65 := by
    have hlen : L.length = (Finset.univ.offDiag :
        Finset ((Fin 2 ⊕ Option (Fin 11)) × (Fin 2 ⊕ Option (Fin 11)))).card := by
      rw [← Multiset.coe_card, sortedGlobalOffDiagCoherence_perm, Multiset.card_map,
        Finset.card_val]
    have hcard : 3 ≤ L.length := by
      rw [hlen, Finset.offDiag_card, Finset.card_univ, Fintype.card_sum, Fintype.card_option,
        Fintype.card_fin, Fintype.card_fin]
      norm_num
    rcases hL : L with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, xs⟩⟩⟩
    · simp [hL] at hcard
    · simp [hL] at hcard
    · simp [hL] at hcard
    · have hx₀_le : x₀ ≤ 3 / 5 := by
        have hmem : x₀ ∈ (sortedGlobalOffDiagCoherence strictImprovementMatrix : Multiset ℝ) := by
          simp [L, hL]
        rw [sortedGlobalOffDiagCoherence_perm, Multiset.mem_map] at hmem
        obtain ⟨q, hq, rfl⟩ := hmem
        exact normPairCoherence_strictImprovement_ne_le_three_fifths
          (Finset.mem_offDiag.mp (Finset.mem_val.mp hq)).2.2
      have hx₁_le : x₁ ≤ 3 / 5 := by
        have hmem : x₁ ∈ (sortedGlobalOffDiagCoherence strictImprovementMatrix : Multiset ℝ) := by
          simp [L, hL]
        rw [sortedGlobalOffDiagCoherence_perm, Multiset.mem_map] at hmem
        obtain ⟨q, hq, rfl⟩ := hmem
        exact normPairCoherence_strictImprovement_ne_le_three_fifths
          (Finset.mem_offDiag.mp (Finset.mem_val.mp hq)).2.2
      have hx₂_le : x₂ ≤ 4 / 13 := by
        by_contra hgt
        push Not at hgt
        have hpair : (x₀ :: x₁ :: x₂ :: xs).Pairwise (· ≥ ·) := by
          rw [← hL]
          exact sortedGlobalOffDiagCoherence_pairwise strictImprovementMatrix
        have hx₁_ge : x₂ ≤ x₁ := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 x₂
          (by simp)
        have hx₀_ge : x₁ ≤ x₀ := (List.pairwise_cons.mp hpair).1 x₁ (by simp)
        have hx₀_gt : 4 / 13 < x₀ := lt_of_lt_of_le hgt (hx₁_ge.trans hx₀_ge)
        have hx₁_gt : 4 / 13 < x₁ := lt_of_lt_of_le hgt hx₁_ge
        let f : (Fin 2 ⊕ Option (Fin 11)) × (Fin 2 ⊕ Option (Fin 11)) → ℝ :=
          fun q ↦ normPairCoherence strictImprovementMatrix q.1 q.2
        let S₃ : Multiset ℝ := x₀ ::ₘ x₁ ::ₘ x₂ ::ₘ 0
        have hle_m : S₃ ≤ (L : Multiset ℝ) := by
          rw [hL]
          change x₀ ::ₘ x₁ ::ₘ x₂ ::ₘ 0 ≤ x₀ ::ₘ x₁ ::ₘ x₂ ::ₘ (xs : Multiset ℝ)
          exact Multiset.cons_le_cons x₀ (Multiset.cons_le_cons x₁
            (Multiset.cons_le_cons x₂ (Multiset.zero_le _)))
        have hfilt_sub : S₃.filter (fun x ↦ 4 / 13 < x) ≤
            (L : Multiset ℝ).filter (fun x ↦ 4 / 13 < x) :=
          Multiset.filter_le_filter _ hle_m
        have hcard3 : (S₃.filter (fun x ↦ 4 / 13 < x)).card = 3 := by
          rw [Multiset.filter_eq_self.mpr]
          · simp [S₃]
          · intro y hy
            simp only [S₃, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hy
            rcases hy with rfl | rfl | rfl <;> assumption
        have h3_le : 3 ≤ ((L : Multiset ℝ).filter (fun x ↦ 4 / 13 < x)).card :=
          calc (3 : ℕ) = (S₃.filter (fun x ↦ 4 / 13 < x)).card := hcard3.symm
            _ ≤ ((L : Multiset ℝ).filter (fun x ↦ 4 / 13 < x)).card :=
              Multiset.card_le_card hfilt_sub
        have hle_two : ((L : Multiset ℝ).filter (fun x ↦ 4 / 13 < x)).card ≤ 2 := by
          rw [sortedGlobalOffDiagCoherence_perm, Multiset.filter_map, Multiset.card_map]
          have hsub : (Finset.univ.offDiag).filter (fun q ↦ 4 / 13 < f q) ⊆
              ({(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 0)} :
                Finset ((Fin 2 ⊕ Option (Fin 11)) × (Fin 2 ⊕ Option (Fin 11)))) := by
            intro q hq
            rw [Finset.mem_filter, Finset.mem_offDiag] at hq
            by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hle' := normPairCoherence_strictImprovement_ne_le_four_div_13 hq.1.2.2 hnot.1
              hnot.2
            exact not_lt_of_ge hle' hq.2
          have hcard_le : ((Finset.univ.offDiag).filter (fun q ↦ 4 / 13 < f q)).card ≤ 2 :=
            (Finset.card_le_card hsub).trans Finset.card_le_two
          change ((Finset.univ.offDiag).val.filter (fun q ↦ 4 / 13 < f q)).card ≤ 2
          rwa [← Finset.filter_val, Finset.card_val]
        omega
      simp only [List.take_succ_cons, List.take_zero, List.sum_cons, List.sum_nil, add_zero]
      linarith
  have hsum : (L.take 3).sum = 98 / 65 := le_antisymm hupper hlower
  rw [hsum]
  norm_num

private lemma strictImprovementMatrix_row_sum_inl :
    ∀ b : Fin 2, (sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl b)).sum = 3 / 5 := by
  refine forall_fin_two ?_ ?_
  · rw [sum_rowOffDiag_eq, Finset.sum_eq_single (Sum.inl 1)]
    · rw [normPairCoherence_strictImprovementMatrix]
      norm_num
    · intro j hj hne
      have hj0 : j ≠ Sum.inl 0 := (Finset.mem_erase.mp hj).1
      clear hj
      rcases j with b' | o'
      · fin_cases b'
        · exact absurd rfl hj0
        · exact absurd rfl hne
      · cases o' <;> simp [normPairCoherence_strictImprovementMatrix]
    · simp
  · rw [sum_rowOffDiag_eq, Finset.sum_eq_single (Sum.inl 0)]
    · rw [normPairCoherence_strictImprovementMatrix]
      norm_num
    · intro j hj hne
      have hj1 : j ≠ Sum.inl 1 := (Finset.mem_erase.mp hj).1
      clear hj
      rcases j with b' | o'
      · fin_cases b'
        · exact absurd rfl hne
        · exact absurd rfl hj1
      · cases o' <;> simp [normPairCoherence_strictImprovementMatrix]
    · simp

private lemma strictImprovementMatrix_row_sum_inr_some (k : Fin 11) :
    (sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inr (some k))).sum =
      tailWeight k := by
  rw [sum_rowOffDiag_eq, Finset.sum_eq_single (Sum.inr none)]
  · rw [normPairCoherence_strictImprovementMatrix]
  · intro j hj hne
    have hjk : j ≠ Sum.inr (some k) := (Finset.mem_erase.mp hj).1
    rcases j with b' | o'
    · simp [normPairCoherence_strictImprovementMatrix]
    · rcases o' with _ | k'
      · exact absurd rfl hne
      · have hkk' : k ≠ k' := fun h ↦ hjk (congrArg (Sum.inr ∘ some) h.symm)
        simp [normPairCoherence_strictImprovementMatrix, hkk']
  · simp

/-- The row-wise top-`3` off-diagonal coherence average of `strictImprovementMatrix` is
`4 / 13`. -/
theorem rowTopAvgCoherence_strictImprovementMatrix_three :
    rowTopAvgCoherence strictImprovementMatrix 3 = 4 / 13 := by
  refine le_antisymm ?_ ?_
  · refine rowTopAvgCoherence_le_of_forall strictImprovementMatrix (by norm_num) (by norm_num) ?_
    intro i
    rcases i with b | o
    · have hle : ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl b)).take 3).sum ≤
          3 / 5 := by
        calc ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl b)).take 3).sum
            ≤ (sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl b)).sum :=
              sum_take_le_sum_of_nonneg (sortedRowOffDiagCoherence_nonneg _ _) 3
          _ = 3 / 5 := strictImprovementMatrix_row_sum_inl b
      linarith
    · rcases o with _ | k
      · have hall : ∀ x ∈ sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inr none),
            x ≤ 4 / 13 := by
          intro x hx
          have hmem : x ∈ (sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inr none) :
              Multiset ℝ) := hx
          rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
          obtain ⟨j, hj, rfl⟩ := hmem
          have hjne : Sum.inr none ≠ j := (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1.symm
          exact normPairCoherence_strictImprovement_ne_le_four_div_13 hjne
            (by simp) (by simp)
        have hle := sum_take_le_mul_of_le (by norm_num : (0 : ℝ) ≤ 4 / 13) hall 3
        linarith
      · have hle : ((sortedRowOffDiagCoherence strictImprovementMatrix
            (Sum.inr (some k))).take 3).sum ≤ 4 / 13 := by
          calc ((sortedRowOffDiagCoherence strictImprovementMatrix
                (Sum.inr (some k))).take 3).sum
              ≤ (sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inr (some k))).sum :=
                sum_take_le_sum_of_nonneg (sortedRowOffDiagCoherence_nonneg _ _) 3
            _ = tailWeight k := strictImprovementMatrix_row_sum_inr_some k
            _ ≤ 4 / 13 := tailWeight_le k
        linarith
  · let T : Finset (Fin 2 ⊕ Option (Fin 11)) :=
      {Sum.inr (some 1), Sum.inr (some 2), Sum.inr (some 3)}
    have hTsub : T ⊆ Finset.univ.erase (Sum.inr none) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, T] at hj
      rcases hj with rfl | rfl | rfl <;> simp
    have hTcard : T.card ≤ 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp
      · simp
    have hsum := sum_le_sum_take_sortedRowOffDiagCoherence strictImprovementMatrix
      (Sum.inr none) hTsub (p := 3) hTcard
    have hTsum : ∑ j ∈ T, normPairCoherence strictImprovementMatrix (Sum.inr none) j =
        12 / 13 := by
      have h1 : (Sum.inr (some 1) : Fin 2 ⊕ Option (Fin 11)) ∉
          ({Sum.inr (some 2), Sum.inr (some 3)} : Finset _) := by decide
      have h2 : (Sum.inr (some 2) : Fin 2 ⊕ Option (Fin 11)) ∉
          ({Sum.inr (some 3)} : Finset _) := by decide
      simp only [T, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton]
      simp only [normPairCoherence_strictImprovementMatrix, tailWeight]
      norm_num
    have hle := le_rowTopAvgCoherence_of_exists strictImprovementMatrix (p := 3) (by norm_num)
      (Sum.inr none)
    linarith

/-- At `K = 2`, `strictImprovementMatrix` satisfies `(2 * K - 1) * β_A(2 * K - 1) < 1`,
fails the global top-`(2 * K - 1)` coherence condition, fails the classical coherence condition,
and strictly separates all three bounds across `K = 2`. -/
theorem strictImprovementMatrix_bounds_strict_separation :
    ((2 * 2 - 1 : ℕ) : ℝ) * rowTopAvgCoherence strictImprovementMatrix (2 * 2 - 1) < 1 ∧
      1 ≤ ((2 * 2 - 1 : ℕ) : ℝ) * globalTopAvgCoherence strictImprovementMatrix (2 * 2 - 1) ∧
      1 ≤ ((2 * 2 - 1 : ℕ) : ℝ) * colCoherence strictImprovementMatrix ∧
      (1 + 1 / colCoherence strictImprovementMatrix) / 2 <
        (1 + 1 / globalTopAvgCoherence strictImprovementMatrix 3) / 2 ∧
      (1 + 1 / globalTopAvgCoherence strictImprovementMatrix 3) / 2 < (2 : ℝ) ∧
      (2 : ℝ) < (1 + 1 / rowTopAvgCoherence strictImprovementMatrix 3) / 2 := by
  rw [colCoherence_strictImprovementMatrix, globalTopAvgCoherence_strictImprovementMatrix_three,
    rowTopAvgCoherence_strictImprovementMatrix_three]
  norm_num

/-- Every `2`-sparse real signal in `ℝ^14` is uniquely determined by its `13` measurements under
`strictImprovementMatrix` via `eq_of_isSparse_of_improved_coherence_lt_one`. -/
theorem strictImprovementMatrix_two_sparse_unique :
    ∀ ⦃x y : (Fin 2 ⊕ Option (Fin 11)) → ℝ⦄,
      IsSparse x 2 → IsSparse y 2 →
      strictImprovementMatrix.mulVec x = strictImprovementMatrix.mulVec y → x = y := by
  intro x y hx hy hmul
  refine eq_of_isSparse_of_improved_coherence_lt_one
    isEnergyNormalized_strictImprovementMatrix (by decide : 1 ≤ 2) ?_ hx hy hmul
  rw [show 2 * 2 - 1 = 3 from rfl, rowTopAvgCoherence_strictImprovementMatrix_three]
  norm_num

/-- The row-wise top-`1` off-diagonal coherence average of `strictImprovementMatrix` is
`3 / 5`. -/
theorem rowTopAvgCoherence_strictImprovementMatrix_one :
    rowTopAvgCoherence strictImprovementMatrix 1 = 3 / 5 := by
  refine le_antisymm ?_ ?_
  · refine rowTopAvgCoherence_le_of_forall strictImprovementMatrix (by norm_num) (by norm_num) ?_
    intro i
    have hall : ∀ x ∈ sortedRowOffDiagCoherence strictImprovementMatrix i, x ≤ 3 / 5 := by
      intro x hx
      have hmem : x ∈ (sortedRowOffDiagCoherence strictImprovementMatrix i : Multiset ℝ) := hx
      rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
      obtain ⟨j, hj, rfl⟩ := hmem
      exact normPairCoherence_strictImprovement_ne_le_three_fifths
        (Finset.mem_erase.mp (Finset.mem_val.mp hj)).1.symm
    have hle := sum_take_le_mul_of_le (by norm_num : (0 : ℝ) ≤ 3 / 5) hall 1
    simpa using hle
  · have hsum := sum_le_sum_take_sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl 0)
      (T := {Sum.inl 1}) (by simp) (p := 1) (by simp)
    simp only [Finset.sum_singleton, normPairCoherence_strictImprovementMatrix] at hsum
    have hle := le_rowTopAvgCoherence_of_exists strictImprovementMatrix (p := 1) (by norm_num)
      (Sum.inl 0)
    norm_num at hsum
    linarith

/-- The second-row top-`2` off-diagonal coherence average of `strictImprovementMatrix` is
`3 / 10`. -/
theorem secondRowTopAvgCoherence_strictImprovementMatrix_two :
    secondRowTopAvgCoherence strictImprovementMatrix 2 = 3 / 10 := by
  have hrow_inl (b : Fin 2) :
      ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl b)).take 2).sum / 2 ≤
        3 / 10 := by
    calc ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl b)).take 2).sum / 2
        ≤ (sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl b)).sum / 2 := by
          gcongr; exact sum_take_le_sum_of_nonneg (sortedRowOffDiagCoherence_nonneg _ _) 2
      _ = (3 / 5) / 2 := by rw [strictImprovementMatrix_row_sum_inl]
      _ = 3 / 10 := by norm_num
  have hrow_inr_some (k : Fin 11) :
      ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inr (some k))).take 2).sum / 2 ≤
        3 / 10 := by
    calc ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inr (some k))).take 2).sum / 2
        ≤ (sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inr (some k))).sum / 2 := by
          gcongr; exact sum_take_le_sum_of_nonneg (sortedRowOffDiagCoherence_nonneg _ _) 2
      _ = tailWeight k / 2 := by rw [strictImprovementMatrix_row_sum_inr_some]
      _ ≤ (4 / 13) / 2 := by gcongr; exact tailWeight_le k
      _ ≤ 3 / 10 := by norm_num
  refine le_antisymm ?_ ?_
  · refine secondRowTopAvgCoherence_le_of_forall strictImprovementMatrix (by norm_num)
      (by norm_num) ?_
    intro i₁ i₂ hne
    rcases i₁ with b₁ | (_ | k₁)
    · exact min_le_of_left_le (hrow_inl b₁)
    · rcases i₂ with b₂ | (_ | k₂)
      · exact min_le_of_right_le (hrow_inl b₂)
      · exact absurd rfl hne
      · exact min_le_of_right_le (hrow_inr_some k₂)
    · exact min_le_of_left_le (hrow_inr_some k₁)
  · have h0 : (3 / 5 : ℝ) ≤
        ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl 0)).take 2).sum := by
      have h := sum_le_sum_take_sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl 0)
        (T := {Sum.inl 1}) (by simp) (p := 2) (by simp)
      simp only [Finset.sum_singleton, normPairCoherence_strictImprovementMatrix] at h
      norm_num at h
      exact h
    have h1 : (3 / 5 : ℝ) ≤
        ((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl 1)).take 2).sum := by
      have h := sum_le_sum_take_sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl 1)
        (T := {Sum.inl 0}) (by simp) (p := 2) (by simp)
      simp only [Finset.sum_singleton, normPairCoherence_strictImprovementMatrix] at h
      norm_num at h
      exact h
    have hle := le_secondRowTopAvgCoherence_of_exists strictImprovementMatrix (p := 2)
      (by norm_num) (i₁ := Sum.inl 0) (i₂ := Sum.inl 1) (by decide)
    have hmin : (3 / 10 : ℝ) ≤
        min (((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl 0)).take 2).sum / 2)
            (((sortedRowOffDiagCoherence strictImprovementMatrix (Sum.inl 1)).take 2).sum / 2) :=
      le_min (by linarith) (by linarith)
    linarith

/-- On `strictImprovementMatrix` at `K = 2`, the row-wise Gershgorin bound (`17 / 8`) strictly
exceeds the two-row coherence bound (`16 / 9`). -/
theorem strictImprovementMatrix_un2_gt_un4 :
    (1 + rowTopAvgCoherence strictImprovementMatrix (2 - 1)) /
        (rowTopAvgCoherence strictImprovementMatrix (2 - 1) +
          secondRowTopAvgCoherence strictImprovementMatrix 2) <
      (1 + 1 / rowTopAvgCoherence strictImprovementMatrix (2 * 2 - 1)) / 2 := by
  rw [show (2 - 1 : ℕ) = 1 from rfl, show (2 * 2 - 1 : ℕ) = 3 from rfl,
    rowTopAvgCoherence_strictImprovementMatrix_one,
    secondRowTopAvgCoherence_strictImprovementMatrix_two,
    rowTopAvgCoherence_strictImprovementMatrix_three]
  norm_num

end Papers.arxiv_2105_13198
