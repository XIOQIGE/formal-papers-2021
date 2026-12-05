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
# Equiangular Tight Frame Bound Coincidence

Formalization of the equiangular tight frame (ETF) coincidence theorem in Section 6
(`Improved Bound`, `Coherence_gersh_T.tex`, lines 243–245) of Stankovic (2021), *On the Sparsity
Bound for the Existence of a Unique Solution in Compressive Sensing by the Gershgorin Theorem*
(`arXiv:2105.13198v1`):

1. **Equiangular and ETF coherence coincidence**: for normalized equiangular matrices
   (`Matrix.IsEquiangular A 1 μ`) and normalized ETFs (`Matrix.IsETF A c 1 μ`), all coherence
   averages `colCoherence`, `rowTopAvgCoherence`, `globalTopAvgCoherence`, and
   `secondRowTopAvgCoherence` equal `μ` whenever `1 ≤ p ≤ Fintype.card n - 1`, and the two-row
   bound Eq. `\eqref{Un4}` equals `(1 + 1 / μ) / 2`.
2. **Concrete non-vacuity checks**: explicit `4 × 4` block-separation matrix (via `Matrix.of`,
   avoiding nested 2D array literals) and `Matrix.allOnesMatrix (Fin 1) (Fin 4)` ETF witness.

## Main declarations

- `isEnergyNormalized_of_isEquiangular`, `normPairCoherence_eq_of_isEquiangular`,
  `colCoherence_eq_of_isEquiangular`, `isEnergyNormalized_of_isETF`.
- `rowTopAvgCoherence_eq_of_isEquiangular`, `globalTopAvgCoherence_eq_of_isEquiangular`,
  `secondRowTopAvgCoherence_eq_of_isEquiangular`,
  `twoRowBound_eq_improved_bound_of_isEquiangular`, `etf_bounds_coincide`,
  `etf_bounds_coincide_of_isETF`.
- `exists_strict_improvement_witness`, `allOnesMatrix_fin_one_four_etf_bounds_coincide`.

## Source correspondence

- `Coherence_gersh_T.tex` (`arXiv:2105.13198v1`), Section 6
  (`Improved Bound`, lines 243–245, Eq. `\eqref{Un4}`).

## Formalization Notes

None in Section 6. All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2105_13198

open scoped InnerProductSpace Matrix

/-! ### Section 1: Equiangular tight frame (ETF) coincidence (Section 6, lines 243–245) -/

section ETFCoincidence

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m]

/-- Every `(1, μ)`-equiangular matrix is energy-normalized. -/
theorem isEnergyNormalized_of_isEquiangular {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) : IsEnergyNormalized A := by
  rw [isEnergyNormalized_iff]
  intro k
  exact (sq_eq_one_iff.mp (hA.norm_frameCol_sq k)).resolve_right (by
    have hnn := norm_nonneg (A.frameCol k)
    linarith)

/-- Distinct columns of a `(1, μ)`-equiangular matrix have normalized coherence `μ`. -/
theorem normPairCoherence_eq_of_isEquiangular {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) {i j : n} (hij : i ≠ j) :
    normPairCoherence A i j = μ := by
  rw [normPairCoherence_eq_norm_inner_of_isEnergyNormalized
    (isEnergyNormalized_of_isEquiangular hA), hA.norm_inner_frameCol_of_ne hij]

/-- On a nontrivial column index type, a `(1, μ)`-equiangular matrix has `colCoherence A = μ`. -/
theorem colCoherence_eq_of_isEquiangular [Nontrivial n] {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) : colCoherence A = μ := by
  refine le_antisymm ?_ ?_
  · exact (colCoherence_le_iff A hA.coherence_nonneg).mpr
      fun i j hij ↦ (normPairCoherence_eq_of_isEquiangular hA hij).le
  · obtain ⟨i, j, hij⟩ := exists_pair_ne n
    calc μ = normPairCoherence A i j := (normPairCoherence_eq_of_isEquiangular hA hij).symm
      _ ≤ colCoherence A := normPairCoherence_le_colCoherence A hij

omit [RCLike 𝕜] [Fintype m] in
private lemma sum_eq_length_mul_of_forall_eq {μ : ℝ} :
    ∀ (l : List ℝ), (∀ x ∈ l, x = μ) → l.sum = (l.length : ℝ) * μ
  | [], _ => by simp
  | x :: xs, hx => by
    have hx0 : x = μ := hx x (by simp)
    have hxs : xs.sum = (xs.length : ℝ) * μ :=
      sum_eq_length_mul_of_forall_eq xs fun y hy ↦ hx y (List.mem_cons_of_mem x hy)
    simp only [List.sum_cons, List.length_cons, Nat.cast_succ, hx0, hxs]
    ring

section WithFintypeN

variable [Fintype n]

/-- Every `(c, 1, μ)`-ETF is energy-normalized. -/
theorem isEnergyNormalized_of_isETF [DecidableEq m] {A : Matrix m n 𝕜} {c μ : ℝ}
    (hA : A.IsETF c 1 μ) : IsEnergyNormalized A :=
  isEnergyNormalized_of_isEquiangular hA.isEquiangular

private lemma row_take_avg_eq_of_isEquiangular [DecidableEq n] {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) {p : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ Fintype.card n - 1) (i : n) :
    ((sortedRowOffDiagCoherence A i).take p).sum / (p : ℝ) = μ := by
  have hall : ∀ x ∈ (sortedRowOffDiagCoherence A i).take p, x = μ := by
    intro x hx
    have hmem : x ∈ (sortedRowOffDiagCoherence A i : Multiset ℝ) := List.mem_of_mem_take hx
    rw [sortedRowOffDiagCoherence_perm, Multiset.mem_map] at hmem
    obtain ⟨j, hj, rfl⟩ := hmem
    exact normPairCoherence_eq_of_isEquiangular hA (Finset.mem_erase.mp hj).1.symm
  have hlen : ((sortedRowOffDiagCoherence A i).take p).length = p := by
    rw [List.length_take, sortedRowOffDiagCoherence_length, Nat.min_eq_left hp₂]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [sum_eq_length_mul_of_forall_eq _ hall, hlen, mul_div_cancel_left₀ _ hp_ne]

/-- For a `(1, μ)`-equiangular matrix and `1 ≤ p ≤ Fintype.card n - 1`,
`rowTopAvgCoherence A p = μ`. -/
theorem rowTopAvgCoherence_eq_of_isEquiangular [DecidableEq n] {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) {p : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ Fintype.card n - 1) :
    rowTopAvgCoherence A p = μ := by
  have hcard_gt : 1 < Fintype.card n := by omega
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp hcard_gt
  have i₀ : n := Classical.arbitrary n
  refine le_antisymm ((rowTopAvgCoherence_le_colCoherence A p).trans_eq
    (colCoherence_eq_of_isEquiangular hA)) ?_
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have htake := sum_take_sortedRowOffDiagCoherence_le_mul_rowTopAvgCoherence A i₀ p
  rw [mul_comm, ← div_le_iff₀ hp_pos] at htake
  rw [row_take_avg_eq_of_isEquiangular hA hp₁ hp₂ i₀] at htake
  exact htake

/-- For a `(1, μ)`-equiangular matrix and `1 ≤ p ≤ Fintype.card n - 1`,
`globalTopAvgCoherence A p = μ`. -/
theorem globalTopAvgCoherence_eq_of_isEquiangular {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) {p : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ Fintype.card n - 1) :
    globalTopAvgCoherence A p = μ := by
  classical
  have hcard_gt : 1 < Fintype.card n := by omega
  have : Nonempty n := Fintype.card_pos_iff.mp (by omega)
  let i₀ : n := Classical.arbitrary n
  let f : n ↪ n × n := ⟨fun j ↦ (i₀, j), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : (Finset.univ.erase i₀).map f ⊆ Finset.univ.offDiag := by
    intro q hq
    rw [Finset.mem_map] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    exact Finset.mem_offDiag.mpr
      ⟨Finset.mem_univ i₀, Finset.mem_univ j, (Finset.mem_erase.mp hj).1.symm⟩
  have hlen_ge : p ≤ (sortedGlobalOffDiagCoherence A).length := by
    calc p ≤ Fintype.card n - 1 := hp₂
      _ = (Finset.univ.erase i₀).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]
      _ = ((Finset.univ.erase i₀).map f).card := (Finset.card_map f).symm
      _ ≤ Finset.univ.offDiag.card := Finset.card_le_card hsub
      _ = (sortedGlobalOffDiagCoherence A).length := by
          rw [← Multiset.coe_card, sortedGlobalOffDiagCoherence_perm, Multiset.card_map,
            Finset.card_def]
  have hall : ∀ x ∈ (sortedGlobalOffDiagCoherence A).take p, x = μ := by
    intro x hx
    have hmem : x ∈ (sortedGlobalOffDiagCoherence A : Multiset ℝ) := List.mem_of_mem_take hx
    rw [sortedGlobalOffDiagCoherence_perm, Multiset.mem_map] at hmem
    obtain ⟨q, hq, rfl⟩ := hmem
    exact normPairCoherence_eq_of_isEquiangular hA (Finset.mem_offDiag.mp hq).2.2
  have hlen : ((sortedGlobalOffDiagCoherence A).take p).length = p := by
    rw [List.length_take, Nat.min_eq_left hlen_ge]
  have hp_ne : p ≠ 0 := by omega
  have hpR_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_ne
  rw [globalTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim,
    sum_eq_length_mul_of_forall_eq _ hall, hlen, mul_div_cancel_left₀ _ hpR_ne]

/-- For a `(1, μ)`-equiangular matrix and `1 ≤ p ≤ Fintype.card n - 1`,
`secondRowTopAvgCoherence A p = μ`. -/
theorem secondRowTopAvgCoherence_eq_of_isEquiangular [DecidableEq n] {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) {p : ℕ} (hp₁ : 1 ≤ p) (hp₂ : p ≤ Fintype.card n - 1) :
    secondRowTopAvgCoherence A p = μ := by
  have hcard_gt : 1 < Fintype.card n := by omega
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp hcard_gt
  refine le_antisymm ((secondRowTopAvgCoherence_le_rowTopAvgCoherence A p).trans_eq
    (rowTopAvgCoherence_eq_of_isEquiangular hA hp₁ hp₂)) ?_
  obtain ⟨i₁, i₂, hi₁₂⟩ := exists_pair_ne n
  have hp_ne : p ≠ 0 := by omega
  rw [secondRowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ (hp_ne h).elim]
  refine le_csSup (bddAbove_secondRowTopAvgCoherence_set A p) (Set.mem_insert_of_mem 0 ?_)
  refine ⟨i₁, i₂, hi₁₂, ?_⟩
  rw [row_take_avg_eq_of_isEquiangular hA hp₁ hp₂ i₁,
    row_take_avg_eq_of_isEquiangular hA hp₁ hp₂ i₂, min_self]

/-- On a `(1, μ)`-equiangular matrix with `0 < μ`, `2 ≤ K`, and `2 * K ≤ Fintype.card n`, the
two-row bound (Eq. `\eqref{Un4}`) coincides with `(1 + 1 / μ) / 2` (Section 6, lines 243–245). -/
theorem twoRowBound_eq_improved_bound_of_isEquiangular [DecidableEq n] {A : Matrix m n 𝕜}
    {μ : ℝ} (hA : A.IsEquiangular 1 μ) (hμ : 0 < μ) {K : ℕ} (hK : 2 ≤ K)
    (hn : 2 * K ≤ Fintype.card n) :
    (1 + rowTopAvgCoherence A (K - 1)) /
        (rowTopAvgCoherence A (K - 1) + secondRowTopAvgCoherence A K) =
      (1 + 1 / μ) / 2 := by
  have hβ : rowTopAvgCoherence A (K - 1) = μ :=
    rowTopAvgCoherence_eq_of_isEquiangular hA (by omega) (by omega)
  have hγ : secondRowTopAvgCoherence A K = μ :=
    secondRowTopAvgCoherence_eq_of_isEquiangular hA (by omega) (by omega)
  rw [hβ, hγ]
  field_simp [hμ.ne']
  ring

/-- Complete ETF bound coincidence (Section 6, lines 243–245): for any `(1, μ)`-equiangular
matrix with `0 < μ`, `2 ≤ K`, and `2 * K ≤ Fintype.card n`, all coherence indices equal `μ` and
Eq. `\eqref{Un4}` equals `(1 + 1 / μ) / 2`. -/
theorem etf_bounds_coincide [DecidableEq n] {A : Matrix m n 𝕜} {μ : ℝ}
    (hA : A.IsEquiangular 1 μ) (hμ : 0 < μ) {K : ℕ} (hK : 2 ≤ K)
    (hn : 2 * K ≤ Fintype.card n) :
    colCoherence A = μ ∧
      rowTopAvgCoherence A (K - 1) = μ ∧
      secondRowTopAvgCoherence A K = μ ∧
      globalTopAvgCoherence A (2 * K - 1) = μ ∧
      rowTopAvgCoherence A (2 * K - 1) = μ ∧
      (1 + rowTopAvgCoherence A (K - 1)) /
          (rowTopAvgCoherence A (K - 1) + secondRowTopAvgCoherence A K) =
        (1 + 1 / μ) / 2 := by
  have hcard_gt : 1 < Fintype.card n := by omega
  have : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp hcard_gt
  exact ⟨colCoherence_eq_of_isEquiangular hA,
    rowTopAvgCoherence_eq_of_isEquiangular hA (by omega) (by omega),
    secondRowTopAvgCoherence_eq_of_isEquiangular hA (by omega) (by omega),
    globalTopAvgCoherence_eq_of_isEquiangular hA (by omega) (by omega),
    rowTopAvgCoherence_eq_of_isEquiangular hA (by omega) (by omega),
    twoRowBound_eq_improved_bound_of_isEquiangular hA hμ hK hn⟩

/-- Corollary of `etf_bounds_coincide` for a normalized equiangular tight frame
`Matrix.IsETF A c 1 μ`. -/
theorem etf_bounds_coincide_of_isETF [DecidableEq m] [DecidableEq n] {A : Matrix m n 𝕜}
    {c μ : ℝ} (hA : A.IsETF c 1 μ) (hμ : 0 < μ) {K : ℕ} (hK : 2 ≤ K)
    (hn : 2 * K ≤ Fintype.card n) :
    colCoherence A = μ ∧
      rowTopAvgCoherence A (K - 1) = μ ∧
      secondRowTopAvgCoherence A K = μ ∧
      globalTopAvgCoherence A (2 * K - 1) = μ ∧
      rowTopAvgCoherence A (2 * K - 1) = μ ∧
      (1 + rowTopAvgCoherence A (K - 1)) /
          (rowTopAvgCoherence A (K - 1) + secondRowTopAvgCoherence A K) =
        (1 + 1 / μ) / 2 :=
  etf_bounds_coincide hA.isEquiangular hμ hK hn

end WithFintypeN

end ETFCoincidence

/-! ### Section 2: Non-vacuity and strict separation witnesses -/

section Witnesses

private noncomputable def blockSeparationMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => 4 / 5
    | 1, 1 => 3 / 5
    | 2, 2 => 1
    | 3, 3 => 1
    | _, _ => 0

private lemma blockSeparationMatrix_norm_frameCol (j : Fin 4) :
    ‖blockSeparationMatrix.frameCol j‖ = 1 := by
  have hsq : ‖blockSeparationMatrix.frameCol j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    fin_cases j <;> simp [blockSeparationMatrix]
    norm_num
  have hnn := norm_nonneg (blockSeparationMatrix.frameCol j)
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)

private lemma blockSeparationMatrix_isEnergyNormalized :
    IsEnergyNormalized blockSeparationMatrix := by
  rw [isEnergyNormalized_iff]
  exact blockSeparationMatrix_norm_frameCol

private lemma blockSeparationMatrix_normPairCoherence (i j : Fin 4) :
    normPairCoherence blockSeparationMatrix i j =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 4 / 5
      else if i = j then 1
      else 0 := by
  rw [normPairCoherence_eq_norm_inner_of_isEnergyNormalized
    blockSeparationMatrix_isEnergyNormalized]
  fin_cases i <;> fin_cases j <;>
    (rw [PiLp.inner_apply, Fin.sum_univ_four]; simp [blockSeparationMatrix])
  norm_num

/-- Non-vacuity and strict separation witness for Section 6: there exists an energy-normalized
`4 × 4` matrix `A` with `rowTopAvgCoherence A 3 = 4 / 15 < globalTopAvgCoherence A 3 = 8 / 15 <
colCoherence A = 4 / 5`, so `K = 2` satisfies the improved bound `\eqref{Un2}` (giving
uniqueness of every `2`-sparse solution) while failing both `\eqref{Un1}` and `\eqref{Un3}`. -/
theorem exists_strict_improvement_witness :
    ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      IsEnergyNormalized A ∧
        rowTopAvgCoherence A 3 = 4 / 15 ∧
        globalTopAvgCoherence A 3 = 8 / 15 ∧
        colCoherence A = 4 / 5 ∧
        (2 : ℝ) < (1 + 1 / rowTopAvgCoherence A 3) / 2 ∧
        ¬ ((2 : ℝ) < (1 + 1 / globalTopAvgCoherence A 3) / 2) ∧
        ¬ ((2 : ℝ) < (1 + 1 / colCoherence A) / 2) := by
  have hμ : colCoherence blockSeparationMatrix = 4 / 5 := by
    refine le_antisymm ((colCoherence_le_iff _ (by norm_num)).mpr fun i j hij ↦ ?_) ?_
    · rw [blockSeparationMatrix_normPairCoherence]
      split_ifs <;> norm_num
    · have h01 := normPairCoherence_le_colCoherence blockSeparationMatrix
        (by decide : (0 : Fin 4) ≠ 1)
      simpa [blockSeparationMatrix_normPairCoherence] using h01
  have hrow (i : Fin 4) :
      ((sortedRowOffDiagCoherence blockSeparationMatrix i).take 3).sum / (3 : ℝ) =
        if i = 0 ∨ i = 1 then 4 / 15 else 0 := by
    have hlen : (sortedRowOffDiagCoherence blockSeparationMatrix i).length ≤ 3 := by
      rw [sortedRowOffDiagCoherence_length, Fintype.card_fin]
    rw [List.take_of_length_le hlen]
    have hsum : (sortedRowOffDiagCoherence blockSeparationMatrix i).sum =
        ∑ j ∈ Finset.univ.erase i, normPairCoherence blockSeparationMatrix i j := by
      rw [← Multiset.sum_coe, sortedRowOffDiagCoherence_perm]
      rfl
    rw [hsum]
    fin_cases i <;>
      simp [Fin.sum_univ_four, Finset.sum_erase_eq_sub,
        blockSeparationMatrix_normPairCoherence] <;>
      norm_num
  have hβ : rowTopAvgCoherence blockSeparationMatrix 3 = 4 / 15 := by
    refine le_antisymm ?_ ?_
    · rw [rowTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ by omega]
      refine csSup_le (Set.insert_nonempty 0 _) ?_
      rintro c (rfl | ⟨i, rfl⟩)
      · norm_num
      · simpa only [Nat.cast_ofNat] using (hrow i).le.trans (by split_ifs <;> norm_num)
    · have h0 := sum_take_sortedRowOffDiagCoherence_le_mul_rowTopAvgCoherence
        blockSeparationMatrix 0 3
      rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < (3 : ℕ))] at h0
      have h0' : ((sortedRowOffDiagCoherence blockSeparationMatrix 0).take 3).sum / (3 : ℝ) ≤
          rowTopAvgCoherence blockSeparationMatrix 3 := by
        simpa only [Nat.cast_ofNat] using h0
      simpa [hrow 0] using h0'
  have hglobal_sum :
      (sortedGlobalOffDiagCoherence blockSeparationMatrix).sum = 8 / 5 := by
    have hsum : (sortedGlobalOffDiagCoherence blockSeparationMatrix).sum =
        ∑ q : Fin 4 × Fin 4,
          if q.1 ≠ q.2 then normPairCoherence blockSeparationMatrix q.1 q.2 else 0 := by
      rw [← Multiset.sum_coe, sortedGlobalOffDiagCoherence_perm]
      have h1 : ((Finset.univ : Finset (Fin 4)).offDiag.val.map
          (fun q ↦ normPairCoherence blockSeparationMatrix q.1 q.2)).sum =
          ∑ q ∈ (Finset.univ : Finset (Fin 4)).offDiag,
            normPairCoherence blockSeparationMatrix q.1 q.2 := rfl
      have hoff : (Finset.univ : Finset (Fin 4)).offDiag =
          (Finset.univ : Finset (Fin 4 × Fin 4)).filter fun q ↦ q.1 ≠ q.2 := by
        ext q
        simp [Finset.mem_offDiag]
      rw [h1, hoff, Finset.sum_filter]
    rw [hsum, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, blockSeparationMatrix_normPairCoherence]
    norm_num
  have hα_sum : ((sortedGlobalOffDiagCoherence blockSeparationMatrix).take 3).sum = 8 / 5 := by
    refine le_antisymm ?_ ?_
    · have htake_drop :
          ((sortedGlobalOffDiagCoherence blockSeparationMatrix).take 3).sum +
            ((sortedGlobalOffDiagCoherence blockSeparationMatrix).drop 3).sum =
            (sortedGlobalOffDiagCoherence blockSeparationMatrix).sum := by
        rw [← List.sum_append, List.take_append_drop]
      have hdrop_nn : 0 ≤ ((sortedGlobalOffDiagCoherence blockSeparationMatrix).drop 3).sum :=
        List.sum_nonneg fun x hx ↦
          sortedGlobalOffDiagCoherence_nonneg _ x (List.mem_of_mem_drop hx)
      linarith
    · let S₂ : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 0)}
      have hsub : S₂ ⊆ (Finset.univ : Finset (Fin 4)).offDiag := by
        intro q hq
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp [Finset.mem_offDiag]
      let M : Multiset ℝ := S₂.val.map fun q ↦ normPairCoherence blockSeparationMatrix q.1 q.2
      have hM : M ≤ (sortedGlobalOffDiagCoherence blockSeparationMatrix : Multiset ℝ) := by
        rw [sortedGlobalOffDiagCoherence_perm]
        exact Multiset.map_le_map (Finset.val_le_iff.mpr hsub)
      have hcard : Multiset.card M ≤ 3 := by
        simp [M, S₂]
      have hMsum : M.sum = 8 / 5 := by
        have h1 : M.sum = ∑ q ∈ S₂, normPairCoherence blockSeparationMatrix q.1 q.2 := rfl
        rw [h1]
        simp [S₂, blockSeparationMatrix_normPairCoherence]
        norm_num
      rw [← hMsum]
      exact multiset_sum_le_take_sum_of_le (sortedGlobalOffDiagCoherence_pairwise _)
        (sortedGlobalOffDiagCoherence_nonneg _) hM hcard
  have hα : globalTopAvgCoherence blockSeparationMatrix 3 = 8 / 15 := by
    rw [globalTopAvgCoherence_def, ite_eq_right_iff.mpr fun h ↦ by omega, hα_sum]
    norm_num
  refine ⟨blockSeparationMatrix, blockSeparationMatrix_isEnergyNormalized, hβ, hα, hμ, ?_, ?_, ?_⟩
  · rw [hβ]; norm_num
  · rw [hα]; norm_num
  · rw [hμ]; norm_num

/-- Non-vacuity check for `etf_bounds_coincide_of_isETF` using the `(4, 1, 1)`-ETF
`Matrix.allOnesMatrix (Fin 1) (Fin 4)` over `ℝ`. -/
theorem allOnesMatrix_fin_one_four_etf_bounds_coincide :
    colCoherence (Matrix.allOnesMatrix (Fin 1) (Fin 4) : Matrix (Fin 1) (Fin 4) ℝ) = 1 ∧
      rowTopAvgCoherence (Matrix.allOnesMatrix (Fin 1) (Fin 4) : Matrix (Fin 1) (Fin 4) ℝ) 1 = 1 ∧
      secondRowTopAvgCoherence
        (Matrix.allOnesMatrix (Fin 1) (Fin 4) : Matrix (Fin 1) (Fin 4) ℝ) 2 = 1 ∧
      globalTopAvgCoherence
        (Matrix.allOnesMatrix (Fin 1) (Fin 4) : Matrix (Fin 1) (Fin 4) ℝ) 3 = 1 ∧
      rowTopAvgCoherence
        (Matrix.allOnesMatrix (Fin 1) (Fin 4) : Matrix (Fin 1) (Fin 4) ℝ) 3 = 1 := by
  have hetf := Matrix.isETF_allOnesMatrix_fin_one_four (𝕜 := ℝ)
  have h := etf_bounds_coincide_of_isETF hetf one_pos (K := 2) (le_refl 2) (by decide)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

end Witnesses

end Papers.arxiv_2105_13198
