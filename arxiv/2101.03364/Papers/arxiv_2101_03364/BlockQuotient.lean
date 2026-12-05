module

/- Source paper attribution (adapted work):
Authors: Santanu Mandal and Ranjit Mehatari
Title: "On the Seidel spectrum of threshold graphs"
Source: arXiv:2101.03364 (v1), https://arxiv.org/abs/2101.03364
Copyright (c) 2021 Santanu Mandal and Ranjit Mehatari (retained under CC BY 4.0).
License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (Section 5).
Adaptation: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original authors is implied. -/

public import Papers.arxiv_2101_03364.Basic

/-!
# Block Seidel Matrix, Equitable Quotient `Q_S`, Diagonalizability, and Lifting

Block-run equitable partition, lift matrix `P`, quotient matrix `Q_S`, diagonalizability,
multiplicity identity, eigenvector lifting, and a shared `4 × 4` determinant expansion for
Section 3.1 of Santanu Mandal and Ranjit Mehatari, *On the Seidel spectrum of threshold graphs*
(`arXiv:2101.03364v1`).

## Main declarations

1. **Block Seidel matrix, equitable lift `P`, and quotient matrix `Q_S`**:
   - `blockPartSize`, `blockPartSize_two_mul`, `blockPartSize_two_mul_add_one`,
     `one_le_blockPartSize`, `sum_blockPartSize_eq`, `sum_blockPartSize_eq_length`.
   - `blockSeidelMatrix`, `isSymm_blockSeidelMatrix`, `isHermitian_blockSeidelMatrix`,
     `seidelQuotientMatrix`, `seidelQuotientMatrix_apply`, `seidelQuotientMatrix_diag_even`,
     `seidelQuotientMatrix_diag_odd`.
   - `blockSigmaEquiv`, `blockSigmaEquiv_lt_iff`, `getElem_blockBinaryString_blockSigmaEquiv`,
     `seidelMatrix_creationThresholdGraph_blockBinaryString_reindex`.
   - `seidelLiftMatrix`, `seidelLiftMatrix_mulVec_blockSigmaEquiv`,
     `seidelMatrix_mul_seidelLiftMatrix`, `seidelLiftMatrix_mulVec_ne_zero`,
     `seidelMatrix_mulVec_seidelLiftMatrix`, `charpoly_seidelMatrix_blockBinaryString`,
     `seidelSpectrumMultiset_blockBinaryString`, `splits_charpoly_seidelQuotientMatrix`.
2. **Quotient diagonalizability, multiplicity identity, and eigenvector lifting**:
   - `theorem_3_1_seidelQuotientMatrix_diagonalizable`,
     `seidelQuotientMatrix_count_roots_eq_finrank_ker`,
     `seidelQuotientMatrix_eigenvector_lifts`.
3. **Explicit `4 × 4` determinant expansion**:
   - `det_fin_four`.
4. **Concrete sanity witness**:
   - `charpoly_seidelMatrix_blockBinaryString_two_two`.

## Source correspondence

From `Seidel_Threshold_21_01_09_RM.tex`:
- Section 3.1 (lines 316–338, 351–354): `blockPartSize`, `blockSeidelMatrix`,
  `seidelQuotientMatrix`, `blockSigmaEquiv`, `seidelLiftMatrix`,
  `seidelMatrix_mul_seidelLiftMatrix`, `charpoly_seidelMatrix_blockBinaryString`,
  `seidelSpectrumMultiset_blockBinaryString`, `splits_charpoly_seidelQuotientMatrix`.
- Section 3.1 (lines 342–354): `theorem_3_1_seidelQuotientMatrix_diagonalizable`,
  `seidelQuotientMatrix_count_roots_eq_finrank_ker`, `seidelQuotientMatrix_eigenvector_lifts`.

## Formalization notes

- In Section 3.1 (line 333 of `Seidel_Threshold_21_01_09_RM.tex`), the `(3, 2k)` entry of `Q_S` is
  printed as `t_k` whereas the corresponding block of `S` (line 321) is `-J_{s_2 × t_k}`, so the
  true quotient entry is `-t_k` (`seidelQuotientMatrix`).
- In Section 3.1 (line 351), the `n × 2k` lift matrix `P` describes each block indicator column
  as a "row"; `seidelLiftMatrix` places the block indicator vectors in the columns of `P`.
-/

public section

namespace Papers.arxiv_2101_03364

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 1. Block Seidel Matrix, Equitable Lift `P`, and Quotient Matrix `Q_S` -/

section BlockSeidelQuotient

private def finTwoMulEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun m := (⟨m.1 / 2, by omega⟩, ⟨m.1 % 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv m := by ext; dsimp; omega

@[to_additive sum_fin_two_mul]
private lemma prod_fin_two_mul {k : ℕ} {M : Type*} [CommMonoid M] (f : Fin (2 * k) → M) :
    ∏ m : Fin (2 * k), f m =
      ∏ i : Fin k, (f ⟨2 * i.1, by omega⟩ * f ⟨2 * i.1 + 1, by omega⟩) := by
  rw [← (finTwoMulEquiv k).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fin.prod_univ_two]; rfl

/-- Sizes of the `2 * k` alternating vertex blocks `s_0, t_0, s_1, t_1, ..., s_{k-1}, t_{k-1}`
in `blockBinaryString s t`. -/
@[expose] def blockPartSize {k : ℕ} (s t : Fin k → ℕ) (m : Fin (2 * k)) : ℕ :=
  if Even m.1 then s ⟨m.1 / 2, by omega⟩ else t ⟨m.1 / 2, by omega⟩

/-- Definitional unfolding of `blockPartSize`. -/
theorem blockPartSize_def {k : ℕ} (s t : Fin k → ℕ) (m : Fin (2 * k)) :
    blockPartSize s t m = if Even m.1 then s ⟨m.1 / 2, by omega⟩ else t ⟨m.1 / 2, by omega⟩ :=
  rfl

/-- At an even block index `2 * i`, `blockPartSize s t` equals `s i`. -/
@[simp, grind =]
theorem blockPartSize_two_mul {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) :
    blockPartSize s t ⟨2 * i.1, by omega⟩ = s i := by simp [blockPartSize_def]

/-- At an odd block index `2 * i + 1`, `blockPartSize s t` equals `t i`. -/
@[simp, grind =]
theorem blockPartSize_two_mul_add_one {k : ℕ} (s t : Fin k → ℕ) (i : Fin k) :
    blockPartSize s t ⟨2 * i.1 + 1, by omega⟩ = t i := by
  rw [blockPartSize_def]
  split_ifs with h
  · obtain ⟨r, hr⟩ := h; dsimp at hr; omega
  · congr 1; ext; dsimp; omega

/-- When `∀ i, 1 ≤ s i` and `∀ i, 1 ≤ t i`, every block size `blockPartSize s t m` is at least `1`.
-/
theorem one_le_blockPartSize {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (m : Fin (2 * k)) :
    1 ≤ blockPartSize s t m := by
  rw [blockPartSize_def]; split_ifs <;> [exact hs _; exact ht _]

/-- The sum of all `2 * k` block sizes `blockPartSize s t m` equals `∑ i, (s i + t i)`. -/
theorem sum_blockPartSize_eq {k : ℕ} (s t : Fin k → ℕ) :
    ∑ m : Fin (2 * k), blockPartSize s t m = ∑ i : Fin k, (s i + t i) := by
  rw [sum_fin_two_mul]; simp

/-- The sum of all `2 * k` block sizes equals `(blockBinaryString s t).length`. -/
theorem sum_blockPartSize_eq_length {k : ℕ} (s t : Fin k → ℕ) :
    ∑ m : Fin (2 * k), blockPartSize s t m = (blockBinaryString s t).length := by
  rw [sum_blockPartSize_eq, length_blockBinaryString]

/-- The block-equitable real Seidel matrix on `Σ m : Fin (2 * k), Fin (blockPartSize s t m)`
corresponding to the block-run creation sequence `blockBinaryString s t`. -/
def blockSeidelMatrix {k : ℕ} (s t : Fin k → ℕ) :
    Matrix (Σ m : Fin (2 * k), Fin (blockPartSize s t m))
      (Σ m : Fin (2 * k), Fin (blockPartSize s t m)) ℝ :=
  Matrix.shiftedBlockEquitableMatrix (blockPartSize s t) (fun _ ↦ 0)
    (fun m ↦ if Even m.1 then 1 else -1)
    (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1)

/-- Definitional unfolding of `blockSeidelMatrix`. -/
theorem blockSeidelMatrix_def {k : ℕ} (s t : Fin k → ℕ) :
    blockSeidelMatrix s t =
      Matrix.shiftedBlockEquitableMatrix (blockPartSize s t) (fun _ ↦ 0)
        (fun m ↦ if Even m.1 then 1 else -1)
        (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1) := by
  delta blockSeidelMatrix; rfl

/-- Entrywise formula for `blockSeidelMatrix`. -/
@[simp, grind =]
theorem blockSeidelMatrix_apply {k : ℕ} (s t : Fin k → ℕ)
    (u v : Σ m : Fin (2 * k), Fin (blockPartSize s t m)) :
    blockSeidelMatrix s t u v =
      if u = v then 0 else if Even (max u.1.1 v.1.1) then 1 else -1 := by
  rw [blockSeidelMatrix_def, Matrix.shiftedBlockEquitableMatrix_apply]
  by_cases huv : u = v
  · simp [huv]
  · by_cases hfst : u.1 = v.1 <;> simp [huv, hfst]

/-- `blockSeidelMatrix s t` is symmetric. -/
theorem isSymm_blockSeidelMatrix {k : ℕ} (s t : Fin k → ℕ) :
    (blockSeidelMatrix s t).IsSymm := by
  rw [blockSeidelMatrix_def]
  exact Matrix.isSymm_shiftedBlockEquitableMatrix _ _ _ (by ext m₁ m₂; simp [max_comm])

/-- `blockSeidelMatrix s t` is Hermitian. -/
theorem isHermitian_blockSeidelMatrix {k : ℕ} (s t : Fin k → ℕ) :
    (blockSeidelMatrix s t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_blockSeidelMatrix s t)

/-- The `(2 * k) × (2 * k)` Seidel quotient matrix `Q_S` of `blockSeidelMatrix s t`. -/
def seidelQuotientMatrix {k : ℕ} (s t : Fin k → ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  Matrix.shiftedBlockEquitableQuotient (blockPartSize s t) (fun _ ↦ 0)
    (fun m ↦ if Even m.1 then 1 else -1)
    (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1)

/-- Definitional unfolding of `seidelQuotientMatrix`. -/
theorem seidelQuotientMatrix_def {k : ℕ} (s t : Fin k → ℕ) :
    seidelQuotientMatrix s t =
      Matrix.shiftedBlockEquitableQuotient (blockPartSize s t) (fun _ ↦ 0)
        (fun m ↦ if Even m.1 then 1 else -1)
        (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1) := by
  delta seidelQuotientMatrix; rfl

/-- Entrywise formula for `seidelQuotientMatrix`: `((blockPartSize s t m - 1 : ℕ) : ℝ)`
(resp. `-((blockPartSize s t m - 1 : ℕ) : ℝ)`) on even (resp. odd) diagonal entries, and
`± (blockPartSize s t n : ℝ)` off the diagonal according to the parity of `max m.1 n.1`. -/
@[simp, grind =]
theorem seidelQuotientMatrix_apply {k : ℕ} (s t : Fin k → ℕ) (m n : Fin (2 * k)) :
    seidelQuotientMatrix s t m n =
      if m = n then
        if Even m.1 then ((blockPartSize s t m - 1 : ℕ) : ℝ)
        else -((blockPartSize s t m - 1 : ℕ) : ℝ)
      else
        if Even (max m.1 n.1) then (blockPartSize s t n : ℝ) else -(blockPartSize s t n : ℝ) := by
  rw [seidelQuotientMatrix_def, Matrix.shiftedBlockEquitableQuotient_apply]
  by_cases hmn : m = n
  · subst hmn; by_cases hm : Even m.1 <;> simp [hm]
  · by_cases hmax : Even (max m.1 n.1) <;> simp [hmn, hmax]

/-- On an even diagonal entry `⟨2 * i.1, _⟩`, when `1 ≤ s i`, `seidelQuotientMatrix s t` equals
`(s i : ℝ) - 1`. -/
theorem seidelQuotientMatrix_diag_even {k : ℕ} {s t : Fin k → ℕ} {i : Fin k} (hs : 1 ≤ s i) :
    seidelQuotientMatrix s t ⟨2 * i.1, by omega⟩ ⟨2 * i.1, by omega⟩ = (s i : ℝ) - 1 := by
  simp only [seidelQuotientMatrix_apply, ↓reduceIte, even_two, Even.mul_right,
    blockPartSize_two_mul]
  rw [Nat.cast_sub hs, Nat.cast_one]

/-- On an odd diagonal entry `⟨2 * i.1 + 1, _⟩`, when `1 ≤ t i`, `seidelQuotientMatrix s t` equals
`-((t i : ℝ) - 1)`. -/
theorem seidelQuotientMatrix_diag_odd {k : ℕ} {s t : Fin k → ℕ} {i : Fin k} (ht : 1 ≤ t i) :
    seidelQuotientMatrix s t ⟨2 * i.1 + 1, by omega⟩ ⟨2 * i.1 + 1, by omega⟩ =
      -((t i : ℝ) - 1) := by
  simp only [seidelQuotientMatrix_apply, ↓reduceIte, Nat.not_even_two_mul_add_one,
    blockPartSize_two_mul_add_one]
  rw [Nat.cast_sub ht, Nat.cast_one]

/-- Order-preserving bijection between the block-sigma index type
`Σ m : Fin (2 * k), Fin (blockPartSize s t m)` and `Fin (blockBinaryString s t).length`. -/
@[expose] def blockSigmaEquiv {k : ℕ} (s t : Fin k → ℕ) :
    (Σ m : Fin (2 * k), Fin (blockPartSize s t m)) ≃ Fin (blockBinaryString s t).length :=
  finSigmaFinEquiv.trans (finCongr (sum_blockPartSize_eq_length s t))

private lemma val_blockSigmaEquiv {k : ℕ} (s t : Fin k → ℕ)
    (u : Σ m : Fin (2 * k), Fin (blockPartSize s t m)) :
    (blockSigmaEquiv s t u : ℕ) =
      ∑ m ∈ Finset.range u.1.1,
          (if h : m < 2 * k then blockPartSize s t ⟨m, h⟩ else 0) +
        u.2.1 := by
  have hsum :
      (∑ m : Fin u.1.1, blockPartSize s t (Fin.castLE u.1.2.le m)) =
        ∑ m ∈ Finset.range u.1.1,
          (if h : m < 2 * k then blockPartSize s t ⟨m, h⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun m ↦ if h : m < 2 * k then blockPartSize s t ⟨m, h⟩ else 0)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm' : m.1 < 2 * k := m.isLt.trans u.1.isLt
    simp only [hm', ↓reduceDIte]; rfl
  rw [blockSigmaEquiv, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
    finSigmaFinEquiv_apply, hsum]

private lemma val_blockSigmaEquiv_lt_of_fst_lt {k : ℕ} (s t : Fin k → ℕ)
    {u v : Σ m : Fin (2 * k), Fin (blockPartSize s t m)} (h : u.1 < v.1) :
    (blockSigmaEquiv s t u : ℕ) < (blockSigmaEquiv s t v : ℕ) := by
  rw [val_blockSigmaEquiv, val_blockSigmaEquiv]
  let f : ℕ → ℕ := fun m ↦ if h : m < 2 * k then blockPartSize s t ⟨m, h⟩ else 0
  have hu2 : u.2.1 < f u.1.1 := by simp [f, u.1.isLt]
  have hsum_le : ∑ m ∈ Finset.range (u.1.1 + 1), f m ≤ ∑ m ∈ Finset.range v.1.1, f m :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt h))
  calc
    ∑ m ∈ Finset.range u.1.1, f m + u.2.1
        < ∑ m ∈ Finset.range u.1.1, f m + f u.1.1 := Nat.add_lt_add_left hu2 _
    _ = ∑ m ∈ Finset.range (u.1.1 + 1), f m := (Finset.sum_range_succ f u.1.1).symm
    _ ≤ ∑ m ∈ Finset.range v.1.1, f m := hsum_le
    _ ≤ ∑ m ∈ Finset.range v.1.1, f m + v.2.1 := Nat.le_add_right _ _

/-- `blockSigmaEquiv` strictly preserves lexicographic order:
`blockSigmaEquiv s t u < blockSigmaEquiv s t v` iff
`u.1 < v.1 ∨ (u.1 = v.1 ∧ (u.2 : ℕ) < (v.2 : ℕ))`. -/
theorem blockSigmaEquiv_lt_iff {k : ℕ} (s t : Fin k → ℕ)
    (u v : Σ m : Fin (2 * k), Fin (blockPartSize s t m)) :
    blockSigmaEquiv s t u < blockSigmaEquiv s t v ↔
      u.1 < v.1 ∨ (u.1 = v.1 ∧ (u.2 : ℕ) < (v.2 : ℕ)) := by
  constructor
  · intro hlt
    rcases lt_trichotomy u.1 v.1 with h1 | h1 | h1
    · exact .inl h1
    · right; refine ⟨h1, ?_⟩
      change (blockSigmaEquiv s t u : ℕ) < (blockSigmaEquiv s t v : ℕ) at hlt
      rw [val_blockSigmaEquiv, val_blockSigmaEquiv, congrArg Fin.val h1] at hlt; omega
    · exact absurd hlt (not_lt.mpr (le_of_lt (val_blockSigmaEquiv_lt_of_fst_lt s t h1)))
  · rintro (h1 | ⟨h1, h2⟩)
    · exact val_blockSigmaEquiv_lt_of_fst_lt s t h1
    · change (blockSigmaEquiv s t u : ℕ) < (blockSigmaEquiv s t v : ℕ)
      rw [val_blockSigmaEquiv, val_blockSigmaEquiv, congrArg Fin.val h1]; omega

private lemma blockPartSize_succ_add_two {k : ℕ} (s t : Fin (k + 1) → ℕ) {m : ℕ}
    (hm : m < 2 * k) :
    blockPartSize s t ⟨m + 2, by omega⟩ =
      blockPartSize (s ∘ Fin.succ) (t ∘ Fin.succ) ⟨m, hm⟩ := by
  rw [blockPartSize_def, blockPartSize_def]
  have hev : Even (m + 2) ↔ Even m := by simp [Nat.even_add]
  by_cases hm_ev : Even m
  · simp [hm_ev, hev.mpr hm_ev]
  · simp [hm_ev, show ¬ Even (m + 2) from fun h ↦ hm_ev (hev.mp h)]

private lemma getElem_replicate_block {α : Type*} (l : List α) (n : ℕ) (x : α)
    (i : ℕ) (hi : i < n) : (List.replicate n x ++ l)[i]'(by simp; omega) = x := by
  rw [List.getElem_append_left (by simp only [List.length_replicate]; exact hi),
    List.getElem_replicate]

/-- Retrieving the creation bit of `blockBinaryString s t` at `blockSigmaEquiv s t u` recovers
`decide (Odd u.1.1)` (`false` on `s_i` blocks, `true` on `t_i` blocks). -/
@[simp, grind =]
theorem getElem_blockBinaryString_blockSigmaEquiv {k : ℕ} (s t : Fin k → ℕ)
    (u : Σ m : Fin (2 * k), Fin (blockPartSize s t m)) :
    (blockBinaryString s t)[(blockSigmaEquiv s t u).1]'(blockSigmaEquiv s t u).isLt =
      decide (Odd u.1.1) := by
  induction k with
  | zero => exact u.1.elim0
  | succ k ih =>
    rcases u with ⟨⟨m, hm⟩, a⟩
    have hsucc := blockBinaryString_succ s t
    have hlenA : (List.replicate (s 0) false ++ List.replicate (t 0) true).length = s 0 + t 0 := by
      simp
    rcases m with _ | _ | m'
    · have ha : a.1 < s 0 := by
        simpa only [show blockPartSize s t ⟨0, hm⟩ = s 0 from
          blockPartSize_two_mul s t 0] using a.isLt
      have hidx : (blockSigmaEquiv s t ⟨⟨0, hm⟩, a⟩).1 = a.1 := by simp [val_blockSigmaEquiv]
      have hget : (blockBinaryString s t)[(blockSigmaEquiv s t ⟨⟨0, hm⟩, a⟩).1]'
            (blockSigmaEquiv s t ⟨⟨0, hm⟩, a⟩).isLt = false := by
        simp_rw [hidx, hsucc, List.append_assoc, getElem_replicate_block _ _ _ _ ha]
      rw [hget]; simp
    · have ha : a.1 < t 0 := by
        simpa only [show blockPartSize s t ⟨0 + 1, hm⟩ = t 0 from
          blockPartSize_two_mul_add_one s t 0] using a.isLt
      have hidx : (blockSigmaEquiv s t ⟨⟨0 + 1, hm⟩, a⟩).1 = s 0 + a.1 := by
        rw [val_blockSigmaEquiv, Finset.sum_range_one]
        split_ifs with h0
        · exact congrArg (· + a.1) (blockPartSize_two_mul s t 0)
        · omega
      have hget : (blockBinaryString s t)[(blockSigmaEquiv s t ⟨⟨0 + 1, hm⟩, a⟩).1]'
            (blockSigmaEquiv s t ⟨⟨0 + 1, hm⟩, a⟩).isLt = true := by
        simp_rw [hidx]
        rw [← Option.some_inj, ← List.getElem?_eq_getElem, hsucc,
          List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp),
          List.length_replicate, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (by simpa using ha), List.getElem_replicate]
      rw [hget]; simp
    · have hm' : m' < 2 * k := by omega
      let u' : Σ n : Fin (2 * k), Fin (blockPartSize (s ∘ Fin.succ) (t ∘ Fin.succ) n) :=
        ⟨⟨m', hm'⟩, a.cast (blockPartSize_succ_add_two s t hm')⟩
      have hidx : (blockSigmaEquiv s t ⟨⟨m' + 2, hm⟩, a⟩).1 =
          (s 0 + t 0) + (blockSigmaEquiv (s ∘ Fin.succ) (t ∘ Fin.succ) u').1 := by
        rw [val_blockSigmaEquiv, val_blockSigmaEquiv, Finset.sum_range_succ',
          Finset.sum_range_succ']
        have h0 : (if h : 0 < 2 * (k + 1) then blockPartSize s t ⟨0, h⟩ else 0) = s 0 := by
          split_ifs <;> [exact blockPartSize_two_mul s t 0; omega]
        have h1 : (if h : 1 < 2 * (k + 1) then blockPartSize s t ⟨1, h⟩ else 0) = t 0 := by
          split_ifs <;> [exact blockPartSize_two_mul_add_one s t 0; omega]
        have hsum_congr :
            ∑ x ∈ Finset.range m',
                (if h : x + 2 < 2 * (k + 1) then blockPartSize s t ⟨x + 2, h⟩ else 0) =
              ∑ x ∈ Finset.range m',
                (if h : x < 2 * k then
                  blockPartSize (s ∘ Fin.succ) (t ∘ Fin.succ) ⟨x, h⟩ else 0) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          have hx' : x < 2 * k := (Finset.mem_range.mp hx).trans hm'
          split_ifs <;> first | exact blockPartSize_succ_add_two s t hx' | omega
        simp only [u', Fin.val_cast, h0, h1, hsum_congr]; omega
      let b' := blockBinaryString (s ∘ Fin.succ) (t ∘ Fin.succ)
      have hget : (blockBinaryString s t)[(blockSigmaEquiv s t ⟨⟨m' + 2, hm⟩, a⟩).1]'
            (blockSigmaEquiv s t ⟨⟨m' + 2, hm⟩, a⟩).isLt =
          b'[(blockSigmaEquiv (s ∘ Fin.succ) (t ∘ Fin.succ) u').1]'
            (blockSigmaEquiv (s ∘ Fin.succ) (t ∘ Fin.succ) u').isLt := by
        simp_rw [hidx]
        rw [← Option.some_inj, ← List.getElem?_eq_getElem, hsucc,
          List.getElem?_append_right (by rw [hlenA]; omega), hlenA, Nat.add_sub_cancel_left,
          List.getElem?_eq_getElem (blockSigmaEquiv (s ∘ Fin.succ) (t ∘ Fin.succ) u').isLt]
      rw [hget, ih (s ∘ Fin.succ) (t ∘ Fin.succ) u']
      have hodd : Odd (m' + 1 + 1) ↔ Odd m' := by
        rw [show m' + 1 + 1 = m' + 2 by omega, Nat.odd_add]; simp
      simp [u', hodd]

private lemma seidelMatrix_blockSigmaEquiv_of_lt {k : ℕ} (s t : Fin k → ℕ)
    {u v : Σ m : Fin (2 * k), Fin (blockPartSize s t m)}
    (hlt : blockSigmaEquiv s t u < blockSigmaEquiv s t v) :
    (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ
        (blockSigmaEquiv s t u) (blockSigmaEquiv s t v) =
      if Even (max u.1.1 v.1.1) then 1 else -1 := by
  rw [seidelMatrix_creationThresholdGraph_apply_lt _ _ hlt]
  have hmax : max u.1.1 v.1.1 = v.1.1 := by
    rcases (blockSigmaEquiv_lt_iff s t u v).mp hlt with h1 | ⟨h1, _⟩
    · exact max_eq_right (le_of_lt h1)
    · rw [h1, max_self]
  rw [hmax, seidelCreationBeta_of_lt _ (blockSigmaEquiv s t v).isLt,
    getElem_blockBinaryString_blockSigmaEquiv]
  by_cases hv : Even v.1.1
  · simp [hv, Nat.not_odd_iff_even.mpr hv]
  · simp [hv, Nat.not_even_iff_odd.mp hv]

/-- Reindexing the Seidel matrix of `creationThresholdGraph (blockBinaryString s t)` by
`blockSigmaEquiv s t` recovers `blockSeidelMatrix s t`. -/
theorem seidelMatrix_creationThresholdGraph_blockBinaryString_reindex {k : ℕ}
    (s t : Fin k → ℕ) :
    ((creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ).submatrix
        (blockSigmaEquiv s t) (blockSigmaEquiv s t) =
      blockSeidelMatrix s t := by
  ext u v
  rw [Matrix.submatrix_apply, blockSeidelMatrix_apply]
  rcases eq_or_ne u v with rfl | huv
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv]
    rcases lt_trichotomy (blockSigmaEquiv s t u) (blockSigmaEquiv s t v) with hlt | heq | hgt
    · exact seidelMatrix_blockSigmaEquiv_of_lt s t hlt
    · exact absurd ((blockSigmaEquiv s t).injective heq) huv
    · rw [((creationThresholdGraph (blockBinaryString s t)).isSymm_seidelMatrix ℝ).apply,
        seidelMatrix_blockSigmaEquiv_of_lt s t hgt, max_comm]

/-- The equitable lift matrix `P` of size `(blockBinaryString s t).length × (2 * k)` whose
`m`-th column is the indicator vector of block `m`. -/
def seidelLiftMatrix {k : ℕ} (s t : Fin k → ℕ) :
    Matrix (Fin (blockBinaryString s t).length) (Fin (2 * k)) ℝ :=
  Matrix.of fun v m ↦ if ((blockSigmaEquiv s t).symm v).1 = m then 1 else 0

/-- Definitional unfolding of `seidelLiftMatrix`. -/
theorem seidelLiftMatrix_def {k : ℕ} (s t : Fin k → ℕ) :
    seidelLiftMatrix s t =
      Matrix.of fun v m ↦ if ((blockSigmaEquiv s t).symm v).1 = m then 1 else 0 := by
  delta seidelLiftMatrix; rfl

/-- Entrywise formula for `seidelLiftMatrix`. -/
@[simp, grind =]
theorem seidelLiftMatrix_apply {k : ℕ} (s t : Fin k → ℕ)
    (v : Fin (blockBinaryString s t).length) (m : Fin (2 * k)) :
    seidelLiftMatrix s t v m = if ((blockSigmaEquiv s t).symm v).1 = m then 1 else 0 := by
  rw [seidelLiftMatrix_def]; rfl

/-- Multiplying `seidelLiftMatrix s t` on `x : Fin (2 * k) → ℝ` is constant on each block. -/
theorem seidelLiftMatrix_mulVec_blockSigmaEquiv {k : ℕ} (s t : Fin k → ℕ)
    (x : Fin (2 * k) → ℝ) (u : Σ m : Fin (2 * k), Fin (blockPartSize s t m)) :
    (seidelLiftMatrix s t *ᵥ x) (blockSigmaEquiv s t u) = x u.1 := by
  simp [Matrix.mulVec, dotProduct]

/-- **Equitable lift intertwining (`S * P = P * Q_S`)**: multiplying the Seidel matrix of
`creationThresholdGraph (blockBinaryString s t)` on the right by `seidelLiftMatrix s t` equals
multiplying `seidelLiftMatrix s t` on the right by `seidelQuotientMatrix s t`. -/
theorem seidelMatrix_mul_seidelLiftMatrix {k : ℕ} (s t : Fin k → ℕ) :
    (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ * seidelLiftMatrix s t =
      seidelLiftMatrix s t * seidelQuotientMatrix s t := by
  have heq := Matrix.isEquitablePartition_shiftedBlockEquitableMatrix (blockPartSize s t)
    (fun _ ↦ (0 : ℝ)) (fun m ↦ if Even m.1 then 1 else -1)
    (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1)
  rw [← blockSeidelMatrix_def, ← seidelQuotientMatrix_def] at heq
  ext v m
  obtain ⟨u, rfl⟩ := (blockSigmaEquiv s t).surjective v
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (blockSigmaEquiv s t).sum_comp]
  have hLHS :
      ∑ u' : Σ n : Fin (2 * k), Fin (blockPartSize s t n),
          (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ
              (blockSigmaEquiv s t u) (blockSigmaEquiv s t u') *
            seidelLiftMatrix s t (blockSigmaEquiv s t u') m =
        seidelQuotientMatrix s t u.1 m := by
    have hre : ∀ u',
        (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ
            (blockSigmaEquiv s t u) (blockSigmaEquiv s t u') =
          blockSeidelMatrix s t u u' := fun u' ↦
      congrFun (congrFun (seidelMatrix_creationThresholdGraph_blockBinaryString_reindex s t) u) u'
    simp_rw [hre, seidelLiftMatrix_apply, Equiv.symm_apply_apply, mul_ite, mul_one, mul_zero,
      ← Finset.sum_filter]
    exact heq u m
  have hRHS :
      ∑ n : Fin (2 * k),
          seidelLiftMatrix s t (blockSigmaEquiv s t u) n * seidelQuotientMatrix s t n m =
        seidelQuotientMatrix s t u.1 m := by
    rw [Finset.sum_eq_single u.1]
    · simp only [seidelLiftMatrix_apply, Equiv.symm_apply_apply, ↓reduceIte, one_mul]
    · intro n _ hne; have hne' : u.1 ≠ n := hne.symm
      simp only [seidelLiftMatrix_apply, Equiv.symm_apply_apply, hne', ↓reduceIte, zero_mul]
    · intro hu; exact absurd (Finset.mem_univ u.1) hu
  rw [hLHS, hRHS]

/-- For positive block sizes `1 ≤ s i, 1 ≤ t i`, multiplying a nonzero vector `x : Fin (2 * k) → ℝ`
by `seidelLiftMatrix s t` produces a nonzero vector `seidelLiftMatrix s t *ᵥ x ≠ 0`. -/
theorem seidelLiftMatrix_mulVec_ne_zero {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {x : Fin (2 * k) → ℝ} (hx : x ≠ 0) :
    seidelLiftMatrix s t *ᵥ x ≠ 0 := by
  obtain ⟨m, hm⟩ := Function.ne_iff.mp hx
  refine Function.ne_iff.mpr
    ⟨blockSigmaEquiv s t ⟨m, ⟨0, one_le_blockPartSize hs ht m⟩⟩, ?_⟩
  rw [seidelLiftMatrix_mulVec_blockSigmaEquiv]; exact hm

/-- Lifting `x : Fin (2 * k) → ℝ` along `seidelLiftMatrix s t` intertwines
`seidelQuotientMatrix s t` and `(creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ`.
-/
theorem seidelMatrix_mulVec_seidelLiftMatrix {k : ℕ} (s t : Fin k → ℕ)
    (x : Fin (2 * k) → ℝ) :
    (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ *ᵥ
        (seidelLiftMatrix s t *ᵥ x) =
      seidelLiftMatrix s t *ᵥ (seidelQuotientMatrix s t *ᵥ x) := by
  rw [Matrix.mulVec_mulVec, seidelMatrix_mul_seidelLiftMatrix, ← Matrix.mulVec_mulVec]

private lemma sum_sub_one_eq_sum_sub {k : ℕ} {f : Fin k → ℕ} (hf : ∀ i, 1 ≤ f i) :
    ∑ i : Fin k, (f i - 1) = (∑ i : Fin k, f i) - k := by
  have hadd : ∑ i : Fin k, (f i - 1) + k = ∑ i : Fin k, f i := by
    calc ∑ i : Fin k, (f i - 1) + k
        = ∑ i : Fin k, (f i - 1) + ∑ _ : Fin k, 1 := by simp
      _ = ∑ i : Fin k, ((f i - 1) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ i : Fin k, f i := Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hf i)
  omega

/-- **Block-run Seidel characteristic polynomial factorization**: for positive block sizes
`1 ≤ s i, 1 ≤ t i`, the characteristic polynomial of the Seidel matrix of
`creationThresholdGraph (blockBinaryString s t)` factors as
`Q_S.charpoly * (X + 1) ^ ((∑ i, s i) - k) * (X - 1) ^ ((∑ i, t i) - k)`. -/
theorem charpoly_seidelMatrix_blockBinaryString {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    ((creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ).charpoly =
      (seidelQuotientMatrix s t).charpoly *
        (Polynomial.X + 1) ^ ((∑ i : Fin k, s i) - k) *
        (Polynomial.X - 1) ^ ((∑ i : Fin k, t i) - k) := by
  have hre :
      Matrix.reindex (blockSigmaEquiv s t).symm (blockSigmaEquiv s t).symm
          ((creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ) =
        blockSeidelMatrix s t := by
    rw [← seidelMatrix_creationThresholdGraph_blockBinaryString_reindex s t]; ext u v; rfl
  rw [← Matrix.charpoly_reindex (blockSigmaEquiv s t).symm _, hre, blockSeidelMatrix_def,
    Matrix.charpoly_shiftedBlockEquitableMatrix (blockPartSize s t) (one_le_blockPartSize hs ht),
    prod_fin_two_mul, Finset.prod_mul_distrib]
  have hS :
      (∏ i : Fin k,
          (Polynomial.X - Polynomial.C (0 - if Even (⟨2 * i.1, by omega⟩ : Fin (2 * k)).1
            then (1 : ℝ) else -1)) ^ (blockPartSize s t ⟨2 * i.1, by omega⟩ - 1)) =
        (Polynomial.X + 1) ^ ((∑ i : Fin k, s i) - k) := by
    rw [Finset.prod_congr rfl fun i _ ↦ show
        (Polynomial.X - Polynomial.C (0 - if Even (⟨2 * i.1, by omega⟩ : Fin (2 * k)).1
          then (1 : ℝ) else -1)) ^ (blockPartSize s t ⟨2 * i.1, by omega⟩ - 1) =
          (Polynomial.X + 1) ^ (s i - 1) by simp [sub_neg_eq_add],
      Finset.prod_pow_eq_pow_sum, sum_sub_one_eq_sum_sub hs]
  have hT :
      (∏ i : Fin k,
          (Polynomial.X - Polynomial.C (0 - if Even (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * k)).1
            then (1 : ℝ) else -1)) ^ (blockPartSize s t ⟨2 * i.1 + 1, by omega⟩ - 1)) =
        (Polynomial.X - 1) ^ ((∑ i : Fin k, t i) - k) := by
    rw [Finset.prod_congr rfl fun i _ ↦ show
        (Polynomial.X - Polynomial.C (0 - if Even (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * k)).1
          then (1 : ℝ) else -1)) ^ (blockPartSize s t ⟨2 * i.1 + 1, by omega⟩ - 1) =
          (Polynomial.X - 1) ^ (t i - 1) by simp,
      Finset.prod_pow_eq_pow_sum, sum_sub_one_eq_sum_sub ht]
  rw [hS, hT, ← seidelQuotientMatrix_def, mul_assoc]

/-- **Block-run Seidel spectrum multiset decomposition**: for `1 ≤ s i, 1 ≤ t i`,
`seidelSpectrumMultiset (creationThresholdGraph (blockBinaryString s t))` decomposes as the roots
of `(seidelQuotientMatrix s t).charpoly` together with `(∑ i, s i) - k` copies of `-1` and
`(∑ i, t i) - k` copies of `1`. -/
theorem seidelSpectrumMultiset_blockBinaryString {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    seidelSpectrumMultiset (creationThresholdGraph (blockBinaryString s t)) =
      (seidelQuotientMatrix s t).charpoly.roots +
        Multiset.replicate ((∑ i : Fin k, s i) - k) (-1) +
        Multiset.replicate ((∑ i : Fin k, t i) - k) 1 := by
  rw [seidelSpectrumMultiset_def, charpoly_seidelMatrix_blockBinaryString hs ht]
  have h1 : (Polynomial.X + (1 : ℝ[X])) ^ ((∑ i : Fin k, s i) - k) ≠ 0 :=
    ((by simpa using Polynomial.monic_X_add_C (1 : ℝ) :
      (Polynomial.X + (1 : ℝ[X])).Monic).pow _).ne_zero
  have h2 : (Polynomial.X - (1 : ℝ[X])) ^ ((∑ i : Fin k, t i) - k) ≠ 0 :=
    ((by simpa using Polynomial.monic_X_sub_C (1 : ℝ) :
      (Polynomial.X - (1 : ℝ[X])).Monic).pow _).ne_zero
  have hQ : (seidelQuotientMatrix s t).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hQ h1) h2),
    Polynomial.roots_mul (mul_ne_zero hQ h1),
    show (Polynomial.X + (1 : ℝ[X])) = Polynomial.X - Polynomial.C (-1) by simp,
    show (Polynomial.X - (1 : ℝ[X])) = Polynomial.X - Polynomial.C 1 by simp,
    Polynomial.roots_pow, Polynomial.roots_pow, Polynomial.roots_X_sub_C,
    Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, Multiset.nsmul_singleton]

/-- For positive block sizes `1 ≤ s i, 1 ≤ t i`, `(seidelQuotientMatrix s t).charpoly` splits
completely over `ℝ`. -/
theorem splits_charpoly_seidelQuotientMatrix {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    (seidelQuotientMatrix s t).charpoly.Splits := by
  rw [seidelQuotientMatrix_def]
  exact Matrix.splits_charpoly_shiftedBlockEquitableQuotient (blockPartSize s t)
    (one_le_blockPartSize hs ht) (fun _ ↦ 0) (fun m ↦ if Even m.1 then 1 else -1)
    (by ext m₁ m₂; simp [max_comm])

end BlockSeidelQuotient

/-! ### 2. Diagonalizability, Multiplicity Identity, and Eigenvector Lifting -/

section DiagonalizableAndLifting

/-- Every Seidel quotient matrix `seidelQuotientMatrix s t` with positive block sizes
`1 ≤ s i` and `1 ≤ t i` is real-diagonalizable: there exist an invertible matrix
`V : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ` and eigenvalues `d : Fin (2 * k) → ℝ` such that
`V⁻¹ * seidelQuotientMatrix s t * V = Matrix.diagonal d`. -/
theorem theorem_3_1_seidelQuotientMatrix_diagonalizable {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) :
    ∃ (V : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) (d : Fin (2 * k) → ℝ),
      IsUnit V.det ∧ V⁻¹ * seidelQuotientMatrix s t * V = Matrix.diagonal d := by
  let π : (Σ m : Fin (2 * k), Fin (blockPartSize s t m)) → Fin (2 * k) := Sigma.fst
  have heq : Matrix.IsEquitablePartition π (seidelQuotientMatrix s t) (blockSeidelMatrix s t) := by
    rw [seidelQuotientMatrix_def, blockSeidelMatrix_def]
    exact Matrix.isEquitablePartition_shiftedBlockEquitableMatrix (blockPartSize s t)
      (fun _ ↦ (0 : ℝ)) (fun m ↦ if Even m.1 then 1 else -1)
      (Matrix.of fun m₁ m₂ ↦ if Even (max m₁.1 m₂.1) then 1 else -1)
  let Qsym := Matrix.symmetrizedEquitableQuotient π (seidelQuotientMatrix s t)
  have hQsym : Qsym.IsHermitian :=
    heq.isHermitian_symmetrizedEquitableQuotient (isHermitian_blockSeidelMatrix s t)
  let c : Fin (2 * k) → ℝ := fun m ↦
    Real.sqrt ((Finset.univ.filter fun j : Σ n : Fin (2 * k), Fin (blockPartSize s t n) ↦
      π j = m).card : ℝ)
  have hc_pos : ∀ m : Fin (2 * k), 0 < c m := fun m ↦
    Real.sqrt_pos.mpr <| Nat.cast_pos.mpr <| Finset.card_pos.mpr
      ⟨⟨m, ⟨0, one_le_blockPartSize hs ht m⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let D := Matrix.diagonal c; let Dinv := Matrix.diagonal fun m ↦ (c m)⁻¹
  have hDinv_mul_D : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal,
      show (fun m ↦ (c m)⁻¹ * c m) = fun _ ↦ (1 : ℝ) from
        funext fun m ↦ inv_mul_cancel₀ (hc_pos m).ne', Matrix.diagonal_one]
  have hQsym_eq : D * seidelQuotientMatrix s t * Dinv = Qsym := by
    ext a b; dsimp only [Qsym, D, Dinv, c]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.symmetrizedEquitableQuotient_apply,
      div_eq_mul_inv]
  let U : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ := (hQsym.eigenvectorUnitary : Matrix _ _ _)
  let Ustar : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
    (star hQsym.eigenvectorUnitary : Matrix _ _ _)
  have hU_mul : U * Ustar = 1 := by simp [U, Ustar]
  let V := Dinv * U
  have hV_right : V * (Ustar * D) = 1 := by
    calc V * (Ustar * D) = Dinv * (U * Ustar) * D := by simp only [V, Matrix.mul_assoc]
      _ = 1 := by rw [hU_mul, Matrix.mul_one]; exact hDinv_mul_D
  refine ⟨V, hQsym.eigenvalues,
    isUnit_iff_exists_inv.mpr ⟨(Ustar * D).det, by rw [← Matrix.det_mul, hV_right, Matrix.det_one]⟩,
    ?_⟩
  calc V⁻¹ * seidelQuotientMatrix s t * V
      = (Ustar * D) * seidelQuotientMatrix s t * (Dinv * U) := by
          rw [Matrix.inv_eq_right_inv hV_right]
    _ = Ustar * (D * seidelQuotientMatrix s t * Dinv) * U := by simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal hQsym.eigenvalues := by
          rw [hQsym_eq]; simpa [U, Ustar, Unitary.conjStarAlgAut_star_apply] using
            hQsym.conjStarAlgAut_star_eigenvectorUnitary

private lemma count_roots_charpoly_eq_finrank_ker_of_diag {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [Field K] [DecidableEq K] {A V : Matrix ι ι K} {d : ι → K}
    (hV : IsUnit V.det) (hdiag : V⁻¹ * A * V = Matrix.diagonal d) (lam : K) :
    A.charpoly.roots.count lam =
      Module.finrank K (LinearMap.ker (A.mulVecLin - lam • LinearMap.id)) := by
  classical
  have hVVinv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hV
  have hVinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hV
  have hAV : A * V = V * Matrix.diagonal d := by
    calc A * V = (V * V⁻¹) * A * V := by rw [hVVinv, Matrix.one_mul]
      _ = V * (V⁻¹ * A * V) := by simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal d := by rw [hdiag]
  have hcp : A.charpoly = (Matrix.diagonal d).charpoly := by
    rw [← hdiag, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hVVinv, Matrix.one_mul]
  have hroots : (Matrix.diagonal d).charpoly.roots = Multiset.map d Finset.univ.val := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero (d i))]
    simp
  have hcount : A.charpoly.roots.count lam = (Finset.univ.filter fun i : ι ↦ d i = lam).card := by
    rw [hcp, hroots, Multiset.count_map, Finset.card_def, Finset.filter_val]
    congr 1; exact Multiset.filter_congr fun i _ ↦ by simp [eq_comm]
  let e₁ : LinearMap.ker (A.mulVecLin - lam • LinearMap.id) ≃ₗ[K]
      LinearMap.ker ((Matrix.diagonal d).mulVecLin - lam • LinearMap.id) :=
    { toFun := fun x ↦ ⟨V⁻¹ *ᵥ x.1, by
        have hx : A *ᵥ x.1 = lam • x.1 := sub_eq_zero.mp (LinearMap.mem_ker.mp x.2)
        have hmul : Matrix.diagonal d *ᵥ (V⁻¹ *ᵥ x.1) = V⁻¹ *ᵥ (A *ᵥ x.1) := by
          calc Matrix.diagonal d *ᵥ (V⁻¹ *ᵥ x.1) = (V⁻¹ * A * V * V⁻¹) *ᵥ x.1 := by
                rw [← hdiag, Matrix.mulVec_mulVec]
            _ = (V⁻¹ * A * (V * V⁻¹)) *ᵥ x.1 := by simp only [Matrix.mul_assoc]
            _ = V⁻¹ *ᵥ (A *ᵥ x.1) := by rw [hVVinv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Matrix.mulVecLin_apply, sub_eq_zero, hmul, hx, Matrix.mulVec_smul]⟩
      invFun := fun y ↦ ⟨V *ᵥ y.1, by
        have hy : Matrix.diagonal d *ᵥ y.1 = lam • y.1 :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Matrix.mulVecLin_apply, sub_eq_zero, Matrix.mulVec_mulVec, hAV, ← Matrix.mulVec_mulVec,
          hy, Matrix.mulVec_smul]⟩
      map_add' := fun _ _ ↦ by ext; simp [Matrix.mulVec_add]
      map_smul' := fun _ _ ↦ by ext; simp [Matrix.mulVec_smul]
      left_inv := fun x ↦ by ext; simp [Matrix.mulVec_mulVec, hVVinv]
      right_inv := fun y ↦ by ext; simp [Matrix.mulVec_mulVec, hVinvV] }
  let e₂ : LinearMap.ker ((Matrix.diagonal d).mulVecLin - lam • LinearMap.id) ≃ₗ[K]
      ({i : ι // d i = lam} → K) :=
    { toFun := fun y i ↦ y.1 i.1
      invFun := fun z ↦ ⟨fun i ↦ if h : d i = lam then z ⟨i, h⟩ else 0, by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          Matrix.mulVecLin_apply, sub_eq_zero]
        ext i; by_cases h : d i = lam <;> simp [Matrix.mulVec_diagonal, h]⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      left_inv := fun y ↦ by
        ext i; have hy : Matrix.diagonal d *ᵥ y.1 = lam • y.1 :=
          sub_eq_zero.mp (LinearMap.mem_ker.mp y.2)
        by_cases h : d i = lam
        · simp [h]
        · have hi := congrFun hy i
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
          simp [h, (mul_eq_zero.mp (by rw [sub_mul, hi, sub_self] :
            (d i - lam) * y.1 i = 0)).resolve_left (sub_ne_zero.mpr h)]
      right_inv := fun z ↦ by ext i; simp [i.2] }
  rw [hcount, (e₁.trans e₂).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_subtype]

/-- Because `seidelQuotientMatrix s t` is diagonalizable over `ℝ` when all block sizes satisfy
`1 ≤ s i` and `1 ≤ t i`, the algebraic multiplicity of every `lam : ℝ` as a root of
`(seidelQuotientMatrix s t).charpoly` equals the dimension of the `lam`-eigenspace. -/
theorem seidelQuotientMatrix_count_roots_eq_finrank_ker {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) (lam : ℝ) :
    (seidelQuotientMatrix s t).charpoly.roots.count lam =
      Module.finrank ℝ
        (LinearMap.ker ((seidelQuotientMatrix s t).mulVecLin - lam • LinearMap.id)) :=
  let ⟨_, _, hV, hdiag⟩ := theorem_3_1_seidelQuotientMatrix_diagonalizable hs ht
  count_roots_charpoly_eq_finrank_ker_of_diag hV hdiag lam

/-- If `x` is a nonzero eigenvector of `seidelQuotientMatrix s t` with eigenvalue `lam` and all
block sizes are at least `1`, then `seidelLiftMatrix s t *ᵥ x` is a nonzero eigenvector of
`(creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ` with eigenvalue `lam`. -/
theorem seidelQuotientMatrix_eigenvector_lifts {k : ℕ} {s t : Fin k → ℕ}
    (hs : ∀ i, 1 ≤ s i) (ht : ∀ i, 1 ≤ t i) {x : Fin (2 * k) → ℝ} {lam : ℝ}
    (hx_eig : seidelQuotientMatrix s t *ᵥ x = lam • x) (hx_ne : x ≠ 0) :
    seidelLiftMatrix s t *ᵥ x ≠ 0 ∧
      (creationThresholdGraph (blockBinaryString s t)).seidelMatrix ℝ *ᵥ
          (seidelLiftMatrix s t *ᵥ x) =
        lam • (seidelLiftMatrix s t *ᵥ x) := by
  refine ⟨seidelLiftMatrix_mulVec_ne_zero hs ht hx_ne, ?_⟩
  rw [seidelMatrix_mulVec_seidelLiftMatrix, hx_eig, Matrix.mulVec_smul]

end DiagonalizableAndLifting

/-! ### 3. Explicit `4 × 4` Determinant Formula -/

section DeterminantFinFour

/-- Explicit cofactor expansion of the determinant of a `4 × 4` matrix over any commutative ring
`R` along its first row. -/
theorem det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 + A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 -
        A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 + A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 -
        A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 + A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 -
        A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 + A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 -
        A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.isValue, Fin.val_zero,
    Fin.val_one, Fin.val_two, pow_zero, pow_succ, show ((3 : Fin 4) : ℕ) = 3 from rfl,
    show (-1 : R) ^ 3 = -1 from by ring,
    show (Fin.succ 0 : Fin 4) = 1 from rfl, show (Fin.succ 1 : Fin 4) = 2 from rfl,
    show (Fin.succ 2 : Fin 4) = 3 from rfl, show (Fin.succAbove 0 0 : Fin 4) = 1 from rfl,
    show (Fin.succAbove 0 1 : Fin 4) = 2 from rfl, show (Fin.succAbove 0 2 : Fin 4) = 3 from rfl,
    show (Fin.succAbove 1 0 : Fin 4) = 0 from rfl, show (Fin.succAbove 1 1 : Fin 4) = 2 from rfl,
    show (Fin.succAbove 1 2 : Fin 4) = 3 from rfl, show (Fin.succAbove 2 0 : Fin 4) = 0 from rfl,
    show (Fin.succAbove 2 1 : Fin 4) = 1 from rfl, show (Fin.succAbove 2 2 : Fin 4) = 3 from rfl,
    show (Fin.succAbove 3 0 : Fin 4) = 0 from rfl, show (Fin.succAbove 3 1 : Fin 4) = 1 from rfl,
    show (Fin.succAbove 3 2 : Fin 4) = 2 from rfl]
  ring

end DeterminantFinFour

/-! ### 4. Concrete Sanity Witness -/

section Witnesses

/-- Concrete sanity witness on `0011` (`k = 1`, `s = ![2], t = ![2]`): the `2 × 2` Seidel quotient
matrix is `[[1, -2], [-2, -1]]` with characteristic polynomial `X ^ 2 - 5` and full Seidel
characteristic polynomial `(X ^ 2 - 5) * (X + 1) * (X - 1)`. -/
theorem charpoly_seidelMatrix_blockBinaryString_two_two :
    seidelQuotientMatrix ![2] ![2] = Matrix.of (fun i j : Fin (2 * 1) ↦
        if i = j then (if i = 0 then (1 : ℝ) else -1) else -2) ∧
      ((creationThresholdGraph (blockBinaryString ![2] ![2])).seidelMatrix ℝ).charpoly =
        (Polynomial.X ^ 2 - Polynomial.C 5) * (Polynomial.X + 1) * (Polynomial.X - 1) := by
  have hs : ∀ i : Fin 1, 1 ≤ (![2] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; decide
  have hre :
      Matrix.reindex (finCongr rfl : Fin (2 * 1) ≃ Fin 2) (finCongr rfl : Fin (2 * 1) ≃ Fin 2)
          (seidelQuotientMatrix ![2] ![2]) =
        Matrix.of (fun i j : Fin 2 ↦ if i = j then (if i = 0 then (1 : ℝ) else -1) else -2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [seidelQuotientMatrix_apply, blockPartSize_def]
  have hQ : seidelQuotientMatrix ![2] ![2] = Matrix.of (fun i j : Fin (2 * 1) ↦
      if i = j then (if i = 0 then (1 : ℝ) else -1) else -2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [seidelQuotientMatrix_apply, blockPartSize_def]
  have hQcp : (seidelQuotientMatrix ![2] ![2]).charpoly = Polynomial.X ^ 2 - Polynomial.C 5 := by
    rw [← Matrix.charpoly_reindex (finCongr rfl : Fin (2 * 1) ≃ Fin 2), hre,
      Matrix.charpoly_fin_two]
    simp only [Fin.isValue, Matrix.trace_fin_two, Matrix.of_apply, ↓reduceIte, one_ne_zero,
      add_neg_cancel, map_zero, zero_mul, sub_zero, Matrix.det_fin_two, mul_neg, mul_one,
      zero_ne_one, neg_mul, neg_neg, map_sub, map_neg, map_one, map_mul]
    rw [show (5 : ℝ) = 1 + 2 * 2 by norm_num, map_add, map_mul, map_one]
    ring
  refine ⟨hQ, ?_⟩
  rw [charpoly_seidelMatrix_blockBinaryString hs hs, hQcp]
  simp

end Witnesses

end Papers.arxiv_2101_03364
