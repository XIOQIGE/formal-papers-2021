module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Chen Ling, Jinejie Liu, Chen
   Ouyang, "An Orthogonal Equivalence Theorem for Third Order Tensors", arXiv:2103.17259,
   https://arxiv.org/abs/2103.17259. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17259.KilmerMartin

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Explicit 3 × 3 × 3 Counterexample for the Kilmer–Martin Mapping

Formalization of the explicit `3 × 3 × 3` f-diagonal tensor example showing that the Kilmer–Martin
mapping `S(A)` can differ from `A` even when `A` is f-diagonal, together with its decomposition
`A = B + C + D + E` into four single-nonzero-entry tensors from
`main.tex` (`arXiv:2103.17259`), under standard Lean axioms.

## Main declarations

1. **The `3 × 3 × 3` tensor and single-entry summands**: `exampleTensor333`,
   `isFDiagonal_exampleTensor333`, `exampleTensor333_ne_zero`, `exampleB`, `exampleC`, `exampleD`,
   `exampleE`, `exampleTensor333_eq_sum`, and single-nonzero-entry characterizations for `exampleB`,
   `exampleC`, `exampleD`, and `exampleE`.
2. **Cube-root identities and DFT slice singular values**: explicit evaluation of `dftOmega 3` and
   its algebraic identities, diagonal forms of `dftSlice exampleTensor333 l`, and singular values
   `![18, 6, 5]`, `![9, 6, 5]`, `![9, 6, 5]` for `l = 0, 1, 2`.
3. **Explicit Kilmer–Martin mapping and tubal rank**: `kilmerMartinMap_exampleTensor333_apply`,
   `kilmerMartinMap_exampleTensor333_eq`, explicit diagonal entry corollaries,
   `exampleTensor333_ne_kilmerMartinMap`, `tSingularValue` values, and
   `tubalRank_exampleTensor333`.

## Source correspondence

- `main.tex`:
  - Section 3, lines 298–300: `exampleTensor333`, `isFDiagonal_exampleTensor333`,
    `kilmerMartinMap_exampleTensor333_apply`, `kilmerMartinMap_exampleTensor333_eq`,
    `exampleTensor333_ne_kilmerMartinMap`.
  - Section 6, item 2, lines 522–524: `exampleB`, `exampleC`, `exampleD`, `exampleE`,
    `exampleTensor333_eq_sum`, single-nonzero-entry theorems, and
    `kilmerMartinMap_exampleTensor333_diag_*`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2103_17259

/-! ### 1. The 3 × 3 × 3 f-Diagonal Tensor and Single-Entry Summands -/

section TensorDefinitions

/-- Explicit `3 × 3 × 3` f-diagonal tensor with nonzero entries `(1, 1, 0) ↦ 6`, `(0, 0, 1) ↦ 5`,
`(2, 2, 1) ↦ 9`, and `(2, 2, 2) ↦ 9` (1-indexed: `a_{221} = 6`, `a_{112} = 5`, `a_{332} = 9`,
`a_{333} = 9`). -/
def exampleTensor333 : Tensor3 3 3 3 := fun i j k ↦
  if i = 1 ∧ j = 1 ∧ k = 0 then 6
  else if i = 0 ∧ j = 0 ∧ k = 1 then 5
  else if i = 2 ∧ j = 2 ∧ k = 1 then 9
  else if i = 2 ∧ j = 2 ∧ k = 2 then 9
  else 0

theorem exampleTensor333_def :
    exampleTensor333 = fun i j k ↦
      if i = 1 ∧ j = 1 ∧ k = 0 then 6
      else if i = 0 ∧ j = 0 ∧ k = 1 then 5
      else if i = 2 ∧ j = 2 ∧ k = 1 then 9
      else if i = 2 ∧ j = 2 ∧ k = 2 then 9
      else 0 := rfl

@[simp, grind =]
theorem exampleTensor333_apply (i j k : Fin 3) :
    exampleTensor333 i j k =
      if i = 1 ∧ j = 1 ∧ k = 0 then 6
      else if i = 0 ∧ j = 0 ∧ k = 1 then 5
      else if i = 2 ∧ j = 2 ∧ k = 1 then 9
      else if i = 2 ∧ j = 2 ∧ k = 2 then 9
      else 0 := rfl

/-- The concrete `3 × 3 × 3` tensor `exampleTensor333` is f-diagonal. -/
theorem isFDiagonal_exampleTensor333 : IsFDiagonal exampleTensor333 := by
  rw [isFDiagonal_iff]
  intro i j k hij
  rw [exampleTensor333_apply]
  split_ifs with h1 h2 h3 h4
  · exact absurd (by simp [h1.1, h1.2.1]) hij
  · exact absurd (by simp [h2.1, h2.2.1]) hij
  · exact absurd (by simp [h3.1, h3.2.1]) hij
  · exact absurd (by simp [h4.1, h4.2.1]) hij
  · rfl

theorem exampleTensor333_ne_zero : exampleTensor333 ≠ 0 := by
  intro h
  have h0 := congrFun (congrFun (congrFun h 1) 1) 0
  simp [exampleTensor333_apply] at h0

/-- First single-nonzero-entry summand `B` of `exampleTensor333`, with `(1, 1, 0) ↦ 6`. -/
def exampleB : Tensor3 3 3 3 := fun i j k ↦
  if i = 1 ∧ j = 1 ∧ k = 0 then 6 else 0

theorem exampleB_def :
    exampleB = fun i j k ↦ if i = 1 ∧ j = 1 ∧ k = 0 then 6 else 0 := rfl

@[simp, grind =]
theorem exampleB_apply (i j k : Fin 3) :
    exampleB i j k = if i = 1 ∧ j = 1 ∧ k = 0 then 6 else 0 := rfl

/-- Second single-nonzero-entry summand `C` of `exampleTensor333`, with `(0, 0, 1) ↦ 5`. -/
def exampleC : Tensor3 3 3 3 := fun i j k ↦
  if i = 0 ∧ j = 0 ∧ k = 1 then 5 else 0

theorem exampleC_def :
    exampleC = fun i j k ↦ if i = 0 ∧ j = 0 ∧ k = 1 then 5 else 0 := rfl

@[simp, grind =]
theorem exampleC_apply (i j k : Fin 3) :
    exampleC i j k = if i = 0 ∧ j = 0 ∧ k = 1 then 5 else 0 := rfl

/-- Third single-nonzero-entry summand `D` of `exampleTensor333`, with `(2, 2, 1) ↦ 9`. -/
def exampleD : Tensor3 3 3 3 := fun i j k ↦
  if i = 2 ∧ j = 2 ∧ k = 1 then 9 else 0

theorem exampleD_def :
    exampleD = fun i j k ↦ if i = 2 ∧ j = 2 ∧ k = 1 then 9 else 0 := rfl

@[simp, grind =]
theorem exampleD_apply (i j k : Fin 3) :
    exampleD i j k = if i = 2 ∧ j = 2 ∧ k = 1 then 9 else 0 := rfl

/-- Fourth single-nonzero-entry summand `E` of `exampleTensor333`, with `(2, 2, 2) ↦ 9`. -/
def exampleE : Tensor3 3 3 3 := fun i j k ↦
  if i = 2 ∧ j = 2 ∧ k = 2 then 9 else 0

theorem exampleE_def :
    exampleE = fun i j k ↦ if i = 2 ∧ j = 2 ∧ k = 2 then 9 else 0 := rfl

@[simp, grind =]
theorem exampleE_apply (i j k : Fin 3) :
    exampleE i j k = if i = 2 ∧ j = 2 ∧ k = 2 then 9 else 0 := rfl

/-- Decomposition of `exampleTensor333` as the sum of four single-nonzero-entry tensors. -/
theorem exampleTensor333_eq_sum :
    exampleTensor333 = exampleB + exampleC + exampleD + exampleE := by
  ext i j k
  simp only [Pi.add_apply, exampleTensor333_apply, exampleB_apply, exampleC_apply,
    exampleD_apply, exampleE_apply]
  split_ifs <;> simp_all

private lemma single_nonzero_spec {i₀ j₀ k₀ : Fin 3} {c : ℝ} (hc : c ≠ 0)
    {T : Tensor3 3 3 3} (hT : ∀ i j k, T i j k = if i = i₀ ∧ j = j₀ ∧ k = k₀ then c else 0) :
    (T i₀ j₀ k₀ = c) ∧
      (∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → T i j k = 0) ∧
      (∀ i j k, T i j k ≠ 0 ↔ i = i₀ ∧ j = j₀ ∧ k = k₀) ∧
      (∃ a b d : Fin 3, T a b d ≠ 0 ∧ ∀ i j k, (i, j, k) ≠ (a, b, d) → T i j k = 0) := by
  have hne_fn : ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → T i j k = 0 := by
    intro i j k hne
    have h : ¬ (i = i₀ ∧ j = j₀ ∧ k = k₀) := fun ⟨hi, hj, hk⟩ ↦ hne (by simp [hi, hj, hk])
    simp [hT, h]
  refine ⟨by simp [hT], hne_fn, ?_, i₀, j₀, k₀, by simp [hT, hc], hne_fn⟩
  intro i j k
  rw [hT]
  split_ifs with h
  · exact iff_of_true hc h
  · exact iff_of_false (not_not.mpr rfl) h

theorem exampleB_apply_self : exampleB 1 1 0 = 6 :=
  (single_nonzero_spec (by norm_num) exampleB_apply).1

theorem exampleB_apply_ne {i j k : Fin 3} (h : (i, j, k) ≠ (1, 1, 0)) : exampleB i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleB_apply).2.1 i j k h

theorem exampleB_ne_zero_iff (i j k : Fin 3) : exampleB i j k ≠ 0 ↔ i = 1 ∧ j = 1 ∧ k = 0 :=
  (single_nonzero_spec (by norm_num) exampleB_apply).2.2.1 i j k

theorem exampleB_single_nonzero :
    ∃ i₀ j₀ k₀ : Fin 3, exampleB i₀ j₀ k₀ ≠ 0 ∧
      ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → exampleB i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleB_apply).2.2.2

theorem exampleC_apply_self : exampleC 0 0 1 = 5 :=
  (single_nonzero_spec (by norm_num) exampleC_apply).1

theorem exampleC_apply_ne {i j k : Fin 3} (h : (i, j, k) ≠ (0, 0, 1)) : exampleC i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleC_apply).2.1 i j k h

theorem exampleC_ne_zero_iff (i j k : Fin 3) : exampleC i j k ≠ 0 ↔ i = 0 ∧ j = 0 ∧ k = 1 :=
  (single_nonzero_spec (by norm_num) exampleC_apply).2.2.1 i j k

theorem exampleC_single_nonzero :
    ∃ i₀ j₀ k₀ : Fin 3, exampleC i₀ j₀ k₀ ≠ 0 ∧
      ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → exampleC i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleC_apply).2.2.2

theorem exampleD_apply_self : exampleD 2 2 1 = 9 :=
  (single_nonzero_spec (by norm_num) exampleD_apply).1

theorem exampleD_apply_ne {i j k : Fin 3} (h : (i, j, k) ≠ (2, 2, 1)) : exampleD i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleD_apply).2.1 i j k h

theorem exampleD_ne_zero_iff (i j k : Fin 3) : exampleD i j k ≠ 0 ↔ i = 2 ∧ j = 2 ∧ k = 1 :=
  (single_nonzero_spec (by norm_num) exampleD_apply).2.2.1 i j k

theorem exampleD_single_nonzero :
    ∃ i₀ j₀ k₀ : Fin 3, exampleD i₀ j₀ k₀ ≠ 0 ∧
      ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → exampleD i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleD_apply).2.2.2

theorem exampleE_apply_self : exampleE 2 2 2 = 9 :=
  (single_nonzero_spec (by norm_num) exampleE_apply).1

theorem exampleE_apply_ne {i j k : Fin 3} (h : (i, j, k) ≠ (2, 2, 2)) : exampleE i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleE_apply).2.1 i j k h

theorem exampleE_ne_zero_iff (i j k : Fin 3) : exampleE i j k ≠ 0 ↔ i = 2 ∧ j = 2 ∧ k = 2 :=
  (single_nonzero_spec (by norm_num) exampleE_apply).2.2.1 i j k

theorem exampleE_single_nonzero :
    ∃ i₀ j₀ k₀ : Fin 3, exampleE i₀ j₀ k₀ ≠ 0 ∧
      ∀ i j k, (i, j, k) ≠ (i₀, j₀, k₀) → exampleE i j k = 0 :=
  (single_nonzero_spec (by norm_num) exampleE_apply).2.2.2

end TensorDefinitions

/-! ### 2. Primitive Cube Root `dftOmega 3` and DFT Slice Singular Values -/

section DFTSliceSingularValues

theorem dftOmega_three_eq :
    dftOmega 3 = -(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [dftOmega_def]
  have harg : -2 * (Real.pi : ℂ) * Complex.I / ((3 : ℕ) : ℂ) =
      ((Real.pi / 3 : ℝ) : ℂ) * Complex.I - Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_sub_pi_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast
  ring

theorem dftOmega_three_pow_three : dftOmega 3 ^ 3 = 1 :=
  dftOmega_pow_self 3

theorem one_add_dftOmega_three_add_sq : 1 + dftOmega 3 + dftOmega 3 ^ 2 = 0 := by
  rw [dftOmega_three_eq]
  have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    1 + (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) +
        (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) ^ 2 =
        (3 - (Real.sqrt 3 : ℂ) ^ 2) / 4 := by
      ring_nf
      simp [Complex.I_sq]
      ring
    _ = 0 := by rw [hsq]; norm_num

theorem dftOmega_three_add_sq : dftOmega 3 + dftOmega 3 ^ 2 = -1 := by
  linear_combination one_add_dftOmega_three_add_sq

theorem dftOmega_three_pow_four : dftOmega 3 ^ 4 = dftOmega 3 := by
  calc
    dftOmega 3 ^ 4 = dftOmega 3 ^ 3 * dftOmega 3 := by ring
    _ = dftOmega 3 := by rw [dftOmega_three_pow_three, one_mul]

theorem star_dftOmega_three : star (dftOmega 3) = dftOmega 3 ^ 2 := by
  rw [dftOmega_three_eq, RCLike.star_def, map_sub, map_neg, map_div₀, map_one, map_ofNat,
    map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hsq : ((Real.sqrt 3 : ℂ) ^ 2) = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num)
  calc
    -(1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * -Complex.I =
        (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) ^ 2 +
          ((Real.sqrt 3 : ℂ) ^ 2 - 3) / 4 := by
      ring_nf
      simp [Complex.I_sq]
    _ = (-(1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I) ^ 2 := by
      rw [hsq]; norm_num

theorem star_dftOmega_three_sq : star (dftOmega 3) ^ 2 = dftOmega 3 := by
  rw [star_dftOmega_three, ← pow_mul, show 2 * 2 = 4 by norm_num, dftOmega_three_pow_four]

theorem dftOmega_three_re : (dftOmega 3).re = -(1 / 2) := by
  rw [dftOmega_three_eq]
  simp

theorem star_dftOmega_three_re : (star (dftOmega 3)).re = -(1 / 2) := by
  rw [RCLike.star_def, Complex.conj_re, dftOmega_three_re]

theorem star_dftOmega_three_sq_re : (star (dftOmega 3) ^ 2).re = -(1 / 2) := by
  rw [star_dftOmega_three_sq, dftOmega_three_re]

private lemma dftSlice_exampleTensor333_eq_diagonal (l : Fin 3) (d : Fin 3 → ℂ)
    (hd0 : dftOmega 3 ^ (l : ℕ) * 5 = d 0)
    (hd1 : (6 : ℂ) = d 1)
    (hd2 : dftOmega 3 ^ (l : ℕ) * 9 + dftOmega 3 ^ ((l : ℕ) * 2) * 9 = d 2) :
    dftSlice exampleTensor333 l = Matrix.diagonal d := by
  ext i j
  rw [dftSlice_apply, Fin.sum_univ_three, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp only [Fin.val_zero, mul_zero, pow_zero, exampleTensor333_apply]
      norm_num
      exact hd0
    · simp only [Fin.val_one, exampleTensor333_apply]
      norm_num
      exact hd1
    · simp only [Fin.val_two, exampleTensor333_apply]
      norm_num
      exact hd2
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    have hz : ∀ k : Fin 3, exampleTensor333 i j k = 0 :=
      fun k ↦ isFDiagonal_exampleTensor333.apply k hne
    rw [hz 0, hz 1, hz 2]
    simp [hij]

theorem dftSlice_exampleTensor333_zero :
    dftSlice exampleTensor333 0 = Matrix.diagonal ![5, 6, 18] := by
  refine dftSlice_exampleTensor333_eq_diagonal 0 ![5, 6, 18] ?_ rfl ?_ <;> norm_num

theorem dftSlice_exampleTensor333_one :
    dftSlice exampleTensor333 1 = Matrix.diagonal ![5 * dftOmega 3, 6, -9] := by
  refine dftSlice_exampleTensor333_eq_diagonal 1 ![5 * dftOmega 3, 6, -9] ?_ rfl ?_
  · simp [mul_comm]
  · simp only [Fin.val_one, pow_one, Matrix.cons_val_two]
    calc
      dftOmega 3 * 9 + dftOmega 3 ^ (1 * 2) * 9 = (dftOmega 3 + dftOmega 3 ^ 2) * 9 := by ring
      _ = -9 := by rw [dftOmega_three_add_sq]; norm_num

theorem dftSlice_exampleTensor333_two :
    dftSlice exampleTensor333 2 = Matrix.diagonal ![5 * dftOmega 3 ^ 2, 6, -9] := by
  refine dftSlice_exampleTensor333_eq_diagonal 2 ![5 * dftOmega 3 ^ 2, 6, -9] ?_ rfl ?_
  · simp [mul_comm]
  · simp only [Fin.val_two, show 2 * 2 = 4 by norm_num, Matrix.cons_val_two]
    calc
      dftOmega 3 ^ 2 * 9 + dftOmega 3 ^ 4 * 9 = (dftOmega 3 + dftOmega 3 ^ 2) * 9 := by
        rw [dftOmega_three_pow_four]; ring
      _ = -9 := by rw [dftOmega_three_add_sq]; norm_num

private lemma antitone_fin3 {a b c : ℝ} (hab : b ≤ a) (hbc : c ≤ b) :
    Antitone (![a, b, c] : Fin 3 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma singularValues_diagonal_swap02 (d : Fin 3 → ℂ) (σ : Fin 3 → ℝ)
    (h0 : ‖d 2‖ = σ 0) (h1 : ‖d 1‖ = σ 1) (h2 : ‖d 0‖ = σ 2)
    (hanti : Antitone σ) (i : Fin 3) :
    (Matrix.toEuclideanLin (Matrix.diagonal d)).singularValues i = σ i := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  let π : Fin 3 ≃ Fin 3 := Equiv.swap 0 2
  have hπ0 : π 0 = 2 := by decide
  have hπ1 : π 1 = 1 := by decide
  have hπ2 : π 2 = 0 := by decide
  have hval : ∀ k : Fin 3, ‖d (π k)‖ = σ k := by
    intro k
    fin_cases k
    · simpa [hπ0] using h0
    · simpa [hπ1] using h1
    · simpa [hπ2] using h2
  have hπ : Antitone fun k ↦ ‖d (π k)‖ := by
    intro a b hab
    dsimp only
    rw [hval a, hval b]
    exact hanti hab
  exact (Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin 3) ℂ) d π hπ i).trans
    (hval i)

theorem singularValues_dftSlice_exampleTensor333_zero (i : Fin 3) :
    (Matrix.toEuclideanLin (dftSlice exampleTensor333 0)).singularValues i =
      (![18, 6, 5] : Fin 3 → ℝ) i := by
  rw [dftSlice_exampleTensor333_zero]
  exact singularValues_diagonal_swap02 _ ![18, 6, 5] (by norm_num) (by norm_num) (by norm_num)
    (antitone_fin3 (by norm_num) (by norm_num)) i

theorem singularValues_dftSlice_exampleTensor333_one (i : Fin 3) :
    (Matrix.toEuclideanLin (dftSlice exampleTensor333 1)).singularValues i =
      (![9, 6, 5] : Fin 3 → ℝ) i := by
  rw [dftSlice_exampleTensor333_one]
  refine singularValues_diagonal_swap02 _ ![9, 6, 5] (by norm_num) (by norm_num) ?_
    (antitone_fin3 (by norm_num) (by norm_num)) i
  simp [norm_dftOmega 3]

theorem singularValues_dftSlice_exampleTensor333_two (i : Fin 3) :
    (Matrix.toEuclideanLin (dftSlice exampleTensor333 2)).singularValues i =
      (![9, 6, 5] : Fin 3 → ℝ) i := by
  rw [dftSlice_exampleTensor333_two]
  refine singularValues_diagonal_swap02 _ ![9, 6, 5] (by norm_num) (by norm_num) ?_
    (antitone_fin3 (by norm_num) (by norm_num)) i
  simp [norm_pow, norm_dftOmega 3]

end DFTSliceSingularValues

/-! ### 3. Explicit Kilmer–Martin Mapping, Diagonal Corollaries, and Tubal Rank -/

section KilmerMartinImage

private lemma diagEntry_kilmerMartinMap_exampleTensor333 (i k : Fin 3) :
    diagEntry (kilmerMartinMap exampleTensor333) i k =
      kilmerMartinMap exampleTensor333 i i k := rfl

private lemma diagEntry_kilmerMartinMap_exampleTensor333_eval (i k : Fin 3) :
    diagEntry (kilmerMartinMap exampleTensor333) i k =
      if i = 0 ∧ k = 0 then 12
      else if i = 1 ∧ k = 0 then 6
      else if i = 2 ∧ k = 0 then 5
      else if i = 0 ∧ k = 1 then 3
      else if i = 0 ∧ k = 2 then 3
      else 0 := by
  rw [diagEntry_kilmerMartinMap, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
    singularValues_dftSlice_exampleTensor333_zero,
    singularValues_dftSlice_exampleTensor333_one,
    singularValues_dftSlice_exampleTensor333_two]
  have h4 : star (dftOmega 3) ^ 4 = star (dftOmega 3) := by
    calc
      star (dftOmega 3) ^ 4 = star (dftOmega 3) ^ 2 * star (dftOmega 3) ^ 2 := by ring
      _ = dftOmega 3 * dftOmega 3 := by rw [star_dftOmega_three_sq]
      _ = star (dftOmega 3) := by rw [← sq, star_dftOmega_three]
  fin_cases k
  · simp only [zero_mul, pow_zero, Complex.one_re, one_mul]
    fin_cases i <;> norm_num
  · simp only [one_mul, pow_one, star_dftOmega_three_re, star_dftOmega_three_sq_re]
    fin_cases i <;> norm_num
  · simp only [mul_one, show 2 * 2 = 4 by norm_num, h4, star_dftOmega_three_re,
      star_dftOmega_three_sq_re]
    fin_cases i <;> norm_num

/-- Explicit entrywise formula for `kilmerMartinMap exampleTensor333`, showing its five nonzero
diagonal entries `(0, 0, 0) ↦ 12`, `(1, 1, 0) ↦ 6`, `(2, 2, 0) ↦ 5`, `(0, 0, 1) ↦ 3`, and
`(0, 0, 2) ↦ 3`. -/
theorem kilmerMartinMap_exampleTensor333_apply (i j k : Fin 3) :
    kilmerMartinMap exampleTensor333 i j k =
      if i = 0 ∧ j = 0 ∧ k = 0 then 12
      else if i = 1 ∧ j = 1 ∧ k = 0 then 6
      else if i = 2 ∧ j = 2 ∧ k = 0 then 5
      else if i = 0 ∧ j = 0 ∧ k = 1 then 3
      else if i = 0 ∧ j = 0 ∧ k = 2 then 3
      else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [← diagEntry_kilmerMartinMap_exampleTensor333,
      diagEntry_kilmerMartinMap_exampleTensor333_eval]
    fin_cases i <;> fin_cases k <;> simp
  · have hne : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
    rw [isFDiagonal_kilmerMartinMap exampleTensor333 i j k hne]
    split_ifs with h1 h2 h3 h4 h5
    · exact absurd (h1.1.trans h1.2.1.symm) hij
    · exact absurd (h2.1.trans h2.2.1.symm) hij
    · exact absurd (h3.1.trans h3.2.1.symm) hij
    · exact absurd (h4.1.trans h4.2.1.symm) hij
    · exact absurd (h5.1.trans h5.2.1.symm) hij
    · rfl

/-- Functional equality characterizing `kilmerMartinMap exampleTensor333`. -/
theorem kilmerMartinMap_exampleTensor333_eq :
    kilmerMartinMap exampleTensor333 = fun i j k ↦
      if i = 0 ∧ j = 0 ∧ k = 0 then 12
      else if i = 1 ∧ j = 1 ∧ k = 0 then 6
      else if i = 2 ∧ j = 2 ∧ k = 0 then 5
      else if i = 0 ∧ j = 0 ∧ k = 1 then 3
      else if i = 0 ∧ j = 0 ∧ k = 2 then 3
      else 0 := by
  ext i j k
  exact kilmerMartinMap_exampleTensor333_apply i j k

/-- Diagonal `(0, 0, 0)` entry of `kilmerMartinMap exampleTensor333` equals `12`. -/
theorem kilmerMartinMap_exampleTensor333_diag_00 :
    kilmerMartinMap exampleTensor333 0 0 0 = 12 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(1, 1, 0)` entry of `kilmerMartinMap exampleTensor333` equals `6`. -/
theorem kilmerMartinMap_exampleTensor333_diag_10 :
    kilmerMartinMap exampleTensor333 1 1 0 = 6 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(2, 2, 0)` entry of `kilmerMartinMap exampleTensor333` equals `5`. -/
theorem kilmerMartinMap_exampleTensor333_diag_20 :
    kilmerMartinMap exampleTensor333 2 2 0 = 5 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(0, 0, 1)` entry of `kilmerMartinMap exampleTensor333` equals `3`. -/
theorem kilmerMartinMap_exampleTensor333_diag_01 :
    kilmerMartinMap exampleTensor333 0 0 1 = 3 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(0, 0, 2)` entry of `kilmerMartinMap exampleTensor333` equals `3`. -/
theorem kilmerMartinMap_exampleTensor333_diag_02 :
    kilmerMartinMap exampleTensor333 0 0 2 = 3 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(1, 1, 1)` entry of `kilmerMartinMap exampleTensor333` equals `0`. -/
theorem kilmerMartinMap_exampleTensor333_diag_11 :
    kilmerMartinMap exampleTensor333 1 1 1 = 0 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(1, 1, 2)` entry of `kilmerMartinMap exampleTensor333` equals `0`. -/
theorem kilmerMartinMap_exampleTensor333_diag_12 :
    kilmerMartinMap exampleTensor333 1 1 2 = 0 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(2, 2, 1)` entry of `kilmerMartinMap exampleTensor333` equals `0`. -/
theorem kilmerMartinMap_exampleTensor333_diag_21 :
    kilmerMartinMap exampleTensor333 2 2 1 = 0 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Diagonal `(2, 2, 2)` entry of `kilmerMartinMap exampleTensor333` equals `0`. -/
theorem kilmerMartinMap_exampleTensor333_diag_22 :
    kilmerMartinMap exampleTensor333 2 2 2 = 0 := by
  simp [kilmerMartinMap_exampleTensor333_apply]

/-- Even though `exampleTensor333` is f-diagonal, it differs from its Kilmer–Martin image. -/
theorem exampleTensor333_ne_kilmerMartinMap :
    exampleTensor333 ≠ kilmerMartinMap exampleTensor333 := by
  intro h
  have h0 := congrFun (congrFun (congrFun h 0) 0) 0
  rw [exampleTensor333_apply, kilmerMartinMap_exampleTensor333_diag_00] at h0
  norm_num at h0

theorem tSingularValue_exampleTensor333_zero :
    tSingularValue exampleTensor333 (0 : Fin 3) = Real.sqrt 162 := by
  rw [tSingularValue_def, Fin.sum_univ_three]
  simp_rw [diagEntry_kilmerMartinMap_exampleTensor333]
  rw [kilmerMartinMap_exampleTensor333_diag_00, kilmerMartinMap_exampleTensor333_diag_01,
    kilmerMartinMap_exampleTensor333_diag_02]
  norm_num

theorem tSingularValue_exampleTensor333_one :
    tSingularValue exampleTensor333 (1 : Fin 3) = 6 := by
  rw [tSingularValue_def, Fin.sum_univ_three]
  simp_rw [diagEntry_kilmerMartinMap_exampleTensor333]
  rw [kilmerMartinMap_exampleTensor333_diag_10, kilmerMartinMap_exampleTensor333_diag_11,
    kilmerMartinMap_exampleTensor333_diag_12]
  rw [show (6 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem tSingularValue_exampleTensor333_two :
    tSingularValue exampleTensor333 (2 : Fin 3) = 5 := by
  rw [tSingularValue_def, Fin.sum_univ_three]
  simp_rw [diagEntry_kilmerMartinMap_exampleTensor333]
  rw [kilmerMartinMap_exampleTensor333_diag_20, kilmerMartinMap_exampleTensor333_diag_21,
    kilmerMartinMap_exampleTensor333_diag_22]
  rw [show (5 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The tensor tubal rank of `exampleTensor333` equals `3`. -/
theorem tubalRank_exampleTensor333 : tubalRank exampleTensor333 = 3 := by
  rw [← card_tSingularValue_ne_zero_eq_tubalRank]
  have hne : ∀ i : Fin (min 3 3), tSingularValue exampleTensor333 i ≠ 0 := by
    intro i
    fin_cases i
    · change tSingularValue exampleTensor333 (0 : Fin 3) ≠ 0
      rw [tSingularValue_exampleTensor333_zero]; positivity
    · change tSingularValue exampleTensor333 (1 : Fin 3) ≠ 0
      rw [tSingularValue_exampleTensor333_one]; norm_num
    · change tSingularValue exampleTensor333 (2 : Fin 3) ≠ 0
      rw [tSingularValue_exampleTensor333_two]; norm_num
  simp [hne]

end KilmerMartinImage

end Papers.arxiv_2103_17259
