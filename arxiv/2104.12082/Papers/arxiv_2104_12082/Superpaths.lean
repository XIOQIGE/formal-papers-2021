module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jahfar TK, Chithra AV, "Orderenergetic,
   hypoenergetic and equienergetic graphs resulting from some graph operations",
   arXiv:2104.12082, https://arxiv.org/abs/2104.12082. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_12082.SuperpathQuotient

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2104_12082.Equienergetic

/-!
# Symmetric Superpaths and the `SP(2, 1, 1, 2)` Equiorderenergetic Witness

Formalization of the symmetric superpath results of Section 3 (Theorem 3.4, Corollary 3.5,
Corollary 3.6) and the `SP(2, 1, 1, 2)` example of Section 5 from Jahfar T K and Chithra A V
(`arXiv:2104.12082`), reducing `superpathQuotMatrix m` via Pascal similarity.

## Main declarations

- `charpoly_symmSuperpathGraph` (Theorem 3.4): Characteristic polynomial of
  `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)`.
- `isIntegral_symmSuperpathGraph` (Theorem 3.4): Integrality of `symmSuperpathGraph m`.
- `energy_symmSuperpathGraph` (Corollary 3.5): `ε = m * (m + 1)`.
- `isOrderenergetic_symmSuperpathGraph` (Corollary 3.6): Orderenergeticity of
  `symmSuperpathGraph m`.
- `areEquiorderenergetic_symmSuperpathTwo` (Section 5 witness): `spl_2(SP(2, 1, 1, 2))` and
  `D_3(SP(2, 1, 1, 2))` are equiorderenergetic.

## Source correspondence

Corresponds to `order_and_hypo_modified.tex`, Section 3 and
Section 5:
- Theorem 3.4: `charpoly_symmSuperpathGraph`, `isIntegral_symmSuperpathGraph`.
- Corollary 3.5: `energy_symmSuperpathGraph`.
- Corollary 3.6: `isOrderenergetic_symmSuperpathGraph`.
- Section 5 `SP(2, 1, 1, 2)` witness: `areEquiorderenergetic_symmSuperpathTwo`.

## Formalization Notes

None in this module; see `Papers.arxiv_2104_12082.Counterexamples` and
`README.md#formalization-notes` for disproofs of Section 3 Observation 1 and Observation 2.
-/

public section

namespace Papers.arxiv_2104_12082

open scoped Matrix Polynomial

/-! ### 1. Bipartite Quotient Reduction and Pascal Similarity -/

section PascalConjugation

private def superpathEvenOddEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun
    | .inl k => ⟨2 * k.val, by omega⟩
    | .inr k => ⟨2 * k.val + 1, by omega⟩
  invFun i :=
    if h : i.val % 2 = 0 then .inl ⟨i.val / 2, by omega⟩
    else .inr ⟨i.val / 2, by omega⟩
  left_inv x := by
    rcases x with k | k
    · simp
    · have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceDIte]
      refine congrArg Sum.inr (Fin.ext ?_)
      dsimp; omega
  right_inv i := by
    by_cases h : i.val % 2 = 0
    · simp only [h, ↓reduceDIte]; ext; simp; omega
    · simp only [h, ↓reduceDIte]; ext; simp; omega

private noncomputable def superpathBidiag (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k l ↦
    if k.val = l.val ∨ k.val = l.val + 1 then
      Real.sqrt (((m - k.val : ℕ) : ℝ) * ((l.val + 1 : ℕ) : ℝ))
    else 0

private lemma reindex_superpathQuotMatrix (m : ℕ) :
    (superpathQuotMatrix m).reindex (superpathEvenOddEquiv m).symm (superpathEvenOddEquiv m).symm =
      Matrix.fromBlocks 0 (superpathBidiag m) (superpathBidiag m)ᵀ 0 := by
  ext x y
  rw [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply]
  rcases x with k | k <;> rcases y with l | l
  · simp only [Matrix.fromBlocks_apply₁₁, superpathQuotMatrix_apply,
      superpathEvenOddEquiv, Equiv.coe_fn_mk, Matrix.zero_apply]
    split_ifs with h
    · exfalso; omega
    · rfl
  · simp only [Matrix.fromBlocks_apply₁₂, superpathQuotMatrix_apply, Matrix.of_apply,
      superpathEvenOddEquiv, Equiv.coe_fn_mk, superpathBidiag]
    rw [symmSuperpathSizes_two_mul m k.val (by omega),
      symmSuperpathSizes_two_mul_add_one m l.val (by omega)]
    have hiff : (2 * k.val + 1 = 2 * l.val + 1 ∨ 2 * l.val + 1 + 1 = 2 * k.val) ↔
        (k.val = l.val ∨ k.val = l.val + 1) := by omega
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.transpose_apply, superpathQuotMatrix_apply,
      Matrix.of_apply, superpathEvenOddEquiv, Equiv.coe_fn_mk, superpathBidiag]
    rw [symmSuperpathSizes_two_mul_add_one m k.val (by omega),
      symmSuperpathSizes_two_mul m l.val (by omega)]
    have hiff : (2 * k.val + 1 + 1 = 2 * l.val ∨ 2 * l.val + 1 = 2 * k.val + 1) ↔
        (l.val = k.val ∨ l.val = k.val + 1) := by omega
    split_ifs with h1 h2 h2
    · rw [mul_comm]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  · simp only [Matrix.fromBlocks_apply₂₂, superpathQuotMatrix_apply,
      superpathEvenOddEquiv, Equiv.coe_fn_mk, Matrix.zero_apply]
    split_ifs with h
    · exfalso; omega
    · rfl

private lemma charpoly_comp_sq {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    M.charpoly.comp (Polynomial.X ^ 2) =
      (Matrix.scalar n (Polynomial.X ^ 2) - M.map Polynomial.C).det := by
  let φ : ℝ[X] →+* ℝ[X] := Polynomial.eval₂RingHom Polynomial.C (Polynomial.X ^ 2)
  have hcomp : M.charpoly.comp (Polynomial.X ^ 2) = φ M.charpoly := rfl
  rw [hcomp, Matrix.charpoly, RingHom.map_det]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [φ, Matrix.charmatrix_apply_eq]
  · simp [φ, Matrix.charmatrix_apply_ne, hij]

private lemma charpoly_fromBlocks_zero_diag {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) :
    (Matrix.fromBlocks 0 B Bᵀ 0).charpoly = (Bᵀ * B).charpoly.comp (Polynomial.X ^ 2) := by
  have hcm : (Matrix.fromBlocks 0 B Bᵀ 0).charmatrix =
      Matrix.fromBlocks (Matrix.scalar (Fin m) Polynomial.X) (-B.map Polynomial.C)
        (-Bᵀ.map Polynomial.C) (Matrix.scalar (Fin m) Polynomial.X) := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hij]
    · simp [Matrix.charmatrix_apply_ne]
    · simp [Matrix.charmatrix_apply_ne]
    · by_cases hij : i = j
      · subst hij; simp [Matrix.charmatrix_apply_eq]
      · simp [Matrix.charmatrix_apply_ne, hij]
  have hcomm : Commute (Matrix.scalar (Fin m) (Polynomial.X : ℝ[X])) (-Bᵀ.map Polynomial.C) :=
    Matrix.ext fun i j ↦ by simp [Matrix.scalar_apply]
  rw [Matrix.charpoly, hcm, Matrix.det_fromBlocks_of_commute_left hcomm, charpoly_comp_sq]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.mul_apply, sq, Matrix.map_mul]
  · simp [Matrix.mul_apply, Matrix.scalar_apply, hij, Matrix.map_mul]

private noncomputable def superpathC (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun k l ↦ if k.val = l.val ∨ k.val = l.val + 1 then 1 else 0

private noncomputable def superpathE (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  superpathC m * (Matrix.diagonal fun l : Fin m ↦ ((l.val + 1 : ℕ) : ℝ)) * (superpathC m)ᵀ *
    (Matrix.diagonal fun k : Fin m ↦ ((m - k.val : ℕ) : ℝ))

private lemma charpoly_superpathBidiag_sq (m : ℕ) :
    ((superpathBidiag m)ᵀ * superpathBidiag m).charpoly = (superpathE m).charpoly := by
  set D₁ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun k : Fin m ↦ Real.sqrt ((m - k.val : ℕ) : ℝ)
  set D₂ : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun l : Fin m ↦ Real.sqrt ((l.val + 1 : ℕ) : ℝ)
  have hB : superpathBidiag m = D₁ * superpathC m * D₂ := by
    ext k l
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp only [superpathBidiag, superpathC, Matrix.of_apply]
    by_cases h : k.val = l.val ∨ k.val = l.val + 1
    · simp only [h, ↓reduceIte, one_mul]
      exact Real.sqrt_mul (Nat.cast_nonneg _) _
    · simp [h]
  have hD₁ : D₁ * D₁ = Matrix.diagonal fun k : Fin m ↦ ((m - k.val : ℕ) : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D₁]
    · simp [D₁, hij]
  have hD₂ : D₂ * D₂ = Matrix.diagonal fun l : Fin m ↦ ((l.val + 1 : ℕ) : ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [D₂, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
      exact Real.mul_self_sqrt (by positivity)
    · simp [D₂, hij]
  have hD₁T : D₁ᵀ = D₁ := Matrix.diagonal_transpose _
  have hD₂T : D₂ᵀ = D₂ := Matrix.diagonal_transpose _
  rw [Matrix.charpoly_mul_comm, hB, Matrix.transpose_mul, Matrix.transpose_mul, hD₁T, hD₂T]
  have hassoc : (D₁ * superpathC m * D₂) * (D₂ * ((superpathC m)ᵀ * D₁)) =
      D₁ * (superpathC m * (D₂ * D₂) * (superpathC m)ᵀ * D₁) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.charpoly_mul_comm D₁]
  have hassoc2 : (superpathC m * (D₂ * D₂) * (superpathC m)ᵀ * D₁) * D₁ =
      superpathC m * (D₂ * D₂) * (superpathC m)ᵀ * (D₁ * D₁) := by
    simp only [Matrix.mul_assoc]
  rw [hassoc2, hD₁, hD₂]
  rfl

private lemma sum_ite_val_eq (m a : ℕ) (c : ℝ) :
    (∑ k : Fin m, if k.val = a then c else 0) = if a < m then c else 0 := by
  by_cases h : a < m
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨a, h⟩]
    · simp
    · intro k _ hk
      have hk' : k.val ≠ a := fun hv ↦ hk (Fin.ext hv)
      simp [hk']
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk' : k.val ≠ a := by omega
    simp [hk']

private lemma superpathE_apply (m : ℕ) (k j : Fin m) :
    superpathE m k j =
      ((m - j.val : ℕ) : ℝ) *
        (if k = j then 2 * (j.val : ℝ) + 1
         else if k.val + 1 = j.val then ((k.val + 1 : ℕ) : ℝ)
         else if j.val + 1 = k.val then ((j.val + 1 : ℕ) : ℝ)
         else 0) := by
  simp only [superpathE]
  rw [Matrix.mul_diagonal, Matrix.mul_apply, mul_comm]
  congr 1
  simp_rw [Matrix.mul_diagonal, Matrix.transpose_apply, superpathC, Matrix.of_apply]
  have hterm (x : Fin m) :
      (if k.val = x.val ∨ k.val = x.val + 1 then (1 : ℝ) else 0) * ((x.val + 1 : ℕ) : ℝ) *
        (if j.val = x.val ∨ j.val = x.val + 1 then (1 : ℝ) else 0) =
      (if x = k then (if j.val = k.val ∨ j.val = k.val + 1 then ((k.val + 1 : ℕ) : ℝ) else 0)
       else 0) +
      (if 0 < k.val then
        if x.val = k.val - 1 then
          if j.val = k.val - 1 ∨ j.val = k.val then ((k.val : ℕ) : ℝ) else 0
        else 0
       else 0) := by
    by_cases h1 : x = k
    · subst h1
      by_cases hpos : 0 < x.val
      · simp [hpos, show x.val ≠ x.val - 1 by omega]
      · simp [hpos]
    · have hneq : k.val ≠ x.val := fun h ↦ h1 (Fin.ext h.symm)
      by_cases h2 : 0 < k.val ∧ x.val = k.val - 1
      · have hx : k.val - 1 = x.val := h2.2.symm
        have hk : k.val = x.val + 1 := by omega
        rw [hx, hk]
        simp [h1]
      · have hnk : ¬(k.val = x.val ∨ k.val = x.val + 1) := by omega
        by_cases hpos : 0 < k.val
        · have hxne : x.val ≠ k.val - 1 := fun hv ↦ h2 ⟨hpos, hv⟩
          simp [h1, hnk, hpos, hxne]
        · simp [h1, hnk, hpos]
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hsum2 :
      (∑ x : Fin m, if 0 < k.val then
          if x.val = k.val - 1 then
            if j.val = k.val - 1 ∨ j.val = k.val then ((k.val : ℕ) : ℝ) else 0
          else 0
        else 0) =
      if 0 < k.val then
        if j.val = k.val - 1 ∨ j.val = k.val then ((k.val : ℕ) : ℝ) else 0
      else 0 := by
    by_cases hpos : 0 < k.val
    · simp only [hpos, ↓reduceIte, sum_ite_val_eq, show k.val - 1 < m by omega]
    · simp [hpos]
  rw [hsum2]
  by_cases hkj : k = j
  · subst hkj
    by_cases hpos : 0 < k.val
    · simp [hpos]; ring
    · simp [show k.val = 0 by omega]
  · have hkv : k.val ≠ j.val := Fin.val_ne_of_ne hkj
    by_cases h1 : k.val + 1 = j.val
    · have hjv : ¬(j.val = k.val - 1 ∨ j.val = k.val) := by omega
      have hjk : j.val = k.val + 1 := h1.symm
      rw [hjk]
      by_cases hpos : 0 < k.val
      · simp [hkj, hpos, show k.val + 1 ≠ k.val - 1 by omega]
      · simp [hkj, hpos]
    · by_cases h2 : j.val + 1 = k.val
      · have hk : k.val = j.val + 1 := h2.symm
        rw [hk]
        simp [hkj, show j.val ≠ j.val + 1 + 1 by omega]; omega
      · have hnone1 : ¬(j.val = k.val ∨ j.val = k.val + 1) := by omega
        have hnone2 : ¬(j.val = k.val - 1 ∨ j.val = k.val) := by omega
        by_cases hpos : 0 < k.val <;> simp [hkj, h1, h2, hnone1, hnone2, hpos]

private noncomputable def pascalMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (Nat.choose i.val j.val : ℝ)

private noncomputable def bidiagUpperMat (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i k ↦
    if k = i then ((i.val + 1 : ℕ) : ℝ) ^ 2
    else if k.val = i.val + 1 then
      ((i.val + 1 : ℕ) : ℝ) * (((m : ℝ) - (i.val : ℝ)) - 1)
    else 0

private lemma choose_succ_mul_real (a b : ℕ) :
    ((b + 1 : ℕ) : ℝ) * (Nat.choose a (b + 1) : ℝ) =
      ((a : ℝ) - (b : ℝ)) * (Nat.choose a b : ℝ) := by
  by_cases hba : b ≤ a
  · have hnat := Nat.choose_succ_right_eq a b
    have hR : ((Nat.choose a (b + 1) * (b + 1) : ℕ) : ℝ) = ((Nat.choose a b * (a - b) : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast [Nat.cast_sub hba] at hR ⊢
    linarith
  · have h1 : Nat.choose a (b + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : Nat.choose a b = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

private lemma pascal_mul_superpathE (m : ℕ) :
    pascalMat m * superpathE m = bidiagUpperMat m * pascalMat m := by
  ext i j
  have hlhs : (pascalMat m * superpathE m) i j =
      ((m - j.val : ℕ) : ℝ) *
        ((if 0 < j.val then (Nat.choose i.val (j.val - 1) : ℝ) * (j.val : ℝ) else 0) +
          (Nat.choose i.val j.val : ℝ) * (2 * (j.val : ℝ) + 1) +
          (Nat.choose i.val (j.val + 1) : ℝ) * ((j.val + 1 : ℕ) : ℝ)) := by
    rw [Matrix.mul_apply]
    simp_rw [pascalMat, Matrix.of_apply, superpathE_apply, ← mul_assoc,
      mul_comm _ ((m - j.val : ℕ) : ℝ), mul_assoc, ← Finset.mul_sum]
    congr 1
    have hterm (k : Fin m) :
        (Nat.choose i.val k.val : ℝ) *
            (if k = j then 2 * (j.val : ℝ) + 1
             else if k.val + 1 = j.val then ((k.val + 1 : ℕ) : ℝ)
             else if j.val + 1 = k.val then ((j.val + 1 : ℕ) : ℝ)
             else 0) =
          (if k = j then (Nat.choose i.val j.val : ℝ) * (2 * (j.val : ℝ) + 1) else 0) +
            (if 0 < j.val then
              if k.val = j.val - 1 then (Nat.choose i.val (j.val - 1) : ℝ) * (j.val : ℝ) else 0
             else 0) +
            (if k.val = j.val + 1 then
              (Nat.choose i.val (j.val + 1) : ℝ) * ((j.val + 1 : ℕ) : ℝ) else 0) := by
      by_cases h0 : k = j
      · subst h0
        by_cases hpos : 0 < k.val
        · simp [hpos, show k.val ≠ k.val - 1 by omega]
        · simp [hpos]
      · have hkv : k.val ≠ j.val := Fin.val_ne_of_ne h0
        by_cases h1 : 0 < j.val ∧ k.val = j.val - 1
        · have h1' : k.val + 1 = j.val := by omega
          have hne : k.val ≠ j.val + 1 := by omega
          simp only [h0, h1', ↓reduceIte, h1.1, hne, add_zero, zero_add]
          rw [h1.2]
          simp
        · have h1n : ¬(k.val + 1 = j.val) := by omega
          by_cases h2 : k.val = j.val + 1
          · rw [h2]
            simp [h0, show j.val + 1 + 1 ≠ j.val by omega, show j.val + 1 ≠ j.val - 1 by omega]
          · have h2n : ¬(j.val + 1 = k.val) := by omega
            by_cases hpos : 0 < j.val
            · have hne : k.val ≠ j.val - 1 := fun hv ↦ h1 ⟨hpos, hv⟩
              simp [h0, h1n, h2, h2n, hpos, hne]
            · simp [h0, h1n, h2, h2n, hpos]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum1 :
        (∑ k : Fin m, if 0 < j.val then
            if k.val = j.val - 1 then (Nat.choose i.val (j.val - 1) : ℝ) * (j.val : ℝ) else 0
          else 0) =
        if 0 < j.val then (Nat.choose i.val (j.val - 1) : ℝ) * (j.val : ℝ) else 0 := by
      by_cases hpos : 0 < j.val
      · simp only [hpos, ↓reduceIte, sum_ite_val_eq, show j.val - 1 < m by omega]
      · simp [hpos]
    have hsum2 :
        (∑ k : Fin m, if k.val = j.val + 1 then
            (Nat.choose i.val (j.val + 1) : ℝ) * ((j.val + 1 : ℕ) : ℝ) else 0) =
          (Nat.choose i.val (j.val + 1) : ℝ) * ((j.val + 1 : ℕ) : ℝ) := by
      rw [sum_ite_val_eq]
      split_ifs with hlt
      · rfl
      · have hzero : Nat.choose i.val (j.val + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hzero]
    rw [hsum1, hsum2]
    ring
  have hrhs : (bidiagUpperMat m * pascalMat m) i j =
      ((i.val + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose i.val j.val : ℝ) +
        ((i.val + 1 : ℕ) : ℝ) * (((m : ℝ) - (i.val : ℝ)) - 1) *
          (Nat.choose (i.val + 1) j.val : ℝ) := by
    rw [Matrix.mul_apply]
    have hterm (k : Fin m) :
        bidiagUpperMat m i k * pascalMat m k j =
          (if k = i then ((i.val + 1 : ℕ) : ℝ) ^ 2 * (Nat.choose i.val j.val : ℝ) else 0) +
            (if k.val = i.val + 1 then
              ((i.val + 1 : ℕ) : ℝ) * (((m : ℝ) - (i.val : ℝ)) - 1) *
                (Nat.choose (i.val + 1) j.val : ℝ)
             else 0) := by
      simp only [bidiagUpperMat, pascalMat, Matrix.of_apply]
      by_cases h0 : k = i
      · subst h0; simp
      · by_cases h1 : k.val = i.val + 1 <;> simp [h0, h1]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_ite_val_eq]
    split_ifs with hlt
    · rfl
    · have him : i.val + 1 = m := by omega
      have : (m : ℝ) = (i.val : ℝ) + 1 := by exact_mod_cast him.symm
      simp [show (m : ℝ) - (i.val : ℝ) - 1 = 0 by linarith]
  rw [hlhs, hrhs, Nat.cast_sub (le_of_lt j.isLt)]
  have h1 := choose_succ_mul_real i.val j.val
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · simp [hj0] at h1 ⊢
    ring_nf
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjpos h]
    have hj_eq : j.val = (j.val - 1) + 1 := (Nat.sub_add_cancel hjpos).symm
    have h2 : (Nat.choose i.val j.val : ℝ) * (j.val : ℝ) =
        ((i.val : ℝ) - ((j.val - 1 : ℕ) : ℝ)) * (Nat.choose i.val (j.val - 1) : ℝ) := by
      have hc := choose_succ_mul_real i.val (j.val - 1)
      rw [← hj_eq] at hc
      linarith
    have h3 : (Nat.choose (i.val + 1) j.val : ℝ) =
        (Nat.choose i.val (j.val - 1) : ℝ) + (Nat.choose i.val j.val : ℝ) := by
      have hp := Nat.choose_succ_succ' i.val (j.val - 1)
      rw [← hj_eq] at hp
      exact_mod_cast hp
    have hj_sub : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
      rw [Nat.cast_sub hjpos, Nat.cast_one]
    rw [hj_sub] at h2
    rw [h3]
    push_cast at h1 h2 ⊢
    nlinarith [h1, h2]

private lemma charpoly_superpathE (m : ℕ) :
    (superpathE m).charpoly =
      ∏ k : Fin m, (Polynomial.X - Polynomial.C (((k.val + 1 : ℕ) : ℝ) ^ 2)) := by
  have hP_lower : (pascalMat m).IsLowerTriangular := by
    intro i j hij
    simp only [pascalMat, Matrix.of_apply, Nat.cast_eq_zero]
    exact Nat.choose_eq_zero_of_lt hij
  have hP_det : (pascalMat m).det = 1 := by
    rw [Matrix.det_of_isLowerTriangular (pascalMat m) hP_lower]
    simp [pascalMat]
  let u : (Matrix (Fin m) (Fin m) ℝ)ˣ :=
    Matrix.nonsingInvUnit (pascalMat m) (by rw [hP_det]; exact isUnit_one)
  have hu : (u : Matrix (Fin m) (Fin m) ℝ) = pascalMat m := rfl
  have hconj : (u : Matrix (Fin m) (Fin m) ℝ) * superpathE m =
      bidiagUpperMat m * (u : Matrix (Fin m) (Fin m) ℝ) := by
    simpa [hu] using pascal_mul_superpathE m
  have hE_eq : superpathE m =
      ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) *
        (bidiagUpperMat m * (u : Matrix (Fin m) (Fin m) ℝ)) := by
    calc
      superpathE m = 1 * superpathE m := (one_mul _).symm
      _ = ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix _ _ _) *
            ((u : Matrix _ _ _) * superpathE m) := by
          rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      _ = _ := by rw [hconj]
  rw [hE_eq, Matrix.charpoly_mul_comm, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, Matrix.mul_one]
  have hT_upper : (bidiagUpperMat m).charmatrix.IsUpperTriangular := by
    intro i j hij
    have hij' : j.val ≠ i.val ∧ j.val ≠ i.val + 1 := by
      have hlt : j.val < i.val := hij
      omega
    have hne : i ≠ j := Fin.ne_of_gt hij
    rw [Matrix.charmatrix_apply_ne _ _ _ hne]
    simp [bidiagUpperMat, hne.symm, hij'.2]
  rw [Matrix.charpoly, Matrix.det_of_isUpperTriangular hT_upper]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [Matrix.charmatrix_apply_eq, bidiagUpperMat]

end PascalConjugation

/-! ### 2. Main Theorems: Theorem 3.4, Corollaries 3.5–3.6, and Section 5 Witness -/

section MainTheorems

/-- For every `m : ℕ`, the adjacency characteristic polynomial of
`SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` is
`X ^ (m * (m - 1)) * ∏ k : Fin m, (X - (k + 1)) * (X + (k + 1))`. -/
theorem charpoly_symmSuperpathGraph (m : ℕ) :
    ((symmSuperpathGraph m).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (m * (m - 1)) *
        ∏ k : Fin m,
          (Polynomial.X - ((k.val + 1 : ℕ) : ℝ[X])) *
            (Polynomial.X + ((k.val + 1 : ℕ) : ℝ[X])) := by
  rw [charpoly_symmSuperpathGraph_eq_charpoly_quot,
    ← Matrix.charpoly_reindex (superpathEvenOddEquiv m).symm,
    reindex_superpathQuotMatrix, charpoly_fromBlocks_zero_diag, charpoly_superpathBidiag_sq,
    charpoly_superpathE, mul_comm (Polynomial.X ^ (m * (m - 1)))]
  congr 1
  simp only [Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_pow, map_natCast]
  ring

private lemma symmSuperpath_prod_ne_zero (m : ℕ) :
    (∏ k : Fin m,
      (Polynomial.X - ((k.val + 1 : ℕ) : ℝ[X])) *
        (Polynomial.X + ((k.val + 1 : ℕ) : ℝ[X]))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ mul_ne_zero ?_ ?_
  · rw [← map_natCast Polynomial.C]
    exact Polynomial.X_sub_C_ne_zero _
  · rw [show Polynomial.X + ((k.val + 1 : ℕ) : ℝ[X]) =
        Polynomial.X - Polynomial.C (-((k.val + 1 : ℕ) : ℝ)) by
      rw [map_neg, map_natCast, sub_neg_eq_add]]
    exact Polynomial.X_sub_C_ne_zero _

private lemma roots_X_sub_mul_X_add_nat (c : ℕ) :
    ((Polynomial.X - ((c : ℕ) : ℝ[X])) * (Polynomial.X + ((c : ℕ) : ℝ[X]))).roots =
      {(c : ℝ), -(c : ℝ)} := by
  have h1 : Polynomial.X - ((c : ℕ) : ℝ[X]) = Polynomial.X - Polynomial.C (c : ℝ) := by
    rw [map_natCast]
  have h2 : Polynomial.X + ((c : ℕ) : ℝ[X]) = Polynomial.X - Polynomial.C (-(c : ℝ)) := by
    rw [map_neg, map_natCast, sub_neg_eq_add]
  rw [h1, h2, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

private lemma sum_two_mul_fin_succ (m : ℕ) :
    ∑ k : Fin m, (2 * ((k.val : ℝ) + 1)) = (m : ℝ) * ((m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

/-- For every `m : ℕ`, `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` is an integral graph. -/
theorem isIntegral_symmSuperpathGraph (m : ℕ) :
    (symmSuperpathGraph m).IsIntegral := by
  rw [SimpleGraph.isIntegral_iff, charpoly_symmSuperpathGraph]
  have hprod_ne := symmSuperpath_prod_ne_zero m
  intro r hr
  rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hprod_ne),
    Multiset.mem_add] at hr
  rcases hr with hr0 | hrprod
  · rw [Polynomial.roots_pow, Polynomial.roots_X, Multiset.mem_nsmul] at hr0
    obtain ⟨_, h0⟩ := hr0
    rw [Multiset.mem_singleton] at h0
    exact ⟨0, by simp [h0]⟩
  · rw [Polynomial.roots_prod _ _ hprod_ne, Multiset.mem_bind] at hrprod
    obtain ⟨k, -, hrk⟩ := hrprod
    rw [roots_X_sub_mul_X_add_nat, Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hrk
    rcases hrk with rfl | rfl
    · exact ⟨(k.val + 1 : ℤ), by push_cast; rfl⟩
    · exact ⟨-((k.val + 1 : ℕ) : ℤ), by push_cast; rfl⟩

/-- For every `m : ℕ`, the energy of `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` is `m * (m + 1)`.
-/
theorem energy_symmSuperpathGraph (m : ℕ) :
    (symmSuperpathGraph m).energy = (m : ℝ) * ((m : ℝ) + 1) := by
  have hprod_ne := symmSuperpath_prod_ne_zero m
  rw [SimpleGraph.energy_eq_charpolyEnergy, Matrix.charpolyEnergy_def, charpoly_symmSuperpathGraph,
    Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hprod_ne),
    Polynomial.roots_pow, Polynomial.roots_X, Polynomial.roots_prod _ _ hprod_ne,
    Multiset.map_add, Multiset.sum_add, Multiset.nsmul_singleton, Multiset.map_replicate,
    Multiset.sum_replicate, nsmul_eq_mul, abs_zero, mul_zero, zero_add,
    Multiset.map_bind, Multiset.sum_bind, ← Finset.sum_eq_multiset_sum]
  have hterm (k : Fin m) :
      (Multiset.map abs
          (((Polynomial.X - ((k.val + 1 : ℕ) : ℝ[X])) *
            (Polynomial.X + ((k.val + 1 : ℕ) : ℝ[X]))).roots)).sum =
        2 * ((k.val : ℝ) + 1) := by
    rw [roots_X_sub_mul_X_add_nat]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (k.val + 1))]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  exact sum_two_mul_fin_succ m

/-- For every `m : ℕ`, `SP(m, 1, m - 1, 2, ..., 2, m - 1, 1, m)` is orderenergetic. -/
theorem isOrderenergetic_symmSuperpathGraph (m : ℕ) :
    IsOrderenergetic (symmSuperpathGraph m) := by
  rw [isOrderenergetic_def, energy_symmSuperpathGraph, card_symmSuperpath_vertex]
  push_cast
  ring

/-- `spl_2(SP(2, 1, 1, 2))` and `D_3(SP(2, 1, 1, 2))` are equiorderenergetic. -/
theorem areEquiorderenergetic_symmSuperpathTwo :
    AreEquiorderenergetic
      ((symmSuperpathGraph 2).multiSplittingGraph 2)
      ((symmSuperpathGraph 2).shadowGraph 3) := by
  have : Nonempty (Σ i : Fin (2 * 2), Fin (symmSuperpathSizes 2 i)) :=
    ⟨⟨0, ⟨0, one_le_symmSuperpathSizes 2 0⟩⟩⟩
  exact areEquiorderenergetic_multiSplittingGraph_two_shadowGraph_three
    (isOrderenergetic_symmSuperpathGraph 2)

end MainTheorems

end Papers.arxiv_2104_12082
