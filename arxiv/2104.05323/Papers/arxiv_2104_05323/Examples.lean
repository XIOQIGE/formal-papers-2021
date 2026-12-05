module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Tichavsky, "Characterization of
   Decomposition of Matrix Multiplication Tensors", arXiv:2104.05323,
   https://arxiv.org/abs/2104.05323. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.BilinearScheme
public import Papers.arxiv_2104_05323.Defs
public import Papers.arxiv_2104_05323.Signature

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2104_05323.Formulation

/-!
# Explicit Decompositions of `T_{222}`, `T_{444}`, and `T_{333}`

This module formalizes the explicit matrix multiplication tensor decompositions and signature
computations from Sections 4.1, 5, 5.1, 5.2, 6.1, and 6.2 of Petr Tichavsky, *Characterization of
Decomposition of Matrix Multiplication Tensors* (`arXiv:2104.05323`):

* Strassen's rank-7 ternary decomposition of `T_{222}`, bridged directly from
  `PaperLib.LinearAlgebra.Matrix.BilinearScheme.strassen`, with signature and rank signatures
  `(2, 1, 1, 1, 1, 1, 1)`.
* Double Strassen's rank-49 ternary decomposition of `T_{444}` via the Kronecker product, with
  signature counts `(4 × 1, 2 × 12, 1 × 36)` and `s^A = s^B = s^C = s`.
* The cyclically symmetric rank-23 ternary decomposition of `T_{333}` (Section 5, eq. (459)),
  its `49` nonzero entries per factor matrix, its full `4 × 23` matrix signature `S`, and its
  explicit `3 × 6` upper and lower bases `U_A`, `L_A` (eqs. (494)–(501)).
* The 4-parameter cyclically symmetric rank-23 family `A(a, b, d, f)` of `T_{333}` (Section 5.2),
  valid for all nonzero `a, b, d, f` in any field `K`, ternary for `a, b, d, f ∈ {-1, 1}`, and
  witnessing that identical vector, rank, and generalized signatures do not imply De Groote
  equivalence (`(1, 1, 1, 1)` vs. `(2, 1, 1, 1)`).
-/

public section

namespace Papers.arxiv_2104_05323

open Matrix

/-! ### Bridge to `PaperLib`'s `Matrix.BilinearMulScheme` and Strassen's `T_{222}` -/

section Strassen

/-- Left factor matrix extracted from a `Matrix.BilinearMulScheme`. -/
def ofSchemeA {P Q S R : ℕ} (M : Matrix.BilinearMulScheme (Fin P) (Fin Q) (Fin S) R) :
    Matrix (Fin P × Fin Q) (Fin R) ℤ :=
  Matrix.of fun pq r ↦ M.leftWeight r pq.1 pq.2

/-- Middle factor matrix extracted from a `Matrix.BilinearMulScheme`. -/
def ofSchemeB {P Q S R : ℕ} (M : Matrix.BilinearMulScheme (Fin P) (Fin Q) (Fin S) R) :
    Matrix (Fin Q × Fin S) (Fin R) ℤ :=
  Matrix.of fun qs r ↦ M.rightWeight r qs.1 qs.2

/-- Output factor matrix extracted from a `Matrix.BilinearMulScheme`. -/
def ofSchemeC {P Q S R : ℕ} (M : Matrix.BilinearMulScheme (Fin P) (Fin Q) (Fin S) R) :
    Matrix (Fin S × Fin P) (Fin R) ℤ :=
  Matrix.of fun sp r ↦ M.outWeight r sp.2 sp.1

/-- An exact `Matrix.BilinearMulScheme` satisfying the Brent equations yields an exact integer
CP decomposition of `T_{PQS}`. -/
theorem isCPDecomp_of_satisfiesBrent {P Q S R : ℕ}
    {M : Matrix.BilinearMulScheme (Fin P) (Fin Q) (Fin S) R}
    (h : M.SatisfiesBrent) :
    IsCPDecomp (ofSchemeA M) (ofSchemeB M) (ofSchemeC M) := by
  rw [isCPDecomp_iff]
  intro p p' q q' s s'
  have hb := h p' p q q' s' s
  have hsum :
      (∑ r : Fin R, ofSchemeA M (p, q) r * ofSchemeB M (q', s) r * ofSchemeC M (s', p') r) =
        ∑ r : Fin R, M.outWeight r p' s' * M.leftWeight r p q * M.rightWeight r q' s :=
    Finset.sum_congr rfl fun r _ ↦ by
      simp only [ofSchemeA, ofSchemeB, ofSchemeC, Matrix.of_apply]
      ring
  rw [hsum, hb]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> by_cases hs : s = s' <;>
    simp [hp, hq, hs, eq_comm]

/-- Left factor matrix of Strassen's rank-7 decomposition of `T_{222}`. -/
def strassenA : Matrix (Fin 2 × Fin 2) (Fin 7) ℤ :=
  ofSchemeA Matrix.BilinearMulScheme.strassen

/-- Middle factor matrix of Strassen's rank-7 decomposition of `T_{222}`. -/
def strassenB : Matrix (Fin 2 × Fin 2) (Fin 7) ℤ :=
  ofSchemeB Matrix.BilinearMulScheme.strassen

/-- Output factor matrix of Strassen's rank-7 decomposition of `T_{222}`. -/
def strassenC : Matrix (Fin 2 × Fin 2) (Fin 7) ℤ :=
  ofSchemeC Matrix.BilinearMulScheme.strassen

/-- Strassen's rank-7 matrices form an exact integer CP decomposition of `T_{222}`. -/
theorem isCPDecomp_strassen : IsCPDecomp strassenA strassenB strassenC :=
  isCPDecomp_of_satisfiesBrent Matrix.BilinearMulScheme.satisfiesBrent_strassen

/-- Strassen's decomposition of `T_{222}` has ternary entries in `{-1, 0, 1}`. -/
theorem strassen_ternary :
    (∀ pq r, strassenA pq r ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ qs r, strassenB qs r ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ sp r, strassenC sp r ∈ ({-1, 0, 1} : Set ℤ)) := by
  have h := Matrix.BilinearMulScheme.isTernary_strassen
  exact ⟨fun ⟨p, q⟩ r ↦ h.1 r p q, fun ⟨q, s⟩ r ↦ h.2.1 r q s, fun ⟨s, p⟩ r ↦ h.2.2 r p s⟩

/-- Strassen's decomposition of `T_{222}` has signature `(2, 1, 1, 1, 1, 1, 1)`
(Section 4.1, line 366). -/
theorem signature_strassen :
    signature strassenA strassenB strassenC = ![2, 1, 1, 1, 1, 1, 1] := by
  funext r
  simp only [signature_apply, Fintype.sum_prod_type, auxF_apply]
  revert r
  decide

private lemma rank_strassen_slice_two (M : Matrix (Fin 2) (Fin 2) ℚ) (hdet : M.det ≠ 0) :
    M.rank = 2 :=
  le_antisymm (by simpa using Matrix.rank_le_card_width M)
    (rank_ge_of_submatrix_det_ne_zero M id id (by simpa using hdet))

private def strassenPivotA : Fin 7 → Fin 2 × Fin 2
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 0) | 3 => (1, 1)
  | 4 => (0, 0) | 5 => (0, 0) | 6 => (1, 0)

private def strassenPivotB : Fin 7 → Fin 2 × Fin 2
  | 0 => (0, 0) | 1 => (0, 0) | 2 => (1, 0) | 3 => (0, 0)
  | 4 => (1, 1) | 5 => (0, 0) | 6 => (0, 1)

private def strassenPivotC : Fin 7 → Fin 2 × Fin 2
  | 0 => (0, 0) | 1 => (1, 0) | 2 => (0, 1) | 3 => (0, 0)
  | 4 => (0, 0) | 5 => (1, 1) | 6 => (0, 0)

private lemma rank_strassen_slice_of_int
    (S : Fin 7 → Matrix (Fin 2) (Fin 2) ℤ)
    (piv : Fin 7 → Fin 2 × Fin 2)
    (h0 : S 0 0 0 * S 0 1 1 - S 0 0 1 * S 0 1 0 ≠ 0)
    (h1 : ∀ r : Fin 7, r ≠ 0 →
      S r (piv r).1 (piv r).2 ≠ 0 ∧
        ∀ i j : Fin 2, S r i j * S r (piv r).1 (piv r).2 =
          S r i (piv r).2 * S r (piv r).1 j)
    (r : Fin 7) :
    ((S r).map (Int.cast : ℤ → ℚ)).rank = if r = 0 then 2 else 1 := by
  by_cases hr : r = 0
  · subst hr
    simp only [↓reduceIte]
    refine rank_strassen_slice_two _ ?_
    rw [Matrix.det_fin_two]
    simp only [Matrix.map_apply]
    exact_mod_cast h0
  · simp only [hr, ↓reduceIte]
    rcases h1 r hr with ⟨hpiv, hprop⟩
    refine rank_eq_one_of_proportional _ (piv r).1 (piv r).2 ?_ fun i j ↦ ?_
    · simpa [Matrix.map_apply] using hpiv
    · simpa [Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) (hprop i j)

/-- All three rank signatures of Strassen's decomposition over `ℚ` equal its vector signature
`(2, 1, 1, 1, 1, 1, 1)` (Section 5, line 439). -/
theorem rankSignature_strassen (r : Fin 7) :
    rankSignatureA (strassenA.map (Int.cast : ℤ → ℚ)) r = (if r = 0 then 2 else 1) ∧
    rankSignatureB (strassenB.map (Int.cast : ℤ → ℚ)) r = (if r = 0 then 2 else 1) ∧
    rankSignatureC (strassenC.map (Int.cast : ℤ → ℚ)) r = (if r = 0 then 2 else 1) := by
  rw [rankSignatureA_eq, rankSignatureB_eq, rankSignatureC_eq]
  have hA : sliceA (strassenA.map (Int.cast : ℤ → ℚ)) r =
      (Matrix.of fun i j ↦ strassenA (j, i) r).map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [sliceA_apply]
  have hB : sliceB (strassenB.map (Int.cast : ℤ → ℚ)) r =
      (Matrix.of fun i j ↦ strassenB (j, i) r).map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [sliceB_apply]
  have hC : sliceC (strassenC.map (Int.cast : ℤ → ℚ)) r =
      (Matrix.of fun i j ↦ strassenC (j, i) r).map (Int.cast : ℤ → ℚ) := by
    ext i j; simp [sliceC_apply]
  rw [hA, hB, hC]
  exact ⟨rank_strassen_slice_of_int (fun r ↦ Matrix.of fun i j ↦ strassenA (j, i) r)
      strassenPivotA (by decide) (by decide) r,
    rank_strassen_slice_of_int (fun r ↦ Matrix.of fun i j ↦ strassenB (j, i) r)
      strassenPivotB (by decide) (by decide) r,
    rank_strassen_slice_of_int (fun r ↦ Matrix.of fun i j ↦ strassenC (j, i) r)
      strassenPivotC (by decide) (by decide) r⟩

end Strassen

/-! ### Double Strassen Decomposition of `T_{444}` (Sections 4.1, 5, 6.2) -/

section DoubleStrassen

/-- Left factor matrix of the Double Strassen rank-49 decomposition of `T_{444}`. -/
def doubleStrassenA : Matrix (Fin 4 × Fin 4) (Fin 49) ℤ :=
  kronDecompA strassenA strassenA

/-- Middle factor matrix of the Double Strassen rank-49 decomposition of `T_{444}`. -/
def doubleStrassenB : Matrix (Fin 4 × Fin 4) (Fin 49) ℤ :=
  kronDecompB strassenB strassenB

/-- Output factor matrix of the Double Strassen rank-49 decomposition of `T_{444}`. -/
def doubleStrassenC : Matrix (Fin 4 × Fin 4) (Fin 49) ℤ :=
  kronDecompC strassenC strassenC

/-- Double Strassen yields an exact rank-49 integer CP decomposition of `T_{444}`. -/
theorem isCPDecomp_doubleStrassen :
    IsCPDecomp doubleStrassenA doubleStrassenB doubleStrassenC :=
  isCPDecomp_kronDecomp isCPDecomp_strassen isCPDecomp_strassen

/-- Signature formula for Double Strassen: entry `(r₁, r₂)` equals `4` if `r₁ = r₂ = 0`, `2` if
exactly one of `r₁, r₂` is `0`, and `1` otherwise (giving counts `1, 12, 36`; Section 4.1
line 369 & Section 6.2 line 588). -/
theorem signature_doubleStrassen (r₁ r₂ : Fin 7) :
    signature doubleStrassenA doubleStrassenB doubleStrassenC (finProdFinEquiv (r₁, r₂)) =
      (if r₁ = 0 then (2 : ℤ) else 1) * (if r₂ = 0 then 2 else 1) := by
  rw [doubleStrassenA, doubleStrassenB, doubleStrassenC, signature_kronDecomp, signature_strassen]
  fin_cases r₁ <;> fin_cases r₂ <;> rfl

/-- Exact multiplicity counts of the Double Strassen signature: one `4`, twelve `2`s, and
thirty-six `1`s (Section 4.1, line 369). -/
theorem doubleStrassen_signature_counts :
    (Finset.univ.filter fun r : Fin 49 ↦
      signature doubleStrassenA doubleStrassenB doubleStrassenC r = 4).card = 1 ∧
    (Finset.univ.filter fun r : Fin 49 ↦
      signature doubleStrassenA doubleStrassenB doubleStrassenC r = 2).card = 12 ∧
    (Finset.univ.filter fun r : Fin 49 ↦
      signature doubleStrassenA doubleStrassenB doubleStrassenC r = 1).card = 36 := by
  have hval : ∀ r : Fin 49,
      signature doubleStrassenA doubleStrassenB doubleStrassenC r =
        (if ((finProdFinEquiv (m := 7) (n := 7)).symm r).1 = 0 then (2 : ℤ) else 1) *
        (if ((finProdFinEquiv (m := 7) (n := 7)).symm r).2 = 0 then 2 else 1) := by
    intro r
    have hr := signature_doubleStrassen ((finProdFinEquiv (m := 7) (n := 7)).symm r).1
      ((finProdFinEquiv (m := 7) (n := 7)).symm r).2
    simpa [Equiv.apply_symm_apply] using hr
  simp_rw [hval]
  decide

/-- For Double Strassen over `ℚ`, all three rank signatures equal the ordinary signature
(Section 5, line 439 & Section 6.2, line 588). -/
theorem doubleStrassen_rankSignature_eq_signature (r : Fin 49) :
    (rankSignatureA (doubleStrassenA.map (Int.cast : ℤ → ℚ)) r : ℤ) =
      signature doubleStrassenA doubleStrassenB doubleStrassenC r ∧
    (rankSignatureB (doubleStrassenB.map (Int.cast : ℤ → ℚ)) r : ℤ) =
      signature doubleStrassenA doubleStrassenB doubleStrassenC r ∧
    (rankSignatureC (doubleStrassenC.map (Int.cast : ℤ → ℚ)) r : ℤ) =
      signature doubleStrassenA doubleStrassenB doubleStrassenC r := by
  set p := (finProdFinEquiv (m := 7) (n := 7)).symm r
  have hr : r = finProdFinEquiv (m := 7) (n := 7) (p.1, p.2) :=
    (Equiv.apply_symm_apply (finProdFinEquiv (m := 7) (n := 7)) r).symm
  rw [hr, signature_doubleStrassen]
  have hA : doubleStrassenA.map (Int.cast : ℤ → ℚ) =
      kronDecompA (strassenA.map (Int.cast : ℤ → ℚ)) (strassenA.map (Int.cast : ℤ → ℚ)) := by
    ext ⟨i, j⟩ k
    rw [doubleStrassenA, Matrix.map_apply, kronDecompA_apply (P₁ := 2) (P₂ := 2),
      kronDecompA_apply (P₁ := 2) (P₂ := 2)]
    simp
  have hB : doubleStrassenB.map (Int.cast : ℤ → ℚ) =
      kronDecompB (strassenB.map (Int.cast : ℤ → ℚ)) (strassenB.map (Int.cast : ℤ → ℚ)) := by
    ext ⟨i, j⟩ k
    rw [doubleStrassenB, Matrix.map_apply, kronDecompB_apply (Q₁ := 2) (Q₂ := 2),
      kronDecompB_apply (Q₁ := 2) (Q₂ := 2)]
    simp
  have hC : doubleStrassenC.map (Int.cast : ℤ → ℚ) =
      kronDecompC (strassenC.map (Int.cast : ℤ → ℚ)) (strassenC.map (Int.cast : ℤ → ℚ)) := by
    ext ⟨i, j⟩ k
    rw [doubleStrassenC, Matrix.map_apply, kronDecompC_apply (S₁ := 2) (S₂ := 2),
      kronDecompC_apply (S₁ := 2) (S₂ := 2)]
    simp
  rw [hA, hB, hC, rankSignatureA_kronDecomp, rankSignatureB_kronDecomp, rankSignatureC_kronDecomp]
  have h1 := rankSignature_strassen p.1
  have h2 := rankSignature_strassen p.2
  refine ⟨?_, ?_, ?_⟩
  · rw [h1.1, h2.1]; split_ifs <;> rfl
  · rw [h1.2.1, h2.2.1]; split_ifs <;> rfl
  · rw [h1.2.2, h2.2.2]; split_ifs <;> rfl

end DoubleStrassen

/-! ### Section 5: Cyclically Symmetric Ternary Rank-23 Decomposition of `T_{333}` -/

section Tensor333Cyclic

private def t333CyclicRows : Fin 9 → Array ℤ
  | 0 => #[0, 1, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1]
  | 1 => #[0, 0, 0, 1, 0, 0, 1, -1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 2 => #[0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => #[0, 0, 0, 0, 1, 1, 0, -1, 1, 0, 1, 0, 0, 0, 0, -1, 0, -1, 0, 1, 0, 0, 0]
  | 4 => #[1, 0, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0]
  | 5 => #[0, 0, 0, 0, 0, 0, 0, 1, -1, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0]
  | 6 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1]
  | 7 => #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1]
  | 8 => #[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, -1, -1, 0, 0, 0, 0, 0, 0]

/-- Cyclic column permutation `[1, 2, 10:23, 3:9]` (0-indexed) from eq. (459). -/
def t333CyclicPermFn (r : Fin 23) : Fin 23 :=
  if h1 : r.val < 2 then r
  else if h2 : r.val < 16 then ⟨r.val + 7, by omega⟩
  else ⟨r.val - 14, by omega⟩

/-- Left factor matrix `A` of the Section 5 cyclically symmetric ternary rank-23 decomposition
of `T_{333}` (lines 444–455). -/
def t333CyclicA : Matrix (Fin 3 × Fin 3) (Fin 23) ℤ :=
  Matrix.of fun pq r ↦ (t333CyclicRows (finProdFinEquiv pq)).getD r.val 0

/-- Middle factor matrix `B = A(:, [1, 2, 10:23, 3:9])` (eq. (459)). -/
def t333CyclicB : Matrix (Fin 3 × Fin 3) (Fin 23) ℤ :=
  t333CyclicA.submatrix id t333CyclicPermFn

/-- Output factor matrix `C = B(:, [1, 2, 10:23, 3:9])` (eq. (459)). -/
def t333CyclicC : Matrix (Fin 3 × Fin 3) (Fin 23) ℤ :=
  t333CyclicB.submatrix id t333CyclicPermFn

/-- The Section 5 cyclic ternary matrices form an exact rank-23 integer CP decomposition of
`T_{333}` (lines 444–460). -/
theorem isCPDecomp_t333Cyclic : IsCPDecomp t333CyclicA t333CyclicB t333CyclicC := by
  rw [isCPDecomp_iff]
  intro p p' q q' s s'
  revert p' q q' s s'
  fin_cases p <;> decide

/-- All entries of `t333CyclicA`, `t333CyclicB`, `t333CyclicC` belong to `{-1, 0, 1}`. -/
theorem t333Cyclic_ternary :
    (∀ pq r, t333CyclicA pq r ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ qs r, t333CyclicB qs r ∈ ({-1, 0, 1} : Set ℤ)) ∧
    (∀ sp r, t333CyclicC sp r ∈ ({-1, 0, 1} : Set ℤ)) := by
  have hA : ∀ (p q : Fin 3) (r : Fin 23),
      t333CyclicA (p, q) r = -1 ∨ t333CyclicA (p, q) r = 0 ∨ t333CyclicA (p, q) r = 1 := by
    decide
  refine ⟨fun ⟨p, q⟩ r ↦ by simpa using hA p q r,
    fun ⟨q, s⟩ r ↦ by simpa [t333CyclicB] using hA q s (t333CyclicPermFn r),
    fun ⟨s, p⟩ r ↦ by
      simpa [t333CyclicC, t333CyclicB] using hA s p (t333CyclicPermFn (t333CyclicPermFn r))⟩

/-- Each factor matrix of `t333Cyclic` has exactly `49` nonzero entries (Section 6.1, line 580). -/
theorem t333Cyclic_nnz :
    (Finset.univ.filter fun x : (Fin 3 × Fin 3) × Fin 23 ↦ t333CyclicA x.1 x.2 ≠ 0).card = 49 ∧
    (Finset.univ.filter fun x : (Fin 3 × Fin 3) × Fin 23 ↦ t333CyclicB x.1 x.2 ≠ 0).card = 49 ∧
    (Finset.univ.filter fun x : (Fin 3 × Fin 3) × Fin 23 ↦ t333CyclicC x.1 x.2 ≠ 0).card = 49 := by
  decide

/-- Vector signature (row 4 of matrix `S`, line 469) of `t333Cyclic`. -/
theorem signature_t333Cyclic :
    signature t333CyclicA t333CyclicB t333CyclicC =
      ![1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2] := by
  have h : ∀ r : Fin 23,
      signature t333CyclicA t333CyclicB t333CyclicC r =
        (![1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2] :
          Fin 23 → ℤ) r := by
    intro r
    simp only [signature_apply, Fintype.sum_prod_type, auxF_apply]
    revert r
    decide
  exact funext h

private def t333CyclicRankAVec : Fin 23 → ℕ :=
  ![1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2]

private def t333CyclicPivot1 (r : Fin 23) : Fin 3 × Fin 3 :=
  match r.val with
  | 0 => (1, 1) | 2 => (0, 0) | 3 => (1, 0) | 4 => (0, 1) | 5 => (0, 1)
  | 6 => (1, 0) | 7 => (0, 0) | 9 => (2, 0) | 10 => (0, 1) | 11 => (2, 0)
  | 12 => (0, 0) | 13 => (2, 1) | 14 => (2, 2) | 16 => (0, 2) | 18 => (1, 2)
  | 19 => (0, 1) | 20 => (1, 2) | 21 => (0, 0)
  | _ => (0, 0)

private def t333CyclicMinor2 (r : Fin 23) : (Fin 2 → Fin 3) × (Fin 2 → Fin 3) :=
  match r.val with
  | 1 => (![0, 2], ![0, 2])
  | 8 => (![0, 1], ![0, 1])
  | 15 => (![0, 2], ![1, 2])
  | 17 => (![0, 1], ![1, 2])
  | _ => (![0, 1], ![0, 2])

private def det3Int (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  M 0 0 * (M 1 1 * M 2 2 - M 1 2 * M 2 1) -
  M 0 1 * (M 1 0 * M 2 2 - M 1 2 * M 2 0) +
  M 0 2 * (M 1 0 * M 2 1 - M 1 1 * M 2 0)

private lemma det_eq_det3Int (M : Matrix (Fin 3) (Fin 3) ℤ) : M.det = det3Int M := by
  rw [Matrix.det_fin_three, det3Int]; ring

private def det2Int (M : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0

private lemma det_eq_det2Int (M : Matrix (Fin 2) (Fin 2) ℤ) : M.det = det2Int M := by
  rw [Matrix.det_fin_two, det2Int]

/-- Factor-`A` rank signature of `t333Cyclic` over `ℚ` matches row 1 of `S` (line 466). -/
theorem rankSignatureA_t333Cyclic (r : Fin 23) :
    rankSignatureA (t333CyclicA.map (Int.cast : ℤ → ℚ)) r =
      (![1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2] : Fin 23 → ℕ) r := by
  rw [rankSignatureA_eq]
  have h12 : ∀ r' : Fin 23, t333CyclicRankAVec r' = 1 ∨ t333CyclicRankAVec r' = 2 := by
    decide
  have h1 : ∀ r' : Fin 23, t333CyclicRankAVec r' = 1 →
      let ij := t333CyclicPivot1 r'
      t333CyclicA (ij.2, ij.1) r' ≠ 0 ∧
        ∀ i j : Fin 3,
          t333CyclicA (j, i) r' * t333CyclicA (ij.2, ij.1) r' =
            t333CyclicA (ij.2, i) r' * t333CyclicA (j, ij.1) r' := by
    decide
  have h2 : ∀ r' : Fin 23, t333CyclicRankAVec r' = 2 →
      let fg := t333CyclicMinor2 r'
      det3Int (Matrix.of fun i j ↦ t333CyclicA (j, i) r') = 0 ∧
        det2Int ((Matrix.of fun i j ↦ t333CyclicA (j, i) r').submatrix fg.1 fg.2) ≠ 0 := by
    decide
  have hmap : sliceA (t333CyclicA.map (Int.cast : ℤ → ℚ)) r =
      (Matrix.of fun i j ↦ t333CyclicA (j, i) r).map (Int.castRingHom ℚ) := by
    ext q p; simp [sliceA_apply]
  change (sliceA (t333CyclicA.map (Int.cast : ℤ → ℚ)) r).rank = t333CyclicRankAVec r
  rw [hmap]
  rcases h12 r with hrk | hrk
  · rw [hrk]
    rcases h1 r hrk with ⟨hpiv, hprop⟩
    refine rank_eq_one_of_proportional _ (t333CyclicPivot1 r).1 (t333CyclicPivot1 r).2
      ?_ fun i j ↦ ?_
    · simpa [Matrix.map_apply] using hpiv
    · simpa [Matrix.map_apply] using congrArg (Int.cast : ℤ → ℚ) (hprop i j)
  · rw [hrk]
    rcases h2 r hrk with ⟨hdet0, hminor⟩
    refine rank_eq_two_of_det_zero_and_minor _ ?_ (t333CyclicMinor2 r).1
      (t333CyclicMinor2 r).2 ?_
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_det3Int, hdet0, map_zero]
    · have hsub : ((Matrix.of fun i j ↦ t333CyclicA (j, i) r).map
            (Int.castRingHom ℚ)).submatrix (t333CyclicMinor2 r).1 (t333CyclicMinor2 r).2 =
          ((Matrix.of fun i j ↦ t333CyclicA (j, i) r).submatrix
            (t333CyclicMinor2 r).1 (t333CyclicMinor2 r).2).map (Int.castRingHom ℚ) := by
        ext i j; rfl
      rw [hsub, ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_det2Int]
      simpa using hminor

/-- Factor-`B` and factor-`C` rank signatures of `t333Cyclic` over `ℚ` match rows 2 and 3 of `S`
(lines 467–468). -/
theorem rankSignatureBC_t333Cyclic (r : Fin 23) :
    rankSignatureB (t333CyclicB.map (Int.cast : ℤ → ℚ)) r =
      (![1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2] : Fin 23 → ℕ) r ∧
    rankSignatureC (t333CyclicC.map (Int.cast : ℤ → ℚ)) r =
      (![1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2] : Fin 23 → ℕ) r := by
  have hB : sliceB (t333CyclicB.map (Int.cast : ℤ → ℚ)) r =
      sliceA (t333CyclicA.map (Int.cast : ℤ → ℚ)) (t333CyclicPermFn r) := by
    ext i j; simp [sliceB_apply, sliceA_apply, t333CyclicB]
  have hC : sliceC (t333CyclicC.map (Int.cast : ℤ → ℚ)) r =
      sliceA (t333CyclicA.map (Int.cast : ℤ → ℚ)) (t333CyclicPermFn (t333CyclicPermFn r)) := by
    ext i j; simp [sliceC_apply, sliceA_apply, t333CyclicC, t333CyclicB]
  rw [rankSignatureB_eq, rankSignatureC_eq, hB, hC, ← rankSignatureA_eq, ← rankSignatureA_eq,
    rankSignatureA_t333Cyclic, rankSignatureA_t333Cyclic]
  have hcomp : ∀ r : Fin 23,
      t333CyclicRankAVec (t333CyclicPermFn r) =
        (![1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2] : Fin 23 → ℕ) r ∧
      t333CyclicRankAVec (t333CyclicPermFn (t333CyclicPermFn r)) =
        (![1, 2, 1, 2, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 1, 2] :
          Fin 23 → ℕ) r := by
    decide
  exact hcomp r

/-- Lower basis `L_A` of size `3 × 6` for `t333Cyclic` (Section 5.1, eq. (494)). -/
def t333BaseL : Matrix (Fin 3) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 3 => 1 | 0, 4 => 1 | 0, 5 => 1
    | 1, 1 => 1 | 1, 3 => -1 | 1, 5 => 1
    | 2, 2 => 1 | 2, 4 => -1 | 2, 5 => -1
    | _, _ => 0

/-- Upper basis `U_A` of size `3 × 6` for `t333Cyclic` (Section 5.1, eq. (498)). -/
def t333BaseU : Matrix (Fin 3) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 3 => 1 | 0, 4 => 1
    | 1, 1 => 1 | 1, 3 => 1 | 1, 5 => 1
    | 2, 2 => 1 | 2, 4 => 1 | 2, 5 => 1
    | _, _ => 0

private def t333BaseTerms (r : Fin 23) : List (Fin 6 × Fin 6 × ℤ) :=
  match r.val with
  | 0 => [(1, 1, 1)]
  | 1 => [(0, 0, 1), (2, 2, 1)]
  | 2 => [(0, 0, 1)]
  | 3 => [(1, 0, 1)]
  | 4 => [(0, 1, 1)]
  | 5 => [(0, 1, 1)]
  | 6 => [(1, 3, 1)]
  | 7 => [(5, 3, -1)]
  | 8 => [(1, 0, 1), (5, 1, 1)]
  | 9 => [(2, 4, 1)]
  | 10 => [(4, 1, 1)]
  | 11 => [(2, 4, 1)]
  | 12 => [(3, 4, -1)]
  | 13 => [(2, 5, 1)]
  | 14 => [(2, 2, 1)]
  | 15 => [(0, 1, -1), (2, 2, -1)]
  | 16 => [(4, 2, 1)]
  | 17 => [(0, 1, -1), (3, 2, -1)]
  | 18 => [(1, 2, 1)]
  | 19 => [(5, 1, 1)]
  | 20 => [(1, 2, 1)]
  | 21 => [(0, 4, 1)]
  | _ => [(0, 0, -1), (3, 2, -1)]

/-- Sparse `6 × 6` coefficient matrices expressing each slice `A(:,:,r)` of `t333Cyclic` in the
upper and lower bases `(L_A, U_A)` (Section 5.1, lines 492–502). -/
def t333BaseCoeff (r : Fin 23) : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    ((t333BaseTerms r).filter fun t ↦ t.1 = i ∧ t.2.1 = j).foldl (fun acc t ↦ acc + t.2.2) 0

/-- Every slice of `t333CyclicA` is generated by the upper and lower bases `t333BaseU` and
`t333BaseL` (Section 5.1, eqs. (494)–(502)). -/
theorem hasUpperLowerBasis_t333Cyclic :
    HasUpperLowerBasis (sliceA t333CyclicA) t333BaseL t333BaseU t333BaseCoeff := by
  rw [hasUpperLowerBasis_iff]
  intro r
  ext q p
  simp only [sliceA_apply, Matrix.mul_apply, Matrix.transpose_apply]
  revert q p
  fin_cases r <;> decide

end Tensor333Cyclic

/-! ### Section 5.2: Four-Parameter Cyclically Symmetric Decomposition of `T_{333}` -/

section Tensor333Param

/-- Cyclic column permutation `[1:5, 12:23, 6:11]` (0-indexed) from Section 5.2 (line 541). -/
def t333ParamPermFn (r : Fin 23) : Fin 23 :=
  if h1 : r.val < 5 then r
  else if h2 : r.val < 17 then ⟨r.val + 6, by omega⟩
  else ⟨r.val - 12, by omega⟩

private abbrev LaurentMonom := ℤ × ℤ × ℤ × ℤ × ℤ

private def evalMonom {K : Type*} [Field K] (a b d f : K) (m : LaurentMonom) : K :=
  (m.1 : K) * a ^ m.2.1 * b ^ m.2.2.1 * d ^ m.2.2.2.1 * f ^ m.2.2.2.2

private def mulMonom (m₁ m₂ : LaurentMonom) : LaurentMonom :=
  (m₁.1 * m₂.1, m₁.2.1 + m₂.2.1, m₁.2.2.1 + m₂.2.2.1,
    m₁.2.2.2.1 + m₂.2.2.2.1, m₁.2.2.2.2 + m₂.2.2.2.2)

private lemma evalMonom_mul {K : Type*} [Field K] {a b d f : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (m₁ m₂ : LaurentMonom) :
    evalMonom a b d f (mulMonom m₁ m₂) = evalMonom a b d f m₁ * evalMonom a b d f m₂ := by
  simp only [evalMonom, mulMonom, Int.cast_mul, zpow_add₀ ha, zpow_add₀ hb, zpow_add₀ hd,
    zpow_add₀ hf]
  ring

private def insertMonom (m : LaurentMonom) : List LaurentMonom → List LaurentMonom
  | [] => if m.1 = 0 then [] else [m]
  | h :: t =>
    if m.1 = 0 then h :: t
    else if m.2 = h.2 then
      if m.1 + h.1 = 0 then t else (m.1 + h.1, h.2) :: t
    else h :: insertMonom m t

private def normPoly (l : List LaurentMonom) : List LaurentMonom :=
  l.foldr insertMonom []

private def sumEval {K : Type*} [Field K] (a b d f : K) (l : List LaurentMonom) : K :=
  (l.map (evalMonom a b d f)).sum

private lemma sumEval_insertMonom {K : Type*} [Field K] (a b d f : K)
    (m : LaurentMonom) (l : List LaurentMonom) :
    sumEval a b d f (insertMonom m l) = evalMonom a b d f m + sumEval a b d f l := by
  induction l with
  | nil =>
    unfold insertMonom sumEval
    split_ifs with h0
    · simp [evalMonom, h0]
    · simp
  | cons h t ih =>
    unfold insertMonom
    split_ifs with h0 heq hsum
    · simp [evalMonom, h0]
    · simp only [sumEval, List.map_cons, List.sum_cons]
      have hsame : evalMonom a b d f m + evalMonom a b d f h = 0 := by
        rcases m with ⟨c₁, e₁⟩
        rcases h with ⟨c₂, e₂⟩
        dsimp only at heq hsum
        subst heq
        simp only [evalMonom]
        have hc : (c₁ : K) + (c₂ : K) = 0 := by rw [← Int.cast_add, hsum, Int.cast_zero]
        linear_combination hc * (a ^ e₁.1 * b ^ e₁.2.1 * d ^ e₁.2.2.1 * f ^ e₁.2.2.2)
      linear_combination -hsame
    · simp only [sumEval, List.map_cons, List.sum_cons]
      rcases m with ⟨c₁, e₁⟩
      rcases h with ⟨c₂, e₂⟩
      dsimp only at heq
      subst heq
      simp only [evalMonom, Int.cast_add]
      ring
    · simp only [sumEval, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih]; ring

private lemma sumEval_normPoly {K : Type*} [Field K] (a b d f : K) (l : List LaurentMonom) :
    sumEval a b d f (normPoly l) = sumEval a b d f l := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    simp only [normPoly, List.foldr_cons]
    rw [sumEval_insertMonom]
    exact congrArg (evalMonom a b d f h + ·) ih

private lemma sum_fin_eq_list_sum {K : Type*} [AddCommMonoid K] :
    ∀ {n : ℕ} (g : Fin n → K), (∑ i : Fin n, g i) = (List.ofFn g).sum
  | 0, _ => by simp
  | _ + 1, g => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.sum_cons, sum_fin_eq_list_sum]

private lemma sum_fin_evalMonom {K : Type*} [Field K] {n : ℕ} (a b d f : K)
    (g : Fin n → LaurentMonom) :
    (∑ i : Fin n, evalMonom a b d f (g i)) = sumEval a b d f (normPoly (List.ofFn g)) := by
  rw [sumEval_normPoly, sumEval, List.map_ofFn, sum_fin_eq_list_sum]
  rfl

private def t333ParamTerm (p q : Fin 3) (r : Fin 23) : LaurentMonom :=
  match 3 * p.val + q.val, r.val with
  | 0, 0 => (1, 0, 0, 0, 0) | 0, 11 => (1, 0, 0, 0, 0) | 0, 12 => (1, 0, 0, 0, 0)
  | 1, 8 => (1, 0, 0, 0, 0) | 1, 10 => (1, 0, 1, 0, 0) | 1, 11 => (-1, 0, 0, -1, -1)
  | 1, 12 => (1, 0, 0, 1, 0) | 1, 16 => (1, 0, 0, -1, -1) | 1, 17 => (1, 0, 0, 0, 0)
  | 1, 20 => (1, 0, 1, 0, -1)
  | 2, 2 => (1, 1, 0, 0, 0) | 2, 3 => (-1, 1, 0, 0, 0) | 2, 11 => (-1, 0, 1, 0, 0)
  | 2, 12 => (1, 1, 0, 0, 0) | 2, 14 => (1, 0, 0, 0, 0) | 2, 18 => (1, 0, 0, 0, 0)
  | 2, 22 => (-1, 0, 0, 1, 0)
  | 3, 5 => (1, 0, 0, 0, 0) | 3, 8 => (1, 0, 0, 0, 1) | 3, 9 => (1, 0, 0, 0, 0)
  | 3, 11 => (-1, 0, 0, -1, 0) | 3, 12 => (1, 0, 0, 1, 1) | 3, 14 => (1, 0, -1, -1, 0)
  | 3, 21 => (-1, 0, -1, -1, 0)
  | 4, 1 => (1, 0, 0, 0, 0) | 4, 8 => (1, 0, 0, 1, 1) | 4, 12 => (1, 0, 0, 2, 1)
  | 4, 16 => (1, 0, 0, 0, 0) | 4, 21 => (-1, 0, -1, 0, 0)
  | 5, 7 => (1, 0, 0, 0, 0) | 5, 9 => (-1, 0, 1, 0, 0) | 5, 11 => (1, 0, 1, -1, 0)
  | 5, 14 => (-1, 0, 0, -1, 0) | 5, 22 => (1, 0, 0, 0, 0)
  | 6, 2 => (-1, -1, 0, 0, 0) | 6, 4 => (1, -1, 0, 0, 0) | 6, 6 => (1, 0, 0, 0, 0)
  | 6, 11 => (1, 0, -1, 0, 0) | 6, 12 => (-1, -1, 0, 0, 0) | 6, 15 => (-1, 0, 0, 1, 1)
  | 6, 20 => (-1, 0, 0, 1, 0)
  | 7, 10 => (1, 0, 0, 0, 0) | 7, 11 => (-1, 0, -1, -1, -1) | 7, 15 => (1, 0, 0, 0, 0)
  | 7, 19 => (1, 0, 0, 0, 0) | 7, 20 => (1, 0, 0, 0, -1)
  | 8, 2 => (-1, 0, 0, 0, 0) | 8, 3 => (1, 0, 0, 0, 0) | 8, 4 => (1, 0, 0, 0, 0)
  | 8, 12 => (-1, 0, 0, 0, 0) | 8, 13 => (1, 0, 0, 0, 0)
  | _, _ => (0, 0, 0, 0, 0)

/-- Left factor matrix `A(a, b, d, f)` of the 4-parameter cyclically symmetric rank-23
decomposition of `T_{333}` over any field `K` (Section 5.2, lines 526–537). -/
def t333ParamA {K : Type*} [Field K] (a b d f : K) : Matrix (Fin 3 × Fin 3) (Fin 23) K :=
  Matrix.of fun pq r ↦ evalMonom a b d f (t333ParamTerm pq.1 pq.2 r)

/-- Middle factor matrix `B(a, b, d, f) = A(:, [1:5, 12:23, 6:11])` (Section 5.2, line 541). -/
def t333ParamB {K : Type*} [Field K] (a b d f : K) : Matrix (Fin 3 × Fin 3) (Fin 23) K :=
  (t333ParamA a b d f).submatrix id t333ParamPermFn

/-- Output factor matrix `C(a, b, d, f) = B(:, [1:5, 12:23, 6:11])` (Section 5.2, line 541). -/
def t333ParamC {K : Type*} [Field K] (a b d f : K) : Matrix (Fin 3 × Fin 3) (Fin 23) K :=
  (t333ParamB a b d f).submatrix id t333ParamPermFn

/-- **Parametric `T_{333}` Decomposition** (Section 5.2, line 543): for any nonzero parameters
`a, b, d, f` in any field `K`, `(A(p), B(p), C(p))` is an exact rank-23 CP decomposition of
`T_{333}`. -/
theorem isCPDecomp_t333Param {K : Type*} [Field K] {a b d f : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    IsCPDecomp (t333ParamA a b d f) (t333ParamB a b d f) (t333ParamC a b d f) := by
  rw [isCPDecomp_iff]
  intro p p' q q' s s'
  have hnorm :
      normPoly (List.ofFn fun r : Fin 23 ↦
        mulMonom (mulMonom (t333ParamTerm p q r) (t333ParamTerm q' s (t333ParamPermFn r)))
          (t333ParamTerm s' p' (t333ParamPermFn (t333ParamPermFn r)))) =
      if p = p' ∧ q = q' ∧ s = s' then [(1, 0, 0, 0, 0)] else [] := by
    revert p' q q' s s'
    fin_cases p <;> decide
  have hsum :
      ∑ r : Fin 23,
        t333ParamA a b d f (p, q) r * t333ParamB a b d f (q', s) r *
          t333ParamC a b d f (s', p') r =
      sumEval a b d f (normPoly (List.ofFn fun r : Fin 23 ↦
        mulMonom (mulMonom (t333ParamTerm p q r) (t333ParamTerm q' s (t333ParamPermFn r)))
          (t333ParamTerm s' p' (t333ParamPermFn (t333ParamPermFn r))))) := by
    rw [← sum_fin_evalMonom]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [t333ParamA, t333ParamB, t333ParamC, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      evalMonom_mul ha hb hd hf]
  rw [hsum, hnorm]
  split_ifs <;> simp [sumEval, evalMonom]

private def listTriple (g : Fin 3 → Fin 3 → Fin 3 → LaurentMonom) : List LaurentMonom :=
  (List.ofFn fun s : Fin 3 ↦ List.ofFn fun p : Fin 3 ↦
    List.ofFn fun q : Fin 3 ↦ g p q s).flatten.flatten

private lemma sum_triple_evalMonom {K : Type*} [Field K] (a b d f : K)
    (g : Fin 3 → Fin 3 → Fin 3 → LaurentMonom) :
    (∑ s : Fin 3, ∑ p : Fin 3, ∑ q : Fin 3, evalMonom a b d f (g p q s)) =
      sumEval a b d f (normPoly (listTriple g)) := by
  rw [sumEval_normPoly, sumEval, listTriple]
  simp [Fin.sum_univ_three, List.ofFn_succ, add_assoc]

/-- The vector signature of `t333Param a b d f` is independent of the nonzero parameters
`a, b, d, f` (Section 5.2, line 544). -/
theorem signature_t333Param {K : Type*} [Field K] {a b d f : K}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) :
    signature (t333ParamA a b d f) (t333ParamB a b d f) (t333ParamC a b d f) =
      ![1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1] := by
  funext r
  let expected : Fin 23 → ℤ :=
    ![1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1, 1, 1, 1, 2, 1, 1]
  have hnorm : ∀ r' : Fin 23,
      normPoly (listTriple fun p q s ↦
        mulMonom (mulMonom (t333ParamTerm p q r')
            (t333ParamTerm q s (t333ParamPermFn r')))
          (t333ParamTerm s p (t333ParamPermFn (t333ParamPermFn r')))) =
      [(expected r', 0, 0, 0, 0)] := by
    intro r'
    fin_cases r' <;> decide
  have hsig :
      signature (t333ParamA a b d f) (t333ParamB a b d f) (t333ParamC a b d f) r =
      sumEval a b d f (normPoly (listTriple fun p q s ↦
        mulMonom (mulMonom (t333ParamTerm p q r)
            (t333ParamTerm q s (t333ParamPermFn r)))
          (t333ParamTerm s p (t333ParamPermFn (t333ParamPermFn r))))) := by
    rw [← sum_triple_evalMonom]
    simp only [signature_apply, auxF_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [t333ParamA, t333ParamB, t333ParamC, Matrix.submatrix_apply, Matrix.of_apply, id_eq,
      evalMonom_mul ha hb hd hf]
  rw [hsig, hnorm r]
  simp only [sumEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    evalMonom, zpow_zero, mul_one]
  fin_cases r <;> simp [expected]

private lemma zpow_pm_one {K : Type*} [Field K] {x : K} (hx : x = 1 ∨ x = -1) (e : ℤ) :
    x ^ e = 1 ∨ x ^ e = -1 := by
  rcases hx with rfl | rfl
  · left; simp
  · rcases Int.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, _root_.zpow_mul]
      norm_num
    · right
      rw [zpow_add_one₀ (by norm_num : (-1 : K) ≠ 0), _root_.zpow_mul]
      norm_num

/-- Setting `a, b, d, f ∈ {-1, 1}` produces a ternary decomposition of `T_{333}` with all factor
entries in `{-1, 0, 1}` (Section 5.2, line 545). -/
theorem t333Param_ternary_of_pm_one {K : Type*} [Field K] {a b d f : K}
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hd : d = 1 ∨ d = -1) (hf : f = 1 ∨ f = -1) :
    (∀ pq r, t333ParamA a b d f pq r ∈ ({-1, 0, 1} : Set K)) ∧
    (∀ qs r, t333ParamB a b d f qs r ∈ ({-1, 0, 1} : Set K)) ∧
    (∀ sp r, t333ParamC a b d f sp r ∈ ({-1, 0, 1} : Set K)) := by
  have hcoeff : ∀ (p q : Fin 3) (r : Fin 23),
      (t333ParamTerm p q r).1 = -1 ∨ (t333ParamTerm p q r).1 = 0 ∨
        (t333ParamTerm p q r).1 = 1 := by
    decide
  have hA : ∀ pq r, t333ParamA a b d f pq r ∈ ({-1, 0, 1} : Set K) := by
    intro ⟨p, q⟩ r
    simp only [t333ParamA, Matrix.of_apply, evalMonom, Set.mem_insert_iff, Set.mem_singleton_iff]
    have ha' := zpow_pm_one ha (t333ParamTerm p q r).2.1
    have hb' := zpow_pm_one hb (t333ParamTerm p q r).2.2.1
    have hd' := zpow_pm_one hd (t333ParamTerm p q r).2.2.2.1
    have hf' := zpow_pm_one hf (t333ParamTerm p q r).2.2.2.2
    rcases hcoeff p q r with hc | hc | hc <;> rw [hc] <;>
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2 <;>
      rcases hd' with h3 | h3 <;> rcases hf' with h4 | h4 <;>
      simp [h1, h2, h3, h4]
  exact ⟨hA, fun qs r ↦ hA qs (t333ParamPermFn r),
    fun sp r ↦ hA sp (t333ParamPermFn (t333ParamPermFn r))⟩

private def t333P1AInt (p q : Fin 3) (r : Fin 23) : ℤ :=
  (t333ParamTerm p q r).1

private def t333P2AInt2 (p q : Fin 3) (r : Fin 23) : ℤ :=
  let t := t333ParamTerm p q r
  if t.2.1 = 1 then 4 * t.1 else if t.2.1 = -1 then t.1 else 2 * t.1

private def t333P1SInt (r : Fin 23) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ t333P1AInt j i r

private def t333P2SInt2 (r : Fin 23) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ t333P2AInt2 j i r

private def t333P1HInt (r : Fin 23) : Matrix (Fin 3) (Fin 3) ℤ :=
  t333P1SInt (t333ParamPermFn (t333ParamPermFn r)) * t333P1SInt (t333ParamPermFn r) *
    t333P1SInt r

private def t333P2HInt8 (r : Fin 23) : Matrix (Fin 3) (Fin 3) ℤ :=
  t333P2SInt2 (t333ParamPermFn (t333ParamPermFn r)) * t333P2SInt2 (t333ParamPermFn r) *
    t333P2SInt2 r

private def minor2Int (M : Matrix (Fin 3) (Fin 3) ℤ) : ℤ :=
  M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 +
    M 1 1 * M 2 2 - M 1 2 * M 2 1

private lemma t333P1_H_eq (r : Fin 23) :
    signatureMatH (t333ParamA (1 : ℚ) 1 1 1) (t333ParamB 1 1 1 1) (t333ParamC 1 1 1 1) r =
      (t333P1HInt r).map (Int.cast : ℤ → ℚ) := by
  have hS : ∀ r' : Fin 23,
      sliceA (t333ParamA (1 : ℚ) 1 1 1) r' = (t333P1SInt r').map (Int.cast : ℤ → ℚ) := by
    intro r'; ext i j
    simp [sliceA_apply, t333ParamA, t333P1SInt, t333P1AInt, evalMonom]
  have hB : sliceB (t333ParamB (1 : ℚ) 1 1 1) r =
      sliceA (t333ParamA (1 : ℚ) 1 1 1) (t333ParamPermFn r) := by
    ext i j; simp [sliceB_apply, sliceA_apply, t333ParamB]
  have hC : sliceC (t333ParamC (1 : ℚ) 1 1 1) r =
      sliceA (t333ParamA (1 : ℚ) 1 1 1) (t333ParamPermFn (t333ParamPermFn r)) := by
    ext i j; simp [sliceC_apply, sliceA_apply, t333ParamC, t333ParamB]
  rw [signatureMatH_eq, hC, hB, hS, hS, hS, t333P1HInt]
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul]

private lemma t333P2_H_eq (r : Fin 23) :
    signatureMatH (t333ParamA (2 : ℚ) 1 1 1) (t333ParamB 2 1 1 1) (t333ParamC 2 1 1 1) r =
      (1 / 8 : ℚ) • (t333P2HInt8 r).map (Int.cast : ℤ → ℚ) := by
  have hexp : ∀ (p q : Fin 3) (r' : Fin 23),
      (t333ParamTerm p q r').2.1 = -1 ∨ (t333ParamTerm p q r').2.1 = 0 ∨
        (t333ParamTerm p q r').2.1 = 1 := by
    decide
  have hS : ∀ r' : Fin 23,
      sliceA (t333ParamA (2 : ℚ) 1 1 1) r' =
        (1 / 2 : ℚ) • (t333P2SInt2 r').map (Int.cast : ℤ → ℚ) := by
    intro r'; ext i j
    simp only [sliceA_apply, t333ParamA, Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, t333P2SInt2, t333P2AInt2, evalMonom, _root_.one_zpow]
    rcases hexp j i r' with h | h | h <;> rw [h] <;> simp <;> ring
  have hB : sliceB (t333ParamB (2 : ℚ) 1 1 1) r =
      sliceA (t333ParamA (2 : ℚ) 1 1 1) (t333ParamPermFn r) := by
    ext i j; simp [sliceB_apply, sliceA_apply, t333ParamB]
  have hC : sliceC (t333ParamC (2 : ℚ) 1 1 1) r =
      sliceA (t333ParamA (2 : ℚ) 1 1 1) (t333ParamPermFn (t333ParamPermFn r)) := by
    ext i j; simp [sliceC_apply, sliceA_apply, t333ParamC, t333ParamB]
  rw [signatureMatH_eq, hC, hB, hS, hS, hS, t333P2HInt8]
  ext i j
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.map_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ ↦ by
    rw [← Finset.mul_sum]
    ring

private lemma charpoly_fin_three (M : Matrix (Fin 3) (Fin 3) ℚ) :
    M.charpoly =
      Polynomial.X ^ 3 -
        Polynomial.C (Matrix.trace M) * Polynomial.X ^ 2 +
        Polynomial.C (M 0 0 * M 1 1 - M 0 1 * M 1 0 + M 0 0 * M 2 2 - M 0 2 * M 2 0 +
          M 1 1 * M 2 2 - M 1 2 * M 2 1) * Polynomial.X -
        Polynomial.C M.det := by
  simp only [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_three, Matrix.scalar_apply,
    Matrix.diagonal_apply, Matrix.sub_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.trace, Matrix.diag, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, zero_sub,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    map_add, map_sub, map_mul]
  ring

/-- **Same Signatures Yet Not De Groote-Equivalent** (Section 4 line 337 & Section 5.2 line 544):
the two rational decompositions `t333Param 1 1 1 1` and `t333Param 2 1 1 1` of `T_{333}` have
identical vector signatures and identical generalized signatures (all 23 characteristic
polynomials coincide), yet they are not equivalent even under full De Groote equivalence
(allowing arbitrary `X_A, X_B, X_C ∈ GL(3, ℚ)`, column permutation, and unit column scaling). -/
theorem t333Param_same_signatures_not_fullDeGrooteEquiv :
    signature (t333ParamA (1 : ℚ) 1 1 1) (t333ParamB 1 1 1 1) (t333ParamC 1 1 1 1) =
      signature (t333ParamA (2 : ℚ) 1 1 1) (t333ParamB 2 1 1 1) (t333ParamC 2 1 1 1) ∧
    (∀ r : Fin 23,
      genSignature (t333ParamA (1 : ℚ) 1 1 1) (t333ParamB 1 1 1 1) (t333ParamC 1 1 1 1) r =
        genSignature (t333ParamA (2 : ℚ) 1 1 1) (t333ParamB 2 1 1 1) (t333ParamC 2 1 1 1) r) ∧
    ¬ FullDeGrooteEquiv
      (t333ParamA (1 : ℚ) 1 1 1) (t333ParamB 1 1 1 1) (t333ParamC 1 1 1 1)
      (t333ParamA (2 : ℚ) 1 1 1) (t333ParamB 2 1 1 1) (t333ParamC 2 1 1 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [signature_t333Param one_ne_zero one_ne_zero one_ne_zero one_ne_zero,
      signature_t333Param (by norm_num) one_ne_zero one_ne_zero one_ne_zero]
  · intro r
    rw [genSignature_eq, genSignature_eq]
    have hpoly : ∀ (M₁ M₂ : Matrix (Fin 3) (Fin 3) ℚ),
        Matrix.trace M₁ = Matrix.trace M₂ →
        (M₁ 0 0 * M₁ 1 1 - M₁ 0 1 * M₁ 1 0 + M₁ 0 0 * M₁ 2 2 - M₁ 0 2 * M₁ 2 0 +
          M₁ 1 1 * M₁ 2 2 - M₁ 1 2 * M₁ 2 1) =
        (M₂ 0 0 * M₂ 1 1 - M₂ 0 1 * M₂ 1 0 + M₂ 0 0 * M₂ 2 2 - M₂ 0 2 * M₂ 2 0 +
          M₂ 1 1 * M₂ 2 2 - M₂ 1 2 * M₂ 2 1) →
        M₁.det = M₂.det → M₁.charpoly = M₂.charpoly := by
      intro M₁ M₂ htr hmin hdet
      rw [charpoly_fin_three, charpoly_fin_three, htr, hmin, hdet]
    have hint : ∀ r' : Fin 23,
        8 * Matrix.trace (t333P1HInt r') = Matrix.trace (t333P2HInt8 r') ∧
        64 * minor2Int (t333P1HInt r') = minor2Int (t333P2HInt8 r') ∧
        512 * det3Int (t333P1HInt r') = det3Int (t333P2HInt8 r') := by
      intro r'
      fin_cases r' <;> decide
    rcases hint r with ⟨htrZ, hminZ, hdetZ⟩
    rw [t333P1_H_eq, t333P2_H_eq]
    refine hpoly _ _ ?_ ?_ ?_
    · have htrQ : (8 : ℚ) * ((Matrix.trace (t333P1HInt r) : ℤ) : ℚ) =
          ((Matrix.trace (t333P2HInt8 r) : ℤ) : ℚ) := by exact_mod_cast htrZ
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, Fin.sum_univ_three, Int.cast_add] at htrQ ⊢
      linarith
    · have hminQ : (64 : ℚ) * ((minor2Int (t333P1HInt r) : ℤ) : ℚ) =
          ((minor2Int (t333P2HInt8 r) : ℤ) : ℚ) := by exact_mod_cast hminZ
      simp only [minor2Int, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        Int.cast_add, Int.cast_sub, Int.cast_mul] at hminQ ⊢
      linarith
    · have hdetQ : (512 : ℚ) * ((det3Int (t333P1HInt r) : ℤ) : ℚ) =
          ((det3Int (t333P2HInt8 r) : ℤ) : ℚ) := by exact_mod_cast hdetZ
      rw [Matrix.det_smul, Fintype.card_fin]
      have h1 : ((t333P1HInt r).map (Int.cast : ℤ → ℚ)).det =
          ((det3Int (t333P1HInt r) : ℤ) : ℚ) := by
        change ((t333P1HInt r).map (Int.castRingHom ℚ)).det = _
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_det3Int]
        rfl
      have h2 : ((t333P2HInt8 r).map (Int.cast : ℤ → ℚ)).det =
          ((det3Int (t333P2HInt8 r) : ℤ) : ℚ) := by
        change ((t333P2HInt8 r).map (Int.castRingHom ℚ)).det = _
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_eq_det3Int]
        rfl
      rw [h1, h2]
      linarith
  · intro heq
    obtain ⟨r₁, r₂, htr⟩ := exists_trace_H_mul_H_of_fullDeGrooteEquiv heq 3 15
    rw [t333P1_H_eq, t333P1_H_eq, t333P2_H_eq, t333P2_H_eq] at htr
    have hvalZ : Matrix.trace (t333P2HInt8 3 * t333P2HInt8 15) = 192 := by decide
    have hboundZ : ∀ s : Fin 23, Matrix.trace (t333P1HInt r₁ * t333P1HInt s) ≤ 2 := by
      fin_cases r₁ <;> decide
    have hLHS :
        Matrix.trace
          (((t333P1HInt r₁).map (Int.cast : ℤ → ℚ)) *
            ((t333P1HInt r₂).map (Int.cast : ℤ → ℚ))) =
        ((Matrix.trace (t333P1HInt r₁ * t333P1HInt r₂) : ℤ) : ℚ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.map_apply,
        Int.cast_sum, Int.cast_mul]
    have hRHS :
        Matrix.trace
          (((1 / 8 : ℚ) • (t333P2HInt8 3).map (Int.cast : ℤ → ℚ)) *
            ((1 / 8 : ℚ) • (t333P2HInt8 15).map (Int.cast : ℤ → ℚ))) =
        (1 / 64 : ℚ) * ((Matrix.trace (t333P2HInt8 3 * t333P2HInt8 15) : ℤ) : ℚ) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace, Matrix.diag_apply,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul,
        Int.cast_sum, Int.cast_mul]
      norm_num [Finset.mul_sum]
    rw [hLHS, hRHS, hvalZ] at htr
    have hle : ((Matrix.trace (t333P1HInt r₁ * t333P1HInt r₂) : ℤ) : ℚ) ≤ 2 := by
      exact_mod_cast hboundZ r₂
    linarith

end Tensor333Param

end Papers.arxiv_2104_05323
