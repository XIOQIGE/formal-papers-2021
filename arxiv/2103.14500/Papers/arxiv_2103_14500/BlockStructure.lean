module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanne ter Horst and Alma Naudé, "Hill representations for *-linear matrix maps", arXiv:2103.14500
(v1), https://arxiv.org/abs/2103.14500. Original paper copyright (c) 2021 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Int.ModEq
public import Papers.arxiv_2103_14500.HillRepresentation

/-!
# Block Structures of Matricizations and the Block-Selected Hill Matrix

This module formalizes Section 6 of ter Horst and Naudé, *Hill representations for `*`-linear
matrix maps* (`arXiv:2103.14500v1`, lines 1161–1293), under standard Lean axioms.

For a `*`-linear matrix map `cL : Matrix q q R →ₗ[R] Matrix n n R`, decomposing its matricization
`L = matricization cL : Matrix (n × n) (q × q) R` into `(i, j)`-blocks
`L_{ij} = kroneckerBlock (matricization cL) i j : Matrix n q R` with `(k, l)`-entries
`\ell^{ij}_{kl}` yields the conjugate-reciprocity identity `\ell^{ij}_{kl} = star (\ell^{kl}_{ij})`.
Consequently, structural patterns of `L` at the block-matrix level reoccur entrywise inside every
block, and selecting a basis `L_1, \dots, L_m` of `matricizationBlockSpan cL` directly among the
blocks `L_{i_k j_k}` expresses the Hill matrix `\mathbb{H}` directly through entries of `L`.

## Main declarations

* `Papers.arxiv_2103_14500.IsStarLinearMatrixMap.kroneckerBlock_matricization_apply`:
  conjugate-reciprocity entry relation `\ell^{ij}_{kl} = star (\ell^{kl}_{ij})`.
* `Papers.arxiv_2103_14500.kroneckerBlock_matricization_eq_zero_iff`,
  `Papers.arxiv_2103_14500.forall_mem_kroneckerBlock_matricization_eq_zero_iff`:
  vanishing of `(i, j)`-blocks and block subsets `C ⊆ n × q`, together with diagonal,
  lower-triangular, upper-triangular, `d`-band, and hollow block-to-entry equivalences.
* `Papers.arxiv_2103_14500.kroneckerBlock_matricization_eq_iff`,
  `Papers.arxiv_2103_14500.forall_rel_kroneckerBlock_matricization_eq_iff`:
  equality of blocks `L_{ij} = L_{kl}` characterized entrywise across all blocks, together with
  Toeplitz, Hankel, circulant, centrosymmetric, symmetric, and Hermitian equivalences.
* `Papers.arxiv_2103_14500.matricizationDualEntryMatrix`,
  `Papers.arxiv_2103_14500.trace_kroneckerBlock_matricization_mul_conjTranspose_eq`,
  `Papers.arxiv_2103_14500.trace_kroneckerBlock_matricization_mul_conjTranspose_eq_zero_iff`,
  `Papers.arxiv_2103_14500.frobenius_inner_kroneckerBlock_matricization_eq_zero_iff`:
  dual-entry matrix `[\ell^{rs}_{ij}]_{r,s}` and trace / Frobenius orthogonality equivalences.
* `Papers.arxiv_2103_14500.exists_block_basis_matricizationBlockSpan`,
  `Papers.arxiv_2103_14500.isBlockCoeffFamily_single_of_blockSelection`,
  `Papers.arxiv_2103_14500.hillMatrix_blockSelection`,
  `Papers.arxiv_2103_14500.hillMatrix_blockSelection_apply`:
  existence of a basis of `matricizationBlockSpan cL` selected from the blocks `L_{ij}` and entry
  formula `\mathbb{H}_{kl} = \ell^{i_k j_k}_{i_l j_l}` for the resulting Hill matrix.
* `Papers.arxiv_2103_14500.exists_hillMatrix_apply_eq_of_matricization_ne_zero`,
  `Papers.arxiv_2103_14500.matricization_apply_eq_hillMatrix_of_repeated`,
  `Papers.arxiv_2103_14500.exists_hillMatrix_apply_eq_of_zero_or_repeated`,
  `Papers.arxiv_2103_14500.diagonalBlockExampleMap`,
  `Papers.arxiv_2103_14500.repeatedBlockExampleMap`:
  entry-retention theorems when non-selected blocks are zero or repeated, instantiated on concrete
  rank-2 `*`-linear maps over `ℂ`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2103.14500v1`), Section 6
(`\label{S:Example}`, lines 1161–1293):
* `\label{Ldec}`, `\label{Lherm}` (lines 1164–1173):
  `IsStarLinearMatrixMap.kroneckerBlock_matricization_apply`.
* `\label{zero structure}` (Lemma 6.1 and items (i)–(iv), lines 1178–1200):
  `kroneckerBlock_matricization_eq_zero_iff`, `forall_mem_kroneckerBlock_matricization_eq_zero_iff`,
  `kroneckerBlock_matricization_diagonal_iff`, `kroneckerBlock_matricization_diagonal_fin_iff`,
  `kroneckerBlock_matricization_lowerTriangular_iff`,
  `kroneckerBlock_matricization_lowerTriangular_fin_iff`,
  `kroneckerBlock_matricization_upperTriangular_iff`,
  `kroneckerBlock_matricization_upperTriangular_fin_iff`,
  `kroneckerBlock_matricization_innerBand_iff`, `kroneckerBlock_matricization_band_iff`,
  `kroneckerBlock_matricization_hollow_iff`, `kroneckerBlock_matricization_hollow_fin_iff`.
* `\label{repeated blocks structure}` (Lemma 6.2 and items (i)–(vi), lines 1203–1234):
  `kroneckerBlock_matricization_eq_iff`, `forall_rel_kroneckerBlock_matricization_eq_iff`,
  `kroneckerBlock_matricization_toeplitz_iff`, `kroneckerBlock_matricization_hankel_iff`,
  `kroneckerBlock_matricization_circulant_iff`, `kroneckerBlock_matricization_centrosymmetric_iff`,
  `kroneckerBlock_matricization_symm_iff`, `isSymm_matricization_of_kroneckerBlock_symm`,
  `kroneckerBlock_matricization_hermitian_iff`.
* `\label{L:Ortho Structure}` (Lemma 6.3, lines 1236–1249):
  `matricizationDualEntryMatrix`, `IsStarLinearMatrixMap.matricizationDualEntryMatrix_eq_map_star`,
  `trace_kroneckerBlock_matricization_mul_conjTranspose_eq`,
  `trace_kroneckerBlock_matricization_mul_conjTranspose_eq_swap`,
  `trace_kroneckerBlock_matricization_mul_conjTranspose_eq_zero_iff`,
  `frobenius_inner_kroneckerBlock_matricization_eq`,
  `frobenius_inner_kroneckerBlock_matricization_eq_zero_iff`.
* `\label{SubS:HillMat}`, `\label{LkLijChoice}`, `\label{L:HillMatSC}` (Lemma 6.4, lines 1252–1283):
  `exists_block_basis_matricizationBlockSpan`, `isBlockCoeffFamily_single_of_blockSelection`,
  `hillMatrix_blockSelection`, `hillMatrix_blockSelection_apply`.
* Examples 6.5 and 6.6 (lines 1286–1293):
  `span_blockSelection_eq_of_eq_zero_outside_range`,
  `hillMatrix_blockSelection_apply_of_eq_zero_outside_range`,
  `kroneckerBlock_blockSelection_apply_eq_zero_of_notMem_range`,
  `exists_hillMatrix_apply_eq_of_matricization_ne_zero`, `span_blockSelection_eq_of_repeated`,
  `kroneckerBlock_blockSelection_apply_eq_of_repeated`,
  `kroneckerBlock_blockSelection_apply_eq_hillMatrix_of_repeated`,
  `matricization_apply_eq_hillMatrix_of_repeated`, `span_blockSelection_eq_of_zero_or_repeated`,
  `exists_hillMatrix_apply_eq_of_zero_or_repeated`, `diagonalBlockExampleMap`,
  `repeatedBlockExampleMap`, `hillMatrix_diagonalBlockExampleMap`,
  `hillMatrix_repeatedBlockExampleMap`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_14500

open Matrix
open scoped Kronecker

/-! ### 1. Zero-block structures of matricizations -/

section ZeroBlockStructures

/-- Entrywise conjugate-reciprocity `\ell^{ij}_{kl} = star (\ell^{kl}_{ij})` between the blocks of
`matricization cL` for any `*`-linear matrix map `cL`. -/
theorem IsStarLinearMatrixMap.kroneckerBlock_matricization_apply {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    (i k : n) (j l : q) :
    kroneckerBlock (matricization cL) i j k l =
      star (kroneckerBlock (matricization cL) k l i j) :=
  (isStarLinearMatrixMap_iff_kroneckerBlock_matricization cL).mp hstar i k j l

/-- For a `*`-linear matrix map `cL`, the `(i, j)`-block `kroneckerBlock (matricization cL) i j` is
zero if and only if the `(i, j)`-entry of every `(k, l)`-block of `matricization cL` is zero. -/
theorem kroneckerBlock_matricization_eq_zero_iff {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) (i : n) (j : q) :
    kroneckerBlock (matricization cL) i j = 0 ↔
      ∀ (k : n) (l : q), kroneckerBlock (matricization cL) k l i j = 0 := by
  constructor
  · intro hij k l
    have hkl := congr_fun₂ hij k l
    rw [Matrix.zero_apply, hstar.kroneckerBlock_matricization_apply i k j l, star_eq_zero] at hkl
    exact hkl
  · intro h
    ext k l
    rw [hstar.kroneckerBlock_matricization_apply i k j l, h k l, star_zero, Matrix.zero_apply]

/-- Subset form of the zero-block criterion: for any `C : Set (n × q)` and `*`-linear `cL`, all
blocks `L_{ij}` with `(i, j) ∈ C` vanish if and only if every block `L_{kl}` has zero entries at
all index pairs in `C`. -/
theorem forall_mem_kroneckerBlock_matricization_eq_zero_iff {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) (C : Set (n × q)) :
    (∀ p ∈ C, kroneckerBlock (matricization cL) p.1 p.2 = 0) ↔
      ∀ (k : n) (l : q), ∀ p ∈ C, kroneckerBlock (matricization cL) k l p.1 p.2 = 0 := by
  simp_rw [kroneckerBlock_matricization_eq_zero_iff hstar]
  exact ⟨fun h k l p hp ↦ h p hp k l, fun h p hp k l ↦ h k l p hp⟩

private lemma forall_pred_kroneckerBlock_matricization_eq_zero_iff {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) (P : n → q → Prop) :
    (∀ (i : n) (j : q), P i j → kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ (i k : n) (j l : q), P k l → kroneckerBlock (matricization cL) i j k l = 0 := by
  have hC := forall_mem_kroneckerBlock_matricization_eq_zero_iff hstar {p : n × q | P p.1 p.2}
  exact ⟨fun h i k j l hkl ↦ hC.mp (fun p hp ↦ h p.1 p.2 hp) i j (k, l) hkl,
    fun h i j hij ↦ hC.mpr (fun a b p hp ↦ h a p.1 b p.2 hp) (i, j) hij⟩

/-- Diagonal zero-block equivalence (`n = q`): all off-diagonal blocks `L_{ij}` (`i ≠ j`) vanish if
and only if every block `L_{ij}` is diagonal (`\ell^{ij}_{kl} = 0` for `k ≠ l`). -/
theorem kroneckerBlock_matricization_diagonal_iff {R n : Type*}
    [CommSemiring R] [StarRing R] [Finite n] [DecidableEq n]
    {cL : Matrix n n R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j : n, i ≠ j → kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ i j k l : n, k ≠ l → kroneckerBlock (matricization cL) i j k l = 0 := by
  rw [forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar]
  exact ⟨fun h i j k l hkl ↦ h i k j l hkl, fun h i k j l hkl ↦ h i j k l hkl⟩

/-- Rectangular `Fin n₀ × Fin q₀` diagonal zero-block equivalence: blocks `L_{ij}` with
`(i : ℕ) ≠ (j : ℕ)` vanish if and only if every block `L_{ij}` vanishes off the main diagonal. -/
theorem kroneckerBlock_matricization_diagonal_fin_iff {R : Type*} {n₀ q₀ : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin q₀) (Fin q₀) R →ₗ[R] Matrix (Fin n₀) (Fin n₀) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ (i : Fin n₀) (j : Fin q₀), (i : ℕ) ≠ (j : ℕ) →
      kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ (i k : Fin n₀) (j l : Fin q₀), (k : ℕ) ≠ (l : ℕ) →
        kroneckerBlock (matricization cL) i j k l = 0 :=
  forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar fun i j ↦ (i : ℕ) ≠ (j : ℕ)

/-- Lower-triangular zero-block equivalence (`n = q`): `L_{ij} = 0` whenever `i < j` if and only if
`\ell^{ij}_{kl} = 0` whenever `k < l` for all `i, j`. -/
theorem kroneckerBlock_matricization_lowerTriangular_iff {R n : Type*}
    [CommSemiring R] [StarRing R] [Finite n] [DecidableEq n] [LT n]
    {cL : Matrix n n R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j : n, i < j → kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ i j k l : n, k < l → kroneckerBlock (matricization cL) i j k l = 0 := by
  rw [forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar]
  exact ⟨fun h i j k l hkl ↦ h i k j l hkl, fun h i k j l hkl ↦ h i j k l hkl⟩

/-- Rectangular `Fin n₀ × Fin q₀` lower-triangular zero-block equivalence. -/
theorem kroneckerBlock_matricization_lowerTriangular_fin_iff {R : Type*} {n₀ q₀ : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin q₀) (Fin q₀) R →ₗ[R] Matrix (Fin n₀) (Fin n₀) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ (i : Fin n₀) (j : Fin q₀), (i : ℕ) < (j : ℕ) →
      kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ (i k : Fin n₀) (j l : Fin q₀), (k : ℕ) < (l : ℕ) →
        kroneckerBlock (matricization cL) i j k l = 0 :=
  forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar fun i j ↦ (i : ℕ) < (j : ℕ)

/-- Upper-triangular zero-block equivalence (`n = q`): `L_{ij} = 0` whenever `j < i` if and only if
`\ell^{ij}_{kl} = 0` whenever `l < k` for all `i, j`. -/
theorem kroneckerBlock_matricization_upperTriangular_iff {R n : Type*}
    [CommSemiring R] [StarRing R] [Finite n] [DecidableEq n] [LT n]
    {cL : Matrix n n R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j : n, j < i → kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ i j k l : n, l < k → kroneckerBlock (matricization cL) i j k l = 0 := by
  rw [forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar]
  exact ⟨fun h i j k l hkl ↦ h i k j l hkl, fun h i k j l hkl ↦ h i j k l hkl⟩

/-- Rectangular `Fin n₀ × Fin q₀` upper-triangular zero-block equivalence. -/
theorem kroneckerBlock_matricization_upperTriangular_fin_iff {R : Type*} {n₀ q₀ : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin q₀) (Fin q₀) R →ₗ[R] Matrix (Fin n₀) (Fin n₀) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ (i : Fin n₀) (j : Fin q₀), (j : ℕ) < (i : ℕ) →
      kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ (i k : Fin n₀) (j l : Fin q₀), (l : ℕ) < (k : ℕ) →
        kroneckerBlock (matricization cL) i j k l = 0 :=
  forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar fun i j ↦ (j : ℕ) < (i : ℕ)

/-- Inner `d`-band zero-block equivalence (`|(i : ℤ) - (j : ℤ)| < d`) on `Fin n₀ × Fin q₀`. -/
theorem kroneckerBlock_matricization_innerBand_iff {R : Type*} {n₀ q₀ : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin q₀) (Fin q₀) R →ₗ[R] Matrix (Fin n₀) (Fin n₀) R}
    (hstar : IsStarLinearMatrixMap cL) (d : ℤ) :
    (∀ (i : Fin n₀) (j : Fin q₀), |(i : ℤ) - (j : ℤ)| < d →
      kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ (i k : Fin n₀) (j l : Fin q₀), |(k : ℤ) - (l : ℤ)| < d →
        kroneckerBlock (matricization cL) i j k l = 0 :=
  forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar fun i j ↦ |(i : ℤ) - (j : ℤ)| < d

/-- Outer `d`-band zero-block equivalence (`d < |(i : ℤ) - (j : ℤ)|`) on `Fin n₀ × Fin q₀`. -/
theorem kroneckerBlock_matricization_band_iff {R : Type*} {n₀ q₀ : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin q₀) (Fin q₀) R →ₗ[R] Matrix (Fin n₀) (Fin n₀) R}
    (hstar : IsStarLinearMatrixMap cL) (d : ℤ) :
    (∀ (i : Fin n₀) (j : Fin q₀), d < |(i : ℤ) - (j : ℤ)| →
      kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ (i k : Fin n₀) (j l : Fin q₀), d < |(k : ℤ) - (l : ℤ)| →
        kroneckerBlock (matricization cL) i j k l = 0 :=
  forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar fun i j ↦ d < |(i : ℤ) - (j : ℤ)|

/-- Hollow zero-block equivalence (`n = q`): all diagonal blocks `L_{ii}` vanish if and only if
every block `L_{ij}` has zero diagonal entries (`\ell^{ij}_{kk} = 0` for all `k`). -/
theorem kroneckerBlock_matricization_hollow_iff {R n : Type*}
    [CommSemiring R] [StarRing R] [Finite n] [DecidableEq n]
    {cL : Matrix n n R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) :
    (∀ i : n, kroneckerBlock (matricization cL) i i = 0) ↔
      ∀ i j k : n, kroneckerBlock (matricization cL) i j k k = 0 := by
  simp_rw [kroneckerBlock_matricization_eq_zero_iff hstar]
  exact ⟨fun h i j k ↦ h k i j, fun h k i j ↦ h i j k⟩

/-- Rectangular `Fin n₀ × Fin q₀` hollow zero-block equivalence. -/
theorem kroneckerBlock_matricization_hollow_fin_iff {R : Type*} {n₀ q₀ : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin q₀) (Fin q₀) R →ₗ[R] Matrix (Fin n₀) (Fin n₀) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ (i : Fin n₀) (j : Fin q₀), (i : ℕ) = (j : ℕ) →
      kroneckerBlock (matricization cL) i j = 0) ↔
      ∀ (i k : Fin n₀) (j l : Fin q₀), (k : ℕ) = (l : ℕ) →
        kroneckerBlock (matricization cL) i j k l = 0 :=
  forall_pred_kroneckerBlock_matricization_eq_zero_iff hstar fun i j ↦ (i : ℕ) = (j : ℕ)

end ZeroBlockStructures

/-! ### 2. Repeated-block structures of matricizations -/

section RepeatedBlockStructures

/-- For a `*`-linear matrix map `cL`, two blocks `L_{ij}` and `L_{kl}` of `matricization cL` are
equal if and only if every block `L_{rs}` has equal `(i, j)`- and `(k, l)`-entries. -/
theorem kroneckerBlock_matricization_eq_iff {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    (i k : n) (j l : q) :
    kroneckerBlock (matricization cL) i j = kroneckerBlock (matricization cL) k l ↔
      ∀ (r : n) (s : q),
        kroneckerBlock (matricization cL) r s i j =
          kroneckerBlock (matricization cL) r s k l := by
  constructor
  · intro h r s
    apply star_injective
    rw [← hstar.kroneckerBlock_matricization_apply i r j s,
      ← hstar.kroneckerBlock_matricization_apply k r l s, h]
  · intro h
    ext r s
    rw [hstar.kroneckerBlock_matricization_apply i r j s,
      hstar.kroneckerBlock_matricization_apply k r l s, h r s]

/-- Relational repeated-block criterion: for any relation `Rel : (n × q) → (n × q) → Prop` and
`*`-linear `cL`, `L_{p₁} = L_{p₂}` whenever `Rel p₁ p₂` if and only if every block `L_{rs}` has
equal `p₁`- and `p₂`-entries whenever `Rel p₁ p₂`. -/
theorem forall_rel_kroneckerBlock_matricization_eq_iff {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    (Rel : (n × q) → (n × q) → Prop) :
    (∀ p₁ p₂ : n × q, Rel p₁ p₂ →
      kroneckerBlock (matricization cL) p₁.1 p₁.2 =
        kroneckerBlock (matricization cL) p₂.1 p₂.2) ↔
      ∀ (r : n) (s : q) (p₁ p₂ : n × q), Rel p₁ p₂ →
        kroneckerBlock (matricization cL) r s p₁.1 p₁.2 =
          kroneckerBlock (matricization cL) r s p₂.1 p₂.2 := by
  simp_rw [kroneckerBlock_matricization_eq_iff hstar]
  exact ⟨fun h r s p₁ p₂ hp ↦ h p₁ p₂ hp r s, fun h p₁ p₂ hp r s ↦ h r s p₁ p₂ hp⟩

/-- Toeplitz repeated-block equivalence on `Fin m`: `L_{ij} = L_{kl}` whenever `i - j = k - l` if
and only if `\ell^{rs}_{kl} = \ell^{rs}_{ij}` whenever `i - j = k - l` for all `r, s`. -/
theorem kroneckerBlock_matricization_toeplitz_iff {R : Type*} {m : ℕ} [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin m) (Fin m) R →ₗ[R] Matrix (Fin m) (Fin m) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j k l : Fin m, (i : ℤ) - (j : ℤ) = (k : ℤ) - (l : ℤ) →
      kroneckerBlock (matricization cL) i j = kroneckerBlock (matricization cL) k l) ↔
      ∀ r s i j k l : Fin m, (i : ℤ) - (j : ℤ) = (k : ℤ) - (l : ℤ) →
        kroneckerBlock (matricization cL) r s k l =
          kroneckerBlock (matricization cL) r s i j := by
  simp_rw [kroneckerBlock_matricization_eq_iff hstar]
  exact ⟨fun h r s i j k l hij ↦ (h i j k l hij r s).symm,
    fun h i j k l hij r s ↦ (h r s i j k l hij).symm⟩

/-- Hankel repeated-block equivalence on `Fin m`: `L_{ij} = L_{kl}` whenever `i + j = k + l` if and
only if `\ell^{rs}_{kl} = \ell^{rs}_{ij}` whenever `i + j = k + l` for all `r, s`. -/
theorem kroneckerBlock_matricization_hankel_iff {R : Type*} {m : ℕ} [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin m) (Fin m) R →ₗ[R] Matrix (Fin m) (Fin m) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j k l : Fin m, (i : ℕ) + (j : ℕ) = (k : ℕ) + (l : ℕ) →
      kroneckerBlock (matricization cL) i j = kroneckerBlock (matricization cL) k l) ↔
      ∀ r s i j k l : Fin m, (i : ℕ) + (j : ℕ) = (k : ℕ) + (l : ℕ) →
        kroneckerBlock (matricization cL) r s k l =
          kroneckerBlock (matricization cL) r s i j := by
  simp_rw [kroneckerBlock_matricization_eq_iff hstar]
  exact ⟨fun h r s i j k l hij ↦ (h i j k l hij r s).symm,
    fun h i j k l hij r s ↦ (h r s i j k l hij).symm⟩

/-- Circulant-pattern repeated-block equivalence on `Fin m`: `L_{ij} = L_{kl}` whenever
`i - j ≡ k - l [ZMOD m]` if and only if `\ell^{rs}_{kl} = \ell^{rs}_{ij}` whenever
`i - j ≡ k - l [ZMOD m]` for all `r, s`. -/
theorem kroneckerBlock_matricization_circulant_iff {R : Type*} {m : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin m) (Fin m) R →ₗ[R] Matrix (Fin m) (Fin m) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j k l : Fin m, (i : ℤ) - (j : ℤ) ≡ (k : ℤ) - (l : ℤ) [ZMOD (m : ℤ)] →
      kroneckerBlock (matricization cL) i j = kroneckerBlock (matricization cL) k l) ↔
      ∀ r s i j k l : Fin m, (i : ℤ) - (j : ℤ) ≡ (k : ℤ) - (l : ℤ) [ZMOD (m : ℤ)] →
        kroneckerBlock (matricization cL) r s k l =
          kroneckerBlock (matricization cL) r s i j := by
  simp_rw [kroneckerBlock_matricization_eq_iff hstar]
  exact ⟨fun h r s i j k l hij ↦ (h i j k l hij r s).symm,
    fun h i j k l hij r s ↦ (h r s i j k l hij).symm⟩

/-- Centrosymmetric repeated-block equivalence on `Fin m` (with `Fin.rev` representing order
reversal `m - i + 1` in 1-based indexing): `L_{ij} = L_{i.rev, j.rev}` for all `i, j` if and only
if `\ell^{ij}_{kl} = \ell^{ij}_{k.rev, l.rev}` for all `i, j, k, l`. -/
theorem kroneckerBlock_matricization_centrosymmetric_iff {R : Type*} {m : ℕ}
    [CommSemiring R] [StarRing R]
    {cL : Matrix (Fin m) (Fin m) R →ₗ[R] Matrix (Fin m) (Fin m) R}
    (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j : Fin m,
      kroneckerBlock (matricization cL) i j =
        kroneckerBlock (matricization cL) i.rev j.rev) ↔
      ∀ i j k l : Fin m,
        kroneckerBlock (matricization cL) i j k l =
          kroneckerBlock (matricization cL) i j k.rev l.rev := by
  simp_rw [kroneckerBlock_matricization_eq_iff hstar]
  exact ⟨fun h i j k l ↦ h k l i j, fun h k l i j ↦ h i j k l⟩

/-- Symmetric-block equivalence: for a `*`-linear `cL : Matrix n n R →ₗ[R] Matrix n n R`,
`L_{ij} = L_{ji}` for all `i, j` if and only if every block `L_{ij}` is symmetric. -/
theorem kroneckerBlock_matricization_symm_iff {R n : Type*}
    [CommSemiring R] [StarRing R] [Finite n] [DecidableEq n]
    {cL : Matrix n n R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j : n, kroneckerBlock (matricization cL) i j = kroneckerBlock (matricization cL) j i) ↔
      ∀ i j : n, (kroneckerBlock (matricization cL) i j).IsSymm := by
  simp_rw [kroneckerBlock_matricization_eq_iff hstar, Matrix.IsSymm]
  exact ⟨fun h i j ↦ Matrix.ext fun k l ↦ h l k i j,
    fun h i j r s ↦ congr_fun₂ (h r s) j i⟩

/-- When `cL` is `*`-linear and `L_{ij} = L_{ji}` for all `i, j`, the full matricization
`matricization cL` is symmetric. -/
theorem isSymm_matricization_of_kroneckerBlock_symm {R n : Type*}
    [CommSemiring R] [StarRing R] [Finite n] [DecidableEq n]
    {cL : Matrix n n R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    (hsym : ∀ i j : n,
      kroneckerBlock (matricization cL) i j = kroneckerBlock (matricization cL) j i) :
    (matricization cL).IsSymm := by
  have hblk := (kroneckerBlock_matricization_symm_iff hstar).mp hsym
  rw [Matrix.IsSymm, ← kroneckerBlock_inj]
  intro i j
  rw [← transpose_kroneckerBlock, hsym j i, (hblk i j).eq]

/-- Hermitian-block equivalence: for a `*`-linear `cL : Matrix n n R →ₗ[R] Matrix n n R`,
`L_{ij} = (L_{ji}).map star` for all `i, j` if and only if every block `L_{ij}` is Hermitian. -/
theorem kroneckerBlock_matricization_hermitian_iff {R n : Type*}
    [CommSemiring R] [StarRing R] [Finite n] [DecidableEq n]
    {cL : Matrix n n R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) :
    (∀ i j : n,
      kroneckerBlock (matricization cL) i j =
        (kroneckerBlock (matricization cL) j i).map star) ↔
      ∀ i j : n, (kroneckerBlock (matricization cL) i j).IsHermitian := by
  have key : ∀ i j k l : n,
      ((kroneckerBlock (matricization cL) j i).map star) k l =
        kroneckerBlock (matricization cL) k l j i := fun i j k l ↦ by
    rw [map_apply, hstar.kroneckerBlock_matricization_apply j k i l, star_star]
  constructor
  · intro h k l
    ext i j
    rw [conjTranspose_apply, ← hstar.kroneckerBlock_matricization_apply j k i l,
      congr_fun₂ (h j i) k l, key j i k l]
  · intro h i j
    ext k l
    rw [key i j k l, hstar.kroneckerBlock_matricization_apply i k j l,
      ← conjTranspose_apply, (h k l).eq]

end RepeatedBlockStructures

/-! ### 3. Dual-entry matrices and trace / Frobenius orthogonality -/

/-- The `n × q` matrix `[\ell^{rs}_{ij}]_{r,s}` collecting the `(i, j)`-entries across all
`(r, s)`-blocks of `matricization cL`. -/
def matricizationDualEntryMatrix {R q n : Type*} [Semiring R] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (i : n) (j : q) : Matrix n q R :=
  Matrix.of fun r s ↦ kroneckerBlock (matricization cL) r s i j

section OrthogonalityStructure

/-- Definitional expansion of `matricizationDualEntryMatrix`. -/
theorem matricizationDualEntryMatrix_def {R q n : Type*} [Semiring R] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (i : n) (j : q) :
    matricizationDualEntryMatrix cL i j =
      Matrix.of fun r s ↦ kroneckerBlock (matricization cL) r s i j := by rfl

@[simp, grind =]
theorem matricizationDualEntryMatrix_apply {R q n : Type*} [Semiring R] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (i : n) (j : q) (r : n) (s : q) :
    matricizationDualEntryMatrix cL i j r s = kroneckerBlock (matricization cL) r s i j := by rfl

/-- When `cL` is `*`-linear, `matricizationDualEntryMatrix cL i j` equals the entrywise conjugate
`(kroneckerBlock (matricization cL) i j).map star`. -/
theorem IsStarLinearMatrixMap.matricizationDualEntryMatrix_eq_map_star {R q n : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) (i : n) (j : q) :
    matricizationDualEntryMatrix cL i j = (kroneckerBlock (matricization cL) i j).map star := by
  ext r s
  simp only [matricizationDualEntryMatrix_apply, map_apply]
  rw [hstar.kroneckerBlock_matricization_apply r i s j]

/-- Trace pairing identity `trace (L_{ij} * L_{kl}ᴴ) = star (trace (M_{ij} * M_{kl}ᴴ))` between
blocks of `matricization cL` and their dual-entry matrices for a `*`-linear `cL`. -/
theorem trace_kroneckerBlock_matricization_mul_conjTranspose_eq {R q n : Type*}
    [CommSemiring R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    (i k : n) (j l : q) :
    (kroneckerBlock (matricization cL) i j *
      (kroneckerBlock (matricization cL) k l)ᴴ).trace =
      star (matricizationDualEntryMatrix cL i j *
        (matricizationDualEntryMatrix cL k l)ᴴ).trace := by
  rw [hstar.matricizationDualEntryMatrix_eq_map_star i j,
    hstar.matricizationDualEntryMatrix_eq_map_star k l]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_apply, star_star,
    star_sum, star_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Swapped-order trace pairing identity `trace (L_{ij} * L_{kl}ᴴ) = trace (M_{kl} * M_{ij}ᴴ)`
for a `*`-linear `cL`. -/
theorem trace_kroneckerBlock_matricization_mul_conjTranspose_eq_swap {R q n : Type*}
    [CommSemiring R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    (i k : n) (j l : q) :
    (kroneckerBlock (matricization cL) i j *
      (kroneckerBlock (matricization cL) k l)ᴴ).trace =
      (matricizationDualEntryMatrix cL k l *
        (matricizationDualEntryMatrix cL i j)ᴴ).trace := by
  rw [hstar.matricizationDualEntryMatrix_eq_map_star i j,
    hstar.matricizationDualEntryMatrix_eq_map_star k l]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, map_apply, star_star]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ mul_comm _ _

/-- Trace-inner-product orthogonality equivalence: for a `*`-linear `cL`, blocks `L_{ij}` and
`L_{kl}` are orthogonal (`trace (L_{ij} * L_{kl}ᴴ) = 0`) if and only if the dual-entry matrices
`[\ell^{rs}_{ij}]_{r,s}` and `[\ell^{rs}_{kl}]_{r,s}` are orthogonal. -/
theorem trace_kroneckerBlock_matricization_mul_conjTranspose_eq_zero_iff {R q n : Type*}
    [CommSemiring R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    (i k : n) (j l : q) :
    (kroneckerBlock (matricization cL) i j *
      (kroneckerBlock (matricization cL) k l)ᴴ).trace = 0 ↔
      (matricizationDualEntryMatrix cL i j *
        (matricizationDualEntryMatrix cL k l)ᴴ).trace = 0 := by
  rw [trace_kroneckerBlock_matricization_mul_conjTranspose_eq hstar, star_eq_zero]

section FrobeniusOrthogonality
open scoped InnerProductSpace Matrix.Norms.Frobenius

/-- Over `𝕜` (`[RCLike 𝕜]`), the Frobenius inner product of `L_{ij}` and `L_{kl}` equals the
conjugate of the Frobenius inner product of `matricizationDualEntryMatrix cL i j` and
`matricizationDualEntryMatrix cL k l`. -/
theorem frobenius_inner_kroneckerBlock_matricization_eq {𝕜 q n : Type*}
    [RCLike 𝕜] [Fintype n] [Fintype q] [DecidableEq q]
    {cL : Matrix q q 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hstar : IsStarLinearMatrixMap cL)
    (i k : n) (j l : q) :
    ⟪kroneckerBlock (matricization cL) i j, kroneckerBlock (matricization cL) k l⟫_𝕜 =
      star ⟪matricizationDualEntryMatrix cL i j, matricizationDualEntryMatrix cL k l⟫_𝕜 := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, frobenius_inner_eq_trace_conjTranspose_mul,
    trace_mul_comm (kroneckerBlock (matricization cL) i j)ᴴ,
    trace_mul_comm (matricizationDualEntryMatrix cL i j)ᴴ,
    trace_kroneckerBlock_matricization_mul_conjTranspose_eq hstar k i l j]

/-- Frobenius inner-product orthogonality equivalence over `[RCLike 𝕜]`: for a `*`-linear `cL`,
`⟪L_{ij}, L_{kl}⟫_𝕜 = 0` if and only if
`⟪matricizationDualEntryMatrix cL i j, matricizationDualEntryMatrix cL k l⟫_𝕜 = 0`. -/
theorem frobenius_inner_kroneckerBlock_matricization_eq_zero_iff {𝕜 q n : Type*}
    [RCLike 𝕜] [Fintype n] [Fintype q] [DecidableEq q]
    {cL : Matrix q q 𝕜 →ₗ[𝕜] Matrix n n 𝕜} (hstar : IsStarLinearMatrixMap cL)
    (i k : n) (j l : q) :
    ⟪kroneckerBlock (matricization cL) i j, kroneckerBlock (matricization cL) k l⟫_𝕜 = 0 ↔
      ⟪matricizationDualEntryMatrix cL i j, matricizationDualEntryMatrix cL k l⟫_𝕜 = 0 := by
  rw [frobenius_inner_kroneckerBlock_matricization_eq hstar, star_eq_zero]

end FrobeniusOrthogonality

end OrthogonalityStructure

/-! ### 4. Block-selected Hill matrix and entry-retention examples -/

section BlockSelectedHillMatrix

/-- Every linear matrix map `cL : Matrix q q K →ₗ[K] Matrix n n K` over a field admits an injective
block-index selection `p : Fin (choiMatrix cL).rank → n × q` whose corresponding blocks `L_{p(k)}`
are linearly independent and span `matricizationBlockSpan cL`. -/
theorem exists_block_basis_matricizationBlockSpan {K q n : Type*} [Field K]
    [Fintype n] [Fintype q] [DecidableEq q] (cL : Matrix q q K →ₗ[K] Matrix n n K) :
    ∃ p : Fin (choiMatrix cL).rank → n × q,
      Function.Injective p ∧
        LinearIndependent K (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2) ∧
        Submodule.span K
          (Set.range (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2)) =
          matricizationBlockSpan cL := by
  classical
  let f : n × q → Matrix n q K := fun ij ↦ kroneckerBlock (matricization cL) ij.1 ij.2
  have hspan_f : Submodule.span K (Set.range f) = matricizationBlockSpan cL := by
    rw [matricizationBlockSpan_def]
    congr 1
    ext M
    simp [f, Prod.exists]
  obtain ⟨κ, a, ha_inj, hspan_a, hli_a⟩ := exists_linearIndependent' (K := K) f
  rw [hspan_f] at hspan_a
  have : Finite κ := Finite.of_injective a ha_inj
  let _ : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = (choiMatrix cL).rank :=
    card_eq_rank_choiMatrix_of_linearIndependent_of_span_eq hli_a hspan_a
  let e : Fin (choiMatrix cL).rank ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ha_inj.comp e.injective, hli_a.comp e e.injective, ?_⟩
  have hrange : Set.range (fun k ↦ kroneckerBlock (matricization cL) (a (e k)).1 (a (e k)).2) =
      Set.range (f ∘ a) := by
    ext M
    simp only [Set.mem_range, Function.comp_apply, f]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨e k, hk⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩
  simpa only [Function.comp_apply, hrange] using hspan_a

/-- Selecting blocks `L_k = kroneckerBlock (matricization cL) (p k).1 (p k).2` yields the matrix
unit expansion coefficients `B_k = Matrix.single (p k).1 (p k).2 1` satisfying
`IsBlockCoeffFamily`. -/
theorem isBlockCoeffFamily_single_of_blockSelection {R q n ι : Type*} [Semiring R]
    [Fintype n] [Fintype q] [DecidableEq n] [DecidableEq q]
    (cL : Matrix q q R →ₗ[R] Matrix n n R) (p : ι → n × q) :
    IsBlockCoeffFamily cL (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2)
      (fun k ↦ Matrix.single (p k).1 (p k).2 1) := by
  rw [isBlockCoeffFamily_iff]
  intro k
  symm
  rw [Finset.sum_eq_single (p k).1]
  · rw [Finset.sum_eq_single (p k).2]
    · simp
    · intro j _ hj; simp [hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- **Block-selected Hill matrix formula**: when `cL` is `*`-linear and `L_fam k = L_{p(k)}` is a
linearly independent family spanning `matricizationBlockSpan cL`, the Hill matrix
`hillMatrix cL L_fam` has `(k, l)`-entry `\ell^{i_k j_k}_{i_l j_l}`. -/
theorem hillMatrix_blockSelection {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) {p : ι → n × q}
    (hli : LinearIndependent R (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2))
    (hspan : Submodule.span R
      (Set.range (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2)) =
      matricizationBlockSpan cL) :
    hillMatrix cL (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2) =
      Matrix.of fun k l ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2 (p l).1 (p l).2 := by
  classical
  have hB := isBlockCoeffFamily_single_of_blockSelection cL p
  rw [hillMatrix_eq_traceInnerMatrix_of_isBlockCoeffFamily hstar hli hspan hB]
  ext k l
  rw [traceInnerMatrix_apply_eq_sum]
  simp only [of_apply]
  rw [Finset.sum_eq_single (p k).1]
  · rw [Finset.sum_eq_single (p k).2]
    · simp only [Matrix.single_apply_same, one_mul]
      exact (hstar.kroneckerBlock_matricization_apply (p k).1 (p l).1 (p k).2 (p l).2).symm
    · intro j _ hj; simp [hj.symm]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ ↦ by simp [hi.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Entrywise form of `hillMatrix_blockSelection`. -/
theorem hillMatrix_blockSelection_apply {R q n ι : Type*} [CommRing R] [StarRing R]
    [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) {p : ι → n × q}
    (hli : LinearIndependent R (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2))
    (hspan : Submodule.span R
      (Set.range (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2)) =
      matricizationBlockSpan cL) (k l : ι) :
    hillMatrix cL (fun r ↦ kroneckerBlock (matricization cL) (p r).1 (p r).2) k l =
      kroneckerBlock (matricization cL) (p k).1 (p k).2 (p l).1 (p l).2 := by
  rw [hillMatrix_blockSelection hstar hli hspan, of_apply]

/-! ### 5. Zero-complement and repeated-block entry-retention theorems -/

/-- If all blocks outside `Set.range p` vanish, then the selected blocks `L_{p(k)}` span
`matricizationBlockSpan cL`. -/
theorem span_blockSelection_eq_of_eq_zero_outside_range {R q n ι : Type*} [Semiring R]
    [DecidableEq q] {cL : Matrix q q R →ₗ[R] Matrix n n R} {p : ι → n × q}
    (hzero : ∀ ij : n × q, ij ∉ Set.range p → kroneckerBlock (matricization cL) ij.1 ij.2 = 0) :
    Submodule.span R
      (Set.range (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2)) =
      matricizationBlockSpan cL := by
  classical
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact kroneckerBlock_matricization_mem_matricizationBlockSpan cL (p k).1 (p k).2
  · rw [matricizationBlockSpan_le_iff]
    intro i j
    by_cases hij : (i, j) ∈ Set.range p
    · obtain ⟨k, hk⟩ := hij
      have hi : i = (p k).1 := (congr_arg Prod.fst hk).symm
      have hj : j = (p k).2 := (congr_arg Prod.snd hk).symm
      rw [hi, hj]
      exact Submodule.subset_span ⟨k, rfl⟩
    · rw [hzero (i, j) hij]
      exact Submodule.zero_mem _

/-- When `cL` is `*`-linear, `L_{p(k)}` is linearly independent, and all blocks outside
`Set.range p` vanish, `hillMatrix cL L_fam k l = L_fam k (p l).1 (p l).2`. -/
theorem hillMatrix_blockSelection_apply_of_eq_zero_outside_range {R q n ι : Type*}
    [CommRing R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) {p : ι → n × q}
    (hli : LinearIndependent R (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2))
    (hzero : ∀ ij : n × q, ij ∉ Set.range p → kroneckerBlock (matricization cL) ij.1 ij.2 = 0)
    (k l : ι) :
    hillMatrix cL (fun r ↦ kroneckerBlock (matricization cL) (p r).1 (p r).2) k l =
      kroneckerBlock (matricization cL) (p k).1 (p k).2 (p l).1 (p l).2 :=
  hillMatrix_blockSelection_apply hstar hli
    (span_blockSelection_eq_of_eq_zero_outside_range hzero) k l

/-- When `cL` is `*`-linear and all blocks outside `Set.range p` vanish, every selected block
`L_{p(k)}` also has zero `(i, j)`-entry whenever `(i, j) ∉ Set.range p`. -/
theorem kroneckerBlock_blockSelection_apply_eq_zero_of_notMem_range {R q n ι : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) {p : ι → n × q}
    (hzero : ∀ ij : n × q, ij ∉ Set.range p → kroneckerBlock (matricization cL) ij.1 ij.2 = 0)
    (k : ι) {i : n} {j : q} (hij : (i, j) ∉ Set.range p) :
    kroneckerBlock (matricization cL) (p k).1 (p k).2 i j = 0 :=
  (kroneckerBlock_matricization_eq_zero_iff hstar i j).mp (hzero (i, j) hij) (p k).1 (p k).2

/-- When `cL` is `*`-linear, `L_{p(k)}` is linearly independent, and all blocks outside
`Set.range p` vanish, every nonzero scalar entry of `matricization cL` appears as an entry of
`hillMatrix cL L_fam`. -/
theorem exists_hillMatrix_apply_eq_of_matricization_ne_zero {R q n ι : Type*}
    [CommRing R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL) {p : ι → n × q}
    (hli : LinearIndependent R (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2))
    (hzero : ∀ ij : n × q, ij ∉ Set.range p → kroneckerBlock (matricization cL) ij.1 ij.2 = 0)
    (a : n × n) (b : q × q) (hne : matricization cL a b ≠ 0) :
    ∃ k l : ι, matricization cL a b =
      hillMatrix cL (fun r ↦ kroneckerBlock (matricization cL) (p r).1 (p r).2) k l := by
  classical
  rcases a with ⟨i, r⟩
  rcases b with ⟨j, s⟩
  rw [← kroneckerBlock_apply (matricization cL) i j r s] at hne ⊢
  have hij_mem : (i, j) ∈ Set.range p := by
    by_contra hij
    exact hne (by rw [hzero (i, j) hij, Matrix.zero_apply])
  obtain ⟨k, hk⟩ := hij_mem
  have hi : (p k).1 = i := congr_arg Prod.fst hk
  have hj : (p k).2 = j := congr_arg Prod.snd hk
  have hrs_mem : (r, s) ∈ Set.range p := by
    by_contra hrs
    have h0 := kroneckerBlock_blockSelection_apply_eq_zero_of_notMem_range hstar hzero k hrs
    rw [hi, hj] at h0
    exact hne h0
  obtain ⟨l, hl⟩ := hrs_mem
  have hr : (p l).1 = r := congr_arg Prod.fst hl
  have hs : (p l).2 = s := congr_arg Prod.snd hl
  refine ⟨k, l, ?_⟩
  rw [hillMatrix_blockSelection_apply_of_eq_zero_outside_range hstar hli hzero k l,
    hi, hj, hr, hs]

/-- If every block `L_{rs}` coincides with one of the selected blocks `L_{p(\kappa(r, s))}`, then
the selected blocks span `matricizationBlockSpan cL`. -/
theorem span_blockSelection_eq_of_repeated {R q n ι : Type*} [Semiring R] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {p : ι → n × q} {κ : n → q → ι}
    (hrep : ∀ (r : n) (s : q), kroneckerBlock (matricization cL) r s =
      kroneckerBlock (matricization cL) (p (κ r s)).1 (p (κ r s)).2) :
    Submodule.span R
      (Set.range (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2)) =
      matricizationBlockSpan cL := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact kroneckerBlock_matricization_mem_matricizationBlockSpan cL (p k).1 (p k).2
  · rw [matricizationBlockSpan_le_iff]
    intro r s
    rw [hrep r s]
    exact Submodule.subset_span ⟨κ r s, rfl⟩

/-- When `cL` is `*`-linear and every block `L_{rs}` equals `L_{p(\kappa(r, s))}`, each `(r, s)`
entry of `L_{p(k)}` equals its `(p (\kappa r s))`-entry. -/
theorem kroneckerBlock_blockSelection_apply_eq_of_repeated {R q n ι : Type*}
    [CommSemiring R] [StarRing R] [Finite q] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    {p : ι → n × q} {κ : n → q → ι}
    (hrep : ∀ (r : n) (s : q), kroneckerBlock (matricization cL) r s =
      kroneckerBlock (matricization cL) (p (κ r s)).1 (p (κ r s)).2) (k : ι) (r : n) (s : q) :
    kroneckerBlock (matricization cL) (p k).1 (p k).2 r s =
      kroneckerBlock (matricization cL) (p k).1 (p k).2 (p (κ r s)).1 (p (κ r s)).2 :=
  (kroneckerBlock_matricization_eq_iff hstar r (p (κ r s)).1 s (p (κ r s)).2).mp
    (hrep r s) (p k).1 (p k).2

/-- Under the hypotheses of `kroneckerBlock_blockSelection_apply_eq_of_repeated` together with
linear independence of `L_{p(k)}`, every entry `L_{p(k)} r s` equals entry `(k, \kappa r s)` of the
Hill matrix. -/
theorem kroneckerBlock_blockSelection_apply_eq_hillMatrix_of_repeated {R q n ι : Type*}
    [CommRing R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    {p : ι → n × q} {κ : n → q → ι}
    (hli : LinearIndependent R (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2))
    (hrep : ∀ (r : n) (s : q), kroneckerBlock (matricization cL) r s =
      kroneckerBlock (matricization cL) (p (κ r s)).1 (p (κ r s)).2) (k : ι) (r : n) (s : q) :
    kroneckerBlock (matricization cL) (p k).1 (p k).2 r s =
      hillMatrix cL (fun t ↦ kroneckerBlock (matricization cL) (p t).1 (p t).2) k (κ r s) := by
  rw [kroneckerBlock_blockSelection_apply_eq_of_repeated hstar hrep k r s,
    hillMatrix_blockSelection_apply hstar hli (span_blockSelection_eq_of_repeated hrep)]

/-- In the pure repeated-block setting (`L_{rs} = L_{p(\kappa(r, s))}` for all `r, s`), every entry
of `matricization cL` appears directly in `hillMatrix cL L_fam`:
`matricization cL (i, r) (j, s) = hillMatrix cL L_fam (\kappa i j) (\kappa r s)`. -/
theorem matricization_apply_eq_hillMatrix_of_repeated {R q n ι : Type*}
    [CommRing R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    {p : ι → n × q} {κ : n → q → ι}
    (hli : LinearIndependent R (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2))
    (hrep : ∀ (r : n) (s : q), kroneckerBlock (matricization cL) r s =
      kroneckerBlock (matricization cL) (p (κ r s)).1 (p (κ r s)).2) (i r : n) (j s : q) :
    matricization cL (i, r) (j, s) =
      hillMatrix cL (fun t ↦ kroneckerBlock (matricization cL) (p t).1 (p t).2)
        (κ i j) (κ r s) := by
  rw [← kroneckerBlock_apply (matricization cL) i j r s, hrep i j,
    kroneckerBlock_blockSelection_apply_eq_hillMatrix_of_repeated hstar hli hrep (κ i j) r s]

/-- Combined zero-or-repeated-block span lemma (`0 ≤ k_{ij} ≤ m` modeled via `Option ι`, where
`none` represents a zero block and `some k` represents `L_{p(k)}`). -/
theorem span_blockSelection_eq_of_zero_or_repeated {R q n ι : Type*} [Semiring R] [DecidableEq q]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} {p : ι → n × q} {κ : n → q → Option ι}
    (hopt : ∀ (r : n) (s : q), match κ r s with
      | none => kroneckerBlock (matricization cL) r s = 0
      | some k => kroneckerBlock (matricization cL) r s =
          kroneckerBlock (matricization cL) (p k).1 (p k).2) :
    Submodule.span R
      (Set.range (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2)) =
      matricizationBlockSpan cL := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact kroneckerBlock_matricization_mem_matricizationBlockSpan cL (p k).1 (p k).2
  · rw [matricizationBlockSpan_le_iff]
    intro r s
    have hrs := hopt r s
    cases hκ : κ r s with
    | none => rw [hκ] at hrs; rw [hrs]; exact Submodule.zero_mem _
    | some k => rw [hκ] at hrs; rw [hrs]; exact Submodule.subset_span ⟨k, rfl⟩

/-- Combined zero-or-repeated-block entry-retention theorem: if every block `L_{rs}` is either `0`
(`κ r s = none`) or equal to a selected basis block `L_{p(k)}` (`κ r s = some k`), then every
nonzero scalar entry of `matricization cL` appears in `hillMatrix cL L_fam`. -/
theorem exists_hillMatrix_apply_eq_of_zero_or_repeated {R q n ι : Type*}
    [CommRing R] [StarRing R] [Fintype n] [Fintype q] [DecidableEq q] [Finite ι]
    {cL : Matrix q q R →ₗ[R] Matrix n n R} (hstar : IsStarLinearMatrixMap cL)
    {p : ι → n × q} {κ : n → q → Option ι}
    (hli : LinearIndependent R (fun k ↦ kroneckerBlock (matricization cL) (p k).1 (p k).2))
    (hopt : ∀ (r : n) (s : q), match κ r s with
      | none => kroneckerBlock (matricization cL) r s = 0
      | some k => kroneckerBlock (matricization cL) r s =
          kroneckerBlock (matricization cL) (p k).1 (p k).2)
    (a : n × n) (b : q × q) (hne : matricization cL a b ≠ 0) :
    ∃ k l : ι, matricization cL a b =
      hillMatrix cL (fun t ↦ kroneckerBlock (matricization cL) (p t).1 (p t).2) k l := by
  rcases a with ⟨i, r⟩
  rcases b with ⟨j, s⟩
  rw [← kroneckerBlock_apply (matricization cL) i j r s] at hne ⊢
  have hij := hopt i j
  cases hκij : κ i j with
  | none =>
    rw [hκij] at hij
    exact False.elim (hne (by rw [hij, Matrix.zero_apply]))
  | some k =>
    rw [hκij] at hij
    have hrs := hopt r s
    cases hκrs : κ r s with
    | none =>
      rw [hκrs] at hrs
      have h0 := (kroneckerBlock_matricization_eq_zero_iff hstar r s).mp hrs (p k).1 (p k).2
      rw [← hij] at h0
      exact False.elim (hne h0)
    | some l =>
      rw [hκrs] at hrs
      have heq := (kroneckerBlock_matricization_eq_iff hstar r (p l).1 s (p l).2).mp
        hrs (p k).1 (p k).2
      exact ⟨k, l, by rw [hij, heq, hillMatrix_blockSelection_apply hstar hli
        (span_blockSelection_eq_of_zero_or_repeated hopt)]⟩

end BlockSelectedHillMatrix

/-! ### 6. Concrete `2 × 2` complex `*`-linear witnesses -/

/-- Concrete `2 × 2` complex `*`-linear map of Choi rank `2` whose off-diagonal matricization
blocks vanish (`L_{0,1} = L_{1,0} = 0`) while `L_{0,0}` and `L_{1,1}` are linearly independent. -/
noncomputable def diagonalBlockExampleMap :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  hillMap ![Matrix.single 0 0 1, Matrix.single 1 1 1]
    (Matrix.of ![![2, Complex.I], ![-Complex.I, 3]])

/-- Concrete `2 × 2` complex `*`-linear map of Choi rank `2` whose four matricization blocks
satisfy `L_{1,1} = L_{0,0}` and `L_{1,0} = L_{0,1}` with `L_{0,0}, L_{0,1}` linearly independent.
-/
noncomputable def repeatedBlockExampleMap :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  hillMap ![(1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.of ![![0, 1], ![1, 0]]]
    (Matrix.of ![![2, Complex.I], ![-Complex.I, 3]])

section ConcreteBlockWitnesses

/-- Definitional expansion of `diagonalBlockExampleMap`. -/
theorem diagonalBlockExampleMap_def :
    diagonalBlockExampleMap =
      hillMap ![Matrix.single 0 0 (1 : ℂ), Matrix.single 1 1 1]
        (Matrix.of ![![2, Complex.I], ![-Complex.I, 3]]) := by rfl

@[simp, grind =]
theorem diagonalBlockExampleMap_apply (V : Matrix (Fin 2) (Fin 2) ℂ) :
    diagonalBlockExampleMap V =
      hillMap ![Matrix.single 0 0 (1 : ℂ), Matrix.single 1 1 1]
        (Matrix.of ![![2, Complex.I], ![-Complex.I, 3]]) V := by rfl

/-- Definitional expansion of `repeatedBlockExampleMap`. -/
theorem repeatedBlockExampleMap_def :
    repeatedBlockExampleMap =
      hillMap ![(1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.of ![![0, 1], ![1, 0]]]
        (Matrix.of ![![2, Complex.I], ![-Complex.I, 3]]) := by rfl

@[simp, grind =]
theorem repeatedBlockExampleMap_apply (V : Matrix (Fin 2) (Fin 2) ℂ) :
    repeatedBlockExampleMap V =
      hillMap ![(1 : Matrix (Fin 2) (Fin 2) ℂ), Matrix.of ![![0, 1], ![1, 0]]]
        (Matrix.of ![![2, Complex.I], ![-Complex.I, 3]]) V := by rfl

private lemma isHermitian_exampleCoeffMatrix :
    (Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 3]]).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_I]

/-- `diagonalBlockExampleMap` is `*`-linear. -/
theorem isStarLinear_diagonalBlockExampleMap : IsStarLinearMatrixMap diagonalBlockExampleMap :=
  isStarLinearMatrixMap_hillMap _ isHermitian_exampleCoeffMatrix

/-- `repeatedBlockExampleMap` is `*`-linear. -/
theorem isStarLinear_repeatedBlockExampleMap : IsStarLinearMatrixMap repeatedBlockExampleMap :=
  isStarLinearMatrixMap_hillMap _ isHermitian_exampleCoeffMatrix

private lemma linearIndependent_example_pair {M₀ M₁ : Matrix (Fin 2) (Fin 2) ℂ}
    {a b : Fin 2} (hM₀a : M₀ 0 0 = 2) (hM₀b : M₀ a b = Complex.I)
    (hM₁a : M₁ 0 0 = -Complex.I) (hM₁b : M₁ a b = 3) :
    LinearIndependent ℂ ![M₀, M₁] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have eq0 := congr_fun₂ hc 0 0
  have eq1 := congr_fun₂ hc a b
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hM₀a, hM₀b, hM₁a, hM₁b,
    smul_eq_mul] at eq0 eq1
  have hc0 : c 0 = 0 := by
    have h5 : (5 : ℂ) * c 0 = 0 := by
      calc
        (5 : ℂ) * c 0 =
            3 * (c 0 * 2 + c 1 * -Complex.I) + Complex.I * (c 0 * Complex.I + c 1 * 3) := by
              ring_nf; rw [Complex.I_sq]; ring
        _ = 0 := by rw [eq0, eq1]; ring
    exact (mul_eq_zero.mp h5).resolve_left (by norm_num)
  have hc1 : c 1 = 0 := by
    rw [hc0] at eq1
    exact (mul_eq_zero.mp (by simpa using eq1 : c 1 * 3 = 0)).resolve_right (by norm_num)
  fin_cases k
  · exact hc0
  · exact hc1

private lemma kroneckerBlock_diagonalBlockExampleMap :
    kroneckerBlock (matricization diagonalBlockExampleMap) 0 0 =
        Matrix.of ![![2, 0], ![0, Complex.I]] ∧
      kroneckerBlock (matricization diagonalBlockExampleMap) 0 1 = 0 ∧
      kroneckerBlock (matricization diagonalBlockExampleMap) 1 0 = 0 ∧
      kroneckerBlock (matricization diagonalBlockExampleMap) 1 1 =
        Matrix.of ![![-Complex.I, 0], ![0, 3]] := by
  rw [diagonalBlockExampleMap_def, matricization_hillMap]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two, Matrix.single])

/-- Non-vacuity witness for the zero-complement block-selected Hill matrix: on
`diagonalBlockExampleMap` with `p = ![(0, 0), (1, 1)]`, the selected blocks are linearly
independent, all other blocks vanish, and `hillMatrix` equals the non-zero Hermitian matrix
`Matrix.of ![![2, I], ![-I, 3]]`. -/
theorem hillMatrix_diagonalBlockExampleMap :
    let p : Fin 2 → Fin 2 × Fin 2 := ![(0, 0), (1, 1)]
    let L_fam := fun k ↦ kroneckerBlock (matricization diagonalBlockExampleMap) (p k).1 (p k).2
    LinearIndependent ℂ L_fam ∧
      (∀ ij : Fin 2 × Fin 2, ij ∉ Set.range p →
        kroneckerBlock (matricization diagonalBlockExampleMap) ij.1 ij.2 = 0) ∧
      hillMatrix diagonalBlockExampleMap L_fam =
        Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 3]] ∧
      hillMatrix diagonalBlockExampleMap L_fam ≠ 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := kroneckerBlock_diagonalBlockExampleMap
  dsimp only
  have hfam : (fun k : Fin 2 ↦ kroneckerBlock (matricization diagonalBlockExampleMap)
      (![((0 : Fin 2), (0 : Fin 2)), (1, 1)] k).1
      (![((0 : Fin 2), (0 : Fin 2)), (1, 1)] k).2) =
      ![kroneckerBlock (matricization diagonalBlockExampleMap) 0 0,
        kroneckerBlock (matricization diagonalBlockExampleMap) 1 1] := by
    ext k a b; fin_cases k <;> rfl
  have hli : LinearIndependent ℂ
      (fun k : Fin 2 ↦ kroneckerBlock (matricization diagonalBlockExampleMap)
        (![((0 : Fin 2), (0 : Fin 2)), (1, 1)] k).1
        (![((0 : Fin 2), (0 : Fin 2)), (1, 1)] k).2) := by
    rw [hfam]
    exact linearIndependent_example_pair (a := 1) (b := 1)
      (by rw [h00]; rfl) (by rw [h00]; rfl) (by rw [h11]; rfl) (by rw [h11]; rfl)
  have hzero : ∀ ij : Fin 2 × Fin 2, ij ∉ Set.range ![(0, 0), (1, 1)] →
      kroneckerBlock (matricization diagonalBlockExampleMap) ij.1 ij.2 = 0 := by
    rintro ⟨i, j⟩ hij
    fin_cases i <;> fin_cases j
    · exact False.elim (hij ⟨0, rfl⟩)
    · exact h01
    · exact h10
    · exact False.elim (hij ⟨1, rfl⟩)
  have hH : hillMatrix diagonalBlockExampleMap
      (fun k : Fin 2 ↦ kroneckerBlock (matricization diagonalBlockExampleMap)
        (![((0 : Fin 2), (0 : Fin 2)), (1, 1)] k).1
        (![((0 : Fin 2), (0 : Fin 2)), (1, 1)] k).2) =
      Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 3]] := by
    ext k l
    rw [hillMatrix_blockSelection_apply_of_eq_zero_outside_range
      isStarLinear_diagonalBlockExampleMap hli hzero k l]
    revert k l
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · change (kroneckerBlock (matricization diagonalBlockExampleMap) 0 0) 0 0 = 2
      rw [h00]; rfl
    · change (kroneckerBlock (matricization diagonalBlockExampleMap) 0 0) 1 1 = Complex.I
      rw [h00]; rfl
    · change (kroneckerBlock (matricization diagonalBlockExampleMap) 1 1) 0 0 = -Complex.I
      rw [h11]; rfl
    · change (kroneckerBlock (matricization diagonalBlockExampleMap) 1 1) 1 1 = 3
      rw [h11]; rfl
  refine ⟨hli, hzero, hH, ?_⟩
  rw [hH]
  intro h0
  have h00' := congr_fun₂ h0 0 0
  norm_num at h00'

private lemma kroneckerBlock_repeatedBlockExampleMap :
    kroneckerBlock (matricization repeatedBlockExampleMap) 0 0 =
        Matrix.of ![![(2 : ℂ), Complex.I], ![Complex.I, 2]] ∧
      kroneckerBlock (matricization repeatedBlockExampleMap) 0 1 =
        Matrix.of ![![-Complex.I, 3], ![3, -Complex.I]] ∧
      kroneckerBlock (matricization repeatedBlockExampleMap) 1 0 =
        Matrix.of ![![-Complex.I, 3], ![3, -Complex.I]] ∧
      kroneckerBlock (matricization repeatedBlockExampleMap) 1 1 =
        Matrix.of ![![(2 : ℂ), Complex.I], ![Complex.I, 2]] := by
  rw [repeatedBlockExampleMap_def, matricization_hillMap]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (ext a b; fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two])

/-- Non-vacuity witness for the repeated-block Hill matrix: on `repeatedBlockExampleMap` with
`p = ![(0, 0), (0, 1)]` and `κ r s = if r = s then 0 else 1`, the selected blocks are linearly
independent, all four blocks repeat `L_{p(0)}` or `L_{p(1)}`, and `hillMatrix` equals the non-zero
Hermitian matrix `Matrix.of ![![2, I], ![-I, 3]]`. -/
theorem hillMatrix_repeatedBlockExampleMap :
    let p : Fin 2 → Fin 2 × Fin 2 := ![(0, 0), (0, 1)]
    let κ : Fin 2 → Fin 2 → Fin 2 := fun r s ↦ if r = s then 0 else 1
    let L_fam := fun k ↦ kroneckerBlock (matricization repeatedBlockExampleMap) (p k).1 (p k).2
    LinearIndependent ℂ L_fam ∧
      (∀ r s : Fin 2, kroneckerBlock (matricization repeatedBlockExampleMap) r s =
        L_fam (κ r s)) ∧
      hillMatrix repeatedBlockExampleMap L_fam =
        Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 3]] ∧
      hillMatrix repeatedBlockExampleMap L_fam ≠ 0 := by
  obtain ⟨h00, h01, h10, h11⟩ := kroneckerBlock_repeatedBlockExampleMap
  dsimp only
  have hfam : (fun k : Fin 2 ↦ kroneckerBlock (matricization repeatedBlockExampleMap)
      (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] k).1
      (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] k).2) =
      ![kroneckerBlock (matricization repeatedBlockExampleMap) 0 0,
        kroneckerBlock (matricization repeatedBlockExampleMap) 0 1] := by
    ext k a b; fin_cases k <;> rfl
  have hli : LinearIndependent ℂ
      (fun k : Fin 2 ↦ kroneckerBlock (matricization repeatedBlockExampleMap)
        (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] k).1
        (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] k).2) := by
    rw [hfam]
    exact linearIndependent_example_pair (a := 0) (b := 1)
      (by rw [h00]; rfl) (by rw [h00]; rfl) (by rw [h01]; rfl) (by rw [h01]; rfl)
  have hrep : ∀ r s : Fin 2,
      kroneckerBlock (matricization repeatedBlockExampleMap) r s =
        kroneckerBlock (matricization repeatedBlockExampleMap)
          (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] (if r = s then 0 else 1)).1
          (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] (if r = s then 0 else 1)).2 := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · rfl
    · rfl
    · exact h10.trans h01.symm
    · exact h11.trans h00.symm
  have hH : hillMatrix repeatedBlockExampleMap
      (fun k : Fin 2 ↦ kroneckerBlock (matricization repeatedBlockExampleMap)
        (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] k).1
        (![((0 : Fin 2), (0 : Fin 2)), (0, 1)] k).2) =
      Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 3]] := by
    ext k l
    rw [hillMatrix_blockSelection_apply isStarLinear_repeatedBlockExampleMap hli
      (span_blockSelection_eq_of_repeated hrep) k l]
    revert k l
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩,
      Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · change (kroneckerBlock (matricization repeatedBlockExampleMap) 0 0) 0 0 = 2
      rw [h00]; rfl
    · change (kroneckerBlock (matricization repeatedBlockExampleMap) 0 0) 0 1 = Complex.I
      rw [h00]; rfl
    · change (kroneckerBlock (matricization repeatedBlockExampleMap) 0 1) 0 0 = -Complex.I
      rw [h01]; rfl
    · change (kroneckerBlock (matricization repeatedBlockExampleMap) 0 1) 0 1 = 3
      rw [h01]; rfl
  refine ⟨hli, hrep, hH, ?_⟩
  rw [hH]
  intro h0
  have h00' := congr_fun₂ h0 0 0
  norm_num at h00'

end ConcreteBlockWitnesses

end Papers.arxiv_2103_14500
