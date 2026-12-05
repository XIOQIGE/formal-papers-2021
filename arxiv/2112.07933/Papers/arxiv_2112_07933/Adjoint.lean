/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2112_07933.Decomposition
public import TauCeti.Algebra.Lie.Sl2.Weyl.Automorphism

import TauCeti.Algebra.Lie.Sl2.Embedding
import TauCeti.Algebra.Lie.SpecialLinear.Root.Basis
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Adjoint Representation of $\mathfrak{sl}(2, \mathbb{C})$ on $\mathfrak{sl}(n, \mathbb{C})$

This module formalizes Section 6 of `arXiv:2112.07933`, computing the four-variable characteristic
polynomial of the adjoint representation of $\mathfrak{sl}(2, \mathbb{C})$ embedded into
$\mathfrak{sl}(n, \mathbb{C})$ along simple root triples, disproving the printed exponent of $z_0$
in , proving Corollary  via explicit permutation-matrix
conjugation in $GL(n, \mathbb{C})$, and establishing general invariance under Lie algebra
automorphisms and Weyl automorphisms.

## Main declarations

- **Standard $\mathfrak{sl}(2, \mathbb{C}) \hookrightarrow \mathfrak{sl}(n, \mathbb{C})$
  embeddings**:
  - `LieAlgebra.Sl2Charpoly.sl2EmbedSingle`: the Lie algebra embedding sending the standard triple
    of $\mathfrak{sl}(2, \mathbb{C})$ to $(E_{a,b}, E_{b,a}, E_{a,a} - E_{b,b})$ for $a \ne b$.
  - `LieAlgebra.Sl2Charpoly.sl2EmbedSingle_single_zero_one`,
    `LieAlgebra.Sl2Charpoly.sl2EmbedSingle_single_one_zero`,
    `LieAlgebra.Sl2Charpoly.sl2EmbedSingle_singleSubSingle`,
    `LieAlgebra.Sl2Charpoly.sl2EmbedSingle_apply_zero`,
    `LieAlgebra.Sl2Charpoly.sl2EmbedSingle_apply_one`,
    `LieAlgebra.Sl2Charpoly.sl2EmbedSingle_apply_two`,
    `LieAlgebra.Sl2Charpoly.sl2EmbedSingle_injective`.
  - `LieAlgebra.Sl2Charpoly.adSl2Embed`: the $i$-th adjacent embedding for $i : \mathrm{Fin}(n - 1)$
    ($n \ge 2$), with `adSl2Embed_def`, `adSl2Embed_single_zero_one`, `adSl2Embed_single_one_zero`,
    `adSl2Embed_singleSubSingle`, `adSl2Embed_apply_zero`, `adSl2Embed_apply_one`,
    `adSl2Embed_apply_two`, and `adSl2Embed_injective`.
  - `LieAlgebra.Sl2Charpoly.adSl2Embed₀`: the first adjacent embedding ($i = 0$), with
    `adSl2Embed₀_def`, `adSl2Embed₀_single_zero_one`, `adSl2Embed₀_single_one_zero`,
    `adSl2Embed₀_singleSubSingle`, `adSl2Embed₀_apply_zero`, `adSl2Embed₀_apply_one`,
    `adSl2Embed₀_apply_two`, and `adSl2Embed₀_injective`.
- **Adjoint characteristic polynomial  and Erratum 3**:
  - `LieAlgebra.Sl2Charpoly.cartanMultRep_ad_comp_adSl2Embed₀`: exact Cartan weight multiplicities
    of $\mathrm{ad} \circ \mathrm{adSl2Embed}_0$ on $\mathfrak{sl}(n, \mathbb{C})$.
  - `LieAlgebra.Sl2Charpoly.adSl2CharPolyRepaired`,
    `LieAlgebra.Sl2Charpoly.adSl2CharPolyRepaired_def`: the repaired polynomial
    $z_0^{n^2 - 4n + 5} (z_0^2 - (z_1^2 + z_2 z_3))^{2n - 4} (z_0^2 - 4(z_1^2 + z_2 z_3))$.
  - `LieAlgebra.Sl2Charpoly.adSl2CharPolyPrinted`,
    `LieAlgebra.Sl2Charpoly.adSl2CharPolyPrinted_def`: the printed polynomial with exponent
    $n^2 - 5n + 6$ on $z_0$.
  - `LieAlgebra.Sl2Charpoly.charPolyRep_ad_comp_adSl2Embed₀`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep_ad_comp_adSl2Embed₀`: the repaired theorem
     and its determinant evaluation.
  - `LieAlgebra.Sl2Charpoly.erratum_adSl2_printed_false`,
    `LieAlgebra.Sl2Charpoly.erratum_adSl2_printed_false_two`,
    `LieAlgebra.Sl2Charpoly.erratum_adSl2_printed_false_three`: disproof of the printed formula.
- **Corollary  and automorphism / Weyl invariance**:
  - `LieAlgebra.Sl2Charpoly.charPolyRep_ad_comp_lieEquiv`: invariance of the adjoint
    characteristic polynomial under any Lie algebra automorphism.
  - `LieAlgebra.Sl2Charpoly.charPolyRep_ad_comp_weylAut`: invariance under the Weyl automorphism
    `TauCeti.weylAut` of an $\mathfrak{sl}_2$-triple.
  - `LieAlgebra.Sl2Charpoly.permMatrixGL`, `LieAlgebra.Sl2Charpoly.permMatrixGL_coe`,
    `LieAlgebra.Sl2Charpoly.permMatrixGL_inv_coe`, `LieAlgebra.Sl2Charpoly.permMatrixGL_one`,
    `LieAlgebra.Sl2Charpoly.permMatrixGL_mul`,
    `LieAlgebra.Sl2Charpoly.conjMatrixLieEquiv_permMatrixGL_single`,
    `LieAlgebra.Sl2Charpoly.conjMatrixLieEquiv_permMatrixGL_singleSubSingle`,
    `LieAlgebra.Sl2Charpoly.conjMatrixLieEquiv_permMatrixGL_comp_adSl2Embed₀`: permutation-matrix
    conjugation intertwining `adSl2Embed₀` and `adSl2Embed hn i`.
  - `LieAlgebra.Sl2Charpoly.charPolyRep_ad_comp_adSl2Embed`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep_ad_comp_adSl2Embed`,
    `LieAlgebra.Sl2Charpoly.eval_charPolyRep_ad_comp_adSl2Embed_eq`: Corollary .
- **Non-vacuity witnesses**:
  - `LieAlgebra.Sl2Charpoly.charPolyRep_ad_comp_adSl2Embed₀_two_benchmark` ($n = 2$,
    $\mathfrak{sl}(2, \mathbb{C})$),
  - `LieAlgebra.Sl2Charpoly.charPolyRep_ad_comp_adSl2Embed₀_three_benchmark` ($n = 3$,
    $\mathfrak{sl}(3, \mathbb{C})$).

## Source correspondence

`main.tex`, Section 6 (lines 660–697):
-  (lines 664–680): `adSl2Embed₀`, `cartanMultRep_ad_comp_adSl2Embed₀`,
  `adSl2CharPolyRepaired`, `charPolyRep_ad_comp_adSl2Embed₀`,
  `eval_charPolyRep_ad_comp_adSl2Embed₀`.
-  (lines 681–694): `adSl2Embed`, `permMatrixGL`,
  `conjMatrixLieEquiv_permMatrixGL_comp_adSl2Embed₀`, `charPolyRep_ad_comp_adSl2Embed`,
  `eval_charPolyRep_ad_comp_adSl2Embed`.
- Remark (lines 695–696): `charPolyRep_ad_comp_lieEquiv`, `charPolyRep_ad_comp_weylAut`.

## Formalization Notes

- Section 6,  (lines 668 and 679): the printed characteristic polynomial has exponent
  $n^2 - 5n + 6$ on $z_0$ instead of $n^2 - 4n + 5$ because the proof counts the $(n - 2)(n - 3) =
  n^2 - 5n + 6$ off-diagonal weight-zero vectors $e_{ij}$ ($i, j \ge 3$, $i \ne j$) while omitting
  the $n - 1$ Cartan basis vectors $h_1, \dots, h_{n-1}$ satisfying $[h_1, h_i] = 0$. Consequently,
  the printed polynomial has total degree $n^2 - n$ rather than $\dim \mathfrak{sl}(n, \mathbb{C}) =
  n^2 - 1$ (e.g., degree $2 \ne 3$ at $n = 2$ and degree $6 \ne 8$ at $n = 3$). Formalized in
  `erratum_adSl2_printed_false`, `erratum_adSl2_printed_false_two`, and
  `erratum_adSl2_printed_false_three`; the repaired theorems use the exact $\mathbb{N}$-safe
  exponent `n ^ 2 + 5 - 4 * n`.
-/

public section

namespace LieAlgebra.Sl2Charpoly

open LieAlgebra LieModule Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Standard `sl(2, ℂ) ↪ sl(n, ℂ)` Embeddings -/

section Embeddings

/-- The Lie algebra embedding `sl (Fin 2) ℂ →ₗ⁅ℂ⁆ sl n ℂ` sending the standard `sl₂` triple
`(E₀₁, E₁₀, E₀₀ - E₁₁)` to `(E_{a,b}, E_{b,a}, E_{a,a} - E_{b,b})` for distinct indices `a ≠ b`. -/
noncomputable def sl2EmbedSingle {n : Type*} [Fintype n] [DecidableEq n] {a b : n} (hab : a ≠ b) :
    SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl n ℂ :=
  (TauCeti.isSl2Triple_single (R := ℂ) hab).toLieHom ℂ

/-- `sl2EmbedSingle hab` maps `E₀₁` to `E_{a, b}`. -/
@[simp]
theorem sl2EmbedSingle_single_zero_one {n : Type*} [Fintype n] [DecidableEq n] {a b : n}
    (hab : a ≠ b) :
    sl2EmbedSingle hab (SpecialLinear.single 0 1 zero_ne_one 1) =
      SpecialLinear.single a b hab 1 :=
  (TauCeti.isSl2Triple_single (R := ℂ) hab).toLieHom_single_zero_one ℂ

/-- `sl2EmbedSingle hab` maps `E₁₀` to `E_{b, a}`. -/
@[simp]
theorem sl2EmbedSingle_single_one_zero {n : Type*} [Fintype n] [DecidableEq n] {a b : n}
    (hab : a ≠ b) :
    sl2EmbedSingle hab (SpecialLinear.single 1 0 one_ne_zero 1) =
      SpecialLinear.single b a hab.symm 1 :=
  (TauCeti.isSl2Triple_single (R := ℂ) hab).toLieHom_single_one_zero ℂ

/-- `sl2EmbedSingle hab` maps `E₀₀ - E₁₁` to `E_{a, a} - E_{b, b}`. -/
@[simp]
theorem sl2EmbedSingle_singleSubSingle {n : Type*} [Fintype n] [DecidableEq n] {a b : n}
    (hab : a ≠ b) :
    sl2EmbedSingle hab (SpecialLinear.singleSubSingle 0 1 1) =
      SpecialLinear.singleSubSingle a b 1 :=
  (TauCeti.isSl2Triple_single (R := ℂ) hab).toLieHom_singleSubSingle ℂ

/-- Value of `sl2EmbedSingle hab` on the raising basis element `slFinTwoBasis ℂ 0`. -/
theorem sl2EmbedSingle_apply_zero {n : Type*} [Fintype n] [DecidableEq n] {a b : n}
    (hab : a ≠ b) :
    sl2EmbedSingle hab (TauCeti.slFinTwoBasis ℂ 0) = SpecialLinear.single a b hab 1 := by simp

/-- Value of `sl2EmbedSingle hab` on the lowering basis element `slFinTwoBasis ℂ 1`. -/
theorem sl2EmbedSingle_apply_one {n : Type*} [Fintype n] [DecidableEq n] {a b : n}
    (hab : a ≠ b) :
    sl2EmbedSingle hab (TauCeti.slFinTwoBasis ℂ 1) = SpecialLinear.single b a hab.symm 1 := by simp

/-- Value of `sl2EmbedSingle hab` on the Cartan basis element `slFinTwoBasis ℂ 2`. -/
theorem sl2EmbedSingle_apply_two {n : Type*} [Fintype n] [DecidableEq n] {a b : n}
    (hab : a ≠ b) :
    sl2EmbedSingle hab (TauCeti.slFinTwoBasis ℂ 2) = SpecialLinear.singleSubSingle a b 1 := by simp

/-- `sl2EmbedSingle hab` is injective. -/
theorem sl2EmbedSingle_injective {n : Type*} [Fintype n] [DecidableEq n] {a b : n}
    (hab : a ≠ b) : Function.Injective (sl2EmbedSingle hab) :=
  (TauCeti.isSl2Triple_single (R := ℂ) hab).toLieHom_injective ℂ

/-- The `i`-th adjacent simple-root embedding `sl (Fin 2) ℂ →ₗ⁅ℂ⁆ sl (Fin n) ℂ` for `2 ≤ n`
and `i : Fin (n - 1)`, mapping `(e₁, e₂, h)` to `(E_{i, i+1}, E_{i+1, i}, E_{i, i} - E_{i+1, i+1})`.
-/
noncomputable def adSl2Embed {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin n) ℂ :=
  let hi1 : i.1 + 1 < n :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_right i.isLt 1)
      (Nat.sub_add_cancel (Nat.le_trans (by decide : 1 ≤ 2) hn)).le
  sl2EmbedSingle (a := (⟨i.1, Nat.lt_of_succ_lt hi1⟩ : Fin n)) (b := ⟨i.1 + 1, hi1⟩)
    (fun h ↦ Nat.ne_of_lt (Nat.lt_succ_self i.1) (congrArg Fin.val h))

/-- Definitional characterization of `adSl2Embed` in terms of `sl2EmbedSingle`. -/
theorem adSl2Embed_def {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    adSl2Embed hn i =
      sl2EmbedSingle (a := (⟨i.1, by omega⟩ : Fin n)) (b := ⟨i.1 + 1, by omega⟩)
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) :=
  (rfl)

/-- `adSl2Embed hn i` maps `E₀₁` to `E_{i, i+1}`. -/
@[simp]
theorem adSl2Embed_single_zero_one {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    adSl2Embed hn i (SpecialLinear.single 0 1 zero_ne_one 1) =
      SpecialLinear.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 := by
  rw [adSl2Embed_def, sl2EmbedSingle_single_zero_one]

/-- `adSl2Embed hn i` maps `E₁₀` to `E_{i+1, i}`. -/
@[simp]
theorem adSl2Embed_single_one_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    adSl2Embed hn i (SpecialLinear.single 1 0 one_ne_zero 1) =
      SpecialLinear.single ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 := by
  rw [adSl2Embed_def, sl2EmbedSingle_single_one_zero]

/-- `adSl2Embed hn i` maps `E₀₀ - E₁₁` to `E_{i, i} - E_{i+1, i+1}`. -/
@[simp]
theorem adSl2Embed_singleSubSingle {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    adSl2Embed hn i (SpecialLinear.singleSubSingle 0 1 1) =
      SpecialLinear.singleSubSingle ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 := by
  rw [adSl2Embed_def, sl2EmbedSingle_singleSubSingle]

/-- Value of `adSl2Embed hn i` on `slFinTwoBasis ℂ 0`. -/
theorem adSl2Embed_apply_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    adSl2Embed hn i (TauCeti.slFinTwoBasis ℂ 0) =
      SpecialLinear.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 := by simp

/-- Value of `adSl2Embed hn i` on `slFinTwoBasis ℂ 1`. -/
theorem adSl2Embed_apply_one {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    adSl2Embed hn i (TauCeti.slFinTwoBasis ℂ 1) =
      SpecialLinear.single ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 := by simp

/-- Value of `adSl2Embed hn i` on `slFinTwoBasis ℂ 2`. -/
theorem adSl2Embed_apply_two {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    adSl2Embed hn i (TauCeti.slFinTwoBasis ℂ 2) =
      SpecialLinear.singleSubSingle ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1 := by simp

/-- `adSl2Embed hn i` is injective. -/
theorem adSl2Embed_injective {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    Function.Injective (adSl2Embed hn i) := by
  rw [adSl2Embed_def]; exact sl2EmbedSingle_injective _

/-- The canonical first embedding `φ : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ sl (Fin n) ℂ` for `2 ≤ n`, sending
`(e₁, e₂, h)` to `(E₀₁, E₁₀, E₀₀ - E₁₁)`. -/
noncomputable def adSl2Embed₀ {n : ℕ} (hn : 2 ≤ n) :
    SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin n) ℂ :=
  adSl2Embed hn ⟨0, Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le Nat.one_lt_two hn)⟩

/-- Definitional unfolding of `adSl2Embed₀`. -/
theorem adSl2Embed₀_def {n : ℕ} (hn : 2 ≤ n) :
    adSl2Embed₀ hn = adSl2Embed hn ⟨0, by omega⟩ := (rfl)

/-- `adSl2Embed₀ hn` maps `E₀₁` to `E₀₁` in `sl (Fin n) ℂ`. -/
@[simp]
theorem adSl2Embed₀_single_zero_one {n : ℕ} (hn : 2 ≤ n) :
    adSl2Embed₀ hn (SpecialLinear.single 0 1 zero_ne_one 1) =
      SpecialLinear.single ⟨0, by omega⟩ ⟨1, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 :=
  adSl2Embed_single_zero_one hn ⟨0, by omega⟩

/-- `adSl2Embed₀ hn` maps `E₁₀` to `E₁₀` in `sl (Fin n) ℂ`. -/
@[simp]
theorem adSl2Embed₀_single_one_zero {n : ℕ} (hn : 2 ≤ n) :
    adSl2Embed₀ hn (SpecialLinear.single 1 0 one_ne_zero 1) =
      SpecialLinear.single ⟨1, by omega⟩ ⟨0, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 :=
  adSl2Embed_single_one_zero hn ⟨0, by omega⟩

/-- `adSl2Embed₀ hn` maps `E₀₀ - E₁₁` to `E₀₀ - E₁₁` in `sl (Fin n) ℂ`. -/
@[simp]
theorem adSl2Embed₀_singleSubSingle {n : ℕ} (hn : 2 ≤ n) :
    adSl2Embed₀ hn (SpecialLinear.singleSubSingle 0 1 1) =
      SpecialLinear.singleSubSingle ⟨0, by omega⟩ ⟨1, by omega⟩ 1 :=
  adSl2Embed_singleSubSingle hn ⟨0, by omega⟩

/-- Value of `adSl2Embed₀ hn` on `slFinTwoBasis ℂ 0`. -/
theorem adSl2Embed₀_apply_zero {n : ℕ} (hn : 2 ≤ n) :
    adSl2Embed₀ hn (TauCeti.slFinTwoBasis ℂ 0) =
      SpecialLinear.single ⟨0, by omega⟩ ⟨1, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 := by simp

/-- Value of `adSl2Embed₀ hn` on `slFinTwoBasis ℂ 1`. -/
theorem adSl2Embed₀_apply_one {n : ℕ} (hn : 2 ≤ n) :
    adSl2Embed₀ hn (TauCeti.slFinTwoBasis ℂ 1) =
      SpecialLinear.single ⟨1, by omega⟩ ⟨0, by omega⟩
        (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1 := by simp

/-- Value of `adSl2Embed₀ hn` on `slFinTwoBasis ℂ 2`. -/
theorem adSl2Embed₀_apply_two {n : ℕ} (hn : 2 ≤ n) :
    adSl2Embed₀ hn (TauCeti.slFinTwoBasis ℂ 2) =
      SpecialLinear.singleSubSingle ⟨0, by omega⟩ ⟨1, by omega⟩ 1 := by simp

/-- `adSl2Embed₀ hn` is injective. -/
theorem adSl2Embed₀_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (adSl2Embed₀ hn) :=
  adSl2Embed_injective hn ⟨0, by omega⟩

end Embeddings

/-! ### Exact Cartan Multiplicities of `ad ∘ adSl2Embed₀` -/

section CartanMultiplicities

private def slReindexEquiv {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) :
    SpecialLinear.sl m ℂ ≃ₗ⁅ℂ⁆ SpecialLinear.sl n ℂ where
  toFun A := ⟨Matrix.reindexLieEquiv e A.val, by
    rw [SpecialLinear.mem_sl_iff]
    change (∑ i : n, A.val (e.symm i) (e.symm i)) = 0
    rw [e.symm.sum_comp (fun j ↦ A.val j j)]
    exact SpecialLinear.mem_sl_iff.mp A.2⟩
  invFun B := ⟨Matrix.reindexLieEquiv e.symm B.val, by
    rw [SpecialLinear.mem_sl_iff]
    change (∑ i : m, B.val (e i) (e i)) = 0
    rw [e.sum_comp (fun j ↦ B.val j j)]
    exact SpecialLinear.mem_sl_iff.mp B.2⟩
  left_inv A := Subtype.ext <| by ext i j; simp
  right_inv B := Subtype.ext <| by ext i j; simp
  map_add' A B := Subtype.ext <| by ext i j; simp
  map_smul' c A := Subtype.ext <| by ext i j; simp
  map_lie' {A B} := Subtype.ext <| by
    simp only [SpecialLinear.sl_bracket, ← LieRing.of_associative_ring_bracket,
      ← (Matrix.reindexLieEquiv e : Matrix m m ℂ ≃ₗ⁅ℂ⁆ Matrix n n ℂ).map_lie]

private lemma slReindexEquiv_apply_val {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (A : SpecialLinear.sl m ℂ) :
    (slReindexEquiv e A).val = Matrix.reindex e e A.val :=
  (rfl)

private lemma slReindexEquiv_single {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) {a b : m} (hab : a ≠ b) (c : ℂ) :
    slReindexEquiv e (SpecialLinear.single a b hab c) =
      SpecialLinear.single (e a) (e b) (e.injective.ne hab) c := by
  apply Subtype.ext
  ext i j
  rw [slReindexEquiv_apply_val, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [SpecialLinear.val_single, Matrix.single_apply, e.eq_symm_apply]

private lemma slReindexEquiv_singleSubSingle {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (e : m ≃ n) (a b : m) (c : ℂ) :
    slReindexEquiv e (SpecialLinear.singleSubSingle a b c) =
      SpecialLinear.singleSubSingle (e a) (e b) c := by
  apply Subtype.ext
  ext i j
  rw [slReindexEquiv_apply_val, Matrix.reindex_apply, Matrix.submatrix_apply]
  simp only [SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
    e.eq_symm_apply]

private lemma finrank_eigenspace_of_basis_eigenvector {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℂ V] (b : Module.Basis ι ℂ V) (f : Module.End ℂ V)
    (ev : ι → ℤ) (hf : ∀ i : ι, f (b i) = (ev i : ℂ) • b i) (k : ℤ) :
    Module.finrank ℂ (f.eigenspace (k : ℂ)) =
      (Finset.univ.filter fun i : ι ↦ ev i = k).card := by
  rw [b.finrank_eigenspace_eq_card hf (k : ℂ), Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Int.cast_inj]

private lemma offDiag_weight_card (m : ℕ) (k : ℤ) :
    (Finset.univ.filter fun p : {p : Fin (2 + m) × Fin (2 + m) // p.1 ≠ p.2} ↦
      ((if p.1.1.1 = 0 then (1 : ℤ) else if p.1.1.1 = 1 then -1 else 0) -
        (if p.1.2.1 = 0 then (1 : ℤ) else if p.1.2.1 = 1 then -1 else 0)) = k).card =
      (if k = 2 ∨ k = -2 then 1 else 0) +
        (if k = 1 ∨ k = -1 then 2 * m else 0) +
        (if k = 0 then m * (m - 1) else 0) := by
  let w : Fin (2 + m) → ℤ := fun i ↦
    if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
  have hsub :
      (Finset.univ.filter fun p : {p : Fin (2 + m) × Fin (2 + m) // p.1 ≠ p.2} ↦
          w p.1.1 - w p.1.2 = k).card =
        (Finset.univ.filter fun p : Fin (2 + m) × Fin (2 + m) ↦
          p.1 ≠ p.2 ∧ w p.1 - w p.2 = k).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun p hp ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨p.2, hp⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p, hp.1⟩, by simpa using hp.2, rfl⟩
  rw [hsub, Finset.card_filter, Fintype.sum_prod_type]
  have hw_inl0 : w (finSumFinEquiv (.inl 0)) = 1 := by
    have hval : (finSumFinEquiv (.inl 0) : Fin (2 + m)).1 = 0 := by simp [finSumFinEquiv]
    dsimp only [w]
    rw [hval]
    rfl
  have hw_inl1 : w (finSumFinEquiv (.inl 1)) = -1 := by
    have hval : (finSumFinEquiv (.inl 1) : Fin (2 + m)).1 = 1 := by simp [finSumFinEquiv]
    dsimp only [w]
    rw [hval]
    rfl
  have hw_inr : ∀ a : Fin m, w (finSumFinEquiv (.inr a)) = 0 := fun a ↦ by
    have hval : (finSumFinEquiv (.inr a) : Fin (2 + m)).1 = 2 + a.1 := by simp [finSumFinEquiv]
    dsimp only [w]
    rw [hval]
    have h0 : 2 + a.1 ≠ 0 := by omega
    have h1 : 2 + a.1 ≠ 1 := by omega
    rw [ite_eq_right h0, ite_eq_right h1]
  have hsum_split : ∀ g : Fin (2 + m) → ℕ, (∑ i : Fin (2 + m), g i) =
      g (finSumFinEquiv (.inl 0)) + g (finSumFinEquiv (.inl 1)) +
        ∑ a : Fin m, g (finSumFinEquiv (.inr a)) := fun g ↦ by
    rw [← Equiv.sum_comp finSumFinEquiv g, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp_rw [hsum_split]
  have heq01 : finSumFinEquiv (.inl (0 : Fin 2) : Fin 2 ⊕ Fin m) ≠
      finSumFinEquiv (.inl (1 : Fin 2) : Fin 2 ⊕ Fin m) := fun h ↦
    Fin.zero_ne_one (Sum.inl.inj (finSumFinEquiv.injective h))
  have heq0r : ∀ a : Fin m, finSumFinEquiv (.inl (0 : Fin 2)) ≠ finSumFinEquiv (.inr a) :=
    fun _ h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have heq1r : ∀ a : Fin m, finSumFinEquiv (.inl (1 : Fin 2)) ≠ finSumFinEquiv (.inr a) :=
    fun _ h ↦ Sum.inl_ne_inr (finSumFinEquiv.injective h)
  have heqrr : ∀ a b : Fin m,
      (finSumFinEquiv (.inr a : Fin 2 ⊕ Fin m) ≠
        finSumFinEquiv (.inr b : Fin 2 ⊕ Fin m)) ↔ a ≠ b := fun _ _ ↦
    ⟨fun h hab ↦ h (by rw [hab]), fun h hab ↦ h (Sum.inr.inj (finSumFinEquiv.injective hab))⟩
  simp only [hw_inl0, hw_inl1, hw_inr, ne_eq, not_true_eq_false, false_and, ↓reduceIte,
    heq01, heq01.symm, heq0r, (heq0r _).symm, heq1r, (heq1r _).symm, heqrr,
    not_false_eq_true, true_and]
  have hconst : ∀ z : ℤ, (∑ _ : Fin m, if z = k then (1 : ℕ) else 0) =
      if k = z then m else 0 := fun z ↦ by simp [eq_comm (a := z)]
  have hc0 : (∑ a : Fin m, ∑ b : Fin m, if ¬ a = b ∧ (0 : ℤ) - 0 = k then 1 else 0) =
      if k = 0 then m * (m - 1) else 0 := by
    by_cases hk : k = 0
    · subst hk
      simp only [sub_self, and_true, ↓reduceIte]
      have hinner : ∀ a : Fin m, (∑ b : Fin m, if ¬ a = b then (1 : ℕ) else 0) = m - 1 :=
        fun a ↦ by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          simp only [not_true_eq_false, ↓reduceIte, zero_add]
          rw [Finset.sum_congr rfl fun b hb ↦ ite_eq_left (Finset.ne_of_mem_erase hb).symm]
          simp [Finset.card_erase_of_mem]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · simp [hk, Ne.symm hk]
  simp only [Finset.sum_add_distrib]
  rw [show (1 : ℤ) - 0 = 1 from rfl, show (-1 : ℤ) - 0 = -1 from rfl,
    show (0 : ℤ) - 1 = -1 from rfl, show (0 : ℤ) - (-1 : ℤ) = 1 from rfl,
    hconst 1, hconst (-1), hc0]
  rcases eq_or_ne k 2 with rfl | hk2
  · norm_num
  · rcases eq_or_ne k (-2) with rfl | hkn2
    · norm_num
    · rcases eq_or_ne k 1 with rfl | hk1
      · norm_num; ring
      · rcases eq_or_ne k (-1) with rfl | hkn1
        · norm_num; ring
        · rcases eq_or_ne k 0 with rfl | hk0
          · norm_num
          · simp [show (2 : ℤ) ≠ k from hk2.symm, show (-2 : ℤ) ≠ k from hkn2.symm,
              hk2, hkn2, hk1, hkn1, hk0]

/-- **Exact Cartan weight multiplicities** of the adjoint representation composed with
`adSl2Embed₀`: $d_{0} = n^2 - 4n + 5$ (written `n ^ 2 + 5 - 4 * n` to avoid truncated `ℕ`
subtraction), $d_{\pm 1} = 2n - 4$, $d_{\pm 2} = 1$, and $d_k = 0$ for $|k| > 2$. -/
theorem cartanMultRep_ad_comp_adSl2Embed₀ {n : ℕ} (hn : 2 ≤ n) (k : ℤ) :
    cartanMultRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)).comp (adSl2Embed₀ hn)) k =
      if k = 2 ∨ k = -2 then 1
      else if k = 1 ∨ k = -1 then 2 * n - 4
      else if k = 0 then n ^ 2 + 5 - 4 * n
      else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 2 := ⟨n - 2, by omega⟩
  have hr : 1 + m = m + 2 - 1 := by omega
  have hr1 : (m + 2 - 1) + 1 = 2 + m := by omega
  have hn' : m + 2 = 2 + m := by omega
  let e : Fin ((m + 2 - 1) + 1) ≃ Fin (m + 2) := finCongr (by omega)
  let b := (TauCeti.specialLinearRootBasis (m + 2 - 1) ℂ).map (slReindexEquiv e).toLinearEquiv
  let h₁ : SpecialLinear.sl (Fin (m + 2)) ℂ := adSl2Embed₀ hn (TauCeti.slFinTwoBasis ℂ 2)
  have hh₁ : h₁ = SpecialLinear.singleSubSingle ⟨0, by omega⟩ ⟨1, by omega⟩ (1 : ℂ) :=
    adSl2Embed₀_apply_two hn
  have h0_lt : 0 < m + 2 - 1 := by omega
  let i0r : Fin (m + 2 - 1) := ⟨0, h0_lt⟩
  have hh₁_coroot :
      h₁ = slReindexEquiv e (TauCeti.specialLinearCorootBasis (m + 2 - 1) ℂ i0r).val := by
    rw [hh₁, TauCeti.specialLinearCorootBasis_apply, slReindexEquiv_singleSubSingle]
    have he0 : e i0r.castSucc = ⟨0, by omega⟩ := Fin.ext rfl
    have he1 : e i0r.succ = ⟨1, by omega⟩ := Fin.ext rfl
    rw [he0, he1]
  let ev : Fin (m + 2 - 1) ⊕ {p : Fin ((m + 2 - 1) + 1) × Fin ((m + 2 - 1) + 1) // p.1 ≠ p.2} → ℤ
    | .inl _ => 0
    | .inr p =>
      (if p.1.1.1 = 0 then (1 : ℤ) else if p.1.1.1 = 1 then -1 else 0) -
        (if p.1.2.1 = 0 then (1 : ℤ) else if p.1.2.1 = 1 then -1 else 0)
  have hev : ∀ x, LieAlgebra.ad ℂ (SpecialLinear.sl (Fin (m + 2)) ℂ) h₁ (b x) =
      (ev x : ℂ) • b x := by
    intro x
    cases x with
    | inl t =>
      simp only [b, Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv,
        TauCeti.specialLinearRootBasis_inl, LieAlgebra.ad_apply, hh₁_coroot,
        ← LieEquiv.map_lie, TauCeti.lie_specialLinearCoroot_eq_zero, map_zero, ev,
        Int.cast_zero, zero_smul]
    | inr p =>
      have hdiag : (h₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ).IsDiag := by
        intro u v huv
        rw [hh₁, SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
          Matrix.single_apply]
        by_cases h0 : (0 : Fin (m + 2)) = u ∧ (0 : Fin (m + 2)) = v
        · exact absurd (h0.1.symm.trans h0.2) huv
        · by_cases h1 : (1 : Fin (m + 2)) = u ∧ (1 : Fin (m + 2)) = v
          · exact absurd (h1.1.symm.trans h1.2) huv
          · simp [h0, h1]
      have hsigned : TauCeti.specialLinearSignedRoot (m + 2 - 1) ℂ p.1.1 p.1.2 p.2 =
          SpecialLinear.single p.1.1 p.1.2 p.2
            (TauCeti.specialLinearRootSign (m + 2 - 1) ℂ p.1.1 p.1.2) :=
        Subtype.ext (by rw [TauCeti.specialLinearSignedRoot_val, SpecialLinear.val_single])
      have hb_inr : b (.inr p) =
          SpecialLinear.single (e p.1.1) (e p.1.2) (e.injective.ne p.2)
            (TauCeti.specialLinearRootSign (m + 2 - 1) ℂ p.1.1 p.1.2) := by
        simp only [b, Module.Basis.map_apply, LieEquiv.coe_toLinearEquiv,
          TauCeti.specialLinearRootBasis_inr]
        rw [hsigned, slReindexEquiv_single]
      rw [hb_inr, LieAlgebra.ad_apply, SpecialLinear.lie_single_of_isDiag hdiag]
      congr 1
      have hval_diag : ∀ u : Fin (m + 2),
          (h₁ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) u u =
            if u.1 = 0 then (1 : ℂ) else if u.1 = 1 then -1 else 0 := fun u ↦ by
        rw [hh₁, SpecialLinear.val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply,
          Matrix.single_apply]
        by_cases hu0 : u.1 = 0
        · simp [Fin.ext_iff, eq_comm, hu0]
        · by_cases hu1 : u.1 = 1
          · simp [Fin.ext_iff, eq_comm, hu1]
          · simp [Fin.ext_iff, eq_comm, hu0, hu1]
      rw [hval_diag (e p.1.1), hval_diag (e p.1.2)]
      have he1 : (e p.1.1).1 = p.1.1.1 := rfl
      have he2 : (e p.1.2).1 = p.1.2.1 := rfl
      simp only [he1, he2, ev, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_neg,
        Int.cast_zero]
  rw [cartanMultRep_def, LieHom.comp_apply]
  change Module.finrank ℂ
      ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin (m + 2)) ℂ) h₁).eigenspace (k : ℂ)) = _
  rw [finrank_eigenspace_of_basis_eigenvector b _ ev hev k]
  rw [Finset.card_filter, Fintype.sum_sum_type, ← Finset.card_filter, ← Finset.card_filter]
  let ec : Fin ((m + 2 - 1) + 1) ≃ Fin (2 + m) := finCongr hr1
  have hcard_inr :
      (Finset.univ.filter fun p : {p : Fin ((m + 2 - 1) + 1) × Fin ((m + 2 - 1) + 1) //
          p.1 ≠ p.2} ↦ ev (.inr p) = k).card =
        (Finset.univ.filter fun p : {p : Fin (2 + m) × Fin (2 + m) // p.1 ≠ p.2} ↦
          ((if p.1.1.1 = 0 then (1 : ℤ) else if p.1.1.1 = 1 then -1 else 0) -
            (if p.1.2.1 = 0 then (1 : ℤ) else if p.1.2.1 = 1 then -1 else 0)) = k).card := by
    refine Finset.card_bij (fun p _ ↦ ⟨(ec p.1.1, ec p.1.2), ec.injective.ne p.2⟩)
      (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp)
      (fun p q _ _ h ↦ Subtype.ext (Prod.ext (ec.injective (congrArg (fun z ↦ z.1.1) h))
        (ec.injective (congrArg (fun z ↦ z.1.2) h))))
      (fun q hq ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨⟨(ec.symm q.1.1, ec.symm q.1.2), ec.symm.injective.ne q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hq
    · exact Subtype.ext (by ext <;> simp)
  rw [hcard_inr, offDiag_weight_card m k]
  have hcard_inl : (Finset.univ.filter fun _ : Fin (m + 2 - 1) ↦ (0 : ℤ) = k).card =
      if k = 0 then m + 1 else 0 := by
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
      omega
    · simp [hk, Ne.symm hk]
  rw [hcard_inl]
  rcases eq_or_ne k 2 with rfl | hk2; · norm_num
  rcases eq_or_ne k (-2) with rfl | hkn2; · norm_num
  rcases eq_or_ne k 1 with rfl | hk1; · norm_num; omega
  rcases eq_or_ne k (-1) with rfl | hkn1; · norm_num; omega
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [OfNat.zero_ne_ofNat, ↓reduceIte, zero_ne_one]
    cases m with
    | zero => norm_num
    | succ m' =>
      have hgoal : (m' + 1 + 1) + (m' + 1) * (m' + 1 - 1) =
          (m' + 3) ^ 2 + 5 - 4 * (m' + 3) := by
        rw [Nat.add_sub_cancel m' 1]
        zify [show 4 * (m' + 3) ≤ (m' + 3) ^ 2 + 5 by nlinarith]; ring
      simpa [Nat.add_assoc] using hgoal
  · simp [hk2, hkn2, hk1, hkn1, hk0]

end CartanMultiplicities

/-! ### Repaired Formula  and Erratum 3 Disproof -/

section RepairedTheorem

/-- The repaired four-variable characteristic polynomial of $\mathrm{ad} \circ \phi$ on
$\mathfrak{sl}(n, \mathbb{C})$:
$z_0^{n^2 - 4n + 5} (z_0^2 - (z_1^2 + z_2 z_3))^{2n - 4} (z_0^2 - 4(z_1^2 + z_2 z_3))$.
The `ℕ`-exponent is written `n ^ 2 + 5 - 4 * n` to prevent truncated subtraction at `n = 2, 3`. -/
noncomputable def adSl2CharPolyRepaired (n : ℕ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 ^ (n ^ 2 + 5 - 4 * n) *
    (MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
      (2 * n - 4) *
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3))

/-- Definitional unfolding of `adSl2CharPolyRepaired`. -/
theorem adSl2CharPolyRepaired_def (n : ℕ) :
    adSl2CharPolyRepaired n =
      MvPolynomial.X 0 ^ (n ^ 2 + 5 - 4 * n) *
        (MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
          (2 * n - 4) *
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := (rfl)

/-- The literal printed formula for  with `n^2 - 5n + 6` (written `n ^ 2 + 6 - 5 * n`
in `ℕ`, matching `((n : ℤ) ^ 2 - 5 * n + 6).toNat` for all `n : ℕ`), which forgets the `n - 1`
Cartan basis elements of weight zero. -/
noncomputable def adSl2CharPolyPrinted (n : ℕ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 ^ (n ^ 2 + 6 - 5 * n) *
    (MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
      (2 * n - 4) *
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
      (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3))

/-- Definitional unfolding of `adSl2CharPolyPrinted`. -/
theorem adSl2CharPolyPrinted_def (n : ℕ) :
    adSl2CharPolyPrinted n =
      MvPolynomial.X 0 ^ (n ^ 2 + 6 - 5 * n) *
        (MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^
          (2 * n - 4) *
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := (rfl)

/-- **Repaired **: for `n ≥ 2`, the characteristic polynomial of the adjoint
representation of $\mathfrak{sl}(2, \mathbb{C})$ on $\mathfrak{sl}(n, \mathbb{C})$ via
`adSl2Embed₀` equals `adSl2CharPolyRepaired n`. -/
theorem charPolyRep_ad_comp_adSl2Embed₀ {n : ℕ} (hn : 2 ≤ n) :
    charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)).comp (adSl2Embed₀ hn)) =
      adSl2CharPolyRepaired n := by
  let φ := (LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)).comp (adSl2Embed₀ hn)
  have hbound : ∀ m : ℕ, 2 < m → cartanMultRep φ m = 0 := fun m hm ↦ by
    rw [cartanMultRep_ad_comp_adSl2Embed₀ hn]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [charPolyRep_eq_prod_Icc φ hbound, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.prod_pair (by decide)]
  have hm0 : cartanMultRep φ 0 = n ^ 2 + 5 - 4 * n := by
    rw [cartanMultRep_ad_comp_adSl2Embed₀ hn]; norm_num
  have hm1 : cartanMultRep φ ((1 : ℕ) : ℤ) = 2 * n - 4 := by
    rw [cartanMultRep_ad_comp_adSl2Embed₀ hn]; norm_num
  have hm2 : cartanMultRep φ ((2 : ℕ) : ℤ) = 1 := by
    rw [cartanMultRep_ad_comp_adSl2Embed₀ hn]; norm_num
  rw [hm0, hm1, hm2, adSl2CharPolyRepaired_def]
  simp only [Nat.cast_one, one_pow, map_one, one_mul, Nat.cast_ofNat, pow_one, mul_assoc]
  norm_num

/-- Determinant evaluation formula for `charPolyRep (ad ∘ adSl2Embed₀)`. -/
theorem eval_charPolyRep_ad_comp_adSl2Embed₀ {n : ℕ} (hn : 2 ≤ n) (z₀ z₁ z₂ z₃ : ℂ) :
    LinearMap.det
        (z₀ • (1 : Module.End ℂ (SpecialLinear.sl (Fin n) ℂ)) +
          z₁ • LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)
            (SpecialLinear.singleSubSingle ⟨0, by omega⟩ ⟨1, by omega⟩ 1) +
          z₂ • LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)
            (SpecialLinear.single ⟨0, by omega⟩ ⟨1, by omega⟩
              (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1) +
          z₃ • LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)
            (SpecialLinear.single ⟨1, by omega⟩ ⟨0, by omega⟩
              (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1)) =
      z₀ ^ (n ^ 2 + 5 - 4 * n) *
        (z₀ ^ 2 - (z₁ ^ 2 + z₂ * z₃)) ^ (2 * n - 4) *
        (z₀ ^ 2 - 4 * (z₁ ^ 2 + z₂ * z₃)) := by
  have hev := congrArg (MvPolynomial.eval ![z₀, z₁, z₂, z₃])
    (charPolyRep_ad_comp_adSl2Embed₀ hn)
  rw [eval_charPolyRep, adSl2CharPolyRepaired_def] at hev
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LieHom.comp_apply,
    adSl2Embed₀_apply_two, adSl2Embed₀_apply_zero, adSl2Embed₀_apply_one,
    map_mul, map_pow, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
  exact hev

/-- Counterexample at `n = 2` disproving the printed characteristic polynomial in :
evaluating at `(2, 0, 0, 0)` gives `8 ≠ 4`. -/
theorem erratum_adSl2_printed_false_two :
    charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin 2) ℂ)).comp
      (adSl2Embed₀ (le_refl 2))) ≠ adSl2CharPolyPrinted 2 := by
  intro h; have hev := congrArg (MvPolynomial.eval ![(2 : ℂ), 0, 0, 0]) h
  rw [charPolyRep_ad_comp_adSl2Embed₀ (le_refl 2), adSl2CharPolyRepaired_def,
    adSl2CharPolyPrinted_def] at hev
  simp only [map_mul, map_pow, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev; norm_num at hev

/-- Counterexample at `n = 3` disproving the printed characteristic polynomial in :
evaluating at `(2, 0, 0, 0)` gives `256 ≠ 64`. -/
theorem erratum_adSl2_printed_false_three :
    charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin 3) ℂ)).comp
      (adSl2Embed₀ (by decide : 2 ≤ 3))) ≠ adSl2CharPolyPrinted 3 := by
  intro h; have hev := congrArg (MvPolynomial.eval ![(2 : ℂ), 0, 0, 0]) h
  rw [charPolyRep_ad_comp_adSl2Embed₀ (by decide : 2 ≤ 3), adSl2CharPolyRepaired_def,
    adSl2CharPolyPrinted_def] at hev
  simp only [map_mul, map_pow, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hev; norm_num at hev

/-- **Erratum 3**: for every `n ≥ 2`, the printed characteristic polynomial `adSl2CharPolyPrinted n`
with `z₀` exponent `n^2 - 5n + 6` is strictly distinct from `charPolyRep (ad ∘ adSl2Embed₀)`,
witnessed at `(2, 0, 0, 0)` where the values are `2 ^ (n^2 - 1) ≠ 2 ^ (n^2 - n)`. -/
theorem erratum_adSl2_printed_false {n : ℕ} (hn : 2 ≤ n) :
    charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)).comp (adSl2Embed₀ hn)) ≠
      adSl2CharPolyPrinted n := by
  intro h
  have hev := congrArg (MvPolynomial.eval ![(2 : ℂ), 0, 0, 0]) h
  rw [charPolyRep_ad_comp_adSl2Embed₀ hn, adSl2CharPolyRepaired_def,
    adSl2CharPolyPrinted_def] at hev
  simp only [map_mul, map_pow, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, add_zero, sub_zero] at hev
  have hpow : ∀ e : ℕ,
      (2 : ℂ) ^ e * ((2 : ℂ) ^ 2) ^ (2 * n - 4) * (2 : ℂ) ^ 2 =
        ((2 ^ (e + 2 * (2 * n - 4) + 2) : ℕ) : ℂ) := fun e ↦ by
    rw [← pow_mul, ← pow_add, ← pow_add]; push_cast; rfl
  have hexp1 : (n ^ 2 + 5 - 4 * n) + 2 * (2 * n - 4) + 2 = n ^ 2 - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : (m + 2) ^ 2 + 5 - 4 * (m + 2) = m ^ 2 + 1 := by
      zify [show 4 * (m + 2) ≤ (m + 2) ^ 2 + 5 by nlinarith]; ring
    have h3 : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
      zify [show 1 ≤ (m + 2) ^ 2 by nlinarith]; ring
    rw [h1, h3]; omega
  have hexp2 : (n ^ 2 + 6 - 5 * n) + 2 * (2 * n - 4) + 2 = n ^ 2 - n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    cases m with
    | zero => norm_num
    | succ k =>
      have h1 : (k + 1 + 2) ^ 2 + 6 - 5 * (k + 1 + 2) = k ^ 2 + k := by
        zify [show 5 * (k + 1 + 2) ≤ (k + 1 + 2) ^ 2 + 6 by nlinarith]; ring
      have h3 : (k + 1 + 2) ^ 2 - (k + 1 + 2) = k ^ 2 + 5 * k + 6 := by
        zify [show k + 1 + 2 ≤ (k + 1 + 2) ^ 2 by nlinarith]; ring
      rw [h1, h3]; omega
  rw [hpow, hpow, hexp1, hexp2, Nat.cast_inj] at hev
  have hinj := Nat.pow_right_injective (by decide : 1 < 2) hev
  have hlt : n ^ 2 - n < n ^ 2 - 1 := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : (m + 2) ^ 2 - (m + 2) = m ^ 2 + 3 * m + 2 := by
      zify [show m + 2 ≤ (m + 2) ^ 2 by nlinarith]; ring
    have h2 : (m + 2) ^ 2 - 1 = m ^ 2 + 4 * m + 3 := by
      zify [show 1 ≤ (m + 2) ^ 2 by nlinarith]; ring
    omega
  omega

end RepairedTheorem

/-! ### Corollary  and Automorphism / Weyl Invariance -/

section WeylAndCorollary

/-- **General automorphism invariance of the adjoint characteristic polynomial**: for any
finite-dimensional complex Lie algebra `L`, any embedding `φ : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ L`, and any
Lie algebra automorphism `τ : L ≃ₗ⁅ℂ⁆ L`, composing `φ` with `τ` leaves the adjoint characteristic
polynomial invariant. -/
theorem charPolyRep_ad_comp_lieEquiv {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ L) (τ : L ≃ₗ⁅ℂ⁆ L) :
    charPolyRep ((LieAlgebra.ad ℂ L).comp ((τ : L →ₗ⁅ℂ⁆ L).comp φ)) =
      charPolyRep ((LieAlgebra.ad ℂ L).comp φ) := by
  refine (charPolyRep_congr τ.toLinearEquiv fun x v ↦ ?_).symm
  simp only [LieHom.comp_apply, LieEquiv.coe_toLinearEquiv, LieEquiv.coe_toLieHom,
    LieAlgebra.ad_apply, LieEquiv.map_lie]

/-- **Weyl-automorphism invariance of the adjoint characteristic polynomial**: for any `sl₂` triple
`t : IsSl2Triple h e f` in a finite-dimensional complex Lie algebra `L` whose raising and lowering
elements act locally nilpotently, composing `φ : sl (Fin 2) ℂ →ₗ⁅ℂ⁆ L` with the Weyl
automorphism `TauCeti.weylAut t he hf` leaves the adjoint characteristic polynomial invariant. -/
theorem charPolyRep_ad_comp_weylAut {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra ℚ L] [FiniteDimensional ℂ L] {h e f : L} (t : IsSl2Triple h e f)
    (he : ∀ y : L, ∃ k : ℕ, ((LieAlgebra.ad ℂ L e) ^ k) y = 0)
    (hf : ∀ y : L, ∃ k : ℕ, ((LieAlgebra.ad ℂ L f) ^ k) y = 0)
    (φ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ L) :
    charPolyRep ((LieAlgebra.ad ℂ L).comp
      (((TauCeti.weylAut (K := ℂ) t he hf : L ≃ₗ⁅ℂ⁆ L) : L →ₗ⁅ℂ⁆ L).comp φ)) =
      charPolyRep ((LieAlgebra.ad ℂ L).comp φ) :=
  charPolyRep_ad_comp_lieEquiv φ (TauCeti.weylAut (K := ℂ) t he hf)

/-- The permutation matrix of `σ : Equiv.Perm n` inside `GL n ℂ`, built from
`Matrix.permMatrixHom ℂ σ` using `Matrix.det_permutation`. -/
noncomputable def permMatrixGL {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    Matrix.GeneralLinearGroup n ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.permMatrixHom (R := ℂ) σ) (by
    rw [Matrix.permMatrixHom_apply, Matrix.det_permutation]
    exact Int.cast_ne_zero.mpr (Units.ne_zero _))

/-- The underlying matrix of `permMatrixGL σ` is `Matrix.permMatrixHom ℂ σ` (`σ⁻¹.permMatrix ℂ`). -/
theorem permMatrixGL_coe {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (permMatrixGL σ : Matrix n n ℂ) = Matrix.permMatrixHom (R := ℂ) σ :=
  (rfl)

/-- The underlying matrix of `(permMatrixGL σ)⁻¹` is `Matrix.permMatrixHom ℂ σ⁻¹`. -/
theorem permMatrixGL_inv_coe {n : Type*} [Fintype n] [DecidableEq n] (σ : Equiv.Perm n) :
    (↑((permMatrixGL σ)⁻¹ : Matrix.GeneralLinearGroup n ℂ) : Matrix n n ℂ) =
      Matrix.permMatrixHom (R := ℂ) σ⁻¹ := by
  let P := permMatrixGL σ
  let Q : Matrix n n ℂ := Matrix.permMatrixHom (R := ℂ) σ⁻¹
  have hQP : Q * (P : Matrix n n ℂ) = 1 := by
    change Matrix.permMatrixHom (R := ℂ) σ⁻¹ * Matrix.permMatrixHom (R := ℂ) σ = 1
    rw [← (Matrix.permMatrixHom (R := ℂ)).map_mul, inv_mul_cancel, map_one]
  calc (↑(P⁻¹ : Matrix.GeneralLinearGroup n ℂ) : Matrix n n ℂ)
      = (Q * (P : Matrix n n ℂ)) * (↑(P⁻¹ : Matrix.GeneralLinearGroup n ℂ) : Matrix n n ℂ) := by
          rw [hQP, Matrix.one_mul]
    _ = Q := by
          rw [Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.mul_one]

/-- `permMatrixGL 1 = 1`. -/
@[simp]
theorem permMatrixGL_one {n : Type*} [Fintype n] [DecidableEq n] :
    permMatrixGL (1 : Equiv.Perm n) = 1 :=
  Units.ext (Matrix.permMatrixHom (R := ℂ)).map_one

/-- `permMatrixGL` is multiplicative: `permMatrixGL (σ * τ) = permMatrixGL σ * permMatrixGL τ`. -/
@[simp]
theorem permMatrixGL_mul {n : Type*} [Fintype n] [DecidableEq n] (σ τ : Equiv.Perm n) :
    permMatrixGL (σ * τ) = permMatrixGL σ * permMatrixGL τ :=
  Units.ext ((Matrix.permMatrixHom (R := ℂ)).map_mul σ τ)

private lemma conjMatrixLieEquiv_permMatrixGL_val {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (A : SpecialLinear.sl n ℂ) :
    (conjMatrixLieEquiv (permMatrixGL σ) A).val = A.val.submatrix σ.symm σ.symm := by
  rw [conjMatrixLieEquiv_apply_val, permMatrixGL_coe, permMatrixGL_inv_coe,
    Matrix.permMatrixHom_apply, Matrix.permMatrixHom_apply, inv_inv,
    Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- Conjugating an off-diagonal matrix unit `E_{a, b}` by `permMatrixGL σ` yields `E_{σ a, σ b}`.
-/
theorem conjMatrixLieEquiv_permMatrixGL_single {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) {a b : n} (hab : a ≠ b) (c : ℂ) :
    conjMatrixLieEquiv (permMatrixGL σ) (SpecialLinear.single a b hab c) =
      SpecialLinear.single (σ a) (σ b) (σ.injective.ne hab) c := by
  apply Subtype.ext
  rw [conjMatrixLieEquiv_permMatrixGL_val]
  ext x y
  simp only [Matrix.submatrix_apply, SpecialLinear.val_single, Matrix.single_apply,
    σ.eq_symm_apply]

/-- Conjugating a diagonal difference `E_{a, a} - E_{b, b}` by `permMatrixGL σ` yields
`E_{σ a, σ a} - E_{σ b, σ b}`. -/
theorem conjMatrixLieEquiv_permMatrixGL_singleSubSingle {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (a b : n) (c : ℂ) :
    conjMatrixLieEquiv (permMatrixGL σ) (SpecialLinear.singleSubSingle a b c) =
      SpecialLinear.singleSubSingle (σ a) (σ b) c := by
  apply Subtype.ext
  rw [conjMatrixLieEquiv_permMatrixGL_val]
  ext x y
  simp only [Matrix.submatrix_apply, SpecialLinear.val_singleSubSingle, Matrix.sub_apply,
    Matrix.single_apply, σ.eq_symm_apply]

/-- Conjugation by the permutation matrix `permMatrixGL σ` for
`σ = Equiv.swap 0 i * Equiv.swap 1 (i + 1)` intertwines `adSl2Embed₀ hn` and `adSl2Embed hn i`. -/
theorem conjMatrixLieEquiv_permMatrixGL_comp_adSl2Embed₀ {n : ℕ} (hn : 2 ≤ n)
    (i : Fin (n - 1)) :
    let σ : Equiv.Perm (Fin n) :=
      Equiv.swap ⟨0, by omega⟩ ⟨i.1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨i.1 + 1, by omega⟩
    (conjMatrixLieEquiv (permMatrixGL σ) :
        SpecialLinear.sl (Fin n) ℂ →ₗ⁅ℂ⁆ SpecialLinear.sl (Fin n) ℂ).comp (adSl2Embed₀ hn) =
      adSl2Embed hn i := by
  intro σ
  have hσ0 : σ ⟨0, by omega⟩ = ⟨i.1, by omega⟩ := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    have h0b : (⟨0, by omega⟩ : Fin n) ≠ ⟨i.1 + 1, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    dsimp [σ]; rw [Equiv.swap_apply_of_ne_of_ne h01 h0b, Equiv.swap_apply_left]
  have hσ1 : σ ⟨1, by omega⟩ = ⟨i.1 + 1, by omega⟩ := by
    have hb0 : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    have hba : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ ⟨i.1, by omega⟩ := by
      intro h; simp only [Fin.ext_iff] at h; omega
    dsimp [σ]; rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hb0 hba]
  ext : 1
  · simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, adSl2Embed₀_single_zero_one,
      conjMatrixLieEquiv_permMatrixGL_single, adSl2Embed_single_zero_one]
    apply Subtype.ext; ext a b; simp [SpecialLinear.val_single, hσ0, hσ1]
  · simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, adSl2Embed₀_single_one_zero,
      conjMatrixLieEquiv_permMatrixGL_single, adSl2Embed_single_one_zero]
    apply Subtype.ext; ext a b; simp [SpecialLinear.val_single, hσ0, hσ1]

/-- **Corollary **: for every `2 ≤ n` and `i : Fin (n - 1)`, the `i`-th adjacent
simple-root embedding `adSl2Embed hn i` yields the exact same adjoint characteristic polynomial
`adSl2CharPolyRepaired n`. -/
theorem charPolyRep_ad_comp_adSl2Embed {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1)) :
    charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)).comp (adSl2Embed hn i)) =
      adSl2CharPolyRepaired n := by
  let σ : Equiv.Perm (Fin n) :=
    Equiv.swap ⟨0, by omega⟩ ⟨i.1, by omega⟩ * Equiv.swap ⟨1, by omega⟩ ⟨i.1 + 1, by omega⟩
  rw [← conjMatrixLieEquiv_permMatrixGL_comp_adSl2Embed₀ hn i,
    charPolyRep_ad_comp_lieEquiv (adSl2Embed₀ hn) (conjMatrixLieEquiv (permMatrixGL σ)),
    charPolyRep_ad_comp_adSl2Embed₀ hn]

/-- Determinant evaluation formula for Corollary  along `adSl2Embed hn i`. -/
theorem eval_charPolyRep_ad_comp_adSl2Embed {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (z₀ z₁ z₂ z₃ : ℂ) :
    LinearMap.det
        (z₀ • (1 : Module.End ℂ (SpecialLinear.sl (Fin n) ℂ)) +
          z₁ • LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)
            (SpecialLinear.singleSubSingle ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ 1) +
          z₂ • LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)
            (SpecialLinear.single ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩
              (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1) +
          z₃ • LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)
            (SpecialLinear.single ⟨i.1 + 1, by omega⟩ ⟨i.1, by omega⟩
              (fun h ↦ by simp only [Fin.ext_iff] at h; omega) 1)) =
      z₀ ^ (n ^ 2 + 5 - 4 * n) *
        (z₀ ^ 2 - (z₁ ^ 2 + z₂ * z₃)) ^ (2 * n - 4) *
        (z₀ ^ 2 - 4 * (z₁ ^ 2 + z₂ * z₃)) := by
  have hev := congrArg (MvPolynomial.eval ![z₀, z₁, z₂, z₃])
    (charPolyRep_ad_comp_adSl2Embed hn i)
  rw [eval_charPolyRep, adSl2CharPolyRepaired_def] at hev
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, LieHom.comp_apply,
    adSl2Embed_apply_two, adSl2Embed_apply_zero, adSl2Embed_apply_one,
    map_mul, map_pow, map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
  exact hev

/-- Equality of evaluated four-variable characteristic polynomials
$f_i(z_0, z_1, z_2, z_3) = f_{\mathrm{ad} \circ \phi}(z_0, z_1, z_2, z_3)$. -/
theorem eval_charPolyRep_ad_comp_adSl2Embed_eq {n : ℕ} (hn : 2 ≤ n) (i : Fin (n - 1))
    (z₀ z₁ z₂ z₃ : ℂ) :
    MvPolynomial.eval ![z₀, z₁, z₂, z₃]
        (charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)).comp
          (adSl2Embed hn i))) =
      MvPolynomial.eval ![z₀, z₁, z₂, z₃]
        (charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin n) ℂ)).comp
          (adSl2Embed₀ hn))) := by
  rw [charPolyRep_ad_comp_adSl2Embed hn i, charPolyRep_ad_comp_adSl2Embed₀ hn]

end WeylAndCorollary

/-! ### Non-Vacuity Benchmarks (`n = 2` and `n = 3`) -/

section Benchmarks

/-- **Intended-domain non-vacuity benchmark at `n = 2`**: verifies
$\dim \mathfrak{sl}(2, \mathbb{C}) = 3$, equality
`adSl2CharPolyRepaired 2 = sl2IrredPoly 2 = charPoly ℂ (TauCeti.Sl2Std ℂ 2)`,
Cartan multiplicities `(1, 0, 1, 0)`, and evaluation at `(2, 0, 0, 0)` giving `8 ≠ 4` (against
the degree-`2` printed polynomial). -/
theorem charPolyRep_ad_comp_adSl2Embed₀_two_benchmark :
    let hn : 2 ≤ 2 := le_refl 2
    let φ := (LieAlgebra.ad ℂ (SpecialLinear.sl (Fin 2) ℂ)).comp (adSl2Embed₀ hn)
    Module.finrank ℂ (SpecialLinear.sl (Fin 2) ℂ) = 3 ∧
      adSl2CharPolyRepaired 2 = sl2IrredPoly 2 ∧
      charPolyRep φ = charPoly ℂ (TauCeti.Sl2Std ℂ 2) ∧
      adSl2CharPolyPrinted 2 =
        MvPolynomial.X 0 ^ 2 -
          MvPolynomial.C 4 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3) ∧
      (cartanMultRep φ 0 = 1 ∧ cartanMultRep φ 1 = 0 ∧
        cartanMultRep φ 2 = 1 ∧ cartanMultRep φ 3 = 0) ∧
      MvPolynomial.eval ![(2 : ℂ), 0, 0, 0] (charPolyRep φ) = 8 ∧
      MvPolynomial.eval ![(2 : ℂ), 0, 0, 0] (adSl2CharPolyPrinted 2) = 4 := by
  intro hn φ
  have hdim : Module.finrank ℂ (SpecialLinear.sl (Fin 2) ℂ) = 3 := by
    rw [TauCeti.finrank_sl, Fintype.card_fin]; norm_num
  have hrep2 : adSl2CharPolyRepaired 2 = sl2IrredPoly 2 := by
    rw [adSl2CharPolyRepaired_def, sl2IrredPoly_of_dvd_two (by decide : 2 ∣ 2)]; norm_num
  have hcp : charPolyRep φ = charPoly ℂ (TauCeti.Sl2Std ℂ 2) := by
    dsimp only [φ]; rw [charPolyRep_ad_comp_adSl2Embed₀ hn, hrep2, charPoly_sl2Std]
  have hpr : adSl2CharPolyPrinted 2 =
      MvPolynomial.X 0 ^ 2 -
        MvPolynomial.C 4 * (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3) := by
    rw [adSl2CharPolyPrinted_def]; norm_num
  have hcm : ∀ k : ℤ, cartanMultRep φ k =
      if k = 2 ∨ k = -2 then 1 else if k = 1 ∨ k = -1 then 0 else if k = 0 then 1 else 0 :=
    fun k ↦ by dsimp only [φ]; rw [cartanMultRep_ad_comp_adSl2Embed₀ hn]; rfl
  refine ⟨hdim, hrep2, hcp, hpr,
    ⟨by rw [hcm]; norm_num, by rw [hcm]; norm_num, by rw [hcm]; norm_num, by rw [hcm]; norm_num⟩,
    ?_, ?_⟩
  · rw [hcp, charPoly_sl2Std, ← hrep2, adSl2CharPolyRepaired_def]; norm_num
  · rw [hpr]; norm_num

/-- **Intended-domain non-vacuity benchmark at `n = 3`**: verifies
$\dim \mathfrak{sl}(3, \mathbb{C}) = 8$, the repaired characteristic polynomial
`X₀² (X₀² - (X₁² + X₂ X₃))² (X₀² - 4(X₁² + X₂ X₃))`, the degree-`6` printed polynomial, Cartan
multiplicities `(2, 2, 1, 0)`, evaluation at `(2, 0, 0, 0)` giving `256 ≠ 64`, and equality of
the two adjacent simple-root embeddings `i = 0, 1`. -/
theorem charPolyRep_ad_comp_adSl2Embed₀_three_benchmark :
    let hn : 2 ≤ 3 := by decide
    let φ := (LieAlgebra.ad ℂ (SpecialLinear.sl (Fin 3) ℂ)).comp (adSl2Embed₀ hn)
    Module.finrank ℂ (SpecialLinear.sl (Fin 3) ℂ) = 8 ∧
      adSl2CharPolyRepaired 3 =
        MvPolynomial.X 0 ^ 2 *
          (MvPolynomial.X 0 ^ 2 -
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ 2 *
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ∧
      adSl2CharPolyPrinted 3 =
        (MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ 2 *
          (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
            (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ∧
      (cartanMultRep φ 0 = 2 ∧ cartanMultRep φ 1 = 2 ∧
        cartanMultRep φ 2 = 1 ∧ cartanMultRep φ 3 = 0) ∧
      MvPolynomial.eval ![(2 : ℂ), 0, 0, 0] (charPolyRep φ) = 256 ∧
      MvPolynomial.eval ![(2 : ℂ), 0, 0, 0] (adSl2CharPolyPrinted 3) = 64 ∧
      charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin 3) ℂ)).comp (adSl2Embed hn 0)) =
        charPolyRep ((LieAlgebra.ad ℂ (SpecialLinear.sl (Fin 3) ℂ)).comp (adSl2Embed hn 1)) := by
  intro hn φ
  have hdim : Module.finrank ℂ (SpecialLinear.sl (Fin 3) ℂ) = 8 := by
    rw [TauCeti.finrank_sl, Fintype.card_fin]; norm_num
  have hrep3 : adSl2CharPolyRepaired 3 =
      MvPolynomial.X 0 ^ 2 *
        (MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ 2 *
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
    rw [adSl2CharPolyRepaired_def]; norm_num
  have hpr3 : adSl2CharPolyPrinted 3 =
      (MvPolynomial.X 0 ^ 2 - (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) ^ 2 *
        (MvPolynomial.X 0 ^ 2 - MvPolynomial.C 4 *
          (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 * MvPolynomial.X 3)) := by
    rw [adSl2CharPolyPrinted_def]; norm_num
  have hcm : ∀ k : ℤ, cartanMultRep φ k =
      if k = 2 ∨ k = -2 then 1 else if k = 1 ∨ k = -1 then 2 else if k = 0 then 2 else 0 :=
    fun k ↦ by dsimp only [φ]; rw [cartanMultRep_ad_comp_adSl2Embed₀ hn]; rfl
  refine ⟨hdim, hrep3, hpr3,
    ⟨by rw [hcm]; norm_num, by rw [hcm]; norm_num, by rw [hcm]; norm_num, by rw [hcm]; norm_num⟩,
    ?_, ?_, ?_⟩
  · dsimp only [φ]; rw [charPolyRep_ad_comp_adSl2Embed₀ hn, hrep3]; norm_num
  · rw [hpr3]; norm_num
  · rw [charPolyRep_ad_comp_adSl2Embed hn 0, charPolyRep_ad_comp_adSl2Embed hn 1]

end Benchmarks

end LieAlgebra.Sl2Charpoly
