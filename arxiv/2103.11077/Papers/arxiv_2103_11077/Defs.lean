module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $2\times 2$ Matrices Modulo $n$", arXiv:2103.11077 (v1),
   https://arxiv.org/abs/2103.11077. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Definitions for $2 \times 2$ Matrix Permanents Modulo $n$

Core definitions and elementary equivalences for counting $2 \times 2$ matrices and invertible
$2 \times 2$ matrices over $\mathbb{Z}/n\mathbb{Z}$ with prescribed permanent.

## Main declarations

* `Papers.arxiv_2103_11077.permanent_fin_two`: explicit formula `ad + bc` for the permanent of a
  $2 \times 2$ matrix over a commutative semiring.
* `Papers.arxiv_2103_11077.matDetSet`: the set $D_n(x)$ of $2 \times 2$ matrices over
  $\mathbb{Z}/n\mathbb{Z}$ with determinant congruent to $x \pmod{n}$.
* `Papers.arxiv_2103_11077.matPermSet`: the set $F_n(x)$ of $2 \times 2$ matrices over
  $\mathbb{Z}/n\mathbb{Z}$ with permanent congruent to $x \pmod{n}$.
* `Papers.arxiv_2103_11077.matPermSetEquivDetSet`: explicit bijection between $F_n(x)$ and
  $D_n(x)$ obtained by negating the $(0, 1)$-entry.
* `Papers.arxiv_2103_11077.glPermSet`: the set $G_n(x)$ of matrices in
  $\mathrm{GL}_2(\mathbb{Z}/n\mathbb{Z})$ with permanent congruent to $x \pmod{n}$.
* `Papers.arxiv_2103_11077.g`: the counting function $g_n(x) = |G_n(x)|$.
* `Papers.arxiv_2103_11077.glReductionHom`: the reduction homomorphism
  $\psi : \mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$.

## Source correspondence

* Section 1 (``), Definition of $2 \times 2$ permanent (`main.tex:191-200`),
  definitions of $D_n(x)$, $F_n(x)$, $G_n(x)$, $g_n(x)$ (`main.tex:206-235`), bijection
  $F_n(x) \simeq D_n(x)$ (`main.tex:212-218`), and reduction homomorphism $\psi$
  (`main.tex:241-244`) for `arXiv:2103.11077v1`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for global conventions and errata.
-/

public section

namespace Papers.arxiv_2103_11077

/-- The permanent of a $2 \times 2$ matrix over a commutative semiring is `A 0 0 * A 1 1 +
A 0 1 * A 1 0`. -/
@[scoped simp]
theorem permanent_fin_two {R : Type*} [CommSemiring R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.permanent A = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [Matrix.permanent]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide), Fin.prod_univ_two, Fin.prod_univ_two]
  simp [mul_comm]

/-- Negating the top-right entry of a $2 \times 2$ matrix swaps its permanent and determinant. -/
def negCol1 {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  fun i j ↦ if i = 0 ∧ j = 1 then -A i j else A i j

/-- Definitional unfolding of `negCol1`. -/
theorem negCol1_def {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) :
    negCol1 A = fun i j ↦ if i = 0 ∧ j = 1 then -A i j else A i j := by
  unfold negCol1; rfl

@[simp]
theorem negCol1_apply_zero_zero {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) :
    negCol1 A 0 0 = A 0 0 := by
  simp [negCol1]

@[simp]
theorem negCol1_apply_zero_one {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) :
    negCol1 A 0 1 = -A 0 1 := by
  simp [negCol1]

@[simp]
theorem negCol1_apply_one_zero {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) :
    negCol1 A 1 0 = A 1 0 := by
  simp [negCol1]

@[simp]
theorem negCol1_apply_one_one {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) :
    negCol1 A 1 1 = A 1 1 := by
  simp [negCol1]

@[simp]
theorem negCol1_negCol1 {R : Type*} [InvolutiveNeg R] (A : Matrix (Fin 2) (Fin 2) R) :
    negCol1 (negCol1 A) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem permanent_negCol1 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.permanent (negCol1 A) = Matrix.det A := by
  rw [permanent_fin_two, Matrix.det_fin_two]
  simp [sub_eq_add_neg]

@[simp]
theorem det_negCol1 {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.det (negCol1 A) = Matrix.permanent A := by
  rw [Matrix.det_fin_two, permanent_fin_two]
  simp

/-- The involution on $2 \times 2$ matrices over an additive group that negates the $(0, 1)$
entry. -/
def negCol1Equiv (R : Type*) [InvolutiveNeg R] :
    Matrix (Fin 2) (Fin 2) R ≃ Matrix (Fin 2) (Fin 2) R where
  toFun := negCol1
  invFun := negCol1
  left_inv := negCol1_negCol1
  right_inv := negCol1_negCol1

@[simp]
theorem negCol1Equiv_apply {R : Type*} [InvolutiveNeg R] (A : Matrix (Fin 2) (Fin 2) R) :
    negCol1Equiv R A = negCol1 A := by
  unfold negCol1Equiv; rfl

@[simp]
theorem negCol1Equiv_symm {R : Type*} [InvolutiveNeg R] :
    (negCol1Equiv R).symm = negCol1Equiv R := by
  unfold negCol1Equiv; rfl

/-- The set $D_n(x)$ of $2 \times 2$ matrices over $\mathbb{Z}/n\mathbb{Z}$ whose determinant
equals the residue of $x$ modulo $n$. -/
def matDetSet (n : ℕ) (x : ℤ) : Set (Matrix (Fin 2) (Fin 2) (ZMod n)) :=
  { A | Matrix.det A = (x : ZMod n) }

/-- Definitional unfolding of `matDetSet`. -/
theorem matDetSet_def (n : ℕ) (x : ℤ) :
    matDetSet n x = { A | Matrix.det A = (x : ZMod n) } := by
  unfold matDetSet; rfl

@[simp]
theorem mem_matDetSet_iff {n : ℕ} {x : ℤ} {A : Matrix (Fin 2) (Fin 2) (ZMod n)} :
    A ∈ matDetSet n x ↔ Matrix.det A = (x : ZMod n) := by
  unfold matDetSet; rfl

/-- The set $F_n(x)$ of $2 \times 2$ matrices over $\mathbb{Z}/n\mathbb{Z}$ whose permanent
equals the residue of $x$ modulo $n$. -/
def matPermSet (n : ℕ) (x : ℤ) : Set (Matrix (Fin 2) (Fin 2) (ZMod n)) :=
  { A | Matrix.permanent A = (x : ZMod n) }

/-- Definitional unfolding of `matPermSet`. -/
theorem matPermSet_def (n : ℕ) (x : ℤ) :
    matPermSet n x = { A | Matrix.permanent A = (x : ZMod n) } := by
  unfold matPermSet; rfl

@[simp]
theorem mem_matPermSet_iff {n : ℕ} {x : ℤ} {A : Matrix (Fin 2) (Fin 2) (ZMod n)} :
    A ∈ matPermSet n x ↔ Matrix.permanent A = (x : ZMod n) := by
  unfold matPermSet; rfl

/-- `matPermSet n x` depends only on the residue of `x` modulo `n`. -/
theorem matPermSet_eq_of_intCast_eq {n : ℕ} {x y : ℤ} (h : (x : ZMod n) = (y : ZMod n)) :
    matPermSet n x = matPermSet n y := by
  ext A
  simp [h]

/-- Negating the $(0, 1)$-entry induces a bijection between $F_n(x)$ and $D_n(x)$. -/
def matPermSetEquivDetSet (n : ℕ) (x : ℤ) : matPermSet n x ≃ matDetSet n x where
  toFun A := ⟨negCol1 A.1, by
    rw [mem_matDetSet_iff, det_negCol1]
    exact mem_matPermSet_iff.mp A.2⟩
  invFun A := ⟨negCol1 A.1, by
    rw [mem_matPermSet_iff, permanent_negCol1]
    exact mem_matDetSet_iff.mp A.2⟩
  left_inv A := Subtype.ext (negCol1_negCol1 A.1)
  right_inv A := Subtype.ext (negCol1_negCol1 A.1)

@[simp]
theorem matPermSetEquivDetSet_apply_val (n : ℕ) (x : ℤ) (A : matPermSet n x) :
    (matPermSetEquivDetSet n x A : Matrix (Fin 2) (Fin 2) (ZMod n)) = negCol1 A.1 := by
  unfold matPermSetEquivDetSet; rfl

@[simp]
theorem matPermSetEquivDetSet_symm_apply_val (n : ℕ) (x : ℤ) (A : matDetSet n x) :
    ((matPermSetEquivDetSet n x).symm A : Matrix (Fin 2) (Fin 2) (ZMod n)) = negCol1 A.1 := by
  unfold matPermSetEquivDetSet; rfl

/-- For every $n$ and $x$, the sets $F_n(x)$ and $D_n(x)$ have the same cardinality. -/
theorem card_matPermSet_eq_card_matDetSet (n : ℕ) (x : ℤ) :
    Nat.card (matPermSet n x) = Nat.card (matDetSet n x) :=
  Nat.card_congr (matPermSetEquivDetSet n x)

/-- The set $G_n(x)$ of invertible $2 \times 2$ matrices over $\mathbb{Z}/n\mathbb{Z}$ whose
permanent equals the residue of $x$ modulo $n$. -/
def glPermSet (n : ℕ) (x : ℤ) : Set (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) :=
  { A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) |
      Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n)) = (x : ZMod n) }

/-- Definitional unfolding of `glPermSet`. -/
theorem glPermSet_def (n : ℕ) (x : ℤ) :
    glPermSet n x =
      { A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) |
          Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n)) = (x : ZMod n) } := by
  unfold glPermSet; rfl

@[simp]
theorem mem_glPermSet_iff {n : ℕ} {x : ℤ} {A : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)} :
    A ∈ glPermSet n x ↔ Matrix.permanent (A : Matrix (Fin 2) (Fin 2) (ZMod n)) = (x : ZMod n) := by
  unfold glPermSet; rfl

/-- `glPermSet n x` depends only on the residue of `x` modulo `n`. -/
theorem glPermSet_eq_of_intCast_eq {n : ℕ} {x y : ℤ} (h : (x : ZMod n) = (y : ZMod n)) :
    glPermSet n x = glPermSet n y := by
  ext A
  simp [h]

/-- The counting function $g_n(x) = |G_n(x)|$, the number of matrices in
$\mathrm{GL}_2(\mathbb{Z}/n\mathbb{Z})$ with permanent congruent to $x \pmod{n}$. -/
noncomputable def g (n : ℕ) (x : ℤ) : ℕ :=
  Nat.card (glPermSet n x)

/-- Definitional unfolding of `g`. -/
theorem g_def (n : ℕ) (x : ℤ) : g n x = Nat.card (glPermSet n x) := by
  unfold g; rfl

/-- Whenever `glPermSet n x` has a `Fintype` instance, `g n x` equals
`Fintype.card (glPermSet n x)`. -/
theorem g_eq_fintypeCard (n : ℕ) (x : ℤ) [Fintype (glPermSet n x)] :
    g n x = Fintype.card (glPermSet n x) := by
  rw [g_def, Nat.card_eq_fintype_card]

/-- `g n x` depends only on the residue of `x` modulo `n`. -/
theorem g_eq_of_intCast_eq {n : ℕ} {x y : ℤ} (h : (x : ZMod n) = (y : ZMod n)) :
    g n x = g n y := by
  rw [g_def, g_def, glPermSet_eq_of_intCast_eq h]

/-- `g n (x % n) = g n x` for every `n` and `x`. -/
@[simp]
theorem g_emod (n : ℕ) (x : ℤ) : g n (x % (n : ℤ)) = g n x :=
  g_eq_of_intCast_eq (ZMod.intCast_mod x n)

/-- For $n = 1$, $\mathbb{Z}/1\mathbb{Z}$ is the zero ring and $g_1(x) = 1$ for every $x$. -/
@[simp]
theorem g_one (x : ℤ) : g 1 x = 1 := by
  rw [g_def]
  have hsub : Subsingleton (glPermSet 1 x) :=
    ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  have hne : Nonempty (glPermSet 1 x) :=
    ⟨⟨1, by rw [mem_glPermSet_iff]; exact Subsingleton.elim _ _⟩⟩
  exact Nat.card_unique

/-- The natural reduction homomorphism
$\psi : \mathrm{GL}_2(\mathbb{Z}/p^k\mathbb{Z}) \to \mathrm{GL}_2(\mathbb{Z}/p\mathbb{Z})$
induced by entrywise reduction modulo $p$. -/
def glReductionHom (p k : ℕ) (hk : 0 < k) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k)) →*
      Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))

/-- Definitional unfolding of `glReductionHom`. -/
theorem glReductionHom_def (p k : ℕ) (hk : 0 < k) :
    glReductionHom p k hk =
      Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p)) := by
  unfold glReductionHom; rfl

@[simp]
theorem glReductionHom_apply_entry (p k : ℕ) (hk : 0 < k)
    (A : Matrix.GeneralLinearGroup (Fin 2) (ZMod (p ^ k))) (i j : Fin 2) :
    glReductionHom p k hk A i j = ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) (A i j) := by
  unfold glReductionHom; rfl

end Papers.arxiv_2103_11077
