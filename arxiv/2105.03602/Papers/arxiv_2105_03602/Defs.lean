module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bohra, A. Satyanarayana Reddy,
   "Permanents of $3\times3$ Invertible Matrices Modulo $n$", arXiv:2105.03602 (v1),
   https://arxiv.org/abs/2105.03602. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Nat.PadicValNat
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Foundational Properties for `GL₃(ℤ/nℤ)` Permanents

This module defines the sets $G_3(n, x)$ and $G_2(n, x)$ of invertible $3 \times 3$ and $2 \times 2$
matrices over $\mathbb{Z}/n\mathbb{Z}$ with prescribed permanent $x$, the $2 \times 2$ submatrix
permanents $P_{ij}$ and lexicographic strata $G(p^k, x, i, j)$, and the union $G_{p^k}$ of matrices
whose permanent is divisible by $p$. It establishes the Multiplicative Property (MP), the
Invariance Property (IP) and its partition of $GL_3(\mathbb{Z}/p^k\mathbb{Z})$, group orders, and
the base prime counts $g(2, 0) = 0$, $g_2(p, 0) = (p - 1)^3$, and $g_2(p, 1) = (p - 1)(p^2 + 1)$.

## Main declarations
- `Papers.arxiv_2105_03602.permSet`, `permCount`: $G_3(n, x)$ and $g_3(n, x)$.
- `Papers.arxiv_2105_03602.permSet2`, `permCount2`: $G_2(n, x)$ and $g_2(n, x)$.
- `Papers.arxiv_2105_03602.subPerm`: $2 \times 2$ deleted-row/column permanent $P_{ij}$.
- `Papers.arxiv_2105_03602.subPermClassSet`, `subPermClassCount`: $G(p^k, x, i, j)$ and
  $g(p^k, x, i, j)$.
- `Papers.arxiv_2105_03602.primeMultPermSet`: $G_{p^k} = \bigcup_{p \mid x} G(p^k, x)$.
- `Papers.arxiv_2105_03602.permCount_mul_of_coprime`: Multiplicative Property (MP).
- `Papers.arxiv_2105_03602.permCount_prime_pow_mul_unit`, `card_GL3_prime_pow_partition`:
  Invariance Property (IP) and partition of $GL_3(\mathbb{Z}/p^k\mathbb{Z})$.

## Source correspondence
- `arXiv:2105.03602v1`, Section 1 (`sec:intro`), equations for $G_3(n, x)$, MP, IP,
  $|GL_3(\mathbb{Z}_{p^k})|$, and $g(2, 0) = 0$.
- `arXiv:2105.03602v1`, Section 2 (`sec:range`), definitions of $P_{ij}$ and $G(p^k, x, i, j)$.
- `arXiv:2105.03602v1`, Section 3 (`sec:computation`), definition of $G_{p^k}$.
- `arXiv:2105.03602v1`, Section 4 (`sec:g(p,0)`), cited $2 \times 2$ prime counts $g_2(p, 0)$ and
  $g_2(p, 1)$.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2105_03602

open Matrix

/-- The set $G_3(n, x) = \{M \in GL_3(\mathbb{Z}/n\mathbb{Z}) \mid \mathrm{perm}(M) = x\}$. -/
noncomputable def permSet (n : ℕ) [NeZero n] (x : ZMod n) :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) := by
  classical
  exact Finset.univ.filter fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n) ↦
    Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod n)) = x

theorem permSet_def (n : ℕ) [NeZero n] (x : ZMod n) :
    permSet n x =
      @Finset.filter (Matrix.GeneralLinearGroup (Fin 3) (ZMod n))
        (fun M ↦ Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod n)) = x)
        (Classical.decPred _) Finset.univ := by
  unfold permSet
  congr

@[simp]
theorem mem_permSet_iff {n : ℕ} [NeZero n] {x : ZMod n}
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)} :
    M ∈ permSet n x ↔ Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod n)) = x := by
  unfold permSet
  simp

/-- The cardinality $g_3(n, x) = |G_3(n, x)|$. -/
noncomputable def permCount (n : ℕ) [NeZero n] (x : ZMod n) : ℕ :=
  (permSet n x).card

theorem permCount_def (n : ℕ) [NeZero n] (x : ZMod n) :
    permCount n x = (permSet n x).card := by
  unfold permCount
  rfl

/-- The set $G_2(n, x) = \{M \in GL_2(\mathbb{Z}/n\mathbb{Z}) \mid \mathrm{perm}(M) = x\}$. -/
noncomputable def permSet2 (n : ℕ) [NeZero n] (x : ZMod n) :
    Finset (Matrix.GeneralLinearGroup (Fin 2) (ZMod n)) := by
  classical
  exact Finset.univ.filter fun M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n) ↦
    Matrix.permanent (M : Matrix (Fin 2) (Fin 2) (ZMod n)) = x

@[simp]
theorem mem_permSet2_iff {n : ℕ} [NeZero n] {x : ZMod n}
    {M : Matrix.GeneralLinearGroup (Fin 2) (ZMod n)} :
    M ∈ permSet2 n x ↔ Matrix.permanent (M : Matrix (Fin 2) (Fin 2) (ZMod n)) = x := by
  unfold permSet2
  simp

/-- The cardinality $g_2(n, x) = |G_2(n, x)|$. -/
noncomputable def permCount2 (n : ℕ) [NeZero n] (x : ZMod n) : ℕ :=
  (permSet2 n x).card

theorem permCount2_def (n : ℕ) [NeZero n] (x : ZMod n) :
    permCount2 n x = (permSet2 n x).card := by
  unfold permCount2
  rfl

/-- Explicit expansion of the permanent of a $3 \times 3$ matrix. -/
theorem perm_fin_three {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.permanent A =
      A 0 0 * A 1 1 * A 2 2 + A 0 0 * A 1 2 * A 2 1 + A 0 1 * A 1 0 * A 2 2 +
        A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 + A 0 2 * A 1 1 * A 2 0 := by
  rw [Matrix.permanent]
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hS3 : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, s01, s02, s12, s01 * s12, s02 * s12} := by
    decide
  rw [hS3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_three]
  have h1 : ∀ i : Fin 3, (1 : Equiv.Perm (Fin 3)) i = i := fun _ ↦ rfl
  have hs01 : s01 0 = 1 ∧ s01 1 = 0 ∧ s01 2 = 2 := by decide
  have hs02 : s02 0 = 2 ∧ s02 1 = 1 ∧ s02 2 = 0 := by decide
  have hs12 : s12 0 = 0 ∧ s12 1 = 2 ∧ s12 2 = 1 := by decide
  have hs012 : (s01 * s12) 0 = 1 ∧ (s01 * s12) 1 = 2 ∧ (s01 * s12) 2 = 0 := by decide
  have hs021 : (s02 * s12) 0 = 2 ∧ (s02 * s12) 1 = 0 ∧ (s02 * s12) 2 = 1 := by decide
  rw [h1 0, h1 1, h1 2, hs01.1, hs01.2.1, hs01.2.2, hs02.1, hs02.2.1, hs02.2.2,
    hs12.1, hs12.2.1, hs12.2.2, hs012.1, hs012.2.1, hs012.2.2, hs021.1, hs021.2.1, hs021.2.2]
  ring

/-- Explicit expansion of the permanent of a $2 \times 2$ matrix. -/
theorem perm_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.permanent A = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by
  rw [Matrix.permanent]
  let s01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, s01} := by decide
  rw [hS2, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_two]
  have h1 : ∀ i : Fin 2, (1 : Equiv.Perm (Fin 2)) i = i := fun _ ↦ rfl
  have hs : s01 0 = 1 ∧ s01 1 = 0 := by decide
  rw [h1 0, h1 1, hs.1, hs.2]
  ring

private theorem det_fin_two {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.det A = A 0 0 * A 1 1 - A 0 1 * A 1 0 :=
  Matrix.det_fin_two A

/-- The permanent $P_{ij}$ of the $2 \times 2$ submatrix obtained by deleting row `i` and
column `j` from a $3 \times 3$ matrix `A`. -/
def subPerm {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) : R :=
  match i, j with
  | 0, 0 => A 1 1 * A 2 2 + A 1 2 * A 2 1
  | 0, 1 => A 1 0 * A 2 2 + A 1 2 * A 2 0
  | 0, 2 => A 1 0 * A 2 1 + A 1 1 * A 2 0
  | 1, 0 => A 0 1 * A 2 2 + A 0 2 * A 2 1
  | 1, 1 => A 0 0 * A 2 2 + A 0 2 * A 2 0
  | 1, 2 => A 0 0 * A 2 1 + A 0 1 * A 2 0
  | 2, 0 => A 0 1 * A 1 2 + A 0 2 * A 1 1
  | 2, 1 => A 0 0 * A 1 2 + A 0 2 * A 1 0
  | 2, 2 => A 0 0 * A 1 1 + A 0 1 * A 1 0

@[simp]
theorem subPerm_00 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 0 0 = A 1 1 * A 2 2 + A 1 2 * A 2 1 := by unfold subPerm; rfl

@[simp]
theorem subPerm_01 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 0 1 = A 1 0 * A 2 2 + A 1 2 * A 2 0 := by unfold subPerm; rfl

@[simp]
theorem subPerm_02 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 0 2 = A 1 0 * A 2 1 + A 1 1 * A 2 0 := by unfold subPerm; rfl

@[simp]
theorem subPerm_10 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 1 0 = A 0 1 * A 2 2 + A 0 2 * A 2 1 := by unfold subPerm; rfl

@[simp]
theorem subPerm_11 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 1 1 = A 0 0 * A 2 2 + A 0 2 * A 2 0 := by unfold subPerm; rfl

@[simp]
theorem subPerm_12 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 1 2 = A 0 0 * A 2 1 + A 0 1 * A 2 0 := by unfold subPerm; rfl

@[simp]
theorem subPerm_20 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 2 0 = A 0 1 * A 1 2 + A 0 2 * A 1 1 := by unfold subPerm; rfl

@[simp]
theorem subPerm_21 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 2 1 = A 0 0 * A 1 2 + A 0 2 * A 1 0 := by unfold subPerm; rfl

@[simp]
theorem subPerm_22 {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    subPerm A 2 2 = A 0 0 * A 1 1 + A 0 1 * A 1 0 := by unfold subPerm; rfl

@[simp]
theorem subPerm_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    subPerm (A.map f) i j = f (subPerm A i j) := by
  fin_cases i <;> fin_cases j <;> simp

/-- Lexicographic strict order on `Fin 3 × Fin 3` used to define the sets $G(p^k, x, i, j)$. -/
def lexLt (a b : Fin 3 × Fin 3) : Prop :=
  Prod.Lex (· < ·) (· < ·) a b

theorem lexLt_iff (a b : Fin 3 × Fin 3) :
    lexLt a b ↔ a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2) := by
  unfold lexLt
  exact Prod.lex_iff

instance instDecidableLexLt : DecidableRel lexLt :=
  fun a b ↦ inferInstanceAs (Decidable (Prod.Lex (· < ·) (· < ·) a b))

/-- The stratum $G(p^k, x, i, j)$ of matrices $A \in G_3(p^k, x)$ such that $p \mid P_{i'j'}$ for
all pairs $(i', j')$ lexicographically preceding $(i, j)$ and $p \nmid P_{ij}$. -/
noncomputable def subPermClassSet (p k : ℕ) [Fact p.Prime] (x : ZMod (p ^ k))
    (i j : Fin 3) : Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) := by
  classical
  exact Finset.univ.filter fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
    Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) = x ∧
      (∀ i' j', lexLt (i', j') (i, j) →
        (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i' j') ∧
      ¬ ((p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j)

@[simp]
theorem mem_subPermClassSet_iff {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    {i j : Fin 3} {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))} :
    M ∈ subPermClassSet p k x i j ↔
      Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) = x ∧
        (∀ i' j', lexLt (i', j') (i, j) →
          (p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i' j') ∧
        ¬ ((p : ZMod (p ^ k)) ∣ subPerm (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j) := by
  unfold subPermClassSet
  simp

/-- The cardinality $g(p^k, x, i, j) = |G(p^k, x, i, j)|$. -/
noncomputable def subPermClassCount (p k : ℕ) [Fact p.Prime] (x : ZMod (p ^ k))
    (i j : Fin 3) : ℕ :=
  (subPermClassSet p k x i j).card

theorem subPermClassCount_def (p k : ℕ) [Fact p.Prime] (x : ZMod (p ^ k)) (i j : Fin 3) :
    subPermClassCount p k x i j = (subPermClassSet p k x i j).card := by
  unfold subPermClassCount
  rfl

/-- The union $G_{p^k} = \bigcup_{p \mid x} G_3(p^k, x)$ of invertible $3 \times 3$ matrices over
$\mathbb{Z}/p^k\mathbb{Z}$ whose permanent is divisible by $p$. -/
noncomputable def primeMultPermSet (p k : ℕ) [Fact p.Prime] :
    Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) := by
  classical
  exact Finset.univ.filter fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
    (p : ZMod (p ^ k)) ∣ Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)))

@[simp]
theorem mem_primeMultPermSet_iff {p k : ℕ} [Fact p.Prime]
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))} :
    M ∈ primeMultPermSet p k ↔
      (p : ZMod (p ^ k)) ∣ Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) := by
  unfold primeMultPermSet
  simp

private theorem ringHom_map_perm3 {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.permanent (A.map f) = f (Matrix.permanent A) := by
  simp [perm_fin_three, map_add, map_mul]

/-- **Multiplicative Property (MP)**: for coprime positive integers $a, b$ and any
$x \in \mathbb{Z}$, $g_3(ab, x) = g_3(a, x) \cdot g_3(b, x)$. -/
theorem permCount_mul_of_coprime {a b : ℕ} [NeZero a] [NeZero b] (hab : Nat.Coprime a b) (x : ℤ) :
    permCount (a * b) x = permCount a x * permCount b x := by
  classical
  let crt : ZMod (a * b) ≃+* ZMod a × ZMod b := ZMod.chineseRemainder hab
  let toFun : Matrix.GeneralLinearGroup (Fin 3) (ZMod (a * b)) →
      Matrix.GeneralLinearGroup (Fin 3) (ZMod a) × Matrix.GeneralLinearGroup (Fin 3) (ZMod b) :=
    fun M ↦
      (Matrix.GeneralLinearGroup.map ((RingHom.fst (ZMod a) (ZMod b)).comp crt.toRingHom) M,
       Matrix.GeneralLinearGroup.map ((RingHom.snd (ZMod a) (ZMod b)).comp crt.toRingHom) M)
  let invFun : Matrix.GeneralLinearGroup (Fin 3) (ZMod a) ×
      Matrix.GeneralLinearGroup (Fin 3) (ZMod b) →
      Matrix.GeneralLinearGroup (Fin 3) (ZMod (a * b)) := fun P ↦
    { val := Matrix.of fun i j ↦
        crt.symm ((P.1 : Matrix (Fin 3) (Fin 3) (ZMod a)) i j,
                  (P.2 : Matrix (Fin 3) (Fin 3) (ZMod b)) i j)
      inv := Matrix.of fun i j ↦
        crt.symm ((P.1⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod a)) i j,
                  (P.2⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod b)) i j)
      val_inv := by
        ext i j
        apply crt.injective
        simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, crt.apply_symm_apply,
          Matrix.one_apply]
        have h1 : ∑ k : Fin 3, (P.1 : Matrix (Fin 3) (Fin 3) (ZMod a)) i k *
            (P.1⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod a)) k j = if i = j then 1 else 0 := by
          have hm := congrFun (congrFun (congrArg
            (fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod a) ↦
              (M : Matrix (Fin 3) (Fin 3) (ZMod a)))
            (mul_inv_cancel P.1)) i) j
          rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at hm
          exact hm
        have h2 : ∑ k : Fin 3, (P.2 : Matrix (Fin 3) (Fin 3) (ZMod b)) i k *
            (P.2⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod b)) k j = if i = j then 1 else 0 := by
          have hm := congrFun (congrFun (congrArg
            (fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod b) ↦
              (M : Matrix (Fin 3) (Fin 3) (ZMod b)))
            (mul_inv_cancel P.2)) i) j
          rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at hm
          exact hm
        ext
        · simpa [Prod.fst_sum] using h1.trans (by by_cases hij : i = j <;> simp [hij])
        · simpa [Prod.snd_sum] using h2.trans (by by_cases hij : i = j <;> simp [hij])
      inv_val := by
        ext i j
        apply crt.injective
        simp only [Matrix.mul_apply, Matrix.of_apply, map_sum, map_mul, crt.apply_symm_apply,
          Matrix.one_apply]
        have h1 : ∑ k : Fin 3, (P.1⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod a)) i k *
            (P.1 : Matrix (Fin 3) (Fin 3) (ZMod a)) k j = if i = j then 1 else 0 := by
          have hm := congrFun (congrFun (congrArg
            (fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod a) ↦
              (M : Matrix (Fin 3) (Fin 3) (ZMod a)))
            (inv_mul_cancel P.1)) i) j
          rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at hm
          exact hm
        have h2 : ∑ k : Fin 3, (P.2⁻¹ : Matrix (Fin 3) (Fin 3) (ZMod b)) i k *
            (P.2 : Matrix (Fin 3) (Fin 3) (ZMod b)) k j = if i = j then 1 else 0 := by
          have hm := congrFun (congrFun (congrArg
            (fun M : Matrix.GeneralLinearGroup (Fin 3) (ZMod b) ↦
              (M : Matrix (Fin 3) (Fin 3) (ZMod b)))
            (inv_mul_cancel P.2)) i) j
          rw [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply,
            Matrix.GeneralLinearGroup.coe_inv] at hm
          exact hm
        ext
        · simpa [Prod.fst_sum] using h1.trans (by by_cases hij : i = j <;> simp [hij])
        · simpa [Prod.snd_sum] using h2.trans (by by_cases hij : i = j <;> simp [hij]) }
  have hleft : ∀ M, invFun (toFun M) = M := by
    intro M
    ext i j
    simp [invFun, toFun]
  have hright : ∀ P, toFun (invFun P) = P := by
    intro P
    ext i j <;> simp [invFun, toFun]
  have h_bij : ∀ M : Matrix.GeneralLinearGroup (Fin 3) (ZMod (a * b)),
      M ∈ permSet (a * b) x ↔ toFun M ∈ permSet a x ×ˢ permSet b x := by
    intro M
    simp only [mem_permSet_iff, Finset.mem_product]
    have h1 : Matrix.permanent ((toFun M).1 : Matrix (Fin 3) (Fin 3) (ZMod a)) =
        (crt (Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod (a * b))))).1 := by
      change Matrix.permanent ((M : Matrix (Fin 3) (Fin 3) (ZMod (a * b))).map _) = _
      rw [ringHom_map_perm3]
      rfl
    have h2 : Matrix.permanent ((toFun M).2 : Matrix (Fin 3) (Fin 3) (ZMod b)) =
        (crt (Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod (a * b))))).2 := by
      change Matrix.permanent ((M : Matrix (Fin 3) (Fin 3) (ZMod (a * b))).map _) = _
      rw [ringHom_map_perm3]
      rfl
    rw [h1, h2]
    constructor
    · intro hM
      rw [hM]
      exact ⟨by simp, by simp⟩
    · rintro ⟨ha, hb⟩
      apply crt.injective
      ext
      · simpa using ha
      · simpa using hb
  rw [permCount_def, permCount_def, permCount_def, ← Finset.card_product]
  refine Finset.card_bij (fun M _ ↦ toFun M) (fun M hM ↦ (h_bij M).mp hM)
    (fun M₁ _ M₂ _ h ↦ by rw [← hleft M₁, ← hleft M₂, h]) ?_
  intro y hy
  exact ⟨invFun y, (h_bij (invFun y)).mpr (by simpa [hright y] using hy), hright y⟩

/-- Diagonal unit matrix `diag(u, 1, 1)` in `GL₃(ZMod n)`. -/
private def diagUnit3 {n : ℕ} (u : (ZMod n)ˣ) :
    Matrix.GeneralLinearGroup (Fin 3) (ZMod n) where
  val := Matrix.of ![![u.val, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  inv := Matrix.of ![![u⁻¹.val, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ← Units.val_mul]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, ← Units.val_mul]

private theorem diagUnit3_mul_cancel {n : ℕ} (u : (ZMod n)ˣ)
    (M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
    diagUnit3 u * (diagUnit3 u⁻¹ * M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagUnit3, Matrix.mul_apply, Fin.sum_univ_three, ← mul_assoc, ← Units.val_mul]

private theorem perm_diagUnit3_mul {n : ℕ} (u : (ZMod n)ˣ)
    (M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
    Matrix.permanent ((diagUnit3 u * M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
      Matrix (Fin 3) (Fin 3) (ZMod n)) =
    u.val * Matrix.permanent (M : Matrix (Fin 3) (Fin 3) (ZMod n)) := by
  have h0 : ∀ j : Fin 3,
      ((diagUnit3 u * M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
        Matrix (Fin 3) (Fin 3) (ZMod n)) 0 j =
      u.val * (M : Matrix (Fin 3) (Fin 3) (ZMod n)) 0 j := by
    intro j
    simp [diagUnit3, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  have h1 : ∀ j : Fin 3,
      ((diagUnit3 u * M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
        Matrix (Fin 3) (Fin 3) (ZMod n)) 1 j =
      (M : Matrix (Fin 3) (Fin 3) (ZMod n)) 1 j := by
    intro j
    simp [diagUnit3, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : ∀ j : Fin 3,
      ((diagUnit3 u * M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n)) :
        Matrix (Fin 3) (Fin 3) (ZMod n)) 2 j =
      (M : Matrix (Fin 3) (Fin 3) (ZMod n)) 2 j := by
    intro j
    simp [diagUnit3, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_three]
  rw [perm_fin_three, perm_fin_three, h0 0, h0 1, h0 2, h1 0, h1 1, h1 2, h2 0, h2 1, h2 2]
  ring

/-- Scaling the first row of a matrix in $GL_3(\mathbb{Z}/n\mathbb{Z})$ by a unit $u$ yields a
bijection $G_3(n, y) \simeq G_3(n, u y)$. -/
private noncomputable def scaleRowZeroEquiv {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (y : ZMod n) :
    {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n) // M ∈ permSet n y} ≃
      {M : Matrix.GeneralLinearGroup (Fin 3) (ZMod n) // M ∈ permSet n (u.val * y)} where
  toFun M := ⟨diagUnit3 u * M.1, by
    rw [mem_permSet_iff, perm_diagUnit3_mul, mem_permSet_iff.mp M.2]⟩
  invFun M := ⟨diagUnit3 u⁻¹ * M.1, by
    rw [mem_permSet_iff, perm_diagUnit3_mul, mem_permSet_iff.mp M.2, ← mul_assoc,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]⟩
  left_inv M := Subtype.ext (diagUnit3_mul_cancel u⁻¹ M.1)
  right_inv M := Subtype.ext (diagUnit3_mul_cancel u M.1)

/-- **Invariance Property (IP)** for unit multiples in $\mathbb{Z}/p^k\mathbb{Z}$: if $p \nmid m$,
then $g_3(p^k, my) = g_3(p^k, y)$. -/
theorem permCount_prime_pow_mul_unit {p k : ℕ} [Fact p.Prime] {m : ℕ} (hm : ¬ p ∣ m)
    (y : ZMod (p ^ k)) :
    permCount (p ^ k) ((m : ZMod (p ^ k)) * y) = permCount (p ^ k) y := by
  have hcop : Nat.Coprime m (p ^ k) :=
    ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hm).symm.pow_right k
  let u : (ZMod (p ^ k))ˣ := ZMod.unitOfCoprime m hcop
  have hu : u.val = (m : ZMod (p ^ k)) := ZMod.coe_unitOfCoprime m hcop
  rw [permCount_def, permCount_def, ← Fintype.card_coe, ← Fintype.card_coe, ← hu]
  exact (Fintype.card_congr (scaleRowZeroEquiv u y)).symm

/-- **Invariance Property (IP)** for prime powers: $g_3(p^k, m p^r) = g_3(p^k, p^r)$ whenever
$p \nmid m$. -/
theorem permCount_prime_pow_pow_mul {p k r : ℕ} [Fact p.Prime] {m : ℕ} (hm : ¬ p ∣ m) :
    permCount (p ^ k) ((m * p ^ r : ℕ) : ZMod (p ^ k)) =
      permCount (p ^ k) ((p ^ r : ℕ) : ZMod (p ^ k)) := by
  push_cast
  exact permCount_prime_pow_mul_unit hm _

/-- **Invariance Property (IP)** for units: $g_3(p^k, u) = g_3(p^k, 1)$ whenever $p \nmid u$. -/
theorem permCount_prime_pow_unit_eq_one {p k : ℕ} [Fact p.Prime] {u : ℕ} (hu : ¬ p ∣ u) :
    permCount (p ^ k) (u : ZMod (p ^ k)) = permCount (p ^ k) 1 := by
  have h := permCount_prime_pow_mul_unit (k := k) hu (1 : ZMod (p ^ k))
  simpa using h

/-- Partition of $GL_3(\mathbb{Z}/p^k\mathbb{Z})$ by the $p$-adic valuation of the permanent:
$|GL_3(\mathbb{Z}/p^k\mathbb{Z})| = \sum_{i=0}^k \varphi(p^i)\, g_3(p^k, p^{k-i})$. -/
theorem card_GL3_prime_pow_partition (p k : ℕ) [Fact p.Prime] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) =
      ∑ i ∈ Finset.range (k + 1),
        Nat.totient (p ^ i) * permCount (p ^ k) ((p ^ (k - i) : ℕ) : ZMod (p ^ k)) := by
  classical
  have hp : p.Prime := Fact.out
  have hpart : Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) =
      ∑ y : ZMod (p ^ k), permCount (p ^ k) y := by
    rw [← Finset.card_univ]
    have h_eq : (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))) =
        (Finset.univ : Finset (ZMod (p ^ k))).biUnion (permSet (p ^ k)) := by
      ext M
      simp [mem_permSet_iff]
    rw [h_eq, Finset.card_biUnion]
    · rfl
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro M h1 h2
      rw [mem_permSet_iff] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hpart]
  let idx : ZMod (p ^ k) → ℕ := fun y ↦ if y = 0 then 0 else k - multiplicity p y.val
  have hidx_mem : ∀ y : ZMod (p ^ k), idx y ∈ Finset.range (k + 1) := by
    intro y
    simp only [idx, Finset.mem_range]
    split_ifs <;> omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.range (k + 1))
    (fun y _ ↦ hidx_mem y)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  by_cases hi0 : i = 0
  · subst hi0
    have hfib0 : (Finset.univ.filter fun y : ZMod (p ^ k) ↦ idx y = 0) = {0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, idx]
      constructor
      · intro h
        by_contra hy0
        simp only [hy0, ↓reduceIte] at h
        have hyval : y.val ≠ 0 := fun h0 ↦ hy0 ((ZMod.val_eq_zero y).mp h0)
        have hv : multiplicity p y.val < k := by
          by_contra hge
          push Not at hge
          have hdvd : p ^ k ∣ y.val :=
            (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hyval).mpr hge
          exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hyval) hdvd) (ZMod.val_lt y)
        omega
      · intro h
        simp [h]
    rw [hfib0, Finset.sum_singleton]
    simp
  · let r : ℕ := k - i
    have hr : r < k := by omega
    have hir : i + r = k := by omega
    let embed : (ZMod (p ^ i))ˣ → ZMod (p ^ k) := fun u ↦
      (((u : ZMod (p ^ i)).val * p ^ r : ℕ) : ZMod (p ^ k))
    have hembed_inj : Function.Injective embed := by
      intro u₁ u₂ h
      have hval := congrArg ZMod.val h
      simp only [embed, ZMod.val_natCast] at hval
      have hpk : p ^ k = p ^ i * p ^ r := by rw [← pow_add, hir]
      rw [hpk, Nat.mul_mod_mul_right, Nat.mul_mod_mul_right,
        Nat.mod_eq_of_lt (ZMod.val_lt (u₁ : ZMod (p ^ i))),
        Nat.mod_eq_of_lt (ZMod.val_lt (u₂ : ZMod (p ^ i)))] at hval
      exact Units.ext (ZMod.val_injective _
        (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) hval))
    have hfib_eq : (Finset.univ.filter fun y : ZMod (p ^ k) ↦ idx y = i) =
        Finset.univ.image embed := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, idx, embed]
      constructor
      · intro h
        have hy0 : y ≠ 0 := by
          intro h0
          subst h0
          simp only [↓reduceIte] at h
          exact hi0 h.symm
        simp only [hy0, ↓reduceIte] at h
        have hyval : y.val ≠ 0 := fun h0 ↦ hy0 ((ZMod.val_eq_zero y).mp h0)
        have hval_le : multiplicity p y.val ≤ k := by
          by_contra hgt
          push Not at hgt
          have hdvd : p ^ k ∣ y.val :=
            (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hyval).mpr (Nat.le_of_lt hgt)
          exact Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hyval) hdvd) (ZMod.val_lt y)
        have hv_eq : multiplicity p y.val = r := by omega
        have hdvd : p ^ r ∣ y.val :=
          (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hyval).mpr hv_eq.ge
        rcases hdvd with ⟨m, hm⟩
        have hndvd : ¬ p ∣ m := by
          intro hpm
          have hdvd' : p ^ (r + 1) ∣ y.val := by
            rw [hm, pow_succ]
            rcases hpm with ⟨c, rfl⟩
            exact ⟨c, by ring⟩
          have hle := (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hyval).mp hdvd'
          omega
        have hm_lt : m < p ^ i := by
          have hlt := ZMod.val_lt y
          rw [hm, ← hir, pow_add, mul_comm (p ^ i)] at hlt
          exact Nat.lt_of_mul_lt_mul_left hlt
        have hcop : Nat.Coprime m (p ^ i) :=
          ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right i
        refine ⟨ZMod.unitOfCoprime m hcop, ?_⟩
        have hcoe : ((ZMod.unitOfCoprime m hcop : ZMod (p ^ i))).val = m := by
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
        rw [hcoe, mul_comm, ← hm, ZMod.natCast_zmod_val]
      · rintro ⟨u, rfl⟩
        have hu_cop : Nat.Coprime (u : ZMod (p ^ i)).val (p ^ i) :=
          (ZMod.unitsEquivCoprime u).2
        have hu_ndvd : ¬ p ∣ (u : ZMod (p ^ i)).val := by
          intro hpd
          have hg : p ∣ Nat.gcd (u : ZMod (p ^ i)).val (p ^ i) :=
            Nat.dvd_gcd hpd (dvd_pow_self p hi0)
          rw [hu_cop.gcd_eq_one] at hg
          exact hp.not_dvd_one hg
        have hu_pos : 0 < (u : ZMod (p ^ i)).val :=
          Nat.pos_of_ne_zero fun h0 ↦ hu_ndvd (h0 ▸ dvd_zero p)
        have hprod_lt : (u : ZMod (p ^ i)).val * p ^ r < p ^ k := by
          rw [← hir, pow_add]
          exact Nat.mul_lt_mul_of_pos_right (ZMod.val_lt _) (pow_pos hp.pos r)
        have hval_eq : (((u : ZMod (p ^ i)).val * p ^ r : ℕ) : ZMod (p ^ k)).val =
            (u : ZMod (p ^ i)).val * p ^ r := by
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hprod_lt]
        have hy0 : (((u : ZMod (p ^ i)).val * p ^ r : ℕ) : ZMod (p ^ k)) ≠ 0 := by
          intro h0
          have hv0 := congrArg ZMod.val h0
          rw [hval_eq, ZMod.val_zero] at hv0
          exact Nat.ne_of_gt (Nat.mul_pos hu_pos (pow_pos hp.pos r)) hv0
        simp only [hy0, ↓reduceIte, hval_eq]
        have hmult_u : multiplicity p (u : ZMod (p ^ i)).val = 0 := by
          by_contra hne0
          have h1le : 1 ≤ multiplicity p (u : ZMod (p ^ i)).val := Nat.one_le_iff_ne_zero.mpr hne0
          have hd1 : p ^ 1 ∣ (u : ZMod (p ^ i)).val :=
            (Nat.pow_dvd_iff_le_multiplicity hp.ne_one (Nat.ne_of_gt hu_pos)).mpr h1le
          rw [pow_one] at hd1
          exact hu_ndvd hd1
        have hv_prod : multiplicity p ((u : ZMod (p ^ i)).val * p ^ r) = r := by
          rw [mul_comm, multiplicity_base_pow_mul hp.one_lt (Nat.ne_of_gt hu_pos) r,
            hmult_u, zero_add]
        rw [hv_prod]
        omega
    rw [hfib_eq, Finset.sum_image (fun u₁ _ u₂ _ h ↦ hembed_inj h)]
    have hconst : ∀ u ∈ (Finset.univ : Finset (ZMod (p ^ i))ˣ),
        permCount (p ^ k) (embed u) = permCount (p ^ k) ((p ^ r : ℕ) : ZMod (p ^ k)) := by
      intro u _
      have hu_cop : Nat.Coprime (u : ZMod (p ^ i)).val (p ^ i) :=
        (ZMod.unitsEquivCoprime u).2
      have hu_ndvd : ¬ p ∣ (u : ZMod (p ^ i)).val := by
        intro hpd
        have hg : p ∣ Nat.gcd (u : ZMod (p ^ i)).val (p ^ i) :=
          Nat.dvd_gcd hpd (dvd_pow_self p hi0)
        rw [hu_cop.gcd_eq_one] at hg
        exact hp.not_dvd_one hg
      exact permCount_prime_pow_pow_mul hu_ndvd
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient,
      smul_eq_mul]

private theorem sub_eq_add_zmod2 (x y : ZMod 2) : x - y = x + y := by
  revert x y
  decide

/-- Over $\mathbb{F}_2 = \mathbb{Z}/2\mathbb{Z}$, $\mathrm{perm}(M) = \det(M) = 1$ for every
$M \in GL_3(\mathbb{Z}/2\mathbb{Z})$, so $g_3(2, 0) = 0$. -/
theorem permCount_two_zero : permCount 2 0 = 0 := by
  rw [permCount_def, Finset.card_eq_zero]
  ext mat
  simp only [mem_permSet_iff, Finset.notMem_empty, iff_false]
  intro hM
  have hdet_unit : IsUnit (Matrix.det (mat : Matrix (Fin 3) (Fin 3) (ZMod 2))) :=
    (Matrix.GeneralLinearGroup.det mat).isUnit
  have hdet_eq : Matrix.det (mat : Matrix (Fin 3) (Fin 3) (ZMod 2)) =
      Matrix.permanent (mat : Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    rw [Matrix.det_fin_three, perm_fin_three]
    simp only [sub_eq_add_zmod2]
  rw [hdet_eq, hM] at hdet_unit
  exact not_isUnit_zero hdet_unit

/-- Over a finite field $K$, the cardinality of $GL_2(K)$ is $(|K|^2 - 1)(|K|^2 - |K|)$. -/
theorem card_GL2_field (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 2) K) =
      (Fintype.card K ^ 2 - 1) * (Fintype.card K ^ 2 - Fintype.card K) := by
  rw [Fintype.card_eq_nat_card, Matrix.card_GL_field (n := 2) (𝔽 := K),
    Fin.prod_univ_two]
  simp

/-- For any odd prime $p$, $g_2(p, 0) = (p - 1)^3$. -/
theorem permCount2_prime_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    permCount2 p 0 = (p - 1) ^ 3 := by
  classical
  have hp : p.Prime := Fact.out
  let S : Finset (ZMod p × ZMod p × ZMod p) :=
    (Finset.univ.erase (0 : ZMod p)) ×ˢ
      ((Finset.univ.erase (0 : ZMod p)) ×ˢ (Finset.univ.erase (0 : ZMod p)))
  have hS : S.card = (p - 1) ^ 3 := by
    simp [S, Finset.card_product, ZMod.card, pow_three]
  rw [permCount2_def, ← hS]
  refine Finset.card_bij
    (fun M _ ↦ ((M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0,
      ((M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1,
       (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0)))
    ?_ ?_ ?_
  · intro M hM
    rw [mem_permSet2_iff, perm_fin_two] at hM
    have hdet : Matrix.det (M : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 0 :=
      (Matrix.GeneralLinearGroup.det M).ne_zero
    rw [det_fin_two] at hdet
    simp only [S, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨?_, ?_, ?_⟩
    · intro h0; rw [h0, zero_mul, zero_add] at hM; rw [h0, zero_mul, zero_sub] at hdet
      exact hdet (neg_eq_zero.mpr hM)
    · intro h0; rw [h0, zero_mul, add_zero] at hM; rw [h0, zero_mul, sub_zero] at hdet
      exact hdet hM
    · intro h0; rw [h0, mul_zero, add_zero] at hM; rw [h0, mul_zero, sub_zero] at hdet
      exact hdet hM
  · intro M₁ hM₁ M₂ hM₂ h
    rw [mem_permSet2_iff, perm_fin_two] at hM₁ hM₂
    rcases Prod.mk.inj h with ⟨h00, h'⟩
    rcases Prod.mk.inj h' with ⟨h01, h10⟩
    have h00_ne : (M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 ≠ 0 := by
      intro h0
      have hdet : Matrix.det (M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) ≠ 0 :=
        (Matrix.GeneralLinearGroup.det M₁).ne_zero
      rw [det_fin_two, h0, zero_mul, zero_sub] at hdet
      rw [h0, zero_mul, zero_add] at hM₁
      exact hdet (neg_eq_zero.mpr hM₁)
    have h11 : (M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 =
        (M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by
      apply mul_left_cancel₀ h00_ne
      calc (M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 *
            (M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1
          = -((M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 *
            (M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0) := eq_neg_of_add_eq_zero_left hM₁
        _ = -((M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 *
            (M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0) := by rw [h01, h10]
        _ = (M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 *
            (M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 :=
              (eq_neg_of_add_eq_zero_left hM₂).symm
        _ = (M₁ : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 *
            (M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 1 := by rw [h00]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
  · rintro ⟨a, b, c⟩ hy
    simp only [S, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
    rcases hy with ⟨ha, hb, hc⟩
    let d : ZMod p := -(b * c) * a⁻¹
    let A : Matrix (Fin 2) (Fin 2) (ZMod p) := Matrix.of ![![a, b], ![c, d]]
    have hperm : Matrix.permanent A = 0 := by
      simp only [A, perm_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, d]
      calc a * (-(b * c) * a⁻¹) + b * c = -(a * a⁻¹ * (b * c)) + b * c := by ring
        _ = -(1 * (b * c)) + b * c := by rw [mul_inv_cancel₀ ha]
        _ = 0 := by ring
    have hdet : Matrix.det A ≠ 0 := by
      simp only [A, det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, d]
      have h1 : a * (-(b * c) * a⁻¹) - b * c = -(2 : ZMod p) * b * c := by
        calc a * (-(b * c) * a⁻¹) - b * c = -(a * a⁻¹ * (b * c)) - b * c := by ring
          _ = -(1 * (b * c)) - b * c := by rw [mul_inv_cancel₀ ha]
          _ = -(2 : ZMod p) * b * c := by ring
      rw [h1]
      have htwo : (2 : ZMod p) ≠ 0 := by
        intro h2
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
        exact hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hdvd).symm
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr htwo) hb) hc
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet, ?_, ?_⟩
    · rw [mem_permSet2_iff]
      exact hperm
    · rfl

/-- Diagonal unit matrix `diag(u, 1)` in `GL₂(ZMod p)`. -/
private def diagUnit2 {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    Matrix.GeneralLinearGroup (Fin 2) (ZMod p) where
  val := Matrix.of ![![u.val, 0], ![0, 1]]
  inv := Matrix.of ![![u⁻¹.val, 0], ![0, 1]]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, ← Units.val_mul,
        mul_inv_cancel, Units.val_one]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.one_apply, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, ← Units.val_mul,
        inv_mul_cancel, Units.val_one]

private theorem diagUnit2_mul_inv {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) :
    diagUnit2 u * diagUnit2 u⁻¹ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [-Units.val_inv_eq_inv_val, diagUnit2, Matrix.mul_apply, Fin.sum_univ_two, ← Units.val_mul]

private theorem diagUnit2_mul_cancel {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ)
    (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
    diagUnit2 u * (diagUnit2 u⁻¹ * M) = M := by
  rw [← mul_assoc, diagUnit2_mul_inv, one_mul]

private theorem perm_diagUnit2_mul {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ)
    (M : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
    Matrix.permanent ((diagUnit2 u * M : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
      Matrix (Fin 2) (Fin 2) (ZMod p)) =
    u.val * Matrix.permanent (M : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h0 : ∀ j : Fin 2,
      ((diagUnit2 u * M : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) 0 j =
      u.val * (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 j := by
    intro j
    simp only [diagUnit2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero]
  have h1 : ∀ j : Fin 2,
      ((diagUnit2 u * M : Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) 1 j =
      (M : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 j := by
    intro j
    simp only [diagUnit2, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, one_mul]
  rw [perm_fin_two, perm_fin_two, h0 0, h0 1, h1 0, h1 1]
  ring

/-- For any odd prime $p$, $g_2(p, 1) = (p - 1)(p^2 + 1)$. -/
theorem permCount2_prime_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    permCount2 p 1 = (p - 1) * (p ^ 2 + 1) := by
  classical
  have hp : p.Prime := Fact.out
  have hpart : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod p)) =
      ∑ y : ZMod p, permCount2 p y := by
    rw [← Finset.card_univ]
    have h_eq : (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin 2) (ZMod p))) =
        (Finset.univ : Finset (ZMod p)).biUnion (permSet2 p) := by
      ext M; simp [mem_permSet2_iff]
    rw [h_eq, Finset.card_biUnion]
    · rfl
    · intro y₁ _ y₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro M h1 h2
      rw [mem_permSet2_iff] at h1 h2
      exact hne (h1.symm.trans h2)
  have hunit : ∀ y : ZMod p, y ≠ 0 → permCount2 p y = permCount2 p 1 := by
    intro y hy
    let u : (ZMod p)ˣ := Units.mk0 y hy
    rw [permCount2_def, permCount2_def]
    refine Finset.card_bij (fun M _ ↦ diagUnit2 u⁻¹ * M) ?_ ?_ ?_
    · intro M hM
      rw [mem_permSet2_iff, perm_diagUnit2_mul, mem_permSet2_iff.mp hM,
        Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hy]
    · intro M₁ _ M₂ _ h
      exact mul_left_cancel h
    · intro M hM
      refine ⟨diagUnit2 u * M, ?_, diagUnit2_mul_cancel u⁻¹ M⟩
      rw [mem_permSet2_iff, perm_diagUnit2_mul, mem_permSet2_iff.mp hM, mul_one, Units.val_mk0]
  rw [← Finset.add_sum_erase Finset.univ (permCount2 p) (Finset.mem_univ (0 : ZMod p))] at hpart
  have hsum_units : ∑ x ∈ Finset.univ.erase (0 : ZMod p), permCount2 p x =
      (p - 1) * permCount2 p 1 := by
    rw [Finset.sum_congr rfl (fun x hx ↦ hunit x (Finset.mem_erase.mp hx).1),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      ZMod.card, smul_eq_mul]
  rw [hsum_units, permCount2_prime_zero p hp2, card_GL2_field, ZMod.card] at hpart
  have hp1 : 1 ≤ p := hp.one_lt.le
  have h1 : (p ^ 2 - 1) * (p ^ 2 - p) = (p - 1) ^ 3 + (p - 1) * ((p - 1) * (p ^ 2 + 1)) := by
    zify [hp1, Nat.one_le_pow 2 p hp.pos, show p ≤ p ^ 2 by nlinarith]
    ring
  rw [h1] at hpart
  have hpos : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  exact Nat.eq_of_mul_eq_mul_left hpos (Nat.add_left_cancel hpart).symm

/-- For any prime $p$, $|GL_3(\mathbb{Z}/p\mathbb{Z})| = (p^3 - 1)(p^3 - p)(p^3 - p^2)$. -/
theorem card_GL3_prime (p : ℕ) [Fact p.Prime] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) =
      (p ^ 3 - 1) * (p ^ 3 - p) * (p ^ 3 - p ^ 2) := by
  rw [Fintype.card_eq_nat_card, Matrix.card_GL_field (n := 3) (𝔽 := ZMod p),
    Fin.prod_univ_three]
  simp [ZMod.card, mul_assoc]

/-- For any prime $p$ and $k \ge 1$,
$|GL_3(\mathbb{Z}/p^k\mathbb{Z})| = p^{9(k-1)} |GL_3(\mathbb{Z}/p\mathbb{Z})|$. -/
theorem card_GL3_prime_pow (p k : ℕ) [Fact p.Prime] [NeZero k] :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k))) =
      p ^ (9 * (k - 1)) * Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod p)) := by
  classical
  have hp : p.Prime := Fact.out
  have hk_ne : k ≠ 0 := NeZero.ne k
  have hdvd : p ∣ p ^ k := dvd_pow_self p hk_ne
  let red : ZMod (p ^ k) →+* ZMod p := ZMod.castHom hdvd (ZMod p)
  have hred_nat : ∀ n : ℕ, red (n : ZMod (p ^ k)) = (n : ZMod p) :=
    fun n ↦ map_natCast red n
  have hred_val : ∀ u : ZMod (p ^ k), (red u).val = u.val % p := by
    intro u
    conv_lhs => rw [← ZMod.natCast_zmod_val u]
    rw [hred_nat, ZMod.val_natCast]
  have hred_unit : ∀ u : ZMod (p ^ k), IsUnit (red u) ↔ IsUnit u := by
    intro u
    have hu : (u.val : ZMod (p ^ k)) = u := ZMod.natCast_zmod_val u
    have hru : ((u.val % p : ℕ) : ZMod p) = red u := by
      rw [← hred_val u, ZMod.natCast_zmod_val]
    conv_lhs => rw [← hru]
    conv_rhs => rw [← hu]
    rw [ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
      Nat.coprime_comm, hp.coprime_iff_not_dvd, Nat.dvd_mod_iff (dvd_refl p),
      ← hp.coprime_iff_not_dvd, Nat.coprime_comm]
    exact (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hk_ne) u.val p).symm
  let proj : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) →*
      Matrix.GeneralLinearGroup (Fin 3) (ZMod p) :=
    Matrix.GeneralLinearGroup.map red
  let valMat : Matrix.GeneralLinearGroup (Fin 3) (ZMod p) → Matrix (Fin 3) (Fin 3) (ZMod p) :=
    fun M ↦ M.1
  let valMatK : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) →
      Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) := fun M ↦ M.1
  have hfib_card : ∀ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
      (Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
        proj B = A).card = p ^ (9 * (k - 1)) := by
    intro A
    let liftMat : (Fin 3 × Fin 3 → ZMod (p ^ (k - 1))) →
        Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) := fun E ↦
      let B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k)) := Matrix.of fun i j ↦
        (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * ((E (i, j)).val : ZMod (p ^ k))
      have hB_red : B.map red = (A : Matrix (Fin 3) (Fin 3) (ZMod p)) := by
        ext i j
        simp only [B, Matrix.map_apply, Matrix.of_apply, map_add, map_mul, hred_nat,
          ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
      have hB_unit : IsUnit (Matrix.det B) := by
        rw [← hred_unit, RingHom.map_det]
        change IsUnit (Matrix.det (B.map red))
        rw [hB_red]
        exact (Matrix.GeneralLinearGroup.det A).isUnit
      Matrix.GeneralLinearGroup.mk'' B hB_unit
    have h_eq : (Finset.univ.filter fun B : Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)) ↦
        proj B = A) = Finset.univ.image liftMat := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hBA
        have h_entry : ∀ i j,
            ∃ e : ZMod (p ^ (k - 1)),
              (B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j =
                (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
                  (p : ZMod (p ^ k)) * (e.val : ZMod (p ^ k)) := by
          intro i j
          have hred_ij : red ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j) =
              (A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j :=
            congrFun (congrFun (congrArg valMat hBA) i) j
          have hmod : ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j).val % p =
              ((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val := by
            rw [← hred_val, hred_ij]
          have hdiv := Nat.div_add_mod ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j).val p
          rw [hmod] at hdiv
          let q : ℕ := ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j).val / p
          have hq_lt : q < p ^ (k - 1) := by
            have hpk : p ^ k = p * p ^ (k - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
            have hlt : ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j).val < p * p ^ (k - 1) :=
              hpk ▸ ZMod.val_lt ((B : Matrix (Fin 3) (Fin 3) (ZMod (p ^ k))) i j)
            exact Nat.div_lt_of_lt_mul hlt
          refine ⟨(q : ZMod (p ^ (k - 1))), ?_⟩
          have hq_val : ((q : ZMod (p ^ (k - 1)))).val = q := by
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hq_lt]
          rw [hq_val]
          have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ k)) hdiv
          push_cast at hcast
          rw [ZMod.natCast_zmod_val, add_comm] at hcast
          exact hcast.symm
        choose E hE using h_entry
        refine ⟨fun ij ↦ E ij.1 ij.2, ?_⟩
        ext i j
        exact (hE i j).symm
      · rintro ⟨E, rfl⟩
        ext i j
        change red ((((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * ((E (i, j)).val : ZMod (p ^ k))) =
          (A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j
        simp only [map_add, map_mul, hred_nat, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val]
    have hinj : Function.Injective liftMat := by
      intro E₁ E₂ h
      ext ⟨i, j⟩
      have hij : (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * ((E₁ (i, j)).val : ZMod (p ^ k)) =
          (((A : Matrix (Fin 3) (Fin 3) (ZMod p)) i j).val : ZMod (p ^ k)) +
          (p : ZMod (p ^ k)) * ((E₂ (i, j)).val : ZMod (p ^ k)) :=
        congrFun (congrFun (congrArg valMatK h) i) j
      have hmul := add_left_cancel hij
      have hval := congrArg ZMod.val hmul
      have hpk : p ^ k = p * p ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne)]
      have hlt₁ : p * (E₁ (i, j)).val < p ^ k :=
        hpk ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp.pos
      have hlt₂ : p * (E₂ (i, j)).val < p ^ k :=
        hpk ▸ Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hp.pos
      have hc₁ : ((p : ZMod (p ^ k)) * ((E₁ (i, j)).val : ZMod (p ^ k))).val =
          p * (E₁ (i, j)).val := by
        rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₁]
      have hc₂ : ((p : ZMod (p ^ k)) * ((E₂ (i, j)).val : ZMod (p ^ k))).val =
          p * (E₂ (i, j)).val := by
        rw [← Nat.cast_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hlt₂]
      rw [hc₁, hc₂] at hval
      exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left hp.pos hval)
    rw [h_eq, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm (k - 1)]
  rw [← Finset.card_univ]
  have hsum : (Finset.univ : Finset (Matrix.GeneralLinearGroup (Fin 3) (ZMod (p ^ k)))).card =
      ∑ A : Matrix.GeneralLinearGroup (Fin 3) (ZMod p),
        (Finset.univ.filter fun B ↦ proj B = A).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext B; simp
    · intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro B h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  rw [hsum, Finset.sum_congr rfl (fun A _ ↦ hfib_card A), Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_comm]

end Papers.arxiv_2105_03602
