module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingzhai Fan, Xiaochun Fang, "Comparison
   properties of asymptotically tracially approximation C*-algebras", arXiv:2101.09881v1,
   https://arxiv.org/abs/2101.09881v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.OrderedK0
public import PaperLib.Analysis.OperatorAlgebraClassification.SimplePurelyInfinite
public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix

import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Cuntz Semigroup $\mathrm{W}(A)$, Comparison Properties, and the Class $\mathrm{ATA}\mathcal{P}$

Foundational carriers, order-semigroup structures, comparison properties, and asymptotic tracial
approximation definitions for Fan and Fang's study of comparison properties in asymptotically
tracially approximated $C^*$-algebras (`arXiv:2101.09881v1`), formalized in Lean with standard
axioms.

## Main declarations

- `Papers.«arxiv-2101.09881».MatrixPositive`: stabilized dimension-indexed positive matrix elements
  $(n, a)$ with $a \in \mathrm{M}_n(A)_+$ (`CStarMatrix (Fin n) (Fin n) A`), equipped with
  `zero`, `zeroOfSize`, `ofLevelOne`, `blockSum`, `pad`, `padTo`, `castSize`, and `map`.
- `Papers.«arxiv-2101.09881».StablyCuntzSubequiv`, `Papers.«arxiv-2101.09881».StablyCuntzEquiv`,
  `Papers.«arxiv-2101.09881».matrixPositiveSetoid`: rectangular approximate Cuntz compression
  $\|V Y V^* - X\| < \varepsilon$, equivalence with `CStarAlgebra.CuntzSubequiv` at common matrix
  sizes and after zero-padding, reflexivity, transitivity, and induced setoid.
- `Papers.«arxiv-2101.09881».CuntzSemigroup`: the Cuntz semigroup
  $\mathrm{W}(A) = \mathrm{M}_\infty(A)_+ / {\sim}$ with `AddCommMonoid`, `PartialOrder`,
  `OrderBot`, and `IsOrderedAddMonoid` instances, level-$1$ and diagonal scalar/sum formulas
  (`nsmul_ofLevelOne`, `sum_ofLevelOne`), and functoriality (`CuntzSemigroup.map`,
  `CuntzSemigroup.congr`).
- `Papers.«arxiv-2101.09881».CuntzSemigroup.StrictSubequiv`,
  `Papers.«arxiv-2101.09881».HasWinterComparison`, `Papers.«arxiv-2101.09881».HasBetaComparison`,
  `Papers.«arxiv-2101.09881».IsAlmostUnperforated`,
  `Papers.«arxiv-2101.09881».isAlmostUnperforated_iff_hasBetaComparison_one`: strict subequivalence
  $x <_s y$, Winter's $n$-comparison, Kirchberg--Rørdam $\beta$-comparison, almost unperforation of
  $\mathrm{W}(A)$, equivalence of almost unperforation with $1$-comparison, and transfer along
  ordered additive monoid isomorphisms and $*$-algebra equivalences.
- `Papers.«arxiv-2101.09881».CStarProperty`, `Papers.«arxiv-2101.09881».IsContractiveCP`,
  `Papers.«arxiv-2101.09881».IsApproxEmbedding`, `Papers.«arxiv-2101.09881».InATAClass`,
  `Papers.«arxiv-2101.09881».inATAClass_of_self`, `Papers.«arxiv-2101.09881».InATAClass.mono`:
  contractive completely positive maps, $F$-$\varepsilon$ approximate embeddings, and Fu--Lin's
  class $\mathrm{ATA}\mathcal{P}$ of simple unital $C^*$-algebras asymptotically tracially in
  $\mathcal{P}$.
- `Papers.«arxiv-2101.09881».InLiteralATAClass`,
  `Papers.«arxiv-2101.09881».not_inLiteralATAClass_of_nontrivial`,
  `Papers.«arxiv-2101.09881».inATAClass_complex_and_not_inLiteralATAClass`: literal transcription
  of the printed two-variable norm limit $\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$ and concrete
  discrepancy witness on $A = \mathbb{C}$.

## Source correspondence

Source: Qingzhai Fan and Xiaochun Fang, `arXiv:2101.09881v1`
(`main.tex`).
- Section 1, Definition 1.1 (`\label{def:2.5}`, lines 90--107): `CStarProperty`, `IsContractiveCP`,
  `IsApproxEmbedding`, `InATAClass`, `inATAClass_of_self`, `InATAClass.mono`, `InLiteralATAClass`,
  `not_inLiteralATAClass_of_nontrivial`, `inATAClass_complex_and_not_inLiteralATAClass`.
- Section 2, Preliminaries (lines 124--136): `MatrixPositive`, `StablyCuntzSubequiv`,
  `StablyCuntzEquiv`, `matrixPositiveSetoid`, `CuntzSemigroup`, `CuntzSemigroup.ofMatrixPos`,
  `CuntzSemigroup.ofLevelOne`, `CuntzSemigroup.nsmul_ofLevelOne`, `CuntzSemigroup.sum_ofLevelOne`,
  `CuntzSemigroup.map`, `CuntzSemigroup.congr`.
- Section 2, Definition 2.1 (lines 142--146): `CuntzSemigroup.StrictSubequiv`,
  `HasWinterComparison`.
- Section 2, Definition 2.2 (lines 149--153): `HasBetaComparison`, `IsAlmostUnperforated`,
  `isAlmostUnperforated_iff_hasBetaComparison_one`.

## Implementation notes

- In Definition 1.1 (`\label{def:2.5}`, line 104), condition (4) prints
  $\lim_{n\to\infty} \|\beta_n(xy)\| = \|x\|$ for all $x, y \in B$. Following Fu--Lin
  Proposition 3.8, `InATAClass` uses the intended single-variable asymptotic isometry condition
  $\lim_{n\to\infty} \|\beta_n(x)\| = \|x\|$ for all $x \in B$; see
  `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section

open Filter
open scoped CStarAlgebra ComplexOrder Matrix Topology

universe u

namespace Papers.arxiv_2101_09881

/-! ### Dimension-Indexed Positive Matrices $\mathrm{M}_\infty(A)_+$ -/

/-- A dimension-indexed positive matrix $(n, a)$ with $a \in \mathrm{M}_n(A)_+$, modeled on
`CStarMatrix (Fin n) (Fin n) A` equipped with the spectral partial order. -/
def MatrixPositive (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Type u :=
  {X : Σ n : ℕ, CStarMatrix (Fin n) (Fin n) A // 0 ≤ X.2}

namespace MatrixPositive

section Basic
variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Matrix size $n \in \mathbb{N}$ of a dimension-indexed positive matrix $X = (n, a)$. -/
def size (X : MatrixPositive A) : ℕ := X.1.1
/-- Definitional equation for `MatrixPositive.size`. -/
lemma size_def (X : MatrixPositive A) : X.size = X.1.1 := rfl
/-- Underlying positive square matrix $a \in \mathrm{M}_n(A)$ of $X = (n, a)$. -/
def mat (X : MatrixPositive A) : CStarMatrix (Fin X.size) (Fin X.size) A := X.1.2
/-- Definitional equation for `MatrixPositive.mat`. -/
lemma mat_def (X : MatrixPositive A) : X.mat = X.1.2 := rfl
/-- Positivity proof $0 \le X.\mathrm{mat}$ in `CStarMatrix (Fin X.size) (Fin X.size) A`. -/
lemma nonneg (X : MatrixPositive A) : 0 ≤ X.mat := X.2
/-- Self-adjointness of `X.mat` for any $X \in \mathrm{MatrixPositive}(A)$. -/
lemma isSelfAdjoint_mat (X : MatrixPositive A) : IsSelfAdjoint X.mat := X.nonneg.isSelfAdjoint
/-- Conjugate-transpose invariance of `X.mat` for $X \in \mathrm{MatrixPositive}(A)$. -/
@[simp] lemma conjTranspose_mat (X : MatrixPositive A) : X.mat.conjTranspose = X.mat :=
  X.isSelfAdjoint_mat.star_eq

/-- Construct a `MatrixPositive A` from $a \in \mathrm{M}_n(A)$ and `ha : 0 ≤ a`. -/
def mk {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) : MatrixPositive A := ⟨⟨n, a⟩, ha⟩
/-- Definitional equation for `MatrixPositive.mk`. -/
lemma mk_def {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) : mk a ha = ⟨⟨n, a⟩, ha⟩ :=
  rfl
/-- The matrix dimension of `mk a ha` is $n$. -/
@[simp, grind =] lemma size_mk {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) :
    (mk a ha).size = n := rfl
/-- The underlying matrix of `mk a ha` is $a$. -/
@[simp, grind =] lemma mat_mk {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) :
    (mk a ha).mat = a := rfl
/-- Eta-reduction reconstructing a `MatrixPositive A` from its matrix and positivity proof. -/
@[simp] lemma mk_mat (X : MatrixPositive A) : mk X.mat X.nonneg = X := rfl

/-- Equality of `MatrixPositive` elements from matching sizes and `Fin.cast`-aligned entries. -/
lemma eq_of_size_eq {X Y : MatrixPositive A} (hsize : X.size = Y.size)
    (hmat : ∀ i j : Fin X.size, X.mat i j = Y.mat (i.cast hsize) (j.cast hsize)) : X = Y := by
  rcases X with ⟨⟨m, a⟩, ha⟩; rcases Y with ⟨⟨n, b⟩, hb⟩
  dsimp [size, mat] at hsize hmat; subst hsize
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (CStarMatrix.ext hmat)))

/-- Extensionality characterization for `MatrixPositive A`. -/
lemma ext_iff {X Y : MatrixPositive A} :
    X = Y ↔ ∃ hsize : X.size = Y.size,
      ∀ i j : Fin X.size, X.mat i j = Y.mat (i.cast hsize) (j.cast hsize) :=
  ⟨fun h ↦ h ▸ ⟨rfl, fun _ _ ↦ rfl⟩, fun ⟨hsize, hmat⟩ ↦ eq_of_size_eq hsize hmat⟩

/-- Same-size `MatrixPositive` elements are equal iff their underlying matrices are equal. -/
@[simp] lemma mk_eq_mk_iff {n : ℕ} {a b : CStarMatrix (Fin n) (Fin n) A}
    {ha : 0 ≤ a} {hb : 0 ≤ b} : mk a ha = mk b hb ↔ a = b :=
  ⟨fun h ↦ CStarMatrix.ext fun i j ↦ (ext_iff.mp h).2 i j, fun h ↦ by subst h; rfl⟩

/-- The level-$0$ zero positive matrix $(0, 0_0)$. -/
def zero : MatrixPositive A := mk (0 : CStarMatrix (Fin 0) (Fin 0) A) le_rfl
/-- Definitional equation for `MatrixPositive.zero`. -/
lemma zero_def : (zero : MatrixPositive A) = mk (0 : CStarMatrix (Fin 0) (Fin 0) A) le_rfl := rfl
/-- Zero instance on `MatrixPositive A` given by `MatrixPositive.zero`. -/
instance instZero : Zero (MatrixPositive A) := ⟨zero⟩
/-- The dimension of `MatrixPositive.zero` is $0$. -/
@[simp, grind =] lemma size_zero : (zero : MatrixPositive A).size = 0 := rfl
/-- The underlying matrix of `MatrixPositive.zero` is $0$. -/
@[simp, grind =] lemma mat_zero : (zero : MatrixPositive A).mat = 0 := rfl
/-- The `0` notation on `MatrixPositive A` coincides with `MatrixPositive.zero`. -/
@[simp] lemma zero_eq_zero : (0 : MatrixPositive A) = zero := rfl
/-- The $n \times n$ zero positive matrix $(n, 0_n)$. -/
def zeroOfSize (n : ℕ) : MatrixPositive A := mk (0 : CStarMatrix (Fin n) (Fin n) A) le_rfl
/-- Definitional equation for `MatrixPositive.zeroOfSize`. -/
lemma zeroOfSize_def (n : ℕ) :
    (zeroOfSize n : MatrixPositive A) = mk (0 : CStarMatrix (Fin n) (Fin n) A) le_rfl := rfl
/-- The dimension of `zeroOfSize n` is $n$. -/
@[simp, grind =] lemma size_zeroOfSize (n : ℕ) : (zeroOfSize n : MatrixPositive A).size = n := rfl
/-- The underlying matrix of `zeroOfSize n` is $0$. -/
@[simp, grind =] lemma mat_zeroOfSize (n : ℕ) : (zeroOfSize n : MatrixPositive A).mat = 0 := rfl
/-- At dimension $0$, `zeroOfSize 0` coincides with `zero`. -/
@[simp] lemma zeroOfSize_zero : (zeroOfSize 0 : MatrixPositive A) = zero := rfl
/-- Positivity of a $1 \times 1$ `CStarMatrix` formed from a positive element $a \in A_+$. -/
lemma nonneg_ofMatrix_finOne {a : A} (ha : 0 ≤ a) :
    0 ≤ (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a) : CStarMatrix (Fin 1) (Fin 1) A) := by
  have heq : (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a) :
      CStarMatrix (Fin 1) (Fin 1) A) = CStarMatrix.toOneByOne (Fin 1) ℂ A a := by ext; rfl
  rw [heq]; exact map_nonneg (CStarMatrix.toOneByOne (Fin 1) ℂ A).toNonUnitalStarAlgHom ha
/-- Embed a positive element $a \in A_+$ as the $1 \times 1$ positive matrix $(1, (a))$. -/
def ofLevelOne (a : A) (ha : 0 ≤ a) : MatrixPositive A :=
  mk (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a)) (nonneg_ofMatrix_finOne ha)
/-- Definitional equation for `MatrixPositive.ofLevelOne`. -/
lemma ofLevelOne_def (a : A) (ha : 0 ≤ a) :
    ofLevelOne a ha =
      mk (CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a)) (nonneg_ofMatrix_finOne ha) := rfl
/-- The dimension of `ofLevelOne a ha` is $1$. -/
@[simp, grind =] lemma size_ofLevelOne (a : A) (ha : 0 ≤ a) : (ofLevelOne a ha).size = 1 := rfl
/-- The underlying matrix of `ofLevelOne a ha` is the $1 \times 1$ matrix with entry $a$. -/
@[simp, grind =] lemma mat_ofLevelOne (a : A) (ha : 0 ≤ a) :
    (ofLevelOne a ha).mat = CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a) := rfl
/-- Diagonal `CStarMatrix` formed from nonnegative diagonal entries is nonnegative. -/
lemma nonneg_ofMatrix_diagonal {k : ℕ} {f : Fin k → A} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ (CStarMatrix.ofMatrix (Matrix.diagonal f) : CStarMatrix (Fin k) (Fin k) A) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  refine Finset.sum_nonneg fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp only [CStarMatrix.ofMatrix_apply, Matrix.diagonal_apply_eq]
    exact star_left_conjugate_nonneg (hf i) (x i)
  · intro j _ hji; simp [Matrix.diagonal_apply_ne _ hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Block-diagonal direct sums of positive `CStarMatrix` elements remain positive. -/
lemma nonneg_ofMatrix_finBlockDiag {m n : ℕ}
    {a : CStarMatrix (Fin m) (Fin m) A} {b : CStarMatrix (Fin n) (Fin n) A}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ (CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a) (CStarMatrix.ofMatrix.symm b)) :
        CStarMatrix (Fin (m + n)) (Fin (m + n)) A) := by
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]; intro x
  have hsplit :
      (∑ i : Fin (m + n), ∑ j : Fin (m + n),
        star (x i) *
          (CStarMatrix.ofMatrix (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a)
            (CStarMatrix.ofMatrix.symm b)) : CStarMatrix (Fin (m + n)) (Fin (m + n)) A) i j *
          x j) =
      (∑ i₁ : Fin m, ∑ j₁ : Fin m,
        star (x (Fin.castAdd n i₁)) * a i₁ j₁ * x (Fin.castAdd n j₁)) +
      (∑ i₂ : Fin n, ∑ j₂ : Fin n,
        star (x (Fin.natAdd m i₂)) * b i₂ j₂ * x (Fin.natAdd m j₂)) := by
    simp_rw [Fin.sum_univ_add]
    simp only [CStarMatrix.ofMatrix_apply, Matrix.finBlockDiag_castAdd_castAdd,
      Matrix.finBlockDiag_castAdd_natAdd, Matrix.finBlockDiag_natAdd_castAdd,
      Matrix.finBlockDiag_natAdd_natAdd, CStarMatrix.ofMatrix_symm_apply,
      mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [hsplit]
  exact add_nonneg (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp ha _)
    (CStarMatrix.nonneg_iff_forall_sum_nonneg.mp hb _)

/-- Orthogonal block-diagonal direct sum $(m + n, a \oplus b)$ of $X = (m, a)$ and $Y = (n, b)$. -/
def blockSum (X Y : MatrixPositive A) : MatrixPositive A :=
  mk (CStarMatrix.ofMatrix
    (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm X.mat) (CStarMatrix.ofMatrix.symm Y.mat)))
    (nonneg_ofMatrix_finBlockDiag X.nonneg Y.nonneg)
/-- Definitional equation for `MatrixPositive.blockSum`. -/
lemma blockSum_def (X Y : MatrixPositive A) :
    X.blockSum Y = mk (CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm X.mat) (CStarMatrix.ofMatrix.symm Y.mat)))
      (nonneg_ofMatrix_finBlockDiag X.nonneg Y.nonneg) := rfl
/-- The dimension of `X.blockSum Y` is `X.size + Y.size`. -/
@[simp, grind =] lemma size_blockSum (X Y : MatrixPositive A) :
    (X.blockSum Y).size = X.size + Y.size := rfl
/-- The underlying matrix of `X.blockSum Y` is `Matrix.finBlockDiag` of `X.mat` and `Y.mat`. -/
@[simp, grind =] lemma mat_blockSum (X Y : MatrixPositive A) :
    (X.blockSum Y).mat = CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm X.mat)
        (CStarMatrix.ofMatrix.symm Y.mat)) := rfl

/-- Zero-pad $X = (m, a)$ by $k$ lower-right zero rows and columns to $(m + k, a \oplus 0_k)$. -/
def pad (X : MatrixPositive A) (k : ℕ) : MatrixPositive A := X.blockSum (zeroOfSize k)
/-- Definitional equation for `MatrixPositive.pad`. -/
lemma pad_def (X : MatrixPositive A) (k : ℕ) : X.pad k = X.blockSum (zeroOfSize k) := rfl
/-- The dimension of `X.pad k` is `X.size + k`. -/
@[simp, grind =] lemma size_pad (X : MatrixPositive A) (k : ℕ) : (X.pad k).size = X.size + k := rfl
/-- The underlying matrix of `X.pad k` is `X.mat ⊕ 0_k`. -/
@[simp, grind =] lemma mat_pad (X : MatrixPositive A) (k : ℕ) :
    (X.pad k).mat = CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm X.mat) (0 : Matrix (Fin k) (Fin k) A)) := rfl

/-- Reindex a positive matrix along a dimension equality `X.size = N`. -/
def castSize (X : MatrixPositive A) {N : ℕ} (h : X.size = N) : MatrixPositive A :=
  mk (CStarMatrix.reindexₐ ℂ A (finCongr h) X.mat)
    (map_nonneg (CStarMatrix.reindexₐ ℂ A (finCongr h)).toNonUnitalStarAlgHom X.nonneg)
/-- Definitional equation for `MatrixPositive.castSize`. -/
lemma castSize_def (X : MatrixPositive A) {N : ℕ} (h : X.size = N) :
    X.castSize h = mk (CStarMatrix.reindexₐ ℂ A (finCongr h) X.mat)
      (map_nonneg (CStarMatrix.reindexₐ ℂ A (finCongr h)).toNonUnitalStarAlgHom X.nonneg) := rfl
/-- The dimension of `X.castSize h` is $N$. -/
@[simp, grind =] lemma size_castSize (X : MatrixPositive A) {N : ℕ} (h : X.size = N) :
    (X.castSize h).size = N := rfl
/-- Entrywise evaluation of `(X.castSize h).mat`. -/
@[simp, grind =] lemma mat_castSize_apply (X : MatrixPositive A) {N : ℕ} (h : X.size = N)
    (i j : Fin N) : (X.castSize h).mat i j = X.mat (i.cast h.symm) (j.cast h.symm) := rfl
/-- Dimension casting along `rfl` is the identity on `MatrixPositive A`. -/
@[simp] lemma castSize_rfl (X : MatrixPositive A) : X.castSize rfl = X :=
  eq_of_size_eq rfl fun _ _ ↦ rfl

/-- Zero-pad $X = (m, a)$ ($m \le N$) to an $N \times N$ positive matrix. -/
def padTo (X : MatrixPositive A) (N : ℕ) (h : X.size ≤ N) : MatrixPositive A :=
  (X.pad (N - X.size)).castSize (Nat.add_sub_of_le h)
/-- Definitional equation for `MatrixPositive.padTo`. -/
lemma padTo_def (X : MatrixPositive A) (N : ℕ) (h : X.size ≤ N) :
    X.padTo N h = (X.pad (N - X.size)).castSize (Nat.add_sub_of_le h) := rfl
/-- The dimension of `X.padTo N h` is $N$. -/
@[simp, grind =] lemma size_padTo (X : MatrixPositive A) (N : ℕ) (h : X.size ≤ N) :
    (X.padTo N h).size = N := rfl

/-- Entrywise pushforward of a positive matrix along a non-unital $*$-algebra homomorphism. -/
def map (φ : A →⋆ₙₐ[ℂ] B) (X : MatrixPositive A) : MatrixPositive B :=
  mk (CStarMatrix.mapₙₐ φ X.mat) (map_nonneg (CStarMatrix.mapₙₐ φ) X.nonneg)
/-- Definitional equation for `MatrixPositive.map`. -/
lemma map_def (φ : A →⋆ₙₐ[ℂ] B) (X : MatrixPositive A) :
    X.map φ = mk (CStarMatrix.mapₙₐ φ X.mat) (map_nonneg (CStarMatrix.mapₙₐ φ) X.nonneg) := rfl
/-- Pushing forward along $\varphi$ preserves matrix dimension. -/
@[simp, grind =] lemma size_map (φ : A →⋆ₙₐ[ℂ] B) (X : MatrixPositive A) :
    (X.map φ).size = X.size := rfl
/-- Pushing forward along $\varphi$ applies `CStarMatrix.mapₙₐ φ` to `X.mat`. -/
@[simp, grind =] lemma mat_map (φ : A →⋆ₙₐ[ℂ] B) (X : MatrixPositive A) :
    (X.map φ).mat = CStarMatrix.mapₙₐ φ X.mat := rfl
/-- Pushing forward `zero` yields `zero`. -/
@[simp] lemma map_zero (φ : A →⋆ₙₐ[ℂ] B) : (zero : MatrixPositive A).map φ = zero :=
  eq_of_size_eq rfl fun i _ ↦ i.elim0
/-- Pushing forward along $\varphi$ commutes with `blockSum`. -/
@[simp] lemma map_blockSum (φ : A →⋆ₙₐ[ℂ] B) (X Y : MatrixPositive A) :
    (X.blockSum Y).map φ = (X.map φ).blockSum (Y.map φ) := by
  refine eq_of_size_eq rfl fun i j ↦ ?_
  change φ ((X.blockSum Y).mat i j) =
    Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm (CStarMatrix.mapₙₐ φ X.mat))
      (CStarMatrix.ofMatrix.symm (CStarMatrix.mapₙₐ φ Y.mat)) i j
  refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
    (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
    simp [mat_blockSum]

end Basic

end MatrixPositive

/-! ### Stabilized Cuntz Subequivalence and Equivalence on $\mathrm{M}_\infty(A)_+$ -/

section StablyCuntz
variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Stabilized Cuntz subequivalence $X \precsim Y$ between dimension-indexed positive matrices via
rectangular approximate compressions $\|V Y V^* - X\| < \varepsilon$. -/
def StablyCuntzSubequiv (X Y : MatrixPositive A) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : CStarMatrix (Fin X.size) (Fin Y.size) A,
    ‖V * Y.mat * V.conjTranspose - X.mat‖ < ε
/-- Definitional equation for `StablyCuntzSubequiv`. -/
lemma stablyCuntzSubequiv_def (X Y : MatrixPositive A) :
    StablyCuntzSubequiv X Y =
      ∀ ε : ℝ, 0 < ε → ∃ V : CStarMatrix (Fin X.size) (Fin Y.size) A,
        ‖V * Y.mat * V.conjTranspose - X.mat‖ < ε := rfl
/-- Defining characterization of `StablyCuntzSubequiv`. -/
@[grind =] lemma stablyCuntzSubequiv_iff {X Y : MatrixPositive A} :
    StablyCuntzSubequiv X Y ↔
      ∀ ε : ℝ, 0 < ε → ∃ V : CStarMatrix (Fin X.size) (Fin Y.size) A,
        ‖V * Y.mat * V.conjTranspose - X.mat‖ < ε := Iff.rfl

/-- Stabilized Cuntz equivalence $X \sim Y$: mutual stabilized Cuntz subequivalence. -/
def StablyCuntzEquiv (X Y : MatrixPositive A) : Prop :=
  StablyCuntzSubequiv X Y ∧ StablyCuntzSubequiv Y X
/-- Definitional equation for `StablyCuntzEquiv`. -/
lemma stablyCuntzEquiv_def (X Y : MatrixPositive A) :
    StablyCuntzEquiv X Y = (StablyCuntzSubequiv X Y ∧ StablyCuntzSubequiv Y X) := rfl
/-- Characterization of `StablyCuntzEquiv` as mutual `StablyCuntzSubequiv`. -/
@[grind =] lemma stablyCuntzEquiv_iff {X Y : MatrixPositive A} :
    StablyCuntzEquiv X Y ↔ StablyCuntzSubequiv X Y ∧ StablyCuntzSubequiv Y X := Iff.rfl
/-- Symmetry of stabilized Cuntz equivalence. -/
theorem StablyCuntzEquiv.symm {X Y : MatrixPositive A} (h : StablyCuntzEquiv X Y) :
    StablyCuntzEquiv Y X := ⟨h.2, h.1⟩

/-- At common matrix size $n$, rectangular `StablyCuntzSubequiv` coincides with square
`CStarAlgebra.CuntzSubequiv` on `CStarMatrix (Fin n) (Fin n) A`. -/
theorem stablyCuntzSubequiv_mk_iff {n : ℕ} {a b : CStarMatrix (Fin n) (Fin n) A}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    StablyCuntzSubequiv (MatrixPositive.mk a ha) (MatrixPositive.mk b hb) ↔
      CStarAlgebra.CuntzSubequiv a b := by
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨V, hV⟩ := h ε hε
    let V' : CStarMatrix (Fin n) (Fin n) A := V
    have hV' : ‖V' * b * V'.conjTranspose - a‖ < ε := hV
    refine ⟨V'.conjTranspose, ?_⟩
    rw [CStarMatrix.star_eq_conjTranspose, CStarMatrix.conjTranspose_conjTranspose]
    exact hV'
  · obtain ⟨d, hd⟩ := h ε hε
    refine ⟨d.conjTranspose, ?_⟩
    change ‖d.conjTranspose * b * d.conjTranspose.conjTranspose - a‖ < ε
    rw [CStarMatrix.conjTranspose_conjTranspose, ← CStarMatrix.star_eq_conjTranspose]
    exact hd

/-- At common matrix size $n$, `StablyCuntzEquiv` coincides with `CStarAlgebra.CuntzEquiv`. -/
theorem stablyCuntzEquiv_mk_iff {n : ℕ} {a b : CStarMatrix (Fin n) (Fin n) A}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    StablyCuntzEquiv (MatrixPositive.mk a ha) (MatrixPositive.mk b hb) ↔
      CStarAlgebra.CuntzEquiv a b := by
  rw [stablyCuntzEquiv_iff, CStarAlgebra.cuntzEquiv_iff, stablyCuntzSubequiv_mk_iff,
    stablyCuntzSubequiv_mk_iff]

/-- Level-$1$ `StablyCuntzSubequiv` coincides with `CStarAlgebra.CuntzSubequiv` in $A$. -/
theorem stablyCuntzSubequiv_ofLevelOne_iff {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    StablyCuntzSubequiv (MatrixPositive.ofLevelOne a ha) (MatrixPositive.ofLevelOne b hb) ↔
      CStarAlgebra.CuntzSubequiv a b := by
  rw [MatrixPositive.ofLevelOne_def, MatrixPositive.ofLevelOne_def, stablyCuntzSubequiv_mk_iff]
  have ha1 : CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ a) =
      CStarMatrix.toOneByOne (Fin 1) ℂ A a := by ext; rfl
  have hb1 : CStarMatrix.ofMatrix (Matrix.of fun _ _ : Fin 1 ↦ b) =
      CStarMatrix.toOneByOne (Fin 1) ℂ A b := by ext; rfl
  rw [ha1, hb1]; exact CStarAlgebra.cuntzSubequiv_map_equiv_iff (CStarMatrix.toOneByOne (Fin 1) ℂ A)

/-- Reflexivity of `StablyCuntzSubequiv` on `MatrixPositive A`. -/
theorem StablyCuntzSubequiv.refl (X : MatrixPositive A) : StablyCuntzSubequiv X X := by
  rw [← X.mk_mat]; exact (stablyCuntzSubequiv_mk_iff X.nonneg X.nonneg).mpr (.refl X.nonneg)

/-- Reflexivity of `StablyCuntzEquiv` on `MatrixPositive A`. -/
theorem StablyCuntzEquiv.refl (X : MatrixPositive A) : StablyCuntzEquiv X X := ⟨.refl X, .refl X⟩

/-- Transitivity of `StablyCuntzSubequiv` via composition of rectangular compressions. -/
theorem StablyCuntzSubequiv.trans {X Y Z : MatrixPositive A}
    (hXY : StablyCuntzSubequiv X Y) (hYZ : StablyCuntzSubequiv Y Z) :
    StablyCuntzSubequiv X Z := by
  intro ε hε
  obtain ⟨V, hV⟩ := hXY (ε / 2) (half_pos hε)
  obtain ⟨W, hW⟩ := hYZ (ε / (2 * (‖V‖ ^ 2 + 1))) (div_pos hε (by positivity))
  refine ⟨V * W, ?_⟩
  have hdecomp :
      (V * W) * Z.mat * (V * W).conjTranspose - X.mat =
        V * (W * Z.mat * W.conjTranspose - Y.mat) * V.conjTranspose +
          (V * Y.mat * V.conjTranspose - X.mat) := by
    have hmul : (V * W) * Z.mat * (V * W).conjTranspose =
        V * (W * Z.mat * W.conjTranspose) * V.conjTranspose := by
      refine congrArg CStarMatrix.ofMatrix ?_
      change ((CStarMatrix.ofMatrix.symm V * CStarMatrix.ofMatrix.symm W) *
          CStarMatrix.ofMatrix.symm Z.mat) *
        (CStarMatrix.ofMatrix.symm V * CStarMatrix.ofMatrix.symm W)ᴴ =
        (CStarMatrix.ofMatrix.symm V *
          (CStarMatrix.ofMatrix.symm W * CStarMatrix.ofMatrix.symm Z.mat *
            (CStarMatrix.ofMatrix.symm W)ᴴ)) *
        (CStarMatrix.ofMatrix.symm V)ᴴ
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    have hsub : V * (W * Z.mat * W.conjTranspose - Y.mat) * V.conjTranspose =
        V * (W * Z.mat * W.conjTranspose) * V.conjTranspose -
          V * Y.mat * V.conjTranspose := by
      ext i j
      simp [CStarMatrix.mul_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hmul, hsub]; abel
  have hterm1 : ‖V * (W * Z.mat * W.conjTranspose - Y.mat) * V.conjTranspose‖ ≤ ε / 2 :=
    calc ‖V * (W * Z.mat * W.conjTranspose - Y.mat) * V.conjTranspose‖
        ≤ ‖V * (W * Z.mat * W.conjTranspose - Y.mat)‖ * ‖V.conjTranspose‖ :=
          CStarMatrix.norm_mul_le _ _
      _ ≤ (‖V‖ * ‖W * Z.mat * W.conjTranspose - Y.mat‖) * ‖V.conjTranspose‖ :=
          mul_le_mul_of_nonneg_right (CStarMatrix.norm_mul_le _ _) (norm_nonneg _)
      _ = ‖V‖ ^ 2 * ‖W * Z.mat * W.conjTranspose - Y.mat‖ := by
          rw [CStarMatrix.norm_conjTranspose]; ring
      _ ≤ (‖V‖ ^ 2 + 1) * (ε / (2 * (‖V‖ ^ 2 + 1))) :=
          mul_le_mul (by linarith) hW.le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by
          have hne : ‖V‖ ^ 2 + 1 ≠ 0 := by positivity
          calc (‖V‖ ^ 2 + 1) * (ε / (2 * (‖V‖ ^ 2 + 1)))
              = (‖V‖ ^ 2 + 1) * ((ε / 2) / (‖V‖ ^ 2 + 1)) := by
                rw [div_div, mul_comm 2 (‖V‖ ^ 2 + 1)]
            _ = ε / 2 := mul_div_cancel₀ (ε / 2) hne
  exact hdecomp ▸ (norm_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hterm1 hV).trans_eq (add_halves ε))

/-- Transitivity of `StablyCuntzEquiv`. -/
theorem StablyCuntzEquiv.trans {X Y Z : MatrixPositive A}
    (hXY : StablyCuntzEquiv X Y) (hYZ : StablyCuntzEquiv Y Z) : StablyCuntzEquiv X Z :=
  ⟨hXY.1.trans hYZ.1, hYZ.2.trans hXY.2⟩

variable (A) in
/-- Equivalence relation (`Setoid`) on `MatrixPositive A` induced by `StablyCuntzEquiv`. -/
def matrixPositiveSetoid : Setoid (MatrixPositive A) where
  r := StablyCuntzEquiv
  iseqv := { refl := StablyCuntzEquiv.refl, symm := StablyCuntzEquiv.symm,
             trans := StablyCuntzEquiv.trans }

/-- Equivalence relation characterization for `matrixPositiveSetoid`. -/
@[simp, grind =] lemma matrixPositiveSetoid_rel_iff {X Y : MatrixPositive A} :
    (matrixPositiveSetoid A).r X Y ↔ StablyCuntzEquiv X Y := Iff.rfl

/-- Every zero matrix is Cuntz subequivalent to every positive matrix: $0_m \precsim Y$. -/
theorem stablyCuntzSubequiv_zeroOfSize_left (m : ℕ) (Y : MatrixPositive A) :
    StablyCuntzSubequiv (MatrixPositive.zeroOfSize m) Y := by
  rcases Y with ⟨⟨n, b⟩, hb⟩
  intro ε hε
  refine ⟨(0 : CStarMatrix (Fin m) (Fin n) A), ?_⟩
  have hz : (0 : CStarMatrix (Fin m) (Fin n) A) * b *
      (0 : CStarMatrix (Fin m) (Fin n) A).conjTranspose -
      (0 : CStarMatrix (Fin m) (Fin m) A) = 0 := by ext; simp
  change ‖(0 : CStarMatrix (Fin m) (Fin n) A) * b *
    (0 : CStarMatrix (Fin m) (Fin n) A).conjTranspose -
    (0 : CStarMatrix (Fin m) (Fin m) A)‖ < ε
  rw [hz, norm_zero]; exact hε

/-- Zero is Cuntz subequivalent to every positive matrix: $(0, 0_0) \precsim Y$. -/
theorem stablyCuntzSubequiv_zero_left (Y : MatrixPositive A) :
    StablyCuntzSubequiv MatrixPositive.zero Y := stablyCuntzSubequiv_zeroOfSize_left 0 Y

/-- $X \precsim (m, 0_m)$ iff `X.mat = 0`. -/
@[simp] theorem stablyCuntzSubequiv_zeroOfSize_right_iff {X : MatrixPositive A} {m : ℕ} :
    StablyCuntzSubequiv X (MatrixPositive.zeroOfSize m) ↔ X.mat = 0 := by
  rcases X with ⟨⟨k, a⟩, ha⟩
  change StablyCuntzSubequiv (MatrixPositive.mk a ha) (MatrixPositive.zeroOfSize m) ↔ a = 0
  refine ⟨fun h ↦ norm_eq_zero.mp <| le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦ ?_)
    (norm_nonneg a), fun h0 ↦ fun ε hε ↦ ⟨(0 : CStarMatrix (Fin k) (Fin m) A), ?_⟩⟩
  · obtain ⟨V, hV⟩ := h ε hε
    let V' : CStarMatrix (Fin k) (Fin m) A := V
    have hV' : ‖V' * (0 : CStarMatrix (Fin m) (Fin m) A) * V'.conjTranspose - a‖ < ε := hV
    have hz : V' * (0 : CStarMatrix (Fin m) (Fin m) A) * V'.conjTranspose - a = -a := by ext; simp
    rw [hz, norm_neg] at hV'; linarith
  · change ‖(0 : CStarMatrix (Fin k) (Fin m) A) * (0 : CStarMatrix (Fin m) (Fin m) A) *
      (0 : CStarMatrix (Fin k) (Fin m) A).conjTranspose - a‖ < ε
    have hz : (0 : CStarMatrix (Fin k) (Fin m) A) * (0 : CStarMatrix (Fin m) (Fin m) A) *
        (0 : CStarMatrix (Fin k) (Fin m) A).conjTranspose - a = 0 := by rw [h0]; ext; simp
    rw [hz, norm_zero]; exact hε

/-- Every $m \times m$ zero matrix $(m, 0_m)$ is stably Cuntz equivalent to $(0, 0_0)$. -/
theorem stablyCuntzEquiv_zeroOfSize (m : ℕ) :
    StablyCuntzEquiv (MatrixPositive.zeroOfSize m : MatrixPositive A) MatrixPositive.zero :=
  ⟨stablyCuntzSubequiv_zeroOfSize_left m _, stablyCuntzSubequiv_zero_left _⟩

/-- Dimension casting `X.castSize h` preserves the stabilized Cuntz equivalence class. -/
theorem stablyCuntzEquiv_castSize (X : MatrixPositive A) {N : ℕ} (h : X.size = N) :
    StablyCuntzEquiv (X.castSize h) X := by
  subst h
  rw [MatrixPositive.castSize_rfl]
  exact StablyCuntzEquiv.refl X

/-- Upper-left zero-padding $(m, a) \mapsto (m + k, a \oplus 0_k)$ preserves stabilized Cuntz
equivalence. -/
theorem stablyCuntzEquiv_pad (X : MatrixPositive A) (k : ℕ) :
    StablyCuntzEquiv (X.pad k) X := by
  rcases X with ⟨⟨m, a⟩, ha⟩
  change StablyCuntzEquiv ((MatrixPositive.mk a ha).pad k) (MatrixPositive.mk a ha)
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨d, hd⟩ := StablyCuntzSubequiv.refl (MatrixPositive.mk a ha) ε hε
    let d' : CStarMatrix (Fin m) (Fin m) A := d
    have hd' : ‖d' * a * d'.conjTranspose - a‖ < ε := hd
    let V0 : Matrix (Fin (m + k)) (Fin m) A :=
      Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ d' i₁ j) (fun _ ↦ 0) i
    refine ⟨CStarMatrix.ofMatrix V0, ?_⟩
    change ‖(CStarMatrix.ofMatrix V0 : CStarMatrix (Fin (m + k)) (Fin m) A) * a *
        (CStarMatrix.ofMatrix V0 : CStarMatrix (Fin (m + k)) (Fin m) A).conjTranspose -
      CStarMatrix.ofMatrix (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a)
        (0 : Matrix (Fin k) (Fin k) A))‖ < ε
    have heq : (CStarMatrix.ofMatrix V0 : CStarMatrix (Fin (m + k)) (Fin m) A) * a *
          (CStarMatrix.ofMatrix V0 : CStarMatrix (Fin (m + k)) (Fin m) A).conjTranspose -
        CStarMatrix.ofMatrix (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a)
          (0 : Matrix (Fin k) (Fin k) A)) =
        CStarMatrix.ofMatrix (Matrix.finBlockDiag
          (CStarMatrix.ofMatrix.symm (d' * a * d'.conjTranspose - a))
          (0 : Matrix (Fin k) (Fin k) A)) := by
      refine congrArg CStarMatrix.ofMatrix (Matrix.ext fun i j ↦ ?_)
      change (V0 * CStarMatrix.ofMatrix.symm a * V0ᴴ -
          Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a) (0 : Matrix (Fin k) (Fin k) A)) i j =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm (d' * a * d'.conjTranspose - a))
          (0 : Matrix (Fin k) (Fin k) A) i j
      refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
        (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
      · simp only [V0, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fin.addCases_left,
          Matrix.conjTranspose_apply, CStarMatrix.ofMatrix_symm_apply,
          Matrix.finBlockDiag_castAdd_castAdd, CStarMatrix.sub_apply, CStarMatrix.mul_apply,
          CStarMatrix.conjTranspose_apply]
      · simp [V0, Matrix.mul_apply]
      · simp [V0, Matrix.mul_apply]
      · simp [V0, Matrix.mul_apply]
    rw [heq, CStarMatrix.norm_ofMatrix_finBlockDiag]; simpa [norm_nonneg] using hd'
  · obtain ⟨d, hd⟩ := StablyCuntzSubequiv.refl (MatrixPositive.mk a ha) ε hε
    let d' : CStarMatrix (Fin m) (Fin m) A := d
    have hd' : ‖d' * a * d'.conjTranspose - a‖ < ε := hd
    let V0 : Matrix (Fin m) (Fin (m + k)) A :=
      Matrix.of fun i j ↦ Fin.addCases (fun j₁ ↦ d' i j₁) (fun _ ↦ 0) j
    refine ⟨CStarMatrix.ofMatrix V0, ?_⟩
    change ‖(CStarMatrix.ofMatrix V0 : CStarMatrix (Fin m) (Fin (m + k)) A) *
        CStarMatrix.ofMatrix (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a)
          (0 : Matrix (Fin k) (Fin k) A)) *
        (CStarMatrix.ofMatrix V0 : CStarMatrix (Fin m) (Fin (m + k)) A).conjTranspose - a‖ < ε
    have heq : (CStarMatrix.ofMatrix V0 : CStarMatrix (Fin m) (Fin (m + k)) A) *
        CStarMatrix.ofMatrix (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a)
          (0 : Matrix (Fin k) (Fin k) A)) *
        (CStarMatrix.ofMatrix V0 : CStarMatrix (Fin m) (Fin (m + k)) A).conjTranspose =
        d' * a * d'.conjTranspose := by
      refine congrArg CStarMatrix.ofMatrix (Matrix.ext fun i j ↦ ?_)
      change (V0 * Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm a)
          (0 : Matrix (Fin k) (Fin k) A) * V0ᴴ) i j = (d' * a * d'.conjTranspose) i j
      simp only [V0, Matrix.mul_apply, CStarMatrix.mul_apply, Matrix.conjTranspose_apply,
        CStarMatrix.conjTranspose_apply, Matrix.of_apply]
      simp_rw [Fin.sum_univ_add]
      simp
    rwa [heq]

/-- Zero-padding to any ambient level $N \ge X.\mathrm{size}$ preserves `StablyCuntzEquiv`. -/
theorem stablyCuntzEquiv_padTo (X : MatrixPositive A) (N : ℕ) (h : X.size ≤ N) :
    StablyCuntzEquiv (X.padTo N h) X :=
  (stablyCuntzEquiv_castSize (X.pad (N - X.size)) (Nat.add_sub_of_le h)).trans
    (stablyCuntzEquiv_pad X (N - X.size))

/-- Rectangular-to-square padding characterization: for any ambient size $N \ge m, n$,
$X \precsim Y$ iff `CStarAlgebra.CuntzSubequiv` holds on the $N \times N$ zero-padded matrices. -/
theorem stablyCuntzSubequiv_iff_cuntzSubequiv_padTo {X Y : MatrixPositive A}
    (N : ℕ) (hX : X.size ≤ N) (hY : Y.size ≤ N) :
    StablyCuntzSubequiv X Y ↔
      CStarAlgebra.CuntzSubequiv (X.padTo N hX).mat (Y.padTo N hY).mat := by
  let aN : CStarMatrix (Fin N) (Fin N) A := (X.padTo N hX).mat
  let bN : CStarMatrix (Fin N) (Fin N) A := (Y.padTo N hY).mat
  have haN : 0 ≤ aN := (X.padTo N hX).nonneg
  have hbN : 0 ≤ bN := (Y.padTo N hY).nonneg
  have hmkX : MatrixPositive.mk aN haN = X.padTo N hX := rfl
  have hmkY : MatrixPositive.mk bN hbN = Y.padTo N hY := rfl
  change StablyCuntzSubequiv X Y ↔ CStarAlgebra.CuntzSubequiv aN bN
  rw [← stablyCuntzSubequiv_mk_iff haN hbN, hmkX, hmkY]
  exact ⟨fun h ↦ (stablyCuntzEquiv_padTo X N hX).1.trans
    (h.trans (stablyCuntzEquiv_padTo Y N hY).2),
    fun h ↦ (stablyCuntzEquiv_padTo X N hX).2.trans
      (h.trans (stablyCuntzEquiv_padTo Y N hY).1)⟩

/-- Rectangular-vs-square equivalence at $\max(X.\mathrm{size}, Y.\mathrm{size})$. -/
theorem stablyCuntzSubequiv_iff_cuntzSubequiv_max {X Y : MatrixPositive A} :
    StablyCuntzSubequiv X Y ↔
      CStarAlgebra.CuntzSubequiv
        (X.padTo (max X.size Y.size) (le_max_left _ _)).mat
        (Y.padTo (max X.size Y.size) (le_max_right _ _)).mat :=
  stablyCuntzSubequiv_iff_cuntzSubequiv_padTo (max X.size Y.size)
    (le_max_left _ _) (le_max_right _ _)

/-- Block-diagonal direct sums preserve `StablyCuntzSubequiv` in both arguments. -/
theorem StablyCuntzSubequiv.blockSum {X₁ X₂ Y₁ Y₂ : MatrixPositive A}
    (h₁ : StablyCuntzSubequiv X₁ Y₁) (h₂ : StablyCuntzSubequiv X₂ Y₂) :
    StablyCuntzSubequiv (X₁.blockSum X₂) (Y₁.blockSum Y₂) := by
  rcases X₁ with ⟨⟨m₁, x₁⟩, hx₁⟩; rcases X₂ with ⟨⟨m₂, x₂⟩, hx₂⟩
  rcases Y₁ with ⟨⟨n₁, y₁⟩, hy₁⟩; rcases Y₂ with ⟨⟨n₂, y₂⟩, hy₂⟩
  intro ε hε
  obtain ⟨V₁, hV₁⟩ := h₁ ε hε; obtain ⟨V₂, hV₂⟩ := h₂ ε hε
  let V₁' : CStarMatrix (Fin m₁) (Fin n₁) A := V₁
  let V₂' : CStarMatrix (Fin m₂) (Fin n₂) A := V₂
  have hV₁' : ‖V₁' * y₁ * V₁'.conjTranspose - x₁‖ < ε := hV₁
  have hV₂' : ‖V₂' * y₂ * V₂'.conjTranspose - x₂‖ < ε := hV₂
  let V : CStarMatrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) A :=
    CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm V₁') (CStarMatrix.ofMatrix.symm V₂'))
  refine ⟨V, ?_⟩
  change ‖V * CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm y₁) (CStarMatrix.ofMatrix.symm y₂)) *
      V.conjTranspose -
    CStarMatrix.ofMatrix
      (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm x₁) (CStarMatrix.ofMatrix.symm x₂))‖ < ε
  have heq : V * CStarMatrix.ofMatrix
        (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm y₁) (CStarMatrix.ofMatrix.symm y₂)) *
        V.conjTranspose -
      CStarMatrix.ofMatrix
        (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm x₁) (CStarMatrix.ofMatrix.symm x₂)) =
      CStarMatrix.ofMatrix (Matrix.finBlockDiag
        (CStarMatrix.ofMatrix.symm (V₁' * y₁ * V₁'.conjTranspose - x₁))
        (CStarMatrix.ofMatrix.symm (V₂' * y₂ * V₂'.conjTranspose - x₂))) := by
    have hconj : CStarMatrix.ofMatrix.symm V.conjTranspose =
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm V₁')ᴴ (CStarMatrix.ofMatrix.symm V₂')ᴴ :=
      Matrix.conjTranspose_finBlockDiag _ _
    refine congrArg CStarMatrix.ofMatrix ?_
    change Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm V₁') (CStarMatrix.ofMatrix.symm V₂') *
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm y₁) (CStarMatrix.ofMatrix.symm y₂) *
        CStarMatrix.ofMatrix.symm V.conjTranspose -
      Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm x₁) (CStarMatrix.ofMatrix.symm x₂) = _
    rw [hconj, Matrix.finBlockDiag_mul, Matrix.finBlockDiag_mul]
    ext i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i <;>
      simp [CStarMatrix.mul_apply, Matrix.mul_apply]
  rw [heq, CStarMatrix.norm_ofMatrix_finBlockDiag]
  simpa using ⟨hV₁', hV₂'⟩

/-- Block-diagonal direct sums preserve `StablyCuntzEquiv` in both arguments. -/
theorem StablyCuntzEquiv.blockSum {X₁ X₂ Y₁ Y₂ : MatrixPositive A}
    (h₁ : StablyCuntzEquiv X₁ Y₁) (h₂ : StablyCuntzEquiv X₂ Y₂) :
    StablyCuntzEquiv (X₁.blockSum X₂) (Y₁.blockSum Y₂) :=
  ⟨h₁.1.blockSum h₂.1, h₁.2.blockSum h₂.2⟩

/-- Left neutral law $(0 + m, 0_0 \oplus a) \sim (m, a)$ for `MatrixPositive.blockSum`. -/
theorem stablyCuntzEquiv_zero_blockSum (X : MatrixPositive A) :
    StablyCuntzEquiv (MatrixPositive.zero.blockSum X) X := by
  have hz : X.size = 0 + X.size := (Nat.zero_add X.size).symm
  have heq : MatrixPositive.zero.blockSum X = X.castSize hz := by
    refine MatrixPositive.eq_of_size_eq rfl ?_
    change ∀ i j : Fin (0 + X.size),
      Matrix.finBlockDiag (0 : Matrix (Fin 0) (Fin 0) A) (CStarMatrix.ofMatrix.symm X.mat) i j =
        X.mat (i.cast hz.symm) (j.cast hz.symm)
    exact fun i j ↦ Fin.addCases (fun i₀ ↦ i₀.elim0) (fun i₁ ↦
      Fin.addCases (fun j₀ ↦ j₀.elim0) (fun j₁ ↦ by
        rw [show (Fin.natAdd 0 i₁).cast hz.symm = i₁ from Fin.ext (by simp),
          show (Fin.natAdd 0 j₁).cast hz.symm = j₁ from Fin.ext (by simp),
          Matrix.finBlockDiag_natAdd_natAdd]
        rfl) j) i
  rw [heq]; exact stablyCuntzEquiv_castSize X hz

/-- Right neutral law $(m + 0, a \oplus 0_0) \sim (m, a)$ for `MatrixPositive.blockSum`. -/
theorem stablyCuntzEquiv_blockSum_zero (X : MatrixPositive A) :
    StablyCuntzEquiv (X.blockSum MatrixPositive.zero) X := stablyCuntzEquiv_pad X 0

/-- Commutativity $(m + n, a \oplus b) \sim (n + m, b \oplus a)$ via off-diagonal block swap. -/
theorem stablyCuntzEquiv_blockSum_comm (X Y : MatrixPositive A) :
    StablyCuntzEquiv (X.blockSum Y) (Y.blockSum X) := by
  have hsub (P Q : MatrixPositive A) : StablyCuntzSubequiv (P.blockSum Q) (Q.blockSum P) := by
    rcases P with ⟨⟨m, p⟩, hp⟩; rcases Q with ⟨⟨n, q⟩, hq⟩
    intro ε hε
    obtain ⟨dP, hdP⟩ := StablyCuntzSubequiv.refl (MatrixPositive.mk p hp) ε hε
    obtain ⟨dQ, hdQ⟩ := StablyCuntzSubequiv.refl (MatrixPositive.mk q hq) ε hε
    let dP' : CStarMatrix (Fin m) (Fin m) A := dP; let dQ' : CStarMatrix (Fin n) (Fin n) A := dQ
    have hdP' : ‖dP' * p * dP'.conjTranspose - p‖ < ε := hdP
    have hdQ' : ‖dQ' * q * dQ'.conjTranspose - q‖ < ε := hdQ
    let V0 : Matrix (Fin (m + n)) (Fin (n + m)) A :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (0 : Matrix (Fin m) (Fin n) A) (CStarMatrix.ofMatrix.symm dP')
          (CStarMatrix.ofMatrix.symm dQ') (0 : Matrix (Fin n) (Fin m) A))
    let V : CStarMatrix (Fin (m + n)) (Fin (n + m)) A := CStarMatrix.ofMatrix V0
    refine ⟨V, ?_⟩
    change ‖V * CStarMatrix.ofMatrix
        (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm q) (CStarMatrix.ofMatrix.symm p)) *
        V.conjTranspose -
      CStarMatrix.ofMatrix
        (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm p) (CStarMatrix.ofMatrix.symm q))‖ < ε
    have hVconj : CStarMatrix.ofMatrix.symm V.conjTranspose =
        Matrix.reindex finSumFinEquiv finSumFinEquiv
          (Matrix.fromBlocks (0 : Matrix (Fin n) (Fin m) A)
            (CStarMatrix.ofMatrix.symm dQ'.conjTranspose)
            (CStarMatrix.ofMatrix.symm dP'.conjTranspose) (0 : Matrix (Fin m) (Fin n) A)) := by
      change V0ᴴ = _; dsimp only [V0]
      rw [Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
        Matrix.conjTranspose_zero]; rfl
    have hprod : V * CStarMatrix.ofMatrix
          (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm q) (CStarMatrix.ofMatrix.symm p)) *
          V.conjTranspose -
        CStarMatrix.ofMatrix
          (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm p) (CStarMatrix.ofMatrix.symm q)) =
        CStarMatrix.ofMatrix (Matrix.finBlockDiag
          (CStarMatrix.ofMatrix.symm (dP' * p * dP'.conjTranspose - p))
          (CStarMatrix.ofMatrix.symm (dQ' * q * dQ'.conjTranspose - q))) := by
      refine congrArg CStarMatrix.ofMatrix ?_
      change V0 * Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm q) (CStarMatrix.ofMatrix.symm p) *
          CStarMatrix.ofMatrix.symm V.conjTranspose -
        Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm p) (CStarMatrix.ofMatrix.symm q) = _
      rw [hVconj]; dsimp only [V0]
      rw [Matrix.finBlockDiag_def, Matrix.finBlockDiag_def, Matrix.finBlockDiag_def]
      dsimp only [Matrix.reindex_apply, Equiv.symm_symm]
      rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
        Matrix.fromBlocks_multiply]
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
      ext i j; dsimp only [Matrix.sub_apply, Matrix.submatrix_apply]
      rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases hj : finSumFinEquiv.symm j with j₁ | j₂ <;>
        simp [CStarMatrix.mul_apply, Matrix.mul_apply]
    rw [hprod, CStarMatrix.norm_ofMatrix_finBlockDiag]; simpa using ⟨hdP', hdQ'⟩
  exact ⟨hsub X Y, hsub Y X⟩

omit [PartialOrder A] [StarOrderedRing A] in
private lemma finBlockDiag_assoc_entry {m n r : ℕ}
    (p : Matrix (Fin m) (Fin m) A) (q : Matrix (Fin n) (Fin n) A) (s : Matrix (Fin r) (Fin r) A)
    (hassoc : (m + n) + r = m + (n + r)) (i j : Fin (m + (n + r))) :
    Matrix.finBlockDiag (Matrix.finBlockDiag p q) s (i.cast hassoc.symm) (j.cast hassoc.symm) =
      Matrix.finBlockDiag p (Matrix.finBlockDiag q s) i j := by
  have hc1 : ∀ a : Fin m, (Fin.castAdd (n + r) a).cast hassoc.symm =
      Fin.castAdd r (Fin.castAdd n a) := fun _ ↦ Fin.ext (by simp)
  have hc2 : ∀ b : Fin n, (Fin.natAdd m (Fin.castAdd r b)).cast hassoc.symm =
      Fin.castAdd r (Fin.natAdd m b) := fun _ ↦ Fin.ext (by simp)
  have hc3 : ∀ c : Fin r, (Fin.natAdd m (Fin.natAdd n c)).cast hassoc.symm =
      Fin.natAdd (m + n) c := fun _ ↦ Fin.ext (by simp [Nat.add_assoc])
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ Fin.addCases (fun i₂₁ ↦ ?_) (fun i₂₂ ↦ ?_) i₂) i <;>
    refine Fin.addCases (fun j₁ ↦ ?_)
      (fun j₂ ↦ Fin.addCases (fun j₂₁ ↦ ?_) (fun j₂₂ ↦ ?_) j₂) j <;>
    simp [hc1, hc2, hc3]

/-- Associativity $((X \oplus Y) \oplus Z) \sim (X \oplus (Y \oplus Z))$ for `blockSum`. -/
theorem stablyCuntzEquiv_blockSum_assoc (X Y Z : MatrixPositive A) :
    StablyCuntzEquiv ((X.blockSum Y).blockSum Z) (X.blockSum (Y.blockSum Z)) := by
  have hassoc : ((X.blockSum Y).blockSum Z).size = X.size + (Y.size + Z.size) :=
    Nat.add_assoc X.size Y.size Z.size
  have heq : ((X.blockSum Y).blockSum Z).castSize hassoc = X.blockSum (Y.blockSum Z) :=
    MatrixPositive.eq_of_size_eq rfl fun i j ↦
      finBlockDiag_assoc_entry (CStarMatrix.ofMatrix.symm X.mat) (CStarMatrix.ofMatrix.symm Y.mat)
        (CStarMatrix.ofMatrix.symm Z.mat) hassoc i j
  rw [← heq]; exact (stablyCuntzEquiv_castSize ((X.blockSum Y).blockSum Z) hassoc).symm

/-- Functoriality of `StablyCuntzSubequiv` along any non-unital $*$-algebra homomorphism. -/
theorem StablyCuntzSubequiv.map (φ : A →⋆ₙₐ[ℂ] B) {X Y : MatrixPositive A}
    (h : StablyCuntzSubequiv X Y) : StablyCuntzSubequiv (X.map φ) (Y.map φ) := by
  let N := max X.size Y.size
  have hX : X.size ≤ N := le_max_left _ _; have hY : Y.size ≤ N := le_max_right _ _
  have hpad (Z : MatrixPositive A) (hZ : Z.size ≤ N) :
      ((Z.map φ).padTo N hZ).mat = CStarMatrix.mapₙₐ φ (Z.padTo N hZ).mat := by
    have hs : Z.size + (N - Z.size) = N := Nat.add_sub_of_le hZ
    ext i j
    change Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm (CStarMatrix.mapₙₐ φ Z.mat))
        (0 : Matrix (Fin (N - Z.size)) (Fin (N - Z.size)) B) (i.cast hs.symm) (j.cast hs.symm) =
      φ (Matrix.finBlockDiag (CStarMatrix.ofMatrix.symm Z.mat)
        (0 : Matrix (Fin (N - Z.size)) (Fin (N - Z.size)) A) (i.cast hs.symm) (j.cast hs.symm))
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) (j.cast hs.symm))
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) (j.cast hs.symm)) (i.cast hs.symm) <;>
      simp
  refine (stablyCuntzSubequiv_iff_cuntzSubequiv_padTo (X := X.map φ) (Y := Y.map φ) N hX hY).mpr ?_
  rw [hpad X hX, hpad Y hY]
  exact ((stablyCuntzSubequiv_iff_cuntzSubequiv_padTo N hX hY).mp h).map (CStarMatrix.mapₙₐ φ)

/-- Functoriality of `StablyCuntzEquiv` along any non-unital $*$-algebra homomorphism. -/
theorem StablyCuntzEquiv.map (φ : A →⋆ₙₐ[ℂ] B) {X Y : MatrixPositive A}
    (h : StablyCuntzEquiv X Y) : StablyCuntzEquiv (X.map φ) (Y.map φ) :=
  ⟨h.1.map φ, h.2.map φ⟩

end StablyCuntz

/-! ### The Cuntz Semigroup $\mathrm{W}(A) = \mathrm{M}_\infty(A)_+ / {\sim}$ -/

/-- The Cuntz semigroup $\mathrm{W}(A) = \mathrm{M}_\infty(A)_+ / {\sim}$ of a (possibly non-unital)
$C^*$-algebra $A$, defined as the quotient of `MatrixPositive A` by `StablyCuntzEquiv`. -/
def CuntzSemigroup (A : Type u) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Type u :=
  Quotient (matrixPositiveSetoid A)

namespace CuntzSemigroup

section Basic
variable {A B C : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NonUnitalCStarAlgebra C] [PartialOrder C] [StarOrderedRing C]

/-- Quotient class $\langle X \rangle \in \mathrm{W}(A)$ of $X \in \mathrm{MatrixPositive}(A)$. -/
def mk (X : MatrixPositive A) : CuntzSemigroup A := Quotient.mk (matrixPositiveSetoid A) X
/-- Definitional equation for `CuntzSemigroup.mk`. -/
lemma mk_def (X : MatrixPositive A) : mk X = Quotient.mk (matrixPositiveSetoid A) X := rfl
/-- Cuntz class $\langle a \rangle \in \mathrm{W}(A)$ of $a \in \mathrm{M}_n(A)_+$. -/
def ofMatrixPos {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) : CuntzSemigroup A :=
  mk (MatrixPositive.mk a ha)
/-- Definitional equation for `CuntzSemigroup.ofMatrixPos`. -/
lemma ofMatrixPos_def {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) :
    ofMatrixPos a ha = mk (MatrixPositive.mk a ha) := rfl
/-- Evaluating `CuntzSemigroup.mk` on `MatrixPositive.mk a ha` gives `ofMatrixPos a ha`. -/
@[simp] lemma mk_mk {n : ℕ} (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) :
    mk (MatrixPositive.mk a ha) = ofMatrixPos a ha := rfl
/-- Level-$1$ Cuntz class $\langle a \rangle \in \mathrm{W}(A)$ of $a \in A_+$. -/
def ofLevelOne (a : A) (ha : 0 ≤ a) : CuntzSemigroup A := mk (MatrixPositive.ofLevelOne a ha)
/-- Definitional equation for `CuntzSemigroup.ofLevelOne`. -/
lemma ofLevelOne_def (a : A) (ha : 0 ≤ a) :
    ofLevelOne a ha = mk (MatrixPositive.ofLevelOne a ha) := rfl

@[elab_as_elim]
private lemma ind {motive : CuntzSemigroup A → Prop} (h : ∀ X : MatrixPositive A, motive (mk X))
    (x : CuntzSemigroup A) : motive x := Quotient.ind h x

/-- Surjectivity of `CuntzSemigroup.mk`. -/
lemma mk_surjective : Function.Surjective (mk : MatrixPositive A → CuntzSemigroup A) :=
  Quotient.mk_surjective

/-- Exact equality criterion $\langle X \rangle = \langle Y \rangle \iff X \sim Y$. -/
@[simp, grind =] lemma mk_eq_mk_iff {X Y : MatrixPositive A} :
    mk X = mk Y ↔ StablyCuntzEquiv X Y := Quotient.eq

/-- Zero element $\langle 0_0 \rangle \in \mathrm{W}(A)$. -/
instance instZero : Zero (CuntzSemigroup A) := ⟨mk MatrixPositive.zero⟩
/-- Addition on $\mathrm{W}(A)$ induced by block direct sum $\langle X \oplus Y \rangle$. -/
instance instAdd : Add (CuntzSemigroup A) :=
  ⟨Quotient.map₂ MatrixPositive.blockSum fun _ _ h₁ _ _ h₂ ↦ h₁.blockSum h₂⟩

/-- Commutative additive monoid structure on the Cuntz semigroup $\mathrm{W}(A)$. -/
instance instAddCommMonoid : AddCommMonoid (CuntzSemigroup A) where
  add_assoc x y z := Quotient.inductionOn₃ x y z fun X Y Z ↦
    Quotient.sound (stablyCuntzEquiv_blockSum_assoc X Y Z)
  zero_add x := Quotient.inductionOn x fun X ↦ Quotient.sound (stablyCuntzEquiv_zero_blockSum X)
  add_zero x := Quotient.inductionOn x fun X ↦ Quotient.sound (stablyCuntzEquiv_blockSum_zero X)
  add_comm x y := Quotient.inductionOn₂ x y fun X Y ↦
    Quotient.sound (stablyCuntzEquiv_blockSum_comm X Y)
  nsmul := nsmulRec

/-- Partial order on $\mathrm{W}(A)$ given by $\langle X \rangle \le \langle Y \rangle \iff
X \precsim Y$. -/
instance instPartialOrder : PartialOrder (CuntzSemigroup A) where
  le := Quotient.lift₂ StablyCuntzSubequiv fun _ _ _ _ h₁ h₂ ↦
    propext ⟨fun h ↦ h₁.2.trans (h.trans h₂.1), fun h ↦ h₁.1.trans (h.trans h₂.2)⟩
  le_refl x := Quotient.inductionOn x StablyCuntzSubequiv.refl
  le_trans x y z := Quotient.inductionOn₃ x y z fun _ _ _ h₁ h₂ ↦ h₁.trans h₂
  le_antisymm x y := Quotient.inductionOn₂ x y fun _ _ h₁ h₂ ↦ Quotient.sound ⟨h₁, h₂⟩

/-- The Cuntz semigroup $\mathrm{W}(A)$ has least element $0 = \langle 0_0 \rangle$. -/
instance instOrderBot : OrderBot (CuntzSemigroup A) where
  bot := 0
  bot_le x := Quotient.inductionOn x stablyCuntzSubequiv_zero_left

/-- Every element of $\mathrm{W}(A)$ is nonnegative: $0 \le x$. -/
@[simp] theorem zero_le (x : CuntzSemigroup A) : 0 ≤ x := bot_le
/-- An element of $\mathrm{W}(A)$ satisfies $x \le 0$ iff $x = 0$. -/
@[simp] theorem le_zero_iff {x : CuntzSemigroup A} : x ≤ 0 ↔ x = 0 := le_bot_iff

/-- Ordered commutative monoid structure on $\mathrm{W}(A)$: addition is monotone in both
arguments. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (CuntzSemigroup A) where
  add_le_add_left x y hxy z :=
    Quotient.inductionOn₃ x y z
      (fun _ _ Z (h : StablyCuntzSubequiv _ _) ↦ h.blockSum (StablyCuntzSubequiv.refl Z)) hxy

/-- The class of `MatrixPositive.zero` is `0` in `CuntzSemigroup A`. -/
@[simp, grind =] lemma mk_zero : mk (MatrixPositive.zero : MatrixPositive A) = 0 := rfl
/-- The class of a block sum is the sum of Cuntz classes. -/
@[simp, grind =] lemma mk_blockSum (X Y : MatrixPositive A) : mk (X.blockSum Y) = mk X + mk Y := rfl
/-- Order characterization $\langle X \rangle \le \langle Y \rangle \iff X \precsim Y$. -/
@[simp, grind =] lemma mk_le_mk_iff {X Y : MatrixPositive A} :
    mk X ≤ mk Y ↔ StablyCuntzSubequiv X Y := Iff.rfl
/-- Dimension casting preserves Cuntz classes. -/
@[simp] lemma mk_castSize (X : MatrixPositive A) {N : ℕ} (h : X.size = N) :
    mk (X.castSize h) = mk X := mk_eq_mk_iff.mpr (stablyCuntzEquiv_castSize X h)
/-- Zero-padding preserves Cuntz classes. -/
@[simp] lemma mk_pad (X : MatrixPositive A) (k : ℕ) : mk (X.pad k) = mk X :=
  mk_eq_mk_iff.mpr (stablyCuntzEquiv_pad X k)
/-- Zero-padding to ambient level $N \ge X.\mathrm{size}$ preserves Cuntz classes. -/
@[simp] lemma mk_padTo (X : MatrixPositive A) (N : ℕ) (h : X.size ≤ N) :
    mk (X.padTo N h) = mk X := mk_eq_mk_iff.mpr (stablyCuntzEquiv_padTo X N h)

/-- Every $n \times n$ zero matrix represents `0` in `CuntzSemigroup A`. -/
@[simp, grind =] lemma ofMatrixPos_zero (n : ℕ) :
    ofMatrixPos (0 : CStarMatrix (Fin n) (Fin n) A) le_rfl = 0 :=
  mk_eq_mk_iff.mpr (stablyCuntzEquiv_zeroOfSize n)

/-- At equal matrix dimension $n$, `ofMatrixPos a ha ≤ ofMatrixPos b hb` iff
`CStarAlgebra.CuntzSubequiv a b`. -/
@[simp, grind =] theorem ofMatrixPos_le_ofMatrixPos_iff {n : ℕ}
    {a b : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofMatrixPos a ha ≤ ofMatrixPos b hb ↔ CStarAlgebra.CuntzSubequiv a b :=
  stablyCuntzSubequiv_mk_iff ha hb

/-- At equal matrix dimension $n$, `ofMatrixPos a ha = ofMatrixPos b hb` iff
`CStarAlgebra.CuntzEquiv a b`. -/
@[simp, grind =] theorem ofMatrixPos_eq_ofMatrixPos_iff {n : ℕ}
    {a b : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofMatrixPos a ha = ofMatrixPos b hb ↔ CStarAlgebra.CuntzEquiv a b :=
  mk_eq_mk_iff.trans (stablyCuntzEquiv_mk_iff ha hb)

/-- On $A_+$, `ofLevelOne a ha ≤ ofLevelOne b hb` iff `CStarAlgebra.CuntzSubequiv a b`. -/
@[simp, grind =] theorem ofLevelOne_le_ofLevelOne_iff {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofLevelOne a ha ≤ ofLevelOne b hb ↔ CStarAlgebra.CuntzSubequiv a b :=
  stablyCuntzSubequiv_ofLevelOne_iff ha hb

/-- On $A_+$, `ofLevelOne a ha = ofLevelOne b hb` iff `CStarAlgebra.CuntzEquiv a b`. -/
@[simp, grind =] theorem ofLevelOne_eq_ofLevelOne_iff {a b : A} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofLevelOne a ha = ofLevelOne b hb ↔ CStarAlgebra.CuntzEquiv a b := by
  rw [le_antisymm_iff, ofLevelOne_le_ofLevelOne_iff, ofLevelOne_le_ofLevelOne_iff,
    CStarAlgebra.cuntzEquiv_iff]

/-- `ofMatrixPos a ha = 0` iff $a = 0$. -/
@[simp] theorem ofMatrixPos_eq_zero_iff {n : ℕ} {a : CStarMatrix (Fin n) (Fin n) A} (ha : 0 ≤ a) :
    ofMatrixPos a ha = 0 ↔ a = 0 := by
  rw [← CuntzSemigroup.le_zero_iff, ← ofMatrixPos_zero n, ofMatrixPos_le_ofMatrixPos_iff,
    CStarAlgebra.cuntzSubequiv_zero_right_iff]

/-- The level-$1$ Cuntz class of $0 \in A$ is `0`. -/
@[simp, grind =] lemma ofLevelOne_zero : ofLevelOne (0 : A) le_rfl = 0 := by
  rw [ofLevelOne_def, MatrixPositive.ofLevelOne_def, mk_mk, ofMatrixPos_eq_zero_iff]
  ext; rfl

/-- `ofLevelOne a ha = 0` iff $a = 0$. -/
@[simp] theorem ofLevelOne_eq_zero_iff {a : A} (ha : 0 ≤ a) :
    ofLevelOne a ha = 0 ↔ a = 0 := by
  rw [← CuntzSemigroup.le_zero_iff, ← ofLevelOne_zero, ofLevelOne_le_ofLevelOne_iff,
    CStarAlgebra.cuntzSubequiv_zero_right_iff]

/-- Finite sum of level-$1$ Cuntz classes equals the Cuntz class of the diagonal matrix
$\mathrm{diag}(f_0, \dots, f_{m-1})$. -/
theorem sum_ofLevelOne {m : ℕ} (f : Fin m → A) (hf : ∀ i, 0 ≤ f i) :
    ∑ i : Fin m, ofLevelOne (f i) (hf i) =
      ofMatrixPos (CStarMatrix.ofMatrix (Matrix.diagonal f))
        (MatrixPositive.nonneg_ofMatrix_diagonal hf) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty, eq_comm, ofMatrixPos_eq_zero_iff]
    ext i; exact i.elim0
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, ih (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc),
      ofMatrixPos_def, ofLevelOne_def, ← mk_blockSum]
    congr 1
    refine MatrixPositive.eq_of_size_eq rfl ?_
    change ∀ i j : Fin (m + 1),
      Matrix.finBlockDiag (Matrix.diagonal fun i : Fin m ↦ f i.castSucc)
        (Matrix.of fun _ _ : Fin 1 ↦ f (Fin.last m)) i j =
      Matrix.diagonal f i j
    intro i j
    refine Fin.addCases (fun i₁ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j)
      (fun i₂ ↦ Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j) i
    · rw [Matrix.finBlockDiag_castAdd_castAdd]
      have hca : ∀ x : Fin m, Fin.castAdd 1 x = x.castSucc := fun _ ↦ Fin.ext rfl
      rw [hca, hca]
      by_cases hij : i₁ = j₁
      · subst hij; simp
      · simp [hij]
    · have hne : Fin.castAdd 1 i₁ ≠ Fin.natAdd m j₂ := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp [Matrix.finBlockDiag_castAdd_natAdd, Matrix.diagonal_apply_ne _ hne]
    · have hne : Fin.natAdd m i₂ ≠ Fin.castAdd 1 j₁ := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      simp [Matrix.finBlockDiag_natAdd_castAdd, Matrix.diagonal_apply_ne _ hne]
    · rw [Subsingleton.elim i₂ 0, Subsingleton.elim j₂ 0, Matrix.finBlockDiag_natAdd_natAdd]
      have hlast : Fin.natAdd m (0 : Fin 1) = Fin.last m := Fin.ext (by simp)
      simp [hlast]

/-- Natural-number scalar multiple $k \cdot \langle a \rangle$ of a level-$1$ Cuntz class equals the
Cuntz class of the constant diagonal matrix $\mathrm{diag}(a, \dots, a) \in \mathrm{M}_k(A)_+$. -/
theorem nsmul_ofLevelOne (k : ℕ) (a : A) (ha : 0 ≤ a) :
    k • ofLevelOne a ha =
      ofMatrixPos (CStarMatrix.ofMatrix (Matrix.diagonal fun _ : Fin k ↦ a))
        (MatrixPositive.nonneg_ofMatrix_diagonal fun _ ↦ ha) := by
  simpa using sum_ofLevelOne (fun _ : Fin k ↦ a) (fun _ ↦ ha)

/-- Ordered additive monoid homomorphism $\mathrm{W}(\varphi) : \mathrm{W}(A) \to \mathrm{W}(B)$
induced by a non-unital $*$-algebra homomorphism $\varphi : A \to B$. -/
def map (φ : A →⋆ₙₐ[ℂ] B) : CuntzSemigroup A →+o CuntzSemigroup B where
  toFun := Quotient.map (MatrixPositive.map φ) fun _ _ h ↦ h.map φ
  map_zero' := congrArg mk (MatrixPositive.map_zero φ)
  map_add' x y := Quotient.inductionOn₂ x y fun X Y ↦
    congrArg mk (MatrixPositive.map_blockSum φ X Y)
  monotone' x y := Quotient.inductionOn₂ x y fun _ _ h ↦ h.map φ

/-- Evaluation of `CuntzSemigroup.map` on `mk X`. -/
@[simp, grind =] lemma map_mk (φ : A →⋆ₙₐ[ℂ] B) (X : MatrixPositive A) :
    map φ (mk X) = mk (X.map φ) := rfl
/-- Evaluation of `CuntzSemigroup.map` on `ofMatrixPos a ha`. -/
@[simp, grind =] lemma map_ofMatrixPos (φ : A →⋆ₙₐ[ℂ] B) {n : ℕ}
    (a : CStarMatrix (Fin n) (Fin n) A) (ha : 0 ≤ a) :
    map φ (ofMatrixPos a ha) =
      ofMatrixPos (CStarMatrix.mapₙₐ φ a) (map_nonneg (CStarMatrix.mapₙₐ φ) ha) := rfl
/-- Evaluation of `CuntzSemigroup.map` on `ofLevelOne a ha`. -/
@[simp, grind =] lemma map_ofLevelOne (φ : A →⋆ₙₐ[ℂ] B) (a : A) (ha : 0 ≤ a) :
    map φ (ofLevelOne a ha) = ofLevelOne (φ a) (map_nonneg φ ha) :=
  congrArg mk (MatrixPositive.eq_of_size_eq rfl fun _ _ ↦ rfl)

/-- Identity functoriality $\mathrm{W}(\mathrm{id}_A) = \mathrm{id}_{\mathrm{W}(A)}$. -/
@[simp] lemma map_id :
    map (NonUnitalStarAlgHom.id ℂ A) = OrderAddMonoidHom.id (CuntzSemigroup A) := by
  ext x; exact ind (fun X ↦ congrArg mk (MatrixPositive.eq_of_size_eq rfl fun _ _ ↦ rfl)) x

/-- Composition law $\mathrm{W}(\psi \circ \varphi) = \mathrm{W}(\psi) \circ \mathrm{W}(\varphi)$.
-/
@[simp] lemma map_comp (ψ : B →⋆ₙₐ[ℂ] C) (φ : A →⋆ₙₐ[ℂ] B) :
    map (ψ.comp φ) = (map ψ).comp (map φ) := by
  ext x; exact ind (fun X ↦ congrArg mk (MatrixPositive.eq_of_size_eq rfl fun _ _ ↦ rfl)) x

/-- Ordered additive monoid isomorphism $\mathrm{W}(A) \simeq_{+o} \mathrm{W}(B)$ induced by a
non-unital $*$-algebra equivalence $e : A \simeq_{\star} B$. -/
def congr (e : A ≃⋆ₐ[ℂ] B) : CuntzSemigroup A ≃+o CuntzSemigroup B :=
  have hleft : Function.LeftInverse (map e.symm.toNonUnitalStarAlgHom)
      (map e.toNonUnitalStarAlgHom) := fun x ↦
    Quotient.inductionOn x fun X ↦ congrArg mk
      (MatrixPositive.eq_of_size_eq rfl fun i j ↦ e.symm_apply_apply (X.mat i j))
  have hright : Function.RightInverse (map e.symm.toNonUnitalStarAlgHom)
      (map e.toNonUnitalStarAlgHom) := fun y ↦
    Quotient.inductionOn y fun Y ↦ congrArg mk
      (MatrixPositive.eq_of_size_eq rfl fun i j ↦ e.apply_symm_apply (Y.mat i j))
  { toFun := map e.toNonUnitalStarAlgHom
    invFun := map e.symm.toNonUnitalStarAlgHom
    left_inv := hleft
    right_inv := hright
    map_add' := map_add (map e.toNonUnitalStarAlgHom)
    map_le_map_iff' := fun {a b} ↦
      ⟨fun h ↦ by
        have h' : map e.symm.toNonUnitalStarAlgHom (map e.toNonUnitalStarAlgHom a) ≤
            map e.symm.toNonUnitalStarAlgHom (map e.toNonUnitalStarAlgHom b) :=
          OrderHomClass.mono (map e.symm.toNonUnitalStarAlgHom) h
        rwa [hleft a, hleft b] at h',
       fun h ↦ OrderHomClass.mono (map e.toNonUnitalStarAlgHom) h⟩ }

/-- Applying `CuntzSemigroup.congr e` agrees with `CuntzSemigroup.map e.toNonUnitalStarAlgHom`. -/
@[simp, grind =] lemma congr_apply (e : A ≃⋆ₐ[ℂ] B) (x : CuntzSemigroup A) :
    CuntzSemigroup.congr e x = map e.toNonUnitalStarAlgHom x := rfl
/-- Applying `(CuntzSemigroup.congr e).symm` agrees with `CuntzSemigroup.map e.symm`. -/
@[simp, grind =] lemma congr_symm_apply (e : A ≃⋆ₐ[ℂ] B) (y : CuntzSemigroup B) :
    (CuntzSemigroup.congr e).symm y = map e.symm.toNonUnitalStarAlgHom y := rfl

/-! ### Strict Subequivalence $x <_s y$ on $\mathrm{W}(A)$ -/

/-- Strict Cuntz subequivalence $x <_s y$ in $\mathrm{W}(A)$: there exists $k \in \mathbb{N}$ such
that $(k + 1) x \le k y$. -/
def StrictSubequiv (x y : CuntzSemigroup A) : Prop := ∃ k : ℕ, (k + 1) • x ≤ k • y
/-- Definitional equation for `CuntzSemigroup.StrictSubequiv`. -/
lemma strictSubequiv_def (x y : CuntzSemigroup A) :
    StrictSubequiv x y = ∃ k : ℕ, (k + 1) • x ≤ k • y := rfl
/-- Defining characterization of `CuntzSemigroup.StrictSubequiv`. -/
@[grind =] lemma strictSubequiv_iff {x y : CuntzSemigroup A} :
    StrictSubequiv x y ↔ ∃ k : ℕ, (k + 1) • x ≤ k • y := Iff.rfl

/-- Positive-exponent characterization of `StrictSubequiv`: $x <_s y$ iff $(k + 1) x \le k y$ for
some $k \ge 1$. -/
theorem strictSubequiv_iff_exists_one_le {x y : CuntzSemigroup A} :
    StrictSubequiv x y ↔ ∃ k : ℕ, 1 ≤ k ∧ (k + 1) • x ≤ k • y := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, _, hk⟩ ↦ ⟨k, hk⟩⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [zero_add, one_smul, zero_smul, CuntzSemigroup.le_zero_iff] at hk
    subst hk; exact ⟨1, le_rfl, by simp⟩
  · exact ⟨k, hk_pos, hk⟩

/-- $0 <_s y$ holds for every $y \in \mathrm{W}(A)$. -/
@[simp] theorem strictSubequiv_zero_left (y : CuntzSemigroup A) : StrictSubequiv 0 y :=
  ⟨0, by simp⟩

/-- $x <_s 0 \iff x = 0$ in $\mathrm{W}(A)$. -/
@[simp] theorem strictSubequiv_zero_right_iff {x : CuntzSemigroup A} :
    StrictSubequiv x 0 ↔ x = 0 := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, by rintro rfl; exact strictSubequiv_zero_left 0⟩
  rw [smul_zero, CuntzSemigroup.le_zero_iff] at hk
  have hx : x ≤ (k + 1) • x := by rw [add_smul, one_smul]; exact le_add_of_nonneg_left (zero_le _)
  exact CuntzSemigroup.le_zero_iff.mp (hx.trans_eq hk)

/-- Any ordered additive monoid isomorphism preserves and reflects `StrictSubequiv`. -/
theorem strictSubequiv_map_orderAddMonoidIso_iff (e : CuntzSemigroup A ≃+o CuntzSemigroup B)
    {x y : CuntzSemigroup A} :
    StrictSubequiv (e x) (e y) ↔ StrictSubequiv x y := by
  simp only [strictSubequiv_iff, ← map_nsmul, OrderIsoClass.map_le_map_iff e]

end Basic

end CuntzSemigroup

/-! ### Comparison Properties on $\mathrm{W}(A)$ -/

/-- Winter's $n$-comparison property: whenever $x, y_0, \dots, y_n \in \mathrm{W}(A)$ satisfy
$x <_s y_j$ for every $j \in \{0, \dots, n\}$, one has $x \le \sum_{j=0}^n y_j$. -/
def HasWinterComparison (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) : Prop :=
  ∀ (x : CuntzSemigroup A) (y : Fin (n + 1) → CuntzSemigroup A),
    (∀ j, CuntzSemigroup.StrictSubequiv x (y j)) → x ≤ ∑ j, y j
/-- Definitional equation for `HasWinterComparison`. -/
lemma hasWinterComparison_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) :
    HasWinterComparison A n =
      ∀ (x : CuntzSemigroup A) (y : Fin (n + 1) → CuntzSemigroup A),
        (∀ j, CuntzSemigroup.StrictSubequiv x (y j)) → x ≤ ∑ j, y j := rfl

/-- Kirchberg--Rørdam $\beta$-comparison property: for all $x, y \in \mathrm{W}(A)$ and integers
$k, l \ge 1$ with $k > \beta l$, the inequality $k x \le l y$ implies $x \le y$. -/
def HasBetaComparison (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (β : ℝ) : Prop :=
  ∀ (x y : CuntzSemigroup A) (k l : ℕ),
    1 ≤ k → 1 ≤ l → β * (l : ℝ) < (k : ℝ) → k • x ≤ l • y → x ≤ y
/-- Definitional equation for `HasBetaComparison`. -/
lemma hasBetaComparison_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (β : ℝ) :
    HasBetaComparison A β =
      ∀ (x y : CuntzSemigroup A) (k l : ℕ),
        1 ≤ k → 1 ≤ l → β * (l : ℝ) < (k : ℝ) → k • x ≤ l • y → x ≤ y := rfl

/-- Almost unperforation of the Cuntz semigroup $\mathrm{W}(A)$: for all $x, y \in \mathrm{W}(A)$
and $k \in \mathbb{N}$, $(k + 1) x \le k y$ implies $x \le y$. -/
def IsAlmostUnperforated (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    Prop :=
  ∀ (x y : CuntzSemigroup A) (k : ℕ), (k + 1) • x ≤ k • y → x ≤ y
/-- Definitional equation for `IsAlmostUnperforated`. -/
lemma isAlmostUnperforated_def (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    IsAlmostUnperforated A =
      ∀ (x y : CuntzSemigroup A) (k : ℕ), (k + 1) • x ≤ k • y → x ≤ y := rfl

section ComparisonProperties
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Defining characterization of `HasWinterComparison`. -/
@[grind =] lemma hasWinterComparison_iff {n : ℕ} :
    HasWinterComparison A n ↔
      ∀ (x : CuntzSemigroup A) (y : Fin (n + 1) → CuntzSemigroup A),
        (∀ j, CuntzSemigroup.StrictSubequiv x (y j)) → x ≤ ∑ j, y j := Iff.rfl
/-- Defining characterization of `HasBetaComparison`. -/
@[grind =] lemma hasBetaComparison_iff {β : ℝ} :
    HasBetaComparison A β ↔
      ∀ (x y : CuntzSemigroup A) (k l : ℕ),
        1 ≤ k → 1 ≤ l → β * (l : ℝ) < (k : ℝ) → k • x ≤ l • y → x ≤ y := Iff.rfl
/-- Defining characterization of `IsAlmostUnperforated`. -/
@[grind =] lemma isAlmostUnperforated_iff :
    IsAlmostUnperforated A ↔
      ∀ (x y : CuntzSemigroup A) (k : ℕ), (k + 1) • x ≤ k • y → x ≤ y := Iff.rfl

/-- Almost unperforation of $\mathrm{W}(A)$ is equivalent to $x <_s y \implies x \le y$. -/
theorem isAlmostUnperforated_iff_forall_strictSubequiv :
    IsAlmostUnperforated A ↔
      ∀ x y : CuntzSemigroup A, CuntzSemigroup.StrictSubequiv x y → x ≤ y :=
  ⟨fun h x y ⟨k, hk⟩ ↦ h x y k hk, fun h x y k hk ↦ h x y ⟨k, hk⟩⟩

/-- Equivalence of almost unperforation of $\mathrm{W}(A)$ with Kirchberg--Rørdam $1$-comparison. -/
theorem isAlmostUnperforated_iff_hasBetaComparison_one :
    IsAlmostUnperforated A ↔ HasBetaComparison A 1 := by
  refine ⟨fun h x y k l _ _ hkl hle ↦ ?_, fun h x y k hk ↦ ?_⟩
  · have hlt_nat : l < k := by exact_mod_cast (by linarith : (l : ℝ) < (k : ℝ))
    have hl1_le : l + 1 ≤ k := Nat.succ_le_of_lt hlt_nat
    have hsmul : (l + 1) • x ≤ k • x := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl1_le
      rw [add_smul (l + 1) d x]
      exact le_add_of_nonneg_right (CuntzSemigroup.zero_le (d • x))
    exact h x y l (hsmul.trans hle)
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [zero_add, one_smul, zero_smul, CuntzSemigroup.le_zero_iff] at hk
      rw [hk]; exact CuntzSemigroup.zero_le y
    · exact h x y (k + 1) k (by omega) hk_pos (by push_cast; linarith) hk

/-- Almost unperforation coincides with Winter's $0$-comparison. -/
theorem isAlmostUnperforated_iff_hasWinterComparison_zero :
    IsAlmostUnperforated A ↔ HasWinterComparison A 0 := by
  refine (isAlmostUnperforated_iff_forall_strictSubequiv (A := A)).trans
    ⟨fun h x y hy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · simpa using h x (y 0) (hy 0)
  · simpa using h x (fun _ ↦ y) (fun _ ↦ hxy)

/-- Monotonicity of `HasBetaComparison` in $\beta$: if $\beta_1 \le \beta_2$ and $A$ has
$\beta_1$-comparison, then $A$ has $\beta_2$-comparison. -/
theorem HasBetaComparison.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) (h : HasBetaComparison A β₁) :
    HasBetaComparison A β₂ := by
  intro x y k l hk hl hkl hle
  exact h x y k l hk hl ((mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg l)).trans_lt hkl) hle

/-- Monotonicity of `HasWinterComparison` in $n$: if $m \le n$ and $A$ has $m$-comparison, then $A$
has $n$-comparison. -/
theorem HasWinterComparison.mono {m n : ℕ} (hmn : m ≤ n) (h : HasWinterComparison A m) :
    HasWinterComparison A n := by
  intro x y hy
  let emb : Fin (m + 1) ↪ Fin (n + 1) := Fin.castLEEmb (Nat.add_le_add_right hmn 1)
  have hle₁ : x ≤ ∑ i : Fin (m + 1), y (emb i) := h x (fun i ↦ y (emb i)) (fun i ↦ hy (emb i))
  have hle₂ : ∑ i : Fin (m + 1), y (emb i) ≤ ∑ j : Fin (n + 1), y j := by
    rw [← Finset.sum_map Finset.univ emb]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun j _ _ ↦ CuntzSemigroup.zero_le (y j)
  exact hle₁.trans hle₂

private lemma hasWinterComparison_of_orderAddMonoidIso
    (e : CuntzSemigroup A ≃+o CuntzSemigroup B) {n : ℕ} (hA : HasWinterComparison A n) :
    HasWinterComparison B n := by
  intro x y hy
  have hpre : e.symm x ≤ ∑ j : Fin (n + 1), e.symm (y j) :=
    hA (e.symm x) (fun j ↦ e.symm (y j)) fun j ↦
      (CuntzSemigroup.strictSubequiv_map_orderAddMonoidIso_iff e.symm).mpr (hy j)
  simpa [map_sum] using (OrderIsoClass.map_le_map_iff e).mpr hpre

/-- Transfer of `HasWinterComparison` along any ordered additive monoid isomorphism
$\mathrm{W}(A) \simeq_{+o} \mathrm{W}(B)$. -/
theorem hasWinterComparison_iff_of_orderAddMonoidIso
    (e : CuntzSemigroup A ≃+o CuntzSemigroup B) (n : ℕ) :
    HasWinterComparison A n ↔ HasWinterComparison B n :=
  ⟨hasWinterComparison_of_orderAddMonoidIso e, hasWinterComparison_of_orderAddMonoidIso e.symm⟩

private lemma hasBetaComparison_of_orderAddMonoidIso
    (e : CuntzSemigroup A ≃+o CuntzSemigroup B) {β : ℝ} (hA : HasBetaComparison A β) :
    HasBetaComparison B β := by
  intro x y k l hk hl hkl hle
  have hpre : k • e.symm x ≤ l • e.symm y := by
    simpa [map_nsmul] using (OrderIsoClass.map_le_map_iff e.symm).mpr hle
  simpa using (OrderIsoClass.map_le_map_iff e).mpr (hA (e.symm x) (e.symm y) k l hk hl hkl hpre)

/-- Transfer of `HasBetaComparison` along any ordered additive monoid isomorphism
$\mathrm{W}(A) \simeq_{+o} \mathrm{W}(B)$. -/
theorem hasBetaComparison_iff_of_orderAddMonoidIso
    (e : CuntzSemigroup A ≃+o CuntzSemigroup B) (β : ℝ) :
    HasBetaComparison A β ↔ HasBetaComparison B β :=
  ⟨hasBetaComparison_of_orderAddMonoidIso e, hasBetaComparison_of_orderAddMonoidIso e.symm⟩

/-- Transfer of `IsAlmostUnperforated` along any ordered additive monoid isomorphism
$\mathrm{W}(A) \simeq_{+o} \mathrm{W}(B)$. -/
theorem isAlmostUnperforated_iff_of_orderAddMonoidIso
    (e : CuntzSemigroup A ≃+o CuntzSemigroup B) :
    IsAlmostUnperforated A ↔ IsAlmostUnperforated B := by
  rw [isAlmostUnperforated_iff_hasBetaComparison_one,
    isAlmostUnperforated_iff_hasBetaComparison_one]
  exact hasBetaComparison_iff_of_orderAddMonoidIso e 1
/-- Invariance of `HasWinterComparison` under $*$-algebra equivalences. -/
theorem hasWinterComparison_iff_of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) (n : ℕ) :
    HasWinterComparison A n ↔ HasWinterComparison B n :=
  hasWinterComparison_iff_of_orderAddMonoidIso (CuntzSemigroup.congr e) n
/-- Invariance of `HasBetaComparison` under $*$-algebra equivalences. -/
theorem hasBetaComparison_iff_of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) (β : ℝ) :
    HasBetaComparison A β ↔ HasBetaComparison B β :=
  hasBetaComparison_iff_of_orderAddMonoidIso (CuntzSemigroup.congr e) β
/-- Invariance of `IsAlmostUnperforated` under $*$-algebra equivalences. -/
theorem isAlmostUnperforated_iff_of_starAlgEquiv (e : A ≃⋆ₐ[ℂ] B) :
    IsAlmostUnperforated A ↔ IsAlmostUnperforated B :=
  isAlmostUnperforated_iff_of_orderAddMonoidIso (CuntzSemigroup.congr e)

end ComparisonProperties

/-! ### Contractive CP Maps, Approximate Embeddings, and Class $\mathrm{ATA}\mathcal{P}$ -/

/-- Universe-indexed property (class) $\mathcal{P}$ of unital $C^*$-algebras. -/
abbrev CStarProperty : Type (u + 1) :=
  ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop

section ATAClass

section ContractiveAndApproxEmbedding
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- A completely positive linear map $\varphi : A \to B$ is contractive (c.p.c.) if
$\|\varphi(x)\| \le \|x\|$ for every $x \in A$. -/
def IsContractiveCP (φ : A →CP B) : Prop := ∀ x : A, ‖φ x‖ ≤ ‖x‖
/-- Definitional equation for `IsContractiveCP`. -/
lemma isContractiveCP_def (φ : A →CP B) : IsContractiveCP φ = ∀ x : A, ‖φ x‖ ≤ ‖x‖ := rfl
/-- Defining characterization of `IsContractiveCP`. -/
@[grind =] lemma isContractiveCP_iff {φ : A →CP B} : IsContractiveCP φ ↔ ∀ x : A, ‖φ x‖ ≤ ‖x‖ :=
  Iff.rfl

private lemma norm_one_le_one_cstar {C : Type*} [CStarAlgebra C] : ‖(1 : C)‖ ≤ 1 := by
  by_cases hC : Nontrivial C
  · exact norm_one.le
  · have : Subsingleton C := not_nontrivial_iff_subsingleton.mp hC
    rw [Subsingleton.elim (1 : C) 0, norm_zero]; exact zero_le_one

/-- A completely positive map $\varphi : A \to B$ between unital $C^*$-algebras is contractive iff
$\|\varphi(1)\| \le 1$. -/
theorem isContractiveCP_iff_norm_map_one_le (φ : A →CP B) :
    IsContractiveCP φ ↔ ‖φ 1‖ ≤ 1 :=
  ⟨fun h ↦ (h 1).trans norm_one_le_one_cstar,
   fun h1 x ↦ (φ.norm_apply_le x).trans (mul_le_of_le_one_left (norm_nonneg x) h1)⟩
/-- Every completely positive map sending $1_A$ to a $*$-projection is contractive. -/
theorem isContractiveCP_of_isStarProjection_map_one {φ : A →CP B} (h1 : IsStarProjection (φ 1)) :
    IsContractiveCP φ := (isContractiveCP_iff_norm_map_one_le φ).mpr h1.norm_le
/-- Every unital completely positive map ($\varphi(1_A) = 1_B$) is contractive. -/
theorem isContractiveCP_of_map_one {φ : A →CP B} (h1 : φ 1 = 1) : IsContractiveCP φ :=
  isContractiveCP_of_isStarProjection_map_one (h1 ▸ IsStarProjection.one B)
/-- Every contractive completely positive map remains contractive on $n \times n$ `CStarMatrix`
amplifications. -/
theorem IsContractiveCP.norm_map_cstarMatrix_le {φ : A →CP B} (hφ : IsContractiveCP φ)
    (n : ℕ) (X : CStarMatrix (Fin n) (Fin n) A) : ‖X.map φ‖ ≤ ‖X‖ :=
  (φ.norm_map_cstarMatrix_le n X).trans
    (mul_le_of_le_one_left (norm_nonneg X) ((isContractiveCP_iff_norm_map_one_le φ).mp hφ))

/-- An $F$-$\varepsilon$ approximate embedding $\alpha : A \to B$: $\alpha$ is $F$-$\varepsilon$
approximately multiplicative ($\|\alpha(xy) - \alpha(x)\alpha(y)\| < \varepsilon$ for all
$x, y \in F$) and $F$-$\varepsilon$ approximately isometric from below
($\|x\| - \varepsilon < \|\alpha(x)\|$ for all $x \in F$). -/
def IsApproxEmbedding (α : A →CP B) (F : Finset A) (ε : ℝ) : Prop :=
  (∀ x ∈ F, ∀ y ∈ F, ‖α (x * y) - α x * α y‖ < ε) ∧ (∀ x ∈ F, ‖x‖ - ε < ‖α x‖)
/-- Definitional equation for `IsApproxEmbedding`. -/
lemma isApproxEmbedding_def (α : A →CP B) (F : Finset A) (ε : ℝ) :
    IsApproxEmbedding α F ε =
      ((∀ x ∈ F, ∀ y ∈ F, ‖α (x * y) - α x * α y‖ < ε) ∧ (∀ x ∈ F, ‖x‖ - ε < ‖α x‖)) := rfl
/-- Defining characterization of `IsApproxEmbedding`. -/
@[grind =] lemma isApproxEmbedding_iff {α : A →CP B} {F : Finset A} {ε : ℝ} :
    IsApproxEmbedding α F ε ↔
      (∀ x ∈ F, ∀ y ∈ F, ‖α (x * y) - α x * α y‖ < ε) ∧ (∀ x ∈ F, ‖x‖ - ε < ‖α x‖) := Iff.rfl
/-- For a contractive completely positive map $\alpha$, `IsApproxEmbedding` is equivalent to
two-sided norm closeness $|\|\alpha(x)\| - \|x\|| < \varepsilon$ on $F$. -/
theorem isApproxEmbedding_iff_abs_norm_sub_lt {α : A →CP B} (hα : IsContractiveCP α)
    (F : Finset A) (ε : ℝ) :
    IsApproxEmbedding α F ε ↔
      (∀ x ∈ F, ∀ y ∈ F, ‖α (x * y) - α x * α y‖ < ε) ∧ (∀ x ∈ F, |‖α x‖ - ‖x‖| < ε) := by
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [abs_lt]; exact ⟨fun h ↦ ⟨by linarith, by linarith [hα x]⟩, fun h ↦ by linarith⟩

end ContractiveAndApproxEmbedding

/-- Fu--Lin's class $\mathrm{ATA}\mathcal{P}$ of simple unital $C^*$-algebras asymptotically
tracially approximated by unital $C^*$-algebras in $\mathcal{P}$, equipped with the single-variable
asymptotic isometry condition $\lim_{n\to\infty}\|\beta_n(x)\| = \|x\|$. -/
def InATAClass
    (P : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop)
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  CStarAlgebra.IsSimpleCStarAlgebra A ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
      ∃ (B : Type u) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
        P B ∧
        ∃ (α : A →CP B) (β : ℕ → B →CP A) (γ : ℕ → A →CP A),
          (∀ n, IsContractiveCP (β n)) ∧ (∀ n, IsContractiveCP (γ n)) ∧
          (∀ n (x : A) (y : B), γ n x * β n y = 0 ∧ β n y * γ n x = 0) ∧
          (α 1 = 1 ∧ ∀ n, IsStarProjection (β n 1) ∧ IsStarProjection (γ n 1) ∧
            β n 1 + γ n 1 = 1) ∧
          (∀ x ∈ F, ∀ n, ‖x - γ n x - β n (α x)‖ < ε) ∧ IsApproxEmbedding α F ε ∧
          ((∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0)) ∧
            (∀ x : B, Tendsto (fun n ↦ ‖β n x‖) atTop (𝓝 ‖x‖))) ∧
          (∀ n, CStarAlgebra.CuntzSubequiv (γ n 1) a)

/-- Definitional equation for `InATAClass`. -/
lemma inATAClass_def
    (P : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop)
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    InATAClass P A =
      (CStarAlgebra.IsSimpleCStarAlgebra A ∧
        ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
          ∃ (B : Type u) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
            P B ∧
            ∃ (α : A →CP B) (β : ℕ → B →CP A) (γ : ℕ → A →CP A),
              (∀ n, IsContractiveCP (β n)) ∧ (∀ n, IsContractiveCP (γ n)) ∧
              (∀ n (x : A) (y : B), γ n x * β n y = 0 ∧ β n y * γ n x = 0) ∧
              (α 1 = 1 ∧ ∀ n, IsStarProjection (β n 1) ∧ IsStarProjection (γ n 1) ∧
                β n 1 + γ n 1 = 1) ∧
              (∀ x ∈ F, ∀ n, ‖x - γ n x - β n (α x)‖ < ε) ∧ IsApproxEmbedding α F ε ∧
              ((∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0)) ∧
                (∀ x : B, Tendsto (fun n ↦ ‖β n x‖) atTop (𝓝 ‖x‖))) ∧
              (∀ n, CStarAlgebra.CuntzSubequiv (γ n 1) a)) := rfl

/-- Identity completely positive map $\mathrm{id}_A : A \to_{\mathrm{CP}} A$. -/
def idCP (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : A →CP A :=
  CompletelyPositiveMapClass.toCompletelyPositiveLinearMap (NonUnitalStarAlgHom.id ℂ A)
/-- Evaluation of `idCP A`. -/
@[simp, grind =] lemma idCP_apply {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (x : A) : idCP A x = x := rfl

/-- Zero completely positive map $0 : A \to_{\mathrm{CP}} B$. -/
def zeroCP (A B : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] : A →CP B where
  toLinearMap := 0
  map_cstarMatrix_nonneg' k _ _ := by
    have hz : ∀ M : CStarMatrix (Fin k) (Fin k) A, M.map (0 : A →ₗ[ℂ] B) = 0 := fun _ ↦ by
      ext; rfl
    rw [hz]
/-- Evaluation of `zeroCP A B`. -/
@[simp, grind =] lemma zeroCP_apply {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] (x : A) :
    zeroCP A B x = 0 := rfl

/-- Every simple unital $C^*$-algebra $A$ satisfying $\mathcal{P}(A)$ belongs to
$\mathrm{ATA}\mathcal{P}$ (via $B = A$, $\alpha = \mathrm{id}_A$, $\beta_n = \mathrm{id}_A$, and
$\gamma_n = 0$). -/
theorem inATAClass_of_self
    {P : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop}
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hSimple : CStarAlgebra.IsSimpleCStarAlgebra A) (hPA : P A) : InATAClass P A := by
  refine ⟨hSimple, fun ε hε F a _ _ ↦ ⟨A, inferInstance, inferInstance, inferInstance, hPA,
    idCP A, fun _ ↦ idCP A, fun _ ↦ zeroCP A A, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp,
    fun _ _ _ ↦ by simp, ⟨rfl, fun _ ↦ ⟨.one A, .zero A, by simp⟩⟩,
    fun _ _ _ ↦ by simpa using hε, ⟨fun _ _ _ _ ↦ by simpa using hε, fun _ _ ↦ by simp [hε]⟩,
    ⟨fun _ _ ↦ by simp, fun _ ↦ by simp⟩, fun _ ↦ by simp⟩⟩

/-- Monotonicity of $\mathrm{ATA}\mathcal{P}$ in the class $\mathcal{P}$: if
$\mathcal{P} \subseteq \mathcal{Q}$, then
$\mathrm{ATA}\mathcal{P} \subseteq \mathrm{ATA}\mathcal{Q}$. -/
theorem InATAClass.mono
    {P Q : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop}
    (hPQ : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], P B → Q B)
    {A : Type u} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (hA : InATAClass P A) : InATAClass Q A := by
  rcases hA with ⟨hSimple, hATA⟩
  refine ⟨hSimple, fun ε hε F a ha ha0 ↦ ?_⟩
  obtain ⟨B, iCS, iPO, iSOR, hPB, hmaps⟩ := hATA ε hε F a ha ha0
  exact ⟨B, iCS, iPO, iSOR, @hPQ B iCS iPO iSOR hPB, hmaps⟩

/-! ### Discrepancy Witness for the Literal Printed Condition in Definition 1.1 -/

/-- Variant of `InATAClass` replacing $\lim_{n\to\infty}\|\beta_n(x)\| = \|x\|$ with the literal
two-variable norm limit $\lim_{n\to\infty}\|\beta_n(xy)\| = \|x\|$ for all $x, y \in B$. -/
def InLiteralATAClass
    (P : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop)
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  CStarAlgebra.IsSimpleCStarAlgebra A ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (F : Finset A) (a : A), 0 ≤ a → a ≠ 0 →
      ∃ (B : Type u) (_ : CStarAlgebra B) (_ : PartialOrder B) (_ : StarOrderedRing B),
        P B ∧
        ∃ (α : A →CP B) (β : ℕ → B →CP A) (γ : ℕ → A →CP A),
          (∀ n, IsContractiveCP (β n)) ∧ (∀ n, IsContractiveCP (γ n)) ∧
          (∀ n (x : A) (y : B), γ n x * β n y = 0 ∧ β n y * γ n x = 0) ∧
          (α 1 = 1 ∧ ∀ n, IsStarProjection (β n 1) ∧ IsStarProjection (γ n 1) ∧
            β n 1 + γ n 1 = 1) ∧
          (∀ x ∈ F, ∀ n, ‖x - γ n x - β n (α x)‖ < ε) ∧ IsApproxEmbedding α F ε ∧
          ((∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y) - β n x * β n y‖) atTop (𝓝 0)) ∧
            (∀ x y : B, Tendsto (fun n ↦ ‖β n (x * y)‖) atTop (𝓝 ‖x‖))) ∧
          (∀ n, CStarAlgebra.CuntzSubequiv (γ n 1) a)

/-- If every $B \in \mathcal{P}$ is nontrivial, then `InLiteralATAClass P A` is empty for every
unital $C^*$-algebra $A$: evaluating $\lim_{n\to\infty} \|\beta_n(xy)\| = \|x\|$ at $x = 1_B$ and
$y = 0$ forces $0 = 1$. -/
theorem not_inLiteralATAClass_of_nontrivial
    {P : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B], Prop}
    (hNontriv : ∀ (B : Type u) [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B],
      P B → Nontrivial B)
    (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] :
    ¬ InLiteralATAClass P A := by
  rintro ⟨hSimple, hATA⟩
  have _ : Nontrivial A := hSimple.1
  obtain ⟨B, iCS, iPO, iSOR, hPB, _, β, _, _, _, _, _, _, _, ⟨_, hlim⟩, _⟩ :=
    hATA 1 zero_lt_one ∅ (1 : A) zero_le_one one_ne_zero
  let _ : CStarAlgebra B := iCS; let _ : PartialOrder B := iPO; let _ : StarOrderedRing B := iSOR
  have _ : Nontrivial B := hNontriv B hPB
  have h10 := hlim (1 : B) (0 : B)
  simp only [mul_zero, map_zero, norm_zero, norm_one] at h10
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h10
  norm_num at h01

/-- Concrete standing-assumption-compliant witness on $A = \mathbb{C}$ with
$\mathcal{P}(B) \coloneqq \mathrm{Nonempty}(B \simeq_{\star} \mathbb{C})$: $\mathbb{C}$ is a stably
finite simple unital $C^*$-algebra belonging to `InATAClass` while refuting `InLiteralATAClass`. -/
theorem inATAClass_complex_and_not_inLiteralATAClass :
    let P : CStarProperty.{0} := fun B _ _ _ ↦ Nonempty (B ≃⋆ₐ[ℂ] ℂ)
    StarProjection.IsStablyFinite ℂ ∧ InATAClass P ℂ ∧ ¬ InLiteralATAClass P ℂ := by
  dsimp only
  have hSimple : CStarAlgebra.IsSimpleCStarAlgebra ℂ := CStarAlgebra.isSimpleCStarAlgebra_complex
  have hSF : StarProjection.IsStablyFinite ℂ := by
    let τ : ℂ →ₚ[ℂ] ℂ := PositiveLinearMap.id ℂ ℂ
    have htr : τ.IsTracialState := ⟨rfl, fun x y ↦ mul_comm x y⟩
    have hfaith : τ.IsFaithful := fun a h0 ↦ by
      rcases mul_eq_zero.mp (h0 : star a * a = 0) with h | h
      · exact star_eq_zero.mp h
      · exact h
    exact htr.isStablyFinite_of_isFaithful hfaith
  refine ⟨hSF, inATAClass_of_self hSimple ⟨StarAlgEquiv.refl ℂ ℂ⟩,
    not_inLiteralATAClass_of_nontrivial (fun B _ _ _ ⟨e⟩ ↦ e.toEquiv.nontrivial) ℂ⟩

end ATAClass

end Papers.arxiv_2101_09881
