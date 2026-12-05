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

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PaperLib.LinearAlgebra.Matrix.CrossApproximation

/-!
# Core Definitions for Matrix Multiplication Tensor Decompositions

This module defines the matrix multiplication tensor `T_{PQS}`, canonical polyadic (CP)
decompositions `[[A, B, C]]`, slice reshapings, mode-3 matricizations, the auxiliary matrices
`F(A, B)` and `G(A, B)`, the quadratic CP criterion `φ(A, B, C)` and its signature-augmented
variant, the De Groote isotropy group action, the ordinary, generalized, and rank signatures,
and upper/lower factor bases from Petr Tichavsky, *Characterization of Decomposition of Matrix
Multiplication Tensors* (`arXiv:2104.05323`), Sections 2–5.

## Main definitions

* `mmTensor`: the matrix multiplication tensor `T_{PQS}` of size `PQ × QS × SP`, obtained by
  reindexing `Cslib.Tensor.mm P Q S`.
* `cpTensor`, `rankOneTensor`, `IsCPDecomp`: CP tensor `[[A, B, C]]`, rank-one summands, and
  the CP decomposition predicate `[[A, B, C]] = T_{PQS}`.
* `sliceA`, `sliceB`, `sliceC`: order-3 slice reshapings `A(:,:,r)`, `B(:,:,r)`, `C(:,:,r)`.
* `auxF`, `auxG`, `mmMat3`, `cpMat3`: auxiliary matrices `F(A, B)`, `G(A, B) = (AᵀA) ⊙ (BᵀB)`,
  and mode-3 matricizations.
* `tensorInner`, `tensorFrobSq`, `cpCriterion`: Frobenius inner product, squared Frobenius norm,
  and the quadratic criterion `PQS - 2 tr(FᵀC) + tr(CGCᵀ)`.
* `vecMat`, `unvecMat`, `augCriterion`, `augSystemMat`, `augSystemRhs`: column-major
  vectorization and the signature-constrained least-squares objective (Lemma 4).
* `deGrooteA`, `deGrooteB`, `deGrooteC`, `deGrooteAct`, `DeGrooteEquiv`, `FullDeGrooteEquiv`:
  the De Groote group transformations and equivalence relations.
* `signature`, `signatureMatH`, `genSignature`, `rankSignatureA`, `rankSignatureB`,
  `rankSignatureC`: ordinary signature (Definition 1), characteristic polynomial generalized
  signature, and factor rank signatures.
* `HasUpperLowerBasis`: upper/lower basis factorization of factor-matrix slices (Section 5.1).
-/

public section

namespace Papers.arxiv_2104_05323

open Matrix
open scoped Kronecker

/-! ### Matrix Multiplication Tensor and CP Decomposition (Section 2) -/

section TensorDefs

/-- The matrix multiplication tensor `T_{PQS}` of shape `(P × Q) × (Q × S) × (S × P)`,
obtained from `Cslib.Tensor.mm P Q S` by swapping the two coordinates of the output leg so that
`T((p, q), (q', s), (s', p')) = δ_{p, p'} δ_{q, q'} δ_{s, s'}`. -/
def mmTensor (K : Type*) [Zero K] [One K] (P Q S : ℕ) :
    Cslib.Tensor K (Fin P × Fin Q) (Fin Q × Fin S) (Fin S × Fin P) :=
  Cslib.Tensor.reindex (Equiv.refl _) (Equiv.refl _) (Equiv.prodComm (Fin P) (Fin S))
    (Cslib.Tensor.mm P Q S)

@[simp]
theorem mmTensor_apply (K : Type*) [Zero K] [One K] (P Q S : ℕ)
    (α : Fin P × Fin Q) (β : Fin Q × Fin S) (γ : Fin S × Fin P) :
    mmTensor K P Q S α β γ =
      if α.1 = γ.2 ∧ α.2 = β.1 ∧ β.2 = γ.1 then (1 : K) else 0 := by
  rfl

/-- The canonical polyadic (CP) tensor `[[A, B, C]]` assembled from three rank-`R` factor matrices
`A : Matrix (Fin P × Fin Q) (Fin R) K`, `B : Matrix (Fin Q × Fin S) (Fin R) K`, and
`C : Matrix (Fin S × Fin P) (Fin R) K`. -/
def cpTensor {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    Cslib.Tensor K (Fin P × Fin Q) (Fin Q × Fin S) (Fin S × Fin P) :=
  fun α β γ ↦ ∑ r : Fin R, A α r * B β r * C γ r

@[simp]
theorem cpTensor_apply {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (α : Fin P × Fin Q) (β : Fin Q × Fin S) (γ : Fin S × Fin P) :
    cpTensor A B C α β γ = ∑ r : Fin R, A α r * B β r * C γ r := by
  rfl

/-- The `r`-th rank-one component `[[A_{:,r}, B_{:,r}, C_{:,r}]]` of a CP decomposition. -/
def rankOneTensor {K : Type*} [Mul K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    Cslib.Tensor K (Fin P × Fin Q) (Fin Q × Fin S) (Fin S × Fin P) :=
  fun α β γ ↦ A α r * B β r * C γ r

@[simp]
theorem rankOneTensor_apply {K : Type*} [Mul K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R)
    (α : Fin P × Fin Q) (β : Fin Q × Fin S) (γ : Fin S × Fin P) :
    rankOneTensor A B C r α β γ = A α r * B β r * C γ r := by
  rfl

/-- Predicate stating that `(A, B, C)` is an exact rank-`R` CP decomposition of `T_{PQS}`, i.e.,
`[[A, B, C]] = T_{PQS}`. -/
def IsCPDecomp {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) : Prop :=
  cpTensor A B C = mmTensor K P Q S

/-- Tensor-equality characterization of `IsCPDecomp`. -/
theorem isCPDecomp_iff_cpTensor_eq {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    IsCPDecomp A B C ↔ cpTensor A B C = mmTensor K P Q S := by
  rfl

/-- Entrywise Brent-equation characterization of `IsCPDecomp`. -/
theorem isCPDecomp_iff {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    IsCPDecomp A B C ↔
      ∀ (p p' : Fin P) (q q' : Fin Q) (s s' : Fin S),
        (∑ r : Fin R, A (p, q) r * B (q', s) r * C (s', p') r) =
          if p = p' ∧ q = q' ∧ s = s' then 1 else 0 := by
  constructor
  · intro h p p' q q' s s'
    have := congrFun (congrFun (congrFun h (p, q)) (q', s)) (s', p')
    simpa [cpTensor_apply, mmTensor_apply] using this
  · intro h
    funext ⟨p, q⟩ ⟨q', s⟩ ⟨s', p'⟩
    simpa [cpTensor_apply, mmTensor_apply] using h p p' q q' s s'

/-- Reshaping the `r`-th column of `A` into a `Q × P` matrix slice `A(:,:,r)`. -/
def sliceA {K : Type*} {P Q R : ℕ} (A : Matrix (Fin P × Fin Q) (Fin R) K) (r : Fin R) :
    Matrix (Fin Q) (Fin P) K :=
  Matrix.of fun q p ↦ A (p, q) r

@[simp]
theorem sliceA_apply {K : Type*} {P Q R : ℕ} (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (r : Fin R) (q : Fin Q) (p : Fin P) :
    sliceA A r q p = A (p, q) r := by
  rfl

/-- Reshaping the `r`-th column of `B` into an `S × Q` matrix slice `B(:,:,r)`. -/
def sliceB {K : Type*} {Q S R : ℕ} (B : Matrix (Fin Q × Fin S) (Fin R) K) (r : Fin R) :
    Matrix (Fin S) (Fin Q) K :=
  Matrix.of fun s q ↦ B (q, s) r

@[simp]
theorem sliceB_apply {K : Type*} {Q S R : ℕ} (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (r : Fin R) (s : Fin S) (q : Fin Q) :
    sliceB B r s q = B (q, s) r := by
  rfl

/-- Reshaping the `r`-th column of `C` into a `P × S` matrix slice `C(:,:,r)`. -/
def sliceC {K : Type*} {S P R : ℕ} (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    Matrix (Fin P) (Fin S) K :=
  Matrix.of fun p s ↦ C (s, p) r

@[simp]
theorem sliceC_apply {K : Type*} {S P R : ℕ} (C : Matrix (Fin S × Fin P) (Fin R) K)
    (r : Fin R) (p : Fin P) (s : Fin S) :
    sliceC C r p s = C (s, p) r := by
  rfl

end TensorDefs

/-! ### Vectorization, Matricizations, Inner Product, and Criterion (Section 3) -/

section CriterionDefs

/-- Column-major vectorization of an `m × n` matrix into a vector indexed by `n × m`. -/
def vecMat {m n K : Type*} (M : Matrix m n K) : n × m → K :=
  fun ⟨j, i⟩ ↦ M i j

@[simp]
theorem vecMat_apply {m n K : Type*} (M : Matrix m n K) (j : n) (i : m) :
    vecMat M (j, i) = M i j := by
  rfl

/-- Inverse of `vecMat`, reshaping a vector indexed by `n × m` back into an `m × n` matrix. -/
def unvecMat {m n K : Type*} (v : n × m → K) : Matrix m n K :=
  Matrix.of fun i j ↦ v (j, i)

@[simp]
theorem unvecMat_apply {m n K : Type*} (v : n × m → K) (i : m) (j : n) :
    unvecMat v i j = v (j, i) := by
  rfl

@[simp]
theorem unvecMat_vecMat {m n K : Type*} (M : Matrix m n K) :
    unvecMat (vecMat M) = M := by
  rfl

@[simp]
theorem vecMat_unvecMat {m n K : Type*} (v : n × m → K) :
    vecMat (unvecMat v) = v := by
  rfl

/-- Auxiliary matrix `F(A, B)` of size `(S × P) × R` defined entrywise by
`F((s, p), r) = ∑ q, A((p, q), r) * B((q, s), r)` (eq. (196)). -/
def auxF {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K) :
    Matrix (Fin S × Fin P) (Fin R) K :=
  Matrix.of fun sp r ↦ ∑ q : Fin Q, A (sp.2, q) r * B (q, sp.1) r

@[simp]
theorem auxF_apply {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (s : Fin S) (p : Fin P) (r : Fin R) :
    auxF A B (s, p) r = ∑ q : Fin Q, A (p, q) r * B (q, s) r := by
  rfl

/-- Auxiliary Gram–Hadamard matrix `G(A, B) = (Aᵀ * A) ⊙ (Bᵀ * B)` of size `R × R` (eq. (200)). -/
def auxG {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K) :
    Matrix (Fin R) (Fin R) K :=
  Matrix.hadamard (Aᵀ * A) (Bᵀ * B)

@[simp]
theorem auxG_apply {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K) (r₁ r₂ : Fin R) :
    auxG A B r₁ r₂ = (Aᵀ * A) r₁ r₂ * (Bᵀ * B) r₁ r₂ := by
  rfl

/-- Mode-3 matricization `T_{(3)}` of the matrix multiplication tensor `T_{PQS}`, with rows indexed
by `Fin S × Fin P` and columns indexed by `(Fin Q × Fin S) × (Fin P × Fin Q)` matching `B ⊙ A`. -/
def mmMat3 (K : Type*) [Zero K] [One K] (P Q S : ℕ) :
    Matrix (Fin S × Fin P) ((Fin Q × Fin S) × (Fin P × Fin Q)) K :=
  Matrix.of fun γ βα ↦ mmTensor K P Q S βα.2 βα.1 γ

@[simp]
theorem mmMat3_apply (K : Type*) [Zero K] [One K] (P Q S : ℕ)
    (γ : Fin S × Fin P) (β : Fin Q × Fin S) (α : Fin P × Fin Q) :
    mmMat3 K P Q S γ (β, α) = mmTensor K P Q S α β γ := by
  rfl

/-- Mode-3 matricization `C * (B ⊙ A)ᵀ` of the CP tensor `[[A, B, C]]` using `Matrix.khatriRao`. -/
def cpMat3 {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    Matrix (Fin S × Fin P) ((Fin Q × Fin S) × (Fin P × Fin Q)) K :=
  C * (B.khatriRao A)ᵀ

@[simp]
theorem cpMat3_apply {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (γ : Fin S × Fin P) (β : Fin Q × Fin S) (α : Fin P × Fin Q) :
    cpMat3 A B C γ (β, α) = ∑ r : Fin R, C γ r * (B β r * A α r) := by
  simp [cpMat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.khatriRao_apply]

/-- Formula for `cpMat3` as `C * (B ⊙ A)ᵀ`. -/
theorem cpMat3_eq {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    cpMat3 A B C = C * (B.khatriRao A)ᵀ := by
  rfl

/-- Entrywise Frobenius inner product `⟨T₁, T₂⟩ = ∑ α β γ, T₁ α β γ * T₂ α β γ` of order-3
tensors over finite index types. -/
def tensorInner {K X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [CommSemiring K]
    (T₁ T₂ : Cslib.Tensor K X Y Z) : K :=
  ∑ α : X, ∑ β : Y, ∑ γ : Z, T₁ α β γ * T₂ α β γ

/-- Explicit sum formula for `tensorInner`. -/
theorem tensorInner_eq {K X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [CommSemiring K]
    (T₁ T₂ : Cslib.Tensor K X Y Z) :
    tensorInner T₁ T₂ = ∑ α : X, ∑ β : Y, ∑ γ : Z, T₁ α β γ * T₂ α β γ := by
  rfl

/-- Squared Frobenius norm `‖T‖_F² = ⟨T, T⟩ = ∑ α β γ, (T α β γ)²` of an order-3 tensor. -/
def tensorFrobSq {K X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [CommSemiring K]
    (T : Cslib.Tensor K X Y Z) : K :=
  tensorInner T T

/-- Explicit sum-of-squares formula for `tensorFrobSq`. -/
theorem tensorFrobSq_eq {K X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] [CommSemiring K]
    (T : Cslib.Tensor K X Y Z) :
    tensorFrobSq T = ∑ α : X, ∑ β : Y, ∑ γ : Z, T α β γ * T α β γ := by
  rfl

/-- The quadratic CP decomposition criterion
`φ(A, B, C) = PQS - 2 tr(Fᵀ C) + tr(C G Cᵀ)` (eq. (226)). -/
def cpCriterion {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) : K :=
  ((P * Q * S : ℕ) : K) - 2 * Matrix.trace ((auxF A B)ᵀ * C) +
    Matrix.trace (C * auxG A B * Cᵀ)

/-- Trace expansion of `cpCriterion`. -/
theorem cpCriterion_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    cpCriterion A B C =
      ((P * Q * S : ℕ) : K) - 2 * Matrix.trace ((auxF A B)ᵀ * C) +
        Matrix.trace (C * auxG A B * Cᵀ) := by
  rfl

end CriterionDefs

/-! ### Signature, Generalized Signature, Rank Signatures, and Augmented Criterion (Sections 4–5) -/

section SignatureDefs

/-- The signature vector `s(A, B, C) = 1_{PS}ᵀ (F ⊙ C)` of length `R` (Definition 1, eq. (300)). -/
def signature {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) : Fin R → K :=
  fun r ↦ ∑ sp : Fin S × Fin P, Matrix.hadamard (auxF A B) C sp r

@[simp]
theorem signature_apply {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    signature A B C r = ∑ sp : Fin S × Fin P, auxF A B sp r * C sp r := by
  rfl

/-- The `P × P` product matrix `H_r = C(:,:,r) * B(:,:,r) * A(:,:,r)` whose trace equals `s_r`
(eq. (320)). -/
def signatureMatH {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    Matrix (Fin P) (Fin P) K :=
  sliceC C r * sliceB B r * sliceA A r

/-- Matrix product formula for `signatureMatH`. -/
theorem signatureMatH_eq {K : Type*} [CommSemiring K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    signatureMatH A B C r = sliceC C r * sliceB B r * sliceA A r := by
  rfl

/-- The generalized signature of a CP decomposition: for each `r`, the characteristic polynomial
`P_r(t) = det(tI - H_r)` (Section 4.2, eq. (388)). -/
noncomputable def genSignature {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) : Polynomial K :=
  (signatureMatH A B C r).charpoly

/-- Characteristic polynomial formula for `genSignature`. -/
theorem genSignature_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    genSignature A B C r = (signatureMatH A B C r).charpoly := by
  rfl

/-- Factor-`A` rank signature `s^A_r = rank(A(:,:,r))` (Section 5, eq. (434)). -/
noncomputable def rankSignatureA {K : Type*} [Field K] {P Q R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K) (r : Fin R) : ℕ :=
  (sliceA A r).rank

/-- Slice-rank formula for `rankSignatureA`. -/
theorem rankSignatureA_eq {K : Type*} [Field K] {P Q R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K) (r : Fin R) :
    rankSignatureA A r = (sliceA A r).rank := by
  rfl

/-- Factor-`B` rank signature `s^B_r = rank(B(:,:,r))` (Section 5, eq. (434)). -/
noncomputable def rankSignatureB {K : Type*} [Field K] {Q S R : ℕ}
    (B : Matrix (Fin Q × Fin S) (Fin R) K) (r : Fin R) : ℕ :=
  (sliceB B r).rank

/-- Slice-rank formula for `rankSignatureB`. -/
theorem rankSignatureB_eq {K : Type*} [Field K] {Q S R : ℕ}
    (B : Matrix (Fin Q × Fin S) (Fin R) K) (r : Fin R) :
    rankSignatureB B r = (sliceB B r).rank := by
  rfl

/-- Factor-`C` rank signature `s^C_r = rank(C(:,:,r))` (Section 5, eq. (434)). -/
noncomputable def rankSignatureC {K : Type*} [Field K] {S P R : ℕ}
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) : ℕ :=
  (sliceC C r).rank

/-- Slice-rank formula for `rankSignatureC`. -/
theorem rankSignatureC_eq {K : Type*} [Field K] {S P R : ℕ}
    (C : Matrix (Fin S × Fin P) (Fin R) K) (r : Fin R) :
    rankSignatureC C r = (sliceC C r).rank := by
  rfl

/-- Signature-augmented criterion `φ(A, B, C) + ∑ r, w_r (s_{0,r} - s_r)²` for seeking a
decomposition with target signature `s₀` and weights `w` (Section 4.3, eq. (411)). -/
def augCriterion {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (s₀ w : Fin R → K) : K :=
  cpCriterion A B C + ∑ r : Fin R, w r * (s₀ r - signature A B C r) ^ 2

/-- Expansion of `augCriterion` into `cpCriterion` plus weighted signature penalty. -/
theorem augCriterion_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (s₀ w : Fin R → K) :
    augCriterion A B C s₀ w =
      cpCriterion A B C + ∑ r : Fin R, w r * (s₀ r - signature A B C r) ^ 2 := by
  rfl

/-- The all-ones matrix `1_{m, n}` of size `m × n`. -/
def onesMat (m n : Type*) (K : Type*) [One K] : Matrix m n K :=
  Matrix.of fun _ _ ↦ 1

@[simp]
theorem onesMat_apply (m n K : Type*) [One K] (i : m) (j : n) :
    onesMat m n K i j = 1 := by
  rfl

/-- System matrix `G ⊗ I_{PS} + diag(vec F) (diag(w) ⊗ 1_{PS,PS}) diag(vec F)` of the normal
equations for the signature-augmented least-squares step (Lemma 4, eq. (420)). -/
def augSystemMat {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (w : Fin R → K) :
    Matrix (Fin R × (Fin S × Fin P)) (Fin R × (Fin S × Fin P)) K :=
  let F := auxF A B
  let D := Matrix.diagonal (vecMat F)
  (auxG A B ⊗ₖ (1 : Matrix (Fin S × Fin P) (Fin S × Fin P) K)) +
    D * (Matrix.diagonal w ⊗ₖ onesMat (Fin S × Fin P) (Fin S × Fin P) K) * D

/-- Explicit matrix formula for `augSystemMat`. -/
theorem augSystemMat_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (w : Fin R → K) :
    augSystemMat A B w =
      (auxG A B ⊗ₖ (1 : Matrix (Fin S × Fin P) (Fin S × Fin P) K)) +
        Matrix.diagonal (vecMat (auxF A B)) *
          (Matrix.diagonal w ⊗ₖ onesMat (Fin S × Fin P) (Fin S × Fin P) K) *
          Matrix.diagonal (vecMat (auxF A B)) := by
  rfl

/-- Right-hand side vector `vec(F + F diag(s₀ ⊙ w))` of the normal equations for the
signature-augmented least-squares step (Lemma 4, eq. (421)). -/
def augSystemRhs {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (s₀ w : Fin R → K) : Fin R × (Fin S × Fin P) → K :=
  let F := auxF A B
  vecMat (F + F * Matrix.diagonal (fun r ↦ s₀ r * w r))

/-- Explicit vector formula for `augSystemRhs`. -/
theorem augSystemRhs_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (s₀ w : Fin R → K) :
    augSystemRhs A B s₀ w =
      vecMat (auxF A B + auxF A B * Matrix.diagonal (fun r ↦ s₀ r * w r)) := by
  rfl

end SignatureDefs

/-! ### De Groote Group Transformations and Upper/Lower Bases (Sections 4 & 5.1) -/

section DeGrooteDefs

/-- Generator (1) of the De Groote group parameterized by `X_A ∈ GL(Q, K)`:
`A' = (I_P ⊗ X_A) A`, `B' = (X_A⁻¹ᵀ ⊗ I_S) B`, `C' = C` (eq. (277)). -/
def deGrooteA {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    Matrix (Fin P × Fin Q) (Fin R) K ×
      Matrix (Fin Q × Fin S) (Fin R) K ×
      Matrix (Fin S × Fin P) (Fin R) K :=
  (((1 : Matrix (Fin P) (Fin P) K) ⊗ₖ XA.val) * A,
    ((XA⁻¹.val)ᵀ ⊗ₖ (1 : Matrix (Fin S) (Fin S) K)) * B,
    C)

/-- Formula for generator (1) `deGrooteA`. -/
theorem deGrooteA_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteA XA A B C =
      (((1 : Matrix (Fin P) (Fin P) K) ⊗ₖ XA.val) * A,
        ((XA⁻¹.val)ᵀ ⊗ₖ (1 : Matrix (Fin S) (Fin S) K)) * B,
        C) := by
  rfl

/-- Generator (2) of the De Groote group parameterized by `X_B ∈ GL(S, K)`:
`A' = A`, `B' = (I_Q ⊗ X_B) B`, `C' = (X_B⁻¹ᵀ ⊗ I_P) C` (eq. (278)). -/
def deGrooteB {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XB : GL (Fin S) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    Matrix (Fin P × Fin Q) (Fin R) K ×
      Matrix (Fin Q × Fin S) (Fin R) K ×
      Matrix (Fin S × Fin P) (Fin R) K :=
  (A,
    ((1 : Matrix (Fin Q) (Fin Q) K) ⊗ₖ XB.val) * B,
    ((XB⁻¹.val)ᵀ ⊗ₖ (1 : Matrix (Fin P) (Fin P) K)) * C)

/-- Formula for generator (2) `deGrooteB`. -/
theorem deGrooteB_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XB : GL (Fin S) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteB XB A B C =
      (A,
        ((1 : Matrix (Fin Q) (Fin Q) K) ⊗ₖ XB.val) * B,
        ((XB⁻¹.val)ᵀ ⊗ₖ (1 : Matrix (Fin P) (Fin P) K)) * C) := by
  rfl

/-- Generator (3) of the De Groote group parameterized by `X_C ∈ GL(P, K)`:
`A' = (X_C⁻¹ᵀ ⊗ I_Q) A`, `B' = B`, `C' = (I_S ⊗ X_C) C` (eq. (279)). -/
def deGrooteC {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    Matrix (Fin P × Fin Q) (Fin R) K ×
      Matrix (Fin Q × Fin S) (Fin R) K ×
      Matrix (Fin S × Fin P) (Fin R) K :=
  (((XC⁻¹.val)ᵀ ⊗ₖ (1 : Matrix (Fin Q) (Fin Q) K)) * A,
    B,
    ((1 : Matrix (Fin S) (Fin S) K) ⊗ₖ XC.val) * C)

/-- Formula for generator (3) `deGrooteC`. -/
theorem deGrooteC_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteC XC A B C =
      (((XC⁻¹.val)ᵀ ⊗ₖ (1 : Matrix (Fin Q) (Fin Q) K)) * A,
        B,
        ((1 : Matrix (Fin S) (Fin S) K) ⊗ₖ XC.val) * C) := by
  rfl

/-- Combined De Groote transformation parameterized by `(X_A, X_B, X_C) ∈ GL(Q) × GL(S) × GL(P)`:
`A' = (X_C⁻¹ᵀ ⊗ X_A) A`, `B' = (X_A⁻¹ᵀ ⊗ X_B) B`, `C' = (X_B⁻¹ᵀ ⊗ X_C) C`. -/
def deGrooteAct {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    Matrix (Fin P × Fin Q) (Fin R) K ×
      Matrix (Fin Q × Fin S) (Fin R) K ×
      Matrix (Fin S × Fin P) (Fin R) K :=
  (((XC⁻¹.val)ᵀ ⊗ₖ XA.val) * A,
    ((XA⁻¹.val)ᵀ ⊗ₖ XB.val) * B,
    ((XB⁻¹.val)ᵀ ⊗ₖ XC.val) * C)

/-- Formula for the combined De Groote action `deGrooteAct`. -/
theorem deGrooteAct_eq {K : Type*} [CommRing K] {P Q S R : ℕ}
    (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K) :
    deGrooteAct XA XB XC A B C =
      (((XC⁻¹.val)ᵀ ⊗ₖ XA.val) * A,
        ((XA⁻¹.val)ᵀ ⊗ₖ XB.val) * B,
        ((XB⁻¹.val)ᵀ ⊗ₖ XC.val) * C) := by
  rfl

/-- Two factor triples `(A, B, C)` and `(A', B', C')` are De Groote-equivalent if one is obtained
from the other by an element of `GL(Q, K) × GL(S, K) × GL(P, K)`. -/
def DeGrooteEquiv {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (A' : Matrix (Fin P × Fin Q) (Fin R) K)
    (B' : Matrix (Fin Q × Fin S) (Fin R) K)
    (C' : Matrix (Fin S × Fin P) (Fin R) K) : Prop :=
  ∃ (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K),
    deGrooteAct XA XB XC A B C = (A', B', C')

/-- Characterization of `DeGrooteEquiv`. -/
theorem deGrooteEquiv_iff {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (A' : Matrix (Fin P × Fin Q) (Fin R) K)
    (B' : Matrix (Fin Q × Fin S) (Fin R) K)
    (C' : Matrix (Fin S × Fin P) (Fin R) K) :
    DeGrooteEquiv A B C A' B' C' ↔
      ∃ (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K),
        deGrooteAct XA XB XC A B C = (A', B', C') := by
  rfl

/-- Full equivalence of CP decompositions allowing De Groote basis changes `(X_A, X_B, X_C)`,
column permutation `π ∈ Equiv.Perm (Fin R)`, and rank-one scaling `(λ_r, μ_r, ν_r)` with
`λ_r * μ_r * ν_r = 1`. -/
def FullDeGrooteEquiv {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (A' : Matrix (Fin P × Fin Q) (Fin R) K)
    (B' : Matrix (Fin Q × Fin S) (Fin R) K)
    (C' : Matrix (Fin S × Fin P) (Fin R) K) : Prop :=
  ∃ (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
    (π : Equiv.Perm (Fin R)) (lam mu nu : Fin R → K),
    (∀ r, lam r * mu r * nu r = 1) ∧
    (let t := deGrooteAct XA XB XC A B C
     A' = (t.1.submatrix id π) * Matrix.diagonal lam ∧
     B' = (t.2.1.submatrix id π) * Matrix.diagonal mu ∧
     C' = (t.2.2.submatrix id π) * Matrix.diagonal nu)

/-- Characterization of `FullDeGrooteEquiv`. -/
theorem fullDeGrooteEquiv_iff {K : Type*} [CommRing K] {P Q S R : ℕ}
    (A : Matrix (Fin P × Fin Q) (Fin R) K)
    (B : Matrix (Fin Q × Fin S) (Fin R) K)
    (C : Matrix (Fin S × Fin P) (Fin R) K)
    (A' : Matrix (Fin P × Fin Q) (Fin R) K)
    (B' : Matrix (Fin Q × Fin S) (Fin R) K)
    (C' : Matrix (Fin S × Fin P) (Fin R) K) :
    FullDeGrooteEquiv A B C A' B' C' ↔
      ∃ (XA : GL (Fin Q) K) (XB : GL (Fin S) K) (XC : GL (Fin P) K)
        (π : Equiv.Perm (Fin R)) (lam mu nu : Fin R → K),
        (∀ r, lam r * mu r * nu r = 1) ∧
        (let t := deGrooteAct XA XB XC A B C
         A' = (t.1.submatrix id π) * Matrix.diagonal lam ∧
         B' = (t.2.1.submatrix id π) * Matrix.diagonal mu ∧
         C' = (t.2.2.submatrix id π) * Matrix.diagonal nu) := by
  rfl

/-- A family of `m × n` slice matrices `S : Fin R → Matrix (Fin m) (Fin n) K` admits lower basis
`L : Matrix (Fin m) (Fin kL) K` and upper basis `U : Matrix (Fin n) (Fin kU) K` with coefficient
matrices `M : Fin R → Matrix (Fin kL) (Fin kU) K` if `S r = L * M r * Uᵀ` for every `r`
(Section 5.1). -/
def HasUpperLowerBasis {K : Type*} [CommSemiring K] {m n R kL kU : ℕ}
    (S : Fin R → Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin m) (Fin kL) K)
    (U : Matrix (Fin n) (Fin kU) K)
    (M : Fin R → Matrix (Fin kL) (Fin kU) K) : Prop :=
  ∀ r : Fin R, S r = L * M r * Uᵀ

/-- Characterization of `HasUpperLowerBasis`. -/
theorem hasUpperLowerBasis_iff {K : Type*} [CommSemiring K] {m n R kL kU : ℕ}
    (S : Fin R → Matrix (Fin m) (Fin n) K)
    (L : Matrix (Fin m) (Fin kL) K)
    (U : Matrix (Fin n) (Fin kU) K)
    (M : Fin R → Matrix (Fin kL) (Fin kU) K) :
    HasUpperLowerBasis S L U M ↔ ∀ r : Fin R, S r = L * M r * Uᵀ := by
  rfl

end DeGrooteDefs

end Papers.arxiv_2104_05323
