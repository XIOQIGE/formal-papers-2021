module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munesh Kumari, Jagmohan Tanti, "On the role
   of the Fibonacci matrix as key in modified ECC", arXiv:2112.11013 (v1),
   https://arxiv.org/abs/2112.11013. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2112_11013.Preliminaries

import Mathlib.Data.Fintype.Option

/-!
# Proposed Cryptographic Scheme: ElGamal Key Exchange and Fibonacci Matrix ECC

This module formalizes the modified elliptic curve encryption and decryption scheme using
generalized Fibonacci (multinacci) matrices and ElGamal key agreement from Section 3 (including the
algorithm in Section 3.1) and the chosen-plaintext attack relation in Section 4 (*Brute Force
Analysis*, Eq. (4.2)) of Munesh Kumari and Jagmohan Tanti, *"On the role of the Fibonacci matrix as
key in modified ECC"* (`arXiv:2112.11013v1`).

## Main declarations

* `Papers.arxiv_2112_11013.onesMatrix`: the $n \times n$ all-ones matrix $J_{n \times n}$.
* `Papers.arxiv_2112_11013.pointOnesMatrix`: the $n \times n$ constant point matrix
  $Q J_{n \times n}$ with every entry equal to $Q$.
* `Papers.arxiv_2112_11013.packPointMatrix`, `Papers.arxiv_2112_11013.unpackPointMatrix`,
  `Papers.arxiv_2112_11013.packPointMatrixEquiv`: column-major packing of $n^2$ plaintext points
  into an $n \times n$ matrix and its inverse.
* `Papers.arxiv_2112_11013.matrixPointMul`: left action of an integer matrix
  $K \in M_n(\mathbb{Z})$ on a matrix of points $P \in M_n(A)$ in an additive commutative group $A$
  via $(K P)_{i, j} = \sum_l K_{i, l} \cdot P_{l, j}$.
* `Papers.arxiv_2112_11013.modMatrixPointMul`: left action of a residue matrix
  $K \in M_n(\mathbb{Z}/m\mathbb{Z})$ on a matrix of points $P \in M_n(A)$ via canonical
  representatives in $\{0, \dots, m - 1\}$.
* `Papers.arxiv_2112_11013.publicKeyComponent`, `Papers.arxiv_2112_11013.publicKey`,
  `Papers.arxiv_2112_11013.ephemeralKey`, `Papers.arxiv_2112_11013.senderSharedScalar`,
  `Papers.arxiv_2112_11013.receiverSharedScalar`,
  `Papers.arxiv_2112_11013.senderSharedScalar_eq_receiverSharedScalar`: ElGamal public key
  construction $(\beta, E_1 = \beta^r)$ over $\mathbb{F}_p$, ephemeral key $a = \beta^e$, and
  equality of the sender's shared scalar $E_1^e$ and receiver's shared scalar $a^r$.
* `Papers.arxiv_2112_11013.encryptionKeyMatrix`,
  `Papers.arxiv_2112_11013.decryptionKeyMatrix`,
  `Papers.arxiv_2112_11013.modEncryptionKeyMatrix`,
  `Papers.arxiv_2112_11013.modDecryptionKeyMatrix`: the generalized Fibonacci encryption key
  matrix $K = F_n^k$ and decryption key matrix $D = F_n^{-k}$ over $\mathbb{Z}$ and modulo $m$.
* `Papers.arxiv_2112_11013.encryptPointMatrix`, `Papers.arxiv_2112_11013.decryptPointMatrix`,
  `Papers.arxiv_2112_11013.decryptPointMatrix_encryptPointMatrix`,
  `Papers.arxiv_2112_11013.encryptPointMatrix_decryptPointMatrix`,
  `Papers.arxiv_2112_11013.protocol_decrypt_encrypt`: modified ECC encryption
  $C = F_n^k (P + k E J_{n \times n})$ and decryption $P = F_n^{-k} C - k E J_{n \times n}$ over
  $E_{\mathbb{F}_p}(a, b)$, together with unconditional round-trip inversion and full protocol
  correctness.
* `Papers.arxiv_2112_11013.modEncryptPointMatrix`,
  `Papers.arxiv_2112_11013.modDecryptPointMatrix`,
  `Papers.arxiv_2112_11013.modDecryptPointMatrix_modEncryptPointMatrix`,
  `Papers.arxiv_2112_11013.modProtocol_decrypt_encrypt`: modulo-$p$ modified ECC encryption and
  decryption with $K \equiv F_n^k \pmod p$ and $D \equiv F_n^{-k} \pmod p$, and round-trip
  correctness when $p$ annihilates the point group (e.g., anomalous curves with
  $|E_{\mathbb{F}_p}(a, b)| = p$).
* `Papers.arxiv_2112_11013.modOrderEncryptPointMatrix`,
  `Papers.arxiv_2112_11013.modOrderDecryptPointMatrix`,
  `Papers.arxiv_2112_11013.modOrderProtocol_decrypt_encrypt`,
  `Papers.arxiv_2112_11013.modCardProtocol_decrypt_encrypt`,
  `Papers.arxiv_2112_11013.modSubgroupProtocol_decrypt_encrypt`: sharp general-modulus repair
  reducing $K = F_n^k$ and $D = F_n^{-k}$ modulo any annihilating modulus $m$ (in particular the
  curve order $|E_{\mathbb{F}_p}(a, b)|$ or cyclic subgroup order $\mathrm{ord}(E)$), giving
  unconditional round-trip decryption on every nonsingular curve $E_{\mathbb{F}_p}(a, b)$
  ($p \ne 2$).
* `Papers.arxiv_2112_11013.cpa_ciphertext_eq`,
  `Papers.arxiv_2112_11013.ecdlp_offset_of_ciphertext`,
  `Papers.arxiv_2112_11013.mod_ecdlp_offset_of_ciphertext`,
  `Papers.arxiv_2112_11013.modOrder_ecdlp_offset_of_ciphertext`: the chosen-plaintext attack
  relation $C = K(P + k E J_{n \times n})$ and extraction of the scalar multiple matrix
  $D C - P = k E J_{n \times n}$.

## Source correspondence

* Section 3, public key construction, key generation, and Section 3.1 algorithm:
  `publicKeyComponent`, `publicKey`, `ephemeralKey`, `senderSharedScalar`,
  `receiverSharedScalar`, `senderSharedScalar_eq_pow_mul`, `receiverSharedScalar_eq_pow_mul`,
  `senderSharedScalar_eq_receiverSharedScalar`.
* Section 3, column-major plaintext matrix construction, all-ones matrix $J_{n \times n}$,
  encryption and decryption steps, and Section 3.1 algorithm:
  `packPointMatrix`, `unpackPointMatrix`, `packPointMatrixEquiv`, `onesMatrix`, `pointOnesMatrix`,
  `matrixPointMul`, `modMatrixPointMul`, `encryptionKeyMatrix`, `decryptionKeyMatrix`,
  `modEncryptionKeyMatrix`, `modDecryptionKeyMatrix`, `encryptPointMatrix`, `decryptPointMatrix`,
  `decryptPointMatrix_eq_add_neg`, `decryptPointMatrix_encryptPointMatrix`,
  `encryptPointMatrix_decryptPointMatrix`, `encryptPointMatrix_bijective`,
  `protocol_decrypt_encrypt`, `modEncryptPointMatrix`, `modDecryptPointMatrix`,
  `modDecryptPointMatrix_eq_add_neg`, `modEncryptPointMatrix_eq_encryptPointMatrix`,
  `modDecryptPointMatrix_eq_decryptPointMatrix`, `modDecryptPointMatrix_modEncryptPointMatrix`,
  `modProtocol_decrypt_encrypt`, `modOrderEncryptPointMatrix`, `modOrderDecryptPointMatrix`,
  `modOrderProtocol_decrypt_encrypt`, `modCardProtocol_decrypt_encrypt`,
  `modSubgroupProtocol_decrypt_encrypt`.
* Section 4 (*Brute Force Analysis*), Eq. (4.2): `cpa_ciphertext_eq`,
  `ecdlp_offset_of_ciphertext`, `mod_ecdlp_offset_of_ciphertext`,
  `modOrder_ecdlp_offset_of_ciphertext`.

## Formalization Notes

* Section 3 & Section 3.1 (`MuneshECC20.tex:225,236,253,259-260,279-280,287-289`): reducing
  $K = F_n^k$ and $D = F_n^{-k}$ modulo the field prime $p$ fails to decrypt on non-anomalous
  elliptic curves where $p \cdot Q \ne \mathcal{O}$ (see counterexample
  `Papers.arxiv_2112_11013.modProtocol_decrypt_encrypt_counterexample` in `Errata.lean` and
  `README.md#formalization-notes`). Sharply repaired here by reducing modulo an annihilating modulus
  $m$ such as
  $|E_{\mathbb{F}_p}(a, b)|$ (`modCardProtocol_decrypt_encrypt`) or $\mathrm{ord}(E)$
  (`modSubgroupProtocol_decrypt_encrypt`), or by keeping $K, D \in M_n(\mathbb{Z})$ unreduced
  (`protocol_decrypt_encrypt`).
-/

public section

open Finset Matrix

namespace Papers.arxiv_2112_11013

/-! ## All-Ones Matrix $J_{n \times n}$ and Constant Point Matrix -/

/-- The $n \times n$ all-ones matrix $J_{n \times n}$ with every entry equal to $1$. -/
@[expose]
def onesMatrix (n : ℕ) (R : Type*) [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun _ _ ↦ 1

/-- Defining equation for `onesMatrix`. -/
theorem onesMatrix_def (n : ℕ) (R : Type*) [One R] :
    onesMatrix n R = Matrix.of fun _ _ ↦ 1 := by
  rfl

/-- Every entry of `onesMatrix n R` is $1$. -/
@[simp, grind =]
theorem onesMatrix_apply (n : ℕ) (R : Type*) [One R] (i j : Fin n) :
    onesMatrix n R i j = 1 := by
  rfl

/-- The $n \times n$ constant matrix $Q J_{n \times n}$ with every entry equal to $Q \in A$. -/
@[expose]
def pointOnesMatrix (n : ℕ) {A : Type*} (Q : A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun _ _ ↦ Q

/-- Defining equation for `pointOnesMatrix`. -/
theorem pointOnesMatrix_def (n : ℕ) {A : Type*} (Q : A) :
    pointOnesMatrix n Q = Matrix.of fun _ _ ↦ Q := by
  rfl

/-- Every entry of `pointOnesMatrix n Q` equals $Q$. -/
@[simp, grind =]
theorem pointOnesMatrix_apply (n : ℕ) {A : Type*} (Q : A) (i j : Fin n) :
    pointOnesMatrix n Q i j = Q := by
  rfl

/-- The constant matrix with entry $0$ is the zero matrix. -/
@[simp]
theorem pointOnesMatrix_zero (n : ℕ) {A : Type*} [Zero A] :
    pointOnesMatrix n (0 : A) = 0 := by
  ext i j
  rfl

/-- The constant point matrix construction distributes over point addition. -/
theorem pointOnesMatrix_add (n : ℕ) {A : Type*} [Add A] (P Q : A) :
    pointOnesMatrix n (P + Q) = pointOnesMatrix n P + pointOnesMatrix n Q := by
  ext i j
  rfl

/-- The constant point matrix construction commutes with point negation. -/
@[simp]
theorem pointOnesMatrix_neg (n : ℕ) {A : Type*} [Neg A] (Q : A) :
    pointOnesMatrix n (-Q) = -pointOnesMatrix n Q := by
  ext i j
  rfl

/-- The constant point matrix construction distributes over point subtraction. -/
theorem pointOnesMatrix_sub (n : ℕ) {A : Type*} [SubNegMonoid A] (P Q : A) :
    pointOnesMatrix n (P - Q) = pointOnesMatrix n P - pointOnesMatrix n Q := by
  ext i j
  rfl

/-- Each entry of `pointOnesMatrix n (k • E)` is the scalar multiple of $E$ by $k$ times the
$(i, j)$ entry of the all-ones matrix $J_{n \times n}$. -/
theorem pointOnesMatrix_zsmul_eq (n : ℕ) {A : Type*} [AddCommGroup A] (k : ℤ) (E : A)
    (i j : Fin n) :
    pointOnesMatrix n (k • E) i j = (k * onesMatrix n ℤ i j) • E := by
  simp

/-! ## Action of Scalar Matrices on Point Matrices -/

/-- Left multiplication of an $n \times n$ matrix of points $P \in M_n(A)$ in an additive
commutative group $A$ by an $n \times n$ integer matrix $K \in M_n(\mathbb{Z})$, defined by
$(K P)_{i, j} = \sum_{l : \mathrm{Fin}\, n} K_{i, l} \cdot P_{l, j}$. -/
@[expose]
def matrixPointMul {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ ∑ l : Fin n, K i l • P l j

/-- Defining equation for `matrixPointMul`. -/
theorem matrixPointMul_def {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) :
    matrixPointMul K P = Matrix.of fun i j ↦ ∑ l : Fin n, K i l • P l j := by
  rfl

/-- Entry evaluation of `matrixPointMul`. -/
@[simp, grind =]
theorem matrixPointMul_apply {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    matrixPointMul K P i j = ∑ l : Fin n, K i l • P l j := by
  rfl

/-- The identity matrix acts as the identity on point matrices. -/
@[simp]
theorem one_matrixPointMul {n : ℕ} {A : Type*} [AddCommGroup A]
    (P : Matrix (Fin n) (Fin n) A) :
    matrixPointMul 1 P = P := by
  ext i j
  rw [matrixPointMul_apply, Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    simp [hli.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- The zero integer matrix annihilates any point matrix. -/
@[simp]
theorem zero_matrixPointMul {n : ℕ} {A : Type*} [AddCommGroup A]
    (P : Matrix (Fin n) (Fin n) A) :
    matrixPointMul 0 P = 0 := by
  ext i j
  simp [matrixPointMul_apply]

/-- Any integer matrix acting on the zero point matrix yields the zero point matrix. -/
@[simp]
theorem matrixPointMul_zero {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) :
    matrixPointMul K (0 : Matrix (Fin n) (Fin n) A) = 0 := by
  ext i j
  simp [matrixPointMul_apply]

/-- Integer matrix action on point matrices distributes over point matrix addition. -/
theorem matrixPointMul_add {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) (P Q : Matrix (Fin n) (Fin n) A) :
    matrixPointMul K (P + Q) = matrixPointMul K P + matrixPointMul K Q := by
  ext i j
  simp only [matrixPointMul_apply, Matrix.add_apply, smul_add, Finset.sum_add_distrib]

/-- Integer matrix action on point matrices is additive in the scalar matrix. -/
theorem add_matrixPointMul {n : ℕ} {A : Type*} [AddCommGroup A]
    (K₁ K₂ : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) :
    matrixPointMul (K₁ + K₂) P = matrixPointMul K₁ P + matrixPointMul K₂ P := by
  ext i j
  simp only [matrixPointMul_apply, Matrix.add_apply, add_zsmul, Finset.sum_add_distrib]

/-- Negating the integer matrix negates the resulting point matrix. -/
@[simp]
theorem neg_matrixPointMul {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) :
    matrixPointMul (-K) P = -matrixPointMul K P := by
  ext i j
  simp [matrixPointMul_apply]

/-- Negating the point matrix negates the result of `matrixPointMul`. -/
@[simp]
theorem matrixPointMul_neg {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) :
    matrixPointMul K (-P) = -matrixPointMul K P := by
  ext i j
  simp [matrixPointMul_apply]

/-- Integer matrix action on point matrices distributes over point matrix subtraction. -/
theorem matrixPointMul_sub {n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) ℤ) (P Q : Matrix (Fin n) (Fin n) A) :
    matrixPointMul K (P - Q) = matrixPointMul K P - matrixPointMul K Q := by
  rw [sub_eq_add_neg, matrixPointMul_add, matrixPointMul_neg, ← sub_eq_add_neg]

/-- Associativity of integer matrix multiplication with the action on point matrices:
$(K_1 K_2) P = K_1 (K_2 P)$. -/
theorem mul_matrixPointMul {n : ℕ} {A : Type*} [AddCommGroup A]
    (K₁ K₂ : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) :
    matrixPointMul (K₁ * K₂) P = matrixPointMul K₁ (matrixPointMul K₂ P) := by
  ext i j
  simp only [matrixPointMul_apply, Matrix.mul_apply]
  have hL :
      (∑ l : Fin n, (∑ m : Fin n, K₁ i m * K₂ m l) • P l j) =
        ∑ l : Fin n, ∑ m : Fin n, (K₁ i m * K₂ m l) • P l j := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp
    | cons m s hm ih => rw [Finset.sum_cons, Finset.sum_cons, add_zsmul, ih]
  have hR :
      (∑ m : Fin n, K₁ i m • ∑ l : Fin n, K₂ m l • P l j) =
        ∑ m : Fin n, ∑ l : Fin n, (K₁ i m * K₂ m l) • P l j := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_zsmul]
  rw [hL, hR, Finset.sum_comm]

/-- Left multiplication of an $n \times n$ matrix of points $P \in M_n(A)$ by an $n \times n$
matrix $K \in M_n(\mathbb{Z}/p\mathbb{Z})$ modulo $p$, using the canonical representatives
`(K i l).val ∈ {0, ..., p - 1}`. -/
@[expose]
def modMatrixPointMul {p n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) (ZMod p)) (P : Matrix (Fin n) (Fin n) A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ ∑ l : Fin n, (K i l).val • P l j

/-- Defining equation for `modMatrixPointMul`. -/
theorem modMatrixPointMul_def {p n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) (ZMod p)) (P : Matrix (Fin n) (Fin n) A) :
    modMatrixPointMul K P = Matrix.of fun i j ↦ ∑ l : Fin n, (K i l).val • P l j := by
  rfl

/-- Entry evaluation of `modMatrixPointMul`. -/
@[simp, grind =]
theorem modMatrixPointMul_apply {p n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) (ZMod p)) (P : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
    modMatrixPointMul K P i j = ∑ l : Fin n, (K i l).val • P l j := by
  rfl

/-- `modMatrixPointMul` coincides with `matrixPointMul` applied to the integer lift
`K.map (fun x ↦ (x.val : ℤ))`. -/
theorem modMatrixPointMul_eq_matrixPointMul_map {p n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) (ZMod p)) (P : Matrix (Fin n) (Fin n) A) :
    modMatrixPointMul K P = matrixPointMul (K.map fun x ↦ (x.val : ℤ)) P := by
  ext i j
  simp [modMatrixPointMul_apply, matrixPointMul_apply]

/-- The zero matrix over $\mathbb{Z}/p\mathbb{Z}$ annihilates any point matrix. -/
@[simp]
theorem zero_modMatrixPointMul {p n : ℕ} {A : Type*} [AddCommGroup A]
    (P : Matrix (Fin n) (Fin n) A) :
    modMatrixPointMul (0 : Matrix (Fin n) (Fin n) (ZMod p)) P = 0 := by
  ext i j
  simp [modMatrixPointMul_apply]

/-- Any matrix over $\mathbb{Z}/p\mathbb{Z}$ acting on the zero point matrix yields $0$. -/
@[simp]
theorem modMatrixPointMul_zero {p n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) (ZMod p)) :
    modMatrixPointMul K (0 : Matrix (Fin n) (Fin n) A) = 0 := by
  ext i j
  simp [modMatrixPointMul_apply]

/-- Modulo-$p$ matrix action on point matrices distributes over point matrix addition. -/
theorem modMatrixPointMul_add {p n : ℕ} {A : Type*} [AddCommGroup A]
    (K : Matrix (Fin n) (Fin n) (ZMod p)) (P Q : Matrix (Fin n) (Fin n) A) :
    modMatrixPointMul K (P + Q) = modMatrixPointMul K P + modMatrixPointMul K Q := by
  ext i j
  simp only [modMatrixPointMul_apply, Matrix.add_apply, smul_add, Finset.sum_add_distrib]

/-- For $p > 1$, the identity matrix over $\mathbb{Z}/p\mathbb{Z}$ acts as the identity on point
matrices. -/
@[simp]
theorem one_modMatrixPointMul {p n : ℕ} [Fact (1 < p)] {A : Type*} [AddCommGroup A]
    (P : Matrix (Fin n) (Fin n) A) :
    modMatrixPointMul (1 : Matrix (Fin n) (Fin n) (ZMod p)) P = P := by
  ext i j
  rw [modMatrixPointMul_apply, Finset.sum_eq_single i]
  · simp [ZMod.val_one]
  · intro l _ hli
    simp [hli.symm]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

/-- In an additive commutative group $A$ of exponent dividing $p > 0$, scalar multiplication by the
canonical representative `(m : ZMod p).val` equals integer scalar multiplication by
$m \in \mathbb{Z}$. -/
private lemma val_intCast_nsmul_eq_zsmul {p : ℕ} [NeZero p] {A : Type*} [AddCommGroup A]
    (hpA : ∀ Q : A, p • Q = 0) (m : ℤ) (Q : A) :
    (m : ZMod p).val • Q = m • Q := by
  rw [← natCast_zsmul, ZMod.val_intCast]
  have hdiv : m % (p : ℤ) + (p : ℤ) * (m / (p : ℤ)) = m := Int.emod_add_mul_ediv m (p : ℤ)
  have hkill : ((p : ℤ) * (m / (p : ℤ))) • Q = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hpA, smul_zero]
  calc
    (m % (p : ℤ)) • Q = (m % (p : ℤ)) • Q + ((p : ℤ) * (m / (p : ℤ))) • Q := by
      rw [hkill, add_zero]
    _ = (m % (p : ℤ) + (p : ℤ) * (m / (p : ℤ))) • Q := (add_zsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

/-- When $p > 0$ annihilates every point of $A$, reducing an integer matrix $K \in M_n(\mathbb{Z})$
modulo $p$ and acting via `modMatrixPointMul` agrees with `matrixPointMul K P`. -/
theorem modMatrixPointMul_intCast_eq_matrixPointMul {p n : ℕ} [NeZero p] {A : Type*}
    [AddCommGroup A] (hpA : ∀ Q : A, p • Q = 0)
    (K : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A) :
    modMatrixPointMul (K.map Int.cast : Matrix (Fin n) (Fin n) (ZMod p)) P =
      matrixPointMul K P := by
  ext i j
  simp only [modMatrixPointMul_apply, matrixPointMul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun l _ ↦ val_intCast_nsmul_eq_zsmul hpA (K i l) (P l j)

/-- When $p > 0$ annihilates every point of $A$, modulo-$p$ matrix multiplication is associative
with respect to `modMatrixPointMul`: $(K_1 K_2) P = K_1 (K_2 P)$. -/
theorem mul_modMatrixPointMul {p n : ℕ} [NeZero p] {A : Type*} [AddCommGroup A]
    (hpA : ∀ Q : A, p • Q = 0)
    (K₁ K₂ : Matrix (Fin n) (Fin n) (ZMod p)) (P : Matrix (Fin n) (Fin n) A) :
    modMatrixPointMul (K₁ * K₂) P = modMatrixPointMul K₁ (modMatrixPointMul K₂ P) := by
  let K₁' : Matrix (Fin n) (Fin n) ℤ := K₁.map fun x ↦ (x.val : ℤ)
  let K₂' : Matrix (Fin n) (Fin n) ℤ := K₂.map fun x ↦ (x.val : ℤ)
  have hcast : ((K₁' * K₂').map Int.cast : Matrix (Fin n) (Fin n) (ZMod p)) = K₁ * K₂ := by
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, K₁', K₂',
      Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← hcast, modMatrixPointMul_intCast_eq_matrixPointMul hpA, mul_matrixPointMul,
    ← modMatrixPointMul_eq_matrixPointMul_map K₂ P,
    ← modMatrixPointMul_eq_matrixPointMul_map K₁]

/-! ## ElGamal Public Key Construction and Shared Key Agreement -/

/-- Alice's ElGamal public key component $E_1 \equiv \beta^r \pmod p$ computed from a base element
$\beta \in \mathbb{F}_p$ and her secret key $r \in \mathbb{N}$. -/
@[expose]
def publicKeyComponent {p : ℕ} (β : ZMod p) (r : ℕ) : ZMod p :=
  β ^ r

/-- Defining equation for `publicKeyComponent`. -/
@[simp, grind =]
theorem publicKeyComponent_def {p : ℕ} (β : ZMod p) (r : ℕ) :
    publicKeyComponent β r = β ^ r := by
  rfl

/-- Alice's published ElGamal public key pair
$(\beta, E_1) = (\beta, \beta^r) \in \mathbb{F}_p^2$. -/
@[expose]
def publicKey {p : ℕ} (β : ZMod p) (r : ℕ) : ZMod p × ZMod p :=
  (β, publicKeyComponent β r)

/-- Defining equation for `publicKey`. -/
theorem publicKey_def {p : ℕ} (β : ZMod p) (r : ℕ) :
    publicKey β r = (β, publicKeyComponent β r) := by
  rfl

/-- First component of `publicKey β r`. -/
@[simp, grind =]
theorem publicKey_fst {p : ℕ} (β : ZMod p) (r : ℕ) :
    (publicKey β r).1 = β := by
  rfl

/-- Second component of `publicKey β r`. -/
@[simp, grind =]
theorem publicKey_snd {p : ℕ} (β : ZMod p) (r : ℕ) :
    (publicKey β r).2 = publicKeyComponent β r := by
  rfl

/-- Bob's ephemeral ElGamal public value $a \equiv \beta^e \pmod p$ computed from his secret
exponent $e \in \mathbb{N}$. -/
@[expose]
def ephemeralKey {p : ℕ} (β : ZMod p) (e : ℕ) : ZMod p :=
  β ^ e

/-- Defining equation for `ephemeralKey`. -/
@[simp, grind =]
theorem ephemeralKey_def {p : ℕ} (β : ZMod p) (e : ℕ) :
    ephemeralKey β e = β ^ e := by
  rfl

/-- Bob's shared ElGamal scalar $k \equiv E_1^e \pmod p$ computed from Alice's public key component
$E_1$ and Bob's secret exponent $e$. -/
@[expose]
def senderSharedScalar {p : ℕ} (E₁ : ZMod p) (e : ℕ) : ZMod p :=
  E₁ ^ e

/-- Defining equation for `senderSharedScalar`. -/
@[simp, grind =]
theorem senderSharedScalar_def {p : ℕ} (E₁ : ZMod p) (e : ℕ) :
    senderSharedScalar E₁ e = E₁ ^ e := by
  rfl

/-- Alice's recovered ElGamal scalar $k \equiv a^r \pmod p$ computed from Bob's ephemeral key $a$
and Alice's secret key $r$. -/
@[expose]
def receiverSharedScalar {p : ℕ} (a : ZMod p) (r : ℕ) : ZMod p :=
  a ^ r

/-- Defining equation for `receiverSharedScalar`. -/
@[simp, grind =]
theorem receiverSharedScalar_def {p : ℕ} (a : ZMod p) (r : ℕ) :
    receiverSharedScalar a r = a ^ r := by
  rfl

/-- Bob's shared scalar $E_1^e = (\beta^r)^e$ equals $\beta^{r e}$ in $\mathbb{F}_p$. -/
theorem senderSharedScalar_eq_pow_mul {p : ℕ} (β : ZMod p) (r e : ℕ) :
    senderSharedScalar (publicKeyComponent β r) e = β ^ (r * e) := by
  rw [senderSharedScalar_def, publicKeyComponent_def, ← pow_mul]

/-- Alice's shared scalar $a^r = (\beta^e)^r$ equals $\beta^{r e}$ in $\mathbb{F}_p$. -/
theorem receiverSharedScalar_eq_pow_mul {p : ℕ} (β : ZMod p) (r e : ℕ) :
    receiverSharedScalar (ephemeralKey β e) r = β ^ (r * e) := by
  rw [receiverSharedScalar_def, ephemeralKey_def, ← pow_mul, mul_comm]

/-- ElGamal shared key agreement: Bob's encryption scalar $E_1^e = (\beta^r)^e$ and Alice's
decryption scalar $a^r = (\beta^e)^r$ coincide in $\mathbb{F}_p$. -/
theorem senderSharedScalar_eq_receiverSharedScalar {p : ℕ} (β : ZMod p) (r e : ℕ) :
    senderSharedScalar (publicKeyComponent β r) e =
      receiverSharedScalar (ephemeralKey β e) r := by
  rw [senderSharedScalar_eq_pow_mul, receiverSharedScalar_eq_pow_mul]

/-! ## Modified ECC Encryption and Decryption with Generalized Fibonacci Matrices -/

/-- The integer encryption key matrix $K = F_n^k \in M_n(\mathbb{Z})$ of order $n$ for key
parameter $k \in \mathbb{Z}$. -/
@[expose]
def encryptionKeyMatrix (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  genFibMatrix n ℤ k

/-- Defining equation for `encryptionKeyMatrix`. -/
theorem encryptionKeyMatrix_def (n : ℕ) (k : ℤ) :
    encryptionKeyMatrix n k = genFibMatrix n ℤ k := by
  rfl

/-- The integer decryption key matrix $D = F_n^{-k} \in M_n(\mathbb{Z})$ of order $n$ for key
parameter $k \in \mathbb{Z}$. -/
@[expose]
def decryptionKeyMatrix (n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  genFibMatrix n ℤ (-k)

/-- Defining equation for `decryptionKeyMatrix`. -/
theorem decryptionKeyMatrix_def (n : ℕ) (k : ℤ) :
    decryptionKeyMatrix n k = genFibMatrix n ℤ (-k) := by
  rfl

/-- The modulo-$p$ encryption key matrix $K \equiv F_n^k \pmod p$ in
$M_n(\mathbb{Z}/p\mathbb{Z})$. -/
@[expose]
def modEncryptionKeyMatrix (p n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  genFibMatrix n (ZMod p) k

/-- Defining equation for `modEncryptionKeyMatrix`. -/
theorem modEncryptionKeyMatrix_def (p n : ℕ) (k : ℤ) :
    modEncryptionKeyMatrix p n k = genFibMatrix n (ZMod p) k := by
  rfl

/-- The modulo-$p$ decryption key matrix $D \equiv F_n^{-k} \pmod p$ in
$M_n(\mathbb{Z}/p\mathbb{Z})$. -/
@[expose]
def modDecryptionKeyMatrix (p n : ℕ) (k : ℤ) : Matrix (Fin n) (Fin n) (ZMod p) :=
  genFibMatrix n (ZMod p) (-k)

/-- Defining equation for `modDecryptionKeyMatrix`. -/
theorem modDecryptionKeyMatrix_def (p n : ℕ) (k : ℤ) :
    modDecryptionKeyMatrix p n k = genFibMatrix n (ZMod p) (-k) := by
  rfl

/-- The modulo-$p$ encryption key matrix is the integer cast of `encryptionKeyMatrix n k`. -/
theorem modEncryptionKeyMatrix_eq_map_intCast (p n : ℕ) (k : ℤ) :
    modEncryptionKeyMatrix p n k = (encryptionKeyMatrix n k).map Int.cast := by
  simpa [modEncryptionKeyMatrix_def, encryptionKeyMatrix_def] using
    (map_genFibMatrix n (Int.castRingHom (ZMod p)) k).symm

/-- The modulo-$p$ decryption key matrix is the integer cast of `decryptionKeyMatrix n k`. -/
theorem modDecryptionKeyMatrix_eq_map_intCast (p n : ℕ) (k : ℤ) :
    modDecryptionKeyMatrix p n k = (decryptionKeyMatrix n k).map Int.cast := by
  simpa [modDecryptionKeyMatrix_def, decryptionKeyMatrix_def] using
    (map_genFibMatrix n (Int.castRingHom (ZMod p)) (-k)).symm

/-- Left-inverse property $D K = F_n^{-k} F_n^k = I_n$ for integer key matrices ($n > 0$). -/
@[simp]
theorem decryptionKeyMatrix_mul_encryptionKeyMatrix {n : ℕ} (hn : 0 < n) (k : ℤ) :
    decryptionKeyMatrix n k * encryptionKeyMatrix n k = 1 :=
  genFibMatrix_neg_mul hn ℤ k

/-- Right-inverse property $K D = F_n^k F_n^{-k} = I_n$ for integer key matrices ($n > 0$). -/
@[simp]
theorem encryptionKeyMatrix_mul_decryptionKeyMatrix {n : ℕ} (hn : 0 < n) (k : ℤ) :
    encryptionKeyMatrix n k * decryptionKeyMatrix n k = 1 :=
  genFibMatrix_mul_neg hn ℤ k

/-- Left-inverse property $D K \equiv F_n^{-k} F_n^k \equiv I_n \pmod p$ for modulo-$p$ key
matrices ($n > 0$). -/
@[simp]
theorem modDecryptionKeyMatrix_mul_modEncryptionKeyMatrix {p n : ℕ} (hn : 0 < n) (k : ℤ) :
    modDecryptionKeyMatrix p n k * modEncryptionKeyMatrix p n k = 1 :=
  genFibMatrix_neg_mul hn (ZMod p) k

/-- Right-inverse property $K D \equiv F_n^k F_n^{-k} \equiv I_n \pmod p$ for modulo-$p$ key
matrices ($n > 0$). -/
@[simp]
theorem modEncryptionKeyMatrix_mul_modDecryptionKeyMatrix {p n : ℕ} (hn : 0 < n) (k : ℤ) :
    modEncryptionKeyMatrix p n k * modDecryptionKeyMatrix p n k = 1 :=
  genFibMatrix_mul_neg hn (ZMod p) k

/-- Modified ECC encryption of an $n \times n$ plaintext matrix $P$ of points on
$E_{\mathbb{F}_p}(a, b)$ with generator point $E$ and shared key $k \in \mathbb{Z}$:
$C = F_n^k (P + k E J_{n \times n})$. -/
@[expose]
def encryptPointMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    Matrix (Fin n) (Fin n) (ellipticCurve a b).Point :=
  matrixPointMul (encryptionKeyMatrix n k) (P + pointOnesMatrix n (k • E))

/-- Defining equation for `encryptPointMatrix`. -/
theorem encryptPointMatrix_def {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    encryptPointMatrix E k P =
      matrixPointMul (encryptionKeyMatrix n k) (P + pointOnesMatrix n (k • E)) := by
  rfl

/-- Modified ECC decryption of an $n \times n$ ciphertext matrix $C$ of points on
$E_{\mathbb{F}_p}(a, b)$ with generator point $E$ and shared key $k \in \mathbb{Z}$:
$P = F_n^{-k} C - k E J_{n \times n}$. -/
@[expose]
def decryptPointMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    Matrix (Fin n) (Fin n) (ellipticCurve a b).Point :=
  matrixPointMul (decryptionKeyMatrix n k) C - pointOnesMatrix n (k • E)

/-- Defining equation for `decryptPointMatrix`. -/
theorem decryptPointMatrix_def {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    decryptPointMatrix E k C =
      matrixPointMul (decryptionKeyMatrix n k) C - pointOnesMatrix n (k • E) := by
  rfl

/-- Equivalence of the two decryption formulas $D C - k E J_{n \times n}$ and
$D C + k (-E) J_{n \times n}$ using the inverse point $-E$ on $E_{\mathbb{F}_p}(a, b)$. -/
theorem decryptPointMatrix_eq_add_neg {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    decryptPointMatrix E k C =
      matrixPointMul (decryptionKeyMatrix n k) C + pointOnesMatrix n (k • (-E)) := by
  rw [decryptPointMatrix_def, zsmul_neg, pointOnesMatrix_neg, sub_eq_add_neg]

/-- Decryption is a left inverse to encryption: for any $n > 0$, generator point $E$, shared scalar
$k \in \mathbb{Z}$, and plaintext point matrix $P$, decrypting the ciphertext
`encryptPointMatrix E k P` recovers $P$. -/
@[simp]
theorem decryptPointMatrix_encryptPointMatrix {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    decryptPointMatrix E k (encryptPointMatrix E k P) = P := by
  rw [decryptPointMatrix_def, encryptPointMatrix_def, ← mul_matrixPointMul,
    decryptionKeyMatrix_mul_encryptionKeyMatrix hn, one_matrixPointMul, add_sub_cancel_right]

/-- Encryption is a right inverse to decryption: for any $n > 0$, generator point $E$, shared
scalar $k \in \mathbb{Z}$, and ciphertext point matrix $C$, encrypting `decryptPointMatrix E k C`
recovers $C$. -/
@[simp]
theorem encryptPointMatrix_decryptPointMatrix {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    encryptPointMatrix E k (decryptPointMatrix E k C) = C := by
  rw [encryptPointMatrix_def, decryptPointMatrix_def, sub_add_cancel, ← mul_matrixPointMul,
    encryptionKeyMatrix_mul_decryptionKeyMatrix hn, one_matrixPointMul]

/-- For $n > 0$, modified ECC encryption `encryptPointMatrix E k` is a bijection on $n \times n$
matrices of points on $E_{\mathbb{F}_p}(a, b)$. -/
theorem encryptPointMatrix_bijective {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ) :
    Function.Bijective (encryptPointMatrix (n := n) E k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨decryptPointMatrix E k, ?_, ?_⟩
  · exact decryptPointMatrix_encryptPointMatrix hn E k
  · exact encryptPointMatrix_decryptPointMatrix hn E k

/-- End-to-end correctness of the ElGamal-Fibonacci ECC protocol: when Bob encrypts $P$ with his
shared key $k = E_1^e \pmod p$ and Alice decrypts with her recovered shared key $k = a^r \pmod p$,
Alice recovers the exact plaintext matrix $P$. -/
theorem protocol_decrypt_encrypt {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (β : ZMod p) (r e : ℕ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    decryptPointMatrix E ((receiverSharedScalar (ephemeralKey β e) r).val : ℤ)
      (encryptPointMatrix E ((senderSharedScalar (publicKeyComponent β r) e).val : ℤ) P) = P := by
  rw [senderSharedScalar_eq_receiverSharedScalar, decryptPointMatrix_encryptPointMatrix hn]

/-! ## Modulo-$p$ Encryption and Decryption -/

/-- Modulo-$p$ modified ECC encryption of an $n \times n$ plaintext point matrix $P$ on
$E_{\mathbb{F}_p}(a, b)$ using the reduced key matrix $K \equiv F_n^k \pmod p$ acting via canonical
representatives in $\{0, \dots, p - 1\}$. -/
@[expose]
def modEncryptPointMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    Matrix (Fin n) (Fin n) (ellipticCurve a b).Point :=
  modMatrixPointMul (modEncryptionKeyMatrix p n (k.val : ℤ))
    (P + pointOnesMatrix n (k.val • E))

/-- Defining equation for `modEncryptPointMatrix`. -/
theorem modEncryptPointMatrix_def {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modEncryptPointMatrix E k P =
      modMatrixPointMul (modEncryptionKeyMatrix p n (k.val : ℤ))
        (P + pointOnesMatrix n (k.val • E)) := by
  rfl

/-- Modulo-$p$ modified ECC decryption of an $n \times n$ ciphertext point matrix $C$ on
$E_{\mathbb{F}_p}(a, b)$ using the reduced decryption key matrix $D \equiv F_n^{-k} \pmod p$ acting
via canonical representatives in $\{0, \dots, p - 1\}$. -/
@[expose]
def modDecryptPointMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    Matrix (Fin n) (Fin n) (ellipticCurve a b).Point :=
  modMatrixPointMul (modDecryptionKeyMatrix p n (k.val : ℤ)) C -
    pointOnesMatrix n (k.val • E)

/-- Defining equation for `modDecryptPointMatrix`. -/
theorem modDecryptPointMatrix_def {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modDecryptPointMatrix E k C =
      modMatrixPointMul (modDecryptionKeyMatrix p n (k.val : ℤ)) C -
        pointOnesMatrix n (k.val • E) := by
  rfl

/-- Equivalence of the two modulo-$p$ decryption formulas $D C - k E J_{n \times n}$ and
$D C + k (-E) J_{n \times n}$. -/
theorem modDecryptPointMatrix_eq_add_neg {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modDecryptPointMatrix E k C =
      modMatrixPointMul (modDecryptionKeyMatrix p n (k.val : ℤ)) C +
        pointOnesMatrix n (k.val • (-E)) := by
  rw [modDecryptPointMatrix_def, smul_neg, pointOnesMatrix_neg, sub_eq_add_neg]

/-- When $p$ annihilates the point group of $E_{\mathbb{F}_p}(a, b)$ (for example, on an anomalous
curve with $|E(\mathbb{F}_p)| = p$), modulo-$p$ encryption coincides with integer encryption. -/
theorem modEncryptPointMatrix_eq_encryptPointMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hpE : ∀ Q : (ellipticCurve a b).Point, p • Q = 0)
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modEncryptPointMatrix E k P = encryptPointMatrix E (k.val : ℤ) P := by
  rw [modEncryptPointMatrix_def, encryptPointMatrix_def, modEncryptionKeyMatrix_eq_map_intCast,
    modMatrixPointMul_intCast_eq_matrixPointMul hpE, natCast_zsmul]

/-- When $p$ annihilates the point group of $E_{\mathbb{F}_p}(a, b)$, modulo-$p$ decryption
coincides with integer decryption. -/
theorem modDecryptPointMatrix_eq_decryptPointMatrix {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (hpE : ∀ Q : (ellipticCurve a b).Point, p • Q = 0)
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modDecryptPointMatrix E k C = decryptPointMatrix E (k.val : ℤ) C := by
  rw [modDecryptPointMatrix_def, decryptPointMatrix_def, modDecryptionKeyMatrix_eq_map_intCast,
    modMatrixPointMul_intCast_eq_matrixPointMul hpE, natCast_zsmul]

/-- Round-trip decryption of modulo-$p$ encrypted plaintext matrices when $n > 0$ and $p$
annihilates the point group of $E_{\mathbb{F}_p}(a, b)$. -/
theorem modDecryptPointMatrix_modEncryptPointMatrix {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {a b : ZMod p} (hpE : ∀ Q : (ellipticCurve a b).Point, p • Q = 0)
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modDecryptPointMatrix E k (modEncryptPointMatrix E k P) = P := by
  rw [modEncryptPointMatrix_eq_encryptPointMatrix hpE,
    modDecryptPointMatrix_eq_decryptPointMatrix hpE,
    decryptPointMatrix_encryptPointMatrix hn]

/-- Right-inverse round-trip for modulo-$p$ encryption and decryption when $n > 0$ and $p$
annihilates the point group of $E_{\mathbb{F}_p}(a, b)$. -/
theorem modEncryptPointMatrix_modDecryptPointMatrix {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {a b : ZMod p} (hpE : ∀ Q : (ellipticCurve a b).Point, p • Q = 0)
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modEncryptPointMatrix E k (modDecryptPointMatrix E k C) = C := by
  rw [modDecryptPointMatrix_eq_decryptPointMatrix hpE,
    modEncryptPointMatrix_eq_encryptPointMatrix hpE,
    encryptPointMatrix_decryptPointMatrix hn]

/-- When $n > 0$ and $p$ annihilates the point group of $E_{\mathbb{F}_p}(a, b)$, modulo-$p$
encryption `modEncryptPointMatrix E k` is a bijection on $n \times n$ point matrices. -/
theorem modEncryptPointMatrix_bijective {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (hpE : ∀ Q : (ellipticCurve a b).Point, p • Q = 0)
    (E : (ellipticCurve a b).Point) (k : ZMod p) :
    Function.Bijective (modEncryptPointMatrix (n := n) E k) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨modDecryptPointMatrix E k, ?_, ?_⟩
  · exact modDecryptPointMatrix_modEncryptPointMatrix hn hpE E k
  · exact modEncryptPointMatrix_modDecryptPointMatrix hn hpE E k

/-- End-to-end modulo-$p$ protocol round-trip: when Bob encrypts $P$ using `modEncryptPointMatrix`
with his shared scalar $E_1^e \in \mathbb{F}_p$ and Alice decrypts using `modDecryptPointMatrix`
with her shared scalar $a^r \in \mathbb{F}_p$, Alice recovers $P$. -/
theorem modProtocol_decrypt_encrypt {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (hpE : ∀ Q : (ellipticCurve a b).Point, p • Q = 0)
    (E : (ellipticCurve a b).Point) (β : ZMod p) (r e : ℕ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modDecryptPointMatrix E (receiverSharedScalar (ephemeralKey β e) r)
      (modEncryptPointMatrix E (senderSharedScalar (publicKeyComponent β r) e) P) = P := by
  rw [senderSharedScalar_eq_receiverSharedScalar,
    modDecryptPointMatrix_modEncryptPointMatrix hn hpE]

/-! ## Chosen-Plaintext Attack Equation and ECDLP Relationship -/

/-- The chosen-plaintext attack (CPA) ciphertext equation $C = K(P + k E J_{n \times n})$ relating
the plaintext matrix $P$, ciphertext matrix $C$, encryption key matrix $K = F_n^k$, and scalar
multiple offset $k E J_{n \times n}$. -/
theorem cpa_ciphertext_eq {p n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    encryptPointMatrix E k P =
      matrixPointMul (encryptionKeyMatrix n k) (P + pointOnesMatrix n (k • E)) := by
  rfl

/-- Applying the inverse Fibonacci key matrix $D = F_n^{-k}$ to the ciphertext $C$ and subtracting
the plaintext $P$ isolates the elliptic curve discrete logarithm offset matrix
$D C - P = k E J_{n \times n}$. -/
theorem ecdlp_offset_of_ciphertext {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ℤ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    matrixPointMul (decryptionKeyMatrix n k) (encryptPointMatrix E k P) - P =
      pointOnesMatrix n (k • E) := by
  rw [encryptPointMatrix_def, ← mul_matrixPointMul,
    decryptionKeyMatrix_mul_encryptionKeyMatrix hn, one_matrixPointMul, add_sub_cancel_left]

/-- Modulo-$p$ form of the ECDLP offset identity: when $p$ annihilates the point group of
$E_{\mathbb{F}_p}(a, b)$, multiplying the modulo-$p$ ciphertext by $D \equiv F_n^{-k} \pmod p$ and
subtracting $P$ yields the constant point matrix $k E J_{n \times n}$. -/
theorem mod_ecdlp_offset_of_ciphertext {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {a b : ZMod p}
    (hpE : ∀ Q : (ellipticCurve a b).Point, p • Q = 0)
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modMatrixPointMul (modDecryptionKeyMatrix p n (k.val : ℤ))
      (modEncryptPointMatrix E k P) - P =
      pointOnesMatrix n (k.val • E) := by
  rw [modEncryptPointMatrix_eq_encryptPointMatrix hpE, modDecryptionKeyMatrix_eq_map_intCast,
    modMatrixPointMul_intCast_eq_matrixPointMul hpE, ecdlp_offset_of_ciphertext hn,
    natCast_zsmul]

/-! ## Column-Major Plaintext Block Packing (Section 3, Step 4) -/

/-- Pack a block of $n^2$ points $P_0, \dots, P_{n^2 - 1}$ into an $n \times n$ matrix in
column-major order: entry $(i, j)$ is $P_{j n + i}$. -/
@[expose]
def packPointMatrix (n : ℕ) {A : Type*} (v : Fin (n * n) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ v ⟨(j : ℕ) * n + (i : ℕ), by
    have hi : (i : ℕ) < n := i.isLt
    have hj : (j : ℕ) + 1 ≤ n := j.isLt
    calc
      (j : ℕ) * n + (i : ℕ) < (j : ℕ) * n + n := Nat.add_lt_add_left hi _
      _ = ((j : ℕ) + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ n * n := Nat.mul_le_mul_right n hj⟩

/-- Entry evaluation of `packPointMatrix`. -/
@[simp, grind =]
theorem packPointMatrix_apply (n : ℕ) {A : Type*} (v : Fin (n * n) → A) (i j : Fin n) :
    packPointMatrix n v i j =
      v ⟨(j : ℕ) * n + (i : ℕ), by
        have hi : (i : ℕ) < n := i.isLt
        have hj : (j : ℕ) + 1 ≤ n := j.isLt
        calc
          (j : ℕ) * n + (i : ℕ) < (j : ℕ) * n + n := Nat.add_lt_add_left hi _
          _ = ((j : ℕ) + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ n * n := Nat.mul_le_mul_right n hj⟩ := by
  rfl

/-- Unpack an $n \times n$ point matrix back into a column-major vector of $n^2$ points. -/
@[expose]
def unpackPointMatrix (n : ℕ) {A : Type*} (P : Matrix (Fin n) (Fin n) A) : Fin (n * n) → A :=
  fun k ↦
    if hn : 0 < n then
      P ⟨(k : ℕ) % n, Nat.mod_lt _ hn⟩ ⟨(k : ℕ) / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩
    else
      Fin.elim0 (by
        have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
        subst h0
        simpa using k)

/-- Left inverse of column-major block packing. -/
@[simp]
theorem unpackPointMatrix_packPointMatrix (n : ℕ) {A : Type*} (v : Fin (n * n) → A) :
    unpackPointMatrix n (packPointMatrix n v) = v := by
  funext k
  by_cases hn : 0 < n
  · simp only [unpackPointMatrix, dite_eq_left hn, packPointMatrix_apply]
    congr 1
    ext
    dsimp only
    rw [mul_comm, Nat.div_add_mod]
  · exfalso
    have h0 : n = 0 := Nat.eq_zero_of_not_pos hn
    subst h0
    exact Fin.elim0 k

/-- Right inverse of column-major block packing. -/
@[simp]
theorem packPointMatrix_unpackPointMatrix (n : ℕ) {A : Type*} (P : Matrix (Fin n) (Fin n) A) :
    packPointMatrix n (unpackPointMatrix n P) = P := by
  ext i j
  have hn : 0 < n := Nat.zero_le (i : ℕ) |>.trans_lt i.isLt
  simp only [packPointMatrix_apply, unpackPointMatrix, dite_eq_left hn]
  congr 1
  · ext
    simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  · ext
    dsimp only
    rw [mul_comm (j : ℕ) n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]

/-- Equivalence between $n^2$-point blocks and $n \times n$ point matrices under column-major
packing. -/
@[expose]
def packPointMatrixEquiv (n : ℕ) (A : Type*) : (Fin (n * n) → A) ≃ Matrix (Fin n) (Fin n) A where
  toFun := packPointMatrix n
  invFun := unpackPointMatrix n
  left_inv := unpackPointMatrix_packPointMatrix n
  right_inv := packPointMatrix_unpackPointMatrix n

/-! ## General-Modulus Repair (Reduction Modulo Group or Subgroup Order $m$) -/

/-- Entrywise equivalence between modulo-$m$ and integer matrix-point multiplication when every
entry of $P$ is annihilated by $m > 0$. -/
private lemma modMatrixPointMul_intCast_eq_of_entry {m n : ℕ} [NeZero m] {A : Type*}
    [AddCommGroup A] (K : Matrix (Fin n) (Fin n) ℤ) (P : Matrix (Fin n) (Fin n) A)
    (hmP : ∀ i j : Fin n, m • P i j = 0) :
    modMatrixPointMul (K.map Int.cast : Matrix (Fin n) (Fin n) (ZMod m)) P =
      matrixPointMul K P := by
  ext i j
  simp only [modMatrixPointMul_apply, matrixPointMul_apply, Matrix.map_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hQ : m • P l j = 0 := hmP l j
  rw [← natCast_zsmul, ZMod.val_intCast]
  have hdiv : K i l % (m : ℤ) + (m : ℤ) * (K i l / (m : ℤ)) = K i l :=
    Int.emod_add_mul_ediv (K i l) (m : ℤ)
  have hkill : ((m : ℤ) * (K i l / (m : ℤ))) • P l j = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hQ, smul_zero]
  calc
    (K i l % (m : ℤ)) • P l j =
        (K i l % (m : ℤ)) • P l j + ((m : ℤ) * (K i l / (m : ℤ))) • P l j := by
      rw [hkill, add_zero]
    _ = (K i l % (m : ℤ) + (m : ℤ) * (K i l / (m : ℤ))) • P l j := (add_zsmul _ _ _).symm
    _ = K i l • P l j := by rw [hdiv]

/-- Modified ECC encryption with generalized Fibonacci key matrix reduced modulo an arbitrary
modulus $m$ (in particular $m = |E_{\mathbb{F}_p}(a, b)|$ or $m = \mathrm{ord}(E)$):
$C = (F_n^k \bmod m) (P + k E J_{n \times n})$. -/
@[expose]
def modOrderEncryptPointMatrix {p m n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    Matrix (Fin n) (Fin n) (ellipticCurve a b).Point :=
  modMatrixPointMul (modEncryptionKeyMatrix m n (k.val : ℤ))
    (P + pointOnesMatrix n (k.val • E))

/-- Modified ECC decryption with inverse generalized Fibonacci key matrix reduced modulo an
arbitrary modulus $m$: $P = (F_n^{-k} \bmod m) C - k E J_{n \times n}$. -/
@[expose]
def modOrderDecryptPointMatrix {p m n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    Matrix (Fin n) (Fin n) (ellipticCurve a b).Point :=
  modMatrixPointMul (modDecryptionKeyMatrix m n (k.val : ℤ)) C -
    pointOnesMatrix n (k.val • E)

/-- When the reduction modulus $m$ equals the field prime $p$, `modOrderEncryptPointMatrix`
coincides definitionally with `modEncryptPointMatrix`. -/
theorem modOrderEncryptPointMatrix_eq_modEncryptPointMatrix {p n : ℕ} [Fact p.Prime]
    {a b : ZMod p} (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modOrderEncryptPointMatrix (m := p) E k P = modEncryptPointMatrix E k P := by
  rfl

/-- When the reduction modulus $m$ equals the field prime $p$, `modOrderDecryptPointMatrix`
coincides definitionally with `modDecryptPointMatrix`. -/
theorem modOrderDecryptPointMatrix_eq_modDecryptPointMatrix {p n : ℕ} [Fact p.Prime]
    {a b : ZMod p} (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modOrderDecryptPointMatrix (m := p) E k C = modDecryptPointMatrix E k C := by
  rfl

/-- Equivalence of the two modulo-$m$ decryption formulas $D C - k E J_{n \times n}$ and
$D C + k (-E) J_{n \times n}$. -/
theorem modOrderDecryptPointMatrix_eq_add_neg {p m n : ℕ} [Fact p.Prime] {a b : ZMod p}
    (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modOrderDecryptPointMatrix (m := m) E k C =
      modMatrixPointMul (modDecryptionKeyMatrix m n (k.val : ℤ)) C +
        pointOnesMatrix n (k.val • (-E)) := by
  rw [modOrderDecryptPointMatrix, smul_neg, pointOnesMatrix_neg, sub_eq_add_neg]

/-- When a positive modulus $m$ annihilates both $E$ and every entry of $P$, modulo-$m$ encryption
coincides with exact integer-matrix encryption. -/
theorem modOrderEncryptPointMatrix_eq_encryptPointMatrix {p m n : ℕ} [Fact p.Prime] [NeZero m]
    {a b : ZMod p} (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point)
    (hmE : m • E = 0) (hmP : ∀ i j : Fin n, m • P i j = 0) :
    modOrderEncryptPointMatrix (m := m) E k P = encryptPointMatrix E (k.val : ℤ) P := by
  rw [modOrderEncryptPointMatrix, encryptPointMatrix_def, modEncryptionKeyMatrix_eq_map_intCast,
    modMatrixPointMul_intCast_eq_of_entry, natCast_zsmul]
  intro i j
  simp only [Matrix.add_apply, pointOnesMatrix_apply, smul_add, hmP i j, zero_add]
  rw [smul_comm, hmE, smul_zero]

/-- When a positive modulus $m$ annihilates $E$ and every entry of $C$, modulo-$m$ decryption
coincides with exact integer-matrix decryption. -/
theorem modOrderDecryptPointMatrix_eq_decryptPointMatrix {p m n : ℕ} [Fact p.Prime] [NeZero m]
    {a b : ZMod p} (E : (ellipticCurve a b).Point) (k : ZMod p)
    (C : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point)
    (hmC : ∀ i j : Fin n, m • C i j = 0) :
    modOrderDecryptPointMatrix (m := m) E k C = decryptPointMatrix E (k.val : ℤ) C := by
  rw [modOrderDecryptPointMatrix, decryptPointMatrix_def, modDecryptionKeyMatrix_eq_map_intCast,
    modMatrixPointMul_intCast_eq_of_entry _ _ hmC, natCast_zsmul]

/-- Annihilation of `modOrderEncryptPointMatrix` entries when $m$ annihilates $E$ and $P$. -/
private lemma nsmul_modOrderEncryptPointMatrix {p m n : ℕ} [Fact p.Prime] [NeZero m]
    {a b : ZMod p} (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point)
    (hmE : m • E = 0) (hmP : ∀ i j : Fin n, m • P i j = 0) (i j : Fin n) :
    m • modOrderEncryptPointMatrix (m := m) E k P i j = 0 := by
  rw [modOrderEncryptPointMatrix_eq_encryptPointMatrix E k P hmE hmP, encryptPointMatrix_def,
    matrixPointMul_apply, Finset.smul_sum]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [smul_comm m (encryptionKeyMatrix n (k.val : ℤ) i l)]
  have hzero : m • (P + pointOnesMatrix n ((k.val : ℤ) • E)) l j = 0 := by
    simp only [Matrix.add_apply, pointOnesMatrix_apply, smul_add, hmP l j, zero_add]
    rw [smul_comm m (k.val : ℤ), hmE, smul_zero]
  rw [hzero, smul_zero]

/-- Round-trip correctness of modulo-$m$ encryption and decryption when $m > 0$ annihilates $E$ and
every entry of $P$. -/
theorem modOrderDecryptPointMatrix_modOrderEncryptPointMatrix {p m n : ℕ} [Fact p.Prime]
    [NeZero m] (hn : 0 < n) {a b : ZMod p} (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point)
    (hmE : m • E = 0) (hmP : ∀ i j : Fin n, m • P i j = 0) :
    modOrderDecryptPointMatrix (m := m) E k (modOrderEncryptPointMatrix (m := m) E k P) = P := by
  have hmC := nsmul_modOrderEncryptPointMatrix (m := m) E k P hmE hmP
  rw [modOrderDecryptPointMatrix_eq_decryptPointMatrix E k _ hmC,
    modOrderEncryptPointMatrix_eq_encryptPointMatrix E k P hmE hmP,
    decryptPointMatrix_encryptPointMatrix hn]

/-- End-to-end protocol correctness for any positive modulus $m$ annihilating $E$ and every entry
of $P$. -/
theorem modOrderProtocol_decrypt_encrypt {p m n : ℕ} [Fact p.Prime] [NeZero m] (hn : 0 < n)
    {a b : ZMod p} (E : (ellipticCurve a b).Point) (β : ZMod p) (r e : ℕ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point)
    (hmE : m • E = 0) (hmP : ∀ i j : Fin n, m • P i j = 0) :
    modOrderDecryptPointMatrix (m := m) E (receiverSharedScalar (ephemeralKey β e) r)
      (modOrderEncryptPointMatrix (m := m) E (senderSharedScalar (publicKeyComponent β r) e) P) =
      P := by
  rw [senderSharedScalar_eq_receiverSharedScalar,
    modOrderDecryptPointMatrix_modOrderEncryptPointMatrix hn E _ P hmE hmP]

/-- Finiteness of the rational point group of a nonsingular short Weierstrass curve over
$\mathbb{F}_p$ ($p \ne 2$). -/
private lemma finite_ellipticCurve_point {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {a b : ZMod p}
    (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Finite (ellipticCurve a b).Point :=
  Finite.of_equiv (Option {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1 + b})
    (ellipticCurvePointEquiv hp2 hΔ).symm

/-- Unconditional end-to-end protocol correctness on EVERY nonsingular short Weierstrass elliptic
curve $E_{\mathbb{F}_p}(a, b)$ ($p \ne 2$, $4a^3 + 27b^2 \ne 0$) when the Fibonacci key matrices
are reduced modulo the curve group order $N = |E_{\mathbb{F}_p}(a, b)|$. -/
theorem modCardProtocol_decrypt_encrypt {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 0 < n)
    {a b : ZMod p} (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (E : (ellipticCurve a b).Point) (β : ZMod p) (r e : ℕ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point) :
    modOrderDecryptPointMatrix (m := Nat.card (ellipticCurve a b).Point) E
      (receiverSharedScalar (ephemeralKey β e) r)
      (modOrderEncryptPointMatrix (m := Nat.card (ellipticCurve a b).Point) E
        (senderSharedScalar (publicKeyComponent β r) e) P) = P := by
  have _ : Finite (ellipticCurve a b).Point := finite_ellipticCurve_point hp2 hΔ
  have _ : NeZero (Nat.card (ellipticCurve a b).Point) := ⟨Nat.card_pos.ne'⟩
  have hkill : ∀ Q : (ellipticCurve a b).Point, Nat.card (ellipticCurve a b).Point • Q = 0 :=
    fun Q ↦ addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard Q)
  exact modOrderProtocol_decrypt_encrypt hn E β r e P (hkill E) (fun i j ↦ hkill (P i j))

/-- Unconditional end-to-end protocol correctness on any cyclic subgroup $G = \langle E \rangle$ of
any nonsingular short Weierstrass elliptic curve $E_{\mathbb{F}_p}(a, b)$ ($p \ne 2$,
$4a^3 + 27b^2 \ne 0$) when the Fibonacci key matrices are reduced modulo the subgroup order
$m = \mathrm{ord}(E)$ and every plaintext entry lies in $G$. -/
theorem modSubgroupProtocol_decrypt_encrypt {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 0 < n)
    {a b : ZMod p} (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0)
    (E : (ellipticCurve a b).Point) (β : ZMod p) (r e : ℕ)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point)
    (hP : ∀ i j : Fin n, P i j ∈ AddSubgroup.zmultiples E) :
    modOrderDecryptPointMatrix (m := addOrderOf E) E
      (receiverSharedScalar (ephemeralKey β e) r)
      (modOrderEncryptPointMatrix (m := addOrderOf E) E
        (senderSharedScalar (publicKeyComponent β r) e) P) = P := by
  have _ : Finite (ellipticCurve a b).Point := finite_ellipticCurve_point hp2 hΔ
  have hpos : 0 < addOrderOf E := (isOfFinAddOrder_of_finite E).addOrderOf_pos
  have _ : NeZero (addOrderOf E) := ⟨hpos.ne'⟩
  have hmE : addOrderOf E • E = 0 := addOrderOf_nsmul_eq_zero E
  have hmP : ∀ i j : Fin n, addOrderOf E • P i j = 0 := by
    intro i j
    rcases AddSubgroup.mem_zmultiples_iff.mp (hP i j) with ⟨t, ht⟩
    rw [← ht, smul_comm, hmE, smul_zero]
  exact modOrderProtocol_decrypt_encrypt hn E β r e P hmE hmP

/-- Modulo-$m$ form of the ECDLP offset identity when $m > 0$ annihilates $E$ and every entry of
$P$. -/
theorem modOrder_ecdlp_offset_of_ciphertext {p m n : ℕ} [Fact p.Prime] [NeZero m] (hn : 0 < n)
    {a b : ZMod p} (E : (ellipticCurve a b).Point) (k : ZMod p)
    (P : Matrix (Fin n) (Fin n) (ellipticCurve a b).Point)
    (hmE : m • E = 0) (hmP : ∀ i j : Fin n, m • P i j = 0) :
    modMatrixPointMul (modDecryptionKeyMatrix m n (k.val : ℤ))
      (modOrderEncryptPointMatrix (m := m) E k P) - P =
      pointOnesMatrix n (k.val • E) := by
  have hmC := nsmul_modOrderEncryptPointMatrix (m := m) E k P hmE hmP
  rw [modDecryptionKeyMatrix_eq_map_intCast, modMatrixPointMul_intCast_eq_of_entry _ _ hmC,
    modOrderEncryptPointMatrix_eq_encryptPointMatrix E k P hmE hmP,
    ecdlp_offset_of_ciphertext hn, natCast_zsmul]

end Papers.arxiv_2112_11013
