module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustapha Raïs, "Discriminants et sommes de
   carr\'es", arXiv:2107.08081, https://arxiv.org/abs/2107.08081. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
import TauCeti.Analysis.Matrix.Normal
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Ilyushechkin's Formula for the Discriminant of Normal and Symmetric Matrices

This file formalizes §1.6 of Mustapha Raïs's preprint *Discriminants et Sommes de carrés*
(arXiv:2107.08081v1), proving Ilyushechkin's theorem expressing the modulus of the discriminant of
the characteristic polynomial of a complex normal matrix as the sum of the squared moduli of the
maximal minors of its $n^2 \times n$ matrix of powers $Z_*$, together with its specialization to
real symmetric matrices. The real symmetric exterior-power refinement lives in
`Papers.arxiv_2107_08081.IlyushechkinSymm`.

## Main definitions

* `finProdLexLinearOrder`: the lexicographic linear order on `Fin n × Fin n`.
* `ilyushechkinMatrix`: the $n^2 \times n$ matrix $Z_*$ with entry $(Z^k)_{ij}$ at row `(i, j)`
  and column `k`.
* `ilyushechkinWedge`: the $n$-vector $I_n \wedge Z \wedge \cdots \wedge Z^{n-1}$ in
  `⋀[R]^n (Fin n × Fin n → R)`.
* `ilyushechkinMinor`: the maximal minor of `ilyushechkinMatrix Z` on an $n$-element row subset
  `s : Set.powersetCard (Fin n × Fin n) n`.

## Main results

* `trace_single_mul_pow` and `ilyushechkinMatrix_eq_trace_single_mul`:
  $\mathrm{Tr}(E_{ji} Z^k) = (Z^k)_{ij} = (Z_*)_{(i, j), k}$.
* `repr_ilyushechkinWedge`: the Plücker coordinates of `ilyushechkinWedge Z` in the standard
  exterior-power basis equal `ilyushechkinMinor Z s`.
* `det_conjTranspose_ilyushechkinMatrix_mul_self`: Cauchy–Binet expansion of
  $\det ((Z_*)^* Z_*)$ into maximal minors of $Z_*$.
* `sum_norm_sq_ilyushechkinMinor_conj_unitary`: $U(n)$-invariance of the sum of squared moduli of
  maximal minors of $Z_*$.
* `norm_discr_charpoly_eq_sum_norm_sq_ilyushechkinMinor`: Ilyushechkin's theorem for complex
  normal matrices, $|D(Z)| = \sum_\alpha |M_\alpha(Z)|^2$.
* `discr_charpoly_eq_sum_sq_ilyushechkinMinor` and `discr_charpoly_nonneg_of_isSymm`: for a real
  symmetric matrix $X$, $D(X) = \sum_\alpha M_\alpha(X)^2 \ge 0$.
* `exists_normal_fin_two_discr_eq_four`: concrete non-diagonal $2 \times 2$ complex normal matrix
  witness.

## Source correspondence

Formalizes `main.tex` §1.6 (lines 464–516), including
``.

## Source note

In `main.tex` line 469, the column index range of the $n^2 \times n$
matrix $Z_*$ is written $0 \le k \le n$ rather than $0 \le k \le n - 1$ (`k : Fin n`); throughout
the rest of §1.6 (lines 466 and 499) the $n$ columns are $k = 0, \ldots, n - 1$.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08081

open Matrix
open scoped Matrix

/-! ### Ilyushechkin Matrix, Wedge Product, and Plücker Coordinates -/

section IlyushechkinMatrix

/-- The lexicographic linear order on pairs of indices `Fin n × Fin n`, matching the
lexicographic ordering of the standard matrix-unit basis `E_{i, j}`. -/
@[instance_reducible]
def finProdLexLinearOrder (n : ℕ) : LinearOrder (Fin n × Fin n) :=
  LinearOrder.lift' (⇑(toLex : (Fin n × Fin n) ≃ Fin n ×ₗ Fin n)) (Equiv.injective _)

/-- Ordering characterization for `finProdLexLinearOrder n`. -/
theorem finProdLexLinearOrder_le_iff (n : ℕ) (p q : Fin n × Fin n) :
    @LE.le (Fin n × Fin n) (finProdLexLinearOrder n).toLE p q ↔
      p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2 := by
  exact Prod.Lex.toLex_le_toLex

/-- Strict ordering characterization for `finProdLexLinearOrder n`. -/
theorem finProdLexLinearOrder_lt_iff (n : ℕ) (p q : Fin n × Fin n) :
    @LT.lt (Fin n × Fin n) (finProdLexLinearOrder n).toLT p q ↔
      p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 := by
  exact Prod.Lex.toLex_lt_toLex

/-- The $n^2 \times n$ Ilyushechkin matrix `Z_*` attached to an $n \times n$ matrix `Z`, with
entry `(Z ^ (k : ℕ)) i j` at row `(i, j)` and column `k`. -/
def ilyushechkinMatrix {n : ℕ} {R : Type*} [Semiring R] (Z : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n) R :=
  Matrix.of fun (p : Fin n × Fin n) (k : Fin n) ↦ (Z ^ (k : ℕ)) p.1 p.2

/-- Definitional unfolding of `ilyushechkinMatrix`. -/
theorem ilyushechkinMatrix_def {n : ℕ} {R : Type*} [Semiring R] (Z : Matrix (Fin n) (Fin n) R) :
    ilyushechkinMatrix Z =
      Matrix.of fun (p : Fin n × Fin n) (k : Fin n) ↦ (Z ^ (k : ℕ)) p.1 p.2 := by
  rfl

/-- Entrywise evaluation of `ilyushechkinMatrix`. -/
@[simp, grind =]
theorem ilyushechkinMatrix_apply {n : ℕ} {R : Type*} [Semiring R] (Z : Matrix (Fin n) (Fin n) R)
    (p : Fin n × Fin n) (k : Fin n) :
    ilyushechkinMatrix Z p k = (Z ^ (k : ℕ)) p.1 p.2 := by
  rfl

/-- Trace formula for entries of `Z ^ k`: `\mathrm{Tr}(E_{ji} Z^k) = (Z^k)_{ij}`. -/
theorem trace_single_mul_pow {n : ℕ} {R : Type*} [Semiring R] (Z : Matrix (Fin n) (Fin n) R)
    (i j k : Fin n) :
    (Matrix.single j i (1 : R) * Z ^ (k : ℕ)).trace = (Z ^ (k : ℕ)) i j := by
  simp [Matrix.trace_single_mul]

/-- Trace characterization of the entries of `ilyushechkinMatrix Z`:
`(Z_*)_{(i, j), k} = \mathrm{Tr}(E_{ji} Z^k)`. -/
theorem ilyushechkinMatrix_eq_trace_single_mul {n : ℕ} {R : Type*} [Semiring R]
    (Z : Matrix (Fin n) (Fin n) R) (i j k : Fin n) :
    ilyushechkinMatrix Z (i, j) k = (Matrix.single j i (1 : R) * Z ^ (k : ℕ)).trace :=
  (trace_single_mul_pow Z i j k).symm

/-- Entrywise ring homomorphisms commute with `ilyushechkinMatrix`. -/
theorem ilyushechkinMatrix_map {n : ℕ} {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (Z : Matrix (Fin n) (Fin n) R) :
    ilyushechkinMatrix (Z.map f) = (ilyushechkinMatrix Z).map f := by
  ext p k
  simp only [ilyushechkinMatrix_apply, Matrix.map_apply]
  change (f.mapMatrix Z ^ (k : ℕ)) p.1 p.2 = f ((Z ^ (k : ℕ)) p.1 p.2)
  rw [← map_pow f.mapMatrix Z (k : ℕ), RingHom.mapMatrix_apply, Matrix.map_apply]

/-- The $n$-vector $I_n \wedge Z \wedge Z^2 \wedge \cdots \wedge Z^{n-1}$ in
`⋀[R]^n (Fin n × Fin n → R)`. -/
def ilyushechkinWedge {n : ℕ} {R : Type*} [CommRing R] (Z : Matrix (Fin n) (Fin n) R) :
    ⋀[R]^n (Fin n × Fin n → R) :=
  exteriorPower.ιMulti R n (fun k (p : Fin n × Fin n) ↦ (Z ^ (k : ℕ)) p.1 p.2)

/-- Definitional unfolding of `ilyushechkinWedge`. -/
theorem ilyushechkinWedge_def {n : ℕ} {R : Type*} [CommRing R] (Z : Matrix (Fin n) (Fin n) R) :
    ilyushechkinWedge Z =
      exteriorPower.ιMulti R n (fun k (p : Fin n × Fin n) ↦ (Z ^ (k : ℕ)) p.1 p.2) := by
  rfl

/-- Maximal minor of `ilyushechkinMatrix Z` on an $n$-element subset of row pairs
`s : Set.powersetCard (Fin n × Fin n) n`, ordered by a linear order on `Fin n × Fin n`. -/
def ilyushechkinMinor {n : ℕ} {R : Type*} [CommRing R] [LinearOrder (Fin n × Fin n)]
    (Z : Matrix (Fin n) (Fin n) R) (s : Set.powersetCard (Fin n × Fin n) n) : R :=
  ((ilyushechkinMatrix Z).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det

/-- Definitional unfolding of `ilyushechkinMinor`. -/
theorem ilyushechkinMinor_def {n : ℕ} {R : Type*} [CommRing R] [LinearOrder (Fin n × Fin n)]
    (Z : Matrix (Fin n) (Fin n) R) (s : Set.powersetCard (Fin n × Fin n) n) :
    ilyushechkinMinor Z s =
      ((ilyushechkinMatrix Z).submatrix (Set.powersetCard.ofFinEmbEquiv.symm s) id).det := by
  rfl

/-- Each maximal minor `ilyushechkinMinor Z s` equals the corresponding Plücker coordinate of
the columns of `ilyushechkinMatrix Z`. -/
theorem ilyushechkinMinor_eq_plucker {n : ℕ} {R : Type*} [CommRing R]
    [LinearOrder (Fin n × Fin n)] (Z : Matrix (Fin n) (Fin n) R)
    (s : Set.powersetCard (Fin n × Fin n) n) :
    ilyushechkinMinor Z s =
      TauCeti.plucker (fun k (p : Fin n × Fin n) ↦ (Z ^ (k : ℕ)) p.1 p.2) s := by
  rw [ilyushechkinMinor_def, TauCeti.plucker_apply, ← Matrix.det_transpose]
  congr 1

/-- The Plücker coordinates of `ilyushechkinWedge Z` in the standard exterior-power basis equal
`ilyushechkinMinor Z s`. -/
theorem repr_ilyushechkinWedge {n : ℕ} {R : Type*} [CommRing R] [LinearOrder (Fin n × Fin n)]
    (Z : Matrix (Fin n) (Fin n) R) (s : Set.powersetCard (Fin n × Fin n) n) :
    ((Pi.basisFun R (Fin n × Fin n)).exteriorPower n).repr (ilyushechkinWedge Z) s =
      ilyushechkinMinor Z s := by
  rw [ilyushechkinWedge_def, ← TauCeti.plucker_eq_repr_ιMulti, ilyushechkinMinor_eq_plucker]

/-- Ring homomorphisms applied entrywise commute with `ilyushechkinMinor`. -/
theorem ilyushechkinMinor_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    [LinearOrder (Fin n × Fin n)] (f : R →+* S) (Z : Matrix (Fin n) (Fin n) R)
    (s : Set.powersetCard (Fin n × Fin n) n) :
    ilyushechkinMinor (Z.map f) s = f (ilyushechkinMinor Z s) := by
  rw [ilyushechkinMinor_def, ilyushechkinMinor_def, ilyushechkinMatrix_map,
    ← RingHom.map_det_submatrix]

end IlyushechkinMatrix

/-! ### $U(n)$-Invariance and Ilyushechkin's Theorem -/

section UnitaryInvarianceAndTheorem

/-- Entrywise formula for the Hermitian Gram matrix `(Z_*)ᴴ * Z_*`: its `(k, l)` entry is the
Frobenius inner product `\mathrm{Tr}((Z^k)ᴴ Z^l)`. -/
theorem conjTranspose_ilyushechkinMatrix_mul_self_apply {n : ℕ} {R : Type*} [CommRing R]
    [StarRing R] (Z : Matrix (Fin n) (Fin n) R) (k l : Fin n) :
    ((ilyushechkinMatrix Z)ᴴ * ilyushechkinMatrix Z) k l =
      ((Z ^ (k : ℕ))ᴴ * Z ^ (l : ℕ)).trace := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ilyushechkinMatrix_apply,
    Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

private lemma conjTranspose_ilyushechkinMatrix_mul_self_eq_transpose {n : ℕ} {R : Type*}
    [CommRing R] [StarRing R] (Z : Matrix (Fin n) (Fin n) R) :
    (ilyushechkinMatrix Z)ᴴ * ilyushechkinMatrix Z =
      ((Matrix.of fun (k : Fin n) (p : Fin n × Fin n) ↦ (Z ^ (k : ℕ)) p.1 p.2) *
        (Matrix.of fun (k : Fin n) (p : Fin n × Fin n) ↦ (Z ^ (k : ℕ)) p.1 p.2)ᴴ)ᵀ := by
  ext k l
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, ilyushechkinMatrix_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact mul_comm _ _

/-- Cauchy–Binet formula for `ilyushechkinMatrix Z`: the determinant of `(Z_*)ᴴ * Z_*` equals
the sum over all maximal row subsets `s` of
`ilyushechkinMinor Z s * star (ilyushechkinMinor Z s)`. -/
theorem det_conjTranspose_ilyushechkinMatrix_mul_self {n : ℕ} {R : Type*} [CommRing R]
    [StarRing R] [LinearOrder (Fin n × Fin n)] (Z : Matrix (Fin n) (Fin n) R) :
    ((ilyushechkinMatrix Z)ᴴ * ilyushechkinMatrix Z).det =
      ∑ s : Set.powersetCard (Fin n × Fin n) n,
        ilyushechkinMinor Z s * star (ilyushechkinMinor Z s) := by
  rw [conjTranspose_ilyushechkinMatrix_mul_self_eq_transpose, Matrix.det_transpose,
    TauCeti.det_mul_conjTranspose_eq_sum_plucker_mul_star]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [ilyushechkinMinor_eq_plucker]

/-- Over `ℂ`, the sum of squared moduli of the maximal minors of `Z_*` embeds as the determinant
of `(Z_*)ᴴ * Z_*`. -/
theorem ofReal_sum_norm_sq_ilyushechkinMinor {n : ℕ} [LinearOrder (Fin n × Fin n)]
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ((∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor Z s‖ ^ 2 : ℝ) : ℂ) =
      ((ilyushechkinMatrix Z)ᴴ * ilyushechkinMatrix Z).det := by
  rw [det_conjTranspose_ilyushechkinMatrix_mul_self]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Complex.star_def, mul_comm, Complex.conj_mul']

/-- Over `ℂ`, the sum of squared moduli of the maximal minors of `Z_*` equals the real part of
`\det ((Z_*)ᴴ * Z_*)`. -/
theorem sum_norm_sq_ilyushechkinMinor_eq_re_det {n : ℕ} [LinearOrder (Fin n × Fin n)]
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor Z s‖ ^ 2 =
      ((ilyushechkinMatrix Z)ᴴ * ilyushechkinMatrix Z).det.re := by
  rw [← ofReal_sum_norm_sq_ilyushechkinMinor Z, Complex.ofReal_re]

/-- Over `ℂ`, the sum of squared moduli of the maximal minors of `Z_*` equals the modulus of
`\det ((Z_*)ᴴ * Z_*)`. -/
theorem sum_norm_sq_ilyushechkinMinor_eq_norm_det {n : ℕ} [LinearOrder (Fin n × Fin n)]
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor Z s‖ ^ 2 =
      ‖((ilyushechkinMatrix Z)ᴴ * ilyushechkinMatrix Z).det‖ := by
  rw [← ofReal_sum_norm_sq_ilyushechkinMinor Z, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma unitary_conj_pow {n : ℕ} (U Z : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : ℕ) :
    (star U * Z * U) ^ k = star U * Z ^ k * U := by
  have hmul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  induction k with
  | zero => simp [hmul']
  | succ k ih =>
    calc
      (star U * Z * U) ^ (k + 1) = (star U * Z * U) ^ k * (star U * Z * U) := pow_succ _ _
      _ = (star U * Z ^ k * U) * (star U * Z * U) := by rw [ih]
      _ = star U * Z ^ k * (U * star U) * Z * U := by simp only [Matrix.mul_assoc]
      _ = star U * Z ^ (k + 1) * U := by
        rw [hmul, Matrix.mul_one, pow_succ]
        simp only [Matrix.mul_assoc]

/-- Unitary conjugation preserves the Hermitian Gram matrix `(Z_*)ᴴ * Z_*`. -/
theorem conjTranspose_ilyushechkinMatrix_mul_self_conj_unitary {n : ℕ}
    (U Z : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (ilyushechkinMatrix (star U * Z * U))ᴴ * ilyushechkinMatrix (star U * Z * U) =
      (ilyushechkinMatrix Z)ᴴ * ilyushechkinMatrix Z := by
  have hright : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  ext k l
  rw [conjTranspose_ilyushechkinMatrix_mul_self_apply,
    conjTranspose_ilyushechkinMatrix_mul_self_apply,
    unitary_conj_pow U Z hU k, unitary_conj_pow U Z hU l]
  have hprod :
      (star U * Z ^ (k : ℕ) * U)ᴴ * (star U * Z ^ (l : ℕ) * U) =
        Uᴴ * ((Z ^ (k : ℕ))ᴴ * Z ^ (l : ℕ)) * U := by
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hright,
      Matrix.one_mul]
  rw [hprod, Matrix.trace_mul_cycle, hright, Matrix.one_mul]

/-- **$U(n)$-invariance**: unitary conjugation preserves the sum of squared moduli of maximal
minors of the Ilyushechkin matrix `Z_*`. -/
theorem sum_norm_sq_ilyushechkinMinor_conj_unitary {n : ℕ} [LinearOrder (Fin n × Fin n)]
    (U Z : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor (star U * Z * U) s‖ ^ 2 =
      ∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor Z s‖ ^ 2 := by
  rw [sum_norm_sq_ilyushechkinMinor_eq_re_det, sum_norm_sq_ilyushechkinMinor_eq_re_det,
    conjTranspose_ilyushechkinMatrix_mul_self_conj_unitary U Z hU]

/-- For a diagonal matrix `Matrix.diagonal d`, `(Z_*)ᴴ * Z_*` equals `(vandermonde (star d))ᵀ *
vandermonde d`. -/
theorem conjTranspose_ilyushechkinMatrix_mul_self_diagonal {n : ℕ} (d : Fin n → ℂ) :
    (ilyushechkinMatrix (Matrix.diagonal d))ᴴ * ilyushechkinMatrix (Matrix.diagonal d) =
      (Matrix.vandermonde (star d))ᵀ * Matrix.vandermonde d := by
  ext k l
  rw [conjTranspose_ilyushechkinMatrix_mul_self_apply, Matrix.diagonal_pow, Matrix.diagonal_pow,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.vandermonde_apply, star_pow]

/-- For a diagonal complex matrix, the modulus of the discriminant of its characteristic
polynomial equals `‖(Matrix.vandermonde d).det‖ ^ 2`. -/
theorem norm_discr_charpoly_diagonal {n : ℕ} (d : Fin n → ℂ) :
    ‖(Matrix.diagonal d).charpoly.discr‖ = ‖(Matrix.vandermonde d).det‖ ^ 2 := by
  rw [Matrix.charpoly_diagonal, Polynomial.discr_prod_X_sub_C, Matrix.det_vandermonde]
  have hsq :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (d i - d j) ^ 2) =
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (d j - d i)) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    ring
  rw [hsq, norm_pow]

/-- **Ilyushechkin's theorem**: for any complex normal matrix `Z`, the modulus of the discriminant
of its characteristic polynomial equals the sum of the squared moduli of the maximal minors of
`ilyushechkinMatrix Z`. -/
theorem norm_discr_charpoly_eq_sum_norm_sq_ilyushechkinMinor {n : ℕ}
    [LinearOrder (Fin n × Fin n)] (Z : Matrix (Fin n) (Fin n) ℂ) [IsStarNormal Z] :
    ‖Z.charpoly.discr‖ =
      ∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor Z s‖ ^ 2 := by
  obtain ⟨U, hU, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal Z
  have hchar : (star U * Z * U).charpoly = Z.charpoly := by
    rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hU,
      Matrix.one_mul]
  have hsum :
      ∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor (Matrix.diagonal d) s‖ ^ 2 =
        ‖(Matrix.vandermonde d).det‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [ofReal_sum_norm_sq_ilyushechkinMinor, conjTranspose_ilyushechkinMatrix_mul_self_diagonal,
      Matrix.det_mul, Matrix.det_transpose]
    have hv : (Matrix.vandermonde (star d)).det = star (Matrix.vandermonde d).det := by
      have hmap : Matrix.vandermonde (star d) =
          (starRingEnd ℂ).mapMatrix (Matrix.vandermonde d) := by
        ext i j
        simp [Matrix.vandermonde_apply]
      rw [hmap, ← RingHom.map_det, Complex.star_def]
    rw [hv, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  rw [← hchar, hdiag, norm_discr_charpoly_diagonal, ← hsum, ← hdiag,
    sum_norm_sq_ilyushechkinMinor_conj_unitary U Z hU]

end UnitaryInvarianceAndTheorem

/-! ### Real Symmetric Specialization -/

section RealSymmetricSpecialization

/-- The characteristic polynomial of a real symmetric matrix has nonnegative discriminant. -/
theorem discr_charpoly_nonneg_of_isSymm {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    0 ≤ X.charpoly.discr := by
  have hXh : X.IsHermitian := hX
  rw [hXh.charpoly_eq, Polynomial.discr_prod_X_sub_C]
  exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ sq_nonneg _

/-- For any real symmetric matrix `X`, `X.charpoly.discr` equals the sum of the squares of the
maximal minors of `ilyushechkinMatrix X`. -/
theorem discr_charpoly_eq_sum_sq_ilyushechkinMinor {n : ℕ} [LinearOrder (Fin n × Fin n)]
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) :
    X.charpoly.discr =
      ∑ s : Set.powersetCard (Fin n × Fin n) n, (ilyushechkinMinor X s) ^ 2 := by
  let Xc : Matrix (Fin n) (Fin n) ℂ := X.map Complex.ofRealHom
  have hXc : Xc.IsHermitian := by
    ext i j
    simp [Xc, Matrix.conjTranspose_apply, hX.apply i j]
  have hnorm : IsStarNormal Xc := hXc.isSelfAdjoint.isStarNormal
  have hdiscr : Xc.charpoly.discr = (X.charpoly.discr : ℂ) := by
    rw [Matrix.charpoly_map, X.charpoly_monic.discr_map Complex.ofRealHom]
    rfl
  have hily :
      ∑ s : Set.powersetCard (Fin n × Fin n) n, ‖ilyushechkinMinor Xc s‖ ^ 2 =
        ∑ s : Set.powersetCard (Fin n × Fin n) n, (ilyushechkinMinor X s) ^ 2 := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hm : ilyushechkinMinor Xc s = ((ilyushechkinMinor X s : ℝ) : ℂ) := by
      simpa [Xc] using ilyushechkinMinor_map Complex.ofRealHom X s
    rw [hm, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hmain := norm_discr_charpoly_eq_sum_norm_sq_ilyushechkinMinor Xc
  rw [hdiscr, Complex.norm_real, Real.norm_of_nonneg (discr_charpoly_nonneg_of_isSymm hX), hily]
    at hmain
  exact hmain

end RealSymmetricSpecialization

/-! ### Non-Vacuity Witness -/

section Witnesses

/-- Non-vacuity witness for Ilyushechkin's theorem on a non-diagonal normal `2 × 2` complex
matrix: the skew-symmetric matrix `[[0, 1], [-1, 0]]` is normal, has characteristic polynomial
discriminant `-4` of modulus `4`, and the sum of squared moduli of its `2 × 2` minors equals `4`. -/
theorem exists_normal_fin_two_discr_eq_four :
    let _inst : LinearOrder (Fin 2 × Fin 2) := finProdLexLinearOrder 2
    ∃ Z : Matrix (Fin 2) (Fin 2) ℂ, IsStarNormal Z ∧ ‖Z.charpoly.discr‖ = 4 ∧
      ∑ s : Set.powersetCard (Fin 2 × Fin 2) 2, ‖ilyushechkinMinor Z s‖ ^ 2 = 4 := by
  let _inst : LinearOrder (Fin 2 × Fin 2) := finProdLexLinearOrder 2
  let Z : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j ↦ if i = j then 0 else if i < j then 1 else -1
  have hnorm : IsStarNormal Z := by
    refine ⟨?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_two]
  have hdiscr : ‖Z.charpoly.discr‖ = 4 := by
    have hd : Z.discr = -4 := by
      rw [Matrix.discr_fin_two]
      simp [Z, Matrix.trace, Matrix.det_fin_two]
    change ‖Z.discr‖ = 4
    rw [hd]
    norm_num
  refine ⟨Z, hnorm, hdiscr, ?_⟩
  rw [← norm_discr_charpoly_eq_sum_norm_sq_ilyushechkinMinor Z, hdiscr]

end Witnesses

end Papers.arxiv_2107_08081
