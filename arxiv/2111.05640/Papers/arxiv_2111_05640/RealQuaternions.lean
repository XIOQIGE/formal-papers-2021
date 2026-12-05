module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lidia Obojska, "A Quaternionic Map Causing
   Bipartite Entanglement", arXiv:2111.05640 (v1), https://arxiv.org/abs/2111.05640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.Biquaternion
public import PaperLib.Algebra.Quaternion.PureLie
public import PaperLib.Algebra.Quaternion.SpatialRotation
public import PaperLib.Algebra.Quaternion.RotationCover

/-!
# Real Quaternions: Vector-Space Structure, Hamilton Relations, and Scalar–Vector Calculus

This module formalizes the opening part of Section 2.1 ("Real Quaternions", lines 65–117) of
Lidia Obojska, *"A Quaternionic Map Causing Bipartite Entanglement"* (`arXiv:2111.05640v1`), on
Hamilton's real division quaternion algebra `ℍ[ℝ]` (`Quaternion ℝ`):

1. **Vector-space isomorphism to `ℝ⁴`, non-commutativity, and division algebra property**:
   real linear equivalence `ℍ[ℝ] ≃ₗ[ℝ] (Fin 4 → ℝ)` via `Quaternion.finFourLinearEquiv`,
   `Module.finrank ℝ ℍ[ℝ] = 4`, coordinate-sum reduced norm formula, non-commutativity witnessed
   by `basisI ℝ * basisJ ℝ ≠ basisJ ℝ * basisI ℝ`, and two-sided inverses / unitness for every
   nonzero real quaternion.
2. **Standard basis decomposition and Hamilton anti-commutation relations (Eq. (1))**:
   coordinate expansion
   `q = (q.re : ℍ[ℝ]) + q.imI • basisI ℝ + q.imJ • basisJ ℝ + q.imK • basisK ℝ`,
   pairwise anti-commutation of `basisI ℝ`, `basisJ ℝ`, `basisK ℝ`, and the fundamental identities
   `(basisI ℝ) ^ 2 = (basisJ ℝ) ^ 2 = (basisK ℝ) ^ 2 = basisI ℝ * basisJ ℝ * basisK ℝ = -1`.
3. **Scalar–vector decomposition, product law, and Footnote 1 anticommutator (Eqs. (2)–(3))**:
   decomposition `q = (q.re : ℍ[ℝ]) + q.im = (q.re : ℍ[ℝ]) + ofVec q.vecPart`, scalar–vector
   addition and Hamilton multiplication in terms of the Euclidean inner product `⟪p.im, q.im⟫` and
   cross product `QuaternionAlgebra.crossProd (-1) (-1) p.im q.im` (and via `mkVec` and
   `vecPart` on `EuclideanSpace ℝ (Fin 3)`), together with the exact negative-half anticommutator
   formula `((⟪p.im, q.im⟫ : ℝ) : ℍ[ℝ]) = -(2⁻¹ : ℝ) • (p.im * q.im + q.im * p.im)` and a
   counterexample at `basisI ℝ` refuting the un-negated expression printed in Footnote 1.
4. **Conjugation, reduced norm, and quaternion inverse (Eqs. (4)–(9))**:
   conjugation `star q = (q.re : ℍ[ℝ]) - q.im`, reduced norm decomposition
   `q.normSq = q.re ^ 2 + ⟪q.im, q.im⟫ = (q * star q).re` with
   `(q.normSq : ℍ[ℝ]) = q * star q = star q * q`, multiplicativity
   `(p * q).normSq = p.normSq * q.normSq`, scalar-part trace symmetry `(p * q).re = (q * p).re`,
   explicit inversion `q⁻¹ = (q.normSq)⁻¹ • star q`, reverse-order product inversion
   `(p * q)⁻¹ = q⁻¹ * p⁻¹`, and Euclidean norm bridge `√(q.normSq) = ‖q‖`.

## Main declarations

* `finFourLinearEquiv_symm_real`, `finFourLinearEquiv_eq_basis_comb`, `sum_sq_eq_normSq_real`,
  `real_normSq_eq_finFour`, `finrank_real_quaternion`, `exists_mul_ne_mul_real`,
  `mul_inv_eq_one_real`, `isUnit_of_ne_zero_real`: `ℝ⁴` linear isomorphism, dimension `4`,
  non-commutativity, and division algebra property of `ℍ[ℝ]`.
* `real_eq_coe_re_add_smul_basis`, `basisI_mul_basisJ_eq_neg_basisJ_mul_basisI`,
  `basisJ_mul_basisK_eq_neg_basisK_mul_basisJ`, `basisK_mul_basisI_eq_neg_basisI_mul_basisK`,
  `hamilton_basis_identities`: Eq. (1) basis expansion and Hamilton relations.
* `eq_coe_re_add_im`, `add_eq_coe_re_add_im`,
  `mul_eq_coe_re_sub_inner_im_add_smul_add_crossProd`, `mul_eq_mkVec_re_vecPart`,
  `coe_inner_im_eq_neg_inv_two_smul_mul_add_mul`,
  `coe_inner_eq_neg_inv_two_smul_mul_add_mul_of_isPure`,
  `coe_inner_im_basisI_ne_inv_two_smul_mul_add_mul`: Eqs. (2)–(3) and Footnote 1 calculus.
* `star_eq_coe_re_sub_im`, `normSq_eq_chain`, `normSq_mul_real`, `re_mul_comm_real`,
  `inv_eq_inv_normSq_smul_star`, `mul_inv_rev_real`, `sqrt_normSq_eq_norm`: Eqs. (4)–(9)
  conjugation, reduced norm, inverse identities, and Euclidean norm bridge.

## Source correspondence

* `OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex`
  (Section 2.1 "Real Quaternions", lines 65–117, `arXiv:2111.05640v1`):
  - `ℝ⁴` isomorphism, non-commutativity, and division algebra (line 66):
    `finFourLinearEquiv_symm_real`, `finFourLinearEquiv_eq_basis_comb`, `sum_sq_eq_normSq_real`,
    `real_normSq_eq_finFour`, `finrank_real_quaternion`,
    `basisI_mul_basisJ_ne_basisJ_mul_basisI`, `exists_mul_ne_mul_real`,
    `mul_inv_eq_one_real`, `isUnit_of_ne_zero_real`, `isUnit_iff_ne_zero_real`.
  - Eq. (1) and Hamilton relations (lines 68–74):
    `real_eq_coe_re_add_smul_basis`, `basisI_mul_basisJ_eq_neg_basisJ_mul_basisI`,
    `basisJ_mul_basisK_eq_neg_basisK_mul_basisJ`, `basisK_mul_basisI_eq_neg_basisI_mul_basisK`,
    `hamilton_basis_identities`.
  - Eqs. (2)–(3) and Footnote 1 (lines 76–86):
    `ofVec_vecPart`, `vecPart_im`, `eq_coe_re_add_im`, `eq_coe_re_add_ofVec_vecPart`,
    `im_eq_smul_basis`, `inner_vecPart_eq_inner_im`, `normSq_im_eq_inner_im_self`,
    `ofVec_cross_vecPart_eq_crossProd_im`, `add_eq_coe_re_add_im`,
    `add_eq_coe_re_add_ofVec_vecPart`, `mul_eq_coe_re_sub_inner_im_add_smul_add_crossProd`,
    `mul_eq_mkVec_re_vecPart`, `coe_inner_im_eq_neg_inv_two_smul_mul_add_mul`,
    `inner_im_eq_neg_inv_two_mul_re_mul_add_mul`,
    `coe_inner_eq_neg_inv_two_smul_mul_add_mul_of_isPure`, `inner_im_comm`,
    `inner_basisI_self`, `inv_two_smul_basisI_mul_add_mul_self`,
    `coe_inner_im_basisI_ne_inv_two_smul_mul_add_mul`,
    `coe_inner_basisI_ne_inv_two_smul_mul_add_mul`.
  - Eqs. (4)–(9) (lines 88–116):
    `star_eq_coe_re_sub_im`, `star_eq_coe_re_sub_ofVec_vecPart`,
    `normSq_eq_re_sq_add_inner_im`, `coe_normSq_eq_mul_star`, `coe_normSq_eq_star_mul`,
    `normSq_eq_re_mul_star`, `normSq_eq_chain`, `normSq_mul_real`, `re_mul_comm_real`,
    `inv_eq_inv_normSq_smul_star`, `mul_inv_rev_real`, `sqrt_normSq_eq_norm`.

## Formalization Notes

* **Section 2.1, Footnote 1 (line 85, `arXiv:2111.05640v1`)**: The footnote states
  $\langle V(p) \mid V(q) \rangle = \frac{1}{2}[V(p)V(q) + V(q)V(p)] =
  \langle V(q) \mid V(p) \rangle$.
  Because the imaginary units satisfy $\mathbf{i}^2 = \mathbf{j}^2 = \mathbf{k}^2 = -1$ while the
  Euclidean inner product on vector parts used in Eq. (3)
  ($pq = S(p)S(q) - \langle V(p) \mid V(q) \rangle + \dots$) and Eq. (5)
  ($N_q = S(q)^2 + \langle V(q) \mid V(q) \rangle$) is positive-definite, the quaternion
  anticommutator of two pure quaternions equals $-2 \langle V(p) \mid V(q) \rangle$ rather than
  $+2 \langle V(p) \mid V(q) \rangle$. In particular, for $p = q = \mathbf{i}$,
  $\langle V(\mathbf{i}) \mid V(\mathbf{i}) \rangle = 1$ whereas
  $\frac{1}{2}(\mathbf{i}^2 + \mathbf{i}^2) = -1$
  (`Papers.arxiv_2111_05640.coe_inner_im_basisI_ne_inv_two_smul_mul_add_mul`). The repaired
  identity includes a minus sign:
  $\langle V(p) \mid V(q) \rangle = -\frac{1}{2}[V(p)V(q) + V(q)V(p)]$
  (`Papers.arxiv_2111_05640.coe_inner_im_eq_neg_inv_two_smul_mul_add_mul`).
-/

public section

namespace Papers.arxiv_2111_05640

open Quaternion
open scoped Matrix Quaternion RealInnerProductSpace

/-! ### 1. Linear isomorphism to `ℝ⁴`, non-commutativity, and division algebra property -/

section VectorSpaceNonCommDivision

/-- Under the canonical `ℝ`-linear equivalence `Quaternion.finFourLinearEquiv.symm` between
`ℍ[ℝ]` and `Fin 4 → ℝ`, a real quaternion `q` maps to its four coordinate tuple
`![q.re, q.imI, q.imJ, q.imK]`. -/
theorem finFourLinearEquiv_symm_real (q : ℍ[ℝ]) :
    finFourLinearEquiv.symm q = ![q.re, q.imI, q.imJ, q.imK] :=
  finFourLinearEquiv_symm_apply q

/-- Applying `Quaternion.finFourLinearEquiv` to `v : Fin 4 → ℝ` yields the standard basis linear
combination `(v 0 : ℍ[ℝ]) + v 1 • basisI ℝ + v 2 • basisJ ℝ + v 3 • basisK ℝ`. -/
theorem finFourLinearEquiv_eq_basis_comb (v : Fin 4 → ℝ) :
    finFourLinearEquiv v =
      (v 0 : ℍ[ℝ]) + v 1 • basisI ℝ + v 2 • basisJ ℝ + v 3 • basisK ℝ := by
  rw [finFourLinearEquiv_apply]
  ext <;> simp

/-- The Euclidean sum of squares of a 4-tuple `v : Fin 4 → ℝ` equals the reduced norm
`(finFourLinearEquiv v).normSq`. -/
theorem sum_sq_eq_normSq_real (v : Fin 4 → ℝ) :
    (∑ i : Fin 4, v i ^ 2) = (finFourLinearEquiv v).normSq :=
  sum_sq_eq_normSq v

/-- The reduced norm `q.normSq` of any `q : ℍ[ℝ]` equals the sum of squares of its coordinates
under `Quaternion.finFourLinearEquiv.symm q`. -/
theorem real_normSq_eq_finFour (q : ℍ[ℝ]) :
    q.normSq = ∑ i : Fin 4, (finFourLinearEquiv.symm q i) ^ 2 := by
  rw [sum_sq_eq_normSq_real, finFourLinearEquiv.apply_symm_apply]

/-- As a real vector space, the quaternion algebra `ℍ[ℝ]` has dimension `4`. -/
theorem finrank_real_quaternion : Module.finrank ℝ ℍ[ℝ] = 4 := by
  rw [← finFourLinearEquiv.finrank_eq, Module.finrank_fin_fun]

/-- The basis elements `basisI ℝ` and `basisJ ℝ` do not commute in `ℍ[ℝ]`. -/
theorem basisI_mul_basisJ_ne_basisJ_mul_basisI :
    basisI ℝ * basisJ ℝ ≠ basisJ ℝ * basisI ℝ := by
  intro h
  have hk : (1 : ℝ) = -1 := by
    simpa [basisI_mul_basisJ, basisJ_mul_basisI] using congrArg QuaternionAlgebra.imK h
  norm_num at hk

/-- Multiplication in `ℍ[ℝ]` is non-commutative. -/
theorem exists_mul_ne_mul_real : ∃ p q : ℍ[ℝ], p * q ≠ q * p :=
  ⟨basisI ℝ, basisJ ℝ, basisI_mul_basisJ_ne_basisJ_mul_basisI⟩

/-- Every nonzero real quaternion `q : ℍ[ℝ]` has a two-sided multiplicative inverse `q⁻¹`. -/
theorem mul_inv_eq_one_real {q : ℍ[ℝ]} (hq : q ≠ 0) : q * q⁻¹ = 1 ∧ q⁻¹ * q = 1 :=
  ⟨mul_inv_cancel₀ hq, inv_mul_cancel₀ hq⟩

/-- Every nonzero real quaternion `q : ℍ[ℝ]` is a multiplicative unit in `ℍ[ℝ]`. -/
theorem isUnit_of_ne_zero_real {q : ℍ[ℝ]} (hq : q ≠ 0) : IsUnit q :=
  IsUnit.mk0 q hq

/-- A real quaternion `q : ℍ[ℝ]` is a unit if and only if it is nonzero. -/
theorem isUnit_iff_ne_zero_real {q : ℍ[ℝ]} : IsUnit q ↔ q ≠ 0 :=
  isUnit_iff_ne_zero

end VectorSpaceNonCommDivision

/-! ### 2. Basis decomposition and Hamilton anti-commutation relations (Eq. (1)) -/

section BasisAndHamilton

/-- Standard basis decomposition of a real quaternion `q : ℍ[ℝ]`:
`q = (q.re : ℍ[ℝ]) + q.imI • basisI ℝ + q.imJ • basisJ ℝ + q.imK • basisK ℝ`. -/
theorem real_eq_coe_re_add_smul_basis (q : ℍ[ℝ]) :
    q = (q.re : ℍ[ℝ]) + q.imI • basisI ℝ + q.imJ • basisJ ℝ + q.imK • basisK ℝ :=
  eq_coe_re_add_smul_basis q

/-- Anti-commutation relation `basisI ℝ * basisJ ℝ = -(basisJ ℝ * basisI ℝ)` in `ℍ[ℝ]`. -/
theorem basisI_mul_basisJ_eq_neg_basisJ_mul_basisI :
    basisI ℝ * basisJ ℝ = -(basisJ ℝ * basisI ℝ) := by
  rw [basisI_mul_basisJ, basisJ_mul_basisI, neg_neg]

/-- Anti-commutation relation `basisJ ℝ * basisK ℝ = -(basisK ℝ * basisJ ℝ)` in `ℍ[ℝ]`. -/
theorem basisJ_mul_basisK_eq_neg_basisK_mul_basisJ :
    basisJ ℝ * basisK ℝ = -(basisK ℝ * basisJ ℝ) := by
  rw [basisJ_mul_basisK, basisK_mul_basisJ, neg_neg]

/-- Anti-commutation relation `basisK ℝ * basisI ℝ = -(basisI ℝ * basisK ℝ)` in `ℍ[ℝ]`. -/
theorem basisK_mul_basisI_eq_neg_basisI_mul_basisK :
    basisK ℝ * basisI ℝ = -(basisI ℝ * basisK ℝ) := by
  rw [basisK_mul_basisI, basisI_mul_basisK, neg_neg]

/-- Hamilton's defining identities `(basisI ℝ) ^ 2 = -1`, `(basisJ ℝ) ^ 2 = -1`,
`(basisK ℝ) ^ 2 = -1`, and `basisI ℝ * basisJ ℝ * basisK ℝ = -1` in `ℍ[ℝ]`. -/
theorem hamilton_basis_identities :
    (basisI ℝ) ^ 2 = -1 ∧
      (basisJ ℝ) ^ 2 = -1 ∧
      (basisK ℝ) ^ 2 = -1 ∧
      basisI ℝ * basisJ ℝ * basisK ℝ = -1 :=
  ⟨basisI_sq, basisJ_sq, basisK_sq, basisI_mul_basisJ_mul_basisK⟩

end BasisAndHamilton

/-! ### 3. Scalar–vector decomposition, Eqs. (2)–(3), and Footnote 1 -/

section ScalarVectorAndFootnote

/-- Embedding the three-dimensional Euclidean vector part `q.vecPart` via `Quaternion.ofVec`
recovers the pure imaginary part `q.im`. -/
theorem ofVec_vecPart (q : ℍ[ℝ]) : ofVec q.vecPart = q.im := by
  ext <;> simp [ofVec_def, mkVec_def, vecPart_def]

/-- The vector part of `q.im` coincides with `q.vecPart`. -/
theorem vecPart_im (q : ℍ[ℝ]) : q.im.vecPart = q.vecPart := by
  rw [← ofVec_vecPart, vecPart_ofVec]

/-- Scalar–vector decomposition `q = (q.re : ℍ[ℝ]) + q.im`. -/
theorem eq_coe_re_add_im (q : ℍ[ℝ]) : q = (q.re : ℍ[ℝ]) + q.im :=
  (re_add_im (a := q)).symm

/-- Scalar–vector decomposition `q = (q.re : ℍ[ℝ]) + ofVec q.vecPart` on `ℍ[ℝ]`. -/
theorem eq_coe_re_add_ofVec_vecPart (q : ℍ[ℝ]) : q = (q.re : ℍ[ℝ]) + ofVec q.vecPart := by
  rw [ofVec_vecPart]
  exact eq_coe_re_add_im q

/-- Standard basis expansion of the vector part `q.im` in `ℍ[ℝ]`. -/
theorem im_eq_smul_basis (q : ℍ[ℝ]) :
    q.im = q.imI • basisI ℝ + q.imJ • basisJ ℝ + q.imK • basisK ℝ := by
  ext <;> simp

/-- The Euclidean inner product of `p.vecPart` and `q.vecPart` in `EuclideanSpace ℝ (Fin 3)` equals
the quaternionic Euclidean inner product `⟪p.im, q.im⟫` of their pure parts in `ℍ[ℝ]`. -/
theorem inner_vecPart_eq_inner_im (p q : ℍ[ℝ]) :
    ⟪p.vecPart, q.vecPart⟫ = ⟪p.im, q.im⟫ := by
  have h := re_mkVec_mul_mkVec 0 0 p.vecPart q.vecPart
  rw [← ofVec_def, ← ofVec_def, ofVec_vecPart, ofVec_vecPart] at h
  simp only [re_mul, re_im, imI_im, imJ_im, imK_im, zero_mul, sub_eq_neg_add] at h
  rw [inner_eq_re_mul_add]
  simp only [re_im, imI_im, imJ_im, imK_im, zero_mul, zero_add]
  linarith

/-- For any real quaternion `q : ℍ[ℝ]`, the reduced norm `q.im.normSq` of its pure part equals
`⟪q.im, q.im⟫`. -/
theorem normSq_im_eq_inner_im_self (q : ℍ[ℝ]) : q.im.normSq = ⟪q.im, q.im⟫ :=
  (inner_self q.im).symm

/-- Embedding the three-dimensional Euclidean cross product of `p.vecPart` and `q.vecPart` via
`Quaternion.ofVec` equals `QuaternionAlgebra.crossProd (-1) (-1) p.im q.im`. -/
theorem ofVec_cross_vecPart_eq_crossProd_im (p q : ℍ[ℝ]) :
    ofVec (WithLp.toLp 2 (WithLp.ofLp p.vecPart ⨯₃ WithLp.ofLp q.vecPart)) =
      QuaternionAlgebra.crossProd (-1) (-1) p.im q.im := by
  have h := vecPart_mkVec_mul_mkVec 0 0 p.vecPart q.vecPart
  rw [← ofVec_def, ← ofVec_def, ofVec_vecPart, ofVec_vecPart, zero_smul, zero_smul, zero_add,
    zero_add] at h
  rw [← h, ofVec_vecPart]
  ext <;> simp
  ring

/-- Scalar–vector addition law on `ℍ[ℝ]`:
`p + q = ((p.re + q.re : ℝ) : ℍ[ℝ]) + (p.im + q.im)`. -/
theorem add_eq_coe_re_add_im (p q : ℍ[ℝ]) :
    p + q = ((p.re + q.re : ℝ) : ℍ[ℝ]) + (p.im + q.im) := by
  ext <;> simp

/-- Scalar–vector addition law on `ℍ[ℝ]` in terms of `Quaternion.vecPart`:
`p + q = ((p.re + q.re : ℝ) : ℍ[ℝ]) + ofVec (p.vecPart + q.vecPart)`. -/
theorem add_eq_coe_re_add_ofVec_vecPart (p q : ℍ[ℝ]) :
    p + q = ((p.re + q.re : ℝ) : ℍ[ℝ]) + ofVec (p.vecPart + q.vecPart) := by
  rw [ofVec_add, ofVec_vecPart, ofVec_vecPart, add_eq_coe_re_add_im]

/-- Scalar–vector multiplication law on `ℍ[ℝ]` in terms of `re`, `im`, `⟪·, ·⟫`, and
`QuaternionAlgebra.crossProd`:
`p * q = ((p.re * q.re - ⟪p.im, q.im⟫ : ℝ) : ℍ[ℝ]) + p.re • q.im + q.re • p.im +
  QuaternionAlgebra.crossProd (-1) (-1) p.im q.im`. -/
theorem mul_eq_coe_re_sub_inner_im_add_smul_add_crossProd (p q : ℍ[ℝ]) :
    p * q =
      ((p.re * q.re - ⟪p.im, q.im⟫ : ℝ) : ℍ[ℝ]) + p.re • q.im + q.re • p.im +
        QuaternionAlgebra.crossProd (-1) (-1) p.im q.im := by
  rw [inner_eq_re_mul_add]
  ext
  · simp
    ring
  · simp only [imI_add, imI_mul, imI_coe, imI_smul, imI_im, QuaternionAlgebra.imI_crossProd,
      smul_eq_mul, imJ_im, imK_im]
    ring
  · simp only [imJ_add, imJ_mul, imJ_coe, imJ_smul, imJ_im, QuaternionAlgebra.imJ_crossProd,
      smul_eq_mul, imI_im, imK_im]
    ring
  · simp only [imK_add, imK_mul, imK_coe, imK_smul, imK_im, QuaternionAlgebra.imK_crossProd,
      smul_eq_mul, imI_im, imJ_im]
    ring

/-- Scalar–vector multiplication law on `ℍ[ℝ]` via `Quaternion.mkVec` and `Quaternion.vecPart` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem mul_eq_mkVec_re_vecPart (p q : ℍ[ℝ]) :
    p * q =
      mkVec (p.re * q.re - ⟪p.vecPart, q.vecPart⟫)
        (p.re • q.vecPart + q.re • p.vecPart +
          WithLp.toLp 2 (WithLp.ofLp p.vecPart ⨯₃ WithLp.ofLp q.vecPart)) := by
  conv_lhs => rw [← mkVec_re_vecPart p, ← mkVec_re_vecPart q]
  exact mkVec_mul_mkVec p.re q.re p.vecPart q.vecPart

/-- Negative-half anticommutator formula for the positive-definite Euclidean inner product on pure
parts in `ℍ[ℝ]`: `((⟪p.im, q.im⟫ : ℝ) : ℍ[ℝ]) = -(2⁻¹ : ℝ) • (p.im * q.im + q.im * p.im)`. -/
theorem coe_inner_im_eq_neg_inv_two_smul_mul_add_mul (p q : ℍ[ℝ]) :
    ((⟪p.im, q.im⟫ : ℝ) : ℍ[ℝ]) = -(2⁻¹ : ℝ) • (p.im * q.im + q.im * p.im) := by
  rw [(isPure_im p).mul_add_mul_eq_neg_two_inner (isPure_im q), smul_coe]
  congr 1
  ring

/-- Scalar form of the negative-half anticommutator formula on pure parts:
`⟪p.im, q.im⟫ = -(2⁻¹ : ℝ) * (p.im * q.im + q.im * p.im).re`. -/
theorem inner_im_eq_neg_inv_two_mul_re_mul_add_mul (p q : ℍ[ℝ]) :
    ⟪p.im, q.im⟫ = -(2⁻¹ : ℝ) * (p.im * q.im + q.im * p.im).re := by
  have h := congrArg QuaternionAlgebra.re (coe_inner_im_eq_neg_inv_two_smul_mul_add_mul p q)
  simpa only [re_coe, re_neg, re_smul, smul_eq_mul, neg_mul] using h

/-- For pure real quaternions `p, q : ℍ[ℝ]`, the positive-definite Euclidean inner product satisfies
`((⟪p, q⟫ : ℝ) : ℍ[ℝ]) = -(2⁻¹ : ℝ) • (p * q + q * p)`. -/
theorem coe_inner_eq_neg_inv_two_smul_mul_add_mul_of_isPure {p q : ℍ[ℝ]} (hp : p.IsPure)
    (hq : q.IsPure) :
    ((⟪p, q⟫ : ℝ) : ℍ[ℝ]) = -(2⁻¹ : ℝ) • (p * q + q * p) := by
  rw [hp.eq_im, hq.eq_im]
  exact coe_inner_im_eq_neg_inv_two_smul_mul_add_mul p q

/-- Symmetry of the Euclidean inner product on pure parts: `⟪p.im, q.im⟫ = ⟪q.im, p.im⟫`. -/
theorem inner_im_comm (p q : ℍ[ℝ]) : ⟪p.im, q.im⟫ = ⟪q.im, p.im⟫ :=
  real_inner_comm q.im p.im

/-- The Euclidean inner product of `basisI ℝ` with itself is `1`. -/
theorem inner_basisI_self : ⟪basisI ℝ, basisI ℝ⟫ = 1 := by
  rw [inner_self, normSq_basisI]

/-- Half the anticommutator of `basisI ℝ` with itself equals `-1 : ℍ[ℝ]`. -/
theorem inv_two_smul_basisI_mul_add_mul_self :
    (2⁻¹ : ℝ) • (basisI ℝ * basisI ℝ + basisI ℝ * basisI ℝ) = -1 := by
  rw [basisI_mul_basisI]
  ext <;> simp
  norm_num

/-- Counterexample showing that the Euclidean inner product on vector parts does not equal the
un-negated half anticommutator: at `p = q = basisI ℝ`, the left-hand side is `1` while the
right-hand side is `-1`. -/
theorem coe_inner_im_basisI_ne_inv_two_smul_mul_add_mul :
    ((⟪(basisI ℝ).im, (basisI ℝ).im⟫ : ℝ) : ℍ[ℝ]) ≠
      (2⁻¹ : ℝ) • ((basisI ℝ).im * (basisI ℝ).im + (basisI ℝ).im * (basisI ℝ).im) := by
  rw [← isPure_basisI.eq_im, inner_basisI_self, coe_one, inv_two_smul_basisI_mul_add_mul_self]
  intro h
  have hre : (1 : ℝ) = -1 := by simpa using congrArg QuaternionAlgebra.re h
  norm_num at hre

/-- Direct pure-quaternion form of the sign counterexample at `basisI ℝ`:
`((⟪basisI ℝ, basisI ℝ⟫ : ℝ) : ℍ[ℝ]) ≠ (2⁻¹ : ℝ) • (basisI ℝ * basisI ℝ + basisI ℝ * basisI ℝ)`. -/
theorem coe_inner_basisI_ne_inv_two_smul_mul_add_mul :
    ((⟪basisI ℝ, basisI ℝ⟫ : ℝ) : ℍ[ℝ]) ≠
      (2⁻¹ : ℝ) • (basisI ℝ * basisI ℝ + basisI ℝ * basisI ℝ) := by
  simpa only [← isPure_basisI.eq_im] using coe_inner_im_basisI_ne_inv_two_smul_mul_add_mul

end ScalarVectorAndFootnote

/-! ### 4. Conjugation, reduced norm, and quaternion inverse (Eqs. (4)–(9)) -/

section ConjugationNormInverse

/-- Quaternion conjugation in scalar–vector form: `star q = (q.re : ℍ[ℝ]) - q.im`. -/
theorem star_eq_coe_re_sub_im (q : ℍ[ℝ]) : star q = (q.re : ℍ[ℝ]) - q.im := by
  ext <;> simp

/-- Quaternion conjugation in terms of `Quaternion.vecPart`:
`star q = (q.re : ℍ[ℝ]) - ofVec q.vecPart`. -/
theorem star_eq_coe_re_sub_ofVec_vecPart (q : ℍ[ℝ]) :
    star q = (q.re : ℍ[ℝ]) - ofVec q.vecPart := by
  rw [ofVec_vecPart, star_eq_coe_re_sub_im]

/-- Reduced norm decomposition into scalar square plus vector inner product:
`q.normSq = q.re ^ 2 + ⟪q.im, q.im⟫`. -/
theorem normSq_eq_re_sq_add_inner_im (q : ℍ[ℝ]) :
    q.normSq = q.re ^ 2 + ⟪q.im, q.im⟫ := by
  rw [← normSq_im_eq_inner_im_self, normSq_def', normSq_def']
  simp only [re_im, imI_im, imJ_im, imK_im]
  ring

/-- Coerced reduced norm as `q * star q` in `ℍ[ℝ]`. -/
theorem coe_normSq_eq_mul_star (q : ℍ[ℝ]) : (q.normSq : ℍ[ℝ]) = q * star q :=
  (self_mul_star q).symm

/-- Coerced reduced norm as `star q * q` in `ℍ[ℝ]`. -/
theorem coe_normSq_eq_star_mul (q : ℍ[ℝ]) : (q.normSq : ℍ[ℝ]) = star q * q :=
  (star_mul_self q).symm

/-- Reduced norm as the scalar part `(q * star q).re`. -/
theorem normSq_eq_re_mul_star (q : ℍ[ℝ]) : q.normSq = (q * star q).re :=
  normSq_def (a := q)

/-- Combined four-part reduced norm identity: `q.normSq = q.re ^ 2 + ⟪q.im, q.im⟫`,
`(q.normSq : ℍ[ℝ]) = q * star q`, `(q.normSq : ℍ[ℝ]) = star q * q`, and
`q.normSq = (q * star q).re`. -/
theorem normSq_eq_chain (q : ℍ[ℝ]) :
    q.normSq = q.re ^ 2 + ⟪q.im, q.im⟫ ∧
      (q.normSq : ℍ[ℝ]) = q * star q ∧
      (q.normSq : ℍ[ℝ]) = star q * q ∧
      q.normSq = (q * star q).re :=
  ⟨normSq_eq_re_sq_add_inner_im q, coe_normSq_eq_mul_star q, coe_normSq_eq_star_mul q,
    normSq_eq_re_mul_star q⟩

/-- Multiplicativity of the reduced norm on `ℍ[ℝ]`: `(p * q).normSq = p.normSq * q.normSq`. -/
theorem normSq_mul_real (p q : ℍ[ℝ]) : (p * q).normSq = p.normSq * q.normSq :=
  map_mul normSq p q

/-- Symmetry of the scalar part of a quaternion product on `ℍ[ℝ]`:
`(p * q).re = (q * p).re`. -/
theorem re_mul_comm_real (p q : ℍ[ℝ]) : (p * q).re = (q * p).re :=
  QuaternionAlgebra.re_mul_comm (-1) (-1) p q

/-- Explicit formula for the multiplicative inverse of a real quaternion:
`q⁻¹ = (q.normSq)⁻¹ • star q`. -/
theorem inv_eq_inv_normSq_smul_star (q : ℍ[ℝ]) : q⁻¹ = (q.normSq)⁻¹ • star q :=
  inv_def q

/-- Reverse-order inversion for a product of real quaternions: `(p * q)⁻¹ = q⁻¹ * p⁻¹`. -/
theorem mul_inv_rev_real (p q : ℍ[ℝ]) : (p * q)⁻¹ = q⁻¹ * p⁻¹ :=
  mul_inv_rev p q

/-- The square root of the reduced norm `q.normSq` of `q : ℍ[ℝ]` coincides with its Euclidean norm
`‖q‖`. -/
theorem sqrt_normSq_eq_norm (q : ℍ[ℝ]) : √(q.normSq) = ‖q‖ := by
  rw [normSq_eq_norm_mul_self, Real.sqrt_mul_self (norm_nonneg q)]

end ConjugationNormInverse

end Papers.arxiv_2111_05640

end
