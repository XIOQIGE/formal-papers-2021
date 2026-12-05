module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario DeFranco, "On the Jacobian Conjecture
   and ideal membership for degree $d$-linear maps", arXiv:2111.03771,
   https://arxiv.org/abs/2111.03771. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03771.CombinatorialCayleyHamilton
public import Papers.arxiv_2111_03771.DegreeLinearDefs

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum

/-!
# Principal Minor Formula for Axis Jacobian Coefficients and Fern Ideal Membership

This module formalizes Section 3 of Mario DeFranco, *"On the Jacobian Conjecture and ideal
membership for degree $d$-linear maps"* (`arXiv:2111.03771`), establishing the principal-minor
expansion of the axis Jacobian coefficients $J_{\alpha(k, l)}$ and proving that every fern
root-leaf weight sum $z(\mathrm{fern}_{d, n}, \mu(i, j, l))$ belongs to the Jacobian ideal
$J_{d, n}$ via the combinatorial Cayley–Hamilton identity:

1. **Principal minors of row-scaled matrices**: `principalMinor_rowScaledMatrix` factors each
   principal minor of `rowScaledMatrix A d l` as the principal minor of `A` times
   $\prod_{u \in S} A_{u, l}^{d - 1}$.
2. **Axis Jacobian coefficients for $d \ge 2$**: univariate axis evaluation reduces
   `degLinearJacobian A d` along coordinate $x_l$ to the reversed characteristic polynomial of
   `rowScaledMatrix A d l` composed with $d X^{d - 1}$, yielding
   `coeff_degLinearJacobian_alphaMultidegree`, `jacobianCoeff_alphaMultidegree`, and the strictly
   increasing tuple formulation `jacobianCoeff_alphaMultidegree_strictMono`.
3. **Homogeneous components at $d = 1$ and $d = 1$ boundary witness**:
   `homogeneousComponent_det_one_sub_genericMatrix` identifies the degree-$k$ homogeneous
   component of $\det(I - A)$ with `charpolyRevCoeff (genericMatrix n) k`, yielding
   `charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one` for $1 \le m$, while
   `jacobianCoeff_alphaMultidegree_one_ne` witnesses that the $d \ge 2$ formula for
   $J_{\alpha(k, l)}$ does not extend to $d = 1$.
4. **Fern root-leaf weight ideal membership**: `pow_apply_eq_neg_sum_charpolyRevCoeff` combines
   the diagonal and off-diagonal combinatorial Cayley–Hamilton identities into a unified entrywise
   matrix-power recurrence, proving the explicit expansion
   `rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff` for $d \ge 2$, ideal membership
   `rootLeafSum_fernMu_mem_jacobianIdeal` for all $1 \le d$ and $1 \le n$, and the boundary witness
   `rootLeafSum_fernMu_ne_neg_sum_genericMatrix_pow` distinguishing powers of the row-scaled matrix
   $B$ from powers of the unscaled generic matrix $A$.

## Main declarations

- `principalMinor_rowScaledMatrix`: principal minor factorization for `rowScaledMatrix A d l`.
- `coeff_degLinearJacobian_alphaMultidegree`, `jacobianCoeff_alphaMultidegree`,
  `jacobianCoeff_alphaMultidegree_strictMono`: principal-minor formulas for $J_{\alpha(k, l)}$
  when $2 \le d$ (over arbitrary commutative rings, over finite subsets, and over strictly
  increasing tuples).
- `homogeneousComponent_det_one_sub_genericMatrix`,
  `charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one`,
  `jacobianCoeff_alphaMultidegree_one_ne`: $d = 1$ homogeneous-component identity, ideal
  membership of positive-order reversed characteristic coefficients, and $d = 1$ counterexample.
- `pow_apply_eq_neg_sum_charpolyRevCoeff`, `rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff`,
  `rootLeafSum_fernMu_mem_jacobianIdeal`, `rootLeafSum_fernMu_ne_neg_sum_genericMatrix_pow`:
  entrywise Cayley–Hamilton power identity, fern weight expansion in axis Jacobian coefficients,
  ideal membership in $J_{d, n}$ for all $1 \le d$ and $1 \le n$, and counterexample to unscaled
  matrix powers in the display formula.

## Source correspondence

- `main.tex` (`arXiv:2111.03771`, Section 3
  ``):
  - Lemma 3 (``, `main.tex:217-234`) -> `principalMinor_rowScaledMatrix`,
    `coeff_degLinearJacobian_alphaMultidegree`, `jacobianCoeff_alphaMultidegree`,
    `jacobianCoeff_alphaMultidegree_strictMono`.
  - Definition 7 ($d = 1$ homogeneous components, `main.tex:214`) ->
    `homogeneousComponent_det_one_sub_genericMatrix`,
    `charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one`.
  - Theorem 1 (``, `main.tex:269-307`) ->
    `pow_apply_eq_neg_sum_charpolyRevCoeff`, `rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff`,
    `rootLeafSum_fernMu_mem_jacobianIdeal`.

## Formalization Notes

1. In Lemma 3 (``, `main.tex:217-223`), the degree assumption $d \ge 2$ is
   needed so that $\alpha(k, l)$ has positive coordinate $k(d - 1)$ when $k \ge 1$; at $d = 1$,
   $\alpha(k, l) = 0$ and $J_0 = \det(I - A)$ has constant term $1$, formalized as the
   counterexample `jacobianCoeff_alphaMultidegree_one_ne`. Moreover, the formula holds for all
   $k \ge 0$ (including $k = n$, which is used at $k = 0$ in the proof of Theorem 1 on
   `main.tex:292`).
2. In the statement of Theorem 1 (``, `main.tex:275`), the factor $(A^k)_{i,j}$
   is a typographical slip for $(B^k)_{i,j}$, where $B_{u,v} = a_{u,v} a_{u,l}^{d-1}$ is the
   row-scaled matrix derived in the proof (`main.tex:302`); this discrepancy is witnessed at
   $d = n = 2$ by `rootLeafSum_fernMu_ne_neg_sum_genericMatrix_pow`, and the Theorem 1 expansion is
   proved with `rowScaledMatrix (genericMatrix n) d l` in
   `rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff` (while ideal membership
   `rootLeafSum_fernMu_mem_jacobianIdeal` holds for all $1 \le d$ and $1 \le n$).
-/

public section

namespace Papers.arxiv_2111_03771

/-! ### 1. Principal Minors of Row-Scaled Matrices -/

section RowScaledPrincipalMinor

/-- For any square matrix `A`, scaling each row `u` by `A u l ^ (d - 1)` multiplies the
`S`-principal minor by `∏ u ∈ S, A u l ^ (d - 1)`. -/
theorem principalMinor_rowScaledMatrix {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (l : Fin n) (S : Finset (Fin n)) :
    (rowScaledMatrix A d l).principalMinor S =
      A.principalMinor S * ∏ u ∈ S, A u l ^ (d - 1) := by
  rw [Matrix.principalMinor_def, Matrix.principalMinor_def, Matrix.det_apply, Matrix.det_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_mul_assoc]
  congr 1
  have hprod :
      (∏ u : S, (rowScaledMatrix A d l).submatrix Subtype.val Subtype.val (σ u) u) =
        (∏ u : S, A.submatrix Subtype.val Subtype.val (σ u) u) *
          ∏ u : S, A (σ u).1 l ^ (d - 1) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    simp [Matrix.submatrix_apply, rowScaledMatrix_apply]
  rw [hprod]
  congr 1
  rw [Equiv.prod_comp σ (fun u : S ↦ A u.1 l ^ (d - 1))]
  exact Finset.prod_coe_sort S (fun u ↦ A u l ^ (d - 1))

end RowScaledPrincipalMinor

/-! ### 2. Axis Jacobian Coefficients for $d \ge 2$ -/

section AxisJacobianCoefficients

private theorem coeff_aeval_single_X {K : Type*} [CommRing K] {n : ℕ}
    (p : MvPolynomial (Fin n) K) (l : Fin n) (m : ℕ) :
    ((MvPolynomial.aeval (Pi.single l (Polynomial.X : Polynomial K))) p).coeff m =
      p.coeff (Finsupp.single l m) := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.coeff_add, hp, hq]
    exact (DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) _).symm
  | monomial β c =>
    rw [MvPolynomial.aeval_monomial, Polynomial.algebraMap_eq]
    by_cases h : ∀ i : Fin n, i ≠ l → β i = 0
    · have hβ : β = Finsupp.single l (β l) := by
        ext i
        by_cases hil : i = l
        · subst hil; simp
        · simp [hil, h i hil]
      rw [hβ, Finsupp.prod_single_index (by simp), Pi.single_eq_same, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, MvPolynomial.coeff_monomial]
      by_cases hm : m = β l
      · subst hm; simp
      · have hne : Finsupp.single l (β l) ≠ Finsupp.single l m := by
          intro heq
          apply hm
          have := DFunLike.congr_fun heq l
          simpa using this.symm
        simp [hm, hne]
    · push Not at h
      obtain ⟨i, hil, hβi⟩ := h
      have hne : β ≠ Finsupp.single l m := by
        intro heq
        apply hβi
        have h0 := DFunLike.congr_fun heq i
        simp only [Finsupp.single_apply, Ne.symm hil, ↓reduceIte] at h0
        exact h0
      have hprod :
          (β.prod fun j k ↦
            ((Pi.single l (Polynomial.X : Polynomial K) : Fin n → Polynomial K) j) ^ k) = 0 := by
        rw [Finsupp.prod]
        refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hβi) ?_
        rw [Pi.single_eq_of_ne hil, zero_pow hβi]
      rw [hprod, mul_zero, Polynomial.coeff_zero, MvPolynomial.coeff_monomial]
      simp [hne]

private theorem det_one_sub_smul_eq_charpolyRev_comp {K : Type*} [CommRing K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (q : Polynomial K) :
    ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) - q • B.map Polynomial.C).det =
      B.charpolyRev.comp q := by
  let φ : Polynomial K →+* Polynomial K := Polynomial.eval₂RingHom Polynomial.C q
  have hdet := RingHom.map_det φ
    ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) • B.map Polynomial.C)
  rw [det_one_sub_X_smul_eq_charpolyRev] at hdet
  have hmat :
      φ.mapMatrix ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
        (Polynomial.X : Polynomial K) • B.map Polynomial.C) =
        (1 : Matrix (Fin n) (Fin n) (Polynomial K)) - q • B.map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> · simp [φ, hij]; ring
  rw [← hmat, ← hdet]
  rfl

private theorem aeval_single_X_degLinearJacobian {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (d : ℕ) (l : Fin n) :
    MvPolynomial.aeval (Pi.single l (Polynomial.X : Polynomial K)) (degLinearJacobian A d) =
      (rowScaledMatrix A d l).charpolyRev.comp (Polynomial.C (d : K) * Polynomial.X ^ (d - 1)) := by
  let ψ : MvPolynomial (Fin n) K →+* Polynomial K :=
    (MvPolynomial.aeval (Pi.single l (Polynomial.X : Polynomial K))).toRingHom
  change ψ (degLinearJacobian A d) = _
  rw [degLinearJacobian_def, RingHom.map_det]
  have hmat :
      ψ.mapMatrix (MvPolynomial.jacobianMatrix (degLinearPolyMap A d)) =
        (1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
          (Polynomial.C (d : K) * Polynomial.X ^ (d - 1)) •
            (rowScaledMatrix A d l).map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, jacobianMatrix_degLinearPolyMap_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, rowScaledMatrix_apply, smul_eq_mul]
    have hsum :
        ψ (∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r) =
          Polynomial.C (A i l) * Polynomial.X := by
      simp only [ψ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sum, map_mul,
        MvPolynomial.aeval_C, Polynomial.algebraMap_eq, MvPolynomial.aeval_X]
      rw [Finset.sum_eq_single l]
      · simp
      · intro r _ hrl
        simp [Pi.single_eq_of_ne hrl]
      · intro hl
        exact absurd (Finset.mem_univ l) hl
    have hEntry :
        ψ ((if i = j then 1 else 0) -
          MvPolynomial.C ((d : K) * A i j) *
            (∑ r : Fin n, MvPolynomial.C (A i r) * MvPolynomial.X r) ^ (d - 1)) =
          ψ (if i = j then 1 else 0) -
            ψ (MvPolynomial.C ((d : K) * A i j)) *
              (Polynomial.C (A i l) * Polynomial.X) ^ (d - 1) := by
      rw [map_sub, map_mul, map_pow, hsum]
    rw [hEntry]
    have hC : ψ (MvPolynomial.C ((d : K) * A i j)) = Polynomial.C ((d : K) * A i j) := by
      simp [ψ, Polynomial.algebraMap_eq]
    rw [hC, mul_pow, ← Polynomial.C_pow]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, map_one, Matrix.one_apply_eq, map_mul, map_natCast]
      ring
    · simp only [hij, ↓reduceIte, map_zero, Matrix.one_apply_ne hij, map_mul, map_natCast]
      ring
  rw [hmat, det_one_sub_smul_eq_charpolyRev_comp]

private theorem coeff_comp_C_mul_X_pow {K : Type*} [CommRing K]
    (p : Polynomial K) (c : K) {r : ℕ} (hr : 0 < r) (k : ℕ) :
    (p.comp (Polynomial.C c * Polynomial.X ^ r)).coeff (k * r) = p.coeff k * c ^ k := by
  rw [Polynomial.comp, Polynomial.eval₂_eq_sum, Polynomial.coeff_sum, Polynomial.sum_def]
  have hterm (m : ℕ) :
      (Polynomial.C (p.coeff m) * (Polynomial.C c * Polynomial.X ^ r) ^ m).coeff (k * r) =
        if k = m then p.coeff m * c ^ m else 0 := by
    rw [mul_pow, ← Polynomial.C_pow, ← pow_mul, Nat.mul_comm r m, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    have hinj : k * r = m * r ↔ k = m := Nat.mul_left_inj hr.ne'
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hinj.not.mpr hkm, hkm]
  simp_rw [hterm]
  by_cases hk : k ∈ p.support
  · simp [Finset.sum_ite_eq, hk]
  · simp [Finset.sum_ite_eq, hk, Polynomial.notMem_support_iff.mp hk]

private theorem coeff_degLinearJacobian_eq_charpolyRevCoeff_mul_pow {K : Type*} [CommRing K]
    {d n : ℕ} (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) (k : ℕ) (l : Fin n) :
    (degLinearJacobian A d).coeff (alphaMultidegree d k l) =
      charpolyRevCoeff (rowScaledMatrix A d l) k * (d : K) ^ k := by
  rw [alphaMultidegree_def, ← coeff_aeval_single_X, aeval_single_X_degLinearJacobian,
    coeff_comp_C_mul_X_pow _ _ (by omega : 0 < d - 1) k, charpolyRevCoeff_def]

/-- Over any commutative ring `K` and for `2 ≤ d`, the `alphaMultidegree d k l` coefficient of
`degLinearJacobian A d` equals `(-d)^k` times the sum over `k`-element subsets `S` of `Fin n` of
`A.principalMinor S * ∏ u ∈ S, A u l ^ (d - 1)`. -/
theorem coeff_degLinearJacobian_alphaMultidegree {K : Type*} [CommRing K] {d n k : ℕ}
    (hd : 2 ≤ d) (A : Matrix (Fin n) (Fin n) K) (l : Fin n) :
    (degLinearJacobian A d).coeff (alphaMultidegree d k l) =
      (- (d : K)) ^ k *
        ∑ S ∈ Finset.univ.powersetCard k,
          A.principalMinor S * ∏ u ∈ S, A u l ^ (d - 1) := by
  rw [coeff_degLinearJacobian_eq_charpolyRevCoeff_mul_pow hd A k l,
    charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum, Matrix.principalMinorSum_def]
  have hpow : (-1 : K) ^ k * (∑ s ∈ Finset.univ.powersetCard k,
      (rowScaledMatrix A d l).principalMinor s) * (d : K) ^ k =
      (- (d : K)) ^ k * ∑ s ∈ Finset.univ.powersetCard k,
        (rowScaledMatrix A d l).principalMinor s := by
    rw [mul_right_comm, ← mul_pow, neg_one_mul]
  rw [hpow]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  exact principalMinor_rowScaledMatrix A d l S

/-- For `2 ≤ d`, the generic Jacobian coefficient `jacobianCoeff d n (alphaMultidegree d k l)`
equals `(-d)^k` times the sum over `k`-element subsets `S` of `Fin n` of
`(genericMatrix n).principalMinor S * ∏ u ∈ S, paramVar u l ^ (d - 1)`. -/
theorem jacobianCoeff_alphaMultidegree {d n k : ℕ} (hd : 2 ≤ d) (l : Fin n) :
    jacobianCoeff d n (alphaMultidegree d k l) =
      (- (d : ParamRing n)) ^ k *
        ∑ S ∈ Finset.univ.powersetCard k,
          (genericMatrix n).principalMinor S * ∏ u ∈ S, paramVar u l ^ (d - 1) := by
  rw [jacobianCoeff_def, coeff_degLinearJacobian_alphaMultidegree hd (genericMatrix n) l]
  simp_rw [genericMatrix_apply]

/-- Strictly increasing tuple formulation of the axis Jacobian coefficient formula: for `2 ≤ d`,
`jacobianCoeff d n (alphaMultidegree d k l)` equals `(-d)^k` times the sum over all strictly
increasing tuples `s : Fin k → Fin n` of the principal minor of `genericMatrix n` on the image of
`s` multiplied by `∏ r : Fin k, paramVar (s r) l ^ (d - 1)`. -/
theorem jacobianCoeff_alphaMultidegree_strictMono {d n k : ℕ} (hd : 2 ≤ d)
    (l : Fin n) :
    jacobianCoeff d n (alphaMultidegree d k l) =
      (- (d : ParamRing n)) ^ k *
        ∑ s : { s : Fin k → Fin n // StrictMono s },
          (genericMatrix n).principalMinor (Finset.univ.image s.1) *
            ∏ r : Fin k, paramVar (s.1 r) l ^ (d - 1) := by
  rw [jacobianCoeff_alphaMultidegree hd l]
  congr 1
  symm
  refine Finset.sum_bij (fun s _ ↦ Finset.univ.image s.1)
    (fun s _ ↦ ?_) (fun s₁ _ s₂ _ h ↦ ?_) (fun S hS ↦ ?_) (fun s _ ↦ ?_)
  · rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ s.2.injective).trans (by simp)⟩
  · have hcard₁ : (Finset.univ.image s₁.1).card = k :=
      (Finset.card_image_of_injective _ s₁.2.injective).trans (by simp)
    have hcard₂ : (Finset.univ.image s₂.1).card = k :=
      (Finset.card_image_of_injective _ s₂.2.injective).trans (by simp)
    have he₁ := Finset.orderEmbOfFin_unique hcard₁
      (fun x ↦ Finset.mem_image_of_mem s₁.1 (Finset.mem_univ x)) s₁.2
    have he₂ := Finset.orderEmbOfFin_unique hcard₂
      (fun x ↦ Finset.mem_image_of_mem s₂.1 (Finset.mem_univ x)) s₂.2
    apply Subtype.ext
    ext r
    have hr₁ := congrFun he₁ r
    have hr₂ := congrFun he₂ r
    rw [hr₁, hr₂]
    simp [h]
  · have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    let e := S.orderEmbOfFin hcard
    refine ⟨⟨e, e.strictMono⟩, Finset.mem_univ _, ?_⟩
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S hcard r
    · rw [hcard, Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
  · congr 1
    exact (Finset.prod_image (f := fun u ↦ paramVar u l ^ (d - 1)) (s := Finset.univ)
      (fun a _ b _ hab ↦ s.2.injective hab)).symm

end AxisJacobianCoefficients

/-! ### 3. Homogeneous Components at $d = 1$ and $d = 1$ Counterexample -/

section DegreeOneHomogeneous

private theorem det_one_sub_eq_sum_charpolyRevCoeff {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) :
    (1 - A).det = ∑ m ∈ Finset.range (n + 1), charpolyRevCoeff A m := by
  have hdet := RingHom.map_det (Polynomial.evalRingHom (1 : K))
    ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
      (Polynomial.X : Polynomial K) • A.map Polynomial.C)
  rw [det_one_sub_X_smul_eq_charpolyRev] at hdet
  have hmat :
      (Polynomial.evalRingHom (1 : K)).mapMatrix
        ((1 : Matrix (Fin n) (Fin n) (Polynomial K)) -
          (Polynomial.X : Polynomial K) • A.map Polynomial.C) = 1 - A := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmat] at hdet
  rw [← hdet]
  change Polynomial.eval 1 A.charpolyRev = _
  rw [Polynomial.eval_eq_sum]
  have hsub : A.charpolyRev.support ⊆ Finset.range (n + 1) := by
    intro m hm
    rw [Polynomial.mem_support_iff] at hm
    rw [Finset.mem_range]
    by_contra hle
    apply hm
    rw [Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum,
      Matrix.principalMinorSum_eq_zero_of_card_lt A (by simp; omega), mul_zero]
  rw [Polynomial.sum_def, Finset.sum_subset hsub fun m _ hm ↦ by
    rw [Polynomial.notMem_support_iff.mp hm, zero_mul]]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [one_pow, mul_one, charpolyRevCoeff_def]

private theorem isHomogeneous_principalMinor_genericMatrix {n : ℕ} (S : Finset (Fin n)) :
    ((genericMatrix n).principalMinor S).IsHomogeneous S.card := by
  rw [Matrix.principalMinor_def, Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun σ _ ↦ ?_
  have hprod : (∏ u : S, (genericMatrix n).submatrix Subtype.val Subtype.val (σ u) u).IsHomogeneous
      S.card := by
    have hcard : S.card = ∑ _u : S, 1 := by simp
    rw [hcard]
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun u _ ↦ ?_
    simpa [Matrix.submatrix_apply] using isHomogeneous_paramVar (σ u).1 u.1
  rw [Units.smul_def, ← MvPolynomial.mem_homogeneousSubmodule]
  rw [← MvPolynomial.mem_homogeneousSubmodule] at hprod
  exact zsmul_mem hprod (Equiv.Perm.sign σ : ℤ)

private theorem isHomogeneous_charpolyRevCoeff_genericMatrix (n m : ℕ) :
    (charpolyRevCoeff (genericMatrix n) m).IsHomogeneous m := by
  rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum, Matrix.principalMinorSum_def]
  have hsum : (∑ s ∈ Finset.univ.powersetCard m,
      (genericMatrix n).principalMinor s).IsHomogeneous m := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun S hS ↦ ?_
    have hcard : S.card = m := (Finset.mem_powersetCard.mp hS).2
    simpa [hcard] using isHomogeneous_principalMinor_genericMatrix S
  have hsign : ((-1 : ParamRing n) ^ m).IsHomogeneous 0 := by
    have heq : (-1 : ParamRing n) ^ m = MvPolynomial.C ((-1 : ℚ) ^ m) := by simp
    rw [heq]
    exact MvPolynomial.isHomogeneous_C _ _
  simpa using hsign.mul hsum

/-- The `k`-th homogeneous component of `(1 - genericMatrix n).det` in `ParamRing n` equals the
`k`-th reversed characteristic coefficient `charpolyRevCoeff (genericMatrix n) k`. -/
theorem homogeneousComponent_det_one_sub_genericMatrix (n k : ℕ) :
    MvPolynomial.homogeneousComponent k (1 - genericMatrix n).det =
      charpolyRevCoeff (genericMatrix n) k := by
  rw [det_one_sub_eq_sum_charpolyRevCoeff (genericMatrix n), map_sum]
  have hterm (m : ℕ) :
      MvPolynomial.homogeneousComponent k (charpolyRevCoeff (genericMatrix n) m) =
        if k = m then charpolyRevCoeff (genericMatrix n) m else 0 :=
    MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_charpolyRevCoeff_genericMatrix n m)
  simp_rw [hterm]
  by_cases hk : k < n + 1
  · simp [Finset.sum_ite_eq, hk]
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) k]
    simp only [Finset.mem_range, hk, ↓reduceIte]
    rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum,
      Matrix.principalMinorSum_eq_zero_of_card_lt (genericMatrix n) (by simp; omega), mul_zero]

/-- For every positive index `1 ≤ m`, the `m`-th reversed characteristic polynomial coefficient
`charpolyRevCoeff (genericMatrix n) m` belongs to `jacobianIdeal 1 n`. -/
theorem charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one {n m : ℕ} (hm : 1 ≤ m) :
    charpolyRevCoeff (genericMatrix n) m ∈ jacobianIdeal 1 n := by
  rw [← homogeneousComponent_det_one_sub_genericMatrix n m]
  exact homogeneousComponent_mem_jacobianIdeal_one (by omega)

/-- At `d = 1`, `n = 2`, `k = 1`, `l = 0`, the axis Jacobian coefficient
`jacobianCoeff 1 2 (alphaMultidegree 1 1 0)` does not equal the principal-minor expression from
the `2 ≤ d` formula, since `alphaMultidegree 1 1 0 = 0` gives constant term `1` whereas the
principal-minor sum has constant term `0`. -/
theorem jacobianCoeff_alphaMultidegree_one_ne :
    jacobianCoeff 1 2 (alphaMultidegree 1 1 0) ≠
      (- (1 : ParamRing 2)) ^ 1 *
        ∑ S ∈ Finset.univ.powersetCard 1,
          (genericMatrix 2).principalMinor S * ∏ u ∈ S, paramVar u 0 ^ (1 - 1) := by
  intro h
  have hc := congrArg MvPolynomial.constantCoeff h
  have hlhs : MvPolynomial.constantCoeff (jacobianCoeff 1 2 (alphaMultidegree 1 1 0)) = 1 := by
    rw [alphaMultidegree_def, Nat.sub_self, mul_zero, Finsupp.single_zero, jacobianCoeff_def,
      degLinearJacobian_one]
    simp only [MvPolynomial.coeff_C, ↓reduceIte]
    rw [det_one_sub_eq_sum_charpolyRevCoeff (genericMatrix 2), map_sum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : MvPolynomial.constantCoeff (charpolyRevCoeff (genericMatrix 2) 0) = 1 := by simp
    have hpos (m : ℕ) (hm : 1 ≤ m) :
        MvPolynomial.constantCoeff (charpolyRevCoeff (genericMatrix 2) m) = 0 := by
      change (charpolyRevCoeff (genericMatrix 2) m).coeff 0 = 0
      exact MvPolynomial.IsHomogeneous.coeff_eq_zero
        (isHomogeneous_charpolyRevCoeff_genericMatrix 2 m) (by simp; omega)
    rw [h0, hpos 1 (le_refl 1), hpos 2 (by omega)]
    norm_num
  have hrhs : MvPolynomial.constantCoeff ((- (1 : ParamRing 2)) ^ 1 *
      ∑ S ∈ Finset.univ.powersetCard 1,
        (genericMatrix 2).principalMinor S * ∏ u ∈ S, paramVar u 0 ^ (1 - 1)) = 0 := by
    have heq : (- (1 : ParamRing 2)) ^ 1 *
        ∑ S ∈ Finset.univ.powersetCard 1,
          (genericMatrix 2).principalMinor S * ∏ u ∈ S, paramVar u 0 ^ (1 - 1) =
        charpolyRevCoeff (genericMatrix 2) 1 := by
      rw [charpolyRevCoeff_eq_neg_one_pow_mul_principalMinorSum, Matrix.principalMinorSum_def]
      congr 1
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      simp
    rw [heq]
    change (charpolyRevCoeff (genericMatrix 2) 1).coeff 0 = 0
    exact MvPolynomial.IsHomogeneous.coeff_eq_zero
      (isHomogeneous_charpolyRevCoeff_genericMatrix 2 1) (by simp)
  rw [hlhs, hrhs] at hc
  exact one_ne_zero hc

end DegreeOneHomogeneous

/-! ### 4. Cayley–Hamilton Entry Recurrence and Fern Ideal Membership -/

section FernIdealMembership

private theorem cayleyHamilton_entry {K : Type*} [CommRing K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (∑ m ∈ Finset.range (n + 1), charpolyRevCoeff B m * (B ^ (n - m)) i j) = 0 := by
  by_cases hij : i = j
  · subst hij
    exact cayleyHamilton_diag B i
  · rw [Finset.sum_range_succ, cayleyHamilton_offDiag B hij, Nat.sub_self, pow_zero,
      Matrix.one_apply_ne hij, mul_zero, add_zero]

/-- Entrywise Cayley–Hamilton matrix-power identity derived from `cayleyHamilton_diag` and
`cayleyHamilton_offDiag`: for any `n × n` matrix `B` over a commutative ring `K` and indices
`i j : Fin n`, `(B ^ n) i j = - ∑ k ∈ Finset.range n, (B ^ k) i j * charpolyRevCoeff B (n - k)`. -/
theorem pow_apply_eq_neg_sum_charpolyRevCoeff {K : Type*} [CommRing K] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (B ^ n) i j = - ∑ k ∈ Finset.range n, (B ^ k) i j * charpolyRevCoeff B (n - k) := by
  have hch := cayleyHamilton_entry B i j
  rw [Finset.sum_range_succ', charpolyRevCoeff_zero, Nat.sub_zero, one_mul] at hch
  have hneg : (B ^ n) i j =
      - ∑ m ∈ Finset.range n, charpolyRevCoeff B (m + 1) * (B ^ (n - (m + 1))) i j :=
    eq_neg_of_add_eq_zero_right hch
  rw [hneg]
  congr 1
  refine Finset.sum_bij (fun m _ ↦ n - 1 - m)
    (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_range] at hm ⊢
    omega
  · rw [Finset.mem_range] at hm₁ hm₂
    omega
  · rw [Finset.mem_range] at hk
    exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · rw [Finset.mem_range] at hm
    have h1 : m + 1 = n - (n - 1 - m) := by omega
    have h2 : n - (m + 1) = n - 1 - m := by omega
    rw [h2, h1, mul_comm]

private theorem charpolyRevCoeff_rowScaledMatrix_eq_jacobianCoeff {d n : ℕ}
    (hd : 2 ≤ d) (m : ℕ) (l : Fin n) :
    charpolyRevCoeff (rowScaledMatrix (genericMatrix n) d l) m =
      MvPolynomial.C (((d : ℚ)⁻¹) ^ m) * jacobianCoeff d n (alphaMultidegree d m l) := by
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [jacobianCoeff_def, coeff_degLinearJacobian_eq_charpolyRevCoeff_mul_pow hd (genericMatrix n)]
  have hdC : (d : ParamRing n) ^ m = MvPolynomial.C ((d : ℚ) ^ m) := by
    simp only [map_pow, map_natCast]
  rw [hdC, mul_left_comm, ← map_mul, ← mul_pow, inv_mul_cancel₀ hd0, one_pow, map_one, mul_one]

/-- For `2 ≤ d` and `1 ≤ n`, the fern root-leaf weight sum
`rootLeafSum (genericMatrix n) (fernTree d n) (fernMu d n i j l)` expands as
`- ∑ k ∈ Finset.range n, (B ^ k) i j * C ((d⁻¹) ^ (n - k)) * J_{α(n - k, l)}`, where
`B = rowScaledMatrix (genericMatrix n) d l`. -/
theorem rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff {d n : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (i j l : Fin n) :
    rootLeafSum (genericMatrix n) (fernTree d n) (fernMu d n i j l) =
      - ∑ k ∈ Finset.range n,
          (rowScaledMatrix (genericMatrix n) d l ^ k) i j *
            MvPolynomial.C (((d : ℚ)⁻¹) ^ (n - k)) *
            jacobianCoeff d n (alphaMultidegree d (n - k) l) := by
  rw [rootLeafSum_fernMu (by omega : 1 ≤ d) hn (genericMatrix n) i j l,
    pow_apply_eq_neg_sum_charpolyRevCoeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [charpolyRevCoeff_rowScaledMatrix_eq_jacobianCoeff hd (n - k) l, mul_assoc]

/-- For all `1 ≤ d`, `1 ≤ n`, and `i j l : Fin n`, the fern root-leaf weight sum
`rootLeafSum (genericMatrix n) (fernTree d n) (fernMu d n i j l)` belongs to the Jacobian ideal
`jacobianIdeal d n`. -/
theorem rootLeafSum_fernMu_mem_jacobianIdeal {d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (i j l : Fin n) :
    rootLeafSum (genericMatrix n) (fernTree d n) (fernMu d n i j l) ∈ jacobianIdeal d n := by
  obtain rfl | hd2 : d = 1 ∨ 2 ≤ d := by omega
  · have hB : rowScaledMatrix (genericMatrix n) 1 l = genericMatrix n := by
      ext u v
      simp [rowScaledMatrix_apply]
    rw [rootLeafSum_fernMu (le_refl 1) hn (genericMatrix n) i j l, hB,
      pow_apply_eq_neg_sum_charpolyRevCoeff]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk ↦ ?_)
    have hnk : 1 ≤ n - k := by
      rw [Finset.mem_range] at hk
      omega
    exact Ideal.mul_mem_left _ _ (charpolyRevCoeff_genericMatrix_mem_jacobianIdeal_one hnk)
  · rw [rootLeafSum_fernMu_eq_neg_sum_jacobianCoeff hd2 hn i j l]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun k hk ↦ ?_)
    have hnk : 1 ≤ n - k := by
      rw [Finset.mem_range] at hk
      omega
    exact Ideal.mul_mem_left _ _
      (jacobianCoeff_mem_jacobianIdeal hd2 (alphaMultidegree_ne_zero hd2 hnk l))

/-- At `d = 2`, `n = 2`, `i = 0`, `j = 0`, `l = 0`, replacing powers of `rowScaledMatrix` with
powers of the unscaled matrix `genericMatrix 2` does not equal
`rootLeafSum (genericMatrix 2) (fernTree 2 2) (fernMu 2 2 0 0 0)` (evaluating at `a_{0,0} = 2` and
all other `a_{u,v} = 0` yields `16` on the left-hand side and `8` on the right-hand side). -/
theorem rootLeafSum_fernMu_ne_neg_sum_genericMatrix_pow :
    rootLeafSum (genericMatrix 2) (fernTree 2 2) (fernMu 2 2 0 0 0) ≠
      - ∑ k ∈ Finset.range 2,
          (genericMatrix 2 ^ k) 0 0 *
            MvPolynomial.C (((2 : ℚ)⁻¹) ^ (2 - k)) *
            jacobianCoeff 2 2 (alphaMultidegree 2 (2 - k) 0) := by
  intro h
  let v : Fin 2 × Fin 2 → ℚ := fun p ↦ if p = (0, 0) then 2 else 0
  have hv00 : MvPolynomial.eval v (paramVar (0 : Fin 2) 0) = 2 := by
    simp [v, paramVar_def]
  have hv01 : MvPolynomial.eval v (paramVar (0 : Fin 2) 1) = 0 := by
    simp [v, paramVar_def]
  have hv10 : MvPolynomial.eval v (paramVar (1 : Fin 2) 0) = 0 := by
    simp [v, paramVar_def]
  have hv11 : MvPolynomial.eval v (paramVar (1 : Fin 2) 1) = 0 := by
    simp [v, paramVar_def]
  have hev := congrArg (MvPolynomial.eval v) h
  have hlhs :
      MvPolynomial.eval v (rootLeafSum (genericMatrix 2) (fernTree 2 2) (fernMu 2 2 0 0 0)) =
        16 := by
    rw [rootLeafSum_fernMu (by omega : 1 ≤ 2) (by omega : 1 ≤ 2) (genericMatrix 2) 0 0 0, sq,
      Matrix.mul_apply, Fin.sum_univ_two]
    simp [rowScaledMatrix_apply, hv00, hv01]
    norm_num
  have hJ2 : MvPolynomial.eval v (jacobianCoeff 2 2 (alphaMultidegree 2 2 0)) = 0 := by
    rw [jacobianCoeff_alphaMultidegree (by omega : 2 ≤ 2) 0]
    have hcard : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} :=
      Finset.powersetCard_self Finset.univ
    rw [hcard, Finset.sum_singleton, Matrix.principalMinor_univ, Matrix.det_fin_two]
    simp [hv00, hv01, hv10, hv11]
  have hJ1 : MvPolynomial.eval v (jacobianCoeff 2 2 (alphaMultidegree 2 1 0)) = -8 := by
    rw [jacobianCoeff_alphaMultidegree (by omega : 2 ≤ 2) 0, Finset.powersetCard_one,
      Finset.sum_map, Fin.sum_univ_two]
    simp [hv00, hv10, hv11]
    norm_num
  have hrhs :
      MvPolynomial.eval v (- ∑ k ∈ Finset.range 2,
        (genericMatrix 2 ^ k) 0 0 *
          MvPolynomial.C (((2 : ℚ)⁻¹) ^ (2 - k)) *
          jacobianCoeff 2 2 (alphaMultidegree 2 (2 - k) 0)) = 8 := by
    rw [map_neg, Finset.sum_range_succ, Finset.sum_range_one, map_add]
    simp only [Nat.sub_zero, pow_zero, Matrix.one_apply_eq, one_mul, pow_one,
      genericMatrix_apply, map_mul, MvPolynomial.eval_C, hJ2, mul_zero, zero_add, hv00, hJ1]
    norm_num
  rw [hlhs, hrhs] at hev
  norm_num at hev

end FernIdealMembership

end Papers.arxiv_2111_03771

end
