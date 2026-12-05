module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
   "The shape of a Gaussian mixture is characterized by the probability density of the distance
   between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
"The shape of a Gaussian mixture is characterized by the probability density of the distance
between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Identifiability of Pairs from Weighted Power Sums (Prony's Method)

This module develops finite weighted power sums $\sum_{i=0}^{k-1} a_i x_i^n$, the associated
$k \times k$ Hankel matrix and its Vandermonde--diagonal--Vandermonde factorization, the Prony
annihilating polynomial and its linear recurrence on weighted power sums, unique recovery of
the weight--node pairs $(a_i, x_i)$ up to permutation from the first $2k$ weighted power sums
$p_0, p_1, \dots, p_{2k-1}$, and multiset recovery for equal-weight power sums.

## Main declarations

- `Papers.arxiv_2111_10834.weightedPowerSum`, `Papers.arxiv_2111_10834.weightedPowerSum_def`,
  `Papers.arxiv_2111_10834.weightedPowerSum_zero`,
  `Papers.arxiv_2111_10834.weightedPowerSum_reindex`,
  `Papers.arxiv_2111_10834.weightedPowerSum_succ_eq`,
  `Papers.arxiv_2111_10834.mul_weightedPowerSum`,
  `Papers.arxiv_2111_10834.map_weightedPowerSum`: finite weighted power sums
  $p_n = \sum_i a_i x_i^n$ and basic algebraic and reindexing identities.
- `Papers.arxiv_2111_10834.powerSumHankel`, `Papers.arxiv_2111_10834.powerSumHankel_def`,
  `Papers.arxiv_2111_10834.powerSumHankel_apply`,
  `Papers.arxiv_2111_10834.powerSumHankel_congr`,
  `Papers.arxiv_2111_10834.transpose_powerSumHankel`,
  `Papers.arxiv_2111_10834.powerSumHankel_weightedPowerSum`,
  `Papers.arxiv_2111_10834.det_powerSumHankel_weightedPowerSum`,
  `Papers.arxiv_2111_10834.det_powerSumHankel_weightedPowerSum_ne_zero_iff`,
  `Papers.arxiv_2111_10834.det_powerSumHankel_weightedPowerSum_ne_zero`: the $k \times k$ Hankel
  matrix $H_{u,v} = p_{u+v}$, its factorization $H = V(x)^{\mathsf{T}} \mathrm{diag}(a) V(x)$,
  and its determinant formula $\det H = (\det V(x))^2 \prod_i a_i$.
- `Papers.arxiv_2111_10834.pronyPoly`, `Papers.arxiv_2111_10834.pronyCoeffs`,
  `Papers.arxiv_2111_10834.pronyPoly_eq_X_pow_sub_sum`,
  `Papers.arxiv_2111_10834.weightedPowerSum_add_eq_sum_pronyCoeffs`,
  `Papers.arxiv_2111_10834.powerSumHankel_mulVec_pronyCoeffs`,
  `Papers.arxiv_2111_10834.pronyCoeffs_eq_inv_powerSumHankel_mulVec`: the monic nodal polynomial
  $F(t) = \prod_i (t - x_i)$, the linear recurrence $p_{m+k} = \sum_{j=0}^{k-1} c_j p_{m+j}$,
  and explicit matrix recovery of the Prony coefficients from $p_0, \dots, p_{2k-1}$.
- `Papers.arxiv_2111_10834.existsUnique_perm_of_weightedPowerSum_eq`,
  `Papers.arxiv_2111_10834.weightedPowerSum_eq_imp_exists_perm_real`,
  `Papers.arxiv_2111_10834.multiset_pairs_eq_of_weightedPowerSum_eq`,
  `Papers.arxiv_2111_10834.multiset_eq_of_powerSum_eq`,
  `Papers.arxiv_2111_10834.exists_perm_of_powerSum_eq`: unique permutation and multiset
  identifiability from weighted and equal-weight power sums.
- `Papers.arxiv_2111_10834.exists_nonperm_weightedPowerSum_eq_lt_three`: concrete $k = 2$
  sharpness witness over $\mathbb{R}$ showing that the first $2k - 1 = 3$ weighted power sums do
  not determine $(a_i, x_i)$ up to permutation even for positive weights and distinct real nodes.

## Source correspondence

- Section 4, Lemma 4.2 (``, Equation ``,
  `main.tex` lines 215–325): `weightedPowerSum`, `powerSumHankel_weightedPowerSum`,
  `det_powerSumHankel_weightedPowerSum`, `powerSumHankel_mulVec_pronyCoeffs`,
  `pronyCoeffs_eq_inv_powerSumHankel_mulVec`, `existsUnique_perm_of_weightedPowerSum_eq`,
  `weightedPowerSum_eq_imp_exists_perm_real`, `multiset_pairs_eq_of_weightedPowerSum_eq`.
- Section 3, proof of Theorem 3.1 (``, `main.tex` lines 158–161):
  `multiset_eq_of_powerSum_eq`, `exists_perm_of_powerSum_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2111_10834

section WeightedPowerSum

variable {R : Type*} [CommSemiring R] {k : ℕ}

/-- Given weights `a : Fin k → R` and nodes `x : Fin k → R`, `weightedPowerSum a x n` is the `n`-th
weighted power sum $\sum_{i=0}^{k-1} a_i x_i^n$. -/
def weightedPowerSum (a x : Fin k → R) (n : ℕ) : R :=
  ∑ i : Fin k, a i * x i ^ n

/-- Unfolding equation for `weightedPowerSum`. -/
theorem weightedPowerSum_def (a x : Fin k → R) (n : ℕ) :
    weightedPowerSum a x n = ∑ i : Fin k, a i * x i ^ n :=
  rfl

@[simp, grind =]
theorem weightedPowerSum_zero (a x : Fin k → R) :
    weightedPowerSum a x 0 = ∑ i : Fin k, a i := by
  simp [weightedPowerSum_def]

/-- `weightedPowerSum` is invariant under simultaneous reindexing of weights and nodes by a
permutation `σ : Equiv.Perm (Fin k)`. -/
theorem weightedPowerSum_reindex (σ : Equiv.Perm (Fin k)) (a x : Fin k → R) (n : ℕ) :
    weightedPowerSum (fun i ↦ a (σ i)) (fun i ↦ x (σ i)) n = weightedPowerSum a x n := by
  simpa only [weightedPowerSum_def] using Equiv.sum_comp σ (fun i ↦ a i * x i ^ n)

/-- Shifting the exponent `n ↦ n + 1` in `weightedPowerSum` absorbs one factor of `x` into the
weights `fun i ↦ a i * x i`. -/
theorem weightedPowerSum_succ_eq (a x : Fin k → R) (n : ℕ) :
    weightedPowerSum a x (n + 1) = weightedPowerSum (fun i ↦ a i * x i) x n := by
  simp only [weightedPowerSum_def, pow_succ', ← mul_assoc]

/-- Left multiplication distributes into the weights of `weightedPowerSum`. -/
theorem mul_weightedPowerSum (c : R) (a x : Fin k → R) (n : ℕ) :
    c * weightedPowerSum a x n = weightedPowerSum (fun i ↦ c * a i) x n := by
  simp only [weightedPowerSum_def, Finset.mul_sum, mul_assoc]

/-- Ring homomorphisms commute with `weightedPowerSum`. -/
theorem map_weightedPowerSum {S : Type*} [CommSemiring S] (f : R →+* S)
    (a x : Fin k → R) (n : ℕ) :
    f (weightedPowerSum a x n) = weightedPowerSum (fun i ↦ f (a i)) (fun i ↦ f (x i)) n := by
  simp [weightedPowerSum_def]

end WeightedPowerSum

section PowerSumHankel

/-- The `k × k` Hankel matrix associated to a sequence `p : ℕ → R`, with `(u, v)`-entry
`p (u.1 + v.1)`. -/
def powerSumHankel {R : Type*} (k : ℕ) (p : ℕ → R) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun u v ↦ p (u.1 + v.1)

/-- Unfolding equation for `powerSumHankel`. -/
theorem powerSumHankel_def {R : Type*} (k : ℕ) (p : ℕ → R) :
    powerSumHankel k p = Matrix.of fun u v ↦ p (u.1 + v.1) :=
  rfl

@[simp, grind =]
theorem powerSumHankel_apply {R : Type*} (k : ℕ) (p : ℕ → R) (u v : Fin k) :
    powerSumHankel k p u v = p (u.1 + v.1) :=
  rfl

/-- Two sequences agreeing on all indices `< 2 * k` define the same `k × k` Hankel matrix. -/
theorem powerSumHankel_congr {R : Type*} {k : ℕ} {p q : ℕ → R}
    (h : ∀ n < 2 * k, p n = q n) :
    powerSumHankel k p = powerSumHankel k q := by
  ext u v
  exact h (u.1 + v.1) (by omega)

@[simp]
theorem transpose_powerSumHankel {R : Type*} (k : ℕ) (p : ℕ → R) :
    (powerSumHankel k p)ᵀ = powerSumHankel k p := by
  ext u v
  simp [Nat.add_comm]

/-- Factorization of the Hankel matrix of weighted power sums into transposed Vandermonde,
diagonal weight, and Vandermonde matrices:
$\mathrm{powerSumHankel}\ k\ p = V(x)^{\mathsf{T}} \mathrm{diag}(a) V(x)$. -/
theorem powerSumHankel_weightedPowerSum {R : Type*} [CommRing R] {k : ℕ} (a x : Fin k → R) :
    powerSumHankel k (weightedPowerSum a x) =
      (Matrix.vandermonde x)ᵀ * Matrix.diagonal a * Matrix.vandermonde x := by
  ext u v
  rw [Matrix.mul_apply]
  simp only [powerSumHankel_apply, weightedPowerSum_def, Matrix.mul_diagonal,
    Matrix.transpose_apply, Matrix.vandermonde_apply, pow_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Determinant formula for the Hankel matrix of weighted power sums:
$\det(\mathrm{powerSumHankel}\ k\ p) = (\det V(x))^2 \prod_{i=0}^{k-1} a_i$. -/
theorem det_powerSumHankel_weightedPowerSum {R : Type*} [CommRing R] {k : ℕ} (a x : Fin k → R) :
    (powerSumHankel k (weightedPowerSum a x)).det =
      (Matrix.vandermonde x).det ^ 2 * ∏ i : Fin k, a i := by
  rw [powerSumHankel_weightedPowerSum, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  ring

/-- Over an integral domain, the Hankel matrix of weighted power sums has nonzero determinant if
and only if every weight `a i` is nonzero and the node tuple `x` is injective. -/
theorem det_powerSumHankel_weightedPowerSum_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} {a x : Fin k → R} :
    (powerSumHankel k (weightedPowerSum a x)).det ≠ 0 ↔
      (∀ i, a i ≠ 0) ∧ Function.Injective x := by
  rw [det_powerSumHankel_weightedPowerSum, mul_ne_zero_iff, pow_ne_zero_iff two_ne_zero,
    Matrix.det_vandermonde_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp [and_comm]

/-- Over an integral domain, the Hankel matrix of weighted power sums is nonsingular whenever all
weights `a i` are nonzero and the nodes `x` are pairwise distinct. -/
theorem det_powerSumHankel_weightedPowerSum_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {k : ℕ} {a x : Fin k → R} (ha : ∀ i, a i ≠ 0) (hx : Function.Injective x) :
    (powerSumHankel k (weightedPowerSum a x)).det ≠ 0 :=
  det_powerSumHankel_weightedPowerSum_ne_zero_iff.mpr ⟨ha, hx⟩

end PowerSumHankel

section PronyPolynomial

variable {R : Type*} [CommRing R] {k : ℕ}

/-- The monic nodal (Prony) polynomial $\prod_{i=0}^{k-1} (X - C(x_i))$ annihilating the nodes
`x : Fin k → R`. -/
noncomputable def pronyPoly (x : Fin k → R) : R[X] :=
  ∏ i : Fin k, (X - C (x i))

/-- Unfolding equation for `pronyPoly`. -/
theorem pronyPoly_def (x : Fin k → R) :
    pronyPoly x = ∏ i : Fin k, (X - C (x i)) :=
  rfl

/-- The Prony recurrence coefficient vector `c : Fin k → R` given by `c j = -(pronyPoly x).coeff j`,
so that `pronyPoly x = X ^ k - ∑ j : Fin k, C (c j) * X ^ j.1`. -/
noncomputable def pronyCoeffs (x : Fin k → R) (j : Fin k) : R :=
  -(pronyPoly x).coeff j.1

/-- Unfolding equation for `pronyCoeffs`. -/
theorem pronyCoeffs_def (x : Fin k → R) (j : Fin k) :
    pronyCoeffs x j = -(pronyPoly x).coeff j.1 :=
  rfl

@[simp]
theorem eval_pronyPoly_self (x : Fin k → R) (i : Fin k) :
    (pronyPoly x).eval (x i) = 0 := by
  rw [pronyPoly_def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

private lemma monic_pronyPoly (x : Fin k → R) : (pronyPoly x).Monic :=
  monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)

private lemma natDegree_pronyPoly [Nontrivial R] (x : Fin k → R) :
    (pronyPoly x).natDegree = k := by
  rw [pronyPoly_def, natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (x i)]
  simp

/-- Expansion of `pronyPoly x` as $X^k - \sum_{j=0}^{k-1} C(c_j) X^j$. -/
theorem pronyPoly_eq_X_pow_sub_sum (x : Fin k → R) :
    pronyPoly x = X ^ k - ∑ j : Fin k, C (pronyCoeffs x j) * X ^ j.1 := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  ext d
  simp only [pronyCoeffs_def, map_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add, coeff_add,
    coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  rcases lt_trichotomy d k with hlt | rfl | hgt
  · simp only [hlt.ne, ↓reduceIte, zero_add]
    rw [Finset.sum_eq_single ⟨d, hlt⟩]
    · simp
    · intro j _ hj
      have hdj : d ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
      simp [hdj]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_zero, add_zero]
    · have hlead : (pronyPoly x).coeff d = (pronyPoly x).leadingCoeff := by
        rw [leadingCoeff, natDegree_pronyPoly x]
      exact hlead.trans (monic_pronyPoly x).leadingCoeff
    · intro j _
      simp [j.isLt.ne']
  · simp only [hgt.ne', ↓reduceIte, zero_add]
    rw [Finset.sum_eq_zero]
    · exact coeff_eq_zero_of_natDegree_lt ((natDegree_pronyPoly x).trans_lt hgt)
    · intro j _
      simp [(j.isLt.trans hgt).ne']

private lemma pow_eq_sum_pronyCoeffs (x : Fin k → R) (i : Fin k) :
    x i ^ k = ∑ j : Fin k, pronyCoeffs x j * x i ^ j.1 := by
  have h0 : (pronyPoly x).eval (x i) = 0 := eval_pronyPoly_self x i
  rw [pronyPoly_eq_X_pow_sub_sum, eval_sub, eval_pow, eval_X, eval_finsetSum] at h0
  simpa only [eval_mul, eval_C, eval_pow, eval_X, sub_eq_zero] using h0

/-- Prony linear recurrence on weighted power sums: for every $m \in \mathbb{N}$,
$p_{m+k} = \sum_{j=0}^{k-1} c_j p_{m+j}$. -/
theorem weightedPowerSum_add_eq_sum_pronyCoeffs (a x : Fin k → R) (m : ℕ) :
    weightedPowerSum a x (m + k) =
      ∑ j : Fin k, pronyCoeffs x j * weightedPowerSum a x (m + j.1) := by
  simp only [weightedPowerSum_def, pow_add, pow_eq_sum_pronyCoeffs x, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Matrix form of the Prony recurrence: the $k \times k$ Hankel matrix of weighted power sums
maps `pronyCoeffs x` to `fun m ↦ weightedPowerSum a x (m.1 + k)`. -/
theorem powerSumHankel_mulVec_pronyCoeffs (a x : Fin k → R) :
    powerSumHankel k (weightedPowerSum a x) *ᵥ pronyCoeffs x =
      fun m : Fin k ↦ weightedPowerSum a x (m.1 + k) := by
  ext m
  simp only [Matrix.mulVec, dotProduct, powerSumHankel_apply, mul_comm _ (pronyCoeffs x _)]
  exact (weightedPowerSum_add_eq_sum_pronyCoeffs a x m.1).symm

end PronyPolynomial

section Identifiability

/-- Over a field, when all weights `a i` are nonzero and the nodes `x` are pairwise distinct, the
Prony coefficient vector `pronyCoeffs x` is uniquely recovered from the first `2 * k` weighted
power sums via the inverse of `powerSumHankel k (weightedPowerSum a x)`. -/
theorem pronyCoeffs_eq_inv_powerSumHankel_mulVec {K : Type*} [Field K] {k : ℕ}
    {a x : Fin k → K} (ha : ∀ i, a i ≠ 0) (hx : Function.Injective x) :
    pronyCoeffs x =
      (powerSumHankel k (weightedPowerSum a x))⁻¹ *ᵥ
        fun m : Fin k ↦ weightedPowerSum a x (m.1 + k) := by
  have hdet : IsUnit (powerSumHankel k (weightedPowerSum a x)).det :=
    (det_powerSumHankel_weightedPowerSum_ne_zero ha hx).isUnit
  rw [← powerSumHankel_mulVec_pronyCoeffs a x, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma eval_pronyPoly_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R] {k : ℕ}
    (x : Fin k → R) (t : R) :
    (pronyPoly x).eval t = 0 ↔ t ∈ Set.range x := by
  rw [pronyPoly_def, eval_prod, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, eval_sub, eval_X, eval_C, sub_eq_zero, Set.mem_range,
    eq_comm]

private lemma existsUnique_perm_of_pronyCoeffs_eq {K : Type*} [Field K] {k : ℕ}
    {a x a' x' : Fin k → K} (hx : Function.Injective x) (hx' : Function.Injective x')
    (hc : pronyCoeffs x = pronyCoeffs x')
    (hp : ∀ n : Fin k, weightedPowerSum a x n.1 = weightedPowerSum a' x' n.1) :
    ∃! σ : Equiv.Perm (Fin k), ∀ i, a' i = a (σ i) ∧ x' i = x (σ i) := by
  have hpoly : pronyPoly x = pronyPoly x' := by
    rw [pronyPoly_eq_X_pow_sub_sum x, pronyPoly_eq_X_pow_sub_sum x', hc]
  have hrange : ∀ t, t ∈ Set.range x' ↔ t ∈ Set.range x := fun t ↦ by
    rw [← eval_pronyPoly_eq_zero_iff, ← eval_pronyPoly_eq_zero_iff, hpoly]
  let σ : Equiv.Perm (Fin k) :=
    (Equiv.ofInjective x' hx').trans
      ((Equiv.subtypeEquivRight hrange).trans (Equiv.ofInjective x hx).symm)
  have hσx : ∀ i : Fin k, x' i = x (σ i) := fun i ↦ by
    change x' i = (Equiv.ofInjective x hx ((Equiv.ofInjective x hx).symm
      (Equiv.subtypeEquivRight hrange (Equiv.ofInjective x' hx' i))) : K)
    rw [Equiv.apply_symm_apply]
    rfl
  have hdiff : (fun j : Fin k ↦ a' j - a (σ j)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (hx.comp σ.injective) fun n ↦ ?_
    have hsum : ∑ j : Fin k, a' j * x (σ j) ^ (n : ℕ) =
        ∑ j : Fin k, a (σ j) * x (σ j) ^ (n : ℕ) := by
      calc
        ∑ j : Fin k, a' j * x (σ j) ^ (n : ℕ)
          = weightedPowerSum a' x' n.1 := by simp only [weightedPowerSum_def, ← hσx]
        _ = weightedPowerSum a x n.1 := (hp n).symm
        _ = weightedPowerSum (fun j ↦ a (σ j)) (fun j ↦ x (σ j)) n.1 :=
            (weightedPowerSum_reindex σ a x n.1).symm
        _ = ∑ j : Fin k, a (σ j) * x (σ j) ^ (n : ℕ) := rfl
    simp only [Function.comp_apply, sub_mul, Finset.sum_sub_distrib, hsum, sub_self]
  refine ⟨σ, fun i ↦ ⟨sub_eq_zero.mp (congrFun hdiff i), hσx i⟩, fun τ hτ ↦ ?_⟩
  exact Equiv.ext fun i ↦ hx ((hτ i).2.symm.trans (hσx i))

/-- Strong uniqueness for weighted power sums over any field: if `(a, x)` has nonzero weights and
pairwise distinct nodes, and `(a', x')` has the same weighted power sums for all `n < 2 * k`, then
there exists a unique permutation `σ : Equiv.Perm (Fin k)` such that `a' i = a (σ i)` and
`x' i = x (σ i)` for all `i` (without assuming nonvanishing of `a'` or injectivity of `x'` a
priori). -/
theorem existsUnique_perm_of_weightedPowerSum_eq {K : Type*} [Field K] {k : ℕ}
    {a x a' x' : Fin k → K} (ha : ∀ i, a i ≠ 0) (hx : Function.Injective x)
    (hp : ∀ n < 2 * k, weightedPowerSum a x n = weightedPowerSum a' x' n) :
    ∃! σ : Equiv.Perm (Fin k), ∀ i, a' i = a (σ i) ∧ x' i = x (σ i) := by
  have hH : powerSumHankel k (weightedPowerSum a x) = powerSumHankel k (weightedPowerSum a' x') :=
    powerSumHankel_congr hp
  have hdet' : (powerSumHankel k (weightedPowerSum a' x')).det ≠ 0 :=
    hH ▸ det_powerSumHankel_weightedPowerSum_ne_zero ha hx
  obtain ⟨ha', hx'⟩ := det_powerSumHankel_weightedPowerSum_ne_zero_iff.mp hdet'
  have hrhs : (fun m : Fin k ↦ weightedPowerSum a x (m.1 + k)) =
      fun m : Fin k ↦ weightedPowerSum a' x' (m.1 + k) :=
    funext fun m ↦ hp (m.1 + k) (by omega)
  have hc : pronyCoeffs x = pronyCoeffs x' := by
    rw [pronyCoeffs_eq_inv_powerSumHankel_mulVec ha hx,
      pronyCoeffs_eq_inv_powerSumHankel_mulVec ha' hx', hH, hrhs]
  exact existsUnique_perm_of_pronyCoeffs_eq hx hx' hc fun n ↦ hp n.1 (by omega)

/-- Real identifiability of pairs from weighted power sums: given nonzero real weights `a, a'` and
pairwise distinct real nodes `x, x'` whose weighted power sums agree for all `n < 2 * k`, there
exists a permutation `σ : Equiv.Perm (Fin k)` with `a' i = a (σ i)` and `x' i = x (σ i)` for all
`i`. -/
theorem weightedPowerSum_eq_imp_exists_perm_real {k : ℕ} {a x a' x' : Fin k → ℝ}
    (ha : ∀ i, a i ≠ 0) (ha' : ∀ i, a' i ≠ 0)
    (hx : Function.Injective x) (hx' : Function.Injective x')
    (hp : ∀ n < 2 * k, weightedPowerSum a x n = weightedPowerSum a' x' n) :
    ∃ σ : Equiv.Perm (Fin k), ∀ i, a' i = a (σ i) ∧ x' i = x (σ i) := by
  have hH : powerSumHankel k (weightedPowerSum a x) = powerSumHankel k (weightedPowerSum a' x') :=
    powerSumHankel_congr hp
  have hrhs : (fun m : Fin k ↦ weightedPowerSum a x (m.1 + k)) =
      fun m : Fin k ↦ weightedPowerSum a' x' (m.1 + k) :=
    funext fun m ↦ hp (m.1 + k) (by omega)
  have hc : pronyCoeffs x = pronyCoeffs x' := by
    rw [pronyCoeffs_eq_inv_powerSumHankel_mulVec ha hx,
      pronyCoeffs_eq_inv_powerSumHankel_mulVec ha' hx', hH, hrhs]
  exact (existsUnique_perm_of_pronyCoeffs_eq hx hx' hc fun n ↦ hp n.1 (by omega)).exists

/-- Multiset identifiability of weight--node pairs: over any field, if `(a, x)` has nonzero weights
and pairwise distinct nodes, and `(a', x')` matches `weightedPowerSum a x n` for all `n < 2 * k`,
then the multisets of pairs `(a i, x i)` and `(a' i, x' i)` coincide. -/
theorem multiset_pairs_eq_of_weightedPowerSum_eq {K : Type*} [Field K] {k : ℕ}
    {a x a' x' : Fin k → K} (ha : ∀ i, a i ≠ 0) (hx : Function.Injective x)
    (hp : ∀ n < 2 * k, weightedPowerSum a x n = weightedPowerSum a' x' n) :
    Finset.univ.val.map (fun i ↦ (a i, x i)) = Finset.univ.val.map (fun i ↦ (a' i, x' i)) := by
  obtain ⟨σ, hσ, _⟩ := existsUnique_perm_of_weightedPowerSum_eq ha hx hp
  have hfun : (fun i : Fin k ↦ (a' i, x' i)) = (fun i : Fin k ↦ (a i, x i)) ∘ σ :=
    funext fun i ↦ Prod.ext (hσ i).1 (hσ i).2
  have huniv : Finset.univ.val.map σ = Finset.univ.val := by
    simpa only [Finset.map_val, Equiv.coe_toEmbedding] using
      congrArg Finset.val (Finset.map_univ_equiv σ)
  rw [hfun, ← Multiset.map_map, huniv]

/-- Equal-weight multiset identifiability: over any field of characteristic zero, if two finite
tuples `x, x' : Fin m → K` have identical power sums $\sum_i x_i^n = \sum_i (x'_i)^n$ for all
`n < 2 * m`, then they define the same multiset. -/
theorem multiset_eq_of_powerSum_eq {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {x x' : Fin m → K}
    (hp : ∀ n < 2 * m, ∑ i : Fin m, x i ^ n = ∑ i : Fin m, x' i ^ n) :
    Finset.univ.val.map x = Finset.univ.val.map x' := by
  classical
  let U : Finset K := Finset.univ.image x ∪ Finset.univ.image x'
  let e : Fin U.card ≃ U := U.equivFin.symm
  let z : Fin U.card → K := fun u ↦ (e u).1
  have hz : Function.Injective z := fun u v huv ↦ e.injective (Subtype.ext huv)
  let c : K → ℕ := fun t ↦ (Finset.univ.filter fun i : Fin m ↦ x i = t).card
  let c' : K → ℕ := fun t ↦ (Finset.univ.filter fun i : Fin m ↦ x' i = t).card
  have hcardU : U.card ≤ 2 * m := by
    calc
      U.card ≤ (Finset.univ.image x).card + (Finset.univ.image x').card := Finset.card_union_le _ _
      _ ≤ Finset.univ.card + Finset.univ.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * m := by simp [two_mul]
  have hsum_fiber : ∀ (y : Fin m → K) (_ : ∀ i : Fin m, y i ∈ U) (n : ℕ),
      ∑ i : Fin m, y i ^ n =
        ∑ u : Fin U.card,
          ((Finset.univ.filter fun i : Fin m ↦ y i = z u).card : K) * z u ^ n := by
    intro y hyU n
    have h1 : ∑ i : Fin m, y i ^ n =
        ∑ t ∈ U, ∑ _i ∈ Finset.univ.filter (fun i : Fin m ↦ y i = t), t ^ n := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := U) (fun i _ ↦ hyU i)]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2]
    rw [h1]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [← Finset.sum_coe_sort U
      (fun t ↦ ((Finset.univ.filter fun i : Fin m ↦ y i = t).card : K) * t ^ n)]
    exact (Equiv.sum_comp e
      (fun t : U ↦ ((Finset.univ.filter fun i : Fin m ↦ y i = t.1).card : K) * t.1 ^ n)).symm
  have hxU : ∀ i : Fin m, x i ∈ U := fun i ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hx'U : ∀ i : Fin m, x' i ∈ U := fun i ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  let a : Fin U.card → K := fun u ↦ (c (z u) : K) - (c' (z u) : K)
  have ha0 : a = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hz fun n ↦ ?_
    have hpn : ∑ i : Fin m, x i ^ n.1 = ∑ i : Fin m, x' i ^ n.1 :=
      hp n.1 (n.2.trans_le hcardU)
    rw [hsum_fiber x hxU n.1, hsum_fiber x' hx'U n.1] at hpn
    simp only [a, sub_mul, Finset.sum_sub_distrib, c, c', hpn, sub_self]
  have hcount : ∀ t : K, c t = c' t := by
    intro t
    by_cases ht : t ∈ U
    · obtain ⟨u, hu⟩ := e.surjective ⟨t, ht⟩
      have hzt : z u = t := congrArg Subtype.val hu
      have h0 : (c t : K) - (c' t : K) = 0 := by
        simpa only [a, hzt, Pi.zero_apply] using congrFun ha0 u
      exact Nat.cast_injective (sub_eq_zero.mp h0)
    · have hc0 : c t = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hxi
        exact ht (hxi ▸ hxU i)
      have hc'0 : c' t = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ hxi
        exact ht (hxi ▸ hx'U i)
      exact hc0.trans hc'0.symm
  refine Multiset.ext.mpr fun t ↦ ?_
  have hcount_eq : ∀ y : Fin m → K,
      Multiset.count t (Finset.univ.val.map y) =
        (Finset.univ.filter fun i : Fin m ↦ y i = t).card := by
    intro y
    rw [Multiset.count_map]
    exact (congrArg Finset.card
      (Finset.filter_congr (s := Finset.univ)
        (p := fun i : Fin m ↦ y i = t) (q := fun i : Fin m ↦ t = y i)
        fun i _ ↦ eq_comm)).symm
  rw [hcount_eq x, hcount_eq x']
  exact hcount t

/-- Equal-weight permutation identifiability: over any field of characteristic zero, if two finite
tuples `x, x' : Fin m → K` have identical power sums for all `n < 2 * m`, then there exists a
permutation `σ : Equiv.Perm (Fin m)` such that `x' i = x (σ i)` for all `i`. -/
theorem exists_perm_of_powerSum_eq {K : Type*} [Field K] [CharZero K] {m : ℕ}
    {x x' : Fin m → K}
    (hp : ∀ n < 2 * m, ∑ i : Fin m, x i ^ n = ∑ i : Fin m, x' i ^ n) :
    ∃ σ : Equiv.Perm (Fin m), ∀ i, x' i = x (σ i) := by
  classical
  have hmult : Multiset.map x Finset.univ.val = Multiset.map x' Finset.univ.val :=
    multiset_eq_of_powerSum_eq hp
  have hcard : ∀ t : K,
      Fintype.card {i : Fin m // x' i = t} = Fintype.card {i : Fin m // x i = t} := by
    intro t
    have hct := congrArg (Multiset.count t) hmult
    rw [Multiset.count_map, Multiset.count_map] at hct
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h1 : (Finset.univ.filter fun i : Fin m ↦ x' i = t).card =
        (Multiset.filter (fun i ↦ t = x' i) Finset.univ.val).card :=
      congrArg Finset.card
        (Finset.filter_congr (p := fun i : Fin m ↦ x' i = t) (q := fun i : Fin m ↦ t = x' i)
          fun i _ ↦ eq_comm)
    have h2 : (Finset.univ.filter fun i : Fin m ↦ x i = t).card =
        (Multiset.filter (fun i ↦ t = x i) Finset.univ.val).card :=
      congrArg Finset.card
        (Finset.filter_congr (p := fun i : Fin m ↦ x i = t) (q := fun i : Fin m ↦ t = x i)
          fun i _ ↦ eq_comm)
    rw [h1, h2]
    exact hct.symm
  let eqv : (Σ t : K, {i : Fin m // x' i = t}) ≃ (Σ t : K, {i : Fin m // x i = t}) :=
    Equiv.sigmaCongrRight fun t ↦ Fintype.equivOfCardEq (hcard t)
  let lhs : (Σ t : K, {i : Fin m // x' i = t}) ≃ Fin m :=
    Equiv.sigmaFiberEquiv x'
  let rhs : (Σ t : K, {i : Fin m // x i = t}) ≃ Fin m :=
    Equiv.sigmaFiberEquiv x
  let σ : Equiv.Perm (Fin m) := lhs.symm.trans (eqv.trans rhs)
  refine ⟨σ, fun i ↦ ?_⟩
  have h1 : x' i = (lhs.symm i).1 := rfl
  have h2 : (eqv (lhs.symm i)).1 = (lhs.symm i).1 := rfl
  have h3 : x (rhs (eqv (lhs.symm i))) = (eqv (lhs.symm i)).1 := (eqv (lhs.symm i)).2.2
  exact h1.trans (h2.symm.trans h3.symm)

/-- Sharpness of the `2 * k` power-sum horizon at `k = 2`: there exist positive real weights
`a, a' : Fin 2 → ℝ` and injective real node tuples `x, x' : Fin 2 → ℝ` whose weighted power sums
agree for all `n < 3 = 2 * 2 - 1` (`n ∈ {0, 1, 2}`), yet no permutation `σ : Equiv.Perm (Fin 2)`
maps `(a, x)` to `(a', x')`. -/
theorem exists_nonperm_weightedPowerSum_eq_lt_three :
    ∃ a x a' x' : Fin 2 → ℝ,
      (∀ i, 0 < a i) ∧ (∀ i, 0 < a' i) ∧
      Function.Injective x ∧ Function.Injective x' ∧
      (∀ n < 3, weightedPowerSum a x n = weightedPowerSum a' x' n) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ∀ i, a' i = a (σ i) ∧ x' i = x (σ i) := by
  refine ⟨![2, 1], ![-1, 2], ![2, 1], ![1, -2], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij
  · intro n hn
    interval_cases n <;> simp [weightedPowerSum_def, Fin.sum_univ_two]
  · rintro ⟨σ, hσ⟩
    have h0 : (1 : ℝ) = ![-1, 2] (σ 0) := (hσ 0).2
    rcases h : σ 0 with ⟨i, hi⟩
    rw [h] at h0
    interval_cases i <;> norm_num at h0

end Identifiability

end Papers.arxiv_2111_10834
